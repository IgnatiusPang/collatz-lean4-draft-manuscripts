"""Loop-free Python/exact-integer oracle for Milestone #632.

Verifies both unconditional (`0`-axiom) vertical generalisations of `#631` and `#622`:
1. Pillar 1 (`audit_one_pair_pillai_finiteness`): All-`(L, M)` `1`-pair `00`-free positive
   cycle scanner checking `D > 0`, `L < M`, `x0 > c`, dual divisibility, and
   `D < 2 * c * 3^L` for `c > 0`, contrasted with `c = 5` (`(1, 2, 23)`) and `c = -1`
   (`(1, 1, 5)`, `D = -1 < 0`).
2. Pillar 2 (`audit_superblock_regime_b_and_glide`): Period-2-collapsing super-block counter
   `super_block_count`, explicit Regime-B strict-ballot family (`L = 4M`, `alt_run_count = 2M`,
   `super_block_count = 2`), `u = 1` glide telescoping checks, and typical-orbit `DE-0340`
   linear super-block ceiling telemetry.

Zero `for`/`while` loops, zero comprehensions, Python `3.9.6`-compatible.
"""

from __future__ import annotations

import cmath
from fractions import Fraction
from functools import reduce
from itertools import product, takewhile
import math
import time
from typing import Dict, List, Optional, Sequence, Tuple
try:
    import resource
except ImportError:  # pragma: no cover
    resource = None  # type: ignore

try:
    import numpy as np

    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore[assignment]
    HAS_NUMPY = False

from .disjoint_kirchhoff_symbolic_ops import SymbolicKirchhoffOperatorEngine
from .disjoint_projective_mahler_covering_ops import (
    eval_odometer_harmonic_and_cv0_np,
    eval_ultrametric_muckenhoupt_tower_np,
)
from .disjoint_q1_primitives import coprime_mod_p, exact_cycle_sum_step_frac
from .domain_base import BaseDomainAnalyzer


def _shortcut_step(x: int) -> int:
    return x // 2 if (x % 2 == 0) else (3 * x + 1) // 2


def shortcut_parity_word(x0: int, horizon_l: int) -> Tuple[bool, ...]:
    """Emit the length-`horizon_l` shortcut parity word (`True` iff odd)."""
    if horizon_l <= 0:
        return ()

    def _step(acc: Tuple[int, Tuple[bool, ...]], _idx: int) -> Tuple[int, Tuple[bool, ...]]:
        cur, word = acc
        return (_shortcut_step(cur), word + (cur % 2 == 1,))

    _, out = reduce(_step, range(horizon_l), (x0, ()))
    return out


def is_strict_ballot_word(word: Tuple[bool, ...]) -> bool:
    """Check `2^t < 3^(onesTotal t w)` for every `1 <= t <= len(word)`."""

    def _acc(state: Tuple[int, int, bool], bit: bool) -> Tuple[int, int, bool]:
        t_prev, ones_prev, ok_prev = state
        t_cur = t_prev + 1
        ones_cur = ones_prev + (1 if bit else 0)
        return (t_cur, ones_cur, ok_prev and ((1 << t_cur) < (3 ** ones_cur)))

    _, _, ok = reduce(_acc, word, (0, 0, True))
    return ok


def alt_run_count(word: Tuple[bool, ...]) -> int:
    """Exact alternating `1`/`0`-run block count `R(w)`."""
    n = len(word)
    if n == 0:
        return 0
    return 1 + sum(map(lambda t: 1 if word[t + 1] != word[t] else 0, range(max(0, n - 1))))


def super_block_count(word: Tuple[bool, ...]) -> int:
    """Period-2-collapsing super-block count `1 + #{t < L - 2 : w[t + 2] != w[t]}`."""
    n = len(word)
    if n == 0:
        return 0
    return 1 + sum(map(lambda t: 1 if word[t + 2] != word[t] else 0, range(max(0, n - 2))))


def regime_b_superblock_seed(m: int) -> int:
    """Construct `x0(m) = 2^(2m + 1) * q - 1` emitting `1^(2m)(10)^m` (`L = 4m`)."""
    if m < 1:
        raise ValueError("m must be >= 1")
    mod = 2 * (4 ** m)
    # Euler totient phi(2 * 4^m) = 4^m, giving an exact modular inverse in Python 3.9.6+.
    inv3 = pow(3 ** (2 * m), (4 ** m) - 1, mod)
    q = ((4 ** m + 1) * inv3) % mod
    if q == 0:
        q = mod
    return (1 << (2 * m + 1)) * q - 1


def _strip_factor_two(n: int) -> Tuple[int, int]:
    """Return `(v_2(n), n / 2^v_2(n))` without loops."""
    if n <= 0:
        return (0, 0)
    steps = tuple(
        takewhile(
            lambda k: (n >> k) % 2 == 0,
            range(n.bit_length() + 1),
        )
    )
    v2 = len(steps)
    return (v2, n >> v2)


def _run_pair_step(x: int) -> Tuple[int, int, int, int]:
    """Return `(u, q, r, x_next)` for odd `x >= 1` under `3x + 1`."""
    u, q = _strip_factor_two(x + 1)
    r, x_next = _strip_factor_two((3 ** u) * q - 1)
    return (u, q, r, x_next)


def _build_valley_trace(x0: int, n_valleys: int) -> Tuple[Tuple[int, int, int, int, int], ...]:
    """Return tuple of `(v, u, q, r, t)` for the first `n_valleys` valleys."""

    def _step(
        acc: Tuple[int, int, Tuple[Tuple[int, int, int, int, int], ...]],
        _idx: int,
    ) -> Tuple[int, int, Tuple[Tuple[int, int, int, int, int], ...]]:
        v, t, rows = acc
        u, q, r, v_next = _run_pair_step(v)
        return (v_next, t + u + r, rows + ((v, u, q, r, t),))

    _, _, out = reduce(_step, range(n_valleys), (x0, 0, ()))
    return out


def _check_one_pair_hit(c_val: int, pair: Tuple[int, int]) -> Optional[Dict[str, int]]:
    L, M = pair
    D = (1 << (L + 2 * M)) - (3 ** (L + M))
    if D == 0:
        return None
    rhs_p = 2 * c_val * (1 << L) * ((1 << (2 * M)) - (3 ** M))
    if rhs_p % D != 0:
        return None
    x0 = rhs_p // D - c_val
    if x0 < 1:
        return None
    lhs_m = (1 << (L + 2 * M)) * (x0 - c_val)
    rhs_m = (3 ** (L + M)) * (x0 - c_val) + 2 * c_val * (3 ** M) * ((3 ** L) - (1 << L))
    if lhs_m != rhs_m:
        return None
    return {
        "c": c_val,
        "L": L,
        "M": M,
        "x0": x0,
        "D": D,
        "D_pos": 1 if D > 0 else 0,
        "L_lt_M": 1 if L < M else 0,
        "x0_gt_c": 1 if x0 > c_val else 0,
        "dvd_plus": 1 if (x0 + c_val) % (1 << (L + 1)) == 0 else 0,
        "dvd_minus": 1 if (x0 - c_val) % (3 ** M) == 0 else 0,
        "D_lt_bound": 1 if (c_val > 0 and D < 2 * c_val * (3 ** L)) else 0,
    }


def _check_glide_on_seed(x0: int) -> Tuple[int, int, int, int]:
    """Check `u = 1` glide telescoping identity & domination on one odd seed `x0 >= 3`."""
    valleys = _build_valley_trace(x0, 12)
    word = shortcut_parity_word(x0, 24)
    dom_ok = 1 if super_block_count(word) <= 2 * alt_run_count(word) else 0
    asc_indices = tuple(filter(lambda i: valleys[i][1] >= 2, range(len(valleys) - 1)))

    def _check_gap(pos: int) -> Tuple[int, int]:
        a = asc_indices[pos]
        b = asc_indices[pos + 1]
        M = b - a - 1
        if M < 1:
            return (1, 0)
        _, u_a, q_a, r_a, _ = valleys[a]
        v_b = valleys[b][0]
        R_M = sum(map(lambda j: 1 + valleys[a + 1 + j][3], range(M)))
        lhs = (1 << (r_a + R_M)) * (v_b + 1)
        rhs_base = (3 ** (u_a + M)) * q_a
        D_M = lhs - rhs_base
        ok = (
            1
            if (
                lhs > rhs_base
                and D_M % 2 == 1
                and D_M < (1 << (r_a + 2 * R_M))
                and R_M >= 2 * M
            )
            else 0
        )
        return (ok, 1)

    gap_checks = tuple(map(_check_gap, range(max(0, len(asc_indices) - 1))))
    n_gaps = sum(map(lambda g: g[1], gap_checks))
    n_bad_gaps = sum(map(lambda g: 0 if g[0] == 1 else 1, gap_checks))
    return (dom_ok, 1 if n_bad_gaps == 0 else 0, n_gaps, n_bad_gaps)


class PillaiFinitenessAndSuperBlockEngine(BaseDomainAnalyzer):
    """Exact integer oracle engine for Milestone `#632` (`0` axioms)."""

    domain_name: str = "pillai_finiteness_and_superblock_632"

    def audit_one_pair_pillai_finiteness(
        self,
        max_lm: int = 45,
        offsets: Tuple[int, ...] = (1, 5, 7, 11, 13, 17, 23, -1, -5),
    ) -> Dict[str, object]:
        """Scan `(L, M) in [1, max_lm]^2` for `1`-pair `00`-free positive cycles."""
        grid = tuple(product(range(1, max_lm + 1), range(1, max_lm + 1)))

        def _scan_c(c_val: int) -> Tuple[int, Tuple[Dict[str, int], ...]]:
            hits = tuple(filter(None, map(lambda lm: _check_one_pair_hit(c_val, lm), grid)))
            return (c_val, hits)

        by_c = dict(map(_scan_c, offsets))
        pos_hits = sum(
            map(lambda c_val: by_c[c_val], filter(lambda c: c > 0, offsets)),
            (),
        )
        all_pos_invariants_ok = all(
            map(
                lambda h: (
                    h["D_pos"] == 1
                    and h["L_lt_M"] == 1
                    and h["x0_gt_c"] == 1
                    and h["dvd_plus"] == 1
                    and h["dvd_minus"] == 1
                    and h["D_lt_bound"] == 1
                ),
                pos_hits,
            )
        )
        c1_empty = len(by_c.get(1, ())) == 0
        c5_hits = by_c.get(5, ())
        c5_witness_23 = any(
            map(lambda h: h["L"] == 1 and h["M"] == 2 and h["x0"] == 23 and h["D"] == 5, c5_hits)
        )
        cm1_hits = by_c.get(-1, ())
        cm1_witness_5 = any(
            map(lambda h: h["L"] == 1 and h["M"] == 1 and h["x0"] == 5 and h["D"] == -1, cm1_hits)
        )
        summary_rows: List[Dict[str, object]] = list(
            map(
                lambda c_val: {
                    "c": c_val,
                    "hit_count": len(by_c[c_val]),
                    "first_hit": by_c[c_val][0] if by_c[c_val] else None,
                },
                offsets,
            )
        )
        return {
            "max_lm": max_lm,
            "offsets": list(offsets),
            "c1_zero_hits": c1_empty,
            "c5_witness_23_found": c5_witness_23,
            "cm1_witness_5_found": cm1_witness_5,
            "pos_hit_count": len(pos_hits),
            "all_pos_invariants_ok": all_pos_invariants_ok,
            "all_ok": bool(c1_empty and c5_witness_23 and cm1_witness_5 and all_pos_invariants_ok),
            "summary_rows": summary_rows,
        }

    def audit_superblock_regime_b_and_glide(
        self,
        max_m: int = 10,
        glide_bits: int = 12,
    ) -> Dict[str, object]:
        """Audit the Regime-B family, `u = 1` glide telescoping, and `DE-0340` ceiling."""

        def _check_m(m: int) -> Dict[str, object]:
            x0 = regime_b_superblock_seed(m)
            L = 4 * m
            w = shortcut_parity_word(x0, L)
            bal = is_strict_ballot_word(w)
            rc = alt_run_count(w)
            sbc = super_block_count(w)
            q = (x0 + 1) >> (2 * m + 1)
            rem_ok = ((3 ** (2 * m)) * q - 1) % (2 * (4 ** m)) == (4 ** m)
            return {
                "m": m,
                "L": L,
                "x0_bits": x0.bit_length(),
                "rem_ok": rem_ok,
                "is_strict_ballot": bal,
                "alt_run_count": rc,
                "super_block_count": sbc,
                "ok": bool(rem_ok and bal and rc == 2 * m and sbc == 2 and sbc <= 2 * rc),
            }

        family_rows = tuple(map(_check_m, range(1, max_m + 1)))
        family_all_ok = all(map(lambda r: bool(r["ok"]), family_rows))

        odd_seeds = tuple(range(3, 1 << glide_bits, 2))
        glide_stats = tuple(map(_check_glide_on_seed, odd_seeds))
        dom_violations = sum(map(lambda s: 0 if s[0] == 1 else 1, glide_stats))
        glide_violations = sum(map(lambda s: s[3], glide_stats))
        total_gaps = sum(map(lambda s: s[2], glide_stats))

        # Measure typical super_block_count / L ratio on B = glide_bits odd seeds (DE-0340).
        def _sb_ratio(x0: int) -> float:
            w = shortcut_parity_word(x0, 24)
            return float(super_block_count(w)) / 24.0

        mean_sb_ratio = sum(map(_sb_ratio, odd_seeds)) / float(len(odd_seeds))
        return {
            "max_m": max_m,
            "glide_bits": glide_bits,
            "odd_seed_count": len(odd_seeds),
            "family_all_ok": family_all_ok,
            "family_rows": list(family_rows),
            "domination_violations": dom_violations,
            "glide_gaps_checked": total_gaps,
            "glide_violations": glide_violations,
            "typical_mean_superblock_over_L": round(mean_sb_ratio, 6),
            "all_ok": bool(family_all_ok and dom_violations == 0 and glide_violations == 0 and total_gaps > 0),
        }

    def run_full_audit(self, max_lm: int = 45, max_m: int = 10, glide_bits: int = 12) -> Dict[str, object]:
        """Run both `#632` exact integer oracles and emit honest verdict metadata."""
        p1 = self.audit_one_pair_pillai_finiteness(max_lm=max_lm)
        p2 = self.audit_superblock_regime_b_and_glide(max_m=max_m, glide_bits=glide_bits)
        all_ok = bool(p1["all_ok"] and p2["all_ok"])
        return {
            "milestone": 632,
            "verdict": "PASS_632_PILLAI_FINITENESS_AND_SUPERBLOCK_ORACLE" if all_ok else "FAIL",
            "pillai_finiteness": p1,
            "superblock_regime_b_and_glide": p2,
            "all_ok": all_ok,
            "collatz_conjecture_closed": False,
        }

    def run_multiplicity_exclusion_and_l2_diagonal_q1_audit(self, fast_mode: bool = False) -> Dict[str, object]:
        """Audit Track D1 (U_A(1/K) & y_*-funnel) and Track D2 (exact autocorr & L^2(Haar) diagonal)."""
        alg = _ml_pure_stdlib_autocorr_and_lte_check()
        if not HAS_NUMPY:
            return {"numpy_available": False, "algebraic_autocorr_and_lte": alg, "collatz_conjecture_closed": False}
        if fast_mode:
            return {
                "numpy_available": True, "fast_mode": True, "algebraic_autocorr_and_lte": alg,
                "regimes": [
                    _ml_d1_d2_regime_np("p3_a1", 3, 1.0, 1, (5, 6), (0.35,), 3.0, 14),
                    _ml_d1_d2_regime_np("p5_twin", 5, 0.65091864, 1, (3,), (0.35,), 7.0, 20),
                ],
                "u_witnesses": [_ml_extract_u_witness_np("p3_a1", 3, 1.0, 1, 6, 4, 3.0, 14)],
                "collatz_conjecture_closed": False,
            }
        regime_specs = (
            ("p3_a1", 3, 1.0, 1, (4, 5, 6, 7, 8, 9), (0.20, 0.35), 3.0, 14),
            ("p3_a2", 3, 2.0, 1, (5, 6, 7, 8), (0.20, 0.35), 3.0, 14),
            ("p3_a1", 3, 1.0, 2, (4, 5, 6, 7), (0.20, 0.35), 3.0, 14),
            ("p3_a2", 3, 2.0, 2, (4, 5, 6, 7), (0.20, 0.35), 3.0, 14),
            ("p5_twin", 5, 0.65091864, 1, (3, 4, 5), (0.20, 0.35), 7.0, 20),
            ("p5_a1", 5, 1.0, 1, (3, 4, 5), (0.20, 0.35), 5.0, 16),
        )
        wit_specs = (
            ("p3_a1", 3, 1.0, 1, 9, 8, 3.0, 14),
            ("p3_a1", 3, 1.0, 2, 7, 8, 3.0, 14),
            ("p5_twin", 5, 0.65091864, 1, 5, 4, 7.0, 20),
        )
        return {
            "numpy_available": True, "fast_mode": False, "algebraic_autocorr_and_lte": alg,
            "regimes": list(map(lambda sp: _ml_d1_d2_regime_np(*sp), regime_specs)),
            "u_witnesses": list(map(lambda sp: _ml_extract_u_witness_np(*sp), wit_specs)),
            "collatz_conjecture_closed": False,
        }

    def run_ultrametric_muckenhoupt_and_odometer_cv0_q1_audit(self, fast_mode: bool = False) -> Dict[str, object]:
        """Audit Track K1: exact Fraction K-R1/K-R3/K-R5, ultrametric Muckenhoupt, E-1..E-3, and G_M."""
        t0 = time.perf_counter()
        std = _k1_stdlib_exact_checks(3 if fast_mode else 5)
        if not HAS_NUMPY:
            return {"track": "K1", "numpy_available": False, "fast_mode": fast_mode, "stdlib_exact_checks": std, "elapsed_s": round(time.perf_counter() - t0, 3), "collatz_conjecture_closed": False}
        specs = (
            ("p3_a1", 3, 1.0, 1.5, (3, 4, 5), 5, 4, 5),
            ("p5_twin", 5, 0.65091864, 1.25, (2, 3), 3, 3, 3),
            ("p3_a2", 3, 2.0, 1.5, (3, 4, 5), 5, 4, 5),
            ("p5_a1", 5, 1.0, 1.25, (2, 3), 3, 3, 3),
        ) if fast_mode else (
            ("p3_a1", 3, 1.0, 1.5, tuple(range(4, 13)), 12, 10, 13),
            ("p5_twin", 5, 0.65091864, 1.25, (3, 4, 5, 6, 7), 7, 6, 8),
            ("p3_a2", 3, 2.0, 1.5, tuple(range(4, 10)), 9, 8, 9),
            ("p5_a1", 5, 1.0, 1.25, (3, 4, 5, 6), 6, 5, 6),
        )
        muck = list(map(lambda sp: dict({"regime": sp[0]}, **eval_ultrametric_muckenhoupt_tower_np(sp[1], sp[2], sp[3], sp[4])), specs))
        odom = list(map(lambda sp: dict({"regime": sp[0]}, **eval_odometer_harmonic_and_cv0_np(sp[1], sp[2], sp[5], sp[6], sp[7])), specs))
        rss = round(float(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss) / (1024.0 * 1024.0), 2) if resource is not None else 0.0
        return {"track": "K1", "numpy_available": True, "fast_mode": fast_mode, "stdlib_exact_checks": std, "k1a_muckenhoupt": {"regimes": muck}, "k1b_odometer_and_cv0": {"regimes": odom}, "elapsed_s": round(time.perf_counter() - t0, 3), "peak_rss_mb": rss, "collatz_conjecture_closed": False}


def _ml_vp(n: int, p: int) -> int:
    an = abs(n)
    return len(tuple(takewhile(lambda k: (an % (p ** (k + 1))) == 0, range(an.bit_length() + 1)))) if an != 0 else 0


def _ml_pure_stdlib_autocorr_and_lte_check() -> Dict[str, object]:
    def _one_pk(pk_pair: Tuple[int, int]) -> float:
        p_v, k_v = pk_pair; mod_v, ord_g = p_v ** (k_v + 1), (p_v - 1) * (p_v ** k_v)
        cyc = reduce(lambda a, _i: a + ((a[-1] * 2) % mod_v,), range(ord_g - 1), (1,))
        em = dict(map(lambda ie: (ie[1], ie[0]), enumerate(cyc)))
        js = tuple(filter(lambda j: (j % p_v != 0) if k_v >= 1 else True, range(1, ord_g)))

        def _err_j(j_v: int) -> float:
            vals = tuple(map(lambda u: cmath.exp(2j * math.pi * j_v * em[u] / ord_g) if u in em else 0j, range(mod_v)))
            def _err_d(d_v: int) -> float:
                tot = sum(map(lambda u: vals[u] * vals[(u + d_v) % mod_v].conjugate(), range(mod_v)))
                exp_v = float(ord_g) if d_v == 0 else (-float(p_v ** k_v) if _ml_vp(d_v, p_v) == k_v else 0.0)
                return abs(tot - exp_v)
            return max(map(_err_d, range(mod_v)))

        return max(map(_err_j, js))

    max_err = max(map(_one_pk, ((3, 0), (3, 1), (3, 2), (5, 0), (5, 1))))

    def _chi_p_ok(p_v: int) -> bool:
        leg = tuple(map(lambda u: 0 if u == 0 else (1 if pow(u, (p_v - 1) // 2, p_v) == 1 else -1), range(p_v)))
        return all(map(lambda d: sum(map(lambda u: leg[u] * leg[(u + d) % p_v], range(p_v))) == ((p_v - 1) if d == 0 else -1), range(p_v)))

    chi_ok = all(map(_chi_p_ok, (3, 5, 7, 11)))

    def _lte_ok(p_v: int) -> bool:
        a0 = p_v - 1; base = ((1 << a0) - 1) // p_v
        return all(map(lambda m: _ml_vp(((1 << (a0 + m * (p_v - 1))) - 1) // p_v - base, p_v) == _ml_vp(m, p_v), range(1, 26)))

    lte_ok = all(map(_lte_ok, (3, 5)))
    return {"max_autocorr_err": float(f"{max_err:.3e}"), "autocorr_exact_ok": max_err < 1e-10, "chi_p_exact_int_ok": chi_ok, "lte_shift_val_ok": lte_ok}


def _ml_char_table_np(p: int, b_s: int) -> Tuple[int, "np.ndarray", "np.ndarray", int]:
    pb, ord_g = p ** (b_s + 1), (p - 1) * (p ** b_s)
    cyc = reduce(lambda a, _i: a if a.shape[0] >= ord_g else np.concatenate((a, (a * pow(2, int(a.shape[0]), pb)) % pb))[:ord_g], range(max(0, (ord_g - 1).bit_length())), np.array([1], dtype=np.int64))
    em = np.full(pb, -1, dtype=np.int64); em[cyc] = np.arange(ord_g, dtype=np.int64); rs = np.arange(pb, dtype=np.int64)
    return pb, rs[(rs % p) != 0], em, ord_g


def _ml_rs_dp_np(p: int, alpha: float, a_steps: int, b_s: int, f_init: "np.ndarray", s_max: int) -> "np.ndarray":
    dt = np.complex128 if np.iscomplexobj(f_init) else np.float64
    q_val = 2.0 ** (-alpha); c_od = float(p) * (1.0 - q_val)
    arr0 = np.zeros((p ** (b_s + 1), s_max + 1), dtype=dt); arr0[:, 0] = f_init.astype(dt)

    def _step(cur: "np.ndarray", st: int) -> "np.ndarray":
        pk, pm = p ** (b_s + 1 + st), p ** (b_s + st); rs = np.arange(pk, dtype=np.int64); live = rs[(rs % p) != 0]

        def _add_a(acc: "np.ndarray", a_val: int) -> "np.ndarray":
            t_val = (pow(2, a_val, pk) * live - 1) % pk; mk = (t_val % p) == 0
            l_ok, u_ok = live[mk], (t_val[mk] // p) % pm; mk2 = (u_ok % p) != 0
            if bool(np.any(mk2)):
                acc[l_ok[mk2], a_val:] += (c_od * (q_val ** (a_val - 1))) * cur[u_ok[mk2], : s_max + 1 - a_val]
            return acc

        return reduce(_add_a, range(1, min(s_max, 40) + 1), np.zeros((pk, s_max + 1), dtype=dt))

    return reduce(_step, range(1, a_steps + 1), arr0)


def _ml_diag_sum(p: int, alpha: float, a_s: int, s_lo: int, s_hi: int) -> float:
    c_step = float(p) * (2.0 ** alpha - 1.0)
    return sum(map(lambda s: math.comb(s - 1, a_s - 1) * (c_step ** (2 * a_s)) * (2.0 ** (-2.0 * alpha * s)) * (float(p) ** (-a_s)), range(s_lo, s_hi + 1)))


def _ml_d1_d2_regime_np(name: str, p: int, alpha: float, b_s: int, a_vals: Sequence[int], etas: Sequence[float], s_mult: float, s_pad: int) -> Dict[str, object]:
    pb, live_b, em, ord_g = _ml_char_table_np(p, b_s)
    one_b = np.zeros(pb, dtype=np.float64); one_b[live_b] = 1.0; half = ord_g // 2

    def _one_a(a_s: int) -> Dict[str, object]:
        s_max = int(math.ceil(a_s * s_mult)) + s_pad; pk = p ** (a_s + b_s + 1)
        rs = np.arange(pk, dtype=np.int64); lt = rs[(rs % p) != 0]
        m1 = _ml_rs_dp_np(p, alpha, a_s, b_s, one_b, s_max)[lt, :]
        hf = m1.sum(axis=1); i_star = int(np.argmin(hf))
        s_arr = np.arange(0, s_max + 1, dtype=np.float64)
        w_s = ((float(p) * (1.0 - 2.0 ** (-alpha))) ** a_s) * (2.0 ** (-alpha * (s_arr - float(a_s))))
        nz_all = m1 > 1e-18; has_nz = nz_all.any(axis=1); s_min_all = np.argmax(nz_all, axis=1)
        m_true = np.where(has_nz, hf / np.maximum(w_s[s_min_all], 1e-300), 0.0)
        def _mk_chi(k_idx: int) -> "np.ndarray":
            ck = np.zeros(pb, dtype=np.complex128); ck[live_b] = np.exp(2j * math.pi * k_idx * em[live_b] / ord_g)
            return _ml_rs_dp_np(p, alpha, a_s, b_s, ck, s_max)[lt, :]
        chi_mats = tuple(map(_mk_chi, range(1, half + 1)))
        chi_full_abs = np.stack(tuple(map(lambda cm: np.abs(cm.sum(axis=1)), chi_mats)), axis=0)
        e2_raw_arr = np.mean(chi_full_abs ** 2, axis=1); diag_raw = _ml_diag_sum(p, alpha, a_s, a_s, s_max)
        e2_raw_max = float(e2_raw_arr.max()); norm_raw = chi_full_abs.max(axis=0) / np.maximum(hf, 1e-300)
        def _u_dom(k_min: int) -> Tuple[str, Dict[str, object]]:
            mk = has_nz & (m_true >= float(k_min))
            if not bool(np.any(mk)):
                return (str(k_min), {"frac": 0.0, "max_norm": None, "p95_norm": None, "bad_frac": None})
            nv = norm_raw[mk]
            return (str(k_min), {"frac": round(float(mk.mean()), 5), "max_norm": round(float(nv.max()), 5), "p95_norm": round(float(np.percentile(nv, 95)), 5), "bad_frac": round(float(np.mean(nv >= 0.5)), 5)})
        def _one_eta(eta: float) -> Dict[str, object]:
            sc = int(math.ceil(a_s * (math.log2(float(p)) + eta))); hb = m1[:, sc:].sum(axis=1); w1 = float(w_s[sc])
            chi_blk_abs = np.stack(tuple(map(lambda cm: np.abs(cm[:, sc:].sum(axis=1)), chi_mats)), axis=0)
            e2_blk_arr = np.mean(chi_blk_abs ** 2, axis=1); diag_blk = _ml_diag_sum(p, alpha, a_s, sc, s_max)
            e2_blk_max = float(e2_blk_arr.max()); norm_blk = chi_blk_abs.max(axis=0) / np.maximum(hb, 1e-300)
            m_eff = hb / max(w1, 1e-300); np_blk = np.round(m1[:, sc:] / w_s[None, sc:]).sum(axis=1)
            d_mk = (hb > 1e-12) & (hb <= 0.25); bad_mk = d_mk & (norm_blk >= 0.5)
            m2_mk = d_mk & (m_eff >= 2.0); m4_mk = d_mk & (m_eff >= 4.0); rs_hb = float(hb[i_star])
            return {
                "eta": eta, "s_cut": sc, "w1_scut": round(w1, 5), "mean_h_bulk_all": round(float(hb.mean()), 5),
                "diag_blk": round(diag_blk, 6), "e2_blk_max": round(e2_blk_max, 6),
                "ratio_blk": round(e2_blk_max / max(diag_blk, 1e-300), 5),
                "chi_p_ratio_blk": round(float(e2_blk_arr[-1]) / max(diag_blk, 1e-300), 5),
                "bad_haar_frac": round(float(bad_mk.mean()), 6),
                "bad_d_frac": round(float(bad_mk.sum()) / max(1.0, float(d_mk.sum())), 5),
                "min_hb_bad": round(float(hb[bad_mk].min()), 5) if bool(np.any(bad_mk)) else None,
                "max_np_in_bad": int(np_blk[bad_mk].max()) if bool(np.any(bad_mk)) else 0,
                "m_eff_ge_2_max_n": round(float(norm_blk[m2_mk].max()), 5) if bool(np.any(m2_mk)) else None,
                "m_eff_ge_4_max_n": round(float(norm_blk[m4_mk].max()), 5) if bool(np.any(m4_mk)) else None,
                "rstar_hb": round(rs_hb, 5), "rstar_in_bad": bool(bad_mk[i_star]),
                "rstar_m_eff": round(float(m_eff[i_star]), 4), "rstar_np": int(np_blk[i_star]),
                "rstar_norm_blk": round(float(norm_blk[i_star]), 5),
                "cheb_ub_rstar": round(e2_blk_max / max(0.25 * (rs_hb ** 2), 1e-300), 4),
                "cheb_surviving_count_lb": round((float(p) * (2.0 ** (-alpha * eta))) ** a_s, 4),
            }
        return {
            "A": a_s, "r_star": int(lt[i_star]), "diag_raw": round(diag_raw, 5), "e2_raw_max": round(e2_raw_max, 5),
            "ratio_raw": round(e2_raw_max / max(diag_raw, 1e-300), 5), "chi_p_ratio_raw": round(float(e2_raw_arr[-1]) / max(diag_raw, 1e-300), 5),
            "rstar_m_true": round(float(m_true[i_star]), 4), "rstar_mps": round(1.0 / max(float(m_true[i_star]), 1e-300), 5),
            "rstar_norm_raw": round(float(norm_raw[i_star]), 5), "u_domains": dict(map(_u_dom, (4, 8, 16))),
            "by_eta": list(map(_one_eta, etas)),
        }
    return {"regime": name, "p": p, "alpha": alpha, "B": b_s, "n_b": ord_g, "rows": list(map(_one_a, a_vals))}


def _ml_extract_u_witness_np(name: str, p: int, alpha: float, b_s: int, a_s: int, k_min: int, s_mult: float, s_pad: int) -> Dict[str, object]:
    pb, live_b, em, ord_g = _ml_char_table_np(p, b_s); y_star = (-pow(p - 2, -1, pb)) % pb
    one_b = np.zeros(pb, dtype=np.float64); one_b[live_b] = 1.0; half = ord_g // 2
    s_max = int(math.ceil(a_s * s_mult)) + s_pad; pk = p ** (a_s + b_s + 1); rs = np.arange(pk, dtype=np.int64); lt = rs[(rs % p) != 0]
    m1 = _ml_rs_dp_np(p, alpha, a_s, b_s, one_b, s_max)[lt, :]; hf = m1.sum(axis=1)
    s_arr = np.arange(0, s_max + 1, dtype=np.float64)
    w_s = ((float(p) * (1.0 - 2.0 ** (-alpha))) ** a_s) * (2.0 ** (-alpha * (s_arr - float(a_s))))
    s_min_all = np.argmax(m1 > 1e-18, axis=1); m_true = hf / np.maximum(w_s[s_min_all], 1e-300)
    def _one_ck(k: int) -> "np.ndarray":
        ck = np.zeros(pb, dtype=np.complex128); ck[live_b] = np.exp(2j * math.pi * k * em[live_b] / ord_g)
        return _ml_rs_dp_np(p, alpha, a_s, b_s, ck, s_max)[lt, :].sum(axis=1)
    chi_h = tuple(map(_one_ck, range(1, half + 1)))
    chi_full = np.zeros((ord_g, lt.shape[0]), dtype=np.complex128); chi_full[0] = hf
    chi_full[1 : half + 1] = np.stack(chi_h, axis=0)
    chi_full[half + 1 :] = np.conj(np.stack(chi_h[: ord_g - 1 - half][::-1], axis=0))
    norm_full = np.abs(chi_full[1:]).max(axis=0) / np.maximum(hf, 1e-300)
    mk = m_true >= float(k_min); iw = int(np.where(mk)[0][int(np.argmax(norm_full[mk]))])
    u_mat = np.exp(2j * math.pi * np.outer(np.arange(ord_g), em[live_b]) / ord_g)
    nu_w = (u_mat.conj().T @ chi_full[:, iw]).real / (float(ord_g) * max(float(hf[iw]), 1e-300))
    top4 = list(map(lambda j: {"u": int(live_b[j]), "share": round(float(nu_w[j]), 5)}, np.argsort(nu_w)[::-1][:4]))
    y_idx = np.where(live_b == y_star)[0]
    return {"regime": name, "A": a_s, "B": b_s, "k_min": k_min, "r_worst": int(lt[iw]), "r_worst_mod_pb": int(lt[iw]) % pb, "y_star_mod_pb": y_star, "h_full": round(float(hf[iw]), 5), "s_min": int(s_min_all[iw]), "m_true": round(float(m_true[iw]), 4), "max_norm": round(float(norm_full[iw]), 5), "y_star_share": round(float(nu_w[int(y_idx[0])]), 5) if y_idx.size > 0 else 0.0, "top4_u": top4}


def _k1_stdlib_exact_checks(max_r_p3: int) -> Dict[str, object]:
    eng = SymbolicKirchhoffOperatorEngine(c_offset=1)
    h1_3 = {1: Fraction(2, 3), 2: Fraction(4, 3)}
    def _adv_3(st: Tuple[Dict[int, Fraction], Tuple[Dict[str, object], ...]], r: int):
        prev, rows = st; cur = exact_cycle_sum_step_frac(3, 1, r, prev, Fraction(1, 2), Fraction(3, 2)); pm1 = 3 ** (r - 1)
        ferr = max(map(lambda u: abs((cur[u] + cur[u + pm1] + cur[u + 2 * pm1]) / 3 - prev[u]), prev))
        rats = tuple(map(lambda x: cur[x] / prev[x % pm1], cur)); mn, mx = min(rats), max(rats)
        peq = max(map(lambda x: abs(cur[x] - eng.exact_martingale_weights(r)[x]), cur)) if r <= 3 else Fraction(0)
        return (cur, rows + ({"r": r, "fib_err": str(ferr), "parity_err": str(peq), "min_rat": float(mn), "max_rat": float(mx), "ok": (ferr == 0 and peq == 0 and mn >= Fraction(2, 7) and mx <= Fraction(11, 7))},))
    h_top3, rows3 = reduce(_adv_3, range(2, max_r_p3 + 1), (h1_3, ()))
    h2_3 = exact_cycle_sum_step_frac(3, 1, 2, h1_3, Fraction(1, 2), Fraction(3, 2))
    h3_3 = exact_cycle_sum_step_frac(3, 1, 3, h2_3, Fraction(1, 2), Fraction(3, 2))
    # Exact p=5, alpha=1 level 1->2 sibling check
    h1_5 = {1: Fraction(4, 15), 2: Fraction(8, 15), 4: Fraction(16, 15), 3: Fraction(32, 15)}
    h2_5 = exact_cycle_sum_step_frac(5, 1, 2, h1_5, Fraction(1, 2), Fraction(5, 2))
    ferr_5 = max(map(lambda u: abs(sum(map(lambda j: h2_5[u + 5 * j], range(5)), Fraction(0)) / 5 - h1_5[u]), h1_5))
    # Exact K-R3 stopping-set inequality on p=3, r=3: sum_{B} h3 == card * mean
    live3 = coprime_mod_p(3, 3); mean3 = sum(map(lambda x: h3_3[x], live3), Fraction(0)) / len(live3)
    stop_ok = (mean3 == 1) and all(map(lambda x: h3_3[x] >= Fraction(2, 7) * h2_3[x % 9], live3))
    # Exact K1-c shell scaling (h_r(2u) / h_r(u) == 2 for u === 1 mod 3) & odometer coarse annihilation
    sc_err = max(map(lambda u: abs(h3_3[(2 * u) % 27] - 2 * h3_3[u]), filter(lambda u: u % 3 == 1, live3)))
    cyc3 = reduce(lambda a, _i: a + ((4 * a[-1] + 1) % 27,), range(26), (0,))
    def _ann_err(rc: int) -> Fraction:
        hr_c = h1_3 if rc == 1 else h2_3; L = 3 ** rc; mod_c = 3 ** rc
        def _at(i: int) -> Fraction:
            win = tuple(filter(lambda x: x % 3 != 0, map(lambda j: cyc3[(i + j) % 27], range(L))))
            lhs = sum(map(lambda x: h3_3[x], win), Fraction(0)) / len(win) - 1
            rhs = sum(map(lambda x: h3_3[x] - hr_c[x % mod_c], win), Fraction(0)) / len(win)
            return abs(lhs - rhs)
        return max(map(_at, range(27)))
    ann_err = max(_ann_err(1), _ann_err(2))
    # Exact discrete layer-cake identity on h2_3 for f(x) = x
    svals = tuple(sorted(set(h2_3.values()))); live2 = coprime_mod_p(3, 2)
    lc_sum = sum(map(lambda i: (svals[i] - (svals[i - 1] if i > 0 else Fraction(0))) * sum(map(lambda x: 1 if h2_3[x] >= svals[i] else 0, live2)), range(len(svals))), Fraction(0))
    lc_err = abs(lc_sum - sum(map(lambda x: h2_3[x], live2), Fraction(0)))
    ok = all(map(lambda r: bool(r["ok"]), rows3)) and (ferr_5 == 0) and stop_ok and (sc_err == 0) and (ann_err == 0) and (lc_err == 0)
    return {"p3_tower_rows": list(rows3), "p5_l2_fib_err": str(ferr_5), "cf_stop_ok": stop_ok, "shell_scale_err": str(sc_err), "odom_ann_err": str(ann_err), "layer_cake_err": str(lc_err), "all_ok": ok}


__all__ = [
    "PillaiFinitenessAndSuperBlockEngine",
    "alt_run_count",
    "is_strict_ballot_word",
    "regime_b_superblock_seed",
    "shortcut_parity_word",
    "super_block_count",
]

# APAF Bioinformatics | disjoint_pillai_superblock_ops.py | Approved | 2026-12-25
