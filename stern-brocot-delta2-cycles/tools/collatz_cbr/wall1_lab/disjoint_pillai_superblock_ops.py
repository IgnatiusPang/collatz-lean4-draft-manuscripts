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

from functools import reduce
from itertools import product, takewhile
from typing import Dict, List, Optional, Tuple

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


__all__ = [
    "PillaiFinitenessAndSuperBlockEngine",
    "alt_run_count",
    "is_strict_ballot_word",
    "regime_b_superblock_seed",
    "shortcut_parity_word",
    "super_block_count",
]

# APAF Bioinformatics | disjoint_pillai_superblock_ops.py | Approved | 2026-12-24
