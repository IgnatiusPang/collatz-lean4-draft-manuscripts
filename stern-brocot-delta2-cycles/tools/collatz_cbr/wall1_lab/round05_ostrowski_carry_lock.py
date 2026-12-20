"""Round 5 (Sub-wall C / Baby Problem A): Ostrowski convergent-block carry-locking triage.

Decomposes `C_L(w)` along Ostrowski numeration blocks aligned to `log_2(3)` continued-fraction
convergent denominators (`q_n = 1, 2, 5, 12, 41, 53, 306, 665`):
1. `OstrowskiSymbolicEngine`: Ostrowski admissibility, `C_L(w)` odd-to-odd block reconstruction,
   Christoffel morphism telescoping, quotient-carry laws, and exact scale-balanced centred
   reflection `sigma_r^{(+c)} + sigma_r^{(-c)} == 0`.
2. Orbit corpus across `L in [6B, 21B]`: `3x+1` champions `27..2081751768559`, canonical
   aperiodic foils (`3x-1@11025`, `3x-23@4351`, `3x+5@123`, `3x+13@19`), four primitive deep
   `m > 306` foils, `Foil 3` translated-shell control, and matched random odd words.
3. Tree-wide `C_L^{aper}` & `L = 7..16` stress test (uniform `>= 256`-leaf sampling at `L=15,16`,
   explicit free-depth flags at `L in {6, 9, 11, 14}`).
4. Rapid-triage specs: `R05-OSTR-CENTRED-LOCK`, `R05-OSTR-BIN-CASCADE`, `R05-OSTR-LOWZ-TUBE`.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, repeat
import math
import random
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .domain_base import word_c_from_bits
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    BaseSymbolicTriageEngine,
    CANONICAL_APER_FOILS_4,
    CANONICAL_CHAMPIONS_8,
    DEEP_PRIMITIVE_FOILS_4,
    FREE_BALLOT_DEPTHS,
    NEG1_CYCLE_POLES,
    excised_aperiodic_leaves,
    mean_float as _mean_f,
)
from .math_primitives import Base3BitOps
from .models import ShortcutMap
from .rapid_triage import TriageHypothesisSpec, TriageMetric
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    import sympy as sp
else:  # pragma: no cover - verified via dual-interpreter runs
    sp = None

_BIT_OPS = Base3BitOps()

# `(n, a_n, q_n, p_n, a_{n+1})` for `log_2(3) = [1; 1, 1, 2, 2, 3, 1, 5, 2, 23, ...]`.
LOG2_3_CF_CONVERGENTS: Tuple[Tuple[int, int, int, int, int], ...] = (
    (1, 1, 1, 2, 1), (2, 1, 2, 3, 2), (3, 2, 5, 8, 2), (4, 2, 12, 19, 3),
    (5, 3, 41, 65, 1), (6, 1, 53, 84, 5), (7, 5, 306, 485, 2), (8, 2, 665, 1054, 23),
)
_CONV_BY_Q: Dict[int, Tuple[int, int, int, int, int]] = dict(map(lambda r: (r[2], r), LOG2_3_CF_CONVERGENTS))
_CONV_BY_N: Dict[int, Tuple[int, int, int, int, int]] = dict(map(lambda r: (r[0], r), LOG2_3_CF_CONVERGENTS))

ROUND05_CHAMPIONS: Tuple[Tuple[int, str], ...] = CANONICAL_CHAMPIONS_8
ROUND05_CANONICAL_FOILS: Tuple[Tuple[int, int, int, str], ...] = CANONICAL_APER_FOILS_4
ROUND05_DEEP_PRIMITIVE_FOILS: Tuple[Tuple[int, int, int, str], ...] = DEEP_PRIMITIVE_FOILS_4
EXC_NEG1_CYCLE: frozenset = NEG1_CYCLE_POLES
FREE_DEPTHS_R05: frozenset = FREE_BALLOT_DEPTHS
_Q_TARGETS: Tuple[int, ...] = (1, 2, 5, 12, 41, 53, 306)


def _exact_ratio_centred(num_val: int, den_val: int) -> float:
    """Compute `(2 * num_val / den_val) - 1.0` without float overflow on huge integers."""
    if den_val <= 0:
        return 0.0
    return float((num_val << 54) // den_val) / float(1 << 53) - 1.0


def _sign_f(val: float) -> int:
    return 1 if val > 0.0 else (-1 if val < 0.0 else 0)





def ostrowski_decompose_m(m_val: int) -> Tuple[Tuple[Tuple[int, int, int, int], ...], int]:
    """Return greedy MSB-first Ostrowski representation `(n, q_n, p_n, d_n)` of `m_val` and viols."""
    m_i = int(m_val)
    if m_i < 0:
        raise ValueError(f"m_val must be non-negative, got {m_i}")

    def _step(
        acc: Tuple[int, Tuple[Tuple[int, int, int, int], ...], Dict[int, int]],
        row: Tuple[int, int, int, int, int],
    ) -> Tuple[int, Tuple[Tuple[int, int, int, int], ...], Dict[int, int]]:
        rem, out, dmap = acc
        n_idx, _an, q_n, p_n, _anext = row
        d_n = rem // q_n
        nxt_map = dict(dmap)
        nxt_map[n_idx] = d_n
        nxt_out = out + ((n_idx, q_n, p_n, d_n),) if d_n > 0 else out
        return (rem - d_n * q_n, nxt_out, nxt_map)

    rem_f, digits, dmap = reduce(_step, tuple(reversed(LOG2_3_CF_CONVERGENTS)), (m_i, (), {}))
    viols = 0 if (rem_f == 0 and sum(map(lambda t: t[1] * t[3], digits)) == m_i) else 1

    def _check_admiss(v_acc: int, row: Tuple[int, int, int, int, int]) -> int:
        n_idx, _an, _qn, _pn, a_next = row
        d_n, d_prev = dmap.get(n_idx, 0), dmap.get(n_idx - 1, 0)
        return v_acc + int(d_n < 0 or d_n > a_next) + int(n_idx >= 2 and d_n == a_next and d_prev != 0)

    return (digits, reduce(_check_admiss, LOG2_3_CF_CONVERGENTS, viols))


def ostrowski_block_partition(
    bits: Tuple[int, ...],
    mode: str = "greedy_msb",
    q_target: int | None = None,
) -> Tuple[Tuple[Dict[str, object], ...], int]:
    """Partition `bits` at odd-to-odd Ostrowski boundaries and verify exact `C_L(w)` sum."""
    l_tot = len(bits)
    ones_pos = tuple(filter(lambda i: bits[i] == 1, range(l_tot)))
    m_tot = len(ones_pos)
    if m_tot == 0:
        return ((), 0)
    if mode in ("greedy_msb", "greedy_lsb"):
        digits, v_dec = ostrowski_decompose_m(m_tot)
        seq = tuple(chain.from_iterable(map(lambda t: tuple(repeat((t[0], t[1], t[2]), t[3])), digits)))
        if mode == "greedy_lsb":
            seq = tuple(reversed(seq))
    elif mode == "uniform_qn":
        if q_target is None or q_target not in _CONV_BY_Q:
            raise ValueError(f"Unsupported q_target: {q_target}")
        row = _CONV_BY_Q[q_target]
        seq, v_dec = tuple(repeat((row[0], row[2], row[3]), m_tot // q_target)), 0
    else:
        raise ValueError(f"Unsupported Ostrowski partition mode: {mode}")

    if not seq:
        return ((), v_dec)
    m_cov = sum(map(lambda t: t[1], seq))
    t_end = l_tot if m_cov == m_tot else ones_pos[m_cov]

    def _build_blk(
        acc: Tuple[int, int, Tuple[Dict[str, object], ...]],
        item: Tuple[int, Tuple[int, int, int]],
    ) -> Tuple[int, int, Tuple[Dict[str, object], ...]]:
        r_idx, (n_idx, q_r, p_r) = item
        t_prev, m_prev, out = acc
        m_next = m_prev + q_r
        t_next = t_end if r_idx == len(seq) - 1 else ones_pos[m_next]
        u_sub = bits[t_prev:t_next]
        blk: Dict[str, object] = {
            "r_idx": r_idx, "n_idx": n_idx, "q_r": q_r, "p_r": p_r,
            "t_start": t_prev, "t_end": t_next, "ell_r": t_next - t_prev,
            "m_start": m_prev, "m_end": m_next, "subword": u_sub, "c_sub": word_c_from_bits(u_sub, 3),
        }
        return (t_next, m_next, out + (blk,))

    _tf, _mf, blocks = reduce(_build_blk, enumerate(seq), (0, 0, ()))
    recon = sum(map(lambda b: (3 ** (m_cov - int(b["m_end"]))) * (1 << int(b["t_start"])) * int(b["c_sub"]), blocks))
    m_viols = 0 if all(map(lambda b: sum(b["subword"]) == int(b["q_r"]), blocks)) else 1  # type: ignore[arg-type]
    return (blocks, v_dec + m_viols + int(recon != word_c_from_bits(bits[:t_end], 3)))


def step_aligned_pn_windows(bits: Tuple[int, ...], p_target: int) -> Tuple[Tuple[int, ...], ...]:
    """Slice `bits` into consecutive non-overlapping step windows of exact length `p_target`."""
    p_i = int(p_target)
    return () if p_i <= 0 else tuple(map(lambda k: bits[k * p_i : (k + 1) * p_i], range(len(bits) // p_i)))


def christoffel_word_convergent(n_idx: int) -> Tuple[Tuple[int, ...], int]:
    """Return convergent Sturmian word `w_n` (`w_0=(1,), w_1=(1,0), w_{k+1}=w_k^{a_{k+1}} w_{k-1}`)."""
    target = int(n_idx)
    if target < 0 or target > 7:
        raise ValueError(f"Supported convergent index range is 0..7, got {target}")
    if target == 0:
        return ((1,), 0)
    if target == 1:
        return ((1, 0), 0)

    def _step(acc: Tuple[Tuple[int, ...], Tuple[int, ...], int], k_idx: int) -> Tuple[Tuple[int, ...], Tuple[int, ...], int]:
        w_prev, w_cur, viols = acc
        _n, _an, q_k, p_k, a_next = _CONV_BY_N[k_idx]
        w_nxt = (w_cur * a_next) + w_prev
        q_p = 1 if k_idx == 1 else _CONV_BY_N[k_idx - 1][2]
        geom = (3 ** (a_next * q_k) - (1 << (a_next * p_k))) // (3 ** q_k - (1 << p_k))
        c_pred = (3 ** q_p) * geom * word_c_from_bits(w_cur, 3) + (1 << (a_next * p_k)) * word_c_from_bits(w_prev, 3)
        q_n, p_n = _CONV_BY_N[k_idx + 1][2], _CONV_BY_N[k_idx + 1][3]
        ok = (word_c_from_bits(w_nxt, 3) == c_pred and len(w_nxt) == p_n and sum(w_nxt) == q_n and w_nxt[0] == 1)
        return (w_cur, w_nxt, viols + int(not ok))

    return reduce(_step, range(1, target), ((1,), (1, 0), 0))[1:]  # type: ignore[return-value]


def _trace_orbit_states_and_bits(
    a_val: int, c_val: int, x0: int, max_steps: int = 900,
) -> Tuple[Tuple[int, ...], Tuple[int, ...], int, int]:
    """Return `(aper_bits, aper_states, ballot_L, aper_L)` for `(a_val, c_val, x0)`."""
    smap = ShortcutMap(a_val, c_val)

    def _step(
        acc: Tuple[int, int, bool, bool, set, Tuple[int, ...], Tuple[int, ...], int, int], t_idx: int,
    ) -> Tuple[int, int, bool, bool, set, Tuple[int, ...], Tuple[int, ...], int, int]:
        x_cur, m_cur, alive_b, alive_a, seen, bits_a, states_a, bl_cur, al_cur = acc
        if not alive_b:
            return acc
        bit_t = x_cur & 1
        x_nxt, m_nxt = smap.step(x_cur), m_cur + bit_t
        if x_nxt <= 0 or (a_val ** m_nxt) <= (1 << t_idx):
            return (x_nxt, m_nxt, False, False, seen, bits_a, states_a, bl_cur, al_cur)
        is_new = x_nxt not in seen
        seen_nxt = set(seen)
        seen_nxt.add(x_nxt)
        if alive_a and is_new:
            return (x_nxt, m_nxt, True, True, seen_nxt, bits_a + (bit_t,), states_a + (x_nxt,), t_idx, t_idx)
        return (x_nxt, m_nxt, True, False, seen_nxt, bits_a, states_a, t_idx, al_cur)

    res = reduce(_step, range(1, max_steps + 1), (x0, 0, True, True, {x0}, (), (x0,), 0, 0))
    return (res[5], res[6], res[7], res[8])


def ostrowski_block_carry_trace(
    bits: Tuple[int, ...], x0: int, c_val: int, blocks: Tuple[Dict[str, object], ...],
) -> Dict[str, object]:
    """Compute exact inter-block Ostrowski quotient-carry trace and centred reflection checks."""
    del bits
    n_blk = len(blocks)
    if n_blk < 2:
        return {
            "n_blocks": n_blk, "n_boundaries": 0, "mean_sigma_centred": 0.0,
            "mean_parity_coherence": 0.0, "mean_excess_resonance": 0.0,
            "mean_triple_coherence": 0.0, "zero_quotient_frac": 0.0,
            "mean_even_sign_prod": 0.0, "uncentred_sign_bias": 0.0, "sigmas": (), "exact_viols": 0,
        }
    states = ShortcutMap(3, c_val).iterate(x0, int(blocks[-1]["t_end"]))

    def _blk_vars(b: Dict[str, object]) -> Dict[str, int]:
        t0, ell_r = int(b["t_start"]), int(b["ell_r"])
        m_r, c_sub = int(b["m_end"]) - int(b["m_start"]), int(b["c_sub"])
        p2, p3, y0 = 1 << ell_r, 3 ** m_r, states[t0]
        inv3 = pow(p3, -1, p2)
        z_c, z_n = (-c_val * c_sub * inv3) % p2, (c_val * c_sub * inv3) % p2
        k_c, k_n = (p3 * z_c + c_val * c_sub) >> ell_r, (p3 * z_n - c_val * c_sub) >> ell_r
        bad = int(not (
            (z_c + z_n == p2) and (k_c + k_n == p3) and (z_c == (y0 % p2))
            and ((p3 * z_c + c_val * c_sub) % p2 == 0)
        ))
        return {
            "n_idx": int(b["n_idx"]), "m_r": m_r, "ell_r": ell_r, "p2": p2, "p3": p3,
            "z_c": z_c, "z_n": z_n, "k_c": k_c, "k_n": k_n, "q_c": (y0 - z_c) >> ell_r, "bad": bad,
        }

    bvars = tuple(map(_blk_vars, blocks))
    viols = sum(map(lambda d: d["bad"], bvars))

    def _bnd(r: int) -> Tuple[float, float, float, int, int, int]:
        cur, nxt = bvars[r], bvars[r + 1]
        d_c, d_n = nxt["z_c"] - cur["k_c"], nxt["z_n"] - cur["k_n"]
        bad_q = int(cur["p3"] * cur["q_c"] - nxt["p2"] * nxt["q_c"] != d_c)
        bad_r = int(d_c + d_n != nxt["p2"] - cur["p3"])
        sigma_c = _exact_ratio_centred(nxt["z_c"], nxt["p2"]) - _exact_ratio_centred(cur["k_c"], cur["p3"])
        bad_c = int(
            (2 * nxt["z_c"] - nxt["p2"] + 2 * nxt["z_n"] - nxt["p2"] != 0)
            or (2 * cur["k_c"] - cur["p3"] + 2 * cur["k_n"] - cur["p3"] != 0)
        )
        ex_sgn = 1.0 if cur["p3"] > nxt["p2"] else (-1.0 if cur["p3"] < nxt["p2"] else 0.0)
        return (sigma_c, ((-1) ** cur["n_idx"]) * sigma_c, ex_sgn * sigma_c,
                int(cur["q_c"] == 0 and nxt["q_c"] == 0), _sign_f(float(d_c)), bad_q + bad_r + bad_c)

    bnds = tuple(map(_bnd, range(n_blk - 1)))
    sigmas = tuple(map(lambda t: t[0], bnds))
    even_p = tuple(map(lambda i: float(_sign_f(sigmas[i]) * _sign_f(sigmas[i + 1])), range(len(sigmas) - 1)))
    tri_p = tuple(map(lambda i: float(_sign_f(sigmas[i]) * _sign_f(sigmas[i + 1]) * _sign_f(sigmas[i + 2])), range(len(sigmas) - 2)))
    return {
        "n_blocks": n_blk, "n_boundaries": len(bnds),
        "mean_sigma_centred": _mean_f(sigmas),
        "mean_parity_coherence": _mean_f(tuple(map(lambda t: t[1], bnds))),
        "mean_excess_resonance": _mean_f(tuple(map(lambda t: t[2], bnds))),
        "mean_triple_coherence": _mean_f(tri_p),
        "zero_quotient_frac": float(sum(map(lambda t: t[3], bnds))) / float(len(bnds)),
        "mean_even_sign_prod": _mean_f(even_p),
        "uncentred_sign_bias": _mean_f(tuple(map(lambda t: float(t[4]), bnds))),
        "sigmas": sigmas, "exact_viols": viols + sum(map(lambda t: t[5], bnds)),
    }


def ostrowski_binary_carry_cascade(
    bits: Tuple[int, ...], x0: int, c_val: int, blocks: Tuple[Dict[str, object], ...],
) -> Dict[str, object]:
    """Compute exact Kummer binary carry counts across the Ostrowski block sum for `C_L(w)`."""
    del bits
    if not blocks:
        return {
            "carry_total": 0, "carry_per_bit": 0.0, "carry_per_bit_pop2c": 0.0,
            "carry_unit_c_baseline": 0.0, "carry_excess_vs_unit_c": 0.0, "carry_sym_diff": 0.0, "exact_viols": 0,
        }
    t_end, m_cov = int(blocks[-1]["t_end"]), int(blocks[-1]["m_end"])
    p3_m = 3 ** m_cov
    y_end = ShortcutMap(3, c_val).iterate(x0, t_end)[-1]
    abs_c = abs(int(c_val))
    pop_c = max(1, _BIT_OPS.pop2(abs_c))
    summands = tuple(map(lambda b: (3 ** (m_cov - int(b["m_end"]))) * (1 << int(b["t_start"])) * int(b["c_sub"]), blocks))
    sum_a = sum(summands)
    lhs_ok = (p3_m * x0 + c_val * sum_a) == ((1 << t_end) * y_end)
    if c_val > 0 and y_end >= 0:
        carry_tot = _BIT_OPS.pop2(p3_m * x0) + sum(map(lambda a_r: _BIT_OPS.pop2(abs_c * a_r), summands)) - _BIT_OPS.pop2(y_end)
        carry_u = _BIT_OPS.pop2(p3_m * x0) + sum(map(_BIT_OPS.pop2, summands)) - _BIT_OPS.pop2(p3_m * x0 + sum_a)
    elif y_end >= 0:
        carry_tot = _BIT_OPS.pop2(y_end) + sum(map(lambda a_r: _BIT_OPS.pop2(abs_c * a_r), summands)) - _BIT_OPS.pop2(p3_m * x0)
        if p3_m * x0 > sum_a:
            carry_u = _BIT_OPS.pop2(p3_m * x0 - sum_a) + sum(map(_BIT_OPS.pop2, summands)) - _BIT_OPS.pop2(p3_m * x0)
        else:
            carry_u = carry_tot
    else:
        # Negative endpoint `y_end < 0` (possible for `c <= -23` at small `z_address`): `3^m x0 + 2^L |y_end| = |c| sum_a`.
        carry_tot = _BIT_OPS.pop2(p3_m * x0) + _BIT_OPS.pop2(-y_end) - _BIT_OPS.pop2(abs_c * sum_a)
        carry_u = carry_tot
    inv_t = 1.0 / float(max(1, t_end))
    cpb, cpb_u = float(carry_tot) * inv_t, float(carry_u) * inv_t
    # Symmetric difference `(s_2(3^m x_0) - s_2(|y_end|)) / t_end` removes the trivial `+1.00 * L`
    # bottom-`L` zero-block rearrangement offset separating `c > 0` from `c < 0`.
    sym_d = float(_BIT_OPS.pop2(p3_m * x0) - _BIT_OPS.pop2(abs(y_end))) * inv_t
    return {
        "carry_total": int(carry_tot), "carry_per_bit": cpb, "carry_per_bit_pop2c": cpb / float(pop_c),
        "carry_unit_c_baseline": cpb_u, "carry_excess_vs_unit_c": cpb - cpb_u,
        "carry_sym_diff": sym_d,
        "exact_viols": 0 if (lhs_ok and carry_tot >= 0) else 1,
    }


def _aperiodic_excised_nodes(horizon_l: int, a_val: int, c_val: int) -> Tuple[PrunedTreeNode, ...]:
    """Return `C_L^{aper}` nodes with `1^L` excised for `c=+1` and `{1,5,17}` excised for `c=-1`."""
    return excised_aperiodic_leaves(horizon_l, c_val, a_val=a_val, excise_neg1=True)


def _sym_1k_matched_nodes(horizon_l: int, k_prefix: int, c_val: int) -> Tuple[PrunedTreeNode, ...]:
    """Return `1^K`-excised nodes matched identically for `+1` and `-1` (no asymmetric hole)."""
    pref = (1,) * max(1, min(horizon_l, k_prefix))
    return tuple(filter(lambda nd: nd.coord.word_bits[: len(pref)] != pref, ExactAdelicPrunedTree.build(horizon_l, 3, c_val).aperiodic_leaves))


@dataclass(frozen=True)
class OstrowskiSymbolicResult:
    """Surgical SymPy and exact-integer verification report for Round 5 Ostrowski identities."""

    horizon_l: int
    has_sympy: bool
    ostrowski_admiss_viols: int
    christoffel_telescope_viols: int
    word_c_recon_viols: int
    centred_refl_viols: int
    sympy_matrix_viols: int
    odd_c_nonscalar_frac: float
    n_aper_pos: int
    n_aper_neg: int
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "horizon_l": self.horizon_l, "has_sympy": self.has_sympy,
            "ostrowski_admiss_viols": self.ostrowski_admiss_viols,
            "christoffel_telescope_viols": self.christoffel_telescope_viols,
            "word_c_recon_viols": self.word_c_recon_viols,
            "centred_refl_viols": self.centred_refl_viols,
            "sympy_matrix_viols": self.sympy_matrix_viols,
            "odd_c_nonscalar_frac": round(self.odd_c_nonscalar_frac, 6),
            "n_aper_pos": self.n_aper_pos, "n_aper_neg": self.n_aper_neg,
            "exact_viols": self.exact_viols,
        }


class OstrowskiSymbolicEngine(BaseSymbolicTriageEngine):
    """Surgical `HAS_SYMPY`-guarded verifier for Ostrowski-Christoffel and centred-carry laws."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> OstrowskiSymbolicResult:
        hl = max(6, int(horizon_l))
        admiss_v = sum(map(lambda m: ostrowski_decompose_m(m)[1], range(1, 701)))
        chris_v = sum(map(lambda n: christoffel_word_convergent(n)[1], range(0, 8)))
        pos_nodes = _aperiodic_excised_nodes(hl, 3, 1)
        neg_nodes = _aperiodic_excised_nodes(hl, 3, -1)

        def _check_node(nd: PrunedTreeNode) -> Tuple[int, int, int, int]:
            wb, zv = nd.coord.word_bits, nd.coord.z_address
            blks, v_rec = ostrowski_block_partition(wb, mode="greedy_msb")
            tr = ostrowski_block_carry_trace(wb, zv, 1, blks)
            bc = ostrowski_binary_carry_cascade(wb, zv, 1, blks)
            if len(blks) < 2:
                return (v_rec, int(tr["exact_viols"]) + int(bc["exact_viols"]), 0, 0)
            b0, b1 = blks[0], blks[1]
            p2_0, p2_1 = 1 << int(b0["ell_r"]), 1 << int(b1["ell_r"])
            p3_0 = 3 ** (int(b0["m_end"]) - int(b0["m_start"]))
            inv3_0 = pow(p3_0, -1, p2_0)
            inv3_1 = pow(3 ** (int(b1["m_end"]) - int(b1["m_start"])), -1, p2_1)
            c0, c1 = int(b0["c_sub"]), int(b1["c_sub"])
            d_p = ((-c1 * inv3_1) % p2_1) - ((p3_0 * ((-c0 * inv3_0) % p2_0) + c0) >> int(b0["ell_r"]))
            d_c5 = ((-5 * c1 * inv3_1) % p2_1) - ((p3_0 * ((-5 * c0 * inv3_0) % p2_0) + 5 * c0) >> int(b0["ell_r"]))
            return (v_rec, int(tr["exact_viols"]) + int(bc["exact_viols"]), int(d_c5 != 5 * d_p), 1)

        chks = tuple(map(_check_node, pos_nodes[: min(128, len(pos_nodes))]))
        recon_v, refl_v = sum(map(lambda t: t[0], chks)), sum(map(lambda t: t[1], chks))
        ns_num, ns_den = sum(map(lambda t: t[2], chks)), sum(map(lambda t: t[3], chks))
        sym_v = 0
        if HAS_SYMPY:
            z_s, k_s, p2_s, p3_s, c0_s, c1_s = sp.symbols("z k p2 p3 c0 c1")
            sig_p = (2 * z_s / p2_s - 1) - (2 * k_s / p3_s - 1)
            sig_n = (2 * (p2_s - z_s) / p2_s - 1) - (2 * (p3_s - k_s) / p3_s - 1)
            prod = sp.Matrix([[sp.Integer(3), c1_s], [0, sp.Integer(4)]]) * sp.Matrix([[sp.Integer(9), c0_s], [0, sp.Integer(8)]])
            sym_v += int(sp.simplify(sig_p + sig_n) != 0)
            sym_v += int(sp.simplify(prod[0, 0] - 27) != 0 or sp.simplify(prod[1, 1] - 32) != 0)
            sym_v += int(sp.simplify(prod[0, 1] - (3 * c0_s + 8 * c1_s)) != 0)
        return OstrowskiSymbolicResult(
            horizon_l=hl, has_sympy=HAS_SYMPY, ostrowski_admiss_viols=admiss_v,
            christoffel_telescope_viols=chris_v, word_c_recon_viols=recon_v,
            centred_refl_viols=refl_v, sympy_matrix_viols=sym_v,
            odd_c_nonscalar_frac=(float(ns_num) / float(ns_den)) if ns_den > 0 else 0.0,
            n_aper_pos=len(pos_nodes), n_aper_neg=len(neg_nodes),
            exact_viols=admiss_v + chris_v + recon_v + refl_v + sym_v,
        )


def _eval_orbit_ostrowski_row(label: str, a_val: int, c_val: int, x0: int, max_steps: int = 900) -> Dict[str, object]:
    """Audit one orbit across greedy MSB/LSB, uniform `q_n`, step-aligned `p_n`, and binary cascade."""
    bits, _states, bl_l, al_l = _trace_orbit_states_and_bits(a_val, c_val, x0, max_steps=max_steps)
    b_box, m_tot = x0.bit_length() - 1, sum(bits)
    blks_msb, v_msb = ostrowski_block_partition(bits, mode="greedy_msb")
    blks_lsb, v_lsb = ostrowski_block_partition(bits, mode="greedy_lsb")
    tr_msb = ostrowski_block_carry_trace(bits, x0, c_val, blks_msb)
    tr_lsb = ostrowski_block_carry_trace(bits, x0, c_val, blks_lsb)
    bc_msb = ostrowski_binary_carry_cascade(bits, x0, c_val, blks_msb)

    def _eval_q(q_t: int) -> Tuple[str, Dict[str, object]]:
        if m_tot < 2 * q_t:
            return (f"q{q_t}", {"k": 0, "par": None, "ex": None, "p_dev": None, "viols": 0})
        bq, vq = ostrowski_block_partition(bits, mode="uniform_qn", q_target=q_t)
        tq = ostrowski_block_carry_trace(bits, x0, c_val, bq)
        p_wins = step_aligned_pn_windows(bits, _CONV_BY_Q[q_t][3])
        return (f"q{q_t}", {
            "k": len(bq), "par": round(float(tq["mean_parity_coherence"]), 6),
            "ex": round(float(tq["mean_excess_resonance"]), 6),
            "p_dev": round(_mean_f(tuple(map(lambda w: float(sum(w) - q_t), p_wins))), 4),
            "viols": vq + int(tq["exact_viols"]),
        })

    q_entries = tuple(map(_eval_q, _Q_TARGETS))
    viols = v_msb + v_lsb + int(tr_msb["exact_viols"]) + int(tr_lsb["exact_viols"]) + int(bc_msb["exact_viols"]) + sum(map(lambda kv: int(kv[1]["viols"]), q_entries))
    return {
        "label": label, "c_val": c_val, "gcd_x_c": math.gcd(x0, abs(c_val)),
        "B": b_box, "ballot_L": bl_l, "aper_L": al_l, "in_6B_21B": (6 * b_box <= al_l <= 21 * b_box),
        "m_aper": m_tot, "msb_k": int(tr_msb["n_blocks"]),
        "msb_sigma": round(float(tr_msb["mean_sigma_centred"]), 6),
        "msb_par": round(float(tr_msb["mean_parity_coherence"]), 6),
        "msb_ex": round(float(tr_msb["mean_excess_resonance"]), 6),
        "msb_tri": round(float(tr_msb["mean_triple_coherence"]), 6),
        "msb_even": round(float(tr_msb["mean_even_sign_prod"]), 6),
        "msb_unc": round(float(tr_msb["uncentred_sign_bias"]), 6),
        "msb_zq": round(float(tr_msb["zero_quotient_frac"]), 6),
        "lsb_par": round(float(tr_lsb["mean_parity_coherence"]), 6),
        "lsb_ex": round(float(tr_lsb["mean_excess_resonance"]), 6),
        "bin_cpb": round(float(bc_msb["carry_per_bit"]), 6),
        "bin_cpb_pop2c": round(float(bc_msb["carry_per_bit_pop2c"]), 6),
        "bin_exc_unitc": round(float(bc_msb["carry_excess_vs_unit_c"]), 6),
        "bin_sym_diff": round(float(bc_msb["carry_sym_diff"]), 6),
        "uniform_qn": dict(q_entries), "exact_viols": viols,
    }


def _eval_tree_horizon_ostrowski(horizon_l: int, sample_cap: int = 256, seed: int = 42) -> Dict[str, object]:
    """Audit tree-wide `C_L^{aper}` Ostrowski carry coherence at `horizon_l` (sampled if large)."""
    rng = random.Random(seed + horizon_l * 131)

    def _sample(nodes: Tuple[PrunedTreeNode, ...]) -> Tuple[PrunedTreeNode, ...]:
        return nodes if len(nodes) <= sample_cap else tuple(map(lambda i: nodes[i], rng.sample(range(len(nodes)), sample_cap)))

    def _agg(nodes: Tuple[PrunedTreeNode, ...], c_val: int, low_z_only: bool) -> Tuple[float, float, float, int, int]:
        z_cut = 1 << max(2, horizon_l // 2)
        chosen = tuple(filter(lambda nd: nd.coord.z_address < z_cut, nodes)) if low_z_only else nodes
        if not chosen:
            return (0.0, 0.0, 0.0, 0, 0)

        def _one(nd: PrunedTreeNode) -> Tuple[float, float, float, int]:
            wb, zv = nd.coord.word_bits, nd.coord.z_address
            blks, vr = ostrowski_block_partition(wb, mode="greedy_msb")
            tr = ostrowski_block_carry_trace(wb, zv, c_val, blks)
            bc = ostrowski_binary_carry_cascade(wb, zv, c_val, blks)
            return (float(tr["mean_parity_coherence"]), float(tr["mean_excess_resonance"]),
                    float(bc["carry_sym_diff"]), vr + int(tr["exact_viols"]) + int(bc["exact_viols"]))

        rows = tuple(map(_one, chosen))
        return (_mean_f(tuple(map(lambda t: t[0], rows))), _mean_f(tuple(map(lambda t: t[1], rows))),
                _mean_f(tuple(map(lambda t: t[2], rows))), len(rows), sum(map(lambda t: t[3], rows)))

    def _agg_rand(nodes: Tuple[PrunedTreeNode, ...]) -> Tuple[float, float, float, int]:
        if not nodes:
            return (0.0, 0.0, 0.0, 0)
        mod_l = 1 << horizon_l

        def _one_r(nd: PrunedTreeNode) -> Tuple[float, float, float, int]:
            rx = random.Random(seed + nd.coord.z_address * 17 + horizon_l).randrange(1, mod_l, 2)
            rbits = tuple(ShortcutMap(3, 1).orbit(rx, horizon_l).word.as_tuple)
            rblks, vr = ostrowski_block_partition(rbits, mode="greedy_msb")
            tr = ostrowski_block_carry_trace(rbits, rx, 1, rblks)
            bc = ostrowski_binary_carry_cascade(rbits, rx, 1, rblks)
            return (float(tr["mean_parity_coherence"]), float(tr["mean_excess_resonance"]),
                    float(bc["carry_sym_diff"]), vr + int(tr["exact_viols"]) + int(bc["exact_viols"]))

        rows = tuple(map(_one_r, nodes))
        return (_mean_f(tuple(map(lambda t: t[0], rows))), _mean_f(tuple(map(lambda t: t[1], rows))),
                _mean_f(tuple(map(lambda t: t[2], rows))), sum(map(lambda t: t[3], rows)))

    k_pref = max(3, horizon_l // 2)
    pos_ap, neg_ap = _sample(_aperiodic_excised_nodes(horizon_l, 3, 1)), _sample(_aperiodic_excised_nodes(horizon_l, 3, -1))
    neg_1k = _sample(_sym_1k_matched_nodes(horizon_l, k_pref, -1))
    f5_ap, f23_ap, f13_ap = _sample(_aperiodic_excised_nodes(horizon_l, 3, 5)), _sample(_aperiodic_excised_nodes(horizon_l, 3, -23)), _sample(_aperiodic_excised_nodes(horizon_l, 3, 13))
    p_a, n_a, n1k_a = _agg(pos_ap, 1, False), _agg(neg_ap, -1, False), _agg(neg_1k, -1, False)
    f5_a, f23_a, f13_a = _agg(f5_ap, 5, False), _agg(f23_ap, -23, False), _agg(f13_ap, 13, False)
    r_a = _agg_rand(pos_ap)
    p_l, n_l = _agg(pos_ap, 1, True), _agg(neg_ap, -1, True)
    f5_l, f23_l, f13_l = _agg(f5_ap, 5, True), _agg(f23_ap, -23, True), _agg(f13_ap, 13, True)
    viols = p_a[4] + n_a[4] + n1k_a[4] + f5_a[4] + f23_a[4] + f13_a[4] + r_a[3] + p_l[4] + n_l[4] + f5_l[4] + f23_l[4] + f13_l[4]
    return {
        "L": horizon_l, "is_free_depth": horizon_l in FREE_DEPTHS_R05,
        "n_pos": p_a[3], "n_neg": n_a[3], "n_pos_low": p_l[3],
        "par_pos": round(p_a[0], 6), "par_neg": round(n_a[0], 6), "par_neg_1k": round(n1k_a[0], 6),
        "par_rnd": round(r_a[0], 6), "par_f5": round(f5_a[0], 6), "par_f23": round(f23_a[0], 6), "par_f13": round(f13_a[0], 6),
        "ex_pos": round(p_a[1], 6), "ex_neg": round(n_a[1], 6), "ex_rnd": round(r_a[1], 6),
        "ex_f5": round(f5_a[1], 6), "ex_f23": round(f23_a[1], 6), "ex_f13": round(f13_a[1], 6),
        "bin_pos": round(p_a[2], 6), "bin_neg": round(n_a[2], 6), "bin_rnd": round(r_a[2], 6),
        "bin_f5": round(f5_a[2], 6), "bin_f23": round(f23_a[2], 6), "bin_f13": round(f13_a[2], 6),
        "lowz_par_pos": round(p_l[0], 6), "lowz_par_neg": round(n_l[0], 6),
        "lowz_par_f5": round(f5_l[0], 6), "lowz_par_f23": round(f23_l[0], 6), "lowz_par_f13": round(f13_l[0], 6),
        "exact_viols": viols,
    }


@dataclass(frozen=True)
class OstrowskiCarryLockConfig:
    """Configuration for `OstrowskiCarryLockEngine`."""

    sym_horizon_l: int = 8
    scale_horizons: Tuple[int, ...] = (7, 8, 9, 10, 11, 12, 13, 14, 15, 16)
    sample_cap: int = 256
    include_deep_foils: bool = True
    seed: int = 42


@dataclass(frozen=True)
class OstrowskiCarryLockReport:
    """Full Round 5 audit report across symbolic, orbit, and tree-wide scales."""

    symbolic: OstrowskiSymbolicResult
    champion_rows: Tuple[Dict[str, object], ...]
    canonical_foil_rows: Tuple[Dict[str, object], ...]
    deep_foil_rows: Tuple[Dict[str, object], ...]
    foil3_translated_row: Dict[str, object]
    tree_rows: Tuple[Dict[str, object], ...]
    exact_viols: int
    separates_champions_from_foils: bool
    collatz_conjecture_closed: bool

    def to_dict(self) -> Dict[str, object]:
        return {
            "symbolic": self.symbolic.to_dict(),
            "champion_rows": list(self.champion_rows), "canonical_foil_rows": list(self.canonical_foil_rows),
            "deep_foil_rows": list(self.deep_foil_rows), "foil3_translated_row": dict(self.foil3_translated_row),
            "tree_rows": list(self.tree_rows), "exact_viols": self.exact_viols,
            "separates_champions_from_foils": self.separates_champions_from_foils,
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class OstrowskiCarryLockEngine:
    """Runs Audits 1--3 of Round 5 Ostrowski convergent-block carry-locking triage."""

    @staticmethod
    def run_all(config: OstrowskiCarryLockConfig | None = None) -> Dict[str, object]:
        cfg = config if config is not None else OstrowskiCarryLockConfig()
        sym_res = OstrowskiSymbolicEngine.analyse(cfg.sym_horizon_l)
        champ_rows = tuple(map(lambda it: _eval_orbit_ostrowski_row(it[1], 3, 1, it[0]), ROUND05_CHAMPIONS))
        can_rows = tuple(map(lambda it: _eval_orbit_ostrowski_row(it[3], it[0], it[1], it[2]), ROUND05_CANONICAL_FOILS))
        deep_rows = tuple(map(lambda it: _eval_orbit_ostrowski_row(it[3], it[0], it[1], it[2]), ROUND05_DEEP_PRIMITIVE_FOILS)) if cfg.include_deep_foils else ()
        f3_row = _eval_orbit_ostrowski_row("Foil3_27*(3x+1@703)", 3, 27, 27 * 703)
        tree_rows = tuple(map(lambda hl: _eval_tree_horizon_ostrowski(hl, cfg.sample_cap, cfg.seed), cfg.scale_horizons))
        c_pars = tuple(map(lambda r: float(r["msb_par"]), champ_rows))
        f_pars = tuple(map(lambda r: float(r["msb_par"]), can_rows + deep_rows))
        strict_sep = bool(c_pars and f_pars and (max(c_pars) < min(f_pars) or min(c_pars) > max(f_pars)))
        tot_viols = (
            sym_res.exact_viols + int(f3_row["exact_viols"])
            + sum(map(lambda r: int(r["exact_viols"]), champ_rows + can_rows + deep_rows + tree_rows))
        )
        return OstrowskiCarryLockReport(
            symbolic=sym_res, champion_rows=champ_rows, canonical_foil_rows=can_rows,
            deep_foil_rows=deep_rows, foil3_translated_row=f3_row, tree_rows=tree_rows,
            exact_viols=tot_viols, separates_champions_from_foils=strict_sep, collatz_conjecture_closed=False,
        ).to_dict()


def _eval_r05_spec(horizon_l: int, rand_z: Tuple[int, ...], kind: str) -> TriageMetric:
    row = _eval_tree_horizon_ostrowski(horizon_l, sample_cap=min(256, max(64, len(rand_z) * 2)), seed=42)
    if kind == "centred":
        pv, nv, rv = float(row["par_pos"]), float(row["par_neg"]), float(row["par_rnd"])
        return TriageMetric(horizon_l, pv, nv, rv, 0.5 * (abs(pv) + abs(nv)), {"ex_pos": row["ex_pos"], "ex_neg": row["ex_neg"], "par_f5": row["par_f5"], "exact_viols": row["exact_viols"]})
    if kind == "bin":
        pv, nv, rv = float(row["bin_pos"]), float(row["bin_neg"]), float(row["bin_rnd"])
        return TriageMetric(horizon_l, pv, nv, rv, 0.5 * (pv + nv), {"bin_f5": row["bin_f5"], "bin_f23": row["bin_f23"], "bin_f13": row["bin_f13"], "exact_viols": row["exact_viols"]})
    pv, nv, rv = float(row["lowz_par_pos"]), float(row["lowz_par_neg"]), float(row["par_rnd"])
    return TriageMetric(horizon_l, pv, nv, rv, 0.5 * (abs(pv) + abs(nv)), {"n_pos_low": row["n_pos_low"], "lowz_par_f5": row["lowz_par_f5"], "exact_viols": row["exact_viols"]})


def round05_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return the 3 declarative Round 5 Ostrowski carry-locking rapid-triage specs."""
    return (
        TriageHypothesisSpec(
            "R05-OSTR-CENTRED-LOCK", "C",
            "Scale-balanced centred Ostrowski parity carry coherence on C_L^{aper}",
            True, "larger", lambda hl, _p, _n, rz: _eval_r05_spec(hl, rz, "centred"),
        ),
        TriageHypothesisSpec(
            "R05-OSTR-BIN-CASCADE", "C",
            "Sign-rearrangement-adjusted Kummer binary carry diff (s_2(3^m x_0) - s_2(|y_L|))/L across Ostrowski blocks",
            True, "larger", lambda hl, _p, _n, rz: _eval_r05_spec(hl, rz, "bin"),
        ),
        TriageHypothesisSpec(
            "R05-OSTR-LOWZ-TUBE", "C",
            "Low-z_L conditioned centred Ostrowski carry coherence inside C_L^{aper}",
            True, "larger", lambda hl, _p, _n, rz: _eval_r05_spec(hl, rz, "lowz"),
        ),
    )


class OstrowskiCarryLockAnalyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for Round 5 Ostrowski convergent-block carry locking."""

    def _default_config(self) -> OstrowskiCarryLockConfig:
        return OstrowskiCarryLockConfig()

    def _run_engine(self, config: object) -> object:
        return OstrowskiCarryLockEngine.run_all(config)  # type: ignore[arg-type]

    @property
    def domain_name(self) -> str:
        return "round05_ostrowski_carry_lock"


__all__ = [
    "EXC_NEG1_CYCLE", "FREE_DEPTHS_R05", "LOG2_3_CF_CONVERGENTS",
    "OstrowskiCarryLockAnalyzer", "OstrowskiCarryLockConfig", "OstrowskiCarryLockEngine",
    "OstrowskiCarryLockReport", "OstrowskiSymbolicEngine", "OstrowskiSymbolicResult",
    "ROUND05_CANONICAL_FOILS", "ROUND05_CHAMPIONS", "ROUND05_DEEP_PRIMITIVE_FOILS",
    "christoffel_word_convergent", "ostrowski_binary_carry_cascade",
    "ostrowski_block_carry_trace", "ostrowski_block_partition",
    "ostrowski_decompose_m", "round05_triage_specs", "step_aligned_pn_windows",
]

# APAF Bioinformatics | round05_ostrowski_carry_lock.py | Approved | 2026-12-21
