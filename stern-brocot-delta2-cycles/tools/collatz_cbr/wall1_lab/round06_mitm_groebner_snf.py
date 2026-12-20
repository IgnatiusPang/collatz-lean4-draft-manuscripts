"""Round 6 (Baby Problem C): coupled `m = 3, 4` nested MITM elimination ideals & SNF torsion.

Zero-loop, Python-3.9.6-safe, `HAS_SYMPY`-guarded primitives for:
1. `nested_mitm_cut_snapshot`: exact cut states `x_{t_j}`, residues `(r_{2,j}, r_{3,j})`, quotients
   `(K_j, P_j)`, exact-lock SNF invariant factor `s_2^{(c)}`, and Plucker defect `D_123`.
2. `exact_sylvester_resultant_int` and `collision_roots_and_poly`: exact integer Sylvester
   resultants (matching `sp.resultant`) and Rabinowitsch collision roots `x_0^{coll}(i, j)`.
3. `exact_snf_invariant_factors` and `veronese_deg2_matrix`: `DomainMatrix` ZZ SNF torsion spectra.
4. `MitmGroebnerSymbolicEngine`: surgical SymPy checks (`groebner`, `resultant`, `invariant_factors`)
   at `L in [7, 10]` certifying universal linear SNF, Plucker reflection, and exact-lock parity.
5. `MitmGroebnerSnfEngine`, `MitmGroebnerSnfAnalyzer`, and `round06_triage_specs`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import combinations, starmap
import math
import operator
import random
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .domain_base import (
    eval_monomial, exact_det_int_fallback,
    monomial_exponents, rref_rank_mod_or_frac, word_c_from_bits,
)
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    BaseSymbolicTriageEngine,
    CANONICAL_APER_FOILS_4,
    CANONICAL_CHAMPIONS_9,
    DEEP_PRIMITIVE_FOILS_4,
    FOIL3_SCALED_27,
    FREE_BALLOT_DEPTHS,
    NEG1_CYCLE_POLES,
    excised_aperiodic_leaves,
    mean_float as _mean_f,
    sample_sequence_seeded,
)
from .grid2d import v2, v3
from .models import ShortcutMap
from .rapid_triage import TriageHypothesisSpec, TriageMetric
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    import sympy as sp
    from sympy.polys.domains import QQ, ZZ
    from sympy.polys.matrices import DomainMatrix
    from sympy.polys.matrices.normalforms import invariant_factors
else:  # pragma: no cover - verified via dual-interpreter runs
    sp = QQ = ZZ = DomainMatrix = invariant_factors = None

ROUND06_CHAMPIONS: Tuple[Tuple[int, str], ...] = CANONICAL_CHAMPIONS_9
ROUND06_CANONICAL_FOILS: Tuple[Tuple[int, int, int, str], ...] = CANONICAL_APER_FOILS_4
ROUND06_DEEP_PRIMITIVE_FOILS: Tuple[Tuple[int, int, int, str], ...] = DEEP_PRIMITIVE_FOILS_4
FOIL3_SCALED_CONTROL: Tuple[int, int, int, str] = FOIL3_SCALED_27
EXC_NEG1_CYCLE: frozenset = NEG1_CYCLE_POLES
FREE_DEPTHS_R06: frozenset = FREE_BALLOT_DEPTHS
_VERONESE_EXPS_4_2: Tuple[Tuple[int, ...], ...] = monomial_exponents(4, 2)
_LOG2_3: float = math.log2(3.0)





def _strip_23_cofactor(val: int) -> int:
    n_abs = abs(int(val))
    if n_abs == 0:
        return 0
    no2 = n_abs >> v2(n_abs)
    return no2 // (3 ** v3(no2))


def _safe_log2_abs(val: int) -> float:
    n_abs = abs(int(val))
    if n_abs == 0:
        return 0.0
    bl = n_abs.bit_length()
    return math.log2(float(n_abs)) if bl <= 60 else float(bl - 53) + math.log2(float(n_abs >> (bl - 53)))


def _gcd_all(vals: Sequence[int]) -> int:
    return int(reduce(math.gcd, map(abs, vals), 0))


def _cut_points(horizon_l: int, x0: int, m_cuts: int, cut_mode: str) -> Tuple[int, ...]:
    l_i, m_i = int(horizon_l), max(3, min(4, int(m_cuts)))
    if l_i <= m_i + 1:
        return tuple(range(1, min(l_i, m_i + 1)))
    if cut_mode == "boundary":
        edge = max(2, min(l_i // 4, max(1, abs(int(x0)).bit_length()) // 2))
        raw = (edge, l_i // 2, l_i - edge) if m_i == 3 else (edge, l_i // 3, (2 * l_i) // 3, l_i - edge)
        uniq = tuple(sorted(set(filter(lambda t: 0 < t < l_i, raw))))
        if len(uniq) == m_i:
            return uniq
    return tuple(map(lambda j: (j * l_i) // (m_i + 1), range(1, m_i + 1)))


def nested_mitm_cut_snapshot(
    bits: Tuple[int, ...], x0: int, c_val: int, m_cuts: int = 3, cut_mode: str = "uniform",
) -> Dict[str, object]:
    """Compute exact `m = 3, 4` nested MITM cut states, SNF `s_2`, and Plucker defect `D_123`."""
    l_i, c_i, x0_i, m_tot = len(bits), int(c_val), int(x0), sum(bits)
    cuts, pow2_l = _cut_points(l_i, x0_i, m_cuts, cut_mode), 1 << l_i

    def _one_cut(t_j: int) -> Dict[str, int]:
        pref, suff = bits[:t_j], bits[t_j:]
        m_j, c_p, c_f = sum(pref), word_c_from_bits(pref, 3), word_c_from_bits(suff, 3)
        pow2_t, pow3_m, mod2 = 1 << t_j, 3 ** m_j, 1 << (l_i - t_j)
        num_x = pow3_m * x0_i + c_i * c_p
        x_t = num_x // pow2_t
        r2 = (-c_i * c_f * pow(pow(3, m_tot - m_j, mod2), -1, mod2)) % mod2
        r3 = (c_i * c_p * pow(pow2_t % pow3_m, -1, pow3_m)) % pow3_m if m_j > 0 else 0
        k_num, p_num = pow3_m * x0_i + c_i * c_p - pow2_t * r2, x_t - r3
        k_j = k_num // pow2_l
        p_j = (p_num // pow3_m) if m_j > 0 else x_t
        viols = int(num_x % pow2_t != 0) + int(k_num % pow2_l != 0) + int(m_j > 0 and p_num % pow3_m != 0)
        return {
            "t": t_j, "m": m_j, "c_p": c_p, "c_f": c_f, "x_t": x_t, "r2": r2, "r3": r3,
            "k_j": k_j, "p_j": p_j, "d_j": pow2_t * r2 - c_i * c_p, "mod2": mod2, "mod3": pow3_m,
            "locked": int(x_t == r2 and x_t == r3 and 0 < x_t < min(mod2, pow3_m)),
            "pos_ok": int(x_t >= 1), "viols": viols,
        }

    c_rows = tuple(map(_one_cut, cuts))
    viols = sum(map(lambda r: r["viols"], c_rows))
    m_lock = tuple(map(lambda r: (r["mod3"], -r["d_j"]), c_rows))
    s1_lock = _gcd_all(tuple(map(lambda r: r["mod3"], c_rows)) + tuple(map(lambda r: r["d_j"], c_rows)))
    pairs = tuple(combinations(range(len(c_rows)), 2))
    minor_gcd = _gcd_all(tuple(map(lambda ij: c_rows[ij[1]]["mod3"] * c_rows[ij[0]]["d_j"] - c_rows[ij[0]]["mod3"] * c_rows[ij[1]]["d_j"], pairs)))
    s2_lock = (minor_gcd // s1_lock) if (s1_lock > 0 and minor_gcd > 0) else 0
    k_gcd = _gcd_all(tuple(map(lambda ij: c_rows[ij[0]]["mod3"] * c_rows[ij[1]]["k_j"] - c_rows[ij[1]]["mod3"] * c_rows[ij[0]]["k_j"], pairs)))
    m1_val = c_rows[0]["m"] if c_rows else 0
    v3_min_k = min(map(lambda r: v3(abs(r["k_j"])) if r["k_j"] != 0 else m1_val, c_rows)) if c_rows else 0
    s2_formula = ((pow2_l * k_gcd) // (3 ** min(m1_val, v3_min_k))) if k_gcd > 0 else 0
    viols += int(s2_lock != s2_formula)
    tau_odd = _strip_23_cofactor(s2_lock)
    r0, r1, r2c = c_rows[0], c_rows[1], c_rows[2]
    a23 = r1["mod3"] * r2c["c_p"] - r2c["mod3"] * r1["c_p"]
    a13 = r0["mod3"] * r2c["c_p"] - r2c["mod3"] * r0["c_p"]
    a12 = r0["mod3"] * r1["c_p"] - r1["mod3"] * r0["c_p"]
    d123 = a23 * (1 << r0["t"]) * r0["r2"] - a13 * (1 << r1["t"]) * r1["r2"] + a12 * (1 << r2c["t"]) * r2c["r2"]
    d123_exp = -pow2_l * (a23 * r0["k_j"] - a13 * r1["k_j"] + a12 * r2c["k_j"])
    viols += int(d123 != d123_exp or d123 % pow2_l != 0)
    plucker_q = d123 // pow2_l
    res_vol_log2 = float(len(c_rows) - 1) * (float(c_rows[-1]["m"]) * _LOG2_3 + float(l_i - c_rows[0]["t"]))
    return {
        "horizon_l": l_i, "m_tot": m_tot, "cuts": cuts, "rows": c_rows, "m_lock": m_lock,
        "s1_lock": s1_lock, "s2_lock": s2_lock, "tau_odd": tau_odd,
        "tau_odd_log2": _safe_log2_abs(tau_odd),
        "v2_excess": (v2(abs(s2_lock)) - l_i) if s2_lock > 0 else -1,
        "v3_s2": v3(abs(s2_lock)) if s2_lock > 0 else -1,
        "alpha_sum": a23 - a13 + a12, "plucker_d123": d123, "plucker_q": plucker_q,
        "plucker_norm": float(plucker_q) / float(max(1, abs(a23) + abs(a13) + abs(a12))),
        "plucker_sign": 1 if plucker_q > 0 else (-1 if plucker_q < 0 else 0),
        "locked_count": sum(map(lambda r: r["locked"], c_rows)),
        "pos_ok_count": sum(map(lambda r: r["pos_ok"], c_rows)),
        "all_r2_pos": all(map(lambda r: r["r2"] > 0, c_rows)),
        "all_r3_pos": all(map(lambda r: r["r3"] > 0, c_rows)),
        "r2_poly": tuple(map(lambda r: r["r2"], c_rows)),
        "r3_poly": tuple(map(lambda r: r["r3"], c_rows)),
        "res_vol_log2": res_vol_log2, "exact_viols": viols,
    }


def _strip_poly_asc(coeffs: Sequence[int]) -> Tuple[int, ...]:
    seq = tuple(map(int, coeffs))
    last_nz = next(filter(lambda i: seq[i] != 0, range(len(seq) - 1, -1, -1)), -1)
    return () if last_nz < 0 else seq[: last_nz + 1]


def exact_sylvester_resultant_int(p_asc: Sequence[int], q_asc: Sequence[int]) -> int:
    """Exact loop-free integer Sylvester resultant matching `sp.resultant` (ascending powers)."""
    p_c, q_c = _strip_poly_asc(p_asc), _strip_poly_asc(q_asc)
    if not p_c or not q_c:
        return 0
    dp, dq = len(p_c) - 1, len(q_c) - 1
    if dp == 0 or dq == 0:
        return 1 if (dp == 0 and dq == 0) else int((p_c[0] ** dq) if dp == 0 else (q_c[0] ** dp))
    p_d, q_d = tuple(reversed(p_c)), tuple(reversed(q_c))
    syl = tuple(map(lambda i: (0,) * i + p_d + (0,) * (dq - 1 - i), range(dq))) + tuple(
        map(lambda i: (0,) * i + q_d + (0,) * (dp - 1 - i), range(dp))
    )
    return int(exact_det_int_fallback(syl))


def exact_snf_invariant_factors(rows: Sequence[Sequence[int]]) -> Tuple[Tuple[int, ...], int, str]:
    """Return `(invariant_factors, rank_qq, backend)` via `DomainMatrix` or stdlib fallback."""
    if not rows:
        return ((), 0, "empty")
    mat = tuple(map(lambda r: tuple(map(int, r)), rows))
    n_rows, n_cols = len(mat), len(mat[0])
    if HAS_SYMPY and DomainMatrix is not None and ZZ is not None and invariant_factors is not None:
        dm = DomainMatrix(list(map(lambda r: list(map(ZZ, r)), mat)), (n_rows, n_cols), ZZ)
        invs = tuple(map(lambda x: abs(int(x)), filter(lambda x: int(x) != 0, invariant_factors(dm))))
        return (invs, len(invs), "sympy_domain_matrix_zz")
    if n_cols == 2:
        g1 = _gcd_all(tuple(map(lambda r: r[0], mat)) + tuple(map(lambda r: r[1], mat)))
        if g1 == 0:
            return ((), 0, "stdlib_2col_snf")
        g2 = _gcd_all(tuple(map(lambda ij: mat[ij[0]][0] * mat[ij[1]][1] - mat[ij[1]][0] * mat[ij[0]][1], combinations(range(n_rows), 2))))
        return (((g1,), 1, "stdlib_2col_snf") if g2 == 0 else ((g1, g2 // g1), 2, "stdlib_2col_snf"))
    rk, _pivs, _det = rref_rank_mod_or_frac(mat, n_cols, mod_p=None)
    return ((), int(rk), "stdlib_rank_only")


def collision_roots_and_poly(bits: Tuple[int, ...], x0: int, c_val: int, cuts: Tuple[int, ...]) -> Dict[str, object]:
    """Exact Rabinowitsch pairwise collision roots `x_0^{coll}(i, j)` & valuations."""
    c_i, x0_i = int(c_val), int(x0)
    data = tuple(map(lambda t: (t, sum(bits[:t]), word_c_from_bits(bits[:t], 3)), (0,) + tuple(cuts)))

    def _pair_root(ij: Tuple[int, int]) -> Tuple[int, int, Fraction | None]:
        t_i, m_i, cp_i = data[ij[0]]
        t_j, m_j, cp_j = data[ij[1]]
        dt = t_j - t_i
        den = (1 << dt) * (3 ** m_i) - (1 << t_i) * (3 ** m_j)
        num = c_i * ((1 << t_i) * cp_j - (1 << dt) * cp_i)
        return (ij[0], ij[1], None if den == 0 else Fraction(num, den))

    roots_raw = tuple(map(_pair_root, combinations(range(len(data)), 2)))
    valid = tuple(filter(lambda r: r[2] is not None, roots_raw))
    pos_r = tuple(filter(lambda r: r[2] is not None and r[2] > 0, valid))
    neg_r = tuple(filter(lambda r: r[2] is not None and r[2] < 0, valid))
    x0_f = Fraction(x0_i, 1)
    dists_all = tuple(map(lambda r: abs(x0_f - r[2]) / max(Fraction(1, 1), x0_f), valid))  # type: ignore[operator]
    min_all = min(dists_all) if dists_all else None
    min_abs_log2 = (
        _safe_log2_abs(min_all.numerator) - _safe_log2_abs(min_all.denominator)
        if (min_all is not None and min_all.numerator > 0)
        else 0.0
    )
    xs = tuple(map(lambda d: (3 ** d[1] * x0_i + c_i * d[2]) // (1 << d[0]), data))
    diffs = tuple(map(lambda ij: xs[ij[1]] - xs[ij[0]], combinations(range(len(xs)), 2)))
    p_coll = int(reduce(operator.mul, diffs, 1))
    return {
        "n_pairs": len(roots_raw), "n_pos_roots": len(pos_r), "n_neg_roots": len(neg_r),
        "pos_root_frac": float(len(pos_r)) / float(max(1, len(valid))),
        "min_abs_rel_log2": min_abs_log2, "is_aper_on_cuts": all(map(lambda d: d != 0, diffs)),
        "p_coll_v2": v2(abs(p_coll)) if p_coll != 0 else -1,
        "p_coll_v3": v3(abs(p_coll)) if p_coll != 0 else -1,
        "p_coll_abs_log2": _safe_log2_abs(p_coll),
    }


def veronese_deg2_matrix(points: Sequence[Sequence[int]]) -> Tuple[Tuple[int, ...], ...]:
    """Build exact integer degree-`<= 2` Veronese matrix (`15` columns for `d = 4` coords)."""
    return tuple(map(lambda pt: tuple(map(lambda ex: eval_monomial(pt, ex), _VERONESE_EXPS_4_2)), points))


def _lin_system_matrices(snap: Dict[str, object], c_val: int) -> Tuple[Tuple[Tuple[int, ...], ...], Tuple[Tuple[int, ...], ...]]:
    rows, pow2_l = snap["rows"], 1 << int(snap["horizon_l"])
    m_cnt = len(rows)  # type: ignore[arg-type]
    m_lin = tuple(map(lambda i: (-int(rows[i]["mod3"]),) + tuple(map(lambda j: pow2_l if j == i else 0, range(m_cnt))), range(m_cnt)))  # type: ignore[index]
    m_aug = tuple(map(lambda i: m_lin[i] + (int(c_val) * int(rows[i]["c_p"]) - (1 << int(rows[i]["t"])) * int(rows[i]["r2"]),), range(m_cnt)))  # type: ignore[index]
    return (m_lin, m_aug)


def _excised_leaves(horizon_l: int, c_val: int, k_match: int | None = None) -> Tuple[PrunedTreeNode, ...]:
    return excised_aperiodic_leaves(horizon_l, c_val, a_val=3, excise_neg1=True, k_prefix=k_match)


def _sample_nodes(nodes: Sequence[PrunedTreeNode], cap: int, seed: int = 42) -> Tuple[PrunedTreeNode, ...]:
    return sample_sequence_seeded(nodes, cap, seed=seed, preserve_order=True)


def _random_odd_control_nodes(horizon_l: int, target_n: int, seed: int) -> Tuple[Tuple[Tuple[int, ...], int], ...]:
    pop = tuple(range(1, 1 << horizon_l, 2))
    chosen = random.Random(seed).sample(pop, min(target_n, len(pop)))
    sm = ShortcutMap(3, 1)
    return tuple(map(lambda z: (sm.orbit(z, horizon_l).word.as_tuple, z), chosen))


@dataclass(frozen=True)
class MitmGroebnerSymbolicResult:
    """Surgical SymPy verification receipt at `L in [7, 10]`."""

    horizon_l: int
    has_sympy: bool
    n_checked_leaves: int
    universal_lin_snf_viols: int
    exact_lock_snf_viols: int
    plucker_refl_viols: int
    groebner_elim_viols: int
    resultant_parity_viols: int
    foil1a_s2_asym_frac: float
    foil1a_res_asym_frac: float
    veronese_pos_rk: int
    veronese_pos_invs_tail: Tuple[int, ...]
    veronese_neg_rk: int
    veronese_rnd_rk: int
    veronese_groebner_len: int
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "horizon_l": self.horizon_l, "has_sympy": self.has_sympy,
            "n_checked_leaves": self.n_checked_leaves,
            "universal_lin_snf_viols": self.universal_lin_snf_viols,
            "exact_lock_snf_viols": self.exact_lock_snf_viols,
            "plucker_refl_viols": self.plucker_refl_viols,
            "groebner_elim_viols": self.groebner_elim_viols,
            "resultant_parity_viols": self.resultant_parity_viols,
            "foil1a_s2_asym_frac": round(self.foil1a_s2_asym_frac, 6),
            "foil1a_res_asym_frac": round(self.foil1a_res_asym_frac, 6),
            "veronese_pos_rk": self.veronese_pos_rk,
            "veronese_pos_invs_tail": list(self.veronese_pos_invs_tail),
            "veronese_neg_rk": self.veronese_neg_rk,
            "veronese_rnd_rk": self.veronese_rnd_rk,
            "veronese_groebner_len": self.veronese_groebner_len,
            "exact_viols": self.exact_viols,
        }


class MitmGroebnerSymbolicEngine(BaseSymbolicTriageEngine):
    """Surgical `HAS_SYMPY`-guarded verifier for Round 6 SNF, resultant, & Groebner identities."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> MitmGroebnerSymbolicResult:
        eff_l = max(7, min(10, int(horizon_l)))
        mod_l = 1 << eff_l
        pos_l = _sample_nodes(_excised_leaves(eff_l, 1), 16, seed=601 + eff_l)
        neg_l = _sample_nodes(_excised_leaves(eff_l, -1), 16, seed=701 + eff_l)
        rnd_p = _random_odd_control_nodes(eff_l, len(pos_l), seed=801 + eff_l)
        t_sym = sp.Symbol("T") if HAS_SYMPY else None

        def _check_leaf(nd: PrunedTreeNode) -> Tuple[int, int, int, int, int, int]:
            bits, zp = nd.coord.word_bits, nd.coord.z_address
            sp3 = nested_mitm_cut_snapshot(bits, zp, 1, 3)
            sn3 = nested_mitm_cut_snapshot(bits, mod_l - zp, -1, 3)
            sp4 = nested_mitm_cut_snapshot(bits, zp, 1, 4)
            v_lin, v_res = 0, 0
            v_lock = int(sp3["exact_viols"]) + int(sn3["exact_viols"]) + int(sp4["exact_viols"])
            v_plk = int(bool(sp3["all_r2_pos"]) and (int(sp3["plucker_d123"]) + int(sn3["plucker_d123"]) != mod_l * int(sp3["alpha_sum"])))
            e3 = (int(sp3["s1_lock"]), int(sp3["s2_lock"])) if int(sp3["s2_lock"]) > 0 else (int(sp3["s1_lock"]),)
            e4 = (int(sp4["s1_lock"]), int(sp4["s2_lock"])) if int(sp4["s2_lock"]) > 0 else (int(sp4["s1_lock"]),)
            v_lock += int(exact_snf_invariant_factors(sp3["m_lock"])[0] != e3) + int(exact_snf_invariant_factors(sp4["m_lock"])[0] != e4)  # type: ignore[arg-type]
            res_p = exact_sylvester_resultant_int(sp3["r3_poly"], sp3["r2_poly"])  # type: ignore[arg-type]
            res_n = exact_sylvester_resultant_int(sn3["r3_poly"], sn3["r2_poly"])  # type: ignore[arg-type]
            if HAS_SYMPY and sp is not None and t_sym is not None:
                ml3, ma3 = _lin_system_matrices(sp3, 1)
                ml4, ma4 = _lin_system_matrices(sp4, 1)
                v_lin += int(exact_snf_invariant_factors(ml3)[0] != (1, mod_l, mod_l) or exact_snf_invariant_factors(ma3)[0] != (1, mod_l, mod_l))
                v_lin += int(exact_snf_invariant_factors(ml4)[0] != (1, mod_l, mod_l, mod_l) or exact_snf_invariant_factors(ma4)[0] != (1, mod_l, mod_l, mod_l))
                pe = lambda seq: sum(map(lambda kc: sp.Integer(kc[1]) * (t_sym ** kc[0]), enumerate(seq)))
                v_res += int(int(sp.resultant(pe(sp3["r3_poly"]), pe(sp3["r2_poly"]), t_sym)) != res_p)  # type: ignore[arg-type]
                v_res += int(int(sp.resultant(pe(sp4["r3_poly"]), pe(sp4["r2_poly"]), t_sym)) != exact_sylvester_resultant_int(sp4["r3_poly"], sp4["r2_poly"]))  # type: ignore[arg-type]
            return (v_lin, v_lock, v_plk, v_res, int(int(sp3["s2_lock"]) != int(sn3["s2_lock"])), int(res_p != res_n))

        chk = tuple(map(_check_leaf, pos_l[:8]))
        nc = max(1, len(chk))
        v_lin_t, v_lock_t = sum(map(lambda c: c[0], chk)), sum(map(lambda c: c[1], chk))
        v_plk_t, v_res_t = sum(map(lambda c: c[2], chk)), sum(map(lambda c: c[3], chk))
        s2_af, res_af = sum(map(lambda c: c[4], chk)) / float(nc), sum(map(lambda c: c[5], chk)) / float(nc)

        v_gb = 0
        if HAS_SYMPY and sp is not None and pos_l:
            s_ref = nested_mitm_cut_snapshot(pos_l[0].coord.word_bits, pos_l[0].coord.z_address, 1, 3)
            rr = s_ref["rows"]
            x0_s, x1_s, x2_s, x3_s, u_s = sp.symbols("x0 x1 x2 x3 u")
            xs_s = (x0_s, x1_s, x2_s, x3_s)
            aff = tuple(map(lambda jr: sp.Integer(1 << int(jr[1]["t"])) * xs_s[jr[0] + 1] - sp.Integer(int(jr[1]["mod3"])) * x0_s - sp.Integer(int(jr[1]["c_p"])), enumerate(rr)))  # type: ignore[arg-type]
            dprod = reduce(operator.mul, map(lambda ij: xs_s[ij[1]] - xs_s[ij[0]], combinations(range(4), 2)), sp.Integer(1))
            gb_qq = sp.groebner(aff + (dprod * u_s - 1,), x1_s, x2_s, x3_s, u_s, x0_s, order="lex", domain=QQ)
            elim = sp.Poly(sp.expand(dprod.subs(list(zip(xs_s[1:], map(lambda r: (sp.Integer(int(r["mod3"])) * x0_s + sp.Integer(int(r["c_p"]))) / sp.Integer(1 << int(r["t"])), rr))))), x0_s)  # type: ignore[arg-type]
            col_inf = collision_roots_and_poly(pos_l[0].coord.word_bits, pos_l[0].coord.z_address, 1, s_ref["cuts"])  # type: ignore[arg-type]
            v_gb = int((not bool(col_inf["is_aper_on_cuts"])) or elim.eval(pos_l[0].coord.z_address) == 0 or len(gb_qq) < 1)

        def _pt4(bits: Tuple[int, ...], z_v: int, c_v: int) -> Tuple[int, ...]:
            rs = nested_mitm_cut_snapshot(bits, z_v, c_v, 3)["rows"]
            return (z_v, int(rs[0]["x_t"]), int(rs[1]["x_t"]), int(rs[2]["x_t"]))  # type: ignore[index]

        vp = veronese_deg2_matrix(tuple(map(lambda n: _pt4(n.coord.word_bits, n.coord.z_address, 1), pos_l)))
        inv_vp, rk_vp, _b1 = exact_snf_invariant_factors(vp)
        _in_n, rk_vn, _b2 = exact_snf_invariant_factors(veronese_deg2_matrix(tuple(map(lambda n: _pt4(n.coord.word_bits, n.coord.z_address, -1), neg_l))))
        _in_r, rk_vr, _b3 = exact_snf_invariant_factors(veronese_deg2_matrix(tuple(map(lambda bz: _pt4(bz[0], bz[1], 1), rnd_p))))
        gb_len = 0
        if HAS_SYMPY and sp is not None and rk_vp < len(_VERONESE_EXPS_4_2) and DomainMatrix is not None:
            dm_v = DomainMatrix(list(map(lambda r: list(map(QQ, r)), vp)), (len(vp), len(_VERONESE_EXPS_4_2)), QQ)
            vs = sp.symbols("z0 z1 z2 z3")
            gens = tuple(map(lambda nsr: sum(map(lambda ce: sp.Rational(int(ce[0].numerator), int(ce[0].denominator)) * reduce(operator.mul, starmap(pow, zip(vs, ce[1])), sp.Integer(1)), zip(nsr, _VERONESE_EXPS_4_2))), dm_v.nullspace().to_list()[:4]))
            gb_len = len(sp.groebner(gens, *vs, order="grevlex", domain=QQ)) if gens else 0

        return MitmGroebnerSymbolicResult(
            horizon_l=eff_l, has_sympy=HAS_SYMPY, n_checked_leaves=len(chk),
            universal_lin_snf_viols=v_lin_t, exact_lock_snf_viols=v_lock_t, plucker_refl_viols=v_plk_t,
            groebner_elim_viols=v_gb, resultant_parity_viols=v_res_t,
            foil1a_s2_asym_frac=s2_af, foil1a_res_asym_frac=res_af,
            veronese_pos_rk=rk_vp, veronese_pos_invs_tail=inv_vp[-3:] if inv_vp else (),
            veronese_neg_rk=rk_vn, veronese_rnd_rk=rk_vr, veronese_groebner_len=gb_len,
            exact_viols=v_lin_t + v_lock_t + v_plk_t + v_res_t + v_gb,
        )


def _eval_tree_cohort(horizon_l: int, items: Sequence[Tuple[Tuple[int, ...], int]], c_val: int, m_cuts: int = 3) -> Dict[str, object]:
    if not items:
        return {"n": 0, "v2_exc_mean": 0.0, "tau_log2_ratio": 0.0, "res_log2_norm": 0.0, "res_vol_exc": 0.0, "plucker_pos_frac": 0.0, "pos_root_frac": 0.0, "p_coll_v2_mean": 0.0, "min_abs_log2": 0.0, "viols": 0}
    l_f = float(horizon_l)

    def _one(bz: Tuple[Tuple[int, ...], int]) -> Tuple[float, float, float, float, float, float, float, float, int]:
        sn = nested_mitm_cut_snapshot(bz[0], bz[1], c_val, m_cuts)
        res_v = exact_sylvester_resultant_int(sn["r3_poly"], sn["r2_poly"])  # type: ignore[arg-type]
        col = collision_roots_and_poly(bz[0], bz[1], c_val, sn["cuts"])  # type: ignore[arg-type]
        r_l2 = _safe_log2_abs(res_v)
        return (
            float(sn["v2_excess"]), float(sn["tau_odd_log2"]) / l_f, r_l2 / l_f,
            (r_l2 - float(sn["res_vol_log2"])) / l_f, float(int(sn["plucker_sign"]) > 0),
            float(col["pos_root_frac"]), float(col["p_coll_v2"]), float(col["min_abs_rel_log2"]),
            int(sn["exact_viols"]),
        )

    rows = tuple(map(_one, items))
    return {
        "n": len(rows), "v2_exc_mean": round(_mean_f(tuple(map(lambda r: r[0], rows))), 4),
        "tau_log2_ratio": round(_mean_f(tuple(map(lambda r: r[1], rows))), 4),
        "res_log2_norm": round(_mean_f(tuple(map(lambda r: r[2], rows))), 4),
        "res_vol_exc": round(_mean_f(tuple(map(lambda r: r[3], rows))), 4),
        "plucker_pos_frac": round(_mean_f(tuple(map(lambda r: r[4], rows))), 4),
        "pos_root_frac": round(_mean_f(tuple(map(lambda r: r[5], rows))), 4),
        "p_coll_v2_mean": round(_mean_f(tuple(map(lambda r: r[6], rows))), 4),
        "min_abs_log2": round(_mean_f(tuple(map(lambda r: r[7], rows))), 4),
        "viols": sum(map(lambda r: r[8], rows)),
    }


def _aperiodic_prefix_bits(a_val: int, c_val: int, x0: int, max_l: int) -> Tuple[Tuple[int, ...], int]:
    orb = ShortcutMap(a_val, c_val).orbit(x0, max_l)
    st, b_d = orb.states, orb.ballot_depth

    def _step(acc: Tuple[frozenset, int, bool], idx: int) -> Tuple[frozenset, int, bool]:
        seen, last_ok, done = acc
        if done or idx > b_d or st[idx] in seen:
            return (seen, last_ok, True)
        return (seen | frozenset((st[idx],)), idx, False)

    _seen, last_len, _done = reduce(_step, range(1, min(b_d, max_l) + 1), (frozenset((st[0],)), 0, False))
    return (orb.word.as_tuple[: max(0, last_len)], max(0, last_len))


def _eval_long_orbit(label: str, a_val: int, c_val: int, x0: int, max_l: int, m_cuts: int, cut_mode: str) -> Dict[str, object]:
    bits, eff_l = _aperiodic_prefix_bits(a_val, c_val, x0, max_l)
    b_bits = max(1, abs(x0).bit_length())
    if eff_l < 16:
        return {"label": label, "c": c_val, "B": b_bits, "L": eff_l, "m": 0, "exact_viols": 0}
    sn = nested_mitm_cut_snapshot(bits, x0, c_val, m_cuts, cut_mode)
    col = collision_roots_and_poly(bits, x0, c_val, sn["cuts"])  # type: ignore[arg-type]
    r_l2 = _safe_log2_abs(exact_sylvester_resultant_int(sn["r3_poly"], sn["r2_poly"]))  # type: ignore[arg-type]
    return {
        "label": label, "c": c_val, "B": b_bits, "L": eff_l, "m": int(sn["m_tot"]),
        "cuts": list(sn["cuts"]), "cut_mode": cut_mode, "m_cuts": m_cuts,  # type: ignore[arg-type]
        "locked": int(sn["locked_count"]), "v2_exc": int(sn["v2_excess"]),
        "tau_log2_ratio": round(float(sn["tau_odd_log2"]) / float(eff_l), 4),
        "res_log2_norm": round(r_l2 / float(eff_l), 4),
        "res_vol_exc": round((r_l2 - float(sn["res_vol_log2"])) / float(eff_l), 4),
        "plucker_sign": int(sn["plucker_sign"]), "pos_root_frac": round(float(col["pos_root_frac"]), 4),
        "p_coll_v2": int(col["p_coll_v2"]), "exact_viols": int(sn["exact_viols"]),
    }


@dataclass(frozen=True)
class MitmGroebnerSnfConfig:
    """Configuration for Round 6 full-scale multi-split SNF / resultant / Groebner triage."""

    sym_horizon_l: int = 8
    tree_horizons: Tuple[int, ...] = (7, 8, 9, 10, 11, 12, 14, 15, 16)
    veronese_horizons: Tuple[int, ...] = (7, 8, 9, 10, 11, 12)
    sample_cap: int = 256
    veronese_cap: int = 24
    max_orbit_l: int = 600
    include_deep_foils: bool = True
    seed: int = 606


@dataclass(frozen=True)
class MitmGroebnerSnfReport:
    """Typed report for Round 6 full-scale audit."""

    exact_viols: int
    symbolic_result: Dict[str, object]
    tree_rows: Tuple[Dict[str, object], ...]
    veronese_rows: Tuple[Dict[str, object], ...]
    orbit_rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols, "collatz_conjecture_closed": False,
            "symbolic_result": self.symbolic_result, "tree_rows": list(self.tree_rows),
            "veronese_rows": list(self.veronese_rows), "orbit_rows": list(self.orbit_rows),
        }


class MitmGroebnerSnfEngine:
    """Full-scale Round 6 engine auditing `m = 3, 4` SNF torsion, resultants, & collision ideals."""

    @staticmethod
    def evaluate(cfg: MitmGroebnerSnfConfig) -> MitmGroebnerSnfReport:
        sym = MitmGroebnerSymbolicEngine.analyse(cfg.sym_horizon_l)

        def _tree_row(h_l: int) -> Dict[str, object]:
            k_match, mod_l = max(2, h_l // 2), 1 << h_l
            pos_n = _sample_nodes(_excised_leaves(h_l, 1), cfg.sample_cap, cfg.seed + h_l)
            neg_n = _sample_nodes(_excised_leaves(h_l, -1), cfg.sample_cap, cfg.seed + 100 + h_l)
            neg1k_n = _sample_nodes(_excised_leaves(h_l, -1, k_match), cfg.sample_cap, cfg.seed + 200 + h_l)
            f23_n = _sample_nodes(_excised_leaves(h_l, -23), cfg.sample_cap, cfg.seed + 300 + h_l)
            p5_n = _sample_nodes(_excised_leaves(h_l, 5), cfg.sample_cap, cfg.seed + 400 + h_l)
            to_it = lambda seq: tuple(map(lambda n: (n.coord.word_bits, n.coord.z_address), seq))
            pos_it = to_it(pos_n)
            c_pos = _eval_tree_cohort(h_l, pos_it, 1, 3)
            c_pos4 = _eval_tree_cohort(h_l, pos_it[: min(64, len(pos_it))], 1, 4)
            c_neg = _eval_tree_cohort(h_l, to_it(neg_n), -1, 3)
            c_n1k = _eval_tree_cohort(h_l, to_it(neg1k_n), -1, 3)
            c_rsc = _eval_tree_cohort(h_l, tuple(map(lambda n: (n.coord.word_bits, (-n.coord.z_address) % mod_l), neg_n)), 1, 3)
            c_f23 = _eval_tree_cohort(h_l, to_it(f23_n), -23, 3)
            c_p5 = _eval_tree_cohort(h_l, to_it(p5_n), 5, 3)
            c_rnd = _eval_tree_cohort(h_l, _random_odd_control_nodes(h_l, len(pos_it), cfg.seed + 500 + h_l), 1, 3)
            rv = sum(map(lambda d: int(d["viols"]), (c_pos, c_pos4, c_neg, c_n1k, c_rsc, c_f23, c_p5)))
            return {
                "L": h_l, "is_free_depth": (h_l in FREE_DEPTHS_R06),
                "pos": c_pos, "pos_m4": c_pos4, "neg": c_neg, "neg_1k": c_n1k,
                "neg_rescaled_c1": c_rsc, "f23": c_f23, "p5": c_p5, "rnd": c_rnd, "exact_viols": rv,
            }

        def _vero_row(h_l: int) -> Dict[str, object]:
            pos_n = _sample_nodes(_excised_leaves(h_l, 1), cfg.veronese_cap, cfg.seed + 700 + h_l)
            neg_n = _sample_nodes(_excised_leaves(h_l, -1), cfg.veronese_cap, cfg.seed + 800 + h_l)
            rnd_it = _random_odd_control_nodes(h_l, len(pos_n), cfg.seed + 900 + h_l)
            pts = lambda it, cv: tuple(map(lambda bz: (lambda rs: (bz[1], int(rs[0]["x_t"]), int(rs[1]["x_t"]), int(rs[2]["x_t"])))(nested_mitm_cut_snapshot(bz[0], bz[1], cv, 3)["rows"]), it))  # type: ignore[index]
            p_in, p_rk, bk = exact_snf_invariant_factors(veronese_deg2_matrix(pts(tuple(map(lambda n: (n.coord.word_bits, n.coord.z_address), pos_n)), 1)))
            n_in, n_rk, _bn = exact_snf_invariant_factors(veronese_deg2_matrix(pts(tuple(map(lambda n: (n.coord.word_bits, n.coord.z_address), neg_n)), -1)))
            r_in, r_rk, _br = exact_snf_invariant_factors(veronese_deg2_matrix(pts(rnd_it, 1)))
            return {
                "L": h_l, "n_rows": len(pos_n), "backend": bk, "pos_rk": p_rk, "neg_rk": n_rk, "rnd_rk": r_rk,
                "pos_s_top_log2": round(_safe_log2_abs(p_in[-1]), 3) if p_in else 0.0,
                "neg_s_top_log2": round(_safe_log2_abs(n_in[-1]), 3) if n_in else 0.0,
                "rnd_s_top_log2": round(_safe_log2_abs(r_in[-1]), 3) if r_in else 0.0,
            }

        tree_rows = tuple(map(_tree_row, cfg.tree_horizons))
        vero_rows = tuple(map(_vero_row, cfg.veronese_horizons))
        champs = tuple(map(lambda sx: (3, 1, sx[0], sx[1]), ROUND06_CHAMPIONS))
        foils = ROUND06_CANONICAL_FOILS + (ROUND06_DEEP_PRIMITIVE_FOILS if cfg.include_deep_foils else ()) + (FOIL3_SCALED_CONTROL,)
        specs = champs + foils
        orbit_rows = (
            tuple(map(lambda s: _eval_long_orbit(s[3], s[0], s[1], s[2], cfg.max_orbit_l, 3, "uniform"), specs))
            + tuple(map(lambda s: _eval_long_orbit(s[3] + "[bnd]", s[0], s[1], s[2], cfg.max_orbit_l, 3, "boundary"), specs))
            + tuple(map(lambda s: _eval_long_orbit(s[3] + "[m4]", s[0], s[1], s[2], cfg.max_orbit_l, 4, "uniform"), champs[:4] + foils[:2]))
        )
        tot_v = sym.exact_viols + sum(map(lambda r: int(r["exact_viols"]), tree_rows)) + sum(map(lambda r: int(r["exact_viols"]), orbit_rows))
        return MitmGroebnerSnfReport(tot_v, sym.to_dict(), tree_rows, vero_rows, orbit_rows)


def _triage_items(tree: ExactAdelicPrunedTree, c_val: int, cap: int = 128) -> Tuple[Tuple[Tuple[int, ...], int], ...]:
    leaves = tree.aperiodic_leaves
    flt = tuple(filter(lambda n: (not all(map(lambda b: b == 1, n.coord.word_bits))) if c_val == 1 else (n.coord.z_address not in EXC_NEG1_CYCLE), leaves))
    return tuple(map(lambda n: (n.coord.word_bits, n.coord.z_address), _sample_nodes(flt, cap, 610 + len(flt))))


def _make_r06_eval(metric_key: str, extra_keys: Tuple[str, ...], use_rescaled_null: bool = False) -> object:
    def _eval(h_l: int, pos_t: ExactAdelicPrunedTree, neg_t: ExactAdelicPrunedTree, null_z: Tuple[int, ...]) -> TriageMetric:
        pos_items = _triage_items(pos_t, 1)
        neg_items = _triage_items(neg_t, -1)
        pos_c = _eval_tree_cohort(h_l, pos_items, 1, 3)
        neg_c = _eval_tree_cohort(h_l, neg_items, -1, 3)
        if use_rescaled_null:
            mod_l = 1 << h_l
            null_c = _eval_tree_cohort(h_l, tuple(map(lambda bz: (bz[0], (-bz[1]) % mod_l), neg_items)), 1, 3)
        else:
            sm = ShortcutMap(3, 1)
            null_c = _eval_tree_cohort(h_l, tuple(map(lambda z: (sm.orbit(z, h_l).word.as_tuple, z), null_z[:64])), 1, 3)
        pv, nv, rv = float(pos_c[metric_key]), float(neg_c[metric_key]), float(null_c[metric_key])
        det: Dict[str, object] = {"exact_viols": int(pos_c["viols"]) + int(neg_c["viols"])}
        _ = tuple(map(lambda k: det.__setitem__(f"pos_{k}", pos_c[k]), extra_keys))
        _ = tuple(map(lambda k: det.__setitem__(f"neg_{k}", neg_c[k]), extra_keys))
        return TriageMetric(horizon_l=h_l, pos_val=pv, neg_val=nv, null_val=rv, abs_collapsed_val=abs(pv), detail=det)
    return _eval


def round06_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return the three Sub-wall C / Baby Problem C Round 6 rapid-triage specs."""
    return (
        TriageHypothesisSpec("R06-MITM-SNF-TORSION", "C", "Exact-lock m=3 SNF non-{2,3} torsion ratio log2(tau_odd)/L on C_L^{aper}", True, "larger", _make_r06_eval("tau_log2_ratio", ("v2_exc_mean",))),  # type: ignore[arg-type]
        TriageHypothesisSpec("R06-MITM-BIRADIX-RES", "C", "Volume-normalised bi-radix resultant excess (log2|Res|-vol)/L vs odd-c rescaled control", True, "larger", _make_r06_eval("res_vol_exc", ("res_log2_norm", "plucker_pos_frac"), use_rescaled_null=True)),  # type: ignore[arg-type]
        TriageHypothesisSpec("R06-MITM-COLL-GROEBNER", "C", "Eliminated Rabinowitsch collision polynomial v_2(P_coll) on C_L^{aper}", True, "larger", _make_r06_eval("p_coll_v2_mean", ("pos_root_frac", "min_abs_log2"))),  # type: ignore[arg-type]
    )


class MitmGroebnerSnfAnalyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for Round 6 coupled `m = 3, 4` MITM Groebner/resultant/SNF triage."""

    def _default_config(self) -> MitmGroebnerSnfConfig:
        return MitmGroebnerSnfConfig()

    def _run_engine(self, config: object) -> object:
        return MitmGroebnerSnfEngine.evaluate(config)  # type: ignore[arg-type]

    @property
    def domain_name(self) -> str:
        return "round06_mitm_groebner_snf"


__all__ = [
    "FOIL3_SCALED_CONTROL", "FREE_DEPTHS_R06", "MitmGroebnerSnfAnalyzer",
    "MitmGroebnerSnfConfig", "MitmGroebnerSnfEngine", "MitmGroebnerSnfReport",
    "MitmGroebnerSymbolicEngine", "MitmGroebnerSymbolicResult",
    "ROUND06_CANONICAL_FOILS", "ROUND06_CHAMPIONS", "ROUND06_DEEP_PRIMITIVE_FOILS",
    "collision_roots_and_poly", "exact_snf_invariant_factors",
    "exact_sylvester_resultant_int", "nested_mitm_cut_snapshot",
    "round06_triage_specs", "veronese_deg2_matrix",
]

# APAF Bioinformatics | round06_mitm_groebner_snf.py | Approved | 2026-12-21
