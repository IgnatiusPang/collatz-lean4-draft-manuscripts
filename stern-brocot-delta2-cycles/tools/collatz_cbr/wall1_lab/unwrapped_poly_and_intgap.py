"""Three-pillar Wall 1 campaign: unwrapped Z[q]/F_p[q] core, exact global minima, and h_min=2 int gap.

Pillar 1 (`UnwrappedZPolyCoreEngine`):
  Non-reciprocal unwrapped polynomial algebra strictly orthogonal to DE-0294: strips q^{z_min}
  and exact (1 + q^{2^{d-1}}) free-depth factors, checks Z[q]/F_2[q]/F_3[q] factorisation,
  consecutive-depth GCD, strictly q <-> q^{-1} sign-flipping root asymmetry Delta_int, and
  shifted p-adic Newton polygons of Q(1 + T) at p in {2, 3}.
Pillar 2 (`BoundaryTouchMinimumEngine`):
  Exact global aperiodic strict-ballot minimum trajectory z_min^{(c)}(L) across L = 2..120
  (tree-certified L <= 17, exact forward scan over odd x_0 in [1, 2^{20}) for L = 18..120),
  extremal exponent vs Poisson rate, and pruned-wall grazing operator T_bd.
Pillar 3 (`ExactIntegerVsRealGapEngine`):
  Exact non-convex integer-vs-real gap N_Z^{aper} / V_R on coupled h_min = 2, r_j <= 2
  (000-free) Syracuse chains, plus word-level admissibility asymmetry across k = 4..8 blocks.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, groupby
import math
import random
from typing import Dict, Optional, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .grid2d import v2
from .models import Orbit, ShortcutMap
from .post598_algebra_primitives import extract_general_run_pairs
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    FREE_BALLOT_DEPTHS,
    NEG1_CYCLE_POLES,
    excised_aperiodic_leaves,
    mean_float,
)
from .unwrapped_poly_and_intgap_ops import (
    FOIL_SPEC_MATRIX,
    HAS_NUMPY,
    HAS_SYMPY,
    POISSON_RATE,
    POLY_FOIL_SPECS,
    RESCALE_CS,
    covariant_v2_shift,
    extend_tree_leaves_l17,
    factor_profile_sympy,
    p_adic_newton_polygon_shifted,
    poly_degree_sparse,
    reciprocal_poly_sparse,
    root_asymmetry_delta_int,
    shift_poly_to_min_zero,
    strip_forced_free_factors,
    unwrapped_poly_dict_from_exponents,
    verify_syracuse_runpair_conservation,
    is_000_free_aperiodic_positive as _is_000_free_aperiodic_positive,
    is_strictly_aperiodic_positive as _is_strictly_aperiodic_positive,
    m_min_for_depth as _m_min_for_depth,
    random_matched_odd_poly as _random_matched_odd_poly,
    zero_zero_zero_free_dp_count,
)

if HAS_NUMPY:
    import numpy as _np  # type: ignore[import-not-found]
else:  # pragma: no cover
    _np = None  # type: ignore[assignment]

MODE_CHOICES: Tuple[str, ...] = ("poly", "minima", "intgap", "all")
_BIGINT_SAFE_MAX: int = 1 << 58


class UnwrappedZPolyCoreEngine:
    """Pillar 1: Non-reciprocal unwrapped Z[q] / F_p[q] pruned-core algebra (DE-0294-orthogonal)."""

    def __init__(self, max_l: int = 9, zz_max_l: int = 8, roots_max_l: int = 9, seed: int = 42) -> None:
        self.max_l = max(4, int(max_l))
        self.zz_max_l = max(4, min(self.max_l, int(zz_max_l)))
        self.roots_max_l = max(4, min(self.max_l, int(roots_max_l)))
        self.seed = int(seed)

    def _analyse_one_poly(
        self,
        poly: Dict[int, int],
        prev_poly: Optional[Dict[int, int]],
        horizon_l: int,
        do_roots: bool,
        do_zz: bool,
    ) -> Dict[str, object]:
        deg = poly_degree_sparse(poly)
        fac = factor_profile_sympy(
            poly,
            prev_poly=prev_poly,
            zz_deg_cap=2048 if do_zz else 0,
            fp_deg_cap=2048 if horizon_l <= self.max_l else 0,
        )
        rt = root_asymmetry_delta_int(poly) if do_roots else {"available": False, "delta_int": 0.0, "n_in": 0, "n_out": 0, "n_unit": 0, "deg": deg}
        np2 = p_adic_newton_polygon_shifted(poly, 2, max_k=128 if horizon_l <= 9 else 64)
        np3 = p_adic_newton_polygon_shifted(poly, 3, max_k=128 if horizon_l <= 9 else 64)
        return {
            "deg": deg,
            "support": len(poly),
            "delta_int": rt["delta_int"],
            "n_in": rt["n_in"],
            "n_out": rt["n_out"],
            "np2_verts": np2["vertices"],
            "np2_min_slope": np2["min_slope"],
            "np2_max_slope": np2["max_slope"],
            "np2_area": np2["hull_area"],
            "np3_verts": np3["vertices"],
            "np3_min_slope": np3["min_slope"],
            "np3_max_slope": np3["max_slope"],
            "np3_area": np3["hull_area"],
            "zz_n_fac": fac["zz"]["n_factors"] if isinstance(fac["zz"], dict) else None,
            "zz_max_frac": fac["zz"]["max_deg_frac"] if isinstance(fac["zz"], dict) else None,
            "gf2_n_fac": fac["gf2"]["n_factors"] if isinstance(fac["gf2"], dict) else None,
            "gf2_max_frac": fac["gf2"]["max_deg_frac"] if isinstance(fac["gf2"], dict) else None,
            "gf3_n_fac": fac["gf3"]["n_factors"] if isinstance(fac["gf3"], dict) else None,
            "gf3_max_frac": fac["gf3"]["max_deg_frac"] if isinstance(fac["gf3"], dict) else None,
            "gcd_prev_fp": fac["gcd_prev_deg_fp"],
        }

    def run(self) -> Dict[str, object]:
        depths = tuple(range(4, self.max_l + 1))

        def _eval_map(spec: Tuple[int, int, str]) -> Dict[str, object]:
            a_val, c_val, label = spec

            def _step_depth(
                acc: Tuple[Tuple[Dict[str, object], ...], Optional[Dict[int, int]], int],
                L: int,
            ) -> Tuple[Tuple[Dict[str, object], ...], Optional[Dict[int, int]], int]:
                rows, prev_q, viols = acc
                tree = ExactAdelicPrunedTree.build(L, a_val, c_val)
                raw_exps = tuple(map(lambda nd: nd.coord.z_address, tree.leaves))
                raw_poly = unwrapped_poly_dict_from_exponents(raw_exps)
                free_d = tree.free_depths()
                _q_raw, stripped_raw = strip_forced_free_factors(raw_poly, L, free_d)
                # Exact algebraic check: if L itself is a pure free depth, (1 + q^{2^{L-1}}) must divide raw_poly.
                free_viols = 1 if (L in free_d and L not in stripped_raw) else 0
                aper_leaves = excised_aperiodic_leaves(L, c_val, a_val=a_val, excise_neg1=True, k_prefix=None)
                aper_exps = tuple(map(lambda nd: nd.coord.z_address, aper_leaves))
                aper_poly = unwrapped_poly_dict_from_exponents(aper_exps)
                aper_shifted, z_min = shift_poly_to_min_zero(aper_poly)
                q_aper, stripped_aper = strip_forced_free_factors(aper_shifted, L, free_d)
                stats = self._analyse_one_poly(
                    q_aper,
                    prev_poly=prev_q,
                    horizon_l=L,
                    do_roots=(L <= self.roots_max_l),
                    do_zz=(L <= self.zz_max_l),
                )
                row: Dict[str, object] = {
                    "label": label,
                    "a": a_val,
                    "c": c_val,
                    "L": L,
                    "z_min": z_min,
                    "stripped_raw": list(stripped_raw),
                    "stripped_aper": list(stripped_aper),
                    "free_div_ok": free_viols == 0,
                }
                row.update(stats)
                return (rows + (row,), q_aper, viols + free_viols)

            rows_m, _last_q, viols_m = reduce(_step_depth, depths, ((), None, 0))
            return {"label": label, "rows": rows_m, "viols": viols_m}

        map_results = tuple(map(_eval_map, POLY_FOIL_SPECS))
        exact_viols = sum(map(lambda r: int(r["viols"]), map_results))  # type: ignore[arg-type]

        # Exact reciprocal sign-flip check on un-excised (raw) L=4..8: F_L^{(-1)}(q) == q^{2^L} F_L^{(+1)}(q^{-1}).
        def _check_recip(L: int) -> Tuple[int, float]:
            t_pos = ExactAdelicPrunedTree.build(L, 3, 1)
            t_neg = ExactAdelicPrunedTree.build(L, 3, -1)
            p_pos = unwrapped_poly_dict_from_exponents(tuple(map(lambda nd: nd.coord.z_address, t_pos.leaves)))
            p_neg = unwrapped_poly_dict_from_exponents(tuple(map(lambda nd: nd.coord.z_address, t_neg.leaves)))
            rec_pos = reciprocal_poly_sparse(p_pos, 1 << L)
            eq_viol = 0 if p_neg == rec_pos else 1
            if HAS_NUMPY and L <= min(8, self.roots_max_l):
                s_pos, _ = shift_poly_to_min_zero(p_pos)
                s_neg, _ = shift_poly_to_min_zero(p_neg)
                d_pos = float(root_asymmetry_delta_int(s_pos)["delta_int"])
                d_neg = float(root_asymmetry_delta_int(s_neg)["delta_int"])
                return (eq_viol, abs(d_pos + d_neg))
            return (eq_viol, 0.0)

        rec_checks = tuple(map(_check_recip, range(4, min(8, self.max_l) + 1)))
        recip_viols = sum(map(lambda pair: pair[0], rec_checks))
        max_delta_recip_err = max(map(lambda pair: pair[1], rec_checks)) if rec_checks else 0.0
        exact_viols += recip_viols + (1 if max_delta_recip_err > 1e-4 else 0)

        # Matched random odd polynomials and odd-c rescaled control comparison at roots_max_l.
        ref_l = min(self.roots_max_l, self.max_l)
        pos_ref = next(
            filter(lambda r: r["L"] == ref_l, map_results[0]["rows"])  # type: ignore[arg-type]
        )
        rand_rows = tuple(
            map(
                lambda sd: self._analyse_one_poly(
                    _random_matched_odd_poly(int(pos_ref["support"]), int(pos_ref["deg"]), self.seed + sd),
                    prev_poly=None,
                    horizon_l=ref_l,
                    do_roots=(ref_l <= self.roots_max_l),
                    do_zz=(ref_l <= self.zz_max_l),
                ),
                range(3),
            )
        )

        # Odd-c rescaled control: shift z -> (c_s * z) mod 2^L breaks unwrapped structure or reveals wrap.
        def _rescale_row(c_s: int) -> Dict[str, object]:
            aper_leaves = excised_aperiodic_leaves(ref_l, 1, a_val=3, excise_neg1=False, k_prefix=None)
            mod2 = 1 << ref_l
            exps = tuple(map(lambda nd: (c_s * nd.coord.z_address) % mod2, aper_leaves))
            p_s, _ = shift_poly_to_min_zero(unwrapped_poly_dict_from_exponents(exps))
            st = self._analyse_one_poly(p_s, prev_poly=None, horizon_l=ref_l, do_roots=True, do_zz=(ref_l <= self.zz_max_l))
            st["label"] = f"inv_{c_s}_mod2L"
            return st

        rescale_rows = tuple(map(_rescale_row, RESCALE_CS))

        # Check foil separation summary at ref_l for key non-reciprocal invariants.
        def _row_at(res_m: Dict[str, object], L: int) -> Dict[str, object]:
            return next(filter(lambda r: r["L"] == L, res_m["rows"]))  # type: ignore[arg-type]

        def _sep_check(metric: str, L: int) -> Dict[str, object]:
            p_val = _row_at(map_results[0], L).get(metric)
            f_vals = tuple(map(lambda r: _row_at(r, L).get(metric), map_results[1:]))
            if p_val is None or any(map(lambda v: v is None, f_vals)):
                return {"metric": metric, "L": L, "pos": p_val, "separated": False, "foil_min": None, "foil_max": None}
            pf = float(p_val)  # type: ignore[arg-type]
            ffs = tuple(map(lambda v: float(v), f_vals))  # type: ignore[arg-type]
            sep = (pf > max(ffs)) or (pf < min(ffs))
            return {"metric": metric, "L": L, "pos": round(pf, 6), "foil_min": round(min(ffs), 6), "foil_max": round(max(ffs), 6), "separated": sep}

        sep_metrics = ("delta_int", "np2_max_slope", "np2_area", "np3_max_slope", "np3_area", "gf2_max_frac", "gf3_max_frac", "gcd_prev_fp")
        sep_table = tuple(chain.from_iterable(map(lambda m: tuple(map(lambda L: _sep_check(m, L), range(6, self.max_l + 1))), sep_metrics)))
        always_sep = tuple(
            filter(
                lambda m: all(map(lambda row: bool(row["separated"]), filter(lambda row: row["metric"] == m, sep_table))),
                sep_metrics,
            )
        )

        return {
            "pillar": "unwrapped_zpoly_core",
            "max_l": self.max_l,
            "zz_max_l": self.zz_max_l,
            "roots_max_l": self.roots_max_l,
            "exact_viols": exact_viols,
            "recip_viols": recip_viols,
            "max_delta_recip_err": round(max_delta_recip_err, 8),
            "always_separated_metrics": list(always_sep),
            "ref_l_table": list(map(lambda r: _row_at(r, ref_l), map_results)),
            "max_l_table": list(map(lambda r: _row_at(r, self.max_l), map_results)),
            "random_matched_ref": list(rand_rows),
            "rescale_controls_ref": list(rescale_rows),
            "separation_checks": list(sep_table),
            "has_sympy": HAS_SYMPY,
            "has_numpy": HAS_NUMPY,
        }


class BoundaryTouchMinimumEngine:
    """Pillar 2: Exact global strict-ballot minimum z_min^{(c)}(L) and pruned-wall grazing (L=2..120)."""

    def __init__(self, max_l: int = 120, scan_bits: int = 20, stdlib_scan_bits: int = 15) -> None:
        self.max_l = max(17, int(max_l))
        self.scan_bits = int(scan_bits) if HAS_NUMPY else min(int(scan_bits), int(stdlib_scan_bits))

    def _exact_tree_minima(self, a_val: int, c_val: int) -> Dict[int, Optional[int]]:
        """Extract exact global aperiodic positive z_min^{(c)}(L) for L = 2..17 via exact tree."""
        def _at_l(L: int) -> Tuple[int, Optional[int]]:
            leaves = (
                extend_tree_leaves_l17(a_val, c_val, excise_neg1=True)
                if L == 17
                else excised_aperiodic_leaves(L, c_val, a_val=a_val, excise_neg1=True, k_prefix=None)
            )
            pos_z = tuple(filter(lambda z: z >= 1, map(lambda nd: nd.coord.z_address, leaves)))
            if not pos_z:
                return (L, None)
            # Filter strictly positive orbits for negative c (tree z_address can step <= 0 for c < 0).
            if c_val < 0:
                valid = tuple(filter(lambda z: _is_strictly_aperiodic_positive(a_val, c_val, z, L), sorted(pos_z)))
                return (L, valid[0] if valid else None)
            return (L, min(pos_z))

        return dict(map(_at_l, range(2, min(17, self.max_l) + 1)))

    def _forward_scan_minima(self, a_val: int, c_val: int) -> Tuple[Dict[int, Optional[int]], int, int]:
        """Exact forward strict-ballot scan over all odd x_0 in [1, 2^{scan_bits}) for L = 1..max_l."""
        n_odds = 1 << (self.scan_bits - 1)
        m_mins = tuple(map(lambda k: _m_min_for_depth(a_val, k), range(self.max_l + 1)))
        minima: Dict[int, Optional[int]] = {}

        def _pick_first_aper(cands: Sequence[int], L: int) -> Optional[int]:
            def _ok(x0: int) -> bool:
                if c_val == -1 and a_val == 3 and x0 in NEG1_CYCLE_POLES:
                    return False
                if x0 < 1:
                    return False
                orb = ShortcutMap(a_val, c_val).orbit(int(x0), int(L))
                sts = orb.states
                if min(sts) < 1 or len(set(sts)) != len(sts):
                    return False
                if c_val == 1 and all(map(lambda s: (s & 1) == 1, sts[:-1])):
                    return False
                return True

            return next(filter(_ok, cands), None)

        if HAS_NUMPY and n_odds >= 1024:
            x0_arr = _np.arange(1, 1 << self.scan_bits, 2, dtype=_np.int64)
            x_arr = x0_arr.copy()
            m_arr = _np.zeros(n_odds, dtype=_np.int64)
            init_state: Tuple[object, object, object, bool, Tuple[Tuple[int, int, int], ...]] = (
                x0_arr, x_arr, m_arr, True, ()
            )
        else:
            xs_init = tuple(range(1, 1 << self.scan_bits, 2))
            bi_init = tuple(map(lambda x: (x, x, 0), xs_init))
            init_state = (bi_init, None, None, False, ())

        def _step(
            state: Tuple[object, object, object, bool, Tuple[Tuple[int, int, int], ...]],
            t_idx: int,
        ) -> Tuple[object, object, object, bool, Tuple[Tuple[int, int, int], ...]]:
            L = t_idx + 1
            m_req = m_mins[L]
            s0, s1, s2, use_np, _prev_bi = state
            if use_np:
                x0_a, x_a, m_a = s0, s1, s2  # type: ignore[assignment]
                if len(x0_a) == 0:  # type: ignore[arg-type]
                    minima[L] = None
                    return state
                b_a = x_a & 1  # type: ignore[operator]
                m_n = m_a + b_a  # type: ignore[operator]
                x_n = _np.where(b_a == 1, (a_val * x_a + c_val) >> 1, x_a >> 1)  # type: ignore[operator]
                keep = (m_n >= m_req) & (x_n >= 1)
                x0_k = x0_a[keep]  # type: ignore[index]
                x_k = x_n[keep]  # type: ignore[index]
                m_k = m_n[keep]  # type: ignore[index]
                if len(x0_k) == 0:
                    minima[L] = None
                    return (x0_k, x_k, m_k, True, ())
                # Check first few candidates for strict aperiodicity.
                first_chunk = tuple(map(int, x0_k[:min(64, len(x0_k))]))
                found = _pick_first_aper(first_chunk, L)
                if found is None and len(x0_k) > 64:
                    found = _pick_first_aper(tuple(map(int, x0_k[64:])), L)
                minima[L] = found
                # Promote to exact Python BigInt before any risk of int64 overflow (or once tiny).
                if int(_np.max(x_k)) >= _BIGINT_SAFE_MAX or len(x0_k) <= 4096:
                    bi = tuple(zip(map(int, x0_k), map(int, x_k), map(int, m_k)))
                    return (bi, None, None, False, ())
                return (x0_k, x_k, m_k, True, ())
            # Exact Python BigInt branch.
            bi_cur: Tuple[Tuple[int, int, int], ...] = s0  # type: ignore[assignment]
            if not bi_cur:
                minima[L] = None
                return state

            def _adv(rec: Tuple[int, int, int]) -> Optional[Tuple[int, int, int]]:
                x0_v, x_v, m_v = rec
                b = x_v & 1
                m_n = m_v + b
                if m_n < m_req:
                    return None
                x_n = ((a_val * x_v + c_val) >> 1) if b else (x_v >> 1)
                return (x0_v, x_n, m_n) if x_n >= 1 else None

            bi_nxt = tuple(filter(lambda r: r is not None, map(_adv, bi_cur)))
            if not bi_nxt:
                minima[L] = None
                return ((), None, None, False, ())
            minima[L] = _pick_first_aper(tuple(map(lambda r: r[0], bi_nxt)), L)  # type: ignore[arg-type]
            return (bi_nxt, None, None, False, ())

        _end = reduce(_step, range(self.max_l), init_state)
        certified_max_l = max(filter(lambda L: minima.get(L) is not None, minima.keys()), default=0)
        return (minima, certified_max_l, n_odds)

    def _graze_profile(self, a_val: int, c_val: int, x0: int, horizon_l: int) -> Dict[str, object]:
        """Extract pruned-wall grazing statistics T_bd along one exact champion trajectory."""
        if x0 < 1 or horizon_l < 4:
            return {"n_grazes": 0, "mod18_hist": {}, "mean_cov_v2": 0.0, "graze_frac": 0.0}
        orb = ShortcutMap(a_val, c_val).orbit(int(x0), int(horizon_l))
        sts = orb.states

        def _scan(
            acc: Tuple[int, Tuple[Tuple[int, int, int], ...]],
            t_idx: int,
        ) -> Tuple[int, Tuple[Tuple[int, int, int], ...]]:
            m_v, grazes = acc
            b = sts[t_idx] & 1
            m_n = m_v + b
            # Pruned-wall graze: 3^{m_n} <= 2^{t+2} < 3^{m_n + 1} (equivalently 0-lift is near/at wall).
            is_graze = (a_val ** m_n) <= (1 << (t_idx + 2)) < (a_val ** (m_n + 1))
            rec = ((t_idx + 1, sts[t_idx + 1] % 18, covariant_v2_shift(sts[t_idx + 1], c_val)),) if is_graze else ()
            return (m_n, grazes + rec)

        _m_end, grazes = reduce(_scan, range(horizon_l), (0, ()))
        if not grazes:
            return {"n_grazes": 0, "mod18_hist": {}, "mean_cov_v2": 0.0, "graze_frac": 0.0}
        m18s = sorted(map(lambda g: g[1], grazes))
        hist = dict(map(lambda kg: (str(kg[0]), len(tuple(kg[1]))), groupby(m18s)))
        return {
            "n_grazes": len(grazes),
            "graze_frac": round(float(len(grazes)) / float(horizon_l), 4),
            "mean_cov_v2": round(mean_float(tuple(map(lambda g: float(g[2]), grazes))), 4),
            "mod18_hist": hist,
        }

    def run(self) -> Dict[str, object]:
        def _eval_map(spec: Tuple[int, int, str]) -> Dict[str, object]:
            a_val, c_val, label = spec
            tree_mins = self._exact_tree_minima(a_val, c_val)
            scan_mins, cert_l, n_odds = self._forward_scan_minima(a_val, c_val)
            # Verify exact tree-vs-scan agreement on every L in [2, 17] within scan box.
            # For c < 0, lifted residues (e.g. 9 == 1 mod 4 or 15 == 3 mod 4) can stay positive
            # even when their mod-2^L representative leaves x_t >= 1 or hits NEG1_CYCLE_POLES.
            scan_cap = 1 << self.scan_bits
            cmp_ls = tuple(
                filter(
                    lambda L: tree_mins.get(L) is None or int(tree_mins[L]) < scan_cap,  # type: ignore[arg-type]
                    range(2, min(17, self.max_l) + 1),
                )
            )

            def _cmp_bad(L: int) -> int:
                tm = tree_mins.get(L)
                sm = scan_mins.get(L)
                if c_val > 0:
                    return 0 if tm == sm else 1
                if tm is None:
                    return 0 if (sm is None or sm >= (1 << L)) else 1
                return 0 if (sm is not None and sm <= tm) else 1

            tree_viols = sum(map(_cmp_bad, cmp_ls))
            # Build extremal trajectory checkpoints and champion-jump spacings.
            cert_items = tuple(sorted(filter(lambda kv: kv[1] is not None, scan_mins.items())))
            jumps = tuple(
                filter(
                    lambda pair: pair[1][1] != pair[0][1],
                    zip(cert_items[:-1], cert_items[1:]),
                )
            )
            jump_dls = tuple(map(lambda p: p[1][0] - p[0][0], jumps))
            jump_ratios = tuple(map(lambda p: math.log2(float(p[1][1]) / float(p[0][1])), jumps if jumps else ()))
            gammas = tuple(
                map(
                    lambda kv: (kv[0], (math.log2(float(kv[1])) - 1.5 * math.log2(float(kv[0]))) / float(kv[0])),
                    filter(lambda kv: kv[0] >= 16 and kv[1] >= 2, cert_items),  # type: ignore[operator]
                )
            )
            # Key checkpoints for sober tabular comparison.
            sample_ls = tuple(filter(lambda L: L <= self.max_l, (16, 24, 32, 40, 48, 60, 72, 84, 96, 108, 120)))
            checkpoints = dict(map(lambda L: (str(L), scan_mins.get(L)), sample_ls))
            last_cert_x = scan_mins.get(cert_l) if cert_l >= 4 else None
            graze = self._graze_profile(a_val, c_val, int(last_cert_x), cert_l) if last_cert_x is not None else {"n_grazes": 0, "graze_frac": 0.0, "mean_cov_v2": 0.0, "mod18_hist": {}}
            return {
                "label": label,
                "a": a_val,
                "c": c_val,
                "certified_max_l": cert_l,
                "last_z_min": last_cert_x,
                "n_odds_scanned": n_odds,
                "tree_scan_viols": tree_viols,
                "n_jumps": len(jumps),
                "mean_jump_dl": round(mean_float(tuple(map(float, jump_dls))), 3),
                "mean_jump_log2": round(mean_float(jump_ratios), 3),
                "gamma_tail": round(mean_float(tuple(map(lambda kg: kg[1], gammas[-10:]))), 5) if gammas else 0.0,
                "gamma_last": round(gammas[-1][1], 5) if gammas else 0.0,
                "checkpoints": checkpoints,
                "graze": graze,
            }

        results = tuple(map(_eval_map, FOIL_SPEC_MATRIX))
        exact_viols = sum(map(lambda r: int(r["tree_scan_viols"]), results))  # type: ignore[arg-type]
        return {
            "pillar": "boundary_touch_minima",
            "max_l": self.max_l,
            "scan_bits": self.scan_bits,
            "poisson_rate": round(POISSON_RATE, 6),
            "exact_viols": exact_viols,
            "maps": list(results),
        }


class ExactIntegerVsRealGapEngine:
    """Pillar 3: Exact non-convex integer-vs-real gap N_Z^{aper}/V_R on h_min=2 (000-free) chains."""

    def __init__(self, bit_levels: Tuple[int, ...] = (10, 12, 14, 16), stdlib_max_bits: int = 12) -> None:
        eff_levels = bit_levels if HAS_NUMPY else tuple(filter(lambda b: b <= stdlib_max_bits, bit_levels))
        self.bit_levels = eff_levels if eff_levels else (10,)

    def _scan_000free(self, a_val: int, c_val: int, b_bits: int, horizons: Sequence[int]) -> Dict[int, Dict[str, object]]:
        max_l = max(horizons)
        h_set = set(horizons)
        m_mins = tuple(map(lambda k: _m_min_for_depth(a_val, k), range(max_l + 1)))
        dp_counts = dict(map(lambda L: (L, zero_zero_zero_free_dp_count(L, a_val)), horizons))
        out: Dict[int, Dict[str, object]] = {}

        if HAS_NUMPY and b_bits >= 10:
            x0_a = _np.arange(1, 1 << b_bits, 2, dtype=_np.int64)
            x_a = x0_a.copy()
            m_a = _np.zeros(len(x0_a), dtype=_np.int64)
            rz_a = _np.zeros(len(x0_a), dtype=_np.int64)
            init_st: Tuple[object, object, object, object, bool, int] = (x0_a, x_a, m_a, rz_a, True, 0)
        else:
            bi0 = tuple(map(lambda x: (x, x, 0, 0), range(1, 1 << b_bits, 2)))
            init_st = (bi0, None, None, None, False, 0)

        def _step(
            st: Tuple[object, object, object, object, bool, int],
            t_idx: int,
        ) -> Tuple[object, object, object, object, bool, int]:
            L = t_idx + 1
            m_req = m_mins[L]
            s0, s1, s2, s3, use_np, neg_exits = st
            if use_np:
                x0_v, x_v, m_v, rz_v = s0, s1, s2, s3  # type: ignore[assignment]
                if len(x0_v) == 0:  # type: ignore[arg-type]
                    if L in h_set:
                        vr = float(1 << (b_bits - 1)) * float(dp_counts[L]) / float(1 << (L - 1))
                        out[L] = {"n_z_aper": 0, "n_z_per": 0, "v_r": round(vr, 4), "ratio": 0.0, "neg_exits": neg_exits, "runpair_viols": 0}
                    return st
                b_v = x_v & 1  # type: ignore[operator]
                m_n = m_v + b_v  # type: ignore[operator]
                rz_n = _np.where(b_v == 1, 0, rz_v + 1)  # type: ignore[operator]
                x_n = _np.where(b_v == 1, (a_val * x_v + c_val) >> 1, x_v >> 1)  # type: ignore[operator]
                ballot_ok = (m_n >= m_req) & (rz_n <= 2)
                neg_now = int(_np.sum(ballot_ok & (x_n < 1)))
                neg_tot = neg_exits + neg_now
                keep = ballot_ok & (x_n >= 1)
                x0_k, x_k, m_k, rz_k = x0_v[keep], x_n[keep], m_n[keep], rz_n[keep]  # type: ignore[index]
                if L in h_set:
                    cands = tuple(map(int, x0_k))
                    n_aper = sum(map(lambda sd: 1 if _is_strictly_aperiodic_positive(a_val, c_val, sd, L) else 0, cands))
                    n_per = len(cands) - n_aper
                    vr = float(1 << (b_bits - 1)) * float(dp_counts[L]) / float(1 << (L - 1))
                    rp_viols = sum(map(lambda sd: verify_syracuse_runpair_conservation(a_val, c_val, sd, L)[0], cands[:16]))
                    out[L] = {
                        "n_z_aper": n_aper,
                        "n_z_per": n_per,
                        "v_r": round(vr, 4),
                        "ratio": round(float(n_aper) / vr, 4) if vr > 1e-9 else 0.0,
                        "neg_exits": neg_tot,
                        "runpair_viols": rp_viols,
                    }
                if len(x0_k) > 0 and (int(_np.max(x_k)) >= _BIGINT_SAFE_MAX or len(x0_k) <= 4096):
                    bi_n = tuple(zip(map(int, x0_k), map(int, x_k), map(int, m_k), map(int, rz_k)))
                    return (bi_n, None, None, None, False, neg_tot)
                return (x0_k, x_k, m_k, rz_k, True, neg_tot)

            bi_cur: Tuple[Tuple[int, int, int, int], ...] = s0  # type: ignore[assignment]

            def _adv(rec: Tuple[int, int, int, int]) -> Tuple[int, Optional[Tuple[int, int, int, int]]]:
                x0_i, x_i, m_i, rz_i = rec
                b_i = x_i & 1
                m_n = m_i + b_i
                rz_n = 0 if b_i == 1 else (rz_i + 1)
                if m_n < m_req or rz_n > 2:
                    return (0, None)
                x_n = ((a_val * x_i + c_val) >> 1) if b_i else (x_i >> 1)
                if x_n < 1:
                    return (1, None)
                return (0, (x0_i, x_n, m_n, rz_n))

            advs = tuple(map(_adv, bi_cur))
            neg_tot = neg_exits + sum(map(lambda p: p[0], advs))
            bi_nxt = tuple(map(lambda p: p[1], filter(lambda p: p[1] is not None, advs)))
            if L in h_set:
                cands_bi = tuple(map(lambda r: r[0], bi_nxt))  # type: ignore[arg-type]
                n_aper = sum(map(lambda sd: 1 if _is_strictly_aperiodic_positive(a_val, c_val, sd, L) else 0, cands_bi))
                n_per = len(cands_bi) - n_aper
                vr = float(1 << (b_bits - 1)) * float(dp_counts[L]) / float(1 << (L - 1))
                rp_viols = sum(map(lambda sd: verify_syracuse_runpair_conservation(a_val, c_val, sd, L)[0], cands_bi[:16]))
                out[L] = {
                    "n_z_aper": n_aper,
                    "n_z_per": n_per,
                    "v_r": round(vr, 4),
                    "ratio": round(float(n_aper) / vr, 4) if vr > 1e-9 else 0.0,
                    "neg_exits": neg_tot,
                    "runpair_viols": rp_viols,
                }
            return (bi_nxt, None, None, None, False, neg_tot)

        _end = reduce(_step, range(max_l), init_st)
        return out

    def _word_admissibility_probe(self, b_bits: int = 12, horizon_l: int = 32, k_blocks: int = 4) -> Dict[str, object]:
        """Check k-block (u_j, r_j) word admissibility asymmetry across FOIL_SPEC_MATRIX (a=3)."""
        a3_specs = tuple(filter(lambda s: s[0] == 3, FOIL_SPEC_MATRIX))

        def _collect_words(spec: Tuple[int, int, str]) -> Tuple[str, frozenset]:
            a_val, c_val, label = spec
            sm = ShortcutMap(a_val, c_val)
            seeds = tuple(range(1, 1 << b_bits, 2))

            def _word_of(sd: int) -> Optional[Tuple[Tuple[int, int], ...]]:
                if not _is_000_free_aperiodic_positive(a_val, c_val, sd, horizon_l):
                    return None
                orb = ShortcutMap(a_val, c_val).orbit(sd, horizon_l)
                _st, _tm, u_v, r_v, _q_v = extract_general_run_pairs(orb)
                if len(r_v) < k_blocks:
                    return None
                return tuple(zip(u_v[:k_blocks], r_v[:k_blocks]))

            ws = frozenset(filter(lambda w: w is not None, map(_word_of, seeds)))
            return (label, ws)

        word_map = dict(map(_collect_words, a3_specs))
        pos_words = word_map["3x+1"]
        foil_labels = tuple(filter(lambda k: k != "3x+1", word_map.keys()))
        all_foil_words = frozenset(chain.from_iterable(map(lambda lbl: word_map[lbl], foil_labels)))
        # Count words seen in >= 3 foils yet absent in 3x+1 (and vice versa).
        foil_only_3plus = tuple(
            filter(
                lambda w: (w not in pos_words) and sum(map(lambda lbl: 1 if w in word_map[lbl] else 0, foil_labels)) >= 3,
                all_foil_words,
            )
        )
        pos_only = tuple(filter(lambda w: w not in all_foil_words, pos_words))
        counts = dict(map(lambda kv: (kv[0], len(kv[1])), word_map.items()))
        return {
            "b_bits": b_bits,
            "horizon_l": horizon_l,
            "k_blocks": k_blocks,
            "distinct_words_by_map": counts,
            "pos_only_count": len(pos_only),
            "foil_3plus_absent_in_pos_count": len(foil_only_3plus),
        }

    def run(self) -> Dict[str, object]:
        # Verify exact 000-free DP count against brute-force tree enumeration at L = 4..14.
        def _dp_check(L: int) -> int:
            tree = ExactAdelicPrunedTree.build(L, 3, 1)
            bf = sum(map(lambda nd: 0 if (0, 0, 0) in tuple(zip(nd.coord.word_bits, nd.coord.word_bits[1:], nd.coord.word_bits[2:])) else 1, tree.leaves))
            return 0 if bf == zero_zero_zero_free_dp_count(L, 3) else 1

        dp_viols = sum(map(_dp_check, range(4, 15)))

        def _eval_b(b_bits: int) -> Dict[str, object]:
            horizons = tuple(sorted(set(filter(lambda h: h <= 64, (b_bits, 2 * b_bits, 3 * b_bits, 4 * b_bits)))))
            per_map = dict(map(lambda spec: (spec[2], self._scan_000free(spec[0], spec[1], b_bits, horizons)), FOIL_SPEC_MATRIX))
            rp_viols = sum(
                chain.from_iterable(
                    map(
                        lambda m_dict: tuple(map(lambda h_dict: int(h_dict["runpair_viols"]), m_dict.values())),
                        per_map.values(),
                    )
                )
            )
            return {"b_bits": b_bits, "horizons": list(horizons), "maps": per_map, "runpair_viols": rp_viols}

        b_results = tuple(map(_eval_b, self.bit_levels))
        rp_viols_tot = sum(map(lambda r: int(r["runpair_viols"]), b_results))  # type: ignore[arg-type]
        word_probe = self._word_admissibility_probe(b_bits=min(12, max(self.bit_levels)), horizon_l=32, k_blocks=4)
        return {
            "pillar": "exact_integer_vs_real_gap",
            "bit_levels": list(self.bit_levels),
            "dp_viols": dp_viols,
            "runpair_viols": rp_viols_tot,
            "exact_viols": dp_viols + rp_viols_tot,
            "levels": list(b_results),
            "word_admissibility_k4": word_probe,
        }


@dataclass(frozen=True)
class UnwrappedPolyAndIntGapConfig:
    """Immutable configuration for `UnwrappedPolyAndIntGapAnalyzer`."""

    mode: str = "all"
    poly_max_l: int = 9
    zz_max_l: int = 8
    roots_max_l: int = 9
    minima_max_l: int = 120
    scan_bits: int = 20
    intgap_bits: Tuple[int, ...] = (10, 12, 14, 16)
    seed: int = 42


class UnwrappedPolyAndIntGapAnalyzer(BaseRoundTriageAnalyzer):
    """Unified 3-pillar facade for unwrapped Z[q]/F_p[q], exact global minima, and h_min=2 int gaps."""

    @property
    def domain_name(self) -> str:
        return "unwrapped_poly_and_intgap"

    def _default_config(self) -> UnwrappedPolyAndIntGapConfig:
        return UnwrappedPolyAndIntGapConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg: UnwrappedPolyAndIntGapConfig = config  # type: ignore[assignment]
        mode = str(cfg.mode)
        poly_res = (
            UnwrappedZPolyCoreEngine(
                max_l=cfg.poly_max_l,
                zz_max_l=cfg.zz_max_l,
                roots_max_l=cfg.roots_max_l,
                seed=cfg.seed,
            ).run()
            if mode in ("poly", "all")
            else None
        )
        min_res = BoundaryTouchMinimumEngine(max_l=cfg.minima_max_l, scan_bits=cfg.scan_bits).run() if mode in ("minima", "all") else None
        gap_res = ExactIntegerVsRealGapEngine(bit_levels=cfg.intgap_bits).run() if mode in ("intgap", "all") else None
        viols = sum(
            map(
                lambda d: int(d["exact_viols"]) if isinstance(d, dict) else 0,  # type: ignore[arg-type]
                (poly_res, min_res, gap_res),
            )
        )
        return {
            "mode": mode,
            "collatz_conjecture_closed": False,
            "exact_viols": viols,
            "poly_core": poly_res,
            "boundary_minima": min_res,
            "int_vs_real_gap": gap_res,
        }


__all__ = [
    "BoundaryTouchMinimumEngine",
    "ExactIntegerVsRealGapEngine",
    "MODE_CHOICES",
    "UnwrappedPolyAndIntGapAnalyzer",
    "UnwrappedPolyAndIntGapConfig",
    "UnwrappedZPolyCoreEngine",
]

# APAF Bioinformatics | unwrapped_poly_and_intgap.py | Approved | 2026-12-22
