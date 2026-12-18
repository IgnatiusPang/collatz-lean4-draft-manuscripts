"""Layer 7 Direction 2 engine: Heath-Brown multiplicative coordinate DeterminantRankProbe."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import product, starmap
import math
import operator
import random
from typing import Dict, Sequence, Tuple

from .models import Orbit, Shell, ShortcutMap, Verdict
from .probes import Probe, ProbeResult
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    from sympy.polys.domains import GF, QQ, ZZ
    from sympy.polys.matrices import DomainMatrix
    from sympy.polys.matrices.normalforms import hermite_normal_form as dm_hnf
else:  # pragma: no cover - verified via dual-interpreter runs
    GF = QQ = ZZ = DomainMatrix = dm_hnf = None


def _eval_monomial(point: Tuple[int, ...], exps: Tuple[int, ...]) -> int:
    return reduce(operator.mul, starmap(pow, zip(point, exps)), 1)


def _monomial_exponents(n_vars: int, max_deg: int) -> Tuple[Tuple[int, ...], ...]:
    """Enumerate all monomial exponent tuples of total degree <= max_deg."""
    raw = tuple(exps for exps in product(range(max_deg + 1), repeat=n_vars) if sum(exps) <= max_deg)
    return tuple(sorted(raw, key=lambda e: (sum(e), tuple(-x for x in e))))


def _build_vandermonde(points: Sequence[Tuple[int, ...]], monos: Tuple[Tuple[int, ...], ...]) -> Tuple[Tuple[int, ...], ...]:
    return tuple(map(lambda pt: tuple(map(lambda exps: _eval_monomial(pt, exps), monos)), points))


def _row_to_zz_dict(row: Tuple[int, ...]) -> Dict[int, object]:
    return dict((col_idx, ZZ(val)) for col_idx, val in enumerate(row) if val != 0)


def _rref_fraction_rank(rows: Tuple[Tuple[int, ...], ...], n_cols: int) -> Tuple[int, Tuple[Tuple[Fraction, ...], ...]]:
    """Loop-free exact rational rank via column reduction over Fraction."""
    if not rows:
        return (0, ())
    n_rows = len(rows)
    init_mat = tuple(map(lambda r: tuple(map(Fraction, r)), rows))

    def _step(state: Tuple[Tuple[Tuple[Fraction, ...], ...], int], col: int) -> Tuple[Tuple[Tuple[Fraction, ...], ...], int]:
        mat, rank = state
        if rank >= n_rows:
            return (mat, rank)
        piv_idx = next(filter(lambda r: mat[r][col] != 0, range(rank, n_rows)), None)
        if piv_idx is None:
            return (mat, rank)
        swapped = (
            mat
            if piv_idx == rank
            else tuple(
                mat[piv_idx] if i == rank else (mat[rank] if i == piv_idx else mat[i])
                for i in range(n_rows)
            )
        )
        piv_row = swapped[rank]
        piv_val = piv_row[col]
        norm_row = tuple(x / piv_val for x in piv_row)

        def _elim_row(idx: int) -> Tuple[Fraction, ...]:
            if idx == rank:
                return norm_row
            row_i = swapped[idx]
            factor = row_i[col]
            if factor == 0:
                return row_i
            return tuple(map(lambda ab: ab[0] - factor * ab[1], zip(row_i, norm_row)))

        return (tuple(map(_elim_row, range(n_rows))), rank + 1)

    final_mat, exact_rank = reduce(_step, range(n_cols), (init_mat, 0))
    return (exact_rank, final_mat)


def _exact_int_determinant(rows: Tuple[Tuple[int, ...], ...]) -> int:
    """Compute exact integer determinant of a square matrix (SymPy ZZ or loop-free Fraction)."""
    n_dim = len(rows)
    if n_dim == 0:
        return 1
    if HAS_SYMPY:
        row_dict = dict(enumerate(map(_row_to_zz_dict, rows)))
        return int(DomainMatrix(row_dict, (n_dim, n_dim), ZZ).det())
    init_mat = tuple(map(lambda r: tuple(map(Fraction, r)), rows))

    def _step(
        state: Tuple[Tuple[Tuple[Fraction, ...], ...], Fraction], col: int
    ) -> Tuple[Tuple[Tuple[Fraction, ...], ...], Fraction]:
        mat, det_acc = state
        if det_acc == 0:
            return (mat, Fraction(0))
        piv_idx = next(filter(lambda r: mat[r][col] != 0, range(col, n_dim)), None)
        if piv_idx is None:
            return (mat, Fraction(0))
        sign = Fraction(1) if piv_idx == col else Fraction(-1)
        swapped = (
            mat
            if piv_idx == col
            else tuple(
                mat[piv_idx] if i == col else (mat[col] if i == piv_idx else mat[i])
                for i in range(n_dim)
            )
        )
        piv_row = swapped[col]
        piv_val = piv_row[col]

        def _elim_row(idx: int) -> Tuple[Fraction, ...]:
            if idx <= col:
                return swapped[idx]
            row_i = swapped[idx]
            factor = row_i[col] / piv_val
            if factor == 0:
                return row_i
            return tuple(map(lambda ab: ab[0] - factor * ab[1], zip(row_i, piv_row)))

        return (tuple(map(_elim_row, range(n_dim))), det_acc * sign * piv_val)

    _, det_frac = reduce(_step, range(n_dim), (init_mat, Fraction(1)))
    return int(det_frac.numerator // det_frac.denominator)


def _vp_int(val: int, prime: int) -> int:
    """Exact p-adic valuation v_p(|val|) without loops (0 for prime=2 fast path via _v2_int)."""
    av = abs(val)
    if av == 0:
        return 10 ** 9
    if prime == 2:
        return _v2_int(av)

    def _step(acc: Tuple[int, int], _: int) -> Tuple[int, int]:
        exp, rem = acc
        return (exp + 1, rem // prime) if (rem % prime == 0) else acc

    v_out, _ = reduce(_step, range(av.bit_length() + 1), (0, av))
    return v_out


def _log2_big_int(val: int) -> float:
    av = abs(val)
    if av <= 0:
        return 0.0
    bl = av.bit_length()
    shift = max(0, bl - 53)
    return float(shift) + math.log2(av >> shift)


def _v2_int(val: int) -> int:
    if val == 0:
        return 10 ** 9
    return (val & -val).bit_length() - 1


def _rank_mod_2k(rows: Tuple[Tuple[int, ...], ...], n_cols: int, mod_bits: int) -> int:
    """Loop-free 2-adic valuation-pivoting row echelon rank over Z / 2^mod_bits Z."""
    if not rows:
        return 0
    mod = 1 << mod_bits
    n_rows = len(rows)
    init_mat = tuple(map(lambda r: tuple(v % mod for v in r), rows))

    def _step(state: Tuple[Tuple[Tuple[int, ...], ...], int], col: int) -> Tuple[Tuple[Tuple[int, ...], ...], int]:
        mat, rank = state
        if rank >= n_rows:
            return (mat, rank)
        cands = tuple(filter(lambda r: mat[r][col] != 0, range(rank, n_rows)))
        if not cands:
            return (mat, rank)
        piv_idx = min(cands, key=lambda r: _v2_int(mat[r][col]))
        swapped = (
            mat
            if piv_idx == rank
            else tuple(
                mat[piv_idx] if i == rank else (mat[rank] if i == piv_idx else mat[i])
                for i in range(n_rows)
            )
        )
        piv_row = swapped[rank]
        p_val = piv_row[col]
        v_p = _v2_int(p_val)
        unit = p_val >> v_p
        inv_u = pow(unit, -1, mod)
        norm_row = tuple((x * inv_u) % mod for x in piv_row)

        def _elim_row(idx: int) -> Tuple[int, ...]:
            if idx < rank:
                return swapped[idx]
            if idx == rank:
                return norm_row
            row_i = swapped[idx]
            if row_i[col] == 0:
                return row_i
            q = (row_i[col] >> v_p) % mod
            return tuple(map(lambda ab: (ab[0] - q * ab[1]) % mod, zip(row_i, norm_row)))

        return (tuple(map(_elim_row, range(n_rows))), rank + 1)

    _, mod_rank = reduce(_step, range(n_cols), (init_mat, 0))
    return mod_rank


def _matrix_rank_summary(
    rows: Tuple[Tuple[int, ...], ...],
    n_cols: int,
    mod_bits: int,
    extract_nullspace_sample: bool = False,
) -> Dict[str, object]:
    """Compute exact QQ rank, nullity, mod-2 rank, mod-2^k rank, and optional HNF / nullspace."""
    n_rows = len(rows)
    if n_rows == 0:
        return {
            "rows": 0,
            "cols": n_cols,
            "exact_rank": 0,
            "nullity": n_cols,
            "deficiency": 0,
            "rank_mod2": 0,
            "rank_mod_2k": 0,
            "hnf_pivot_sample": None,
            "nullspace_sample": None,
        }

    rank_mod_2k = _rank_mod_2k(rows, n_cols, mod_bits)
    hnf_sample = None
    ns_sample = None

    if HAS_SYMPY:
        row_dict = dict(enumerate(map(_row_to_zz_dict, rows)))
        dm_zz = DomainMatrix(row_dict, (n_rows, n_cols), ZZ)
        dm_qq = dm_zz.to_field()
        _, pivs = dm_qq.rref()
        exact_rank = len(pivs)
        _, gf2_pivs = dm_zz.convert_to(GF(2)).rref()
        rank_mod2 = len(gf2_pivs)
        if extract_nullspace_sample and exact_rank < n_cols:
            ns_dm = dm_qq.nullspace()
            ns_mat = ns_dm.to_Matrix()
            if ns_mat.rows > 0:
                first_vec = tuple(str(ns_mat[0, j]) for j in range(min(n_cols, 12)))
                ns_sample = list(first_vec)
        if n_rows <= 16 and n_cols <= 16:
            max_abs = max(map(lambda r: max(map(abs, r), default=0), rows), default=0)
            if max_abs <= 10 ** 14:
                hnf = dm_hnf(dm_zz.transpose())
                hnf_mat = hnf.to_Matrix()
                diag_lim = min(hnf_mat.rows, hnf_mat.cols, 8)
                hnf_sample = [int(hnf_mat[i, i]) for i in range(diag_lim)]
    else:
        exact_rank, _ = _rref_fraction_rank(rows, n_cols)
        rank_mod2 = _rank_mod_2k(rows, n_cols, 1)

    nullity = n_cols - exact_rank
    expected_generic = min(n_rows, n_cols)
    deficiency = expected_generic - exact_rank
    return {
        "rows": n_rows,
        "cols": n_cols,
        "exact_rank": exact_rank,
        "nullity": nullity,
        "deficiency": deficiency,
        "rank_mod2": rank_mod2,
        "rank_mod_2k": rank_mod_2k,
        "hnf_pivot_sample": hnf_sample,
        "nullspace_sample": ns_sample,
    }


def _orbit_to_point(orb: Orbit, include_pow3: bool) -> Tuple[int, ...]:
    cp = orb.checkpoints
    base = (cp["x0"], cp["y_L1"], cp["y_L2"])
    return base + (cp["pow3_m1"],) if include_pow3 else base


def _dim_bounds(ref_points: Tuple[Tuple[int, ...], ...], dim_idx: int) -> Tuple[int, int]:
    vals = tuple(pt[dim_idx] for pt in ref_points)
    return (min(vals), max(vals))


def _random_points_in_box(
    ref_points: Tuple[Tuple[int, ...], ...],
    count: int,
    seed: int,
) -> Tuple[Tuple[int, ...], ...]:
    if not ref_points or count == 0:
        return ()
    rng = random.Random(seed)
    n_dims = len(ref_points[0])
    bounds = tuple(map(lambda d: _dim_bounds(ref_points, d), range(n_dims)))

    def _one_pt(_: int) -> Tuple[int, ...]:
        return tuple(map(lambda lo_hi: rng.randint(lo_hi[0], lo_hi[1]), bounds))

    return tuple(map(_one_pt, range(count)))


def _evaluate_point_set_degrees(
    label: str,
    points: Tuple[Tuple[int, ...], ...],
    max_degree: int,
    mod_bits: int,
    n_vars: int,
) -> Dict[str, object]:
    n_pts = len(points)

    def _one_deg(deg: int) -> Dict[str, object]:
        monos = _monomial_exponents(n_vars, deg)
        vdm = _build_vandermonde(points, monos)
        rank_info = _matrix_rank_summary(
            vdm,
            n_cols=len(monos),
            mod_bits=mod_bits,
            extract_nullspace_sample=(deg <= 3),
        )
        rank_info["degree"] = deg
        return rank_info

    deg_rows = tuple(map(_one_deg, range(1, max_degree + 1)))
    min_vanishing_deg = next(
        filter(lambda r: int(r["nullity"]) > 0, deg_rows),
        None,
    )
    first_deficient_deg = next(
        filter(lambda r: int(r["deficiency"]) > 0, deg_rows),
        None,
    )
    return {
        "label": label,
        "point_count": n_pts,
        "d_min": min_vanishing_deg["degree"] if min_vanishing_deg is not None else None,
        "first_deficient_degree": (
            first_deficient_deg["degree"] if first_deficient_deg is not None else None
        ),
        "any_deficiency": first_deficient_deg is not None,
        "degrees": list(deg_rows),
    }


@dataclass(frozen=True)
class DeterminantRankConfig:
    """Configuration for Direction 2 Heath-Brown determinant-rank experiments."""

    bits_list: Tuple[int, ...] = (6, 8, 10)
    max_degree: int = 5
    seed: int = 42
    include_pow3: bool = False
    mod_bits: int = 16
    live_core_only: bool = False


class DeterminantRankProbe(Probe):
    """Direction 2 probe testing affine/multiplicative auxiliary-hypersurface degree bounds."""

    @property
    def name(self) -> str:
        return "determinant_rank_probe"

    def run(self, config: DeterminantRankConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else DeterminantRankConfig()
        n_vars = 4 if cfg.include_pow3 else 3
        sm_plus = ShortcutMap(3, 1)
        sm_minus = ShortcutMap(3, -1)

        def _analyse_shell(bits: int) -> Dict[str, object]:
            horizon = 2 * bits
            sh = Shell(bits)
            orbs_plus = sh.strict_ballot_survivors(
                sm_plus, horizon=horizon, live_core_only=cfg.live_core_only
            )
            pts_plus = tuple(map(lambda o: _orbit_to_point(o, cfg.include_pow3), orbs_plus))
            n_pts = len(pts_plus)

            pts_rand = _random_points_in_box(
                pts_plus, n_pts, seed=cfg.seed + 1009 * bits
            )
            orbs_minus = sh.strict_ballot_survivors(
                sm_minus, horizon=horizon, live_core_only=cfg.live_core_only
            )
            pts_minus = tuple(map(lambda o: _orbit_to_point(o, cfg.include_pow3), orbs_minus))
            orbs_foil3 = sh.translated_shell_survivors(
                (1 << bits) - 1, sm_plus, horizon=horizon
            )
            pts_foil3 = tuple(map(lambda o: _orbit_to_point(o, cfg.include_pow3), orbs_foil3))

            res_plus = _evaluate_point_set_degrees(
                "3x+1_target", pts_plus, cfg.max_degree, cfg.mod_bits, n_vars
            )
            res_rand = _evaluate_point_set_degrees(
                "random_control", pts_rand, cfg.max_degree, cfg.mod_bits, n_vars
            )
            res_minus = _evaluate_point_set_degrees(
                "foil1b_3x-1", pts_minus, cfg.max_degree, cfg.mod_bits, n_vars
            )
            res_foil3 = _evaluate_point_set_degrees(
                "foil3_top_shell", pts_foil3, cfg.max_degree, cfg.mod_bits, n_vars
            )

            d_plus = res_plus["d_min"]
            d_rand = res_rand["d_min"]
            beats_random = (
                bool(res_plus["any_deficiency"]) and not bool(res_rand["any_deficiency"])
            ) or (
                d_plus is not None and (d_rand is None or int(d_plus) < int(d_rand))
            )
            separates_foil1b = bool(res_plus["any_deficiency"]) and not bool(
                res_minus["any_deficiency"]
            )
            separates_foil3 = bool(res_plus["any_deficiency"]) and not bool(
                res_foil3["any_deficiency"]
            )

            return {
                "B": bits,
                "L": horizon,
                "n_vars": n_vars,
                "include_pow3": cfg.include_pow3,
                "beats_random": beats_random,
                "separates_foil1b": separates_foil1b,
                "separates_foil3": separates_foil3,
                "target": res_plus,
                "random_control": res_rand,
                "foil1b_control": res_minus,
                "foil3_control": res_foil3,
            }

        shell_rows = tuple(map(_analyse_shell, cfg.bits_list))
        any_beats_random = any(map(lambda r: bool(r["beats_random"]), shell_rows))
        any_clean_sep = any(
            map(
                lambda r: bool(r["beats_random"])
                and bool(r["separates_foil1b"])
                and bool(r["separates_foil3"]),
                shell_rows,
            )
        )

        if not any_beats_random:
            verdict = Verdict.KILLED
            kill_reason = (
                "No auxiliary-hypersurface degree reduction below matched-cardinality random "
                "controls across any tested dyadic shell B."
            )
        elif not any_clean_sep:
            verdict = Verdict.KILLED
            kill_reason = (
                "Rank deficiency occurred without clean separation against Foil 1b (3x-1) and "
                "Foil 3 (translated shells)."
            )
        else:
            verdict = Verdict.PASSED
            kill_reason = ""

        witnesses: Tuple[Dict[str, object], ...] = (
            tuple(
                map(
                    lambda r: {
                        "B": r["B"],
                        "d_min_3x_plus_1": r["target"]["d_min"],
                        "d_min_random": r["random_control"]["d_min"],
                        "deficiency_3x_plus_1": r["target"]["any_deficiency"],
                        "deficiency_foil1b": r["foil1b_control"]["any_deficiency"],
                        "deficiency_foil3": r["foil3_control"]["any_deficiency"],
                    },
                    shell_rows,
                )
            )
            if verdict == Verdict.KILLED
            else tuple(filter(lambda r: bool(r["beats_random"]), shell_rows))
        )

        evidence_mode = "exact_sympy_qq" if HAS_SYMPY else "exact_fraction_pure_python"
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=cfg.seed,
            metrics={
                "has_sympy": HAS_SYMPY,
                "bits_list": list(cfg.bits_list),
                "max_degree": cfg.max_degree,
                "include_pow3": cfg.include_pow3,
                "mod_bits": cfg.mod_bits,
                "any_beats_random": any_beats_random,
                "any_clean_separation": any_clean_sep,
                "kill_reason": kill_reason,
                "shells": list(shell_rows),
            },
            witnesses=witnesses,
        )


__all__ = [
    "DeterminantRankConfig",
    "DeterminantRankProbe",
    "DeterminantValuationConfig",
    "TwoAdicDeterminantValuationProbe",
]


@dataclass(frozen=True)
class DeterminantValuationConfig:
    """Configuration for Track B congruence-ball 2-adic/3-adic determinant valuation probes."""

    bits_list: Tuple[int, ...] = (6, 8, 10, 12)
    max_points: int = 10
    degree: int = 2
    mod_ball_bits: int = 4
    seed: int = 42


def _select_congruence_cluster(
    orbits: Tuple[Orbit, ...],
    start_mod_bits: int,
    min_size: int = 4,
) -> Tuple[int, int, Tuple[Orbit, ...]]:
    """Pick the largest (m1, x0 mod 2^r) cluster of size >= min_size, backing off r down to 2."""
    if not orbits:
        return (start_mod_bits, 0, ())

    def _best_for_bits(r_bits: int) -> Tuple[int, int, Tuple[Orbit, ...]]:
        mask = (1 << r_bits) - 1
        keys = tuple(sorted(set(map(lambda o: (o.checkpoints["m1"], o.x0 & mask), orbits))))

        def _grp(ky: Tuple[int, int]) -> Tuple[int, int, Tuple[Orbit, ...]]:
            m1_v, res_v = ky
            members = tuple(filter(lambda o: o.checkpoints["m1"] == m1_v and (o.x0 & mask) == res_v, orbits))
            return (r_bits, res_v, members)

        groups = tuple(map(_grp, keys))
        return max(groups, key=lambda g: len(g[2]), default=(r_bits, 0, ()))

    candidates = tuple(map(_best_for_bits, range(start_mod_bits, 1, -1)))
    passing = next(filter(lambda g: len(g[2]) >= min_size, candidates), None)
    return passing if passing is not None else max(candidates, key=lambda g: len(g[2]))


def _random_ball_points(
    ref_points: Tuple[Tuple[int, ...], ...],
    count: int,
    mod_bits: int,
    res_x0: int,
    seed: int,
) -> Tuple[Tuple[int, ...], ...]:
    if not ref_points or count == 0:
        return ()
    rng = random.Random(seed)
    n_dims = len(ref_points[0])
    bounds = tuple(map(lambda d: _dim_bounds(ref_points, d), range(n_dims)))
    step_2r = 1 << mod_bits
    lo0, hi0 = bounds[0]
    first_x0 = lo0 + ((res_x0 - lo0) % step_2r)
    k_max = max(0, (hi0 - first_x0) // step_2r)

    def _one_pt(_: int) -> Tuple[int, ...]:
        x0_val = first_x0 + rng.randint(0, k_max) * step_2r
        tail = tuple(map(lambda lo_hi: rng.randint(lo_hi[0], lo_hi[1]), bounds[1:]))
        return (x0_val,) + tail

    return tuple(map(_one_pt, range(count)))


def _determinant_valuation_summary(
    label: str,
    points: Tuple[Tuple[int, ...], ...],
    degree: int,
    k_override: int | None = None,
) -> Dict[str, object]:
    """Build square k x k Vandermonde submatrix and compute exact det, v2, v3, and excess ratio."""
    monos = _monomial_exponents(3, degree)
    k_dim = min(len(points), len(monos), k_override) if k_override is not None else min(len(points), len(monos))
    if k_dim < 2:
        return {
            "label": label,
            "k_dim": k_dim,
            "det_zero": True,
            "v2": 0,
            "v3": 0,
            "log2_abs_det": 0.0,
            "valuation_share": 0.0,
        }
    sq_points = points[:k_dim]
    sq_monos = monos[:k_dim]
    mat = _build_vandermonde(sq_points, sq_monos)
    det_val = _exact_int_determinant(mat)
    if det_val == 0:
        return {
            "label": label,
            "k_dim": k_dim,
            "det_zero": True,
            "v2": 0,
            "v3": 0,
            "log2_abs_det": 0.0,
            "valuation_share": 1.0,
        }
    v2_val = _vp_int(det_val, 2)
    v3_val = _vp_int(det_val, 3)
    log2_det = _log2_big_int(det_val)
    val_bits = float(v2_val) + float(v3_val) * math.log2(3.0)
    share = round(val_bits / log2_det, 6) if log2_det > 0.0 else 0.0
    return {
        "label": label,
        "k_dim": k_dim,
        "det_zero": False,
        "v2": v2_val,
        "v3": v3_val,
        "valuation_bits": round(val_bits, 4),
        "log2_abs_det": round(log2_det, 4),
        "valuation_share": share,
    }


class TwoAdicDeterminantValuationProbe(Probe):
    """Post-DE-0203 Track B probe measuring (v2, v3) determinant excess on fixed-(m1, x0 mod 2^r) clusters."""

    @property
    def name(self) -> str:
        return "two_adic_determinant_valuation_probe"

    def run(self, config: DeterminantValuationConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else DeterminantValuationConfig()
        sm_plus = ShortcutMap(3, 1)
        sm_minus = ShortcutMap(3, -1)
        n_monos = len(_monomial_exponents(3, cfg.degree))

        def _analyse_shell(bits: int) -> Dict[str, object]:
            horizon = 2 * bits
            sh = Shell(bits)
            orbs_p = sh.strict_ballot_survivors(sm_plus, horizon=horizon)
            r_bits, res_x0, clust_p = _select_congruence_cluster(orbs_p, cfg.mod_ball_bits, min_size=4)
            pts_p = tuple(map(lambda o: _orbit_to_point(o, False), clust_p[: cfg.max_points]))

            orbs_m = sh.strict_ballot_survivors(sm_minus, horizon=horizon)
            _, _, clust_m = _select_congruence_cluster(orbs_m, cfg.mod_ball_bits, min_size=4)
            pts_m = tuple(map(lambda o: _orbit_to_point(o, False), clust_m[: cfg.max_points]))

            orbs_f3 = sh.translated_shell_survivors((1 << bits) - 1, sm_plus, horizon=horizon)
            _, _, clust_f3 = _select_congruence_cluster(orbs_f3, cfg.mod_ball_bits, min_size=4)
            pts_f3 = tuple(map(lambda o: _orbit_to_point(o, False), clust_f3[: cfg.max_points]))

            k_common = min(len(pts_p), len(pts_m), len(pts_f3), cfg.max_points, n_monos)
            k_cap = k_common if k_common >= 2 else None

            all_pts_p = tuple(map(lambda o: _orbit_to_point(o, False), orbs_p))
            pts_rand_ball = _random_ball_points(
                all_pts_p if all_pts_p else pts_p,
                len(pts_p),
                r_bits,
                res_x0,
                seed=cfg.seed + 3001 * bits,
            )

            res_p = _determinant_valuation_summary("3x+1_cluster", pts_p, cfg.degree, k_override=k_cap)
            res_rb = _determinant_valuation_summary("same_ball_random", pts_rand_ball, cfg.degree, k_override=k_cap)
            res_m = _determinant_valuation_summary("foil1b_3x-1", pts_m, cfg.degree, k_override=k_cap)
            res_f3 = _determinant_valuation_summary("foil3_top_shell", pts_f3, cfg.degree, k_override=k_cap)

            share_p = float(res_p["valuation_share"])
            share_rb = float(res_rb["valuation_share"])
            share_m = float(res_m["valuation_share"])
            share_f3 = float(res_f3["valuation_share"])
            excess_vs_rand = round(share_p - share_rb, 6)
            beats_rand = (res_p["k_dim"] >= 4) and (excess_vs_rand > 0.05)
            separates_foils = (share_p - share_m > 0.05) and (share_p - share_f3 > 0.05)

            return {
                "B": bits,
                "L": horizon,
                "cluster_mod_bits": r_bits,
                "cluster_res_x0": res_x0,
                "cluster_size": len(pts_p),
                "matched_k_dim": k_cap is not None,
                "k_dim_common": res_p["k_dim"],
                "excess_vs_same_ball_random": excess_vs_rand,
                "beats_same_ball_random": beats_rand,
                "separates_foils": separates_foils,
                "target": res_p,
                "same_ball_random": res_rb,
                "foil1b_control": res_m,
                "foil3_control": res_f3,
            }

        shell_rows = tuple(map(_analyse_shell, cfg.bits_list))
        top_row = shell_rows[-1]
        top_clean = bool(top_row["beats_same_ball_random"]) and bool(top_row["separates_foils"])
        any_beats = any(map(lambda r: bool(r["beats_same_ball_random"]), shell_rows))
        verdict = Verdict.PASSED if top_clean else Verdict.KILLED
        kill_reason = (
            ""
            if top_clean
            else (
                f"Largest shell B={top_row['B']} fails asymptotic separation (val_3x+1="
                f"{top_row['target']['valuation_share']} vs same_ball_rand={top_row['same_ball_random']['valuation_share']}, "
                f"Foil1b={top_row['foil1b_control']['valuation_share']}, Foil3={top_row['foil3_control']['valuation_share']})."
            )
        )
        witnesses = tuple(
            map(
                lambda r: {
                    "B": r["B"],
                    "k_dim": r["target"]["k_dim"],
                    "share_3p1": r["target"]["valuation_share"],
                    "share_same_ball_rand": r["same_ball_random"]["valuation_share"],
                    "share_foil1b": r["foil1b_control"]["valuation_share"],
                    "share_foil3": r["foil3_control"]["valuation_share"],
                },
                shell_rows,
            )
        )
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode="exact_sympy_zz_det" if HAS_SYMPY else "exact_fraction_det",
            seed=cfg.seed,
            metrics={
                "has_sympy": HAS_SYMPY,
                "bits_list": list(cfg.bits_list),
                "degree": cfg.degree,
                "mod_ball_bits": cfg.mod_ball_bits,
                "any_beats_same_ball_random": any_beats,
                "top_shell_clean_separation": top_clean,
                "kill_reason": kill_reason,
                "shells": list(shell_rows),
            },
            witnesses=witnesses,
        )

# APAF Bioinformatics | determinant.py | Approved | 2026-12-18
