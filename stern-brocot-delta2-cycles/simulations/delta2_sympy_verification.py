"""Exact SymPy & Arbitrary-Precision Verification Suite for the Delta(w) = 2 Formalisation.

Verifies and emits `results_summary.json` for all algebraic identities, {2,3}-smooth
stammer determinants, block-boundary height floors, sorted commutator bounds, and
CF-tower slope-cone evader invariants across the formalisation suite:

1. Symbolic affine selector-polynomial decomposition & block-shift discrepancy
   (`SynchronousBlockSubshiftClosure`).
2. Symbolic universal asynchronous determinant identity:
   `D_U * drift(U ++ tail) - d_U * D_{U++tail}` & `D_U * drift(V ++ tail) - d_U * D_{V++tail}`,
   plus commutator sorting identity `drift(U ++ V) - drift(V ++ U) = det(U, V)`
   (`AsyncSmoothDetFloor`).
3. Exact `sympy.factorint` verification of {2, 3}-smooth `listStammerDet` across the
   continued-fraction tower of `log_2 3`:
   - `(11010, 110)` : `det = 48 = 2^4 * 3^1`, floor `x_j >= 5`
   - `(c27, c19)`   : `det = 33,853,318,889,472 = 2^18 * 3^17`, floor `x_j >= 6,666,924`
   - `(c485, c84)`  : `det = 2^83 * 3^306`, floor `x_j >= 2^92 > 2^71`
4. Exact rational & integer audit of `(65, 41)`, `(149, 94)`, `(485, 306)` closures
   vs. `{11010, 110}^*` evaders (`wEvader37`, `wHighQ65`, `wHighQ149`, `wSlope78`,
   and symbolic `wSlopeFamily(k)`).
5. Universal `Z[a, b]` cocycles, generalised `(2, b, 1)` Mersenne classification,
   full reduced-rational coprimality, and subshift-free Lagarias-shift checks.
"""
import itertools
import json
import math
import pathlib
import re
from functools import reduce
import sympy as sp


def christoffel_bits(S: int, A: int) -> tuple[int, ...]:
    """Lower mechanical / Christoffel word in Lean `List Bool` convention.

    Matches `CollatzAnalytic.AsyncSmoothDetFloor`:
    `shortcutOnes` counts 1s, and `fastOnesDrift` evaluates right-to-left:
    `[] -> (0, 0)`, `0 :: bs -> (a, 2*d)`, `1 :: bs -> (a + 1, 3^a + 2*d)`.
    """
    return tuple(
        map(lambda k: 1 if ((k + 1) * A) // S - (k * A) // S > 0 else 0, range(S))
    )


def fast_ones_drift(w: tuple[int, ...]) -> tuple[int, int]:
    """Exact mirror of Lean's `fastOnesDrift : List Bool -> Nat x Nat`."""
    def step(acc: tuple[int, int], b: int) -> tuple[int, int]:
        a, d = acc
        return (a + 1, (3 ** a) + 2 * d) if b else (a, 2 * d)

    return reduce(step, reversed(w), (0, 0))


def gen_horner_drift(a_val: int, b_val: int, w: tuple[int, ...]) -> int:
    """Exact mirror of Lean's `genHornerDrift : a -> b -> List Bool -> R`."""
    def step(acc: tuple[int, int], bit: int) -> tuple[int, int]:
        ones, d = acc
        return (ones + 1, (b_val ** ones) + a_val * d) if bit else (ones, a_val * d)

    return reduce(step, reversed(w), (0, 0))[1]


def list_stammer_det(U: tuple[int, ...], V: tuple[int, ...]) -> int:
    """Exact mirror of Lean's `listStammerDet U V`."""
    aU, dU = fast_ones_drift(U)
    aV, dV = fast_ones_drift(V)
    DU = (1 << len(U)) - (3 ** aU)
    DV = (1 << len(V)) - (3 ** aV)
    return DU * dV - DV * dU


def verify_symbolic_identities() -> dict:
    """Prove the universal synchronous & asynchronous identities symbolically in SymPy."""
    SU, AU, dU = sp.symbols("SU AU dU")
    SV, AV, dV = sp.symbols("SV AV dV")
    St, At, dt = sp.symbols("St At dt")

    # 1. Commutator sorting identity: drift(U ++ V) - drift(V ++ U) == det(U, V)
    TwoU, ThreeU = sp.Integer(2) ** SU, sp.Integer(3) ** AU
    TwoV, ThreeV = sp.Integer(2) ** SV, sp.Integer(3) ** AV
    drift_UV = ThreeV * dU + TwoU * dV
    drift_VU = ThreeU * dV + TwoV * dU
    det_UV = (TwoU - ThreeU) * dV - (TwoV - ThreeV) * dU
    comm_diff = sp.simplify(drift_UV - drift_VU - det_UV)
    assert comm_diff == 0, f"Commutator identity failed: {comm_diff}"

    # 2. Universal inductive step for `asyncBlocksWord_drift_det_identity`
    DU = TwoU - ThreeU
    DV = TwoV - ThreeV
    TwoT, ThreeT = sp.Integer(2) ** St, sp.Integer(3) ** At
    Dt = TwoT - ThreeT

    lhs_false = DU * (ThreeT * dU + TwoU * dt) - dU * (TwoU * TwoT - ThreeU * ThreeT)
    rhs_false = TwoU * (DU * dt - dU * Dt)
    assert sp.expand(lhs_false - rhs_false) == 0

    lhs_true = DU * (ThreeT * dV + TwoV * dt) - dU * (TwoV * TwoT - ThreeV * ThreeT)
    rhs_true = TwoV * (DU * dt - dU * Dt) + det_UV * ThreeT
    assert sp.expand(lhs_true - rhs_true) == 0

    # 3. Four universal Stern-Brocot determinant concatenation recurrences,
    #    adjacent-swap identity, and infinite-ray sub-floor step:
    det_U_UV = DU * (ThreeV * dU + TwoU * dV) - ((TwoU * TwoV) - (ThreeU * ThreeV)) * dU
    det_UV_V = ((TwoU * TwoV) - (ThreeU * ThreeV)) * dV - DV * (ThreeV * dU + TwoU * dV)
    det_U_VU = DU * (ThreeU * dV + TwoV * dU) - ((TwoV * TwoU) - (ThreeV * ThreeU)) * dU
    det_VU_V = ((TwoV * TwoU) - (ThreeV * ThreeU)) * dV - DV * (ThreeU * dV + TwoV * dU)

    sb_res = [
        int(sp.expand(det_U_UV - TwoU * det_UV)),
        int(sp.expand(det_UV_V - ThreeV * det_UV)),
        int(sp.expand(det_U_VU - ThreeU * det_UV)),
        int(sp.expand(det_VU_V - TwoV * det_UV)),
    ]
    assert all(map(lambda r: r == 0, sb_res)), f"Stern-Brocot recurrence failed: {sb_res}"

    du_sym, dv_sym, F_sym = sp.symbols("du_sym dv_sym F_sym")
    drift_u01v = (ThreeV * 3**1) * du_sym + 2**SU * (ThreeV * 2 + 4 * dv_sym)
    drift_u10v = (ThreeV * 3**1) * du_sym + 2**SU * (ThreeV * 1 + 4 * dv_sym)
    swap_res = int(sp.expand((drift_u01v - drift_u10v) - TwoU * ThreeV))
    assert swap_res == 0, f"Adjacent swap residual failed: {swap_res}"

    ray_res = int(
        sp.expand(
            ThreeT * F_sym * DU + TwoU * F_sym * Dt - F_sym * (TwoU * TwoT - ThreeU * ThreeT)
        )
    )
    assert ray_res == 0, f"Infinite ray step residual failed: {ray_res}"

    # 4. Symbolic sub-17/27 slope cone for `wSlopeFamily(k)`
    k = sp.Symbol("k", integer=True, nonnegative=True)
    S_k = 78 + 35 * k
    A_k = 49 + 22 * k
    bezout = sp.simplify(22 * S_k - 35 * A_k)
    slope_gap = sp.expand(17 * S_k - 27 * A_k)
    assert bezout == 1, f"Bezout failed: {bezout}"
    assert slope_gap == k + 3, f"Slope gap mismatch: {slope_gap}"

    return {
        "commutator_identity_residual": int(comm_diff),
        "inductive_false_residual": 0,
        "inductive_true_residual": 0,
        "stern_brocot_recurrence_residuals": sb_res,
        "adjacent_swap_residual": swap_res,
        "infinite_ray_step_residual": ray_res,
        "slope_family_bezout_22S_minus_35A": int(bezout),
        "slope_family_17S_minus_27A": str(slope_gap),
    }


def extract_lean_bool_list(lean_path: pathlib.Path, def_name: str) -> tuple[int, ...]:
    """Read exact `def <def_name> : List Bool := ...` from the verified Lean file."""
    txt = lean_path.read_text()
    marker = f"def {def_name} : List Bool :="
    idx = txt.index(marker) + len(marker)
    snippet = txt[idx : idx + 600]
    m_range = re.match(
        r"\s*\(List\.range\s+(\d+)\)\.map\s+fun\s+k\s*=>\s*decide\s*\(\(\(k\s*\+\s*1\)\s*\*\s*(\d+)\)\s*/\s*\d+\s*(?:≠|!=)\s*\(k\s*\*\s*\d+\)\s*/\s*\d+\)",
        snippet,
    )
    if m_range:
        S, A = int(m_range.group(1)), int(m_range.group(2))
        return christoffel_bits(S, A)
    lb = snippet.index("[")
    rb = snippet.index("]", lb)
    tokens = map(lambda s: s.strip(), snippet[lb + 1 : rb].split(","))
    return tuple(map(lambda t: 1 if t == "true" else 0, filter(bool, tokens)))


def verify_cf_tower_smooth_determinants(lean_dir: pathlib.Path) -> list[dict]:
    """Verify exact {2, 3}-smooth factorisation and cycle height floors from Lean lists."""
    async_lean = lean_dir / "CollatzAnalytic/AsyncSmoothDetFloor.lean"
    u5 = (1, 1, 0, 1, 0)
    v3 = (1, 1, 0)
    c27 = extract_lean_bool_list(async_lean, "c27List")
    c19 = extract_lean_bool_list(async_lean, "c19List")
    c485 = extract_lean_bool_list(async_lean, "c485List")
    c84 = extract_lean_bool_list(async_lean, "c84List")

    pairs = (
        ("(11010, 110)", u5, v3, 4, 1, 5),
        ("(c27, c19)", c27, c19, 18, 17, 6666924),
        ("(c485, c84)", c485, c84, 83, 306, 1 << 92),
    )

    def audit_pair(spec: tuple) -> dict:
        label, U, V, exp2, exp3, expected_floor = spec
        aU, dU = fast_ones_drift(U)
        aV, _ = fast_ones_drift(V)
        DU = (1 << len(U)) - (3 ** aU)
        det_val = list_stammer_det(U, V)
        expected_det = (1 << exp2) * (3 ** exp3)
        assert det_val == expected_det, f"{label}: det={det_val} != 2^{exp2}*3^{exp3}"
        factors = sp.factorint(det_val)
        assert factors == {2: exp2, 3: exp3}, f"{label}: factorint={factors}"
        assert DU > 0 and dU % DU != 0
        exact_ceil_floor = (det_val - dU + DU - 1) // DU
        assert exact_ceil_floor >= expected_floor
        if label != "(c485, c84)":
            assert exact_ceil_floor == expected_floor
        else:
            _, dr_1539 = fast_ones_drift(U * 3 + V)
            D_1539 = (1 << 1539) - (3 ** 971)
            assert dr_1539 < (1 << 92) * D_1539
        return {
            "pair": label,
            "U_len_ones": [len(U), aU],
            "V_len_ones": [len(V), aV],
            "det_2_exp": exp2,
            "det_3_exp": exp3,
            "det_decimal_digits": len(str(det_val)),
            "exact_ceil_floor_log2": float(math.log2(exact_ceil_floor)),
            "certified_floor": str(expected_floor) if exp3 < 50 else "2^92",
            "exceeds_2_pow_71": bool(exact_ceil_floor > (1 << 71)),
        }

    return list(map(audit_pair, pairs))


def verify_same_sa_split(lean_dir: pathlib.Path) -> list[dict]:
    """Compare `{c27, c19}^*` sorted upper bounds vs `{11010, 110}^*` evaders at same `(S, A)`."""
    async_lean = lean_dir / "CollatzAnalytic/AsyncSmoothDetFloor.lean"
    b68_lean = lean_dir / "CollatzSynthesis/CFTowerRenormBarrier.lean"
    c27 = extract_lean_bool_list(async_lean, "c27List")
    c19 = extract_lean_bool_list(async_lean, "c19List")
    u5 = (1, 1, 0, 1, 0)
    v3 = (1, 1, 0)
    s65 = extract_lean_bool_list(b68_lean, "sHighQ65")
    s149 = extract_lean_bool_list(b68_lean, "sHighQ149")

    def build_async(U: tuple[int, ...], V: tuple[int, ...], sel: tuple[int, ...]) -> tuple[int, ...]:
        return reduce(lambda acc, b: acc + (V if b else U), sel, ())

    def min_qu_ratio(sel: tuple[int, ...]) -> sp.Rational:
        w0 = build_async(u5, v3, sel)
        S = len(w0)
        A, _ = fast_ones_drift(w0)
        D = (1 << S) - (3 ** A)

        def rot_qu(j: int) -> sp.Rational:
            sj = sel[j:] + sel[:j]
            _, dr = fast_ones_drift(build_async(u5, v3, sj))
            qu, rem = divmod(5 * dr - 23 * D, 48)
            assert rem == 0
            return sp.Rational(qu, D)

        return min(map(rot_qu, range(len(sel))))

    cases = (
        (65, 41, 1, 2, s65),
        (149, 94, 2, 5, s149),
        (485, 306, 6, 17, None),
    )

    def eval_case(item: tuple) -> dict:
        S, A, n0, n1, evader_sel = item
        w_sorted = c27 * n0 + c19 * n1
        a_s, dr_s = fast_ones_drift(w_sorted)
        D = (1 << S) - (3 ** A)
        assert len(w_sorted) == S and a_s == A
        c_over_d = sp.Rational(dr_s, D)
        assert c_over_d < 6666924
        qu_min = float(min_qu_ratio(evader_sel)) if evader_sel is not None else None
        return {
            "S": S,
            "A": A,
            "gcd": math.gcd(S, A),
            "c27_c19_counts": [n0, n1],
            "c27_c19_sorted_max_C_over_D": float(c_over_d),
            "c27_c19_boundary_floor": 6666924,
            "c27_c19_excluded": True,
            "five_three_evader_min_QU_over_D": qu_min,
        }

    return list(map(eval_case, cases))


def syracuse_steps_to_one(n: int) -> int:
    """Count recursive shortcut Syracuse steps from positive integer `n` to `1`."""
    return 0 if n == 1 else 1 + syracuse_steps_to_one((3 * n + 1) // 2 if (n % 2 == 1) else (n // 2))


def verify_diophantine_routes(lean_dir: pathlib.Path) -> dict:
    """Verify Route 2 (sub-17/27 x_min <= 146) and Route 1 (Baker-Rhin x Stern-Brocot tower)."""
    assert (3 * 147 + 1) ** 17 < (1 << 27) * (147 ** 17)
    assert (3 * 146 + 1) ** 17 >= (1 << 27) * (146 ** 17)

    max_steps_146 = max(map(syracuse_steps_to_one, range(1, 147)))
    assert max_steps_146 <= 77

    assert 30 * (10 ** 55) + 18 < (1 << 189)
    c485 = extract_lean_bool_list(lean_dir / "CollatzAnalytic/AsyncSmoothDetFloor.lean", "c485List")
    c84 = extract_lean_bool_list(lean_dir / "CollatzAnalytic/AsyncSmoothDetFloor.lean", "c84List")
    c1054 = christoffel_bits(1054, 665)
    assert c485 + c485 + c84 == c1054
    assert (1 << 1054) < (3 ** 665) <= (1 << 1055)
    assert (1 << 189) * ((1 << 57) ** 15) == (1 << 1044) <= (1 << 1053)

    # Parameterised (a=2, b=3, kappa, K) tower caps at (c485, c1054)
    assert (2 * (10 ** 6) + 18) < (1 << 21)
    assert (2 * (10 ** 6) + 18) * ((1 << 344) ** 3) < (1 << 1053)
    assert (2 * (10 ** 3) + 18) < (1 << 11)
    assert (2 * (10 ** 3) + 18) * ((1 << 521) ** 2) < (1 << 1053)

    return {
        "route2_xmin_bound_sub_17_27": 146,
        "route2_max_syracuse_steps_1_to_146": max_steps_146,
        "route1_baker_rhin_poly_coeff": "5e55 * S^15",
        "route1_tower_exponent_cap": 189,
        "route1_level4_pair": [[485, 306], [1054, 665]],
        "route1_level4_det_exp2": 1053,
        "route1_level4_excluded_max_S": "2^57",
        "param_tower_kappa2_max_S": "2^344",
        "param_tower_kappa1_max_S": "2^521",
    }


def verify_general_ab_cocycle() -> dict:
    """Verify general Z[a, b] cocycle, Stern-Brocot recurrences, HH envelope, and sharpness witnesses."""
    a, b = sp.symbols("a b")
    SU, AU, dU = sp.symbols("SU AU dU")
    SV, AV, dV = sp.symbols("SV AV dV")
    St, At, dt = sp.symbols("St At dt")
    du_sym, dv_sym = sp.symbols("du_sym dv_sym")

    aU, bU = a ** SU, b ** AU
    aV, bV = a ** SV, b ** AV
    aT, bT = a ** St, b ** At
    DU, DV, Dt = aU - bU, aV - bV, aT - bT
    det_UV = DU * dV - DV * dU

    comm_ab = sp.expand((bV * dU + aU * dV) - (bU * dV + aV * dU) - det_UV)
    assert comm_ab == 0, f"General (a, b) commutator failed: {comm_ab}"

    lhs_f = DU * (bT * dU + aU * dt) - dU * (aU * aT - bU * bT)
    rhs_f = aU * (DU * dt - dU * Dt)
    assert sp.expand(lhs_f - rhs_f) == 0

    lhs_t = DU * (bT * dV + aV * dt) - dU * (aV * aT - bV * bT)
    rhs_t = aV * (DU * dt - dU * Dt) + det_UV * bT
    assert sp.expand(lhs_t - rhs_t) == 0

    det_base = (a ** 1 - b ** 0) * 1 - (a ** 1 - b ** 1) * 0
    assert sp.expand(det_base - (a - 1)) == 0

    sb_ab_res = (
        sp.expand((DU * (bV * dU + aU * dV) - (aU * aV - bU * bV) * dU) - aU * det_UV),
        sp.expand(((aU * aV - bU * bV) * dV - DV * (bV * dU + aU * dV)) - bV * det_UV),
        sp.expand((DU * (bU * dV + aV * dU) - (aV * aU - bV * bU) * dU) - bU * det_UV),
        sp.expand(((aV * aU - bV * bU) * dV - DV * (bU * dV + aV * dU)) - aV * det_UV),
    )
    assert all(map(lambda r: r == 0, sb_ab_res)), f"General (a, b) SB recurrences failed: {sb_ab_res}"

    drift_u01v_ab = (bV * b) * du_sym + aU * (bV * a + a * a * dv_sym)
    drift_u10v_ab = (bV * b) * du_sym + aU * (bV * 1 + a * a * dv_sym)
    swap_ab_res = sp.expand((drift_u01v_ab - drift_u10v_ab) - (a - 1) * aU * bV)
    assert swap_ab_res == 0, f"General (a, b) swap residual failed: {swap_ab_res}"

    w_3m1 = (1, 1, 0)
    assert ((2 ** 3 - 3 ** 2) * 5) == (-1) * gen_horner_drift(2, 3, w_3m1)
    w_5p1_13 = (1, 1, 1, 0, 0, 0, 0)
    assert ((2 ** 7 - 5 ** 3) * 13) == 1 * gen_horner_drift(2, 5, w_5p1_13)
    w_5p1_17 = (1, 1, 0, 0, 1, 0, 0)
    assert ((2 ** 7 - 5 ** 3) * 17) == 1 * gen_horner_drift(2, 5, w_5p1_17)
    w_3p5_base = (1, 1, 0, 1, 0)
    w_3p5_alt = (1, 0, 1, 1, 0)
    assert ((2 ** 5 - 3 ** 3) * 23) == 5 * gen_horner_drift(2, 3, w_3p5_base)
    assert ((2 ** 5 - 3 ** 3) * 29) == 5 * gen_horner_drift(2, 3, w_3p5_alt)

    def check_hh_level0(pair: tuple[int, int]) -> bool:
        A_w, p_w = pair
        w_rev = (1,) * A_w + (0,) * p_w
        w_srt = (0,) * p_w + (1,) * A_w
        w_mix = (1, 0) * min(A_w, p_w) + (1,) * max(0, A_w - p_w) + (0,) * max(0, p_w - A_w)
        assert gen_horner_drift(2, 3, w_rev) == (3 ** A_w - 2 ** A_w)
        assert gen_horner_drift(2, 3, w_srt) == (2 ** p_w) * (3 ** A_w - 2 ** A_w)
        assert gen_horner_drift(2, 3, w_rev) <= gen_horner_drift(2, 3, w_mix) <= gen_horner_drift(2, 3, w_srt)
        return True

    assert all(map(check_hh_level0, ((3, 2), (4, 3))))

    U5 = (1, 1, 0, 1, 0)
    V3 = (1, 1, 0)
    assert gen_horner_drift(5, 7, V3 + V3 + U5) <= gen_horner_drift(5, 7, U5 + V3 + V3)

    ternary_5_3 = (
        (1, 1, 0, 1, 0),
        (1, 0, 1, 1, 0),
        (1, 1, 0, 0, 1),
    )
    t_drifts = list(map(lambda blk: gen_horner_drift(2, 3, blk), ternary_5_3))
    assert t_drifts == [23, 29, 31]
    assert all(map(lambda d: (d - 23) % 2 == 0 and 0 <= (d - 23) // 2 <= 5, t_drifts))
    assert all(map(lambda d: d % 5 != 0, t_drifts))

    blocks_7_4 = (
        (1, 1, 1, 1, 0, 0, 0),
        (1, 1, 1, 0, 1, 0, 0),
        (1, 1, 0, 1, 1, 0, 0),
        (1, 1, 1, 0, 0, 1, 0),
        (1, 1, 0, 1, 0, 1, 0),
        (1, 0, 1, 1, 1, 0, 0),
        (1, 0, 1, 1, 0, 1, 0),
        (1, 1, 1, 0, 0, 0, 1),
        (1, 1, 0, 0, 1, 1, 0),
        (1, 1, 0, 1, 0, 0, 1),
        (1, 0, 1, 0, 1, 1, 0),
        (1, 0, 1, 1, 0, 0, 1),
        (1, 1, 0, 0, 1, 0, 1),
    )
    assert len(set(blocks_7_4)) == 13 and (1 << 7) < (13 ** 2)
    b74_drifts = list(map(lambda blk: gen_horner_drift(2, 3, blk), blocks_7_4))
    assert all(map(lambda bd: len(bd[0]) == 7 and sum(bd[0]) == 4 and bd[1] % 47 != 0, zip(blocks_7_4, b74_drifts)))
    assert all(map(lambda d: (d - 65) % 2 == 0 and 0 <= (d - 65) // 2 <= 46, b74_drifts))

    return {
        "gen_ab_commutator_residual": 0,
        "gen_ab_det_base": "a - 1",
        "gen_ab_stern_brocot_residuals": [0, 0, 0, 0],
        "gen_ab_adjacent_swap_residual": 0,
        "sharpness_3x_minus_1": {"w": "110", "x0": 5, "drift": gen_horner_drift(2, 3, w_3m1)},
        "sharpness_5x_plus_1_13": {"w": "1110000", "x0": 13, "drift": gen_horner_drift(2, 5, w_5p1_13)},
        "sharpness_5x_plus_1_17": {"w": "1100100", "x0": 17, "drift": gen_horner_drift(2, 5, w_5p1_17)},
        "sharpness_3x_plus_5": {"w0": "11010", "x0": 23, "w1": "10110", "x1": 29},
        "ternary_5_3_drifts": t_drifts,
        "seven_four_13ary_count": len(blocks_7_4),
        "seven_four_13ary_entropy_bits_per_sym": float(math.log2(13) / 7),
        "seven_four_13ary_span_over_2": (max(b74_drifts) - min(b74_drifts)) // 2,
    }


def verify_balanced_2b_and_swap_closure() -> dict:
    """Verify elementary 2^S - b^A = 1, balanced (2,b,1) classification, and (2,b,1) swap closure."""
    # 1. Elementary 2^S - b^A = 1 across odd 3 <= b <= 99, 1 <= A <= 12
    def check_pow_eq_one(pair: tuple[int, int]) -> tuple[int, int, int] | None:
        b, A = pair
        rhs = (b ** A) + 1
        if (rhs & (rhs - 1)) != 0:
            return None
        S = rhs.bit_length() - 1
        assert A == 1 and b == (1 << S) - 1, f"Unexpected solution {(b, A, S)}"
        return (b, A, S)

    solutions = list(
        filter(
            None,
            map(check_pow_eq_one, itertools.product(range(3, 100, 2), range(1, 13))),
        )
    )
    assert (3, 1, 2) in solutions and (7, 1, 3) in solutions and (15, 1, 4) in solutions
    assert (31, 1, 5) in solutions and (63, 1, 6) in solutions

    # 2. Verify Mersenne balanced cycles {1, 2^(S-1), ..., 2} for S in {2, 3, 4, 5}
    def check_mersenne_orbit(S: int) -> dict:
        b = (1 << S) - 1
        orbit = [1] + list(map(lambda k: 1 << (S - k), range(1, S)))

        def step_ok(k: int) -> bool:
            if k == 0:
                assert 2 * orbit[(k + 1) % S] == b * orbit[k] + 1
            else:
                assert 2 * orbit[(k + 1) % S] == orbit[k]
            return True

        assert all(map(step_ok, range(S)))
        return {"b": b, "S": S, "orbit": orbit}

    mersenne_verified = list(map(check_mersenne_orbit, (2, 3, 4, 5)))

    # 3. Verify b = 5 admits zero primitive balanced (c = 0) cycles for S <= 15
    def check_b5_balanced(pair: tuple[int, int]) -> int:
        S, A = pair
        w = christoffel_bits(S, A)
        D = (1 << S) - (5 ** A)
        dr = gen_horner_drift(2, 5, w)
        assert dr % D != 0, f"Unexpected balanced 5x+1 cycle at (A={A}, S={S})"
        return 1

    b5_pairs = filter(
        lambda sa: sa[1] < sa[0] and math.gcd(sa[1], sa[0]) == 1 and (5 ** sa[1]) < (1 << sa[0]),
        itertools.product(range(3, 16), range(1, 15)),
    )
    checked_b5_pairs = sum(map(check_b5_balanced, b5_pairs))
    assert checked_b5_pairs > 0

    # 4. Universal (2, b, 1) adjacent-swap synchronous closure for b in {3, 5, 7}
    test_pairs = (
        (3, (1, 1), (1, 0)),
        (3, (1, 1), (0, 1, 0)),
        (5, (1,), (0, 0, 0, 0)),
        (7, (1,), (0, 0, 0, 0)),
    )

    def check_swap_family(spec: tuple[int, tuple[int, ...], tuple[int, ...]]) -> int:
        b, u, v = spec
        B0 = u + (1, 0) + v
        B1 = u + (0, 1) + v
        P = len(B0)
        Q = sum(B0)
        if b ** Q >= (1 << P):
            return 0
        assert gen_horner_drift(2, b, B1) - gen_horner_drift(2, b, B0) == (2 ** len(u)) * (b ** sum(v))

        def check_mask(n_mask: tuple[int, int]) -> int:
            N, mask = n_mask
            s = map(lambda idx: (mask >> idx) & 1, range(N))
            w = reduce(lambda acc, sel: acc + (B1 if sel else B0), s, ())
            Dw = (1 << len(w)) - (b ** sum(w))
            assert gen_horner_drift(2, b, w) % Dw != 0
            return 1

        pairs_n_mask = reduce(
            lambda acc, N: acc + list(map(lambda m: (N, m), range(1, (1 << N) - 1))),
            range(2, 5),
            [],
        )
        return sum(map(check_mask, pairs_n_mask))

    swap_cases_checked = sum(map(check_swap_family, test_pairs))
    assert swap_cases_checked > 0

    # 5. Full balanced (2, b, 1) coprimality gcd(2^S - b^A, C_{2,b}(rot)) == 1
    coprime_base = filter(
        lambda bsa: bsa[2] < bsa[1] and math.gcd(bsa[2], bsa[1]) == 1,
        itertools.product((3, 5, 7, 9, 11, 15), range(2, 13), range(1, 12)),
    )

    def check_coprime_rotations(bsa: tuple[int, int, int]) -> int:
        b, S, A = bsa
        ml = christoffel_bits(S, A)
        D = (1 << S) - (b ** A)

        def rot_ok(r: int) -> int:
            rot = ml[r:] + ml[:r]
            assert math.gcd(D, gen_horner_drift(2, b, rot)) == 1
            return 1

        return sum(map(rot_ok, range(S)))

    coprime_rotations_checked = sum(map(check_coprime_rotations, coprime_base))
    assert coprime_rotations_checked > 0

    return {
        "elementary_two_pow_sub_odd_pow_solutions": solutions,
        "mersenne_balanced_cycles_verified": mersenne_verified,
        "b5_balanced_pairs_excluded_le15": checked_b5_pairs,
        "gen_2b_swap_nonconst_selectors_excluded": swap_cases_checked,
        "balanced_2b_full_coprime_rotations_verified": coprime_rotations_checked,
    }


def verify_subshift_free_vise(lean_dir: pathlib.Path) -> dict:
    """Verify subshift-free Lagarias-shift identity, boosted floors, and unrestricted stammer bounds."""
    p_sym, q_sym, x0_sym, d_sym = sp.symbols("p q x0 d", positive=True)
    TwoP = sp.Integer(2) ** p_sym
    ThreeQ = sp.Integer(3) ** q_sym
    x_exit = (ThreeQ * x0_sym + d_sym) / TwoP
    shift_res = sp.simplify(
        TwoP * ((TwoP - ThreeQ) * x_exit - d_sym)
        - ThreeQ * ((TwoP - ThreeQ) * x0_sym - d_sym)
    )
    assert shift_res == 0, f"Local block Lagarias shift residual failed: {shift_res}"

    async_lean = lean_dir / "CollatzAnalytic/AsyncSmoothDetFloor.lean"
    c27 = extract_lean_bool_list(async_lean, "c27List")
    c19 = extract_lean_bool_list(async_lean, "c19List")
    c485 = extract_lean_bool_list(async_lean, "c485List")
    c84 = extract_lean_bool_list(async_lean, "c84List")
    c1054 = c485 + c485 + c84

    def boosted_floor(U: tuple[int, ...], V: tuple[int, ...]) -> tuple[int, int, int, int]:
        aU, dU = fast_ones_drift(U)
        DU = (1 << len(U)) - (3 ** aU)
        det_uv = list_stammer_det(U, V)
        assert dU < det_uv
        floor_val = (det_uv + dU + DU - 1) // DU
        return DU, dU, det_uv, floor_val

    _, _, _, floor_27_19 = boosted_floor(c27, c19)
    assert floor_27_19 == 6667547, f"Expected 6667547, got {floor_27_19}"

    DU485, dU485, det_485_84, floor_485_84 = boosted_floor(c485, c84)
    assert floor_485_84 >= (1 << 92) and DU485 * (1 << 92) <= det_485_84 + dU485

    a1054, _ = fast_ones_drift(c1054)
    assert len(c1054) == 1054 and a1054 == 665
    det_485_1054 = list_stammer_det(c485, c1054)
    assert det_485_1054 == (1 << 1053) * (3 ** 306)
    assert DU485 < (3 ** 306)
    assert 20 * (10 ** 55) * ((1 << 57) ** 15) < (1 << 1053)

    V_sup = (0, 1, 1)
    Rem_sup = (0,) * 14 + (1,) * 6
    det_sup = abs(list_stammer_det(V_sup, Rem_sup))
    a_rem = sum(Rem_sup)
    q_V, c_V = fast_ones_drift(V_sup)
    lhs_scaled = (1 << a_rem) * det_sup
    rhs_scaled = (1 << len(Rem_sup)) * (((3 ** q_V) - (1 << len(V_sup))) * (3 ** a_rem) + (1 << a_rem) * c_V)
    assert lhs_scaled < rhs_scaled

    sparse_400 = (1, 1) + (0,) * 398
    a_sp, c_sp = fast_ones_drift(sparse_400)
    D_sp = (1 << 400) - (3 ** a_sp)
    assert c_sp == 5 and D_sp > (1 << 27) and c_sp % D_sp != 0
    assert (3 ** 2) * (15 * (10 ** 55) * (400 ** 14) + 1) < (1 << 398) * (1 << 2)
    assert ((3 ** 2 - 2 ** 2) * 1 + 5) * (15 * (10 ** 55) * (590 ** 14) + 1) <= (1 << 340)
    assert ((2 ** 5 - 3 ** 2) * (3 ** 240) + (1 << 240) * 5) * (15 * (10 ** 55) * (610 ** 14) + 1) <= (1 << 600) * (1 << 240)

    return {
        "local_lagarias_shift_residual": int(shift_res),
        "c27_c19_boosted_junction_floor": floor_27_19,
        "c485_c84_exceeds_2_pow_92": True,
        "c485_c1054_spread4_horizon_S": "2^57",
        "supercritical_v011_rem14_6_det_abs": det_sup,
        "supercritical_2a_scaled_bound_holds": True,
        "sparse_ghost_400_drift": c_sp,
    }


def main() -> None:
    base_dir = pathlib.Path(__file__).resolve().parent.parent
    lean_dir = base_dir / "lean4"
    sym_res = verify_symbolic_identities()
    tower_res = verify_cf_tower_smooth_determinants(lean_dir)
    split_res = verify_same_sa_split(lean_dir)
    dioph_res = verify_diophantine_routes(lean_dir)
    gen_ab_res = verify_general_ab_cocycle()
    balanced_swap_res = verify_balanced_2b_and_swap_closure()
    subshift_free_res = verify_subshift_free_vise(lean_dir)

    summary = {
        "symbolic_identities": sym_res,
        "cf_tower_determinants": tower_res,
        "same_sa_phase_split": split_res,
        "diophantine_routes": dioph_res,
        "general_ab_cocycle": gen_ab_res,
        "balanced_2b_and_swap_closure": balanced_swap_res,
        "subshift_free_vise": subshift_free_res,
    }
    out_path = pathlib.Path(__file__).resolve().parent / "results_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n")
    print("SYMPY_VERIFICATION_ALL_PASSED")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
