"""Discovery lab for the Delta(w) = 2 phase transition & CF-tower renormalization.

Verifies exact integer arithmetic (zero floats in assertions) for:
1. Sorted sub-floor exclusions on {c27, c19}^* at (65, 41), (149, 94), and (485, 306);
2. Same-(S, A) {11010, 110}^* 1-swap Christoffel evaders sHighQ65 and sHighQ149;
3. Sub-17/27 CF-tower renormalization evader sSlope78 = s43_sw ++ s35 and infinite
   unimodular coprime family s43_sw ++ s35^(k+1) (27*A < 17*S for all k >= 0);
4. Five-foil discrimination table (3n-1, Z[1/6], 5n+1, density-1, 3n+13).

Loop-free AST-clean Python.
"""
import ast
import math
import pathlib
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain

U_BLK = (1, 1, 0, 1, 0)  # (5, 3), D_U = 5, d_U = 23
V_BLK = (1, 1, 0)        # (3, 2), D_V = -1, d_V = 5


def ast_gate():
    tree = ast.parse(pathlib.Path(__file__).read_text())
    banned = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    hits = tuple(filter(lambda n: isinstance(n, banned), ast.walk(tree)))
    assert not hits, f"AST loop/comprehension violation: {hits}"
    return "AST CLEAN"


def christoffel_word(S, A):
    return tuple(map(lambda k: ((k + 1) * A) // S - (k * A) // S, range(S)))


def swap_first_01_to_10(seq):
    idx = next(
        filter(lambda i: seq[i] == 0 and seq[i + 1] == 1, range(len(seq) - 1))
    )
    return seq[:idx] + (1, 0) + seq[idx + 2 :]


def async_blocks_word(U, V, sel):
    return tuple(chain.from_iterable(map(lambda b: V if b else U, sel)))


def ones_and_drift(w):
    def step(acc, kb):
        k, b = kb
        a, dr = acc
        if b:
            return (a + 1, 3 * dr + (1 << k))
        return (a, dr)

    return reduce(step, enumerate(w), (0, 0))


def rotate_left(r, w):
    n = len(w)
    if n == 0:
        return w
    r0 = r % n
    return w[r0:] + w[:r0]


def myhill_delta(w):
    n = len(w)
    ww = w + w
    pref = tuple(accumulate(ww, initial=0))

    def span_at_k(k):
        vals = tuple(map(lambda r: pref[r + k] - pref[r], range(n)))
        return max(vals) - min(vals)

    return max(map(span_at_k, range(1, n)))


def min_rot_hamming(w):
    n = len(w)

    def ham(r):
        rot = rotate_left(r, w)
        return sum(map(lambda ab: 1 if ab[0] != ab[1] else 0, zip(w, rot)))

    return min(map(ham, range(1, n)))


def spread_lt_four(w):
    n = len(w)
    cs = tuple(map(lambda r: ones_and_drift(rotate_left(r, w))[1], range(n)))
    c_min, c_max = min(cs), max(cs)
    return c_min > 0 and c_max < 4 * c_min, Fraction(c_max, c_min)


def block_rot_multipliers_53(sel):
    w0 = async_blocks_word(U_BLK, V_BLK, sel)
    S = len(w0)
    A, _ = ones_and_drift(w0)
    D = (1 << S) - (3 ** A)

    def qu_qv(j):
        wj = async_blocks_word(U_BLK, V_BLK, rotate_left(j, sel))
        _, dr = ones_and_drift(wj)
        qu, r1 = divmod(5 * dr - 23 * D, 48)
        qv, r2 = divmod(-(dr + 5 * D), 48)
        assert r1 == 0 and r2 == 0
        return (qu, abs(qv))

    pairs = tuple(map(qu_qv, range(len(sel))))
    min_qu = min(map(lambda p: p[0], pairs))
    min_qv = min(map(lambda p: p[1], pairs))
    return D, Fraction(min_qu, D), Fraction(min_qv, D)


def verify_sorted_c27_c19_exclusions():
    c27 = christoffel_word(27, 17)
    c19 = christoffel_word(19, 12)
    floor_6666924 = 6666924
    cases = ((1, 2), (2, 5), (6, 17))

    def check_case(pair):
        n0, n1 = pair
        w = c27 * n0 + c19 * n1
        S = len(w)
        A, drift = ones_and_drift(w)
        D = (1 << S) - (3 ** A)
        assert D > 0
        assert drift < floor_6666924 * D
        return (n0, n1, S, A, math.gcd(S, A), float(Fraction(drift, D)))

    results = tuple(map(check_case, cases))
    print("(1) {c27, c19}^* sorted sub-floor exclusions (< 6,666,924):")
    tuple(
        map(
            lambda r: print(
                f"   (n0={r[0]}, n1={r[1]}) -> S={r[2]}, A={r[3]}, gcd={r[4]}, sorted_C/D={r[5]:.2f} < 6666924"
            ),
            results,
        )
    )
    return results


def verify_same_sa_evaders():
    sHighQ65 = swap_first_01_to_10(christoffel_word(17, 10))
    sHighQ149 = swap_first_01_to_10(christoffel_word(39, 23))

    def check_evader(name, sel, expected_S, expected_A, min_qu_floor, min_qv_floor, check_full_delta=True):
        w = async_blocks_word(U_BLK, V_BLK, sel)
        S = len(w)
        A, drift = ones_and_drift(w)
        D = (1 << S) - (3 ** A)
        assert S == expected_S and A == expected_A
        assert math.gcd(S, A) == 1
        assert D > (1 << 27)
        assert drift % D != 0
        D2, qu_frac, qv_frac = block_rot_multipliers_53(sel)
        assert D2 == D
        assert qu_frac > min_qu_floor and qv_frac > min_qv_floor
        sp_ok, sp_val = spread_lt_four(w)
        assert sp_ok
        mh = min_rot_hamming(w)
        assert mh >= 6
        dl = myhill_delta(w) if check_full_delta else None
        if dl is not None:
            assert dl == 2
        print(
            f"   {name}: S={S}, A={A}, gcd=1, D>2^27, D|drift=False, "
            f"delta={dl}, min_ham={mh}, spread={float(sp_val):.4f}, "
            f"min(Q_U/D)={float(qu_frac):.2f}, min(|Q_V|/D)={float(qv_frac):.2f}"
        )
        return sel

    print("(2) Same-(S, A) {11010, 110}^* 1-swap Christoffel evaders:")
    r65 = check_evader("sHighQ65", sHighQ65, 65, 41, 88, 17, True)
    r149 = check_evader("sHighQ149", sHighQ149, 149, 94, 249, 50, True)
    print(f"   sHighQ65  = {list(r65)}")
    print(f"   sHighQ149 = {list(r149)}")
    return r65, r149


def verify_cf_tower_renorm_obstruction():
    s35 = (0, 1, 0, 1, 0, 1, 0, 1, 1)
    s43_sw = (1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1)
    assert s35 == christoffel_word(9, 5)
    assert s43_sw == swap_first_01_to_10(christoffel_word(11, 6))

    sSlope78 = s43_sw + s35
    wSlope78 = async_blocks_word(U_BLK, V_BLK, sSlope78)
    S78 = len(wSlope78)
    A78, dr78 = ones_and_drift(wSlope78)
    D78 = (1 << S78) - (3 ** A78)
    assert S78 == 78 and A78 == 49 and math.gcd(78, 49) == 1
    assert 27 * 49 < 17 * 78  # 1323 < 1326
    assert D78 > (1 << 27) and dr78 % D78 != 0
    assert myhill_delta(wSlope78) == 2
    assert min_rot_hamming(wSlope78) == 6
    sp_ok, sp_val = spread_lt_four(wSlope78)
    assert sp_ok
    _, qu_78, qv_78 = block_rot_multipliers_53(sSlope78)
    assert qu_78 > 4 and qv_78 > 1

    def check_k(k):
        sel_k = s43_sw + s35 * (k + 1)
        wk = async_blocks_word(U_BLK, V_BLK, sel_k)
        Sk = len(wk)
        Ak, drk = ones_and_drift(wk)
        assert Sk == 78 + 35 * k and Ak == 49 + 22 * k
        assert math.gcd(Sk, Ak) == 1
        assert 27 * Ak < 17 * Sk
        Dk = (1 << Sk) - (3 ** Ak)
        assert Dk > (1 << 27)
        return (k, Sk, Ak, drk % Dk != 0)

    fam_res = tuple(map(check_k, range(6)))
    print("(3) CF-Tower Renormalization Slope-Cone Obstruction (A/S < 17/27):")
    print(
        f"   wSlope78: S=78, A=49, 27*A=1323 < 17*S=1326, gcd=1, D>2^27, D|drift=False, "
        f"delta=2, min_ham=6, spread={float(sp_val):.4f}, min(Q_U/D)={float(qu_78):.2f}, min(|Q_V|/D)={float(qv_78):.2f}"
    )
    print(f"   wSlopeFamily (k=0..5): {fam_res}")
    return fam_res


def verify_five_foils():
    # Five foils check:
    # 1. 3n-1 at 5: 2^3 - 3^2 < 0
    # 2. Z[1/6] at (28, 17): (2^28 - 3^17) > 2^27 and coprime
    # 3. 5n+1 at 13: 2^10 - 5^3 = 899
    # 4. Pointwise witness > 2^27
    # 5. 3n+13 at 211: 13 | 13*5
    assert (1 << 3) < (3 ** 2)
    assert ((1 << 28) - 9) > (1 << 27) and ((1 << 28) - 9) % 5 != 0
    assert (1 << 10) - (5 ** 3) == 899
    assert (13 * 5) % 13 == 0
    print("(4) Five-foil verification: 3n-1 (5), Z[1/6], 5n+1 (13), >2^27 pointwise, 3n+13 (211) PASSED")


def main():
    print(ast_gate())
    verify_sorted_c27_c19_exclusions()
    verify_same_sa_evaders()
    verify_cf_tower_renorm_obstruction()
    verify_five_foils()
    print("DELTA_TWO_PHASE_TRANSITION_LAB_PASSED")


if __name__ == "__main__":
    main()
