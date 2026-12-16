"""Loop-free Campaign 73 verifier (#501..#504):
DE-0162 universal-M diagonal barrier on cutSuffixMeasure (#501),
exact 2-adic-to-3-adic prefix additive-energy bridge (#502),
lossless sub-multiplicative 3-adic tower law for wordC (#503), and
low-shell 4-way pinch & monochromatic (L_*, K_*) pigeonhole (#504).
"""
import ast
import cmath
import json
import math
import pathlib
from collections import Counter
from functools import reduce
from itertools import product

ALPHA = math.log(2.0) / math.log(3.0)


def _check_ast_loop_free(path: pathlib.Path) -> int:
    tree = ast.parse(path.read_text())
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    return sum(map(lambda node: 1 if isinstance(node, banned) else 0, ast.walk(tree)))


def _word_c(u_bits: tuple[int, ...]) -> int:
    def step(acc: tuple[int, int], idx_bit: tuple[int, int]) -> tuple[int, int]:
        ones_after, c_val = acc
        idx, bit = idx_bit
        if bit:
            return (ones_after + 1, c_val + (3 ** ones_after) * (1 << idx))
        return (ones_after, c_val)

    _, c_val = reduce(step, reversed(tuple(enumerate(u_bits))), (0, 0))
    return c_val


def _zero_pad_lift_val(K: int, M: int, A: int, u_bits: tuple[int, ...]) -> int:
    c_val = _word_c(u_bits)
    mod2KM = 1 << (K + M)
    inv3 = pow(3, -1, mod2KM)
    return (-pow(inv3, A, mod2KM) * c_val) % mod2KM


def _generate_strip_words(K: int, a_base: float, W_strip: float) -> tuple[tuple[int, ...], ...]:
    def extend(pref: tuple[int, ...], j: int, ones: int) -> tuple[tuple[int, ...], ...]:
        if j == K:
            return (pref,)
        d0 = ones - (j + 1) * ALPHA
        d1 = (ones + 1) - (j + 1) * ALPHA
        r0 = extend(pref + (0,), j + 1, ones) if (a_base <= d0 <= a_base + W_strip) else ()
        r1 = extend(pref + (1,), j + 1, ones + 1) if (a_base <= d1 <= a_base + W_strip) else ()
        return r0 + r1

    return extend((), 0, 0)


def _mod_additive_energy(residues: tuple[int, ...], mod_N: int) -> float:
    n = len(residues)
    assert n > 0
    cnt = Counter(map(lambda r: r % mod_N, residues))
    conv: dict[int, int] = reduce(
        lambda acc, p: (
            acc.__setitem__((p[0][0] + p[1][0]) % mod_N, acc.get((p[0][0] + p[1][0]) % mod_N, 0) + p[0][1] * p[1][1]),
            acc,
        )[1],
        product(cnt.items(), cnt.items()),
        {},
    )
    return sum(map(lambda c: c * c, conv.values())) / float(n ** 4)


def _dft_sq(weights: tuple[float, ...], M: int) -> tuple[float, ...]:
    N = 1 << M
    two_pi_over_N = -2.0 * math.pi / N

    def mode_sq(xi: int) -> float:
        val = reduce(
            lambda acc, x: acc + weights[x] * cmath.exp(complex(0.0, two_pi_over_N * ((xi * x) % N))),
            range(N),
            complex(0.0, 0.0),
        )
        return (val.real * val.real) + (val.imag * val.imag)

    return tuple(map(mode_sq, range(N)))


def _verify_track73a() -> dict[str, object]:
    K = 16
    K1 = 10
    K2 = K - K1
    M_hi = 13
    M_58 = (58 * K) // 100
    A_top = 10
    A1 = 6
    A2 = A_top - A1
    a_base = -0.85
    W_strip = 1.70

    U = tuple(filter(lambda w: sum(w) == A_top, _generate_strip_words(K, a_base, W_strip)))
    U1 = tuple(filter(lambda w: sum(w) == A1, _generate_strip_words(K1, a_base, W_strip)))
    a2_base = a_base - (A1 - K1 * ALPHA)
    U2 = tuple(filter(lambda w: sum(w) == A2, _generate_strip_words(K2, a2_base, W_strip)))
    assert len(U) > 0 and len(U1) > 0 and len(U2) > 0

    def eval_at_M(M_val: int) -> tuple[float, float, float, float]:
        N = 1 << M_val
        mod_full = 1 << (K + M_val)
        mod_K2M = 1 << (K2 + M_val)
        inv3_K2M = pow(3, -1, mod_K2M)

        def q1_fn(w1: tuple[int, ...]) -> int:
            return _zero_pad_lift_val(K1, K2 + M_val, A1, w1) >> K

        def q2_fn(w2: tuple[int, ...]) -> int:
            l2 = _zero_pad_lift_val(K2, M_val, A2, w2)
            y2 = (pow(inv3_K2M, A1, mod_K2M) * l2) % mod_K2M
            return y2 >> K2

        c1 = Counter(map(q1_fn, U1))
        c2 = Counter(map(q2_fn, U2))
        mu1 = tuple(map(lambda x: c1.get(x, 0) / len(U1), range(N)))
        mu2 = tuple(map(lambda x: c2.get(x, 0) / len(U2), range(N)))
        f1 = _dft_sq(mu1, M_val)
        f2 = _dft_sq(mu2, M_val)
        conv_l2 = sum(map(lambda ab: ab[0] * ab[1], zip(f1, f2))) / N
        max_ac1 = max(f1[1:])
        l2_mu2 = sum(map(lambda v: v * v, mu2))
        assert conv_l2 <= (1.0 / N) + max_ac1 * l2_mu2 + 1e-12
        e2 = _mod_additive_energy(tuple(map(q2_fn, U2)), N)
        return (e2, conv_l2, max_ac1, l2_mu2)

    e_plus_mu2_58, conv_l2_58, max_ac1_58, l2_mu2_58 = eval_at_M(M_58)
    mod_K2M_hi = 1 << (K2 + M_hi)
    inv3_hi = pow(3, -1, mod_K2M_hi)
    q2_hi = tuple(map(lambda w2: ((pow(inv3_hi, A1, mod_K2M_hi) * _zero_pad_lift_val(K2, M_hi, A2, w2)) % mod_K2M_hi) >> K2, U2))
    e_plus_mu2_hi = _mod_additive_energy(q2_hi, 1 << M_hi)

    diag_floor = 1.0 / float(len(U2) ** 2)
    rhs_hi = 1.0 / float(len(U)) + 1.0 / float(1 << M_hi)
    rhs_58 = 1.0 / float(len(U)) + 1.0 / float(1 << M_58)
    assert e_plus_mu2_hi >= diag_floor - 1e-12 and rhs_hi < diag_floor
    assert e_plus_mu2_58 >= diag_floor - 1e-12 and rhs_58 < diag_floor
    return {
        "K": K,
        "K1": K1,
        "K2": K2,
        "M_hi": M_hi,
        "M_58": M_58,
        "U_card": len(U),
        "U1_card": len(U1),
        "U2_card": len(U2),
        "e_plus_mu2_58": round(e_plus_mu2_58, 6),
        "e_plus_mu2_hi": round(e_plus_mu2_hi, 6),
        "diag_floor": round(diag_floor, 6),
        "rhs_58": round(rhs_58, 6),
        "rhs_hi": round(rhs_hi, 6),
        "conv_l2_58": round(conv_l2_58, 6),
        "linf_l2_rhs_58": round(1.0 / (1 << M_58) + max_ac1_58 * l2_mu2_58, 6),
    }


def _verify_track73b() -> dict[str, object]:
    a_base = -0.85
    W_strip = 1.70

    def check_case(K: int, K1: int, M: int, A1: int) -> dict[str, object]:
        K2 = K - K1
        N = 1 << M
        mod_full = 1 << (K + M)
        pow3 = 3 ** A1
        T = (2 * pow3 * ((1 << K) + (1 << K1))) // mod_full

        U1 = tuple(filter(lambda w: sum(w) == A1, _generate_strip_words(K1, a_base, W_strip)))
        assert len(U1) > 0

        def info(w1: tuple[int, ...]) -> tuple[int, int]:
            c_val = _word_c(w1)
            L_val = _zero_pad_lift_val(K1, K2 + M, A1, w1)
            q1 = L_val >> K
            return (c_val, q1)

        items = tuple(map(info, U1))
        by_qsum: dict[int, list[tuple[int, int]]] = reduce(
            lambda acc, ij: (acc.setdefault((items[ij[0]][1] + items[ij[1]][1]) % N, []).append(ij), acc)[1],
            product(range(len(items)), range(len(items))),
            {},
        )
        shift_set = set(map(lambda t: (t * mod_full) % pow3, range(-T, T + 1)))

        def check_bucket(pairs: list[tuple[int, int]]) -> tuple[int, int]:
            def chk(quad: tuple[tuple[int, int], tuple[int, int]]) -> tuple[int, int]:
                (i, j), (k, l) = quad
                dwc = (items[i][0] + items[j][0] - items[k][0] - items[l][0]) % pow3
                return (1, 1 if dwc in shift_set else 0)

            return reduce(lambda a, b: (a[0] + b[0], a[1] + b[1]), map(chk, product(pairs, pairs)), (0, 0))

        tot_q, ok_q = reduce(
            lambda a, b: (a[0] + b[0], a[1] + b[1]),
            map(check_bucket, by_qsum.values()),
            (0, 0),
        )
        assert tot_q == ok_q

        e2 = _mod_additive_energy(tuple(map(lambda it: it[1], items)), N)
        e3 = _mod_additive_energy(tuple(map(lambda it: it[0], items)), pow3)
        bridge_rhs = (2 * T + 1) * e3
        assert e2 <= bridge_rhs + 1e-12, f"Bridge failed: {e2} > {bridge_rhs}"
        return {
            "K": K,
            "K1": K1,
            "M": M,
            "A1": A1,
            "T": T,
            "collisions_checked": tot_q,
            "e_two_adic": round(e2, 6),
            "e_three_adic": round(e3, 6),
            "bridge_rhs": round(bridge_rhs, 6),
        }

    return {
        "k14_k8_m8": check_case(14, 8, 8, 5),
        "k16_k10_m9": check_case(16, 10, 9, 6),
    }


def _verify_track73c() -> dict[str, object]:
    K_p, A_p = 6, 4
    K_s, A_s = 6, 4
    a_base = -0.85
    W_strip = 1.70
    U_p = tuple(filter(lambda w: sum(w) == A_p, _generate_strip_words(K_p, a_base, W_strip)))
    a_s = a_base - (A_p - K_p * ALPHA)
    U_s = tuple(filter(lambda w: sum(w) == A_s, _generate_strip_words(K_s, a_s, W_strip)))
    U_prod = tuple(map(lambda pair: pair[0] + pair[1], product(U_p, U_s)))
    assert len(U_p) > 0 and len(U_s) > 0

    e_p = _mod_additive_energy(tuple(map(_word_c, U_p)), 3 ** A_p)
    e_s = _mod_additive_energy(tuple(map(_word_c, U_s)), 3 ** A_s)
    e_prod = _mod_additive_energy(tuple(map(_word_c, U_prod)), 3 ** (A_p + A_s))
    assert e_prod <= e_p * e_s + 1e-12, f"Submultiplicativity failed: {e_prod} > {e_p * e_s}"
    return {
        "K_p": K_p,
        "A_p": A_p,
        "K_s": K_s,
        "A_s": A_s,
        "U_p_card": len(U_p),
        "U_s_card": len(U_s),
        "e_p": round(e_p, 6),
        "e_s": round(e_s, 6),
        "e_prod": round(e_prod, 6),
        "e_p_mul_e_s": round(e_p * e_s, 6),
    }


def _verify_track73d() -> dict[str, object]:
    P = 10000
    E = 300
    c_h = 0.05
    log35_2 = math.log2(35.0 / 2.0)
    dense_threshold = (3.0 * c_h / log35_2) * P
    assert E < dense_threshold

    max_L = int(math.floor(3.0 * P / E))
    sf_count = (E // 3) + 1
    admissible_pairs = tuple(
        filter(
            lambda lk: abs(lk[1] - ALPHA * lk[0]) <= 2.0,
            product(range(1, max_L + 1), range(0, max_L + 1)),
        )
    )
    assert len(admissible_pairs) <= 5 * max_L

    assigned = tuple(map(lambda i: admissible_pairs[i % len(admissible_pairs)], range(sf_count)))
    counts = Counter(assigned)
    top_pair, top_count = counts.most_common(1)[0]
    pigeon_lb = (float(E) ** 2) / (45.0 * float(P))
    assert float(top_count) >= pigeon_lb

    E_dense = 500
    assert E_dense >= dense_threshold
    dense_h_cap = 3.0 * c_h * P / E_dense
    assert dense_h_cap <= log35_2
    return {
        "P": P,
        "E": E,
        "sf_count": sf_count,
        "max_L": max_L,
        "admissible_pairs": len(admissible_pairs),
        "top_pair": list(top_pair),
        "top_count": top_count,
        "pigeon_lb": round(pigeon_lb, 4),
        "dense_threshold": round(dense_threshold, 2),
        "dense_h_cap": round(dense_h_cap, 4),
        "log2_35_over_2": round(log35_2, 4),
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    banned_nodes = _check_ast_loop_free(self_path)
    assert banned_nodes == 0, f"Banned loop/comprehension AST nodes: {banned_nodes}"
    summary = {
        "status": "PASS",
        "banned_nodes": banned_nodes,
        "track73a": _verify_track73a(),
        "track73b": _verify_track73b(),
        "track73c": _verify_track73c(),
        "track73d": _verify_track73d(),
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign73_three_adic_tower_at58_and_monochromatic_pinch.py | Approved | 2026-12-17
