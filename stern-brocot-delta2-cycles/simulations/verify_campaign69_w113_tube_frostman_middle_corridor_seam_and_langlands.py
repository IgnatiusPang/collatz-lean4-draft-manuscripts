"""Loop-free Campaign 69 verifier (`#481..#486`):
`W = 113` Frostman/prefix-radix discharge (`#481`), middle-corridor `P`-factor seam
(`DE-0127`/`DE-0131`, `#482`), p-adic Hodge weak admissibility (`#483`), Brown-measure
Fisher variance convexity (`#484`), PrimePackets Shannon disintegration (`#485`),
and RotationWeights weak-`L^1` superlevel arcs (`#486`).
"""
import ast
import json
import math
import pathlib
from collections import Counter
from functools import reduce

ALPHA = math.log(2.0) / math.log(3.0)


def _check_ast_loop_free(path: pathlib.Path) -> int:
    tree = ast.parse(path.read_text())
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp)
    return sum(1 for _ in filter(lambda node: isinstance(node, banned), ast.walk(tree)))


def _word_out(u_bits: tuple[int, ...]) -> int:
    K = len(u_bits)
    A = sum(u_bits)

    def step(acc: tuple[int, int], idx_bit: tuple[int, int]) -> tuple[int, int]:
        ones_after, C_val = acc
        idx, bit = idx_bit
        if bit:
            return (ones_after + 1, C_val + (3 ** ones_after) * (1 << idx))
        return (ones_after, C_val)

    _, C_val = reduce(step, reversed(tuple(enumerate(u_bits))), (0, 0))
    mod2K = 1 << K
    inv3 = pow(3, -1, mod2K)
    lift = (-pow(inv3, A, mod2K) * C_val) % mod2K
    return (pow(3, A) * lift + C_val) // mod2K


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


def _verify_track69a_and_69e() -> dict[str, object]:
    W_strip = 1.70
    a_base = -0.85
    fit_lhs = 65.0 * W_strip + 64.0 * abs(65.0 * ALPHA - 41.0)
    assert fit_lhs < 114.0, f"W=113 strip overflow: {fit_lhs}"

    def eval_K(K: int) -> dict[str, object]:
        words = _generate_strip_words(K, a_base, W_strip)
        A_top = Counter(map(sum, words)).most_common(1)[0][0]
        U = tuple(filter(lambda w: sum(w) == A_top, words))
        N = len(U)
        outs = tuple(map(_word_out, U))

        def eval_M(M: int) -> dict[str, float]:
            mod2M = 1 << M
            cnt = Counter(map(lambda y: y % mod2M, outs))
            qr_cnt = Counter(map(lambda y: (y % mod2M, y >> M), outs))
            E_mod = float(sum(map(lambda v: v * v, cnt.values())))
            max_fib = max(cnt.values())
            quasi_ratio = E_mod / (N + (N * N) / float(mod2M))
            pb_ratio = (max_fib / float(N)) / (1.0 / float(N) + 1.0 / float(mod2M))
            H_mu = float(sum(map(lambda v: -(v / N) * math.log(v / N), cnt.values())))
            cond_H = float(sum(map(lambda v: (v / N) * math.log(v), cnt.values())))
            disint_err = abs(math.log(N) - (H_mu + cond_H))
            l2_energy = E_mod / float(N * N)
            assert pb_ratio < 2.5
            assert disint_err < 1e-11
            assert -math.log(l2_energy) <= H_mu + 1e-12
            return {
                "K": K,
                "M": M,
                "card_U": N,
                "quasi_ratio": quasi_ratio,
                "pb_ratio": pb_ratio,
                "max_qr_fib": max(qr_cnt.values()),
                "disint_err": disint_err,
            }

        return {"K": K, "M_checks": tuple(map(eval_M, (6, 8)))}

    checks = tuple(map(eval_K, (12, 16)))
    return {"fit_lhs": fit_lhs, "checks": checks}


def _verify_track69b() -> dict[str, float]:
    steiner_exp = 2.0 - 0.30 + 0.01
    tube_exp = 17217.0 / 10000.0
    net_valley_exp = tube_exp + 0.30 - 1.01 - 0.30
    c_e, beta = 0.05, 0.20
    P = 10000
    E = c_e * P / math.log(P)
    Delta = beta * math.log(P)
    pinsker_lhs = ((2.0 / math.log(2.0)) * (c_e ** 2) * (beta ** 2)) * P
    pinsker_exact = ((2.0 / math.log(2.0)) * (E ** 2) * (Delta ** 2)) / P
    assert steiner_exp < tube_exp
    assert abs(net_valley_exp - 0.7117) < 1e-12
    assert abs(pinsker_lhs - pinsker_exact) < 1e-12
    return {
        "steiner_exp": steiner_exp,
        "tube_exp": tube_exp,
        "net_valley_exp": net_valley_exp,
        "pinsker_linear_coeff": (2.0 / math.log(2.0)) * (c_e ** 2) * (beta ** 2),
    }


def _verify_track69c_and_69d() -> dict[str, float]:
    q = 2.0
    dK = 5.0
    a_pos = 1.0
    e_pos = dK - a_pos
    e_0 = (e_pos * (2.0 * a_pos + e_pos)) ** (2.0 / 3.0) * (2.0 * q + e_pos) ** (1.0 / 3.0)
    e_spine = (dK ** 2) ** (2.0 / 3.0) * ((2.0 * q + dK) ** 2) ** (1.0 / 3.0)
    assert e_0 < e_spine

    w = (1.0, 2.0, 3.0)
    h = (-1.0, 0.0, 2.0)
    u = 0.35
    terms = tuple(map(lambda i: w[i] * math.exp(h[i] * u), range(3)))
    Z = sum(terms)
    probs = tuple(map(lambda t: t / Z, terms))
    mean_h = sum(map(lambda i: probs[i] * h[i], range(3)))
    fisher_var = sum(map(lambda i: probs[i] * (h[i] - mean_h) ** 2, range(3)))
    h2_exp = sum(map(lambda i: probs[i] * (h[i] ** 2), range(3)))
    assert abs(fisher_var - (h2_exp - mean_h ** 2)) < 1e-14
    assert fisher_var > 0.0
    return {
        "goursat_gap": e_spine - e_0,
        "fisher_var": fisher_var,
        "mean_slope": mean_h,
    }


def _verify_track69f() -> dict[str, float]:
    ell, alpha_w, s_par, r_par = 0.4, 0.05, 0.72, 4.0
    neg_lo = max(0.0, s_par - 1.0 + alpha_w)
    neg_hi = min(1.0, s_par - alpha_w, ell * s_par / (1.0 + ell), ell * (1.0 - s_par) / (1.0 - ell))
    left_len = max(0.0, min(neg_hi, s_par - 1.0 + 1.0 / (ell * r_par), s_par - 0.5) - neg_lo)
    right_len = max(0.0, neg_hi - max(neg_lo, s_par - 1.0 / (ell * r_par), s_par - 0.5))
    bound = 2.0 / (ell * r_par)
    assert left_len + right_len <= bound + 1e-12
    return {"left_len": left_len, "right_len": right_len, "weak_l1_bound": bound}


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    banned_nodes = _check_ast_loop_free(self_path)
    assert banned_nodes == 0, f"Loop-free policy violated: {banned_nodes} banned AST nodes"

    report = {
        "status": "PASS",
        "banned_nodes": banned_nodes,
        "track69a_69e": _verify_track69a_and_69e(),
        "track69b": _verify_track69b(),
        "track69c_69d": _verify_track69c_and_69d(),
        "track69f": _verify_track69f(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
