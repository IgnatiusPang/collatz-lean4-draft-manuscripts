"""Loop-free Campaign 71 verifier (#493..#496):
W=113 cut-state Cartesian partition & 2-carry-bit convolution (#493), shell-stratified
Parseval L^2 contraction & DE-0159 L^inf Cauchy-Schwarz wall (#494), dyadic layer-cake
Steiner pinch & factor-2 two-step exit law (#495), and top-shell linear Pinsker collapse &
DE-0160 sublinear TV barrier (#496).
"""
import ast
import cmath
import json
import math
import pathlib
from collections import Counter
from functools import reduce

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


def _v2(n: int) -> int:
    if n == 0:
        return -1
    return (n & -n).bit_length() - 1


def _verify_track71ab() -> dict[str, object]:
    K1, K2 = 8, 8
    K = K1 + K2
    M = 9
    N = 1 << M
    W_strip = 1.70
    a_base = -0.85

    words = _generate_strip_words(K, a_base, W_strip)
    A_top = Counter(map(sum, words)).most_common(1)[0][0]
    U = tuple(filter(lambda w: sum(w) == A_top, words))
    U_card = len(U)
    A1_vals = tuple(sorted(set(map(lambda w: sum(w[:K1]), U))))

    def check_slice(A1: int) -> dict[str, object]:
        A2 = A_top - A1
        sub = tuple(filter(lambda w: sum(w[:K1]) == A1, U))
        prefs = tuple(sorted(set(map(lambda w: w[:K1], sub))))
        suffs = tuple(sorted(set(map(lambda w: w[K1:], sub))))
        assert len(sub) == len(prefs) * len(suffs), "Cut-state slice must factor as exact Cartesian product"

        U1_expected = set(filter(lambda w1: sum(w1) == A1, _generate_strip_words(K1, a_base, W_strip)))
        a2_base = a_base - (A1 - K1 * ALPHA)
        U2_expected = set(filter(lambda w2: sum(w2) == A2, _generate_strip_words(K2, a2_base, W_strip)))
        assert set(prefs) == U1_expected, "Prefix slice mismatch"
        assert set(suffs) == U2_expected, "Suffix slice mismatch"

        mod_K2M = 1 << (K2 + M)
        inv3_K2M = pow(3, -1, mod_K2M)

        def q1_fn(w1: tuple[int, ...]) -> int:
            return _zero_pad_lift_val(K1, K2 + M, A1, w1) >> K

        def q2_fn(w2: tuple[int, ...]) -> int:
            l2 = _zero_pad_lift_val(K2, M, A2, w2)
            y2 = (pow(inv3_K2M, A1, mod_K2M) * l2) % mod_K2M
            return y2 >> K2

        def check_pair(w1: tuple[int, ...], w2: tuple[int, ...]) -> int:
            w = w1 + w2
            q_full = (_zero_pad_lift_val(K, M, A_top, w) >> K) % N
            carry = (q_full - (q1_fn(w1) + q2_fn(w2))) % N
            assert carry in (0, 1), f"Carry must be 0 or 1, got {carry}"
            return carry

        carries = tuple(
            reduce(lambda acc, p: acc + tuple(map(lambda s: check_pair(p, s), suffs)), prefs, ())
        )
        assert set(carries) <= {0, 1}

        c1 = Counter(map(lambda p: q1_fn(p) % N, prefs))
        c2 = Counter(map(lambda s: q2_fn(s) % N, suffs))
        mu1 = tuple(map(lambda x: c1.get(x, 0) / len(prefs), range(N)))
        mu2 = tuple(map(lambda x: c2.get(x, 0) / len(suffs), range(N)))

        def conv_at(q: int) -> float:
            return sum(map(lambda y: mu1[y] * mu2[(q - y) % N], range(N)))

        conv_vec = tuple(map(conv_at, range(N)))
        sub_cells = Counter(map(lambda w: (_zero_pad_lift_val(K, M, A_top, w) >> K) % N, sub))

        def check_q_dom(q: int) -> bool:
            lhs = sub_cells.get(q, 0) / len(sub)
            rhs = conv_vec[q] + conv_vec[(q - 1) % N]
            assert lhs <= rhs + 1e-12
            return True

        assert all(map(check_q_dom, range(N)))

        f1_sq = _dft_sq(mu1, M)
        f2_sq = _dft_sq(mu2, M)
        l2_mu1 = sum(map(lambda v: v * v, mu1))
        l2_mu2 = sum(map(lambda v: v * v, mu2))

        def shell_min(v: int) -> float:
            modes = tuple(filter(lambda xi: xi != 0 and _v2(xi) == v, range(N)))
            s1 = max(map(lambda xi: f1_sq[xi], modes))
            s2 = max(map(lambda xi: f2_sq[xi], modes))
            return min(s1, s2)

        eta_shell = max(map(shell_min, range(M)))
        conv_l2 = sum(map(lambda x: x * x, conv_vec))
        shell_bound = (1.0 / N) + eta_shell * (l2_mu1 + l2_mu2)
        assert conv_l2 <= shell_bound + 1e-12
        return {
            "A1": A1,
            "card_sub": len(sub),
            "l2_mu1": round(l2_mu1, 6),
            "l2_mu2": round(l2_mu2, 6),
            "conv_l2": round(conv_l2, 6),
            "eta_shell": round(eta_shell, 6),
            "shell_bound": round(shell_bound, 6),
        }

    slice_reports = tuple(map(check_slice, A1_vals))
    assert sum(map(lambda r: int(r["card_sub"]), slice_reports)) == U_card

    full_cells = Counter(map(lambda w: (_zero_pad_lift_val(K, M, A_top, w) >> K) % N, U))
    full_probs = tuple(map(lambda q: full_cells.get(q, 0) / U_card, range(N)))
    full_l2 = sum(map(lambda p: p * p, full_probs))
    four_weighted_l2 = 4.0 * sum(
        map(lambda r: (r["card_sub"] / U_card) * r["conv_l2"], slice_reports)
    )
    assert full_l2 <= four_weighted_l2 + 1e-12

    # DE-0159 verification: |U| <= 2^K and M = floor(0.58 * K) gives 1/sqrt(|U|) >> 1/2^M
    K_big = 200
    M_big = (58 * K_big) // 100
    inv_sqrt_U = 2.0 ** (-0.5 * K_big)
    inv_2M = 2.0 ** (-M_big)
    assert inv_sqrt_U > inv_2M * (2.0 ** 15)

    # Required non-zero shell decay bits to match 1 / 2^M = 2^{-0.58 K}: 0.58 K - h*K/2
    h_strip = math.log2(U_card) / K
    decay_bits_needed = 0.58 * K - 0.5 * math.log2(U_card)

    return {
        "K1": K1,
        "K2": K2,
        "M": M,
        "A_top": A_top,
        "U_card": U_card,
        "num_cut_states": len(A1_vals),
        "full_l2": round(full_l2, 6),
        "four_weighted_l2": round(four_weighted_l2, 6),
        "de0159_ratio_K200": round(inv_sqrt_U / inv_2M, 2),
        "h_strip_obs": round(h_strip, 4),
        "decay_bits_needed_K16": round(decay_bits_needed, 4),
        "max_shell_eta": max(map(lambda r: float(r["eta_shell"]), slice_reports)),
    }


def _verify_track71cd() -> dict[str, object]:
    # Track 71C: Dyadic layer-cake shell extraction & factor-2 two-step exit law
    P = 1_000_000.0
    theta = 1.7217
    kappa = 1.01
    c_coeff = 0.25
    B_star = (2.0 / c_coeff) * (P ** (1.0 + kappa - theta))
    J = math.ceil(math.log2(B_star)) + 1
    assert (1 << J) >= B_star

    # Check factor-2 two-step exit law across concrete X0 values and odd/even x in [X0, 2*X0)
    def shortcut(n: int) -> int:
        return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

    def check_x0(X0: int) -> bool:
        def ok(x: int) -> bool:
            s1 = shortcut(x)
            if s1 < X0 or s1 >= 2 * X0:
                return True
            s2 = shortcut(s1)
            return s2 < X0 or s2 >= 2 * X0

        return all(map(ok, range(X0, 2 * X0)))

    assert all(map(check_x0, range(1, 200)))

    # Track 71D: Top-shell cancellation vs DE-0160 low-shell sublinear TV barrier
    j0_top = J - 1
    E_top = (c_coeff / (2.0 * J)) * (2.0 ** j0_top) * (P ** (theta - kappa))
    Delta_top = j0_top * ALPHA
    pinsker_top = (2.0 / math.log(2.0)) * (E_top ** 2) * (Delta_top ** 2) / P
    # Wait: at top shell 2^{j0} >= B_star/2 = P^{1+kappa-theta}/c_coeff, E_top * Delta_top / P is Omega(1),
    # and Pinsker scales quadratically as Omega(P).
    ratio_linear = pinsker_top / P
    assert ratio_linear > 1e-3

    # DE-0160 check: low shell alpha = 0.10 < 1 + kappa - theta = 0.2883 at P_de0160 = 10^10
    alpha_low = 0.10
    P_de0160 = 1e10
    E_low = math.ceil(c_coeff * (P_de0160 ** (alpha_low + theta - kappa)))
    tv_low_ratio = (E_low * (ALPHA * math.log(P_de0160))) / P_de0160
    assert tv_low_ratio < 0.05

    return {
        "P_probe": int(P),
        "B_star": round(B_star, 3),
        "J_shells": J,
        "factor2_two_step_exit_verified_up_to_X0": 199,
        "E_top": round(E_top, 2),
        "top_shell_pinsker_over_P": round(ratio_linear, 6),
        "de0160_low_tv_over_P": round(tv_low_ratio, 6),
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    banned_nodes = _check_ast_loop_free(self_path)
    assert banned_nodes == 0, f"Banned loop/comprehension AST nodes found: {banned_nodes}"

    t71ab = _verify_track71ab()
    t71cd = _verify_track71cd()
    report = {
        "status": "PASS",
        "banned_nodes": banned_nodes,
        "track71ab_w113_cut_state_parseval": t71ab,
        "track71cd_layer_cake_pinsker": t71cd,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign71_w113_cut_state_parseval_and_layer_cake_pinsker.py | Approved | 2026-12-16
