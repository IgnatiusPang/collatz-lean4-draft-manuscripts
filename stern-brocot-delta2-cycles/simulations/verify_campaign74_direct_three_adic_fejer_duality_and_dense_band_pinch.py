"""Loop-free Campaign 74 verifier (#505..#508):
DE-0163 prefix Fourier-spike barrier & direct 2-adic-to-3-adic L^2 duality (#505),
non-negative Fejer-kernel spectral duality & Bohr split (#506),
fixed-ones wordC injectivity & 3 A / |U| diagonal 3-adic L^2 cap (#507), and
low-shell dense-band escape/deep-residence & monochromatic word split (#508).
"""
import ast
import cmath
import json
import math
import pathlib
from collections import Counter
from functools import reduce

ALPHA = math.log(2.0) / math.log(3.0)
LOG35_2 = math.log(35.0 / 2.0) / math.log(2.0)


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


def _bin_entropy(p: float) -> float:
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -(p * math.log(p) + (1.0 - p) * math.log(1.0 - p)) / math.log(2.0)


def _bin_entropy_deriv(p: float) -> float:
    return math.log((1.0 - p) / p) / math.log(2.0)


def verify_track74a() -> dict[str, object]:
    # 1. DE-0163 universal quarter-circle spike check
    K1, K2, M_spike, A1_spike = 9, 7, 11, 5
    lhs_cond = (3 ** A1_spike) * ((1 << (K1 + K2)) + (1 << K1))
    rhs_cond = 1 << (K1 + K2 + M_spike - 2)
    assert lhs_cond <= rhs_cond
    raw_pref = _generate_strip_words(K1, -0.8675, 1.735)
    U1 = tuple(filter(lambda w: sum(w) == A1_spike, raw_pref))
    assert len(U1) > 0
    mod2M_s = 1 << M_spike
    xi0 = pow(3, A1_spike, mod2M_s)
    q1_vals = tuple(map(lambda w: (_zero_pad_lift_val(K1, K2 + M_spike, A1_spike, w) >> (K1 + K2)) % mod2M_s, U1))
    ft_val = sum(map(lambda q: cmath.exp(complex(0.0, 2.0 * math.pi * ((xi0 * q) % mod2M_s) / mod2M_s)), q1_vals)) / len(U1)
    spike_norm_sq = abs(ft_val) ** 2
    assert spike_norm_sq >= 0.5

    # 2. Direct full-word 2-adic-to-3-adic L^2 bounded-wrap & shifted-autocorr duality
    def check_case(K: int) -> tuple[int, dict[str, float]]:
        M = (58 * K) // 100
        A = round(K * ALPHA)
        U = tuple(filter(lambda w: sum(w) == A, _generate_strip_words(K, -0.8675, 1.735)))
        assert len(U) > 0
        mod3 = 3 ** A
        mod2M = 1 << M
        T_bound = (2 * mod3) // mod2M
        step = (1 << (K + M)) % mod3
        q_cnt = Counter(map(lambda w: _zero_pad_lift_val(K, M, A, w) >> K, U))
        nu_cnt = Counter(map(lambda w: _word_c(w) % mod3, U))
        l2_q = sum(map(lambda c: c * c, q_cnt.values())) / float(len(U) ** 2)
        shifted_auto = sum(
            map(
                lambda t: sum(
                    map(
                        lambda kv: kv[1] * nu_cnt.get((kv[0] + t * step) % mod3, 0),
                        nu_cnt.items(),
                    )
                )
                / float(len(U) ** 2),
                range(-T_bound, T_bound + 1),
            )
        )
        assert l2_q <= shifted_auto + 1e-12
        rhs_ref = 1.0 / len(U) + 1.0 / mod2M
        assert shifted_auto <= 3.0 * rhs_ref
        return K, {
            "U_card": float(len(U)),
            "T_bound": float(T_bound),
            "l2_q": round(l2_q, 6),
            "shifted_auto": round(shifted_auto, 6),
            "ratio_to_target": round(shifted_auto / rhs_ref, 4),
        }

    cases = dict(map(check_case, (12, 14, 16)))
    return {
        "de0163_spike_norm_sq": round(spike_norm_sq, 6),
        "cases": cases,
    }


def verify_track74b() -> dict[str, object]:
    def check_fejer(K: int) -> tuple[int, dict[str, float]]:
        M = (58 * K) // 100
        A = round(K * ALPHA)
        U = tuple(filter(lambda w: sum(w) == A, _generate_strip_words(K, -0.8675, 1.735)))
        assert len(U) > 0
        N = 3 ** A
        mod2M = 1 << M
        assert mod2M <= N
        T_bound = (2 * N) // mod2M
        s = (1 << (K + M)) % N
        nu_cnt = Counter(map(lambda w: _word_c(w) % N, U))
        nu_vec = tuple(map(lambda r: nu_cnt.get(r, 0) / float(len(U)), range(N)))
        shifted_auto = sum(
            map(
                lambda t: sum(
                    map(
                        lambda kv: kv[1] * nu_cnt.get((kv[0] + t * s) % N, 0),
                        nu_cnt.items(),
                    )
                )
                / float(len(U) ** 2),
                range(-T_bound, T_bound + 1),
            )
        )

        # Compute zmodFT of nu_vec and fejerBohrKernel on 1..N-1
        two_pi_over_N = 2.0 * math.pi / N

        def ft_nu(eta: int) -> float:
            val = sum(map(lambda kv: (kv[1] / float(len(U))) * cmath.exp(complex(0.0, two_pi_over_N * ((eta * kv[0]) % N))), nu_cnt.items()))
            return abs(val) ** 2

        def kernel_val(eta: int) -> float:
            if (eta * s) % N == 0:
                return float(2 * T_bound + 1)
            val = sum(map(lambda j: cmath.exp(complex(0.0, two_pi_over_N * ((eta * j * s) % N))), range(2 * T_bound + 1)))
            return (abs(val) ** 2) / float(2 * T_bound + 1)

        zero_mode = 2.0 * (2 * T_bound + 1) / float(N)
        assert zero_mode <= 10.0 / mod2M + 1e-12
        ac_terms = tuple(map(lambda eta: (eta, ft_nu(eta), kernel_val(eta)), range(1, N)))
        assert all(map(lambda tpl: tpl[2] >= -1e-12, ac_terms))
        fejer_rhs = zero_mode + (2.0 / N) * sum(map(lambda tpl: tpl[1] * tpl[2], ac_terms))
        assert shifted_auto <= fejer_rhs + 1e-11

        delta = 1.0
        l2_nu = sum(map(lambda v: v * v, nu_vec))
        major_terms = tuple(filter(lambda tpl: tpl[2] > delta, ac_terms))
        bohr_rhs = 10.0 / mod2M + 2.0 * delta * l2_nu + (2.0 / N) * sum(map(lambda tpl: tpl[1] * tpl[2], major_terms))
        assert shifted_auto <= bohr_rhs + 1e-11
        return K, {
            "N_mod3": float(N),
            "zero_mode": round(zero_mode, 6),
            "zero_mode_cap": round(10.0 / mod2M, 6),
            "fejer_rhs": round(fejer_rhs, 6),
            "major_arc_count": float(len(major_terms)),
            "bohr_rhs": round(bohr_rhs, 6),
        }

    return {"cases": dict(map(check_fejer, (10, 12)))}


def verify_track74c() -> dict[str, object]:
    def check_wordc(K_a: tuple[int, float]) -> tuple[int, dict[str, float]]:
        K, a_base = K_a
        A = round(K * ALPHA)
        U = tuple(filter(lambda w: sum(w) == A, _generate_strip_words(K, a_base, 1.753)))
        assert len(U) > 0
        wcs = tuple(map(_word_c, U))
        assert len(set(wcs)) == len(U)
        ceil = 3 * A * (3 ** A)
        assert max(wcs) < ceil
        mod3 = 3 ** A
        nu_cnt = Counter(map(lambda c: c % mod3, wcs))
        max_mult = max(nu_cnt.values())
        assert max_mult <= 3 * A
        l2_nu = sum(map(lambda c: c * c, nu_cnt.values())) / float(len(U) ** 2)
        assert l2_nu <= (3.0 * A) / len(U) + 1e-12
        return K, {
            "U_card": float(len(U)),
            "max_wordc_ratio_3A3A": round(max(wcs) / float(ceil), 5),
            "max_mod3A_mult": float(max_mult),
            "mult_cap": float(3 * A),
            "l2_nu": round(l2_nu, 6),
            "l2_cap": round((3.0 * A) / len(U), 6),
        }

    return {"cases": dict(map(check_wordc, ((14, -1.30), (16, -1.27), (18, -0.8675))))}


def verify_track74d() -> dict[str, object]:
    # Branch 2 dense-band escape vs deep-residence trichotomy
    E, P, k0 = 60, 480, 12
    c_esc = 0.01
    L = (8,) * E
    K = (5,) * E
    h_deep = (1.0,) * (E - 1) + (4.5,)  # S_esc = 1, S_band = 59 => 2*1*(140) = 280 > 59 -> intermediate KL
    h_very_deep = (1.0,) * E  # S_esc = 0, S_band = 60 => 0 <= 60 -> deep branch
    S_esc_d = sum(map(lambda v: 1 if v > LOG35_2 else 0, h_very_deep))
    S_band_d = sum(map(lambda v: 1 if v <= LOG35_2 else 0, h_very_deep))
    assert 2 * S_esc_d * (k0 + 128) <= S_band_d

    S_esc_i = sum(map(lambda v: 1 if v > LOG35_2 else 0, h_deep))
    S_band_i = sum(map(lambda v: 1 if v <= LOG35_2 else 0, h_deep))
    assert S_band_i / (2.0 * (k0 + 128)) < S_esc_i < c_esc * P
    kl_total = sum(
        map(
            lambda idx: L[idx] * (_bin_entropy(ALPHA) - _bin_entropy(K[idx] / L[idx]))
            + (K[idx] - L[idx] * ALPHA) * _bin_entropy_deriv(ALPHA),
            range(E),
        )
    )
    rhs_inter = (2.0 / math.log(2.0)) * (((S_band_i / (2.0 * (k0 + 128))) * LOG35_2 * ALPHA) ** 2) / P
    assert kl_total >= rhs_inter

    # Branch 3 monochromatic parity-word congruence fibre cap
    X0, L_star = 1000, 10  # X0 <= 2^10 = 1024 -> 100% distinct
    mod2L = 1 << L_star
    S_states = tuple(range(X0, 2 * X0, 3))
    fibres = Counter(map(lambda x: x % mod2L, S_states))
    cap_distinct = (X0 - 1) // mod2L + 1
    assert cap_distinct == 1
    assert max(fibres.values()) <= cap_distinct
    assert len(fibres) == len(S_states)

    X0_big, L_star_small = 1000, 6  # (999 // 64) + 1 = 16
    fibres_big = Counter(map(lambda x: x % (1 << L_star_small), S_states))
    cap_big = (X0_big - 1) // (1 << L_star_small) + 1
    assert max(fibres_big.values()) <= cap_big
    assert len(fibres_big) >= len(S_states) / cap_big

    return {
        "kl_total": round(kl_total, 4),
        "rhs_inter": round(rhs_inter, 6),
        "branch3_distinct_when_X0_le_2powL": len(fibres),
        "branch3_cap_big": cap_big,
        "branch3_distinct_words_big": len(fibres_big),
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    banned = _check_ast_loop_free(self_path)
    assert banned == 0, f"Forbidden AST loop/comprehension nodes: {banned}"
    result = {
        "verifier": "verify_campaign74_direct_three_adic_fejer_duality_and_dense_band_pinch.py",
        "banned_nodes": banned,
        "track74a": verify_track74a(),
        "track74b": verify_track74b(),
        "track74c": verify_track74c(),
        "track74d": verify_track74d(),
        "status": "PASS",
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign74_direct_three_adic_fejer_duality_and_dense_band_pinch.py | Approved | 2026-12-17
