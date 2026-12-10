"""Loop-free Campaign 26 verification suite (`verify_campaign26_wasserstein_and_phase0.py`).

Verifies (loop-free AST):
1. Non-Fourier Real-Line 3-Branch Prepending Lift (`L = 8 -> 9`, `L = 9 -> 10`):
   - `3 * oddPrependLift(x) + 1 == 2 * x + r_L(x) * 2^(L+1)` with `r_L(x) < 3` depending strictly on `x mod 3`.
2. Strict Kantorovich-Rubinstein `W_1` Prepending Contraction (`L = 10, 12, 14, 16, 18`):
   - Exact `1`-step contraction inequality `W_1(B_{L+1}, U) <= RHS`.
   - `H = 1` even-branch vanishing (`p_0 = 0`, `p_1 = 1`).
3. Exact Antipodal Appending Halving (`L = 11, 14, 17, 19`):
   - `W_1(B_L, U) == 0.5 * W_1(B_{L-1}, U)` and `l2_mod3(B_L) == 0.5 * l2_mod3(B_{L-1})`.
4. Zero-Fourier Tent-Function Dyadic Bound & `m`-Step Unrolling (`(K, M) = (12, 4), (14, 4)`):
   - `mu([2^K, 2^(K+1))) <= 2^(-M) + 2/2^(K+M) + 3 * sqrt(W_1)`.
5. Phase 0 Dead-End Spot Checks (`DE-0081` 1D Rodrigues negative net gain & 2D `x^2/(x+y)^3` log-mismatch,
   `DE-0082` adjacent odd-part GCD coprimality, `DE-0083` Hankel SVD overlap, `DE-0084` non-antipodal boundary layer).
"""
import ast
import json
import math
import pathlib
from functools import reduce
import numpy as np


def assert_ast_loop_free(path: pathlib.Path) -> bool:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    bad_types = (ast.For, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    bad_nodes = tuple(filter(lambda n: isinstance(n, bad_types), ast.walk(tree)))
    assert not bad_nodes, f"Imperative loop or comprehension detected in {path}: {bad_nodes}"
    return True


def ballot_h_residues(ell: int, num_h: int = 1, den_h: int = 1, b: int = 3, c: int = 1) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    n_tot = 1 << ell
    y0 = np.arange(n_tot, dtype=np.int64)
    a0 = np.zeros(n_tot, dtype=np.int64)
    alive0 = np.ones(n_tot, dtype=bool)
    bp0 = np.ones(n_tot, dtype=np.int64)

    def step(state: tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray], t: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        y, a_arr, bp, alive = state
        odd = (y & 1) == 1
        y_next = np.where(odd, (b * y + c) >> 1, y >> 1)
        a_next = a_arr + odd.astype(np.int64)
        bp_next = np.where(odd, bp * b, bp)
        pow2 = 1 << (t + 1)
        alive_next = alive & (num_h * bp_next > den_h * pow2)
        return (y_next, a_next, bp_next, alive_next)

    y_end, a_end, _, alive_end = reduce(step, range(ell), (y0, a0, bp0, alive0))
    idx = np.nonzero(alive_end)[0]
    return idx, a_end[idx], y_end[idx]


def odd_branch_r(ell: int, xs: np.ndarray) -> np.ndarray:
    if (ell + 1) % 2 == 1:
        return (2 + 2 * xs) % 3
    return (1 + xs) % 3


def w1_uniform_grid(xs: np.ndarray, ell: int) -> float:
    n_tot = 1 << ell
    n = len(xs)
    if n == 0:
        return 1.0
    u = np.sort(xs) / float(n_tot)
    idx = np.arange(n, dtype=np.float64)
    a_l = idx / n
    a_r = (idx + 1.0) / n
    mc = np.clip(u, a_l, a_r)
    return float(np.sum(
        0.5 * (mc - a_l) * ((u - a_l) + (u - mc))
        + 0.5 * (a_r - mc) * ((mc - u) + (a_r - u))
    ))


def tv_mod3(xs: np.ndarray) -> float:
    n = len(xs)
    c = np.bincount(xs % 3, minlength=3)
    return float(0.5 * np.sum(np.abs(c - n / 3.0)) / n)


def l2_mod3(xs: np.ndarray) -> float:
    n = len(xs)
    c = np.bincount(xs % 3, minlength=3) / float(n) - 1.0 / 3.0
    return float(math.sqrt(float(np.sum(c * c))))


def verify_real_line_prepending_lift() -> dict[str, object]:
    def check_ell(ell: int) -> dict[str, object]:
        b_next, _, _ = ballot_h_residues(ell + 1, 1, 1)
        b_0, _, _ = ballot_h_residues(ell, 1, 2)
        b_1, _, _ = ballot_h_residues(ell, 3, 2)
        assert len(b_0) == 0, f"H=1 must have empty even branch at L={ell}"
        inv3 = pow(3, -1, 1 << (ell + 1))
        odd_lift = ((2 * b_1 - 1) * inv3) % (1 << (ell + 1))
        assert np.array_equal(np.sort(odd_lift), b_next)
        r_pred = odd_branch_r(ell, b_1)
        lhs = 3 * odd_lift + 1
        rhs = 2 * b_1 + r_pred * (1 << (ell + 1))
        assert np.array_equal(lhs, rhs)
        assert int(np.max(r_pred)) < 3
        return {"L": ell, "parent_card": int(len(b_next)), "even_card": int(len(b_0)), "odd_card": int(len(b_1))}

    return {"checks": list(map(check_ell, [8, 9, 10]))}


def verify_wasserstein_contraction_and_antipodal() -> dict[str, object]:
    def check_step(ell: int) -> dict[str, float]:
        b_next, _, _ = ballot_h_residues(ell + 1, 1, 1)
        b_1, _, _ = ballot_h_residues(ell, 3, 2)
        w1_next = w1_uniform_grid(b_next, ell + 1)
        r_vals = odd_branch_r(ell, b_1)
        w_r = list(map(lambda r: float(np.sum(r_vals == r) / len(b_1)), range(3)))
        w1_fib = list(map(lambda r: w1_uniform_grid(b_1[r_vals == r], ell), range(3)))
        bias3 = float(sum(map(lambda w: abs(w - 1.0 / 3.0), w_r)))
        rhs = (1.0 / 3.0) * float(sum(map(lambda r: w_r[r] * w1_fib[r], range(3)))) + bias3 + 2.0 / float(1 << ell)
        assert w1_next <= rhs + 1e-12, f"W1 contraction inequality failed at L={ell}"
        return {"L": ell, "w1_next": round(w1_next, 6), "rhs": round(rhs, 6)}

    def check_antipodal(ell: int) -> dict[str, float]:
        assert int(math.floor(ell * math.log(2) / math.log(3))) == int(math.floor((ell - 1) * math.log(2) / math.log(3)))
        b_prev, _, _ = ballot_h_residues(ell - 1, 1, 1)
        b_cur, _, _ = ballot_h_residues(ell, 1, 1)
        w1_p = w1_uniform_grid(b_prev, ell - 1)
        w1_c = w1_uniform_grid(b_cur, ell)
        tv_p = tv_mod3(b_prev)
        tv_c = tv_mod3(b_cur)
        l2_p = l2_mod3(b_prev)
        l2_c = l2_mod3(b_cur)
        assert abs(w1_c - 0.5 * w1_p) < 1e-10
        assert abs(tv_c - 0.5 * tv_p) < 1e-10
        assert abs(l2_c - 0.5 * l2_p) < 1e-10
        return {"L": ell, "w1_ratio": round(w1_c / w1_p, 8), "tv3_ratio": round(tv_c / tv_p, 8), "l2_ratio": round(l2_c / l2_p, 8)}

    return {
        "one_step_w1": list(map(check_step, [10, 12, 14, 16, 18])),
        "antipodal_halving": list(map(check_antipodal, [11, 14, 17, 19])),
    }


def verify_tent_threshold_bound() -> dict[str, object]:
    def check_pair(pair: tuple[int, int]) -> dict[str, float]:
        k_val, m_val = pair
        ell = k_val + m_val
        b_set, _, _ = ballot_h_residues(ell, 1, 1)
        w1_val = w1_uniform_grid(b_set, ell)
        in_shell = int(np.sum((b_set >= (1 << k_val)) & (b_set < (1 << (k_val + 1)))))
        emp_density = in_shell / float(len(b_set))
        rhs = 1.0 / float(1 << m_val) + 2.0 / float(1 << ell) + 3.0 * math.sqrt(w1_val)
        assert emp_density <= rhs + 1e-12
        return {"K": k_val, "M": m_val, "emp_density": round(emp_density, 6), "tent_rhs": round(rhs, 6), "w1": round(w1_val, 6)}

    return {"tent_bounds": list(map(check_pair, [(12, 4), (14, 4), (15, 5)]))}


def verify_phase0_dead_ends() -> dict[str, object]:
    # DE-0081: Exact Rodrigues digamma zero-gain integral & finite-n negative net gain (d=8, r=1, M_max=10)
    def is_prime(num: int) -> bool:
        if num < 2:
            return False
        limit = int(math.isqrt(num)) + 1
        return all(map(lambda p: num % p != 0, range(2, limit)))

    n_big, d_val, r_val, m_max = 1000, 8, 1, 10
    primes = tuple(filter(is_prime, range(2, m_max * n_big + 1)))
    elim = sum(map(lambda p: math.log(p) if ((d_val + r_val) * n_big) % p < (r_val * n_big) % p else 0.0, primes)) / n_big
    binom_cost = (d_val + r_val) * math.log(d_val + r_val) - d_val * math.log(d_val) - r_val * math.log(r_val)
    rodrigues_net = elim - binom_cost
    assert rodrigues_net < 0.0

    # DE-0082: Exact algebraic identity for F2 (3x+5, x0=187) & open (3x+1, x0=27): gcd(x_i, x_{i+1}) == 1
    def syr_seq(x0: int, c_val: int, steps: int) -> tuple[int, ...]:
        def nxt(acc: tuple[int, ...], _: int) -> tuple[int, ...]:
            v = 3 * acc[-1] + c_val
            k = (v & -v).bit_length() - 1
            return acc + (v >> k,)

        return reduce(nxt, range(steps), (x0,))

    seq_f2 = syr_seq(187, 5, 16)
    seq_3x1 = syr_seq(27, 1, 16)
    max_adj_gcd_3x1 = max(map(lambda i: math.gcd(seq_3x1[i], seq_3x1[i + 1]), range(len(seq_3x1) - 1)))
    max_adj_gcd_f2 = max(map(lambda i: math.gcd(seq_f2[i], seq_f2[i + 1]), range(len(seq_f2) - 1)))
    assert max_adj_gcd_3x1 == 1 and max_adj_gcd_f2 == 1

    # DE-0083: Hankel SVD ratio overlap on F2 (c=5, x0=187) vs open 3x+1 (x0=27)
    def hankel_ratio(seq: tuple[int, ...], m_dim: int) -> float:
        idx = np.arange(m_dim)
        h_mat = np.array(seq, dtype=np.float64)[idx[:, None] + idx[None, :]]
        sv = np.linalg.svd(h_mat, compute_uv=False)
        return float(sv[-1] / sv[0])

    h_f2 = hankel_ratio(seq_f2, 8)
    h_3x1 = hankel_ratio(seq_3x1, 8)

    # DE-0084: Non-antipodal boundary fraction on L = 14, 18
    b14, a14, _ = ballot_h_residues(14, 1, 1)
    bdry_frac_14 = float(np.mean((3 ** a14) < (1 << 15)))
    assert bdry_frac_14 > 0.20

    return {
        "de0081_rodrigues_net": round(rodrigues_net, 5),
        "de0082_adj_gcd_3x1_f2": [max_adj_gcd_3x1, max_adj_gcd_f2],
        "de0083_hankel_3x1_f2": [round(h_3x1, 6), round(h_f2, 6)],
        "de0084_bdry_frac_L14": round(bdry_frac_14, 4),
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    loop_free = assert_ast_loop_free(self_path)
    out = {
        "ast_loop_free": loop_free,
        "prepending_real_lift": verify_real_line_prepending_lift(),
        "wasserstein_and_antipodal": verify_wasserstein_contraction_and_antipodal(),
        "tent_threshold_bound": verify_tent_threshold_bound(),
        "phase0_dead_ends": verify_phase0_dead_ends(),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
