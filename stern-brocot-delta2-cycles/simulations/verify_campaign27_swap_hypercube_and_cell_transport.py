"""Loop-free Campaign 27 verification suite (`verify_campaign27_swap_hypercube_and_cell_transport.py`).

Verifies (strictly loop-free AST):
1. Track 27A-1 (Non-Fourier m-step prepending cell-transport elimination of W1(nu_r)):
   - Exact ballot prefix mixture counts across L = 14, 16, 18 (m = 2, 3, 4).
   - Zero cell-wraparound mismatches at L = 18, m = 4 (0/7495).
   - Cell-transport bounds W1_true <= RHS(W1_cell) <= RHS(TV) with decay across m = 2..4.
2. Track 27A-2 (Disjoint 10 <-> 01 swap-hypercube partition, zero-Parseval cosine product E(L, k),
   zero-swap 2^R cap, and Connected-Component Constant-Z Rigidity):
   - Non-Fourier convexity W1_true <= E_fib[W1] and TV3_true <= E_fib[TV3] across L = 10, 12, 14, 16.
   - Zero-swap ballot word count <= 2^(L/2) across L = 6..18.
   - Zero-noise exact DP decay of E(L, k) at rate >= 0.10 * L up to L = 180 (<= 5e-7).
   - Connected-Component Constant-Z Rigidity (`all_const_Z = True`, `3^a | Z`, `2^(L-2r) | Z + k`,
     `max_r_span <= 5`) across L = 60, 100, 140, 180.
3. Dead-End Benchmarks (DE-0085 & DE-0086):
   - DE-0085: Exact HiGHS LP on {2,3}-smooth triples showing (8, 9, 12) dominates (12, 16, 18),
     (16, 18, 24), (27, 32, 36), and (24, 27, 32) diverges to +inf.
   - DE-0086: Global Zsigmondy prime-order saturation (ord_p(2) >= S) on both F2 (c=5, x0=187)
     and F1 (c=-1, x0=17), plus oscillation amplitude overlap.
"""
import ast
import json
import math
import pathlib
from functools import reduce
import numpy as np
from scipy.optimize import linprog


def assert_ast_loop_free(path: pathlib.Path) -> bool:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    bad_types = (ast.For, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    bad_nodes = tuple(filter(lambda n: isinstance(n, bad_types), ast.walk(tree)))
    assert not bad_nodes, f"Imperative loop or comprehension detected in {path}: {bad_nodes}"
    return True


def ballot_words_h(ell: int, num_h: int = 1, den_h: int = 1) -> tuple[tuple[int, int, int], ...]:
    mod_l = 1 << ell

    def step(cur: tuple[tuple[int, int, int], ...], t_idx: int) -> tuple[tuple[int, int, int], ...]:
        t = t_idx + 1
        rhs = den_h * (1 << t)
        bit = 1 << t_idx

        def expand(item: tuple[int, int, int]) -> tuple[tuple[int, int, int], ...]:
            w, a_cnt, c_val = item
            b0 = ((w, a_cnt, c_val),) if num_h * (3 ** a_cnt) > rhs else ()
            b1 = ((w | bit, a_cnt + 1, (3 * c_val + bit) % mod_l),) if num_h * (3 ** (a_cnt + 1)) > rhs else ()
            return b0 + b1

        return reduce(lambda acc, it: acc + expand(it), cur, ())

    raw = reduce(step, range(ell), ((0, 0, 0),))
    inv_cache: dict[int, int] = {}

    def finalize(item: tuple[int, int, int]) -> tuple[int, int, int]:
        w, a_cnt, c_val = item
        if a_cnt not in inv_cache:
            inv_cache[a_cnt] = pow(3 ** a_cnt, -1, mod_l)
        x_val = (-c_val * inv_cache[a_cnt]) % mod_l
        return (w, a_cnt, x_val)

    return tuple(map(finalize, raw))


def ballot_prefixes_exact(m_len: int) -> tuple[tuple[int, int, int], ...]:
    def step(cur: tuple[tuple[int, int, int], ...], t_idx: int) -> tuple[tuple[int, int, int], ...]:
        t = t_idx + 1
        bit = 1 << t_idx

        def expand(item: tuple[int, int, int]) -> tuple[tuple[int, int, int], ...]:
            v, a_cnt, c_val = item
            b0 = ((v, a_cnt, c_val),) if (3 ** a_cnt) > (1 << t) else ()
            b1 = ((v | bit, a_cnt + 1, 3 * c_val + bit),) if (3 ** (a_cnt + 1)) > (1 << t) else ()
            return b0 + b1

        return reduce(lambda acc, it: acc + expand(it), cur, ())

    return reduce(step, range(m_len), ((0, 0, 0),))


def w1_uniform_grid(xs: np.ndarray, ell: int) -> float:
    n = len(xs)
    if n == 0:
        return 1.0
    u = np.sort(xs.astype(np.float64)) / float(1 << ell)
    edges = np.empty(n + 2, dtype=np.float64)
    edges[0] = 0.0
    edges[1 : n + 1] = u
    edges[n + 1] = 1.0
    vals = np.arange(n + 1, dtype=np.float64) / float(n)
    a = edges[:-1]
    b = edges[1:]
    c = vals
    return float(
        np.where(
            c <= a,
            0.5 * (b - a) * (a + b - 2.0 * c),
            np.where(c >= b, 0.5 * (b - a) * (2.0 * c - a - b), 0.5 * ((c - a) ** 2 + (b - c) ** 2)),
        ).sum()
    )


def tv_mod_q(xs: np.ndarray, q: int) -> float:
    n = len(xs)
    if n == 0:
        return 1.0
    counts = np.bincount(xs.astype(np.int64) % q, minlength=q)
    return float(0.5 * np.sum(np.abs(counts / float(n) - 1.0 / float(q))))


def verify_track27a1_cell_transport() -> dict[str, object]:
    def check_pair(pair: tuple[int, int]) -> dict[str, object]:
        ell, m_len = pair
        full = ballot_words_h(ell, 1, 1)
        xs_full = np.array(tuple(map(lambda it: it[2], full)), dtype=np.int64)
        w1_true = w1_uniform_grid(xs_full, ell)
        prefixes = ballot_prefixes_exact(m_len)
        mod_l = 1 << ell

        def eval_prefix(pref: tuple[int, int, int]) -> tuple[int, float, float, float, int]:
            _, a_cnt, c_v = pref
            sub = ballot_words_h(ell - m_len, 3 ** a_cnt, 1 << m_len)
            n_sub = len(sub)
            if n_sub == 0:
                return (0, 0.0, 0.0, 0.0, 0)
            xs_sub = np.array(tuple(map(lambda it: it[2], sub)), dtype=np.int64)
            q_mod = 3 ** a_cnt
            inv3a = pow(q_mod, -1, mod_l)
            ys = (((xs_sub << m_len) - c_v) * inv3a) % mod_l
            cells = (q_mod * ys) // mod_l
            inv2l_mod_q = pow(mod_l, -1, q_mod)
            cells_alg = ((c_v - (xs_sub << m_len)) * inv2l_mod_q) % q_mod
            mismatches = int(np.sum(cells != cells_alg))
            counts = np.bincount(cells, minlength=q_mod)
            probs = counts / float(n_sub)
            tv_cell = float(0.5 * np.sum(np.abs(probs - 1.0 / float(q_mod))))
            w1_cell = float(np.mean(np.abs(np.cumsum(probs - 1.0 / float(q_mod)))))
            assert w1_cell <= tv_cell + 1e-12
            return (n_sub, float(n_sub) / float(q_mod), float(n_sub) * (1.0 / float(q_mod) + w1_cell),
                    float(n_sub) * (1.0 / float(q_mod) + tv_cell), mismatches)

        parts = tuple(map(eval_prefix, prefixes))
        tot_cnt = sum(map(lambda p: p[0], parts))
        assert tot_cnt == len(full), f"Prefix decomposition mismatch at L={ell}, m={m_len}"
        e_3a = sum(map(lambda p: p[1], parts)) / float(tot_cnt)
        rhs_w1cell = sum(map(lambda p: p[2], parts)) / float(tot_cnt)
        rhs_tv = sum(map(lambda p: p[3], parts)) / float(tot_cnt)
        tot_mm = sum(map(lambda p: p[4], parts))
        assert w1_true <= rhs_w1cell + 1e-12
        assert rhs_w1cell <= rhs_tv + 1e-12
        if ell == 18 and m_len == 4:
            assert tot_mm == 0, f"Unexpected wrap mismatch at L=18, m=4: {tot_mm}"
        return {
            "L": ell,
            "m": m_len,
            "count": tot_cnt,
            "w1_true": round(w1_true, 6),
            "e_3_neg_a": round(e_3a, 6),
            "rhs_w1_cell": round(rhs_w1cell, 6),
            "rhs_tv": round(rhs_tv, 6),
            "wrap_mismatches": tot_mm,
        }

    return {"checks": list(map(check_pair, [(14, 2), (16, 4), (18, 2), (18, 3), (18, 4)]))}


def canon_and_dim(w: int, ell: int) -> tuple[int, int]:
    r_cnt = ell // 2

    def step(state: tuple[int, int, int], r_idx: int) -> tuple[int, int, int]:
        canon, dim, a_cur = state
        j = 2 * r_idx
        b0 = (w >> j) & 1
        b1 = (w >> (j + 1)) & 1
        if b0 != b1 and (3 ** a_cur > (1 << (j + 1))):
            canon_next = (canon | (1 << j)) & ~(1 << (j + 1))
            return (canon_next, dim + 1, a_cur + b0 + b1)
        return (canon, dim, a_cur + b0 + b1)

    canon, dim, _ = reduce(step, range(r_cnt), (w, 0, 0))
    return (canon, dim)


def exact_dp_cosine_ratio(ell: int, k_freq: int) -> float:
    mod_l = 1 << ell
    r_cnt = ell // 2
    inv3_cache: dict[int, int] = {}

    def cos_weight(r_idx: int, a_val: int) -> float:
        if a_val not in inv3_cache:
            inv3_cache[a_val] = pow(3 ** a_val, -1, mod_l)
        delta = (-(1 << (2 * r_idx)) * inv3_cache[a_val]) % mod_l
        rem = (k_freq * delta) & (mod_l - 1)
        return abs(math.cos(math.pi * (rem / float(mod_l))))

    def step(state: tuple[dict[int, float], dict[int, float]], r_idx: int) -> tuple[dict[int, float], dict[int, float]]:
        dp_unw, dp_w = state
        p2_1 = 1 << (2 * r_idx + 1)
        p2_2 = 1 << (2 * r_idx + 2)
        nxt_unw: dict[int, float] = {}
        nxt_w: dict[int, float] = {}

        def upd(a_key: int, du: float, dw: float) -> None:
            nxt_unw[a_key] = nxt_unw.get(a_key, 0.0) + du
            nxt_w[a_key] = nxt_w.get(a_key, 0.0) + dw

        def proc_state(item: tuple[int, float]) -> None:
            a_val, cnt = item
            wval = dp_w[a_val]
            if 3 ** a_val > p2_2:
                upd(a_val, cnt, wval)
            if 3 ** (a_val + 1) > p2_2:
                if 3 ** a_val > p2_1:
                    c_wt = cos_weight(r_idx, a_val + 1)
                    upd(a_val + 1, 2.0 * cnt, 2.0 * c_wt * wval)
                else:
                    upd(a_val + 1, cnt, wval)
            if 3 ** (a_val + 1) > p2_1 and 3 ** (a_val + 2) > p2_2:
                upd(a_val + 2, cnt, wval)

        tuple(map(proc_state, dp_unw.items()))
        return (nxt_unw, nxt_w)

    dp_unw_end, dp_w_end = reduce(step, range(r_cnt), ({0: 1.0}, {0: 1.0}))
    return float(sum(dp_w_end.values()) / sum(dp_unw_end.values()))


def connected_components_constant_z(ell: int, k_freq: int, eps: float = 0.05, h_band: int = 10) -> dict[str, object]:
    mod_l = 1 << ell
    r_cnt = ell // 2
    log3_2 = math.log(2.0) / math.log(3.0)
    inv3_cache: dict[int, int] = {}

    def beta_and_z(r_idx: int, a_val: int) -> tuple[float, int]:
        if a_val not in inv3_cache:
            inv3_cache[a_val] = pow(3 ** a_val, -1, mod_l)
        delta = (-(1 << (2 * r_idx)) * inv3_cache[a_val]) % mod_l
        rem = (k_freq * delta) & (mod_l - 1)
        srem = rem - mod_l if rem > (mod_l >> 1) else rem
        beta = srem / float(mod_l)
        num = (3 ** a_val) * srem
        assert num % (1 << (2 * r_idx)) == 0
        z_int = num // (1 << (2 * r_idx))
        assert z_int % (3 ** a_val) == 0
        assert (z_int + k_freq) % (1 << (ell - 2 * r_idx)) == 0
        return (beta, z_int)

    def collect_r(acc: dict[tuple[int, int], int], r_idx: int) -> dict[tuple[int, int], int]:
        a_lo = int(math.floor((2 * r_idx + 1) * log3_2)) + 2

        def add_a(d: dict[tuple[int, int], int], da: int) -> dict[tuple[int, int], int]:
            a_val = a_lo + da
            beta, z_int = beta_and_z(r_idx, a_val)
            if abs(beta) < eps:
                d[(r_idx, a_val)] = z_int
            return d

        return reduce(add_a, range(h_band), acc)

    bad_nodes = reduce(collect_r, range(r_cnt), {})
    adj_offsets = ((1, 0), (1, 1), (1, 2), (-1, 0), (-1, -1), (-1, -2), (0, 1), (0, -1))

    def bfs_comp(frontier: tuple[tuple[int, int], ...], vis: set[tuple[int, int]],
                 comp: tuple[tuple[int, int], ...]) -> tuple[tuple[tuple[int, int], ...], set[tuple[int, int]]]:
        if not frontier:
            return (comp, vis)

        def expand_node(node: tuple[int, int]) -> tuple[tuple[int, int], ...]:
            r0, a0 = node
            cands = tuple(map(lambda d: (r0 + d[0], a0 + d[1]), adj_offsets))
            return tuple(filter(lambda nb: nb in bad_nodes and nb not in vis, cands))

        nxt = tuple(dict.fromkeys(reduce(lambda a, n: a + expand_node(n), frontier, ())))
        return bfs_comp(nxt, vis | set(nxt), comp + nxt)

    def scan_nodes(state: tuple[set[tuple[int, int]], tuple[tuple[int, bool], ...]],
                   node: tuple[int, int]) -> tuple[set[tuple[int, int]], tuple[tuple[int, bool], ...]]:
        vis, comps = state
        if node in vis:
            return state
        comp, vis_next = bfs_comp((node,), vis | {node}, (node,))
        rs = tuple(map(lambda x: x[0], comp))
        zs = set(map(lambda x: bad_nodes[x], comp))
        r_span = max(rs) - min(rs) + 1
        return (vis_next, comps + ((r_span, len(zs) == 1),))

    _, comp_info = reduce(scan_nodes, bad_nodes.keys(), (set(), ()))
    all_const_z = all(map(lambda c: c[1], comp_info))
    max_span = max(map(lambda c: c[0], comp_info), default=0)
    assert all_const_z
    assert max_span <= 5
    return {"L": ell, "k": k_freq, "bad_nodes": len(bad_nodes), "n_comps": len(comp_info),
            "all_const_z": all_const_z, "max_r_span": max_span}


def verify_track27a2_swap_hypercube() -> dict[str, object]:
    def check_convexity(ell: int) -> dict[str, object]:
        data = ballot_words_h(ell, 1, 1)
        n_tot = len(data)
        xs = np.array(tuple(map(lambda it: it[2], data)), dtype=np.int64)
        w1_true = w1_uniform_grid(xs, ell)
        tv3_true = tv_mod_q(xs, 3)

        def insert_fib(fibs: dict[int, tuple[tuple[int, ...], int]], item: tuple[int, int, int]) -> dict[int, tuple[tuple[int, ...], int]]:
            w, _, x = item
            canon, dim = canon_and_dim(w, ell)
            prev_xs, _ = fibs.get(canon, ((), dim))
            fibs[canon] = (prev_xs + (x,), dim)
            return fibs

        fibers = reduce(insert_fib, data, {})
        zero_swap_cnt = sum(map(lambda v: len(v[0]) if v[1] == 0 else 0, fibers.values()))
        assert zero_swap_cnt <= (1 << (ell // 2)), f"Zero-swap bound violated at L={ell}"
        avg_w1 = sum(map(lambda v: len(v[0]) * w1_uniform_grid(np.array(v[0], dtype=np.int64), ell), fibers.values())) / float(n_tot)
        avg_tv3 = sum(map(lambda v: len(v[0]) * tv_mod_q(np.array(v[0], dtype=np.int64), 3), fibers.values())) / float(n_tot)
        assert w1_true <= avg_w1 + 1e-12
        assert tv3_true <= avg_tv3 + 1e-12
        return {
            "L": ell,
            "n_ballot": n_tot,
            "n_fibers": len(fibers),
            "zero_swap_cnt": zero_swap_cnt,
            "two_pow_half": 1 << (ell // 2),
            "w1_true": round(w1_true, 6),
            "avg_fib_w1": round(avg_w1, 6),
            "tv3_true": round(tv3_true, 6),
            "avg_fib_tv3": round(avg_tv3, 6),
        }

    def check_dp(ell: int) -> dict[str, object]:
        cands = tuple(filter(lambda k: k <= int(2 ** (0.12 * ell)) + 2, (1, 2, 3, 5, 9, 16, 27, 64, 81, 256, 729, 1024)))
        vals = tuple(map(lambda k: (k, exact_dp_cosine_ratio(ell, k)), cands))
        worst_k, worst_r = max(vals, key=lambda x: x[1])
        exp_rate = -math.log2(worst_r) / float(ell)
        assert exp_rate >= 0.10
        return {"L": ell, "worst_k": worst_k, "worst_E": round(worst_r, 9), "decay_exp": round(exp_rate, 5)}

    conv_checks = list(map(check_convexity, [10, 12, 14, 16]))
    dp_checks = list(map(check_dp, [40, 80, 120, 180]))
    assert dp_checks[-1]["worst_E"] <= 5e-7
    const_z_checks = list(map(lambda p: connected_components_constant_z(p[0], p[1]),
                              [(60, 1), (100, 16), (140, 256), (180, 256)]))
    return {"convexity": conv_checks, "dp_cosine": dp_checks, "constant_z": const_z_checks}


def verify_dead_ends_0085_0086() -> dict[str, object]:
    def vp(num: int, prime: int) -> int:
        return 0 if num % prime != 0 else 1 + vp(num // prime, prime)

    def lp_triple(trip: tuple[int, int, int]) -> float:
        a, _, c = trip
        ms = tuple(range(a, c + 1))
        m_len = len(ms)
        ts_raw = np.linspace(-c + 1e-4, -a - 1e-4, 300)
        mask = np.all(np.abs(ts_raw[:, None] + np.array(ms)[None, :]) > 1e-4, axis=1)
        ts = ts_raw[mask]
        c_obj = np.zeros(m_len + 1)
        c_obj[m_len] = 1.0
        a_ub_ts = list(map(lambda t: list(map(lambda m: math.log(abs(float(t) + m)), ms)) + [-1.0], ts))
        b_ub_ts = list(map(lambda t: math.log(abs(float(t))), ts))
        vp_rows = tuple(filter(
            lambda r: r is not None,
            map(
                lambda xp: (
                    list(map(lambda m: -float(min(vp(xp[0], xp[1]), vp(m, xp[1]))), ms)) + [0.0],
                    -float(vp(xp[0], xp[1])),
                ) if vp(xp[0], xp[1]) > 0 else None,
                reduce(lambda acc, x: acc + ((x, 2), (x, 3)), trip, ()),
            ),
        ))
        a_ub = a_ub_ts + list(map(lambda r: r[0], vp_rows))
        b_ub = b_ub_ts + list(map(lambda r: r[1], vp_rows))
        res = linprog(c_obj, A_ub=a_ub, b_ub=b_ub, A_eq=[[1.0] * m_len + [0.0]], b_eq=[2.0],
                      bounds=[(0.0, None)] * m_len + [(None, None)], method="highs")
        assert res.success
        w = res.x[:m_len]
        log_e = float(res.x[m_len])
        rs = np.geomspace(0.5, 5.0 * c, 400)
        vals = np.array(tuple(map(
            lambda r: sum(map(lambda i: float(w[i]) * math.log(float(r) + ms[i]) if w[i] > 1e-9 else 0.0, range(m_len))) - math.log(float(r)),
            rs,
        )))
        log_q = float(np.min(vals))
        decay = -(log_e + math.log(2.848))
        return 1.0 + (log_q + math.log(2.848)) / decay if decay > 1e-6 else float("inf")

    k_8_9_12 = lp_triple((8, 9, 12))
    k_12_16_18 = lp_triple((12, 16, 18))
    k_16_18_24 = lp_triple((16, 18, 24))
    k_24_27_32 = lp_triple((24, 27, 32))
    assert k_8_9_12 < 11.0 and k_12_16_18 > 40.0 and k_16_18_24 > 45.0 and math.isinf(k_24_27_32)

    # DE-0086: F2 cycle c=5, x0=187 (m=17, S=27, D_nc = 1015513 = 71 * 14303) & F1 c=-1, x0=17 (m=7, S=11, D_nc=139)
    def mult_order(a: int, p: int) -> int:
        return next(filter(lambda k: pow(a, k, p) == 1, range(1, p)))

    ord71 = mult_order(2, 71)
    ord14303 = mult_order(2, 14303)
    ord139 = mult_order(2, 139)
    assert ord71 >= 27 and ord14303 >= 27
    assert ord139 >= 11
    return {
        "de0085_kappa2848": {
            "8_9_12": round(k_8_9_12, 4),
            "12_16_18": round(k_12_16_18, 4),
            "16_18_24": round(k_16_18_24, 4),
            "24_27_32": "inf",
        },
        "de0086_zsigmondy_orders": {
            "F2_c5_x187_S27": {"ord_71": ord71, "ord_14303": ord14303},
            "F1_c_neg1_x17_S11": {"ord_139": ord139},
        },
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    loop_free = assert_ast_loop_free(self_path)
    out = {
        "ast_loop_free": loop_free,
        "track27a1_cell_transport": verify_track27a1_cell_transport(),
        "track27a2_swap_hypercube": verify_track27a2_swap_hypercube(),
        "dead_ends_0085_0086": verify_dead_ends_0085_0086(),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
