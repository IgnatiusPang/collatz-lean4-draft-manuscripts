#!/usr/bin/env python3
"""Campaign 58 permanent verifier: OpenAI Family 383 EffectiveABC composite radical
surplus & composite skew-product contraction, Family 382 2-block carry-pinch
threshold (DE-0139), unconditional positive backward-tree / 3-adic martingale
optional-stopping duality, Family 159 ErdosReciprocal critical alpha=1 tree
growth + Doob L^2 maximal inequality (DE-0138), and integrated 74-module Tao
(2019 / 2022) Remark 1.16 discharge audit.

Strictly AST loop-free (zero for/while/comprehensions).
"""

from __future__ import annotations

import ast
import cmath
import functools
import itertools
import json
import math
import re
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np


TAO_MODULES: tuple[str, ...] = (
    "CollatzLean/SyracuseCore.lean",
    "CollatzAnalytic/ChernoffBoxIntegral.lean",
    "CollatzAnalytic/ChernoffDiscretePMF.lean",
    "CollatzAnalytic/ChernoffExpTail.lean",
    "CollatzAnalytic/ChernoffLocalLimit.lean",
    "CollatzAnalytic/ChernoffLocalLimitMain.lean",
    "CollatzAnalytic/ChernoffTiltedFourier.lean",
    "CollatzAnalytic/Section6FineScaleDecay.lean",
    "CollatzAnalytic/Section6ParsevalSplit.lean",
    "CollatzAnalytic/Section6PrefixInjectivity.lean",
    "CollatzAnalytic/Section6StepOscillation.lean",
    "CollatzAnalytic/Section6ZModFourier.lean",
    "CollatzAnalytic/Section7EpochPigeonhole.lean",
    "CollatzAnalytic/Section7EpochSetup.lean",
    "CollatzAnalytic/Section7EpochTracker.lean",
    "CollatzAnalytic/Section7HoldPMF.lean",
    "CollatzAnalytic/Section7Lemma710LargeTriangles.lean",
    "CollatzAnalytic/Section7Lemma79Vertical.lean",
    "CollatzAnalytic/Section7PairCombinators.lean",
    "CollatzAnalytic/Section7PascalCore.lean",
    "CollatzAnalytic/Section7Proposition117.lean",
    "CollatzAnalytic/Section7Proposition117Main.lean",
    "CollatzAnalytic/Section7Proposition73.lean",
    "CollatzAnalytic/Section7RenewalStopEquivA.lean",
    "CollatzAnalytic/Section7RenewalStopEquivB.lean",
    "CollatzAnalytic/Section7StopLemma77.lean",
    "CollatzAnalytic/Section7StopProcess.lean",
    "CollatzAnalytic/Section7StopTailBounds.lean",
    "CollatzAnalytic/Section7StripCovering.lean",
    "CollatzAnalytic/Section7TriangleGeometry.lean",
    "CollatzAnalytic/Section7WhiteContraction.lean",
    "CollatzAnalytic/SyracuseCharCore.lean",
    "CollatzAnalytic/SyracuseGeomExpectation.lean",
    "CollatzAnalytic/SyracuseValuationCylinders.lean",
    "CollatzAnalytic/TwistedProposition117.lean",
    "CollatzAnalytic/TwistedProposition71.lean",
    "CollatzSynthesis/CriticalL2SubpolyEndpoint.lean",
    "CollatzSynthesis/CriticalLpHelpers.lean",
    "CollatzSynthesis/DensityAndOrbitMin.lean",
    "CollatzSynthesis/DoubleExpStationaryLp.lean",
    "CollatzSynthesis/FirstPassageBadTrajBound.lean",
    "CollatzSynthesis/FirstPassageBijection.lean",
    "CollatzSynthesis/FirstPassageCoarseCoupling.lean",
    "CollatzSynthesis/FirstPassageCylinderChernoff.lean",
    "CollatzSynthesis/FirstPassageFineOscillation.lean",
    "CollatzSynthesis/FirstPassageFineOscillationTail.lean",
    "CollatzSynthesis/FirstPassageInteriorSteps.lean",
    "CollatzSynthesis/FirstPassageNoneTail.lean",
    "CollatzSynthesis/FirstPassageShellBadTail.lean",
    "CollatzSynthesis/FirstPassageStabParams.lean",
    "CollatzSynthesis/FirstPassageStabilizationMain.lean",
    "CollatzSynthesis/FirstPassageTrajGoodBackward.lean",
    "CollatzSynthesis/LogAveragingOddShells.lean",
    "CollatzSynthesis/LogAveragingPassOpt.lean",
    "CollatzSynthesis/ModularSliceEntropyCore.lean",
    "CollatzSynthesis/ModularSliceOrliczBound.lean",
    "CollatzSynthesis/NegBinGaussianWindow.lean",
    "CollatzSynthesis/OrliczTauberianBridge.lean",
    "CollatzSynthesis/PreExhaustionDriftWeight.lean",
    "CollatzSynthesis/PreExhaustionNegBinCore.lean",
    "CollatzSynthesis/PreExhaustionOrliczBridge.lean",
    "CollatzSynthesis/SharpCriticalLpTransfer.lean",
    "CollatzSynthesis/StationaryL2PolyBound.lean",
    "CollatzSynthesis/SuperOrliczStepDecay.lean",
    "CollatzSynthesis/TaoTheorem13Harmonic.lean",
    "CollatzSynthesis/TwistedDifferenceLpEnvelope.lean",
    "CollatzSynthesis/TwistedMultiscaleDFT.lean",
    "CollatzSynthesis/TwistedMultiscaleDiffL1.lean",
    "CollatzSynthesis/TwistedMultiscaleL1Core.lean",
    "CollatzSynthesis/TwistedSection6ParsevalCore.lean",
    "CollatzSynthesis/TwistedSection6StepDecay.lean",
    "CollatzSynthesis/TwistedZModFourierCore.lean",
    "CollatzSynthesis/TwistedZModKLCore.lean",
    "CollatzSynthesis/UnconditionalNaturalDensityOne.lean",
)


def check_ast_loop_free(path: Path) -> dict[str, Any]:
    """Verify strictly zero imperative loops or comprehensions in this script."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    banned_types = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    banned_count = sum(
        map(lambda node: int(isinstance(node, banned_types)), ast.walk(tree))
    )
    return {
        "ast_loop_free": banned_count == 0,
        "banned_nodes": banned_count,
    }


def is_prime_rec(n: int) -> bool:
    """Deterministic 64-bit Miller-Rabin primality check (loop-free)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    if n in small:
        return True
    if any(map(lambda p: n % p == 0, small)):
        return False

    def split_pow2(d: int, s: int) -> tuple[int, int]:
        return split_pow2(d >> 1, s + 1) if (d & 1) == 0 else (d, s)

    d, s = split_pow2(n - 1, 0)

    def check_base(a: int) -> bool:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            return True

        def sq_step(val: int, rem: int) -> bool:
            if rem <= 0:
                return False
            nxt = (val * val) % n
            if nxt == n - 1:
                return True
            return sq_step(nxt, rem - 1)

        return sq_step(x, s - 1)

    return all(map(check_base, small))


def run_experiment_a() -> dict[str, Any]:
    """Experiment A: OpenAI EffectiveABC composite radical surplus & composite skew-product contraction."""
    h_inf = 0.55905
    cases = (
        (11, 7, (139,)),
        (19, 12, (23, 311)),
        (27, 17, (5, 71, 14303)),
        (46, 29, (39409, 44110909)),
        (65, 41, (19, 29, 17021, 44835377399)),
        (84, 53, (11, 467, 11979433, 657030219467)),
    )

    def check_pair(item: tuple[int, int, tuple[int, ...]]) -> dict[str, Any]:
        p_exp, m_exp, primes = item
        diff = abs((1 << p_exp) - (3**m_exp))
        prod = functools.reduce(lambda a, b: a * b, primes, 1)
        assert prod == diff, f"Factor mismatch at ({p_exp}, {m_exp}): {prod} != {diff}"
        assert math.gcd(prod, 6) == 1
        assert len(set(primes)) == len(primes)
        assert all(map(is_prime_rec, primes))
        p_max = max(primes)
        rad = prod
        p_max_ratio = math.log2(p_max) / p_exp
        rad_ratio = math.log2(rad) / p_exp
        assert rad_ratio > h_inf, f"Radical failed h_inf at ({p_exp}, {m_exp})"
        return {
            "P": p_exp,
            "m": m_exp,
            "primes": list(primes),
            "log2_pmax_div_P": round(p_max_ratio, 5),
            "single_prime_beats_hinf": p_max_ratio > h_inf,
            "log2_rad_div_P": round(rad_ratio, 5),
            "effective_abc_composite_beats_hinf": rad_ratio > h_inf,
            "surplus_bits_per_P": round(rad_ratio - h_inf, 5),
        }

    pair_rows = list(map(check_pair, cases))

    def check_composite_skew(q_mod: int, W: int = 4, up: int = 1, dn: int = 1) -> dict[str, Any]:
        assert math.gcd(q_mod, 6) == 1
        inv3 = pow(3, -1, q_mod)
        rng = np.random.default_rng(seed=q_mod)
        raw = rng.normal(size=(W + 1, q_mod)) + 1j * rng.normal(size=(W + 1, q_mod))
        f = raw - raw.mean(axis=1, keepdims=True)
        r_idx = np.arange(q_mod, dtype=np.int64)
        idx_up = (inv3 * (2 * r_idx - 1)) % q_mod
        idx_dn = (2 * r_idx) % q_mod
        out = np.zeros_like(f)
        out[up:, :] = out[up:, :] + f[: W + 1 - up, :][:, idx_up]
        out[: W + 1 - dn, :] = out[: W + 1 - dn, :] + f[dn:, :][:, idx_dn]
        max_fiber_mean = float(np.max(np.abs(out.sum(axis=1))))
        assert max_fiber_mean < 1e-13

        def u_bound(u: int) -> float:
            q_eff = q_mod // math.gcd(u, q_mod)
            assert q_eff >= 5
            norm_val = abs(1.0 + cmath.exp(2.0j * math.pi * (u / q_mod)))
            bound = 2.0 * math.cos(math.pi / q_eff)
            assert norm_val <= bound + 1e-12
            return bound

        max_cos_bound = max(map(u_bound, range(1, q_mod)))
        assert max_cos_bound < 2.0
        return {
            "Q": q_mod,
            "max_fiber_sum_err": max_fiber_mean,
            "max_primitive_phase_bound": round(max_cos_bound, 6),
        }

    composite_checks = list(map(check_composite_skew, (35, 115)))
    return {
        "h_inf": h_inf,
        "all_composite_radicals_beat_hinf": all(
            map(lambda r: r["effective_abc_composite_beats_hinf"], pair_rows)
        ),
        "single_prime_failures_count": sum(
            map(lambda r: int(not r["single_prime_beats_hinf"]), pair_rows)
        ),
        "pair_rows": pair_rows,
        "composite_skew_checks": composite_checks,
    }


def run_experiment_b() -> dict[str, Any]:
    """Experiment B: Multi-block [x_min, 35 x_min] vectorised carry-map contraction & DE-0139 threshold."""
    b_vals = (8, 10, 12, 14, 16)

    def eval_shell(b: int) -> dict[str, Any]:
        x_min = 1 << b
        x_max = 35 * x_min
        raw = np.arange(x_min + 1, x_max + 1, 2, dtype=np.int64)
        seeds = raw[(raw % 3) != 0]
        n0 = int(seeds.size)
        halv0 = np.zeros(n0, dtype=np.int64)
        max_steps = 7 * b

        def track_seed_max_halv(
            state: tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray], _step: int
        ) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
            xs, hs, max_h, active_idx = state
            if active_idx.size == 0:
                return state
            vs = 3 * xs + 1
            lsb = vs & (-vs)
            _, exp_arr = np.frexp(lsb.astype(np.float64))
            tz = exp_arr.astype(np.int64) - 1
            nx = vs >> tz
            nh = hs + tz
            stay = (nx >= x_min) & (nx <= x_max)
            stay_idx = active_idx[stay]
            max_h[stay_idx] = nh[stay]
            need_more = stay & (nh < 7 * b)
            return (nx[need_more], nh[need_more], max_h, active_idx[need_more])

        init_max_h = np.zeros(n0, dtype=np.int64)
        init_idx = np.arange(n0, dtype=np.int64)
        _, _, final_max_h, _ = functools.reduce(
            track_seed_max_halv,
            range(max_steps),
            (seeds, halv0, init_max_h, init_idx),
        )
        blk_counts = list(
            map(lambda k: int(np.sum(final_max_h >= k * b)), range(1, 8))
        )
        ratios = list(
            map(
                lambda pair: round(pair[1] / pair[0], 4) if pair[0] > 0 else 0.0,
                zip(blk_counts, blk_counts[1:]),
            )
        )
        e1 = round(math.log2(max(blk_counts[0], 1)) / b, 4)
        e2 = round(math.log2(max(blk_counts[1], 1)) / b, 4)
        return {
            "b": b,
            "x_min": x_min,
            "n_odd_cop3": n0,
            "block_survivors_k1_to_k7": blk_counts,
            "step_ratios_k1_to_k7": ratios,
            "exp_blk1_over_b": e1,
            "exp_blk2_over_b": e2,
            "max_halvings_in_band": int(final_max_h.max()),
        }

    shells = list(map(eval_shell, b_vals))
    assert shells[-1]["block_survivors_k1_to_k7"][-1] == 0
    return {
        "shells": shells,
        "b16_k7_extinct": shells[-1]["block_survivors_k1_to_k7"][-1] == 0,
        "de0139_two_block_shave_required_vs_hcert": round(0.580806 - 0.5, 6),
        "de0139_two_block_shave_required_vs_hinf": round(0.559050 - 0.5, 6),
    }


def build_resolvent_tower(
    k_max: int = 12, max_terms: int = 120
) -> tuple[dict[int, np.ndarray], dict[int, np.ndarray]]:
    """Build v^{(k)} (k=1..k_max) and rhs_k (k=1..k_max-1) via closed-form doubling resolvent."""
    v1 = np.array([0.0, 7.0, 14.0], dtype=np.float64)

    def advance_level(
        state: tuple[dict[int, np.ndarray], dict[int, np.ndarray]], k: int
    ) -> tuple[dict[int, np.ndarray], dict[int, np.ndarray]]:
        v_map, rhs_map = state
        m_prev = 3**k
        m_next = 3 ** (k + 1)
        r = np.arange(m_next, dtype=np.int64)
        child_mod3 = ((2 * r - 1) // 3) % 3
        valid = (r % 3 == 2) & (child_mod3 != 0)
        rhs = np.where(valid, 1.5 * v_map[k][((2 * r - 1) // 3) % m_prev], 0.0)
        period = 2 * (3**k)
        n_terms = min(period, max_terms)
        pow2_seq = tuple(
            itertools.accumulate(
                range(n_terms - 1),
                lambda p, _: (p * 2) % m_next,
                initial=1 % m_next,
            )
        )
        v_next = functools.reduce(
            lambda acc, tp: acc + (0.5 ** tp[0]) * rhs[(r * tp[1]) % m_next],
            enumerate(pow2_seq),
            np.zeros(m_next, dtype=np.float64),
        )
        if period < max_terms:
            v_next = v_next * ((2.0**period) / ((2.0**period) - 1.0))
        return ({**v_map, k + 1: v_next}, {**rhs_map, k: rhs})

    return functools.reduce(advance_level, range(1, k_max), ({1: v1}, {}))


def run_experiment_c(v: dict[int, np.ndarray]) -> dict[str, Any]:
    """Experiment C: Unconditional backward-tree generation duality, +1-excess bound, & optional stopping."""
    seeds = (5, 7, 11, 25, 31)
    a_cutoff = 42

    def expand_layer(layer: tuple[tuple[int, float], ...], _d: int) -> tuple[tuple[int, float], ...]:
        def per_node(nw: tuple[int, float]) -> tuple[tuple[int, float], ...]:
            p, wt = nw
            if wt < 1e-13:
                return ()

            def child_for_a(a: int) -> tuple[int, float] | None:
                val = (1 << a) * p
                if val % 3 != 1:
                    return None
                c = (val - 1) // 3
                if c % 3 == 0:
                    return None
                return (c, wt * (3.0 / (1 << a)))

            return tuple(filter(lambda x: x is not None, map(child_for_a, range(1, a_cutoff))))

        return tuple(itertools.chain.from_iterable(map(per_node, layer)))

    def check_duality(w: int) -> dict[str, Any]:
        layers = list(itertools.accumulate(range(5), expand_layer, initial=((w, 1.0),)))[1:]

        def check_depth(d_layer: tuple[int, tuple[tuple[int, float], ...]]) -> dict[str, Any]:
            d, nodes = d_layer
            tree_mass = sum(map(lambda nw: nw[1] * float(v[1][nw[0] % 3]), nodes))
            lhs = float(v[d + 1][w % (3 ** (d + 1))])
            err = abs(lhs - tree_mass)
            assert err < 1e-9, f"Duality err w={w} d={d}: {err}"
            harm_d = sum(map(lambda nw: 1.0 / nw[0], nodes))
            excess_lb = lhs / (14.0 * w)
            assert excess_lb < harm_d
            return {
                "d": d,
                "lhs_v": round(lhs, 8),
                "duality_err": err,
                "lhs_div_14w": round(excess_lb, 8),
                "gen_harmonic_sum": round(harm_d, 8),
            }

        return {
            "w": w,
            "depths": list(map(check_depth, enumerate(layers, start=1))),
        }

    duality_rows = list(map(check_duality, seeds))

    def check_optional_stopping(w: int, horizon_mult: int = 64) -> dict[str, Any]:
        X = horizon_mult * w

        def eval_D(D: int) -> dict[str, Any]:
            def stop_step(
                state: tuple[tuple[tuple[int, float], ...], float], d: int
            ) -> tuple[tuple[tuple[int, float], ...], float]:
                cur_nodes, acc_exit = state
                k_rem = D + 1 - d
                m_rem = 3**k_rem

                def expand_bounded(nw: tuple[int, float]) -> tuple[tuple[tuple[int, float], ...], float]:
                    p, wt = nw

                    def child_a(a: int) -> tuple[int, float] | None:
                        val = (1 << a) * p
                        if val % 3 != 1:
                            return None
                        c = (val - 1) // 3
                        if c % 3 == 0:
                            return None
                        return (c, wt * (3.0 / (1 << a)))

                    children = tuple(filter(lambda x: x is not None, map(child_a, range(1, 55))))
                    in_kids = tuple(filter(lambda cw: cw[0] <= X, children))
                    ex_mass = sum(
                        map(lambda cw: cw[1] * float(v[k_rem][cw[0] % m_rem]), filter(lambda cw: cw[0] > X, children))
                    )
                    return (in_kids, ex_mass)

                res_list = list(map(expand_bounded, cur_nodes))
                next_cur = tuple(itertools.chain.from_iterable(map(lambda r: r[0], res_list)))
                next_exit = acc_exit + sum(map(lambda r: r[1], res_list))
                return (next_cur, next_exit)

            final_in, term2 = functools.reduce(stop_step, range(1, D + 1), (((w, 1.0),), 0.0))
            term1 = sum(map(lambda nw: nw[1] * float(v[1][nw[0] % 3]), final_in))
            lhs = float(v[D + 1][w % (3 ** (D + 1))])
            err = abs(lhs - (term1 + term2))
            assert err < 1e-11, f"Optional stopping fail w={w} D={D}: {err}"
            assert term1 > 0.0 and term2 >= 0.0
            return {
                "D": D,
                "v_D_plus_1": round(lhs, 8),
                "Term1_interior": round(term1, 8),
                "Term2_exit": round(term2, 8),
                "err": err,
                "n_depth_D_interior_paths": len(final_in),
            }

        return {"w": w, "X": X, "depths": list(map(eval_D, (2, 4, 6)))}

    stopping_rows = list(map(check_optional_stopping, seeds))
    return {
        "duality_rows": duality_rows,
        "optional_stopping_rows": stopping_rows,
    }


def odd_tree_nodes(w: int, X: int) -> tuple[int, ...]:
    """Return sorted odd coprime-to-3 backward-tree nodes in [1, X] via functional BFS."""
    def bfs(frontier: tuple[int, ...], vis: frozenset[int]) -> frozenset[int]:
        if not frontier:
            return vis

        def kids(u: int) -> tuple[int, ...]:
            cands: tuple[int, ...] = ()
            if 2 * u <= 2 * X and (2 * u) not in vis:
                cands = cands + (2 * u,)
            if u <= 2 * X and (u - 1) % 3 == 0:
                n = (u - 1) // 3
                if 1 <= n <= X and n % 2 == 1 and n % 3 != 0 and n not in vis:
                    cands = cands + (n,)
            return cands

        nxt = tuple(frozenset(itertools.chain.from_iterable(map(kids, frontier))))
        return bfs(nxt, vis.union(nxt))

    vis = bfs((w,), frozenset({w}))
    return tuple(sorted(filter(lambda u: u % 2 == 1 and u <= X, vis)))


def run_experiment_d(v: dict[int, np.ndarray]) -> dict[str, Any]:
    """Experiment D: v_min^{(k)} sub-harmonic scaling, ErdosReciprocal critical growth, & DE-0138."""
    def level_min(k: int) -> dict[str, Any]:
        m_k = 3**k
        cop = (np.arange(m_k, dtype=np.int64) % 3) != 0
        vc = v[k][cop]
        v_min = float(vc.min())
        v_max = float(vc.max())
        return {
            "k": k,
            "v_min": round(v_min, 8),
            "k_mul_v_min": round(k * v_min, 6),
            "v_max": round(v_max, 6),
        }

    k_rows = list(map(level_min, range(2, 13)))
    min_k_vmin = min(map(lambda r: r["k_mul_v_min"], k_rows))
    assert min_k_vmin > 3.45

    odds_299 = tuple(filter(lambda w: w % 3 != 0, range(5, 300, 2)))

    def eval_w_min(w: int) -> float:
        return min(map(lambda k: float(v[k][w % (3**k)]), range(2, 13)))

    min_over_small_ws = min(map(eval_w_min, odds_299))
    assert min_over_small_ws > 0.49

    X25 = 64 * 25
    t25_count = len(odd_tree_nodes(25, X25))
    v_max_d6 = float(v[6][(np.arange(3**6) % 3) != 0].max())
    naive_term2_ub = (2.0 * 25.0 / X25) * v_max_d6 * t25_count
    return {
        "k2_to_k12_min_stats": k_rows,
        "global_min_k_times_v_min": min_k_vmin,
        "min_v_k2_to_12_over_all_odd_cop3_w_lt_300": round(min_over_small_ws, 6),
        "de0138_w25_X1600_D6_tree_odd_count": t25_count,
        "de0138_v_max_k6": round(v_max_d6, 4),
        "de0138_naive_term2_ub_at_t25": round(naive_term2_ub, 4),
        "de0138_true_v7_w25": round(float(v[7][25 % (3**7)]), 6),
    }


def run_experiment_e(v: dict[int, np.ndarray], rhs_map: dict[int, np.ndarray]) -> dict[str, Any]:
    """Experiment E: Track 58D L^2 correlation identity, Doob maximal inequality, & top-shell folding."""
    def eval_var_step(k: int) -> dict[str, Any]:
        cop_k = (np.arange(3**k, dtype=np.int64) % 3) != 0
        cop_next = (np.arange(3 ** (k + 1), dtype=np.int64) % 3) != 0
        ev_k2 = float(np.mean(v[k][cop_k] ** 2))
        ev_next2 = float(np.mean(v[k + 1][cop_next] ** 2))
        erhs2 = float(np.mean(rhs_map[k][cop_next] ** 2))
        ecross = float(np.mean(v[k + 1][cop_next] * rhs_map[k][cop_next]))
        corr_t1 = ecross - erhs2
        rhs_err = abs(erhs2 - 0.75 * ev_k2)
        inc_true = ev_next2 - ev_k2
        inc_err = abs(inc_true - (8.0 / 3.0) * corr_t1)
        assert rhs_err < 1e-11, f"rhs L^2 fail k={k}: {rhs_err}"
        assert inc_err < 1e-10, f"variance inc correlation fail k={k}: {inc_err}"
        assert 33.8 < inc_true < 35.1, f"unexpected variance step k={k}: {inc_true}"
        return {
            "k": k,
            "ev_k_sq": round(ev_k2, 6),
            "ev_next_sq": round(ev_next2, 6),
            "var_inc": round(inc_true, 6),
            "corr_t_ge_1": round(corr_t1, 6),
            "inc_identity_err": inc_err,
        }

    var_rows = list(map(eval_var_step, range(1, 10)))

    def advance_env(env_map: dict[int, np.ndarray], k: int) -> dict[int, np.ndarray]:
        m_prev = 3**k
        r_next = np.arange(3 ** (k + 1), dtype=np.int64)
        return {**env_map, k + 1: np.maximum(env_map[k][r_next % m_prev], v[k + 1])}

    env_map = functools.reduce(advance_env, range(1, 10), {1: v[1].copy()})

    def eval_doob(K: int) -> dict[str, Any]:
        cop = (np.arange(3**K, dtype=np.int64) % 3) != 0
        ev2 = float(np.mean(v[K][cop] ** 2))
        emax2 = float(np.mean(env_map[K][cop] ** 2))
        ratio = emax2 / ev2
        assert ratio <= 4.0, f"Doob ratio > 4 at K={K}: {ratio}"
        return {
            "K": K,
            "E_vK_sq": round(ev2, 4),
            "E_Vstar_sq": round(emax2, 4),
            "doob_ratio": round(ratio, 4),
        }

    doob_rows = list(map(eval_doob, range(2, 11)))

    def min_exit_exp(p: int, X: int, a: int = 1) -> int:
        return a if (1 << a) * p > 3 * X + 1 else min_exit_exp(p, X, a + 1)

    pairs = tuple(itertools.product((5, 7, 11, 25, 31), (320, 1600)))

    def eval_fold_pair(wx: tuple[int, int]) -> dict[str, Any]:
        w, X = wx
        odds = odd_tree_nodes(w, X)
        q_list = list(map(lambda p: (1 << (min_exit_exp(p, X) - 1)) * p, odds))
        assert len(set(q_list)) == len(q_list), f"Top-shell injectivity fail for w={w}, X={X}"
        assert all(
            map(lambda q: ((3 * X + 1) // 2) < q <= 3 * X + 1 and min_exit_exp(q // (q & -q), X) >= 2, q_list)
        )

        def pair_k_err(p_k: tuple[int, int]) -> float:
            p, k = p_k
            a0 = min_exit_exp(p, X)
            qp = (1 << (a0 - 1)) * p

            def tail_term(a: int) -> float:
                val = (1 << a) * p
                if val % 3 != 1:
                    return 0.0
                c = (val - 1) // 3
                if c % 3 == 0:
                    return 0.0
                return (3.0 / (1 << a)) * float(v[k][c % (3**k)])

            lhs = sum(map(tail_term, range(a0, a0 + 62)))
            rhs = (1.0 / (1 << (a0 - 1))) * float(v[k + 1][qp % (3 ** (k + 1))])
            return abs(lhs - rhs)

        max_err = max(map(pair_k_err, itertools.product(odds, range(1, 6))))
        assert max_err < 1e-12, f"Top-shell folding error w={w} X={X}: {max_err}"
        return {
            "w": w,
            "X": X,
            "n_odd_parents": len(odds),
            "injective_q_ps": True,
            "max_fold_err": max_err,
        }

    fold_rows = list(map(eval_fold_pair, pairs))

    w_cmp, X_cmp, D_cmp = 25, 25600, 8
    assert 3 ** (D_cmp + 1) <= X_cmp
    odds_cmp = odd_tree_nodes(w_cmp, X_cmp)
    q_cmp = list(map(lambda p: (1 << (min_exit_exp(p, X_cmp) - 1)) * p, odds_cmp))
    e_vstar_d8_sq = doob_rows[D_cmp - 2]["E_Vstar_sq"]
    v_max_d8 = float(v[D_cmp][(np.arange(3**D_cmp) % 3) != 0].max())
    return {
        "var_step_rows": var_rows,
        "doob_maximal_rows": doob_rows,
        "top_shell_fold_rows": fold_rows,
        "w25_X25600_D8_comparison": {
            "w": w_cmp,
            "X": X_cmp,
            "D": D_cmp,
            "odd_tree_count": len(odds_cmp),
            "distinct_top_shell_targets": len(set(q_cmp)),
            "old_v_max_D8": round(v_max_d8, 4),
            "doob_rms_Vstar_D8": round(math.sqrt(e_vstar_d8_sq), 4),
            "suppression_factor_v_max_over_doob_rms": round(v_max_d8 / math.sqrt(e_vstar_d8_sq), 3),
        },
    }


def run_experiment_f() -> dict[str, Any]:
    """Experiment F: Verify integrated 74-module Tao (2019 / 2022) Remark 1.16 closure inside lean4/."""
    sb_root = Path(__file__).resolve().parent.parent / "lean4"
    tc = (sb_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.36.0"

    tao_paths = tuple(map(lambda rel: sb_root / rel, TAO_MODULES))
    missing = tuple(filter(lambda rel: not (sb_root / rel).exists(), TAO_MODULES))
    assert not missing, f"Missing integrated Tao modules: {missing}"
    assert len(tao_paths) == 74

    line_counts = tuple(map(lambda p: len(p.read_text(encoding="utf-8").splitlines()), tao_paths))
    max_lines = max(line_counts)
    total_lines = sum(line_counts)
    assert max_lines < 800, f"Found Tao file >= 800 lines: {max_lines}"

    def mod_closure(start_mod: str) -> int:
        def dfs(stack: tuple[str, ...], vis: frozenset[str]) -> frozenset[str]:
            if not stack:
                return vis
            head, tail = stack[0], stack[1:]
            if head in vis:
                return dfs(tail, vis)
            p = sb_root / (head.replace(".", "/") + ".lean")
            if not p.exists():
                return dfs(tail, vis)
            imps = tuple(
                filter(
                    lambda imp: imp.startswith(("CollatzLean", "CollatzAnalytic", "CollatzSynthesis")),
                    re.findall(r"^import\s+([A-Za-z0-9_.]+)", p.read_text(encoding="utf-8"), re.M),
                )
            )
            return dfs(imps + tail, vis | frozenset({head}))

        return len(dfs((start_mod,), frozenset()))

    tao19_closure = mod_closure("CollatzSynthesis.TaoTheorem13Harmonic")
    rem116_closure = mod_closure("CollatzSynthesis.UnconditionalNaturalDensityOne")
    assert tao19_closure == 50 and rem116_closure == 65

    sorry_cnt = sum(map(lambda p: int("sorry" in p.read_text(encoding="utf-8")), tao_paths))
    native_cnt = sum(map(lambda p: int("native_decide" in p.read_text(encoding="utf-8")), tao_paths))
    hb_cnt = sum(map(lambda p: int("maxHeartbeats" in p.read_text(encoding="utf-8")), tao_paths))
    apaf_cnt = sum(map(lambda p: int("APAF Bioinformatics" in p.read_text(encoding="utf-8")), tao_paths))
    em_cnt = sum(map(lambda p: p.read_text(encoding="utf-8").count("\u2014"), tao_paths))
    assert sorry_cnt == 0 and native_cnt == 0 and hb_cnt == 0 and apaf_cnt == 74 and em_cnt == 0

    def unshortcut_min(n: int, steps: int = 300) -> int:
        def step(st: tuple[int, int], _i: int) -> tuple[int, int]:
            cur, best = st
            nxt = cur // 2 if cur % 2 == 0 else 3 * cur + 1
            return (nxt, min(best, nxt))

        return functools.reduce(step, range(steps), (n, n))[1]

    def shortcut_min(n: int, steps: int = 300) -> int:
        def step(st: tuple[int, int], _i: int) -> tuple[int, int]:
            cur, best = st
            nxt = cur // 2 if cur % 2 == 0 else (3 * cur + 1) // 2
            return (nxt, min(best, nxt))

        return functools.reduce(step, range(steps), (n, n))[1]

    min_mismatches = sum(
        map(lambda n: int(unshortcut_min(n) != shortcut_min(n)), range(1, 401))
    )
    assert min_mismatches == 0

    def check_harm_X(X: int) -> tuple[float, float]:
        odds = filter(lambda n: n % 2 == 1, range(1, X + 1))
        lhs = sum(map(lambda n: 1.0 / n, odds))
        rhs = float(sum(map(lambda n: Fraction(1, n), filter(lambda n: n % 2 == 1, range(1, X + 1))), Fraction(0, 1)))
        harm_x = sum(map(lambda n: 1.0 / n, range(1, X + 1)))
        two_ln = 2.0 * math.log(X)
        assert harm_x <= two_ln
        return (abs(lhs - rhs), two_ln - harm_x)

    harm_checks = list(map(check_harm_X, range(3, 201)))
    max_harm_diff = max(map(lambda r: r[0], harm_checks))
    min_two_ln_slack = min(map(lambda r: r[1], harm_checks))
    assert max_harm_diff < 1e-14

    return {
        "lean_toolchain": tc,
        "tao_library_files": len(tao_paths),
        "tao_total_lines": total_lines,
        "tao_max_file_lines": max_lines,
        "tao2019_theorem13_closure_files": tao19_closure,
        "tao2022_remark116_closure_files": rem116_closure,
        "sorry_files": sorry_cnt,
        "native_decide_files": native_cnt,
        "maxHeartbeats_files": hb_cnt,
        "apaf_watermarked_files": apaf_cnt,
        "em_dash_count": em_cnt,
        "collatz_vs_shortcut_min_mismatches_n1_to_400": min_mismatches,
        "max_logHarmonicSum_vs_logWeight_err": max_harm_diff,
        "min_2lnX_minus_harmonicX_X3_to_200": round(min_two_ln_slack, 6),
    }


def main() -> None:
    t0 = time.perf_counter()
    ast_check = check_ast_loop_free(Path(__file__))
    assert ast_check["ast_loop_free"] and ast_check["banned_nodes"] == 0, ast_check

    exp_a = run_experiment_a()
    exp_b = run_experiment_b()
    v_tower, rhs_map = build_resolvent_tower(k_max=12, max_terms=120)
    exp_c = run_experiment_c(v_tower)
    exp_d = run_experiment_d(v_tower)
    exp_e = run_experiment_e(v_tower, rhs_map)
    exp_f = run_experiment_f()
    elapsed = round(time.perf_counter() - t0, 4)

    summary = {
        "status": "PASS",
        "elapsed_sec": elapsed,
        "ast_audit": ast_check,
        "experiment_a_composite_abc_and_skew": exp_a,
        "experiment_b_multiblock_carry_and_de0139": exp_b,
        "experiment_c_tree_martingale_duality_and_stopping": exp_c,
        "experiment_d_subharmonic_alpha1_and_de0138": exp_d,
        "experiment_e_doob_maximal_and_top_shell_folding": exp_e,
        "experiment_f_tao2019_and_remark116_discharge_audit": exp_f,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
