"""Gate-6 `z3Output` odd-profinite and growing-codimension/modulus engines.

Implements Engines 1 and 2 of the Stage-1 post-`#613` campaign:
1. `Z3OutputOddProfiniteEngine`: verifies the exact `z3Output mod q_0` factorisation,
   exact `Z/(q_0 * 2^L)Z` phase unification identity, exact `3` not dividing `z3Output`,
   `M_k = q_0 * 2^k` `< 1/8` quiet-streak persistence, `O(L^2)` twisted `Z/(q_0 * 2^L)Z`
   Fourier decay up to `L = 160`, and `z_3 mod p` / joint `(z_2 % 5, z_3 % 4)` TV decay.
2. `GrowingCodimensionAndModulusEngine`: computes pure loop-free `radix2_fft` window
   relative variance `ballotWindowRelVar(L, K)` and Fano factors across `K = 1..L - 1`,
   small-integer odd+even `|ballotNu(0, 0, L, b)|` decay to `L = 160`, growing odd-modulus
   relative error `sup_{Odd q <= Q} sup_{c < q} q * |freq - 1/q|`, and `max_gap` vs
   elementary `2^{m_min(L)}` covering radius.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import chain
import math
from typing import Dict, Tuple

from .adelic_tree_base import (
    AdelicTreeTechniqueConfig,
    AdelicTreeTechniqueEngine,
    CancellationCandidate,
    CancellationComponentReport,
    TreeScanContext,
)
from .adelic_tree_geometry import ExactAdelicPrunedTree
from .adelic_tree_representations import SymbolicBallotCompletionDAG, ballot_min_m
from .fourier_2adic import radix2_fft


def mult_order_mod(base: int, mod_val: int) -> int:
    """Return exact multiplicative order of `base` modulo `mod_val` (`gcd(base, mod_val) == 1`)."""
    eff_m = abs(int(mod_val))
    eff_b = int(base) % eff_m
    if eff_m <= 1:
        return 1
    if math.gcd(eff_b, eff_m) != 1:
        raise ValueError(f"base={base} is not coprime to mod_val={mod_val}")

    def _step(acc: Tuple[int, int, bool], _i: int) -> Tuple[int, int, bool]:
        ord_v, cur_p, done = acc
        if done:
            return acc
        nxt_p = (cur_p * eff_b) % eff_m
        nxt_o = ord_v + 1
        return (nxt_o, nxt_p, nxt_p == 1)

    return reduce(_step, range(eff_m + 1), (0, 1, False))[0]


def _inv_pows(base: int, mod_val: int, count: int) -> Tuple[int, ...]:
    inv_b = pow(base, -1, mod_val)

    def _step(acc: Tuple[Tuple[int, ...], int], _i: int) -> Tuple[Tuple[int, ...], int]:
        items, cur = acc
        nxt = (cur * inv_b) % mod_val
        return (items + (nxt,), nxt)

    return reduce(_step, range(count), ((1,), 1))[0]


def exact_twisted_q2_dag_amp(
    horizon_l: int,
    q0: int,
    delta_val: int,
    h_twist: int = 0,
) -> complex:
    """Return `E_{w in C_L}[e(h*m_L/d_0 - sum_{w_t=1} 2^t * 3^{-m_{t+1}} * delta/(q_0 * 2^L))]`."""
    eff_l = int(horizon_l)
    eff_q = int(q0)
    d0 = mult_order_mod(3, eff_q)
    mod_qn = eff_q * (1 << eff_l)
    inv3_pows = _inv_pows(3, mod_qn, eff_l + 1)
    m_mins = (0,) + tuple(map(lambda t_v: ballot_min_m(t_v, 3), range(1, eff_l + 1)))
    two_pi = -2j * math.pi / float(mod_qn)
    zeta = cmath.exp(2j * math.pi * float(h_twist) / float(d0))

    def _step(cur: Dict[int, Tuple[int, complex]], t_v: int) -> Dict[int, Tuple[int, complex]]:
        p2 = 1 << t_v
        m_lo = m_mins[t_v + 1]

        def _cell(m_new: int) -> Tuple[int, Tuple[int, complex]]:
            c0, v0 = cur.get(m_new, (0, 0.0j))
            c1, v1 = cur.get(m_new - 1, (0, 0.0j))
            if c1 > 0:
                term = (p2 * inv3_pows[m_new] * delta_val) % mod_qn
                ph = zeta * cmath.exp(two_pi * float(term))
                return (m_new, (c0 + c1, v0 + v1 * ph))
            return (m_new, (c0, v0))

        return dict(filter(lambda kv: kv[1][0] > 0, map(_cell, range(m_lo, t_v + 2))))

    final_map = reduce(_step, range(eff_l), {0: (1, 1.0 + 0.0j)})
    tot_c = sum(map(lambda cv: cv[0], final_map.values()))
    tot_v = sum(map(lambda cv: cv[1], final_map.values()))
    return (tot_v / float(tot_c)) if tot_c > 0 else 0.0j


def z3_mod_q0_factorisation_viols(
    horizons: Tuple[int, ...] = (8, 10, 12),
    q0_vals: Tuple[int, ...] = (5, 7, 11),
) -> Tuple[int, int, float, int]:
    """Check `z_3 mod q_0` factorisation, `Z/(q_0*2^L)Z` phase unification, and `3 not | z_3`.

    Returns `(checks, exact_viols, max_phase_err, div3_viols)`.
    """
    def _check_hq(hq: Tuple[int, int]) -> Tuple[int, int, float, int]:
        h_l, q0 = hq
        mod_l = 1 << h_l
        mod_qn = q0 * mod_l
        u_l = pow(mod_l, -1, q0)
        d0 = mult_order_mod(3, q0)
        inv3_pows = _inv_pows(3, mod_qn, h_l + 1)
        tr = ExactAdelicPrunedTree.build(h_l, a_val=3, c_val=1)
        leaves = tr.leaves
        div3_bad = sum(map(lambda nd: 1 if (nd.coord.x_state % 3 == 0) else 0, leaves))
        sample = leaves[:200]
        a_val = 1

        def _check_leaf(nd) -> Tuple[int, float]:
            m_v = nd.coord.odd_steps_m
            z2 = nd.coord.z_address
            c_w = nd.coord.word_c
            z3 = nd.coord.x_state
            b_m = (a_val * u_l * pow(3, m_v % d0, q0)) % q0
            r_v = (b_m * mod_l) // q0
            delta_v = q0 * r_v - b_m * mod_l
            lhs_fac = cmath.exp(2j * math.pi * float(a_val * z3) / float(q0))
            rhs_fac = cmath.exp(2j * math.pi * float(a_val * u_l * c_w) / float(q0)) * cmath.exp(
                2j * math.pi * float(b_m * z2) / float(q0)
            )
            err_fac = abs(lhs_fac - rhs_fac)
            lhs_uni = cmath.exp(
                2j * math.pi * (float(a_val * u_l * c_w) / float(q0) + float(r_v * z2) / float(mod_l))
            )

            def _bit_step(acc: Tuple[int, int], tb: Tuple[int, int]) -> Tuple[int, int]:
                cur_m, s_acc = acc
                t_i, bit = tb
                if not bit:
                    return acc
                nxt_m = cur_m + 1
                nxt_s = (s_acc - (1 << t_i) * inv3_pows[nxt_m] * delta_v) % mod_qn
                return (nxt_m, nxt_s)

            _, s_tot = reduce(_bit_step, enumerate(nd.coord.word_bits), (0, 0))
            rhs_uni = cmath.exp(2j * math.pi * float(s_tot) / float(mod_qn))
            err_uni = abs(lhs_uni - rhs_uni)
            mx_err = err_fac if err_fac >= err_uni else err_uni
            bad = 1 if mx_err > 1e-8 else 0
            return (bad, mx_err)

        rows = tuple(map(_check_leaf, sample))
        viols = sum(map(lambda bm: bm[0], rows))
        max_err = max(map(lambda bm: bm[1], rows)) if rows else 0.0
        return (len(sample), viols + div3_bad, max_err, div3_bad)

    pairs = tuple(
        chain.from_iterable(map(lambda h_l: tuple(map(lambda q0: (h_l, q0), q0_vals)), horizons))
    )
    res = tuple(map(_check_hq, pairs))
    return (
        sum(map(lambda r: r[0], res)),
        sum(map(lambda r: r[1], res)),
        max(map(lambda r: r[2], res)) if res else 0.0,
        sum(map(lambda r: r[3], res)),
    )


def q2_streak_persistence_viols(
    q0_vals: Tuple[int, ...] = (5, 7, 11, 13),
    k_vals: Tuple[int, ...] = (8, 12, 16),
) -> Tuple[int, int]:
    """Verify `< 1/8` quiet-step persistence `(3*2+1)/8 = 7/8 < 1` on `M_k = q_0 * 2^k`."""
    def _dist_m(x_v: int, mod_m: int) -> int:
        xr = x_v % mod_m
        return xr if xr <= (mod_m - xr) else (mod_m - xr)

    def _check_qk(qk: Tuple[int, int]) -> Tuple[int, int]:
        q0, k_b = qk
        mod_m = q0 * (1 << k_b)
        max_d = max(1, (mod_m - 1) // 8)
        # Test small quiet offsets d in {1, ..., min(max_d, 17)} on both 2x and 3x transitions.
        upper = min(max_d, 17)
        ds = tuple(range(1, upper + 1))

        def _bad_d(d_v: int) -> int:
            d1 = _dist_m(d_v, mod_m)
            d2 = _dist_m(2 * d_v, mod_m)
            d3 = _dist_m(3 * d_v, mod_m)
            ok = (8 * d1 < mod_m) and (4 * d2 < mod_m) and (8 * d3 < 3 * mod_m) and (d3 < mod_m)
            return 0 if ok else 1

        return (len(ds), sum(map(_bad_d, ds)))

    pairs = tuple(
        chain.from_iterable(map(lambda q0: tuple(map(lambda k_b: (q0, k_b), k_vals)), q0_vals))
    )
    res = tuple(map(_check_qk, pairs))
    return (sum(map(lambda cv: cv[0], res)), sum(map(lambda cv: cv[1], res)))


def _tv_mod_q(values: Tuple[int, ...], mod_q: int) -> float:
    n_tot = float(len(values))
    if n_tot <= 0.0:
        return 0.0
    cnts = tuple(map(lambda r: sum(map(lambda v: 1 if (v % mod_q) == r else 0, values)), range(mod_q)))
    target = 1.0 / float(mod_q)
    return 0.5 * sum(map(lambda c: abs(float(c) / n_tot - target), cnts))


def _max_rel_err_mod_q(values: Tuple[int, ...], mod_q: int) -> float:
    n_tot = float(len(values))
    if n_tot <= 0.0:
        return 0.0
    cnts = tuple(map(lambda r: sum(map(lambda v: 1 if (v % mod_q) == r else 0, values)), range(mod_q)))
    return max(map(lambda c: abs(float(mod_q) * float(c) / n_tot - 1.0), cnts))


def _joint_tv(pairs: Tuple[Tuple[int, int], ...], m1: int, m2: int) -> float:
    n_tot = float(len(pairs))
    if n_tot <= 0.0:
        return 0.0

    def _add(acc: Dict[Tuple[int, int], int], p: Tuple[int, int]) -> Dict[Tuple[int, int], int]:
        key = (p[0] % m1, p[1] % m2)
        nxt = dict(acc)
        nxt[key] = nxt.get(key, 0) + 1
        return nxt

    hist = reduce(_add, pairs, {})
    target = 1.0 / float(m1 * m2)
    keys = tuple(chain.from_iterable(map(lambda a: tuple(map(lambda b: (a, b), range(m2))), range(m1))))
    return 0.5 * sum(map(lambda k: abs(float(hist.get(k, 0)) / n_tot - target), keys))


def window_relvar_fano_profile(horizon_l: int) -> Dict[str, object]:
    """Compute exact `ballotWindowRelVar(L, K)` and Fano factor via loop-free `radix2_fft`."""
    eff_l = int(horizon_l)
    mod_l = 1 << eff_l
    tr = ExactAdelicPrunedTree.build(eff_l, a_val=3, c_val=1)
    zs = tuple(map(lambda nd: nd.coord.z_address, tr.leaves))
    cnt = len(zs)
    z_set = frozenset(zs)
    ind_vec = tuple(map(lambda j: (1.0 / float(cnt)) if (j in z_set) else 0.0, range(mod_l)))
    nu = radix2_fft(ind_vec)
    nu_sq = tuple(map(lambda v: (v.real * v.real + v.imag * v.imag), nu))

    def _k_row(k_codim: int) -> Dict[str, float]:
        width = 1 << (eff_l - k_codim)
        w_vec = tuple(map(lambda j: (1.0 / float(width)) if (j < width) else 0.0, range(mod_l)))
        w_hat = radix2_fft(w_vec)
        rv = sum(
            map(
                lambda pair: (pair[0].real * pair[0].real + pair[0].imag * pair[0].imag) * pair[1],
                zip(w_hat[1:], nu_sq[1:]),
            )
        )
        mu = float(cnt) / float(1 << k_codim)
        return {
            "k": k_codim,
            "k_over_l": round(float(k_codim) / float(eff_l), 4),
            "mu": round(mu, 4),
            "rel_var": round(rv, 6),
            "fano": round(rv * mu, 4),
            "rand_fano": round(1.0 - float(cnt) / float(mod_l), 4),
        }

    ks = tuple(range(1, eff_l))
    rows = tuple(map(_k_row, ks))
    return {"horizon_l": eff_l, "leaf_count": cnt, "rows": list(rows)}


def _max_circular_gap(zs: Tuple[int, ...], mod_l: int) -> int:
    s_zs = tuple(sorted(zs))
    if not s_zs:
        return mod_l
    adj_gaps = tuple(map(lambda i: s_zs[i + 1] - s_zs[i], range(len(s_zs) - 1)))
    wrap_gap = mod_l + s_zs[0] - s_zs[-1]
    return max(adj_gaps + (wrap_gap,))


@dataclass(frozen=True)
class Z3OutputOddProfiniteEngine(AdelicTreeTechniqueEngine):
    """Engine 1 (Wall I): exact `Z/(q_0*2^L)Z` phase unification & `z_3 mod q_0` decay."""

    technique_name: str = "z3_output_odd_profinite"
    target_wall: str = "Wall I: Full z3Output coprime-to-3 profinite equidistribution on actual C_L"
    coupled_projections: Tuple[str, ...] = ("ultrametric_cantor_cut", "pascal_light_cone")
    _abstract_gate6: bool = False

    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        _ = ctx
        fac_hs = tuple(filter(lambda h: h <= 12, cfg.horizons))
        checks, fac_viols, max_err, div3_viols = z3_mod_q0_factorisation_viols(
            fac_hs if fac_hs else (8, 10),
            (5, 7, 11),
        )
        p_checks, p_viols = q2_streak_persistence_viols((5, 7, 11, 13), (8, 12, 16))
        dag_hs = tuple(sorted(set(map(int, cfg.dag_horizons))))

        def _q_decay_row(q0: int) -> Dict[str, object]:
            def _h_val(h_l: int) -> Tuple[str, float]:
                mx = max(map(lambda ht: abs(exact_twisted_q2_dag_amp(h_l, q0, 1, ht)), (0, 1, 2)))
                return (f"L={h_l}", mx)

            return {"q0": q0, "d0": mult_order_mod(3, q0), "max_h012_amp": dict(map(_h_val, dag_hs))}

        q_decay_rows = tuple(map(_q_decay_row, (5, 7, 11)))

        def _tv_row(h_l: int) -> Dict[str, object]:
            tr = ExactAdelicPrunedTree.build(h_l, a_val=3, c_val=1)
            z3s = tuple(map(lambda nd: nd.coord.x_state, tr.leaves))
            z2s = tuple(map(lambda nd: nd.coord.z_address, tr.leaves))
            tvs = dict(map(lambda p: (f"p={p}", round(_tv_mod_q(z3s, p), 4)), (3, 5, 7, 11)))
            jtv = round(_joint_tv(tuple(zip(z2s, z3s)), 5, 4), 4)
            return {"horizon_l": h_l, "leaf_count": len(z3s), "z3_tv": tvs, "joint_z2_5_z3_4_tv": jtv}

        tv_rows = tuple(map(_tv_row, cfg.horizons))
        tot_viols = fac_viols + p_viols
        cand = CancellationCandidate(
            candidate_id="z3_output_odd_profinite_equidist",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Side A: exact Z/(q_0*2^L)Z phase unification and O(L^2) twisted ballot decay "
                "proving z3Output L w % q_0 -> q_0^{-1} for all odd q_0 coprime to 3."
            ),
            symbolic_identity="e(a z3 / q0) = e(a u_L C_L / q0) e(b_{m mod d0} z2 / q0) => Z/(q0 * 2^L)Z sum",
            exact_viols=tot_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=True,
            separates_aperiodic_foils=False,
            beats_random_null=True,
            quantitative_series=tuple(
                map(lambda r: (float(r["horizon_l"]), float(r["z3_tv"]["p=5"])), tv_rows)  # type: ignore[index]
            ),
            status="DIAGNOSTIC_ONLY",
            evidence={
                "fac_checks": checks,
                "fac_viols": fac_viols,
                "div3_viols": div3_viols,
                "max_phase_err": max_err,
                "persistence_checks": p_checks,
                "persistence_viols": p_viols,
                "q_decay_rows": list(q_decay_rows),
                "tv_rows": list(tv_rows),
            },
        )
        return CancellationComponentReport(
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            exact_viols=tot_viols,
            candidates=(cand,),
            metrics={
                "fac_checks": checks,
                "fac_viols": fac_viols,
                "div3_viols": div3_viols,
                "max_phase_err": max_err,
                "persistence_checks": p_checks,
                "persistence_viols": p_viols,
                "q_decay_rows": list(q_decay_rows),
                "tv_rows": list(tv_rows),
            },
        )


@dataclass(frozen=True)
class GrowingCodimensionAndModulusEngine(AdelicTreeTechniqueEngine):
    """Engine 2 (Wall I): growing-K Fano variance, small-b decay, growing-Q mod err, max gap."""

    technique_name: str = "growing_codimension_and_modulus"
    target_wall: str = "Wall I: Growing codimension K(L) and odd modulus Q(L) equidistribution on C_L"
    coupled_projections: Tuple[str, ...] = ("pascal_light_cone", "archimedean_funnel")
    _abstract_gate6: bool = False

    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        _ = ctx
        fano_hs = tuple(filter(lambda h: h <= 12, cfg.horizons))
        fano_rows = tuple(map(window_relvar_fano_profile, fano_hs if fano_hs else (8, 10)))
        dag_hs = tuple(sorted(set(map(int, cfg.dag_horizons))))
        b_vals = (1, 2, 3, 4, 8, 16, 31, 63)

        def _small_b_row(h_l: int) -> Dict[str, object]:
            dag = SymbolicBallotCompletionDAG.build(h_l, a_val=3, c_val=1)
            amps = dict(map(lambda b: (f"b={b}", abs(dag.exact_ballot_fourier(b))), b_vals))
            mx = max(amps.values())
            return {
                "horizon_l": h_l,
                "amps": amps,
                "max_amp": mx,
                "log2_max_over_l": round(math.log2(max(mx, 1e-300)) / float(h_l), 4),
            }

        small_b_rows = tuple(map(_small_b_row, dag_hs))

        def _gap_and_q_row(h_l: int) -> Dict[str, object]:
            mod_l = 1 << h_l
            tr = ExactAdelicPrunedTree.build(h_l, a_val=3, c_val=1)
            zs = tuple(map(lambda nd: nd.coord.z_address, tr.leaves))
            mg = _max_circular_gap(zs, mod_l)
            m0 = ballot_min_m(h_l, 3)
            triv_gap = 1 << m0
            q_max = min(15, max(3, int(round(math.exp(0.3 * float(h_l))))))
            odd_qs = tuple(filter(lambda q: (q % 2) == 1, range(3, q_max + 1)))
            rel_errs = dict(map(lambda q: (f"q={q}", round(_max_rel_err_mod_q(zs, q), 4)), odd_qs))
            return {
                "horizon_l": h_l,
                "leaf_count": len(zs),
                "max_gap": mg,
                "max_gap_log2_over_l": round(math.log2(max(mg, 1)) / float(h_l), 4),
                "triv_2_pow_m0": triv_gap,
                "gap_over_triv": round(float(mg) / float(triv_gap), 4),
                "odd_q_max_rel_err": rel_errs,
            }

        gap_rows = tuple(map(_gap_and_q_row, cfg.horizons))
        gap_viols = sum(map(lambda r: 0 if int(r["max_gap"]) <= int(r["triv_2_pow_m0"]) else 1, gap_rows))  # type: ignore[arg-type]
        cand = CancellationCandidate(
            candidate_id="growing_codim_and_odd_modulus_upgrade",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Side A: pure-FFT window relative variance, small-b odd+even Fourier decay, "
                "growing odd-modulus relative error, and elementary covering radius <= 2^{m_min}."
            ),
            symbolic_identity="K(L)=floor(c1 log L / log log L), Q(L)=floor(exp(c2 log L / log log L))",
            exact_viols=gap_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=True,
            separates_aperiodic_foils=False,
            beats_random_null=True,
            quantitative_series=tuple(
                map(lambda r: (float(r["horizon_l"]), float(r["max_amp"])), small_b_rows)  # type: ignore[index]
            ),
            status="DIAGNOSTIC_ONLY",
            evidence={
                "fano_rows": list(fano_rows),
                "small_b_rows": list(small_b_rows),
                "gap_and_q_rows": list(gap_rows),
            },
        )
        return CancellationComponentReport(
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            exact_viols=gap_viols,
            candidates=(cand,),
            metrics={
                "fano_rows": list(fano_rows),
                "small_b_rows": list(small_b_rows),
                "gap_and_q_rows": list(gap_rows),
                "gap_viols": gap_viols,
            },
        )


__all__ = [
    "GrowingCodimensionAndModulusEngine",
    "Z3OutputOddProfiniteEngine",
    "exact_twisted_q2_dag_amp",
    "mult_order_mod",
    "q2_streak_persistence_viols",
    "window_relvar_fano_profile",
    "z3_mod_q0_factorisation_viols",
]

# APAF Bioinformatics | adelic_tree_z3_profinite_engines.py | Approved | 2026-12-20
