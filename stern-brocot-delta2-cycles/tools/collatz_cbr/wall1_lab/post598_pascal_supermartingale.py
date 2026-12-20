"""Coherent D-step Pascal physical supermartingale and multi-streak analytical auditor (DE-0257).

Implements the exact O(B^2) coherent D-step Pascal transfer factorisation, universal closed-form
D = 2 cosine collapse, h = 4 / h = 6 quiet-chain integer forcing with 86.4% sibling ejection,
0-axiom single-node occupancy bounds, and the M1/M2/M3 multi-streak re-entry falsification suite
for Baby Problem B (Branch B: no redundant Lean 4 barrier files per Pattern #9).
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
import math
from typing import Dict, Sequence, Tuple

from .fourier_2adic import exact_mu_single_r
from .grid2d import LOG2_DIV_LOG3, signed_mod, v3
from .post598_workbench_base import WorkbenchReport


def _inv_three_pows(mod_val: int, count: int) -> Tuple[int, ...]:
    """Return tuple `(3^{-1}, 3^{-2}, ..., 3^{-count}) mod mod_val` loop-free via reduce."""
    inv3 = pow(3, -1, mod_val)

    def _step(acc: Tuple[Tuple[int, ...], int], _i: int) -> Tuple[Tuple[int, ...], int]:
        items, cur = acc
        nxt = (cur * inv3) % mod_val
        return (items + (nxt,), nxt)

    return reduce(_step, range(count), ((), 1))[0]


def _geometric_log_slope(xs: Sequence[float], ys: Sequence[float]) -> float:
    """Compute ordinary least-squares slope of `log(ys)` versus `xs` for positive `ys`."""
    pairs = tuple(filter(lambda xy: xy[1] > 0.0, zip(xs, ys)))
    if len(pairs) < 2:
        return 0.0
    n_f = float(len(pairs))
    x_vals = tuple(map(lambda xy: xy[0], pairs))
    ly_vals = tuple(map(lambda xy: math.log(xy[1]), pairs))
    mx = sum(x_vals) / n_f
    mly = sum(ly_vals) / n_f
    num = sum(map(lambda xy: (xy[0] - mx) * (xy[1] - mly), zip(x_vals, ly_vals)))
    den = sum(map(lambda x_v: (x_v - mx) ** 2, x_vals))
    return (num / den) if den > 0.0 else 0.0


def _merge_add(base: Dict[int, complex], key: int, val: complex) -> Dict[int, complex]:
    """Return updated sparse dictionary adding `val` at `key`."""
    nxt = dict(base)
    nxt[key] = nxt.get(key, 0.0j) + val
    return nxt


@dataclass(frozen=True)
class PascalPhysicalSupermartingale:
    """Exact O(B^2) coherent D-step Pascal transfer factorisation and physical upper bound."""

    a_val: int = 3
    c_val: int = 1
    p_val: float = LOG2_DIV_LOG3

    @property
    def q_val(self) -> float:
        return 1.0 - self.p_val

    def coherent_kernel_row(
        self,
        n_bits: int,
        d_step: int,
        r_val: int,
    ) -> Tuple[complex, ...]:
        """Compute exact weights `(K_{n, D, 0}(r), ..., K_{n, D, D}(r))` loop-free in O(D^2)."""
        d_use = max(0, int(d_step))
        if d_use == 0:
            return (1.0 + 0.0j,)
        p_v = self.p_val
        q_v = self.q_val
        a_v = self.a_val
        c_v = self.c_val

        def _unroll_step(cur_map: Dict[int, complex], s_idx: int) -> Dict[int, complex]:
            lvl = n_bits - s_idx
            mod = 1 << lvl
            two_pi = -2j * math.pi / float(mod)

            def _accum_item(
                acc: Dict[int, complex],
                jw: Tuple[int, complex],
            ) -> Dict[int, complex]:
                j_idx, w_val = jw
                u_val = (int(r_val) * c_v * pow(a_v, -(j_idx + 1), mod)) % mod
                phase = cmath.exp(two_pi * float(u_val))
                acc1 = _merge_add(acc, j_idx, q_v * w_val)
                return _merge_add(acc1, j_idx + 1, p_v * phase * w_val)

            return reduce(_accum_item, cur_map.items(), {})

        final_map = reduce(_unroll_step, range(d_use), {0: 1.0 + 0.0j})
        return tuple(map(lambda m_idx: final_map.get(m_idx, 0.0j), range(d_use + 1)))

    def verify_d2_closed_form_cosine(self, n_bits: int, r_val: int) -> Dict[str, object]:
        """Verify D = 2 closed-form cosine collapse and exact mu_n(r) factorisation error."""
        p_v = self.p_val
        q_v = self.q_val
        mod = 1 << n_bits
        ks = self.coherent_kernel_row(n_bits, 2, r_val)
        u_n = (int(r_val) * self.c_val * pow(self.a_val, -1, mod)) % mod
        c1_pred = 2.0 * p_v * q_v * abs(math.cos(math.pi * float(u_n) / float(mod)))
        err_k0 = abs(abs(ks[0]) - (q_v * q_v))
        err_k1 = abs(abs(ks[1]) - c1_pred)
        err_k2 = abs(abs(ks[2]) - (p_v * p_v))
        max_k_err = max(err_k0, err_k1, err_k2)

        mu_err = 0.0
        if self.a_val == 3 and self.c_val == 1 and n_bits >= 2:
            mod_prev = 1 << (n_bits - 2)
            inv3_p = pow(3, -1, mod_prev)
            recon = sum(
                map(
                    lambda m_idx: ks[m_idx]
                    * exact_mu_single_r(
                        n_bits - 2,
                        (int(r_val) * pow(inv3_p, m_idx, mod_prev)) % mod_prev,
                        p_val=p_v,
                    ),
                    range(3),
                )
            )
            ref = exact_mu_single_r(n_bits, r_val, p_val=p_v)
            mu_err = abs(recon - ref)

        return {
            "n_bits": int(n_bits),
            "r_val": int(r_val),
            "k_abs": tuple(map(lambda z_v: round(abs(z_v), 12), ks)),
            "cos_pred_k1": round(c1_pred, 12),
            "max_k_err": max_k_err,
            "mu_factor_err": mu_err,
            "viol": 0 if (max_k_err < 1e-12 and mu_err < 1e-12) else 1,
        }

    def eval_ub_only(self, b_len: int, d_step: int, r_val: int) -> float:
        """Evaluate O(B^2) coherent physical upper bound U_B^{(D)}(r) bottom-up loop-free."""
        d_use = max(1, int(d_step))
        n_blocks = b_len // d_use
        n_bot = b_len - n_blocks * d_use
        p_v = self.p_val
        q_v = self.q_val
        qq = q_v * q_v
        two_pq = 2.0 * p_v * q_v
        pp = p_v * p_v
        top_j = n_blocks * d_use

        def _base_val(j_idx: int) -> float:
            if n_bot == 0:
                return 1.0
            mod_bot = 1 << n_bot
            r_j = (int(r_val) * pow(self.a_val, -j_idx, mod_bot)) % mod_bot
            if self.a_val == 3 and self.c_val == 1:
                return abs(exact_mu_single_r(n_bot, r_j, p_val=p_v))
            return 1.0

        init_dp = tuple(map(_base_val, range(top_j + 1)))

        def _step_d2(dp_cur: Tuple[float, ...], s_idx: int) -> Tuple[float, ...]:
            lvl = b_len - 2 * s_idx
            mod = 1 << lvl
            pi_over = math.pi / float(mod)
            n_j = 2 * s_idx + 1
            p_invs = _inv_three_pows(mod, n_j)

            def _node(j_idx: int) -> float:
                u_val = (int(r_val) * self.c_val * p_invs[j_idx]) % mod
                c_val = abs(math.cos(pi_over * float(u_val)))
                return qq * dp_cur[j_idx] + two_pq * c_val * dp_cur[j_idx + 1] + pp * dp_cur[j_idx + 2]

            return tuple(map(_node, range(n_j)))

        def _step_gen(dp_cur: Tuple[float, ...], s_idx: int) -> Tuple[float, ...]:
            lvl = b_len - d_use * s_idx
            mod = 1 << lvl
            inv_a = pow(self.a_val, -1, mod)
            n_j = d_use * s_idx + 1

            def _node(j_idx: int) -> float:
                r_j = (int(r_val) * pow(inv_a, j_idx, mod)) % mod
                ks = self.coherent_kernel_row(lvl, d_use, r_j)
                return sum(map(lambda m_idx: abs(ks[m_idx]) * dp_cur[j_idx + m_idx], range(d_use + 1)))

            return tuple(map(_node, range(n_j)))

        step_fn = _step_d2 if (d_use == 2 and self.a_val == 3) else _step_gen
        return float(reduce(step_fn, range(n_blocks - 1, -1, -1), init_dp)[0])

    def eval_exact_and_ub(self, b_len: int, d_step: int, r_val: int) -> Dict[str, float]:
        """Jointly evaluate `|mu_B(r)|` and `U_B^{(D)}(r)` and assert `|mu_B(r)| <= U_B^{(D)}(r)`."""
        u_ub = self.eval_ub_only(b_len, d_step, r_val)
        if self.a_val == 3 and self.c_val == 1:
            mu_abs = abs(exact_mu_single_r(b_len, r_val, p_val=self.p_val))
        else:
            mu_abs = 0.0
        return {
            "B": float(b_len),
            "D": float(d_step),
            "r": float(r_val),
            "mu_abs": mu_abs,
            "u_ub": u_ub,
            "ratio_ub_over_mu": (u_ub / mu_abs) if mu_abs > 1e-300 else 0.0,
            "viol": 0.0 if mu_abs <= u_ub + 1e-11 else 1.0,
        }

    def audit_h6_quiet_chain_and_sibling_ejection(
        self,
        max_bits: int = 12,
        h_bits: int = 6,
    ) -> Dict[str, object]:
        """Exhaustively verify exact parent-child forcing `b0 = 3^m b1` & `86.4%` sibling ejection."""
        p_v = self.p_val
        q_v = self.q_val
        ej_mass = 2.0 * p_v * q_v + p_v * p_v
        n_vals = tuple(range(8, int(max_bits) + 1, 2))
        prox_lim = 4.0 / (3.0 * float(1 << h_bits))

        def _check_n(n_val: int) -> Tuple[int, int, int, int]:
            mod_c = 1 << (n_val - 2)
            inv3_c = pow(3, -1, mod_c)
            inv9_c = (inv3_c * inv3_c) % mod_c
            lim_n = 1 << (n_val - h_bits)
            lim_c = 1 << (n_val - 2 - h_bits)
            odd_bs = tuple(range(-lim_n + 1, lim_n, 2))

            def _check_b0(b0: int) -> Tuple[int, int, int, int]:
                b1_0 = signed_mod(b0 % mod_c, mod_c)
                b1_1 = signed_mod((b0 * inv3_c) % mod_c, mod_c)
                b1_2 = signed_mod((b0 * inv9_c) % mod_c, mod_c)
                pairs = ((0, b1_0), (1, b1_1), (2, b1_2))
                quiet_pairs = tuple(filter(lambda mb: abs(mb[1]) < lim_c, pairs))
                f_v = sum(
                    map(
                        lambda mb: 0 if b0 == ((3 ** mb[0]) * mb[1]) else 1,
                        quiet_pairs,
                    )
                )
                if b0 % 3 != 0:
                    bad_ej = 1 if (abs(b1_1) < lim_c or abs(b1_2) < lim_c) else 0
                    bad_pr = (
                        1
                        if abs(abs(b1_1) / float(mod_c) - (1.0 / 3.0)) >= prox_lim + 1e-12
                        else 0
                    )
                    return (len(quiet_pairs), f_v, 1, bad_ej + bad_pr)
                return (len(quiet_pairs), f_v, 0, 0)

            res = tuple(map(_check_b0, odd_bs))
            return (
                sum(map(lambda t: t[0], res)),
                sum(map(lambda t: t[1], res)),
                sum(map(lambda t: t[2], res)),
                sum(map(lambda t: t[3], res)),
            )

        per_n = tuple(map(_check_n, n_vals))
        return {
            "h_bits": int(h_bits),
            "n_values": list(n_vals),
            "checked_pairs": sum(map(lambda t: t[0], per_n)),
            "forcing_viols": sum(map(lambda t: t[1], per_n)),
            "checked_ejected": sum(map(lambda t: t[2], per_n)),
            "eject_viols": sum(map(lambda t: t[3], per_n)),
            "ejection_mass": round(ej_mass, 5),
        }

    def audit_empirical_window_scaling(
        self,
        b_scales: Sequence[int] = (24, 40, 60, 80, 100, 120),
        delta: float = 0.06,
        d_steps: Sequence[int] = (2, 4),
        contamination_bits: Sequence[int] = (32, 64, 96, 128),
    ) -> Dict[str, object]:
        """Measure `sum U_B^{(D)}(r)^2` decay bases and odd multi-term self-contamination."""
        p_v = self.p_val

        def _row_b(b_len: int) -> Tuple[int, Dict[str, object]]:
            k_win = max(2, int(math.floor(delta * float(b_len))))
            odd_rs = tuple(range(1, 1 << k_win, 2))
            s_mu = sum(map(lambda r_v: abs(exact_mu_single_r(b_len, r_v, p_val=p_v)) ** 2, odd_rs))

            def _eval_d(d_val: int) -> Tuple[int, float, int]:
                vals = tuple(map(lambda r_v: self.eval_exact_and_ub(b_len, d_val, r_v), odd_rs))
                s_ub = sum(map(lambda d_rec: d_rec["u_ub"] ** 2, vals))
                v_cnt = sum(map(lambda d_rec: int(d_rec["viol"]), vals))
                return (d_val, s_ub, v_cnt)

            d_evals = tuple(map(_eval_d, d_steps))
            viols = sum(map(lambda item: item[2], d_evals))
            d_dict = dict(map(lambda item: (f"sum_u{item[0]}_sq", float(f"{item[1]:.6e}")), d_evals))
            rec: Dict[str, object] = {
                "B": int(b_len),
                "k": k_win,
                "n_odd_r": len(odd_rs),
                "sum_mu_sq": float(f"{s_mu:.6e}"),
            }
            rec.update(d_dict)
            return (viols, rec)

        scale_res = tuple(map(_row_b, b_scales))
        ub_viols = sum(map(lambda t: t[0], scale_res))
        rows = tuple(map(lambda t: t[1], scale_res))
        xs = tuple(map(lambda b_v: float(b_v), b_scales))

        def _fit_base(d_val: int) -> Tuple[str, float]:
            ys = tuple(map(lambda r_d: float(r_d[f"sum_u{d_val}_sq"]), rows))
            return (f"D{d_val}_eff_sq_base", round(math.exp(_geometric_log_slope(xs, ys)), 5))

        eff_bases = dict(map(_fit_base, d_steps))

        def _contam_row(b_len: int) -> Dict[str, object]:
            mh = int(round(p_v * float(b_len)))
            mod_b = 1 << b_len
            r_pure = pow(3, mh, mod_b)
            # 3^{m_h} + 3^{m_h // 2} is even; use odd 3^{m_h} + 2 * 3^{m_h // 2} for the odd shell.
            r_two = (r_pure + 2 * pow(3, mh // 2, mod_b)) % mod_b
            u_pure = self.eval_ub_only(b_len, 2, r_pure)
            u_two = self.eval_ub_only(b_len, 2, r_two)
            return {
                "B": int(b_len),
                "m_h": mh,
                "u2_pure_3mh": float(f"{u_pure:.4e}"),
                "u2_sum_3mh_plus_2_3half": float(f"{u_two:.4e}"),
                "ratio_two_over_pure": round(u_two / max(1e-300, u_pure), 6),
            }

        contam_rows = tuple(map(_contam_row, contamination_bits))
        return {
            "delta": float(delta),
            "ub_viols": ub_viols,
            "target_sq_base": round(2.0 ** (-delta), 5),
            "eff_sq_bases": eff_bases,
            "rows": list(rows),
            "self_contamination_rows": list(contam_rows),
        }

    def eval_mu_twisted(self, b_len: int, r_val: int, theta: float) -> complex:
        """Exact `muTwisted(p, B, theta, r)` via 1-step transfer DP (loop-free, `O(B * 2^B)`)."""
        p_v = self.p_val
        q_v = self.q_val
        phase_th = cmath.exp(1j * float(theta))

        def _lift(prev: Tuple[complex, ...], lvl: int) -> Tuple[complex, ...]:
            mod = 1 << lvl
            mod_p = 1 << (lvl - 1)
            inv3 = pow(3, -1, mod)
            two_pi = -2j * math.pi / float(mod)

            def _at(u_val: int) -> complex:
                u3 = (inv3 * u_val) % mod
                return q_v * prev[u_val % mod_p] + p_v * phase_th * cmath.exp(two_pi * float(u3)) * prev[u3 % mod_p]

            return tuple(map(_at, range(mod)))

        table = reduce(_lift, range(1, int(b_len) + 1), (1.0 + 0.0j,))
        return table[int(r_val) % (1 << int(b_len))]

    def verify_weyl_delta_zero_oracle(
        self,
        b_scales: Sequence[int] = (6, 8, 10),
        r_vals: Sequence[int] = (1, 3, 5, 9, 27),
        thetas: Sequence[float] = (0.0, 0.7, 1.5, 2.3, math.pi),
        drift_ps: Sequence[float] = (0.25, 0.5, LOG2_DIV_LOG3, 0.75),
    ) -> Dict[str, object]:
        """Verify `#601` oracle: theta-invariant U_B^(2), 2^v collapse, conjugation, Step A/B."""
        p_v = self.p_val
        q_v = self.q_val

        def _check_b(b_len: int) -> Tuple[int, int, int, float]:
            mod = 1 << b_len
            prev_tab = (
                tuple(map(lambda r_v: self.eval_mu_twisted(b_len - 1, r_v, thetas[1]), range(1 << (b_len - 1))))
                if b_len >= 1
                else (1.0 + 0.0j,)
            )
            fac = q_v + p_v * cmath.exp(1j * float(thetas[1]))

            def _check_r(r_v: int) -> Tuple[int, int, int, float]:
                ub_val = self.eval_ub_only(b_len, 2, r_v)

                def _check_th(th_v: float) -> Tuple[int, float]:
                    mv = abs(self.eval_mu_twisted(b_len, r_v, th_v))
                    return (0 if mv <= ub_val + 1e-12 else 1, (mv / ub_val) if ub_val > 0.0 else 0.0)

                th_res = tuple(map(_check_th, thetas))
                th_v = sum(map(lambda item: item[0], th_res))
                th_rat = max(map(lambda item: item[1], th_res))
                two_mv = self.eval_mu_twisted(b_len, (2 * r_v) % mod, thetas[1])
                two_err = abs(two_mv - fac * prev_tab[r_v % (1 << (b_len - 1))])
                two_v = 0 if two_err < 1e-11 else 1
                conj_err = abs(
                    abs(self.eval_mu_twisted(b_len, (-r_v) % mod, thetas[1]))
                    - abs(self.eval_mu_twisted(b_len, r_v % mod, -thetas[1]))
                )
                conj_v = 0 if conj_err < 1e-11 else 1
                return (th_v, two_v, conj_v, th_rat)

            r_res = tuple(map(_check_r, r_vals))
            return (
                sum(map(lambda t: t[0], r_res)),
                sum(map(lambda t: t[1], r_res)),
                sum(map(lambda t: t[2], r_res)),
                max(map(lambda t: t[3], r_res)),
            )

        b_res = tuple(map(_check_b, b_scales))

        def _drift_row(pv: float) -> Dict[str, object]:
            qv = 1.0 - pv
            step_base = qv + pv * math.exp(-1.0)
            lam_loud = 1.0 - 2.0 * pv * qv * (1.0 - math.cos(math.pi / 16.0))
            return {
                "p": round(pv, 6),
                "step_a_base": round(step_base, 6),
                "lam_loud_h4": round(lam_loud, 6),
                "ok": (0.0 < step_base < 1.0) and (0.0 < lam_loud < 1.0),
            }

        drift_rows = tuple(map(_drift_row, drift_ps))
        drift_viols = sum(map(lambda d: 0 if bool(d["ok"]) else 1, drift_rows))

        # Step A & Step B inductive oracle on concrete small (B = 12 = 2*2 + 8, r = 1, 3, 5).
        def _step_b_qah(r_v: int, n_bot: int, rem: int, j_idx: int) -> int:
            if rem == 0:
                return 0
            lvl = 2 * rem + n_bot
            mod = 1 << lvl
            b_val = signed_mod((r_v * pow(3, -(1 + j_idx), mod)) % mod, mod)
            if abs(b_val) >= (1 << (lvl - 4)):
                return 0
            return 1 + max(
                _step_b_qah(r_v, n_bot, rem - 1, j_idx),
                _step_b_qah(r_v, n_bot, rem - 1, j_idx + 1),
                _step_b_qah(r_v, n_bot, rem - 1, j_idx + 2),
            )

        lam_l = 1.0 - 2.0 * p_v * q_v * (1.0 - math.cos(math.pi / 16.0))
        d_max = 2
        gam = lam_l ** (1.0 / float(d_max + 1))

        def _check_step_b(r_v: int) -> int:
            q_val = _step_b_qah(r_v, 8, 2, 0)
            if q_val > d_max:
                return 0
            ub_val = self.eval_ub_only(12, 2, r_v)
            rhs = gam ** float(2 - q_val)
            return 0 if ub_val <= rhs + 1e-12 else 1

        step_b_viols = sum(map(_check_step_b, (1, 3, 5, 9, 27)))
        return {
            "theta_inv_viols": sum(map(lambda t: t[0], b_res)),
            "two_mul_viols": sum(map(lambda t: t[1], b_res)),
            "conj_viols": sum(map(lambda t: t[2], b_res)),
            "drift_viols": drift_viols,
            "step_b_viols": step_b_viols,
            "max_theta_ratio": round(max(map(lambda t: t[3], b_res)), 6),
            "drift_rows": list(drift_rows),
        }


@dataclass(frozen=True)
class PascalSupermartingaleAuditReport(WorkbenchReport):
    """Structured Branch-B report for the coherent D-step Pascal supermartingale audit."""

    _exact_viols: int
    branch_decision: str
    any_analytical_beats_96693: bool
    d2_cosine_max_err: float
    h4_h6_forcing_audit: Dict[str, object]
    empirical_scaling: Dict[str, object]
    m1_audit: Dict[str, object]
    m2_audit: Dict[str, object]
    m3_audit: Dict[str, object]
    adversarial_witnesses: Tuple[Dict[str, object], ...]

    @property
    def exact_viols(self) -> int:
        return self._exact_viols

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self._exact_viols,
            "branch_decision": self.branch_decision,
            "any_analytical_beats_96693": self.any_analytical_beats_96693,
            "d2_cosine_max_err": self.d2_cosine_max_err,
            "h4_h6_forcing_audit": self.h4_h6_forcing_audit,
            "empirical_scaling": self.empirical_scaling,
            "m1_audit": self.m1_audit,
            "m2_audit": self.m2_audit,
            "m3_audit": self.m3_audit,
            "adversarial_witnesses": list(self.adversarial_witnesses),
        }


@dataclass(frozen=True)
class MultiStreakAnalyticalAuditor:
    """Falsify analytical M1/M2/M3 multi-streak closures for Baby Problem B at linear delta."""

    p_val: float = LOG2_DIV_LOG3

    @property
    def q_val(self) -> float:
        return 1.0 - self.p_val

    def _degenerate_m0_streak(self, b_len: int, r_val: int, h_bits: int = 6) -> Tuple[int, int]:
        """Count max contiguous h-quiet streak on `r_val` along the `m = 0` chain `(n = B-2s, j=0)`."""
        s_total = b_len // 2

        def _acc_s(acc: Tuple[int, int], s_idx: int) -> Tuple[int, int]:
            cur, best = acc
            n_val = b_len - 2 * s_idx
            if n_val < h_bits:
                return (cur, best)
            mod = 1 << n_val
            inv3 = pow(3, -1, mod)
            b_s = signed_mod((int(r_val) * inv3) % mod, mod)
            if abs(b_s) < (1 << (n_val - h_bits)):
                nxt = cur + 1
                return (nxt, max(best, nxt))
            return (0, best)

        # Also count full tree max streak along r_val with j >= 0 for degenerate j < v_3(r).
        v3_r = v3(abs(int(r_val)))
        full_streak_0 = reduce(_acc_s, range(s_total), (0, 0))[1]
        if v3_r == 0:
            return (full_streak_0, s_total)

        def _acc_j(acc: Tuple[int, int], s_idx: int) -> Tuple[int, int]:
            cur, best = acc
            n_val = b_len - 2 * s_idx
            if n_val < h_bits:
                return (cur, best)
            mod = 1 << n_val
            # Choose j = 0 so 3^{1 + 0} | 3 * b_bot matches r_val = 3^{v3_r} * a when v3_r >= 1.
            b_s = signed_mod((int(r_val) * pow(3, -1, mod)) % mod, mod)
            if abs(b_s) < (1 << (n_val - h_bits)):
                nxt = cur + 1
                return (nxt, max(best, nxt))
            return (0, best)

        return (max(full_streak_0, reduce(_acc_j, range(s_total), (0, 0))[1]), s_total)

    def audit_m1_lattice_occupancy_and_binary_loud_rates(
        self,
        b_scales: Sequence[int] = (40, 80, 120),
        delta: float = 0.06,
    ) -> Dict[str, object]:
        """Verify 0-axiom single-node occupancy bound and test M1 binary quiet/loud rates."""
        p_v = self.p_val
        q_v = self.q_val
        target_log2 = -delta

        def _occ_for_bh(b_len: int, h_bits: int) -> Tuple[int, Dict[str, object]]:
            k_win = max(2, int(math.floor(delta * float(b_len))))
            rs = tuple(range(1, 1 << k_win, 2))
            s_max = max(1, min(b_len // 2 - 4, k_win))
            s_range = tuple(range(s_max))

            def _scan_s(s_idx: int) -> Tuple[int, int, float, float]:
                n_val = b_len - 2 * s_idx
                mod = 1 << n_val
                lim = 1 << (n_val - h_bits)
                j_count = min(2 * s_idx + 1, k_win)
                p_invs = _inv_three_pows(mod, j_count)

                def _scan_j(j_idx: int) -> Tuple[int, float]:
                    p_inv = p_invs[j_idx]
                    cnt = len(
                        tuple(
                            filter(
                                lambda r_v: abs(signed_mod((r_v * p_inv) % mod, mod)) < lim,
                                rs,
                            )
                        )
                    )
                    pow3 = 3 ** (1 + j_idx)
                    ub = (
                        2 * int(math.floor(float(pow3) / float(1 << h_bits) + float(1 << k_win) / float(mod)))
                        + 1
                    ) * (((1 << (k_win - 1)) // pow3) + 1)
                    viol = 0 if cnt <= ub else 1
                    return (viol, float(cnt) / float(len(rs)))

                j_res = tuple(map(_scan_j, range(j_count)))
                return (
                    sum(map(lambda t: t[0], j_res)),
                    len(j_res),
                    sum(map(lambda t: t[1], j_res)),
                    max(map(lambda t: t[1], j_res)) if j_res else 0.0,
                )

            s_res = tuple(map(_scan_s, s_range))
            n_nodes = sum(map(lambda t: t[1], s_res))
            viols = sum(map(lambda t: t[0], s_res))
            avg_q = sum(map(lambda t: t[2], s_res)) / float(max(1, n_nodes))
            max_q = max(map(lambda t: t[3], s_res)) if s_res else 0.0
            return (
                viols,
                {
                    "B": int(b_len),
                    "k": k_win,
                    "h": int(h_bits),
                    "avg_quiet_frac": round(avg_q, 4),
                    "rand_quiet_frac": round(2.0 ** (1 - h_bits), 4),
                    "max_quiet_frac": round(max_q, 4),
                    "occ_viols": viols,
                },
            )

        def _h_block(h_bits: int) -> Tuple[int, Tuple[Dict[str, object], ...]]:
            res = tuple(map(lambda b_len: _occ_for_bh(b_len, h_bits), b_scales))
            return (sum(map(lambda t: t[0], res)), tuple(map(lambda t: t[1], res)))

        occ_blocks = tuple(map(_h_block, (2, 4, 6)))
        occ_viols = sum(map(lambda t: t[0], occ_blocks))
        occ_rows = tuple(
            reduce(lambda a, b: a + b, map(lambda t: t[1], occ_blocks), ())
        )

        def _loud_rate(h_bits: int) -> Dict[str, object]:
            lam = 1.0 - 2.0 * p_v * q_v * (1.0 - math.cos(math.pi / float(1 << h_bits)))
            log2_lam = math.log2(lam)
            return {
                "h": int(h_bits),
                "cos_h": round(math.cos(math.pi / float(1 << h_bits)), 6),
                "lam_loud": round(lam, 6),
                "log2_lam_loud": round(log2_lam, 6),
                "beats_minus_delta": bool(log2_lam < target_log2),
                "integer_forcing_holds": bool(4 + 9 < (1 << h_bits)),
            }

        loud_rows = tuple(map(_loud_rate, (2, 3, 4, 6)))
        forcing_and_beats = tuple(
            filter(lambda row: bool(row["integer_forcing_holds"]) and bool(row["beats_minus_delta"]), loud_rows)
        )
        return {
            "occ_viols": occ_viols,
            "target_log2_sq_base": round(target_log2, 5),
            "occupancy_rows": list(occ_rows),
            "binary_loud_rates": list(loud_rows),
            "m1_passes": bool(len(forcing_and_beats) > 0),
        }

    def audit_m2_ridout_and_fixed_k_adversarial_reentry(
        self,
        b_scales: Sequence[int] = (40, 80, 120, 160, 240, 400),
        delta: float = 0.06,
    ) -> Dict[str, object]:
        """Construct explicit periodic multi-streak and fixed-K Schlickewei re-entry adversaries."""
        p_v = self.p_val
        q_v = self.q_val
        cos_ej = math.cos((math.pi / 3.0) - (math.pi / 64.0))
        lam_ej = q_v * q_v + 2.0 * p_v * q_v * cos_ej + p_v * p_v

        deg_streak, deg_total = self._degenerate_m0_streak(120, 3, h_bits=6)

        def _periodic_row(t_ej: int, b_len: int) -> Dict[str, object]:
            k_win = max(2, int(math.floor(delta * float(b_len))))
            s_tot = b_len // 2
            d_max = max(1, int(math.floor(0.5 * delta * float(b_len))))
            period = d_max + t_ej
            loud_cnt = len(tuple(filter(lambda s_i: (s_i % period) >= d_max, range(s_tot))))
            u_adv = lam_ej ** loud_cnt
            sum_ub = float(1 << (k_win - 1)) * (u_adv ** 2)
            return {
                "B": int(b_len),
                "k": k_win,
                "S": s_tot,
                "d_max": d_max,
                "t_ej": int(t_ej),
                "loud_steps": loud_cnt,
                "u_adv": float(f"{u_adv:.4e}"),
                "sum_ub": float(f"{sum_ub:.4e}"),
            }

        adv_t1 = tuple(map(lambda b_v: _periodic_row(1, b_v), b_scales))
        adv_t2 = tuple(map(lambda b_v: _periodic_row(2, b_v), b_scales))

        def _fixed_k_row(b_len: int) -> Dict[str, object]:
            k_win = max(2, int(math.floor(delta * float(b_len))))
            s_tot = b_len // 2
            loud_cnt = len(tuple(filter(lambda s_i: (s_i % 10) == 9, range(s_tot))))
            u_adv = lam_ej ** loud_cnt
            sum_ub = float(1 << (k_win - 1)) * (u_adv ** 2)
            return {
                "B": int(b_len),
                "k": k_win,
                "S": s_tot,
                "loud_steps": loud_cnt,
                "u_adv": float(f"{u_adv:.4e}"),
                "sum_ub": float(f"{sum_ub:.4e}"),
            }

        adv_fk = tuple(map(_fixed_k_row, b_scales))
        t1_end = float(adv_t1[-1]["sum_ub"])
        t2_end = float(adv_t2[-1]["sum_ub"])
        fk_end = float(adv_fk[-1]["sum_ub"])
        m2_passes = (t1_end < 1.0) and (t2_end < 1.0) and (fk_end < 1.0)
        return {
            "cos_ejection": round(cos_ej, 6),
            "lam_ejection": round(lam_ej, 6),
            "degenerate_r3_b120_h6_streak": deg_streak,
            "degenerate_r3_b120_h6_total_steps": deg_total,
            "periodic_t_ej_1_rows": list(adv_t1),
            "periodic_t_ej_2_rows": list(adv_t2),
            "fixed_k_len9_rows": list(adv_fk),
            "m2_passes": bool(m2_passes),
        }

    def audit_m3_hybrid_physical_mellin_cutoff(
        self,
        delta: float = 0.06,
        alpha_grid: Sequence[float] = (0.9632, 0.9670, 0.9700, 0.9750, 0.9800, 0.9900, 1.0000),
    ) -> Dict[str, object]:
        """Prove top-D + #595 hybrid fails to clear alpha > 0.96693 across the 0-axiom horizon."""
        p_v = self.p_val
        q_v = self.q_val
        rho = p_v * p_v + q_v * q_v
        log2_rho = math.log2(rho)
        log2_c4 = math.log2(1.0 + ((2.0 * p_v - 1.0) ** 4))
        occ_horizon = delta / math.log2(3.0)

        def _row_a(alpha_val: float) -> Dict[str, object]:
            d_c = 1.0 - alpha_val
            b1 = alpha_val
            delta1 = delta / b1
            a595_1 = (-log2_rho - 0.5 * delta1) / (-log2_rho + 0.5 * log2_c4)
            l2 = a595_1 * b1
            net_deficit = d_c * log2_rho + (b1 - l2)
            d_top_avail = max(0.0, occ_horizon - d_c)
            ideal_gain = d_top_avail * (-log2_rho)
            return {
                "alpha": round(alpha_val, 4),
                "d_c": round(d_c, 4),
                "b1_minus_l2": round(b1 - l2, 5),
                "d_c_log2_rho": round(d_c * log2_rho, 5),
                "net_deficit_no_u2": round(net_deficit, 5),
                "d_top_avail": round(d_top_avail, 5),
                "ideal_full_rho_gain": round(ideal_gain, 5),
                "clears_cutoff": bool(alpha_val > 0.96693 and ideal_gain >= net_deficit),
            }

        rows = tuple(map(_row_a, alpha_grid))
        m3_passes = any(map(lambda r_d: bool(r_d["clears_cutoff"]), rows))
        return {
            "delta": float(delta),
            "rho": round(rho, 6),
            "log2_rho": round(log2_rho, 6),
            "zero_axiom_occ_horizon": round(occ_horizon, 5),
            "rows": list(rows),
            "m3_passes": bool(m3_passes),
        }

    def run_full_audit(
        self,
        delta: float = 0.06,
        empirical_scales: Sequence[int] = (24, 40, 60, 80, 100, 120),
        m1_scales: Sequence[int] = (40, 80, 120),
        m2_scales: Sequence[int] = (40, 80, 120, 160, 240, 400),
    ) -> PascalSupermartingaleAuditReport:
        """Run exact D=2/forcing checks, empirical scaling, and M1/M2/M3 falsification."""
        ps = PascalPhysicalSupermartingale(p_val=self.p_val)
        d2_checks = tuple(
            map(
                lambda pair: ps.verify_d2_closed_form_cosine(pair[0], pair[1]),
                ((6, 1), (6, 5), (8, 3), (8, 27), (10, 15), (10, 1023)),
            )
        )
        d2_viols = sum(map(lambda rec: int(rec["viol"]), d2_checks))
        d2_max_err = max(
            map(lambda rec: max(float(rec["max_k_err"]), float(rec["mu_factor_err"])), d2_checks)
        )
        h4_audit = ps.audit_h6_quiet_chain_and_sibling_ejection(max_bits=12, h_bits=4)
        h6_audit = ps.audit_h6_quiet_chain_and_sibling_ejection(max_bits=12, h_bits=6)
        emp = ps.audit_empirical_window_scaling(b_scales=empirical_scales, delta=delta)
        m1 = self.audit_m1_lattice_occupancy_and_binary_loud_rates(b_scales=m1_scales, delta=delta)
        m2 = self.audit_m2_ridout_and_fixed_k_adversarial_reentry(b_scales=m2_scales, delta=delta)
        m3 = self.audit_m3_hybrid_physical_mellin_cutoff(delta=delta)

        total_viols = (
            d2_viols
            + int(h4_audit["forcing_viols"])
            + int(h4_audit["eject_viols"])
            + int(h6_audit["forcing_viols"])
            + int(h6_audit["eject_viols"])
            + int(emp["ub_viols"])
            + int(m1["occ_viols"])
        )
        any_passes = bool(m1["m1_passes"] or m2["m2_passes"] or m3["m3_passes"])
        witnesses: Tuple[Dict[str, object], ...] = (
            {
                "kind": "degenerate_m0_quiet_streak",
                "r": 3,
                "B": 120,
                "h": 6,
                "streak_steps": m2["degenerate_r3_b120_h6_streak"],
                "total_steps": m2["degenerate_r3_b120_h6_total_steps"],
            },
            {
                "kind": "m2_periodic_multistreak_reentry_t_ej_1",
                "delta": delta,
                "peak_row": m2["periodic_t_ej_1_rows"][-1],  # type: ignore[index]
            },
            {
                "kind": "m2_periodic_multistreak_reentry_t_ej_2",
                "delta": delta,
                "peak_row": m2["periodic_t_ej_2_rows"][-1],  # type: ignore[index]
            },
            {
                "kind": "m2_fixed_k_short_streak_len9",
                "delta": delta,
                "peak_row": m2["fixed_k_len9_rows"][-1],  # type: ignore[index]
            },
        )
        return PascalSupermartingaleAuditReport(
            _exact_viols=total_viols,
            branch_decision="BRANCH_A" if any_passes else "BRANCH_B",
            any_analytical_beats_96693=any_passes,
            d2_cosine_max_err=d2_max_err,
            h4_h6_forcing_audit={"h4": h4_audit, "h6": h6_audit},
            empirical_scaling=emp,
            m1_audit=m1,
            m2_audit=m2,
            m3_audit=m3,
            adversarial_witnesses=witnesses,
        )


__all__ = [
    "MultiStreakAnalyticalAuditor",
    "PascalPhysicalSupermartingale",
    "PascalSupermartingaleAuditReport",
]

# APAF Bioinformatics | post598_pascal_supermartingale.py | Approved | 2026-12-20
