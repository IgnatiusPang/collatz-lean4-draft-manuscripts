"""Dual-interpreter oracle tests for `SB #687`--`#689` (`DE-0516`, `DE-0517`, `DE-0519`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from itertools import product
import math
from pathlib import Path
from typing import Callable, Dict, Tuple
import unittest

from . import TOOLS_DIR
from collatz_cbr import HAS_SYMPY, coprime_mod_p, ord_p_2

if HAS_SYMPY:
    import sympy as sp

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_odometer_and_open_strip_models.py"


def _div2_mod(p: int, k: int, j: int, r: int) -> int:
    mod = p ** k
    return (pow(pow(2, j, mod), -1, mod) * r) % mod


def _totient_ppow(p: int, m: int) -> int:
    return (p - 1) * (p ** (m - 1))


def _syr_prefix_val(p: int, m: int, v: Tuple[int, ...]) -> int:
    mod = p ** m
    prefs = reduce(lambda acc, x: acc + (acc[-1] + x + 1,), v, (0,))[1:]
    return sum(map(lambda jp: (p ** jp[0]) * _div2_mod(p, m, jp[1], 1), enumerate(prefs))) % mod


def _carry_quot(p: int, l_len: int, d_len: int, v: Tuple[int, ...]) -> int:
    return (_syr_prefix_val(p, l_len + d_len, v) - _syr_prefix_val(p, l_len, v)) // (p ** l_len)


def _word_prob_frac(q: Fraction, v: Tuple[int, ...]) -> Fraction:
    return ((Fraction(1) - q) ** len(v)) * (q ** sum(v))


def _word_sum(v: Tuple[int, ...]) -> int:
    return sum(v) + len(v)


def _add_frac(acc: Dict, kv: Tuple[object, Fraction]) -> Dict:
    key, val = kv
    return {**acc, key: acc.get(key, Fraction(0)) + val}


def _syr_dist_exact(p: int, q: Fraction, m: int, k: int) -> Dict[Tuple[int, int], Fraction]:
    """Exact distribution of `(syrPrefixVal p m k v, wordSum v mod phi(p^m))`."""
    mod, o_cyc = p ** m, _totient_ppow(p, m)
    denom = Fraction(1) - (q ** o_cyc)
    w_t = tuple(map(lambda t: (Fraction(1) - q) * (q ** (t - 1)) / denom, range(1, o_cyc + 1)))
    inv2 = tuple(map(lambda s: _div2_mod(p, m, s, 1), range(o_cyc)))

    def _step(dist: Dict[Tuple[int, int], Fraction], j: int) -> Dict[Tuple[int, int], Fraction]:
        pj = p ** j
        items = tuple(map(lambda xswt: (
            ((xswt[0][0][0] + pj * inv2[(xswt[0][0][1] + xswt[1][0]) % o_cyc]) % mod, (xswt[0][0][1] + xswt[1][0]) % o_cyc),
            xswt[0][1] * xswt[1][1],
        ), product(dist.items(), enumerate(w_t, 1))))
        return reduce(_add_frac, items, {})

    return reduce(_step, range(k), {(0, 0): Fraction(1)})


def _syr_probs(p: int, q: Fraction, m: int) -> Dict[int, Fraction]:
    dist = _syr_dist_exact(p, q, m, m)
    base = dict(map(lambda u: (u, Fraction(0)), coprime_mod_p(p, m)))
    return reduce(lambda acc, kv: {**acc, kv[0][0]: acc[kv[0][0]] + kv[1]}, dist.items(), base)


def _syr_densities(p: int, q: Fraction, m: int) -> Dict[int, Fraction]:
    phi = _totient_ppow(p, m)
    return dict(map(lambda kv: (kv[0], phi * kv[1]), _syr_probs(p, q, m).items()))


def _capped_ratio(p: int, q: Fraction, l_len: int, d_len: int, tau0: Fraction) -> Fraction:
    d_l, d_ld = _syr_densities(p, q, l_len), _syr_densities(p, q, l_len + d_len)
    pl = p ** l_len
    supp = tuple(filter(lambda u: d_l[u] > 0, coprime_mod_p(p, l_len)))
    return min(map(lambda uy: d_ld[uy[0] + pl * uy[1]] / min(d_l[uy[0]], tau0), product(supp, range(p ** d_len))))


def _uncapped_ratio(p: int, q: Fraction, l_len: int, d_len: int) -> Fraction:
    d_l, d_ld = _syr_densities(p, q, l_len), _syr_densities(p, q, l_len + d_len)
    pl = p ** l_len
    supp = tuple(filter(lambda u: d_l[u] > 0, coprime_mod_p(p, l_len)))
    return min(map(lambda uy: d_ld[uy[0] + pl * uy[1]] / d_l[uy[0]], product(supp, range(p ** d_len))))


def _jump_level(theta: Fraction, l0: int, k: int) -> int:
    return reduce(lambda cur, _i: cur + int(theta * cur), range(k), l0)


def _fibre_exact_stats(p: int, q: Fraction, l_len: int) -> Dict[int, Dict[str, object]]:
    """Exact fibre statistics on `v in {0, ..., o_cyc - 1}^L` lifted by i.i.d. `Geom(1 - q^o_cyc)`."""
    o_cyc = _totient_ppow(p, l_len)
    r_geo = q ** o_cyc
    scale = (Fraction(1) - r_geo) ** l_len
    tail_mean = Fraction(l_len * o_cyc) * r_geo / (Fraction(1) - r_geo)
    r_f = float(r_geo)
    tail_ent = float(l_len) * (-math.log(1.0 - r_f) + (r_f / (1.0 - r_f)) * math.log(1.0 / r_f))
    probs = _syr_probs(p, q, l_len)
    phi = _totient_ppow(p, l_len)

    def _rec(acc: Dict[int, Tuple[Tuple[Tuple[int, ...], Fraction], ...]], v: Tuple[int, ...]) -> Dict[int, Tuple[Tuple[Tuple[int, ...], Fraction], ...]]:
        u = _syr_prefix_val(p, l_len, v)
        return {**acc, u: acc.get(u, ()) + ((v, _word_prob_frac(q, v) / scale),)}

    grouped = reduce(_rec, product(range(o_cyc), repeat=l_len), {})

    def _summ(u: int) -> Dict[str, object]:
        entries = grouped[u]
        pu = probs[u]
        p_base = tuple(map(lambda vw: vw[1] / pu, entries))
        s_min = min(map(lambda vw: _word_sum(vw[0]), entries))
        exp_sum = sum(map(lambda vw: (vw[1] / pu) * (_word_sum(vw[0]) + tail_mean), entries))
        h_base = -math.fsum(map(lambda pb: float(pb) * math.log(float(pb)), filter(lambda pb: pb > 0, p_base)))
        w_max = Fraction(p - 1, p) * ((p * (Fraction(1) - q)) ** l_len) * (q ** (s_min - l_len)) / (phi * pu)
        w_att = max(map(lambda vw: _word_prob_frac(q, vw[0]) / pu, entries))
        return {
            "prob": pu,
            "density": phi * pu,
            "s_min": s_min,
            "exp_sum": exp_sum,
            "entropy": h_base + tail_ent,
            "w_max": w_max,
            "w_att": w_att,
        }

    return dict(map(lambda u: (u, _summ(u)), coprime_mod_p(p, l_len)))


def _cond_carry_law(p: int, q: Fraction, l_len: int) -> Dict[int, Dict[int, Fraction]]:
    """Exact conditional distribution of `carryQuot p L 1 v` given `syrPrefixVal p L L v = u`."""
    periods = tuple(map(lambda j: _totient_ppow(p, l_len + 1 - j), range(l_len)))
    scale = reduce(lambda acc, per: acc * (Fraction(1) - (q ** per)), periods, Fraction(1))
    probs = _syr_probs(p, q, l_len)

    def _add_word(acc: Dict[Tuple[int, int], Fraction], v: Tuple[int, ...]) -> Dict[Tuple[int, int], Fraction]:
        u = _syr_prefix_val(p, l_len, v)
        c = _carry_quot(p, l_len, 1, v)
        return _add_frac(acc, ((u, c), _word_prob_frac(q, v) / scale))

    joint = reduce(_add_word, product(*map(range, periods)), {})
    return dict(map(lambda u: (u, dict(map(lambda c: (c, joint.get((u, c), Fraction(0)) / probs[u]), range(p)))), coprime_mod_p(p, l_len)))


def _pi_geom(p: int, rho: Fraction) -> Tuple[Fraction, ...]:
    denom = Fraction(1) - (rho ** p)
    return tuple(map(lambda j: (Fraction(1) - rho) * (rho ** j) / denom, range(p)))


def _sigma_star(p: int, q: float) -> float:
    return 1.0 + math.log(p * (1.0 - q)) / math.log(1.0 / q)


def _s_sim(p: int, q: float) -> float:
    return (-math.log(1.0 - q) + (q / (1.0 - q)) * math.log(1.0 / q)) / math.log(p)


def _padic_val(p: int, n: int) -> int:
    def _step(cur: Tuple[int, int]) -> Tuple[int, int]:
        return (cur[0] // p, cur[1] + 1) if cur[0] % p == 0 else cur

    return reduce(lambda cur, _i: _step(cur), range(n.bit_length() + 1), (n, 0))[1]


def _lam_int_frac(p: int, alpha: int) -> Fraction:
    return Fraction(p ** (alpha - 1), (1 << alpha) - 1)


def _odo_sum_int_frac(p: int, alpha: int, s: int) -> Fraction:
    two_a = 1 << alpha
    q_odo_s = Fraction(1, 1 << ((p - 1) * alpha * s))
    sum_cs = reduce(lambda acc, r0: acc + (Fraction(p * (two_a - 1), 1 << (r0 * alpha)) ** s), range(1, p), Fraction(0))
    return sum_cs / (p * (Fraction(1) - q_odo_s))


class TestDisjointOdometerAndOpenStripModels(unittest.TestCase):
    """Exact `Fraction` and SymPy parity oracle tests for `SB #687`, `SB #688`, and `SB #689`."""

    def test_sb687_capped_ratio_antitonicity_and_step_bound(self) -> None:
        taus = (Fraction(1, 4), Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(10, 1))

        def _check_case(spec: Tuple[int, int, int, Fraction]) -> None:
            p, l_len, d_len, q = spec
            d_l, d_ld = _syr_densities(p, q, l_len), _syr_densities(p, q, l_len + d_len)
            self.assertEqual(sum(d_l.values()) / len(d_l), Fraction(1))
            self.assertEqual(sum(d_ld.values()) / len(d_ld), Fraction(1))
            m_l, m_ld = min(d_l.values()), min(d_ld.values())
            g_unc = _uncapped_ratio(p, q, l_len, d_len)
            gammas = tuple(map(lambda t: _capped_ratio(p, q, l_len, d_len, t), taus))
            tuple(map(lambda ab: self.assertGreaterEqual(ab[0], ab[1]), zip(gammas, gammas[1:])))
            tuple(map(lambda g: self.assertLessEqual(g_unc, g), gammas))
            tuple(map(lambda tg: self.assertLessEqual(tg[1] * min(m_l, tg[0]), m_ld), zip(taus, gammas)))
            self.assertEqual(_capped_ratio(p, q, l_len, d_len, max(d_l.values())), g_unc)

        tuple(map(_check_case, ((3, 1, 1, Fraction(1, 2)), (3, 2, 1, Fraction(1, 2)), (5, 1, 1, Fraction(1, 2)))))

    def test_sb687_hot_pole_p3_l2_witness_and_upper_bound(self) -> None:
        q = Fraction(1, 2)
        tuple(map(lambda k: self.assertEqual(_div2_mod(3, 1, k + 1, 1), 2 if k % 2 == 0 else 1), range(8)))
        probs31, dens31 = _syr_probs(3, q, 1), _syr_densities(3, q, 1)
        self.assertEqual((probs31[1], probs31[2]), (Fraction(1, 3), Fraction(2, 3)))
        self.assertEqual((dens31[1], dens31[2]), (Fraction(2, 3), Fraction(4, 3)))
        self.assertEqual(max(dens31.values()), Fraction(4, 3))

        def _check_pole(spec: Tuple[int, int]) -> Tuple[Fraction, Fraction]:
            p, l_len = spec
            d_l, d_ld, d_1 = _syr_densities(p, q, l_len), _syr_densities(p, q, l_len + 1), _syr_densities(p, q, 1)
            probs_l = _syr_probs(p, q, l_len)
            u_star = _syr_prefix_val(p, l_len, (0,) * l_len)
            y_star = _carry_quot(p, l_len, 1, (0,) * l_len) % p
            w_pole = ((Fraction(1) - q) ** l_len) / probs_l[u_star]
            ratio_at = d_ld[u_star + (p ** l_len) * y_star] / d_l[u_star]
            bound = Fraction(p, p - 1) * (Fraction(1) - w_pole) * max(d_1.values())
            g_unc = _uncapped_ratio(p, q, l_len, 1)
            self.assertLessEqual(g_unc, ratio_at)
            self.assertLessEqual(ratio_at, bound)
            return (g_unc, w_pole)

        g32, w32 = _check_pole((3, 2))
        self.assertGreaterEqual(w32, Fraction(1, 4))
        self.assertLessEqual(g32, Fraction(3, 2))
        _check_pole((3, 1))
        _check_pole((5, 1))

    def test_sb687_jump_level_growth_sum_and_cofinal_telescope(self) -> None:
        def _check_chain(spec: Tuple[Fraction, int]) -> None:
            theta, l0 = spec
            th_f = float(theta)
            self.assertGreaterEqual(theta * l0, Fraction(2))
            levels = tuple(map(lambda k: _jump_level(theta, l0, k), range(11)))
            tuple(map(lambda kl: self.assertLessEqual(l0, kl[1]), enumerate(levels)))
            tuple(map(lambda kl: self.assertLessEqual(((1.0 + th_f / 2.0) ** kl[0]) * l0, float(kl[1])), enumerate(levels)))
            tuple(map(lambda kl: self.assertLessEqual(float(kl[0]), math.log(float(kl[1]) / float(l0)) / math.log(1.0 + th_f / 2.0) + 1e-12), enumerate(levels)))
            tuple(map(lambda k: self.assertLessEqual(Fraction(sum(levels[:k])), (Fraction(2) / theta) * levels[k]), range(len(levels))))

        tuple(map(_check_chain, ((Fraction(1, 2), 4), (Fraction(1, 3), 6), (Fraction(1, 1), 2))))

        p, theta, l0, eps, tau0 = 3, Fraction(1, 2), 8, 0.25, 0.5
        eps_p = eps * float(theta) / 4.0
        c0 = min(tau0, 1.0)
        levels = tuple(map(lambda k: _jump_level(theta, l0, k), range(14)))
        m_seq = reduce(lambda acc, lv: acc + (acc[-1] * c0 * (p ** (-eps_p * lv)),), levels[:-1], (0.5,))
        self.assertTrue(all(map(lambda km: 0.0 < km[1] <= 1.0, enumerate(m_seq))))
        tuple(map(lambda k: self.assertLessEqual(m_seq[0] * (c0 ** k) * (p ** (-eps_p * sum(levels[:k]))), m_seq[k] * (1.0 + 1e-12)), range(len(levels))))
        self.assertGreaterEqual(m_seq[-1] ** (1.0 / levels[-1]), p ** (-eps))

    def test_sb688_fibre_entropy_wmax_smin_and_phase_equiv(self) -> None:
        def _check_fibre_case(spec: Tuple[int, int, Fraction]) -> None:
            p, l_len, q = spec
            qf = float(q)
            stats = _fibre_exact_stats(p, q, l_len)
            sig = _sigma_star(p, qf)
            c_frac = math.log((p - 1.0) / p)
            log_inv_q = math.log(1.0 / qf)
            log_inv_pq = math.log(1.0 / (p * (1.0 - qf)))

            def _check_u(u_st: Tuple[int, Dict[str, object]]) -> None:
                _u, st = u_st
                h_val = float(st["density"])  # type: ignore[arg-type]
                exp_s = float(st["exp_sum"])  # type: ignore[arg-type]
                ent_rhs = math.log(h_val) - c_frac + l_len * log_inv_pq + (exp_s - l_len) * log_inv_q
                self.assertAlmostEqual(float(st["entropy"]), ent_rhs, places=12)  # type: ignore[arg-type]
                self.assertEqual(st["w_max"], st["w_att"])
                self.assertLessEqual(st["w_max"], Fraction(1))  # type: ignore[arg-type]
                s_floor = l_len * sig + (c_frac - math.log(h_val)) / log_inv_q
                self.assertGreaterEqual(float(st["s_min"]) + 1e-12, s_floor)  # type: ignore[arg-type]

            tuple(map(_check_u, stats.items()))

        tuple(map(_check_fibre_case, ((3, 1, Fraction(1, 2)), (3, 2, Fraction(1, 2)), (3, 2, Fraction(1, 3)), (5, 1, Fraction(1, 2)))))
        qs = (0.25, 1.0 / 3.0, 0.5, 2.0 / 3.0, 0.75)
        tuple(map(lambda pq: self.assertEqual((1.0 / (1.0 - pq[1])) > _sigma_star(pq[0], pq[1]), _s_sim(pq[0], pq[1]) > 1.0), product((3, 5, 7), qs)))
        self.assertAlmostEqual(_s_sim(3, 0.5), 2.0 * math.log(2.0) / math.log(3.0), places=12)
        self.assertGreater(_s_sim(3, 0.5), 1.0)
        self.assertLess(_s_sim(3, 0.25), 1.0)
        self.assertGreater(_s_sim(3, 2.0 / 3.0), 1.0)
        self.assertLess(_s_sim(3, 1.0 / 3.0), 1.0)

    def test_sb688_non_wieferich_tail_shift_p3_p5(self) -> None:
        q = Fraction(1, 2)
        specs = (
            (3, 2, 1, Fraction(1, 4), Fraction(3, 4), Fraction(16, 21), Fraction(5, 21)),
            (3, 2, 2, Fraction(1, 4), Fraction(3, 4), Fraction(16, 21), Fraction(5, 21)),
            (5, 4, 1, Fraction(1, 16), Fraction(15, 16), Fraction(65536, 69905), Fraction(4369, 69905)),
        )

        def _check_nw(spec: Tuple[int, int, int, Fraction, Fraction, Fraction, Fraction]) -> None:
            p, o_exp, l_len, rho, w_cap, c_cap, p_floor = spec
            o = ord_p_2(p)
            self.assertEqual(o, o_exp)
            self.assertEqual(_padic_val(p, (1 << o) - 1), 1)
            self.assertEqual(q ** o, rho)
            pi = _pi_geom(p, rho)
            self.assertEqual(sum(pi), Fraction(1))
            self.assertEqual(pi[0], c_cap)
            self.assertEqual(Fraction(1) - c_cap, p_floor)
            e2_pi = p * sum(map(lambda x: x * x, pi))
            h_pi = -math.fsum(map(lambda x: float(x) * math.log(float(x)), pi))
            self.assertGreater(h_pi, 0.0)
            stats = _fibre_exact_stats(p, q, l_len)
            laws = _cond_carry_law(p, q, l_len)

            def _check_u(u: int) -> None:
                law = laws[u]
                self.assertEqual(sum(law.values()), Fraction(1))
                self.assertLessEqual(stats[u]["w_max"], w_cap)  # type: ignore[arg-type]
                tuple(map(lambda c: self.assertLessEqual(law[c], c_cap), range(p)))
                tuple(map(lambda y: self.assertGreaterEqual(sum(map(lambda c: law[c], filter(lambda c: ((y - c) % p) != 0, range(p)))), p_floor), range(p)))
                e2_u = p * sum(map(lambda c: law[c] * law[c], range(p)))
                self.assertLessEqual(e2_u, e2_pi)
                h_u = -math.fsum(map(lambda pr: float(pr) * math.log(float(pr)), filter(lambda pr: pr > 0, law.values())))
                self.assertGreaterEqual(h_u + 1e-12, h_pi)

            tuple(map(_check_u, coprime_mod_p(p, l_len)))

        tuple(map(_check_nw, specs))

        def _check_shift_zmod(spec: Tuple[int, Tuple[int, int]]) -> None:
            p, v = spec
            o = ord_p_2(p)
            m = ((1 << o) - 1) // p
            self.assertNotEqual(m % p, 0)
            s_prev = _word_sum(v)
            delta = (-(m * pow(pow(2, s_prev, p), -1, p))) % p
            base_u, base_c = _syr_prefix_val(p, 2, v), _carry_quot(p, 2, 1, v)
            tuple(map(lambda k: (
                self.assertEqual(_syr_prefix_val(p, 2, (v[0], v[1] + k * o)), base_u),
                self.assertEqual(_carry_quot(p, 2, 1, (v[0], v[1] + k * o)) % p, (base_c + k * delta) % p),
            ), range(p)))

        tuple(map(_check_shift_zmod, ((3, (0, 1)), (3, (2, 0)), (5, (1, 0)))))

    def test_sb689_lam_ratio_eq_exp_kp_free_energy_eq_odo_sum(self) -> None:
        int_cases = ((3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 1), (3, 2, 2), (3, 3, 2), (5, 1, 1), (5, 1, 2), (5, 1, 3), (5, 2, 1), (5, 2, 2))

        def _check_int(pas: Tuple[int, int, int]) -> None:
            p, a, s = pas
            lhs = _lam_int_frac(p, a * s) / (_lam_int_frac(p, a) ** s)
            rhs = _odo_sum_int_frac(p, a, s)
            self.assertEqual(lhs, rhs)
            f_val = math.log(float(_lam_int_frac(p, a * s))) - s * math.log(float(_lam_int_frac(p, a)))
            self.assertAlmostEqual(math.exp(f_val), float(rhs), places=12)

        tuple(map(_check_int, int_cases))

        # Exact rational half-exponent case: p = 3, alpha = 2, s = 1/2 -> p * (2^2 - 1) = 9 = 3^2.
        q_odo_half = Fraction(1, 1 << 2)
        c_half = tuple(map(lambda r0: Fraction(3, 1 << r0), (1, 2)))
        odo_half = sum(c_half) / (3 * (Fraction(1) - q_odo_half))
        lam_ratio_half = Fraction(1, 1) / Fraction(3, 3)  # lam(1) = 1, lam(2) = 1 -> lam(1)/lam(2)^(1/2) = 1.
        self.assertEqual(odo_half, Fraction(1, 1))
        self.assertEqual(odo_half, lam_ratio_half)

        if HAS_SYMPY:
            def _check_sym(p: int) -> None:
                a_s, s_s = sp.symbols("a s", positive=True)
                lam: Callable[[object], object] = lambda x: sp.Integer(p) ** (x - 1) / (2 ** x - 1)
                q_s = 2 ** (-(p - 1) * a_s * s_s)
                c_sum = reduce(
                    lambda acc, r0: acc + (sp.Integer(p) * (2 ** a_s - 1) * 2 ** (-r0 * a_s)) ** s_s,
                    range(1, p),
                    sp.Integer(0),
                )
                lhs = sp.powsimp(lam(a_s * s_s) / lam(a_s) ** s_s, force=True)
                rhs = sp.powsimp(c_sum / (sp.Integer(p) * (1 - q_s)), force=True)
                self.assertEqual(sp.simplify(lhs - rhs), 0)

            tuple(map(_check_sym, (3, 5)))

    def test_ast_line_cap_no_loops_comps_no_analyzer_and_apaf(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertLess(len(src.splitlines()), 450)
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        tree = ast.parse(src, filename=str(_SELF_PATH))
        nodes = tuple(ast.walk(tree))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.ClassDef) and n.name.endswith("Analyzer"), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.Import) and any(map(lambda a: a.name == "mpmath", n.names)), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.ImportFrom) and n.module == "mpmath", nodes)), ())


# APAF Bioinformatics | test_disjoint_odometer_and_open_strip_models.py | Approved | 2026-12-27
