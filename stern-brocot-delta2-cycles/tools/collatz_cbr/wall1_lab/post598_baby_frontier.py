"""Post-#598/#599 OOP engines, probes, and analyzers for updated Baby Problems A, B, and C.

1. Baby Problem A (`CollectiveShortRunEngine`, `BabyAShortRunProbe`, `BabyAShortRunAnalyzer`):
   Multi-window collective `h_min = 2` & `#599` atomic `r_i in {1, 2}` run-pair chains coupled
   with `#596` reciprocal even-state log budgets and `#597` Pillar 4 linear balance.
2. Baby Problem B (`SignedOffBackboneHaloEngine`, `BabyBOffBackboneProbe`, `BabyBOffBackboneAnalyzer`):
   `O(B * m)` popcount-independent rank-position single-slice evaluation out to `B = 128+`,
   exact physical twin-difference decomposition on `[1, 2^k)` bypassing Mellin CS dual leakage,
   and `1/3`-resonance contraction diagnostics beyond `#595`'s `0.96693` unsigned CS ceiling.
3. Baby Problem C (`MultiSplitBiRadixMitmEngine`, `BabyCMultiSplitProbe`, `BabyCMultiSplitAnalyzer`):
   Simultaneous `m >= 3` interior split locks `r_3(w_{<=t_j}) = x_{t_j} = r_2(w_{>t_j})` inside
   `#594`'s polynomial tube and order-`s >= 4` integer Hasse-Schmidt jet rank-valuation audits.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
import math
from typing import Dict, Optional, Sequence, Tuple

from .cascade_bhargava_supercrit_ops import exact_ballot_address_tree
from .fourier_2adic import dlog_shell_reps, exact_mu_table_ac, radix2_fft
from .grid2d import LOG2_DIV_LOG3
from .models import ShortcutMap
from .post598_algebra_primitives import (
    PolynomialJetEngine,
    RankPositionSliceDP,
    RunPairChainExtractor,
    SingleSliceMellinClearanceSolver,
)
from .post598_pascal_supermartingale import MultiStreakAnalyticalAuditor
from .post598_workbench_base import (
    BabyProblemProbe,
    NullControlComparator,
    WorkbenchAnalyzer,
    WorkbenchConfig,
    WorkbenchReport,
)
from .wu_target_sieve import strict_ballot_depth


def _word_c_bits(bits: Sequence[int], a_val: int = 3) -> int:
    """Exact `wordC` matching Lean `wordC` on a `0/1` sequence."""
    return int(
        reduce(
            lambda acc, tb: (a_val * acc + (1 << tb[0])) if tb[1] == 1 else acc,
            enumerate(bits),
            0,
        )
    )


# ---------------------------------------------------------------------------
# 1. Baby Problem A: Regime-B Short-Run (`h_min = 2`) Collective Carry Engine
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BabyAShortRunConfig(WorkbenchConfig):
    """Configuration for Baby Problem A collective `h_min = 2` short-run analysis."""

    window_sizes: Tuple[int, ...] = (3, 4, 6)
    max_orbit_steps: int = 220


@dataclass(frozen=True)
class BabyAShortRunReport(WorkbenchReport):
    """Report for Baby Problem A collective short-run eliminants, log budget, & linear balance."""

    _exact_viols: int
    unit_telescoping_viols: int
    atomic_compression_viols: int
    reciprocal_budget_viols: int
    linear_balance_viols: int
    rows: Tuple[Dict[str, object], ...]

    @property
    def exact_viols(self) -> int:
        return self._exact_viols

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self._exact_viols,
            "unit_telescoping_viols": self.unit_telescoping_viols,
            "atomic_compression_viols": self.atomic_compression_viols,
            "reciprocal_budget_viols": self.reciprocal_budget_viols,
            "linear_balance_viols": self.linear_balance_viols,
            "rows": list(self.rows),
        }


class CollectiveShortRunEngine:
    """Evaluate multi-window `h_min = 2` eliminants, `#596` reciprocal budgets, & `#597` balance."""

    BENCHMARK_SPECS: Tuple[Tuple[str, int, int, int], ...] = (
        ("3x+1@27", 3, 1, 27),
        ("3x+1@703", 3, 1, 703),
        ("3x+1@10087", 3, 1, 10087),
        ("3x+1@35655", 3, 1, 35655),
        ("3x+1@270271", 3, 1, 270271),
        ("3x-1@5", 3, -1, 5),
        ("3x-1@17", 3, -1, 17),
        ("3x+5@123", 3, 5, 123),
        ("3x+13@19", 3, 13, 19),
    )

    @classmethod
    def evaluate(cls, cfg: BabyAShortRunConfig) -> BabyAShortRunReport:
        """Run collective short-run & exact conservation audits across champions and foils."""

        def _eval_one(spec: Tuple[str, int, int, int]) -> Tuple[int, int, int, int, Dict[str, object]]:
            label, a_v, c_v, x0 = spec
            depth = strict_ballot_depth(x0, a_v, c_v, cfg.max_orbit_steps)
            h_use = max(12, min(depth if depth > 0 else 40, cfg.max_orbit_steps))
            orb = ShortcutMap(a_v, c_v).orbit(x0, h_use)
            chain = RunPairChainExtractor.extract(orb)

            # 1. Exact #598 ordered {2, 3}-unit telescoping & #599 atomic r_j in {1, 2} compression.
            unit_v = 0
            comp_v = 0
            n_uncomp = 0
            n_comp = 0
            if a_v == 3 and chain.num_pairs >= 1:
                _ud, td, x0_term, terms = chain.build_ordered_unit_terms()
                lhs_full = (1 << td) * chain.q_vals[chain.num_pairs] - x0_term
                rhs_full = sum(map(lambda t: t.eval_int(), terms))
                unit_v = 0 if lhs_full == rhs_full else 1
                _ud_c, td_c, c_terms = chain.build_atomic_compressed_terms()
                rhs_comp = sum(map(lambda t: t.eval_int(), c_terms))
                comp_v = 0 if (td_c == td and lhs_full == rhs_comp) else 1
                n_uncomp = len(terms) + 2
                n_comp = len(c_terms) + 2

            # 2. Exact #597 Pillar 4 generalised linear balance across t = 0..h_use-1:
            # sum_{w_t=1} ((a - 2) x_t + c) - sum_{w_t=0} x_t == 2 x_L - 2 x_0
            bits = RunPairChainExtractor.orbit_parity_bits(orb)
            states = orb.states
            odd_contrib = sum(
                map(
                    lambda idx: ((a_v - 2) * states[idx] + c_v) if bits[idx] == 1 else 0,
                    range(h_use),
                )
            )
            even_contrib = sum(
                map(lambda idx: states[idx] if bits[idx] == 0 else 0, range(h_use))
            )
            bal_v = 0 if (odd_contrib - even_contrib) == (2 * states[h_use] - 2 * x0) else 1

            # 3. #596 Pillar 3 reciprocal even-state log budget on strict-ballot positive-offset orbits:
            # For a = 3, c > 0, and h_use <= depth: sum_{w_t=0} c / (x_t + 2 c) < log((h_use + 3) / 3)
            recip_sum = 0.0
            recip_cap = 0.0
            recip_v = 0
            if a_v == 3 and c_v > 0 and h_use <= depth:
                recip_sum = sum(
                    map(
                        lambda idx: (float(c_v) / float(states[idx] + 2 * c_v))
                        if bits[idx] == 0
                        else 0.0,
                        range(h_use),
                    )
                )
                recip_cap = math.log(float(h_use + 3) / 3.0)
                recip_v = 0 if recip_sum < recip_cap + 1e-12 else 1

            # 4. Collective w-window eliminant summary across configured window sizes.
            def _win_mean_excess(w_sz: int) -> Tuple[str, float]:
                wins = chain.window_eliminants(w_sz)
                if not wins:
                    return (f"w{w_sz}_excess", 0.0)
                avg_ex = sum(
                    map(lambda w_d: float(w_d["excess_bits_over_T_sub_u"]), wins)
                ) / float(len(wins))
                return (f"w{w_sz}_excess", round(avg_ex, 4))

            win_metrics = dict(map(_win_mean_excess, cfg.window_sizes))
            row: Dict[str, object] = {
                "label": label,
                "horizon": h_use,
                "num_pairs": chain.num_pairs,
                "h_min": chain.h_min,
                "r_le2_frac": round(chain.atomic_r_le2_fraction, 4),
                "n_uncomp": n_uncomp,
                "n_comp": n_comp,
                "recip_sum": round(recip_sum, 4),
                "recip_log_cap": round(recip_cap, 4),
            }
            row.update(win_metrics)
            return (unit_v, comp_v, recip_v, bal_v, row)

        evals = tuple(map(_eval_one, cls.BENCHMARK_SPECS))
        u_viols = sum(map(lambda r: r[0], evals))
        c_viols = sum(map(lambda r: r[1], evals))
        r_viols = sum(map(lambda r: r[2], evals))
        b_viols = sum(map(lambda r: r[3], evals))
        return BabyAShortRunReport(
            _exact_viols=u_viols + c_viols + r_viols + b_viols,
            unit_telescoping_viols=u_viols,
            atomic_compression_viols=c_viols,
            reciprocal_budget_viols=r_viols,
            linear_balance_viols=b_viols,
            rows=tuple(map(lambda r: r[4], evals)),
        )


class BabyAShortRunProbe(BabyProblemProbe):
    """Post-#598 Baby Problem A OOP probe targeting Regime-B `h_min = 2` collective carry chains."""

    @property
    def name(self) -> str:
        return "baby_a_shortrun_probe"

    @property
    def baby_code(self) -> str:
        return "A"

    @property
    def baseline_value(self) -> float:
        return 0.0

    def default_config(self) -> BabyAShortRunConfig:
        return BabyAShortRunConfig()

    def execute_engine(self, cfg: WorkbenchConfig) -> BabyAShortRunReport:
        eff_cfg = cfg if isinstance(cfg, BabyAShortRunConfig) else BabyAShortRunConfig(seed=cfg.seed)
        return CollectiveShortRunEngine.evaluate(eff_cfg)


@dataclass(frozen=True)
class BabyAShortRunAnalyzer(WorkbenchAnalyzer):
    """Immutable `*Analyzer` facade for post-#598 Baby Problem A."""

    config: BabyAShortRunConfig = BabyAShortRunConfig()

    def as_probe(self) -> BabyAShortRunProbe:
        return BabyAShortRunProbe()

    def analyze(self) -> BabyAShortRunReport:
        return CollectiveShortRunEngine.evaluate(self.config)


# ---------------------------------------------------------------------------
# 2. Baby Problem B: `O(B * m)` Rank-Position DP & Physical Twin-Difference Halo Engine
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BabyBOffBackboneConfig(WorkbenchConfig):
    """Configuration for Baby Problem B physical twin-difference & large-`B` `100%`-conductor probe."""

    delta: float = 0.06
    fft_check_bits: Tuple[int, ...] = (10, 12, 14)
    large_b_scales: Tuple[int, ...] = (24, 40, 64, 96, 128)
    slice_dp_bits: Tuple[int, ...] = (16, 32, 48)
    include_pascal_supermartingale: bool = True
    pascal_empirical_scales: Tuple[int, ...] = (24, 40, 60, 80, 100)


@dataclass(frozen=True)
class BabyBOffBackboneReport(WorkbenchReport):
    """Report for Baby Problem B `O(B*m)` rank-position DP and physical twin-difference halo audit."""

    _exact_viols: int
    dp_recon_max_err: float
    mellin_phys_twin_max_err: float
    rho_base: float
    rho_third_resonance: float
    clearance_benchmarks: Dict[str, float]
    fft_vs_physical_rows: Tuple[Dict[str, object], ...]
    large_b_100pct_rows: Tuple[Dict[str, object], ...]
    slice_100pct_rows: Tuple[Dict[str, object], ...]
    pascal_supermartingale_audit: Optional[Dict[str, object]] = None

    @property
    def exact_viols(self) -> int:
        return self._exact_viols

    def to_dict(self) -> Dict[str, object]:
        payload: Dict[str, object] = {
            "exact_viols": self._exact_viols,
            "dp_recon_max_err": self.dp_recon_max_err,
            "mellin_phys_twin_max_err": self.mellin_phys_twin_max_err,
            "rho_base": round(self.rho_base, 6),
            "rho_third_resonance": round(self.rho_third_resonance, 6),
            "clearance_benchmarks": self.clearance_benchmarks,
            "fft_vs_physical_rows": list(self.fft_vs_physical_rows),
            "large_b_100pct_rows": list(self.large_b_100pct_rows),
            "slice_100pct_rows": list(self.slice_100pct_rows),
        }
        if self.pascal_supermartingale_audit is not None:
            payload["pascal_supermartingale_audit"] = self.pascal_supermartingale_audit
        return payload


class SignedOffBackboneHaloEngine:
    """Contrast Mellin-CS dual leakage against physical `[1, 2^k)` twin differences up to `B = 128+`."""

    @staticmethod
    def evaluate(cfg: BabyBOffBackboneConfig) -> BabyBOffBackboneReport:
        p0 = LOG2_DIV_LOG3
        q0 = 1.0 - p0
        rho = (p0 * p0) + (q0 * q0)
        rho_third = 1.0 - 3.0 * p0 * q0
        dp_engine = RankPositionSliceDP(a_val=3, c_val=1)
        benchmarks = SingleSliceMellinClearanceSolver(p0=p0).summary_at_delta(cfg.delta)

        # 1. Verify O(B * m) RankPositionSliceDP exact reconstruction of mu_B(r).
        dp_errs = tuple(
            map(lambda r_v: dp_engine.reconstruct_mu_at_r(12, r_v, p_val=p0)[1], (1, 3, 5, 9, 27, 105))
        )
        max_dp_err = max(dp_errs)

        # 2. Verify Mellin top-shell == physical twin-difference identity & Mellin-CS vs physical L^1.
        def _fft_vs_phys(b_len: int) -> Tuple[float, Dict[str, object]]:
            mu_pos = exact_mu_table_ac(b_len, p_val=p0, a_val=3, c_val=1)
            reps, dlog = dlog_shell_reps(b_len)
            n_ord = len(reps)
            k_half = b_len >> 1
            main_val = float(1 << (k_half - 1)) * ((2.0 * p0 - 1.0) ** 2) * (rho ** (b_len - 1))

            def _mark(buf: list, r_val: int) -> list:
                buf[dlog[r_val]] += 1.0 + 0.0j
                return buf

            c_hat = radix2_fft(reduce(_mark, range(1, 1 << k_half, 2), [0.0j] * n_ord))
            f_all = tuple(map(lambda r_val: complex(abs(mu_pos[r_val]) ** 2, 0.0), reps))
            e_all = radix2_fft(f_all)
            odd_u = tuple(range(1, n_ord, 2))
            s_mellin = sum(map(lambda u: (e_all[u] * c_hat[u].conjugate()).real, odd_u)) / float(n_ord)
            cs_mellin = (
                math.sqrt(
                    sum(map(lambda u: abs(e_all[u]) ** 2, odd_u))
                    * sum(map(lambda u: abs(c_hat[u]) ** 2, odd_u))
                )
                / float(n_ord)
            )
            phys = RankPositionSliceDP.physical_twin_diff_window(b_len, k_half, p_val=p0)
            s_phys = float(phys["s_phys_tot_raw"])
            err = abs(s_mellin - s_phys)
            row: Dict[str, object] = {
                "B": b_len,
                "k": k_half,
                "cs_mellin_over_main": round(cs_mellin / main_val, 4),
                "l1_phys_tot_over_main": phys["l1_phys_tot_over_main"],
                "l1_phys_off_over_main": phys["l1_phys_off_over_main"],
                "s_phys_tot_over_main": phys["s_phys_tot_over_main"],
                "s_phys_off_over_main": phys["s_phys_off_over_main"],
            }
            return (err, row)

        fft_checks = tuple(map(_fft_vs_phys, cfg.fft_check_bits))
        max_twin_err = max(map(lambda item: item[0], fft_checks))
        fft_rows = tuple(map(lambda item: item[1], fft_checks))

        # 3. Large-B (up to B = 128+) exact 100%-conductor evaluation at k = max(2, floor(delta * B)).
        large_rows = tuple(
            map(
                lambda b_len: RankPositionSliceDP.physical_twin_diff_window(
                    b_len,
                    max(2, int(math.floor(cfg.delta * float(b_len)))),
                    p_val=p0,
                ),
                cfg.large_b_scales,
            )
        )

        # 4. Critical Hamming-slice H_{B, m_crit} 100%-conductor evaluation via O(B * m) DP.
        def _slice_row(b_len: int) -> Dict[str, object]:
            k_win = max(2, int(math.floor(cfg.delta * float(b_len))))
            m_crit = int(round(p0 * float(b_len)))
            odd_rs = tuple(range(1, 1 << k_win, 2))
            vals = tuple(map(lambda r_v: dp_engine.eval_slice_at_r(b_len, m_crit, r_v), odd_rs))
            win_sq = sum(map(lambda z_v: abs(z_v) ** 2, vals))
            comb_bm = float(math.comb(b_len, m_crit))
            main_h = float(len(odd_rs)) * comb_bm
            return {
                "B": b_len,
                "k": k_win,
                "m_crit": m_crit,
                "slice_100pct_win_over_main": round(win_sq / main_h, 6),
                "r1_sq_over_comb": round((abs(vals[0]) ** 2) / comb_bm, 6),
            }

        slice_rows = tuple(map(_slice_row, cfg.slice_dp_bits))
        pascal_dict: Optional[Dict[str, object]] = None
        pascal_viols = 0
        if cfg.include_pascal_supermartingale:
            pascal_rep = MultiStreakAnalyticalAuditor(p_val=p0).run_full_audit(
                delta=cfg.delta,
                empirical_scales=cfg.pascal_empirical_scales,
            )
            pascal_dict = pascal_rep.to_dict()
            pascal_viols = pascal_rep.exact_viols
        viols = (
            (0 if max_dp_err < 1e-11 else 1)
            + (0 if max_twin_err < 1e-11 else 1)
            + pascal_viols
        )
        return BabyBOffBackboneReport(
            _exact_viols=viols,
            dp_recon_max_err=max_dp_err,
            mellin_phys_twin_max_err=max_twin_err,
            rho_base=rho,
            rho_third_resonance=rho_third,
            clearance_benchmarks=benchmarks,
            fft_vs_physical_rows=fft_rows,
            large_b_100pct_rows=large_rows,
            slice_100pct_rows=slice_rows,
            pascal_supermartingale_audit=pascal_dict,
        )


class BabyBOffBackboneProbe(BabyProblemProbe):
    """Post-#598 Baby Problem B OOP probe targeting top-`3.63%` off-backbone halo cancellation."""

    @property
    def name(self) -> str:
        return "baby_b_offbackbone_probe"

    @property
    def baby_code(self) -> str:
        return "B"

    @property
    def baseline_value(self) -> float:
        return 0.96374

    @property
    def unsigned_ceiling(self) -> Optional[float]:
        return 0.96693

    def default_config(self) -> BabyBOffBackboneConfig:
        return BabyBOffBackboneConfig()

    def execute_engine(self, cfg: WorkbenchConfig) -> BabyBOffBackboneReport:
        eff_cfg = (
            cfg
            if isinstance(cfg, BabyBOffBackboneConfig)
            else BabyBOffBackboneConfig(seed=cfg.seed)
        )
        return SignedOffBackboneHaloEngine.evaluate(eff_cfg)

    def multi_scale_series(self, report: WorkbenchReport) -> Tuple[Tuple[float, float], ...]:
        if not isinstance(report, BabyBOffBackboneReport):
            return ()
        return tuple(
            map(
                lambda row: (float(row["B"]), float(row["l1_phys_off_over_main"])),
                report.large_b_100pct_rows,
            )
        )

    def build_witnesses(self, report: WorkbenchReport) -> Tuple[Dict[str, object], ...]:
        if not isinstance(report, BabyBOffBackboneReport):
            return ()
        audit = report.pascal_supermartingale_audit
        if isinstance(audit, dict):
            w_list = audit.get("adversarial_witnesses")
            if isinstance(w_list, list):
                return tuple(w_list)
        return ()


@dataclass(frozen=True)
class BabyBOffBackboneAnalyzer(WorkbenchAnalyzer):
    """Immutable `*Analyzer` facade for post-#598 Baby Problem B."""

    config: BabyBOffBackboneConfig = BabyBOffBackboneConfig()

    def as_probe(self) -> BabyBOffBackboneProbe:
        return BabyBOffBackboneProbe()

    def analyze(self) -> BabyBOffBackboneReport:
        return SignedOffBackboneHaloEngine.evaluate(self.config)


# ---------------------------------------------------------------------------
# 3. Baby Problem C: Multi-Split (`m >= 3`) Past-3-Adic / Future-2-Adic MITM & Order-`s >= 4` Jets
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BabyCMultiSplitConfig(WorkbenchConfig):
    """Configuration for Baby Problem C multi-split MITM chain & `s >= 4` Hasse-Schmidt jets."""

    num_interior_cuts: int = 3
    jet_multiplicity: int = 4
    jet_max_degree: int = 4
    jet_horizons: Tuple[int, ...] = (10, 12, 14)


@dataclass(frozen=True)
class BabyCMultiSplitReport(WorkbenchReport):
    """Report for Baby Problem C simultaneous `m >= 3` MITM locks & `s >= 4` Hasse-Schmidt jets."""

    _exact_viols: int
    mitm_bridge_viols: int
    mitm_lock_viols: int
    num_interior_cuts: int
    jet_multiplicity: int
    champion_mitm_rows: Tuple[Dict[str, object], ...]
    hasse_jet_null_rows: Tuple[Dict[str, object], ...]

    @property
    def exact_viols(self) -> int:
        return self._exact_viols

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self._exact_viols,
            "mitm_bridge_viols": self.mitm_bridge_viols,
            "mitm_lock_viols": self.mitm_lock_viols,
            "num_interior_cuts": self.num_interior_cuts,
            "jet_multiplicity": self.jet_multiplicity,
            "champion_mitm_rows": list(self.champion_mitm_rows),
            "hasse_jet_null_rows": list(self.hasse_jet_null_rows),
        }


class MultiSplitBiRadixMitmEngine:
    """Audit simultaneous `m >= 3` interior `r_3 = x_{t_j} = r_2` locks & `s >= 4` Hasse jets."""

    CHAMPION_CASES: Tuple[Tuple[str, int, int, int, int], ...] = (
        ("3x+1@27", 3, 1, 27, 56),
        ("3x+1@703", 3, 1, 703, 80),
        ("3x+1@10087", 3, 1, 10087, 104),
        ("3x+1@35655", 3, 1, 35655, 132),
        ("3x+1@270271", 3, 1, 270271, 160),
    )

    @classmethod
    def evaluate(cls, cfg: BabyCMultiSplitConfig) -> BabyCMultiSplitReport:
        m_cuts = max(3, int(cfg.num_interior_cuts))
        n_blocks = m_cuts + 1

        # 1. Simultaneous m-cut interior MITM lock & inter-cut bridge verification on champions.
        def _audit_champ(
            spec: Tuple[str, int, int, int, int]
        ) -> Tuple[int, int, Dict[str, object]]:
            label, a_v, c_v, x0, h_len = spec
            orb = ShortcutMap(a_v, c_v).orbit(x0, h_len)
            bits = RunPairChainExtractor.orbit_parity_bits(orb)
            states = orb.states
            cut_pts = tuple(map(lambda j: (j * h_len) // n_blocks, range(1, n_blocks)))

            def _check_cut(t_cut: int) -> Tuple[int, int]:
                m_past = sum(bits[:t_cut])
                m_fut = sum(bits[t_cut:])
                l_fut = h_len - t_cut
                c_past = c_v * _word_c_bits(bits[:t_cut], a_val=a_v)
                c_fut = c_v * _word_c_bits(bits[t_cut:], a_val=a_v)
                mod3 = a_v ** m_past
                mod2 = 1 << l_fut
                r3 = ((pow(2, -t_cut, mod3) * c_past) % mod3) if m_past > 0 else 0
                r2 = (-pow(a_v, -m_fut, mod2) * c_fut) % mod2
                xt = states[t_cut]
                cong_viol = 0 if ((xt % mod3 == r3) and (xt % mod2 == r2)) else 1
                in_box = 1 if (0 <= xt < min(mod3, mod2)) else 0
                box_viol = 0 if (in_box == 0 or (r3 == xt and r2 == xt)) else 1
                return (cong_viol + box_viol, in_box)

            cut_checks = tuple(map(_check_cut, cut_pts))
            lock_v = sum(map(lambda p: p[0], cut_checks))
            locked_cuts = sum(map(lambda p: p[1], cut_checks))

            # Inter-cut Diophantine bridge equations across interior segments [t_j, t_{j+1}):
            boundaries = (0,) + cut_pts + (h_len,)

            def _bridge_viol(b_idx: int) -> int:
                t_lo = boundaries[b_idx]
                t_hi = boundaries[b_idx + 1]
                seg = bits[t_lo:t_hi]
                ell = t_hi - t_lo
                d_ones = sum(seg)
                lhs = (1 << ell) * states[t_hi] - (a_v ** d_ones) * states[t_lo]
                rhs = c_v * _word_c_bits(seg, a_val=a_v)
                return 0 if lhs == rhs else 1

            bridge_v = sum(map(_bridge_viol, range(n_blocks)))
            return (
                bridge_v,
                lock_v,
                {
                    "label": label,
                    "horizon": h_len,
                    "interior_cuts": cut_pts,
                    "exact_integer_locked_cuts": locked_cuts,
                    "total_cuts": m_cuts,
                    "bridge_viols": bridge_v,
                },
            )

        champ_evals = tuple(map(_audit_champ, cls.CHAMPION_CASES))
        tot_bridge_v = sum(map(lambda r: r[0], champ_evals))
        tot_lock_v = sum(map(lambda r: r[1], champ_evals))

        # 2. Growing-multiplicity (`s >= 4`) Hasse-Schmidt jet rank-valuation vs NullControlComparator.
        monos = PolynomialJetEngine.monomial_exponents(n_vars=3, max_deg=cfg.jet_max_degree)
        comparator = NullControlComparator(seed=cfg.seed)

        def _jet_horizon_row(l_val: int) -> Dict[str, object]:
            z_tree = tuple(
                sorted(map(lambda node: int(node[0]), exact_ballot_address_tree(l_val, 3, 1)))
            )
            ctrls = comparator.build_controls(l_val, z_plus_one=z_tree)
            t_mid = l_val >> 1

            def _profile_set(z_seq: Sequence[int], c_v: int) -> Dict[str, object]:
                sm = ShortcutMap(3, c_v)
                pick = tuple(z_seq[: min(4, len(z_seq))])

                def _pt_dir(z0: int) -> Tuple[Tuple[int, int, int], Tuple[int, int, int]]:
                    orb = sm.orbit(z0, l_val)
                    st = orb.states
                    pt = (z0 + c_v, st[t_mid] + c_v, st[l_val] + c_v)
                    dv = (1, 3 if (st[t_mid] & 1) else 1, 3)
                    return (pt, dv)

                mat = PolynomialJetEngine.build_jet_matrix(
                    tuple(map(_pt_dir, pick)),
                    monos,
                    jet_multiplicity=max(4, cfg.jet_multiplicity),
                )
                return PolynomialJetEngine.rank_and_valuation_profile(mat, len(monos))

            p_pos = _profile_set(ctrls["z_plus_1"], 1)
            p_neg = _profile_set(ctrls["z_minus_1_reflected"], -1)
            p_rnd = _profile_set(ctrls["random_odd_matched"], 1)
            return {
                "L": l_val,
                "n_cols": len(monos),
                "jet_s": max(4, cfg.jet_multiplicity),
                "pos_rk_qq": p_pos["rank_qq"],
                "neg_rk_qq": p_neg["rank_qq"],
                "rnd_rk_qq": p_rnd["rank_qq"],
                "pos_rk_f2": p_pos["rank_f2"],
                "rnd_rk_f2": p_rnd["rank_f2"],
                "pos_minor_v2": p_pos["minor_v2"],
                "rnd_minor_v2": p_rnd["minor_v2"],
            }

        jet_rows = tuple(map(_jet_horizon_row, cfg.jet_horizons))
        return BabyCMultiSplitReport(
            _exact_viols=tot_bridge_v + tot_lock_v,
            mitm_bridge_viols=tot_bridge_v,
            mitm_lock_viols=tot_lock_v,
            num_interior_cuts=m_cuts,
            jet_multiplicity=max(4, cfg.jet_multiplicity),
            champion_mitm_rows=tuple(map(lambda r: r[2], champ_evals)),
            hasse_jet_null_rows=jet_rows,
        )


class BabyCMultiSplitProbe(BabyProblemProbe):
    """Post-#598 Baby Problem C OOP probe targeting `m >= 3` MITM locks & `s >= 4` Hasse jets."""

    @property
    def name(self) -> str:
        return "baby_c_multisplit_probe"

    @property
    def baby_code(self) -> str:
        return "C"

    @property
    def baseline_value(self) -> float:
        return 0.0

    def default_config(self) -> BabyCMultiSplitConfig:
        return BabyCMultiSplitConfig()

    def execute_engine(self, cfg: WorkbenchConfig) -> BabyCMultiSplitReport:
        eff_cfg = (
            cfg
            if isinstance(cfg, BabyCMultiSplitConfig)
            else BabyCMultiSplitConfig(seed=cfg.seed)
        )
        return MultiSplitBiRadixMitmEngine.evaluate(eff_cfg)


@dataclass(frozen=True)
class BabyCMultiSplitAnalyzer(WorkbenchAnalyzer):
    """Immutable `*Analyzer` facade for post-#598 Baby Problem C."""

    config: BabyCMultiSplitConfig = BabyCMultiSplitConfig()

    def as_probe(self) -> BabyCMultiSplitProbe:
        return BabyCMultiSplitProbe()

    def analyze(self) -> BabyCMultiSplitReport:
        return MultiSplitBiRadixMitmEngine.evaluate(self.config)


__all__ = [
    "BabyAShortRunAnalyzer",
    "BabyAShortRunConfig",
    "BabyAShortRunProbe",
    "BabyAShortRunReport",
    "BabyBOffBackboneAnalyzer",
    "BabyBOffBackboneConfig",
    "BabyBOffBackboneProbe",
    "BabyBOffBackboneReport",
    "BabyCMultiSplitAnalyzer",
    "BabyCMultiSplitConfig",
    "BabyCMultiSplitProbe",
    "BabyCMultiSplitReport",
    "CollectiveShortRunEngine",
    "MultiSplitBiRadixMitmEngine",
    "SignedOffBackboneHaloEngine",
]

# APAF Bioinformatics | post598_baby_frontier.py | Approved | 2026-12-20
