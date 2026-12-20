"""Reusable Wall 1 Front A ordered {2,3}-unit carry-chain and Front C bi-radix tube rigidity engine."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, chain, groupby
import math
from typing import Dict, Optional, Sequence, Tuple

from .domain_base import word_c_from_bits as _word_c_from_bits
from .grid2d import LOG2_3, v2, v3
from .math_primitives import Base3BitOps
from .models import ShortcutMap
from .orbit_census import best_2_3_convergent_chords
from .wu_target_sieve import polynomial_tube_profile, strict_ballot_depth


def _pearson_corr(xs: Sequence[float], ys: Sequence[float]) -> float:
    n_pts = min(len(xs), len(ys))
    if n_pts < 2:
        return 0.0
    mx = sum(xs[:n_pts]) / float(n_pts)
    my = sum(ys[:n_pts]) / float(n_pts)
    pairs = tuple(zip(xs[:n_pts], ys[:n_pts]))
    num = sum(map(lambda p: (p[0] - mx) * (p[1] - my), pairs))
    vx = sum(map(lambda p: (p[0] - mx) ** 2, pairs))
    vy = sum(map(lambda p: (p[1] - my) ** 2, pairs))
    den = math.sqrt(vx * vy)
    return (num / den) if den > 1e-15 else 0.0


def _base3_carry_count(a_val: int, x_val: int, c_val: int) -> int:
    """Compute base-3 addition carries `(s_3(a*x) + s_3(c) - s_3(a*x + c)) // 2` for `c > 0`."""
    if c_val <= 0 or x_val <= 0:
        return 0
    s_ax = Base3BitOps.sum_digits_base3(a_val * x_val)
    s_c = Base3BitOps.sum_digits_base3(c_val)
    s_sum = Base3BitOps.sum_digits_base3(a_val * x_val + c_val)
    return max(0, (s_ax + s_c - s_sum) // 2)


def _base2_carry_count(a_val: int, x_val: int, c_val: int) -> int:
    """Compute base-2 addition carries `s_2(a*x) + s_2(c) - s_2(a*x + c)` for `c > 0`."""
    if c_val <= 0 or x_val <= 0:
        return 0
    return max(
        0,
        Base3BitOps.pop2(a_val * x_val) + Base3BitOps.pop2(c_val) - Base3BitOps.pop2(a_val * x_val + c_val),
    )


def _extract_runs(bits: Tuple[int, ...]) -> Tuple[Tuple[int, int, int], ...]:
    """Return contiguous runs `(bit_val, start_idx, length)` via `itertools.groupby`."""
    groups = tuple(map(lambda kg: (kg[0], len(tuple(kg[1]))), groupby(bits)))
    starts = tuple(accumulate(map(lambda g: g[1], groups), initial=0))[:-1]
    return tuple(map(lambda pair: (pair[1][0], pair[0], pair[1][1]), zip(starts, groups)))


def _extract_zero_run_blocks(
    bits: Tuple[int, ...],
    m_prefix: Tuple[int, ...],
    states: Tuple[int, ...],
    a_val: int,
    m_total: int,
) -> Tuple["RunPairBlock", ...]:
    """Build exact `RunPairBlock` entries for every zero-run `[a_j, b_j)` inside `bits`."""
    runs = _extract_runs(bits)
    zero_runs = tuple(filter(lambda r: r[0] == 0, runs))

    def _to_block(pair: Tuple[int, Tuple[int, int, int]]) -> RunPairBlock:
        j_idx, (_bv, a_start, r_zeros) = pair
        b_end = a_start + r_zeros
        m_at_a = m_prefix[a_start]
        if j_idx == 0:
            u_ones = m_at_a
        else:
            prev_b = zero_runs[j_idx - 1][1] + zero_runs[j_idx - 1][2]
            u_ones = m_at_a - m_prefix[prev_b]
        x_at_a = states[a_start]
        q_odd = x_at_a >> v2(x_at_a) if x_at_a > 0 else 0
        term = (a_val ** (m_total - m_at_a)) * ((1 << b_end) - (1 << a_start))
        return RunPairBlock(
            idx=j_idx,
            a_start=a_start,
            b_end=b_end,
            u_ones=u_ones,
            r_zeros=r_zeros,
            m_at_a=m_at_a,
            q_odd=q_odd,
            term_coeff=term,
        )

    return tuple(map(_to_block, enumerate(zero_runs)))


@dataclass(frozen=True)
class RunPairBlock:
    """Single zero-run summand `a^(m_L - m_{a_j}) * (2^{b_j} - 2^{a_j})` in the `#594` {2,3}-unit equation."""

    idx: int
    a_start: int
    b_end: int
    u_ones: int
    r_zeros: int
    m_at_a: int
    q_odd: int
    term_coeff: int


@dataclass(frozen=True)
class OrderedSUnitEquation:
    """Exact universal `(a - 2)` ordered `{2, a}`-unit decomposition of an orbit prefix."""

    x0: int
    a_val: int
    c_val: int
    horizon: int
    y_end: int
    m_total: int
    lhs_diff: int
    rhs_sum: int
    exact_holds: bool
    blocks: Tuple[RunPairBlock, ...]
    prefix_partial_v2: Tuple[int, ...]
    prefix_partial_v3: Tuple[int, ...]
    carry_lengths_base2: Tuple[int, ...]
    carry_lengths_base3: Tuple[int, ...]
    ur_lag1_corr: float
    tube_max_norm: float

    @property
    def num_zero_runs(self) -> int:
        return len(self.blocks)

    @property
    def num_unit_terms(self) -> int:
        return 2 * len(self.blocks) + 2

    def to_summary_dict(self) -> Dict[str, object]:
        """Return compact JSON-serialisable summary without gigantic arbitrary-precision terms."""
        u_vals = tuple(map(lambda b: b.u_ones, self.blocks))
        r_vals = tuple(map(lambda b: b.r_zeros, self.blocks))
        nz_k3 = sum(map(lambda k: 1 if k > 0 else 0, self.carry_lengths_base3))
        n_odd = max(1, len(self.carry_lengths_base3))
        return {
            "x0": self.x0,
            "a": self.a_val,
            "c": self.c_val,
            "horizon": self.horizon,
            "m_total": self.m_total,
            "k_runs": self.num_zero_runs,
            "k_over_l": round(float(self.num_zero_runs) / float(max(1, self.horizon)), 5),
            "n_unit_terms": self.num_unit_terms,
            "exact_holds": self.exact_holds,
            "u_max": max(u_vals) if u_vals else 0,
            "r_max": max(r_vals) if r_vals else 0,
            "mean_prefix_v2": round(sum(self.prefix_partial_v2) / float(max(1, len(self.prefix_partial_v2))), 3),
            "mean_prefix_v3": round(sum(self.prefix_partial_v3) / float(max(1, len(self.prefix_partial_v3))), 3),
            "mean_carry2": round(sum(self.carry_lengths_base2) / float(max(1, len(self.carry_lengths_base2))), 4),
            "mean_carry3": round(sum(self.carry_lengths_base3) / float(n_odd), 4),
            "k3_nonzero_frac": round(float(nz_k3) / float(n_odd), 5),
            "ur_lag1_corr": round(self.ur_lag1_corr, 5),
            "tube_max_norm": round(self.tube_max_norm, 5),
        }


def decompose_ordered_sunit(
    x0: int,
    horizon: int,
    a_val: int = 3,
    c_val: int = 1,
) -> OrderedSUnitEquation:
    """Decompose `(x_0, a, c, L)` into the exact universal `(a - 2)` ordered `{2, a}`-unit equation.

    Identity (holds for every odd `a >= 3`, every odd `c`, every integer `x_0`, every `L >= 0`):
        2^L ((a - 2) y_L + c) - a^{m_L} ((a - 2) x_0 + c)
          = c * sum_{j=1}^k a^{m_L - m_{a_j}} (2^{b_j} - 2^{a_j}).
    """
    eff_l = max(1, horizon)
    orb = ShortcutMap(a_val, c_val).orbit(x0, eff_l)
    bits = orb.word.as_tuple
    states = orb.states
    y_end = states[-1]
    m_prefix = tuple(accumulate(bits, initial=0))
    m_total = m_prefix[-1]
    factor = a_val - 2
    lhs_diff = (1 << eff_l) * (factor * y_end + c_val) - (a_val ** m_total) * (factor * x0 + c_val)
    blocks = _extract_zero_run_blocks(bits, m_prefix, states, a_val, m_total)
    rhs_sum = c_val * sum(map(lambda b: b.term_coeff, blocks))
    exact_holds = lhs_diff == rhs_sum

    # Prefix partial sums S_j = sum_{i <= j} term_i and their exact (v_2, v_3) valuations.
    partials = tuple(accumulate(map(lambda b: b.term_coeff, blocks)))
    pv2 = tuple(map(lambda s_v: v2(s_v) if s_v > 0 else 0, partials))
    pv3 = tuple(map(lambda s_v: v3(s_v) if s_v > 0 else 0, partials))

    # Base-2 and base-3 carry counts along odd steps.
    odd_states = tuple(
        map(lambda pair: pair[1], filter(lambda pair: pair[0] == 1, zip(bits, states[:-1])))
    )
    carries2 = tuple(map(lambda xv: _base2_carry_count(a_val, xv, c_val), odd_states))
    carries3 = tuple(map(lambda xv: _base3_carry_count(a_val, xv, c_val), odd_states))

    # Lag-1 correlation between consecutive run-pair lengths (u_j, r_j).
    u_floats = tuple(map(lambda b: float(b.u_ones), blocks))
    r_floats = tuple(map(lambda b: float(b.r_zeros), blocks))
    lag1 = _pearson_corr(u_floats[:-1], r_floats[1:]) if len(blocks) >= 3 else 0.0

    tube = polynomial_tube_profile(x0, a_val=a_val, c_val=c_val, horizon=eff_l)
    return OrderedSUnitEquation(
        x0=x0,
        a_val=a_val,
        c_val=c_val,
        horizon=eff_l,
        y_end=y_end,
        m_total=m_total,
        lhs_diff=lhs_diff,
        rhs_sum=rhs_sum,
        exact_holds=exact_holds,
        blocks=blocks,
        prefix_partial_v2=pv2,
        prefix_partial_v3=pv3,
        carry_lengths_base2=carries2,
        carry_lengths_base3=carries3,
        ur_lag1_corr=lag1,
        tube_max_norm=float(tube["max_norm_ratio"]),
    )


@dataclass(frozen=True)
class BiRadixTubeRigidityProfile:
    """Front C finite-orbit bi-radix and `log_2(a)` convergent proximity profile inside `#594`'s tube."""

    x0: int
    a_val: int
    c_val: int
    horizon: int
    min_lambda_t: float
    mean_lambda_over_log_y: float
    convergent_hits: int
    mean_s2_over_bits: float
    mean_s3_over_trits: float
    zero_carry_base3_frac: float
    log_y_max_over_log_x0: float

    def to_summary_dict(self) -> Dict[str, object]:
        return {
            "x0": self.x0,
            "a": self.a_val,
            "c": self.c_val,
            "horizon": self.horizon,
            "min_lambda_t": round(self.min_lambda_t, 5),
            "mean_lambda_over_log_y": round(self.mean_lambda_over_log_y, 5),
            "convergent_hits": self.convergent_hits,
            "mean_s2_over_bits": round(self.mean_s2_over_bits, 5),
            "mean_s3_over_trits": round(self.mean_s3_over_trits, 5),
            "zero_carry_base3_frac": round(self.zero_carry_base3_frac, 5),
            "log_y_max_over_log_x0": round(self.log_y_max_over_log_x0, 4),
        }


def compute_biradix_tube_rigidity(
    x0: int,
    horizon: int,
    a_val: int = 3,
    c_val: int = 1,
) -> BiRadixTubeRigidityProfile:
    """Measure Front C linear-form defect, convergent hits, and joint base-2/base-3 digit density."""
    eff_l = max(1, horizon)
    orb = ShortcutMap(a_val, c_val).orbit(x0, eff_l)
    bits = orb.word.as_tuple
    states = orb.states
    m_prefix = tuple(accumulate(bits, initial=0))
    log2_a = math.log2(float(a_val))
    log2_3 = math.log2(3.0)
    conv_dts = frozenset(map(lambda row: row[0], best_2_3_convergent_chords(max_dt=min(120, eff_l), gap_cap=0.12)))

    def _step_stats(t_val: int) -> Tuple[float, float, int, float, float, int]:
        m_t = m_prefix[t_val]
        y_t = max(1, states[t_val])
        lam = float(m_t) * log2_a - float(t_val)
        log_y = math.log2(float(y_t + max(1, abs(c_val))))
        ratio = lam / max(1.0, log_y)
        is_hit = 1 if (a_val == 3 and t_val in conv_dts and abs(lam) <= 0.35) else 0
        nb2 = max(1, y_t.bit_length())
        nb3 = max(1, int(math.floor(math.log2(float(y_t)) / log2_3)) + 1)
        d2 = float(Base3BitOps.pop2(y_t)) / float(nb2)
        d3 = float(Base3BitOps.sum_digits_base3(y_t)) / float(2 * nb3)
        return (lam, ratio, is_hit, d2, d3, y_t)

    rows = tuple(map(_step_stats, range(1, eff_l + 1)))
    odd_states = tuple(
        map(lambda pair: pair[1], filter(lambda pair: pair[0] == 1, zip(bits, states[:-1])))
    )
    k3_vals = tuple(map(lambda xv: _base3_carry_count(a_val, xv, c_val), odd_states))
    zero_k3 = (
        float(sum(map(lambda k: 1 if k == 0 else 0, k3_vals))) / float(len(k3_vals))
        if k3_vals
        else 1.0
    )
    y_max = max(map(lambda r: r[5], rows))
    log_x0 = max(1.0, math.log2(float(max(2, x0))))
    n_r = float(len(rows))
    return BiRadixTubeRigidityProfile(
        x0=x0,
        a_val=a_val,
        c_val=c_val,
        horizon=eff_l,
        min_lambda_t=min(map(lambda r: r[0], rows)),
        mean_lambda_over_log_y=sum(map(lambda r: r[1], rows)) / n_r,
        convergent_hits=sum(map(lambda r: r[2], rows)),
        mean_s2_over_bits=sum(map(lambda r: r[3], rows)) / n_r,
        mean_s3_over_trits=sum(map(lambda r: r[4], rows)) / n_r,
        zero_carry_base3_frac=zero_k3,
        log_y_max_over_log_x0=math.log2(float(max(2, y_max))) / log_x0,
    )


def compare_ordered_sunit_across_foils(
    champions_p1: Sequence[Tuple[int, int]],
    max_horizon: int = 200,
) -> Dict[str, object]:
    """Contrast Front A ordered `{2, a}`-unit and Front C bi-radix metrics across `3x+1` vs. foils."""
    p1_pick = tuple(filter(lambda xd: xd[1] >= 10, champions_p1))[-4:]
    specs: Tuple[Tuple[str, int, int, int, int], ...] = (
        tuple(map(lambda xd: (f"3x+1@{xd[0]}", 3, 1, xd[0], min(xd[1], max_horizon)), p1_pick))
        + (
            ("3x-1@5", 3, -1, 5, min(120, max_horizon)),
            ("3x-1@17", 3, -1, 17, min(120, max_horizon)),
            ("3x+5@123", 3, 5, 123, min(180, max_horizon)),
            ("3x+13@19", 3, 13, 19, min(180, max_horizon)),
            ("5x+1@7", 5, 1, 7, min(100, max_horizon)),
            ("Foil1d@40", 3, (1 << 40) - 1, 1, 40),
            ("Foil3@27+2^60", 3, 1, 27 + (1 << 60), 58),
        )
    )

    def _run_one(item: Tuple[str, int, int, int, int]) -> Tuple[Dict[str, object], int]:
        label, a_val, c_val, x0, h_raw = item
        depth = strict_ballot_depth(x0, a_val, c_val, max(h_raw, 4))
        eff_h = max(1, min(h_raw, depth if depth > 0 else h_raw))
        eq = decompose_ordered_sunit(x0, eff_h, a_val=a_val, c_val=c_val)
        rig = compute_biradix_tube_rigidity(x0, eff_h, a_val=a_val, c_val=c_val)
        row = eq.to_summary_dict()
        row["label"] = label
        row["min_lambda_t"] = round(rig.min_lambda_t, 5)
        row["mean_lam_log_y"] = round(rig.mean_lambda_over_log_y, 5)
        row["conv_hits"] = rig.convergent_hits
        row["s2_dens"] = round(rig.mean_s2_over_bits, 4)
        row["s3_dens"] = round(rig.mean_s3_over_trits, 4)
        row["zero_k3_frac"] = round(rig.zero_carry_base3_frac, 4)
        row["log_y_ratio"] = round(rig.log_y_max_over_log_x0, 3)
        return (row, 0 if eq.exact_holds else 1)

    res = tuple(map(_run_one, specs))
    rows = tuple(map(lambda r: r[0], res))
    exact_viols = sum(map(lambda r: r[1], res))
    return {
        "rows": rows,
        "exact_viols": exact_viols,
        "n_orbits": len(rows),
    }


@dataclass(frozen=True)
class DStepEliminationRecord:
    """Exact `d`-step eliminated ordered `{2, a}`-unit relation between odd quotients `Q_s` and `Q_{s+d}`."""

    start_idx: int
    d_steps: int
    a_val: int
    c_val: int
    e_total: int
    u_total: int
    u_s: int
    q_s: int
    q_sd: int
    lhs_diff: int
    rhs_delta: int
    exact_holds: bool
    log2_q_s: float
    log2_q_sd: float
    theta_s: float
    alt_multiplier: float
    eff_per_step_mult: float
    overdet_margin: float

    def to_summary_dict(self) -> Dict[str, object]:
        return {
            "start_idx": self.start_idx,
            "d_steps": self.d_steps,
            "e_total": self.e_total,
            "u_total": self.u_total,
            "u_s": self.u_s,
            "exact_holds": self.exact_holds,
            "log2_q_s": round(self.log2_q_s, 4),
            "log2_q_sd": round(self.log2_q_sd, 4),
            "theta_s": round(self.theta_s, 4),
            "alt_multiplier": round(self.alt_multiplier, 4),
            "eff_per_step_mult": round(self.eff_per_step_mult, 4),
            "overdet_margin": round(self.overdet_margin, 4),
        }


def eliminate_d_step_run_pairs(
    eq: OrderedSUnitEquation,
    d_steps: int = 2,
) -> Tuple[DStepEliminationRecord, ...]:
    """Eliminate intermediate odd quotients across every contiguous `d`-step run-pair block.

    Exact identity (for every odd `a >= 3`, odd `c`, with `Q_j = ((a - 2) * y_{H_j} + c) / 2^{u_j}`):
        2^{E_{s,d}} * Q_{s+d} - a^{U_{s,d}} * Q_s
          = c * sum_{i=1}^d a^{sum_{t=i}^{d-1} u_{s+t}} * 2^{sum_{t=1}^{i-1} (r_{s+t} + u_{s+t})} * (2^{r_{s+i}} - 1).
    """
    eff_d = max(1, int(d_steps))
    blocks = eq.blocks
    n_blk = len(blocks)
    if n_blk <= eff_d:
        return ()
    states = ShortcutMap(eq.a_val, eq.c_val).iterate(eq.x0, eq.horizon)
    factor = eq.a_val - 2
    log2_a = math.log2(float(eq.a_val))

    def _q_at_block(j_idx: int) -> Tuple[int, int, int]:
        blk = blocks[j_idx]
        h_j = blk.a_start - blk.u_ones
        y_hj = states[h_j]
        num = factor * y_hj + eq.c_val
        q_val = num >> blk.u_ones
        return (h_j, q_val, y_hj)

    valid_starts = tuple(
        filter(
            lambda s_i: blocks[s_i].u_ones >= 1 and blocks[s_i + eff_d].u_ones >= 1,
            range(n_blk - eff_d),
        )
    )

    def _build_one(s_idx: int) -> DStepEliminationRecord:
        u_seq = tuple(map(lambda i: blocks[s_idx + i].u_ones, range(eff_d + 1)))
        r_seq = tuple(map(lambda i: blocks[s_idx + i].r_zeros, range(eff_d)))
        u_total = sum(u_seq[:eff_d])
        e_total = sum(map(lambda i: r_seq[i] + u_seq[i + 1], range(eff_d)))
        h_s, q_s, y_hs = _q_at_block(s_idx)
        h_sd, q_sd, y_hsd = _q_at_block(s_idx + eff_d)
        lhs_diff = ((1 << e_total) * q_sd) - ((eq.a_val ** u_total) * q_s)

        def _delta_term(i_idx: int) -> int:
            exp_a = sum(u_seq[i_idx + 1 : eff_d])
            exp_2 = sum(map(lambda t: r_seq[t] + u_seq[t + 1], range(i_idx)))
            return (eq.a_val ** exp_a) * (1 << exp_2) * ((1 << r_seq[i_idx]) - 1)

        rhs_delta = eq.c_val * sum(map(_delta_term, range(eff_d)))
        exact_ok = (lhs_diff == rhs_delta) and (((factor * y_hs + eq.c_val) & ((1 << u_seq[0]) - 1)) == 0) and (((factor * y_hsd + eq.c_val) & ((1 << u_seq[eff_d]) - 1)) == 0)
        lq_s = math.log2(float(max(1, abs(q_s))))
        lq_sd = math.log2(float(max(1, abs(q_sd))))
        alt_s = max(1.0, math.log2(float(max(2, abs(y_hs) + abs(eq.c_val)))))
        alt_sd = max(1.0, math.log2(float(max(2, abs(y_hsd) + abs(eq.c_val)))))
        theta_s = (float(u_seq[0]) * log2_a) / alt_s
        mult = alt_sd / alt_s
        eff_mult = mult ** (1.0 / float(eff_d))
        return DStepEliminationRecord(
            start_idx=s_idx,
            d_steps=eff_d,
            a_val=eq.a_val,
            c_val=eq.c_val,
            e_total=e_total,
            u_total=u_total,
            u_s=u_seq[0],
            q_s=q_s,
            q_sd=q_sd,
            lhs_diff=lhs_diff,
            rhs_delta=rhs_delta,
            exact_holds=exact_ok,
            log2_q_s=lq_s,
            log2_q_sd=lq_sd,
            theta_s=theta_s,
            alt_multiplier=mult,
            eff_per_step_mult=eff_mult,
            overdet_margin=float(e_total) - (lq_s + lq_sd),
        )

    return tuple(map(_build_one, valid_starts))


@dataclass(frozen=True)
class MultiStepTwoLogShiftRecord:
    """Exact multi-step `2`-adic shift-lock record at an odd-run exit `S_j` spanning `d` post run-pairs."""

    start_idx: int
    post_runs: int
    u_j: int
    t_span: int
    m_post: int
    d_coeff: int
    d_is_odd_nonzero: bool
    exact_holds: bool
    log2_q_j: float
    theta_j: float
    baker_proxy: float


def audit_multistep_two_log_shift(
    x0: int,
    a_val: int = 3,
    c_val: int = 1,
    horizon: int = 80,
    max_post_runs: int = 3,
) -> Dict[str, object]:
    """Audit `2^T (a - 2) y_{S_j + T} = a^{u_j + m'} Q_j - c (a^{m'} - (a - 2) C_T(w'))` across `d = 1..max_post_runs`."""
    eq = decompose_ordered_sunit(x0, horizon, a_val=a_val, c_val=c_val)
    orb = ShortcutMap(a_val, c_val).orbit(x0, eq.horizon)
    bits = orb.word.as_tuple
    states = orb.states
    blocks = eq.blocks
    factor = a_val - 2
    log2_a = math.log2(float(a_val))

    def _for_d(d_post: int) -> Tuple[MultiStepTwoLogShiftRecord, ...]:
        if len(blocks) <= d_post:
            return ()
        starts = tuple(filter(lambda s_i: blocks[s_i].u_ones >= 1, range(len(blocks) - d_post)))

        def _one(s_i: int) -> MultiStepTwoLogShiftRecord:
            blk = blocks[s_i]
            h_j = blk.a_start - blk.u_ones
            s_j = blk.a_start
            t_end = blocks[s_i + d_post].a_start
            t_span = t_end - s_j
            w_sub = bits[s_j:t_end]
            m_post = sum(w_sub)
            c_sub = _word_c_from_bits(w_sub, a_val)
            d_coeff = (a_val ** m_post) - factor * c_sub
            q_j = (factor * states[h_j] + c_val) >> blk.u_ones
            lhs = (1 << t_span) * factor * states[t_end]
            rhs = (a_val ** (blk.u_ones + m_post)) * q_j - c_val * d_coeff
            lq = math.log2(float(max(1, abs(q_j))))
            alt_j = max(1.0, math.log2(float(max(2, abs(states[h_j]) + abs(c_val)))))
            theta_j = (float(blk.u_ones) * log2_a) / alt_j
            denom = (lq + 2.0) * (math.log2(float(blk.u_ones + 2)) ** 2)
            return MultiStepTwoLogShiftRecord(
                start_idx=s_i,
                post_runs=d_post,
                u_j=blk.u_ones,
                t_span=t_span,
                m_post=m_post,
                d_coeff=d_coeff,
                d_is_odd_nonzero=((d_coeff & 1) == 1 and d_coeff != 0),
                exact_holds=(lhs == rhs),
                log2_q_j=lq,
                theta_j=theta_j,
                baker_proxy=float(t_span) / max(1.0, denom),
            )

        return tuple(map(_one, starts))

    all_recs = tuple(chain.from_iterable(map(_for_d, range(1, max(1, max_post_runs) + 1))))
    exact_viols = sum(map(lambda r: 0 if r.exact_holds else 1, all_recs))
    d_viols = sum(map(lambda r: 0 if r.d_is_odd_nonzero else 1, all_recs))
    n_tot = max(1, len(all_recs))
    reg_b_frac = float(sum(map(lambda r: 1 if r.theta_j <= 0.4 else 0, all_recs))) / float(n_tot)
    max_proxy = max(map(lambda r: r.baker_proxy, all_recs)) if all_recs else 0.0
    mean_proxy = sum(map(lambda r: r.baker_proxy, all_recs)) / float(n_tot)
    mean_lq_alt = (
        sum(map(lambda r: r.log2_q_j / max(1.0, r.log2_q_j + float(r.u_j)), all_recs)) / float(n_tot)
    )
    return {
        "x0": x0,
        "a": a_val,
        "c": c_val,
        "horizon": eq.horizon,
        "n_records": len(all_recs),
        "exact_viols": exact_viols,
        "d_odd_nonzero_viols": d_viols,
        "regime_b_theta_le_04_frac": round(reg_b_frac, 4),
        "max_baker_proxy": round(max_proxy, 4),
        "mean_baker_proxy": round(mean_proxy, 4),
        "mean_logq_share": round(mean_lq_alt, 4),
    }


@dataclass(frozen=True)
class OrderedSUnitCarryAnalyzer:
    """Frozen OOP facade for Front A ordered `{2,3}`-unit equations and Front C bi-radix tube rigidity."""

    a_val: int = 3
    c_val: int = 1

    def decompose(self, x0: int, horizon: int) -> OrderedSUnitEquation:
        return decompose_ordered_sunit(x0=x0, horizon=horizon, a_val=self.a_val, c_val=self.c_val)

    def rigidity(self, x0: int, horizon: int) -> BiRadixTubeRigidityProfile:
        return compute_biradix_tube_rigidity(x0=x0, horizon=horizon, a_val=self.a_val, c_val=self.c_val)

    def compare_foils(
        self,
        champions_p1: Sequence[Tuple[int, int]],
        max_horizon: int = 200,
    ) -> Dict[str, object]:
        return compare_ordered_sunit_across_foils(champions_p1=champions_p1, max_horizon=max_horizon)

    def d_step_elimination_profile(
        self,
        x0: int,
        horizon: int,
        d_steps: int = 2,
    ) -> Dict[str, object]:
        eq = self.decompose(x0=x0, horizon=horizon)
        recs = eliminate_d_step_run_pairs(eq, d_steps=d_steps)
        n_r = len(recs)
        exact_viols = sum(map(lambda r: 0 if r.exact_holds else 1, recs))
        return {
            "x0": x0,
            "a": self.a_val,
            "c": self.c_val,
            "horizon": eq.horizon,
            "d_steps": d_steps,
            "n_records": n_r,
            "exact_viols": exact_viols,
            "max_eff_per_step_mult": round(max(map(lambda r: r.eff_per_step_mult, recs)), 4) if n_r else 0.0,
            "mean_eff_per_step_mult": round(sum(map(lambda r: r.eff_per_step_mult, recs)) / float(max(1, n_r)), 4),
            "min_theta_s": round(min(map(lambda r: r.theta_s, recs)), 4) if n_r else 0.0,
            "mean_theta_s": round(sum(map(lambda r: r.theta_s, recs)) / float(max(1, n_r)), 4),
            "min_overdet_margin": round(min(map(lambda r: r.overdet_margin, recs)), 4) if n_r else 0.0,
            "mean_overdet_margin": round(sum(map(lambda r: r.overdet_margin, recs)) / float(max(1, n_r)), 4),
        }

    def multistep_shift_profile(
        self,
        x0: int,
        horizon: int = 80,
        max_post_runs: int = 3,
    ) -> Dict[str, object]:
        return audit_multistep_two_log_shift(
            x0=x0,
            a_val=self.a_val,
            c_val=self.c_val,
            horizon=horizon,
            max_post_runs=max_post_runs,
        )


__all__ = [
    "BiRadixTubeRigidityProfile",
    "DStepEliminationRecord",
    "MultiStepTwoLogShiftRecord",
    "OrderedSUnitCarryAnalyzer",
    "OrderedSUnitEquation",
    "RunPairBlock",
    "audit_multistep_two_log_shift",
    "compare_ordered_sunit_across_foils",
    "compute_biradix_tube_rigidity",
    "decompose_ordered_sunit",
    "eliminate_d_step_run_pairs",
]

# APAF Bioinformatics | ordered_sunit_carry.py | Approved | 2026-12-19
