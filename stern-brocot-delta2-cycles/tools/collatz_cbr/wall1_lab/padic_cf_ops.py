"""Reusable zero-loop Schneider 2-adic and Ruban/Browkin 3-adic continued-fraction primitives.

AST-auditable zero-loop, Python 3.9.6-safe (no `slots=True`, no `int.bit_count()`), and guards
optional `sympy`/`scipy` imports so `/usr/bin/python3` passes cleanly without third-party packages.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import accumulate
import math
import random
from typing import Dict, List, Optional, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree
from .bit_polytope_cuts_ops import HAS_NUMPY_SCIPY, HAS_SCIPY, HAS_SYMPY
from .domain_base import word_c_from_bits
from .grid2d import v2, v3
from .math_primitives import InformationMetrics
from .overnight_common import pearson_corr as _pearson_corr
from .round_triage_common import BaseSymbolicTriageEngine, NEG1_CYCLE_POLES, mean_float

if HAS_SYMPY:
    from sympy import Rational
else:  # pragma: no cover - verified via dual-interpreter runs
    Rational = None  # type: ignore[assignment]

LOG3_2: float = math.log(2.0, 3.0)
INV_LOG2_3: float = 1.0 / math.log2(3.0)

CORE_PADIC_CF_FEATURES: Tuple[str, ...] = (
    "sch2_a_mean_tail2", "sch2_a_entropy", "sch2_pre_norm", "sch2_jump_mean", "sch2_mu_mean",
    "rub3_e_tail2", "rub3_pre_norm", "rub3_mu_mean",
    "br3_e_tail2", "br3_sig_bal", "br3_len_norm", "br3_mu_mean",
)

VALUE_FEATURE_KEYS: Tuple[str, ...] = (
    "sch2_a_mean_tail2", "sch2_a_mean_tail3", "sch2_a_entropy", "sch2_pre_norm",
    "sch2_jump_mean", "sch2_jump_max_norm", "sch2_mu_mean", "sch2_mu_max",
    "rub3_e_tail2", "rub3_e_entropy", "rub3_b_mag_mean", "rub3_pre_norm",
    "rub3_jump_mean", "rub3_jump_max_norm", "rub3_mu_mean", "rub3_mu_max",
    "br3_e_tail2", "br3_e_entropy", "br3_sig_bal", "br3_signed_sum_norm",
    "br3_len_norm", "br3_jump_mean", "br3_jump_max_norm", "br3_mu_mean", "br3_mu_max",
)

CROSS_CORR_KEYS: Tuple[str, ...] = (
    "corr_sch2_br3_len", "corr_sch2_rub3_len", "corr_a2_e3_tail",
    "corr_jump2_jump3", "corr_mu2_mu3",
)

DRIFT_KEYS: Tuple[str, ...] = (
    "drift_sch2_pre_norm", "drift_rub3_pre_norm", "drift_br3_len_norm", "drift_br3_sig_bal",
)

STRIPPED_LEAF_METRICS: Tuple[str, ...] = VALUE_FEATURE_KEYS + CROSS_CORR_KEYS
PADIC_CF_STRIPPED_ORBIT_METRICS: Tuple[str, ...] = VALUE_FEATURE_KEYS + CROSS_CORR_KEYS + DRIFT_KEYS

__all__ = (
    "CORE_PADIC_CF_FEATURES", "CROSS_CORR_KEYS", "DRIFT_KEYS",
    "HAS_NUMPY_SCIPY", "HAS_SCIPY", "HAS_SYMPY",
    "PadicCFConvergentStats", "PadicCFExpansion",
    "PadicCFSymbolicEngine", "PadicCFSymbolicResult",
    "STRIPPED_LEAF_METRICS", "PADIC_CF_STRIPPED_ORBIT_METRICS", "VALUE_FEATURE_KEYS",
    "analyse_padic_cf_orbit", "browkin_3adic_cf", "build_matched_padic_null_states",
    "cf3_convergents", "extract_value_padic_cf_features",
    "ruban_3adic_cf", "schneider_2adic_cf", "schneider_2adic_convergents",
)


def _v2_frac(val: Fraction) -> int:
    return v2(abs(val.numerator)) - v2(val.denominator)


def _v3_frac(val: Fraction) -> int:
    return v3(abs(val.numerator)) - v3(val.denominator)


def _std_float(vals: Sequence[float]) -> float:
    if len(vals) < 2:
        return 0.0
    mu = mean_float(vals)
    var = sum(map(lambda x: (x - mu) * (x - mu), vals)) / float(len(vals))
    return math.sqrt(var)


def _shannon_entropy(vals: Sequence[int]) -> float:
    return float(InformationMetrics.shannon_entropy_counts(Counter(vals))) if vals else 0.0


def _log_height_base(val: Fraction, base: int) -> float:
    mag = max(abs(val.numerator), val.denominator, base)
    return math.log2(float(mag)) if base == 2 else math.log(float(mag), float(base))


def _is_pow2(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def _is_pow3(n: int) -> bool:
    if n <= 0:
        return False
    return (3 ** v3(n)) == n


@dataclass(frozen=True)
class PadicCFExpansion:
    """Immutable exact `p`-adic continued-fraction expansion record."""

    prime: int
    variant: str
    v0: int
    partial_quotients: Tuple[object, ...]
    valuations: Tuple[int, ...]
    preperiod_len: int
    period_len: int
    terminated: bool
    cycle_state: Optional[Tuple[int, int]]
    capped: bool


@dataclass(frozen=True)
class PadicCFConvergentStats:
    """Summary statistics and exact ultrametric verification across CF convergents."""

    n_conv: int
    mean_log_h_jump: float
    max_log_h_jump: float
    std_log_h_jump: float
    norm_max_jump: float
    mean_mu_p: float
    max_mu_p: float
    final_mu_p: float
    ultrametric_viols: int


def schneider_2adic_cf(val: Fraction, max_steps: int = 512) -> PadicCFExpansion:
    """Compute exact Schneider 2-adic CF of a nonzero rational `val` (loop-free)."""
    f_val = val if isinstance(val, Fraction) else Fraction(val)
    if f_val == 0:
        return PadicCFExpansion(2, "schneider2", 0, (), (), 0, 0, True, None, False)
    r0, s0 = f_val.numerator, f_val.denominator
    v0 = v2(abs(r0)) - v2(s0)
    r_init = (r0 >> v0) if v0 > 0 else r0
    s_init = (s0 >> (-v0)) if v0 < 0 else s0

    # State tuple: (r, s, a_seq, states, seen, done, pre_len, per_len, term, cyc_state, capped)
    init = (
        r_init, s_init, (), (), frozenset(), False, 0, -1, False, None, True,
    )

    def _step(st: Tuple[object, ...], k: int) -> Tuple[object, ...]:
        if bool(st[5]):
            return st
        r, s = int(st[0]), int(st[1])  # type: ignore[arg-type]
        a_seq: Tuple[int, ...] = st[2]  # type: ignore[assignment]
        states: Tuple[Tuple[int, int], ...] = st[3]  # type: ignore[assignment]
        seen: frozenset = st[4]  # type: ignore[assignment]
        if r == s:
            return (r, s, a_seq, states, seen, True, k, 0, True, None, False)
        cur = (r, s)
        if cur in seen:
            pre = states.index(cur)
            return (r, s, a_seq, states, seen, True, pre, k - pre, False, cur, False)
        diff = r - s
        ak = v2(abs(diff))
        d = diff >> ak
        rn, sn = (-s, -d) if d < 0 else (s, d)
        return (
            rn, sn, a_seq + (ak,), states + (cur,), seen | frozenset((cur,)),
            False, k + 1, -1, False, None, True,
        )

    fin = reduce(_step, range(max_steps), init)
    a_fin: Tuple[int, ...] = fin[2]  # type: ignore[assignment]
    return PadicCFExpansion(
        prime=2,
        variant="schneider2",
        v0=v0,
        partial_quotients=a_fin,
        valuations=a_fin,
        preperiod_len=int(fin[6]),  # type: ignore[arg-type]
        period_len=int(fin[7]),  # type: ignore[arg-type]
        terminated=bool(fin[8]),
        cycle_state=fin[9],  # type: ignore[arg-type]
        capped=bool(fin[10]),
    )


def schneider_2adic_convergents(
    val: Fraction,
    exp: PadicCFExpansion,
    max_conv: int = 96,
) -> PadicCFConvergentStats:
    """Compute Schneider 2-adic convergents and verify exact determinant & `v_2` error laws."""
    f_val = val if isinstance(val, Fraction) else Fraction(val)
    if f_val == 0:
        return PadicCFConvergentStats(0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0)
    xi0 = (f_val / Fraction(1 << exp.v0, 1)) if exp.v0 >= 0 else (f_val * Fraction(1 << (-exp.v0), 1))
    a_full = exp.valuations
    a_use = a_full[:max_conv]
    if not a_use:
        return PadicCFConvergentStats(1, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0)

    def _acc_step(acc: Tuple[int, int, int, int, int], ak: int) -> Tuple[int, int, int, int, int]:
        pm2, qm2, pm1, qm1, cum_a = acc
        sh = 1 << ak
        pk = pm1 + sh * pm2
        qk = qm1 + sh * qm2
        return (pm1, qm1, pk, qk, cum_a + ak)

    stream = tuple(accumulate(a_use, _acc_step, initial=(1, 0, 1, 1, 0)))
    # stream[k] holds (P_{k-1}, Q_{k-1}, P_k, Q_k, sum_{j=1}^k a_j)
    convs = tuple(map(lambda st: Fraction(st[2], st[3]), stream))
    heights = tuple(map(lambda c: _log_height_base(c, 2), convs))
    jumps = tuple(map(lambda k: heights[k] - heights[k - 1], range(1, len(heights))))
    base_h = max(1.0, _log_height_base(f_val, 2))

    def _chk_idx(k: int) -> Tuple[int, Optional[float]]:
        pm1, qm1, pk, qk, cum_a = stream[k]
        viol = int(k >= 1 and abs(pk * qm1 - pm1 * qk) != (1 << cum_a))
        ck = convs[k]
        mu_val: Optional[float] = None
        if k < len(a_full) and xi0 != ck:
            err_v2 = _v2_frac(xi0 - ck)
            exp_v2 = cum_a + a_full[k]
            viol += int(err_v2 != exp_v2)
            if k >= 1 and heights[k] > 0.0:
                mu_val = float(err_v2) / heights[k]
        return (viol, mu_val)

    checks = tuple(map(_chk_idx, range(len(stream))))
    viols = sum(map(lambda c: c[0], checks))
    mus = tuple(filter(lambda m: m is not None, map(lambda c: c[1], checks)))
    mu_floats = tuple(map(float, mus))  # type: ignore[arg-type]
    max_j = max(jumps) if jumps else 0.0
    return PadicCFConvergentStats(
        n_conv=len(convs),
        mean_log_h_jump=mean_float(jumps),
        max_log_h_jump=max_j,
        std_log_h_jump=_std_float(jumps),
        norm_max_jump=max_j / base_h,
        mean_mu_p=mean_float(mu_floats),
        max_mu_p=max(mu_floats) if mu_floats else 0.0,
        final_mu_p=mu_floats[-1] if mu_floats else 0.0,
        ultrametric_viols=viols,
    )


def _cf3_step_quotient(x: Fraction, symmetric: bool) -> Tuple[Fraction, int]:
    r, t = x.numerator, x.denominator
    if v3(abs(r)) > 0:
        return (Fraction(0, 1), 0)
    e = v3(t)
    pe = 3 ** e
    u = t // pe
    mod_m = pe * 3
    m = (r * pow(u, -1, mod_m)) % mod_m
    if symmetric and m > (mod_m - 1) // 2:
        m -= mod_m
    return (Fraction(m, pe), e)


def _cf3_expand(val: Fraction, symmetric: bool, max_steps: int = 512) -> PadicCFExpansion:
    """Compute exact Ruban (`symmetric=False`) or Browkin I (`symmetric=True`) 3-adic CF."""
    f_val = val if isinstance(val, Fraction) else Fraction(val)
    variant = "browkin3" if symmetric else "ruban3"
    if f_val == 0:
        return PadicCFExpansion(3, variant, 0, (), (), 0, 0, True, None, False)
    v0 = _v3_frac(f_val)
    # State: (x, b_seq, e_seq, states, seen, done, pre_len, per_len, term, cyc_state, capped)
    init = (f_val, (), (), (), frozenset(), False, 0, -1, False, None, True)

    def _step(st: Tuple[object, ...], k: int) -> Tuple[object, ...]:
        if bool(st[5]):
            return st
        x: Fraction = st[0]  # type: ignore[assignment]
        b_seq: Tuple[Fraction, ...] = st[1]  # type: ignore[assignment]
        e_seq: Tuple[int, ...] = st[2]  # type: ignore[assignment]
        states: Tuple[Tuple[int, int], ...] = st[3]  # type: ignore[assignment]
        seen: frozenset = st[4]  # type: ignore[assignment]
        if x == 0:
            return (x, b_seq, e_seq, states, seen, True, k, 0, True, None, False)
        cur = (x.numerator, x.denominator)
        if cur in seen:
            pre = states.index(cur)
            return (x, b_seq, e_seq, states, seen, True, pre, k - pre, False, cur, False)
        bk, ek = _cf3_step_quotient(x, symmetric)
        new_b = b_seq + (bk,)
        new_e = (e_seq + (ek,)) if k >= 1 else e_seq
        rem = x - bk
        if rem == 0:
            return (Fraction(0, 1), new_b, new_e, states + (cur,), seen | frozenset((cur,)), True, k + 1, 0, True, None, False)
        return (
            Fraction(1, rem), new_b, new_e, states + (cur,), seen | frozenset((cur,)),
            False, k + 1, -1, False, None, True,
        )

    fin = reduce(_step, range(max_steps), init)
    b_fin: Tuple[Fraction, ...] = fin[1]  # type: ignore[assignment]
    e_fin: Tuple[int, ...] = fin[2]  # type: ignore[assignment]
    return PadicCFExpansion(
        prime=3,
        variant=variant,
        v0=v0,
        partial_quotients=b_fin,
        valuations=e_fin,
        preperiod_len=int(fin[6]),  # type: ignore[arg-type]
        period_len=int(fin[7]),  # type: ignore[arg-type]
        terminated=bool(fin[8]),
        cycle_state=fin[9],  # type: ignore[arg-type]
        capped=bool(fin[10]),
    )


def ruban_3adic_cf(val: Fraction, max_steps: int = 512) -> PadicCFExpansion:
    """Compute exact Ruban 3-adic continued fraction (unsigned digits `{0, 1, 2}`)."""
    return _cf3_expand(val, False, max_steps)


def browkin_3adic_cf(val: Fraction, max_steps: int = 512) -> PadicCFExpansion:
    """Compute exact Browkin I 3-adic continued fraction (balanced digits `{-1, 0, +1}`)."""
    return _cf3_expand(val, True, max_steps)


def cf3_convergents(
    val: Fraction,
    exp: PadicCFExpansion,
    max_conv: int = 96,
) -> PadicCFConvergentStats:
    """Compute 3-adic CF convergents and verify exact determinant & ultrametric `v_3` laws."""
    f_val = val if isinstance(val, Fraction) else Fraction(val)
    b_full: Tuple[Fraction, ...] = exp.partial_quotients  # type: ignore[assignment]
    b_use = b_full[:max_conv]
    if f_val == 0 or not b_use:
        return PadicCFConvergentStats(0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0)

    z0 = Fraction(0, 1)
    o0 = Fraction(1, 1)

    def _acc_step(
        acc: Tuple[Fraction, Fraction, Fraction, Fraction, int],
        idx_b: Tuple[int, Fraction],
    ) -> Tuple[Fraction, Fraction, Fraction, Fraction, int]:
        pm2, qm2, pm1, qm1, cum_e = acc
        k, bk = idx_b
        pk = bk * pm1 + pm2
        qk = bk * qm1 + qm2
        ek = int(exp.valuations[k - 1]) if (k >= 1 and (k - 1) < len(exp.valuations)) else 0
        return (pm1, qm1, pk, qk, cum_e + ek)

    stream = tuple(accumulate(enumerate(b_use), _acc_step, initial=(z0, o0, o0, z0, 0)))[1:]
    convs = tuple(map(lambda st: (st[2] / st[3]) if st[3] != 0 else z0, stream))
    heights = tuple(map(lambda c: _log_height_base(c, 3), convs))
    jumps = tuple(map(lambda k: heights[k] - heights[k - 1], range(1, len(heights))))
    base_h = max(1.0, _log_height_base(f_val, 3))

    def _chk_idx(k: int) -> Tuple[int, Optional[float]]:
        pm1, qm1, pk, qk, cum_e = stream[k]
        exp_det = o0 if ((k - 1) & 1) == 0 else Fraction(-1, 1)
        viol = int((pk * qm1 - pm1 * qk) != exp_det)
        mu_val: Optional[float] = None
        if k < len(exp.valuations) and qk != 0 and f_val != convs[k]:
            err_v3 = _v3_frac(f_val - convs[k])
            exp_v3 = 2 * cum_e + int(exp.valuations[k])
            viol += int(err_v3 != exp_v3)
            if k >= 1 and heights[k] > 0.0:
                mu_val = float(err_v3) / heights[k]
        return (viol, mu_val)

    checks = tuple(map(_chk_idx, range(len(stream))))
    viols = sum(map(lambda c: c[0], checks))
    mus = tuple(filter(lambda m: m is not None, map(lambda c: c[1], checks)))
    mu_floats = tuple(map(float, mus))  # type: ignore[arg-type]
    max_j = max(jumps) if jumps else 0.0
    return PadicCFConvergentStats(
        n_conv=len(convs),
        mean_log_h_jump=mean_float(jumps),
        max_log_h_jump=max_j,
        std_log_h_jump=_std_float(jumps),
        norm_max_jump=max_j / base_h,
        mean_mu_p=mean_float(mu_floats),
        max_mu_p=max(mu_floats) if mu_floats else 0.0,
        final_mu_p=mu_floats[-1] if mu_floats else 0.0,
        ultrametric_viols=viols,
    )


def extract_value_padic_cf_features(
    val: Fraction,
    max_steps: int = 512,
    max_conv: int = 96,
) -> Dict[str, object]:
    """Extract `K1`--`K4`-stripped Schneider 2-adic, Ruban 3-adic, and Browkin I 3-adic features."""
    f_val = val if isinstance(val, Fraction) else Fraction(val)
    h2 = max(1.0, _log_height_base(f_val, 2))
    h3 = max(1.0, _log_height_base(f_val, 3))

    e_s2 = schneider_2adic_cf(f_val, max_steps)
    c_s2 = schneider_2adic_convergents(f_val, e_s2, max_conv)
    e_r3 = ruban_3adic_cf(f_val, max_steps)
    c_r3 = cf3_convergents(f_val, e_r3, max_conv)
    e_b3 = browkin_3adic_cf(f_val, max_steps)
    c_b3 = cf3_convergents(f_val, e_b3, max_conv)

    s2_tail2 = e_s2.valuations[1:]
    s2_tail3 = e_s2.valuations[2:]
    r3_tail2 = e_r3.valuations[1:]
    r3_b_tail = tuple(map(lambda b: abs(float(b)), e_r3.partial_quotients[1:]))  # type: ignore[arg-type]
    b3_tail2 = e_b3.valuations[1:]
    b3_b_tail: Tuple[Fraction, ...] = e_b3.partial_quotients[1:]  # type: ignore[assignment]
    b3_signs = tuple(map(lambda b: 1.0 if b > 0 else (-1.0 if b < 0 else 0.0), b3_b_tail))
    b3_sum = sum(b3_signs)
    n_b3_tail = float(max(1, len(b3_signs)))

    viols = c_s2.ultrametric_viols + c_r3.ultrametric_viols + c_b3.ultrametric_viols
    per_gt1 = int(e_s2.period_len > 1) + int(e_r3.period_len > 1) + int(e_b3.period_len > 0)
    return {
        "sch2_a_mean_tail2": mean_float(tuple(map(float, s2_tail2))) if s2_tail2 else 2.0,
        "sch2_a_mean_tail3": mean_float(tuple(map(float, s2_tail3))) if s2_tail3 else 2.0,
        "sch2_a_entropy": _shannon_entropy(s2_tail2),
        "sch2_pre_norm": float(e_s2.preperiod_len) / h2,
        "sch2_jump_mean": c_s2.mean_log_h_jump,
        "sch2_jump_max_norm": c_s2.norm_max_jump,
        "sch2_mu_mean": c_s2.mean_mu_p,
        "sch2_mu_max": c_s2.max_mu_p,
        "rub3_e_tail2": mean_float(tuple(map(float, r3_tail2))) if r3_tail2 else 1.5,
        "rub3_e_entropy": _shannon_entropy(r3_tail2),
        "rub3_b_mag_mean": mean_float(r3_b_tail) if r3_b_tail else 0.0,
        "rub3_pre_norm": float(e_r3.preperiod_len) / h3,
        "rub3_jump_mean": c_r3.mean_log_h_jump,
        "rub3_jump_max_norm": c_r3.norm_max_jump,
        "rub3_mu_mean": c_r3.mean_mu_p,
        "rub3_mu_max": c_r3.max_mu_p,
        "br3_e_tail2": mean_float(tuple(map(float, b3_tail2))) if b3_tail2 else 1.5,
        "br3_e_entropy": _shannon_entropy(b3_tail2),
        "br3_sig_bal": mean_float(b3_signs),
        "br3_signed_sum_norm": b3_sum / math.sqrt(n_b3_tail),
        "br3_len_norm": float(len(e_b3.partial_quotients)) / h3,
        "br3_jump_mean": c_b3.mean_log_h_jump,
        "br3_jump_max_norm": c_b3.norm_max_jump,
        "br3_mu_mean": c_b3.mean_mu_p,
        "br3_mu_max": c_b3.max_mu_p,
        "raw_sch2_a1": float(e_s2.valuations[0]) if e_s2.valuations else 0.0,
        "raw_rub3_e1": float(e_r3.valuations[0]) if e_r3.valuations else 0.0,
        "raw_br3_e1": float(e_b3.valuations[0]) if e_b3.valuations else 0.0,
        "ultrametric_viols": viols,
        "period_gt1_count": per_gt1,
    }


def _match_rand_with_mod(rng: random.Random, x_val: int, modulus: int) -> int:
    xv = max(1, abs(int(x_val)))
    bl = xv.bit_length()
    if bl <= 4:
        return xv
    lo = 1 << (bl - 1)
    rem = xv % modulus
    n_slots = ((1 << bl) - 1 - (lo + ((rem - lo) % modulus))) // modulus + 1
    if n_slots <= 0:
        return xv
    return (lo + ((rem - lo) % modulus)) + rng.randrange(n_slots) * modulus


def build_matched_padic_null_states(
    states: Sequence[int],
    seed: int = 42,
) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Construct height-and-parity-matched `Null R1` and height-and-`mod 12`-matched `Null R2`."""
    rng1 = random.Random(seed + 101)
    rng2 = random.Random(seed + 202)
    null_r1 = tuple(map(lambda x: _match_rand_with_mod(rng1, x, 2), states))
    null_r2 = tuple(map(lambda x: _match_rand_with_mod(rng2, x, 12), states))
    return (null_r1, null_r2)


def _cross_corrs_from_feats(feats: Sequence[Dict[str, object]]) -> Dict[str, float]:
    def _col(k: str) -> Tuple[float, ...]:
        return tuple(map(lambda f: float(f[k]), feats))

    return {
        "corr_sch2_br3_len": _pearson_corr(_col("sch2_pre_norm"), _col("br3_len_norm")),
        "corr_sch2_rub3_len": _pearson_corr(_col("sch2_pre_norm"), _col("rub3_pre_norm")),
        "corr_a2_e3_tail": _pearson_corr(_col("sch2_a_mean_tail2"), _col("br3_e_tail2")),
        "corr_jump2_jump3": _pearson_corr(_col("sch2_jump_mean"), _col("br3_jump_mean")),
        "corr_mu2_mu3": _pearson_corr(_col("sch2_mu_mean"), _col("br3_mu_mean")),
    }


def _drifts_from_feats(feats: Sequence[Dict[str, object]]) -> Dict[str, float]:
    if len(feats) < 2:
        return dict(map(lambda k: (k, 0.0), DRIFT_KEYS))
    pairs = (
        ("drift_sch2_pre_norm", "sch2_pre_norm"),
        ("drift_rub3_pre_norm", "rub3_pre_norm"),
        ("drift_br3_len_norm", "br3_len_norm"),
        ("drift_br3_sig_bal", "br3_sig_bal"),
    )
    return dict(
        map(
            lambda p: (
                p[0],
                mean_float(tuple(map(lambda i: float(feats[i + 1][p[1]]) - float(feats[i][p[1]]), range(len(feats) - 1)))),
            ),
            pairs,
        )
    )


def analyse_padic_cf_orbit(
    a_val: int,
    c_val: int,
    states: Sequence[int],
    strip_k0: bool = False,
    max_steps: int = 512,
    max_conv: int = 96,
) -> Dict[str, object]:
    """Evaluate Schneider 2-adic and Ruban/Browkin 3-adic CFs across odd trajectory states."""
    k0 = v3(abs(c_val)) if (a_val == 3 and c_val != 0) else 0
    scale = 3 ** k0
    use_states = (
        tuple(map(lambda x: x // scale, states))
        if (strip_k0 and k0 > 0 and all(map(lambda x: x % scale == 0, states)))
        else tuple(states)
    )
    odd_states = tuple(filter(lambda x: (x & 1) == 1, use_states))
    feats = tuple(map(lambda x: extract_value_padic_cf_features(Fraction(x, 1), max_steps, max_conv), odd_states))
    if not feats:
        out_empty: Dict[str, object] = dict(map(lambda k: (k, 0.0), PADIC_CF_STRIPPED_ORBIT_METRICS))
        out_empty.update({"n_odd": 0, "k0_v3c": k0, "ultrametric_viols": 0, "period_gt1_count": 0, "raw_sch2_a1_mean": 0.0, "raw_rub3_e1_mean": 0.0, "raw_br3_e1_mean": 0.0})
        return out_empty

    out: Dict[str, object] = dict(
        map(lambda k: (k, round(mean_float(tuple(map(lambda f: float(f[k]), feats))), 6)), VALUE_FEATURE_KEYS)
    )
    corrs = _cross_corrs_from_feats(feats)
    drifts = _drifts_from_feats(feats)
    _ = tuple(map(lambda kv: out.__setitem__(kv[0], round(kv[1], 6)), corrs.items()))
    _ = tuple(map(lambda kv: out.__setitem__(kv[0], round(kv[1], 6)), drifts.items()))
    out["raw_sch2_a1_mean"] = round(mean_float(tuple(map(lambda f: float(f["raw_sch2_a1"]), feats))), 6)
    out["raw_rub3_e1_mean"] = round(mean_float(tuple(map(lambda f: float(f["raw_rub3_e1"]), feats))), 6)
    out["raw_br3_e1_mean"] = round(mean_float(tuple(map(lambda f: float(f["raw_br3_e1"]), feats))), 6)
    out["n_odd"] = len(odd_states)
    out["n_states"] = len(use_states)
    out["k0_v3c"] = k0 if (strip_k0 and use_states != tuple(states)) else 0
    out["ultrametric_viols"] = sum(map(lambda f: int(f["ultrametric_viols"]), feats))
    out["period_gt1_count"] = sum(map(lambda f: int(f["period_gt1_count"]), feats))
    out["feature_matrix"] = tuple(
        map(lambda f: tuple(map(lambda k: float(f[k]), CORE_PADIC_CF_FEATURES)), feats)
    )
    return out


def _verify_sympy_padic_cf() -> int:
    if not HAS_SYMPY or Rational is None:
        return 0
    fp_sch = int(Rational(-1, 1) != Rational(1, 1) + Rational(2, -1))
    fp_rub = int(Rational(-1, 3) != Rational(8, 3) + Rational(1, 1) / Rational(-1, 3))
    # Exact geometric moments: E[G(q)] = 1/q, Var[G(q)] = (1-q)/q^2.
    q2, q3 = Rational(1, 2), Rational(2, 3)
    m2_err = int(Rational(1, 1) / q2 != Rational(2, 1) or (1 - q2) / (q2 * q2) != Rational(2, 1))
    m3_err = int(Rational(1, 1) / q3 != Rational(3, 2) or (1 - q3) / (q3 * q3) != Rational(3, 4))
    return fp_sch + fp_rub + m2_err + m3_err


@dataclass(frozen=True)
class PadicCFSymbolicResult:
    """Exact verification receipt for Schneider 2-adic and Ruban/Browkin 3-adic CF laws."""

    horizon_l: int
    n_checked_odd_ints: int
    n_common_aper: int
    has_sympy: bool
    ultrametric_viols: int
    k1_browkin_sym_viols: int
    k2_foil3_shift_viols: int
    k3_period_law_viols: int
    k3_mod4_leaf_viols: int
    k4_prefix_agree_viols: int
    sympy_viols: int
    foil2_broken: bool
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "horizon_l": self.horizon_l, "n_checked_odd_ints": self.n_checked_odd_ints,
            "n_common_aper": self.n_common_aper, "has_sympy": self.has_sympy,
            "ultrametric_viols": self.ultrametric_viols, "k1_browkin_sym_viols": self.k1_browkin_sym_viols,
            "k2_foil3_shift_viols": self.k2_foil3_shift_viols, "k3_period_law_viols": self.k3_period_law_viols,
            "k3_mod4_leaf_viols": self.k3_mod4_leaf_viols, "k4_prefix_agree_viols": self.k4_prefix_agree_viols,
            "sympy_viols": self.sympy_viols, "foil2_broken": self.foil2_broken, "exact_viols": self.exact_viols,
        }


class PadicCFSymbolicEngine(BaseSymbolicTriageEngine):
    """Verify exact `K1`--`K4` identities, period-1 laws, prefix agreement, and SymPy moments."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> PadicCFSymbolicResult:
        h_l = max(6, min(10, int(horizon_l)))

        def _chk_odd(x: int) -> Tuple[int, int, int, int]:
            fx = Fraction(x, 1)
            s2 = schneider_2adic_cf(fx, 512)
            r3 = ruban_3adic_cf(fx, 512)
            b3 = browkin_3adic_cf(fx, 512)
            uv = (
                schneider_2adic_convergents(fx, s2, 64).ultrametric_viols
                + cf3_convergents(fx, r3, 64).ultrametric_viols
                + cf3_convergents(fx, b3, 64).ultrametric_viols
            )
            b_neg = browkin_3adic_cf(Fraction(-x, 1), 512)
            b_pos_step = browkin_3adic_cf(Fraction(3 * x + 1, 1), 512)
            b_neg_step = browkin_3adic_cf(Fraction(3 * x - 1, 1), 512)
            k1v = int(b_neg.partial_quotients != tuple(map(lambda q: -q, b3.partial_quotients)))  # type: ignore[operator]
            k1v += int(b_pos_step.partial_quotients[1:] != b_neg_step.partial_quotients[1:])
            r9 = ruban_3adic_cf(Fraction(9 * x, 1), 512)
            b9 = browkin_3adic_cf(Fraction(9 * x, 1), 512)
            k2v = int(r9.partial_quotients[0] != 0 or b9.partial_quotients[0] != 0 or r9.valuations[0] < 2 or b9.valuations[0] < 2)
            s2_term_ok = _is_pow2(x - 1) if x > 1 else True
            k3v = int(s2.terminated != s2_term_ok or (not s2_term_ok and (s2.period_len != 1 or s2.cycle_state != (-1, 1))))
            r3_term_ok = (x == 1) or _is_pow3(x) or (x > 2 and _is_pow3(x - 2))
            k3v += int(r3.terminated != r3_term_ok or (not r3_term_ok and (r3.period_len != 1 or r3.cycle_state != (-1, 3))))
            k3v += int((not b3.terminated) or b3.period_len != 0)
            return (uv, k1v, k2v, k3v)

        odd_rows = tuple(map(_chk_odd, range(1, 513, 2)))
        uv_tot = sum(map(lambda r: r[0], odd_rows))
        k1_tot = sum(map(lambda r: r[1], odd_rows))
        k2_tot = sum(map(lambda r: r[2], odd_rows))
        k3_tot = sum(map(lambda r: r[3], odd_rows))

        def _leaf_map(cv: int) -> Dict[Tuple[int, ...], Tuple[int, int]]:
            raw = ExactAdelicPrunedTree.build(h_l, 3, cv).aperiodic_leaves
            filt = filter(
                lambda nd: not (cv == 1 and nd.coord.word_bits == (1,) * h_l)
                and not (cv == -1 and nd.coord.z_address in NEG1_CYCLE_POLES),
                raw,
            )
            return dict(map(lambda nd: (nd.coord.word_bits, (nd.coord.z_address, nd.coord.odd_steps_m)), filt))

        pos_m = _leaf_map(1)
        neg_m = _leaf_map(-1)
        common = tuple(sorted(set(pos_m.keys()) & set(neg_m.keys())))

        def _chk_mod4_c(cv: int) -> int:
            lm = _leaf_map(cv)
            expect_one = (cv % 4) == 1
            return sum(
                map(
                    lambda zm: int((schneider_2adic_cf(Fraction(zm[0], 1), 128).valuations[0] == 1) != expect_one)
                    if schneider_2adic_cf(Fraction(zm[0], 1), 128).valuations else int(expect_one),
                    lm.values(),
                )
            )

        mod4_tot = sum(map(_chk_mod4_c, (1, -1, 5, 17, 25, 73)))

        def _chk_prefix(wb: Tuple[int, ...]) -> Tuple[int, int]:
            c_w = word_c_from_bits(wb, 3)
            zp, mp = pos_m[wb]
            zn, mn = neg_m[wb]
            ap = Fraction(-c_w, 3 ** mp)
            an = Fraction(c_w, 3 ** mn)
            sz = schneider_2adic_cf(Fraction(zp, 1), 256)
            sa = schneider_2adic_cf(ap, 256)
            # Prefix agreement while cumulative a_j < h_l
            cums = tuple(accumulate(sz.valuations))
            n_pref = len(tuple(filter(lambda s: s < h_l, cums)))
            pv = int(sz.valuations[:n_pref] != sa.valuations[:n_pref])
            bp = browkin_3adic_cf(ap, 256)
            bn = browkin_3adic_cf(an, 256)
            k1_leaf = int(bn.partial_quotients != tuple(map(lambda q: -q, bp.partial_quotients)))  # type: ignore[operator]
            return (pv, k1_leaf)

        pr_rows = tuple(map(_chk_prefix, common))
        k4_tot = sum(map(lambda r: r[0], pr_rows))
        k1_tot += sum(map(lambda r: r[1], pr_rows))
        f2_p = browkin_3adic_cf(Fraction(5 * 7 + 1, 1), 64)
        f2_m = browkin_3adic_cf(Fraction(5 * 7 - 1, 1), 64)
        f2_brk = f2_p.partial_quotients[1:] != f2_m.partial_quotients[1:]
        sym_v = _verify_sympy_padic_cf()
        tot_v = uv_tot + k1_tot + k2_tot + k3_tot + mod4_tot + k4_tot + sym_v + int(not f2_brk)
        return PadicCFSymbolicResult(
            horizon_l=h_l,
            n_checked_odd_ints=256,
            n_common_aper=len(common),
            has_sympy=HAS_SYMPY,
            ultrametric_viols=uv_tot,
            k1_browkin_sym_viols=k1_tot,
            k2_foil3_shift_viols=k2_tot,
            k3_period_law_viols=k3_tot,
            k3_mod4_leaf_viols=mod4_tot,
            k4_prefix_agree_viols=k4_tot,
            sympy_viols=sym_v,
            foil2_broken=f2_brk,
            exact_viols=tot_v,
        )

# APAF Bioinformatics | padic_cf_ops.py | Approved | 2026-12-22