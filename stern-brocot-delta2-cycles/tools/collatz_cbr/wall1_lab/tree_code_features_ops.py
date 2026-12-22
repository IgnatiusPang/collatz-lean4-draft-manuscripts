"""Strictly `c`-blind tree-code (`22` features) and orbit carry-chain (`16` features) extractors.

Extracted from `tree_code_evolution_engines.py` in Round 15 to enforce the `< 750`-line
per-module ceiling and reuse shared `overnight_common.pop2` and `odd_jacobi_newton_ops.jacobi_symbol`.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, groupby
import math
import random
from typing import Dict, Optional, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .domain_base import word_c_step
from .grid2d import base3_digits, v2
from .odd_jacobi_newton_ops import jacobi_symbol
from .overnight_common import pop2
from .round_triage_common import (
    NEG1_CYCLE_POLES,
    excised_aperiodic_leaves,
    trace_aperiodic_prefix_states,
)
from .tree_code_evolution import HAS_NUMPY

if HAS_NUMPY:
    import numpy as _np  # type: ignore[import-not-found]
else:  # pragma: no cover
    _np = None  # type: ignore[assignment]

TREE_FEATURE_NAMES: Tuple[str, ...] = (
    "z_norm", "y_norm", "z3_norm", "ballot_margin", "log_z_ratio",
    "sib_alive", "sib_dz_norm", "sib_dy_norm", "is_pruned_fork", "k00_frac",
    "r_last_norm", "v2_zp1_norm", "v2_zm1_norm", "s2_z_ratio", "s3_z_ratio",
    "s3_y_ratio", "jac3_z", "jac5_z", "jac7_z", "sin_2pi_z",
    "sin_2pi_3z", "sin_2pi_z3",
)

ORBIT_FEATURE_NAMES: Tuple[str, ...] = (
    "u_j", "r_j", "slope_step", "bit_density", "trit_density",
    "s2_carry_jump", "s3_carry_jump", "v2_xm1", "v2_xp1", "jac5_x",
    "jac7_x", "jac11_x", "kummer_z3_zero_carry", "syracuse_qr_mismatch",
    "xor_next_density", "log_q_ratio",
)


def sum_base3(n_val: int) -> int:
    """Return base-3 digit sum of `|n_val|`."""
    val = abs(n_val)
    if val == 0:
        return 0
    width = max(1, int(math.log(float(val), 3.0)) + 2)
    return sum(base3_digits(val, width))


def len_base3(n_val: int) -> int:
    """Return base-3 digit length of `|n_val|` (`>= 1`)."""
    val = abs(n_val)
    return 1 if val < 3 else (int(math.log(float(val), 3.0)) + 1)


def trailing_zeros_bits(bits: Tuple[int, ...]) -> int:
    """Return length of trailing run of `0` bits in `bits`."""
    return reduce(
        lambda acc, b: (acc[0] + (1 if acc[1] and b == 0 else 0), acc[1] and b == 0),
        reversed(bits),
        (0, True),
    )[0]


def count_k00(bits: Tuple[int, ...]) -> int:
    """Count overlapping adjacent `(0, 0)` bigrams in `bits`."""
    if len(bits) < 2:
        return 0
    return sum(map(lambda i: 1 if (bits[i] == 0 and bits[i + 1] == 0) else 0, range(len(bits) - 1)))


def has_000(bits: Tuple[int, ...]) -> bool:
    """Return True iff `bits` contains an adjacent `(0, 0, 0)` trigram."""
    if len(bits) < 3:
        return False
    return any(map(lambda i: bits[i] == 0 and bits[i + 1] == 0 and bits[i + 2] == 0, range(len(bits) - 2)))


@dataclass(frozen=True)
class TreeFeatureBatch:
    """Extracted `c`-blind feature matrix and state-bucket metadata for one tree slice."""

    horizon_l: int
    a_val: int
    c_val: int
    label: str
    matrix: object
    low_mask: Tuple[bool, ...]
    state_indices: Tuple[int, ...]
    n_leaves: int


@dataclass(frozen=True)
class OrbitFeatureBatch:
    """Extracted strictly `c`-blind `16`-feature orbit carry-chain matrix."""

    label: str
    a_val: int
    c_val: int
    x0: int
    matrix: object
    short_mask: Tuple[bool, ...]
    n_steps: int


def raw_leaf_records(
    horizon_l: int,
    a_val: int,
    c_val: int,
    k_prefix: Optional[int],
    subshift_mode: str,
) -> Tuple[Tuple[Tuple[int, ...], int, int, int, float, bool], ...]:
    """Return `(word_bits, z_addr, x_state, odd_m, ballot_margin, is_pruned)` up to `L = 17`."""
    if horizon_l <= 16:
        nodes = excised_aperiodic_leaves(horizon_l, c_val, a_val, excise_neg1=True, k_prefix=k_prefix)
        recs = tuple(
            map(
                lambda nd: (
                    nd.coord.word_bits,
                    nd.coord.z_address,
                    nd.coord.x_state,
                    nd.coord.odd_steps_m,
                    nd.coord.ballot_margin,
                    nd.is_pruned_fork,
                ),
                nodes,
            )
        )
    else:
        base_nodes = ExactAdelicPrunedTree.build(16, a_val, c_val).aperiodic_leaves
        mod2_next = 1 << horizon_l
        log2_a = math.log2(float(a_val))

        def _extend_node(
            nd: PrunedTreeNode,
        ) -> Tuple[Tuple[Tuple[int, ...], int, int, int, float, bool], ...]:
            bits = nd.coord.word_bits
            m_cur = nd.coord.odd_steps_m
            z_cur = nd.coord.z_address
            x_cur = nd.coord.x_state
            wc_cur = nd.coord.word_c
            b_try = x_cur & 1
            a_ok = (a_val ** (m_cur + b_try)) > mod2_next
            a_alt_ok = (a_val ** (m_cur + (1 - b_try))) > mod2_next

            def _make_child(bit_b: int, z_cand: int) -> Optional[Tuple[Tuple[int, ...], int, int, int, float, bool]]:
                mn = m_cur + bit_b
                if (a_val ** mn) <= mod2_next:
                    return None
                wc_n = word_c_step(wc_cur, bit_b, horizon_l - 1, a_val)
                x_n = ((a_val ** mn) * z_cand + c_val * wc_n) // mod2_next
                if x_n <= 0:
                    return None
                margin = float(mn) - float(horizon_l) / log2_a
                return (bits + (bit_b,), z_cand, x_n, mn, margin, (a_ok != a_alt_ok))

            c0 = _make_child(b_try, z_cur)
            c1 = _make_child(1 - b_try, z_cur + (1 << (horizon_l - 1)))
            return tuple(filter(lambda r: r is not None, (c0, c1)))  # type: ignore[arg-type,return-value]

        all_ones = (1,) * horizon_l
        ext_raw = tuple(chain.from_iterable(map(_extend_node, base_nodes)))
        recs = tuple(
            filter(
                lambda r: not (c_val == 1 and r[0] == all_ones)
                and not (c_val == -1 and r[1] in NEG1_CYCLE_POLES)
                and not (k_prefix is not None and k_prefix >= 1 and all(map(lambda b: b == 1, r[0][:k_prefix]))),
                ext_raw,
            )
        )
    if subshift_mode == "no000":
        return tuple(filter(lambda r: not has_000(r[0]), recs))
    return recs


def build_batch_from_records(
    horizon_l: int,
    a_val: int,
    c_val: int,
    label: str,
    recs: Tuple[Tuple[Tuple[int, ...], int, int, int, float, bool], ...],
    rescale_by_inv_c: bool,
) -> TreeFeatureBatch:
    """Assemble a `TreeFeatureBatch` from raw leaf tuples (with optional odd-`c` inverse rescaling)."""
    mod2 = 1 << horizon_l
    inv_c = pow(c_val, -1, mod2) if (rescale_by_inv_c and c_val != 0 and (c_val & 1) == 1) else 1
    denom_f = float(mod2)
    low_thr = 1 << (horizon_l // 2)
    grouped = sorted(recs, key=lambda r: r[0][:-1])
    sib_map: Dict[Tuple[int, ...], Tuple[Tuple[Tuple[int, ...], int, int, int, float, bool], ...]] = dict(
        map(lambda kv: (kv[0], tuple(kv[1])), groupby(grouped, key=lambda r: r[0][:-1]))
    )

    def _row_and_meta(
        rec: Tuple[Tuple[int, ...], int, int, int, float, bool],
    ) -> Tuple[Tuple[float, ...], bool, int]:
        bits, z_raw, x_st, odd_m, b_margin, is_pruned = rec
        z_v = (z_raw * inv_c) % mod2
        pow_a = float(max(1, a_val ** odd_m))
        z3 = z_v % (3 ** max(1, odd_m)) if odd_m > 0 else 0
        sibs = sib_map.get(bits[:-1], (rec,))
        if len(sibs) >= 2:
            other = sibs[1] if sibs[0][0] == bits else sibs[0]
            oz = (other[1] * inv_c) % mod2
            sib_alive, sib_dz = 1.0, float(z_v - oz) / denom_f
            sib_dy = float(x_st - other[2]) / max(1.0, pow_a)
        else:
            sib_alive, sib_dz, sib_dy = 0.0, 0.0, 0.0
        r_last = trailing_zeros_bits(bits)
        k00_f = float(count_k00(bits)) / float(max(1, horizon_l - 1))
        log_z_r = math.log2(float(max(1, z_v))) / float(max(1, horizon_l))
        s2_z = float(pop2(z_v)) / float(max(1, horizon_l))
        s3_z = float(sum_base3(z_v)) / float(max(1, 2 * len_base3(z_v)))
        s3_y = float(sum_base3(x_st)) / float(max(1, 2 * len_base3(x_st)))
        two_pi = 2.0 * math.pi
        row = (
            float(z_v) / denom_f,
            float(x_st) / max(1.0, pow_a),
            float(z3) / pow_a,
            float(b_margin),
            log_z_r,
            sib_alive,
            sib_dz,
            sib_dy,
            1.0 if is_pruned else 0.0,
            k00_f,
            float(r_last) / float(max(1, horizon_l)),
            float(v2(z_v + 1)) / float(max(1, horizon_l)),
            float(v2(abs(z_v - 1))) / float(max(1, horizon_l)) if z_v != 1 else 1.0,
            s2_z,
            s3_z,
            s3_y,
            float(jacobi_symbol(z_v, 3)),
            float(jacobi_symbol(z_v, 5)),
            float(jacobi_symbol(z_v, 7)),
            math.sin(two_pi * float(z_v) / denom_f),
            math.sin(two_pi * float((3 * z_v) % mod2) / denom_f),
            math.sin(two_pi * float(z3) / pow_a),
        )
        r_bin = min(2, r_last)
        z8_idx = ((z_v & 7) - 1) // 2
        st_idx = r_bin * 8 + z8_idx * 2 + (1 if is_pruned else 0)
        return (row, z_v < low_thr, st_idx)

    triples = tuple(map(_row_and_meta, recs))
    rows = tuple(map(lambda t: t[0], triples))
    low_mask = tuple(map(lambda t: t[1], triples))
    st_idxs = tuple(map(lambda t: t[2], triples))
    mat: object = _np.asarray(rows, dtype=_np.float64) if (HAS_NUMPY and rows) else rows
    return TreeFeatureBatch(
        horizon_l=horizon_l,
        a_val=a_val,
        c_val=c_val,
        label=label,
        matrix=mat,
        low_mask=low_mask,
        state_indices=st_idxs,
        n_leaves=len(recs),
    )


def extract_tree_code_features(
    horizon_l: int,
    a_val: int,
    c_val: int,
    k_prefix: Optional[int] = None,
    subshift_mode: str = "full",
    rescale_by_inv_c: bool = False,
    label: str = "",
) -> TreeFeatureBatch:
    """Build strictly `c`-blind `22`-feature matrix for `C_L^{aper}` (supports `L <= 17`)."""
    recs = raw_leaf_records(horizon_l, a_val, c_val, k_prefix, subshift_mode)
    eff_lbl = label or f"{a_val}x{'+' if c_val >= 0 else ''}{c_val}{'_inv' if rescale_by_inv_c else ''}"
    return build_batch_from_records(horizon_l, a_val, c_val, eff_lbl, recs, rescale_by_inv_c)


def build_null_tree_features(
    horizon_l: int,
    n_leaves: int,
    seed: int = 101,
    subshift_mode: str = "full",
) -> TreeFeatureBatch:
    """Build a matched-cardinality random odd control batch (`Null_rand`)."""
    rng = random.Random(seed + horizon_l * 31)
    mod2 = 1 << horizon_l
    template_recs = raw_leaf_records(horizon_l, 3, 1, None, subshift_mode)
    eff_n = min(n_leaves, len(template_recs)) if template_recs else 0
    picked = tuple(rng.sample(list(template_recs), eff_n)) if eff_n < len(template_recs) else template_recs
    rand_recs = tuple(
        map(
            lambda r: (
                r[0],
                rng.randrange(1, mod2, 2),
                max(1, r[2] + rng.randint(-max(1, r[2] // 4), max(1, r[2] // 4))),
                r[3],
                r[4],
                r[5],
            ),
            picked,
        )
    )
    return build_batch_from_records(horizon_l, 3, 0, "Null_rand", rand_recs, False)


def extract_orbit_carry_features(
    a_val: int,
    c_val: int,
    x0: int,
    max_steps: int = 600,
    label: str = "",
) -> OrbitFeatureBatch:
    """Extract `c`-blind run-pair carry features strictly from orbit states `(x_t, x_{t+1})`."""
    states = trace_aperiodic_prefix_states(a_val, c_val, x0, max_steps=max_steps)
    if len(states) < 4:
        empty_m: object = _np.zeros((0, len(ORBIT_FEATURE_NAMES)), dtype=_np.float64) if HAS_NUMPY else ()
        return OrbitFeatureBatch(label=label, a_val=a_val, c_val=c_val, x0=x0, matrix=empty_m, short_mask=(), n_steps=0)
    pairs = tuple(zip(states[:-1], states[1:]))

    def _seg_blocks() -> Tuple[Tuple[int, int, int, int], ...]:
        groups = tuple(map(lambda kv: (kv[0], tuple(kv[1])), groupby(pairs, key=lambda pr: pr[0] & 1)))
        return tuple(
            filter(
                lambda q: q is not None,
                map(
                    lambda i: (
                        groups[i][1][0][0],
                        groups[i + 1][1][-1][1],
                        len(groups[i][1]),
                        len(groups[i + 1][1]),
                    )
                    if (groups[i][0] == 1 and groups[i + 1][0] == 0)
                    else None,
                    range(len(groups) - 1),
                ),
            )
        )  # type: ignore[arg-type,return-value]

    blocks = _seg_blocks()
    log2_a = math.log2(float(max(2, a_val)))

    def _row_fn(blk: Tuple[int, int, int, int]) -> Tuple[Tuple[float, ...], bool]:
        xt, xn, u_j, r_j = blk
        bl_x, tl_x = max(1, xt.bit_length()), len_base3(xt)
        s2_x, s2_n = pop2(xt), pop2(xn)
        s3_x, s3_n = sum_base3(xt), sum_base3(xn)
        q_est = max(1, u_j + r_j)
        kummer_zc = 1.0 if ((s3_x + s3_n) % 2 == 0 and s3_n <= s3_x + 1) else 0.0
        qr_mis = float(jacobi_symbol(xt, xn) - jacobi_symbol(xt, 3)) * 0.5 if ((xn & 1) == 1) else 0.0
        row = (
            float(u_j),
            float(r_j),
            float(u_j) * log2_a - float(u_j + r_j),
            float(s2_x) / float(bl_x),
            float(s3_x) / float(max(1, 2 * tl_x)),
            float(s2_n - s2_x) / float(max(1, bl_x)),
            float(s3_n - s3_x) / float(max(1, 2 * tl_x)),
            float(v2(abs(xt - 1))) / float(bl_x) if xt != 1 else 1.0,
            float(v2(xt + 1)) / float(bl_x),
            float(jacobi_symbol(xt, 5)),
            float(jacobi_symbol(xt, 7)),
            float(jacobi_symbol(xt, 11)),
            kummer_zc,
            qr_mis,
            float(pop2(xt ^ xn)) / float(max(1, max(xt, xn).bit_length())),
            math.log2(float(max(1, xn))) / float(max(1, q_est)),
        )
        return (row, r_j <= 2)

    out_pairs = tuple(map(_row_fn, blocks))
    rows = tuple(map(lambda p: p[0], out_pairs))
    s_mask = tuple(map(lambda p: p[1], out_pairs))
    mat: object = _np.asarray(rows, dtype=_np.float64) if (HAS_NUMPY and rows) else rows
    eff_lbl = label or f"{a_val}x{'+' if c_val >= 0 else ''}{c_val}@{x0}"
    return OrbitFeatureBatch(
        label=eff_lbl,
        a_val=a_val,
        c_val=c_val,
        x0=x0,
        matrix=mat,
        short_mask=s_mask,
        n_steps=len(rows),
    )


__all__ = (
    "ORBIT_FEATURE_NAMES",
    "OrbitFeatureBatch",
    "TREE_FEATURE_NAMES",
    "TreeFeatureBatch",
    "build_batch_from_records",
    "build_null_tree_features",
    "count_k00",
    "extract_orbit_carry_features",
    "extract_tree_code_features",
    "has_000",
    "len_base3",
    "raw_leaf_records",
    "sum_base3",
    "trailing_zeros_bits",
)

# APAF Bioinformatics | tree_code_features_ops.py | Approved | 2026-12-22
