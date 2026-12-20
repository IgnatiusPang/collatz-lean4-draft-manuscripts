"""Reusable Wall 1 #594 prefix-sieved Wu-horizon scanner, windowed Z_L spectrum, and backward explorer."""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, chain, groupby, product, takewhile
import math
import random
from typing import Dict, Optional, Sequence, Tuple

from .cascade_bhargava_supercrit_ops import exact_ballot_address_tree
from .models import ShortcutMap

_DEFAULT_ALPHA_STAR: float = math.log(3.0 * math.log(2.0) / math.log(1.5)) / math.log(3.0)


def _ensure_powers(
    base: int,
    length: int,
    cached: Optional[Tuple[int, ...]] = None,
) -> Tuple[int, ...]:
    need = length + 4
    if cached is not None and len(cached) >= need:
        return cached
    return tuple(map(lambda k: base ** k, range(need)))


def strict_ballot_depth(
    x0: int,
    a_val: int = 3,
    c_val: int = 1,
    l_cap: int = 600,
    pow_2: Optional[Tuple[int, ...]] = None,
    pow_a: Optional[Tuple[int, ...]] = None,
) -> int:
    """Compute strict-ballot survival depth up to `l_cap` lazily via `takewhile + accumulate`."""
    p2 = _ensure_powers(2, l_cap, pow_2)
    pa = _ensure_powers(a_val, l_cap, pow_a)

    def _step(state: Tuple[int, int, int, bool], t_idx: int) -> Tuple[int, int, int, bool]:
        x_cur, m_cur, _, _ = state
        odd = x_cur & 1
        m_nxt = m_cur + odd
        x_nxt = ((a_val * x_cur + c_val) >> 1) if odd else (x_cur >> 1)
        return (x_nxt, m_nxt, t_idx + 1, pa[m_nxt] > p2[t_idx + 1])

    stream = accumulate(range(l_cap), _step, initial=(x0, 0, 0, True))
    return sum(map(lambda _s: 1, takewhile(lambda st: st[3], stream))) - 1


def detect_orbit_cycle(
    x0: int,
    a_val: int = 3,
    c_val: int = 1,
    max_horizon: int = 2000,
) -> Optional[Tuple[int, int, int, float]]:
    """Detect `(t_0, S, m_cyc, surplus_peak)` for an eventually-periodic orbit up to `max_horizon`."""
    states = ShortcutMap(a_val, c_val).iterate(x0, max_horizon)
    log2_a = math.log2(float(a_val))

    def _step(
        acc: Tuple[Dict[int, int], Optional[Tuple[int, int]]],
        item: Tuple[int, int],
    ) -> Tuple[Dict[int, int], Optional[Tuple[int, int]]]:
        seen, found = acc
        if found is not None:
            return acc
        t_idx, x_val = item
        if x_val in seen:
            return (seen, (seen[x_val], t_idx - seen[x_val]))
        nxt = dict(seen)
        nxt[x_val] = t_idx
        return (nxt, None)

    _, found = reduce(_step, enumerate(states), ({}, None))
    if found is None:
        return None
    t0, period_s = found
    m_pref = tuple(accumulate(states, lambda acc, xv: acc + (xv & 1), initial=0))
    m_cyc = m_pref[t0 + period_s] - m_pref[t0]
    s_peak = max(
        map(lambda t_i: m_pref[t_i] * log2_a - float(t_i), range(t0, t0 + period_s + 1))
    )
    return (t0, period_s, m_cyc, s_peak)


def scan_record_champions(
    a_val: int,
    c_val: int,
    max_x: int,
    l_cap: int,
    pow_2: Optional[Tuple[int, ...]] = None,
    pow_a: Optional[Tuple[int, ...]] = None,
) -> Tuple[Tuple[int, int], ...]:
    """Return record champion pairs `(x_0, ballot_depth)` for odd `1 <= x_0 < max_x`."""
    p2 = _ensure_powers(2, l_cap, pow_2)
    pa = _ensure_powers(a_val, l_cap, pow_a)

    def _step(
        acc: Tuple[int, Tuple[Tuple[int, int], ...]],
        x0: int,
    ) -> Tuple[int, Tuple[Tuple[int, int], ...]]:
        best_d, champs = acc
        depth = strict_ballot_depth(x0, a_val, c_val, l_cap, p2, pa)
        if depth > best_d:
            return (depth, champs + ((x0, depth),))
        return acc

    _, champs = reduce(_step, range(1, max_x, 2), (0, ()))
    return champs


def polynomial_tube_profile(
    x0: int,
    a_val: int = 3,
    c_val: int = 1,
    horizon: int = 60,
) -> Dict[str, object]:
    """Audit Lean `#594` Pillar 2 shifted-state polynomial tube across `1 <= t <= min(horizon, depth)`.

    For odd `c >= 1`, checks:
        a^{m_t} (x_0 + c) <= 2^t (y_t + c)  and  3 * 2^t (y_t + c) < a^{m_t} (x_0 + c) * (t + 3).
    """
    eff_h = max(1, horizon)
    p2 = _ensure_powers(2, eff_h)
    pa = _ensure_powers(a_val, eff_h)
    depth = strict_ballot_depth(x0, a_val, c_val, eff_h, p2, pa)
    t_end = min(eff_h, depth)
    orb = ShortcutMap(a_val, c_val).orbit(x0, max(1, t_end))
    b_cap = x0 + c_val

    def _eval_t(t_val: int) -> Tuple[int, float, float, int]:
        m_t = orb.word.ones_prefix(t_val) if hasattr(orb.word, "ones_prefix") else sum(orb.word.as_tuple[:t_val])
        y_t = orb.states[t_val]
        lhs = pa[m_t] * b_cap
        mid = p2[t_val] * (y_t + c_val)
        rhs = pa[m_t] * b_cap * (t_val + 3)
        bad = 0
        if c_val > 0 and b_cap > 0 and a_val == 3:
            if not (lhs <= mid and 3 * mid < rhs):
                bad = 1
        ratio = float(mid) / float(lhs) if lhs > 0 else 0.0
        norm_ratio = (3.0 * ratio) / float(t_val + 3) if t_val + 3 > 0 else 0.0
        return (bad, ratio, norm_ratio, y_t)

    if t_end <= 0:
        return {
            "x0": x0,
            "a": a_val,
            "c": c_val,
            "horizon": eff_h,
            "ballot_depth": depth,
            "steps_checked": 0,
            "tube_viols": 0,
            "min_ratio": 1.0,
            "max_ratio": 1.0,
            "max_norm_ratio": 0.0,
            "peak_y": x0,
        }
    rows = tuple(map(_eval_t, range(1, t_end + 1)))
    ratios = tuple(map(lambda r: r[1], rows))
    norms = tuple(map(lambda r: r[2], rows))
    ys = tuple(map(lambda r: r[3], rows))
    return {
        "x0": x0,
        "a": a_val,
        "c": c_val,
        "horizon": eff_h,
        "ballot_depth": depth,
        "steps_checked": t_end,
        "tube_viols": sum(map(lambda r: r[0], rows)),
        "min_ratio": round(min(ratios), 6),
        "max_ratio": round(max(ratios), 6),
        "max_norm_ratio": round(max(norms), 6),
        "peak_y": max(ys),
    }


def _shannon_entropy_probs(probs: Sequence[float]) -> float:
    return -sum(map(lambda p: p * math.log2(p) if p > 0.0 else 0.0, probs))


def _odd_dict_mod2l(l_val: int, a_val: int, c_val: int) -> Tuple[int, ...]:
    """Return sorted odd residues mod `2^L` surviving `L` strict-ballot steps under `ax + c`."""
    mod_l = 1 << l_val
    mask_l = mod_l - 1
    tree = exact_ballot_address_tree(l_val, a_val, 1)
    z_vals = map(lambda node: node[0], tree)
    return tuple(sorted(set(map(lambda z_v: (c_val * z_v) & mask_l, z_vals))))


@dataclass(frozen=True)
class ResidueClassSieve:
    """Precomputed odd residue classes mod `2^W` surviving `W` strict-ballot steps."""

    window_bits: int
    a_val: int
    c_val: int
    modulus: int
    surviving_residues: Tuple[int, ...]
    survival_fraction: float

    @classmethod
    def build(
        cls,
        window_bits: int = 14,
        a_val: int = 3,
        c_val: int = 1,
    ) -> "ResidueClassSieve":
        w_eff = max(1, window_bits)
        mod_w = 1 << w_eff
        surv = _odd_dict_mod2l(w_eff, a_val, c_val)
        n_odd = mod_w >> 1
        frac = float(len(surv)) / float(max(1, n_odd))
        return cls(
            window_bits=w_eff,
            a_val=a_val,
            c_val=c_val,
            modulus=mod_w,
            surviving_residues=surv,
            survival_fraction=frac,
        )

    def stream_candidates(self, min_x: int = 1, max_x: int = 1 << 16) -> Tuple[int, ...]:
        """Return sorted sieved odd candidates in `[min_x, max_x)` matching `surviving_residues`."""
        if max_x <= min_x:
            return ()
        mod_w = self.modulus
        q_lo = max(0, min_x // mod_w)
        q_hi = ((max_x - 1) // mod_w) + 1
        raw = map(
            lambda pair: pair[0] * mod_w + pair[1],
            product(range(q_lo, q_hi), self.surviving_residues),
        )
        return tuple(filter(lambda x_v: min_x <= x_v < max_x, raw))

    def stream_candidates_lazy(self, min_x: int, max_x: int):
        """Yield sieved odd candidates lazily in ascending order over `[min_x, max_x)`."""
        mod_w = self.modulus
        q_lo = max(0, min_x // mod_w)
        q_hi = ((max_x - 1) // mod_w) + 1
        raw = map(
            lambda pair: pair[0] * mod_w + pair[1],
            product(range(q_lo, q_hi), self.surviving_residues),
        )
        return filter(lambda x_v: min_x <= x_v < max_x, raw)


@dataclass(frozen=True)
class WuRecordScanner:
    """Deep-horizon strict-ballot record scanner backed by a `ResidueClassSieve`."""

    sieve: ResidueClassSieve
    l_cap: int = 600

    def scan_champions_sieved(
        self,
        max_x: int,
        targets: Tuple[int, ...] = (20, 40, 60, 80, 100, 120, 140),
    ) -> Dict[str, object]:
        """Find exact odd record champions `(x_0, depth)` in `[1, max_x)` with exact sieve speedup.

        Any champion with depth `< window_bits` must be strictly smaller than the smallest
        surviving residue `r_first` of depth `>= window_bits`. Scanning `[1, min(max_x, r_first))`
        guarantees exact parity with brute-force scanning across all depths.
        """
        a_val = self.sieve.a_val
        c_val = self.sieve.c_val
        p2 = _ensure_powers(2, self.l_cap)
        pa = _ensure_powers(a_val, self.l_cap)
        r_first = self.sieve.surviving_residues[0] if self.sieve.surviving_residues else max_x
        prefix_hi = min(max_x, r_first)
        init_floors: Dict[int, Optional[int]] = dict(map(lambda lv: (lv, None), targets))

        def _upd(
            acc: Tuple[int, Tuple[Tuple[int, int], ...], Dict[int, Optional[int]], int],
            x0: int,
        ) -> Tuple[int, Tuple[Tuple[int, int], ...], Dict[int, Optional[int]], int]:
            best_d, champs, floors, cnt = acc
            depth = strict_ballot_depth(x0, a_val, c_val, self.l_cap, p2, pa)
            if depth <= best_d:
                return (best_d, champs, floors, cnt + 1)
            new_floors = dict(
                map(
                    lambda lv: (lv, x0 if (floors[lv] is None and depth >= lv) else floors[lv]),
                    targets,
                )
            )
            return (depth, champs + ((x0, depth),), new_floors, cnt + 1)

        prefix_seeds = range(1, prefix_hi, 2)
        pref_state = reduce(_upd, prefix_seeds, (0, (), init_floors, 0))
        sieved_iter = self.sieve.stream_candidates_lazy(prefix_hi, max_x)
        best_d, champs, floors, checked = reduce(_upd, sieved_iter, pref_state)
        total_odd = max(0, max_x // 2)
        speedup = float(total_odd) / float(max(1, checked))
        return {
            "a": a_val,
            "c": c_val,
            "window_bits": self.sieve.window_bits,
            "max_x": max_x,
            "l_cap": self.l_cap,
            "survival_fraction": round(self.sieve.survival_fraction, 6),
            "checked_candidates": checked,
            "total_odd_seeds": total_odd,
            "speedup_factor": round(speedup, 3),
            "best_depth": best_d,
            "champions": champs,
            "floors": floors,
        }

    def windowed_survivors(
        self,
        horizon: int,
        min_z: int = 1,
        max_z: int = 1 << 16,
    ) -> Tuple[Tuple[int, int, int], ...]:
        """Enumerate exact surviving triples `(z, y_L, m_L)` in `Z_L^{(c)} intersect [min_z, max_z)`."""
        a_val = self.sieve.a_val
        c_val = self.sieve.c_val
        eff_l = max(1, horizon)
        p2 = _ensure_powers(2, eff_l)
        pa = _ensure_powers(a_val, eff_l)
        cands = (
            self.sieve.stream_candidates_lazy(min_z, max_z)
            if self.sieve.window_bits <= eff_l
            else filter(lambda x_v: (x_v & 1) == 1, range(max(1, min_z), max_z))
        )

        def _eval(z_val: int) -> Optional[Tuple[int, int, int]]:
            if strict_ballot_depth(z_val, a_val, c_val, eff_l, p2, pa) < eff_l:
                return None
            orb = ShortcutMap(a_val, c_val).orbit(z_val, eff_l)
            return (z_val, orb.states[-1], orb.word.ones)

        return tuple(filter(lambda t: t is not None, map(_eval, cands)))  # type: ignore[arg-type,return-value]


@dataclass(frozen=True)
class WindowedZLSpectrum:
    """Tail-truncated real-Mellin / Laplace potential and conditional mod-`3^K` lift dispersion."""

    horizon: int
    c_val: int
    min_z: int
    max_z: int
    survivors: Tuple[Tuple[int, int, int], ...]

    def mellin_mass(self, alpha: float = _DEFAULT_ALPHA_STAR) -> float:
        """Compute `M_{L, >= X}^{(c)}(alpha) = sum_{z in survivors} (z + |c|)^(-alpha)`."""
        abs_c = abs(self.c_val)
        return sum(map(lambda t: float(t[0] + abs_c) ** (-alpha), self.survivors))

    def laplace_mass(self, beta: float = 0.05) -> float:
        """Compute `sum_{z in survivors} exp(-beta * (z + |c|))`."""
        abs_c = abs(self.c_val)
        return sum(map(lambda t: math.exp(-beta * float(t[0] + abs_c)), self.survivors))

    def top_atom_share(self, alpha: float = _DEFAULT_ALPHA_STAR) -> Tuple[Optional[int], float]:
        """Return `(smallest_z, share_of_mellin_mass)` to detect single-atom dominance (e.g. `z = 27`)."""
        if not self.survivors:
            return (None, 0.0)
        abs_c = abs(self.c_val)
        weights = tuple(map(lambda t: (t[0], float(t[0] + abs_c) ** (-alpha)), self.survivors))
        tot = sum(map(lambda p: p[1], weights))
        if tot <= 0.0:
            return (None, 0.0)
        top_z, top_w = max(weights, key=lambda p: p[1])
        return (top_z, top_w / tot)

    def lift_dispersion_mod3(
        self,
        k_mod3: int,
        alpha: float = _DEFAULT_ALPHA_STAR,
    ) -> Dict[str, object]:
        """Compute exact conditional mod-`3^K` lift dispersion on real-Mellin weights."""
        mod_n = 3 ** max(1, k_mod3)
        if not self.survivors:
            return {
                "k_mod3": k_mod3,
                "modulus": mod_n,
                "n_survivors": 0,
                "mellin_mass": 0.0,
                "pi2_cond": 0.0,
                "lift_max": 0.0,
                "top_residue": None,
                "lift_entropy_norm": 0.0,
                "occupied_residues": 0,
            }
        abs_c = abs(self.c_val)

        def _accum(acc: Dict[int, float], triple: Tuple[int, int, int]) -> Dict[int, float]:
            z_v = triple[0]
            wt = float(z_v + abs_c) ** (-alpha)
            res = z_v % mod_n
            acc[res] = acc.get(res, 0.0) + wt
            return acc

        buckets = reduce(_accum, self.survivors, {})
        tot = sum(buckets.values())
        probs = tuple(map(lambda v: v / tot if tot > 0.0 else 0.0, buckets.values()))
        pi2_w = sum(map(lambda kv: kv[1], filter(lambda kv: (kv[0] % 3) == 2, buckets.items())))
        top_res, top_w = max(buckets.items(), key=lambda kv: kv[1])
        ent_norm = _shannon_entropy_probs(probs) / math.log2(float(mod_n)) if mod_n > 1 else 0.0
        return {
            "k_mod3": k_mod3,
            "modulus": mod_n,
            "n_survivors": len(self.survivors),
            "mellin_mass": round(tot, 8),
            "pi2_cond": round(pi2_w / tot if tot > 0.0 else 0.0, 6),
            "lift_max": round(top_w / tot if tot > 0.0 else 0.0, 6),
            "top_residue": top_res,
            "lift_entropy_norm": round(ent_norm, 6),
            "occupied_residues": len(buckets),
        }

    def dispersion_profile(
        self,
        max_k_mod3: int = 4,
        alpha: float = _DEFAULT_ALPHA_STAR,
    ) -> Dict[str, object]:
        """Return full tail-truncated Mellin & mod-`3^K` dispersion summary across `K = 1..max_k_mod3`."""
        top_z, top_share = self.top_atom_share(alpha)
        rows = tuple(map(lambda k_v: self.lift_dispersion_mod3(k_v, alpha), range(1, max(1, max_k_mod3) + 1)))
        return {
            "horizon": self.horizon,
            "c": self.c_val,
            "min_z": self.min_z,
            "max_z": self.max_z,
            "alpha": round(alpha, 8),
            "n_survivors": len(self.survivors),
            "mellin_mass": round(self.mellin_mass(alpha), 8),
            "laplace_mass_005": round(self.laplace_mass(0.05), 8),
            "top_atom_z": top_z,
            "top_atom_share": round(top_share, 6),
            "mod3_rows": rows,
        }


@dataclass(frozen=True)
class BackwardPreimageExplorer:
    """Functional branch-and-bound backward explorer under `#594` positivity and tube pruning."""

    a_val: int = 3
    c_val: int = 1
    max_nodes: int = 5000

    def explore(
        self,
        y_end: int,
        m_end: int,
        steps: int,
        max_ancestor_x: Optional[int] = None,
    ) -> Dict[str, object]:
        """Trace exact backward integer preimages from `(y_end, m_end)` over `steps` shortcut steps.

        State tuple: `(x_cur, m_cur, word_bits_lsb_first, min_surplus)`.
        """
        eff_steps = max(1, steps)
        log2_a = math.log2(float(self.a_val))
        init_state = ((y_end, m_end, 0, float(m_end) * log2_a - float(eff_steps)),)

        def _rev_step(
            acc: Tuple[Tuple[Tuple[int, int, int, float], ...], int, int],
            rev_i: int,
        ) -> Tuple[Tuple[Tuple[int, int, int, float], ...], int, int]:
            frontier, pruned, capped = acc
            t_prev = eff_steps - 1 - rev_i

            def _expand(st: Tuple[int, int, int, float]) -> Tuple[Tuple[int, int, int, float], ...]:
                x_cur, m_cur, w_bits, min_s = st
                # Even inverse: x_prev = 2 * x_cur, m_prev = m_cur.
                surp_e = float(m_cur) * log2_a - float(t_prev)
                even_ok = t_prev == 0 or surp_e > 0.0
                even_cap = max_ancestor_x is None or (2 * x_cur) <= (max_ancestor_x << t_prev)
                e_branch = (
                    ((2 * x_cur, m_cur, w_bits << 1, min(min_s, surp_e)),)
                    if (even_ok and even_cap)
                    else ()
                )
                # Odd inverse: (a * x_prev + c) = 2 * x_cur, requires x_prev odd and >= 1.
                num = 2 * x_cur - self.c_val
                o_branch: Tuple[Tuple[int, int, int, float], ...] = ()
                if m_cur >= 1 and num >= self.a_val and (num % self.a_val) == 0:
                    x_prev = num // self.a_val
                    if (x_prev & 1) == 1 and x_prev >= 1:
                        m_prev = m_cur - 1
                        surp_o = float(m_prev) * log2_a - float(t_prev)
                        odd_ok = t_prev == 0 or surp_o > 0.0
                        odd_cap = max_ancestor_x is None or x_prev <= (max_ancestor_x << t_prev)
                        if odd_ok and odd_cap:
                            o_branch = ((x_prev, m_prev, (w_bits << 1) | 1, min(min_s, surp_o)),)
                return e_branch + o_branch

            expanded = tuple(chain.from_iterable(map(_expand, frontier)))
            new_pruned = pruned + max(0, 2 * len(frontier) - len(expanded))
            if len(expanded) > self.max_nodes:
                return (expanded[: self.max_nodes], new_pruned, capped + (len(expanded) - self.max_nodes))
            return (expanded, new_pruned, capped)

        final_nodes, pruned_tot, capped_tot = reduce(_rev_step, range(eff_steps), (init_state, 0, 0))
        ancestors = tuple(filter(lambda st: st[1] == 0 and st[0] >= 1, final_nodes))
        return {
            "y_end": y_end,
            "m_end": m_end,
            "steps": eff_steps,
            "n_ancestors": len(ancestors),
            "pruned_branches": pruned_tot,
            "capped_nodes": capped_tot,
            "ancestors": tuple(
                map(lambda st: (st[0], st[2], round(st[3], 5)), sorted(ancestors, key=lambda s: s[0])[:32])
            ),
        }


def exact_ballot_tree_by_zero_runs(
    horizon: int,
    a_val: int = 3,
    c_val: int = 1,
) -> Dict[int, Tuple[Tuple[int, int, int], ...]]:
    """Enumerate exact strict-ballot preimages `(z_res, m_ones, c_word)` grouped by zero-run count `k`."""
    eff_l = max(1, int(horizon))
    p2 = _ensure_powers(2, eff_l)
    pa = _ensure_powers(a_val, eff_l)
    mod_l = 1 << eff_l
    mask_l = mod_l - 1

    def _expand_step(
        nodes: Tuple[Tuple[int, int, int, int], ...],
        t_idx: int,
    ) -> Tuple[Tuple[int, int, int, int], ...]:
        p2_t = p2[t_idx]
        p2_t1 = p2[t_idx + 1]

        def _branch(st: Tuple[int, int, int, int]) -> Tuple[Tuple[int, int, int, int], ...]:
            m_cur, c_cur, last_bit, k_runs = st
            one_node = (m_cur + 1, a_val * c_cur + p2_t, 1, k_runs)
            out_one = (one_node,) if pa[m_cur + 1] > p2_t1 else ()
            can_zero = t_idx > 0 and pa[m_cur] > p2_t1
            out_zero = ((m_cur, c_cur, 0, k_runs + (1 if last_bit == 1 else 0)),) if can_zero else ()
            return out_zero + out_one

        return tuple(chain.from_iterable(map(_branch, nodes)))

    final_nodes = reduce(_expand_step, range(eff_l), ((0, 0, 1, 0),))

    def _to_entry(st: Tuple[int, int, int, int]) -> Tuple[int, Tuple[int, int, int]]:
        m_ones, c_word, _lb, k_runs = st
        z_res = (-pow(a_val, -m_ones, mod_l) * c_val * c_word) & mask_l
        return (k_runs, (z_res, m_ones, c_word))

    tagged = sorted(map(_to_entry, final_nodes), key=lambda pair: pair[0])
    return dict(
        map(
            lambda kg: (kg[0], tuple(map(lambda p: p[1], kg[1]))),
            groupby(tagged, key=lambda pair: pair[0]),
        )
    )


def k_stratified_null_comparison(
    horizon: int = 16,
    k_max: int = 6,
    seed: int = 42,
    alpha_val: float = _DEFAULT_ALPHA_STAR,
) -> Dict[str, object]:
    """Compare exact `Z_L^{(+1, <= k)}` against reflected `3x - 1` and matched `3 mod 4` random controls."""
    eff_l = max(4, min(21, int(horizon)))
    mod_l = 1 << eff_l
    by_k = exact_ballot_tree_by_zero_runs(eff_l, a_val=3, c_val=1)
    rng = random.Random(seed)
    all_mod4_3 = tuple(range(3, mod_l, 4))
    ang_scale = 2.0 * math.pi / float(mod_l)

    def _stats_for_set(zs: Tuple[int, ...], excise_neg_cyc: bool = False) -> Dict[str, object]:
        n_sz = len(zs)
        if n_sz == 0:
            return {
                "min": -1,
                "mellin_alpha": 0.0,
                "fourier_r1_re": 0.0,
                "fourier_r1_im": 0.0,
                "sum_mod_2L": 0,
            }
        kept = tuple(filter(lambda z: z not in (1, 5, 17), zs)) if excise_neg_cyc else zs
        mu_val = min(kept) if kept else -1
        mellin = sum(map(lambda z: (float(z) + 1.0) ** (-alpha_val), zs))
        re_1 = sum(map(lambda z: math.cos(ang_scale * float(z)), zs)) / float(n_sz)
        im_1 = sum(map(lambda z: math.sin(ang_scale * float(z)), zs)) / float(n_sz)
        return {
            "min": mu_val,
            "mellin_alpha": round(mellin, 6),
            "fourier_r1_re": round(re_1, 6),
            "fourier_r1_im": round(im_1, 6),
            "sum_mod_2L": sum(zs) % mod_l,
        }

    k_keys = tuple(filter(lambda k_v: k_v <= k_max, sorted(by_k.keys())))

    def _row_for_k(k_val: int) -> Dict[str, object]:
        entries = by_k[k_val]
        z_pos = tuple(sorted(map(lambda e: e[0], entries)))
        z_neg = tuple(sorted(map(lambda z: mod_l - z, z_pos)))
        z_rnd = tuple(sorted(rng.sample(all_mod4_3, min(len(z_pos), len(all_mod4_3)))))
        p_pos = _stats_for_set(z_pos, excise_neg_cyc=False)
        p_neg = _stats_for_set(z_neg, excise_neg_cyc=True)
        p_rnd = _stats_for_set(z_rnd, excise_neg_cyc=False)
        n_w = len(z_pos)
        exp_min = float(mod_l) / float(n_w + 1)
        m_ratio = float(p_pos["mellin_alpha"]) / max(1e-12, float(p_rnd["mellin_alpha"]))
        return {
            "k_runs": k_val,
            "k_over_l": round(float(k_val) / float(eff_l), 4),
            "card_wk": n_w,
            "log2_card_over_l": round(math.log2(float(max(1, n_w))) / float(eff_l), 4),
            "mu_pos": p_pos["min"],
            "mu_neg_nc": p_neg["min"],
            "mu_rand": p_rnd["min"],
            "exp_rand_min": round(exp_min, 2),
            "mellin_pos": p_pos["mellin_alpha"],
            "mellin_rand": p_rnd["mellin_alpha"],
            "mellin_pos_over_rand": round(m_ratio, 4),
            "re1_pos": p_pos["fourier_r1_re"],
            "im1_pos": p_pos["fourier_r1_im"],
            "re1_rand": p_rnd["fourier_r1_re"],
            "im1_rand": p_rnd["fourier_r1_im"],
            "sum_mod_2L_pos": p_pos["sum_mod_2L"],
        }

    rows = tuple(map(_row_for_k, k_keys))
    cum_pos = tuple(sorted(chain.from_iterable(map(lambda kv: map(lambda e: e[0], by_k[kv]), k_keys))))
    return {
        "horizon": eff_l,
        "k_max": k_max,
        "total_words": sum(map(len, by_k.values())),
        "rows": rows,
        "cum_mu_pos": cum_pos[0] if cum_pos else -1,
    }


@dataclass(frozen=True)
class WuTargetSieveAnalyzer:
    """Frozen OOP facade for `#594` deep-horizon prefix sieving, tail Mellin, and backward exploration."""

    a_val: int = 3
    c_val: int = 1
    window_bits: int = 14
    l_cap: int = 600

    def build_sieve(self, window_bits: Optional[int] = None) -> ResidueClassSieve:
        return ResidueClassSieve.build(
            window_bits=self.window_bits if window_bits is None else window_bits,
            a_val=self.a_val,
            c_val=self.c_val,
        )

    def scan_champions(self, max_x: int = 1 << 18) -> Dict[str, object]:
        sieve = self.build_sieve()
        return WuRecordScanner(sieve=sieve, l_cap=self.l_cap).scan_champions_sieved(max_x=max_x)

    def windowed_mellin_dispersion_profile(
        self,
        horizon: int = 24,
        min_z: int = 31,
        max_z: int = 1 << 16,
        max_k_mod3: int = 4,
    ) -> Dict[str, object]:
        eff_w = min(self.window_bits, horizon)
        sieve = self.build_sieve(window_bits=eff_w)
        surv = WuRecordScanner(sieve=sieve, l_cap=max(self.l_cap, horizon)).windowed_survivors(
            horizon=horizon,
            min_z=min_z,
            max_z=max_z,
        )
        raw_surv = WuRecordScanner(sieve=sieve, l_cap=max(self.l_cap, horizon)).windowed_survivors(
            horizon=horizon,
            min_z=1,
            max_z=max_z,
        )
        raw_spec = WindowedZLSpectrum(horizon=horizon, c_val=self.c_val, min_z=1, max_z=max_z, survivors=raw_surv)
        tail_spec = WindowedZLSpectrum(horizon=horizon, c_val=self.c_val, min_z=min_z, max_z=max_z, survivors=surv)
        return {
            "raw": raw_spec.dispersion_profile(max_k_mod3=max_k_mod3),
            "tail": tail_spec.dispersion_profile(max_k_mod3=max_k_mod3),
            "speedup_est": round(1.0 / max(1e-12, sieve.survival_fraction), 3),
        }

    def polynomial_tube_profile(self, x0: int, horizon: int = 60) -> Dict[str, object]:
        return polynomial_tube_profile(x0=x0, a_val=self.a_val, c_val=self.c_val, horizon=horizon)

    def backward_preimage_explore(
        self,
        y_end: int,
        m_end: int,
        steps: int,
        max_nodes: int = 5000,
    ) -> Dict[str, object]:
        return BackwardPreimageExplorer(
            a_val=self.a_val,
            c_val=self.c_val,
            max_nodes=max_nodes,
        ).explore(y_end=y_end, m_end=m_end, steps=steps)

    def k_stratified_null_profile(
        self,
        horizon: int = 16,
        k_max: int = 6,
        seed: int = 42,
        alpha_val: float = _DEFAULT_ALPHA_STAR,
    ) -> Dict[str, object]:
        return k_stratified_null_comparison(
            horizon=horizon,
            k_max=k_max,
            seed=seed,
            alpha_val=alpha_val,
        )


__all__ = [
    "BackwardPreimageExplorer",
    "ResidueClassSieve",
    "WindowedZLSpectrum",
    "WuRecordScanner",
    "WuTargetSieveAnalyzer",
    "detect_orbit_cycle",
    "exact_ballot_tree_by_zero_runs",
    "k_stratified_null_comparison",
    "polynomial_tube_profile",
    "scan_record_champions",
    "strict_ballot_depth",
]

# APAF Bioinformatics | wu_target_sieve.py | Approved | 2026-12-19
