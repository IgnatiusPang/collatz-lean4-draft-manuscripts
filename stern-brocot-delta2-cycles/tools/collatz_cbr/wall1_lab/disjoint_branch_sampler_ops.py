"""Loop-free disjoint branch-set decomposition, antichain builders, and odd-cube partitioner.

Supports generalised odd shortcut maps `x -> (a*x + c)/2` (odd), `x/2` (even), including
`3x+1`, `3x-1`, `3x+5`, `3x+13`, `Foil 3` (`c = 9`), and `5x+1`. Strictly zero imperative
loops, Python 3.9.6-safe, and free of circular imports.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import count, islice, takewhile
import math
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer

try:
    import numpy as np  # type: ignore[import-not-found]
    HAS_NUMPY = True
except ImportError:  # pragma: no cover - verified via dual-interpreter runs
    np = None
    HAS_NUMPY = False


@dataclass(frozen=True)
class BranchChainSet:
    """Unique maximal unbranched chain terminated at a mod-3 branch root."""

    root: int
    members: Tuple[int, ...]
    next_branch_target: int
    live_mod3: bool


@dataclass(frozen=True)
class BranchLinkEdge:
    """Directed backward link `parent -> child = (2^a * parent - c) / a_mult`."""

    parent: int
    child: int
    exp_a: int
    live_child: bool


def _step_odd_map(x: int, a_mult: int, c_offset: int) -> int:
    return x >> 1 if (x & 1) == 0 else (a_mult * x + c_offset) >> 1


def _syracuse_odd_step(x: int, a_mult: int, c_offset: int) -> int:
    num = a_mult * x + c_offset
    tz = (num & -num).bit_length() - 1
    return num >> tz


def _next_odd_branch_info(
    x: int,
    a_mult: int,
    c_offset: int,
    max_hops: int = 128,
) -> Tuple[int, Tuple[int, ...], int]:
    """Walk forward from odd `x` until hitting a live root (`a_mult !| y`) or cycle/cap."""
    if x <= 0:
        return (x, (x,), 0)

    def _walk(
        state: Tuple[int, Tuple[int, ...], FrozenSet[int], bool],
        _idx: int,
    ) -> Tuple[int, Tuple[int, ...], FrozenSet[int], bool]:
        cur, path, seen, done = state
        if done:
            return state
        nxt = _syracuse_odd_step(cur, a_mult, c_offset)
        if nxt == cur or nxt in seen:
            return (nxt, path, seen, True)
        if nxt % a_mult != 0:
            return (nxt, path + (nxt,), seen | frozenset((nxt,)), True)
        return (nxt, path + (nxt,), seen | frozenset((nxt,)), False)

    target, path, _seen, _done = reduce(
        _walk,
        range(max_hops),
        (x, (x,), frozenset((x,)), False),
    )
    return (target, path, len(path) - 1)


def _trace_to_sink_memo(
    start: int,
    a_mult: int,
    c_offset: int,
    target_roots: FrozenSet[int],
    memo: Dict[int, int],
    max_steps: int = 512,
) -> int:
    """Resolve odd `start` to the first hit in `target_roots`, cycle min, or `0`, updating `memo`."""
    if start in memo:
        return memo[start]
    if start in target_roots:
        memo[start] = start
        return start

    def _advance(
        state: Tuple[int, Tuple[int, ...], Dict[int, int], Optional[int]],
        _idx: int,
    ) -> Tuple[int, Tuple[int, ...], Dict[int, int], Optional[int]]:
        cur, path, pos_map, resolved = state
        if resolved is not None:
            return state
        if cur in memo:
            return (cur, path, pos_map, memo[cur])
        if cur in target_roots:
            return (cur, path + (cur,), pos_map, cur)
        if cur in pos_map:
            cyc_slice = path[pos_map[cur] :]
            return (cur, path, pos_map, min(cyc_slice))
        if cur > (1 << 80):
            return (cur, path, pos_map, 0)
        nxt_pos = dict(pos_map)
        nxt_pos[cur] = len(path)
        nxt = _syracuse_odd_step(cur, a_mult, c_offset)
        return (nxt, path + (cur,), nxt_pos, None)

    _cur, path, _pos_map, resolved = reduce(
        _advance,
        range(max_steps),
        (start, (), {}, None),
    )
    label = 0 if resolved is None else resolved
    tuple(map(lambda node: memo.__setitem__(node, label), path))
    return label


class MaximalBranchDecompositionEngine(BaseDomainAnalyzer):
    """Decomposes odd integers into disjoint maximal unbranched chains ending at live roots."""

    def __init__(self, a_mult: int = 3, c_offset: int = 1) -> None:
        self.a_mult = int(a_mult)
        self.c_offset = int(c_offset)

    @property
    def domain_name(self) -> str:
        sign = "+" if self.c_offset >= 0 else "-"
        return f"maximal_branch_decomp_{self.a_mult}x{sign}{abs(self.c_offset)}"

    def build_chain_for_root(self, root: int, x_cap: int) -> BranchChainSet:
        """Build the maximal chain of odd integers `x <= x_cap` whose forward branch exits at `root`."""
        valid_root = root >= 1 and (root & 1) == 1
        if not valid_root:
            return BranchChainSet(root=root, members=(), next_branch_target=root, live_mod3=False)

        def _expand_down(
            state: Tuple[FrozenSet[int], FrozenSet[int]],
            _step: int,
        ) -> Tuple[FrozenSet[int], FrozenSet[int]]:
            visited, frontier = state
            if not frontier:
                return state

            def _multiples_of_a(y: int) -> FrozenSet[int]:
                exps = takewhile(lambda a: (y << a) - self.c_offset <= self.a_mult * x_cap, count(1))
                div_ok = filter(lambda a: ((y << a) - self.c_offset) % self.a_mult == 0, exps)
                raw = map(lambda a: ((y << a) - self.c_offset) // self.a_mult, div_ok)
                return frozenset(
                    filter(
                        lambda x: 1 <= x <= x_cap and (x & 1) == 1 and (x % self.a_mult) == 0 and x != y,
                        raw,
                    )
                )

            nxt = frozenset().union(*map(_multiples_of_a, frontier)) - visited
            return (visited | nxt, nxt)

        chain_set, _ = reduce(_expand_down, range(16), (frozenset((root,)), frozenset((root,))))
        nxt_root, _path, _hops = _next_odd_branch_info(root, self.a_mult, self.c_offset)
        return BranchChainSet(
            root=root,
            members=tuple(sorted(chain_set)),
            next_branch_target=nxt_root,
            live_mod3=(root % self.a_mult != 0),
        )

    def link_edges_from_root(self, root: int, x_cap: int) -> Tuple[BranchLinkEdge, ...]:
        """Enumerate direct odd Syracuse predecessor links from `root` up to `x_cap`."""
        exps = takewhile(lambda a: (root << a) - self.c_offset <= self.a_mult * x_cap, count(1))
        div_ok = filter(lambda a: ((root << a) - self.c_offset) % self.a_mult == 0, exps)

        def _mk(exp_a: int) -> Optional[BranchLinkEdge]:
            child = ((root << exp_a) - self.c_offset) // self.a_mult
            if child < 1 or child > x_cap or (child & 1) == 0 or child == root:
                return None
            return BranchLinkEdge(
                parent=root,
                child=child,
                exp_a=exp_a,
                live_child=(child % self.a_mult != 0),
            )

        return tuple(filter(None, map(_mk, div_ok)))


class BoundaryAntichainBuilder(BaseDomainAnalyzer):
    """Constructs Lean-matching boundary antichain roots (`orbitLiveSideRoot`, `fourPowLiveRoot`, cycles)."""

    def __init__(self, a_mult: int = 3, c_offset: int = 1) -> None:
        self.a_mult = int(a_mult)
        self.c_offset = int(c_offset)

    @property
    def domain_name(self) -> str:
        sign = "+" if self.c_offset >= 0 else "-"
        return f"boundary_antichain_{self.a_mult}x{sign}{abs(self.c_offset)}"

    def ext_live_child(self, y: int) -> int:
        """Canonical smallest live odd child `x_a = (2^a * y - c) / a_mult` with `a_mult !| x_a`."""
        exps = filter(lambda a: ((y << a) - self.c_offset) % self.a_mult == 0, count(1))
        candidates = map(lambda a: ((y << a) - self.c_offset) // self.a_mult, exps)
        live = filter(lambda x: x >= 1 and (x & 1) == 1 and (x % self.a_mult != 0) and x != y, candidates)
        return int(next(live, y))

    def four_pow_live_roots(self, count_k: int) -> Tuple[int, ...]:
        """Generate `count_k` live odd antichain seeds matching Lean `fourPowLiveRoot k = (4^k - 1) / 3`."""
        if self.a_mult == 3 and self.c_offset == 1:
            raw = map(lambda j: ((1 << (2 * j)) - 1) // 3, range(2, 2 + max(0, count_k) * 3))
            live = filter(lambda x: x >= 5 and (x & 1) == 1 and x % 3 != 0, raw)
            return tuple(islice(live, count_k))
        return self.generic_live_antichain(max_root=max(64, 16 * count_k), max_seeds=count_k)

    def orbit_live_side_roots(self, seed_x: int, steps: int = 16) -> Tuple[int, ...]:
        """Extract pairwise-distinct live odd side-branch roots along the forward orbit of `seed_x`."""
        def _advance(acc: Tuple[int, Tuple[int, ...]], _i: int) -> Tuple[int, Tuple[int, ...]]:
            cur, roots = acc
            nxt = _syracuse_odd_step(cur, self.a_mult, self.c_offset)
            side = self.ext_live_child(cur)
            add = (side,) if side != nxt and side not in roots else ()
            return (nxt, roots + add)

        _end, roots = reduce(_advance, range(max(0, steps)), (seed_x, ()))
        return roots

    def cycle_basin_roots(self) -> Tuple[int, ...]:
        """Return canonical minimal odd cycle seeds known for the active `(a_mult, c_offset)` map."""
        key = (self.a_mult, self.c_offset)
        known: Dict[Tuple[int, int], Tuple[int, ...]] = {
            (3, 1): (1,),
            (3, -1): (1, 5, 17),
            (3, 5): (1, 5, 19, 23, 187),
            (3, 13): (1, 5, 11, 13, 19),
            (3, 9): (9, 27),
            (5, 1): (1, 13, 17),
        }
        return known.get(key, (1,))

    def generic_live_antichain(self, max_root: int = 128, max_seeds: int = 8) -> Tuple[int, ...]:
        """Greedy antichain of odd live integers (`a_mult !| w`) with disjoint immediate paths."""
        odds = tuple(filter(lambda x: x % self.a_mult != 0, range(5, max_root + 1, 2)))
        target_set = frozenset(odds)

        def _pick(acc: Tuple[Tuple[int, ...], FrozenSet[int]], w: int) -> Tuple[Tuple[int, ...], FrozenSet[int]]:
            chosen, blocked = acc
            if len(chosen) >= max_seeds or w in blocked:
                return acc
            nxt, _path, _hops = _next_odd_branch_info(w, self.a_mult, self.c_offset, max_hops=16)
            if nxt in chosen:
                return acc
            return (chosen + (w,), blocked | frozenset((w,)))

        chosen, _ = reduce(_pick, filter(lambda x: x in target_set, odds), ((), frozenset()))
        return chosen


class DisjointBranchSetSampler(BaseDomainAnalyzer):
    """Loop-free functional partitioner and backward antichain sampler on `[1, 2^B)`."""

    def __init__(self, a_mult: int = 3, c_offset: int = 1) -> None:
        self.a_mult = int(a_mult)
        self.c_offset = int(c_offset)

    @property
    def domain_name(self) -> str:
        sign = "+" if self.c_offset >= 0 else "-"
        return f"disjoint_sampler_{self.a_mult}x{sign}{abs(self.c_offset)}"

    def shortcut_step(self, x: int) -> int:
        """Evaluate one generalised shortcut step."""
        return _step_odd_map(x, self.a_mult, self.c_offset)

    def syracuse_odd_step(self, x: int) -> int:
        """Evaluate one odd Syracuse step stripping all factors of `2`."""
        return _syracuse_odd_step(x, self.a_mult, self.c_offset)

    def live_syracuse_children(self, y: int, x_cap: int) -> Tuple[int, ...]:
        """Generate odd predecessors `x_a = (2^a * y - c) / a_mult <= x_cap` with `a_mult !| x_a`."""
        if y <= 0 or x_cap < 1:
            return ()
        exps = takewhile(lambda a: (y << a) - self.c_offset <= self.a_mult * x_cap, count(1))
        valid = filter(lambda a: ((y << a) - self.c_offset) % self.a_mult == 0, exps)
        raw_kids = map(lambda a: ((y << a) - self.c_offset) // self.a_mult, valid)
        return tuple(filter(lambda x: 1 <= x <= x_cap and (x & 1) == 1 and (x % self.a_mult != 0) and x != y, raw_kids))

    def sample_backward_live_tree(
        self,
        root: int,
        bits: int,
        max_generations: int = 24,
    ) -> FrozenSet[int]:
        """Return bounded odd live backward tree `ReachesSeed(root) cap [1, 2^B)`."""
        x_cap = (1 << bits) - 1

        def _gen(
            acc: Tuple[FrozenSet[int], FrozenSet[int]],
            _g: int,
        ) -> Tuple[FrozenSet[int], FrozenSet[int]]:
            visited, frontier = acc
            if not frontier:
                return acc
            nxt = frozenset().union(*map(lambda y: frozenset(self.live_syracuse_children(y, x_cap)), frontier))
            return (visited | frontier, nxt - visited - frontier)

        visited, frontier = reduce(_gen, range(max_generations), (frozenset(), frozenset((root,))))
        return visited | frontier

    def sample_backward_depth_layers(
        self,
        root: int,
        bits: int,
        max_generations: int = 20,
    ) -> Tuple[FrozenSet[int], ...]:
        """Return per-generation disjoint odd layers `(L_0, L_1, ...)` below `2^B`."""
        x_cap = (1 << bits) - 1

        def _gen(
            acc: Tuple[FrozenSet[int], Tuple[FrozenSet[int], ...]],
            _g: int,
        ) -> Tuple[FrozenSet[int], Tuple[FrozenSet[int], ...]]:
            visited, layers = acc
            cur = layers[-1]
            if not cur:
                return acc
            nxt = frozenset().union(*map(lambda y: frozenset(self.live_syracuse_children(y, x_cap)), cur)) - visited
            return (visited | nxt, layers + (nxt,)) if nxt else acc

        _seen, layers = reduce(_gen, range(max_generations), (frozenset((root,)), (frozenset((root,)),)))
        return layers

    def partition_odd_cube_fast(
        self,
        bits: int,
        target_roots: Sequence[int],
        max_steps: int = 512,
    ) -> Dict[int, FrozenSet[int]]:
        """Fast `O(2^B)` memoised forward-sink partition of all odd integers in `[1, 2^B)`."""
        root_set = frozenset(target_roots)
        memo: Dict[int, int] = {}
        odd_nodes = tuple(range(1, 1 << bits, 2))
        labels = tuple(
            map(
                lambda x: _trace_to_sink_memo(x, self.a_mult, self.c_offset, root_set, memo, max_steps),
                odd_nodes,
            )
        )
        buckets: Dict[int, List[int]] = {}
        tuple(
            map(
                lambda xl: buckets.setdefault(xl[1], []).append(xl[0]),
                zip(odd_nodes, labels),
            )
        )
        return dict(map(lambda kv: (kv[0], frozenset(kv[1])), sorted(buckets.items())))

    def verify_pairwise_disjoint(self, sets_map: Dict[int, FrozenSet[int]]) -> Dict[str, object]:
        """Verify that all branch sets in `sets_map` are pairwise disjoint."""
        vals = tuple(sets_map.values())
        total_sum = sum(map(len, vals))
        union_size = len(frozenset().union(*vals)) if vals else 0
        return {
            "num_sets": len(vals),
            "sum_sizes": total_sum,
            "union_size": union_size,
            "pairwise_disjoint": (total_sum == union_size),
            "overlap_count": total_sum - union_size,
        }

    def run_primal_thermodynamic_phase_and_policy_dv_q1_audit(
        self,
        fast_mode: bool = False,
    ) -> Dict[str, object]:
        """Run Tracks E1 (full-temp #667 phase diagram) and E2 (policy anatomy & DV bounds)."""
        b2_chk = _pt_pure_stdlib_b2_check()
        if not HAS_NUMPY:
            return {"tracks": ("E1", "E2"), "numpy_available": False, "collatz_conjecture_closed": False, "pure_stdlib_b2_check": b2_chk, "regimes": ()}
        specs: Tuple[Tuple[int, float, Tuple[int, ...], bool], ...] = (
            ((3, 1.0, (2, 3), True), (5, 0.65091864, (2,), True))
            if fast_mode
            else (
                (3, 0.80, (2, 3, 4, 5, 6, 7, 8), False), (3, 1.00, (2, 3, 4, 5, 6, 7, 8), True),
                (3, 1.15, (2, 3, 4, 5, 6, 7, 8), False), (3, 1.20, (2, 3, 4, 5, 6, 7, 8), True),
                (3, 1.25, (2, 3, 4, 5, 6, 7, 8), False), (3, 1.36, (2, 3, 4, 5, 6, 7, 8), False),
                (3, 1.60, (2, 3, 4, 5, 6, 7, 8), False), (3, 2.00, (2, 3, 4, 5, 6, 7, 8), True),
                (5, 0.55, (2, 3, 4, 5), False), (5, 0.65091864, (2, 3, 4, 5), True),
                (5, 0.72, (2, 3, 4, 5), True), (5, 0.785, (2, 3, 4, 5), False),
                (5, 0.90, (2, 3, 4, 5), False), (5, 1.00, (2, 3, 4, 5), True),
            )
        )
        regimes = tuple(map(lambda s: _pt_run_regime_np(s[0], s[1], s[2], s[3]), specs))
        return {"tracks": ("E1", "E2"), "numpy_available": True, "collatz_conjecture_closed": False, "pure_stdlib_b2_check": b2_chk, "regimes": regimes}


def _pt_ord2(p: int, k: int) -> int:
    mod_pk, tot = p ** k, (p - 1) * (p ** (k - 1))
    return next(filter(lambda d: tot % d == 0 and pow(2, d, mod_pk) == 1, range(1, tot + 1)))


def _pt_pure_stdlib_b2_check() -> Dict[str, object]:
    """Pure-Python exact Bellman, #667 free energy, and LB_1 check at p=3, B=2, alpha=1.0."""
    p, b_lvl, alpha = 3, 2, 1.0
    d_b1, mod_b, mod_hi = _pt_ord2(p, b_lvl + 1), p ** b_lvl, p ** (b_lvl + 1)
    states = tuple(filter(lambda u: u % p != 0, range(1, mod_b)))
    n_st, inv2, q_b = len(states), (mod_hi + 1) // 2, 2.0 ** (-alpha)
    norm_q = (1.0 - q_b) / (1.0 - (q_b ** d_b1))
    q_w = tuple(map(lambda i: norm_q * (q_b ** i), range(d_b1)))
    orbs = tuple(map(lambda w: dict(map(lambda i: ((((p * w + 1) * inv2) * pow(inv2, i, mod_hi)) % mod_hi, i), range(d_b1))), states))
    lift_rows = tuple(map(lambda u: tuple(map(lambda j: tuple(map(lambda pr: (pr[0], float(p) * q_w[pr[1][u + j * mod_b]], pr[1][u + j * mod_b]), filter(lambda pr: (u + j * mod_b) in pr[1], enumerate(orbs)))), range(p))), states))
    v_s = reduce(lambda vv, _it: (lambda raw: tuple(map(lambda x: x / max(raw), raw)))(tuple(map(lambda ul: min(map(lambda cs: sum(map(lambda wc: wc[1] * vv[wc[0]], cs), 0.0), ul)), lift_rows))), range(350), tuple(map(lambda _i: 1.0, range(n_st))))
    rv = tuple(map(lambda ul: tuple(map(lambda cs: sum(map(lambda wc: wc[1] * v_s[wc[0]], cs), 0.0), ul)), lift_rows))
    oj = tuple(map(lambda vals: min(range(p), key=lambda j: vals[j]), rv))
    rho = sum(map(lambda ui: rv[ui][oj[ui]] / v_s[ui], range(n_st)), 0.0) / float(n_st)
    sig = tuple(map(lambda ui: lift_rows[ui][oj[ui]], range(n_st)))
    mat_a = tuple(map(lambda wi: tuple(map(lambda ui: sum(map(lambda t: t[1], filter(lambda t: t[0] == wi, sig[ui])), 0.0), range(n_st))), range(n_st)))
    m_st = tuple(map(lambda wi: tuple(map(lambda ui: next(map(lambda t: t[2], filter(lambda t: t[0] == wi, sig[ui])), -1), range(n_st))), range(n_st)))
    nu_s = reduce(lambda nv, _it: (lambda nxt: tuple(map(lambda x: x / max(nxt), nxt)))(tuple(map(lambda wi: sum(map(lambda ui: mat_a[wi][ui] * nv[ui], range(n_st)), 0.0), range(n_st)))), range(400), tuple(map(lambda _i: 1.0, range(n_st))))
    z_nv = sum(map(lambda ui: nu_s[ui] * v_s[ui], range(n_st)), 0.0)
    tmu = tuple(map(lambda ui: (nu_s[ui] * v_s[ui]) / z_nv, range(n_st)))
    tq = tuple(map(lambda wi: tuple(map(lambda ui: (mat_a[wi][ui] * nu_s[ui]) / (rho * nu_s[wi]), range(n_st))), range(n_st)))
    v_bar = 1.0 + sum(map(lambda wi: sum(map(lambda ui: (tmu[wi] * tq[wi][ui]) * float(m_st[wi][ui]) if m_st[wi][ui] >= 0 else 0.0, range(n_st)), 0.0), range(n_st)), 0.0)
    h_rate = sum(map(lambda wi: tmu[wi] * sum(map(lambda ui: 0.0 if tq[wi][ui] <= 0.0 else -tq[wi][ui] * math.log(tq[wi][ui]), range(n_st)), 0.0), range(n_st)), 0.0)
    fe_res = abs((math.log(rho * (float(p) ** (alpha - 1.0)) / ((2.0 ** alpha) - 1.0)) + math.log1p(-(2.0 ** (-float(d_b1) * alpha)))) - (alpha * (math.log(float(p)) - v_bar * math.log(2.0)) + h_rate))
    z1 = tuple(map(lambda cs: sum(map(lambda t: t[1], cs), 0.0), sig))
    mu1 = reduce(lambda mv, _it: (lambda nxt: tuple(map(lambda x: x / sum(nxt), nxt)))(tuple(map(lambda wi: sum(map(lambda ui: mv[ui] * (mat_a[wi][ui] / z1[ui]), range(n_st)), 0.0), range(n_st)))), range(400), tuple(map(lambda _i: 1.0 / float(n_st), range(n_st))))
    return {"p": p, "B": b_lvl, "alpha": alpha, "rho": rho, "v_bar": v_bar, "H_rate": h_rate, "free_energy_residual": fe_res, "exp_lb1": math.exp(sum(map(lambda ui: mu1[ui] * math.log(z1[ui]), range(n_st)), 0.0))}


def _pt_inv2_pows_np(mod_hi: int, inv2: int, m_cap: int) -> "np.ndarray":
    steps = max(1, (m_cap - 1).bit_length())
    return reduce(lambda a, _s: np.concatenate((a, (a * int(pow(inv2, len(a), mod_hi))) % mod_hi))[:m_cap], range(steps), np.array([inv2 % mod_hi], dtype=np.int64))[:m_cap]


def _pt_build_sparse_kernel_np(p: int, alpha: float, b_lvl: int) -> Dict[str, object]:
    d_b, d_b1, mod_b, mod_hi = _pt_ord2(p, b_lvl), _pt_ord2(p, b_lvl + 1), p ** b_lvl, p ** (b_lvl + 1)
    m_cap = min(d_b1, 160)
    all_b = np.arange(1, mod_b, dtype=np.int64)
    states_b = all_b[all_b % p != 0]
    n_st = int(states_b.shape[0])
    r_to_u = np.full(mod_b, -1, dtype=np.int64)
    r_to_u[states_b] = np.arange(n_st, dtype=np.int64)
    i_idx = np.arange(m_cap, dtype=np.int64)
    q_base = 2.0 ** (-alpha)
    x_b1 = 0.0 if (float(d_b1) * alpha >= 700.0) else (2.0 ** (-float(d_b1) * alpha))
    w_i = (float(p) * (1.0 - q_base) / (1.0 - x_b1)) * np.power(q_base, i_idx.astype(np.float64))
    r_mat = (((p * states_b + 1) % mod_hi)[:, None] * _pt_inv2_pows_np(mod_hi, (mod_hi + 1) // 2, m_cap)[None, :]) % mod_hi
    return {
        "n_st": n_st, "mod_b": mod_b, "d_b": d_b, "d_b1": d_b1, "x_b1": x_b1,
        "states_b": states_b, "r_to_u": r_to_u,
        "lift_flat": (r_to_u[r_mat % mod_b] * p + (r_mat // mod_b)).ravel(),
        "w_src_flat": np.repeat(np.arange(n_st, dtype=np.int64), m_cap),
        "wt_flat": np.tile(w_i, n_st), "step_flat": np.tile(i_idx, n_st),
    }


def _pt_policy_eval_np(n_st: int, src_e: "np.ndarray", dst_e: "np.ndarray", wt_e: "np.ndarray", iters: int) -> Tuple[float, "np.ndarray", "np.ndarray"]:
    def _pv(v: "np.ndarray", _i: int) -> "np.ndarray":
        nxt = np.bincount(dst_e, weights=wt_e * v[src_e], minlength=n_st)
        return nxt / float(nxt.max()) if float(nxt.max()) > 0.0 else np.ones(n_st, dtype=np.float64)

    def _pl(nu: "np.ndarray", _i: int) -> "np.ndarray":
        nxt = np.bincount(src_e, weights=wt_e * nu[dst_e], minlength=n_st)
        return nxt / float(nxt.max()) if float(nxt.max()) > 0.0 else np.ones(n_st, dtype=np.float64)

    v_s = reduce(_pv, range(iters), np.ones(n_st, dtype=np.float64))
    pv = np.bincount(dst_e, weights=wt_e * v_s[src_e], minlength=n_st)
    pos = v_s > 1e-15
    rho = float(np.mean(pv[pos] / v_s[pos])) if bool(np.any(pos)) else 0.0
    return (rho, v_s, reduce(_pl, range(iters), np.ones(n_st, dtype=np.float64)))


def _pt_dv_block_np(n_st: int, src_e: "np.ndarray", dst_e: "np.ndarray", wt_e: "np.ndarray", k_step: int) -> float:
    zk_safe = np.maximum(reduce(lambda vec, _i: np.bincount(dst_e, weights=wt_e * vec[src_e], minlength=n_st), range(k_step), np.ones(n_st, dtype=np.float64)), 1e-300)

    def _mu_step(mv: "np.ndarray", _i: int) -> "np.ndarray":
        nxt = reduce(lambda vec, _j: np.bincount(src_e, weights=wt_e * vec[dst_e], minlength=n_st), range(k_step), mv / zk_safe)
        return nxt / float(nxt.sum()) if float(nxt.sum()) > 0.0 else mv

    mu_k = reduce(_mu_step, range(260 if k_step <= 4 else 140), np.full(n_st, 1.0 / float(n_st)))
    return math.exp(float(np.sum(mu_k * np.log(zk_safe))) / float(k_step))


def _pt_dv_beta_np(n_st: int, src_e: "np.ndarray", dst_e: "np.ndarray", wt_e: "np.ndarray", beta: float) -> float:
    wb = np.power(np.maximum(wt_e, 1e-300), beta)
    qb = wb / np.maximum(np.bincount(dst_e, weights=wb, minlength=n_st), 1e-300)[dst_e]
    mu_b = reduce(lambda mv, _i: (lambda n: n / float(n.sum()) if float(n.sum()) > 0.0 else mv)(np.bincount(src_e, weights=qb * mv[dst_e], minlength=n_st)), range(300), np.full(n_st, 1.0 / float(n_st)))
    return math.exp(float(np.sum(mu_b * np.bincount(dst_e, weights=qb * np.log(np.maximum(wt_e, 1e-300) / np.maximum(qb, 1e-300)), minlength=n_st))))


def _pt_solve_level_np(p: int, alpha: float, b_lvl: int, prev_state: Optional[Dict[str, object]], full_e2: bool) -> Tuple[Dict[str, object], Dict[str, object]]:
    kern = _pt_build_sparse_kernel_np(p, alpha, b_lvl)
    n_st, mod_b, d_b1, x_b1 = int(kern["n_st"]), int(kern["mod_b"]), int(kern["d_b1"]), float(kern["x_b1"])
    states_b, r_to_u, lift_flat, w_src, wt_flat, step_flat = kern["states_b"], kern["r_to_u"], kern["lift_flat"], kern["w_src_flat"], kern["wt_flat"], kern["step_flat"]
    n_it = 700 if b_lvl >= 6 else 450

    def _bstep(vv: "np.ndarray", _i: int) -> "np.ndarray":
        raw = np.bincount(lift_flat, weights=wt_flat * vv[w_src], minlength=n_st * p).reshape(n_st, p).min(axis=1)
        return raw / float(raw.max()) if float(raw.max()) > 0.0 else np.ones(n_st, dtype=np.float64)

    v_s = reduce(_bstep, range(n_it), np.ones(n_st, dtype=np.float64))
    raw_all = np.bincount(lift_flat, weights=wt_flat * v_s[w_src], minlength=n_st * p).reshape(n_st, p)
    opt_j = np.argmin(raw_all, axis=1)
    rv_opt, pos = raw_all[np.arange(n_st), opt_j], v_s > 1e-15
    rho = float(np.mean(rv_opt[pos] / v_s[pos])) if bool(np.any(pos)) else 0.0
    bell_res = float(np.max(np.abs(rv_opt[pos] / v_s[pos] - rho))) if bool(np.any(pos)) else 0.0
    sel = (lift_flat % p) == opt_j[lift_flat // p]
    src_e, dst_e, wt_e, st_e = w_src[sel], lift_flat[sel] // p, wt_flat[sel], step_flat[sel]
    _, _, nu_s = _pt_policy_eval_np(n_st, src_e, dst_e, wt_e, n_it)
    tmu = (nu_s * v_s) / float(np.sum(nu_s * v_s)) if float(np.sum(nu_s * v_s)) > 0.0 else np.full(n_st, 1.0 / float(n_st))
    tq = (wt_e * nu_s[dst_e]) / (rho * np.maximum(nu_s, 1e-300)[src_e])
    tq_p = tq > 0.0
    v_bar = 1.0 + float(np.sum((tmu[src_e] * tq) * st_e.astype(np.float64)))
    h_rate = float(-np.sum(tmu[src_e[tq_p]] * tq[tq_p] * np.log(tq[tq_p])))
    h_max = v_bar * math.log(v_bar) - ((v_bar - 1.0) * math.log(v_bar - 1.0) if v_bar > 1.0 else 0.0)
    mu_val = rho * ((float(p) ** (alpha - 1.0)) / ((2.0 ** alpha) - 1.0))
    fe_res = abs((math.log(max(mu_val, 1e-300)) + math.log1p(-x_b1)) - (alpha * (math.log(float(p)) - v_bar * math.log(2.0)) + h_rate))
    h_unw = reduce(lambda hv, _i: np.bincount(lift_flat // p, weights=(wt_flat / float(p)) * hv[w_src], minlength=n_st), range(300 if b_lvl < 6 else 450), np.ones(n_st, dtype=np.float64))
    h_unw = h_unw / float(np.mean(h_unw))
    row: Dict[str, object] = {
        "p": p, "alpha": alpha, "B": b_lvl, "d_B1": d_b1, "n_st": n_st,
        "rho": rho, "B_neg_log_rho": float(b_lvl) * (-math.log(max(rho, 1e-300))), "rho_pow_B": rho ** b_lvl,
        "v_bar": v_bar, "H_rate": h_rate, "H_max": h_max, "delta_ent": h_max - math.log(float(p)) - h_rate,
        "phi_alpha": (alpha * math.log(2.0)) * v_bar - math.log((2.0 ** alpha) - 1.0) - h_max,
        "mu_val": mu_val, "bellman_res": bell_res, "free_energy_residual": fe_res,
    }
    if full_e2:
        log_n, tmu_p = math.log(float(n_st)), tmu[tmu > 0.0]
        corner_idx = int(r_to_u[(-pow(p - 2, -1, mod_b)) % mod_b])
        nu_n = nu_s / max(float(np.sum(nu_s)), 1e-300)
        same_digit_frac, tmu_in_prev = None, None
        h_prev_lift = np.ones(n_st, dtype=np.float64)
        if prev_state is not None:
            p_mod, p_oj, p_rtu, p_hu = int(prev_state["mod_b"]), prev_state["opt_j"], prev_state["r_to_u"], prev_state["h_unw"]
            pu = p_rtu[states_b % p_mod]
            same_digit_frac, tmu_in_prev = float(np.mean(opt_j == p_oj[pu])), float(np.sum(tmu[(states_b // p_mod) == p_oj[pu]]))
            h_prev_lift = p_hu[pu]
        best_beta, exp_lb_beta = max(map(lambda bt: (bt, _pt_dv_beta_np(n_st, src_e, dst_e, wt_e, bt)), (0.4, 0.6, 0.8, 0.9, 1.0, 1.15, 1.3)), key=lambda pr: pr[1])
        g_j = np.argmin(np.bincount(lift_flat, weights=wt_flat * h_unw[w_src], minlength=n_st * p).reshape(n_st, p), axis=1)
        g_mask, r_mask = (lift_flat % p) == g_j[lift_flat // p], (lift_flat % p) == (((states_b * 2654435761 + 1013904223) >> 16) % p)[lift_flat // p]
        p_it = 350 if b_lvl < 6 else 500
        rho_greedy, _, _ = _pt_policy_eval_np(n_st, w_src[g_mask], lift_flat[g_mask] // p, wt_flat[g_mask], p_it)
        rho_rand, _, _ = _pt_policy_eval_np(n_st, w_src[r_mask], lift_flat[r_mask] // p, wt_flat[r_mask], p_it)
        q_vec = v_s / np.maximum(h_prev_lift, 1e-300)
        q_mean = float(np.mean(q_vec))
        row.update({
            "d1": float(-np.sum(tmu_p * np.log(tmu_p))) / log_n if log_n > 0.0 else 0.0,
            "d2": -math.log(max(float(np.sum(tmu * tmu)), 1e-300)) / log_n if log_n > 0.0 else 0.0,
            "tmu_corner": float(tmu[corner_idx]) if corner_idx >= 0 else 0.0, "nu_corner": float(nu_n[corner_idx]) if corner_idx >= 0 else 0.0,
            "same_digit_frac": same_digit_frac, "tmu_in_prev_section": tmu_in_prev,
            "exp_haar_log": math.exp(float(np.mean(np.log(np.maximum(np.bincount(dst_e, weights=wt_e, minlength=n_st), 1e-300))))),
            "exp_lb_1": _pt_dv_block_np(n_st, src_e, dst_e, wt_e, 1), "exp_lb_2": _pt_dv_block_np(n_st, src_e, dst_e, wt_e, 2),
            "exp_lb_4": _pt_dv_block_np(n_st, src_e, dst_e, wt_e, 4), "exp_lb_B": _pt_dv_block_np(n_st, src_e, dst_e, wt_e, b_lvl),
            "best_beta": best_beta, "exp_lb_beta": exp_lb_beta, "rho_greedy": rho_greedy, "rho_rand": rho_rand,
            "q_min_over_pi": float(np.min(q_vec)) / q_mean if q_mean > 0.0 else 0.0,
            "q_max_over_pi": float(np.max(q_vec)) / q_mean if q_mean > 0.0 else 0.0, "rho_pow_neg_b": rho ** (-b_lvl),
        })
    return (row, {"mod_b": mod_b, "opt_j": opt_j, "r_to_u": r_to_u, "h_unw": h_unw})


def _pt_run_regime_np(p: int, alpha: float, b_list: Tuple[int, ...], full_e2: bool) -> Dict[str, object]:
    _, rows = reduce(lambda acc, b: (lambda rn: (rn[1], acc[1] + (rn[0],)))(_pt_solve_level_np(p, alpha, b, acc[0], full_e2)), b_list, (None, ()))
    return {"p": p, "alpha": alpha, "full_e2": full_e2, "rows": rows}


__all__ = [
    "BoundaryAntichainBuilder",
    "BranchChainSet",
    "BranchLinkEdge",
    "DisjointBranchSetSampler",
    "MaximalBranchDecompositionEngine",
]

# APAF Bioinformatics | disjoint_branch_sampler_ops.py | Approved | 2026-12-25
