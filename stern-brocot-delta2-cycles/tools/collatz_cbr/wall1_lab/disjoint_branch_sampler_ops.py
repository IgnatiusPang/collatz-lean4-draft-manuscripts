"""Loop-free disjoint branch-set decomposition, antichain builders, and odd-cube partitioner.

Supports generalised odd shortcut maps `x -> (a*x + c)/2` (odd), `x/2` (even), including
`3x+1`, `3x-1`, `3x+5`, `3x+13`, `Foil 3` (`c = 9`), and `5x+1`. Strictly zero imperative
loops, Python 3.9.6-safe, and free of circular imports.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import count, islice, takewhile
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer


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


__all__ = [
    "BoundaryAntichainBuilder",
    "BranchChainSet",
    "BranchLinkEdge",
    "DisjointBranchSetSampler",
    "MaximalBranchDecompositionEngine",
]

# APAF Bioinformatics | disjoint_branch_sampler_ops.py | Approved | 2026-12-23
