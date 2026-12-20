"""Core adelic pruned-tree domain model and four projection shadows (`R_{>0} x Z_2 x Z_3`).

Unifies the four geometric structures discovered across Lean #550-#600 as projections of a
single immutable `AdelicPrunedTree`:
1. `ArchimedeanFunnelProjection` (#550/#594/#596 cone, funnel margins, +1/-1 slope bifurcation)
2. `UltrametricCantorCutProjection` (#597 Pillar 3 interior cut `r_3(w_{<=t}) = x_t = r_2(w_{>t})`)
3. `PascalLightConeProjection` (#592/#595/#600/DE-0257 coherent D-step Pascal light-cone)
4. `ProjectiveUnitHyperplaneProjection` (#598/#599 ordered `{2, 3}`-unit hyperplanes)
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from functools import lru_cache, reduce
from itertools import chain, groupby
import math
from typing import Dict, Sequence, Tuple

from .domain_base import word_c_step
from .fourier_2adic import exact_mu_single_r
from .grid2d import LOG2_DIV_LOG3
from .models import ShortcutMap
from .post598_algebra_primitives import RunPairChainExtractor
from .post598_pascal_supermartingale import PascalPhysicalSupermartingale


def make_adelic_coordinate(
    a_val: int,
    c_val: int,
    depth_t: int,
    odd_steps_m: int,
    z_addr: int,
    x_state: int,
    word_bits: Tuple[int, ...],
    word_c: int,
    is_aperiodic: bool,
) -> AdelicCoordinate:
    """Construct an `AdelicCoordinate` with exact `2`-adic and `a`-adic addresses."""
    mod2 = 1 << depth_t
    pow_a = a_val ** odd_steps_m
    r2_res = ((-c_val * pow(a_val, -odd_steps_m, mod2) * word_c) % mod2) if depth_t > 0 else 0
    r3_res = ((c_val * pow(2, -depth_t, pow_a) * word_c) % pow_a) if odd_steps_m > 0 else 0
    slope_def = float(odd_steps_m) * math.log2(float(a_val)) - float(depth_t)
    margin = float(odd_steps_m) - (float(depth_t) / math.log2(float(a_val)))
    return AdelicCoordinate(
        a_val=a_val,
        c_val=c_val,
        depth_t=depth_t,
        odd_steps_m=odd_steps_m,
        z_address=z_addr,
        x_state=x_state,
        word_bits=word_bits,
        word_c=word_c,
        r2_residue=r2_res,
        r3_residue=r3_res,
        archimedean_slope_defect=slope_def,
        is_aperiodic=is_aperiodic,
        ballot_margin=margin,
    )


@dataclass(frozen=True)
class AdelicCoordinate:
    """Simultaneous `R_{>0} x Z_2 x Z_3` coordinate attached to one strict-ballot tree vertex."""

    a_val: int
    c_val: int
    depth_t: int
    odd_steps_m: int
    z_address: int
    x_state: int
    word_bits: Tuple[int, ...]
    word_c: int
    r2_residue: int
    r3_residue: int
    archimedean_slope_defect: float
    is_aperiodic: bool
    ballot_margin: float

    def verify_adelic_congruences(self) -> bool:
        """Verify exact integer conservation plus `2`-adic and `a`-adic address congruences."""
        mod2 = 1 << self.depth_t
        pow_a = self.a_val ** self.odd_steps_m
        int_ok = (mod2 * self.x_state) == (pow_a * self.z_address + self.c_val * self.word_c)
        r2_ok = (
            ((pow_a * self.r2_residue + self.c_val * self.word_c) % mod2 == 0)
            and (self.r2_residue == (self.z_address % mod2))
            if self.depth_t > 0
            else self.r2_residue == 0
        )
        r3_ok = (
            ((mod2 * self.r3_residue - self.c_val * self.word_c) % pow_a == 0)
            and (self.r3_residue == (self.x_state % pow_a))
            if self.odd_steps_m > 0
            else self.r3_residue == 0
        )
        return int_ok and r2_ok and r3_ok


@dataclass(frozen=True)
class PrunedTreeNode:
    """One strict-ballot vertex together with its live-child and pruned-fork flags."""

    coord: AdelicCoordinate
    even_child_alive: bool
    odd_child_alive: bool

    @property
    def alive_children_count(self) -> int:
        return int(self.even_child_alive) + int(self.odd_child_alive)

    @property
    def is_pruned_fork(self) -> bool:
        """True when the strict-ballot boundary kills exactly one of the two lifts."""
        return self.even_child_alive != self.odd_child_alive

    @property
    def is_free_fork(self) -> bool:
        """True when both the `0`-lift and `1`-lift survive the strict-ballot cut."""
        return self.even_child_alive and self.odd_child_alive


@dataclass(frozen=True)
class ProjectionShadow:
    """Immutable typed summary returned by any `AdelicProjection.project(tree)`."""

    projection_name: str
    horizon_l: int
    a_val: int
    c_val: int
    exact_viols: int
    summary: Dict[str, object]

    def to_dict(self) -> Dict[str, object]:
        return {
            "projection_name": self.projection_name,
            "horizon_l": self.horizon_l,
            "a_val": self.a_val,
            "c_val": self.c_val,
            "exact_viols": self.exact_viols,
            "summary": dict(self.summary),
        }


class AdelicProjection(ABC):
    """Abstract base class for one projection shadow of `AdelicPrunedTree`."""

    @property
    @abstractmethod
    def projection_name(self) -> str:
        """Canonical identifier used by `CrossProjectionCoupler` Gate 6 checks."""

    @abstractmethod
    def project(self, tree: AdelicPrunedTree) -> ProjectionShadow:
        """Compute this projection's shadow summary and exact violation count."""


@dataclass(frozen=True)
class AdelicTreeStepEngine:
    """Single-source-of-truth strict-ballot transition engine for `R_{>0} x Z_2 x Z_3` nodes."""

    a_val: int = 3
    c_val: int = 1

    def child_flags(
        self,
        x_cur: int,
        m_cur: int,
        next_p2: int,
    ) -> Tuple[bool, bool, int, int, int, int]:
        """Return `(ok0, ok1, b0, x0_next, b1, x1_next)` under strict ballot `a^m > next_p2`."""
        a_i = self.a_val
        c_i = self.c_val
        b0 = x_cur & 1
        m0 = m_cur + b0
        x0_nxt = ((a_i * x_cur + c_i) >> 1) if b0 else (x_cur >> 1)
        x1_in = x_cur + (a_i ** m_cur)
        b1 = x1_in & 1
        m1 = m_cur + b1
        x1_nxt = ((a_i * x1_in + c_i) >> 1) if b1 else (x1_in >> 1)
        return (
            (a_i ** m0) > next_p2,
            (a_i ** m1) > next_p2,
            b0,
            x0_nxt,
            b1,
            x1_nxt,
        )

    def root_node(self) -> PrunedTreeNode:
        """Return the depth-`0` strict-ballot root vertex."""
        root_coord = make_adelic_coordinate(self.a_val, self.c_val, 0, 0, 0, 0, (), 0, True)
        root_flags = self.child_flags(0, 0, 2)
        return PrunedTreeNode(root_coord, root_flags[0], root_flags[1])

    def expand_node(
        self,
        node: PrunedTreeNode,
        compute_aperiodic: bool = False,
        check_next_flags: bool = True,
    ) -> Tuple[PrunedTreeNode, ...]:
        """Expand one strict-ballot vertex into its surviving `0`-lift and `1`-lift children."""
        c0 = node.coord
        t_idx = c0.depth_t
        step_p2 = 1 << t_idx
        next_t = t_idx + 1
        next_p2 = 1 << (t_idx + 2)
        ok0, ok1, b0, x0_nxt, b1, x1_nxt = self.child_flags(
            c0.x_state, c0.odd_steps_m, 1 << next_t
        )
        sm = ShortcutMap(self.a_val, self.c_val) if compute_aperiodic else None

        def _build_child(alive: bool, z_bit: int, b_val: int, x_nxt: int) -> Tuple[PrunedTreeNode, ...]:
            if not alive:
                return ()
            z_nxt = c0.z_address | z_bit
            m_nxt = c0.odd_steps_m + b_val
            wc_nxt = word_c_step(c0.word_c, b_val, t_idx, self.a_val)
            bits_nxt = c0.word_bits + (b_val,)
            aper = True
            if sm is not None:
                orb = sm.orbit(z_nxt, next_t)
                aper = len(set(orb.states)) == len(orb.states)
            coord_nxt = make_adelic_coordinate(
                self.a_val, self.c_val, next_t, m_nxt, z_nxt, x_nxt, bits_nxt, wc_nxt, aper
            )
            if not check_next_flags:
                return (PrunedTreeNode(coord_nxt, False, False),)
            nxt_f = self.child_flags(x_nxt, m_nxt, next_p2)
            return (PrunedTreeNode(coord_nxt, nxt_f[0], nxt_f[1]),)

        return _build_child(ok0, 0, b0, x0_nxt) + _build_child(ok1, step_p2, b1, x1_nxt)


@dataclass(frozen=True)
class TreeEdge:
    """Directed strict-ballot edge connecting one parent vertex to one surviving child."""

    parent_z: int
    child_z: int
    depth_t: int
    bit_val: int
    is_pruned_edge: bool


@dataclass(frozen=True)
class TwinPair:
    """Pair of leaf vertices sharing an exact `depth_t` prefix and diverging at bit `depth_t`."""

    prefix_z: int
    depth_t: int
    node_0: PrunedTreeNode
    node_1: PrunedTreeNode
    carry_delta: int
    r3_shared: int


class AbstractAdelicTree(ABC):
    """Polymorphic root ABC unifying exact, compressed-DAG, run-pair, and MITM Collatz trees."""

    @property
    @abstractmethod
    def horizon_l(self) -> int:
        """Total step horizon `L` represented by this tree."""

    @property
    @abstractmethod
    def a_val(self) -> int:
        """Affine multiplier `a` (typically `3` for Collatz)."""

    @property
    @abstractmethod
    def c_val(self) -> int:
        """Affine offset `c` (typically `+1` for Collatz)."""

    @property
    @abstractmethod
    def leaf_count(self) -> int:
        """Number of surviving leaf states or words at `horizon_l`."""

    @abstractmethod
    def node_count_at(self, depth_t: int) -> int:
        """Number of surviving vertices (or compressed states) at depth `depth_t`."""

    @abstractmethod
    def free_depths(self) -> Tuple[int, ...]:
        """Return depths `t -> t + 1` where every live node survives both `0` and `1` lifts."""

    @abstractmethod
    def pruned_depths(self) -> Tuple[int, ...]:
        """Return depths `t -> t + 1` where the strict-ballot cut prunes at least one lift."""

    @abstractmethod
    def prune_events_by_depth(self) -> Tuple[Dict[str, object], ...]:
        """Summarise free vs. pruned transitions at every depth `0 <= t < horizon_l`."""

    @abstractmethod
    def hamming_slice_counts(self, depth_t: int) -> Dict[int, int]:
        """Return mapping `m_ones -> count` across surviving vertices at `depth_t`."""


@dataclass(frozen=True)
class ExactAdelicPrunedTree(AbstractAdelicTree):
    """Immutable strict-ballot parity tree embedded in `R_{>0} x Z_2 x Z_3`."""

    _horizon_l: int
    _a_val: int
    _c_val: int
    levels: Tuple[Tuple[PrunedTreeNode, ...], ...]

    @property
    def horizon_l(self) -> int:
        return self._horizon_l

    @property
    def a_val(self) -> int:
        return self._a_val

    @property
    def c_val(self) -> int:
        return self._c_val

    @property
    def leaf_count(self) -> int:
        return len(self.leaves)

    @property
    def leaves(self) -> Tuple[PrunedTreeNode, ...]:
        """Return sorted leaf vertices at depth `horizon_l`."""
        return self.levels[self._horizon_l] if self.levels else ()

    @property
    def aperiodic_leaves(self) -> Tuple[PrunedTreeNode, ...]:
        """Return leaves whose orbit states are pairwise distinct (stripping `{1, 5, 17}` cycles)."""
        return tuple(filter(lambda n: n.coord.is_aperiodic, self.leaves))

    def node_count_at(self, depth_t: int) -> int:
        eff_t = max(0, min(self._horizon_l, int(depth_t)))
        return len(self.levels[eff_t])

    def free_depths(self) -> Tuple[int, ...]:
        return tuple(
            map(
                lambda ev: int(ev["next_depth"]),
                filter(lambda ev: bool(ev["is_pure_free_step"]), self.prune_events_by_depth()),
            )
        )

    def pruned_depths(self) -> Tuple[int, ...]:
        return tuple(
            map(
                lambda ev: int(ev["next_depth"]),
                filter(lambda ev: not bool(ev["is_pure_free_step"]), self.prune_events_by_depth()),
            )
        )

    def hamming_slice(self, depth_t: int, m_val: int) -> Tuple[PrunedTreeNode, ...]:
        """Return all vertices at `depth_t` with exact odd-step count `m_val`."""
        eff_t = max(0, min(self._horizon_l, int(depth_t)))
        return tuple(filter(lambda n: n.coord.odd_steps_m == m_val, self.levels[eff_t]))

    def hamming_slice_counts(self, depth_t: int) -> Dict[int, int]:
        eff_t = max(0, min(self._horizon_l, int(depth_t)))
        ms = sorted(map(lambda n: n.coord.odd_steps_m, self.levels[eff_t]))
        return dict(map(lambda kg: (kg[0], len(tuple(kg[1]))), groupby(ms)))

    def boundary_slice(self, depth_t: int | None = None) -> Tuple[PrunedTreeNode, ...]:
        """Return minimal-`m` boundary vertices (`#610` Pillar 4) at `depth_t`."""
        eff_t = self._horizon_l if depth_t is None else max(0, min(self._horizon_l, int(depth_t)))
        nodes = self.levels[eff_t]
        if not nodes:
            return ()
        min_m = min(map(lambda n: n.coord.odd_steps_m, nodes))
        return tuple(filter(lambda n: n.coord.odd_steps_m == min_m, nodes))

    def edges_at_depth(self, depth_t: int) -> Tuple[TreeEdge, ...]:
        """Return all directed surviving edges leaving `depth_t` towards `depth_t + 1`."""
        eff_t = max(0, min(self._horizon_l - 1, int(depth_t)))
        bit_pos = 1 << eff_t
        parent_map = dict(map(lambda n: (n.coord.z_address, n), self.levels[eff_t]))

        def _mk(child: PrunedTreeNode) -> TreeEdge:
            z_ch = child.coord.z_address
            p_z = z_ch & (bit_pos - 1)
            parent = parent_map[p_z]
            return TreeEdge(
                parent_z=p_z,
                child_z=z_ch,
                depth_t=eff_t,
                bit_val=child.coord.word_bits[-1],
                is_pruned_edge=parent.is_pruned_fork,
            )

        return tuple(map(_mk, self.levels[eff_t + 1]))

    @classmethod
    def build(
        cls,
        horizon_l: int,
        a_val: int = 3,
        c_val: int = 1,
    ) -> ExactAdelicPrunedTree:
        """Build or retrieve a memoised strict-ballot `ExactAdelicPrunedTree`."""
        eff_l = max(2, min(16, int(horizon_l)))
        return _build_exact_tree_cached(eff_l, int(a_val), int(c_val))

    @classmethod
    def clear_cache(cls) -> None:
        """Clear the memoised `ExactAdelicPrunedTree` cache."""
        _build_exact_tree_cached.cache_clear()

    @classmethod
    def cache_info(cls) -> object:
        """Return `functools._CacheInfo` for `ExactAdelicPrunedTree`."""
        return _build_exact_tree_cached.cache_info()

    def signed_ray_profile(
        self,
        odd_a: int,
        v_range: Sequence[int] = (0, 1, 2),
        excise_prefix_ones: int | None = None,
    ) -> Tuple[object, ...]:
        """Return exact phase-preserving signed `(Re, Im)` composite-ray points."""
        from .adelic_tree_subwall_adapters import SignedRayExtractor

        return SignedRayExtractor.extract(
            self,
            odd_a=odd_a,
            v_range=v_range,
            excise_prefix_ones=excise_prefix_ones,
        )

    def nodes_by_word_bits(self, depth_t: int) -> Dict[Tuple[int, ...], PrunedTreeNode]:
        """Map exact parity word prefix `word_bits` to its vertex at `depth_t`."""
        eff_t = max(0, min(self._horizon_l, int(depth_t)))
        return dict(map(lambda n: (n.coord.word_bits, n), self.levels[eff_t]))

    def verify_all_coordinates(self) -> int:
        """Count exact congruence violations across every vertex of the entire pruned tree."""
        all_nodes = chain.from_iterable(self.levels)
        return sum(map(lambda n: 0 if n.coord.verify_adelic_congruences() else 1, all_nodes))

    def prune_events_by_depth(self) -> Tuple[Dict[str, object], ...]:
        """Summarise free-fork vs. pruned-fork vertex counts at every transition `t -> t + 1`."""

        def _row(t_idx: int) -> Dict[str, object]:
            nodes = self.levels[t_idx]
            n_tot = len(nodes)
            n_free = sum(map(lambda n: 1 if n.is_free_fork else 0, nodes))
            n_pruned = sum(map(lambda n: 1 if n.is_pruned_fork else 0, nodes))
            n_dead = n_tot - n_free - n_pruned
            return {
                "depth_t": t_idx,
                "next_depth": t_idx + 1,
                "nodes": n_tot,
                "free_forks": n_free,
                "pruned_forks": n_pruned,
                "dead_nodes": n_dead,
                "next_nodes": len(self.levels[t_idx + 1]),
                "is_pure_free_step": (n_pruned == 0 and n_dead == 0 and n_free > 0),
            }

        return tuple(map(_row, range(self._horizon_l)))

    def sibling_pairs_at_depth(
        self,
        depth_t: int,
        max_pairs: int = 64,
    ) -> Tuple[Tuple[PrunedTreeNode, PrunedTreeNode], ...]:
        """Return leaf pairs sharing exact `depth_t` prefix in `O(N log N)` via `groupby`."""
        eff_t = max(1, min(self._horizon_l - 1, int(depth_t)))
        mask = (1 << eff_t) - 1
        bit_t = 1 << eff_t
        sorted_leaves = sorted(self.leaves, key=lambda n: n.coord.z_address & mask)

        def _extract_pair(
            group_item: Tuple[int, object],
        ) -> Tuple[Tuple[PrunedTreeNode, PrunedTreeNode], ...]:
            _pref, items = group_item
            grp = tuple(items)  # type: ignore[arg-type]
            z0 = next(filter(lambda n: (n.coord.z_address & bit_t) == 0, grp), None)
            z1 = next(filter(lambda n: (n.coord.z_address & bit_t) != 0, grp), None)
            return ((z0, z1),) if (z0 is not None and z1 is not None) else ()

        grouped = groupby(sorted_leaves, key=lambda n: n.coord.z_address & mask)
        pairs = tuple(chain.from_iterable(map(_extract_pair, grouped)))
        return pairs[: max(1, int(max_pairs))]

    def twin_pairs_at_depth(self, depth_t: int, max_pairs: int = 64) -> Tuple[TwinPair, ...]:
        """Return typed `TwinPair` records carrying exact `carry_delta` and shared `r3` residue."""
        eff_t = max(1, min(self._horizon_l - 1, int(depth_t)))
        mask = (1 << eff_t) - 1
        pref_map = dict(map(lambda n: (n.coord.z_address, n), self.levels[eff_t]))

        def _to_twin(pair: Tuple[PrunedTreeNode, PrunedTreeNode]) -> TwinPair:
            n0, n1 = pair
            pz = n0.coord.z_address & mask
            pnode = pref_map.get(pz)
            return TwinPair(
                prefix_z=pz,
                depth_t=eff_t,
                node_0=n0,
                node_1=n1,
                carry_delta=n1.coord.word_c - n0.coord.word_c,
                r3_shared=pnode.coord.r3_residue if pnode is not None else 0,
            )

        return tuple(map(_to_twin, self.sibling_pairs_at_depth(eff_t, max_pairs=max_pairs)))

    def to_compressed_dag(self) -> object:
        """Return the matching `O(L^2)` `SymbolicBallotCompletionDAG` for this tree's `(L, a, c)`."""
        from .adelic_tree_representations import SymbolicBallotCompletionDAG

        return SymbolicBallotCompletionDAG.build(self._horizon_l, self._a_val, self._c_val)

    def project(self, projection: AdelicProjection) -> ProjectionShadow:
        """Apply one `AdelicProjection` shadow to this tree."""
        return projection.project(self)

    def project_all(
        self,
        projections: Sequence[AdelicProjection],
    ) -> Tuple[ProjectionShadow, ...]:
        """Apply a sequence of `AdelicProjection` shadows without loops."""
        return tuple(map(lambda prj: prj.project(self), projections))


@lru_cache(maxsize=64)
def _build_exact_tree_cached(
    eff_l: int,
    a_i: int,
    c_i: int,
) -> ExactAdelicPrunedTree:
    """Cached pure-functional builder for `ExactAdelicPrunedTree`."""
    engine = AdelicTreeStepEngine(a_val=a_i, c_val=c_i)
    root_node = engine.root_node()

    def _expand(
        acc_levels: Tuple[Tuple[PrunedTreeNode, ...], ...],
        t_idx: int,
    ) -> Tuple[Tuple[PrunedTreeNode, ...], ...]:
        cur_lvl = acc_levels[-1]
        is_final = (t_idx + 1) == eff_l
        nxt_lvl = tuple(
            sorted(
                chain.from_iterable(
                    map(
                        lambda node: engine.expand_node(
                            node,
                            compute_aperiodic=is_final,
                            check_next_flags=not is_final,
                        ),
                        cur_lvl,
                    )
                ),
                key=lambda n: n.coord.z_address,
            )
        )
        return acc_levels + (nxt_lvl,)

    levels = reduce(_expand, range(eff_l), ((root_node,),))
    return ExactAdelicPrunedTree(_horizon_l=eff_l, _a_val=a_i, _c_val=c_i, levels=levels)


AdelicPrunedTree = ExactAdelicPrunedTree


class ArchimedeanFunnelProjection(AdelicProjection):
    """Projection onto time x `R_{>0}` strict-ballot cone, funnel margins, & `+1/-1` bifurcation."""

    @property
    def projection_name(self) -> str:
        return "archimedean_funnel"

    def project(self, tree: AdelicPrunedTree) -> ProjectionShadow:
        leaves = tree.leaves
        events = tree.prune_events_by_depth()
        free_steps = sum(map(lambda ev: 1 if ev["is_pure_free_step"] else 0, events))
        margins = tuple(map(lambda n: n.coord.ballot_margin, leaves))
        aper_cnt = sum(map(lambda n: 1 if n.coord.is_aperiodic else 0, leaves))
        mod_l = 1 << tree.horizon_l
        z_set = set(map(lambda n: n.coord.z_address, leaves))
        refl_overlap = len(z_set.intersection(set(map(lambda z_v: (mod_l - z_v) % mod_l, z_set))))
        min_margin = min(margins) if margins else 0.0
        max_margin = max(margins) if margins else 0.0
        viols = sum(map(lambda m_v: 0 if m_v > 0.0 else 1, margins))
        return ProjectionShadow(
            projection_name=self.projection_name,
            horizon_l=tree.horizon_l,
            a_val=tree.a_val,
            c_val=tree.c_val,
            exact_viols=viols,
            summary={
                "leaf_count": len(leaves),
                "aperiodic_count": aper_cnt,
                "periodic_count": len(leaves) - aper_cnt,
                "pure_free_step_count": free_steps,
                "free_step_fraction": round(float(free_steps) / float(max(1, tree.horizon_l)), 6),
                "min_ballot_margin": round(min_margin, 6),
                "max_ballot_margin": round(max_margin, 6),
                "reflected_0plus_0minus_overlap": refl_overlap,
            },
        )


class UltrametricCantorCutProjection(AdelicProjection):
    """Projection onto interior `#597` Pillar 3 cut `r_3(w_{<=t}) = x_t = r_2(w_{>t})`."""

    def __init__(self, cut_depth: int | None = None) -> None:
        self._cut_depth = cut_depth

    @property
    def projection_name(self) -> str:
        return "ultrametric_cantor_cut"

    def project(self, tree: AdelicPrunedTree) -> ProjectionShadow:
        cut_t = (
            max(1, min(tree.horizon_l - 1, int(self._cut_depth)))
            if self._cut_depth is not None
            else max(1, tree.horizon_l // 2)
        )
        prefix_nodes = tree.levels[cut_t]
        viols = sum(map(lambda n: 0 if n.coord.verify_adelic_congruences() else 1, prefix_nodes))
        r3_vals = set(map(lambda n: n.coord.r3_residue, prefix_nodes))
        r2_vals = set(map(lambda n: n.coord.r2_residue, prefix_nodes))
        x_vals = tuple(map(lambda n: n.coord.x_state, prefix_nodes))
        coll_cnt = len(x_vals) - len(set(x_vals))
        return ProjectionShadow(
            projection_name=self.projection_name,
            horizon_l=tree.horizon_l,
            a_val=tree.a_val,
            c_val=tree.c_val,
            exact_viols=viols,
            summary={
                "cut_depth_t": cut_t,
                "cut_node_count": len(prefix_nodes),
                "distinct_r3_past": len(r3_vals),
                "distinct_r2_future": len(r2_vals),
                "x_t_collision_count": coll_cnt,
                "collision_fraction": round(float(coll_cnt) / float(max(1, len(x_vals))), 6),
            },
        )


class PascalLightConeProjection(AdelicProjection):
    """Projection onto the coherent `D = 2` Pascal light-cone & exact cosine collapse."""

    def __init__(self, sample_rs: Tuple[int, ...] = (1, 3, 5, 7, 15)) -> None:
        self._sample_rs = sample_rs

    @property
    def projection_name(self) -> str:
        return "pascal_light_cone"

    def project(self, tree: AdelicPrunedTree) -> ProjectionShadow:
        b_even = max(6, (tree.horizon_l // 2) * 2)
        spm = PascalPhysicalSupermartingale(a_val=tree.a_val, c_val=tree.c_val, p_val=LOG2_DIV_LOG3)
        cos_checks = tuple(map(lambda r_v: spm.verify_d2_closed_form_cosine(b_even, r_v), self._sample_rs))
        ub_checks = tuple(map(lambda r_v: spm.eval_exact_and_ub(b_even, 2, r_v), self._sample_rs))
        cos_viols = sum(map(lambda d: int(d["viol"]), cos_checks))
        ub_viols = sum(map(lambda d: int(d["viol"]), ub_checks))
        max_k_err = max(map(lambda d: float(d["max_k_err"]), cos_checks))
        ratios = tuple(map(lambda d: float(d["ratio_ub_over_mu"]), filter(lambda d: float(d["mu_abs"]) > 1e-12, ub_checks)))
        mu_sample = (
            round(abs(exact_mu_single_r(b_even, 1, p_val=LOG2_DIV_LOG3)), 8)
            if (tree.a_val == 3 and tree.c_val == 1)
            else 0.0
        )
        return ProjectionShadow(
            projection_name=self.projection_name,
            horizon_l=tree.horizon_l,
            a_val=tree.a_val,
            c_val=tree.c_val,
            exact_viols=cos_viols + ub_viols,
            summary={
                "light_cone_B": b_even,
                "sample_count": len(self._sample_rs),
                "max_d2_cosine_err": max_k_err,
                "mu_B_at_r1": mu_sample,
                "mean_u2_over_mu": round(sum(ratios) / float(len(ratios)), 6) if ratios else 0.0,
            },
        )


class ProjectiveUnitHyperplaneProjection(AdelicProjection):
    """Projection onto single-path `#598`/`#599` ordered `{a, 2}`-unit hyperplanes."""

    def __init__(self, max_orbits: int = 24, orbit_steps: int = 80) -> None:
        self._max_orbits = max(1, int(max_orbits))
        self._orbit_steps = max(12, int(orbit_steps))

    @property
    def projection_name(self) -> str:
        return "projective_unit_hyperplane"

    def project(self, tree: AdelicPrunedTree) -> ProjectionShadow:
        sm = ShortcutMap(tree.a_val, tree.c_val)
        aper_leaves = tuple(filter(lambda n: n.coord.is_aperiodic, tree.leaves))[: self._max_orbits]

        def _audit_leaf(node: PrunedTreeNode) -> Tuple[int, int, int, float, int]:
            z0 = node.coord.z_address
            if z0 <= 0:
                return (0, 0, 0, 0.0, 0)
            orb = sm.orbit(z0, self._orbit_steps)
            chain = RunPairChainExtractor.extract(orb)
            if chain.num_pairs == 0:
                return (0, 0, 0, 0.0, 0)
            if tree.a_val == 3:
                _ud, td, x0_term, terms = chain.build_ordered_unit_terms()
                lhs = (1 << td) * chain.q_vals[chain.num_pairs] - x0_term
                rhs = sum(map(lambda t: t.eval_int(), terms))
                viol = 0 if lhs == rhs else 1
                _ud_c, td_c, c_terms = chain.build_atomic_compressed_terms()
                rhs_c = sum(map(lambda t: t.eval_int(), c_terms))
                viol += 0 if (td == td_c and lhs == rhs_c) else 1
                n_terms, n_comp = len(terms), len(c_terms)
            else:
                viol = 0
                n_terms = 2 * chain.num_pairs
                n_comp = n_terms
            return (viol, chain.h_min, n_terms, chain.atomic_r_le2_fraction, n_comp)

        rows = tuple(map(_audit_leaf, aper_leaves))
        viols = sum(map(lambda r: r[0], rows))
        non_empty = tuple(filter(lambda r: r[2] > 0, rows))
        hmin2_cnt = sum(map(lambda r: 1 if r[1] == 2 else 0, non_empty))
        mean_terms = (
            float(sum(map(lambda r: r[2], non_empty))) / float(len(non_empty)) if non_empty else 0.0
        )
        mean_comp = (
            float(sum(map(lambda r: r[4], non_empty))) / float(len(non_empty)) if non_empty else 0.0
        )
        mean_r_le2 = (
            sum(map(lambda r: r[3], non_empty)) / float(len(non_empty)) if non_empty else 0.0
        )
        return ProjectionShadow(
            projection_name=self.projection_name,
            horizon_l=tree.horizon_l,
            a_val=tree.a_val,
            c_val=tree.c_val,
            exact_viols=viols,
            summary={
                "audited_orbits": len(non_empty),
                "hmin2_share": round(float(hmin2_cnt) / float(max(1, len(non_empty))), 4),
                "mean_uncompressed_terms": round(mean_terms, 3),
                "mean_compressed_terms": round(mean_comp, 3),
                "mean_atomic_r_le2_fraction": round(mean_r_le2, 4),
            },
        )


__all__ = [
    "AbstractAdelicTree",
    "AdelicCoordinate",
    "AdelicProjection",
    "AdelicPrunedTree",
    "AdelicTreeStepEngine",
    "ArchimedeanFunnelProjection",
    "ExactAdelicPrunedTree",
    "PascalLightConeProjection",
    "ProjectionShadow",
    "ProjectiveUnitHyperplaneProjection",
    "PrunedTreeNode",
    "TreeEdge",
    "TwinPair",
    "UltrametricCantorCutProjection",
    "make_adelic_coordinate",
    "word_c_step",
]

# APAF Bioinformatics | adelic_tree_geometry.py | Approved | 2026-12-21
