"""Functional Genetic Programming (GP) and Evolutionary Strategy (ES) mutation engine.

Provides zero-loop, Python 3.9.6-safe evolutionary search primitives for discovering
candidate Collatz tree-code phase expressions, orbit carry-chain invariants, and
state-residue potential tables under strict `HAS_NUMPY` / `HAS_SYMPY` optional guards.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, repeat
import math
import random
from typing import Callable, Optional, Sequence, Tuple

try:
    import numpy as _np  # type: ignore[import-not-found]

    HAS_NUMPY = True
except ImportError:  # pragma: no cover - system Python 3.9.6 fallback
    _np = None  # type: ignore[assignment]
    HAS_NUMPY = False

try:
    import sympy as _sp  # type: ignore[import-not-found]

    HAS_SYMPY = True
except ImportError:  # pragma: no cover - system Python 3.9.6 fallback
    _sp = None  # type: ignore[assignment]
    HAS_SYMPY = False

PHASE_UNARY_OPS: Tuple[str, ...] = ("neg", "sin", "cos", "cube", "tanh", "inv1p")
PHASE_BINARY_OPS: Tuple[str, ...] = ("add", "sub", "mul", "sdiv", "phase_pair")

ORBIT_UNARY_OPS: Tuple[str, ...] = ("neg", "sin", "cos", "cube", "tanh", "inv1p", "abs", "sq")
ORBIT_BINARY_OPS: Tuple[str, ...] = ("add", "sub", "mul", "sdiv", "phase_pair", "min", "max")

_CONST_POOL: Tuple[float, ...] = (-2.0, -1.0, -0.5, 0.25, 0.5, 1.0, 2.0, 3.0)
_CLIP_BOUND: float = 1.0e6


@dataclass(frozen=True)
class ExprNode:
    """Immutable expression-tree node (`var`, `const`, `unary`, or `binary`)."""

    kind: str
    op: str = ""
    var_idx: int = -1
    const_val: float = 0.0
    left: Optional[ExprNode] = None
    right: Optional[ExprNode] = None


@dataclass(frozen=True)
class GPEvolutionConfig:
    """Configuration for multi-island Genetic Programming mutation search."""

    generations: int = 40
    pop_size: int = 32
    islands: int = 4
    tournament_k: int = 4
    elitism: int = 2
    max_depth: int = 5
    max_size: int = 25
    migration_interval: int = 10
    parsimony_weight: float = 1.5e-3
    seed: int = 42


@dataclass(frozen=True)
class GPIndividual:
    """One evaluated GP genome with raw fitness, penalised score, and AST metrics."""

    expr: ExprNode
    raw_fitness: float
    penalised_fitness: float
    size: int
    depth: int


@dataclass(frozen=True)
class GPEvolutionResult:
    """Summary returned by `evolve_gp_islands`."""

    best: GPIndividual
    top_hall_of_fame: Tuple[GPIndividual, ...]
    generation_best_history: Tuple[float, ...]
    total_evaluations: int
    best_expr_str: str
    best_expr_sympy: str


@dataclass(frozen=True)
class ESEvolutionConfig:
    """Configuration for `(mu + lambda)` self-adaptive Evolutionary Strategy search."""

    generations: int = 60
    mu: int = 12
    lam: int = 36
    init_sigma: float = 0.25
    min_sigma: float = 1.0e-3
    max_sigma: float = 1.0
    lower_bound: float = -1.0
    upper_bound: float = 1.0
    seed: int = 42


@dataclass(frozen=True)
class ESEvolutionResult:
    """Summary returned by `evolve_potential_es`."""

    best_params: Tuple[float, ...]
    best_fitness: float
    generation_best_history: Tuple[float, ...]
    total_evaluations: int


def expr_size(node: ExprNode) -> int:
    """Return total node count in `node`."""
    if node.kind in ("var", "const"):
        return 1
    if node.kind == "unary":
        return 1 + (expr_size(node.left) if node.left is not None else 0)
    l_sz = expr_size(node.left) if node.left is not None else 0
    r_sz = expr_size(node.right) if node.right is not None else 0
    return 1 + l_sz + r_sz


def expr_depth(node: ExprNode) -> int:
    """Return tree depth (`1` for a leaf) of `node`."""
    if node.kind in ("var", "const"):
        return 1
    if node.kind == "unary":
        return 1 + (expr_depth(node.left) if node.left is not None else 0)
    l_dp = expr_depth(node.left) if node.left is not None else 0
    r_dp = expr_depth(node.right) if node.right is not None else 0
    return 1 + max(l_dp, r_dp)


def expr_to_str(node: ExprNode, var_names: Sequence[str]) -> str:
    """Render `node` as a readable infix string using `var_names`."""
    if node.kind == "var":
        idx = node.var_idx if 0 <= node.var_idx < len(var_names) else 0
        return var_names[idx]
    if node.kind == "const":
        return f"{node.const_val:.4g}"
    if node.kind == "unary" and node.left is not None:
        inner = expr_to_str(node.left, var_names)
        if node.op == "neg":
            return f"(-{inner})"
        if node.op == "cube":
            return f"({inner})^3"
        if node.op == "sq":
            return f"({inner})^2"
        if node.op == "inv1p":
            return f"1/(1+({inner})^2)"
        return f"{node.op}({inner})"
    if node.left is not None and node.right is not None:
        l_s = expr_to_str(node.left, var_names)
        r_s = expr_to_str(node.right, var_names)
        if node.op == "add":
            return f"({l_s} + {r_s})"
        if node.op == "sub":
            return f"({l_s} - {r_s})"
        if node.op == "mul":
            return f"({l_s} * {r_s})"
        if node.op == "sdiv":
            return f"({l_s} / (1 + ({r_s})^2))"
        if node.op == "phase_pair":
            return f"({l_s}*sin(pi*{r_s}) - {r_s}*sin(pi*{l_s}))"
        return f"{node.op}({l_s}, {r_s})"
    return "0"


def _to_sympy_obj(node: ExprNode, syms: Tuple[object, ...]) -> object:
    if node.kind == "var":
        idx = node.var_idx if 0 <= node.var_idx < len(syms) else 0
        return syms[idx]
    if node.kind == "const":
        return _sp.Rational(node.const_val).limit_denominator(16)
    if node.kind == "unary" and node.left is not None:
        a = _to_sympy_obj(node.left, syms)
        if node.op == "neg":
            return -a
        if node.op == "sin":
            return _sp.sin(a)
        if node.op == "cos":
            return _sp.cos(a)
        if node.op == "cube":
            return a ** 3
        if node.op == "sq":
            return a ** 2
        if node.op == "tanh":
            return _sp.tanh(a)
        if node.op == "inv1p":
            return 1 / (1 + a ** 2)
        if node.op == "abs":
            return _sp.Abs(a)
        return a
    if node.left is not None and node.right is not None:
        a = _to_sympy_obj(node.left, syms)
        b = _to_sympy_obj(node.right, syms)
        if node.op == "add":
            return a + b
        if node.op == "sub":
            return a - b
        if node.op == "mul":
            return a * b
        if node.op == "sdiv":
            return a / (1 + b ** 2)
        if node.op == "phase_pair":
            return a * _sp.sin(_sp.pi * b) - b * _sp.sin(_sp.pi * a)
        if node.op == "min":
            return _sp.Min(a, b)
        if node.op == "max":
            return _sp.Max(a, b)
    return _sp.Integer(0)


def expr_to_sympy(node: ExprNode, var_names: Sequence[str]) -> str:
    """Return SymPy-simplified string for `node` when `HAS_SYMPY`, else `expr_to_str`."""
    fallback = expr_to_str(node, var_names)
    if not HAS_SYMPY:
        return fallback
    try:
        syms = tuple(map(lambda name: _sp.Symbol(name, real=True), var_names))
        obj = _to_sympy_obj(node, syms)
        if expr_size(node) <= 18:
            return str(_sp.simplify(obj))
        return str(_sp.expand(obj)) if expr_size(node) <= 22 else str(obj)
    except Exception:
        return fallback


def _safe_float(val: float) -> float:
    if not math.isfinite(val):
        return 0.0
    if val > _CLIP_BOUND:
        return _CLIP_BOUND
    if val < -_CLIP_BOUND:
        return -_CLIP_BOUND
    return val


def _eval_scalar_unary(op: str, x: float) -> float:
    if op == "neg":
        return -x
    if op == "sin":
        return math.sin(x)
    if op == "cos":
        return math.cos(x)
    if op == "cube":
        cx = max(-100.0, min(100.0, x))
        return cx * cx * cx
    if op == "sq":
        cx = max(-1000.0, min(1000.0, x))
        return cx * cx
    if op == "tanh":
        return math.tanh(max(-20.0, min(20.0, x)))
    if op == "inv1p":
        cx = max(-1000.0, min(1000.0, x))
        return 1.0 / (1.0 + cx * cx)
    if op == "abs":
        return abs(x)
    return x


def _eval_scalar_binary(op: str, a: float, b: float) -> float:
    if op == "add":
        return a + b
    if op == "sub":
        return a - b
    if op == "mul":
        return a * b
    if op == "sdiv":
        cb = max(-1000.0, min(1000.0, b))
        return a / (1.0 + cb * cb)
    if op == "phase_pair":
        return a * math.sin(math.pi * b) - b * math.sin(math.pi * a)
    if op == "min":
        return a if a <= b else b
    if op == "max":
        return a if a >= b else b
    return a + b


def _eval_node_scalar(node: ExprNode, row: Sequence[float]) -> float:
    if node.kind == "var":
        idx = node.var_idx if 0 <= node.var_idx < len(row) else 0
        return _safe_float(float(row[idx]))
    if node.kind == "const":
        return _safe_float(node.const_val)
    if node.kind == "unary" and node.left is not None:
        return _safe_float(_eval_scalar_unary(node.op, _eval_node_scalar(node.left, row)))
    if node.left is not None and node.right is not None:
        a = _eval_node_scalar(node.left, row)
        b = _eval_node_scalar(node.right, row)
        return _safe_float(_eval_scalar_binary(node.op, a, b))
    return 0.0


def _eval_node_numpy(node: ExprNode, mat: object) -> object:
    n_rows = int(mat.shape[0])  # type: ignore[attr-defined]
    if node.kind == "var":
        n_cols = int(mat.shape[1])  # type: ignore[attr-defined]
        idx = node.var_idx if 0 <= node.var_idx < n_cols else 0
        return _np.nan_to_num(mat[:, idx], nan=0.0, posinf=_CLIP_BOUND, neginf=-_CLIP_BOUND)  # type: ignore[index]
    if node.kind == "const":
        return _np.full(n_rows, _safe_float(node.const_val), dtype=_np.float64)
    if node.kind == "unary" and node.left is not None:
        x = _eval_node_numpy(node.left, mat)
        if node.op == "neg":
            out = -x
        elif node.op == "sin":
            out = _np.sin(x)
        elif node.op == "cos":
            out = _np.cos(x)
        elif node.op == "cube":
            cx = _np.clip(x, -100.0, 100.0)
            out = cx * cx * cx
        elif node.op == "sq":
            cx = _np.clip(x, -1000.0, 1000.0)
            out = cx * cx
        elif node.op == "tanh":
            out = _np.tanh(_np.clip(x, -20.0, 20.0))
        elif node.op == "inv1p":
            cx = _np.clip(x, -1000.0, 1000.0)
            out = 1.0 / (1.0 + cx * cx)
        elif node.op == "abs":
            out = _np.abs(x)
        else:
            out = x
        return _np.clip(_np.nan_to_num(out, nan=0.0, posinf=_CLIP_BOUND, neginf=-_CLIP_BOUND), -_CLIP_BOUND, _CLIP_BOUND)
    if node.left is not None and node.right is not None:
        a = _eval_node_numpy(node.left, mat)
        b = _eval_node_numpy(node.right, mat)
        if node.op == "add":
            out = a + b
        elif node.op == "sub":
            out = a - b
        elif node.op == "mul":
            out = a * b
        elif node.op == "sdiv":
            cb = _np.clip(b, -1000.0, 1000.0)
            out = a / (1.0 + cb * cb)
        elif node.op == "phase_pair":
            out = a * _np.sin(math.pi * b) - b * _np.sin(math.pi * a)
        elif node.op == "min":
            out = _np.minimum(a, b)
        elif node.op == "max":
            out = _np.maximum(a, b)
        else:
            out = a + b
        return _np.clip(_np.nan_to_num(out, nan=0.0, posinf=_CLIP_BOUND, neginf=-_CLIP_BOUND), -_CLIP_BOUND, _CLIP_BOUND)
    return _np.zeros(n_rows, dtype=_np.float64)


def eval_expr_matrix(node: ExprNode, feature_matrix: object) -> object:
    """Evaluate `node` over a 2D feature matrix (NumPy array or tuple of row tuples)."""
    if HAS_NUMPY and isinstance(feature_matrix, _np.ndarray):
        if feature_matrix.shape[0] == 0:
            return _np.zeros(0, dtype=_np.float64)
        return _eval_node_numpy(node, feature_matrix)
    rows: Sequence[Sequence[float]] = feature_matrix  # type: ignore[assignment]
    if HAS_NUMPY:
        if not rows:
            return _np.zeros(0, dtype=_np.float64)
        arr = _np.asarray(rows, dtype=_np.float64)
        return _eval_node_numpy(node, arr)
    return tuple(map(lambda r: _eval_node_scalar(node, r), rows))


def _random_leaf(n_vars: int, rng: random.Random) -> ExprNode:
    if rng.random() < 0.80:
        return ExprNode(kind="var", var_idx=rng.randrange(max(1, n_vars)))
    return ExprNode(kind="const", const_val=rng.choice(_CONST_POOL))


def random_expr(
    n_vars: int,
    unary_ops: Sequence[str],
    binary_ops: Sequence[str],
    max_depth: int,
    rng: random.Random,
    grow: bool = True,
) -> ExprNode:
    """Generate a random expression AST bounded by `max_depth`."""
    if max_depth <= 1 or (grow and rng.random() < 0.30):
        return _random_leaf(n_vars, rng)
    pick = rng.random()
    if unary_ops and (not binary_ops or pick < 0.38):
        op = rng.choice(tuple(unary_ops))
        return ExprNode(kind="unary", op=op, left=random_expr(n_vars, unary_ops, binary_ops, max_depth - 1, rng, grow))
    op = rng.choice(tuple(binary_ops))
    left = random_expr(n_vars, unary_ops, binary_ops, max_depth - 1, rng, grow)
    right = random_expr(n_vars, unary_ops, binary_ops, max_depth - 1, rng, grow)
    return ExprNode(kind="binary", op=op, left=left, right=right)


def _collect_paths(node: ExprNode, prefix: Tuple[int, ...] = ()) -> Tuple[Tuple[int, ...], ...]:
    if node.kind in ("var", "const"):
        return (prefix,)
    if node.kind == "unary" and node.left is not None:
        return (prefix,) + _collect_paths(node.left, prefix + (0,))
    l_p = _collect_paths(node.left, prefix + (0,)) if node.left is not None else ()
    r_p = _collect_paths(node.right, prefix + (1,)) if node.right is not None else ()
    return (prefix,) + l_p + r_p


def _get_at_path(node: ExprNode, path: Tuple[int, ...]) -> ExprNode:
    if not path:
        return node
    nxt = node.left if path[0] == 0 else node.right
    return _get_at_path(nxt, path[1:]) if nxt is not None else node


def _replace_at_path(node: ExprNode, path: Tuple[int, ...], repl: ExprNode) -> ExprNode:
    if not path:
        return repl
    if path[0] == 0 and node.left is not None:
        return ExprNode(node.kind, node.op, node.var_idx, node.const_val, _replace_at_path(node.left, path[1:], repl), node.right)
    if path[0] == 1 and node.right is not None:
        return ExprNode(node.kind, node.op, node.var_idx, node.const_val, node.left, _replace_at_path(node.right, path[1:], repl))
    return repl


def mutate_point(
    node: ExprNode,
    n_vars: int,
    unary_ops: Sequence[str],
    binary_ops: Sequence[str],
    rng: random.Random,
) -> ExprNode:
    """Mutate a single randomly chosen node while preserving arity."""
    path = rng.choice(_collect_paths(node))
    tgt = _get_at_path(node, path)
    if tgt.kind == "var":
        repl = ExprNode(kind="var", var_idx=rng.randrange(max(1, n_vars)))
    elif tgt.kind == "const":
        delta = rng.choice((-0.5, -0.25, 0.25, 0.5))
        repl = ExprNode(kind="const", const_val=max(-4.0, min(4.0, tgt.const_val + delta)))
    elif tgt.kind == "unary" and unary_ops:
        repl = ExprNode("unary", op=rng.choice(tuple(unary_ops)), left=tgt.left)
    elif binary_ops:
        repl = ExprNode("binary", op=rng.choice(tuple(binary_ops)), left=tgt.left, right=tgt.right)
    else:
        repl = tgt
    return _replace_at_path(node, path, repl)


def mutate_subtree(
    node: ExprNode,
    n_vars: int,
    unary_ops: Sequence[str],
    binary_ops: Sequence[str],
    max_depth: int,
    rng: random.Random,
) -> ExprNode:
    """Replace one randomly chosen subtree with a freshly grown subtree."""
    path = rng.choice(_collect_paths(node))
    rem = max(1, max_depth - len(path))
    repl = random_expr(n_vars, unary_ops, binary_ops, min(3, rem), rng, grow=True)
    return _replace_at_path(node, path, repl)


def mutate_hoist(node: ExprNode, rng: random.Random) -> ExprNode:
    """Promote one randomly chosen proper subtree to the root (bloat control)."""
    paths = _collect_paths(node)
    proper = tuple(filter(lambda p: len(p) > 0, paths))
    if not proper:
        return node
    return _get_at_path(node, rng.choice(proper))


def mutate_shrink(node: ExprNode, n_vars: int, rng: random.Random) -> ExprNode:
    """Collapse one internal node into a random leaf (parsimony mutation)."""
    path = rng.choice(_collect_paths(node))
    return _replace_at_path(node, path, _random_leaf(n_vars, rng))


def crossover_subtrees(
    parent_a: ExprNode,
    parent_b: ExprNode,
    max_depth: int,
    max_size: int,
    rng: random.Random,
) -> ExprNode:
    """Swap a subtree from `parent_b` into `parent_a`, falling back if size/depth exceeded."""
    p_a = rng.choice(_collect_paths(parent_a))
    p_b = rng.choice(_collect_paths(parent_b))
    child = _replace_at_path(parent_a, p_a, _get_at_path(parent_b, p_b))
    if expr_depth(child) <= max_depth and expr_size(child) <= max_size:
        return child
    return parent_a


def mutate_expr(
    parent_a: ExprNode,
    parent_b: ExprNode,
    n_vars: int,
    unary_ops: Sequence[str],
    binary_ops: Sequence[str],
    max_depth: int,
    max_size: int,
    rng: random.Random,
) -> ExprNode:
    """Apply one stochastic mutation or crossover operator while enforcing AST caps."""
    u = rng.random()
    if u < 0.35:
        cand = crossover_subtrees(parent_a, parent_b, max_depth, max_size, rng)
    elif u < 0.60:
        cand = mutate_point(parent_a, n_vars, unary_ops, binary_ops, rng)
    elif u < 0.80:
        cand = mutate_subtree(parent_a, n_vars, unary_ops, binary_ops, max_depth, rng)
    elif u < 0.90:
        cand = mutate_hoist(parent_a, rng)
    else:
        cand = mutate_shrink(parent_a, n_vars, rng)
    if expr_depth(cand) > max_depth or expr_size(cand) > max_size:
        return mutate_hoist(cand, rng) if expr_depth(cand) > 2 else parent_a
    return cand


def _eval_individual(
    expr: ExprNode,
    fitness_fn: Callable[[ExprNode], float],
    parsimony_weight: float,
) -> GPIndividual:
    raw = _safe_float(float(fitness_fn(expr)))
    sz = expr_size(expr)
    dp = expr_depth(expr)
    return GPIndividual(expr=expr, raw_fitness=raw, penalised_fitness=raw - parsimony_weight * float(sz), size=sz, depth=dp)


def _rank_key(ind: GPIndividual) -> Tuple[float, int]:
    return (ind.penalised_fitness, -ind.size)


def _tournament_pick(pop: Tuple[GPIndividual, ...], k: int, rng: random.Random) -> GPIndividual:
    picks = tuple(map(lambda _: pop[rng.randrange(len(pop))], range(max(1, k))))
    return max(picks, key=_rank_key)


def _update_hof(
    hof: Tuple[GPIndividual, ...],
    candidates: Sequence[GPIndividual],
    var_names: Sequence[str],
    limit: int = 8,
) -> Tuple[GPIndividual, ...]:
    merged = sorted(hof + tuple(candidates), key=lambda ind: (ind.raw_fitness, -ind.size), reverse=True)

    def _dedup(
        acc: Tuple[Tuple[GPIndividual, ...], frozenset],
        ind: GPIndividual,
    ) -> Tuple[Tuple[GPIndividual, ...], frozenset]:
        if len(acc[0]) >= limit:
            return acc
        key = expr_to_str(ind.expr, var_names)
        if key in acc[1]:
            return acc
        return (acc[0] + (ind,), acc[1] | frozenset((key,)))

    return reduce(_dedup, merged, ((), frozenset()))[0]


def evolve_gp_islands(
    fitness_fn: Callable[[ExprNode], float],
    n_vars: int,
    var_names: Sequence[str],
    unary_ops: Sequence[str],
    binary_ops: Sequence[str],
    cfg: GPEvolutionConfig,
) -> GPEvolutionResult:
    """Run multi-island elitist GP mutation search via pure `functools.reduce`."""
    rng = random.Random(cfg.seed)
    n_isl = max(1, cfg.islands)
    n_pop = max(4, cfg.pop_size)
    init_pop_fn = lambda _: tuple(
        map(
            lambda idx: _eval_individual(
                random_expr(n_vars, unary_ops, binary_ops, min(4, cfg.max_depth), rng, grow=(idx % 2 == 0)),
                fitness_fn,
                cfg.parsimony_weight,
            ),
            range(n_pop),
        )
    )
    init_islands: Tuple[Tuple[GPIndividual, ...], ...] = tuple(map(init_pop_fn, range(n_isl)))
    init_hof = _update_hof((), tuple(chain.from_iterable(init_islands)), var_names)
    init_evals = n_isl * n_pop

    def _step_island(pop: Tuple[GPIndividual, ...]) -> Tuple[GPIndividual, ...]:
        ranked = sorted(pop, key=_rank_key, reverse=True)
        elites = tuple(ranked[: min(cfg.elitism, len(ranked))])
        n_off = n_pop - len(elites)
        offspring = tuple(
            map(
                lambda _: _eval_individual(
                    mutate_expr(
                        _tournament_pick(pop, cfg.tournament_k, rng).expr,
                        _tournament_pick(pop, cfg.tournament_k, rng).expr,
                        n_vars,
                        unary_ops,
                        binary_ops,
                        cfg.max_depth,
                        cfg.max_size,
                        rng,
                    ),
                    fitness_fn,
                    cfg.parsimony_weight,
                ),
                range(n_off),
            )
        )
        return elites + offspring

    def _migrate(islands: Tuple[Tuple[GPIndividual, ...], ...]) -> Tuple[Tuple[GPIndividual, ...], ...]:
        if len(islands) <= 1:
            return islands
        bests = tuple(map(lambda isl: max(isl, key=_rank_key), islands))
        return tuple(
            map(
                lambda i: tuple(sorted(islands[i], key=_rank_key)[:-1]) + (bests[(i - 1) % len(islands)],),
                range(len(islands)),
            )
        )

    def _gen_step(
        state: Tuple[Tuple[Tuple[GPIndividual, ...], ...], Tuple[GPIndividual, ...], Tuple[float, ...], int],
        gen_idx: int,
    ) -> Tuple[Tuple[Tuple[GPIndividual, ...], ...], Tuple[GPIndividual, ...], Tuple[float, ...], int]:
        islands, hof, hist, evals = state
        nxt_raw = tuple(map(_step_island, islands))
        nxt = _migrate(nxt_raw) if (cfg.migration_interval > 0 and (gen_idx + 1) % cfg.migration_interval == 0) else nxt_raw
        all_inds = tuple(chain.from_iterable(nxt))
        nxt_hof = _update_hof(hof, all_inds, var_names)
        best_val = nxt_hof[0].raw_fitness if nxt_hof else 0.0
        n_new = n_isl * max(0, n_pop - min(cfg.elitism, n_pop))
        return (nxt, nxt_hof, hist + (best_val,), evals + n_new)

    init_hist = (init_hof[0].raw_fitness,) if init_hof else (0.0,)
    _, final_hof, history, total_evals = reduce(
        _gen_step,
        range(max(0, cfg.generations)),
        (init_islands, init_hof, init_hist, init_evals),
    )
    best = final_hof[0]
    return GPEvolutionResult(
        best=best,
        top_hall_of_fame=final_hof,
        generation_best_history=history,
        total_evaluations=total_evals,
        best_expr_str=expr_to_str(best.expr, var_names),
        best_expr_sympy=expr_to_sympy(best.expr, var_names),
    )


def _clamp_vec(vals: Sequence[float], lo: float, hi: float) -> Tuple[float, ...]:
    return tuple(map(lambda v: lo if v < lo else (hi if v > hi else float(v)), vals))


def evolve_potential_es(
    fitness_fn: Callable[[Tuple[float, ...]], float],
    dim: int,
    cfg: ESEvolutionConfig,
) -> ESEvolutionResult:
    """Run `(mu + lambda)` self-adaptive ES via pure `functools.reduce`."""
    rng = random.Random(cfg.seed)
    n_dim = max(1, dim)
    mu = max(2, cfg.mu)
    lam = max(4, cfg.lam)
    tau = 1.0 / math.sqrt(2.0 * math.sqrt(float(n_dim)))

    def _eval_pair(vec: Tuple[float, ...], sigma: float) -> Tuple[Tuple[float, ...], float, float]:
        return (vec, sigma, _safe_float(float(fitness_fn(vec))))

    init_parents = tuple(
        map(
            lambda _: _eval_pair(
                _clamp_vec(tuple(map(lambda _: rng.uniform(cfg.lower_bound, cfg.upper_bound), range(n_dim))), cfg.lower_bound, cfg.upper_bound),
                cfg.init_sigma,
            ),
            range(mu),
        )
    )
    init_best = max(init_parents, key=lambda item: item[2])

    def _spawn(parents: Tuple[Tuple[Tuple[float, ...], float, float], ...]) -> Tuple[Tuple[float, ...], float, float]:
        p1 = parents[rng.randrange(len(parents))]
        p2 = parents[rng.randrange(len(parents))]
        sig = max(cfg.min_sigma, min(cfg.max_sigma, 0.5 * (p1[1] + p2[1]) * math.exp(tau * rng.gauss(0.0, 1.0))))
        child_vec = _clamp_vec(
            tuple(
                map(
                    lambda j: (p1[0][j] if rng.random() < 0.5 else p2[0][j]) + sig * rng.gauss(0.0, 1.0),
                    range(n_dim),
                )
            ),
            cfg.lower_bound,
            cfg.upper_bound,
        )
        return _eval_pair(child_vec, sig)

    def _es_step(
        state: Tuple[Tuple[Tuple[Tuple[float, ...], float, float], ...], Tuple[float, ...], int],
        _gen_idx: int,
    ) -> Tuple[Tuple[Tuple[Tuple[float, ...], float, float], ...], Tuple[float, ...], int]:
        parents, hist, evals = state
        children = tuple(map(lambda _: _spawn(parents), repeat(None, lam)))
        survivors = tuple(sorted(parents + children, key=lambda item: item[2], reverse=True)[:mu])
        return (survivors, hist + (survivors[0][2],), evals + lam)

    final_parents, history, total_evals = reduce(
        _es_step,
        range(max(0, cfg.generations)),
        (init_parents, (init_best[2],), mu),
    )
    best_vec, _, best_fit = final_parents[0]
    return ESEvolutionResult(
        best_params=best_vec,
        best_fitness=best_fit,
        generation_best_history=history,
        total_evaluations=total_evals,
    )


__all__ = [
    "ESEvolutionConfig", "ESEvolutionResult", "ExprNode", "GPEvolutionConfig",
    "GPEvolutionResult", "GPIndividual", "HAS_NUMPY", "HAS_SYMPY",
    "ORBIT_BINARY_OPS", "ORBIT_UNARY_OPS", "PHASE_BINARY_OPS", "PHASE_UNARY_OPS",
    "crossover_subtrees", "eval_expr_matrix", "evolve_gp_islands", "evolve_potential_es",
    "expr_depth", "expr_size", "expr_to_str", "expr_to_sympy",
    "mutate_expr", "mutate_hoist", "mutate_point", "mutate_shrink",
    "mutate_subtree", "random_expr",
]

# APAF Bioinformatics | tree_code_evolution.py | Approved | 2026-12-21
