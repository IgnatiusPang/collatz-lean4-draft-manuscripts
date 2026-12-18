"""Layer 5 symbolic algebra and dual-mode (x0, c)-homogeneity detector for Wall 1 Lab."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
import math
import random
from typing import Callable, Dict, Sequence, Tuple

from .models import ParityWord

try:
    import sympy as sp

    HAS_SYMPY = True
except ImportError:  # pragma: no cover - verified via dual-interpreter runs
    sp = None
    HAS_SYMPY = False


def _v_factor(n: int, prime: int) -> Tuple[int, int]:
    """Return (exponent, odd_or_coprime_part) using tail-free finite-bit arithmetic."""
    if n == 0:
        return (0, 0)

    def _step(acc: Tuple[int, int], _: int) -> Tuple[int, int]:
        exp, rem = acc
        if rem != 0 and rem % prime == 0:
            return (exp + 1, rem // prime)
        return (exp, rem)

    # Number of divisions by p >= 2 is bounded by n.bit_length().
    return reduce(_step, range(n.bit_length() + 1), (0, n))


def shifted_defect_symbolic(runs: Sequence[int] | None = None) -> Dict[str, object]:
    """Build shifted-defect identity 2^L*(y_L + c) = 3^m*(x0 + c) + c*zeroWordC in SymPy and Lean."""
    if runs is None:
        lean_stmt = (
            "theorem shifted_single_zero_run (u r b x₀ : ℕ) (c : ℤ) (hc : c % 2 = 1) :\n"
            "  (2 : ℤ) ^ (u + r + b) * (iterOffsetShortcut c (u + r + b) x₀ + c) =\n"
            "    (3 : ℤ) ^ (u + b) * ((x₀ : ℤ) + c) + c * ((3 ^ b * 2 ^ u * (2 ^ r - 1) : ℕ) : ℤ)"
        )
        sympy_payload: Dict[str, object] = {}
        if HAS_SYMPY:
            x0, c, yL, u, r, b = sp.symbols("x0 c yL u r b")
            zero_expr = (3 ** b) * (2 ** u) * (2 ** r - 1)
            lhs = (2 ** (u + r + b)) * (yL + c)
            rhs = (3 ** (u + b)) * (x0 + c) + c * zero_expr
            sympy_payload = {
                "zeroWordC_sympy": str(sp.factor(zero_expr)),
                "equation_sympy": str(sp.Eq(lhs, rhs)),
                "trailing_3_factor": "3**b",
                "leading_2_factor": "2**u",
            }
        return {
            "mode": "parametric_single_zero_run",
            "has_sympy": HAS_SYMPY,
            "lean4_statement": lean_stmt,
            "sympy": sympy_payload,
        }

    word = ParityWord.from_runs(tuple(runs), start_bit=1)
    period_s = word.length
    weight_m = word.ones
    word_c = word.word_c
    zero_c = word.zero_word_c
    conservation_ok = (word_c + (1 << period_s)) == ((3 ** weight_m) + zero_c)

    b_trail = word.trailing_ones
    u_lead = word.first_zero_idx
    v3_zero, rem3 = _v_factor(zero_c, 3)
    v2_rem, core_cofactor = _v_factor(rem3, 2)

    factor_str = (
        f"3^{v3_zero} * 2^{v2_rem} * {core_cofactor}"
        if zero_c > 0
        else "0"
    )
    lean_stmt = (
        f"example (x₀ : ℕ) (c : ℤ) (hc : c % 2 = 1) :\n"
        f"  (2 : ℤ) ^ {period_s} * (iterOffsetShortcut c {period_s} x₀ + c) =\n"
        f"    (3 : ℤ) ^ {weight_m} * ((x₀ : ℤ) + c) + c * ({zero_c} : ℤ)"
    )
    sympy_info: Dict[str, object] = {}
    if HAS_SYMPY:
        x0, c, yL = sp.symbols("x0 c yL")
        lhs = sp.Integer(1 << period_s) * (yL + c)
        rhs = sp.Integer(3 ** weight_m) * (x0 + c) + c * sp.Integer(zero_c)
        sympy_info = {
            "equation_sympy": str(sp.Eq(lhs, rhs)),
            "defect_factorisation_sympy": str(sp.factorint(zero_c)) if zero_c > 1 else str(zero_c),
        }

    return {
        "mode": "concrete_runs",
        "has_sympy": HAS_SYMPY,
        "runs": list(runs),
        "S": period_s,
        "m": weight_m,
        "wordC": word_c,
        "zeroWordC": zero_c,
        "conservation_identity_ok": conservation_ok,
        "trailing_ones": b_trail,
        "leading_ones": u_lead,
        "v3_zeroWordC": v3_zero,
        "v2_zeroWordC": v2_rem,
        "core_cofactor": core_cofactor,
        "zeroWordC_factored": factor_str,
        "lean4_statement": lean_stmt,
        "sympy": sympy_info,
    }


@dataclass(frozen=True)
class HomogeneityReport:
    """Dual-mode (SymPy symbolic + seeded numeric) (x0, c)-homogeneity diagnosis."""

    name: str
    classification: str
    is_homogeneous: bool
    symbolic_checked: bool
    symbolic_homogeneous: bool | None
    symbolic_degree: int | None
    numeric_checked: bool
    numeric_scaling_invariant: bool | None
    archimedean_sensitive: bool | None
    multiplicative_sensitive: bool | None
    sample_count: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "name": self.name,
            "classification": self.classification,
            "is_homogeneous": self.is_homogeneous,
            "symbolic_checked": self.symbolic_checked,
            "symbolic_homogeneous": self.symbolic_homogeneous,
            "symbolic_degree": self.symbolic_degree,
            "numeric_checked": self.numeric_checked,
            "numeric_scaling_invariant": self.numeric_scaling_invariant,
            "archimedean_sensitive": self.archimedean_sensitive,
            "multiplicative_sensitive": self.multiplicative_sensitive,
            "sample_count": self.sample_count,
        }


def _symbolic_homogeneity_check(sympy_expr: object) -> Tuple[bool, int | None]:
    """Check exact scaling invariance under (x0, c, yL) -> (k*x0, k*c, k*yL)."""
    if not HAS_SYMPY or sympy_expr is None:
        return (False, None)
    x0, c, yL = sp.symbols("x0 c yL")
    k = sp.Symbol("k", positive=True, integer=True)
    expr = sympy_expr.lhs - sympy_expr.rhs if isinstance(sympy_expr, sp.Equality) else sp.sympify(sympy_expr)
    if sp.simplify(expr) == 0:
        return (True, 0)
    scaled = expr.subs({x0: k * x0, c: k * c, yL: k * yL})
    if sp.simplify(scaled - expr) == 0:
        return (True, 0)
    ratio = sp.simplify(scaled / expr)
    if ratio.free_symbols.issubset({k}) and ratio != 0:
        if ratio == 1:
            return (True, 0)
        log_deg = sp.simplify(sp.log(ratio) / sp.log(k))
        if log_deg.is_Integer:
            return (True, int(log_deg))
    return (False, None)


def _generate_coprime_triples(seed: int, sample_count: int) -> Tuple[Tuple[int, int, int], ...]:
    rng = random.Random(seed)

    def _one(_: int) -> Tuple[int, int, int]:
        x_base = rng.randrange(3, 500, 2)
        c_base = rng.randrange(1, 99, 2)
        g = math.gcd(x_base, c_base)
        x_prim = x_base // g
        if x_prim % 2 == 0:
            x_prim += 1
        c_prim = c_base // g
        if c_prim % 2 == 0:
            c_prim += 1
        g2 = math.gcd(x_prim, c_prim)
        k_scale = rng.randrange(3, 35, 2)
        return (x_prim // g2, c_prim // g2, k_scale)

    return tuple(map(_one, range(sample_count)))


def analyze_homogeneity(
    name: str,
    sympy_expr: object | None = None,
    numeric_fn: Callable[[int, int], object] | None = None,
    seed: int = 42,
    sample_count: int = 24,
) -> HomogeneityReport:
    """Detect whether a hypothesis breaks (x0, c) -> (k*x0, k*c) homogeneity."""
    sym_checked = False
    sym_hom: bool | None = None
    sym_deg: int | None = None
    if HAS_SYMPY and sympy_expr is not None:
        sym_checked = True
        sym_hom, sym_deg = _symbolic_homogeneity_check(sympy_expr)

    num_checked = False
    num_inv: bool | None = None
    arch_sens: bool | None = None
    mult_sens: bool | None = None
    if numeric_fn is not None:
        num_checked = True
        triples = _generate_coprime_triples(seed, sample_count)

        def _infer_deg_pair(tr: Tuple[int, int, int]) -> int | None:
            x0_v, c_v, k_v = tr
            v0 = numeric_fn(x0_v, c_v)
            v1 = numeric_fn(k_v * x0_v, k_v * c_v)
            if isinstance(v0, bool) or isinstance(v1, bool):
                return 0
            if sym_deg is not None:
                return sym_deg
            if v0 == 0:
                return 0 if v1 == 0 else None
            return next(filter(lambda d: v1 == (k_v ** d) * v0, (0, 1, 2, 3, 4)), None)

        inferred_degrees = tuple(map(_infer_deg_pair, triples))
        first_deg = next(filter(lambda d: d is not None, inferred_degrees), None)
        eff_deg = sym_deg if sym_deg is not None else first_deg

        def _eval_scale_break(tr: Tuple[int, int, int]) -> bool:
            x0_v, c_v, k_v = tr
            v0 = numeric_fn(x0_v, c_v)
            v1 = numeric_fn(k_v * x0_v, k_v * c_v)
            if isinstance(v0, bool) or isinstance(v1, bool):
                return bool(v0) != bool(v1)
            if eff_deg is None:
                return True
            return v1 != (k_v ** eff_deg) * v0

        scale_breaks = any(map(_eval_scale_break, triples))
        num_inv = not scale_breaks
        if sym_deg is None and num_inv and eff_deg is not None:
            sym_deg = eff_deg

        # Check Archimedean sensitivity by growing coprime x0 across dyadic scales at fixed c.
        def _coprime_scaled_x(tr: Tuple[int, int, int]) -> Tuple[int, int, int, int]:
            x0_v, c_v, _ = tr
            big_x = x0_v * (1 << 20)
            cand = next(
                filter(lambda cand_x: cand_x % 2 == 1 and math.gcd(cand_x, abs(c_v)) == 1, range(big_x + 1, big_x + 4096)),
                big_x + 1,
            )
            return (x0_v, c_v, cand, c_v)

        arch_pairs = tuple(map(_coprime_scaled_x, triples))
        arch_sens = any(
            map(lambda p: numeric_fn(p[0], p[1]) != numeric_fn(p[2], p[3]), arch_pairs)
        )

        # Check multiplicative sensitivity asymptotically at high scale (above bounded thresholds)
        # by testing gcd=1 vs gcd=k on large coprime pairs (x_big, c_big).
        def _asymp_mult_break(tr: Tuple[int, int, int]) -> bool:
            x0_v, c_v, k_v = tr
            x_big = (1 << 30) * x0_v + 2
            c_big = c_v
            x_big = next(
                filter(lambda cx: cx % 2 == 1 and math.gcd(cx, abs(c_big)) == 1, range(x_big + 1, x_big + 4096)),
                x_big + 1,
            )
            v_prim = numeric_fn(x_big, c_big)
            v_scal = numeric_fn(k_v * x_big, k_v * c_big)
            if isinstance(v_prim, bool) or isinstance(v_scal, bool):
                return bool(v_prim) != bool(v_scal)
            if eff_deg is None:
                return True
            return v_scal != (k_v ** eff_deg) * v_prim

        mult_sens = any(map(_asymp_mult_break, triples))

    # Combine modes conservatively: homogeneous ONLY when all applicable modes agree.
    sym_ok = True if not sym_checked else bool(sym_hom)
    num_ok = True if not num_checked else bool(num_inv)
    is_hom = (sym_checked or num_checked) and sym_ok and num_ok

    if is_hom:
        classification = "homogeneous"
    elif arch_sens and mult_sens:
        classification = "both_archimedean_and_multiplicative_non_homogeneous"
    elif mult_sens:
        classification = "multiplicative_non_homogeneous"
    elif arch_sens:
        classification = "archimedean_non_homogeneous"
    else:
        classification = "non_homogeneous"

    return HomogeneityReport(
        name=name,
        classification=classification,
        is_homogeneous=is_hom,
        symbolic_checked=sym_checked,
        symbolic_homogeneous=sym_hom,
        symbolic_degree=sym_deg,
        numeric_checked=num_checked,
        numeric_scaling_invariant=num_inv,
        archimedean_sensitive=arch_sens,
        multiplicative_sensitive=mult_sens,
        sample_count=sample_count if num_checked else 0,
    )


# APAF Bioinformatics | symbolic.py | Approved | 2026-12-18
