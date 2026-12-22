"""Exact zero-loop truncated 2-typical and 5-typical Witt vector primitives.

Implements arbitrary-precision integer Witt sum polynomials `S_n(x, y)` and 3-way Collatz
Witt sums `S_n^{(3)}(x, (a - 1) x, c)` in `W_k(F_2) ~= Z / 2^k Z` (`k <= 14`), exact
multilinear integer Zhegalkin/Mobius transforms over `Z[X_0..X_{k-1}] / (X_i^2 - X_i)`
(`k <= 6`), surgical `HAS_SYMPY`-guarded verification of universal bivariate `S_0..S_3(X, Y)`
and Collatz-specialised `k <= 6` polynomials, unreduced carry-defect and ghost-overflow
profiles, `5`-typical `W_k(F_5)` coordinates via exact Teichmuller lifts, `K1` identity
audits, and a planted `W_k(F_2)` affine-subspace positive control.

AST-auditable zero-loop, Python 3.9.6-safe (no `slots=True`, no `int.bit_count()`), and guards
optional `sympy` imports so `/usr/bin/python3` passes cleanly.
"""

from __future__ import annotations

from functools import lru_cache, reduce
from itertools import product
from typing import Dict, Sequence, Tuple

from .ax_katz_poly_ops import vp_int
from .stickelberger_padic_ops import teichmuller_lift_mod_pk

try:
    import sympy as _sp
    HAS_SYMPY = True
except Exception:
    _sp = None  # type: ignore[assignment]
    HAS_SYMPY = False

__all__ = (
    "HAS_SYMPY",
    "build_planted_witt_control",
    "int_to_witt2_bits",
    "sympy_verify_witt2_polynomials",
    "verify_witt_k1_identities",
    "witt2_carry_defect_profile",
    "witt2_collatz_multilinear_coeffs",
    "witt2_collatz_step_int",
    "witt2_ghost_components",
    "witt2_sum_int",
    "witt5_coords_and_ghost",
)


def _pop2_int(val: int) -> int:
    return bin(abs(int(val))).count("1")


def int_to_witt2_bits(x: int, k: int) -> Tuple[int, ...]:
    """Return truncated `2`-typical Witt coordinates `(x_0, ..., x_{k-1})` in `{0, 1}^k`."""
    x_m = int(x) & ((1 << int(k)) - 1)
    return tuple(map(lambda i: (x_m >> i) & 1, range(int(k))))


def witt2_ghost_components(x: int, k: int) -> Tuple[int, ...]:
    """Return ghost components `w_n(x_tilde) = x mod 2^{n+1}` for `{0, 1}`-lifted `W_k(F_2)`."""
    x_i = int(x)
    return tuple(map(lambda n: x_i & ((1 << (n + 1)) - 1), range(int(k))))


def _witt2_invert_ghosts(ghosts: Sequence[int]) -> Tuple[Tuple[int, ...], int]:
    """Solve `sum_{i=0}^{n} 2^i S_i^{2^{n-i}} = ghosts[n]` exactly over `Z`."""
    def _step(acc: Tuple[Tuple[int, ...], int], n: int) -> Tuple[Tuple[int, ...], int]:
        s_prev, viols = acc
        sub = sum(map(lambda i: (s_prev[i] ** (1 << (n - i))) << i, range(n)))
        num = int(ghosts[n]) - sub
        bad = int((num & ((1 << n) - 1)) != 0)
        return (s_prev + (num >> n,), viols + bad)

    return reduce(_step, range(len(ghosts)), ((), 0))


def witt2_sum_int(x: int, y: int, k: int) -> Tuple[int, ...]:
    """Compute exact integer `2`-typical Witt sum coordinates `(S_0, ..., S_{k-1})`."""
    k_i = int(k)
    x_i, y_i = int(x), int(y)
    ghosts = tuple(map(lambda n: (x_i & ((1 << (n + 1)) - 1)) + (y_i & ((1 << (n + 1)) - 1)), range(k_i)))
    s_coords, viols = _witt2_invert_ghosts(ghosts)
    if viols != 0:
        raise AssertionError(f"witt2_sum_int divisibility failure (viols={viols})")
    return s_coords


def witt2_collatz_step_int(x: int, a_val: int, c_val: int, k: int) -> Tuple[int, ...]:
    """Compute exact 3-way unreduced `W_k(F_2)` sum for `x + (a - 1) x + c` (`a in {3, 5}`)."""
    k_i = int(k)
    x_i, a_i, c_i = int(x), int(a_val), int(c_val)
    b_val = (a_i - 1) * x_i
    ghosts = tuple(
        map(
            lambda n: (
                (x_i & ((1 << (n + 1)) - 1))
                + (b_val & ((1 << (n + 1)) - 1))
                + (c_i & ((1 << (n + 1)) - 1))
            ),
            range(k_i),
        )
    )
    s_coords, viols = _witt2_invert_ghosts(ghosts)
    if viols != 0:
        raise AssertionError(f"witt2_collatz_step_int divisibility failure (viols={viols})")
    return s_coords


def witt2_carry_defect_profile(x: int, a_val: int, c_val: int, k: int) -> Dict[str, object]:
    """Compute unreduced Witt carry defects `Delta_n^W`, `v_2(S_n)`, and ghost overflows `gamma_n`."""
    k_i, x_i, a_i, c_i = int(k), int(x), int(a_val), int(c_val)
    s_coords = witt2_collatz_step_int(x_i, a_i, c_i, k_i)
    y_val = a_i * x_i + c_i
    red_bits = tuple(map(lambda n: (y_val >> n) & 1, range(k_i)))
    mod2_viols = sum(map(lambda n: int((s_coords[n] & 1) != red_bits[n]), range(k_i)))
    defects = tuple(map(lambda n: (s_coords[n] - red_bits[n]) >> 1, range(k_i)))
    # Ghost overflow gamma_n^{(c)}(x) = (a * (x mod 2^{n+1}) + (c mod 2^{n+1}) - (ax+c mod 2^{n+1})) / 2^{n+1}.
    gammas = tuple(
        map(
            lambda n: (
                a_i * (x_i & ((1 << (n + 1)) - 1))
                + (c_i & ((1 << (n + 1)) - 1))
                - (y_val & ((1 << (n + 1)) - 1))
            ) >> (n + 1),
            range(k_i),
        )
    )
    v2_sn = tuple(map(lambda s: k_i if s == 0 else min(k_i, vp_int(s, 2)), s_coords))
    nz_def = tuple(filter(lambda d: d != 0, defects))
    v2_def = tuple(map(lambda d: min(k_i, vp_int(d, 2)), nz_def))
    max_bits = max(map(lambda s: abs(s).bit_length(), s_coords)) if s_coords else 0
    return {
        "k": k_i,
        "s_coords": s_coords,
        "red_bits": red_bits,
        "defects": defects,
        "gammas": gammas,
        "mod2_viols": mod2_viols,
        "mean_v2_sn": float(sum(v2_sn)) / float(max(1, len(v2_sn))),
        "mean_v2_defect": float(sum(v2_def)) / float(max(1, len(v2_def))) if v2_def else float(k_i),
        "frac_defect_nz": float(len(nz_def)) / float(max(1, k_i)),
        "mean_gamma": float(sum(gammas)) / float(max(1, len(gammas))),
        "frac_gamma_ge2": float(sum(map(lambda g: int(g >= 2), gammas))) / float(max(1, len(gammas))),
        "max_bit_len": int(max_bits),
    }


def _mobius_z_inplace(vals: Sequence[int], n_bits: int) -> Tuple[int, ...]:
    """Exact integer Mobius/Zhegalkin transform over `Z[X_0..X_{n-1}] / (X_i^2 - X_i)`."""
    arr = list(map(int, vals))
    size = 1 << n_bits

    def _bit_pass(_u: None, bit: int) -> None:
        step = 1 << bit

        def _mask(_u2: None, m: int) -> None:
            if (m & step) != 0:
                arr[m] -= arr[m ^ step]
            return None

        reduce(_mask, range(size), None)
        return None

    reduce(_bit_pass, range(n_bits), None)
    return tuple(arr)


def _eval_multilinear_z(coeffs: Tuple[int, ...], mask: int) -> int:
    return sum(map(lambda s: coeffs[s] if (s & mask) == s else 0, range(len(coeffs))))


@lru_cache(maxsize=64)
def witt2_collatz_multilinear_coeffs(a_val: int, c_val: int, k: int) -> Dict[str, object]:
    """Compute exact integer multilinear polynomials of `S_n^{(3)}(X, (a-1)X, c)` for `k <= 6`."""
    k_i, a_i, c_i = int(k), int(a_val), int(c_val)
    if k_i < 1 or k_i > 6:
        raise ValueError("witt2_collatz_multilinear_coeffs supports 1 <= k <= 6")
    size = 1 << k_i
    table = tuple(map(lambda x: witt2_collatz_step_int(x, a_i, c_i, k_i), range(size)))

    def _coord_stats(n: int) -> Dict[str, object]:
        vals = tuple(map(lambda row: row[n], table))
        coeffs = _mobius_z_inplace(vals, k_i)
        nz = tuple(filter(lambda s: coeffs[s] != 0, range(size)))
        deg = max(map(_pop2_int, nz)) if nz else -1
        max_abs = max(map(lambda s: abs(coeffs[s]), nz)) if nz else 0
        rt_viols = sum(map(lambda m: int(_eval_multilinear_z(coeffs, m) != vals[m]), range(size)))
        return {
            "n": n,
            "degree": deg,
            "monomials": len(nz),
            "max_abs_coeff": max_abs,
            "roundtrip_viols": rt_viols,
            "coeffs": coeffs,
        }

    coords = tuple(map(_coord_stats, range(k_i)))
    return {
        "a_val": a_i,
        "c_val": c_i,
        "k": k_i,
        "coords": coords,
        "total_monomials": sum(map(lambda d: int(d["monomials"]), coords)),
        "max_degree": max(map(lambda d: int(d["degree"]), coords)),
        "max_abs_coeff": max(map(lambda d: int(d["max_abs_coeff"]), coords)),
        "roundtrip_viols": sum(map(lambda d: int(d["roundtrip_viols"]), coords)),
    }


def sympy_verify_witt2_polynomials(max_k_general: int = 4, max_k_collatz: int = 6) -> Dict[str, object]:
    """Surgical `HAS_SYMPY`-guarded exact symbolic check of `S_0..S_3(X, Y)` & Collatz `k <= 6`."""
    if not HAS_SYMPY or _sp is None:
        return {"has_sympy": False, "skipped": True, "viols": 0}
    kg = min(4, int(max_k_general))
    kc = min(6, int(max_k_collatz))
    x_syms = _sp.symbols(f"x0:{kg}")
    y_syms = _sp.symbols(f"y0:{kg}")

    def _build_s(acc: Tuple[object, ...], n: int) -> Tuple[object, ...]:
        wx = sum(map(lambda i: (_sp.Integer(1 << i)) * (x_syms[i] ** (1 << (n - i))), range(n + 1)))
        wy = sum(map(lambda i: (_sp.Integer(1 << i)) * (y_syms[i] ** (1 << (n - i))), range(n + 1)))
        sub = sum(map(lambda i: (_sp.Integer(1 << i)) * (acc[i] ** (1 << (n - i))), range(n)))
        s_n = _sp.expand((wx + wy - sub) / _sp.Integer(1 << n))
        return acc + (s_n,)

    s_polys = reduce(_build_s, range(kg), ())
    term_counts = tuple(map(lambda p: len(_sp.Add.make_args(p)), s_polys))

    def _check_ghost_id(n: int) -> int:
        lhs = sum(map(lambda i: (_sp.Integer(1 << i)) * (s_polys[i] ** (1 << (n - i))), range(n + 1)))
        wx = sum(map(lambda i: (_sp.Integer(1 << i)) * (x_syms[i] ** (1 << (n - i))), range(n + 1)))
        wy = sum(map(lambda i: (_sp.Integer(1 << i)) * (y_syms[i] ** (1 << (n - i))), range(n + 1)))
        return int(_sp.expand(lhs - wx - wy) != 0)

    ghost_viols = sum(map(_check_ghost_id, range(kg)))

    # Evaluate S_0..S_{kg-1} at sample integer pairs against witt2_sum_int.
    def _check_pair(pair: Tuple[int, int]) -> int:
        xv, yv = pair
        subs_map = dict(
            tuple(map(lambda i: (x_syms[i], (xv >> i) & 1), range(kg)))
            + tuple(map(lambda i: (y_syms[i], (yv >> i) & 1), range(kg)))
        )
        expected = witt2_sum_int(xv, yv, kg)
        return sum(map(lambda n: int(int(s_polys[n].subs(subs_map)) != expected[n]), range(kg)))

    eval_viols = sum(map(_check_pair, ((1, 1), (3, 5), (7, 11), (15, 13))))

    # Verify Collatz multilinear polynomials at k = kc for c in (1, -1, 5).
    def _check_collatz(c_val: int) -> int:
        ml = witt2_collatz_multilinear_coeffs(3, c_val, kc)
        return int(ml["roundtrip_viols"])

    collatz_viols = sum(map(_check_collatz, (1, -1, 5)))
    return {
        "has_sympy": True,
        "skipped": False,
        "general_k": kg,
        "collatz_k": kc,
        "general_term_counts": term_counts,
        "ghost_viols": ghost_viols,
        "eval_viols": eval_viols,
        "collatz_viols": collatz_viols,
        "viols": ghost_viols + eval_viols + collatz_viols,
    }


def witt5_coords_and_ghost(x: int, k: int = 4) -> Dict[str, object]:
    """Compute exact `5`-typical Witt coordinates `(d_0, ..., d_{k-1})` via Teichmuller lifts."""
    k_i = int(k)
    mod5 = 5 ** k_i
    x_m = int(x) % mod5

    def _peel(acc: Tuple[Tuple[int, ...], int], _i: int) -> Tuple[Tuple[int, ...], int]:
        ds, rem = acc
        d_i = rem % 5
        om = teichmuller_lift_mod_pk(d_i, 5, prec_k=k_i)
        nxt = ((rem - om) % mod5) // 5
        return (ds + (d_i,), nxt)

    digits, _ = reduce(_peel, range(k_i), ((), x_m))
    recon = sum(map(lambda i: (5 ** i) * teichmuller_lift_mod_pk(digits[i], 5, prec_k=k_i), range(k_i))) % mod5
    base5 = tuple(map(lambda i: (x_m // (5 ** i)) % 5, range(k_i)))
    nz_count = sum(map(lambda d: int(d != 0), digits))
    differs_base5 = int(digits != base5)
    return {
        "digits": digits,
        "base5_digits": base5,
        "recon_viols": int(recon != x_m),
        "nz_frac": float(nz_count) / float(max(1, k_i)),
        "differs_from_base5": bool(differs_base5),
    }


def verify_witt_k1_identities(k: int = 6) -> Dict[str, object]:
    """Certify `K1a`--`K1d`: mod-2 adder, odd-`c` automorphism, ghost reflection, and `W_k(F_5)`."""
    k_i = int(k)
    mod2 = 1 << k_i

    # K1a: S_n mod 2 == binary addition bit & odd-c automorphism x -> c * x mod 2^k.
    def _check_auto(pair: Tuple[int, int]) -> int:
        c_val, x = pair
        lhs = ((3 * ((c_val * x) % mod2) + c_val) % mod2)
        rhs = (c_val * ((3 * x + 1) % mod2)) % mod2
        s_pos = witt2_collatz_step_int(x, 3, c_val, k_i)
        mod2_bad = sum(map(lambda n: int((s_pos[n] & 1) != (((3 * x + c_val) >> n) & 1)), range(k_i)))
        return int(lhs != rhs) + mod2_bad

    auto_viols = sum(map(_check_auto, product((-1, 5, 13, 17, 25, 211, 257), range(1, min(mod2, 32), 2))))

    # K1b: Ghost-overflow reflection gamma_n^{(-1)}(2^{n+1} - u) == 3 - gamma_n^{(+1)}(u) when 2^{n+1} !| (3u + 1).
    def _check_gamma_refl(n: int) -> int:
        m = 1 << (n + 1)

        def _u(u: int) -> int:
            y_pos = 3 * u + 1
            if (y_pos % m) == 0:
                return 0
            g_pos = (3 * u + 1 - (y_pos % m)) >> (n + 1)
            u_neg = m - u
            y_neg = 3 * u_neg - 1
            g_neg = (3 * u_neg + ((-1) % m) - (y_neg % m)) >> (n + 1)
            return int(g_neg != (3 - g_pos))

        return sum(map(_u, range(1, min(m, 32), 2)))

    gamma_viols = sum(map(_check_gamma_refl, range(1, k_i)))

    # K1c: c == 1 mod 16 (3x+17) matches 3x+1 for n <= 3; c == 1 mod 256 (3x+257) matches for n <= 7.
    low17_viols = sum(
        map(
            lambda x: int(witt2_collatz_step_int(x, 3, 17, 4) != witt2_collatz_step_int(x, 3, 1, 4)),
            range(1, 32, 2),
        )
    )
    low257_viols = sum(
        map(
            lambda x: int(witt2_collatz_step_int(x, 3, 257, 8) != witt2_collatz_step_int(x, 3, 1, 8)),
            range(1, 64, 2),
        )
    )

    # K1d: W_k(F_5) exact reconstruction and non-trivial Teichmuller lift separation from base 5.
    w5_checks = tuple(map(lambda x: witt5_coords_and_ghost(x, k=4), (2, 7, 13, 27, 123, 703)))
    w5_viols = sum(map(lambda d: int(d["recon_viols"]), w5_checks))
    w5_differs = any(map(lambda d: bool(d["differs_from_base5"]), w5_checks))

    # Foil 2 (5x+1) separation via distinct multilinear structure at k = 4.
    ml3 = witt2_collatz_multilinear_coeffs(3, 1, 4)
    ml5 = witt2_collatz_multilinear_coeffs(5, 1, 4)
    foil2_sep = (ml3["total_monomials"] != ml5["total_monomials"]) or (ml3["max_abs_coeff"] != ml5["max_abs_coeff"])

    return {
        "k1_witt_viols": auto_viols + gamma_viols + low17_viols + low257_viols + w5_viols + int(not w5_differs),
        "auto_viols": auto_viols,
        "gamma_viols": gamma_viols,
        "low17_viols": low17_viols,
        "low257_viols": low257_viols,
        "w5_viols": w5_viols,
        "w5_differs_from_base5": bool(w5_differs),
        "foil2_witt_separated": bool(foil2_sep),
    }


def build_planted_witt_control(k: int = 8) -> Dict[str, object]:
    """Build planted `W_k(F_2)` affine-subspace control vs uniform odd baseline."""
    k_i = int(k)
    n_coset = min(16, 1 << max(1, k_i - 4))
    planted_lo = tuple(map(lambda q: 1 + (q << 4), range(n_coset)))
    planted_hi = tuple(map(lambda q: 15 + (q << 4), range(n_coset)))
    uniform_odd = tuple(range(1, min(256, 1 << k_i), 2))
    p_lo = sum(map(lambda x: float(witt2_carry_defect_profile(x, 3, 1, k_i)["mean_v2_sn"]), planted_lo)) / float(len(planted_lo))
    p_hi = sum(map(lambda x: float(witt2_carry_defect_profile(x, 3, 1, k_i)["mean_v2_sn"]), planted_hi)) / float(len(planted_hi))
    u_def = sum(map(lambda x: float(witt2_carry_defect_profile(x, 3, 1, k_i)["mean_v2_sn"]), uniform_odd)) / float(len(uniform_odd))
    return {
        "planted_1mod16_v2_sn": round(p_lo, 6),
        "planted_15mod16_v2_sn": round(p_hi, 6),
        "uniform_mean_v2_sn": round(u_def, 6),
        "positive_control_ok": bool((p_lo - u_def) > 0.3 and (u_def - p_hi) > 0.5),
    }


# APAF Bioinformatics | witt_vector_ops.py | Approved | 2026-12-22
