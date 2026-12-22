"""Exact zero-loop Stickelberger, Eisenstein cyclotomic, and Teichmuller p-adic primitives.

Implements exact arbitrary-precision reduction of exponential sums `E_{p^k}(S; 1)` in the
totally ramified Eisenstein ring `Z[t] / (Phi_{p^k}(1 + t))`, exact `v_{pi_k}` valuations and
leading Stickelberger parity units, surgical SymPy resultant cross-checks, exact Teichmuller
lifts `omega(r) mod p^{prec}`, Stickelberger Gauss-sum congruences
`g(omega^{-a}) == -pi^a / a! (mod pi^{a+1})`, Gauss-Teichmuller reconstruction, binomial-moment
filtration depths `h_p(S)`, and residue-class `v_p(N_r(p^k))` summaries.

AST-auditable zero-loop, Python 3.9.6-safe (no `slots=True`, no `int.bit_count()`), and guards
optional `sympy` imports so `/usr/bin/python3` passes cleanly.
"""

from __future__ import annotations

from collections import Counter
from functools import lru_cache, reduce
import math
from typing import Dict, Sequence, Tuple

from .ax_katz_poly_ops import vp_int

try:
    import sympy as _sp
    HAS_SYMPY = True
except Exception:
    _sp = None  # type: ignore[assignment]
    HAS_SYMPY = False

STICKELBERGER_MODULI_PK: Tuple[Tuple[int, int], ...] = (
    (2, 2), (2, 3), (2, 4), (2, 5), (2, 6),
    (3, 1), (3, 2), (3, 3),
    (5, 1), (5, 2),
    (7, 1), (7, 2),
)

__all__ = (
    "HAS_SYMPY",
    "STICKELBERGER_MODULI_PK",
    "cyclotomic_eisenstein_poly",
    "eisenstein_reduce_exp_sum",
    "residue_count_padic_summary",
    "stickelberger_gauss_sum_padic",
    "sympy_verify_eisenstein_resultant",
    "teichmuller_character_valuations",
    "teichmuller_lift_mod_pk",
    "verify_stickelberger_gauss_identities",
)


def _poly_trim(coeffs: Tuple[int, ...]) -> Tuple[int, ...]:
    idx = next(filter(lambda i: coeffs[i] != 0, range(len(coeffs) - 1, -1, -1)), -1)
    return coeffs[: idx + 1] if idx >= 0 else ()


def _poly_mod_monic(poly: Sequence[int], mod_poly: Tuple[int, ...], mod_int: int = 0) -> Tuple[int, ...]:
    """Reduce integer polynomial `poly` modulo monic `mod_poly` (optionally modulo `mod_int`)."""
    deg_m = len(mod_poly) - 1
    buf = list(map(lambda c: (int(c) % mod_int) if mod_int > 0 else int(c), poly))
    if len(buf) <= deg_m:
        padded = buf + [0] * (deg_m - len(buf))
        return tuple(padded)

    def _elim(_u: None, k: int) -> None:
        lead = (buf[k] % mod_int) if mod_int > 0 else buf[k]
        if lead != 0:
            shift = k - deg_m

            def _sub(_u2: None, j: int) -> None:
                nv = buf[shift + j] - lead * mod_poly[j]
                buf[shift + j] = (nv % mod_int) if mod_int > 0 else nv
                return None

            reduce(_sub, range(deg_m), None)
        buf[k] = 0
        return None

    reduce(_elim, range(len(buf) - 1, deg_m - 1, -1), None)
    return tuple(buf[:deg_m])


def _binom_shift_poly(counts: Sequence[int], mod_poly: Tuple[int, ...], mod_int: int = 0) -> Tuple[int, ...]:
    """Evaluate `sum_r counts[r] * (1 + t)^r mod mod_poly` via exact Horner scheme."""
    deg_m = len(mod_poly) - 1

    def _mul_one_plus_t(acc: Tuple[int, ...], coeff: int) -> Tuple[int, ...]:
        # Multiply acc(t) by (1 + t) mod monic mod_poly, then add coeff.
        shifted = [0] * (deg_m + 1)
        reduce(lambda _u, j: shifted.__setitem__(j, shifted[j] + acc[j]), range(deg_m), None)
        reduce(lambda _u, j: shifted.__setitem__(j + 1, shifted[j + 1] + acc[j]), range(deg_m), None)
        shifted[0] += int(coeff)
        if mod_int > 0:
            reduce(lambda _u, j: shifted.__setitem__(j, shifted[j] % mod_int), range(deg_m + 1), None)
        return _poly_mod_monic(shifted, mod_poly, mod_int=mod_int)

    init = (0,) * deg_m
    return reduce(_mul_one_plus_t, reversed(tuple(map(int, counts))), init)


@lru_cache(maxsize=32)
def cyclotomic_eisenstein_poly(p: int, k: int) -> Tuple[int, ...]:
    """Exact integer coefficients `(e_0, ..., e_deg)` of `E_{p, k}(t) = Phi_{p^k}(1 + t)`."""
    p_i, k_i = int(p), int(k)
    if p_i < 2 or k_i < 1:
        raise ValueError("cyclotomic_eisenstein_poly requires p >= 2, k >= 1")
    step = p_i ** (k_i - 1)
    deg = step * (p_i - 1)
    # Phi_{p^k}(1 + t) = sum_{j=0}^{p-1} (1 + t)^{j * p^{k-1}}.
    return tuple(
        map(
            lambda r: sum(map(lambda j: math.comb(j * step, r) if (j * step) >= r else 0, range(p_i))),
            range(deg + 1),
        )
    )


def _valuation_and_lead_from_rem(rem: Tuple[int, ...], p: int) -> Dict[str, object]:
    p_i, e_deg = int(p), len(rem)
    nz = tuple(filter(lambda j: rem[j] != 0, range(e_deg)))
    if not nz:
        return {
            "is_exact_zero": True,
            "v_pi": None,
            "v_p": None,
            "v_p_capped": 12.0,
            "j_star": -1,
            "lead_digit": 0,
            "parity_sign": 0,
            "v_pi_is_odd": False,
        }
    vals = tuple(map(lambda j: (e_deg * vp_int(rem[j], p_i) + j, j), nz))
    v_pi, j_star = min(vals, key=lambda pair: pair[0])
    q_p = v_pi // e_deg
    lead_digit = (rem[j_star] // (p_i ** q_p)) % p_i
    if p_i == 2:
        parity_sign = 1
    else:
        parity_sign = 1 if lead_digit <= (p_i // 2) else -1
    return {
        "is_exact_zero": False,
        "v_pi": int(v_pi),
        "v_p": round(float(v_pi) / float(e_deg), 8),
        "v_p_capped": round(min(12.0, float(v_pi) / float(e_deg)), 8),
        "j_star": int(j_star),
        "lead_digit": int(lead_digit),
        "parity_sign": int(parity_sign),
        "v_pi_is_odd": bool(v_pi & 1),
    }


def eisenstein_reduce_exp_sum(counts_mod_pk: Sequence[int], p: int, k: int) -> Dict[str, object]:
    """Exactly reduce `sum_{r=0}^{p^k-1} N_r zeta_{p^k}^r` in `Z[t] / (Phi_{p^k}(1 + t))`."""
    p_i, k_i = int(p), int(k)
    mod_pk = p_i ** k_i
    if len(counts_mod_pk) != mod_pk:
        raise ValueError(f"counts_mod_pk length {len(counts_mod_pk)} != {mod_pk}")
    eis = cyclotomic_eisenstein_poly(p_i, k_i)
    rem = _binom_shift_poly(counts_mod_pk, eis, mod_int=0)
    info = _valuation_and_lead_from_rem(rem, p_i)
    info.update({
        "p": p_i,
        "k": k_i,
        "mod_pk": mod_pk,
        "e_deg": len(eis) - 1,
        "rem_coeffs": rem,
    })
    return info


def sympy_verify_eisenstein_resultant(counts_mod_pk: Sequence[int], p: int, k: int) -> Dict[str, object]:
    """Surgical `HAS_SYMPY`-guarded cross-check of `v_{pi_k}` vs `v_p(Res_x(Phi_{p^k}(x), P(x)))`."""
    if not HAS_SYMPY or _sp is None:
        return {"has_sympy": False, "skipped": True, "viols": 0}
    p_i, k_i = int(p), int(k)
    mod_pk = p_i ** k_i
    if mod_pk > 27:
        return {"has_sympy": True, "skipped": True, "viols": 0}
    eis_info = eisenstein_reduce_exp_sum(counts_mod_pk, p_i, k_i)
    x_sym = _sp.Symbol("x")
    cyc_poly = _sp.cyclotomic_poly(mod_pk, x_sym)
    sum_poly = reduce(
        lambda acc, rn: acc + (_sp.Integer(int(rn[1])) * (x_sym ** rn[0]) if int(rn[1]) != 0 else _sp.Integer(0)),
        enumerate(counts_mod_pk),
        _sp.Integer(0),
    )
    res_int = int(_sp.resultant(cyc_poly, sum_poly, x_sym))
    if res_int == 0:
        viols = 0 if bool(eis_info["is_exact_zero"]) else 1
        return {"has_sympy": True, "skipped": False, "viols": viols, "res_is_zero": True}
    vp_res = vp_int(res_int, p_i)
    viols = 0 if (not bool(eis_info["is_exact_zero"]) and int(eis_info["v_pi"]) == vp_res) else 1
    return {
        "has_sympy": True,
        "skipped": False,
        "viols": viols,
        "res_is_zero": False,
        "vp_resultant": vp_res,
        "v_pi": eis_info["v_pi"],
    }


@lru_cache(maxsize=256)
def teichmuller_lift_mod_pk(r: int, p: int, prec_k: int = 8) -> int:
    """Exact Teichmuller lift `omega(r) mod p^{prec_k}` (`0` if `p | r`)."""
    p_i, pk_i = int(p), int(prec_k)
    mod_p = p_i ** pk_i
    r_m = int(r) % p_i
    if r_m == 0:
        return 0
    return pow(int(r) % mod_p, p_i ** (pk_i - 1), mod_p)


def stickelberger_gauss_sum_padic(p: int, a: int, prec_k: int = 4) -> Tuple[int, ...]:
    """Compute `g(omega^{-a}) = sum_{u=1}^{p-1} omega(u)^{p - 1 - a} (1 + t)^u mod (E_{p,1}, p^{prec_k})`."""
    p_i, a_i, pk_i = int(p), int(a), int(prec_k)
    if p_i < 3:
        raise ValueError("stickelberger_gauss_sum_padic requires odd prime p >= 3")
    if a_i < 0 or a_i > p_i - 2:
        raise ValueError(f"a={a_i} out of [0, {p_i - 2}]")
    mod_p = p_i ** pk_i
    counts = (0,) + tuple(
        map(lambda u: pow(teichmuller_lift_mod_pk(u, p_i, pk_i), p_i - 1 - a_i, mod_p), range(1, p_i))
    )
    eis = cyclotomic_eisenstein_poly(p_i, 1)
    return _binom_shift_poly(counts, eis, mod_int=mod_p)


def _poly_mul_mod(a_p: Tuple[int, ...], b_p: Tuple[int, ...], mod_poly: Tuple[int, ...], mod_int: int) -> Tuple[int, ...]:
    deg_m = len(mod_poly) - 1
    out = [0] * (2 * deg_m - 1) if deg_m > 0 else [0]

    def _i(_u: None, i: int) -> None:
        ai = a_p[i]
        if ai != 0:
            reduce(lambda _u2, j: out.__setitem__(i + j, (out[i + j] + ai * b_p[j]) % mod_int), range(len(b_p)), None)
        return None

    reduce(_i, range(len(a_p)), None)
    return _poly_mod_monic(out, mod_poly, mod_int=mod_int)


def verify_stickelberger_gauss_identities(
    p: int, sample_counts: Sequence[int], prec_k: int = 4,
) -> Dict[str, object]:
    """Verify Stickelberger Gauss-sum valuations, leading digits, and Gauss-Teichmuller inversion."""
    p_i, pk_i = int(p), int(prec_k)
    mod_p = p_i ** pk_i
    eis = cyclotomic_eisenstein_poly(p_i, 1)
    e_deg = len(eis) - 1

    def _check_a(a_i: int) -> int:
        g_poly = stickelberger_gauss_sum_padic(p_i, a_i, pk_i)
        info = _valuation_and_lead_from_rem(g_poly, p_i)
        if bool(info["is_exact_zero"]):
            return 1
        exp_lead = (-pow(math.factorial(a_i), -1, p_i)) % p_i
        return int(int(info["v_pi"]) != a_i or int(info["lead_digit"]) != exp_lead)

    gauss_viols = sum(map(_check_a, range(1, p_i - 1)))

    # Verify (p - 1) * (E_p(S; w) - N_0) == sum_{a=0}^{p-2} g(omega^{-a}) * omega(w)^a * M_p(S; a)
    # for w = 1..p-1 modulo (E_{p,1}(t), p^{prec_k}).
    counts = tuple(map(lambda c: int(c) % mod_p, sample_counts))
    g_table = tuple(map(lambda a_i: stickelberger_gauss_sum_padic(p_i, a_i, pk_i), range(p_i - 1)))
    m_table = tuple(
        map(
            lambda a_i: sum(
                map(lambda r: (counts[r] * pow(teichmuller_lift_mod_pk(r, p_i, pk_i), a_i, mod_p)) % mod_p, range(1, p_i))
            ) % mod_p,
            range(p_i - 1),
        )
    )

    def _check_w(w: int) -> int:
        lhs_counts = tuple(
            map(lambda r: ((p_i - 1) * counts[r]) % mod_p if r > 0 else 0, range(p_i))
        )
        # Reindex (1+t)^{w*r mod p}.
        permuted = [0] * p_i
        reduce(
            lambda _u, r: permuted.__setitem__((w * r) % p_i, (permuted[(w * r) % p_i] + lhs_counts[r]) % mod_p),
            range(1, p_i),
            None,
        )
        lhs = _binom_shift_poly(permuted, eis, mod_int=mod_p)
        om_w = teichmuller_lift_mod_pk(w, p_i, pk_i)

        def _add_term(acc: Tuple[int, ...], a_i: int) -> Tuple[int, ...]:
            sc = (pow(om_w, a_i, mod_p) * m_table[a_i]) % mod_p
            return tuple(map(lambda j: (acc[j] + sc * g_table[a_i][j]) % mod_p, range(e_deg)))

        rhs = reduce(_add_term, range(p_i - 1), (0,) * e_deg)
        return int(lhs != rhs)

    recon_viols = sum(map(_check_w, range(1, p_i)))
    return {
        "p": p_i,
        "prec_k": pk_i,
        "gauss_viols": gauss_viols,
        "recon_viols": recon_viols,
        "stick_viols": gauss_viols + recon_viols,
    }


def teichmuller_character_valuations(
    counts_mod_p: Sequence[int], p: int, prec_k: int = 10, c_rescale: int = 1,
) -> Dict[str, object]:
    """Compute exact `v_p(M_p(S; a))` split by parity of `a` and binomial filtration depth `h_p(S)`."""
    p_i, pk_i = int(p), int(prec_k)
    mod_p = p_i ** pk_i
    counts = tuple(map(int, counts_mod_p))
    c_ok = (int(c_rescale) % p_i) != 0
    inv_om_c = pow(teichmuller_lift_mod_pk(int(c_rescale), p_i, pk_i), -1, mod_p) if c_ok else 1

    def _eval_a(a_i: int) -> Tuple[int, float]:
        raw_m = sum(
            map(lambda r: (counts[r] * pow(teichmuller_lift_mod_pk(r, p_i, pk_i), a_i, mod_p)) % mod_p, range(1, p_i))
        ) % mod_p
        norm_m = (raw_m * pow(inv_om_c, a_i, mod_p)) % mod_p
        vp_v = pk_i if norm_m == 0 else vp_int(norm_m, p_i)
        return (int(vp_v), float(vp_v))

    pairs = tuple(map(_eval_a, range(p_i - 1)))
    vp_by_a = tuple(map(lambda x: x[0], pairs))
    even_vals = tuple(map(lambda a_i: pairs[a_i][1], filter(lambda a_i: (a_i & 1) == 0, range(1, p_i - 1))))
    odd_vals = tuple(map(lambda a_i: pairs[a_i][1], filter(lambda a_i: (a_i & 1) == 1, range(1, p_i - 1))))
    even_mean = (sum(even_vals) / float(len(even_vals))) if even_vals else 0.0
    odd_mean = (sum(odd_vals) / float(len(odd_vals))) if odd_vals else 0.0

    # Binomial-moment filtration depth h_p(S): least j in 0..p-1 with sum_r N_r C(r, j) != 0 mod p.
    h_p = next(
        filter(
            lambda j: (sum(map(lambda r: counts[r] * math.comb(r, j), range(j, p_i))) % p_i) != 0,
            range(p_i),
        ),
        p_i,
    )
    return {
        "vp_by_a": vp_by_a,
        "even_vp_mean": round(even_mean, 6),
        "odd_vp_mean": round(odd_mean, 6),
        "odd_minus_even_vp": round(odd_mean - even_mean, 6),
        "filtration_depth_hp": int(h_p),
        "c_rescale_applied": bool(c_ok and int(c_rescale) != 1),
    }


def residue_count_padic_summary(
    values: Sequence[int], p: int, k: int, c_rescale: int = 1,
) -> Dict[str, object]:
    """Compute exact Eisenstein `v_{pi_k}`, Stickelberger parity, and residue-class `v_p(N_r)` stats."""
    p_i, k_i = int(p), int(k)
    mod_pk = p_i ** k_i
    ctr = Counter(map(lambda v: int(v) % mod_pk, values))
    counts = tuple(map(lambda r: int(ctr.get(r, 0)), range(mod_pk)))
    eis = eisenstein_reduce_exp_sum(counts, p_i, k_i)
    n_zero = sum(map(lambda c: int(c == 0), counts))
    nz_counts = tuple(filter(lambda c: c > 0, counts))
    vps = tuple(map(lambda c: vp_int(c, p_i), nz_counts))
    n_div = sum(map(lambda v: int(v >= 1), vps))
    out: Dict[str, object] = {
        "p": p_i,
        "k": k_i,
        "mod_pk": mod_pk,
        "total_n": len(values),
        "n_zero_classes": n_zero,
        "frac_div_p": round(float(n_div) / float(max(1, len(nz_counts))), 6),
        "min_vp_nz": min(vps) if vps else -1,
        "mean_vp_nz": round(float(sum(vps)) / float(max(1, len(vps))), 6),
        "is_exact_zero": bool(eis["is_exact_zero"]),
        "v_pi": eis["v_pi"],
        "v_p": eis["v_p"],
        "v_p_capped": eis["v_p_capped"],
        "lead_digit": eis["lead_digit"],
        "parity_sign": eis["parity_sign"],
        "v_pi_is_odd": eis["v_pi_is_odd"],
        "counts_mod_pk": counts,
    }
    if k_i == 1 and p_i >= 3:
        teich = teichmuller_character_valuations(counts, p_i, prec_k=10, c_rescale=c_rescale)
        out.update(teich)
    return out


# APAF Bioinformatics | stickelberger_padic_ops.py | Approved | 2026-12-22
