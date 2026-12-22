"""Zero-loop exact QQ oriented-matroid, chirotope, GP-syzygy, and active-basis cocircuit ops.

AST-auditable zero-loop, zero-comprehension, Python 3.9.6-safe (`bin().count("1")`,
no `slots=True`), and guards optional `sympy`/`scipy` imports so `/usr/bin/python3` passes.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import chain, combinations
import math
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from .bit_circuit_proof_ops import HAS_SCIPY, HAS_SYMPY, m_min_strict_ballot
from .bit_polytope_cuts_ops import exact_frac_farkas_verify, solve_polytope_lp_robust
from .domain_base import exact_det_int_fallback
from .models import ShortcutMap

if HAS_SYMPY:
    from sympy.polys.domains import QQ as _QQ
    from sympy.polys.domains import ZZ as _ZZ
    from sympy.polys.matrices import DomainMatrix as _DomainMatrix
else:  # pragma: no cover - verified via dual-interpreter runs
    _QQ = _ZZ = _DomainMatrix = None  # type: ignore[assignment]

from .overnight_common import IntIneq, SparseIntRow, gcd_seq as _gcd_seq, sign_int as _sign_int, var_step_index as _var_step_of

__all__ = (
    "HAS_SCIPY",
    "HAS_SYMPY",
    "audit_three_term_gp_chirotope",
    "build_compact_carry_ballot_arrangement",
    "chirotope_lookup_sign",
    "compute_complete_chirotope",
    "exact_det_sign_qq",
    "exact_qq_rref_and_nullspace",
    "extract_active_face_qq_cocircuits",
    "extract_circuits_and_cocircuits_from_chirotope",
    "test_las_vergnas_gp_extension",
)


def _lcm_int(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return max(abs(a), abs(b), 1)
    return abs(a * b) // math.gcd(abs(a), abs(b))


def _clear_frac_row_to_int(entries: Sequence[Tuple[int, Fraction]]) -> SparseIntRow:
    nz = tuple(filter(lambda kv: kv[1] != 0, entries))
    if not nz:
        return ()
    lcm_d = reduce(_lcm_int, map(lambda kv: int(kv[1].denominator), nz), 1)
    ints = tuple(map(lambda kv: (kv[0], int(kv[1].numerator) * (lcm_d // int(kv[1].denominator))), nz))
    g = _gcd_seq(tuple(map(lambda kv: kv[1], ints)))
    scaled = tuple(map(lambda kv: (kv[0], kv[1] // g), ints)) if g > 1 else ints
    return tuple(sorted(scaled, key=lambda kv: kv[0]))


def _canonicalise_sign_vec(vec: Tuple[int, ...]) -> Tuple[int, ...]:
    first = next(filter(lambda v: v != 0, vec), 0)
    if first == 0:
        return vec
    return vec if first > 0 else tuple(map(lambda v: -v, vec))


def _support_set(vec: Tuple[int, ...]) -> FrozenSet[int]:
    return frozenset(filter(lambda i: vec[i] != 0, range(len(vec))))


def _keep_minimal_supports(vecs: Sequence[Tuple[int, ...]]) -> Tuple[Tuple[int, ...], ...]:
    dedup = tuple(sorted(frozenset(filter(lambda v: any(v), map(_canonicalise_sign_vec, vecs)))))
    supps = tuple(map(_support_set, dedup))

    def _is_min(idx: int) -> bool:
        si = supps[idx]
        return not any(map(lambda j: j != idx and supps[j] < si, range(len(supps))))

    return tuple(map(lambda i: dedup[i], filter(_is_min, range(len(dedup)))))


def _vecs_orthogonal(x_sig: Tuple[int, ...], y_sig: Tuple[int, ...]) -> bool:
    prods = tuple(filter(lambda p: p != 0, map(lambda ab: ab[0] * ab[1], zip(x_sig, y_sig))))
    if not prods:
        return True
    return (1 in prods) and (-1 in prods)


def _frac_sparse_rref(
    sparse_rows: Sequence[Sequence[Tuple[int, int]]],
    n_cols: int,
    compute_nullspace: bool,
) -> Dict[str, object]:
    n_rows = len(sparse_rows)
    row_dicts = tuple(map(lambda r: dict(filter(lambda kv: kv[1] != 0, map(lambda cv: (cv[0], Fraction(int(cv[1]))), r))), sparse_rows))

    def _step(acc: Tuple[Tuple[Dict[int, Fraction], ...], Tuple[int, ...], int], col: int) -> Tuple[Tuple[Dict[int, Fraction], ...], Tuple[int, ...], int]:
        rows, pivs, rk = acc
        if rk >= n_rows:
            return acc
        piv_i = next(filter(lambda r: rows[r].get(col, Fraction(0)) != 0, range(rk, n_rows)), None)
        if piv_i is None:
            return acc
        sw = rows if piv_i == rk else tuple(map(lambda i: rows[piv_i] if i == rk else (rows[rk] if i == piv_i else rows[i]), range(n_rows)))
        pr = sw[rk]
        pv = pr[col]
        nr = dict(map(lambda kv: (kv[0], kv[1] / pv), pr.items()))

        def _elim_row(idx: int) -> Dict[int, Fraction]:
            if idx == rk:
                return nr
            ri = sw[idx]
            fac = ri.get(col, Fraction(0))
            if fac == 0:
                return ri
            merged = dict(ri)
            reduce(lambda _u, kv: merged.__setitem__(kv[0], merged.get(kv[0], Fraction(0)) - fac * kv[1]), nr.items(), None)
            return dict(filter(lambda kv: kv[1] != 0, merged.items()))

        return (tuple(map(_elim_row, range(n_rows))), pivs + (col,), rk + 1)

    rref_rows, pivs, rk = reduce(_step, range(n_cols), (row_dicts, (), 0))
    piv_set = frozenset(pivs)
    free_cols = tuple(filter(lambda c: c not in piv_set, range(n_cols)))
    null_int: Tuple[SparseIntRow, ...] = ()
    if compute_nullspace and free_cols:
        def _null_vec(fc: int) -> SparseIntRow:
            entries = [(fc, Fraction(1))] + list(
                filter(lambda kv: kv[1] != 0, map(lambda ir: (ir[1], -rref_rows[ir[0]].get(fc, Fraction(0))), enumerate(pivs)))
            )
            return _clear_frac_row_to_int(entries)

        null_int = tuple(map(_null_vec, free_cols))
    rref_sparse = tuple(map(lambda d: tuple(sorted(d.items(), key=lambda kv: kv[0])), filter(bool, rref_rows)))
    return {
        "rank": rk, "pivots": pivs, "n_rows": n_rows, "n_cols": n_cols,
        "nullity": n_cols - rk, "null_basis_int": null_int,
        "rref_sparse": rref_sparse, "backend": "stdlib_fraction_sparse",
    }


def exact_qq_rref_and_nullspace(
    sparse_rows: Sequence[Sequence[Tuple[int, int]]],
    n_cols: int,
    compute_nullspace: bool = False,
) -> Dict[str, object]:
    """Exact RREF and optional integer-cleared nullspace over `Q` via sparse `DomainMatrix`."""
    n_rows = len(sparse_rows)
    if n_rows == 0 or n_cols == 0:
        nb = tuple(map(lambda c: ((c, 1),), range(n_cols))) if compute_nullspace else ()
        return {"rank": 0, "pivots": (), "n_rows": n_rows, "n_cols": n_cols, "nullity": n_cols, "null_basis_int": nb, "rref_sparse": (), "backend": "empty"}
    if not HAS_SYMPY or _DomainMatrix is None or _QQ is None:
        return _frac_sparse_rref(sparse_rows, n_cols, compute_nullspace)

    def _to_row_dict(row: Sequence[Tuple[int, int]]) -> Dict[int, object]:
        acc: Dict[int, int] = {}
        reduce(lambda _u, cv: acc.__setitem__(cv[0], acc.get(cv[0], 0) + int(cv[1])), row, None)
        return dict(map(lambda kv: (kv[0], _QQ(kv[1])), filter(lambda kv: kv[1] != 0, acc.items())))

    sdm = dict(filter(lambda ir: bool(ir[1]), map(lambda i: (i, _to_row_dict(sparse_rows[i])), range(n_rows))))
    dm = _DomainMatrix(sdm, (n_rows, n_cols), _QQ)
    rref_dm, pivs_raw = dm.rref()
    pivs = tuple(map(int, pivs_raw))
    r_sdm = rref_dm.to_sdm()

    def _qq_to_frac(val: object) -> Fraction:
        return Fraction(int(val.numerator), int(val.denominator))  # type: ignore[attr-defined]

    rref_sparse = tuple(
        map(
            lambda r_i: tuple(sorted(map(lambda kv: (int(kv[0]), _qq_to_frac(kv[1])), r_sdm[r_i].items()), key=lambda kv: kv[0])),
            sorted(filter(lambda r_i: bool(r_sdm[r_i]), r_sdm.keys())),
        )
    )
    null_int: Tuple[SparseIntRow, ...] = ()
    if compute_nullspace:
        ns_dm = dm.nullspace()
        ns_sdm = ns_dm.to_sdm()
        null_int = tuple(
            filter(
                bool,
                map(
                    lambda r_i: _clear_frac_row_to_int(tuple(map(lambda kv: (int(kv[0]), _qq_to_frac(kv[1])), ns_sdm[r_i].items()))),
                    sorted(ns_sdm.keys()),
                ),
            )
        )
    return {
        "rank": len(pivs), "pivots": pivs, "n_rows": n_rows, "n_cols": n_cols,
        "nullity": n_cols - len(pivs), "null_basis_int": null_int,
        "rref_sparse": rref_sparse, "backend": "sympy_domain_matrix_qq",
    }


def exact_det_sign_qq(sq_rows: Tuple[Tuple[int, ...], ...]) -> int:
    """Exact determinant sign in `{-1, 0, +1}` via SymPy `DomainMatrix(ZZ)` or `Fraction` fallback."""
    n_dim = len(sq_rows)
    if n_dim == 0:
        return 1
    if HAS_SYMPY and _DomainMatrix is not None and _ZZ is not None:
        sdm = dict(
            filter(
                lambda ir: bool(ir[1]),
                map(
                    lambda r_i: (r_i, dict(map(lambda cj: (cj[0], _ZZ(int(cj[1]))), filter(lambda cj: cj[1] != 0, enumerate(sq_rows[r_i]))))),
                    range(n_dim),
                ),
            )
        )
        det_val = _DomainMatrix(sdm, (n_dim, n_dim), _ZZ).det()
        return _sign_int(int(det_val))
    return _sign_int(exact_det_int_fallback(sq_rows))


def chirotope_lookup_sign(chiro: Dict[Tuple[int, ...], int], seq: Sequence[int]) -> int:
    """Evaluate alternating chirotope sign `chi(seq)`, returning `0` on repeated indices."""
    k = len(seq)
    if len(frozenset(seq)) < k:
        return 0
    inv = sum(map(lambda ij: int(seq[ij[0]] > seq[ij[1]]), combinations(range(k), 2)))
    base = chiro.get(tuple(sorted(seq)), 0)
    return base if ((inv & 1) == 0) else -base


def compute_complete_chirotope(
    col_vectors: Tuple[Tuple[int, ...], ...],
    max_bases: int = 3003,
) -> Dict[str, object]:
    """Compute exact chirotope `chi : C(E, r) -> {-1, 0, +1}` for compact rank-`r` columns."""
    n_elem = len(col_vectors)
    if n_elem == 0:
        return {"n_elem": 0, "rank": 0, "n_tuples": 0, "n_bases": 0, "n_nonbases": 0, "chiro": {}, "skipped": False}
    rank = len(col_vectors[0])
    n_tup = math.comb(n_elem, rank) if rank <= n_elem else 0
    if n_tup > max_bases or rank == 0:
        return {"n_elem": n_elem, "rank": rank, "n_tuples": n_tup, "n_bases": 0, "n_nonbases": 0, "chiro": {}, "skipped": True}

    def _eval_idx(idx_tup: Tuple[int, ...]) -> Tuple[Tuple[int, ...], int]:
        sq = tuple(map(lambda r_i: tuple(map(lambda j: col_vectors[j][r_i], idx_tup)), range(rank)))
        return (idx_tup, exact_det_sign_qq(sq))

    chiro = dict(map(_eval_idx, combinations(range(n_elem), rank)))
    n_bases = sum(map(lambda v: int(v != 0), chiro.values()))
    return {
        "n_elem": n_elem, "rank": rank, "n_tuples": n_tup,
        "n_bases": n_bases, "n_nonbases": n_tup - n_bases,
        "chiro": chiro, "skipped": False,
    }


def _gp_axiom_ok(s1: int, s2: int, s3: int) -> bool:
    if s1 == 0 and s2 == 0 and s3 == 0:
        return True
    ss = (s1, s2, s3)
    return (1 in ss) and (-1 in ss)


def audit_three_term_gp_chirotope(
    chiro: Dict[Tuple[int, ...], int],
    n_elem: int,
    rank: int,
) -> Dict[str, object]:
    """Exhaustively verify all 3-term Grassmann-Plucker syzygies and count simplicial mutations."""
    if rank < 2 or n_elem < rank + 2:
        return {"n_triples": 0, "gp_axiom_viols": 0, "gp_zero_frac": 0.0, "gp_2term_rigid_frac": 0.0, "gp_3term_mutable_frac": 0.0, "n_mutations": 0, "mutation_ratio": 0.0}
    all_e = range(n_elem)
    bad_bases: Set[Tuple[int, ...]] = set()
    counts = [0, 0, 0, 0]  # [total, viols, zero, rigid_2term]
    mut_cnt = [0]

    def _chk_quad(tau: Tuple[int, ...], qd: Tuple[int, int, int, int]) -> None:
        a, b, c, d = qd
        s1 = chirotope_lookup_sign(chiro, tau + (a, b)) * chirotope_lookup_sign(chiro, tau + (c, d))
        s2 = -chirotope_lookup_sign(chiro, tau + (a, c)) * chirotope_lookup_sign(chiro, tau + (b, d))
        s3 = chirotope_lookup_sign(chiro, tau + (a, d)) * chirotope_lookup_sign(chiro, tau + (b, c))
        counts[0] += 1
        if not _gp_axiom_ok(s1, s2, s3):
            counts[1] += 1
        nz = int(s1 != 0) + int(s2 != 0) + int(s3 != 0)
        if nz == 0:
            counts[2] += 1
        elif nz == 2:
            counts[3] += 1
            reduce(
                lambda _u, pair: bad_bases.add(tuple(sorted(tau + pair))),
                filter(lambda p: chirotope_lookup_sign(chiro, tau + p) != 0, ((a, b), (c, d), (a, c), (b, d), (a, d), (b, c))),
                None,
            )
        else:
            mut_cnt[0] += 1
            pairs = (((a, b), (c, d), s1), ((a, c), (b, d), s2), ((a, d), (b, c), s3))

            def _chk_flip(_u: None, idx: int) -> None:
                p_cur, p_oth, s_cur = pairs[idx]
                other_s = tuple(map(lambda j: pairs[j][2], filter(lambda j: j != idx, (0, 1, 2))))
                if not _gp_axiom_ok(-s_cur, other_s[0], other_s[1]):
                    bad_bases.add(tuple(sorted(tau + p_cur)))
                    bad_bases.add(tuple(sorted(tau + p_oth)))
                return None

            reduce(_chk_flip, (0, 1, 2), None)
        return None

    def _for_tau(_u: None, tau: Tuple[int, ...]) -> None:
        tau_s = frozenset(tau)
        rem = tuple(filter(lambda e: e not in tau_s, all_e))
        reduce(lambda _u2, qd: _chk_quad(tau, qd), combinations(rem, 4), None)
        return None

    reduce(_for_tau, combinations(all_e, rank - 2), None)
    tot = max(1, counts[0])
    bases = tuple(filter(lambda kv: kv[1] != 0, chiro.items()))
    n_mut = sum(map(lambda kv: int(kv[0] not in bad_bases), bases))
    return {
        "n_triples": counts[0], "gp_axiom_viols": counts[1],
        "gp_zero_frac": round(float(counts[2]) / float(tot), 6),
        "gp_2term_rigid_frac": round(float(counts[3]) / float(tot), 6),
        "gp_3term_mutable_frac": round(float(mut_cnt[0]) / float(tot), 6),
        "n_mutations": n_mut,
        "mutation_ratio": round(float(n_mut) / float(max(1, len(bases))), 6),
    }


def extract_circuits_and_cocircuits_from_chirotope(
    chiro: Dict[Tuple[int, ...], int],
    n_elem: int,
    rank: int,
) -> Dict[str, object]:
    """Extract exact minimal-support signed circuits and cocircuits and verify orthogonality."""
    if rank < 1 or n_elem <= rank:
        return {"circuits": (), "cocircuits": (), "n_circuits": 0, "n_cocircuits": 0, "n_pos_circuits": 0, "n_pos_cocircuits": 0, "mean_circuit_supp": 0.0, "mean_cocircuit_supp": 0.0, "ortho_viols": 0}

    def _circ_from_sub(sub: Tuple[int, ...]) -> Tuple[int, ...]:
        vec = [0] * n_elem
        reduce(
            lambda _u, j: vec.__setitem__(
                sub[j],
                (1 if (j & 1) == 0 else -1) * chiro.get(sub[:j] + sub[j + 1:], 0),
            ),
            range(rank + 1),
            None,
        )
        return tuple(vec)

    def _cocirc_from_hyp(hyp: Tuple[int, ...]) -> Tuple[int, ...]:
        hyp_s = frozenset(hyp)
        return tuple(map(lambda e: 0 if e in hyp_s else chirotope_lookup_sign(chiro, hyp + (e,)), range(n_elem)))

    circuits = _keep_minimal_supports(tuple(map(_circ_from_sub, combinations(range(n_elem), rank + 1))))
    cocircuits = _keep_minimal_supports(tuple(map(_cocirc_from_hyp, combinations(range(n_elem), rank - 1))))
    n_pos_c = sum(map(lambda c: int(all(map(lambda v: v >= 0, c))), circuits))
    n_pos_d = sum(map(lambda d: int(all(map(lambda v: v >= 0, d))), cocircuits))
    ortho_v = sum(map(lambda cd: int(not _vecs_orthogonal(cd[0], cd[1])), chain.from_iterable(map(lambda c: map(lambda d: (c, d), cocircuits), circuits))))
    mean_c = (sum(map(lambda c: len(_support_set(c)), circuits)) / float(len(circuits))) if circuits else 0.0
    mean_d = (sum(map(lambda d: len(_support_set(d)), cocircuits)) / float(len(cocircuits))) if cocircuits else 0.0
    return {
        "circuits": circuits, "cocircuits": cocircuits,
        "n_circuits": len(circuits), "n_cocircuits": len(cocircuits),
        "n_pos_circuits": n_pos_c, "n_pos_cocircuits": n_pos_d,
        "mean_circuit_supp": round(mean_c, 6), "mean_cocircuit_supp": round(mean_d, 6),
        "ortho_viols": ortho_v,
    }


def test_las_vergnas_gp_extension(
    chiro: Dict[Tuple[int, ...], int],
    n_elem: int,
    rank: int,
    ext_hyperplane_signs: Dict[Tuple[int, ...], int],
) -> Dict[str, object]:
    """Check 3-term GP coherence of a single-element extension `e*` given `sigma(H)` on `C(E, r-1)`."""
    if rank < 2 or n_elem < rank + 1:
        return {"n_ext_triples": 0, "ext_gp_viols": 0, "ext_gp_valid": True, "n_ext_nonzero": 0}
    counts = [0, 0]

    def _for_tau(_u: None, tau: Tuple[int, ...]) -> None:
        tau_s = frozenset(tau)
        rem = tuple(filter(lambda e: e not in tau_s, range(n_elem)))

        def _chk_abc(_u2: None, abc: Tuple[int, int, int]) -> None:
            a, b, c = abc
            s1 = chirotope_lookup_sign(chiro, tau + (a, b)) * chirotope_lookup_sign(ext_hyperplane_signs, tau + (c,))
            s2 = -chirotope_lookup_sign(chiro, tau + (a, c)) * chirotope_lookup_sign(ext_hyperplane_signs, tau + (b,))
            s3 = chirotope_lookup_sign(chiro, tau + (b, c)) * chirotope_lookup_sign(ext_hyperplane_signs, tau + (a,))
            counts[0] += 1
            if not _gp_axiom_ok(s1, s2, s3):
                counts[1] += 1
            return None

        reduce(_chk_abc, combinations(rem, 3), None)
        return None

    reduce(_for_tau, combinations(range(n_elem), rank - 2), None)
    return {
        "n_ext_triples": counts[0], "ext_gp_viols": counts[1],
        "ext_gp_valid": (counts[1] == 0),
        "n_ext_nonzero": sum(map(lambda v: int(v != 0), ext_hyperplane_signs.values())),
    }


def _reorient_chirotope(chiro: Dict[Tuple[int, ...], int], flip_set: FrozenSet[int]) -> Dict[Tuple[int, ...], int]:
    return dict(
        map(
            lambda kv: (kv[0], -kv[1] if ((sum(map(lambda e: int(e in flip_set), kv[0])) & 1) == 1) else kv[1]),
            chiro.items(),
        )
    )


def _carry_ballot_ext_signs(cols: Tuple[Tuple[int, ...], ...], ray: Tuple[int, ...], rank: int) -> Dict[Tuple[int, ...], int]:
    def _one(hyp: Tuple[int, ...]) -> Tuple[Tuple[int, ...], int]:
        sq = tuple(map(lambda r_i: tuple(map(lambda j: cols[j][r_i], hyp)) + (ray[r_i],), range(rank)))
        return (hyp, exact_det_sign_qq(sq))

    return dict(map(_one, combinations(range(len(cols)), rank - 1)))


def build_compact_carry_ballot_arrangement(
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    dyadic_shell: bool = False,
    excise_x0: Sequence[int] = (),
) -> Dict[str, object]:
    """Build exact rank-5 coupled carry-mux-ballot arrangements (`1A` dual hyperplanes, `1B` horizon rays)."""
    c_in = 1 if a_val == 5 else (((c_val + 1) // 2) & 1)
    d_hi_bit = 0 if a_val == 5 else ((((c_val + 1) // 2) >> 1) & 1)
    m_min_b = m_min_strict_ballot(min(horizon_l, 6))
    # Config 1A (rank 5, 11 elements): coords = (h, x01, x02, k1, w1) for local carry-mux-ballot dual normals.
    cols_1a: Tuple[Tuple[int, ...], ...] = (
        (1, 0, 0, 0, 0),                           # 0: homogeniser h
        (0, 1, 0, 0, 0),                           # 1: x_{0,1} >= 0
        (1, -1, 0, 0, 0),                          # 2: x_{0,1} <= 1
        (0, 0, 1, 0, 0),                           # 3: x_{0,2} >= 0
        (1, 0, -1, 0, 0),                          # 4: x_{0,2} <= 1
        (c_in, -1, 0, 1, 0),                       # 5: carry k1 lower lock
        (1 - c_in, 1, 0, -1, 0),                   # 6: carry k1 upper lock
        (d_hi_bit, 1, 1, -1, -1),                  # 7: mux parity w1 facet
        (1, -1, -1, 0, 1),                         # 8: carry-ballot cross facet
        (1 - (1 if dyadic_shell else 0), 0, -1 if dyadic_shell else 1, 0, 1),  # 9: shell-coupled ballot
        (1, 0, 0, 1, 1 - m_min_b % 2),             # 10: horizon parity-ballot tilt
    )
    chi_1a_res = compute_complete_chirotope(cols_1a)
    chi_1a: Dict[Tuple[int, ...], int] = chi_1a_res["chiro"]  # type: ignore[assignment]
    gp_1a = audit_three_term_gp_chirotope(chi_1a, len(cols_1a), 5)
    cc_1a = extract_circuits_and_cocircuits_from_chirotope(chi_1a, len(cols_1a), 5)
    # Reorientation `~q` check swapping element signs on input/complement axes.
    chi_re = _reorient_chirotope(chi_1a, frozenset((1, 2, 3, 4)))
    gp_re = audit_three_term_gp_chirotope(chi_re, len(cols_1a), 5)
    cc_re = extract_circuits_and_cocircuits_from_chirotope(chi_re, len(cols_1a), 5)
    reorient_viols = int(
        gp_1a["gp_2term_rigid_frac"] != gp_re["gp_2term_rigid_frac"]
        or gp_1a["n_mutations"] != gp_re["n_mutations"]
        or cc_1a["n_circuits"] != cc_re["n_circuits"]
        or cc_1a["n_cocircuits"] != cc_re["n_cocircuits"]
    )
    # Config 1B (rank 5, 10 elements): projected unwrapped summary rays `(1, x0_lo, x0_hi, carry_flux, ballot_margin)`.
    smap = ShortcutMap(a_val, c_val)
    poles = frozenset(excise_x0)
    lo_x = (1 << (bits_b - 1)) + 1 if dyadic_shell else 1
    sample_xs = tuple(filter(lambda x: x not in poles, range(lo_x, min(1 << bits_b, lo_x + 2 * 16), 2)))

    def _ray_of_x0(x0: int) -> Tuple[int, ...]:
        def _st(acc: Tuple[int, int, int], t: int) -> Tuple[int, int, int]:
            xc, mc, cf = acc
            mn = mc + (xc & 1)
            nxt = smap.step(xc) if xc > 0 else 0
            return (nxt, mn, cf + (1 if (xc & 1) and ((xc & 2) != 0) else 0))

        _, m_end, c_fl = reduce(_st, range(1, min(horizon_l, 8) + 1), (x0, 0, 0))
        return (1, (x0 >> 1) & 3, x0 >> max(1, bits_b - 2), c_fl, m_end - m_min_strict_ballot(min(horizon_l, 8)))

    s_rays = tuple(map(_ray_of_x0, sample_xs[:4]))
    base_rays: Tuple[Tuple[int, ...], ...] = (
        (1, 0, 0, 0, 0),
        (1, 3, 3, min(horizon_l, 8), max(1, min(horizon_l, 8) - m_min_strict_ballot(min(horizon_l, 8)))),  # -1 corner
        (1, 0, 1, 1, -1),
        (1, 2, 1, 2, 0),
        (1, 1, 3, 3, 1),
        (1, 3, 0, 0, -2),
    )
    cols_1b = (base_rays + s_rays)[:10]
    chi_1b_res = compute_complete_chirotope(cols_1b)
    chi_1b: Dict[Tuple[int, ...], int] = chi_1b_res["chiro"]  # type: ignore[assignment]
    gp_1b = audit_three_term_gp_chirotope(chi_1b, len(cols_1b), 5)
    cc_1b = extract_circuits_and_cocircuits_from_chirotope(chi_1b, len(cols_1b), 5)
    # Las Vergnas GP extension checks: (i) phantom corner ray, (ii) non-realisable 1-flip target.
    ext_phantom = _carry_ballot_ext_signs(cols_1b, (2, 5, 5, min(horizon_l, 8), 1), 5)
    lv_phantom = test_las_vergnas_gp_extension(chi_1b, len(cols_1b), 5, ext_phantom)
    first_nz_h = next(filter(lambda kv: kv[1] != 0, sorted(ext_phantom.items())), None)
    ext_bad = dict(ext_phantom)
    if first_nz_h is not None:
        ext_bad[first_nz_h[0]] = -first_nz_h[1]
    lv_bad = test_las_vergnas_gp_extension(chi_1b, len(cols_1b), 5, ext_bad)
    return {
        "a_val": a_val, "c_val": c_val, "bits_b": bits_b, "horizon_l": horizon_l,
        "dyadic_shell": dyadic_shell, "c_in": c_in, "d_hi_bit": d_hi_bit,
        "cfg1a_n_bases": chi_1a_res["n_bases"], "cfg1a_gp": gp_1a,
        "cfg1a_n_circuits": cc_1a["n_circuits"], "cfg1a_n_cocircuits": cc_1a["n_cocircuits"],
        "cfg1a_n_pos_circuits": cc_1a["n_pos_circuits"], "cfg1a_n_pos_cocircuits": cc_1a["n_pos_cocircuits"],
        "cfg1a_mean_c_supp": cc_1a["mean_circuit_supp"], "cfg1a_mean_d_supp": cc_1a["mean_cocircuit_supp"],
        "cfg1a_reorient_viols": reorient_viols,
        "cfg1b_n_bases": chi_1b_res["n_bases"], "cfg1b_gp": gp_1b,
        "cfg1b_n_circuits": cc_1b["n_circuits"], "cfg1b_n_cocircuits": cc_1b["n_cocircuits"],
        "cfg1b_n_pos_circuits": cc_1b["n_pos_circuits"], "cfg1b_n_pos_cocircuits": cc_1b["n_pos_cocircuits"],
        "lv_phantom_valid": lv_phantom["ext_gp_valid"], "lv_phantom_viols": lv_phantom["ext_gp_viols"],
        "lv_1flip_caught": not bool(lv_bad["ext_gp_valid"]), "lv_1flip_viols": lv_bad["ext_gp_viols"],
        "gp_axiom_viols": int(gp_1a["gp_axiom_viols"]) + int(gp_re["gp_axiom_viols"]) + int(gp_1b["gp_axiom_viols"]) + int(lv_phantom["ext_gp_viols"]),  # type: ignore[arg-type]
        "ortho_viols": int(cc_1a["ortho_viols"]) + int(cc_re["ortho_viols"]) + int(cc_1b["ortho_viols"]),  # type: ignore[arg-type]
        "cfg1a_chiro": chi_1a, "cfg1a_n_elem": len(cols_1a),
    }


def _float_row_to_int_terms(terms: Sequence[Tuple[int, float]], rhs: float) -> Tuple[SparseIntRow, int]:
    acc: Dict[int, int] = {}
    reduce(lambda _u, tv: acc.__setitem__(tv[0], acc.get(tv[0], 0) + int(round(tv[1]))), terms, None)
    return (tuple(sorted(filter(lambda kv: kv[1] != 0, acc.items()), key=lambda kv: kv[0])), int(round(rhs)))


def _derive_active_cocircuit_ineqs(
    core_eq: Tuple[Tuple[SparseIntRow, int], ...],
    core_ub: Tuple[Tuple[SparseIntRow, int], ...],
    local_to_global: Tuple[int, ...],
    n_local: int,
    max_derived: int = 8,
) -> Tuple[Tuple[IntIneq, ...], Dict[str, object]]:
    """Extract exact QQ nullspace cocircuits on active core and emit valid global integer cuts."""
    if not core_eq or n_local == 0:
        return ((), {"core_rank": 0, "core_nullity": 0, "max_coeff_bits": 0, "mean_cocircuit_supp": 0.0, "pos_neg_balance": 0.0, "n_derived_valid": 0})
    aug_rows = tuple(map(lambda r: r[0] + (((n_local, -r[1]),) if r[1] != 0 else ()), core_eq))
    rr = exact_qq_rref_and_nullspace(aug_rows, n_local + 1, compute_nullspace=True)
    null_b: Tuple[SparseIntRow, ...] = rr["null_basis_int"]  # type: ignore[assignment]
    max_bits = max(map(lambda rv: max(map(lambda kv: abs(kv[1]).bit_length(), rv), default=0), null_b), default=0)
    supps = tuple(map(len, null_b))
    mean_s = (sum(supps) / float(len(supps))) if supps else 0.0
    pos_neg = (
        sum(map(lambda rv: sum(map(lambda kv: int(kv[1] > 0), rv)), null_b)),
        sum(map(lambda rv: sum(map(lambda kv: int(kv[1] < 0), rv)), null_b)),
    )
    bal = (float(pos_neg[0]) / float(max(1, pos_neg[0] + pos_neg[1])))
    # Convert bounded-support equality-implied RREF rows (`sum c_i x_i == rhs`) into valid integer cuts `<=` / `>=`.
    rref_sp: Tuple[SparseIntRow, ...] = rr["rref_sparse"]  # type: ignore[assignment]

    def _rref_to_ineqs(row: SparseIntRow) -> Tuple[IntIneq, ...]:
        rhs_ent = next(filter(lambda kv: kv[0] == n_local, row), None)
        rhs_f = -rhs_ent[1] if rhs_ent is not None else Fraction(0)  # type: ignore[assignment,operator]
        lhs_f = tuple(filter(lambda kv: kv[0] != n_local, row))
        if not lhs_f or len(lhs_f) > 8:
            return ()
        all_f = lhs_f + (((n_local, -rhs_f),) if rhs_f != 0 else ())
        lcm_d = reduce(_lcm_int, map(lambda kv: int(kv[1].denominator), all_f), 1)
        g_lhs = tuple(map(lambda kv: (local_to_global[kv[0]], int(kv[1].numerator) * (lcm_d // int(kv[1].denominator))), lhs_f))
        g_rhs = int(rhs_f.numerator) * (lcm_d // int(rhs_f.denominator)) if rhs_f != 0 else 0
        if max(map(lambda kv: abs(kv[1]), g_lhs), default=0) > 64:
            return ()
        if len(g_lhs) == 1:
            return ((g_lhs, g_rhs), (((g_lhs[0][0], -g_lhs[0][1]),), -g_rhs))
        neg_lhs = tuple(map(lambda kv: (kv[0], -kv[1]), g_lhs))
        return ((g_lhs, g_rhs), (neg_lhs, -g_rhs))

    derived = tuple(chain.from_iterable(map(_rref_to_ineqs, rref_sp)))[:max_derived]
    stats = {
        "core_rank": rr["rank"], "core_nullity": rr["nullity"],
        "max_coeff_bits": max_bits, "mean_cocircuit_supp": round(mean_s, 4),
        "pos_neg_balance": round(bal, 4), "n_derived_valid": len(derived),
        "backend": rr["backend"],
    }
    return (derived, stats)


def extract_active_face_qq_cocircuits(
    poly: Dict[str, object],
    a_val: int,
    c_val: int,
    horizon_l: int,
    max_core_steps: int = 6,
) -> Dict[str, object]:
    """Full-shell sparse `DomainMatrix` equality rank, phantom covector anatomy, & active cocircuits."""
    n_vars = int(poly["n_vars"])  # type: ignore[arg-type]
    names: Tuple[str, ...] = poly["var_names"]  # type: ignore[assignment]
    eq_rows = poly["eq_rows"]  # type: ignore[arg-type]
    ub_rows = poly["ub_rows"]  # type: ignore[arg-type]
    x_vars = poly["x_vars"]  # type: ignore[assignment]
    w_idx: Tuple[int, ...] = poly["w_indices"]  # type: ignore[assignment]
    w_set = frozenset(w_idx)
    x0_set = frozenset(x_vars[0])
    eq_int = tuple(map(lambda r: _float_row_to_int_terms(r[0], r[1]), eq_rows))
    ub_int = tuple(map(lambda r: _float_row_to_int_terms(r[0], r[1]), ub_rows))
    aug_eq = tuple(map(lambda r: r[0] + (((n_vars, -r[1]),) if r[1] != 0 else ()), eq_int))
    full_rr = exact_qq_rref_and_nullspace(aug_eq, n_vars + 1, compute_nullspace=False)
    eq_rank = int(full_rr["rank"])  # type: ignore[arg-type]
    dof = n_vars - eq_rank
    c_lp = [0.0] * n_vars
    reduce(lambda _u, wi: c_lp.__setitem__(wi, -1.0), w_idx, None)
    st, x_sol, obj, res = solve_polytope_lp_robust(eq_rows, ub_rows, n_vars, c_lp, [0.0] * n_vars, [1.0] * n_vars)
    if st == "INFEASIBLE":
        aux_ub = tuple(map(lambda r: (r[0] + [(n_vars, -1.0)], r[1]), ub_rows))
        st_a, _, obj_a, res_a = solve_polytope_lp_robust(eq_rows, aux_ub, n_vars + 1, [0.0] * n_vars + [1.0], [0.0] * (n_vars + 1), [1.0] * n_vars + [1e9])
        lr = tuple(map(lambda v: -float(v), res_a.eqlin.marginals)) if (res_a is not None and res_a.eqlin is not None and res_a.eqlin.marginals is not None) else ()  # type: ignore[attr-defined]
        mr = tuple(map(lambda v: -float(v), res_a.ineqlin.marginals)) if (res_a is not None and res_a.ineqlin is not None and res_a.ineqlin.marginals is not None) else ()  # type: ignore[attr-defined]
        eq_f = tuple(map(lambda r: (dict(map(lambda kv: (kv[0], Fraction(kv[1])), r[0])), Fraction(r[1])), eq_int))
        ub_f = tuple(map(lambda r: (dict(map(lambda kv: (kv[0], Fraction(kv[1])), r[0])), Fraction(r[1])), ub_int))
        f_ok, f_gp = exact_frac_farkas_verify(eq_f, ub_f, n_vars, [0.0] * n_vars, [1.0] * n_vars, lr, mr)
        if not f_ok:
            f_ok, f_gp = exact_frac_farkas_verify(eq_f, ub_f, n_vars, [0.0] * n_vars, [1.0] * n_vars, tuple(map(lambda v: -v, lr)), tuple(map(lambda v: max(0.0, -v), mr)))
        return {
            "a_val": a_val, "c_val": c_val, "horizon_l": horizon_l, "n_vars": n_vars,
            "n_eq": len(eq_rows), "n_ub": len(ub_rows), "eq_rank": eq_rank, "dof": dof,
            "lp_status": "INFEASIBLE", "has_pos_cocircuit": f_ok, "exact_farkas_valid": f_ok,
            "farkas_gap": f_gp, "derived_ineqs": (), "phantom_core_vars": (), "backend": full_rr["backend"],
            "aux_obj": round(float(obj_a), 6) if st_a == "OPTIMAL" else None,
        }
    if st != "OPTIMAL" or x_sol is None:
        return {
            "a_val": a_val, "c_val": c_val, "horizon_l": horizon_l, "n_vars": n_vars,
            "n_eq": len(eq_rows), "n_ub": len(ub_rows), "eq_rank": eq_rank, "dof": dof,
            "lp_status": st, "has_pos_cocircuit": False, "exact_farkas_valid": False,
            "farkas_gap": "", "derived_ineqs": (), "phantom_core_vars": (), "backend": full_rr["backend"],
        }
    n_zero = sum(map(lambda v: int(v < 1e-7), x_sol))
    n_one = sum(map(lambda v: int(v > 1.0 - 1e-7), x_sol))
    frac_idx = tuple(filter(lambda i: 1e-6 < x_sol[i] < 1.0 - 1e-6, range(n_vars)))
    frac_x0 = tuple(filter(lambda i: i in x0_set, frac_idx))
    frac_w = tuple(filter(lambda i: i in w_set, frac_idx))
    frac_carry = tuple(filter(lambda i: "_k_" in names[i], frac_idx))
    tight_ub_idx = tuple(filter(lambda j: abs(sum(map(lambda kv: kv[1] * x_sol[kv[0]], ub_int[j][0])) - ub_int[j][1]) < 1e-6, range(len(ub_int))))
    tight_ballot = sum(map(lambda j: int(bool(ub_int[j][0]) and all(map(lambda kv: kv[0] in w_set and kv[1] < 0, ub_int[j][0]))), tight_ub_idx))
    step_of = tuple(map(_var_step_of, names))
    core_vars = tuple(sorted(frozenset(filter(lambda i: step_of[i] <= max_core_steps, range(n_vars)))))
    core_v_map = dict(map(lambda iv: (iv[1], iv[0]), enumerate(core_vars)))
    core_eq_raw = tuple(filter(lambda r: bool(r[0]) and all(map(lambda kv: kv[0] in core_v_map, r[0])), eq_int))[:90]
    core_eq_loc = tuple(map(lambda r: (tuple(map(lambda kv: (core_v_map[kv[0]], kv[1]), r[0])), r[1]), core_eq_raw))
    core_ub_raw = tuple(filter(lambda j: bool(ub_int[j][0]) and all(map(lambda kv: kv[0] in core_v_map, ub_int[j][0])), tight_ub_idx))[:60]
    core_ub_loc = tuple(map(lambda j: (tuple(map(lambda kv: (core_v_map[kv[0]], kv[1]), ub_int[j][0])), ub_int[j][1]), core_ub_raw))
    derived, core_stats = _derive_active_cocircuit_ineqs(core_eq_loc, core_ub_loc, core_vars, len(core_vars), max_derived=8)
    defect = max(map(lambda v: min(v, 1.0 - v), x_sol), default=0.0)
    p_core = tuple(sorted(frozenset(frac_x0 + frac_w[:8] + frac_carry[:8])))
    return {
        "a_val": a_val, "c_val": c_val, "horizon_l": horizon_l, "n_vars": n_vars,
        "n_eq": len(eq_rows), "n_ub": len(ub_rows), "eq_rank": eq_rank, "dof": dof,
        "lp_status": "PhantomFeasible" if defect > 1e-4 else "IntegerFeasible",
        "lp_w_sum": round(-obj, 6), "lp_boolean_defect": round(defect, 6),
        "n_zero_wires": n_zero, "n_one_wires": n_one,
        "n_frac_wires": len(frac_idx), "frac_wire_ratio": round(float(len(frac_idx)) / float(max(1, n_vars)), 6),
        "frac_x0_count": len(frac_x0), "frac_w_count": len(frac_w), "frac_carry_count": len(frac_carry),
        "tight_ub_count": len(tight_ub_idx), "tight_ballot_count": tight_ballot,
        "has_pos_cocircuit": False, "exact_farkas_valid": False,
        "core_stats": core_stats, "derived_ineqs": derived, "phantom_core_vars": p_core,
        "backend": full_rr["backend"],
    }


# APAF Bioinformatics | oriented_matroid_ops.py | Approved | 2026-12-22
