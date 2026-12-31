"""Zero-loop OOP probe for SB #761: h_min=2 (110)^M glide-epoch Wu-floor,
exact Christoffel minimax carry supremum, and Regime-II-free midpoint bi-radix lock.

Closure posture: collatz_conjecture_closed = False, wall3_q1_closed = False.
Python 3.9.6-safe, zero imperative loops, zero comprehensions, zero Analyzer names.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import combinations, product
import math
from typing import Dict, Sequence, Tuple

__all__ = (
    "H2GlideBiRadixConfig",
    "H2GlideChristoffelBiRadixProbe",
)


@dataclass(frozen=True)
class H2GlideBiRadixConfig:
    """Configuration for `H2GlideChristoffelBiRadixProbe`."""

    exhaust_bits: int = 11
    max_witness_m: int = 3
    max_s: int = 12
    include_485: bool = True
    max_midpoint_m: int = 40


def _shortcut_step(x: int, c_val: int = 1) -> int:
    return (3 * x + c_val) // 2 if (x & 1) else x // 2


def _shortcut_word(x0: int, length: int, c_val: int = 1) -> Tuple[bool, ...]:
    def step(acc: Tuple[int, Tuple[bool, ...]], _: int) -> Tuple[int, Tuple[bool, ...]]:
        x_cur, bits = acc
        return (_shortcut_step(x_cur, c_val), bits + (bool(x_cur & 1),))

    return reduce(step, range(length), (x0, ()))[1]


def _alt_run_count(word: Sequence[bool]) -> int:
    length = len(word)
    if length == 0:
        return 0
    return 1 + sum(map(lambda t: 1 if word[t + 1] != word[t] else 0, range(length - 1)))


def _super_block_count(word: Sequence[bool]) -> int:
    length = len(word)
    if length == 0:
        return 0
    return 1 + sum(map(lambda t: 1 if word[t + 2] != word[t] else 0, range(max(0, length - 2))))


def _asc_run_count(word: Sequence[bool]) -> int:
    length = len(word)
    return sum(
        map(
            lambda t: 1 if (word[t] and word[t + 1] and (t == 0 or not word[t - 1])) else 0,
            range(max(0, length - 1)),
        )
    )


def _is_11_start(word: Sequence[bool], idx: int) -> bool:
    return bool(word[idx] and word[idx + 1] and (idx == 0 or not word[idx - 1]))


def _is_prev_isolated_110(word: Sequence[bool], idx: int) -> bool:
    return bool(
        idx >= 3
        and (idx == 3 or not word[idx - 4])
        and word[idx - 3]
        and word[idx - 2]
        and (not word[idx - 1])
    )


def _block_carry(word: Sequence[bool]) -> int:
    def step(acc: Tuple[int, int], bit: bool) -> Tuple[int, int]:
        c_prev, o_prev = acc
        return (2 * c_prev + (pow(3, o_prev) if bit else 0), o_prev + (1 if bit else 0))

    return reduce(step, reversed(tuple(word)), (0, 0))[0]


def _word_rot(word: Tuple[bool, ...], shift: int) -> Tuple[bool, ...]:
    s_mod = shift % len(word)
    return word[s_mod:] + word[:s_mod]


def _floor_alpha_rhs(s_len: int, m_ones: int) -> int:
    return pow(3, m_ones) + sum(
        map(
            lambda k: pow(3, k) * (1 << (s_len - 1 - (pow(3, k).bit_length() - 1))),
            range(1, m_ones),
        )
    )


def _christoffel_s_vec(s_len: int, m_ones: int) -> Tuple[int, ...]:
    return tuple(map(lambda j: (j * s_len) // m_ones, range(m_ones)))


def _c_from_s_vec(m_ones: int, s_vec: Tuple[int, ...]) -> int:
    return sum(map(lambda j: pow(3, m_ones - 1 - j) * (1 << s_vec[j]), range(m_ones)))


def _c_min_christoffel(s_len: int, m_ones: int) -> int:
    s0 = _christoffel_s_vec(s_len, m_ones)
    a0 = tuple(map(lambda j: (s_len if j + 1 == m_ones else s0[j + 1]) - s0[j], range(m_ones)))
    denom = (1 << s_len) - pow(3, m_ones)
    c0 = _c_from_s_vec(m_ones, s0)
    all_c = reduce(lambda acc, ar: acc + ((3 * acc[-1] + denom) >> ar,), a0[:-1], (c0,))
    return min(all_c)


def _dual_window(s_len: int, m_ones: int, c_val: int = 1) -> Tuple[int, int, int]:
    denom = (1 << s_len) - pow(3, m_ones)
    c_lo = c_val * (pow(3, m_ones) - (1 << m_ones))
    c_hi = c_val * _c_min_christoffel(s_len, m_ones)
    return denom, (c_lo + denom - 1) // denom, c_hi // denom


class H2GlideChristoffelBiRadixProbe:
    """Reusable zero-loop probe verifying SB #761 theorems and numerical controls."""

    def __init__(self, config: H2GlideBiRadixConfig = H2GlideBiRadixConfig()) -> None:
        self.config = config

    @staticmethod
    def h2_glide_asc_count(word: Sequence[bool]) -> int:
        """Count `11`-starts not immediately preceded by an isolated `110` block."""
        length = len(word)
        return sum(
            map(
                lambda t: 1
                if (_is_11_start(word, t) and not _is_prev_isolated_110(word, t))
                else 0,
                range(max(0, length - 1)),
            )
        )

    @staticmethod
    def christoffel_carry_rhs(s_len: int, m_ones: int) -> int:
        """Exact all-`(S, m)` minimax Christoffel carry supremum RHS."""
        return sum(
            map(
                lambda n: pow(3, m_ones - 1 - n) * (1 << ((n * s_len) // m_ones)),
                range(m_ones),
            )
        )

    def audit_h2_domination_and_witnesses(
        self,
        exhaust_bits: int = 11,
        max_m: int = 3,
    ) -> Dict[str, object]:
        """Verify domination chain, epoch decomposition, `111`-free witness, and `Foil 1a`."""
        def word_from_mask(mask: int) -> Tuple[bool, ...]:
            return tuple(map(lambda i: bool((mask >> i) & 1), range(exhaust_bits)))

        def check_word(word: Tuple[bool, ...]) -> Tuple[bool, bool]:
            h2 = self.h2_glide_asc_count(word)
            asc = _asc_run_count(word)
            sup = _super_block_count(word)
            alt = _alt_run_count(word)
            dom_ok = h2 <= asc <= sup <= 2 * alt
            starts_11 = tuple(
                filter(lambda t: _is_11_start(word, t), range(max(0, exhaust_bits - 1)))
            )
            epochs = tuple(
                filter(lambda t: not _is_prev_isolated_110(word, t), starts_11)
            )
            bounds = epochs + (exhaust_bits,)

            def seg_ok(idx: int) -> bool:
                lo_t, hi_t = bounds[idx], bounds[idx + 1]
                sub_11 = tuple(filter(lambda t: lo_t <= t < hi_t, starts_11))
                return all(map(lambda j: sub_11[j] == sub_11[0] + 3 * j, range(len(sub_11))))

            return (dom_ok, all(map(seg_ok, range(len(epochs)))))

        word_checks = tuple(map(lambda mask: check_word(word_from_mask(mask)), range(1 << exhaust_bits)))
        dom_viols = sum(map(lambda pair: 0 if pair[0] else 1, word_checks))
        decomp_viols = sum(map(lambda pair: 0 if pair[1] else 1, word_checks))

        def eval_witness(m_param: int) -> Dict[str, object]:
            mod32 = pow(32, m_param)
            inv = pow(23 * pow(9, 11 * m_param), -1, mod32)
            q_tilde = (61 * inv) % mod32
            q_val = mod32 if q_tilde == 0 else q_tilde
            x0 = 2 * pow(8, 11 * m_param) * q_val - 5
            s_len = 38 * m_param
            actual = _shortcut_word(x0, s_len, 1)
            expected = ((True, True, False) * (11 * m_param)) + (
                (True, False, True, False, False) * m_param
            )

            def accum_ones(acc: Tuple[int, Tuple[int, ...]], bit: bool) -> Tuple[int, Tuple[int, ...]]:
                nxt = acc[0] + (1 if bit else 0)
                return (nxt, acc[1] + (nxt,))

            ones_hist = reduce(accum_ones, actual, (0, ()))[1]
            strict_ballot = all(map(lambda t: (1 << t) < pow(3, ones_hist[t - 1]), range(1, s_len + 1)))
            bit_str = "".join(map(lambda b: "1" if b else "0", actual))
            u_max = max(map(len, bit_str.split("0")))
            alt_cnt = _alt_run_count(actual)
            sup_cnt = _super_block_count(actual)
            asc_cnt = _asc_run_count(actual)
            h2_cnt = self.h2_glide_asc_count(actual)
            row_ok = (
                x0 % 2 == 1
                and actual == expected
                and strict_ballot
                and u_max == 2
                and alt_cnt == 26 * m_param
                and sup_cnt == 24 * m_param - 1
                and asc_cnt == 11 * m_param
                and h2_cnt == 1
            )
            return {
                "M": m_param,
                "L": s_len,
                "word_matches": actual == expected,
                "strict_ballot": strict_ballot,
                "u_max": u_max,
                "altRunCount": alt_cnt,
                "superBlockCount": sup_cnt,
                "ascRunCount": asc_cnt,
                "h2GlideAscCount": h2_cnt,
                "ok": row_ok,
            }

        witness_rows = tuple(map(eval_witness, range(1, max_m + 1)))
        wit_viols = sum(map(lambda r: 0 if r["ok"] else 1, witness_rows))

        foil_len = 36
        foil_word = _shortcut_word(5, foil_len, -1)
        foil_is_110 = foil_word == ((True, True, False) * (foil_len // 3))
        foil_h2 = self.h2_glide_asc_count(foil_word)
        foil_asc = _asc_run_count(foil_word)
        foil_ok = foil_is_110 and foil_h2 == 1 and foil_asc == (foil_len // 3)
        foil_viols = 0 if foil_ok else 1

        return {
            "exhaust_bits": exhaust_bits,
            "words_checked": 1 << exhaust_bits,
            "dom_viols": dom_viols,
            "decomp_viols": decomp_viols,
            "witness_rows": list(witness_rows),
            "foil1a_neg1_at_5": {
                "L": foil_len,
                "is_110_periodic": foil_is_110,
                "h2GlideAscCount": foil_h2,
                "ascRunCount": foil_asc,
                "ok": foil_ok,
            },
            "exact_viols": dom_viols + decomp_viols + wit_viols + foil_viols,
        }

    def audit_christoffel_supremum_vs_sb751(self, max_s: int = 12) -> Dict[str, object]:
        """Verify exact minimax carry supremum vs SB #751, Beatty iff, and `S > 2m` bound."""
        pairs = tuple(
            filter(
                lambda sm: (1 << sm[0]) > pow(3, sm[1]),
                product(range(3, max_s + 1), range(2, max_s)),
            )
        )

        def eval_pair(sm: Tuple[int, int]) -> Dict[str, object]:
            s_len, m_ones = sm
            denom = (1 << s_len) - pow(3, m_ones)

            def word_of_tail(tail: Tuple[int, ...]) -> Tuple[bool, ...]:
                pset = frozenset((0,) + tail)
                return tuple(map(lambda j: j in pset, range(s_len)))

            all_words = tuple(map(word_of_tail, combinations(range(1, s_len), m_ones - 1)))
            max_rotmin = max(
                map(lambda w: min(map(lambda r: _block_carry(_word_rot(w, r)), range(s_len))), all_words)
            )
            chr_rhs = self.christoffel_carry_rhs(s_len, m_ones)
            sb751_rhs = _floor_alpha_rhs(s_len, m_ones)
            beatty_eq = all(
                map(
                    lambda n: ((n * s_len) // m_ones) + (pow(3, m_ones - n).bit_length() - 1)
                    == s_len - 1,
                    range(1, m_ones),
                )
            )
            eq_holds = 3 * chr_rhs == sb751_rhs
            s_gt_2m = s_len > 2 * m_ones
            s_gt_2m_ok = (not s_gt_2m) or (chr_rhs < denom)
            row_ok = (
                max_rotmin == chr_rhs
                and 3 * chr_rhs <= sb751_rhs
                and eq_holds == beatty_eq
                and s_gt_2m_ok
            )
            return {
                "S": s_len,
                "m": m_ones,
                "D": denom,
                "max_rotmin": max_rotmin,
                "christoffel_rhs": chr_rhs,
                "sb751_rhs_div3": sb751_rhs // 3,
                "strictly_beats_sb751": 3 * chr_rhs < sb751_rhs,
                "beatty_eq": beatty_eq,
                "s_gt_2m_lt_denom": s_gt_2m_ok,
                "ok": row_ok,
            }

        rows = tuple(map(eval_pair, pairs))
        viols = sum(map(lambda r: 0 if r["ok"] else 1, rows))
        strict_beats = sum(map(lambda r: 1 if r["strictly_beats_sb751"] else 0, rows))
        return {
            "max_s": max_s,
            "slices_checked": len(rows),
            "strict_beats_sb751": strict_beats,
            "exact_viols": viols,
            "rows": list(rows),
        }

    def audit_dual_steiner_christoffel_pincer(
        self,
        include_485: bool = True,
        max_midpoint_m: int = 40,
    ) -> Dict[str, object]:
        """Run exact Dual Steiner-Christoffel pincer, halving excess, foils, and midpoint lock."""
        base_slices = ((5, 3), (8, 5), (13, 8), (18, 11), (21, 13), (29, 18), (46, 29), (65, 41))
        ext_slices = ((149, 94), (317, 200), (485, 306))
        slices = base_slices + (ext_slices if include_485 else ())

        def trace_candidate(x0: int, s_len: int, m_ones: int, c_val: int) -> Tuple[int, int, bool]:
            def step_fn(st: Tuple[int, int, bool, bool, int], k_idx: int) -> Tuple[int, int, bool, bool, int]:
                xk, sk, alive, hit, k_max = st
                if not alive:
                    return st
                val = 3 * xk + c_val
                ak = (val & -val).bit_length() - 1
                xk1 = val >> ak
                sk1 = sk + ak
                k1 = k_idx + 1
                if k1 == m_ones:
                    is_cyc = xk1 == x0 and sk1 == s_len
                    return (xk1, sk1, False, is_cyc, m_ones if is_cyc else k_max)
                ok_pincer = (
                    xk1 > x0
                    and sk1 < s_len
                    and ((x0 << (s_len - sk1)) > pow(3, m_ones - k1) * xk1)
                )
                return (xk1, sk1, ok_pincer, False, k1 if ok_pincer else k_max)

            final_st = reduce(step_fn, range(m_ones), (x0, 0, True, False, 0))
            return (final_st[4], x0, final_st[3])

        def min_sm_excess(x0: int, m_ones: int) -> int:
            def step_sm(st: Tuple[int, int], _: int) -> Tuple[int, int]:
                xk, sk = st
                if xk == 1:
                    return (1, sk + 2)
                val = 3 * xk + 1
                ak = (val & -val).bit_length() - 1
                return (val >> ak, sk + ak)

            return reduce(step_sm, range(m_ones), (x0, 0))[1]

        def eval_slice(s_len: int, m_ones: int, c_val: int) -> Dict[str, object]:
            denom, x_lo, x_hi = _dual_window(s_len, m_ones, c_val)
            start = max(3 if c_val == 1 else 1, x_lo if (x_lo % 2 == 1) else x_lo + 1)
            cands = tuple(filter(lambda x: math.gcd(x, 6) == 1, range(start, x_hi + 1, 2)))
            if not cands:
                return {
                    "S": s_len,
                    "m": m_ones,
                    "c": c_val,
                    "D_bits": round(math.log2(denom), 2),
                    "x_lo": x_lo,
                    "x_hi": x_hi,
                    "n_cands": 0,
                    "max_k_pincer": 0,
                    "min_sm_minus_S": None,
                    "cycles": [],
                }
            traces = tuple(map(lambda x0: trace_candidate(x0, s_len, m_ones, c_val), cands))
            max_k = max(map(lambda t: t[0], traces))
            cycles = list(map(lambda t: t[1], filter(lambda t: t[2], traces)))
            min_exc = (
                min(map(lambda x0: min_sm_excess(x0, m_ones), cands)) - s_len
                if c_val == 1
                else None
            )
            return {
                "S": s_len,
                "m": m_ones,
                "c": c_val,
                "D_bits": round(math.log2(denom), 2),
                "x_lo": x_lo,
                "x_hi": x_hi,
                "n_cands": len(cands),
                "max_k_pincer": max_k,
                "min_sm_minus_S": min_exc,
                "cycles": cycles,
            }

        c1_rows = tuple(map(lambda sm: eval_slice(sm[0], sm[1], 1), slices))
        foil_5 = eval_slice(5, 3, 5)
        foil_13 = eval_slice(8, 5, 13)
        c1_viols = sum(map(lambda r: 0 if r["cycles"] == [] else 1, c1_rows))
        foil_ok = (
            foil_5["cycles"] == [19, 23]
            and foil_13["cycles"] == [211, 227, 251, 259, 283, 287, 319]
        )

        midpoint_pairs = tuple(
            filter(
                lambda sm: (1 << sm[0]) > pow(3, sm[1]),
                product(range(3, 2 * max_midpoint_m + 1), range(2, max_midpoint_m + 1)),
            )
        )
        midpoint_valid = tuple(filter(lambda sm: sm[0] <= 2 * sm[1], midpoint_pairs))
        midpoint_viols = sum(
            map(
                lambda sm: 0
                if (
                    pow(9, sm[1] // 2) * (1 << sm[0])
                    < 2 * pow(8, sm[1] // 2) * (1 << (sm[1] // 2)) * pow(3, sm[1])
                )
                else 1,
                midpoint_valid,
            )
        )

        return {
            "c1_rows": list(c1_rows),
            "foil_3x_plus_5": foil_5,
            "foil_3x_plus_13": foil_13,
            "foil_ok": foil_ok,
            "midpoint_pairs_checked": len(midpoint_valid),
            "midpoint_viols": midpoint_viols,
            "exact_viols": c1_viols + (0 if foil_ok else 1) + midpoint_viols,
        }

    def run_all(
        self,
        exhaust_bits: int | None = None,
        max_s: int | None = None,
        include_485: bool | None = None,
    ) -> Dict[str, object]:
        """Run all three SB #761 numerical verification suites."""
        bits = self.config.exhaust_bits if exhaust_bits is None else exhaust_bits
        s_cap = self.config.max_s if max_s is None else max_s
        inc_485 = self.config.include_485 if include_485 is None else include_485
        a1 = self.audit_h2_domination_and_witnesses(
            exhaust_bits=bits,
            max_m=self.config.max_witness_m,
        )
        a2 = self.audit_christoffel_supremum_vs_sb751(max_s=s_cap)
        a3 = self.audit_dual_steiner_christoffel_pincer(
            include_485=inc_485,
            max_midpoint_m=self.config.max_midpoint_m,
        )
        total_viols = int(a1["exact_viols"]) + int(a2["exact_viols"]) + int(a3["exact_viols"])  # type: ignore[arg-type]
        return {
            "audit1_h2_domination_and_witnesses": a1,
            "audit2_christoffel_supremum_vs_sb751": a2,
            "audit3_dual_steiner_christoffel_pincer": a3,
            "exact_viols": total_viols,
            "collatz_conjecture_closed": False,
            "wall3_q1_closed": False,
        }


# APAF Bioinformatics | h2_glide_christoffel_biradix_probe.py | Approved | 2026-12-30
