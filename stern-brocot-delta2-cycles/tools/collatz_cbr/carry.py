"""Layer 1: Functional, OOP carry-ripple filtration and phase-diagram analyser."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, islice, takewhile
from typing import Dict, List, Optional, Tuple

from .core import (
    CarryRippleMap,
    ballot_cone_depth,
    carry_free_step,
    foil_truncated_carry_step,
    room0_depth,
    shortcut_step,
    truncated_carry_step,
)


def _first_item(iterable, default=None):
    return next(iter(iterable), default)


def _merge_max_pair(best: Tuple[int, int], cand: Tuple[int, int]) -> Tuple[int, int]:
    return cand if cand[0] > best[0] else best


@dataclass(frozen=True)
class CarryFiltrationAnalyzer:
    """Immutable OOP Layer 1 carry-ripple filtration and phase-diagram analyser."""

    map_name: str = "3x+1"

    def extract_t2_local_rule(self) -> Dict[str, object]:
        """Extract exact 4-bit interior transition table `y_k = f(x_{k+1}, x_k, x_{k-1}, x_{k-2})` for `T_2`."""

        def _row(idx: int) -> Dict[str, object]:
            b_p1 = (idx >> 3) & 1
            b_0 = (idx >> 2) & 1
            b_m1 = (idx >> 1) & 1
            b_m2 = idx & 1
            x = 1 | (b_m2 << 2) | (b_m1 << 3) | (b_0 << 4) | (b_p1 << 5) | (1 << 8)
            y = foil_truncated_carry_step(x, 2, map_name=self.map_name)
            return {
                "bits": f"{b_p1}{b_0}{b_m1}{b_m2}",
                "x_p1": b_p1,
                "x_0": b_0,
                "x_m1": b_m1,
                "x_m2": b_m2,
                "y_k": (y >> 4) & 1,
            }

        formula = (
            "y_k = x_{k+1} XOR (x_k & NOT x_{k-1}) XOR (NOT x_k & x_{k-1} & x_{k-2})"
            if self.map_name in ("3x+1", "3x-1")
            else "5x+1 depends on x_{k+1}..x_{k-3}"
        )
        return {"map_name": self.map_name, "formula": formula, "truth_table": list(map(_row, range(16)))}

    def scan_filtration(self, bits: int, max_r: int = 8) -> Dict[str, object]:
        """Scan all odd integers in Room 0 `[2^B + 1, 2^(B+1) - 1]` across carry depths `r = 0..max_r, inf`."""
        if bits < 2 or bits > 16:
            raise ValueError("bits should be between 2 and 16 for interactive scans")
        if max_r < 0:
            raise ValueError("max_r must be non-negative")

        lo = (1 << bits) + 1
        hi = 1 << (bits + 1)
        odd_inputs = tuple(range(lo, hi, 2))
        horizon_b = bits
        horizon_2b = 2 * bits
        horizon_4b = 4 * bits
        levels: Tuple[Optional[int], ...] = tuple(range(0, max_r + 1)) + (None,)

        def _scan_level(r_val: Optional[int]) -> Dict[str, object]:
            def _eval_x(x0: int) -> Tuple[int, int, int]:
                d_val = room0_depth(x0, max_steps=horizon_4b, r=r_val, map_name=self.map_name)
                cd_val = ballot_cone_depth(x0, max_steps=horizon_b, r=r_val, map_name=self.map_name)
                return x0, d_val, cd_val

            stats = tuple(map(_eval_x, odd_inputs))
            surv_b = sum(map(lambda s: 1 if s[1] >= horizon_b else 0, stats))
            surv_2b = sum(map(lambda s: 1 if s[1] >= horizon_2b else 0, stats))
            surv_4b = sum(map(lambda s: 1 if s[1] >= horizon_4b else 0, stats))
            cone_b = sum(map(lambda s: 1 if s[2] >= horizon_b else 0, stats))
            sum_depth = sum(map(lambda s: s[1], stats))
            max_step, max_wit = reduce(_merge_max_pair, map(lambda s: (s[1], s[0]), stats), (0, odd_inputs[0]))
            return {
                "r": r_val,
                "label": "inf" if r_val is None else str(r_val),
                "surv_B": surv_b,
                "surv_2B": surv_2b,
                "surv_4B": surv_4b,
                "cone_B": cone_b,
                "max_depth": max_step,
                "max_witness": max_wit,
                "mean_depth": round(sum_depth / len(odd_inputs), 4),
            }

        raw_rows = tuple(map(_scan_level, levels))
        inf_surv_b = int(raw_rows[-1]["surv_B"])
        rows = list(
            map(
                lambda row: dict(
                    row,
                    share_of_inf_B=round(int(row["surv_B"]) / inf_surv_b, 4) if inf_surv_b > 0 else 1.0,
                ),
                raw_rows,
            )
        )
        crit_hit = _first_item(
            filter(lambda row: row["r"] is not None and int(row["r"]) >= 1 and int(row["surv_B"]) > 1, rows)
        )
        critical_r = None if crit_hit is None else int(crit_hit["r"])
        cf_max = max(map(carry_free_step, range(1, hi)))
        exact_max = max(map(shortcut_step, range(1, hi)))
        truncated_check = all(
            map(lambda x: truncated_carry_step(x, bits + 3) == shortcut_step(x), odd_inputs[:32])
        )
        return {
            "bits": bits,
            "room_range": [lo, hi - 1],
            "odd_count": len(odd_inputs),
            "horizons": {"B": horizon_b, "2B": horizon_2b, "4B": horizon_4b},
            "critical_r": critical_r,
            "carry_free_max_output": cf_max,
            "exact_max_output": exact_max,
            "truncated_convergence_checked": truncated_check,
            "rows": rows,
        }

    def scan_phase_diagram(
        self,
        bits: int = 14,
        max_r: int = 6,
        max_steps: int = 2000,
    ) -> Dict[str, object]:
        """Scan full orbit fate (cycles, drop times, bit-length gain) across `r = 0..max_r, inf`."""
        if bits < 2 or bits > 16:
            raise ValueError("bits should be between 2 and 16 for carry-phase scans")
        if max_r < 0:
            raise ValueError("max_r must be non-negative")
        if max_steps < 10:
            raise ValueError("max_steps must be >= 10")

        limit = 1 << bits
        ceiling = 1 << (bits + 12)
        odd_inputs = tuple(range(1, limit, 2))
        levels: Tuple[Optional[int], ...] = tuple(range(0, max_r + 1)) + (None,)

        def _scan_level(r_val: Optional[int]) -> Dict[str, object]:
            step_op = CarryRippleMap(map_name=self.map_name, max_ripples=r_val).step

            def _trace_seed(
                acc: Tuple[Dict[int, Tuple[str, int, int]], Dict[int, Dict[str, object]], int, int, int, int, int, int],
                x0: int,
            ):
                cache, cycles_by_min, extinct, unresolved, max_drop, max_drop_w, max_gain, max_gain_w = acc
                x0_bits = x0.bit_length()
                init_dropped = x0 < 3

                def _walk_step(state, t_idx: int):
                    cur, seen, path, dropped, drop_step, local_max, done, kind, cmin, tmax = state
                    if done:
                        return state
                    if cur in (0, 1):
                        return cur, seen, path, dropped, drop_step, local_max, True, "trivial", cur, cur
                    if cur >= ceiling:
                        return cur, seen, path, dropped, drop_step, local_max, True, "unresolved", -1, cur
                    if cur in cache and (dropped or init_dropped):
                        fk, fc, tm = cache[cur]
                        return cur, seen, path, dropped, drop_step, local_max, True, fk, fc, tm
                    if cur in seen:
                        cyc = path[seen[cur]:]
                        c_min = min(cyc)
                        c_max = max(cyc)
                        fk = "trivial" if c_min <= 1 else "nontrivial"
                        return cur, seen, path, dropped, drop_step, local_max, True, fk, c_min, c_max
                    seen[cur] = t_idx
                    path.append(cur)
                    nxt = step_op(cur)
                    n_max = nxt if nxt > local_max else local_max
                    n_drop = dropped
                    n_dstep = drop_step
                    if not dropped and nxt < x0:
                        n_drop = True
                        n_dstep = t_idx + 1
                    return nxt, seen, path, n_drop, n_dstep, n_max, False, "unresolved", -1, n_max

                init_w = (x0, {}, [], init_dropped, 0, x0, False, "unresolved", -1, x0)
                walk_stream = islice(accumulate(range(max_steps), _walk_step, initial=init_w), 1, None)
                final_w = _first_item(
                    filter(lambda st: st[6], walk_stream),
                    None,
                )
                if final_w is None:
                    final_w = reduce(lambda st, t: st if st[6] else _walk_step(st, t), range(max_steps), init_w)

                cur, seen, path, dropped, drop_step, local_max, done, fate_kind, fate_cmin, tail_max = final_w
                if done and cur in seen:
                    cyc = path[seen[cur]:]
                    c_min = min(cyc)
                    c_max = max(cyc)
                    min_pos = cyc.index(c_min)
                    rotated = cyc[min_pos:] + cyc[:min_pos]
                    if c_min > 1 and c_min not in cycles_by_min:
                        cycles_by_min[c_min] = {
                            "min_val": c_min,
                            "length": len(rotated),
                            "max_val": c_max,
                            "preview": rotated[:10],
                        }
                    _ = tuple(map(lambda node: cache.__setitem__(node, (fate_kind, c_min, c_max)), rotated))

                overall_max = local_max if local_max >= tail_max else tail_max
                bit_gain = overall_max.bit_length() - x0_bits
                n_max_gain, n_max_gain_w = (bit_gain, x0) if bit_gain > max_gain else (max_gain, max_gain_w)
                if dropped and x0 >= 3 and drop_step > max_drop:
                    n_max_drop, n_max_drop_w = drop_step, x0
                else:
                    n_max_drop, n_max_drop_w = max_drop, max_drop_w

                if fate_kind in ("trivial", "nontrivial"):
                    def _fill_cache(run_max: int, node: int) -> int:
                        nxt_max = node if node > run_max else run_max
                        if node not in cache:
                            cache[node] = (fate_kind, fate_cmin, nxt_max)
                        return nxt_max

                    reduce(_fill_cache, reversed(path), tail_max)
                    n_extinct = extinct + (1 if fate_kind == "trivial" else 0)
                    n_unres = unresolved
                else:
                    n_extinct = extinct
                    n_unres = unresolved + 1

                return cache, cycles_by_min, n_extinct, n_unres, n_max_drop, n_max_drop_w, n_max_gain, n_max_gain_w

            init_acc: Tuple[Dict[int, Tuple[str, int, int]], Dict[int, Dict[str, object]], int, int, int, int, int, int] = (
                {},
                {},
                0,
                0,
                0,
                1,
                0,
                1,
            )
            _, cycles_by_min, extinct_c, unres_c, max_drop, max_drop_w, max_gain, max_gain_w = reduce(
                _trace_seed,
                odd_inputs,
                init_acc,
            )
            cyc_list = sorted(cycles_by_min.values(), key=lambda c: int(c["min_val"]))
            return {
                "r": r_val,
                "label": "inf" if r_val is None else str(r_val),
                "extinct_to_zero_or_one": extinct_c,
                "nontrivial_cycle_count": len(cyc_list),
                "nontrivial_cycles": cyc_list,
                "unresolved_or_growing": unres_c,
                "max_drop_steps": max_drop,
                "max_drop_witness": max_drop_w,
                "max_bit_gain": max_gain,
                "max_bit_gain_witness": max_gain_w,
            }

        rows = list(map(_scan_level, levels))
        first_nt_row = _first_item(
            filter(
                lambda row: row["r"] is not None
                and (int(row["nontrivial_cycle_count"]) > 0 or int(row["unresolved_or_growing"]) > 0),
                rows,
            )
        )
        first_nt_r = None if first_nt_row is None else int(first_nt_row["r"])
        return {
            "bits": bits,
            "map_name": self.map_name,
            "odd_range": [1, limit - 1],
            "odd_count": len(odd_inputs),
            "max_steps": max_steps,
            "first_nontrivial_cycle_r": first_nt_r,
            "t2_local_rule": self.extract_t2_local_rule(),
            "rows": rows,
        }


def scan_carry_filtration(bits: int, max_r: int = 8) -> Dict[str, object]:
    """Scan all odd integers in Room 0 `[2^B + 1, 2^(B+1) - 1]` across carry depths `r = 0..max_r, inf`."""
    return CarryFiltrationAnalyzer("3x+1").scan_filtration(bits=bits, max_r=max_r)


def extract_t2_local_rule(map_name: str = "3x+1") -> Dict[str, object]:
    """Extract the exact 4-bit interior transition table for `T_2`."""
    return CarryFiltrationAnalyzer(map_name=map_name).extract_t2_local_rule()


def scan_carry_phase_diagram(
    bits: int = 14,
    max_r: int = 6,
    max_steps: int = 2000,
    map_name: str = "3x+1",
) -> Dict[str, object]:
    """Scan full orbit fate across carry depths `r = 0..max_r` and `T_inf`."""
    return CarryFiltrationAnalyzer(map_name=map_name).scan_phase_diagram(
        bits=bits,
        max_r=max_r,
        max_steps=max_steps,
    )


# APAF Bioinformatics | carry.py | Approved | 2026-12-19
