"""Three-pillar Wall 1 campaign: Kari base-6 CA, Collatz SRS natural/Arctic matrices, and base-6 Myhill-Nerode DFA.

Pillar 1 (`Base6CellularAutomatonEngine`):
  Certifies exact Kari radius-1 base-6 CA laws (`c in {+1, -1}`), exact carry-cascade lengths
  across all `8` maps (`3x+1`, `3x-1`, `3x+5`, `3x+13`, `3x+17`, `3x-23`, `3x+25`, `5x+1`),
  1-digit Derrida / Lyapunov damage-spreading fronts (LSB, interior, MSB) on champions,
  deep `B = 81..86` orbits, unexcised/excised `3x-1`, `3x+c`, and `5x+1` across `L in [6B, 21B]`,
  plus base-6 MSB-length transition probabilities and `2 x 3` space-time motif entropy.

Pillar 2 (`CollatzSrsMatrixInterpretationEngine`):
  Certifies exact Zantema-style base-2 (`3x+1`, `3x-1`, `3x+5`, `5x+1`) and Kari base-6
  (`3x+1`, `3x-1`) SRS simulations (`x in [2, 500]`, halting at `1`), then searches for
  exact `dim = 1` additive LP interpretations (with exact `Fraction` Farkas dual certificates
  when UNSAT) and bounded `dim = 2..srs_max_dim` natural & Arctic (max-plus) matrix
  interpretations (verified strictly in exact integer arithmetic, zero float trust) for both
  full termination and maximal relative rule removal.

Pillar 3 (`Base6MyhillNerodeDfaEngine`):
  Verifies binary MSB-first raw reflection isomorphism (`bit_flip + [1]`), confirms base-6
  MSB-first breaks `sc_6(Z_L^{(+1)}) == sc_6(Z_L^{(-1)})`, and computes exact bottom-up
  Myhill-Nerode minimal DFAs (`L = 6..dfa_max_l`) across `3x+1`, raw `3x-1`, excised `3x-1`,
  `3x+5`, `3x+13`, `3x+17`, `3x-23`, `3x+25`, `5x+1`, and matched-cardinality odd random controls.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, groupby, product
import math
import random
from typing import Dict, Optional, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree
from .base6_ca_srs_ops import (
    HAS_SCIPY,
    base6_ca_step_pm1,
    base6_carry_cascade_length,
    base6_width_for_bits,
    build_collatz_base2_srs,
    build_collatz_base6_srs,
    int_to_base6_lsb,
    int_to_base6_msb,
    minimize_fixed_length_dfa,
    solve_dim1_additive_lp_with_farkas,
    solve_nat_or_arctic_interpretation,
    verify_base6_ca_laws,
    verify_binary_msb_reflection_iso,
    verify_dfa_accepts_exact,
    verify_srs_simulation,
)
from .models import ShortcutMap
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    CANONICAL_CHAMPIONS_5,
    DEEP_PRIMITIVE_FOILS_4,
    NEG1_CYCLE_POLES,
    excised_aperiodic_leaves,
    mean_float,
)

BASE6_CA_SRS_MODE_CHOICES: Tuple[str, ...] = ("ca", "srs", "dfa", "all")

__all__ = (
    "BASE6_CA_SRS_MODE_CHOICES",
    "Base6CaSrsAnalyzer",
    "Base6CaSrsConfig",
    "Base6CellularAutomatonEngine",
    "Base6MyhillNerodeDfaEngine",
    "CollatzSrsMatrixInterpretationEngine",
)

_MAP_SPECS_8: Tuple[Tuple[str, int, int], ...] = (
    ("3x+1", 3, 1),
    ("3x-1", 3, -1),
    ("3x+5", 3, 5),
    ("3x+13", 3, 13),
    ("3x+17", 3, 17),
    ("3x-23", 3, -23),
    ("3x+25", 3, 25),
    ("5x+1", 5, 1),
)

_DEEP_SEEDS_BASE: Tuple[Tuple[str, int, int, int], ...] = (
    ("3x+1_champ", 3, 1, 234035706465282524027709439),
    ("3x-1_deep", 3, -1, DEEP_PRIMITIVE_FOILS_4[0][2]),
    ("3x-23_deep", 3, -23, DEEP_PRIMITIVE_FOILS_4[1][2]),
    ("3x+5_deep", 3, 5, DEEP_PRIMITIVE_FOILS_4[2][2]),
    ("3x+13_deep", 3, 13, DEEP_PRIMITIVE_FOILS_4[3][2]),
    ("5x+1_deep", 5, 1, 7 + (1 << 81) * 2),
)


@dataclass(frozen=True)
class Base6CaSrsConfig:
    """Configuration for the 3-pillar base-6 CA / SRS / Myhill-Nerode campaign."""

    mode: str = "all"
    dfa_max_l: int = 14
    srs_max_dim: int = 3
    ca_max_x: int = 500
    srs_max_x: int = 500
    seed: int = 42


def _orbit_states(a_val: int, c_val: int, x0: int, steps: int) -> Tuple[int, ...]:
    smap = ShortcutMap(a_val, c_val)

    def _step(acc: Tuple[int, ...], _i: int) -> Tuple[int, ...]:
        cur = acc[-1]
        if cur <= 0:
            return acc + (0,)
        return acc + (smap.step(cur),)

    return reduce(_step, range(steps), (x0,))


def _base6_digit_hamming(x: int, y: int) -> Tuple[int, int, int]:
    """Return `(diff_count, min_diff_idx, max_diff_idx)` on LSB-first base-6 digits."""
    lx = int_to_base6_lsb(max(0, x))
    ly = int_to_base6_lsb(max(0, y))
    width = max(len(lx), len(ly))
    px = lx + (0,) * (width - len(lx))
    py = ly + (0,) * (width - len(ly))
    diffs = tuple(filter(lambda k: px[k] != py[k], range(width)))
    if not diffs:
        return (0, -1, -1)
    return (len(diffs), diffs[0], diffs[-1])


def _perturb_digit_lsb(x: int, pos: int, delta: int = 1) -> int:
    digits = list(int_to_base6_lsb(max(1, x)))
    if pos >= len(digits):
        return x
    old = digits[pos]
    new_d = (old + delta) % 6
    if pos == len(digits) - 1 and new_d == 0:
        new_d = (old + 2) % 6 or 1
    if pos == 0 and new_d % 2 != old % 2:
        new_d = (old + 2) % 6
    digits[pos] = new_d
    return reduce(lambda acc, d: acc * 6 + d, reversed(digits), 0)


def _shannon_entropy_counts(counts: Sequence[int]) -> float:
    tot = float(sum(counts))
    if tot <= 0.0:
        return 0.0
    return -sum(map(lambda cnt: (cnt / tot) * math.log2(cnt / tot) if cnt > 0 else 0.0, counts))


def _trajectory_ca_stats(a_val: int, c_val: int, x0: int, steps: int = 60) -> Dict[str, object]:
    """Compute base-6 damage-spreading front, MSB-length transitions, and `2 x 3` motif entropy."""
    base_orb = _orbit_states(a_val, c_val, x0, steps)
    d0_digits = int_to_base6_lsb(max(1, x0))
    d_len = len(d0_digits)
    positions = (("lsb", 0), ("mid", d_len // 2), ("msb", max(0, d_len - 1)))

    def _damage_profile(label_pos: Tuple[str, int]) -> Tuple[str, Dict[str, float]]:
        lbl, pos = label_pos
        x_pert = _perturb_digit_lsb(x0, pos, delta=2 if pos == 0 else 1)
        if x_pert == x0 or x_pert <= 0:
            return (lbl, {"ham_rate": 0.0, "left_vel": 0.0, "right_vel": 0.0, "end_frac": 0.0})
        pert_orb = _orbit_states(a_val, c_val, x_pert, steps)
        # Measure at horizon checkpoints `t in {6, 12, 24, min(48, steps)}`.
        t_end = min(steps, 48)
        diffs_end, min_d, max_d = _base6_digit_hamming(base_orb[t_end], pert_orb[t_end])
        w_end = max(1, len(int_to_base6_lsb(max(1, base_orb[t_end]))), len(int_to_base6_lsb(max(1, pert_orb[t_end]))))
        left_v = max(0.0, float(max_d - pos) / float(max(1, t_end))) if max_d >= 0 else 0.0
        right_v = max(0.0, float(pos - min_d) / float(max(1, t_end))) if min_d >= 0 else 0.0
        end_frac = float(diffs_end) / float(w_end)
        # Average Hamming fraction across steps 1..t_end.
        mean_h = mean_float(
            tuple(
                map(
                    lambda t: float(_base6_digit_hamming(base_orb[t], pert_orb[t])[0])
                    / float(max(1, len(int_to_base6_lsb(max(1, base_orb[t]))))),
                    range(1, t_end + 1),
                )
            )
        )
        return (
            lbl,
            {
                "ham_rate": round(mean_h, 5),
                "left_vel": round(left_v, 5),
                "right_vel": round(right_v, 5),
                "end_frac": round(end_frac, 5),
            },
        )

    damage = dict(map(_damage_profile, positions))
    # MSB-length transitions delta_d6 in {-1, 0, +1}.
    lens = tuple(map(lambda x: len(int_to_base6_lsb(max(1, x))), base_orb))
    deltas = tuple(map(lambda p: p[1] - p[0], zip(lens, lens[1:])))
    d_m1 = sum(map(lambda d: 1 if d == -1 else 0, deltas))
    d_0 = sum(map(lambda d: 1 if d == 0 else 0, deltas))
    d_p1 = sum(map(lambda d: 1 if d == 1 else 0, deltas))
    tot_d = float(max(1, len(deltas)))

    # 2x3 space-time light-cone patches along LSB-first digits (positions k=0..min(width-3, 12)).
    def _patches_at_t(t: int) -> Tuple[Tuple[int, ...], ...]:
        r0 = int_to_base6_lsb(max(1, base_orb[t]), min_len=6)
        r1 = int_to_base6_lsb(max(1, base_orb[t + 1]), min_len=6)
        max_k = min(len(r0), len(r1), 12) - 2
        if max_k <= 0:
            return ()
        return tuple(map(lambda k: r0[k:k + 3] + r1[k:k + 3], range(max_k)))

    patches = tuple(chain.from_iterable(map(_patches_at_t, range(min(steps, 40)))))
    sorted_p = sorted(patches)
    patch_counts = tuple(map(lambda kv: len(tuple(kv[1])), groupby(sorted_p)))
    return {
        "d_init": d_len,
        "damage": damage,
        "len_trans": {
            "p_m1": round(d_m1 / tot_d, 4),
            "p_0": round(d_0 / tot_d, 4),
            "p_p1": round(d_p1 / tot_d, 4),
        },
        "patch_support": len(patch_counts),
        "patch_entropy": round(_shannon_entropy_counts(patch_counts), 4),
    }


class Base6CellularAutomatonEngine:
    """Pillar 1: Exact Kari base-6 radius-1 CA, carry cascades, and Derrida/light-cone dynamics."""

    def __init__(self, max_x: int = 500, seed: int = 42) -> None:
        self.max_x = max_x
        self.seed = seed

    def _carry_cascade_audit(self) -> Tuple[Dict[str, object], ...]:
        rng = random.Random(self.seed)
        odd_samples = tuple(
            chain(
                range(1, 200, 2),
                map(lambda _i: rng.randrange(1, 1 << 40) | 1, range(80)),
            )
        )

        def _row(spec: Tuple[str, int, int]) -> Dict[str, object]:
            lbl, a_v, c_v = spec
            casc = tuple(map(lambda x: base6_carry_cascade_length(x, a_v, c_v), odd_samples))
            return {
                "label": lbl,
                "a": a_v,
                "c": c_v,
                "max_cascade": max(casc),
                "mean_cascade": round(mean_float(tuple(map(float, casc))), 4),
                "nonzero_frac": round(mean_float(tuple(map(lambda v: 1.0 if v > 0 else 0.0, casc))), 4),
            }

        return tuple(map(_row, _MAP_SPECS_8))

    def _deep_orbit_damage_audit(self) -> Tuple[Dict[str, object], ...]:
        # Champions (3x+1) + deep B=81..86 aperiodic orbits + unexcised 3x-1 cycle + 5x+1.
        cases: Tuple[Tuple[str, int, int, int], ...] = (
            ("3x+1@27", 3, 1, 27),
            ("3x+1@703", 3, 1, 703),
            ("3x+1@10087", 3, 1, 10087),
            ("3x+1@35655", 3, 1, 35655),
            ("3x+1@270271", 3, 1, 270271),
            ("3x-1@cyc5", 3, -1, 5),
            ("3x-1@cyc17", 3, -1, 17),
            ("3x-1@11025", 3, -1, 11025),
            ("3x+5@123", 3, 5, 123),
            ("3x+13@19", 3, 13, 19),
            ("3x+17@27", 3, 17, 27),
            ("3x-23@4351", 3, -23, 4351),
            ("3x+25@27", 3, 25, 27),
            ("5x+1@7", 5, 1, 7),
        ) + _DEEP_SEEDS_BASE

        def _eval_case(item: Tuple[str, int, int, int]) -> Dict[str, object]:
            lbl, a_v, c_v, x0 = item
            stats = _trajectory_ca_stats(a_v, c_v, x0, steps=60)
            return {"label": lbl, "a": a_v, "c": c_v, "x0_bits": x0.bit_length(), **stats}

        return tuple(map(_eval_case, cases))

    def _deep_b82_ensemble(self) -> Tuple[Dict[str, Dict[str, float]], Dict[str, Dict[str, float]]]:
        """40 fresh deep B=82 odd seeds per map returning `(means, standard_errors)`."""
        rng = random.Random(self.seed + 101)
        offsets = tuple(map(lambda _i: (rng.randrange(1, 1 << 80) << 1) | 1, range(40)))
        metric_fns: Tuple[Tuple[str, object], ...] = (
            ("lsb_left_vel", lambda r: float(r["damage"]["lsb"]["left_vel"])),
            ("mid_ham_rate", lambda r: float(r["damage"]["mid"]["ham_rate"])),
            ("msb_right_vel", lambda r: float(r["damage"]["msb"]["right_vel"])),
            ("p_len_m1", lambda r: float(r["len_trans"]["p_m1"])),
            ("p_len_p1", lambda r: float(r["len_trans"]["p_p1"])),
            ("patch_ent", lambda r: float(r["patch_entropy"])),
        )

        def _mean_se(vals: Tuple[float, ...]) -> Tuple[float, float]:
            n = float(len(vals))
            mu = mean_float(vals)
            var = sum(map(lambda v: (v - mu) ** 2, vals)) / max(1.0, n - 1.0)
            return (round(mu, 4), round(math.sqrt(var / n), 4))

        def _per_map(spec: Tuple[str, int, int]) -> Tuple[str, Dict[str, float], Dict[str, float]]:
            lbl, a_v, c_v = spec
            rows = tuple(map(lambda off: _trajectory_ca_stats(a_v, c_v, (1 << 82) | off, steps=60), offsets))
            stats = tuple(map(lambda kf: (kf[0], _mean_se(tuple(map(kf[1], rows)))), metric_fns))  # type: ignore[arg-type]
            return (lbl, dict(map(lambda s: (s[0], s[1][0]), stats)), dict(map(lambda s: (s[0], s[1][1]), stats)))

        out = tuple(map(_per_map, _MAP_SPECS_8))
        return (dict(map(lambda o: (o[0], o[1]), out)), dict(map(lambda o: (o[0], o[2]), out)))

    def run(self) -> Dict[str, object]:
        laws = verify_base6_ca_laws(self.max_x)
        cascades = self._carry_cascade_audit()
        orbits = self._deep_orbit_damage_audit()
        ensemble, ensemble_se = self._deep_b82_ensemble()

        # Require >= 2.5-SE separation from every foil (prevents small-sample binomial mirages).
        pos_e, pos_se = ensemble["3x+1"], ensemble_se["3x+1"]
        foil_keys = ("3x-1", "3x+5", "3x+13", "3x+17", "3x-23", "3x+25", "5x+1")
        def _outside(k: str) -> bool:
            return all(
                map(
                    lambda fk: abs(pos_e[k] - ensemble[fk][k]) > 2.5 * math.hypot(pos_se[k], ensemble_se[fk][k]),
                    foil_keys,
                )
            )

        sep_keys = tuple(filter(_outside, ("lsb_left_vel", "mid_ham_rate", "msb_right_vel", "p_len_m1", "p_len_p1", "patch_ent")))
        return {
            "ca_laws": laws,
            "carry_cascades": cascades,
            "orbit_profiles": orbits,
            "deep_b82_ensemble": ensemble,
            "deep_b82_ensemble_se": ensemble_se,
            "ensemble_outside_all_foils": sep_keys,
            "exact_viols": int(laws["exact_viols"]),
            "survived": bool(len(sep_keys) > 0),
        }


class CollatzSrsMatrixInterpretationEngine:
    """Pillar 2: Exact base-2 / base-6 Collatz SRS natural & Arctic matrix interpretations."""

    def __init__(self, max_x: int = 500, max_dim: int = 3, seed: int = 42) -> None:
        self.max_x = max_x
        self.max_dim = max_dim
        self.seed = seed

    def _audit_system(self, label: str, rules: Tuple, a_val: int, c_val: int, base: int) -> Dict[str, object]:
        sim = verify_srs_simulation(rules, a_val, c_val, base, max_x=self.max_x, halt_at_one=True)
        # Dim 1 natural (nonneg) and Arctic (signed) additive LP + exact Fraction Farkas dual.
        lp_nat = solve_dim1_additive_lp_with_farkas(rules, nonneg_weights=True)
        lp_arc = solve_dim1_additive_lp_with_farkas(rules, nonneg_weights=False)
        # Bounded dim = 2..max_dim natural & Arctic matrix interpretation search (zero false positives).
        dims = tuple(range(2, self.max_dim + 1))

        def _search_dim(semiring: str, dim: int) -> Dict[str, object]:
            # Focus strict orientation on all rules first; keep budget brisk and clean.
            restarts = 5 if dim == 2 else 3
            steps = 220 if dim == 2 else 140
            bound = 2 if semiring == "nat" else 1
            return solve_nat_or_arctic_interpretation(
                rules,
                dim=dim,
                semiring=semiring,
                coeff_bound=bound,
                n_restarts=restarts,
                steps_per_restart=steps,
                seed=self.seed + dim * 17 + (0 if semiring == "nat" else 53),
            )

        nat_searches = tuple(map(lambda d: _search_dim("nat", d), dims))
        arc_searches = tuple(map(lambda d: _search_dim("arctic", d), dims))
        # Relative removal on the non-strip/non-trivial core (exclude strip_0 / done_end if needed).
        core_idx = tuple(filter(lambda i: rules[i].tag in ("even", "odd_start", "carry", "even_start", "halve"), range(len(rules))))
        lp_nat_core = solve_dim1_additive_lp_with_farkas(rules, strict_indices=core_idx, nonneg_weights=True)
        # Check exact verifier violations across any PROVED_SAT result.
        def _ver_viols(res: Dict[str, object]) -> int:
            v = res.get("verifier")
            if isinstance(v, dict):
                return int(v.get("exact_viols", 0))
            return 0

        ver_viols = (
            _ver_viols(lp_nat)
            + _ver_viols(lp_arc)
            + _ver_viols(lp_nat_core)
            + sum(map(_ver_viols, nat_searches))
            + sum(map(_ver_viols, arc_searches))
        )
        proved_full = (
            lp_nat.get("status") == "PROVED_SAT"
            or lp_arc.get("status") == "PROVED_SAT"
            or any(map(lambda r: r.get("status") == "PROVED_SAT", nat_searches + arc_searches))
        )
        return {
            "label": label,
            "base": base,
            "n_rules": len(rules),
            "sim": sim,
            "dim1_nat_lp": lp_nat,
            "dim1_arctic_lp": lp_arc,
            "dim1_nat_core_lp": lp_nat_core,
            "nat_matrix_searches": nat_searches,
            "arctic_matrix_searches": arc_searches,
            "proved_full_termination": proved_full,
            "exact_viols": int(sim["exact_viols"]) + ver_viols,
        }

    def run(self) -> Dict[str, object]:
        systems: Tuple[Tuple[str, Tuple, int, int, int], ...] = (
            ("b2_3x+1", build_collatz_base2_srs(3, 1, halt_at_one=True), 3, 1, 2),
            ("b2_3x-1", build_collatz_base2_srs(3, -1, halt_at_one=True), 3, -1, 2),
            ("b2_3x+5", build_collatz_base2_srs(3, 5, halt_at_one=True), 3, 5, 2),
            ("b2_5x+1", build_collatz_base2_srs(5, 1, halt_at_one=True), 5, 1, 2),
            ("b6_3x+1", build_collatz_base6_srs(1, halt_at_one=True), 3, 1, 6),
            ("b6_3x-1", build_collatz_base6_srs(-1, halt_at_one=True), 3, -1, 6),
        )
        reports = tuple(map(lambda s: self._audit_system(*s), systems))
        exact_viols = sum(map(lambda r: int(r["exact_viols"]), reports))
        pos_proved = any(map(lambda r: bool(r["proved_full_termination"]) and "3x+1" in str(r["label"]), reports))
        foil_proved = any(map(lambda r: bool(r["proved_full_termination"]) and "3x+1" not in str(r["label"]), reports))
        return {
            "has_scipy": HAS_SCIPY,
            "max_dim": self.max_dim,
            "systems": reports,
            "pos_proved_full": pos_proved,
            "foil_proved_full": foil_proved,
            "exact_viols": exact_viols,
            "survived": bool(pos_proved and not foil_proved),
        }


class Base6MyhillNerodeDfaEngine:
    """Pillar 3: Exact base-6 MSB-first Myhill-Nerode minimal DFA complexity across `L = 6..max_l`."""

    def __init__(self, max_l: int = 14, seed: int = 42) -> None:
        self.max_l = max_l
        self.seed = seed

    def _audit_horizon(self, horizon_l: int) -> Dict[str, object]:
        width6 = base6_width_for_bits(horizon_l)
        t_pos_raw = ExactAdelicPrunedTree.build(horizon_l, 3, 1)
        t_neg_raw = ExactAdelicPrunedTree.build(horizon_l, 3, -1)
        z_pos_raw = tuple(sorted(map(lambda nd: nd.coord.z_address, t_pos_raw.leaves)))
        z_neg_raw = tuple(sorted(map(lambda nd: nd.coord.z_address, t_neg_raw.leaves)))
        bin_iso = verify_binary_msb_reflection_iso(z_pos_raw, z_neg_raw, horizon_l) if horizon_l <= 12 else {"exact_viols": 0, "skipped": True}

        # Build exact word lists for all maps + raw/excised 3x-1 + matched random odd null.
        def _z_to_b6(z_vals: Sequence[int]) -> Tuple[Tuple[int, ...], ...]:
            return tuple(map(lambda z: int_to_base6_msb(z, width6), z_vals))

        pos_ap = tuple(sorted(map(lambda nd: nd.coord.z_address, excised_aperiodic_leaves(horizon_l, 1, 3))))
        neg_ap_exc = tuple(sorted(map(lambda nd: nd.coord.z_address, excised_aperiodic_leaves(horizon_l, -1, 3, excise_neg1=True))))
        neg_ap_raw = tuple(sorted(map(lambda nd: nd.coord.z_address, excised_aperiodic_leaves(horizon_l, -1, 3, excise_neg1=False))))

        def _other_map_z(a_v: int, c_v: int) -> Tuple[int, ...]:
            return tuple(sorted(map(lambda nd: nd.coord.z_address, ExactAdelicPrunedTree.build(horizon_l, a_v, c_v).aperiodic_leaves)))

        all_odd = tuple(range(1, 1 << horizon_l, 2))
        rng = random.Random(self.seed + horizon_l * 31)
        rnd_z = tuple(sorted(rng.sample(all_odd, min(len(all_odd), len(pos_ap))))) if pos_ap else ()

        sets: Tuple[Tuple[str, Tuple[int, ...]], ...] = (
            ("3x+1_aper", pos_ap),
            ("3x-1_raw", neg_ap_raw),
            ("3x-1_exc", neg_ap_exc),
            ("3x+5", _other_map_z(3, 5)),
            ("3x+13", _other_map_z(3, 13)),
            ("3x+17", _other_map_z(3, 17)),
            ("3x-23", _other_map_z(3, -23)),
            ("3x+25", _other_map_z(3, 25)),
            ("5x+1", _other_map_z(5, 1)),
            ("rand_odd", rnd_z),
        )
        # Also include raw (non-aperiodic) 3x+1 vs 3x-1 to certify base-6 breaks binary isomorphism.
        d_pos_raw6 = minimize_fixed_length_dfa(_z_to_b6(z_pos_raw), 6)
        d_neg_raw6 = minimize_fixed_length_dfa(_z_to_b6(z_neg_raw), 6)

        def _eval_set(item: Tuple[str, Tuple[int, ...]]) -> Tuple[str, Dict[str, object]]:
            lbl, zs = item
            words = _z_to_b6(zs)
            dfa = minimize_fixed_length_dfa(words, 6)
            # Sample non-words deterministically for exact acceptance/rejection check.
            zset = frozenset(zs)
            nw_pool = tuple(filter(lambda z: z not in zset, all_odd[:min(len(all_odd), 120)]))
            non_words = _z_to_b6(nw_pool[:24])
            acc_viols = verify_dfa_accepts_exact(dfa, words[:40], non_words)
            nw = max(1, len(zs))
            sc = int(dfa["n_states_non_dead"])  # type: ignore[arg-type]
            return (
                lbl,
                {
                    "n_words": len(zs),
                    "sc6": sc,
                    "sc6_per_word": round(float(sc) / float(nw), 4),
                    "zero_prefix_depth": int(dfa["zero_prefix_depth"]),  # type: ignore[arg-type]
                    "transition_entropy": float(dfa["transition_entropy"]),  # type: ignore[arg-type]
                    "acc_viols": acc_viols,
                },
            )

        rows = dict(map(_eval_set, sets))
        exact_viols = int(bin_iso["exact_viols"]) + sum(map(lambda r: int(r["acc_viols"]), rows.values()))  # type: ignore[arg-type]
        return {
            "horizon_l": horizon_l,
            "width6": width6,
            "binary_reflection_iso": bin_iso,
            "raw_b6_pos_sc6": int(d_pos_raw6["n_states_non_dead"]),  # type: ignore[arg-type]
            "raw_b6_neg_sc6": int(d_neg_raw6["n_states_non_dead"]),  # type: ignore[arg-type]
            "raw_b6_breaks_iso": int(d_pos_raw6["n_states_non_dead"]) != int(d_neg_raw6["n_states_non_dead"]),  # type: ignore[arg-type]
            "maps": rows,
            "exact_viols": exact_viols,
        }

    def run(self) -> Dict[str, object]:
        horizons = tuple(range(6, self.max_l + 1))
        rows = tuple(map(self._audit_horizon, horizons))
        exact_viols = sum(map(lambda r: int(r["exact_viols"]), rows))
        breaks_count = sum(map(lambda r: 1 if r["raw_b6_breaks_iso"] else 0, rows))

        # Check whether 3x+1_aper sits strictly outside all foils + rand_odd across ALL L >= 10.
        late = tuple(filter(lambda r: int(r["horizon_l"]) >= min(10, self.max_l), rows))  # type: ignore[arg-type]
        foil_keys = ("3x-1_raw", "3x-1_exc", "3x+5", "3x+13", "3x+17", "3x-23", "3x+25", "5x+1", "rand_odd")

        def _sep_at(r: Dict[str, object], metric: str) -> bool:
            mp = r["maps"]  # type: ignore[assignment]
            pv = float(mp["3x+1_aper"][metric])  # type: ignore[index]
            fvs = tuple(map(lambda k: float(mp[k][metric]), foil_keys))  # type: ignore[index]
            return pv < min(fvs) - 1e-9 or pv > max(fvs) + 1e-9

        always_sep = tuple(
            filter(
                lambda m: bool(late) and all(map(lambda r: _sep_at(r, m), late)),
                ("sc6_per_word", "zero_prefix_depth", "transition_entropy"),
            )
        )
        return {
            "horizons": horizons,
            "rows": rows,
            "raw_b6_breaks_iso_count": breaks_count,
            "always_separated_metrics": always_sep,
            "exact_viols": exact_viols,
            "survived": bool(len(always_sep) > 0),
        }


class Base6CaSrsAnalyzer(BaseRoundTriageAnalyzer):
    """Unified 3-pillar analyzer for Kari base-6 CA, Collatz SRS matrices/Arctic, and base-6 DFA."""

    @property
    def domain_name(self) -> str:
        return "base6_ca_srs"

    def _default_config(self) -> Base6CaSrsConfig:
        return Base6CaSrsConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg: Base6CaSrsConfig = config  # type: ignore[assignment]
        mode = str(cfg.mode)
        res_ca = (
            Base6CellularAutomatonEngine(max_x=cfg.ca_max_x, seed=cfg.seed).run()
            if mode in ("ca", "all")
            else None
        )
        res_srs = (
            CollatzSrsMatrixInterpretationEngine(
                max_x=cfg.srs_max_x,
                max_dim=cfg.srs_max_dim,
                seed=cfg.seed,
            ).run()
            if mode in ("srs", "all")
            else None
        )
        res_dfa = (
            Base6MyhillNerodeDfaEngine(max_l=cfg.dfa_max_l, seed=cfg.seed).run()
            if mode in ("dfa", "all")
            else None
        )
        parts = tuple(filter(lambda x: x is not None, (res_ca, res_srs, res_dfa)))
        exact_viols = sum(map(lambda p: int(p["exact_viols"]), parts))  # type: ignore[index]
        survived = sum(map(lambda p: 1 if bool(p["survived"]) else 0, parts))  # type: ignore[index]
        return {
            "mode": mode,
            "verdict": "SURVIVED_REQUIRES_GATE_AUDIT" if survived > 0 else "KILLED_FULL_FOIL_MATRIX",
            "survived_pillars": survived,
            "total_pillars": len(parts),
            "exact_viols": exact_viols,
            "collatz_conjecture_closed": False,
            "ca_pillar": res_ca,
            "srs_pillar": res_srs,
            "dfa_pillar": res_dfa,
        }


# APAF Bioinformatics | base6_ca_srs.py | Approved | 2026-12-22
