/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCOccupationLastVisitMoments

/-!
# Simultaneous Two-Sided Record-Ladder Tube & Escape Envelope (`PT #322` Part 3)

Builds on `OddCDrawupDichotomy`, `OddCOccupationLastVisitMoments`, and
`OddCWienerHopfMultiLadderDescentCore`:

1. **Sloped lower floor** `oddShell_p3_sloped_lower_floor`:
   `P_shell(∃ t ∈ [1, K], T_{3,c}^t(x) < (3 / 8)^t * 2^(-v) * x) ≤ (27 / 5) * (3 / 4)^v`.
2. **Actual-orbit upper ceiling** `oddShell_p3_actual_orbit_ceiling`:
   `P_shell(∃ t ≤ K, 2^u * x ≤ T_{3,c}^t(x)) ≤ 2^(1 - u)`.
3. **Simultaneous 5-event `p = 3` two-sided record-ladder tube and all-time envelope**
   `oddShell_p3_simultaneous_two_sided_tube_and_envelope` (combining drawup, ceiling, sloped
   lower floor, last-visit & occupation, and `PT #321` actual-orbit geometric descent).
4. **All odd `p ≥ 5` simultaneous mirror escape envelope**
   `oddShell_p_ge5_simultaneous_escape_envelope`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCTwoSidedTubeEnvelope

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCLundbergRuinSharpness
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCWienerHopfMultiLadderDescentCore
open PostTaoBridge.OddCDrawupChernoffBase
open PostTaoBridge.OddCDrawupDichotomy
open PostTaoBridge.OddCOccupationLastVisitMoments

/-! ## 1. `p = 3` Sloped Lower Floor & Actual-Orbit Upper Ceiling -/

/-- Unconditional `p = 3` sloped lower floor on `dyadicOddShell M` (zero carry loss). -/
theorem oddShell_p3_sloped_lower_floor {c M K v : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hK : 1 ≤ K) (h3Kv : 3 * K + v ≤ M - 1) :
    (((dyadicOddShell M).filter (fun x : ℕ =>
      ∃ t, 1 ≤ t ∧ t ≤ K ∧
        ((syrOddStepP 3 c)^[t] x : ℝ) < ((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (-(v : ℤ)) * (x : ℝ))).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ (27 / 5 : ℝ) * (3 / 4 : ℝ) ^ v := by
  have _ := hK
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have hsub : (dyadicOddShell M).filter (fun x : ℕ =>
        ∃ t, 1 ≤ t ∧ t ≤ K ∧
          ((syrOddStepP 3 c)^[t] x : ℝ) < ((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (-(v : ℤ)) * (x : ℝ)) ⊆
      (Finset.Icc 1 K).biUnion (fun t =>
        (dyadicOddShell M).filter (fun x => 3 * t + v < syrValSumP 3 c x t)) := by
    intro x hx
    obtain ⟨hxS, t, ht1, htK, hlt⟩ := Finset.mem_filter.mp hx
    have hmem := Finset.mem_filter.mp hxS
    have haff : (2 : ℝ) ^ syrValSumP 3 c x t * ((syrOddStepP 3 c)^[t] x : ℝ) =
        (3 : ℝ) ^ t * (x : ℝ) + (syrTupleCP 3 c x t : ℝ) := by
      exact_mod_cast syr_affine_identity_general_p 3 c t x (by decide) hc hmem.2
    have hx_pos : (0 : ℝ) < (x : ℝ) := by
      have : 2 ^ M ≤ x := (Finset.mem_Ico.mp hmem.1).1
      exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2 ^ M) this)
    have h3t : (3 : ℝ) ^ t < (2 : ℝ) ^ syrValSumP 3 c x t *
        (((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (-(v : ℤ))) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (syrTupleCP 3 c x t),
        show (0 : ℝ) < (2 : ℝ) ^ syrValSumP 3 c x t by positivity]
    have hpow : (2 : ℝ) ^ (3 * t + v) < (2 : ℝ) ^ syrValSumP 3 c x t := by
      have h8 : ((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (3 * t) = (3 : ℝ) ^ t := by
        rw [div_pow, show (8 : ℝ) ^ t = (2 : ℝ) ^ (3 * t) by rw [pow_mul]; norm_num]
        field_simp [(by positivity : (2 : ℝ) ^ (3 * t) ≠ 0)]
      have h2v : (2 : ℝ) ^ (-(v : ℤ)) * (2 : ℝ) ^ v = 1 := by
        rw [← zpow_natCast (2 : ℝ) v, ← zpow_add₀ (by norm_num)]; simp
      have hm := mul_lt_mul_of_pos_right h3t (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * t + v))
      rw [pow_add] at hm ⊢
      have hr : (2 : ℝ) ^ syrValSumP 3 c x t * (((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (-(v : ℤ))) *
            ((2 : ℝ) ^ (3 * t) * (2 : ℝ) ^ v) =
          (2 : ℝ) ^ syrValSumP 3 c x t * ((3 : ℝ) ^ t * 1) := by
        calc _ = (2 : ℝ) ^ syrValSumP 3 c x t *
              ((((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (3 * t)) * ((2 : ℝ) ^ (-(v : ℤ)) * (2 : ℝ) ^ v)) := by ring
          _ = _ := by rw [h8, h2v]
      rw [hr, mul_one] at hm
      exact lt_of_mul_lt_mul_left (by nlinarith : (3 : ℝ) ^ t * ((2 : ℝ) ^ (3 * t) * (2 : ℝ) ^ v) <
        (3 : ℝ) ^ t * (2 : ℝ) ^ syrValSumP 3 c x t) (by positivity)
    have hgt : 3 * t + v < syrValSumP 3 c x t := by
      by_contra hle; push Not at hle
      exact not_lt.mpr (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle) hpow
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, htK⟩, Finset.mem_filter.mpr ⟨hxS, hgt⟩⟩
  have hterm : ∀ t ∈ Finset.Icc 1 K,
      (((dyadicOddShell M).filter (fun x => 3 * t + v < syrValSumP 3 c x t)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ (27 / 32 : ℝ) ^ t * (3 / 4 : ℝ) ^ v := fun t ht => by
    have htK : t ≤ K := (Finset.mem_Icc.mp ht).2
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    have hch := cyl_valsum_gt_R0_chernoff (p := 3) (c := c) (K := t) (R := M - 1)
      (R0 := 3 * t + v) (x0 := 2 ^ M + 1) (a := 1) (b := 4 / 3)
      (by decide) (by decide) hc
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide)
      (by omega) (by norm_num) (by norm_num)
    have hsimp : (((4 : ℝ) / 3) / (2 - 4 / 3)) ^ t * ((4 : ℝ) / 3) ^ (-((3 * t + v : ℕ) : ℤ)) =
        (27 / 32 : ℝ) ^ t * (3 / 4 : ℝ) ^ v := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, show ((4 : ℝ) / 3)⁻¹ = 3 / 4 by norm_num,
        pow_add, pow_mul, show ((4 : ℝ) / 3) / (2 - 4 / 3) = 2 by norm_num,
        ← mul_assoc, ← mul_pow]
      norm_num
    simpa only [one_mul, hsimp] using hch
  have hcard_le : (((dyadicOddShell M).filter (fun x : ℕ =>
      ∃ t, 1 ≤ t ∧ t ≤ K ∧
        ((syrOddStepP 3 c)^[t] x : ℝ) < ((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (-(v : ℤ)) * (x : ℝ))).card : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 K,
        (((dyadicOddShell M).filter (fun x => 3 * t + v < syrValSumP 3 c x t)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hdiv := div_le_div_of_nonneg_right hcard_le hS_pos.le
  rw [Finset.sum_div] at hdiv
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  have hgeom : ∑ t ∈ Finset.Icc 1 K, (27 / 32 : ℝ) ^ t ≤ 27 / 5 := by
    have h := geom_half_ratio_sum_le (r := 27 / 16) (by norm_num) (by norm_num) K
    norm_num at h ⊢; exact h
  calc _ ≤ (∑ t ∈ Finset.Icc 1 K, (27 / 32 : ℝ) ^ t) * (3 / 4 : ℝ) ^ v := le_trans hdiv hsum
    _ ≤ (27 / 5 : ℝ) * (3 / 4 : ℝ) ^ v := mul_le_mul_of_nonneg_right hgeom (by positivity)

/-- Unconditional `p = 3` actual-orbit upper ceiling on `dyadicOddShell M`. -/
theorem oddShell_p3_actual_orbit_ceiling {c M K u : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hu : 1 ≤ u)
    (hcond : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1))
    (hcarry : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K ≤ (2 : ℝ) ^ M) :
    (((dyadicOddShell M).filter (fun x : ℕ =>
      ∃ t ≤ K, (2 : ℝ) ^ u * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ (2 : ℝ) ^ (1 - (u : ℤ)) := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have hsub : (dyadicOddShell M).filter (fun x : ℕ =>
        ∃ t ≤ K, (2 : ℝ) ^ u * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) ⊆
      (dyadicOddShell M).filter (fun x =>
        ∃ t ≤ K, (2 : ℝ) ^ (u - 1) * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t) := by
    intro x hx
    obtain ⟨hxS, t, htK, hge⟩ := Finset.mem_filter.mp hx
    have hmem := Finset.mem_filter.mp hxS
    have hx_lo : (2 : ℝ) ^ M ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hmem.1).1
    have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith [show (0 : ℝ) < (2 : ℝ) ^ M by positivity]
    have haff : (2 : ℝ) ^ syrValSumP 3 c x t * ((syrOddStepP 3 c)^[t] x : ℝ) =
        (3 : ℝ) ^ t * (x : ℝ) + (syrTupleCP 3 c x t : ℝ) := by
      exact_mod_cast syr_affine_identity_general_p 3 c t x (by decide) hc hmem.2
    have hcb := p3_syr_carry_ratio_le hc hmem.2 t
    have h32 : ((3 : ℝ) / 2) ^ t ≤ ((3 : ℝ) / 2) ^ K := pow_le_pow_right₀ (by norm_num) htK
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hcarry_half : (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤ (x : ℝ) / 2 := by
      have h1 : (c : ℝ) * (((3 : ℝ) / 2) ^ t - 1) ≤ (c : ℝ) * ((3 : ℝ) / 2) ^ K := by nlinarith
      linarith
    have hdiv : ((syrOddStepP 3 c)^[t] x : ℝ) =
        (3 : ℝ) ^ t * (x : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t +
          (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t := by
      field_simp [(by positivity : (2 : ℝ) ^ syrValSumP 3 c x t ≠ 0)]; linarith
    have h2u_ge : (2 : ℝ) ^ (u - 1) + 1 / 2 ≤ (2 : ℝ) ^ u := by
      have hs : (2 : ℝ) ^ u = 2 * (2 : ℝ) ^ (u - 1) := by
        conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (u - 1) := one_le_pow₀ (by norm_num)
      linarith
    have hratio : (2 : ℝ) ^ (u - 1) * (x : ℝ) ≤ (3 : ℝ) ^ t * (x : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t := by
      nlinarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ syrValSumP 3 c x t)] at hratio
    exact Finset.mem_filter.mpr ⟨hxS, t, htK, by nlinarith⟩
  have hup := upward_martingale_cylinder_bound hc K (M - 1) (2 ^ M + 1) 1 ((2 : ℝ) ^ (u - 1))
    (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) (by positivity)
    (by have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (u - 1) := one_le_pow₀ (by norm_num)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (M - 1)])
  have hsh : (((dyadicOddShell M).filter (fun x =>
        ∃ t ≤ K, (2 : ℝ) ^ (u - 1) * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ (2 : ℝ) ^ (1 - (u : ℤ)) := by
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    have hinv : (2 : ℝ) ^ (M - 1) / (2 : ℝ) ^ (u - 1) = (2 : ℝ) ^ (1 - (u : ℤ)) * (2 : ℝ) ^ (M - 1) := by
      rw [div_eq_mul_inv, mul_comm, show ((2 : ℝ) ^ (u - 1))⁻¹ = (2 : ℝ) ^ (1 - (u : ℤ)) by
        rw [show 1 - (u : ℤ) = -((u - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (((Finset.range (2 ^ (M - 1))).filter
        (fun j => ∃ t ≤ K, (2 : ℝ) ^ (u - 1) * (2 : ℝ) ^ syrValSumP 3 c (2 ^ M + 1 + 2 * j) t ≤
          (3 : ℝ) ^ t)).card : ℝ) ≤ (2 : ℝ) ^ (M - 1) / (2 : ℝ) ^ (u - 1) := by
      simpa only [one_mul] using hup
    linarith
  exact le_trans (div_le_div_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) hsh

/-! ## 2. Simultaneous 5-Event `p = 3` Tube & All-Odd `p ≥ 5` Escape Envelope -/

/-- Unconditional simultaneous 5-event `p = 3` actual-orbit two-sided record-ladder tube and
all-time envelope on `dyadicOddShell M`. -/
theorem oddShell_p3_simultaneous_two_sided_tube_and_envelope {c M K u v ℓ : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hK : 1 ≤ K) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K) (h3Kv : 3 * K + v ≤ M - 1)
    (hcarry : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K * (2 : ℝ) ^ ((K : ℝ) / 32) ≤ (2 : ℝ) ^ M) :
    (((dyadicOddShell M).filter (fun x => ¬ (maxDrawupRatio 3 c x K < (2 : ℝ) ^ u ∧
      (∀ t ≤ K, ((syrOddStepP 3 c)^[t] x : ℝ) < (2 : ℝ) ^ u * (x : ℝ)) ∧
      (∀ t ≤ K, ((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (-(v : ℤ)) * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) ∧
      orbitAboveStartLastVisit 3 c x K < ℓ ∧
      (∃ t, 1 ≤ t ∧ t ≤ K ∧
        ((syrOddStepP 3 c)^[t] x : ℝ) ≤ (2 : ℝ) ^ (-(K : ℝ) / 32) * (x : ℝ))))).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤
      (K : ℝ) * (2 : ℝ) ^ (-(u : ℤ)) + (27 / 32 : ℝ) ^ K + (2 : ℝ) ^ (1 - (u : ℤ)) +
        (27 / 5 : ℝ) * (3 / 4 : ℝ) ^ v + Real.sqrt 2 * (18 / 19 : ℝ) ^ ℓ +
        (49 / 50 : ℝ) ^ K + 3 * ((8 : ℝ) / 9) ^ ((K : ℝ) / 32) := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have h3K : 3 * K ≤ M - 1 := by omega
  have hcarry0 : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K ≤ (2 : ℝ) ^ M := by
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) / 32) := Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith [show (0 : ℝ) ≤ 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K by positivity]
  have h3K_M2 : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 2) := by
    have h3_8 : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (3 * K) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) K
    exact le_trans h3_8 (pow_le_pow_right₀ (by norm_num) (by omega))
  have h3K_M1 : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) :=
    le_trans h3K_M2 (pow_le_pow_right₀ (by norm_num) (by omega))
  set S := dyadicOddShell M
  set E1 := S.filter (fun x => (2 : ℝ) ^ u ≤ maxDrawupRatio 3 c x K)
  set E2 := S.filter (fun x : ℕ => ∃ t ≤ K, (2 : ℝ) ^ u * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ))
  set E3 := S.filter (fun x : ℕ => ∃ t, 1 ≤ t ∧ t ≤ K ∧
    ((syrOddStepP 3 c)^[t] x : ℝ) < ((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (-(v : ℤ)) * (x : ℝ))
  set E4 := S.filter (fun x => ℓ - 1 < orbitAboveStartLastVisit 3 c x K)
  set E5 := S.filter (fun x : ℕ => ∀ t : ℕ, 1 ≤ t → t ≤ K →
    (2 : ℝ) ^ (-(K : ℝ) / 32) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ))
  have hsub : S.filter (fun x => ¬ (maxDrawupRatio 3 c x K < (2 : ℝ) ^ u ∧
        (∀ t ≤ K, ((syrOddStepP 3 c)^[t] x : ℝ) < (2 : ℝ) ^ u * (x : ℝ)) ∧
        (∀ t ≤ K, ((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (-(v : ℤ)) * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) ∧
        orbitAboveStartLastVisit 3 c x K < ℓ ∧
        (∃ t, 1 ≤ t ∧ t ≤ K ∧
          ((syrOddStepP 3 c)^[t] x : ℝ) ≤ (2 : ℝ) ^ (-(K : ℝ) / 32) * (x : ℝ)))) ⊆
      E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
    intro x hx
    obtain ⟨hxS, hnot⟩ := Finset.mem_filter.mp hx
    by_cases h1 : maxDrawupRatio 3 c x K < (2 : ℝ) ^ u
    · by_cases h2 : ∀ t ≤ K, ((syrOddStepP 3 c)^[t] x : ℝ) < (2 : ℝ) ^ u * (x : ℝ)
      · by_cases h3 : ∀ t ≤ K, ((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (-(v : ℤ)) * (x : ℝ) ≤
            ((syrOddStepP 3 c)^[t] x : ℝ)
        · by_cases h4 : orbitAboveStartLastVisit 3 c x K < ℓ
          · have h5 : ∀ t : ℕ, 1 ≤ t → t ≤ K →
                (2 : ℝ) ^ (-(K : ℝ) / 32) * (x : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ) := by
              by_contra hn5; push Not at hn5
              obtain ⟨t, ht1, htK, hle⟩ := hn5
              exact hnot ⟨h1, h2, h3, h4, t, ht1, htK, hle⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, h5⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hxS, by omega⟩))
        · push Not at h3; obtain ⟨t, htK, hlt⟩ := h3
          have ht1 : 1 ≤ t := by
            by_contra h0
            have ht0 : t = 0 := by omega
            rw [ht0, Function.iterate_zero_apply, pow_zero, one_mul] at hlt
            have hle1 : (2 : ℝ) ^ (-(v : ℤ)) ≤ 1 := by
              rw [zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
            nlinarith [Nat.cast_nonneg (α := ℝ) x]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hxS, t, ht1, htK, hlt⟩)))
      · push Not at h2; obtain ⟨t, htK, hge⟩ := h2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, t, htK, hge⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, not_lt.mp h1⟩))))
  have hun : ((S.filter (fun x => ¬ (maxDrawupRatio 3 c x K < (2 : ℝ) ^ u ∧
        (∀ t ≤ K, ((syrOddStepP 3 c)^[t] x : ℝ) < (2 : ℝ) ^ u * (x : ℝ)) ∧
        (∀ t ≤ K, ((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (-(v : ℤ)) * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) ∧
        orbitAboveStartLastVisit 3 c x K < ℓ ∧
        (∃ t, 1 ≤ t ∧ t ≤ K ∧
          ((syrOddStepP 3 c)^[t] x : ℝ) ≤ (2 : ℝ) ^ (-(K : ℝ) / 32) * (x : ℝ))))).card : ℝ) ≤
      (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) + (E5.card : ℝ) := by
    have hnat : (S.filter (fun x => ¬ (maxDrawupRatio 3 c x K < (2 : ℝ) ^ u ∧
          (∀ t ≤ K, ((syrOddStepP 3 c)^[t] x : ℝ) < (2 : ℝ) ^ u * (x : ℝ)) ∧
          (∀ t ≤ K, ((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (-(v : ℤ)) * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) ∧
          orbitAboveStartLastVisit 3 c x K < ℓ ∧
          (∃ t, 1 ≤ t ∧ t ≤ K ∧
            ((syrOddStepP 3 c)^[t] x : ℝ) ≤ (2 : ℝ) ^ (-(K : ℝ) / 32) * (x : ℝ))))).card ≤
        E1.card + E2.card + E3.card + E4.card + E5.card :=
      le_trans (Finset.card_le_card hsub) (by
        have h2 := Finset.card_union_le (E1 ∪ E2 ∪ E3 ∪ E4) E5
        have h3 := Finset.card_union_le (E1 ∪ E2 ∪ E3) E4
        have h4 := Finset.card_union_le (E1 ∪ E2) E3
        have h5 := Finset.card_union_le E1 E2
        omega)
    have hr : ((E1.card + E2.card + E3.card + E4.card + E5.card : ℕ) : ℝ) =
        (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) + (E5.card : ℝ) := by
      push_cast; ring
    exact hr ▸ Nat.cast_le.mpr hnat
  have h1 : (E1.card : ℝ) / (S.card : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ (-(u : ℤ)) + (27 / 32 : ℝ) ^ K := by
    have hr := (oddShell_p3_drawup_exp_tail_and_log_mean (u := u) hc hM hK).1
    have hch : (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) ≤ (27 / 32 : ℝ) ^ K := by
      have h34 : (3 / 4 : ℝ) ^ (M - 1) ≤ (3 / 4 : ℝ) ^ (3 * K) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h3K
      have h27 : (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (3 * K) = (27 / 32 : ℝ) ^ K := by
        rw [pow_mul, ← mul_pow]; norm_num
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
    linarith
  have h2 : (E2.card : ℝ) / (S.card : ℝ) ≤ (2 : ℝ) ^ (1 - (u : ℤ)) :=
    oddShell_p3_actual_orbit_ceiling hc hM hu h3K_M1 hcarry0
  have h3 : (E3.card : ℝ) / (S.card : ℝ) ≤ (27 / 5 : ℝ) * (3 / 4 : ℝ) ^ v :=
    oddShell_p3_sloped_lower_floor hc hM hK h3Kv
  have h4 : (E4.card : ℝ) / (S.card : ℝ) ≤ Real.sqrt 2 * (18 / 19 : ℝ) ^ ℓ := by
    have := (oddShell_p3_actual_orbit_last_visit_and_occ_moments (ℓ := ℓ - 1) (k := 1)
      hc hM (by omega) le_rfl h3K_M2 hcarry0).1
    rwa [Nat.sub_add_cancel hℓ1] at this
  have h5 : (E5.card : ℝ) / (S.card : ℝ) ≤ (49 / 50 : ℝ) ^ K + 3 * ((8 : ℝ) / 9) ^ ((K : ℝ) / 32) :=
    oddShell_p3_actual_orbit_geometric_descent_exp_tail hc hM hK h3K hcarry
  have hdiv := div_le_div_of_nonneg_right hun hS_pos.le
  simp only [add_div] at hdiv
  linarith

/-- Unconditional all-odd `p ≥ 5` simultaneous mirror escape envelope on `dyadicOddShell M`. -/
theorem oddShell_p_ge5_simultaneous_escape_envelope {p c M K u ℓ : ℕ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K) (hcond : (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    (((dyadicOddShell M).filter (fun x => ¬ (maxDrawdownRatio p c x K < (2 : ℝ) ^ u ∧
      orbitBelowStartLastVisit p c x K < ℓ ∧
      K - ℓ ≤ orbitAboveStartOcc p c x K ∧
      (∃ t ≤ K, (2 : ℝ) ^ (muPlusP p * (K : ℝ)) * (x : ℝ) ≤
        ((syrOddStepP p c)^[t] x : ℝ))))).card : ℝ) / ((dyadicOddShell M).card : ℝ) ≤
      (K : ℝ) * (2 : ℝ) ^ (-(u : ℝ) * thetaMinusP p) + (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) +
        rhoStarDown p ^ ℓ + 2 * (gStarP p) ^ K := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  set S := dyadicOddShell M
  set E1 := S.filter (fun x => (2 : ℝ) ^ u ≤ maxDrawdownRatio p c x K)
  set E2 := S.filter (fun x => ℓ - 1 < orbitBelowStartLastVisit p c x K)
  set E3 := S.filter (fun x : ℕ => ∀ t ≤ K,
    ((syrOddStepP p c)^[t] x : ℝ) < (2 : ℝ) ^ (muPlusP p * (K : ℝ)) * (x : ℝ))
  have hsub : S.filter (fun x => ¬ (maxDrawdownRatio p c x K < (2 : ℝ) ^ u ∧
        orbitBelowStartLastVisit p c x K < ℓ ∧
        K - ℓ ≤ orbitAboveStartOcc p c x K ∧
        (∃ t ≤ K, (2 : ℝ) ^ (muPlusP p * (K : ℝ)) * (x : ℝ) ≤
          ((syrOddStepP p c)^[t] x : ℝ)))) ⊆ E1 ∪ E2 ∪ E3 := by
    intro x hx
    obtain ⟨hxS, hnot⟩ := Finset.mem_filter.mp hx
    by_cases h1 : maxDrawdownRatio p c x K < (2 : ℝ) ^ u
    · by_cases h2 : orbitBelowStartLastVisit p c x K < ℓ
      · have h3 : K - ℓ ≤ orbitAboveStartOcc p c x K := by
          have hsubI : Finset.Icc (ℓ + 1) K ⊆
              (Finset.Icc 1 K).filter (fun t => (x : ℝ) ≤ ((syrOddStepP p c)^[t] x : ℝ)) := by
            intro t ht; obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ht
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, ?_⟩
            by_contra hlt; push Not at hlt
            have := Finset.le_sup (f := id) (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hlt.le⟩ :
              t ∈ (Finset.Icc 1 K).filter (fun s => ((syrOddStepP p c)^[s] x : ℝ) ≤ (x : ℝ)))
            change t ≤ orbitBelowStartLastVisit p c x K at this; omega
          have := Finset.card_le_card hsubI
          rw [Nat.card_Icc] at this; unfold orbitAboveStartOcc; omega
        have h4 : ∀ t ≤ K, ((syrOddStepP p c)^[t] x : ℝ) <
            (2 : ℝ) ^ (muPlusP p * (K : ℝ)) * (x : ℝ) := by
          by_contra hn4; push Not at hn4
          obtain ⟨t, htK, hge⟩ := hn4
          exact hnot ⟨h1, h2, h3, t, htK, hge⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, h4⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hxS, by omega⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hxS, not_lt.mp h1⟩))
  have hun : ((S.filter (fun x => ¬ (maxDrawdownRatio p c x K < (2 : ℝ) ^ u ∧
        orbitBelowStartLastVisit p c x K < ℓ ∧
        K - ℓ ≤ orbitAboveStartOcc p c x K ∧
        (∃ t ≤ K, (2 : ℝ) ^ (muPlusP p * (K : ℝ)) * (x : ℝ) ≤
          ((syrOddStepP p c)^[t] x : ℝ))))).card : ℝ) ≤
      (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := by
    have hnat : (S.filter (fun x => ¬ (maxDrawdownRatio p c x K < (2 : ℝ) ^ u ∧
          orbitBelowStartLastVisit p c x K < ℓ ∧
          K - ℓ ≤ orbitAboveStartOcc p c x K ∧
          (∃ t ≤ K, (2 : ℝ) ^ (muPlusP p * (K : ℝ)) * (x : ℝ) ≤
            ((syrOddStepP p c)^[t] x : ℝ))))).card ≤ E1.card + E2.card + E3.card :=
      le_trans (Finset.card_le_card hsub) (by
        have hb := Finset.card_union_le (E1 ∪ E2) E3
        have hc' := Finset.card_union_le E1 E2
        omega)
    have hr : ((E1.card + E2.card + E3.card : ℕ) : ℝ) =
        (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := by push_cast; ring
    exact hr ▸ Nat.cast_le.mpr hnat
  have h1 := (oddShell_p_ge5_drawup_linear_and_drawdown_exp_tail (u := u) hp hp5 hc hM hK).1
  have h2 : (E2.card : ℝ) / (S.card : ℝ) ≤ rhoStarDown p ^ ℓ := by
    have := (oddShell_p_ge5_last_visit_below_exp_tail_and_moments (ℓ := ℓ - 1) (k := 1)
      hp hp5 hc hM (by omega) le_rfl hcond).1
    rwa [Nat.sub_add_cancel hℓ1] at this
  have h3 := (oddShell_p_ge5_drawup_linear_and_drawdown_exp_tail (u := u) hp hp5 hc hM hK).2 hcond
  have hdiv := div_le_div_of_nonneg_right hun hS_pos.le
  simp only [add_div] at hdiv
  linarith

end PostTaoBridge.OddCTwoSidedTubeEnvelope

/- APAF Bioinformatics | OddCTwoSidedTubeEnvelope.lean | Approved | 2026-12-28 -/
