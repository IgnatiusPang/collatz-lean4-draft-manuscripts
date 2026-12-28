/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PostTaoBridge.OddCWienerHopfPge5Renewal

/-!
# Record-Epoch Renewal Dichotomy, Carry Transfers, & Dual Foils (`PT #319` Core)

Principal module for `PT-NEXT-WIENER-HOPF-LADDER-RENEWAL-AND-EXCURSION-DICHOTOMY` (`PT #319`):

1. **`dyadicOddShell M` actual-orbit carry transfers**:
   - `oddShell_p3_actual_orbit_cl_72_73` (factor `2`, `72 / (73 * lam)`);
   - `oddShell_p_ge5_actual_orbit_desc_records` (zero carry loss for downward barrier crossings
     and first-record detection).
2. **Dual foil separation** `dual_foil_neg31_and_pos51_separation` (`3x - 1` at `x = 5`,
   `5x + 1` at `x = 13` and `x = 17`, all with `N_rec^-(K) = 0` for all `K`), explicit
   non-vacuity witnesses, and principal bundle
   **`odd_c_wiener_hopf_ladder_renewal_and_excursion_dichotomy_core`**.

**Scope limit:** Governs exact `2`-adic multiplicative ratio walks `p^t / 2^{S_t}`, finite-shell
renewal laws, and affine carry transfers on `dyadicOddShell M`. Does not exclude zero-density
divergent orbits or nontrivial cycles of `3x + 1`, and does not close the Collatz conjecture
or Wall 3 Q1.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfRecordRenewalCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCLundbergRuinSharpness
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCTwoBarrierRuinAndWald
open PostTaoBridge.OddCTwoBarrierRuinWaldAndOccupationCore
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfCramerSharpening
open PostTaoBridge.OddCWienerHopfDownwardSharpening
open PostTaoBridge.OddCWienerHopfP3Renewal
open PostTaoBridge.OddCWienerHopfPge5Renewal

/-! ## 1. All Odd `p ≥ 5` Conditioned Downward Record Tail -/
/-! ## 1. `dyadicOddShell M` Actual-Orbit Carry Transfers -/

/-- Factor-`2` actual-orbit Cramér-Lundberg `72 / (73 * lam)` bound for `3x + c` on
`dyadicOddShell M` (`M ≥ max 13 (2 * Nat.log 2 c + 6)`, `K ≤ M / 2 + 1`, `lam > 1`). -/
theorem oddShell_p3_actual_orbit_cl_72_73 {c M K : ℕ} {lam : ℝ}
    (hc : c % 2 = 1) (hM : max 13 (2 * Nat.log 2 c + 6) ≤ M) (hK : K ≤ M / 2 + 1)
    (hlam : 1 < lam) :
    (((dyadicOddShell M).filter
      (fun x : ℕ => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
        2 * lam * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ 72 / (73 * lam) := by
  have hM13 : 13 ≤ M := le_trans (le_max_left _ _) hM
  have hM1 : 1 ≤ M := by omega
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM1)
  have h3K : (3 : ℝ) ^ K ≤ lam * (2 : ℝ) ^ (M - 1) := by
    have h1 : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) := by
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by decide) hK) (three_pow_kcap_le_two_pow_pred hM13)
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (M - 1) by positivity]
  have hsub : (dyadicOddShell M).filter
        (fun x : ℕ => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          2 * lam * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) ⊆
      (dyadicOddShell M).filter
        (fun x => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t) := fun x hx => by
    obtain ⟨hxS, t, ht1, htK, hup⟩ := Finset.mem_filter.mp hx
    have htr := oddShell_p3_upward_carry_transfer hc hM (le_trans htK hK) hxS hlam.le hup
    exact Finset.mem_filter.mpr ⟨hxS, t, ht1, htK, (le_div_iff₀ (by positivity)).mp htr⟩
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hS_pos.le)
    (oddShell_p3_cramer_lundberg_72_73 hc hM1 hlam h3K)

/-- Zero-carry-loss actual-orbit downward-barrier and first-record bounds on `dyadicOddShell M`
for all odd `p ≥ 5` and all odd `c ≥ 1`. -/
theorem oddShell_p_ge5_actual_orbit_desc_records {p c M K : ℕ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M) :
    (∀ α : ℝ, 0 < α → α < 1 → (p : ℝ) ^ K ≤ α * (2 : ℝ) ^ (M - 1) →
      (((dyadicOddShell M).filter
        (fun x : ℕ => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          ((syrOddStepP p c)^[t] x : ℝ) ≤ α * (x : ℝ))).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤
        ((p : ℝ) / 2) ^ (-(thetaMinusP p)) * α ^ (thetaMinusP p)) ∧
    (1 ≤ K → (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
      (((dyadicOddShell M).filter
        (fun x : ℕ => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ))).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ uDownP p) ∧
    (∀ x ∈ dyadicOddShell M,
      (∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ ((syrOddStepP p c)^[t] x : ℝ) < (x : ℝ)) →
      1 ≤ numDescRec p c x K) := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  refine ⟨?_, ?_, ?_⟩
  · intro α hα0 hα1 hcond
    have hsub : (dyadicOddShell M).filter
          (fun x : ℕ => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
            ((syrOddStepP p c)^[t] x : ℝ) ≤ α * (x : ℝ)) ⊆
        (dyadicOddShell M).filter
          (fun x => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
            (p : ℝ) ^ t ≤ α * (2 : ℝ) ^ syrValSumP p c x t) := fun x hx => by
      obtain ⟨hxS, t, ht1, htK, hdn⟩ := Finset.mem_filter.mp hx
      have htr := oddShell_downward_carry_transfer hp hc hxS hdn
      exact Finset.mem_filter.mpr ⟨hxS, t, ht1, htK, (div_le_iff₀ (by positivity)).mp htr⟩
    have hbd : (((dyadicOddShell M).filter
        (fun x => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          (p : ℝ) ^ t ≤ α * (2 : ℝ) ^ syrValSumP p c x t)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤
        ((p : ℝ) / 2) ^ (-(thetaMinusP p)) * α ^ (thetaMinusP p) := by
      rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM]; push_cast
      rw [div_le_iff₀ (by positivity)]
      have h := p_ge5_downward_cramer_cylinder hp hp5 hc K (M - 1) (2 ^ M + 1) 1 α
        (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) hα0 hα1 hcond
      unfold GDownP at h; simp only [not_le.mpr hα1, ↓reduceIte] at h; linarith
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hS_pos.le) hbd
  · intro hK1 hcond
    have hsub : (dyadicOddShell M).filter
          (fun x : ℕ => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
            ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ)) ⊆
        (dyadicOddShell M).filter
          (fun x => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
            (p : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP p c x t) := fun x hx => by
      obtain ⟨hxS, t, ht1, htK, hdn⟩ := Finset.mem_filter.mp hx
      have htr := oddShell_downward_carry_transfer (A := 1) hp hc hxS (by linarith)
      exact Finset.mem_filter.mpr ⟨hxS, t, ht1, htK, by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ syrValSumP p c x t)).mp htr
        linarith⟩
    have hbd : (((dyadicOddShell M).filter
        (fun x => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          (p : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP p c x t)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ uDownP p := by
      have hcard_eq : ((dyadicOddShell M).filter
          (fun x => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
            (p : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP p c x t)).card =
          ((Finset.range (2 ^ (M - 1))).filter
            (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
              (p : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP p c (2 ^ M + 1 + 2 * 1 * j) t)).card :=
        oddShell_card_eq_range_filter hM _
      rw [hcard_eq, dyadicOddShell_card hM]
      have hres := (p_ge5_p_desc_closed_form_bracket hp hp5 hc hK1
        (x0 := 2 ^ M + 1) (a := 1) (R := M - 1)
        (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) hcond).2.2.2
      exact (by simpa [Nat.cast_pow, Nat.cast_ofNat] using hres)
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hS_pos.le) hbd
  · rintro x hx ⟨t, ht1, htK, hlt⟩
    unfold numDescRec
    rw [descRecFrom_pos_iff (by omega : 1 ≤ p)]
    have hmem := Finset.mem_filter.mp hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by
      exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) (Finset.mem_Ico.mp hmem.1).1
    have haff : (2 : ℝ) ^ syrValSumP p c x t * ((syrOddStepP p c)^[t] x : ℝ) =
        (p : ℝ) ^ t * (x : ℝ) + (syrTupleCP p c x t : ℝ) := by
      exact_mod_cast syr_affine_identity_general_p p c t x hp hc hmem.2
    have h1 : (p : ℝ) ^ t * (x : ℝ) < (2 : ℝ) ^ syrValSumP p c x t * (x : ℝ) := by
      have hm := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < (2 : ℝ) ^ syrValSumP p c x t)
      nlinarith [Nat.cast_nonneg (α := ℝ) (syrTupleCP p c x t)]
    exact ⟨t, ht1, htK, by simpa using lt_of_mul_lt_mul_right h1 hx_pos.le⟩

/-! ## 2. Dual Foil Separation & Explicit Non-Vacuity Witnesses -/

/-- Exact descending record counter on an arbitrary `ℕ`-orbit `f^[t] x0`. -/
def orbitDescRecCount (f : ℕ → ℕ) (x0 : ℕ) (K : ℕ) : ℕ :=
  ((Finset.Icc 1 K).filter (fun t => ∀ j < t, f^[t] x0 < f^[j] x0)).card

/-- Dual foil separation: `3x - 1` at `x = 5` (`5 ↔ 7`, max ratio `7/5`) and `5x + 1` at
`x = 13` (`13 → 33 → 83 → 13`) and `x = 17` (`17 → 43 → 27 → 17`), all with `N_rec^-(K) = 0`
for every `K : ℕ`, plus explicit non-vacuity shell witnesses. -/
theorem dual_foil_neg31_and_pos51_separation :
    (∀ t : ℕ, syrNegStep31^[t] 5 = if t % 2 = 0 then 5 else 7) ∧
    (∀ K : ℕ, orbitDescRecCount syrNegStep31 5 K = 0) ∧
    (∀ t : ℕ, ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5 ≤ 7 / 5) ∧
    (((syrOddStepP 5 1)^[1] 13 = 33 ∧ (syrOddStepP 5 1)^[2] 13 = 83 ∧ (syrOddStepP 5 1)^[3] 13 = 13) ∧
      (∀ t : ℕ, 13 ≤ (syrOddStepP 5 1)^[t] 13) ∧
      (∀ K : ℕ, orbitDescRecCount (syrOddStepP 5 1) 13 K = 0)) ∧
    (((syrOddStepP 5 1)^[1] 17 = 43 ∧ (syrOddStepP 5 1)^[2] 17 = 27 ∧ (syrOddStepP 5 1)^[3] 17 = 17) ∧
      (∀ t : ℕ, 17 ≤ (syrOddStepP 5 1)^[t] 17) ∧
      (∀ K : ℕ, orbitDescRecCount (syrOddStepP 5 1) 17 K = 0)) ∧
    (3 ^ 5 ≤ 2 ^ 8 ∧ 3 ^ 4 ≤ 2 ^ 7 ∧ 5 ^ 3 ≤ 2 ^ 7 ∧ 7 ^ 2 ≤ 2 ^ 6) := by
  have hneg_iter := neg_31_oscillation_foil_separation.1
  have hneg_zero : ∀ K : ℕ, orbitDescRecCount syrNegStep31 5 K = 0 := fun K => by
    unfold orbitDescRecCount
    rw [Finset.filter_eq_empty_iff.mpr fun t ht hall => by
      have ht1 := (Finset.mem_Icc.mp ht).1
      have h0 := hall 0 (by omega)
      rw [hneg_iter t, Function.iterate_zero, id_eq] at h0
      split_ifs at h0 <;> omega]
    rfl
  have hneg_rat : ∀ t : ℕ, ((syrNegStep31^[t] 5 : ℕ) : ℝ) / 5 ≤ 7 / 5 := fun t => by
    rw [hneg_iter t]; split_ifs <;> norm_num
  have h13_1 : syrOddStepP 5 1 13 = 33 := syrOddStepP_eq_of_factor (v := 1) (by decide) (by decide)
  have h13_2 : syrOddStepP 5 1 33 = 83 := syrOddStepP_eq_of_factor (v := 1) (by decide) (by decide)
  have h13_3 : syrOddStepP 5 1 83 = 13 := syrOddStepP_eq_of_factor (v := 5) (by decide) (by decide)
  have h13_orb : ∀ t : ℕ, (syrOddStepP 5 1)^[t] 13 =
      if t % 3 = 0 then 13 else if t % 3 = 1 then 33 else 83 := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Function.iterate_succ_apply', ih]
        by_cases h0 : t % 3 = 0
        · simp [h0, show (t + 1) % 3 = 1 by omega, h13_1]
        · by_cases h1 : t % 3 = 1
          · simp [h1, show (t + 1) % 3 = 2 by omega, h13_2]
          · simp [h0, h1, show (t + 1) % 3 = 0 by omega, h13_3]
  have h13_min : ∀ t : ℕ, 13 ≤ (syrOddStepP 5 1)^[t] 13 := fun t => by
    rw [h13_orb t]; split_ifs <;> decide
  have h13_zero : ∀ K : ℕ, orbitDescRecCount (syrOddStepP 5 1) 13 K = 0 := fun K => by
    unfold orbitDescRecCount
    rw [Finset.filter_eq_empty_iff.mpr fun t ht hall => by
      have ht1 := (Finset.mem_Icc.mp ht).1
      have h0 := hall 0 (by omega)
      have hm := h13_min t; simp only [Function.iterate_zero, id_eq] at h0; omega]
    rfl
  have h17_1 : syrOddStepP 5 1 17 = 43 := syrOddStepP_eq_of_factor (v := 1) (by decide) (by decide)
  have h17_2 : syrOddStepP 5 1 43 = 27 := syrOddStepP_eq_of_factor (v := 3) (by decide) (by decide)
  have h17_3 : syrOddStepP 5 1 27 = 17 := syrOddStepP_eq_of_factor (v := 3) (by decide) (by decide)
  have h17_orb : ∀ t : ℕ, (syrOddStepP 5 1)^[t] 17 =
      if t % 3 = 0 then 17 else if t % 3 = 1 then 43 else 27 := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Function.iterate_succ_apply', ih]
        by_cases h0 : t % 3 = 0
        · simp [h0, show (t + 1) % 3 = 1 by omega, h17_1]
        · by_cases h1 : t % 3 = 1
          · simp [h1, show (t + 1) % 3 = 2 by omega, h17_2]
          · simp [h0, h1, show (t + 1) % 3 = 0 by omega, h17_3]
  have h17_min : ∀ t : ℕ, 17 ≤ (syrOddStepP 5 1)^[t] 17 := fun t => by
    rw [h17_orb t]; split_ifs <;> decide
  have h17_zero : ∀ K : ℕ, orbitDescRecCount (syrOddStepP 5 1) 17 K = 0 := fun K => by
    unfold orbitDescRecCount
    rw [Finset.filter_eq_empty_iff.mpr fun t ht hall => by
      have ht1 := (Finset.mem_Icc.mp ht).1
      have h0 := hall 0 (by omega)
      have hm := h17_min t; simp only [Function.iterate_zero, id_eq] at h0; omega]
    rfl
  exact ⟨hneg_iter, hneg_zero, hneg_rat,
    ⟨⟨by rw [h13_orb 1]; norm_num, by rw [h13_orb 2]; norm_num, by rw [h13_orb 3]; norm_num⟩,
      h13_min, h13_zero⟩,
    ⟨⟨by rw [h17_orb 1]; norm_num, by rw [h17_orb 2]; norm_num, by rw [h17_orb 3]; norm_num⟩,
      h17_min, h17_zero⟩,
    by decide, by decide, by decide, by decide⟩

/-! ## 3. Principal `PT #319` Core Theorem Bundle -/

/-- Principal `PT #319` bundle: discounted Wiener-Hopf characteristic roots and `s → 1⁻`
dichotomy, Doob `h`-transform Markov kernels, power irrationality `p^t ≠ 2^S`, memoryless
`Geom_0(1/2)` excess law, `p = 3` Cramér-Lundberg sharpening `72/73` with
`p_asc(3) ∈ [21/32, 107/146]`, all odd `p ≥ 5` downward barrier `GDownP` and closed-form
`uDownP p < (p / 2)^(-θ_-(p)) < 1`, record-epoch renewal phase dichotomy (`p = 3` vs `p ≥ 5`),
`dyadicOddShell M` actual-orbit carry transfers, dual `3x - 1` / `5x + 1` foil separation, and
explicit non-vacuity shell witnesses. -/
theorem odd_c_wiener_hopf_ladder_renewal_and_excursion_dichotomy_core :
    ((∀ p : ℕ, 3 ≤ p → ∀ s : ℝ, 0 < s → s < 1 →
      0 < alphaMinus p s ∧ alphaMinus p s < 1 ∧ 0 < alphaPlus p s ∧
      1 - s * phiUp p (-alphaMinus p s) = 0 ∧ 1 - s * phiUp p (alphaPlus p s) = 0) ∧
      Tendsto (alphaPlus 3) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) ∧
      (∀ p : ℕ, 5 ≤ p →
        Tendsto (alphaMinus p) (nhdsWithin 1 (Set.Iio 1)) (nhds (thetaMinusP p)))) ∧
    ((∑' v : ℕ, (3 : ℝ) / (4 : ℝ) ^ (v + 1)) = 1 ∧
      (-(1 : ℝ) / 3 < 4 / 3 - Real.logb 2 3 ∧ 4 / 3 - Real.logb 2 3 < -(1 : ℝ) / 5) ∧
      (∀ p : ℕ, 5 ≤ p →
        (∑' v : ℕ, (p : ℝ) ^ (-(thetaMinusP p)) *
          (2 : ℝ) ^ (-(1 - thetaMinusP p) * ((v + 1 : ℕ) : ℝ))) = 1 ∧
        2 - (2 : ℝ) ^ (thetaMinusP p) = ((p : ℝ) / 2) ^ (-(thetaMinusP p)))) ∧
    ((∀ p t S : ℕ, p % 2 = 1 → 3 ≤ p → 1 ≤ t → p ^ t ≠ 2 ^ S) ∧
      (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ)) = 1 ∧
      (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((w : ℝ) - 1) ^ 2) = 2) ∧
    (((27 : ℝ) / 32 + (37 / 256) * cCL3 = cCL3) ∧
      (∀ c M K : ℕ, ∀ lam : ℝ, c % 2 = 1 → 1 ≤ M → 1 < lam →
        (3 : ℝ) ^ K ≤ lam * (2 : ℝ) ^ (M - 1) →
        (((dyadicOddShell M).filter (fun x => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ 72 / (73 * lam)) ∧
      (∀ c K R x0 a : ℕ, c % 2 = 1 → x0 % 2 = 1 → a % 2 = 1 → 4 ≤ K → 7 ≤ R →
        (3 : ℝ) ^ K ≤ (2 : ℝ) ^ R →
        (21 : ℝ) / 32 ≤
          (((Finset.range (2 ^ R)).filter (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
            (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t)).card : ℝ) / (2 : ℝ) ^ R ∧
        (((Finset.range (2 ^ R)).filter (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
            (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t)).card : ℝ) / (2 : ℝ) ^ R ≤
          107 / 146)) ∧
    (∀ p : ℕ, p % 2 = 1 → 5 ≤ p →
      1 / (2 : ℝ) ^ (Nat.log 2 p) < uDownP p ∧
      uDownP p < ((p : ℝ) / 2) ^ (-(thetaMinusP p)) ∧
      ((p : ℝ) / 2) ^ (-(thetaMinusP p)) < 1) ∧
    ((∀ c M K : ℕ, c % 2 = 1 → 1 ≤ M → (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
        (∀ m : ℕ, 1 ≤ m →
          (((dyadicOddShell M).filter (fun x => m ≤ numAscRec 3 c x K)).card : ℝ) /
            ((dyadicOddShell M).card : ℝ) ≤ ((107 : ℝ) / 146) ^ m) ∧
        ((∑ x ∈ dyadicOddShell M, (numAscRec 3 c x K : ℝ)) /
          ((dyadicOddShell M).card : ℝ) ≤ 107 / 39)) ∧
      (∀ K : ℕ, 1 ≤ K → (K : ℝ) / 5 < (descRenewalIter 3 K 1).1)) ∧
    ((∀ p c M K m : ℕ, ∀ α : ℝ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ M → 1 ≤ m →
        0 < α → α < 1 → (p : ℝ) ^ K ≤ α * (2 : ℝ) ^ (M - 1) →
        (((dyadicOddShell M).filter (fun x => m ≤ numDescRec p c x K ∧
            ∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ uDownP p ^ m ∧
        (((dyadicOddShell M).filter (fun x => m ≤ numDescRec p c x K)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤
          uDownP p ^ m + ((p : ℝ) / 2) ^ (-(thetaMinusP p)) * α ^ (thetaMinusP p)) ∧
      (∀ p D K : ℕ, 5 ≤ p → 1 ≤ D →
        ((Real.logb 2 (p : ℝ) - 2) / Real.logb 2 ((p : ℝ) / 2)) * (K : ℝ) ≤
          (ascRecMeanTrunc p D K 1).1)) ∧
    ((∀ c M K : ℕ, ∀ lam : ℝ, c % 2 = 1 → max 13 (2 * Nat.log 2 c + 6) ≤ M →
        K ≤ M / 2 + 1 → 1 < lam →
        (((dyadicOddShell M).filter (fun x : ℕ => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          2 * lam * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ 72 / (73 * lam)) ∧
      (∀ p c M K : ℕ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ M → 1 ≤ K →
        (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
        (((dyadicOddShell M).filter (fun x : ℕ => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ))).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ uDownP p)) ∧
    ((∀ K : ℕ, orbitDescRecCount syrNegStep31 5 K = 0) ∧
      (∀ K : ℕ, orbitDescRecCount (syrOddStepP 5 1) 13 K = 0) ∧
      (∀ K : ℕ, orbitDescRecCount (syrOddStepP 5 1) 17 K = 0) ∧
      (3 ^ 5 ≤ 2 ^ 8 ∧ 3 ^ 4 ≤ 2 ^ 7 ∧ 5 ^ 3 ≤ 2 ^ 7 ∧ 7 ^ 2 ≤ 2 ^ 6)) := by
  have hd3 := p3_doob_kernel_sum_and_drift_bracket
  have hex := descending_ladder_geom0_excess_truncation
  have hf := dual_foil_neg31_and_pos51_separation
  refine ⟨⟨fun p hp3 s hs0 hs1 =>
        let h := (wiener_hopf_discounted_roots_unique hp3).1 s hs0 hs1
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
      ((wiener_hopf_discounted_roots_unique (p := 3) (by decide)).2.1 rfl).2.1,
      fun p hp5 => ((wiener_hopf_discounted_roots_unique (by omega)).2.2 hp5).2.1⟩,
    ⟨hd3.1, hd3.2.2.1, fun p hp5 =>
        let h := p_ge5_doob_kernel_sum_and_overshoot_id hp5
        ⟨h.2.1, h.2.2.1⟩⟩,
    ⟨fun _ _ _ hp hp3 ht => (odd_pow_ne_two_pow hp hp3 ht).1, hex.2.1, hex.2.2.2.1⟩,
    ⟨gCL3_superharmonic_all_lam.1,
      fun _ _ _ _ hc hM hlam hcond => oddShell_p3_cramer_lundberg_72_73 hc hM hlam hcond,
      fun _ _ _ _ _ hc hx0 ha hK4 hR7 hcond =>
        let h := p3_p_asc_two_sided_bracket hc hx0 ha hcond
        ⟨h.2.1 hK4 hR7, h.1⟩⟩,
    fun p hp hp5 => (uDownP_sum_id_and_strict_bounds hp hp5).2,
    ⟨fun _ _ _ hc hM hcond => (p3_asc_record_geom_tail_and_mean hc).2 _ _ hM hcond,
      fun _ hK => (p3_desc_record_linear_renewal_lower hK).2.2⟩,
    ⟨fun _ _ _ _ _ _ hp hp5 hc hM hm1 hα0 hα1 hcond =>
        (p_ge5_desc_record_geom_tail_and_shell_bound hp hp5 hc).2.1 _ _ _ _ hM hm1 hα0 hα1 hcond,
      fun _ _ _ hp5 hD => (p_ge5_asc_record_linear_renewal_lower hp5).2.2 _ _ hD⟩,
    ⟨fun _ _ _ _ hc hM hK hlam => oddShell_p3_actual_orbit_cl_72_73 hc hM hK hlam,
      fun _ _ _ _ hp hp5 hc hM hK1 hcond =>
        (oddShell_p_ge5_actual_orbit_desc_records hp hp5 hc hM).2.1 hK1 hcond⟩,
    ⟨hf.2.1, hf.2.2.2.1.2.2, hf.2.2.2.2.1.2.2, hf.2.2.2.2.2⟩⟩

end PostTaoBridge.OddCWienerHopfRecordRenewalCore

/- APAF Bioinformatics | OddCWienerHopfRecordRenewalCore.lean | Approved | 2026-12-28 -/
