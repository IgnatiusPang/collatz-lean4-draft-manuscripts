/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PostTaoBridge.OddCWienerHopfDownwardSharpening
import PostTaoBridge.OddCTwoBarrierRuinWaldAndOccupationCore

/-!
# Strict Record Counters & `p = 3` Renewal Laws (`PT #319` Part 3)

Builds on `OddCWienerHopfDownwardSharpening` and `OddCTwoBarrierRuinWaldAndOccupationCore`:

1. **Exact strict ascending/descending record counters** `ascRecFrom`, `numAscRec`,
   `descRecFrom`, `numDescRec` with threshold-hit equivalences and `geom_Icc_pow_le`.
2. **`p = 3` geometric ascending record tail and mean** `p3_asc_record_geom_tail_and_mean`:
   joint finite-shell induction proving `P(N_rec^+(K) ≥ m) ≤ (107/146)^m` and
   `E[N_rec^+(K)] ≤ 107/39` under `3^K ≤ 2^(M - 1)`.
3. **`p = 3` linear descending renewal lower bound** `p3_desc_record_linear_renewal_lower`:
   `E[N_rec^-(K)] ≥ (negMu3 / 2) * K > K / 5` via exact `descRenewalIter`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfP3Renewal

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

/-! ## 1. Strict Record Counters & Geometric Mean Helper -/

/-- Number of strict ascending records above barrier `lam` over `K` steps from `x`. -/
noncomputable def ascRecFrom (p c x : ℕ) (lam : ℝ) : ℕ → ℕ
  | 0 => 0
  | K + 1 =>
      let v := padicValNat 2 (p * x + c)
      let lam' := lam * (2 : ℝ) ^ v / (p : ℝ)
      if lam' < 1 then 1 + ascRecFrom p c (syrOddStepP p c x) 1 K
      else ascRecFrom p c (syrOddStepP p c x) lam' K

/-- Strict ascending record count `N_rec^+(K)` starting from barrier `1`. -/
noncomputable def numAscRec (p c x K : ℕ) : ℕ := ascRecFrom p c x 1 K

/-- Number of strict descending records below barrier `lam` over `K` steps from `x`. -/
noncomputable def descRecFrom (p c x : ℕ) (lam : ℝ) : ℕ → ℕ
  | 0 => 0
  | K + 1 =>
      let v := padicValNat 2 (p * x + c)
      let lam' := lam * (2 : ℝ) ^ v / (p : ℝ)
      if 1 < lam' then 1 + descRecFrom p c (syrOddStepP p c x) 1 K
      else descRecFrom p c (syrOddStepP p c x) lam' K

/-- Strict descending record count `N_rec^-(K)` starting from barrier `1`. -/
noncomputable def numDescRec (p c x K : ℕ) : ℕ := descRecFrom p c x 1 K

lemma ascRecFrom_pos_iff {p c : ℕ} (hp : 1 ≤ p) :
    ∀ (K x : ℕ) (lam : ℝ),
      1 ≤ ascRecFrom p c x lam K ↔
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ lam * (2 : ℝ) ^ syrValSumP p c x t < (p : ℝ) ^ t
  | 0, _, _ => by simp [ascRecFrom]
  | K + 1, x, lam => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      simp only [ascRecFrom]
      by_cases hlt : lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ) < 1
      · simp only [hlt, ↓reduceIte]
        refine ⟨fun _ => ⟨1, by decide, by omega, ?_⟩, fun _ => by omega⟩
        simp only [syrValSumP, add_zero, pow_one]
        exact (div_lt_one hp_pos).mp hlt
      · simp only [hlt, ↓reduceIte]
        rw [ascRecFrom_pos_iff hp K (syrOddStepP p c x) _]
        constructor
        · rintro ⟨t', ht1, htK, hlt'⟩
          refine ⟨t' + 1, by omega, by omega, ?_⟩
          simp only [syrValSumP, pow_add, pow_succ']
          have h1 : lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ) *
              (2 : ℝ) ^ syrValSumP p c (syrOddStepP p c x) t' < (p : ℝ) ^ t' := hlt'
          rw [div_mul_eq_mul_div, div_lt_iff₀ hp_pos] at h1
          linarith
        · rintro ⟨t, ht1, htK, hlt'⟩
          have ht2 : 2 ≤ t := by
            by_contra h1; have : t = 1 := by omega
            subst this; simp only [syrValSumP, add_zero, pow_one] at hlt'
            exact hlt ((div_lt_one hp_pos).mpr hlt')
          refine ⟨t - 1, by omega, by omega, ?_⟩
          have hS : syrValSumP p c x t =
              padicValNat 2 (p * x + c) + syrValSumP p c (syrOddStepP p c x) (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, syrValSumP]
          rw [hS, pow_add] at hlt'
          conv_rhs at hlt' => rw [show t = (t - 1) + 1 by omega, pow_succ']
          rw [div_mul_eq_mul_div, div_lt_iff₀ hp_pos]; linarith

lemma descRecFrom_pos_iff {p c : ℕ} (hp : 1 ≤ p) :
    ∀ (K x : ℕ) (lam : ℝ),
      1 ≤ descRecFrom p c x lam K ↔
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧ (p : ℝ) ^ t < lam * (2 : ℝ) ^ syrValSumP p c x t
  | 0, _, _ => by simp [descRecFrom]
  | K + 1, x, lam => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      simp only [descRecFrom]
      by_cases hgt : 1 < lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)
      · simp only [hgt, ↓reduceIte]
        refine ⟨fun _ => ⟨1, by decide, by omega, ?_⟩, fun _ => by omega⟩
        simp only [syrValSumP, add_zero, pow_one]
        exact (one_lt_div hp_pos).mp hgt
      · simp only [hgt, ↓reduceIte]
        rw [descRecFrom_pos_iff hp K (syrOddStepP p c x) _]
        constructor
        · rintro ⟨t', ht1, htK, hgt'⟩
          refine ⟨t' + 1, by omega, by omega, ?_⟩
          simp only [syrValSumP, pow_add, pow_succ']
          rw [div_mul_eq_mul_div, lt_div_iff₀ hp_pos] at hgt'; linarith
        · rintro ⟨t, ht1, htK, hgt'⟩
          have ht2 : 2 ≤ t := by
            by_contra h1; have : t = 1 := by omega
            subst this; simp only [syrValSumP, add_zero, pow_one] at hgt'
            exact hgt ((one_lt_div hp_pos).mpr hgt')
          refine ⟨t - 1, by omega, by omega, ?_⟩
          have hS : syrValSumP p c x t =
              padicValNat 2 (p * x + c) + syrValSumP p c (syrOddStepP p c x) (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, syrValSumP]
          rw [hS, pow_add] at hgt'
          conv_lhs at hgt' => rw [show t = (t - 1) + 1 by omega, pow_succ']
          rw [div_mul_eq_mul_div, lt_div_iff₀ hp_pos]; linarith

private lemma sum_tail_nat_eq_sum_count {α : Type*} (S : Finset α) (f : α → ℕ) (K : ℕ)
    (hbd : ∀ x ∈ S, f x ≤ K) :
    ∑ x ∈ S, (f x : ℝ) = ∑ m ∈ Finset.Icc 1 K, ((S.filter (fun x => m ≤ f x)).card : ℝ) := by
  have hi : ∀ x ∈ S, (f x : ℝ) = ∑ m ∈ Finset.Icc 1 K, if m ≤ f x then (1 : ℝ) else 0 := fun x hx => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have heq : (Finset.Icc 1 K).filter (fun m => m ≤ f x) = Finset.Icc 1 (f x) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
      have := hbd x hx; omega
    rw [heq, Nat.card_Icc]; simp
  rw [Finset.sum_congr rfl hi, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma ascRecFrom_le_steps (p c x : ℕ) (lam : ℝ) : ∀ K : ℕ, ascRecFrom p c x lam K ≤ K
  | 0 => le_rfl
  | K + 1 => by
      simp only [ascRecFrom]
      split_ifs
      · have := ascRecFrom_le_steps p c (syrOddStepP p c x) 1 K; omega
      · have := ascRecFrom_le_steps p c (syrOddStepP p c x) (lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)) K; omega

lemma geom_Icc_pow_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, ρ ^ m ≤ ρ / (1 - ρ) := by
  have heq : ∑ m ∈ Finset.Icc 1 K, ρ ^ m = ρ * ∑ j ∈ Finset.range K, ρ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - 1)
      (fun m hm => by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun _ h1' _ h2' _ => by simp only [Finset.mem_Icc] at h1' h2'; omega)
      (fun j hj => ⟨j + 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega, by omega⟩)
      (fun m hm => by rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1])
  rw [heq, geom_sum_eq h1.ne,
    show (ρ ^ K - 1) / (ρ - 1) = (1 - ρ ^ K) / (1 - ρ) by
      field_simp [show 1 - ρ ≠ 0 by linarith, show ρ - 1 ≠ 0 by linarith]; ring]
  calc ρ * ((1 - ρ ^ K) / (1 - ρ))
      ≤ ρ * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 K]) (by linarith)) h0
    _ = ρ / (1 - ρ) := by ring

/-! ## 2. `p = 3` Geometric Ascending Record Tail & Linear Descending Renewal -/

/-- Joint barrier for `p = 3` strict ascending records: `107/146` at `lam ≤ 1`, `GCL3 lam` above. -/
noncomputable def Gasc3 (lam : ℝ) : ℝ :=
  if lam ≤ 1 then 107 / 146 else GCL3 lam

private lemma Gasc3_le_GCL3 {lam : ℝ} : Gasc3 lam ≤ GCL3 lam := by
  unfold Gasc3 GCL3
  split_ifs <;> norm_num

/-- Joint finite-shell induction for `p = 3` strict ascending records:
`P(N_rec^+(K) ≥ m) ≤ (107/146)^m` and `E[N_rec^+(K)] ≤ 107/39` under `3^K ≤ 2^(M - 1)`. -/
theorem p3_asc_record_geom_tail_and_mean {c : ℕ} (hc : c % 2 = 1) :
    (∀ (K R x0 a m : ℕ) (lam : ℝ),
      x0 % 2 = 1 → a % 2 = 1 → 1 ≤ m → 1 ≤ lam → (3 : ℝ) ^ K ≤ lam * (2 : ℝ) ^ R →
      (((Finset.range (2 ^ R)).filter
        (fun j => m ≤ ascRecFrom 3 c (x0 + 2 * a * j) lam K)).card : ℝ) ≤
        (2 : ℝ) ^ R * Gasc3 lam * ((107 : ℝ) / 146) ^ (m - 1)) ∧
    (∀ (M K : ℕ), 1 ≤ M → (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
      (∀ m : ℕ, 1 ≤ m →
        (((dyadicOddShell M).filter (fun x => m ≤ numAscRec 3 c x K)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ ((107 : ℝ) / 146) ^ m) ∧
      ((∑ x ∈ dyadicOddShell M, (numAscRec 3 c x K : ℝ)) /
        ((dyadicOddShell M).card : ℝ) ≤ 107 / 39)) := by
  have hjoint : ∀ (K R x0 a m : ℕ) (lam : ℝ),
      x0 % 2 = 1 → a % 2 = 1 → 1 ≤ m → 1 ≤ lam → (3 : ℝ) ^ K ≤ lam * (2 : ℝ) ^ R →
      (((Finset.range (2 ^ R)).filter
        (fun j => m ≤ ascRecFrom 3 c (x0 + 2 * a * j) lam K)).card : ℝ) ≤
        (2 : ℝ) ^ R * Gasc3 lam * ((107 : ℝ) / 146) ^ (m - 1) := by
    intro K
    induction K with
    | zero =>
        intro R _ _ m lam _ _ hm1 hlam _
        rw [Finset.filter_eq_empty_iff.mpr fun j _ h => by simp [ascRecFrom] at h; omega]
        simp only [Finset.card_empty, Nat.cast_zero]
        have hG0 : 0 ≤ Gasc3 lam := by
          unfold Gasc3; split_ifs; norm_num; exact (GCL3_bounds (by linarith)).1
        positivity
    | succ K ih =>
        intro R x0 a m lam hx0 ha hm1 hlam hcond
        by_cases hm_eq1 : m = 1
        · subst hm_eq1; simp only [Nat.sub_self, pow_zero, mul_one]
          have hsub : (Finset.range (2 ^ R)).filter
                (fun j => 1 ≤ ascRecFrom 3 c (x0 + 2 * a * j) lam (K + 1)) ⊆
              (Finset.range (2 ^ R)).filter
                (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K + 1 ∧
                  lam * (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t ≤ (3 : ℝ) ^ t) := fun j hj => by
            obtain ⟨hjR, hp⟩ := Finset.mem_filter.mp hj
            obtain ⟨t, ht1, htK, hlt⟩ := (ascRecFrom_pos_iff (by decide) (K + 1) _ lam).mp hp
            exact Finset.mem_filter.mpr ⟨hjR, t, ht1, htK, hlt.le⟩
          have hle_c := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hsub)
          by_cases hl1 : lam ≤ 1
          · have hlam_eq : lam = 1 := le_antisymm hl1 hlam
            subst hlam_eq; unfold Gasc3; simp only [le_refl, ↓reduceIte]
            have hbd := (p3_p_asc_two_sided_bracket hc hx0 ha (by simpa using hcond)).1
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R)).mp hbd
            simp only [one_mul] at hle_c; linarith
          · push Not at hl1; unfold Gasc3; simp only [not_le.mpr hl1, ↓reduceIte]
            exact le_trans hle_c (p3_cramer_lundberg_72_73_cylinder hc (K + 1) R x0 a lam hx0 ha hl1 hcond)
        · have hm2 : 2 ≤ m := by omega
          set S := (Finset.range (2 ^ R)).filter
            (fun j => m ≤ ascRecFrom 3 c (x0 + 2 * a * j) lam (K + 1))
          have hpart : S ⊆ (Finset.Icc 1 R).biUnion
              (fun v => S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)) := by
            intro j hj
            have hodd : (x0 + 2 * a * j) % 2 = 1 := by
              rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
            have hv1 := (syrOddStepP_spec (p := 3) (by decide) hc hodd).1
            have hv_le : padicValNat 2 (3 * (x0 + 2 * a * j) + c) ≤ R := by
              by_contra hgt
              obtain ⟨_, hmj⟩ := Finset.mem_filter.mp hj
              obtain ⟨t, ht1, htK, hlt⟩ :=
                (ascRecFrom_pos_iff (p := 3) (c := c) (by decide) (K + 1) (x0 + 2 * a * j) lam).mp
                  (by omega : 1 ≤ ascRecFrom 3 c (x0 + 2 * a * j) lam (K + 1))
              have hS_ge := valsum_ge_of_first_ge (p := 3) (c := c) (R := R) (by decide) hc hodd ht1 (by omega)
              have h2_gt : (2 : ℝ) ^ R < (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) t :=
                pow_lt_pow_right₀ (by norm_num) (by omega)
              have h3_le : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) htK
              push_cast at hlt; nlinarith
            exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_Icc.mpr ⟨hv1, hv_le⟩, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
          obtain ⟨hfib, _⟩ := two_adic_step_partition (p := 3) (c := c) (x0 := x0) (a := a)
            (R := R) (by decide) hc hx0 ha
          have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
              ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
                (2 : ℝ) ^ R * ((107 : ℝ) / 146) ^ (m - 1) *
                  (if lam = 1 then
                    (if v = 1 then (1 : ℝ) / 2
                      else if v = 2 then (1 : ℝ) / 4 * (50 / 73)
                      else (3 : ℝ) / (4 : ℝ) ^ v * cCL3)
                  else (3 : ℝ) / (4 : ℝ) ^ v * gCL3 (lam * (2 : ℝ) ^ v / 3) / lam) := fun v hv => by
            obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
            obtain ⟨yv, hyv_odd, f, hf_map, hf_surj⟩ := hfib v hv
            set lam' : ℝ := lam * (2 : ℝ) ^ v / 3
            have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) := by
              rw [← pow_add, Nat.add_sub_of_le hvR]
            have h4v : (4 : ℝ) ^ v = (2 : ℝ) ^ v * (2 : ℝ) ^ v := by rw [← mul_pow]; norm_num
            by_cases hrec : lam' < 1
            · have hv_eq1 : v = 1 := by
                by_contra hne
                have h2v : (4 : ℝ) ≤ (2 : ℝ) ^ v :=
                  le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by omega))
                dsimp [lam'] at hrec; nlinarith
              subst hv_eq1
              have hlam_lt : lam < 3 / 2 := by dsimp [lam'] at hrec; norm_num at hrec; linarith
              have hcond1 : (3 : ℝ) ^ K ≤ 1 * (2 : ℝ) ^ (R - 1) := by
                rw [pow_succ'] at hcond; rw [h2R, pow_one] at hcond
                have h2pos : (0 : ℝ) < (2 : ℝ) ^ (R - 1) := by positivity
                nlinarith
              have hsub_f : S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = 1) ⊆
                  ((Finset.range (2 ^ (R - 1))).filter
                    (fun q => m - 1 ≤ ascRecFrom 3 c (yv + 2 * (3 * a) * q) 1 K)).image f := by
                intro j hj
                obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
                obtain ⟨hjR, hmj⟩ := Finset.mem_filter.mp hjS
                obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp hjR) hvj
                have hstep := (hf_map q hq).2.2; rw [hfq] at hstep
                refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, ?_⟩, hfq⟩
                simp only [ascRecFrom, hvj, hstep] at hmj
                have hrec' : lam * (2 : ℝ) ^ 1 / ((3 : ℕ) : ℝ) < 1 := by dsimp [lam'] at hrec; simpa using hrec
                simp only [hrec', ↓reduceIte] at hmj; omega
              have hcard_r : ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = 1)).card : ℝ) ≤
                  (((Finset.range (2 ^ (R - 1))).filter
                    (fun q => m - 1 ≤ ascRecFrom 3 c (yv + 2 * (3 * a) * q) 1 K)).card : ℝ) :=
                Nat.cast_le.mpr (le_trans (Finset.card_le_card hsub_f) Finset.card_image_le)
              have hih := ih (R - 1) yv (3 * a) (m - 1) 1 hyv_odd (by rw [Nat.mul_mod, ha])
                (by omega) le_rfl hcond1
              have hG1 : Gasc3 1 = 107 / 146 := by unfold Gasc3; simp
              have hpow_m : (107 : ℝ) / 146 * ((107 : ℝ) / 146) ^ (m - 1 - 1) =
                  ((107 : ℝ) / 146) ^ (m - 1) := by
                conv_rhs => rw [show m - 1 = (m - 1 - 1) + 1 by omega, pow_succ']
              rw [hG1, mul_assoc, hpow_m] at hih
              have hbd1 := le_trans hcard_r hih
              split_ifs with heq1 hv1' hv2'
              · rw [h2R, pow_one] at *; linarith
              · exact absurd rfl hv1'
              · exact absurd rfl hv1'
              · have hgv : gCL3 (lam * (2 : ℝ) ^ 1 / 3) = lam * 2 / 3 := by
                  unfold gCL3; simp only [(by dsimp [lam'] at hrec; norm_num at hrec ⊢; linarith :
                    lam * (2 : ℝ) ^ 1 / 3 ≤ 1), ↓reduceIte]; ring
                rw [hgv, h2R]; norm_num; field_simp [show lam ≠ 0 by linarith]; linarith
            · push Not at hrec
              have hcond' : (3 : ℝ) ^ K ≤ lam' * (2 : ℝ) ^ (R - v) := by
                dsimp [lam']; rw [div_mul_eq_mul_div, mul_assoc, ← h2R,
                  le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
                rw [pow_succ'] at hcond; linarith
              have hsub_f : S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v) ⊆
                  ((Finset.range (2 ^ (R - v))).filter
                    (fun q => m ≤ ascRecFrom 3 c (yv + 2 * (3 * a) * q) lam' K)).image f := by
                intro j hj
                obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
                obtain ⟨hjR, hmj⟩ := Finset.mem_filter.mp hjS
                obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp hjR) hvj
                have hstep := (hf_map q hq).2.2; rw [hfq] at hstep
                refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, ?_⟩, hfq⟩
                simp only [ascRecFrom, hvj, hstep] at hmj
                have hrec' : ¬ (lam * (2 : ℝ) ^ v / ((3 : ℕ) : ℝ) < 1) := by
                  dsimp [lam'] at hrec; simpa using not_lt.mpr hrec
                simp only [hrec', ↓reduceIte] at hmj; exact hmj
              have hcard_r : ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
                  (((Finset.range (2 ^ (R - v))).filter
                    (fun q => m ≤ ascRecFrom 3 c (yv + 2 * (3 * a) * q) lam' K)).card : ℝ) :=
                Nat.cast_le.mpr (le_trans (Finset.card_le_card hsub_f) Finset.card_image_le)
              have hih := ih (R - v) yv (3 * a) m lam' hyv_odd (by rw [Nat.mul_mod, ha])
                hm1 hrec hcond'
              have hbd := le_trans hcard_r hih
              have hG_le : Gasc3 lam' ≤ GCL3 lam' := Gasc3_le_GCL3
              split_ifs with heq1 hv1' hv2'
              · subst heq1; subst hv1'; dsimp [lam'] at hrec; norm_num at hrec
              · subst heq1; subst hv2'
                have hG43 : Gasc3 lam' = 50 / 73 := by
                  have h43 : lam' = 4 / 3 := by dsimp [lam']; norm_num
                  unfold Gasc3; rw [h43]; simp only [show ¬ ((4 : ℝ) / 3 ≤ 1) by norm_num, ↓reduceIte]
                  exact (GCL3_bounds (x := 4 / 3) (by norm_num)).2.2.2
                rw [hG43] at hbd; rw [h2R]; norm_num at hbd ⊢; linarith
              · subst heq1
                have hlam'_gt1 : 1 < lam' := by
                  dsimp [lam']
                  have : (8 : ℝ) ≤ (2 : ℝ) ^ v :=
                    le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 3) (pow_le_pow_right₀ (by norm_num) (by omega))
                  linarith
                have hG_c := le_trans hG_le ((GCL3_bounds (by linarith)).2.2.1 hlam'_gt1)
                have halg : (2 : ℝ) ^ (R - v) * (cCL3 / lam') =
                    (2 : ℝ) ^ R * ((3 : ℝ) / (4 : ℝ) ^ v * cCL3) := by
                  rw [h2R, h4v]; dsimp [lam']; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
                have h1 := mul_le_mul_of_nonneg_left hG_c (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (R - v))
                have h2 := mul_le_mul_of_nonneg_right (le_trans h1 halg.le)
                  (by positivity : (0 : ℝ) ≤ ((107 : ℝ) / 146) ^ (m - 1))
                linarith
              · have hG_eq : GCL3 lam' = gCL3 lam' / lam' := by
                  unfold GCL3 gCL3; split_ifs with h' <;>
                    first | exact (div_self (by linarith : lam' ≠ 0)).symm | rfl
                have hG_c : Gasc3 lam' ≤ gCL3 lam' / lam' := hG_eq ▸ hG_le
                have halg : (2 : ℝ) ^ (R - v) * (gCL3 lam' / lam') =
                    (2 : ℝ) ^ R * ((3 : ℝ) / (4 : ℝ) ^ v * gCL3 lam' / lam) := by
                  rw [h2R, h4v]; dsimp [lam']
                  field_simp [show lam ≠ 0 by linarith, (by positivity : (2 : ℝ) ^ v ≠ 0)]
                have h1 := mul_le_mul_of_nonneg_left hG_c (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (R - v))
                have h2 := mul_le_mul_of_nonneg_right (le_trans h1 halg.le)
                  (by positivity : (0 : ℝ) ≤ ((107 : ℝ) / 146) ^ (m - 1))
                linarith
          have hbi : (S.card : ℝ) ≤ ∑ v ∈ Finset.Icc 1 R,
              ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hpart) Finset.card_biUnion_le
          have hsum_bd := le_trans hbi (Finset.sum_le_sum hfib_bd)
          rw [← Finset.mul_sum] at hsum_bd
          by_cases heq1 : lam = 1
          · subst heq1; simp only [↓reduceIte] at hsum_bd
            have hG1 : Gasc3 1 = 107 / 146 := by unfold Gasc3; simp
            rw [hG1]
            have hsum_107 : ∑ v ∈ Finset.Icc 1 R,
                (if v = 1 then (1 : ℝ) / 2 else if v = 2 then (1 : ℝ) / 4 * (50 / 73)
                  else (3 : ℝ) / (4 : ℝ) ^ v * cCL3) ≤ 107 / 146 := by
              by_cases hR0 : R = 0
              · subst hR0; simp; norm_num
              · by_cases hR1 : R = 1
                · subst hR1; simp [Finset.Icc_self]; norm_num
                · have hR2 : 2 ≤ R := by omega
                  have hsp : Finset.Icc 1 R = {1, 2} ∪ Finset.Icc 3 R := by
                    ext v; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
                      Finset.mem_singleton]; omega
                  rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
                    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega),
                    Finset.sum_pair (by decide : 1 ≠ 2)]
                  have ht : ∑ v ∈ Finset.Icc 3 R,
                      (if v = 1 then (1 : ℝ) / 2 else if v = 2 then (1 : ℝ) / 4 * (50 / 73)
                        else (3 : ℝ) / (4 : ℝ) ^ v * cCL3) =
                      (∑ v ∈ Finset.Icc 3 R, (3 : ℝ) / (4 : ℝ) ^ v) * cCL3 := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v hv => ?_
                    have hv3 : 3 ≤ v := (Finset.mem_Icc.mp hv).1
                    simp [show v ≠ 1 by omega, show v ≠ 2 by omega]
                  rw [ht, geom_three_fourth_tail_sum hR2]
                  simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide]; unfold cCL3
                  nlinarith [show (0 : ℝ) ≤ 1 / (4 : ℝ) ^ R by positivity]
            calc (S.card : ℝ) ≤ (2 : ℝ) ^ R * ((107 : ℝ) / 146) ^ (m - 1) * (107 / 146) :=
                  le_trans hsum_bd (mul_le_mul_of_nonneg_left hsum_107 (by positivity))
              _ = _ := by ring
          · have hlam_gt1 : 1 < lam := lt_of_le_of_ne hlam (Ne.symm heq1)
            simp only [heq1, ↓reduceIte] at hsum_bd
            have hG_lam : Gasc3 lam = gCL3 lam / lam := by
              unfold Gasc3 GCL3; simp [not_le.mpr hlam_gt1]
            rw [hG_lam]
            by_cases hR_ok : R ≥ 2 ∨ (R ≥ 1 ∧ (lam < 108 / 73 ∨ 3 / 2 < lam)) ∨ 9 / 4 < lam
            · have hsup := gCL3_superharmonic_all_lam.2.2 lam hlam_gt1 R hR_ok
              have hdiv_s : ∑ v ∈ Finset.Icc 1 R, (3 : ℝ) / (4 : ℝ) ^ v * gCL3 (lam * (2 : ℝ) ^ v / 3) / lam ≤
                  gCL3 lam / lam := by
                rw [← Finset.sum_div]
                exact div_le_div_of_nonneg_right
                  (by have : (0 : ℝ) ≤ (1 / (4 : ℝ) ^ R) * cCL3 := by unfold cCL3; positivity
                      linarith) (by linarith)
              calc (S.card : ℝ) ≤ (2 : ℝ) ^ R * ((107 : ℝ) / 146) ^ (m - 1) * (gCL3 lam / lam) :=
                    le_trans hsum_bd (mul_le_mul_of_nonneg_left hdiv_s (by positivity))
                _ = _ := by ring
            · have hR1 : R ≤ 1 := by omega
              have hlam_hi : lam ≤ 3 / 2 := by
                by_contra hgt; push Not at hgt
                by_cases hR0 : R = 0
                · subst hR0; simp at hcond
                  have : (3 : ℝ) ≤ (3 : ℝ) ^ (K + 1) :=
                    le_trans (by norm_num : (3 : ℝ) ≤ 3 ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega))
                  exact hR_ok (Or.inr (Or.inr (by linarith)))
                · exact hR_ok (Or.inr (Or.inl ⟨by omega, Or.inr hgt⟩))
              have hK0 : K = 0 := by
                by_contra hne
                have h9 : (9 : ℝ) ≤ (3 : ℝ) ^ (K + 1) :=
                  le_trans (by norm_num : (9 : ℝ) ≤ 3 ^ 2) (pow_le_pow_right₀ (by norm_num) (by omega))
                have h2R : (2 : ℝ) ^ R ≤ 2 :=
                  le_trans (pow_le_pow_right₀ (by norm_num) hR1) (by norm_num)
                nlinarith
              subst hK0
              have hemp : S = ∅ := Finset.filter_eq_empty_iff.mpr fun j _ h => by
                have := ascRecFrom_le_steps 3 c (x0 + 2 * a * j) lam 1
                change ascRecFrom 3 c (x0 + 2 * a * j) lam 1 ≥ m at h; omega
              rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]
              have hgnn := (gCL3_bounds (by linarith : 0 < lam)).1
              positivity
  refine ⟨hjoint, fun M K hM hcond => ?_⟩
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have htail : ∀ m : ℕ, 1 ≤ m →
      (((dyadicOddShell M).filter (fun x => m ≤ numAscRec 3 c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ ((107 : ℝ) / 146) ^ m := fun m hm1 => by
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM]
    rw [div_le_iff₀ (by positivity)]
    have hbd := hjoint K (M - 1) (2 ^ M + 1) 1 m 1
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) hm1 le_rfl (by linarith)
    have hG1 : Gasc3 1 = 107 / 146 := by unfold Gasc3; simp
    rw [hG1] at hbd
    have hpow : (107 : ℝ) / 146 * ((107 : ℝ) / 146) ^ (m - 1) = ((107 : ℝ) / 146) ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have heq_f : ((Finset.range (2 ^ (M - 1))).filter
        (fun x => m ≤ numAscRec 3 c (2 ^ M + 1 + 2 * x) K)).card =
        ((Finset.range (2 ^ (M - 1))).filter
        (fun j => m ≤ ascRecFrom 3 c (2 ^ M + 1 + 2 * 1 * j) 1 K)).card :=
      Finset.card_bij (fun j _ => j)
        (fun j hj => by simpa only [Finset.mem_filter, numAscRec, mul_one] using Finset.mem_filter.mp hj)
        (fun _ _ _ _ h => h)
        (fun j hj => ⟨j, Finset.mem_filter.mpr (by simpa only [numAscRec, mul_one] using Finset.mem_filter.mp hj), rfl⟩)
    rw [heq_f]
    calc _ ≤ (2 : ℝ) ^ (M - 1) * ((107 : ℝ) / 146 * ((107 : ℝ) / 146) ^ (m - 1)) := by linarith
      _ = ((107 : ℝ) / 146) ^ m * ((2 ^ (M - 1) : ℕ) : ℝ) := by rw [hpow, mul_comm]; push_cast; rfl
  refine ⟨htail, ?_⟩
  rw [sum_tail_nat_eq_sum_count (dyadicOddShell M) (fun x => numAscRec 3 c x K) K
    (fun x _ => ascRecFrom_le_steps 3 c x 1 K), Finset.sum_div]
  calc ∑ m ∈ Finset.Icc 1 K,
        (((dyadicOddShell M).filter (fun x => m ≤ numAscRec 3 c x K)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 K, ((107 : ℝ) / 146) ^ m :=
          Finset.sum_le_sum fun m hm => htail m (Finset.mem_Icc.mp hm).1
    _ ≤ ((107 : ℝ) / 146) / (1 - 107 / 146) := geom_Icc_pow_le (by norm_num) (by norm_num) K
    _ = 107 / 39 := by norm_num

/-- Exact `Geom(1/2)` descending renewal recursion `(E[N_rec^-(K)], E[-log_2 M_K])`
starting at ratio `α = R_0 / M_0 ≥ 1`. -/
noncomputable def descRenewalIter (p : ℕ) : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (0, 0)
  | K + 1, α =>
      let ks := kLo p α 1
      let w := (1 / 2 : ℝ) ^ (ks - 1)
      let r0 := α * (p : ℝ) / (2 : ℝ) ^ ks
      let stRec := descRenewalIter p K 1
      let stay := Finset.Icc 1 (ks - 1)
      (w * (1 + stRec.1) +
        ∑ v ∈ stay, (1 / 2 : ℝ) ^ v * (descRenewalIter p K (α * (p : ℝ) / (2 : ℝ) ^ v)).1,
       w * (Real.logb 2 (1 / r0) + 1 + stRec.2) +
        ∑ v ∈ stay, (1 / 2 : ℝ) ^ v * (descRenewalIter p K (α * (p : ℝ) / (2 : ℝ) ^ v)).2)

private lemma descRenewalIter_neg_logR_le (K : ℕ) :
    ∀ α : ℝ, 1 ≤ α → (K : ℝ) * negMu3 - Real.logb 2 α ≤ (descRenewalIter 3 K α).2 := by
  induction K with
  | zero =>
      intro α hα; simp only [descRenewalIter, Nat.cast_zero, zero_mul, zero_sub]
      linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hα]
  | succ K ih =>
      intro α hα
      have hα_pos : 0 < α := by linarith
      set ks := kLo 3 α 1
      set w := (1 / 2 : ℝ) ^ (ks - 1)
      set r0 := α * (3 : ℝ) / (2 : ℝ) ^ ks
      have hks : 2 ≤ ks ∧ α * 3 / (2 : ℝ) ^ ks ≤ 1 ∧ 1 / 2 < α * 3 / (2 : ℝ) ^ ks ∧
          (∀ v : ℕ, 1 ≤ v → v < ks → 1 < α * 3 / (2 : ℝ) ^ v) ∧
          (∀ v : ℕ, ks ≤ v → α * 3 / (2 : ℝ) ^ v ≤ 1) := by
        by_cases hgt1 : 1 < α
        · exact kLo_spec (p := 3) (by decide) one_pos hgt1
        · have heq : α = 1 := le_antisymm (not_lt.mp hgt1) hα; subst heq
          have hex : ∃ v : ℕ, 1 ≤ v ∧ 1 * (3 : ℝ) / (2 : ℝ) ^ v ≤ 1 := ⟨2, by decide, by norm_num⟩
          have hk_eq : kLo 3 1 1 = Nat.find hex := by
            unfold kLo
            simp only [show ∃ v : ℕ, 1 ≤ v ∧ 1 * ((3 : ℕ) : ℝ) / (2 : ℝ) ^ v ≤ 1 by
              simpa using hex, ↓reduceDIte]
          have h2 : ks = 2 := by
            change kLo 3 1 1 = 2
            rw [hk_eq]; refine le_antisymm (Nat.find_min' hex ⟨by decide, by norm_num⟩) ?_
            by_contra hlt; have hsp := Nat.find_spec hex
            have h1 : Nat.find hex = 1 := by omega
            rw [h1] at hsp; norm_num at hsp
          refine ⟨by rw [h2], by rw [h2]; norm_num, by rw [h2]; norm_num, ?_, ?_⟩
          · intro v hv1 hvlt; rw [h2] at hvlt
            have : v = 1 := by omega
            subst this; norm_num
          · intro v hv; rw [h2] at hv
            have : (4 : ℝ) ≤ (2 : ℝ) ^ v :=
              le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) hv)
            linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 4) this]
      have hrec_lb : (K : ℝ) * negMu3 ≤ (descRenewalIter 3 K 1).2 := by
        simpa [Real.logb_one] using ih 1 le_rfl
      have hstep_sum : (∑ v ∈ Finset.Icc 1 (ks - 1), (1 / 2 : ℝ) ^ v) + w = 1 := by
        have := geom_half_tail_sum (a := 0) (R := ks - 1) (Nat.zero_le _)
        simp only [pow_zero, div_one, zero_add] at this
        have heq_s : ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) =
            ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / 2 : ℝ) ^ v :=
          Finset.sum_congr rfl fun v _ => (one_div_pow (2 : ℝ) v).symm
        dsimp [w]; rw [one_div_pow]; linarith
      have hlog_step : Real.logb 2 (1 / r0) + 1 = (ks : ℝ) + 1 - Real.logb 2 α - Real.logb 2 3 := by
        dsimp [r0]
        rw [one_div_div, Real.logb_div (by positivity) (by positivity),
          Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
          Real.logb_mul hα_pos.ne' (by norm_num)]; ring
      have hlog_stay : ∀ v ∈ Finset.Icc 1 (ks - 1),
          (K : ℝ) * negMu3 + (v : ℝ) - Real.logb 2 α - Real.logb 2 3 ≤
            (descRenewalIter 3 K (α * 3 / (2 : ℝ) ^ v)).2 := fun v hv => by
        obtain ⟨hv1, hvk⟩ := Finset.mem_Icc.mp hv
        have hgt := hks.2.2.2.1 v hv1 (by omega)
        have hih := ih (α * 3 / (2 : ℝ) ^ v) hgt.le
        rw [Real.logb_div (by positivity) (by positivity),
          Real.logb_mul hα_pos.ne' (by norm_num), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), mul_one] at hih
        linarith
      have hgeom_m : w * ((ks : ℝ) + 1) + ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / 2 : ℝ) ^ v * (v : ℝ) = 2 := by
        have ht : ∀ n : ℕ, (1 / 2 : ℝ) ^ n * ((n : ℝ) + 2) +
            ∑ v ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ v * (v : ℝ) = 2 := fun n => by
          induction n with
          | zero => simp
          | succ n ihn =>
              rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp)]
              have hp : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n * (1 / 2) := pow_succ _ _
              push_cast; rw [hp]; linarith
        have := ht (ks - 1)
        have hk_cast : ((ks - 1 : ℕ) : ℝ) + 2 = (ks : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ ks), Nat.cast_one]; ring
        rw [hk_cast] at this; exact this
      have hs1 := Finset.sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_left (hlog_stay v hv) (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v)
      have hs_lin : ∑ v ∈ Finset.Icc 1 (ks - 1),
          (1 / 2 : ℝ) ^ v * ((K : ℝ) * negMu3 + (v : ℝ) - Real.logb 2 α - Real.logb 2 3) =
          (∑ v ∈ Finset.Icc 1 (ks - 1), (1 / 2 : ℝ) ^ v) * ((K : ℝ) * negMu3 - Real.logb 2 α - Real.logb 2 3) +
          ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / 2 : ℝ) ^ v * (v : ℝ) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [hs_lin] at hs1
      have hrec_tot : w * (Real.logb 2 (1 / r0) + 1 + (descRenewalIter 3 K 1).2) ≥
          w * ((K : ℝ) * negMu3 - Real.logb 2 α - Real.logb 2 3) + w * ((ks : ℝ) + 1) := by
        have hm := mul_le_mul_of_nonneg_left hrec_lb (by positivity : 0 ≤ w)
        rw [hlog_step]; linarith
      change w * (Real.logb 2 (1 / r0) + 1 + (descRenewalIter 3 K 1).2) +
          ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / 2 : ℝ) ^ v * (descRenewalIter 3 K (α * 3 / (2 : ℝ) ^ v)).2 ≥
        ((K + 1 : ℕ) : ℝ) * negMu3 - Real.logb 2 α
      have hcomb := add_le_add hrec_tot hs1
      have hfact : w * ((K : ℝ) * negMu3 - Real.logb 2 α - Real.logb 2 3) +
          (∑ v ∈ Finset.Icc 1 (ks - 1), (1 / 2 : ℝ) ^ v) * ((K : ℝ) * negMu3 - Real.logb 2 α - Real.logb 2 3) =
          (K : ℝ) * negMu3 - Real.logb 2 α - Real.logb 2 3 := by
        rw [← add_mul, add_comm w, hstep_sum, one_mul]
      rw [Nat.cast_add, Nat.cast_one]; unfold negMu3 at *; linarith

/-- Exact `p = 3` linear descending renewal lower bound:
`E[N_rec^-(K)] ≥ (negMu3 / 2) * K > K / 5` for all `K ≥ 1`. -/
theorem p3_desc_record_linear_renewal_lower {K : ℕ} (hK : 1 ≤ K) :
    (∀ α : ℝ, 1 ≤ α → (descRenewalIter 3 K α).2 ≤ 2 * (descRenewalIter 3 K α).1) ∧
    (negMu3 / 2) * (K : ℝ) ≤ (descRenewalIter 3 K 1).1 ∧
    (K : ℝ) / 5 < (descRenewalIter 3 K 1).1 := by
  have hwald : ∀ (n : ℕ) (α : ℝ), 1 ≤ α →
      (descRenewalIter 3 n α).2 ≤ 2 * (descRenewalIter 3 n α).1 := by
    intro n; induction n with
    | zero => intro α _; simp [descRenewalIter]
    | succ n ih =>
        intro α hα
        set ks := kLo 3 α 1
        set r0 := α * (3 : ℝ) / (2 : ℝ) ^ ks
        have hdrop : Real.logb 2 (1 / r0) + 1 ≤ 2 := by
          by_cases hgt : 1 < α
          · simpa [r0, ks] using
              ((downward_overshoot_brackets one_pos hgt).2.2 3 (by decide)).2.le
          · have heq : α = 1 := le_antisymm (not_lt.mp hgt) hα; subst heq
            have hex : ∃ v : ℕ, 1 ≤ v ∧ 1 * (3 : ℝ) / (2 : ℝ) ^ v ≤ 1 := ⟨2, by decide, by norm_num⟩
            have hk_eq : ks = Nat.find hex := by
              change kLo 3 1 1 = Nat.find hex; unfold kLo
              simp only [show ∃ v : ℕ, 1 ≤ v ∧ 1 * ((3 : ℕ) : ℝ) / (2 : ℝ) ^ v ≤ 1 by
                simpa using hex, ↓reduceDIte]
            have h2 : ks = 2 := by
              rw [hk_eq]; refine le_antisymm (Nat.find_min' hex ⟨by decide, by norm_num⟩) ?_
              by_contra hlt; have hsp := Nat.find_spec hex
              rw [show Nat.find hex = 1 by omega] at hsp; norm_num at hsp
            have hr0_eq : r0 = 3 / 4 := by dsimp [r0]; rw [h2]; norm_num
            rw [hr0_eq, show (1 : ℝ) / (3 / 4) = 4 / 3 by norm_num]
            have : Real.logb 2 (4 / 3) < Real.logb 2 2 :=
              Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
            rw [Real.logb_self_eq_one (by norm_num)] at this; linarith
        have hrec := ih 1 le_rfl
        have hstay : ∑ v ∈ Finset.Icc 1 (ks - 1),
            (1 / 2 : ℝ) ^ v * (descRenewalIter 3 n (α * 3 / (2 : ℝ) ^ v)).2 ≤
            2 * ∑ v ∈ Finset.Icc 1 (ks - 1),
              (1 / 2 : ℝ) ^ v * (descRenewalIter 3 n (α * 3 / (2 : ℝ) ^ v)).1 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v hv => ?_
          have hge1 : 1 ≤ α * 3 / (2 : ℝ) ^ v := by
            by_cases hgt : 1 < α
            · exact ((kLo_spec (p := 3) (by decide) one_pos hgt).2.2.2.1 v
                (Finset.mem_Icc.mp hv).1 (by
                  have := (kLo_spec (p := 3) (by decide) one_pos hgt).1
                  have := (Finset.mem_Icc.mp hv).2; omega)).le
            · have heq : α = 1 := le_antisymm (not_lt.mp hgt) hα; subst heq
              have hex : ∃ u : ℕ, 1 ≤ u ∧ 1 * (3 : ℝ) / (2 : ℝ) ^ u ≤ 1 := ⟨2, by decide, by norm_num⟩
              have hk_eq : ks = Nat.find hex := by
                change kLo 3 1 1 = Nat.find hex; unfold kLo
                simp only [show ∃ u : ℕ, 1 ≤ u ∧ 1 * ((3 : ℕ) : ℝ) / (2 : ℝ) ^ u ≤ 1 by
                  simpa using hex, ↓reduceDIte]
              have h2 : ks = 2 := by
                rw [hk_eq]; refine le_antisymm (Nat.find_min' hex ⟨by decide, by norm_num⟩) ?_
                by_contra hlt; have hsp := Nat.find_spec hex
                rw [show Nat.find hex = 1 by omega] at hsp; norm_num at hsp
              have hv_eq : v = 1 := by have := (Finset.mem_Icc.mp hv).1; have := (Finset.mem_Icc.mp hv).2; omega
              rw [hv_eq]; norm_num
          have := ih _ hge1
          nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity]
        change (1 / 2 : ℝ) ^ (ks - 1) * (Real.logb 2 (1 / r0) + 1 + (descRenewalIter 3 n 1).2) + _ ≤
          2 * ((1 / 2 : ℝ) ^ (ks - 1) * (1 + (descRenewalIter 3 n 1).1) + _)
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (ks - 1) by positivity]
  have hw := hwald K 1 le_rfl
  have hlo : (K : ℝ) * negMu3 ≤ (descRenewalIter 3 K 1).2 := by
    simpa [Real.logb_one] using descRenewalIter_neg_logR_le K 1 le_rfl
  have hslope := p3_doob_kernel_sum_and_drift_bracket.2.2.2.1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  exact ⟨hwald K, by linarith, by nlinarith⟩


end PostTaoBridge.OddCWienerHopfP3Renewal

/- APAF Bioinformatics | OddCWienerHopfP3Renewal.lean | Approved | 2026-12-28 -/
