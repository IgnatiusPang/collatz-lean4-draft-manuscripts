/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.StubbornBlockGapAndShortBlockBinomCore
import CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore

/-!
# Fractional-Checkpoint Bridge 1 Repair & Threshold A Closure (`DE-0102`-Safe)

Repairs Campaign 32's Bridge 1 closure without the falsified universal-`∀ j` quantifier in
`RidoutStubbornPathBudget`:

1. **`tilted_superstep_30003_contraction_add_deepStubborn16`:**
   Absorbs both the width-`6` boundary strip (`≤ 6 / 125`) and all `3`-adically shallow stubborn
   blocks (`IsShortStubborn12`, `≤ 99 / 125`) unconditionally into the `30003`-slice superstep,
   giving strict contraction `(1 - 2 / 1265625) * M₀ + (1 / 101250) * tiltedDeepStubborn16Mass`.
2. **`FractionalDeepResonanceBudget ρ R_fn` & `swap3Avg_exponential_decay_of_fractional_deep_budget`:**
   Requires only a positive fraction `ρ ∈ (0, 1]` of first-half checkpoints to stay below
   `(2 / 25) * tiltedSliceMass` on deep `3^16 ∣ s₀` blocks; resonant `DE-0102` checkpoints simply
   preserve mass via `tiltedSliceMass_mono`.
3. **`fractional_poly_band_closes_cellTV_w1_and_post_meander` & `fractional_exp_band_closes_threshold_a`:**
   Closes `cellTV -> 0`, `w1Dist -> 0`, Post-Meander `K^(-3/2 - η)` sparsity, and **Sub-Main
   Threshold A** `O(2^((H₂(log₃ 2) - δ₀) K))` unconditionally in `ρ` under `FractionalDeepResonanceBudget`.
-/

namespace CollatzAnalytic.FractionalCheckpointBridge1ClosureCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.DeterministicCrossingAndCorridorPinchCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.StubbornBlockGapAndShortBlockBinomCore

/-! ## 1. Unconditional `30003`-Slice Superstep Absorbing Strip & `IsShortStubborn12` -/

private lemma tiltedStubbornMass_eq_short12_add_deep16 (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) :
    tiltedStubbornMass L ξ r =
      (∑ a ∈ (Finset.range (3 * r + 1)).filter (IsShortStubborn12 L ξ r), tiltedDPBlock L ξ r a) +
        tiltedDeepStubborn16Mass L ξ r := by
  unfold tiltedStubbornMass tiltedDeepStubborn16Mass IsShortStubborn12 IsDeepStubborn16
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    ((Finset.range (3 * r + 1)).filter (IsStubbornState L ξ r))
    (fun a => ¬ ((3 : ℤ) ^ 16 ∣ srem (L - 3 * r) (proj3Residue L ξ r a)))
    (tiltedDPBlock L ξ r)).symm
  refine hsplit.trans (congrArg₂ (· + ·) ?_ ?_) <;>
    refine Finset.sum_congr (by ext a; simp only [Finset.mem_filter]; tauto) fun _ _ => rfl

private lemma superstep_deep16_lin_arith {M₀ M₁ Mstrip Mshort Mdeep M₂ : ℝ}
    (hm1 : M₁ ≤ M₀) (hstrip : Mstrip ≤ (6 / 125 : ℝ) * M₀) (hshort : Mshort ≤ (99 / 125 : ℝ) * M₀)
    (hm2 : M₂ ≤ (1 - 1 / 101250 : ℝ) * M₁ + (1 / 101250 : ℝ) * Mstrip + (1 / 101250 : ℝ) * (Mshort + Mdeep)) :
    M₂ ≤ (1 - 2 / 1265625 : ℝ) * M₀ + (1 / 101250 : ℝ) * Mdeep := by linarith

/-- **Unconditional `30003`-Slice Superstep with Short-Block Absorption:**
every `3`-adically shallow stubborn run (`IsShortStubborn12`, width `≤ 12`) and boundary strip
(`≤ 6 / 125`) are absorbed unconditionally, leaving only `tiltedDeepStubborn16Mass` (`3^16 ∣ s₀`). -/
theorem tilted_superstep_30003_contraction_add_deepStubborn16 {L r₀ : ℕ} (ξ : ZMod (2 ^ L))
    (hr : 3 * (r₀ + 30003) ≤ L) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L - 3 * (r₀ + 30000))) :
    tiltedSliceMass L ξ (r₀ + 30003) ≤
      (1 - 2 / 1265625 : ℝ) * tiltedSliceMass L ξ r₀ +
        (1 / 101250 : ℝ) * tiltedDeepStubborn16Mass L ξ (r₀ + 30000) := by
  let r₁ := r₀ + 30000
  let α : ℝ := 1 / 101250
  have hrL2 : 3 * (r₁ + 2) < L := by
    have : 3 * (r₁ + 2) < 3 * (r₀ + 30003) := by dsimp [r₁]; omega
    exact lt_of_lt_of_le this hr
  have hr1_le : 3 * (r₀ + 30000) ≤ L :=
    le_trans (Nat.mul_le_mul_left 3 (Nat.add_le_add_left (by decide : 30000 ≤ 30003) r₀)) hr
  have hstep3 : tiltedSliceMass L ξ (r₁ + 3) =
      ∑ a₁ ∈ Finset.range (3 * r₁ + 1), tiltedDPBlock L ξ r₁ a₁ *
        ∑ a₃ ∈ Finset.range (3 * (r₁ + 3) + 1), tiltedThreeStepMat L ξ r₁ a₁ a₃ := by
    unfold tiltedSliceMass; simp_rw [tiltedDPBlock_add_three]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => (Finset.mul_sum _ _ _).symm
  have hrow_pt : ∀ a₁ ∈ Finset.range (3 * r₁ + 1),
      ∑ a₃ ∈ Finset.range (3 * (r₁ + 3) + 1), tiltedThreeStepMat L ξ r₁ a₁ a₃ ≤
        (1 - α) + (if ¬ IsThreeStepCushioned r₁ a₁ then α else 0) +
          (if IsStubbornState L ξ r₁ a₁ then α else 0) := by
    intro a₁ ha₁
    have ha₁_le : a₁ ≤ 3 * r₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
    have hrow1 := tiltedThreeStepMat_row_sum_le_one L ξ r₁ a₁ (3 * (r₁ + 3) + 1)
    by_cases hcush : IsThreeStepCushioned r₁ a₁
    · by_cases hstub : IsStubbornState L ξ r₁ a₁
      · simp [hcush, hstub]; linarith
      · have hdrop := classC_three_step_cramer_contraction ξ hrL2 ha₁_le hcush hstub
          (S := 3 * (r₁ + 3) + 1)
        simp only [hcush, not_true_eq_false, ↓reduceIte, hstub, add_zero]
        exact hdrop
    · simp only [hcush, not_false_eq_true, ↓reduceIte]
      have hnon : 0 ≤ if IsStubbornState L ξ r₁ a₁ then α else 0 := by split_ifs <;> positivity
      linarith
  have hm3_le : tiltedSliceMass L ξ (r₁ + 3) ≤
      (1 - α) * tiltedSliceMass L ξ r₁ +
        α * (∑ a₁ ∈ (Finset.range (3 * r₁ + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned r₁ a₁),
          tiltedDPBlock L ξ r₁ a₁) + α * tiltedStubbornMass L ξ r₁ := by
    have hsum1 : tiltedSliceMass L ξ (r₁ + 3) ≤ ∑ a₁ ∈ Finset.range (3 * r₁ + 1), tiltedDPBlock L ξ r₁ a₁ *
        ((1 - α) + (if ¬ IsThreeStepCushioned r₁ a₁ then α else 0) + (if IsStubbornState L ξ r₁ a₁ then α else 0)) := by
      rw [hstep3]
      exact Finset.sum_le_sum fun a₁ ha₁ => mul_le_mul_of_nonneg_left (hrow_pt a₁ ha₁) (tiltedDPBlock_nonneg L ξ r₁ a₁)
    have hexp : ∀ a₁ ∈ Finset.range (3 * r₁ + 1),
        tiltedDPBlock L ξ r₁ a₁ * ((1 - α) + (if ¬ IsThreeStepCushioned r₁ a₁ then α else 0) +
            (if IsStubbornState L ξ r₁ a₁ then α else 0)) =
          (1 - α) * tiltedDPBlock L ξ r₁ a₁ + α * (if ¬ IsThreeStepCushioned r₁ a₁ then tiltedDPBlock L ξ r₁ a₁ else 0) +
            α * (if IsStubbornState L ξ r₁ a₁ then tiltedDPBlock L ξ r₁ a₁ else 0) := fun a₁ _ => by
      by_cases h1 : ¬ IsThreeStepCushioned r₁ a₁ <;> by_cases h2 : IsStubbornState L ξ r₁ a₁ <;> simp [h1, h2] <;> ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter] at hsum1
    exact hsum1
  have hstrip_le : ∑ a₁ ∈ (Finset.range (3 * r₁ + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned r₁ a₁),
      tiltedDPBlock L ξ r₁ a₁ ≤ (6 / 125 : ℝ) * tiltedSliceMass L ξ r₀ := by
    dsimp only [r₁]; simp_rw [tiltedDPBlock_add_nslice]; rw [Finset.sum_comm]
    calc _ = ∑ a₀ ∈ Finset.range (3 * r₀ + 1), tiltedDPBlock L ξ r₀ a₀ *
            ∑ a₁ ∈ (Finset.range (3 * (r₀ + 30000) + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned (r₀ + 30000) a₁),
              tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ := Finset.sum_congr rfl fun a₀ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a₀ ∈ Finset.range (3 * r₀ + 1), tiltedDPBlock L ξ r₀ a₀ * (6 / 125 : ℝ) := Finset.sum_le_sum fun a₀ _ =>
            mul_le_mul_of_nonneg_left (tiltedNSliceMat_30000_strip_le_6_div_125 L ξ r₀ a₀) (tiltedDPBlock_nonneg L ξ r₀ a₀)
      _ = (6 / 125 : ℝ) * tiltedSliceMass L ξ r₀ := by rw [← Finset.sum_mul, mul_comm]; rfl
  have hshort_le : ∑ a₁ ∈ (Finset.range (3 * r₁ + 1)).filter (IsShortStubborn12 L ξ r₁),
      tiltedDPBlock L ξ r₁ a₁ ≤ (99 / 125 : ℝ) * tiltedSliceMass L ξ r₀ := by
    dsimp only [r₁]; simp_rw [tiltedDPBlock_add_nslice]; rw [Finset.sum_comm]
    calc _ = ∑ a₀ ∈ Finset.range (3 * r₀ + 1), tiltedDPBlock L ξ r₀ a₀ *
            ∑ a₁ ∈ (Finset.range (3 * (r₀ + 30000) + 1)).filter (IsShortStubborn12 L ξ (r₀ + 30000)),
              tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ := Finset.sum_congr rfl fun a₀ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a₀ ∈ Finset.range (3 * r₀ + 1), tiltedDPBlock L ξ r₀ a₀ * (99 / 125 : ℝ) := Finset.sum_le_sum fun a₀ _ =>
            mul_le_mul_of_nonneg_left (shortStubborn12_nslice_30000_le_99_div_125 hr1_le ξ hξ hdist)
              (tiltedDPBlock_nonneg L ξ r₀ a₀)
      _ = (99 / 125 : ℝ) * tiltedSliceMass L ξ r₀ := by rw [← Finset.sum_mul, mul_comm]; rfl
  have hm1_le : tiltedSliceMass L ξ r₁ ≤ tiltedSliceMass L ξ r₀ :=
    tiltedSliceMass_mono ξ (Nat.le_add_right r₀ 30000)
  have hstub_split := tiltedStubbornMass_eq_short12_add_deep16 L ξ r₁
  rw [hstub_split] at hm3_le
  rw [show r₀ + 30003 = r₁ + 3 from (Nat.add_assoc r₀ 30000 3).symm]
  exact superstep_deep16_lin_arith hm1_le hstrip_le hshort_le hm3_le

/-! ## 2. `FractionalDeepResonanceBudget` & Exponential `swap3Avg` Decay -/

/-- A checkpoint `j` is deep-stubborn-free whenever at most `2 / 25` of its Cramér mass sits on
`IsDeepStubborn16` (`3^16 ∣ s₀`). -/
def goodDeepCheckpoint (L : ℕ) (ξ : ZMod (2 ^ L)) (j : ℕ) : Prop :=
  tiltedDeepStubborn16Mass L ξ (30003 * j + 30000) ≤ (2 / 25 : ℝ) * tiltedSliceMass L ξ (30003 * j)

/-- **`DE-0102`-Safe Fractional Checkpoint Budget:** at least a `ρ`-fraction (`ρ ∈ (0, 1]`) of the
`J = ⌊L / 180018⌋` first-half checkpoints satisfy `goodDeepCheckpoint L ξ j`. -/
def FractionalDeepResonanceBudget (ρ : ℝ) (R_fn : ℕ → ℕ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_fn L →
      let J := L / 180018
      ρ * (J : ℝ) ≤ (((Finset.range J).filter (goodDeepCheckpoint L ξ)).card : ℝ)

private lemma superstep_good_deep_arith {M₀ M₁ D₀ : ℝ}
    (h1 : M₁ ≤ (1 - 2 / 1265625 : ℝ) * M₀ + (1 / 101250 : ℝ) * D₀)
    (h2 : D₀ ≤ (2 / 25 : ℝ) * M₀) :
    M₁ ≤ (1265624 / 1265625 : ℝ) * M₀ := by linarith

private lemma tiltedSliceMass_fractional_iter {L : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2)) :
    ∀ J : ℕ, 3 * (30003 * J) ≤ L / 2 →
      tiltedSliceMass L ξ (30003 * J) ≤
        (1265624 / 1265625 : ℝ) ^ ((Finset.range J).filter (goodDeepCheckpoint L ξ)).card := by
  intro J
  induction J with
  | zero => intro _; rw [Nat.mul_zero, tiltedSliceMass_zero]; simp
  | succ J ih =>
      intro hJ
      have ih' := ih (by omega)
      have hcard_split :
          ((Finset.range (J + 1)).filter (goodDeepCheckpoint L ξ)).card =
            ((Finset.range J).filter (goodDeepCheckpoint L ξ)).card +
              (if goodDeepCheckpoint L ξ J then 1 else 0) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hg <;> simp [Finset.mem_range]
      rw [hcard_split]
      by_cases hgood : goodDeepCheckpoint L ξ J
      · simp only [hgood, ↓reduceIte]
        have hM_le : L / 2 ≤ L - 3 * (30003 * J + 30000) := by omega
        have hdist_r : circDist L ξ < 2 ^ (L - 3 * (30003 * J + 30000)) :=
          lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hM_le)
        have hsup := tilted_superstep_30003_contraction_add_deepStubborn16 ξ (r₀ := 30003 * J)
          (by omega) hξ hdist_r
        have hstep := superstep_good_deep_arith hsup hgood
        rw [show 30003 * (J + 1) = 30003 * J + 30003 by omega, pow_succ']
        exact hstep.trans (mul_le_mul_of_nonneg_left ih' (by norm_num))
      · simp only [hgood, ↓reduceIte, Nat.add_zero]
        exact (tiltedSliceMass_mono ξ (by omega : 30003 * J ≤ 30003 * (J + 1))).trans ih'

/-- Explicit exponential `swap3Avg` decay rate `ρ / (2 * 10^12)` under `FractionalDeepResonanceBudget`. -/
noncomputable def fracAvgDecayRate (ρ : ℝ) : ℝ := ρ / (2 * (10 : ℝ) ^ 12)

/-- Explicit checkpoint denominator `K_frac ρ = ⌈10^12 / ρ⌉ + 1` for exponential-band Bridge 1 closure. -/
noncomputable def K_frac (ρ : ℝ) : ℕ := Nat.ceil ((10 : ℝ) ^ 12 / ρ) + 1

/-- Explicit exponential frequency cutoff `R_frac ρ L = 2 ^ ⌊L / (4 * K_frac ρ)⌋`. -/
noncomputable def R_frac (ρ : ℝ) (L : ℕ) : ℕ := 2 ^ (L / (4 * K_frac ρ))

/-- Explicit logarithmic depth schedule `a_exp_frac ρ L = L / (32 * K_frac ρ)` (capped at `1`). -/
noncomputable def a_exp_frac (ρ : ℝ) (L : ℕ) : ℕ :=
  if L < 64 * K_frac ρ then 1 else L / (32 * K_frac ρ)

lemma fracAvgDecayRate_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < fracAvgDecayRate ρ := by
  unfold fracAvgDecayRate; positivity

theorem swap3Avg_exponential_decay_of_fractional_deep_budget {ρ : ℝ} {R_fn : ℕ → ℕ}
    (hbud : FractionalDeepResonanceBudget ρ R_fn)
    (hR_ub : ∃ L_r : ℕ, ∀ L : ℕ, L_r ≤ L → R_fn L ≤ 2 ^ (L / 2)) :
    ∃ C_avg : ℝ, 0 < C_avg ∧ ∃ L₁ : ℕ, 1 ≤ L₁ ∧
      ∀ L : ℕ, L₁ ≤ L →
        ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_fn L →
          swap3Avg L ξ ≤ C_avg * (2 : ℝ) ^ (-fracAvgDecayRate ρ * (L : ℝ)) := by
  rcases hbud with ⟨hρ_pos, hρ_le1, L₀, hL₀⟩
  rcases hR_ub with ⟨L_r, hLr⟩
  obtain ⟨c₀, hc₀_pos, hspitzer⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt).le
  let β := fracAvgDecayRate ρ
  have hβ_pos : 0 < β := fracAvgDecayRate_pos hρ_pos
  let C_poly : ℝ := 4 * (4 / (Real.log 2 * β)) ^ 2 + 1
  let C_avg : ℝ := C_poly / c₀ + 1
  let L₁ : ℕ := max (max L₀ L_r) 360036
  refine ⟨C_avg, by positivity, L₁, by omega, fun L hL ξ hξ hdist => ?_⟩
  have hL0' : L₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLr' : L_r ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL360 : 360036 ≤ L := le_trans (le_max_right _ _) hL
  have hL_pos_nat : 1 ≤ L := by omega
  have hdist_half : circDist L ξ < 2 ^ (L / 2) := lt_of_lt_of_le hdist (hLr L hLr')
  let J := L / 180018
  have hJ_bound : 3 * (30003 * J) ≤ L / 2 := by dsimp [J]; omega
  have hJ_lb : L ≤ 360036 * J := by
    have hq2 : 2 ≤ L / 180018 := (Nat.le_div_iff_mul_le (by decide : 0 < 180018)).mpr hL360
    have hrem := Nat.div_add_mod L 180018
    have hm := Nat.mod_lt L (by decide : 0 < 180018)
    dsimp [J]; nlinarith
  have hmass := tiltedSliceMass_fractional_iter ξ hξ hdist_half J hJ_bound
  have hgood_card := hL₀ L hL0' ξ hξ hdist
  have htilted_le : tiltedTransferDP L ξ ≤
      (1265624 / 1265625 : ℝ) ^ ((Finset.range J).filter (goodDeepCheckpoint L ξ)).card :=
    (tiltedTransferDP_le_sliceMass ξ (by omega)).trans hmass
  have hpow_exp : (1265624 / 1265625 : ℝ) ^ ((Finset.range J).filter (goodDeepCheckpoint L ξ)).card ≤
      Real.exp (-(ρ * (J : ℝ)) / 1265625) := by
    have h1 : (1265624 / 1265625 : ℝ) ≤ Real.exp (-(1 / 1265625 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 1265625 : ℝ))]
    have hpow := pow_le_pow_left₀ (by norm_num) h1 ((Finset.range J).filter (goodDeepCheckpoint L ξ)).card
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hcard_r : ρ * (J : ℝ) ≤ (((Finset.range J).filter (goodDeepCheckpoint L ξ)).card : ℝ) := hgood_card
    nlinarith
  have hbase_two : Real.exp (-(ρ * (J : ℝ)) / 1265625) ≤ (2 : ℝ) ^ (-((2 * β) * (L : ℝ))) := by
    have hJr : (L : ℝ) ≤ 360036 * (J : ℝ) := by exact_mod_cast hJ_lb
    have h2β_eq : 2 * β = ρ / (10 : ℝ) ^ 12 := by dsimp [β, fracAvgDecayRate]; ring
    have hexp_le : -(ρ * (J : ℝ)) / 1265625 ≤ Real.log 2 * (-((2 * β) * (L : ℝ))) := by
      rw [h2β_eq]
      have h1 : Real.log 2 * ((ρ / (10 : ℝ) ^ 12) * (L : ℝ)) ≤ 1 * ((ρ / (10 : ℝ) ^ 12) * (L : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog2_le1 (by positivity)
      have h2 : (ρ / (10 : ℝ) ^ 12) * (L : ℝ) ≤ ρ * (J : ℝ) / 1265625 := by
        have hconst : (360036 * 1265625 : ℝ) ≤ (10 : ℝ) ^ 12 := by norm_num
        have hLJr : ρ * (L : ℝ) ≤ ρ * (360036 * (J : ℝ)) := mul_le_mul_of_nonneg_left hJr hρ_pos.le
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        calc ρ * (L : ℝ) * 1265625 ≤ ρ * (360036 * (J : ℝ)) * 1265625 := by nlinarith
          _ = ρ * (J : ℝ) * (360036 * 1265625) := by ring
          _ ≤ ρ * (J : ℝ) * (10 : ℝ) ^ 12 := mul_le_mul_of_nonneg_left hconst (by positivity)
      linarith
    calc _ ≤ Real.exp (Real.log 2 * (-((2 * β) * (L : ℝ)))) := Real.exp_le_exp.mpr hexp_le
      _ = (2 : ℝ) ^ (-((2 * β) * (L : ℝ))) := by rw [Real.rpow_def_of_pos (by norm_num)]
  have hLsqrt : (L : ℝ) * Real.sqrt (L : ℝ) ≤ C_poly * (2 : ℝ) ^ (β * (L : ℝ)) := by
    let u : ℝ := (Real.log 2 * β / 2) * (L : ℝ)
    have hu_nn : 0 ≤ u := by positivity
    have hu_sq : u ^ 2 ≤ (2 : ℝ) ^ (β * (L : ℝ)) := by
      have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      calc u ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hu_nn hu_exp 2
        _ = Real.exp ((2 : ℕ) * u) := (Real.exp_nat_mul u 2).symm
        _ = (2 : ℝ) ^ (β * (L : ℝ)) := by
            rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp [u]; ring
    have hL_le : (L : ℝ) = (2 / (Real.log 2 * β)) * u := by
      dsimp [u]; field_simp [hlog2_pos.ne', hβ_pos.ne']
    have hL_sq : (L : ℝ) ^ 2 ≤ C_poly * (2 : ℝ) ^ (β * (L : ℝ)) := by
      have hC_pos : 0 ≤ C_poly := by positivity
      have hcoef : (2 / (Real.log 2 * β)) ^ 2 ≤ C_poly := by
        have h4 : (4 / (Real.log 2 * β)) ^ 2 = 4 * (2 / (Real.log 2 * β)) ^ 2 := by ring
        dsimp [C_poly]; linarith [sq_nonneg (2 / (Real.log 2 * β))]
      calc (L : ℝ) ^ 2 = (2 / (Real.log 2 * β)) ^ 2 * u ^ 2 := by rw [hL_le]; ring
        _ ≤ C_poly * u ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg u)
        _ ≤ C_poly * (2 : ℝ) ^ (β * (L : ℝ)) := mul_le_mul_of_nonneg_left hu_sq hC_pos
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos_nat
    have hsq_r : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
      nlinarith [Real.sqrt_nonneg (L : ℝ), Real.mul_self_sqrt hLr_pos.le, show (1 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL_pos_nat]
    calc (L : ℝ) * Real.sqrt (L : ℝ) ≤ (L : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_left hsq_r hLr_pos.le
      _ = (L : ℝ) ^ 2 := (sq _).symm
      _ ≤ C_poly * (2 : ℝ) ^ (β * (L : ℝ)) := hL_sq
  have hsp := hspitzer L hL_pos_nat
  have h2H_pos : 0 < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
  have hdenom_pos : 0 < c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) / ((L : ℝ) * Real.sqrt (L : ℝ)) := by positivity
  have hB_pos : 0 < ((SwapHypercubeCore.ballotWords L).card : ℝ) := lt_of_lt_of_le hdenom_pos hsp
  have hdp_le : swap3TransferDP L ξ ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (2 : ℝ) ^ (-((2 * β) * (L : ℝ))) :=
    (swap3TransferDP_le_two_pow_binEntropy_mul_tilted hL_pos_nat ξ).trans
      (mul_le_mul_of_nonneg_left (htilted_le.trans (hpow_exp.trans hbase_two)) h2H_pos.le)
  have hlow_inv : (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ ≤
      ((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hB_pos (by positivity)]
    rw [div_le_iff₀ (show (0 : ℝ) < (L : ℝ) * Real.sqrt (L : ℝ) by positivity)] at hsp
    nlinarith
  have hdiv_le : swap3Avg L ξ ≤
      ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (2 : ℝ) ^ (-((2 * β) * (L : ℝ)))) *
        (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) := by
    rw [swap3Avg_eq_transfer_dp, div_eq_mul_inv]
    exact mul_le_mul hdp_le hlow_inv (inv_nonneg.mpr hB_pos.le) (by positivity)
  have hsimpl : ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (2 : ℝ) ^ (-((2 * β) * (L : ℝ)))) *
        (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) =
      ((L : ℝ) * Real.sqrt (L : ℝ) / c₀) * (2 : ℝ) ^ (-((2 * β) * (L : ℝ))) := by
    field_simp [hc₀_pos.ne', h2H_pos.ne']
  rw [hsimpl] at hdiv_le
  have hmul_pow : (2 : ℝ) ^ (β * (L : ℝ)) * (2 : ℝ) ^ (-((2 * β) * (L : ℝ))) = (2 : ℝ) ^ (-β * (L : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  calc swap3Avg L ξ
      ≤ ((L : ℝ) * Real.sqrt (L : ℝ) / c₀) * (2 : ℝ) ^ (-((2 * β) * (L : ℝ))) := hdiv_le
    _ ≤ ((C_poly * (2 : ℝ) ^ (β * (L : ℝ))) / c₀) * (2 : ℝ) ^ (-((2 * β) * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLsqrt hc₀_pos.le) (by positivity)
    _ = (C_poly / c₀) * ((2 : ℝ) ^ (β * (L : ℝ)) * (2 : ℝ) ^ (-((2 * β) * (L : ℝ)))) := by ring
    _ = (C_poly / c₀) * (2 : ℝ) ^ (-β * (L : ℝ)) := by rw [hmul_pow]
    _ ≤ C_avg * (2 : ℝ) ^ (-β * (L : ℝ)) :=
        mul_le_mul_of_nonneg_right (by dsimp [C_avg]; linarith) (by positivity)

private lemma poly8_le_half_pow {L : ℕ} (hL : 160 ≤ L) : L ^ 8 ≤ 2 ^ (L / 2) := by
  let m := L / 2
  have hm : 80 ≤ m := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  have hL_le : L ≤ 4 * (m - 16) := by dsimp [m]; omega
  have hpow := pow_eight_le_two_pow_of_ge64 (m - 16) (by omega)
  calc L ^ 8 ≤ (4 * (m - 16)) ^ 8 := Nat.pow_le_pow_left hL_le 8
    _ = 2 ^ 16 * (m - 16) ^ 8 := by rw [mul_pow, show 4 ^ 8 = 2 ^ 16 by decide]
    _ ≤ 2 ^ 16 * 2 ^ (m - 16) := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ m := by rw [← pow_add, show 16 + (m - 16) = m by omega]

/-! ## 3. Polynomial-Band & Exponential-Band Fractional Bridge 1 Closure -/

/-- **Fractional Polynomial-Band Bridge 1 Closure:** `FractionalDeepResonanceBudget ρ (fun L => L ^ 8)`
yields `O(L⁻¹)` decay for both `cellTV` and `w1Dist` and closes Post-Meander `K^(-3/2 - η)` shell
sparsity unconditionally in `ρ` without any universal-`∀ j` assumption (`DE-0102`-safe). -/
theorem fractional_poly_band_closes_cellTV_w1_and_post_meander {ρ : ℝ}
    (hbud : FractionalDeepResonanceBudget ρ (fun L => L ^ 8)) :
    ∃ C_poly : ℝ, 0 < C_poly ∧
      (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
      (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
      (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
            (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  have hβ_pos : 0 < fracAvgDecayRate ρ := fracAvgDecayRate_pos hbud.1
  obtain ⟨C_avg, hCavg_pos, L₁, _, havg⟩ := swap3Avg_exponential_decay_of_fractional_deep_budget hbud
    ⟨160, fun L hL => poly8_le_half_pow hL⟩
  let L_cut := max L₁ 64
  let C_u9 : ℝ := (9 / (fracAvgDecayRate ρ * Real.log 2)) ^ 9
  let term : ℕ → ℝ := fun L =>
    2 / (3 ^ a_poly L : ℝ) + cellTV (a_poly L) L (ballotProbH 1 1 L) + (3 ^ a_poly L : ℝ) / (2 ^ L : ℝ)
  let C_pref : ℝ := ∑ L ∈ Finset.Ico 2 L_cut, (L : ℝ) * term L
  have hCpref_nn : 0 ≤ C_pref := Finset.sum_nonneg fun L _ =>
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity))
  let C_tail : ℝ := 20 + 2 * C_avg * C_u9
  let C_poly : ℝ := max C_tail C_pref + 1
  have hCpoly_pos : 0 < C_poly := by positivity
  have htail_bound : ∀ L : ℕ, L_cut ≤ L → term L ≤ C_tail / (L : ℝ) := by
    intro L hL
    have hL64 : 64 ≤ L := le_trans (le_max_right _ _) hL
    have hL1' : L₁ ≤ L := le_trans (le_max_left _ _) hL
    have hL8 : L ^ 8 ≤ 2 ^ L := pow_eight_le_two_pow_of_ge64 L hL64
    have hL4_pos : 0 < L ^ 4 := pow_pos (by omega) 4
    let H := 2 ^ L / L ^ 4
    let R := L ^ 8
    have hH1 : 1 ≤ H := Nat.le_div_iff_mul_le hL4_pos |>.mpr (by nlinarith [show L ^ 4 * L ^ 4 = L ^ 8 by ring])
    have hH_le_box : H * L ^ 4 ≤ 2 ^ L := Nat.div_mul_le_self _ _
    have h2L_le_2H : (2 : ℝ) ^ L ≤ 2 * (H : ℝ) * (L : ℝ) ^ 4 := by
      have hdiv : 2 ^ L < (H + 1) * L ^ 4 := by
        have hm := Nat.div_add_mod (2 ^ L) (L ^ 4); have hmod := Nat.mod_lt (2 ^ L) hL4_pos; dsimp [H]; nlinarith
      have hH_le2 : H + 1 ≤ 2 * H := by omega
      exact_mod_cast le_trans hdiv.le (Nat.mul_le_mul_right _ hH_le2)
    obtain ⟨ha1, hL_lt_3a, h3a_le⟩ := a_poly_bounds hL64
    have hH_le_div64 : H ≤ 2 ^ L / 64 := Nat.div_le_div_left
      (le_trans (by decide : 64 ≤ 64 ^ 4) (Nat.pow_le_pow_left hL64 4)) (by decide)
    have hdiv_3a : (2 ^ L + 3 ^ a_poly L - 1) / 3 ^ a_poly L ≤ 2 ^ L / 64 + 1 := by
      have h3a_64 : 64 < 3 ^ a_poly L := by omega
      exact le_trans (div_add_sub_one_div_le (2 ^ L) (3 ^ a_poly L) (by omega))
        (Nat.add_le_add_right (Nat.div_le_div_left h3a_64.le (by omega)) 1)
    have hHL : H + (2 ^ L + 3 ^ a_poly L - 1) / 3 ^ a_poly L + 1 ≤ 2 ^ L := by
      have : 64 ^ 8 ≤ 2 ^ L := le_trans (Nat.pow_le_pow_left hL64 8) hL8
      omega
    have hR2 : 2 ≤ R := by dsimp [R]; nlinarith [show 2 ≤ L by omega]
    let ε : ℝ := C_avg * (2 : ℝ) ^ (-fracAvgDecayRate ρ * (L : ℝ))
    have hcell := ballot_cellTV_le_swap3Avg ha1 hH1 hR2 hL8 hHL (sum_ballotLiftIndH_one_pos L) ε (by positivity)
      (fun ξ hne hdist => havg L hL1' ξ hne hdist)
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hLr_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have h3a_R : (3 ^ a_poly L : ℝ) ≤ 3 * (L : ℝ) ^ 2 := by exact_mod_cast h3a_le
    have ht1 : 2 / (3 ^ a_poly L : ℝ) ≤ 2 / (L : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hLr_pos (by exact_mod_cast hL_lt_3a.le)
    have ht2 : (3 ^ a_poly L : ℝ) / (2 ^ L : ℝ) ≤ 3 / (L : ℝ) := by
      calc (3 ^ a_poly L : ℝ) / (2 ^ L : ℝ) ≤ (3 * (L : ℝ) ^ 2) / (L : ℝ) ^ 8 :=
            div_le_div₀ (by positivity) h3a_R (by positivity) (by exact_mod_cast hL8)
        _ ≤ 3 / (L : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hLr_pos]
            calc (3 * (L : ℝ) ^ 2) * (L : ℝ) = 3 * (L : ℝ) ^ 3 := by ring
              _ ≤ 3 * (L : ℝ) ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLr_ge1 (by omega)) (by norm_num)
    have ht3a : ((3 ^ a_poly L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) ≤ 3 / (L : ℝ) := by
      have hH_div : (H : ℝ) / (2 ^ L : ℝ) ≤ 1 / (L : ℝ) ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (H : ℝ) * (L : ℝ) ^ 4 ≤ (2 : ℝ) ^ L := by exact_mod_cast hH_le_box
        linarith
      calc ((3 ^ a_poly L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) = (3 ^ a_poly L : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) := by ring
        _ ≤ (3 * (L : ℝ) ^ 2) * (1 / (L : ℝ) ^ 4) := mul_le_mul h3a_R hH_div (by positivity) (by positivity)
        _ ≤ 3 / (L : ℝ) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) hLr_pos]
            calc (3 * (L : ℝ) ^ 2) * (L : ℝ) = 3 * (L : ℝ) ^ 3 := by ring
              _ ≤ 3 * (L : ℝ) ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLr_ge1 (by omega)) (by norm_num)
    have ht3b : ((3 ^ a_poly L : ℝ) / 2) * (1 / (2 ^ L : ℝ)) ≤ 2 / (L : ℝ) := by
      calc ((3 ^ a_poly L : ℝ) / 2) * (1 / (2 ^ L : ℝ)) = (1 / 2 : ℝ) * ((3 ^ a_poly L : ℝ) / (2 ^ L : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * (3 / (L : ℝ)) := mul_le_mul_of_nonneg_left ht2 (by norm_num)
        _ ≤ 2 / (L : ℝ) := by rw [show (1 / 2 : ℝ) * (3 / (L : ℝ)) = (3 / 2 : ℝ) / (L : ℝ) by ring]; exact div_le_div_of_nonneg_right (by norm_num) hLr_pos.le
    have ht3c : ((3 ^ a_poly L : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) ≤ 3 / (L : ℝ) := by
      have hdiv_le : (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) ≤ 2 * (L : ℝ) ^ 4 / (L : ℝ) ^ 8 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hR_eq : (R : ℝ) = (L : ℝ) ^ 8 := by dsimp [R]; push_cast; rfl
        rw [hR_eq]
        nlinarith [h2L_le_2H]
      calc ((3 ^ a_poly L : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)))
          ≤ (3 * (L : ℝ) ^ 2 / 2) * (2 * (L : ℝ) ^ 4 / (L : ℝ) ^ 8) :=
            mul_le_mul (by linarith) hdiv_le (by positivity) (by positivity)
        _ = 3 * (L : ℝ) ^ 6 / (L : ℝ) ^ 8 := by ring
        _ ≤ 3 / (L : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hLr_pos]
            calc (3 * (L : ℝ) ^ 6) * (L : ℝ) = 3 * (L : ℝ) ^ 7 := by ring
              _ ≤ 3 * (L : ℝ) ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLr_ge1 (by omega)) (by norm_num)
    have ht4_fac : 1 + (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤ 2 := by
      have hH2 : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by exact_mod_cast (by omega : H + 1 ≤ 2 * H)
      have hH_L4 : (H : ℝ) * (L : ℝ) ^ 4 ≤ (2 : ℝ) ^ L := by exact_mod_cast hH_le_box
      have h6 : (6 : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast (by nlinarith [hL64] : 6 ≤ L ^ 2)
      have hnum_le : (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) ≤ (2 ^ L : ℝ) :=
        calc (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) ≤ (3 * (L : ℝ) ^ 2) * (2 * (H : ℝ)) :=
              mul_le_mul h3a_R hH2 (by positivity) (by positivity)
          _ = (6 * (L : ℝ) ^ 2) * (H : ℝ) := by ring
          _ ≤ ((L : ℝ) ^ 2 * (L : ℝ) ^ 2) * (H : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 (by positivity)) (by positivity)
          _ = (H : ℝ) * (L : ℝ) ^ 4 := by ring
          _ ≤ (2 : ℝ) ^ L := hH_L4
      linarith [(div_le_one (by positivity : (0 : ℝ) < (2 ^ L : ℝ))).mpr hnum_le]
    have ht4 : (1 + (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε ≤
        2 * C_avg * C_u9 / (L : ℝ) := by
      have hRe : (R : ℝ) * ε = (C_avg * ((L : ℝ) ^ 9 * (2 : ℝ) ^ (-fracAvgDecayRate ρ * (L : ℝ)))) / (L : ℝ) := by
        dsimp [R, ε]; push_cast; field_simp [hLr_pos.ne']
      have h1 : (R : ℝ) * ε ≤ C_avg * C_u9 / (L : ℝ) := by
        rw [hRe]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (rpow_nine_mul_neg_exp_le hβ_pos L) hCavg_pos.le) hLr_pos.le
      calc _ ≤ 2 * ((R : ℝ) * ε) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right ht4_fac (by positivity)
        _ ≤ 2 * (C_avg * C_u9 / (L : ℝ)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 2 * C_avg * C_u9 / (L : ℝ) := by ring
    dsimp [term, C_tail]
    have hsplit : ((3 ^ a_poly L : ℝ) / 2) *
          (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) =
        ((3 ^ a_poly L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) +
          ((3 ^ a_poly L : ℝ) / 2) * (1 / (2 ^ L : ℝ)) +
          ((3 ^ a_poly L : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) := by ring
    rw [hsplit] at hcell
    have hsum13 : 2 / (L : ℝ) + 3 / (L : ℝ) + 3 / (L : ℝ) + 2 / (L : ℝ) + 3 / (L : ℝ) ≤ 20 / (L : ℝ) := by
      rw [← add_div, ← add_div, ← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hLr_pos.le
    have h20 : (20 + 2 * C_avg * C_u9) / (L : ℝ) = 20 / (L : ℝ) + 2 * C_avg * C_u9 / (L : ℝ) := by ring
    linarith only [ht1, ht2, ht3a, ht3b, ht3c, ht4, hcell, hsum13, h20]
  have hterm_all : ∀ L : ℕ, 2 ≤ L → term L ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ)) := by
    intro L hL
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    rw [Real.rpow_neg hLr.le, Real.rpow_one, ← div_eq_mul_inv]
    by_cases hcut : L_cut ≤ L
    · have hC : C_tail ≤ C_poly := by dsimp [C_poly]; linarith [le_max_left C_tail C_pref]
      exact (htail_bound L hcut).trans (div_le_div_of_nonneg_right hC hLr.le)
    · have hsingle : (L : ℝ) * term L ≤ C_pref := Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) * term j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity)))
        (Finset.mem_Ico.mpr ⟨hL, Nat.lt_of_not_ge hcut⟩)
      have hC : C_pref ≤ C_poly := by dsimp [C_poly]; linarith [le_max_right C_tail C_pref]
      exact ((le_div_iff₀ hLr).mpr (by linarith)).trans (div_le_div_of_nonneg_right hC hLr.le)
  have hcell_all : ∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ)) := fun L hL => by
    have h1 := hterm_all L hL
    have hnn1 : 0 ≤ 2 / (3 ^ a_poly L : ℝ) := by positivity
    have hnn2 : 0 ≤ (3 ^ a_poly L : ℝ) / (2 ^ L : ℝ) := by positivity
    dsimp [term] at h1
    linarith
  have hw1_all : ∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ)) := fun L hL => by
    have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
    have h1 := w1Dist_le_cell_mesh_add_w1CellDist (a_poly L) L hwL
    have h2 := w1CellDist_le_cellTV (a := a_poly L) hwL
    have h3 := hterm_all L hL
    dsimp [term] at h3
    linarith
  refine ⟨C_poly, hCpoly_pos, hcell_all, hw1_all, ?_⟩
  simpa using (m_step_prepending_cell_transport_and_log_depth_reduction).2.2.1 C_poly 1 a_poly hCpoly_pos (by norm_num) hterm_all

/-- **Fractional Exponential-Band Bridge 1 & Threshold A Closure:**
`FractionalDeepResonanceBudget ρ (R_frac ρ)` closes exponential `cellTV` and `w1Dist` decay
and discharges **Sub-Main Threshold A** (`O(2^((H₂(log₃ 2) - δ₀) K))`) unconditionally in `ρ`. -/
theorem fractional_exp_band_closes_threshold_a {ρ : ℝ}
    (hbud : FractionalDeepResonanceBudget ρ (R_frac ρ)) :
    ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
      (∀ L : ℕ, 1 ≤ L → cellTV (a_exp_frac ρ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
      (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
      (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ))) := by
  have hρ_pos : 0 < ρ := hbud.1
  let K₁₁ := K_frac ρ
  have hK_pos : 0 < K₁₁ := by dsimp [K₁₁]; unfold K_frac; omega
  have hR_ub : ∃ L_r : ℕ, ∀ L : ℕ, L_r ≤ L → R_frac ρ L ≤ 2 ^ (L / 2) :=
    ⟨0, fun L _ => Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (by omega : 2 ≤ 4 * K_frac ρ) (by decide))⟩
  obtain ⟨C_avg, hCavg_pos, L₁, _, havg⟩ := swap3Avg_exponential_decay_of_fractional_deep_budget hbud hR_ub
  let γ_tv : ℝ := 1 / (64 * (K₁₁ : ℝ))
  have hγ_pos : 0 < γ_tv := by dsimp [γ_tv]; positivity
  let L_cut := max L₁ (64 * K₁₁)
  let term : ℕ → ℝ := fun L =>
    2 / (3 ^ a_exp_frac ρ L : ℝ) + cellTV (a_exp_frac ρ L) L (ballotProbH 1 1 L) + (3 ^ a_exp_frac ρ L : ℝ) / (2 ^ L : ℝ)
  let C_pref : ℝ := ∑ L ∈ Finset.Ico 1 L_cut, term L * (2 : ℝ) ^ (γ_tv * (L : ℝ))
  have hCpref_nn : 0 ≤ C_pref := Finset.sum_nonneg fun L _ =>
    mul_nonneg (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity)) (by positivity)
  let C_tail : ℝ := 20 + 6 * C_avg
  let C_exp : ℝ := max C_tail C_pref + 1
  have hCexp_pos : 0 < C_exp := by positivity
  have hrate_le : 1 / (2 * (K₁₁ : ℝ)) ≤ fracAvgDecayRate ρ := by
    have hceil : (10 : ℝ) ^ 12 / ρ ≤ (K₁₁ : ℝ) := by
      dsimp [K₁₁]; unfold K_frac; exact le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
    have hprod : (10 : ℝ) ^ 12 ≤ ρ * (K₁₁ : ℝ) := by
      have := (div_le_iff₀ hρ_pos).mp hceil; linarith
    unfold fracAvgDecayRate
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have htail_bound : ∀ L : ℕ, L_cut ≤ L → term L ≤ C_tail * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    intro L hL
    have hL64 : 64 * K₁₁ ≤ L := le_trans (le_max_right _ _) hL
    have ha_eq : a_exp_frac ρ L = L / (32 * K₁₁) := by
      unfold a_exp_frac; split_ifs with hlt
      · exact absurd hlt (not_lt.mpr hL64)
      · rfl
    have havg' : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < 2 ^ (L / (4 * K₁₁)) →
        swap3Avg L ξ ≤ C_avg * (2 : ℝ) ^ (-(1 / (2 * (K₁₁ : ℝ))) * (L : ℝ)) := by
      intro ξ hne hdist
      have h0 := havg L (le_trans (le_max_left _ _) hL) ξ hne hdist
      have hexp : -fracAvgDecayRate ρ * (L : ℝ) ≤ -(1 / (2 * (K₁₁ : ℝ))) * (L : ℝ) := by
        nlinarith [hrate_le, Nat.cast_nonneg (α := ℝ) L]
      exact h0.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) hCavg_pos.le)
    have hhelper := exp_tail_bound_helper hCavg_pos hK_pos hL64 havg'
    rw [← ha_eq] at hhelper
    exact hhelper
  have hterm_all : ∀ L : ℕ, 1 ≤ L → term L ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    intro L hL
    have hcancel : (2 : ℝ) ^ (γ_tv * (L : ℝ)) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
    by_cases hcut : L_cut ≤ L
    · have hC : C_tail ≤ C_exp := by dsimp [C_exp]; linarith [le_max_left C_tail C_pref]
      exact (htail_bound L hcut).trans (mul_le_mul_of_nonneg_right hC (by positivity))
    · have hsingle : term L * (2 : ℝ) ^ (γ_tv * (L : ℝ)) ≤ C_pref :=
        Finset.single_le_sum (f := fun j : ℕ => term j * (2 : ℝ) ^ (γ_tv * (j : ℝ)))
          (fun j _ => mul_nonneg (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity)) (by positivity))
          (Finset.mem_Ico.mpr ⟨hL, Nat.lt_of_not_ge hcut⟩)
      have ht : term L ≤ C_pref * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
        calc term L = (term L * (2 : ℝ) ^ (γ_tv * (L : ℝ))) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
              rw [mul_assoc, hcancel, mul_one]
          _ ≤ C_pref * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := mul_le_mul_of_nonneg_right hsingle (by positivity)
      have hC : C_pref ≤ C_exp := by dsimp [C_exp]; linarith [le_max_right C_tail C_pref]
      exact ht.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  have hcell_all : ∀ L : ℕ, 1 ≤ L → cellTV (a_exp_frac ρ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    intro L hL
    have h1 := hterm_all L hL
    have hnn1 : 0 ≤ 2 / (3 ^ a_exp_frac ρ L : ℝ) := by positivity
    have hnn2 : 0 ≤ (3 ^ a_exp_frac ρ L : ℝ) / (2 ^ L : ℝ) := by positivity
    dsimp [term] at h1
    linarith
  have hw1_all : ∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    intro L hL
    have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
    have h1 := w1Dist_le_cell_mesh_add_w1CellDist (a_exp_frac ρ L) L hwL
    have h2 := w1CellDist_le_cellTV (a := a_exp_frac ρ L) hwL
    have h3 := hterm_all L hL
    dsimp [term] at h3
    linarith
  exact ⟨γ_tv, C_exp, hγ_pos, hCexp_pos, hcell_all, hw1_all,
    (m_step_prepending_cell_transport_and_log_depth_reduction).2.2.2 C_exp γ_tv (a_exp_frac ρ) hCexp_pos hγ_pos hterm_all⟩

end CollatzAnalytic.FractionalCheckpointBridge1ClosureCore

-- APAF Bioinformatics | FractionalCheckpointBridge1ClosureCore.lean | Approved | 2026-12-11
