/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LadderLockPathAndZ3DualityBase

/-!
# Greedy `3`-Spaced Supermartingale, Ladder Telescoping, & Pure-Arithmetic Bridge 1 (`Track 39A` Part 2)

Completes Track 39A on top of `LadderLockPathAndZ3DualityBase`:

1. **`greedy_three_spaced_supermartingale_le_one`:**
   `E[(1 - 1 / 101250)^(-greedyNSCount)] ≤ 1` by strong induction on suffix length `k` using
   `nonStubborn_three_step_cramer_contraction_universal`.
2. **`pathA_ladder_lock_telescoping`:**
   Along every path `ω : Fin R → Fin 4`, monotonicity of `a_r` telescopes all stubborn visits to
   each distinct ladder key `(a_R, u)`, proving
   `pathA 0 ω R ≤ (W₀ + 6) * nsSlices L ξ R 0 0 ω + W₀ + 3 + totalDeepLadderWidth L ξ W₀ R`.
3. **`total_deep_ladder_width_budget_closes_threshold_a` & `cf_quality_sublog_pinch_closes_poly_bridge1`:**
   Reduces **Sub-Main Threshold A** cleanly to pure-arithmetic `TotalDeepLadderWidthBudget W₀`
   and polynomial Bridge 1 to pure convergent quality `CFQualitySubLogPinch`.
-/

namespace CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore
open CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
open CollatzAnalytic.LadderLockPathAndZ3DualityBase

/-! ## 1. Greedy `3`-Spaced Non-Stubborn Supermartingale (`≤ 1`) -/

private lemma tiltedThreeStepMat_sum_fin4_eq_range_sum {L r a : ℕ} (ξ : ZMod (2 ^ L)) (ha : a ≤ 3 * r) :
    ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃ =
      ∑ b₀ : Fin 4, ∑ b₁ : Fin 4, ∑ b₂ : Fin 4,
        tiltedStepMat L ξ r a (a + b₀.1) *
          tiltedStepMat L ξ (r + 1) (a + b₀.1) (a + b₀.1 + b₁.1) *
          tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) (a + b₀.1 + b₁.1 + b₂.1) := by
  unfold tiltedThreeStepMat
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
  rw [show (∑ a₁ ∈ Finset.range (3 * (r + 1) + 1),
      ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1),
        ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1),
          tiltedStepMat L ξ r a a₁ * tiltedStepMat L ξ (r + 1) a₁ a₂ * tiltedStepMat L ξ (r + 2) a₂ a₃) =
      ∑ a₁ ∈ Finset.range (3 * (r + 1) + 1),
        tiltedStepMat L ξ r a a₁ * ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1),
          tiltedStepMat L ξ (r + 1) a₁ a₂ * ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1),
            tiltedStepMat L ξ (r + 2) a₂ a₃ from
    Finset.sum_congr rfl fun a₁ _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_; simp_rw [mul_assoc, Finset.mul_sum]]
  rw [tiltedStepMat_sum_fin4_eq_range ξ ha]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  have ha1 : a + b₀.1 ≤ 3 * (r + 1) := by have := b₀.2; omega
  rw [tiltedStepMat_sum_fin4_eq_range ξ ha1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  have ha2 : a + b₀.1 + b₁.1 ≤ 3 * (r + 2) := by have := b₁.2; omega
  rw [show (∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) a₃) =
      ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) a₃ * (1 : ℝ) from
    Finset.sum_congr rfl fun _ _ => (mul_one _).symm]
  rw [tiltedStepMat_sum_fin4_eq_range ξ ha2]
  simp only [mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ => by ring

private lemma tailPathSum_add_three {L k r a : ℕ} (ξ : ZMod (2 ^ L))
    (f : (Fin (k + 3) → Fin 4) → ℝ) :
    tailPathSum L ξ (k + 3) r a f =
      ∑ b₀ : Fin 4, ∑ b₁ : Fin 4, ∑ b₂ : Fin 4,
        tiltedStepMat L ξ r a (a + b₀.1) *
          tiltedStepMat L ξ (r + 1) (a + b₀.1) (a + b₀.1 + b₁.1) *
          tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) (a + b₀.1 + b₁.1 + b₂.1) *
          tailPathSum L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1)
            (fun ω => f (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)))) := by
  simp only [tailPathSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b₁ _ =>
    Finset.sum_congr rfl fun b₂ _ => by ring

private lemma greedyNSCount_stubborn_cons {L k r a : ℕ} (ξ : ZMod (2 ^ L))
    (hns : ¬ IsStubbornState L ξ r a) (b₀ b₁ b₂ : Fin 4) (ω : Fin k → Fin 4) :
    greedyNSCount L ξ (k + 3) r a (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω))) =
      1 + greedyNSCount L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1) ω := by
  conv_lhs => unfold greedyNSCount
  simp only [hns, not_false_eq_true, ↓reduceIte]
  have h0 : (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) 0 = b₀ := rfl
  have h1 : (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) ⟨1, by omega⟩ = b₁ := rfl
  have h2 : (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) ⟨2, by omega⟩ = b₂ := rfl
  have h3 : (fun i : Fin k => (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) ⟨i.1 + 3, by omega⟩) = ω := by
    ext i; rfl
  rw [h0, h1, h2, h3]

private lemma greedyNSCount_nonstubborn_cons {L k r a : ℕ} (ξ : ZMod (2 ^ L))
    (hst : IsStubbornState L ξ r a) (b : Fin 4) (ω : Fin (k + 2) → Fin 4) :
    greedyNSCount L ξ (k + 3) r a (Fin.cons b ω) =
      greedyNSCount L ξ (k + 2) (r + 1) (a + b.1) ω := by
  conv_lhs => unfold greedyNSCount
  simp only [hst, not_true_eq_false, ↓reduceIte, Fin.cons_zero, Fin.tail_cons]

/-- **Greedy `3`-Spaced Non-Stubborn Supermartingale (`Track 39A`):**
Across every suffix length `k` with `3 * (r + k) ≤ L` and `a ≤ 3 * r`,
`E[(1 - 1 / 101250)^(-greedyNSCount)] ≤ 1`. -/
theorem greedy_three_spaced_supermartingale_le_one (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, 3 * (r + k) ≤ L → a ≤ 3 * r →
      tailPathSum L ξ k r a (fun ω => (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ k r a ω : ℤ))) ≤ 1
  | 0, _, _, _, _ => by simp [tailPathSum, greedyNSCount]
  | 1, r, a, _, ha => by
      simp only [greedyNSCount, Int.ofNat_zero, neg_zero, zpow_zero]
      rw [← tiltedKStepRowSum_eq_tailPathSum L ξ 1 r a ha]
      exact tiltedKStepRowSum_le_one L ξ 1 r a
  | 2, r, a, _, ha => by
      simp only [greedyNSCount, Int.ofNat_zero, neg_zero, zpow_zero]
      rw [← tiltedKStepRowSum_eq_tailPathSum L ξ 2 r a ha]
      exact tiltedKStepRowSum_le_one L ξ 2 r a
  | k + 3, r, a, hkL, ha => by
      by_cases hns : ¬ IsStubbornState L ξ r a
      · rw [tailPathSum_add_three]
        have hstep : ∑ b₀ : Fin 4, ∑ b₁ : Fin 4, ∑ b₂ : Fin 4,
              tiltedStepMat L ξ r a (a + b₀.1) *
                tiltedStepMat L ξ (r + 1) (a + b₀.1) (a + b₀.1 + b₁.1) *
                tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) (a + b₀.1 + b₁.1 + b₂.1) *
                tailPathSum L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1) (fun ω =>
                  (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ (k + 3) r a
                    (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω))) : ℤ))) ≤
            (1 - 1 / 101250 : ℝ)⁻¹ * ∑ b₀ : Fin 4, ∑ b₁ : Fin 4, ∑ b₂ : Fin 4,
              tiltedStepMat L ξ r a (a + b₀.1) *
                tiltedStepMat L ξ (r + 1) (a + b₀.1) (a + b₀.1 + b₁.1) *
                tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) (a + b₀.1 + b₁.1 + b₂.1) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b₀ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b₂ _ => ?_
          have hw_nn : 0 ≤ tiltedStepMat L ξ r a (a + b₀.1) *
              tiltedStepMat L ξ (r + 1) (a + b₀.1) (a + b₀.1 + b₁.1) *
              tiltedStepMat L ξ (r + 2) (a + b₀.1 + b₁.1) (a + b₀.1 + b₁.1 + b₂.1) :=
            mul_nonneg (mul_nonneg (tiltedStepMat_nonneg _ _ _ _ _) (tiltedStepMat_nonneg _ _ _ _ _))
              (tiltedStepMat_nonneg _ _ _ _ _)
          have hsub : tailPathSum L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1) (fun ω =>
                (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ (k + 3) r a
                  (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω))) : ℤ))) ≤
              (1 - 1 / 101250 : ℝ)⁻¹ := by
            have hcongr : ∀ ω : Fin k → Fin 4,
                (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ (k + 3) r a
                  (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω))) : ℤ)) ≤
                (1 - 1 / 101250 : ℝ)⁻¹ *
                  (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ k (r + 3)
                    (a + b₀.1 + b₁.1 + b₂.1) ω : ℤ)) := fun ω => by
              rw [greedyNSCount_stubborn_cons ξ hns b₀ b₁ b₂ ω, Nat.cast_add, Nat.cast_one, neg_add,
                zpow_add₀ (by norm_num), zpow_neg_one]
            have hle := tailPathSum_le_of_le L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1) _ _ hcongr
            rw [tailPathSum_const_mul] at hle
            have ha3 : a + b₀.1 + b₁.1 + b₂.1 ≤ 3 * (r + 3) := by
              have := b₀.2; have := b₁.2; have := b₂.2; omega
            have ih := greedy_three_spaced_supermartingale_le_one L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1)
              (by omega) ha3
            exact hle.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (mul_one _))
          calc _ ≤ _ * (1 - 1 / 101250 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hsub hw_nn
            _ = _ := by ring
        rw [← tiltedThreeStepMat_sum_fin4_eq_range_sum ξ ha] at hstep
        have hcontr := nonStubborn_three_step_cramer_contraction_universal
          (S := 3 * (r + 3) + 1) ξ (by omega) ha hns
        exact hstep.trans (le_trans (mul_le_mul_of_nonneg_left hcontr (by norm_num)) (by norm_num))
      · have hst : IsStubbornState L ξ r a := not_not.mp hns
        rw [tailPathSum]
        have hsum_le1 : ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) ≤ 1 := by
          have h := tiltedStepMat_sum_fin4_eq_range ξ ha (fun _ => 1)
          simp only [mul_one] at h; rw [← h]
          exact tiltedStepMat_row_sum_le_one L (3 * (r + 1) + 1) ξ r a
        calc ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) *
              tailPathSum L ξ (k + 2) (r + 1) (a + b.1) (fun ω =>
                (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ (k + 3) r a (Fin.cons b ω) : ℤ)))
            ≤ ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * 1 := by
              refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (tiltedStepMat_nonneg _ _ _ _ _)
              have hle := tailPathSum_le_of_le L ξ (k + 2) (r + 1) (a + b.1) _ _ (fun ω =>
                le_of_eq (congrArg (fun n : ℕ => (1 - 1 / 101250 : ℝ) ^ (-(n : ℤ)))
                  (greedyNSCount_nonstubborn_cons ξ hst b ω)))
              exact hle.trans (greedy_three_spaced_supermartingale_le_one L ξ (k + 2) (r + 1) (a + b.1)
                (by omega) (by have := b.2; omega))
          _ ≤ 1 := by simpa only [mul_one] using hsum_le1
decreasing_by all_goals omega

/-! ## 2. Path-Space Ladder-Lock Telescoping & Pure-Arithmetic Bridge 1 Threshold A -/

/-- Set of distinct deep `(a_R, u)` ladder keys appearing at stubborn `(r, a)` states in `[0, R)`. -/
noncomputable def deepLadderKeys (L : ℕ) (ξ : ZMod (2 ^ L)) (W₀ R : ℕ) : Finset (ℕ × ℤ) :=
  (((Finset.range R).sigma (fun r => Finset.range (3 * r + 1))).filter (fun p =>
      IsStubbornState L ξ p.1 p.2 ∧
      W₀ < padicValNat 3 (srem (L - 3 * p.1) (proj3Residue L ξ p.1 p.2)).natAbs)).image
    (fun p => ladderKey L ξ p.1 p.2)

/-- Maximum `v₃` width observed along a fixed ladder `k = (a_R, u)` over `[0, R)`. -/
noncomputable def ladderMaxWidth (L : ℕ) (ξ : ZMod (2 ^ L)) (R : ℕ) (k : ℕ × ℤ) : ℕ :=
  (((Finset.range R).sigma (fun r => Finset.range (3 * r + 1))).filter (fun p =>
      IsStubbornState L ξ p.1 p.2 ∧ ladderKey L ξ p.1 p.2 = k)).sup
    (fun p => padicValNat 3 (srem (L - 3 * p.1) (proj3Residue L ξ p.1 p.2)).natAbs)

/-- Total width of all distinct deep ladders (`v₃ > W₀`) across slices `[0, R)`. -/
noncomputable def totalDeepLadderWidth (L : ℕ) (ξ : ZMod (2 ^ L)) (W₀ R : ℕ) : ℕ :=
  ∑ k ∈ deepLadderKeys L ξ W₀ R, ladderMaxWidth L ξ R k

private lemma le_ladderMaxWidth {L R : ℕ} {ξ : ZMod (2 ^ L)} {k : ℕ × ℤ} {r a : ℕ}
    (hr : r < R) (ha : a ≤ 3 * r) (hst : IsStubbornState L ξ r a) (hkey : ladderKey L ξ r a = k) :
    padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤ ladderMaxWidth L ξ R k := by
  let S : Finset (Σ r : ℕ, ℕ) :=
    ((Finset.range R).sigma (fun r => Finset.range (3 * r + 1))).filter
      (fun p => IsStubbornState L ξ p.1 p.2 ∧ ladderKey L ξ p.1 p.2 = k)
  let f : (Σ r : ℕ, ℕ) → ℕ :=
    fun p => padicValNat 3 (srem (L - 3 * p.1) (proj3Residue L ξ p.1 p.2)).natAbs
  have hmem : (⟨r, a⟩ : Σ _ : ℕ, ℕ) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hr,
      Finset.mem_range.mpr (Nat.lt_succ_of_le ha)⟩, hst, hkey⟩
  exact @Finset.le_sup ℕ (Σ _ : ℕ, ℕ) _ _ S f ⟨r, a⟩ hmem

private lemma card_succ_not_le_card_not (R : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range R).filter (fun j => j + 1 < R ∧ ¬ P (j + 1))).card ≤
      ((Finset.range R).filter (fun j => ¬ P j)).card := by
  let f : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h => Nat.add_right_cancel h⟩
  refine Finset.card_le_card_of_injOn f (fun j hj => ?_) (fun _ _ _ _ h => f.injective h)
  have hjf := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjf.1, hjf.2⟩

private lemma llock_range_sum_diff_eq (a : ℕ → ℕ) :
    ∀ R : ℕ, (∀ j < R, a j ≤ a (j + 1)) →
      ∑ j ∈ Finset.range R, (a (j + 1) - a j) = a R - a 0
  | 0, _ => by simp
  | R + 1, hmono => by
      have ih := llock_range_sum_diff_eq a R (fun j hj => hmono j (Nat.lt_succ_of_lt hj))
      have hR := hmono R (Nat.lt_succ_self R)
      have h0 : a 0 ≤ a R := by
        clear ih hR
        induction R with
        | zero => exact le_rfl
        | succ k hk =>
            exact le_trans (hk (fun j hj => hmono j (Nat.lt_succ_of_lt hj)))
              (hmono k (Nat.lt_succ_of_lt (Nat.lt_succ_self k)))
      rw [Finset.sum_range_succ, ih]
      omega

private lemma llock_ico_sum_diff_eq (a : ℕ → ℕ) (j₁ j₂ : ℕ) (hj12 : j₁ ≤ j₂)
    (hmono : ∀ j, j₁ ≤ j → j ≤ j₂ → a j ≤ a (j + 1)) :
    ∑ j ∈ Finset.Ico j₁ (j₂ + 1), (a (j + 1) - a j) = a (j₂ + 1) - a j₁ := by
  let b : ℕ → ℕ := fun t => a (j₁ + t)
  have hshift : ∑ j ∈ Finset.Ico j₁ (j₂ + 1), (a (j + 1) - a j) =
      ∑ t ∈ Finset.range (j₂ + 1 - j₁), (b (t + 1) - b t) := by
    have hbij : Finset.Ico j₁ (j₂ + 1) = (Finset.range (j₂ + 1 - j₁)).image (fun t => j₁ + t) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hj; exact ⟨j - j₁, by omega, by omega⟩
      · rintro ⟨t, ht, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
    refine Finset.sum_congr rfl fun t _ => by simp [b, Nat.add_assoc]
  have hsum := llock_range_sum_diff_eq b (j₂ + 1 - j₁) (fun t ht => hmono (j₁ + t) (by omega) (by omega))
  rw [hshift, hsum]
  dsimp [b]
  have hadd : j₁ + (j₂ + 1 - j₁) = j₂ + 1 := by omega
  rw [hadd, Nat.add_zero]

private lemma llock_fiber_diff_bound (L W₀ R : ℕ) (ξ : ZMod (2 ^ L)) (a : ℕ → ℕ)
    (hmono : ∀ j < R, a j ≤ a (j + 1)) (ha_le : ∀ j < R, a j ≤ 3 * j)
    (hlock : ∀ j < R, IsStubbornState L ξ j (a j) → j + 1 < R → IsStubbornState L ξ (j + 1) (a (j + 1)) →
      ladderKey L ξ (j + 1) (a (j + 1)) = ladderKey L ξ j (a j))
    (S_int : Finset ℕ) (hS_sub : ∀ j ∈ S_int, j < R ∧ IsStubbornState L ξ j (a j) ∧ j + 1 < R ∧ IsStubbornState L ξ (j + 1) (a (j + 1)))
    (k : ℕ × ℤ) (hk : k ∈ S_int.image (fun j => ladderKey L ξ j (a j))) :
    ∑ j ∈ S_int.filter (fun j => ladderKey L ξ j (a j) = k), (a (j + 1) - a j) ≤
      if k ∈ deepLadderKeys L ξ W₀ R then ladderMaxWidth L ξ R k else W₀ := by
  let Ak := S_int.filter (fun j => ladderKey L ξ j (a j) = k)
  have hAk_ne : Ak.Nonempty := by
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
  let j₁ := Ak.min' hAk_ne
  let j₂ := Ak.max' hAk_ne
  have hj1_mem := Finset.mem_filter.mp (Ak.min'_mem hAk_ne)
  have hj2_mem := Finset.mem_filter.mp (Ak.max'_mem hAk_ne)
  have hj12 : j₁ ≤ j₂ := Ak.min'_le j₂ (Ak.max'_mem hAk_ne)
  have hgood1 := hS_sub j₁ hj1_mem.1
  have hgood2 := hS_sub j₂ hj2_mem.1
  have hkey21 : ladderKey L ξ (j₂ + 1) (a (j₂ + 1)) = k :=
    (hlock j₂ hgood2.1 hgood2.2.1 hgood2.2.2.1 hgood2.2.2.2).trans hj2_mem.2
  have ha21_le_k1 : a (j₂ + 1) ≤ k.1 := by
    have hk1 := congrArg Prod.fst hkey21
    dsimp [ladderKey] at hk1; omega
  have hk1_eq : k.1 = a j₁ + padicValNat 3 (srem (L - 3 * j₁) (proj3Residue L ξ j₁ (a j₁))).natAbs := by
    have hk1 := congrArg Prod.fst hj1_mem.2
    dsimp [ladderKey] at hk1; exact hk1.symm
  have hsub : Ak ⊆ Finset.Ico j₁ (j₂ + 1) := fun j hj => Finset.mem_Ico.mpr
    ⟨Ak.min'_le j hj, Nat.lt_succ_of_le (Ak.le_max' j hj)⟩
  have hsum_ico := llock_ico_sum_diff_eq a j₁ j₂ hj12 (fun j _ hj2 => hmono j (by omega))
  have hdiff_le_v1 : a (j₂ + 1) - a j₁ ≤
      padicValNat 3 (srem (L - 3 * j₁) (proj3Residue L ξ j₁ (a j₁))).natAbs := by omega
  have hico_le : ∑ j ∈ Ak, (a (j + 1) - a j) ≤
      padicValNat 3 (srem (L - 3 * j₁) (proj3Residue L ξ j₁ (a j₁))).natAbs :=
    (Finset.sum_le_sum_of_subset hsub).trans (hsum_ico.symm ▸ hdiff_le_v1)
  have hj1_pair : ⟨j₁, a j₁⟩ ∈ (Finset.range R).sigma (fun r => Finset.range (3 * r + 1)) :=
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hgood1.1,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (ha_le j₁ hgood1.1))⟩
  split_ifs with hdeep
  · exact hico_le.trans (le_ladderMaxWidth hgood1.1 (ha_le j₁ hgood1.1) hgood1.2.1 hj1_mem.2)
  · refine hico_le.trans ?_
    by_contra hgt
    apply hdeep
    unfold deepLadderKeys
    exact Finset.mem_image.mpr ⟨⟨j₁, a j₁⟩, Finset.mem_filter.mpr ⟨hj1_pair, hgood1.2.1, by simpa using hgt⟩,
      hj1_mem.2⟩

/-- **Path-Space Ladder-Lock Telescoping (`Track 39A`):**
Whenever every stubborn state on `[0, R)` has `s ≠ 0` (guaranteed by `circDist L ξ < 2^(L / 2)`
and `R ≤ L / 6`), every path `ω : Fin R → Fin 4` obeys:
`pathA 0 ω R ≤ (W₀ + 6) * nsSlices L ξ R 0 0 ω + W₀ + 3 + totalDeepLadderWidth L ξ W₀ R`. -/
theorem pathA_ladder_lock_telescoping {L W₀ R : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2)) (hR : R ≤ L / 6) (ω : Fin R → Fin 4) :
    pathA 0 ω R ≤ (W₀ + 6) * nsSlices L ξ R 0 0 ω + W₀ + 3 + totalDeepLadderWidth L ξ W₀ R := by
  let a : ℕ → ℕ := pathA 0 ω
  let key : ℕ → ℕ × ℤ := fun j => ladderKey L ξ j (a j)
  let good : ℕ → Prop := fun j =>
    j < R ∧ IsStubbornState L ξ j (a j) ∧ j + 1 < R ∧ IsStubbornState L ξ (j + 1) (a (j + 1))
  have ha_step_mono : ∀ j < R, a j ≤ a (j + 1) ∧ a (j + 1) ≤ a j + 3 :=
    fun j hj => pathA_mono_step 0 ω j hj
  have hs_ne : ∀ j < R, srem (L - 3 * j) (proj3Residue L ξ j (a j)) ≠ 0 := fun j hj => by
    have hL2 : L / 2 ≤ L - 3 * j := by omega
    exact srem_proj3Residue_ne_zero_of_circDist_lt (by omega : 3 * j ≤ L) ξ hξ
      (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hL2))
  have hlock_step : ∀ j < R, IsStubbornState L ξ j (a j) → j + 1 < R →
      IsStubbornState L ξ (j + 1) (a (j + 1)) → key (j + 1) = key j := fun j hj hst _ _ => by
    have h1 := (ha_step_mono j hj).1
    have h2 := (ha_step_mono j hj).2
    have ha_step : a (j + 1) = a j + (a (j + 1) - a j) := by omega
    have hinc : a (j + 1) - a j ≤ 3 := by omega
    dsimp [key]; rw [ha_step]
    exact (stubborn_next_slice_exact_ladder_lock (by omega : 3 * (j + 1) ≤ L) hinc ξ hst
      (hs_ne j hj)).2.2.2.2.2
  have hsum_all : a R = ∑ j ∈ Finset.range R, (a (j + 1) - a j) := by
    have ha0 : a 0 = 0 := by dsimp [a]; cases R <;> rfl
    have hsum := llock_range_sum_diff_eq a R (fun j hj => (ha_step_mono j hj).1)
    omega
  let S_int := (Finset.range R).filter good
  let S_exit := (Finset.range R).filter (fun j => ¬ good j)
  have hsplit_all : a R = (∑ j ∈ S_int, (a (j + 1) - a j)) + ∑ j ∈ S_exit, (a (j + 1) - a j) := by
    rw [hsum_all, ← Finset.sum_filter_add_sum_filter_not (Finset.range R) good]
  let E_set := (Finset.range R).filter (fun j => j + 1 = R ∨ ¬ IsStubbornState L ξ (j + 1) (a (j + 1)))
  have hE_card : E_set.card ≤ nsSlices L ξ R 0 0 ω + 1 := by
    let E₀ := E_set.filter (fun j => j + 1 < R)
    have hsub_union : E_set ⊆ E₀ ∪ (if 0 < R then {R - 1} else ∅) := by
      intro j hj
      have hjR := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      by_cases hlt : j + 1 < R
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hlt⟩)
      · have hRpos : 0 < R := by omega
        have heq : j = R - 1 := by omega
        exact Finset.mem_union_right _ (by simp [hRpos, heq])
    have hE0_inj : E₀.card ≤ nsSlices L ξ R 0 0 ω := by
      have hsub_e0 : E₀ ⊆ (Finset.range R).filter (fun j => j + 1 < R ∧ ¬ IsStubbornState L ξ (j + 1) (a (j + 1))) := by
        intro j hj
        have hj1 := Finset.mem_filter.mp hj
        have hjE := Finset.mem_filter.mp hj1.1
        have hnst : ¬ IsStubbornState L ξ (j + 1) (a (j + 1)) := by
          rcases hjE.2 with heq | hn
          · omega
          · exact hn
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_range.mp hjE.1), hj1.2, hnst⟩
      have hstep := card_succ_not_le_card_not R (fun j => IsStubbornState L ξ j (a j))
      have hns_eq : ((Finset.range R).filter (fun j => ¬ IsStubbornState L ξ j (a j))).card ≤
          nsSlices L ξ R 0 0 ω := by
        refine Finset.card_le_card_of_injOn id (fun j hj => ?_) (fun _ _ _ _ h => h)
        have hjf := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hjf.1, by rw [Nat.zero_add]; exact hjf.2⟩
      exact (Finset.card_le_card hsub_e0).trans (hstep.trans hns_eq)
    have hsing : (if 0 < R then ({R - 1} : Finset ℕ) else ∅).card ≤ 1 := by split_ifs <;> simp
    exact (Finset.card_le_card hsub_union).trans ((Finset.card_union_le _ _).trans (by omega))
  have hS_exit_card : S_exit.card ≤ 2 * nsSlices L ξ R 0 0 ω + 1 := by
    have hsub : S_exit ⊆ (Finset.range R).filter (fun j => ¬ IsStubbornState L ξ j (a j)) ∪ E_set := by
      intro j hj
      have hjf := Finset.mem_filter.mp hj
      have hjR := Finset.mem_range.mp hjf.1
      by_cases hst : IsStubbornState L ξ j (a j)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjf.1, ?_⟩)
        by_contra hcon
        push Not at hcon
        exact hjf.2 ⟨hjR, hst, by omega, hcon.2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjf.1, hst⟩)
    have hns_card : ((Finset.range R).filter (fun j => ¬ IsStubbornState L ξ j (a j))).card = nsSlices L ξ R 0 0 ω := by
      simp [nsSlices, a]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hS_exit_sum : ∑ j ∈ S_exit, (a (j + 1) - a j) ≤ 6 * nsSlices L ξ R 0 0 ω + 3 := by
    calc ∑ j ∈ S_exit, (a (j + 1) - a j)
        ≤ ∑ _j ∈ S_exit, 3 := Finset.sum_le_sum fun j hj => by
          have hst := ha_step_mono j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
          omega
      _ = 3 * S_exit.card := by simp [Finset.sum_const, mul_comm]
      _ ≤ 3 * (2 * nsSlices L ξ R 0 0 ω + 1) := Nat.mul_le_mul_left 3 hS_exit_card
      _ = 6 * nsSlices L ξ R 0 0 ω + 3 := by ring
  let K_vis := S_int.image key
  have hfiber : ∑ j ∈ S_int, (a (j + 1) - a j) =
      ∑ k ∈ K_vis, ∑ j ∈ S_int.filter (fun j => key j = k), (a (j + 1) - a j) := by
    symm; exact Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem key hj) _
  have hK_card : K_vis.card ≤ nsSlices L ξ R 0 0 ω + 1 := by
    let allForK : ℕ × ℤ → Finset ℕ := fun k =>
      (Finset.range R).filter (fun j => IsStubbornState L ξ j (a j) ∧ key j = k)
    have hne_all : ∀ k ∈ K_vis, (allForK k).Nonempty := fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      have hgood := (Finset.mem_filter.mp hj).2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgood.1, hgood.2.1, rfl⟩⟩
    let jLast : ℕ × ℤ → ℕ := fun k => if hk : k ∈ K_vis then (allForK k).max' (hne_all k hk) else 0
    have hjLast_eq : ∀ k (hk : k ∈ K_vis), jLast k = (allForK k).max' (hne_all k hk) := fun k hk => by
      dsimp [jLast]; split_ifs; rfl
    have hjLast_mem_E : ∀ k ∈ K_vis, jLast k ∈ E_set := fun k hk => by
      rw [hjLast_eq k hk]
      have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem (allForK k) (hne_all k hk))
      have hjR := Finset.mem_range.mp hmax_mem.1
      refine Finset.mem_filter.mpr ⟨hmax_mem.1, ?_⟩
      by_cases h1 : (allForK k).max' (hne_all k hk) + 1 = R
      · exact Or.inl h1
      · right; intro hst1
        have hjm1 : (allForK k).max' (hne_all k hk) + 1 < R := by omega
        have hkey1 := (hlock_step _ hjR hmax_mem.2.1 hjm1 hst1).trans hmax_mem.2.2
        have hmem_succ : (allForK k).max' (hne_all k hk) + 1 ∈ allForK k :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm1, hst1, hkey1⟩
        have hle := Finset.le_max' (allForK k) _ hmem_succ
        omega
    have hjLast_inj : Set.InjOn jLast K_vis := fun k₁ hk₁ k₂ hk₂ heq => by
      have hm1 := Finset.mem_filter.mp (Finset.max'_mem (allForK k₁) (hne_all k₁ hk₁))
      have hm2 := Finset.mem_filter.mp (Finset.max'_mem (allForK k₂) (hne_all k₂ hk₂))
      have h1 : key (jLast k₁) = k₁ := by rw [hjLast_eq k₁ hk₁]; exact hm1.2.2
      have h2 : key (jLast k₂) = k₂ := by rw [hjLast_eq k₂ hk₂]; exact hm2.2.2
      rw [← h1, ← h2, heq]
    exact (Finset.card_le_card_of_injOn jLast hjLast_mem_E hjLast_inj).trans hE_card
  have hk_sum_bound : ∀ k ∈ K_vis,
      ∑ j ∈ S_int.filter (fun j => key j = k), (a (j + 1) - a j) ≤
        if k ∈ deepLadderKeys L ξ W₀ R then ladderMaxWidth L ξ R k else W₀ :=
    fun k hk => llock_fiber_diff_bound L W₀ R ξ a (fun j hj => (ha_step_mono j hj).1)
      (fun j hj => by simpa [a] using pathA_le_add_three_mul 0 ω j hj.le)
      hlock_step S_int (fun j hj => (Finset.mem_filter.mp hj).2) k hk
  let K_deep := K_vis.filter (fun k => k ∈ deepLadderKeys L ξ W₀ R)
  let K_shal := K_vis.filter (fun k => k ∉ deepLadderKeys L ξ W₀ R)
  have hS_int_bound : ∑ j ∈ S_int, (a (j + 1) - a j) ≤
      W₀ * (nsSlices L ξ R 0 0 ω + 1) + totalDeepLadderWidth L ξ W₀ R := by
    rw [hfiber]
    calc ∑ k ∈ K_vis, ∑ j ∈ S_int.filter (fun j => key j = k), (a (j + 1) - a j)
        ≤ ∑ k ∈ K_vis, (if k ∈ deepLadderKeys L ξ W₀ R then ladderMaxWidth L ξ R k else W₀) :=
          Finset.sum_le_sum hk_sum_bound
      _ = (∑ k ∈ K_deep, ladderMaxWidth L ξ R k) + ∑ _k ∈ K_shal, W₀ := by
          rw [← Finset.sum_filter_add_sum_filter_not K_vis (fun k => k ∈ deepLadderKeys L ξ W₀ R)]
          congr 1
          · refine Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
          · refine Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
      _ ≤ totalDeepLadderWidth L ξ W₀ R + W₀ * K_vis.card := by
          have h1 : ∑ k ∈ K_deep, ladderMaxWidth L ξ R k ≤ totalDeepLadderWidth L ξ W₀ R :=
            Finset.sum_le_sum_of_subset (fun _ hk => (Finset.mem_filter.mp hk).2)
          have h2 : ∑ _k ∈ K_shal, W₀ ≤ W₀ * K_vis.card := by
            simp only [Finset.sum_const, smul_eq_mul, mul_comm _ W₀]
            exact Nat.mul_le_mul_left W₀ (Finset.card_le_card (Finset.filter_subset _ _))
          omega
      _ ≤ totalDeepLadderWidth L ξ W₀ R + W₀ * (nsSlices L ξ R 0 0 ω + 1) := by
          linarith [Nat.mul_le_mul_left W₀ hK_card]
      _ = W₀ * (nsSlices L ξ R 0 0 ω + 1) + totalDeepLadderWidth L ξ W₀ R := by ring
  linarith [hsplit_all, hS_int_bound, hS_exit_sum]

/-- Constant `K_lad W₀` governing exponential `γ_tv` and frequency bandwidth `R_lad W₀`. -/
def K_lad (W₀ : ℕ) : ℕ := 26000000 * (W₀ + 6)

/-- Exponential frequency band `R_lad W₀ L = 2 ^ (L / (4 * K_lad W₀))`. -/
def R_lad (W₀ L : ℕ) : ℕ := 2 ^ (L / (4 * K_lad W₀))

/-- Exponential depth schedule `a_lad W₀ L = L / (32 * K_lad W₀)` (with `1` floor). -/
def a_lad (W₀ L : ℕ) : ℕ := if L < 64 * K_lad W₀ then 1 else L / (32 * K_lad W₀)

/-- **Pure-Arithmetic Total Deep-Ladder Width Budget (`Track 39A`, `DE-0102/0104/0106`-Safe):**
Purely deterministic, probability-free condition `totalDeepLadderWidth L ξ W₀ (L / 6) ≤ L / 6`.
Zero Markov mass assumptions, zero `binomTailBad`, zero `r_burn`! -/
def TotalDeepLadderWidthBudget (W₀ : ℕ) : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_lad W₀ L →
    totalDeepLadderWidth L ξ W₀ (L / 6) ≤ L / 6

private lemma llock_one_sub_inv_pow_le_half (n : ℕ) (hn : 1 ≤ n) :
    (1 - 1 / (n : ℝ)) ^ n ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by linarith only [Real.add_one_le_exp (-(1 / (n : ℝ)))]
  have hpow := pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hn) h1 n
  rw [← Real.exp_nat_mul, show (n : ℝ) * -(1 / (n : ℝ)) = -1 by field_simp [hn_pos.ne'], Real.exp_neg] at hpow
  exact hpow.trans ((inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith only [Real.exp_one_gt_d9])).trans (by norm_num))

private lemma half_pow_div_add_one_le_rpow {Kc L : ℕ} (hKc : 0 < Kc) :
    (1 / 2 : ℝ) ^ (L / Kc + 1) ≤ (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := by
  have hKcR : (0 : ℝ) < (Kc : ℝ) := by exact_mod_cast hKc
  have hdiv_mod := Nat.div_add_mod L Kc
  have hmod_lt : L % Kc < Kc := Nat.mod_lt L hKc
  have hdiv : L ≤ Kc * (L / Kc + 1) := by nlinarith
  have hdivR : (L : ℝ) ≤ (Kc : ℝ) * ((L / Kc + 1 : ℕ) : ℝ) := by exact_mod_cast hdiv
  have hlt : (1 / (Kc : ℝ)) * (L : ℝ) ≤ ((L / Kc + 1 : ℕ) : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKcR]; linarith
  have heq : (1 / 2 : ℝ) ^ (L / Kc + 1) = (2 : ℝ) ^ (-((L / Kc + 1 : ℕ) : ℝ)) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  rw [heq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private lemma llock_c0_kmin_le_half_rpow (Kc L : ℕ) (hKc : 0 < Kc) :
    (1 - 1 / 101250 : ℝ) ^ (101250 * (L / Kc + 2)) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := by
  have hbase : (1 - 1 / 101250 : ℝ) ^ 101250 ≤ 1 / 2 := by
    have h0 := llock_one_sub_inv_pow_le_half 101250 (by norm_num)
    rwa [Nat.cast_ofNat] at h0
  have hnonneg : (0 : ℝ) ≤ (1 - 1 / 101250 : ℝ) ^ 101250 :=
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 101250) 101250
  have h1 : (1 - 1 / 101250 : ℝ) ^ (101250 * (L / Kc + 2)) ≤ (1 / 2 : ℝ) ^ (L / Kc + 2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hnonneg hbase _
  have h2 : (1 / 2 : ℝ) ^ (L / Kc + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (L / Kc + 1) := by rw [pow_succ']
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left (half_pow_div_add_one_le_rpow hKc) (by norm_num))

private lemma llock_chernoff_tail_le_half_rpow (Kc L R : ℕ) (hKc : 0 < Kc)
    (hR : 8 * (L / Kc + 2) ≤ R) :
    (91 / 100 : ℝ) ^ R ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := by
  have hpow_R : (91 / 100 : ℝ) ^ R ≤ (91 / 100 : ℝ) ^ (8 * (L / Kc + 2)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hR
  have h8_le : (91 / 100 : ℝ) ^ 8 ≤ (1 / 2 : ℝ) := by norm_num
  have hpow_half : (91 / 100 : ℝ) ^ (8 * (L / Kc + 2)) ≤ (1 / 2 : ℝ) ^ (L / Kc + 2) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) h8_le _
  have h2 : (1 / 2 : ℝ) ^ (L / Kc + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (L / Kc + 1) := by rw [pow_succ']
  exact hpow_R.trans (hpow_half.trans (h2 ▸ mul_le_mul_of_nonneg_left (half_pow_div_add_one_le_rpow hKc) (by norm_num)))

/-- **Sub-Main Threshold A Closure via `TotalDeepLadderWidthBudget` (`Track 39A`):**
Purely arithmetic `TotalDeepLadderWidthBudget W₀` unconditionally discharges exponential `cellTV`,
exponential `w1Dist`, and **Sub-Main Threshold A** (`O(2^((H₂(log₃ 2) - δ₀) * K))`). -/
theorem total_deep_ladder_width_budget_closes_threshold_a {W₀ : ℕ}
    (hbud : TotalDeepLadderWidthBudget W₀) :
    ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
      (∀ L : ℕ, 1 ≤ L → cellTV (a_lad W₀ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
      (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
      (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
        let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ))) := by
  rcases hbud with ⟨L₀, hL₀⟩
  let Kc := K_lad W₀
  have hKc_pos : 0 < Kc := by dsimp [Kc]; unfold K_lad; omega
  refine exp_band_closes_of_tilted_dp_exp_decay hKc_pos (a_lad W₀)
    (fun L hL => by unfold a_lad; split_ifs with hlt <;> [exact absurd hlt (not_lt.mpr hL); rfl])
    (max L₀ (15000000 * (W₀ + 6))) fun L hL ξ hξ hdist => ?_
  have hL0' : L₀ ≤ L := le_trans (le_max_left _ _) hL
  have hL_big : 15000000 * (W₀ + 6) ≤ L := le_trans (le_max_right _ _) hL
  let R := L / 6
  have hR3 : 3 * R ≤ L := by dsimp [R]; omega
  have hdist_half : circDist L ξ < 2 ^ (L / 2) := by
    have hle : L / (4 * Kc) ≤ L / 2 := Nat.div_le_div_left (by dsimp [Kc]; unfold K_lad; omega) (by decide)
    exact lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hle)
  have hdw : totalDeepLadderWidth L ξ W₀ R ≤ R := hL₀ L hL0' ξ hξ hdist
  have hK_greedy : ∀ ω : Fin R → Fin 4, 3 * R ≤ 2 * pathA 0 ω R →
      101250 * (L / Kc + 2) ≤ greedyNSCount L ξ R 0 0 ω := fun ω h3R => by
    have htele := pathA_ladder_lock_telescoping (W₀ := W₀) ξ hξ hdist_half (by dsimp [R]; omega) ω
    have hns := nsSlices_le_three_mul_greedy_add_two L ξ R 0 0 ω
    have hR_lb : R ≤ 2 * (W₀ + 6) * nsSlices L ξ R 0 0 ω + 2 * W₀ + 6 := by
      have hmul : 2 * ((W₀ + 6) * nsSlices L ξ R 0 0 ω) = 2 * (W₀ + 6) * nsSlices L ξ R 0 0 ω := by ring
      omega
    have h6_lb : L ≤ 36 * (W₀ + 6) * greedyNSCount L ξ R 0 0 ω + 36 * W₀ + 185 := by
      have hm := Nat.mul_le_mul_left (2 * (W₀ + 6)) hns
      have hL_R : L ≤ 6 * R + 5 := by dsimp [R]; omega
      nlinarith only [hR_lb, hm, hL_R]
    have hKc_def : Kc = 26000000 * (W₀ + 6) := rfl
    have hdiv_L : 26000000 * (W₀ + 6) * (L / Kc) ≤ L := by
      rw [← hKc_def, mul_comm Kc]; exact Nat.div_mul_le_self L Kc
    have h36_step : 36 * (W₀ + 6) * (101250 * (L / Kc + 2)) + 36 * W₀ + 185 ≤ L := by
      have hdiv_K : 3645000 * (W₀ + 6) * (L / Kc) ≤ L / 7 := by
        refine (Nat.le_div_iff_mul_le (by decide : 0 < 7)).mpr ?_
        have hmul7 : 3645000 * (W₀ + 6) * (L / Kc) * 7 = 25515000 * ((W₀ + 6) * (L / Kc)) := by ring
        have hmul26 : 26000000 * (W₀ + 6) * (L / Kc) = 26000000 * ((W₀ + 6) * (L / Kc)) := by ring
        have hle26 : 25515000 * ((W₀ + 6) * (L / Kc)) ≤ 26000000 * ((W₀ + 6) * (L / Kc)) :=
          Nat.mul_le_mul_right _ (by norm_num)
        linarith only [hmul7, hmul26, hle26, hdiv_L]
      have hc1 : 36 * (W₀ + 6) * (101250 * 2) + 36 * W₀ + 185 ≤ 7300000 * (W₀ + 6) := by
        nlinarith only
      have hc2 : 7300000 * (W₀ + 6) ≤ L / 2 := by
        have hdiv2 : 14600000 * (W₀ + 6) ≤ L := by nlinarith only [hL_big]
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith only [hdiv2])
      have hsplit : 36 * (W₀ + 6) * (101250 * (L / Kc + 2)) =
          3645000 * (W₀ + 6) * (L / Kc) + 36 * (W₀ + 6) * (101250 * 2) := by ring
      set X := 3645000 * (W₀ + 6) * (L / Kc)
      set Y := 36 * (W₀ + 6) * (101250 * 2) + 36 * W₀ + 185
      have hXY : 36 * (W₀ + 6) * (101250 * (L / Kc + 2)) + 36 * W₀ + 185 = X + Y := by
        dsimp [X, Y]; linarith only [hsplit]
      rw [hXY]
      omega
    by_contra hlt_g
    have hg_le : greedyNSCount L ξ R 0 0 ω + 1 ≤ 101250 * (L / Kc + 2) := Nat.lt_of_not_ge hlt_g
    have hm1 : 36 * (W₀ + 6) * (greedyNSCount L ξ R 0 0 ω + 1) ≤ 36 * (W₀ + 6) * (101250 * (L / Kc + 2)) :=
      Nat.mul_le_mul_left _ hg_le
    nlinarith only [h6_lb, h36_step, hm1, show (1 : ℕ) ≤ 36 * (W₀ + 6) by omega]
  let c₀ : ℝ := 1 - 1 / 101250
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; norm_num
  let Kmin := 101250 * (L / Kc + 2)
  have hright : tailPathSum L ξ R 0 0 (fun ω => if 3 * R ≤ 2 * pathA 0 ω R then 1 else 0) ≤
      c₀ ^ Kmin := by
    have hpt : ∀ ω : Fin R → Fin 4, (if 3 * R ≤ 2 * pathA 0 ω R then (1 : ℝ) else 0) ≤
        c₀ ^ Kmin * c₀ ^ (-(greedyNSCount L ξ R 0 0 ω : ℤ)) := fun ω => by
      split_ifs with h3R
      · have hle_g := hK_greedy ω h3R
        have hpow_le : c₀ ^ greedyNSCount L ξ R 0 0 ω ≤ c₀ ^ Kmin :=
          pow_le_pow_of_le_one hc₀_pos.le (by dsimp [c₀]; norm_num) hle_g
        have hinv : c₀ ^ (-(greedyNSCount L ξ R 0 0 ω : ℤ)) = (c₀ ^ greedyNSCount L ξ R 0 0 ω)⁻¹ := by
          rw [zpow_neg, zpow_natCast]
        rw [hinv, ← div_eq_mul_inv, one_le_div (pow_pos hc₀_pos _)]
        exact hpow_le
      · positivity
    have h1 := tailPathSum_le_of_le L ξ R 0 0 _ _ hpt
    rw [tailPathSum_const_mul] at h1
    have hsm := greedy_three_spaced_supermartingale_le_one L ξ R 0 0 (by omega : 3 * (0 + R) ≤ L) (by omega)
    exact h1.trans ((mul_le_mul_of_nonneg_left hsm (by positivity)).trans_eq (mul_one _))
  have hc0_half : c₀ ^ Kmin ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) :=
    llock_c0_kmin_le_half_rpow Kc L hKc_pos
  have hleft_half : (91 / 100 : ℝ) ^ R ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := by
    have hR_ge : 8 * (L / Kc + 2) ≤ R := by
      have hKc_ge : 26000000 ≤ Kc := by dsimp [Kc]; unfold K_lad; omega
      have hdiv_le : L / Kc ≤ L / 26000000 := Nat.div_le_div_left hKc_ge (by decide)
      dsimp [R]; omega
    exact llock_chernoff_tail_le_half_rpow Kc L R hKc_pos hR_ge
  have htot : tailPathSum L ξ R 0 0 (fun _ => 1) ≤
      tailPathSum L ξ R 0 0 (fun ω => if 2 * pathA 0 ω R < 3 * R then 1 else 0) +
        tailPathSum L ξ R 0 0 (fun ω => if 3 * R ≤ 2 * pathA 0 ω R then 1 else 0) := by
    rw [← tailPathSum_add]
    refine tailPathSum_le_of_le L ξ R 0 0 _ _ fun ω => ?_
    by_cases h : 2 * pathA 0 ω R < 3 * R <;> by_cases h2 : 3 * R ≤ 2 * pathA 0 ω R <;>
      simp only [h, h2, ↓reduceIte] <;> linarith
  have hdp_le_mass : tiltedTransferDP L ξ ≤ tiltedSliceMass L ξ R := tiltedTransferDP_le_sliceMass ξ hR3
  rw [tiltedSliceMass_eq_tailPathSum] at hdp_le_mass
  calc tiltedTransferDP L ξ ≤ tailPathSum L ξ R 0 0 (fun _ => 1) := hdp_le_mass
    _ ≤ tailPathSum L ξ R 0 0 (fun ω => if 2 * pathA 0 ω R < 3 * R then 1 else 0) +
          tailPathSum L ξ R 0 0 (fun ω => if 3 * R ≤ 2 * pathA 0 ω R then 1 else 0) := htot
    _ ≤ (91 / 100 : ℝ) ^ R + c₀ ^ Kmin := add_le_add (cramer_left_tail_chernoff_91_100 L R ξ) hright
    _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) +
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := add_le_add hleft_half hc0_half
    _ = (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := by ring

/-! ## 3. Pure-Arithmetic Continued-Fraction Bridge 1 Polynomial Closure -/

/-- Sub-logarithmic `3`-adic CF depth schedule `W_cf M = M / (267300000 * (Nat.log 2 (2 * M) + 1))`. -/
def W_cf (M : ℕ) : ℕ := M / (267300000 * (Nat.log 2 (2 * M) + 1))

/-- **Pure Continued-Fraction Convergent Quality Pinch (`Track 39A`):**
Every close `{2, 3}` convergent `0 < |3^A u - 2^M q| < (2 * M)^8` (`A ≤ 2 * M`, `3 ∤ u`, `q ≥ 1`)
satisfies `2^M ≤ 160 * u * 3^(W_cf M)`. -/
def CFQualitySubLogPinch : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ A u q : ℕ, A ≤ 2 * M → 1 ≤ u → u % 3 ≠ 0 → 1 ≤ q →
    0 < |(3 : ℤ) ^ A * (u : ℤ) - (2 : ℤ) ^ M * (q : ℤ)| →
    |(3 : ℤ) ^ A * (u : ℤ) - (2 : ℤ) ^ M * (q : ℤ)| < ((2 * M : ℕ) : ℤ) ^ 8 →
    2 ^ M ≤ 160 * u * 3 ^ W_cf M

private lemma llock_signed_diff_eq_nat {A M : ℕ} {u q₀ : ℤ} {d : ℕ}
    (hq₀ : q₀ ≠ 0) (hd_lt : (d : ℤ) < (2 : ℤ) ^ M)
    (heq : (3 : ℤ) ^ A * u - (2 : ℤ) ^ M * q₀ = d ∨ (3 : ℤ) ^ A * u - (2 : ℤ) ^ M * q₀ = -(d : ℤ)) :
    |(3 : ℤ) ^ A * (u.natAbs : ℤ) - (2 : ℤ) ^ M * (q₀.natAbs : ℤ)| = (d : ℤ) := by
  have habs_eq : |(3 : ℤ) ^ A * u - (2 : ℤ) ^ M * q₀| = (d : ℤ) := by
    rcases heq with h | h <;> rw [h] <;> simp [abs_neg, abs_of_nonneg]
  have hqabs : (2 : ℤ) ^ M ≤ (2 : ℤ) ^ M * |q₀| :=
    le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq₀)
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ A := by positivity
  rcases le_or_gt 0 u with hu0 | hu0 <;> rcases le_or_gt 0 q₀ with hq0 | hq0
  · rw [Int.natAbs_of_nonneg hu0, Int.natAbs_of_nonneg hq0]; exact habs_eq
  · exfalso
    have hbig : (2 : ℤ) ^ M ≤ |(3 : ℤ) ^ A * u - (2 : ℤ) ^ M * q₀| := by
      have : (3 : ℤ) ^ A * u - (2 : ℤ) ^ M * q₀ ≥ (2 : ℤ) ^ M := by nlinarith [Int.le_sub_one_of_lt hq0]
      linarith [le_abs_self ((3 : ℤ) ^ A * u - (2 : ℤ) ^ M * q₀)]
    linarith
  · exfalso
    have hbig : (2 : ℤ) ^ M ≤ |(3 : ℤ) ^ A * u - (2 : ℤ) ^ M * q₀| := by
      have h3u : (3 : ℤ) ^ A * u < 0 := mul_neg_of_pos_of_neg h3pos hu0
      have hq1 : (1 : ℤ) ≤ q₀ := by omega
      have h2M : (1 : ℤ) ≤ (2 : ℤ) ^ M := one_le_pow₀ (by decide)
      have : (3 : ℤ) ^ A * u - (2 : ℤ) ^ M * q₀ ≤ -((2 : ℤ) ^ M) := by nlinarith only [h3u, hq1, h2M]
      linarith [neg_le_abs ((3 : ℤ) ^ A * u - (2 : ℤ) ^ M * q₀)]
    linarith
  · rw [Int.ofNat_natAbs_of_nonpos hu0.le, Int.ofNat_natAbs_of_nonpos hq0.le]
    calc |(3 : ℤ) ^ A * (-u) - (2 : ℤ) ^ M * (-q₀)|
        = |-((3 : ℤ) ^ A * u - (2 : ℤ) ^ M * q₀)| := by ring_nf
      _ = |(3 : ℤ) ^ A * u - (2 : ℤ) ^ M * q₀| := abs_neg _
      _ = d := habs_eq

/-- **`CFQualitySubLogPinch` Closes Polynomial Bridge 1 (`Track 39A`):**
Derives `PostBurnInSubLogThreeAdicValPinch` (`cellTV = O(L⁻¹)`, `w1Dist = O(L⁻¹)`, and
Post-Meander `K^(-3/2 - η)` sparsity) from `CFQualitySubLogPinch`. -/
theorem cf_quality_sublog_pinch_closes_poly_bridge1 (hcf : CFQualitySubLogPinch) :
    PostBurnInSubLogThreeAdicValPinch ∧
    ∃ C_poly : ℝ, 0 < C_poly ∧
      (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
      (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
      (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
            (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  rcases hcf with ⟨M₀, hM0⟩
  have hpinch : PostBurnInSubLogThreeAdicValPinch := by
    refine ⟨max (2 * M₀) 164, fun L hL ξ hξ hdist r hr_burn hr6 a ha hstub => ?_⟩
    have hLM0 : 2 * M₀ ≤ L := le_trans (le_max_left _ _) hL
    have hL164 : 164 ≤ L := le_trans (le_max_right _ _) hL
    have hrL : 3 * r ≤ L := by omega
    let M := L - 3 * r
    have hM_ge : M₀ ≤ M := by dsimp [M]; omega
    have hburn := r_burn_clears_lowpass_q_zero hL164 hr_burn hr6 hdist
    have hlock := post_burnin_cushioned_q_nonzero_and_s_lower_bound hrL ξ hξ hburn.1 hburn.2 hstub.1
    rcases hlock.2.1 with ⟨q₀, hcong⟩
    let s := srem M (proj3Residue L ξ r a)
    rcases threeFreePart_spec hlock.1 with ⟨hmul_s, hu_ne, hu_3, hcof⟩
    have hq0_ne : q₀ ≠ 0 := (hlock.2.2 q₀ hcong).1
    have hxi_abs : (srem L ξ).natAbs = circDist L ξ := acorr_srem_natAbs_eq_circDist L ξ
    have hxi_sign : srem L ξ = (circDist L ξ : ℤ) ∨ srem L ξ = -((circDist L ξ : ℤ)) := by
      rcases Int.natAbs_eq (srem L ξ) with h | h <;> [exact Or.inl (h.trans (congrArg Int.ofNat hxi_abs));
        exact Or.inr (h.trans (congrArg Neg.neg (congrArg Int.ofNat hxi_abs)))]
    have hsub_eq : (3 : ℤ) ^ (a + 1 + padicValNat 3 s.natAbs) * threeFreePart s - (2 : ℤ) ^ M * q₀ = srem L ξ := by
      rw [pow_add, mul_assoc, hmul_s]; exact hcong
    have hdist_lt_2M : (circDist L ξ : ℤ) < (2 : ℤ) ^ M := by
      have : 2 * circDist L ξ ≤ 2 ^ M := hburn.2
      have h2pos : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by decide)
      exact_mod_cast (by omega : circDist L ξ < 2 ^ M)
    have hdiff_eq : |(3 : ℤ) ^ (a + 1 + padicValNat 3 s.natAbs) * (cofactor3 s.natAbs : ℤ) - (2 : ℤ) ^ M * (q₀.natAbs : ℤ)| =
        (circDist L ξ : ℤ) := by
      rw [← hcof]
      exact llock_signed_diff_eq_nat hq0_ne hdist_lt_2M (hxi_sign.imp (fun h => hsub_eq.trans h) (fun h => hsub_eq.trans h))
    have hA_le : a + 1 + padicValNat 3 s.natAbs ≤ 2 * M := by
      have hv_lt : padicValNat 3 s.natAbs + 7 ≤ M := by
        have h1 : 2 ^ (padicValNat 3 s.natAbs + 7) = 128 * 2 ^ padicValNat 3 s.natAbs := by ring
        have h2 : 128 * 2 ^ padicValNat 3 s.natAbs ≤ 160 * 3 ^ padicValNat 3 s.natAbs :=
          Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
        have h3 : 160 * 3 ^ padicValNat 3 s.natAbs ≤ 160 * s.natAbs := by
          have hthis : 3 ^ padicValNat 3 s.natAbs * (threeFreePart s).natAbs = s.natAbs := by
            have h := congrArg Int.natAbs hmul_s
            rwa [Int.natAbs_mul, Int.natAbs_pow] at h
          have hpos : 0 < (threeFreePart s).natAbs := Int.natAbs_pos.mpr hu_ne
          have hle : 3 ^ padicValNat 3 s.natAbs ≤ s.natAbs :=
            calc 3 ^ padicValNat 3 s.natAbs
                ≤ 3 ^ padicValNat 3 s.natAbs * (threeFreePart s).natAbs :=
                  Nat.le_mul_of_pos_right _ hpos
              _ = s.natAbs := hthis
          exact Nat.mul_le_mul_left 160 hle
        have h4 : 160 * s.natAbs ≤ 2 ^ M := by
          have hb : 160 * |s| ≤ (2 : ℤ) ^ M := hstub.2.1
          rw [Int.abs_eq_natAbs] at hb
          exact_mod_cast hb
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      dsimp [M]; omega
    have hcd1 : 0 < (circDist L ξ : ℤ) := by
      unfold circDist
      have hvp : 0 < ξ.val := by
        by_contra h0; apply hξ; rw [← ZMod.natCast_zmod_val ξ, show ξ.val = 0 by omega, Nat.cast_zero]
      have hlt := ξ.val_lt; exact_mod_cast Nat.le_min.mpr ⟨hvp, by omega⟩
    have hcd_lt : (circDist L ξ : ℤ) < ((2 * M : ℕ) : ℤ) ^ 8 := by
      have hL2M : L ≤ 2 * M := by dsimp [M]; omega
      exact lt_of_lt_of_le (by exact_mod_cast hdist) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hL2M) 8)
    have hcof_mul : 3 ^ padicValNat 3 s.natAbs * cofactor3 s.natAbs = s.natAbs := by
      have := congrArg Int.natAbs hmul_s; rw [Int.natAbs_mul, Int.natAbs_pow, hcof] at this; simpa using this
    have hc1 : 1 ≤ cofactor3 s.natAbs := by
      have hspos : 0 < s.natAbs := Int.natAbs_pos.mpr hlock.1
      by_contra h0; have : cofactor3 s.natAbs = 0 := by omega
      rw [this, mul_zero] at hcof_mul; omega
    have hcf_bd := hM0 M hM_ge (a + 1 + padicValNat 3 s.natAbs) (cofactor3 s.natAbs) q₀.natAbs
      hA_le hc1 (by rw [← hcof]; exact hu_3) (Int.natAbs_pos.mpr hq0_ne)
      (hdiff_eq.symm ▸ hcd1) (hdiff_eq.symm ▸ hcd_lt)
    have hW_le : W_cf M ≤ W_eff_moat L := by
      unfold W_cf W_eff_moat
      have hlog : Nat.log 2 L ≤ Nat.log 2 (2 * M) := Nat.log_mono_right (by dsimp [M]; omega)
      have hden1 : 133650000 * (Nat.log 2 L + 1) ≤ 267300000 * (Nat.log 2 (2 * M) + 1) := by nlinarith
      exact (Nat.div_le_div_right (by dsimp [M]; omega : M ≤ L)).trans
        (Nat.div_le_div_left hden1 (by positivity))
    have hbox_nat : 160 * 3 ^ padicValNat 3 s.natAbs * cofactor3 s.natAbs ≤ 2 ^ M := by
      have hb : 160 * |s| ≤ (2 : ℤ) ^ M := hstub.2.1
      rw [Int.abs_eq_natAbs] at hb
      have hbN : 160 * s.natAbs ≤ 2 ^ M := by exact_mod_cast hb
      calc 160 * 3 ^ padicValNat 3 s.natAbs * cofactor3 s.natAbs
          = 160 * (3 ^ padicValNat 3 s.natAbs * cofactor3 s.natAbs) := by ring
        _ = 160 * s.natAbs := by rw [hcof_mul]
        _ ≤ 2 ^ M := hbN
    have hpow_le : 3 ^ padicValNat 3 s.natAbs ≤ 3 ^ W_cf M := by
      have h1 : 160 * cofactor3 s.natAbs * 3 ^ padicValNat 3 s.natAbs ≤ 160 * cofactor3 s.natAbs * 3 ^ W_cf M := by
        linarith only [hbox_nat, hcf_bd]
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    exact le_trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hpow_le) hW_le
  exact ⟨hpinch, moat_escape_closes_poly_and_deep_mass_closes_threshold_a.1 hpinch⟩

end CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore

-- APAF Bioinformatics | LadderLockSupermartingaleAndZ3DualityCore.lean | Approved | 2026-12-13
