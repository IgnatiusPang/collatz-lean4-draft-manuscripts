/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PathConstrainedNonZeroQBridge1Core

/-!
# Cramér Binomial Fourth-Moment Escape & `B`-Step Ladder Strip (`Track 41A` Part 1)

Modular foundation for Track 41A (Diffusive Gambler's Ruin Bridge 1):

1. **`cramerProb3`, `tiltedStepMat_le_cramerProb3`, & Single-Step Moments:**
   Dominates `tiltedStepMat L ξ r a (a + b.1)` by the exact `Binomial(3, cramerP0)` weights
   `cramerProb3 b`, proves `E[Z] = 0`, `3 / 2 < cramerSigmaSq`, and strict platykurtosis
   `cramerMu4 ≤ 3 * cramerSigmaSq ^ 2` from the elementary log bracket `17/27 < log 2 / log 3 < 12/19`.
2. **`cramerCenteredWalk` Moments & Paley–Zygmund Escape (`≥ 1 / 12`):**
   Inducts `E[S_B] = 0`, `E[S_B^2] = B * cramerSigmaSq`, and `E[S_B^4] ≤ 3 * (B * cramerSigmaSq)^2`
   across all `B : ℕ`, then deduces `P(|S_B| ≤ T) ≤ 11 / 12` for `B = 2 * T^2 + 1`.
3. **`stubborn_b_step_ladder_product_and_strip`:**
   Iterates `stubborn_next_slice_exact_ladder_lock` across a `B`-step stubborn run to lock
   `3^ΔA * s_B = s_0` and force `|cramerCenteredWalk B ω| ≤ T` whenever both endpoints
   have `2^M ≤ 160 * 2^T * |s|`.
-/

namespace CollatzAnalytic.CramerBinomialFourthMomentEscapeBase

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore
open CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
open CollatzAnalytic.LadderLockPathAndZ3DualityBase
open CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore
open CollatzAnalytic.PathConstrainedNonZeroQBase
open CollatzAnalytic.PathConstrainedNonZeroQBridge1Core

/-! ## 1. Exact Cramér `3`-Bit Binomial Dominance & Single-Step Moments -/

/-- Exact `Binomial(3, cramerP0)` weight on `b : Fin 4`. -/
noncomputable def cramerProb3 (b : Fin 4) : ℝ :=
  ∑ t : Bool × Bool × Bool,
    if bitWeight3 t.1 t.2.1 t.2.2 = b.1
    then cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2)
    else 0

/-- Centered Cramér height step `b * log₂(3) - 3` (`(log 3 / log 2) * (b - 3 * cramerP0)`). -/
noncomputable def cramerCenteredStep (b : Fin 4) : ℝ :=
  (b.1 : ℝ) * (Real.log 3 / Real.log 2) - 3

/-- Single-step Cramér variance `3 * p₀ * q₀ * (log₂ 3)^2`. -/
noncomputable def cramerSigmaSq : ℝ :=
  3 * cramerP0 * cramerQ0 * (Real.log 3 / Real.log 2) ^ 2

/-- Single-step Cramér fourth moment `E[Z^4]`. -/
noncomputable def cramerMu4 : ℝ :=
  ∑ b : Fin 4, cramerProb3 b * (cramerCenteredStep b) ^ 4

lemma cramerProb3_nonneg (b : Fin 4) : 0 ≤ cramerProb3 b := by
  unfold cramerProb3
  refine Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · exact mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _)
  · exact le_rfl

lemma tiltedStepMat_le_cramerProb3 (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) (b : Fin 4) :
    tiltedStepMat L ξ r a (a + b.1) ≤ cramerProb3 b := by
  unfold tiltedStepMat cramerProb3
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases h1 : blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a + b.1
  · have hb : bitWeight3 t.1 t.2.1 t.2.2 = b.1 := by omega
    split_ifs
    unfold tiltedBlockWeight
    have hpq : 0 ≤ cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) :=
      mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _)
    exact (mul_le_mul_of_nonneg_left (blockWeight_le_one L ξ r a t.1 t.2.1 t.2.2) hpq).trans_eq (mul_one _)
  · split_ifs
    · exact mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _)
    · exact le_rfl

private lemma cramerProb3_sum_mul (f : Fin 4 → ℝ) :
    ∑ b : Fin 4, cramerProb3 b * f b =
      ∑ t : Bool × Bool × Bool,
        cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
          f ⟨bitWeight3 t.1 t.2.1 t.2.2, by
            unfold bitWeight3; cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> decide⟩ := by
  unfold cramerProb3
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hbw : bitWeight3 t.1 t.2.1 t.2.2 < 4 := by
    unfold bitWeight3; cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> decide
  let bt : Fin 4 := ⟨bitWeight3 t.1 t.2.1 t.2.2, hbw⟩
  rw [Finset.sum_eq_single bt]
  · simp [bt]
  · intro b _ hne
    have hne' : bitWeight3 t.1 t.2.1 t.2.2 ≠ b.1 := fun h => hne (Fin.ext h.symm)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ bt) h

lemma cramerProb3_sum_eq_one : ∑ b : Fin 4, cramerProb3 b = 1 := by
  have h := cramerProb3_sum_mul (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight3]
  have hq : cramerQ0 = 1 - cramerP0 := rfl
  rw [hq]; norm_num; ring

private lemma cramerCenteredStep_eq (b : Fin 4) :
    cramerCenteredStep b = (Real.log 3 / Real.log 2) * ((b.1 : ℝ) - 3 * cramerP0) := by
  unfold cramerCenteredStep cramerP0
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hl3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hl2, hl3]

lemma cramerProb3_centered_mean :
    ∑ b : Fin 4, cramerProb3 b * cramerCenteredStep b = 0 := by
  simp_rw [cramerCenteredStep_eq, ← mul_assoc, mul_comm _ (Real.log 3 / Real.log 2), mul_assoc,
    ← Finset.mul_sum]
  rw [cramerProb3_sum_mul]
  have h0 : ∑ t : Bool × Bool × Bool,
      cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
        ((bitWeight3 t.1 t.2.1 t.2.2 : ℝ) - 3 * cramerP0) = 0 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight3]
    have hq : cramerQ0 = 1 - cramerP0 := rfl
    rw [hq]; norm_num; ring
  rw [h0, mul_zero]

lemma cramerProb3_centered_sq :
    ∑ b : Fin 4, cramerProb3 b * (cramerCenteredStep b) ^ 2 = cramerSigmaSq := by
  have hsq : ∀ b : Fin 4, cramerProb3 b * (cramerCenteredStep b) ^ 2 =
      (Real.log 3 / Real.log 2) ^ 2 * (cramerProb3 b * ((b.1 : ℝ) - 3 * cramerP0) ^ 2) := fun b => by
    rw [cramerCenteredStep_eq]; ring
  simp_rw [hsq, ← Finset.mul_sum, cramerProb3_sum_mul]
  have hpoly : ∑ t : Bool × Bool × Bool,
      cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
        ((bitWeight3 t.1 t.2.1 t.2.2 : ℝ) - 3 * cramerP0) ^ 2 = 3 * cramerP0 * cramerQ0 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight3]
    have hq : cramerQ0 = 1 - cramerP0 := rfl
    rw [hq]; norm_num; ring
  rw [hpoly]
  unfold cramerSigmaSq; ring

private lemma cramerP0_brackets :
    (17 / 27 : ℝ) < cramerP0 ∧ cramerP0 < (12 / 19 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h17 : (17 : ℝ) * Real.log 3 < (27 : ℝ) * Real.log 2 := by
    have hpow : ((3 : ℝ) ^ 17) < ((2 : ℝ) ^ 27) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow] at hlog
  have h19 : (19 : ℝ) * Real.log 2 < (12 : ℝ) * Real.log 3 := by
    have hpow : ((2 : ℝ) ^ 19) < ((3 : ℝ) ^ 12) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow] at hlog
  unfold cramerP0
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hl3]; linarith
  · rw [div_lt_div_iff₀ hl3 (by norm_num)]; linarith

lemma cramerSigmaSq_gt_three_halves : (3 / 2 : ℝ) < cramerSigmaSq := by
  obtain ⟨hlo, hhi⟩ := cramerP0_brackets
  have hp_pos : 0 < cramerP0 := cramerP0_pos
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hl3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hrecip : Real.log 3 / Real.log 2 = cramerP0⁻¹ := by
    unfold cramerP0; field_simp [hl2, hl3]
  have hsig : cramerSigmaSq = 3 * cramerQ0 / cramerP0 := by
    unfold cramerSigmaSq; rw [hrecip]; field_simp [hp_pos.ne']
  have hq : cramerQ0 = 1 - cramerP0 := rfl
  rw [hsig, lt_div_iff₀ hp_pos, hq]
  linarith

lemma cramerMu4_lt_three_sigmaSq_sq : cramerMu4 < 3 * cramerSigmaSq ^ 2 := by
  have hqu : ∀ b : Fin 4, cramerProb3 b * (cramerCenteredStep b) ^ 4 =
      (Real.log 3 / Real.log 2) ^ 4 * (cramerProb3 b * ((b.1 : ℝ) - 3 * cramerP0) ^ 4) := fun b => by
    rw [cramerCenteredStep_eq]; ring
  have hmu4 : cramerMu4 = (Real.log 3 / Real.log 2) ^ 4 *
      (27 * (cramerP0 * cramerQ0) ^ 2 + 3 * cramerP0 * cramerQ0 * (1 - 6 * cramerP0 * cramerQ0)) := by
    unfold cramerMu4
    simp_rw [hqu, ← Finset.mul_sum, cramerProb3_sum_mul]
    congr 1
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight3]
    have hq : cramerQ0 = 1 - cramerP0 := rfl
    rw [hq]; norm_num; ring
  obtain ⟨hlo, hhi⟩ := cramerP0_brackets
  have hq : cramerQ0 = 1 - cramerP0 := rfl
  have h6pq : 1 < 6 * cramerP0 * cramerQ0 := by
    rw [hq]; nlinarith only [hlo, hhi]
  have hpq_pos : 0 < cramerP0 * cramerQ0 := mul_pos cramerP0_pos cramerQ0_pos
  have hl_pos : 0 < (Real.log 3 / Real.log 2) ^ 4 := by
    exact pow_pos (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))) 4
  have hsig_sq : 3 * cramerSigmaSq ^ 2 = (Real.log 3 / Real.log 2) ^ 4 * (27 * (cramerP0 * cramerQ0) ^ 2) := by
    unfold cramerSigmaSq; ring
  rw [hmu4, hsig_sq]
  refine mul_lt_mul_of_pos_left ?_ hl_pos
  nlinarith only [hpq_pos, h6pq]

/-! ## 2. Exact `B`-Step Binomial Path Moments & Paley–Zygmund Escape (`≥ 1 / 12`) -/

/-- Exact i.i.d. Cramér probability weight on `ω : Fin B → Fin 4`. -/
noncomputable def cramerPathProb (B : ℕ) (ω : Fin B → Fin 4) : ℝ :=
  ∏ i : Fin B, cramerProb3 (ω i)

/-- Centered Cramér height walk `S_B(ω) = ∑_{i<B} (b_i * log₂(3) - 3)`. -/
noncomputable def cramerCenteredWalk (B : ℕ) (ω : Fin B → Fin 4) : ℝ :=
  ∑ i : Fin B, cramerCenteredStep (ω i)

lemma cramerPathProb_nonneg (B : ℕ) (ω : Fin B → Fin 4) : 0 ≤ cramerPathProb B ω :=
  Finset.prod_nonneg fun i _ => cramerProb3_nonneg (ω i)

private def finConsEquiv (B : ℕ) : (Fin 4 × (Fin B → Fin 4)) ≃ (Fin (B + 1) → Fin 4) where
  toFun p := Fin.cons p.1 p.2
  invFun ω := (ω 0, Fin.tail ω)
  left_inv p := Prod.ext rfl (by simp)
  right_inv ω := Fin.cons_self_tail ω

private lemma sum_fin_succ_cons {B : ℕ} (G : (Fin (B + 1) → Fin 4) → ℝ) :
    ∑ ω : Fin (B + 1) → Fin 4, G ω =
      ∑ b : Fin 4, ∑ ω : Fin B → Fin 4, G (Fin.cons b ω) := by
  rw [← Equiv.sum_comp (finConsEquiv B) G, Fintype.sum_prod_type]
  dsimp [finConsEquiv]

private lemma cramerPathProb_cons {B : ℕ} (b : Fin 4) (ω : Fin B → Fin 4) :
    cramerPathProb (B + 1) (Fin.cons b ω) = cramerProb3 b * cramerPathProb B ω := by
  unfold cramerPathProb
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp

private lemma cramerCenteredWalk_cons {B : ℕ} (b : Fin 4) (ω : Fin B → Fin 4) :
    cramerCenteredWalk (B + 1) (Fin.cons b ω) = cramerCenteredStep b + cramerCenteredWalk B ω := by
  unfold cramerCenteredWalk
  rw [Fin.sum_univ_succ, Fin.cons_zero]
  simp

lemma cramerPathProb_sum_eq_one : ∀ B : ℕ, ∑ ω : Fin B → Fin 4, cramerPathProb B ω = 1
  | 0 => by simp [cramerPathProb]
  | B + 1 => by
      rw [sum_fin_succ_cons]
      simp_rw [cramerPathProb_cons, ← Finset.mul_sum, cramerPathProb_sum_eq_one B, mul_one,
        cramerProb3_sum_eq_one]

lemma cramerCenteredWalk_first_moment :
    ∀ B : ℕ, ∑ ω : Fin B → Fin 4, cramerPathProb B ω * cramerCenteredWalk B ω = 0
  | 0 => by rw [Fintype.sum_unique]; unfold cramerCenteredWalk; simp
  | B + 1 => by
      rw [sum_fin_succ_cons]
      have hterm : ∀ b : Fin 4, ∀ ω : Fin B → Fin 4,
          cramerPathProb (B + 1) (Fin.cons b ω) * cramerCenteredWalk (B + 1) (Fin.cons b ω) =
            (cramerProb3 b * cramerCenteredStep b) * cramerPathProb B ω +
              cramerProb3 b * (cramerPathProb B ω * cramerCenteredWalk B ω) := fun b ω => by
        rw [cramerPathProb_cons, cramerCenteredWalk_cons]; ring
      have hinner : ∀ b : Fin 4,
          ∑ ω : Fin B → Fin 4,
              cramerPathProb (B + 1) (Fin.cons b ω) * cramerCenteredWalk (B + 1) (Fin.cons b ω) =
            cramerProb3 b * cramerCenteredStep b := fun b => by
        simp_rw [hterm b, Finset.sum_add_distrib, ← Finset.mul_sum, cramerPathProb_sum_eq_one B,
          cramerCenteredWalk_first_moment B, mul_one, mul_zero, add_zero]
      simp_rw [hinner, cramerProb3_centered_mean]

lemma cramerCenteredWalk_second_moment :
    ∀ B : ℕ, ∑ ω : Fin B → Fin 4, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 2 =
      (B : ℝ) * cramerSigmaSq
  | 0 => by rw [Fintype.sum_unique]; unfold cramerCenteredWalk; simp
  | B + 1 => by
      rw [sum_fin_succ_cons]
      have hterm : ∀ b : Fin 4, ∀ ω : Fin B → Fin 4,
          cramerPathProb (B + 1) (Fin.cons b ω) * (cramerCenteredWalk (B + 1) (Fin.cons b ω)) ^ 2 =
            (cramerProb3 b * (cramerCenteredStep b) ^ 2) * cramerPathProb B ω +
              2 * (cramerProb3 b * cramerCenteredStep b) * (cramerPathProb B ω * cramerCenteredWalk B ω) +
              cramerProb3 b * (cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 2) := fun b ω => by
        rw [cramerPathProb_cons, cramerCenteredWalk_cons]; ring
      have hinner : ∀ b : Fin 4,
          ∑ ω : Fin B → Fin 4,
              cramerPathProb (B + 1) (Fin.cons b ω) * (cramerCenteredWalk (B + 1) (Fin.cons b ω)) ^ 2 =
            cramerProb3 b * (cramerCenteredStep b) ^ 2 + cramerProb3 b * ((B : ℝ) * cramerSigmaSq) := fun b => by
        simp_rw [hterm b, Finset.sum_add_distrib, ← Finset.mul_sum, cramerPathProb_sum_eq_one B,
          cramerCenteredWalk_first_moment B, cramerCenteredWalk_second_moment B, mul_one, mul_zero, add_zero]
      simp_rw [hinner, Finset.sum_add_distrib, cramerProb3_centered_sq, ← Finset.sum_mul,
        cramerProb3_sum_eq_one, one_mul]
      push_cast; ring

lemma cramerCenteredWalk_fourth_moment_le :
    ∀ B : ℕ, ∑ ω : Fin B → Fin 4, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 4 ≤
      3 * ((B : ℝ) * cramerSigmaSq) ^ 2
  | 0 => by rw [Fintype.sum_unique]; unfold cramerCenteredWalk; simp
  | B + 1 => by
      have ih := cramerCenteredWalk_fourth_moment_le B
      rw [sum_fin_succ_cons]
      have hterm : ∀ b : Fin 4, ∀ ω : Fin B → Fin 4,
          cramerPathProb (B + 1) (Fin.cons b ω) * (cramerCenteredWalk (B + 1) (Fin.cons b ω)) ^ 4 =
            cramerProb3 b * (cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 4) +
              4 * (cramerProb3 b * cramerCenteredStep b) * (cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 3) +
              6 * (cramerProb3 b * (cramerCenteredStep b) ^ 2) * (cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 2) +
              4 * (cramerProb3 b * (cramerCenteredStep b) ^ 3) * (cramerPathProb B ω * cramerCenteredWalk B ω) +
              (cramerProb3 b * (cramerCenteredStep b) ^ 4) * cramerPathProb B ω := fun b ω => by
        rw [cramerPathProb_cons, cramerCenteredWalk_cons]; ring
      have hinner : ∀ b : Fin 4,
          ∑ ω : Fin B → Fin 4, cramerPathProb (B + 1) (Fin.cons b ω) *
              (cramerCenteredWalk (B + 1) (Fin.cons b ω)) ^ 4 =
            cramerProb3 b * (∑ ω : Fin B → Fin 4, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 4) +
              (cramerProb3 b * cramerCenteredStep b) *
                (4 * ∑ ω : Fin B → Fin 4, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 3) +
              (cramerProb3 b * (cramerCenteredStep b) ^ 2) * (6 * ((B : ℝ) * cramerSigmaSq)) +
              (cramerProb3 b * (cramerCenteredStep b) ^ 4) := fun b => by
        simp_rw [hterm b, Finset.sum_add_distrib, ← Finset.mul_sum, cramerCenteredWalk_first_moment B,
          cramerCenteredWalk_second_moment B, cramerPathProb_sum_eq_one B, mul_zero, add_zero, mul_one]
        ring
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, cramerProb3_sum_eq_one,
        cramerProb3_centered_mean, cramerProb3_centered_sq, one_mul, zero_mul, add_zero]
      change (∑ ω : Fin B → Fin 4, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 4) +
          cramerSigmaSq * (6 * ((B : ℝ) * cramerSigmaSq)) + cramerMu4 ≤
        3 * (((B + 1 : ℕ) : ℝ) * cramerSigmaSq) ^ 2
      have hmu4 := cramerMu4_lt_three_sigmaSq_sq.le
      calc (∑ ω : Fin B → Fin 4, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 4) +
            cramerSigmaSq * (6 * ((B : ℝ) * cramerSigmaSq)) + cramerMu4
          ≤ 3 * ((B : ℝ) * cramerSigmaSq) ^ 2 + 6 * cramerSigmaSq * ((B : ℝ) * cramerSigmaSq) +
              3 * cramerSigmaSq ^ 2 := add_le_add (by linarith only [ih]) hmu4
        _ = 3 * (((B + 1 : ℕ) : ℝ) * cramerSigmaSq) ^ 2 := by push_cast; ring

/-- **Paley–Zygmund Escape for Centered Cramér Binomial Walks (`Track 41A`):**
For every `T : ℕ` and `B := 2 * T ^ 2 + 1`, the survival mass inside `|S_B(ω)| ≤ T` is `≤ 11 / 12`. -/
theorem cramer_centered_binomial_escape_one_twelfth (T : ℕ) :
    let B := 2 * T ^ 2 + 1
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin B → Fin 4 => |cramerCenteredWalk B ω| ≤ (T : ℝ)),
        cramerPathProb B ω ≤ 11 / 12 := by
  intro B
  let bad := Finset.univ.filter (fun ω : Fin B → Fin 4 => |cramerCenteredWalk B ω| ≤ (T : ℝ))
  let good := Finset.univ.filter (fun ω : Fin B → Fin 4 => ¬ (|cramerCenteredWalk B ω| ≤ (T : ℝ)))
  have hsum_part : ∑ ω ∈ bad, cramerPathProb B ω + ∑ ω ∈ good, cramerPathProb B ω = 1 := by
    dsimp [bad, good]
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ _, cramerPathProb_sum_eq_one B]
  have hsq_bad : ∑ ω ∈ bad, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 2 ≤ (T : ℝ) ^ 2 := by
    calc ∑ ω ∈ bad, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 2
        ≤ ∑ ω ∈ bad, cramerPathProb B ω * (T : ℝ) ^ 2 := Finset.sum_le_sum fun ω hω => by
          have hle : |cramerCenteredWalk B ω| ≤ (T : ℝ) := (Finset.mem_filter.mp hω).2
          have hsq : (cramerCenteredWalk B ω) ^ 2 ≤ (T : ℝ) ^ 2 := by
            rw [← sq_abs (cramerCenteredWalk B ω)]
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          exact mul_le_mul_of_nonneg_left hsq (cramerPathProb_nonneg B ω)
      _ = (∑ ω ∈ bad, cramerPathProb B ω) * (T : ℝ) ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (T : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by
          calc ∑ ω ∈ bad, cramerPathProb B ω ≤ ∑ ω : Fin B → Fin 4, cramerPathProb B ω :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun ω _ _ => cramerPathProb_nonneg B ω)
            _ = 1 := cramerPathProb_sum_eq_one B) (by positivity)
      _ = (T : ℝ) ^ 2 := one_mul _
  have hT_half : (T : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * ((B : ℝ) * cramerSigmaSq) := by
    have hB : (B : ℝ) = 2 * (T : ℝ) ^ 2 + 1 := by dsimp [B]; push_cast; ring
    have hsig := cramerSigmaSq_gt_three_halves.le
    rw [hB]
    nlinarith only [hsig, show (0 : ℝ) ≤ (T : ℝ) ^ 2 by positivity]
  have hsq_split : ∑ ω ∈ bad, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 2 +
      ∑ ω ∈ good, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 2 = (B : ℝ) * cramerSigmaSq := by
    dsimp [bad, good]
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ _, cramerCenteredWalk_second_moment B]
  have hsq_good : (1 / 2 : ℝ) * ((B : ℝ) * cramerSigmaSq) ≤
      ∑ ω ∈ good, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 2 := by linarith only [hsq_bad, hsq_split, hT_half]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq good
    (fun ω => Real.sqrt (cramerPathProb B ω))
    (fun ω => Real.sqrt (cramerPathProb B ω) * (cramerCenteredWalk B ω) ^ 2)
  have hcs_lhs : ∑ ω ∈ good,
        Real.sqrt (cramerPathProb B ω) * (Real.sqrt (cramerPathProb B ω) * (cramerCenteredWalk B ω) ^ 2) =
      ∑ ω ∈ good, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 2 := Finset.sum_congr rfl fun ω _ => by
    rw [← mul_assoc, Real.mul_self_sqrt (cramerPathProb_nonneg B ω)]
  have hcs_r1 : ∑ ω ∈ good, (Real.sqrt (cramerPathProb B ω)) ^ 2 = ∑ ω ∈ good, cramerPathProb B ω :=
    Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (cramerPathProb_nonneg B ω)
  have hcs_r2 : ∑ ω ∈ good, (Real.sqrt (cramerPathProb B ω) * (cramerCenteredWalk B ω) ^ 2) ^ 2 ≤
      3 * ((B : ℝ) * cramerSigmaSq) ^ 2 := calc
    ∑ ω ∈ good, (Real.sqrt (cramerPathProb B ω) * (cramerCenteredWalk B ω) ^ 2) ^ 2
        = ∑ ω ∈ good, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 4 := Finset.sum_congr rfl fun ω _ => by
            rw [mul_pow, Real.sq_sqrt (cramerPathProb_nonneg B ω)]; ring
    _ ≤ ∑ ω : Fin B → Fin 4, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ω _ _ => mul_nonneg (cramerPathProb_nonneg B ω) (by positivity))
    _ ≤ 3 * ((B : ℝ) * cramerSigmaSq) ^ 2 := cramerCenteredWalk_fourth_moment_le B
  rw [hcs_lhs, hcs_r1] at hcs
  have hgood_nn : 0 ≤ ∑ ω ∈ good, cramerPathProb B ω :=
    Finset.sum_nonneg fun ω _ => cramerPathProb_nonneg B ω
  have hV_pos : 0 < (B : ℝ) * cramerSigmaSq := by
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by dsimp [B]; omega : 1 ≤ B)
    have hs := cramerSigmaSq_gt_three_halves
    nlinarith only [hB1, hs]
  have hpow_lhs : ((1 / 2 : ℝ) * ((B : ℝ) * cramerSigmaSq)) ^ 2 ≤
      (∑ ω ∈ good, cramerPathProb B ω) * (3 * ((B : ℝ) * cramerSigmaSq) ^ 2) := by
    calc ((1 / 2 : ℝ) * ((B : ℝ) * cramerSigmaSq)) ^ 2
        ≤ (∑ ω ∈ good, cramerPathProb B ω * (cramerCenteredWalk B ω) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsq_good 2
      _ ≤ (∑ ω ∈ good, cramerPathProb B ω) *
            ∑ ω ∈ good, (Real.sqrt (cramerPathProb B ω) * (cramerCenteredWalk B ω) ^ 2) ^ 2 := hcs
      _ ≤ (∑ ω ∈ good, cramerPathProb B ω) * (3 * ((B : ℝ) * cramerSigmaSq) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_r2 hgood_nn
  have hgood_ge : 1 / 12 ≤ ∑ ω ∈ good, cramerPathProb B ω := by
    have hV2_pos : 0 < ((B : ℝ) * cramerSigmaSq) ^ 2 := sq_pos_of_pos hV_pos
    nlinarith only [hpow_lhs, hV2_pos]
  linarith only [hsum_part, hgood_ge]

/-! ## 3. `B`-Step Stubborn Ladder-Lock Product & Depth Strip -/

private lemma cbm_pathA_add_cons {k : ℕ} (a₀ : ℕ) (b : Fin 4) (ω : Fin k → Fin 4) (t : ℕ) :
    pathA a₀ (Fin.cons b ω) (t + 1) = pathA (a₀ + b.1) ω t := by
  rw [pathA_succ_apply, Fin.cons_zero, Fin.tail_cons]

lemma cbm_pathA_sub_eq_sum :
    ∀ (B : ℕ) (a₀ : ℕ) (ω : Fin B → Fin 4),
      pathA a₀ ω B = a₀ + ∑ i : Fin B, (ω i).1
  | 0, a₀, _ => by simp [pathA]
  | B + 1, a₀, ω => by
      have htail := cbm_pathA_sub_eq_sum B (a₀ + (ω 0).1) (Fin.tail ω)
      rw [pathA_succ_apply, htail, Fin.sum_univ_succ]
      simp only [Fin.tail]
      omega

/-- **Iterated `B`-Step Stubborn Ladder-Lock Product (`Track 42A`):**
If `ω : Fin B → Fin 4` remains `IsStubbornState` at all `(r₀ + t, pathA a₀ ω t)` (`t ≤ B`)
and `circDist L ξ < 2^(L/2)`, then `3^(∑ i, (ω i).1) * s_B = s₀`. -/
theorem stubborn_b_step_ladder_product {L B r₀ a₀ : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2)) (hRB : r₀ + B ≤ L / 6)
    (ω : Fin B → Fin 4)
    (hall : ∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r₀ + t) (pathA a₀ ω t)) :
    (3 : ℤ) ^ (∑ i : Fin B, (ω i).1) *
        srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B)) =
      srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀) := by
  have hprod_step : ∀ k : ℕ, k ≤ B →
      (3 : ℤ) ^ (pathA a₀ ω k - a₀) *
        srem (L - 3 * (r₀ + k)) (proj3Residue L ξ (r₀ + k) (pathA a₀ ω k)) =
      srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀) := by
    intro k
    induction k with
    | zero => intro _; simp [pathA]
    | succ k ih =>
        intro hk1
        have hk : k ≤ B := by omega
        have hk_lt : k < B := by omega
        have hih := ih hk
        have hM_ge : L / 2 ≤ L - 3 * (r₀ + k) := by omega
        have hs_ne : srem (L - 3 * (r₀ + k)) (proj3Residue L ξ (r₀ + k) (pathA a₀ ω k)) ≠ 0 :=
          srem_proj3Residue_ne_zero_of_circDist_lt (by omega) ξ hξ
            (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hM_ge))
        have hstep := pathA_mono_step a₀ ω k hk_lt
        have hinc : pathA a₀ ω (k + 1) - pathA a₀ ω k ≤ 3 := by omega
        have hlock := stubborn_next_slice_exact_ladder_lock (by omega : 3 * ((r₀ + k) + 1) ≤ L)
          hinc ξ (hall k hk) hs_ne
        have hadd1 : (r₀ + k) + 1 = r₀ + (k + 1) := by omega
        have hadd2 : pathA a₀ ω k + (pathA a₀ ω (k + 1) - pathA a₀ ω k) = pathA a₀ ω (k + 1) := by omega
        have hlk1 := hlock.1
        rw [hadd1, hadd2] at hlk1
        have ha0_le : a₀ ≤ pathA a₀ ω k := by
          have := pathA_mono a₀ ω (Nat.zero_le k) hk
          simpa [pathA] using this
        calc (3 : ℤ) ^ (pathA a₀ ω (k + 1) - a₀) *
              srem (L - 3 * (r₀ + (k + 1))) (proj3Residue L ξ (r₀ + (k + 1)) (pathA a₀ ω (k + 1)))
            = (3 : ℤ) ^ (pathA a₀ ω k - a₀) * ((3 : ℤ) ^ (pathA a₀ ω (k + 1) - pathA a₀ ω k) *
                srem (L - 3 * (r₀ + (k + 1))) (proj3Residue L ξ (r₀ + (k + 1)) (pathA a₀ ω (k + 1)))) := by
                rw [← mul_assoc, ← pow_add, show (pathA a₀ ω k - a₀) + (pathA a₀ ω (k + 1) - pathA a₀ ω k) =
                  pathA a₀ ω (k + 1) - a₀ by omega]
          _ = (3 : ℤ) ^ (pathA a₀ ω k - a₀) *
                srem (L - 3 * (r₀ + k)) (proj3Residue L ξ (r₀ + k) (pathA a₀ ω k)) := by rw [hlk1]
          _ = srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀) := hih
  have hsub_eq : pathA a₀ ω B - a₀ = ∑ i : Fin B, (ω i).1 := by
    rw [cbm_pathA_sub_eq_sum B a₀ ω, Nat.add_sub_cancel_left]
  rw [← hsub_eq]
  exact hprod_step B le_rfl

/-- **Iterated `B`-Step Stubborn Ladder Strip (`Track 41A`):**
If `ω : Fin B → Fin 4` remains `IsStubbornState` at all `(r₀ + t, pathA a₀ ω t)` (`t ≤ B`),
both endpoints satisfy `2^(L - 3*r) ≤ 160 * 2^T * |s|`, and `circDist L ξ < 2^(L/2)`,
then `3^(∑ i, (ω i).1) * s_B = s₀` and `|cramerCenteredWalk B ω| ≤ T`. -/
theorem stubborn_b_step_ladder_product_and_strip {L B r₀ a₀ T : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2)) (hRB : r₀ + B ≤ L / 6)
    (ω : Fin B → Fin 4)
    (hall : ∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r₀ + t) (pathA a₀ ω t))
    (hdep0 : (2 : ℤ) ^ (L - 3 * r₀) ≤
      160 * (2 : ℤ) ^ T * |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)|)
    (hdepB : (2 : ℤ) ^ (L - 3 * (r₀ + B)) ≤
      160 * (2 : ℤ) ^ T * |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))|) :
    (3 : ℤ) ^ (∑ i : Fin B, (ω i).1) *
        srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B)) =
      srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀) ∧
    |cramerCenteredWalk B ω| ≤ (T : ℝ) := by
  have hprodB := stubborn_b_step_ladder_product ξ hξ hdist hRB ω hall
  refine ⟨hprodB, ?_⟩
  let A_sum := ∑ i : Fin B, (ω i).1
  have hs0_box : 160 * |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)| ≤ (2 : ℤ) ^ (L - 3 * r₀) := by
    have h0 := (hall 0 (Nat.zero_le B)).2.1
    have hpa0 : pathA a₀ ω 0 = a₀ := by cases B <;> rfl
    rwa [Nat.add_zero, hpa0] at h0
  have hsB_box : 160 * |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))| ≤
      (2 : ℤ) ^ (L - 3 * (r₀ + B)) :=
    (hall B le_rfl).2.1
  have hs0_ne : srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀) ≠ 0 :=
    srem_proj3Residue_ne_zero_of_circDist_lt (by omega) ξ hξ
      (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (by omega : L / 2 ≤ L - 3 * r₀)))
  have hsB_ne : srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B)) ≠ 0 := by
    intro h0; apply hs0_ne; change (3 : ℤ) ^ A_sum * _ = _ at hprodB; rw [← hprodB, h0, mul_zero]
  have habs_eq : (3 : ℤ) ^ A_sum *
      |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))| =
      |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)| := by
    have := congrArg abs hprodB
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ A_sum)] at this
    exact this
  have h2pow_split : (2 : ℤ) ^ (L - 3 * r₀) = (2 : ℤ) ^ (3 * B) * (2 : ℤ) ^ (L - 3 * (r₀ + B)) := by
    rw [← pow_add, show 3 * B + (L - 3 * (r₀ + B)) = L - 3 * r₀ by omega]
  have h3_ubZ : (3 : ℤ) ^ A_sum ≤ (2 : ℤ) ^ (3 * B + T) := by
    have hsB_pos : 0 < |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))| :=
      abs_pos.mpr hsB_ne
    have hmul : (3 : ℤ) ^ A_sum * (160 * |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))|) ≤
        (2 : ℤ) ^ (3 * B + T) * (160 * |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))|) := calc
      (3 : ℤ) ^ A_sum * (160 * |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))|)
          = 160 * ((3 : ℤ) ^ A_sum * |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))|) := by ring
      _ = 160 * |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)| := by rw [habs_eq]
      _ ≤ (2 : ℤ) ^ (L - 3 * r₀) := hs0_box
      _ = (2 : ℤ) ^ (3 * B) * (2 : ℤ) ^ (L - 3 * (r₀ + B)) := h2pow_split
      _ ≤ (2 : ℤ) ^ (3 * B) * (160 * (2 : ℤ) ^ T * |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))|) :=
          mul_le_mul_of_nonneg_left hdepB (by positivity)
      _ = (2 : ℤ) ^ (3 * B + T) * (160 * |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))|) := by
          rw [pow_add]; ring
    exact le_of_mul_le_mul_right hmul (by linarith)
  have h3_lbZ : (2 : ℤ) ^ (3 * B) ≤ (3 : ℤ) ^ A_sum * (2 : ℤ) ^ T := by
    have hs0_pos : 0 < |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)| := abs_pos.mpr hs0_ne
    have hmul : (2 : ℤ) ^ (3 * B) * (160 * |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)|) ≤
        ((3 : ℤ) ^ A_sum * (2 : ℤ) ^ T) * (160 * |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)|) := calc
      (2 : ℤ) ^ (3 * B) * (160 * |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)|)
          = (2 : ℤ) ^ (3 * B) * (160 * ((3 : ℤ) ^ A_sum * |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))|)) := by
            rw [habs_eq]
      _ = (3 : ℤ) ^ A_sum * ((2 : ℤ) ^ (3 * B) * (160 * |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))|)) := by ring
      _ ≤ (3 : ℤ) ^ A_sum * ((2 : ℤ) ^ (3 * B) * (2 : ℤ) ^ (L - 3 * (r₀ + B))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsB_box (by positivity)) (by positivity)
      _ = (3 : ℤ) ^ A_sum * (2 : ℤ) ^ (L - 3 * r₀) := by rw [← h2pow_split]
      _ ≤ (3 : ℤ) ^ A_sum * (160 * (2 : ℤ) ^ T * |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)|) :=
          mul_le_mul_of_nonneg_left hdep0 (by positivity)
      _ = ((3 : ℤ) ^ A_sum * (2 : ℤ) ^ T) * (160 * |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)|) := by ring
    exact le_of_mul_le_mul_right hmul (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3_ubR : (3 : ℝ) ^ A_sum ≤ (2 : ℝ) ^ (3 * B + T) := by exact_mod_cast h3_ubZ
  have h3_lbR : (2 : ℝ) ^ (3 * B) ≤ (3 : ℝ) ^ A_sum * (2 : ℝ) ^ T := by exact_mod_cast h3_lbZ
  have hlog_ub : (A_sum : ℝ) * Real.log 3 ≤ ((3 * B + T : ℕ) : ℝ) * Real.log 2 := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ A_sum) h3_ubR
    rwa [Real.log_pow, Real.log_pow] at hlog
  have hlog_lb : ((3 * B : ℕ) : ℝ) * Real.log 2 ≤ (A_sum : ℝ) * Real.log 3 + (T : ℝ) * Real.log 2 := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * B)) h3_lbR
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    exact hlog
  have hwalk_eq : cramerCenteredWalk B ω = (A_sum : ℝ) * (Real.log 3 / Real.log 2) - 3 * (B : ℝ) := by
    unfold cramerCenteredWalk cramerCenteredStep
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp [A_sum]; push_cast; ring
  rw [hwalk_eq, abs_le]
  have hdiv1 : (A_sum : ℝ) * (Real.log 3 / Real.log 2) ≤ 3 * (B : ℝ) + (T : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hlog2_pos]
    push_cast at hlog_ub
    linarith only [hlog_ub]
  have hdiv2 : 3 * (B : ℝ) - (T : ℝ) ≤ (A_sum : ℝ) * (Real.log 3 / Real.log 2) := by
    rw [← mul_div_assoc, le_div_iff₀ hlog2_pos]
    push_cast at hlog_lb
    linarith only [hlog_lb]
  exact ⟨by linarith, by linarith⟩

end CollatzAnalytic.CramerBinomialFourthMomentEscapeBase

-- APAF Bioinformatics | CramerBinomialFourthMomentEscapeBase.lean | Approved | 2026-12-13
