/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CramerBinomialFourthMomentEscapeBase

/-!
# One-Sided Cramér Binomial Lower Escape & Single-Point Dual-Clock Strip (`Track 42A` Part 1)

Establishes the one-sided lower escape law for centered Cramér binomial walks and
the single-point stubborn strip + `3`-adic valuation bound without any endpoint depth
assumption:

1. **`cramer_one_sided_lower_escape_one_48th`:**
   For every `T : ℕ` and `B := 32 * T ^ 2 + 1`, uses the exact zero mean, second moment,
   and `≤ 3 * V^2` fourth moment (`cramerCenteredWalk_*`) together with Cauchy–Schwarz
   to prove `P(S_B ≥ -T) ≤ 47 / 48`.
2. **`stubborn_b_step_one_sided_lower_strip_and_v3_cap`:**
   From an all-stubborn `B`-step path (`∀ t ≤ B, IsStubbornState ...`), proves
   `∑ i, (ω i).1 ≤ padicValNat 3 |s₀|` and that start-point depth
   `2^(L - 3*r₀) ≤ 160 * 2^T * |s₀|` ALONE forces `-T ≤ cramerCenteredWalk B ω`.
-/

namespace CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase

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
open CollatzAnalytic.CramerBinomialFourthMomentEscapeBase

/-! ## 1. One-Sided Cramér Binomial Lower Escape (`≤ 47 / 48`) -/

/-- **One-Sided Lower Escape for Centered Cramér Binomial Walks (`Track 42A`):**
For every `T : ℕ` and `B := 32 * T ^ 2 + 1`, the survival mass inside `-T ≤ S_B(ω)` is
at most `47 / 48`. -/
theorem cramer_one_sided_lower_escape_one_48th (T : ℕ) :
    let B := 32 * T ^ 2 + 1
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin B → Fin 4 => -((T : ℝ)) ≤ cramerCenteredWalk B ω),
      cramerPathProb B ω ≤ 47 / 48 := by
  intro B
  let w : (Fin B → Fin 4) → ℝ := cramerPathProb B
  let X : (Fin B → Fin 4) → ℝ := fun ω => -cramerCenteredWalk B ω
  let V : ℝ := (B : ℝ) * cramerSigmaSq
  have hw_nn : ∀ ω, 0 ≤ w ω := cramerPathProb_nonneg B
  have hsum_w : ∑ ω : Fin B → Fin 4, w ω = 1 := cramerPathProb_sum_eq_one B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by dsimp [B]; omega : 1 ≤ B)
  have hV_pos : 0 < V := by
    have hs := cramerSigmaSq_gt_three_halves
    dsimp [V]
    nlinarith only [hB1, hs]
  have hV_48T2 : 48 * (T : ℝ) ^ 2 < V := by
    have hB_eq : (B : ℝ) = 32 * (T : ℝ) ^ 2 + 1 := by dsimp [B]; push_cast; ring
    have hs := cramerSigmaSq_gt_three_halves
    dsimp [V]
    rw [hB_eq]
    nlinarith only [hs, show (0 : ℝ) ≤ (T : ℝ) ^ 2 by positivity]
  have hX1 : ∑ ω : Fin B → Fin 4, w ω * X ω = 0 := by
    dsimp [w, X]
    simp_rw [mul_neg, Finset.sum_neg_distrib, cramerCenteredWalk_first_moment B, neg_zero]
  have hX2 : ∑ ω : Fin B → Fin 4, w ω * (X ω) ^ 2 = V := by
    dsimp [w, X, V]
    simp_rw [neg_sq]
    exact cramerCenteredWalk_second_moment B
  have hX4 : ∑ ω : Fin B → Fin 4, w ω * (X ω) ^ 4 ≤ 3 * V ^ 2 := by
    dsimp [w, X, V]
    have hneg4 : ∀ x : ℝ, (-x) ^ 4 = x ^ 4 := fun x => by ring
    simp_rw [hneg4]
    exact cramerCenteredWalk_fourth_moment_le B
  let M1 : ℝ := ∑ ω : Fin B → Fin 4, w ω * |X ω|
  let M3 : ℝ := ∑ ω : Fin B → Fin 4, w ω * |X ω| ^ 3
  have hM1_nn : 0 ≤ M1 := Finset.sum_nonneg fun ω _ => mul_nonneg (hw_nn ω) (abs_nonneg _)
  have hM3_nn : 0 ≤ M3 := Finset.sum_nonneg fun ω _ => mul_nonneg (hw_nn ω) (pow_nonneg (abs_nonneg _) 3)
  have hcs1 : V ^ 2 ≤ M1 * M3 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ω => Real.sqrt (w ω * |X ω|))
      (fun ω => Real.sqrt (w ω * |X ω| ^ 3))
    have hlhs : ∑ ω : Fin B → Fin 4, Real.sqrt (w ω * |X ω|) * Real.sqrt (w ω * |X ω| ^ 3) = V := by
      rw [← hX2]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Real.sqrt_mul (mul_nonneg (hw_nn ω) (abs_nonneg _))]
      have hsq : (w ω * |X ω|) * (w ω * |X ω| ^ 3) = (w ω * (X ω) ^ 2) ^ 2 := by
        calc (w ω * |X ω|) * (w ω * |X ω| ^ 3) = w ω ^ 2 * (|X ω| ^ 2) ^ 2 := by ring
          _ = (w ω * (X ω) ^ 2) ^ 2 := by rw [sq_abs]; ring
      rw [hsq, Real.sqrt_sq (mul_nonneg (hw_nn ω) (sq_nonneg _))]
    have hr1 : ∑ ω : Fin B → Fin 4, (Real.sqrt (w ω * |X ω|)) ^ 2 = M1 :=
      Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (mul_nonneg (hw_nn ω) (abs_nonneg _))
    have hr2 : ∑ ω : Fin B → Fin 4, (Real.sqrt (w ω * |X ω| ^ 3)) ^ 2 = M3 :=
      Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (mul_nonneg (hw_nn ω) (pow_nonneg (abs_nonneg _) 3))
    rw [hlhs, hr1, hr2] at hcs
    exact hcs
  have hcs2 : M3 ^ 2 ≤ 3 * V ^ 3 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ω => Real.sqrt (w ω * (X ω) ^ 2))
      (fun ω => Real.sqrt (w ω * (X ω) ^ 4))
    have hlhs : ∑ ω : Fin B → Fin 4, Real.sqrt (w ω * (X ω) ^ 2) * Real.sqrt (w ω * (X ω) ^ 4) = M3 := by
      dsimp [M3]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Real.sqrt_mul (mul_nonneg (hw_nn ω) (sq_nonneg _))]
      have hsq : (w ω * (X ω) ^ 2) * (w ω * (X ω) ^ 4) = (w ω * |X ω| ^ 3) ^ 2 := by
        have h6 : (X ω) ^ 6 = (|X ω| ^ 3) ^ 2 := by
          calc (X ω) ^ 6 = ((X ω) ^ 2) ^ 3 := by ring
            _ = (|X ω| ^ 2) ^ 3 := by rw [sq_abs]
            _ = (|X ω| ^ 3) ^ 2 := by ring
        calc (w ω * (X ω) ^ 2) * (w ω * (X ω) ^ 4) = w ω ^ 2 * (X ω) ^ 6 := by ring
          _ = w ω ^ 2 * (|X ω| ^ 3) ^ 2 := by rw [h6]
          _ = (w ω * |X ω| ^ 3) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (mul_nonneg (hw_nn ω) (pow_nonneg (abs_nonneg _) 3))]
    have hr1 : ∑ ω : Fin B → Fin 4, (Real.sqrt (w ω * (X ω) ^ 2)) ^ 2 = V := by
      rw [← hX2]
      exact Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (mul_nonneg (hw_nn ω) (sq_nonneg _))
    have hr2 : ∑ ω : Fin B → Fin 4, (Real.sqrt (w ω * (X ω) ^ 4)) ^ 2 ≤ 3 * V ^ 2 := by
      refine (Finset.sum_congr rfl fun ω _ =>
        Real.sq_sqrt (mul_nonneg (hw_nn ω) (by positivity))).trans_le hX4
    rw [hlhs, hr1] at hcs
    have hmul := mul_le_mul_of_nonneg_left hr2 hV_pos.le
    have hV3 : V * (3 * V ^ 2) = 3 * V ^ 3 := by ring
    linarith only [hcs, hmul, hV3]
  have hV_le_M1 : V ≤ 3 * M1 ^ 2 := by
    have h4 : V ^ 4 ≤ (M1 * M3) ^ 2 := by
      calc V ^ 4 = (V ^ 2) ^ 2 := by ring
        _ ≤ (M1 * M3) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
    have h_m1_m3 : (M1 * M3) ^ 2 ≤ M1 ^ 2 * (3 * V ^ 3) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    have hpow4 : V * V ^ 3 ≤ (3 * M1 ^ 2) * V ^ 3 := by
      calc V * V ^ 3 = V ^ 4 := by ring
        _ ≤ M1 ^ 2 * (3 * V ^ 3) := h4.trans h_m1_m3
        _ = (3 * M1 ^ 2) * V ^ 3 := by ring
    exact le_of_mul_le_mul_right hpow4 (pow_pos hV_pos 3)
  let Xpos : (Fin B → Fin 4) → ℝ := fun ω => max (X ω) 0
  let Xneg : (Fin B → Fin 4) → ℝ := fun ω => max (-X ω) 0
  let P1 : ℝ := ∑ ω : Fin B → Fin 4, w ω * Xpos ω
  have hP1_nn : 0 ≤ P1 := Finset.sum_nonneg fun ω _ => mul_nonneg (hw_nn ω) (le_max_right _ _)
  have hM1_eq : M1 = 2 * P1 := by
    have hdiff : ∑ ω : Fin B → Fin 4, w ω * Xpos ω - ∑ ω : Fin B → Fin 4, w ω * Xneg ω = 0 := by
      rw [← hX1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hx : Xpos ω - Xneg ω = X ω := by
        dsimp [Xpos, Xneg]; rcases le_total (X ω) 0 with h | h <;> simp [h] <;> linarith
      rw [← mul_sub, hx]
    have hadd : ∑ ω : Fin B → Fin 4, w ω * Xpos ω + ∑ ω : Fin B → Fin 4, w ω * Xneg ω = M1 := by
      dsimp [M1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hx : Xpos ω + Xneg ω = |X ω| := by
        dsimp [Xpos, Xneg]; rcases le_total (X ω) 0 with h | h
        · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; linarith
        · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; linarith
      rw [← mul_add, hx]
    dsimp [P1]
    linarith only [hdiff, hadd]
  have hV_le_12P1 : V ≤ 12 * P1 ^ 2 := by
    rw [hM1_eq] at hV_le_M1
    linarith only [hV_le_M1]
  have h2T_lt_P1 : 2 * (T : ℝ) < P1 := by
    have hsq_lt : (2 * (T : ℝ)) ^ 2 < P1 ^ 2 := by nlinarith only [hV_48T2, hV_le_12P1]
    have hdiff : (P1 - 2 * (T : ℝ)) * (P1 + 2 * (T : ℝ)) = P1 ^ 2 - (2 * (T : ℝ)) ^ 2 := by ring
    have hpos_mul : 0 < (P1 - 2 * (T : ℝ)) * (P1 + 2 * (T : ℝ)) := by linarith only [hsq_lt, hdiff]
    nlinarith only [hpos_mul, hP1_nn, show (0 : ℝ) ≤ (T : ℝ) by positivity]
  let tail := Finset.univ.filter (fun ω : Fin B → Fin 4 => (T : ℝ) < X ω)
  let Q : ℝ := ∑ ω ∈ tail, w ω * Xpos ω
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun ω _ => mul_nonneg (hw_nn ω) (le_max_right _ _)
  have hP1_le_TQ : P1 ≤ (T : ℝ) + Q := by
    have hpt : ∀ ω : Fin B → Fin 4,
        w ω * Xpos ω ≤ w ω * (T : ℝ) + (if (T : ℝ) < X ω then w ω * Xpos ω else 0) := fun ω => by
      split_ifs with hlt
      · have h0 : 0 ≤ w ω * (T : ℝ) := mul_nonneg (hw_nn ω) (by positivity)
        linarith only [h0]
      · have hxp : Xpos ω ≤ (T : ℝ) := max_le (not_lt.mp hlt) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hxp (hw_nn ω)
        linarith only [hmul]
    calc P1 = ∑ ω : Fin B → Fin 4, w ω * Xpos ω := rfl
      _ ≤ ∑ ω : Fin B → Fin 4, (w ω * (T : ℝ) + (if (T : ℝ) < X ω then w ω * Xpos ω else 0)) :=
          Finset.sum_le_sum fun ω _ => hpt ω
      _ = (∑ ω : Fin B → Fin 4, w ω * (T : ℝ)) +
            ∑ ω : Fin B → Fin 4, (if (T : ℝ) < X ω then w ω * Xpos ω else 0) := Finset.sum_add_distrib
      _ = (T : ℝ) + Q := by
          rw [← Finset.sum_mul, hsum_w, one_mul]
          congr 1
          rw [← Finset.sum_filter]
  have hP1_le_2Q : P1 ≤ 2 * Q := by linarith only [h2T_lt_P1, hP1_le_TQ]
  have hV_le_48Q : V ≤ 48 * Q ^ 2 := by nlinarith only [hV_le_12P1, hP1_le_2Q, hP1_nn, hQ_nn]
  let p : ℝ := ∑ ω ∈ tail, w ω
  have hp_nn : 0 ≤ p := Finset.sum_nonneg fun ω _ => hw_nn ω
  have hQ_cs : Q ^ 2 ≤ p * V := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq tail
      (fun ω => Real.sqrt (w ω)) (fun ω => Real.sqrt (w ω) * Xpos ω)
    have hlhs : ∑ ω ∈ tail, Real.sqrt (w ω) * (Real.sqrt (w ω) * Xpos ω) = Q :=
      Finset.sum_congr rfl fun ω _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn ω)]
    have hr1 : ∑ ω ∈ tail, (Real.sqrt (w ω)) ^ 2 = p :=
      Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (hw_nn ω)
    have hr2 : ∑ ω ∈ tail, (Real.sqrt (w ω) * Xpos ω) ^ 2 ≤ V := calc
      ∑ ω ∈ tail, (Real.sqrt (w ω) * Xpos ω) ^ 2
          = ∑ ω ∈ tail, w ω * (Xpos ω) ^ 2 := Finset.sum_congr rfl fun ω _ => by
              rw [mul_pow, Real.sq_sqrt (hw_nn ω)]
      _ ≤ ∑ ω ∈ tail, w ω * (X ω) ^ 2 := Finset.sum_le_sum fun ω _ => by
            refine mul_le_mul_of_nonneg_left ?_ (hw_nn ω)
            have hxp : Xpos ω ^ 2 ≤ (X ω) ^ 2 := by
              dsimp [Xpos]; rcases le_total (X ω) 0 with h | h <;> simp [h] <;> nlinarith
            exact hxp
      _ ≤ ∑ ω : Fin B → Fin 4, w ω * (X ω) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun ω _ _ => mul_nonneg (hw_nn ω) (sq_nonneg _))
      _ = V := hX2
    rw [hlhs, hr1] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hr2 hp_nn)
  have hp_ge : 1 / 48 ≤ p := by nlinarith only [hV_pos, hV_le_48Q, hQ_cs]
  have hpart : p + ∑ ω ∈ Finset.univ.filter (fun ω : Fin B → Fin 4 => ¬ ((T : ℝ) < X ω)), w ω = 1 := by
    dsimp [p, tail]
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ _, hsum_w]
  have hfilt_eq : Finset.univ.filter (fun ω : Fin B → Fin 4 => ¬ ((T : ℝ) < X ω)) =
      Finset.univ.filter (fun ω : Fin B → Fin 4 => -((T : ℝ)) ≤ cramerCenteredWalk B ω) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, X, not_lt]; constructor <;> intro h <;> linarith
  rw [← hfilt_eq]
  linarith only [hp_ge, hpart]

/-! ## 2. Single-Point One-Sided Stubborn Lower Strip & Exact `3`-Adic Exponent Cap -/

/-- **Single-Point `B`-Step Stubborn `3`-Adic Cap & One-Sided Strip (`Track 42A`):**
If `ω : Fin B → Fin 4` stays stubborn across `t ≤ B` and `circDist L ξ < 2^(L/2)`, then:
1. `∑ i, (ω i).1 ≤ padicValNat 3 |s₀|` (`s₀ := srem (L - 3*r₀) (proj3Residue L ξ r₀ a₀)`);
2. Start-state depth `2^(L - 3*r₀) ≤ 160 * 2^T * |s₀|` ALONE forces `-T ≤ cramerCenteredWalk B ω`
   (no endpoint depth hypothesis needed). -/
theorem stubborn_b_step_one_sided_lower_strip_and_v3_cap {L B r₀ a₀ T : ℕ}
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hRB : r₀ + B ≤ L / 6) (ω : Fin B → Fin 4)
    (hall : ∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r₀ + t) (pathA a₀ ω t)) :
    (∑ i : Fin B, (ω i).1 ≤ padicValNat 3 (srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)).natAbs) ∧
    (((2 : ℤ) ^ (L - 3 * r₀) ≤ 160 * (2 : ℤ) ^ T * |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)|) →
      -((T : ℝ)) ≤ cramerCenteredWalk B ω) := by
  have hprodB := stubborn_b_step_ladder_product ξ hξ hdist hRB ω hall
  let A_sum := ∑ i : Fin B, (ω i).1
  let s₀ := srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)
  let sB := srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))
  change (3 : ℤ) ^ A_sum * sB = s₀ at hprodB
  have hs0_ne : s₀ ≠ 0 := srem_proj3Residue_ne_zero_of_circDist_lt (by omega) ξ hξ
    (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (by omega : L / 2 ≤ L - 3 * r₀)))
  have hs0_nat_ne : s₀.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs0_ne
  have hv3_cap : A_sum ≤ padicValNat 3 s₀.natAbs := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hnat : 3 ^ A_sum * sB.natAbs = s₀.natAbs := by
      have := congrArg Int.natAbs hprodB
      simpa [Int.natAbs_mul] using this
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le hs0_nat_ne).mp ⟨sB.natAbs, hnat.symm⟩
  refine ⟨hv3_cap, fun hdep0 => ?_⟩
  have hsB_box : 160 * |sB| ≤ (2 : ℤ) ^ (L - 3 * (r₀ + B)) := (hall B le_rfl).2.1
  have habs_eq : (3 : ℤ) ^ A_sum * |sB| = |s₀| := by
    have := congrArg abs hprodB
    rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ A_sum)] at this
  have h2pow_split : (2 : ℤ) ^ (L - 3 * r₀) = (2 : ℤ) ^ (3 * B) * (2 : ℤ) ^ (L - 3 * (r₀ + B)) := by
    rw [← pow_add, show 3 * B + (L - 3 * (r₀ + B)) = L - 3 * r₀ by omega]
  have hs0_pos : 0 < |s₀| := abs_pos.mpr hs0_ne
  have h3_lbZ : (2 : ℤ) ^ (3 * B) ≤ (3 : ℤ) ^ A_sum * (2 : ℤ) ^ T := by
    have hmul : (2 : ℤ) ^ (3 * B) * (160 * |s₀|) ≤ ((3 : ℤ) ^ A_sum * (2 : ℤ) ^ T) * (160 * |s₀|) := calc
      (2 : ℤ) ^ (3 * B) * (160 * |s₀|)
          = (2 : ℤ) ^ (3 * B) * (160 * ((3 : ℤ) ^ A_sum * |sB|)) := by rw [habs_eq]
      _ = (3 : ℤ) ^ A_sum * ((2 : ℤ) ^ (3 * B) * (160 * |sB|)) := by ring
      _ ≤ (3 : ℤ) ^ A_sum * ((2 : ℤ) ^ (3 * B) * (2 : ℤ) ^ (L - 3 * (r₀ + B))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsB_box (by positivity)) (by positivity)
      _ = (3 : ℤ) ^ A_sum * (2 : ℤ) ^ (L - 3 * r₀) := by rw [← h2pow_split]
      _ ≤ (3 : ℤ) ^ A_sum * (160 * (2 : ℤ) ^ T * |s₀|) := mul_le_mul_of_nonneg_left hdep0 (by positivity)
      _ = ((3 : ℤ) ^ A_sum * (2 : ℤ) ^ T) * (160 * |s₀|) := by ring
    exact le_of_mul_le_mul_right hmul (by linarith only [hs0_pos])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3_lbR : (2 : ℝ) ^ (3 * B) ≤ (3 : ℝ) ^ A_sum * (2 : ℝ) ^ T := by exact_mod_cast h3_lbZ
  have hlog_lb : ((3 * B : ℕ) : ℝ) * Real.log 2 ≤ (A_sum : ℝ) * Real.log 3 + (T : ℝ) * Real.log 2 := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * B)) h3_lbR
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    exact hlog
  have hwalk_eq : cramerCenteredWalk B ω = (A_sum : ℝ) * (Real.log 3 / Real.log 2) - 3 * (B : ℝ) := by
    unfold cramerCenteredWalk cramerCenteredStep
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp [A_sum]; push_cast; ring
  rw [hwalk_eq]
  have hdiv2 : 3 * (B : ℝ) - (T : ℝ) ≤ (A_sum : ℝ) * (Real.log 3 / Real.log 2) := by
    rw [← mul_div_assoc, le_div_iff₀ hlog2_pos]
    push_cast at hlog_lb
    linarith only [hlog_lb]
  linarith only [hdiv2]

end CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase

-- APAF Bioinformatics | OneSidedCramerEscapeAndDualClockBase.lean | Approved | 2026-12-13
