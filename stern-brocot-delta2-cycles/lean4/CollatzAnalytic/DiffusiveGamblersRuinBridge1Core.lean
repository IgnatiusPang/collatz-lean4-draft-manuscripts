/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CramerBinomialFourthMomentEscapeBase

/-!
# Diffusive Gambler's Ruin Escape & Polynomial-Band `√L / log L` Bridge 1 (`Track 41A` Part 2)

Completes Track 41A on top of `CramerBinomialFourthMomentEscapeBase`:

1. **`diffusive_block_contraction_le_one_sub_inv_1215000`:**
   Combines `greedy_three_spaced_supermartingale_le_one` (`c₀ = 1 - 1 / 101250`) with
   `cramer_centered_binomial_escape_one_twelfth` (`11 / 12`) and
   `stubborn_b_step_ladder_product_and_strip` to prove unconditional block contraction
   `1 - 1 / 1215000` across every `(B + 3)`-slice block (`B = 2 * T^2 + 1`) once `a > log₃(circDist)`.
2. **`diffusive_multi_block_contraction_pow` & Prefix Chernoff Coupling:**
   Iterates across `k` blocks on `[L/12, L/6)` (where `3 * r₁ ≤ 2 * a₁` kills `q = 0` modes outside
   the Chernoff left tail `(91 / 100)^(L / 12)`).
3. **`SubSqrtPolyBandCorridorDepth` & `subsqrt_poly_band_depth_closes_superpoly_bridge1`:**
   Proves that single-state depth `2^(L - 3r) ≤ 160 * 2^(T_diff L) * |s|` (`T_diff L = √L / (log₂ L + 1)`)
   on polynomial bands `circDist L ξ < L^D` yields `swap3Avg = O_D(L^(-N))`, `cellTV (a_poly L) = O(L^(-A))`,
   `w1Dist = O(L^(-A))` for ALL `A : ℕ`, and Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` sparsity.
-/

namespace CollatzAnalytic.DiffusiveGamblersRuinBridge1Core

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

/-! ## 1. Path-Space Binomial Dominance & `1 - 1 / 1215000` Block Contraction -/

private def dgrFinConsEquiv (B : ℕ) : (Fin 4 × (Fin B → Fin 4)) ≃ (Fin (B + 1) → Fin 4) where
  toFun p := Fin.cons p.1 p.2
  invFun ω := (ω 0, Fin.tail ω)
  left_inv p := Prod.ext rfl (by simp)
  right_inv ω := Fin.cons_self_tail ω

private lemma dgr_sum_fin_succ_cons {B : ℕ} (G : (Fin (B + 1) → Fin 4) → ℝ) :
    ∑ ω : Fin (B + 1) → Fin 4, G ω =
      ∑ b : Fin 4, ∑ ω : Fin B → Fin 4, G (Fin.cons b ω) := by
  rw [← Equiv.sum_comp (dgrFinConsEquiv B) G, Fintype.sum_prod_type]
  dsimp [dgrFinConsEquiv]

/-- Suffix Cramér dominance: `tailPathSum` is pointwise bounded by `cramerPathProb`. -/
theorem tailPathSum_le_cramerPathProb (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ (k r a : ℕ) (f : (Fin k → Fin 4) → ℝ), (∀ ω, 0 ≤ f ω) →
      tailPathSum L ξ k r a f ≤ ∑ ω : Fin k → Fin 4, cramerPathProb k ω * f ω
  | 0, _, _, f, _ => by
      rw [Fintype.sum_unique]
      have huniq : (default : Fin 0 → Fin 4) = Fin.elim0 := Subsingleton.elim _ _
      simp [tailPathSum, cramerPathProb]
      rfl
  | k + 1, r, a, f, hf => by
      rw [dgr_sum_fin_succ_cons]
      simp only [tailPathSum]
      refine Finset.sum_le_sum fun b _ => ?_
      have hsub := tailPathSum_le_cramerPathProb L ξ k (r + 1) (a + b.1)
        (fun ω => f (Fin.cons b ω)) (fun ω => hf (Fin.cons b ω))
      have hts_nn : 0 ≤ tailPathSum L ξ k (r + 1) (a + b.1) (fun ω => f (Fin.cons b ω)) :=
        tailPathSum_nonneg L ξ k (r + 1) (a + b.1) _ (fun ω => hf (Fin.cons b ω))
      have hsum_nn : 0 ≤ ∑ ω : Fin k → Fin 4, cramerPathProb k ω * f (Fin.cons b ω) :=
        Finset.sum_nonneg fun ω _ => mul_nonneg (cramerPathProb_nonneg k ω) (hf _)
      have hstep1 : tiltedStepMat L ξ r a (a + b.1) *
            tailPathSum L ξ k (r + 1) (a + b.1) (fun ω => f (Fin.cons b ω)) ≤
          cramerProb3 b * ∑ ω : Fin k → Fin 4, cramerPathProb k ω * f (Fin.cons b ω) :=
        mul_le_mul (tiltedStepMat_le_cramerProb3 L ξ r a b) hsub hts_nn (cramerProb3_nonneg b)
      refine hstep1.trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hc : cramerPathProb (k + 1) (Fin.cons b ω) = cramerProb3 b * cramerPathProb k ω := by
        unfold cramerPathProb; rw [Fin.prod_univ_succ, Fin.cons_zero]; simp
      rw [hc]; ring

lemma tailPathSum_le_one_of_le (L : ℕ) (ξ : ZMod (2 ^ L)) (k r a : ℕ) (ha : a ≤ 3 * r) :
    tailPathSum L ξ k r a (fun _ => 1) ≤ 1 := by
  rw [← tiltedKStepRowSum_eq_tailPathSum L ξ k r a ha]
  exact tiltedKStepRowSum_le_one L ξ k r a

private lemma tailPathSum_cast (L : ℕ) (ξ : ZMod (2 ^ L)) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (r a : ℕ) (f : (Fin k₂ → Fin 4) → ℝ) :
    tailPathSum L ξ k₁ r a (fun ω => f (fun i => ω (Fin.cast hk.symm i))) = tailPathSum L ξ k₂ r a f := by
  subst hk; rfl

lemma tailPathSum_prefix_drop3 (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ (k r a : ℕ) (g : (Fin k → Fin 4) → ℝ), (∀ ω, 0 ≤ g ω) → a ≤ 3 * r →
      tailPathSum L ξ (k + 3) r a (fun ω => g (fun i : Fin k => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩)) ≤
        tailPathSum L ξ k r a g
  | 0, r, a, g, hg, ha => by
      have hg0 : g Fin.elim0 = g (fun i : Fin 0 => Fin.elim0 i) := congrArg g (Subsingleton.elim _ _)
      have heq : tailPathSum L ξ 3 r a (fun ω => g (fun i : Fin 0 => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩)) =
          tailPathSum L ξ 3 r a (fun _ => g Fin.elim0) := by
        congr 1; ext ω; exact congrArg g (Subsingleton.elim _ _)
      rw [heq]
      have hconst : tailPathSum L ξ 3 r a (fun _ => g Fin.elim0) =
          g Fin.elim0 * tailPathSum L ξ 3 r a (fun _ => 1) := by
        simpa [mul_one] using tailPathSum_const_mul L ξ (g Fin.elim0) 3 r a (fun _ => 1)
      rw [hconst]
      exact (mul_le_mul_of_nonneg_left (tailPathSum_le_one_of_le L ξ 3 r a ha) (hg Fin.elim0)).trans_eq
        (by simp [tailPathSum])
  | k + 1, r, a, g, hg, ha => by
      have hk_eq : (k + 1) + 3 = (k + 3) + 1 := Nat.add_right_comm k 1 3
      rw [← tailPathSum_cast L ξ hk_eq.symm r a
        (fun ω => g (fun i : Fin (k + 1) => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩))]
      rw [tailPathSum.eq_2, tailPathSum.eq_2]
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
        (tiltedStepMat_nonneg L ξ r a (a + b.1))
      have hcon : (fun ω : Fin (k + 3) → Fin 4 =>
            g (fun i : Fin (k + 1) =>
              (Fin.cons (α := fun _ => Fin 4) b ω)
                (Fin.cast hk_eq.symm.symm ⟨i.1, Nat.lt_add_right 3 i.isLt⟩))) =
          (fun ω : Fin (k + 3) → Fin 4 =>
            (fun ω' : Fin k → Fin 4 => g (Fin.cons b ω')) (fun i : Fin k => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩)) := by
        ext ω; congr 1; ext i; cases i using Fin.cases <;> rfl
      rw [hcon]
      exact tailPathSum_prefix_drop3 L ξ k (r + 1) (a + b.1) (fun ω' => g (Fin.cons b ω'))
        (fun ω' => hg _) (by have := b.2; omega)

lemma pathA_take_eq :
    ∀ (k t : ℕ) (a : ℕ) (ω : Fin (k + 3) → Fin 4), t ≤ k →
      pathA a (fun i : Fin k => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩) t = pathA a ω t
  | k, 0, a, ω, _ => by
      have h1 : pathA a (fun i : Fin k => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩) 0 = a := by cases k <;> rfl
      have h2 : pathA a ω 0 = a := by cases k <;> rfl
      rw [h1, h2]
  | 0, t + 1, _, _, ht => by omega
  | k + 1, t + 1, a, ω, ht => by
      rw [pathA_succ_apply, pathA_succ_apply]
      have heq0 : ω ⟨(0 : Fin (k + 1)).1, Nat.lt_add_right 3 (0 : Fin (k + 1)).isLt⟩ = ω 0 :=
        congrArg ω (Fin.ext rfl)
      have htail : Fin.tail (fun i : Fin (k + 1) => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩) =
          (fun i : Fin k => (Fin.tail ω) ⟨i.1, Nat.lt_add_right 3 i.isLt⟩) := by
        ext i; rfl
      rw [heq0, htail]
      exact pathA_take_eq k t (a + (ω 0).1) (Fin.tail ω) (by omega)

lemma greedyNSCount_eq_zero_implies_all_stubborn (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ (k r a : ℕ) (ω : Fin (k + 3) → Fin 4), greedyNSCount L ξ (k + 3) r a ω = 0 →
      ∀ t : ℕ, t ≤ k → IsStubbornState L ξ (r + t) (pathA a ω t)
  | 0, r, a, ω, hg, t, ht => by
      obtain rfl : t = 0 := by omega
      rw [Nat.add_zero, show pathA a ω 0 = a by rfl]
      unfold greedyNSCount at hg
      by_contra hns
      simp [hns] at hg
  | k + 1, r, a, ω, hg, t, ht => by
      have h0 : IsStubbornState L ξ r a := by
        by_contra hns
        unfold greedyNSCount at hg
        simp [hns] at hg
      cases t with
      | zero => simpa [Nat.add_zero, pathA] using h0
      | succ t' =>
          have htail : greedyNSCount L ξ (k + 3) (r + 1) (a + (ω 0).1) (Fin.tail ω) = 0 := by
            conv_lhs at hg => unfold greedyNSCount
            simpa [h0] using hg
          have ih := greedyNSCount_eq_zero_implies_all_stubborn L ξ k (r + 1) (a + (ω 0).1)
            (Fin.tail ω) htail t' (by omega)
          rwa [show (r + 1) + t' = r + (t' + 1) by omega, ← pathA_succ_apply] at ih

private lemma diffusive_block_walk_indicator_le {L r a B T : ℕ}
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hRB : r + B + 3 ≤ L / 6) (ha : a ≤ 3 * r)
    (hdepth : ∀ r' a' : ℕ, r ≤ r' → r' ≤ r + B → a ≤ a' → a' ≤ 3 * r' →
      IsStubbornState L ξ r' a' →
      (2 : ℤ) ^ (L - 3 * r') ≤ 160 * (2 : ℤ) ^ T * |srem (L - 3 * r') (proj3Residue L ξ r' a')|)
    (ω : Fin (B + 3) → Fin 4) :
    (if greedyNSCount L ξ (B + 3) r a ω = 0 then (1 : ℝ) else 0) ≤
      (if |cramerCenteredWalk B (fun i : Fin B => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩)| ≤ (T : ℝ) then 1 else 0) := by
  split_ifs with hg0 hwalk
  · exact le_rfl
  · exfalso
    let ω' : Fin B → Fin 4 := fun i => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩
    have hall : ∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r + t) (pathA a ω' t) := fun t ht => by
      rw [pathA_take_eq B t a ω ht]
      exact greedyNSCount_eq_zero_implies_all_stubborn L ξ B r a ω hg0 t ht
    have hpa0 : pathA a ω' 0 = a := by cases B <;> rfl
    have hmonoB : a ≤ pathA a ω' B := by
      have := pathA_mono a ω' (Nat.zero_le B) le_rfl
      linarith only [this, hpa0]
    have haB_le : pathA a ω' B ≤ 3 * (r + B) := by
      have := pathA_le_add_three_mul a ω' B le_rfl
      omega
    have hstrip := stubborn_b_step_ladder_product_and_strip ξ hξ hdist (by omega : r + B ≤ L / 6) ω' hall
      (hdepth r a le_rfl (by omega) le_rfl ha (by simpa [hpa0] using hall 0 (Nat.zero_le B)))
      (hdepth (r + B) (pathA a ω' B) (by omega) le_rfl hmonoB haB_le (hall B le_rfl))
    exact hwalk hstrip.2
  · exact zero_le_one
  · exact le_rfl

lemma dgr_sum_filter_ite {α : Type*} [Fintype α] (w : α → ℝ) (P : α → Prop)
    [DecidablePred P] :
    ∑ x : α, w x * (if P x then (1 : ℝ) else 0) = ∑ x ∈ Finset.univ.filter P, w x := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring

private lemma dgr_cramer_escape_of_eq {B T : ℕ} (hB : B = 2 * T ^ 2 + 1) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin B → Fin 4 => |cramerCenteredWalk B ω| ≤ (T : ℝ)),
      cramerPathProb B ω ≤ 11 / 12 := by
  subst hB
  exact cramer_centered_binomial_escape_one_twelfth T

private lemma diffusive_block_tail_zero_le_11_12 {L r a B T : ℕ} (hB : B = 2 * T ^ 2 + 1)
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hRB : r + B + 3 ≤ L / 6) (ha : a ≤ 3 * r)
    (hdepth : ∀ r' a' : ℕ, r ≤ r' → r' ≤ r + B → a ≤ a' → a' ≤ 3 * r' →
      IsStubbornState L ξ r' a' →
      (2 : ℤ) ^ (L - 3 * r') ≤ 160 * (2 : ℤ) ^ T * |srem (L - 3 * r') (proj3Residue L ξ r' a')|) :
    tailPathSum L ξ (B + 3) r a
      (fun ω => if greedyNSCount L ξ (B + 3) r a ω = 0 then (1 : ℝ) else 0) ≤ 11 / 12 := by
  have h1 : tailPathSum L ξ (B + 3) r a
      (fun ω => if greedyNSCount L ξ (B + 3) r a ω = 0 then (1 : ℝ) else 0) ≤
      tailPathSum L ξ (B + 3) r a
        (fun ω => if |cramerCenteredWalk B (fun i : Fin B => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩)| ≤ (T : ℝ) then 1 else 0) :=
    tailPathSum_le_of_le L ξ (B + 3) r a _ _
      (diffusive_block_walk_indicator_le ξ hξ hdist hRB ha hdepth)
  have h2 : tailPathSum L ξ (B + 3) r a
      (fun ω => if |cramerCenteredWalk B (fun i : Fin B => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩)| ≤ (T : ℝ) then 1 else 0) ≤
      tailPathSum L ξ B r a
        (fun ω' => if |cramerCenteredWalk B ω'| ≤ (T : ℝ) then 1 else 0) :=
    tailPathSum_prefix_drop3 L ξ B r a
      (fun ω' => if |cramerCenteredWalk B ω'| ≤ (T : ℝ) then 1 else 0)
      (fun ω' => by split_ifs <;> norm_num) ha
  have h3 : tailPathSum L ξ B r a
      (fun ω' => if |cramerCenteredWalk B ω'| ≤ (T : ℝ) then 1 else 0) ≤
      ∑ ω' : Fin B → Fin 4,
        cramerPathProb B ω' * (if |cramerCenteredWalk B ω'| ≤ (T : ℝ) then 1 else 0) :=
    tailPathSum_le_cramerPathProb L ξ B r a _ (fun ω' => by split_ifs <;> norm_num)
  have h4 := dgr_sum_filter_ite (cramerPathProb B) (fun ω' : Fin B → Fin 4 => |cramerCenteredWalk B ω'| ≤ (T : ℝ))
  have h5 := dgr_cramer_escape_of_eq hB
  exact h1.trans (h2.trans (h3.trans (h4.trans_le h5)))

private lemma diffusive_block_contraction_aux {L r a B T : ℕ} (hB : B = 2 * T ^ 2 + 1)
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hRB : r + B + 3 ≤ L / 6) (ha : a ≤ 3 * r)
    (hlog_lt : Nat.log 3 (circDist L ξ) < a)
    (hdepth : ∀ r' a' : ℕ, r ≤ r' → r' ≤ r + B → a ≤ a' → a' ≤ 3 * r' →
      IsStubbornState L ξ r' a' →
      (2 : ℤ) ^ (L - 3 * r') ≤ 160 * (2 : ℤ) ^ T * |srem (L - 3 * r') (proj3Residue L ξ r' a')|) :
    tailPathSum L ξ (B + 3) r a (fun _ => 1) ≤ 1 - 1 / 1215000 := by
  have hc₀_pos : (0 : ℝ) < (1 - 1 / 101250 : ℝ) := by norm_num
  have hpt : ∀ ω : Fin (B + 3) → Fin 4,
      (1 : ℝ) ≤ (1 - 1 / 101250 : ℝ) * (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ (B + 3) r a ω : ℤ)) +
        (1 / 101250 : ℝ) * (if greedyNSCount L ξ (B + 3) r a ω = 0 then 1 else 0) := fun ω => by
    by_cases hg0 : greedyNSCount L ξ (B + 3) r a ω = 0
    · simp [hg0]
    · have hg1 : 1 ≤ greedyNSCount L ξ (B + 3) r a ω := Nat.one_le_iff_ne_zero.mpr hg0
      have hpow : (1 - 1 / 101250 : ℝ) ^ greedyNSCount L ξ (B + 3) r a ω ≤ (1 - 1 / 101250 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one hc₀_pos.le (by norm_num) hg1
      rw [pow_one] at hpow
      have hdiv : (1 : ℝ) ≤ (1 - 1 / 101250 : ℝ) * ((1 - 1 / 101250 : ℝ) ^ greedyNSCount L ξ (B + 3) r a ω)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (pow_pos hc₀_pos _)]
        exact hpow
      rw [zpow_neg, zpow_natCast]
      simp only [hg0, ↓reduceIte, mul_zero, add_zero]
      exact hdiv
  have h1 := tailPathSum_le_of_le L ξ (B + 3) r a _ _ hpt
  rw [tailPathSum_add, tailPathSum_const_mul, tailPathSum_const_mul] at h1
  have hsm := greedy_three_spaced_supermartingale_le_one L ξ (B + 3) r a (by omega) ha
  have hsm_mul : (1 - 1 / 101250 : ℝ) * tailPathSum L ξ (B + 3) r a
      (fun ω => (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ (B + 3) r a ω : ℤ))) ≤ (1 - 1 / 101250 : ℝ) :=
    (mul_le_mul_of_nonneg_left hsm hc₀_pos.le).trans_eq (mul_one _)
  have htail2 := diffusive_block_tail_zero_le_11_12 hB ξ hξ hdist hRB ha hdepth
  have _ := hlog_lt
  linarith only [h1, hsm_mul, htail2]

/-- **Diffusive Block Contraction (`Track 41A`):**
Across any `(B + 3)`-slice block (`B = 2 * T^2 + 1`, `Nat.log 3 (circDist L ξ) < a`,
`2^(L - 3*r') ≤ 160 * 2^T * |s|`), `tailPathSum ≤ 1 - 1 / 1215000`. -/
theorem diffusive_block_contraction_le_one_sub_inv_1215000 {L r a T : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hRB : r + (2 * T ^ 2 + 1) + 3 ≤ L / 6) (ha : a ≤ 3 * r)
    (hlog_lt : Nat.log 3 (circDist L ξ) < a)
    (hdepth : ∀ r' a' : ℕ, r ≤ r' → r' ≤ r + (2 * T ^ 2 + 1) → a ≤ a' → a' ≤ 3 * r' →
      IsStubbornState L ξ r' a' →
      (2 : ℤ) ^ (L - 3 * r') ≤ 160 * (2 : ℤ) ^ T * |srem (L - 3 * r') (proj3Residue L ξ r' a')|) :
    tailPathSum L ξ (2 * T ^ 2 + 1 + 3) r a (fun _ => 1) ≤ 1 - 1 / 1215000 :=
  diffusive_block_contraction_aux rfl ξ hξ hdist hRB ha hlog_lt hdepth

/-! ## 2. Multi-Block Iteration, Prefix Chernoff Coupling, & Polynomial-Band Bridge 1 -/

lemma tailPathSum_split (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ (k m r a : ℕ),
      tailPathSum L ξ (k + m) r a (fun _ => 1) =
        tailPathSum L ξ k r a (fun ω₁ =>
          tailPathSum L ξ m (r + k) (pathA a ω₁ k) (fun _ => 1))
  | 0, m, r, a => by
      have h0 : 0 + m = m := Nat.zero_add m
      rw [tailPathSum_cast L ξ h0 r a (fun _ => 1)]
      simp only [tailPathSum, Nat.add_zero]
      have hpa : pathA a Fin.elim0 0 = a := rfl
      rw [hpa]
  | k + 1, m, r, a => by
      have hsucc : (k + 1) + m = (k + m) + 1 := Nat.succ_add k m
      rw [← tailPathSum_cast L ξ hsucc.symm r a (fun _ => 1)]
      simp only [tailPathSum]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      rw [tailPathSum_split L ξ k m (r + 1) (a + b.1)]
      refine congrArg (tailPathSum L ξ k (r + 1) (a + b.1)) (funext fun ω₁ => ?_)
      rw [show r + 1 + k = r + (k + 1) by omega, ← pathA_final_cons]

lemma tailPathSum_truncate {L k m r a : ℕ} (hm : k ≤ m) (ξ : ZMod (2 ^ L))
    (ha : a ≤ 3 * r) :
    tailPathSum L ξ m r a (fun _ => 1) ≤ tailPathSum L ξ k r a (fun _ => 1) := by
  rw [show m = k + (m - k) by omega, tailPathSum_split]
  refine tailPathSum_le_of_le L ξ k r a _ _ fun ω₁ => ?_
  have ha1 : pathA a ω₁ k ≤ 3 * (r + k) := by
    have := pathA_le_add_three_mul a ω₁ k le_rfl; omega
  exact tailPathSum_le_one_of_le L ξ (m - k) (r + k) (pathA a ω₁ k) ha1

lemma diffusive_multi_block_contraction_pow {L T : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hdepth : ∀ r' a' : ℕ, L / 12 ≤ r' → r' < L / 6 → a' ≤ 3 * r' →
      Nat.log 3 (circDist L ξ) < a' → IsStubbornState L ξ r' a' →
      (2 : ℤ) ^ (L - 3 * r') ≤ 160 * (2 : ℤ) ^ T * |srem (L - 3 * r') (proj3Residue L ξ r' a')|) :
    ∀ (k r a : ℕ), L / 12 ≤ r → r + k * (2 * T ^ 2 + 1 + 3) ≤ L / 6 → a ≤ 3 * r →
      Nat.log 3 (circDist L ξ) < a →
      tailPathSum L ξ (k * (2 * T ^ 2 + 1 + 3)) r a (fun _ => 1) ≤ (1 - 1 / 1215000 : ℝ) ^ k
  | 0, r, a, _, _, _, _ => by rw [Nat.zero_mul]; simp [tailPathSum]
  | k + 1, r, a, hr_lo, hr_hi, ha, hlog_lt => by
      let blk := 2 * T ^ 2 + 1 + 3
      rw [show (k + 1) * blk = blk + k * blk by ring, tailPathSum_split]
      have hmul_expand : (k + 1) * blk = blk + k * blk := by ring
      have hrec : ∀ ω₁ : Fin blk → Fin 4,
          tailPathSum L ξ (k * blk) (r + blk) (pathA a ω₁ blk) (fun _ => 1) ≤
            (1 - 1 / 1215000 : ℝ) ^ k := fun ω₁ => by
        have hpa_ge : a ≤ pathA a ω₁ blk := by
          have := pathA_mono a ω₁ (Nat.zero_le blk) le_rfl
          have h0 : pathA a ω₁ 0 = a := by dsimp [blk]; rfl
          linarith only [this, h0]
        have hpa_le : pathA a ω₁ blk ≤ 3 * (r + blk) := by
          have := pathA_le_add_three_mul a ω₁ blk le_rfl; omega
        have hr_next : (r + blk) + k * blk ≤ L / 6 := by
          dsimp [blk] at hr_hi ⊢; linarith only [hr_hi, hmul_expand]
        exact diffusive_multi_block_contraction_pow ξ hξ hdist hdepth k (r + blk) (pathA a ω₁ blk)
          (by omega) hr_next hpa_le (lt_of_lt_of_le hlog_lt hpa_ge)
      have h1 : tailPathSum L ξ blk r a (fun ω₁ =>
            tailPathSum L ξ (k * blk) (r + blk) (pathA a ω₁ blk) (fun _ => 1)) ≤
          tailPathSum L ξ blk r a (fun _ => (1 - 1 / 1215000 : ℝ) ^ k) :=
        tailPathSum_le_of_le L ξ blk r a _ _ hrec
      rw [show (fun _ : Fin blk → Fin 4 => (1 - 1 / 1215000 : ℝ) ^ k) =
          (fun _ => (1 - 1 / 1215000 : ℝ) ^ k * 1) from funext fun _ => by simp,
        tailPathSum_const_mul] at h1
      have hrb_le : r + (2 * T ^ 2 + 1) + 3 ≤ L / 6 := by
        have h1blk : blk ≤ (k + 1) * blk := Nat.le_mul_of_pos_left blk (Nat.succ_pos k)
        dsimp [blk] at hr_hi h1blk ⊢; linarith only [hr_hi, h1blk]
      have hblk := diffusive_block_contraction_le_one_sub_inv_1215000 (T := T) ξ hξ hdist
        hrb_le ha hlog_lt fun r' a' hr'1 hr'2 ha'1 ha'2 hst =>
          hdepth r' a' (by omega) (by linarith only [hr'2, hrb_le])
            ha'2 (lt_of_lt_of_le hlog_lt ha'1) hst
      have hpow_nn : 0 ≤ (1 - 1 / 1215000 : ℝ) ^ k := by positivity
      calc tailPathSum L ξ blk r a (fun ω₁ =>
              tailPathSum L ξ (k * blk) (r + blk) (pathA a ω₁ blk) (fun _ => 1))
          ≤ (1 - 1 / 1215000 : ℝ) ^ k * tailPathSum L ξ blk r a (fun _ => 1) := h1
        _ ≤ (1 - 1 / 1215000 : ℝ) ^ k * (1 - 1 / 1215000 : ℝ) :=
            mul_le_mul_of_nonneg_left hblk hpow_nn
        _ = (1 - 1 / 1215000 : ℝ) ^ (k + 1) := (pow_succ (1 - 1 / 1215000 : ℝ) k).symm

/-- Diffusive threshold `T_diff(L) = ⌊√L / (log₂ L + 1)⌋`. -/
def T_diff (L : ℕ) : ℕ :=
  Nat.sqrt L / (Nat.log 2 L + 1)

/-- **Polynomial-Band `√L / log L` Single-State Depth Hypothesis (`Track 41A`):**
For every polynomial degree `D : ℕ`, once `L` is sufficiently large, every non-zero-`q`
stubborn state on `r ∈ [L/12, L/6)` at mode `0 < circDist L ξ < L^D` has depth at most `T_diff L`. -/
def SubSqrtPolyBandCorridorDepth : Prop :=
  ∀ D : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D →
    ∀ r : ℕ, L / 12 ≤ r → r < L / 6 → ∀ a : ℕ, a ≤ 3 * r →
      IsStubbornState L ξ r a → ¬ isZeroQStubborn L ξ r a →
      (2 : ℤ) ^ (L - 3 * r) ≤ 160 * (2 : ℤ) ^ (T_diff L) * |srem (L - 3 * r) (proj3Residue L ξ r a)|

lemma dgr_q0_elim_of_log_lt {L r a : ℕ} (hrL : 3 * r ≤ L) (ξ : ZMod (2 ^ L))
    (hs_ne : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0) (hst : IsStubbornState L ξ r a)
    (hlog_lt : Nat.log 3 (circDist L ξ) < a) : ¬ isZeroQStubborn L ξ r a := by
  intro hqz
  obtain ⟨q₀, ⟨hq₀_eq, hq₀_cap, _⟩, _⟩ := stubborn_q_duality_and_q0_burnin_cap hrL ξ hs_ne hst.2.1
  have htf := (threeFreePart_spec hs_ne).1
  have hzero : (3 : ℤ) ^ (a + 1 + padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs) *
      threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a)) = srem L ξ := by
    rw [pow_add, mul_assoc, htf]; exact hqz.2
  have hq0 : q₀ = 0 := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (L - 3 * r) ≠ 0) (by linarith [hq₀_eq, hzero])
  have h3_le := hq₀_cap hq0
  have h3a_le : 3 ^ (a + 1) ≤ circDist L ξ := by
    have hpow : (3 : ℤ) ^ (a + 1) ≤
        (3 : ℤ) ^ (a + 1 + padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs) :=
      by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
    have hcd : |srem L ξ| = (circDist L ξ : ℤ) := by rw [Int.abs_eq_natAbs, acorr_srem_natAbs_eq_circDist]
    exact_mod_cast (hpow.trans (h3_le.trans_eq hcd))
  have hlog_ge : a + 1 ≤ Nat.log 3 (circDist L ξ) := Nat.le_log_of_pow_le (by decide : 1 < 3) h3a_le
  omega

lemma dgr_log_cube_le_pow2 : ∀ k : ℕ, 17 ≤ k → (k + 1) ^ 4 ≤ 2 ^ k
  | 0, h => by omega
  | k + 1, h => by
      rcases eq_or_lt_of_le h with h17 | hgt
      · obtain rfl : k = 16 := by omega
        decide
      · have ih := dgr_log_cube_le_pow2 k (by omega)
        have hstep : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
          have hk17 : 17 ≤ k := by omega
          have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
          have hfrac : (k + 2 : ℝ) / (k + 1 : ℝ) ≤ 16 / 15 := by
            rw [div_le_div_iff₀ hk1_pos (by norm_num)]
            linarith [show (17 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk17]
          have hpow : ((k + 2 : ℝ) / (k + 1 : ℝ)) ^ 4 ≤ (16 / 15 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hfrac 4
          have h16 : (16 / 15 : ℝ) ^ 4 ≤ 2 := by norm_num
          rw [div_pow, div_le_iff₀ (by positivity)] at hpow
          exact_mod_cast hpow.trans (mul_le_mul_of_nonneg_right h16 (by positivity))
        calc (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := hstep
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ']

lemma dgr_log3_lt_of_circDist_lt_pow {L D c a : ℕ}
    (hL64 : 64 ≤ L) (hM_D : 100 * D + 200 ≤ Nat.log 2 L + 1)
    (hdist : c < L ^ D) (h3r : 3 * (L / 12) ≤ 2 * a) :
    Nat.log 3 c < a := by
  by_cases hcd0 : c = 0
  · simp [hcd0]
    have : 1 ≤ L / 12 := by omega
    omega
  · have hL_pos : 1 ≤ L := by omega
    have hLne : L ≠ 0 := by omega
    have hM17 : 17 ≤ Nat.log 2 L := by omega
    have hM4 : (Nat.log 2 L + 1) ^ 4 ≤ L :=
      (dgr_log_cube_le_pow2 (Nat.log 2 L) hM17).trans (Nat.pow_log_le_self 2 hLne)
    have hlt2 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
    have hLD_lt : L ^ D < 2 ^ (D * (Nat.log 2 L + 1)) := by
      cases D with
      | zero => simp at hdist; exact absurd hdist hcd0
      | succ D' =>
          have h1 := Nat.pow_lt_pow_left hlt2 (Nat.succ_ne_zero D')
          rwa [← pow_mul, mul_comm (Nat.log 2 L + 1) (D' + 1)] at h1
    have hlog2_LD : Nat.log 2 (L ^ D) ≤ D * (Nat.log 2 L + 1) := by
      by_contra hcon
      have h1 : D * (Nat.log 2 L + 1) ≤ Nat.log 2 (L ^ D) := by omega
      have hp := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1).trans
        (Nat.pow_log_le_self 2 (pow_ne_zero D hLne))
      exact Nat.not_lt_of_ge hp hLD_lt
    have h32 : 2 ^ Nat.log 3 c ≤ L ^ D := by
      have hpow3 := Nat.pow_log_le_self 3 hcd0
      have h23 := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (Nat.log 3 c)
      exact (h23.trans hpow3).trans hdist.le
    have hlog_circ : Nat.log 3 c ≤ D * (Nat.log 2 L + 1) := by
      have h1 := Nat.le_log_of_pow_le (by decide : 1 < 2) h32
      exact h1.trans hlog2_LD
    have h16M : (1600 * D + 3200) * (Nat.log 2 L + 1) ≤ L := by
      have h1 : (Nat.log 2 L + 1) ^ 3 ≤ (Nat.log 2 L + 1) ^ 4 :=
        Nat.pow_le_pow_right (by omega : 1 ≤ Nat.log 2 L + 1) (by decide)
      have h2 : 1600 * D + 3200 ≤ (Nat.log 2 L + 1) ^ 2 := by nlinarith only [hM_D]
      calc (1600 * D + 3200) * (Nat.log 2 L + 1)
          ≤ (Nat.log 2 L + 1) ^ 2 * (Nat.log 2 L + 1) := Nat.mul_le_mul_right _ h2
        _ = (Nat.log 2 L + 1) ^ 3 := by ring
        _ ≤ L := h1.trans hM4
    have h16M' : 1600 * (D * (Nat.log 2 L + 1)) + 3200 * (Nat.log 2 L + 1) ≤ L := by
      linarith only [h16M]
    omega

private lemma dgr_exists_poly_dp (hsub : SubSqrtPolyBandCorridorDepth) :
    ∀ D N : ℕ, ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      L ^ N ≤ 2 ^ L ∧
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D →
        tiltedTransferDP L ξ ≤ 1 / (L : ℝ) ^ (N + 3) := by
  obtain ⟨c₀, hc₀_pos, hspitzer⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
  intro D N
  obtain ⟨L_d, hLd⟩ := hsub D
  let C_m := 91 * 1215000 * (N + 4) + 100
  let k_min := max 60 (max C_m (100 * D + 200))
  obtain ⟨L_big, h64, hL_kmin⟩ : ∃ L₀ : ℕ, 64 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → k_min ≤ Nat.log 2 L + 1 ∧ L ^ (N + D + 1) < 2 ^ (L / 2) := by
    refine ⟨2 ^ k_min, le_trans (le_trans (by decide : 64 ≤ 2 ^ 6)
        (Nat.pow_le_pow_right (by decide) (by decide : 6 ≤ 60)))
      (Nat.pow_le_pow_right (by decide) (le_max_left 60 _)), fun L hL => ?_⟩
    have hLne : L ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (pow_pos (by decide) k_min) hL)
    have hlog : k_min ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by decide) hLne).mpr hL
    have hlt2 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
    have hM17 : 17 ≤ Nat.log 2 L := by omega
    have hlog4 : (Nat.log 2 L + 1) ^ 4 ≤ 2 ^ Nat.log 2 L := dgr_log_cube_le_pow2 _ hM17
    have hN_le : N + D + 1 ≤ Nat.log 2 L + 1 := by omega
    have hpow_ND : L ^ (N + D + 1) < (2 ^ (Nat.log 2 L + 1)) ^ (N + D + 1) :=
      Nat.pow_lt_pow_left hlt2 (by omega)
    rw [← pow_mul] at hpow_ND
    have hmul_le : (Nat.log 2 L + 1) * (N + D + 1) ≤ (Nat.log 2 L + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left (Nat.log 2 L + 1) hN_le
    have hsq_le_half : (Nat.log 2 L + 1) ^ 2 ≤ L / 2 := by
      have h4_le_L : (Nat.log 2 L + 1) ^ 4 ≤ L := hlog4.trans (Nat.pow_log_le_self 2 hLne)
      have h4m : 4 * (Nat.log 2 L + 1) ^ 2 ≤ (Nat.log 2 L + 1) ^ 4 := by
        have hM2 : 2 ≤ Nat.log 2 L + 1 := by omega
        have h4 : 4 ≤ (Nat.log 2 L + 1) ^ 2 := by nlinarith only [hM2]
        calc 4 * (Nat.log 2 L + 1) ^ 2
            ≤ (Nat.log 2 L + 1) ^ 2 * (Nat.log 2 L + 1) ^ 2 := Nat.mul_le_mul_right _ h4
          _ = (Nat.log 2 L + 1) ^ 4 := by ring
      omega
    exact ⟨by omega, lt_of_lt_of_le hpow_ND (Nat.pow_le_pow_right (by decide) (hmul_le.trans hsq_le_half))⟩
  refine ⟨max L_d L_big, le_trans h64 (le_max_right _ _), fun L hL => ?_⟩
  have hLdL : L_d ≤ L := le_trans (le_max_left _ _) hL
  have hLbL : L_big ≤ L := le_trans (le_max_right _ _) hL
  have hL64 : 64 ≤ L := h64.trans hLbL
  have hL_pos : 1 ≤ L := by omega
  obtain ⟨hk_log, hpow_half⟩ := hL_kmin L hLbL
  have hLN_2L : L ^ N ≤ 2 ^ L := by
    have h1 : L ^ N ≤ L ^ (N + D + 1) := Nat.pow_le_pow_right hL_pos (by omega)
    exact (h1.trans hpow_half.le).trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self L 2))
  refine ⟨hLN_2L, fun ξ hξ hdist => ?_⟩
  have hdist_half : circDist L ξ < 2 ^ (L / 2) := by
    have hLD_half : L ^ D ≤ L ^ (N + D + 1) := Nat.pow_le_pow_right hL_pos (by omega)
    exact lt_of_lt_of_le hdist (hLD_half.trans hpow_half.le)
  let r₁ := L / 12
  let R := L / 6
  let T := T_diff L
  let blk := 2 * T ^ 2 + 1 + 3
  let k := (R - r₁) / blk
  have hR_le : R ≤ L / 6 := le_rfl
  have hR3 : 3 * R ≤ L := by dsimp [R]; omega
  have hr1_le_R : r₁ ≤ R := by dsimp [r₁, R]; omega
  have hdp_le : tiltedTransferDP L ξ ≤ tailPathSum L ξ R 0 0 (fun _ => 1) :=
    (tiltedTransferDP_le_sliceMass ξ hR3).trans_eq (tiltedSliceMass_eq_tailPathSum L ξ R)
  have hsplit_R : tailPathSum L ξ R 0 0 (fun _ => 1) =
      tailPathSum L ξ r₁ 0 0 (fun ω₁ => tailPathSum L ξ (R - r₁) r₁ (pathA 0 ω₁ r₁) (fun _ => 1)) := by
    have h1 := tailPathSum_split L ξ r₁ (R - r₁) 0 0
    rwa [show r₁ + (R - r₁) = R by omega, Nat.zero_add] at h1
  have hM_log : 91 * 1215000 * (N + 4) + 100 ≤ Nat.log 2 L + 1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right 60 _)) hk_log
  have hM_D : 100 * D + 200 ≤ Nat.log 2 L + 1 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right 60 _)) hk_log
  have hlog_bound : ∀ ω₁ : Fin r₁ → Fin 4,
      3 * r₁ ≤ 2 * pathA 0 ω₁ r₁ → Nat.log 3 (circDist L ξ) < pathA 0 ω₁ r₁ := fun ω₁ h3r =>
    dgr_log3_lt_of_circDist_lt_pow hL64 hM_D hdist h3r
  have hdepth_ok : ∀ r' a' : ℕ, L / 12 ≤ r' → r' < L / 6 → a' ≤ 3 * r' →
      Nat.log 3 (circDist L ξ) < a' → IsStubbornState L ξ r' a' →
      (2 : ℤ) ^ (L - 3 * r') ≤ 160 * (2 : ℤ) ^ T * |srem (L - 3 * r') (proj3Residue L ξ r' a')| := by
    intro r' a' hr'1 hr'2 ha' hlog' hst'
    have hM_ge : L / 2 ≤ L - 3 * r' := by omega
    have hs_ne := srem_proj3Residue_ne_zero_of_circDist_lt (a := a') (by omega : 3 * r' ≤ L) ξ hξ
      (lt_of_lt_of_le hdist_half (Nat.pow_le_pow_right (by decide) hM_ge))
    have hnz := dgr_q0_elim_of_log_lt (by omega) ξ hs_ne hst' hlog'
    exact hLd L hLdL ξ hξ hdist r' hr'1 hr'2 a' ha' hst' hnz
  have hsplit_pt : ∀ ω₁ : Fin r₁ → Fin 4,
      tailPathSum L ξ (R - r₁) r₁ (pathA 0 ω₁ r₁) (fun _ => 1) ≤
        (if 2 * pathA 0 ω₁ r₁ < 3 * r₁ then 1 else 0) + (1 - 1 / 1215000 : ℝ) ^ k := fun ω₁ => by
    have ha1_le : pathA 0 ω₁ r₁ ≤ 3 * r₁ := by
      have := pathA_le_add_three_mul 0 ω₁ r₁ le_rfl; omega
    by_cases hlt : 2 * pathA 0 ω₁ r₁ < 3 * r₁
    · simp only [hlt, ↓reduceIte]
      have hle1 := tailPathSum_le_one_of_le L ξ (R - r₁) r₁ (pathA 0 ω₁ r₁) ha1_le
      linarith only [hle1, show (0 : ℝ) ≤ (1 - 1 / 1215000 : ℝ) ^ k by positivity]
    · simp only [hlt, ↓reduceIte, zero_add]
      have hkblk : k * blk ≤ R - r₁ := Nat.div_mul_le_self (R - r₁) blk
      have htr := tailPathSum_truncate hkblk ξ ha1_le
      have hk_end : r₁ + k * blk ≤ L / 6 := by
        have : r₁ ≤ R := hr1_le_R
        have : R ≤ L / 6 := hR_le
        omega
      have hmblk := diffusive_multi_block_contraction_pow ξ hξ hdist_half hdepth_ok k r₁ (pathA 0 ω₁ r₁)
        le_rfl hk_end ha1_le (hlog_bound ω₁ (by omega))
      exact htr.trans hmblk
  have hsum_R : tailPathSum L ξ R 0 0 (fun _ => 1) ≤
      (91 / 100 : ℝ) ^ r₁ + (1 - 1 / 1215000 : ℝ) ^ k := by
    rw [hsplit_R]
    have h1 := tailPathSum_le_of_le L ξ r₁ 0 0 _ _ hsplit_pt
    rw [tailPathSum_add] at h1
    have htail_eq : tailPathSum L ξ r₁ 0 0 (fun _ => (1 - 1 / 1215000 : ℝ) ^ k) =
        (1 - 1 / 1215000 : ℝ) ^ k * tailPathSum L ξ r₁ 0 0 (fun _ => 1) := by
      simpa [mul_one] using tailPathSum_const_mul L ξ ((1 - 1 / 1215000 : ℝ) ^ k) r₁ 0 0 (fun _ => 1)
    rw [htail_eq] at h1
    have hr1_one : tailPathSum L ξ r₁ 0 0 (fun _ => 1) ≤ 1 := tailPathSum_le_one_of_le L ξ r₁ 0 0 (by omega)
    have hterm2 : (1 - 1 / 1215000 : ℝ) ^ k * tailPathSum L ξ r₁ 0 0 (fun _ => 1) ≤
        (1 - 1 / 1215000 : ℝ) ^ k := (mul_le_mul_of_nonneg_left hr1_one (by positivity)).trans_eq (mul_one _)
    linarith only [h1, hterm2, cramer_left_tail_chernoff_91_100 L r₁ ξ]
  have hM_val_pos : 1 ≤ Nat.log 2 L + 1 := Nat.succ_pos _
  have hblk_ub : blk * (Nat.log 2 L + 1) ^ 2 ≤ 6 * L + 4 * (Nat.log 2 L + 1) ^ 2 := by
    have hTM : T * (Nat.log 2 L + 1) ≤ Nat.sqrt L := Nat.div_mul_le_self _ _
    have hT2 : T ^ 2 * (Nat.log 2 L + 1) ^ 2 ≤ L := by
      calc T ^ 2 * (Nat.log 2 L + 1) ^ 2 = (T * (Nat.log 2 L + 1)) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (Nat.sqrt L) ^ 2 := Nat.pow_le_pow_left hTM 2
        _ ≤ L := by rw [sq]; exact Nat.sqrt_le L
    dsimp [blk]
    nlinarith only [hT2]
  have hk_ge_MN : 1215000 * ((N + 4) * (Nat.log 2 L + 1)) ≤ k := by
    have hM4 : (Nat.log 2 L + 1) ^ 4 ≤ L := by
      have hLne : L ≠ 0 := by omega
      exact (dgr_log_cube_le_pow2 (Nat.log 2 L) (by omega)).trans (Nat.pow_log_le_self 2 hLne)
    have hM2_L : 4 * (Nat.log 2 L + 1) ^ 2 ≤ L := by
      have hM2 : 2 ≤ Nat.log 2 L + 1 := by omega
      have h2 : 4 ≤ (Nat.log 2 L + 1) ^ 2 := by nlinarith only [hM2]
      calc 4 * (Nat.log 2 L + 1) ^ 2
          ≤ (Nat.log 2 L + 1) ^ 2 * (Nat.log 2 L + 1) ^ 2 := Nat.mul_le_mul_right _ h2
        _ = (Nat.log 2 L + 1) ^ 4 := by ring
        _ ≤ L := hM4
    have hblk_7L : blk * (Nat.log 2 L + 1) ^ 2 ≤ 7 * L := by omega
    have hRr_ge : L ≤ 13 * (R - r₁) := by dsimp [R, r₁]; omega
    have hdiv_lhs : 1215000 * ((N + 4) * (Nat.log 2 L + 1)) * blk ≤ R - r₁ := by
      have h1 : 1215000 * ((N + 4) * (Nat.log 2 L + 1)) * (blk * (Nat.log 2 L + 1) ^ 2) ≤
          (R - r₁) * (Nat.log 2 L + 1) ^ 2 := by
        have hM_mul : 91 * 1215000 * (N + 4) ≤ (Nat.log 2 L + 1) := by omega
        calc 1215000 * ((N + 4) * (Nat.log 2 L + 1)) * (blk * (Nat.log 2 L + 1) ^ 2)
            ≤ 1215000 * ((N + 4) * (Nat.log 2 L + 1)) * (7 * L) := Nat.mul_le_mul_left _ hblk_7L
          _ ≤ 1215000 * ((N + 4) * (Nat.log 2 L + 1)) * (91 * (R - r₁)) := by
              exact Nat.mul_le_mul_left _ (by omega)
          _ = (91 * 1215000 * (N + 4)) * (Nat.log 2 L + 1) * (R - r₁) := by ring
          _ ≤ (Nat.log 2 L + 1) * (Nat.log 2 L + 1) * (R - r₁) := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM_mul)
          _ = (R - r₁) * (Nat.log 2 L + 1) ^ 2 := by ring
      have hM2_pos : 0 < (Nat.log 2 L + 1) ^ 2 := by positivity
      exact Nat.le_of_mul_le_mul_right (by linarith only [h1]) hM2_pos
    exact (Nat.le_div_iff_mul_le (by dsimp [blk]; omega)).mpr hdiv_lhs
  have hLN4_le_2 : (L : ℝ) ^ (N + 4) ≤ (2 : ℝ) ^ ((N + 4) * (Nat.log 2 L + 1)) := by
    have hLlt : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 L + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) L).le
    rw [mul_comm (N + 4), pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hLlt (N + 4)
  have hk_term : (1 - 1 / 1215000 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ ((N + 4) * (Nat.log 2 L + 1)) := by
    have hbase : (1 - 1 / 1215000 : ℝ) ^ 1215000 ≤ 1 / 2 := by
      have h1 : (1 - 1 / 1215000 : ℝ) ≤ Real.exp (-(1 / 1215000 : ℝ)) := by
        linarith only [Real.add_one_le_exp (-(1 / 1215000 : ℝ))]
      have hpow := pow_le_pow_left₀ (by norm_num) h1 1215000
      rw [← Real.exp_nat_mul] at hpow
      have harg : ((1215000 : ℕ) : ℝ) * -(1 / 1215000 : ℝ) = -1 := by norm_num
      rw [harg, Real.exp_neg] at hpow
      exact hpow.trans ((inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith only [Real.exp_one_gt_d9])).trans (by norm_num))
    calc (1 - 1 / 1215000 : ℝ) ^ k ≤ (1 - 1 / 1215000 : ℝ) ^ (1215000 * ((N + 4) * (Nat.log 2 L + 1))) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge_MN
      _ = ((1 - 1 / 1215000 : ℝ) ^ 1215000) ^ ((N + 4) * (Nat.log 2 L + 1)) := by rw [pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ ((N + 4) * (Nat.log 2 L + 1)) := pow_le_pow_left₀ (by positivity) hbase _
      _ = 1 / (2 : ℝ) ^ ((N + 4) * (Nat.log 2 L + 1)) := one_div_pow (2 : ℝ) _
  have hk_term' : (1 - 1 / 1215000 : ℝ) ^ k ≤ 1 / (L : ℝ) ^ (N + 4) :=
    hk_term.trans (one_div_le_one_div_of_le (by positivity) hLN4_le_2)
  have hr1_term : (91 / 100 : ℝ) ^ r₁ ≤ 1 / (L : ℝ) ^ (N + 4) := by
    have hpow91 : (91 / 100 : ℝ) ^ 8 ≤ 1 / 2 := by norm_num
    have h8_le_r1 : 8 * ((N + 4) * (Nat.log 2 L + 1)) ≤ r₁ := by
      have hM4 : (Nat.log 2 L + 1) ^ 4 ≤ L := by
        have hLne : L ≠ 0 := by omega
        exact (dgr_log_cube_le_pow2 (Nat.log 2 L) (by omega)).trans (Nat.pow_log_le_self 2 hLne)
      have h12M : 96 * (N + 4) ≤ (Nat.log 2 L + 1) := by omega
      have hL_ge : 96 * ((N + 4) * (Nat.log 2 L + 1)) ≤ L := by
        have hM2_le : (Nat.log 2 L + 1) ^ 2 ≤ L :=
          (Nat.pow_le_pow_right (by omega : 1 ≤ Nat.log 2 L + 1) (by decide : 2 ≤ 4)).trans hM4
        nlinarith only [h12M, hM2_le]
      dsimp [r₁]; omega
    calc (91 / 100 : ℝ) ^ r₁ ≤ (91 / 100 : ℝ) ^ (8 * ((N + 4) * (Nat.log 2 L + 1))) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h8_le_r1
      _ = ((91 / 100 : ℝ) ^ 8) ^ ((N + 4) * (Nat.log 2 L + 1)) := by rw [pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ ((N + 4) * (Nat.log 2 L + 1)) := pow_le_pow_left₀ (by positivity) hpow91 _
      _ = 1 / (2 : ℝ) ^ ((N + 4) * (Nat.log 2 L + 1)) := one_div_pow (2 : ℝ) _
      _ ≤ 1 / (L : ℝ) ^ (N + 4) := one_div_le_one_div_of_le (by positivity) hLN4_le_2
  have h2_le_L : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hsum_L : (1 : ℝ) / (L : ℝ) ^ (N + 4) + 1 / (L : ℝ) ^ (N + 4) ≤ 1 / (L : ℝ) ^ (N + 3) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (L : ℝ) ^ (N + 4) = (L : ℝ) ^ (N + 3) * (L : ℝ) := by rw [pow_succ]
    rw [hpow]; nlinarith only [h2_le_L, show (0 : ℝ) ≤ (L : ℝ) ^ (N + 3) by positivity]
  linarith only [hdp_le, hsum_R, hr1_term, hk_term', hsum_L]

/-- **Polynomial-Band `√L / log L` Bridge 1 Closure (`Track 41A`):**
From `SubSqrtPolyBandCorridorDepth` (`2^(L-3r) ≤ 160 * 2^(T_diff L) * |s|` on polynomial
bands `circDist L ξ < L^D`), unconditionally derives:
1. `swap3Avg L ξ ≤ 1 / L^N` for ALL polynomial degrees `D, N : ℕ`;
2. Arbitrary-degree `O(L^(-A))` decay (`∀ A : ℕ`) for BOTH `cellTV (a_poly L)` and `w1Dist`;
3. Unconditional-form Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` shell sparsity. -/
theorem subsqrt_poly_band_depth_closes_superpoly_bridge1
    (hsub : SubSqrtPolyBandCorridorDepth) :
    (∀ D N : ℕ, ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D → swap3Avg L ξ ≤ 1 / (L : ℝ) ^ N) ∧
    (∀ A : ℕ, ∃ C_A : ℝ, 0 < C_A ∧
      (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ))) ∧
      (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ)))) ∧
    (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotLiftIndH 1 1 (K + M) x ≤
        (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
          (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  obtain ⟨c₀, hc₀_pos, hspitzer⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
  have hdiag : ∀ N : ℕ, ∃ L_N : ℕ, 64 ≤ L_N ∧ ∀ L : ℕ, L_N ≤ L →
      L ^ N ≤ 2 ^ L ∧
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ N → swap3Avg L ξ ≤ 1 / (L : ℝ) ^ N := by
    intro N
    obtain ⟨L₀, h64, hdp⟩ := dgr_exists_poly_dp hsub N N
    refine ⟨max L₀ (Nat.ceil (1 / c₀) + 64), le_trans h64 (le_max_left _ _), fun L hL => ?_⟩
    have hL0 : L₀ ≤ L := le_trans (le_max_left _ _) hL
    have hLc0 : Nat.ceil (1 / c₀) + 64 ≤ L := le_trans (le_max_right _ _) hL
    have hL_pos : 1 ≤ L := by omega
    obtain ⟨hLN, hdpL⟩ := hdp L hL0
    refine ⟨hLN, fun ξ hξ hdist => ?_⟩
    have hdp_inv := hdpL ξ hξ hdist
    have hsp := hspitzer L hL_pos
    have h2H_pos : 0 < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
    have hB_pos : 0 < ((SwapHypercubeCore.ballotWords L).card : ℝ) := lt_of_lt_of_le (by positivity) hsp
    have hdp_swap : swap3TransferDP L ξ ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (1 / (L : ℝ) ^ (N + 3)) :=
      (swap3TransferDP_le_two_pow_binEntropy_mul_tilted hL_pos ξ).trans (mul_le_mul_of_nonneg_left hdp_inv h2H_pos.le)
    have hlow_inv : (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ ≤
        ((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hB_pos (by positivity)]
      rw [div_le_iff₀ (show (0 : ℝ) < (L : ℝ) * Real.sqrt (L : ℝ) by positivity)] at hsp
      linarith only [hsp]
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hsq_le : (L : ℝ) * Real.sqrt (L : ℝ) ≤ (L : ℝ) ^ 2 := by
      have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      nlinarith only [Real.sqrt_nonneg (L : ℝ), Real.mul_self_sqrt hLr_pos.le, h1L]
    have hc0L : 1 / c₀ ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / c₀) ≤ L))
    calc swap3Avg L ξ = swap3TransferDP L ξ * (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ := by
          rw [swap3Avg_eq_transfer_dp, div_eq_mul_inv]
      _ ≤ ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (1 / (L : ℝ) ^ (N + 3))) *
            (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) :=
          mul_le_mul hdp_swap hlow_inv (inv_nonneg.mpr hB_pos.le) (by positivity)
      _ = ((L : ℝ) * Real.sqrt (L : ℝ) / c₀) * (1 / (L : ℝ) ^ (N + 3)) := by field_simp [hc₀_pos.ne', h2H_pos.ne']
      _ ≤ ((L : ℝ) ^ 2 * (L : ℝ)) * (1 / (L : ℝ) ^ (N + 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_eq_mul_inv, mul_comm _ c₀⁻¹]
          calc c₀⁻¹ * ((L : ℝ) * Real.sqrt (L : ℝ)) = (1 / c₀) * ((L : ℝ) * Real.sqrt (L : ℝ)) := by rw [one_div]
            _ ≤ (L : ℝ) * (L : ℝ) ^ 2 := mul_le_mul hc0L hsq_le (by positivity) (by positivity)
            _ = (L : ℝ) ^ 2 * (L : ℝ) := by ring
      _ = 1 / (L : ℝ) ^ N := by field_simp [hLr_pos.ne']; ring
  have hDN : ∀ D N : ℕ, ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D → swap3Avg L ξ ≤ 1 / (L : ℝ) ^ N := by
    intro D N
    let M := max D N
    obtain ⟨L_M, h64, hLM⟩ := hdiag M
    refine ⟨max L_M 1, le_trans h64 (le_max_left _ _), fun L hL ξ hξ hdist => ?_⟩
    have hL_M : L_M ≤ L := le_trans (le_max_left _ _) hL
    have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
    have hdist_M : circDist L ξ < L ^ M := lt_of_lt_of_le hdist (Nat.pow_le_pow_right hL1 (le_max_left D N))
    have havg := (hLM L hL_M).2 ξ hξ hdist_M
    have hpow_le : (L : ℝ) ^ N ≤ (L : ℝ) ^ M := pow_le_pow_right₀ (by exact_mod_cast hL1) (le_max_right D N)
    exact havg.trans (one_div_le_one_div_of_le (by positivity) hpow_le)
  have hsuper := swap3Avg_poly_band_closes_super_A_cellTV_and_w1 hdiag
  obtain ⟨L_9, _, hL9⟩ := hDN 8 9
  rcases poly_band_closes_of_swap3Avg_inv_nine (by norm_num) (max L_9 1) (fun L hL ξ hξ hdist =>
    hL9 L (le_trans (le_max_left _ _) hL) ξ hξ hdist) with ⟨_, _, _, _, hspitz⟩
  exact ⟨hDN, hsuper, hspitz⟩

end CollatzAnalytic.DiffusiveGamblersRuinBridge1Core

-- APAF Bioinformatics | DiffusiveGamblersRuinBridge1Core.lean | Approved | 2026-12-13
