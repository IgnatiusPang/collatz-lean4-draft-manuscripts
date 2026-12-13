/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase
import CollatzAnalytic.DiffusiveGamblersRuinBridge1Core

/-!
# Dual-Clock Contraction & Almost-Linear `L / (log L)^2` `{2, 3}`-Free Bridge 1 (`Track 42A` Part 2)

Upgrades Campaign 41's two-endpoint `√L / log L` full-residue assumption
(`SubSqrtPolyBandCorridorDepth`) by nearly a full factor of `√L` to an almost-linear
`L / (log L)^2` `{2, 3}`-free single-point assumption (`AlmostLinearPolyBandThreeFreeFloor`):

1. **`dual_clock_single_point_block_contraction`:**
   Uses trichotomy between `2 * v₃(s₀) < 3 * B` (`cramer_left_tail_chernoff_from_ra`,
   `(91/100)^B ≤ 47/48`) and `3 * B ≤ 2 * v₃(s₀)` (`cramer_one_sided_lower_escape_one_48th`,
   `≤ 47/48`) to prove unconditional block contraction `1 - 1 / 4860000` over `B + 3` slices
   (`B = 32 * T^2 + 1`) from ONLY a single-point `{2, 3}`-free depth bound at `(r, a)`.
2. **`dual_clock_multi_block_contraction_pow`:**
   Iterates across `k` blocks on `[L/12, L/6)`.
3. **`AlmostLinearPolyBandThreeFreeFloor` & `almost_linear_three_free_floor_closes_superpoly_bridge1`:**
   Closes `swap3Avg = O_D(L^(-N))` (`∀ D, N`), `cellTV (a_poly L) = O(L^(-A))` and
   `w1Dist = O(L^(-A))` (`∀ A`), and Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` sparsity.
-/

namespace CollatzAnalytic.DualClockAlmostLinearBridge1Core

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
open CollatzAnalytic.DiffusiveGamblersRuinBridge1Core
open CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase

/-! ## 1. Dual-Clock Single-Point Block Contraction (`1 - 1 / 4860000`) -/

private lemma dual_clock_tail_zero_le_47_48 {L r a B T : ℕ} (hB : B = 32 * T ^ 2 + 1)
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hRB : r + B + 3 ≤ L / 6) (ha : a ≤ 3 * r)
    (hfloor : IsStubbornState L ξ r a →
      (2 : ℤ) ^ (L - 3 * r) ≤
        160 * (2 : ℤ) ^ T * (3 : ℤ) ^ ((3 * B + 1) / 2) *
          |threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))|) :
    tailPathSum L ξ (B + 3) r a
      (fun ω => if greedyNSCount L ξ (B + 3) r a ω = 0 then (1 : ℝ) else 0) ≤ 47 / 48 := by
  by_cases hst : IsStubbornState L ξ r a
  · let s₀ := srem (L - 3 * r) (proj3Residue L ξ r a)
    let v := padicValNat 3 s₀.natAbs
    have hs0_ne : s₀ ≠ 0 := srem_proj3Residue_ne_zero_of_circDist_lt (by omega) ξ hξ
      (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (by omega : L / 2 ≤ L - 3 * r)))
    by_cases hv : 2 * v < 3 * B
    · have hpt : ∀ ω : Fin (B + 3) → Fin 4,
          (if greedyNSCount L ξ (B + 3) r a ω = 0 then (1 : ℝ) else 0) ≤
            (if 2 * (pathA a (fun i : Fin B => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩) B - a) < 3 * B
              then 1 else 0) := fun ω => by
        split_ifs with hg0 hlt
        · exact le_rfl
        · exfalso
          let ω' : Fin B → Fin 4 := fun i => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩
          have hall : ∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r + t) (pathA a ω' t) := fun t ht => by
            rw [pathA_take_eq B t a ω ht]
            exact greedyNSCount_eq_zero_implies_all_stubborn L ξ B r a ω hg0 t ht
          have hvcap : ∑ i : Fin B, (ω' i).1 ≤ padicValNat 3 s₀.natAbs :=
            (stubborn_b_step_one_sided_lower_strip_and_v3_cap (T := T) ξ hξ hdist
              (by omega : r + B ≤ L / 6) ω' hall).1
          have hsub : pathA a ω' B - a = ∑ i : Fin B, (ω' i).1 := by
            rw [cbm_pathA_sub_eq_sum B a ω', Nat.add_sub_cancel_left]
          have hv_lt : 2 * padicValNat 3 s₀.natAbs < 3 * B := hv
          have hlt' : ¬ (2 * (pathA a ω' B - a) < 3 * B) := hlt
          omega
        · exact zero_le_one
        · exact le_rfl
      have h1 := tailPathSum_le_of_le L ξ (B + 3) r a _ _ hpt
      have h2 := tailPathSum_prefix_drop3 L ξ B r a
        (fun ω' => if 2 * (pathA a ω' B - a) < 3 * B then (1 : ℝ) else 0)
        (fun ω' => by split_ifs <;> norm_num) ha
      have h3 := cramer_left_tail_chernoff_from_ra L B r a ξ
      have hB1 : 1 ≤ B := by omega
      have h91 : (91 / 100 : ℝ) ^ B ≤ 47 / 48 := by
        have hp1 : (91 / 100 : ℝ) ^ B ≤ (91 / 100 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hB1
        linarith only [hp1]
      exact h1.trans (h2.trans (h3.trans h91))
    · have hv_ge : (3 * B + 1) / 2 ≤ v := by omega
      have htf := threeFreePart_spec hs0_ne
      have habs_s0 : (3 : ℤ) ^ v * |threeFreePart s₀| = |s₀| := by
        have h := congrArg abs htf.1
        rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ v)] at h
      have hpow3_le : (3 : ℤ) ^ ((3 * B + 1) / 2) ≤ (3 : ℤ) ^ v :=
        by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hv_ge
      have hdep0 : (2 : ℤ) ^ (L - 3 * r) ≤ 160 * (2 : ℤ) ^ T * |s₀| := by
        have hfl := hfloor hst
        change (2 : ℤ) ^ (L - 3 * r) ≤ 160 * (2 : ℤ) ^ T * (3 : ℤ) ^ ((3 * B + 1) / 2) * |threeFreePart s₀| at hfl
        have hmul : (3 : ℤ) ^ ((3 * B + 1) / 2) * |threeFreePart s₀| ≤ (3 : ℤ) ^ v * |threeFreePart s₀| :=
          mul_le_mul_of_nonneg_right hpow3_le (abs_nonneg _)
        calc (2 : ℤ) ^ (L - 3 * r) ≤ (160 * (2 : ℤ) ^ T) * ((3 : ℤ) ^ ((3 * B + 1) / 2) * |threeFreePart s₀|) := by
              linarith only [hfl]
          _ ≤ (160 * (2 : ℤ) ^ T) * ((3 : ℤ) ^ v * |threeFreePart s₀|) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = 160 * (2 : ℤ) ^ T * |s₀| := by rw [habs_s0]
      have hpt : ∀ ω : Fin (B + 3) → Fin 4,
          (if greedyNSCount L ξ (B + 3) r a ω = 0 then (1 : ℝ) else 0) ≤
            (if -((T : ℝ)) ≤ cramerCenteredWalk B
                (fun i : Fin B => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩) then 1 else 0) := fun ω => by
        split_ifs with hg0 hwalk
        · exact le_rfl
        · exfalso
          let ω' : Fin B → Fin 4 := fun i => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩
          have hall : ∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r + t) (pathA a ω' t) := fun t ht => by
            rw [pathA_take_eq B t a ω ht]
            exact greedyNSCount_eq_zero_implies_all_stubborn L ξ B r a ω hg0 t ht
          have hstrip := (stubborn_b_step_one_sided_lower_strip_and_v3_cap ξ hξ hdist
            (by omega : r + B ≤ L / 6) ω' hall).2 hdep0
          exact hwalk hstrip
        · exact zero_le_one
        · exact le_rfl
      have h1 := tailPathSum_le_of_le L ξ (B + 3) r a _ _ hpt
      have h2 := tailPathSum_prefix_drop3 L ξ B r a
        (fun ω' => if -((T : ℝ)) ≤ cramerCenteredWalk B ω' then (1 : ℝ) else 0)
        (fun ω' => by split_ifs <;> norm_num) ha
      have h3 := tailPathSum_le_cramerPathProb L ξ B r a
        (fun ω' => if -((T : ℝ)) ≤ cramerCenteredWalk B ω' then (1 : ℝ) else 0)
        (fun ω' => by split_ifs <;> norm_num)
      have h4 := dgr_sum_filter_ite (cramerPathProb B) (fun ω' : Fin B → Fin 4 => -((T : ℝ)) ≤ cramerCenteredWalk B ω')
      have h5 : ∑ ω' ∈ Finset.univ.filter (fun ω' : Fin B → Fin 4 => -((T : ℝ)) ≤ cramerCenteredWalk B ω'),
          cramerPathProb B ω' ≤ 47 / 48 := by
        subst hB; exact cramer_one_sided_lower_escape_one_48th T
      exact h1.trans (h2.trans (h3.trans (h4.trans_le h5)))
  · have hzero : ∀ ω : Fin (B + 3) → Fin 4,
        (if greedyNSCount L ξ (B + 3) r a ω = 0 then (1 : ℝ) else 0) ≤ 0 := fun ω => by
      have hg_pos : 1 ≤ greedyNSCount L ξ (B + 3) r a ω := by
        unfold greedyNSCount
        simp only [hst, not_false_eq_true, ↓reduceIte]
        omega
      have hne : greedyNSCount L ξ (B + 3) r a ω ≠ 0 := by omega
      simp [hne]
    have h1 := tailPathSum_le_of_le L ξ (B + 3) r a _ _ hzero
    have hz_eq : tailPathSum L ξ (B + 3) r a (fun _ => (0 : ℝ)) = 0 := by
      simpa using tailPathSum_const_mul L ξ 0 (B + 3) r a (fun _ => 1)
    rw [hz_eq] at h1
    linarith only [h1]

private lemma dual_clock_block_aux {L r a B T : ℕ} (hB : B = 32 * T ^ 2 + 1)
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hRB : r + B + 3 ≤ L / 6) (ha : a ≤ 3 * r)
    (hfloor : IsStubbornState L ξ r a →
      (2 : ℤ) ^ (L - 3 * r) ≤
        160 * (2 : ℤ) ^ T * (3 : ℤ) ^ ((3 * B + 1) / 2) *
          |threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))|) :
    tailPathSum L ξ (B + 3) r a (fun _ => 1) ≤ 1 - 1 / 4860000 := by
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
  have htail2 := dual_clock_tail_zero_le_47_48 hB ξ hξ hdist hRB ha hfloor
  linarith only [h1, hsm_mul, htail2]

/-- **Dual-Clock Single-Point Block Contraction (`Track 42A`):**
A single-point `{2, 3}`-free floor at block start `(r, a)` forces unconditional block contraction
`tailPathSum L ξ (32 * T ^ 2 + 1 + 3) r a (fun _ => 1) ≤ 1 - 1 / 4860000`. -/
theorem dual_clock_single_point_block_contraction {L r a T : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hRB : r + (32 * T ^ 2 + 1) + 3 ≤ L / 6) (ha : a ≤ 3 * r)
    (hfloor : IsStubbornState L ξ r a →
      (2 : ℤ) ^ (L - 3 * r) ≤
        160 * (2 : ℤ) ^ T * (3 : ℤ) ^ ((3 * (32 * T ^ 2 + 1) + 1) / 2) *
          |threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))|) :
    tailPathSum L ξ (32 * T ^ 2 + 1 + 3) r a (fun _ => 1) ≤ 1 - 1 / 4860000 :=
  dual_clock_block_aux rfl ξ hξ hdist hRB ha hfloor

/-- **Multi-Block Dual-Clock Exponential Decay (`Track 42A`):** -/
theorem dual_clock_multi_block_contraction_pow {L T : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hfloor : ∀ r' a' : ℕ, L / 12 ≤ r' → r' < L / 6 → a' ≤ 3 * r' →
      Nat.log 3 (circDist L ξ) < a' → IsStubbornState L ξ r' a' →
      (2 : ℤ) ^ (L - 3 * r') ≤
        160 * (2 : ℤ) ^ T * (3 : ℤ) ^ ((3 * (32 * T ^ 2 + 1) + 1) / 2) *
          |threeFreePart (srem (L - 3 * r') (proj3Residue L ξ r' a'))|) :
    ∀ (k r a : ℕ), L / 12 ≤ r → r + k * (32 * T ^ 2 + 1 + 3) ≤ L / 6 → a ≤ 3 * r →
      Nat.log 3 (circDist L ξ) < a →
      tailPathSum L ξ (k * (32 * T ^ 2 + 1 + 3)) r a (fun _ => 1) ≤ (1 - 1 / 4860000 : ℝ) ^ k
  | 0, r, a, _, _, _, _ => by rw [Nat.zero_mul]; simp [tailPathSum]
  | k + 1, r, a, hr_lo, hr_hi, ha, hlog_lt => by
      let blk := 32 * T ^ 2 + 1 + 3
      rw [show (k + 1) * blk = blk + k * blk by ring, tailPathSum_split]
      have hmul_expand : (k + 1) * blk = blk + k * blk := by ring
      have hrec : ∀ ω₁ : Fin blk → Fin 4,
          tailPathSum L ξ (k * blk) (r + blk) (pathA a ω₁ blk) (fun _ => 1) ≤
            (1 - 1 / 4860000 : ℝ) ^ k := fun ω₁ => by
        have hpa_ge : a ≤ pathA a ω₁ blk := by
          have := pathA_mono a ω₁ (Nat.zero_le blk) le_rfl
          have h0 : pathA a ω₁ 0 = a := by dsimp [blk]; rfl
          linarith only [this, h0]
        have hpa_le : pathA a ω₁ blk ≤ 3 * (r + blk) := by
          have := pathA_le_add_three_mul a ω₁ blk le_rfl; omega
        have hr_next : (r + blk) + k * blk ≤ L / 6 := by
          dsimp [blk] at hr_hi ⊢; linarith only [hr_hi, hmul_expand]
        exact dual_clock_multi_block_contraction_pow ξ hξ hdist hfloor k (r + blk) (pathA a ω₁ blk)
          (by omega) hr_next hpa_le (lt_of_lt_of_le hlog_lt hpa_ge)
      have h1 := tailPathSum_le_of_le L ξ blk r a _ _ hrec
      rw [show (fun _ : Fin blk → Fin 4 => (1 - 1 / 4860000 : ℝ) ^ k) =
          (fun _ => (1 - 1 / 4860000 : ℝ) ^ k * 1) from funext fun _ => by simp,
        tailPathSum_const_mul] at h1
      have hrb_le : r + (32 * T ^ 2 + 1) + 3 ≤ L / 6 := by
        have h1blk : blk ≤ (k + 1) * blk := Nat.le_mul_of_pos_left blk (Nat.succ_pos k)
        dsimp [blk] at hr_hi h1blk ⊢; linarith only [hr_hi, h1blk]
      have hblk := dual_clock_single_point_block_contraction (T := T) ξ hξ hdist
        hrb_le ha (hfloor r a hr_lo (by omega) ha hlog_lt)
      have hpow_nn : 0 ≤ (1 - 1 / 4860000 : ℝ) ^ k := by positivity
      calc tailPathSum L ξ blk r a (fun ω₁ =>
              tailPathSum L ξ (k * blk) (r + blk) (pathA a ω₁ blk) (fun _ => 1))
          ≤ (1 - 1 / 4860000 : ℝ) ^ k * tailPathSum L ξ blk r a (fun _ => 1) := h1
        _ ≤ (1 - 1 / 4860000 : ℝ) ^ k * (1 - 1 / 4860000 : ℝ) :=
            mul_le_mul_of_nonneg_left hblk hpow_nn
        _ = (1 - 1 / 4860000 : ℝ) ^ (k + 1) := (pow_succ (1 - 1 / 4860000 : ℝ) k).symm

/-! ## 2. Almost-Linear `L / (log L)^2` `{2, 3}`-Free Floor & Bridge 1 Closure -/

/-- Dual-clock diffusive depth scale `T_dual(L) = ⌊√L / (10 * (log₂ L + 1))⌋`. -/
def T_dual (L : ℕ) : ℕ :=
  Nat.sqrt L / (10 * (Nat.log 2 L + 1))

/-- Dual-clock block odd-step count `B_dual(L) = 32 * T_dual(L)^2 + 1`. -/
def B_dual (L : ℕ) : ℕ :=
  32 * (T_dual L) ^ 2 + 1

/-- **Almost-Linear `L / (log L)^2` `{2, 3}`-Free Floor Hypothesis (`Track 42A`):**
For every polynomial degree `D : ℕ`, once `L` is sufficiently large, every non-zero-`q`
stubborn state on `r ∈ [L/12, L/6)` at mode `0 < circDist L ξ < L^D` satisfies
`2^(L - 3r) ≤ 160 * 2^(T_dual L) * 3^((3 * B_dual L + 1)/2) * |threeFreePart s|`
(`O(L / (log L)^2)` bits below `2^M`). -/
def AlmostLinearPolyBandThreeFreeFloor : Prop :=
  ∀ D : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D →
    ∀ r : ℕ, L / 12 ≤ r → r < L / 6 → ∀ a : ℕ, a ≤ 3 * r →
      IsStubbornState L ξ r a → ¬ isZeroQStubborn L ξ r a →
      (2 : ℤ) ^ (L - 3 * r) ≤
        160 * (2 : ℤ) ^ (T_dual L) * (3 : ℤ) ^ ((3 * B_dual L + 1) / 2) *
          |threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))|

private lemma dca_hk_ge {L N : ℕ} (hM4 : (Nat.log 2 L + 1) ^ 4 ≤ L)
    (h64 : 64 ≤ L) (hM_log : 91 * 4860000 * (N + 4) + 100 ≤ Nat.log 2 L + 1) :
    4860000 * ((N + 4) * (Nat.log 2 L + 1)) ≤ (L / 6 - L / 12) / (32 * (T_dual L) ^ 2 + 1 + 3) := by
  let M := Nat.log 2 L + 1
  let T := T_dual L
  let blk := 32 * T ^ 2 + 1 + 3
  let r₁ := L / 12
  let R := L / 6
  have hTM : T * (10 * M) ≤ Nat.sqrt L := Nat.div_mul_le_self _ _
  have hT2 : 100 * T ^ 2 * M ^ 2 ≤ L := by
    calc 100 * T ^ 2 * M ^ 2 = (T * (10 * M)) ^ 2 := by ring
      _ ≤ (Nat.sqrt L) ^ 2 := Nat.pow_le_pow_left hTM 2
      _ ≤ L := by rw [sq]; exact Nat.sqrt_le L
  have hM2 : 4 ≤ M := by change 4 ≤ Nat.log 2 L + 1; omega
  have hM2_L : 4 * M ^ 2 ≤ L := by
    have h4 : 4 ≤ M ^ 2 := by nlinarith only [hM2]
    calc 4 * M ^ 2 ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_right _ h4
      _ = M ^ 4 := by ring
      _ ≤ L := hM4
  have hblk_7L : blk * M ^ 2 ≤ 7 * L := by
    dsimp [blk]
    nlinarith only [hT2, hM2_L]
  have hdiv_lhs : 4860000 * ((N + 4) * M) * blk ≤ R - r₁ := by
    have h1 : 4860000 * ((N + 4) * M) * (blk * M ^ 2) ≤ (R - r₁) * M ^ 2 := by
      have hM_mul : 91 * 4860000 * (N + 4) ≤ M := by omega
      have hL13 : L ≤ 13 * (R - r₁) := by dsimp [R, r₁]; omega
      calc 4860000 * ((N + 4) * M) * (blk * M ^ 2)
          ≤ 4860000 * ((N + 4) * M) * (7 * L) := Nat.mul_le_mul_left _ hblk_7L
        _ ≤ 4860000 * ((N + 4) * M) * (91 * (R - r₁)) := by
            exact Nat.mul_le_mul_left _ (by omega)
        _ = (91 * 4860000 * (N + 4)) * M * (R - r₁) := by ring
        _ ≤ M * M * (R - r₁) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM_mul)
        _ = (R - r₁) * M ^ 2 := by ring
    have hM2_pos : 0 < M ^ 2 := by positivity
    exact Nat.le_of_mul_le_mul_right (by linarith only [h1]) hM2_pos
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hdiv_lhs

private lemma dca_exists_poly_dp (hfloor : AlmostLinearPolyBandThreeFreeFloor) :
    ∀ D N : ℕ, ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      L ^ N ≤ 2 ^ L ∧
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D →
        tiltedTransferDP L ξ ≤ 1 / (L : ℝ) ^ (N + 3) := by
  intro D N
  obtain ⟨L_d, hLd⟩ := hfloor D
  let C_m := 91 * 4860000 * (N + 4) + 100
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
  let T := T_dual L
  let blk := 32 * T ^ 2 + 1 + 3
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
  have hM_log : 91 * 4860000 * (N + 4) + 100 ≤ Nat.log 2 L + 1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right 60 _)) hk_log
  have hM_D : 100 * D + 200 ≤ Nat.log 2 L + 1 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right 60 _)) hk_log
  have hfloor_ok : ∀ r' a' : ℕ, L / 12 ≤ r' → r' < L / 6 → a' ≤ 3 * r' →
      Nat.log 3 (circDist L ξ) < a' → IsStubbornState L ξ r' a' →
      (2 : ℤ) ^ (L - 3 * r') ≤
        160 * (2 : ℤ) ^ T * (3 : ℤ) ^ ((3 * (32 * T ^ 2 + 1) + 1) / 2) *
          |threeFreePart (srem (L - 3 * r') (proj3Residue L ξ r' a'))| := by
    intro r' a' hr'1 hr'2 ha' hlog' hst'
    have hM_ge : L / 2 ≤ L - 3 * r' := by omega
    have hs_ne := srem_proj3Residue_ne_zero_of_circDist_lt (a := a') (by omega : 3 * r' ≤ L) ξ hξ
      (lt_of_lt_of_le hdist_half (Nat.pow_le_pow_right (by decide) hM_ge))
    have hnz := dgr_q0_elim_of_log_lt (by omega) ξ hs_ne hst' hlog'
    exact hLd L hLdL ξ hξ hdist r' hr'1 hr'2 a' ha' hst' hnz
  have hsplit_pt : ∀ ω₁ : Fin r₁ → Fin 4,
      tailPathSum L ξ (R - r₁) r₁ (pathA 0 ω₁ r₁) (fun _ => 1) ≤
        (if 2 * pathA 0 ω₁ r₁ < 3 * r₁ then 1 else 0) + (1 - 1 / 4860000 : ℝ) ^ k := fun ω₁ => by
    have ha1_le : pathA 0 ω₁ r₁ ≤ 3 * r₁ := by
      have := pathA_le_add_three_mul 0 ω₁ r₁ le_rfl; omega
    by_cases hlt : 2 * pathA 0 ω₁ r₁ < 3 * r₁
    · simp only [hlt, ↓reduceIte]
      have hle1 := tailPathSum_le_one_of_le L ξ (R - r₁) r₁ (pathA 0 ω₁ r₁) ha1_le
      linarith only [hle1, show (0 : ℝ) ≤ (1 - 1 / 4860000 : ℝ) ^ k by positivity]
    · simp only [hlt, ↓reduceIte, zero_add]
      have hkblk : k * blk ≤ R - r₁ := Nat.div_mul_le_self (R - r₁) blk
      have htr := tailPathSum_truncate hkblk ξ ha1_le
      have hk_end : r₁ + k * blk ≤ L / 6 := by
        have : r₁ ≤ R := hr1_le_R
        have : R ≤ L / 6 := hR_le
        omega
      have hlog_b : Nat.log 3 (circDist L ξ) < pathA 0 ω₁ r₁ :=
        dgr_log3_lt_of_circDist_lt_pow hL64 hM_D hdist (by omega)
      have hmblk := dual_clock_multi_block_contraction_pow ξ hξ hdist_half hfloor_ok k r₁
        (pathA 0 ω₁ r₁) le_rfl hk_end ha1_le hlog_b
      exact htr.trans hmblk
  have hsum_R : tailPathSum L ξ R 0 0 (fun _ => 1) ≤
      (91 / 100 : ℝ) ^ r₁ + (1 - 1 / 4860000 : ℝ) ^ k := by
    rw [hsplit_R]
    have h1 := tailPathSum_le_of_le L ξ r₁ 0 0 _ _ hsplit_pt
    rw [tailPathSum_add] at h1
    have htail_eq : tailPathSum L ξ r₁ 0 0 (fun _ => (1 - 1 / 4860000 : ℝ) ^ k) =
        (1 - 1 / 4860000 : ℝ) ^ k * tailPathSum L ξ r₁ 0 0 (fun _ => 1) := by
      simpa [mul_one] using tailPathSum_const_mul L ξ ((1 - 1 / 4860000 : ℝ) ^ k) r₁ 0 0 (fun _ => 1)
    rw [htail_eq] at h1
    have hr1_one : tailPathSum L ξ r₁ 0 0 (fun _ => 1) ≤ 1 := tailPathSum_le_one_of_le L ξ r₁ 0 0 (by omega)
    have hterm2 : (1 - 1 / 4860000 : ℝ) ^ k * tailPathSum L ξ r₁ 0 0 (fun _ => 1) ≤
        (1 - 1 / 4860000 : ℝ) ^ k := (mul_le_mul_of_nonneg_left hr1_one (by positivity)).trans_eq (mul_one _)
    linarith only [h1, hterm2, cramer_left_tail_chernoff_91_100 L r₁ ξ]
  have hM4 : (Nat.log 2 L + 1) ^ 4 ≤ L := by
    have hLne : L ≠ 0 := by omega
    exact (dgr_log_cube_le_pow2 (Nat.log 2 L) (by omega)).trans (Nat.pow_log_le_self 2 hLne)
  have hk_ge_MN : 4860000 * ((N + 4) * (Nat.log 2 L + 1)) ≤ k :=
    dca_hk_ge hM4 hL64 hM_log
  have hLN4_le_2 : (L : ℝ) ^ (N + 4) ≤ (2 : ℝ) ^ ((N + 4) * (Nat.log 2 L + 1)) := by
    have hLlt : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 L + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) L).le
    rw [mul_comm (N + 4), pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hLlt (N + 4)
  have hk_term : (1 - 1 / 4860000 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ ((N + 4) * (Nat.log 2 L + 1)) := by
    have hbase : (1 - 1 / 4860000 : ℝ) ^ 4860000 ≤ 1 / 2 := by
      have h1 : (1 - 1 / 4860000 : ℝ) ≤ Real.exp (-(1 / 4860000 : ℝ)) := by
        linarith only [Real.add_one_le_exp (-(1 / 4860000 : ℝ))]
      have hpow := pow_le_pow_left₀ (by norm_num) h1 4860000
      rw [← Real.exp_nat_mul] at hpow
      have harg : ((4860000 : ℕ) : ℝ) * -(1 / 4860000 : ℝ) = -1 := by norm_num
      rw [harg, Real.exp_neg] at hpow
      exact hpow.trans ((inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith only [Real.exp_one_gt_d9])).trans (by norm_num))
    calc (1 - 1 / 4860000 : ℝ) ^ k ≤ (1 - 1 / 4860000 : ℝ) ^ (4860000 * ((N + 4) * (Nat.log 2 L + 1))) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge_MN
      _ = ((1 - 1 / 4860000 : ℝ) ^ 4860000) ^ ((N + 4) * (Nat.log 2 L + 1)) := by rw [pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ ((N + 4) * (Nat.log 2 L + 1)) := pow_le_pow_left₀ (by positivity) hbase _
      _ = 1 / (2 : ℝ) ^ ((N + 4) * (Nat.log 2 L + 1)) := one_div_pow (2 : ℝ) _
  have hk_term' : (1 - 1 / 4860000 : ℝ) ^ k ≤ 1 / (L : ℝ) ^ (N + 4) :=
    hk_term.trans (one_div_le_one_div_of_le (by positivity) hLN4_le_2)
  have hr1_term : (91 / 100 : ℝ) ^ r₁ ≤ 1 / (L : ℝ) ^ (N + 4) := by
    have hpow91 : (91 / 100 : ℝ) ^ 8 ≤ 1 / 2 := by norm_num
    have h8_le_r1 : 8 * ((N + 4) * (Nat.log 2 L + 1)) ≤ r₁ := by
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
  have hsum_L : (1 : ℝ) / (L : ℝ) ^ (N + 4) + 1 / (L : ℝ) ^ (N + 4) ≤ 1 / (L : ℝ) ^ (N + 3) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (L : ℝ) ^ (N + 4) = (L : ℝ) ^ (N + 3) * (L : ℝ) := by rw [pow_succ]
    rw [hpow]; nlinarith only [h2_le_L, show (0 : ℝ) ≤ (L : ℝ) ^ (N + 3) by positivity]
  linarith only [hdp_le, hsum_R, hr1_term, hk_term', hsum_L]

/-- **Almost-Linear `L / (log L)^2` `{2, 3}`-Free Bridge 1 Closure (`Track 42A`):**
From `AlmostLinearPolyBandThreeFreeFloor`, unconditionally derives:
1. `swap3Avg L ξ ≤ 1 / L^N` for ALL polynomial degrees `D, N : ℕ`;
2. Arbitrary-degree `O(L^(-A))` decay (`∀ A : ℕ`) for BOTH `cellTV (a_poly L)` and `w1Dist`;
3. Unconditional-form Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` shell sparsity. -/
theorem almost_linear_three_free_floor_closes_superpoly_bridge1
    (hfloor : AlmostLinearPolyBandThreeFreeFloor) :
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
    obtain ⟨L₀, h64, hdp⟩ := dca_exists_poly_dp hfloor N N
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

end CollatzAnalytic.DualClockAlmostLinearBridge1Core

-- APAF Bioinformatics | DualClockAlmostLinearBridge1Core.lean | Approved | 2026-12-13
