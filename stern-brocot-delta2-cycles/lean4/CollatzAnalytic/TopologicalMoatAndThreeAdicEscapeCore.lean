/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore

/-!
# `DE-0106` Topological Moat, Unconditional `3`-Adic Escape Contraction, & Deep-Mass Bridge 1 (`Track 38A`)

Addresses `DE-0106` (asymptotic falsification of constant-`K₀` pointwise `corridorQ` budgets on
`ξ = 1`) by replacing pointwise `corridorQ` tracking with an unconditional `4`-state topological
moat and pure `3`-adic valuation Markov escape contraction:

1. **`next_slice_four_state_topological_moat`:** Whenever `s := srem (L - 3 * r) (proj3Residue L ξ r a)`
   has `s ≠ 0`, `3 ∤ s`, and `160 * |s| ≤ 2 ^ (L - 3 * r)` (`3 * (r + 1) ≤ L`), all four states
   `a + 1..4` on slice `r + 1` escape `1 / 160` and fail `IsStubbornState L ξ (r + 1)`.
2. **`tiltedKStepRowSum` & `binomial_tail_markov_two_fifths`:** Recursive `k`-step Cramér row sum
   and `3`-step Binomial survival tail `binomTailBad (W + 1) gap ≤ 3 / 5` (`≥ 2 / 5` escape).
3. **`three_adic_valuation_moat_escape_contraction`:** Unconditional `1 - 1 / 253125` contraction
   over `W + 4` slices for every non-stubborn or `s_r(a) ≠ 0, v₃(s_r(a)) ≤ W` state (`m_s`-free).
4. **`moat_escape_closes_poly_and_deep_mass_closes_threshold_a`:** Closes polynomial Bridge 1
   from `PostBurnInSubLogThreeAdicValPinch` and **Sub-Main Threshold A** from
   `FractionalDeepThreeAdicMassBudget`.
-/

namespace CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.Swap3DualValuationTrigBound CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore

private instance instNeZeroTwoPowTMoat (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Exact `4`-State Next-Slice Topological Moat (`s ≠ 0`, `3 ∤ s`) -/

private lemma tmoat_eq_of_dvd_mul_pow2 {M k : ℕ} {t s' u : ℤ}
    (hdiv : (2 : ℤ) ^ M ∣ (3 : ℤ) ^ k * (t - s')) (ht_le : |t| ≤ |u|)
    (h160 : 160 * |u| ≤ 8 * (2 : ℤ) ^ M) (hs'_le : 2 * |s'| ≤ (2 : ℤ) ^ M) : s' = t := by
  have hdvd_nat : 2 ^ M ∣ 3 ^ k * (t - s').natAbs := by
    have hZ : ((2 ^ M : ℕ) : ℤ) ∣ (((3 ^ k * (t - s').natAbs : ℕ) : ℤ)) := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.dvd_natAbs.mpr hdiv
    exact_mod_cast hZ
  have hdvd : (2 : ℤ) ^ M ∣ t - s' := by
    have := ((by decide : Nat.Coprime 2 3).pow M k).dvd_of_dvd_mul_left hdvd_nat
    exact Int.dvd_natAbs.mp (by exact_mod_cast this)
  have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
  have hlt : |t - s'| < (2 : ℤ) ^ M := by have := abs_sub t s'; linarith
  rcases hdvd with ⟨m, hm⟩
  by_cases hm0 : m = 0
  · subst hm0; simp only [mul_zero] at hm; exact (eq_of_sub_eq_zero hm).symm
  · exfalso
    have hge : (2 : ℤ) ^ M ≤ |t - s'| := by
      rw [hm, abs_mul, abs_of_pos h2M_pos]; exact le_mul_of_one_le_right h2M_pos.le (Int.one_le_abs hm0)
    linarith

private lemma tmoat_abs_div_pow3_le {k : ℕ} {t s : ℤ} (h : (3 : ℤ) ^ k * t = s) : |t| ≤ |s| := by
  have h3 : (1 : ℤ) ≤ (3 : ℤ) ^ k := by exact_mod_cast Nat.one_le_pow k 3 (by decide)
  calc |t| = 1 * |t| := (one_mul _).symm
    _ ≤ (3 : ℤ) ^ k * |t| := mul_le_mul_of_nonneg_right h3 (abs_nonneg t)
    _ = |s| := by rw [← h, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ k)]

private lemma tmoat_srem_same_slice_quot {L r a k : ℕ} (ξ : ZMod (2 ^ L)) {t : ℤ}
    (ht_eq : (3 : ℤ) ^ k * t = srem (L - 3 * r) (proj3Residue L ξ r a))
    (hbox : 160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r)) :
    srem (L - 3 * r) (proj3Residue L ξ r (a + k)) = t := by
  let M := L - 3 * r
  let s' := srem M (proj3Residue L ξ r (a + k))
  have hdiv : (2 : ℤ) ^ M ∣ (3 : ℤ) ^ k * (t - s') := by
    rw [show (3 : ℤ) ^ k * (t - s') = srem M (proj3Residue L ξ r a) - (3 : ℤ) ^ k * s' by rw [← ht_eq]; ring]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ M)).mp ?_
    have hmul := proj3Residue_cast_mul_three_pow (r := r) (Nat.le_add_right a k) ξ
    rw [Nat.add_sub_cancel_left] at hmul
    rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, srem_cast_zmod, srem_cast_zmod, hmul, sub_self]
  have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
  exact tmoat_eq_of_dvd_mul_pow2 hdiv (tmoat_abs_div_pow3_le ht_eq) (by linarith)
    (abs_two_mul_srem_le M (proj3Residue L ξ r (a + k)))

private lemma tmoat_srem_next_slice_quot {L r a b : ℕ} (hrL1 : 3 * (r + 1) ≤ L)
    (ξ : ZMod (2 ^ L)) {t : ℤ}
    (ht_eq : (3 : ℤ) ^ b * t = srem (L - 3 * r) (proj3Residue L ξ r a))
    (hbox : 160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r)) :
    srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + b)) = t := by
  let M₁ := L - 3 * (r + 1)
  let s' := srem M₁ (proj3Residue L ξ (r + 1) (a + b))
  have hdiv : (2 : ℤ) ^ M₁ ∣ (3 : ℤ) ^ b * (t - s') := by
    rw [show (3 : ℤ) ^ b * (t - s') = srem (L - 3 * r) (proj3Residue L ξ r a) - (3 : ℤ) ^ b * s' by rw [← ht_eq]; ring]
    exact proj3Residue_step_congruence hrL1 ξ
  have h2pow : (2 : ℤ) ^ (L - 3 * r) = 8 * (2 : ℤ) ^ M₁ := by
    rw [show L - 3 * r = M₁ + 3 by dsimp [M₁]; omega, pow_add]; ring
  exact tmoat_eq_of_dvd_mul_pow2 hdiv (tmoat_abs_div_pow3_le ht_eq) (by rw [← h2pow]; exact hbox)
    (abs_two_mul_srem_le M₁ (proj3Residue L ξ (r + 1) (a + b)))

/-- **Unconditional `4`-State Next-Slice Topological Moat (`Track 38A`):**
Whenever `s := srem (L - 3 * r) (proj3Residue L ξ r a)` has `s ≠ 0`, `3 ∤ s`, and
`160 * |s| ≤ 2^(L - 3 * r)` (`3 * (r + 1) ≤ L`), all four states `a + 1, ..., a + 4` on slice `r + 1`
strictly escape `1 / 160` (`160 * |s'| > 2^(L - 3 * (r + 1))`) and fail `IsStubbornState`. -/
theorem next_slice_four_state_topological_moat {L r a : ℕ} (hrL1 : 3 * (r + 1) ≤ L)
    (ξ : ZMod (2 ^ L))
    (_hne : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0)
    (hndiv3 : (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs % 3 ≠ 0)
    (hbox : 160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      let M₁ := L - 3 * (r + 1)
      let s' := srem M₁ (proj3Residue L ξ (r + 1) (a + j))
      (2 : ℤ) ^ M₁ < 160 * |s'| ∧ ¬ IsStubbornState L ξ (r + 1) (a + j) := by
  intro j hj1 hj4 M₁ s'
  let s := srem (L - 3 * r) (proj3Residue L ξ r a)
  have h2pow : (2 : ℤ) ^ (L - 3 * r) = 8 * (2 : ℤ) ^ M₁ := by
    rw [show L - 3 * r = M₁ + 3 by dsimp [M₁]; omega, pow_add]; ring
  have hdiff_ne : s - (3 : ℤ) ^ j * s' ≠ 0 := by
    intro h0
    have hdvd3_Z : (3 : ℤ) ∣ s := ⟨(3 : ℤ) ^ (j - 1) * s', by
      calc s = (3 : ℤ) ^ j * s' := by linarith
        _ = (3 : ℤ) * ((3 : ℤ) ^ (j - 1) * s') := by
            rw [← mul_assoc, show (3 : ℤ) * (3 : ℤ) ^ (j - 1) = (3 : ℤ) ^ ((j - 1) + 1) from (pow_succ' 3 _).symm,
              Nat.sub_add_cancel hj1]⟩
    exact hndiv3 (Nat.mod_eq_zero_of_dvd (by exact_mod_cast Int.dvd_natAbs.mpr hdvd3_Z))
  rcases proj3Residue_step_congruence (b := j) hrL1 ξ with ⟨m, hm⟩
  have hm_ne : m ≠ 0 := fun h0 => hdiff_ne (by rw [hm, h0, mul_zero])
  have h2M1_pos : (0 : ℤ) < (2 : ℤ) ^ M₁ := by positivity
  have hge_2M1 : (2 : ℤ) ^ M₁ ≤ |s - (3 : ℤ) ^ j * s'| := by
    rw [hm, abs_mul, abs_of_pos h2M1_pos]; exact le_mul_of_one_le_right h2M1_pos.le (Int.one_le_abs hm_ne)
  have htri : |s - (3 : ℤ) ^ j * s'| ≤ |s| + (3 : ℤ) ^ j * |s'| := by
    calc |s - (3 : ℤ) ^ j * s'| ≤ |s| + |(3 : ℤ) ^ j * s'| := abs_sub _ _
      _ = |s| + (3 : ℤ) ^ j * |s'| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ j)]
  have h3j_le : (3 : ℤ) ^ j ≤ 81 := by
    calc (3 : ℤ) ^ j ≤ (3 : ℤ) ^ 4 := pow_le_pow_right₀ (by norm_num) hj4
      _ = 81 := by norm_num
  have hmul_81 : (3 : ℤ) ^ j * |s'| ≤ 81 * |s'| := mul_le_mul_of_nonneg_right h3j_le (abs_nonneg s')
  have hgt : (2 : ℤ) ^ M₁ < 160 * |s'| := by nlinarith
  exact ⟨hgt, fun hstub => by linarith [hstub.2.1]⟩

/-! ## 2. `k`-Step Cramér Row Sum & Markov `≥ 2 / 5` Binomial Escape Bound -/

/-- Forward-recursive `k`-step Cramér-tilted DP row sum from slice `r`, state `a`. -/
noncomputable def tiltedKStepRowSum (L : ℕ) (ξ : ZMod (2 ^ L)) : ℕ → ℕ → ℕ → ℝ
  | _, 0, _ => 1
  | r, k + 1, a =>
      ∑ a' ∈ Finset.range (3 * (r + 1) + 1),
        tiltedStepMat L ξ r a a' * tiltedKStepRowSum L ξ (r + 1) k a'

private lemma tiltedKStepRowSum_succ (L : ℕ) (ξ : ZMod (2 ^ L)) (r k a : ℕ) :
    tiltedKStepRowSum L ξ r (k + 1) a =
      ∑ a' ∈ Finset.range (3 * (r + 1) + 1),
        tiltedStepMat L ξ r a a' * tiltedKStepRowSum L ξ (r + 1) k a' := rfl

lemma tiltedKStepRowSum_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, 0 ≤ tiltedKStepRowSum L ξ r k a
  | 0, _, _ => by simp [tiltedKStepRowSum]
  | k + 1, r, a => by
      rw [tiltedKStepRowSum_succ]
      exact Finset.sum_nonneg fun a' _ =>
        mul_nonneg (tiltedStepMat_nonneg L ξ r a a') (tiltedKStepRowSum_nonneg L ξ k (r + 1) a')

lemma tiltedKStepRowSum_le_one (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, tiltedKStepRowSum L ξ r k a ≤ 1
  | 0, _, _ => by simp [tiltedKStepRowSum]
  | k + 1, r, a => by
      rw [tiltedKStepRowSum_succ]
      calc ∑ a' ∈ Finset.range (3 * (r + 1) + 1),
              tiltedStepMat L ξ r a a' * tiltedKStepRowSum L ξ (r + 1) k a'
          ≤ ∑ a' ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a' * 1 :=
            Finset.sum_le_sum fun a' _ =>
              mul_le_mul_of_nonneg_left (tiltedKStepRowSum_le_one L ξ k (r + 1) a')
                (tiltedStepMat_nonneg L ξ r a a')
        _ ≤ 1 := by simpa only [mul_one] using tiltedStepMat_row_sum_le_one L (3 * (r + 1) + 1) ξ r a

lemma tiltedSliceMass_add_kstep (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r : ℕ, tiltedSliceMass L ξ (r + k) =
      ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * tiltedKStepRowSum L ξ r k a
  | 0, r => by unfold tiltedSliceMass tiltedKStepRowSum; simp
  | k + 1, r => by
      have ih := tiltedSliceMass_add_kstep L ξ k (r + 1)
      rw [show r + (k + 1) = (r + 1) + k by omega, ih]
      have hexp : ∀ a' ∈ Finset.range (3 * (r + 1) + 1),
          tiltedDPBlock L ξ (r + 1) a' * tiltedKStepRowSum L ξ (r + 1) k a' =
            ∑ a ∈ Finset.range (3 * r + 1),
              tiltedDPBlock L ξ r a * (tiltedStepMat L ξ r a a' * tiltedKStepRowSum L ξ (r + 1) k a') :=
        fun a' _ => by
          change (∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * tiltedStepMat L ξ r a a') *
              tiltedKStepRowSum L ξ (r + 1) k a' = _
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [tiltedKStepRowSum_succ, Finset.mul_sum]

private lemma tiltedKStepRowSum_add_three_le_nonstub {L r k a : ℕ} (ξ : ZMod (2 ^ L))
    (hrL2 : 3 * (r + 2) < L) (ha : a ≤ 3 * r) (hnstub : ¬ IsStubbornState L ξ r a) :
    tiltedKStepRowSum L ξ r (k + 3) a ≤ 1 - 1 / 101250 := by
  have hle_three : tiltedKStepRowSum L ξ r (k + 3) a ≤
      ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃ := by
    rw [tiltedKStepRowSum_succ]
    simp_rw [tiltedKStepRowSum_succ]
    unfold tiltedThreeStepMat
    rw [Finset.sum_comm]
    conv_rhs => arg 2; ext a₁; rw [Finset.sum_comm]
    have hstep1 : ∀ a₁ ∈ Finset.range (3 * (r + 1) + 1),
        tiltedStepMat L ξ r a a₁ *
            ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), tiltedStepMat L ξ (r + 1) a₁ a₂ *
              ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1),
                tiltedStepMat L ξ (r + 2) a₂ a₃ * tiltedKStepRowSum L ξ (r + 3) k a₃ ≤
          ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1),
            ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1),
              tiltedStepMat L ξ r a a₁ * tiltedStepMat L ξ (r + 1) a₁ a₂ *
                tiltedStepMat L ξ (r + 2) a₂ a₃ := fun a₁ _ => by
      have hinner : ∀ a₂, ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1),
          tiltedStepMat L ξ (r + 2) a₂ a₃ * tiltedKStepRowSum L ξ (r + 3) k a₃ ≤
            ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedStepMat L ξ (r + 2) a₂ a₃ := fun a₂ =>
        Finset.sum_le_sum fun a₃ _ =>
          mul_le_of_le_one_right (tiltedStepMat_nonneg L ξ (r + 2) a₂ a₃) (tiltedKStepRowSum_le_one L ξ k (r + 3) a₃)
      calc tiltedStepMat L ξ r a a₁ * ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), tiltedStepMat L ξ (r + 1) a₁ a₂ *
            ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedStepMat L ξ (r + 2) a₂ a₃ * tiltedKStepRowSum L ξ (r + 3) k a₃
          ≤ tiltedStepMat L ξ r a a₁ * ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), tiltedStepMat L ξ (r + 1) a₁ a₂ *
              ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedStepMat L ξ (r + 2) a₂ a₃ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a₂ _ =>
              mul_le_mul_of_nonneg_left (hinner a₂) (tiltedStepMat_nonneg L ξ (r + 1) a₁ a₂))
              (tiltedStepMat_nonneg L ξ r a a₁)
        _ = ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1),
              tiltedStepMat L ξ r a a₁ * tiltedStepMat L ξ (r + 1) a₁ a₂ * tiltedStepMat L ξ (r + 2) a₂ a₃ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [← mul_assoc, Finset.mul_sum]
    exact Finset.sum_le_sum hstep1
  exact hle_three.trans (nonStubborn_three_step_cramer_contraction_universal ξ hrL2 ha hnstub)

/-- Recursive probability that `T` `3`-step Cramér blocks collect at most `gap` ones (`'1'`). -/
noncomputable def binomTailBad : ℕ → ℕ → ℝ
  | 0, _ => 1
  | T + 1, gap =>
      ∑ t : Bool × Bool × Bool,
        cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
          (if bitWeight3 t.1 t.2.1 t.2.2 ≤ gap then binomTailBad T (gap - bitWeight3 t.1 t.2.1 t.2.2) else 0)

private lemma binomTailBad_succ (T gap : ℕ) :
    binomTailBad (T + 1) gap = ∑ t : Bool × Bool × Bool,
      cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
        (if bitWeight3 t.1 t.2.1 t.2.2 ≤ gap then binomTailBad T (gap - bitWeight3 t.1 t.2.1 t.2.2) else 0) :=
  rfl

private lemma tmoat_cramer_cube_sum_one :
    ∑ t : Bool × Bool × Bool,
      cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight3]
  norm_num
  calc _ = (cramerP0 + cramerQ0) ^ 3 := by ring
    _ = 1 := by rw [cramerP0_add_cramerQ0, one_pow]

private lemma tmoat_cramer_cube_zeros_expect :
    ∑ t : Bool × Bool × Bool,
      cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
        (3 - (bitWeight3 t.1 t.2.1 t.2.2 : ℝ)) = 3 * cramerQ0 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight3]
  norm_num
  calc _ = 3 * cramerQ0 * (cramerP0 + cramerQ0) ^ 2 := by ring
    _ = 3 * cramerQ0 := by rw [cramerP0_add_cramerQ0, one_pow, mul_one]

private lemma tmoat_binomTailBad_bounds :
    ∀ T gap : ℕ, 0 ≤ binomTailBad T gap ∧ binomTailBad T gap ≤ 1
  | 0, _ => by unfold binomTailBad; exact ⟨by norm_num, le_rfl⟩
  | T + 1, gap => by
      rw [binomTailBad_succ]
      refine ⟨Finset.sum_nonneg fun t _ => mul_nonneg
        (mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _))
        (by split_ifs; exacts [(tmoat_binomTailBad_bounds T _).1, le_rfl]),
        (Finset.sum_le_sum fun t _ => mul_le_of_le_one_right
          (mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _))
          (by split_ifs; exacts [(tmoat_binomTailBad_bounds T _).2, by norm_num])).trans_eq
            tmoat_cramer_cube_sum_one⟩

private lemma tmoat_binomTailBad_markov_aux :
    ∀ T gap : ℕ, ((3 * T : ℝ) - (gap : ℝ)) * binomTailBad T gap ≤ 3 * (T : ℝ) * cramerQ0
  | 0, gap => by
      unfold binomTailBad; simp only [Nat.cast_zero, zero_sub, mul_one, mul_zero, zero_mul]
      linarith [Nat.cast_nonneg (α := ℝ) gap]
  | T + 1, gap => by
      have ih := fun g => tmoat_binomTailBad_markov_aux T g
      rw [binomTailBad_succ, Finset.mul_sum]
      calc ∑ t : Bool × Bool × Bool, (3 * ((T + 1 : ℕ) : ℝ) - (gap : ℝ)) *
              (cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
                (if bitWeight3 t.1 t.2.1 t.2.2 ≤ gap then binomTailBad T (gap - bitWeight3 t.1 t.2.1 t.2.2) else 0))
          ≤ ∑ t : Bool × Bool × Bool, cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
              ((3 - (bitWeight3 t.1 t.2.1 t.2.2 : ℝ)) + 3 * (T : ℝ) * cramerQ0) := Finset.sum_le_sum fun t _ => by
            let w := bitWeight3 t.1 t.2.1 t.2.2
            let p := cramerP0 ^ w * cramerQ0 ^ (3 - w)
            have hp_nn : 0 ≤ p := mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _)
            have hw3 : w ≤ 3 := by dsimp [w, bitWeight3]; cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> decide
            have hw3_nn : 0 ≤ 3 - (w : ℝ) := sub_nonneg.mpr (by exact_mod_cast hw3)
            by_cases hw : w ≤ gap
            · simp only [w, hw, ↓reduceIte]
              have hih := ih (gap - w); rw [Nat.cast_sub hw] at hih
              have hdecomp : 3 * ((T + 1 : ℕ) : ℝ) - (gap : ℝ) = (3 - (w : ℝ)) + ((3 * T : ℝ) - ((gap : ℝ) - (w : ℝ))) := by push_cast; ring
              have h1 : (3 - (w : ℝ)) * binomTailBad T (gap - w) ≤ 3 - (w : ℝ) := mul_le_of_le_one_right hw3_nn (tmoat_binomTailBad_bounds T _).2
              have hmul : (3 * ((T + 1 : ℕ) : ℝ) - (gap : ℝ)) * binomTailBad T (gap - w) ≤ (3 - (w : ℝ)) + 3 * (T : ℝ) * cramerQ0 := by
                rw [hdecomp, add_mul]; linarith
              calc (3 * ((T + 1 : ℕ) : ℝ) - (gap : ℝ)) * (p * binomTailBad T (gap - w))
                  = p * ((3 * ((T + 1 : ℕ) : ℝ) - (gap : ℝ)) * binomTailBad T (gap - w)) := by ring
                _ ≤ p * ((3 - (w : ℝ)) + 3 * (T : ℝ) * cramerQ0) := mul_le_mul_of_nonneg_left hmul hp_nn
            · simp only [w, hw, ↓reduceIte, mul_zero]; exact mul_nonneg hp_nn (add_nonneg hw3_nn (mul_nonneg (by positivity) cramerQ0_pos.le))
        _ = 3 * ((T + 1 : ℕ) : ℝ) * cramerQ0 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            rw [tmoat_cramer_cube_zeros_expect, tmoat_cramer_cube_sum_one]; push_cast; ring

/-- **Markov `≥ 2 / 5` Binomial Escape Bound (`Track 38A`):**
Over `W + 1` blocks, `binomTailBad (W + 1) gap ≤ 3 / 5` for every `gap ≤ W`. -/
theorem binomial_tail_markov_two_fifths (W gap : ℕ) (hgap : gap ≤ W) :
    binomTailBad (W + 1) gap ≤ 3 / 5 := by
  have hm := tmoat_binomTailBad_markov_aux (W + 1) gap
  have hden_ge : (2 * (W + 1 : ℝ) + 1) ≤ (3 * ((W + 1 : ℕ) : ℝ) - (gap : ℝ)) := by
    have : (gap : ℝ) ≤ (W : ℝ) := by exact_mod_cast hgap
    push_cast; linarith
  have hb_nn := (tmoat_binomTailBad_bounds (W + 1) gap).1
  have h1 : (2 * (W + 1 : ℝ) + 1) * binomTailBad (W + 1) gap ≤ 3 * ((W + 1 : ℕ) : ℝ) * cramerQ0 :=
    le_trans (mul_le_mul_of_nonneg_right hden_ge hb_nn) hm
  have h2 : 3 * ((W + 1 : ℕ) : ℝ) * cramerQ0 ≤ 3 * (W + 1 : ℝ) * (2 / 5) := by
    push_cast; exact mul_le_mul_of_nonneg_left cramerQ0_bounds.2.le (by positivity)
  have h3 : (2 * (W + 1 : ℝ) + 1) * binomTailBad (W + 1) gap ≤ (2 * (W + 1 : ℝ) + 1) * (3 / 5) := by
    nlinarith [hb_nn]
  exact le_of_mul_le_mul_left h3 (by positivity)

/-! ## 3. Unconditional `3`-Adic Valuation Escape Contraction (`1 - 1 / 253125`) -/

private lemma tmoat_escape_induction :
    ∀ T r a a_R : ℕ, 3 * (r + T + 2) < L → a ≤ 3 * r →
      (¬ IsStubbornState L ξ r a ∨
        (srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 ∧
         160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r) ∧
         a + padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤ a_R)) →
      tiltedKStepRowSum L ξ r (T + 3) a ≤ 1 - (1 - binomTailBad T (a_R - a)) / 101250 := by
  intro T
  induction T with
  | zero =>
      intro r a a_R hrL ha hcase
      rcases hcase with hnstub | _
      · exact (tiltedKStepRowSum_add_three_le_nonstub ξ hrL ha hnstub).trans (by unfold binomTailBad; norm_num)
      · rw [show binomTailBad 0 (a_R - a) = 1 from rfl, sub_self, zero_div, sub_zero]
        exact tiltedKStepRowSum_le_one L ξ 3 r a
  | succ T ih =>
      intro r a a_R hrL ha hcase
      rcases hcase with hnstub | ⟨hne, hbox, haR⟩
      · have hnd := tiltedKStepRowSum_add_three_le_nonstub (k := T + 1) ξ (by omega) ha hnstub
        have hbt := tmoat_binomTailBad_bounds (T + 1) (a_R - a)
        linarith
      · set M := L - 3 * r
        set M₁ := L - 3 * (r + 1)
        set s := srem M (proj3Residue L ξ r a)
        set v := padicValNat 3 s.natAbs
        set m_s := cofactor3 s.natAbs
        set a_R' := a + v
        have hcap := corridorQ_le_box_squared_and_cofactor_cap (L := L) (r := r) hne hbox
        have hmulZ : (3 : ℤ) ^ v * (m_s : ℤ) = (s.natAbs : ℤ) := by exact_mod_cast hcap.2.2.1
        let u : ℤ := if 0 ≤ s then (m_s : ℤ) else -(m_s : ℤ)
        have hu : (3 : ℤ) ^ v * u = s := by
          dsimp [u]; split_ifs with hs0
          · rw [hmulZ, Int.natAbs_of_nonneg hs0]
          · rw [mul_neg, hmulZ]; omega
        have hu_abs_ms : u.natAbs = m_s := by dsimp [u]; split_ifs <;> simp
        have hu_ne : u ≠ 0 := by have hpos : 0 < m_s := hcap.1; dsimp [u]; split_ifs <;> omega
        have hu_ndiv3 : u.natAbs % 3 ≠ 0 := by rw [hu_abs_ms]; exact hcap.2.1
        have hs_eq_R' : srem M (proj3Residue L ξ r a_R') = u := tmoat_srem_same_slice_quot ξ hu hbox
        have hbox_R' : 160 * |srem M (proj3Residue L ξ r a_R')| ≤ (2 : ℤ) ^ M := by
          have := tmoat_abs_div_pow3_le hu; rw [hs_eq_R']; linarith
        have hmoat := next_slice_four_state_topological_moat (by omega : 3 * (r + 1) ≤ L) ξ
          (by rw [hs_eq_R']; exact hu_ne) (by rw [hs_eq_R']; exact hu_ndiv3) hbox_R'
        let g : ℕ → ℝ := fun bw =>
          (if bw ≤ a_R - a then 1 - binomTailBad T ((a_R - a) - bw) else 1) / 101250
        have hg_nn : ∀ bw : ℕ, 0 ≤ 1 - g bw := fun bw => by
          dsimp [g]; split_ifs
          · have hb := tmoat_binomTailBad_bounds T ((a_R - a) - bw); linarith
          · norm_num
        have hchild : ∀ t : Bool × Bool × Bool,
            tiltedKStepRowSum L ξ (r + 1) (T + 3) (a + bitWeight3 t.1 t.2.1 t.2.2) ≤
              1 - g (bitWeight3 t.1 t.2.1 t.2.2) := fun t => by
          let bw := bitWeight3 t.1 t.2.1 t.2.2
          have hbw3 : bw ≤ 3 := by dsimp [bw, bitWeight3]; cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> decide
          have ha' : a + bw ≤ 3 * (r + 1) := by omega
          by_cases hbw_gap : bw ≤ a_R - a
          · simp only [g, bw, hbw_gap, ↓reduceIte]
            by_cases hstub' : IsStubbornState L ξ (r + 1) (a + bw)
            · have hbw_le_v : bw ≤ v := by
                by_contra hgt_v
                have hno := (hmoat (a + bw - a_R') (by omega) (by omega)).2
                rw [show a_R' + (a + bw - a_R') = a + bw by omega] at hno; exact hno hstub'
              let s₁ := srem M₁ (proj3Residue L ξ (r + 1) (a + bw))
              have hs1_eq : s₁ = (3 : ℤ) ^ (v - bw) * u :=
                tmoat_srem_next_slice_quot (by omega : 3 * (r + 1) ≤ L) ξ
                  (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hbw_le_v, hu]) hbox
              have hs1_ne : s₁ ≠ 0 := by rw [hs1_eq]; exact mul_ne_zero (by positivity) hu_ne
              have hv1_eq : padicValNat 3 s₁.natAbs = v - bw := by
                have : Fact (Nat.Prime 3) := ⟨by decide⟩
                have hsn : s₁.natAbs = 3 ^ (v - bw) * u.natAbs := by rw [hs1_eq, Int.natAbs_mul, Int.natAbs_pow]; rfl
                have hs1_ne_nat : s₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs1_ne
                have hge : v - bw ≤ padicValNat 3 s₁.natAbs := by
                  rw [Nat.padicValNat_def]
                  exact (multiplicity_dvd_iff_le hs1_ne_nat).mp ⟨u.natAbs, hsn⟩
                have hlt : ¬ (v - bw + 1 ≤ padicValNat 3 s₁.natAbs) := fun hge1 => by
                  rw [Nat.padicValNat_def] at hge1
                  rcases (multiplicity_dvd_iff_le hs1_ne_nat).mpr hge1 with ⟨q, hq⟩
                  rw [hsn, pow_succ, mul_assoc] at hq
                  have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) (v - bw)) hq
                  exact hu_ndiv3 (Nat.mod_eq_zero_of_dvd ⟨q, hmul⟩)
                omega
              have hih := ih (r + 1) (a + bw) a_R (by omega) ha' (Or.inr ⟨hs1_ne, hstub'.2.1, by rw [hv1_eq]; omega⟩)
              rwa [show a_R - (a + bw) = a_R - a - bw by omega] at hih
            · have hnd := tiltedKStepRowSum_add_three_le_nonstub (k := T) ξ (by omega) ha' hstub'
              have hb := (tmoat_binomTailBad_bounds T (a_R - a - bw)).1; linarith
          · simp only [g, bw, hbw_gap, ↓reduceIte]
            have hnstub' := (hmoat (a + bw - a_R') (by omega) (by omega)).2
            rw [show a_R' + (a + bw - a_R') = a + bw by omega] at hnstub'
            exact tiltedKStepRowSum_add_three_le_nonstub (k := T) ξ (by omega) ha' hnstub'
        have hstep_sum : tiltedKStepRowSum L ξ r ((T + 1) + 3) a =
            ∑ t : Bool × Bool × Bool,
              (if blockValid3 r a t.1 t.2.1 t.2.2 = true
                then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 *
                  tiltedKStepRowSum L ξ (r + 1) (T + 3) (a + bitWeight3 t.1 t.2.1 t.2.2)
                else 0) := by
          rw [show (T + 1) + 3 = (T + 3) + 1 by omega, tiltedKStepRowSum_succ]
          unfold tiltedStepMat
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hbw3 : bitWeight3 t.1 t.2.1 t.2.2 ≤ 3 := by
            dsimp [bitWeight3]; cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> decide
          by_cases hv : blockValid3 r a t.1 t.2.1 t.2.2 = true
          · simp only [hv, ↓reduceIte, true_and]
            rw [Finset.sum_eq_single (a + bitWeight3 t.1 t.2.1 t.2.2)]
            · simp
            · intro a' _ hne'; simp [hne'.symm]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · simp only [hv, Bool.false_eq_true, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        have hpt_cube : ∀ t : Bool × Bool × Bool,
            (if blockValid3 r a t.1 t.2.1 t.2.2 = true
              then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 *
                tiltedKStepRowSum L ξ (r + 1) (T + 3) (a + bitWeight3 t.1 t.2.1 t.2.2)
              else 0) ≤
            cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
              (1 - g (bitWeight3 t.1 t.2.1 t.2.2)) := fun t => by
          let bw := bitWeight3 t.1 t.2.1 t.2.2
          let p := cramerP0 ^ bw * cramerQ0 ^ (3 - bw)
          have hp_nn : 0 ≤ p := mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _)
          have hw_le_p : tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 ≤ p := by
            unfold tiltedBlockWeight; exact (mul_le_mul_of_nonneg_left (blockWeight_le_one L ξ r a t.1 t.2.1 t.2.2) hp_nn).trans_eq (mul_one p)
          by_cases hv : blockValid3 r a t.1 t.2.1 t.2.2 = true
          · simp only [hv, ↓reduceIte]; exact le_trans (mul_le_mul_of_nonneg_left (hchild t) (tiltedBlockWeight_nonneg _ _ _ _ _ _ _)) (mul_le_mul_of_nonneg_right hw_le_p (hg_nn bw))
          · simp only [hv, Bool.false_eq_true, ↓reduceIte]; exact mul_nonneg hp_nn (hg_nn bw)
        have hsum_id : ∑ t : Bool × Bool × Bool, cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
                (1 - g (bitWeight3 t.1 t.2.1 t.2.2)) = 1 - (1 - binomTailBad (T + 1) (a_R - a)) / 101250 := by
          have hg_id : ∀ bw : ℕ, 1 - g bw = (1 - 1 / 101250) + (if bw ≤ a_R - a then binomTailBad T ((a_R - a) - bw) else 0) / 101250 := fun bw => by dsimp [g]; split_ifs <;> ring
          simp_rw [hg_id, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, tmoat_cramer_cube_sum_one]
          have hdiv_sum : (∑ t : Bool × Bool × Bool, cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
                ((if bitWeight3 t.1 t.2.1 t.2.2 ≤ a_R - a then binomTailBad T ((a_R - a) - bitWeight3 t.1 t.2.1 t.2.2) else 0) / 101250)) = binomTailBad (T + 1) (a_R - a) / 101250 := by
            rw [binomTailBad_succ, Finset.sum_div]; exact Finset.sum_congr rfl fun t _ => by ring
          rw [hdiv_sum]; ring
        exact (hstep_sum.le).trans ((Finset.sum_le_sum fun t _ => hpt_cube t).trans_eq hsum_id)

/-- **Unconditional `3`-Adic Valuation Escape Contraction (`Track 38A`):**
Every state `(r, a)` (`a ≤ 3 * r`, `3 * (r + W + 3) < L`) that is either non-stubborn OR satisfies
`s_r(a) ≠ 0` and `padicValNat 3 (s_r(a)).natAbs ≤ W` contracts its `(W + 4)`-slice Cramér row sum
uniformly by `≤ 1 - 1 / 253125`, independently of cofactor `m_s` and `corridorQ`. -/
theorem three_adic_valuation_moat_escape_contraction {L r a W : ℕ} (ξ : ZMod (2 ^ L))
    (hrL : 3 * (r + W + 3) < L) (ha : a ≤ 3 * r)
    (hv : ¬ IsStubbornState L ξ r a ∨ (srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 ∧ padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤ W)) :
    tiltedKStepRowSum L ξ r (W + 4) a ≤ 1 - 1 / 253125 := by
  rw [show W + 4 = (W + 1) + 3 by omega]
  rcases hv with hnstub | ⟨hne, hv_le⟩
  · linarith [tmoat_escape_induction (L := L) (ξ := ξ) (W + 1) r a (a + W) (by omega) ha (Or.inl hnstub), binomial_tail_markov_two_fifths W (a + W - a) (by omega)]
  · by_cases hstub : IsStubbornState L ξ r a
    · let v := padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs
      linarith [tmoat_escape_induction (L := L) (ξ := ξ) (W + 1) r a (a + v) (by omega) ha (Or.inr ⟨hne, hstub.2.1, le_rfl⟩), binomial_tail_markov_two_fifths W (a + v - a) (by omega)]
    · linarith [tmoat_escape_induction (L := L) (ξ := ξ) (W + 1) r a (a + W) (by omega) ha (Or.inl hstub), binomial_tail_markov_two_fifths W (a + W - a) (by omega)]

/-! ## 4. Polynomial & Exponential (`Sub-Main Threshold A`) Bridge 1 Closures -/

/-- Effective sub-logarithmic `3`-adic valuation depth `W_eff_moat L = L / (133650000 * (Nat.log 2 L + 1))`. -/
def W_eff_moat (L : ℕ) : ℕ := L / (133650000 * (Nat.log 2 L + 1))

/-- **Pure-`v₃` Sub-Logarithmic Pinch (`Track 38A`):**
Requires only post-burn-in `padicValNat 3 s_r(a).natAbs ≤ W_eff_moat L` (`corridorQ`-free). -/
def PostBurnInSubLogThreeAdicValPinch : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ 8 →
      ∀ r : ℕ, r_burn L ≤ r → r ≤ L / 6 →
        ∀ a : ℕ, a ≤ 3 * r → IsStubbornState L ξ r a →
          padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤ W_eff_moat L

/-- Deep `3`-adic Cramér-tilted DP mass (`v₃ > W₀`) on slice `r`. -/
noncomputable def tiltedDeepThreeAdicMass (L : ℕ) (ξ : ZMod (2 ^ L)) (W₀ r : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range (3 * r + 1)).filter (fun a =>
    IsStubbornState L ξ r a ∧ W₀ < padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs),
    tiltedDPBlock L ξ r a

/-- Constant `K_moat ρ W₀` governing exponential `γ_tv` and frequency bandwidth `R_moat ρ W₀`. -/
noncomputable def K_moat (ρ : ℝ) (W₀ : ℕ) : ℕ :=
  Nat.ceil ((36 * ((W₀ + 4 : ℕ) : ℝ) * 506250) / ρ)

/-- Exponential frequency band `R_moat ρ W₀ L = 2 ^ (L / (4 * K_moat ρ W₀))`. -/
noncomputable def R_moat (ρ : ℝ) (W₀ L : ℕ) : ℕ := 2 ^ (L / (4 * K_moat ρ W₀))

/-- Exponential depth schedule `a_moat ρ W₀ L = L / (32 * K_moat ρ W₀)`. -/
noncomputable def a_moat (ρ : ℝ) (W₀ L : ℕ) : ℕ :=
  if L < 64 * K_moat ρ W₀ then 1 else L / (32 * K_moat ρ W₀)

/-- **Mass-Weighted Fractional Deep-`3`-Adic Budget (`DE-0102/0104/0106`-Safe):**
At least `ρ * J` blocks (`J = ⌊(L / 6) / (W₀ + 4)⌋`) place `≤ 1 / 2` of active Cramér mass onto
deep `v₃ > W₀` stubborn states, replacing the falsified pointwise `corridorQ` budget. -/
def FractionalDeepThreeAdicMassBudget (ρ : ℝ) (W₀ : ℕ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_moat ρ W₀ L →
      let B := W₀ + 4
      let J := (L / 6) / B
      ρ * (J : ℝ) ≤ (((Finset.range J).filter (fun j =>
        tiltedDeepThreeAdicMass L ξ W₀ (B * j) ≤ (1 / 2) * tiltedSliceMass L ξ (B * j))).card : ℝ)

private lemma tmoat_one_sub_inv_pow_le_half (n : ℕ) (hn : 1 ≤ n) :
    (1 - 1 / (n : ℝ)) ^ n ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by linarith only [Real.add_one_le_exp (-(1 / (n : ℝ)))]
  have hpow := pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hn) h1 n
  rw [← Real.exp_nat_mul, show (n : ℝ) * -(1 / (n : ℝ)) = -1 by field_simp [hn_pos.ne'], Real.exp_neg] at hpow
  exact hpow.trans ((inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith only [Real.exp_one_gt_d9])).trans (by norm_num))

private lemma tmoat_pow_two_ge_linear_40 : ∀ k : ℕ, 40 ≤ k → 8 * 133650000 * (k + 1) ≤ 2 ^ k
  | 0, h => by omega
  | k + 1, h => by
      rcases eq_or_lt_of_le h with h40 | hgt
      · obtain rfl : k = 39 := by omega
        norm_num
      · have ih := tmoat_pow_two_ge_linear_40 k (by omega)
        rw [pow_succ]; nlinarith

private lemma tmoat_burn_margin_bound {L D : ℕ}
    (hlin : 8 * 133650000 * D ≤ L) :
    3 * D + (L / (133650000 * D) + 4) * (11 * 253125 * D) ≤ L / 6 := by
  let W := L / (133650000 * D)
  let J := 11 * 253125 * D
  have hWJ_scaled : 8 * (6 * (W * J)) ≤ L := by
    rw [show 8 * (6 * (W * J)) = W * (133650000 * D) by dsimp [J]; ring]
    exact Nat.div_mul_le_self L _
  have hrem_scaled : 8 * (6 * (3 * D + 4 * J)) ≤ 7 * L := by
    have hc : 8 * (6 * (3 + 4 * (11 * 253125))) ≤ 7 * (8 * 133650000) := by norm_num
    rw [show 8 * (6 * (3 * D + 4 * J)) = (8 * (6 * (3 + 4 * (11 * 253125)))) * D by dsimp [J]; ring]
    nlinarith
  have h1 : 8 * ((3 * D + (W + 4) * J) * 6) ≤ 8 * L := by
    linarith [show 8 * ((3 * D + (W + 4) * J) * 6) = 8 * (6 * (W * J)) + 8 * (6 * (3 * D + 4 * J)) by ring]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr (Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 8))

private lemma tmoat_slice_mass_block_iter {L W r_start : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hv : ∀ r : ℕ, r_start ≤ r → r ≤ L / 6 → ∀ a : ℕ, a ≤ 3 * r →
      IsStubbornState L ξ r a → padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤ W) :
    ∀ J : ℕ, r_start + (W + 4) * J ≤ L / 6 →
      tiltedSliceMass L ξ (r_start + (W + 4) * J) ≤ (1 - 1 / 253125 : ℝ) ^ J := by
  intro J
  induction J with
  | zero =>
      intro _; rw [Nat.mul_zero, Nat.add_zero, pow_zero]
      exact (tiltedSliceMass_mono ξ (Nat.zero_le r_start)).trans_eq (tiltedSliceMass_zero L ξ)
  | succ J ih =>
      intro hJ
      have hJ' : r_start + (W + 4) * J + (W + 4) ≤ L / 6 := by
        rw [Nat.mul_succ] at hJ; linarith [hJ]
      have ih' := ih (by omega : r_start + (W + 4) * J ≤ L / 6)
      let r₀ := r_start + (W + 4) * J
      have hrL : 3 * (r₀ + W + 3) < L := by dsimp [r₀]; omega
      have hdist0 : circDist L ξ < 2 ^ (L - 3 * r₀) := lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (by dsimp [r₀]; omega))
      have hstep : tiltedSliceMass L ξ (r₀ + (W + 4)) ≤ (1 - 1 / 253125 : ℝ) * tiltedSliceMass L ξ r₀ := by
        rw [tiltedSliceMass_add_kstep]
        calc ∑ a ∈ Finset.range (3 * r₀ + 1), tiltedDPBlock L ξ r₀ a * tiltedKStepRowSum L ξ r₀ (W + 4) a
            ≤ ∑ a ∈ Finset.range (3 * r₀ + 1), tiltedDPBlock L ξ r₀ a * (1 - 1 / 253125 : ℝ) := Finset.sum_le_sum fun a ha => by
              refine mul_le_mul_of_nonneg_left (three_adic_valuation_moat_escape_contraction ξ hrL (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) ?_) (tiltedDPBlock_nonneg _ _ _ _)
              by_cases hstub : IsStubbornState L ξ r₀ a
              · exact Or.inr ⟨srem_proj3Residue_ne_zero_of_circDist_lt (by dsimp [r₀]; omega) ξ hξ hdist0, hv r₀ (by dsimp [r₀]; omega) (by dsimp [r₀]; omega) a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hstub⟩
              · exact Or.inl hstub
          _ = (1 - 1 / 253125 : ℝ) * tiltedSliceMass L ξ r₀ := by rw [← Finset.sum_mul, mul_comm]; rfl
      rw [show r_start + (W + 4) * (J + 1) = r₀ + (W + 4) by dsimp [r₀]; ring, pow_succ']
      exact hstep.trans (mul_le_mul_of_nonneg_left ih' (by norm_num))

private lemma tmoat_deep_mass_fractional_iter {L W₀ : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2)) :
    ∀ J : ℕ, (W₀ + 4) * J ≤ L / 6 →
      tiltedSliceMass L ξ ((W₀ + 4) * J) ≤
        (1 - 1 / 506250 : ℝ) ^ ((Finset.range J).filter (fun j =>
          tiltedDeepThreeAdicMass L ξ W₀ ((W₀ + 4) * j) ≤ (1 / 2) * tiltedSliceMass L ξ ((W₀ + 4) * j))).card := by
  intro J
  induction J with
  | zero => intro _; rw [Nat.mul_zero, tiltedSliceMass_zero]; simp
  | succ J ih =>
      intro hJ
      let B := W₀ + 4; have hJ' : B * J + B ≤ L / 6 := by rw [Nat.mul_succ] at hJ; exact hJ
      have ih' := ih (by omega : B * J ≤ L / 6)
      let G : ℕ → Prop := fun j => tiltedDeepThreeAdicMass L ξ W₀ (B * j) ≤ (1 / 2) * tiltedSliceMass L ξ (B * j)
      have hcard_split : ((Finset.range (J + 1)).filter G).card = ((Finset.range J).filter G).card + (if G J then 1 else 0) := by
        rw [Finset.range_add_one, Finset.filter_insert]; split_ifs with hg <;> simp [Finset.mem_range]
      change tiltedSliceMass L ξ (B * (J + 1)) ≤ (1 - 1 / 506250 : ℝ) ^ ((Finset.range (J + 1)).filter G).card
      rw [hcard_split]
      by_cases hgood : G J
      · simp only [hgood, ↓reduceIte]
        let r₀ := B * J; let S := Finset.range (3 * r₀ + 1)
        let P : ℕ → Prop := fun a => IsStubbornState L ξ r₀ a ∧ W₀ < padicValNat 3 (srem (L - 3 * r₀) (proj3Residue L ξ r₀ a)).natAbs
        have hdist0 : circDist L ξ < 2 ^ (L - 3 * r₀) := lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (by dsimp [r₀, B] at *; omega))
        have hnondeep : (1 / 2 : ℝ) * tiltedSliceMass L ξ r₀ ≤ ∑ a ∈ S.filter (fun a => ¬ P a), tiltedDPBlock L ξ r₀ a := by
          have hsp := Finset.sum_filter_add_sum_filter_not S P (tiltedDPBlock L ξ r₀)
          have h1 : ∑ x ∈ S.filter P, tiltedDPBlock L ξ r₀ x = tiltedDeepThreeAdicMass L ξ W₀ r₀ := rfl
          have h2 : ∑ x ∈ S, tiltedDPBlock L ξ r₀ x = tiltedSliceMass L ξ r₀ := rfl
          linarith [show tiltedDeepThreeAdicMass L ξ W₀ r₀ ≤ (1 / 2) * tiltedSliceMass L ξ r₀ from hgood]
        have hpt : ∀ a ∈ S, tiltedKStepRowSum L ξ r₀ (W₀ + 4) a ≤ 1 - (if ¬ P a then (1 / 253125 : ℝ) else 0) := fun a ha => by
          have ha_le : a ≤ 3 * r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          by_cases hp : P a
          · simp only [hp, not_true_eq_false, ↓reduceIte, sub_zero]; exact tiltedKStepRowSum_le_one L ξ _ _ _
          · simp only [hp, not_false_eq_true, ↓reduceIte]
            refine three_adic_valuation_moat_escape_contraction ξ (by dsimp [r₀, B] at *; omega) ha_le ?_
            by_cases hstub : IsStubbornState L ξ r₀ a
            · have hv_le : padicValNat 3 (srem (L - 3 * r₀) (proj3Residue L ξ r₀ a)).natAbs ≤ W₀ := by by_contra hgt; exact hp ⟨hstub, Nat.lt_of_not_ge hgt⟩
              exact Or.inr ⟨srem_proj3Residue_ne_zero_of_circDist_lt (by omega : 3 * r₀ ≤ L) ξ hξ hdist0, hv_le⟩
            · exact Or.inl hstub
        have hexp : ∀ a ∈ S, tiltedDPBlock L ξ r₀ a * (1 - if ¬ P a then (1 / 253125 : ℝ) else 0) =
            tiltedDPBlock L ξ r₀ a - (1 / 253125 : ℝ) * (if ¬ P a then tiltedDPBlock L ξ r₀ a else 0) := fun a _ => by by_cases hp : ¬ P a <;> simp [hp]; ring
        have hstep : tiltedSliceMass L ξ (r₀ + (W₀ + 4)) ≤ (1 - 1 / 506250 : ℝ) * tiltedSliceMass L ξ r₀ := calc
          tiltedSliceMass L ξ (r₀ + (W₀ + 4)) = ∑ a ∈ S, tiltedDPBlock L ξ r₀ a * tiltedKStepRowSum L ξ r₀ (W₀ + 4) a := tiltedSliceMass_add_kstep L ξ (W₀ + 4) r₀
          _ ≤ ∑ a ∈ S, tiltedDPBlock L ξ r₀ a * (1 - if ¬ P a then (1 / 253125 : ℝ) else 0) := Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hpt a ha) (tiltedDPBlock_nonneg _ _ _ _)
          _ = tiltedSliceMass L ξ r₀ - (1 / 253125 : ℝ) * ∑ a ∈ S.filter (fun a => ¬ P a), tiltedDPBlock L ξ r₀ a := by
              rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]; rfl
          _ ≤ (1 - 1 / 506250 : ℝ) * tiltedSliceMass L ξ r₀ := by linarith
        rw [show B * (J + 1) = r₀ + (W₀ + 4) by dsimp [r₀, B]; ring, pow_succ']
        exact hstep.trans (mul_le_mul_of_nonneg_left ih' (by norm_num))
      · simp only [hgood, ↓reduceIte, Nat.add_zero]
        exact (tiltedSliceMass_mono ξ (by rw [Nat.mul_succ]; omega : B * J ≤ B * (J + 1))).trans ih'

private lemma tmoat_swap3Avg_le_of_dp_decay {L : ℕ} (hL : 1 ≤ L) (ξ : ZMod (2 ^ L))
    {c₀ ε : ℝ} (hc₀ : 0 < c₀) (hε : 0 ≤ ε)
    (hsp : c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) / ((L : ℝ) * Real.sqrt (L : ℝ)) ≤ ((SwapHypercubeCore.ballotWords L).card : ℝ))
    (hdp : tiltedTransferDP L ξ ≤ ε) : swap3Avg L ξ ≤ ((L : ℝ) * Real.sqrt (L : ℝ) / c₀) * ε := by
  have h2H_pos : 0 < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
  have hB_pos : 0 < ((SwapHypercubeCore.ballotWords L).card : ℝ) := lt_of_lt_of_le (by positivity) hsp
  have hdp_le := (swap3TransferDP_le_two_pow_binEntropy_mul_tilted hL ξ).trans (mul_le_mul_of_nonneg_left hdp h2H_pos.le)
  have hlow_inv : (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ ≤ ((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hB_pos (by positivity)]
    rw [div_le_iff₀ (show (0 : ℝ) < (L : ℝ) * Real.sqrt (L : ℝ) by positivity)] at hsp; linarith only [hsp]
  calc swap3Avg L ξ = swap3TransferDP L ξ * (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ := by rw [swap3Avg_eq_transfer_dp, div_eq_mul_inv]
    _ ≤ ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * ε) * (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) :=
        mul_le_mul hdp_le hlow_inv (inv_nonneg.mpr hB_pos.le) (by positivity)
    _ = ((L : ℝ) * Real.sqrt (L : ℝ) / c₀) * ε := by field_simp [hc₀.ne', h2H_pos.ne']

/-- **Topological-Moat & Deep-`v₃`-Mass Bridge 1 Closures (`Track 38A`):**
1. Pure-`v₃` `PostBurnInSubLogThreeAdicValPinch` closes `cellTV = O(L⁻¹)`, `w1Dist = O(L⁻¹)`,
   and Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` shell sparsity.
2. `DE-0102/0104/0106`-safe `FractionalDeepThreeAdicMassBudget ρ W₀` closes exponential `cellTV`,
   exponential `w1Dist`, and **Sub-Main Threshold A**. -/
theorem moat_escape_closes_poly_and_deep_mass_closes_threshold_a :
    (PostBurnInSubLogThreeAdicValPinch →
      ∃ C_poly : ℝ, 0 < C_poly ∧
        (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
              (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) ∧
    (∀ {ρ : ℝ} {W₀ : ℕ}, FractionalDeepThreeAdicMassBudget ρ W₀ →
      ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
        (∀ L : ℕ, 1 ≤ L → cellTV (a_moat ρ W₀ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
          let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ)))) := by
  refine ⟨?_, ?_⟩
  · intro ⟨L₀, hL0⟩
    obtain ⟨c₀, hc₀_pos, hspitzer⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
    let L₁ := max L₀ (2 ^ 40)
    refine poly_band_closes_of_swap3Avg_inv_nine (C_avg := 1 / c₀) (by positivity) L₁ fun L hL ξ hξ hdist => ?_
    have hL0' : L₀ ≤ L := le_trans (le_max_left _ _) hL
    have hL40 : 2 ^ 40 ≤ L := le_trans (le_max_right _ _) hL
    have hL_pos : 1 ≤ L := by omega
    have hdist_half : circDist L ξ < 2 ^ (L / 2) :=
      lt_of_lt_of_le hdist (poly8_le_half_pow_lyap (by omega : 160 ≤ L))
    have hlog40 : 40 ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hL40
    have hlin_L : 8 * 133650000 * (Nat.log 2 L + 1) ≤ L :=
      le_trans (tmoat_pow_two_ge_linear_40 (Nat.log 2 L) hlog40) (Nat.pow_log_le_self 2 (by omega))
    let J := 11 * 253125 * (Nat.log 2 L + 1)
    have hJ_bound : r_burn L + (W_eff_moat L + 4) * J ≤ L / 6 := tmoat_burn_margin_bound hlin_L
    have htilted_le : tiltedTransferDP L ξ ≤ (1 - 1 / 253125 : ℝ) ^ J :=
      (tiltedTransferDP_le_sliceMass ξ (by omega)).trans
        (tmoat_slice_mass_block_iter ξ hξ hdist_half (hL0 L hL0' ξ hξ hdist) J hJ_bound)
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hdiv1 : (1 / 2 : ℝ) ^ (Nat.log 2 L + 1) ≤ 1 / (L : ℝ) := by
      rw [div_pow, one_pow, one_div, one_div]; exact inv_anti₀ hLr (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) L).le)
    have hpow_le : (1 - 1 / 253125 : ℝ) ^ J ≤ 1 / (L : ℝ) ^ 11 := by
      have h1 : (1 - 1 / 253125 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ (11 * (Nat.log 2 L + 1)) := by
        rw [show J = 253125 * (11 * (Nat.log 2 L + 1)) by dsimp [J]; ring, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (tmoat_one_sub_inv_pow_le_half 253125 (by decide)) _
      have h2 : (1 / 2 : ℝ) ^ (11 * (Nat.log 2 L + 1)) ≤ 1 / (L : ℝ) ^ 11 := by
        rw [mul_comm 11, pow_mul]; simpa [one_div, inv_pow] using pow_le_pow_left₀ (by positivity) hdiv1 11
      exact h1.trans h2
    have hsq_le : (L : ℝ) * Real.sqrt (L : ℝ) ≤ (L : ℝ) ^ 2 := by
      have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      nlinarith only [Real.sqrt_nonneg (L : ℝ), Real.mul_self_sqrt hLr.le, h1L]
    calc swap3Avg L ξ ≤ ((L : ℝ) * Real.sqrt (L : ℝ) / c₀) * (1 / (L : ℝ) ^ 11) :=
          tmoat_swap3Avg_le_of_dp_decay hL_pos ξ hc₀_pos (by positivity) (hspitzer L hL_pos) (htilted_le.trans hpow_le)
      _ ≤ ((L : ℝ) ^ 2 / c₀) * (1 / (L : ℝ) ^ 11) := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq_le hc₀_pos.le) (by positivity)
      _ = (1 / c₀) / (L : ℝ) ^ 9 := by field_simp [hLr.ne']
  · intro ρ W₀ ⟨hρ_pos, _, L₀, hL₀⟩
    let Kc := K_moat ρ W₀
    let B := W₀ + 4
    have hKc_pos : 0 < Kc := by
      have hceil : 0 < (36 * ((W₀ + 4 : ℕ) : ℝ) * 506250) / ρ := by positivity
      dsimp [Kc]; unfold K_moat
      exact_mod_cast lt_of_lt_of_le hceil (Nat.le_ceil _)
    have hB_pos : 0 < B := by dsimp [B]; omega
    refine exp_band_closes_of_tilted_dp_exp_decay hKc_pos (a_moat ρ W₀)
      (fun L hL => by unfold a_moat; split_ifs with hlt <;> [exact absurd hlt (not_lt.mpr hL); rfl])
      (max L₀ (12 * B)) fun L hL ξ hξ hdist => ?_
    have hL12B : 12 * B ≤ L := le_trans (le_max_right _ _) hL
    have hdist_half : circDist L ξ < 2 ^ (L / 2) := lt_of_lt_of_le hdist
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (by omega : 2 ≤ 4 * Kc) (by decide)))
    let J := (L / 6) / B
    have hJ_bound : B * J ≤ L / 6 := by rw [Nat.mul_comm B J]; exact Nat.div_mul_le_self _ _
    have htilted_le : tiltedTransferDP L ξ ≤ (1 - 1 / 506250 : ℝ) ^ ((Finset.range J).filter (fun j =>
        tiltedDeepThreeAdicMass L ξ W₀ (B * j) ≤ (1 / 2) * tiltedSliceMass L ξ (B * j))).card :=
      (tiltedTransferDP_le_sliceMass ξ (by change 3 * (B * J) ≤ L; omega)).trans
        (tmoat_deep_mass_fractional_iter ξ hξ hdist_half J hJ_bound)
    have hceil : (36 * (B : ℝ) * 506250) / ρ ≤ (Kc : ℝ) := by dsimp [Kc, B]; unfold K_moat; exact Nat.le_ceil _
    exact htilted_le.trans (by
      simpa [show ((506250 : ℕ) : ℝ) = 506250 by norm_num] using
        pow_one_sub_inv_le_two_pow_neg_div_Kc (D := 506250) hρ_pos hB_pos (by decide) hL12B hceil
          (hL₀ L (le_trans (le_max_left _ _) hL) ξ hξ hdist))

end CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore

-- APAF Bioinformatics | TopologicalMoatAndThreeAdicEscapeCore.lean | Approved | 2026-12-13
