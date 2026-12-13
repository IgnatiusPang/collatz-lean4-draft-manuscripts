/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
import CollatzAnalytic.ThreeAdicLTERepulsionAndDeepGapCore

/-!
# Post-Burn-In Asymmetric Two-Corridor Exclusion & `DE-0104` Bridge 1 Repair

Formalises Track 36A in four theorems:

1. **`post_burnin_cushioned_q_nonzero_and_s_lower_bound`:**
   For every post-burn-in slice (`circDist L ξ ≤ 2 ^ (3 * r + 8)` and `2 * circDist L ξ ≤ 2 ^ (L - 3 * r)`),
   every `IsThreeStepCushioned r a` state has `s₀ ≠ 0`, `q₀ ≠ 0`, and `2 ^ (L - 3 * r) ≤ 2 * 3 ^ (a + 1) * s₀.natAbs`,
   ruling out `DE-0104`'s `q₀ = 0` burn-in regime (`ξ = 3 ^ k`, `τ ≈ L / 3`).
2. **`same_slice_asymmetric_corridor_interval_gap`:**
   On any fixed slice `r`, distinct `q`-lines `a₁ ≤ a₂` inside the `1 / 160` box satisfy
   `a₁ + padicValNat 3 s₁.natAbs + 5 ≤ a₂` without requiring symmetry `3^n ∣ s₂`.
3. **`cross_slice_two_corridor_divisibility_dichotomy`:**
   Across any pair of slices `r₁ ≤ r₂` (`3 * r₂ ≤ L`), distinct `(a₁, s₁)` and `(a₂, s₂)`
   states in `1 / 160` satisfy `(159 * 3^(a₂ + v₂) ≤ 8^(r₂ - r₁) * 3^a₁) ∨ (80 * 3^v₁ ≤ 8^(r₂ - r₁)) ∨
   (a₁ + v₁ + 4 ≤ a₂)`.
4. **`post_burnin_sublog_corridor_closes_poly_bridge1`:**
   Replaces `EffectiveSubLogCorridorPinch` with `PostBurnInSubLogCorridorPinch` (`r ≥ r_burn L`),
   recovering `cellTV = O(L⁻¹)`, `w1Dist = O(L⁻¹)`, and Post-Meander `K^(-3/2 - η)` sparsity.
-/

namespace CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore
open CollatzAnalytic.EffectiveCorridorBridge1ClosureCore

private instance instNeZeroTwoPowACORR (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Congruence Projection & Post-Burn-In `q₀ ≠ 0` Lock -/

lemma acorr_srem_natAbs_eq_circDist (L : ℕ) (ξ : ZMod (2 ^ L)) :
    (srem L ξ).natAbs = circDist L ξ := by
  unfold srem circDist
  have hlt : ξ.val < 2 ^ L := ξ.val_lt
  split_ifs with hle
  · rw [Int.natAbs_natCast, min_eq_left (by omega)]
  · have hcast : (2 ^ L : ℤ) = ((2 ^ L : ℕ) : ℤ) := by push_cast; rfl
    have hneg : (ξ.val : ℤ) - (2 ^ L : ℤ) = -((2 ^ L - ξ.val : ℕ) : ℤ) := by
      rw [hcast, Nat.cast_sub hlt.le]; ring
    have hmin : 2 ^ L - ξ.val ≤ ξ.val := by omega
    rw [hneg, Int.natAbs_neg, Int.natAbs_natCast, min_eq_right hmin]

private lemma acorr_proj3Residue_dvd_sub {L r : ℕ} (_hrL : 3 * r ≤ L) (a : ℕ) (ξ : ZMod (2 ^ L)) :
    (2 : ℤ) ^ (L - 3 * r) ∣
      (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L ξ r a) - srem L ξ := by
  let M := L - 3 * r
  let f : ZMod (2 ^ L) →+* ZMod (2 ^ M) :=
    ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M))
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ M)).mp ?_
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, srem_cast_zmod]
  have hf_xi : ((srem L ξ : ℤ) : ZMod (2 ^ M)) = f ξ := by
    calc ((srem L ξ : ℤ) : ZMod (2 ^ M))
        = f ((srem L ξ : ℤ) : ZMod (2 ^ L)) := (map_intCast f _).symm
      _ = f ξ := by rw [srem_cast_zmod]
  have hinv := threeStep_castHom_inv3 (Nat.sub_le L (3 * r))
  have hcast : ((3 : ZMod (2 ^ M)) ^ (a + 1)) * proj3Residue L ξ r a = f ξ := by
    unfold proj3Residue
    change ((3 : ZMod (2 ^ M)) ^ (a + 1)) * f (ξ * (inv3ZMod L) ^ (a + 1)) = f ξ
    rw [map_mul, map_pow, hinv]
    calc (3 : ZMod (2 ^ M)) ^ (a + 1) * (f ξ * (inv3ZMod M) ^ (a + 1))
        = f ξ * ((3 : ZMod (2 ^ M)) ^ (a + 1) * (inv3ZMod M) ^ (a + 1)) := by ring
      _ = f ξ := by rw [inv3_pow_cancel, mul_one]
  rw [hf_xi, hcast, sub_self]

lemma acorr_proj3Residue_exists_q {L r : ℕ} (hrL : 3 * r ≤ L) (a : ℕ) (ξ : ZMod (2 ^ L)) :
    ∃ q₀ : ℤ,
      (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L ξ r a) - (2 : ℤ) ^ (L - 3 * r) * q₀ =
        srem L ξ := by
  rcases acorr_proj3Residue_dvd_sub hrL a ξ with ⟨q₀, hq⟩
  exact ⟨q₀, by linarith⟩

/-- **Post-Burn-In Cushioned `q₀ ≠ 0` Lock (`DE-0104` Burn-In Avoidance):**
Once `circDist L ξ ≤ 2 ^ (3 * r + 8)` and `2 * circDist L ξ ≤ 2 ^ (L - 3 * r)`, every cushioned state
`(r, a)` has `s₀ ≠ 0`, `q₀ ≠ 0`, and `2 ^ (L - 3 * r) ≤ 2 * 3 ^ (a + 1) * s₀.natAbs`. -/
theorem post_burnin_cushioned_q_nonzero_and_s_lower_bound
    {L r a : ℕ} (hrL : 3 * r ≤ L) (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0)
    (hburn : circDist L ξ ≤ 2 ^ (3 * r + 8))
    (hdist : 2 * circDist L ξ ≤ 2 ^ (L - 3 * r))
    (hcush : IsThreeStepCushioned r a) :
    let s₀ := srem (L - 3 * r) (proj3Residue L ξ r a)
    s₀ ≠ 0 ∧
    (∃ q₀ : ℤ, (3 : ℤ) ^ (a + 1) * s₀ - (2 : ℤ) ^ (L - 3 * r) * q₀ = srem L ξ) ∧
    (∀ q₀ : ℤ, (3 : ℤ) ^ (a + 1) * s₀ - (2 : ℤ) ^ (L - 3 * r) * q₀ = srem L ξ →
      q₀ ≠ 0 ∧ 2 ^ (L - 3 * r) ≤ 2 * 3 ^ (a + 1) * s₀.natAbs) := by
  intro s₀
  have hval_pos : 0 < ξ.val := by
    by_contra h0
    apply hξ
    rw [← ZMod.natCast_zmod_val ξ, show ξ.val = 0 by omega, Nat.cast_zero]
  have hcd_pos : 1 ≤ circDist L ξ := by
    unfold circDist
    have hlt := ξ.val_lt
    exact Nat.le_min.mpr ⟨hval_pos, by omega⟩
  have hdist_lt : circDist L ξ < 2 ^ (L - 3 * r) := by omega
  have hs0_ne : s₀ ≠ 0 := srem_proj3Residue_ne_zero_of_circDist_lt hrL ξ hξ hdist_lt
  refine ⟨hs0_ne, acorr_proj3Residue_exists_q hrL a ξ, fun q₀ hcong => ?_⟩
  have hq0_ne : q₀ ≠ 0 := by
    intro h0
    subst h0
    rw [mul_zero, sub_zero] at hcong
    have hnat : 3 ^ (a + 1) * s₀.natAbs = circDist L ξ := by
      calc 3 ^ (a + 1) * s₀.natAbs
          = ((3 : ℤ) ^ (a + 1) * s₀).natAbs := by
              rw [Int.natAbs_mul, show ((3 : ℤ) ^ (a + 1)).natAbs = 3 ^ (a + 1) by simp]
        _ = (srem L ξ).natAbs := congrArg Int.natAbs hcong
        _ = circDist L ξ := acorr_srem_natAbs_eq_circDist L ξ
    have hs1 : 1 ≤ s₀.natAbs := Int.natAbs_pos.mpr hs0_ne
    have h3_le : 3 ^ a < 3 ^ (a + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have h3_le_cd : 3 ^ (a + 1) ≤ circDist L ξ := by
      calc 3 ^ (a + 1) = 3 ^ (a + 1) * 1 := (mul_one _).symm
        _ ≤ 3 ^ (a + 1) * s₀.natAbs := Nat.mul_le_mul_left _ hs1
        _ = circDist L ξ := hnat
    unfold IsThreeStepCushioned at hcush
    have hpow_eq : 3 * (r + 2) + 2 = 3 * r + 8 := by ring
    rw [hpow_eq] at hcush
    omega
  have hq_ge1 : (1 : ℤ) ≤ |q₀| := Int.one_le_abs hq0_ne
  have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ (L - 3 * r) := by positivity
  have htri : (2 : ℤ) ^ (L - 3 * r) ≤ (3 : ℤ) ^ (a + 1) * |s₀| + |srem L ξ| := by
    have hq_eq : (2 : ℤ) ^ (L - 3 * r) * q₀ = (3 : ℤ) ^ (a + 1) * s₀ - srem L ξ := by linarith
    have h1 : (2 : ℤ) ^ (L - 3 * r) ≤ |(2 : ℤ) ^ (L - 3 * r) * q₀| := by
      rw [abs_mul, abs_of_pos h2M_pos]; exact le_mul_of_one_le_right h2M_pos.le hq_ge1
    rw [hq_eq] at h1
    have h2 : |(3 : ℤ) ^ (a + 1) * s₀ - srem L ξ| ≤ (3 : ℤ) ^ (a + 1) * |s₀| + |srem L ξ| := by
      calc |(3 : ℤ) ^ (a + 1) * s₀ - srem L ξ| ≤ |(3 : ℤ) ^ (a + 1) * s₀| + |srem L ξ| := abs_sub _ _
        _ = (3 : ℤ) ^ (a + 1) * |s₀| + |srem L ξ| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a + 1))]
    exact h1.trans h2
  have hcdZ : |srem L ξ| = (circDist L ξ : ℤ) := by
    rw [← Int.natCast_natAbs (srem L ξ), acorr_srem_natAbs_eq_circDist]
  have hdistZ : 2 * (circDist L ξ : ℤ) ≤ (2 : ℤ) ^ (L - 3 * r) := by exact_mod_cast hdist
  have hs0Z : |s₀| = (s₀.natAbs : ℤ) := (Int.natCast_natAbs s₀).symm
  have hfinalZ : (2 : ℤ) ^ (L - 3 * r) ≤ 2 * (3 : ℤ) ^ (a + 1) * (s₀.natAbs : ℤ) := by
    rw [hcdZ, hs0Z] at htri
    linarith
  exact ⟨hq0_ne, by exact_mod_cast hfinalZ⟩

/-! ## 2. Same-Slice Asymmetric Gap & Cross-Slice Divisibility Dichotomy -/

private lemma acorr_same_slice_srem_dvd {L r a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (ξ : ZMod (2 ^ L)) :
    (2 : ℤ) ^ (L - 3 * r) ∣
      srem (L - 3 * r) (proj3Residue L ξ r a₁) -
        (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂) := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (L - 3 * r))).mp ?_
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, srem_cast_zmod, srem_cast_zmod,
    proj3Residue_cast_mul_three_pow ha ξ, sub_self]

private lemma acorr_coprime_three_two_pow_cancel {M k : ℕ} {rhs m : ℤ}
    (hm : m ≠ 0) (hdvd : (3 : ℤ) ^ k * rhs = (2 : ℤ) ^ M * m) :
    (2 : ℤ) ^ M ≤ |rhs| := by
  have hrhs_ne : rhs ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdvd
    have h2 : (2 : ℤ) ^ M ≠ 0 := pow_ne_zero M (by decide)
    rcases mul_eq_zero.mp hdvd.symm with h | h
    · exact h2 h
    · exact hm h
  have h2dvd : (2 : ℤ) ^ M ∣ (3 : ℤ) ^ k * rhs := ⟨m, hdvd⟩
  have hcop : IsCoprime ((2 : ℤ) ^ M) ((3 : ℤ) ^ k) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow_left.pow_right
  have hdvd_rhs : (2 : ℤ) ^ M ∣ rhs := hcop.dvd_of_dvd_mul_left h2dvd
  have hnat : 2 ^ M ∣ rhs.natAbs := by exact_mod_cast (Int.dvd_natAbs.mpr hdvd_rhs)
  have hle : 2 ^ M ≤ rhs.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hrhs_ne) hnat
  rw [← Int.natCast_natAbs rhs]
  exact_mod_cast hle

private lemma acorr_three_pow_padicValNat_dvd (s : ℤ) :
    (3 : ℤ) ^ padicValNat 3 s.natAbs ∣ s := by
  by_cases hs : s = 0
  · subst hs; simp
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hd : 3 ^ padicValNat 3 s.natAbs ∣ s.natAbs := by
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hs)).mpr le_rfl
    exact Int.dvd_natAbs.mp (Int.natCast_dvd.mpr hd)

/-- **Asymmetric Same-Slice Corridor Gap:**
On slice `r`, distinct `q`-lines `a₁ ≤ a₂` inside `1 / 160` satisfy `a₁ + n + 5 ≤ a₂` for every
`3^n ∣ s₁` without assuming `3^n ∣ s₂`, and therefore `a₁ + padicValNat 3 s₁.natAbs + 5 ≤ a₂`. -/
theorem same_slice_asymmetric_corridor_interval_gap
    {L r a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (ξ : ZMod (2 ^ L))
    (h1 : 160 * |srem (L - 3 * r) (proj3Residue L ξ r a₁)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (h2 : 160 * |srem (L - 3 * r) (proj3Residue L ξ r a₂)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (hdiff : srem (L - 3 * r) (proj3Residue L ξ r a₁) ≠
      (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂)) :
    (∀ n : ℕ, (3 : ℤ) ^ n ∣ srem (L - 3 * r) (proj3Residue L ξ r a₁) → a₁ + n + 5 ≤ a₂) ∧
      a₁ + padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a₁)).natAbs + 5 ≤ a₂ := by
  let M := L - 3 * r
  let s₁ := srem M (proj3Residue L ξ r a₁)
  let s₂ := srem M (proj3Residue L ξ r a₂)
  have hgap : ∀ n : ℕ, (3 : ℤ) ^ n ∣ s₁ → a₁ + n + 5 ≤ a₂ := by
    intro n ⟨m₁, hm1⟩
    rcases acorr_same_slice_srem_dvd (L := L) (r := r) ha ξ with ⟨m, hm⟩
    have hm_ne : m ≠ 0 := fun h0 => by
      apply hdiff; rw [h0, mul_zero] at hm; exact eq_of_sub_eq_zero hm
    have hm1_abs : (3 : ℤ) ^ n * |m₁| = |s₁| := by
      rw [hm1, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ n)]
    have hm1_le : |m₁| ≤ |s₁| := by
      have h1_le : (1 : ℤ) ≤ (3 : ℤ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith [abs_nonneg m₁]
    by_cases hle : a₂ - a₁ ≤ n
    · exfalso
      have hfac : (3 : ℤ) ^ (a₂ - a₁) * ((3 : ℤ) ^ (n - (a₂ - a₁)) * m₁ - s₂) = (2 : ℤ) ^ M * m := by
        calc (3 : ℤ) ^ (a₂ - a₁) * ((3 : ℤ) ^ (n - (a₂ - a₁)) * m₁ - s₂)
            = ((3 : ℤ) ^ (a₂ - a₁) * (3 : ℤ) ^ (n - (a₂ - a₁))) * m₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂ := by ring
          _ = (3 : ℤ) ^ n * m₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂ := by rw [← pow_add, Nat.add_sub_cancel' hle]
          _ = s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂ := by rw [← hm1]
          _ = (2 : ℤ) ^ M * m := hm
      have h2M_le := acorr_coprime_three_two_pow_cancel hm_ne hfac
      have htri : |(3 : ℤ) ^ (n - (a₂ - a₁)) * m₁ - s₂| ≤ (3 : ℤ) ^ (n - (a₂ - a₁)) * |m₁| + |s₂| := by
        calc |(3 : ℤ) ^ (n - (a₂ - a₁)) * m₁ - s₂|
            ≤ |(3 : ℤ) ^ (n - (a₂ - a₁)) * m₁| + |s₂| := abs_sub _ _
          _ = (3 : ℤ) ^ (n - (a₂ - a₁)) * |m₁| + |s₂| := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (n - (a₂ - a₁)))]
      have hpow_le : (3 : ℤ) ^ (n - (a₂ - a₁)) * |m₁| ≤ |s₁| := by
        calc (3 : ℤ) ^ (n - (a₂ - a₁)) * |m₁| ≤ (3 : ℤ) ^ n * |m₁| :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n _)) (abs_nonneg m₁)
          _ = |s₁| := hm1_abs
      have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
      have h160_sum : 160 * (2 : ℤ) ^ M ≤ 160 * |s₁| + 160 * |s₂| := by
        calc 160 * (2 : ℤ) ^ M ≤ 160 * (|s₁| + |s₂|) := by linarith
          _ = 160 * |s₁| + 160 * |s₂| := by ring
      linarith
    · have hlt : n < a₂ - a₁ := lt_of_not_ge hle
      have hfac : (3 : ℤ) ^ n * (m₁ - (3 : ℤ) ^ (a₂ - a₁ - n) * s₂) = (2 : ℤ) ^ M * m := by
        calc (3 : ℤ) ^ n * (m₁ - (3 : ℤ) ^ (a₂ - a₁ - n) * s₂)
            = (3 : ℤ) ^ n * m₁ - ((3 : ℤ) ^ n * (3 : ℤ) ^ (a₂ - a₁ - n)) * s₂ := by ring
          _ = s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂ := by rw [← hm1, ← pow_add, Nat.add_sub_cancel' hlt.le]
          _ = (2 : ℤ) ^ M * m := hm
      have h2M_le := acorr_coprime_three_two_pow_cancel hm_ne hfac
      have htri : |m₁ - (3 : ℤ) ^ (a₂ - a₁ - n) * s₂| ≤ |m₁| + (3 : ℤ) ^ (a₂ - a₁ - n) * |s₂| := by
        calc |m₁ - (3 : ℤ) ^ (a₂ - a₁ - n) * s₂|
            ≤ |m₁| + |(3 : ℤ) ^ (a₂ - a₁ - n) * s₂| := abs_sub _ _
          _ = |m₁| + (3 : ℤ) ^ (a₂ - a₁ - n) * |s₂| := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a₂ - a₁ - n))]
      have h160_m1 : 160 * |m₁| ≤ (2 : ℤ) ^ M := le_trans (mul_le_mul_of_nonneg_left hm1_le (by norm_num)) h1
      have hmul2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a₂ - a₁ - n))
      have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
      have h160_mul : 160 * (2 : ℤ) ^ M ≤ (1 + (3 : ℤ) ^ (a₂ - a₁ - n)) * (2 : ℤ) ^ M := by
        calc 160 * (2 : ℤ) ^ M ≤ 160 * (|m₁| + (3 : ℤ) ^ (a₂ - a₁ - n) * |s₂|) := by linarith
          _ = 160 * |m₁| + (3 : ℤ) ^ (a₂ - a₁ - n) * (160 * |s₂|) := by ring
          _ ≤ (2 : ℤ) ^ M + (3 : ℤ) ^ (a₂ - a₁ - n) * (2 : ℤ) ^ M := add_le_add h160_m1 hmul2
          _ = (1 + (3 : ℤ) ^ (a₂ - a₁ - n)) * (2 : ℤ) ^ M := by ring
      have hcmp : 160 ≤ 1 + (3 : ℤ) ^ (a₂ - a₁ - n) := le_of_mul_le_mul_right h160_mul h2M_pos
      by_contra hnot
      have h3le : (3 : ℤ) ^ (a₂ - a₁ - n) ≤ 81 :=
        le_trans (pow_le_pow_right₀ (by norm_num) (by omega : a₂ - a₁ - n ≤ 4)) (by norm_num)
      omega
  exact ⟨hgap, hgap _ (acorr_three_pow_padicValNat_dvd s₁)⟩

/-- **Cross-Slice Two-Corridor `2^M₂`-Divisibility Dichotomy:**
For any two slices `r₁ ≤ r₂` (`3 * r₂ ≤ L`) and `1 / 160` states `a₁, a₂` with
`3^(a₁ + 1) * s₁ ≠ 3^(a₂ + 1) * s₂`, either `159 * 3^(a₂ + v₂) ≤ 8^(r₂ - r₁) * 3^a₁`,
`80 * 3^v₁ ≤ 8^(r₂ - r₁)`, or `a₁ + v₁ + 4 ≤ a₂`. -/
theorem cross_slice_two_corridor_divisibility_dichotomy
    {L r₁ r₂ a₁ a₂ : ℕ} (hr12 : r₁ ≤ r₂) (hr2L : 3 * r₂ ≤ L) (ξ : ZMod (2 ^ L))
    (h1 : 160 * |srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁)| ≤ (2 : ℤ) ^ (L - 3 * r₁))
    (h2 : 160 * |srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂)| ≤ (2 : ℤ) ^ (L - 3 * r₂))
    (hdiff : (3 : ℤ) ^ (a₁ + 1) * srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁) ≠
      (3 : ℤ) ^ (a₂ + 1) * srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂)) :
    let v₁ := padicValNat 3 (srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁)).natAbs
    let v₂ := padicValNat 3 (srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂)).natAbs
    159 * 3 ^ (a₂ + v₂) ≤ 8 ^ (r₂ - r₁) * 3 ^ a₁ ∨
      80 * 3 ^ v₁ ≤ 8 ^ (r₂ - r₁) ∨
      a₁ + v₁ + 4 ≤ a₂ := by
  intro v₁ v₂
  let M₁ := L - 3 * r₁
  let M₂ := L - 3 * r₂
  let s₁ := srem M₁ (proj3Residue L ξ r₁ a₁)
  let s₂ := srem M₂ (proj3Residue L ξ r₂ a₂)
  rcases acorr_proj3Residue_exists_q (by omega : 3 * r₁ ≤ L) a₁ ξ with ⟨q₁, hq1⟩
  rcases acorr_proj3Residue_exists_q hr2L a₂ ξ with ⟨q₂, hq2⟩
  have hM1_eq : (2 : ℤ) ^ M₁ = (8 : ℤ) ^ (r₂ - r₁) * (2 : ℤ) ^ M₂ := by
    rw [show M₁ = M₂ + 3 * (r₂ - r₁) by dsimp [M₁, M₂]; omega, pow_add,
      show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm 3 (r₂ - r₁)]
    ring
  let m : ℤ := (8 : ℤ) ^ (r₂ - r₁) * q₁ - q₂
  have hsub : (3 : ℤ) ^ (a₁ + 1) * s₁ - (3 : ℤ) ^ (a₂ + 1) * s₂ = (2 : ℤ) ^ M₂ * m := by
    calc (3 : ℤ) ^ (a₁ + 1) * s₁ - (3 : ℤ) ^ (a₂ + 1) * s₂
        = (2 : ℤ) ^ M₁ * q₁ - (2 : ℤ) ^ M₂ * q₂ := by linarith [hq1, hq2]
      _ = (2 : ℤ) ^ M₂ * ((8 : ℤ) ^ (r₂ - r₁) * q₁ - q₂) := by rw [hM1_eq]; ring
  have hm_ne : m ≠ 0 := by intro h0; apply hdiff; rw [h0, mul_zero] at hsub; linarith
  have hd1 : (3 : ℤ) ^ v₁ ∣ s₁ := acorr_three_pow_padicValNat_dvd s₁
  have hd2 : (3 : ℤ) ^ v₂ ∣ s₂ := acorr_three_pow_padicValNat_dvd s₂
  rcases hd1 with ⟨m₁, hm1⟩
  rcases hd2 with ⟨m₂, hm2⟩
  have hm1_abs : (3 : ℤ) ^ v₁ * |m₁| = |s₁| := by
    rw [hm1, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ v₁)]
  have hm2_abs : (3 : ℤ) ^ v₂ * |m₂| = |s₂| := by
    rw [hm2, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ v₂)]
  have h1_scaled : 160 * |s₁| ≤ (8 : ℤ) ^ (r₂ - r₁) * (2 : ℤ) ^ M₂ := by rw [← hM1_eq]; exact h1
  have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M₂ := by positivity
  let A₁ := a₁ + 1 + v₁
  let A₂ := a₂ + 1 + v₂
  rcases lt_or_ge A₂ A₁ with hA_gt | hA_le
  · left
    have hfac : (3 : ℤ) ^ A₂ * ((3 : ℤ) ^ (A₁ - A₂) * m₁ - m₂) = (2 : ℤ) ^ M₂ * m := by
      calc (3 : ℤ) ^ A₂ * ((3 : ℤ) ^ (A₁ - A₂) * m₁ - m₂)
          = (3 : ℤ) ^ A₁ * m₁ - (3 : ℤ) ^ A₂ * m₂ := by rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hA_gt.le]
        _ = (3 : ℤ) ^ (a₁ + 1) * ((3 : ℤ) ^ v₁ * m₁) - (3 : ℤ) ^ (a₂ + 1) * ((3 : ℤ) ^ v₂ * m₂) := by
            dsimp [A₁, A₂]; rw [pow_add, pow_add]; ring
        _ = (3 : ℤ) ^ (a₁ + 1) * s₁ - (3 : ℤ) ^ (a₂ + 1) * s₂ := by rw [← hm1, ← hm2]
        _ = (2 : ℤ) ^ M₂ * m := hsub
    have h2M_le := acorr_coprime_three_two_pow_cancel hm_ne hfac
    have htri : (2 : ℤ) ^ M₂ ≤ (3 : ℤ) ^ (A₁ - A₂) * |m₁| + |m₂| := by
      calc (2 : ℤ) ^ M₂ ≤ |(3 : ℤ) ^ (A₁ - A₂) * m₁ - m₂| := h2M_le
        _ ≤ |(3 : ℤ) ^ (A₁ - A₂) * m₁| + |m₂| := abs_sub _ _
        _ = (3 : ℤ) ^ (A₁ - A₂) * |m₁| + |m₂| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (A₁ - A₂))]
    have hmul3 : (3 : ℤ) ^ (a₂ + v₂) * (2 : ℤ) ^ M₂ ≤ (3 : ℤ) ^ a₁ * |s₁| + (3 : ℤ) ^ a₂ * |s₂| := by
      have h1 : (3 : ℤ) ^ (a₂ + v₂) * ((3 : ℤ) ^ (A₁ - A₂) * |m₁| + |m₂|) =
          (3 : ℤ) ^ a₁ * ((3 : ℤ) ^ v₁ * |m₁|) + (3 : ℤ) ^ a₂ * ((3 : ℤ) ^ v₂ * |m₂|) := by
        have hexp : a₂ + v₂ + (A₁ - A₂) = a₁ + v₁ := by dsimp [A₁, A₂] at hA_gt ⊢; omega
        calc (3 : ℤ) ^ (a₂ + v₂) * ((3 : ℤ) ^ (A₁ - A₂) * |m₁| + |m₂|)
            = (3 : ℤ) ^ (a₂ + v₂ + (A₁ - A₂)) * |m₁| + (3 : ℤ) ^ (a₂ + v₂) * |m₂| := by rw [mul_add, ← mul_assoc, ← pow_add]
          _ = (3 : ℤ) ^ (a₁ + v₁) * |m₁| + (3 : ℤ) ^ (a₂ + v₂) * |m₂| := by rw [hexp]
          _ = (3 : ℤ) ^ a₁ * ((3 : ℤ) ^ v₁ * |m₁|) + (3 : ℤ) ^ a₂ * ((3 : ℤ) ^ v₂ * |m₂|) := by rw [pow_add, pow_add]; ring
      calc (3 : ℤ) ^ (a₂ + v₂) * (2 : ℤ) ^ M₂
          ≤ (3 : ℤ) ^ (a₂ + v₂) * ((3 : ℤ) ^ (A₁ - A₂) * |m₁| + |m₂|) := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (3 : ℤ) ^ a₁ * |s₁| + (3 : ℤ) ^ a₂ * |s₂| := by rw [h1, hm1_abs, hm2_abs]
    have hm1_b := mul_le_mul_of_nonneg_left h1_scaled (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ a₁)
    have hm2_b := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ a₂)
    have h160 : 160 * (3 : ℤ) ^ (a₂ + v₂) * (2 : ℤ) ^ M₂ ≤
        ((8 : ℤ) ^ (r₂ - r₁) * (3 : ℤ) ^ a₁ + (3 : ℤ) ^ a₂) * (2 : ℤ) ^ M₂ := by
      calc 160 * (3 : ℤ) ^ (a₂ + v₂) * (2 : ℤ) ^ M₂ = 160 * ((3 : ℤ) ^ (a₂ + v₂) * (2 : ℤ) ^ M₂) := by ring
        _ ≤ 160 * ((3 : ℤ) ^ a₁ * |s₁| + (3 : ℤ) ^ a₂ * |s₂|) := mul_le_mul_of_nonneg_left hmul3 (by norm_num)
        _ = (3 : ℤ) ^ a₁ * (160 * |s₁|) + (3 : ℤ) ^ a₂ * (160 * |s₂|) := by ring
        _ ≤ (3 : ℤ) ^ a₁ * ((8 : ℤ) ^ (r₂ - r₁) * (2 : ℤ) ^ M₂) + (3 : ℤ) ^ a₂ * (2 : ℤ) ^ M₂ := add_le_add hm1_b hm2_b
        _ = ((8 : ℤ) ^ (r₂ - r₁) * (3 : ℤ) ^ a₁ + (3 : ℤ) ^ a₂) * (2 : ℤ) ^ M₂ := by ring
    have hcmp : 160 * (3 : ℤ) ^ (a₂ + v₂) ≤ (8 : ℤ) ^ (r₂ - r₁) * (3 : ℤ) ^ a₁ + (3 : ℤ) ^ a₂ :=
      le_of_mul_le_mul_right h160 h2M_pos
    have h3v2 : (3 : ℤ) ^ a₂ ≤ (3 : ℤ) ^ (a₂ + v₂) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast (by linarith : 159 * (3 : ℤ) ^ (a₂ + v₂) ≤ (8 : ℤ) ^ (r₂ - r₁) * (3 : ℤ) ^ a₁)
  · right
    have hfac : (3 : ℤ) ^ A₁ * ((3 : ℤ) ^ (A₂ - A₁) * m₂ - m₁) = (2 : ℤ) ^ M₂ * (-m) := by
      calc (3 : ℤ) ^ A₁ * ((3 : ℤ) ^ (A₂ - A₁) * m₂ - m₁)
          = (3 : ℤ) ^ A₂ * m₂ - (3 : ℤ) ^ A₁ * m₁ := by rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hA_le]
        _ = (3 : ℤ) ^ (a₂ + 1) * ((3 : ℤ) ^ v₂ * m₂) - (3 : ℤ) ^ (a₁ + 1) * ((3 : ℤ) ^ v₁ * m₁) := by
            dsimp [A₁, A₂]; rw [pow_add, pow_add]; ring
        _ = -((3 : ℤ) ^ (a₁ + 1) * s₁ - (3 : ℤ) ^ (a₂ + 1) * s₂) := by rw [← hm1, ← hm2]; ring
        _ = (2 : ℤ) ^ M₂ * (-m) := by rw [hsub]; ring
    have h2M_le := acorr_coprime_three_two_pow_cancel (neg_ne_zero.mpr hm_ne) hfac
    have htri : (2 : ℤ) ^ M₂ ≤ (3 : ℤ) ^ (A₂ - A₁) * |m₂| + |m₁| := by
      calc (2 : ℤ) ^ M₂ ≤ |(3 : ℤ) ^ (A₂ - A₁) * m₂ - m₁| := h2M_le
        _ ≤ |(3 : ℤ) ^ (A₂ - A₁) * m₂| + |m₁| := abs_sub _ _
        _ = (3 : ℤ) ^ (A₂ - A₁) * |m₂| + |m₁| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (A₂ - A₁))]
    have hmul3 : (3 : ℤ) ^ (a₁ + v₁) * (2 : ℤ) ^ M₂ ≤ (3 : ℤ) ^ a₂ * |s₂| + (3 : ℤ) ^ a₁ * |s₁| := by
      have h1 : (3 : ℤ) ^ (a₁ + v₁) * ((3 : ℤ) ^ (A₂ - A₁) * |m₂| + |m₁|) =
          (3 : ℤ) ^ a₂ * ((3 : ℤ) ^ v₂ * |m₂|) + (3 : ℤ) ^ a₁ * ((3 : ℤ) ^ v₁ * |m₁|) := by
        have hexp : a₁ + v₁ + (A₂ - A₁) = a₂ + v₂ := by dsimp [A₁, A₂] at hA_le ⊢; omega
        calc (3 : ℤ) ^ (a₁ + v₁) * ((3 : ℤ) ^ (A₂ - A₁) * |m₂| + |m₁|)
            = (3 : ℤ) ^ (a₁ + v₁ + (A₂ - A₁)) * |m₂| + (3 : ℤ) ^ (a₁ + v₁) * |m₁| := by rw [mul_add, ← mul_assoc, ← pow_add]
          _ = (3 : ℤ) ^ (a₂ + v₂) * |m₂| + (3 : ℤ) ^ (a₁ + v₁) * |m₁| := by rw [hexp]
          _ = (3 : ℤ) ^ a₂ * ((3 : ℤ) ^ v₂ * |m₂|) + (3 : ℤ) ^ a₁ * ((3 : ℤ) ^ v₁ * |m₁|) := by rw [pow_add, pow_add]; ring
      calc (3 : ℤ) ^ (a₁ + v₁) * (2 : ℤ) ^ M₂
          ≤ (3 : ℤ) ^ (a₁ + v₁) * ((3 : ℤ) ^ (A₂ - A₁) * |m₂| + |m₁|) := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (3 : ℤ) ^ a₂ * |s₂| + (3 : ℤ) ^ a₁ * |s₁| := by rw [h1, hm1_abs, hm2_abs]
    have hm1_b := mul_le_mul_of_nonneg_left h1_scaled (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ a₁)
    have hm2_b := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ a₂)
    have h160 : 160 * (3 : ℤ) ^ (a₁ + v₁) * (2 : ℤ) ^ M₂ ≤
        ((3 : ℤ) ^ a₂ + (8 : ℤ) ^ (r₂ - r₁) * (3 : ℤ) ^ a₁) * (2 : ℤ) ^ M₂ := by
      calc 160 * (3 : ℤ) ^ (a₁ + v₁) * (2 : ℤ) ^ M₂ = 160 * ((3 : ℤ) ^ (a₁ + v₁) * (2 : ℤ) ^ M₂) := by ring
        _ ≤ 160 * ((3 : ℤ) ^ a₂ * |s₂| + (3 : ℤ) ^ a₁ * |s₁|) := mul_le_mul_of_nonneg_left hmul3 (by norm_num)
        _ = (3 : ℤ) ^ a₂ * (160 * |s₂|) + (3 : ℤ) ^ a₁ * (160 * |s₁|) := by ring
        _ ≤ (3 : ℤ) ^ a₂ * (2 : ℤ) ^ M₂ + (3 : ℤ) ^ a₁ * ((8 : ℤ) ^ (r₂ - r₁) * (2 : ℤ) ^ M₂) := add_le_add hm2_b hm1_b
        _ = ((3 : ℤ) ^ a₂ + (8 : ℤ) ^ (r₂ - r₁) * (3 : ℤ) ^ a₁) * (2 : ℤ) ^ M₂ := by ring
    have hcmp : 160 * (3 : ℤ) ^ (a₁ + v₁) ≤ (3 : ℤ) ^ a₂ + (8 : ℤ) ^ (r₂ - r₁) * (3 : ℤ) ^ a₁ :=
      le_of_mul_le_mul_right h160 h2M_pos
    by_cases hc : 80 * 3 ^ v₁ ≤ 8 ^ (r₂ - r₁)
    · exact Or.inl hc
    · right
      have hcZ : (8 : ℤ) ^ (r₂ - r₁) < 80 * (3 : ℤ) ^ v₁ := by exact_mod_cast Nat.lt_of_not_ge hc
      have h80 : 80 * (3 : ℤ) ^ (a₁ + v₁) < (3 : ℤ) ^ a₂ := by
        have h3a1 : (0 : ℤ) < (3 : ℤ) ^ a₁ := by positivity
        have hmul : (8 : ℤ) ^ (r₂ - r₁) * (3 : ℤ) ^ a₁ < 80 * (3 : ℤ) ^ v₁ * (3 : ℤ) ^ a₁ :=
          mul_lt_mul_of_pos_right hcZ h3a1
        rw [mul_assoc, ← pow_add, Nat.add_comm v₁ a₁] at hmul
        linarith
      by_contra hlt
      have h3le : (3 : ℤ) ^ a₂ ≤ (3 : ℤ) ^ (a₁ + v₁ + 3) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h27 : (3 : ℤ) ^ (a₁ + v₁ + 3) = 27 * (3 : ℤ) ^ (a₁ + v₁) := by rw [pow_add]; norm_num; ring
      nlinarith [show (1 : ℤ) ≤ (3 : ℤ) ^ (a₁ + v₁) from one_le_pow₀ (by norm_num)]

/-! ## 3. Post-Burn-In Sub-Logarithmic Bridge 1 Repair (`DE-0104`) -/

/-- Post-burn-in entry slice `r_burn L = 3 * (Nat.log 2 L + 1)` clearing `L ^ 8 < 2 ^ (3 * r + 8)`. -/
def r_burn (L : ℕ) : ℕ := 3 * (Nat.log 2 L + 1)

/-- Post-burn-in sub-logarithmic corridor depth `K_eff_burn L = L / (328053240 * (Nat.log 2 L + 1))`. -/
def K_eff_burn (L : ℕ) : ℕ := L / (328053240 * (Nat.log 2 L + 1))

/-- **`DE-0104`-Safe Post-Burn-In Effective Sub-Logarithmic Corridor Pinch:**
Restricts the corridor bound `corridorQ ≤ 20 * 8^(K_eff_burn L)` to post-burn-in slices
`r_burn L ≤ r ≤ L / 6`, eliminating `q₀ = 0` burn-in resonances cleanly. -/
def PostBurnInSubLogCorridorPinch : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ 8 →
      ∀ r : ℕ, r_burn L ≤ r → r ≤ L / 6 → IsCorridorBoundedSlice L ξ (K_eff_burn L) r

/-- Every slice `r` in `[r_burn L, L / 6]` (`164 ≤ L`) automatically clears `circDist L ξ ≤ 2 ^ (3 * r + 8)`
and `2 * circDist L ξ ≤ 2 ^ (L - 3 * r)` for all low-pass frequencies `0 < circDist L ξ < L ^ 8`. -/
lemma r_burn_clears_lowpass_q_zero {L r : ℕ} (hL : 164 ≤ L) (hr_burn : r_burn L ≤ r)
    (hr6 : r ≤ L / 6) {ξ : ZMod (2 ^ L)} (hdist : circDist L ξ < L ^ 8) :
    circDist L ξ ≤ 2 ^ (3 * r + 8) ∧ 2 * circDist L ξ ≤ 2 ^ (L - 3 * r) := by
  have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hL8 : L ^ 8 < 2 ^ (8 * (Nat.log 2 L + 1)) := by
    calc L ^ 8 < (2 ^ (Nat.log 2 L + 1)) ^ 8 := Nat.pow_lt_pow_left hL_lt (by decide)
      _ = 2 ^ (8 * (Nat.log 2 L + 1)) := by rw [← pow_mul, mul_comm]
  have h8_le : 8 * (Nat.log 2 L + 1) ≤ 3 * r + 8 := by unfold r_burn at hr_burn; omega
  have hcd_le : circDist L ξ ≤ 2 ^ (3 * r + 8) :=
    le_trans hdist.le (le_trans hL8.le (Nat.pow_le_pow_right (by decide) h8_le))
  have hpoly8 : 2 * L ^ 8 ≤ 2 ^ (L / 2) := by
    let m := L / 2
    have hm : 82 ≤ m := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
    have hL_le : L ≤ 4 * (m - 17) := by dsimp [m]; omega
    have hpow := pow_eight_le_two_pow_of_ge64 (m - 17) (by omega)
    calc 2 * L ^ 8 ≤ 2 * (4 * (m - 17)) ^ 8 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hL_le 8)
      _ = 2 ^ 17 * (m - 17) ^ 8 := by rw [mul_pow, show 4 ^ 8 = 2 ^ 16 by decide]; ring
      _ ≤ 2 ^ 17 * 2 ^ (m - 17) := Nat.mul_le_mul_left _ hpow
      _ = 2 ^ m := by rw [← pow_add, show 17 + (m - 17) = m by omega]
  have hhalf : L / 2 ≤ L - 3 * r := by omega
  have h2L8 : 2 * L ^ 8 ≤ 2 ^ (L - 3 * r) :=
    le_trans hpoly8 (Nat.pow_le_pow_right (by decide) hhalf)
  exact ⟨hcd_le, le_trans (Nat.mul_le_mul_left 2 hdist.le) h2L8⟩

private lemma acorr_pow_two_ge_linear_42 : ∀ k : ℕ, 42 ≤ k → 540 * 109351080 * (k + 1) ≤ 2 ^ k
  | 0, h => by omega
  | k + 1, h => by
      rcases eq_or_lt_of_le h with h42 | hgt
      · have hk : k = 41 := by omega
        subst hk; norm_num
      · have ih := acorr_pow_two_ge_linear_42 k (by omega)
        have hstep : (k + 2) ≤ 2 * (k + 1) := by omega
        calc 540 * 109351080 * (k + 1 + 1) ≤ 2 * (540 * 109351080 * (k + 1)) := by nlinarith
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma tiltedSliceMass_burnin_corridor_iter {L K₀ r_start : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hbdd : ∀ r : ℕ, r_start ≤ r → r ≤ L / 6 → IsCorridorBoundedSlice L ξ K₀ r) :
    ∀ J : ℕ, r_start + (2 * K₀ + 5) * J ≤ L / 6 →
      tiltedSliceMass L ξ (r_start + (2 * K₀ + 5) * J) ≤ (1 - 1 / 303753 : ℝ) ^ J := by
  intro J
  induction J with
  | zero =>
      intro _
      rw [Nat.mul_zero, Nat.add_zero, pow_zero]
      exact (tiltedSliceMass_mono ξ (Nat.zero_le r_start)).trans_eq (tiltedSliceMass_zero L ξ)
  | succ J ih =>
      intro hJ
      let B := 2 * K₀ + 5
      have hB_succ : r_start + B * (J + 1) = (r_start + B * J) + B := by ring
      have hJ' : r_start + B * J + B ≤ L / 6 := by rw [← hB_succ]; exact hJ
      have ih' := ih (by omega : r_start + B * J ≤ L / 6)
      let r₀ := r_start + B * J
      have hM_le : L / 2 ≤ L - 3 * (r₀ + 2 * K₀ + 3) := by dsimp [r₀, B] at *; omega
      have hdist_r : circDist L ξ < 2 ^ (L - 3 * (r₀ + 2 * K₀ + 3)) :=
        lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hM_le)
      have hstep := corridorQ_lyapunov_block_contraction ξ
        (by dsimp [r₀, B] at *; omega : 3 * (r₀ + 2 * K₀ + 5) ≤ L)
        hξ hdist_r (fun i hi => hbdd (r₀ + i) (by dsimp [r₀, B]; omega) (by dsimp [r₀, B] at *; omega))
      rw [show r_start + B * (J + 1) = r₀ + 2 * K₀ + 5 by dsimp [r₀, B]; ring, pow_succ']
      exact hstep.trans (mul_le_mul_of_nonneg_left ih' (by norm_num))

private lemma k_eff_burn_margin_bound {L D : ℕ} (hD_eq : Nat.log 2 L + 1 = D)
    (hlin : 540 * 109351080 * D ≤ L) :
    3 * D + (2 * (L / (328053240 * D)) + 5) * (11 * 303753 * D) ≤ L / 6 := by
  have hD_pos : 1 ≤ D := by rw [← hD_eq]; exact Nat.le_add_left 1 _
  have hd_pos : 0 < 328053240 * D := Nat.mul_pos (by decide) hD_pos
  let K := L / (328053240 * D)
  let J := 11 * 303753 * D
  have hKJ : K * (328053240 * D) ≤ L := Nat.div_mul_le_self L _
  have hKJ_scaled : 8 * (6 * (2 * K * J)) ≤ L := by
    calc 8 * (6 * (2 * K * J)) = (8 * 6 * 2 * (11 * 303753)) * (K * D) := by dsimp [J]; ring
      _ ≤ 328053240 * (K * D) := Nat.mul_le_mul_right _ (by norm_num)
      _ = K * (328053240 * D) := by ring
      _ ≤ L := hKJ
  have hrem_scaled : 8 * (6 * (3 * D + 5 * J)) ≤ 7 * L := by
    have hc : 8 * (6 * (3 + 5 * (11 * 303753))) ≤ 7 * (540 * 109351080) := by norm_num
    calc 8 * (6 * (3 * D + 5 * J)) = (8 * (6 * (3 + 5 * (11 * 303753)))) * D := by dsimp [J]; ring
      _ ≤ (7 * (540 * 109351080)) * D := Nat.mul_le_mul_right D hc
      _ = 7 * (540 * 109351080 * D) := by ring
      _ ≤ 7 * L := Nat.mul_le_mul_left 7 hlin
  have htotal8 : 8 * ((3 * D + (2 * K + 5) * J) * 6) ≤ 8 * L := by
    calc 8 * ((3 * D + (2 * K + 5) * J) * 6)
        = 8 * (6 * (2 * K * J)) + 8 * (6 * (3 * D + 5 * J)) := by ring
      _ ≤ L + 7 * L := Nat.add_le_add hKJ_scaled hrem_scaled
      _ = 8 * L := by ring
  have htotal : (3 * D + (2 * K + 5) * J) * 6 ≤ L :=
    Nat.le_of_mul_le_mul_left htotal8 (by decide : 0 < 8)
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr htotal

/-- **Post-Burn-In Sub-Logarithmic Bridge 1 Closure (`DE-0104` Repair):**
Assuming `PostBurnInSubLogCorridorPinch` only on `[r_burn L, L / 6]` (`q₀ ≠ 0` slices), closes
`cellTV = O(L⁻¹)`, `w1Dist = O(L⁻¹)`, and Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` sparsity. -/
theorem post_burnin_sublog_corridor_closes_poly_bridge1 (hpinch : PostBurnInSubLogCorridorPinch) :
    ∃ C_poly : ℝ, 0 < C_poly ∧
      (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
      (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
      (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
            (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  obtain ⟨L₀, hL0⟩ := hpinch
  obtain ⟨c₀, hc₀_pos, hspitzer⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
  let L₁ := max L₀ (2 ^ 42)
  have havg : ∀ L : ℕ, L₁ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ 8 →
      swap3Avg L ξ ≤ (1 / c₀) / (L : ℝ) ^ 9 := by
    intro L hL ξ hξ hdist
    have hL0' : L₀ ≤ L := le_trans (le_max_left _ _) hL
    have hL42 : 2 ^ 42 ≤ L := le_trans (le_max_right _ _) hL
    have hL160 : 160 ≤ L := le_trans (by norm_num : 160 ≤ 2 ^ 42) hL42
    have hL_pos : 1 ≤ L := by omega
    have hdist_half : circDist L ξ < 2 ^ (L / 2) := lt_of_lt_of_le hdist (poly8_le_half_pow_lyap hL160)
    have hlog42 : 42 ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hL42
    have hlin_L : 540 * 109351080 * (Nat.log 2 L + 1) ≤ L :=
      le_trans (acorr_pow_two_ge_linear_42 (Nat.log 2 L) hlog42) (Nat.pow_log_le_self 2 (by omega))
    let K := K_eff_burn L
    let B := 2 * K + 5
    let J := 11 * 303753 * (Nat.log 2 L + 1)
    have hJ_bound : r_burn L + B * J ≤ L / 6 := k_eff_burn_margin_bound rfl hlin_L
    have hmass := tiltedSliceMass_burnin_corridor_iter ξ hξ hdist_half (hL0 L hL0' ξ hξ hdist) J hJ_bound
    have h3J : 3 * (r_burn L + B * J) ≤ L := by omega
    have htilted_le : tiltedTransferDP L ξ ≤ (1 - 1 / 303753 : ℝ) ^ J :=
      (tiltedTransferDP_le_sliceMass ξ h3J).trans hmass
    have hpow_le : (1 - 1 / 303753 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ (11 * (Nat.log 2 L + 1)) := by
      have hJ_eq : J = 303753 * (11 * (Nat.log 2 L + 1)) := by dsimp [J]; ring
      rw [hJ_eq, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) lyap_contraction_303753_le_half _
    have hL_lt_pow : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 L + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) L).le
    have hinv_le : (1 / 2 : ℝ) ^ (11 * (Nat.log 2 L + 1)) ≤ 1 / (L : ℝ) ^ 11 := by
      have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      have hdiv1 : (1 / 2 : ℝ) ^ (Nat.log 2 L + 1) ≤ 1 / (L : ℝ) := by
        rw [div_pow, one_pow, one_div, one_div]
        exact inv_anti₀ hLr hL_lt_pow
      rw [mul_comm 11, pow_mul]
      simpa [one_div, inv_pow] using pow_le_pow_left₀ (by positivity) hdiv1 11
    have hsp := hspitzer L hL_pos
    have h2H_pos : 0 < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
    have hB_pos : 0 < ((SwapHypercubeCore.ballotWords L).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hsp
    have hdp_le : swap3TransferDP L ξ ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (1 / (L : ℝ) ^ 11) :=
      (swap3TransferDP_le_two_pow_binEntropy_mul_tilted hL_pos ξ).trans
        (mul_le_mul_of_nonneg_left (htilted_le.trans (hpow_le.trans hinv_le)) h2H_pos.le)
    have hlow_inv : (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ ≤
        ((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hB_pos (by positivity)]
      rw [div_le_iff₀ (show (0 : ℝ) < (L : ℝ) * Real.sqrt (L : ℝ) by positivity)] at hsp
      linarith only [hsp]
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hsq_le : (L : ℝ) * Real.sqrt (L : ℝ) ≤ (L : ℝ) ^ 2 := by
      have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      nlinarith only [Real.sqrt_nonneg (L : ℝ), Real.mul_self_sqrt hLr_pos.le, h1L]
    calc swap3Avg L ξ = swap3TransferDP L ξ * (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ := by
          rw [swap3Avg_eq_transfer_dp, div_eq_mul_inv]
      _ ≤ ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (1 / (L : ℝ) ^ 11)) *
            (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) :=
          mul_le_mul hdp_le hlow_inv (inv_nonneg.mpr hB_pos.le) (by positivity)
      _ = ((L : ℝ) * Real.sqrt (L : ℝ) / c₀) * (1 / (L : ℝ) ^ 11) := by
          field_simp [hc₀_pos.ne', h2H_pos.ne']
      _ ≤ ((L : ℝ) ^ 2 / c₀) * (1 / (L : ℝ) ^ 11) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq_le hc₀_pos.le) (by positivity)
      _ = (1 / c₀) / (L : ℝ) ^ 9 := by field_simp [hLr_pos.ne']
  exact poly_band_closes_of_swap3Avg_inv_nine (by positivity) L₁ havg

end CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore

-- APAF Bioinformatics | AsymmetricCorridorDisjointnessAndBurnInCore.lean | Approved | 2026-12-12
