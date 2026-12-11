/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore

/-!
# Deterministic Crossing & `Class C / Class S` Dichotomy (`Step 4A`)

Formalises the deterministic arithmetic crossing barriers and Cramér `3`-step supermartingale
dichotomy on `tiltedStepMat` (`DoobSuffixAndMeanderLowerBoundCore`):

1. **`same_slice_bad27_interblock_gap_ge_six`:** Inside the `1 / 20` box `20 * |s| ≤ 2^(L - 3*r)`,
   distinct `q`-lines on slice `r` are separated by `Δa ≥ 3`, and `27 ∣ s₁` forces `a₁ + 6 ≤ a₂`.
2. **`tiltedThreeStepMat` & `b3_qjump_forces_annulus_and_next_step_exit`:** For `b ≤ 2` inside
   `1 / 20`, no `q`-line jump occurs (`3^b * s₁(b) = s₀`); if `b = 3` jumps `q`-lines, then
   `45 * |s₁(3)| ≥ 2^(L - 3*(r + 1))` and its `b' = 0` child exits the `1 / 20` box.
3. **`IsStubbornState`, `classC_three_step_cramer_contraction`, & `classS_potential_shrink_eight`:**
   Every cushioned state `(r, a)` outside `IsStubbornState` contracts its `3`-step Cramér sum by
   at least `1 / 101250`, while every `IsStubbornState` keeps `3^b * s₁(b) = s₀` across all
   `b ≤ 3` and shrinks `corridorQ` by factor at least `8` (`8 * 3^b`).
   run cap) and unconditional `κ = 9` linear-form run cap for pure-power `{2, 3}` cofactors.
-/

namespace CollatzAnalytic.DeterministicCrossingCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore

private instance instNeZeroTwoPowDCCP (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

private lemma abs_nonneg_mul (c x : ℤ) (hc : 0 ≤ c) : |c * x| = c * |x| := by
  rw [abs_mul, abs_of_nonneg hc]

private lemma abs_sub_mul_le (a b c : ℤ) (hc : 0 ≤ c) : |a - c * b| ≤ |a| + c * |b| := by
  calc |a - c * b| ≤ |a| + |c * b| := abs_sub _ _
    _ = |a| + c * |b| := by rw [abs_nonneg_mul c b hc]

private lemma dvd_two_pow_eq_zero_of_abs_lt {M : ℕ} {x : ℤ}
    (hdvd : (2 : ℤ) ^ M ∣ x) (hlt : |x| < (2 : ℤ) ^ M) : x = 0 := by
  rcases hdvd with ⟨m, hm⟩
  by_cases hm0 : m = 0
  · rw [hm, hm0, mul_zero]
  · exfalso
    have h2p : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
    have hge : (2 : ℤ) ^ M ≤ |x| := by
      rw [hm, abs_mul, abs_of_pos h2p]
      exact le_mul_of_one_le_right h2p.le (Int.one_le_abs hm0)
    linarith

/-! ## 1. Projection Congruence & Same-Slice `Δa ≥ 3` / `Δa ≥ 6` Crossing Barriers -/

lemma proj3Residue_cast_mul_three_pow {L r a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (ξ : ZMod (2 ^ L)) :
    (3 : ZMod (2 ^ (L - 3 * r))) ^ (a₂ - a₁) * proj3Residue L ξ r a₂ = proj3Residue L ξ r a₁ := by
  let M := L - 3 * r
  let f := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M))
  unfold proj3Residue
  change ((3 : ZMod (2 ^ M)) ^ (a₂ - a₁)) * f (ξ * (inv3ZMod L) ^ (a₂ + 1)) =
    f (ξ * (inv3ZMod L) ^ (a₁ + 1))
  rw [map_mul, map_mul, map_pow, map_pow, threeStep_castHom_inv3 (Nat.sub_le L (3 * r))]
  have hexp : a₂ + 1 = (a₂ - a₁) + (a₁ + 1) := by omega
  calc (3 : ZMod (2 ^ M)) ^ (a₂ - a₁) * (f ξ * (inv3ZMod M) ^ (a₂ + 1))
      = (f ξ * (inv3ZMod M) ^ (a₁ + 1)) *
          ((3 : ZMod (2 ^ M)) ^ (a₂ - a₁) * (inv3ZMod M) ^ (a₂ - a₁)) := by rw [hexp, pow_add]; ring
    _ = f ξ * (inv3ZMod M) ^ (a₁ + 1) := by rw [inv3_pow_cancel, mul_one]

private lemma same_slice_srem_dvd {L r a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (ξ : ZMod (2 ^ L)) :
    (2 : ℤ) ^ (L - 3 * r) ∣
      srem (L - 3 * r) (proj3Residue L ξ r a₁) -
        (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂) := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (L - 3 * r))).mp ?_
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, srem_cast_zmod, srem_cast_zmod,
    proj3Residue_cast_mul_three_pow ha ξ, sub_self]

lemma small_srem_distinct_qline_gap_ge_three {L r a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (ξ : ZMod (2 ^ L))
    (h1 : 20 * |srem (L - 3 * r) (proj3Residue L ξ r a₁)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (h2 : 20 * |srem (L - 3 * r) (proj3Residue L ξ r a₂)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (hdiff : srem (L - 3 * r) (proj3Residue L ξ r a₁) ≠
      (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂)) :
    a₁ + 3 ≤ a₂ := by
  let M := L - 3 * r
  let s₁ := srem M (proj3Residue L ξ r a₁)
  let s₂ := srem M (proj3Residue L ξ r a₂)
  rcases same_slice_srem_dvd ha ξ with ⟨m, hm⟩
  have hm_ne : m ≠ 0 := fun h0 => by subst h0; apply hdiff; linarith
  have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
  have hdiff_abs : (2 : ℤ) ^ M ≤ |s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂| := by
    rw [hm, abs_mul, abs_of_pos h2M_pos]; exact le_mul_of_one_le_right h2M_pos.le (Int.one_le_abs hm_ne)
  have htri := abs_sub_mul_le s₁ s₂ ((3 : ℤ) ^ (a₂ - a₁)) (by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a₂ - a₁))
  have h19 : (19 : ℤ) ≤ (3 : ℤ) ^ (a₂ - a₁) := by nlinarith
  by_contra hlt
  have h3le : (3 : ℤ) ^ (a₂ - a₁) ≤ 9 := le_trans (pow_le_pow_right₀ (by norm_num) (by omega : a₂ - a₁ ≤ 2)) (by norm_num)
  omega

/-- On any fixed slice `r`, a `27 ∣ s₁` point inside `1 / 20` is separated from any distinct
higher `q`-line point `a₂` (`a₁ ≤ a₂`) inside `1 / 20` by `a₁ + 6 ≤ a₂`. -/
theorem same_slice_bad27_interblock_gap_ge_six {L r a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (ξ : ZMod (2 ^ L))
    (h1 : 20 * |srem (L - 3 * r) (proj3Residue L ξ r a₁)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (h2 : 20 * |srem (L - 3 * r) (proj3Residue L ξ r a₂)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (hdiff : srem (L - 3 * r) (proj3Residue L ξ r a₁) ≠
      (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂))
    (hdvd27 : (27 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a₁)) :
    a₁ + 6 ≤ a₂ := by
  let M := L - 3 * r
  let s₁ := srem M (proj3Residue L ξ r a₁)
  let s₂ := srem M (proj3Residue L ξ r a₂)
  have ha3 : a₁ + 3 ≤ a₂ := small_srem_distinct_qline_gap_ge_three ha ξ h1 h2 hdiff
  rcases same_slice_srem_dvd ha ξ with ⟨m, hm⟩
  have hm_ne : m ≠ 0 := fun h0 => by subst h0; apply hdiff; linarith
  have hdvd3_rhs : (27 : ℤ) ∣ (3 : ℤ) ^ (a₂ - a₁) * s₂ :=
    dvd_mul_of_dvd_left ⟨(3 : ℤ) ^ (a₂ - a₁ - 3), by
      rw [show (27 : ℤ) = (3 : ℤ) ^ 3 by norm_num, ← pow_add]; congr 1; omega⟩ s₂
  have hdvd_prod : (27 : ℤ) ∣ (2 : ℤ) ^ M * m := by
    have hsub : s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂ = (2 : ℤ) ^ M * m := hm
    rw [← hsub]; exact dvd_sub hdvd27 hdvd3_rhs
  have hdvd_nat : 27 ∣ 2 ^ M * m.natAbs := by
    have hnat : (27 : ℤ) ∣ (((2 ^ M * m.natAbs : ℕ) : ℤ)) := by
      simpa [Int.natAbs_mul] using Int.dvd_natAbs.mpr hdvd_prod
    exact_mod_cast hnat
  have hm_ge27 : (27 : ℤ) ≤ |m| := by
    have hnat := Nat.le_of_dvd (Int.natAbs_pos.mpr hm_ne)
      ((((by decide : Nat.Coprime 27 2)).pow_right M).dvd_of_dvd_mul_left hdvd_nat)
    rw [← Int.natCast_natAbs m]; exact_mod_cast hnat
  have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
  have hdiff_abs : (27 : ℤ) * (2 : ℤ) ^ M ≤ |s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂| := by
    rw [hm, abs_mul, abs_of_pos h2M_pos]
    linarith [mul_le_mul_of_nonneg_left hm_ge27 h2M_pos.le]
  have htri := abs_sub_mul_le s₁ s₂ ((3 : ℤ) ^ (a₂ - a₁)) (by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a₂ - a₁))
  have h539 : (539 : ℤ) ≤ (3 : ℤ) ^ (a₂ - a₁) := by nlinarith
  by_contra hlt
  have h3le : (3 : ℤ) ^ (a₂ - a₁) ≤ 243 := le_trans (pow_le_pow_right₀ (by norm_num) (by omega : a₂ - a₁ ≤ 5)) (by norm_num)
  omega

/-! ## 2. Composed `3`-Step Cramér Kernel `tiltedThreeStepMat` & Crossing Jumps -/

/-- Composed `3`-step Cramér-tilted kernel from `(r₀, a₀)` to `(r₀ + 3, a₃)`. -/
noncomputable def tiltedThreeStepMat (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ a₀ a₃ : ℕ) : ℝ :=
  ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1),
    ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1),
      tiltedStepMat L ξ r₀ a₀ a₁ * tiltedStepMat L ξ (r₀ + 1) a₁ a₂ *
        tiltedStepMat L ξ (r₀ + 2) a₂ a₃

lemma tiltedThreeStepMat_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ a₀ a₃ : ℕ) :
    0 ≤ tiltedThreeStepMat L ξ r₀ a₀ a₃ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (tiltedStepMat_nonneg L ξ _ _ _) (tiltedStepMat_nonneg L ξ _ _ _))
      (tiltedStepMat_nonneg L ξ _ _ _)

private lemma tiltedDPBlock_succ_eq (L : ℕ) (ξ : ZMod (2 ^ L)) (k a' : ℕ) :
    tiltedDPBlock L ξ (k + 1) a' =
      ∑ a ∈ Finset.range (3 * k + 1), tiltedDPBlock L ξ k a * tiltedStepMat L ξ k a a' := rfl

theorem tiltedDPBlock_add_three (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ a₃ : ℕ) :
    tiltedDPBlock L ξ (r₀ + 3) a₃ =
      ∑ a₀ ∈ Finset.range (3 * r₀ + 1),
        tiltedDPBlock L ξ r₀ a₀ * tiltedThreeStepMat L ξ r₀ a₀ a₃ := by
  conv_lhs =>
    rw [show r₀ + 3 = (r₀ + 2) + 1 by omega, tiltedDPBlock_succ_eq]
    arg 2; ext a₂; rw [tiltedDPBlock_succ_eq]; arg 1; arg 2; ext a₁; rw [tiltedDPBlock_succ_eq]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  unfold tiltedThreeStepMat
  simp_rw [Finset.mul_sum, mul_assoc]

theorem tiltedThreeStepMat_row_sum_le_one (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ a₀ S : ℕ) :
    ∑ a₃ ∈ Finset.range S, tiltedThreeStepMat L ξ r₀ a₀ a₃ ≤ 1 := by
  unfold tiltedThreeStepMat; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
  calc ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1),
        ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), ∑ a₃ ∈ Finset.range S,
          tiltedStepMat L ξ r₀ a₀ a₁ * tiltedStepMat L ξ (r₀ + 1) a₁ a₂ *
            tiltedStepMat L ξ (r₀ + 2) a₂ a₃
      = ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1), tiltedStepMat L ξ r₀ a₀ a₁ *
          ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), tiltedStepMat L ξ (r₀ + 1) a₁ a₂ *
            ∑ a₃ ∈ Finset.range S, tiltedStepMat L ξ (r₀ + 2) a₂ a₃ := by
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_; simp_rw [mul_assoc, Finset.mul_sum]
    _ ≤ ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1), tiltedStepMat L ξ r₀ a₀ a₁ *
          ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), tiltedStepMat L ξ (r₀ + 1) a₁ a₂ * 1 := by
          refine Finset.sum_le_sum fun a₁ _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a₂ _ => mul_le_mul_of_nonneg_left
              (tiltedStepMat_row_sum_le_one L S ξ (r₀ + 2) a₂) (tiltedStepMat_nonneg L ξ (r₀ + 1) a₁ a₂))
            (tiltedStepMat_nonneg L ξ r₀ a₀ a₁)
    _ ≤ ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1), tiltedStepMat L ξ r₀ a₀ a₁ * 1 := by
          refine Finset.sum_le_sum fun a₁ _ => mul_le_mul_of_nonneg_left
            (by simpa only [mul_one] using tiltedStepMat_row_sum_le_one L (3 * (r₀ + 2) + 1) ξ (r₀ + 1) a₁)
            (tiltedStepMat_nonneg L ξ r₀ a₀ a₁)
    _ ≤ 1 := by simpa only [mul_one] using tiltedStepMat_row_sum_le_one L (3 * (r₀ + 1) + 1) ξ r₀ a₀

lemma proj3Residue_step_congruence {L r a b : ℕ} (hrL1 : 3 * (r + 1) ≤ L) (ξ : ZMod (2 ^ L)) :
    (2 : ℤ) ^ (L - 3 * (r + 1)) ∣
      srem (L - 3 * r) (proj3Residue L ξ r a) -
        (3 : ℤ) ^ b * srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + b)) := by
  let M₀ := L - 3 * r
  let M₁ := L - 3 * (r + 1)
  have hM1_le : M₁ ≤ M₀ := by dsimp [M₀, M₁]; omega
  let f : ZMod (2 ^ M₀) →+* ZMod (2 ^ M₁) := ZMod.castHom (pow_dvd_pow 2 hM1_le) (ZMod (2 ^ M₁))
  let g₀ := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M₀))
  let g₁ := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * (r + 1)))) (ZMod (2 ^ M₁))
  have hcomp : f.comp g₀ = g₁ := ZMod.castHom_comp (pow_dvd_pow 2 hM1_le) (pow_dvd_pow 2 (Nat.sub_le L (3 * r)))
  have hinv₁ := threeStep_castHom_inv3 (Nat.sub_le L (3 * (r + 1)))
  have hcast_eq : f (proj3Residue L ξ r a) =
      (3 : ZMod (2 ^ M₁)) ^ b * proj3Residue L ξ (r + 1) (a + b) := by
    unfold proj3Residue
    have hfg : f (g₀ (ξ * (inv3ZMod L) ^ (a + 1))) = g₁ (ξ * (inv3ZMod L) ^ (a + 1)) :=
      congrArg (fun φ => φ (ξ * (inv3ZMod L) ^ (a + 1))) hcomp
    rw [show ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M₀)) = g₀ from rfl,
      show ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * (r + 1)))) (ZMod (2 ^ M₁)) = g₁ from rfl,
      hfg, map_mul, map_mul, map_pow, map_pow, hinv₁]
    have hexp : a + b + 1 = b + (a + 1) := by omega
    calc g₁ ξ * (inv3ZMod M₁) ^ (a + 1)
        = ((3 : ZMod (2 ^ M₁)) ^ b * (inv3ZMod M₁) ^ b) * (g₁ ξ * (inv3ZMod M₁) ^ (a + 1)) := by
            rw [inv3_pow_cancel, one_mul]
      _ = (3 : ZMod (2 ^ M₁)) ^ b * (g₁ ξ * (inv3ZMod M₁) ^ (a + b + 1)) := by rw [hexp, pow_add]; ring
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ M₁)).mp ?_
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have hL_cast : ((srem M₀ (proj3Residue L ξ r a) : ℤ) : ZMod (2 ^ M₁)) = f (proj3Residue L ξ r a) := by
    calc ((srem M₀ (proj3Residue L ξ r a) : ℤ) : ZMod (2 ^ M₁))
        = f ((srem M₀ (proj3Residue L ξ r a) : ℤ) : ZMod (2 ^ M₀)) := (map_intCast f _).symm
      _ = f (proj3Residue L ξ r a) := by rw [srem_cast_zmod]
  rw [hL_cast, hcast_eq, srem_cast_zmod, sub_self]

lemma small_srem_no_qjump_of_le_two {L r a b : ℕ} (hrL1 : 3 * (r + 1) ≤ L) (hb : b ≤ 2)
    (ξ : ZMod (2 ^ L))
    (h0 : 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (h1 : 20 * |srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + b))| ≤
      (2 : ℤ) ^ (L - 3 * (r + 1))) :
    (3 : ℤ) ^ b * srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + b)) =
      srem (L - 3 * r) (proj3Residue L ξ r a) := by
  let M₁ := L - 3 * (r + 1)
  have h2pow : (2 : ℤ) ^ (L - 3 * r) = 8 * (2 : ℤ) ^ M₁ := by
    rw [show L - 3 * r = M₁ + 3 by dsimp [M₁]; omega, pow_add]; ring
  have h3b : (3 : ℤ) ^ b ≤ 9 := le_trans (pow_le_pow_right₀ (by norm_num) hb) (by norm_num)
  let s₀ := srem (L - 3 * r) (proj3Residue L ξ r a)
  let s₁ := srem M₁ (proj3Residue L ξ (r + 1) (a + b))
  have htri := abs_sub_mul_le s₀ s₁ ((3 : ℤ) ^ b) (by positivity)
  have h9s1 := mul_le_mul h3b h1 (by positivity) (by norm_num)
  have hdiff_lt : |s₀ - (3 : ℤ) ^ b * s₁| < (2 : ℤ) ^ M₁ := by
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ M₁ := by positivity
    nlinarith
  exact (eq_of_sub_eq_zero (dvd_two_pow_eq_zero_of_abs_lt
    (proj3Residue_step_congruence (b := b) hrL1 ξ) hdiff_lt)).symm

private lemma b3_qjump_arith_aux {M₀ M₁ M₂ s₀ s₁ s₂ : ℤ}
    (hM1 : M₀ = 8 * M₁) (hM2 : M₁ = 8 * M₂) (_hM1_pos : 0 < M₁) (hM2_pos : 0 < M₂)
    (h0 : 20 * |s₀| ≤ M₀) (h1 : 20 * |s₁| ≤ M₁) (hs2_le : 2 * |s₂| ≤ M₂)
    (hm1 : M₁ ≤ |s₀ - 27 * s₁|) (htri1 : |s₀ - 27 * s₁| ≤ |s₀| + 27 * |s₁|)
    (hdvd2 : M₂ ∣ s₁ - s₂) :
    M₁ ≤ 45 * |s₁| ∧ s₂ = s₁ ∧ M₂ < 20 * |s₂| := by
  have hann : M₁ ≤ 45 * |s₁| := by linarith
  have hs12_diff : |s₁ - s₂| < M₂ := by
    have htri2 : |s₁ - s₂| ≤ |s₁| + |s₂| := abs_sub _ _
    linarith
  rcases hdvd2 with ⟨m₂, hm₂⟩
  have hm2_0 : m₂ = 0 := by
    by_contra hne
    have hge := le_mul_of_one_le_right hM2_pos.le (Int.one_le_abs hne)
    rw [← abs_of_pos hM2_pos, ← abs_mul, ← hm₂, abs_of_pos hM2_pos] at hge
    linarith
  have hs2_eq : s₂ = s₁ := by rw [hm2_0, mul_zero] at hm₂; exact (eq_of_sub_eq_zero hm₂).symm
  exact ⟨hann, hs2_eq, by rw [hs2_eq]; linarith⟩

/-- If `b = 3` jumps `q`-lines inside `1 / 20`, then `45 * |s₁(3)| ≥ 2^(L - 3*(r + 1))` and its
`b' = 0` child exits the `1 / 20` box (`20 * |s₂(0)| > 2^(L - 3*(r + 2))`). -/
theorem b3_qjump_forces_annulus_and_next_step_exit {L r a : ℕ} (hrL2 : 3 * (r + 2) ≤ L)
    (ξ : ZMod (2 ^ L))
    (h0 : 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (h1 : 20 * |srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + 3))| ≤
      (2 : ℤ) ^ (L - 3 * (r + 1)))
    (hjump : 27 * srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + 3)) ≠
      srem (L - 3 * r) (proj3Residue L ξ r a)) :
    let M₁ := L - 3 * (r + 1)
    let M₂ := L - 3 * (r + 2)
    let s₁ := srem M₁ (proj3Residue L ξ (r + 1) (a + 3))
    let s₂ := srem M₂ (proj3Residue L ξ (r + 2) (a + 3))
    (2 : ℤ) ^ M₁ ≤ 45 * |s₁| ∧ s₂ = s₁ ∧ (2 : ℤ) ^ M₂ < 20 * |s₂| := by
  intro M₁ M₂ s₁ s₂
  let s₀ := srem (L - 3 * r) (proj3Residue L ξ r a)
  have hM1 : (2 : ℤ) ^ (L - 3 * r) = 8 * (2 : ℤ) ^ M₁ := by
    rw [show L - 3 * r = M₁ + 3 by dsimp [M₁]; omega, pow_add]; ring
  have hM2 : (2 : ℤ) ^ M₁ = 8 * (2 : ℤ) ^ M₂ := by
    rw [show M₁ = M₂ + 3 by dsimp [M₁, M₂]; omega, pow_add]; ring
  rcases proj3Residue_step_congruence (r := r) (a := a) (b := 3) (by omega) ξ with ⟨m, hm⟩
  have hm_ne : m ≠ 0 := fun h0m => by subst h0m; apply hjump; linarith
  have hM1_pos : (0 : ℤ) < (2 : ℤ) ^ M₁ := by positivity
  have hm1 : (2 : ℤ) ^ M₁ ≤ |s₀ - 27 * s₁| := by
    have hge := le_mul_of_one_le_right hM1_pos.le (Int.one_le_abs hm_ne)
    change (2 : ℤ) ^ M₁ ≤ |s₀ - (3 : ℤ) ^ 3 * s₁|
    rw [hm, abs_mul, abs_of_pos hM1_pos]; exact hge
  have hdvd2 := proj3Residue_step_congruence (r := r + 1) (a := a + 3) (b := 0) hrL2 ξ
  simp only [pow_zero, one_mul, Nat.add_zero, show r + 1 + 1 = r + 2 by omega] at hdvd2
  exact b3_qjump_arith_aux hM1 hM2 hM1_pos (by positivity) h0 h1
    (abs_two_mul_srem_le M₂ (proj3Residue L ξ (r + 2) (a + 3))) hm1
    (abs_sub_mul_le s₀ s₁ 27 (by norm_num)) hdvd2

/-! ## 3. `IsStubbornState`, `Class C` Contraction (`≤ 1 - 1/101250`), & `Class S` Shrink (`8x`) -/

/-- `Class S` ("Stubborn") state: cushioned interior `3`-step block deep inside `1 / 160`
with `81 ∣ s₀` and aligned `b = 3` residue `27 * s₁(3) = s₀` inside `1 / 20`. -/
def IsStubbornState (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) : Prop :=
  let s₀ := srem (L - 3 * r) (proj3Residue L ξ r a)
  let s₁_3 := srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + 3))
  IsThreeStepCushioned r a ∧ 160 * |s₀| ≤ (2 : ℤ) ^ (L - 3 * r) ∧ (81 : ℤ) ∣ s₀ ∧
    27 * s₁_3 = s₀ ∧ 20 * |s₁_3| ≤ (2 : ℤ) ^ (L - 3 * (r + 1))

/-- Potential `corridorQ L r s = 2^(L - 3*r) * 9^(v₃(|s|)) / |s|`. -/
noncomputable def corridorQ (L r : ℕ) (s : ℤ) : ℝ :=
  (2 : ℝ) ^ (L - 3 * r) * (9 : ℝ) ^ padicValNat 3 s.natAbs / (s.natAbs : ℝ)

private lemma tiltedStepMat_diag_eq {L r a : ℕ} (hcush : IsThreeStepCushioned r a)
    (ξ : ZMod (2 ^ L)) :
    tiltedStepMat L ξ r a a = cramerQ0 ^ 3 := by
  unfold IsThreeStepCushioned at hcush
  have h1 : 2 ^ (3 * r + 1) < 3 ^ a := lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) hcush
  have h2 : 2 ^ (3 * r + 2) < 3 ^ a := lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) hcush
  have h3 : 2 ^ (3 * r + 3) < 3 ^ a := lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) hcush
  have hv : blockValid3 r a false false false = true := by unfold blockValid3; simp [h1, h2, h3]
  unfold tiltedStepMat tiltedBlockWeight blockWeight bitWeight3
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hbf : (if false = true then 1 else 0) = 0 := rfl
  simp only [hbf, hv]; norm_num

private lemma tiltedStepMat_top_eq {L r a : ℕ} (hcush : IsThreeStepCushioned r a)
    (ξ : ZMod (2 ^ L)) :
    tiltedStepMat L ξ r a (a + 3) = cramerP0 ^ 3 := by
  unfold IsThreeStepCushioned at hcush
  have h1 : 2 ^ (3 * r + 1) < 3 ^ (a + 1) :=
    lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
      (lt_trans hcush (Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega)))
  have h2 : 2 ^ (3 * r + 2) < 3 ^ (a + 1 + 1) :=
    lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
      (lt_trans hcush (Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega)))
  have h3 : 2 ^ (3 * r + 3) < 3 ^ (a + 1 + 1 + 1) :=
    lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
      (lt_trans hcush (Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega)))
  have hv : blockValid3 r a true true true = true := by unfold blockValid3; simp [h1, h2, h3]
  unfold tiltedStepMat tiltedBlockWeight blockWeight bitWeight3
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hbf : (if false = true then 1 else 0) = 0 := rfl
  simp only [hbf, hv]; norm_num

private lemma tilted_weighted_drop_le {I : Finset ℕ} {i₀ : ℕ} (hi₀ : i₀ ∈ I)
    {w f : ℕ → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i ∈ I, w i ≤ 1)
    (hf_le : ∀ i, f i ≤ 1) {δ : ℝ} (hdrop : f i₀ ≤ 1 - δ) :
    ∑ i ∈ I, w i * f i ≤ 1 - δ * w i₀ := by
  have hle : ∀ i ∈ I, w i * f i ≤ w i - if i = i₀ then δ * w i₀ else 0 := fun i _ => by
    by_cases heq : i = i₀
    · subst heq; simp only [↓reduceIte]; nlinarith [hw_nn i]
    · simp only [heq, ↓reduceIte, sub_zero]; exact mul_le_of_le_one_right (hw_nn i) (hf_le i)
  calc ∑ i ∈ I, w i * f i
      ≤ ∑ i ∈ I, (w i - if i = i₀ then δ * w i₀ else 0) := Finset.sum_le_sum hle
    _ = (∑ i ∈ I, w i) - ∑ i ∈ I, (if i = i₀ then δ * w i₀ else 0) := Finset.sum_sub_distrib _ _
    _ = (∑ i ∈ I, w i) - δ * w i₀ := by congr 1; rw [Finset.sum_eq_single i₀] <;> simp_all
    _ ≤ 1 - δ * w i₀ := by linarith

private lemma step_drop_of_good {L : ℕ} (ξ : ZMod (2 ^ L)) {r a S : ℕ} (hrL : 3 * r < L)
    (hcush : IsMeanderCushionedInterior r a)
    {R : ℕ → ℝ} (hR_le : ∀ x, R x ≤ 1)
    (hgood : ¬ ((3 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a)) ∨
      (2 : ℤ) ^ (L - 3 * r) < 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)|) :
    ∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x * R x ≤ 1 - 1 / 750 := by
  have hrow := tiltedStepMat_cushioned_le_749_div_750 (S := S) hrL hcush ξ hgood
  calc ∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x * R x
      ≤ ∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hR_le x) (tiltedStepMat_nonneg L ξ r a x)
    _ ≤ 1 - 1 / 750 := by simp_rw [mul_one]; linarith

/-- **Class C `3`-Step Contraction:** Every cushioned state `(r, a)` (`a ≤ 3 * r`, `3 * (r + 2) < L`)
outside `IsStubbornState` contracts its `3`-step Cramér row sum strictly below `1 - 1 / 101250`. -/
theorem classC_three_step_cramer_contraction {L r a S : ℕ} (ξ : ZMod (2 ^ L))
    (hrL2 : 3 * (r + 2) < L) (ha : a ≤ 3 * r) (hcush : IsThreeStepCushioned r a)
    (hnstub : ¬ IsStubbornState L ξ r a) :
    ∑ a₃ ∈ Finset.range S, tiltedThreeStepMat L ξ r a a₃ ≤ 1 - 1 / 101250 := by
  let M₀ := L - 3 * r; let M₁ := L - 3 * (r + 1)
  let s₀ := srem M₀ (proj3Residue L ξ r a)
  let s₁_3 := srem M₁ (proj3Residue L ξ (r + 1) (a + 3))
  have hcush_shift : ∀ r' a', r' ≤ r + 2 → a ≤ a' → IsMeanderCushionedInterior r' a' := fun r' a' hr' ha' => by
    unfold IsMeanderCushionedInterior; unfold IsThreeStepCushioned at hcush
    have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 3 * r' + 2 ≤ 3 * (r + 2) + 2 by omega)
    have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) ha'; omega
  let R₂ : ℕ → ℝ := fun a₂ => ∑ a₃ ∈ Finset.range S, tiltedStepMat L ξ (r + 2) a₂ a₃
  let R₁ : ℕ → ℝ := fun a₁ => ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), tiltedStepMat L ξ (r + 1) a₁ a₂ * R₂ a₂
  have hR₂_le : ∀ a₂, R₂ a₂ ≤ 1 := fun a₂ => tiltedStepMat_row_sum_le_one L S ξ (r + 2) a₂
  have hR₁_le : ∀ a₁, R₁ a₁ ≤ 1 := fun a₁ => by
    calc R₁ a₁ ≤ ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), tiltedStepMat L ξ (r + 1) a₁ a₂ * 1 :=
          Finset.sum_le_sum fun a₂ _ => mul_le_mul_of_nonneg_left (hR₂_le a₂) (tiltedStepMat_nonneg L ξ (r + 1) a₁ a₂)
      _ ≤ 1 := by simp_rw [mul_one]; exact tiltedStepMat_row_sum_le_one L (3 * (r + 2) + 1) ξ (r + 1) a₁
  have hsum_eq : ∑ a₃ ∈ Finset.range S, tiltedThreeStepMat L ξ r a a₃ =
      ∑ a₁ ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a₁ * R₁ a₁ := by
    unfold tiltedThreeStepMat; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
    dsimp [R₂]; simp_rw [mul_assoc, Finset.mul_sum]
  rw [hsum_eq]
  have hp3 : (1 / 5 : ℝ) < cramerP0 ^ 3 := by
    have : (3 / 5 : ℝ) ^ 3 < cramerP0 ^ 3 := pow_lt_pow_left₀ cramerP0_bounds.1 (by norm_num) (by decide); linarith
  have hq3 : (1 / 27 : ℝ) < cramerQ0 ^ 3 := by
    have : (1 / 3 : ℝ) ^ 3 < cramerQ0 ^ 3 := pow_lt_pow_left₀ cramerQ0_bounds.1 (by norm_num) (by decide); linarith
  by_cases hgood0 : ¬ ((3 : ℤ) ∣ s₀) ∨ (2 : ℤ) ^ M₀ < 20 * |s₀|
  · exact le_trans (step_drop_of_good ξ (by omega) (hcush_shift r a (by omega) le_rfl) hR₁_le hgood0) (by norm_num)
  · have hs0_small : 20 * |s₀| ≤ (2 : ℤ) ^ M₀ := by by_contra h; exact hgood0 (Or.inr (lt_of_not_ge h))
    by_cases h160 : 160 * |s₀| ≤ (2 : ℤ) ^ M₀
    · have ha3_mem : a + 3 ∈ Finset.range (3 * (r + 1) + 1) := Finset.mem_range.mpr (by omega)
      have hw3_gt : (1 / 5 : ℝ) < tiltedStepMat L ξ r a (a + 3) := by rw [tiltedStepMat_top_eq hcush ξ]; exact hp3
      by_cases hs1_3_le : 20 * |s₁_3| ≤ (2 : ℤ) ^ M₁
      · by_cases hjump : 27 * s₁_3 = s₀
        · have hndvd81 : ¬ ((81 : ℤ) ∣ s₀) := fun h81 => hnstub ⟨hcush, h160, h81, hjump, hs1_3_le⟩
          have hndvd3_s1 : ¬ ((3 : ℤ) ∣ s₁_3) := fun ⟨t, ht⟩ => hndvd81 ⟨t, by rw [← hjump, ht]; ring⟩
          have hR1_drop := step_drop_of_good ξ (S := 3 * (r + 2) + 1) (by omega)
            (hcush_shift (r + 1) (a + 3) (by omega) (by omega)) hR₂_le (Or.inl hndvd3_s1)
          have hdrop0 := tilted_weighted_drop_le ha3_mem (fun a₁ => tiltedStepMat_nonneg L ξ r a a₁)
            (tiltedStepMat_row_sum_le_one L _ ξ r a) hR₁_le hR1_drop
          linarith
        · have hexit := b3_qjump_forces_annulus_and_next_step_exit (L := L) (r := r) (a := a)
            (by omega) ξ hs0_small hs1_3_le hjump
          have ha3_mem2 : a + 3 ∈ Finset.range (3 * (r + 2) + 1) := Finset.mem_range.mpr (by omega)
          have hrow2 := tiltedStepMat_cushioned_le_749_div_750 (S := S) hrL2
            (hcush_shift (r + 2) (a + 3) le_rfl (by omega)) ξ (Or.inr hexit.2.2)
          have hR2_drop' : R₂ (a + 3) ≤ 1 - 1 / 750 := by linarith
          have hcush1 : IsThreeStepCushioned (r + 1) (a + 3) := by
            unfold IsThreeStepCushioned at hcush ⊢
            have hp2 : 2 ^ (3 * (r + 1 + 2) + 2) = 8 * 2 ^ (3 * (r + 2) + 2) := by
              rw [show 3 * (r + 1 + 2) + 2 = (3 * (r + 2) + 2) + 3 by omega, pow_add]; ring
            have h3a : 3 ^ (a + 3) = 27 * 3 ^ a := by rw [pow_add]; ring
            omega
          have hw1_gt : (1 / 27 : ℝ) < tiltedStepMat L ξ (r + 1) (a + 3) (a + 3) := by
            rw [tiltedStepMat_diag_eq hcush1 ξ]; exact hq3
          have hR1_drop := tilted_weighted_drop_le ha3_mem2 (fun a₂ => tiltedStepMat_nonneg L ξ (r + 1) (a + 3) a₂)
            (tiltedStepMat_row_sum_le_one L _ ξ (r + 1) (a + 3)) hR₂_le hR2_drop'
          have hR1_drop' : R₁ (a + 3) ≤ 1 - 1 / 20250 := by linarith
          have hdrop0 := tilted_weighted_drop_le ha3_mem (fun a₁ => tiltedStepMat_nonneg L ξ r a a₁)
            (tiltedStepMat_row_sum_le_one L _ ξ r a) hR₁_le hR1_drop'
          linarith
      · have hR1_drop := step_drop_of_good ξ (S := 3 * (r + 2) + 1) (by omega)
          (hcush_shift (r + 1) (a + 3) (by omega) (by omega)) hR₂_le (Or.inr (lt_of_not_ge hs1_3_le))
        have hdrop0 := tilted_weighted_drop_le ha3_mem (fun a₁ => tiltedStepMat_nonneg L ξ r a a₁)
          (tiltedStepMat_row_sum_le_one L _ ξ r a) hR₁_le hR1_drop
        linarith
    · have ha0_mem : a ∈ Finset.range (3 * (r + 1) + 1) := Finset.mem_range.mpr (by omega)
      have hw0_gt : (1 / 27 : ℝ) < tiltedStepMat L ξ r a a := by rw [tiltedStepMat_diag_eq hcush ξ]; exact hq3
      have hs1_0_large : (2 : ℤ) ^ M₁ < 20 * |srem M₁ (proj3Residue L ξ (r + 1) a)| := by
        by_contra hle; have hle' : 20 * |srem M₁ (proj3Residue L ξ (r + 1) a)| ≤ (2 : ℤ) ^ M₁ := not_lt.mp hle
        have h0 := small_srem_no_qjump_of_le_two (b := 0) (by omega) (by omega) ξ hs0_small (by simpa only [Nat.add_zero] using hle')
        simp only [Nat.add_zero, pow_zero, one_mul] at h0
        have h2p : (2 : ℤ) ^ M₀ = 8 * (2 : ℤ) ^ M₁ := by rw [show M₀ = M₁ + 3 by dsimp [M₀, M₁]; omega, pow_add]; ring
        rw [h0] at hle'; apply h160; linarith
      have hR1_drop := step_drop_of_good ξ (S := 3 * (r + 2) + 1) (by omega)
        (hcush_shift (r + 1) a (by omega) le_rfl) hR₂_le (Or.inr hs1_0_large)
      have hdrop0 := tilted_weighted_drop_le ha0_mem (fun a₁ => tiltedStepMat_nonneg L ξ r a a₁)
        (tiltedStepMat_row_sum_le_one L _ ξ r a) hR₁_le hR1_drop
      linarith

/-- **Class S Potential Contraction (`8 * 3^b`):** At any `IsStubbornState` (`s₀ ≠ 0`), all four
children `b ∈ {0, 1, 2, 3}` keep `3^b * s₁(b) = s₀` and shrink `corridorQ` by factor `8 * 3^b ≥ 8`. -/
theorem classS_potential_shrink_eight {L r a b : ℕ} (ξ : ZMod (2 ^ L)) (hrL1 : 3 * (r + 1) ≤ L) (hb : b ≤ 3)
    (hstub : IsStubbornState L ξ r a) (hne0 : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0) :
    let s₀ := srem (L - 3 * r) (proj3Residue L ξ r a)
    let s₁ := srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + b))
    (3 : ℤ) ^ b * s₁ = s₀ ∧ s₁ ≠ 0 ∧
      8 * (3 : ℝ) ^ b * corridorQ L (r + 1) s₁ = corridorQ L r s₀ ∧ 8 * corridorQ L (r + 1) s₁ ≤ corridorQ L r s₀ := by
  intro s₀ s₁
  have h160 : 160 * |s₀| ≤ (2 : ℤ) ^ (L - 3 * r) := hstub.2.1
  have h3b_dvd81 : (3 : ℤ) ^ b ∣ 81 := by
    rw [show (81 : ℤ) = (3 : ℤ) ^ 4 by norm_num]; exact pow_dvd_pow (3 : ℤ) (by omega)
  rcases dvd_trans h3b_dvd81 hstub.2.2.1 with ⟨t, ht⟩
  have ht' : s₀ = (3 : ℤ) ^ b * t := ht
  have ht_le : |t| ≤ |s₀| := by
    rw [ht', abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ b)]
    exact le_mul_of_one_le_left (abs_nonneg t) (one_le_pow₀ (by norm_num))
  have hM : L - 3 * r = (L - 3 * (r + 1)) + 3 := by omega
  have h2pow : (2 : ℤ) ^ (L - 3 * r) = 8 * (2 : ℤ) ^ (L - 3 * (r + 1)) := by rw [hM, pow_add]; ring
  have hs1_le : 2 * |s₁| ≤ (2 : ℤ) ^ (L - 3 * (r + 1)) := abs_two_mul_srem_le _ _
  have hdiff_lt : |t - s₁| < (2 : ℤ) ^ (L - 3 * (r + 1)) := by
    have h160t : 160 * |t| ≤ 8 * (2 : ℤ) ^ (L - 3 * (r + 1)) := by
      rw [← h2pow]; exact le_trans (mul_le_mul_of_nonneg_left ht_le (by norm_num)) h160
    have h20t : 20 * |t| ≤ (2 : ℤ) ^ (L - 3 * (r + 1)) := by linarith
    have hM1_pos : (0 : ℤ) < (2 : ℤ) ^ (L - 3 * (r + 1)) := by positivity
    linarith [abs_sub t s₁]
  have hdvd_t : (2 : ℤ) ^ (L - 3 * (r + 1)) ∣ t - s₁ := by
    have hcong := proj3Residue_step_congruence (L := L) (r := r) (a := a) (b := b) hrL1 ξ
    change (2 : ℤ) ^ (L - 3 * (r + 1)) ∣ s₀ - (3 : ℤ) ^ b * s₁ at hcong
    rw [ht', ← mul_sub] at hcong
    have hnat : 2 ^ (L - 3 * (r + 1)) ∣ 3 ^ b * (t - s₁).natAbs := by
      have hcast : ((2 ^ (L - 3 * (r + 1)) : ℕ) : ℤ) ∣ ((3 ^ b * (t - s₁).natAbs : ℕ) : ℤ) := by
        simpa [Int.natAbs_mul] using Int.dvd_natAbs.mpr hcong
      exact_mod_cast hcast
    exact Int.natCast_dvd.mpr ((((by decide : Nat.Coprime 2 3)).pow _ _).dvd_of_dvd_mul_left hnat)
  have hs1_eq_t : s₁ = t := (eq_of_sub_eq_zero (dvd_two_pow_eq_zero_of_abs_lt hdvd_t hdiff_lt)).symm
  have hs_rel : (3 : ℤ) ^ b * s₁ = s₀ := by rw [hs1_eq_t, ht']
  have hs1_ne0 : s₁ ≠ 0 := fun h0 => by apply hne0; change s₀ = 0; rw [← hs_rel, h0, mul_zero]
  have hnat_eq : s₀.natAbs = 3 ^ b * s₁.natAbs := by
    have h := congrArg Int.natAbs hs_rel; rw [Int.natAbs_mul, show ((3 : ℤ) ^ b).natAbs = 3 ^ b by simp] at h; exact h.symm
  have hs1_nat_ne0 : s₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs1_ne0
  have hp3 : Nat.Prime 3 := by decide
  have hval_eq : padicValNat 3 s₀.natAbs = b + padicValNat 3 s₁.natAbs := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def, ← Nat.factorization_def s₀.natAbs hp3,
      ← Nat.factorization_def s₁.natAbs hp3, hnat_eq, Nat.factorization_mul (pow_ne_zero b (by decide)) hs1_nat_ne0,
      Finsupp.add_apply, hp3.factorization_pow, Finsupp.single_eq_same]
  have hQ_eq : 8 * (3 : ℝ) ^ b * corridorQ L (r + 1) s₁ = corridorQ L r s₀ := by
    unfold corridorQ
    have h2R : (2 : ℝ) ^ (L - 3 * r) = 8 * (2 : ℝ) ^ (L - 3 * (r + 1)) := by rw [hM, pow_add]; ring
    have h9R : (9 : ℝ) ^ padicValNat 3 s₀.natAbs = (9 : ℝ) ^ b * (9 : ℝ) ^ padicValNat 3 s₁.natAbs := by rw [hval_eq, pow_add]
    have hnatR : (s₀.natAbs : ℝ) = (3 : ℝ) ^ b * (s₁.natAbs : ℝ) := by exact_mod_cast hnat_eq
    have hs1R : (s₁.natAbs : ℝ) ≠ 0 := by exact_mod_cast hs1_nat_ne0
    have h3R : (3 : ℝ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
    have h9b : (9 : ℝ) ^ b = (3 : ℝ) ^ b * (3 : ℝ) ^ b := by
      rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]
    rw [h2R, h9R, h9b, hnatR]
    field_simp [hs1R, h3R]
  have hQ_nn : 0 ≤ corridorQ L (r + 1) s₁ := by unfold corridorQ; positivity
  exact ⟨hs_rel, hs1_ne0, hQ_eq, by rw [← hQ_eq]; have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num); nlinarith⟩

end CollatzAnalytic.DeterministicCrossingCore

-- APAF Bioinformatics | DeterministicCrossingCore.lean | Approved | 2026-12-11
