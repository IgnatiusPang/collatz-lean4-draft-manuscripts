/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CramerSupermartingaleAndStripThinningCore

/-!
# `DE-0102` Primitive-Root Resonance, `+ 9` Inter-Block Gap, & Short-Block Binomial Caps

Formalises four foundational results repairing Campaign 32's Bridge 1 checkpoint budget:

1. **`three_pow_dvd_two_pow_odd_add_one` & `primitive_root_checkpoint_total_cushioned_stubborn_lock` (`DE-0102`):**
   Proves `3^(n + 1) ∣ 2^(3^n * (2k + 1)) + 1` for all `n, k : ℕ`, forcing every cushioned state
   `a ≤ 90000` at checkpoint `r₁ = 30000` and frequency `ξ = 1` into `IsStubbornState L 1 30000 a`
   whenever `L = 3^90004 * (2k + 1) + 90000` (falsifying universal-`∀ j` in `RidoutStubbornPathBudget`).
2. **`same_slice_stubborn_interblock_gap_ge_nine`:**
   Sharpens `same_slice_bad27_interblock_gap_ge_six` inside the stubborn `1 / 160` box with `81 ∣ s₁`
   to `a₁ + 9 ≤ a₂` (`160 * 81 - 1 = 12959 > 6561 = 3^8`).
3. **`binom_90000_le_one_div_126` & `cramerBinomW_90000_sum_le_of_window_cap`:**
   Sharpens `binom_90000_le_one_div_36` unconditionally to `≤ 1 / 126`, tightens the `30000`-slice
   strip mass to `≤ 6 / 125`, and proves the unimodal window-density sum bound
   `∑_{j ∈ S} cramerBinomW 90000 j ≤ W / P + 2 * W / 125`.
4. **Unconditional Short-Block Absorption (`IsShortStubborn3`, `IsShortStubborn12`, `IsDeepStubborn16`):**
   Discharges `shortStubborn3` (`≤ 441 / 1375 < 1 / 3`) and `shortStubborn12` (`≤ 99 / 125`, so
   `6 / 125 + 99 / 125 = 21 / 25 < 1`) unconditionally without Ridout's theorem.
-/

namespace CollatzAnalytic.StubbornBlockGapAndShortBlockBinomCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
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

private instance instNeZeroTwoPowSBGB (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. `DE-0102` Primitive-Root `3`-Adic Lift & Total Cushioned Checkpoint Lock -/

private lemma z_add_one_dvd_odd_pow_add_one (z : ℤ) :
    ∀ k : ℕ, z + 1 ∣ z ^ (2 * k + 1) + 1
  | 0 => by simp
  | k + 1 => by
      rcases z_add_one_dvd_odd_pow_add_one z k with ⟨m, hm⟩
      refine ⟨z ^ 2 * m - (z - 1), ?_⟩
      have h1 : z ^ (2 * (k + 1) + 1) + 1 = z ^ 2 * (z ^ (2 * k + 1) + 1) - (z - 1) * (z + 1) := by ring
      rw [h1, hm]; ring

private lemma three_pow_dvd_two_pow_three_pow_add_one :
    ∀ n : ℕ, (3 : ℤ) ^ (n + 1) ∣ (2 : ℤ) ^ (3 ^ n) + 1
  | 0 => by decide
  | n + 1 => by
      rcases three_pow_dvd_two_pow_three_pow_add_one n with ⟨u, hu⟩
      have hpow : (2 : ℤ) ^ (3 ^ (n + 1)) = ((2 : ℤ) ^ (3 ^ n)) ^ 3 := by rw [pow_succ, pow_mul]
      let y : ℤ := (2 : ℤ) ^ (3 ^ n)
      have hy1 : y + 1 = (3 : ℤ) ^ (n + 1) * u := hu
      have hfac : y ^ 3 + 1 = (y + 1) * ((y + 1) ^ 2 - 3 * (y + 1) + 3) := by ring
      have hdvd2 : (3 : ℤ) ∣ (y + 1) ^ 2 - 3 * (y + 1) + 3 := by
        refine ⟨(3 : ℤ) ^ (2 * n + 1) * u ^ 2 - (3 : ℤ) ^ (n + 1) * u + 1, ?_⟩
        rw [hy1, show (3 : ℤ) ^ (n + 1) = (3 : ℤ) ^ n * 3 from pow_succ _ _,
          show (3 : ℤ) ^ (2 * n + 1) = ((3 : ℤ) ^ n) ^ 2 * 3 by rw [pow_succ, mul_comm 2 n, pow_mul]]
        ring
      rcases hdvd2 with ⟨v, hv⟩
      refine ⟨u * v, ?_⟩
      change (2 : ℤ) ^ (3 ^ (n + 1)) + 1 = (3 : ℤ) ^ (n + 2) * (u * v)
      rw [hpow]; calc y ^ 3 + 1 = (y + 1) * ((y + 1) ^ 2 - 3 * (y + 1) + 3) := hfac
        _ = ((3 : ℤ) ^ (n + 1) * u) * ((3 : ℤ) * v) := by rw [hv, hy1]
        _ = (3 : ℤ) ^ (n + 2) * (u * v) := by rw [pow_succ]; ring

/-- Elementary `3`-adic lifting law: `3^(n+1) ∣ 2^(3^n * (2*k + 1)) + 1` for all `n, k : ℕ`. -/
theorem three_pow_dvd_two_pow_odd_add_one (n k : ℕ) :
    (3 : ℤ) ^ (n + 1) ∣ (2 : ℤ) ^ (3 ^ n * (2 * k + 1)) + 1 := by
  rw [pow_mul]
  exact dvd_trans (three_pow_dvd_two_pow_three_pow_add_one n)
    (z_add_one_dvd_odd_pow_add_one ((2 : ℤ) ^ (3 ^ n)) k)

private lemma srem_eq_of_cast_eq_and_lt {M : ℕ} {u : ZMod (2 ^ M)} {s : ℤ}
    (hcast : (s : ZMod (2 ^ M)) = u) (hlt : 2 * |s| < (2 : ℤ) ^ M) : srem M u = s := by
  have hdvd : (2 : ℤ) ^ M ∣ srem M u - s := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ M)).mp ?_
    rw [Int.cast_sub, srem_cast_zmod, hcast, sub_self]
  have habs_lt : |srem M u - s| < (2 : ℤ) ^ M := by
    have h1 := abs_two_mul_srem_le M u
    have htri := abs_sub (srem M u) s
    linarith
  rcases hdvd with ⟨m, hm⟩
  have hm0 : m = 0 := by
    by_contra hne
    have h2p : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
    have hge : (2 : ℤ) ^ M ≤ |srem M u - s| := by
      rw [hm, abs_mul, abs_of_pos h2p]; exact le_mul_of_one_le_right h2p.le (Int.one_le_abs hne)
    linarith
  rw [hm0, mul_zero] at hm
  exact eq_of_sub_eq_zero hm

private lemma proj3Residue_eq_of_mul_three_pow_cong {L r a : ℕ} (_hrL : 3 * r ≤ L) (s q : ℤ)
    (hcong : (3 : ℤ) ^ (a + 1) * s = (2 : ℤ) ^ (L - 3 * r) * q + 1) :
    (s : ZMod (2 ^ (L - 3 * r))) = proj3Residue L (1 : ZMod (2 ^ L)) r a := by
  let M := L - 3 * r
  let f := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M))
  have hf_eq : f (inv3ZMod L) = inv3ZMod M := threeStep_castHom_inv3 (Nat.sub_le L (3 * r))
  have hproj_eq : proj3Residue L (1 : ZMod (2 ^ L)) r a = (inv3ZMod M) ^ (a + 1) := by
    unfold proj3Residue
    change f (1 * (inv3ZMod L) ^ (a + 1)) = (inv3ZMod M) ^ (a + 1)
    rw [one_mul, map_pow, hf_eq]
  have hz_eq : ((3 : ZMod (2 ^ M)) ^ (a + 1) * (s : ZMod (2 ^ M))) = 1 := by
    have hc : (((3 : ℤ) ^ (a + 1) * s : ℤ) : ZMod (2 ^ M)) =
        (((2 : ℤ) ^ M * q + 1 : ℤ) : ZMod (2 ^ M)) := by rw [hcong]
    have h20 : (((2 : ℤ) ^ M : ℤ) : ZMod (2 ^ M)) = 0 := by
      norm_cast; exact ZMod.natCast_self (2 ^ M)
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_add, Int.cast_mul, h20,
      zero_mul, Int.cast_one, zero_add] at hc
    exact hc
  rw [hproj_eq]
  calc (s : ZMod (2 ^ M))
      = ((inv3ZMod M) ^ (a + 1) * (3 : ZMod (2 ^ M)) ^ (a + 1)) * (s : ZMod (2 ^ M)) := by
          rw [mul_comm ((inv3ZMod M) ^ (a + 1)), inv3_pow_cancel, one_mul]
    _ = (inv3ZMod M) ^ (a + 1) * ((3 : ZMod (2 ^ M)) ^ (a + 1) * (s : ZMod (2 ^ M))) := by ring
    _ = (inv3ZMod M) ^ (a + 1) := by rw [hz_eq, mul_one]

private lemma primitive_root_checkpoint_lock_gen {R M₀ L : ℕ}
    (hR : 4 ≤ R) (hM0 : 3 ≤ M₀) (hL : L = M₀ + 3 * R)
    (hdvd : (3 : ℤ) ^ (3 * R + 5) ∣ (2 : ℤ) ^ M₀ + 1) :
    ∀ a : ℕ, a ≤ 3 * R → IsThreeStepCushioned R a →
      IsStubbornState L (1 : ZMod (2 ^ L)) R a := by
  intro a ha hcush
  rcases hdvd with ⟨m, hm⟩
  have hm_pos : 0 < m := pos_of_mul_pos_right
    (show (0 : ℤ) < (3 : ℤ) ^ (3 * R + 5) * m by rw [← hm]; exact add_pos (pow_pos (by decide) _) zero_lt_one)
    (pow_nonneg (by decide) _)
  have hM_eq0 : L - 3 * R = M₀ := by omega
  have hM_eq1 : L - 3 * (R + 1) = M₀ - 3 := by omega
  let s : ℤ := (3 : ℤ) ^ (3 * R + 4 - a) * m
  let s' : ℤ := (3 : ℤ) ^ (3 * R + 1 - a) * m
  have hs_pos : 0 < s := mul_pos (pow_pos (by decide) _) hm_pos
  have hs'_pos : 0 < s' := mul_pos (pow_pos (by decide) _) hm_pos
  have hs_cong : (3 : ℤ) ^ (a + 1) * s = (2 : ℤ) ^ M₀ * 1 + 1 := by
    dsimp [s]; rw [mul_one, ← mul_assoc, ← pow_add, show a + 1 + (3 * R + 4 - a) = 3 * R + 5 by omega, hm]
  have hs'_eq : 27 * s' = s := by
    dsimp [s, s']
    rw [← mul_assoc, show (27 : ℤ) = (3 : ℤ) ^ 3 by norm_num, ← pow_add, show 3 + (3 * R + 1 - a) = 3 * R + 4 - a by omega]
  have ha320 : 320 < (3 : ℤ) ^ (a + 1) := by
    unfold IsThreeStepCushioned at hcush
    have hge : 320 ≤ 2 ^ (3 * R + 8) :=
      le_trans (by decide : 320 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) (by omega))
    have h1 : 3 ^ a < 3 ^ (a + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact_mod_cast (lt_trans (lt_of_le_of_lt hge hcush) h1)
  have h160s_lt : 160 * s < (2 : ℤ) ^ M₀ := by
    have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M₀ := pow_pos (by decide) M₀
    have h2M_ge1 : (1 : ℤ) ≤ (2 : ℤ) ^ M₀ := Int.le_of_lt_add_one (by linarith)
    have hprod : (3 : ℤ) ^ (a + 1) * (160 * s) < (3 : ℤ) ^ (a + 1) * (2 : ℤ) ^ M₀ :=
      calc (3 : ℤ) ^ (a + 1) * (160 * s) = 160 * ((2 : ℤ) ^ M₀ + 1) := by
            rw [show (3 : ℤ) ^ (a + 1) * (160 * s) = 160 * ((3 : ℤ) ^ (a + 1) * s) by ring, hs_cong, mul_one]
        _ ≤ 320 * (2 : ℤ) ^ M₀ := by linarith
        _ < (3 : ℤ) ^ (a + 1) * (2 : ℤ) ^ M₀ := mul_lt_mul_of_pos_right ha320 h2M_pos
    exact lt_of_mul_lt_mul_left hprod (pow_nonneg (by decide) _)
  have hM3 : (2 : ℤ) ^ M₀ = 8 * (2 : ℤ) ^ (M₀ - 3) :=
    calc (2 : ℤ) ^ M₀ = (2 : ℤ) ^ ((M₀ - 3) + 3) := by congr 1; omega
      _ = 8 * (2 : ℤ) ^ (M₀ - 3) := by rw [pow_add]; ring
  have h20s'_lt : 20 * s' < (2 : ℤ) ^ (M₀ - 3) := by
    have h8 : 8 * (20 * s') < 8 * (2 : ℤ) ^ (M₀ - 3) :=
      calc 8 * (20 * s') = 160 * s' := by ring
        _ < 160 * (27 * s') := by linarith
        _ = 160 * s := by rw [hs'_eq]
        _ < (2 : ℤ) ^ M₀ := h160s_lt
        _ = 8 * (2 : ℤ) ^ (M₀ - 3) := hM3
    linarith
  have hs0_eq : srem (L - 3 * R) (proj3Residue L (1 : ZMod (2 ^ L)) R a) = s := by
    refine srem_eq_of_cast_eq_and_lt (M := L - 3 * R)
      (proj3Residue_eq_of_mul_three_pow_cong (r := R) (by omega) s 1 (by rwa [hM_eq0])) ?_
    rw [hM_eq0, abs_of_pos hs_pos]; linarith [h160s_lt, hs_pos]
  have hs'_cong : (3 : ℤ) ^ (a + 3 + 1) * s' = (2 : ℤ) ^ (L - 3 * (R + 1)) * 8 + 1 := by
    rw [hM_eq1, show a + 3 + 1 = (a + 1) + 3 by omega, pow_add]
    calc (3 : ℤ) ^ (a + 1) * (3 : ℤ) ^ 3 * s' = (3 : ℤ) ^ (a + 1) * (27 * s') := by ring
      _ = (2 : ℤ) ^ M₀ + 1 := by rw [hs'_eq, hs_cong, mul_one]
      _ = (2 : ℤ) ^ (M₀ - 3) * 8 + 1 := by rw [hM3]; ring
  have hs1_eq : srem (L - 3 * (R + 1)) (proj3Residue L (1 : ZMod (2 ^ L)) (R + 1) (a + 3)) = s' := by
    refine srem_eq_of_cast_eq_and_lt (M := L - 3 * (R + 1))
      (proj3Residue_eq_of_mul_three_pow_cong (r := R + 1) (by omega) s' 8 hs'_cong) ?_
    rw [hM_eq1, abs_of_pos hs'_pos]; linarith [h20s'_lt, hs'_pos]
  have hdvd81 : (81 : ℤ) ∣ s := by
    dsimp [s]; refine dvd_mul_of_dvd_left ⟨(3 : ℤ) ^ (3 * R - a), ?_⟩ m
    rw [show (81 : ℤ) = (3 : ℤ) ^ 4 by norm_num, ← pow_add, show 4 + (3 * R - a) = 3 * R + 4 - a by omega]
  unfold IsStubbornState; dsimp only; rw [hs0_eq, hs1_eq, hM_eq0, hM_eq1, abs_of_pos hs_pos, abs_of_pos hs'_pos]
  exact ⟨hcush, h160s_lt.le, hdvd81, hs'_eq, h20s'_lt.le⟩

/-- **`DE-0102` Refutation:** Whenever `3 ≤ M₀`, `L = M₀ + 90000`, and `3^90005 ∣ 2^M₀ + 1`
(which holds infinitely often via `M₀ = 3^90004 * (2*k + 1)`), **every** cushioned state `a ≤ 90000`
at checkpoint `r₁ = 30000` (`ξ = 1`) satisfies `IsStubbornState L 1 30000 a`. -/
theorem primitive_root_checkpoint_total_cushioned_stubborn_lock {M₀ L : ℕ}
    (hM0 : 3 ≤ M₀) (hL : L = M₀ + 90000) (hdvd : (3 : ℤ) ^ 90005 ∣ (2 : ℤ) ^ M₀ + 1) :
    ∀ a : ℕ, a ≤ 90000 → IsThreeStepCushioned 30000 a →
      IsStubbornState L (1 : ZMod (2 ^ L)) 30000 a :=
  primitive_root_checkpoint_lock_gen (R := 30000) (by decide) hM0 hL hdvd

/-! ## 2. Same-Slice Stubborn Inter-Block Gap (`a₁ + 9 ≤ a₂`) -/

private lemma same_slice_srem_dvd' {L r a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (ξ : ZMod (2 ^ L)) :
    (2 : ℤ) ^ (L - 3 * r) ∣
      srem (L - 3 * r) (proj3Residue L ξ r a₁) -
        (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂) := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (L - 3 * r))).mp ?_
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, srem_cast_zmod, srem_cast_zmod,
    proj3Residue_cast_mul_three_pow ha ξ, sub_self]

/-- On any fixed slice `r`, an `81 ∣ s₁` stubborn-box state (`160 * |s₁| ≤ 2^M`) is separated from
any distinct higher `q`-line `1 / 160` state `a₂ ≥ a₁` by `a₁ + 9 ≤ a₂` (`160 * 81 - 1 = 12959 > 3^8`). -/
theorem same_slice_stubborn_interblock_gap_ge_nine {L r a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (ξ : ZMod (2 ^ L))
    (h1 : 160 * |srem (L - 3 * r) (proj3Residue L ξ r a₁)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (h2 : 160 * |srem (L - 3 * r) (proj3Residue L ξ r a₂)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (hdiff : srem (L - 3 * r) (proj3Residue L ξ r a₁) ≠
      (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂))
    (hdvd81 : (81 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a₁)) :
    a₁ + 9 ≤ a₂ := by
  let M := L - 3 * r
  let s₁ := srem M (proj3Residue L ξ r a₁)
  let s₂ := srem M (proj3Residue L ξ r a₂)
  rcases same_slice_srem_dvd' ha ξ with ⟨m, hm⟩
  have hm_ne : m ≠ 0 := fun h0 => by subst h0; apply hdiff; linarith
  have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
  have hdiff_abs1 : (2 : ℤ) ^ M ≤ |s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂| := by
    rw [hm, abs_mul, abs_of_pos h2M_pos]; exact le_mul_of_one_le_right h2M_pos.le (Int.one_le_abs hm_ne)
  have htri : |s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂| ≤ |s₁| + (3 : ℤ) ^ (a₂ - a₁) * |s₂| := by
    calc |s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂| ≤ |s₁| + |(3 : ℤ) ^ (a₂ - a₁) * s₂| := abs_sub _ _
      _ = |s₁| + (3 : ℤ) ^ (a₂ - a₁) * |s₂| := by rw [abs_mul, abs_of_nonneg (pow_nonneg (by decide : (0 : ℤ) ≤ 3) _)]
  have hmul2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a₂ - a₁))
  have ha5 : a₁ + 5 ≤ a₂ := by
    have h159 : (159 : ℤ) ≤ (3 : ℤ) ^ (a₂ - a₁) := by nlinarith
    by_contra hlt
    have h3le : (3 : ℤ) ^ (a₂ - a₁) ≤ 81 :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by omega : a₂ - a₁ ≤ 4)) (by norm_num)
    omega
  have hdvd3_rhs : (81 : ℤ) ∣ (3 : ℤ) ^ (a₂ - a₁) * s₂ :=
    dvd_mul_of_dvd_left ⟨(3 : ℤ) ^ (a₂ - a₁ - 4), by
      rw [show (81 : ℤ) = (3 : ℤ) ^ 4 by norm_num, ← pow_add]; congr 1; omega⟩ s₂
  have hdvd_prod : (81 : ℤ) ∣ (2 : ℤ) ^ M * m := by
    have hsub : s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂ = (2 : ℤ) ^ M * m := hm
    rw [← hsub]; exact dvd_sub hdvd81 hdvd3_rhs
  have hdvd_nat : 81 ∣ 2 ^ M * m.natAbs := by
    have hnat : (81 : ℤ) ∣ (((2 ^ M * m.natAbs : ℕ) : ℤ)) := by
      simpa [Int.natAbs_mul] using Int.dvd_natAbs.mpr hdvd_prod
    exact_mod_cast hnat
  have hm_ge81 : (81 : ℤ) ≤ |m| := by
    have hnat := Nat.le_of_dvd (Int.natAbs_pos.mpr hm_ne)
      ((((by decide : Nat.Coprime 81 2)).pow_right M).dvd_of_dvd_mul_left hdvd_nat)
    rw [← Int.natCast_natAbs m]; exact_mod_cast hnat
  have hdiff_abs : (81 : ℤ) * (2 : ℤ) ^ M ≤ |s₁ - (3 : ℤ) ^ (a₂ - a₁) * s₂| := by
    rw [hm, abs_mul, abs_of_pos h2M_pos]
    linarith [mul_le_mul_of_nonneg_left hm_ge81 h2M_pos.le]
  have h12959 : (12959 : ℤ) ≤ (3 : ℤ) ^ (a₂ - a₁) := by nlinarith
  by_contra hlt
  have h3le : (3 : ℤ) ^ (a₂ - a₁) ≤ 6561 :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by omega : a₂ - a₁ ≤ 8)) (by norm_num)
  omega

/-! ## 3. Zero-Stirling `1 / 126` Binomial Mode Cap & Unimodal Window-Density Bound -/

private lemma sum_mul_succ_nat :
    ∀ n : ℕ, 3 * ∑ d ∈ Finset.range (n + 1), d * (d + 1) = n * (n + 1) * (n + 2)
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, mul_add, sum_mul_succ_nat n]
      ring

private lemma binom_90000_near_mode_quad_step {m₉ d : ℕ}
    (hm_eq : m₉ = Nat.floor (((90000 : ℝ) + 1) * cramerP0))
    (hm_hi : m₉ ≤ 60000) (hd_lt : d < 180) (hdm : d + 1 ≤ m₉) :
    (1 - ((d : ℝ) + 1) / 18000) * cramerBinomW 90000 (m₉ - d) ≤
      cramerBinomW 90000 (m₉ - (d + 1)) := by
  let i := m₉ - (d + 1)
  have hi_eq : i + 1 = m₉ - d := by dsimp [i]; omega
  have hi_hi : i ≤ 60000 := by dsimp [i]; omega
  have hi_lt : i < 90000 := by omega
  have hm_lt : ((90000 : ℝ) + 1) * cramerP0 < (m₉ : ℝ) + 1 := by
    rw [hm_eq]; exact Nat.lt_floor_add_one _
  have hm_sub : (m₉ : ℝ) - ((i : ℝ) + 1) = (d : ℝ) := by
    have hsub : ((m₉ - (i + 1) : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast (by dsimp [i]; omega : m₉ - (i + 1) = d)
    rwa [Nat.cast_sub (by dsimp [i]; omega), Nat.cast_add, Nat.cast_one] at hsub
  have hcr : (Nat.choose 90000 (i + 1) : ℝ) * ((i : ℝ) + 1) =
      (Nat.choose 90000 i : ℝ) * ((90000 : ℝ) - (i : ℝ)) := by
    have hcr' : (Nat.choose 90000 (i + 1) : ℝ) * ((i : ℝ) + 1) =
        (Nat.choose 90000 i : ℝ) * ((90000 - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq 90000 i
    rwa [Nat.cast_sub hi_lt.le] at hcr'
  have hq_id : ((i : ℝ) + 1) * cramerQ0 =
      ((90000 : ℝ) - (i : ℝ)) * cramerP0 + (((i : ℝ) + 1) - 90001 * cramerP0) := by
    linear_combination ((i : ℝ) + 1) * cramerP0_add_cramerQ0
  have hp_rem : (18000 : ℝ) ≤ ((90000 : ℝ) - (i : ℝ)) * cramerP0 := by
    have hsub_ge : (30000 : ℝ) ≤ (90000 : ℝ) - (i : ℝ) := by
      have h2 : (30000 : ℝ) ≤ ((90000 - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 30000 ≤ 90000 - i)
      rwa [Nat.cast_sub hi_lt.le] at h2
    linarith [mul_le_mul hsub_ge cramerP0_bounds.1.le (by norm_num) (by linarith)]
  have hdiff_le : 90001 * cramerP0 - ((i : ℝ) + 1) ≤ (d : ℝ) + 1 := by linarith
  have hfac_ge : (1 - ((d : ℝ) + 1) / 18000) * (((90000 : ℝ) - (i : ℝ)) * cramerP0) ≤
      ((i : ℝ) + 1) * cramerQ0 := by
    have h_ratio : (((d : ℝ) + 1) / 18000) * (((90000 : ℝ) - (i : ℝ)) * cramerP0) ≥ (d : ℝ) + 1 := by
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity]
    linarith
  have hrem_pos : 0 < ((90000 : ℝ) - (i : ℝ)) * cramerP0 := by linarith
  rw [← hi_eq, cramerBinomW_eq_of_le (by omega), cramerBinomW_eq_of_le hi_lt.le]
  have hch_nn : 0 ≤ (Nat.choose 90000 (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (90000 - (i + 1)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg cramerP0_pos.le _)) (pow_nonneg cramerQ0_pos.le _)
  have hrel : ((90000 : ℝ) - (i : ℝ)) * cramerP0 *
        ((Nat.choose 90000 i : ℝ) * cramerP0 ^ i * cramerQ0 ^ (90000 - i)) =
      ((i : ℝ) + 1) * cramerQ0 *
        ((Nat.choose 90000 (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (90000 - (i + 1))) := by
    rw [show 90000 - i = (90000 - (i + 1)) + 1 by omega, pow_succ cramerQ0 (90000 - (i + 1)), pow_succ cramerP0 i]
    calc _ = ((Nat.choose 90000 i : ℝ) * ((90000 : ℝ) - (i : ℝ))) *
              (cramerP0 ^ i * cramerP0 * cramerQ0 ^ (90000 - (i + 1)) * cramerQ0) := by ring
      _ = ((Nat.choose 90000 (i + 1) : ℝ) * ((i : ℝ) + 1)) *
              (cramerP0 ^ i * cramerP0 * cramerQ0 ^ (90000 - (i + 1)) * cramerQ0) := by rw [← hcr]
      _ = _ := by ring
  have hmul : (((90000 : ℝ) - (i : ℝ)) * cramerP0) * ((1 - ((d : ℝ) + 1) / 18000) *
        ((Nat.choose 90000 (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (90000 - (i + 1)))) ≤
      (((90000 : ℝ) - (i : ℝ)) * cramerP0) *
        ((Nat.choose 90000 i : ℝ) * cramerP0 ^ i * cramerQ0 ^ (90000 - i)) := by
    calc _ = ((1 - ((d : ℝ) + 1) / 18000) * (((90000 : ℝ) - (i : ℝ)) * cramerP0)) *
              ((Nat.choose 90000 (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (90000 - (i + 1))) := by ring
      _ ≤ (((i : ℝ) + 1) * cramerQ0) *
              ((Nat.choose 90000 (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (90000 - (i + 1))) :=
          mul_le_mul_of_nonneg_right hfac_ge hch_nn
      _ = _ := hrel.symm
  exact le_of_mul_le_mul_left hmul hrem_pos

private lemma sum_mul_succ_real :
    ∀ n : ℕ, ∑ d ∈ Finset.range n, (d : ℝ) * ((d : ℝ) + 1) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) / 3
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, sum_mul_succ_real n]; push_cast; ring

private lemma cramerMode9_bounds :
    54000 ≤ Nat.floor (((90000 : ℝ) + 1) * cramerP0) ∧
      Nat.floor (((90000 : ℝ) + 1) * cramerP0) ≤ 60000 :=
  ⟨Nat.le_floor (by norm_num; linarith [cramerP0_bounds.1]),
   Nat.lt_succ_iff.mp ((Nat.floor_lt (mul_pos (by norm_num) cramerP0_pos).le).mpr
     (by norm_num; linarith [cramerP0_bounds.2]) :
       Nat.floor (((90000 : ℝ) + 1) * cramerP0) < 60001)⟩

/-- **Zero-Stirling `1 / 126` Binomial Mode Cap:** `cramerBinomW 90000 j ≤ 1 / 126` for all `j : ℕ`. -/
theorem binom_90000_le_one_div_126 (j : ℕ) :
    cramerBinomW 90000 j ≤ 1 / 126 := by
  by_cases hj_le : j ≤ 90000
  · set m₉ := Nat.floor (((90000 : ℝ) + 1) * cramerP0) with hm₉_def
    have hm_bounds := cramerMode9_bounds
    change 54000 ≤ m₉ ∧ m₉ ≤ 60000 at hm_bounds
    have hunim := binom_unimodal_max_at_mode 90000 cramerP0 cramerQ0 cramerP0_pos cramerQ0_pos cramerP0_add_cramerQ0
    have hmax : ∀ k ≤ 90000, cramerBinomW 90000 k ≤ cramerBinomW 90000 m₉ := fun k hk => by
      rw [cramerBinomW_eq_of_le hk, cramerBinomW_eq_of_le (hm_bounds.2.trans (by decide : 60000 ≤ 90000))]
      exact hunim.2 k hk
    have hm_lo : 54000 ≤ m₉ := cramerMode9_bounds.1
    have hnear : ∀ d : ℕ, d ≤ 180 →
        (1 - (d : ℝ) * ((d : ℝ) + 1) / 36000) * cramerBinomW 90000 m₉ ≤ cramerBinomW 90000 (m₉ - d) := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
          have hstep := binom_90000_near_mode_quad_step (m₉ := m₉) (d := d) hm₉_def hm_bounds.2 (by omega) (by omega)
          have hfac_nn : 0 ≤ 1 - ((d : ℝ) + 1) / 18000 := by
            have : (d : ℝ) ≤ 179 := by exact_mod_cast (by omega : d ≤ 179)
            linarith
          have hprod : (1 - ((d : ℝ) + 1) * ((d : ℝ) + 2) / 36000) ≤
              (1 - ((d : ℝ) + 1) / 18000) * (1 - (d : ℝ) * ((d : ℝ) + 1) / 36000) := by
            nlinarith [show (0 : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) * ((d : ℝ) + 1) by positivity]
          have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) hfac_nn; rw [← mul_assoc] at h2
          rw [show ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1) = ((d : ℝ) + 1) * ((d : ℝ) + 2) by push_cast; ring]
          exact (mul_le_mul_of_nonneg_right hprod (cramerBinomW_nonneg 90000 m₉)).trans (h2.trans hstep)
    have hsum_coef : ∑ d ∈ Finset.range 180, (1 - (d : ℝ) * ((d : ℝ) + 1) / 36000) = 75601 / 600 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.sum_div, sum_mul_succ_real 180]; norm_num
    have hsum_plat : (126 : ℝ) * cramerBinomW 90000 m₉ ≤ ∑ d ∈ Finset.range 180, cramerBinomW 90000 (m₉ - d) := by
      calc (126 : ℝ) * cramerBinomW 90000 m₉ ≤ (75601 / 600 : ℝ) * cramerBinomW 90000 m₉ :=
            mul_le_mul_of_nonneg_right (by norm_num) (cramerBinomW_nonneg _ _)
        _ = ∑ d ∈ Finset.range 180, (1 - (d : ℝ) * ((d : ℝ) + 1) / 36000) * cramerBinomW 90000 m₉ := by rw [← Finset.sum_mul, hsum_coef]
        _ ≤ ∑ d ∈ Finset.range 180, cramerBinomW 90000 (m₉ - d) := Finset.sum_le_sum fun d hd => hnear d (Finset.mem_range.mp hd).le
    have hsub_sum : ∑ d ∈ Finset.range 180, cramerBinomW 90000 (m₉ - d) ≤ 1 := by
      have hinj := sub_injOn_range (N := 179) (show 179 ≤ m₉ by omega)
      have hsub : (Finset.range 180).image (fun d => m₉ - d) ⊆ Finset.range 90001 := fun k hk => by
        rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩; have := Finset.mem_range.mp hd; exact Finset.mem_range.mpr (by omega)
      calc _ = ∑ k ∈ (Finset.range 180).image (fun d => m₉ - d), cramerBinomW 90000 k := (Finset.sum_image fun _ h1 _ h2 h => hinj h1 h2 h).symm
        _ ≤ ∑ k ∈ Finset.range 90001, cramerBinomW 90000 k := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => cramerBinomW_nonneg _ _)
        _ = 1 := binom_sum_90000_eq_one
    exact (hmax j hj_le).trans (by linarith)
  · unfold cramerBinomW; simp [hj_le]

private lemma window_block_sum_step {N W P : ℕ} (hP : 0 < P) (A B : Finset ℕ)
    (hA : A.card ≤ W) (hB : B.card = P)
    (hle : ∀ j ∈ A, ∀ y ∈ B, cramerBinomW N j ≤ cramerBinomW N y) :
    ∑ j ∈ A, cramerBinomW N j ≤ ((W : ℝ) / (P : ℝ)) * ∑ y ∈ B, cramerBinomW N y := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hmul : (P : ℝ) * ∑ j ∈ A, cramerBinomW N j ≤ (W : ℝ) * ∑ y ∈ B, cramerBinomW N y := by
    calc (P : ℝ) * ∑ j ∈ A, cramerBinomW N j
        = ∑ j ∈ A, (P : ℝ) * cramerBinomW N j := Finset.mul_sum _ _ _
      _ ≤ ∑ _j ∈ A, ∑ y ∈ B, cramerBinomW N y := Finset.sum_le_sum fun j hj => by
          calc (P : ℝ) * cramerBinomW N j = ∑ _y ∈ B, cramerBinomW N j := by simp [Finset.sum_const, nsmul_eq_mul, hB]
            _ ≤ ∑ y ∈ B, cramerBinomW N y := Finset.sum_le_sum (hle j hj)
      _ = (A.card : ℝ) * ∑ y ∈ B, cramerBinomW N y := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (W : ℝ) * ∑ y ∈ B, cramerBinomW N y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (Finset.sum_nonneg fun _ _ => cramerBinomW_nonneg _ _)
  rw [div_mul_eq_mul_div]; exact (le_div_iff₀' hP_pos).mpr hmul

private lemma window_card_zero_cap {N W : ℕ} {c_mode : ℝ} (hc_nn : 0 ≤ c_mode)
    (hcap : ∀ j, cramerBinomW N j ≤ c_mode) (A : Finset ℕ) (hA : A.card ≤ W) :
    ∑ j ∈ A, cramerBinomW N j ≤ (W : ℝ) * c_mode := by
  calc ∑ j ∈ A, cramerBinomW N j ≤ ∑ _j ∈ A, c_mode := Finset.sum_le_sum fun j _ => hcap j
    _ = (A.card : ℝ) * c_mode := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (W : ℝ) * c_mode := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) hc_nn

private lemma pairwiseDisjoint_pblocks {P M : ℕ} (g : ℕ → ℕ) (F : ℕ → Finset ℕ)
    (hbd : ∀ k j, j ∈ F k → k * P ≤ g j ∧ g j < (k + 1) * P) :
    Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ) F :=
  fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun j hj₁ hj₂ => by
    have h1 := hbd k₁ j hj₁; have h2 := hbd k₂ j hj₂
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ + 1) * P ≤ k₂ * P := Nat.mul_le_mul_right P hlt; omega
    · have : (k₂ + 1) * P ≤ k₁ * P := Nat.mul_le_mul_right P hgt; omega

private lemma window_biUnion_sum_bound {N W P : ℕ} {c_mode : ℝ} (hP : 0 < P) (hc_nn : 0 ≤ c_mode)
    (hcap : ∀ j, cramerBinomW N j ≤ c_mode) (B : ℕ → Finset ℕ) (S T : Finset ℕ)
    (hsub_u : S ⊆ (Finset.range (N + 1)).biUnion (fun k => B k ∩ S))
    (hdisj_S : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) (fun k => B k ∩ S))
    (hB0_card : (B 0 ∩ S).card ≤ W)
    (hk_step : ∀ k : ℕ, ∑ j ∈ B (k + 1) ∩ S, cramerBinomW N j ≤ ((W : ℝ) / (P : ℝ)) * ∑ y ∈ B k, cramerBinomW N y)
    (hsum_tail : ∑ k ∈ Finset.range N, ∑ y ∈ B k, cramerBinomW N y ≤ ∑ y ∈ T, cramerBinomW N y) :
    ∑ j ∈ S, cramerBinomW N j ≤ ((W : ℝ) / (P : ℝ)) * (∑ y ∈ T, cramerBinomW N y) + (W : ℝ) * c_mode := by
  have hS_le_sum : ∑ j ∈ S, cramerBinomW N j ≤ ∑ k ∈ Finset.range (N + 1), ∑ j ∈ B k ∩ S, cramerBinomW N j := by
    rw [← Finset.sum_biUnion hdisj_S]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => cramerBinomW_nonneg _ _)
  calc ∑ j ∈ S, cramerBinomW N j
      ≤ ∑ j ∈ B 0 ∩ S, cramerBinomW N j + ∑ k ∈ Finset.range N, ∑ j ∈ B (k + 1) ∩ S, cramerBinomW N j := by
          refine hS_le_sum.trans_eq ?_; rw [Finset.sum_range_succ']; abel
    _ ≤ (W : ℝ) * c_mode + ((W : ℝ) / (P : ℝ)) * ∑ k ∈ Finset.range N, ∑ y ∈ B k, cramerBinomW N y := by
          rw [Finset.mul_sum]; exact add_le_add (window_card_zero_cap hc_nn hcap _ hB0_card) (Finset.sum_le_sum fun k _ => hk_step k)
    _ ≤ ((W : ℝ) / (P : ℝ)) * ∑ y ∈ T, cramerBinomW N y + (W : ℝ) * c_mode := by
          linarith [mul_le_mul_of_nonneg_left hsum_tail (by positivity : (0 : ℝ) ≤ (W : ℝ) / (P : ℝ))]

private lemma cramerBinomW_window_hi_le {N W P m₉ : ℕ} {c_mode : ℝ} (hP : 0 < P) (hc_nn : 0 ≤ c_mode)
    (hcap : ∀ j, cramerBinomW N j ≤ c_mode) (hm_eq : m₉ = Nat.floor (((N : ℝ) + 1) * cramerP0))
    {S : Finset ℕ} (hS : S ⊆ (Finset.range (N + 1)).filter (m₉ ≤ ·))
    (hwin : ∀ x : ℕ, ((Finset.Ico x (x + P)).filter (· ∈ S)).card ≤ W) :
    ∑ j ∈ S, cramerBinomW N j ≤ ((W : ℝ) / (P : ℝ)) * (∑ y ∈ Finset.Ico m₉ (N + 1), cramerBinomW N y) + (W : ℝ) * c_mode := by
  let B : ℕ → Finset ℕ := fun k => Finset.Ico (m₉ + k * P) (m₉ + (k + 1) * P)
  have hB_card : ∀ k : ℕ, (B k).card = P := fun k => by dsimp [B]; rw [Nat.card_Ico, show m₉ + (k + 1) * P - (m₉ + k * P) = P by ring_nf; omega]
  have hsub_u : S ⊆ (Finset.range (N + 1)).biUnion (fun k => B k ∩ S) := fun j hj => by
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hS hj)).1)
    have hjm : m₉ ≤ j := (Finset.mem_filter.mp (hS hj)).2
    let k := (j - m₉) / P
    have hk1 : k * P ≤ j - m₉ := Nat.div_mul_le_self _ _
    have hdm : k * P + (j - m₉) % P = j - m₉ := by rw [mul_comm]; exact Nat.div_add_mod (j - m₉) P
    have hm : (j - m₉) % P < P := Nat.mod_lt (j - m₉) hP
    have hmul : (k + 1) * P = k * P + P := by ring
    have hk_lt : k < N + 1 := Nat.lt_succ_of_le ((Nat.div_le_self (j - m₉) P).trans (by omega))
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_inter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hj⟩⟩
  have hdisj := pairwiseDisjoint_pblocks (P := P) (M := N + 1) (· - m₉) (fun k => B k ∩ S) fun k j hj => by
    have h1 := Finset.mem_Ico.mp (Finset.mem_inter.mp hj).1
    exact ⟨Nat.le_sub_of_add_le' h1.1, Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_add_right _ _) h1.1) (by linarith [h1.2])⟩
  have hB_card_le : ∀ k : ℕ, (B k ∩ S).card ≤ W := fun k =>
    (Finset.card_le_card fun j hj => by
      rcases Finset.mem_inter.mp hj with ⟨hjB, hjS⟩; rcases Finset.mem_Ico.mp hjB with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, by linarith⟩, hjS⟩).trans (hwin (m₉ + k * P))
  have hk_step : ∀ k : ℕ, ∑ j ∈ B (k + 1) ∩ S, cramerBinomW N j ≤ ((W : ℝ) / (P : ℝ)) * ∑ y ∈ B k, cramerBinomW N y := fun k =>
    window_block_sum_step hP _ _ (hB_card_le (k + 1)) (hB_card k) fun j hj y hy => by
      have hjB := Finset.mem_Ico.mp (Finset.mem_inter.mp hj).1
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hS (Finset.mem_inter.mp hj).2)).1)
      have hyB := Finset.mem_Ico.mp hy
      have hyj : y ≤ j := by
        have : (k + 1) * P = k * P + P := by ring
        omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hyj
      rw [cramerBinomW_eq_of_le hjN, cramerBinomW_eq_of_le (by omega), hd]
      exact binom_monotone_above_mode cramerP0_pos cramerQ0_pos cramerP0_add_cramerQ0
        (by simpa [hm_eq] using (Nat.le_trans (Nat.le_add_right _ _) hyB.1)) d (by omega)
  have hsum_tail : ∑ k ∈ Finset.range N, ∑ y ∈ B k, cramerBinomW N y ≤ ∑ y ∈ Finset.Ico m₉ (N + 1), cramerBinomW N y := by
    have hdisj2 := pairwiseDisjoint_pblocks (P := P) (M := N) (· - m₉) (fun k => (B k).filter (· ≤ N)) fun k j hj => by
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      exact ⟨Nat.le_sub_of_add_le' h1.1, Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_add_right _ _) h1.1) (by linarith [h1.2])⟩
    have hB_eq : ∀ k : ℕ, ∑ y ∈ B k, cramerBinomW N y = ∑ y ∈ (B k).filter (· ≤ N), cramerBinomW N y := fun k => by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hny => by
        have hgt : ¬ (y ≤ N) := fun hy => hny (Finset.mem_filter.mpr ⟨‹_›, hy⟩); unfold cramerBinomW; simp [hgt]
    have hsub : (Finset.range N).biUnion (fun k => (B k).filter (· ≤ N)) ⊆ Finset.Ico m₉ (N + 1) := fun y hy => by
      rcases Finset.mem_biUnion.mp hy with ⟨k, _, hyB⟩; have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hyB).1
      exact Finset.mem_Ico.mpr ⟨Nat.le_trans (Nat.le_add_right _ _) h1.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hyB).2⟩
    calc ∑ k ∈ Finset.range N, ∑ y ∈ B k, cramerBinomW N y
        = ∑ y ∈ (Finset.range N).biUnion (fun k => (B k).filter (· ≤ N)), cramerBinomW N y := by
            rw [Finset.sum_biUnion hdisj2]; exact Finset.sum_congr rfl fun k _ => hB_eq k
      _ ≤ ∑ y ∈ Finset.Ico m₉ (N + 1), cramerBinomW N y := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => cramerBinomW_nonneg _ _)
  exact window_biUnion_sum_bound hP hc_nn hcap B S (Finset.Ico m₉ (N + 1)) hsub_u hdisj (hB_card_le 0) hk_step hsum_tail

private lemma cramerBinomW_window_lo_le {N W P m₉ : ℕ} {c_mode : ℝ} (hP : 0 < P) (hc_nn : 0 ≤ c_mode)
    (hcap : ∀ j, cramerBinomW N j ≤ c_mode) (hm_eq : m₉ = Nat.floor (((N : ℝ) + 1) * cramerP0)) (hm_hi : m₉ ≤ N)
    {S : Finset ℕ} (hS : S ⊆ (Finset.range (N + 1)).filter (· < m₉))
    (hwin : ∀ x : ℕ, ((Finset.Ico x (x + P)).filter (· ∈ S)).card ≤ W) :
    ∑ j ∈ S, cramerBinomW N j ≤ ((W : ℝ) / (P : ℝ)) * (∑ y ∈ Finset.range m₉, cramerBinomW N y) + (W : ℝ) * c_mode := by
  let C : ℕ → Finset ℕ := fun k => (Finset.range m₉).filter (fun j => k * P ≤ m₉ - 1 - j ∧ m₉ - 1 - j < (k + 1) * P)
  have hC_card_le : ∀ k : ℕ, (C k ∩ S).card ≤ W := fun k =>
    (Finset.card_le_card fun j hj => by
      rcases Finset.mem_inter.mp hj with ⟨hjC, hjS⟩; have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hjC).1
      have hbd := (Finset.mem_filter.mp hjC).2; have hkp : (k + 1) * P = k * P + P := by ring
      have hlo : m₉ - (k + 1) * P ≤ j := by omega
      have hhi : j < m₉ - (k + 1) * P + P := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hjS⟩).trans (hwin (m₉ - (k + 1) * P))
  have hsub_u : S ⊆ (Finset.range (N + 1)).biUnion (fun k => C k ∩ S) := fun j hj => by
    have hjm : j < m₉ := (Finset.mem_filter.mp (hS hj)).2
    let k := (m₉ - 1 - j) / P
    have hk1 : k * P ≤ m₉ - 1 - j := Nat.div_mul_le_self _ _
    have hdm : k * P + (m₉ - 1 - j) % P = m₉ - 1 - j := by rw [mul_comm]; exact Nat.div_add_mod (m₉ - 1 - j) P
    have hm : (m₉ - 1 - j) % P < P := Nat.mod_lt (m₉ - 1 - j) hP
    have hmul : (k + 1) * P = k * P + P := by ring
    have hk_lt : k < N + 1 := Nat.lt_succ_of_le ((Nat.div_le_self (m₉ - 1 - j) P).trans (by omega))
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hk1, by omega⟩, hj⟩⟩
  have hdisj := pairwiseDisjoint_pblocks (P := P) (M := N + 1) (fun j => m₉ - 1 - j) (fun k => C k ∩ S)
    fun k j hj => (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
  have hk_step : ∀ k : ℕ, ∑ j ∈ C (k + 1) ∩ S, cramerBinomW N j ≤ ((W : ℝ) / (P : ℝ)) * ∑ y ∈ C k, cramerBinomW N y := fun k => by
    by_cases hne : (C (k + 1) ∩ S).Nonempty
    · rcases hne with ⟨j₀, hj₀⟩; have hj₀_C := Finset.mem_filter.mp (Finset.mem_inter.mp hj₀).1
      have hk1_le : (k + 1) * P ≤ m₉ := by have := Finset.mem_range.mp hj₀_C.1; have := hj₀_C.2.1; omega
      have hCk_eq : C k = Finset.Ico (m₉ - (k + 1) * P) (m₉ - k * P) := by ext y; simp only [C, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      have hkp : (k + 1) * P = k * P + P := by ring
      have hCk_card : (C k).card = P := by rw [hCk_eq, Nat.card_Ico, hkp]; omega
      exact window_block_sum_step hP _ _ (hC_card_le (k + 1)) hCk_card fun j hj y hy => by
        have hjC := Finset.mem_filter.mp (Finset.mem_inter.mp hj).1; have hj_lt : j < m₉ := Finset.mem_range.mp hjC.1
        have hyI := Finset.mem_Ico.mp (hCk_eq ▸ hy); have hjm_lo : j < m₉ - (k + 1) * P := by have := hjC.2.1; omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j ≤ y by omega)
        rw [cramerBinomW_eq_of_le (by omega), cramerBinomW_eq_of_le (by omega), hd]
        exact binom_walk_up (L := N) cramerP0_pos cramerQ0_pos cramerP0_add_cramerQ0
          (by simpa [hm_eq] using hm_hi) d j (by simpa [hm_eq] using (show j + d ≤ m₉ by omega))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => cramerBinomW_nonneg _ _)
  have hsum_tail : ∑ k ∈ Finset.range N, ∑ y ∈ C k, cramerBinomW N y ≤ ∑ y ∈ Finset.range m₉, cramerBinomW N y := by
    have hdisj2 := pairwiseDisjoint_pblocks (P := P) (M := N) (fun j => m₉ - 1 - j) C fun k j hj => (Finset.mem_filter.mp hj).2
    have hsub : (Finset.range N).biUnion C ⊆ Finset.range m₉ := fun y hy => by
      rw [Finset.mem_biUnion] at hy; rcases hy with ⟨_, _, hyC⟩; exact (Finset.mem_filter.mp hyC).1
    rw [← Finset.sum_biUnion hdisj2]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => cramerBinomW_nonneg _ _)
  exact window_biUnion_sum_bound hP hc_nn hcap C S (Finset.range m₉) hsub_u hdisj (hC_card_le 0) hk_step hsum_tail

private lemma cramerBinomW_sum_le_of_window_cap_gen {N W P : ℕ} {c_mode : ℝ} (hP : 0 < P) (hc_nn : 0 ≤ c_mode)
    (hcap : ∀ j, cramerBinomW N j ≤ c_mode) (hm_hi : Nat.floor (((N : ℝ) + 1) * cramerP0) ≤ N)
    (hsum_all : ∑ y ∈ Finset.range (N + 1), cramerBinomW N y = 1) (S : Finset ℕ)
    (hwin : ∀ x : ℕ, ((Finset.Ico x (x + P)).filter (· ∈ S)).card ≤ W) :
    ∑ j ∈ S, cramerBinomW N j ≤ (W : ℝ) / (P : ℝ) + 2 * (W : ℝ) * c_mode := by
  set m₉ := Nat.floor (((N : ℝ) + 1) * cramerP0) with hm₉_def
  let S₀ := S.filter (· ≤ N); let S_lo := S₀.filter (· < m₉); let S_hi := S₀.filter (fun j => ¬ j < m₉)
  have hS_eq : ∑ j ∈ S, cramerBinomW N j = ∑ j ∈ S₀, cramerBinomW N j := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnj => by
      have hgt : ¬ (j ≤ N) := fun hj => hnj (Finset.mem_filter.mpr ⟨‹_›, hj⟩); unfold cramerBinomW; simp [hgt]
  have hS₀_part : ∑ j ∈ S₀, cramerBinomW N j = ∑ j ∈ S_lo, cramerBinomW N j + ∑ j ∈ S_hi, cramerBinomW N j :=
    (Finset.sum_filter_add_sum_filter_not S₀ (· < m₉) (cramerBinomW N)).symm
  have hwin_sub : ∀ T : Finset ℕ, T ⊆ S → ∀ x : ℕ, ((Finset.Ico x (x + P)).filter (· ∈ T)).card ≤ W := fun T hT x =>
    (Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hT (Finset.mem_filter.mp hj).2⟩).trans (hwin x)
  have hlo := cramerBinomW_window_lo_le hP hc_nn hcap hm₉_def hm_hi
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2), (Finset.mem_filter.mp hj).2⟩)
    (hwin_sub S_lo ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
  have hhi := cramerBinomW_window_hi_le hP hc_nn hcap hm₉_def
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2), not_lt.mp (Finset.mem_filter.mp hj).2⟩)
    (hwin_sub S_hi ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
  have hsum_split : ∑ y ∈ Finset.range m₉, cramerBinomW N y + ∑ y ∈ Finset.Ico m₉ (N + 1), cramerBinomW N y = 1 := by
    rw [Finset.sum_range_add_sum_Ico (cramerBinomW N) (by omega : m₉ ≤ N + 1)]; exact hsum_all
  have hlo' : ∑ j ∈ S_lo, cramerBinomW N j ≤ ((W : ℝ) / (P : ℝ)) * (∑ y ∈ Finset.range m₉, cramerBinomW N y) + (W : ℝ) * c_mode := hlo
  have hhi' : ∑ j ∈ S_hi, cramerBinomW N j ≤ ((W : ℝ) / (P : ℝ)) * (∑ y ∈ Finset.Ico m₉ (N + 1), cramerBinomW N y) + (W : ℝ) * c_mode := hhi
  calc ∑ j ∈ S, cramerBinomW N j = ∑ j ∈ S_lo, cramerBinomW N j + ∑ j ∈ S_hi, cramerBinomW N j := by rw [hS_eq, hS₀_part]
    _ ≤ ((W : ℝ) / (P : ℝ)) * (∑ y ∈ Finset.range m₉, cramerBinomW N y + ∑ y ∈ Finset.Ico m₉ (N + 1), cramerBinomW N y) + 2 * (W : ℝ) * c_mode := by linarith [hlo', hhi']
    _ = (W : ℝ) / (P : ℝ) + 2 * (W : ℝ) * c_mode := by rw [hsum_split, mul_one]

/-- **Unimodal Window-Density Sum Theorem:** If every `P`-length interval meets `S` in at most `W`
points, then `∑_{j ∈ S} cramerBinomW 90000 j ≤ W / P + 2 * W / 125`. -/
theorem cramerBinomW_90000_sum_le_of_window_cap {W P : ℕ} (hP : 0 < P) (S : Finset ℕ)
    (hwin : ∀ x : ℕ, ((Finset.Ico x (x + P)).filter (· ∈ S)).card ≤ W) :
    ∑ j ∈ S, cramerBinomW 90000 j ≤ (W : ℝ) / (P : ℝ) + 2 * (W : ℝ) / 125 := by
  have h := cramerBinomW_sum_le_of_window_cap_gen (N := 90000) (c_mode := 1 / 126) hP (by norm_num)
    binom_90000_le_one_div_126 (cramerMode9_bounds.2.trans (by decide)) binom_sum_90000_eq_one S hwin
  have hW : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W; linarith

/-! ## 4. Tightened Strip (`≤ 6 / 125`) & Unconditional Short-Block Stubborn Absorption -/

private lemma tiltedNSliceMat_filter_sum_le {L r₀ R a₀ : ℕ} (h3R : 3 * R = 90000) (ξ : ZMod (2 ^ L))
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ a₁ ∈ (Finset.range (3 * (r₀ + R) + 1)).filter P, tiltedNSliceMat L ξ r₀ R a₀ a₁ ≤
      ∑ j ∈ ((Finset.range (3 * (r₀ + R) + 1)).filter (fun a₁ => P a₁ ∧ a₀ ≤ a₁)).image (fun a₁ => a₁ - a₀),
        cramerBinomW 90000 j := by
  let F := (Finset.range (3 * (r₀ + R) + 1)).filter (fun a₁ => P a₁ ∧ a₀ ≤ a₁)
  have hF_sub : F ⊆ (Finset.range (3 * (r₀ + R) + 1)).filter P := fun a₁ ha₁ =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha₁).1, (Finset.mem_filter.mp ha₁).2.1⟩
  have hsum_eq : ∑ a₁ ∈ (Finset.range (3 * (r₀ + R) + 1)).filter P, tiltedNSliceMat L ξ r₀ R a₀ a₁ =
      ∑ a₁ ∈ F, tiltedNSliceMat L ξ r₀ R a₀ a₁ := by
    symm; refine Finset.sum_subset hF_sub fun a₁ ha₁ hnF => ?_
    rcases Finset.mem_filter.mp ha₁ with ⟨hr, hp⟩
    exact tiltedNSliceMat_eq_zero_of_lt L ξ r₀ R a₀ a₁ (by by_contra hge; exact hnF (Finset.mem_filter.mpr ⟨hr, hp, Nat.le_of_not_lt hge⟩))
  have hinj : Set.InjOn (fun a₁ : ℕ => a₁ - a₀) F := fun x hx y hy heq => by
    have hx0 := (Finset.mem_filter.mp hx).2.2; have hy0 := (Finset.mem_filter.mp hy).2.2; dsimp only at heq; omega
  rw [hsum_eq]
  calc ∑ a₁ ∈ F, tiltedNSliceMat L ξ r₀ R a₀ a₁
      ≤ ∑ a₁ ∈ F, cramerBinomW 90000 (a₁ - a₀) := Finset.sum_le_sum fun a₁ ha₁ => by
        simpa [h3R] using tiltedNSliceMat_le_binom L ξ r₀ R a₀ a₁ (Finset.mem_filter.mp ha₁).2.2
    _ = _ := (Finset.sum_image fun _ h1 _ h2 h => hinj h1 h2 h).symm

/-- Tightened width-`6` `30000`-slice boundary strip bound: `≤ 6 / 126 ≤ 6 / 125`. -/
lemma tiltedNSliceMat_30000_strip_le_6_div_125 (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ a₀ : ℕ) :
    ∑ a₁ ∈ (Finset.range (3 * (r₀ + 30000) + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned (r₀ + 30000) a₁),
      tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ ≤ 6 / 125 := by
  let r₁ := r₀ + 30000
  let A_strip := (Finset.range (3 * r₁ + 1)).filter
    (fun a₁ => 2 ^ (3 * r₁) < 3 ^ a₁ ∧ 3 ^ a₁ ≤ 2 ^ (3 * (r₁ + 2) + 2))
  have hA_card : A_strip.card ≤ 6 := by
    have hsub : A_strip ⊆ (Finset.range (3 * r₁ + 9)).filter
        (fun a => 2 ^ (3 * r₁) < 3 ^ a ∧ 3 ^ a ≤ 2 ^ (3 * (r₁ + 2) + 2)) := by
      intro a ha; rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp ha.1) (by omega)), ha.2⟩
    exact (Finset.card_le_card hsub).trans (three_step_meander_strip_card_le_six r₁)
  let F := A_strip.filter (fun a₁ => a₀ ≤ a₁)
  have hF_sub : F ⊆ (Finset.range (3 * r₁ + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned r₁ a₁) := fun a₁ ha₁ => by
    rcases Finset.mem_filter.mp ha₁ with ⟨hA, _⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, by unfold IsThreeStepCushioned; exact not_lt.mpr (Finset.mem_filter.mp hA).2.2⟩
  have hsum_eq : ∑ a₁ ∈ (Finset.range (3 * r₁ + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned r₁ a₁),
        tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ =
      ∑ a₁ ∈ F, tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ := by
    symm; refine Finset.sum_subset hF_sub fun a₁ ha₁ hnF => ?_
    rw [Finset.mem_filter] at ha₁
    by_cases hpow : 3 ^ a₁ ≤ 2 ^ (3 * r₁)
    · exact tiltedNSliceMat_support_valid ξ (by decide : 1 ≤ 30000) hpow
    · by_cases ha_lt : a₁ < a₀
      · exact tiltedNSliceMat_eq_zero_of_lt L ξ r₀ 30000 a₀ a₁ ha_lt
      · exfalso; apply hnF
        have hnc : 3 ^ a₁ ≤ 2 ^ (3 * (r₁ + 2) + 2) := by
          unfold IsThreeStepCushioned at ha₁; rw [show 3 * (r₁ + 2) + 2 = 3 * r₁ + 8 by omega]; exact Nat.le_of_not_lt ha₁.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha₁.1, Nat.lt_of_not_ge hpow, hnc⟩, Nat.le_of_not_lt ha_lt⟩
  let S := F.image (fun a₁ => a₁ - a₀)
  have hinj : Set.InjOn (fun a₁ : ℕ => a₁ - a₀) F := fun x hx y hy heq => by
    have hx0 := (Finset.mem_filter.mp hx).2; have hy0 := (Finset.mem_filter.mp hy).2; dsimp only at heq; omega
  rw [hsum_eq]
  calc ∑ a₁ ∈ F, tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ ≤ ∑ a₁ ∈ F, cramerBinomW 90000 (a₁ - a₀) :=
        Finset.sum_le_sum fun a₁ ha₁ => by simpa using tiltedNSliceMat_le_binom L ξ r₀ 30000 a₀ a₁ (Finset.mem_filter.mp ha₁).2
    _ = ∑ j ∈ S, cramerBinomW 90000 j := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ (6 : ℝ) * (1 / 126 : ℝ) :=
        window_card_zero_cap (by norm_num) binom_90000_le_one_div_126 S ((Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hA_card)
    _ ≤ 6 / 125 := by norm_num

/-- `3`-adically shallow stubborn state of block width `≤ 3` (`v₃(s₀) ∈ {4, 5, 6}`). -/
def IsShortStubborn3 (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) : Prop :=
  IsStubbornState L ξ r a ∧ ¬ ((3 : ℤ) ^ 7 ∣ srem (L - 3 * r) (proj3Residue L ξ r a))

/-- `3`-adically shallow stubborn state of block width `≤ 12` (`4 ≤ v₃(s₀) < 16`). -/
def IsShortStubborn12 (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) : Prop :=
  IsStubbornState L ξ r a ∧ ¬ ((3 : ℤ) ^ 16 ∣ srem (L - 3 * r) (proj3Residue L ξ r a))

/-- `3`-adically deep stubborn state (`3 ^ 16 ∣ s₀`). -/
def IsDeepStubborn16 (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) : Prop :=
  IsStubbornState L ξ r a ∧ ((3 : ℤ) ^ 16 ∣ srem (L - 3 * r) (proj3Residue L ξ r a))

/-- Total Cramér-tilted DP mass on `IsDeepStubborn16 L ξ r` at slice `r`. -/
noncomputable def tiltedDeepStubborn16Mass (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range (3 * r + 1)).filter (IsDeepStubborn16 L ξ r), tiltedDPBlock L ξ r a

lemma tiltedDeepStubborn16Mass_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) :
    0 ≤ tiltedDeepStubborn16Mass L ξ r :=
  Finset.sum_nonneg fun a _ => tiltedDPBlock_nonneg L ξ r a

private lemma same_qline_fiber_card_le {L r W n : ℕ} (ξ : ZMod (2 ^ L))
    (_hne : ∀ a : ℕ, srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0)
    (hn4 : 4 ≤ n) (hn : n ≤ 4 + W)
    {T : Finset ℕ}
    (hT : ∀ a ∈ T, (81 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a) ∧
      ¬ ((3 : ℤ) ^ n ∣ srem (L - 3 * r) (proj3Residue L ξ r a)))
    (a_ref : ℕ) :
    (T.filter (fun a => (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L ξ r a) =
      (3 : ℤ) ^ (a_ref + 1) * srem (L - 3 * r) (proj3Residue L ξ r a_ref))).card ≤ W := by
  let F := T.filter (fun a => (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L ξ r a) =
    (3 : ℤ) ^ (a_ref + 1) * srem (L - 3 * r) (proj3Residue L ξ r a_ref))
  by_cases hneF : F.Nonempty
  · let a_min := F.min' hneF; have ha_min_mem : a_min ∈ F := F.min'_mem hneF
    have hq_min := (Finset.mem_filter.mp ha_min_mem).2
    have hF_sub : F ⊆ Finset.Ico a_min (a_min + W) := fun a ha => by
      have ha_ge : a_min ≤ a := F.min'_le a ha; have hq_a := (Finset.mem_filter.mp ha).2
      have hspec := hT a (Finset.mem_filter.mp ha).1; have hspec_min := hT a_min (Finset.mem_filter.mp ha_min_mem).1
      have hs_eq : (3 : ℤ) ^ (a - a_min) * srem (L - 3 * r) (proj3Residue L ξ r a) =
          srem (L - 3 * r) (proj3Residue L ξ r a_min) := by
        have hmul : (3 : ℤ) ^ (a_min + 1) * ((3 : ℤ) ^ (a - a_min) * srem (L - 3 * r) (proj3Residue L ξ r a)) =
            (3 : ℤ) ^ (a_min + 1) * srem (L - 3 * r) (proj3Residue L ξ r a_min) := by
          rw [← mul_assoc, ← pow_add, show a_min + 1 + (a - a_min) = a + 1 by omega, hq_a, ← hq_min]
        exact mul_left_cancel₀ (by positivity) hmul
      have hlt_n : a - a_min < n - 4 := by
        by_contra hge
        have hdvd4 : (3 : ℤ) ^ (n - 4) ∣ (3 : ℤ) ^ (a - a_min) :=
          ⟨(3 : ℤ) ^ (a - a_min - (n - 4)), by rw [← pow_add]; congr 1; omega⟩
        have hdvdn : (3 : ℤ) ^ n ∣ srem (L - 3 * r) (proj3Residue L ξ r a_min) := by
          rw [← hs_eq, show (3 : ℤ) ^ n = (3 : ℤ) ^ (n - 4) * (3 : ℤ) ^ 4 by rw [← pow_add]; congr 1; omega]
          exact mul_dvd_mul hdvd4 (by simpa [show (81 : ℤ) = (3 : ℤ) ^ 4 by norm_num] using hspec.1)
        exact hspec_min.2 hdvdn
      exact Finset.mem_Ico.mpr ⟨ha_ge, by omega⟩
    exact (Finset.card_le_card hF_sub).trans (by simp [Nat.card_Ico])
  · change F.card ≤ W; rw [Finset.not_nonempty_iff_eq_empty.mp hneF, Finset.card_empty]; exact Nat.zero_le W

private lemma interval_card_le_of_gap_nine_and_fiber {W : ℕ} (Q : ℕ → ℤ) (T : Finset ℕ)
    (hgap : ∀ a₁ ∈ T, ∀ a₂ ∈ T, a₁ ≤ a₂ → Q a₁ ≠ Q a₂ → a₁ + 9 ≤ a₂)
    (hfiber : ∀ a_ref : ℕ, (T.filter (fun a => Q a = Q a_ref)).card ≤ W) (x : ℕ) :
    ((Finset.Ico x (x + (W + 8))).filter (· ∈ T)).card ≤ W := by
  let I := (Finset.Ico x (x + (W + 8))).filter (· ∈ T)
  by_cases hsame : ∀ a₁ ∈ I, ∀ a₂ ∈ I, Q a₁ = Q a₂
  · by_cases hne : I.Nonempty
    · rcases hne with ⟨a_ref, ha_ref⟩
      exact (Finset.card_le_card (fun a ha => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp ha).2, hsame a ha a_ref ha_ref⟩)).trans (hfiber a_ref)
    · change I.card ≤ W; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le W
  · push Not at hsame; rcases hsame with ⟨a₁, ha₁, a₂, ha₂, hq_ne⟩
    let a₀ := I.min' ⟨a₁, ha₁⟩; have ha₀ : a₀ ∈ I := I.min'_mem ⟨a₁, ha₁⟩
    let I_diff := I.filter (fun v => Q v ≠ Q a₀)
    have hId_ne : I_diff.Nonempty := by
      by_cases h1 : Q a₁ ≠ Q a₀
      · exact ⟨a₁, Finset.mem_filter.mpr ⟨ha₁, h1⟩⟩
      · exact ⟨a₂, Finset.mem_filter.mpr ⟨ha₂, fun h2 => hq_ne (by push Not at h1; rw [h1, h2])⟩⟩
    let v_min := I_diff.min' hId_ne
    have hv_mem := (Finset.mem_filter.mp (I_diff.min'_mem hId_ne)).1
    have hv_ne := (Finset.mem_filter.mp (I_diff.min'_mem hId_ne)).2
    have ha₀_lt_v : a₀ < v_min := by
      have hle := I.min'_le v_min hv_mem; have hne : a₀ ≠ v_min := fun h => hv_ne (by rw [h]); omega
    let I_before := I.filter (· < v_min)
    let u₀ := I_before.max' ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, ha₀_lt_v⟩⟩
    have hu₀_mem := (Finset.mem_filter.mp (I_before.max'_mem ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, ha₀_lt_v⟩⟩)).1
    have hu₀_lt_v := (Finset.mem_filter.mp (I_before.max'_mem ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, ha₀_lt_v⟩⟩)).2
    have hu₀_q : Q u₀ = Q a₀ := by
      by_contra hne; have := I_diff.min'_le u₀ (Finset.mem_filter.mpr ⟨hu₀_mem, hne⟩); omega
    have hgap_uv : u₀ + 9 ≤ v_min :=
      hgap u₀ (Finset.mem_filter.mp hu₀_mem).2 v_min (Finset.mem_filter.mp hv_mem).2 hu₀_lt_v.le (by rw [hu₀_q]; exact hv_ne.symm)
    let G := Finset.Ico (u₀ + 1) (u₀ + 9)
    have hG_sub : G ⊆ Finset.Ico x (x + (W + 8)) := fun d hd => by
      have hd1 := Finset.mem_Ico.mp hd; have huI := Finset.mem_Ico.mp (Finset.mem_filter.mp hu₀_mem).1
      have hvI := Finset.mem_Ico.mp (Finset.mem_filter.mp hv_mem).1; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hdisj : Disjoint I G := Finset.disjoint_left.mpr fun d hdI hdG => by
      have hd1 := Finset.mem_Ico.mp hdG; have hle := I_before.le_max' d (Finset.mem_filter.mpr ⟨hdI, by omega⟩); omega
    have hcard_union : I.card + G.card ≤ (Finset.Ico x (x + (W + 8))).card := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hG_sub)
    have hG_card : G.card = 8 := by dsimp [G]; rw [Nat.card_Ico]; omega
    have hIco_card : (Finset.Ico x (x + (W + 8))).card = W + 8 := by rw [Nat.card_Ico]; omega
    change I.card ≤ W; rw [hG_card, hIco_card] at hcard_union; omega

private lemma shortStubborn_window_shift_cap {L r a₀ W n : ℕ} (hrL : 3 * r ≤ L)
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L - 3 * r)) (hn4 : 4 ≤ n) (hn : n ≤ 4 + W)
    (P_sub : ℕ → Prop) [DecidablePred P_sub]
    (hP_spec : ∀ a : ℕ, P_sub a → IsStubbornState L ξ r a ∧ ¬ ((3 : ℤ) ^ n ∣ srem (L - 3 * r) (proj3Residue L ξ r a))) :
    ∀ x : ℕ, ((Finset.Ico x (x + (W + 8))).filter (· ∈ ((Finset.range (3 * r + 1)).filter
      (fun a₁ => P_sub a₁ ∧ a₀ ≤ a₁)).image (fun a₁ => a₁ - a₀))).card ≤ W := by
  let T := (Finset.range (3 * r + 1)).filter P_sub
  let Q : ℕ → ℤ := fun a => (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L ξ r a)
  have hne : ∀ a : ℕ, srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 := fun a => srem_proj3Residue_ne_zero_of_circDist_lt hrL ξ hξ hdist
  have hwin_T := interval_card_le_of_gap_nine_and_fiber Q T
    (fun a₁ ha₁ a₂ ha₂ ha hq => same_slice_stubborn_interblock_gap_ge_nine ha ξ
      (hP_spec a₁ (Finset.mem_filter.mp ha₁).2).1.2.1 (hP_spec a₂ (Finset.mem_filter.mp ha₂).2).1.2.1
      (fun heq => hq (by dsimp [Q]; rw [heq, ← mul_assoc, ← pow_add, show a₁ + 1 + (a₂ - a₁) = a₂ + 1 by omega]))
      (hP_spec a₁ (Finset.mem_filter.mp ha₁).2).1.2.2.1)
    (same_qline_fiber_card_le ξ hne hn4 hn fun a ha =>
      ⟨(hP_spec a (Finset.mem_filter.mp ha).2).1.2.2.1, (hP_spec a (Finset.mem_filter.mp ha).2).2⟩)
  intro x
  refine (Finset.card_le_card_of_injOn (fun j => j + a₀) (fun j hj => ?_) (fun j₁ _ j₂ _ h => by dsimp only at h; omega)).trans (hwin_T (x + a₀))
  rcases Finset.mem_filter.mp hj with ⟨hxI, hjS⟩; rcases Finset.mem_image.mp hjS with ⟨a₁, ha₁F, ha₁_eq⟩
  have ha₁_mem := Finset.mem_filter.mp ha₁F; have ha₁_ge := ha₁_mem.2.2; have hx_bounds := Finset.mem_Ico.mp hxI
  dsimp only; rw [show j + a₀ = a₁ by omega]
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_filter.mpr ⟨ha₁_mem.1, ha₁_mem.2.1⟩⟩

private lemma shortStubborn_nslice_R_cap {L r₀ R a₀ W n : ℕ} (h3R : 3 * R = 90000)
    (hr1 : 3 * (r₀ + R) ≤ L) (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L - 3 * (r₀ + R)))
    (hn4 : 4 ≤ n) (hn : n ≤ 4 + W) (P_sub : ℕ → Prop) [DecidablePred P_sub]
    (hP_spec : ∀ a : ℕ, P_sub a → IsStubbornState L ξ (r₀ + R) a ∧
      ¬ ((3 : ℤ) ^ n ∣ srem (L - 3 * (r₀ + R)) (proj3Residue L ξ (r₀ + R) a))) :
    ∑ a₁ ∈ (Finset.range (3 * (r₀ + R) + 1)).filter P_sub, tiltedNSliceMat L ξ r₀ R a₀ a₁ ≤
      (W : ℝ) / ((W + 8 : ℕ) : ℝ) + 2 * (W : ℝ) / 125 :=
  (tiltedNSliceMat_filter_sum_le h3R ξ P_sub (r₀ := r₀) (a₀ := a₀)).trans
    (cramerBinomW_90000_sum_le_of_window_cap (W := W) (P := W + 8) (by omega) _
      (shortStubborn_window_shift_cap (a₀ := a₀) hr1 ξ hξ hdist hn4 hn P_sub hP_spec))

/-- Unconditional `30000`-slice Cramér transition cap onto `IsShortStubborn3`: `≤ 441 / 1375 < 1 / 3`. -/
theorem shortStubborn3_nslice_30000_le_441_div_1375 {L r₀ a₀ : ℕ} (hr1 : 3 * (r₀ + 30000) ≤ L)
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L - 3 * (r₀ + 30000))) :
    ∑ a₁ ∈ (Finset.range (3 * (r₀ + 30000) + 1)).filter (IsShortStubborn3 L ξ (r₀ + 30000)),
      tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ ≤ (441 / 1375 : ℝ) :=
  (shortStubborn_nslice_R_cap (R := 30000) (a₀ := a₀) (W := 3) (n := 7) (by decide) hr1 ξ hξ hdist
    (by omega) (by omega) (IsShortStubborn3 L ξ (r₀ + 30000)) (fun _ ha => ha)).trans_eq (by norm_num)

/-- Unconditional `30000`-slice Cramér transition cap onto `IsShortStubborn12`: `≤ 99 / 125`. -/
theorem shortStubborn12_nslice_30000_le_99_div_125 {L r₀ a₀ : ℕ} (hr1 : 3 * (r₀ + 30000) ≤ L)
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L - 3 * (r₀ + 30000))) :
    ∑ a₁ ∈ (Finset.range (3 * (r₀ + 30000) + 1)).filter (IsShortStubborn12 L ξ (r₀ + 30000)),
      tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ ≤ (99 / 125 : ℝ) :=
  (shortStubborn_nslice_R_cap (R := 30000) (a₀ := a₀) (W := 12) (n := 16) (by decide) hr1 ξ hξ hdist
    (by omega) (by omega) (IsShortStubborn12 L ξ (r₀ + 30000)) (fun _ ha => ha)).trans_eq (by norm_num)

end CollatzAnalytic.StubbornBlockGapAndShortBlockBinomCore

-- APAF Bioinformatics | StubbornBlockGapAndShortBlockBinomCore.lean | Approved | 2026-12-11
