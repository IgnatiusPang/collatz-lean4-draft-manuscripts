/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.PositiveOffsetCycleExitAndFoil1dBase

/-!
# Positive-Offset Cycle Ballot-Exit, `Foil 1d` Coupling, & `3x + c` Residue Dictionary (`#594`)

**Explicit Scope Note (Non-Closure `Side A` Framing):**
This module is a structural framing theorem and periodic-vs-nonperiodic reduction. It does **not**
claim closure of the non-periodic Cramér-bulk lower bound
`C₉ * (L + 1) ^ 10 < 3 * z` for `z ∈ Z_L^(+1)`, nor a proof of the full Collatz conjecture.

Pairs with `PositiveOffsetCycleExitAndFoil1dBase.lean` to establish four unconditional
(`0`-premise) structural pillars separating the `0^+` and `0^-` boundaries of `Z_L^(+1)`:

1. Opposite-sign periodic cycle-slope dichotomy & constructive `ℕ` finite ballot-exit bound.
2. Coupled `(x₀ + c)` shifted-state polynomial tube vs. `Foil 1d` (`x₀ = 1`, `c_L = 2^L - 1`).
3. All-offset `2^L` congruence-to-orbit equivalence, multiplicative `3x + c` residue dictionary
   `(c * z) mod 2^L` on `Z_L^(+1)`, and exact `0^+ ↔ 0^-` reflection `2^L - z`.
4. Wu-horizon record-floor framing reduction isolating `C₉ * (L + 1)^10 < 3 * z` on `Z_L^(+1)`.
-/

namespace CollatzAnalytic.PositiveOffsetCycleExitAndResidueDictionaryCore

open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.UnifiedBallotConeCollatzReductionCore
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore
open CollatzAnalytic.PositiveOffsetCycleExitAndFoil1dBase

/-! ## 3. All-Offset `2^L` Congruence Equivalence, Multiplicative Dictionary, & `0^+` / `0^-` Reflection -/

/-- For every odd `c : ℤ`, `2^L ∣ 3^m * x₀ + c * wordC L w` holds if and only if `w` agrees with
the actual parity trajectory `offsetWord c x₀` on `[0, L)`. -/
theorem dvd_three_pow_mul_add_offset_wordC_iff_offsetWord_eq {c : ℤ} (hc : c % 2 = 1)
    (L : ℕ) (x₀ : ℤ) (w : ℕ → Bool) :
    (2 : ℤ) ^ L ∣ (3 : ℤ) ^ onesTotal L w * x₀ + c * (wordC L w : ℤ) ↔
      ∀ k : ℕ, k < L → w k = offsetWord c x₀ k := by
  constructor
  · induction L with
    | zero =>
        intro _ k hk; omega
    | succ L ih =>
        intro hdvd
        have hstep_dvd : (2 : ℤ) ^ L ∣
            (3 : ℤ) ^ onesTotal L w * x₀ + c * (wordC L w : ℤ) := by
          rw [onesTotal_succ, wordC_succ] at hdvd
          have hsub : (2 : ℤ) ^ L ∣
              (3 : ℤ) ^ (onesTotal L w + if w L = true then 1 else 0) * x₀ +
                c * ((if w L = true then 3 * wordC L w + 2 ^ L else wordC L w : ℕ) : ℤ) :=
            dvd_trans (by rw [pow_succ]; exact dvd_mul_right _ _) hdvd
          cases hwL : w L
          · simpa [hwL] using hsub
          · simp only [hwL, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
              Nat.cast_pow] at hsub
            have h3 : (2 : ℤ) ^ L ∣
                (3 : ℤ) * ((3 : ℤ) ^ onesTotal L w * x₀ + c * (wordC L w : ℤ)) := by
              have hc2 : (2 : ℤ) ^ L ∣ c * (2 : ℤ) ^ L := dvd_mul_left _ _
              have heq : (3 : ℤ) * ((3 : ℤ) ^ onesTotal L w * x₀ + c * (wordC L w : ℤ)) =
                  ((3 : ℤ) ^ (onesTotal L w + 1) * x₀ +
                    c * (3 * (wordC L w : ℤ) + (2 : ℤ) ^ L)) - c * (2 : ℤ) ^ L := by
                rw [pow_succ]; ring
              rw [heq]
              exact dvd_sub hsub hc2
            have hcop : IsCoprime ((2 : ℤ) ^ L) (3 : ℤ) :=
              (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow_left
            exact hcop.dvd_of_dvd_mul_left h3
        have hprev := ih hstep_dvd
        have hC_eq : wordC L w = wordC L (offsetWord c x₀) := by
          have hgen : ∀ n : ℕ, (∀ k < n, w k = offsetWord c x₀ k) →
              wordC n w = wordC n (offsetWord c x₀) := by
            intro n hn
            induction n with
            | zero => simp [wordC]
            | succ n ihn =>
                rw [wordC_succ, wordC_succ, hn n (by omega), ihn (fun k hk => hn k (by omega))]
          exact hgen L hprev
        have hm_eq : onesTotal L w = onesTotal L (offsetWord c x₀) := by
          have hgen : ∀ n : ℕ, (∀ k < n, w k = offsetWord c x₀ k) →
              onesTotal n w = onesTotal n (offsetWord c x₀) := by
            intro n hn
            induction n with
            | zero => simp [onesTotal]
            | succ n ihn =>
                rw [onesTotal_succ, onesTotal_succ, hn n (by omega), ihn (fun k hk => hn k (by omega))]
          exact hgen L hprev
        have hblk := iterOffsetShortcut_unshifted_block_eq hc L x₀
        rw [← hm_eq, ← hC_eq] at hblk
        have hlast : w L = offsetWord c x₀ L := by
          rw [onesTotal_succ, wordC_succ] at hdvd
          cases hwL : w L
          · simp only [hwL, Bool.false_eq_true, ↓reduceIte, add_zero] at hdvd
            rw [← hblk] at hdvd
            have h2dvd : (2 : ℤ) ∣ iterOffsetShortcut c L x₀ := by
              rcases hdvd with ⟨q, hq⟩
              refine ⟨q, ?_⟩
              have hpos : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
              apply mul_left_cancel₀ hpos.ne'
              rw [pow_succ] at hq
              linarith
            have hev : iterOffsetShortcut c L x₀ % 2 = 0 := by rcases h2dvd with ⟨q, hq⟩; omega
            simp [offsetWord, hev]
          · simp only [hwL, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
              Nat.cast_pow] at hdvd
            have heq : (3 : ℤ) ^ (onesTotal L w + 1) * x₀ +
                c * (3 * (wordC L w : ℤ) + (2 : ℤ) ^ L) =
                (2 : ℤ) ^ L * (3 * iterOffsetShortcut c L x₀ + c) := by
              rw [pow_succ]
              have h3b := congrArg (fun t : ℤ => 3 * t) hblk
              linarith
            rw [heq] at hdvd
            have h2dvd : (2 : ℤ) ∣ 3 * iterOffsetShortcut c L x₀ + c := by
              rcases hdvd with ⟨q, hq⟩
              refine ⟨q, ?_⟩
              have hpos : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
              apply mul_left_cancel₀ hpos.ne'
              rw [pow_succ] at hq
              linarith
            have hodd : iterOffsetShortcut c L x₀ % 2 = 1 := by
              rcases h2dvd with ⟨q, hq⟩; omega
            simp [offsetWord, hodd]
        intro k hk
        by_cases hkn : k = L
        · subst hkn; exact hlast
        · exact hprev k (by omega)
  · intro hmatch
    have hC_eq : wordC L w = wordC L (offsetWord c x₀) := by
      have hgen : ∀ n : ℕ, (∀ k < n, w k = offsetWord c x₀ k) →
          wordC n w = wordC n (offsetWord c x₀) := by
        intro n hn
        induction n with
        | zero => simp [wordC]
        | succ n ihn =>
            rw [wordC_succ, wordC_succ, hn n (by omega), ihn (fun k hk => hn k (by omega))]
      exact hgen L hmatch
    have hm_eq : onesTotal L w = onesTotal L (offsetWord c x₀) := by
      have hgen : ∀ n : ℕ, (∀ k < n, w k = offsetWord c x₀ k) →
          onesTotal n w = onesTotal n (offsetWord c x₀) := by
        intro n hn
        induction n with
        | zero => simp [onesTotal]
        | succ n ihn =>
            rw [onesTotal_succ, onesTotal_succ, hn n (by omega), ihn (fun k hk => hn k (by omega))]
      exact hgen L hmatch
    rw [hm_eq, hC_eq]
    exact ⟨iterOffsetShortcut c L x₀, (iterOffsetShortcut_unshifted_block_eq hc L x₀).symm⟩

/-- Every strict-ballot word `w` of length `L ≥ 1` determines a unique odd residue `z ∈ Z_L^(+1)`
(`z < 2^L`, `z % 2 = 1`, `2^L ∣ 3^m * z + wordC L w`). -/
theorem exists_unique_zPlusOne_of_strictBallot {L : ℕ} {w : ℕ → Bool}
    (hL : 1 ≤ L) (hw : IsStrictBallotWord L w) :
    ∃! z : ℕ, z < 2 ^ L ∧ z % 2 = 1 ∧ 2 ^ L ∣ 3 ^ onesTotal L w * z + wordC L w := by
  set m := onesTotal L w
  have hw0 : w 0 = true := by
    have h1 := hw 1 le_rfl hL
    have ho1 : onesTotal 1 w = if w 0 = true then 1 else 0 := by
      rw [onesTotal_succ]; simp [onesTotal]
    rw [ho1] at h1
    cases h0 : w 0
    · simp [h0] at h1
    · rfl
  have hC_odd : wordC L w % 2 = 1 := by
    have hC_mod : ∀ n : ℕ, 1 ≤ n → wordC n w % 2 = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
          rw [wordC_succ]
          by_cases h0 : n = 0
          · subst h0; simp [hw0, wordC]
          · have ih' := ih (by omega)
            have h2n : (2 ^ n) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
            cases w n <;> simp [ih']; omega
    exact hC_mod L hL
  have hcop : IsUnit ((3 ^ m : ℕ) : ZMod (2 ^ L)) :=
    (ZMod.isUnit_iff_coprime (3 ^ m) (2 ^ L)).mpr
      ((Nat.coprime_comm.mp (Nat.coprime_two_left.mpr (by decide : Odd 3))).pow m L)
  let uinv : ZMod (2 ^ L) := ((hcop.unit⁻¹ : (ZMod (2 ^ L))ˣ) : ZMod (2 ^ L))
  let z_zm : ZMod (2 ^ L) := -uinv * (wordC L w : ZMod (2 ^ L))
  let z : ℕ := z_zm.val
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hz_lt : z < 2 ^ L := ZMod.val_lt z_zm
  have hdvd : 2 ^ L ∣ 3 ^ m * z + wordC L w := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val z_zm]
    dsimp only [z_zm]
    have hmul : ((3 ^ m : ℕ) : ZMod (2 ^ L)) * uinv = 1 := hcop.unit.mul_inv
    calc ((3 ^ m : ℕ) : ZMod (2 ^ L)) * (-uinv * (wordC L w : ZMod (2 ^ L))) +
            (wordC L w : ZMod (2 ^ L))
        = -(((3 ^ m : ℕ) : ZMod (2 ^ L)) * uinv) * (wordC L w : ZMod (2 ^ L)) +
            (wordC L w : ZMod (2 ^ L)) := by ring
      _ = 0 := by rw [hmul]; ring
  have hz_odd : z % 2 = 1 := by
    have h2 : 2 ∣ 3 ^ m * z + wordC L w := dvd_trans (dvd_pow_self 2 (by omega)) hdvd
    have hsum : (3 ^ m * z + wordC L w) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
    have h3m : (3 ^ m) % 2 = 1 := three_pow_mod_two m
    have hmul_mod : (3 ^ m * z) % 2 = z % 2 := by
      rw [Nat.mul_mod, h3m, one_mul, Nat.mod_mod]
    omega
  refine ⟨z, ⟨hz_lt, hz_odd, hdvd⟩, fun y ⟨hy_lt, _, hy_dvd⟩ => ?_⟩
  have heq_zm : (y : ZMod (2 ^ L)) = (z : ZMod (2 ^ L)) := by
    have hy0 : ((3 ^ m * y + wordC L w : ℕ) : ZMod (2 ^ L)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hy_dvd
    have hz0 : ((3 ^ m * z + wordC L w : ℕ) : ZMod (2 ^ L)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_add, Nat.cast_mul] at hy0 hz0
    have hmul_eq : ((3 ^ m : ℕ) : ZMod (2 ^ L)) * (y : ZMod (2 ^ L)) =
        ((3 ^ m : ℕ) : ZMod (2 ^ L)) * (z : ZMod (2 ^ L)) :=
      add_right_cancel (hy0.trans hz0.symm)
    exact hcop.mul_left_cancel hmul_eq
  have hv := congrArg ZMod.val heq_zm
  rw [ZMod.val_natCast_of_lt hy_lt, ZMod.val_natCast_of_lt hz_lt] at hv
  exact hv

/-- **Multiplicative `3x + c` Residue Dictionary & Exact `0^+` / `0^-` Reflection:**
If `z ∈ Z_L^(+1)` represents a strict-ballot word `w`, then for every odd `c : ℤ`:
1. `w` matches `offsetWord c x₀` on `[0, L)` iff `2^L ∣ x₀ - c * z`.
2. `x_c := ((c * z) % 2^L).toNat` is the unique minimal natural seed realizing `w` under `3x + c`.
3. At `c = -1`, `2^L - z` realizes the exact same word `w` under `3x - 1` (`0^+ ↔ 0^-`). -/
theorem offset_residue_mul_dictionary_and_sign_reflection {L z : ℕ} {w : ℕ → Bool}
    (hL : 1 ≤ L) (hz_lt : z < 2 ^ L) (hz_odd : z % 2 = 1)
    (hz_dvd : 2 ^ L ∣ 3 ^ onesTotal L w * z + wordC L w) :
    (∀ {c x₀ : ℤ}, c % 2 = 1 →
      ((∀ k : ℕ, k < L → w k = offsetWord c x₀ k) ↔ (2 : ℤ) ^ L ∣ x₀ - c * (z : ℤ))) ∧
    (∀ {c : ℤ}, c % 2 = 1 →
      let x_c := ((c * (z : ℤ)) % (2 : ℤ) ^ L).toNat
      x_c < 2 ^ L ∧ x_c % 2 = 1 ∧
        (∀ k : ℕ, k < L → w k = offsetWord c (x_c : ℤ) k) ∧
        (∀ x₀ : ℕ, (∀ k : ℕ, k < L → w k = offsetWord c (x₀ : ℤ) k) → x_c ≤ x₀)) ∧
    (1 ≤ 2 ^ L - z ∧ 2 ^ L - z < 2 ^ L ∧
      ∀ k : ℕ, k < L → w k = offsetWord (-1) ((2 ^ L - z : ℕ) : ℤ) k) := by
  set m := onesTotal L w
  have hz_dvd_z : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ m * (z : ℤ) + (wordC L w : ℤ) := by
    exact_mod_cast hz_dvd
  have hiff : ∀ {c x₀ : ℤ}, c % 2 = 1 →
      ((∀ k : ℕ, k < L → w k = offsetWord c x₀ k) ↔ (2 : ℤ) ^ L ∣ x₀ - c * (z : ℤ)) := by
    intro c x₀ hc
    rw [← dvd_three_pow_mul_add_offset_wordC_iff_offsetWord_eq hc L x₀ w]
    have hrel : (3 : ℤ) ^ m * x₀ + c * (wordC L w : ℤ) =
        (3 : ℤ) ^ m * (x₀ - c * (z : ℤ)) + c * ((3 : ℤ) ^ m * (z : ℤ) + (wordC L w : ℤ)) := by ring
    have hcop : IsCoprime ((2 : ℤ) ^ L) ((3 : ℤ) ^ m) :=
      (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
    constructor
    · intro hd
      have hterm : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ m * (x₀ - c * (z : ℤ)) := by
        have hsub : (3 : ℤ) ^ m * (x₀ - c * (z : ℤ)) =
            ((3 : ℤ) ^ m * x₀ + c * (wordC L w : ℤ)) -
              c * ((3 : ℤ) ^ m * (z : ℤ) + (wordC L w : ℤ)) := by linarith
        rw [hsub]
        exact dvd_sub hd (dvd_mul_of_dvd_right hz_dvd_z c)
      exact hcop.dvd_of_dvd_mul_left hterm
    · intro hd
      rw [hrel]
      exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hz_dvd_z c)
  have hmin_part : ∀ {c : ℤ}, c % 2 = 1 →
      let x_c := ((c * (z : ℤ)) % (2 : ℤ) ^ L).toNat
      x_c < 2 ^ L ∧ x_c % 2 = 1 ∧
        (∀ k : ℕ, k < L → w k = offsetWord c (x_c : ℤ) k) ∧
        (∀ x₀ : ℕ, (∀ k : ℕ, k < L → w k = offsetWord c (x₀ : ℤ) k) → x_c ≤ x₀) := by
    intro c hc x_c
    have h2L_pos : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
    have hrem_nn : 0 ≤ (c * (z : ℤ)) % (2 : ℤ) ^ L := Int.emod_nonneg _ h2L_pos.ne'
    have hrem_lt : (c * (z : ℤ)) % (2 : ℤ) ^ L < (2 : ℤ) ^ L := Int.emod_lt_of_pos _ h2L_pos
    have hxc_cast : (x_c : ℤ) = (c * (z : ℤ)) % (2 : ℤ) ^ L := Int.toNat_of_nonneg hrem_nn
    have hxc_lt : x_c < 2 ^ L := by exact_mod_cast (hxc_cast.symm ▸ hrem_lt)
    have hxc_dvd : (2 : ℤ) ^ L ∣ (x_c : ℤ) - c * (z : ℤ) := by
      rw [hxc_cast]
      refine ⟨-(c * (z : ℤ) / (2 : ℤ) ^ L), ?_⟩
      have hdm := Int.emod_add_mul_ediv (c * (z : ℤ)) ((2 : ℤ) ^ L)
      linarith
    have hxc_odd : x_c % 2 = 1 := by
      have h2d : (2 : ℤ) ∣ (x_c : ℤ) - c * (z : ℤ) :=
        dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hxc_dvd
      rcases h2d with ⟨q, hq⟩
      have hz_zodd : (z : ℤ) % 2 = 1 := by exact_mod_cast hz_odd
      have hcz : (c * (z : ℤ)) % 2 = 1 := by
        rw [Int.mul_emod, hc, hz_zodd]; norm_num
      omega
    have hxc_match := (hiff hc).mpr hxc_dvd
    refine ⟨hxc_lt, hxc_odd, hxc_match, fun x₀ hx₀_match => ?_⟩
    have hx₀_dvd := (hiff hc).mp hx₀_match
    rcases hx₀_dvd with ⟨q, hq⟩
    have hmod_eq : (x₀ : ℤ) % (2 : ℤ) ^ L = (x_c : ℤ) := by
      rw [hxc_cast]
      have hx_eq : (x₀ : ℤ) = c * (z : ℤ) + (2 : ℤ) ^ L * q := by linarith
      rw [hx_eq, Int.add_mul_emod_self_left]
    have hle_z : (x_c : ℤ) ≤ (x₀ : ℤ) := by
      rw [← hmod_eq]
      have hdm := Int.emod_add_mul_ediv (x₀ : ℤ) ((2 : ℤ) ^ L)
      have hq_nn : 0 ≤ (x₀ : ℤ) / (2 : ℤ) ^ L := Int.ediv_nonneg (Int.natCast_nonneg x₀) (le_of_lt h2L_pos)
      nlinarith
    exact_mod_cast hle_z
  have hrefl : 1 ≤ 2 ^ L - z ∧ 2 ^ L - z < 2 ^ L ∧
      ∀ k : ℕ, k < L → w k = offsetWord (-1) ((2 ^ L - z : ℕ) : ℤ) k := by
    have hz_pos : 1 ≤ z := by omega
    refine ⟨by omega, by omega, (hiff (by norm_num : (-1 : ℤ) % 2 = 1)).mpr ?_⟩
    refine ⟨1, ?_⟩
    have hcast : ((2 ^ L - z : ℕ) : ℤ) = (2 : ℤ) ^ L - (z : ℤ) := by
      rw [Int.ofNat_sub (le_of_lt hz_lt)]; push_cast; rfl
    rw [hcast]; ring
  exact ⟨hiff, hmin_part, hrefl⟩

/-! ## 4. Wu-Horizon Record-Floor Framing Reduction (`Side A`, Non-Closure of Open Bulk) -/

/-- Reduces `#550`'s divergence and large-cycle elimination directly to the single open
non-periodic record-floor inequality `C₉ * (L + 1)^10 < 3 * z` on `Z_L^(+1)` for `L ≥ L₀`. -/
theorem wu_horizon_record_floor_collatz_reduction :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ L₀ : ℕ,
        (∀ L : ℕ, L₀ ≤ L → ∀ z : ℕ, z < 2 ^ L →
          ∀ w : ℕ → Bool, IsStrictBallotWord L w →
            2 ^ L ∣ 3 ^ onesTotal L w * z + wordC L w →
            C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) < 3 * (z : ℝ)) →
        ∃ X₀ : ℕ,
          (∀ n : ℕ, 1 ≤ n → ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop) ∧
          (∀ S x_min : ℕ, 1 ≤ S → max 3 X₀ ≤ x_min →
            iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) → False) ∧
          ((∀ x : ℕ, 2 ≤ x → x < X₀ → ∃ t : ℕ, iterShortcut t x < x) →
            ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, iterShortcut t n = 1) := by
  obtain ⟨C₉, hC9_pos, hred⟩ := unconditional_unified_ballot_cone_collatz_reduction
  obtain ⟨B_lin, hlin⟩ := exists_linear_horizon_below_wu_threshold hC9_pos
  refine ⟨C₉, hC9_pos, fun L₀ hfloor => ?_⟩
  obtain ⟨X₀_nat, hX₀_gt⟩ := exists_nat_gt (C₉ * ((L₀ + 1 : ℕ) : ℝ) ^ (10 : ℕ) / 3)
  let X₀ : ℕ := max X₀_nat (max (2 ^ L₀) (2 ^ max B_lin 1))
  refine ⟨X₀, hred X₀ (fun x₀ hx₀ hcone => ?_)⟩
  have hX₀_wu : C₉ * ((L₀ + 1 : ℕ) : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) := by
    have hx_ge : (X₀_nat : ℝ) ≤ (x₀ : ℝ) := by
      exact_mod_cast (le_trans (le_max_left _ _) hx₀)
    linarith
  have hx_ge_2B : 2 ^ max B_lin 1 ≤ x₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx₀)
  obtain ⟨b, hb_ge, hb_lo, hb_hi⟩ := exists_dyadic_shell_ge hx_ge_2B
  have hb_Blin : B_lin ≤ b := le_trans (le_max_left _ _) hb_ge
  have hb_pos : 1 ≤ b := le_trans (le_max_right _ _) hb_ge
  have h21b_wu : C₉ * ((21 * b : ℕ) : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) := by
    have hlt := (hlin b hb_Blin).2
    have hble : (2 ^ b : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hb_lo
    linarith
  have hwu_max : ∃ L : ℕ, L₀ ≤ L ∧ C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) ∧
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
    have hex_big : ∃ K : ℕ, 3 * (x₀ : ℝ) ≤ C₉ * ((K + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
      obtain ⟨K, hK⟩ := exists_nat_gt (3 * (x₀ : ℝ) / C₉)
      refine ⟨K, ?_⟩
      have hK1 : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
        have h1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
        calc (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ K + 1)
          _ = ((K + 1 : ℕ) : ℝ) ^ 1 := by ring
          _ ≤ ((K + 1 : ℕ) : ℝ) ^ (10 : ℕ) := pow_le_pow_right₀ h1 (by decide)
      have hmul := mul_le_mul_of_nonneg_left hK1 (le_of_lt hC9_pos)
      have hgt : 3 * (x₀ : ℝ) < C₉ * (K : ℝ) := by
        rw [div_lt_iff₀ hC9_pos] at hK; linarith
      linarith
    classical
    let L := Nat.find hex_big
    have hL_spec := Nat.find_spec hex_big
    have hL_ge : L₀ ≤ L := by
      by_contra hlt
      have hpow : ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) ≤ ((L₀ + 1 : ℕ) : ℝ) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : L + 1 ≤ L₀ + 1)) 10
      have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt hC9_pos)
      linarith
    have hL_lt : C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) := by
      by_cases hL_eq : L = 0
      · rw [hL_eq]
        simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero]
        exact_mod_cast (by omega : 0 < 3 * x₀)
      · have hmin := Nat.find_min hex_big (by omega : L - 1 < L)
        push Not at hmin
        have hEq : L - 1 + 1 = L := Nat.sub_add_cancel (by omega)
        rwa [hEq] at hmin
    exact ⟨L, hL_ge, hL_lt, hL_spec⟩
  obtain ⟨L, hL_ge, hL_wu, hL_top⟩ := hwu_max
  have h21b_le_L : 21 * b ≤ L := by
    by_contra hlt
    have hpow : ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) ≤ ((21 * b : ℕ) : ℝ) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : L + 1 ≤ 21 * b)) 10
    have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt hC9_pos)
    linarith
  have hx_lt_2L : x₀ < 2 ^ L :=
    lt_of_lt_of_le hb_hi (Nat.pow_le_pow_right (by decide) (by omega))
  set w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
  have hstrict : IsStrictBallotWord L w := fun t ht1 htL => by
    have ht_wu : C₉ * (t : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) := by
      have hp : (t : ℝ) ^ (10 : ℕ) ≤ (L : ℝ) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast htL) 10
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp (le_of_lt hC9_pos)) hL_wu
    exact hcone t ht1 ht_wu
  have hfl := hfloor L hL_ge x₀ hx_lt_2L w hstrict (iterShortcut_wordC_two_pow_dvd L x₀)
  linarith

/-! ## 5. Principal Declaration `#594` -/

/-- **Principal Declaration `#594` (`Side A` Structural Framing, Non-Closure):**
Unconditional (`0`-premise) Positive-Offset Cycle Ballot-Exit, `Foil 1d` Coupling, & `3x + c`
Multiplicative Residue Dictionary:
1. Opposite-sign periodic cycle-slope dichotomy (`3^m < 2^S` for `c > 0`, `2^S < 3^m` for `c < 0`)
   and constructive `ℕ` finite strict-ballot exit bound `L_exit = t₀ + 3^(m₀ + m_cyc) * S`.
2. Coupled `(x₀ + c)` shifted-state polynomial tube vs. the `Foil 1d` all-`1` witness (`x₀ = 1`,
   `c_L = 2^L - 1`).
3. All-offset `2^L` congruence-to-orbit equivalence, unique odd residue `z ∈ Z_L^(+1)`,
   multiplicative `3x + c` residue dictionary `(c * z) mod 2^L`, and `0^+ ↔ 0^-` reflection.
4. Wu-horizon record-floor framing reduction isolating `C₉ * (L + 1)^10 < 3 * z` on `Z_L^(+1)`. -/
theorem positive_offset_cycle_ballot_exit_and_residue_dictionary_core :
    ((∀ {c : ℤ} (_hc : c % 2 = 1) (L : ℕ) (x₀ : ℤ),
        (2 : ℤ) ^ L * iterOffsetShortcut c L x₀ =
          (3 : ℤ) ^ onesTotal L (offsetWord c x₀) * x₀ + c * (wordC L (offsetWord c x₀) : ℤ)) ∧
      (∀ {c x₀ : ℤ} {S : ℕ}, c % 2 = 1 → 1 ≤ S → 1 ≤ x₀ → iterOffsetShortcut c S x₀ = x₀ →
        1 ≤ wordC S (offsetWord c x₀) ∧ 1 ≤ onesTotal S (offsetWord c x₀) ∧
          (0 < c → 3 ^ onesTotal S (offsetWord c x₀) < 2 ^ S) ∧
          (c < 0 → 2 ^ S < 3 ^ onesTotal S (offsetWord c x₀))) ∧
      (∀ {c x₀ : ℤ} {t₀ S : ℕ}, 0 < c → c % 2 = 1 → 1 ≤ x₀ → 1 ≤ S →
        iterOffsetShortcut c S (iterOffsetShortcut c t₀ x₀) = iterOffsetShortcut c t₀ x₀ →
        let m₀ := onesTotal t₀ (offsetWord c x₀)
        let m_cyc := onesTotal S (offsetWord c (iterOffsetShortcut c t₀ x₀))
        let L_exit := t₀ + 3 ^ (m₀ + m_cyc) * S
        1 ≤ L_exit ∧ 3 ^ onesTotal L_exit (offsetWord c x₀) < 2 ^ L_exit ∧
          ∀ L : ℕ, L_exit ≤ L → ¬ IsStrictBallotWord L (offsetWord c x₀))) ∧
    ((∀ {c x₀ B L t : ℕ}, 1 ≤ c → c % 2 = 1 → x₀ + c ≤ B →
        IsStrictBallotWord L (offsetWord (c : ℤ) (x₀ : ℤ)) → 1 ≤ t → t ≤ L →
        let w := offsetWord (c : ℤ) (x₀ : ℤ)
        (3 : ℤ) ^ onesTotal t w * ((x₀ : ℤ) + c) ≤
            (2 : ℤ) ^ t * (iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) + c) ∧
          3 * (2 : ℤ) ^ t * (iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) + c) <
            (3 : ℤ) ^ onesTotal t w * ((B : ℤ) * ((t : ℤ) + 3))) ∧
      (∀ {L : ℕ}, 1 ≤ L →
        let c_L : ℤ := (2 : ℤ) ^ L - 1
        0 < c_L ∧ c_L % 2 = 1 ∧
          (∀ k : ℕ, k ≤ L → iterOffsetShortcut c_L k 1 + c_L = (3 : ℤ) ^ k * (2 : ℤ) ^ (L - k)) ∧
          (∀ k : ℕ, k < L → offsetWord c_L 1 k = true) ∧
          IsStrictBallotWord L (offsetWord c_L 1))) ∧
    ((∀ {c : ℤ} (_hc : c % 2 = 1) (L : ℕ) (x₀ : ℤ) (w : ℕ → Bool),
        (2 : ℤ) ^ L ∣ (3 : ℤ) ^ onesTotal L w * x₀ + c * (wordC L w : ℤ) ↔
          ∀ k : ℕ, k < L → w k = offsetWord c x₀ k) ∧
      (∀ {L : ℕ} {w : ℕ → Bool}, 1 ≤ L → IsStrictBallotWord L w →
        ∃! z : ℕ, z < 2 ^ L ∧ z % 2 = 1 ∧ 2 ^ L ∣ 3 ^ onesTotal L w * z + wordC L w) ∧
      (∀ {L z : ℕ} {w : ℕ → Bool}, 1 ≤ L → z < 2 ^ L → z % 2 = 1 →
        2 ^ L ∣ 3 ^ onesTotal L w * z + wordC L w →
        (∀ {c x₀ : ℤ}, c % 2 = 1 →
          ((∀ k : ℕ, k < L → w k = offsetWord c x₀ k) ↔ (2 : ℤ) ^ L ∣ x₀ - c * (z : ℤ))) ∧
        (∀ {c : ℤ}, c % 2 = 1 →
          let x_c := ((c * (z : ℤ)) % (2 : ℤ) ^ L).toNat
          x_c < 2 ^ L ∧ x_c % 2 = 1 ∧
            (∀ k : ℕ, k < L → w k = offsetWord c (x_c : ℤ) k) ∧
            (∀ x₀ : ℕ, (∀ k : ℕ, k < L → w k = offsetWord c (x₀ : ℤ) k) → x_c ≤ x₀)) ∧
        (1 ≤ 2 ^ L - z ∧ 2 ^ L - z < 2 ^ L ∧
          ∀ k : ℕ, k < L → w k = offsetWord (-1) ((2 ^ L - z : ℕ) : ℤ) k))) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ L₀ : ℕ,
        (∀ L : ℕ, L₀ ≤ L → ∀ z : ℕ, z < 2 ^ L →
          ∀ w : ℕ → Bool, IsStrictBallotWord L w →
            2 ^ L ∣ 3 ^ onesTotal L w * z + wordC L w →
            C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) < 3 * (z : ℝ)) →
        ∃ X₀ : ℕ,
          (∀ n : ℕ, 1 ≤ n → ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop) ∧
          (∀ S x_min : ℕ, 1 ≤ S → max 3 X₀ ≤ x_min →
            iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) → False) ∧
          ((∀ x : ℕ, 2 ≤ x → x < X₀ → ∃ t : ℕ, iterShortcut t x < x) →
            ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, iterShortcut t n = 1)) :=
  ⟨⟨fun hc L x₀ => iterOffsetShortcut_unshifted_block_eq hc L x₀,
    fun hco hS hx hcyc => offset_cycle_wordC_pos_and_slope_dichotomy hco hS hx hcyc,
    fun hcp hco hx hS hcyc => eventually_periodic_positive_offset_exits_strict_ballot hcp hco hx hS hcyc⟩,
   ⟨fun hcp hco hsc hst ht1 htL => positive_offset_shifted_state_tube_bound hcp hco hsc hst ht1 htL,
    fun hL => foil1d_all_ones_x0_one_strict_ballot hL⟩,
   ⟨fun hc L x₀ w => dvd_three_pow_mul_add_offset_wordC_iff_offsetWord_eq hc L x₀ w,
    fun hL hw => exists_unique_zPlusOne_of_strictBallot hL hw,
    fun hL hzl hzo hd => offset_residue_mul_dictionary_and_sign_reflection hL hzl hzo hd⟩,
   wu_horizon_record_floor_collatz_reduction⟩

end CollatzAnalytic.PositiveOffsetCycleExitAndResidueDictionaryCore

-- APAF Bioinformatics | PositiveOffsetCycleExitAndResidueDictionaryCore.lean | Approved | 2026-12-19
