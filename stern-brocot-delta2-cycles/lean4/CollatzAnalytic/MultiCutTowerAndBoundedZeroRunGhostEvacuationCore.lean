/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore

/-!
# Multi-Cut `2`-Adic / `3`-Adic Prefix Tower & Bounded Zero-Run Ghost Evacuation (`#582`)

Upgrades `#580` from single-zero-run (`1^u 0^r 1^b`) ghosts to arbitrary multi-cut prefix towers
and multi-run (`k = 2` arbitrary, `k ≤ 4` strict-ballot) supercritical ghost evacuation:

1. **Universal `zeroWordC` Tail-Split & Multi-Cut Divisibility Tower:**
   For every parity word `w : ℕ → Bool` and cut `Sⱼ ≤ S`,
   `zeroWordC S w = 3 ^ (onesTotal S w - onesTotal Sⱼ w) * zeroWordC Sⱼ w + 2 ^ Sⱼ * Q`.
   Consequently, at every interior `1`-run `[Hⱼ, Sⱼ)` (`Hⱼ ≤ Sⱼ ≤ S`), **every** periodic
   supercritical ghost (`2 ^ S + D = 3 ^ m`, `S ≤ 21 * B`, `2 ^ (21 * B) ∣ D * z + wordC S w`)
   and **every** real shifted `3x + c` orbit (`c` odd) obeys the `j`-th cut divisibility
   `2 ^ Sⱼ ∣ 3 ^ (onesTotal Hⱼ w) * (z + c) + c * zeroWordC Hⱼ w`.
2. **Interior `1`-Run Step Ceiling (`∀ r` Independence):**
   On target box `[0, 2 ^ (B + 1))` (`c = 1`), any `0`-run `[S_prev, S_prev + r)` followed by
   a non-empty `1`-run `[S_prev + r, S_cur)` obeys
   `2 ^ (S_cur - 1) < 3 ^ m_prev * 2 ^ (B + 1) + zeroWordC S_prev w`, independent of `r`.
3. **Unconditional `2`-Zero-Run Supercritical Ghost Evacuation (`∀ B ≥ 4`):**
   Every sub-horizon (`u₀ + r₁ + u₁ + r₂ + b ≤ 20 * B`) supercritical `doubleZeroRunWord` ghost
   (`u₀, r₁, u₁, r₂, b ≥ 1`, `2 ^ S + D = 3 ^ (u₀ + u₁ + b)`, `1 ≤ D`) satisfies `2 ^ (B + 1) ≤ z`,
   with **zero** strict-ballot assumption and **zero** weight cap.
4. **Strict-Ballot `4`-Cut Wall-1 Horizon Ceiling (`∀ B ≥ 6`):**
   Every Wall-1 witness `x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)` obeying a `4`-stage
   alternating cut chain `0 < H₁ < S₁ < H₂ < S₂ < H₃ < S₃ < H₄ < S₄ ≤ 21 * B` satisfies
   `S₄ < 20 * B < 21 * B`, forcing **every** Wall-1 witness at `21 * B` past `4` alternating zero-runs.
-/

namespace CollatzAnalytic.MultiCutTowerAndBoundedZeroRunGhostEvacuationCore

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.PuncturedShellLagariasUnificationCore
open CollatzAnalytic.RationalGhostShellAccumulationCore
open CollatzAnalytic.RationalGhostTopologicalDensityCore
open CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore
open CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore

/-! ## 1. Universal `zeroWordC` Tail-Split & Multi-Cut Divisibility Tower -/

lemma onesTotal_le_len (L : ℕ) (w : ℕ → Bool) : onesTotal L w ≤ L := by
  unfold onesTotal
  exact le_trans (Finset.card_filter_le _ _) (by simp)

lemma onesTotal_mono {a b : ℕ} (hab : a ≤ b) (w : ℕ → Bool) :
    onesTotal a w ≤ onesTotal b w := by
  unfold onesTotal
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

lemma zeroWordC_lt_two_pow_mul_three_pow :
    ∀ (L : ℕ) (w : ℕ → Bool), zeroWordC L w < 2 ^ L * 3 ^ onesTotal L w
  | 0, w => by simp [zeroWordC, onesTotal]
  | L + 1, w => by
      have ih := zeroWordC_lt_two_pow_mul_three_pow L w
      rw [zeroWordC, onesTotal_succ]
      cases hw : w L
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have h3 : 1 ≤ 3 ^ onesTotal L w := Nat.one_le_pow _ _ (by decide)
        have h2l : 2 ^ L ≤ 2 ^ L * 3 ^ onesTotal L w := Nat.le_mul_of_pos_right _ h3
        rw [pow_succ']
        linarith
      · simp only [↓reduceIte]
        rw [pow_succ', pow_succ]
        nlinarith

lemma zeroWordC_zeros_run (S₀ r : ℕ) (w : ℕ → Bool)
    (hfalse : ∀ j : ℕ, S₀ ≤ j → j < S₀ + r → w j = false) :
    onesTotal (S₀ + r) w = onesTotal S₀ w ∧
      zeroWordC (S₀ + r) w = zeroWordC S₀ w + 2 ^ S₀ * (2 ^ r - 1) := by
  induction r with
  | zero =>
      simp
  | succ r ih =>
      have hsub : ∀ j : ℕ, S₀ ≤ j → j < S₀ + r → w j = false := fun j hj1 hj2 =>
        hfalse j hj1 (by omega)
      obtain ⟨ih_ones, ih_zero⟩ := ih hsub
      have hsr : w (S₀ + r) = false := hfalse (S₀ + r) (by omega) (by omega)
      rw [show S₀ + (r + 1) = (S₀ + r) + 1 by ring, onesTotal_succ, zeroWordC, hsr]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih_ones, ih_zero, true_and]
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      have hsplit : 2 ^ (S₀ + r) = 2 ^ S₀ * 2 ^ r := pow_add 2 S₀ r
      have hsucc : 2 ^ (r + 1) - 1 = (2 ^ r - 1) + 2 ^ r := by
        rw [pow_succ']; omega
      rw [hsplit, hsucc]
      ring

/-- **Universal `zeroWordC` Tail-Split Identity:**
For every `Sⱼ, d : ℕ` and `w : ℕ → Bool`, splitting at `Sⱼ` isolates `2 ^ Sⱼ * Q` from the tail. -/
theorem zeroWordC_tail_split (Sⱼ d : ℕ) (w : ℕ → Bool) :
    ∃ Q : ℕ,
      zeroWordC (Sⱼ + d) w =
        3 ^ (onesTotal (Sⱼ + d) w - onesTotal Sⱼ w) * zeroWordC Sⱼ w + 2 ^ Sⱼ * Q := by
  induction d with
  | zero =>
      refine ⟨0, ?_⟩
      simp
  | succ d ih =>
      obtain ⟨Q, hQ⟩ := ih
      have hmono : onesTotal Sⱼ w ≤ onesTotal (Sⱼ + d) w :=
        onesTotal_mono (Nat.le_add_right Sⱼ d) w
      rw [show Sⱼ + (d + 1) = (Sⱼ + d) + 1 by ring, onesTotal_succ, zeroWordC]
      cases hw : w (Sⱼ + d)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        refine ⟨Q + 2 ^ d, ?_⟩
        rw [hQ, pow_add]
        ring
      · simp only [↓reduceIte]
        have hsub : onesTotal (Sⱼ + d) w + 1 - onesTotal Sⱼ w =
            (onesTotal (Sⱼ + d) w - onesTotal Sⱼ w) + 1 := by omega
        refine ⟨3 * Q, ?_⟩
        rw [hsub, pow_succ', hQ]
        ring

/-- **Multi-Cut Divisibility Tower (Supercritical Ghosts):**
Every periodic supercritical ghost (`2 ^ S + D = 3 ^ m`, `S ≤ 21 * B`, `2 ^ (21 * B) ∣ D * z + wordC S w`)
obeys `2 ^ Sⱼ ∣ 3 ^ (onesTotal Hⱼ w) * (z + 1) + zeroWordC Hⱼ w` at every interior `1`-run `[Hⱼ, Sⱼ)`. -/
theorem multi_cut_divisibility_tower_ghost {B Hⱼ Sⱼ S D z : ℕ} {w : ℕ → Bool}
    (hHS : Hⱼ ≤ Sⱼ) (hSS : Sⱼ ≤ S) (hS21 : S ≤ 21 * B)
    (htrue : ∀ j : ℕ, Hⱼ ≤ j → j < Sⱼ → w j = true)
    (hD_eq : 2 ^ S + D = 3 ^ onesTotal S w)
    (hdvd : 2 ^ (21 * B) ∣ D * z + wordC S w) :
    2 ^ Sⱼ ∣ 3 ^ onesTotal Hⱼ w * (z + 1) + zeroWordC Hⱼ w := by
  have hdef := wordC_add_two_pow_eq_three_pow_add_zeroWordC S w
  have hsum : 3 ^ onesTotal S w * (z + 1) + zeroWordC S w =
      (D * z + wordC S w) + 2 ^ S * (z + 1) := by
    have hDz : D * z + 2 ^ S * z = 3 ^ onesTotal S w * z := by
      rw [← add_mul, add_comm D, hD_eq]
    linarith
  have h2S_dvd : 2 ^ S ∣ 3 ^ onesTotal S w * (z + 1) + zeroWordC S w := by
    rw [hsum]
    exact dvd_add (dvd_trans (Nat.pow_dvd_pow 2 hS21) hdvd) (dvd_mul_right _ _)
  obtain ⟨Q, hQ⟩ := zeroWordC_tail_split Sⱼ (S - Sⱼ) w
  rw [Nat.add_sub_cancel' hSS] at hQ
  set m_tail := onesTotal S w - onesTotal Sⱼ w
  have hmono : onesTotal Sⱼ w ≤ onesTotal S w := onesTotal_mono hSS w
  have hm_split : onesTotal S w = m_tail + onesTotal Sⱼ w := by omega
  have hsplit_dvd : 2 ^ Sⱼ ∣
      3 ^ m_tail * (3 ^ onesTotal Sⱼ w * (z + 1) + zeroWordC Sⱼ w) + 2 ^ Sⱼ * Q := by
    have hrew : 3 ^ m_tail * (3 ^ onesTotal Sⱼ w * (z + 1) + zeroWordC Sⱼ w) + 2 ^ Sⱼ * Q =
        3 ^ onesTotal S w * (z + 1) + zeroWordC S w := by
      calc
        3 ^ m_tail * (3 ^ onesTotal Sⱼ w * (z + 1) + zeroWordC Sⱼ w) + 2 ^ Sⱼ * Q
            = 3 ^ (m_tail + onesTotal Sⱼ w) * (z + 1) + (3 ^ m_tail * zeroWordC Sⱼ w + 2 ^ Sⱼ * Q) := by
                rw [pow_add]; ring
        _ = 3 ^ onesTotal S w * (z + 1) + zeroWordC S w := by rw [← hm_split, ← hQ]
    rw [hrew]
    exact dvd_trans (Nat.pow_dvd_pow 2 hSS) h2S_dvd
  have h2Sj_dvd_mul : 2 ^ Sⱼ ∣ 3 ^ m_tail * (3 ^ onesTotal Sⱼ w * (z + 1) + zeroWordC Sⱼ w) :=
    (Nat.dvd_add_left (dvd_mul_right _ _)).mp hsplit_dvd
  have hcop_tail : Nat.Coprime (2 ^ Sⱼ) (3 ^ m_tail) := by
    simpa using (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow Sⱼ m_tail
  have hSj_dvd_mid : 2 ^ Sⱼ ∣ 3 ^ onesTotal Sⱼ w * (z + 1) + zeroWordC Sⱼ w :=
    hcop_tail.dvd_of_dvd_mul_left h2Sj_dvd_mul
  set b := Sⱼ - Hⱼ
  have hHb : Hⱼ + b = Sⱼ := Nat.add_sub_cancel' hHS
  have htrue' : ∀ j : ℕ, Hⱼ ≤ j → j < Hⱼ + b → w j = true := fun j hj1 hj2 =>
    htrue j hj1 (by omega)
  obtain ⟨hones, hzero⟩ := trailing_ones_onesTotal_and_zeroWordC Hⱼ b w htrue'
  rw [hHb] at hones hzero
  rw [hones, hzero, pow_add] at hSj_dvd_mid
  have hSj_dvd_run : 2 ^ Sⱼ ∣ 3 ^ b * (3 ^ onesTotal Hⱼ w * (z + 1) + zeroWordC Hⱼ w) := by
    simpa [pow_add, mul_add, mul_assoc, mul_left_comm, mul_comm] using hSj_dvd_mid
  have hcop_b : Nat.Coprime (2 ^ Sⱼ) (3 ^ b) := by
    simpa using (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow Sⱼ b
  exact hcop_b.dvd_of_dvd_mul_left hSj_dvd_run

/-- **Multi-Cut Divisibility Tower (Real `3x + c` Orbits, `∀ c` odd):**
At every interior `1`-run `[Hⱼ, Sⱼ)` (`Hⱼ ≤ Sⱼ ≤ L`),
`(2 : ℤ) ^ Sⱼ ∣ (3 : ℤ) ^ (onesTotal Hⱼ w) * (x₀ + c) + c * zeroWordC Hⱼ w`. -/
theorem multi_cut_divisibility_tower_orbit {c x₀ : ℤ} (hc : c % 2 = 1) {Hⱼ Sⱼ L : ℕ}
    (hHS : Hⱼ ≤ Sⱼ) (hSL : Sⱼ ≤ L)
    (htrue : ∀ j : ℕ, Hⱼ ≤ j → j < Sⱼ → offsetWord c x₀ j = true) :
    let w := offsetWord c x₀
    (2 : ℤ) ^ Sⱼ ∣ (3 : ℤ) ^ onesTotal Hⱼ w * (x₀ + c) + c * (zeroWordC Hⱼ w : ℤ) := by
  intro w
  have htel := iterOffsetShortcut_add_offset_block_eq hc L x₀
  have h2Sj_dvd_rhs : (2 : ℤ) ^ Sⱼ ∣
      (3 : ℤ) ^ onesTotal L w * (x₀ + c) + c * (zeroWordC L w : ℤ) := by
    refine dvd_trans (pow_dvd_pow (2 : ℤ) hSL) ?_
    exact ⟨iterOffsetShortcut c L x₀ + c, by simpa [w] using htel.symm⟩
  obtain ⟨Q, hQ⟩ := zeroWordC_tail_split Sⱼ (L - Sⱼ) w
  rw [Nat.add_sub_cancel' hSL] at hQ
  set m_tail := onesTotal L w - onesTotal Sⱼ w
  have hmono : onesTotal Sⱼ w ≤ onesTotal L w := onesTotal_mono hSL w
  have hm_split : onesTotal L w = m_tail + onesTotal Sⱼ w := by omega
  have hsplit_dvd : (2 : ℤ) ^ Sⱼ ∣
      (3 : ℤ) ^ m_tail * ((3 : ℤ) ^ onesTotal Sⱼ w * (x₀ + c) + c * (zeroWordC Sⱼ w : ℤ)) +
        (2 : ℤ) ^ Sⱼ * (c * (Q : ℤ)) := by
    have hQz : (zeroWordC L w : ℤ) =
        (3 : ℤ) ^ m_tail * (zeroWordC Sⱼ w : ℤ) + (2 : ℤ) ^ Sⱼ * (Q : ℤ) := by
      exact_mod_cast hQ
    have hpow3 : (3 : ℤ) ^ onesTotal L w = (3 : ℤ) ^ m_tail * (3 : ℤ) ^ onesTotal Sⱼ w := by
      rw [hm_split, pow_add]
    have hrew : (3 : ℤ) ^ m_tail *
          ((3 : ℤ) ^ onesTotal Sⱼ w * (x₀ + c) + c * (zeroWordC Sⱼ w : ℤ)) +
          (2 : ℤ) ^ Sⱼ * (c * (Q : ℤ)) =
        (3 : ℤ) ^ onesTotal L w * (x₀ + c) + c * (zeroWordC L w : ℤ) := by
      rw [hQz, hpow3]
      ring
    rwa [hrew]
  have h2Sj_dvd_mul : (2 : ℤ) ^ Sⱼ ∣
      (3 : ℤ) ^ m_tail * ((3 : ℤ) ^ onesTotal Sⱼ w * (x₀ + c) + c * (zeroWordC Sⱼ w : ℤ)) :=
    (Int.dvd_add_left (dvd_mul_right _ _)).mp hsplit_dvd
  have hcop_tail : IsCoprime ((2 : ℤ) ^ Sⱼ) ((3 : ℤ) ^ m_tail) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
  have hSj_dvd_mid : (2 : ℤ) ^ Sⱼ ∣
      (3 : ℤ) ^ onesTotal Sⱼ w * (x₀ + c) + c * (zeroWordC Sⱼ w : ℤ) :=
    hcop_tail.dvd_of_dvd_mul_left h2Sj_dvd_mul
  set b := Sⱼ - Hⱼ
  have hHb : Hⱼ + b = Sⱼ := Nat.add_sub_cancel' hHS
  have htrue' : ∀ j : ℕ, Hⱼ ≤ j → j < Hⱼ + b → w j = true := fun j hj1 hj2 =>
    htrue j hj1 (by omega)
  obtain ⟨hones, hzero⟩ := trailing_ones_onesTotal_and_zeroWordC Hⱼ b w htrue'
  rw [hHb] at hones hzero
  have hrew2 : (3 : ℤ) ^ onesTotal Sⱼ w * (x₀ + c) + c * (zeroWordC Sⱼ w : ℤ) =
      (3 : ℤ) ^ b * ((3 : ℤ) ^ onesTotal Hⱼ w * (x₀ + c) + c * (zeroWordC Hⱼ w : ℤ)) := by
    rw [hones, hzero]
    push_cast
    rw [pow_add]
    ring
  rw [hrew2] at hSj_dvd_mid
  have hcop_b : IsCoprime ((2 : ℤ) ^ Sⱼ) ((3 : ℤ) ^ b) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
  exact hcop_b.dvd_of_dvd_mul_left hSj_dvd_mid

/-! ## 2. Interior `1`-Run Step Ceiling & `k = 2` Arbitrary Ghost Evacuation (`∀ B ≥ 4`) -/

/-- **Interior `1`-Run Step Ceiling (`∀ r` independent):**
If `w` is `false` on `[S_prev, S_prev + r)` and `1`-run `[S_prev + r, S_cur)` has `u ≥ 1`,
then `2 ^ S_cur ∣ 3 ^ onesTotal S_prev w * (z + 1) + zeroWordC (S_prev + r) w` and
`z < 2 ^ (B + 1)` force `2 ^ (S_cur - 1) < 3 ^ onesTotal S_prev w * 2 ^ (B + 1) + zeroWordC S_prev w`. -/
theorem multi_cut_interior_step_ceiling {S_prev r u B z : ℕ} {w : ℕ → Bool}
    (hu : 1 ≤ u) (hz : z < 2 ^ (B + 1))
    (hfalse : ∀ j : ℕ, S_prev ≤ j → j < S_prev + r → w j = false)
    (hdvd : 2 ^ (S_prev + r + u) ∣ 3 ^ onesTotal S_prev w * (z + 1) + zeroWordC (S_prev + r) w) :
    2 ^ (S_prev + r + u - 1) < 3 ^ onesTotal S_prev w * 2 ^ (B + 1) + zeroWordC S_prev w := by
  have hpos : 0 < 3 ^ onesTotal S_prev w * (z + 1) + zeroWordC (S_prev + r) w :=
    Nat.add_pos_left (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.succ_pos z)) _
  have hle_dvd : 2 ^ (S_prev + r + u) ≤
      3 ^ onesTotal S_prev w * (z + 1) + zeroWordC (S_prev + r) w :=
    Nat.le_of_dvd hpos hdvd
  obtain ⟨_, hzero_r⟩ := zeroWordC_zeros_run S_prev r w hfalse
  have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hr_lt : 2 ^ r - 1 < 2 ^ r := by omega
  have hgap : 2 ^ S_prev * (2 ^ r - 1) < 2 ^ (S_prev + r) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hr_lt (by positivity)
  have hSr_le : 2 ^ (S_prev + r) ≤ 2 ^ (S_prev + r + u - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hS_eq : S_prev + r + u = (S_prev + r + u - 1) + 1 := by omega
  have hpow_cur : 2 ^ (S_prev + r + u) =
      2 ^ (S_prev + r + u - 1) + 2 ^ (S_prev + r + u - 1) := by
    calc
      2 ^ (S_prev + r + u) = 2 ^ ((S_prev + r + u - 1) + 1) := by rw [← hS_eq]
      _ = 2 * 2 ^ (S_prev + r + u - 1) := by rw [pow_succ']
      _ = 2 ^ (S_prev + r + u - 1) + 2 ^ (S_prev + r + u - 1) := by ring
  have hz1 : z + 1 ≤ 2 ^ (B + 1) := by omega
  have hmul_le : 3 ^ onesTotal S_prev w * (z + 1) ≤ 3 ^ onesTotal S_prev w * 2 ^ (B + 1) :=
    Nat.mul_le_mul_left _ hz1
  rw [hzero_r, hpow_cur] at hle_dvd
  have hstep1 : 2 ^ (S_prev + r + u - 1) + 2 ^ (S_prev + r + u - 1) <
      3 ^ onesTotal S_prev w * 2 ^ (B + 1) + zeroWordC S_prev w + 2 ^ (S_prev + r + u - 1) := by
    omega
  omega

/-- Parametric `2`-zero-run word `1 ^ u₀ 0 ^ r₁ 1 ^ u₁ 0 ^ r₂ 1 ^ b`:
`true` on `[0, u₀) ∪ [u₀ + r₁, u₀ + r₁ + u₁) ∪ [u₀ + r₁ + u₁ + r₂, ∞)`. -/
def doubleZeroRunWord (u₀ r₁ u₁ r₂ : ℕ) (k : ℕ) : Bool :=
  decide (k < u₀ ∨ (u₀ + r₁ ≤ k ∧ k < u₀ + r₁ + u₁) ∨ u₀ + r₁ + u₁ + r₂ ≤ k)

private lemma doubleZeroRun_eval_prefix (u₀ r₁ u₁ r₂ : ℕ) :
    onesTotal u₀ (doubleZeroRunWord u₀ r₁ u₁ r₂) = u₀ ∧
      zeroWordC u₀ (doubleZeroRunWord u₀ r₁ u₁ r₂) = 0 ∧
      onesTotal (u₀ + r₁) (doubleZeroRunWord u₀ r₁ u₁ r₂) = u₀ ∧
      onesTotal (u₀ + r₁ + u₁ + r₂) (doubleZeroRunWord u₀ r₁ u₁ r₂) = u₀ + u₁ := by
  set w := doubleZeroRunWord u₀ r₁ u₁ r₂
  have hpref : ∀ t ≤ u₀, onesTotal t w = t ∧ zeroWordC t w = 0 := by
    intro t
    induction t with
    | zero => intro _; simp [onesTotal, zeroWordC]
    | succ t ih =>
        intro ht
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        have hwt : w t = true := by simp [w, doubleZeroRunWord]; omega
        rw [onesTotal_succ, zeroWordC, hwt]
        simp only [↓reduceIte, ih1, ih2, mul_zero, and_self]
  obtain ⟨h1, h2⟩ := hpref u₀ le_rfl
  have hfalse1 : ∀ j, u₀ ≤ j → j < u₀ + r₁ → w j = false := fun j hj1 hj2 => by
    simp [w, doubleZeroRunWord]; omega
  obtain ⟨h3, _⟩ := zeroWordC_zeros_run u₀ r₁ w hfalse1
  have htrue1 : ∀ j, u₀ + r₁ ≤ j → j < u₀ + r₁ + u₁ → w j = true := fun j hj1 hj2 => by
    simp [w, doubleZeroRunWord]; omega
  obtain ⟨h4', _⟩ := trailing_ones_onesTotal_and_zeroWordC (u₀ + r₁) u₁ w htrue1
  have hfalse2 : ∀ j, u₀ + r₁ + u₁ ≤ j → j < u₀ + r₁ + u₁ + r₂ → w j = false := fun j hj1 hj2 => by
    simp [w, doubleZeroRunWord]; omega
  obtain ⟨h5, _⟩ := zeroWordC_zeros_run (u₀ + r₁ + u₁) r₂ w hfalse2
  refine ⟨h1, h2, by rw [h3, h1], by rw [h5, h4', h3, h1]⟩

private lemma five_pow_three_le_eight_pow_two (m : ℕ) :
    3 ^ (5 * m) ≤ 2 ^ (8 * m) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) m

private lemma twentyfive_pow_three_le_forty_pow_two (m : ℕ) :
    3 ^ (25 * m) ≤ 2 ^ (40 * m) := by
  rw [show 25 * m = 5 * (5 * m) by ring, show 40 * m = 8 * (5 * m) by ring]
  exact five_pow_three_le_eight_pow_two (5 * m)

private lemma doubleZeroRun_small_subhorizon_evacuation {B S D z : ℕ} {w : ℕ → Bool}
    (hB : 2 ≤ B) (hS_le : S ≤ 7 * B) (hw0 : w 0 = true) (hS_pos : 1 ≤ S)
    (hD_eq : 2 ^ S + D = 3 ^ onesTotal S w) (hD : 1 ≤ D)
    (hdvd : 2 ^ (21 * B) ∣ D * z + wordC S w) :
    2 ^ (B + 1) ≤ z := by
  set m := onesTotal S w
  set C := wordC S w
  have hm_le : m ≤ 7 * B := le_trans (onesTotal_le_len S w) hS_le
  have hC_pos : 1 ≤ C := wordC_ge_one_of_w_zero hw0 S hS_pos
  have hdef := wordC_add_two_pow_eq_three_pow_add_zeroWordC S w
  have hz_lt : zeroWordC S w < 2 ^ S * 3 ^ m := zeroWordC_lt_two_pow_mul_three_pow S w
  have hD_lt : D < 3 ^ m := by
    have h2S_pos : 1 ≤ 2 ^ S := Nat.one_le_pow S 2 (by decide)
    omega
  have hC_lt : C < 3 ^ m + 2 ^ S * 3 ^ m := by
    have h2S_pos : 1 ≤ 2 ^ S := Nat.one_le_pow S 2 (by decide)
    change wordC S w < 3 ^ onesTotal S w + 2 ^ S * 3 ^ onesTotal S w
    linarith
  have h3m_pow5 : (3 ^ m) ^ 5 ≤ 2 ^ (56 * B) := by
    rw [← pow_mul, mul_comm m 5]
    calc
      3 ^ (5 * m) ≤ 2 ^ (8 * m) := five_pow_three_le_eight_pow_two m
      _ ≤ 2 ^ (56 * B) := Nat.pow_le_pow_right (by decide) (by omega)
  have hrem_lt : 2 ^ (B + 1) + 1 + 2 ^ S < 2 ^ (7 * B + 2) := by
    have h2B1 : 2 ^ (B + 1) + 1 < 2 ^ (7 * B + 1) := by
      have hpow : 2 ^ (B + 1) < 2 ^ (7 * B) := Nat.pow_lt_pow_right (by decide) (by omega)
      have h2_7B : 1 ≤ 2 ^ (7 * B) := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ']
      omega
    have h2S_le : 2 ^ S ≤ 2 ^ (7 * B) := Nat.pow_le_pow_right (by decide) hS_le
    have h2S_le2 : 2 ^ S ≤ 2 ^ (7 * B + 1) :=
      le_trans h2S_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show 7 * B + 2 = (7 * B + 1) + 1 by ring, pow_succ']
    omega
  have hrem_pow5 : (2 ^ (B + 1) + 1 + 2 ^ S) ^ 5 < 2 ^ (35 * B + 10) := by
    have h1 := Nat.pow_lt_pow_left hrem_lt (by decide : 5 ≠ 0)
    rw [← pow_mul] at h1
    simpa [show (7 * B + 2) * 5 = 35 * B + 10 by ring] using h1
  have hbound_pow5 : (D * 2 ^ (B + 1) + C) ^ 5 < (2 ^ (21 * B)) ^ 5 := by
    have hmul_D : D * 2 ^ (B + 1) < 3 ^ m * 2 ^ (B + 1) :=
      Nat.mul_lt_mul_of_pos_right hD_lt (by positivity)
    have hsum_lt : D * 2 ^ (B + 1) + C < 3 ^ m * (2 ^ (B + 1) + 1 + 2 ^ S) := by
      calc
        D * 2 ^ (B + 1) + C < 3 ^ m * 2 ^ (B + 1) + (3 ^ m + 2 ^ S * 3 ^ m) := by omega
        _ = 3 ^ m * (2 ^ (B + 1) + 1 + 2 ^ S) := by ring
    have h5_lt : (D * 2 ^ (B + 1) + C) ^ 5 < (3 ^ m * (2 ^ (B + 1) + 1 + 2 ^ S)) ^ 5 :=
      Nat.pow_lt_pow_left hsum_lt (by decide : 5 ≠ 0)
    have h91 : 91 * B + 10 ≤ 105 * B := by omega
    calc
      (D * 2 ^ (B + 1) + C) ^ 5
          < (3 ^ m) ^ 5 * (2 ^ (B + 1) + 1 + 2 ^ S) ^ 5 := by simpa [mul_pow] using h5_lt
      _ < 2 ^ (56 * B) * 2 ^ (35 * B + 10) :=
            Nat.mul_lt_mul_of_le_of_lt' h3m_pow5 hrem_pow5 (by positivity)
      _ = 2 ^ (91 * B + 10) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (105 * B) := Nat.pow_le_pow_right (by decide) h91
      _ = (2 ^ (21 * B)) ^ 5 := by rw [← pow_mul]; ring_nf
  have hbound : D * 2 ^ (B + 1) + C < 2 ^ (21 * B) :=
    lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) hbound_pow5
  exact (fixed_rational_ghost_evacuates_target_shell D C B z hD hC_pos hbound).1 hdvd

/-- **Universal Sub-Horizon `doubleZeroRunWord` Supercritical Ghost Evacuation (`∀ B ≥ 4`):**
Every sub-horizon (`S = u₀ + r₁ + u₁ + r₂ + b ≤ 20 * B`) supercritical `2`-zero-run ghost
(`1 ≤ u₀, r₁, u₁, r₂, b`, `2 ^ S + D = 3 ^ (u₀ + u₁ + b)`, `1 ≤ D`) satisfies `2 ^ (B + 1) ≤ z`,
with **zero** strict-ballot assumption and **zero** weight cap on `m = u₀ + u₁ + b`. -/
theorem doubleZeroRun_subhorizon_supercritical_evacuates_target_shell
    {B u₀ r₁ u₁ r₂ b D z : ℕ}
    (hB : 4 ≤ B) (hu₀ : 1 ≤ u₀) (hr₁ : 1 ≤ r₁) (hu₁ : 1 ≤ u₁) (hr₂ : 1 ≤ r₂) (hb : 1 ≤ b)
    (hS_le : u₀ + r₁ + u₁ + r₂ + b ≤ 20 * B)
    (hD_eq : 2 ^ (u₀ + r₁ + u₁ + r₂ + b) + D = 3 ^ (u₀ + u₁ + b)) (hD : 1 ≤ D)
    (hdvd : 2 ^ (21 * B) ∣ D * z + wordC (u₀ + r₁ + u₁ + r₂ + b) (doubleZeroRunWord u₀ r₁ u₁ r₂)) :
    2 ^ (B + 1) ≤ z := by
  set S := u₀ + r₁ + u₁ + r₂ + b
  set w := doubleZeroRunWord u₀ r₁ u₁ r₂
  have htrue_tail : ∀ j, u₀ + r₁ + u₁ + r₂ ≤ j → j < u₀ + r₁ + u₁ + r₂ + b → w j = true :=
    fun j hj1 _ => by simp [w, doubleZeroRunWord, hj1]
  have hm_eval : onesTotal S w = u₀ + u₁ + b := by
    have h4 := (doubleZeroRun_eval_prefix u₀ r₁ u₁ r₂).2.2.2
    obtain ⟨ht, _⟩ := trailing_ones_onesTotal_and_zeroWordC (u₀ + r₁ + u₁ + r₂) b w htrue_tail
    change onesTotal (u₀ + r₁ + u₁ + r₂ + b) w = u₀ + u₁ + b
    rw [ht, h4]
  by_cases hS_small : S ≤ 7 * B
  · have hw0 : w 0 = true := by simp [w, doubleZeroRunWord]; exact Or.inl hu₀
    exact doubleZeroRun_small_subhorizon_evacuation (by omega) hS_small hw0 (by omega)
      (by simpa [hm_eval] using hD_eq) hD hdvd
  · by_cases hu0_hi : B + 2 ≤ u₀
    · have hS_pos : B + 2 ≤ S := by omega
      have h2B2_dvd_zc : 2 ^ (B + 2) ∣ zeroWordC S w := by
        have hz0 : zeroWordC u₀ w = 0 := (doubleZeroRun_eval_prefix u₀ r₁ u₁ r₂).2.1
        obtain ⟨Q, hQ⟩ := zeroWordC_tail_split u₀ (S - u₀) w
        rw [Nat.add_sub_cancel' (by omega), hz0, mul_zero, zero_add] at hQ
        rw [hQ]
        exact dvd_trans (Nat.pow_dvd_pow 2 hu0_hi) (dvd_mul_right _ _)
      have hdef := wordC_add_two_pow_eq_three_pow_add_zeroWordC S w
      rw [hm_eval] at hdef
      have hsum : 3 ^ (u₀ + u₁ + b) * (z + 1) + zeroWordC S w = (D * z + wordC S w) + 2 ^ S * (z + 1) := by
        have hDz : D * z + 2 ^ S * z = 3 ^ (u₀ + u₁ + b) * z := by
          rw [← add_mul, add_comm D, hD_eq]
        linarith
      have h2B2_dvd_rhs : 2 ^ (B + 2) ∣ (D * z + wordC S w) + 2 ^ S * (z + 1) :=
        dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd)
          (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hS_pos) _)
      rw [← hsum] at h2B2_dvd_rhs
      have hcop : Nat.Coprime (2 ^ (B + 2)) (3 ^ (u₀ + u₁ + b)) := by
        simpa using (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow (B + 2) (u₀ + u₁ + b)
      have hge_z1 : 2 ^ (B + 2) ≤ z + 1 :=
        Nat.le_of_dvd (Nat.succ_pos z) (hcop.dvd_of_dvd_mul_left ((Nat.dvd_add_left h2B2_dvd_zc).mp h2B2_dvd_rhs))
      rw [pow_succ'] at hge_z1
      have h2B1_pos : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    · by_contra hlt
      have hz : z < 2 ^ (B + 1) := by omega
      set S₁ := u₀ + r₁ + u₁
      set H₂ := S₁ + r₂
      have htrue1 : ∀ j, u₀ + r₁ ≤ j → j < S₁ → w j = true := fun j hj1 hj2 => by
        simp [w, doubleZeroRunWord]; omega
      have hcut1 := multi_cut_divisibility_tower_ghost (B := B) (Hⱼ := u₀ + r₁) (Sⱼ := S₁) (S := S)
        (by omega) (by omega) (by omega) htrue1 (by simpa [hm_eval] using hD_eq) hdvd
      have hfalse1 : ∀ j, u₀ ≤ j → j < u₀ + r₁ → w j = false := fun j hj1 hj2 => by
        simp [w, doubleZeroRunWord]; omega
      obtain ⟨hu0_ones, hz0_zero, hr1_ones, hH2_ones⟩ := doubleZeroRun_eval_prefix u₀ r₁ u₁ r₂
      have hcut1' : 2 ^ (u₀ + r₁ + u₁) ∣ 3 ^ onesTotal u₀ w * (z + 1) + zeroWordC (u₀ + r₁) w := by
        have hcut1_r : 2 ^ S₁ ∣ 3 ^ u₀ * (z + 1) + zeroWordC (u₀ + r₁) w := by
          dsimp [w] at *
          rwa [hr1_ones] at hcut1
        change 2 ^ (u₀ + r₁ + u₁) ∣ 3 ^ onesTotal u₀ w * (z + 1) + zeroWordC (u₀ + r₁) w
        dsimp [w]
        rw [hu0_ones]
        exact hcut1_r
      have hceil1 := multi_cut_interior_step_ceiling (S_prev := u₀) (r := r₁) (u := u₁)
        hu₁ hz hfalse1 hcut1'
      rw [hu0_ones, hz0_zero, add_zero] at hceil1
      have hpow5_S1 : 2 ^ (5 * (S₁ - 1)) < 2 ^ (13 * B + 13) := by
        have h1 : (2 ^ (S₁ - 1)) ^ 5 < (3 ^ u₀ * 2 ^ (B + 1)) ^ 5 :=
          Nat.pow_lt_pow_left hceil1 (by decide : 5 ≠ 0)
        rw [← pow_mul, mul_comm (S₁ - 1) 5, mul_pow, ← pow_mul, ← pow_mul, mul_comm u₀ 5] at h1
        have h3_u0 : 3 ^ (5 * u₀) ≤ 2 ^ (8 * B + 8) :=
          le_trans (five_pow_three_le_eight_pow_two u₀)
            (Nat.pow_le_pow_right (by decide) (by omega))
        have hmul_ub : 3 ^ (5 * u₀) * 2 ^ ((B + 1) * 5) ≤ 2 ^ (8 * B + 8) * 2 ^ ((B + 1) * 5) :=
          Nat.mul_le_mul_right _ h3_u0
        rw [← pow_add] at hmul_ub
        exact lt_of_lt_of_le h1 (by simpa [show 8 * B + 8 + (B + 1) * 5 = 13 * B + 13 by ring] using hmul_ub)
      have h5_S1_exp : 5 * (S₁ - 1) < 13 * B + 13 :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow5_S1
      have h5_m1 : 5 * (u₀ + u₁) ≤ 13 * B + 12 := by omega
      have h3m1_pow25 : (3 ^ (u₀ + u₁) * 2 ^ (B + 2)) ^ 25 < (2 ^ (7 * B)) ^ 25 := by
        have h3_25 : 3 ^ (25 * (u₀ + u₁)) ≤ 2 ^ (104 * B + 96) :=
          le_trans (twentyfive_pow_three_le_forty_pow_two (u₀ + u₁))
            (Nat.pow_le_pow_right (by decide) (by omega))
        have h129 : 104 * B + 96 + (B + 2) * 25 < 7 * B * 25 := by omega
        calc
          (3 ^ (u₀ + u₁) * 2 ^ (B + 2)) ^ 25
              = 3 ^ (25 * (u₀ + u₁)) * 2 ^ ((B + 2) * 25) := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (u₀ + u₁) 25]
          _ ≤ 2 ^ (104 * B + 96) * 2 ^ ((B + 2) * 25) := Nat.mul_le_mul_right _ h3_25
          _ = 2 ^ (104 * B + 96 + (B + 2) * 25) := by rw [← pow_add]
          _ < 2 ^ (7 * B * 25) := Nat.pow_lt_pow_right (by decide : 1 < 2) h129
          _ = (2 ^ (7 * B)) ^ 25 := by rw [← pow_mul]
      have h3m1_lt : 3 ^ (u₀ + u₁) * 2 ^ (B + 2) < 2 ^ (7 * B) :=
        lt_of_pow_lt_pow_left₀ 25 (Nat.zero_le _) h3m1_pow25
      have hzS1_lt : zeroWordC S₁ w < 3 ^ (u₀ + u₁) * 2 ^ (B + 1) := by
        obtain ⟨_, hzr1⟩ := zeroWordC_zeros_run u₀ r₁ w hfalse1
        have hz_r1 : zeroWordC (u₀ + r₁) w < 2 ^ (u₀ + r₁) := by
          rw [hzr1, hz0_zero, zero_add, pow_add]
          have h2r1 : 1 ≤ 2 ^ r₁ := Nat.one_le_pow r₁ 2 (by decide)
          have h_lt_r1 : 2 ^ r₁ - 1 < 2 ^ r₁ := by omega
          exact Nat.mul_lt_mul_of_pos_left h_lt_r1 (Nat.pow_pos (by decide : 0 < 2))
        have h2ur_lt : 2 ^ (u₀ + r₁) < 3 ^ u₀ * 2 ^ (B + 1) :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hceil1
        have hz_r1_lt : zeroWordC (u₀ + r₁) w < 3 ^ u₀ * 2 ^ (B + 1) :=
          lt_trans hz_r1 h2ur_lt
        obtain ⟨_, hz_trail⟩ := trailing_ones_onesTotal_and_zeroWordC (u₀ + r₁) u₁ w htrue1
        have hS1_eq : (u₀ + r₁) + u₁ = S₁ := by rfl
        rw [hS1_eq] at hz_trail
        rw [hz_trail]
        calc
          3 ^ u₁ * zeroWordC (u₀ + r₁) w < 3 ^ u₁ * (3 ^ u₀ * 2 ^ (B + 1)) :=
            Nat.mul_lt_mul_of_pos_left hz_r1_lt (by positivity)
          _ = 3 ^ (u₀ + u₁) * 2 ^ (B + 1) := by rw [← mul_assoc, ← pow_add, add_comm u₁ u₀]
      have hfalse2 : ∀ j, S₁ ≤ j → j < H₂ → w j = false := fun j hj1 hj2 => by
        simp [w, doubleZeroRunWord]; omega
      obtain ⟨_, hzH2_eq⟩ := zeroWordC_zeros_run S₁ r₂ w hfalse2
      have hH2_lt_S1 : 2 ^ S₁ * (2 ^ r₂ - 1) < 2 ^ H₂ := by
        have h2r2 : 1 ≤ 2 ^ r₂ := Nat.one_le_pow r₂ 2 (by decide)
        have h_lt_r2 : 2 ^ r₂ - 1 < 2 ^ r₂ := by omega
        calc
          2 ^ S₁ * (2 ^ r₂ - 1) < 2 ^ S₁ * 2 ^ r₂ :=
            Nat.mul_lt_mul_of_pos_left h_lt_r2 (by positivity)
          _ = 2 ^ (S₁ + r₂) := (pow_add 2 S₁ r₂).symm
          _ = 2 ^ H₂ := rfl
      have h2H2_le : 2 ^ H₂ ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2S_7B : 2 ^ (7 * B) ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hhead : 3 ^ onesTotal H₂ w * 2 ^ (B + 1) + zeroWordC H₂ w < 2 ^ S := by
        change 3 ^ onesTotal (S₁ + r₂) w * 2 ^ (B + 1) + zeroWordC (S₁ + r₂) w < 2 ^ S
        rw [hH2_ones, hzH2_eq]
        have h2mul : 3 ^ (u₀ + u₁) * 2 ^ (B + 1) + 3 ^ (u₀ + u₁) * 2 ^ (B + 1) =
            3 ^ (u₀ + u₁) * 2 ^ (B + 2) := by
          rw [show B + 2 = (B + 1) + 1 by ring, pow_succ']; ring
        have hS_sub : S = (S - 1) + 1 := by omega
        have hpow_S : 2 ^ S = 2 ^ (S - 1) + 2 ^ (S - 1) := by
          calc
            2 ^ S = 2 ^ ((S - 1) + 1) := by rw [← hS_sub]
            _ = 2 * 2 ^ (S - 1) := by rw [pow_succ']
            _ = 2 ^ (S - 1) + 2 ^ (S - 1) := by ring
        have hterm1 : 3 ^ (u₀ + u₁) * 2 ^ (B + 1) + zeroWordC S₁ w < 2 ^ (S - 1) := by omega
        have hterm2 : 2 ^ S₁ * (2 ^ r₂ - 1) < 2 ^ (S - 1) := lt_of_lt_of_le hH2_lt_S1 h2H2_le
        rw [hpow_S]
        omega
      have hD_eq' : 2 ^ (H₂ + b) + D = 3 ^ (onesTotal H₂ w + b) := by
        rw [hH2_ones]
        simpa [H₂, S₁, S, Nat.add_assoc] using hD_eq
      have hevac := supercritical_trailing_ones_ghost_evacuates_target_shell (B := B) (S₀ := H₂)
        (b := b) (D := D) (z := z) (w := w) (by omega) (by omega) htrue_tail hD_eq' hhead hdvd
      omega

/-! ## 3. Strict-Ballot `4`-Cut Wall-1 Horizon Ceiling (`∀ B ≥ 6`) -/

private lemma twentyone_mul_lt_two_pow_succ {B : ℕ} (hB : 6 ≤ B) :
    21 * B < 2 ^ (B + 1) := by
  induction B, hB using Nat.le_induction with
  | base => decide
  | succ B hB ih =>
      have h2B : 2 ^ (B + 1) ≥ 128 := by
        calc
          2 ^ (B + 1) ≥ 2 ^ (6 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 128 := by decide
      rw [pow_succ']
      omega

private lemma firstZeroFrom_ge_of_forall_true :
    ∀ (u rem k : ℕ) (w : ℕ → Bool), u ≤ rem → (∀ j : ℕ, j < u → w (k + j) = true) →
      u ≤ firstZeroFrom rem k w
  | 0, _, _, _, _, _ => Nat.zero_le _
  | u + 1, 0, _, _, hle, _ => absurd hle (by omega)
  | u + 1, rem + 1, k, w, hle, htrue => by
      have hk0 : w k = true := by simpa using htrue 0 (Nat.succ_pos u)
      rw [firstZeroFrom, hk0]
      simp only [↓reduceIte]
      have ih := firstZeroFrom_ge_of_forall_true u rem (k + 1) w (by omega)
        (fun j hj => by
          rw [show (k + 1) + j = k + (j + 1) by ring]
          exact htrue (j + 1) (by omega))
      omega

private lemma strictBallot_five_mul_cut_step_of_strict {w : ℕ → Bool} {S_prev r u B x₀ : ℕ}
    (hB : 6 ≤ B) (hx_hi : x₀ < 2 ^ (B + 1)) (hS_le : S_prev ≤ 21 * B) (hu : 1 ≤ u)
    (_hS_cur_le : S_prev + r + u ≤ 21 * B)
    (hw_strict : IsStrictBallotWord (21 * B) w)
    (hfalse : ∀ j : ℕ, S_prev ≤ j → j < S_prev + r → w j = false)
    (hdvd_nat : 2 ^ (S_prev + r + u) ∣ 3 ^ onesTotal (S_prev + r) w * (x₀ + 1) + zeroWordC (S_prev + r) w) :
    5 * (S_prev + r + u) ≤ 8 * onesTotal S_prev w + 5 * B + 14 := by
  obtain ⟨hones_r, _⟩ := zeroWordC_zeros_run S_prev r w hfalse
  rw [hones_r] at hdvd_nat
  have hceil := multi_cut_interior_step_ceiling hu hx_hi hfalse hdvd_nat
  set m_prev := onesTotal S_prev w
  have hm_le_S : m_prev ≤ S_prev := onesTotal_le_len S_prev w
  have hm_lt_pow : m_prev < 2 ^ (B + 1) := lt_of_le_of_lt (le_trans hm_le_S hS_le) (twentyone_mul_lt_two_pow_succ hB)
  have hz_lt : zeroWordC S_prev w < 2 ^ (B + 1) * 3 ^ m_prev := by
    rcases Nat.eq_zero_or_pos S_prev with hS0 | hS_pos
    · simp [hS0, zeroWordC]
    · have hw_sub : IsStrictBallotWord S_prev w := fun t ht1 htt => hw_strict t ht1 (le_trans htt hS_le)
      have h3z := strictBallotWord_three_mul_zeroWordC_lt hS_pos hw_sub
      nlinarith
  have hceil2 : 2 ^ (S_prev + r + u - 1) < 3 ^ m_prev * 2 ^ (B + 2) := by
    have hmul : zeroWordC S_prev w < 3 ^ m_prev * 2 ^ (B + 1) := by
      simpa [mul_comm] using hz_lt
    have h2b2 : 2 ^ (B + 2) = 2 ^ (B + 1) + 2 ^ (B + 1) := by
      rw [show B + 2 = (B + 1) + 1 by ring, pow_succ']; omega
    rw [h2b2, mul_add]
    omega
  have hpow5 : 2 ^ (5 * (S_prev + r + u - 1)) < 2 ^ (8 * m_prev + 5 * B + 10) := by
    have h1 := Nat.pow_lt_pow_left hceil2 (by decide : 5 ≠ 0)
    rw [← pow_mul, mul_comm (S_prev + r + u - 1) 5, mul_pow, ← pow_mul, ← pow_mul, mul_comm m_prev 5] at h1
    have h3_ub := five_pow_three_le_eight_pow_two m_prev
    have hmul_ub : 3 ^ (5 * m_prev) * 2 ^ ((B + 2) * 5) ≤ 2 ^ (8 * m_prev) * 2 ^ ((B + 2) * 5) :=
      Nat.mul_le_mul_right _ h3_ub
    rw [← pow_add] at hmul_ub
    exact lt_of_lt_of_le h1 (by simpa [show 8 * m_prev + (B + 2) * 5 = 8 * m_prev + 5 * B + 10 by ring] using hmul_ub)
  have hexp : 5 * (S_prev + r + u - 1) < 8 * m_prev + 5 * B + 10 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow5
  omega

private lemma iterOffsetShortcut_one_eq (k x₀ : ℕ) :
    iterOffsetShortcut (1 : ℤ) k (x₀ : ℤ) = (iterShortcut k x₀ : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iterOffsetShortcut, iterShortcut_succ_right, ih, offsetShortcutStep, shortcutStep]
      by_cases h : iterShortcut k x₀ % 2 = 1
      · have hz : (iterShortcut k x₀ : ℤ) % 2 = 1 := by omega
        simp [h, hz]
      · have hev : iterShortcut k x₀ % 2 = 0 := by omega
        have hzn : (iterShortcut k x₀ : ℤ) % 2 ≠ 1 := by omega
        simp [hev, hzn]

private lemma strictBallot_five_mul_cut_step {S_prev r u B x₀ : ℕ}
    (hB : 6 ≤ B) (hx_hi : x₀ < 2 ^ (B + 1)) (hS_le : S_prev ≤ 21 * B) (hu : 1 ≤ u)
    (hS_cur_le : S_prev + r + u ≤ 21 * B)
    (hw_strict : IsStrictBallotWord (21 * B) (fun k => (iterShortcut k x₀ % 2 == 1)))
    (hfalse : ∀ j : ℕ, S_prev ≤ j → j < S_prev + r → (iterShortcut j x₀ % 2 == 1) = false)
    (htrue : ∀ j : ℕ, S_prev + r ≤ j → j < S_prev + r + u → (iterShortcut j x₀ % 2 == 1) = true) :
    5 * (S_prev + r + u) ≤ 8 * onesTotal S_prev (fun k => (iterShortcut k x₀ % 2 == 1)) + 5 * B + 14 := by
  have hoff_eq : offsetWord (1 : ℤ) (x₀ : ℤ) = fun k => (iterShortcut k x₀ % 2 == 1) := by
    funext k
    simp [offsetWord, iterOffsetShortcut_one_eq]
    norm_cast
  have htrue_off : ∀ j : ℕ, S_prev + r ≤ j → j < S_prev + r + u → offsetWord (1 : ℤ) (x₀ : ℤ) j = true :=
    fun j hj1 hj2 => by rw [hoff_eq]; exact htrue j hj1 hj2
  have hdvd_z := multi_cut_divisibility_tower_orbit (c := (1 : ℤ)) (by decide) (x₀ := (x₀ : ℤ))
    (Hⱼ := S_prev + r) (Sⱼ := S_prev + r + u) (L := 21 * B) (by omega) hS_cur_le htrue_off
  rw [hoff_eq] at hdvd_z
  dsimp only at hdvd_z
  rw [one_mul] at hdvd_z
  have hdvd_nat : 2 ^ (S_prev + r + u) ∣
      3 ^ onesTotal (S_prev + r) (fun k => (iterShortcut k x₀ % 2 == 1)) * (x₀ + 1) +
        zeroWordC (S_prev + r) (fun k => (iterShortcut k x₀ % 2 == 1)) := by
    exact_mod_cast hdvd_z
  exact strictBallot_five_mul_cut_step_of_strict hB hx_hi hS_le hu hS_cur_le hw_strict hfalse hdvd_nat

private lemma onesTotal_add_zeros_run_le (a r u : ℕ) (w : ℕ → Bool)
    (hfalse : ∀ j : ℕ, a ≤ j → j < a + r → w j = false) :
    onesTotal (a + r + u) w ≤ onesTotal a w + u := by
  obtain ⟨hr_ones, _⟩ := zeroWordC_zeros_run a r w hfalse
  have hsplit : onesTotal (a + r + u) w ≤ onesTotal (a + r) w + u := by
    induction u with
    | zero => simp
    | succ u ih =>
        rw [show a + r + (u + 1) = (a + r + u) + 1 by ring, onesTotal_succ]
        cases w (a + r + u) <;> simp <;> omega
  omega

/-- **Strict-Ballot `4`-Cut Wall-1 Horizon Ceiling (`∀ B ≥ 6`):**
For every `B ≥ 6` and every target-shell witness `x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)`,
any `4`-stage alternating zero/one chain starting from `[0, u₀)` (`r₁, u₁, r₂, u₂, r₃, u₃, r₄, u₄ ≥ 1`)
cannot reach `21 * B`: strictly `S₄ < 20 * B < 21 * B`, forcing **every** Wall-1 witness at
horizon `21 * B` to cross at least `k ≥ 5` alternating zero-runs. -/
theorem target_shell_strict_ballot_four_cut_ceiling {B x₀ u₀ r₁ u₁ r₂ u₂ r₃ u₃ r₄ u₄ : ℕ}
    (hB : 6 ≤ B) (hx_mem : x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B))
    (hr₁ : 1 ≤ r₁) (hu₁ : 1 ≤ u₁) (hr₂ : 1 ≤ r₂) (hu₂ : 1 ≤ u₂)
    (hr₃ : 1 ≤ r₃) (hu₃ : 1 ≤ u₃) (hr₄ : 1 ≤ r₄) (hu₄ : 1 ≤ u₄)
    (hS4_le : u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ + r₄ + u₄ ≤ 21 * B)
    (htrue0 : ∀ j : ℕ, j < u₀ → (iterShortcut j x₀ % 2 == 1) = true)
    (hfalse1 : ∀ j : ℕ, u₀ ≤ j → j < u₀ + r₁ → (iterShortcut j x₀ % 2 == 1) = false)
    (htrue1 : ∀ j : ℕ, u₀ + r₁ ≤ j → j < u₀ + r₁ + u₁ → (iterShortcut j x₀ % 2 == 1) = true)
    (hfalse2 : ∀ j : ℕ, u₀ + r₁ + u₁ ≤ j → j < u₀ + r₁ + u₁ + r₂ → (iterShortcut j x₀ % 2 == 1) = false)
    (htrue2 : ∀ j : ℕ, u₀ + r₁ + u₁ + r₂ ≤ j → j < u₀ + r₁ + u₁ + r₂ + u₂ → (iterShortcut j x₀ % 2 == 1) = true)
    (hfalse3 : ∀ j : ℕ, u₀ + r₁ + u₁ + r₂ + u₂ ≤ j → j < u₀ + r₁ + u₁ + r₂ + u₂ + r₃ → (iterShortcut j x₀ % 2 == 1) = false)
    (htrue3 : ∀ j : ℕ, u₀ + r₁ + u₁ + r₂ + u₂ + r₃ ≤ j → j < u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ → (iterShortcut j x₀ % 2 == 1) = true)
    (hfalse4 : ∀ j : ℕ, u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ ≤ j → j < u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ + r₄ → (iterShortcut j x₀ % 2 == 1) = false)
    (htrue4 : ∀ j : ℕ, u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ + r₄ ≤ j → j < u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ + r₄ + u₄ → (iterShortcut j x₀ % 2 == 1) = true) :
    u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ + r₄ + u₄ < 20 * B := by
  have hx_mem' := hx_mem
  rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hx_mem'
  rcases hx_mem' with ⟨⟨hx_lo, hx_hi⟩, hw_strict_wit⟩
  set w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
  have hw_strict : IsStrictBallotWord (21 * B) w :=
    (isBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) x₀).mp hw_strict_wit
  have hfz := (shell_firstZeroIdx_le_and_mersenne_pinning (by omega) hx_lo hx_hi).1
  have hu0_le : u₀ ≤ B + 1 := by
    have hfz_ge : u₀ ≤ firstZeroIdx (21 * B) w :=
      firstZeroFrom_ge_of_forall_true u₀ (21 * B) 0 w (by omega) (fun j hj => by simpa [w] using htrue0 j hj)
    exact le_trans hfz_ge hfz
  have hm0_le : onesTotal u₀ w ≤ B + 1 := le_trans (onesTotal_le_len u₀ w) hu0_le
  have hc1 := strictBallot_five_mul_cut_step hB hx_hi (by omega) hu₁ (by omega) hw_strict hfalse1 htrue1
  have hm1_le : onesTotal (u₀ + r₁ + u₁) w ≤ u₀ + r₁ + u₁ - 1 := by
    have ha := onesTotal_add_zeros_run_le u₀ r₁ u₁ w hfalse1
    have hb := onesTotal_le_len u₀ w
    omega
  have hc2 := strictBallot_five_mul_cut_step hB hx_hi (by omega) hu₂ (by omega) hw_strict hfalse2 htrue2
  have hm2_le : onesTotal (u₀ + r₁ + u₁ + r₂ + u₂) w ≤ u₀ + r₁ + u₁ + r₂ + u₂ - 2 := by
    have ha := onesTotal_add_zeros_run_le (u₀ + r₁ + u₁) r₂ u₂ w hfalse2
    omega
  have hc3 := strictBallot_five_mul_cut_step hB hx_hi (by omega) hu₃ (by omega) hw_strict hfalse3 htrue3
  have hm3_le : onesTotal (u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃) w ≤
      u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ - 3 := by
    have ha := onesTotal_add_zeros_run_le (u₀ + r₁ + u₁ + r₂ + u₂) r₃ u₃ w hfalse3
    omega
  have hc4 := strictBallot_five_mul_cut_step hB hx_hi (by omega) hu₄ hS4_le hw_strict hfalse4 htrue4
  change 5 * (u₀ + r₁ + u₁) ≤ 8 * onesTotal u₀ w + 5 * B + 14 at hc1
  change 5 * (u₀ + r₁ + u₁ + r₂ + u₂) ≤ 8 * onesTotal (u₀ + r₁ + u₁) w + 5 * B + 14 at hc2
  change 5 * (u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃) ≤
      8 * onesTotal (u₀ + r₁ + u₁ + r₂ + u₂) w + 5 * B + 14 at hc3
  change 5 * (u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ + r₄ + u₄) ≤
      8 * onesTotal (u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃) w + 5 * B + 14 at hc4
  omega

/-! ## 4. Principal Declaration `#582` -/

/-- **Principal Declaration `#582`:** Unconditional (`0`-premise) Multi-Cut `2`-Adic / `3`-Adic
Prefix Tower & Bounded Zero-Run Supercritical Ghost Evacuation Theorem:
1. Universal `zeroWordC` tail-splitting isolating `2 ^ Sⱼ * Q`.
2. Universal multi-cut `2 ^ Sⱼ` divisibility tower at every interior `1`-run `[Hⱼ, Sⱼ)` for both
   periodic supercritical ghosts (`c = 1`) and real `3x + c` integer orbits (`∀ c` odd).
3. `∀ r`-independent interior `1`-run step ceiling on `[0, 2 ^ (B + 1))`.
4. Unconditional `2`-zero-run (`doubleZeroRunWord`) sub-horizon (`S ≤ 20 * B`) supercritical ghost
   evacuation across `[0, 2 ^ (B + 1))` for all `B ≥ 4` with zero weight cap or strict-ballot premise.
5. Strict-ballot `4`-cut Wall-1 horizon ceiling forcing `S₄ < 20 * B < 21 * B` for all `B ≥ 6`,
   so every Wall-1 target-shell witness must cross at least `k ≥ 5` alternating zero-runs. -/
theorem multi_cut_tower_and_bounded_zero_run_ghost_evacuation :
    (∀ (Sⱼ d : ℕ) (w : ℕ → Bool), ∃ Q : ℕ,
      zeroWordC (Sⱼ + d) w =
        3 ^ (onesTotal (Sⱼ + d) w - onesTotal Sⱼ w) * zeroWordC Sⱼ w + 2 ^ Sⱼ * Q) ∧
    (∀ {B Hⱼ Sⱼ S D z : ℕ} {w : ℕ → Bool},
      Hⱼ ≤ Sⱼ → Sⱼ ≤ S → S ≤ 21 * B → (∀ j : ℕ, Hⱼ ≤ j → j < Sⱼ → w j = true) →
      2 ^ S + D = 3 ^ onesTotal S w → 2 ^ (21 * B) ∣ D * z + wordC S w →
      2 ^ Sⱼ ∣ 3 ^ onesTotal Hⱼ w * (z + 1) + zeroWordC Hⱼ w) ∧
    (∀ {c x₀ : ℤ}, c % 2 = 1 → ∀ {Hⱼ Sⱼ L : ℕ}, Hⱼ ≤ Sⱼ → Sⱼ ≤ L →
      (∀ j : ℕ, Hⱼ ≤ j → j < Sⱼ → offsetWord c x₀ j = true) →
      (2 : ℤ) ^ Sⱼ ∣ (3 : ℤ) ^ onesTotal Hⱼ (offsetWord c x₀) * (x₀ + c) +
        c * (zeroWordC Hⱼ (offsetWord c x₀) : ℤ)) ∧
    (∀ {B u₀ r₁ u₁ r₂ b D z : ℕ},
      4 ≤ B → 1 ≤ u₀ → 1 ≤ r₁ → 1 ≤ u₁ → 1 ≤ r₂ → 1 ≤ b →
      u₀ + r₁ + u₁ + r₂ + b ≤ 20 * B →
      2 ^ (u₀ + r₁ + u₁ + r₂ + b) + D = 3 ^ (u₀ + u₁ + b) → 1 ≤ D →
      2 ^ (21 * B) ∣ D * z + wordC (u₀ + r₁ + u₁ + r₂ + b) (doubleZeroRunWord u₀ r₁ u₁ r₂) →
      2 ^ (B + 1) ≤ z) ∧
    (∀ {B x₀ u₀ r₁ u₁ r₂ u₂ r₃ u₃ r₄ u₄ : ℕ},
      6 ≤ B → x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) →
      1 ≤ r₁ → 1 ≤ u₁ → 1 ≤ r₂ → 1 ≤ u₂ → 1 ≤ r₃ → 1 ≤ u₃ → 1 ≤ r₄ → 1 ≤ u₄ →
      u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ + r₄ + u₄ ≤ 21 * B →
      (∀ j : ℕ, j < u₀ → (iterShortcut j x₀ % 2 == 1) = true) →
      (∀ j : ℕ, u₀ ≤ j → j < u₀ + r₁ → (iterShortcut j x₀ % 2 == 1) = false) →
      (∀ j : ℕ, u₀ + r₁ ≤ j → j < u₀ + r₁ + u₁ → (iterShortcut j x₀ % 2 == 1) = true) →
      (∀ j : ℕ, u₀ + r₁ + u₁ ≤ j → j < u₀ + r₁ + u₁ + r₂ → (iterShortcut j x₀ % 2 == 1) = false) →
      (∀ j : ℕ, u₀ + r₁ + u₁ + r₂ ≤ j → j < u₀ + r₁ + u₁ + r₂ + u₂ → (iterShortcut j x₀ % 2 == 1) = true) →
      (∀ j : ℕ, u₀ + r₁ + u₁ + r₂ + u₂ ≤ j → j < u₀ + r₁ + u₁ + r₂ + u₂ + r₃ → (iterShortcut j x₀ % 2 == 1) = false) →
      (∀ j : ℕ, u₀ + r₁ + u₁ + r₂ + u₂ + r₃ ≤ j → j < u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ → (iterShortcut j x₀ % 2 == 1) = true) →
      (∀ j : ℕ, u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ ≤ j → j < u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ + r₄ → (iterShortcut j x₀ % 2 == 1) = false) →
      (∀ j : ℕ, u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ + r₄ ≤ j → j < u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ + r₄ + u₄ → (iterShortcut j x₀ % 2 == 1) = true) →
      u₀ + r₁ + u₁ + r₂ + u₂ + r₃ + u₃ + r₄ + u₄ < 20 * B) :=
  ⟨fun Sⱼ d w => zeroWordC_tail_split Sⱼ d w,
   fun hHS hSS hS21 ht hD hd => multi_cut_divisibility_tower_ghost hHS hSS hS21 ht hD hd,
   fun {_c _x₀} hc {_Hⱼ _Sⱼ _L} hHS hSL ht => multi_cut_divisibility_tower_orbit hc hHS hSL ht,
   fun hB hu₀ hr₁ hu₁ hr₂ hb hS hD hDp hd =>
     doubleZeroRun_subhorizon_supercritical_evacuates_target_shell hB hu₀ hr₁ hu₁ hr₂ hb hS hD hDp hd,
   fun hB hm hr₁ hu₁ hr₂ hu₂ hr₃ hu₃ hr₄ hu₄ hS h0 hf1 ht1 hf2 ht2 hf3 ht3 hf4 ht4 =>
     target_shell_strict_ballot_four_cut_ceiling hB hm hr₁ hu₁ hr₂ hu₂ hr₃ hu₃ hr₄ hu₄ hS h0 hf1 ht1 hf2 ht2 hf3 ht3 hf4 ht4⟩

end CollatzAnalytic.MultiCutTowerAndBoundedZeroRunGhostEvacuationCore

-- APAF Bioinformatics | MultiCutTowerAndBoundedZeroRunGhostEvacuationCore.lean | Approved | 2026-12-18
