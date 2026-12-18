/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CarryQuotientUnwrapAndEffectiveTwoLogCore

/-!
# Universal Farey-Lifting Quiet-Slab Lock Base (`#587` Algebra & Lock)

Submodule 1 for `#587` (`FareyLiftingQuietSlabAndLogConcavityBase` /
`VertexLoudSupermartingaleAndAllFreqThinningCore`):
1. **Exact Natural-Number Swap-Generator Factorisation & Step Carry-Quotient:**
   Proves `swapGen σ inv2B M s = 3^(M - 1 - j_s) * ((2^(2*s) * inv2B) % 3^(j_s + 1))`
   with `swapInvA < 3^(j_s + 1)` and `2^(2*(P - s)) * swapInvA ≡ 1 [MOD 3^(j_s + 1)]`,
   plus the exact integer step carry-quotient `q_s ∈ [-(3^(σ(s+1))-1), 3]`.
2. **Exact Finite Bezout Norm (`≤ 40`) on `{1..8}` & Universal Farey-Lifting `3`-Adic Lock:**
   Proves every non-empty `S ⊆ Icc 1 8` has Bezout norm `≤ 5` and `norm * (max S / gcd S) ≤ 40`,
   powering `C = 1067`. Proves Branch 1 pure unique-factorisation slab bounds and the
   Unified Branch 1+2 integer invariant `U_{s+1} = 4 * U_s`, `3^(j_b + 1) ∣ 2^(2(P-a)+ℓ) U_a + T`,
   with `T ≠ 0` across `100%` of non-mod-`8` `(r, h)`.
-/

namespace CollatzAnalytic.FareyLiftingQuietSlabBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase
open CollatzAnalytic.CarryQuotientUnwrapAndBallotMonotonicityBase

/-! ## 1. Exact Natural-Number Swap-Generator Factorisation & Step Carry-Quotient -/

/-- Prefix odd-bit count strictly before pair index `s`. -/
def jPref {P : ℕ} (σ : Fin P → Fin 3) (s : Fin P) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin P => j.val < s.val), (σ j).val

/-- Local `3^(j_s + 1)` inverse factor `a(s) = (2^(2*s) * inv2B) % 3^(j_s + 1)`. -/
def swapInvA {P : ℕ} (σ : Fin P → Fin 3) (inv2B : ℕ) (s : Fin P) : ℕ :=
  (2 ^ (2 * s.val) * inv2B) % 3 ^ (jPref σ s + 1)

private lemma remOnesAfter_add_jPref {P M : ℕ} {σ : Fin P → Fin 3}
    (hM : (∑ i : Fin P, (σ i).val) = M) (s : Fin P) (hs1 : (σ s).val = 1) :
    jPref σ s + 1 + remOnesAfter σ s = M := by
  dsimp [jPref]
  have hS : (Finset.univ : Finset (Fin P)) =
      Finset.univ.filter (fun j : Fin P => j.val < s.val) ∪
        ({s} ∪ Finset.univ.filter (fun j : Fin P => s.val < j.val)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      Finset.mem_singleton, Fin.ext_iff, true_iff]
    omega
  have hd1 : Disjoint (Finset.univ.filter fun j : Fin P => j.val < s.val)
      ({s} ∪ Finset.univ.filter fun j : Fin P => s.val < j.val) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at hj1 hj2
    omega
  have hd2 : Disjoint ({s} : Finset (Fin P)) (Finset.univ.filter fun j : Fin P => s.val < j.val) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_singleton, Finset.mem_filter, Fin.ext_iff] at hj1 hj2
    omega
  have hsum := hM
  rw [hS, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, hs1] at hsum
  dsimp [remOnesAfter]
  omega

/-- Exact natural-number swap-generator factorisation (zero `mod 3^M` wrap-around). -/
theorem swapGen_eq_pow3_mul_swapInvA {P M : ℕ} {σ : Fin P → Fin 3}
    (hM : (∑ i : Fin P, (σ i).val) = M) (inv2B : ℕ) (s : Fin P) (hs1 : (σ s).val = 1)
    (hinv : (2 ^ (2 * P) * inv2B) % 3 ^ M = 1) :
    swapGen σ inv2B M s = 3 ^ (M - 1 - jPref σ s) * swapInvA σ inv2B s ∧
      swapInvA σ inv2B s < 3 ^ (jPref σ s + 1) ∧
      2 ^ (2 * (P - s.val)) * swapInvA σ inv2B s ≡ 1 [MOD 3 ^ (jPref σ s + 1)] := by
  have hm_eq := remOnesAfter_add_jPref hM s hs1
  have hrem_eq : remOnesAfter σ s = M - 1 - jPref σ s := by omega
  have hm_exp : 3 ^ M = 3 ^ remOnesAfter σ s * 3 ^ (jPref σ s + 1) := by
    rw [← hm_eq, add_comm (jPref σ s + 1) (remOnesAfter σ s), pow_add]
  have hgen : swapGen σ inv2B M s = 3 ^ (M - 1 - jPref σ s) * swapInvA σ inv2B s := by
    dsimp [swapGen, swapInvA]
    rw [← hrem_eq, mul_assoc, hm_exp, Nat.mul_mod_mul_left]
  have hlt : swapInvA σ inv2B s < 3 ^ (jPref σ s + 1) := Nat.mod_lt _ (by positivity)
  have hmod_inv : (2 ^ (2 * P) * inv2B) % 3 ^ (jPref σ s + 1) = 1 := by
    have hdvd3 : 3 ^ (jPref σ s + 1) ∣ 3 ^ M := pow_dvd_pow 3 (by omega)
    have hm_dvd := Nat.mod_mod_of_dvd (2 ^ (2 * P) * inv2B) hdvd3
    rw [hinv] at hm_dvd
    have h1_lt : 1 < 3 ^ (jPref σ s + 1) := by
      calc 1 < 3 := by norm_num
        _ = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (jPref σ s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.mod_eq_of_lt h1_lt] at hm_dvd
    exact hm_dvd.symm
  have hpow2 : 2 * (P - s.val) + 2 * s.val = 2 * P := by have := s.isLt; omega
  have hcong : 2 ^ (2 * (P - s.val)) * swapInvA σ inv2B s ≡ 1 [MOD 3 ^ (jPref σ s + 1)] := by
    have ha : swapInvA σ inv2B s ≡ 2 ^ (2 * s.val) * inv2B [MOD 3 ^ (jPref σ s + 1)] :=
      Nat.mod_modEq _ _
    calc 2 ^ (2 * (P - s.val)) * swapInvA σ inv2B s
        ≡ 2 ^ (2 * (P - s.val)) * (2 ^ (2 * s.val) * inv2B) [MOD 3 ^ (jPref σ s + 1)] :=
          ha.mul_left _
      _ = 2 ^ (2 * P) * inv2B := by rw [← mul_assoc, ← pow_add, hpow2]
      _ ≡ 1 [MOD 3 ^ (jPref σ s + 1)] := by rw [Nat.ModEq, hmod_inv, Nat.mod_eq_of_lt (by
          calc 1 < 3 ^ 1 := by norm_num
            _ ≤ 3 ^ (jPref σ s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))]
  exact ⟨hgen, hlt, hcong⟩

/-- Exact integer step carry-quotient between consecutive generators. -/
theorem swapGen_step_carry_quotient {P M : ℕ} (σ : Fin P → Fin 3) (inv2B s : ℕ) (hs : s + 1 < P) :
    ∃ q_s : ℤ, -(3 : ℤ) ^ (σ ⟨s + 1, hs⟩).val + 1 ≤ q_s ∧ q_s ≤ 3 ∧
      4 * (swapGen σ inv2B M ⟨s, Nat.lt_of_succ_lt hs⟩ : ℤ) -
        (3 : ℤ) ^ (σ ⟨s + 1, hs⟩).val * (swapGen σ inv2B M ⟨s + 1, hs⟩ : ℤ) =
          q_s * (3 : ℤ) ^ M := by
  let s0 : Fin P := ⟨s, Nat.lt_of_succ_lt hs⟩
  let s1 : Fin P := ⟨s + 1, hs⟩
  have hcong := swap_generator_step_congruence (M := M) σ inv2B s hs
  obtain ⟨q_s, hq_eq⟩ := Int.modEq_iff_dvd.mp hcong
  have hQ_pos : (0 : ℤ) < (3 : ℤ) ^ M := by positivity
  have h0_nn : (0 : ℤ) ≤ (swapGen σ inv2B M s0 : ℤ) := Int.natCast_nonneg _
  have h0_lt : (swapGen σ inv2B M s0 : ℤ) < (3 : ℤ) ^ M := by
    exact_mod_cast Nat.mod_lt _ (by positivity)
  have h1_nn : (0 : ℤ) ≤ (swapGen σ inv2B M s1 : ℤ) := Int.natCast_nonneg _
  have h1_lt : (swapGen σ inv2B M s1 : ℤ) < (3 : ℤ) ^ M := by
    exact_mod_cast Nat.mod_lt _ (by positivity)
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ (σ s1).val := by positivity
  have hupper : q_s * (3 : ℤ) ^ M < 4 * (3 : ℤ) ^ M := by rw [mul_comm, ← hq_eq]; nlinarith
  have hlower : -((3 : ℤ) ^ (σ s1).val) * (3 : ℤ) ^ M < q_s * (3 : ℤ) ^ M := by
    rw [mul_comm q_s, ← hq_eq]; nlinarith
  have hq_le : q_s ≤ 3 := by
    have : 0 < 4 - q_s := pos_of_mul_pos_left (by linarith : 0 < (4 - q_s) * (3 : ℤ) ^ M) hQ_pos.le
    omega
  have hq_ge : -(3 : ℤ) ^ (σ s1).val + 1 ≤ q_s := by
    have : 0 < q_s + (3 : ℤ) ^ (σ s1).val :=
      pos_of_mul_pos_left (by linarith : 0 < (q_s + (3 : ℤ) ^ (σ s1).val) * (3 : ℤ) ^ M) hQ_pos.le
    omega
  exact ⟨q_s, hq_ge, hq_le, by rw [hq_eq, mul_comm]⟩

/-! ## 2. Finite `{1..8}` Bezout Norm (`≤ 40`) & Universal Farey-Lifting Quiet-Slab Lock -/

private def bezoutCoeff2 (x y : ℕ) : ℤ × ℤ :=
  if x = 1 then (1, 0)
  else match x, y with
  | 2, 3 => (-1, 1)
  | 2, 5 => (-2, 1)
  | 2, 7 => (-3, 1)
  | 3, 4 => (-1, 1)
  | 3, 5 => (2, -1)
  | 3, 7 => (-2, 1)
  | 3, 8 => (3, -1)
  | 4, 5 => (-1, 1)
  | 4, 7 => (2, -1)
  | 5, 6 => (-1, 1)
  | 5, 7 => (3, -2)
  | 5, 8 => (-3, 2)
  | 6, 7 => (-1, 1)
  | 7, 8 => (-1, 1)
  | _, _ => (0, 0)

private lemma bezoutCoeff2_spec {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ 8)
    (hcop : Nat.gcd x y = 1) :
    (bezoutCoeff2 x y).1 * (x : ℤ) + (bezoutCoeff2 x y).2 * (y : ℤ) = 1 ∧
      |(bezoutCoeff2 x y).1| + |(bezoutCoeff2 x y).2| ≤ 5 := by
  have hx_cases : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
  have hy_cases : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by omega
  rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [bezoutCoeff2, Nat.gcd]

private lemma exists_mem_or_pair_gcd_eq {S : Finset ℕ} (hne : S.Nonempty)
    (hsub : S ⊆ Finset.Icc 1 8) :
    S.gcd id ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a < b ∧ Nat.gcd a b = S.gcd id := by
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨hg_not, hno_pair⟩
  set g := S.gcd id
  have hg_pos : 0 < g := by
    obtain ⟨x, hx⟩ := hne
    have hmem := Finset.mem_Icc.mp (hsub hx)
    have hgx : g ∣ x := Finset.gcd_dvd hx
    exact Nat.pos_of_dvd_of_pos hgx (by omega)
  have hall_gt : ∀ a ∈ S, 2 ≤ a / g := fun a ha => by
    have hd : g ∣ a := Finset.gcd_dvd ha
    have ha_icc := Finset.mem_Icc.mp (hsub ha)
    have hle : g ≤ a := Nat.le_of_dvd (by omega) hd
    have hq_pos : 0 < a / g := Nat.div_pos hle hg_pos
    have hmul : g * (a / g) = a := Nat.mul_div_cancel' hd
    rcases eq_or_ne (a / g) 1 with h1 | hne1
    · rw [h1, mul_one] at hmul; exact absurd hmul.symm (fun e => hg_not (e ▸ ha))
    · omega
  have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 := by
    obtain ⟨x, hx⟩ := hne
    have hx_icc := Finset.mem_Icc.mp (hsub hx)
    have hgx : g ∣ x := Finset.gcd_dvd hx
    have hle : g ≤ 8 := (Nat.le_of_dvd (by omega) hgx).trans hx_icc.2
    omega
  rcases hg_cases with hg1 | hg2 | hg3 | hg4 | hg5 | hg6 | hg7 | hg8
  · have hnot_1 : 1 ∉ S := fun h1 => hg_not (hg1 ▸ h1)
    have hcop_ne : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.gcd a b ≠ 1 := fun a ha b hb hne_ab hgcd => by
      rcases lt_or_gt_of_ne hne_ab with hlt | hgt
      · exact hno_pair a ha b hb hlt (hgcd.trans hg1.symm)
      · exact hno_pair b hb a ha hgt (Nat.gcd_comm b a ▸ hgcd.trans hg1.symm)
    have hnot_5 : 5 ∉ S := fun h5 => by
      have hd5 : 5 ∣ g := Finset.dvd_gcd fun z hz => by
        have hzi := Finset.mem_Icc.mp (hsub hz)
        by_contra hnd
        have hne5 : 5 ≠ z := fun e => hnd (e ▸ dvd_refl 5)
        have hcop : Nat.gcd 5 z = 1 := by
          have : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 6 ∨ z = 7 ∨ z = 8 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact hcop_ne 5 h5 z hz hne5 hcop
      rw [hg1] at hd5; omega
    have hnot_7 : 7 ∉ S := fun h7 => by
      have hd7 : 7 ∣ g := Finset.dvd_gcd fun z hz => by
        have hzi := Finset.mem_Icc.mp (hsub hz)
        by_contra hnd
        have hne7 : 7 ≠ z := fun e => hnd (e ▸ dvd_refl 7)
        have hcop : Nat.gcd 7 z = 1 := by
          have : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 8 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact hcop_ne 7 h7 z hz hne7 hcop
      rw [hg1] at hd7; omega
    have hex_3 : 3 ∈ S := by
      by_contra h3
      have hd2 : 2 ∣ g := Finset.dvd_gcd fun z hz => by
        have hzi := Finset.mem_Icc.mp (hsub hz)
        have hne1 : z ≠ 1 := fun e => hnot_1 (e ▸ hz)
        have hne3 : z ≠ 3 := fun e => h3 (e ▸ hz)
        have hne5 : z ≠ 5 := fun e => hnot_5 (e ▸ hz)
        have hne7 : z ≠ 7 := fun e => hnot_7 (e ▸ hz)
        have : z = 2 ∨ z = 4 ∨ z = 6 ∨ z = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      rw [hg1] at hd2; omega
    have hnot_2 : 2 ∉ S := fun h2 => hcop_ne 2 h2 3 hex_3 (by omega) (by decide)
    have hnot_4 : 4 ∉ S := fun h4 => hcop_ne 3 hex_3 4 h4 (by omega) (by decide)
    have hnot_8 : 8 ∉ S := fun h8 => hcop_ne 3 hex_3 8 h8 (by omega) (by decide)
    have hd3 : 3 ∣ g := Finset.dvd_gcd fun z hz => by
      have hzi := Finset.mem_Icc.mp (hsub hz)
      have : z ≠ 1 := fun e => hnot_1 (e ▸ hz)
      have : z ≠ 2 := fun e => hnot_2 (e ▸ hz)
      have : z ≠ 4 := fun e => hnot_4 (e ▸ hz)
      have : z ≠ 5 := fun e => hnot_5 (e ▸ hz)
      have : z ≠ 7 := fun e => hnot_7 (e ▸ hz)
      have : z ≠ 8 := fun e => hnot_8 (e ▸ hz)
      have h36 : z = 3 ∨ z = 6 := by omega
      rcases h36 with rfl | rfl <;> decide
    rw [hg1] at hd3; omega
  · have h46 : ¬ (4 ∈ S ∧ 6 ∈ S) := fun ⟨h4, h6⟩ =>
      hno_pair 4 h4 6 h6 (by norm_num) (by rw [hg2]; decide)
    have h68 : ¬ (6 ∈ S ∧ 8 ∈ S) := fun ⟨h6, h8⟩ =>
      hno_pair 6 h6 8 h8 (by norm_num) (by rw [hg2]; decide)
    by_cases h6 : 6 ∈ S
    · have hd6 : 6 ∣ g := Finset.dvd_gcd fun z hz => by
        have hm := Finset.mem_Icc.mp (hsub hz); have hzd : g ∣ z := Finset.gcd_dvd hz
        have hq := hall_gt z hz; have hz4 : z ≠ 4 := fun e => h46 ⟨e ▸ hz, h6⟩
        have hz8 : z ≠ 8 := fun e => h68 ⟨h6, e ▸ hz⟩
        obtain ⟨k, hkz⟩ := hzd
        have hk2 : 2 ≤ k := by rw [hkz, Nat.mul_div_right k hg_pos] at hq; exact hq
        rw [hg2] at hkz
        have hk3 : k = 3 := by
          have : 2 * k ≤ 8 := hkz ▸ hm.2
          have : 2 * k ≠ 4 := fun e => hz4 (hkz ▸ e)
          have : 2 * k ≠ 8 := fun e => hz8 (hkz ▸ e)
          omega
        change 6 ∣ z; rw [hkz, hk3]
      rw [hg2] at hd6; omega
    · have hd4 : 4 ∣ g := Finset.dvd_gcd fun z hz => by
        have hm := Finset.mem_Icc.mp (hsub hz); have hzd : g ∣ z := Finset.gcd_dvd hz
        have hq := hall_gt z hz; have hz6 : z ≠ 6 := fun e => h6 (e ▸ hz)
        obtain ⟨k, hkz⟩ := hzd
        have hk2 : 2 ≤ k := by rw [hkz, Nat.mul_div_right k hg_pos] at hq; exact hq
        rw [hg2] at hkz
        have hk24 : k = 2 ∨ k = 4 := by
          have : 2 * k ≤ 8 := hkz ▸ hm.2
          have : 2 * k ≠ 6 := fun e => hz6 (hkz ▸ e)
          omega
        change 4 ∣ z
        rcases hk24 with rfl | rfl
        · rw [hkz]
        · rw [hkz]; decide
      rw [hg2] at hd4; omega
  all_goals
    · have hd2g : 2 * g ∣ g := Finset.dvd_gcd fun z hz => by
        have hm := Finset.mem_Icc.mp (hsub hz); have hq := hall_gt z hz
        have hzd : g ∣ z := Finset.gcd_dvd hz
        obtain ⟨k, hkz⟩ := hzd
        have hk2 : 2 ≤ k := by rw [hkz, Nat.mul_div_right k hg_pos] at hq; exact hq
        have hk_le : g * k ≤ 8 := hkz ▸ hm.2
        have hg_val : 3 ≤ g := by omega
        have hk_eq2 : k = 2 := by nlinarith
        change 2 * g ∣ z
        rw [hkz, hk_eq2, mul_comm]
      have hle_dg : 2 * g ≤ g := Nat.le_of_dvd hg_pos hd2g
      omega

/-- **Exact `{1..8}` Bezout Norm Theorem:** `|c|₁ ≤ 5` and `|c|₁ * (max S / gcd S) ≤ 40`. -/
theorem bezout_norm_le_forty_on_Icc_eight {S : Finset ℕ} (hne : S.Nonempty)
    (hsub : S ⊆ Finset.Icc 1 8) :
    let q₀ := S.gcd id
    let m_max := S.max' hne / q₀
    ∃ c : ℕ → ℤ,
      (∑ a ∈ S, c a * (a : ℤ)) = (q₀ : ℤ) ∧
        (∑ a ∈ S, |c a|) ≤ 5 ∧
        (∑ a ∈ S, |c a|) * (m_max : ℤ) ≤ 40 := by
  dsimp only
  set q₀ := S.gcd id
  have hmax_mem := Finset.max'_mem S hne
  have hmax_le8 : S.max' hne ≤ 8 := (Finset.mem_Icc.mp (hsub hmax_mem)).2
  have hq0_pos : 0 < q₀ := by
    have hgx : q₀ ∣ S.max' hne := Finset.gcd_dvd hmax_mem
    have hm1 := (Finset.mem_Icc.mp (hsub hmax_mem)).1
    exact Nat.pos_of_dvd_of_pos hgx (by omega)
  have hm_max_le8 : S.max' hne / q₀ ≤ 8 := (Nat.div_le_self _ _).trans hmax_le8
  rcases exists_mem_or_pair_gcd_eq hne hsub with hmem | ⟨a, ha, b, hb, hab, hgcd⟩
  · refine ⟨fun z => if z = q₀ then 1 else 0, ?_, ?_, ?_⟩
    · rw [← Finset.add_sum_erase S _ hmem]
      have hrest : ∑ z ∈ S.erase q₀, (if z = q₀ then (1 : ℤ) else 0) * (z : ℤ) = 0 :=
        Finset.sum_eq_zero fun z hz => by simp [(Finset.mem_erase.mp hz).1]
      rw [hrest, add_zero]; simp [q₀]
    · rw [← Finset.add_sum_erase S _ hmem]
      have hrest : ∑ z ∈ S.erase q₀, |(if z = q₀ then (1 : ℤ) else 0)| = 0 :=
        Finset.sum_eq_zero fun z hz => by simp [(Finset.mem_erase.mp hz).1]
      rw [hrest, add_zero]; simp [q₀]
    · rw [← Finset.add_sum_erase S _ hmem]
      have hrest : ∑ z ∈ S.erase q₀, |(if z = q₀ then (1 : ℤ) else 0)| = 0 :=
        Finset.sum_eq_zero fun z hz => by simp [(Finset.mem_erase.mp hz).1]
      rw [hrest, add_zero]
      have hm_le : ((S.max' hne / q₀ : ℕ) : ℤ) ≤ 8 := by exact_mod_cast hm_max_le8
      simp only [show S.gcd id = q₀ from rfl, ↓reduceIte, abs_one]; omega
  · have hda : q₀ ∣ a := Finset.gcd_dvd ha
    have hdb : q₀ ∣ b := Finset.gcd_dvd hb
    let x := a / q₀
    let y := b / q₀
    have ha_eq : a = q₀ * x := (Nat.mul_div_cancel' hda).symm
    have hb_eq : b = q₀ * y := (Nat.mul_div_cancel' hdb).symm
    have ha_icc := Finset.mem_Icc.mp (hsub ha)
    have hb_icc := Finset.mem_Icc.mp (hsub hb)
    have hx_pos : 1 ≤ x := Nat.div_pos (Nat.le_of_dvd (by omega) hda) hq0_pos
    have hy_le8 : y ≤ 8 := (Nat.div_le_self b q₀).trans hb_icc.2
    have hxy : x < y := Nat.lt_of_mul_lt_mul_left (by rwa [← ha_eq, ← hb_eq])
    have hcop : Nat.gcd x y = 1 := by
      have hmul : q₀ * Nat.gcd x y = q₀ := by
        calc q₀ * Nat.gcd x y = Nat.gcd (q₀ * x) (q₀ * y) := (Nat.gcd_mul_left q₀ x y).symm
          _ = Nat.gcd a b := by rw [← ha_eq, ← hb_eq]
          _ = q₀ := hgcd
      exact Nat.mul_left_cancel hq0_pos (hmul.trans (mul_one q₀).symm)
    obtain ⟨hbez, hnorm⟩ := bezoutCoeff2_spec hx_pos hxy hy_le8 hcop
    let cx := (bezoutCoeff2 x y).1
    let cy := (bezoutCoeff2 x y).2
    let c : ℕ → ℤ := fun z => if z = a then cx else if z = b then cy else 0
    have hba_ne : b ≠ a := hab.ne'
    have hsum_eq : ∑ z ∈ S, c z * (z : ℤ) = cx * (a : ℤ) + cy * (b : ℤ) := by
      rw [← Finset.add_sum_erase S _ ha]
      have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba_ne, hb⟩
      rw [← Finset.add_sum_erase (S.erase a) _ hb_er]
      have hrest : ∑ z ∈ (S.erase a).erase b, c z * (z : ℤ) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          have hz1 := (Finset.mem_erase.mp hz).1
          have hz2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          simp [c, hz1, hz2]
      rw [hrest]; simp [c, hba_ne]
    have hsum_abs : ∑ z ∈ S, |c z| = |cx| + |cy| := by
      rw [← Finset.add_sum_erase S _ ha]
      have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba_ne, hb⟩
      rw [← Finset.add_sum_erase (S.erase a) _ hb_er]
      have hrest : ∑ z ∈ (S.erase a).erase b, |c z| = 0 :=
        Finset.sum_eq_zero fun z hz => by
          have hz1 := (Finset.mem_erase.mp hz).1
          have hz2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          simp [c, hz1, hz2]
      rw [hrest]; simp [c, hba_ne]
    refine ⟨c, ?_, ?_, ?_⟩
    · rw [hsum_eq, ha_eq, hb_eq]; push_cast
      calc cx * ((q₀ : ℤ) * (x : ℤ)) + cy * ((q₀ : ℤ) * (y : ℤ))
          = (q₀ : ℤ) * (cx * (x : ℤ) + cy * (y : ℤ)) := by ring
        _ = (q₀ : ℤ) := by rw [hbez, mul_one]
    · rw [hsum_abs]; exact hnorm
    · rw [hsum_abs]
      have h2 : ((S.max' hne / q₀ : ℕ) : ℤ) ≤ 8 := by exact_mod_cast hm_max_le8
      have hnn : 0 ≤ ((S.max' hne / q₀ : ℕ) : ℤ) := Int.natCast_nonneg _
      nlinarith

/-- **Branch 1 Pure Unique-Factorisation Quiet-Slab Cap (`gcd(3, 4) = 1`).** -/
theorem branch1_generic_uf_quiet_slab_cap {a b : ℕ} (hab : a ≤ b) (j : ℕ → ℕ) (ε : ℕ → ℤ)
    (hj_mono : ∀ s : ℕ, a ≤ s → s < b → j s ≤ j (s + 1))
    (hstep : ∀ s : ℕ, a ≤ s → s < b → (3 : ℤ) ^ (j (s + 1) - j s) * ε (s + 1) = 4 * ε s)
    (ha_nz : ε a ≠ 0) :
    (3 : ℤ) ^ (j b - j a) * ε b = (4 : ℤ) ^ (b - a) * ε a ∧
      (4 : ℤ) ^ (b - a) ∣ ε b ∧ (3 : ℤ) ^ (j b - j a) ∣ ε a ∧
      (4 : ℤ) ^ (b - a) ≤ |ε b| ∧ (3 : ℤ) ^ (j b - j a) ≤ |ε a| := by
  have htel : ∀ d : ℕ, a + d ≤ b →
      (3 : ℤ) ^ (j (a + d) - j a) * ε (a + d) = (4 : ℤ) ^ d * ε a := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
        intro hle
        have hj1 : j a ≤ j (a + d) := by
          have : ∀ k : ℕ, a + k ≤ b → j a ≤ j (a + k) := by
            intro k; induction k with
            | zero => intro _; exact le_rfl
            | succ k ihk => intro hk; exact (ihk (by omega)).trans (hj_mono (a + k) (by omega) (by omega))
          exact this d (by omega)
        have hj2 : j (a + d) ≤ j (a + d + 1) := hj_mono (a + d) (by omega) (by omega)
        have hsplit : j (a + d + 1) - j a = (j (a + d) - j a) + (j (a + d + 1) - j (a + d)) := by omega
        have hs := hstep (a + d) (by omega) (by omega)
        rw [show a + (d + 1) = a + d + 1 by omega, hsplit, pow_add]
        calc ((3 : ℤ) ^ (j (a + d) - j a) * (3 : ℤ) ^ (j (a + d + 1) - j (a + d))) * ε (a + d + 1)
            = (3 : ℤ) ^ (j (a + d) - j a) * ((3 : ℤ) ^ (j (a + d + 1) - j (a + d)) * ε (a + d + 1)) := by ring
          _ = (3 : ℤ) ^ (j (a + d) - j a) * (4 * ε (a + d)) := by rw [hs]
          _ = 4 * ((3 : ℤ) ^ (j (a + d) - j a) * ε (a + d)) := by ring
          _ = 4 * ((4 : ℤ) ^ d * ε a) := by rw [ih (by omega)]
          _ = (4 : ℤ) ^ (d + 1) * ε a := by rw [pow_succ']; ring
  have heq := htel (b - a) (by omega)
  rw [show a + (b - a) = b by omega] at heq
  have hcop : IsCoprime ((3 : ℤ) ^ (j b - j a)) ((4 : ℤ) ^ (b - a)) :=
    IsCoprime.pow (by decide : IsCoprime (3 : ℤ) 4)
  have hd4 : (4 : ℤ) ^ (b - a) ∣ ε b :=
    hcop.symm.dvd_of_dvd_mul_left ⟨ε a, heq⟩
  have hd3 : (3 : ℤ) ^ (j b - j a) ∣ ε a :=
    hcop.dvd_of_dvd_mul_left ⟨ε b, heq.symm⟩
  have hb_nz : ε b ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at heq
    exact absurd heq.symm (mul_ne_zero (by positivity) ha_nz)
  have hle4 : (4 : ℤ) ^ (b - a) ≤ |ε b| :=
    Int.le_of_dvd (abs_pos.mpr hb_nz) (by rcases abs_choice (ε b) with h | h <;> rw [h] <;> [exact hd4; exact hd4.neg_right])
  have hle3 : (3 : ℤ) ^ (j b - j a) ≤ |ε a| :=
    Int.le_of_dvd (abs_pos.mpr ha_nz) (by rcases abs_choice (ε a) with h | h <;> rw [h] <;> [exact hd3; exact hd3.neg_right])
  exact ⟨heq, hd4, hd3, hle4, hle3⟩

private lemma farey_step_invariant_eq {M : ℕ} {K0 h a0 a1 α0 α1 q_s m_s N0 N1 : ℤ}
    {q0 : ℕ} {j0 j1 d : ℕ} (hj1 : j1 = j0 + d)
    (halpha0 : α0 = (3 : ℤ) ^ (M - 1 - j0) * a0)
    (halpha1 : α1 = (3 : ℤ) ^ (M - 1 - j1) * a1)
    (hj1_le : j1 + 1 ≤ M)
    (hcarry : 4 * α0 - (3 : ℤ) ^ d * α1 = q_s * (3 : ℤ) ^ M)
    (hq_m : q_s = (q0 : ℤ) * m_s)
    (hN_step : 4 * N0 - (3 : ℤ) ^ d * N1 = m_s * (K0 + (q0 : ℤ) * h)) :
    ((q0 : ℤ) * N1 * (3 : ℤ) ^ (j1 + 1) - (K0 + (q0 : ℤ) * h) * a1) =
      4 * ((q0 : ℤ) * N0 * (3 : ℤ) ^ (j0 + 1) - (K0 + (q0 : ℤ) * h) * a0) := by
  have he1 : M - 1 - j0 = (M - 1 - j1) + d := by omega
  have he2 : j1 + 1 = (j0 + 1) + d := by omega
  have hM_split : (3 : ℤ) ^ M = (3 : ℤ) ^ (M - 1 - j1) * (3 : ℤ) ^ (j1 + 1) := by
    rw [← pow_add]; congr 1; omega
  have ha_rel : 4 * a0 - a1 = (q0 : ℤ) * m_s * (3 : ℤ) ^ (j0 + 1) := by
    have hpow_nz : (3 : ℤ) ^ (M - 1 - j1) ≠ 0 := by positivity
    have hd_nz : (3 : ℤ) ^ d ≠ 0 := by positivity
    have h4a : 4 * α0 - (3 : ℤ) ^ d * α1 = (3 : ℤ) ^ (M - 1 - j1) * ((3 : ℤ) ^ d * (4 * a0 - a1)) := by
      rw [halpha0, halpha1, he1, pow_add]; ring
    rw [h4a, hM_split, hq_m] at hcarry
    have hc1 : (3 : ℤ) ^ d * (4 * a0 - a1) = (q0 : ℤ) * m_s * (3 : ℤ) ^ (j1 + 1) :=
      mul_left_cancel₀ hpow_nz (by calc (3 : ℤ) ^ (M - 1 - j1) * ((3 : ℤ) ^ d * (4 * a0 - a1))
        = (3 : ℤ) ^ (M - 1 - j1) * ((q0 : ℤ) * m_s * (3 : ℤ) ^ (j1 + 1)) := by linarith)
    have hrhs : (q0 : ℤ) * m_s * (3 : ℤ) ^ (j1 + 1) = (3 : ℤ) ^ d * ((q0 : ℤ) * m_s * (3 : ℤ) ^ (j0 + 1)) := by
      rw [he2, pow_add]; ring
    rw [hrhs] at hc1
    exact mul_left_cancel₀ hd_nz hc1
  have hp3_split : (3 : ℤ) ^ (j1 + 1) = (3 : ℤ) ^ d * (3 : ℤ) ^ (j0 + 1) := by
    rw [he2, pow_add, mul_comm]
  have hN_eq : (3 : ℤ) ^ d * N1 = 4 * N0 - m_s * (K0 + (q0 : ℤ) * h) := by linarith
  have ha_eq : a1 = 4 * a0 - (q0 : ℤ) * m_s * (3 : ℤ) ^ (j0 + 1) := by linarith
  calc (q0 : ℤ) * N1 * (3 : ℤ) ^ (j1 + 1) - (K0 + (q0 : ℤ) * h) * a1
      = (q0 : ℤ) * ((3 : ℤ) ^ d * N1) * (3 : ℤ) ^ (j0 + 1) - (K0 + (q0 : ℤ) * h) * a1 := by
          rw [hp3_split]; ring
    _ = (q0 : ℤ) * (4 * N0 - m_s * (K0 + (q0 : ℤ) * h)) * (3 : ℤ) ^ (j0 + 1) -
          (K0 + (q0 : ℤ) * h) * (4 * a0 - (q0 : ℤ) * m_s * (3 : ℤ) ^ (j0 + 1)) := by rw [hN_eq, ha_eq]
    _ = 4 * ((q0 : ℤ) * N0 * (3 : ℤ) ^ (j0 + 1) - (K0 + (q0 : ℤ) * h) * a0) := by ring

private lemma farey_U_abs_bound {M ℓ q₀ j_s : ℕ} {U_s E_s u_a α_s xi_tilde : ℤ}
    (hq0_pos : 0 < q₀) (hq0_le : q₀ ≤ 8) (hj_le : j_s + 1 ≤ M)
    (hα : α_s = (3 : ℤ) ^ (M - 1 - j_s) * u_a)
    (hu_nn : 0 ≤ u_a) (hu_lt : u_a < (3 : ℤ) ^ (j_s + 1))
    (hid : (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * U_s =
      -(q₀ : ℤ) * E_s - xi_tilde * (3 : ℤ) ^ (M - 1 - j_s) * u_a)
    (hquiet : 1067 * |E_s| < (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) :
    (1067 * |xi_tilde| ≤ 65 * (2 : ℤ) ^ ℓ → 1067 * |U_s| < 73 * (3 : ℤ) ^ (j_s + 1)) ∧
      (|xi_tilde| ≤ (2 : ℤ) ^ ℓ / 2 → |U_s| < (3 : ℤ) ^ (j_s + 1)) := by
  have _ := hα
  have h2_pos : (0 : ℤ) < (2 : ℤ) ^ ℓ := by positivity
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ M := by positivity
  have hpow_m_pos : (0 : ℤ) < (3 : ℤ) ^ (M - 1 - j_s) := by positivity
  have hfac_pos : (0 : ℤ) < (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) := mul_pos h2_pos hpow_m_pos
  have hM_eq : (3 : ℤ) ^ M = (3 : ℤ) ^ (M - 1 - j_s) * (3 : ℤ) ^ (j_s + 1) := by
    rw [← pow_add]; congr 1; omega
  have hlhs : (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * |U_s| =
      |(2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * U_s| := by
    rw [abs_mul, abs_of_pos hfac_pos]
  have htri : |(2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * U_s| ≤
      (q₀ : ℤ) * |E_s| + |xi_tilde| * (3 : ℤ) ^ (M - 1 - j_s) * u_a := by
    rw [hid]
    calc |-(q₀ : ℤ) * E_s - xi_tilde * (3 : ℤ) ^ (M - 1 - j_s) * u_a|
        ≤ |-(q₀ : ℤ) * E_s| + |xi_tilde * (3 : ℤ) ^ (M - 1 - j_s) * u_a| := abs_sub _ _
      _ = (q₀ : ℤ) * |E_s| + |xi_tilde| * (3 : ℤ) ^ (M - 1 - j_s) * u_a := by
          rw [abs_mul, abs_neg, abs_of_pos (by exact_mod_cast hq0_pos),
            abs_mul, abs_mul, abs_of_pos hpow_m_pos, abs_of_nonneg hu_nn]
  have h1 : 1067 * ((q₀ : ℤ) * |E_s|) < 8 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) := by
    have hq8 : (q₀ : ℤ) ≤ 8 := by exact_mod_cast hq0_le
    nlinarith [abs_nonneg E_s]
  have hle_a : (3 : ℤ) ^ (M - 1 - j_s) * u_a ≤ (3 : ℤ) ^ M := by
    rw [hM_eq]; exact mul_le_mul_of_nonneg_left hu_lt.le hpow_m_pos.le
  have hnonneg : 0 ≤ (3 : ℤ) ^ (M - 1 - j_s) * u_a := mul_nonneg hpow_m_pos.le hu_nn
  constructor
  · intro hxi65
    have h2 : 1067 * (|xi_tilde| * (3 : ℤ) ^ (M - 1 - j_s) * u_a) ≤ 65 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) := by
      rw [show 1067 * (|xi_tilde| * (3 : ℤ) ^ (M - 1 - j_s) * u_a) =
        (1067 * |xi_tilde|) * ((3 : ℤ) ^ (M - 1 - j_s) * u_a) by ring]
      exact (mul_le_mul hxi65 hle_a hnonneg (by positivity)).trans_eq (by ring)
    have hcomb_lt : (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * (1067 * |U_s|) <
        (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * (73 * (3 : ℤ) ^ (j_s + 1)) := by
      have hR : 73 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) =
          (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * (73 * (3 : ℤ) ^ (j_s + 1)) := by rw [hM_eq]; ring
      rw [← hR]
      calc (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * (1067 * |U_s|)
          = 1067 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * |U_s|) := by ring
        _ ≤ 1067 * ((q₀ : ℤ) * |E_s| + |xi_tilde| * (3 : ℤ) ^ (M - 1 - j_s) * u_a) := by
            rw [hlhs]; exact mul_le_mul_of_nonneg_left htri (by norm_num)
        _ < 8 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) + 65 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) := by linarith
        _ = 73 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) := by ring
    exact lt_of_mul_lt_mul_left hcomb_lt hfac_pos.le
  · intro hxi_half
    have h2xi : 2 * |xi_tilde| ≤ (2 : ℤ) ^ ℓ := by omega
    have h2 : 2 * (|xi_tilde| * (3 : ℤ) ^ (M - 1 - j_s) * u_a) ≤ (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M := by
      rw [show 2 * (|xi_tilde| * (3 : ℤ) ^ (M - 1 - j_s) * u_a) =
        (2 * |xi_tilde|) * ((3 : ℤ) ^ (M - 1 - j_s) * u_a) by ring]
      exact mul_le_mul h2xi hle_a hnonneg (by positivity)
    have hcomb_lt : (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * (2 * 1067 * |U_s|) <
        (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * (2 * 1067 * (3 : ℤ) ^ (j_s + 1)) := by
      have hR : 2 * 1067 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) =
          (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * (2 * 1067 * (3 : ℤ) ^ (j_s + 1)) := by rw [hM_eq]; ring
      have h12 : 2 * 1067 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * |U_s|) ≤
          2 * 1067 * ((q₀ : ℤ) * |E_s| + |xi_tilde| * (3 : ℤ) ^ (M - 1 - j_s) * u_a) := by
        rw [hlhs]; exact mul_le_mul_of_nonneg_left htri (by norm_num)
      have hmpos : (0 : ℤ) < (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M := mul_pos h2_pos h3_pos
      calc (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * (2 * 1067 * |U_s|)
          = 2 * 1067 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * |U_s|) := by ring
        _ ≤ 2 * 1067 * ((q₀ : ℤ) * |E_s| + |xi_tilde| * (3 : ℤ) ^ (M - 1 - j_s) * u_a) := h12
        _ < 16 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) + 1067 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) := by linarith
        _ < 2 * 1067 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) := by linarith
        _ = (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j_s) * (2 * 1067 * (3 : ℤ) ^ (j_s + 1)) := hR
    have hmul := lt_of_mul_lt_mul_left hcomb_lt hfac_pos.le
    omega

/-- **Universal Farey-Lifting Quiet-Slab `3`-Adic Lock (`C = 1067`).** -/
theorem universal_farey_lifting_three_adic_lock {P M ℓ q₀ a b : ℕ} (hab : a ≤ b)
    (hq0_ge : 1 ≤ q₀) (hq0_le : q₀ ≤ 8)
    (r_odd h K₀ xi_tilde : ℤ)
    (hq0_rel : (q₀ : ℤ) * r_odd * (3 : ℤ) ^ M = (2 : ℤ) ^ ℓ * K₀ - xi_tilde)
    (hxi_m : ∀ m_s : ℤ, |m_s| * (q₀ : ℤ) ≤ 8 → 1067 * |m_s * xi_tilde| ≤ 520 * (2 : ℤ) ^ ℓ)
    (j N u_invA α : ℕ → ℕ)
    (hj_bd : ∀ s : ℕ, a ≤ s → s ≤ b → j s + 1 ≤ M)
    (hd_step : ∀ s : ℕ, a ≤ s → s < b → j (s + 1) - j s ≤ 2 ∧ j s ≤ j (s + 1))
    (ha_lt : ∀ s : ℕ, a ≤ s → s ≤ b → 0 ≤ (u_invA s : ℤ) ∧ (u_invA s : ℤ) < (3 : ℤ) ^ (j s + 1))
    (ha_inv : ∀ s : ℕ, a ≤ s → s ≤ b →
      (2 : ℤ) ^ (2 * (P - s)) * (u_invA s : ℤ) ≡ 1 [ZMOD (3 : ℤ) ^ (j s + 1)])
    (hα_eq : ∀ s : ℕ, a ≤ s → s ≤ b → (α s : ℤ) = (3 : ℤ) ^ (M - 1 - j s) * (u_invA s : ℤ))
    (hcarry : ∀ s : ℕ, a ≤ s → s < b → ∃ m_s : ℤ, |m_s| * (q₀ : ℤ) ≤ 8 ∧
      4 * (α s : ℤ) - (3 : ℤ) ^ (j (s + 1) - j s) * (α (s + 1) : ℤ) = (q₀ : ℤ) * m_s * (3 : ℤ) ^ M)
    (hquiet : ∀ s : ℕ, a ≤ s → s ≤ b →
      1067 * |r_odd * (α s : ℤ) * (3 : ℤ) ^ M + h * (α s : ℤ) * (2 : ℤ) ^ ℓ -
        (N s : ℤ) * (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M| < (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) :
    let U : ℕ → ℤ := fun s =>
      (q₀ : ℤ) * (N s : ℤ) * (3 : ℤ) ^ (j s + 1) - (K₀ + (q₀ : ℤ) * h) * (u_invA s : ℤ)
    let T : ℤ := xi_tilde + (2 : ℤ) ^ ℓ * (q₀ : ℤ) * h
    (∀ s : ℕ, a ≤ s → s < b → U (s + 1) = 4 * U s) ∧
      U b = (4 : ℤ) ^ (b - a) * U a ∧
      (∀ s : ℕ, a ≤ s → s ≤ b → 1067 * |xi_tilde| ≤ 65 * (2 : ℤ) ^ ℓ →
        1067 * |U s| < 73 * (3 : ℤ) ^ (j s + 1)) ∧
      (∀ s : ℕ, a ≤ s → s ≤ b → |xi_tilde| ≤ (2 : ℤ) ^ ℓ / 2 →
        |U s| < (3 : ℤ) ^ (j s + 1)) ∧
      ((b ≤ P →
        (3 : ℤ) ^ (j b + 1) ∣ (2 : ℤ) ^ (2 * (P - a) + ℓ) * U a + T) ∧
       ((ℓ ≤ 3 → h ≠ 0) → |xi_tilde| < (2 : ℤ) ^ ℓ → (ℓ ≥ 4 → xi_tilde ≠ 0) →
        (ℓ ≤ 3 → xi_tilde = 0) →
        T ≠ 0 ∧ |T| ≤ (2 : ℤ) ^ ℓ * (8 * |h| + 1))) := by
  dsimp only
  set U : ℕ → ℤ := fun s =>
    (q₀ : ℤ) * (N s : ℤ) * (3 : ℤ) ^ (j s + 1) - (K₀ + (q₀ : ℤ) * h) * (u_invA s : ℤ)
  set T : ℤ := xi_tilde + (2 : ℤ) ^ ℓ * (q₀ : ℤ) * h
  have h2_pos : (0 : ℤ) < (2 : ℤ) ^ ℓ := by positivity
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ M := by positivity
  have hstep : ∀ s : ℕ, a ≤ s → s < b → U (s + 1) = 4 * U s := by
    intro s hsa hsb
    obtain ⟨m_s, hm_bd, hcs⟩ := hcarry s hsa hsb
    have hd := hd_step s hsa hsb
    let d := j (s + 1) - j s
    have h3d_le : (3 : ℤ) ^ d ≤ 9 := by
      have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases this with hd0 | hd1 | hd2
      · simp [hd0]
      · simp [hd1]
      · simp [hd2]
    let E0 := r_odd * (α s : ℤ) * (3 : ℤ) ^ M + h * (α s : ℤ) * (2 : ℤ) ^ ℓ -
      (N s : ℤ) * (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M
    let E1 := r_odd * (α (s + 1) : ℤ) * (3 : ℤ) ^ M + h * (α (s + 1) : ℤ) * (2 : ℤ) ^ ℓ -
      (N (s + 1) : ℤ) * (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M
    have hq0 := hquiet s hsa hsb.le
    have hq1 := hquiet (s + 1) (by omega) (by omega)
    change 1067 * |E0| < (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M at hq0
    change 1067 * |E1| < (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M at hq1
    have hK_eq : (2 : ℤ) ^ ℓ * K₀ = (q₀ : ℤ) * r_odd * (3 : ℤ) ^ M + xi_tilde := by linarith
    have hcomb : (4 * (N s : ℤ) - (3 : ℤ) ^ d * (N (s + 1) : ℤ) - m_s * (K₀ + (q₀ : ℤ) * h)) *
        ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) =
        -((3 : ℤ) ^ M * (m_s * xi_tilde)) - (4 * E0 - (3 : ℤ) ^ d * E1) := by
      calc (4 * (N s : ℤ) - (3 : ℤ) ^ d * (N (s + 1) : ℤ) - m_s * (K₀ + (q₀ : ℤ) * h)) *
              ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M)
          = 4 * ((N s : ℤ) * (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) -
              (3 : ℤ) ^ d * ((N (s + 1) : ℤ) * (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) -
              m_s * ((2 : ℤ) ^ ℓ * K₀) * (3 : ℤ) ^ M -
              (q₀ : ℤ) * m_s * h * (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M := by ring
        _ = 4 * (r_odd * (α s : ℤ) * (3 : ℤ) ^ M + h * (α s : ℤ) * (2 : ℤ) ^ ℓ - E0) -
              (3 : ℤ) ^ d * (r_odd * (α (s + 1) : ℤ) * (3 : ℤ) ^ M + h * (α (s + 1) : ℤ) * (2 : ℤ) ^ ℓ - E1) -
              m_s * ((q₀ : ℤ) * r_odd * (3 : ℤ) ^ M + xi_tilde) * (3 : ℤ) ^ M -
              (q₀ : ℤ) * m_s * h * (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M := by
              rw [hK_eq]; dsimp [E0, E1]; ring
        _ = -((3 : ℤ) ^ M * (m_s * xi_tilde)) - (4 * E0 - (3 : ℤ) ^ d * E1) +
              (r_odd * (3 : ℤ) ^ M + h * (2 : ℤ) ^ ℓ) *
                (4 * (α s : ℤ) - (3 : ℤ) ^ d * (α (s + 1) : ℤ) - (q₀ : ℤ) * m_s * (3 : ℤ) ^ M) := by ring
        _ = -((3 : ℤ) ^ M * (m_s * xi_tilde)) - (4 * E0 - (3 : ℤ) ^ d * E1) := by rw [hcs]; ring
    have hxi_b := hxi_m m_s hm_bd
    have htri : 1067 * |-((3 : ℤ) ^ M * (m_s * xi_tilde)) - (4 * E0 - (3 : ℤ) ^ d * E1)| <
        533 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) := by
      have h1 : |4 * E0 - (3 : ℤ) ^ d * E1| ≤ 4 * |E0| + 9 * |E1| := by
        calc |4 * E0 - (3 : ℤ) ^ d * E1|
            ≤ |4 * E0| + |(3 : ℤ) ^ d * E1| := abs_sub _ _
          _ = 4 * |E0| + (3 : ℤ) ^ d * |E1| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4),
                abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ d)]
          _ ≤ 4 * |E0| + 9 * |E1| := by
              linarith [mul_le_mul_of_nonneg_right h3d_le (abs_nonneg E1)]
      have h2 : |-((3 : ℤ) ^ M * (m_s * xi_tilde)) - (4 * E0 - (3 : ℤ) ^ d * E1)| ≤
          (3 : ℤ) ^ M * |m_s * xi_tilde| + |4 * E0 - (3 : ℤ) ^ d * E1| := by
        calc _ ≤ |-((3 : ℤ) ^ M * (m_s * xi_tilde))| + |4 * E0 - (3 : ℤ) ^ d * E1| := abs_sub _ _
          _ = (3 : ℤ) ^ M * |m_s * xi_tilde| + |4 * E0 - (3 : ℤ) ^ d * E1| := by
              rw [abs_neg, abs_mul, abs_of_pos h3_pos]
      have hm_le : 1067 * ((3 : ℤ) ^ M * |m_s * xi_tilde|) ≤ 520 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) := by
        calc 1067 * ((3 : ℤ) ^ M * |m_s * xi_tilde|)
            = (3 : ℤ) ^ M * (1067 * |m_s * xi_tilde|) := by ring
          _ ≤ (3 : ℤ) ^ M * (520 * (2 : ℤ) ^ ℓ) := mul_le_mul_of_nonneg_left hxi_b h3_pos.le
          _ = 520 * ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) := by ring
      nlinarith
    have hdiff_zero : 4 * (N s : ℤ) - (3 : ℤ) ^ d * (N (s + 1) : ℤ) - m_s * (K₀ + (q₀ : ℤ) * h) = 0 := by
      by_contra hnz
      have hge1 := Int.one_le_abs hnz
      have h23_pos : (0 : ℤ) < (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M := mul_pos h2_pos h3_pos
      have hprod_ge : (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M ≤
          |(4 * (N s : ℤ) - (3 : ℤ) ^ d * (N (s + 1) : ℤ) - m_s * (K₀ + (q₀ : ℤ) * h)) *
            ((2 : ℤ) ^ ℓ * (3 : ℤ) ^ M)| := by
        rw [abs_mul, abs_of_pos h23_pos]
        exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hge1 h23_pos.le)
      rw [hcomb] at hprod_ge
      linarith
    exact farey_step_invariant_eq (d := d) (m_s := m_s) (by omega)
      (hα_eq s hsa (by omega)) (hα_eq (s + 1) (by omega) (by omega))
      (hj_bd (s + 1) (by omega) (by omega)) (by linarith [hcs]) rfl (by linarith [hdiff_zero])
  have htel : ∀ t : ℕ, a + t ≤ b → U (a + t) = (4 : ℤ) ^ t * U a := fun t => by
    induction t with
    | zero => intro _; simp
    | succ t ih => intro hle; rw [show a + (t + 1) = a + t + 1 by omega, hstep (a + t) (by omega) (by omega), ih (by omega), pow_succ']; ring
  have hUb : U b = (4 : ℤ) ^ (b - a) * U a := by
    have := htel (b - a) (by omega); rwa [show a + (b - a) = b by omega] at this
  have hU_ident : ∀ s : ℕ, a ≤ s → s ≤ b →
      (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j s) * U s =
        -(q₀ : ℤ) * (r_odd * (α s : ℤ) * (3 : ℤ) ^ M + h * (α s : ℤ) * (2 : ℤ) ^ ℓ -
          (N s : ℤ) * (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) -
        xi_tilde * (3 : ℤ) ^ (M - 1 - j s) * (u_invA s : ℤ) := by
    intro s hsa hsb
    have hj_le : j s + 1 ≤ M := hj_bd s hsa hsb
    have hM_eq : (3 : ℤ) ^ (M - 1 - j s) * (3 : ℤ) ^ (j s + 1) = (3 : ℤ) ^ M := by
      rw [← pow_add]; congr 1; omega
    have hα_s := hα_eq s hsa hsb
    calc (2 : ℤ) ^ ℓ * (3 : ℤ) ^ (M - 1 - j s) * U s
        = (q₀ : ℤ) * (N s : ℤ) * (2 : ℤ) ^ ℓ * ((3 : ℤ) ^ (M - 1 - j s) * (3 : ℤ) ^ (j s + 1)) -
            ((2 : ℤ) ^ ℓ * K₀ + (2 : ℤ) ^ ℓ * (q₀ : ℤ) * h) * ((3 : ℤ) ^ (M - 1 - j s) * (u_invA s : ℤ)) := by
            dsimp [U]; ring
      _ = (q₀ : ℤ) * (N s : ℤ) * (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M -
            ((q₀ : ℤ) * r_odd * (3 : ℤ) ^ M + xi_tilde + (2 : ℤ) ^ ℓ * (q₀ : ℤ) * h) * (α s : ℤ) := by
            rw [hM_eq, ← hα_s, show (2 : ℤ) ^ ℓ * K₀ = (q₀ : ℤ) * r_odd * (3 : ℤ) ^ M + xi_tilde by linarith]
      _ = -(q₀ : ℤ) * (r_odd * (α s : ℤ) * (3 : ℤ) ^ M + h * (α s : ℤ) * (2 : ℤ) ^ ℓ -
            (N s : ℤ) * (2 : ℤ) ^ ℓ * (3 : ℤ) ^ M) - xi_tilde * (α s : ℤ) := by ring
      _ = _ := by rw [hα_s]; ring
  have hU_bds : ∀ s : ℕ, a ≤ s → s ≤ b →
      (1067 * |xi_tilde| ≤ 65 * (2 : ℤ) ^ ℓ → 1067 * |U s| < 73 * (3 : ℤ) ^ (j s + 1)) ∧
      (|xi_tilde| ≤ (2 : ℤ) ^ ℓ / 2 → |U s| < (3 : ℤ) ^ (j s + 1)) := fun s hsa hsb =>
    farey_U_abs_bound (by omega) hq0_le (hj_bd s hsa hsb) (hα_eq s hsa hsb)
      (ha_lt s hsa hsb).1 (ha_lt s hsa hsb).2 (hU_ident s hsa hsb) (hquiet s hsa hsb)
  have hdvd_slab : b ≤ P → (3 : ℤ) ^ (j b + 1) ∣ (2 : ℤ) ^ (2 * (P - a) + ℓ) * U a + T := by
    intro hbP
    have heq_p : (2 : ℤ) ^ (2 * (P - a) + ℓ) * U a = (2 : ℤ) ^ (2 * (P - b) + ℓ) * U b := by
      rw [hUb, show 2 * (P - a) + ℓ = (2 * (P - b) + ℓ) + 2 * (b - a) by omega, pow_add,
        show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    rw [heq_p]
    have hmod_inv := ha_inv b hab le_rfl
    have hdvd_3M : (3 : ℤ) ^ (j b + 1) ∣ (3 : ℤ) ^ M := pow_dvd_pow (3 : ℤ) (hj_bd b hab le_rfl)
    have hid_b : (2 : ℤ) ^ (2 * (P - b) + ℓ) * U b + T =
        (3 : ℤ) ^ (j b + 1) * ((2 : ℤ) ^ (2 * (P - b) + ℓ) * (q₀ : ℤ) * (N b : ℤ)) -
          (2 : ℤ) ^ ℓ * (K₀ + (q₀ : ℤ) * h) * ((2 : ℤ) ^ (2 * (P - b)) * (u_invA b : ℤ) - 1) -
          (q₀ : ℤ) * r_odd * (3 : ℤ) ^ M := by
      have hK_eq : (2 : ℤ) ^ ℓ * K₀ - xi_tilde = (q₀ : ℤ) * r_odd * (3 : ℤ) ^ M := hq0_rel.symm
      rw [pow_add (2 : ℤ) (2 * (P - b)) ℓ]; dsimp [U, T]; linarith
    rw [hid_b]
    refine dvd_sub (dvd_sub (dvd_mul_right _ _) ?_) (dvd_mul_of_dvd_right hdvd_3M _)
    exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hmod_inv.symm) _
  have htarget : (ℓ ≤ 3 → h ≠ 0) → |xi_tilde| < (2 : ℤ) ^ ℓ → (ℓ ≥ 4 → xi_tilde ≠ 0) →
      (ℓ ≤ 3 → xi_tilde = 0) → T ≠ 0 ∧ |T| ≤ (2 : ℤ) ^ ℓ * (8 * |h| + 1) := by
    intro hmod8 hlt_2l hnz4 hz3
    refine ⟨?_, ?_⟩
    · by_cases hle3 : ℓ ≤ 3
      · dsimp [T]; rw [hz3 hle3, zero_add]
        exact mul_ne_zero (mul_ne_zero h2_pos.ne' (by exact_mod_cast (by omega : q₀ ≠ 0))) (hmod8 hle3)
      · intro hT0
        have hdvd_xi : (2 : ℤ) ^ ℓ ∣ xi_tilde := ⟨-(q₀ : ℤ) * h, by dsimp [T] at hT0; linarith⟩
        have hd_abs : (2 : ℤ) ^ ℓ ∣ |xi_tilde| := by
          rcases abs_choice xi_tilde with hc | hc <;> rw [hc]
          · exact hdvd_xi
          · exact hdvd_xi.neg_right
        have hle := Int.le_of_dvd (abs_pos.mpr (hnz4 (by omega))) hd_abs
        linarith
    · have hq8 : (q₀ : ℤ) ≤ 8 := by exact_mod_cast hq0_le
      have hmul_le : (2 : ℤ) ^ ℓ * (q₀ : ℤ) * |h| ≤ (2 : ℤ) ^ ℓ * 8 * |h| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq8 h2_pos.le) (abs_nonneg h)
      calc |T| ≤ |xi_tilde| + |(2 : ℤ) ^ ℓ * (q₀ : ℤ) * h| := abs_add_le _ _
        _ = |xi_tilde| + (2 : ℤ) ^ ℓ * (q₀ : ℤ) * |h| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h2_pos.le, abs_of_nonneg (Int.natCast_nonneg _)]
        _ ≤ (2 : ℤ) ^ ℓ + (2 : ℤ) ^ ℓ * 8 * |h| := by linarith
        _ = (2 : ℤ) ^ ℓ * (8 * |h| + 1) := by ring
  exact ⟨hstep, hUb, fun s hsa hsb => (hU_bds s hsa hsb).1, fun s hsa hsb => (hU_bds s hsa hsb).2,
    hdvd_slab, htarget⟩

end

end CollatzAnalytic.FareyLiftingQuietSlabBase

-- APAF Bioinformatics | FareyLiftingQuietSlabBase.lean | Approved | 2026-12-18
