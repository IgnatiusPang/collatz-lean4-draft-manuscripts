/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SwapGridConstantZCore
import CollatzAnalytic.SwapGridExitJumpAndBulkLTECore

/-!
# General-`k` Constant-`Z` Bulk `m_C = 1` Uniqueness & `{2, 3}`-Smooth Exclusion (`Track 29A`)

Generalises Campaign 28's `k = 1` bulk `2`-adic Lifting-The-Exponent (LTE) theorem to **all** `k : ℕ`:
1. `zGrid_ne_neg_k_of_not_three_pow_dvd`: whenever `3^a ∤ k`, `zGrid L k r a ≠ -k` (`srem ≠ 0` when `k < 2^M`).
2. `even_k_zGrid_ne_three_pow`: for every even `k` (`k % 2 = 0`) and `2 * r < L`, no `zGrid` lift can
   have `|zGrid L k r a| = 3 ^ v` (`2 ∣ m_C`, hence `m_C ≥ 2` unconditionally).
3. `smooth_k_bulk_mC_ge_two`: for every `{2, 3}`-smooth `k = 2^w * 3^u` with `a > u` in the bulk
   `4 * L < 2^(L - 2*r)`, `|zGrid L k r a| ≠ 3 ^ v` (`0` bulk `m_C = 1` components).
4. `general_k_bulk_pure_three_pow_unique`: for **every** `k : ℕ`, at most one pure-`±3^v` constant-`Z`
   value can exist across the entire bulk `4 * L < 2^(L - 2*r)` (`a ≤ 2*r`).
-/

namespace CollatzAnalytic.GeneralKConstantZBulkUniquenessCore

open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SwapGridExitJumpAndBulkLTECore

private lemma three_pow_mod_two_eq_one (v : ℕ) : 3 ^ v % 2 = 1 := by
  induction v with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private lemma isBadGridPoint_three_pow_lt_len {L k r a v : ℕ}
    (hb : IsBadGridPoint L k r a) (ha : a ≤ 2 * r) (hbulk : 4 * L < 2 ^ (L - 2 * r))
    (hz : |zGrid L k r a| = (3 : ℤ) ^ v) : v < L := by
  by_contra hv_ge
  have h2rL : 2 * r < L := hb.1
  have hZb := isBadGridPoint_abs_zGrid_le hb
  have hpow3 : (3 : ℤ) ^ a ≤ (3 : ℤ) ^ (2 * r) := pow_le_pow_right₀ (by norm_num) ha
  have hpow2 : (2 : ℤ) ^ (L - 2 * r) ≤ (3 : ℤ) ^ (L - 2 * r) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hprod : (3 : ℤ) ^ a * (2 : ℤ) ^ (L - 2 * r) ≤ (3 : ℤ) ^ L :=
    calc (3 : ℤ) ^ a * (2 : ℤ) ^ (L - 2 * r)
        ≤ (3 : ℤ) ^ (2 * r) * (3 : ℤ) ^ (L - 2 * r) := mul_le_mul hpow3 hpow2 (by positivity) (by positivity)
      _ = (3 : ℤ) ^ (2 * r + (L - 2 * r)) := (pow_add 3 (2 * r) _).symm
      _ = (3 : ℤ) ^ L := by congr 1; omega
  have hpow3L : (3 : ℤ) ^ L ≤ (3 : ℤ) ^ v := pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_gt hv_ge)
  have _ : (0 : ℤ) < (3 : ℤ) ^ L := by positivity
  have _ : 0 < (2 ^ (L - 2 * r) : ℕ) := by omega
  linarith

private lemma four_mul_lt_two_pow_ge_three {L M : ℕ} (hL1 : 1 ≤ L) (hbulk : 4 * L < 2 ^ M) : 3 ≤ M := by
  by_contra hlt
  have hle : 2 ^ M ≤ 4 := le_trans (pow_le_pow_right₀ (by decide) (by omega : M ≤ 2)) (by decide)
  omega

/-- If `3 ^ a ∤ k`, then `zGrid L k r a ≠ -(k : ℤ)`. -/
theorem zGrid_ne_neg_k_of_not_three_pow_dvd {L k r a : ℕ} (hndvd : ¬ (3 ^ a ∣ k)) :
    zGrid L k r a ≠ -(k : ℤ) := by
  intro heq
  apply hndvd
  have hdvd : (3 : ℤ) ^ a ∣ zGrid L k r a := zGrid_dvd_three_pow L k r a
  rw [heq, dvd_neg] at hdvd
  exact_mod_cast hdvd

/-- For every even `k`, `|zGrid L k r a|` can never equal `3 ^ v` whenever `2 * r < L`. -/
theorem even_k_zGrid_ne_three_pow {L k r a : ℕ} (hr : 2 * r < L) (heven : k % 2 = 0) (v : ℕ) :
    |zGrid L k r a| ≠ (3 : ℤ) ^ v := by
  intro habs
  have h2pow : (2 : ℤ) ^ 1 ∣ (2 : ℤ) ^ (L - 2 * r) := pow_dvd_pow (2 : ℤ) (by omega)
  have hdvd_sum : (2 : ℤ) ∣ zGrid L k r a + (k : ℤ) :=
    dvd_trans (by simpa using h2pow) (zGrid_add_k_dvd_two_pow L k r a)
  have hdvd_k : (2 : ℤ) ∣ (k : ℤ) := by
    have hk2 : 2 ∣ k := ⟨k / 2, by omega⟩
    exact_mod_cast hk2
  have hdvd_Z : (2 : ℤ) ∣ zGrid L k r a := (Int.dvd_add_left hdvd_k).mp hdvd_sum
  have hdvd_abs : (2 : ℤ) ∣ |zGrid L k r a| := by
    rcases le_or_gt 0 (zGrid L k r a) with hnn | hneg
    · rwa [abs_of_nonneg hnn]
    · rw [abs_of_neg hneg]; exact hdvd_Z.neg_right
  rw [habs] at hdvd_abs
  have hdvdN : 2 ∣ 3 ^ v := by exact_mod_cast hdvd_abs
  have hm := three_pow_mod_two_eq_one v
  omega

/-- For every `{2, 3}`-smooth `k = 2^w * 3^u` with `u < a ≤ 2 * r` inside `4 * L < 2 ^ (L - 2 * r)`,
`m_C = 1` is impossible (`|zGrid L (2^w * 3^u) r a| ≠ 3 ^ v`). -/
theorem smooth_k_bulk_mC_ge_two {L w u r a : ℕ}
    (hbad : IsBadGridPoint L (2 ^ w * 3 ^ u) r a)
    (ha_lo : u < a) (ha_hi : a ≤ 2 * r) (hbulk : 4 * L < 2 ^ (L - 2 * r)) (v : ℕ) :
    |zGrid L (2 ^ w * 3 ^ u) r a| ≠ (3 : ℤ) ^ v := by
  by_cases hw : w = 0
  · subst hw; simp only [pow_zero, one_mul] at hbad ⊢
    intro habs
    have hv_lt := isBadGridPoint_three_pow_lt_len hbad ha_hi hbulk habs
    have hL1 : 1 ≤ L := by have := hbad.1; omega
    have hM3 := four_mul_lt_two_pow_ge_three hL1 hbulk
    have h3a_dvd : (3 : ℤ) ^ a ∣ zGrid L (3 ^ u) r a := zGrid_dvd_three_pow L (3 ^ u) r a
    have ha_le_v : a ≤ v := by
      have habs_dvd : (3 : ℤ) ^ a ∣ |zGrid L (3 ^ u) r a| := by
        rcases le_or_gt 0 (zGrid L (3 ^ u) r a) with h | h
        · rwa [abs_of_nonneg h]
        · rw [abs_of_neg h]; exact h3a_dvd.neg_right
      rw [habs] at habs_dvd
      have hN : 3 ^ a ∣ 3 ^ v := by exact_mod_cast habs_dvd
      have hle : 3 ^ a ≤ 3 ^ v := Nat.le_of_dvd (pow_pos (by decide) v) hN
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hle
    have huv : 1 ≤ v - u := by omega
    have hdvd_Z := zGrid_add_k_dvd_two_pow L (3 ^ u) r a
    have hcop : Nat.Coprime (2 ^ (L - 2 * r)) (3 ^ u) :=
      (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow _ u
    rcases le_or_gt 0 (zGrid L (3 ^ u) r a) with hnn | hneg
    · rw [abs_of_nonneg hnn] at habs
      rw [habs] at hdvd_Z
      push_cast at hdvd_Z
      have heq : (3 : ℤ) ^ v + (3 : ℤ) ^ u = (3 : ℤ) ^ u * ((3 : ℤ) ^ (v - u) + 1) := by
        conv_lhs => rw [← Nat.add_sub_of_le (by omega : u ≤ v), pow_add]
        ring
      rw [heq] at hdvd_Z
      have hdvdN : 2 ^ (L - 2 * r) ∣ 3 ^ u * (3 ^ (v - u) + 1) := by exact_mod_cast hdvd_Z
      have h8 := dvd_trans (pow_dvd_pow 2 hM3) (hcop.dvd_of_dvd_mul_left hdvdN)
      exact not_eight_dvd_three_pow_add_one (v - u) h8
    · rw [abs_of_neg hneg] at habs
      have hZ : zGrid L (3 ^ u) r a = -((3 : ℤ) ^ v) := by linarith
      have hdvd_neg : (2 : ℤ) ^ (L - 2 * r) ∣ (3 : ℤ) ^ v - (3 : ℤ) ^ u := by
        have : (3 : ℤ) ^ v - (3 : ℤ) ^ u = -(zGrid L (3 ^ u) r a + ((3 ^ u : ℕ) : ℤ)) := by
          push_cast; linarith [hZ]
        rw [this]; exact hdvd_Z.neg_right
      have heq : (3 : ℤ) ^ v - (3 : ℤ) ^ u = (3 : ℤ) ^ u * ((3 : ℤ) ^ (v - u) - 1) := by
        conv_lhs => rw [← Nat.add_sub_of_le (by omega : u ≤ v), pow_add]
        ring
      rw [heq] at hdvd_neg
      have hge1 : 1 ≤ 3 ^ (v - u) := Nat.one_le_pow _ 3 (by decide)
      have hdvdN : 2 ^ (L - 2 * r) ∣ 3 ^ u * (3 ^ (v - u) - 1) := by exact_mod_cast hdvd_neg
      have h2M_le := two_pow_dvd_three_pow_sub_one_bound (v - u) (L - 2 * r) huv
        (hcop.dvd_of_dvd_mul_left hdvdN)
      omega
  · have heven : (2 ^ w * 3 ^ u) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 hw) _)
    exact even_k_zGrid_ne_three_pow hbad.1 heven v

/-- For **every** `k : ℕ`, at most one pure `± 3^v` constant-`Z` lift (`m_C = 1`) can occur
across the entire bulk region `4 * L < 2 ^ (L - 2 * r)`, `a ≤ 2 * r`. -/
theorem general_k_bulk_pure_three_pow_unique {L k r₁ a₁ r₂ a₂ v₁ v₂ : ℕ}
    (hb₁ : IsBadGridPoint L k r₁ a₁) (hb₂ : IsBadGridPoint L k r₂ a₂)
    (ha₁ : a₁ ≤ 2 * r₁) (ha₂ : a₂ ≤ 2 * r₂)
    (hbulk₁ : 4 * L < 2 ^ (L - 2 * r₁)) (hbulk₂ : 4 * L < 2 ^ (L - 2 * r₂))
    (hz₁ : |zGrid L k r₁ a₁| = (3 : ℤ) ^ v₁) (hz₂ : |zGrid L k r₂ a₂| = (3 : ℤ) ^ v₂) :
    v₁ = v₂ ∧ zGrid L k r₁ a₁ = zGrid L k r₂ a₂ := by
  have hv₁_lt := isBadGridPoint_three_pow_lt_len hb₁ ha₁ hbulk₁ hz₁
  have hv₂_lt := isBadGridPoint_three_pow_lt_len hb₂ ha₂ hbulk₂ hz₂
  let M : ℕ := min (L - 2 * r₁) (L - 2 * r₂)
  have hbulkM : 4 * L < 2 ^ M := by dsimp [M]; rcases le_total (L - 2 * r₁) (L - 2 * r₂) with h | h <;> simp [h, hbulk₁, hbulk₂]
  have hL1 : 1 ≤ L := by have := hb₁.1; omega
  have hM3 := four_mul_lt_two_pow_ge_three hL1 hbulkM
  have hdvd₁ : (2 : ℤ) ^ M ∣ zGrid L k r₁ a₁ + (k : ℤ) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) (min_le_left _ _)) (zGrid_add_k_dvd_two_pow L k r₁ a₁)
  have hdvd₂ : (2 : ℤ) ^ M ∣ zGrid L k r₂ a₂ + (k : ℤ) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) (min_le_right _ _)) (zGrid_add_k_dvd_two_pow L k r₂ a₂)
  have hdvd_diff : (2 : ℤ) ^ M ∣ zGrid L k r₁ a₁ - zGrid L k r₂ a₂ := by
    have : zGrid L k r₁ a₁ - zGrid L k r₂ a₂ = (zGrid L k r₁ a₁ + k) - (zGrid L k r₂ a₂ + k) := by ring
    rw [this]; exact dvd_sub hdvd₁ hdvd₂
  have hsame_sign_excl : ∀ {u₁ u₂ : ℕ} {z₁ z₂ : ℤ},
      z₁ = (3 : ℤ) ^ u₁ → z₂ = -((3 : ℤ) ^ u₂) → (2 : ℤ) ^ M ∣ z₁ - z₂ → False := by
    intro u₁ u₂ z₁ z₂ hz1 hz2 hdvd
    rw [hz1, hz2, sub_neg_eq_add] at hdvd
    have hsum : ∀ a b : ℕ, (2 : ℤ) ^ M ∣ (3 : ℤ) ^ a + (3 : ℤ) ^ b → False := by
      intro a b hab
      wlog hle : a ≤ b generalizing a b
      · exact this b a (by rw [add_comm]; exact hab) (by omega)
      have hfac : (3 : ℤ) ^ a + (3 : ℤ) ^ b = (3 : ℤ) ^ a * ((3 : ℤ) ^ (b - a) + 1) := by
        conv_lhs => rw [← Nat.add_sub_of_le hle, pow_add]
        ring
      rw [hfac] at hab
      have hdvdN : 2 ^ M ∣ 3 ^ a * (3 ^ (b - a) + 1) := by exact_mod_cast hab
      have hcop : Nat.Coprime (2 ^ M) (3 ^ a) := (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow M a
      exact not_eight_dvd_three_pow_add_one (b - a) (dvd_trans (pow_dvd_pow 2 hM3) (hcop.dvd_of_dvd_mul_left hdvdN))
    exact hsum u₁ u₂ hdvd
  have hsame_eq : ∀ {u₁ u₂ : ℕ}, u₁ < L → u₂ < L → (2 : ℤ) ^ M ∣ (3 : ℤ) ^ u₁ - (3 : ℤ) ^ u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ hdvd
    wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
    · exact (this hu₂ hu₁ (by simpa using hdvd.neg_right) (by omega)).symm
    by_contra hne
    have hdvd' : (2 : ℤ) ^ M ∣ (3 : ℤ) ^ u₂ - (3 : ℤ) ^ u₁ := by simpa using hdvd.neg_right
    have hfac : (3 : ℤ) ^ u₂ - (3 : ℤ) ^ u₁ = (3 : ℤ) ^ u₁ * ((3 : ℤ) ^ (u₂ - u₁) - 1) := by
      conv_lhs => rw [← Nat.add_sub_of_le hle, pow_add]
      ring
    rw [hfac] at hdvd'
    have hge1 : 1 ≤ 3 ^ (u₂ - u₁) := Nat.one_le_pow _ 3 (by decide)
    have hdvdN : 2 ^ M ∣ 3 ^ u₁ * (3 ^ (u₂ - u₁) - 1) := by exact_mod_cast hdvd'
    have hcop : Nat.Coprime (2 ^ M) (3 ^ u₁) := (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow M u₁
    have h2M := two_pow_dvd_three_pow_sub_one_bound (u₂ - u₁) M (by omega) (hcop.dvd_of_dvd_mul_left hdvdN)
    omega
  rcases le_or_gt 0 (zGrid L k r₁ a₁) with h1_nn | h1_neg <;>
    rcases le_or_gt 0 (zGrid L k r₂ a₂) with h2_nn | h2_neg
  · have hz1' : zGrid L k r₁ a₁ = (3 : ℤ) ^ v₁ := by rw [← hz₁, abs_of_nonneg h1_nn]
    have hz2' : zGrid L k r₂ a₂ = (3 : ℤ) ^ v₂ := by rw [← hz₂, abs_of_nonneg h2_nn]
    rw [hz1', hz2'] at hdvd_diff
    have hv := hsame_eq hv₁_lt hv₂_lt hdvd_diff
    exact ⟨hv, by rw [hz1', hz2', hv]⟩
  · have hz1' : zGrid L k r₁ a₁ = (3 : ℤ) ^ v₁ := by rw [← hz₁, abs_of_nonneg h1_nn]
    have hz2' : zGrid L k r₂ a₂ = -((3 : ℤ) ^ v₂) := by linarith [abs_of_neg h2_neg]
    exact absurd hdvd_diff (fun hd => hsame_sign_excl hz1' hz2' hd)
  · have hz1' : zGrid L k r₁ a₁ = -((3 : ℤ) ^ v₁) := by linarith [abs_of_neg h1_neg]
    have hz2' : zGrid L k r₂ a₂ = (3 : ℤ) ^ v₂ := by rw [← hz₂, abs_of_nonneg h2_nn]
    have hdvd_neg : (2 : ℤ) ^ M ∣ zGrid L k r₂ a₂ - zGrid L k r₁ a₁ := by simpa using hdvd_diff.neg_right
    exact absurd hdvd_neg (fun hd => hsame_sign_excl hz2' hz1' hd)
  · have hz1' : zGrid L k r₁ a₁ = -((3 : ℤ) ^ v₁) := by linarith [abs_of_neg h1_neg]
    have hz2' : zGrid L k r₂ a₂ = -((3 : ℤ) ^ v₂) := by linarith [abs_of_neg h2_neg]
    have hdvd_neg : (2 : ℤ) ^ M ∣ (3 : ℤ) ^ v₁ - (3 : ℤ) ^ v₂ := by
      have : (3 : ℤ) ^ v₁ - (3 : ℤ) ^ v₂ = -(zGrid L k r₁ a₁ - zGrid L k r₂ a₂) := by linarith
      rw [this]; exact hdvd_diff.neg_right
    have hv := hsame_eq hv₁_lt hv₂_lt hdvd_neg
    exact ⟨hv, by rw [hz1', hz2', hv]⟩

end CollatzAnalytic.GeneralKConstantZBulkUniquenessCore

-- APAF Bioinformatics | GeneralKConstantZBulkUniquenessCore.lean | Approved | 2026-12-10