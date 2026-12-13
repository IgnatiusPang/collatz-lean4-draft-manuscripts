/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GrowingPolySpreadWeightLockAndLowValleyCollapseCore

/-!
# `c = 1` Valley `2`-Adic `<3>`-Subgroup Lock & Shortcut-Strip Expulsion (`Track 53A-II`)

Formalises Transforms A2, A4-Homogeneous, and A3 (`DE-0125`, `DE-0126`).
-/

namespace CollatzAnalytic.ValleyTwoAdicSubgroupLockAndLowTubeExcursionCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.SpitzerBallotCore CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.NoChristoffelCycles CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.AllSliceWuSpreadAndKappaOneZigZagCollapseCore
open CollatzAnalytic.ArbitrarySpreadWeightLockAndBandSplitHarmonicBase
open CollatzAnalytic.GrowingPolySpreadWeightLockAndLowValleyCollapseCore

/-! ## 1. Transform A2: `c = 1` Valley `2`-Adic `<3>`-Subgroup Lock, Uniqueness, & Mersenne LTE -/

private lemma vta_three_pow_mod8 (h : ℕ) : (Even h → 3 ^ h % 8 = 1) ∧ (Odd h → 3 ^ h % 8 = 3) := by
  induction h with
  | zero => exact ⟨fun _ => by decide, fun ⟨k, hk⟩ => by omega⟩
  | succ k ih => exact ⟨fun ⟨m, hm⟩ => by rw [pow_succ, Nat.mul_mod, ih.2 ⟨m - 1, by omega⟩],
      fun ⟨m, hm⟩ => by rw [pow_succ, Nat.mul_mod, ih.1 ⟨m, by omega⟩]⟩

/-- **Transform A2 (`c = 1` `<3> mod 2^d` Subgroup Lock & Mod-`8` `{5, 7}` Extinction):** -/
theorem c1_valley_two_adic_subgroup_lock_and_mod8_extinction
    {h d u x_next : ℕ} (_hd : 1 ≤ d) (hu_odd : u % 2 = 1) (heq : 2 ^ d * x_next + 1 = 3 ^ h * u) :
    2 ^ d ∣ 3 ^ h * u - 1 ∧ (3 ^ h * u) % 2 ^ d = 1 % 2 ^ d ∧
    (3 ≤ d → (u % 8 = 1 ∨ u % 8 = 3) ∧ (Even h ↔ u % 8 = 1)) := by
  refine ⟨⟨x_next, by omega⟩, by rw [← heq, Nat.mul_add_mod], fun hd3 => ?_⟩
  obtain ⟨t, ht⟩ : 8 ∣ 2 ^ d := by rw [show d = 3 + (d - 3) by omega, pow_add]; exact ⟨2 ^ (d - 3), by norm_num⟩
  have h3hu_mod8 : (3 ^ h * u) % 8 = 1 := by rw [show 3 ^ h * u = 8 * (t * x_next) + 1 by rw [← heq, ht]; ring, Nat.mul_add_mod]
  rw [Nat.mul_mod] at h3hu_mod8; have hu_mod8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  rcases Nat.even_or_odd h with he | ho
  · rw [(vta_three_pow_mod8 h).1 he, one_mul, Nat.mod_mod] at h3hu_mod8; exact ⟨Or.inl h3hu_mod8, ⟨fun _ => h3hu_mod8, fun _ => he⟩⟩
  · rw [(vta_three_pow_mod8 h).2 ho] at h3hu_mod8
    have hu3 : u % 8 = 3 := by rcases hu_mod8 with h1 | h3 | h5 | h7 <;> omega
    exact ⟨Or.inr hu3, ⟨fun he' => False.elim ((Nat.not_even_iff_odd.mpr ho) he'), fun h1 => by omega⟩⟩

/-- **Certified `F2(13)` Separation Against `c = 1` `<3> mod 8` Lock (`Track 53A-II`):** -/
theorem f2_c13_valley_1393_mod8_separation :
    1393 + 13 = 2 ^ 1 * 703 ∧ 2 ^ 4 * 131 + 13 = 3 ^ 1 * 703 ∧ 703 % 8 = 7 ∧
    (3 ^ 1 * 703 - 1) % 2 ^ 4 = 12 ∧ ¬ (2 ^ 4 ∣ 3 ^ 1 * 703 - 1) := by decide

private lemma vta_u_lt_two_pow {h d u x_next : ℕ} (hd : 1 ≤ d)
    (hn : 2 ^ d * x_next + 1 = 3 ^ h * u) (hlt : x_next < 3 ^ h) : u < 2 ^ d := by
  by_contra hge
  have h2d : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd)
  have hlt2 : 2 ^ d * x_next < 2 ^ d * 3 ^ h := Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hmul : 2 ^ d * 3 ^ h ≤ 3 ^ h * u := (Nat.mul_le_mul_right (3 ^ h) (by omega)).trans_eq (mul_comm _ _)
  have h1 : 2 ^ d * x_next + 2 ^ d ≤ 2 ^ d * 3 ^ h := by nlinarith
  omega

private lemma vta_u_le_eq {h d u₁ u₂ x_next₁ x_next₂ : ℕ} (hcop : Nat.Coprime (2 ^ d) (3 ^ h))
    (hn1 : 2 ^ d * x_next₁ + 1 = 3 ^ h * u₁) (hn2 : 2 ^ d * x_next₂ + 1 = 3 ^ h * u₂)
    (hle : u₁ ≤ u₂) (_hlt1 : u₁ < 2 ^ d) (hlt2 : u₂ < 2 ^ d) : u₁ = u₂ := by
  have h3le : 2 ^ d * x_next₁ + 1 ≤ 2 ^ d * x_next₂ + 1 := by rw [hn1, hn2]; exact Nat.mul_le_mul_left _ hle
  have hxn : x_next₁ ≤ x_next₂ := Nat.le_of_mul_le_mul_left (by omega) (pow_pos (by decide : 0 < 2) d)
  have hA : (3 : ℤ) ^ h * ((u₂ : ℤ) - u₁) = (2 : ℤ) ^ d * ((x_next₂ : ℤ) - x_next₁) := by zify at hn1 hn2; linarith
  have hmul_dvd : 2 ^ d ∣ 3 ^ h * (u₂ - u₁) := ⟨x_next₂ - x_next₁, by exact_mod_cast (by zify [hle, hxn]; exact hA)⟩
  obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hmul_dvd
  by_cases hq0 : q = 0
  · rw [hq0, mul_zero] at hq; omega
  · have hle2 : 2 ^ d ≤ u₂ - u₁ := by rw [hq]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hq0)
    omega

/-- **`c = 1` `(h, d)` State-Uniqueness Lock (`Track 53A-II`):** -/
theorem c1_valley_hd_state_uniqueness {h d x₁ x₂ u₁ u₂ x_next₁ x_next₂ : ℕ}
    (hd : 1 ≤ d) (_hu1 : 1 ≤ u₁) (_hu2 : 1 ≤ u₂) (hx1 : x₁ + 1 = 2 ^ h * u₁) (hx2 : x₂ + 1 = 2 ^ h * u₂)
    (hn1 : 2 ^ d * x_next₁ + 1 = 3 ^ h * u₁) (hn2 : 2 ^ d * x_next₂ + 1 = 3 ^ h * u₂)
    (hlt1 : x_next₁ < 3 ^ h) (hlt2 : x_next₂ < 3 ^ h) :
    u₁ < 2 ^ d ∧ u₂ < 2 ^ d ∧ u₁ = u₂ ∧ x₁ = x₂ ∧ x_next₁ = x_next₂ := by
  have hu1_lt := vta_u_lt_two_pow hd hn1 hlt1; have hu2_lt := vta_u_lt_two_pow hd hn2 hlt2
  have hcop : Nat.Coprime (2 ^ d) (3 ^ h) := (by decide : Nat.Coprime 2 3).pow d h
  have hu_eq : u₁ = u₂ := match le_total u₁ u₂ with
    | Or.inl hle => vta_u_le_eq hcop hn1 hn2 hle hu1_lt hu2_lt
    | Or.inr hle => (vta_u_le_eq hcop hn2 hn1 hle hu2_lt hu1_lt).symm
  exact ⟨hu1_lt, hu2_lt, hu_eq, by rw [hu_eq] at hx1; omega,
    Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) d) (by rw [hu_eq] at hn1; omega)⟩

private lemma vta_three_pow_two_pow_exact : ∀ v : ℕ, 1 ≤ v → ∃ q : ℕ, q % 2 = 1 ∧ 3 ^ (2 ^ v) = 1 + 2 ^ (v + 2) * q
  | 0, hv => by omega
  | 1, _ => ⟨1, by decide, by decide⟩
  | k + 2, _ => by
      obtain ⟨q, _, hqk⟩ := vta_three_pow_two_pow_exact (k + 1) (by omega)
      have hmod2 : (2 ^ (k + 2)) % 2 = 0 := by rw [pow_succ', mul_comm]; omega
      refine ⟨q + 2 ^ (k + 2) * q ^ 2, by rw [Nat.add_mod, Nat.mul_mod, hmod2]; omega, ?_⟩
      have h1 : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by rw [pow_succ']
      have h2 : 2 ^ (k + 3) * 2 ^ (k + 3) = 2 ^ (k + 4) * 2 ^ (k + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
      rw [pow_succ (2 : ℕ) (k + 1), pow_mul, hqk]
      calc (1 + 2 ^ (k + 3) * q) ^ 2 = 1 + 2 * 2 ^ (k + 3) * q + (2 ^ (k + 3) * 2 ^ (k + 3)) * q ^ 2 := by ring
        _ = 1 + 2 ^ (k + 4) * (q + 2 ^ (k + 2) * q ^ 2) := by rw [← h1, h2]; ring

private lemma vta_pow_mod_two_pow {M A : ℕ} (hM2 : A ≤ 2 * M) (q : ℕ) :
    ∀ j : ℕ, (1 + 2 ^ M * q) ^ j % 2 ^ A = (1 + j * (2 ^ M * q)) % 2 ^ A
  | 0 => by simp
  | j + 1 => by
      obtain ⟨t, ht⟩ : 2 ^ A ∣ 2 ^ M * 2 ^ M := by rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
      rw [pow_succ, Nat.mul_mod, vta_pow_mod_two_pow hM2 q j, ← Nat.mul_mod,
        show (1 + j * (2 ^ M * q)) * (1 + 2 ^ M * q) = (1 + (j + 1) * (2 ^ M * q)) + (j * q ^ 2 * t) * 2 ^ A by
          calc (1 + j * (2 ^ M * q)) * (1 + 2 ^ M * q) = (1 + (j + 1) * (2 ^ M * q)) + j * q ^ 2 * (2 ^ M * 2 ^ M) := by ring
            _ = _ := by rw [ht]; ring, Nat.add_mul_mod_self_right]

/-- **Mersenne `u_v = 1` `2`-Adic LTE Lock (`Track 53A-II`):** -/
theorem c1_mersenne_valley_two_adic_lte_div
    {h d x_next : ℕ} (hd : 3 ≤ d) (heq : 2 ^ d * x_next + 1 = 3 ^ h * 1) : 2 ^ (d - 2) ∣ h := by
  induction d generalizing x_next with
  | zero => omega
  | succ d ih =>
      by_cases hd2 : d = 2
      · subst hd2
        rw [show (2 ^ (2 + 1) : ℕ) = 8 by decide] at heq
        have h8 : 3 ^ h % 8 = 1 := by rw [← mul_one (3 ^ h), ← heq, Nat.mul_add_mod]
        rcases Nat.even_or_odd h with ⟨m, rfl⟩ | ho
        · exact ⟨m, by omega⟩
        · rw [(vta_three_pow_mod8 h).2 ho] at h8; omega
      · have hd_ge3 : 3 ≤ d := by omega
        obtain ⟨m, hm⟩ := ih hd_ge3 (x_next := 2 * x_next) (by rw [← heq, pow_succ', mul_assoc]; ring)
        obtain ⟨q, hq_odd, hqv⟩ := vta_three_pow_two_pow_exact (d - 2) (by omega)
        have hpow : 3 ^ h % 2 ^ (d + 1) = (1 + m * (2 ^ d * q)) % 2 ^ (d + 1) := by
          rw [hm, pow_mul, hqv, show d - 2 + 2 = d by omega]; exact vta_pow_mod_two_pow (by omega) q m
        have h3h_1 : 3 ^ h % 2 ^ (d + 1) = 1 := by
          have h1lt : 1 < 2 ^ (d + 1) := le_trans (by decide : 1 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
          rw [← mul_one (3 ^ h), ← heq, Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
        have hm_even : m % 2 = 0 := by
          by_contra hm_ne
          have hmq_odd : (m * q) % 2 = 1 := by rw [Nat.mul_mod, show m % 2 = 1 by omega, hq_odd]
          have hp : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
          have hexp : 1 + m * (2 ^ d * q) = (1 + 2 ^ d) + ((m * q) / 2) * 2 ^ (d + 1) := by
            have hmq : m * q = 2 * ((m * q) / 2) + 1 := by omega
            calc 1 + m * (2 ^ d * q) = 1 + 2 ^ d * (m * q) := by ring
              _ = 1 + 2 ^ d * (2 * ((m * q) / 2) + 1) := by conv_lhs => rw [hmq]
              _ = (1 + 2 ^ d) + ((m * q) / 2) * 2 ^ (d + 1) := by rw [hp]; ring
          have hlt_pow : 1 + 2 ^ d < 2 ^ (d + 1) := by
            have : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hd_ge3); rw [hp]; omega
          rw [hexp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_pow, h3h_1] at hpow
          have : 0 < 2 ^ d := pow_pos (by decide) _; omega
        rw [hm, show m = 2 * (m / 2) by omega, show d + 1 - 2 = (d - 2) + 1 by omega, pow_succ]; exact ⟨m / 2, by ring⟩

/-! ## 2. Transform A4-Homogeneous Cancellation & `DE-0125` Cycle `abc` Contrast -/

/-- **Transform A4-Homogeneous Identical-`(h, d)` Cancellation (`Track 53A-II`):** -/
theorem identical_hd_valley_difference_divisibility {c h d x₁ x₂ u₁ u₂ x_next₁ x_next₂ : ℕ}
    (hx1 : x₁ + c = 2 ^ h * u₁) (hx2 : x₂ + c = 2 ^ h * u₂)
    (hn1 : 2 ^ d * x_next₁ + c = 3 ^ h * u₁) (hn2 : 2 ^ d * x_next₂ + c = 3 ^ h * u₂) :
    (2 : ℤ) ^ (h + d) * ((x_next₂ : ℤ) - (x_next₁ : ℤ)) = (3 : ℤ) ^ h * ((x₂ : ℤ) - (x₁ : ℤ)) ∧
    (2 : ℤ) ^ (h + d) ∣ ((x₂ : ℤ) - (x₁ : ℤ)) ∧ (3 : ℤ) ^ h ∣ ((x_next₂ : ℤ) - (x_next₁ : ℤ)) := by
  have hx1z : (x₁ : ℤ) + c = (2 : ℤ) ^ h * u₁ := by exact_mod_cast hx1
  have hx2z : (x₂ : ℤ) + c = (2 : ℤ) ^ h * u₂ := by exact_mod_cast hx2
  have hn1z : (2 : ℤ) ^ d * x_next₁ + c = (3 : ℤ) ^ h * u₁ := by exact_mod_cast hn1
  have hn2z : (2 : ℤ) ^ d * x_next₂ + c = (3 : ℤ) ^ h * u₂ := by exact_mod_cast hn2
  have hdx : (x₂ : ℤ) - x₁ = (2 : ℤ) ^ h * ((u₂ : ℤ) - u₁) := by linarith
  have hdn : (2 : ℤ) ^ d * ((x_next₂ : ℤ) - x_next₁) = (3 : ℤ) ^ h * ((u₂ : ℤ) - u₁) := by linarith
  have heq : (2 : ℤ) ^ (h + d) * ((x_next₂ : ℤ) - x_next₁) = (3 : ℤ) ^ h * ((x₂ : ℤ) - x₁) := by rw [pow_add, mul_assoc, hdn, ← mul_assoc, mul_comm ((2 : ℤ) ^ h), mul_assoc, ← hdx]
  have hcop : IsCoprime ((2 : ℤ) ^ (h + d)) ((3 : ℤ) ^ h) := (by decide : Nat.Coprime 2 3).pow (h + d) h |>.isCoprime
  exact ⟨heq, hcop.dvd_of_dvd_mul_left ⟨_, heq.symm⟩, hcop.symm.dvd_of_dvd_mul_left ⟨_, heq⟩⟩

/-- Certified `F2(13)` identical-`(h, d)` pair `(1087, 1231)` and `DE-0125` cycle `abc` deficit. -/
theorem f2_c13_identical_hd_and_de0125_abc_deficit :
    ((2 : ℤ) ^ (2 + 1) * ((175 : ℤ) - 13) = (3 : ℤ) ^ 2 * ((1231 : ℤ) - 1087) ∧ (2 : ℤ) ^ (2 + 1) ∣ ((1231 : ℤ) - 1087)) ∧
    (∀ S_blk L_dx : ℝ, 0 < S_blk → 0 < L_dx → (S_blk + L_dx) / (2 * L_dx + S_blk) < 1) :=
  ⟨⟨by decide, ⟨18, by decide⟩⟩, fun _ _ _ _ => (div_lt_one (by linarith)).mpr (by linarith)⟩

/-! ## 3. Transform A3: Shortcut-Strip `[x_min, (53 / 10) * x_min]` Expulsion & `DE-0126` -/

private lemma vta_h65_err : |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 1056 / 100000 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_gt : (1093 / 1000 : ℝ) < Real.log 3 := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3))
    rw [Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp] at hl; linarith [Real.exp_one_lt_d9]
  have h2_split : (65 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 33) := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have h3_eq : (41 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 41) := by rw [Real.log_pow]; push_cast; ring
  have h65_pos : 0 < (65 : ℝ) * (Real.log 2 / Real.log 3) - 41 := by
    have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 41 < (2 : ℝ) ^ 32 * (2 : ℝ) ^ 33)
    have hdiv := (lt_div_iff₀ hl3).mpr (by linarith : (41 : ℝ) * Real.log 3 < 65 * Real.log 2); rw [mul_div_assoc] at hdiv; linarith
  have hmul : 65 * Real.log 2 - 41 * Real.log 3 < 1153 / 100000 := by
    have hr : ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 33) / (3 : ℝ) ^ 41 - 1 < 1153 / 100000 := by norm_num
    have hl := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32 * (2 : ℝ) ^ 33) (by positivity : (0 : ℝ) < (3 : ℝ) ^ 41))
    rw [Real.log_div (by positivity) (by positivity), ← h2_split, ← h3_eq] at hl; linarith
  have hmul1 : (65 * (Real.log 2 / Real.log 3) - 41) * Real.log 3 = 65 * Real.log 2 - 41 * Real.log 3 := by field_simp [hl3.ne']
  rw [show (24 + 41 : ℕ) = 65 by decide, Nat.cast_ofNat, abs_of_pos h65_pos]; nlinarith [mul_lt_mul_of_pos_left hlog3_gt h65_pos]

private lemma vta_hF_log : Real.log (2176782336 : ℝ) / ((64 : ℝ) * Real.log 2) < 1551 / 3200 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 100 * (3 : ℝ) ^ 100 < (2 : ℝ) ^ 159 * (2 : ℝ) ^ 158)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hl
  have hF_fac : (2176782336 : ℝ) = (2 : ℝ) ^ 12 * (3 : ℝ) ^ 12 := by norm_num
  rw [hF_fac, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) hl2)]
  push_cast at hl ⊢; linarith

private lemma vta_shortcutOnes_le_length (w : List Bool) : shortcutOnes w ≤ w.length := by
  induction w with | nil => simp [shortcutOnes] | cons b ws ih => cases b <;> simp [shortcutOnes] <;> omega

private lemma vta_finOnesPrefix_parityVec : ∀ (t k₀ y₀ : ℕ), t ≤ k₀ →
    finOnesPrefix t (fun i : Fin k₀ => (parityVec k₀ y₀).getD i.1 false) = shortcutOnes (parityVec t y₀)
  | 0, _, _, _ => by simp [finOnesPrefix, parityVec, shortcutOnes]
  | _ + 1, 0, _, ht => by omega
  | t + 1, k + 1, y₀, ht => by
      rw [finOnesPrefix_succ_tail]
      have htail : (fun i : Fin k => (parityVec (k + 1) y₀).getD i.succ.1 false) =
          (fun i : Fin k => (parityVec k (shortcutStep y₀)).getD i.1 false) := by funext i; simp [parityVec]
      have h0 : (parityVec (k + 1) y₀).getD ((0 : Fin (k + 1)) : ℕ) false = (y₀ % 2 == 1) := by simp [parityVec]
      rw [htail, h0, vta_finOnesPrefix_parityVec t k (shortcutStep y₀) (Nat.le_of_succ_le_succ ht)]
      by_cases hy : y₀ % 2 = 1 <;> simp [parityVec, shortcutOnes, hy]

private lemma vta_parityVec_eq_of_getD {k₀ x y : ℕ}
    (heq : (fun i : Fin k₀ => (parityVec k₀ x).getD i.1 false) =
           (fun i : Fin k₀ => (parityVec k₀ y).getD i.1 false)) : parityVec k₀ x = parityVec k₀ y := by
  refine List.ext_getElem (by rw [parityVec_length, parityVec_length]) fun i hi1 hi2 => ?_
  have hi : i < k₀ := by simpa [parityVec_length] using hi1
  have hg1 : (parityVec k₀ x).getD i false = (parityVec k₀ x)[i] := by simp [List.getElem?_eq_getElem hi1]
  have hg2 : (parityVec k₀ y).getD i false = (parityVec k₀ y)[i] := by simp [List.getElem?_eq_getElem hi2]
  have hpt := congrFun heq ⟨i, hi⟩; rwa [← hg1, ← hg2]

private lemma vta_shortcut_local_k0_inj {S x_min k₀ : ℕ} (_hS : 1 ≤ S)
    (hcyc : iterShortcut S x_min = x_min) (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min)
    (hmin : ∀ t : ℕ, x_min ≤ iterShortcut t x_min) (hk0_ub : 43 * x_min < 10 * 2 ^ k₀)
    {t₁ t₂ : ℕ} (ht1 : t₁ < S) (ht2 : t₂ < S) (hl1 : 10 * iterShortcut t₁ x_min ≤ 53 * x_min)
    (hl2 : 10 * iterShortcut t₂ x_min ≤ 53 * x_min)
    (hw : parityVec k₀ (iterShortcut t₁ x_min) = parityVec k₀ (iterShortcut t₂ x_min)) : t₁ = t₂ := by
  let y₁ := iterShortcut t₁ x_min; let y₂ := iterShortcut t₂ x_min
  have hy1_lo := hmin t₁; have hy2_lo := hmin t₂
  have h1 := parityVec_shortcut_diophantine k₀ y₁; have h2 := parityVec_shortcut_diophantine k₀ y₂
  rw [← hw] at h2
  have hdvd : (2 : ℤ) ^ k₀ ∣ ((y₂ : ℤ) - y₁) :=
    ((by decide : Nat.Coprime 2 3).pow k₀ _ |>.isCoprime).dvd_of_dvd_mul_left
      ⟨(iterShortcut k₀ y₂ : ℤ) - iterShortcut k₀ y₁, by
        have h1z : (2 : ℤ) ^ k₀ * (iterShortcut k₀ y₁ : ℤ) = (3 : ℤ) ^ shortcutOnes (parityVec k₀ y₁) * (y₁ : ℤ) + (shortcutWordDrift (parityVec k₀ y₁) : ℤ) := by exact_mod_cast h1
        have h2z : (2 : ℤ) ^ k₀ * (iterShortcut k₀ y₂ : ℤ) = (3 : ℤ) ^ shortcutOnes (parityVec k₀ y₁) * (y₂ : ℤ) + (shortcutWordDrift (parityVec k₀ y₁) : ℤ) := by exact_mod_cast h2
        calc (3 : ℤ) ^ shortcutOnes (parityVec k₀ y₁) * ((y₂ : ℤ) - (y₁ : ℤ))
            = ((3 : ℤ) ^ shortcutOnes (parityVec k₀ y₁) * (y₂ : ℤ) + (shortcutWordDrift (parityVec k₀ y₁) : ℤ)) - ((3 : ℤ) ^ shortcutOnes (parityVec k₀ y₁) * (y₁ : ℤ) + (shortcutWordDrift (parityVec k₀ y₁) : ℤ)) := by ring
          _ = (2 : ℤ) ^ k₀ * ((iterShortcut k₀ y₂ : ℤ) - (iterShortcut k₀ y₁ : ℤ)) := by rw [← h2z, ← h1z]; ring⟩
  have hy_eq : y₁ = y₂ := by
    obtain ⟨q, hq⟩ := hdvd
    have habs10 : |10 * ((y₂ : ℤ) - y₁)| ≤ 43 * (x_min : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    rw [abs_mul, show |(10 : ℤ)| = 10 by decide] at habs10
    have habs : |((y₂ : ℤ) - y₁)| < (2 : ℤ) ^ k₀ := by have : (43 : ℤ) * x_min < 10 * (2 : ℤ) ^ k₀ := (by exact_mod_cast hk0_ub); linarith
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq; omega
    · have : (2 : ℤ) ^ k₀ ≤ |((y₂ : ℤ) - y₁)| := by rw [hq, abs_mul, abs_of_pos (by positivity)]; exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0)
      linarith
  have hstep : ∀ a b : ℕ, a < b → b < S → iterShortcut a x_min = iterShortcut b x_min → False := fun a b hab hbS heqab => by
    have heq : iterShortcut (b - a) (iterShortcut a x_min) = iterShortcut a x_min := by rw [← iterShortcut_add, show a + (b - a) = b by omega]; exact heqab.symm
    have h1' : iterShortcut (S - a) (iterShortcut a x_min) = x_min := by rw [← iterShortcut_add, show a + (S - a) = S by omega, hcyc]
    exact hprim (b - a) (by omega) (by omega) (by calc
      iterShortcut (b - a) x_min = iterShortcut (b - a) (iterShortcut (S - a) (iterShortcut a x_min)) := by rw [h1']
      _ = iterShortcut (S - a) (iterShortcut (b - a) (iterShortcut a x_min)) := by rw [← iterShortcut_add, show (S - a) + (b - a) = (b - a) + (S - a) by omega, iterShortcut_add]
      _ = x_min := by rw [heq, h1'])
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt <;> [exact hstep t₁ t₂ hlt ht2 hy_eq; exact hstep t₂ t₁ hlt ht1 hy_eq.symm]

private lemma vta_inFixedStrip_of_local_tube {x_min y₀ k₀ : ℕ} {η : ℝ} (hx3 : 3 ≤ x_min) (hη : 0 < η)
    (horb : ∀ j ≤ k₀, x_min ≤ iterShortcut j y₀ ∧ (iterShortcut j y₀ : ℝ) ≤ (53 / 10 : ℝ) * (x_min : ℝ))
    (hk_gap : (k₀ : ℝ) / (3 * (x_min : ℝ)) < η) :
    let a_y := -Real.log ((y₀ : ℝ) / (x_min : ℝ)) / Real.log 3;
    -(Real.log (53 / 10 : ℝ) / Real.log 3) ≤ a_y ∧ a_y ≤ 0 ∧
    inFixedStrip (Real.log 2 / Real.log 3) (a_y - η) (Real.log (53 / 10 : ℝ) / Real.log 3 + 2 * η) k₀
      (fun i : Fin k₀ => (parityVec k₀ y₀).getD i.1 false) := by
  intro a_y
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast (by omega : 0 < x_min)
  have hy0_lo : x_min ≤ y₀ := (horb 0 (Nat.zero_le _)).1; have hy0_hi := (horb 0 (Nat.zero_le _)).2
  have hy0_pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : 0 < y₀)
  have h1_ratio : (1 : ℝ) ≤ (y₀ : ℝ) / (x_min : ℝ) := (one_le_div hx_pos).mpr (by exact_mod_cast hy0_lo)
  have hratio_ub : (y₀ : ℝ) / (x_min : ℝ) ≤ 53 / 10 := (div_le_iff₀ hx_pos).mpr hy0_hi
  have ha_lo : -(Real.log (53 / 10 : ℝ) / Real.log 3) ≤ a_y := by
    dsimp [a_y]; rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (by positivity) hratio_ub)) hl3.le
  have ha_hi : a_y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg h1_ratio)) hl3.le
  refine ⟨ha_lo, ha_hi, fun t ht => ?_⟩
  rw [vta_finOnesPrefix_parityVec t k₀ y₀ ht]
  have hprod_raw := pow_two_iterShortcut_le_prod x_min (by omega) t y₀ fun j hj => (horb j (hj.le.trans ht)).1
  have hA_le_t : (shortcutOnes (parityVec t y₀) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (by simpa [parityVec_length] using vta_shortcutOnes_le_length (parityVec t y₀) : shortcutOnes (parityVec t y₀) ≤ t)
  have hexp_pow : (1 + 1 / (3 * (x_min : ℝ))) ^ shortcutOnes (parityVec t y₀) ≤ Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) := calc
    (1 + 1 / (3 * (x_min : ℝ))) ^ shortcutOnes (parityVec t y₀)
        ≤ (Real.exp (1 / (3 * (x_min : ℝ)))) ^ shortcutOnes (parityVec t y₀) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (3 * (x_min : ℝ)))]) _
    _ = Real.exp ((shortcutOnes (parityVec t y₀) : ℝ) / (3 * (x_min : ℝ))) := by rw [← Real.exp_nat_mul, mul_one_div]
    _ ≤ Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hA_le_t (by positivity))
  have hprod : (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) ≤ (3 : ℝ) ^ shortcutOnes (parityVec t y₀) *
      Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) * (y₀ : ℝ) :=
    hprod_raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_pow (by positivity)) hy0_pos.le)
  have hdioph_lo : (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * (y₀ : ℝ) ≤ (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) := by
    exact_mod_cast (parityVec_shortcut_diophantine t y₀) ▸ Nat.le_add_right _ (shortcutWordDrift (parityVec t y₀))
  have hlower_3 : (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * ((y₀ : ℝ) / (x_min : ℝ)) ≤ (2 : ℝ) ^ t * (53 / 10 : ℝ) := by
    have hm1 := hdioph_lo.trans (mul_le_mul_of_nonneg_left (horb t ht).2 (by positivity))
    rw [← mul_div_assoc]; exact (div_le_iff₀ hx_pos).mpr (by linarith)
  have hupper_2 : (2 : ℝ) ^ t * (x_min : ℝ) ≤ (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * Real.exp η * (y₀ : ℝ) := by
    have hexp_le : Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) ≤ Real.exp η :=
      Real.exp_le_exp.mpr ((div_le_div_of_nonneg_right (by exact_mod_cast ht) (by positivity)).trans hk_gap.le)
    have hyt_lo : (x_min : ℝ) ≤ (iterShortcut t y₀ : ℝ) := by exact_mod_cast (horb t ht).1
    calc (2 : ℝ) ^ t * (x_min : ℝ) ≤ (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) := mul_le_mul_of_nonneg_left hyt_lo (by positivity)
      _ ≤ (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) * (y₀ : ℝ) := hprod
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hy0_pos.le
  have hl_lo := Real.log_le_log (by positivity) hlower_3
  rw [Real.log_mul (by positivity) (div_pos hy0_pos hx_pos).ne', Real.log_pow, Real.log_mul (by positivity) (by norm_num), Real.log_pow] at hl_lo
  have hl_hi := Real.log_le_log (by positivity) hupper_2
  rw [Real.log_mul (by positivity) hx_pos.ne', Real.log_pow, Real.log_mul (by positivity) hy0_pos.ne',
    Real.log_mul (by positivity) (Real.exp_pos η).ne', Real.log_pow, Real.log_exp] at hl_hi
  have hlog3_gt1 : (1 : ℝ) ≤ Real.log 3 := by simpa using Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
  have hl_div : Real.log ((y₀ : ℝ) / (x_min : ℝ)) = Real.log (y₀ : ℝ) - Real.log (x_min : ℝ) := Real.log_div hy0_pos.ne' hx_pos.ne'
  constructor
  · have hdiv : ((t : ℝ) * Real.log 2 - Real.log ((y₀ : ℝ) / (x_min : ℝ)) - η * Real.log 3) / Real.log 3 ≤ (shortcutOnes (parityVec t y₀) : ℝ) :=
      (div_le_iff₀ hl3).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog3_gt1 hη.le])
    have hid : ((t : ℝ) * Real.log 2 - Real.log ((y₀ : ℝ) / (x_min : ℝ)) - η * Real.log 3) / Real.log 3 = a_y - η + (t : ℝ) * (Real.log 2 / Real.log 3) := by
      dsimp [a_y]; field_simp [hl3.ne']; ring
    linarith
  · have hdiv : (shortcutOnes (parityVec t y₀) : ℝ) ≤ ((t : ℝ) * Real.log 2 + Real.log (53 / 10 : ℝ) - Real.log ((y₀ : ℝ) / (x_min : ℝ))) / Real.log 3 :=
      (le_div_iff₀ hl3).mpr (by linarith)
    have hid : ((t : ℝ) * Real.log 2 + Real.log (53 / 10 : ℝ) - Real.log ((y₀ : ℝ) / (x_min : ℝ))) / Real.log 3 = (a_y - η) + (Real.log (53 / 10 : ℝ) / Real.log 3 + 2 * η) + (t : ℝ) * (Real.log 2 / Real.log 3) - η := by
      dsimp [a_y]; field_simp [hl3.ne']; ring
    linarith

private lemma vta_near_exits_card_le {S x_min k₀ : ℕ} (hS : 1 ≤ S) (hcyc : iterShortcut S x_min = x_min) :
    let I_low := (Finset.range S).filter (fun t => 10 * iterShortcut t x_min ≤ 53 * x_min)
    let E_exit := (Finset.range S).filter (fun t =>
      10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
    let I_deep := I_low.filter (fun t => ∀ j ≤ k₀, 10 * iterShortcut (t + j) x_min ≤ 53 * x_min)
    (I_low \ I_deep).card ≤ E_exit.card * (k₀ + 128) := by
  intro I_low E_exit I_deep
  let I_near : Finset ℕ := I_low \ I_deep
  have hex_j : ∀ t ∈ I_near, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k₀ ∧ (t + j - 1) % S ∈ E_exit := by
    intro t ht
    have ht_mem := Finset.mem_sdiff.mp ht; have hlo0 := (Finset.mem_filter.mp ht_mem.1).2
    have hbad : ∃ j ≤ k₀, 53 * x_min < 10 * iterShortcut (t + j) x_min := by
      by_contra hnone; push Not at hnone; exact ht_mem.2 (Finset.mem_filter.mpr ⟨ht_mem.1, hnone⟩)
    let j := Nat.find hbad; have hj_spec := Nat.find_spec hbad
    have hj1 : 1 ≤ j := by
      by_contra hj0; have hjz : j = 0 := (by omega)
      have hj2 := hj_spec.2; change 53 * x_min < 10 * iterShortcut (t + j) x_min at hj2; rw [hjz, add_zero] at hj2; omega
    have hj_prev : ∀ i < j, 10 * iterShortcut (t + i) x_min ≤ 53 * x_min := fun i hi => by
      by_contra hgt_i; exact Nat.find_min hbad hi ⟨by omega, by omega⟩
    have he_mem : (t + j - 1) % S ∈ E_exit := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hS), ?_, ?_⟩
      · rw [← iterShortcut_periodic_mod hcyc (t + j - 1)]
        simpa [show t + (j - 1) = t + j - 1 by omega] using hj_prev (j - 1) (by omega)
      · have hmod_next : ((t + j - 1) % S + 1) % S = (t + j) % S := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t + j - 1 + 1 = t + j by omega]
        rw [hmod_next, ← iterShortcut_periodic_mod hcyc (t + j)]; exact hj_spec.2
    exact ⟨j, hj1, hj_spec.1, he_mem⟩
  let phi : ℕ → ℕ × ℕ := fun t => if h : t ∈ I_near then let j := (hex_j t h).choose; ((t + j - 1) % S, j - 1) else (0, 0)
  have hmaps : Set.MapsTo phi (I_near : Set ℕ) ((E_exit ×ˢ Finset.range k₀ : Finset (ℕ × ℕ)) : Set _) := fun t ht => by
    have ht' := Finset.mem_coe.mp ht; simp only [phi, ht', ↓reduceDIte]
    rcases (hex_j t ht').choose_spec with ⟨hj1, hj_k0, he_mem⟩
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨he_mem, Finset.mem_range.mpr (by omega)⟩)
  have hinj : Set.InjOn phi (I_near : Set ℕ) := fun t₁ ht1 t₂ ht2 heq => by
    have ht1' := Finset.mem_coe.mp ht1; have ht2' := Finset.mem_coe.mp ht2; simp only [phi, ht1', ht2', ↓reduceDIte] at heq
    have ht1_lt : t₁ < S := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht1').1).1
    have ht2_lt : t₂ < S := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht2').1).1
    set j₁ := (hex_j t₁ ht1').choose; set j₂ := (hex_j t₂ ht2').choose
    have hj1 := (hex_j t₁ ht1').choose_spec.1; have hj2 := (hex_j t₂ ht2').choose_spec.1; have hj_eq : j₁ - 1 = j₂ - 1 := congrArg Prod.snd heq
    have hmod1 : (t₁ + (j₁ - 1)) % S = (t₂ + (j₁ - 1)) % S := by
      have he_mod : (t₁ + j₁ - 1) % S = (t₂ + j₂ - 1) % S := congrArg Prod.fst heq
      rwa [show t₁ + (j₁ - 1) = t₁ + j₁ - 1 by omega, show t₂ + (j₁ - 1) = t₂ + j₂ - 1 by omega]
    have hdvdS : (S : ℤ) ∣ ((t₁ : ℤ) - t₂) := by
      apply Int.dvd_of_emod_eq_zero
      have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hmod1 : (((t₁ + (j₁ - 1) : ℕ) : ℤ) % S) = (((t₂ + (j₁ - 1) : ℕ) : ℤ) % S))
      push_cast at hsub; simpa [show (t₁ : ℤ) + (j₁ - 1) - ((t₂ : ℤ) + (j₁ - 1)) = (t₁ : ℤ) - t₂ by ring] using hsub
    obtain ⟨q, hq⟩ := hdvdS
    have hq0 : q = 0 := by
      by_contra hqn
      have h1 : (S : ℤ) ≤ |((t₁ : ℤ) - t₂)| := by rw [hq, abs_mul, abs_of_pos (by exact_mod_cast hS)]; exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hqn)
      have h2 : |((t₁ : ℤ) - t₂)| < (S : ℤ) := by rw [abs_lt]; constructor <;> omega
      linarith
    rw [hq0, mul_zero] at hq; omega
  have hcard := Finset.card_le_card_of_injOn phi hmaps hinj
  rw [Finset.card_product, Finset.card_range] at hcard; exact hcard.trans (Nat.mul_le_mul_left _ (by omega))

private lemma vta_deep_tube_card_le {x_min k₀ N_buck F : ℕ} {ε_s W_0 W_strip η : ℝ}
    (hx3 : 3 ≤ x_min) (hεs : 0 < ε_s) (hη : 0 < η) (hW0 : W_0 = Real.log (53 / 10 : ℝ) / Real.log 3)
    (hWs : W_strip = W_0 + 2 * η + ε_s) (hW_nn : 0 ≤ W_strip)
    (hfit : ((24 + 41 : ℕ) : ℝ) * W_strip + (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 100 + 1)
    (hNb : N_buck = Nat.floor ((W_0 + η) / ε_s) + 1) (hF_cert : (iterTubeTree 100 24 41 64 (initTubeTree 100)).foldMax ≤ F)
    (hmin_all : ∀ t : ℕ, x_min ≤ iterShortcut t x_min) (hk_gap : (k₀ : ℝ) / (3 * (x_min : ℝ)) < η)
    {I_deep : Finset ℕ} (hI_sub : ∀ t ∈ I_deep, ∀ j ≤ k₀, 10 * iterShortcut (t + j) x_min ≤ 53 * x_min)
    (hinj_word : Set.InjOn (fun t => parityVec k₀ (iterShortcut t x_min)) (I_deep : Set ℕ)) :
    (I_deep.card : ℝ) ≤ (N_buck : ℝ) * (2 : ℝ) ^ (64 : ℕ) * (F : ℝ) ^ (k₀ / 64) := by
  let toFun : List Bool → Fin k₀ → Bool := fun l i => l.getD i.1 false
  let Img := I_deep.image (fun t => parityVec k₀ (iterShortcut t x_min))
  let U : Finset (Fin k₀ → Bool) := (Finset.range N_buck).biUnion fun j =>
    Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip k₀)
  have hinj_toFun : Set.InjOn toFun (Img : Set (List Bool)) := fun _ hl1 _ hl2 heq => by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hl1) with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hl2) with ⟨_, _, rfl⟩
    exact vta_parityVec_eq_of_getD heq
  have hmaps_U : Set.MapsTo toFun (Img : Set (List Bool)) (U : Set (Fin k₀ → Bool)) := fun l hl => by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hl) with ⟨t, ht, rfl⟩
    have horb_t : ∀ j ≤ k₀, x_min ≤ iterShortcut j (iterShortcut t x_min) ∧ (iterShortcut j (iterShortcut t x_min) : ℝ) ≤ (53 / 10 : ℝ) * (x_min : ℝ) := fun j hj => by
      rw [← iterShortcut_add]
      have h10 : (10 : ℝ) * (iterShortcut (t + j) x_min : ℝ) ≤ 53 * (x_min : ℝ) := by exact_mod_cast hI_sub t ht j hj
      exact ⟨hmin_all _, by linarith⟩
    have hstrip := vta_inFixedStrip_of_local_tube hx3 hη horb_t hk_gap
    dsimp only at hstrip; rw [Finset.mem_coe, Finset.mem_biUnion]
    set a_y := -Real.log ((iterShortcut t x_min : ℝ) / (x_min : ℝ)) / Real.log 3
    set j := Nat.floor (-(a_y - η) / ε_s)
    have hneg_nn : 0 ≤ -(a_y - η) := by linarith [hstrip.2.1]
    have hj_lt : j < N_buck := by have := Nat.floor_mono (div_le_div_of_nonneg_right (by rw [hW0]; linarith [hstrip.1] : -(a_y - η) ≤ W_0 + η) hεs.le); omega
    refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs => ?_⟩⟩
    have hj_lo : (j : ℝ) * ε_s ≤ -(a_y - η) := (le_div_iff₀ hεs).mp (Nat.floor_le (div_nonneg hneg_nn hεs.le))
    have hj_hi : -(a_y - η) < ((j : ℝ) + 1) * ε_s := (div_lt_iff₀ hεs).mp (Nat.lt_floor_add_one _)
    have hsub := hstrip.2.2 s hs
    have hj_hi' : -(↑j + 1) * ε_s < a_y - η := by rw [neg_mul]; linarith
    have hj_lo' : a_y - η ≤ -(↑j + 1) * ε_s + ε_s := by rw [show -(↑j + 1 : ℝ) * ε_s + ε_s = -(↑j * ε_s) by ring]; linarith
    exact ⟨by linarith [hsub.1, hj_hi'], by rw [hWs, hW0]; linarith [hsub.2, hj_lo']⟩
  have hcard_le_U : I_deep.card ≤ U.card := by rw [(Finset.card_image_of_injOn hinj_word).symm]; exact Finset.card_le_card_of_injOn toFun hmaps_U hinj_toFun
  have hrow : ∀ j ∈ Finset.range N_buck, (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip k₀)).card ≤ 2 ^ 64 * F ^ (k₀ / 64) := fun _ _ =>
    (fixedStrip_tube_card_bound (by decide : 100 < 128) (by decide : 1 ≤ 64) _ W_strip hW_nn hfit).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_cert _))
  have hle : I_deep.card ≤ N_buck * (2 ^ 64 * F ^ (k₀ / 64)) := hcard_le_U.trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum hrow).trans (by simp)))
  exact (by exact_mod_cast hle : (I_deep.card : ℝ) ≤ ((N_buck * (2 ^ 64 * F ^ (k₀ / 64)) : ℕ) : ℝ)).trans_eq (by push_cast; ring)

private lemma vta_small_xmin_cap {x_min k₀ X_small : ℕ} {η : ℝ} (hx3 : 3 ≤ x_min) (hη : 0 < η)
    (hk0_le : 2 ^ k₀ ≤ 44 * x_min) (hk_ge : η * (3 * (x_min : ℝ)) ≤ (k₀ : ℝ))
    (hXs : ((6 / (η * Real.log 2)) * 2 + 44 / Real.log 2 + 2) ^ 2 + 12 ≤ (X_small : ℝ)) : (x_min : ℝ) ≤ (X_small : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast (by omega : 0 < x_min)
  have h2k_ub : (k₀ : ℝ) ≤ Real.log (44 * (x_min : ℝ)) / Real.log 2 := by
    have hl := Real.log_le_log (by positivity) (by exact_mod_cast hk0_le : (2 : ℝ) ^ k₀ ≤ 44 * (x_min : ℝ))
    rw [Real.log_pow] at hl; exact (le_div_iff₀ hl2).mpr hl
  have hlogx : Real.log (44 * (x_min : ℝ)) ≤ 2 * Real.sqrt (x_min : ℝ) + 44 := by
    have h1 := Real.log_mul (by norm_num : (44 : ℝ) ≠ 0) hx_pos.ne'
    have h44 : Real.log 44 ≤ 44 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hsqrt : Real.log (x_min : ℝ) ≤ 2 * Real.sqrt (x_min : ℝ) := by
      have hls := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)
      have h2 : Real.log (x_min : ℝ) = 2 * Real.log (Real.sqrt (x_min : ℝ)) := by rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]; ring
      linarith
    linarith
  have hcomb : 3 * η * Real.log 2 * (x_min : ℝ) ≤ 2 * Real.sqrt (x_min : ℝ) + 44 := by
    have hmul := mul_le_mul_of_nonneg_right (hk_ge.trans h2k_ub) hl2.le; rw [div_mul_cancel₀ _ hl2.ne'] at hmul; linarith
  have hx_nn : 0 ≤ (x_min : ℝ) := Nat.cast_nonneg x_min
  have hsqrt_le : Real.sqrt (x_min : ℝ) ≤ (6 / (η * Real.log 2)) * 2 + 44 / Real.log 2 + 2 := by
    have h1 : 3 * η * Real.log 2 * (Real.sqrt (x_min : ℝ)) ^ 2 ≤ 2 * Real.sqrt (x_min : ℝ) + 44 := by rw [Real.sq_sqrt hx_nn]; linarith
    by_contra hgt
    have hs_gt : (6 / (η * Real.log 2)) * 2 + 44 / Real.log 2 + 2 < Real.sqrt (x_min : ℝ) := by linarith
    have hs1 : 2 < Real.sqrt (x_min : ℝ) := by linarith [(by positivity : 0 ≤ (6 / (η * Real.log 2)) * 2 + 44 / Real.log 2)]
    have hc1 : 3 * η * Real.log 2 * ((6 / (η * Real.log 2)) * 2) = 36 := by field_simp [hη.ne', hl2.ne']; norm_num
    have hnn1 : 0 ≤ 3 * η * Real.log 2 * (44 / Real.log 2 + 2) := (by positivity)
    have hs_mul : (3 * η * Real.log 2) * Real.sqrt (x_min : ℝ) > 2 + 44 / 2 := by nlinarith [mul_lt_mul_of_pos_left hs_gt (by positivity : 0 < 3 * η * Real.log 2)]
    nlinarith [hs1, Real.sqrt_nonneg (x_min : ℝ)]
  calc (x_min : ℝ) = (Real.sqrt (x_min : ℝ)) ^ 2 := (Real.sq_sqrt hx_nn).symm
    _ ≤ ((6 / (η * Real.log 2)) * 2 + 44 / Real.log 2 + 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    _ ≤ (X_small : ℝ) := by linarith

private lemma vta_deep_card_bound {S x_min k₀ N_buck F X_small : ℕ} {ε C_κ ε_s W_0 W_strip η θ B_exp C_F C_main C_small C_exp : ℝ}
    (hS : 1 ≤ S) (hx3 : 3 ≤ x_min) (hCκ_pos : 0 < C_κ) (hεs : 0 < ε_s) (hη : 0 < η) (hW0 : W_0 = Real.log (53 / 10 : ℝ) / Real.log 3)
    (hWs : W_strip = W_0 + 2 * η + ε_s) (hW_nn : 0 ≤ W_strip)
    (hfit : ((24 + 41 : ℕ) : ℝ) * W_strip + (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 100 + 1)
    (hNb : N_buck = Nat.floor ((W_0 + η) / ε_s) + 1) (hF_eq : F = 2176782336) (hF_cert : (iterTubeTree 100 24 41 64 (initTubeTree 100)).foldMax ≤ F)
    (hθ_eq : θ = (2 + ε) * (Real.log (F : ℝ) / ((64 : ℝ) * Real.log 2))) (hθ_le : θ ≤ 9694 / 10000 + ε)
    (hB_eq : B_exp = 44 * (C_κ / 3)) (hCF_eq : C_F = (F : ℝ) * Real.exp (Real.log (F : ℝ) * Real.log B_exp / ((64 : ℝ) * Real.log 2)))
    (hCM_eq : C_main = (N_buck : ℝ) * (2 : ℝ) ^ (64 : ℕ) * C_F) (hXs : ((6 / (η * Real.log 2)) * 2 + 44 / Real.log 2 + 2) ^ 2 + 12 ≤ (X_small : ℝ))
    (hCS_eq : C_small = 44 * (X_small : ℝ)) (hCE_eq : C_exp = max C_main C_small + 1) (_hε_nn : 0 ≤ ε)
    (hcap_one : (x_min : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (1 + ε + 1)) (hk0_le_44x : 2 ^ k₀ ≤ 44 * x_min) (hmin_all : ∀ t : ℕ, x_min ≤ iterShortcut t x_min)
    {I_deep : Finset ℕ} (hI_sub : ∀ t ∈ I_deep, ∀ j ≤ k₀, 10 * iterShortcut (t + j) x_min ≤ 53 * x_min)
    (hinj_word : Set.InjOn (fun t => parityVec k₀ (iterShortcut t x_min)) (I_deep : Set ℕ)) :
    (I_deep.card : ℝ) ≤ C_exp * (S : ℝ) ^ (9694 / 10000 + ε) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num); have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := (by positivity); have hCF_nn : 0 ≤ C_F := by rw [hCF_eq]; positivity
  have hCM_nn : 0 ≤ C_main := by rw [hCM_eq]; positivity
  have hCE_pos : 0 < C_exp := by rw [hCE_eq]; positivity
  by_cases hk_gap : (k₀ : ℝ) / (3 * (x_min : ℝ)) < η
  · have hdeep_U := vta_deep_tube_card_le hx3 hεs hη hW0 hWs hW_nn hfit hNb hF_cert hmin_all hk_gap hI_sub hinj_word
    have hBexp_pos : 0 < B_exp := by rw [hB_eq]; positivity
    have h2k0_ub : (2 : ℝ) ^ k₀ ≤ B_exp * (S : ℝ) ^ (2 + ε) := by
      have h1 : (2 : ℝ) ^ k₀ ≤ 44 * (x_min : ℝ) := by exact_mod_cast hk0_le_44x
      have h2 : (x_min : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (2 + ε) := by simpa [show (1 + ε + 1 : ℝ) = 2 + ε by ring] using hcap_one
      rw [hB_eq]; linarith
    have hk0_log : (k₀ : ℝ) ≤ (Real.log B_exp + (2 + ε) * Real.log (S : ℝ)) / Real.log 2 := by
      have hl := Real.log_le_log (by positivity) h2k0_ub
      rw [Real.log_pow, Real.log_mul hBexp_pos.ne' (Real.rpow_pos_of_pos hS_pos _).ne', Real.log_rpow hS_pos] at hl; exact (le_div_iff₀ hl2).mpr hl
    have hkdiv_le : ((k₀ / 64 : ℕ) : ℝ) ≤ (Real.log B_exp + (2 + ε) * Real.log (S : ℝ)) / ((64 : ℝ) * Real.log 2) + 1 := by
      have h1 : ((k₀ / 64 : ℕ) : ℝ) ≤ (k₀ : ℝ) / 64 := (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self k₀ 64)
      have h2 := div_le_div_of_nonneg_right hk0_log (by norm_num : (0 : ℝ) ≤ 64); rw [div_div, mul_comm (Real.log 2) 64] at h2; linarith
    have hFk_le : (F : ℝ) ^ (k₀ / 64) ≤ C_F * (S : ℝ) ^ θ := by
      have hF_ge1 : (1 : ℝ) ≤ (F : ℝ) := by rw [hF_eq]; norm_num
      have hF_pos : (0 : ℝ) < (F : ℝ) := by linarith
      rw [← Real.rpow_natCast (F : ℝ) (k₀ / 64)]; refine (Real.rpow_le_rpow_of_exponent_le hF_ge1 hkdiv_le).trans_eq ?_
      rw [Real.rpow_add hF_pos, Real.rpow_one, Real.rpow_def_of_pos hF_pos, Real.rpow_def_of_pos hS_pos]
      have harg : Real.log (F : ℝ) * ((Real.log B_exp + (2 + ε) * Real.log (S : ℝ)) / ((64 : ℝ) * Real.log 2)) =
          Real.log (F : ℝ) * Real.log B_exp / ((64 : ℝ) * Real.log 2) + θ * Real.log (S : ℝ) := by rw [hθ_eq]; field_simp [hl2.ne']
      rw [harg, Real.exp_add, mul_comm θ (Real.log (S : ℝ))]
      calc (Real.exp (Real.log (F : ℝ) * Real.log B_exp / ((64 : ℝ) * Real.log 2)) * Real.exp (Real.log (S : ℝ) * θ)) * (F : ℝ)
          = ((F : ℝ) * Real.exp (Real.log (F : ℝ) * Real.log B_exp / ((64 : ℝ) * Real.log 2))) * Real.exp (Real.log (S : ℝ) * θ) := by ring
        _ = C_F * Real.exp (Real.log (S : ℝ) * θ) := by rw [← hCF_eq]
    calc (I_deep.card : ℝ) ≤ (N_buck : ℝ) * (2 : ℝ) ^ (64 : ℕ) * (F : ℝ) ^ (k₀ / 64) := hdeep_U
      _ ≤ (N_buck : ℝ) * (2 : ℝ) ^ (64 : ℕ) * (C_F * (S : ℝ) ^ θ) := mul_le_mul_of_nonneg_left hFk_le (by positivity)
      _ = C_main * (S : ℝ) ^ θ := by rw [hCM_eq]; ring
      _ ≤ C_main * (S : ℝ) ^ (9694 / 10000 + ε) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS_ge1 hθ_le) hCM_nn
      _ ≤ C_exp * (S : ℝ) ^ (9694 / 10000 + ε) := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by rw [hCE_eq]; linarith)) (by positivity)
  · have hx_cap := vta_small_xmin_cap hx3 hη hk0_le_44x ((le_div_iff₀ (by positivity)).mp (not_lt.mp hk_gap)) hXs
    have hcard_word : I_deep.card ≤ 2 ^ k₀ := by
      have hmaps : Set.MapsTo (fun t => (fun i : Fin k₀ => (parityVec k₀ (iterShortcut t x_min)).getD i.1 false)) (I_deep : Set ℕ) ((Finset.univ : Finset (Fin k₀ → Bool)) : Set _) := fun _ _ => Finset.mem_univ _
      have hinj_fin : Set.InjOn (fun t => (fun i : Fin k₀ => (parityVec k₀ (iterShortcut t x_min)).getD i.1 false)) (I_deep : Set ℕ) := fun t₁ ht1 t₂ ht2 heq => hinj_word ht1 ht2 (vta_parityVec_eq_of_getD heq)
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj_fin
    calc (I_deep.card : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast hcard_word
      _ ≤ 44 * (x_min : ℝ) := by exact_mod_cast hk0_le_44x
      _ ≤ C_small := by rw [hCS_eq]; linarith
      _ ≤ C_exp := (le_max_right _ _).trans (by rw [hCE_eq]; linarith)
      _ ≤ C_exp * (S : ℝ) ^ (9694 / 10000 + ε) := le_mul_of_one_le_right hCE_pos.le (Real.one_le_rpow hS_ge1 (by linarith))

/-- **Transform A3: Shortcut-Strip `[x_min, (53 / 10) * x_min]` Residence-Excursion Expulsion (`Track 53A-II`):** -/
theorem shortcut_low_tube_residence_excursion_expulsion
    (ε C_κ : ℝ) (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 32) (hmeas : HasTwoLogMeasure (1 + ε) C_κ) :
    ∃ C_exp : ℝ, 0 < C_exp ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        let k₀ := Nat.log 2 (11 * x_min) + 2
        let I_low := (Finset.range S).filter (fun t => 10 * iterShortcut t x_min ≤ 53 * x_min)
        let E_exit := (Finset.range S).filter (fun t =>
          10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
        (I_low.card : ℝ) ≤ (E_exit.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ) + C_exp * (S : ℝ) ^ (9694 / 10000 + ε) := by
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  have hcap := CollatzAnalytic.shortcut_cycle_kappa13_and_parametric_min_cap.1 (1 + ε) C_κ hmeas
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h65_err := vta_h65_err
  have hlog_53_10 : Real.log (53 / 10 : ℝ) / Real.log 3 < 76 / 50 := by
    have hl := Real.log_lt_log (by positivity) (by norm_num : (53 / 10 : ℝ) ^ 50 < (3 : ℝ) ^ 76)
    rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; exact (div_lt_div_iff₀ hl3 (by norm_num)).mpr (by linarith)
  let err_r : ℝ := (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)|
  let gap_W : ℝ := (101 : ℝ) - ((65 : ℝ) * (Real.log (53 / 10 : ℝ) / Real.log 3) + err_r)
  have hgap_pos : 0 < gap_W := by dsimp [gap_W, err_r]; linarith
  obtain ⟨ε_s, hεs_eq⟩ : ∃ x : ℝ, x = gap_W / (4 * 65) := ⟨_, rfl⟩; obtain ⟨η, hη_eq⟩ : ∃ x : ℝ, x = gap_W / (4 * 65) := ⟨_, rfl⟩
  have hεs_pos : 0 < ε_s := by rw [hεs_eq]; positivity
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  obtain ⟨W_0, hW0_eq⟩ : ∃ x : ℝ, x = Real.log (53 / 10 : ℝ) / Real.log 3 := ⟨_, rfl⟩; obtain ⟨W_strip, hWs_eq⟩ : ∃ x : ℝ, x = W_0 + 2 * η + ε_s := ⟨_, rfl⟩
  have hW_strip_nn : 0 ≤ W_strip := by have : 0 ≤ Real.log (53 / 10 : ℝ) := Real.log_nonneg (by norm_num); rw [hWs_eq, hW0_eq]; positivity
  have hfit : ((24 + 41 : ℕ) : ℝ) * W_strip + err_r < (100 + 1 : ℝ) := by
    have hmul : (65 : ℝ) * (2 * η + ε_s) = (3 / 4 : ℝ) * gap_W := by rw [hη_eq, hεs_eq]; ring
    rw [show (24 + 41 : ℕ) = 65 by decide, Nat.cast_ofNat, hWs_eq, hW0_eq]
    linarith [mul_add (65 : ℝ) (Real.log (53 / 10 : ℝ) / Real.log 3) (2 * η + ε_s)]
  obtain ⟨N_buck, hNb_eq⟩ : ∃ n : ℕ, n = Nat.floor ((W_0 + η) / ε_s) + 1 := ⟨_, rfl⟩; obtain ⟨F, hF_eq⟩ : ∃ n : ℕ, n = 2176782336 := ⟨_, rfl⟩
  have hF_cert : (iterTubeTree 100 24 41 64 (initTubeTree 100)).foldMax ≤ F := by rw [hF_eq]; exact le_of_eq tube_65_41_w100_r64_cert.1
  obtain ⟨θ, hθ_eq⟩ : ∃ x : ℝ, x = (2 + ε) * (Real.log (F : ℝ) / ((64 : ℝ) * Real.log 2)) := ⟨_, rfl⟩
  have hθ_le : θ ≤ 9694 / 10000 + ε := by
    have hF_R : (F : ℝ) = (2176782336 : ℝ) := by exact_mod_cast hF_eq
    have hF_log := vta_hF_log; rw [← hF_R] at hF_log
    have h1 : θ < (2 + ε) * (1551 / 3200 : ℝ) := by rw [hθ_eq]; exact mul_lt_mul_of_pos_left hF_log (by linarith)
    nlinarith
  obtain ⟨B_exp, hB_eq⟩ : ∃ x : ℝ, x = 44 * (C_κ / 3) := ⟨_, rfl⟩; obtain ⟨C_F, hCF_eq⟩ : ∃ x : ℝ, x = (F : ℝ) * Real.exp (Real.log (F : ℝ) * Real.log B_exp / ((64 : ℝ) * Real.log 2)) := ⟨_, rfl⟩
  obtain ⟨C_main, hCM_eq⟩ : ∃ x : ℝ, x = (N_buck : ℝ) * (2 : ℝ) ^ (64 : ℕ) * C_F := ⟨_, rfl⟩; obtain ⟨X_small, hXs⟩ := exists_nat_ge (((6 / (η * Real.log 2)) * 2 + 44 / Real.log 2 + 2) ^ 2 + 12)
  obtain ⟨C_small, hCS_eq⟩ : ∃ x : ℝ, x = 44 * (X_small : ℝ) := ⟨_, rfl⟩; obtain ⟨C_exp, hCE_eq⟩ : ∃ x : ℝ, x = max C_main C_small + 1 := ⟨_, rfl⟩
  have hCE_pos : 0 < C_exp := by
    have : 0 ≤ C_F := by rw [hCF_eq]; positivity
    have : 0 ≤ C_main := by rw [hCM_eq]; positivity
    have : 0 ≤ C_small := by rw [hCS_eq]; positivity
    rw [hCE_eq]; positivity
  refine ⟨C_exp, hCE_pos, fun S x_min hS hx3 hcyc hprim hmin_all => ?_⟩
  dsimp only; obtain ⟨k₀, hk₀_eq⟩ : ∃ k : ℕ, k = Nat.log 2 (11 * x_min) + 2 := ⟨_, rfl⟩; rw [← hk₀_eq]
  let I_low := (Finset.range S).filter (fun t => 10 * iterShortcut t x_min ≤ 53 * x_min)
  let E_exit := (Finset.range S).filter (fun t => 10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
  let I_deep := I_low.filter (fun t => ∀ j ≤ k₀, 10 * iterShortcut (t + j) x_min ≤ 53 * x_min)
  have hI_split : I_low.card = (I_low \ I_deep).card + I_deep.card := by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
  have hnear_le := vta_near_exits_card_le (x_min := x_min) (k₀ := k₀) hS hcyc
  have hk0_ub : 43 * x_min < 10 * 2 ^ k₀ := by have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (11 * x_min); have : 2 ^ k₀ = 2 * 2 ^ (Nat.log 2 (11 * x_min) + 1) := (by rw [hk₀_eq, pow_succ']); omega
  have hk0_le_44x : 2 ^ k₀ ≤ 44 * x_min := by have := Nat.pow_log_le_self 2 (by omega : 11 * x_min ≠ 0); have : 2 ^ k₀ = 4 * 2 ^ Nat.log 2 (11 * x_min) := (by rw [hk₀_eq, pow_add]; norm_num; ring); omega
  have hinj_word : Set.InjOn (fun t => parityVec k₀ (iterShortcut t x_min)) (I_deep : Set ℕ) := fun t₁ ht1 t₂ ht2 heq => by
    have hm1 := Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1; have hm2 := Finset.mem_filter.mp (Finset.mem_filter.mp ht2).1
    exact vta_shortcut_local_k0_inj hS hcyc hprim hmin_all hk0_ub (Finset.mem_range.mp hm1.1) (Finset.mem_range.mp hm2.1) hm1.2 hm2.2 heq
  have hdeep_le := vta_deep_card_bound hS hx3 hCκ_pos hεs_pos hη_pos hW0_eq hWs_eq hW_strip_nn hfit hNb_eq
    hF_eq hF_cert hθ_eq hθ_le hB_eq hCF_eq hCM_eq hXs hCS_eq hCE_eq hε0.le (hcap S x_min hS (by omega) hcyc hmin_all)
    hk0_le_44x hmin_all (fun t ht => (Finset.mem_filter.mp ht).2) hinj_word
  have h1 : (I_low.card : ℝ) = ((I_low \ I_deep).card : ℝ) + (I_deep.card : ℝ) := by exact_mod_cast hI_split
  have h2 : ((I_low \ I_deep).card : ℝ) ≤ (E_exit.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ) := by exact_mod_cast hnear_le
  linarith

/-- **`DE-0126` `2`-Step `(h_v = 1, d_v = 2)` Cascade Escape Against `A2 + A3` (`Track 53A-II`):** -/
theorem de0126_two_step_d2_cascade_escape : (53 / 10 : ℝ) < (8 / 3 : ℝ) ^ 2 := by norm_num

end CollatzAnalytic.ValleyTwoAdicSubgroupLockAndLowTubeExcursionCore

-- APAF Bioinformatics | ValleyTwoAdicSubgroupLockAndLowTubeExcursionCore.lean | Approved | 2026-12-14
