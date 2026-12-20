/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.PadicTwoLogParamBound
import CollatzAnalytic.TwoAdicLteAndMultDepBase
import CollatzAnalytic.TwoAdicLaurentZeroGridBase
import CollatzAnalytic.TwoAdicLaurentDetValuationBase

/-!
# Bugeaud-Laurent Height-Ratio `2`-Adic Two-Logarithm Theorem (`#606` Base A, `0` Axioms)

Upgrades `#605`'s `(\log e)^2` two-logarithm factor (`C_2log = 94,080,000`) to Bugeaud-Laurent's
height-ratio factor `(\log \max(e / H, 4))^2` with explicit constant `C_BL = 345,600` (a `272x`
reduction) via the elementary binomial bound `nat_choose_le_three_mul_max_pow`:
- `unconditional_bugeaud_laurent_two_adic_ratio_bound` (**Theorem 1**, `0` axioms):
  `v_2(|3^e * b - r|) ≤ C_BL * H * (Real.log (max (e / H) 4))^2`.
- `unconditional_bugeaud_laurent_run_pair_cap` (**Corollary 1B**, `0` axioms):
  `v_2(3^u * q + (2^r - 1)) ≤ C_BL * H * (Real.log (max (u / H) 4))^2`.
-/

namespace CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase

noncomputable section

open scoped BigOperators Classical
open Matrix
open CollatzAnalytic.PadicTwoLogUnconditional
open CollatzAnalytic.TwoAdicLteAndMultDepBase
open CollatzAnalytic.TwoAdicLaurentZeroGridBase
open CollatzAnalytic.TwoAdicLaurentDetValuationBase

/-- Explicit unconditional Bugeaud-Laurent height-ratio constant `3 * 8 * 100 * 12^2 = 345600`. -/
def C_BL : ℕ := 345600

/-! ## 1. Elementary Binomial & Real Leibniz Determinant Bounds -/

private lemma pow_two_padicValNat_dvd_bl (n : ℕ) : 2 ^ padicValNat 2 n ∣ n := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 n

private lemma padicValNat_two_odd_eq_zero_bl {n : ℕ} (hn : Odd n) : padicValNat 2 n = 0 := by
  by_contra hne
  have h1 : 1 ≤ padicValNat 2 n := Nat.pos_of_ne_zero hne
  have hdvd : 2 ∣ n := (by simpa using Nat.pow_dvd_pow 2 h1 : 2 ∣ 2 ^ padicValNat 2 n).trans
    (pow_two_padicValNat_dvd_bl n)
  rcases hn with ⟨k, rfl⟩; omega

/-- Elementary Stirling-free binomial bound `(x.choose k : ℝ) ≤ (3 * max (N / K) 1) ^ K`. -/
lemma nat_choose_le_three_mul_max_pow {x k N K : ℕ}
    (hx : x ≤ N) (hk : k ≤ K) (hK : 1 ≤ K) :
    ((x.choose k : ℕ) : ℝ) ≤ (3 * max ((N : ℝ) / (K : ℝ)) 1) ^ K := by
  have hmono : (x.choose k : ℝ) ≤ (N.choose k : ℝ) := by
    exact_mod_cast Nat.choose_le_choose k hx
  refine hmono.trans ?_
  by_cases hNK : N < K
  · have hsum : N.choose k ≤ 2 ^ N := by
      rw [← Nat.sum_range_choose N]
      by_cases hkN : k ≤ N
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      · rw [Nat.choose_eq_zero_of_lt (by omega : N < k)]; exact Nat.zero_le _
    have hpow2 : (N.choose k : ℝ) ≤ (2 : ℝ) ^ K :=
      (by exact_mod_cast hsum : (N.choose k : ℝ) ≤ (2 : ℝ) ^ N).trans
        (pow_le_pow_right₀ (by norm_num) hNK.le)
    exact hpow2.trans (pow_le_pow_left₀ (by norm_num)
      (by linarith [le_max_right ((N : ℝ) / (K : ℝ)) 1]) K)
  · push Not at hNK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set t : ℝ := (K : ℝ) / (N : ℝ)
    have ht_pos : 0 < t := div_pos hK_pos hN_pos
    have hterm : (N.choose k : ℝ) * t ^ k ≤ (1 + t) ^ N := by
      by_cases hkN : k ≤ N
      · have hbin : (1 + t) ^ N = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * t ^ j := by
          rw [add_comm, add_pow]
          refine Finset.sum_congr rfl fun j _ => ?_; simp [mul_comm]
        rw [hbin]
        exact Finset.single_le_sum (f := fun j => (N.choose j : ℝ) * t ^ j)
          (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN))
      · rw [Nat.choose_eq_zero_of_lt (by omega : N < k)]; simp only [Nat.cast_zero, zero_mul]
        positivity
    have hexp_bd : (1 + t) ^ N ≤ (3 : ℝ) ^ K := by
      have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have h2 : (1 + t) ^ N ≤ (Real.exp t) ^ N := pow_le_pow_left₀ (by positivity) h1 N
      have h3 : (Real.exp t) ^ N = (Real.exp 1) ^ K := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1
        dsimp only [t]; field_simp [hN_pos.ne']
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact h2.trans (h3.trans_le (pow_le_pow_left₀ (Real.exp_pos 1).le he3 K))
    have hdiv_ge1 : (1 : ℝ) ≤ (N : ℝ) / (K : ℝ) := (one_le_div hK_pos).mpr (by exact_mod_cast hNK)
    have hinv_t : t⁻¹ = (N : ℝ) / (K : ℝ) := by dsimp only [t]; exact inv_div _ _
    have hmul : (N.choose k : ℝ) ≤ (3 : ℝ) ^ K * ((N : ℝ) / (K : ℝ)) ^ k := by
      have htk_pos : 0 < t ^ k := by positivity
      have h1 : (N.choose k : ℝ) * t ^ k ≤ (3 : ℝ) ^ K := hterm.trans hexp_bd
      have h2 : (N.choose k : ℝ) ≤ (3 : ℝ) ^ K * (t ^ k)⁻¹ := by
        have := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr htk_pos).le
        simpa [mul_assoc, mul_inv_cancel₀ htk_pos.ne'] using this
      rwa [← inv_pow, hinv_t] at h2
    calc (N.choose k : ℝ)
        ≤ (3 : ℝ) ^ K * ((N : ℝ) / (K : ℝ)) ^ k := hmul
      _ ≤ (3 : ℝ) ^ K * ((N : ℝ) / (K : ℝ)) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hdiv_ge1 hk) (by positivity)
      _ = (3 * ((N : ℝ) / (K : ℝ))) ^ K := (mul_pow 3 _ K).symm
      _ = (3 * max ((N : ℝ) / (K : ℝ)) 1) ^ K := by rw [max_eq_left hdiv_ge1]

lemma abs_det_le_factorial_mul_pow_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    {B : ℝ} (_hB : 0 ≤ B) (hM : ∀ i j, ((M i j).natAbs : ℝ) ≤ B) :
    (M.det.natAbs : ℝ) ≤ (n.factorial : ℝ) * B ^ n := by
  have hcast : (M.det.natAbs : ℝ) = |(M.det : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hcast, Matrix.det_apply]
  simp only [Units.smul_def, zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_prod]
  calc |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (M (σ i) i : ℝ)|
      ≤ ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (M (σ i) i : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, |(M (σ i) i : ℝ)| := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [abs_mul, Finset.abs_prod]
        have hs : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        calc ∏ i : Fin n, |(M (σ i) i : ℝ)|
            ≤ ∏ _i : Fin n, B := by
                gcongr with i _
                have := hM (σ i) i
                rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          _ = B ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (n.factorial : ℝ) * B ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Real-valued Leibniz upper bound using `nat_choose_le_three_mul_max_pow`. -/
lemma twoAdicLaurentMatrix_arch_upper_real {e K R L₁ L₂ H : ℕ} {b r : ℤ}
    (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hb_lt : b.natAbs < 2 ^ H) (hr_lt : r.natAbs < 2 ^ H)
    (rows : Fin (K * R) → ℕ × ℕ)
    (hrows : ∀ idx, (rows idx).1 ≤ L₁ ∧ (rows idx).2 ≤ L₂) :
    ((twoAdicLaurentMatrix e b r K R rows).det.natAbs : ℝ) ≤
      ((K * R).factorial : ℝ) *
        ((3 * max (((L₁ + L₂ * e : ℕ) : ℝ) / (K : ℝ)) 1) ^ K *
          (9 : ℝ) ^ (L₁ * (R - 1)) * ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))) ^ (K * R) := by
  refine abs_det_le_factorial_mul_pow_real _ (by positivity) fun idx col => ?_
  dsimp only [twoAdicLaurentMatrix, Matrix.of_apply]
  have ⟨hi, hj⟩ := hrows idx
  have hs_lt : col.val % R < R := Nat.mod_lt col.val (by omega)
  have hk_le : col.val / R ≤ K :=
    (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))).le
  have hx_le : (rows idx).1 + (rows idx).2 * e ≤ L₁ + L₂ * e := by nlinarith
  have hc_le : (((rows idx).1 + (rows idx).2 * e).choose (col.val / R) : ℝ) ≤
      (3 * max (((L₁ + L₂ * e : ℕ) : ℝ) / (K : ℝ)) 1) ^ K :=
    nat_choose_le_three_mul_max_pow hx_le hk_le hK
  have h9_le : (9 : ℝ) ^ ((rows idx).1 * (col.val % R)) ≤ (9 : ℝ) ^ (L₁ * (R - 1)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hi (by omega))
  have hbr_le : ((r.natAbs ^ 2) ^ ((rows idx).2 * (col.val % R)) *
        (b.natAbs ^ 2) ^ ((rows idx).2 * (R - 1 - col.val % R)) : ℝ) ≤
      ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)) := by
    have hsq_r : (r.natAbs : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * H) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hr_lt.le) 2
    have hsq_b : (b.natAbs : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * H) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb_lt.le) 2
    calc ((r.natAbs : ℝ) ^ 2) ^ ((rows idx).2 * (col.val % R)) *
            ((b.natAbs : ℝ) ^ 2) ^ ((rows idx).2 * (R - 1 - col.val % R))
        ≤ ((2 : ℝ) ^ (2 * H)) ^ ((rows idx).2 * (col.val % R)) *
            ((2 : ℝ) ^ (2 * H)) ^ ((rows idx).2 * (R - 1 - col.val % R)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hsq_r _)
            (pow_le_pow_left₀ (by positivity) hsq_b _) (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (2 * H)) ^ ((rows idx).2 * (R - 1)) := by
          rw [← pow_add]; congr 1; rw [← mul_add]; congr 1; omega
      _ ≤ ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)) :=
          pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.mul_le_mul_right _ hj)
  have hna : (((((rows idx).1 + (rows idx).2 * e).choose (col.val / R) : ℤ) *
        (9 : ℤ) ^ ((rows idx).1 * (col.val % R)) *
        (r ^ 2) ^ ((rows idx).2 * (col.val % R)) *
        (b ^ 2) ^ ((rows idx).2 * (R - 1 - col.val % R))).natAbs : ℝ) =
      (((rows idx).1 + (rows idx).2 * e).choose (col.val / R) : ℝ) *
        (9 : ℝ) ^ ((rows idx).1 * (col.val % R)) *
        (((r.natAbs : ℝ) ^ 2) ^ ((rows idx).2 * (col.val % R)) *
          ((b.natAbs : ℝ) ^ 2) ^ ((rows idx).2 * (R - 1 - col.val % R))) := by
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; push_cast; ring
  rw [hna]
  exact mul_le_mul (mul_le_mul hc_le h9_le (by positivity) (by positivity)) hbr_le
    (by positivity) (by positivity)

/-! ## 2. Parameter Inequalities for `L₂ = 100 R`, `L₁ = H L₂`, `K = 8 H L₂`, `R ≥ 16` -/

private lemma log_four_gt_one_bl : (1 : ℝ) < Real.log 4 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast; linarith [Real.log_two_gt_d9]

private lemma log_X_ge_log_four {e H : ℕ} :
    Real.log 4 ≤ Real.log (max ((e : ℝ) / (H : ℝ)) 4) :=
  Real.log_le_log (by norm_num) (le_max_right _ _)

private lemma R_param_upper_bl {e H : ℕ} :
    let X : ℝ := max ((e : ℝ) / (H : ℝ)) 4
    let R : ℕ := max 16 (Nat.ceil (3 * Real.log X / Real.log 2))
    (R : ℝ) ≤ 12 * Real.log X := by
  dsimp only
  set X : ℝ := max ((e : ℝ) / (H : ℝ)) 4
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hLX : 2 * Real.log 2 ≤ Real.log X := by rw [← h4]; exact log_X_ge_log_four
  have hLX1 : (1 : ℝ) < Real.log X := lt_of_lt_of_le log_four_gt_one_bl log_X_ge_log_four
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · push_cast; nlinarith
  · have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * Real.log X / Real.log 2)).le
    have hdiv : 3 * Real.log X / Real.log 2 ≤ 5 * Real.log X := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    linarith

private lemma padicValNat_two_small_e_bl {e H r : ℕ} {b : ℤ}
    (hb_lt : b.natAbs < 2 ^ H) (hr_lt : r < 2 ^ H) (hne : (3 : ℤ) ^ e * b ≠ (r : ℤ)) :
    padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs ≤ 2 * e + H + 1 := by
  have hd_pos : 0 < ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hd_lt : ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs < 2 ^ (2 * e + H + 1) := by
    have h3 : 3 ^ e ≤ 2 ^ (2 * e) :=
      (Nat.pow_le_pow_left (by decide : 3 ≤ 4) e).trans_eq
        (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul])
    have h1 : ((3 : ℤ) ^ e * b).natAbs < 2 ^ (2 * e + H) := by
      rw [Int.natAbs_mul, Int.natAbs_pow, show (3 : ℤ).natAbs = 3 by decide]
      calc 3 ^ e * b.natAbs ≤ 2 ^ (2 * e) * b.natAbs := Nat.mul_le_mul_right _ h3
        _ < 2 ^ (2 * e) * 2 ^ H := Nat.mul_lt_mul_of_pos_left hb_lt (by positivity)
        _ = 2 ^ (2 * e + H) := (pow_add 2 (2 * e) H).symm
    have h2 : (r : ℤ).natAbs < 2 ^ (2 * e + H) := by
      rw [Int.natAbs_natCast]
      exact lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have htri : ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs ≤
        ((3 : ℤ) ^ e * b).natAbs + (r : ℤ).natAbs := by
      simpa [sub_eq_add_neg] using Int.natAbs_add_le ((3 : ℤ) ^ e * b) (-(r : ℤ))
    have hpow : 2 ^ (2 * e + H + 1) = 2 ^ (2 * e + H) + 2 ^ (2 * e + H) := by rw [pow_succ]; ring
    omega
  have hle := Nat.le_of_dvd hd_pos (pow_two_padicValNat_dvd_bl _)
  by_contra hgt; push Not at hgt
  exact absurd (hle.trans' (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt.le)) (not_le_of_gt hd_lt)

private lemma rectZeroBound_param_lt_bl {H R : ℕ} (_hH : 1 ≤ H) (hR : 16 ≤ R) :
    let L₂ := 100 * R
    let L₁ := H * L₂
    let K := 8 * H * L₂
    rectZeroBound L₁ L₂ (K - 1) (R - 1) < (L₁ + 1) * (L₂ + 1) := by
  dsimp only
  set L₂ := 100 * R; set L₁ := H * L₂; set K := 8 * H * L₂; set M_g := (L₁ + 1) * (L₂ + 1)
  have hMg_ge : 100 * H * L₂ * R + L₁ + L₂ + 1 = M_g := by
    dsimp only [M_g, L₁, L₂]; ring
  have hL2_ge : 1600 ≤ L₂ := by dsimp only [L₂]; omega
  have hK_le : 10 * K ≤ M_g := by
    have h1 : 10 * K = 80 * H * L₂ := by dsimp only [K]; ring
    nlinarith
  have hR_le : 20 * R ≤ M_g := by dsimp only [L₂] at hMg_ge; omega
  have hsq_le : 8 * M_g * (K - 1) * (R - 1) ≤ (4 * M_g / 5) ^ 2 := by
    have h1 : 8 * M_g * (K - 1) * (R - 1) ≤ 8 * M_g * K * R :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
    have h2 : 8 * M_g * K * R = 64 * M_g * (H * L₂ * R) := by dsimp only [K]; ring
    have h3 : 100 * (H * L₂ * R) + L₂ ≤ M_g := by
      have : 100 * H * L₂ * R = 100 * (H * L₂ * R) := by ring
      omega
    have h4 : 25 * (8 * M_g * K * R) + 40 * M_g ≤ 16 * M_g ^ 2 := by
      have hsub : 16 * M_g * (100 * (H * L₂ * R) + L₂) ≤ 16 * M_g * M_g := Nat.mul_le_mul_left _ h3
      have heq1 : 16 * M_g * (100 * (H * L₂ * R) + L₂) = 25 * (8 * M_g * K * R) + 16 * L₂ * M_g := by
        rw [h2]; ring
      have heq2 : 16 * M_g * M_g = 16 * M_g ^ 2 := by rw [sq]; ring
      nlinarith only [hsub, heq1, heq2, hL2_ge]
    let q : ℕ := 4 * M_g / 5
    have hq_lo : 4 * M_g ≤ 5 * q + 4 := by dsimp only [q]; omega
    have hq_hi : 5 * q ≤ 4 * M_g := by dsimp only [q]; omega
    have hMg_big : 1000 ≤ M_g := by omega
    have h25 : 16 * M_g ^ 2 ≤ 25 * q ^ 2 + 40 * M_g := by nlinarith only [hq_lo, hq_hi, hMg_big]
    have hq_eq : 8 * M_g * K * R ≤ q ^ 2 := by nlinarith only [h4, h25]
    exact h1.trans hq_eq
  have hsqrt_le : Nat.sqrt (8 * M_g * (K - 1) * (R - 1)) ≤ 4 * M_g / 5 := by
    by_contra hgt; push Not at hgt
    have hs := Nat.le_sqrt.mp (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_eq_add_one] at hs
    rw [sq] at hsq_le
    have hprod_le := hs.trans hsq_le
    have hgt_p : 4 * M_g / 5 * (4 * M_g / 5) < (4 * M_g / 5 + 1) * (4 * M_g / 5 + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    exact absurd hprod_le (not_le_of_gt hgt_p)
  unfold rectZeroBound
  have hsq_assoc : 8 * (L₁ + 1) * (L₂ + 1) * (K - 1) * (R - 1) =
      8 * M_g * (K - 1) * (R - 1) := by dsimp only [M_g]; ring
  rw [hsq_assoc]
  have hsum_kr : K - 1 + 2 * (R - 1) < M_g / 5 := by omega
  omega

private lemma det_arch_lt_val_bound_bl {e H R : ℕ} {b r : ℤ}
    (hH : 1 ≤ H) (hR : 16 ≤ R)
    (hR_log : 3 * Real.log (max ((e : ℝ) / (H : ℝ)) 4) / Real.log 2 ≤ (R : ℝ))
    (hb_lt : b.natAbs < 2 ^ H) (hr_lt : r.natAbs < 2 ^ H)
    (rows : Fin (8 * H * (100 * R) * R) → ℕ × ℕ)
    (hrows : ∀ idx, (rows idx).1 ≤ H * (100 * R) ∧ (rows idx).2 ≤ 100 * R) :
    (twoAdicLaurentMatrix e b r (8 * H * (100 * R)) R rows).det.natAbs <
      2 ^ (3 * (8 * H * (100 * R) * (R - 1)) * (8 * H * (100 * R) * (R - 1) + 1) / 2) := by
  let L₂ := 100 * R; let L₁ := H * L₂; let K := 8 * H * L₂; let M_cnt := K * (R - 1)
  set X : ℝ := max ((e : ℝ) / (H : ℝ)) 4
  have harch := twoAdicLaurentMatrix_arch_upper_real (e := e) (K := K) (R := R) (L₁ := L₁) (L₂ := L₂)
    (H := H) (by dsimp only [K, L₂]; nlinarith) (by omega) hb_lt hr_lt rows hrows
  set detNat := (twoAdicLaurentMatrix e b r K R rows).det.natAbs
  by_contra hge; push Not at hge
  have hdet_pos : 0 < detNat := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hge
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hKR_pos : (0 : ℝ) < (K * R : ℝ) := by dsimp only [K, L₂]; positivity
  have hR_r : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hH_r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hL2_r : (L₂ : ℝ) = 100 * (R : ℝ) := by dsimp only [L₂]; push_cast; ring
  have hL1_r : (L₁ : ℝ) = (H : ℝ) * (L₂ : ℝ) := by dsimp only [L₁]; push_cast; ring
  have hK_r : (K : ℝ) = 8 * (H : ℝ) * (L₂ : ℝ) := by dsimp only [K]; push_cast; ring
  have hRm1_r : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ R)]; simp
  have hMc_r : (M_cnt : ℝ) = (K : ℝ) * ((R : ℝ) - 1) := by dsimp only [M_cnt]; push_cast; rw [hRm1_r]
  have h3max_le : 3 * max (((L₁ + L₂ * e : ℕ) : ℝ) / (K : ℝ)) 1 ≤ X := by
    have hX4 : (4 : ℝ) ≤ X := le_max_right _ _
    have heH : (e : ℝ) / (H : ℝ) ≤ X := le_max_left _ _
    have hfrac : ((L₁ + L₂ * e : ℕ) : ℝ) / (K : ℝ) ≤ X / 3 := by
      have hL2_pos : (0 : ℝ) < (L₂ : ℝ) := by positivity
      have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
      push_cast; rw [hL1_r, hK_r]
      have hsimp : ((H : ℝ) * (L₂ : ℝ) + (L₂ : ℝ) * (e : ℝ)) / (8 * (H : ℝ) * (L₂ : ℝ)) =
          (1 + (e : ℝ) / (H : ℝ)) / 8 := by field_simp [hH_pos.ne', hL2_pos.ne']
      rw [hsimp]; linarith
    exact (mul_le_mul_of_nonneg_left (max_le hfrac (by linarith : (1 : ℝ) ≤ X / 3)) (by norm_num)).trans_eq (by ring)
  have hfac_le : ((K * R).factorial : ℝ) ≤ ((K : ℝ) * (R : ℝ)) ^ (K * R) := by
    simpa [Nat.cast_mul] using
      (show ((K * R).factorial : ℝ) ≤ ((K * R : ℕ) : ℝ) ^ (K * R) by
        exact_mod_cast Nat.factorial_le_pow (K * R))
  have hrhs_log : Real.log (detNat : ℝ) ≤
      (K * R : ℝ) * (Real.log (K * R : ℝ) + (K : ℝ) * Real.log X +
        (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 +
        2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2) := by
    have h1 : (detNat : ℝ) ≤
        ((K * R : ℝ) * (X ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) *
          ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)))) ^ (K * R) := by
      rw [mul_pow]
      exact harch.trans (mul_le_mul hfac_le
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3max_le K) (by positivity))
            (by positivity)) (K * R))
        (by positivity) (by positivity))
    have hlog := Real.log_le_log (by exact_mod_cast hdet_pos) h1
    rw [Real.log_pow] at hlog; push_cast at hlog
    have hlog_prod : Real.log ((K * R : ℝ) * (X ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) *
          ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)))) =
        Real.log (K * R : ℝ) + (K : ℝ) * Real.log X +
          (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 +
          2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2 := by
      have hl1 := Real.log_mul (by positivity : ((K : ℝ) * (R : ℝ)) ≠ 0)
        (by positivity : (X ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) * ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))) ≠ 0)
      have hl2 := Real.log_mul (by positivity : (X ^ K * (9 : ℝ) ^ (L₁ * (R - 1))) ≠ 0)
        (by positivity : (((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))) ≠ 0)
      have hl3 := Real.log_mul (by positivity : (X ^ K) ≠ 0) (by positivity : ((9 : ℝ) ^ (L₁ * (R - 1))) ≠ 0)
      rw [hl1, hl2, hl3, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; rw [hRm1_r]; ring
    rw [hlog_prod] at hlog; exact hlog
  have hlhs_log : (3 * (M_cnt : ℝ) * (M_cnt : ℝ) / 2) * Real.log 2 ≤ Real.log (detNat : ℝ) := by
    have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hge : ((2 : ℝ) ^ (3 * M_cnt * (M_cnt + 1) / 2)) ≤ (detNat : ℝ))
    rw [Real.log_pow] at hlog
    have heven : 2 ∣ 3 * M_cnt * (M_cnt + 1) := by
      rcases Nat.even_or_odd M_cnt with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨3 * k * (M_cnt + 1), by rw [hk]; ring⟩
      · exact ⟨3 * M_cnt * (k + 1), by rw [hk]; ring⟩
    have hm_r : 2 * ((3 * M_cnt * (M_cnt + 1) / 2 : ℕ) : ℝ) = 3 * (M_cnt : ℝ) * ((M_cnt : ℝ) + 1) := by
      exact_mod_cast Nat.mul_div_cancel' heven
    have hle : 3 * (M_cnt : ℝ) * (M_cnt : ℝ) / 2 ≤ ((3 * M_cnt * (M_cnt + 1) / 2 : ℕ) : ℝ) := by
      nlinarith only [hm_r, show (0 : ℝ) ≤ (M_cnt : ℝ) by positivity]
    exact (mul_le_mul_of_nonneg_right hle hlog2_pos.le).trans hlog
  set S : ℝ := (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2
  have hR_sub_pos : (0 : ℝ) < (R : ℝ) - 1 := by linarith only [hR_r]
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hper_KR : 11 * S ≤
      Real.log (K * R : ℝ) + (K : ℝ) * Real.log X +
        (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 +
        2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2 := by
    have hdiv : 3 * (M_cnt : ℝ) * (M_cnt : ℝ) / 2 * Real.log 2 / (K * R : ℝ) ≤
        Real.log (K * R : ℝ) + (K : ℝ) * Real.log X +
          (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 +
          2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2 :=
      (div_le_iff₀ hKR_pos).mpr (by linarith only [hlhs_log.trans hrhs_log])
    have hlhs_ge : 11 * S ≤ 3 * (M_cnt : ℝ) * (M_cnt : ℝ) / 2 * Real.log 2 / (K * R : ℝ) := by
      rw [le_div_iff₀ hKR_pos, hMc_r, hK_r]; dsimp only [S]
      have hrat : 11 * (R : ℝ) ≤ 12 * ((R : ℝ) - 1) := by linarith only [hR_r]
      have hfac_nn : 0 ≤ (H : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((R : ℝ) - 1) * Real.log 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR_sub_pos.le) hlog2_pos.le
      have hmul_r := mul_le_mul_of_nonneg_right hrat hfac_nn
      have hl : 11 * ((H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2) * (8 * (H : ℝ) * (L₂ : ℝ) * (R : ℝ)) =
          8 * (11 * (R : ℝ) * ((H : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((R : ℝ) - 1) * Real.log 2)) := by ring
      have hr : 3 * (8 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1)) * (8 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1)) / 2 * Real.log 2 =
          8 * (12 * ((R : ℝ) - 1) * ((H : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((R : ℝ) - 1) * Real.log 2)) := by ring
      rw [hl, hr]; exact mul_le_mul_of_nonneg_left hmul_r (by norm_num)
    exact hlhs_ge.trans hdiv
  have ht1 : Real.log (K * R : ℝ) ≤ S := by
    have hsqrt_le : Real.log (K * R : ℝ) ≤ 2 * Real.sqrt (K * R : ℝ) := real_log_le_two_sqrt hKR_pos
    have hKR_val : (K * R : ℝ) = 800 * (H : ℝ) * (R : ℝ) ^ 2 := by rw [hK_r, hL2_r]; ring
    have hS_ge : 60 * (H : ℝ) * (R : ℝ) ^ 2 ≤ S := by
      have hstep : 60 * (R : ℝ) ≤ 100 * ((R : ℝ) - 1) * Real.log 2 := by
        have h1 : (15 : ℝ) * (R : ℝ) ≤ 16 * ((R : ℝ) - 1) := by linarith only [hR_r]
        have h2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [hlog2]
        nlinarith only [h1, h2, hR_r]
      calc 60 * (H : ℝ) * (R : ℝ) ^ 2 = (H : ℝ) * (R : ℝ) * (60 * (R : ℝ)) := by ring
        _ ≤ (H : ℝ) * (R : ℝ) * (100 * ((R : ℝ) - 1) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = S := by dsimp only [S]; rw [hL2_r]; ring
    have h60_le : (60 : ℝ) ≤ 60 * (H : ℝ) * (R : ℝ) ^ 2 := by
      nlinarith only [hH_r, show (1 : ℝ) ≤ (R : ℝ) ^ 2 by nlinarith only [hR_r]]
    have hsq : (2 * Real.sqrt (K * R : ℝ)) ^ 2 ≤ S ^ 2 := by
      calc (2 * Real.sqrt (K * R : ℝ)) ^ 2 = 4 * (K * R : ℝ) := by
              rw [mul_pow, Real.sq_sqrt hKR_pos.le]; ring
        _ = (60 * (H : ℝ) * (R : ℝ) ^ 2) * (160 / 3 : ℝ) := by rw [hKR_val]; ring
        _ ≤ S * S := mul_le_mul hS_ge (by linarith only [h60_le, hS_ge]) (by norm_num) hS_pos.le
        _ = S ^ 2 := (sq S).symm
    exact hsqrt_le.trans (by nlinarith only [hsq, Real.sqrt_nonneg (K * R : ℝ), hS_pos])
  have ht2 : (K : ℝ) * Real.log X ≤ 3 * S := by
    have hlogX : Real.log X ≤ (R : ℝ) / 3 * Real.log 2 := by
      rw [div_le_iff₀ hlog2_pos] at hR_log; linarith only [hR_log]
    have hrat : (8 / 3 : ℝ) * (R : ℝ) ≤ 3 * ((R : ℝ) - 1) := by linarith only [hR_r]
    rw [hK_r]; dsimp only [S]
    calc 8 * (H : ℝ) * (L₂ : ℝ) * Real.log X
        ≤ 8 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) / 3 * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlogX (by positivity)
      _ = (H : ℝ) * (L₂ : ℝ) * ((8 / 3 : ℝ) * (R : ℝ)) * Real.log 2 := by ring
      _ ≤ (H : ℝ) * (L₂ : ℝ) * (3 * ((R : ℝ) - 1)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by positivity)) hlog2_pos.le
      _ = 3 * ((H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2) := by ring
  have ht3 : (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 ≤ (16 / 5 : ℝ) * S := by
    have hlog9 : Real.log (9 : ℝ) ≤ (16 / 5 : ℝ) * Real.log 2 := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < (9 : ℝ) ^ (5 : ℕ))
        (by norm_num : (9 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (16 : ℕ))
      rw [Real.log_pow, Real.log_pow] at this; push_cast at this; linarith
    rw [hL1_r]; dsimp only [S]
    have hp : 0 ≤ (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hR_sub_pos.le
    calc (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 9
        ≤ (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * ((16 / 5 : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog9 hp
      _ = (16 / 5 : ℝ) * ((H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2) := by ring
  have ht4 : 2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2 = 2 * S := by dsimp only [S]; ring
  linarith only [hper_KR, ht1, ht2, ht3, ht4, hS_pos]

/-! ## 3. Theorem 1 & Corollary 1B: Unconditional Height-Ratio Two-Logarithm Bound (`0` Axioms) -/

/-- **Theorem 1 (`0` Axioms, Bugeaud-Laurent Height-Ratio Form):**
For all `e, H, r : ℕ`, `b : ℤ` with `Odd b`, `Odd r`, `1 ≤ H`, `b.natAbs < 2^H`, `r < 2^H`,
and `3^e * b ≠ r`:
`v_2(|3^e * b - r|) ≤ 345600 * H * (log (max (e / H) 4))^2`. -/
theorem unconditional_bugeaud_laurent_two_adic_ratio_bound {e H r : ℕ} {b : ℤ}
    (hb_odd : Odd b) (hr_odd : Odd r) (hH : 1 ≤ H)
    (hb_lt : b.natAbs < 2 ^ H) (hr_lt : r < 2 ^ H)
    (hne : (3 : ℤ) ^ e * b ≠ (r : ℤ)) :
    (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ) ≤
      (C_BL : ℝ) * (H : ℝ) * (Real.log (max ((e : ℝ) / (H : ℝ)) 4)) ^ 2 := by
  have hb0 : b ≠ 0 := by rcases hb_odd with ⟨k, rfl⟩; omega
  have hr0 : r ≠ 0 := by rcases hr_odd with ⟨k, rfl⟩; omega
  set X : ℝ := max ((e : ℝ) / (H : ℝ)) 4
  have hLX1 : (1 : ℝ) < Real.log X := lt_of_lt_of_le log_four_gt_one_bl log_X_ge_log_four
  have hH_r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hC_r : (C_BL : ℝ) = 345600 := by unfold C_BL; norm_num
  set R : ℕ := max 16 (Nat.ceil (3 * Real.log X / Real.log 2))
  have hR16 : 16 ≤ R := le_max_left _ _
  have hR_log : 3 * Real.log X / Real.log 2 ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [R]; exact_mod_cast le_max_right 16 _)
  have hR_up : (R : ℝ) ≤ 12 * Real.log X := R_param_upper_bl
  let L₂ : ℕ := 100 * R; let L₁ : ℕ := H * L₂; let K : ℕ := 8 * H * L₂
  by_cases hLe : L₁ < e
  · by_cases hinj : Function.Injective
        (fun ab : ℕ × ℕ => (9 : ℚ) ^ ab.1 * (((r : ℚ) ^ 2) / ((b : ℚ) ^ 2)) ^ ab.2)
    · obtain ⟨rows, hrows, hdet_ne⟩ := exists_nonvanishing_twoAdic_minor (e := e) (K := K) (R := R)
        (L₁ := L₁) (L₂ := L₂) (b := b) (r := (r : ℤ)) hb0 (by exact_mod_cast hr0)
        hLe (by dsimp only [K, L₂]; nlinarith only [hH, hR16]) (by omega) hinj
        (rectZeroBound_param_lt_bl hH hR16)
      let M_cnt : ℕ := K * (R - 1)
      have hv_lt : padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs < 3 * M_cnt := by
        by_contra hge; push Not at hge
        have hdvd : (2 : ℤ) ^ (3 * M_cnt) ∣ ((3 : ℤ) ^ e * b - (r : ℤ)) :=
          Int.natCast_dvd.mpr (by simpa using (Nat.pow_dvd_pow 2 hge).trans (pow_two_padicValNat_dvd_bl _))
        have hv_lo := twoAdicLaurentMatrix_val_lower (e := e) (K := K) (R := R)
          (E := 3 * M_cnt) hb_odd (by exact_mod_cast hr_odd)
          (by dsimp only [K, L₂]; nlinarith only [hH, hR16]) (by omega) le_rfl hdvd rows hdet_ne
        have hle_det := Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne)
          ((Nat.pow_dvd_pow 2 hv_lo).trans (pow_two_padicValNat_dvd_bl _))
        have hlt_det := det_arch_lt_val_bound_bl hH hR16 hR_log hb_lt
          (by rw [Int.natAbs_natCast]; exact hr_lt) rows hrows
        exact absurd hle_det (not_le_of_gt hlt_det)
      have hv_r : (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ) ≤ 2400 * (H : ℝ) * (R : ℝ) ^ 2 := by
        have hn : padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs ≤ 2400 * H * R ^ 2 := by
          calc _ ≤ 3 * M_cnt := hv_lt.le
            _ ≤ 3 * (K * R) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left K (Nat.sub_le R 1))
            _ = 2400 * H * R ^ 2 := by dsimp only [K, L₂]; ring
        exact_mod_cast hn
      have hR_sq : (R : ℝ) ^ 2 ≤ (12 * Real.log X) ^ 2 := by nlinarith
      calc (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ)
          ≤ 2400 * (H : ℝ) * (R : ℝ) ^ 2 := hv_r
        _ ≤ 2400 * (H : ℝ) * (12 * Real.log X) ^ 2 := mul_le_mul_of_nonneg_left hR_sq (by positivity)
        _ = (C_BL : ℝ) * (H : ℝ) * (Real.log X) ^ 2 := by rw [hC_r]; ring
    · have hcases := mult_dep_nine_sq_ratio_implies_pow_three hb0 (by omega : 1 ≤ r) hinj
      have hv_dep := padicValNat_two_three_pow_mul_sub_of_dep hb_odd hr_odd hne hcases
      have hb_log : Nat.log 2 b.natAbs ≤ H := by
        have := Nat.log_mono_right (b := 2) hb_lt.le; rwa [Nat.log_pow (by decide : 1 < 2)] at this
      have hr_log : Nat.log 2 r ≤ H := by
        have := Nat.log_mono_right (b := 2) hr_lt.le; rwa [Nat.log_pow (by decide : 1 < 2)] at this
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hv_tight : (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ) ≤
          2 + Real.log (e + H + 1 : ℝ) / Real.log 2 := by
        have hpow_le : 2 ^ Nat.log 2 (e + max (Nat.log 2 b.natAbs) (Nat.log 2 r) + 1) ≤ e + H + 1 :=
          (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
        have hlr := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ _)
          (by exact_mod_cast hpow_le : (2 : ℝ) ^ _ ≤ (e + H + 1 : ℝ))
        rw [Real.log_pow] at hlr
        have hvc : (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ) ≤
            2 + (Nat.log 2 (e + max (Nat.log 2 b.natAbs) (Nat.log 2 r) + 1) : ℝ) := by
          exact_mod_cast hv_dep
        linarith [(le_div_iff₀ (by linarith : 0 < Real.log 2)).mpr hlr]
      have harg_bd : (e + H + 1 : ℝ) ≤ (2 : ℝ) ^ H * (2 * X) := by
        have he_le : (e : ℝ) ≤ (H : ℝ) * X := by
          have := mul_le_mul_of_nonneg_left (le_max_left ((e : ℝ) / (H : ℝ)) 4) (by positivity : 0 ≤ (H : ℝ))
          rwa [mul_div_cancel₀ _ (by positivity : (H : ℝ) ≠ 0)] at this
        have hH1 : (H : ℝ) + 1 ≤ (2 : ℝ) ^ H := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
        have h2H : (2 : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hH
        have hX4 : (4 : ℝ) ≤ X := le_max_right _ _
        nlinarith only [he_le, hH1, h2H, hX4, hH_r]
      have hlog_split : Real.log (e + H + 1 : ℝ) ≤
          (H : ℝ) * Real.log 2 + Real.log 2 + Real.log X := by
        have h1 := Real.log_le_log (by positivity) harg_bd
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        linarith
      have hlog_div : Real.log (e + H + 1 : ℝ) / Real.log 2 ≤ (H : ℝ) + 1 + 2 * Real.log X := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hLX_sq : (1 : ℝ) ≤ (Real.log X) ^ 2 := by nlinarith only [hLX1]
      have hLX_le : Real.log X ≤ (Real.log X) ^ 2 := by nlinarith only [hLX1]
      have hlin_bd : 3 + (H : ℝ) + 2 * Real.log X ≤ 6 * (H : ℝ) * (Real.log X) ^ 2 := by
        nlinarith only [hH_r, hLX_sq, hLX_le]
      have h6C : 6 * (H : ℝ) * (Real.log X) ^ 2 ≤ (C_BL : ℝ) * (H : ℝ) * (Real.log X) ^ 2 := by
        rw [hC_r]; nlinarith
      linarith
  · have hv_sm := padicValNat_two_small_e_bl hb_lt hr_lt hne
    have hsm_r : (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ) ≤ 202 * (H : ℝ) * (R : ℝ) := by
      have hn : padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs ≤ 202 * H * R := by
        dsimp only [L₁, L₂] at hLe; nlinarith
      exact_mod_cast hn
    have hLL : Real.log X ≤ (Real.log X) ^ 2 := by nlinarith
    calc (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ)
        ≤ 202 * (H : ℝ) * (R : ℝ) := hsm_r
      _ ≤ 202 * (H : ℝ) * (12 * Real.log X) := mul_le_mul_of_nonneg_left hR_up (by positivity)
      _ ≤ 202 * (H : ℝ) * (12 * (Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLL (by norm_num)) (by positivity)
      _ ≤ (C_BL : ℝ) * (H : ℝ) * (Real.log X) ^ 2 := by rw [hC_r]; nlinarith

/-- **Corollary 1B (`0` Axioms, Height-Ratio Run-Pair Cap):**
Every odd run-pair transition `3^u * q + (2^r - 1)` obeys the unconditional Bugeaud-Laurent
height-ratio `2`-adic bound. -/
theorem unconditional_bugeaud_laurent_run_pair_cap {u r H q : ℕ}
    (hq_odd : Odd q) (hH : 1 ≤ H) (hq_lt : q < 2 ^ H) (hr_le : r ≤ H) :
    (padicValNat 2 (3 ^ u * q + (2 ^ r - 1)) : ℝ) ≤
      (C_BL : ℝ) * (H : ℝ) * (Real.log (max ((u : ℝ) / (H : ℝ)) 4)) ^ 2 := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [pow_zero, Nat.sub_self, add_zero]
    rw [padicValNat_two_odd_eq_zero_bl ((Odd.pow (by decide : Odd 3)).mul hq_odd)]
    simp only [Nat.cast_zero]; positivity
  · have h2r_ge2 : 2 ≤ 2 ^ r := Nat.le_self_pow hr0 2
    have hr_odd : Odd (2 ^ r - 1) := by
      have hev : Even (2 ^ r) := ⟨2 ^ (r - 1), by
        have h1 : 2 * 2 ^ (r - 1) = 2 ^ r := by
          rw [← pow_succ', show r - 1 + 1 = r by omega]
        omega⟩
      rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    have h2r_lt : 2 ^ r - 1 < 2 ^ H := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr_le; omega
    have hsub : ((3 : ℤ) ^ u * (-(q : ℤ)) - ((2 ^ r - 1 : ℕ) : ℤ)).natAbs =
        3 ^ u * q + (2 ^ r - 1) := by
      have : (3 : ℤ) ^ u * (-(q : ℤ)) - ((2 ^ r - 1 : ℕ) : ℤ) =
          -((3 ^ u * q + (2 ^ r - 1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    have hne : (3 : ℤ) ^ u * (-(q : ℤ)) ≠ ((2 ^ r - 1 : ℕ) : ℤ) := by
      intro heq
      have h0 : 3 ^ u * q + (2 ^ r - 1) = 0 := by rw [← hsub, heq, sub_self, Int.natAbs_zero]
      have hqp : 1 ≤ q := by rcases hq_odd with ⟨k, rfl⟩; omega
      have hpos : 1 ≤ 3 ^ u * q := by nlinarith [Nat.one_le_pow u 3 (by decide)]
      omega
    have hbd := unconditional_bugeaud_laurent_two_adic_ratio_bound (e := u) (H := H)
      (r := 2 ^ r - 1) (b := -(q : ℤ)) (Odd.neg (by exact_mod_cast hq_odd)) hr_odd hH
      (by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hq_lt) h2r_lt hne
    rwa [hsub] at hbd

end

end CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase

/- APAF Bioinformatics | BugeaudLaurentTwoAdicRatioBase.lean | Approved | 2026-12-20 -/
