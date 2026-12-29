/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore

/-!
# Shrinking-Margin Chernoff Diagonal-Tail Bound (`SB-737` Module 2 of 4)

Unconditional, non-closing non-asymptotic concentration and truncation bounds
(`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`; zero `MeasureTheory`,
zero `Padic`, zero `ChernoffExpTail`, zero legacy `#613`/`#614`/`#689` hub imports,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).

All primary theorems are 100% unconditional:
1. Exact negative-binomial tail identity `negBinTailHalf_eq_binom_tail` and exact `1/2` floor
   `negBinTailHalf_at_two_mul_eq_half` (yielding `fixed_delta_zero_ubDiagTail_ge_one`).
2. Pure-`Real` Hoeffding inequality `binom_half_hoeffding_upper_bound` via
   `cosh u ≤ exp (u ^ 2 / 2)` and shrinking-margin bound `negBinTailHalf_shrinking_margin_le_rpow`.
3. Elementary zero-Stirling bound `dEffUnnorm_elem_binomial_upper_bound` for `3 * b ≤ 2 * s_lo`.
4. Unconditional convergence `ubDiagTail_tendsto_zero_of_lt_thetaOnePlus` for every
   `0 < θ < thetaOnePlus` and `0 < κ`.
5. General finite-space Cauchy-Schwarz triangle bound `truncated_window_l1_cs_triangle_bound`
   and an explicitly labelled auxiliary conditional bridge `conditional_otyp_le_zero_l1_bridge`.
-/

namespace CollatzAnalytic.ShrinkingMarginChernoffDiagTailBase

noncomputable section

open scoped BigOperators Classical
open Filter Topology Real
open CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase
open CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore

/-! ## 1. Core Definitions and Truncated-Window Triangle Bound -/

/-- Exact lower tail `P(NB(b, 1/2) < s_lo) = ∑_{s = b}^{s_lo - 1} C(s - 1, b - 1) 2^{-s}`. -/
def negBinTailHalf (b s_lo : ℕ) : ℝ :=
  if b = 0 then 0
  else ∑ s ∈ Finset.Ico b s_lo, (Nat.choose (s - 1) (b - 1) : ℝ) * (1 / 2 : ℝ) ^ s

/-- Exact unnormalised diagonal collision upper sum `D_eff^{unnorm}(b, d, s_lo)`. -/
def dEffUnnorm (b d s_lo : ℕ) : ℝ :=
  if b = 0 then 0
  else (1 - (3 : ℝ) ^ (-(d : ℤ))) * (2 * (3 : ℝ) ^ (b + d - 1)) *
    ∑' k : ℕ, (Nat.choose (max b s_lo + k - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ (max b s_lo + k)

/-- Combined diagonal-plus-tail upper bound `2 * P_tail(b; s_lo) + √(D_eff^{unnorm}(b, d, s_lo))`. -/
def ubDiagTail (b d s_lo : ℕ) : ℝ :=
  2 * negBinTailHalf b s_lo + Real.sqrt (dEffUnnorm b d s_lo)

lemma negBinTailHalf_nonneg (b s_lo : ℕ) : 0 ≤ negBinTailHalf b s_lo := by
  unfold negBinTailHalf; split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (by positivity)

lemma dEffUnnorm_nonneg (b d s_lo : ℕ) : 0 ≤ dEffUnnorm b d s_lo := by
  unfold dEffUnnorm; split_ifs
  · exact le_rfl
  · have h3d : (3 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
      have : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
      rw [zpow_neg, zpow_natCast]
      exact (inv_le_one_iff₀.mpr (Or.inr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))))
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity))
      (tsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))

lemma ubDiagTail_nonneg (b d s_lo : ℕ) : 0 ≤ ubDiagTail b d s_lo :=
  add_nonneg (mul_nonneg (by norm_num) (negBinTailHalf_nonneg b s_lo)) (Real.sqrt_nonneg _)

/-- General finite-space truncated-window `L^1` Cauchy-Schwarz triangle bound. -/
theorem truncated_window_l1_cs_triangle_bound {α : Type*} [Fintype α] [Nonempty α]
    (hPref hBase : α → ℝ) (W : Finset α) {pTail : ℝ}
    (hp_nn : ∀ x, 0 ≤ hPref x) (hb_nn : ∀ x, 0 ≤ hBase x)
    (htP : (∑ x ∈ Wᶜ, hPref x) / (Fintype.card α : ℝ) ≤ pTail)
    (htB : (∑ x ∈ Wᶜ, hBase x) / (Fintype.card α : ℝ) ≤ pTail) :
    lpNorm 1 (fun x => hPref x - hBase x) ≤
      2 * pTail + Real.sqrt ((∑ x ∈ W, (hPref x - hBase x) ^ 2) / (Fintype.card α : ℝ)) := by
  have hN_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsplit : ∑ x : α, |hPref x - hBase x| =
      (∑ x ∈ Wᶜ, |hPref x - hBase x|) + ∑ x ∈ W, |hPref x - hBase x| := by
    rw [add_comm, Finset.sum_add_sum_compl]
  have hout : (∑ x ∈ Wᶜ, |hPref x - hBase x|) / (Fintype.card α : ℝ) ≤ 2 * pTail := by
    have hle : ∑ x ∈ Wᶜ, |hPref x - hBase x| ≤ (∑ x ∈ Wᶜ, hPref x) + ∑ x ∈ Wᶜ, hBase x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp_nn x), abs_of_nonneg (hb_nn x)])
    have := div_le_div_of_nonneg_right hle hN_pos.le
    rw [add_div] at this; linarith
  have hin : (∑ x ∈ W, |hPref x - hBase x|) / (Fintype.card α : ℝ) ≤
      Real.sqrt ((∑ x ∈ W, (hPref x - hBase x) ^ 2) / (Fintype.card α : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ => (1 : ℝ)) (fun x => |hPref x - hBase x|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hcard : (W.card : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast Finset.card_le_univ W
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hN_pos) hN_pos]
    calc (∑ x ∈ W, |hPref x - hBase x|) ^ 2 * (Fintype.card α : ℝ)
        ≤ (W.card : ℝ) * (∑ x ∈ W, (hPref x - hBase x) ^ 2) * (Fintype.card α : ℝ) :=
          mul_le_mul_of_nonneg_right hcs hN_pos.le
      _ ≤ (Fintype.card α : ℝ) * (∑ x ∈ W, (hPref x - hBase x) ^ 2) * (Fintype.card α : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hN_pos.le
      _ = (∑ x ∈ W, (hPref x - hBase x) ^ 2) * (Fintype.card α : ℝ) ^ 2 := by ring
  unfold lpNorm lpMean
  simp only [one_div_one, Real.rpow_one]
  rw [hsplit, add_div]; linarith

/-! ## 2. Exact Negative-Binomial / Binomial Equivalence and `s_lo = 2 * b` Floor -/

private lemma negBin_nat_eq_binom_tail {b : ℕ} (hb : 1 ≤ b) :
    ∀ n : ℕ, b ≤ n →
      ∑ s ∈ Finset.Ico b (n + 1), Nat.choose (s - 1) (b - 1) * 2 ^ (n - s) =
        ∑ j ∈ Finset.Ico b (n + 1), Nat.choose n j := by
  intro n; induction n with
  | zero => omega
  | succ n ih =>
    intro hbn
    by_cases heq : b = n + 1
    · subst heq
      rw [show Finset.Ico (n + 1) (n + 1 + 1) = {n + 1} by ext s; simp]
      simp [Nat.choose_self]
    · have hbn' : b ≤ n := by omega
      have hL : ∑ s ∈ Finset.Ico b (n + 2), Nat.choose (s - 1) (b - 1) * 2 ^ (n + 1 - s) =
          2 * (∑ s ∈ Finset.Ico b (n + 1), Nat.choose (s - 1) (b - 1) * 2 ^ (n - s)) + Nat.choose n (b - 1) := by
        rw [show Finset.Ico b (n + 2) = insert (n + 1) (Finset.Ico b (n + 1)) by
              ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), add_comm, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
          Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun s hs => ?_
        have hsn : s ≤ n := by have := (Finset.mem_Ico.mp hs).2; omega
        rw [show n + 1 - s = (n - s) + 1 by omega, pow_succ]; ring
      have hR : ∑ j ∈ Finset.Ico b (n + 2), Nat.choose (n + 1) j =
          2 * (∑ j ∈ Finset.Ico b (n + 1), Nat.choose n j) + Nat.choose n (b - 1) := by
        have hsum_pas : ∑ j ∈ Finset.Ico b (n + 2), Nat.choose (n + 1) j =
            (∑ j ∈ Finset.Ico b (n + 2), Nat.choose n j) +
            ∑ j ∈ Finset.Ico b (n + 2), Nat.choose n (j - 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
          conv_lhs => rw [← Nat.sub_add_cancel hj1]
          rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1, add_comm]
        have hpart1 : ∑ j ∈ Finset.Ico b (n + 2), Nat.choose n j =
            ∑ j ∈ Finset.Ico b (n + 1), Nat.choose n j := by
          rw [show Finset.Ico b (n + 2) = insert (n + 1) (Finset.Ico b (n + 1)) by
                ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_add]
        have hpart2 : ∑ j ∈ Finset.Ico b (n + 2), Nat.choose n (j - 1) =
            (∑ j ∈ Finset.Ico b (n + 1), Nat.choose n j) + Nat.choose n (b - 1) := by
          have hsh : ∑ j ∈ Finset.Ico b (n + 2), Nat.choose n (j - 1) =
              ∑ i ∈ Finset.Ico (b - 1) (n + 1), Nat.choose n i :=
            Finset.sum_nbij' (fun j => j - 1) (fun i => i + 1)
              (fun j hj => Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hj; omega))
              (fun i hi => Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hi; omega))
              (fun j hj => by have := (Finset.mem_Ico.mp hj).1; omega)
              (fun _ _ => by omega) (fun _ _ => rfl)
          rw [hsh, show Finset.Ico (b - 1) (n + 1) = insert (b - 1) (Finset.Ico b (n + 1)) by
                ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp; omega), add_comm]
        rw [hsum_pas, hpart1, hpart2]; ring
      rw [hL, hR, ih hbn']

/-- Exact identity equating `negBinTailHalf b (n + 1)` with the `Bin(n, 1/2)` upper tail. -/
theorem negBinTailHalf_eq_binom_tail {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) :
    negBinTailHalf b (n + 1) = (∑ j ∈ Finset.Ico b (n + 1), (Nat.choose n j : ℝ)) * (1 / 2 : ℝ) ^ n := by
  unfold negBinTailHalf; rw [ite_eq_right (by omega : b ≠ 0)]
  have hnat : ((∑ s ∈ Finset.Ico b (n + 1), Nat.choose (s - 1) (b - 1) * 2 ^ (n - s) : ℕ) : ℝ) =
      ((∑ j ∈ Finset.Ico b (n + 1), Nat.choose n j : ℕ) : ℝ) := by
    exact_mod_cast negBin_nat_eq_binom_tail hb n hbn
  push_cast at hnat
  calc ∑ s ∈ Finset.Ico b (n + 1), (Nat.choose (s - 1) (b - 1) : ℝ) * (1 / 2 : ℝ) ^ s
      = (∑ s ∈ Finset.Ico b (n + 1), (Nat.choose (s - 1) (b - 1) : ℝ) * (2 : ℝ) ^ (n - s)) * (1 / 2 : ℝ) ^ n := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs => ?_
          have hsn : s ≤ n := by have := (Finset.mem_Ico.mp hs).2; omega
          rw [mul_assoc]; congr 1
          have hpow : (2 : ℝ) ^ (n - s) * (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ s := by
            have hns : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - s) * (2 : ℝ) ^ s := by
              rw [← pow_add, Nat.sub_add_cancel hsn]
            rw [one_div, inv_pow, hns, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero (n - s) (by norm_num : (2 : ℝ) ≠ 0)),
              one_mul, inv_pow]
          rw [hpow]
    _ = (∑ j ∈ Finset.Ico b (n + 1), (Nat.choose n j : ℝ)) * (1 / 2 : ℝ) ^ n := by rw [hnat]

/-- Exact symmetry identity `P_tail(b; 2b) = 1 / 2` for every `b ≥ 1`. -/
theorem negBinTailHalf_at_two_mul_eq_half {b : ℕ} (hb : 1 ≤ b) :
    negBinTailHalf b (2 * b) = 1 / 2 := by
  set n := 2 * b - 1
  have hbn : b ≤ n := by omega
  have h2b : 2 * b = n + 1 := by omega
  rw [h2b, negBinTailHalf_eq_binom_tail hb hbn]
  have hsymm : ∑ j ∈ Finset.Ico b (n + 1), Nat.choose n j = ∑ j ∈ Finset.range b, Nat.choose n j :=
    Finset.sum_nbij' (fun j => n - j) (fun i => n - i)
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
      (fun i hi => Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun j hj => by have := Finset.mem_Ico.mp hj; omega)
      (fun i hi => by have := Finset.mem_range.mp hi; omega)
      (fun j hj => (Nat.choose_symm (by have := Finset.mem_Ico.mp hj; omega)).symm)
  have htot : ∑ j ∈ Finset.range (n + 1), Nat.choose n j = 2 ^ n := Nat.sum_range_choose n
  have hsplit : (∑ j ∈ Finset.range b, Nat.choose n j) + ∑ j ∈ Finset.Ico b (n + 1), Nat.choose n j =
      ∑ j ∈ Finset.range (n + 1), Nat.choose n j := by
    rw [show Finset.range (n + 1) = Finset.range b ∪ Finset.Ico b (n + 1) by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 => by
        have := Finset.mem_range.mp h1; have := Finset.mem_Ico.mp h2; omega)]
  have hnat : 2 * ∑ j ∈ Finset.Ico b (n + 1), Nat.choose n j = 2 ^ n := by omega
  have hr : 2 * (∑ j ∈ Finset.Ico b (n + 1), (Nat.choose n j : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast hnat
  calc (∑ j ∈ Finset.Ico b (n + 1), (Nat.choose n j : ℝ)) * (1 / 2 : ℝ) ^ n
      = (2 * ∑ j ∈ Finset.Ico b (n + 1), (Nat.choose n j : ℝ)) * (1 / 2 : ℝ) ^ n / 2 := by ring
    _ = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n / 2 := by rw [hr]
    _ = 1 / 2 := by rw [← mul_pow]; norm_num

/-- Sharp fixed-`δ = 0` (`s_lo = 2 * b`) lower bound: `ubDiagTail b d (2 * b) ≥ 1` for all `b ≥ 1`. -/
theorem fixed_delta_zero_ubDiagTail_ge_one {b d : ℕ} (hb : 1 ≤ b) :
    1 ≤ ubDiagTail b d (2 * b) := by
  unfold ubDiagTail; rw [negBinTailHalf_at_two_mul_eq_half hb]
  linarith [Real.sqrt_nonneg (dEffUnnorm b d (2 * b))]

/-! ## 3. Pure-`Real` Hoeffding Inequality and Shrinking-Margin Tail Decay -/

private lemma cosh_le_exp_sq_div_two (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  suffices hnn : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 u with hu | hu
    · exact hnn u hu
    · simpa [Real.cosh_neg, neg_sq] using hnn (-u) (by linarith)
  intro x hx
  have hd_sinh : ∀ t : ℝ, HasDerivAt Real.sinh (Real.cosh t) t := fun t => by
    have h := ((Real.hasDerivAt_exp t).sub ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).div_const 2
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp [Function.comp_def]; rw [Real.sinh_eq])).congr_deriv
      (by rw [Real.cosh_eq]; ring)
  have hd_cosh : ∀ t : ℝ, HasDerivAt Real.cosh (Real.sinh t) t := fun t => by
    have h := ((Real.hasDerivAt_exp t).add ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).div_const 2
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp [Function.comp_def]; rw [Real.cosh_eq])).congr_deriv
      (by rw [Real.sinh_eq]; ring)
  have haux : ∀ y : ℝ, 0 ≤ y → Real.sinh y - y * Real.cosh y ≤ 0 := fun y hy => by
    have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.sinh s - s * Real.cosh s) (-t * Real.sinh t) t := fun t =>
      ((hd_sinh t).sub ((hasDerivAt_id t).mul (hd_cosh t))).congr_deriv (by dsimp [id]; ring)
    have hanti : AntitoneOn (fun s => Real.sinh s - s * Real.cosh s) (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => by
          have ht0 : 0 ≤ t := interior_subset ht
          have hs0 : 0 ≤ Real.sinh t := by rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]
          nlinarith)
    simpa using hanti (Set.mem_Ici.mpr le_rfl) hy hy
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-(s ^ 2 / 2)) * Real.cosh s)
      (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t := fun t => by
    have hq : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t :=
      (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by ring)
    have he : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) (Real.exp (-(t ^ 2 / 2)) * (-t)) t :=
      HasDerivAt.exp hq
    exact (he.mul (hd_cosh t)).congr_deriv (by ring)
  have hanti2 : AntitoneOn (fun s => Real.exp (-(s ^ 2 / 2)) * Real.cosh s) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun t _ => (hd2 t).continuousAt.continuousWithinAt)
      (fun t _ => (hd2 t).hasDerivWithinAt) (fun t ht => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (haux t (interior_subset ht)))
  have hle : Real.exp (-(x ^ 2 / 2)) * Real.cosh x ≤ 1 := by simpa using hanti2 (Set.mem_Ici.mpr le_rfl) hx hx
  calc Real.cosh x = Real.exp (x ^ 2 / 2) * (Real.exp (-(x ^ 2 / 2)) * Real.cosh x) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (x ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (x ^ 2 / 2) := mul_one _

/-- **Pure-`Real` Hoeffding inequality for `Bin(n, 1/2)`** (zero `MeasureTheory`). -/
theorem binom_half_hoeffding_upper_bound {n k : ℕ} (hn : 1 ≤ n) (hk : (n : ℝ) / 2 ≤ (k : ℝ)) :
    (∑ j ∈ Finset.Ico k (n + 1), (Nat.choose n j : ℝ)) * (1 / 2 : ℝ) ^ n ≤
      Real.exp (-2 * ((k : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set t : ℝ := 4 * ((k : ℝ) - (n : ℝ) / 2) / (n : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hn_pos.le
  have hmarkov : (∑ j ∈ Finset.Ico k (n + 1), (Nat.choose n j : ℝ)) * (1 / 2 : ℝ) ^ n ≤
      Real.exp (-t * ((k : ℝ) - (n : ℝ) / 2)) *
        ((∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * Real.exp (t * ((j : ℝ) - (n : ℝ) / 2))) * (1 / 2 : ℝ) ^ n) := by
    rw [Finset.sum_mul, mul_comm (Real.exp _), Finset.sum_mul, Finset.sum_mul]
    have hsub : Finset.Ico k (n + 1) ⊆ Finset.range (n + 1) := fun j hj =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    have hkj : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have hexp : 1 ≤ Real.exp (t * ((j : ℝ) - (n : ℝ) / 2)) * Real.exp (-t * ((k : ℝ) - (n : ℝ) / 2)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc (Nat.choose n j : ℝ) * (1 / 2 : ℝ) ^ n
        = (Nat.choose n j : ℝ) * (1 / 2 : ℝ) ^ n * 1 := (mul_one _).symm
      _ ≤ (Nat.choose n j : ℝ) * (1 / 2 : ℝ) ^ n *
            (Real.exp (t * ((j : ℝ) - (n : ℝ) / 2)) * Real.exp (-t * ((k : ℝ) - (n : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Nat.choose n j : ℝ) * Real.exp (t * ((j : ℝ) - (n : ℝ) / 2)) * (1 / 2 : ℝ) ^ n *
            Real.exp (-t * ((k : ℝ) - (n : ℝ) / 2)) := by ring
  have hmgf : (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * Real.exp (t * ((j : ℝ) - (n : ℝ) / 2))) * (1 / 2 : ℝ) ^ n =
      (Real.cosh (t / 2)) ^ n := by
    have hbin := add_pow (Real.exp (t / 2)) (Real.exp (-(t / 2))) n
    have hsum_eq : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * Real.exp (t * ((j : ℝ) - (n : ℝ) / 2)) =
        (Real.exp (t / 2) + Real.exp (-(t / 2))) ^ n := by
      rw [hbin]; refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn
      rw [hcast]; ring_nf
    rw [hsum_eq, ← mul_pow, Real.cosh_eq]; congr 1; ring
  have hcosh_pow : (Real.cosh (t / 2)) ^ n ≤ Real.exp ((n : ℝ) * (t ^ 2 / 8)) := by
    have h1 := pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_sq_div_two (t / 2)) n
    rwa [← Real.exp_nat_mul, show (n : ℝ) * ((t / 2) ^ 2 / 2) = (n : ℝ) * (t ^ 2 / 8) by ring] at h1
  calc (∑ j ∈ Finset.Ico k (n + 1), (Nat.choose n j : ℝ)) * (1 / 2 : ℝ) ^ n
      ≤ Real.exp (-t * ((k : ℝ) - (n : ℝ) / 2)) * (Real.cosh (t / 2)) ^ n := hmgf ▸ hmarkov
    _ ≤ Real.exp (-t * ((k : ℝ) - (n : ℝ) / 2)) * Real.exp ((n : ℝ) * (t ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left hcosh_pow (Real.exp_pos _).le
    _ = Real.exp (-2 * ((k : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp [t]; field_simp [hn_pos.ne']; ring

/-- **Shrinking-margin tail decay:** for all `b ≥ 1` and `κ > 0`, with
`s_lo = ⌈2b - κ √(b ln(b+1))⌉`, `P_tail(b; s_lo) ≤ (b + 1) ^ (-κ^2 / 4)`. -/
theorem negBinTailHalf_shrinking_margin_le_rpow {b : ℕ} (hb : 1 ≤ b) {κ : ℝ} (hκ : 0 < κ) :
    let s_lo : ℕ := Nat.ceil (2 * (b : ℝ) - κ * Real.sqrt ((b : ℝ) * Real.log ((b + 1 : ℕ) : ℝ)))
    negBinTailHalf b s_lo ≤ ((b + 1 : ℕ) : ℝ) ^ (-(κ ^ 2 / 4)) := by
  intro s_lo
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
  have hlog_pos : 0 < Real.log ((b + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b + 1))
  set δ : ℝ := κ * Real.sqrt ((b : ℝ) * Real.log ((b + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := mul_pos hκ (Real.sqrt_pos.mpr (mul_pos hb_pos hlog_pos))
  by_cases hle : s_lo ≤ b
  · have hzero : negBinTailHalf b s_lo = 0 := by
      unfold negBinTailHalf; rw [ite_eq_right (by omega : b ≠ 0)]
      exact Finset.sum_eq_zero fun s hs => by
        exfalso; have := Finset.mem_Ico.mp hs; omega
    rw [hzero]; exact Real.rpow_nonneg hb1_pos.le _
  · set n : ℕ := s_lo - 1
    have hbn : b ≤ n := by omega
    have hs_eq : s_lo = n + 1 := by omega
    have hs_le_2b : s_lo ≤ 2 * b := Nat.ceil_le.mpr (by
      have hpos : 0 < κ * Real.sqrt ((b : ℝ) * Real.log ((b + 1 : ℕ) : ℝ)) := hδ_pos
      push_cast at hpos ⊢; linarith)
    have hn_lt_2b : (n : ℝ) < 2 * (b : ℝ) := by exact_mod_cast (by omega : n < 2 * b)
    have hlt_add : (s_lo : ℝ) < (2 * (b : ℝ) - δ) + 1 := by
      have hnn : 0 ≤ 2 * (b : ℝ) - δ := by
        by_contra hneg; push Not at hneg
        have : s_lo = 0 := Nat.ceil_eq_zero.mpr hneg.le; omega
      exact Nat.ceil_lt_add_one hnn
    have hgap : δ ≤ 2 * (b : ℝ) - (n : ℝ) := by
      have hn_cast : (n : ℝ) = (s_lo : ℝ) - 1 := by
        have h1 : (n : ℝ) + 1 = (s_lo : ℝ) := by exact_mod_cast hs_eq.symm
        linarith
      linarith
    have hhoeff := binom_half_hoeffding_upper_bound (n := n) (k := b) (by omega : 1 ≤ n) (by linarith)
    rw [hs_eq, negBinTailHalf_eq_binom_tail hb hbn]
    refine hhoeff.trans ?_
    rw [Real.rpow_def_of_pos hb1_pos]
    apply Real.exp_le_exp.mpr
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq1 : δ ^ 2 ≤ (2 * (b : ℝ) - (n : ℝ)) ^ 2 := by nlinarith
    have hsq2 : (2 * (b : ℝ) - (n : ℝ)) ^ 2 = 4 * ((b : ℝ) - (n : ℝ) / 2) ^ 2 := by ring
    have hδ_sq : δ ^ 2 = κ ^ 2 * (b : ℝ) * Real.log ((b + 1 : ℕ) : ℝ) := by
      dsimp [δ]; rw [mul_pow, Real.sq_sqrt (mul_pos hb_pos hlog_pos).le]; ring
    have hstep1 : δ ^ 2 / (4 * (b : ℝ)) ≤ 2 * ((b : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith [hsq1, hsq2, hn_lt_2b, sq_nonneg ((b : ℝ) - (n : ℝ) / 2)]
    have hstep2 : δ ^ 2 / (4 * (b : ℝ)) = (κ ^ 2 / 4) * Real.log ((b + 1 : ℕ) : ℝ) := by
      rw [hδ_sq]; field_simp [hb_pos.ne']
    have hneg : -2 * ((b : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ) ≤ -(κ ^ 2 / 4) * Real.log ((b + 1 : ℕ) : ℝ) := by
      have h1 : -(2 * ((b : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ)) ≤ -(δ ^ 2 / (4 * (b : ℝ))) := neg_le_neg hstep1
      rw [hstep2] at h1
      rw [show -2 * ((b : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ) = -(2 * ((b : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ)) by ring,
        show -(κ ^ 2 / 4) * Real.log ((b + 1 : ℕ) : ℝ) = -((κ ^ 2 / 4) * Real.log ((b + 1 : ℕ) : ℝ)) by ring]
      exact h1
    linarith [hneg]

/-! ## 4. Elementary Zero-Stirling `D_eff^{unnorm}` Upper Bound and Convergence -/

private lemma negBin_term_ratio_le_three_quarters {b s : ℕ} (hb : 1 ≤ b) (hslo : 3 * b ≤ 2 * s) :
    (Nat.choose s (b - 1) : ℝ) * (1 / 4 : ℝ) ^ (s + 1) ≤
      (3 / 4 : ℝ) * ((Nat.choose (s - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ s) := by
  have hbs : b ≤ s := by omega
  have hpas : Nat.choose s (b - 1) * (s - b + 1) = Nat.choose (s - 1) (b - 1) * s := by
    have h1 := Nat.choose_succ_right_eq s (b - 1)
    rw [Nat.sub_add_cancel hb, show s - (b - 1) = s - b + 1 by omega] at h1
    have h2 := Nat.add_one_mul_choose_eq (s - 1) (b - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s), Nat.sub_add_cancel hb] at h2
    calc Nat.choose s (b - 1) * (s - b + 1) = Nat.choose s b * b := h1.symm
      _ = s * Nat.choose (s - 1) (b - 1) := h2.symm
      _ = Nat.choose (s - 1) (b - 1) * s := Nat.mul_comm _ _
  have hch_le : (Nat.choose s (b - 1) : ℝ) ≤ 3 * (Nat.choose (s - 1) (b - 1) : ℝ) := by
    have hnat : Nat.choose s (b - 1) * (s - b + 1) ≤ 3 * Nat.choose (s - 1) (b - 1) * (s - b + 1) := by
      calc Nat.choose s (b - 1) * (s - b + 1)
          = Nat.choose (s - 1) (b - 1) * s := hpas
        _ ≤ Nat.choose (s - 1) (b - 1) * (3 * (s - b + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * Nat.choose (s - 1) (b - 1) * (s - b + 1) := by ring
    exact_mod_cast Nat.le_of_mul_le_mul_right hnat (by omega : 0 < s - b + 1)
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) s]

/-- **Elementary zero-Stirling upper bound on `D_eff^{unnorm}`** for all `b ≥ 1`, `d : ℕ`,
and `3 * b ≤ 2 * s_lo`:
`D_eff^{unnorm}(b, d, s_lo) ≤ (4 / 3) * (3 ^ (b + d) / 4 ^ b) * 2 ^ (2 * b - s_lo)`. -/
theorem dEffUnnorm_elem_binomial_upper_bound {b d s_lo : ℕ} (hb : 1 ≤ b) (hslo : 3 * b ≤ 2 * s_lo) :
    dEffUnnorm b d s_lo ≤
      (4 / 3 : ℝ) * ((3 : ℝ) ^ (b + d) / (4 : ℝ) ^ b) * (2 : ℝ) ^ ((2 * b : ℤ) - (s_lo : ℤ)) := by
  have hmax : max b s_lo = s_lo := Nat.max_eq_right (by omega)
  have hgeom_dom : ∀ k : ℕ,
      (Nat.choose (s_lo + k - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ (s_lo + k) ≤
        ((Nat.choose (s_lo - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ s_lo) * (3 / 4 : ℝ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hstep := negBin_term_ratio_le_three_quarters (b := b) (s := s_lo + k) hb (by omega)
      have h1 : s_lo + (k + 1) - 1 = s_lo + k := by omega
      have h2 : s_lo + (k + 1) = (s_lo + k) + 1 := by omega
      rw [h1, h2]
      calc (Nat.choose (s_lo + k) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ ((s_lo + k) + 1)
          ≤ (3 / 4 : ℝ) * ((Nat.choose (s_lo + k - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ (s_lo + k)) := hstep
        _ ≤ (3 / 4 : ℝ) * (((Nat.choose (s_lo - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ s_lo) * (3 / 4 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ((Nat.choose (s_lo - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ s_lo) * (3 / 4 : ℝ) ^ (k + 1) := by
            rw [pow_succ]; ring
  set t0 : ℝ := (Nat.choose (s_lo - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ s_lo
  have hsumm_g : Summable (fun k : ℕ => t0 * (3 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left t0
  have hsumm_t : Summable (fun k : ℕ => (Nat.choose (s_lo + k - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ (s_lo + k)) :=
    hsumm_g.of_nonneg_of_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (by positivity)) hgeom_dom
  have htsum_le : ∑' k : ℕ, (Nat.choose (s_lo + k - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ (s_lo + k) ≤ 4 * t0 := by
    calc ∑' k : ℕ, (Nat.choose (s_lo + k - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ (s_lo + k)
        ≤ ∑' k : ℕ, t0 * (3 / 4 : ℝ) ^ k := hsumm_t.tsum_le_tsum hgeom_dom hsumm_g
      _ = t0 * ∑' k : ℕ, (3 / 4 : ℝ) ^ k := tsum_mul_left
      _ = t0 * ((1 - (3 / 4 : ℝ))⁻¹) := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 4 * t0 := by norm_num; ring
  have hch_2pow : (Nat.choose (s_lo - 1) (b - 1) : ℝ) ≤ (2 : ℝ) ^ (s_lo - 1) := by
    have hle : Nat.choose (s_lo - 1) (b - 1) ≤ ∑ j ∈ Finset.range ((s_lo - 1) + 1), Nat.choose (s_lo - 1) j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [Nat.sum_range_choose] at hle; exact_mod_cast hle
  have ht0_le : 4 * t0 ≤ 2 * (1 / 2 : ℝ) ^ s_lo := by
    dsimp [t0]
    have h2 : (2 : ℝ) ^ (s_lo - 1) * (1 / 4 : ℝ) ^ s_lo = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ s_lo := by
      have hs1 : (2 : ℝ) ^ s_lo = 2 * (2 : ℝ) ^ (s_lo - 1) := by
        conv_lhs => rw [show s_lo = (s_lo - 1) + 1 by omega, pow_succ']
      have h4 : (1 / 4 : ℝ) ^ s_lo = (1 / 2 : ℝ) ^ s_lo * (1 / 2 : ℝ) ^ s_lo := by
        rw [← mul_pow]; norm_num
      rw [h4, show (1 / 2 : ℝ) ^ s_lo = ((2 : ℝ) ^ s_lo)⁻¹ by rw [one_div, inv_pow]]
      rw [hs1, mul_inv]
      have h2m_ne : (2 : ℝ) ^ (s_lo - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h2m_ne]
    calc 4 * ((Nat.choose (s_lo - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ s_lo)
        ≤ 4 * ((2 : ℝ) ^ (s_lo - 1) * (1 / 4 : ℝ) ^ s_lo) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch_2pow (by positivity)) (by norm_num)
      _ = 2 * (1 / 2 : ℝ) ^ s_lo := by rw [h2]; ring
  have hpref : (1 - (3 : ℝ) ^ (-(d : ℤ))) * (2 * (3 : ℝ) ^ (b + d - 1)) ≤ (2 / 3 : ℝ) * (3 : ℝ) ^ (b + d) := by
    have h3p : 0 < (3 : ℝ) ^ (-(d : ℤ)) := zpow_pos (by norm_num) _
    have h3eq : (3 : ℝ) ^ (b + d) = 3 * (3 : ℝ) ^ (b + d - 1) := by
      conv_lhs => rw [show b + d = (b + d - 1) + 1 by omega, pow_succ']
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (b + d - 1)]
  have hrew : (2 / 3 : ℝ) * (3 : ℝ) ^ (b + d) * (2 * (1 / 2 : ℝ) ^ s_lo) =
      (4 / 3 : ℝ) * ((3 : ℝ) ^ (b + d) / (4 : ℝ) ^ b) * (2 : ℝ) ^ ((2 * b : ℤ) - (s_lo : ℤ)) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_mul, zpow_natCast, zpow_natCast,
      show ((2 : ℝ) ^ (2 : ℤ)) = (4 : ℝ) by norm_num, one_div, inv_pow]
    field_simp [pow_ne_zero b (by norm_num : (4 : ℝ) ≠ 0), pow_ne_zero s_lo (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  unfold dEffUnnorm; rw [ite_eq_right (by omega : b ≠ 0), hmax]
  calc (1 - (3 : ℝ) ^ (-(d : ℤ))) * (2 * (3 : ℝ) ^ (b + d - 1)) *
          ∑' k : ℕ, (Nat.choose (s_lo + k - 1) (b - 1) : ℝ) * (1 / 4 : ℝ) ^ (s_lo + k)
      ≤ ((2 / 3 : ℝ) * (3 : ℝ) ^ (b + d)) * (2 * (1 / 2 : ℝ) ^ s_lo) :=
        mul_le_mul hpref (htsum_le.trans ht0_le)
          (tsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (4 / 3 : ℝ) * ((3 : ℝ) ^ (b + d) / (4 : ℝ) ^ b) * (2 : ℝ) ^ ((2 * b : ℤ) - (s_lo : ℤ)) := hrew

/-- **Unconditional vanishing of `ubDiagTail`** along every constant ray `0 < θ < thetaOnePlus`
and every shrinking-margin parameter `κ > 0`. -/
theorem ubDiagTail_tendsto_zero_of_lt_thetaOnePlus {θ κ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < thetaOnePlus) (hκ : 0 < κ) :
    Tendsto (fun b : ℕ =>
      ubDiagTail (b + 1) (Nat.floor (θ * ((b + 1 : ℕ) : ℝ)))
        (Nat.ceil (2 * ((b + 1 : ℕ) : ℝ) - κ * Real.sqrt (((b + 1 : ℕ) : ℝ) * Real.log ((b + 2 : ℕ) : ℝ)))))
      atTop (nhds 0) := by
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set cθ : ℝ := 2 * Real.log 2 - (1 + θ) * Real.log 3
  have hcθ_pos : 0 < cθ := by
    have h1 : (1 + θ) * Real.log 3 < (1 + thetaOnePlus) * Real.log 3 :=
      mul_lt_mul_of_pos_right (by linarith) hl3_pos
    have h2 : (1 + thetaOnePlus) * Real.log 3 = 2 * Real.log 2 := by
      unfold thetaOnePlus; field_simp [hl3_pos.ne']; ring
    linarith
  have ht_sqrt_log_div : Tendsto (fun b : ℕ => Real.sqrt (Real.log ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop (nhds 0) := by
    have hlog_div : Tendsto (fun b : ℕ => Real.log ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero
        (fun b => div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b + 2))) (by positivity))
        (fun b => ?_)
        (tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))) :
          Tendsto (fun b : ℕ => 4 / Real.sqrt ((b + 1 : ℕ) : ℝ)) atTop (nhds 0))
      have hsq : Real.log ((b + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((b + 2 : ℕ) : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((b + 2 : ℕ) : ℝ)))
        rw [Real.log_sqrt (by positivity)] at h; linarith
      have hsr : Real.sqrt ((b + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((b + 1 : ℕ) : ℝ) := by
        have h1 := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : b + 2 ≤ 2 * (b + 1)) : ((b + 2 : ℕ) : ℝ) ≤ 2 * ((b + 1 : ℕ) : ℝ))
        rw [Real.sqrt_mul (by norm_num)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]) (Real.sqrt_nonneg _))
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))]
      exact (mul_le_mul_of_nonneg_right (by linarith : Real.log ((b + 2 : ℕ) : ℝ) ≤ 4 * Real.sqrt ((b + 1 : ℕ) : ℝ))
        (Real.sqrt_nonneg _)).trans_eq (by rw [mul_assoc, Real.mul_self_sqrt (by positivity)])
    have hcmp := (Real.continuous_sqrt.continuousAt.tendsto (x := (0 : ℝ))).comp hlog_div
    rw [Real.sqrt_zero] at hcmp; exact hcmp
  have ht_tail : Tendsto (fun b : ℕ => 2 * ((b + 2 : ℕ) : ℝ) ^ (-(κ ^ 2 / 4))) atTop (nhds 0) := by
    have hpow : Tendsto (fun b : ℕ => ((b + 2 : ℕ) : ℝ) ^ (-(κ ^ 2 / 4))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by positivity : 0 < κ ^ 2 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
    simpa using hpow.const_mul 2
  have ht_diag : Tendsto (fun b : ℕ => Real.sqrt ((4 / 3 : ℝ) * Real.exp (-(cθ / 2) * ((b + 1 : ℕ) : ℝ))))
      atTop (nhds 0) := by
    have he : Tendsto (fun b : ℕ => Real.exp (-(cθ / 2) * ((b + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
      have hi : Tendsto (fun b : ℕ => ((cθ / 2) * ((b + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) := by
        simpa only [one_div, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)).const_mul_atTop (by linarith : 0 < cθ / 2))
      exact squeeze_zero (fun _ => (Real.exp_pos _).le) (fun b => by
        rw [show -(cθ / 2) * ((b + 1 : ℕ) : ℝ) = -((cθ / 2) * ((b + 1 : ℕ) : ℝ)) by ring, Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ((cθ / 2) * ((b + 1 : ℕ) : ℝ))])) hi
    have hcmp := (Real.continuous_sqrt.continuousAt.tendsto (x := (0 : ℝ))).comp
      (by simpa only [mul_zero] using he.const_mul (4 / 3 : ℝ) :
        Tendsto (fun b : ℕ => (4 / 3 : ℝ) * Real.exp (-(cθ / 2) * ((b + 1 : ℕ) : ℝ))) atTop (nhds 0))
    simpa only [Real.sqrt_zero, Function.comp_def] using hcmp
  have hev1 : ∀ᶠ b : ℕ in atTop,
      κ * Real.sqrt (Real.log ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) ≤ 1 / 2 :=
    (show Tendsto (fun b : ℕ => κ * Real.sqrt (Real.log ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (nhds 0) by
      simpa only [mul_zero] using ht_sqrt_log_div.const_mul κ).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev2 : ∀ᶠ b : ℕ in atTop,
      κ * Real.log 2 * Real.sqrt (Real.log ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) ≤ cθ / 2 :=
    (show Tendsto (fun b : ℕ => κ * Real.log 2 * Real.sqrt (Real.log ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (nhds 0) by
      simpa only [mul_zero] using ht_sqrt_log_div.const_mul (κ * Real.log 2)).eventually
      (ge_mem_nhds (by linarith : (0 : ℝ) < cθ / 2))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => ubDiagTail_nonneg _ _ _) ?_
    (by simpa using ht_tail.add ht_diag)
  filter_upwards [hev1, hev2] with b hb1 hb2
  set b' : ℕ := b + 1
  set d : ℕ := Nat.floor (θ * (b' : ℝ))
  set δ : ℝ := κ * Real.sqrt ((b' : ℝ) * Real.log ((b + 2 : ℕ) : ℝ))
  set s_lo : ℕ := Nat.ceil (2 * (b' : ℝ) - δ)
  have hb'_pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast Nat.succ_pos b
  have hlog_nn : 0 ≤ Real.log ((b + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b + 2))
  have hδ_eq : δ = κ * Real.sqrt (Real.log ((b + 2 : ℕ) : ℝ) / (b' : ℝ)) * (b' : ℝ) := by
    dsimp [δ]
    rw [Real.sqrt_div hlog_nn, mul_assoc, div_mul_eq_mul_div,
      show Real.sqrt (Real.log ((b + 2 : ℕ) : ℝ)) * (b' : ℝ) / Real.sqrt (b' : ℝ) =
        Real.sqrt ((b' : ℝ) * Real.log ((b + 2 : ℕ) : ℝ)) by
          rw [Real.sqrt_mul hb'_pos.le]
          have hsr_pos : 0 < Real.sqrt (b' : ℝ) := Real.sqrt_pos.mpr hb'_pos
          field_simp [hsr_pos.ne']
          rw [Real.sq_sqrt hb'_pos.le]]
  have hδ_half : δ ≤ (b' : ℝ) / 2 := by rw [hδ_eq]; nlinarith
  have hslo_3b : 3 * b' ≤ 2 * s_lo := by
    have hreal : (3 * b' : ℝ) ≤ (2 * s_lo : ℝ) := by
      have hc : 2 * (b' : ℝ) - δ ≤ (s_lo : ℝ) := Nat.le_ceil _
      linarith
    exact_mod_cast hreal
  have hpt : negBinTailHalf b' s_lo ≤ ((b + 2 : ℕ) : ℝ) ^ (-(κ ^ 2 / 4)) := by
    have h0 := negBinTailHalf_shrinking_margin_le_rpow (b := b') (Nat.succ_pos b) hκ
    dsimp only at h0
    rwa [show b' + 1 = b + 2 by omega] at h0
  have hdeff : dEffUnnorm b' d s_lo ≤ (4 / 3 : ℝ) * Real.exp (-(cθ / 2) * (b' : ℝ)) := by
    refine (dEffUnnorm_elem_binomial_upper_bound (Nat.succ_pos b) hslo_3b).trans ?_
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h34 : ((3 : ℝ) ^ (b' + d) / (4 : ℝ) ^ b') * (2 : ℝ) ^ ((2 * b' : ℤ) - (s_lo : ℤ)) =
        Real.exp (((b' + d : ℕ) : ℝ) * Real.log 3 - (b' : ℝ) * (2 * Real.log 2) +
          (2 * (b' : ℝ) - (s_lo : ℝ)) * Real.log 2) := by
      have h4 : (4 : ℝ) ^ b' = Real.exp ((b' : ℝ) * (2 * Real.log 2)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← Real.rpow_natCast,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; push_cast; ring_nf
      have h3 : (3 : ℝ) ^ (b' + d) = Real.exp (((b' + d : ℕ) : ℝ) * Real.log 3) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]; ring_nf
      have h2z : (2 : ℝ) ^ ((2 * b' : ℤ) - (s_lo : ℤ)) = Real.exp ((2 * (b' : ℝ) - (s_lo : ℝ)) * Real.log 2) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; push_cast; ring_nf
      rw [h3, h4, h2z, ← Real.exp_sub, ← Real.exp_add]
    rw [h34]; apply Real.exp_le_exp.mpr
    have hd_le : (d : ℝ) ≤ θ * (b' : ℝ) := Nat.floor_le (by positivity)
    have hs_ge : 2 * (b' : ℝ) - δ ≤ (s_lo : ℝ) := Nat.le_ceil _
    have hδ_l2 : δ * Real.log 2 ≤ (cθ / 2) * (b' : ℝ) := by rw [hδ_eq]; nlinarith
    push_cast; nlinarith [hl3_pos, hl2_pos]
  unfold ubDiagTail
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hpt) (by norm_num))
    (Real.sqrt_le_sqrt (by rw [show -(cθ / 2 * ((b : ℝ) + 1)) = -(cθ / 2) * (b' : ℝ) by dsimp [b']; push_cast; ring]; exact hdeff))

/-! ## 5. Auxiliary Conditional Bridge (NOT a Closure Claim) -/

/-- **Auxiliary conditional implication (NOT a closure claim):** if on a finite space `α` with
typical window `W` the tail masses of `hPref` and `hBase` are bounded by `negBinTailHalf b s_lo`
and the window second-moment error splits as `dEffUnnorm b d s_lo + oTyp` with `oTyp ≤ 0`, then
`lpNorm 1 (hPref - hBase) ≤ ubDiagTail b d s_lo`. Proving `oTyp ≤ 0` unconditionally remains open. -/
theorem conditional_otyp_le_zero_l1_bridge {α : Type*} [Fintype α] [Nonempty α]
    (hPref hBase : α → ℝ) (W : Finset α) (b d s_lo : ℕ) (oTyp : ℝ)
    (hp_nn : ∀ x, 0 ≤ hPref x) (hb_nn : ∀ x, 0 ≤ hBase x)
    (htP : (∑ x ∈ Wᶜ, hPref x) / (Fintype.card α : ℝ) ≤ negBinTailHalf b s_lo)
    (htB : (∑ x ∈ Wᶜ, hBase x) / (Fintype.card α : ℝ) ≤ negBinTailHalf b s_lo)
    (hsm : (∑ x ∈ W, (hPref x - hBase x) ^ 2) / (Fintype.card α : ℝ) ≤ dEffUnnorm b d s_lo + oTyp)
    (h_otyp : oTyp ≤ 0) :
    lpNorm 1 (fun x => hPref x - hBase x) ≤ ubDiagTail b d s_lo :=
  (truncated_window_l1_cs_triangle_bound hPref hBase W hp_nn hb_nn htP htB).trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (by linarith)))

end

end CollatzAnalytic.ShrinkingMarginChernoffDiagTailBase

/- APAF Bioinformatics | ShrinkingMarginChernoffDiagTailBase.lean | Approved | 2026-12-29 -/
