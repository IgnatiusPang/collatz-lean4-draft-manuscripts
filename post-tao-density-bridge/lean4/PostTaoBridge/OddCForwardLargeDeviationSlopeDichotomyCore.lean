/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCForwardLargeDeviationBase

/-!
# Forward-Orbit `2`-Adic Large-Deviation Slope-Foil Dichotomy (`PT #312` Core)

Unconditional, zero-`PT #298`, zero-legacy-hub, zero-`MeasureTheory` forward-orbit theorems on
the common horizon `k = Nat.log 2 N / 3` (`N ≥ 16`, all odd `c ≥ 1`):

1. **`five_x_c_forward_escape_power_law`**: `T_{5,c}^k(x) > (1/4) x N^{1/48}` outside at most
   `2 N^{191/192}` odd `x ∈ [1, N]`.
2. **`five_x_c_window_no_dip`**: simultaneous no-dip bound `> (1/4) x N^{1/64}` across
   `k ∈ [Nat.log 2 N / 4, 2 * Nat.log 2 N / 5]` (`N ≥ 1024`).
3. **`five_x_c_bounded_step_full_basin_upper_bound`**: for every `B ≥ 1` and
   `N ≥ max 16 (4 * B^2)`, `#{odd x ∈ [1, N] : ∃ t ≤ k, T_{5,c}^t(x) ≤ B} ≤ (B + 1) N^{24/25}`
   (zero union bound over `t`, collapsing `∃ t ≤ k` via monotonicity of `syrValSumP`).
4. **`three_x_c_forward_contraction_power_law`**: `T_{3,c}^k(x) ≤ 2 x N^{-1/20} + 3 c N^{1/40}`
   outside at most `3 N^{119/120} + k N^{99/100}` odd `x ∈ [1, N]`.
5. **`forward_ld_slope_foil_power_law_dichotomy`**, **`pt312_nonvacuity_and_foil_witnesses`**,
   and principal bundle **`odd_c_forward_large_deviation_slope_dichotomy_core`**.

**Scope limit:** Bounds typical forward trajectories over the finite horizon
`k = ⌊log_2 N / 3⌋` only. Does not rule out zero-density divergent orbits or nontrivial
cycles of `3x + 1`, and does not close the Collatz conjecture or Wall 3 Q1.

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCForwardLargeDeviationSlopeDichotomyCore

open scoped BigOperators
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase

/-! ## 0. Real-Power & Base-2 Logarithm Helpers -/

private lemma two_rpow_le_rpow_of_pow_le {a : ℝ} {m n : ℕ} (ha : 0 ≤ a) (hn : 0 < n)
    (h : (2 : ℝ) ^ m ≤ a ^ n) : (2 : ℝ) ^ ((m : ℝ) / (n : ℝ)) ≤ a := by
  have h1 := rpow_le_rpow (by positivity) h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [← rpow_natCast (2 : ℝ) m, ← rpow_mul (by norm_num),
    ← rpow_natCast a n, ← rpow_mul ha, mul_one_div_cancel (by exact_mod_cast hn.ne'), rpow_one] at h1
  simpa [div_eq_mul_inv] using h1

private lemma rpow_le_two_rpow_neg_of_pow_le {a : ℝ} {m n : ℕ} (ha : 0 ≤ a) (hm : 0 < m)
    (h : a ^ m * (2 : ℝ) ^ n ≤ 1) : a ≤ (2 : ℝ) ^ (-((n : ℝ) / (m : ℝ))) := by
  have hle : a ^ m ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [rpow_neg (by norm_num), rpow_natCast, ← one_div, le_div_iff₀ (by positivity)]
    exact h
  have h1 := rpow_le_rpow (pow_nonneg ha m) hle (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rw [← rpow_natCast a m, ← rpow_mul ha, mul_one_div_cancel (by exact_mod_cast hm.ne'), rpow_one,
    ← rpow_mul (by norm_num)] at h1
  simpa [div_eq_mul_inv, neg_mul] using h1

private lemma log2_bounds {N : ℕ} (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 ∧
      Real.log (N : ℝ) / Real.log 2 < (Nat.log 2 N : ℝ) + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [le_div_iff₀ hlog2]
    simpa [Real.log_pow] using Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ N)
  · rw [div_lt_iff₀ hlog2]
    simpa [Real.log_pow] using Real.log_lt_log (by exact_mod_cast hN)
      (by exact_mod_cast Nat.lt_pow_succ_log_self (by omega) N : (N : ℝ) < (2 ^ (Nat.log 2 N + 1) : ℕ))

private lemma two_rpow_log2 {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ (Real.log (N : ℝ) / Real.log 2) = (N : ℝ) := by
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log (by exact_mod_cast hN)]

private lemma mul_rpow_neg_eq {N : ℕ} (hN : 1 ≤ N) {d : ℝ} :
    (N : ℝ) * (N : ℝ) ^ (-d) = (N : ℝ) ^ (1 - d) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-d) = (N : ℝ) ^ (1 + -d) := (rpow_add hNpos 1 (-d)).symm
  simpa [rpow_one, sub_eq_add_neg] using h1

private lemma two_rpow_neg_le_two_mul_rpow {N : ℕ} {a b : ℝ} (hN : 1 ≤ N)
    (he : Real.log (N : ℝ) / Real.log 2 * (-b) + 1 ≥ -a) :
    (2 : ℝ) ^ (-a) ≤ 2 * (N : ℝ) ^ (-b) := by
  rw [← two_rpow_log2 hN, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (Real.log (N : ℝ) / Real.log 2 * (-b)) =
      (2 : ℝ) ^ (1 + Real.log (N : ℝ) / Real.log 2 * (-b)) := by
    rw [rpow_add (by norm_num), rpow_one]
  rw [h2]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private lemma quarter_rpow_le_two_rpow {N : ℕ} {a b : ℝ} (hN : 1 ≤ N)
    (he : Real.log (N : ℝ) / Real.log 2 * b - 2 ≤ a) :
    (1 / 4 : ℝ) * (N : ℝ) ^ b ≤ (2 : ℝ) ^ a := by
  rw [← two_rpow_log2 hN, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) by norm_num, ← rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private lemma chernoff_lo_div (m k : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (∑ j ∈ Finset.range k, (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m ≤
      s * ((1 + s) / 2) ^ m * s⁻¹ ^ k := by
  have h := div_le_div_of_nonneg_right (binomial_lower_chernoff m k hs0 hs1)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
  refine h.trans_eq ?_
  rw [div_pow, inv_pow]
  field_simp [hs0.ne', (pow_pos hs0 k).ne']

private lemma chernoff_hi_div (m k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (∑ j ∈ Finset.Ico k (m + 1), (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m ≤
      ((1 + t) / 2) ^ m * t⁻¹ ^ k := by
  have ht0 : 0 < t := by linarith
  have h := div_le_div_of_nonneg_right (binomial_upper_chernoff m k ht)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
  refine h.trans_eq ?_
  rw [div_pow, inv_pow]
  field_simp [ht0.ne', (pow_pos ht0 k).ne']

private lemma rpow_pow_nat_mul {a : ℝ} (ha : 0 ≤ a) (m : ℕ) (e : ℝ) :
    (a ^ m) ^ e = a ^ ((m : ℝ) * e) := by
  rw [← rpow_natCast a m, ← rpow_mul ha]

private lemma rpow_pair_le_two_neg {a b : ℝ} {m n p q : ℕ} {e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (he : 0 ≤ e)
    (h : (a ^ m * b ^ n) ^ p * (2 : ℝ) ^ q ≤ 1) :
    a ^ ((m : ℝ) * e) * b ^ ((n : ℝ) * e) ≤ (2 : ℝ) ^ (-((q : ℝ) / (p : ℝ)) * e) := by
  have h1 := rpow_le_two_rpow_neg_of_pow_le (mul_nonneg (pow_nonneg ha m) (pow_nonneg hb n)) hp h
  have h2 := rpow_le_rpow (mul_nonneg (pow_nonneg ha m) (pow_nonneg hb n)) h1 he
  rw [mul_rpow (pow_nonneg ha m) (pow_nonneg hb n), rpow_pow_nat_mul ha, rpow_pow_nat_mul hb,
    ← rpow_mul (by norm_num)] at h2
  exact h2

private lemma two_pow_div_eq_inv {a b : ℕ} (hab : a ≤ b) :
    (2 : ℝ) ^ a / (2 : ℝ) ^ b = ((2 : ℝ) ^ (b - a))⁻¹ := by
  have heq : (2 : ℝ) ^ (b - a) * (2 : ℝ) ^ a = (2 : ℝ) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  rw [← heq]
  field_simp [show (2 : ℝ) ^ a ≠ 0 by positivity, show (2 : ℝ) ^ (b - a) ≠ 0 by positivity]

private lemma card_tail_le_mul {s : Finset ℕ} {N num den B : ℝ}
    (htail : (s.card : ℝ) ≤ N * num / den) (hratio : num / den ≤ B) (hN : 0 ≤ N) :
    (s.card : ℝ) ≤ B * N :=
  le_trans htail (by rw [mul_div_assoc]; exact le_trans (mul_le_mul_of_nonneg_left hratio hN) (by linarith))

/-! ## 1. `5x + c` Forward Power-Law Escape, No-Dip Window & Bounded-Step Full Basin -/

private lemma five_x_c_escape_at_k {c k N : ℕ} (hc_odd : c % 2 = 1) (hN : 16 ≤ N)
    (hk1 : 1 ≤ k) (hS0_le : (9 * k + 3) / 4 ≤ Nat.log 2 N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
        ((syrOddStepP 5 c)^[k] x : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 16))).card : ℝ) ≤
      (N : ℝ) * (2 : ℝ) ^ (-((k : ℝ) / 64)) := by
  set S0 := (9 * k + 3) / 4
  have hS0_ge_k : k ≤ S0 := by omega
  have hpow : 2 ^ S0 ≤ N := le_trans (Nat.pow_le_pow_right (by omega) hS0_le) (Nat.pow_log_le_self 2 (by omega))
  have hsub : (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ ((syrOddStepP 5 c)^[k] x : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 16)) ⊆
      (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ S0 ≤ syrValSumP 5 c x k) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; refine ⟨hx.1, hx.2.1, ?_⟩; by_contra hlt
    have haff : (2 : ℝ) ^ syrValSumP 5 c x k * ((syrOddStepP 5 c)^[k] x : ℝ) = (5 : ℝ) ^ k * x + syrTupleCP 5 c x k := by
      exact_mod_cast syr_affine_identity_general_p 5 c k x (by decide) hc_odd hx.2.1
    have hC_pos : 0 < syrTupleCP 5 c x k := by
      cases k with | zero => omega | succ _ => simp only [syrTupleCP]; exact Nat.add_pos_right _ (Nat.mul_pos (by omega) (by positivity))
    have h2S : (2 : ℝ) ^ syrValSumP 5 c x k ≤ (2 : ℝ) ^ ((9 * k : ℝ) / 4) := by
      rw [← rpow_natCast (2 : ℝ)]; refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (4 : ℝ) * (syrValSumP 5 c x k : ℝ) ≤ 9 * k := by exact_mod_cast (show 4 * syrValSumP 5 c x k ≤ 9 * k by omega)
      linarith
    have hbase : (2 : ℝ) ^ ((1 : ℝ) / 16) ≤ (5 : ℝ) / (2 : ℝ) ^ ((9 : ℝ) / 4) := by
      have h625 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (625 : ℝ) / 512 := two_rpow_le_rpow_of_pow_le (by norm_num) (by decide) (by norm_num : (2 : ℝ) ^ 1 ≤ ((625 : ℝ) / 512) ^ 4)
      have hpow4 : ((5 : ℝ) / (2 : ℝ) ^ ((9 : ℝ) / 4)) ^ 4 = (625 : ℝ) / 512 := by rw [div_pow, ← rpow_natCast ((2 : ℝ) ^ ((9 : ℝ) / 4)) 4, ← rpow_mul (by norm_num)]; norm_num
      have hq := rpow_le_rpow (by positivity) h625 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← rpow_mul (by norm_num), ← hpow4, ← rpow_natCast _ 4, ← rpow_mul (by positivity)] at hq; norm_num at hq; exact hq
    have hfac : (2 : ℝ) ^ ((k : ℝ) / 16) * (2 : ℝ) ^ ((9 * k : ℝ) / 4) ≤ (5 : ℝ) ^ k := by
      have hk_pow := pow_le_pow_left₀ (by positivity) hbase k
      rw [div_pow, ← rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 16)) k, ← rpow_mul (by norm_num), ← rpow_natCast ((2 : ℝ) ^ ((9 : ℝ) / 4)) k, ← rpow_mul (by norm_num), le_div_iff₀ (by positivity)] at hk_pow
      rwa [show (1 : ℝ) / 16 * k = (k : ℝ) / 16 by ring, show (9 : ℝ) / 4 * k = (9 * k : ℝ) / 4 by ring] at hk_pow
    have hmul1 := mul_le_mul h2S hx.2.2 (by positivity) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hfac (show (0 : ℝ) ≤ x by positivity)
    linarith [show (0 : ℝ) < (syrTupleCP 5 c x k : ℝ) by exact_mod_cast hC_pos]
  have htail := finite_N_prefix_stopping_upper_tail 5 c k S0 N (by decide) hc_odd hk1 hS0_ge_k hpow
  have hS0_low : (9 * k : ℝ) / 4 - 1 ≤ ((S0 - 1 : ℕ) : ℝ) := by
    have : 9 * (k : ℝ) ≤ 4 * (S0 : ℝ) := by exact_mod_cast (show 9 * k ≤ 4 * S0 by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ S0), Nat.cast_one]; linarith
  have hbase_le : ((9 : ℝ) / 10) ^ (S0 - 1) ≤ ((10 : ℝ) / 9) * ((9 : ℝ) / 10) ^ ((9 * k : ℝ) / 4) := by
    rw [← rpow_natCast ((9 : ℝ) / 10)]
    have h := rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num) hS0_low
    rw [sub_eq_add_neg, rpow_add (by norm_num), rpow_neg (by norm_num), rpow_one] at h; simpa [mul_comm] using h
  have hprod : ((9 : ℝ) / 10) ^ ((9 * k : ℝ) / 4) * ((5 : ℝ) / 4) ^ k ≤ (2 : ℝ) ^ (-((k : ℝ) / 64)) := by
    have h := rpow_pair_le_two_neg (a := (9 : ℝ) / 10) (b := (5 : ℝ) / 4) (m := 9) (n := 4) (p := 16) (q := 1) (e := (k : ℝ) / 4) (by norm_num) (by norm_num) (by decide) (by positivity) (by norm_num)
    push_cast at h; rwa [show (9 : ℝ) * ((k : ℝ) / 4) = (9 * k : ℝ) / 4 by ring, show (4 : ℝ) * ((k : ℝ) / 4) = k by ring, show -((1 : ℝ) / 16) * ((k : ℝ) / 4) = -((k : ℝ) / 64) by ring, rpow_natCast] at h
  have hch_div : (∑ j ∈ Finset.range k, (Nat.choose (S0 - 1) j : ℝ)) / (2 : ℝ) ^ (S0 - 1) ≤ (2 : ℝ) ^ (-((k : ℝ) / 64)) := by
    have hch := chernoff_lo_div (S0 - 1) k (s := (4 : ℝ) / 5) (by norm_num) (by norm_num); norm_num at hch
    exact le_trans hch (by nlinarith [hbase_le, hprod, show (0 : ℝ) ≤ ((5 : ℝ) / 4) ^ k by positivity, show (0 : ℝ) ≤ (2 : ℝ) ^ (-((k : ℝ) / 64)) by positivity])
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by simpa [mul_comm] using card_tail_le_mul htail hch_div (Nat.cast_nonneg _))

/-- Unconditional `5x + c` forward power-law escape on `k = Nat.log 2 N / 3` (`N ≥ 16`). -/
theorem five_x_c_forward_escape_power_law {c N : ℕ} (hc_odd : c % 2 = 1) (hN : 16 ≤ N) :
    let k := Nat.log 2 N / 3
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
        ((syrOddStepP 5 c)^[k] x : ℝ) ≤ (1 / 4 : ℝ) * (x : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 48))).card : ℝ) ≤
      2 * (N : ℝ) ^ ((191 : ℝ) / 192) := by
  intro k
  have hL : 4 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 4 ≤ N)
  have hk_lb : Real.log (N : ℝ) / Real.log 2 / 3 - 4 / 3 < (k : ℝ) := by
    have h1 : (Nat.log 2 N : ℝ) < 3 * (k : ℝ) + 3 := by exact_mod_cast (show Nat.log 2 N < 3 * k + 3 by omega)
    linarith [(log2_bounds (by omega : 1 ≤ N)).2]
  have hsub : (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
      ((syrOddStepP 5 c)^[k] x : ℝ) ≤ (1 / 4 : ℝ) * (x : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 48)) ⊆
      (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
        ((syrOddStepP 5 c)^[k] x : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 16)) := fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, hx.2.1, le_trans hx.2.2 ?_⟩
    have hf := quarter_rpow_le_two_rpow (by omega : 1 ≤ N) (a := (k : ℝ) / 16) (b := 1 / 48) (by linarith)
    nlinarith [show (0 : ℝ) ≤ x by positivity]
  have hcore := five_x_c_escape_at_k (c := c) (k := k) (N := N) hc_odd hN (by omega) (by omega)
  have hN_ub : (2 : ℝ) ^ (-((k : ℝ) / 64)) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 192) := by
    simpa [neg_div] using two_rpow_neg_le_two_mul_rpow (by omega : 1 ≤ N) (a := (k : ℝ) / 64) (b := 1 / 192) (by linarith)
  calc _ ≤ (N : ℝ) * (2 : ℝ) ^ (-((k : ℝ) / 64)) := le_trans (by exact_mod_cast Finset.card_le_card hsub) hcore
    _ ≤ (N : ℝ) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 192)) := by gcongr
    _ = 2 * ((N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 192)) := by ring
    _ = 2 * (N : ℝ) ^ ((191 : ℝ) / 192) := by rw [show -(1 : ℝ) / 192 = -(1 / 192 : ℝ) by ring, mul_rpow_neg_eq (by omega)]; norm_num

/-- Window no-dip corollary for `5x + c` over `k ∈ [Nat.log 2 N / 4, 2 * Nat.log 2 N / 5]` (`N ≥ 1024`). -/
theorem five_x_c_window_no_dip {c N : ℕ} (hc_odd : c % 2 = 1) (hN : 1024 ≤ N) :
    let k1 := Nat.log 2 N / 4
    let k2 := 2 * Nat.log 2 N / 5
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
        ∃ k ∈ Finset.Icc k1 k2,
          ((syrOddStepP 5 c)^[k] x : ℝ) ≤ (1 / 4 : ℝ) * (x : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 64))).card : ℝ) ≤
      2 * ((k2 - k1 + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((319 : ℝ) / 320) := by
  intro k1 k2
  have hL : 10 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 10 ≤ N)
  have hk1_lb : Real.log (N : ℝ) / Real.log 2 / 4 - 1 < (k1 : ℝ) := by
    have h1 : (Nat.log 2 N : ℝ) ≤ 4 * (k1 : ℝ) + 3 := by exact_mod_cast (show Nat.log 2 N ≤ 4 * k1 + 3 by omega)
    linarith [(log2_bounds (by omega : 1 ≤ N)).2]
  let badAt (k : ℕ) := (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
    ((syrOddStepP 5 c)^[k] x : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 16))
  have hsub : (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
      ∃ k ∈ Finset.Icc k1 k2,
        ((syrOddStepP 5 c)^[k] x : ℝ) ≤ (1 / 4 : ℝ) * (x : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 64)) ⊆
      (Finset.Icc k1 k2).biUnion badAt := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_biUnion, badAt] at hx ⊢
    obtain ⟨k, hk_mem, hle⟩ := hx.2.2
    have hk_ge : (k1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk_mem).1
    have hf := quarter_rpow_le_two_rpow (by omega : 1 ≤ N) (a := (k : ℝ) / 16) (b := 1 / 64) (by linarith)
    exact ⟨k, hk_mem, hx.1, hx.2.1, le_trans hle (by nlinarith [show (0 : ℝ) ≤ x by positivity])⟩
  have hper : ∀ k ∈ Finset.Icc k1 k2, ((badAt k).card : ℝ) ≤ 2 * (N : ℝ) ^ ((319 : ℝ) / 320) := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    have hk_ge : (k1 : ℝ) ≤ k := by exact_mod_cast h1
    have hcore := five_x_c_escape_at_k (c := c) (k := k) (N := N) hc_odd (by omega) (by omega) (by omega)
    have hN_ub : (2 : ℝ) ^ (-((k : ℝ) / 64)) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 320) := by
      simpa [neg_div] using two_rpow_neg_le_two_mul_rpow (by omega : 1 ≤ N) (a := (k : ℝ) / 64) (b := 1 / 320) (by linarith)
    calc ((badAt k).card : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (-((k : ℝ) / 64)) := hcore
      _ ≤ (N : ℝ) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 320)) := by gcongr
      _ = 2 * ((N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 320)) := by ring
      _ = 2 * (N : ℝ) ^ ((319 : ℝ) / 320) := by rw [show -(1 : ℝ) / 320 = -(1 / 320 : ℝ) by ring, mul_rpow_neg_eq (by omega)]; norm_num
  calc _ ≤ ∑ k ∈ Finset.Icc k1 k2, ((badAt k).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.Icc k1 k2, 2 * (N : ℝ) ^ ((319 : ℝ) / 320) := Finset.sum_le_sum hper
    _ = 2 * ((k2 - k1 + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((319 : ℝ) / 320) := by
          rw [Finset.sum_const, Nat.card_Icc, show k2 + 1 - k1 = k2 - k1 + 1 by omega, nsmul_eq_mul]; ring

/-- Unconditional `5x + c` bounded-step full-basin upper bound (zero union bound over `t`). -/
theorem five_x_c_bounded_step_full_basin_upper_bound {c B N : ℕ}
    (hc_odd : c % 2 = 1) (hB : 1 ≤ B) (hN : max 16 (4 * B ^ 2) ≤ N) :
    let k := Nat.log 2 N / 3
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
        ∃ t ≤ k, (syrOddStepP 5 c)^[t] x ≤ B)).card : ℝ) ≤
      (B + 1 : ℝ) * (N : ℝ) ^ ((24 : ℝ) / 25) := by
  intro k
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN4B : 4 * B ^ 2 ≤ N := le_trans (le_max_right _ _) hN
  set L := Nat.log 2 N
  have hL4 : 4 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 4 ≤ N)
  set bLog := Nat.log 2 B + 1
  have h2bLog_gt : B < 2 ^ bLog := Nat.lt_pow_succ_log_self (by omega) B
  have h2bLog_le : 2 ^ (bLog - 1) ≤ B := Nat.pow_log_le_self 2 (by omega)
  have h2bLog_leL : 2 * bLog ≤ L := by
    have hlt := lt_of_le_of_lt hN4B (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
    have hge : 2 ^ (2 * bLog) ≤ 4 * B ^ 2 := by
      have hp2 : (2 ^ (bLog - 1)) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left h2bLog_le 2
      have heq : 2 ^ (2 * bLog) = 4 * (2 ^ (bLog - 1)) ^ 2 := by
        have hb1 : 2 * bLog = 2 + 2 * (bLog - 1) := by
          have : 1 ≤ bLog := Nat.succ_le_succ (Nat.zero_le _); omega
        rw [hb1, pow_add, mul_comm 2 (bLog - 1), pow_mul]; norm_num
      rw [heq]; exact Nat.mul_le_mul_left 4 hp2
    have hlt2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hge hlt)
    omega
  set MB := 9 * L / 10
  set S0 := MB - bLog + 2
  have hpow_S0 : 2 ^ S0 ≤ N :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega : S0 ≤ L)) (Nat.pow_log_le_self 2 (by omega))
  have h2MB_le : (2 : ℝ) ^ MB ≤ (N : ℝ) ^ ((9 : ℝ) / 10) := by
    have h1 : (2 : ℝ) ^ MB ≤ (2 : ℝ) ^ ((9 * L : ℝ) / 10) := by
      rw [← rpow_natCast (2 : ℝ)]; refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (10 : ℝ) * MB ≤ 9 * L := by exact_mod_cast (show 10 * MB ≤ 9 * L by omega)
      linarith
    have h2 : (2 : ℝ) ^ ((9 * L : ℝ) / 10) ≤ (N : ℝ) ^ ((9 : ℝ) / 10) := by
      rw [← two_rpow_log2 (by omega : 1 ≤ N), ← rpow_mul (by norm_num)]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(log2_bounds (by omega : 1 ≤ N)).1])
    exact le_trans h1 h2
  let small : Finset ℕ := (Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧ (x : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 10))
  let large : Finset ℕ := (Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧ S0 ≤ syrValSumP 5 c x k)
  have hsub : (Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧ ∃ t ≤ k, (syrOddStepP 5 c)^[t] x ≤ B) ⊆ small ∪ large := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, small, large] at hx ⊢
    by_cases hsm : (x : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 10)
    · exact Or.inl ⟨hx.1, hx.2.1, hsm⟩
    · refine Or.inr ⟨hx.1, hx.2.1, ?_⟩; obtain ⟨t, htk, htB⟩ := hx.2.2
      have hN9_gt_B : (B : ℝ) < (N : ℝ) ^ ((9 : ℝ) / 10) := by
        have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
        have hpow := rpow_le_rpow (by positivity) (by exact_mod_cast hN4B : ((4 * B ^ 2 : ℕ) : ℝ) ≤ N) (by norm_num : (0 : ℝ) ≤ 9 / 10)
        have h1 : (B : ℝ) ≤ (B : ℝ) ^ ((9 : ℝ) / 5) := by
          conv_lhs => rw [← rpow_one (B : ℝ)]
          exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hB) (by norm_num)
        have h2 : (1 : ℝ) < (4 : ℝ) ^ ((9 : ℝ) / 10) := one_lt_rpow (by norm_num) (by norm_num)
        have hB_lt : (B : ℝ) < (4 * (B : ℝ) ^ 2) ^ ((9 : ℝ) / 10) := by
          rw [mul_rpow (by norm_num) (by positivity), ← rpow_natCast (B : ℝ) 2, ← rpow_mul hBpos.le]; norm_num; nlinarith
        exact lt_of_lt_of_le hB_lt (by simpa using hpow)
      have ht_pos : 1 ≤ t := by
        by_contra h0; have ht0 : t = 0 := by omega
        subst ht0; simp only [Function.iterate_zero, id_eq] at htB; linarith [show (x : ℝ) ≤ B by exact_mod_cast htB]
      have haff := syr_affine_identity_general_p 5 c t x (by decide) hc_odd hx.2.1
      have h5x : 5 * (x : ℝ) ≤ (2 : ℝ) ^ syrValSumP 5 c x t * B := by
        exact_mod_cast calc 5 * x ≤ 5 ^ t * x := Nat.mul_le_mul_right x (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ht_pos))
          _ ≤ 5 ^ t * x + syrTupleCP 5 c x t := Nat.le_add_right _ _
          _ = 2 ^ syrValSumP 5 c x t * (syrOddStepP 5 c)^[t] x := haff.symm
          _ ≤ 2 ^ syrValSumP 5 c x t * B := Nat.mul_le_mul_left _ htB
      have hMB_pow : (2 : ℝ) ^ (S0 - 1) * B < 2 * (2 : ℝ) ^ MB :=
        calc _ < (2 : ℝ) ^ (S0 - 1) * (2 : ℝ) ^ bLog := mul_lt_mul_of_pos_left (by exact_mod_cast h2bLog_gt) (by positivity)
          _ = (2 : ℝ) ^ (MB + 1) := by rw [← pow_add, show S0 - 1 + bLog = MB + 1 by omega]
          _ = 2 * (2 : ℝ) ^ MB := by rw [pow_succ']
      have hpow_lt : 2 ^ (S0 - 1) < 2 ^ syrValSumP 5 c x t := by
        exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (2 : ℝ) ^ (S0 - 1) * B < (2 : ℝ) ^ syrValSumP 5 c x t * B) (by exact_mod_cast (by omega : 0 ≤ B))
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
      exact le_trans (by omega : S0 ≤ syrValSumP 5 c x t) (syrValSumP_mono htk)
  have hsmall_le : (small.card : ℝ) ≤ (N : ℝ) ^ ((24 : ℝ) / 25) := by
    set Y := Nat.floor ((N : ℝ) ^ ((9 : ℝ) / 10))
    have hY_ge : 1 ≤ Y := Nat.le_floor (by simpa using one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N) (by norm_num : (0 : ℝ) ≤ 9 / 10))
    have hcard_nat : small.card ≤ (Y + 1) / 2 := by
      rw [← Finset.card_range ((Y + 1) / 2)]
      refine Finset.card_le_card_of_injOn (fun x : ℕ => (x - 1) / 2)
        (fun x hx => by simp only [Finset.mem_coe, small, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hx ⊢; have := Nat.le_floor hx.2.2; omega)
        (fun x1 hx1 x2 hx2 h => by simp only [Finset.mem_coe, small, Finset.mem_filter, Finset.mem_Icc] at hx1 hx2; dsimp only at h; omega)
    exact le_trans (by exact_mod_cast (show small.card ≤ Y by omega))
      (le_trans (Nat.floor_le (by positivity)) (rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)))
  have hlarge_le : (large.card : ℝ) ≤ (B : ℝ) * (N : ℝ) ^ ((24 : ℝ) / 25) := by
    have htail := finite_N_prefix_stopping_upper_tail 5 c k S0 N (by decide) hc_odd (by omega) (by omega) hpow_S0
    set tL := Real.log (N : ℝ) / Real.log 2
    have hS0_lb : (9 : ℝ) / 10 * tL - (bLog : ℝ) - 4 / 5 ≤ ((S0 - 1 : ℕ) : ℝ) := by
      have hMB_lb : 9 * (L : ℝ) ≤ 10 * MB + 9 := by exact_mod_cast (show 9 * L ≤ 10 * MB + 9 by omega)
      have hS_cast : ((S0 - 1 : ℕ) : ℝ) = (MB : ℝ) - (bLog : ℝ) + 1 := by
        rw [show S0 - 1 = MB - bLog + 1 by omega, Nat.cast_add, Nat.cast_sub (by omega : bLog ≤ MB), Nat.cast_one]
      rw [hS_cast]; linarith [(log2_bounds (by omega : 1 ≤ N)).2]
    have hk_ub : (k : ℝ) ≤ tL / 3 := by
      have h1 : (3 * k : ℝ) ≤ L := by exact_mod_cast (show 3 * k ≤ L by omega)
      linarith [(log2_bounds (by omega : 1 ≤ N)).1]
    have hB_fac : (3 : ℝ) / 5 * ((5 : ℝ) / 4) ^ bLog * ((5 : ℝ) / 4) ^ ((4 : ℝ) / 5) ≤ (B : ℝ) := by
      have hb_pow : ((5 : ℝ) / 4) ^ (bLog - 1) ≤ B := le_trans (by gcongr; norm_num : ((5 : ℝ) / 4) ^ (bLog - 1) ≤ (2 : ℝ) ^ (bLog - 1)) (by exact_mod_cast h2bLog_le)
      have hc_le1 : (3 : ℝ) / 4 * ((5 : ℝ) / 4) ^ ((4 : ℝ) / 5) ≤ 1 := by
        have h := rpow_le_rpow (by norm_num) (by norm_num : ((5 : ℝ) / 4) ^ 4 ≤ ((4 : ℝ) / 3) ^ 5) (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [rpow_pow_nat_mul (by norm_num), rpow_pow_nat_mul (by norm_num)] at h; push_cast at h; norm_num at h; linarith
      rw [show ((5 : ℝ) / 4) ^ bLog = (5 : ℝ) / 4 * ((5 : ℝ) / 4) ^ (bLog - 1) by conv_lhs => rw [show bLog = (bLog - 1) + 1 by omega, pow_succ']]
      exact (show (3 : ℝ) / 5 * ((5 : ℝ) / 4 * ((5 : ℝ) / 4) ^ (bLog - 1)) * ((5 : ℝ) / 4) ^ ((4 : ℝ) / 5) =
        ((3 : ℝ) / 4 * ((5 : ℝ) / 4) ^ ((4 : ℝ) / 5)) * ((5 : ℝ) / 4) ^ (bLog - 1) by ring) ▸
        (mul_le_mul hc_le1 hb_pow (by positivity) (by norm_num)).trans_eq (one_mul _)
    have hdeltaB : ((4 : ℝ) / 5) ^ ((9 : ℝ) / 10) * ((5 : ℝ) / 3) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 25) := by
      have h := rpow_pair_le_two_neg (a := (4 : ℝ) / 5) (b := (5 : ℝ) / 3) (m := 27) (n := 10) (p := 5) (q := 6) (e := (1 : ℝ) / 30) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
      push_cast at h; norm_num at h; simpa [neg_div] using h
    have h45 : ((4 : ℝ) / 5) ^ (S0 - 1) ≤
        ((5 : ℝ) / 4) ^ bLog * ((5 : ℝ) / 4) ^ ((4 : ℝ) / 5) * ((4 : ℝ) / 5) ^ ((9 : ℝ) / 10 * tL) := by
      rw [← rpow_natCast ((4 : ℝ) / 5)]
      have h := rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num) hS0_lb
      rw [sub_eq_add_neg, sub_eq_add_neg, rpow_add (by norm_num), rpow_add (by norm_num),
        rpow_neg (by norm_num), rpow_neg (by norm_num), rpow_natCast ((4 : ℝ) / 5) bLog,
        ← inv_pow, ← inv_rpow (by norm_num),
        show ((4 : ℝ) / 5)⁻¹ = 5 / 4 by norm_num] at h
      linarith
    have h53 : ((5 : ℝ) / 3) ^ k ≤ ((5 : ℝ) / 3) ^ (tL / 3) := by
      rw [← rpow_natCast ((5 : ℝ) / 3)]; exact rpow_le_rpow_of_exponent_le (by norm_num) hk_ub
    have hpow_tL : ((4 : ℝ) / 5) ^ ((9 : ℝ) / 10 * tL) * ((5 : ℝ) / 3) ^ (tL / 3) ≤ (N : ℝ) ^ (-(1 : ℝ) / 25) := by
      have h := rpow_le_rpow (by positivity) hdeltaB (by positivity : (0 : ℝ) ≤ tL)
      rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by norm_num),
        ← rpow_mul (by norm_num), ← rpow_mul (by norm_num)] at h
      have hN_eq : (2 : ℝ) ^ (-(1 : ℝ) / 25 * tL) = (N : ℝ) ^ (-(1 : ℝ) / 25) := by
        rw [mul_comm, rpow_mul (by norm_num), two_rpow_log2 (by omega : 1 ≤ N)]
      rw [hN_eq] at h
      simpa [mul_comm, div_eq_mul_inv] using h
    have hratio : (∑ j ∈ Finset.range k, (Nat.choose (S0 - 1) j : ℝ)) / (2 : ℝ) ^ (S0 - 1) ≤ (B : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 25) := by
      have hch := chernoff_lo_div (S0 - 1) k (s := (3 : ℝ) / 5) (by norm_num) (by norm_num); norm_num at hch
      calc _ ≤ (3 : ℝ) / 5 * ((4 : ℝ) / 5) ^ (S0 - 1) * ((5 : ℝ) / 3) ^ k := hch
        _ ≤ ((3 : ℝ) / 5 * ((5 : ℝ) / 4) ^ bLog * ((5 : ℝ) / 4) ^ ((4 : ℝ) / 5)) *
              (((4 : ℝ) / 5) ^ ((9 : ℝ) / 10 * tL) * ((5 : ℝ) / 3) ^ (tL / 3)) := by
              calc _ ≤ (3 : ℝ) / 5 * (((5 : ℝ) / 4) ^ bLog * ((5 : ℝ) / 4) ^ ((4 : ℝ) / 5) *
                      ((4 : ℝ) / 5) ^ ((9 : ℝ) / 10 * tL)) * ((5 : ℝ) / 3) ^ (tL / 3) := by gcongr
                _ = _ := by ring
        _ ≤ (B : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 25) := by gcongr
    calc (large.card : ℝ) ≤ (B : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 25) * N := card_tail_le_mul htail hratio (Nat.cast_nonneg _)
      _ = (B : ℝ) * ((N : ℝ) * (N : ℝ) ^ (-(1 / 25 : ℝ))) := by ring_nf
      _ = (B : ℝ) * (N : ℝ) ^ ((24 : ℝ) / 25) := by rw [mul_rpow_neg_eq (by omega)]; norm_num
  calc _ ≤ (small.card : ℝ) + (large.card : ℝ) := by exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    _ ≤ (N : ℝ) ^ ((24 : ℝ) / 25) + (B : ℝ) * (N : ℝ) ^ ((24 : ℝ) / 25) := add_le_add hsmall_le hlarge_le
    _ = (B + 1 : ℝ) * (N : ℝ) ^ ((24 : ℝ) / 25) := by ring

/-! ## 2. `3x + c` Matching Forward Contraction (`k = Nat.log 2 N / 3`) -/

private lemma three_x_c_good_bound {c k N x : ℕ} (hc_odd : c % 2 = 1) (hx_odd : x % 2 = 1)
    (hN : 16 ≤ N)
    (hmult : (3 : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 20))
    (hsuf : ∀ r ∈ Finset.Icc 1 k,
      (7 : ℝ) / 4 * (r : ℝ) - Real.log (N : ℝ) / Real.log 2 / 40 ≤
        ((syrValSumP 3 c x k - syrValSumP 3 c x (k - r) : ℕ) : ℝ)) :
    ((syrOddStepP 3 c)^[k] x : ℝ) ≤
      2 * (x : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 20) + 3 * (c : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) := by
  set tL := Real.log (N : ℝ) / Real.log 2
  have haff : (2 : ℝ) ^ syrValSumP 3 c x k * ((syrOddStepP 3 c)^[k] x : ℝ) =
      (3 : ℝ) ^ k * (x : ℝ) + (syrTupleCP 3 c x k : ℝ) := by
    exact_mod_cast syr_affine_identity_general_p 3 c k x (by decide) hc_odd hx_odd
  have hrho9 : (3 : ℝ) / (2 : ℝ) ^ ((7 : ℝ) / 4) ≤ (9 : ℝ) / 10 := by
    have hpow4 : ((3 : ℝ) / (2 : ℝ) ^ ((7 : ℝ) / 4)) ^ 4 = (81 : ℝ) / 128 := by
      rw [div_pow, ← rpow_natCast ((2 : ℝ) ^ ((7 : ℝ) / 4)) 4, ← rpow_mul (by norm_num)]; norm_num
    have h := rpow_le_rpow (by positivity)
      (by rw [hpow4]; norm_num : ((3 : ℝ) / (2 : ℝ) ^ ((7 : ℝ) / 4)) ^ 4 ≤ ((9 : ℝ) / 10) ^ 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [rpow_pow_nat_mul (by positivity), rpow_pow_nat_mul (by norm_num)] at h
    push_cast at h; norm_num at h; exact h
  have hadd : (syrTupleCP 3 c x k : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x k ≤
      3 * (c : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) := by
    have hsum_eq : (syrTupleCP 3 c x k : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x k =
        (c : ℝ) * ∑ r ∈ Finset.range k,
          (3 : ℝ) ^ r / (2 : ℝ) ^ (syrValSumP 3 c x k - syrValSumP 3 c x (k - (r + 1))) := by
      rw [syrTupleCP_eq_sum, Nat.cast_mul, Nat.cast_sum, mul_div_assoc, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      have hle := syrValSumP_mono (p := 3) (c := c) (x := x) (Nat.sub_le k (r + 1))
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
        show k - 1 - r = k - (r + 1) by omega, mul_div_assoc, two_pow_div_eq_inv hle, div_eq_mul_inv]
    have hterm : ∀ r ∈ Finset.range k,
        (3 : ℝ) ^ r / (2 : ℝ) ^ (syrValSumP 3 c x k - syrValSumP 3 c x (k - (r + 1))) ≤
          (1 / 3 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) * ((9 : ℝ) / 10) ^ (r + 1) := fun r hr => by
      have hlow := hsuf (r + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩)
      have h2pow : (2 : ℝ) ^ ((7 : ℝ) / 4 * ((r + 1 : ℕ) : ℝ) - tL / 40) ≤
          (2 : ℝ) ^ (syrValSumP 3 c x k - syrValSumP 3 c x (k - (r + 1))) := by
        rw [← rpow_natCast (2 : ℝ)]; exact rpow_le_rpow_of_exponent_le (by norm_num) hlow
      calc _ ≤ (3 : ℝ) ^ r / (2 : ℝ) ^ ((7 : ℝ) / 4 * ((r + 1 : ℕ) : ℝ) - tL / 40) := by gcongr
        _ = (1 / 3 : ℝ) * (2 : ℝ) ^ (tL / 40) * ((3 : ℝ) / (2 : ℝ) ^ ((7 : ℝ) / 4)) ^ (r + 1) := by
              rw [sub_eq_add_neg, rpow_add (by norm_num), rpow_neg (by norm_num), div_eq_mul_inv,
                mul_inv, inv_inv, div_pow, ← rpow_natCast ((2 : ℝ) ^ ((7 : ℝ) / 4)) (r + 1),
                ← rpow_mul (by norm_num), pow_succ']
              ring
        _ = (1 / 3 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) * ((3 : ℝ) / (2 : ℝ) ^ ((7 : ℝ) / 4)) ^ (r + 1) := by
              rw [show tL / 40 = tL * ((1 : ℝ) / 40) by ring, rpow_mul (by norm_num), two_rpow_log2 (by omega)]
        _ ≤ (1 / 3 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) * ((9 : ℝ) / 10) ^ (r + 1) := by
              gcongr
    have hgeom : ∑ r ∈ Finset.range k, ((9 : ℝ) / 10) ^ (r + 1) ≤ 9 := by
      have h1 : ∑ r ∈ Finset.range k, ((9 : ℝ) / 10) ^ (r + 1) = ∑ a ∈ Finset.Icc 1 k, ((9 : ℝ) / 10) ^ a :=
        Finset.sum_bij (fun r _ => r + 1)
          (fun r hr => by simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun a ha => by simp only [Finset.mem_range, Finset.mem_Icc] at ha ⊢; exact ⟨a - 1, by omega, by omega⟩)
          (fun _ _ => rfl)
      rw [h1]; linarith [geom_Icc_sum_le (M := k) (q := (9 : ℝ) / 10) (by norm_num) (by norm_num)]
    rw [hsum_eq]
    calc _ ≤ (c : ℝ) * ∑ r ∈ Finset.range k, ((1 / 3 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) * ((9 : ℝ) / 10) ^ (r + 1)) := by
              gcongr with r hr; exact hterm r hr
      _ = (c : ℝ) * ((1 / 3 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40)) * ∑ r ∈ Finset.range k, ((9 : ℝ) / 10) ^ (r + 1) := by
              rw [← Finset.mul_sum]; ring
      _ ≤ (c : ℝ) * ((1 / 3 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40)) * 9 := by gcongr
      _ = 3 * (c : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) := by ring
  have hxk_eq : ((syrOddStepP 3 c)^[k] x : ℝ) =
      (3 : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k * x + (syrTupleCP 3 c x k : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x k := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ syrValSumP 3 c x k := by positivity
    field_simp [hpos.ne']; linarith
  have hm := mul_le_mul_of_nonneg_right hmult (show (0 : ℝ) ≤ x by positivity)
  linarith

/-- Unconditional `3x + c` forward power-law contraction on `k = Nat.log 2 N / 3` (`N ≥ 16`). -/
theorem three_x_c_forward_contraction_power_law {c N : ℕ} (hc_odd : c % 2 = 1) (hN : 16 ≤ N) :
    let k := Nat.log 2 N / 3
    (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
        2 * (x : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 20) + 3 * (c : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) <
          ((syrOddStepP 3 c)^[k] x : ℝ))).card : ℝ) ≤
      3 * (N : ℝ) ^ ((119 : ℝ) / 120) + (k : ℝ) * (N : ℝ) ^ ((99 : ℝ) / 100) := by
  intro k
  set L := Nat.log 2 N
  have hL4 : 4 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 4 ≤ N)
  have hk1 : 1 ≤ k := by omega
  set S0 := (7 * k + 3) / 4
  set Shi := L
  have hpow_S0 : 2 ^ S0 ≤ N :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega : S0 ≤ L)) (Nat.pow_log_le_self 2 (by omega))
  have hpow_Shi : 2 ^ Shi ≤ N := Nat.pow_log_le_self 2 (by omega)
  set tL := Real.log (N : ℝ) / Real.log 2
  have hlog := log2_bounds (by omega : 1 ≤ N)
  have hk_lb : tL / 3 - 4 / 3 < (k : ℝ) := by
    have h1 : (L : ℝ) < 3 * (k : ℝ) + 3 := by exact_mod_cast (show L < 3 * k + 3 by omega)
    linarith [hlog.2]
  let Blo := (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP 3 c x k < S0)
  let Bhi := (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ Shi ≤ syrValSumP 3 c x k)
  let Er (r : ℕ) := (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP 3 c x k < Shi ∧
    ((syrValSumP 3 c x k - syrValSumP 3 c x (k - r) : ℕ) : ℝ) < (7 : ℝ) / 4 * (r : ℝ) - tL / 40)
  have hmult_k : ∀ x, S0 ≤ syrValSumP 3 c x k →
      (3 : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 20) := fun x hSk => by
    have hSk_r : (7 : ℝ) / 4 * (k : ℝ) ≤ (syrValSumP 3 c x k : ℝ) := by
      have h1 : 7 * (k : ℝ) ≤ 4 * (S0 : ℝ) := by exact_mod_cast (show 7 * k ≤ 4 * S0 by omega)
      have h2 : (S0 : ℝ) ≤ (syrValSumP 3 c x k : ℝ) := by exact_mod_cast hSk
      linarith
    have h81 : (81 : ℝ) / 128 ≤ (2 : ℝ) ^ (-(3 : ℝ) / 5) := by
      simpa [neg_div] using rpow_le_two_rpow_neg_of_pow_le (a := (81 : ℝ) / 128) (m := 5) (n := 3)
        (by norm_num) (by decide) (by norm_num)
    have h1 : (3 : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k ≤ ((81 : ℝ) / 128) ^ ((k : ℝ) / 4) := by
      have h2le : (2 : ℝ) ^ ((7 : ℝ) / 4 * (k : ℝ)) ≤ (2 : ℝ) ^ syrValSumP 3 c x k := by
        rw [← rpow_natCast (2 : ℝ)]; exact rpow_le_rpow_of_exponent_le (by norm_num) hSk_r
      calc _ ≤ (3 : ℝ) ^ k / (2 : ℝ) ^ ((7 : ℝ) / 4 * (k : ℝ)) := by gcongr
        _ = ((81 : ℝ) / 128) ^ ((k : ℝ) / 4) := by
              have h3 : (3 : ℝ) ^ k = (81 : ℝ) ^ ((k : ℝ) / 4) := by
                rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num, rpow_pow_nat_mul (by norm_num)]
                push_cast; rw [show (4 : ℝ) * ((k : ℝ) / 4) = k by ring, rpow_natCast]
              have h2 : (2 : ℝ) ^ ((7 : ℝ) / 4 * (k : ℝ)) = (128 : ℝ) ^ ((k : ℝ) / 4) := by
                rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, rpow_pow_nat_mul (by norm_num)]
                push_cast; congr 1; ring
              rw [h3, h2, ← div_rpow (by norm_num) (by norm_num)]
    have h2 : ((81 : ℝ) / 128) ^ ((k : ℝ) / 4) ≤ (2 : ℝ) ^ (-(3 : ℝ) / 20 * (k : ℝ)) := by
      have h := rpow_le_rpow (by norm_num) h81 (by positivity : (0 : ℝ) ≤ (k : ℝ) / 4)
      rw [← rpow_mul (by norm_num)] at h
      simpa [show (-(3 : ℝ) / 5) * ((k : ℝ) / 4) = -(3 : ℝ) / 20 * (k : ℝ) by ring] using h
    have h3 := two_rpow_neg_le_two_mul_rpow (by omega : 1 ≤ N) (a := (3 : ℝ) / 20 * (k : ℝ)) (b := 1 / 20) (by linarith)
    exact le_trans h1 (le_trans h2 (by simpa [neg_mul, neg_div] using h3))
  have hsub : (Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
      2 * (x : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 20) + 3 * (c : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) <
        ((syrOddStepP 3 c)^[k] x : ℝ)) ⊆ Blo ∪ Bhi ∪ (Finset.Icc 1 k).biUnion Er := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hnot
    have hSk_ge : S0 ≤ syrValSumP 3 c x k := by
      by_contra h; exact hnot.1.1 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hx.1, hx.2.1, by omega⟩)
    have hSk_lt : syrValSumP 3 c x k < Shi := by
      by_contra h; exact hnot.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hx.1, hx.2.1, by omega⟩)
    have hsuf : ∀ r ∈ Finset.Icc 1 k,
        (7 : ℝ) / 4 * (r : ℝ) - tL / 40 ≤ ((syrValSumP 3 c x k - syrValSumP 3 c x (k - r) : ℕ) : ℝ) :=
      fun r hr => by
        by_contra hlt
        exact hnot.2 r hr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hx.1, hx.2.1, hSk_lt, by linarith⟩)
    have hgood := three_x_c_good_bound (c := c) (k := k) (N := N) (x := x) hc_odd hx.2.1 hN (hmult_k x hSk_ge) hsuf
    linarith [hx.2.2]
  have hBlo_le : (Blo.card : ℝ) ≤ 2 * (N : ℝ) ^ ((119 : ℝ) / 120) := by
    have htail := finite_N_prefix_stopping_lower_tail 3 c k S0 N (by decide) hc_odd hk1 (by omega) hpow_S0
    have hS0_ub : ((S0 - 1 : ℕ) : ℝ) ≤ (7 : ℝ) / 4 * k := by
      have : (4 : ℝ) * ((S0 - 1 : ℕ) : ℝ) ≤ 7 * k := by exact_mod_cast (show 4 * (S0 - 1) ≤ 7 * k by omega)
      linarith
    have hprod : ((7 : ℝ) / 6) ^ ((7 : ℝ) / 4 * k) * ((3 : ℝ) / 4) ^ k ≤ (2 : ℝ) ^ (-((k : ℝ) / 40)) := by
      have h := rpow_pair_le_two_neg (a := (7 : ℝ) / 6) (b := (3 : ℝ) / 4) (m := 7) (n := 4) (p := 10) (q := 1) (e := (k : ℝ) / 4) (by norm_num) (by norm_num) (by decide) (by positivity) (by norm_num)
      push_cast at h; rwa [show (7 : ℝ) * ((k : ℝ) / 4) = (7 : ℝ) / 4 * k by ring, show (4 : ℝ) * ((k : ℝ) / 4) = k by ring, show -((1 : ℝ) / 10) * ((k : ℝ) / 4) = -((k : ℝ) / 40) by ring, rpow_natCast] at h
    have hN_ub : (2 : ℝ) ^ (-((k : ℝ) / 40)) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 120) := by
      simpa [neg_div] using two_rpow_neg_le_two_mul_rpow (by omega : 1 ≤ N) (a := (k : ℝ) / 40) (b := 1 / 120) (by linarith)
    have h76 : ((7 : ℝ) / 6) ^ (S0 - 1) ≤ ((7 : ℝ) / 6) ^ ((7 : ℝ) / 4 * k) := by rw [← rpow_natCast ((7 : ℝ) / 6)]; exact rpow_le_rpow_of_exponent_le (by norm_num) hS0_ub
    have hratio : (∑ j ∈ Finset.Ico k S0, (Nat.choose (S0 - 1) j : ℝ)) / (2 : ℝ) ^ (S0 - 1) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 120) := by
      rw [show Finset.Ico k S0 = Finset.Ico k ((S0 - 1) + 1) by congr 1; omega]
      have hch := chernoff_hi_div (S0 - 1) k (t := (4 : ℝ) / 3) (by norm_num); norm_num at hch
      exact le_trans hch (le_trans (by gcongr) (le_trans hprod hN_ub))
    calc (Blo.card : ℝ) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 120) * N := card_tail_le_mul htail hratio (Nat.cast_nonneg _)
      _ = 2 * ((N : ℝ) * (N : ℝ) ^ (-(1 / 120 : ℝ))) := by ring_nf
      _ = 2 * (N : ℝ) ^ ((119 : ℝ) / 120) := by rw [mul_rpow_neg_eq (by omega)]; norm_num
  have hBhi_le : (Bhi.card : ℝ) ≤ (N : ℝ) ^ ((119 : ℝ) / 120) := by
    have htail := finite_N_prefix_stopping_upper_tail 3 c k Shi N (by decide) hc_odd hk1 (by omega) hpow_Shi
    have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((L : ℝ) / 3) := by
      rw [← rpow_natCast (2 : ℝ)]; have : (3 * k : ℝ) ≤ L := by exact_mod_cast (show 3 * k ≤ L by omega)
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h34 : ((3 : ℝ) / 4) ^ (Shi - 1) = (4 : ℝ) / 3 * ((3 : ℝ) / 4) ^ L := by
      calc _ = (4 : ℝ) / 3 * (((3 : ℝ) / 4) ^ (Shi - 1) * (3 / 4)) := by ring
        _ = (4 : ℝ) / 3 * ((3 : ℝ) / 4) ^ ((Shi - 1) + 1) := by rw [pow_succ]
        _ = _ := by rw [show (Shi - 1) + 1 = L by omega]
    have hprod : ((3 : ℝ) / 4) ^ L * (2 : ℝ) ^ ((L : ℝ) / 3) ≤ (2 : ℝ) ^ (-((L : ℝ) / 15)) := by
      have h := rpow_pair_le_two_neg (a := (3 : ℝ) / 4) (b := (2 : ℝ)) (m := 3) (n := 1) (p := 5) (q := 1) (e := (L : ℝ) / 3) (by norm_num) (by norm_num) (by decide) (by positivity) (by norm_num)
      push_cast at h; rwa [show (3 : ℝ) * ((L : ℝ) / 3) = L by ring, show (1 : ℝ) * ((L : ℝ) / 3) = (L : ℝ) / 3 by ring, show -((1 : ℝ) / 5) * ((L : ℝ) / 3) = -((L : ℝ) / 15) by ring, rpow_natCast] at h
    have hcoef : (2 : ℝ) / 3 * (2 : ℝ) ^ ((1 : ℝ) / 15) ≤ 1 := by linarith [two_rpow_le_rpow_of_pow_le (a := (3 : ℝ) / 2) (m := 1) (n := 15) (by norm_num) (by decide) (by norm_num)]
    have hN_ub : (2 : ℝ) / 3 * (2 : ℝ) ^ (-((L : ℝ) / 15)) ≤ (N : ℝ) ^ (-(1 : ℝ) / 15) := by
      rw [← two_rpow_log2 (by omega : 1 ≤ N), ← rpow_mul (by norm_num)]
      have h1 : (2 : ℝ) ^ (-((L : ℝ) / 15)) ≤ (2 : ℝ) ^ ((1 : ℝ) / 15) * (2 : ℝ) ^ (tL * (-(1 : ℝ) / 15)) := by rw [← rpow_add (by norm_num)]; exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hlog.2])
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (tL * (-(1 : ℝ) / 15)) by positivity]
    have hratio : (∑ j ∈ Finset.range k, (Nat.choose (Shi - 1) j : ℝ)) / (2 : ℝ) ^ (Shi - 1) ≤ (N : ℝ) ^ (-(1 : ℝ) / 120) := by
      have hch := chernoff_lo_div (Shi - 1) k (s := (1 : ℝ) / 2) (by norm_num) (by norm_num); norm_num at hch
      calc _ ≤ (1 : ℝ) / 2 * ((3 : ℝ) / 4) ^ (Shi - 1) * (2 : ℝ) ^ k := hch
        _ = (2 : ℝ) / 3 * (((3 : ℝ) / 4) ^ L * (2 : ℝ) ^ k) := by rw [h34]; ring
        _ ≤ (2 : ℝ) / 3 * (2 : ℝ) ^ (-((L : ℝ) / 15)) := by gcongr; exact le_trans (by gcongr) hprod
        _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 15) := hN_ub
        _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 120) := rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    calc (Bhi.card : ℝ) ≤ (N : ℝ) ^ (-(1 : ℝ) / 120) * N := card_tail_le_mul htail hratio (Nat.cast_nonneg _)
      _ = (N : ℝ) * (N : ℝ) ^ (-(1 / 120 : ℝ)) := by ring_nf
      _ = (N : ℝ) ^ ((119 : ℝ) / 120) := by rw [mul_rpow_neg_eq (by omega)]; norm_num
  have hEr_le : ∀ r ∈ Finset.Icc 1 k, ((Er r).card : ℝ) ≤ (N : ℝ) ^ ((99 : ℝ) / 100) := fun r hr => by
    have h1 := finite_N_suffix_tail_bound (p := 3) (c := c) (k := k) (r := r) (Shi := Shi) (N := N) (u := (4 : ℝ) / 3) (M := (7 : ℝ) / 4 * r - tL / 40) (by decide) hc_odd (Finset.mem_Icc.mp hr).2 hpow_Shi (by norm_num)
    have hmgf : ((4 : ℝ) / 3) ^ ((7 : ℝ) / 4 * r) * ((3 : ℝ) / 5) ^ r ≤ 1 := by
      have h := rpow_le_rpow (by positivity) (by norm_num : ((4 : ℝ) / 3) ^ 7 * ((3 : ℝ) / 5) ^ 4 ≤ 1) (by positivity : (0 : ℝ) ≤ (r : ℝ) / 4)
      rw [mul_rpow (by positivity) (by positivity), rpow_pow_nat_mul (by norm_num), rpow_pow_nat_mul (by norm_num), one_rpow] at h; push_cast at h
      rwa [show (7 : ℝ) * ((r : ℝ) / 4) = (7 : ℝ) / 4 * r by ring, show (4 : ℝ) * ((r : ℝ) / 4) = r by ring, rpow_natCast] at h
    have htail_r : ((4 : ℝ) / 3) ^ (-(tL / 40)) ≤ (N : ℝ) ^ (-(1 : ℝ) / 100) := by
      have h34 : (3 : ℝ) / 4 ≤ (2 : ℝ) ^ (-(2 : ℝ) / 5) := by simpa [neg_div] using rpow_le_two_rpow_neg_of_pow_le (a := (3 : ℝ) / 4) (m := 5) (n := 2) (by norm_num) (by decide) (by norm_num)
      have h := rpow_le_rpow (by norm_num) h34 (by positivity : (0 : ℝ) ≤ tL / 40)
      rw [← rpow_mul (by norm_num), show (-(2 : ℝ) / 5) * (tL / 40) = tL * (-(1 : ℝ) / 100) by ring, rpow_mul (by norm_num), two_rpow_log2 (by omega)] at h
      rwa [show ((4 : ℝ) / 3) ^ (-(tL / 40)) = ((3 : ℝ) / 4) ^ (tL / 40) by rw [rpow_neg (by norm_num), ← inv_rpow (by norm_num)]; norm_num]
    rw [show (2 * ((4 : ℝ) / 3) - 1)⁻¹ = (3 : ℝ) / 5 by norm_num] at h1
    calc ((Er r).card : ℝ)
        ≤ (N : ℝ) * (((4 : ℝ) / 3) ^ ((7 : ℝ) / 4 * r) * ((3 : ℝ) / 5) ^ r) * ((4 : ℝ) / 3) ^ (-(tL / 40)) := by
            have h1' := h1; rw [sub_eq_add_neg, rpow_add (by norm_num)] at h1'; exact le_trans h1' (le_of_eq (by ring))
      _ ≤ (N : ℝ) * 1 * (N : ℝ) ^ (-(1 : ℝ) / 100) := by gcongr
      _ = (N : ℝ) ^ ((99 : ℝ) / 100) := by rw [mul_one, show -(1 : ℝ) / 100 = -(1 / 100 : ℝ) by ring, mul_rpow_neg_eq (by omega)]; norm_num
  have hcard_sub : ((Blo ∪ Bhi ∪ (Finset.Icc 1 k).biUnion Er).card : ℝ) ≤
      (Blo.card : ℝ) + (Bhi.card : ℝ) + ∑ r ∈ Finset.Icc 1 k, ((Er r).card : ℝ) := by
    have h1 : (Blo ∪ Bhi ∪ (Finset.Icc 1 k).biUnion Er).card ≤
        Blo.card + Bhi.card + ((Finset.Icc 1 k).biUnion Er).card :=
      le_trans (Finset.card_union_le (Blo ∪ Bhi) _) (Nat.add_le_add_right (Finset.card_union_le Blo Bhi) _)
    exact_mod_cast le_trans h1 (Nat.add_le_add_left Finset.card_biUnion_le _)
  calc _ ≤ (Blo.card : ℝ) + (Bhi.card : ℝ) + ∑ r ∈ Finset.Icc 1 k, ((Er r).card : ℝ) :=
          le_trans (by exact_mod_cast Finset.card_le_card hsub) hcard_sub
    _ ≤ 2 * (N : ℝ) ^ ((119 : ℝ) / 120) + (N : ℝ) ^ ((119 : ℝ) / 120) +
          ∑ _r ∈ Finset.Icc 1 k, (N : ℝ) ^ ((99 : ℝ) / 100) :=
          add_le_add (add_le_add hBlo_le hBhi_le) (Finset.sum_le_sum hEr_le)
    _ = 3 * (N : ℝ) ^ ((119 : ℝ) / 120) + (k : ℝ) * (N : ℝ) ^ ((99 : ℝ) / 100) := by
          simp [Finset.sum_const, Nat.card_Icc]; ring

/-! ## 3. Unified `(1/12) N^{17/240}` Slope-Foil Dichotomy & Witnesses -/

/-- Unified forward slope-foil power-law dichotomy on `[3 c N^{3/40}, N]` (`N ≥ 16`). -/
theorem forward_ld_slope_foil_power_law_dichotomy {c N : ℕ}
    (hc_odd : c % 2 = 1) (hN : 16 ≤ N) :
    let k := Nat.log 2 N / 3
    (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
        3 * (c : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 40) ≤ (x : ℝ) ∧
        ((syrOddStepP 5 c)^[k] x : ℝ) ≤
          (1 / 12 : ℝ) * (N : ℝ) ^ ((17 : ℝ) / 240) * ((syrOddStepP 3 c)^[k] x : ℝ))).card : ℝ) ≤
      2 * (N : ℝ) ^ ((191 : ℝ) / 192) +
        (3 * (N : ℝ) ^ ((119 : ℝ) / 120) + (k : ℝ) * (N : ℝ) ^ ((99 : ℝ) / 100)) := by
  intro k
  let bad5 : Finset ℕ := (Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
    ((syrOddStepP 5 c)^[k] x : ℝ) ≤ (1 / 4 : ℝ) * (x : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 48))
  let bad3 : Finset ℕ := (Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
    2 * (x : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 20) + 3 * (c : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) <
      ((syrOddStepP 3 c)^[k] x : ℝ))
  have hsub : (Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
      3 * (c : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 40) ≤ (x : ℝ) ∧
      ((syrOddStepP 5 c)^[k] x : ℝ) ≤
        (1 / 12 : ℝ) * (N : ℝ) ^ ((17 : ℝ) / 240) * ((syrOddStepP 3 c)^[k] x : ℝ)) ⊆ bad5 ∪ bad3 := by
    intro x hx; by_contra hnot
    simp only [Finset.mem_filter] at hx
    simp only [Finset.mem_union, not_or] at hnot
    have h5 : (1 / 4 : ℝ) * (x : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 48) < ((syrOddStepP 5 c)^[k] x : ℝ) := by
      by_contra h; exact hnot.1 (Finset.mem_filter.mpr ⟨hx.1, hx.2.1, by linarith⟩)
    have h3 : ((syrOddStepP 3 c)^[k] x : ℝ) ≤
        2 * (x : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 20) + 3 * (c : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) := by
      by_contra h; exact hnot.2 (Finset.mem_filter.mpr ⟨hx.1, hx.2.1, by linarith⟩)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
    have hadd_le : 3 * (c : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) ≤ (x : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 20) := by
      have hm := mul_le_mul_of_nonneg_right hx.2.2.1 (rpow_nonneg hNpos.le (-(1 : ℝ) / 20))
      rw [mul_assoc, ← rpow_add hNpos] at hm; norm_num at hm
      simpa [neg_div] using hm
    have hprod_eq : (1 / 12 : ℝ) * (N : ℝ) ^ ((17 : ℝ) / 240) * (3 * (x : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 20)) =
        (1 / 4 : ℝ) * (x : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 48) := by
      calc _ = (1 / 4 : ℝ) * (x : ℝ) * ((N : ℝ) ^ ((17 : ℝ) / 240) * (N : ℝ) ^ (-(1 : ℝ) / 20)) := by ring
        _ = _ := by rw [← rpow_add hNpos]; congr 2; norm_num
    have h3m : ((syrOddStepP 3 c)^[k] x : ℝ) ≤ 3 * (x : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 20) := by linarith
    have hmul : (1 / 12 : ℝ) * (N : ℝ) ^ ((17 : ℝ) / 240) * ((syrOddStepP 3 c)^[k] x : ℝ) ≤
        (1 / 4 : ℝ) * (x : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 48) :=
      le_trans (by gcongr) hprod_eq.le
    linarith [hx.2.2.2]
  calc _ ≤ (bad5.card : ℝ) + (bad3.card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    _ ≤ _ := add_le_add (five_x_c_forward_escape_power_law hc_odd hN)
          (three_x_c_forward_contraction_power_law hc_odd hN)

/-- Explicit non-vacuity and foil witnesses: `3x + 5` cycles `{1, 5, 19, 23}`,
`5x + 1` cycles `{1, 13}`, `5x + 3` fixed point `{1}` (and `7 ↦ 19`), `5x + 13` cycle `{3, 7}`,
and `3x + 3` / `5x + 5` ideal scaling. -/
theorem pt312_nonvacuity_and_foil_witnesses :
    (syrOddStepP 3 5 1 = 1 ∧ syrOddStepP 3 5 5 = 5 ∧
      (syrOddStepP 3 5)^[3] 19 = 19 ∧ (syrOddStepP 3 5)^[3] 23 = 23) ∧
    ((syrOddStepP 5 1)^[2] 1 = 1 ∧ (syrOddStepP 5 1)^[3] 13 = 13) ∧
    (syrOddStepP 5 3 1 = 1 ∧ syrOddStepP 5 3 7 = 19 ∧ (syrOddStepP 5 13)^[2] 7 = 7) ∧
    ((∀ x, syrOddStepP 3 3 (3 * x) = 3 * syrOddStepP 3 1 x) ∧
      (∀ x, syrOddStepP 5 5 (5 * x) = 5 * syrOddStepP 5 1 x)) := by
  have h35_19 : (syrOddStepP 3 5)^[3] 19 = 19 := by
    simp [Function.iterate_succ_apply,
      syrOddStepP_eq_of_factor (p := 3) (c := 5) (x := 19) (v := 1) (y := 31) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (p := 3) (c := 5) (x := 31) (v := 1) (y := 49) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (p := 3) (c := 5) (x := 49) (v := 3) (y := 19) (by decide) (by norm_num)]
  have h35_23 : (syrOddStepP 3 5)^[3] 23 = 23 := by
    simp [Function.iterate_succ_apply,
      syrOddStepP_eq_of_factor (p := 3) (c := 5) (x := 23) (v := 1) (y := 37) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (p := 3) (c := 5) (x := 37) (v := 2) (y := 29) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (p := 3) (c := 5) (x := 29) (v := 2) (y := 23) (by decide) (by norm_num)]
  have h51_1 : (syrOddStepP 5 1)^[2] 1 = 1 := by
    simp [Function.iterate_succ_apply,
      syrOddStepP_eq_of_factor (p := 5) (c := 1) (x := 1) (v := 1) (y := 3) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (p := 5) (c := 1) (x := 3) (v := 4) (y := 1) (by decide) (by norm_num)]
  have h51_13 : (syrOddStepP 5 1)^[3] 13 = 13 := by
    simp [Function.iterate_succ_apply,
      syrOddStepP_eq_of_factor (p := 5) (c := 1) (x := 13) (v := 1) (y := 33) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (p := 5) (c := 1) (x := 33) (v := 1) (y := 83) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (p := 5) (c := 1) (x := 83) (v := 5) (y := 13) (by decide) (by norm_num)]
  have h513_7 : (syrOddStepP 5 13)^[2] 7 = 7 := by
    simp [Function.iterate_succ_apply,
      syrOddStepP_eq_of_factor (p := 5) (c := 13) (x := 7) (v := 4) (y := 3) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (p := 5) (c := 13) (x := 3) (v := 2) (y := 7) (by decide) (by norm_num)]
  exact ⟨⟨syrOddStepP_eq_of_factor (v := 3) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (v := 2) (by decide) (by norm_num), h35_19, h35_23⟩,
    ⟨h51_1, h51_13⟩,
    ⟨syrOddStepP_eq_of_factor (v := 3) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (v := 1) (by decide) (by norm_num), h513_7⟩,
    ⟨fun x => syrOddStepP_scale_odd (p := 3) (c := 1) (x := x) (by decide),
      fun x => syrOddStepP_scale_odd (p := 5) (c := 1) (x := x) (by decide)⟩⟩

/-- Principal bundled `PT #312` theorem uniting all five unconditional forward-orbit pillars. -/
theorem odd_c_forward_large_deviation_slope_dichotomy_core :
    (∀ (p c k x : ℕ), p % 2 = 1 → c % 2 = 1 → x % 2 = 1 →
      2 ^ syrValSumP p c x k * (syrOddStepP p c)^[k] x = p ^ k * x + syrTupleCP p c x k) ∧
    (∀ (p c k S0 : ℕ), p % 2 = 1 → c % 2 = 1 → 1 ≤ k → k ≤ S0 →
      ((Finset.range (2 ^ (S0 - 1))).filter (fun i : ℕ => S0 ≤ syrValSumP p c (2 * i + 1) k)).card =
        ∑ j ∈ Finset.range k, Nat.choose (S0 - 1) j) ∧
    (∀ (c N : ℕ), c % 2 = 1 → 16 ≤ N →
      let k := Nat.log 2 N / 3
      (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
          ((syrOddStepP 5 c)^[k] x : ℝ) ≤ (1 / 4 : ℝ) * (x : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 48))).card : ℝ) ≤
        2 * (N : ℝ) ^ ((191 : ℝ) / 192)) ∧
    (∀ (c B N : ℕ), c % 2 = 1 → 1 ≤ B → max 16 (4 * B ^ 2) ≤ N →
      let k := Nat.log 2 N / 3
      (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
          ∃ t ≤ k, (syrOddStepP 5 c)^[t] x ≤ B)).card : ℝ) ≤
        (B + 1 : ℝ) * (N : ℝ) ^ ((24 : ℝ) / 25)) ∧
    (∀ (c N : ℕ), c % 2 = 1 → 16 ≤ N →
      let k := Nat.log 2 N / 3
      (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
          2 * (x : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 20) + 3 * (c : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 40) <
            ((syrOddStepP 3 c)^[k] x : ℝ))).card : ℝ) ≤
        3 * (N : ℝ) ^ ((119 : ℝ) / 120) + (k : ℝ) * (N : ℝ) ^ ((99 : ℝ) / 100)) ∧
    (∀ (c N : ℕ), c % 2 = 1 → 16 ≤ N →
      let k := Nat.log 2 N / 3
      (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
          3 * (c : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 40) ≤ (x : ℝ) ∧
          ((syrOddStepP 5 c)^[k] x : ℝ) ≤
            (1 / 12 : ℝ) * (N : ℝ) ^ ((17 : ℝ) / 240) * ((syrOddStepP 3 c)^[k] x : ℝ))).card : ℝ) ≤
        2 * (N : ℝ) ^ ((191 : ℝ) / 192) +
          (3 * (N : ℝ) ^ ((119 : ℝ) / 120) + (k : ℝ) * (N : ℝ) ^ ((99 : ℝ) / 100))) :=
  ⟨fun p c k x hp hc hx => syr_affine_identity_general_p p c k x hp hc hx,
   fun p c k S0 hp hc hk hS0 => prefix_stopping_cylinder_count_eq p c k S0 hp hc hk hS0,
   fun _ _ hc hN => five_x_c_forward_escape_power_law hc hN,
   fun _ _ _ hc hB hN => five_x_c_bounded_step_full_basin_upper_bound hc hB hN,
   fun _ _ hc hN => three_x_c_forward_contraction_power_law hc hN,
   fun _ _ hc hN => forward_ld_slope_foil_power_law_dichotomy hc hN⟩

end PostTaoBridge.OddCForwardLargeDeviationSlopeDichotomyCore

/- APAF Bioinformatics | OddCForwardLargeDeviationSlopeDichotomyCore.lean | Approved | 2026-12-28 -/
