/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.TwoLogWuPadeKappa9
import CollatzAnalytic.ZeroZeroFreeAllPairCycleAndSuperlogCore
import CollatzAnalytic.CyclePeriodAscRunFloorAndOddCZeroZeroFreeCore

/-!
# Unconditional `0`-Axiom `00`-Free `d`-Pair Cycle Finiteness via Meet-in-the-Middle (`W88-C1`)

Eliminates the conditional `SchlickeweiSAdicSubspaceProp` hypothesis from
`ZeroZeroFreeAllPairCycleAndSuperlogCore.zeroZeroFree_d_pair_cycle_finiteness_of_schlickewei`
(`SB #639`) and
`CyclePeriodAscRunFloorAndOddCZeroZeroFreeCore.zeroZeroFree_d_pair_cycle_finiteness_of_schlickewei_odd_c`
(`SB #640`) for every `c ≥ 1` and every `d ≥ 1` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides; `collatz_conjecture_closed = false`).

1. **Shared elementary helpers** (`nat_le_explicit_of_log_bound`, `coprime_pow2_int_odd`,
   `coprime_pow3_two_pow_sub_three_pow_int`, `wu_kappa9_three_pow_sub_two_pow`):
   reused cleanly across W88-C1/C2/C3 with zero cross-file `private` cloning.
2. **Forward & backward exact peeling** (`zeroZeroFree_pair_forward_peeling_int`,
   `zeroZeroFree_pair_backward_peeling`): pure-integer `8/5` envelope from `3^5 = 243 < 256 = 2^8`
   and exact `β = log 4 / log 3` backward inequality.
3. **Unconditional `0`-axiom finiteness** (`zeroZeroFree_d_pair_cycle_finiteness_unconditional_odd_c`,
   `zeroZeroFree_d_pair_cycle_finiteness_unconditional_c1`): meet-in-the-middle split
   `r = ⌊d * log β / log 2⌋` closed directly against Wu `κ = 9`.
-/

namespace CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore
open CollatzAnalytic.ZeroZeroFreeAllPairCycleAndSuperlogCore
open CollatzAnalytic.CyclePeriodAscRunFloorAndOddCZeroZeroFreeCore

/-! ## 1. Shared Elementary Arithmetic & Analytic Helpers -/

/-- Any `S : ℕ` satisfying `(S : ℝ) ≤ A + B * log (S + 1)` with `0 ≤ A`, `1 ≤ B` obeys an
explicit closed-form bound independent of `S` (no `Filter.Tendsto` required). -/
lemma nat_le_explicit_of_log_bound {S : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B)
    (h : (S : ℝ) ≤ A + B * Real.log ((S + 1 : ℕ) : ℝ)) :
    (S : ℝ) ≤ 2 * A + 1 + 2 * B * Real.log (2 * B) := by
  have hu_pos : (0 : ℝ) < ((S + 1 : ℕ) : ℝ) := by positivity
  have h2B_pos : (0 : ℝ) < 2 * B := by linarith
  have hdiv : Real.log (((S + 1 : ℕ) : ℝ) / (2 * B)) ≤
      ((S + 1 : ℕ) : ℝ) / (2 * B) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu_pos h2B_pos)
  rw [Real.log_div hu_pos.ne' h2B_pos.ne'] at hdiv
  have hlog_le : B * Real.log ((S + 1 : ℕ) : ℝ) ≤
      ((S + 1 : ℕ) : ℝ) / 2 + B * Real.log (2 * B) - B := by
    have hm := mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ B)
    have hcancel : B * (((S + 1 : ℕ) : ℝ) / (2 * B) - 1) =
        ((S + 1 : ℕ) : ℝ) / 2 - B := by field_simp [h2B_pos.ne']
    linarith
  have hcast : ((S + 1 : ℕ) : ℝ) = (S : ℝ) + 1 := by push_cast; ring
  have hA_nn : 0 ≤ A := hA
  linarith

/-- Coprimality of `2^a` with any odd integer `z` (`z % 2 = 1`). -/
lemma coprime_pow2_int_odd (a : ℕ) {z : ℤ} (hz : z % 2 = 1) :
    IsCoprime ((2 : ℤ) ^ a) z := by
  refine (show IsCoprime (2 : ℤ) z from ⟨z / 2 + 1, -1, by omega⟩).pow_left

/-- Coprimality of `3^a` with `2^b - 3^c` whenever `1 ≤ c`. -/
lemma coprime_pow3_two_pow_sub_three_pow_int (a b c : ℕ) (hc : 1 ≤ c) :
    IsCoprime ((3 : ℤ) ^ a) ((2 : ℤ) ^ b - (3 : ℤ) ^ c) := by
  refine (show IsCoprime (3 : ℤ) ((2 : ℤ) ^ b - (3 : ℤ) ^ c) from ?_).pow_left
  have h2m3 : (2 : ℤ) ^ b % 3 ≠ 0 := by
    induction b with
    | zero => norm_num
    | succ n ih => rw [pow_succ']; omega
  have h3m : (3 : ℤ) ^ c % 3 = 0 := by
    obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    rw [pow_succ']; omega
  set d : ℤ := (2 : ℤ) ^ b - (3 : ℤ) ^ c
  have hdm : d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hdm with h1 | h2
  · exact ⟨-(d / 3), 1, by omega⟩
  · exact ⟨d / 3 + 1, -1, by omega⟩

/-- Symmetric Wu `κ = 9` gap lower bound for `2^S < 3^A`. -/
lemma wu_kappa9_three_pow_sub_two_pow {S A : ℕ} {C₉ : ℝ}
    (hC9_pos : 0 < C₉)
    (hmeas : ∀ (s a : ℕ), 1 ≤ s → a ≤ s →
      1 ≤ |(s : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3| * (C₉ * (s : ℝ) ^ (9 : ℝ)))
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hlt : (2 : ℤ) ^ S < (3 : ℤ) ^ A) :
    (2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ)) ≤ (3 : ℝ) ^ A - (2 : ℝ) ^ S := by
  have hS9_ge1 : (1 : ℝ) ≤ (S : ℝ) ^ (9 : ℕ) := one_le_pow₀ (by exact_mod_cast hS)
  by_cases hbig : 2 * (2 : ℝ) ^ S ≤ (3 : ℝ) ^ A
  · have hm : (2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ)) ≤ (2 : ℝ) ^ S := by
      have hden : (1 : ℝ) ≤ max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ) := by
        nlinarith [le_max_left (2 : ℝ) (2 * C₉)]
      exact div_le_self (by positivity) hden
    linarith
  · push Not at hbig
    have hAS : A ≤ S := by
      by_cases hA1 : A = 1
      · omega
      · have h2A1 : (2 : ℝ) ^ (A + 1) ≤ (3 : ℝ) ^ A := by
          have hn : 2 ^ (A + 1) ≤ 3 ^ A := by
            have haux : ∀ n : ℕ, 2 ≤ n → 2 ^ (n + 1) ≤ 3 ^ n := fun n hn => by
              induction n with
              | zero => omega
              | succ k ih =>
                  by_cases hk : k = 1
                  · subst hk; norm_num
                  · have hk2 : 2 ≤ k := by omega
                    have hih := ih hk2
                    calc 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
                      _ ≤ 3 * 3 ^ k := Nat.mul_le_mul (by decide) hih
                      _ = 3 ^ (k + 1) := by ring
            exact haux A (by omega)
          exact_mod_cast hn
        have hlt2 : (2 : ℝ) ^ (A + 1) < (2 : ℝ) ^ (S + 1) := by
          have h2S : 2 * (2 : ℝ) ^ S = (2 : ℝ) ^ (S + 1) := by rw [pow_succ']
          linarith
        have hltN : A + 1 < S + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt2
        omega
    have hgap_pos : 0 < (A : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
      have hl := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ S)
        (by exact_mod_cast hlt : (2 : ℝ) ^ S < (3 : ℝ) ^ A)
      rw [Real.log_pow, Real.log_pow] at hl; linarith
    have hlb_log : 1 / (C₉ * (S : ℝ) ^ (9 : ℕ)) ≤ (A : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
      have h := hmeas S A hS hAS
      rw [show |(S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| =
          (A : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 by
        rw [abs_of_neg (by linarith)]; ring,
        show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) from by simp] at h
      exact (div_le_iff₀ (by positivity)).mpr h
    have hexp_eq : (3 : ℝ) ^ A = (2 : ℝ) ^ S * Real.exp ((A : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      field_simp [(by positivity : (2 : ℝ) ^ S ≠ 0)]
    have hsub_lb : (2 : ℝ) ^ S * ((A : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) ≤ (3 : ℝ) ^ A - (2 : ℝ) ^ S := by
      have he := Real.add_one_le_exp ((A : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2)
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) S, hexp_eq]
    calc (2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ))
        ≤ (2 : ℝ) ^ S / (C₉ * (S : ℝ) ^ (9 : ℕ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (by linarith [le_max_right (2 : ℝ) (2 * C₉)]) (by positivity))
      _ = (2 : ℝ) ^ S * (1 / (C₉ * (S : ℝ) ^ (9 : ℕ))) := by ring
      _ ≤ (2 : ℝ) ^ S * ((A : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlb_log (by positivity)
      _ ≤ (3 : ℝ) ^ A - (2 : ℝ) ^ S := hsub_lb

/-! ## 2. Exact Forward & Backward Peeling for `00`-Free Pairs -/

private lemma zeroZeroFree_pair_cancel_eq {c : ℤ} {L M : ℕ} {x y x' q : ℤ}
    (hq : x + c = 2 ^ L * q) (hy : y = 3 ^ L * q - c)
    (hpair : (2 : ℤ) ^ (L + 2 * M) * (x' + c) =
      (3 : ℤ) ^ (L + M) * (x + c) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) :
    (4 : ℤ) ^ M * (x' - c) = (3 : ℤ) ^ M * (y - c) := by
  have hyc : y + c = 3 ^ L * q := by linarith
  have h2L_ne : (2 : ℤ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
  have hmul : (2 : ℤ) ^ L * ((4 : ℤ) ^ M * (x' - c)) =
      (2 : ℤ) ^ L * ((3 : ℤ) ^ M * (y - c)) := by
    rw [show (2 : ℤ) ^ (L + 2 * M) = (2 : ℤ) ^ L * (4 : ℤ) ^ M by
          rw [pow_add, pow_mul]; norm_num,
        show (3 : ℤ) ^ (L + M) = (3 : ℤ) ^ L * (3 : ℤ) ^ M by rw [pow_add],
        hq] at hpair
    have hpair' : (2 : ℤ) ^ L * ((4 : ℤ) ^ M * (x' + c)) =
        (2 : ℤ) ^ L * ((3 : ℤ) ^ M * (y + c) + 2 * c * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) := by
      rw [hyc]; linarith
    have hcanc := mul_left_cancel₀ h2L_ne hpair'
    have heq : (4 : ℤ) ^ M * (x' - c) = (3 : ℤ) ^ M * (y - c) := by linarith
    rw [heq]
  exact mul_left_cancel₀ h2L_ne hmul

/-- **Forward integer peeling for a `00`-free pair (`0` axioms, zero `Real.log`).**
Derives `4^M ∣ (y - c)`, `2^L ≤ x + c`, `4^M ≤ y - c`, `x' + c < y + c`, and the pure-integer
`(y + c)^5 < (x + c)^8` envelope from `3^5 = 243 < 256 = 2^8`. -/
theorem zeroZeroFree_pair_forward_peeling_int
    {c : ℤ} (hc : 1 ≤ c) {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    {x y x' q : ℤ} (hx : c < x) (hx' : c < x')
    (hq : x + c = 2 ^ L * q) (hy : y = 3 ^ L * q - c)
    (hpair : (2 : ℤ) ^ (L + 2 * M) * (x' + c) =
      (3 : ℤ) ^ (L + M) * (x + c) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) :
    1 ≤ q ∧ c < y ∧ ((4 : ℤ) ^ M) ∣ (y - c) ∧
    (2 : ℤ) ^ L ≤ x + c ∧ (4 : ℤ) ^ M ≤ y - c ∧
    x' + c < y + c ∧ (y + c) ^ (5 : ℕ) < (x + c) ^ (8 : ℕ) := by
  have h2L_pos : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
  have hq_pos : 1 ≤ q := by
    have : 0 < q := pos_of_mul_pos_right (hq ▸ (by omega : 0 < x + c)) h2L_pos.le
    omega
  have hyc : y + c = 3 ^ L * q := by linarith
  have h2y_eq : (2 : ℤ) ^ L * (y + c) = (3 : ℤ) ^ L * (x + c) := by
    rw [hyc, hq]; ring
  have h2L_lt_3L : (2 : ℤ) ^ L < (3 : ℤ) ^ L :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have hxc_pos : 0 < x + c := by omega
  have hy_gt_x : x + c < y + c :=
    lt_of_mul_lt_mul_left (by nlinarith [h2y_eq, h2L_lt_3L, hxc_pos] : (2 : ℤ) ^ L * (x + c) < (2 : ℤ) ^ L * (y + c)) h2L_pos.le
  have hcy : c < y := by omega
  have hcan := zeroZeroFree_pair_cancel_eq hq hy hpair
  have hcop43 : IsCoprime ((4 : ℤ) ^ M) ((3 : ℤ) ^ M) :=
    (show IsCoprime (4 : ℤ) (3 : ℤ) from ⟨1, -1, by norm_num⟩).pow
  have hdvd4 : ((4 : ℤ) ^ M) ∣ (y - c) := hcop43.dvd_of_dvd_mul_left ⟨x' - c, by linarith⟩
  have h2L_le : (2 : ℤ) ^ L ≤ x + c := by
    rw [hq]; exact le_mul_of_one_le_right h2L_pos.le hq_pos
  have h4M_le : (4 : ℤ) ^ M ≤ y - c := Int.le_of_dvd (by omega) hdvd4
  have h3M_lt_4M : (3 : ℤ) ^ M < (4 : ℤ) ^ M :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have hx'_lt_y : x' + c < y + c := by
    have : (4 : ℤ) ^ M * (x' - c) < (4 : ℤ) ^ M * (y - c) := by nlinarith
    have := lt_of_mul_lt_mul_left this (by positivity : (0 : ℤ) ≤ (4 : ℤ) ^ M)
    omega
  have h85 : (y + c) ^ (5 : ℕ) < (x + c) ^ (8 : ℕ) := by
    have h243_lt : ((3 : ℤ) ^ (5 : ℕ)) ^ L < ((2 : ℤ) ^ (8 : ℕ)) ^ L :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have h5 : (2 : ℤ) ^ (5 * L) * (y + c) ^ (5 : ℕ) =
        ((3 : ℤ) ^ (5 : ℕ)) ^ L * (x + c) ^ (5 : ℕ) := by
      have hp := congrArg (fun z : ℤ => z ^ (5 : ℕ)) h2y_eq
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
          show L * 5 = 5 * L by ring] at hp
      rw [hp, ← pow_mul]
    have hxc5_pos : (0 : ℤ) < (x + c) ^ (5 : ℕ) := pow_pos (by omega) 5
    have hlt5 : (2 : ℤ) ^ (5 * L) * (y + c) ^ (5 : ℕ) <
        (2 : ℤ) ^ (5 * L) * (((2 : ℤ) ^ L) ^ (3 : ℕ) * (x + c) ^ (5 : ℕ)) := by
      have hr : ((2 : ℤ) ^ (8 : ℕ)) ^ L = (2 : ℤ) ^ (5 * L) * ((2 : ℤ) ^ L) ^ (3 : ℕ) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      rw [h5, ← mul_assoc, ← hr]
      exact mul_lt_mul_of_pos_right h243_lt hxc5_pos
    have hpow3 : ((2 : ℤ) ^ L) ^ (3 : ℕ) ≤ (x + c) ^ (3 : ℕ) :=
      pow_le_pow_left₀ h2L_pos.le h2L_le 3
    have hlt_mul : (2 : ℤ) ^ (5 * L) * (y + c) ^ (5 : ℕ) <
        (2 : ℤ) ^ (5 * L) * (x + c) ^ (8 : ℕ) :=
      lt_of_lt_of_le hlt5 (by
        have hstep : ((2 : ℤ) ^ L) ^ (3 : ℕ) * (x + c) ^ (5 : ℕ) ≤
            (x + c) ^ (3 : ℕ) * (x + c) ^ (5 : ℕ) :=
          mul_le_mul_of_nonneg_right hpow3 hxc5_pos.le
        have : (2 : ℤ) ^ (5 * L) * (((2 : ℤ) ^ L) ^ (3 : ℕ) * (x + c) ^ (5 : ℕ)) ≤
            (2 : ℤ) ^ (5 * L) * ((x + c) ^ (3 : ℕ) * (x + c) ^ (5 : ℕ)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
        rw [← pow_add] at this
        have heq_p : (x + c) ^ (3 + 5) = (x + c) ^ (8 : ℕ) := rfl
        rw [heq_p] at this
        exact this)
    exact lt_of_mul_lt_mul_left hlt_mul (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (5 * L))
  exact ⟨hq_pos, hcy, hdvd4, h2L_le, h4M_le, hx'_lt_y, h85⟩

/-- **Backward `3`-adic peeling for a `00`-free pair (`0` axioms).**
Proves `3^M ∣ (x' - c)`, `3^L ∣ (y + c)`, `3^M ≤ x' - c`, `3^L ≤ y + c`, and the sharp
`β = log 4 / log 3` backward growth inequality. -/
theorem zeroZeroFree_pair_backward_peeling
    {c : ℤ} (hc : 1 ≤ c) {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    {x y x' q : ℤ} (hx : c < x) (hx' : c < x')
    (hq : x + c = 2 ^ L * q) (hy : y = 3 ^ L * q - c)
    (hpair : (2 : ℤ) ^ (L + 2 * M) * (x' + c) =
      (3 : ℤ) ^ (L + M) * (x + c) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) :
    ((3 : ℤ) ^ M) ∣ (x' - c) ∧ ((3 : ℤ) ^ L) ∣ (y + c) ∧
    (3 : ℤ) ^ M ≤ x' - c ∧ (3 : ℤ) ^ L ≤ y + c ∧
    Real.log (x + c : ℝ) / Real.log 2 ≤
      (Real.log 4 / Real.log 3) * (Real.log (x' + c : ℝ) / Real.log 2) + 1 := by
  have hfwd := zeroZeroFree_pair_forward_peeling_int hc hL hM hx hx' hq hy hpair
  have hq_pos : 1 ≤ q := hfwd.1
  have hyc : y + c = 3 ^ L * q := by linarith
  have hcan := zeroZeroFree_pair_cancel_eq hq hy hpair
  have hcop34 : IsCoprime ((3 : ℤ) ^ M) ((4 : ℤ) ^ M) :=
    (show IsCoprime (3 : ℤ) (4 : ℤ) from ⟨-1, 1, by norm_num⟩).pow
  have hdvd3M : ((3 : ℤ) ^ M) ∣ (x' - c) := hcop34.dvd_of_dvd_mul_left ⟨y - c, by linarith⟩
  have hdvd3L : ((3 : ℤ) ^ L) ∣ (y + c) := ⟨q, hyc⟩
  have h3M_le : (3 : ℤ) ^ M ≤ x' - c := Int.le_of_dvd (by omega) hdvd3M
  have h3L_le : (3 : ℤ) ^ L ≤ y + c := by
    rw [hyc]; exact le_mul_of_one_le_right (by positivity) hq_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx_posR : (0 : ℝ) < (x + c : ℝ) := by exact_mod_cast (by omega : 0 < x + c)
  have hx'_posR : (0 : ℝ) < (x' + c : ℝ) := by exact_mod_cast (by omega : 0 < x' + c)
  have h2L_lt_3L : (2 : ℤ) ^ L < (3 : ℤ) ^ L :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have hx_le_y : (x + c : ℝ) ≤ (y + c : ℝ) := by
    have : (2 : ℤ) ^ L * (x + c) ≤ (2 : ℤ) ^ L * (y + c) := by
      have h2y : (2 : ℤ) ^ L * (y + c) = (3 : ℤ) ^ L * (x + c) := by rw [hyc, hq]; ring
      nlinarith
    exact_mod_cast le_of_mul_le_mul_left this (by positivity : (0 : ℤ) < (2 : ℤ) ^ L)
  have hy_le_43 : (3 : ℝ) ^ M * (y + c : ℝ) ≤ (4 : ℝ) ^ M * (x' + c : ℝ) := by
    have h3M_le_4M : (3 : ℤ) ^ M ≤ (4 : ℤ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) M
    have hZ : (3 : ℤ) ^ M * (y + c) ≤ (4 : ℤ) ^ M * (x' + c) := by nlinarith
    exact_mod_cast hZ
  have hM_log : (M : ℝ) * Real.log 3 ≤ Real.log (x' + c : ℝ) := by
    have hleR : (3 : ℝ) ^ M ≤ (x' + c : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ^ M ≤ x' + c)
    have hl := Real.log_le_log (by positivity) hleR
    rwa [Real.log_pow] at hl
  have hlog_xy : Real.log (x + c : ℝ) ≤ (Real.log 4 / Real.log 3) * Real.log (x' + c : ℝ) := by
    have h1 := Real.log_le_log hx_posR hx_le_y
    have h2 : (M : ℝ) * Real.log 3 + Real.log (y + c : ℝ) ≤
        (M : ℝ) * Real.log 4 + Real.log (x' + c : ℝ) := by
      have hyc_posR : (0 : ℝ) < (y + c : ℝ) := by exact_mod_cast (by have := hfwd.2.1; omega : 0 < y + c)
      have hl := Real.log_le_log (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 3) M) hyc_posR) hy_le_43
      rwa [Real.log_mul (by positivity) hyc_posR.ne', Real.log_mul (by positivity) hx'_posR.ne',
        Real.log_pow, Real.log_pow] at hl
    have h43_pos : 0 < Real.log 4 - Real.log 3 := by
      linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)]
    have hM_div : (M : ℝ) ≤ Real.log (x' + c : ℝ) / Real.log 3 :=
      (le_div_iff₀ hlog3).mpr hM_log
    have hstep : (M : ℝ) * (Real.log 4 - Real.log 3) ≤
        (Real.log (x' + c : ℝ) / Real.log 3) * (Real.log 4 - Real.log 3) :=
      mul_le_mul_of_nonneg_right hM_div h43_pos.le
    have heq : (Real.log (x' + c : ℝ) / Real.log 3) * (Real.log 4 - Real.log 3) +
        Real.log (x' + c : ℝ) = (Real.log 4 / Real.log 3) * Real.log (x' + c : ℝ) := by
      field_simp [hlog3.ne']; ring
    linarith
  have hdiv2 := div_le_div_of_nonneg_right hlog_xy hlog2.le
  rw [mul_div_assoc] at hdiv2
  exact ⟨hdvd3M, hdvd3L, h3M_le, h3L_le, by linarith⟩

/-! ## 3. Unconditional `0`-Axiom `00`-Free `d`-Pair Cycle Finiteness (`W88-C1`) -/

/-- **Unconditional `0`-Axiom Odd-`c` All-`d` `00`-Free Cycle Finiteness (`W88-C1`).**
Completely removes `SchlickeweiSAdicSubspaceProp` from `SB #640` via a meet-in-the-middle
split `r = ⌊d * log β / log 2⌋` (`α = log 3 / log 2`, `β = log 4 / log 3`) closed against
`zeroZeroFree_d_pair_cycle_wu_height_bound_odd_c` (Wu `κ = 9`, `0` axioms). -/
theorem zeroZeroFree_d_pair_cycle_finiteness_unconditional_odd_c
    (c : ℤ) (hc : 1 ≤ c) (d : ℕ) (hd : 1 ≤ d) :
    ∃ (S_star X_star : ℕ),
      ∀ (L M : ℕ → ℕ) (x : ℕ → ℤ),
        (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
        (∀ j < d, (2 : ℤ) ^ L j ∣ (x j + c)) →
        x d = x 0 → (∀ j < d, x 0 ≤ x j) → c < x 0 →
        (∀ j < d,
          (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + c) =
            (3 : ℤ) ^ (L j + M j) * (x j + c) +
              2 * c * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
        pairExpS L M d ≤ S_star ∧ x 0 ≤ (X_star : ℤ) := by
  obtain ⟨C_wu, hCwu_pos, hwu⟩ := zeroZeroFree_d_pair_cycle_wu_height_bound_odd_c
  set α : ℝ := Real.log 3 / Real.log 2
  set β : ℝ := Real.log 4 / Real.log 3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα_gt1 : 1 < α := (one_lt_div hlog2).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hβ_gt1 : 1 < β := (one_lt_div hlog3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hα_lt2 : α < 2 := (div_lt_iff₀ hlog2).mpr (by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 2 ^ (2 : ℕ))
    rw [Real.log_pow] at h; push_cast at h; linarith)
  set r : ℕ := Nat.floor ((d : ℝ) * Real.log β / Real.log 2)
  set G_mim : ℝ := max (α ^ r) (β ^ (d - r))
  have hG_ge1 : 1 ≤ G_mim := le_trans (one_le_pow₀ hα_gt1.le) (le_max_left _ _)
  set K_d : ℝ := 3 * (d : ℝ) * G_mim
  have hKd_pos : 0 < K_d := by dsimp [K_d]; positivity
  set C_0 : ℝ := max 1 (C_wu * (c : ℝ) * (d : ℝ))
  have hC0_ge1 : 1 ≤ C_0 := le_max_left _ _
  set A_c : ℝ := K_d * (Real.log C_0 / Real.log 2 + 1)
  set B_c : ℝ := max 1 (9 * K_d / Real.log 2)
  have hAc_nn : 0 ≤ A_c := by
    dsimp [A_c]
    exact mul_nonneg hKd_pos.le (add_nonneg (div_nonneg (Real.log_nonneg hC0_ge1) hlog2.le) zero_le_one)
  have hBc_ge1 : 1 ≤ B_c := le_max_left _ _
  set S_star : ℕ := Nat.ceil (2 * A_c + 1 + 2 * B_c * Real.log (2 * B_c))
  set X_star : ℕ := Nat.ceil (C_wu * (c : ℝ) * (d : ℝ) * ((S_star + 1 : ℕ) : ℝ) ^ (9 : ℕ))
  refine ⟨S_star, X_star, fun L M x hL hM hdvd hcyc hmin hcx0 hpair => ?_⟩
  set A : ℕ → ℝ := fun j => Real.log (x j + c : ℝ) / Real.log 2
  have hx_gtc : ∀ j ≤ d, c < x j := fun j hj => by
    by_cases hjd : j = d
    · rw [hjd, hcyc]; exact hcx0
    · exact lt_of_lt_of_le hcx0 (hmin j (by omega))
  have hA_nn : ∀ j ≤ d, 0 ≤ A j := fun j hj => by
    dsimp [A]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by have := hx_gtc j hj; omega : 1 ≤ x j + c))) hlog2.le
  have hstep_fwd : ∀ j < d, A (j + 1) ≤ α * A j ∧
      ((L j + 2 * M j : ℕ) : ℝ) ≤ 3 * A j := by
    intro j hj
    obtain ⟨q, hq⟩ := hdvd j hj
    set y : ℤ := 3 ^ L j * q - c
    have hfwd := zeroZeroFree_pair_forward_peeling_int hc (hL j hj) (hM j hj)
      (hx_gtc j (by omega)) (hx_gtc (j + 1) (by omega)) hq rfl (hpair j hj)
    have h2L_le : (2 : ℝ) ^ L j ≤ (x j + c : ℝ) := by exact_mod_cast hfwd.2.2.2.1
    have hL_le_A : (L j : ℝ) ≤ A j := by
      have hl := Real.log_le_log (by positivity) h2L_le
      rw [Real.log_pow] at hl
      exact (le_div_iff₀ hlog2).mpr hl
    have hyc_eq : (2 : ℝ) ^ L j * (y + c : ℝ) = (3 : ℝ) ^ L j * (x j + c : ℝ) := by
      exact_mod_cast (show (2 : ℤ) ^ L j * (y + c) = (3 : ℤ) ^ L j * (x j + c) by
        dsimp [y]; rw [hq]; ring)
    have hy_posR : (0 : ℝ) < (y + c : ℝ) := by exact_mod_cast (by have := hfwd.2.1; omega : 0 < y + c)
    have hx_posR : (0 : ℝ) < (x j + c : ℝ) := by exact_mod_cast (by have := hx_gtc j (by omega); omega : 0 < x j + c)
    have hAy_le : Real.log (y + c : ℝ) / Real.log 2 ≤ α * A j := by
      have hl := congrArg Real.log hyc_eq
      rw [Real.log_mul (by positivity) hy_posR.ne', Real.log_mul (by positivity) hx_posR.ne',
        Real.log_pow, Real.log_pow] at hl
      have hdiv : Real.log (y + c : ℝ) / Real.log 2 = A j + (L j : ℝ) * (α - 1) := by
        dsimp [A, α]; field_simp [hlog2.ne']; linarith
      rw [hdiv]; nlinarith [hα_gt1, hL_le_A]
    have hx1_le_y : Real.log (x (j + 1) + c : ℝ) / Real.log 2 ≤ Real.log (y + c : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast (by have := hx_gtc (j + 1) (by omega); omega : 0 < x (j + 1) + c))
          (by exact_mod_cast hfwd.2.2.2.2.2.1.le)) hlog2.le
    have h4M_le : (4 : ℝ) ^ M j ≤ (y + c : ℝ) := by
      exact_mod_cast (by have := hfwd.2.2.2.2.1; omega : (4 : ℤ) ^ M j ≤ y + c)
    have h2M_le_Ay : (2 * M j : ℝ) ≤ Real.log (y + c : ℝ) / Real.log 2 := by
      have h4eq : (4 : ℝ) ^ M j = (2 : ℝ) ^ (2 * M j) := by rw [pow_mul]; norm_num
      rw [h4eq] at h4M_le
      have hl := Real.log_le_log (by positivity) h4M_le
      rw [Real.log_pow] at hl; push_cast at hl
      exact (le_div_iff₀ hlog2).mpr hl
    refine ⟨hx1_le_y.trans hAy_le, ?_⟩
    push_cast; nlinarith [hα_lt2, hL_le_A, h2M_le_Ay.trans hAy_le, hA_nn j (by omega)]
  have hstep_bwd : ∀ j < d, A j ≤ β * A (j + 1) := by
    intro j hj
    obtain ⟨q, hq⟩ := hdvd j hj
    set y : ℤ := 3 ^ L j * q - c
    have hfwd := zeroZeroFree_pair_forward_peeling_int hc (hL j hj) (hM j hj)
      (hx_gtc j (by omega)) (hx_gtc (j + 1) (by omega)) hq rfl (hpair j hj)
    have hcan := zeroZeroFree_pair_cancel_eq hq rfl (hpair j hj)
    have hcop34 : IsCoprime ((3 : ℤ) ^ M j) ((4 : ℤ) ^ M j) :=
      (show IsCoprime (3 : ℤ) (4 : ℤ) from ⟨-1, 1, by norm_num⟩).pow
    have hdvd3M : ((3 : ℤ) ^ M j) ∣ (x (j + 1) - c) := hcop34.dvd_of_dvd_mul_left ⟨y - c, by linarith⟩
    have h3M_le : (3 : ℤ) ^ M j ≤ x (j + 1) - c :=
      Int.le_of_dvd (by have := hx_gtc (j + 1) (by omega); omega) hdvd3M
    have hx_posR : (0 : ℝ) < (x j + c : ℝ) := by
      exact_mod_cast (by have := hx_gtc j (by omega); omega : 0 < x j + c)
    have hx1_posR : (0 : ℝ) < (x (j + 1) + c : ℝ) := by
      exact_mod_cast (by have := hx_gtc (j + 1) (by omega); omega : 0 < x (j + 1) + c)
    have hyc : y + c = 3 ^ L j * q := by dsimp [y]; ring
    have hx_le_y : (x j + c : ℝ) ≤ (y + c : ℝ) := by
      have h2L_lt_3L : (2 : ℤ) ^ L j < (3 : ℤ) ^ L j :=
        pow_lt_pow_left₀ (by norm_num) (by norm_num) (by have := hL j hj; omega)
      have hxjc_pos : 0 < x j + c := by have := hx_gtc j (by omega); omega
      have h2y : (2 : ℤ) ^ L j * (y + c) = (3 : ℤ) ^ L j * (x j + c) := by rw [hyc, hq]; ring
      exact_mod_cast le_of_mul_le_mul_left (by nlinarith [h2y, h2L_lt_3L, hxjc_pos] : (2 : ℤ) ^ L j * (x j + c) ≤ (2 : ℤ) ^ L j * (y + c))
        (by positivity : (0 : ℤ) < (2 : ℤ) ^ L j)
    have hy_le_43 : (3 : ℝ) ^ M j * (y + c : ℝ) ≤ (4 : ℝ) ^ M j * (x (j + 1) + c : ℝ) := by
      have h3M_le_4M : (3 : ℤ) ^ M j ≤ (4 : ℤ) ^ M j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      exact_mod_cast (by nlinarith : (3 : ℤ) ^ M j * (y + c) ≤ (4 : ℤ) ^ M j * (x (j + 1) + c))
    have hM_log : (M j : ℝ) * Real.log 3 ≤ Real.log (x (j + 1) + c : ℝ) := by
      have hl := Real.log_le_log (by positivity)
        (by exact_mod_cast (by omega : (3 : ℤ) ^ M j ≤ x (j + 1) + c) : (3 : ℝ) ^ M j ≤ (x (j + 1) + c : ℝ))
      rwa [Real.log_pow] at hl
    have h1 := Real.log_le_log hx_posR hx_le_y
    have h2 : (M j : ℝ) * Real.log 3 + Real.log (y + c : ℝ) ≤
        (M j : ℝ) * Real.log 4 + Real.log (x (j + 1) + c : ℝ) := by
      have hyc_posR : (0 : ℝ) < (y + c : ℝ) := by exact_mod_cast (by have := hfwd.2.1; omega : 0 < y + c)
      have hl := Real.log_le_log (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 3) (M j)) hyc_posR) hy_le_43
      rwa [Real.log_mul (by positivity) hyc_posR.ne', Real.log_mul (by positivity) hx1_posR.ne',
        Real.log_pow, Real.log_pow] at hl
    have h43_pos : 0 < Real.log 4 - Real.log 3 := by
      linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)]
    have hM_div : (M j : ℝ) ≤ Real.log (x (j + 1) + c : ℝ) / Real.log 3 :=
      (le_div_iff₀ hlog3).mpr hM_log
    have hstep := mul_le_mul_of_nonneg_right hM_div h43_pos.le
    have heq : (Real.log (x (j + 1) + c : ℝ) / Real.log 3) * (Real.log 4 - Real.log 3) +
        Real.log (x (j + 1) + c : ℝ) = (Real.log 4 / Real.log 3) * Real.log (x (j + 1) + c : ℝ) := by
      field_simp [hlog3.ne']; ring
    have hlog_xy : Real.log (x j + c : ℝ) ≤ β * Real.log (x (j + 1) + c : ℝ) := by
      dsimp [β]; linarith
    dsimp [A]
    have hdiv2 := div_le_div_of_nonneg_right hlog_xy hlog2.le
    rwa [mul_div_assoc] at hdiv2
  have hA_fwd : ∀ j ≤ d, A j ≤ α ^ j * A 0 := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        calc A (j + 1) ≤ α * A j := (hstep_fwd j (by omega)).1
          _ ≤ α * (α ^ j * A 0) := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
          _ = α ^ (j + 1) * A 0 := by rw [pow_succ']; ring
  have hA_bwd : ∀ t ≤ d, A (d - t) ≤ β ^ t * A 0 := by
    intro t; induction t with
    | zero =>
        intro _; simp only [Nat.sub_zero, pow_zero, one_mul]
        dsimp [A]; rw [hcyc]
    | succ t ih =>
        intro ht
        have hlt : d - (t + 1) < d := by omega
        have hidx : d - (t + 1) + 1 = d - t := by omega
        have hst := hstep_bwd (d - (t + 1)) hlt; rw [hidx] at hst
        calc A (d - (t + 1)) ≤ β * (β ^ t * A 0) := hst.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith))
          _ = β ^ (t + 1) * A 0 := by rw [pow_succ']; ring
  have hA_mim : ∀ j < d, A j ≤ G_mim * (A 0 + 1) := fun j hj => by
    by_cases hjr : j ≤ r
    · have h1 := hA_fwd j (by omega)
      have h2 : α ^ j ≤ G_mim := (pow_le_pow_right₀ hα_gt1.le hjr).trans (le_max_left _ _)
      nlinarith [h1, h2, hA_nn 0 (Nat.zero_le d), hG_ge1]
    · set t := d - j
      have ht_le : t ≤ d - r := by dsimp [t]; omega
      have h1 := hA_bwd t (by omega)
      rw [show d - t = j by dsimp [t]; omega] at h1
      have h2 : β ^ t ≤ G_mim := (pow_le_pow_right₀ hβ_gt1.le ht_le).trans (le_max_right _ _)
      nlinarith [h1, h2, hA_nn 0 (Nat.zero_le d), hG_ge1]
  have hS_le_A0 : ((pairExpS L M d : ℕ) : ℝ) ≤ K_d * (A 0 + 1) := by
    unfold pairExpS; push_cast
    calc ∑ j ∈ Finset.range d, ((L j : ℝ) + 2 * (M j : ℝ))
        ≤ ∑ _j ∈ Finset.range d, (3 * (G_mim * (A 0 + 1))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjd := Finset.mem_range.mp hj
          have hs := (hstep_fwd j hjd).2; push_cast at hs
          linarith [hs, hA_mim j hjd]
      _ = K_d * (A 0 + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [K_d]; ring
  set S := pairExpS L M d
  have hx_wu : (x 0 + c : ℝ) ≤ C_wu * (c : ℝ) * (d : ℝ) * ((S + 1 : ℕ) : ℝ) ^ (9 : ℕ) :=
    hwu c d L M x hc hd hL hM hcyc hmin (by omega) hpair
  have hA0_le : A 0 ≤ Real.log C_0 / Real.log 2 + 9 * Real.log ((S + 1 : ℕ) : ℝ) / Real.log 2 := by
    have hx_le_C0 : (x 0 + c : ℝ) ≤ C_0 * ((S + 1 : ℕ) : ℝ) ^ (9 : ℕ) :=
      hx_wu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < x 0 + c)) hx_le_C0
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at hl
    dsimp [A]; rw [← add_div]; exact div_le_div_of_nonneg_right hl hlog2.le
  have hS_lin : (S : ℝ) ≤ A_c + B_c * Real.log ((S + 1 : ℕ) : ℝ) := by
    have hlogS_nn : 0 ≤ Real.log ((S + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.succ_pos S))
    have hB_le : 9 * K_d / Real.log 2 ≤ B_c := le_max_right _ _
    have h1 := hS_le_A0.trans (mul_le_mul_of_nonneg_left (add_le_add_left hA0_le 1) hKd_pos.le)
    dsimp [A_c]
    have hmul : K_d * (9 * Real.log ((S + 1 : ℕ) : ℝ) / Real.log 2) =
        (9 * K_d / Real.log 2) * Real.log ((S + 1 : ℕ) : ℝ) := by ring
    nlinarith [h1, hmul, hB_le, hlogS_nn]
  have hS_bd := nat_le_explicit_of_log_bound hAc_nn hBc_ge1 hS_lin
  have hS_le : S ≤ S_star := by
    exact_mod_cast hS_bd.trans (Nat.le_ceil _)
  refine ⟨hS_le, ?_⟩
  have hx_bd : (x 0 + c : ℝ) ≤ C_wu * (c : ℝ) * (d : ℝ) * ((S_star + 1 : ℕ) : ℝ) ^ (9 : ℕ) :=
    hx_wu.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : S + 1 ≤ S_star + 1)) 9)
      (by positivity))
  have hc_bd : C_wu * (c : ℝ) * (d : ℝ) * ((S_star + 1 : ℕ) : ℝ) ^ (9 : ℕ) ≤ (X_star : ℝ) :=
    Nat.le_ceil _
  exact_mod_cast (by linarith [show (0 : ℝ) < (c : ℝ) by exact_mod_cast (by omega : 0 < c)] : (x 0 : ℝ) ≤ (X_star : ℝ))

/-- **Unconditional `0`-Axiom `c = 1` All-`d` `00`-Free Cycle Finiteness (`W88-C1`).**
Direct `c = 1` corollary removing `SchlickeweiSAdicSubspaceProp` from `SB #639`. -/
theorem zeroZeroFree_d_pair_cycle_finiteness_unconditional_c1
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ (S_star X_star : ℕ),
      ∀ (L M : ℕ → ℕ) (x : ℕ → ℤ),
        (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
        (∀ j < d, (2 : ℤ) ^ L j ∣ (x j + 1)) →
        x d = x 0 → (∀ j < d, x 0 ≤ x j) → 3 ≤ x 0 →
        (∀ j < d,
          (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + 1) =
            (3 : ℤ) ^ (L j + M j) * (x j + 1) +
              2 * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
        pairExpS L M d ≤ S_star ∧ x 0 ≤ (X_star : ℤ) := by
  obtain ⟨S_star, X_star, h⟩ :=
    zeroZeroFree_d_pair_cycle_finiteness_unconditional_odd_c 1 le_rfl d hd
  refine ⟨S_star, X_star, fun L M x hL hM hdvd hcyc hmin hx0 hpair => ?_⟩
  exact h L M x hL hM hdvd hcyc hmin (by omega) (fun j hj => by simpa using hpair j hj)

end

end CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase

/- APAF Bioinformatics | ZeroZeroFreeMimNoSchlickeweiBase.lean | Approved | 2026-12-30 -/
