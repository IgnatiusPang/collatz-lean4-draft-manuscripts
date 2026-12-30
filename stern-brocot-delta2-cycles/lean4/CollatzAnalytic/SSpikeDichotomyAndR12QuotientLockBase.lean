/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SpikeQuotientLockAndPrefixTelescopingBase

/-!
# `s`-Spike Residual-Budget Dichotomy & `r_j ∈ {1, 2}` Quotient Locking (`SB #751` File 2)

Standalone pure-Mathlib, zero-axiom formalisation of `W98-B1a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero direct `MeasureTheory`, zero direct `Padic`,
zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero `Lean.ofReduceBool`;
strictly excludes `W98-B1b` per Pattern #9; `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`). Reconciles `W98-CAVEAT-3`:

1. **Unified `r_j = 2` mod-4/mod-8 lock & `q_j = 1, c = 1` impossibility (`W98-B1a`(i),
   `W98-CAVEAT-3`):**
   Exact `iff` `r_j = 2 ∧ 1 ≤ u_{j+1} ↔ v_2(3^{u_j} q_j + 3 c) = u_{j+1} + 2 ≥ 3` (separating
   `r_j = 2` from `r_j ≥ 3` where `v_2 = 2`), necessary congruence `q_j ≡ (-1)^{u_j} c [ZMOD 4]`
   (explicitly shared with `r_j ≥ 3`), and `q_j = 1, c = 1` impossibility of `r_j = 2` for
   all `u_j ≥ 1`.
2. **Unified `m`-step `{1, 2}^m` chain locking mod `2^{W_m + 1}` (`W98-B1a`(i)):**
   `2^{W_m} q_m = 3^{U_m} q_0 + c ∑ (2^{r_i} - 1) 2^{W_i} 3^{U_m - U_{i+1}}`, uniquely locking
   `q_0` modulo `2^{W_m + 1}`.
3. **General `s`-spike residual-budget dichotomy (`W98-B1a`(ii), `W98-CAVEAT-3`):**
   For every `s ≥ 1` and any positive `3x + c` `k`-circuit (`c ≥ 1`):
   - `R_rem^(s) ≤ R_0` forces `k ≤ s + R_0` and effective finiteness under
     `CollatzAnalytic.HasTwoLogMeasure 9 C₉` (closing all 2-spike cycles unconditionally);
   - `U_rem^(s) ≤ U_0` forces `k ≤ s + U_0` and the **linear-in-`U_0`** bound
     `U ≤ α^s U_0 + ((α^s - 1)/(α - 1)) log₂(x_0 + c)` and
     `S ≤ α^{s+1} U_0 + (α (α^s - 1)/(α - 1)) log₂(x_0 + c) + ((U_0 + s) c)/(x_0 ln 2)`.
   Both the conservative `+ k_max c / ln 2` bound and the tighter `+ k_max c / (x_0 ln 2)`
   bound are formalised explicitly (`W98-CAVEAT-3`).
-/

namespace CollatzAnalytic.SSpikeDichotomyAndR12QuotientLockBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.CyclicReturnBoundedDropBase
open CollatzAnalytic.SpikeQuotientLockAndPrefixTelescopingBase

/-! ## 1. Local Valuation & Parity Helpers -/

private lemma ss_val2_pow_odd (k : ℕ) {q : ℕ} (hq : q % 2 = 1) :
    padicValNat 2 (2 ^ k * q) = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two,
    Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ q), add_zero]

private lemma ss_three_pow_mod4 (u : ℕ) : 3 ^ u % 4 = if Even u then 1 else 3 := by
  induction u with
  | zero => simp
  | succ u ih =>
      rw [pow_succ']
      by_cases h : Even u
      · have hn : ¬ Even (u + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
        simp only [h, ↓reduceIte] at ih; simp only [hn, ↓reduceIte]; omega
      · have he : Even (u + 1) := by rw [Nat.even_add_one]; exact h
        simp only [h, ↓reduceIte] at ih; simp only [he, ↓reduceIte]; omega

private lemma ss_three_pow_mod8 (u : ℕ) : 3 ^ u % 8 = if Even u then 1 else 3 := by
  induction u with
  | zero => simp
  | succ u ih =>
      rw [pow_succ']
      by_cases h : Even u
      · have hn : ¬ Even (u + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
        simp only [h, ↓reduceIte] at ih; simp only [hn, ↓reduceIte]; omega
      · have he : Even (u + 1) := by rw [Nat.even_add_one]; exact h
        simp only [h, ↓reduceIte] at ih; simp only [he, ↓reduceIte]; omega

/-! ## 2. Exact `r_j = 2` Parity Lock & `q_j = 1, c = 1` Impossibility (`W98-B1a`(i)) -/

/-- **`W98-B1a`(i): Exact `r_j = 2` valuation `iff` separating `r_j = 2` from `r_j ≥ 3`
(`v_2 = 2`), necessary mod-4 congruence (`W98-CAVEAT-3`), and quotient recurrence.** -/
theorem rj2_mod4_parity_lock_and_quotient_recurrence
    {xj1 uj rj uj1 qj qj1 c : ℕ}
    (hc_odd : c % 2 = 1) (hqj1_odd : qj1 % 2 = 1) (hrj_pos : 1 ≤ rj)
    (hstep : 2 ^ rj * xj1 + c = 3 ^ uj * qj)
    (hq_next : xj1 + c = 2 ^ uj1 * qj1) :
    (rj = 2 ∧ 1 ≤ uj1 ↔ 2 ^ (uj1 + 2) * qj1 = 3 ^ uj * qj + 3 * c ∧ 1 ≤ uj1) ∧
    (1 ≤ uj1 →
      (rj = 2 ↔ padicValNat 2 (3 ^ uj * qj + 3 * c) = uj1 + 2 ∧
        3 ≤ padicValNat 2 (3 ^ uj * qj + 3 * c))) ∧
    (3 ≤ rj → 1 ≤ uj1 →
      padicValNat 2 (3 ^ uj * qj + 3 * c) = 2 ∧
      ((qj : ℤ) ≡ (if Even uj then (c : ℤ) else -(c : ℤ)) [ZMOD 4])) ∧
    (rj = 2 → 1 ≤ uj1 →
      (qj : ℤ) ≡ (if Even uj then (c : ℤ) else -(c : ℤ)) [ZMOD 4]) := by
  have hx_odd_of_u1 : 1 ≤ uj1 → xj1 % 2 = 1 := fun hu1 => by
    have hd : 2 ∣ 2 ^ uj1 * qj1 := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    rw [← hq_next] at hd; omega
  have hiff_eq : rj = 2 ∧ 1 ≤ uj1 ↔ 2 ^ (uj1 + 2) * qj1 = 3 ^ uj * qj + 3 * c ∧ 1 ≤ uj1 := by
    constructor
    · rintro ⟨rfl, hu1⟩
      exact ⟨by rw [pow_add]; linarith [hstep, congrArg (4 * ·) hq_next], hu1⟩
    · rintro ⟨heq, hu1⟩
      have hx_odd := hx_odd_of_u1 hu1
      have h4x : 4 * xj1 + c = 3 ^ uj * qj := by
        rw [pow_add] at heq; linarith [congrArg (4 * ·) hq_next, heq]
      have hmul : 2 ^ rj * xj1 = 2 ^ 2 * xj1 := by
        have : 2 ^ rj * xj1 = 4 * xj1 := by omega
        simpa using this
      exact ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.eq_of_mul_eq_mul_right (by omega : 0 < xj1) hmul), hu1⟩
  have hmod4 : 4 ∣ 3 ^ uj * qj + 3 * c →
      (qj : ℤ) ≡ (if Even uj then (c : ℤ) else -(c : ℤ)) [ZMOD 4] := fun ⟨k, hk⟩ => by
    have h3m := ss_three_pow_mod4 uj
    by_cases he : Even uj
    · simp only [he, ↓reduceIte] at h3m ⊢
      have hm := congrArg (· % 4) hk; rw [Nat.add_mod, Nat.mul_mod, h3m] at hm
      exact Int.modEq_iff_dvd.mpr ⟨((c : ℤ) - (qj : ℤ)) / 4, by omega⟩
    · simp only [he, ↓reduceIte] at h3m ⊢
      have hm := congrArg (· % 4) hk; rw [Nat.add_mod, Nat.mul_mod, h3m] at hm
      exact Int.modEq_iff_dvd.mpr ⟨(-(c : ℤ) - (qj : ℤ)) / 4, by omega⟩
  have hv_ge3 : 3 ≤ rj → 1 ≤ uj1 → padicValNat 2 (3 ^ uj * qj + 3 * c) = 2 := fun hr3 _hu1 => by
    have h2r : 2 ^ rj = 4 * 2 ^ (rj - 2) := by
      conv_lhs => rw [show rj = 2 + (rj - 2) by omega, pow_add]; norm_num
    have heq : 3 ^ uj * qj + 3 * c = 2 ^ 2 * (2 ^ (rj - 2) * xj1 + c) := by
      calc 3 ^ uj * qj + 3 * c = 2 ^ rj * xj1 + 4 * c := by linarith [hstep]
        _ = 4 * 2 ^ (rj - 2) * xj1 + 4 * c := by rw [h2r]
        _ = 2 ^ 2 * (2 ^ (rj - 2) * xj1 + c) := by ring
    have hodd : (2 ^ (rj - 2) * xj1 + c) % 2 = 1 := by
      have h2d : 2 ^ (rj - 2) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
      rw [Nat.add_mod, Nat.mul_mod, h2d]; omega
    rw [heq]; exact ss_val2_pow_odd 2 hodd
  have hv_r1 : rj = 1 → 1 ≤ uj1 → padicValNat 2 (3 ^ uj * qj + 3 * c) = 1 := fun hr1 hu1 => by
    subst hr1; have hx_odd := hx_odd_of_u1 hu1
    have heq : 3 ^ uj * qj + 3 * c = 2 ^ 1 * (xj1 + 2 * c) := by linarith [hstep]
    rw [heq]; exact ss_val2_pow_odd 1 (by omega)
  refine ⟨hiff_eq, fun hu1 => ?_, fun hr3 hu1 => ?_, fun hr2 hu1 => ?_⟩
  · constructor
    · intro hr2
      rw [← (hiff_eq.mp ⟨hr2, hu1⟩).1, ss_val2_pow_odd (uj1 + 2) hqj1_odd]; exact ⟨rfl, by omega⟩
    · rintro ⟨_, hge3⟩; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hv_r1 (by omega) hu1; omega
      · have := hv_ge3 (by omega) hu1; omega
  · have h2r : 2 ^ rj = 4 * 2 ^ (rj - 2) := by
      conv_lhs => rw [show rj = 2 + (rj - 2) by omega, pow_add]; norm_num
    have hd4 : 4 ∣ 3 ^ uj * qj + 3 * c := ⟨2 ^ (rj - 2) * xj1 + c, by
      calc 3 ^ uj * qj + 3 * c = 2 ^ rj * xj1 + 4 * c := by linarith [hstep]
        _ = 4 * 2 ^ (rj - 2) * xj1 + 4 * c := by rw [h2r]
        _ = 4 * (2 ^ (rj - 2) * xj1 + c) := by ring⟩
    exact ⟨hv_ge3 hr3 hu1, hmod4 hd4⟩
  · have hd4 : 4 ∣ 3 ^ uj * qj + 3 * c := by
      rw [← (hiff_eq.mp ⟨hr2, hu1⟩).1]
      exact dvd_mul_of_dvd_left (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)) _
    exact hmod4 hd4

/-- **`W98-B1a`(i): Pure-power `q_j = 1, c = 1` impossibility of `r_j = 2` for all `u_j ≥ 1`.** -/
theorem pure_power_q1_rj2_impossible
    {uj rj uj1 xj1 qj1 : ℕ}
    (_hu : 1 ≤ uj) (hu1 : 1 ≤ uj1)
    (hstep : 2 ^ rj * xj1 + 1 = 3 ^ uj) (hq_next : xj1 + 1 = 2 ^ uj1 * qj1) :
    rj ≠ 2 := by
  intro hr2; subst hr2
  have hd8 : 8 ∣ 3 ^ uj + 3 := by
    have heq : 3 ^ uj + 3 = 2 ^ (uj1 + 2) * qj1 := by
      rw [pow_add]; linarith [hstep, congrArg (4 * ·) hq_next]
    rw [heq]
    exact dvd_mul_of_dvd_left (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 (by omega)) _
  have hm := ss_three_pow_mod8 uj
  by_cases h : Even uj <;> simp only [h, ↓reduceIte] at hm <;> omega

/-! ## 3. Unified `m`-Step `{1, 2}^m` Chain Quotient Locking (`W98-B1a`(i)) -/

/-- Partial `{1, 2}` exponent sum `W_i = ∑_{t < i} (u_{t+1} + r_t)`. -/
def prefWR (us rs : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ t ∈ Finset.range i, (us (t + 1) + rs t)

/-- **`W98-B1a`(i): Unified `m`-step `{1, 2}^m` chain locking modulo `2^{W_m + 1}`.** -/
theorem mstep_r12_quotient_carry_locking
    {m : ℕ} (us rs qs : ℕ → ℕ) {c : ℕ}
    (hr12 : ∀ i < m, rs i = 1 ∨ rs i = 2)
    (hrec : ∀ i < m, 2 ^ (us (i + 1) + rs i) * qs (i + 1) =
      3 ^ us i * qs i + (2 ^ rs i - 1) * c) :
    let K := c * ∑ i ∈ Finset.range m,
      (2 ^ rs i - 1) * 2 ^ prefWR us rs i * 3 ^ suffixSum us m (i + 1)
    2 ^ prefWR us rs m * qs m = 3 ^ prefU us m * qs 0 + K ∧
    (∀ i < m, (rs i = 1 → (2 ^ rs i - 1) = 1) ∧ (rs i = 2 → (2 ^ rs i - 1) = 3)) ∧
    (∀ q0' qm' : ℕ, 2 ^ prefWR us rs m * qm' = 3 ^ prefU us m * q0' + K →
      (qm' : ℤ) ≡ (qs m : ℤ) [ZMOD 2] →
      (2 : ℤ) ^ (prefWR us rs m + 1) ∣ (q0' : ℤ) - (qs 0 : ℤ)) := by
  have _ := hr12
  have hmain : ∀ n ≤ m, 2 ^ prefWR us rs n * qs n = 3 ^ prefU us n * qs 0 +
      c * ∑ i ∈ Finset.range n,
        (2 ^ rs i - 1) * 2 ^ prefWR us rs i * 3 ^ suffixSum us n (i + 1) := by
    intro n; induction n with
    | zero => intro _; simp [prefWR, prefU]
    | succ n ih =>
        intro hn
        have hW : prefWR us rs (n + 1) = prefWR us rs n + (us (n + 1) + rs n) := Finset.sum_range_succ _ n
        have hU : prefU us (n + 1) = prefU us n + us n := Finset.sum_range_succ _ n
        have hsum_step :
            ∑ i ∈ Finset.range (n + 1),
              (2 ^ rs i - 1) * 2 ^ prefWR us rs i * 3 ^ suffixSum us (n + 1) (i + 1) =
              3 ^ us n * ∑ i ∈ Finset.range n,
                (2 ^ rs i - 1) * 2 ^ prefWR us rs i * 3 ^ suffixSum us n (i + 1) +
                (2 ^ rs n - 1) * 2 ^ prefWR us rs n := by
          rw [Finset.sum_range_succ, Finset.mul_sum]; congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hs : suffixSum us (n + 1) (i + 1) = suffixSum us n (i + 1) + us n :=
              Finset.sum_Ico_succ_top (by have := Finset.mem_range.mp hi; omega) _
            rw [hs, pow_add]; ring
          · simp [suffixSum]
        rw [hW, pow_add, mul_assoc, hrec n (by omega), mul_add, hU, pow_add, hsum_step]
        linarith [congrArg (3 ^ us n * ·) (ih (by omega))]
  have heq := hmain m le_rfl
  refine ⟨heq, fun i _ => ⟨fun h => by simp [h], fun h => by simp [h]⟩, fun q0' qm' heq' hmod => ?_⟩
  have hdiff : (2 : ℤ) ^ prefWR us rs m * ((qm' : ℤ) - (qs m : ℤ)) =
      (3 : ℤ) ^ prefU us m * ((q0' : ℤ) - (qs 0 : ℤ)) := by
    have h1 : (2 : ℤ) ^ prefWR us rs m * (qs m : ℤ) = (3 : ℤ) ^ prefU us m * (qs 0 : ℤ) +
        (c : ℤ) * ∑ i ∈ Finset.range m,
          ((2 ^ rs i - 1 : ℕ) : ℤ) * (2 : ℤ) ^ prefWR us rs i * (3 : ℤ) ^ suffixSum us m (i + 1) := by exact_mod_cast heq
    have h2 : (2 : ℤ) ^ prefWR us rs m * (qm' : ℤ) = (3 : ℤ) ^ prefU us m * (q0' : ℤ) +
        (c : ℤ) * ∑ i ∈ Finset.range m,
          ((2 ^ rs i - 1 : ℕ) : ℤ) * (2 : ℤ) ^ prefWR us rs i * (3 : ℤ) ^ suffixSum us m (i + 1) := by exact_mod_cast heq'
    linarith
  have hd2 : (2 : ℤ) ^ (prefWR us rs m + 1) ∣ (3 : ℤ) ^ prefU us m * ((q0' : ℤ) - (qs 0 : ℤ)) := by
    rw [← hdiff, pow_succ]; exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp hmod.symm)
  exact (((Int.isCoprime_iff_nat_coprime (a := (2 : ℤ)) (b := (3 : ℤ))).mpr
    (by decide)).pow_left.pow_right).dvd_of_dvd_mul_left hd2

/-! ## 4. Universal `s`-Spike Linear-in-`U₀` & Residual-Budget Dichotomy (`W98-B1a`(ii)) -/

/-- Exact conservative fixed-`R₀` RHS for `s`-spike cycles (`HasTwoLogMeasure 9 C₉`). -/
def sSpikeFixedR0Rhs (s R0 c : ℕ) (C₉ S : ℝ) : ℝ :=
  let α : ℝ := Real.log 3 / Real.log 2; let k : ℕ := s + R0
  (α * (α ^ k - 1) / (α - 1)) * (Real.log (C₉ * (k : ℝ) * (c : ℝ) * S ^ 9 + (c : ℝ)) / Real.log 2) +
    ((k * c : ℕ) : ℝ) / Real.log 2

/-- Exact conservative linear-exponent bounded-`U₀` RHS for `s`-spike cycles. -/
def sSpikeBoundedU0Rhs (s U0 c : ℕ) (C₉ S : ℝ) : ℝ :=
  let α : ℝ := Real.log 3 / Real.log 2; let k : ℕ := s + U0
  α ^ (s + 1) * (U0 : ℝ) +
    (α * (α ^ s - 1) / (α - 1)) * (Real.log (C₉ * (k : ℝ) * (c : ℝ) * S ^ 9 + (c : ℝ)) / Real.log 2) +
    ((k * c : ℕ) : ℝ) / Real.log 2

/-- Exact tighter `x₀`-denominator linear-exponent bounded-`U₀` RHS (`W98-CAVEAT-3`). -/
def sSpikeBoundedU0TightRhs (s U0 c x0 : ℕ) (C₉ S : ℝ) : ℝ :=
  let α : ℝ := Real.log 3 / Real.log 2; let k : ℕ := s + U0
  α ^ (s + 1) * (U0 : ℝ) +
    (α * (α ^ s - 1) / (α - 1)) * (Real.log (C₉ * (k : ℝ) * (c : ℝ) * S ^ 9 + (c : ℝ)) / Real.log 2) +
    ((k * c : ℕ) : ℝ) / ((x0 : ℝ) * Real.log 2)

private lemma ss_log_sublin (A B D : ℝ) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) :
    ∃ Smax : ℝ, 2 ≤ Smax ∧ ∀ S : ℝ, Smax ≤ S → A * Real.log (B * S ^ 9 + D) + D < S := by
  set M := max (A * Real.log (B + D) + D) 0
  refine ⟨max 2 (max (4 * M) ((36 * A) ^ 2 + 1)), le_max_left _ _, fun S hS => ?_⟩
  have hS2 : 2 ≤ S := le_trans (le_max_left _ _) hS
  have hS_4M : 4 * M ≤ S := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hS
  have hS_A : (36 * A) ^ 2 + 1 ≤ S := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hS
  have hS9 : 1 ≤ S ^ 9 := one_le_pow₀ (by linarith)
  have hlog_le : Real.log (B * S ^ 9 + D) ≤ Real.log (B + D) + 9 * Real.log S := by
    calc Real.log (B * S ^ 9 + D) ≤ Real.log ((B + D) * S ^ 9) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log (B + D) + 9 * Real.log S := by rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; ring
  have hlS : Real.log S ≤ 2 * Real.sqrt S := by
    have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < S))
    have he : Real.log S = 2 * Real.log (Real.sqrt S) := by
      have := congrArg Real.log (Real.sq_sqrt (by linarith : 0 ≤ S))
      rw [Real.log_pow] at this; push_cast at this; linarith
    linarith
  have hAlog : 9 * A * Real.log S < S / 2 := by
    have h2 : 36 * A < Real.sqrt S := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 36 * A)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    nlinarith [hlS, h2, Real.mul_self_sqrt (by linarith : 0 ≤ S), Real.sqrt_pos.mpr (by linarith : 0 < S)]
  have hM : A * Real.log (B + D) + D ≤ S / 4 := by linarith [le_max_left (A * Real.log (B + D) + D) 0]
  nlinarith [hlog_le, hA, hAlog, hM]

private lemma ss_spike_geom_induction {k : ℕ} (us : ℕ → ℕ) (L : ℕ → ℝ) (J : Finset ℕ)
    (_hJ : J ⊆ Finset.range k) {α : ℝ} (hα : 1 < α) (_hL_nn : ∀ j ≤ k, 0 ≤ L j)
    (hstep : ∀ j < k, L (j + 1) ≤ L j + (α - 1) * (us j : ℝ))
    (hu_le : ∀ j < k, (us j : ℝ) ≤ L j) :
    ∀ (n : ℕ), n ≤ k →
      let sn := (J.filter (· < n)).card
      let gn := ∑ j ∈ (Finset.range n) \ J, (us j : ℝ)
      L n ≤ α ^ sn * (L 0 + (α - 1) * gn) ∧
      (∑ j ∈ Finset.range n, (us j : ℝ)) ≤
        α ^ sn * gn + ((α ^ sn - 1) / (α - 1)) * L 0 := by
  intro n; induction n with
  | zero => intro _; simp
  | succ n ih =>
      intro hn
      have hih := ih (by omega)
      set sn := (J.filter (· < n)).card
      set gn := ∑ j ∈ (Finset.range n) \ J, (us j : ℝ)
      have hαm1 : 0 < α - 1 := by linarith
      by_cases hmem : n ∈ J
      · have hfilt : J.filter (· < n + 1) = insert n (J.filter (· < n)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨hx, hlt⟩; by_cases hx' : x = n
            · exact Or.inl hx'
            · exact Or.inr ⟨hx, by omega⟩
          · rintro (rfl | ⟨hx, hlt⟩)
            · exact ⟨hmem, Nat.lt_succ_self _⟩
            · exact ⟨hx, Nat.lt_trans hlt (Nat.lt_succ_self _)⟩
        have hsn1 : (J.filter (· < n + 1)).card = sn + 1 := by
          rw [hfilt, Finset.card_insert_of_notMem (by simp)]
        have hsdiff : (Finset.range (n + 1)) \ J = (Finset.range n) \ J := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_range]; constructor
          · rintro ⟨hlt, hnm⟩; exact ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun he => hnm (he ▸ hmem)), hnm⟩
          · rintro ⟨hlt, hnm⟩; exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self _), hnm⟩
        have hL1 : L (n + 1) ≤ α ^ (sn + 1) * (L 0 + (α - 1) * gn) := by
          rw [pow_succ']; nlinarith [hstep n (by omega), hu_le n (by omega), hih.1, hαm1]
        have hU1 : (∑ j ∈ Finset.range (n + 1), (us j : ℝ)) ≤
            α ^ (sn + 1) * gn + ((α ^ (sn + 1) - 1) / (α - 1)) * L 0 := by
          rw [Finset.sum_range_succ]
          have hgeom : (α ^ sn - 1) / (α - 1) + α ^ sn = (α ^ (sn + 1) - 1) / (α - 1) := by
            rw [pow_succ']; field_simp [hαm1.ne']; ring
          have hterm : α ^ sn * gn + α ^ sn * ((α - 1) * gn) = α ^ (sn + 1) * gn := by
            rw [pow_succ']; ring
          have hsum_L := add_le_add hih.2 (le_trans (hu_le n (by omega)) hih.1)
          linarith [hsum_L, hterm, congrArg (· * L 0) hgeom]
        rw [hsn1, hsdiff]; exact ⟨hL1, hU1⟩
      · have hfilt : J.filter (· < n + 1) = J.filter (· < n) := by
          ext x; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hx, hlt⟩; exact ⟨hx, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun he => hmem (he ▸ hx))⟩
          · rintro ⟨hx, hlt⟩; exact ⟨hx, Nat.lt_trans hlt (Nat.lt_succ_self _)⟩
        have hsdiff : (Finset.range (n + 1)) \ J = insert n ((Finset.range n) \ J) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert]; constructor
          · rintro ⟨hlt, hnm⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
            · exact Or.inl rfl
            · exact Or.inr ⟨hlt', hnm⟩
          · rintro (hx_eq | ⟨hlt, hnm⟩)
            · subst hx_eq; exact ⟨Nat.lt_succ_self _, hmem⟩
            · exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self _), hnm⟩
        have hgn1 : ∑ j ∈ (Finset.range (n + 1)) \ J, (us j : ℝ) = gn + (us n : ℝ) := by
          rw [hsdiff, Finset.sum_insert (by simp)]; ring
        have h1_le_ap : 1 ≤ α ^ sn := one_le_pow₀ hα.le
        have hL1 : L (n + 1) ≤ α ^ sn * (L 0 + (α - 1) * (gn + (us n : ℝ))) := by
          have hs := hstep n (by omega)
          have hmul : (α - 1) * (us n : ℝ) ≤ α ^ sn * ((α - 1) * (us n : ℝ)) :=
            le_mul_of_one_le_left (mul_nonneg hαm1.le (Nat.cast_nonneg _)) h1_le_ap
          linarith [hs, hih.1, hmul]
        have hU1 : (∑ j ∈ Finset.range (n + 1), (us j : ℝ)) ≤
            α ^ sn * (gn + (us n : ℝ)) + ((α ^ sn - 1) / (α - 1)) * L 0 := by
          rw [Finset.sum_range_succ]
          nlinarith [hih.2, h1_le_ap, (Nat.cast_nonneg (us n) : (0 : ℝ) ≤ (us n : ℝ))]
        rw [hfilt, hgn1]; exact ⟨hL1, hU1⟩

/-- **`W98-B1a`(ii): Universal `s`-spike residual-budget dichotomy (`∀ s ≥ 1`, exact Lean
`HasTwoLogMeasure 9 C₉`, `W98-CAVEAT-3`).** -/
theorem s_spike_linear_exponent_and_residual_dichotomy :
    (∀ (uj rj xj xj1 qj c : ℕ), 1 ≤ c → 1 ≤ rj →
      xj + c = 2 ^ uj * qj → 2 ^ rj * xj1 + c = 3 ^ uj * qj →
      2 ^ uj * (xj1 + c) ≤ 3 ^ uj * (xj + c)) ∧
    (∀ {k : ℕ} (us rs xs qs : ℕ → ℕ) {c : ℕ} (J : Finset ℕ) (U0 : ℕ),
      1 ≤ k → 1 ≤ c → (∀ j < k, 1 ≤ us j) → (∀ j < k, 1 ≤ rs j) →
      (∀ j ≤ k, 1 ≤ xs j) → (∀ j < k, xs 0 ≤ xs j) → (∀ j < k, 1 ≤ qs j) →
      xs k = xs 0 →
      (∀ j < k, xs j + c = 2 ^ us j * qs j) →
      (∀ j < k, 2 ^ rs j * xs (j + 1) + c = 3 ^ us j * qs j) →
      J ⊆ Finset.range k → (∑ j ∈ (Finset.range k) \ J, us j) ≤ U0 →
      let α : ℝ := Real.log 3 / Real.log 2
      let U : ℕ := ∑ j ∈ Finset.range k, us j
      let S : ℕ := ∑ j ∈ Finset.range k, (us j + rs j)
      let s : ℕ := J.card
      k ≤ s + U0 ∧
      (U : ℝ) ≤ α ^ s * (U0 : ℝ) + ((α ^ s - 1) / (α - 1)) *
        (Real.log ((xs 0 + c : ℕ) : ℝ) / Real.log 2) ∧
      (S : ℝ) ≤ α ^ (s + 1) * (U0 : ℝ) + (α * (α ^ s - 1) / (α - 1)) *
        (Real.log ((xs 0 + c : ℕ) : ℝ) / Real.log 2) +
        ((k * c : ℕ) : ℝ) / ((xs 0 : ℝ) * Real.log 2) ∧
      (S : ℝ) ≤ α ^ (s + 1) * (U0 : ℝ) + (α * (α ^ s - 1) / (α - 1)) *
        (Real.log ((xs 0 + c : ℕ) : ℝ) / Real.log 2) +
        ((k * c : ℕ) : ℝ) / Real.log 2) ∧
    (∀ {k : ℕ} (rs : ℕ → ℕ) (J : Finset ℕ) (R0 : ℕ),
      (∀ j < k, 1 ≤ rs j) → J ⊆ Finset.range k →
      (∑ j ∈ (Finset.range k) \ J, rs j) ≤ R0 → k ≤ J.card + R0) ∧
    (∀ (s R0 U0 c : ℕ) (C₉ : ℝ), 1 ≤ s → 1 ≤ c → 0 < C₉ →
      (∃ Smax : ℝ, 2 ≤ Smax ∧ ∀ S : ℝ, Smax ≤ S → sSpikeFixedR0Rhs s R0 c C₉ S < S) ∧
      (∃ Smax : ℝ, 2 ≤ Smax ∧ ∀ S : ℝ, Smax ≤ S → sSpikeBoundedU0Rhs s U0 c C₉ S < S)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα := alpha_log2_three_bounds
  have hsingle : ∀ (uj rj xj xj1 qj c : ℕ), 1 ≤ c → 1 ≤ rj →
      xj + c = 2 ^ uj * qj → 2 ^ rj * xj1 + c = 3 ^ uj * qj →
      2 ^ uj * (xj1 + c) ≤ 3 ^ uj * (xj + c) := fun uj rj xj xj1 qj c _hc hr hq hst => by
    have h2r : 2 ≤ 2 ^ rj := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
    have h2le3 : 2 ^ uj ≤ 3 ^ uj := Nat.pow_le_pow_left (by decide) _
    have h1 : 2 * (xj1 + c) ≤ 3 ^ uj * qj + c := by
      calc 2 * (xj1 + c) = 2 * xj1 + 2 * c := by ring
        _ ≤ 2 ^ rj * xj1 + 2 * c := Nat.add_le_add_right (Nat.mul_le_mul_right _ h2r) _
        _ = 3 ^ uj * qj + c := by rw [← hst]; ring
    have h2 : 2 ^ uj * (2 * (xj1 + c)) ≤ 2 ^ uj * (3 ^ uj * qj + c) := Nat.mul_le_mul_left _ h1
    have h3 : 2 ^ uj * (3 ^ uj * qj + c) ≤ 2 * (3 ^ uj * (xj + c)) := by
      have hmul : 2 ^ uj * (3 ^ uj * qj) = 3 ^ uj * (xj + c) := by rw [hq]; ring
      rw [mul_add, hmul]
      calc 3 ^ uj * (xj + c) + 2 ^ uj * c
          ≤ 3 ^ uj * (xj + c) + 3 ^ uj * (xj + c) :=
            Nat.add_le_add_left (Nat.mul_le_mul h2le3 (Nat.le_add_left c xj)) _
        _ = 2 * (3 ^ uj * (xj + c)) := by ring
    exact Nat.le_of_mul_le_mul_left (by linarith) (by decide : 0 < 2)
  refine ⟨hsingle, ?_, ?_, ?_⟩
  · intro k us rs xs qs c J U0 _hk hc hu hr hx hmin hq hx_cyc hqd hst hJ hUrem
    set α : ℝ := Real.log 3 / Real.log 2
    have hα_gt1 : 1 < α := by dsimp [α]; linarith [hα.1]
    have hα_pos : 0 < α := by linarith
    have hk_le : k ≤ J.card + U0 := by
      have hcard : k = J.card + ((Finset.range k) \ J).card := by
        have := Finset.card_sdiff_add_card_eq_card hJ; rw [Finset.card_range] at this; omega
      have hsum : ((Finset.range k) \ J).card ≤ ∑ j ∈ (Finset.range k) \ J, us j := by
        calc ((Finset.range k) \ J).card = ∑ _j ∈ (Finset.range k) \ J, 1 := by simp
          _ ≤ ∑ j ∈ (Finset.range k) \ J, us j :=
              Finset.sum_le_sum fun j hj => hu j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
      omega
    let L : ℕ → ℝ := fun j => Real.log ((xs j + c : ℕ) : ℝ) / Real.log 2
    have hL_nn : ∀ j ≤ k, 0 ≤ L j := fun j hj =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by have := hx j hj; omega : 1 ≤ xs j + c))) hl2.le
    have hL_step : ∀ j < k, L (j + 1) ≤ L j + (α - 1) * (us j : ℝ) := fun j hj => by
      have hs := hsingle (us j) (rs j) (xs j) (xs (j + 1)) (qs j) c hc (hr j hj) (hqd j hj) (hst j hj)
      have hsr : (2 : ℝ) ^ us j * ((xs (j + 1) + c : ℕ) : ℝ) ≤ (3 : ℝ) ^ us j * ((xs j + c : ℕ) : ℝ) := by exact_mod_cast hs
      have hl := Real.log_le_log (by exact_mod_cast Nat.mul_pos (by positivity) (by have := hx (j + 1) (by omega); omega)) hsr
      rw [Real.log_mul (by positivity) (by exact_mod_cast (by have := hx (j + 1) (by omega); omega : xs (j + 1) + c ≠ 0)),
        Real.log_mul (by positivity) (by exact_mod_cast (by have := hx j (by omega); omega : xs j + c ≠ 0)),
        Real.log_pow, Real.log_pow] at hl
      have hdiv := div_le_div_of_nonneg_right hl hl2.le
      dsimp [L, α]
      have h1 : ((us j : ℝ) * Real.log 2 + Real.log ((xs (j + 1) + c : ℕ) : ℝ)) / Real.log 2 =
          (us j : ℝ) + Real.log ((xs (j + 1) + c : ℕ) : ℝ) / Real.log 2 := by field_simp [hl2.ne']
      have h2 : ((us j : ℝ) * Real.log 3 + Real.log ((xs j + c : ℕ) : ℝ)) / Real.log 2 =
          (us j : ℝ) * (Real.log 3 / Real.log 2) + Real.log ((xs j + c : ℕ) : ℝ) / Real.log 2 := by field_simp [hl2.ne']
      linarith
    have hu_le : ∀ j < k, (us j : ℝ) ≤ L j := fun j hj => by
      have h2u : (2 : ℝ) ^ us j ≤ ((xs j + c : ℕ) : ℝ) := by
        exact_mod_cast (by rw [hqd j hj]; exact Nat.le_mul_of_pos_right _ (hq j hj))
      have hl := Real.log_le_log (by positivity) h2u
      rw [Real.log_pow] at hl; dsimp [L]; exact (le_div_iff₀ hl2).mpr hl
    have hind := (ss_spike_geom_induction us L J hJ hα_gt1 hL_nn hL_step hu_le k le_rfl).2
    rw [Finset.filter_true_of_mem fun j hj => Finset.mem_range.mp (hJ hj)] at hind
    have hUrem_r : (∑ j ∈ (Finset.range k) \ J, (us j : ℝ)) ≤ (U0 : ℝ) := by exact_mod_cast hUrem
    have hU_bd : ((∑ j ∈ Finset.range k, us j : ℕ) : ℝ) ≤
        α ^ J.card * (U0 : ℝ) + ((α ^ J.card - 1) / (α - 1)) * L 0 := by
      push_cast; nlinarith [hind, hUrem_r, (show 0 < α ^ J.card by positivity)]
    have hprod_le : (2 : ℝ) ^ (∑ j ∈ Finset.range k, (us j + rs j)) ≤
        (3 : ℝ) ^ (∑ j ∈ Finset.range k, us j) * (1 + (c : ℝ) / (xs 0 : ℝ)) ^ k := by
      have hstep_p : ∀ j < k, (2 : ℝ) ^ (us j + rs j) * (xs (j + 1) : ℝ) ≤
          (3 : ℝ) ^ us j * (xs j : ℝ) * (1 + (c : ℝ) / (xs 0 : ℝ)) := fun j hj => by
        have h1 : (2 : ℝ) ^ (us j + rs j) * (xs (j + 1) : ℝ) ≤ (3 : ℝ) ^ us j * ((xs j : ℝ) + (c : ℝ)) := by
          have hn : 2 ^ (us j + rs j) * xs (j + 1) ≤ 3 ^ us j * (xs j + c) := by
            rw [pow_add, mul_assoc, hqd j hj]
            calc 2 ^ us j * (2 ^ rs j * xs (j + 1)) ≤ 2 ^ us j * (3 ^ us j * qs j) :=
                  Nat.mul_le_mul_left _ (by have := hst j hj; omega)
              _ = 3 ^ us j * (2 ^ us j * qs j) := by ring
          exact_mod_cast hn
        have hx0p : (0 : ℝ) < (xs 0 : ℝ) := by exact_mod_cast hx 0 (Nat.zero_le k)
        have h2 : (xs j : ℝ) + (c : ℝ) ≤ (xs j : ℝ) * (1 + (c : ℝ) / (xs 0 : ℝ)) := by
          have hxj_ge : (xs 0 : ℝ) ≤ (xs j : ℝ) := by exact_mod_cast hmin j hj
          have hc_le : (c : ℝ) ≤ (xs j : ℝ) * ((c : ℝ) / (xs 0 : ℝ)) := by
            rw [mul_div_assoc', le_div_iff₀ hx0p, mul_comm (xs j : ℝ) (c : ℝ)]
            exact mul_le_mul_of_nonneg_left hxj_ge (Nat.cast_nonneg c)
          linarith
        nlinarith [h1, h2, (show (0 : ℝ) < (3 : ℝ) ^ us j by positivity)]
      have hprod : ∀ n ≤ k,
          (2 : ℝ) ^ (∑ j ∈ Finset.range n, (us j + rs j)) * (xs n : ℝ) ≤
          (3 : ℝ) ^ (∑ j ∈ Finset.range n, us j) * (xs 0 : ℝ) * (1 + (c : ℝ) / (xs 0 : ℝ)) ^ n := by
        intro n; induction n with
        | zero => intro _; simp
        | succ n ih =>
            intro hn
            rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_add (2 : ℝ), pow_add (3 : ℝ), pow_succ]
            have hih := ih (by omega); have hs := hstep_p n (by omega)
            calc (2 : ℝ) ^ (∑ j ∈ Finset.range n, (us j + rs j)) * (2 : ℝ) ^ (us n + rs n) * (xs (n + 1) : ℝ)
                = (2 : ℝ) ^ (∑ j ∈ Finset.range n, (us j + rs j)) * ((2 : ℝ) ^ (us n + rs n) * (xs (n + 1) : ℝ)) := by ring
              _ ≤ (2 : ℝ) ^ (∑ j ∈ Finset.range n, (us j + rs j)) * ((3 : ℝ) ^ us n * (xs n : ℝ) * (1 + (c : ℝ) / (xs 0 : ℝ))) :=
                  mul_le_mul_of_nonneg_left hs (by positivity)
              _ = ((3 : ℝ) ^ us n * (1 + (c : ℝ) / (xs 0 : ℝ))) * ((2 : ℝ) ^ (∑ j ∈ Finset.range n, (us j + rs j)) * (xs n : ℝ)) := by ring
              _ ≤ ((3 : ℝ) ^ us n * (1 + (c : ℝ) / (xs 0 : ℝ))) * ((3 : ℝ) ^ (∑ j ∈ Finset.range n, us j) * (xs 0 : ℝ) * (1 + (c : ℝ) / (xs 0 : ℝ)) ^ n) :=
                  mul_le_mul_of_nonneg_left hih (by positivity)
              _ = (3 : ℝ) ^ (∑ j ∈ Finset.range n, us j) * (3 : ℝ) ^ us n * (xs 0 : ℝ) * ((1 + (c : ℝ) / (xs 0 : ℝ)) ^ n * (1 + (c : ℝ) / (xs 0 : ℝ))) := by ring
      have hp := hprod k le_rfl; rw [hx_cyc] at hp
      have hx0p : (0 : ℝ) < (xs 0 : ℝ) := by exact_mod_cast (by have := hx 0 (Nat.zero_le k); omega : 0 < xs 0)
      exact le_of_mul_le_mul_right (by linarith [hp]) hx0p
    have hS_bd : ((∑ j ∈ Finset.range k, (us j + rs j) : ℕ) : ℝ) ≤
        α * ((∑ j ∈ Finset.range k, us j : ℕ) : ℝ) + ((k * c : ℕ) : ℝ) / ((xs 0 : ℝ) * Real.log 2) := by
      have hl := Real.log_le_log (by positivity) hprod_le
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
      have h1c := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (c : ℝ) / (xs 0 : ℝ))
      have hdiv := div_le_div_of_nonneg_right hl hl2.le
      rw [mul_div_assoc, div_self hl2.ne', mul_one, add_div] at hdiv
      have hrew : ((∑ j ∈ Finset.range k, us j : ℕ) : ℝ) * Real.log 3 / Real.log 2 =
          α * ((∑ j ∈ Finset.range k, us j : ℕ) : ℝ) := by dsimp [α]; ring
      have hrew2 : (k : ℝ) * ((c : ℝ) / (xs 0 : ℝ)) / Real.log 2 =
          ((k * c : ℕ) : ℝ) / ((xs 0 : ℝ) * Real.log 2) := by push_cast; ring
      have hlog_c : (k : ℝ) * Real.log (1 + (c : ℝ) / (xs 0 : ℝ)) / Real.log 2 ≤
          ((k * c : ℕ) : ℝ) / ((xs 0 : ℝ) * Real.log 2) := by
        rw [← hrew2]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)) hl2.le
      linarith
    have hS_tight : ((∑ j ∈ Finset.range k, (us j + rs j) : ℕ) : ℝ) ≤
        α ^ (J.card + 1) * (U0 : ℝ) + (α * (α ^ J.card - 1) / (α - 1)) * L 0 +
          ((k * c : ℕ) : ℝ) / ((xs 0 : ℝ) * Real.log 2) := by
      have hm := mul_le_mul_of_nonneg_left hU_bd hα_pos.le
      rw [show α * (α ^ J.card * (U0 : ℝ) + (α ^ J.card - 1) / (α - 1) * L 0) =
          α ^ (J.card + 1) * (U0 : ℝ) + α * (α ^ J.card - 1) / (α - 1) * L 0 by rw [pow_succ']; ring] at hm
      linarith
    have htail_le : ((k * c : ℕ) : ℝ) / ((xs 0 : ℝ) * Real.log 2) ≤ ((k * c : ℕ) : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl2 (by
        have : (1 : ℝ) ≤ (xs 0 : ℝ) := by exact_mod_cast hx 0 (Nat.zero_le k)
        nlinarith [hl2])
    have hS_cons : ((∑ j ∈ Finset.range k, (us j + rs j) : ℕ) : ℝ) ≤
        α ^ (J.card + 1) * (U0 : ℝ) + (α * (α ^ J.card - 1) / (α - 1)) * L 0 +
          ((k * c : ℕ) : ℝ) / Real.log 2 := by linarith [hS_tight, htail_le]
    exact ⟨hk_le, by simpa [L] using hU_bd, by simpa [L] using hS_tight, by simpa [L] using hS_cons⟩
  · intro k rs J R0 hr hJ hRrem
    have hcard : k = J.card + ((Finset.range k) \ J).card := by
      have := Finset.card_sdiff_add_card_eq_card hJ; rw [Finset.card_range] at this; omega
    have hsum : ((Finset.range k) \ J).card ≤ ∑ j ∈ (Finset.range k) \ J, rs j := by
      calc ((Finset.range k) \ J).card = ∑ _j ∈ (Finset.range k) \ J, 1 := by simp
        _ ≤ ∑ j ∈ (Finset.range k) \ J, rs j :=
            Finset.sum_le_sum fun j hj => hr j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
    omega
  · intro s R0 U0 c C₉ hs hc hC₉
    have hα_gt1 : 1 < Real.log 3 / Real.log 2 := by linarith [hα.1]
    constructor
    · set k := s + R0
      set A := Real.log 3 / Real.log 2 * ((Real.log 3 / Real.log 2) ^ k - 1) /
        (Real.log 3 / Real.log 2 - 1) / Real.log 2
      set B := C₉ * (k : ℝ) * (c : ℝ); set D := max (((k * c : ℕ) : ℝ) / Real.log 2) (c : ℝ)
      have hA : 0 < A := div_pos (div_pos (mul_pos (by linarith)
        (sub_pos.mpr (one_lt_pow₀ hα_gt1 (by omega)))) (by linarith)) hl2
      obtain ⟨Smax, hS2, hb⟩ := ss_log_sublin A B D hA (by dsimp [B]; positivity)
        (lt_of_lt_of_le (by positivity : (0 : ℝ) < (c : ℝ)) (le_max_right _ _))
      refine ⟨Smax, hS2, fun S hS => ?_⟩
      have hmono := Real.log_le_log (by
        have hB : 0 ≤ B * S ^ 9 := mul_nonneg (by dsimp [B]; positivity) (pow_nonneg (by linarith) 9)
        linarith [(by positivity : (0 : ℝ) < (c : ℝ))])
        (show B * S ^ 9 + (c : ℝ) ≤ B * S ^ 9 + D by linarith [le_max_right (((k * c : ℕ) : ℝ) / Real.log 2) (c : ℝ)])
      dsimp [sSpikeFixedR0Rhs]
      have hrew : Real.log 3 / Real.log 2 * ((Real.log 3 / Real.log 2) ^ k - 1) /
          (Real.log 3 / Real.log 2 - 1) * (Real.log (B * S ^ 9 + (c : ℝ)) / Real.log 2) =
          A * Real.log (B * S ^ 9 + (c : ℝ)) := by dsimp [A]; ring
      rw [show (s + R0 : ℕ) = k from rfl, show C₉ * (k : ℝ) * (c : ℝ) * S ^ 9 = B * S ^ 9 from rfl, hrew]
      nlinarith [hb S hS, hmono, hA, le_max_left (((k * c : ℕ) : ℝ) / Real.log 2) (c : ℝ)]
    · set k := s + U0
      set A := Real.log 3 / Real.log 2 * ((Real.log 3 / Real.log 2) ^ s - 1) /
        (Real.log 3 / Real.log 2 - 1) / Real.log 2
      set B := C₉ * (k : ℝ) * (c : ℝ)
      set D := max ((Real.log 3 / Real.log 2) ^ (s + 1) * (U0 : ℝ) + ((k * c : ℕ) : ℝ) / Real.log 2) (c : ℝ)
      have hA : 0 < A := div_pos (div_pos (mul_pos (by linarith)
        (sub_pos.mpr (one_lt_pow₀ hα_gt1 (by omega)))) (by linarith)) hl2
      obtain ⟨Smax, hS2, hb⟩ := ss_log_sublin A B D hA (by dsimp [B]; positivity)
        (lt_of_lt_of_le (by positivity : (0 : ℝ) < (c : ℝ)) (le_max_right _ _))
      refine ⟨Smax, hS2, fun S hS => ?_⟩
      have hmono := Real.log_le_log (by
        have hB : 0 ≤ B * S ^ 9 := mul_nonneg (by dsimp [B]; positivity) (pow_nonneg (by linarith) 9)
        linarith [(by positivity : (0 : ℝ) < (c : ℝ))])
        (show B * S ^ 9 + (c : ℝ) ≤ B * S ^ 9 + D by
          linarith [le_max_right ((Real.log 3 / Real.log 2) ^ (s + 1) * (U0 : ℝ) + ((k * c : ℕ) : ℝ) / Real.log 2) (c : ℝ)])
      dsimp [sSpikeBoundedU0Rhs]
      have hrew : Real.log 3 / Real.log 2 * ((Real.log 3 / Real.log 2) ^ s - 1) /
          (Real.log 3 / Real.log 2 - 1) * (Real.log (B * S ^ 9 + (c : ℝ)) / Real.log 2) =
          A * Real.log (B * S ^ 9 + (c : ℝ)) := by dsimp [A]; ring
      rw [show (s + U0 : ℕ) = k from rfl, show C₉ * (k : ℝ) * (c : ℝ) * S ^ 9 = B * S ^ 9 from rfl, hrew]
      nlinarith [hb S hS, hmono, hA, le_max_left ((Real.log 3 / Real.log 2) ^ (s + 1) * (U0 : ℝ) + ((k * c : ℕ) : ℝ) / Real.log 2) (c : ℝ)]

/-! ## 5. Non-Vacuity & Multi-Foil Witnesses (`W98-B1a`) -/

/-- Exact non-vacuity and multi-foil witnesses for `W98-B1a`:
`r_j = 2` vs `r_j ≥ 3` valuation separation, `q_j = 1, c = 1` `r_j = 2` impossibility,
negative-`c` ceiling failure (`3x - 1 @ 5`), and conservative vs tighter `s`-spike tail. -/
theorem w98_b1a_nonvacuity_and_foil_witnesses :
    (padicValNat 2 (3 ^ 2 * 5 + 3 * 1) = 4 ∧ padicValNat 2 (3 ^ 2 * 1 + 3 * 1) = 2 ∧
      (5 : ℤ) ≡ (1 : ℤ) [ZMOD 4] ∧ (1 : ℤ) ≡ (1 : ℤ) [ZMOD 4]) ∧
    (∀ u : ℕ, (3 ^ u + 3) % 8 ≠ 0) ∧
    (2 ^ 1 * (19 + 5) ≤ 3 ^ 1 * (19 + 5)) ∧
    (2 ^ 1 * (5 + 1) ≤ 3 ^ 1 * (5 + 1) ∧ ¬ (2 ^ 2 * (5 - 1) ≤ 3 ^ 2 * (1 - 1))) ∧
    (∀ (s U0 c x0 : ℕ) (C₉ S : ℝ), 1 ≤ x0 →
      sSpikeBoundedU0TightRhs s U0 c x0 C₉ S ≤ sSpikeBoundedU0Rhs s U0 c C₉ S) := by
  refine ⟨⟨by rw [show 3 ^ 2 * 5 + 3 * 1 = 2 ^ 4 * 3 by norm_num]; exact ss_val2_pow_odd 4 (by decide),
    by rw [show 3 ^ 2 * 1 + 3 * 1 = 2 ^ 2 * 3 by norm_num]; exact ss_val2_pow_odd 2 (by decide),
    by decide, by decide⟩,
    fun u => by have hm := ss_three_pow_mod8 u; by_cases h : Even u <;> simp only [h, ↓reduceIte] at hm <;> omega,
    by decide, by decide,
    fun s U0 c x0 C₉ S hx0 => by
      dsimp [sSpikeBoundedU0TightRhs, sSpikeBoundedU0Rhs]
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hle : ((s + U0) * c : ℕ) / ((x0 : ℝ) * Real.log 2) ≤ ((s + U0) * c : ℕ) / Real.log 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl2 (by
          have : (1 : ℝ) ≤ (x0 : ℝ) := by exact_mod_cast hx0
          nlinarith)
      push_cast at hle ⊢; linarith⟩

end

end CollatzAnalytic.SSpikeDichotomyAndR12QuotientLockBase

/- APAF Bioinformatics | SSpikeDichotomyAndR12QuotientLockBase.lean | Approved | 2026-12-30 -/
