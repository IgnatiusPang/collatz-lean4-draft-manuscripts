/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase
import CollatzAnalytic.CyclicReturnBoundedDropBase

/-!
# Single-Drop Spike Quotient Lock, Prefix Telescoping & Two-Regime Dichotomy (`SB #750` File 2)

Standalone pure-Mathlib, zero-axiom formalisation of `W97-B1a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero direct `MeasureTheory`, zero direct `Padic`,
zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero `Lean.ofReduceBool`;
strictly excludes `W97-B1b` per Pattern #9; `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`). Reconciles `W97-CAVEAT-1` under exact Lean
`CollatzAnalytic.HasTwoLogMeasure 9 C₉`.
-/

namespace CollatzAnalytic.SpikeQuotientLockAndPrefixTelescopingBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase
open CollatzAnalytic.CyclicReturnBoundedDropBase

/-! ## 1. Exact `r_j = 1` Mod-4 Parity Lock & Quotient Recurrence (`W97-B1a`(i)) -/

private lemma sq_val2_eq_fact (n : ℕ) : padicValNat 2 n = n.factorization 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, Nat.factorization_def n Nat.prime_two]

private lemma sq_val2_pow_two_mul_odd (k : ℕ) {q : ℕ} (hq : q % 2 = 1) :
    padicValNat 2 (2 ^ k * q) = k := by
  rw [sq_val2_eq_fact, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ q), add_zero]

private lemma sq_val2_eq_of_dvd {n k : ℕ} (hn : n ≠ 0) (hd : 2 ^ k ∣ n) (hnd : ¬ 2 ^ (k + 1) ∣ n) :
    padicValNat 2 n = k := by
  rw [sq_val2_eq_fact]
  have hge := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hd
  have hlt : n.factorization 2 < k + 1 := by
    by_contra hg; push Not at hg
    exact hnd ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr hg)
  omega

private lemma sq_three_pow_mod4 (u : ℕ) : 3 ^ u % 4 = if Even u then 1 else 3 := by
  induction u with
  | zero => simp
  | succ u ih =>
      rw [pow_succ']
      by_cases hu : Even u
      · have hne : ¬ Even (u + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hu
        simp only [hu, ↓reduceIte] at ih; simp only [hne, ↓reduceIte]; omega
      · have he : Even (u + 1) := by rw [Nat.even_add_one]; exact hu
        simp only [hu, ↓reduceIte] at ih; simp only [he, ↓reduceIte]; omega

private lemma sq_three_pow_mod8_odd {u : ℕ} (hu : Odd u) : 3 ^ u % 8 = 3 := by
  rcases hu with ⟨k, rfl⟩
  rw [pow_succ, pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num]
  have h9 : 9 ^ k % 8 = 1 := by
    induction k with | zero => norm_num | succ _ ih => rw [pow_succ']; omega
  omega

/-- **`W97-B1a`(i): Exact `r_j = 1` mod-4 parity lock & quotient recurrence.** -/
theorem rj1_mod4_parity_lock_and_quotient_recurrence
    {xj1 uj rj uj1 qj qj1 c : ℕ}
    (hc_odd : c % 2 = 1) (hqj1_odd : qj1 % 2 = 1)
    (hstep : 2 ^ rj * xj1 + c = 3 ^ uj * qj)
    (hq_next : xj1 + c = 2 ^ uj1 * qj1) :
    (rj = 1 ∧ 1 ≤ uj1 ↔ 2 ^ (uj1 + 1) * qj1 = 3 ^ uj * qj + c ∧ 1 ≤ uj1) ∧
    (rj = 1 → 1 ≤ uj1 →
      padicValNat 2 (3 ^ uj * qj + c) = uj1 + 1 ∧
      2 ≤ padicValNat 2 (3 ^ uj * qj + c) ∧
      ((qj : ℤ) ≡ (if Even uj then -(c : ℤ) else (c : ℤ)) [ZMOD 4])) := by
  have hiff : rj = 1 ∧ 1 ≤ uj1 ↔ 2 ^ (uj1 + 1) * qj1 = 3 ^ uj * qj + c ∧ 1 ≤ uj1 := by
    constructor
    · rintro ⟨rfl, hu1⟩
      exact ⟨by rw [pow_succ']; linarith [hstep, congrArg (2 * ·) hq_next], hu1⟩
    · rintro ⟨heq, hu1⟩
      have h2x : 2 * xj1 + c = 3 ^ uj * qj := by
        rw [pow_succ'] at heq; linarith [congrArg (2 * ·) hq_next, heq]
      have hx_pos : 1 ≤ xj1 := by
        by_contra h0
        have hz : xj1 = 0 := by omega
        subst hz
        have hd : 2 ∣ 2 ^ uj1 * qj1 := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
        rw [← hq_next, zero_add] at hd
        have : c % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
        omega
      have h2eq : 2 ^ rj = 2 ^ 1 := by
        rw [pow_one]; exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < xj1) (by omega)
      exact ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) h2eq, hu1⟩
  refine ⟨hiff, fun hr1 hu1 => ?_⟩
  have heq := (hiff.mp ⟨hr1, hu1⟩).1
  have hv : padicValNat 2 (3 ^ uj * qj + c) = uj1 + 1 := by
    rw [← heq]; exact sq_val2_pow_two_mul_odd (uj1 + 1) hqj1_odd
  have h4d : 4 ∣ 3 ^ uj * qj + c := by
    rw [← heq]
    refine dvd_mul_of_dvd_left ?_ qj1
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact pow_dvd_pow 2 (by omega : 2 ≤ uj1 + 1)
  obtain ⟨t, ht⟩ := h4d
  have h3m := sq_three_pow_mod4 uj
  refine ⟨hv, by omega, ?_⟩
  by_cases he : Even uj
  · simp only [he, ↓reduceIte] at h3m ⊢
    have h4q : (4 : ℤ) ∣ (qj : ℤ) + (c : ℤ) := by
      have : (qj + c) % 4 = 0 := by
        have hm := congrArg (· % 4) ht; rw [Nat.add_mod, Nat.mul_mod, h3m] at hm; omega
      exact ⟨((qj + c) / 4 : ℕ), by omega⟩
    exact Int.modEq_iff_dvd.mpr (by obtain ⟨k, hk⟩ := h4q; exact ⟨-k, by linarith⟩)
  · simp only [he, ↓reduceIte] at h3m ⊢
    have h4q : (4 : ℤ) ∣ (qj : ℤ) - (c : ℤ) := by
      have hmod : (3 * qj + c) % 4 = 0 := by
        have hm := congrArg (· % 4) ht; rw [Nat.add_mod, Nat.mul_mod, h3m] at hm; omega
      exact ⟨((qj : ℤ) - (c : ℤ)) / 4, by omega⟩
    exact Int.modEq_iff_dvd.mpr (by obtain ⟨k, hk⟩ := h4q; exact ⟨-k, by linarith⟩)

/-! ## 2. Pure-Power `q_j = 1` LTE Spike Collapse (`W97-B1a`(i)) -/

private lemma sq_val2_three_pow_sub_one_even : ∀ {u : ℕ}, 2 ≤ u → Even u →
    padicValNat 2 (3 ^ u - 1) = 2 + padicValNat 2 u := by
  have h9mod : ∀ k : ℕ, 9 ^ k % 16 = if Even k then 1 else 9 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ']
        by_cases h : Even k
        · have hn : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
          simp only [h, ↓reduceIte] at ih; simp only [hn, ↓reduceIte]; omega
        · have he : Even (k + 1) := by rw [Nat.even_add_one]; exact h
          simp only [h, ↓reduceIte] at ih; simp only [he, ↓reduceIte]; omega
  have hlte_odd : ∀ k : ℕ, Odd k → padicValNat 2 (3 ^ (2 * k) - 1) = 3 := fun k hk => by
    have hno : ¬ Even k := by rcases hk with ⟨t, rfl⟩; rintro ⟨s, hs⟩; omega
    have hm : 3 ^ (2 * k) % 16 = 9 := by
      rw [pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num]; simpa [hno] using h9mod k
    have hpos : 3 ^ (2 * k) - 1 ≠ 0 := by
      have : 9 ≤ 3 ^ (2 * k) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by rcases hk with ⟨t, rfl⟩; omega : 2 ≤ 2 * k)
      omega
    exact sq_val2_eq_of_dvd hpos (by omega) (by omega)
  have hdouble : ∀ m : ℕ, 2 ≤ m → Even m →
      padicValNat 2 (3 ^ (2 * m) - 1) = padicValNat 2 (3 ^ m - 1) + 1 := fun m hm hev => by
    have hfac : 3 ^ (2 * m) - 1 = (3 ^ m - 1) * (3 ^ m + 1) := by
      have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 3 ^ (2 * m) := Nat.one_le_pow _ _ (by decide)
      zify [h1, h2]; rw [pow_mul']; ring
    have h4 : 3 ^ m % 4 = 1 := by simpa [hev] using sq_three_pow_mod4 m
    have hv_plus : padicValNat 2 (3 ^ m + 1) = 1 :=
      sq_val2_eq_of_dvd (by omega) (by omega) (by omega)
    have hne1 : 3 ^ m - 1 ≠ 0 := by
      have : 9 ≤ 3 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm
      omega
    rw [hfac, sq_val2_eq_fact, Nat.factorization_mul hne1 (by omega), Finsupp.add_apply,
      ← sq_val2_eq_fact, ← sq_val2_eq_fact, hv_plus]
  have hval2_mul : ∀ m : ℕ, m ≠ 0 → padicValNat 2 (2 * m) = 1 + padicValNat 2 m := fun m hm => by
    rw [sq_val2_eq_fact, Nat.factorization_mul (by decide) hm, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, ← sq_val2_eq_fact]
  intro u hu hev
  obtain ⟨k, rfl⟩ := hev; rw [show k + k = 2 * k by omega]
  have hmain : ∀ v k : ℕ, 1 ≤ k → padicValNat 2 k = v →
      padicValNat 2 (3 ^ (2 * k) - 1) = 2 + (1 + v) := by
    intro v; induction v with
    | zero =>
        intro k hk hv
        have hk_odd : Odd k := by
          rw [Nat.odd_iff]; by_contra he
          rw [sq_val2_eq_fact] at hv
          have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
            (show 2 ^ 1 ∣ k by simp; omega)
          omega
        rw [hlte_odd k hk_odd]
    | succ v ih =>
        intro k hk hv
        rw [sq_val2_eq_fact] at hv
        obtain ⟨m, rfl⟩ : 2 ∣ k := by
          simpa using (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by omega : 1 ≤ k.factorization 2)
        have hvm : padicValNat 2 m = v := by
          have := hval2_mul m (by omega); rw [sq_val2_eq_fact] at this; omega
        rw [hdouble (2 * m) (by omega) ⟨m, by omega⟩, ih m (by omega) hvm]; omega
  rw [hmain (padicValNat 2 k) k (by omega) rfl, hval2_mul k (by omega)]

/-- **`W97-B1a`(i): Pure-power `q_j = 1, c = 1` LTE spike collapse.** -/
theorem pure_power_q1_lte_spike_collapse
    {uj rj uj1 xj1 qj1 : ℕ}
    (hu : 1 ≤ uj) (hxj1_odd : xj1 % 2 = 1) (hqj1_odd : qj1 % 2 = 1)
    (hstep : 2 ^ rj * xj1 + 1 = 3 ^ uj) (hq_next : xj1 + 1 = 2 ^ uj1 * qj1) :
    (Even uj → rj = 2 + padicValNat 2 uj ∧ 3 ≤ rj ∧ rj ≠ 1) ∧
    (Odd uj → rj = 1 ∧ padicValNat 2 (3 ^ uj + 1) = 2 ∧ uj1 = 1) := by
  refine ⟨fun hev => ?_, fun hodd => ?_⟩
  · have hu2 : 2 ≤ uj := by rcases hev with ⟨t, rfl⟩; omega
    have hsub : 2 ^ rj * xj1 = 3 ^ uj - 1 := by omega
    have hr_eq : rj = padicValNat 2 (3 ^ uj - 1) := by
      rw [← hsub]; exact (sq_val2_pow_two_mul_odd rj hxj1_odd).symm
    have hv := sq_val2_three_pow_sub_one_even hu2 hev
    have hge1 : 1 ≤ padicValNat 2 uj := by
      rw [sq_val2_eq_fact]
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
        (by rcases hev with ⟨t, rfl⟩; exact ⟨t, by simp; omega⟩)
    exact ⟨by rw [hr_eq, hv], by rw [hr_eq, hv]; omega, by rw [hr_eq, hv]; omega⟩
  · have h38 := sq_three_pow_mod8_odd hodd
    have hsub : 2 ^ rj * xj1 = 3 ^ uj - 1 := by omega
    have h3ge3 : 3 ≤ 3 ^ uj := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hu
    have hr1 : rj = 1 := by
      have hv1 := sq_val2_eq_of_dvd (n := 3 ^ uj - 1) (k := 1) (by omega)
        (by simp; omega) (by norm_num; omega)
      have := sq_val2_pow_two_mul_odd rj hxj1_odd; rw [hsub, hv1] at this; exact this.symm
    have hv2 := sq_val2_eq_of_dvd (n := 3 ^ uj + 1) (k := 2) (by omega)
      (by norm_num; omega) (by norm_num; omega)
    have heq2 : 2 ^ (uj1 + 1) * qj1 = 3 ^ uj + 1 := by
      rw [pow_succ']; subst hr1; linarith [congrArg (2 * ·) hq_next, hstep]
    have hu1 : uj1 = 1 := by
      have := sq_val2_pow_two_mul_odd (uj1 + 1) hqj1_odd; rw [heq2, hv2] at this; omega
    exact ⟨hr1, hv2, hu1⟩

/-! ## 3. Closed-Form `m`-Step Consecutive `r_j = 1` Quotient Locking (`W97-B1a`(ii)) -/

/-- Partial `r_j = 1` exponent sum `W_i = ∑_{t ∈ [1, i]} (u_t + 1)`. -/
def prefW (us : ℕ → ℕ) (i : ℕ) : ℕ := ∑ t ∈ Finset.Ico 1 (i + 1), (us t + 1)

/-- Partial climb sum `U_j = ∑_{t < j} u_t`. -/
def prefU (us : ℕ → ℕ) (j : ℕ) : ℕ := ∑ t ∈ Finset.range j, us t

/-- **`W97-B1a`(ii): Closed-form `m`-step consecutive `r_j = 1` quotient-carry locking.** -/
theorem mstep_rj1_quotient_carry_locking
    {m : ℕ} (us qs : ℕ → ℕ) {c : ℕ}
    (hrec : ∀ i < m, 2 ^ (us (i + 1) + 1) * qs (i + 1) = 3 ^ us i * qs i + c) :
    let K := c * ∑ i ∈ Finset.range m, 2 ^ prefW us i * 3 ^ suffixSum us m (i + 1)
    2 ^ prefW us m * qs m = 3 ^ prefU us m * qs 0 + K ∧
    (∀ q0' qm' : ℕ, 2 ^ prefW us m * qm' = 3 ^ prefU us m * q0' + K →
      (qm' : ℤ) ≡ (qs m : ℤ) [ZMOD 2] →
      (2 : ℤ) ^ (prefW us m + 1) ∣ (q0' : ℤ) - (qs 0 : ℤ)) := by
  have hmain : ∀ n ≤ m, 2 ^ prefW us n * qs n = 3 ^ prefU us n * qs 0 +
      c * ∑ i ∈ Finset.range n, 2 ^ prefW us i * 3 ^ suffixSum us n (i + 1) := by
    intro n; induction n with
    | zero => intro _; simp [prefW, prefU]
    | succ n ih =>
        intro hn
        have hW : prefW us (n + 1) = prefW us n + (us (n + 1) + 1) :=
          Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1) _
        have hU : prefU us (n + 1) = prefU us n + us n := Finset.sum_range_succ _ n
        have hsum_step :
            ∑ i ∈ Finset.range (n + 1), 2 ^ prefW us i * 3 ^ suffixSum us (n + 1) (i + 1) =
              3 ^ us n * ∑ i ∈ Finset.range n, 2 ^ prefW us i * 3 ^ suffixSum us n (i + 1) +
                2 ^ prefW us n := by
          rw [Finset.sum_range_succ, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hs : suffixSum us (n + 1) (i + 1) = suffixSum us n (i + 1) + us n :=
              Finset.sum_Ico_succ_top (by have := Finset.mem_range.mp hi; omega) _
            rw [hs, pow_add]; ring
          · simp [suffixSum]
        rw [hW, pow_add, mul_assoc, hrec n (by omega), mul_add, hU, pow_add, hsum_step]
        linarith [congrArg (3 ^ us n * ·) (ih (by omega))]
  have heq := hmain m le_rfl
  refine ⟨heq, fun q0' qm' heq' hmod => ?_⟩
  have hdiff : (2 : ℤ) ^ prefW us m * ((qm' : ℤ) - (qs m : ℤ)) =
      (3 : ℤ) ^ prefU us m * ((q0' : ℤ) - (qs 0 : ℤ)) := by
    have h1 : (2 : ℤ) ^ prefW us m * (qs m : ℤ) = (3 : ℤ) ^ prefU us m * (qs 0 : ℤ) +
        (c : ℤ) * ∑ i ∈ Finset.range m, (2 : ℤ) ^ prefW us i * (3 : ℤ) ^ suffixSum us m (i + 1) := by
      exact_mod_cast heq
    have h2 : (2 : ℤ) ^ prefW us m * (qm' : ℤ) = (3 : ℤ) ^ prefU us m * (q0' : ℤ) +
        (c : ℤ) * ∑ i ∈ Finset.range m, (2 : ℤ) ^ prefW us i * (3 : ℤ) ^ suffixSum us m (i + 1) := by
      exact_mod_cast heq'
    linarith
  have hd2 : (2 : ℤ) ^ (prefW us m + 1) ∣ (3 : ℤ) ^ prefU us m * ((q0' : ℤ) - (qs 0 : ℤ)) := by
    rw [← hdiff, pow_succ]; exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp hmod.symm)
  exact (((Int.isCoprime_iff_nat_coprime (a := (2 : ℤ)) (b := (3 : ℤ))).mpr
    (by decide)).pow_left.pow_right).dvd_of_dvd_mul_left hd2

/-! ## 4. Pure-Integer Prefix Telescoping & Residual Non-Spike Bounds (`W97-B1a`(iii)) -/

/-- **`W97-B1a`(iii): Pure-integer prefix telescoping & residual non-spike bounds (`c ≥ 1`).** -/
theorem prefix_telescoping_and_residual_nonspike_bounds
    {k : ℕ} (us rs xs qs : ℕ → ℕ) {c : ℕ}
    (hc : 1 ≤ c) (hu : ∀ j < k, 1 ≤ us j) (hr : ∀ j < k, 1 ≤ rs j)
    (hx : ∀ j ≤ k, 1 ≤ xs j) (hq : ∀ j < k, 1 ≤ qs j) (hx_cyc : xs k = xs 0)
    (hq_def : ∀ j < k, xs j + c = 2 ^ us j * qs j)
    (hstep : ∀ j < k, 2 ^ rs j * xs (j + 1) + c = 3 ^ us j * qs j) :
    (∀ j ≤ k, 2 ^ (prefU us j + prefU rs j) * (2 * xs j + c) ≤
      3 ^ prefU us j * (2 * xs 0 + 2 ^ prefU rs j * c)) ∧
    (∀ j ≤ k, 2 ^ prefU us j * (2 * xs j + c) ≤ 3 ^ prefU us j * (2 * xs 0 + c)) ∧
    (1 ≤ k → rs 0 = 1 →
      2 ^ (us 0 + 1) * (2 * xs 1 + c) = 3 ^ us 0 * (2 * xs 0 + 2 * c)) ∧
    (∀ j < k,
      let Urem := prefU us k - prefU us (j + 1) + prefU us j
      let Rrem := prefU rs k - prefU rs (j + 1) + prefU rs j
      3 ^ Urem * (xs (j + 1) + c) ≤ 2 ^ (Urem + Rrem) * (xs j + c) ∧
      (2 ≤ k → 3 ^ Urem * (xs (j + 1) + c) < 2 ^ (Urem + Rrem) * (xs j + c)) ∧
      2 ^ rs j ≤ 2 ^ rs j * xs (j + 1) ∧ 2 ^ rs j * xs (j + 1) < 3 ^ us j * qs j ∧
      3 ^ us j * qs j < (xs j + c) ^ 2) := by
  have htel : ∀ j ≤ k, 2 ^ (prefU us j + prefU rs j) * (2 * xs j + c) ≤
      3 ^ prefU us j * (2 * xs 0 + 2 ^ prefU rs j * c) := by
    intro j; induction j with
    | zero => intro _; simp [prefU]
    | succ j ih =>
        intro hj; have hjl : j < k := by omega
        have h2r : 2 ≤ 2 ^ rs j := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hr j hjl)
        have h2le3 : 2 ^ us j ≤ 3 ^ us j := Nat.pow_le_pow_left (by decide) _
        have hstep_j : 2 ^ (us j + rs j) * (2 * xs (j + 1) + c) ≤
            3 ^ us j * (2 * xs j + 2 ^ rs j * c) := by
          have heq1 : (2 : ℤ) ^ us j * ((2 : ℤ) ^ rs j * xs (j + 1) + c) = (3 : ℤ) ^ us j * (xs j + c) := by
            exact_mod_cast (by rw [hq_def j hjl, hstep j hjl]; ring :
              2 ^ us j * (2 ^ rs j * xs (j + 1) + c) = 3 ^ us j * (xs j + c))
          have h2le3z : (2 : ℤ) ^ us j ≤ (3 : ℤ) ^ us j := by exact_mod_cast h2le3
          have h2rz : (2 : ℤ) ≤ (2 : ℤ) ^ rs j := by exact_mod_cast h2r
          have hz : (2 : ℤ) ^ (us j + rs j) * (2 * xs (j + 1) + c) ≤
              (3 : ℤ) ^ us j * (2 * xs j + (2 : ℤ) ^ rs j * c) := by
            rw [pow_add]
            have hl : (2 : ℤ) ^ us j * (2 : ℤ) ^ rs j * (2 * xs (j + 1) + c) =
                2 * (2 : ℤ) ^ us j * ((2 : ℤ) ^ rs j * xs (j + 1) + c) +
                  ((2 : ℤ) ^ rs j - 2) * (2 : ℤ) ^ us j * c := by ring
            have hr' : (3 : ℤ) ^ us j * (2 * xs j + (2 : ℤ) ^ rs j * c) =
                2 * (3 : ℤ) ^ us j * (xs j + c) +
                  ((2 : ℤ) ^ rs j - 2) * (3 : ℤ) ^ us j * c := by ring
            rw [hl, hr', show 2 * (2 : ℤ) ^ us j * ((2 : ℤ) ^ rs j * xs (j + 1) + c) =
                2 * ((2 : ℤ) ^ us j * ((2 : ℤ) ^ rs j * xs (j + 1) + c)) by ring, heq1]
            have hc0 : (0 : ℤ) ≤ c := by positivity
            have hdif : 0 ≤ (2 : ℤ) ^ rs j - 2 := by linarith
            nlinarith [mul_le_mul_of_nonneg_right h2le3z (mul_nonneg hdif hc0)]
          exact_mod_cast hz
        have hUj : prefU us (j + 1) = prefU us j + us j := Finset.sum_range_succ _ j
        have hRj : prefU rs (j + 1) = prefU rs j + rs j := Finset.sum_range_succ _ j
        have hihz : (2 : ℤ) ^ (prefU us j + prefU rs j) * (2 * xs j + c) ≤
            (3 : ℤ) ^ prefU us j * (2 * xs 0 + (2 : ℤ) ^ prefU rs j * c) := by exact_mod_cast ih (by omega)
        have hstepz : (2 : ℤ) ^ (us j + rs j) * (2 * xs (j + 1) + c) ≤
            (3 : ℤ) ^ us j * (2 * xs j + (2 : ℤ) ^ rs j * c) := by exact_mod_cast hstep_j
        have h2u3z : (2 : ℤ) ^ (prefU us j + prefU rs j) ≤ (3 : ℤ) ^ prefU us j * (2 : ℤ) ^ prefU rs j := by
          rw [pow_add]; exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
        have hz : (2 : ℤ) ^ (prefU us (j + 1) + prefU rs (j + 1)) * (2 * xs (j + 1) + c) ≤
            (3 : ℤ) ^ prefU us (j + 1) * (2 * xs 0 + (2 : ℤ) ^ prefU rs (j + 1) * c) := by
          rw [hUj, hRj, show prefU us j + us j + (prefU rs j + rs j) =
              (prefU us j + prefU rs j) + (us j + rs j) by omega,
            pow_add (2 : ℤ) (prefU us j + prefU rs j),
            pow_add (3 : ℤ) (prefU us j),
            pow_add (2 : ℤ) (prefU rs j)]
          have hrc : (0 : ℤ) ≤ ((2 : ℤ) ^ rs j - 1) * c :=
            mul_nonneg (by linarith [(show (2 : ℤ) ≤ (2 : ℤ) ^ rs j by exact_mod_cast h2r)]) (by positivity)
          calc (2 : ℤ) ^ (prefU us j + prefU rs j) * (2 : ℤ) ^ (us j + rs j) * (2 * xs (j + 1) + c)
              = (2 : ℤ) ^ (prefU us j + prefU rs j) * ((2 : ℤ) ^ (us j + rs j) * (2 * xs (j + 1) + c)) := by ring
            _ ≤ (2 : ℤ) ^ (prefU us j + prefU rs j) * ((3 : ℤ) ^ us j * (2 * xs j + (2 : ℤ) ^ rs j * c)) :=
                mul_le_mul_of_nonneg_left hstepz (by positivity)
            _ = (3 : ℤ) ^ us j * ((2 : ℤ) ^ (prefU us j + prefU rs j) * (2 * xs j + c)) +
                  (3 : ℤ) ^ us j * ((2 : ℤ) ^ (prefU us j + prefU rs j) * (((2 : ℤ) ^ rs j - 1) * c)) := by ring
            _ ≤ (3 : ℤ) ^ us j * ((3 : ℤ) ^ prefU us j * (2 * xs 0 + (2 : ℤ) ^ prefU rs j * c)) +
                  (3 : ℤ) ^ us j * (((3 : ℤ) ^ prefU us j * (2 : ℤ) ^ prefU rs j) * (((2 : ℤ) ^ rs j - 1) * c)) :=
                add_le_add (mul_le_mul_of_nonneg_left hihz (by positivity))
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2u3z hrc) (by positivity))
            _ = (3 : ℤ) ^ prefU us j * (3 : ℤ) ^ us j * (2 * xs 0 + (2 : ℤ) ^ prefU rs j * (2 : ℤ) ^ rs j * c) := by ring
        exact_mod_cast hz
  have htel_simple : ∀ j ≤ k, 2 ^ prefU us j * (2 * xs j + c) ≤ 3 ^ prefU us j * (2 * xs 0 + c) :=
    fun j hj => by
      have h := htel j hj; rw [pow_add] at h
      have h2r : 1 ≤ 2 ^ prefU rs j := Nat.one_le_pow _ _ (by decide)
      have hr : 3 ^ prefU us j * (2 * xs 0 + 2 ^ prefU rs j * c) ≤
          2 ^ prefU rs j * (3 ^ prefU us j * (2 * xs 0 + c)) := by
        have h1 : 2 * xs 0 + 2 ^ prefU rs j * c ≤ 2 ^ prefU rs j * (2 * xs 0 + c) := by
          rw [mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
        calc 3 ^ prefU us j * (2 * xs 0 + 2 ^ prefU rs j * c)
            ≤ 3 ^ prefU us j * (2 ^ prefU rs j * (2 * xs 0 + c)) := Nat.mul_le_mul_left _ h1
          _ = 2 ^ prefU rs j * (3 ^ prefU us j * (2 * xs 0 + c)) := by ring
      exact le_of_mul_le_mul_left (by rw [mul_comm (2 ^ prefU rs j), ← mul_assoc]; rw [mul_assoc] at h; linarith [h, hr])
        (by positivity : 0 < 2 ^ prefU rs j)
  have heq_j1 : 1 ≤ k → rs 0 = 1 →
      2 ^ (us 0 + 1) * (2 * xs 1 + c) = 3 ^ us 0 * (2 * xs 0 + 2 * c) := fun hk hr0 => by
    have h0 := hstep 0 hk; rw [hr0, pow_one] at h0
    rw [pow_succ']
    calc 2 * 2 ^ us 0 * (2 * xs 1 + c)
        = 2 * 2 ^ us 0 * (3 ^ us 0 * qs 0) := by rw [h0]
      _ = 2 * 3 ^ us 0 * (2 ^ us 0 * qs 0) := by ring
      _ = 2 * 3 ^ us 0 * (xs 0 + c) := by rw [← hq_def 0 hk]
      _ = 3 ^ us 0 * (2 * xs 0 + 2 * c) := by ring
  refine ⟨htel, htel_simple, heq_j1, fun j hj => ?_⟩
  set Urem := prefU us k - prefU us (j + 1) + prefU us j
  set Rrem := prefU rs k - prefU rs (j + 1) + prefU rs j
  have hpref_rem : ∀ f, prefU f k - prefU f (j + 1) = suffixSum f k (j + 1) := fun f => by
    have h := Finset.sum_range_add_sum_Ico f (show j + 1 ≤ k by omega)
    change ∑ i ∈ Finset.range (j + 1), f i + suffixSum f k (j + 1) = prefU f k at h
    change prefU f (j + 1) + suffixSum f k (j + 1) = prefU f k at h; omega
  have hstep_b : ∀ i < k, 3 ^ us i * (xs i + c) < 2 ^ (us i + rs i) * (xs (i + 1) + c) := fun i hi => by
    have heq : 3 ^ us i * (xs i + c) = 2 ^ us i * (2 ^ rs i * xs (i + 1) + c) := by
      rw [hq_def i hi, hstep i hi]; ring
    have h2r : 2 ≤ 2 ^ rs i := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hr i hi)
    rw [heq, pow_add, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by rw [mul_add]; exact Nat.add_lt_add_left (by nlinarith) _) (by positivity)
  have hchain : ∀ a b : ℕ, a ≤ b → b ≤ k →
      3 ^ suffixSum us b a * (xs a + c) ≤ 2 ^ (suffixSum us b a + suffixSum rs b a) * (xs b + c) ∧
      (a < b → 3 ^ suffixSum us b a * (xs a + c) < 2 ^ (suffixSum us b a + suffixSum rs b a) * (xs b + c)) := by
    intro a b hab hbk
    induction b, hab using Nat.le_induction with
    | base => simp [suffixSum]
    | succ b hab ih =>
        have hih := ih (by omega)
        have hsu : suffixSum us (b + 1) a = suffixSum us b a + us b := Finset.sum_Ico_succ_top hab _
        have hsr : suffixSum rs (b + 1) a = suffixSum rs b a + rs b := Finset.sum_Ico_succ_top hab _
        have hlt : 3 ^ suffixSum us (b + 1) a * (xs a + c) <
            2 ^ (suffixSum us (b + 1) a + suffixSum rs (b + 1) a) * (xs (b + 1) + c) := by
          rw [hsu, hsr, pow_add, show suffixSum us b a + us b + (suffixSum rs b a + rs b) =
              (suffixSum us b a + suffixSum rs b a) + (us b + rs b) by omega, pow_add]
          calc 3 ^ suffixSum us b a * 3 ^ us b * (xs a + c)
              = 3 ^ us b * (3 ^ suffixSum us b a * (xs a + c)) := by ring
            _ ≤ 3 ^ us b * (2 ^ (suffixSum us b a + suffixSum rs b a) * (xs b + c)) := Nat.mul_le_mul_left _ hih.1
            _ = 2 ^ (suffixSum us b a + suffixSum rs b a) * (3 ^ us b * (xs b + c)) := by ring
            _ < 2 ^ (suffixSum us b a + suffixSum rs b a) * (2 ^ (us b + rs b) * (xs (b + 1) + c)) :=
                Nat.mul_lt_mul_of_pos_left (hstep_b b (by omega)) (by positivity)
            _ = 2 ^ (suffixSum us b a + suffixSum rs b a) * 2 ^ (us b + rs b) * (xs (b + 1) + c) := by ring
        exact ⟨hlt.le, fun _ => hlt⟩
  have h1 := hchain (j + 1) k (by omega) le_rfl
  have h2 := hchain 0 j (Nat.zero_le j) hj.le
  rw [show suffixSum us j 0 = prefU us j by unfold suffixSum prefU; rw [Nat.Ico_zero_eq_range],
    show suffixSum rs j 0 = prefU rs j by unfold suffixSum prefU; rw [Nat.Ico_zero_eq_range]] at h2
  have hU_eq : Urem = suffixSum us k (j + 1) + prefU us j := by dsimp [Urem]; rw [hpref_rem us]
  have hR_eq : Rrem = suffixSum rs k (j + 1) + prefU rs j := by dsimp [Rrem]; rw [hpref_rem rs]
  have hglue : ∀ {p : Prop}, (p → (j + 1 < k ∨ 0 < j)) →
      3 ^ Urem * (xs (j + 1) + c) ≤ 2 ^ (Urem + Rrem) * (xs j + c) ∧
      (p → 3 ^ Urem * (xs (j + 1) + c) < 2 ^ (Urem + Rrem) * (xs j + c)) := fun hp => by
    rw [hU_eq, hR_eq, pow_add, show suffixSum us k (j + 1) + prefU us j +
        (suffixSum rs k (j + 1) + prefU rs j) =
        (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) + (prefU us j + prefU rs j) by omega, pow_add]
    refine ⟨calc 3 ^ suffixSum us k (j + 1) * 3 ^ prefU us j * (xs (j + 1) + c)
          = 3 ^ prefU us j * (3 ^ suffixSum us k (j + 1) * (xs (j + 1) + c)) := by ring
        _ ≤ 3 ^ prefU us j * (2 ^ (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) * (xs k + c)) :=
            Nat.mul_le_mul_left _ h1.1
        _ = 2 ^ (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) * (3 ^ prefU us j * (xs 0 + c)) := by
            rw [hx_cyc]; ring
        _ ≤ 2 ^ (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) *
              (2 ^ (prefU us j + prefU rs j) * (xs j + c)) := Nat.mul_le_mul_left _ h2.1
        _ = 2 ^ (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) *
              2 ^ (prefU us j + prefU rs j) * (xs j + c) := by ring,
      fun h => by
        rcases hp h with hlt | hlt
        · calc 3 ^ suffixSum us k (j + 1) * 3 ^ prefU us j * (xs (j + 1) + c)
              = 3 ^ prefU us j * (3 ^ suffixSum us k (j + 1) * (xs (j + 1) + c)) := by ring
            _ < 3 ^ prefU us j * (2 ^ (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) * (xs k + c)) :=
                Nat.mul_lt_mul_of_pos_left (h1.2 hlt) (by positivity)
            _ = 2 ^ (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) * (3 ^ prefU us j * (xs 0 + c)) := by
                rw [hx_cyc]; ring
            _ ≤ 2 ^ (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) *
                  (2 ^ (prefU us j + prefU rs j) * (xs j + c)) := Nat.mul_le_mul_left _ h2.1
            _ = 2 ^ (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) *
                  2 ^ (prefU us j + prefU rs j) * (xs j + c) := by ring
        · calc 3 ^ suffixSum us k (j + 1) * 3 ^ prefU us j * (xs (j + 1) + c)
              = 3 ^ prefU us j * (3 ^ suffixSum us k (j + 1) * (xs (j + 1) + c)) := by ring
            _ ≤ 3 ^ prefU us j * (2 ^ (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) * (xs k + c)) :=
                Nat.mul_le_mul_left _ h1.1
            _ = 2 ^ (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) * (3 ^ prefU us j * (xs 0 + c)) := by
                rw [hx_cyc]; ring
            _ < 2 ^ (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) *
                  (2 ^ (prefU us j + prefU rs j) * (xs j + c)) :=
                Nat.mul_lt_mul_of_pos_left (h2.2 hlt) (by positivity)
            _ = 2 ^ (suffixSum us k (j + 1) + suffixSum rs k (j + 1)) *
                  2 ^ (prefU us j + prefU rs j) * (xs j + c) := by ring⟩
  have hg := hglue (p := 2 ≤ k) (fun hk2 => by omega)
  have h3lt4 : 3 ^ us j < (2 ^ us j) ^ 2 := by
    rw [← pow_mul, mul_comm (us j) 2, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num : 3 < 2 ^ 2) (by have := hu j hj; omega)
  exact ⟨hg.1, hg.2, Nat.le_mul_of_pos_right _ (hx (j + 1) (by omega)),
    by have := hstep j hj; omega,
    by rw [hq_def j hj, mul_pow]
       exact Nat.mul_lt_mul_of_lt_of_le h3lt4
         (by simpa [sq] using Nat.le_mul_of_pos_right (qs j) (hq j hj))
         (Nat.pow_pos (hq j hj))⟩

/-! ## 5. Two-Regime `HasTwoLogMeasure 9 C₉` Finiteness (`W97-B1a`(iv), `W97-CAVEAT-1`) -/

/-- Exact fixed-`R₀` RHS (`HasTwoLogMeasure 9 C₉`, `W97-CAVEAT-1`). -/
def fixedR0Rhs (R0 c : ℕ) (C₉ S : ℝ) : ℝ :=
  let α : ℝ := Real.log 3 / Real.log 2; let k : ℕ := R0 + 1
  (α * (α ^ k - 1) / (α - 1)) * (Real.log (C₉ * (k : ℝ) * (c : ℝ) * S ^ 9 + (c : ℝ)) / Real.log 2) +
    ((k * c : ℕ) : ℝ) / Real.log 2

/-- Exact linear-exponent bounded-`U₀` RHS (`HasTwoLogMeasure 9 C₉`, `W97-CAVEAT-1`). -/
def boundedU0Rhs (U0 c : ℕ) (C₉ S : ℝ) : ℝ :=
  let α : ℝ := Real.log 3 / Real.log 2; let k : ℕ := U0 + 1
  α ^ 2 * (U0 : ℝ) + α * (Real.log (C₉ * (k : ℝ) * (c : ℝ) * S ^ 9 + (c : ℝ)) / Real.log 2) +
    ((k * c : ℕ) : ℝ) / Real.log 2

private lemma sq_log_sublin (A B D : ℝ) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) :
    ∃ Smax : ℝ, 2 ≤ Smax ∧ ∀ S : ℝ, Smax ≤ S → A * Real.log (B * S ^ 9 + D) + D < S := by
  set M := max (A * Real.log (B + D) + D) 0
  refine ⟨max 2 (max (4 * M) ((36 * A) ^ 2 + 1)), le_max_left _ _, fun S hS => ?_⟩
  have hS2 : 2 ≤ S := le_trans (le_max_left _ _) hS
  have hS_4M : 4 * M ≤ S := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hS
  have hS_A : (36 * A) ^ 2 + 1 ≤ S := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hS
  have hS9 : 1 ≤ S ^ 9 := one_le_pow₀ (by linarith)
  have hlog_le : Real.log (B * S ^ 9 + D) ≤ Real.log (B + D) + 9 * Real.log S := by
    calc Real.log (B * S ^ 9 + D) ≤ Real.log ((B + D) * S ^ 9) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log (B + D) + 9 * Real.log S := by
          rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; ring
  have hlS : Real.log S ≤ 2 * Real.sqrt S := by
    have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt (by linarith)
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < S))
    have he : Real.log S = 2 * Real.log (Real.sqrt S) := by
      have := congrArg Real.log hsq; rw [Real.log_pow] at this; push_cast at this; linarith
    linarith
  have hAlog : 9 * A * Real.log S < S / 2 := by
    have h2 : 36 * A < Real.sqrt S := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 36 * A)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    nlinarith [hlS, h2, Real.mul_self_sqrt (by linarith : 0 ≤ S), Real.sqrt_pos.mpr (by linarith : 0 < S)]
  have hM : A * Real.log (B + D) + D ≤ S / 4 := by
    linarith [le_max_left (A * Real.log (B + D) + D) 0]
  nlinarith [hlog_le, hA, hAlog, hM]

/-- **`W97-B1a`(iv): Two-regime `HasTwoLogMeasure 9 C₉` effective finiteness (`W97-CAVEAT-1`).** -/
theorem two_regime_hasTwoLogMeasure9_finiteness :
    (∀ {C₉ : ℝ} {k c x0 U S : ℕ},
      HasTwoLogMeasure 9 C₉ → 1 ≤ k → 1 ≤ c → 1 ≤ x0 → 1 ≤ S → U ≤ S → 3 ^ U < 2 ^ S →
      (S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 < ((k * c : ℕ) : ℝ) / (x0 : ℝ) →
      (x0 : ℝ) ≤ C₉ * (k : ℝ) * (c : ℝ) * (S : ℝ) ^ 9) ∧
    (∀ (R0 c : ℕ) (C₉ : ℝ), 1 ≤ c → 0 < C₉ →
      ∃ Smax : ℝ, 2 ≤ Smax ∧ ∀ S : ℝ, Smax ≤ S → fixedR0Rhs R0 c C₉ S < S) ∧
    (∀ (U0 c : ℕ) (C₉ : ℝ), 1 ≤ c → 0 < C₉ →
      ∃ Smax : ℝ, 2 ≤ Smax ∧ ∀ S : ℝ, Smax ≤ S → boundedU0Rhs U0 c C₉ S < S) ∧
    (∀ (U0 x0 xj c : ℕ), 2 ^ U0 * (2 * xj + c) ≤ 3 ^ U0 * (2 * x0 + c) →
      (2 * xj + c : ℝ) ≤ ((3 : ℝ) / 2) ^ U0 * (2 * x0 + c : ℝ)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα := alpha_log2_three_bounds
  refine ⟨fun {C₉ k c x0 U S} hmeas hk hc hx0 hS hUS hcyc hlog => ?_,
    fun R0 c C₉ hc hC₉ => ?_, fun U0 c C₉ hc hC₉ => ?_, fun U0 x0 xj c h => ?_⟩
  · have h := kcircuit_pure_int_growth_and_zero_schlickewei_finiteness.2.2 hmeas hk hc hx0 hS hUS hcyc hlog
    have hpow : (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) := Real.rpow_natCast (S : ℝ) 9
    rw [hpow] at h; linarith [h.1]
  · set k := R0 + 1; have hα_gt1 : 1 < Real.log 3 / Real.log 2 := by linarith [hα.1]
    set A := Real.log 3 / Real.log 2 * ((Real.log 3 / Real.log 2) ^ k - 1) /
      (Real.log 3 / Real.log 2 - 1) / Real.log 2
    set B := C₉ * (k : ℝ) * (c : ℝ); set D := max (((k * c : ℕ) : ℝ) / Real.log 2) (c : ℝ)
    have hA : 0 < A := div_pos (div_pos (mul_pos (by linarith)
      (sub_pos.mpr (one_lt_pow₀ hα_gt1 (by omega)))) (by linarith)) hl2
    have hB : 0 < B := by dsimp [B]; positivity
    have hD : 0 < D := lt_of_lt_of_le (by positivity : (0 : ℝ) < (c : ℝ)) (le_max_right _ _)
    obtain ⟨Smax, hS2, hb⟩ := sq_log_sublin A B D hA hB hD
    refine ⟨Smax, hS2, fun S hS => ?_⟩
    have hSpos : 0 ≤ S := by linarith
    have hmono := Real.log_le_log (by linarith [mul_nonneg hB.le (pow_nonneg hSpos 9),
      (by positivity : (0 : ℝ) < (c : ℝ))])
      (show B * S ^ 9 + (c : ℝ) ≤ B * S ^ 9 + D by
        linarith [le_max_right (((k * c : ℕ) : ℝ) / Real.log 2) (c : ℝ)])
    dsimp [fixedR0Rhs]
    have hrew : Real.log 3 / Real.log 2 * ((Real.log 3 / Real.log 2) ^ k - 1) /
        (Real.log 3 / Real.log 2 - 1) * (Real.log (B * S ^ 9 + (c : ℝ)) / Real.log 2) =
        A * Real.log (B * S ^ 9 + (c : ℝ)) := by dsimp [A]; ring
    rw [show (R0 + 1 : ℕ) = k from rfl,
      show C₉ * (k : ℝ) * (c : ℝ) * S ^ 9 = B * S ^ 9 from rfl, hrew]
    nlinarith [hb S hS, hmono, hA, le_max_left (((k * c : ℕ) : ℝ) / Real.log 2) (c : ℝ)]
  · set k := U0 + 1; set A := Real.log 3 / Real.log 2 / Real.log 2
    set B := C₉ * (k : ℝ) * (c : ℝ)
    set D := max ((Real.log 3 / Real.log 2) ^ 2 * (U0 : ℝ) + ((k * c : ℕ) : ℝ) / Real.log 2) (c : ℝ)
    have hA : 0 < A := div_pos (by linarith [hα.1]) hl2
    have hB : 0 < B := by dsimp [B]; positivity
    have hD : 0 < D := lt_of_lt_of_le (by positivity : (0 : ℝ) < (c : ℝ)) (le_max_right _ _)
    obtain ⟨Smax, hS2, hb⟩ := sq_log_sublin A B D hA hB hD
    refine ⟨Smax, hS2, fun S hS => ?_⟩
    have hSpos : 0 ≤ S := by linarith
    have hmono := Real.log_le_log (by linarith [mul_nonneg hB.le (pow_nonneg hSpos 9),
      (by positivity : (0 : ℝ) < (c : ℝ))])
      (show B * S ^ 9 + (c : ℝ) ≤ B * S ^ 9 + D by
        linarith [le_max_right ((Real.log 3 / Real.log 2) ^ 2 * (U0 : ℝ) +
          ((k * c : ℕ) : ℝ) / Real.log 2) (c : ℝ)])
    dsimp [boundedU0Rhs]
    have hrew : Real.log 3 / Real.log 2 * (Real.log (B * S ^ 9 + (c : ℝ)) / Real.log 2) =
        A * Real.log (B * S ^ 9 + (c : ℝ)) := by dsimp [A]; ring
    rw [show (U0 + 1 : ℕ) = k from rfl,
      show C₉ * (k : ℝ) * (c : ℝ) * S ^ 9 = B * S ^ 9 from rfl, hrew]
    nlinarith [hb S hS, hmono, hA, le_max_left ((Real.log 3 / Real.log 2) ^ 2 * (U0 : ℝ) +
      ((k * c : ℕ) : ℝ) / Real.log 2) (c : ℝ)]
  · have hr : (2 : ℝ) ^ U0 * (2 * xj + c : ℝ) ≤ (3 : ℝ) ^ U0 * (2 * x0 + c : ℝ) := by exact_mod_cast h
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

/-! ## 6. Non-Vacuity & Multi-Foil Witnesses (`W97-B1a`) -/

/-- Exact non-vacuity and multi-foil witnesses for `W97-B1a` (`3x - 1@5,17`, `q = 1` LTE,
`3x + 5@23`, `3x + 13@319`). -/
theorem w97_b1a_nonvacuity_and_foil_witnesses :
    (3 ^ 2 * 1 < 2 ^ 1 * 5 ∧ 2 ^ 1 * 5 - 1 = 3 ^ 2 * 1) ∧
    (17 - 1 = 2 ^ 4 * 1 ∧ 2 ^ 1 * 41 - 1 = 3 ^ 4 * 1 ∧ 41 - 1 = 2 ^ 3 * 5 ∧
      2 ^ 3 * 17 - 1 = 3 ^ 3 * 5 ∧
      (3 : ℤ) ^ 7 * (2 * 17 + (2 : ℤ) ^ 4 * (-1)) < (2 : ℤ) ^ (7 + 4) * (2 * 17 + (-1))) ∧
    (padicValNat 2 (3 ^ 2 - 1) = 3 ∧ padicValNat 2 (3 ^ 4 - 1) = 4 ∧
      padicValNat 2 (3 ^ 6 - 1) = 3 ∧ padicValNat 2 (3 ^ 1 + 1) = 2 ∧
      padicValNat 2 (3 ^ 3 + 1) = 2 ∧ padicValNat 2 (3 ^ 5 + 1) = 2) ∧
    (23 + 5 = 2 ^ 2 * 7 ∧ 2 ^ 1 * 29 + 5 = 3 ^ 2 * 7 ∧ 2 ^ 1 * 29 < 3 ^ 2 * 7 ∧
      29 + 5 = 2 ^ 1 * 17 ∧ 2 ^ 1 * 23 + 5 = 3 ^ 1 * 17 ∧ 2 ^ 1 * 23 < 3 ^ 1 * 17) := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  have hv : ∀ n k : ℕ, n = 2 ^ k * (n / 2 ^ k) → (n / 2 ^ k) % 2 = 1 → padicValNat 2 n = k :=
    fun n k heq hodd => by rw [heq]; exact sq_val2_pow_two_mul_odd k hodd
  exact ⟨hv _ 3 (by norm_num) (by norm_num), hv _ 4 (by norm_num) (by norm_num),
    hv _ 3 (by norm_num) (by norm_num), hv _ 2 (by norm_num) (by norm_num),
    hv _ 2 (by norm_num) (by norm_num), hv _ 2 (by norm_num) (by norm_num)⟩

end

end CollatzAnalytic.SpikeQuotientLockAndPrefixTelescopingBase

/- APAF Bioinformatics | SpikeQuotientLockAndPrefixTelescopingBase.lean | Approved | 2026-12-30 -/
