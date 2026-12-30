/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCDrawupDichotomy

/-!
# Occupation & Last-Visit Exponential Tails and All-Order Moments (`PT #322` Part 2)

Builds on `OddCDrawupDichotomy`, `OddCTwoBarrierRuinWaldAndOccupationCore`, and
`OddCWienerHopfMultiLadderConc`:

1. **Occupation and last-visit definitions** `aboveStartOcc`, `aboveStartLastVisit`,
   `orbitAboveStartOcc`, `orbitAboveStartLastVisit`, `orbitBelowStartOcc`, and
   `orbitBelowStartLastVisit`, with deterministic ordering `card_le_sup_id_Icc`.
2. **Sharp rational certificates** `phiUp_three_half_lt_eighteen_nineteenths` and
   `rhoStarUp3_lt_eighteen_nineteenths` (`228^2 * 3 = 155952 < 156025 = 395^2`).
3. **`p = 3` symbolic walk** (`oddShell_p3_last_visit_and_occ_exp_tail_and_moments`):
   exponential tails `rhoStarUp3^(ℓ + 1) ≤ (18 / 19)^(ℓ + 1)` and uniform-in-`K` all-order
   moments `k! * 19^k` (sharpened low-order corollaries `18` at `k = 1`, `666` at `k = 2`).
4. **`p = 3` actual orbit at exact threshold `x`** (`oddShell_p3_actual_orbit_last_visit_and_occ_moments`):
   carry transfer via `p3_syr_carry_ratio_le` (`r = 2`, `α = 1/2`, factor `√2`) plus mirror
   opposite-phase lower tail for `orbitBelowStartOcc`.
5. **All odd `p ≥ 5` mirror dual** (`oddShell_p_ge5_last_visit_below_exp_tail_and_moments`):
   zero carry loss under `p^K ≤ 2^{M - 1}`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCOccupationLastVisitMoments

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCTwoBarrierRuinWaldAndOccupationCore
open PostTaoBridge.OddCWienerHopfSpitzerBase
open PostTaoBridge.OddCWienerHopfSpitzerMoments
open PostTaoBridge.OddCWienerHopfMultiLadderConc
open PostTaoBridge.OddCDrawupChernoffBase

/-! ## 1. Occupation & Last-Visit Definitions and Rational Certificates -/

/-- Symbolic walk above-start occupation count `O_K^+`. -/
noncomputable def aboveStartOcc (p c x K : ℕ) : ℕ :=
  ((Finset.Icc 1 K).filter (fun t => (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t)).card

/-- Symbolic walk last visit above start `L_K^+` (`0` if never above start). -/
noncomputable def aboveStartLastVisit (p c x K : ℕ) : ℕ :=
  ((Finset.Icc 1 K).filter (fun t => (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t)).sup id

/-- Actual-orbit above-start occupation count `O_{K,orb}^+` (`T^t x ≥ x`). -/
noncomputable def orbitAboveStartOcc (p c x K : ℕ) : ℕ :=
  ((Finset.Icc 1 K).filter (fun t => (x : ℝ) ≤ ((syrOddStepP p c)^[t] x : ℝ))).card

/-- Actual-orbit last visit above start `L_{K,orb}^+` (`0` if never `≥ x`). -/
noncomputable def orbitAboveStartLastVisit (p c x K : ℕ) : ℕ :=
  ((Finset.Icc 1 K).filter (fun t => (x : ℝ) ≤ ((syrOddStepP p c)^[t] x : ℝ))).sup id

/-- Actual-orbit below-start occupation count `O_{K,orb}^-` (`T^t x ≤ x`). -/
noncomputable def orbitBelowStartOcc (p c x K : ℕ) : ℕ :=
  ((Finset.Icc 1 K).filter (fun t => ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ))).card

/-- Actual-orbit last visit below start `L_{K,orb}^-` (`0` if never `≤ x`). -/
noncomputable def orbitBelowStartLastVisit (p c x K : ℕ) : ℕ :=
  ((Finset.Icc 1 K).filter (fun t => ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ))).sup id

lemma card_le_sup_id_Icc {S : Finset ℕ} {K : ℕ} (hS : S ⊆ Finset.Icc 1 K) :
    S.card ≤ S.sup id ∧ S.sup id ≤ K := by
  have hsupK : S.sup id ≤ K := Finset.sup_le fun t ht => (Finset.mem_Icc.mp (hS ht)).2
  have hcard : S.card ≤ S.sup id := by
    have hsub : S ⊆ Finset.Icc 1 (S.sup id) := fun t ht =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS ht)).1, Finset.le_sup (f := id) ht⟩
    calc S.card ≤ (Finset.Icc 1 (S.sup id)).card := Finset.card_le_card hsub
      _ = S.sup id := by rw [Nat.card_Icc]; omega
  exact ⟨hcard, hsupK⟩

lemma lt_sup_id_iff_exists {S : Finset ℕ} {ℓ : ℕ} :
    ℓ < S.sup id ↔ ∃ t ∈ S, ℓ < t := by
  constructor
  · intro hlt
    by_contra hno; push Not at hno
    exact not_le.mpr hlt (Finset.sup_le hno)
  · rintro ⟨t, ht, hlt⟩
    exact lt_of_lt_of_le hlt (Finset.le_sup (f := id) ht)

/-- Direct rational certificate `phiUp 3 (1 / 2) < 18 / 19` and `rhoStarUp3 < 18 / 19`. -/
lemma phiUp_three_half_lt_eighteen_nineteenths :
    phiUp 3 (1 / 2) < 18 / 19 ∧ rhoStarUp3 < 18 / 19 := by
  have hhalf_lt : phiUp 3 (1 / 2) < 18 / 19 := by
    rw [phiUp_three_half_exact_and_bracket.1]
    have hden_pos : 0 < 2 * Real.sqrt 2 - 1 := by
      have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    rw [div_lt_iff₀ hden_pos]
    have hsq1 : (228 * Real.sqrt 3) ^ 2 < (395 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlin1 : 228 * Real.sqrt 3 < 395 := by nlinarith [Real.sqrt_nonneg 3]
    have hsq2 : (19 * Real.sqrt 3 + 18) ^ 2 < (36 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [hlin1]
    have hlin2 : 19 * Real.sqrt 3 + 18 < 36 * Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
    linarith
  exact ⟨hhalf_lt, lt_of_le_of_lt phiUp_three_rhoStar_bounds.2.2.2.1 hhalf_lt⟩

/-- Reusable all-order moment bound from a geometric tail `P(ℓ < f) ≤ C * ρ^(ℓ + 1)`. -/
lemma shell_geom_tail_moment_le {α : Type*} (S : Finset α) (f : α → ℕ)
    {K k : ℕ} {C ρ : ℝ} (hk : 1 ≤ k) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbd : ∀ x ∈ S, f x ≤ K)
    (htail : ∀ ℓ < K, ((S.filter (fun x => ℓ < f x)).card : ℝ) / (S.card : ℝ) ≤ C * ρ ^ (ℓ + 1)) :
    (∑ x ∈ S, (f x : ℝ) ^ k) / (S.card : ℝ) ≤ C * (k.factorial : ℝ) / (1 - ρ) ^ k := by
  rw [shell_moment_eq_sum_tail S f K k hk hbd]
  calc ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k) * _
      ≤ ∑ t ∈ Finset.range K, ((k.factorial : ℝ) * (Nat.choose (t + k - 1) (k - 1) : ℝ)) *
          (C * ρ ^ t) := Finset.sum_le_sum fun t ht => by
        have ht1 := htail t (Finset.mem_range.mp ht)
        have hρ_le : ρ ^ (t + 1) ≤ ρ ^ t := pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ t)
        exact mul_le_mul (pow_succ_sub_le_fact_choose t k hk)
          (le_trans ht1 (mul_le_mul_of_nonneg_left hρ_le hC))
          (by positivity) (by positivity)
    _ = C * (k.factorial : ℝ) * ∑ t ∈ Finset.range K,
          (Nat.choose (t + (k - 1)) (k - 1) : ℝ) * ρ ^ t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [show t + k - 1 = t + (k - 1) by omega]; ring
    _ ≤ C * (k.factorial : ℝ) * (1 / (1 - ρ) ^ ((k - 1) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le hρ0 hρ1 (k - 1) K) (by positivity)
    _ = C * (k.factorial : ℝ) / (1 - ρ) ^ k := by rw [Nat.sub_add_cancel hk]; ring

/-- Reusable sharpened `k = 1` and `k = 2` moment bounds from `P(ℓ < f) ≤ (18 / 19)^(ℓ + 1)`. -/
lemma shell_18_19_tail_m1_m2_le {α : Type*} (S : Finset α) (f : α → ℕ) {K : ℕ}
    (hbd : ∀ x ∈ S, f x ≤ K)
    (htail : ∀ ℓ < K, ((S.filter (fun x => ℓ < f x)).card : ℝ) / (S.card : ℝ) ≤
      (18 / 19 : ℝ) ^ (ℓ + 1)) :
    (∑ x ∈ S, (f x : ℝ)) / (S.card : ℝ) ≤ 18 ∧
    (∑ x ∈ S, (f x : ℝ) ^ 2) / (S.card : ℝ) ≤ 666 := by
  have hm1 : (∑ x ∈ S, (f x : ℝ)) / (S.card : ℝ) ≤ 18 := by
    have h := shell_moment_eq_sum_tail S f K 1 le_rfl hbd
    simp only [pow_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul] at h
    rw [h]
    have hsum0 := sum_choose_mul_pow_le (ρ := (18 / 19 : ℝ)) (by norm_num) (by norm_num) 0 K
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one] at hsum0
    calc ∑ t ∈ Finset.range K, ((S.filter (fun x => t < f x)).card : ℝ) / (S.card : ℝ)
        ≤ ∑ t ∈ Finset.range K, (18 / 19 : ℝ) ^ (t + 1) :=
          Finset.sum_le_sum fun t ht => htail t (Finset.mem_range.mp ht)
      _ = (18 / 19 : ℝ) * ∑ t ∈ Finset.range K, (18 / 19 : ℝ) ^ t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by rw [pow_succ']
      _ ≤ (18 / 19 : ℝ) * (1 / (1 - 18 / 19 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum0 (by norm_num)
      _ = 18 := by norm_num
  have hm2 : (∑ x ∈ S, (f x : ℝ) ^ 2) / (S.card : ℝ) ≤ 666 := by
    rw [shell_moment_eq_sum_tail S f K 2 (by decide) hbd]
    have hs := Finset.sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_left (htail t (Finset.mem_range.mp ht))
        (by rw [show ((t + 1 : ℕ) : ℝ) ^ 2 - (t : ℝ) ^ 2 = 2 * (t : ℝ) + 1 by push_cast; ring]
            positivity : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ 2 - (t : ℝ) ^ 2)
    have hsplit : ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ 2 - (t : ℝ) ^ 2) *
          (18 / 19 : ℝ) ^ (t + 1) =
        (18 / 19 : ℝ) * (∑ t ∈ Finset.range K, (18 / 19 : ℝ) ^ t) +
        2 * (18 / 19 : ℝ) * ∑ t ∈ Finset.range K, (t : ℝ) * (18 / 19 : ℝ) ^ t := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [pow_succ']; push_cast; ring
    have hsum0 := sum_choose_mul_pow_le (ρ := (18 / 19 : ℝ)) (by norm_num) (by norm_num) 0 K
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one] at hsum0
    have hsum1 : ∑ t ∈ Finset.range K, (t : ℝ) * (18 / 19 : ℝ) ^ t ≤
        (18 / 19 : ℝ) / (1 - 18 / 19 : ℝ) ^ 2 := by
      cases K with
      | zero => norm_num
      | succ K' =>
          rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
          have heq : ∑ u ∈ Finset.range K', ((u + 1 : ℕ) : ℝ) * (18 / 19 : ℝ) ^ (u + 1) =
              (18 / 19 : ℝ) * ∑ u ∈ Finset.range K',
                (Nat.choose (u + 1) 1 : ℝ) * (18 / 19 : ℝ) ^ u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Nat.choose_one_right, pow_succ']; ring
          rw [heq]
          have h1 := sum_choose_mul_pow_le (ρ := (18 / 19 : ℝ)) (by norm_num) (by norm_num) 1 K'
          norm_num at h1 ⊢; linarith
    rw [hsplit] at hs; norm_num at hsum0 hsum1; linarith
  exact ⟨hm1, hm2⟩

/-! ## 2. `p = 3` Symbolic Walk Occupation & Last-Visit Exponential Tails and Moments -/

/-- Unconditional `p = 3` symbolic walk exponential tails and uniform-in-`K` all-order moments
for `aboveStartOcc` and `aboveStartLastVisit` on `dyadicOddShell M`. -/
theorem oddShell_p3_last_visit_and_occ_exp_tail_and_moments {c M K ℓ k : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hℓ : ℓ < K) (hk : 1 ≤ k)
    (hcond : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    ((((dyadicOddShell M).filter (fun x => ℓ < aboveStartOcc 3 c x K)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ rhoStarUp3 ^ (ℓ + 1)) ∧
    ((((dyadicOddShell M).filter (fun x => ℓ < aboveStartLastVisit 3 c x K)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ (18 / 19 : ℝ) ^ (ℓ + 1)) ∧
    ((∑ x ∈ dyadicOddShell M, (aboveStartOcc 3 c x K : ℝ) ^ k) /
      ((dyadicOddShell M).card : ℝ) ≤ (k.factorial : ℝ) * (19 : ℝ) ^ k) ∧
    ((∑ x ∈ dyadicOddShell M, (aboveStartLastVisit 3 c x K : ℝ) ^ k) /
      ((dyadicOddShell M).card : ℝ) ≤ (k.factorial : ℝ) / (1 - rhoStarUp3) ^ k) := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have hrho_b := phiUp_three_rhoStar_bounds.2.2
  have hrho_lt := phiUp_three_half_lt_eighteen_nineteenths.2
  have hL_tail_rho : ∀ t : ℕ, t < K →
      (((dyadicOddShell M).filter (fun x => t < aboveStartLastVisit 3 c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarUp3 ^ (t + 1) := fun t ht => by
    have hsub : (dyadicOddShell M).filter (fun x => t < aboveStartLastVisit 3 c x K) ⊆
        (dyadicOddShell M).filter (fun x => ∃ s, t + 1 ≤ s ∧ s ≤ K ∧
          (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s) := fun x hx => by
      obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨s, hs, hts⟩ := lt_sup_id_iff_exists.mp hlt
      obtain ⟨hsI, hle⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hxS, s, by omega, (Finset.mem_Icc.mp hsI).2, hle⟩
    have h1 := (oddShell_p3_last_exit_and_occupation hc hM hcond).1 (t + 1) (by omega)
    exact le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) h1
  have hO_tail_rho : ∀ t : ℕ, t < K →
      (((dyadicOddShell M).filter (fun x => t < aboveStartOcc 3 c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarUp3 ^ (t + 1) := fun t ht => by
    have hsub : (dyadicOddShell M).filter (fun x => t < aboveStartOcc 3 c x K) ⊆
        (dyadicOddShell M).filter (fun x => t < aboveStartLastVisit 3 c x K) := fun x hx => by
      obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
      have hord := (card_le_sup_id_Icc
        (Finset.filter_subset (fun s => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s) (Finset.Icc 1 K))).1
      exact Finset.mem_filter.mpr ⟨hxS, lt_of_lt_of_le hlt hord⟩
    exact le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) (hL_tail_rho t ht)
  have hL_tail_18 : ∀ t : ℕ, t < K →
      (((dyadicOddShell M).filter (fun x => t < aboveStartLastVisit 3 c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ (18 / 19 : ℝ) ^ (t + 1) := fun t ht =>
    le_trans (hL_tail_rho t ht) (pow_le_pow_left₀ hrho_b.1.le hrho_lt.le (t + 1))
  have hO_le_K : ∀ x ∈ dyadicOddShell M, aboveStartOcc 3 c x K ≤ K := fun x _ =>
    let h := card_le_sup_id_Icc
      (Finset.filter_subset (fun s => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s) (Finset.Icc 1 K))
    le_trans h.1 h.2
  have hL_le_K : ∀ x ∈ dyadicOddShell M, aboveStartLastVisit 3 c x K ≤ K := fun x _ =>
    (card_le_sup_id_Icc
      (Finset.filter_subset (fun s => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s) (Finset.Icc 1 K))).2
  have hL_mom := shell_geom_tail_moment_le (dyadicOddShell M)
    (fun x => aboveStartLastVisit 3 c x K) hk (zero_le_one : (0 : ℝ) ≤ 1) hrho_b.1.le hrho_b.2.2 hL_le_K
    (fun t ht => by simpa only [one_mul] using hL_tail_rho t ht)
  have hO_mom : (∑ x ∈ dyadicOddShell M, (aboveStartOcc 3 c x K : ℝ) ^ k) /
      ((dyadicOddShell M).card : ℝ) ≤ (k.factorial : ℝ) * (19 : ℝ) ^ k := by
    have h1 := shell_geom_tail_moment_le (dyadicOddShell M)
      (fun x => aboveStartOcc 3 c x K) hk (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num) (by norm_num : (18 / 19 : ℝ) < 1)
      hO_le_K (fun t ht => by
        simpa only [one_mul] using le_trans (hO_tail_rho t ht)
          (pow_le_pow_left₀ hrho_b.1.le hrho_lt.le (t + 1)))
    have hsimp : 1 * (k.factorial : ℝ) / (1 - 18 / 19 : ℝ) ^ k = (k.factorial : ℝ) * (19 : ℝ) ^ k := by
      rw [one_mul, show (1 - 18 / 19 : ℝ) = 1 / 19 by norm_num, one_div_pow, div_div_eq_mul_div, div_one]
    rwa [hsimp] at h1
  exact ⟨hO_tail_rho ℓ hℓ, hL_tail_18 ℓ hℓ, hO_mom, by simpa only [one_mul] using hL_mom⟩

/-- Sharpened `k = 1` (`≤ 18`) and `k = 2` (`≤ 666`) uniform-in-`K` moment corollaries for `p = 3`. -/
lemma oddShell_p3_last_visit_m1_m2 {c M K : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hcond : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    (∑ x ∈ dyadicOddShell M, (aboveStartLastVisit 3 c x K : ℝ)) /
      ((dyadicOddShell M).card : ℝ) ≤ 18 ∧
    (∑ x ∈ dyadicOddShell M, (aboveStartLastVisit 3 c x K : ℝ) ^ 2) /
      ((dyadicOddShell M).card : ℝ) ≤ 666 :=
  shell_18_19_tail_m1_m2_le (dyadicOddShell M) (fun x => aboveStartLastVisit 3 c x K)
    (fun x _ => (card_le_sup_id_Icc
      (Finset.filter_subset (fun s => (2 : ℝ) ^ syrValSumP 3 c x s ≤ (3 : ℝ) ^ s) (Finset.Icc 1 K))).2)
    (fun _t ht => (oddShell_p3_last_visit_and_occ_exp_tail_and_moments hc hM ht le_rfl hcond).2.1)

/-! ## 3. `p = 3` Actual-Orbit Threshold `x` Carry Transfer & Mirror Lower Tail -/

/-- Exact carry transfer lemma at threshold `x`: under `2 * c * (3 / 2)^K ≤ 2^M`,
`x ≤ T_{3,c}^t(x)` implies `2^{S_t(x)} ≤ 2 * 3^t`. -/
lemma p3_orbit_ge_x_imp_valsum_le {c M K x t : ℕ}
    (hc : c % 2 = 1) (hx : x ∈ dyadicOddShell M) (ht : t ≤ K)
    (hcarry : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K ≤ (2 : ℝ) ^ M)
    (hge : (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) :
    (2 : ℝ) ^ syrValSumP 3 c x t ≤ 2 * (3 : ℝ) ^ t := by
  have hmem := Finset.mem_filter.mp hx
  have hx_lo : (2 : ℝ) ^ M ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hmem.1).1
  have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith [show (0 : ℝ) < (2 : ℝ) ^ M by positivity]
  have haff : (2 : ℝ) ^ syrValSumP 3 c x t * ((syrOddStepP 3 c)^[t] x : ℝ) =
      (3 : ℝ) ^ t * (x : ℝ) + (syrTupleCP 3 c x t : ℝ) := by
    exact_mod_cast syr_affine_identity_general_p 3 c t x (by decide) hc hmem.2
  have hcb := p3_syr_carry_ratio_le hc hmem.2 t
  have h32 : ((3 : ℝ) / 2) ^ t ≤ ((3 : ℝ) / 2) ^ K := pow_le_pow_right₀ (by norm_num) ht
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hcarry_half : (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤ (x : ℝ) / 2 := by
    have h1 : (c : ℝ) * (((3 : ℝ) / 2) ^ t - 1) ≤ (c : ℝ) * ((3 : ℝ) / 2) ^ K := by nlinarith
    linarith
  have hdiv : ((syrOddStepP 3 c)^[t] x : ℝ) =
      (3 : ℝ) ^ t * (x : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t +
        (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t := by
    field_simp [(by positivity : (2 : ℝ) ^ syrValSumP 3 c x t ≠ 0)]; linarith
  have hratio : (x : ℝ) / 2 ≤ (3 : ℝ) ^ t * (x : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t := by linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ syrValSumP 3 c x t)] at hratio
  nlinarith

/-- Unconditional `p = 3` actual-orbit last-visit tail (`√2 * (18 / 19)^(ℓ + 1)`), uniform-in-`K`
all-order occupation moments (`√2 * k! * 19^k`), and opposite-phase below-start occupation lower
tail on `dyadicOddShell M` (eliminating `PT #318`'s factor-`2` gap). -/
theorem oddShell_p3_actual_orbit_last_visit_and_occ_moments {c M K ℓ k : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hℓ : ℓ < K) (hk : 1 ≤ k)
    (hcond : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 2))
    (hcarry : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K ≤ (2 : ℝ) ^ M) :
    ((((dyadicOddShell M).filter (fun x => ℓ < orbitAboveStartLastVisit 3 c x K)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ Real.sqrt 2 * (18 / 19 : ℝ) ^ (ℓ + 1)) ∧
    ((∑ x ∈ dyadicOddShell M, (orbitAboveStartOcc 3 c x K : ℝ) ^ k) /
      ((dyadicOddShell M).card : ℝ) ≤ Real.sqrt 2 * (k.factorial : ℝ) * (19 : ℝ) ^ k) ∧
    ((((dyadicOddShell M).filter (fun x => orbitBelowStartOcc 3 c x K < K - (ℓ + 1))).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ Real.sqrt 2 * (18 / 19 : ℝ) ^ (ℓ + 1)) := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have hM2 : 2 ≤ M := by
    by_contra hlt; have : M = 1 := by omega
    subst this; norm_num at hcond
    have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ K := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : 1 ≤ K)
    linarith
  have h2_cond : (2 : ℝ) * (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) := by
    have hs : (2 : ℝ) * (2 : ℝ) ^ (M - 2) = (2 : ℝ) ^ (M - 1) := by
      rw [← pow_succ', show (M - 2) + 1 = M - 1 by omega]
    linarith
  have hL_tail : ∀ t : ℕ, t < K →
      (((dyadicOddShell M).filter (fun x => t < orbitAboveStartLastVisit 3 c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ Real.sqrt 2 * (18 / 19 : ℝ) ^ (t + 1) := fun t ht => by
    have hsub : (dyadicOddShell M).filter (fun x => t < orbitAboveStartLastVisit 3 c x K) ⊆
        (dyadicOddShell M).filter (fun x => ∃ s, t + 1 ≤ s ∧ s ≤ K ∧
          (2 : ℝ) ^ syrValSumP 3 c x s ≤ 2 * (3 : ℝ) ^ s) := fun x hx => by
      obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨s, hs, hts⟩ := lt_sup_id_iff_exists.mp hlt
      obtain ⟨hsI, hge⟩ := Finset.mem_filter.mp hs
      have hsK := (Finset.mem_Icc.mp hsI).2
      exact Finset.mem_filter.mpr ⟨hxS, s, by omega, hsK,
        p3_orbit_ge_x_imp_valsum_le hc hxS hsK hcarry hge⟩
    have hcyl := p3_last_exit_cylinder_bound hc (α := 1 / 2) (by norm_num) (by norm_num)
      (t + 1) K (M - 1) (2 ^ M + 1) 1 2 (by omega)
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) (by norm_num) h2_cond
    have hsh : (((dyadicOddShell M).filter (fun x => ∃ s, t + 1 ≤ s ∧ s ≤ K ∧
          (2 : ℝ) ^ syrValSumP 3 c x s ≤ 2 * (3 : ℝ) ^ s)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ Real.sqrt 2 * (18 / 19 : ℝ) ^ (t + 1) := by
      rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
      rw [div_le_iff₀ (by positivity)]
      have h2r : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
      have hphi := phiUp_three_half_lt_eighteen_nineteenths.1.le
      have hpow : phiUp 3 (1 / 2) ^ (t + 1) ≤ (18 / 19 : ℝ) ^ (t + 1) :=
        pow_le_pow_left₀ (phiUp_three_rhoStar_bounds.1 (1 / 2) (by norm_num) (by norm_num)).1.le
          hphi (t + 1)
      have h1 : (((Finset.range (2 ^ (M - 1))).filter
          (fun j => ∃ s, t + 1 ≤ s ∧ s ≤ K ∧
            (2 : ℝ) ^ syrValSumP 3 c (2 ^ M + 1 + 2 * j) s ≤ 2 * (3 : ℝ) ^ s)).card : ℝ) ≤
          (2 : ℝ) ^ (M - 1) * Real.sqrt 2 * phiUp 3 (1 / 2) ^ (t + 1) := by
        simpa only [one_mul, h2r] using hcyl
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (M - 1) * Real.sqrt 2 by positivity]
    exact le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) hsh
  have hO_tail : ∀ t : ℕ, t < K →
      (((dyadicOddShell M).filter (fun x => t < orbitAboveStartOcc 3 c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ Real.sqrt 2 * (18 / 19 : ℝ) ^ (t + 1) := fun t ht => by
    have hsub : (dyadicOddShell M).filter (fun x => t < orbitAboveStartOcc 3 c x K) ⊆
        (dyadicOddShell M).filter (fun x => t < orbitAboveStartLastVisit 3 c x K) := fun x hx => by
      obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
      have hord := (card_le_sup_id_Icc
        (Finset.filter_subset (fun s => (x : ℝ) ≤ ((syrOddStepP 3 c)^[s] x : ℝ)) (Finset.Icc 1 K))).1
      exact Finset.mem_filter.mpr ⟨hxS, lt_of_lt_of_le hlt hord⟩
    exact le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) (hL_tail t ht)
  have hO_mom : (∑ x ∈ dyadicOddShell M, (orbitAboveStartOcc 3 c x K : ℝ) ^ k) /
      ((dyadicOddShell M).card : ℝ) ≤ Real.sqrt 2 * (k.factorial : ℝ) * (19 : ℝ) ^ k := by
    have h1 := shell_geom_tail_moment_le (dyadicOddShell M)
      (fun x => orbitAboveStartOcc 3 c x K) hk (Real.sqrt_nonneg 2) (by norm_num)
      (by norm_num : (18 / 19 : ℝ) < 1)
      (fun x _ =>
        let h := card_le_sup_id_Icc
          (Finset.filter_subset (fun s => (x : ℝ) ≤ ((syrOddStepP 3 c)^[s] x : ℝ)) (Finset.Icc 1 K));
        le_trans h.1 h.2)
      hO_tail
    have hsimp : Real.sqrt 2 * (k.factorial : ℝ) / (1 - 18 / 19 : ℝ) ^ k =
        Real.sqrt 2 * (k.factorial : ℝ) * (19 : ℝ) ^ k := by
      rw [show (1 - 18 / 19 : ℝ) = 1 / 19 by norm_num, one_div_pow, div_div_eq_mul_div, div_one]
    rwa [hsimp] at h1
  have hbelow_sub : (dyadicOddShell M).filter (fun x => orbitBelowStartOcc 3 c x K < K - (ℓ + 1)) ⊆
      (dyadicOddShell M).filter (fun x => ℓ < orbitAboveStartLastVisit 3 c x K) := fun x hx => by
    obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
    by_contra hle; push Not at hle
    have hsubI : Finset.Icc (ℓ + 2) K ⊆
        (Finset.Icc 1 K).filter (fun t => ((syrOddStepP 3 c)^[t] x : ℝ) ≤ (x : ℝ)) := fun t ht => by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, ?_⟩
      by_contra hgt; push Not at hgt
      have ht_mem : t ∈ (Finset.Icc 1 K).filter (fun s => (x : ℝ) ≤ ((syrOddStepP 3 c)^[s] x : ℝ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hgt.le⟩
      have := Finset.le_sup (f := id) ht_mem
      change t ≤ orbitAboveStartLastVisit 3 c x K at this
      omega
    have hc_ge : K - (ℓ + 1) ≤ orbitBelowStartOcc 3 c x K := by
      have := Finset.card_le_card hsubI
      rw [Nat.card_Icc] at this; unfold orbitBelowStartOcc; omega
    omega
  exact ⟨hL_tail ℓ hℓ, hO_mom, le_trans (div_le_div_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card hbelow_sub) hS_pos.le) (hL_tail ℓ hℓ)⟩

/-! ## 4. All Odd `p ≥ 5` Mirror-Dual Below-Start Occupation & Last-Visit Moments -/

/-- Unconditional all-odd `p ≥ 5` mirror-dual below-start last-visit exponential tail,
all-order uniform-in-`K` occupation moments, and opposite-phase above-start lower tail on
`dyadicOddShell M` (zero carry loss under `p^K ≤ 2^{M - 1}`). -/
theorem oddShell_p_ge5_last_visit_below_exp_tail_and_moments {p c M K ℓ k : ℕ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M) (hℓ : ℓ < K) (hk : 1 ≤ k)
    (hcond : (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    ((((dyadicOddShell M).filter (fun x => ℓ < orbitBelowStartLastVisit p c x K)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p ^ (ℓ + 1)) ∧
    ((∑ x ∈ dyadicOddShell M, (orbitBelowStartOcc p c x K : ℝ) ^ k) /
      ((dyadicOddShell M).card : ℝ) ≤ (k.factorial : ℝ) / (1 - rhoStarDown p) ^ k) ∧
    ((((dyadicOddShell M).filter (fun x => orbitAboveStartOcc p c x K < K - (ℓ + 1))).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p ^ (ℓ + 1)) := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have hrho := (phiDown_lt_one_and_rhoStar_bounds hp5).2.2
  have hL_tail : ∀ t : ℕ, t < K →
      (((dyadicOddShell M).filter (fun x => t < orbitBelowStartLastVisit p c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p ^ (t + 1) := fun t ht => by
    have hsub : (dyadicOddShell M).filter (fun x => t < orbitBelowStartLastVisit p c x K) ⊆
        (dyadicOddShell M).filter (fun x : ℕ => ∃ s, t + 1 ≤ s ∧ s ≤ K ∧
          ((syrOddStepP p c)^[s] x : ℝ) ≤ (x : ℝ)) := fun x hx => by
      obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨s, hs, hts⟩ := lt_sup_id_iff_exists.mp hlt
      obtain ⟨hsI, hle⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hxS, s, by omega, (Finset.mem_Icc.mp hsI).2, hle⟩
    have h1 := (oddShell_p_ge5_last_exit_and_occupation hp hp5 hc hM hcond).2.2.1 (t + 1) (by omega)
    exact le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) h1
  have hO_tail : ∀ t : ℕ, t < K →
      (((dyadicOddShell M).filter (fun x => t < orbitBelowStartOcc p c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p ^ (t + 1) := fun t ht => by
    have hsub : (dyadicOddShell M).filter (fun x => t < orbitBelowStartOcc p c x K) ⊆
        (dyadicOddShell M).filter (fun x => t < orbitBelowStartLastVisit p c x K) := fun x hx => by
      obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
      have hord := (card_le_sup_id_Icc
        (Finset.filter_subset (fun s => ((syrOddStepP p c)^[s] x : ℝ) ≤ (x : ℝ)) (Finset.Icc 1 K))).1
      exact Finset.mem_filter.mpr ⟨hxS, lt_of_lt_of_le hlt hord⟩
    exact le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) (hL_tail t ht)
  have hO_mom := shell_geom_tail_moment_le (dyadicOddShell M)
    (fun x => orbitBelowStartOcc p c x K) hk (zero_le_one : (0 : ℝ) ≤ 1) hrho.1.le hrho.2
    (fun x _ =>
      let h := card_le_sup_id_Icc
        (Finset.filter_subset (fun s => ((syrOddStepP p c)^[s] x : ℝ) ≤ (x : ℝ)) (Finset.Icc 1 K));
      le_trans h.1 h.2)
    (fun t ht => by simpa only [one_mul] using hO_tail t ht)
  have habove_sub : (dyadicOddShell M).filter (fun x => orbitAboveStartOcc p c x K < K - (ℓ + 1)) ⊆
      (dyadicOddShell M).filter (fun x => ℓ < orbitBelowStartLastVisit p c x K) := fun x hx => by
    obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
    by_contra hle; push Not at hle
    have hsubI : Finset.Icc (ℓ + 2) K ⊆
        (Finset.Icc 1 K).filter (fun t => (x : ℝ) ≤ ((syrOddStepP p c)^[t] x : ℝ)) := fun t ht => by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, ?_⟩
      by_contra hlt'; push Not at hlt'
      have ht_mem : t ∈ (Finset.Icc 1 K).filter (fun s => ((syrOddStepP p c)^[s] x : ℝ) ≤ (x : ℝ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hlt'.le⟩
      have := Finset.le_sup (f := id) ht_mem
      change t ≤ orbitBelowStartLastVisit p c x K at this
      omega
    have hc_ge : K - (ℓ + 1) ≤ orbitAboveStartOcc p c x K := by
      have := Finset.card_le_card hsubI
      rw [Nat.card_Icc] at this; unfold orbitAboveStartOcc; omega
    omega
  exact ⟨hL_tail ℓ hℓ, by simpa only [one_mul] using hO_mom,
    le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card habove_sub) hS_pos.le) (hL_tail ℓ hℓ)⟩

end PostTaoBridge.OddCOccupationLastVisitMoments

/- APAF Bioinformatics | OddCOccupationLastVisitMoments.lean | Approved | 2026-12-28 -/
