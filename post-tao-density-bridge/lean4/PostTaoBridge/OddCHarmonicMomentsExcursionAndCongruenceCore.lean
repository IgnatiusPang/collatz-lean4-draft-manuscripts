/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.OddCHarmonicPotentialAndValuationRunCore

/-!
# Odd-`c` Harmonic Moments, Participation Ratio, Excursion Locks & Congruence Densities (`#248`)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) Wall-2 upgrades across **every odd `c ≥ 1`
with `3 ∤ c`** on top of `#247`:

1. **`odd_c_second_order_harmonic_and_all_m_participation_ratio`:**
   * Exact second-order harmonic identity:
     `∑' k, (6 R_{N+k} - c) / P_{N+k}^2 = 9 R_N^2 / (c P_N^2)`.
   * All-`m ≥ 1` harmonic moment ceiling:
     `∑' k, 1 / P_{N+k}^m ≤ (3^m / (3^m - 2^m)) * (R_N / (c P_N))^m` (strict `<` for all `m ≥ 2`).
   * Parameter-free participation ratio for all `m ≥ 2`:
     `3^m - 2^m < (∑' k, 1 / P_{N+k})^m / (∑' k, 1 / P_{N+k}^m)` (`> 5` at `m = 2`, `> 19` at `m = 3`).
2. **`odd_c_excursion_lock_and_harmonic_occupation_time`:**
   * Future-minimum excursion lock `P_{N+k} > c P_N / R_N`, sharpened to
     `P_{N+k} > c P_N / (R_N - c / 3)` for all `k ≥ 1`.
   * Normalised harmonic occupation time `∑' k, P_N / P_{N+k} = 3 R_N / c > 3` (and tail `> 2`).
3. **`odd_c_ballot_ray_drop_sparsity_congruences_and_ascent_ratio`:**
   * Exact pointwise mod-`4` and mod-`8` step equivalences.
   * All-`d ≥ 2` drop-band sparsity, `{1, 2}`-step density `> (707 / 1000) K`, mod-`4`/mod-`8`
     congruence densities, and average ascent-to-drop ratio `> 709 / 1000`.
4. **Principal Declaration `#248`:** `odd_c_harmonic_moments_excursion_and_congruence_core`.
-/

namespace PostTaoBridge.OddCHarmonicMomentsExcursionAndCongruenceCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open PostTaoBridge.OddCArchimedeanRemainderBase
open PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore
open PostTaoBridge.OddCInfiniteBallotRayAndExactTailCore
open PostTaoBridge.OddCHarmonicPotentialAndValuationRunCore

/-! ## 1. Helper: Exact Geometric Sum & `log 3 / log 2` Bound -/

private lemma log3_div_log2_lt : Real.log 3 / Real.log 2 < 1585 / 1000 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : (3 : ℝ) ^ (25 : ℕ) = 847288609443 := by norm_num
  have h5 : (2 : ℝ) ^ (40 : ℕ) = 1099511627776 := by norm_num
  have h1 : (847288609443 : ℝ) ^ (2 : ℕ) * 1000 < (1099511627776 : ℝ) ^ (2 : ℕ) * 594 := by norm_num
  have h2 : (594 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (3 : ℕ) < (1000 : ℝ) ^ (4 : ℕ) := by norm_num
  have hl1 := Real.log_lt_log (by positivity) h1
  have hl2 := Real.log_lt_log (by positivity) h2
  rw [← h4, ← h5,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl1
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hl2
  push_cast at hl1 hl2
  rw [div_lt_iff₀ hlog2]
  linarith

private lemma geom_sum_two_thirds_eq (m : ℕ) :
    ∑ j ∈ Finset.range m, ((2 : ℝ) / 3) ^ (m - 1 - j) =
      ((3 : ℝ) ^ m - (2 : ℝ) ^ m) / (3 : ℝ) ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
      have hrev : ∑ j ∈ Finset.range (m + 1), ((2 : ℝ) / 3) ^ (m - j) =
          ∑ i ∈ Finset.range (m + 1), ((2 : ℝ) / 3) ^ i := by
        simpa [Nat.succ_sub_succ_eq_sub] using
          (Finset.sum_range_reflect (fun i => ((2 : ℝ) / 3) ^ i) (m + 1))
      simp only [Nat.add_sub_cancel]
      rw [hrev, geom_sum_eq (by norm_num : (2 : ℝ) / 3 ≠ 1) (m + 1), div_pow]
      have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
      have h3m1 : (3 : ℝ) ^ (m + 1) = (3 : ℝ) ^ m * 3 := pow_succ 3 m
      rw [h3m1]; field_simp [h3m]; ring

private lemma step_lower_bound_pow_sum {a b x : ℝ} {m : ℕ}
    (hx : 0 < x) (hdiff : a - b = x / 3) (ha : x < a) (hb : (2 : ℝ) * x / 3 < b)
    (hm : 1 ≤ m) :
    (((3 : ℝ) ^ m - (2 : ℝ) ^ m) / (3 : ℝ) ^ m) * x ^ m ≤ a ^ m - b ^ m ∧
    (2 ≤ m → (((3 : ℝ) ^ m - (2 : ℝ) ^ m) / (3 : ℝ) ^ m) * x ^ m < a ^ m - b ^ m) := by
  have hb_nn : 0 ≤ b := by linarith
  have hfac : a ^ m - b ^ m = (a - b) * ∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j) := by
    have hgm := geom_sum₂_mul a b m
    linarith [hgm]
  have hterm_le : ∀ j ∈ Finset.range m,
      x ^ (m - 1) * ((2 : ℝ) / 3) ^ (m - 1 - j) ≤ a ^ j * b ^ (m - 1 - j) := fun j hj => by
    have hjm : j ≤ m - 1 := by have := Finset.mem_range.mp hj; omega
    have hpow_eq : x ^ (m - 1) * ((2 : ℝ) / 3) ^ (m - 1 - j) =
        x ^ j * ((2 : ℝ) * x / 3) ^ (m - 1 - j) := by
      have : x ^ (m - 1) = x ^ j * x ^ (m - 1 - j) := by
        rw [← pow_add, show j + (m - 1 - j) = m - 1 by omega]
      rw [this, mul_assoc, ← mul_pow]
      congr 2; ring
    rw [hpow_eq]
    exact mul_le_mul (pow_le_pow_left₀ hx.le ha.le j) (pow_le_pow_left₀ (by linarith) hb.le _)
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hsum_eq : x / 3 * (x ^ (m - 1) * (((3 : ℝ) ^ m - (2 : ℝ) ^ m) / (3 : ℝ) ^ (m - 1))) =
      (((3 : ℝ) ^ m - (2 : ℝ) ^ m) / (3 : ℝ) ^ m) * x ^ m := by
    have h3 : (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 1) * 3 := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    have hx_p : x ^ m = x ^ (m - 1) * x := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [h3, hx_p]; field_simp [show (3 : ℝ) ^ (m - 1) ≠ 0 by positivity]
  have hle : (((3 : ℝ) ^ m - (2 : ℝ) ^ m) / (3 : ℝ) ^ m) * x ^ m ≤ a ^ m - b ^ m := by
    rw [hfac, hdiff, ← hsum_eq, ← geom_sum_two_thirds_eq m, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
  refine ⟨hle, fun hm2 => ?_⟩
  rw [hfac, hdiff, ← hsum_eq, ← geom_sum_two_thirds_eq m, Finset.mul_sum]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine Finset.sum_lt_sum hterm_le ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  simp only [pow_zero, one_mul]
  have : ((2 : ℝ) * x / 3) ^ (m - 1) < b ^ (m - 1) :=
    pow_lt_pow_left₀ hb (by positivity) (by omega)
  have hrew : x ^ (m - 1) * ((2 : ℝ) / 3) ^ (m - 1) = ((2 : ℝ) * x / 3) ^ (m - 1) := by
    rw [← mul_pow]; congr 1; ring
  simpa only [Nat.sub_zero, hrew] using this

/-! ## 2. Second-Order Harmonic Identity, All-`m` Moment Ceiling, & Participation Ratio -/

/-- **Exact Second-Order Harmonic Identity, All-`m` Moment Ceiling, & Participation Ratio (`0` Axioms).** -/
theorem odd_c_second_order_harmonic_and_all_m_participation_ratio
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    (∀ N : ℕ,
      Summable (fun k : ℕ => (6 * oddCSyrRem c hstep (N + k) - (c : ℝ)) / (oddCSyrPot c hstep (N + k)) ^ 2) ∧
      ∑' k : ℕ, (6 * oddCSyrRem c hstep (N + k) - (c : ℝ)) / (oddCSyrPot c hstep (N + k)) ^ 2 =
        9 * (oddCSyrRem c hstep N) ^ 2 / ((c : ℝ) * (oddCSyrPot c hstep N) ^ 2)) ∧
    (∀ N m : ℕ, 1 ≤ m →
      Summable (fun k : ℕ => 1 / (oddCSyrPot c hstep (N + k)) ^ m) ∧
      ∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ m ≤
        ((3 : ℝ) ^ m / ((3 : ℝ) ^ m - (2 : ℝ) ^ m)) *
          (oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) ^ m) ∧
    (∀ N m : ℕ, 2 ≤ m →
      ∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ m <
        ((3 : ℝ) ^ m / ((3 : ℝ) ^ m - (2 : ℝ) ^ m)) *
          (oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) ^ m ∧
      (3 : ℝ) ^ m - (2 : ℝ) ^ m <
        (∑' k : ℕ, 1 / oddCSyrPot c hstep (N + k)) ^ m /
          (∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ m)) ∧
    (∀ N : ℕ,
      (5 : ℝ) < (∑' k : ℕ, 1 / oddCSyrPot c hstep (N + k)) ^ 2 /
        (∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ 2) ∧
      (19 : ℝ) < (∑' k : ℕ, 1 / oddCSyrPot c hstep (N + k)) ^ 3 /
        (∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ 3)) := by
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  obtain ⟨hR_gt, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc_odd hc3 hodd hinj hstep
  obtain ⟨hdiff, hRP_zero, hharm, _⟩ :=
    odd_c_exact_harmonic_potential_and_remainder_series hc_pos hc_odd hc3 hodd hinj hstep
  obtain ⟨hbd, _, _, _⟩ :=
    odd_c_exact_relative_excess_tail_series hc_pos hc_odd hc3 hodd hinj hstep
  have hP_pos : ∀ t : ℕ, 0 < oddCSyrPot c hstep t := fun t => (hbd t).1
  -- Part 1: exact 2nd-order harmonic identity
  have h2nd : ∀ N : ℕ,
      Summable (fun k : ℕ => (6 * oddCSyrRem c hstep (N + k) - (c : ℝ)) / (oddCSyrPot c hstep (N + k)) ^ 2) ∧
      ∑' k : ℕ, (6 * oddCSyrRem c hstep (N + k) - (c : ℝ)) / (oddCSyrPot c hstep (N + k)) ^ 2 =
        9 * (oddCSyrRem c hstep N) ^ 2 / ((c : ℝ) * (oddCSyrPot c hstep N) ^ 2) := fun N => by
    have hstep2 : ∀ t : ℕ,
        (oddCSyrRem c hstep t / oddCSyrPot c hstep t) ^ 2 -
          (oddCSyrRem c hstep (t + 1) / oddCSyrPot c hstep (t + 1)) ^ 2 =
        ((c : ℝ) / 9) * ((6 * oddCSyrRem c hstep t - (c : ℝ)) / (oddCSyrPot c hstep t) ^ 2) := fun t => by
      have hd := hdiff t
      have hPt := (hP_pos t).ne'
      have hb : oddCSyrRem c hstep (t + 1) / oddCSyrPot c hstep (t + 1) =
          oddCSyrRem c hstep t / oddCSyrPot c hstep t - ((c : ℝ) / 3) * (1 / oddCSyrPot c hstep t) := by
        linarith
      rw [hb]; field_simp [hPt]; ring
    have hpart : ∀ K : ℕ,
        ∑ k ∈ Finset.range K,
          (6 * oddCSyrRem c hstep (N + k) - (c : ℝ)) / (oddCSyrPot c hstep (N + k)) ^ 2 =
        (9 / (c : ℝ)) * ((oddCSyrRem c hstep N / oddCSyrPot c hstep N) ^ 2 -
          (oddCSyrRem c hstep (N + K) / oddCSyrPot c hstep (N + K)) ^ 2) := fun K => by
      induction K with
      | zero => simp
      | succ K ih =>
          rw [Finset.sum_range_succ, ih]
          have hd := hstep2 (N + K)
          rw [show N + (K + 1) = N + K + 1 by omega]
          field_simp [hc_p.ne'] at hd ⊢; linarith
    have htend : Tendsto (fun K : ℕ =>
        ∑ k ∈ Finset.range K,
          (6 * oddCSyrRem c hstep (N + k) - (c : ℝ)) / (oddCSyrPot c hstep (N + k)) ^ 2)
        atTop (𝓝 (9 * (oddCSyrRem c hstep N) ^ 2 / ((c : ℝ) * (oddCSyrPot c hstep N) ^ 2))) := by
      have hsh : Tendsto (fun K : ℕ => (oddCSyrRem c hstep (N + K) / oddCSyrPot c hstep (N + K)) ^ 2)
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun K : ℕ => oddCSyrRem c hstep (N + K) / oddCSyrPot c hstep (N + K)) atTop (𝓝 0) :=
          (hRP_zero.comp (tendsto_add_atTop_nat N)).congr fun K => by dsimp; rw [Nat.add_comm]
        simpa using h0.pow 2
      have h1 := ((tendsto_const_nhds.sub hsh).const_mul (9 / (c : ℝ))).congr fun K => (hpart K).symm
      rw [sub_zero] at h1
      have heq : (9 / (c : ℝ)) * (oddCSyrRem c hstep N / oddCSyrPot c hstep N) ^ 2 =
          9 * (oddCSyrRem c hstep N) ^ 2 / ((c : ℝ) * (oddCSyrPot c hstep N) ^ 2) := by
        rw [div_pow]; ring
      rwa [heq] at h1
    have hhs : HasSum
        (fun k : ℕ => (6 * oddCSyrRem c hstep (N + k) - (c : ℝ)) / (oddCSyrPot c hstep (N + k)) ^ 2)
        (9 * (oddCSyrRem c hstep N) ^ 2 / ((c : ℝ) * (oddCSyrPot c hstep N) ^ 2)) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun k =>
        div_nonneg (by linarith [hR_gt (N + k)]) (sq_nonneg _)) _).mpr htend
    exact ⟨hhs.summable, hhs.tsum_eq⟩
  -- Part 2: all-m ≥ 1 moment ceiling (strict < for m ≥ 2)
  have hall_m : ∀ N m : ℕ, 1 ≤ m →
      Summable (fun k : ℕ => 1 / (oddCSyrPot c hstep (N + k)) ^ m) ∧
      ∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ m ≤
        ((3 : ℝ) ^ m / ((3 : ℝ) ^ m - (2 : ℝ) ^ m)) *
          (oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) ^ m ∧
      (2 ≤ m →
        ∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ m <
          ((3 : ℝ) ^ m / ((3 : ℝ) ^ m - (2 : ℝ) ^ m)) *
            (oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) ^ m) := fun N m hm => by
    have h3m_gt : (2 : ℝ) ^ m < (3 : ℝ) ^ m := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have hdiff_pos : 0 < (3 : ℝ) ^ m - (2 : ℝ) ^ m := sub_pos.mpr h3m_gt
    have hstep_m : ∀ t : ℕ,
        (((3 : ℝ) ^ m - (2 : ℝ) ^ m) / (3 : ℝ) ^ m) * ((c : ℝ) / oddCSyrPot c hstep t) ^ m ≤
          (oddCSyrRem c hstep t / oddCSyrPot c hstep t) ^ m -
            (oddCSyrRem c hstep (t + 1) / oddCSyrPot c hstep (t + 1)) ^ m ∧
        (2 ≤ m →
          (((3 : ℝ) ^ m - (2 : ℝ) ^ m) / (3 : ℝ) ^ m) * ((c : ℝ) / oddCSyrPot c hstep t) ^ m <
            (oddCSyrRem c hstep t / oddCSyrPot c hstep t) ^ m -
              (oddCSyrRem c hstep (t + 1) / oddCSyrPot c hstep (t + 1)) ^ m) := fun t => by
      have hPt := hP_pos t
      have ha : (c : ℝ) / oddCSyrPot c hstep t < oddCSyrRem c hstep t / oddCSyrPot c hstep t :=
        div_lt_div_of_pos_right (hR_gt t) hPt
      have hd : oddCSyrRem c hstep t / oddCSyrPot c hstep t -
          oddCSyrRem c hstep (t + 1) / oddCSyrPot c hstep (t + 1) =
          ((c : ℝ) / oddCSyrPot c hstep t) / 3 := by
        have := hdiff t; field_simp [hPt.ne'] at this ⊢; linarith
      have hb : (2 : ℝ) * ((c : ℝ) / oddCSyrPot c hstep t) / 3 <
          oddCSyrRem c hstep (t + 1) / oddCSyrPot c hstep (t + 1) := by linarith
      exact step_lower_bound_pow_sum (div_pos hc_p hPt) hd ha hb hm
    set coeff : ℝ := (3 : ℝ) ^ m / (((3 : ℝ) ^ m - (2 : ℝ) ^ m) * (c : ℝ) ^ m)
    have hcoeff_pos : 0 < coeff := by positivity
    have hterm_le : ∀ k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ m ≤
        coeff * ((oddCSyrRem c hstep (N + k) / oddCSyrPot c hstep (N + k)) ^ m -
          (oddCSyrRem c hstep (N + k + 1) / oddCSyrPot c hstep (N + k + 1)) ^ m) := fun k => by
      have h := mul_le_mul_of_nonneg_left (hstep_m (N + k)).1 hcoeff_pos.le
      have hl : coeff * ((((3 : ℝ) ^ m - (2 : ℝ) ^ m) / (3 : ℝ) ^ m) *
          ((c : ℝ) / oddCSyrPot c hstep (N + k)) ^ m) = 1 / (oddCSyrPot c hstep (N + k)) ^ m := by
        dsimp [coeff]; rw [div_pow]
        field_simp [hdiff_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 3) m).ne', (pow_pos hc_p m).ne',
          (pow_pos (hP_pos (N + k)) m).ne']
      linarith
    have hhs_tel : HasSum (fun k : ℕ =>
        (oddCSyrRem c hstep (N + k) / oddCSyrPot c hstep (N + k)) ^ m -
          (oddCSyrRem c hstep (N + k + 1) / oddCSyrPot c hstep (N + k + 1)) ^ m)
        ((oddCSyrRem c hstep N / oddCSyrPot c hstep N) ^ m) := by
      refine (hasSum_iff_tendsto_nat_of_nonneg (fun k =>
        sub_nonneg.mpr (by
          have h1 := (hstep_m (N + k)).1
          have h2 : 0 ≤ (((3 : ℝ) ^ m - (2 : ℝ) ^ m) / (3 : ℝ) ^ m) * ((c : ℝ) / oddCSyrPot c hstep (N + k)) ^ m := by
            positivity [hP_pos (N + k)]
          linarith)) _).mpr ?_
      have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K,
          ((oddCSyrRem c hstep (N + k) / oddCSyrPot c hstep (N + k)) ^ m -
            (oddCSyrRem c hstep (N + k + 1) / oddCSyrPot c hstep (N + k + 1)) ^ m) =
          (oddCSyrRem c hstep N / oddCSyrPot c hstep N) ^ m -
            (oddCSyrRem c hstep (N + K) / oddCSyrPot c hstep (N + K)) ^ m := fun K => by
        induction K with
        | zero => simp
        | succ K ih =>
            rw [Finset.sum_range_succ, ih, show N + (K + 1) = N + K + 1 by omega]; ring
      have hsh : Tendsto (fun K : ℕ => (oddCSyrRem c hstep (N + K) / oddCSyrPot c hstep (N + K)) ^ m)
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun K : ℕ => oddCSyrRem c hstep (N + K) / oddCSyrPot c hstep (N + K)) atTop (𝓝 0) :=
          (hRP_zero.comp (tendsto_add_atTop_nat N)).congr fun K => by dsimp; rw [Nat.add_comm]
        simpa [zero_pow (by omega : m ≠ 0)] using h0.pow m
      simpa [sub_zero] using (tendsto_const_nhds.sub hsh).congr fun K => (hpart K).symm
    have hhs_rhs : HasSum (fun k : ℕ => coeff *
        ((oddCSyrRem c hstep (N + k) / oddCSyrPot c hstep (N + k)) ^ m -
          (oddCSyrRem c hstep (N + k + 1) / oddCSyrPot c hstep (N + k + 1)) ^ m))
        (((3 : ℝ) ^ m / ((3 : ℝ) ^ m - (2 : ℝ) ^ m)) *
          (oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) ^ m) := by
      have hval : coeff * (oddCSyrRem c hstep N / oddCSyrPot c hstep N) ^ m =
          ((3 : ℝ) ^ m / ((3 : ℝ) ^ m - (2 : ℝ) ^ m)) *
            (oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) ^ m := by
        dsimp [coeff]; rw [div_pow, div_pow, mul_pow]
        field_simp [hdiff_pos.ne', (pow_pos hc_p m).ne', (pow_pos (hP_pos N) m).ne']
      rw [← hval]; exact hhs_tel.mul_left coeff
    have hs_lhs : Summable (fun k : ℕ => 1 / (oddCSyrPot c hstep (N + k)) ^ m) :=
      Summable.of_nonneg_of_le (fun k => by positivity [hP_pos (N + k)]) hterm_le hhs_rhs.summable
    have hle : ∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ m ≤
        ((3 : ℝ) ^ m / ((3 : ℝ) ^ m - (2 : ℝ) ^ m)) *
          (oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) ^ m :=
      (hs_lhs.tsum_le_tsum hterm_le hhs_rhs.summable).trans_eq hhs_rhs.tsum_eq
    refine ⟨hs_lhs, hle, fun hm2 => ?_⟩
    have hlt0 : 1 / (oddCSyrPot c hstep (N + 0)) ^ m <
        coeff * ((oddCSyrRem c hstep (N + 0) / oddCSyrPot c hstep (N + 0)) ^ m -
          (oddCSyrRem c hstep (N + 0 + 1) / oddCSyrPot c hstep (N + 0 + 1)) ^ m) := by
      have h := mul_lt_mul_of_pos_left ((hstep_m (N + 0)).2 hm2) hcoeff_pos
      have hl : coeff * ((((3 : ℝ) ^ m - (2 : ℝ) ^ m) / (3 : ℝ) ^ m) *
          ((c : ℝ) / oddCSyrPot c hstep (N + 0)) ^ m) = 1 / (oddCSyrPot c hstep (N + 0)) ^ m := by
        dsimp [coeff]; rw [div_pow]
        field_simp [hdiff_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 3) m).ne', (pow_pos hc_p m).ne',
          (pow_pos (hP_pos (N + 0)) m).ne']
      linarith
    exact (hs_lhs.tsum_lt_tsum hterm_le hlt0 hhs_rhs.summable).trans_eq hhs_rhs.tsum_eq
  -- Part 3: participation ratio
  have hpart : ∀ N m : ℕ, 2 ≤ m →
      ∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ m <
        ((3 : ℝ) ^ m / ((3 : ℝ) ^ m - (2 : ℝ) ^ m)) *
          (oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) ^ m ∧
      (3 : ℝ) ^ m - (2 : ℝ) ^ m <
        (∑' k : ℕ, 1 / oddCSyrPot c hstep (N + k)) ^ m /
          (∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ m) := fun N m hm2 => by
    obtain ⟨hs_m, _, hlt_f⟩ := hall_m N m (by omega)
    have hlt := hlt_f hm2
    have hsum1 := (hharm N).2
    have hS_pos : 0 < ∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ m :=
      lt_of_lt_of_le (by positivity [hP_pos (N + 0)]) (hs_m.le_tsum 0 (fun k _ => by positivity [hP_pos (N + k)]))
    have hdiff_pos : 0 < (3 : ℝ) ^ m - (2 : ℝ) ^ m :=
      sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
    have h1m : (∑' k : ℕ, 1 / oddCSyrPot c hstep (N + k)) ^ m =
        (3 : ℝ) ^ m * (oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) ^ m := by
      rw [hsum1, ← mul_pow]; congr 1; ring
    refine ⟨hlt, (lt_div_iff₀ hS_pos).mpr ?_⟩
    rw [h1m]
    have := mul_lt_mul_of_pos_left hlt hdiff_pos
    field_simp [hdiff_pos.ne'] at this; linarith
  refine ⟨h2nd, fun N m hm => ⟨(hall_m N m hm).1, (hall_m N m hm).2.1⟩, hpart, fun N => ?_⟩
  exact ⟨by have h := (hpart N 2 (by decide)).2; rw [show (3 : ℝ) ^ 2 - (2 : ℝ) ^ 2 = 5 by norm_num] at h; exact h,
    by have h := (hpart N 3 (by decide)).2; rw [show (3 : ℝ) ^ 3 - (2 : ℝ) ^ 3 = 19 by norm_num] at h; exact h⟩

/-! ## 3. Future-Minimum Excursion Lock & Harmonic Occupation Time -/

/-- **Future-Minimum Excursion Lock & Harmonic Occupation Time (`0` Axioms).** -/
theorem odd_c_excursion_lock_and_harmonic_occupation_time
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    (∀ N k : ℕ,
      (c : ℝ) * oddCSyrPot c hstep N / oddCSyrRem c hstep N < oddCSyrPot c hstep (N + k)) ∧
    (∀ N k : ℕ, 1 ≤ k →
      (c : ℝ) * oddCSyrPot c hstep N / (oddCSyrRem c hstep N - (c : ℝ) / 3) <
        oddCSyrPot c hstep (N + k)) ∧
    (∀ N : ℕ,
      Summable (fun k : ℕ => oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k)) ∧
      ∑' k : ℕ, oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k) =
        3 * oddCSyrRem c hstep N / (c : ℝ) ∧
      (3 : ℝ) < ∑' k : ℕ, oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k) ∧
      (2 : ℝ) < ∑' k : ℕ, oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k + 1)) := by
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  obtain ⟨hR_gt, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc_odd hc3 hodd hinj hstep
  obtain ⟨hdiff, _, hharm, _⟩ :=
    odd_c_exact_harmonic_potential_and_remainder_series hc_pos hc_odd hc3 hodd hinj hstep
  obtain ⟨hbd, _, _, _⟩ :=
    odd_c_exact_relative_excess_tail_series hc_pos hc_odd hc3 hodd hinj hstep
  have hP_pos : ∀ t : ℕ, 0 < oddCSyrPot c hstep t := fun t => (hbd t).1
  have hanti : ∀ t d : ℕ,
      oddCSyrRem c hstep (t + d) / oddCSyrPot c hstep (t + d) ≤
        oddCSyrRem c hstep t / oddCSyrPot c hstep t := fun t d => by
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
        have hst : oddCSyrRem c hstep (t + d + 1) / oddCSyrPot c hstep (t + d + 1) <
            oddCSyrRem c hstep (t + d) / oddCSyrPot c hstep (t + d) := by
          have := hdiff (t + d); have : 0 < ((c : ℝ) / 3) * (1 / oddCSyrPot c hstep (t + d)) := by positivity [hP_pos (t + d)]
          linarith
        rw [show t + (d + 1) = t + d + 1 by omega]; linarith
  refine ⟨fun N k => ?_, fun N k hk => ?_, fun N => ?_⟩
  · have hRN_pos : 0 < oddCSyrRem c hstep N := by linarith [hR_gt N]
    have h1 : (c : ℝ) / oddCSyrPot c hstep (N + k) < oddCSyrRem c hstep (N + k) / oddCSyrPot c hstep (N + k) :=
      div_lt_div_of_pos_right (hR_gt (N + k)) (hP_pos (N + k))
    have h2 : (c : ℝ) / oddCSyrPot c hstep (N + k) < oddCSyrRem c hstep N / oddCSyrPot c hstep N :=
      h1.trans_le (hanti N k)
    exact (div_lt_iff₀ hRN_pos).mpr (by
      have := (div_lt_div_iff₀ (hP_pos (N + k)) (hP_pos N)).mp h2; linarith)
  · have hden_pos : 0 < oddCSyrRem c hstep N - (c : ℝ) / 3 := by linarith [hR_gt N]
    have h1 : (c : ℝ) / oddCSyrPot c hstep (N + k) < oddCSyrRem c hstep (N + k) / oddCSyrPot c hstep (N + k) :=
      div_lt_div_of_pos_right (hR_gt (N + k)) (hP_pos (N + k))
    have h2 : oddCSyrRem c hstep (N + k) / oddCSyrPot c hstep (N + k) ≤
        oddCSyrRem c hstep (N + 1) / oddCSyrPot c hstep (N + 1) := by
      simpa [show N + 1 + (k - 1) = N + k by omega] using hanti (N + 1) (k - 1)
    have h3 : oddCSyrRem c hstep (N + 1) / oddCSyrPot c hstep (N + 1) =
        (oddCSyrRem c hstep N - (c : ℝ) / 3) / oddCSyrPot c hstep N := by
      have hd := hdiff N
      have hPN := (hP_pos N).ne'
      have hPN1 := (hP_pos (N + 1)).ne'
      field_simp [hPN, hPN1] at hd ⊢; linarith
    have h4 : (c : ℝ) / oddCSyrPot c hstep (N + k) <
        (oddCSyrRem c hstep N - (c : ℝ) / 3) / oddCSyrPot c hstep N := h1.trans_le (h2.trans_eq h3)
    exact (div_lt_iff₀ hden_pos).mpr (by
      have := (div_lt_div_iff₀ (hP_pos (N + k)) (hP_pos N)).mp h4; linarith)
  · obtain ⟨hs, ht⟩ := hharm N
    have hrew : (fun k : ℕ => oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k)) =
        fun k : ℕ => oddCSyrPot c hstep N * (1 / oddCSyrPot c hstep (N + k)) :=
      funext fun _ => by ring
    have hs_occ : Summable (fun k : ℕ => oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k)) := by
      rw [hrew]; exact hs.mul_left _
    have ht_occ : ∑' k : ℕ, oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k) =
        3 * oddCSyrRem c hstep N / (c : ℝ) := by
      rw [hrew, tsum_mul_left, ht]; field_simp [(hP_pos N).ne', hc_p.ne']
    have hgt3 : (3 : ℝ) < ∑' k : ℕ, oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k) := by
      rw [ht_occ, lt_div_iff₀ hc_p]; linarith [hR_gt N]
    have htail : ∑' k : ℕ, oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k + 1) =
        ∑' k : ℕ, oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k) - 1 := by
      have hsp := hs_occ.tsum_eq_zero_add
      simp only [add_zero, div_self (hP_pos N).ne'] at hsp
      have : (fun k : ℕ => oddCSyrPot c hstep N / oddCSyrPot c hstep (N + (k + 1))) =
          fun k : ℕ => oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k + 1) :=
        funext fun k => by rw [show N + (k + 1) = N + k + 1 by omega]
      rw [this] at hsp; linarith
    exact ⟨hs_occ, ht_occ, hgt3, by linarith⟩

/-! ## 4. Drop-Band Sparsity, Exact Mod-4/Mod-8 Congruences, & Ascent-to-Drop Ratio -/

/-- **Pointwise Exact Mod-`4` & Mod-`8` Step Congruences (`0` Axioms).** -/
lemma odd_c_step_mod4_mod8_iff {c : ℕ} (hc_odd : c % 2 = 1)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (t : ℕ) :
    (oddCSyrExp hstep t = 1 ↔ (u t + c) % 4 = 0) ∧
    (2 ≤ oddCSyrExp hstep t ↔ (u t + c) % 4 = 2) ∧
    (oddCSyrExp hstep t = 2 ↔ u t % 8 = c % 8) ∧
    (3 ≤ oddCSyrExp hstep t ↔ u t % 8 = (5 * c) % 8) ∧
    (oddCSyrExp hstep t ≤ 2 ↔ u t % 8 ≠ (5 * c) % 8) := by
  have ⟨ha1, heq⟩ := oddCSyrExp_spec hstep t
  have hu_odd := (hodd t).2
  have hu1_odd := (hodd (t + 1)).2
  set a := oddCSyrExp hstep t
  have h1 : a = 1 ↔ (u t + c) % 4 = 0 := by
    constructor
    · intro h; rw [h, pow_one] at heq; omega
    · intro h; by_contra hne; have hge : 2 ≤ a := by omega
      have h4 : 4 ∣ 2 ^ a * u (t + 1) := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hge) _; omega
  have h2 : 2 ≤ a ↔ (u t + c) % 4 = 2 := by
    constructor
    · intro hge
      have h4 : 4 ∣ 2 ^ a * u (t + 1) := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hge) _; omega
    · intro h; by_contra hlt; have ha1 : a = 1 := by omega
      exact (by have := h1.mp ha1; omega : (u t + c) % 4 ≠ 2) h
  have h3 : a = 2 ↔ u t % 8 = c % 8 := by
    constructor
    · intro h; rw [h] at heq; omega
    · intro h
      have hge : 2 ≤ a := h2.mpr (by omega)
      by_contra hne; have hge3 : 3 ≤ a := by omega
      have h8 : 8 ∣ 2 ^ a * u (t + 1) := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hge3) _; omega
  have h4 : 3 ≤ a ↔ u t % 8 = (5 * c) % 8 := by
    constructor
    · intro hge
      have h8 : 8 ∣ 2 ^ a * u (t + 1) := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hge) _; omega
    · intro h
      have hge : 2 ≤ a := h2.mpr (by omega)
      have : a ≠ 2 := fun ha => by have := h3.mp ha; omega
      omega
  exact ⟨h1, h2, h3, h4, ⟨fun hle he8 => by have := h4.mpr he8; omega, fun hne => by by_contra hgt; exact hne (h4.mp (by omega))⟩⟩

/-- **Drop-Band Sparsity, `{1, 2}`-Step Density, Mod-4/8 Congruences, & Ascent-to-Drop Ratio (`0` Axioms).** -/
theorem odd_c_ballot_ray_drop_sparsity_congruences_and_ascent_ratio
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ i K : ℕ, 1 ≤ K →
        let R := Finset.range K
        let A₁ := R.filter (fun k => oddCSyrExp hstep (τ i + k) = 1)
        let A₂ := R.filter (fun k => 2 ≤ oddCSyrExp hstep (τ i + k))
        let A₁₂ := R.filter (fun k => oddCSyrExp hstep (τ i + k) ≤ 2)
        (∀ d : ℕ, 2 ≤ d →
          ((R.filter (fun k => d ≤ oddCSyrExp hstep (τ i + k))).card : ℝ) <
            ((Real.log 3 / Real.log 2 - 1) / ((d : ℝ) - 1)) * (K : ℝ)) ∧
        ((3 - Real.log 3 / Real.log 2) / 2) * (K : ℝ) < (A₁₂.card : ℝ) ∧
        (707 / 1000 : ℝ) * (K : ℝ) < (A₁₂.card : ℝ) ∧
        (415 / 1000 : ℝ) * (K : ℝ) < ((R.filter (fun k => (u (τ i + k) + c) % 4 = 0)).card : ℝ) ∧
        ((R.filter (fun k => (u (τ i + k) + c) % 4 = 2)).card : ℝ) < (585 / 1000 : ℝ) * (K : ℝ) ∧
        ((R.filter (fun k => u (τ i + k) % 8 = (5 * c) % 8)).card : ℝ) < (2925 / 10000 : ℝ) * (K : ℝ) ∧
        (707 / 1000 : ℝ) * (K : ℝ) < ((R.filter (fun k => u (τ i + k) % 8 ≠ (5 * c) % 8)).card : ℝ) ∧
        ((2 - Real.log 3 / Real.log 2) / (Real.log 3 / Real.log 2 - 1)) * (A₂.card : ℝ) < (A₁.card : ℝ) ∧
        (709 / 1000 : ℝ) * (A₂.card : ℝ) < (A₁.card : ℝ) ∧
        (1 ≤ A₂.card → (709 / 1000 : ℝ) < (A₁.card : ℝ) / (A₂.card : ℝ))) := by
  obtain ⟨τ, hτ_mono, hray⟩ := odd_c_ballot_ray_all_K_ascent_density_floor hc_odd hc3 hodd hinj hstep
  have hlog_ub := log3_div_log2_lt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_gt1 : 1 < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2, one_mul]; exact Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨τ, hτ_mono, fun i K hK => ?_⟩
  intro R A₁ A₂ A₁₂
  obtain ⟨hA2_lt, hA1_gt, hA1_415, hex_lt⟩ := hray i K hK
  have hKp : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hdrop : ∀ d : ℕ, 2 ≤ d →
      ((R.filter (fun k => d ≤ oddCSyrExp hstep (τ i + k))).card : ℝ) <
        ((Real.log 3 / Real.log 2 - 1) / ((d : ℝ) - 1)) * (K : ℝ) := fun d hd => by
    have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hnat : (d - 1) * (R.filter (fun k => d ≤ oddCSyrExp hstep (τ i + k))).card ≤
        ∑ k ∈ R, (oddCSyrExp hstep (τ i + k) - 1) := by
      calc (d - 1) * (R.filter (fun k => d ≤ oddCSyrExp hstep (τ i + k))).card
          = ∑ _k ∈ R.filter (fun k => d ≤ oddCSyrExp hstep (τ i + k)), (d - 1) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ R.filter (fun k => d ≤ oddCSyrExp hstep (τ i + k)),
              (oddCSyrExp hstep (τ i + k) - 1) :=
              Finset.sum_le_sum fun k hk => by have := (Finset.mem_filter.mp hk).2; omega
        _ ≤ ∑ k ∈ R, (oddCSyrExp hstep (τ i + k) - 1) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hr : ((d : ℝ) - 1) * ((R.filter (fun k => d ≤ oddCSyrExp hstep (τ i + k))).card : ℝ) ≤
        ∑ k ∈ R, ((oddCSyrExp hstep (τ i + k) - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
      exact_mod_cast hnat
    have hlt := lt_of_le_of_lt hr hex_lt
    rw [div_mul_eq_mul_div, lt_div_iff₀ hdm1]; linarith
  have hA3_lt := hdrop 3 (by decide)
  have hpart12 : A₁₂.card + (R.filter (fun k => 3 ≤ oddCSyrExp hstep (τ i + k))).card = K := by
    have h := Finset.card_filter_add_card_filter_not (s := R) (p := fun k => oddCSyrExp hstep (τ i + k) ≤ 2)
    have hnot : R.filter (fun k => ¬ oddCSyrExp hstep (τ i + k) ≤ 2) =
        R.filter (fun k => 3 ≤ oddCSyrExp hstep (τ i + k)) :=
      Finset.filter_congr fun k _ => by omega
    rw [hnot, Finset.card_range] at h; exact h
  have hpart12_r : (A₁₂.card : ℝ) + ((R.filter (fun k => 3 ≤ oddCSyrExp hstep (τ i + k))).card : ℝ) = (K : ℝ) := by
    exact_mod_cast hpart12
  have hA12_gt : ((3 - Real.log 3 / Real.log 2) / 2) * (K : ℝ) < (A₁₂.card : ℝ) := by
    norm_num at hA3_lt; linarith
  have hA12_707 : (707 / 1000 : ℝ) * (K : ℝ) < (A₁₂.card : ℝ) := by nlinarith
  have hm4_0 : R.filter (fun k => (u (τ i + k) + c) % 4 = 0) = A₁ :=
    Finset.filter_congr fun k _ => (odd_c_step_mod4_mod8_iff hc_odd hodd hstep (τ i + k)).1.symm
  have hm4_2 : R.filter (fun k => (u (τ i + k) + c) % 4 = 2) = A₂ :=
    Finset.filter_congr fun k _ => (odd_c_step_mod4_mod8_iff hc_odd hodd hstep (τ i + k)).2.1.symm
  have hm8_5 : R.filter (fun k => u (τ i + k) % 8 = (5 * c) % 8) =
      R.filter (fun k => 3 ≤ oddCSyrExp hstep (τ i + k)) :=
    Finset.filter_congr fun k _ => (odd_c_step_mod4_mod8_iff hc_odd hodd hstep (τ i + k)).2.2.2.1.symm
  have hm8_ne : R.filter (fun k => u (τ i + k) % 8 ≠ (5 * c) % 8) = A₁₂ :=
    Finset.filter_congr fun k _ => (odd_c_step_mod4_mod8_iff hc_odd hodd hstep (τ i + k)).2.2.2.2.symm
  have hrat_exact : ((2 - Real.log 3 / Real.log 2) / (Real.log 3 / Real.log 2 - 1)) * (A₂.card : ℝ) <
      (A₁.card : ℝ) := by
    have hden : 0 < Real.log 3 / Real.log 2 - 1 := sub_pos.mpr hlog_gt1
    have hnum_pos : 0 < 2 - Real.log 3 / Real.log 2 := by linarith
    calc ((2 - Real.log 3 / Real.log 2) / (Real.log 3 / Real.log 2 - 1)) * (A₂.card : ℝ)
        < ((2 - Real.log 3 / Real.log 2) / (Real.log 3 / Real.log 2 - 1)) *
            ((Real.log 3 / Real.log 2 - 1) * (K : ℝ)) :=
            mul_lt_mul_of_pos_left hA2_lt (div_pos hnum_pos hden)
      _ = (2 - Real.log 3 / Real.log 2) * (K : ℝ) := by
            rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hden.ne']
      _ < (A₁.card : ℝ) := hA1_gt
  have hrat_709 : (709 / 1000 : ℝ) * (A₂.card : ℝ) < (A₁.card : ℝ) := by
    have hA2_585 : (A₂.card : ℝ) < (585 / 1000 : ℝ) * (K : ℝ) := by nlinarith
    nlinarith [hA1_415, hA2_585]
  refine ⟨hdrop, hA12_gt, hA12_707, ?_, ?_, ?_, ?_, hrat_exact, hrat_709, fun hpos =>
    (lt_div_iff₀ (by exact_mod_cast hpos)).mpr hrat_709⟩
  · rwa [hm4_0]
  · rw [hm4_2]; nlinarith
  · rw [hm8_5]; norm_num at hA3_lt; nlinarith
  · rwa [hm8_ne]

/-! ## 5. Principal Declaration `#248` -/

/-- **Principal Declaration `#248` (`odd_c_harmonic_moments_excursion_and_congruence_core`):**
Bundles unconditional (`0` axioms; `collatz_conjecture_closed = false`) Wall-2 odd-`c` exact
second-order harmonic series identity, all-`m` moment ceiling (strict for `m ≥ 2`), parameter-free
participation ratio `> 3^m - 2^m` (`> 5` at `m = 2`, `> 19` at `m = 3`), future-minimum excursion
locks, normalised harmonic occupation time `> 3`, all-`d ≥ 2` drop-band sparsity, `{1, 2}`-step
density `> 707/1000 K`, exact mod-`4`/mod-`8` congruence densities, and average ascent-to-drop
ratio `> 709/1000`. -/
theorem odd_c_harmonic_moments_excursion_and_congruence_core
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    (∀ N : ℕ,
      Summable (fun k : ℕ => (6 * oddCSyrRem c hstep (N + k) - (c : ℝ)) / (oddCSyrPot c hstep (N + k)) ^ 2) ∧
      ∑' k : ℕ, (6 * oddCSyrRem c hstep (N + k) - (c : ℝ)) / (oddCSyrPot c hstep (N + k)) ^ 2 =
        9 * (oddCSyrRem c hstep N) ^ 2 / ((c : ℝ) * (oddCSyrPot c hstep N) ^ 2)) ∧
    (∀ N m : ℕ, 1 ≤ m →
      Summable (fun k : ℕ => 1 / (oddCSyrPot c hstep (N + k)) ^ m) ∧
      ∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ m ≤
        ((3 : ℝ) ^ m / ((3 : ℝ) ^ m - (2 : ℝ) ^ m)) *
          (oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) ^ m) ∧
    (∀ N m : ℕ, 2 ≤ m →
      (3 : ℝ) ^ m - (2 : ℝ) ^ m <
        (∑' k : ℕ, 1 / oddCSyrPot c hstep (N + k)) ^ m /
          (∑' k : ℕ, 1 / (oddCSyrPot c hstep (N + k)) ^ m)) ∧
    (∀ N k : ℕ,
      (c : ℝ) * oddCSyrPot c hstep N / oddCSyrRem c hstep N < oddCSyrPot c hstep (N + k)) ∧
    (∀ N k : ℕ, 1 ≤ k →
      (c : ℝ) * oddCSyrPot c hstep N / (oddCSyrRem c hstep N - (c : ℝ) / 3) <
        oddCSyrPot c hstep (N + k)) ∧
    (∀ N : ℕ,
      ∑' k : ℕ, oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k) =
        3 * oddCSyrRem c hstep N / (c : ℝ) ∧
      (3 : ℝ) < ∑' k : ℕ, oddCSyrPot c hstep N / oddCSyrPot c hstep (N + k)) ∧
    (∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ i K : ℕ, 1 ≤ K →
        let R := Finset.range K
        let A₁ := R.filter (fun k => oddCSyrExp hstep (τ i + k) = 1)
        let A₂ := R.filter (fun k => 2 ≤ oddCSyrExp hstep (τ i + k))
        let A₁₂ := R.filter (fun k => oddCSyrExp hstep (τ i + k) ≤ 2)
        (∀ d : ℕ, 2 ≤ d →
          ((R.filter (fun k => d ≤ oddCSyrExp hstep (τ i + k))).card : ℝ) <
            ((Real.log 3 / Real.log 2 - 1) / ((d : ℝ) - 1)) * (K : ℝ)) ∧
        (707 / 1000 : ℝ) * (K : ℝ) < (A₁₂.card : ℝ) ∧
        (415 / 1000 : ℝ) * (K : ℝ) < ((R.filter (fun k => (u (τ i + k) + c) % 4 = 0)).card : ℝ) ∧
        ((R.filter (fun k => (u (τ i + k) + c) % 4 = 2)).card : ℝ) < (585 / 1000 : ℝ) * (K : ℝ) ∧
        ((R.filter (fun k => u (τ i + k) % 8 = (5 * c) % 8)).card : ℝ) < (2925 / 10000 : ℝ) * (K : ℝ) ∧
        (707 / 1000 : ℝ) * (K : ℝ) < ((R.filter (fun k => u (τ i + k) % 8 ≠ (5 * c) % 8)).card : ℝ) ∧
        (709 / 1000 : ℝ) * (A₂.card : ℝ) < (A₁.card : ℝ))) := by
  obtain ⟨h2, hm, hpart, _⟩ :=
    odd_c_second_order_harmonic_and_all_m_participation_ratio hc_pos hc_odd hc3 hodd hinj hstep
  obtain ⟨hlock0, hlock1, hocc⟩ :=
    odd_c_excursion_lock_and_harmonic_occupation_time hc_pos hc_odd hc3 hodd hinj hstep
  obtain ⟨τ, hτ, hray⟩ :=
    odd_c_ballot_ray_drop_sparsity_congruences_and_ascent_ratio hc_odd hc3 hodd hinj hstep
  exact ⟨h2, hm, fun N m hm2 => (hpart N m hm2).2, hlock0, hlock1,
    fun N => ⟨(hocc N).2.1, (hocc N).2.2.1⟩,
    τ, hτ, fun i K hK => by
      obtain ⟨hd, _, h12, h40, h42, h85, h8n, _, h709, _⟩ := hray i K hK
      exact ⟨hd, h12, h40, h42, h85, h8n, h709⟩⟩

end

end PostTaoBridge.OddCHarmonicMomentsExcursionAndCongruenceCore

/- APAF Bioinformatics | OddCHarmonicMomentsExcursionAndCongruenceCore.lean | Approved | 2026-12-24 -/
