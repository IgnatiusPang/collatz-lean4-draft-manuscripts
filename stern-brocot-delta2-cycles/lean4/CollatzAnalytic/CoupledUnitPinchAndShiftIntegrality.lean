/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.Tier3AFrontierProblem
import CollatzAnalytic.CycleWordFoundations

/-!
# Campaign 9 (`Tier 3A` Side A Survivors): Coupled `{2, 3}`-Unit Pinch & Single-Shift Integrality

Formalises the four unconditional universal (`∀ S, ∀ x_min, ∀ w`) Side A theorems isolating the
surviving algebraic and Diophantine handles past Campaign 8 (`DE-0016..DE-0031`):

1. **`wordC_periodic_shift_recurrence_and_div_propagation`:**
   Subtraction-free cyclic shift recurrence (`2 * C(σ w) = C(w)` on `w 0 = false`,
   `2 * C(σ w) + 3^m = 3 * C(w) + 2^S` on `w 0 = true`) and odd-modulus divisibility propagation
   `D ∣ C(w) → ∀ t, D ∣ C(σ^t w)`.
2. **`tier3a_iff_single_wordC_divisibility_trivial`:**
   Full `Tier3A_NoNontrivialPositiveCycles` is **logically equivalent** (`↔`) to single-shift
   Böhm–Sontacchi divisibility exclusion `∀ S w, 1 ≤ S → 1 ≤ m → 3^m < 2^S → D ∣ C(w) → C(w) ∈ {D, 2*D}`.
3. **`mersenne_climb_telescoping_and_cycle_min_mod_obstructions`:**
   Exact `r`-step Mersenne telescoping identity `2^r (x_r + 1) = 3^r (x₀ + 1)`, rational product
   identity `x₀ ∏ (3 x_t + 1) = (3^r (x₀ + 1) - 2^r) ∏ x_t`, and universal cycle minimum locks
   `x_min % 4 = 3`, `x_min % 32 ≠ 3`, and `¬ (3 ∣ x_t)` on every odd cycle element.
4. **`nontrivial_cycle_lower_unit_pinch_and_convergent_linear_floor`:**
   On every primitive minimum-shifted non-trivial cycle (`x_min ≥ 3`), proves `5 ≤ S`, `3 ≤ m`,
   coupled `{2, 3}`-unit lower pinch `5 * 3^m < 9 * x_min * (2^S - 3^m)`, and convergent-slice
   linear floor `13 * S < 18 * x_min`.
-/

namespace CollatzAnalytic.CoupledUnitPinchAndShiftIntegrality

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.UniformSpreadCycleExclusion
open CollatzAnalytic.ExcursionSpreadReturnPinch
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.CycleWordFoundations

/-! ## 1. Helper Lemmas for `onesTotal`, `wordC`, `shortcutStep`, and Real Bounds -/

private lemma shortcutStep_even {k : ℕ} : shortcutStep (2 * k) = k := by
  unfold shortcutStep
  have he : (2 * k) % 2 = 0 := by omega
  simp [he]

private lemma shortcutStep_odd {k : ℕ} : shortcutStep (2 * k + 1) = 3 * k + 2 := by
  unfold shortcutStep
  have ho : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [ho, ↓reduceIte]
  omega

private lemma shortcutStep_pos_of_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ shortcutStep x := by
  unfold shortcutStep
  split_ifs <;> omega

private lemma iterShortcut_two_mul_step (x : ℕ) :
    2 * shortcutStep x = if x % 2 = 1 then 3 * x + 1 else x := by
  unfold shortcutStep
  by_cases h : x % 2 = 0
  · simp [h]; omega
  · have h1 : x % 2 = 1 := by omega
    rw [h1]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    omega

private lemma onesTotal_one_eq (w : ℕ → Bool) :
    onesTotal 1 w = if w 0 then 1 else 0 := by
  unfold onesTotal
  rw [Finset.range_one, Finset.filter_singleton]
  cases w 0 <;> simp

private lemma wordC_one_eq (w : ℕ → Bool) :
    wordC 1 w = if w 0 then 1 else 0 := by
  unfold wordC
  rw [Finset.sum_range_one]
  have h0 : onesAfter 1 w 0 = 0 := by
    unfold onesAfter
    have h_emp : Finset.Ioo 0 1 = ∅ := by
      ext i
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    simp [h_emp]
  cases w 0 <;> simp [h0]

private lemma wordC_pos_of_onesTotal_pos {S : ℕ} {w : ℕ → Bool} (h : 1 ≤ onesTotal S w) :
    0 < wordC S w := by
  have hne : ((Finset.range S).filter (fun i => w i = true)).Nonempty :=
    Finset.card_pos.mp h
  obtain ⟨k, hk⟩ := hne
  rw [Finset.mem_filter, Finset.mem_range] at hk
  have hterm : 0 < if w k then 3 ^ onesAfter S w k * 2 ^ k else 0 := by
    rw [hk.2]
    simp only [↓reduceIte]
    exact Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
  have hle : (if w k then 3 ^ onesAfter S w k * 2 ^ k else 0) ≤ wordC S w := by
    unfold wordC
    exact Finset.single_le_sum
      (f := fun i => if w i then 3 ^ onesAfter S w i * 2 ^ i else 0)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hk.1)
  exact lt_of_lt_of_le hterm hle

private lemma prod_branch_three_eq_pow (n : ℕ) (b : ℕ → Bool) :
    (∏ j ∈ Finset.range n, if b j then (3 : ℕ) else 1) = 3 ^ onesTotal n b := by
  induction n with
  | zero => simp [onesTotal]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, onesTotal_succ]
    cases hk : b k
    · simp
    · simp [pow_succ, mul_comm]

private lemma prod_lt_prod_at_nat {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ)
    (hf_pos : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (hj : ∃ j ∈ s, f j < g j) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  obtain ⟨j, hj_mem, hj_lt⟩ := hj
  rw [← Finset.mul_prod_erase s f hj_mem, ← Finset.mul_prod_erase s g hj_mem]
  have h_erase_le : ∏ i ∈ s.erase j, f i ≤ ∏ i ∈ s.erase j, g i :=
    Finset.prod_le_prod fun i hi => hle i (Finset.mem_of_mem_erase hi)
  have hf_erase_pos : 0 < ∏ i ∈ s.erase j, f i :=
    Finset.prod_pos fun i hi => hf_pos i (Finset.mem_of_mem_erase hi)
  exact Nat.mul_lt_mul_of_lt_of_le' hj_lt h_erase_le hf_erase_pos

private lemma three_not_dvd_shortcutStep_of_not_dvd {z : ℕ} (hz : ¬ (3 ∣ z)) :
    ¬ (3 ∣ shortcutStep z) := by
  have h2 : 2 * shortcutStep z = if z % 2 = 1 then 3 * z + 1 else z :=
    iterShortcut_two_mul_step z
  intro hdvd
  have hmul : 3 ∣ 2 * shortcutStep z := dvd_mul_of_dvd_right hdvd 2
  rw [h2] at hmul
  split_ifs at hmul
  · omega
  · exact hz hmul

private lemma three_not_dvd_iterShortcut_of_step_zero_dvd {x₀ : ℕ}
    (hx_odd : x₀ % 2 = 1) (hdvd : 3 ∣ x₀) :
    ∀ k : ℕ, 1 ≤ k → ¬ (3 ∣ iterShortcut k x₀) := by
  have h1 : ¬ (3 ∣ shortcutStep x₀) := by
    have h2 : 2 * shortcutStep x₀ = 3 * x₀ + 1 := by
      rw [iterShortcut_two_mul_step]
      simp only [hx_odd, ↓reduceIte]
    intro hc
    have : 3 ∣ 2 * shortcutStep x₀ := dvd_mul_of_dvd_right hc 2
    rw [h2] at this
    omega
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simpa [iterShortcut] using h1
  | succ m ih =>
    have hsucc : iterShortcut (m + 1 + 1) x₀ = shortcutStep (iterShortcut (m + 1) x₀) :=
      iterShortcut_succ_right (m + 1) x₀
    rw [hsucc]
    exact three_not_dvd_shortcutStep_of_not_dvd (ih (by omega))

private lemma convergent_linear_floor_of_lower_pinch
    (S m x_min : ℕ) (hS5 : 5 ≤ S) (h3m_lt : 3 ^ m < 2 ^ S)
    (hpinch : 5 * 3 ^ m < 9 * x_min * (2 ^ S - 3 ^ m))
    (hconv : Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) < 1 / (2 * (S : ℝ) ^ 2)) :
    13 * S < 18 * x_min := by
  have hx_pos : 1 ≤ x_min := by
    by_contra h0
    have hx0 : x_min = 0 := by omega
    rw [hx0, mul_zero, zero_mul] at hpinch
    exact absurd hpinch (Nat.not_lt_zero _)
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_lt : Real.log 3 < 4 / 3 := by
    have h43_lt : (4 / 3 : ℝ) < Real.exp (1 / 3) := by
      have h1 := Real.add_one_lt_exp (show (1 / 3 : ℝ) ≠ 0 by norm_num)
      linarith
    have h3_lt_exp : (3 : ℝ) < Real.exp (4 / 3) := by
      calc (3 : ℝ) < (4 / 3 : ℝ) ^ 4 := by norm_num
        _ < (Real.exp (1 / 3)) ^ 4 := by gcongr
        _ = Real.exp (4 / 3) := by
          rw [← Real.exp_nat_mul]
          norm_num
    calc Real.log 3 < Real.log (Real.exp (4 / 3)) := Real.log_lt_log (by norm_num) h3_lt_exp
      _ = 4 / 3 := Real.log_exp (4 / 3)
  set u : ℝ := (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
  have hS_pos_R : (0 : ℝ) < (S : ℝ) := by positivity
  have hu_lt : u < 2 / (3 * (S : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_right hconv (mul_pos hS_pos_R hlog3_pos)
    have hdiv_eq :
        (Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ)) * ((S : ℝ) * Real.log 3) = u := by
      field_simp [hlog3_pos.ne', hS_pos_R.ne']
      dsimp [u]
      ring
    have hrhs_eq :
        (1 / (2 * (S : ℝ) ^ 2)) * ((S : ℝ) * Real.log 3) = Real.log 3 / (2 * (S : ℝ)) := by
      field_simp [hS_pos_R.ne']
    rw [hdiv_eq, hrhs_eq] at hmul
    have hlt_43 : Real.log 3 / (2 * (S : ℝ)) < (4 / 3) / (2 * (S : ℝ)) :=
      div_lt_div_of_pos_right hlog3_lt (by positivity)
    have hu_def : Real.log 2 * (S : ℝ) - Real.log 3 * (m : ℝ) = u := by dsimp [u]; ring
    have hrhs2 : (4 / 3) / (2 * (S : ℝ)) = 2 / (3 * (S : ℝ)) := by ring
    linarith
  have hS5_R : (5 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS5
  have hu_lt_215 : u < 2 / 15 := by
    have hle : 2 / (3 * (S : ℝ)) ≤ 2 / 15 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hexp_neg_u : Real.exp (-u) = (3 : ℝ) ^ m / (2 : ℝ) ^ S := by
    have hneg : -u = (m : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by dsimp [u]; ring
    rw [hneg, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have h1_sub_u : 1 - u ≤ (3 : ℝ) ^ m / (2 : ℝ) ^ S := by
    rw [← hexp_neg_u]
    exact Real.one_sub_le_exp_neg u
  have h2S_gt0 : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h3m_gt0 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hdiff_over_3m : ((2 : ℝ) ^ S - (3 : ℝ) ^ m) / (3 : ℝ) ^ m < 10 / (13 * (S : ℝ)) := by
    have h1u_pos : (13 : ℝ) / 15 < 1 - u := by linarith
    have h1u_gt0 : (0 : ℝ) < 1 - u := by linarith
    have hstep1 : ((2 : ℝ) ^ S - (3 : ℝ) ^ m) / (3 : ℝ) ^ m ≤ u / (1 - u) := by
      have hinv : (2 : ℝ) ^ S / (3 : ℝ) ^ m ≤ 1 / (1 - u) := by
        rw [div_le_div_iff₀ h3m_gt0 h1u_gt0, one_mul]
        have := mul_le_mul_of_nonneg_left h1_sub_u h2S_gt0.le
        rw [mul_div_cancel₀ _ h2S_gt0.ne'] at this
        linarith
      calc ((2 : ℝ) ^ S - (3 : ℝ) ^ m) / (3 : ℝ) ^ m
          = (2 : ℝ) ^ S / (3 : ℝ) ^ m - 1 := by field_simp [h3m_gt0.ne']
        _ ≤ 1 / (1 - u) - 1 := by linarith
        _ = u / (1 - u) := by field_simp [h1u_gt0.ne']; ring
    have hstep2 : u / (1 - u) < (2 / (3 * (S : ℝ))) / (13 / 15) := by
      have h1 : u / (1 - u) < (2 / (3 * (S : ℝ))) / (1 - u) :=
        div_lt_div_of_pos_right hu_lt h1u_gt0
      have h2 : (2 / (3 * (S : ℝ))) / (1 - u) ≤ (2 / (3 * (S : ℝ))) / (13 / 15) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h1u_pos.le
      linarith
    have heq10 : (2 / (3 * (S : ℝ))) / (13 / 15) = 10 / (13 * (S : ℝ)) := by
      field_simp [hS_pos_R.ne']; norm_num
    linarith
  have hpinch_nat : 5 * 3 ^ m + 9 * x_min * 3 ^ m < 9 * x_min * 2 ^ S := by
    zify [h3m_lt.le] at hpinch ⊢
    linarith
  have hpinch_R : 5 * (3 : ℝ) ^ m + 9 * (x_min : ℝ) * (3 : ℝ) ^ m < 9 * (x_min : ℝ) * (2 : ℝ) ^ S := by
    exact_mod_cast hpinch_nat
  have hx_pos_R : (0 : ℝ) < (x_min : ℝ) := by positivity
  have h59 : 5 / (9 * (x_min : ℝ)) < ((2 : ℝ) ^ S - (3 : ℝ) ^ m) / (3 : ℝ) ^ m := by
    rw [div_lt_div_iff₀ (by positivity) h3m_gt0]
    linarith
  have hcomb : 5 / (9 * (x_min : ℝ)) < 10 / (13 * (S : ℝ)) := lt_trans h59 hdiff_over_3m
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hcomb
  have hreal_final : (13 * (S : ℝ)) < 18 * (x_min : ℝ) := by linarith
  exact_mod_cast hreal_final

/-! ## 2. Principal Declaration 1: Subtraction-Free `wordC` Shift Recurrence & Propagation -/

/-- **Principal Declaration 1 (`wordC_periodic_shift_recurrence_and_div_propagation`):**
For any `S`-periodic binary parity word `w` (`1 ≤ S`, `∀ k, w (k + S) = w k`), shifting by one step
preserves `onesTotal`, obeys the subtraction-free recurrence for `wordC`, and propagates
`D ∣ wordC S w` forward across every cyclic shift `t`. -/
theorem wordC_periodic_shift_recurrence_and_div_propagation
    (S : ℕ) (hS : 1 ≤ S) (w : ℕ → Bool) (hper : ∀ k : ℕ, w (k + S) = w k) :
    let w' := fun k => w (k + 1)
    onesTotal S w' = onesTotal S w ∧
      (w 0 = false → 2 * wordC S w' = wordC S w) ∧
      (w 0 = true → 2 * wordC S w' + 3 ^ onesTotal S w = 3 * wordC S w + 2 ^ S) ∧
      (3 ^ onesTotal S w < 2 ^ S → (2 ^ S - 3 ^ onesTotal S w) ∣ wordC S w →
        ∀ t : ℕ, (2 ^ S - 3 ^ onesTotal S w) ∣ wordC S (fun k => w (k + t))) := by
  intro w'
  have hwS : w S = w 0 := by simpa [zero_add] using hper 0
  have hones_app := onesTotal_append 1 S w
  have hones_succ := onesTotal_succ S w
  rw [Nat.add_comm 1 S, hones_succ, onesTotal_one_eq, hwS] at hones_app
  have hones_eq : onesTotal S w' = onesTotal S w := by
    change onesTotal S (fun k => w (k + 1)) = onesTotal S w
    omega
  have hwc_app := wordC_append 1 S w
  have hwc_succ := wordC_succ S w
  rw [Nat.add_comm 1 S, hwc_succ, wordC_one_eq, hwS] at hwc_app
  have hwc_eq :
      (if w 0 = true then 3 * wordC S w + 2 ^ S else wordC S w) =
        3 ^ onesTotal S w * (if w 0 = true then 1 else 0) + 2 ^ 1 * wordC S w' := by
    change (if w 0 = true then 3 * wordC S w + 2 ^ S else wordC S w) =
        3 ^ onesTotal S w' * (if w 0 = true then 1 else 0) + 2 ^ 1 * wordC S w' at hwc_app
    rwa [hones_eq] at hwc_app
  have hrec0 : w 0 = false → 2 * wordC S w' = wordC S w := by
    intro hw0
    simp only [hw0, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, pow_one] at hwc_eq
    exact hwc_eq.symm
  have hrec1 : w 0 = true → 2 * wordC S w' + 3 ^ onesTotal S w = 3 * wordC S w + 2 ^ S := by
    intro hw0
    simp only [hw0, ↓reduceIte, mul_one, pow_one] at hwc_eq
    omega
  refine ⟨hones_eq, hrec0, hrec1, ?_⟩
  intro hlt hdvd t
  set D := 2 ^ S - 3 ^ onesTotal S w
  have hD_odd : D % 2 = 1 := two_pow_sub_three_pow_odd hS hlt
  have hcop : Nat.Coprime D 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
  have h_all : ∀ k : ℕ,
      onesTotal S (fun i => w (i + k)) = onesTotal S w ∧
      D ∣ wordC S (fun i => w (i + k)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨rfl, hdvd⟩
    | succ k ih =>
      let wk := fun i => w (i + k)
      have hper_k : ∀ i : ℕ, wk (i + S) = wk i := by
        intro i
        change w (i + S + k) = w (i + k)
        rw [show i + S + k = (i + k) + S by ring]
        exact hper (i + k)
      have hwk_shift : (fun i => w (i + (k + 1))) = (fun i => wk (i + 1)) := by
        funext i
        change w (i + (k + 1)) = w ((i + 1) + k)
        ring_nf
      have h_app_k := onesTotal_append 1 S wk
      have h_succ_k := onesTotal_succ S wk
      have hwkS : wk S = wk 0 := by simpa [zero_add] using hper_k 0
      rw [Nat.add_comm 1 S, h_succ_k, onesTotal_one_eq, hwkS] at h_app_k
      have hones_k1 : onesTotal S (fun i => wk (i + 1)) = onesTotal S wk := by omega
      have hwc_k := wordC_append 1 S wk
      have hwc_sk := wordC_succ S wk
      rw [Nat.add_comm 1 S, hwc_sk, wordC_one_eq, hwkS] at hwc_k
      rw [hones_k1, ih.1] at hwc_k
      have hdvd_k1 : D ∣ wordC S (fun i => wk (i + 1)) := by
        cases hwk0 : wk 0
        · simp only [hwk0, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, pow_one] at hwc_k
          have hmul : D ∣ 2 * wordC S (fun i => wk (i + 1)) := by
            rw [← hwc_k]
            exact ih.2
          exact hcop.dvd_of_dvd_mul_left hmul
        · simp only [hwk0, ↓reduceIte, mul_one, pow_one] at hwc_k
          have h2eq : 2 * wordC S (fun i => wk (i + 1)) = 3 * wordC S wk + D := by
            dsimp only [D] at *
            omega
          have hmul : D ∣ 2 * wordC S (fun i => wk (i + 1)) := by
            rw [h2eq]
            exact dvd_add (dvd_mul_of_dvd_right ih.2 3) (dvd_refl D)
          exact hcop.dvd_of_dvd_mul_left hmul
      rw [hwk_shift]
      exact ⟨hones_k1.trans ih.1, hdvd_k1⟩
  exact (h_all t).2

/-! ## 3. Principal Declaration 2: Single-Divisibility Böhm–Sontacchi Equivalence -/

/-- **Principal Declaration 2 (`tier3a_iff_single_wordC_divisibility_trivial`):**
Full `Tier3A_NoNontrivialPositiveCycles` holds **if and only if** single-shift divisibility
`(2^S - 3^m) ∣ wordC S w` on balanced subcritical binary words (`1 ≤ m`, `3^m < 2^S`) has only
the trivial trivial-cycle witnesses `wordC S w ∈ {2^S - 3^m, 2 * (2^S - 3^m)}`. -/
theorem tier3a_iff_single_wordC_divisibility_trivial :
    Tier3A_NoNontrivialPositiveCycles ↔
      ∀ (S : ℕ) (w : ℕ → Bool),
        1 ≤ S →
        1 ≤ onesTotal S w →
        3 ^ onesTotal S w < 2 ^ S →
        (2 ^ S - 3 ^ onesTotal S w) ∣ wordC S w →
        wordC S w = 2 ^ S - 3 ^ onesTotal S w ∨
          wordC S w = 2 * (2 ^ S - 3 ^ onesTotal S w) := by
  constructor
  · intro hT3A S w hS hm h3m hdvd
    let wp : ℕ → Bool := fun k => w (k % S)
    have hcongr_lt : ∀ k < S, wp k = w k := fun k hk => by
      dsimp only [wp]
      rw [Nat.mod_eq_of_lt hk]
    have hones_wp : onesTotal S wp = onesTotal S w := onesTotal_congr hcongr_lt
    have hwc_wp : wordC S wp = wordC S w := wordC_congr hcongr_lt
    have hper_wp : ∀ k : ℕ, wp (k + S) = wp k := fun k => by
      dsimp only [wp]
      rw [Nat.add_mod_right]
    rw [← hones_wp] at hm h3m hdvd
    rw [← hwc_wp] at hdvd
    rw [← hwc_wp, ← hones_wp]
    set D := 2 ^ S - 3 ^ onesTotal S wp
    have hD_pos : 1 ≤ D := by omega
    have hprop :=
      (wordC_periodic_shift_recurrence_and_div_propagation S hS wp hper_wp).2.2.2 h3m hdvd
    have h_step_rec : ∀ t : ℕ,
        let wt := fun k => wp (k + t)
        onesTotal S wt = onesTotal S wp ∧
        (wt 0 = false → 2 * wordC S (fun k => wp (k + (t + 1))) = wordC S wt) ∧
        (wt 0 = true →
          2 * wordC S (fun k => wp (k + (t + 1))) + 3 ^ onesTotal S wp = 3 * wordC S wt + 2 ^ S) := by
      intro t
      induction t with
      | zero =>
        have hr := wordC_periodic_shift_recurrence_and_div_propagation S hS wp hper_wp
        refine ⟨rfl, hr.2.1, hr.2.2.1⟩
      | succ k ih =>
        let wk := fun i => wp (i + k)
        let wk1 := fun i => wp (i + (k + 1))
        have hper_k : ∀ i : ℕ, wk (i + S) = wk i := by
          intro i
          change wp (i + S + k) = wp (i + k)
          rw [show i + S + k = (i + k) + S by ring]
          exact hper_wp (i + k)
        have hshift_eq : (fun i => wp (i + (k + 1 + 1))) = (fun i => wk1 (i + 1)) := by
          funext i; change wp (i + (k + 1 + 1)) = wp (i + 1 + (k + 1)); ring_nf
        have hwk1_eq : wk1 = fun i => wk (i + 1) := by
          funext i; change wp (i + (k + 1)) = wp (i + 1 + k); ring_nf
        have hrk := wordC_periodic_shift_recurrence_and_div_propagation S hS wk1 (by
          intro i
          change wp (i + S + (k + 1)) = wp (i + (k + 1))
          rw [show i + S + (k + 1) = (i + (k + 1)) + S by ring]
          exact hper_wp (i + (k + 1)))
        have hones_k1 : onesTotal S wk1 = onesTotal S wp := by
          rw [hwk1_eq]
          exact (wordC_periodic_shift_recurrence_and_div_propagation S hS wk hper_k).1.trans ih.1
        refine ⟨hones_k1, ?_, ?_⟩
        · intro h0
          rw [hshift_eq]
          exact hrk.2.1 h0
        · intro h0
          rw [hshift_eq, ← hones_k1]
          exact hrk.2.2.1 h0
    let x : ℕ → ℕ := fun t => wordC S (fun k => wp (k + t)) / D
    have hx_mul : ∀ t : ℕ, D * x t = wordC S (fun k => wp (k + t)) :=
      fun t => Nat.mul_div_cancel' (hprop t)
    have hx_pos : ∀ t : ℕ, 1 ≤ x t := by
      intro t
      have hm_t : 1 ≤ onesTotal S (fun k => wp (k + t)) := by
        rw [(h_step_rec t).1]; exact hm
      have hwc_pos := wordC_pos_of_onesTotal_pos hm_t
      have := hx_mul t
      by_contra h0
      have hxz : x t = 0 := by omega
      rw [hxz, mul_zero] at this
      omega
    have hx_step : ∀ t : ℕ, shortcutStep (x t) = x (t + 1) := by
      intro t
      obtain ⟨_, h0, h1⟩ := h_step_rec t
      have hm1 := hx_mul t
      have hm2 := hx_mul (t + 1)
      cases hwt0 : wp (0 + t)
      · have heq := h0 hwt0
        have hmul_eq : D * (2 * x (t + 1)) = D * x t := by
          calc D * (2 * x (t + 1)) = 2 * (D * x (t + 1)) := by ring
            _ = 2 * wordC S (fun k => wp (k + (t + 1))) := by rw [hm2]
            _ = wordC S (fun k => wp (k + t)) := heq
            _ = D * x t := hm1.symm
        have h2x : 2 * x (t + 1) = x t := Nat.eq_of_mul_eq_mul_left hD_pos hmul_eq
        unfold shortcutStep
        have heven : x t % 2 = 0 := by omega
        simp [heven]; omega
      · have heq := h1 hwt0
        have hmul_eq : D * (2 * x (t + 1)) = D * (3 * x t + 1) := by
          calc D * (2 * x (t + 1)) = 2 * (D * x (t + 1)) := by ring
            _ = 2 * wordC S (fun k => wp (k + (t + 1))) := by rw [hm2]
            _ = 3 * wordC S (fun k => wp (k + t)) + D := by dsimp only [D] at *; omega
            _ = 3 * (D * x t) + D := by rw [hm1]
            _ = D * (3 * x t + 1) := by ring
        have h2x : 2 * x (t + 1) = 3 * x t + 1 := Nat.eq_of_mul_eq_mul_left hD_pos hmul_eq
        unfold shortcutStep
        have hodd : x t % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte]
        omega
    have hx_iter : ∀ t : ℕ, iterShortcut t (x 0) = x t := by
      intro t
      induction t with
      | zero => rfl
      | succ k ih => rw [iterShortcut_succ_right, ih, hx_step k]
    have hxS : x S = x 0 := by
      dsimp only [x]
      have hfn : (fun k => wp (k + S)) = (fun k => wp (k + 0)) := by
        funext k; simpa using hper_wp k
      rw [hfn]
    have hcyc : iterShortcut S (x 0) = x 0 := (hx_iter S).trans hxS
    have htriv := hT3A S (x 0) hS (hx_pos 0) hcyc
    have hx0_mul : D * x 0 = wordC S wp := by simpa using hx_mul 0
    rcases htriv with hx1 | hx2
    · left; rw [← hx0_mul, hx1, mul_one]
    · right; rw [← hx0_mul, hx2, mul_comm]
  · intro hdiv S x₀ hS hx hcyc
    let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
    have hstep : ∀ k < S, IsCollatzStep (w k) (iterShortcut k x₀) (iterShortcut (k + 1) x₀) := by
      intro k _
      have heq := iterShortcut_two_mul_step (iterShortcut k x₀)
      rw [← iterShortcut_succ_right] at heq
      unfold IsCollatzStep w
      by_cases ho : iterShortcut k x₀ % 2 = 1
      · simp only [ho, beq_self_eq_true, ↓reduceIte] at heq ⊢
        refine ⟨⟨iterShortcut k x₀ / 2, by omega⟩, heq⟩
      · have he : iterShortcut k x₀ % 2 = 0 := by omega
        simp only [he, show ((0 : ℕ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at heq ⊢
        refine ⟨⟨iterShortcut k x₀ / 2, by omega⟩, heq⟩
    have hblock := collatz_block_eq_wordC S w (fun k => iterShortcut k x₀) hstep
    rw [hcyc] at hblock
    change 2 ^ S * x₀ = 3 ^ onesTotal S w * x₀ + wordC S w at hblock
    have hm_pos : 1 ≤ onesTotal S w := by
      by_contra h0
      have hm0 : onesTotal S w = 0 := by omega
      have hwc0 : wordC S w = 0 := by
        unfold wordC
        apply Finset.sum_eq_zero
        intro k hk
        have : w k = false := by
          by_contra hwt
          have hw1 : w k = true := by cases hwk : w k <;> simp_all
          have hge1 : 1 ≤ onesTotal S w := by
            unfold onesTotal
            exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hw1⟩⟩
          omega
        simp [this]
      rw [hm0, hwc0, pow_zero, one_mul, add_zero] at hblock
      have h2S : 2 ≤ 2 ^ S := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hS
        simpa using this
      nlinarith
    have hwc_pos : 0 < wordC S w := wordC_pos_of_onesTotal_pos hm_pos
    have h3m_lt : 3 ^ onesTotal S w < 2 ^ S := by
      have hmul : 3 ^ onesTotal S w * x₀ < 2 ^ S * x₀ := by omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hDx : (2 ^ S - 3 ^ onesTotal S w) * x₀ = wordC S w := by
      rw [Nat.sub_mul]; omega
    set D := 2 ^ S - 3 ^ onesTotal S w
    have hD_pos : 1 ≤ D := by omega
    have hdvd : D ∣ wordC S w := ⟨x₀, hDx.symm⟩
    rcases hdiv S w hS hm_pos h3m_lt hdvd with h1 | h2
    · left
      have hmul : D * x₀ = D * 1 := by rw [hDx, h1, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hD_pos hmul
    · right
      have hmul : D * x₀ = D * 2 := by rw [hDx, h2, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hD_pos hmul

/-! ## 4. Principal Declaration 3: Mersenne Climb Telescoping & Cycle Minimum Modular Locks -/

/-- **Principal Declaration 3 (`mersenne_climb_telescoping_and_cycle_min_mod_obstructions`):**
Exact `r`-step Mersenne glide telescoping identities `2^r (x_r + 1) = 3^r (x₀ + 1)` and
`x₀ ∏ (3 x_t + 1) = (3^r (x₀ + 1) - 2^r) ∏ x_t`, together with the universal cycle-minimum locks
`x_min % 4 = 3`, `x_min % 32 ≠ 3`, and `¬ (3 ∣ iterShortcut t x_min)` on every odd cycle state. -/
theorem mersenne_climb_telescoping_and_cycle_min_mod_obstructions :
    (∀ (r x₀ : ℕ),
      (∀ t < r, iterShortcut t x₀ % 2 = 1) →
        2 ^ r * (iterShortcut r x₀ + 1) = 3 ^ r * (x₀ + 1) ∧
        x₀ * (∏ t ∈ Finset.range r, (3 * iterShortcut t x₀ + 1)) =
          (3 ^ r * (x₀ + 1) - 2 ^ r) * (∏ t ∈ Finset.range r, iterShortcut t x₀)) ∧
    (∀ (S x_min : ℕ),
      1 ≤ S →
      3 ≤ x_min →
      Odd x_min →
      iterShortcut S x_min = x_min →
      (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        x_min % 4 = 3 ∧
        x_min % 32 ≠ 3 ∧
        ∀ t : ℕ, iterShortcut t x_min % 2 = 1 → ¬ (3 ∣ iterShortcut t x_min)) := by
  have h_mersenne :
      ∀ (r x₀ : ℕ),
        (∀ t < r, iterShortcut t x₀ % 2 = 1) →
          2 ^ r * (iterShortcut r x₀ + 1) = 3 ^ r * (x₀ + 1) := by
    intro r x₀ hodd
    induction r with
    | zero => simp [iterShortcut]
    | succ k ih =>
      have hk := ih (fun t ht => hodd t (Nat.lt_succ_of_lt ht))
      have hodd_k : iterShortcut k x₀ % 2 = 1 := hodd k (Nat.lt_succ_self k)
      have h2eq : 2 * iterShortcut (k + 1) x₀ = 3 * iterShortcut k x₀ + 1 := by
        rw [iterShortcut_succ_right, iterShortcut_two_mul_step]
        simp only [hodd_k, ↓reduceIte]
      calc 2 ^ (k + 1) * (iterShortcut (k + 1) x₀ + 1)
          = 2 ^ k * (2 * iterShortcut (k + 1) x₀ + 2) := by rw [pow_succ]; ring
        _ = 2 ^ k * (3 * (iterShortcut k x₀ + 1)) := by rw [h2eq]; ring
        _ = 3 * (2 ^ k * (iterShortcut k x₀ + 1)) := by ring
        _ = 3 * (3 ^ k * (x₀ + 1)) := by rw [hk]
        _ = 3 ^ (k + 1) * (x₀ + 1) := by rw [pow_succ]; ring
  constructor
  · intro r x₀ hodd
    have hpow := h_mersenne r x₀ hodd
    refine ⟨hpow, ?_⟩
    have hprod_step :
        (∏ t ∈ Finset.range r, (3 * iterShortcut t x₀ + 1)) =
          2 ^ r * (∏ t ∈ Finset.range r, iterShortcut (t + 1) x₀) := by
      have hcongr :
          (∏ t ∈ Finset.range r, (3 * iterShortcut t x₀ + 1)) =
            ∏ t ∈ Finset.range r, (2 * iterShortcut (t + 1) x₀) := by
        refine Finset.prod_congr rfl fun t ht => ?_
        have hodd_t := hodd t (Finset.mem_range.mp ht)
        rw [iterShortcut_succ_right, iterShortcut_two_mul_step]
        simp only [hodd_t, ↓reduceIte]
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hshift_prod :
        x₀ * (∏ t ∈ Finset.range r, iterShortcut (t + 1) x₀) =
          (∏ t ∈ Finset.range r, iterShortcut t x₀) * iterShortcut r x₀ := by
      have hL := Finset.prod_range_succ' (fun t => iterShortcut t x₀) r
      have hR := Finset.prod_range_succ (fun t => iterShortcut t x₀) r
      simpa [iterShortcut, mul_comm] using hL.symm.trans hR
    have hsub : 3 ^ r * (x₀ + 1) - 2 ^ r = 2 ^ r * iterShortcut r x₀ := by
      rw [← hpow, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    calc x₀ * (∏ t ∈ Finset.range r, (3 * iterShortcut t x₀ + 1))
        = x₀ * (2 ^ r * (∏ t ∈ Finset.range r, iterShortcut (t + 1) x₀)) := by rw [hprod_step]
      _ = 2 ^ r * (x₀ * (∏ t ∈ Finset.range r, iterShortcut (t + 1) x₀)) := by ring
      _ = 2 ^ r * ((∏ t ∈ Finset.range r, iterShortcut t x₀) * iterShortcut r x₀) := by
            rw [hshift_prod]
      _ = (2 ^ r * iterShortcut r x₀) * (∏ t ∈ Finset.range r, iterShortcut t x₀) := by ring
      _ = (3 ^ r * (x₀ + 1) - 2 ^ r) * (∏ t ∈ Finset.range r, iterShortcut t x₀) := by
            rw [hsub]
  · intro S x_min hS hx3 hx_odd hcyc hmin
    have hmod4 : x_min % 4 = 3 := by
      rcases Nat.odd_iff.mp hx_odd with hx_mod2
      by_contra hne
      have hmod1 : x_min % 4 = 1 := by omega
      set q := x_min / 4
      have hq : x_min = 4 * q + 1 := by omega
      have hx1 : iterShortcut 1 x_min = 6 * q + 2 := by
        show shortcutStep x_min = 6 * q + 2
        rw [hq, show 4 * q + 1 = 2 * (2 * q) + 1 by ring, shortcutStep_odd]
        ring
      have hx2 : iterShortcut 2 x_min = 3 * q + 1 := by
        rw [iterShortcut_succ_right, hx1, show 6 * q + 2 = 2 * (3 * q + 1) by ring,
          shortcutStep_even]
      have h2 := hmin 2
      omega
    have hmod32 : x_min % 32 ≠ 3 := by
      intro h3
      set q := x_min / 32
      have hq : x_min = 32 * q + 3 := by omega
      have hx1 : iterShortcut 1 x_min = 48 * q + 5 := by
        show shortcutStep x_min = 48 * q + 5
        rw [hq, show 32 * q + 3 = 2 * (16 * q + 1) + 1 by ring, shortcutStep_odd]
        ring
      have hx2 : iterShortcut 2 x_min = 72 * q + 8 := by
        rw [iterShortcut_succ_right, hx1, show 48 * q + 5 = 2 * (24 * q + 2) + 1 by ring,
          shortcutStep_odd]
        ring
      have hx3_step : iterShortcut 3 x_min = 36 * q + 4 := by
        rw [iterShortcut_succ_right, hx2, show 72 * q + 8 = 2 * (36 * q + 4) by ring,
          shortcutStep_even]
      have hx4 : iterShortcut 4 x_min = 18 * q + 2 := by
        rw [iterShortcut_succ_right, hx3_step, show 36 * q + 4 = 2 * (18 * q + 2) by ring,
          shortcutStep_even]
      have h4 := hmin 4
      omega
    have hnot3 : ∀ t : ℕ, iterShortcut t x_min % 2 = 1 → ¬ (3 ∣ iterShortcut t x_min) := by
      intro t hodd_t hdvd_t
      have hfwd := three_not_dvd_iterShortcut_of_step_zero_dvd hodd_t hdvd_t S hS
      have hper_t : iterShortcut (S + t) x_min = iterShortcut t x_min := by
        rw [iterShortcut_add, hcyc]
      rw [← iterShortcut_add, Nat.add_comm t S, hper_t] at hfwd
      exact hfwd hdvd_t
    exact ⟨hmod4, hmod32, hnot3⟩

/-! ## 5. Principal Declaration 4: Coupled `{2, 3}`-Unit Lower Pinch & Convergent Linear Floor -/

/-- **Principal Declaration 4 (`nontrivial_cycle_lower_unit_pinch_and_convergent_linear_floor`):**
On any minimum-shifted non-trivial positive shortcut cycle `(S, x_min)` (`x_min ≥ 3`, odd), the
period satisfies `5 ≤ S`, odd count satisfies `3 ≤ m`, the coupled `(x_min, x_1)` product enforces
the sharper lower pinch `5 * 3^m < 9 * x_min * (2^S - 3^m)`, and on every quadratic convergent
slice (`log 2 / log 3 - m / S < 1 / (2 S^2)`), this forces the linear floor `13 * S < 18 * x_min`. -/
private lemma lower_pinch_of_m_eq
    (S m x_min : ℕ) (hS : 1 ≤ S) (hx3 : 3 ≤ x_min) (hx_odd : Odd x_min)
    (hcyc : iterShortcut S x_min = x_min)
    (hmin : ∀ t : ℕ, x_min ≤ iterShortcut t x_min)
    (hm_eq : onesTotal S (fun k => (iterShortcut k x_min % 2 == 1)) = m) :
    5 ≤ S ∧
      3 ≤ m ∧
      5 * 3 ^ m < 9 * x_min * (2 ^ S - 3 ^ m) ∧
      (Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) < 1 / (2 * (S : ℝ) ^ 2) →
        13 * S < 18 * x_min) := by
  have hlocks := (mersenne_climb_telescoping_and_cycle_min_mod_obstructions).2
    S x_min hS hx3 hx_odd hcyc hmin
  have hmod4 : x_min % 4 = 3 := hlocks.1
  set q := x_min / 4
  have hq : x_min = 4 * q + 3 := by omega
  have hx1 : iterShortcut 1 x_min = 6 * q + 5 := by
    show shortcutStep x_min = 6 * q + 5
    rw [hq, show 4 * q + 3 = 2 * (2 * q + 1) + 1 by ring, shortcutStep_odd]
    ring
  have hx2 : iterShortcut 2 x_min = 9 * q + 8 := by
    rw [iterShortcut_succ_right, hx1, show 6 * q + 5 = 2 * (3 * q + 2) + 1 by ring,
      shortcutStep_odd]
    ring
  have hS_ge5 : 5 ≤ S := by
    by_contra hS_lt
    have hS_cases : S = 1 ∨ S = 2 ∨ S = 3 ∨ S = 4 := by omega
    rcases hS_cases with rfl | rfl | rfl | rfl
    · omega
    · omega
    · have h2x3 : 2 * iterShortcut 3 x_min = iterShortcut 2 x_min ∨
          2 * iterShortcut 3 x_min = 3 * iterShortcut 2 x_min + 1 := by
        rw [iterShortcut_succ_right, iterShortcut_two_mul_step]
        split_ifs <;> [right; left] <;> rfl
      rw [hcyc, hx2, hq] at h2x3
      omega
    · set x3 := iterShortcut 3 x_min
      set x4 := iterShortcut 4 x_min
      have h2x3 : 2 * x3 = 9 * q + 8 ∨ 2 * x3 = 3 * (9 * q + 8) + 1 := by
        show 2 * iterShortcut 3 x_min = 9 * q + 8 ∨
          2 * iterShortcut 3 x_min = 3 * (9 * q + 8) + 1
        rw [iterShortcut_succ_right, iterShortcut_two_mul_step, hx2]
        split_ifs <;> [right; left] <;> rfl
      have h2x4 : 2 * x4 = x3 ∨ 2 * x4 = 3 * x3 + 1 := by
        show 2 * iterShortcut 4 x_min = iterShortcut 3 x_min ∨
          2 * iterShortcut 4 x_min = 3 * iterShortcut 3 x_min + 1
        rw [iterShortcut_succ_right, iterShortcut_two_mul_step]
        split_ifs <;> [right; left] <;> rfl
      have hx4_eq : x4 = 4 * q + 3 := by
        rw [hcyc, hq]
      rcases h2x3 with h3a | h3b <;> rcases h2x4 with h4a | h4b <;> omega
  have hx0_odd_nat : iterShortcut 0 x_min % 2 = 1 := by
    rw [iterShortcut]; exact Nat.odd_iff.mp hx_odd
  have hx1_odd_nat : iterShortcut 1 x_min % 2 = 1 := by
    rw [hx1]; omega
  let w : ℕ → Bool := fun k => (iterShortcut k x_min % 2 == 1)
  have hw_ones : onesTotal S w = m := hm_eq
  have hw0 : w 0 = true := by simp [w, hx0_odd_nat]
  have hw1 : w 1 = true := by simp [w, hx1_odd_nat]
  have h01 : onesTotal 2 w = 2 := by
    rw [onesTotal_succ, onesTotal_one_eq, hw0, hw1]; decide
  have hones_split :
      onesTotal S w = onesTotal 2 w + onesTotal (S - 2) (fun j => w (j + 2)) := by
    have hS_eq : S = 2 + (S - 2) := by omega
    conv_lhs => rw [hS_eq]
    exact onesTotal_append 2 (S - 2) w
  have h_rem : onesTotal (S - 2) (fun j => w (j + 2)) + 2 = m := by
    linarith [hones_split, h01, hw_ones]
  have hm_ge2 : 2 ≤ m := by omega
  have hm_ge3 : 3 ≤ m := by
    by_contra hm_lt
    have hm2 : m = 2 := by omega
    have hstep : ∀ k < S, IsCollatzStep (w k) (iterShortcut k x_min) (iterShortcut (k + 1) x_min) := by
      intro k _
      have heq := iterShortcut_two_mul_step (iterShortcut k x_min)
      rw [← iterShortcut_succ_right] at heq
      unfold IsCollatzStep w
      by_cases ho : iterShortcut k x_min % 2 = 1
      · simp only [ho, beq_self_eq_true, ↓reduceIte] at heq ⊢
        refine ⟨⟨iterShortcut k x_min / 2, by omega⟩, heq⟩
      · have he : iterShortcut k x_min % 2 = 0 := by omega
        simp only [he, show ((0 : ℕ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at heq ⊢
        refine ⟨⟨iterShortcut k x_min / 2, by omega⟩, heq⟩
    have hblock := collatz_block_eq_wordC S w (fun k => iterShortcut k x_min) hstep
    rw [hcyc, hw_ones] at hblock
    change 2 ^ S * x_min = 3 ^ m * x_min + wordC S w at hblock
    have hw_tail : onesTotal (S - 2) (fun k => w (k + 2)) = 0 := by
      change onesTotal (S - 2) (fun j => w (j + 2)) + 2 = m at h_rem
      omega
    have hwc_tail0 : wordC (S - 2) (fun k => w (k + 2)) = 0 := by
      unfold wordC
      apply Finset.sum_eq_zero
      intro k hk
      have hwk : w (k + 2) = false := by
        by_contra hwt
        have ht1 : w (k + 2) = true := by cases hwv : w (k + 2) <;> simp_all
        have hge : 1 ≤ onesTotal (S - 2) (fun j => w (j + 2)) := by
          unfold onesTotal
          exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, ht1⟩⟩
        omega
      simp [hwk]
    have hwc_full : wordC S w = 5 := by
      have hS_eq : S = 2 + (S - 2) := by omega
      have hwc2 : wordC 2 w = 5 := by
        rw [wordC_succ, wordC_one_eq, hw0, hw1]
        decide
      conv_lhs => rw [hS_eq, wordC_append 2 (S - 2) w]
      rw [hw_tail, hwc_tail0, hwc2]
      norm_num
    rw [hm2, hwc_full] at hblock
    have h2S : 32 ≤ 2 ^ S := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hS_ge5
      simpa using this
    nlinarith
  -- Step 3: Coupled two-step lower unit pinch: 5 * 3^m < 9 * x_min * (2^S - 3^m)
  let x : ℕ → ℕ := fun t => iterShortcut t x_min
  have hx_pos : ∀ t : ℕ, 1 ≤ x t := fun t => le_trans (by decide : 1 ≤ 3) (hx3.trans (hmin t))
  have hm_tail : onesTotal (S - 2) (fun j => w (j + 2)) = m - 2 :=
    Nat.eq_sub_of_add_eq h_rem
  have hm_tail_pos : 1 ≤ onesTotal (S - 2) (fun j => w (j + 2)) := by
    rw [hm_tail]; omega
  obtain ⟨j₂, hj₂_mem⟩ := Finset.card_pos.mp hm_tail_pos
  rw [Finset.mem_filter, Finset.mem_range] at hj₂_mem
  have hj₂_lt : j₂ < S - 2 := hj₂_mem.1
  have hj₂_odd : x (j₂ + 2) % 2 = 1 := by
    have ht := hj₂_mem.2
    simpa [w, x] using ht
  have hprod_eq_rhs :
      (∏ t ∈ Finset.range S, (if x t % 2 = 1 then 3 * x t + 1 else x t)) =
        2 ^ S * (∏ t ∈ Finset.range S, x t) := by
    have hcongr :
        (∏ t ∈ Finset.range S, (if x t % 2 = 1 then 3 * x t + 1 else x t)) =
          ∏ t ∈ Finset.range S, (2 * x (t + 1)) := by
      refine Finset.prod_congr rfl fun t _ => ?_
      exact (iterShortcut_two_mul_step (x t)).symm.trans (by rw [← iterShortcut_succ_right])
    have hshift :
        (∏ t ∈ Finset.range S, x (t + 1)) = ∏ t ∈ Finset.range S, x t := by
      have hL := Finset.prod_range_succ' x S
      have hR := Finset.prod_range_succ x S
      have hxS : x S = x 0 := by simpa [x, iterShortcut] using hcyc
      rw [hxS] at hR
      have hmul : (∏ i ∈ Finset.range S, x (i + 1)) * x 0 =
          (∏ i ∈ Finset.range S, x i) * x 0 := hL.symm.trans hR
      exact Nat.eq_of_mul_eq_mul_right (hx_pos 0) hmul
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hshift]
  have hsplit_lhs :
      (∏ t ∈ Finset.range S, (if x t % 2 = 1 then 3 * x t + 1 else x t)) =
        ((3 * x 0 + 1) * (3 * x 1 + 1)) *
          ∏ j ∈ Finset.range (S - 2),
            (if x (j + 2) % 2 = 1 then 3 * x (j + 2) + 1 else x (j + 2)) := by
    let f : ℕ → ℕ := fun t => if x t % 2 = 1 then 3 * x t + 1 else x t
    have h1 := Finset.prod_range_succ' f (S - 1)
    have h2 := Finset.prod_range_succ' (fun k => f (k + 1)) (S - 2)
    have hS1 : S - 1 + 1 = S := by omega
    have hS2 : S - 2 + 1 = S - 1 := by omega
    have hf0 : f 0 = 3 * x 0 + 1 := by simp [f, x, hx0_odd_nat]
    have hf1 : f 1 = 3 * x 1 + 1 := by simp [f, x, hx1_odd_nat]
    have htail : (∏ k ∈ Finset.range (S - 2), f (k + 1 + 1)) =
        ∏ j ∈ Finset.range (S - 2), f (j + 2) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      ring_nf
    calc ∏ t ∈ Finset.range S, f t
        = ∏ t ∈ Finset.range (S - 1 + 1), f t := by rw [hS1]
      _ = (∏ t ∈ Finset.range (S - 1), f (t + 1)) * f 0 := h1
      _ = (∏ t ∈ Finset.range (S - 2 + 1), f (t + 1)) * f 0 := by rw [hS2]
      _ = ((∏ k ∈ Finset.range (S - 2), f (k + 1 + 1)) * f (0 + 1)) * f 0 := by rw [h2]
      _ = (f 0 * f 1) * (∏ j ∈ Finset.range (S - 2), f (j + 2)) := by
            rw [htail]; ring
      _ = ((3 * x 0 + 1) * (3 * x 1 + 1)) *
            ∏ j ∈ Finset.range (S - 2), f (j + 2) := by rw [hf0, hf1]
  have hsplit_x :
      (∏ t ∈ Finset.range S, x t) =
        (x 0 * x 1) * ∏ j ∈ Finset.range (S - 2), x (j + 2) := by
    have h1 := Finset.prod_range_succ' x (S - 1)
    have h2 := Finset.prod_range_succ' (fun k => x (k + 1)) (S - 2)
    have hS1 : S - 1 + 1 = S := by omega
    have hS2 : S - 2 + 1 = S - 1 := by omega
    have htail : (∏ k ∈ Finset.range (S - 2), x (k + 1 + 1)) =
        ∏ j ∈ Finset.range (S - 2), x (j + 2) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      ring_nf
    calc ∏ t ∈ Finset.range S, x t
        = ∏ t ∈ Finset.range (S - 1 + 1), x t := by rw [hS1]
      _ = (∏ t ∈ Finset.range (S - 1), x (t + 1)) * x 0 := h1
      _ = (∏ t ∈ Finset.range (S - 2 + 1), x (t + 1)) * x 0 := by rw [hS2]
      _ = ((∏ k ∈ Finset.range (S - 2), x (k + 1 + 1)) * x (0 + 1)) * x 0 := by rw [h2]
      _ = (x 0 * x 1) * ∏ j ∈ Finset.range (S - 2), x (j + 2) := by
            rw [htail]; ring
  have htail_lt :
      3 ^ (m - 2) * (∏ j ∈ Finset.range (S - 2), x (j + 2)) <
        ∏ j ∈ Finset.range (S - 2),
          (if x (j + 2) % 2 = 1 then 3 * x (j + 2) + 1 else x (j + 2)) := by
    have hmul_prod :
        3 ^ (m - 2) * (∏ j ∈ Finset.range (S - 2), x (j + 2)) =
          ∏ j ∈ Finset.range (S - 2),
            (if x (j + 2) % 2 = 1 then 3 * x (j + 2) else x (j + 2)) := by
      have hbr : (∏ j ∈ Finset.range (S - 2), (if w (j + 2) then (3 : ℕ) else 1)) = 3 ^ (m - 2) := by
        rw [prod_branch_three_eq_pow, hm_tail]
      rw [← hbr, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : x (j + 2) % 2 = 1
      · have hwj : w (j + 2) = true := by simp [w, x, hj]
        simp [hj, hwj]
      · have hwj : w (j + 2) = false := by simp [w, x, hj]
        simp [hj, hwj]
    rw [hmul_prod]
    apply prod_lt_prod_at_nat (Finset.range (S - 2))
    · intro j _
      have := hx_pos (j + 2)
      split_ifs <;> omega
    · intro j _
      split_ifs <;> omega
    · exact ⟨j₂, Finset.mem_range.mpr hj₂_lt, by simp [hj₂_odd]⟩
  have htwo_step_eq : (3 * x 0 + 1) * (3 * x 1 + 1) = (9 * x 0 + 5) * x 1 := by
    have h2x1 : 2 * x 1 = 3 * x 0 + 1 := by
      show 2 * iterShortcut 1 x_min = 3 * iterShortcut 0 x_min + 1
      rw [iterShortcut_succ_right, iterShortcut_two_mul_step]
      simp only [hx0_odd_nat, ↓reduceIte]
    nlinarith
  have hP_pos : 0 < x 1 * (∏ j ∈ Finset.range (S - 2), x (j + 2)) := by
    have hx1p := hx_pos 1
    have htp : 0 < ∏ j ∈ Finset.range (S - 2), x (j + 2) :=
      Finset.prod_pos fun j _ => hx_pos (j + 2)
    exact Nat.mul_pos hx1p htp
  have hleft_pos : 0 < (9 * x 0 + 5) * x 1 := Nat.mul_pos (by omega) (hx_pos 1)
  have h1_lt :
      ((9 * x 0 + 5) * x 1) * (3 ^ (m - 2) * (∏ j ∈ Finset.range (S - 2), x (j + 2))) <
        ((9 * x 0 + 5) * x 1) *
          ∏ j ∈ Finset.range (S - 2),
            (if x (j + 2) % 2 = 1 then 3 * x (j + 2) + 1 else x (j + 2)) :=
    Nat.mul_lt_mul_of_pos_left htail_lt hleft_pos
  have h1_rhs :
      ((9 * x 0 + 5) * x 1) *
          ∏ j ∈ Finset.range (S - 2),
            (if x (j + 2) % 2 = 1 then 3 * x (j + 2) + 1 else x (j + 2)) =
        2 ^ S * ((x 0 * x 1) * ∏ j ∈ Finset.range (S - 2), x (j + 2)) := by
    rw [← htwo_step_eq, ← hsplit_lhs, hprod_eq_rhs, hsplit_x]
  have hcmp_all :
      ((9 * x 0 + 5) * 3 ^ (m - 2)) * (x 1 * (∏ j ∈ Finset.range (S - 2), x (j + 2))) <
        (2 ^ S * x 0) * (x 1 * (∏ j ∈ Finset.range (S - 2), x (j + 2))) := by
    rw [h1_rhs] at h1_lt
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h1_lt
  have hcancel : (9 * x_min + 5) * 3 ^ (m - 2) < 2 ^ S * x_min := by
    have := Nat.lt_of_mul_lt_mul_right hcmp_all
    simpa [x, iterShortcut] using this
  have hm_pow : 9 * 3 ^ (m - 2) = 3 ^ m := by
    have hm_eq : m = (m - 2) + 2 := (Nat.sub_add_cancel hm_ge2).symm
    conv_rhs => rw [hm_eq, pow_add]
    norm_num; ring
  have hpinch_raw : (9 * x_min + 5) * 3 ^ m < 9 * x_min * 2 ^ S := by
    calc (9 * x_min + 5) * 3 ^ m
        = 9 * ((9 * x_min + 5) * 3 ^ (m - 2)) := by rw [← hm_pow]; ring
      _ < 9 * (2 ^ S * x_min) := Nat.mul_lt_mul_of_pos_left hcancel (by decide)
      _ = 9 * x_min * 2 ^ S := by ring
  have h3m_lt_2S : 3 ^ m < 2 ^ S := by
    have hmul : 9 * x_min * 3 ^ m < 9 * x_min * 2 ^ S := by
      rw [Nat.add_mul] at hpinch_raw
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hpinch : 5 * 3 ^ m < 9 * x_min * (2 ^ S - 3 ^ m) := by
    zify [h3m_lt_2S.le] at hpinch_raw ⊢
    linarith
  refine ⟨hS_ge5, hm_ge3, hpinch, ?_⟩
  intro hconv
  exact convergent_linear_floor_of_lower_pinch S m x_min hS_ge5 h3m_lt_2S hpinch hconv

/-- **Principal Declaration 4 (`nontrivial_cycle_lower_unit_pinch_and_convergent_linear_floor`):**
On any minimum-shifted non-trivial positive shortcut cycle `(S, x_min)` (`x_min ≥ 3`, odd), the
period satisfies `5 ≤ S`, odd count satisfies `3 ≤ m`, the coupled `(x_min, x_1)` product enforces
the sharper lower pinch `5 * 3^m < 9 * x_min * (2^S - 3^m)`, and on every quadratic convergent
slice (`log 2 / log 3 - m / S < 1 / (2 S^2)`), this forces the linear floor `13 * S < 18 * x_min`. -/
theorem nontrivial_cycle_lower_unit_pinch_and_convergent_linear_floor
    (S x_min : ℕ) (hS : 1 ≤ S) (hx3 : 3 ≤ x_min) (hx_odd : Odd x_min)
    (hcyc : iterShortcut S x_min = x_min)
    (hmin : ∀ t : ℕ, x_min ≤ iterShortcut t x_min) :
    let m := onesTotal S (fun k => (iterShortcut k x_min % 2 == 1))
    5 ≤ S ∧
      3 ≤ m ∧
      5 * 3 ^ m < 9 * x_min * (2 ^ S - 3 ^ m) ∧
      (Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) < 1 / (2 * (S : ℝ) ^ 2) →
        13 * S < 18 * x_min) :=
  lower_pinch_of_m_eq S (onesTotal S (fun k => (iterShortcut k x_min % 2 == 1)))
    x_min hS hx3 hx_odd hcyc hmin rfl

end CollatzAnalytic.CoupledUnitPinchAndShiftIntegrality

/- APAF Bioinformatics | CoupledUnitPinchAndShiftIntegrality.lean | Approved | 2026-12-06 -/
