/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.Tier3AFrontierProblem
import CollatzAnalytic.CycleWordFoundations

/-!
# Campaign 9 (`Tier 3A` Side A Survivors): Coupled `{2, 3}`-Unit Pinch & Single-Shift Integrality

Extracted base module (`CoupledUnitPinchShiftRecurrenceBase.lean`) preserving namespace
`CollatzAnalytic.CoupledUnitPinchAndShiftIntegrality` (Declarations 1 and 2 + shared helpers).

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

lemma shortcutStep_even {k : ℕ} : shortcutStep (2 * k) = k := by
  unfold shortcutStep
  have he : (2 * k) % 2 = 0 := by omega
  simp [he]

lemma shortcutStep_odd {k : ℕ} : shortcutStep (2 * k + 1) = 3 * k + 2 := by
  unfold shortcutStep
  have ho : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [ho, ↓reduceIte]
  omega

private lemma shortcutStep_pos_of_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ shortcutStep x := by
  unfold shortcutStep
  split_ifs <;> omega

lemma iterShortcut_two_mul_step (x : ℕ) :
    2 * shortcutStep x = if x % 2 = 1 then 3 * x + 1 else x := by
  unfold shortcutStep
  by_cases h : x % 2 = 0
  · simp [h]; omega
  · have h1 : x % 2 = 1 := by omega
    rw [h1]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    omega

lemma onesTotal_one_eq (w : ℕ → Bool) :
    onesTotal 1 w = if w 0 then 1 else 0 := by
  unfold onesTotal
  rw [Finset.range_one, Finset.filter_singleton]
  cases w 0 <;> simp

lemma wordC_one_eq (w : ℕ → Bool) :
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

lemma prod_branch_three_eq_pow (n : ℕ) (b : ℕ → Bool) :
    (∏ j ∈ Finset.range n, if b j then (3 : ℕ) else 1) = 3 ^ onesTotal n b := by
  induction n with
  | zero => simp [onesTotal]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, onesTotal_succ]
    cases hk : b k
    · simp
    · simp [pow_succ, mul_comm]

lemma prod_lt_prod_at_nat {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ)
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

lemma three_not_dvd_iterShortcut_of_step_zero_dvd {x₀ : ℕ}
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


end CollatzAnalytic.CoupledUnitPinchAndShiftIntegrality

/- APAF Bioinformatics | CoupledUnitPinchShiftRecurrenceBase.lean | Approved | 2026-12-26 -/
