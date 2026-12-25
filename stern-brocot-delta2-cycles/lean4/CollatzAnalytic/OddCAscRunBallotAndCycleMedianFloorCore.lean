/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.OddCAscRunBallotBase

/-!
# Universal Odd-`c` `ascRunCount` Strict-Ballot Exclusion & Cycle Period Floor (`#644`)

Builds unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`) on top of
`OddCAscRunBallotBase` and `AscRunSeparationFamilyBase`:

1. **`odd_c_step_horizon_le_of_ascRun` (`0` Axioms):**
   Direct self-contained `ascRunBase = 33 / 20` (`= 1.65 < gammaSuper ≈ 1.674`) growth bound for every
   odd `c ≥ 1` and every orbit staying `≥ 3 * c` across `[0, L]`:
   `(L : ℝ) ≤ 40 * (log₂ (x₀ : ℝ) + 2) * (33 / 20 : ℝ) ^ ascRunCount L w`.
2. **`odd_c_wu_floor_log_ascRun_elimination` (`0` Axioms):**
   For every odd `c ≥ 1` and every slope `s < 1 / Real.log (33 / 20 : ℝ)`, there exists
   `L₀(c, s) ≥ 4` such that every odd-`c` orbit staying `≥ 3 * c` on `[0, L]` with
   `3 * x₀ ≤ C₉ * c * (L + 1) ^ 10` satisfies `s * Real.log L < ascRunCount L w`.
3. **`odd_c_cycle_period_ascRun_log_floor` (`0` Axioms):**
   Every `OddCShortcutCycleWitness c` (odd `c ≥ 1`) with `M₁(c) * c ≤ W.x_min` satisfies
   `c_run * Real.log ((W.x_min : ℝ) / (c : ℝ)) ≤ ascRunCount W.S (shortcutParityWordC c W.x_min)`
   with a `c`-independent constant `c_run > 0`.
4. **Principal `#644` Bundle:** `odd_c_ascRun_ballot_exclusion_and_cycle_median_floor_core`.
-/

namespace CollatzAnalytic.OddCAscRunBallotAndCycleMedianFloorCore

noncomputable section

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AscRunSeparationFamilyBase
open CollatzAnalytic.OddCAscRunBallotBase

/-! ## 1. Elementary `log₂ 3` Potential & Single-Block Growth Lemmas -/

/-- Base `β₃ = log₂ 3 ≈ 1.58496`. -/
def log2Three : ℝ := Real.log 3 / Real.log 2

/-- Growth base `ascRunBase = 33 / 20 = 1.65` (`log₂ 3 < 8 / 5 < 33 / 20 < gammaSuper`). -/
def ascRunBase : ℝ := 33 / 20

lemma log2Three_bounds : (3 / 2 : ℝ) < log2Three ∧ log2Three < (8 / 5 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold log2Three
  constructor
  · rw [lt_div_iff₀ hl2]
    have h : Real.log 8 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  · rw [div_lt_iff₀ hl2]
    have h : Real.log 243 < Real.log 256 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [show (243 : ℝ) = 3 ^ (5 : ℕ) by norm_num, show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith

lemma log2_six_fifths_ge_quarter : (1 / 4 : ℝ) ≤ Real.log (6 / 5 : ℝ) / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  have h : Real.log 2 < Real.log ((6 / 5 : ℝ) ^ (4 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h; push_cast at h; linarith

private lemma extract_two_adic_odd : ∀ n : ℕ, 1 ≤ n → ∃ u q : ℕ, q % 2 = 1 ∧ n = 2 ^ u * q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hn
      by_cases hev : n % 2 = 0
      · obtain ⟨u, q, hq, heq⟩ := ih (n / 2) (by omega) (by omega)
        exact ⟨u + 1, q, hq, by rw [pow_succ', mul_assoc, ← heq]; omega⟩
      · exact ⟨0, n, by omega, by simp⟩

private lemma iterShortcutC_ones_run {c : ℕ} (hc_odd : c % 2 = 1) :
    ∀ (k v q : ℕ), k ≤ v → c < 2 ^ v * q →
      iterShortcutC c k (2 ^ v * q - c) = 2 ^ (v - k) * (3 ^ k * q) - c := by
  intro k; induction k with
  | zero => intro v q _ _; simp [iterShortcutC]
  | succ k ih =>
      intro v q hk hgt
      have h2v : 2 ^ v * q = 2 * (2 ^ (v - 1) * q) := by
        calc 2 ^ v * q = 2 ^ ((v - 1) + 1) * q := by congr 2; omega
          _ = 2 * (2 ^ (v - 1) * q) := by rw [pow_succ']; ring
      have hodd_x : (2 ^ v * q - c) % 2 = 1 := by
        have h1 : 2 ∣ 2 ^ v * q := by rw [h2v]; exact dvd_mul_right 2 _
        have h2 : 2 ^ v * q = 2 * (2 ^ (v - 1) * q) := h2v
        omega
      have hsc : shortcutStepC c (2 ^ v * q - c) = 2 ^ (v - 1) * (3 * q) - c := by
        unfold shortcutStepC; simp only [show (2 ^ v * q - c) % 2 ≠ 0 by omega, ↓reduceIte]
        have hrw : 2 ^ (v - 1) * (3 * q) = 3 * (2 ^ (v - 1) * q) := by ring
        have h3 : 3 * (2 ^ v * q - c) + c = 2 * (2 ^ (v - 1) * (3 * q) - c) := by
          rw [hrw, h2v]; omega
        rw [h3, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      have hgt' : c < 2 ^ (v - 1) * (3 * q) := by
        have hrw : 2 ^ (v - 1) * (3 * q) = 3 * (2 ^ (v - 1) * q) := by ring
        rw [hrw]; rw [h2v] at hgt; omega
      change iterShortcutC c k (shortcutStepC c (2 ^ v * q - c)) = _
      rw [hsc, ih (v - 1) (3 * q) (by omega) hgt',
        show v - 1 - k = v - (k + 1) by omega,
        show 3 ^ k * (3 * q) = 3 ^ (k + 1) * q by rw [pow_succ']; ring]

private lemma odd_c_ones_run_bounds {c x : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1)
    (hx_ge : 3 * c ≤ x) (hx_odd : x % 2 = 1) :
    ∃ (u q : ℕ), 1 ≤ u ∧ q % 2 = 1 ∧ x + c = 2 ^ u * q ∧
      (∀ j < u, shortcutParityWordC c x j = true) ∧
      shortcutParityWordC c x u = false ∧
      iterShortcutC c u x = 3 ^ u * q - c ∧
      (Real.log (iterShortcutC c u x : ℝ) / Real.log 2) ≤
        log2Three * (Real.log (x : ℝ) / Real.log 2) + 1 := by
  obtain ⟨u, q, hq_odd, hxq⟩ := extract_two_adic_odd (x + c) (by omega)
  have hu_ge1 : 1 ≤ u := by
    by_contra h0; push Not at h0
    have : u = 0 := by omega
    subst this; simp at hxq; omega
  have hrun_eq : ∀ j ≤ u, iterShortcutC c j x = 2 ^ (u - j) * (3 ^ j * q) - c := fun j hj => by
    have hx_eq : x = 2 ^ u * q - c := by omega
    rw [hx_eq]; exact iterShortcutC_ones_run hc_odd j u q hj (by omega)
  have hw_true : ∀ j < u, shortcutParityWordC c x j = true := fun j hj => by
    unfold shortcutParityWordC; rw [hrun_eq j hj.le]
    have h2v : 2 ^ (u - j) * (3 ^ j * q) = 2 * (2 ^ (u - j - 1) * (3 ^ j * q)) := by
      calc 2 ^ (u - j) * (3 ^ j * q) = 2 ^ ((u - j - 1) + 1) * (3 ^ j * q) := by congr 2; omega
        _ = 2 * (2 ^ (u - j - 1) * (3 ^ j * q)) := by rw [pow_succ']; ring
    have hgt : c < 2 ^ (u - j) * (3 ^ j * q) := by
      have : 2 ^ u * q ≤ 2 ^ (u - j) * (3 ^ j * q) := by
        calc 2 ^ u * q = 2 ^ (u - j) * (2 ^ j * q) := by
                rw [← mul_assoc, ← pow_add, show u - j + j = u by omega]
          _ ≤ 2 ^ (u - j) * (3 ^ j * q) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) j))
      omega
    simp only [beq_iff_eq]; rw [h2v] at hgt ⊢; omega
  have hrun_u : iterShortcutC c u x = 3 ^ u * q - c := by
    simpa [Nat.sub_self, pow_zero, one_mul] using hrun_eq u le_rfl
  have h3q_odd : (3 ^ u * q) % 2 = 1 := by
    have h3 : ∀ k : ℕ, 3 ^ k % 2 = 1 := fun k => by
      induction k with | zero => decide | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [Nat.mul_mod, h3 u, hq_odd]
  have h3q_gt : c < 3 ^ u * q := by
    have : 2 ^ u * q ≤ 3 ^ u * q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) u)
    omega
  have hw_false : shortcutParityWordC c x u = false := by
    unfold shortcutParityWordC; rw [hrun_u]
    simp only [beq_eq_false_iff_ne, ne_eq]; omega
  have hlog_bd : Real.log (iterShortcutC c u x : ℝ) / Real.log 2 ≤
      log2Three * (Real.log (x : ℝ) / Real.log 2) + 1 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hiu_pos : (0 : ℝ) < (iterShortcutC c u x : ℝ) := by
      rw [hrun_u]; exact_mod_cast (by omega : 0 < 3 ^ u * q - c)
    have h2u_le : (2 : ℝ) ^ u ≤ (x : ℝ) + (c : ℝ) := by
      have hq1 : 1 ≤ q := by omega
      have hnat : 2 ^ u ≤ x + c := calc
        2 ^ u = 2 ^ u * 1 := (mul_one _).symm
        _ ≤ 2 ^ u * q := Nat.mul_le_mul_left _ hq1
        _ = x + c := hxq.symm
      exact_mod_cast hnat
    have hxc_le : (x : ℝ) + (c : ℝ) ≤ (4 / 3 : ℝ) * (x : ℝ) := by
      have : (3 * c : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge
      linarith
    have hiu_le : (iterShortcutC c u x : ℝ) ≤ (3 / 2 : ℝ) ^ u * ((4 / 3 : ℝ) * (x : ℝ)) := by
      have h1 : (iterShortcutC c u x : ℝ) ≤ (3 : ℝ) ^ u * (q : ℝ) := by
        rw [hrun_u]; exact_mod_cast Nat.sub_le (3 ^ u * q) c
      have h2 : (3 : ℝ) ^ u * (q : ℝ) = (3 / 2 : ℝ) ^ u * ((x : ℝ) + (c : ℝ)) := by
        have hxqR : (x : ℝ) + (c : ℝ) = (2 : ℝ) ^ u * (q : ℝ) := by exact_mod_cast hxq
        rw [hxqR, div_pow]; field_simp [(by positivity : (2 : ℝ) ^ u ≠ 0)]
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left hxc_le (by positivity)))
    have hlg := Real.log_le_log hiu_pos hiu_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) hx_pos.ne'] at hlg
    have hlog_u : (u : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) + Real.log (4 / 3 : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ u) (h2u_le.trans hxc_le)
      rw [Real.log_pow, Real.log_mul (by norm_num) hx_pos.ne'] at h; linarith
    have hlog32_nn : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
    have hlog43_lt : Real.log (4 / 3 : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 := by
      have h : Real.log ((4 / 3 : ℝ) ^ (2 : ℕ)) ≤ Real.log 2 :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h; push_cast at h; linarith
    have hlog32_eq : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    have hcomb : (u : ℝ) * Real.log (3 / 2 : ℝ) ≤
        (log2Three - 1) * (Real.log (x : ℝ) + Real.log (4 / 3 : ℝ)) := by
      have heq : log2Three - 1 = Real.log (3 / 2 : ℝ) / Real.log 2 := by
        unfold log2Three; rw [hlog32_eq]; field_simp [hl2.ne']
      rw [heq, div_mul_eq_mul_div, le_div_iff₀ hl2]
      nlinarith [hlog_u, hlog32_nn]
    have hlog_g32 : log2Three * Real.log (4 / 3 : ℝ) ≤ Real.log 2 := by
      nlinarith [log2Three_bounds.2, hlog43_lt, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3)]
    have hfin : Real.log (iterShortcutC c u x : ℝ) ≤ log2Three * Real.log (x : ℝ) + Real.log 2 := by
      linarith [hlg, hcomb, hlog_g32]
    rw [div_le_iff₀ hl2]; unfold log2Three at hfin ⊢
    rw [show (Real.log 3 / Real.log 2 * (Real.log (x : ℝ) / Real.log 2) + 1) * Real.log 2 =
      Real.log 3 / Real.log 2 * Real.log (x : ℝ) + Real.log 2 by field_simp [hl2.ne']]
    exact hfin
  exact ⟨u, q, hu_ge1, hq_odd, hxq, hw_true, hw_false, hrun_u, hlog_bd⟩

/-! ## 2. Self-Contained `ascRunCount` Horizon Bound (`∀` Odd `c ≥ 1`) -/

private lemma ascRunCount_shift_le {L s : ℕ} (w : ℕ → Bool) (hs : s ≤ L)
    (hprev : s = 0 ∨ w (s - 1) = false) :
    ascRunCount (L - s) (fun t => w (s + t)) ≤ ascRunCount L w := by
  unfold ascRunCount
  refine Finset.card_le_card_of_injOn (fun t => s + t) ?_ (fun a _ b _ h => by dsimp only at h; omega)
  intro t ht
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
  dsimp only at ht ⊢
  refine ⟨by omega, ht.2.1, ?_, ?_⟩
  · simpa [show s + t + 1 = s + (t + 1) by omega] using ht.2.2.1
  · by_cases ht0 : t = 0
    · subst ht0
      rcases hprev with hs0 | hwf
      · left; omega
      · right; rw [add_zero]; exact hwf
    · rcases ht.2.2.2 with h0 | hf
      · exact False.elim (ht0 h0)
      · right; simpa [show s + t - 1 = s + (t - 1) by omega] using hf

/-- **Self-Contained Odd-`c` `ascRunCount` Horizon Bound (`0` Axioms):**
Every odd-`c` orbit staying `≥ 3 * c` across `[0, L]` obeys
`L ≤ 40 * (log₂ x₀ + 2) * ascRunBase ^ ascRunCount L w`. -/
theorem odd_c_step_horizon_le_of_ascRun {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) :
    ∀ (L x₀ : ℕ), 3 * c ≤ x₀ →
      (∀ t ≤ L, 3 * c ≤ iterShortcutC c t x₀) →
      (L : ℝ) ≤ 40 * (Real.log (x₀ : ℝ) / Real.log 2 + 2) *
        ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
      intro x₀ hx_ge hstay
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hx_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
      have hA_nn : 0 ≤ Real.log (x₀ : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x₀))) hl2.le
      have hb_gt1 : 1 < ascRunBase := by unfold ascRunBase; norm_num
      have hpow_ge1 : ∀ d : ℕ, (1 : ℝ) ≤ ascRunBase ^ d := fun d => one_le_pow₀ hb_gt1.le
      by_cases hL0 : L = 0
      · subst hL0; simp only [Nat.cast_zero]; positivity
      have hstay_sub : ∀ (s : ℕ), s ≤ L → ∀ t ≤ L - s, 3 * c ≤ iterShortcutC c t (iterShortcutC c s x₀) :=
        fun s hs t ht => by rw [← iterShortcutC_add]; exact hstay (s + t) (by omega)
      by_cases hev : x₀ % 2 = 0
      · have hstep1 : shortcutStepC c x₀ = x₀ / 2 := by unfold shortcutStepC; simp [hev]
        have hx1_ge : 3 * c ≤ shortcutStepC c x₀ := by
          simpa [iterShortcutC] using hstay 1 (by omega)
        have hih := ih (L - 1) (by omega) (shortcutStepC c x₀) hx1_ge (by
          intro t ht; simpa [show 1 + t = t + 1 by omega, iterShortcutC] using hstay (t + 1) (by omega))
        have hword_eq : shortcutParityWordC c (shortcutStepC c x₀) =
            fun t => shortcutParityWordC c x₀ (1 + t) := by
          ext t; unfold shortcutParityWordC; rw [iterShortcutC_add]; rfl
        have hprev0 : shortcutParityWordC c x₀ 0 = false := by
          unfold shortcutParityWordC; simp [iterShortcutC, hev]
        have hasc_le : ascRunCount (L - 1) (shortcutParityWordC c (shortcutStepC c x₀)) ≤
            ascRunCount L (shortcutParityWordC c x₀) := by
          rw [hword_eq]; exact ascRunCount_shift_le _ (by omega) (Or.inr hprev0)
        have hA1 : Real.log (shortcutStepC c x₀ : ℝ) / Real.log 2 = Real.log (x₀ : ℝ) / Real.log 2 - 1 := by
          have hx1R : (shortcutStepC c x₀ : ℝ) = (x₀ : ℝ) / 2 := by
            rw [hstep1]
            have : (2 : ℝ) * ((x₀ / 2 : ℕ) : ℝ) = (x₀ : ℝ) := by exact_mod_cast (by omega : 2 * (x₀ / 2) = x₀)
            linarith
          rw [hx1R, Real.log_div hx_pos.ne' (by norm_num)]; field_simp [hl2.ne']
        rw [hA1] at hih
        have hpow_le : ascRunBase ^ ascRunCount (L - 1) (shortcutParityWordC c (shortcutStepC c x₀)) ≤
            ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) :=
          pow_le_pow_right₀ hb_gt1.le hasc_le
        have hL_cast : (L : ℝ) = ((L - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : L = L - 1 + 1)
        rw [hL_cast]
        nlinarith [hih, hpow_le, hpow_ge1 (ascRunCount L (shortcutParityWordC c x₀))]
      · have hx_odd : x₀ % 2 = 1 := by omega
        obtain ⟨u, q, hu1, _, hxq, hw_true, hw_false, _, hlog_u⟩ :=
          odd_c_ones_run_bounds hc_pos hc_odd hx_ge hx_odd
        by_cases hu_ge2 : 2 ≤ u
        · have hu_le : (u : ℝ) ≤ Real.log (x₀ : ℝ) / Real.log 2 + 1 := by
            have h1 : (2 : ℝ) ^ u ≤ (x₀ : ℝ) + (c : ℝ) := by
              have hq1 : 1 ≤ q := by omega
              have hnat : 2 ^ u ≤ x₀ + c := calc
                2 ^ u = 2 ^ u * 1 := (mul_one _).symm
                _ ≤ 2 ^ u * q := Nat.mul_le_mul_left _ hq1
                _ = x₀ + c := hxq.symm
              exact_mod_cast hnat
            have h2 : (x₀ : ℝ) + (c : ℝ) ≤ 2 * (x₀ : ℝ) := by
              have : (c : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast (by omega : c ≤ x₀)
              linarith
            have hlg := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ u) (h1.trans h2)
            rw [Real.log_pow, Real.log_mul (by norm_num) hx_pos.ne'] at hlg
            rw [show Real.log (x₀ : ℝ) / Real.log 2 + 1 = (Real.log (x₀ : ℝ) + Real.log 2) / Real.log 2 by
              field_simp [hl2.ne']]
            exact (le_div_iff₀ hl2).mpr (by linarith)
          by_cases hL_le : L ≤ u + 1
          · have hL_R : (L : ℝ) ≤ (u : ℝ) + 1 := by exact_mod_cast hL_le
            nlinarith [hu_le, hL_R, hpow_ge1 (ascRunCount L (shortcutParityWordC c x₀)), hA_nn]
          · push Not at hL_le
            set s := u + 1
            have hxs_ge : 3 * c ≤ iterShortcutC c s x₀ := hstay s (by omega)
            have hih := ih (L - s) (by omega) (iterShortcutC c s x₀) hxs_ge (hstay_sub s (by omega))
            have hword_eq : shortcutParityWordC c (iterShortcutC c s x₀) =
                fun t => shortcutParityWordC c x₀ (s + t) := by
              ext t; unfold shortcutParityWordC; rw [← iterShortcutC_add]
            have hasc_drop : ascRunCount (L - s) (shortcutParityWordC c (iterShortcutC c s x₀)) + 1 ≤
                ascRunCount L (shortcutParityWordC c x₀) := by
              rw [hword_eq]
              let filt := (Finset.range (L - 1)).filter (fun t =>
                shortcutParityWordC c x₀ t = true ∧ shortcutParityWordC c x₀ (t + 1) = true ∧
                (t = 0 ∨ shortcutParityWordC c x₀ (t - 1) = false))
              have hmem0 : (0 : ℕ) ∈ filt :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw_true 0 (by omega),
                  hw_true 1 (by omega), Or.inl rfl⟩
              have himg_sub : ((Finset.range (L - s - 1)).filter (fun t =>
                  shortcutParityWordC c x₀ (s + t) = true ∧
                  shortcutParityWordC c x₀ (s + (t + 1)) = true ∧
                  (t = 0 ∨ shortcutParityWordC c x₀ (s + (t - 1)) = false))).image (fun t => s + t) ⊆
                  filt.erase 0 := by
                intro t' ht'
                rcases Finset.mem_image.mp ht' with ⟨t, ht, rfl⟩
                rw [Finset.mem_filter, Finset.mem_range] at ht
                refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                  ht.2.1, ?_, ?_⟩⟩
                · simpa [show s + t + 1 = s + (t + 1) by omega] using ht.2.2.1
                · by_cases ht0 : t = 0
                  · subst ht0; right; rw [add_zero]; exact hw_false
                  · rcases ht.2.2.2 with h0 | hf
                    · exact False.elim (ht0 h0)
                    · right; simpa [show s + t - 1 = s + (t - 1) by omega] using hf
              have hc := Finset.card_le_card himg_sub
              rw [Finset.card_image_of_injective _ (fun _ _ h => by omega),
                Finset.card_erase_of_mem hmem0] at hc
              have hcard_pos : 1 ≤ filt.card := Finset.card_pos.mpr ⟨0, hmem0⟩
              have hc' : ascRunCount (L - s) (fun t => shortcutParityWordC c x₀ (s + t)) ≤ filt.card - 1 := by
                unfold ascRunCount; exact hc
              have hf_eq : ascRunCount L (shortcutParityWordC c x₀) = filt.card := rfl
              omega
            have hA_s : Real.log (iterShortcutC c s x₀ : ℝ) / Real.log 2 ≤
                log2Three * (Real.log (x₀ : ℝ) / Real.log 2) := by
              have hf : iterShortcutC c u x₀ % 2 = 0 := by
                unfold shortcutParityWordC at hw_false
                have : iterShortcutC c u x₀ % 2 ≠ 1 := by simpa using hw_false
                omega
              have hstep_ev : shortcutStepC c (iterShortcutC c u x₀) = iterShortcutC c u x₀ / 2 := by
                unfold shortcutStepC; simp [hf]
              have hiu_pos : (0 : ℝ) < (iterShortcutC c u x₀ : ℝ) := by
                exact_mod_cast (by have := hstay u (by omega); omega : 0 < iterShortcutC c u x₀)
              have hxs_eq : (iterShortcutC c s x₀ : ℝ) = (iterShortcutC c u x₀ : ℝ) / 2 := by
                change (iterShortcutC c (u + 1) x₀ : ℝ) = _
                rw [iterShortcutC_succ_right, hstep_ev]
                have : (2 : ℝ) * ((iterShortcutC c u x₀ / 2 : ℕ) : ℝ) = (iterShortcutC c u x₀ : ℝ) := by
                  exact_mod_cast (by omega : 2 * (iterShortcutC c u x₀ / 2) = iterShortcutC c u x₀)
                linarith
              rw [hxs_eq, Real.log_div hiu_pos.ne' (by norm_num)]
              have : (Real.log (iterShortcutC c u x₀ : ℝ) - Real.log 2) / Real.log 2 =
                  Real.log (iterShortcutC c u x₀ : ℝ) / Real.log 2 - 1 := by field_simp [hl2.ne']
              rw [this]; linarith [hlog_u]
            set d' := ascRunCount (L - s) (shortcutParityWordC c (iterShortcutC c s x₀))
            set A := Real.log (x₀ : ℝ) / Real.log 2
            have hs_le : (s : ℝ) ≤ A + 2 := by
              have : (s : ℝ) = (u : ℝ) + 1 := by exact_mod_cast rfl
              linarith [hu_le]
            have hpg := hpow_ge1 d'
            have hstep_ih : ((L - s : ℕ) : ℝ) ≤ 40 * (log2Three * A + 2) * ascRunBase ^ d' := by
              nlinarith [hih, hA_s, hpg]
            have h1 : 40 * (log2Three * A + 2) ≤ 40 * ((8 / 5 : ℝ) * A + 2) := by
              nlinarith [log2Three_bounds.2, hA_nn]
            have h2 : 40 * ((8 / 5 : ℝ) * A + 2) * ascRunBase ^ d' + (A + 2) ≤
                40 * (A + 2) * ascRunBase ^ (d' + 1) := by
              rw [pow_succ]
              have hpg' : (1 : ℝ) ≤ (33 / 20 : ℝ) ^ d' := by simpa [ascRunBase] using hpg
              unfold ascRunBase; nlinarith [hpg', hA_nn]
            have hfinal_d : (s : ℝ) + 40 * (log2Three * A + 2) * ascRunBase ^ d' ≤
                40 * (A + 2) * ascRunBase ^ (d' + 1) := by
              nlinarith [hs_le, h1, h2, hpg]
            have hpow_drop : ascRunBase ^ (d' + 1) ≤ ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) :=
              pow_le_pow_right₀ hb_gt1.le hasc_drop
            have hL_cast : (L : ℝ) = (s : ℝ) + ((L - s : ℕ) : ℝ) := by exact_mod_cast (by omega : L = s + (L - s))
            rw [hL_cast]
            calc (s : ℝ) + ((L - s : ℕ) : ℝ)
                ≤ (s : ℝ) + 40 * (log2Three * A + 2) * ascRunBase ^ d' := add_le_add_right hstep_ih _
              _ ≤ 40 * (A + 2) * ascRunBase ^ (d' + 1) := hfinal_d
              _ ≤ 40 * (A + 2) * ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) :=
                  mul_le_mul_of_nonneg_left hpow_drop (by positivity)
        · have hu_eq1 : u = 1 := by omega
          by_cases hL1 : L = 1
          · subst hL1; simp only [Nat.cast_one]
            nlinarith [hA_nn, hpow_ge1 (ascRunCount 1 (shortcutParityWordC c x₀))]
          have hL_ge2 : 2 ≤ L := by omega
          have hx2_eq : 4 * iterShortcutC c 2 x₀ = 3 * x₀ + c := by
            have hx1 : 2 * shortcutStepC c x₀ = 3 * x₀ + c := by
              unfold shortcutStepC; simp only [show x₀ % 2 ≠ 0 by omega, ↓reduceIte]; omega
            have hx1_ev : shortcutStepC c x₀ % 2 = 0 := by
              have hf : shortcutParityWordC c x₀ 1 = false := hu_eq1 ▸ hw_false
              unfold shortcutParityWordC at hf
              have : iterShortcutC c 1 x₀ % 2 ≠ 1 := by simpa using hf
              change shortcutStepC c x₀ % 2 ≠ 1 at this; omega
            have hx2 : 2 * shortcutStepC c (shortcutStepC c x₀) = shortcutStepC c x₀ := by
              set y := shortcutStepC c x₀
              unfold shortcutStepC; simp [hx1_ev]; omega
            change 4 * shortcutStepC c (shortcutStepC c x₀) = _; omega
          have hx2_le : (iterShortcutC c 2 x₀ : ℝ) ≤ (5 / 6 : ℝ) * (x₀ : ℝ) := by
            have h1 : 4 * (iterShortcutC c 2 x₀ : ℝ) = 3 * (x₀ : ℝ) + (c : ℝ) := by exact_mod_cast hx2_eq
            have h2 : (3 * c : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hx_ge
            linarith
          have hx2_ge : 3 * c ≤ iterShortcutC c 2 x₀ := hstay 2 (by omega)
          have hih := ih (L - 2) (by omega) (iterShortcutC c 2 x₀) hx2_ge (hstay_sub 2 (by omega))
          have hword_eq : shortcutParityWordC c (iterShortcutC c 2 x₀) =
              fun t => shortcutParityWordC c x₀ (2 + t) := by
            ext t; unfold shortcutParityWordC; rw [iterShortcutC_add]
          have hprev1 : shortcutParityWordC c x₀ 1 = false := hu_eq1 ▸ hw_false
          have hasc_le : ascRunCount (L - 2) (shortcutParityWordC c (iterShortcutC c 2 x₀)) ≤
              ascRunCount L (shortcutParityWordC c x₀) := by
            rw [hword_eq]; exact ascRunCount_shift_le _ (by omega) (Or.inr hprev1)
          have hA2 : Real.log (iterShortcutC c 2 x₀ : ℝ) / Real.log 2 ≤
              Real.log (x₀ : ℝ) / Real.log 2 - 1 / 4 := by
            have h2_pos : (0 : ℝ) < (iterShortcutC c 2 x₀ : ℝ) := by
              exact_mod_cast (by omega : 0 < iterShortcutC c 2 x₀)
            have hlg := Real.log_le_log h2_pos hx2_le
            rw [Real.log_mul (by norm_num) hx_pos.ne'] at hlg
            have hdiv := div_le_div_of_nonneg_right hlg hl2.le
            have hneg65 : Real.log (5 / 6 : ℝ) = -Real.log (6 / 5 : ℝ) := by
              rw [show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv]
            rw [add_div, hneg65, neg_div] at hdiv
            linarith [hdiv, log2_six_fifths_ge_quarter]
          have hpow_le : ascRunBase ^ ascRunCount (L - 2) (shortcutParityWordC c (iterShortcutC c 2 x₀)) ≤
              ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) :=
            pow_le_pow_right₀ hb_gt1.le hasc_le
          have hL_cast : (L : ℝ) = ((L - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : L = L - 2 + 2)
          have hstep2 : ((L - 2 : ℕ) : ℝ) ≤ 40 * (Real.log (x₀ : ℝ) / Real.log 2 + 7 / 4) *
              ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) := by
            have hp_nn : 0 ≤ ascRunBase ^ ascRunCount (L - 2) (shortcutParityWordC c (iterShortcutC c 2 x₀)) :=
              pow_nonneg (by linarith [hb_gt1] : (0 : ℝ) ≤ ascRunBase) _
            calc ((L - 2 : ℕ) : ℝ)
                ≤ 40 * (Real.log (iterShortcutC c 2 x₀ : ℝ) / Real.log 2 + 2) *
                    ascRunBase ^ ascRunCount (L - 2) (shortcutParityWordC c (iterShortcutC c 2 x₀)) := hih
              _ ≤ 40 * (Real.log (x₀ : ℝ) / Real.log 2 + 7 / 4) *
                    ascRunBase ^ ascRunCount (L - 2) (shortcutParityWordC c (iterShortcutC c 2 x₀)) :=
                  mul_le_mul_of_nonneg_right (by linarith [hA2]) hp_nn
              _ ≤ 40 * (Real.log (x₀ : ℝ) / Real.log 2 + 7 / 4) *
                    ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) :=
                  mul_le_mul_of_nonneg_left hpow_le (by linarith [hA_nn])
          rw [hL_cast]
          nlinarith [hstep2, hpow_ge1 (ascRunCount L (shortcutParityWordC c x₀))]

/-! ## 3. Wu-Floor Odd-`c` `ascRunCount` Exclusion & Cycle Period Floor -/

private lemma log_four_ge_one : (1 : ℝ) ≤ Real.log 4 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_gt_d9]

/-- **Unconditional Odd-`c` Wu-Floor `ascRunCount` Elimination (`0` Axioms).** -/
theorem odd_c_wu_floor_log_ascRun_elimination {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1)
    (C₉ : ℝ) (hC9 : 0 < C₉) (s : ℝ) (hs : s < 1 / Real.log ascRunBase) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
      3 * c ≤ x₀ →
      3 * (x₀ : ℝ) ≤ C₉ * (c : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      (∀ t ≤ L, 3 * c ≤ iterShortcutC c t x₀) →
      s * Real.log (L : ℝ) < (ascRunCount L (shortcutParityWordC c x₀) : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb_gt1 : 1 < ascRunBase := by unfold ascRunBase; norm_num
  have hlog_b : 0 < Real.log ascRunBase := Real.log_pos hb_gt1
  set K0 : ℝ := max 1 (Real.log (C₉ * (c : ℝ)) / Real.log 2) + 2
  have hK0_ge : (1 : ℝ) ≤ K0 := by
    dsimp only [K0]; linarith [le_max_left (1 : ℝ) (Real.log (C₉ * (c : ℝ)) / Real.log 2)]
  have hK0 : 0 < K0 := by positivity
  have ht_lim : Tendsto (fun L : ℕ =>
      (Real.log (L : ℝ) - Real.log (40 * (K0 + 10 * (Real.log ((L + 1 : ℕ) : ℝ) / Real.log 2)))) /
        (Real.log ascRunBase * Real.log (L : ℝ))) atTop (nhds (1 / Real.log ascRunBase)) := by
    have hlog_div : Tendsto (fun L : ℕ =>
        Real.log (Real.log ((L + 1 : ℕ) : ℝ)) / Real.log (L : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x => by simp
      have hL1_top : Tendsto (fun L : ℕ => ((L + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun L : ℕ =>
          Real.log (Real.log ((L + 1 : ℕ) : ℝ)) / Real.log ((L + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
        h1.comp (Real.tendsto_log_atTop.comp hL1_top)
      refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using h2.const_mul 2)
      · exact eventually_atTop.mpr ⟨4, fun L hL => div_nonneg
          (Real.log_nonneg (log_four_ge_one.trans (Real.log_le_log (by norm_num)
            (by exact_mod_cast (by omega : 4 ≤ L + 1)))))
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L)))⟩
      · exact eventually_atTop.mpr ⟨4, fun L hL => by
          have hL1 : (L + 1 : ℕ) ≤ L ^ 2 := by nlinarith
          have hlog_le : Real.log ((L + 1 : ℕ) : ℝ) ≤ 2 * Real.log (L : ℝ) := by
            have h := Real.log_le_log (by positivity)
              (by exact_mod_cast hL1 : ((L + 1 : ℕ) : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ))
            rw [Nat.cast_pow, Real.log_pow, show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
            exact h
          have hlp : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
          have hll1 : (1 : ℝ) ≤ Real.log ((L + 1 : ℕ) : ℝ) :=
            log_four_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L + 1)))
          have hll_nn : 0 ≤ Real.log (Real.log ((L + 1 : ℕ) : ℝ)) := Real.log_nonneg hll1
          change Real.log (Real.log ((L + 1 : ℕ) : ℝ)) / Real.log (L : ℝ) ≤
            2 * (Real.log (Real.log ((L + 1 : ℕ) : ℝ)) / Real.log ((L + 1 : ℕ) : ℝ))
          rw [show 2 * (Real.log (Real.log ((L + 1 : ℕ) : ℝ)) / Real.log ((L + 1 : ℕ) : ℝ)) =
            Real.log (Real.log ((L + 1 : ℕ) : ℝ)) / (Real.log ((L + 1 : ℕ) : ℝ) / 2) by ring]
          exact div_le_div_of_nonneg_left hll_nn (by linarith) (by linarith)⟩
    have hsmall : Tendsto (fun L : ℕ =>
        Real.log (40 * (K0 + 10 * (Real.log ((L + 1 : ℕ) : ℝ) / Real.log 2))) / Real.log (L : ℝ))
        atTop (nhds 0) := by
      have hconst : Tendsto (fun L : ℕ =>
          Real.log (40 * (K0 + 10 / Real.log 2)) / Real.log (L : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      refine squeeze_zero' ?_ ?_ (by simpa only [add_zero] using hconst.add hlog_div)
      · exact eventually_atTop.mpr ⟨4, fun L hL => div_nonneg
          (Real.log_nonneg (by
            have : 0 ≤ Real.log ((L + 1 : ℕ) : ℝ) / Real.log 2 :=
              div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L + 1))) hl2.le
            nlinarith [hK0_ge]))
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L)))⟩
      · exact eventually_atTop.mpr ⟨4, fun L hL => by
          have hll1 : (1 : ℝ) ≤ Real.log ((L + 1 : ℕ) : ℝ) :=
            log_four_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L + 1)))
          have hle_arg : 40 * (K0 + 10 * (Real.log ((L + 1 : ℕ) : ℝ) / Real.log 2)) ≤
              40 * (K0 + 10 / Real.log 2) * Real.log ((L + 1 : ℕ) : ℝ) := by
            have h1 : K0 ≤ K0 * Real.log ((L + 1 : ℕ) : ℝ) := by nlinarith [hK0]
            have h2 : 10 * (Real.log ((L + 1 : ℕ) : ℝ) / Real.log 2) =
                (10 / Real.log 2) * Real.log ((L + 1 : ℕ) : ℝ) := by ring
            linarith
          have hpos1 : (0 : ℝ) < 40 * (K0 + 10 / Real.log 2) := by positivity
          have hlg := Real.log_le_log (by positivity) hle_arg
          rw [Real.log_mul hpos1.ne' (by linarith)] at hlg
          have hdiv := div_le_div_of_nonneg_right hlg
            (Real.log_nonneg (show (1 : ℝ) ≤ (L : ℝ) by exact_mod_cast (by omega : 1 ≤ L)))
          have hadd : (Real.log (40 * (K0 + 10 / Real.log 2)) + Real.log (Real.log ((L + 1 : ℕ) : ℝ))) / Real.log (L : ℝ) =
              Real.log (40 * (K0 + 10 / Real.log 2)) / Real.log (L : ℝ) +
              Real.log (Real.log ((L + 1 : ℕ) : ℝ)) / Real.log (L : ℝ) := add_div _ _ _
          exact hdiv.trans_eq hadd⟩
    have hrew := (tendsto_const_nhds (x := (1 : ℝ)).sub hsmall).div_const (Real.log ascRunBase)
    rw [sub_zero] at hrew
    refine hrew.congr' (eventually_atTop.mpr ⟨4, fun L hL => ?_⟩)
    have hlp : Real.log (L : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < L))).ne'
    field_simp [hlp, hlog_b.ne']
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (ht_lim.eventually (lt_mem_nhds hs))
  refine ⟨max 4 L₀, le_max_left _ _, fun L hL x₀ hx_ge hwu hstay => ?_⟩
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hL
  have hL_gt := hL₀ L (le_trans (le_max_right _ _) hL)
  have hlp : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hbd := odd_c_step_horizon_le_of_ascRun hc_pos hc_odd L x₀ hx_ge hstay
  have hA_le : Real.log (x₀ : ℝ) / Real.log 2 ≤
      max 1 (Real.log (C₉ * (c : ℝ)) / Real.log 2) + 10 * (Real.log ((L + 1 : ℕ) : ℝ) / Real.log 2) := by
    have hx_le : (x₀ : ℝ) ≤ C₉ * (c : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by linarith
    have hx_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
    have hlg := Real.log_le_log hx_pos hx_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlg
    have hdiv := div_le_div_of_nonneg_right hlg hl2.le
    rw [add_div, show ((10 : ℕ) : ℝ) * Real.log ((L + 1 : ℕ) : ℝ) / Real.log 2 =
      10 * (Real.log ((L + 1 : ℕ) : ℝ) / Real.log 2) by push_cast; ring] at hdiv
    linarith [le_max_right (1 : ℝ) (Real.log (C₉ * (c : ℝ)) / Real.log 2)]
  have hL_le : (L : ℝ) ≤ 40 * (K0 + 10 * (Real.log ((L + 1 : ℕ) : ℝ) / Real.log 2)) *
      ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) := by
    have hpg : 0 ≤ ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) := pow_nonneg (by linarith) _
    have hA2 : Real.log (x₀ : ℝ) / Real.log 2 + 2 ≤ K0 + 10 * (Real.log ((L + 1 : ℕ) : ℝ) / Real.log 2) := by
      dsimp only [K0]; linarith
    nlinarith [hbd, hA2, hpg]
  have hlg := Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) hL_le
  rw [Real.log_mul (by positivity) (pow_ne_zero _ (by linarith)), Real.log_pow] at hlg
  have hgt_div := (lt_div_iff₀ (mul_pos hlog_b hlp)).mp hL_gt
  nlinarith [hlg, hgt_div]

/-- **Universal Odd-`c` Cycle-Period `ascRunCount` Logarithmic Floor (`0` Axioms).** -/
theorem odd_c_cycle_period_ascRun_log_floor :
    ∃ c_run : ℝ, 0 < c_run ∧
      ∀ {c : ℕ}, 1 ≤ c → c % 2 = 1 →
        ∃ M₁ : ℕ, 4 ≤ M₁ ∧ ∀ W : OddCShortcutCycleWitness c,
          M₁ * c ≤ W.x_min →
          c_run * Real.log ((W.x_min : ℝ) / (c : ℝ)) ≤
            (ascRunCount W.S (shortcutParityWordC c W.x_min) : ℝ) := by
  obtain ⟨C_wu, hCwu_pos, hht⟩ := odd_c_cycle_wu_kappa9_height_bound
  have hlog_b : 0 < Real.log ascRunBase := Real.log_pos (by unfold ascRunBase; norm_num)
  set s : ℝ := 1 / (2 * Real.log ascRunBase)
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < 1 / Real.log ascRunBase :=
    div_lt_div_of_pos_left one_pos hlog_b (by linarith)
  refine ⟨s / 40, by positivity, fun {c} hc_pos hc_odd => ?_⟩
  obtain ⟨L₀, _, hwu_el⟩ := odd_c_wu_floor_log_ascRun_elimination hc_pos hc_odd (3 * C_wu) (by positivity) s hs_lt
  set thresh : ℝ := C_wu * ((L₀ + 1 : ℕ) : ℝ) ^ (10 : ℕ) + C_wu * C_wu + 1
  set M₁ : ℕ := max 4 (Nat.ceil thresh)
  refine ⟨M₁, le_max_left _ _, fun W hM1 => ?_⟩
  have hxm_ge3c : 3 * c ≤ W.x_min := by
    have : 4 * c ≤ M₁ * c := Nat.mul_le_mul_right c (le_max_left _ _); omega
  have hhtW := hht hc_odd W
  have hM1_ge : thresh ≤ (M₁ : ℝ) :=
    (Nat.le_ceil thresh).trans (by exact_mod_cast le_max_right 4 (Nat.ceil thresh))
  have h3 : (M₁ : ℝ) * (c : ℝ) ≤ (W.x_min : ℝ) := by exact_mod_cast hM1
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hS_ge : L₀ ≤ W.S := by
    by_contra hlt; push Not at hlt
    have h1 : (W.x_min : ℝ) ≤ C_wu * (c : ℝ) * ((L₀ + 1 : ℕ) : ℝ) ^ (10 : ℕ) :=
      hhtW.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : W.S + 1 ≤ L₀ + 1)) 10)
        (by positivity))
    dsimp only [thresh] at hM1_ge
    nlinarith [hCwu_pos]
  have hbig : C_wu ≤ ((W.S + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
    by_contra hlt; push Not at hlt
    have h2 : (W.x_min : ℝ) ≤ C_wu * (c : ℝ) * C_wu :=
      hhtW.trans (mul_le_mul_of_nonneg_left hlt.le (by positivity))
    have h3' : C_wu * C_wu * (c : ℝ) < (W.x_min : ℝ) := by
      dsimp only [thresh] at hM1_ge
      have hL0p : 0 ≤ C_wu * ((L₀ + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by positivity
      nlinarith [hM1_ge, h3, hc_p, hL0p]
    linarith
  have hstay : ∀ t ≤ W.S, 3 * c ≤ iterShortcutC c t W.x_min := fun t _ => hxm_ge3c.trans (W.hmin t)
  have hlb_asc := hwu_el W.S hS_ge W.x_min hxm_ge3c (by linarith) hstay
  have hS_sq : (W.S + 1 : ℕ) ≤ W.S ^ 2 := by nlinarith
  have h1 : (W.x_min : ℝ) / (c : ℝ) ≤ (W.S : ℝ) ^ (40 : ℕ) := by
    rw [div_le_iff₀ hc_p]
    have h2 : ((W.S + 1 : ℕ) : ℝ) ^ (20 : ℕ) ≤ (W.S : ℝ) ^ (40 : ℕ) := by
      have hsq := pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hS_sq : ((W.S + 1 : ℕ) : ℝ) ≤ ((W.S ^ 2 : ℕ) : ℝ)) 20
      push_cast at hsq; rw [← pow_mul] at hsq; exact_mod_cast hsq
    have hrw : ((W.S + 1 : ℕ) : ℝ) ^ (20 : ℕ) =
        ((W.S + 1 : ℕ) : ℝ) ^ (10 : ℕ) * ((W.S + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by rw [← pow_add]
    have h3' : (W.x_min : ℝ) ≤ (c : ℝ) * ((W.S + 1 : ℕ) : ℝ) ^ (20 : ℕ) := by
      rw [hrw]; nlinarith [hhtW, hbig, pow_nonneg (Nat.cast_nonneg (W.S + 1) : (0 : ℝ) ≤ (W.S + 1 : ℕ)) 10]
    exact h3'.trans ((mul_le_mul_of_nonneg_left h2 hc_p.le).trans_eq (mul_comm _ _))
  have hxm_pos : (0 : ℝ) < (W.x_min : ℝ) := by exact_mod_cast (by omega : 0 < W.x_min)
  have hlog_xc : Real.log ((W.x_min : ℝ) / (c : ℝ)) ≤ 40 * Real.log (W.S : ℝ) := by
    have hl := Real.log_le_log (div_pos hxm_pos hc_p) h1
    rwa [Real.log_pow, show ((40 : ℕ) : ℝ) = 40 by norm_num] at hl
  nlinarith [hlb_asc, hlog_xc, hs_pos]

/-- **Principal `#644` Bundle (`0` Axioms, Honest Scope).** -/
theorem odd_c_ascRun_ballot_exclusion_and_cycle_median_floor_core :
    (∃ C_wu : ℝ, 0 < C_wu ∧ ∀ {c : ℕ}, c % 2 = 1 → ∀ W : OddCShortcutCycleWitness c,
      (W.x_min : ℝ) ≤ C_wu * (c : ℝ) * ((W.S + 1 : ℕ) : ℝ) ^ (10 : ℕ)) ∧
    (∃ (C_wu C_rep : ℝ), 0 < C_wu ∧ 0 < C_rep ∧
      ∀ {c : ℕ}, 1 ≤ c → c % 2 = 1 → ∀ W : OddCShortcutCycleWitness c,
        ∀ {L : ℕ}, 1 ≤ L → L ≤ W.S →
          C_wu * (c : ℝ) * (L : ℝ) ^ (10 : ℕ) < 3 * (W.x_min : ℝ) →
          2 ^ L < 3 ^ onesTotal L (shortcutParityWordC c W.x_min) ∧
            (W.x_min : ℝ) / (C_rep * (L : ℝ) ^ (9 : ℕ)) <
              (iterShortcutC c L W.x_min : ℝ) - (W.x_min : ℝ)) ∧
    (∀ {c : ℕ} (W : OddCShortcutCycleWitness c),
      W.S / 2 ≤ ((Finset.range W.S).filter (fun t => W.S / 2 < iterShortcutC c t W.x_min)).card) ∧
    (∀ {c : ℕ}, 1 ≤ c → c % 2 = 1 → ∀ C₉ : ℝ, 0 < C₉ → ∀ s : ℝ, s < 1 / Real.log ascRunBase →
      ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
        3 * c ≤ x₀ →
        3 * (x₀ : ℝ) ≤ C₉ * (c : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        (∀ t ≤ L, 3 * c ≤ iterShortcutC c t x₀) →
        s * Real.log (L : ℝ) < (ascRunCount L (shortcutParityWordC c x₀) : ℝ)) ∧
    (∃ c_run : ℝ, 0 < c_run ∧
      ∀ {c : ℕ}, 1 ≤ c → c % 2 = 1 →
        ∃ M₁ : ℕ, 4 ≤ M₁ ∧ ∀ W : OddCShortcutCycleWitness c,
          M₁ * c ≤ W.x_min →
          c_run * Real.log ((W.x_min : ℝ) / (c : ℝ)) ≤
            (ascRunCount W.S (shortcutParityWordC c W.x_min) : ℝ)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨odd_c_cycle_wu_kappa9_height_bound,
   odd_c_cycle_forward_ballot_and_wu_repulsion,
   fun W => odd_c_cycle_half_elements_gt_half_S W,
   fun hc hco C₉ hC9 s hs => odd_c_wu_floor_log_ascRun_elimination hc hco C₉ hC9 s hs,
   odd_c_cycle_period_ascRun_log_floor,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.OddCAscRunBallotAndCycleMedianFloorCore

/- APAF Bioinformatics | OddCAscRunBallotAndCycleMedianFloorCore.lean | Approved | 2026-12-24 -/
