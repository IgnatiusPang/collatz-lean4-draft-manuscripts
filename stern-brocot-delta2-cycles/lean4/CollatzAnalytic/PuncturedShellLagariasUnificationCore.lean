/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CarryActiveDensityBallotBridge
import CollatzAnalytic.LinearHorizonBallotDisjointnessCore

/-!
# Infinite-Horizon `3x - 1` Ballot Cone & Punctured-Shell Unification (`#565`)

Localises `+1` versus `-1` cycle asymmetry cleanly below `2^5 = 32`:
1. Every `3x - 1` forward minimum `x₀ ≥ 2` obeys exact telescoping
   `2^L * iterMinusShortcut L x₀ + wordC L w = 3^(onesTotal L w) * x₀` and stays inside
   `IsStrictBallotWord L w` for all `L : ℕ` to infinity without any Diophantine cutoff.
2. Below `32`, `decide` certifies that every `x ∈ [1, 32)` reaches `{1}` under `3x + 1` and
   reaches `{1, 5, 17}` in `≤ 10` steps under `3x - 1`, while both `5` and `17` are certified
   low-height forward minima.
3. Consequently, linear-horizon disjointness at `L = 21 * B` for `B ≥ 5`
   (`LinearHorizonMinusBallotDisjoint (fun B => 21 * B) 5`) unconditionally eliminates all
   divergent `3x - 1` orbits, all cycles with `x_min ≥ 32`, and sends every `n ≥ 1` into `{1, 5, 17}`.
-/

namespace CollatzAnalytic.PuncturedShellLagariasUnificationCore

open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CarryActiveDensityBallotBridge
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore

/-- Every `shortcutMinusStep` from `y ≥ 1` stays `≥ 1`. -/
theorem iterMinusShortcut_pos {x₀ : ℕ} (hx : 1 ≤ x₀) : ∀ t : ℕ, 1 ≤ iterMinusShortcut t x₀
  | 0 => hx
  | t + 1 => by
      rw [iterMinusShortcut_succ_right]
      have ht := iterMinusShortcut_pos hx t
      unfold shortcutMinusStep
      split_ifs <;> omega

/-- Exact block telescoping for `3x - 1` (`iterMinusShortcut`) along any orbit `x₀ ≥ 1`:
`2 ^ L * iterMinusShortcut L x₀ + wordC L w = 3 ^ onesTotal L w * x₀`. -/
theorem iterMinusShortcut_wordC_eq {x₀ : ℕ} (hx : 1 ≤ x₀) (L : ℕ) :
    let w : ℕ → Bool := fun k => (iterMinusShortcut k x₀ % 2 == 1)
    2 ^ L * iterMinusShortcut L x₀ + wordC L w = 3 ^ onesTotal L w * x₀ := by
  intro w
  induction L with
  | zero => simp [iterMinusShortcut, wordC, onesTotal]
  | succ L ih =>
      set y := iterMinusShortcut L x₀
      have hy1 : 1 ≤ y := iterMinusShortcut_pos hx L
      rw [onesTotal_succ, wordC_succ, iterMinusShortcut_succ_right]
      by_cases hodd : y % 2 = 1
      · have hwt : w L = true := by
          dsimp [w]
          change iterMinusShortcut L x₀ % 2 = 1 at hodd
          simp [hodd]
        have hs : 2 * shortcutMinusStep y + 1 = 3 * y := by
          unfold shortcutMinusStep
          simp only [hodd, ↓reduceIte]
          omega
        simp only [hwt, ↓reduceIte]
        calc
          2 ^ (L + 1) * shortcutMinusStep y + (3 * wordC L w + 2 ^ L)
              = 2 ^ L * (2 * shortcutMinusStep y + 1) + 3 * wordC L w := by
                rw [pow_succ]; ring
          _ = 2 ^ L * (3 * y) + 3 * wordC L w := by rw [hs]
          _ = 3 * (2 ^ L * y + wordC L w) := by ring
          _ = 3 * (3 ^ onesTotal L w * x₀) := by rw [ih]
          _ = 3 ^ (onesTotal L w + 1) * x₀ := by rw [pow_succ]; ring
      · have hev : y % 2 = 0 := by omega
        have hwf : w L = false := by
          dsimp [w]
          change iterMinusShortcut L x₀ % 2 = 0 at hev
          simp [hev]
        have hnot_odd : ¬ y % 2 = 1 := by omega
        have hs : 2 * shortcutMinusStep y = y := by
          unfold shortcutMinusStep
          simp only [hnot_odd, ↓reduceIte]
          omega
        simp only [hwf, Bool.false_eq_true, ↓reduceIte, add_zero]
        calc
          2 ^ (L + 1) * shortcutMinusStep y + wordC L w
              = 2 ^ L * (2 * shortcutMinusStep y) + wordC L w := by rw [pow_succ]; ring
          _ = 2 ^ L * y + wordC L w := by rw [hs]
          _ = 3 ^ onesTotal L w * x₀ := ih

private lemma forward_min_minus_is_odd {x₀ : ℕ} (hx : 2 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterMinusShortcut t x₀) : x₀ % 2 = 1 := by
  by_contra hne
  have hev : x₀ % 2 = 0 := by omega
  have h1 := hmin 1
  have hstep : iterMinusShortcut 1 x₀ = x₀ / 2 := by
    simp [iterMinusShortcut, shortcutMinusStep, hev]
  omega

lemma wordC_ge_one_of_w_zero {w : ℕ → Bool} (hw0 : w 0 = true) :
    ∀ L : ℕ, 1 ≤ L → 1 ≤ wordC L w
  | 0, hL => by omega
  | 1, _ => by
      rw [wordC_succ, hw0]
      simp [wordC]
  | L + 2, _ => by
      have ih := wordC_ge_one_of_w_zero hw0 (L + 1) (by omega)
      rw [wordC_succ]
      cases w (L + 1)
      · simpa using ih
      · simp only [↓reduceIte]
        have hmul : 1 ≤ 3 * wordC (L + 1) w := by omega
        exact le_trans hmul (Nat.le_add_right _ _)

/-- Every `3x - 1` forward minimum `x₀ ≥ 2` obeys `IsStrictBallotWord L` for ALL `L : ℕ` to infinity
without any Diophantine linear-form cutoff (`2 ^ t < 3 ^ onesTotal t w`). -/
theorem forward_min_minus_isStrictBallotWord {x₀ : ℕ} (hx : 2 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterMinusShortcut t x₀) (L : ℕ) :
    IsStrictBallotWord L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) := by
  set w : ℕ → Bool := fun k => (iterMinusShortcut k x₀ % 2 == 1)
  have hodd : x₀ % 2 = 1 := forward_min_minus_is_odd hx hmin
  have hw0 : w 0 = true := by
    dsimp [w]
    simp [iterMinusShortcut, hodd]
  intro t ht1 _htL
  have hx_pos : 1 ≤ x₀ := by omega
  have htel : 2 ^ t * iterMinusShortcut t x₀ + wordC t w = 3 ^ onesTotal t w * x₀ :=
    iterMinusShortcut_wordC_eq hx_pos t
  have hC1 : 1 ≤ wordC t w := wordC_ge_one_of_w_zero hw0 t ht1
  have hle_step : 2 ^ t * x₀ ≤ 2 ^ t * iterMinusShortcut t x₀ :=
    Nat.mul_le_mul_left _ (hmin t)
  have hmul_lt : 2 ^ t * x₀ < 3 ^ onesTotal t w * x₀ := by omega
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

theorem iterMinusShortcut_eleven_seventeen (k : ℕ) :
    iterMinusShortcut (11 * k) 17 = 17 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.mul_succ, iterMinusShortcut_add, ih]
      rfl

theorem seventeen_le_iterMinusShortcut_seventeen (t : ℕ) :
    17 ≤ iterMinusShortcut t 17 := by
  have ht : t = 11 * (t / 11) + t % 11 := (Nat.div_add_mod t 11).symm
  have hrem : ∀ r ∈ Finset.range 11, 17 ≤ iterMinusShortcut r 17 := by decide
  rw [ht, iterMinusShortcut_add, iterMinusShortcut_eleven_seventeen]
  exact hrem (t % 11) (Finset.mem_range.mpr (Nat.mod_lt t (by decide)))

private theorem low_height_plus_drop_lt_32 :
    ∀ x : ℕ, 2 ≤ x → x < 32 → ∃ t : ℕ, iterShortcut t x < x := by
  have hfast :
      ∀ x ∈ Finset.Ico 2 32, x ≠ 27 → x ≠ 31 → ∃ t ∈ Finset.range 11, iterShortcut t x < x := by
    decide
  intro x hx2 hx32
  by_cases h27 : x = 27
  · subst h27
    refine ⟨59, ?_⟩
    have h1 : iterShortcut 15 27 = 155 := by decide
    have h2 : iterShortcut 15 155 = 283 := by decide
    have h3 : iterShortcut 15 283 = 4616 := by decide
    have h4 : iterShortcut 14 4616 = 23 := by decide
    rw [show (59 : ℕ) = 15 + (15 + (15 + 14)) by norm_num,
      iterShortcut_add, h1, iterShortcut_add, h2, iterShortcut_add, h3, h4]
    decide
  · by_cases h31 : x = 31
    · subst h31
      refine ⟨56, ?_⟩
      have h1 : iterShortcut 15 31 = 175 := by decide
      have h2 : iterShortcut 15 175 = 319 := by decide
      have h3 : iterShortcut 15 319 = 577 := by decide
      have h4 : iterShortcut 11 577 = 23 := by decide
      rw [show (56 : ℕ) = 15 + (15 + (15 + 11)) by norm_num,
        iterShortcut_add, h1, iterShortcut_add, h2, iterShortcut_add, h3, h4]
      decide
    · obtain ⟨t, _, ht⟩ := hfast x (Finset.mem_Ico.mpr ⟨hx2, hx32⟩) h27 h31
      exact ⟨t, ht⟩

private theorem low_height_plus_reach_one_lt_32 :
    ∀ x : ℕ, 1 ≤ x → x < 32 → ∃ t : ℕ, iterShortcut t x = 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      intro hx1 hx32
      rcases eq_or_lt_of_le hx1 with rfl | hx2
      · exact ⟨0, rfl⟩
      · obtain ⟨t₁, ht₁⟩ := low_height_plus_drop_lt_32 x hx2 hx32
        obtain ⟨t₂, ht₂⟩ := ih (iterShortcut t₁ x) ht₁ (iterShortcut_pos hx1 t₁) (lt_trans ht₁ hx32)
        exact ⟨t₁ + t₂, by rw [iterShortcut_add, ht₂]⟩

private theorem low_height_minus_reaches_attractors_lt_32 :
    ∀ x : ℕ, 1 ≤ x → x < 32 →
      ∃ t : ℕ, t ≤ 10 ∧
        (iterMinusShortcut t x = 1 ∨ iterMinusShortcut t x = 5 ∨ iterMinusShortcut t x = 17) := by
  have hall :
      ∀ x ∈ Finset.Ico 1 32,
        ∃ t ∈ Finset.range 11,
          iterMinusShortcut t x = 1 ∨ iterMinusShortcut t x = 5 ∨ iterMinusShortcut t x = 17 := by
    decide
  intro x hx1 hx32
  obtain ⟨t, ht_mem, hres⟩ := hall x (Finset.mem_Ico.mpr ⟨hx1, hx32⟩)
  exact ⟨t, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem), hres⟩

/-- Linear-horizon modular disjointness for the `3x - 1` foil (`iterMinusShortcut`). -/
def LinearHorizonMinusBallotDisjoint (L_fn : ℕ → ℕ) (B₀ : ℕ) : Prop :=
  ∀ B : ℕ, B₀ ≤ B → ∀ x₀ : ℕ, 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
    ∀ w : ℕ → Bool, IsStrictBallotWord (L_fn B) w →
      ¬ ∃ y : ℕ, 1 ≤ y ∧
        2 ^ L_fn B * y + wordC (L_fn B) w = 3 ^ onesTotal (L_fn B) w * x₀

theorem minus_disjoint_implies_finite_stopping_time_above
    (hdisj : LinearHorizonMinusBallotDisjoint (fun B => 21 * B) 5)
    {x₀ : ℕ} (hx : 32 ≤ x₀) :
    ∃ t : ℕ, iterMinusShortcut t x₀ < x₀ := by
  by_contra hnot
  push Not at hnot
  have hx2 : 2 ≤ x₀ := by omega
  obtain ⟨B, hB5, hlo, hhi⟩ := exists_dyadic_shell_ge (by omega : 2 ^ 5 ≤ x₀)
  set w : ℕ → Bool := fun k => (iterMinusShortcut k x₀ % 2 == 1)
  have hstrict : IsStrictBallotWord (21 * B) w :=
    forward_min_minus_isStrictBallotWord hx2 hnot (21 * B)
  have hy1 : 1 ≤ iterMinusShortcut (21 * B) x₀ :=
    iterMinusShortcut_pos (by omega : 1 ≤ x₀) (21 * B)
  have htel := iterMinusShortcut_wordC_eq (by omega : 1 ≤ x₀) (21 * B)
  exact hdisj B hB5 x₀ hlo hhi w hstrict ⟨iterMinusShortcut (21 * B) x₀, hy1, htel⟩

/-- **Principal Declaration `#565` (Infinite-Horizon `3x - 1` Ballot Cone & Punctured-Shell Unification):**
Certifies the `B ≥ 5` (`32 = 2 ^ 5`) punctured-shell unification between `3x + 1` and `3x - 1`:
1. Every `3x - 1` forward minimum `x₀ ≥ 2` stays in `IsStrictBallotWord L` for all `L` to infinity.
2. On `[1, 32)`, every `x` reaches `1` under `3x + 1` and `{1, 5, 17}` in `≤ 10` steps under `3x - 1`,
   while `5` and `17` are certified low-height `3x - 1` forward minima.
3. Consequently `LinearHorizonMinusBallotDisjoint (fun B => 21 * B) 5` eliminates all divergent `3x - 1`
   orbits, all cycles with `x_min ≥ 32`, and sends every `n ≥ 1` into `{1, 5, 17}`. -/
theorem foil_minus_infinite_ballot_cone_and_lagarias_punctured_shell_unification :
    (∀ x₀ : ℕ, 2 ≤ x₀ → (∀ t : ℕ, x₀ ≤ iterMinusShortcut t x₀) →
      ∀ L : ℕ, IsStrictBallotWord L (fun k => (iterMinusShortcut k x₀ % 2 == 1))) ∧
    ((∀ x : ℕ, 1 ≤ x → x < 32 →
        (∃ t : ℕ, iterShortcut t x = 1) ∧
        (∃ t : ℕ, t ≤ 10 ∧
          (iterMinusShortcut t x = 1 ∨ iterMinusShortcut t x = 5 ∨ iterMinusShortcut t x = 17))) ∧
      (∀ t : ℕ, 5 ≤ iterMinusShortcut t 5 ∧ 17 ≤ iterMinusShortcut t 17)) ∧
    (LinearHorizonMinusBallotDisjoint (fun B => 21 * B) 5 →
      (∀ n : ℕ, 1 ≤ n → ¬ Filter.Tendsto (fun t : ℕ => iterMinusShortcut t n) Filter.atTop Filter.atTop) ∧
      (∀ S x_min : ℕ, 1 ≤ S → 32 ≤ x_min →
        iterMinusShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterMinusShortcut t x_min) → False) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ t : ℕ, iterMinusShortcut t n = 1 ∨ iterMinusShortcut t n = 5 ∨ iterMinusShortcut t n = 17)) := by
  refine ⟨fun x₀ hx hmin L => forward_min_minus_isStrictBallotWord hx hmin L,
    ⟨fun x hx1 hx32 => ⟨low_height_plus_reach_one_lt_32 x hx1 hx32,
        low_height_minus_reaches_attractors_lt_32 x hx1 hx32⟩,
      fun t => ⟨five_le_iterMinusShortcut_five t, seventeen_le_iterMinusShortcut_seventeen t⟩⟩,
    fun hdisj => ⟨?_, ?_, ?_⟩⟩
  · intro n hn hdiv
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hdiv 32)
    classical
    let P : ℕ → Prop := fun y => ∃ t : ℕ, N ≤ t ∧ iterMinusShortcut t n = y
    have hne : ∃ y : ℕ, P y := ⟨iterMinusShortcut N n, N, le_rfl, rfl⟩
    let x₀ := Nat.find hne
    obtain ⟨t₀, ht₀, hx₀_eq⟩ := Nat.find_spec hne
    have hx₀_ge : 32 ≤ x₀ := by
      dsimp only [x₀]
      rw [← hx₀_eq]
      exact hN t₀ ht₀
    have hx₀_min : ∀ t : ℕ, x₀ ≤ iterMinusShortcut t x₀ := by
      intro t
      apply Nat.find_min' hne
      refine ⟨t₀ + t, by omega, ?_⟩
      dsimp only [x₀]
      rw [iterMinusShortcut_add, hx₀_eq]
    obtain ⟨t₁, ht₁⟩ := minus_disjoint_implies_finite_stopping_time_above hdisj hx₀_ge
    exact absurd (hx₀_min t₁) (not_le_of_gt ht₁)
  · intro S x_min _hS hx _hcyc hmin
    obtain ⟨t, ht⟩ := minus_disjoint_implies_finite_stopping_time_above hdisj hx
    exact absurd (hmin t) (not_le_of_gt ht)
  · intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        by_cases hlt : n < 32
        · obtain ⟨t, _, ht⟩ := low_height_minus_reaches_attractors_lt_32 n hn hlt
          exact ⟨t, ht⟩
        · have hn32 : 32 ≤ n := by omega
          obtain ⟨t₁, ht₁⟩ := minus_disjoint_implies_finite_stopping_time_above hdisj hn32
          have hm1 : 1 ≤ iterMinusShortcut t₁ n := iterMinusShortcut_pos hn t₁
          obtain ⟨t₂, ht₂⟩ := ih (iterMinusShortcut t₁ n) ht₁ hm1
          refine ⟨t₁ + t₂, ?_⟩
          rw [iterMinusShortcut_add]
          exact ht₂

end CollatzAnalytic.PuncturedShellLagariasUnificationCore

-- APAF Bioinformatics | PuncturedShellLagariasUnificationCore.lean | Approved | 2026-12-18