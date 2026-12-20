/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CentralBinomialAndAlphaBase

/-!
# Discrete Martingale Optional-Stopping Ballot Barrier (`#610` Base 2B)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) by pure
structural recursion on `n : ℕ`:
1. Optional-stopping martingale identities `stopE1_eq` (`E[S_{τ∧n}] = x`) and `stopE2_sub_var_eq`
   (`E[S_{τ∧n}^2] - p (1 - p) E[τ∧n] = x^2`).
2. `walkSurviveProb_le_const_div_sqrt`: for `1/4 ≤ p ≤ 3/4`, `N : ℕ`, and `0 ≤ x`,
   `walkSurviveProb p N x ≤ 200 * (x + 1) / √(N + 1)`.
3. `weighted_pos_paths_eq_walkSurviveProb`: exact `Finset.sum` bridge between Bernoulli path
   weights and `walkSurviveProb`.
-/

namespace CollatzAnalytic.DiscreteMartingaleBallotStoppingBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase

/-- Probability that a `±` drift random walk (`+1 - p` w.p. `p`, `-p` w.p. `1 - p`) stays `> 0`
for all steps `1..n` starting at `x`. -/
def walkSurviveProb (p : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x =>
      (if 0 < x + (1 - p) then p * walkSurviveProb p n (x + (1 - p)) else 0) +
      (if 0 < x - p then (1 - p) * walkSurviveProb p n (x - p) else 0)

/-- Optional-stopping first moment `E[S_{τ ∧ n}]` for stopping upon leaving `(0, M)`. -/
def stopE1 (p M : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x =>
      if x ≤ 0 ∨ M ≤ x then x
      else p * stopE1 p M n (x + (1 - p)) + (1 - p) * stopE1 p M n (x - p)

/-- Optional-stopping second moment `E[S_{τ ∧ n}^2]`. -/
def stopE2 (p M : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x ^ 2
  | n + 1, x =>
      if x ≤ 0 ∨ M ≤ x then x ^ 2
      else p * stopE2 p M n (x + (1 - p)) + (1 - p) * stopE2 p M n (x - p)

/-- Expected stopping time `E[τ ∧ n]`. -/
def stopET (p M : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x =>
      if x ≤ 0 ∨ M ≤ x then 0
      else 1 + p * stopET p M n (x + (1 - p)) + (1 - p) * stopET p M n (x - p)

/-- Probability of hitting `[M, ∞)` before `(-∞, 0]` within `n` steps. -/
def stopProbHi (p M : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if M ≤ x then 1 else 0
  | n + 1, x =>
      if x ≤ 0 then 0
      else if M ≤ x then 1
      else p * stopProbHi p M n (x + (1 - p)) + (1 - p) * stopProbHi p M n (x - p)

/-- Probability of staying strictly inside `(0, M)` for all `n` steps. -/
def stopProbMid (p M : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if x ≤ 0 ∨ M ≤ x then 0 else 1
  | n + 1, x =>
      if x ≤ 0 ∨ M ≤ x then 0
      else p * stopProbMid p M n (x + (1 - p)) + (1 - p) * stopProbMid p M n (x - p)

lemma walkSurviveProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m : ℕ, ∀ y : ℝ, walkSurviveProb p m y ≤ 1 := by
  intro m
  induction m with
  | zero => intro y; simp [walkSurviveProb]
  | succ m ihm =>
      intro y; unfold walkSurviveProb
      have ha : (if 0 < y + (1 - p) then p * walkSurviveProb p m (y + (1 - p)) else 0) ≤ p := by
        split_ifs
        · nlinarith only [ihm (y + (1 - p)), hp0]
        · exact hp0
      have hb : (if 0 < y - p then (1 - p) * walkSurviveProb p m (y - p) else 0) ≤ 1 - p := by
        split_ifs
        · nlinarith only [ihm (y - p), hp1]
        · linarith
      linarith

lemma stopE1_eq (p M : ℝ) : ∀ n : ℕ, ∀ x : ℝ, stopE1 p M n x = x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
      intro x; unfold stopE1
      split_ifs
      · rfl
      · rw [ih, ih]; ring

lemma stopE2_sub_var_eq (p M : ℝ) :
    ∀ n : ℕ, ∀ x : ℝ, stopE2 p M n x - p * (1 - p) * stopET p M n x = x ^ 2 := by
  intro n
  induction n with
  | zero => intro x; simp [stopE2, stopET]
  | succ n ih =>
      intro x; unfold stopE2 stopET
      split_ifs
      · ring
      · have h1 := ih (x + (1 - p))
        have h2 := ih (x - p)
        have hstep_sq : p * (x + (1 - p)) ^ 2 + (1 - p) * (x - p) ^ 2 - p * (1 - p) = x ^ 2 := by ring
        have hstep_lin : p * (stopE2 p M n (x + (1 - p)) - p * (1 - p) * stopET p M n (x + (1 - p))) +
            (1 - p) * (stopE2 p M n (x - p) - p * (1 - p) * stopET p M n (x - p)) =
            p * (x + (1 - p)) ^ 2 + (1 - p) * (x - p) ^ 2 := by rw [h1, h2]
        linarith

lemma stopProbHi_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : ℝ) :
    ∀ n : ℕ, ∀ x : ℝ, 0 ≤ stopProbHi p M n x := by
  intro n
  induction n with
  | zero => intro x; unfold stopProbHi; split_ifs <;> norm_num
  | succ n ih =>
      intro x; unfold stopProbHi; split_ifs
      · norm_num
      · norm_num
      · exact add_nonneg (mul_nonneg hp0 (ih _)) (mul_nonneg (by linarith) (ih _))

lemma stopProbMid_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : ℝ) :
    ∀ n : ℕ, ∀ x : ℝ, 0 ≤ stopProbMid p M n x := by
  intro n
  induction n with
  | zero => intro x; unfold stopProbMid; split_ifs <;> norm_num
  | succ n ih =>
      intro x; unfold stopProbMid; split_ifs
      · norm_num
      · exact add_nonneg (mul_nonneg hp0 (ih _)) (mul_nonneg (by linarith) (ih _))

lemma stopProbMid_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : ℝ) :
    ∀ n : ℕ, ∀ x : ℝ, stopProbMid p M n x ≤ 1 := by
  intro n
  induction n with
  | zero => intro x; unfold stopProbMid; split_ifs <;> norm_num
  | succ n ih =>
      intro x; unfold stopProbMid; split_ifs
      · norm_num
      · nlinarith only [ih (x + (1 - p)), ih (x - p), hp0, hp1]

lemma walkSurviveProb_le_hi_add_mid {p M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM : 0 < M) :
    ∀ n : ℕ, ∀ x : ℝ, 0 < x → walkSurviveProb p n x ≤ stopProbHi p M n x + stopProbMid p M n x := by
  intro n
  induction n with
  | zero =>
      intro x hx
      unfold walkSurviveProb stopProbHi stopProbMid
      by_cases hhi : M ≤ x
      · simp [hhi]
      · simp [hhi, not_le.mpr hx]
  | succ n ih =>
      intro x hx
      unfold walkSurviveProb stopProbHi stopProbMid
      by_cases hhi : M ≤ x
      · simp only [not_le.mpr hx, hhi, or_true, ↓reduceIte, add_zero]
        have ha : (if 0 < x + (1 - p) then p * walkSurviveProb p n (x + (1 - p)) else 0) ≤ p := by
          split_ifs
          · nlinarith only [walkSurviveProb_le_one hp0 hp1 n (x + (1 - p)), hp0]
          · exact hp0
        have hb : (if 0 < x - p then (1 - p) * walkSurviveProb p n (x - p) else 0) ≤ 1 - p := by
          split_ifs
          · nlinarith only [walkSurviveProb_le_one hp0 hp1 n (x - p), hp1]
          · linarith
        linarith
      · have hnot : ¬ (x ≤ 0 ∨ M ≤ x) := by push Not; exact ⟨hx, not_le.mp hhi⟩
        simp only [not_le.mpr hx, hhi, hnot, ↓reduceIte]
        have ha : (if 0 < x + (1 - p) then p * walkSurviveProb p n (x + (1 - p)) else 0) ≤
            p * (stopProbHi p M n (x + (1 - p)) + stopProbMid p M n (x + (1 - p))) := by
          split_ifs with hpos
          · exact mul_le_mul_of_nonneg_left (ih _ hpos) hp0
          · exact mul_nonneg hp0 (add_nonneg (stopProbHi_nonneg hp0 hp1 M n _)
              (stopProbMid_nonneg hp0 hp1 M n _))
        have hb : (if 0 < x - p then (1 - p) * walkSurviveProb p n (x - p) else 0) ≤
            (1 - p) * (stopProbHi p M n (x - p) + stopProbMid p M n (x - p)) := by
          split_ifs with hpos
          · exact mul_le_mul_of_nonneg_left (ih _ hpos) (by linarith)
          · exact mul_nonneg (by linarith) (add_nonneg (stopProbHi_nonneg hp0 hp1 M n _)
              (stopProbMid_nonneg hp0 hp1 M n _))
        have hlin : p * (stopProbHi p M n (x + (1 - p)) + stopProbMid p M n (x + (1 - p))) +
            (1 - p) * (stopProbHi p M n (x - p) + stopProbMid p M n (x - p)) =
            (p * stopProbHi p M n (x + (1 - p)) + (1 - p) * stopProbHi p M n (x - p)) +
            (p * stopProbMid p M n (x + (1 - p)) + (1 - p) * stopProbMid p M n (x - p)) := by ring
        calc (if 0 < x + (1 - p) then p * walkSurviveProb p n (x + (1 - p)) else 0) +
              (if 0 < x - p then (1 - p) * walkSurviveProb p n (x - p) else 0)
            ≤ p * (stopProbHi p M n (x + (1 - p)) + stopProbMid p M n (x + (1 - p))) +
              (1 - p) * (stopProbHi p M n (x - p) + stopProbMid p M n (x - p)) := add_le_add ha hb
          _ = _ := hlin

lemma stopE1_ge_mul_hi_sub {p M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM : 0 < M) :
    ∀ n : ℕ, ∀ x : ℝ, -p ≤ x → M * stopProbHi p M n x - p ≤ stopE1 p M n x := by
  intro n
  induction n with
  | zero =>
      intro x hx
      unfold stopProbHi stopE1
      split_ifs with hhi <;> linarith
  | succ n ih =>
      intro x hx
      unfold stopProbHi stopE1
      by_cases hlo : x ≤ 0
      · simp only [hlo, true_or, ↓reduceIte]; linarith
      · by_cases hhi : M ≤ x
        · simp only [hlo, hhi, or_true, ↓reduceIte]; linarith
        · have hnot : ¬ (x ≤ 0 ∨ M ≤ x) := by push Not; exact ⟨not_le.mp hlo, not_le.mp hhi⟩
          simp only [hlo, hhi, ↓reduceIte]
          have h1 := ih (x + (1 - p)) (by linarith)
          have h2 := ih (x - p) (by linarith)
          have hmul1 : p * (M * stopProbHi p M n (x + (1 - p)) - p) ≤ p * stopE1 p M n (x + (1 - p)) :=
            mul_le_mul_of_nonneg_left h1 hp0
          have hmul2 : (1 - p) * (M * stopProbHi p M n (x - p) - p) ≤ (1 - p) * stopE1 p M n (x - p) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
          have hlhs : M * (p * stopProbHi p M n (x + (1 - p)) + (1 - p) * stopProbHi p M n (x - p)) - p =
              p * (M * stopProbHi p M n (x + (1 - p)) - p) +
              (1 - p) * (M * stopProbHi p M n (x - p) - p) := by ring
          rw [hlhs]; exact add_le_add hmul1 hmul2

lemma stopE2_le_quad {p M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM : 0 < M) :
    ∀ n : ℕ, ∀ x : ℝ, -p ≤ x → x ≤ M + (1 - p) →
      stopE2 p M n x ≤
        (M + 1) ^ 2 * stopProbHi p M n x + M ^ 2 * stopProbMid p M n x + 1 := by
  intro n
  induction n with
  | zero =>
      intro x hxlo hxhi
      unfold stopE2 stopProbHi stopProbMid
      by_cases hhi : M ≤ x
      · simp only [hhi, or_true, ↓reduceIte, mul_one, mul_zero, add_zero]
        nlinarith only [hxhi, hhi, hp0, hM]
      · by_cases hlo : x ≤ 0
        · simp only [hlo, hhi, true_or, ↓reduceIte, mul_zero, add_zero, zero_add]
          nlinarith only [hxlo, hlo, hp0, hp1]
        · have h1 : x ^ 2 ≤ M ^ 2 := by nlinarith only [not_le.mp hlo, not_le.mp hhi]
          simp [hhi, hlo]; linarith
  | succ n ih =>
      intro x hxlo hxhi
      unfold stopE2 stopProbHi stopProbMid
      by_cases hlo : x ≤ 0
      · simp only [hlo, true_or, ↓reduceIte, mul_zero, add_zero, zero_add]
        nlinarith only [hxlo, hlo, hp0, hp1]
      · by_cases hhi : M ≤ x
        · simp only [hlo, hhi, or_true, ↓reduceIte, mul_one, mul_zero, add_zero]
          nlinarith only [hxhi, hhi, hp0, hM]
        · have hnot : ¬ (x ≤ 0 ∨ M ≤ x) := by push Not; exact ⟨not_le.mp hlo, not_le.mp hhi⟩
          simp only [hlo, hhi, ↓reduceIte]
          have h1 := ih (x + (1 - p)) (by linarith) (by linarith)
          have h2 := ih (x - p) (by linarith) (by linarith)
          have hm1 := mul_le_mul_of_nonneg_left h1 hp0
          have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - p)
          have hrhs : p * ((M + 1) ^ 2 * stopProbHi p M n (x + (1 - p)) + M ^ 2 * stopProbMid p M n (x + (1 - p)) + 1) +
              (1 - p) * ((M + 1) ^ 2 * stopProbHi p M n (x - p) + M ^ 2 * stopProbMid p M n (x - p) + 1) =
              (M + 1) ^ 2 * (p * stopProbHi p M n (x + (1 - p)) + (1 - p) * stopProbHi p M n (x - p)) +
              M ^ 2 * (p * stopProbMid p M n (x + (1 - p)) + (1 - p) * stopProbMid p M n (x - p)) + 1 := by ring
          calc p * stopE2 p M n (x + (1 - p)) + (1 - p) * stopE2 p M n (x - p)
              ≤ _ := add_le_add hm1 hm2
            _ = _ := hrhs

lemma mul_stopProbMid_le_stopET {p M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n : ℕ, ∀ x : ℝ, (n : ℝ) * stopProbMid p M n x ≤ stopET p M n x := by
  intro n
  induction n with
  | zero => intro x; simp [stopET]
  | succ n ih =>
      intro x; unfold stopProbMid stopET
      split_ifs
      · simp
      · have h1 := ih (x + (1 - p))
        have h2 := ih (x - p)
        have hm1 := stopProbMid_le_one hp0 hp1 M n (x + (1 - p))
        have hm2 := stopProbMid_le_one hp0 hp1 M n (x - p)
        push_cast; nlinarith only [h1, h2, hm1, hm2, hp0, hp1]

private lemma walkSurviveProb_pos_le {p : ℝ} (hp0 : (1 : ℝ) / 4 ≤ p) (hp1 : p ≤ (3 : ℝ) / 4)
    (N : ℕ) (x : ℝ) (hx : 0 < x) :
    walkSurviveProb p N x ≤ 20 * (x + 1) / Real.sqrt ((N : ℝ) + 1) := by
  by_cases hsmall : N < 100 ∨ Real.sqrt ((N : ℝ) + 1) ≤ 6 * x
  · rw [le_div_iff₀ (by positivity)]
    have hw := walkSurviveProb_le_one (p := p) (by linarith) (by linarith) N x
    rcases hsmall with hN | hbig
    · have hsq : Real.sqrt ((N : ℝ) + 1) ≤ 10 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by
          have : (N : ℝ) + 1 ≤ 100 := by exact_mod_cast (by omega : N + 1 ≤ 100)
          linarith⟩
      have hsq_le : walkSurviveProb p N x * Real.sqrt ((N : ℝ) + 1) ≤ 1 * 10 :=
        mul_le_mul hw hsq (Real.sqrt_nonneg _) zero_le_one
      linarith
    · have hmul : walkSurviveProb p N x * Real.sqrt ((N : ℝ) + 1) ≤ 1 * (6 * x) :=
        mul_le_mul hw hbig (Real.sqrt_nonneg _) zero_le_one
      linarith
  · push Not at hsmall
    rcases hsmall with ⟨hN100, hM_gt⟩
    set M : ℝ := Real.sqrt ((N : ℝ) + 1) / 6
    have hM_pos : 0 < M := by positivity
    have hx_lt_M : x < M := by
      have h6 : 6 * x < Real.sqrt ((N : ℝ) + 1) := hM_gt
      have hMeq : 6 * M = Real.sqrt ((N : ℝ) + 1) := by dsimp only [M]; ring
      linarith
    have hM_ge1 : (1 : ℝ) ≤ M := by
      have h10 : (10 : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 100 ≤ N + 1))
      have hMeq : 6 * M = Real.sqrt ((N : ℝ) + 1) := by dsimp only [M]; ring
      linarith
    have h1 := walkSurviveProb_le_hi_add_mid (p := p) (M := M) (by linarith) (by linarith) hM_pos N x hx
    have hhi : stopProbHi p M N x ≤ (x + 1) / M := by
      have he := stopE1_ge_mul_hi_sub (p := p) (M := M) (by linarith) (by linarith) hM_pos N x (by linarith)
      rw [stopE1_eq] at he
      rw [le_div_iff₀ hM_pos]; linarith
    have hmid : stopProbMid p M N x ≤ 2 * (x + 1) / M := by
      have he2_id := stopE2_sub_var_eq p M N x
      have he2_ub := stopE2_le_quad (p := p) (M := M) (by linarith) (by linarith) hM_pos N x (by linarith) (by linarith)
      have het := mul_stopProbMid_le_stopET (p := p) (M := M) (by linarith) (by linarith) N x
      have hvar_lb : (3 : ℝ) / 16 ≤ p * (1 - p) := by nlinarith only [hp0, hp1]
      have hN_ge : 30 * M ^ 2 ≤ (N : ℝ) := by
        have hsq : M ^ 2 = ((N : ℝ) + 1) / 36 := by
          dsimp only [M]; rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
        have hNr : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
        linarith
      have hleft : (3 : ℝ) / 16 * (30 * M ^ 2) * stopProbMid p M N x ≤
          p * (1 - p) * stopET p M N x := by
        have hnn := stopProbMid_nonneg (p := p) (by linarith) (by linarith) M N x
        have hv1 : (3 : ℝ) / 16 * (30 * M ^ 2) ≤ p * (1 - p) * (N : ℝ) :=
          mul_le_mul hvar_lb hN_ge (by positivity) (by nlinarith only [hp0, hp1])
        have h1m : (p * (1 - p) * (N : ℝ)) * stopProbMid p M N x ≤ p * (1 - p) * stopET p M N x := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left het (by nlinarith only [hp0, hp1])
        exact (mul_le_mul_of_nonneg_right hv1 hnn).trans h1m
      have hM1_sq : (M + 1) ^ 2 ≤ 4 * M ^ 2 := by nlinarith only [hM_ge1]
      have hhi_nn := stopProbHi_nonneg (p := p) (by linarith) (by linarith) M N x
      have hcomb : (9 : ℝ) / 2 * M ^ 2 * stopProbMid p M N x ≤
          4 * M ^ 2 * ((x + 1) / M) + 1 := by
        nlinarith only [hleft, he2_id, he2_ub, hM1_sq, hhi, hhi_nn, sq_nonneg x]
      have hfinal : M ^ 2 * stopProbMid p M N x ≤ 2 * M * (x + 1) := by
        have hfrac : 4 * M ^ 2 * ((x + 1) / M) = 4 * M * (x + 1) := by field_simp [hM_pos.ne']
        rw [hfrac] at hcomb
        nlinarith only [hcomb, hM_ge1, hx]
      rw [le_div_iff₀ hM_pos]; nlinarith only [hfinal, hM_pos]
    calc walkSurviveProb p N x
        ≤ stopProbHi p M N x + stopProbMid p M N x := h1
      _ ≤ (x + 1) / M + 2 * (x + 1) / M := add_le_add hhi hmid
      _ = 18 * (x + 1) / Real.sqrt ((N : ℝ) + 1) := by dsimp only [M]; ring
      _ ≤ 20 * (x + 1) / Real.sqrt ((N : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Discrete Martingale Ballot Barrier (`0` Axioms):**
For `1/4 ≤ p ≤ 3/4`, `N : ℕ`, and `0 ≤ x`,
`walkSurviveProb p N x ≤ 200 * (x + 1) / √(N + 1)`. -/
theorem walkSurviveProb_le_const_div_sqrt {p : ℝ} (hp0 : (1 : ℝ) / 4 ≤ p) (hp1 : p ≤ (3 : ℝ) / 4)
    (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    walkSurviveProb p N x ≤ 200 * (x + 1) / Real.sqrt ((N : ℝ) + 1) := by
  by_cases hpos : 0 < x
  · exact (walkSurviveProb_pos_le hp0 hp1 N x hpos).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hpos) hx
    subst hx0
    cases N with
    | zero => simp [walkSurviveProb]
    | succ N =>
        unfold walkSurviveProb
        have h1 : 0 < (0 : ℝ) + (1 - p) := by linarith
        have h2 : ¬ (0 < (0 : ℝ) - p) := by linarith
        rw [ite_eq_left h1, ite_eq_right h2, add_zero, zero_add]
        have hstep := walkSurviveProb_pos_le hp0 hp1 N (1 - p) (by linarith)
        have hsq : Real.sqrt (((N + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; linarith
        calc p * walkSurviveProb p N (1 - p)
            ≤ p * (20 * ((1 - p) + 1) / Real.sqrt ((N : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hstep (by linarith)
          _ ≤ 100 / Real.sqrt ((N : ℝ) + 1) := by
              have hnum : p * (20 * ((1 - p) + 1)) ≤ 100 := by nlinarith only [hp0, hp1]
              calc p * (20 * ((1 - p) + 1) / Real.sqrt ((N : ℝ) + 1))
                  = (p * (20 * ((1 - p) + 1))) / Real.sqrt ((N : ℝ) + 1) := by ring
                _ ≤ 100 / Real.sqrt ((N : ℝ) + 1) :=
                    div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ 200 * (0 + 1) / Real.sqrt (((N + 1 : ℕ) : ℝ) + 1) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith only [hsq]

/-- Exact `Finset.sum` bridge between Bernoulli path weights and `walkSurviveProb`. -/
theorem weighted_pos_paths_eq_walkSurviveProb (p : ℝ) :
    ∀ N : ℕ, ∀ x : ℝ,
      ∑ w ∈ (Finset.univ : Finset (Fin N → Bool)).filter
          (fun w => ∀ k : Fin N, 0 < x + (onesTotal (k.val + 1) (extWord N w) : ℝ) -
            p * ((k.val + 1 : ℕ) : ℝ)),
        p ^ finOnes N w * (1 - p) ^ (N - finOnes N w) = walkSurviveProb p N x := by
  intro N
  induction N with
  | zero => intro x; simp [walkSurviveProb, finOnes, onesTotal]
  | succ N ih =>
      intro x
      unfold walkSurviveProb
      set S := (Finset.univ : Finset (Fin (N + 1) → Bool)).filter
        (fun w => ∀ k : Fin (N + 1), 0 < x + (onesTotal (k.val + 1) (extWord (N + 1) w) : ℝ) -
          p * ((k.val + 1 : ℕ) : ℝ))
      have hpart := (Finset.sum_filter_add_sum_filter_not S (fun w => w 0 = true)
        (fun w => p ^ finOnes (N + 1) w * (1 - p) ^ (N + 1 - finOnes (N + 1) w))).symm
      rw [hpart]
      have hbranch : ∀ b : Bool,
          ∑ w ∈ S.filter (fun w => (w 0 = true) = (b = true)),
            p ^ finOnes (N + 1) w * (1 - p) ^ (N + 1 - finOnes (N + 1) w) =
          if 0 < x + (if b then 1 - p else -p) then
            (if b then p else 1 - p) * walkSurviveProb p N (x + (if b then 1 - p else -p))
          else 0 := fun b => by
        set x' := x + (if b then 1 - p else -p)
        set Sb := (Finset.univ : Finset (Fin N → Bool)).filter
          (fun u => ∀ k : Fin N, 0 < x' + (onesTotal (k.val + 1) (extWord N u) : ℝ) -
            p * ((k.val + 1 : ℕ) : ℝ))
        have hstep1 : ∀ u : Fin N → Bool,
            x + (onesTotal 1 (extWord (N + 1) (consWord b u)) : ℝ) - p * ((1 : ℕ) : ℝ) = x' := by
          intro u
          have h1 := onesTotal_extWord_cons_succ b u 0
          rw [show onesTotal 0 (extWord N u) = 0 from rfl, add_zero] at h1
          rw [h1]; dsimp only [x']; cases b <;> simp <;> ring
        have hstepk : ∀ (u : Fin N → Bool) (k : Fin N),
            x + (onesTotal (k.val + 1 + 1) (extWord (N + 1) (consWord b u)) : ℝ) -
              p * ((k.val + 1 + 1 : ℕ) : ℝ) =
            x' + (onesTotal (k.val + 1) (extWord N u) : ℝ) - p * ((k.val + 1 : ℕ) : ℝ) := by
          intro u k
          rw [onesTotal_extWord_cons_succ b u (k.val + 1)]
          dsimp only [x']
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; push_cast; ring
          · simp only [↓reduceIte]; push_cast; ring
        by_cases hx' : 0 < x'
        · rw [ite_eq_left hx']
          have heq_set : S.filter (fun w => (w 0 = true) = (b = true)) = Sb.image (consWord b) := by
            ext w
            have hsplit : w = consWord (w 0) (fun i => w i.succ) := by
              funext i; cases i using Fin.cases <;> rfl
            simp only [Finset.mem_filter, Finset.mem_image, Sb, S, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hw, hb⟩
              have hw0 : w 0 = b := by
                cases hw0' : w 0 <;> cases b <;> rw [hw0'] at hb <;> first | rfl | simp at hb
              refine ⟨fun i => w i.succ, fun k => ?_, by rw [← hw0, ← hsplit]⟩
              have hwk := hw ⟨k.val + 1, by omega⟩
              rw [hsplit, hw0] at hwk
              rw [← hstepk (fun i => w i.succ) k]
              exact hwk
            · rintro ⟨u, hu, rfl⟩
              refine ⟨fun k => ?_, by simp [consWord]⟩
              cases hk : k.val with
              | zero =>
                  have h0 := hx'
                  rw [← hstep1 u] at h0
                  simpa only [hk, Nat.zero_add] using h0
              | succ j =>
                  have hpos := hu ⟨j, by omega⟩
                  have h1 := hstepk u ⟨j, by omega⟩
                  have h2 : j + 1 + 1 = k.val + 1 := by omega
                  rw [h2] at h1
                  rw [← hk]; linarith
          rw [heq_set, Finset.sum_image (fun u₁ _ u₂ _ h => (consWord_inj h).2)]
          have hwt : ∀ u : Fin N → Bool,
              p ^ finOnes (N + 1) (consWord b u) * (1 - p) ^ (N + 1 - finOnes (N + 1) (consWord b u)) =
              (if b then p else 1 - p) * (p ^ finOnes N u * (1 - p) ^ (N - finOnes N u)) := by
            intro u
            have h1 : finOnes (N + 1) (consWord b u) = (if b then 1 else 0) + finOnes N u :=
              onesTotal_extWord_cons_succ b u N
            rw [h1]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
              have hle : finOnes N u ≤ N := finOnes_le N u
              rw [show N + 1 - finOnes N u = (N - finOnes N u) + 1 by omega, pow_succ]; ring
            · simp only [↓reduceIte]
              rw [show 1 + finOnes N u = finOnes N u + 1 by omega, pow_succ,
                show N + 1 - (finOnes N u + 1) = N - finOnes N u by omega]; ring
          simp_rw [hwt, ← Finset.mul_sum]
          rw [ih x']
        · rw [ite_eq_right hx']
          have hemp : S.filter (fun w => (w 0 = true) = (b = true)) = ∅ := by
            ext w; simp only [Finset.notMem_empty, iff_false]
            intro hw
            rcases Finset.mem_filter.mp hw with ⟨hwS, hb⟩
            have hw0 : w 0 = b := by cases hw0' : w 0 <;> cases b <;> simp_all
            have hsplit : w = consWord b (fun i => w i.succ) := by
              funext i; cases i using Fin.cases with
              | zero => exact hw0
              | succ j => rfl
            have h0 := (Finset.mem_filter.mp hwS).2 ⟨0, by omega⟩
            rw [hsplit] at h0
            exact hx' (by simpa only [Nat.zero_add, hstep1 (fun i => w i.succ)] using h0)
          rw [hemp, Finset.sum_empty]
      have ht := hbranch true
      have hf := hbranch false
      have hf_eq : S.filter (fun w => ¬ w 0 = true) = S.filter (fun w => (w 0 = true) = (false = true)) := by
        ext w; simp
      have ht_eq : S.filter (fun w => w 0 = true) = S.filter (fun w => (w 0 = true) = (true = true)) := by
        ext w; simp
      rw [ht_eq, ht, hf_eq, hf]
      simp [sub_eq_add_neg]

end

end CollatzAnalytic.DiscreteMartingaleBallotStoppingBase

/- APAF Bioinformatics | DiscreteMartingaleBallotStoppingBase.lean | Approved | 2026-12-20 -/
