/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.ThreeAdicEntropyCalculusBase
import PostTaoBridge.ThreeAdicSimplexPinskerCore
import PostTaoBridge.FiniteCondEntropyCore
import PostTaoBridge.SyracuseKLRegularity

/-!
# Track A6 (Module 3A): Projective Top-Trit Gain, `pairCap3` Convolution Contraction, & `3^m` Shift

Establishes the single-trit entropy calculus needed for `projective_liftDiff_multiscale_pair_gain`:
1. `topTritGain`, `topTritDeficit`, `conv3`, weighted-fibre entropy identity, nonnegativity,
   `topTritDeficit_eq_syrUniformKL_sub`, and `liftDiff_l1_le_sqrt_six_topTritDeficit`;
2. `condEntropy3_mul_three_pow_push`: exact preservation of `topTritGain` / `topTritDeficit` under
   `x ↦ 3^m * x` scaling;
3. `topTritDeficit_conv3_le`: `topTritDeficit s (conv3 (s+1) μ ν) ≤ (1 - (1/8) * pairCap3) * topTritDeficit s μ`.
-/

namespace PostTaoBridge.ProjectiveTopTritBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.ThreeAdicEntropyCalculusBase
open PostTaoBridge.ThreeAdicSimplexPinskerCore
open PostTaoBridge.FiniteCondEntropyCore

noncomputable section

lemma base_neZero_three_pow (k : ℕ) : NeZero (3 ^ k) :=
  ⟨pow_ne_zero k (by decide)⟩

/-! ## 1. `topTritGain`, `topTritDeficit`, `conv3`, & Weighted-Fibre Representation -/

/-- Conditional entropy of the top trit at scale `s + 1` given bottom `s` trits. -/
def topTritGain (s : ℕ) (ν : ZMod (3 ^ (s + 1)) → ℝ) : ℝ :=
  condEntropy3 (s + 1) s (Nat.le_succ s) ν

/-- Top-trit entropy deficit `log 3 - H(X_{s+1} | X_s)`. -/
def topTritDeficit (s : ℕ) (ν : ZMod (3 ^ (s + 1)) → ℝ) : ℝ :=
  Real.log 3 - topTritGain s ν

/-- Additive group convolution on `ZMod (3^N)`. -/
def conv3 (N : ℕ) (μ ν : ZMod (3 ^ N) → ℝ) (w : ZMod (3 ^ N)) : ℝ :=
  ∑ x : ZMod (3 ^ N), μ x * ν (w - x)

lemma conv3_nonneg (N : ℕ) {μ ν : ZMod (3 ^ N) → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) (w : ZMod (3 ^ N)) :
    0 ≤ conv3 N μ ν w :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hν (w - x))

lemma conv3_sum_eq_one (N : ℕ) {μ ν : ZMod (3 ^ N) → ℝ}
    (hμ : ∑ x : ZMod (3 ^ N), μ x = 1) (hν : ∑ x : ZMod (3 ^ N), ν x = 1) :
    ∑ w : ZMod (3 ^ N), conv3 N μ ν w = 1 := by
  have := base_neZero_three_pow N
  unfold conv3
  rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod (3 ^ N), ∑ w : ZMod (3 ^ N), μ x * ν (w - x) = μ x := by
    intro x
    rw [← Finset.mul_sum]
    have hbij : ∑ w : ZMod (3 ^ N), ν (w - x) = ∑ y : ZMod (3 ^ N), ν y :=
      Fintype.sum_equiv (Equiv.subRight x) (fun w => ν (w - x)) ν (fun _ => rfl)
    rw [hbij, hν, mul_one]
  rw [Finset.sum_congr rfl fun x _ => hinner x, hμ]

/-- Conditional top-trit distribution on `Fin 3` over fibre `u : ZMod (3^s)`. -/
def fibreProb (s : ℕ) (ν : ZMod (3 ^ (s + 1)) → ℝ) (u : ZMod (3 ^ s)) (t : Fin 3) : ℝ :=
  let m := marginal3 (s + 1) s (Nat.le_succ s) ν u
  if m = 0 then 1 / 3 else ν (tritLift3 s u t) / m

lemma fibreProb_nonneg (s : ℕ) {ν : ZMod (3 ^ (s + 1)) → ℝ} (hν : ∀ w, 0 ≤ ν w)
    (u : ZMod (3 ^ s)) (t : Fin 3) : 0 ≤ fibreProb s ν u t := by
  unfold fibreProb
  have hm : 0 ≤ marginal3 (s + 1) s (Nat.le_succ s) ν u := by
    unfold marginal3
    exact Finset.sum_nonneg fun w _ => by split_ifs <;> [exact hν w; exact le_rfl]
  by_cases hm0 : marginal3 (s + 1) s (Nat.le_succ s) ν u = 0
  · simp [hm0]
  · simp [hm0, div_nonneg (hν _) hm]

lemma fibreProb_sum_eq_one (s : ℕ) {ν : ZMod (3 ^ (s + 1)) → ℝ} (u : ZMod (3 ^ s)) :
    ∑ t : Fin 3, fibreProb s ν u t = 1 := by
  unfold fibreProb
  by_cases hm0 : marginal3 (s + 1) s (Nat.le_succ s) ν u = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte]
    rw [← Finset.sum_div]
    have hm_eq : marginal3 (s + 1) s (Nat.le_succ s) ν u = ∑ t : Fin 3, ν (tritLift3 s u t) := by
      rw [marginal3_succ_tritLift3, Fin.sum_univ_three]
    rw [← hm_eq, div_self hm0]

private lemma fibre_entropy_contrib (s : ℕ) {ν : ZMod (3 ^ (s + 1)) → ℝ}
    (hν : ∀ w, 0 ≤ ν w) (u : ZMod (3 ^ s)) :
    (∑ t : Fin 3,
      if ν (tritLift3 s u t) = 0 then (0 : ℝ) else
        -(ν (tritLift3 s u t) * Real.log (ν (tritLift3 s u t)))) =
      (if marginal3 (s + 1) s (Nat.le_succ s) ν u = 0 then (0 : ℝ) else
        -(marginal3 (s + 1) s (Nat.le_succ s) ν u *
          Real.log (marginal3 (s + 1) s (Nat.le_succ s) ν u))) +
      marginal3 (s + 1) s (Nat.le_succ s) ν u * finEntropy (fibreProb s ν u) := by
  set m := marginal3 (s + 1) s (Nat.le_succ s) ν u
  have hm_eq : m = ∑ t : Fin 3, ν (tritLift3 s u t) := by
    rw [Fin.sum_univ_three]; exact marginal3_succ_tritLift3 s ν u
  by_cases hm0 : m = 0
  · have hzero : ∀ t : Fin 3, ν (tritLift3 s u t) = 0 := fun t => by
      have hle : ν (tritLift3 s u t) ≤ ∑ t' : Fin 3, ν (tritLift3 s u t') :=
        Finset.single_le_sum (fun x _ => hν (tritLift3 s u x)) (Finset.mem_univ t)
      linarith [hν (tritLift3 s u t)]
    simp [hm0, hzero]
  · have hm_pos : 0 < m := by
      have hm_nn : 0 ≤ m := by rw [hm_eq]; exact Finset.sum_nonneg fun t _ => hν _
      exact lt_of_le_of_ne hm_nn (Ne.symm hm0)
    simp only [hm0, ↓reduceIte]
    unfold finEntropy
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    have hpt : ∀ t : Fin 3,
        (if ν (tritLift3 s u t) = 0 then (0 : ℝ) else
          -(ν (tritLift3 s u t) * Real.log (ν (tritLift3 s u t)))) =
        -(ν (tritLift3 s u t) * Real.log m) +
        m * (-(if fibreProb s ν u t = 0 then (0 : ℝ) else
          fibreProb s ν u t * Real.log (fibreProb s ν u t))) := by
      intro t
      have hfp : fibreProb s ν u t = ν (tritLift3 s u t) / m := by
        unfold fibreProb; dsimp only; split_ifs with h <;> [exact absurd h hm0; rfl]
      rw [hfp]
      by_cases ht0 : ν (tritLift3 s u t) = 0
      · simp [ht0]
      · have hdiv0 : ν (tritLift3 s u t) / m ≠ 0 := div_ne_zero ht0 hm0
        simp only [ht0, hdiv0, ↓reduceIte]
        rw [Real.log_div ht0 hm0]
        field_simp [hm0]
        ring
    have hneg : ∀ t : Fin 3, -(ν (tritLift3 s u t) * Real.log m) =
        (-Real.log m) * ν (tritLift3 s u t) := fun t => by ring
    rw [Finset.sum_congr rfl fun t _ => hpt t, Finset.sum_add_distrib,
      Finset.sum_congr rfl fun t _ => hneg t, ← Finset.mul_sum, ← hm_eq]
    ring

theorem topTritGain_eq_weighted_fibre_entropy (s : ℕ) {ν : ZMod (3 ^ (s + 1)) → ℝ}
    (hν : ∀ w, 0 ≤ ν w) :
    topTritGain s ν =
      ∑ u : ZMod (3 ^ s),
        marginal3 (s + 1) s (Nat.le_succ s) ν u * finEntropy (fibreProb s ν u) := by
  have := base_neZero_three_pow s
  have := base_neZero_three_pow (s + 1)
  unfold topTritGain condEntropy3
  have hL : finEntropy ν =
      ∑ u : ZMod (3 ^ s), ∑ t : Fin 3,
        if ν (tritLift3 s u t) = 0 then (0 : ℝ) else
          -(ν (tritLift3 s u t) * Real.log (ν (tritLift3 s u t))) := by
    unfold finEntropy
    rw [← Finset.sum_neg_distrib]
    have hcongr : ∑ w : ZMod (3 ^ (s + 1)),
        -(if ν w = 0 then (0 : ℝ) else ν w * Real.log (ν w)) =
        ∑ w : ZMod (3 ^ (s + 1)),
          (if ν w = 0 then (0 : ℝ) else -(ν w * Real.log (ν w))) :=
      Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    rw [hcongr, sum_zmod_succ_eq_tritLift3 s
      (fun w => if ν w = 0 then (0 : ℝ) else -(ν w * Real.log (ν w)))]
    exact Finset.sum_congr rfl fun u _ =>
      (Fin.sum_univ_three (fun t : Fin 3 =>
        if ν (tritLift3 s u t) = 0 then (0 : ℝ) else
          -(ν (tritLift3 s u t) * Real.log (ν (tritLift3 s u t))))).symm
  have hR : finEntropy (marginal3 (s + 1) s (Nat.le_succ s) ν) =
      ∑ u : ZMod (3 ^ s),
        if marginal3 (s + 1) s (Nat.le_succ s) ν u = 0 then (0 : ℝ) else
          -(marginal3 (s + 1) s (Nat.le_succ s) ν u *
            Real.log (marginal3 (s + 1) s (Nat.le_succ s) ν u)) := by
    unfold finEntropy
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  rw [hL, hR]
  simp_rw [fibre_entropy_contrib s hν, Finset.sum_add_distrib]
  ring

private lemma finEntropy_fin3_nonneg (p : Fin 3 → ℝ) (hp_nn : ∀ t, 0 ≤ p t)
    (hp_sum : ∑ t : Fin 3, p t = 1) : 0 ≤ finEntropy p := by
  unfold finEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun t _ => ?_
  by_cases ht0 : p t = 0
  · simp [ht0]
  · simp only [ht0, ↓reduceIte]
    have ht_pos : 0 < p t := lt_of_le_of_ne (hp_nn t) (Ne.symm ht0)
    have ht_le1 : p t ≤ 1 := by
      rw [← hp_sum]; exact Finset.single_le_sum (fun x _ => hp_nn x) (Finset.mem_univ t)
    have hlog : Real.log (p t) ≤ 0 := Real.log_nonpos ht_pos.le ht_le1
    nlinarith

private lemma finEntropy_fin3_le_log_three (p : Fin 3 → ℝ) (hp_nn : ∀ t, 0 ≤ p t)
    (hp_sum : ∑ t : Fin 3, p t = 1) : finEntropy p ≤ Real.log 3 := by
  have hpt : ∀ t : Fin 3,
      (if p t = 0 then (0 : ℝ) else -(p t * Real.log (p t))) - p t * Real.log 3 ≤
        1 / 3 - p t := by
    intro t
    by_cases ht0 : p t = 0
    · simp [ht0]
    · simp only [ht0, ↓reduceIte]
      have ht_pos : 0 < p t := lt_of_le_of_ne (hp_nn t) (Ne.symm ht0)
      have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 / (3 * p t) by positivity)
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) ht_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (hp_nn t)
      rw [mul_neg, mul_add] at hmul
      have hrhs : p t * ((3 * p t)⁻¹ - 1) = 1 / 3 - p t := by field_simp [ht_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun t _ => hpt t
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, Finset.sum_sub_distrib,
    hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hent : ∑ t : Fin 3, (if p t = 0 then (0 : ℝ) else -(p t * Real.log (p t))) = finEntropy p := by
    unfold finEntropy; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  rw [hent] at hsum
  linarith [show (3 : ℝ) * (1 / 3 : ℝ) - 1 = 0 by norm_num]

lemma marginal3_sum_eq_one_of_prob {s k : ℕ} (hk : k ≤ s) {ν : ZMod (3 ^ s) → ℝ}
    (hν_sum : ∑ w : ZMod (3 ^ s), ν w = 1) :
    ∑ u : ZMod (3 ^ k), marginal3 s k hk ν u = 1 := by
  have := base_neZero_three_pow s
  have := base_neZero_three_pow k
  unfold marginal3
  rw [Finset.sum_comm]
  have hinner : ∀ w : ZMod (3 ^ s),
      (∑ u : ZMod (3 ^ k), if ZMod.castHom (Nat.pow_dvd_pow 3 hk) (ZMod (3 ^ k)) w = u then ν w else 0) =
        ν w := fun w => by
    refine Eq.trans (Finset.sum_eq_single (ZMod.castHom (Nat.pow_dvd_pow 3 hk) (ZMod (3 ^ k)) w)
      (fun u _ hu => by split_ifs with h <;> [exact absurd h (Ne.symm hu); rfl])
      (fun h => absurd (Finset.mem_univ _) h)) ?_
    split_ifs with h <;> [rfl; exact absurd rfl h]
  rw [Finset.sum_congr rfl fun w _ => hinner w, hν_sum]

theorem topTritDeficit_nonneg (s : ℕ) {ν : ZMod (3 ^ (s + 1)) → ℝ}
    (hν_nn : ∀ w, 0 ≤ ν w) (hν_sum : ∑ w : ZMod (3 ^ (s + 1)), ν w = 1) :
    0 ≤ topTritDeficit s ν := by
  have := base_neZero_three_pow s
  unfold topTritDeficit
  rw [topTritGain_eq_weighted_fibre_entropy s hν_nn]
  have hm_sum := marginal3_sum_eq_one_of_prob (Nat.le_succ s) hν_sum
  have hle : ∑ u : ZMod (3 ^ s),
      marginal3 (s + 1) s (Nat.le_succ s) ν u * finEntropy (fibreProb s ν u) ≤
      ∑ u : ZMod (3 ^ s), marginal3 (s + 1) s (Nat.le_succ s) ν u * Real.log 3 := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hm_nn : 0 ≤ marginal3 (s + 1) s (Nat.le_succ s) ν u := by
      unfold marginal3; exact Finset.sum_nonneg fun w _ => by split_ifs <;> [exact hν_nn w; exact le_rfl]
    exact mul_le_mul_of_nonneg_left
      (finEntropy_fin3_le_log_three _ (fibreProb_nonneg s hν_nn u) (fibreProb_sum_eq_one s u)) hm_nn
  rw [← Finset.sum_mul, hm_sum, one_mul] at hle
  linarith

theorem topTritDeficit_le_log_three (s : ℕ) {ν : ZMod (3 ^ (s + 1)) → ℝ}
    (hν_nn : ∀ w, 0 ≤ ν w) :
    topTritDeficit s ν ≤ Real.log 3 := by
  have := base_neZero_three_pow s
  unfold topTritDeficit
  rw [topTritGain_eq_weighted_fibre_entropy s hν_nn]
  have hgain_nn : 0 ≤ ∑ u : ZMod (3 ^ s),
      marginal3 (s + 1) s (Nat.le_succ s) ν u * finEntropy (fibreProb s ν u) := by
    refine Finset.sum_nonneg fun u _ => mul_nonneg ?_ ?_
    · unfold marginal3; exact Finset.sum_nonneg fun w _ => by split_ifs <;> [exact hν_nn w; exact le_rfl]
    · exact finEntropy_fin3_nonneg _ (fibreProb_nonneg s hν_nn u) (fibreProb_sum_eq_one s u)
  linarith

theorem topTritDeficit_eq_syrUniformKL_sub (s : ℕ) {ν : ZMod (3 ^ (s + 1)) → ℝ}
    (hν_sum : ∑ w : ZMod (3 ^ (s + 1)), ν w = 1) :
    topTritDeficit s ν =
      syrUniformKL (s + 1) ν - syrUniformKL s (marginal3 (s + 1) s (Nat.le_succ s) ν) := by
  have := base_neZero_three_pow s
  have := base_neZero_three_pow (s + 1)
  have hm_sum := marginal3_sum_eq_one_of_prob (Nat.le_succ s) hν_sum
  have hkl : ∀ (N : ℕ) (p : ZMod (3 ^ N) → ℝ), ∑ x : ZMod (3 ^ N), p x = 1 →
      syrUniformKL N p = (N : ℝ) * Real.log 3 - finEntropy p := by
    intro N p hp
    unfold syrUniformKL finEntropy
    have hpt : ∀ x : ZMod (3 ^ N),
        (if p x = 0 then (0 : ℝ) else p x * Real.log ((3 : ℝ) ^ N * p x)) =
        p x * ((N : ℝ) * Real.log 3) +
          (if p x = 0 then (0 : ℝ) else p x * Real.log (p x)) := by
      intro x
      by_cases hx0 : p x = 0
      · simp [hx0]
      · simp only [hx0, ↓reduceIte]
        rw [Real.log_mul (by positivity) hx0, Real.log_pow]
        ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]
    ring
  rw [hkl (s + 1) ν hν_sum, hkl s _ hm_sum]
  unfold topTritDeficit topTritGain condEntropy3
  push_cast
  ring

theorem liftDiff_l1_le_sqrt_six_topTritDeficit (s : ℕ) {ν : ZMod (3 ^ (s + 1)) → ℝ}
    (hν_nn : ∀ w, 0 ≤ ν w) (hν_sum : ∑ w : ZMod (3 ^ (s + 1)), ν w = 1) :
    ∑ w : ZMod (3 ^ (s + 1)),
      |ν w - (1 / 3 : ℝ) * marginal3 (s + 1) s (Nat.le_succ s) ν
        (projMod3Pow (s + 1) s (Nat.le_succ s) w)| ≤
      Real.sqrt (6 * topTritDeficit s ν) := by
  have := base_neZero_three_pow s
  have := base_neZero_three_pow (s + 1)
  let m := marginal3 (s + 1) s (Nat.le_succ s) ν
  have hm_nn : ∀ u, 0 ≤ m u := fun u => by
    unfold m marginal3; exact Finset.sum_nonneg fun w _ => by split_ifs <;> [exact hν_nn w; exact le_rfl]
  have hm_sum : ∑ u : ZMod (3 ^ s), m u = 1 := marginal3_sum_eq_one_of_prob (Nat.le_succ s) hν_sum
  rw [sum_zmod_succ_eq_tritLift3 s]
  have hfib_eq : ∀ u : ZMod (3 ^ s),
      ∑ t : Fin 3, |ν (tritLift3 s u t) - (1 / 3 : ℝ) * m (projMod3Pow (s + 1) s (Nat.le_succ s) (tritLift3 s u t))| =
      m u * ∑ t : Fin 3, |fibreProb s ν u t - 1 / 3| := by
    intro u
    simp_rw [projMod3Pow_tritLift3]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hm0 : m u = 0
    · have hzero : ν (tritLift3 s u t) = 0 := by
        have hm_eq : m u = ∑ x : Fin 3, ν (tritLift3 s u x) := by
          rw [Fin.sum_univ_three]; exact marginal3_succ_tritLift3 s ν u
        have hle : ν (tritLift3 s u t) ≤ m u := by
          rw [hm_eq]; exact Finset.single_le_sum (fun x _ => hν_nn (tritLift3 s u x)) (Finset.mem_univ t)
        linarith [hν_nn (tritLift3 s u t)]
      simp [hm0, hzero]
    · have hfp : fibreProb s ν u t = ν (tritLift3 s u t) / m u := by
        unfold fibreProb; dsimp only; split_ifs with h <;> [exact absurd h hm0; rfl]
      have habs : |m u| = m u := abs_of_pos (lt_of_le_of_ne (hm_nn u) (Ne.symm hm0))
      calc |ν (tritLift3 s u t) - (1 / 3 : ℝ) * m u|
          = |m u * (ν (tritLift3 s u t) / m u - 1 / 3)| := by
            congr 1; field_simp [hm0]
        _ = m u * |fibreProb s ν u t - 1 / 3| := by rw [abs_mul, habs, hfp]
  have hcongr_u : ∀ u : ZMod (3 ^ s),
      ((|ν (tritLift3 s u 0) - (1 / 3 : ℝ) * m (projMod3Pow (s + 1) s (Nat.le_succ s) (tritLift3 s u 0))| +
        |ν (tritLift3 s u 1) - (1 / 3 : ℝ) * m (projMod3Pow (s + 1) s (Nat.le_succ s) (tritLift3 s u 1))|) +
        |ν (tritLift3 s u 2) - (1 / 3 : ℝ) * m (projMod3Pow (s + 1) s (Nat.le_succ s) (tritLift3 s u 2))|) =
      m u * ∑ t : Fin 3, |fibreProb s ν u t - 1 / 3| := fun u => by
    rw [← Fin.sum_univ_three (fun t : Fin 3 =>
      |ν (tritLift3 s u t) - (1 / 3 : ℝ) * m (projMod3Pow (s + 1) s (Nat.le_succ s) (tritLift3 s u t))|)]
    exact hfib_eq u
  rw [Finset.sum_congr rfl fun u _ => hcongr_u u]
  have hpinsker : ∀ u : ZMod (3 ^ s),
      m u * ∑ t : Fin 3, |fibreProb s ν u t - 1 / 3| ≤
        m u * Real.sqrt (6 * (Real.log 3 - finEntropy (fibreProb s ν u))) := fun u =>
    mul_le_mul_of_nonneg_left
      (three_simplex_l1_le_sqrt_six_kl _ (fibreProb_nonneg s hν_nn u) (fibreProb_sum_eq_one s u))
      (hm_nn u)
  have hcs_sq : (∑ u : ZMod (3 ^ s),
      m u * Real.sqrt (6 * (Real.log 3 - finEntropy (fibreProb s ν u)))) ^ 2 ≤
      (∑ u : ZMod (3 ^ s), m u) *
        (∑ u : ZMod (3 ^ s), m u * (6 * (Real.log 3 - finEntropy (fibreProb s ν u)))) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (3 ^ s)))
      (fun u => Real.sqrt (m u))
      (fun u => Real.sqrt (m u) * Real.sqrt (6 * (Real.log 3 - finEntropy (fibreProb s ν u))))
    have hL : ∀ u : ZMod (3 ^ s), Real.sqrt (m u) * (Real.sqrt (m u) *
        Real.sqrt (6 * (Real.log 3 - finEntropy (fibreProb s ν u)))) =
        m u * Real.sqrt (6 * (Real.log 3 - finEntropy (fibreProb s ν u))) := fun u => by
      rw [← mul_assoc, Real.mul_self_sqrt (hm_nn u)]
    have hR1 : ∀ u : ZMod (3 ^ s), Real.sqrt (m u) ^ 2 = m u := fun u => Real.sq_sqrt (hm_nn u)
    have hR2 : ∀ u : ZMod (3 ^ s),
        (Real.sqrt (m u) * Real.sqrt (6 * (Real.log 3 - finEntropy (fibreProb s ν u)))) ^ 2 =
        m u * (6 * (Real.log 3 - finEntropy (fibreProb s ν u))) := fun u => by
      have hd : 0 ≤ Real.log 3 - finEntropy (fibreProb s ν u) :=
        sub_nonneg.mpr (finEntropy_fin3_le_log_three _ (fibreProb_nonneg s hν_nn u) (fibreProb_sum_eq_one s u))
      rw [mul_pow, Real.sq_sqrt (hm_nn u), Real.sq_sqrt (by positivity)]
    rw [Finset.sum_congr rfl (fun u _ => hL u), Finset.sum_congr rfl (fun u _ => hR1 u),
      Finset.sum_congr rfl (fun u _ => hR2 u)] at hcs
    exact hcs
  have hdef : ∑ u : ZMod (3 ^ s), m u * (6 * (Real.log 3 - finEntropy (fibreProb s ν u))) =
      6 * topTritDeficit s ν := by
    have hexp : ∀ u : ZMod (3 ^ s),
        m u * (6 * (Real.log 3 - finEntropy (fibreProb s ν u))) =
        6 * (m u * Real.log 3) - 6 * (m u * finEntropy (fibreProb s ν u)) := fun u => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hm_sum, one_mul]
    unfold topTritDeficit
    rw [topTritGain_eq_weighted_fibre_entropy s hν_nn]
    ring
  rw [hm_sum, one_mul, hdef] at hcs_sq
  have hsqrt : ∑ u : ZMod (3 ^ s),
      m u * Real.sqrt (6 * (Real.log 3 - finEntropy (fibreProb s ν u))) ≤
      Real.sqrt (6 * topTritDeficit s ν) :=
    (Real.le_sqrt_of_sq_le hcs_sq)
  exact (Finset.sum_le_sum fun u _ => hpinsker u).trans hsqrt

/-! ## 2. Exact `3^m` Trit-Shift Preservation (`condEntropy3_mul_three_pow_push`) -/

/-- Embedding `ZMod (3^(N - m)) → ZMod (3^N)` via `x ↦ 3^m * x`. -/
def mulThreePowEmb (N m : ℕ) (x : ZMod (3 ^ (N - m))) : ZMod (3 ^ N) :=
  ((3 ^ m * x.val : ℕ) : ZMod (3 ^ N))

lemma mulThreePowEmb_val {N m : ℕ} (hm : m ≤ N) (x : ZMod (3 ^ (N - m))) :
    (mulThreePowEmb N m x).val = 3 ^ m * x.val := by
  have := base_neZero_three_pow (N - m)
  have := base_neZero_three_pow N
  unfold mulThreePowEmb
  apply ZMod.val_natCast_of_lt
  have hlt : x.val < 3 ^ (N - m) := ZMod.val_lt x
  calc 3 ^ m * x.val < 3 ^ m * 3 ^ (N - m) := Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
    _ = 3 ^ (m + (N - m)) := (pow_add 3 m (N - m)).symm
    _ = 3 ^ N := by congr 1; omega

lemma mulThreePowEmb_inj {N m : ℕ} (hm : m ≤ N) :
    Function.Injective (mulThreePowEmb N m) := by
  intro x y heq
  have hval := congrArg ZMod.val heq
  rw [mulThreePowEmb_val hm x, mulThreePowEmb_val hm y] at hval
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hval)

lemma projMod3Pow_mulThreePowEmb {s m : ℕ} (hm : m ≤ s) (x : ZMod (3 ^ (s + 1 - m))) :
    projMod3Pow (s + 1) s (Nat.le_succ s) (mulThreePowEmb (s + 1) m x) =
      mulThreePowEmb s m (projMod3Pow (s + 1 - m) (s - m) (by omega) x) := by
  have := base_neZero_three_pow (s + 1)
  have := base_neZero_three_pow s
  have := base_neZero_three_pow (s + 1 - m)
  have := base_neZero_three_pow (s - m)
  unfold projMod3Pow mulThreePowEmb
  have hcastL : ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ s)) (ZMod (3 ^ s))
      ((3 ^ m * x.val : ℕ) : ZMod (3 ^ (s + 1))) = ((3 ^ m * x.val : ℕ) : ZMod (3 ^ s)) := by
    rw [map_natCast]
  have hproj_val : (ZMod.castHom (Nat.pow_dvd_pow 3 (show s - m ≤ s + 1 - m by omega))
      (ZMod (3 ^ (s - m))) x).val = x.val % 3 ^ (s - m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact ZMod.val_natCast (3 ^ (s - m)) x.val
  rw [hcastL, hproj_val, ZMod.natCast_eq_natCast_iff]
  have hdiv : 3 ^ s = 3 ^ m * 3 ^ (s - m) := by rw [← pow_add]; congr 1; omega
  rw [hdiv, Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3)))]

lemma marginal3_eq_pushLaw {s k : ℕ} (hk : k ≤ s) (ν : ZMod (3 ^ s) → ℝ) :
    marginal3 s k hk ν = pushLaw ν (projMod3Pow s k hk) := by
  ext u
  unfold marginal3 pushLaw projMod3Pow
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : ZMod.castHom (Nat.pow_dvd_pow 3 hk) (ZMod (3 ^ k)) w = u
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

theorem condEntropy3_mul_three_pow_push {s m : ℕ} (hm : m ≤ s)
    (ρ : ZMod (3 ^ (s + 1 - m)) → ℝ) :
    topTritGain s (pushLaw ρ (mulThreePowEmb (s + 1) m)) =
      finEntropy ρ - finEntropy (marginal3 (s + 1 - m) (s - m) (by omega) ρ) := by
  have := base_neZero_three_pow s
  have := base_neZero_three_pow (s + 1)
  have := base_neZero_three_pow (s - m)
  have := base_neZero_three_pow (s + 1 - m)
  unfold topTritGain condEntropy3
  have h1 : finEntropy (pushLaw ρ (mulThreePowEmb (s + 1) m)) = finEntropy ρ :=
    finEntropy_pushLaw_inj ρ (mulThreePowEmb (s + 1) m) (mulThreePowEmb_inj (by omega))
  have hmrg_eq : marginal3 (s + 1) s (Nat.le_succ s) (pushLaw ρ (mulThreePowEmb (s + 1) m)) =
      pushLaw (marginal3 (s + 1 - m) (s - m) (by omega) ρ) (mulThreePowEmb s m) := by
    rw [marginal3_eq_pushLaw, marginal3_eq_pushLaw, pushLaw_comp, pushLaw_comp]
    congr 1
    ext x
    exact projMod3Pow_mulThreePowEmb hm x
  have h2 : finEntropy (marginal3 (s + 1) s (Nat.le_succ s) (pushLaw ρ (mulThreePowEmb (s + 1) m))) =
      finEntropy (marginal3 (s + 1 - m) (s - m) (by omega) ρ) := by
    rw [hmrg_eq]
    exact finEntropy_pushLaw_inj _ (mulThreePowEmb s m) (mulThreePowEmb_inj hm)
  rw [h1, h2]

theorem pushLaw_mul_three_pow_eq_emb {N m : ℕ} (hm : m ≤ N) (ρ : ZMod (3 ^ N) → ℝ) :
    pushLaw ρ (fun z : ZMod (3 ^ N) => (3 : ZMod (3 ^ N)) ^ m * z) =
      pushLaw (marginal3 N (N - m) (Nat.sub_le N m) ρ) (mulThreePowEmb N m) := by
  have := base_neZero_three_pow N
  have := base_neZero_three_pow (N - m)
  rw [marginal3_eq_pushLaw, pushLaw_comp]
  congr 1
  ext z
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  conv_rhs => rw [← ZMod.natCast_zmod_val z]
  unfold mulThreePowEmb projMod3Pow
  have hcast : ((3 : ZMod (3 ^ N)) ^ m * (z.val : ZMod (3 ^ N))) =
      ((3 ^ m * z.val : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
  have hpv : (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.sub_le N m)) (ZMod (3 ^ (N - m)))
      (z.val : ZMod (3 ^ N))).val = z.val % 3 ^ (N - m) := by
    rw [map_natCast]; exact ZMod.val_natCast (3 ^ (N - m)) z.val
  rw [hcast, hpv, ZMod.natCast_eq_natCast_iff]
  let zv : ℕ := z.val
  change (3 ^ m * zv : ℕ) ≡ 3 ^ m * (zv % 3 ^ (N - m)) [MOD 3 ^ N]
  have hdiv : 3 ^ N = 3 ^ m * 3 ^ (N - m) := by rw [← pow_add]; congr 1; omega
  rw [hdiv, Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3)))]

/-- Direct `3^m` trit-shift preservation on `topTritDeficit` via `k + m` indexing. -/
theorem topTritDeficit_mul_three_pow_add (k m : ℕ) (ρ : ZMod (3 ^ (k + m + 1)) → ℝ) :
    topTritDeficit (k + m) (pushLaw ρ (fun z : ZMod (3 ^ (k + m + 1)) =>
      (3 : ZMod (3 ^ (k + m + 1))) ^ m * z)) =
      topTritDeficit k (marginal3 (k + m + 1) (k + 1) (by omega) ρ) := by
  have := base_neZero_three_pow (k + m + 1)
  have := base_neZero_three_pow (k + m)
  have := base_neZero_three_pow (k + 1)
  have := base_neZero_three_pow k
  let emb : ZMod (3 ^ (k + 1)) → ZMod (3 ^ (k + m + 1)) :=
    fun x => ((3 ^ m * x.val : ℕ) : ZMod (3 ^ (k + m + 1)))
  have hemb_val : ∀ x : ZMod (3 ^ (k + 1)), (emb x).val = 3 ^ m * x.val := by
    intro x
    apply ZMod.val_natCast_of_lt
    have hlt := ZMod.val_lt x
    calc 3 ^ m * x.val < 3 ^ m * 3 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
      _ = 3 ^ (k + m + 1) := by rw [← pow_add]; congr 1; omega
  have hemb_inj : Function.Injective emb := fun x y h => by
    have hv := congrArg ZMod.val h
    rw [hemb_val x, hemb_val y] at hv
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hv)
  have hpush_eq : pushLaw ρ (fun z : ZMod (3 ^ (k + m + 1)) =>
      (3 : ZMod (3 ^ (k + m + 1))) ^ m * z) =
      pushLaw (marginal3 (k + m + 1) (k + 1) (by omega) ρ) emb := by
    rw [marginal3_eq_pushLaw, pushLaw_comp]
    congr 1
    ext z
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    conv_rhs => rw [← ZMod.natCast_zmod_val z]
    have hcast : (3 : ZMod (3 ^ (k + m + 1))) ^ m * (z.val : ZMod (3 ^ (k + m + 1))) =
        ((3 ^ m * z.val : ℕ) : ZMod (3 ^ (k + m + 1))) := by push_cast; rfl
    have hpv : (projMod3Pow (k + m + 1) (k + 1) (by omega) (z.val : ZMod (3 ^ (k + m + 1)))).val =
        z.val % 3 ^ (k + 1) := by
      unfold projMod3Pow; rw [map_natCast]; exact ZMod.val_natCast (3 ^ (k + 1)) z.val
    dsimp [emb]
    rw [hcast, hpv, ZMod.natCast_eq_natCast_iff]
    let zv : ℕ := z.val
    change 3 ^ m * zv ≡ 3 ^ m * (zv % 3 ^ (k + 1)) [MOD 3 ^ (k + m + 1)]
    have hdiv : 3 ^ (k + m + 1) = 3 ^ m * 3 ^ (k + 1) := by rw [← pow_add]; congr 1; omega
    rw [hdiv, Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3)))]
  let emb' : ZMod (3 ^ k) → ZMod (3 ^ (k + m)) :=
    fun u => ((3 ^ m * u.val : ℕ) : ZMod (3 ^ (k + m)))
  have hemb'_val : ∀ u : ZMod (3 ^ k), (emb' u).val = 3 ^ m * u.val := by
    intro u
    apply ZMod.val_natCast_of_lt
    have hlt := ZMod.val_lt u
    calc 3 ^ m * u.val < 3 ^ m * 3 ^ k := Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
      _ = 3 ^ (k + m) := by rw [← pow_add]; congr 1; omega
  have hemb'_inj : Function.Injective emb' := fun u v h => by
    have hv := congrArg ZMod.val h
    rw [hemb'_val u, hemb'_val v] at hv
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hv)
  have hcomm : ∀ x : ZMod (3 ^ (k + 1)),
      projMod3Pow (k + m + 1) (k + m) (Nat.le_succ _) (emb x) =
        emb' (projMod3Pow (k + 1) k (Nat.le_succ k) x) := by
    intro x
    unfold projMod3Pow emb emb'
    rw [map_natCast]
    have hpv : (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) x).val =
        x.val % 3 ^ k := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
      exact ZMod.val_natCast (3 ^ k) x.val
    rw [hpv, ZMod.natCast_eq_natCast_iff]
    have hdiv : 3 ^ (k + m) = 3 ^ m * 3 ^ k := by rw [← pow_add]; congr 1; omega
    rw [hdiv, Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3)))]
  rw [hpush_eq]
  unfold topTritDeficit topTritGain condEntropy3
  have h1 := finEntropy_pushLaw_inj (marginal3 (k + m + 1) (k + 1) (by omega) ρ) emb hemb_inj
  have hmrg_eq : marginal3 (k + m + 1) (k + m) (Nat.le_succ _)
      (pushLaw (marginal3 (k + m + 1) (k + 1) (by omega) ρ) emb) =
      pushLaw (marginal3 (k + 1) k (Nat.le_succ k) (marginal3 (k + m + 1) (k + 1) (by omega) ρ)) emb' := by
    conv_lhs => rw [marginal3_eq_pushLaw, pushLaw_comp]
    conv_rhs => rw [marginal3_eq_pushLaw, pushLaw_comp]
    exact congrArg (pushLaw (marginal3 (k + m + 1) (k + 1) (by omega) ρ)) (funext hcomm)
  have h2 : finEntropy (marginal3 (k + m + 1) (k + m) (Nat.le_succ _)
      (pushLaw (marginal3 (k + m + 1) (k + 1) (by omega) ρ) emb)) =
      finEntropy (marginal3 (k + 1) k (Nat.le_succ k) (marginal3 (k + m + 1) (k + 1) (by omega) ρ)) := by
    rw [hmrg_eq]
    exact finEntropy_pushLaw_inj _ emb' hemb'_inj
  rw [h1, h2]


end
end PostTaoBridge.ProjectiveTopTritBase

/- APAF Bioinformatics | ProjectiveTopTritBase.lean | Approved | 2026-12-13 -/
