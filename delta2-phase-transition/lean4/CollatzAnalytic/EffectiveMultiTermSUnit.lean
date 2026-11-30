import CollatzAnalytic.MultiTermSUnitCluster
import CollatzAnalytic.TwoLogMeasureSharp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Topology.Order.IntermediateValue

/-!
# Phase 62 Object #3 v2 & Object #5: Perron–Golden Cycle Root, `B-25`, Split-Scale `S`-Units & `B-26`

Formalizes:
1. **Polynomial Cycle Numerators (`wordCPoly3`, `wordCPolyX1`):**
   Unifies `wordC` (`eval 2 (wordCPoly3 H w) = wordC H w`) and `(X + 1)` binary telescoping
   (`eval 1 (wordCPolyX1 H w) = 2^(onesTotal H w) - 1`).
2. **Closed-Cycle `(2 - X)` Theorem & Barrier `B-25` (`ideal_span_two_sub_X_cycle_collapse`):**
   Proves in `Polynomial ℤ` that `Ideal.span {2 - X, (X + 1)^A - X^S} = Ideal.span {2 - X, 2^S - 3^A}`,
   showing that pure ring-quotient congruences modulo `(2 - X, (X + 1)^A - X^S)` add zero
   cycle obstructions beyond ordinary integer divisibility `D ∣ wordC S w`.
3. **Real Perron–Golden Cycle Root (`exists_perron_cycle_root_Ioo_one_two`):**
   Escapes `B-25` archimedeanly via IVT: for every `1 ≤ A`, `2 ≤ S` with `3^A < 2^S`, there
   exists `ρ ∈ (1, 2)` solving `(ρ + 1)^A = ρ^S`, specializing at `(1, 2)` to the Golden Ratio
   `(1 + √5) / 2` and forcing `(2 - ρ) * carry_eval ρ = wordCPolyX1_eval ρ > 0`.
4. **Object #5 (`EffectiveMultiTermSUnit`) & Barrier `B-26` (`corvaja_zannier_vanishing_subsum_barrier`):**
   Proves arbitrary-cluster-count split-scale cycle elimination (`effective_split_scale_multicluster_no_cycle`
   and unconditional `κ = 14` high-period version `effective_rhin_kappa14_split_scale_no_cycle`), paired
   with an infinite `{±1}`-coefficient multi-term `{2, 3}` family containing vanishing subsums
   whose `gcd` with `2^S - 3^A` equals `2^S - 3^A` identically (`B-26`).
-/

namespace CollatzAnalytic.EffectiveMultiTermSUnit

open scoped BigOperators
open Polynomial Real
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.InhomogeneousCycleElimination
open CollatzAnalytic.MultiTermSUnitCluster

/-! ### 1. Polynomial Word Numerators `wordCPoly3` & `wordCPolyX1` -/

/-- Polynomial cycle numerator `∑_{k < H, w k} 3^(onesAfter H w k) * X^k` (`eval 2 = wordC H w`). -/
noncomputable def wordCPoly3 (H : ℕ) (w : ℕ → Bool) : Polynomial ℤ :=
  ∑ k ∈ Finset.range H,
    if w k then (3 : Polynomial ℤ) ^ (onesAfter H w k) * Polynomial.X ^ k else 0

/-- Mixed Breuil–Kisin polynomial numerator `∑_{k < H, w k} (X + 1)^(onesAfter H w k) * X^k`. -/
noncomputable def wordCPolyX1 (H : ℕ) (w : ℕ → Bool) : Polynomial ℤ :=
  ∑ k ∈ Finset.range H,
    if w k then (Polynomial.X + 1) ^ (onesAfter H w k) * Polynomial.X ^ k else 0

lemma onesAfter_top_zero (t : ℕ) (w : ℕ → Bool) : onesAfter (t + 1) w t = 0 := by
  unfold onesAfter
  have hio : Finset.Ioo t (t + 1) = ∅ := by
    ext i
    simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
    omega
  simp [hio]

lemma wordCPoly3_succ (t : ℕ) (w : ℕ → Bool) :
    wordCPoly3 (t + 1) w =
      if w t then 3 * wordCPoly3 t w + Polynomial.X ^ t else wordCPoly3 t w := by
  unfold wordCPoly3
  rw [Finset.sum_range_succ]
  have htop := onesAfter_top_zero t w
  cases hwt : w t
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [htop, hwt, Bool.false_eq_true, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa]
    · rfl
  · simp only [↓reduceIte, htop, pow_zero, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [htop, hwt, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa, pow_succ']
      ring
    · simp

lemma wordCPolyX1_succ (t : ℕ) (w : ℕ → Bool) :
    wordCPolyX1 (t + 1) w =
      if w t then (Polynomial.X + 1) * wordCPolyX1 t w + Polynomial.X ^ t else wordCPolyX1 t w := by
  unfold wordCPolyX1
  rw [Finset.sum_range_succ]
  have htop := onesAfter_top_zero t w
  cases hwt : w t
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [htop, hwt, Bool.false_eq_true, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa]
    · rfl
  · simp only [↓reduceIte, htop, pow_zero, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [htop, hwt, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa, pow_succ']
      ring
    · simp

@[simp]
theorem eval_two_wordCPoly3 (H : ℕ) (w : ℕ → Bool) :
    (wordCPoly3 H w).eval 2 = (wordC H w : ℤ) := by
  induction H with
  | zero => simp [wordCPoly3, wordC]
  | succ t ih =>
    rw [wordCPoly3_succ, wordC_succ]
    cases hwt : w t <;> simp [ih]

@[simp]
theorem eval_one_wordCPolyX1 (H : ℕ) (w : ℕ → Bool) :
    (wordCPolyX1 H w).eval 1 = (2 : ℤ) ^ (onesTotal H w) - 1 := by
  induction H with
  | zero => simp [wordCPolyX1, onesTotal]
  | succ t ih =>
    rw [wordCPolyX1_succ, onesTotal_succ]
    cases hwt : w t
    · simp [ih]
    · simp only [↓reduceIte, eval_add, eval_mul, eval_X, eval_one, eval_pow, one_pow, ih]
      rw [pow_succ']
      ring

theorem eval₂_real_wordCPolyX1_pos {H : ℕ} (w : ℕ → Bool) (hA : 1 ≤ onesTotal H w)
    {ρ : ℝ} (hρ : 1 < ρ) :
    0 < (wordCPolyX1 H w).eval₂ (Int.castRingHom ℝ) ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hA_ne : Finset.Nonempty ((Finset.range H).filter fun k => w k = true) :=
    Finset.card_pos.mp (by simpa [onesTotal] using hA)
  obtain ⟨k₀, hk₀⟩ := hA_ne
  rw [Finset.mem_filter, Finset.mem_range] at hk₀
  unfold wordCPolyX1
  rw [← Polynomial.coe_eval₂RingHom, map_sum]
  have hk_term :
      0 < (Polynomial.eval₂RingHom (Int.castRingHom ℝ) ρ)
        (if w k₀ then (Polynomial.X + 1) ^ onesAfter H w k₀ * Polynomial.X ^ k₀ else 0) := by
    simp only [hk₀.2, ↓reduceIte, map_mul, map_pow, map_add, coe_eval₂RingHom,
      eval₂_X, eval₂_one]
    positivity
  have hall_nn : ∀ k ∈ Finset.range H,
      0 ≤ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) ρ)
        (if w k then (Polynomial.X + 1) ^ onesAfter H w k * Polynomial.X ^ k else 0) := by
    intro k _
    split_ifs
    · simp only [map_mul, map_pow, map_add, coe_eval₂RingHom, eval₂_X, eval₂_one]
      positivity
    · simp
  have hsplit := Finset.add_sum_erase (Finset.range H)
    (fun k => (Polynomial.eval₂RingHom (Int.castRingHom ℝ) ρ)
      (if w k then (Polynomial.X + 1) ^ onesAfter H w k * Polynomial.X ^ k else 0))
    (Finset.mem_range.mpr hk₀.1)
  have hrest_nn : 0 ≤ ∑ x ∈ (Finset.range H).erase k₀,
      (Polynomial.eval₂RingHom (Int.castRingHom ℝ) ρ)
        (if w x then (Polynomial.X + 1) ^ onesAfter H w x * Polynomial.X ^ x else 0) :=
    Finset.sum_nonneg fun k hk => hall_nn k (Finset.mem_of_mem_erase hk)
  linarith

/-! ### 2. Abstract Closed-Cycle Polynomial Identity, Barrier `B-25` & Perron–Golden Root -/

/-- Weighted `(2 - X)`-carry polynomial sum along `H` steps of a mixed word. -/
noncomputable def weightedMixedCarryPolyX1 (H : ℕ) (w : ℕ → Bool) (C : ℕ → Polynomial ℤ) :
    Polynomial ℤ :=
  ∑ t ∈ Finset.range H,
    if w t then (Polynomial.X + 1) ^ (onesAfter H w t) * Polynomial.X ^ t * C t else 0

lemma weightedMixedCarryPolyX1_succ (t : ℕ) (w : ℕ → Bool) (C : ℕ → Polynomial ℤ) :
    weightedMixedCarryPolyX1 (t + 1) w C =
      if w t then
        (Polynomial.X + 1) * weightedMixedCarryPolyX1 t w C + Polynomial.X ^ t * C t
      else weightedMixedCarryPolyX1 t w C := by
  unfold weightedMixedCarryPolyX1
  rw [Finset.sum_range_succ]
  have htop := onesAfter_top_zero t w
  cases hwt : w t
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [htop, hwt, Bool.false_eq_true, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa]
    · rfl
  · simp only [↓reduceIte, htop, pow_zero, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [htop, hwt, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa, pow_succ']
      ring
    · simp

/-- General `(X + 1, 2 - X)` mixed-word telescoping theorem over any polynomial orbit `(P, C)`. -/
theorem mixed_word_polynomial_eisenstein_gen (H : ℕ) (w : ℕ → Bool) (P C : ℕ → Polynomial ℤ)
    (hodd_step : ∀ t < H, w t = true →
      (Polynomial.X + 1) * P t + 1 - Polynomial.X * P (t + 1) = (2 - Polynomial.X) * C t)
    (heven_step : ∀ t < H, w t = false → P t = Polynomial.X * P (t + 1)) :
    (Polynomial.X + 1) ^ (onesTotal H w) * P 0 + wordCPolyX1 H w - Polynomial.X ^ H * P H =
      (2 - Polynomial.X) * weightedMixedCarryPolyX1 H w C := by
  induction H with
  | zero =>
    simp [onesTotal, wordCPolyX1, weightedMixedCarryPolyX1]
  | succ t ih =>
    have ih' := ih
      (fun k hk => hodd_step k (Nat.lt_succ_of_lt hk))
      (fun k hk => heven_step k (Nat.lt_succ_of_lt hk))
    rw [onesTotal_succ, wordCPolyX1_succ, weightedMixedCarryPolyX1_succ]
    cases hwt : w t
    · have hev := heven_step t (Nat.lt_succ_self t) hwt
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ]
      linear_combination ih' + Polynomial.X ^ t * hev
    · have hodd := hodd_step t (Nat.lt_succ_self t) hwt
      simp only [↓reduceIte, pow_succ]
      linear_combination (Polynomial.X + 1) * ih' + Polynomial.X ^ t * hodd

/-- **Closed-Cycle `(2 - X)` Polynomial Equation (`closed_cycle_polynomial_eisenstein_gen`):**
    whenever `P S = P 0`, `((X + 1)^A - X^S) * P 0 + wordCPolyX1 S w = (2 - X) * C_cycle`. -/
theorem closed_cycle_polynomial_eisenstein_gen (S : ℕ) (w : ℕ → Bool) (P C : ℕ → Polynomial ℤ)
    (hcyc : P S = P 0)
    (hodd_step : ∀ t < S, w t = true →
      (Polynomial.X + 1) * P t + 1 - Polynomial.X * P (t + 1) = (2 - Polynomial.X) * C t)
    (heven_step : ∀ t < S, w t = false → P t = Polynomial.X * P (t + 1)) :
    ((Polynomial.X + 1) ^ (onesTotal S w) - Polynomial.X ^ S) * P 0 + wordCPolyX1 S w =
      (2 - Polynomial.X) * weightedMixedCarryPolyX1 S w C := by
  have h := mixed_word_polynomial_eisenstein_gen S w P C hodd_step heven_step
  rw [hcyc] at h
  linear_combination h

/-- **Barrier `B-25` (`ideal_span_two_sub_X_cycle_collapse`):**
    in `Polynomial ℤ`, `Ideal.span {2 - X, (X + 1)^A - X^S} = Ideal.span {2 - X, 2^S - 3^A}`.
    Thus pure ideal-quotient congruences modulo `(2 - X, (X + 1)^A - X^S)` collapse completely to
    ordinary integer congruence `2^S - 3^A ∣ wordC S w` without order/archimedean positivity. -/
theorem ideal_span_two_sub_X_cycle_collapse (A S : ℕ) :
    Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
      (Polynomial.X + 1) ^ A - Polynomial.X ^ S} : Set (Polynomial ℤ)) =
    Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
      Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A)} : Set (Polynomial ℤ)) := by
  have hdiff :
      ((Polynomial.X + 1) ^ A - Polynomial.X ^ S) + Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
        ((Polynomial.X + 1) ^ A - (3 : Polynomial ℤ) ^ A) - (Polynomial.X ^ S - (2 : Polynomial ℤ) ^ S) := by
    simp only [map_sub, map_pow, map_ofNat]
    ring
  have hdvd1 : (2 - Polynomial.X) ∣ ((Polynomial.X + 1) ^ A - (3 : Polynomial ℤ) ^ A) := by
    have hs := sub_dvd_pow_sub_pow (Polynomial.X + 1) (3 : Polynomial ℤ) A
    have heq : (Polynomial.X + 1) - (3 : Polynomial ℤ) = -(2 - Polynomial.X) := by ring
    rw [heq] at hs
    exact neg_dvd.mp hs
  have hdvd2 : (2 - Polynomial.X) ∣ (Polynomial.X ^ S - (2 : Polynomial ℤ) ^ S) := by
    have hs := sub_dvd_pow_sub_pow Polynomial.X (2 : Polynomial ℤ) S
    have heq : Polynomial.X - (2 : Polynomial ℤ) = -(2 - Polynomial.X) := by ring
    rw [heq] at hs
    exact neg_dvd.mp hs
  obtain ⟨Q, hQ⟩ := dvd_sub hdvd1 hdvd2
  have hrel :
      (Polynomial.X + 1) ^ A - Polynomial.X ^ S + Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
        (2 - Polynomial.X) * Q := hdiff.trans hQ
  apply le_antisymm
  · rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · have hp1 : (2 - Polynomial.X) ∈
          Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
            Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A)} : Set (Polynomial ℤ)) :=
        Ideal.subset_span (by simp)
      have hp2 : Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ∈
          Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
            Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A)} : Set (Polynomial ℤ)) :=
        Ideal.subset_span (by simp)
      have hmem : (2 - Polynomial.X) * Q - Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ∈
          Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
            Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A)} : Set (Polynomial ℤ)) :=
        Ideal.sub_mem _ (Ideal.mul_mem_right Q _ hp1) hp2
      have heq : (Polynomial.X + 1) ^ A - Polynomial.X ^ S =
          (2 - Polynomial.X) * Q - Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A) := by
        linear_combination hrel
      rwa [heq]
  · rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · have hp1 : (2 - Polynomial.X) ∈
          Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
            (Polynomial.X + 1) ^ A - Polynomial.X ^ S} : Set (Polynomial ℤ)) :=
        Ideal.subset_span (by simp)
      have hp2 : (Polynomial.X + 1) ^ A - Polynomial.X ^ S ∈
          Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
            (Polynomial.X + 1) ^ A - Polynomial.X ^ S} : Set (Polynomial ℤ)) :=
        Ideal.subset_span (by simp)
      have hmem : (2 - Polynomial.X) * Q - ((Polynomial.X + 1) ^ A - Polynomial.X ^ S) ∈
          Ideal.span ({(2 : Polynomial ℤ) - Polynomial.X,
            (Polynomial.X + 1) ^ A - Polynomial.X ^ S} : Set (Polynomial ℤ)) :=
        Ideal.sub_mem _ (Ideal.mul_mem_right Q _ hp1) hp2
      have heq : Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
          (2 - Polynomial.X) * Q - ((Polynomial.X + 1) ^ A - Polynomial.X ^ S) := by
        linear_combination hrel
      rwa [heq]

/-- **Generalized Perron–Golden Cycle Root (`exists_perron_cycle_root_Ioo_one_two`):**
    for every `1 ≤ A`, `2 ≤ S` with `3^A < 2^S`, there exists `ρ ∈ Set.Ioo (1 : ℝ) 2` such that
    `(ρ + 1)^A = ρ^S`. Moreover, on any closed cycle `(P, C)` with `1 ≤ onesTotal S w`,
    `0 < (2 - ρ) * (C_cycle).eval₂ ℝ ρ = (wordCPolyX1 S w).eval₂ ℝ ρ`.
    At `(A, S) = (1, 2)`, `ρ` uniquely equals the Golden Ratio `(1 + √5) / 2`. -/
theorem exists_perron_cycle_root_Ioo_one_two (A S : ℕ) (hA : 1 ≤ A) (_hS : 2 ≤ S)
    (hratio : 3 ^ A < 2 ^ S) :
    ∃ ρ ∈ Set.Ioo (1 : ℝ) 2, (ρ + 1) ^ A = ρ ^ S := by
  let f : ℝ → ℝ := fun x => (x + 1) ^ A - x ^ S
  have hcont : Continuous f := ((continuous_id.add continuous_const).pow A).sub (continuous_id.pow S)
  have hf1 : 0 < f 1 := by
    dsimp [f]
    have h2A : (2 : ℝ) ≤ (2 : ℝ) ^ A := by
      have hpow : (2 : ℕ) ≤ 2 ^ A := by
        have : A = 1 + (A - 1) := by omega
        rw [this, Nat.pow_add, Nat.pow_one]
        exact Nat.le_mul_of_pos_right 2 (Nat.one_le_pow _ 2 (by decide))
      exact_mod_cast hpow
    rw [show (1 : ℝ) + 1 = 2 by norm_num, one_pow]
    linarith
  have hf2 : f 2 < 0 := by
    dsimp [f]
    have hr : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast hratio
    rw [show (2 : ℝ) + 1 = 3 by norm_num]
    linarith
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (f 2) (f 1) := ⟨le_of_lt hf2, le_of_lt hf1⟩
  have hivt := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn hzero_mem
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := hivt
  have hρ_ne1 : ρ ≠ 1 := fun h => by rw [h] at hρ_eq; linarith
  have hρ_ne2 : ρ ≠ 2 := fun h => by rw [h] at hρ_eq; linarith
  have hρ_lt : 1 < ρ := lt_of_le_of_ne hρ_mem.1 hρ_ne1.symm
  have hρ_gt : ρ < 2 := lt_of_le_of_ne hρ_mem.2 hρ_ne2
  refine ⟨ρ, ⟨hρ_lt, hρ_gt⟩, ?_⟩
  dsimp [f] at hρ_eq
  linarith

theorem perron_root_one_two_eq_goldenRatio {ρ : ℝ} (hρ : 1 < ρ) (heq : (ρ + 1) ^ 1 = ρ ^ 2) :
    ρ = (1 + Real.sqrt 5) / 2 := by
  have hsq : (2 * ρ - 1) ^ 2 = 5 := by
    have : ρ ^ 2 = ρ + 1 := by simpa using heq.symm
    nlinarith
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ 2 * ρ - 1 := by linarith
  have hsq_eq : (2 * ρ - 1) = Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  linarith

/-! ### 3. Object #5: Split-Scale Multi-Cluster Exclusion (`wordC`) & Barrier `B-26` -/

lemma onesAfterRuns_append (xs ys : List SUnitRunCluster) :
    onesAfterRuns (xs ++ ys) = onesAfterRuns xs + onesAfterRuns ys := by
  induction xs with
  | nil => simp [onesAfterRuns]
  | cons p xs ih =>
    rcases p with ⟨pos, a⟩
    simp only [List.cons_append, onesAfterRuns, ih]
    omega

lemma runClusterSUnitSum_append_last (front : List SUnitRunCluster) (pos_last a_last : ℕ) :
    runClusterSUnitSum (front ++ [(pos_last, a_last)]) =
      3 ^ a_last * runClusterSUnitSum front + 2 ^ pos_last * (3 ^ a_last - 2 ^ a_last) := by
  induction front with
  | nil =>
    simp [runClusterSUnitSum, onesAfterRuns]
  | cons p rest ih =>
    rcases p with ⟨pos, a⟩
    simp only [List.cons_append, runClusterSUnitSum, onesAfterRuns_append, onesAfterRuns, ih]
    have hadd : onesAfterRuns rest + (a_last + 0) = onesAfterRuns rest + a_last := by omega
    rw [hadd, pow_add]
    ring

/-- **Exact Split-Scale Top-Cluster `D`-Reduction Identity:**
    when a multi-cluster word ends with top `1`-run `(S - a_last, a_last)` (`a_last ≤ S`,
    `a_last ≤ A := onesAfterRuns (front ++ [(S - a_last, a_last)])`),
    `runClusterSUnitSum runs + D = 3^(a_last) * (runClusterSUnitSum front + 2^(S - a_last) - 3^(A - a_last))`. -/
theorem split_scale_top_cluster_identity (S A : ℕ) (front : List SUnitRunCluster)
    (a_last : ℕ) (ha_S : a_last ≤ S)
    (hA_eq : onesAfterRuns (front ++ [(S - a_last, a_last)]) = A) :
    (runClusterSUnitSum (front ++ [(S - a_last, a_last)]) : ℤ) + ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
      (3 : ℤ) ^ a_last *
        ((runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) - (3 : ℤ) ^ (A - a_last)) := by
  have hsum := runClusterSUnitSum_append_last front (S - a_last) a_last
  have hA_val : onesAfterRuns front + a_last = A := by
    simp [onesAfterRuns_append, onesAfterRuns] at hA_eq
    omega
  have ha_A : a_last ≤ A := by omega
  have h2le3 : 2 ^ a_last ≤ 3 ^ a_last := Nat.pow_le_pow_left (by decide) a_last
  have h2S : (2 : ℤ) ^ S = (2 : ℤ) ^ (S - a_last) * (2 : ℤ) ^ a_last := by
    rw [← pow_add, Nat.sub_add_cancel ha_S]
  have h3A : (3 : ℤ) ^ A = (3 : ℤ) ^ a_last * (3 : ℤ) ^ (A - a_last) := by
    rw [← pow_add, Nat.add_sub_cancel' ha_A]
  have hsumZ :
      (runClusterSUnitSum (front ++ [(S - a_last, a_last)]) : ℤ) =
        (3 : ℤ) ^ a_last * (runClusterSUnitSum front : ℤ) +
          (2 : ℤ) ^ (S - a_last) * ((3 : ℤ) ^ a_last - (2 : ℤ) ^ a_last) := by
    zify [h2le3] at hsum ⊢
    exact hsum
  rw [hsumZ, h2S, h3A]
  ring

private lemma positive_cycle_D_dvd_wordC {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool) (x : ℕ → ℕ)
    (_hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ) := by
  have hcyc : x S = x 0 := by simpa using hx_per 0
  have hblock := collatz_block_eq_wordC S w x (fun k _ => h_step k)
  rw [hcyc] at hblock
  have hz : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (x 0 : ℤ) = (wordC S w : ℤ) := by
    have hblockZ : (2 : ℤ) ^ S * (x 0 : ℤ) = (3 : ℤ) ^ onesTotal S w * (x 0 : ℤ) + (wordC S w : ℤ) := by
      exact_mod_cast hblock
    linarith
  exact ⟨(x 0 : ℤ), hz.symm⟩

private lemma two_pow_mod_three_ne_zero (n : ℕ) :
    2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
  induction n with
  | zero => left; decide
  | succ k ih => rw [pow_succ]; rcases ih with h | h <;> omega

/-- **Effective Split-Scale Multi-Cluster Cycle Exclusion (`effective_split_scale_runs_no_cycle` &
    `effective_split_scale_multicluster_no_cycle`):**
    for ANY cluster count in `front` and any `a_last ≤ S` (`wordC S w = runClusterSUnitSum (front ++ [(S - a_last, a_last)])`),
    if the reduced remainder `Δ := runClusterSUnitSum front + 2^(S - a_last) - 3^(A - a_last)` satisfies
    `Δ ≠ 0` and `|Δ| < 2^S - 3^A`, then `(2^S - 3^A) ∤ wordC S w` and **no positive `S`-periodic
    Collatz cycle exists** on `w`. -/
theorem effective_split_scale_runs_no_cycle {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (front : List SUnitRunCluster) (a_last : ℕ) (ha_S : a_last ≤ S)
    (hsum : wordC S w = runClusterSUnitSum (front ++ [(S - a_last, a_last)]))
    (hA_eq : onesAfterRuns (front ++ [(S - a_last, a_last)]) = onesTotal S w)
    (hΔ_ne : (runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
        (3 : ℤ) ^ (onesTotal S w - a_last) ≠ 0)
    (hΔ_lt : |(runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
        (3 : ℤ) ^ (onesTotal S w - a_last)| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) :
    ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False := by
  have hid := split_scale_top_cluster_identity S (onesTotal S w) front a_last ha_S hA_eq
  rw [← hsum] at hid
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  set Δ : ℤ := (runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
    (3 : ℤ) ^ (onesTotal S w - a_last)
  have hcop_nat : Nat.Coprime (2 ^ S - 3 ^ onesTotal S w) (3 ^ a_last) := by
    rcases Nat.eq_zero_or_pos (onesTotal S w) with h0 | hpos
    · have ha0 : a_last = 0 := by
        simp [onesAfterRuns_append, onesAfterRuns] at hA_eq
        omega
      rw [ha0, pow_zero]
      exact Nat.coprime_one_right _
    · have hc : Nat.Coprime (2 ^ S - 3 ^ onesTotal S w) (3 ^ 1) := by
        have h1 := coprime_diff_smooth hS hpos hratio 1 0
        simpa using h1
      have hcop3 : Nat.Coprime (2 ^ S - 3 ^ onesTotal S w) 3 :=
        (Nat.coprime_pow_right_iff (by decide : 0 < 1) _ _).mp hc
      exact hcop3.pow_right a_last
  have hnot : ¬ (D ∣ (wordC S w : ℤ)) := by
    intro hdvd
    have hdvd_mul : D ∣ (3 : ℤ) ^ a_last * Δ := by
      rw [← hid]
      exact dvd_add hdvd dvd_rfl
    have hcop_int : IsCoprime D ((3 : ℤ) ^ a_last) := by
      have hD_cast : (D : ℤ) = ((2 ^ S - 3 ^ onesTotal S w : ℕ) : ℤ) := by
        dsimp [D]
        exact (Int.ofNat_sub (le_of_lt hratio)).symm
      rw [hD_cast]
      exact (Int.isCoprime_iff_nat_coprime.mpr hcop_nat)
    have hdvd_Δ : D ∣ Δ := hcop_int.dvd_of_dvd_mul_left hdvd_mul
    have hD_le : D ≤ |Δ| := by
      have hDpos : 0 < D := by dsimp [D]; exact Int.sub_pos.mpr (by exact_mod_cast hratio)
      rcases hdvd_Δ with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun hz => by subst hz; simp at hq; exact hΔ_ne hq
      have hq_abs : 1 ≤ |q| := Int.one_le_abs hq_ne
      calc
        D = D * 1 := (mul_one D).symm
        _ ≤ D * |q| := mul_le_mul_of_nonneg_left hq_abs (le_of_lt hDpos)
        _ = |D * q| := by rw [abs_mul, abs_of_pos hDpos]
        _ = |Δ| := by rw [← hq]
    omega
  refine ⟨hnot, fun x hxpos hxper hstep => ?_⟩
  exact hnot (positive_cycle_D_dvd_wordC hS w x hxpos hxper hstep)

/-- **Effective Split-Scale Multi-Cluster Cycle Exclusion (`effective_split_scale_multicluster_no_cycle`):**
    exact wrapper via `extractOneRuns S w = front ++ [(S - a_last, a_last)]`. -/
theorem effective_split_scale_multicluster_no_cycle {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (front : List SUnitRunCluster) (a_last : ℕ) (ha_S : a_last ≤ S)
    (hruns : extractOneRuns S w = front ++ [(S - a_last, a_last)])
    (hΔ_ne : (runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
        (3 : ℤ) ^ (onesTotal S w - a_last) ≠ 0)
    (hΔ_lt : |(runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
        (3 : ℤ) ^ (onesTotal S w - a_last)| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) :
    ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False := by
  have hcomp := wordC_eq_runClusterSUnitSum S w
  have hsum : wordC S w = runClusterSUnitSum (front ++ [(S - a_last, a_last)]) := by
    rw [← hruns]; exact hcomp.1
  have hA_eq : onesAfterRuns (front ++ [(S - a_last, a_last)]) = onesTotal S w := by
    rw [← hruns]; exact hcomp.2
  exact effective_split_scale_runs_no_cycle hS w hratio front a_last ha_S hsum hA_eq hΔ_ne hΔ_lt

set_option exponentiation.threshold 30000 in
/-- **Unconditional `κ = 14` High-Period Split-Scale Exclusion (`effective_rhin_kappa14_split_scale_no_cycle`):**
    for ANY `11801 ≤ A := onesTotal S w` (`3^A < 2^S`) and arbitrary cluster count in `front`,
    discharges `|Δ| < 2^S - 3^A` directly from `CollatzAnalytic.scaledRhinForm23_kappa14`. -/
theorem effective_rhin_kappa14_split_scale_no_cycle {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (hA11801 : 11801 ≤ onesTotal S w) (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (front : List SUnitRunCluster) (a_last : ℕ) (ha_S : a_last ≤ S)
    (hruns : extractOneRuns S w = front ++ [(S - a_last, a_last)])
    (hΔ_ne : (runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
        (3 : ℤ) ^ (onesTotal S w - a_last) ≠ 0)
    (hΔ_scale :
      |(runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
          (3 : ℤ) ^ (onesTotal S w - a_last)| *
        ((11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14) < (3 : ℤ) ^ onesTotal S w) :
    ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False := by
  have hrhin := scaledRhinForm23_kappa14 (onesTotal S w) S hA11801 hratio
  have hrhinZ : (3 : ℤ) ^ onesTotal S w ≤
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * ((11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14) := by
    have hnat : 3 ^ onesTotal S w ≤ (2 ^ S - 3 ^ onesTotal S w) * (11801 ^ 22890 * S ^ 14) := hrhin
    zify [le_of_lt hratio] at hnat
    simpa [mul_assoc] using hnat
  have hKpos : (0 : ℤ) < (11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14 := by
    have : 1 ≤ S := hS
    positivity
  set Δ : ℤ := (runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
    (3 : ℤ) ^ (onesTotal S w - a_last)
  have hΔ_lt : |Δ| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w := by
    nlinarith
  exact effective_split_scale_multicluster_no_cycle hS w hratio front a_last ha_S hruns hΔ_ne hΔ_lt

/-- **3-Cluster Split-Scale Non-Vacuity Witness:**
    `w7` (`[1, 0, 1, 0, 0, 1, 1]`, `S = 7, A = 4, D = 47`) has 3 clusters `[(0, 1), (2, 1), (5, 2)]`
    with reduced remainder `Δ = 30` (`0 < 30 < 47`), unconditionally proving no positive cycle exists. -/
private def w7_split (k : ℕ) : Bool := decide (k = 0 ∨ k = 2 ∨ k = 5 ∨ k = 6)

private def onesTotalFast : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, w => (if w 0 then 1 else 0) + onesTotalFast n (fun k => w (k + 1))

private lemma onesTotalFast_eq (n : ℕ) (w : ℕ → Bool) :
    onesTotalFast n w = onesTotal n w := by
  induction n generalizing w with
  | zero => simp [onesTotalFast, onesTotal]
  | succ n ih =>
    rw [onesTotalFast, ih (fun k => w (k + 1))]
    unfold onesTotal
    rw [Finset.range_add_one]
    have hbij : ((Finset.range (n + 1)).filter (fun i => w i = true)).card =
        (if w 0 then 1 else 0) +
          ((Finset.range n).filter (fun k => w (k + 1) = true)).card := by
      have hpart : Finset.range (n + 1) = insert 0 ((Finset.range n).image Nat.succ) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hi
          cases i with
          | zero => left; rfl
          | succ j => right; exact ⟨j, by omega, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega
      rw [hpart, Finset.filter_insert]
      have h0_not : 0 ∉ (((Finset.range n).image Nat.succ).filter fun i => w i = true) := by
        simp only [Finset.mem_filter, Finset.mem_image, not_and]
        rintro ⟨j, _, hj⟩
        omega
      have hshift :
          (((Finset.range n).image Nat.succ).filter fun i => w i = true).card =
            ((Finset.range n).filter fun k => w (k + 1) = true).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
      cases h0 : w 0
      · simp [hshift]
      · simp [Finset.card_insert_of_notMem h0_not, hshift, Nat.add_comm]
    rw [Finset.range_add_one] at hbij
    exact hbij.symm

private def wordCFast : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, w =>
      2 * wordCFast n (fun k => w (k + 1)) + (if w 0 then 3 ^ onesTotalFast n (fun k => w (k + 1)) else 0)

private lemma wordCFast_eq (n : ℕ) (w : ℕ → Bool) :
    wordCFast n w = wordC n w := by
  induction n generalizing w with
  | zero => simp [wordCFast, wordC]
  | succ n ih =>
    rw [wordCFast, ih (fun k => w (k + 1)), onesTotalFast_eq]
    exact (wordC_succ_left n w).symm

example :
    wordC 7 w7_split = runClusterSUnitSum ([(0, 1), (2, 1)] ++ [(7 - 2, 2)]) ∧
    onesTotal 7 w7_split = 4 ∧
    3 ^ onesTotal 7 w7_split < 2 ^ 7 ∧
    ¬ (((2 : ℤ) ^ 7 - (3 : ℤ) ^ onesTotal 7 w7_split) ∣ (wordC 7 w7_split : ℤ)) := by
  have hwc : wordC 7 w7_split = 223 := by
    rw [← wordCFast_eq]
    decide
  have hrun : runClusterSUnitSum ([(0, 1), (2, 1)] ++ [(7 - 2, 2)]) = 223 := by decide
  have hsum : wordC 7 w7_split = runClusterSUnitSum ([(0, 1), (2, 1)] ++ [(7 - 2, 2)]) :=
    hwc.trans hrun.symm
  have hA : onesTotal 7 w7_split = 4 := by
    rw [← onesTotalFast_eq]
    decide
  have hA_eq : onesAfterRuns ([(0, 1), (2, 1)] ++ [(7 - 2, 2)]) = onesTotal 7 w7_split := by
    rw [hA]; decide
  have hrat : 3 ^ onesTotal 7 w7_split < 2 ^ 7 := by rw [hA]; decide
  have hexcl := effective_split_scale_runs_no_cycle (S := 7) (by decide) w7_split hrat
    [(0, 1), (2, 1)] 2 (by decide) hsum hA_eq (by rw [hA]; decide) (by rw [hA]; decide)
  exact ⟨hsum, hA, hrat, hexcl.1⟩

/-- Signed `{2, 3}` `S`-unit monomial `(c, a, b)` denoting `c * 2^a * 3^b`. -/
abbrev SignedSUnitTerm := ℤ × ℕ × ℕ

def evalSUnitTerm (t : SignedSUnitTerm) : ℤ :=
  t.1 * (2 : ℤ) ^ t.2.1 * (3 : ℤ) ^ t.2.2

def evalSUnitSum (L : List SignedSUnitTerm) : ℤ :=
  (L.map evalSUnitTerm).sum

/-- `L` contains a non-empty vanishing subsum of strictly smaller length. -/
def HasVanishingSubsum (L : List SignedSUnitTerm) : Prop :=
  ∃ sub : List SignedSUnitTerm, sub.Sublist L ∧ 0 < sub.length ∧ sub.length < L.length ∧
    evalSUnitSum sub = 0

private def czVanBlocks (S : ℕ) : ℕ → List SignedSUnitTerm
  | 0 => []
  | K + 1 =>
    czVanBlocks S K ++
      [(1, S + 4 * K + 1, 2), (-1, S + 4 * K + 4, 0), (-1, S + 4 * K + 1, 0)]

/-- Parametric Corvaja–Zannier family `czFamily S A K` of length `3 * K + 2` summing to `2^S - 3^A`
    while embedding `K` distinct `{±1}`-coefficient vanishing subsums (`2^(S+4j+1)*(3^2 - 2^3 - 1) = 0`). -/
def czFamily (S A K : ℕ) : List SignedSUnitTerm :=
  [(1, S, 0), (-1, 0, A)] ++ czVanBlocks S K

private lemma czVanBlocks_length (S K : ℕ) : (czVanBlocks S K).length = 3 * K := by
  induction K with
  | zero => simp [czVanBlocks]
  | succ K ih => simp [czVanBlocks, ih]; omega

private lemma czVanBlocks_sum (S K : ℕ) : evalSUnitSum (czVanBlocks S K) = 0 := by
  induction K with
  | zero => simp [czVanBlocks, evalSUnitSum]
  | succ K ih =>
    rw [czVanBlocks, evalSUnitSum, List.map_append, List.sum_append]
    rw [show ((czVanBlocks S K).map evalSUnitTerm).sum = evalSUnitSum (czVanBlocks S K) from rfl, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evalSUnitTerm, pow_zero]
    have h4 : (2 : ℤ) ^ (S + 4 * K + 4) = 8 * (2 : ℤ) ^ (S + 4 * K + 1) := by
      rw [show S + 4 * K + 4 = (S + 4 * K + 1) + 3 by omega, pow_add]
      ring
    rw [h4]
    ring

private lemma czVanBlocks_coeffs (S K : ℕ) :
    ∀ t ∈ czVanBlocks S K, t.1 = 1 ∨ t.1 = -1 := by
  induction K with
  | zero => intro t ht; simp [czVanBlocks] at ht
  | succ K ih =>
    intro t ht
    simp only [czVanBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | rfl | rfl | rfl
    · exact ih t ht
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl

private lemma czVanBlocks_exps_bound (S K : ℕ) :
    ∀ t ∈ czVanBlocks S K, S + 1 ≤ t.2.1 ∧ t.2.1 ≤ S + 4 * K := by
  induction K with
  | zero => intro t ht; simp [czVanBlocks] at ht
  | succ K ih =>
    intro t ht
    simp only [czVanBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | rfl | rfl | rfl
    · have := ih t ht; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega

private lemma czVanBlocks_exps_nodup (S K : ℕ) :
    ((czVanBlocks S K).map (fun t => t.2)).Nodup := by
  induction K with
  | zero => simp [czVanBlocks]
  | succ K ih =>
    simp only [czVanBlocks, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, Prod.mk.injEq, not_false_eq_true]
      refine ⟨?_, by omega⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
    · intro p hp1 q hq2 heq
      subst heq
      obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_map.mp hp1
      have hbd := czVanBlocks_exps_bound S K t ht_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
      rcases hq2 with hq | hq | hq
      · have h1 := congrArg Prod.fst (ht_eq.trans hq)
        dsimp at h1; omega
      · have h1 := congrArg Prod.fst (ht_eq.trans hq)
        dsimp at h1; omega
      · have h1 := congrArg Prod.fst (ht_eq.trans hq)
        dsimp at h1; omega

/-- **Barrier `B-26` (`corvaja_zannier_vanishing_subsum_barrier`):**
    for **every** `S A K : ℕ` with `1 ≤ A`, `3^A < 2^S`, and `1 ≤ K`, `czFamily S A K` has
    `3 * K + 2` terms with distinct `(a_j, b_j)` exponents, `{±1}` coefficients, a proper vanishing
    subsum, and total sum identically equal to `2^S - 3^A` (`gcd = 2^S - 3^A`).
    Proves why effective multi-term `{2, 3}` `S`-unit divisibility bounds strictly require
    non-vanishing subsum hypotheses (`¬ HasVanishingSubsum`) regardless of term count `m`. -/
theorem corvaja_zannier_vanishing_subsum_barrier (S A K : ℕ) (_hA : 1 ≤ A)
    (hratio : 3 ^ A < 2 ^ S) (hK : 1 ≤ K) :
    (czFamily S A K).length = 3 * K + 2 ∧
    (∀ t ∈ czFamily S A K, t.1 = 1 ∨ t.1 = -1) ∧
    ((czFamily S A K).map (fun t => t.2)).Nodup ∧
    HasVanishingSubsum (czFamily S A K) ∧
    evalSUnitSum (czFamily S A K) = (2 : ℤ) ^ S - (3 : ℤ) ^ A ∧
    Int.gcd (evalSUnitSum (czFamily S A K)) ((2 : ℤ) ^ S - (3 : ℤ) ^ A) = 2 ^ S - 3 ^ A := by
  have hlen : (czFamily S A K).length = 3 * K + 2 := by
    simp [czFamily, czVanBlocks_length]
  have hcoeffs : ∀ t ∈ czFamily S A K, t.1 = 1 ∨ t.1 = -1 := by
    intro t ht
    simp only [czFamily, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | rfl) | ht
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact czVanBlocks_coeffs S K t ht
  have hnodup : ((czFamily S A K).map (fun t => t.2)).Nodup := by
    have hSpos : 1 ≤ S := by
      rcases Nat.eq_zero_or_pos S with rfl | hpos
      · have h3 : 1 ≤ 3 ^ A := Nat.one_le_pow _ _ (by decide)
        omega
      · exact hpos
    simp only [czFamily, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨?_, czVanBlocks_exps_nodup S K, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, Prod.mk.injEq, not_false_eq_true]
      rintro ⟨h1, _⟩
      omega
    · intro p hp1 q hq2 heq
      subst heq
      obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_map.mp hq2
      have hbd := czVanBlocks_exps_bound S K t ht_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1
      rcases hp1 with hp | hp
      · have h1 := congrArg Prod.fst (ht_eq.trans hp)
        dsimp at h1; omega
      · have h1 := congrArg Prod.fst (ht_eq.trans hp)
        dsimp at h1; omega
  have hvan : HasVanishingSubsum (czFamily S A K) := by
    refine ⟨czVanBlocks S K, ?_, ?_, ?_, czVanBlocks_sum S K⟩
    · simp only [czFamily]
      exact List.sublist_append_right _ _
    · rw [czVanBlocks_length]; omega
    · rw [czVanBlocks_length, hlen]; omega
  have hsum : evalSUnitSum (czFamily S A K) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
    simp only [czFamily, evalSUnitSum, List.map_append, List.sum_append]
    rw [show ((czVanBlocks S K).map evalSUnitTerm).sum = evalSUnitSum (czVanBlocks S K) from rfl,
      czVanBlocks_sum]
    simp [evalSUnitTerm]
    ring
  have hgcd : Int.gcd (evalSUnitSum (czFamily S A K)) ((2 : ℤ) ^ S - (3 : ℤ) ^ A) = 2 ^ S - 3 ^ A := by
    rw [hsum, Int.gcd_self]
    have hnat : (2 : ℤ) ^ S - (3 : ℤ) ^ A = ((2 ^ S - 3 ^ A : ℕ) : ℤ) :=
      (Int.ofNat_sub (le_of_lt hratio)).symm
    rw [hnat, Int.natAbs_natCast]
  exact ⟨hlen, hcoeffs, hnodup, hvan, hsum, hgcd⟩

/-! ### 5. Phase 63 Milestone 3: Two-Sided Perron–Golden Sandwich & Rhin `κ = 14` Repulsion -/

private lemma exponent_lt_of_three_pow_lt_two_pow (A S : ℕ) (h : 3 ^ A < 2 ^ S) : A < S := by
  by_contra hle
  have hSA : S ≤ A := by omega
  have h23 : 2 ^ A ≤ 3 ^ A := Nat.pow_le_pow_left (by decide) A
  have h2s : 2 ^ S ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hSA
  omega

/-- **Two-Sided Perron–Golden Cycle-Root Sandwich (`perron_cycle_root_two_sided_sandwich`):**
    for every `1 ≤ A`, `2 ≤ S` with `3^A < 2^S` and every Perron root `ρ ∈ (1, 2)` solving
    `(ρ + 1)^A = ρ^S`:
    `(2^S - 3^A) / (S * 2^(S-1)) < 2 - ρ ≤ 6 * (2^S - 3^A) / ((3*S - 2*A) * 3^A)`. -/
theorem perron_cycle_root_two_sided_sandwich (A S : ℕ) (hA : 1 ≤ A) (hS : 2 ≤ S)
    (hratio : 3 ^ A < 2 ^ S) {ρ : ℝ} (hρ_lo : 1 < ρ) (hρ_hi : ρ < 2)
    (hroot : (ρ + 1) ^ A = ρ ^ S) :
    ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / ((S : ℝ) * (2 : ℝ) ^ (S - 1)) < 2 - ρ ∧
    2 - ρ ≤ (6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ A)) / ((3 * (S : ℝ) - 2 * (A : ℝ)) * (3 : ℝ) ^ A) := by
  have hAS : A < S := exponent_lt_of_three_pow_lt_two_pow A S hratio
  have hD_pos : (0 : ℝ) < (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
    have hnat : ((3 ^ A : ℕ) : ℝ) < ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast hratio
    push_cast at hnat
    linarith
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have h3S2A_pos : (0 : ℝ) < 3 * (S : ℝ) - 2 * (A : ℝ) := by
    have hlt : (A : ℝ) < (S : ℝ) := by exact_mod_cast hAS
    linarith
  -- Part 1: Lower bound via MVT on `f(t) = t^S - (t + 1)^A`
  have hlo : ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / ((S : ℝ) * (2 : ℝ) ^ (S - 1)) < 2 - ρ := by
    let f : ℝ → ℝ := fun t => t ^ S - (t + 1) ^ A
    let f' : ℝ → ℝ := fun t => (S : ℝ) * t ^ (S - 1) - (A : ℝ) * (t + 1) ^ (A - 1)
    have hf_cont : ContinuousOn f (Set.Icc ρ 2) := by
      exact (continuous_pow S).continuousOn.sub
        (((continuous_id.add continuous_const).pow A).continuousOn)
    have hf_deriv : ∀ t ∈ Set.Ioo ρ 2, HasDerivAt f (f' t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x ^ S) ((S : ℝ) * t ^ (S - 1)) t := by
        simpa using hasDerivAt_pow S t
      have h2 : HasDerivAt (fun x : ℝ => (x + 1) ^ A) ((A : ℝ) * (t + 1) ^ (A - 1)) t := by
        simpa using ((hasDerivAt_id' t).add_const (1 : ℝ)).fun_pow A
      exact h1.sub h2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hρ_hi hf_cont hf_deriv
    have hc_lo : 1 < c := lt_trans hρ_lo hc.1
    have hc_hi : c < 2 := hc.2
    have hD_eq : f 2 - f ρ = (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
      dsimp [f]
      rw [hroot]
      ring
    rw [hD_eq] at hslope
    have hf'_eq : f' c * (2 - ρ) = (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
      rw [hslope]
      have hne : (2 : ℝ) - ρ ≠ 0 := by linarith
      field_simp [hne]
    have hpow_lt : c ^ (S - 1) < (2 : ℝ) ^ (S - 1) :=
      pow_lt_pow_left₀ hc_hi (by linarith) (by omega)
    have hsub_pos : (0 : ℝ) < (A : ℝ) * (c + 1) ^ (A - 1) := by positivity
    have hf'_lt : f' c < (S : ℝ) * (2 : ℝ) ^ (S - 1) := by
      dsimp [f']
      nlinarith
    have hmul_lt : f' c * (2 - ρ) < ((S : ℝ) * (2 : ℝ) ^ (S - 1)) * (2 - ρ) :=
      mul_lt_mul_of_pos_right hf'_lt (by linarith)
    rw [hf'_eq] at hmul_lt
    have hden_pos : (0 : ℝ) < (S : ℝ) * (2 : ℝ) ^ (S - 1) := by positivity
    exact (div_lt_iff₀' hden_pos).mpr hmul_lt
  -- Part 2: Upper bound via MVT on `g(t) = S * log t - A * log (t + 1)`
  have hhi : 2 - ρ ≤ (6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ A)) / ((3 * (S : ℝ) - 2 * (A : ℝ)) * (3 : ℝ) ^ A) := by
    let g : ℝ → ℝ := fun t => (S : ℝ) * Real.log t - (A : ℝ) * Real.log (t + 1)
    let g' : ℝ → ℝ := fun t => (S : ℝ) / t - (A : ℝ) / (t + 1)
    have hg_deriv_all : ∀ t ∈ Set.Icc ρ 2, HasDerivAt g (g' t) t := by
      intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le hρ_lo ht.1
      have hlog1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (by linarith)
      have hlog2 : HasDerivAt (fun x : ℝ => Real.log (x + 1)) (t + 1)⁻¹ t := by
        simpa using ((hasDerivAt_id' t).add_const (1 : ℝ)).log (by dsimp; linarith)
      have h1 : HasDerivAt (fun x : ℝ => (S : ℝ) * Real.log x) ((S : ℝ) / t) t := by
        simpa [div_eq_mul_inv] using hlog1.const_mul (S : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => (A : ℝ) * Real.log (x + 1)) ((A : ℝ) / (t + 1)) t := by
        simpa [div_eq_mul_inv] using hlog2.const_mul (A : ℝ)
      exact h1.sub h2
    have hg_cont : ContinuousOn g (Set.Icc ρ 2) :=
      fun t ht => (hg_deriv_all t ht).continuousAt.continuousWithinAt
    have hg_deriv : ∀ t ∈ Set.Ioo ρ 2, HasDerivAt g (g' t) t :=
      fun t ht => hg_deriv_all t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hρ_hi hg_cont hg_deriv
    have hc_lo : 1 < c := lt_trans hρ_lo hc.1
    have hc_hi : c < 2 := hc.2
    have hgρ : g ρ = 0 := by
      dsimp [g]
      have hρ_pos : 0 < ρ := by linarith
      have hρ1_pos : 0 < ρ + 1 := by linarith
      have hlogeq := congrArg Real.log hroot
      rw [Real.log_pow, Real.log_pow] at hlogeq
      linarith
    have hg2 : g 2 ≤ ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / (3 : ℝ) ^ A := by
      dsimp [g]
      have h3 : (2 : ℝ) + 1 = 3 := by norm_num
      have h23_pos : (0 : ℝ) < (2 : ℝ) ^ S / (3 : ℝ) ^ A := by positivity
      have hlog_eq : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log (2 + 1) =
          Real.log ((2 : ℝ) ^ S / (3 : ℝ) ^ A) := by
        rw [h3, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      rw [hlog_eq]
      have hsub1 := Real.log_le_sub_one_of_pos h23_pos
      have hdiff_eq : (2 : ℝ) ^ S / (3 : ℝ) ^ A - 1 =
          ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / (3 : ℝ) ^ A := by
        field_simp
      linarith
    have hg'_lb : (3 * (S : ℝ) - 2 * (A : ℝ)) / 6 < g' c := by
      have hgap : g' c - (3 * (S : ℝ) - 2 * (A : ℝ)) / 6 =
          (2 - c) * ((S : ℝ) / (2 * c) - (A : ℝ) / (3 * (c + 1))) := by
        dsimp [g']
        field_simp
        ring
      have hterm : (A : ℝ) / (3 * (c + 1)) < (S : ℝ) / (2 * c) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        have hlt : (A : ℝ) < (S : ℝ) := by exact_mod_cast hAS
        calc (A : ℝ) * (2 * c) < (S : ℝ) * (2 * c) := mul_lt_mul_of_pos_right hlt (by linarith)
          _ < (S : ℝ) * (3 * (c + 1)) := mul_lt_mul_of_pos_left (by linarith) hS_pos
      have hterm' : 0 < (S : ℝ) / (2 * c) - (A : ℝ) / (3 * (c + 1)) := sub_pos.mpr hterm
      have hprod : 0 < (2 - c) * ((S : ℝ) / (2 * c) - (A : ℝ) / (3 * (c + 1))) :=
        mul_pos (by linarith) hterm'
      linarith [hgap, hprod]
    have hmul_eq : g' c * (2 - ρ) = g 2 - g ρ := by
      rw [hslope]
      have hne : (2 : ℝ) - ρ ≠ 0 := by linarith
      field_simp [hne]
    rw [hgρ, sub_zero] at hmul_eq
    have hmul_lb : ((3 * (S : ℝ) - 2 * (A : ℝ)) / 6) * (2 - ρ) <
        ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / (3 : ℝ) ^ A := by
      have h1 : ((3 * (S : ℝ) - 2 * (A : ℝ)) / 6) * (2 - ρ) < g' c * (2 - ρ) :=
        mul_lt_mul_of_pos_right hg'_lb (by linarith)
      have h1' : ((3 * (S : ℝ) - 2 * (A : ℝ)) / 6) * (2 - ρ) < g 2 := by
        rw [hmul_eq] at h1; exact h1
      exact lt_of_lt_of_le h1' hg2
    have h3s_pos : (0 : ℝ) < (3 * (S : ℝ) - 2 * (A : ℝ)) / 6 := by linarith
    have hres := (lt_div_iff₀' h3s_pos).mpr hmul_lb
    have hrhs_eq : (((2 : ℝ) ^ S - (3 : ℝ) ^ A) / (3 : ℝ) ^ A) / ((3 * (S : ℝ) - 2 * (A : ℝ)) / 6) =
        (6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ A)) / ((3 * (S : ℝ) - 2 * (A : ℝ)) * (3 : ℝ) ^ A) := by
      field_simp
    rw [hrhs_eq] at hres
    exact le_of_lt hres
  exact ⟨hlo, hhi⟩

private theorem perron_cycle_root_rhin_repulsion_of_bound (K : ℕ) (hK : 0 < K)
    (hrhin_bound : CollatzAnalytic.ScaledRhinForm23 K 14)
    (A S : ℕ) (hA : 11801 ≤ A) (hratio : 3 ^ A < 2 ^ S)
    {ρ : ℝ} (hρ_lo : 1 < ρ) (hρ_hi : ρ < 2) (hroot : (ρ + 1) ^ A = ρ ^ S) :
    (3 : ℝ) ^ A / ((K : ℝ) * (S : ℝ) ^ 15 * (2 : ℝ) ^ (S - 1)) < 2 - ρ := by
  have hA1 : 1 ≤ A := by omega
  have hAS : A < S := exponent_lt_of_three_pow_lt_two_pow A S hratio
  have hS2 : 2 ≤ S := by omega
  have hsnd := (perron_cycle_root_two_sided_sandwich A S hA1 hS2 hratio hρ_lo hρ_hi hroot).1
  have hrhin := hrhin_bound A S hA hratio
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hrhinR : (3 : ℝ) ^ A ≤ ((2 : ℝ) ^ S - (3 : ℝ) ^ A) * ((K : ℝ) * (S : ℝ) ^ 14) := by
    have hnat : ((3 ^ A : ℕ) : ℝ) ≤ (((2 ^ S - 3 ^ A) * (K * S ^ 14) : ℕ) : ℝ) := by
      exact_mod_cast hrhin
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hratio), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_pow] at hnat
    simpa only [Nat.cast_ofNat] using hnat
  have hden_pos : (0 : ℝ) < (K : ℝ) * (S : ℝ) ^ 14 :=
    mul_pos hK_pos (pow_pos hS_pos 14)
  have hD_lb : (3 : ℝ) ^ A / ((K : ℝ) * (S : ℝ) ^ 14) ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ A :=
    (div_le_iff₀ hden_pos).mpr hrhinR
  have hS2_pos : (0 : ℝ) < (S : ℝ) * (2 : ℝ) ^ (S - 1) :=
    mul_pos hS_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (S - 1))
  have hdiv := div_le_div_of_nonneg_right hD_lb hS2_pos.le
  have heq : ((3 : ℝ) ^ A / ((K : ℝ) * (S : ℝ) ^ 14)) / ((S : ℝ) * (2 : ℝ) ^ (S - 1)) =
      (3 : ℝ) ^ A / ((K : ℝ) * (S : ℝ) ^ 15 * (2 : ℝ) ^ (S - 1)) := by
    have hS15 : (S : ℝ) ^ 14 * (S : ℝ) = (S : ℝ) ^ 15 := by ring
    rw [div_div, mul_assoc (K : ℝ) ((S : ℝ) ^ 14) _,
      ← mul_assoc ((S : ℝ) ^ 14) (S : ℝ) _, hS15, mul_assoc (K : ℝ) _ _]
  rw [heq] at hdiv
  exact lt_of_le_of_lt hdiv hsnd

set_option exponentiation.threshold 30000 in
/-- **Unconditional Rhin `κ = 14` Perron–Golden Spectral Repulsion (`perron_cycle_root_rhin_kappa14_repulsion`):**
    for **every** `11801 ≤ A`, `3^A < 2^S`, and Perron root `ρ ∈ (1, 2)` of `(ρ + 1)^A = ρ^S`,
    `scaledRhinForm23_kappa14` (`K = 11801^22890`, `κ = 14`) unconditionally repels `ρ` away from `2`:
    `3^A / (11801^22890 * S^15 * 2^(S-1)) < 2 - ρ`. -/
theorem perron_cycle_root_rhin_kappa14_repulsion (A S : ℕ) (hA : 11801 ≤ A) (hratio : 3 ^ A < 2 ^ S)
    {ρ : ℝ} (hρ_lo : 1 < ρ) (hρ_hi : ρ < 2) (hroot : (ρ + 1) ^ A = ρ ^ S) :
    (3 : ℝ) ^ A / ((11801 : ℝ) ^ 22890 * (S : ℝ) ^ 15 * (2 : ℝ) ^ (S - 1)) < 2 - ρ := by
  have h := perron_cycle_root_rhin_repulsion_of_bound (11801 ^ 22890)
    (Nat.pow_pos (by decide)) CollatzAnalytic.scaledRhinForm23_kappa14 A S hA hratio hρ_lo hρ_hi hroot
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

/-! ### 6. Phase 63 Milestone 5: Arbitrary-Depth Hierarchical `ScalePeel` Cascade -/

/-- Exact integer scale-peeling relation modulo `D := 2^S - 3^A`:
    allows arbitrary chains of `2^a`-peeling (`2 ∤ D`) and `3^b`-peeling (`3 ∤ D`). -/
inductive ScalePeel (D : ℤ) : ℤ → ℤ → Prop
  | refl (r : ℤ) : ScalePeel D r r
  | peel2 (a : ℕ) (c r r' : ℤ) (h : r + c * D = (2 : ℤ) ^ a * r') (hD2 : D % 2 ≠ 0) :
      ScalePeel D r r'
  | peel3 (b : ℕ) (c r r' : ℤ) (h : r + c * D = (3 : ℤ) ^ b * r') (hD3 : D % 3 ≠ 0) :
      ScalePeel D r r'
  | trans {r₁ r₂ r₃ : ℤ} : ScalePeel D r₁ r₂ → ScalePeel D r₂ r₃ → ScalePeel D r₁ r₃

private lemma isCoprime_two_of_mod_two_ne_zero {D : ℤ} (hD : D % 2 ≠ 0) : IsCoprime (2 : ℤ) D := by
  have hm : D % 2 = 1 := by omega
  refine ⟨-(D / 2), 1, ?_⟩
  omega

private lemma isCoprime_three_of_mod_three_ne_zero {D : ℤ} (hD : D % 3 ≠ 0) : IsCoprime (3 : ℤ) D := by
  have hcases : D % 3 = 1 ∨ D % 3 = 2 := by omega
  rcases hcases with hm1 | hm2
  · refine ⟨-(D / 3), 1, ?_⟩; omega
  · refine ⟨-(2 * (D / 3) + 1), 2, ?_⟩; omega

/-- **Divisibility Invariance Along Any Arbitrary-Depth `ScalePeel` Chain (`scalePeel_dvd_iff`):**
    every peeling step preserves divisibility by `D` identically. -/
theorem scalePeel_dvd_iff {D r₁ r₂ : ℤ} (h : ScalePeel D r₁ r₂) : D ∣ r₁ ↔ D ∣ r₂ := by
  induction h with
  | refl _ => exact Iff.rfl
  | peel2 a c r r' heq hD2 =>
    have hcop : IsCoprime D ((2 : ℤ) ^ a) :=
      ((isCoprime_two_of_mod_two_ne_zero hD2).pow_left).symm
    constructor
    · intro hr
      have hmul : D ∣ (2 : ℤ) ^ a * r' := by
        rw [← heq]
        exact dvd_add hr (dvd_mul_left D c)
      exact hcop.dvd_of_dvd_mul_left hmul
    · intro hr'
      have hsub : D ∣ r + c * D := by
        rw [heq]
        exact dvd_mul_of_dvd_right hr' _
      have : r = (r + c * D) - c * D := by ring
      rw [this]
      exact dvd_sub hsub (dvd_mul_left D c)
  | peel3 b c r r' heq hD3 =>
    have hcop : IsCoprime D ((3 : ℤ) ^ b) :=
      ((isCoprime_three_of_mod_three_ne_zero hD3).pow_left).symm
    constructor
    · intro hr
      have hmul : D ∣ (3 : ℤ) ^ b * r' := by
        rw [← heq]
        exact dvd_add hr (dvd_mul_left D c)
      exact hcop.dvd_of_dvd_mul_left hmul
    · intro hr'
      have hsub : D ∣ r + c * D := by
        rw [heq]
        exact dvd_mul_of_dvd_right hr' _
      have : r = (r + c * D) - c * D := by ring
      rw [this]
      exact dvd_sub hsub (dvd_mul_left D c)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Arbitrary-Depth Hierarchical Cascade Cycle Elimination (`split_scale_cascade_no_cycle`):**
    whenever a `ScalePeel` chain maps `wordC S w` modulo `D = 2^S - 3^A` to a nonzero residual `R`
    strictly below `D`, `D ∤ wordC S w` and no positive `S`-periodic Collatz cycle realizes `w`. -/
theorem split_scale_cascade_no_cycle {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool)
    (hratio : 3 ^ onesTotal S w < 2 ^ S) (R : ℤ)
    (hcasc : ScalePeel ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) (wordC S w : ℤ) R)
    (hR_ne : R ≠ 0)
    (hR_lt : |R| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) :
    ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have hD_pos : 0 < D := by
    have hnat : ((3 ^ onesTotal S w : ℕ) : ℤ) < ((2 ^ S : ℕ) : ℤ) := by exact_mod_cast hratio
    dsimp [D]
    linarith
  have hndvd_R : ¬ (D ∣ R) := by
    intro hd
    have hle : D ≤ |R| := Int.le_abs_of_dvd hR_ne hd
    linarith
  have hndvd : ¬ (D ∣ (wordC S w : ℤ)) := fun h => hndvd_R ((scalePeel_dvd_iff hcasc).mp h)
  refine ⟨hndvd, fun x _hx_pos hx_per hstep => ?_⟩
  have hblk := collatz_block_eq_wordC S w x fun k _hk => hstep k
  have hxs : x S = x 0 := by simpa using hx_per 0
  rw [hxs] at hblk
  have hblkZ : ((2 ^ S * x 0 : ℕ) : ℤ) = ((3 ^ onesTotal S w * x 0 + wordC S w : ℕ) : ℤ) :=
    congrArg Nat.cast hblk
  push_cast at hblkZ
  have hdiv : D ∣ (wordC S w : ℤ) := by
    refine ⟨(x 0 : ℤ), ?_⟩
    dsimp [D]
    linarith
  exact hndvd hdiv

set_option exponentiation.threshold 30000 in
/-- **Unconditional `κ = 14` Cascade Cycle Elimination (`effective_rhin_kappa14_cascade_no_cycle`):**
    uses `CollatzAnalytic.scaledRhinForm23_kappa14` to discharge `|R| < D` from
    `|R| * (11801^22890 * S^14) < 3^(onesTotal S w)` along any `ScalePeel` chain. -/
theorem effective_rhin_kappa14_cascade_no_cycle {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (hA11801 : 11801 ≤ onesTotal S w) (hratio : 3 ^ onesTotal S w < 2 ^ S) (R : ℤ)
    (hcasc : ScalePeel ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) (wordC S w : ℤ) R)
    (hR_ne : R ≠ 0)
    (hR_scale : |R| * ((11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14) < (3 : ℤ) ^ onesTotal S w) :
    ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False := by
  have hrhin := CollatzAnalytic.scaledRhinForm23_kappa14 (onesTotal S w) S hA11801 hratio
  have hrhinZ : ((3 : ℤ) ^ onesTotal S w) ≤
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * ((11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14) := by
    have hnat : ((3 ^ onesTotal S w : ℕ) : ℤ) ≤
        (((2 ^ S - 3 ^ onesTotal S w) * (11801 ^ 22890 * S ^ 14) : ℕ) : ℤ) := by
      exact_mod_cast hrhin
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hratio), Nat.cast_mul] at hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnat
  have hS_posZ : (0 : ℤ) < (S : ℤ) := by exact_mod_cast hS
  have hK₀_pos : (0 : ℤ) < (11801 ^ 22890 : ℤ) := pow_pos (by decide : (0 : ℤ) < 11801) 22890
  have hK_pos : 0 < (11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14 := mul_pos hK₀_pos (pow_pos hS_posZ 14)
  have hlt_mul : |R| * ((11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14) <
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * ((11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14) :=
    lt_of_lt_of_le hR_scale hrhinZ
  have hR_lt : |R| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w :=
    lt_of_mul_lt_mul_right hlt_mul hK_pos.le
  exact split_scale_cascade_no_cycle hS w hratio R hcasc hR_ne hR_lt

/-- **4-Cluster 2-Stage Hierarchical Peeling Witness (`w_cascade4`, `S = 8, A = 5, D = 13`):**
    1-stage peeling gives `431 + 13 = 3 * 148` with `|148| ≥ 13` (insufficient!),
    whereas Stage-2 `peel3` gives `148 - 13 = 27 * 5` with `0 < 5 < 13`, eliminating the cycle. -/
private def w_cascade4 (k : ℕ) : Bool :=
  k % 8 = 0 || k % 8 = 1 || k % 8 = 3 || k % 8 = 5 || k % 8 = 7

theorem w_cascade4_two_stage_peel_no_cycle :
    onesTotal 8 w_cascade4 = 5 ∧
    wordC 8 w_cascade4 = 431 ∧
    ¬ ((13 : ℤ) ∣ 431) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + 8) = x k) →
      (∀ k, IsCollatzStep (w_cascade4 k) (x k) (x (k + 1))) → False := by
  have hA : onesTotal 8 w_cascade4 = 5 := by
    rw [← onesTotalFast_eq]; decide
  have hC : wordC 8 w_cascade4 = 431 := by
    rw [← wordCFast_eq]; decide
  have hcasc : ScalePeel ((2 : ℤ) ^ 8 - (3 : ℤ) ^ 5) (wordC 8 w_cascade4 : ℤ) 5 := by
    rw [hC]
    have hD13 : (2 : ℤ) ^ 8 - (3 : ℤ) ^ 5 = 13 := by norm_num
    rw [hD13]
    exact ScalePeel.trans
      (ScalePeel.peel3 1 1 431 148 (by norm_num) (by decide))
      (ScalePeel.peel3 3 (-1) 148 5 (by norm_num) (by decide))
  have hres := split_scale_cascade_no_cycle (S := 8) (by decide) w_cascade4 (by rw [hA]; decide) 5
    (by simpa [hA] using hcasc) (by decide) (by rw [hA]; norm_num)
  have hndvd : ¬ ((13 : ℤ) ∣ 431) := by
    have h1 := hres.1
    rw [hA, hC, show (2 : ℤ) ^ 8 - (3 : ℤ) ^ 5 = 13 by norm_num] at h1
    exact h1
  exact ⟨hA, hC, hndvd, hres.2⟩

/-- Explicit `> 2^27` non-vacuity witness for the Phase 63 Perron sandwich (`(A, S) = (17, 27)`, `3^17 = 129,140,163`, `2^27 = 134,217,728`). -/
example : 134217728 = 2 ^ 27 ∧ 3 ^ 17 < 2 ^ 27 ∧
    ∃ ρ ∈ Set.Ioo (1 : ℝ) 2, (ρ + 1) ^ 17 = ρ ^ 27 ∧
      ((2 : ℝ) ^ 27 - (3 : ℝ) ^ 17) / ((27 : ℝ) * (2 : ℝ) ^ 26) < 2 - ρ ∧
      2 - ρ ≤ (6 * ((2 : ℝ) ^ 27 - (3 : ℝ) ^ 17)) / ((3 * (27 : ℝ) - 2 * (17 : ℝ)) * (3 : ℝ) ^ 17) := by
  refine ⟨rfl, by decide, ?_⟩
  obtain ⟨ρ, hρ, hroot⟩ := exists_perron_cycle_root_Ioo_one_two 17 27 (by decide) (by decide) (by decide)
  exact ⟨ρ, hρ, hroot, perron_cycle_root_two_sided_sandwich 17 27 (by decide) (by decide) (by decide) hρ.1 hρ.2 hroot⟩

/-! ### 7. Phase 64 Milestone 5: Bi-Radix `(2^g * 3^a)` `ScalePeel` & 5-Cluster 3-Stage Witness -/

/-- `D = 2^S - 3^A`-type moduli (odd, prime to `3`) are coprime to every bi-radix scale `2^g * 3^a`. -/
theorem isCoprime_two_pow_mul_three_pow {D : ℤ} (hD2 : D % 2 ≠ 0) (hD3 : D % 3 ≠ 0) (g a : ℕ) :
    IsCoprime D ((2 : ℤ) ^ g * (3 : ℤ) ^ a) :=
  IsCoprime.mul_right
    (IsCoprime.pow_right (isCoprime_two_of_mod_two_ne_zero hD2).symm)
    (IsCoprime.pow_right (isCoprime_three_of_mod_three_ne_zero hD3).symm)

/-- **Combined Bi-Radix Peel (`ScalePeel.peel23`):** a single stage `r + c * D = 2^g * 3^a * r'`
    strips a mixed `(2, 3)` scale factor (it factors as `peel2` followed by a shift-free `peel3`). -/
theorem ScalePeel.peel23 {D : ℤ} (g a : ℕ) (c r r' : ℤ)
    (h : r + c * D = (2 : ℤ) ^ g * (3 : ℤ) ^ a * r') (hD2 : D % 2 ≠ 0) (hD3 : D % 3 ≠ 0) :
    ScalePeel D r r' :=
  ScalePeel.trans
    (ScalePeel.peel2 g c r ((3 : ℤ) ^ a * r') (by rw [h]; ring) hD2)
    (ScalePeel.peel3 a 0 ((3 : ℤ) ^ a * r') r' (by ring) hD3)

set_option exponentiation.threshold 30000 in
/-- **Effective Rhin `κ = 14` Bi-Radix Cascade (`effective_rhin_kappa14_biradix_peel_no_cycle`):**
    one bi-radix stage `wordC S w + c * D = 2^g * 3^a * R` with `R ≠ 0` and
    `|R| * (11801^22890 * S^14) < 3^A` already excludes every `S`-periodic cycle with word `w`. -/
theorem effective_rhin_kappa14_biradix_peel_no_cycle {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (hA11801 : 11801 ≤ onesTotal S w) (hratio : 3 ^ onesTotal S w < 2 ^ S) (g a : ℕ) (c R : ℤ)
    (hpeel : (wordC S w : ℤ) + c * ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) =
      (2 : ℤ) ^ g * (3 : ℤ) ^ a * R)
    (hR_ne : R ≠ 0)
    (hR_scale : |R| * ((11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14) < (3 : ℤ) ^ onesTotal S w) :
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False := by
  have hD2 : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) % 2 ≠ 0 := by
    have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ S := dvd_pow_self 2 (by omega)
    have h3 : ((3 : ℤ) ^ onesTotal S w) % 2 = 1 := by
      have : Odd ((3 : ℤ) ^ onesTotal S w) := Odd.pow (by decide)
      exact Int.odd_iff.mp this
    omega
  have hD3 : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) % 3 ≠ 0 := by
    have h3 : (3 : ℤ) ∣ (3 : ℤ) ^ onesTotal S w := dvd_pow_self 3 (by omega)
    have h2 : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ S := by
      intro hdvd
      have := Int.Prime.dvd_pow' (by norm_num : Nat.Prime 3) hdvd
      omega
    omega
  exact (effective_rhin_kappa14_cascade_no_cycle hS w hA11801 hratio R
    (ScalePeel.peel23 g a c _ R hpeel hD2 hD3) hR_ne hR_scale).2

/-- **5-Cluster 3-Stage Bi-Radix Peeling Witness (`w_cascade5`, `S = 16, A = 10, D = 6487`):**
    ones at `{0}, {3}, {6}, {8..13}, {15}` (5 clusters), `wordC = 755,627`. With unit shifts
    `c ∈ {-1, 0, 1}` no chain of length `≤ 2` reaches `|R| < D`; the 3-stage chain
    `755627 - 6487 = 2^2 * 187285`, `187285 - 6487 = 2 * 3 * 30133`, `30133 - 6487 = 2 * 3 * 3941`
    (two bi-radix `peel23` stages) ends at `0 < 3941 < 6487`, eliminating the cycle. -/
private def w_cascade5 (k : ℕ) : Bool :=
  k % 16 = 0 || k % 16 = 3 || k % 16 = 6 || k % 16 = 8 || k % 16 = 9 || k % 16 = 10 ||
    k % 16 = 11 || k % 16 = 12 || k % 16 = 13 || k % 16 = 15

theorem w_cascade5_three_stage_biradix_peel_no_cycle :
    onesTotal 16 w_cascade5 = 10 ∧
    wordC 16 w_cascade5 = 755627 ∧
    ¬ ((6487 : ℤ) ∣ 755627) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + 16) = x k) →
      (∀ k, IsCollatzStep (w_cascade5 k) (x k) (x (k + 1))) → False := by
  have hA : onesTotal 16 w_cascade5 = 10 := by
    rw [← onesTotalFast_eq]; decide
  have hC : wordC 16 w_cascade5 = 755627 := by
    rw [← wordCFast_eq]; decide
  have hD : (2 : ℤ) ^ 16 - (3 : ℤ) ^ 10 = 6487 := by norm_num
  have hcasc : ScalePeel ((2 : ℤ) ^ 16 - (3 : ℤ) ^ 10) (wordC 16 w_cascade5 : ℤ) 3941 := by
    rw [hC, hD]
    exact ScalePeel.trans
      (ScalePeel.peel2 2 (-1) 755627 187285 (by norm_num) (by decide))
      (ScalePeel.trans
        (ScalePeel.peel23 1 1 (-1) 187285 30133 (by norm_num) (by decide) (by decide))
        (ScalePeel.peel23 1 1 (-1) 30133 3941 (by norm_num) (by decide) (by decide)))
  have hres := split_scale_cascade_no_cycle (S := 16) (by decide) w_cascade5 (by rw [hA]; decide)
    3941 (by simpa [hA] using hcasc) (by decide) (by rw [hA]; norm_num)
  have hndvd : ¬ ((6487 : ℤ) ∣ 755627) := by
    have h1 := hres.1
    rw [hA, hC, hD] at h1
    exact h1
  exact ⟨hA, hC, hndvd, hres.2⟩

end CollatzAnalytic.EffectiveMultiTermSUnit
