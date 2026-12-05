/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CollatzAnalytic.TwoLogPadeBeukersSharp
import PostTaoBridge.SubQuinticNecklaceCollapse
import PostTaoBridge.ThreeAdicClimbingCantorPinch

/-!
# Period-Free Forward `2`-Adic Valley Cone Sparsity (`Track 6A`, Pruned `v1.6.0`)

Formalises the pruned unconditional Track 6A core across three machine-checked declarations:
1. **`forward_dyadic_valley_cone_exponential_measure_decay`:**
   Defines `valleyWords M` (`2^M < 3^A`) and `IsNonDroppingFor M x`, proves the exact Chernoff
   bound `((valleyWords M).card : ℝ) ≤ 2^((19 / 20 : ℝ) * M)` for all `M ≥ 1`, and proves every
   non-dropping integer `x ≥ M * 2^M` projects into `valleyWords M` via `terrasVec M x`.
2. **`unconditional_period_free_cycle_minimum_sublinear_sparsity`:**
   Proves unconditionally across ALL cycle periods `S ≥ 1` simultaneously that non-dropping seeds
   (including every `collatzShortcut` cycle minimum) in `[1, X]` satisfy the sublinear power-saving
   bound `15 * (log₂ X + 2)^(1 / 20) * X^(19 / 20)`.
3. **`unconditional_valley_seed_compression_on_subquadratic_and_beukers_windows`:**
   Combines Declaration 2 with `collatz_cycle_kappa13_and_parametric_min_cap` (`κ = 13`) to
   compress cycle minima to `O((log S)^(1/20) * S^(133/10))` (`S^{13.30}`) on `[1, (C₁₃ / 3) S^14]`
   and to `O((log S)^(1/20) * S^(19/10))` (`S^{1.90} = o(S^2)`) on non-convergent `[1, (2/5) S^2]`.
-/

namespace PostTaoBridge.PeriodFreeValleySparsity

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.GeomCycleParameterExplosion
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.SubQuinticNecklaceCollapse

/-! ## 1. Valley Word Cone & Exact `(12, 7, 19)` Chernoff Exponential Bound -/

/-- Forward `2`-adic valley parity words of length `M`: odd count `A` obeys `2^M < 3^A`. -/
def valleyWords (M : ℕ) : Finset (Fin M → Bool) :=
  (Finset.univ : Finset (Fin M → Bool)).filter fun w =>
    2 ^ M < 3 ^ (Finset.univ.filter fun i => w i = true).card

/-- Predicate stating that `x ≥ 1` stays `≥ x` for the first `M` shortcut steps. -/
def IsNonDroppingFor (M x : ℕ) : Prop :=
  1 ≤ x ∧ ∀ t ≤ M, x ≤ Nat.iterate collatzShortcut t x

/-- Finset of integers in `[1, X]` whose entire forward `collatzShortcut` orbit stays `≥ x`. -/
noncomputable def nonDroppingSeedsIn (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x

section
set_option exponentiation.threshold 2500 in
private theorem valley_chernoff_one_real : (19 / 7 : ℝ) ^ 202 ≤ (2 : ℝ) ^ 291 := by norm_num

set_option exponentiation.threshold 2500 in
private theorem valley_chernoff_two_real : (3 : ℝ) ^ 991 ≤ (12 / 7 : ℝ) ^ 2020 := by norm_num
end

private lemma valleyWords_card_eq_sum (M : ℕ) :
    (valleyWords M).card =
      ∑ A ∈ (Finset.range (M + 1)).filter (fun A => 2 ^ M < 3 ^ A), Nat.choose M A := by
  let e : (Fin M → Bool) ≃ Finset (Fin M) :=
    { toFun := fun w => Finset.univ.filter fun i => w i = true
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun w => by ext i; simp
      right_inv := fun s => by ext i; simp }
  have hbij :
      (valleyWords M).card =
        ((Finset.univ : Finset (Finset (Fin M))).filter fun s => 2 ^ M < 3 ^ s.card).card := by
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      rw [valleyWords, Finset.mem_filter] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩
    · intro w₁ _ w₂ _ h
      exact e.injective h
    · intro s hs
      rw [Finset.mem_filter] at hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      rw [valleyWords, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change 2 ^ M < 3 ^ (e (e.symm s)).card
      rw [e.apply_symm_apply]
      exact hs.2
  rw [hbij]
  have hpart :
      ((Finset.univ : Finset (Finset (Fin M))).filter fun s => 2 ^ M < 3 ^ s.card) =
        ((Finset.range (M + 1)).filter fun A => 2 ^ M < 3 ^ A).biUnion
          fun A => (Finset.univ : Finset (Fin M)).powersetCard A := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.mem_range]
    constructor
    · intro hs
      have hcard_M : s.card ≤ M := by simpa [Fintype.card_fin] using Finset.card_le_univ s
      refine ⟨s.card, ⟨Nat.lt_succ_of_le hcard_M, hs⟩, ?_, rfl⟩
      intro x _; exact Finset.mem_univ x
    · rintro ⟨A, ⟨_, hA⟩, _, hcard⟩
      rwa [hcard]
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun A _ => ?_
    simp [Finset.card_powersetCard, Fintype.card_fin]
  · intro A₁ _ A₂ _ hne
    exact Finset.disjoint_left.mpr fun s hs₁ hs₂ =>
      hne (by rw [Finset.mem_powersetCard] at hs₁ hs₂; exact hs₁.2.symm.trans hs₂.2)

private lemma valley_weight_le (M A : ℕ) (hMA : 2 ^ M < 3 ^ A) :
    (2 : ℝ) ^ ((991 / 2020 : ℝ) * (M : ℝ)) ≤ (12 / 7 : ℝ) ^ A := by
  have h23 : (2 : ℝ) ^ M < (3 : ℝ) ^ A := by exact_mod_cast hMA
  have hpow991 : ((2 : ℝ) ^ M) ^ 991 ≤ ((3 : ℝ) ^ A) ^ 991 :=
    pow_le_pow_left₀ (by positivity) h23.le 991
  have h3pow : ((3 : ℝ) ^ A) ^ 991 = ((3 : ℝ) ^ 991) ^ A := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hrhs_pow : ((3 : ℝ) ^ 991) ^ A ≤ ((12 / 7 : ℝ) ^ 2020) ^ A :=
    pow_le_pow_left₀ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) 991) valley_chernoff_two_real A
  have hrhs : ((12 / 7 : ℝ) ^ 2020) ^ A = ((12 / 7 : ℝ) ^ A) ^ (2020 : ℕ) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hlhs : ((2 : ℝ) ^ ((991 / 2020 : ℝ) * (M : ℝ))) ^ (2020 : ℕ) = ((2 : ℝ) ^ M) ^ 991 := by
    rw [← Real.rpow_natCast _ 2020, ← Real.rpow_mul (by norm_num)]
    have hexp : (991 / 2020 : ℝ) * (M : ℝ) * ((2020 : ℕ) : ℝ) = ((M * 991 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast, pow_mul]
  have hcomp : ((2 : ℝ) ^ ((991 / 2020 : ℝ) * (M : ℝ))) ^ (2020 : ℕ) ≤
      ((12 / 7 : ℝ) ^ A) ^ (2020 : ℕ) := by
    rw [hlhs, ← hrhs]
    rw [h3pow] at hpow991
    exact hpow991.trans hrhs_pow
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 7) A) (by decide : 2020 ≠ 0)).mp hcomp

private lemma valley_sum_le_rpow (M : ℕ) :
    ((valleyWords M).card : ℝ) ≤ (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) := by
  rw [valleyWords_card_eq_sum M]
  have h2r_pos : ∀ e : ℝ, (0 : ℝ) < (2 : ℝ) ^ e := fun e => Real.rpow_pos_of_pos (by norm_num) e
  have h12_7_nn : (0 : ℝ) ≤ (12 / 7 : ℝ) := by norm_num
  have h19_7_nn : (0 : ℝ) ≤ (19 / 7 : ℝ) := by norm_num
  have hsum_le :
      (2 : ℝ) ^ ((991 / 2020 : ℝ) * (M : ℝ)) *
          ((∑ A ∈ (Finset.range (M + 1)).filter (fun A => 2 ^ M < 3 ^ A),
            Nat.choose M A : ℕ) : ℝ) ≤
        (19 / 7 : ℝ) ^ M := by
    push_cast
    rw [Finset.mul_sum]
    calc ∑ A ∈ (Finset.range (M + 1)).filter (fun A => 2 ^ M < 3 ^ A),
            (2 : ℝ) ^ ((991 / 2020 : ℝ) * (M : ℝ)) * (Nat.choose M A : ℝ)
        ≤ ∑ A ∈ (Finset.range (M + 1)).filter (fun A => 2 ^ M < 3 ^ A),
            (12 / 7 : ℝ) ^ A * (Nat.choose M A : ℝ) := by
          refine Finset.sum_le_sum fun A hA => ?_
          rw [Finset.mem_filter] at hA
          exact mul_le_mul_of_nonneg_right (valley_weight_le M A hA.2) (Nat.cast_nonneg _)
      _ ≤ ∑ A ∈ Finset.range (M + 1), (12 / 7 : ℝ) ^ A * (1 : ℝ) ^ (M - A) * (Nat.choose M A : ℝ) := by
          simp only [one_pow, mul_one]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (pow_nonneg h12_7_nn _) (Nat.cast_nonneg _)
      _ = (12 / 7 + 1 : ℝ) ^ M := (add_pow (12 / 7 : ℝ) (1 : ℝ) M).symm
      _ = (19 / 7 : ℝ) ^ M := by norm_num
  have h19_le : (19 / 7 : ℝ) ^ M ≤ (2 : ℝ) ^ ((2910 / 2020 : ℝ) * (M : ℝ)) := by
    have hpow2020 : ((19 / 7 : ℝ) ^ M) ^ (2020 : ℕ) ≤
        ((2 : ℝ) ^ ((2910 / 2020 : ℝ) * (M : ℝ))) ^ (2020 : ℕ) := by
      have hleft : ((19 / 7 : ℝ) ^ M) ^ (2020 : ℕ) = (((19 / 7 : ℝ) ^ 202) ^ 10) ^ M := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        congr 1; ring
      have hright : ((2 : ℝ) ^ ((2910 / 2020 : ℝ) * (M : ℝ))) ^ (2020 : ℕ) =
          (((2 : ℝ) ^ 291) ^ 10) ^ M := by
        rw [← Real.rpow_natCast _ 2020, ← Real.rpow_mul (by norm_num)]
        have hexp : (2910 / 2020 : ℝ) * (M : ℝ) * ((2020 : ℕ) : ℝ) = ((291 * 10 * M : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_natCast, pow_mul, pow_mul]
      rw [hleft, hright]
      exact pow_le_pow_left₀ (pow_nonneg (pow_nonneg h19_7_nn 202) 10)
        (pow_le_pow_left₀ (pow_nonneg h19_7_nn 202) valley_chernoff_one_real 10) M
    exact (pow_le_pow_iff_left₀ (pow_nonneg h19_7_nn M) (h2r_pos _).le (by decide : 2020 ≠ 0)).mp hpow2020
  have hprod := hsum_le.trans h19_le
  have hsplit : (2 : ℝ) ^ ((2910 / 2020 : ℝ) * (M : ℝ)) =
      (2 : ℝ) ^ ((991 / 2020 : ℝ) * (M : ℝ)) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [hsplit] at hprod
  exact le_of_mul_le_mul_left hprod (h2r_pos _)

/-! ## 2. Forward Trajectory Non-Dropping Projection into `valleyWords M` -/

private lemma bernoulli_upper_half (u : ℝ) (hu0 : 0 ≤ u) :
    ∀ n : ℕ, (n : ℝ) * u ≤ 1 / 2 → (1 + u) ^ n ≤ 1 + 2 * (n : ℝ) * u
  | 0, _ => by norm_num
  | n + 1, hn => by
    have hn_prev : (n : ℝ) * u ≤ 1 / 2 := by
      have : (n : ℝ) * u ≤ ((n + 1 : ℕ) : ℝ) * u := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hu0
      linarith
    have ih := bernoulli_upper_half u hu0 n hn_prev
    have hmul : (1 + u) ^ (n + 1) ≤ (1 + 2 * (n : ℝ) * u) * (1 + u) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hquad : (1 + 2 * (n : ℝ) * u) * (1 + u) =
        1 + 2 * (n : ℝ) * u + u + 2 * ((n : ℝ) * u) * u := by ring
    have hlast : 2 * ((n : ℝ) * u) * u ≤ u := by nlinarith
    have hrhs : 1 + 2 * (n : ℝ) * u + u + u = 1 + 2 * (((n + 1 : ℕ) : ℝ)) * u := by
      push_cast; ring
    linarith

private lemma wordOnes_eq_fin_card :
    ∀ l : List Bool,
      wordOnes l = (Finset.univ.filter fun j : Fin l.length => l[j.1] = true).card
  | [] => by simp [wordOnes]
  | b :: tl => by
    rw [wordOnes_cons]
    have hsplit :
        (Finset.univ.filter fun j : Fin (b :: tl).length => (b :: tl)[j.1] = true).card =
          (if b = true then 1 else 0) +
            (Finset.univ.filter fun j : Fin tl.length => tl[j.1] = true).card := by
      have huniv :
          (Finset.univ.filter fun j : Fin (b :: tl).length => (b :: tl)[j.1] = true) =
            (if b = true then {(0 : Fin (tl.length + 1))} else ∅) ∪
              (Finset.univ.filter fun j : Fin tl.length => tl[j.1] = true).map
                ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext j
        refine Fin.cases ?_ ?_ j
        · by_cases hb : b = true <;> simp [hb]
        · intro k
          by_cases hb : b = true <;> simp [hb]
      rw [huniv, Finset.card_union_of_disjoint, Finset.card_map]
      · by_cases hb : b = true <;> simp [hb]
      · by_cases hb : b = true <;> simp [hb, Finset.disjoint_left]
    rw [hsplit, wordOnes_eq_fin_card tl]

private lemma wordOnes_shortcutItinerary_eq_filter_true (M x : ℕ) :
    wordOnes (shortcutItinerary M x) =
      (Finset.univ.filter fun i : Fin M => terrasVec M x i = true).card := by
  let e : Fin M ≃ Fin (shortcutItinerary M x).length :=
    finCongr (shortcutItinerary_length M x).symm
  have h1 :
      (Finset.univ.filter fun i : Fin M => terrasVec M x i = true).card =
        (Finset.univ.filter fun j : Fin (shortcutItinerary M x).length =>
          (shortcutItinerary M x)[j.1] = true).card := by
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2⟩
    · intro i₁ _ i₂ _ h
      exact e.injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hj.2⟩
  rw [h1, ← wordOnes_eq_fin_card (shortcutItinerary M x)]

private lemma nonDroppingFor_pow_bound_aux (x : ℕ) :
    ∀ (t z : ℕ), (∀ s ≤ t, x ≤ Nat.iterate collatzShortcut s z) →
      2 ^ t * x ^ wordOnes (shortcutItinerary t z) * Nat.iterate collatzShortcut t z ≤
        (3 * x + 1) ^ wordOnes (shortcutItinerary t z) * z
  | 0, z, _ => by simp [shortcutItinerary]
  | t + 1, z, hz => by
    rw [Function.iterate_succ_apply, shortcutItinerary, wordOnes_cons]
    have hz0 : x ≤ z := hz 0 (Nat.zero_le _)
    have hht : ∀ s ≤ t, x ≤ Nat.iterate collatzShortcut s (collatzShortcut z) := by
      intro s hs
      simpa [Function.iterate_succ_apply] using hz (s + 1) (by omega)
    have ih := nonDroppingFor_pow_bound_aux x t (collatzShortcut z) hht
    set A' := wordOnes (shortcutItinerary t (collatzShortcut z))
    set y := Nat.iterate collatzShortcut t (collatzShortcut z)
    by_cases hodd : z % 2 = 1
    · have hdec : decide (z % 2 = 1) = true := decide_eq_true hodd
      simp only [hdec, ↓reduceIte]
      have hstep : 2 * collatzShortcut z = 3 * z + 1 := by
        unfold collatzShortcut
        simp only [show ¬(z % 2 = 0) by omega, ↓reduceIte]
        omega
      have hxz : x * (3 * z + 1) ≤ (3 * x + 1) * z := by nlinarith
      calc 2 ^ (t + 1) * x ^ (1 + A') * y
          = (x * (2 ^ t * x ^ A' * y)) * 2 := by rw [pow_succ', Nat.add_comm 1 A', pow_succ']; ring
        _ ≤ (x * ((3 * x + 1) ^ A' * collatzShortcut z)) * 2 := by
            exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left x ih)
        _ = (3 * x + 1) ^ A' * (x * (2 * collatzShortcut z)) := by ring
        _ = (3 * x + 1) ^ A' * (x * (3 * z + 1)) := by rw [hstep]
        _ ≤ (3 * x + 1) ^ A' * ((3 * x + 1) * z) := Nat.mul_le_mul_left _ hxz
        _ = (3 * x + 1) ^ (1 + A') * z := by rw [Nat.add_comm 1 A', pow_succ']; ring
    · have hdec : decide (z % 2 = 1) = false := decide_eq_false hodd
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, zero_add]
      have hstep : 2 * collatzShortcut z = z := by
        unfold collatzShortcut
        have hev : z % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]
        omega
      calc 2 ^ (t + 1) * x ^ A' * y
          = 2 * (2 ^ t * x ^ A' * y) := by rw [pow_succ']; ring
        _ ≤ 2 * ((3 * x + 1) ^ A' * collatzShortcut z) := Nat.mul_le_mul_left 2 ih
        _ = (3 * x + 1) ^ A' * (2 * collatzShortcut z) := by ring
        _ = (3 * x + 1) ^ A' * z := by rw [hstep]

private lemma nonDroppingFor_mem_valleyWords (M x : ℕ) (hM : 1 ≤ M)
    (hnd : IsNonDroppingFor M x) (hx_ge : M * 2 ^ M ≤ x) :
    terrasVec M x ∈ valleyWords M := by
  have hx1 : 1 ≤ x := hnd.1
  have hpowN := nonDroppingFor_pow_bound_aux x M x hnd.2
  have hxM : x ≤ Nat.iterate collatzShortcut M x := hnd.2 M le_rfl
  set A := wordOnes (shortcutItinerary M x)
  have hAM : A ≤ M := by
    dsimp [A, wordOnes]
    exact le_trans (List.count_le_length) (shortcutItinerary_length M x).le
  have hmain : 2 ^ M * x ^ A ≤ (3 * x + 1) ^ A := by
    have hxpos : 0 < x := by omega
    have hmul : 2 ^ M * x ^ A * x ≤ (3 * x + 1) ^ A * x := by
      calc 2 ^ M * x ^ A * x
          ≤ 2 ^ M * x ^ A * Nat.iterate collatzShortcut M x :=
            Nat.mul_le_mul_left _ hxM
        _ ≤ (3 * x + 1) ^ A * x := hpowN
    exact Nat.le_of_mul_le_mul_right hmul hxpos
  have hA_gt : 2 ^ M < 3 ^ A := by
    by_contra hle
    have h3_le : 3 ^ A ≤ 2 ^ M := Nat.le_of_not_lt hle
    have hne : 3 ^ A ≠ 2 ^ M := by
      intro heq
      have hdvd : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega)
      rw [← heq] at hdvd
      have : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide) hdvd
      omega
    have h3_lt : 3 ^ A < 2 ^ M := lt_of_le_of_ne h3_le hne
    have hmainR : (2 : ℝ) ^ M * (x : ℝ) ^ A ≤ (3 * (x : ℝ) + 1) ^ A := by exact_mod_cast hmain
    have hxR_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hdiv : (2 : ℝ) ^ M ≤ ((3 * (x : ℝ) + 1) / (x : ℝ)) ^ A := by
      rw [div_pow, le_div_iff₀ (pow_pos hxR_pos A)]
      exact hmainR
    have hrew : (3 * (x : ℝ) + 1) / (x : ℝ) = 3 * (1 + 1 / (3 * (x : ℝ))) := by
      field_simp
    rw [hrew, mul_pow] at hdiv
    have hu_nn : 0 ≤ 1 / (3 * (x : ℝ)) := by positivity
    have hAu : (A : ℝ) * (1 / (3 * (x : ℝ))) ≤ 1 / 2 := by
      have hMx : (M : ℝ) * (2 : ℝ) ^ M ≤ (x : ℝ) := by exact_mod_cast hx_ge
      have hAM_R : (A : ℝ) ≤ (M : ℝ) := by exact_mod_cast hAM
      have h2M_ge : (2 : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast (calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM)
      have hx_ge_2M : 2 * (M : ℝ) ≤ (x : ℝ) := by nlinarith
      rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hbern := bernoulli_upper_half (1 / (3 * (x : ℝ))) hu_nn A hAu
    have herr_lt : (3 : ℝ) ^ A * (2 * (A : ℝ) * (1 / (3 * (x : ℝ)))) < 1 := by
      have h3A_lt_R : (3 : ℝ) ^ A < (2 : ℝ) ^ M := by exact_mod_cast h3_lt
      have hAM_R : (A : ℝ) ≤ (M : ℝ) := by exact_mod_cast hAM
      have hMxR : (M : ℝ) * (2 : ℝ) ^ M ≤ (x : ℝ) := by exact_mod_cast hx_ge
      have hnum_lt : 2 * (A : ℝ) * (3 : ℝ) ^ A < 3 * (x : ℝ) := by
        by_cases hA0 : A = 0
        · rw [hA0]; simp; linarith
        · have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
          have h1 : 2 * (A : ℝ) * (3 : ℝ) ^ A < 2 * (A : ℝ) * (2 : ℝ) ^ M := by
            exact mul_lt_mul_of_pos_left h3A_lt_R (by positivity)
          have h2 : 2 * (A : ℝ) * (2 : ℝ) ^ M ≤ 2 * (M : ℝ) * (2 : ℝ) ^ M := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
            nlinarith
          have hMpos : (0 : ℝ) < (M : ℝ) * (2 : ℝ) ^ M := by positivity
          linarith
      calc (3 : ℝ) ^ A * (2 * (A : ℝ) * (1 / (3 * (x : ℝ))))
          = (2 * (A : ℝ) * (3 : ℝ) ^ A) / (3 * (x : ℝ)) := by ring
        _ < (3 * (x : ℝ)) / (3 * (x : ℝ)) := by
            exact div_lt_div_of_pos_right hnum_lt (by positivity)
        _ = 1 := div_self (by positivity)
    have h3A_add : (3 : ℝ) ^ A + 1 ≤ (2 : ℝ) ^ M := by
      exact_mod_cast Nat.succ_le_of_lt h3_lt
    have hmul_upper : (3 : ℝ) ^ A * (1 + 1 / (3 * (x : ℝ))) ^ A ≤
        (3 : ℝ) ^ A + (3 : ℝ) ^ A * (2 * (A : ℝ) * (1 / (3 * (x : ℝ)))) := by
      calc (3 : ℝ) ^ A * (1 + 1 / (3 * (x : ℝ))) ^ A
          ≤ (3 : ℝ) ^ A * (1 + 2 * (A : ℝ) * (1 / (3 * (x : ℝ)))) :=
            mul_le_mul_of_nonneg_left hbern (by positivity)
        _ = (3 : ℝ) ^ A + (3 : ℝ) ^ A * (2 * (A : ℝ) * (1 / (3 * (x : ℝ)))) := by ring
    linarith
  rw [valleyWords, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [← wordOnes_shortcutItinerary_eq_filter_true M x]
  exact hA_gt

/-- **Principal Declaration 1 (`forward_dyadic_valley_cone_exponential_measure_decay`):**
For every horizon `M ≥ 1`:
1. `valleyWords M` has exact cardinality `∑_{2^M < 3^A} choose M A`;
2. `((valleyWords M).card : ℝ) ≤ 2^((19 / 20 : ℝ) * M)` (`19/20 = 0.95` exact Chernoff exponent);
3. Every `x ≥ M * 2^M` staying `≥ x` for `M` shortcut steps lands in `valleyWords M`. -/
theorem forward_dyadic_valley_cone_exponential_measure_decay (M : ℕ) (hM : 1 ≤ M) :
    (valleyWords M).card =
        ∑ A ∈ (Finset.range (M + 1)).filter (fun A => 2 ^ M < 3 ^ A), Nat.choose M A ∧
      ((valleyWords M).card : ℝ) ≤ (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) ∧
      (∀ x : ℕ, IsNonDroppingFor M x → M * 2 ^ M ≤ x → terrasVec M x ∈ valleyWords M) := by
  refine ⟨valleyWords_card_eq_sum M, valley_sum_le_rpow M, fun x hnd hx => ?_⟩
  exact nonDroppingFor_mem_valleyWords M x hM hnd hx

/-! ## 3. Period-Free Dyadic-Shell Tiling & Global `O(X^{0.95})` Sparsity -/

private lemma collatzShortcut_add_two_pow :
    ∀ (M x q : ℕ), shortcutItinerary M (x + 2 ^ M * q) = shortcutItinerary M x
  | 0, _, _ => rfl
  | M + 1, x, q => by
    rw [shortcutItinerary, shortcutItinerary]
    have hpow : 2 ^ (M + 1) * q = 2 * (2 ^ M * q) := by rw [pow_succ', mul_assoc]
    have hmod : (x + 2 ^ (M + 1) * q) % 2 = x % 2 := by
      rw [hpow, Nat.add_mul_mod_self_left]
    have hdec : decide ((x + 2 ^ (M + 1) * q) % 2 = 1) = decide (x % 2 = 1) := by rw [hmod]
    rw [hdec]
    congr 1
    by_cases hev : x % 2 = 0
    · have hev' : (x + 2 ^ (M + 1) * q) % 2 = 0 := by omega
      have hdiv2 : (x + 2 ^ (M + 1) * q) / 2 = x / 2 + 2 ^ M * q := by
        rw [hpow, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have hnext : collatzShortcut (x + 2 ^ (M + 1) * q) = collatzShortcut x + 2 ^ M * q := by
        unfold collatzShortcut
        simp only [hev, hev', ↓reduceIte, hdiv2]
      rw [hnext, collatzShortcut_add_two_pow M]
    · have hev' : (x + 2 ^ (M + 1) * q) % 2 ≠ 0 := by omega
      have h3rew : 3 * (x + 2 ^ (M + 1) * q) + 1 = (3 * x + 1) + 2 * (2 ^ M * (3 * q)) := by
        rw [hpow]; ring
      have hdiv2 : (3 * (x + 2 ^ (M + 1) * q) + 1) / 2 = (3 * x + 1) / 2 + 2 ^ M * (3 * q) := by
        rw [h3rew, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have hnext : collatzShortcut (x + 2 ^ (M + 1) * q) = collatzShortcut x + 2 ^ M * (3 * q) := by
        unfold collatzShortcut
        simp only [hev, hev', ↓reduceIte, hdiv2]
      rw [hnext, collatzShortcut_add_two_pow M]

private lemma terrasVec_mod_pow2 (M x : ℕ) :
    terrasVec M x = terrasVec M (x % 2 ^ M) := by
  have h : shortcutItinerary M x = shortcutItinerary M (x % 2 ^ M) := by
    conv_lhs => rw [← Nat.mod_add_div x (2 ^ M), collatzShortcut_add_two_pow]
  ext i
  simp only [terrasVec, h]

private lemma div_and_terrasVec_inj (M x y : ℕ)
    (hdiv : x / 2 ^ M = y / 2 ^ M) (hter : terrasVec M x = terrasVec M y) : x = y := by
  have hmod_vec : terrasVec M (x % 2 ^ M) = terrasVec M (y % 2 ^ M) := by
    rw [← terrasVec_mod_pow2 M x, ← terrasVec_mod_pow2 M y, hter]
  have hbij := (terras_parity_vector_bijection_mod_pow2 M).2.injective
  have hx_lt : x % 2 ^ M < 2 ^ M := Nat.mod_lt x (pow_pos (by decide) M)
  have hy_lt : y % 2 ^ M < 2 ^ M := Nat.mod_lt y (pow_pos (by decide) M)
  have hfin : (⟨x % 2 ^ M, hx_lt⟩ : Fin (2 ^ M)) = ⟨y % 2 ^ M, hy_lt⟩ := hbij hmod_vec
  have hmod : x % 2 ^ M = y % 2 ^ M := Fin.mk.inj hfin
  rw [← Nat.div_add_mod x (2 ^ M), ← Nat.div_add_mod y (2 ^ M), hdiv, hmod]

private lemma lt_two_pow_sub_one_of_three_le : ∀ k : ℕ, 3 ≤ k → k < 2 ^ (k - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | k + 4, _ => by
    have ih := lt_two_pow_sub_one_of_three_le (k + 3) (by omega)
    have hrew : (k + 4) - 1 = (k + 3 - 1) + 1 := by omega
    rw [hrew, pow_succ']
    omega

private lemma dyadic_shell_nonDrop_bound (k : ℕ) (hk : 3 ≤ k) :
    let M := k - (Nat.log 2 k + 1)
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x)).card ≤
      2 ^ (k - M) * (valleyWords M).card ∧
    (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x)).card : ℝ) ≤
      (2 * (k : ℝ)) ^ (1 / 20 : ℝ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ)) := by
  intro M
  have hlt_km1 : k < 2 ^ (k - 1) := lt_two_pow_sub_one_of_three_le k hk
  have hlog_lt : Nat.log 2 k < k - 1 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt_km1
  have hM_ge : 1 ≤ M := by dsimp [M]; omega
  have hMk : M ≤ k := Nat.sub_le k _
  let φ : ℕ → ℕ × (Fin M → Bool) := fun x => (x / 2 ^ M, terrasVec M x)
  let S_k := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
    (fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x)
  let T_k := Finset.Ico (2 ^ (k - M)) (2 * 2 ^ (k - M)) ×ˢ valleyWords M
  have hcard_nat : S_k.card ≤ 2 ^ (k - M) * (valleyWords M).card := by
    have hinj : Set.InjOn φ (S_k : Set ℕ) := by
      intro x _ y _ hxy
      have h1 : x / 2 ^ M = y / 2 ^ M := (Prod.ext_iff.mp hxy).1
      have h2 : terrasVec M x = terrasVec M y := (Prod.ext_iff.mp hxy).2
      exact div_and_terrasVec_inj M x y h1 h2
    have hsub : S_k.image φ ⊆ T_k := by
      intro p hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_product, Finset.mem_Ico]
      have h2M_pos : 0 < 2 ^ M := pow_pos (by decide) M
      have h2k_eq : 2 ^ k = 2 ^ (k - M) * 2 ^ M := by
        rw [← pow_add, Nat.sub_add_cancel hMk]
      have h2k1_eq : 2 ^ (k + 1) = (2 * 2 ^ (k - M)) * 2 ^ M := by
        rw [pow_succ', h2k_eq]; ring
      have hdiv_lo : 2 ^ (k - M) ≤ x / 2 ^ M := by
        rw [Nat.le_div_iff_mul_le h2M_pos, ← h2k_eq]
        exact hx.1.1
      have hdiv_hi : x / 2 ^ M < 2 * 2 ^ (k - M) := by
        rw [Nat.div_lt_iff_lt_mul h2M_pos, ← h2k1_eq]
        exact hx.1.2
      have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow k 2 (by decide)) hx.1.1
      have hk_lt_log : k < 2 ^ (Nat.log 2 k + 1) :=
        Nat.lt_pow_succ_log_self (by decide) k
      have hM_x : M * 2 ^ M ≤ x := by
        have h1 : M * 2 ^ M ≤ k * 2 ^ M := Nat.mul_le_mul_right _ hMk
        have h2 : k * 2 ^ M < 2 ^ (Nat.log 2 k + 1) * 2 ^ M :=
          Nat.mul_lt_mul_of_pos_right hk_lt_log h2M_pos
        have h3 : 2 ^ (Nat.log 2 k + 1) * 2 ^ M = 2 ^ k := by
          rw [← pow_add, show Nat.log 2 k + 1 + M = k by dsimp [M]; omega]
        omega
      have hval : terrasVec M x ∈ valleyWords M :=
        nonDroppingFor_mem_valleyWords M x hM_ge ⟨hx1, fun t _ => hx.2 t⟩ hM_x
      exact ⟨⟨hdiv_lo, hdiv_hi⟩, hval⟩
    have hT_card : T_k.card = 2 ^ (k - M) * (valleyWords M).card := by
      rw [Finset.card_product, Nat.card_Ico]
      congr 1
      omega
    calc S_k.card
        = (S_k.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ T_k.card := Finset.card_le_card hsub
      _ = 2 ^ (k - M) * (valleyWords M).card := hT_card
  refine ⟨hcard_nat, ?_⟩
  have hvalR := valley_sum_le_rpow M
  have hkM : k - M = Nat.log 2 k + 1 := by dsimp [M]; omega
  have hcast : (S_k.card : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 k + 1 : ℕ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) := by
    calc (S_k.card : ℝ)
        ≤ ((2 ^ (k - M) * (valleyWords M).card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = (2 : ℝ) ^ (k - M) * ((valleyWords M).card : ℝ) := by push_cast; rfl
      _ ≤ (2 : ℝ) ^ (Nat.log 2 k + 1 : ℕ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) := by
          rw [hkM]
          exact mul_le_mul_of_nonneg_left hvalR (by positivity)
  have h2pow_eq :
      (2 : ℝ) ^ (Nat.log 2 k + 1 : ℕ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) =
        (2 : ℝ) ^ ((1 / 20 : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ)) *
          (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (Nat.log 2 k + 1), ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1
    have hMR : (M : ℝ) = (k : ℝ) - ((Nat.log 2 k + 1 : ℕ) : ℝ) := by
      have : Nat.log 2 k + 1 ≤ k := by omega
      have hcast_eq : ((k - (Nat.log 2 k + 1) : ℕ) : ℝ) = (k : ℝ) - ((Nat.log 2 k + 1 : ℕ) : ℝ) :=
        Nat.cast_sub this
      exact hcast_eq
    rw [hMR]
    ring
  have hlog_le : (2 : ℝ) ^ (Nat.log 2 k + 1 : ℕ) ≤ 2 * (k : ℝ) := by
    have hk_pos : 0 < k := by omega
    have hnat : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hnat2 : 2 ^ (Nat.log 2 k + 1) ≤ 2 * k := by rw [pow_succ']; omega
    exact_mod_cast hnat2
  have hrpow_log :
      (2 : ℝ) ^ ((1 / 20 : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ)) ≤ (2 * (k : ℝ)) ^ (1 / 20 : ℝ) := by
    have h1 : (2 : ℝ) ^ ((1 / 20 : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ)) =
        ((2 : ℝ) ^ (Nat.log 2 k + 1 : ℕ)) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) (Nat.log 2 k + 1), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hlog_le (by norm_num)
  rw [h2pow_eq] at hcast
  exact hcast.trans (mul_le_mul_of_nonneg_right hrpow_log (by positivity))

private lemma r_19_20_ge_three_halves :
    (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (19 / 20 : ℝ) := by
  have hnat : 3 ^ 20 ≤ 2 ^ 19 * 2 ^ 20 := by norm_num
  have hpow : ((3 / 2 : ℝ)) ^ (20 : ℕ) ≤ ((2 : ℝ) ^ (19 / 20 : ℝ)) ^ (20 : ℕ) := by
    have hr : ((2 : ℝ) ^ (19 / 20 : ℝ)) ^ (20 : ℕ) = (2 : ℝ) ^ (19 : ℕ) := by
      rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hr, div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast hnat
  exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 20 ≠ 0)).mp hpow

private lemma periodic_min_stays_nonDropping {S x₀ : ℕ} (hS : 1 ≤ S)
    (hper : Nat.iterate collatzShortcut S x₀ = x₀)
    (hmin : ∀ t < S, x₀ ≤ Nat.iterate collatzShortcut t x₀) :
    ∀ t : ℕ, x₀ ≤ Nat.iterate collatzShortcut t x₀ := by
  have hmul : ∀ q r : ℕ, Nat.iterate collatzShortcut (q * S + r) x₀ =
      Nat.iterate collatzShortcut r x₀ := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show (q + 1) * S + r = (q * S + r) + S by ring, Function.iterate_add_apply, hper, ih]
  intro t
  have hdiv : (t / S) * S + t % S = t := by rw [mul_comm]; exact Nat.div_add_mod t S
  rw [← hdiv, hmul]
  exact hmin (t % S) (Nat.mod_lt t hS)

private lemma nonDroppingSeedsIn_global_bound (X : ℕ) (hX : 2 ≤ X) :
    ((nonDroppingSeedsIn X).card : ℝ) ≤
      15 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := by
  set L : ℕ := Nat.log 2 X + 1
  have hL_ge2 : 2 ≤ L := by
    have : 1 ≤ Nat.log 2 X := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
    omega
  have hX_lt : X < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) X
  have h2pow_le_2X : (2 : ℝ) ^ L ≤ 2 * (X : ℝ) := by
    have : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
    have : 2 ^ L ≤ 2 * X := by dsimp [L]; rw [pow_succ']; omega
    exact_mod_cast this
  have hLR_le : (L : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 + 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2L1 : (2 : ℝ) ^ (L - 1) ≤ (X : ℝ) := by
      have : L - 1 = Nat.log 2 X := by omega
      rw [this]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_pow : Real.log ((2 : ℝ) ^ (L - 1)) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) h2L1
    rw [Real.log_pow] at hlog_pow
    have hLm1 : ((L - 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      exact hlog_pow
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := Nat.cast_sub (by omega)
    linarith
  let P : ℕ → Prop := fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x
  have hsub : nonDroppingSeedsIn X ⊆
      ((Finset.Ico 1 8).filter P) ∪
        ((Finset.Ico 3 L).biUnion fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P) := by
    intro x hx
    rw [nonDroppingSeedsIn, Finset.mem_filter, Finset.mem_Icc] at hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion]
    by_cases hx8 : x < 8
    · left
      exact ⟨⟨hx.1.1, hx8⟩, hx.2⟩
    · right
      set k := Nat.log 2 x
      have hk3 : 3 ≤ k := by
        exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
      have hkx_lt : x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) x
      have h2k_le : 2 ^ k ≤ x := Nat.pow_log_le_self 2 (by omega)
      have hkL : k < L := by
        by_contra hge
        have hLk : L ≤ k := by omega
        have h2L : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hLk
        omega
      refine ⟨k, Finset.mem_Ico.mpr ⟨hk3, hkL⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h2k_le, hkx_lt⟩, hx.2⟩⟩
  have hcard_le :
      ((nonDroppingSeedsIn X).card : ℝ) ≤
        (((Finset.Ico 1 8).filter P).card : ℝ) +
          ∑ k ∈ Finset.Ico 3 L, (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card : ℝ) := by
    have h1 : (nonDroppingSeedsIn X).card ≤
        ((Finset.Ico 1 8).filter P).card +
          ((Finset.Ico 3 L).biUnion fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 :
        ((Finset.Ico 3 L).biUnion fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card ≤
          ∑ k ∈ Finset.Ico 3 L, ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card :=
      Finset.card_biUnion_le
    exact_mod_cast le_trans h1 (Nat.add_le_add_left h2 _)
  have hsmall : (((Finset.Ico 1 8).filter P).card : ℝ) ≤ 7 := by
    have : ((Finset.Ico 1 8).filter P).card ≤ 7 :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    exact_mod_cast this
  set r : ℝ := (2 : ℝ) ^ (19 / 20 : ℝ)
  have hr_ge : (3 / 2 : ℝ) ≤ r := r_19_20_ge_three_halves
  have hsum_shells :
      ∑ k ∈ Finset.Ico 3 L, (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card : ℝ) ≤
        (2 * (L : ℝ)) ^ (1 / 20 : ℝ) * ∑ k ∈ Finset.range L, r ^ k := by
    calc ∑ k ∈ Finset.Ico 3 L, (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card : ℝ)
        ≤ ∑ k ∈ Finset.Ico 3 L, (2 * (L : ℝ)) ^ (1 / 20 : ℝ) * r ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          have hk_bd := (dyadic_shell_nonDrop_bound k hk.1).2
          have hkL : (2 * (k : ℝ)) ^ (1 / 20 : ℝ) ≤ (2 * (L : ℝ)) ^ (1 / 20 : ℝ) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            have : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk.2.le
            linarith
          have hrk : (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ)) = r ^ k := by
            dsimp [r]
            rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
          rw [hrk] at hk_bd
          exact hk_bd.trans (mul_le_mul_of_nonneg_right hkL (by positivity))
      _ = (2 * (L : ℝ)) ^ (1 / 20 : ℝ) * ∑ k ∈ Finset.Ico 3 L, r ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (L : ℝ)) ^ (1 / 20 : ℝ) * ∑ k ∈ Finset.range L, r ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            fun _ _ _ => by positivity
  have hgeom : ∑ k ∈ Finset.range L, r ^ k ≤ 2 * r ^ L := by
    have hr1 : r ≠ 1 := by linarith
    have hgs := geom_sum_mul r L
    have hpos : 0 < r - 1 := by linarith
    have hsum_eq : ∑ k ∈ Finset.range L, r ^ k = (r ^ L - 1) / (r - 1) := by
      rw [eq_div_iff hpos.ne']
      exact hgs
    rw [hsum_eq, div_le_iff₀ hpos]
    have hrL_nn : 0 ≤ r ^ L := by positivity
    nlinarith
  have hrL_bd : r ^ L ≤ 2 * (X : ℝ) ^ (19 / 20 : ℝ) := by
    have hrL_eq : r ^ L = ((2 : ℝ) ^ L) ^ (19 / 20 : ℝ) := by
      dsimp [r]
      rw [← Real.rpow_natCast _ L, ← Real.rpow_natCast (2 : ℝ) L,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
    rw [hrL_eq]
    have h1 : ((2 : ℝ) ^ L) ^ (19 / 20 : ℝ) ≤ (2 * (X : ℝ)) ^ (19 / 20 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2pow_le_2X (by norm_num)
    have h2 : (2 * (X : ℝ)) ^ (19 / 20 : ℝ) = (2 : ℝ) ^ (19 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) :=
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)
    have h2r_le2 : (2 : ℝ) ^ (19 / 20 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2r_le2
    calc ((2 : ℝ) ^ L) ^ (19 / 20 : ℝ)
        ≤ (2 : ℝ) ^ (19 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := by linarith
      _ ≤ 2 * (X : ℝ) ^ (19 / 20 : ℝ) := mul_le_mul_of_nonneg_right h2r_le2 (by positivity)
  have h2L_bd : (2 * (L : ℝ)) ^ (1 / 20 : ℝ) ≤ 2 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg L)]
    have h2_20 : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 20 : ℝ) ≤ 1)
    have hL_20 : (L : ℝ) ^ (1 / 20 : ℝ) ≤ (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg L) hLR_le (by norm_num)
    exact mul_le_mul h2_20 hL_20 (by positivity) (by norm_num)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
    have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    exact Real.one_le_rpow this (by norm_num)
  have hlog_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) := by
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbase : 1 ≤ Real.log (X : ℝ) / Real.log 2 + 2 := by
      have : 0 ≤ Real.log (X : ℝ) / Real.log 2 := div_nonneg hlogX_nn hlog2.le
      linarith
    exact Real.one_le_rpow hbase (by norm_num)
  have h7_le : (7 : ℝ) ≤ 7 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := by
    nlinarith [mul_le_mul hlog_ge1 hX_ge1 (by norm_num) (by positivity)]
  have hshell_final :
      ∑ k ∈ Finset.Ico 3 L, (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card : ℝ) ≤
        8 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := by
    calc ∑ k ∈ Finset.Ico 3 L, (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter P).card : ℝ)
        ≤ (2 * (L : ℝ)) ^ (1 / 20 : ℝ) * (2 * r ^ L) :=
          hsum_shells.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ ≤ (2 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ)) * (2 * (2 * (X : ℝ) ^ (19 / 20 : ℝ))) := by
          refine mul_le_mul h2L_bd ?_ (by positivity) (by positivity)
          linarith
      _ = 8 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := by ring
  linarith

/-- **Principal Declaration 2 (`unconditional_period_free_cycle_minimum_sublinear_sparsity`):**
Proves unconditionally across ALL cycle periods `S ≥ 1` simultaneously:
1. Every dyadic shell `[2^k, 2^(k+1))` (`k ≥ 3`) contains at most `2^(k - M) * (valleyWords M).card`
   (`≤ (2k)^(1/20) * 2^((19/20) k)`) non-dropping seeds;
2. Globally for every `X ≥ 2`, non-dropping seeds in `[1, X]` obey
   `≤ 15 * (log₂ X + 2)^(1/20) * X^(19/20)`;
3. Every `collatzShortcut` cycle minimum `x₀ ≤ X` of any period `S ≥ 1` belongs to `nonDroppingSeedsIn X`. -/
theorem unconditional_period_free_cycle_minimum_sublinear_sparsity :
    (∀ k : ℕ, 3 ≤ k →
      let M := k - (Nat.log 2 k + 1)
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x)).card ≤
        2 ^ (k - M) * (valleyWords M).card ∧
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x)).card : ℝ) ≤
        (2 * (k : ℝ)) ^ (1 / 20 : ℝ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ))) ∧
    (∀ X : ℕ, 2 ≤ X →
      ((nonDroppingSeedsIn X).card : ℝ) ≤
        15 * (Real.log (X : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ)) ∧
    (∀ S x₀ X : ℕ, 1 ≤ S → 1 ≤ x₀ → x₀ ≤ X →
      Nat.iterate collatzShortcut S x₀ = x₀ →
      (∀ t < S, x₀ ≤ Nat.iterate collatzShortcut t x₀) →
      x₀ ∈ nonDroppingSeedsIn X) := by
  refine ⟨dyadic_shell_nonDrop_bound, nonDroppingSeedsIn_global_bound, ?_⟩
  intro S x₀ X hS hx₀ hxX hper hmin
  rw [nonDroppingSeedsIn, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hx₀, hxX⟩, periodic_min_stays_nonDropping hS hper hmin⟩

/-! ## 4. Compression on Beukers `κ = 13` (`O(S^{13.30})`) & Subquadratic (`O(S^{1.90})`) Windows -/

private lemma shortcut_periodic_min_hasCollatzCycleWith (S x₀ : ℕ) (hx₀ : 1 ≤ x₀) (hS : 1 ≤ S)
    (hper : Nat.iterate collatzShortcut S x₀ = x₀)
    (hmin : ∀ t < S, x₀ ≤ Nat.iterate collatzShortcut t x₀) :
    HasCollatzCycleWith x₀ (wordOnes (shortcutItinerary S x₀)) S := by
  have hall_min := periodic_min_stays_nonDropping hS hper hmin
  have hm : 1 ≤ wordOnes (shortcutItinerary S x₀) := by
    by_contra hm0
    have hmz : wordOnes (shortcutItinerary S x₀) = 0 := by omega
    have hbohm : bohmShortNum (shortcutItinerary S x₀) = 0 := by
      have hgen : ∀ w : List Bool, wordOnes w = 0 → bohmShortNum w = 0 := by
        intro w hw
        induction w with
        | nil => rfl
        | cons b tl ih =>
          rw [wordOnes_cons] at hw
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hw
            simp [bohmShortNum, ih hw]
          · simp at hw
      exact hgen _ hmz
    have haff := collatz_orbit_affine_eq S x₀
    rw [hper, hmz, hbohm, pow_zero, one_mul, add_zero] at haff
    have h2 : 2 ≤ 2 ^ S := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
    nlinarith
  let y : ℕ → ℕ := fun t => Nat.iterate collatzShortcut t x₀
  let oddIdx : Finset ℕ := (Finset.range S).filter (fun j => y j % 2 = 1)
  let evenIdx : Finset ℕ := (Finset.range S).filter (fun j => y j % 2 = 0)
  have hcard_odd : oddIdx.card = wordOnes (shortcutItinerary S x₀) := by
    have hgen : ∀ T z, ((Finset.range T).filter (fun j => Nat.iterate collatzShortcut j z % 2 = 1)).card =
        wordOnes (shortcutItinerary T z) := by
      intro T
      induction T with
      | zero => intro z; simp [shortcutItinerary, wordOnes]
      | succ T ih =>
        intro z
        rw [shortcutItinerary, wordOnes_cons]
        have hpart : (Finset.range (T + 1)).filter (fun j => Nat.iterate collatzShortcut j z % 2 = 1) =
            (if z % 2 = 1 then {0} else ∅) ∪
              ((Finset.range T).filter (fun j => Nat.iterate collatzShortcut j (collatzShortcut z) % 2 = 1)).map
                ⟨Nat.succ, Nat.succ_injective⟩ := by
          ext j
          cases j with
          | zero => by_cases hz : z % 2 = 1 <;> simp [hz]
          | succ k => by_cases hz : z % 2 = 1 <;> simp [hz, Function.iterate_succ_apply]
        rw [hpart, Finset.card_union_of_disjoint]
        · rw [Finset.card_map, ih (collatzShortcut z)]
          by_cases hz : z % 2 = 1 <;> simp [hz]
        · by_cases hz : z % 2 = 1 <;> simp [hz, Finset.disjoint_left]
    exact hgen S x₀
  have hpart_oe : oddIdx ∪ evenIdx = Finset.range S := by
    ext j
    simp only [oddIdx, evenIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    omega
  have hdisj : Disjoint oddIdx evenIdx := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [oddIdx, evenIdx, Finset.mem_filter] at h1 h2
    omega
  have hprod_shift : ∏ j ∈ Finset.range S, y (j + 1) = ∏ j ∈ Finset.range S, y j := by
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hS
    rw [Finset.prod_range_succ, Finset.prod_range_succ']
    have hyK1 : y (K + 1) = y 0 := by simpa [y] using hper
    rw [hyK1, mul_comm]
  have hprod_two : ∏ j ∈ Finset.range S, (2 * y (j + 1)) = 2 ^ S * ∏ j ∈ Finset.range S, y j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hprod_shift]
  have hprod_step : ∏ j ∈ Finset.range S, (2 * y (j + 1)) =
      (∏ j ∈ oddIdx, (3 * y j + 1)) * ∏ j ∈ evenIdx, y j := by
    rw [← hpart_oe, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      have hy1 : y (j + 1) = collatzShortcut (y j) := Function.iterate_succ_apply' collatzShortcut j x₀
      rw [hy1]
      unfold collatzShortcut
      simp only [show ¬ (y j % 2 = 0) by omega, ↓reduceIte]
      omega
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      have hy1 : y (j + 1) = collatzShortcut (y j) := Function.iterate_succ_apply' collatzShortcut j x₀
      rw [hy1]
      unfold collatzShortcut
      simp only [hj.2, ↓reduceIte]
      omega
  have hprod_rhs : 2 ^ S * ∏ j ∈ Finset.range S, y j =
      (2 ^ S * ∏ j ∈ oddIdx, y j) * ∏ j ∈ evenIdx, y j := by
    rw [← hpart_oe, Finset.prod_union hdisj]
    ring
  have heven_pos : 0 < ∏ j ∈ evenIdx, y j :=
    Finset.prod_pos fun j _ => lt_of_lt_of_le hx₀ (hall_min j)
  have hodd_prod : ∏ j ∈ oddIdx, (3 * y j + 1) = 2 ^ S * ∏ j ∈ oddIdx, y j := by
    have hmul : (∏ j ∈ oddIdx, (3 * y j + 1)) * ∏ j ∈ evenIdx, y j =
        (2 ^ S * ∏ j ∈ oddIdx, y j) * ∏ j ∈ evenIdx, y j := by
      rw [← hprod_step, hprod_two, hprod_rhs]
    exact Nat.mul_right_cancel heven_pos hmul
  let e : Fin (wordOnes (shortcutItinerary S x₀)) ≃o oddIdx :=
    oddIdx.orderIsoOfFin hcard_odd
  let x : Fin (wordOnes (shortcutItinerary S x₀)) → ℕ := fun i => y (e i).1
  refine ⟨hx₀, hm, hS, x, fun i => hall_min (e i).1, ?_⟩
  have hperm_lhs : ∏ i : Fin (wordOnes (shortcutItinerary S x₀)), (3 * x i + 1) =
      ∏ j ∈ oddIdx, (3 * y j + 1) := by
    rw [← Finset.prod_coe_sort oddIdx]
    exact Fintype.prod_equiv e (fun i => 3 * x i + 1) (fun j : oddIdx => 3 * y j.1 + 1) fun _ => rfl
  have hperm_rhs : ∏ i : Fin (wordOnes (shortcutItinerary S x₀)), x i =
      ∏ j ∈ oddIdx, y j := by
    rw [← Finset.prod_coe_sort oddIdx]
    exact Fintype.prod_equiv e (fun i => x i) (fun j : oddIdx => y j.1) fun _ => rfl
  rw [hperm_lhs, hperm_rhs, hodd_prod]

/-- **Principal Declaration 3 (`unconditional_valley_seed_compression_on_subquadratic_and_beukers_windows`):**
Unifies Declaration 2 with `collatz_cycle_kappa13_and_parametric_min_cap` (`κ = 13`):
1. Every `collatzShortcut` cycle minimum `(S, x₀)` obeys `x₀ ≤ (C₁₃ / 3) * S^14` and lies inside
   `nonDroppingSeedsIn ⌊(C₁₃ / 3) * S^14⌋`;
2. On the Beukers `κ = 13` box `[1, ⌊(C₁₃ / 3) * S^14⌋]` (`S ≥ 2`), candidate cycle minima obey
   the sublinear exponent `(14 * 19/20) = 133/10` (`S^{13.30}`);
3. On any subquadratic box `[1, ⌊(2 / 5) * S^2⌋]` (`S ≥ 3`), candidate cycle minima obey
   the strictly subquadratic bound `15 * (log₂((2/5) S^2) + 2)^(1/20) * ((2/5) S^2)^(19/20)` (`O(S^{1.90} log^{1/20} S) = o(S^2)`). -/
theorem unconditional_valley_seed_compression_on_subquadratic_and_beukers_windows :
    (∃ C₁₃ : ℝ, 0 < C₁₃ ∧
      (∀ S x₀ : ℕ, 1 ≤ S → 1 ≤ x₀ →
        Nat.iterate collatzShortcut S x₀ = x₀ →
        (∀ t < S, x₀ ≤ Nat.iterate collatzShortcut t x₀) →
        (x₀ : ℝ) ≤ (C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ) ∧
        x₀ ∈ nonDroppingSeedsIn (Nat.floor ((C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)))) ∧
      (∀ S : ℕ, 2 ≤ S → 2 ≤ Nat.floor ((C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)) →
        ((nonDroppingSeedsIn (Nat.floor ((C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)))).card : ℝ) ≤
          15 * (Real.log ((C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)) / Real.log 2 + 2) ^ (1 / 20 : ℝ) *
            ((C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)) ^ (19 / 20 : ℝ))) ∧
    (∀ S : ℕ, 3 ≤ S →
      ((nonDroppingSeedsIn (Nat.floor ((2 / 5 : ℝ) * (S : ℝ) ^ (2 : ℝ)))).card : ℝ) ≤
        15 * (Real.log ((2 / 5 : ℝ) * (S : ℝ) ^ (2 : ℝ)) / Real.log 2 + 2) ^ (1 / 20 : ℝ) *
          ((2 / 5 : ℝ) * (S : ℝ) ^ (2 : ℝ)) ^ (19 / 20 : ℝ)) := by
  obtain ⟨C₁₃, hC13_pos, hcap13⟩ := collatz_cycle_kappa13_and_parametric_min_cap.2
  have hbox_bound : ∀ X_real : ℝ, 2 ≤ Nat.floor X_real → 0 ≤ X_real →
      ((nonDroppingSeedsIn (Nat.floor X_real)).card : ℝ) ≤
        15 * (Real.log X_real / Real.log 2 + 2) ^ (1 / 20 : ℝ) * X_real ^ (19 / 20 : ℝ) := by
    intro X_real hfl hXnn
    have h1 := nonDroppingSeedsIn_global_bound (Nat.floor X_real) hfl
    have hfl_le : ((Nat.floor X_real : ℕ) : ℝ) ≤ X_real := Nat.floor_le hXnn
    have hfl_pos : (0 : ℝ) < (Nat.floor X_real : ℝ) := by
      exact_mod_cast (by omega : 0 < Nat.floor X_real)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : Real.log ((Nat.floor X_real : ℕ) : ℝ) / Real.log 2 + 2 ≤
        Real.log X_real / Real.log 2 + 2 := by
      have := Real.log_le_log hfl_pos hfl_le
      nlinarith [div_le_div_of_nonneg_right this hlog2.le]
    have hr1 :
        (Real.log ((Nat.floor X_real : ℕ) : ℝ) / Real.log 2 + 2) ^ (1 / 20 : ℝ) ≤
          (Real.log X_real / Real.log 2 + 2) ^ (1 / 20 : ℝ) := by
      refine Real.rpow_le_rpow ?_ hlog_le (by norm_num)
      have hlogfl : 0 ≤ Real.log ((Nat.floor X_real : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.floor X_real))
      have : 0 ≤ Real.log ((Nat.floor X_real : ℕ) : ℝ) / Real.log 2 := div_nonneg hlogfl hlog2.le
      linarith
    have hr2 : ((Nat.floor X_real : ℕ) : ℝ) ^ (19 / 20 : ℝ) ≤ X_real ^ (19 / 20 : ℝ) :=
      Real.rpow_le_rpow hfl_pos.le hfl_le (by norm_num)
    have hprod := mul_le_mul hr1 hr2 (Real.rpow_nonneg hfl_pos.le _)
      (Real.rpow_nonneg (by
        have hlogfl : 0 ≤ Real.log ((Nat.floor X_real : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.floor X_real))
        have h1 : 0 ≤ Real.log X_real / Real.log 2 :=
          div_nonneg (le_trans hlogfl (Real.log_le_log hfl_pos hfl_le)) hlog2.le
        linarith) _)
    linarith
  refine ⟨⟨C₁₃, hC13_pos, ?_, ?_⟩, ?_⟩
  · intro S x₀ hS hx₀ hper hmin
    have hcyc := shortcut_periodic_min_hasCollatzCycleWith S x₀ hx₀ hS hper hmin
    have hbd := (hcap13 x₀ (wordOnes (shortcutItinerary S x₀)) S hcyc).2
    refine ⟨hbd, ?_⟩
    rw [nonDroppingSeedsIn, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hx₀, Nat.le_floor hbd⟩, periodic_min_stays_nonDropping hS hper hmin⟩
  · intro S _ hfl
    exact hbox_bound _ hfl
      (mul_nonneg (div_nonneg hC13_pos.le (by norm_num)) (Real.rpow_nonneg (Nat.cast_nonneg S) _))
  · intro S hS3
    have hge_two : (2 : ℝ) ≤ (2 / 5 : ℝ) * (S : ℝ) ^ (2 : ℝ) := by
      have hS_R : (3 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS3
      have hsq : (9 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
      have hrp : (S : ℝ) ^ (2 : ℝ) = (S : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [hrp]
      nlinarith
    have hfl2 : 2 ≤ Nat.floor ((2 / 5 : ℝ) * (S : ℝ) ^ (2 : ℝ)) :=
      Nat.le_floor hge_two
    exact hbox_bound _ hfl2 (by linarith)

end PostTaoBridge.PeriodFreeValleySparsity
