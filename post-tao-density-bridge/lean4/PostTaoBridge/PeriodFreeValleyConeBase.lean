/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.SubQuinticNecklaceCollapse
import PostTaoBridge.SyracuseShellFoundations

/-!
# Period-Free Forward `2`-Adic Valley Cone Base (`Track 6A` Base)

Isolates the foundational valley-word definitions (`valleyWords`, `IsNonDroppingFor`,
`nonDroppingSeedsIn`), exact `(12, 7, 19)` Chernoff binomial bound, and forward
trajectory non-dropping projection (`forward_dyadic_valley_cone_exponential_measure_decay`)
extracted from `PostTaoBridge.PeriodFreeValleySparsity` in the same namespace
`PostTaoBridge.PeriodFreeValleySparsity`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.PeriodFreeValleySparsity

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.GeomCycleParameterExplosion
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.SubQuinticNecklaceCollapse
open PostTaoBridge.SyracuseShellFoundations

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

end PostTaoBridge.PeriodFreeValleySparsity

/- APAF Bioinformatics | PeriodFreeValleyConeBase.lean | Approved | 2026-12-26 -/
