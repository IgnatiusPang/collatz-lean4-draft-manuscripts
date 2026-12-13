/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.CycleWordEntropyAnnihilation

/-!
# Track A7 (Module 2A Base): Strict-Valley Drift Ceiling, Window Factorisation, & Minimax Floors

Foundational unconditional lemmas supporting `StrictValleyPairwiseABCRepulsion`:

1. **Strict-Valley Drift Ceiling & Endpoint Lock:**
   `IsStrictValleyWord w` (`∀ 1 ≤ t ≤ w.length, 2^t < 3^(wordOnes (w.take t))`) implies
   `2 * bohmShortNum w ≤ wordOnes w * 3^(wordOnes w)` and
   `2^S * x_S ≤ 3^A * (2^(K + 1) + 2 * A)` for every shell survivor `x₀ < 2^(K + 1)`.
2. **Exact Localised Window-Difference Factorisation & Post-Exhaustion Uniqueness:**
   Proves `bohmShortNum_inj_of_length_ones`, `word_eq_shortcutItinerary_of_dvd`,
   `C_S(w') - C_S(w) = 2^p₁ * 3^(wordOnes suff) * U` (`0 < |U| < 6^W`), shared-prefix
   divisibility `2^p₁ ∣ (x'₀ - x₀)`, window drift `2 * |ΔC| < W * 3^A`, and unconditional
   non-coalescence `x'_S ≠ x_S` whenever `W ≤ 2^(p₁ + 1)` or `W ≤ 2 * |x'₀ - x₀|`.
3. **Anti-Treadmill Floor Lemmas (`Paper 153 Guardrail B` & `Guardrail G3`):**
   `949 / 1051 ≤ max (1 - (1 - h) c) (h c / 2)` for `h ∈ [949/1000, 1]` (`81/100 < 949/1051`),
   and suffix length `K < α * K - W` for `W ≤ ((α - 3) / log₂ 6) * K`.
-/

namespace PostTaoBridge.StrictValleyDriftBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CycleWordEntropyAnnihilation

/-! ## 1. Strict-Valley Drift Ceiling & Endpoint Lock -/

/-- Strict-valley ballot predicate: every nonempty prefix `w.take t` satisfies `2^t < 3^(A_t)`. -/
def IsStrictValleyWord (w : List Bool) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ w.length → 2 ^ t < 3 ^ wordOnes (w.take t)

lemma wordOnes_append (u v : List Bool) :
    wordOnes (u ++ v) = wordOnes u + wordOnes v := by
  induction u with
  | nil => simp [wordOnes]
  | cons b tl ih =>
    rw [List.cons_append, wordOnes_cons, wordOnes_cons, ih]
    omega

lemma bohmShortNum_append (u v : List Bool) :
    bohmShortNum (u ++ v) = 3 ^ wordOnes v * bohmShortNum u + 2 ^ u.length * bohmShortNum v := by
  induction u with
  | nil => simp [bohmShortNum]
  | cons b tl ih =>
    rw [List.cons_append, bohmShortNum, bohmShortNum, wordOnes_append, ih, List.length_cons]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add]
    · rw [pow_succ']; ring
    · rw [pow_add, pow_succ']; ring

lemma bohmShortNum_lt_three_pow (u : List Bool) :
    bohmShortNum u < 3 ^ u.length := by
  induction u with
  | nil => simp [bohmShortNum]
  | cons b tl ih =>
    rw [bohmShortNum, List.length_cons, pow_succ']
    have h3_le : 3 ^ wordOnes tl ≤ 3 ^ tl.length :=
      Nat.pow_le_pow_right (by decide) (by unfold wordOnes; exact List.count_le_length)
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add] <;> omega

private lemma isStrictValleyWord_of_append {u v : List Bool}
    (hw : IsStrictValleyWord (u ++ v)) : IsStrictValleyWord u := by
  intro t ht1 htu
  have hle : t ≤ (u ++ v).length := by rw [List.length_append]; omega
  have h := hw t ht1 hle
  rwa [List.take_append_of_le_length htu] at h

/-- **Unconditional Strict-Valley Drift Ceiling:**
Every strict-valley word `w` obeys `2 * bohmShortNum w ≤ wordOnes w * 3 ^ wordOnes w`. -/
theorem strict_valley_two_mul_bohmShortNum_le (w : List Bool) (hw : IsStrictValleyWord w) :
    2 * bohmShortNum w ≤ wordOnes w * 3 ^ wordOnes w := by
  induction w using List.reverseRecOn with
  | nil => simp [bohmShortNum]
  | append_singleton u b ih =>
    have ihu := ih (isStrictValleyWord_of_append hw)
    rw [bohmShortNum_append, wordOnes_append]
    cases b
    · have hb : wordOnes [false] = 0 := by decide
      have hc : bohmShortNum [false] = 0 := by decide
      rw [hb, hc, pow_zero, one_mul, mul_zero, add_zero, add_zero]
      exact ihu
    · have hb : wordOnes [true] = 1 := by decide
      have hc : bohmShortNum [true] = 1 := by decide
      have htop := hw (u.length + 1) (by omega) (by simp)
      have htake : (u ++ [true]).take (u.length + 1) = u ++ [true] :=
        List.take_of_length_le (by simp)
      rw [htake, wordOnes_append, hb] at htop
      rw [hb, hc, pow_one, mul_one]
      have hpow_split : 3 ^ (wordOnes u + 1) = 3 * 3 ^ wordOnes u := pow_succ' _ _
      have hmul3 : 2 * (3 * bohmShortNum u) ≤ 3 * (wordOnes u * 3 ^ wordOnes u) := by nlinarith
      have h2pow : 2 * 2 ^ u.length = 2 ^ (u.length + 1) := by rw [pow_succ]; ring
      rw [hpow_split] at htop ⊢
      nlinarith

/-- **Unconditional Endpoint Lock:**
Any strict-valley `(S, A)` survivor `x₀ < 2^(K + 1)` has endpoint
`2^S * x_S ≤ 3^A * (2^(K + 1) + 2 * A)` and `x_S ≤ ⌈(3^A / 2^S) * (2^(K + 1) + 2 * A)⌉₊`. -/
theorem strict_valley_endpoint_lock (w : List Bool) (hw : IsStrictValleyWord w)
    (S A K x₀ x_S : ℕ) (_hlen : w.length = S) (hones : wordOnes w = A)
    (hx₀ : x₀ < 2 ^ (K + 1)) (horb : 2 ^ S * x_S = 3 ^ A * x₀ + bohmShortNum w) :
    2 ^ S * x_S ≤ 3 ^ A * (2 ^ (K + 1) + 2 * A) ∧
      (1 ≤ S →
        x_S ≤ ⌈((3 : ℝ) ^ A / (2 : ℝ) ^ S) * ((2 : ℝ) ^ (K + 1) + 2 * (A : ℝ))⌉₊) := by
  have hdrift := strict_valley_two_mul_bohmShortNum_le w hw
  rw [hones] at hdrift
  have h2S : 2 ^ S * x_S ≤ 3 ^ A * (2 ^ (K + 1) + 2 * A) := by
    have h1 : 3 ^ A * x₀ ≤ 3 ^ A * 2 ^ (K + 1) := Nat.mul_le_mul_left _ hx₀.le
    have h2 : bohmShortNum w ≤ 2 * (A * 3 ^ A) := by omega
    nlinarith
  refine ⟨h2S, fun _hS => ?_⟩
  have h2S_R : (2 : ℝ) ^ S * (x_S : ℝ) ≤
      (3 : ℝ) ^ A * ((2 : ℝ) ^ (K + 1) + 2 * (A : ℝ)) := by exact_mod_cast h2S
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hdiv : (x_S : ℝ) ≤ ((3 : ℝ) ^ A / (2 : ℝ) ^ S) * ((2 : ℝ) ^ (K + 1) + 2 * (A : ℝ)) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ h2_pos).mpr (by linarith)
  exact Nat.cast_le.mp (hdiv.trans (Nat.le_ceil _))

/-! ## 2. Exact Window-Difference Factorisation & Post-Exhaustion Uniqueness -/

/-- Fixed-length fixed-weight `bohmShortNum` is injective on binary words. -/
theorem bohmShortNum_inj_of_length_ones {u v : List Bool}
    (hlen : u.length = v.length) (hones : wordOnes u = wordOnes v)
    (heq : bohmShortNum u = bohmShortNum v) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => simp at hlen
  | cons b₁ tl₁ ih =>
    cases v with
    | nil => simp at hlen
    | cons b₂ tl₂ =>
      simp only [List.length_cons] at hlen
      rw [wordOnes_cons, wordOnes_cons] at hones
      rw [bohmShortNum, bohmShortNum] at heq
      have hp1 : 3 ^ wordOnes tl₁ % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      have hp2 : 3 ^ wordOnes tl₂ % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add] at heq hones
        · rfl
        · have hmod := congr_arg (· % 2) heq; omega
        · have hmod := congr_arg (· % 2) heq; omega
        · rfl
      subst hb
      have htl_ones : wordOnes tl₁ = wordOnes tl₂ := by omega
      have htl_num : bohmShortNum tl₁ = bohmShortNum tl₂ := by
        cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add] at heq
        · omega
        · rw [htl_ones] at heq; omega
      rw [ih (by omega) htl_ones htl_num]

/-- Any length-`S` word satisfying `2^S ∣ (3^(wordOnes w) * x₀ + bohmShortNum w)` equals
`shortcutItinerary S x₀`. -/
theorem word_eq_shortcutItinerary_of_dvd (w : List Bool) (x₀ : ℕ)
    (hdvd : 2 ^ w.length ∣ 3 ^ wordOnes w * x₀ + bohmShortNum w) :
    w = shortcutItinerary w.length x₀ := by
  induction w generalizing x₀ with
  | nil => rfl
  | cons b tl ih =>
    rw [List.length_cons, shortcutItinerary, List.cons.injEq]
    have hpow_odd : 3 ^ wordOnes tl % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have hmod2 : (3 ^ wordOnes (b :: tl) * x₀ + bohmShortNum (b :: tl)) % 2 = 0 := by
      rcases hdvd with ⟨k, hk⟩
      rw [hk, List.length_cons, pow_succ', mul_assoc, Nat.mul_mod_right]
    have hb_par : decide (x₀ % 2 = 1) = b := by
      rw [wordOnes_cons, bohmShortNum] at hmod2
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hmod2
        have h3x : (3 ^ wordOnes tl * x₀) % 2 = x₀ % 2 := by
          rw [Nat.mul_mod, hpow_odd, one_mul, Nat.mod_mod]
        exact decide_eq_false (by omega)
      · simp only [↓reduceIte] at hmod2
        have h3pow : 3 ^ (1 + wordOnes tl) = 3 * 3 ^ wordOnes tl := by
          rw [add_comm, pow_succ, mul_comm]
        rw [h3pow] at hmod2
        have heq : 3 * 3 ^ wordOnes tl * x₀ + (3 ^ wordOnes tl + 2 * bohmShortNum tl) =
            3 ^ wordOnes tl * (3 * x₀ + 1) + 2 * bohmShortNum tl := by ring
        rw [heq] at hmod2
        have hx3 : (3 ^ wordOnes tl * (3 * x₀ + 1)) % 2 = (3 * x₀ + 1) % 2 := by
          rw [Nat.mul_mod, hpow_odd, one_mul, Nat.mod_mod]
        exact decide_eq_true (by omega)
    refine ⟨hb_par.symm, ih (collatzShortcut x₀) ?_⟩
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hp2 : 2 ^ (b :: tl).length * k = 2 * (2 ^ tl.length * k) := by
      rw [List.length_cons, pow_succ']; ring
    rw [hp2, ← hb_par] at hk
    by_cases hodd : x₀ % 2 = 1
    · have hdec : decide (x₀ % 2 = 1) = true := decide_eq_true hodd
      have hcs : 2 * collatzShortcut x₀ = 3 * x₀ + 1 := by
        unfold collatzShortcut; simp only [show ¬ (x₀ % 2 = 0) by omega, ↓reduceIte]; omega
      simp only [hdec, wordOnes_cons, ↓reduceIte, bohmShortNum] at hk
      have heq : 3 ^ (1 + wordOnes tl) * x₀ + (3 ^ wordOnes tl + 2 * bohmShortNum tl) =
          2 * (3 ^ wordOnes tl * collatzShortcut x₀ + bohmShortNum tl) := by
        rw [add_comm 1, pow_succ]; calc
          3 ^ wordOnes tl * 3 * x₀ + (3 ^ wordOnes tl + 2 * bohmShortNum tl)
              = 3 ^ wordOnes tl * (3 * x₀ + 1) + 2 * bohmShortNum tl := by ring
          _ = 3 ^ wordOnes tl * (2 * collatzShortcut x₀) + 2 * bohmShortNum tl := by rw [hcs]
          _ = 2 * (3 ^ wordOnes tl * collatzShortcut x₀ + bohmShortNum tl) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith [hk, heq])
    · have hdec : decide (x₀ % 2 = 1) = false := decide_eq_false hodd
      have hcs : 2 * collatzShortcut x₀ = x₀ := by
        unfold collatzShortcut; simp only [show x₀ % 2 = 0 by omega, ↓reduceIte]; omega
      simp only [hdec, wordOnes_cons, Bool.false_eq_true, ↓reduceIte, zero_add, bohmShortNum] at hk
      have heq : 3 ^ wordOnes tl * x₀ + 2 * bohmShortNum tl =
          2 * (3 ^ wordOnes tl * collatzShortcut x₀ + bohmShortNum tl) := by
        conv_lhs => rw [← hcs]
        ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith [hk, heq])

/-- **Exact Localised Window-Difference Factorisation:**
For `w = pref ++ mid ++ suff` and `w' = pref ++ mid' ++ suff` (`pref.length = p₁`,
`mid.length = mid'.length = W`, `wordOnes w = wordOnes w'`, `w ≠ w'`), setting
`U = bohmShortNum mid' - bohmShortNum mid` gives `C(w') - C(w) = 2^p₁ * 3^(wordOnes suff) * U`
with `U ≠ 0` and `0 < U.natAbs < 6^W`. -/
theorem localised_window_bohmShortNum_diff_factorisation
    (pref mid mid' suff : List Bool) (p₁ W : ℕ)
    (hp : pref.length = p₁) (hm1 : mid.length = W) (hm2 : mid'.length = W)
    (hones : wordOnes (pref ++ mid ++ suff) = wordOnes (pref ++ mid' ++ suff))
    (hne : pref ++ mid ++ suff ≠ pref ++ mid' ++ suff) :
    let U : ℤ := (bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)
    let b_after : ℕ := wordOnes suff
    ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) - (bohmShortNum (pref ++ mid ++ suff) : ℤ)) =
        (2 : ℤ) ^ p₁ * (3 : ℤ) ^ b_after * U ∧
      U ≠ 0 ∧ 0 < U.natAbs ∧ U.natAbs < 6 ^ W := by
  dsimp only
  have hm_ones : wordOnes mid = wordOnes mid' := by
    simp only [wordOnes_append] at hones; omega
  have hmid_ne : mid ≠ mid' := fun heq => by subst heq; exact hne rfl
  have hU_ne : ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)) ≠ 0 := by
    intro hzero
    exact hmid_ne (bohmShortNum_inj_of_length_ones (by omega) hm_ones (by omega))
  have hdiff_eq :
      ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
        (bohmShortNum (pref ++ mid ++ suff) : ℤ)) =
        (2 : ℤ) ^ p₁ * (3 : ℤ) ^ wordOnes suff *
          ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)) := by
    have ha1 := bohmShortNum_append (pref ++ mid') suff
    have ha2 := bohmShortNum_append (pref ++ mid) suff
    have hb1 := bohmShortNum_append pref mid'
    have hb2 := bohmShortNum_append pref mid
    have hlen1 : (pref ++ mid').length = p₁ + W := by simp [hp, hm2]
    have hlen2 : (pref ++ mid).length = p₁ + W := by simp [hp, hm1]
    have ha1Z : (bohmShortNum (pref ++ mid' ++ suff) : ℤ) =
        (3 : ℤ) ^ wordOnes suff * (3 ^ wordOnes mid' * bohmShortNum pref +
          2 ^ p₁ * bohmShortNum mid') + (2 : ℤ) ^ (p₁ + W) * bohmShortNum suff := by
      exact_mod_cast (by rw [ha1, hb1, hlen1, hp])
    have ha2Z : (bohmShortNum (pref ++ mid ++ suff) : ℤ) =
        (3 : ℤ) ^ wordOnes suff * (3 ^ wordOnes mid * bohmShortNum pref +
          2 ^ p₁ * bohmShortNum mid) + (2 : ℤ) ^ (p₁ + W) * bohmShortNum suff := by
      exact_mod_cast (by rw [ha2, hb2, hlen2, hp])
    rw [ha1Z, ha2Z, hm_ones]
    ring
  have hlt1 : bohmShortNum mid < 3 ^ W := hm1 ▸ bohmShortNum_lt_three_pow mid
  have hlt2 : bohmShortNum mid' < 3 ^ W := hm2 ▸ bohmShortNum_lt_three_pow mid'
  have h3_lt_6 : 3 ^ W ≤ 6 ^ W := Nat.pow_le_pow_left (by decide) W
  have hnat_pos : 0 < ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs :=
    Int.natAbs_pos.mpr hU_ne
  have hnat_lt : ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs < 6 ^ W :=
    lt_of_lt_of_le (by omega) h3_lt_6
  exact ⟨hdiff_eq, hU_ne, hnat_pos, hnat_lt⟩

/-- Shared length-`p₁` prefix forces `2^p₁ ∣ (x'₀ - x₀)`. -/
theorem shared_prefix_two_pow_dvd_seed_diff
    (w w' : List Bool) (p₁ S A x₀ x'₀ x_S x'_S : ℕ)
    (hlen : w.length = S) (_hlen' : w'.length = S)
    (hones : wordOnes w = A) (hones' : wordOnes w' = A)
    (hp : p₁ ≤ S) (htake : w.take p₁ = w'.take p₁)
    (horb : 2 ^ S * x_S = 3 ^ A * x₀ + bohmShortNum w)
    (horb' : 2 ^ S * x'_S = 3 ^ A * x'₀ + bohmShortNum w') :
    ((2 : ℤ) ^ p₁) ∣ ((x'₀ : ℤ) - (x₀ : ℤ)) := by
  have hw_eq : w = w.take p₁ ++ w.drop p₁ := (List.take_append_drop p₁ w).symm
  have hw'_eq : w' = w'.take p₁ ++ w'.drop p₁ := (List.take_append_drop p₁ w').symm
  set pref := w.take p₁
  have hplen : pref.length = p₁ := List.length_take_of_le (by omega)
  have hdrop1 : (2 : ℤ) ^ p₁ ∣ ((bohmShortNum w' : ℤ) - (bohmShortNum w : ℤ)) := by
    have hc : bohmShortNum w =
        3 ^ wordOnes (w.drop p₁) * bohmShortNum pref + 2 ^ p₁ * bohmShortNum (w.drop p₁) := by
      conv_lhs => rw [hw_eq, bohmShortNum_append, hplen]
    have hc' : bohmShortNum w' =
        3 ^ wordOnes (w'.drop p₁) * bohmShortNum pref + 2 ^ p₁ * bohmShortNum (w'.drop p₁) := by
      conv_lhs => rw [hw'_eq, ← htake, bohmShortNum_append, hplen]
    have hdw : wordOnes (w.drop p₁) = wordOnes (w'.drop p₁) := by
      have hw1 : wordOnes w = wordOnes pref + wordOnes (w.drop p₁) := by
        conv_lhs => rw [hw_eq, wordOnes_append]
      have hw2 : wordOnes w' = wordOnes pref + wordOnes (w'.drop p₁) := by
        conv_lhs => rw [hw'_eq, ← htake, wordOnes_append]
      omega
    have hcZ : (bohmShortNum w' : ℤ) - (bohmShortNum w : ℤ) =
        (2 : ℤ) ^ p₁ * ((bohmShortNum (w'.drop p₁) : ℤ) - (bohmShortNum (w.drop p₁) : ℤ)) := by
      have h1 : (bohmShortNum w : ℤ) =
          (3 : ℤ) ^ wordOnes (w.drop p₁) * bohmShortNum pref +
            (2 : ℤ) ^ p₁ * bohmShortNum (w.drop p₁) := by exact_mod_cast hc
      have h2 : (bohmShortNum w' : ℤ) =
          (3 : ℤ) ^ wordOnes (w'.drop p₁) * bohmShortNum pref +
            (2 : ℤ) ^ p₁ * bohmShortNum (w'.drop p₁) := by exact_mod_cast hc'
      rw [h1, h2, hdw]; ring
    exact ⟨_, hcZ⟩
  have horbZ : (3 : ℤ) ^ A * ((x'₀ : ℤ) - (x₀ : ℤ)) =
      (2 : ℤ) ^ S * ((x'_S : ℤ) - (x_S : ℤ)) - ((bohmShortNum w' : ℤ) - (bohmShortNum w : ℤ)) := by
    have h1 : (2 : ℤ) ^ S * x_S = (3 : ℤ) ^ A * x₀ + bohmShortNum w := by exact_mod_cast horb
    have h2 : (2 : ℤ) ^ S * x'_S = (3 : ℤ) ^ A * x'₀ + bohmShortNum w' := by exact_mod_cast horb'
    linarith
  have hdvd_2S : (2 : ℤ) ^ p₁ ∣ (2 : ℤ) ^ S * ((x'_S : ℤ) - (x_S : ℤ)) := by
    have hpow : (2 : ℤ) ^ S = (2 : ℤ) ^ p₁ * (2 : ℤ) ^ (S - p₁) := by
      rw [← pow_add, Nat.add_sub_cancel' hp]
    rw [hpow, mul_assoc]
    exact dvd_mul_right _ _
  have hcop : IsCoprime ((2 : ℤ) ^ p₁) ((3 : ℤ) ^ A) := IsCoprime.pow ⟨-1, 1, by ring⟩
  exact hcop.dvd_of_dvd_mul_left (horbZ ▸ dvd_sub hdvd_2S hdrop1)

/-- On shell `[2^K, 2^(K + 1))`, shared prefix `p₁ ≥ K` forces identical seed and identical word. -/
theorem strict_valley_shell_prefix_uniqueness
    (w w' : List Bool) (K p₁ S A x₀ x'₀ x_S x'_S : ℕ)
    (hlen : w.length = S) (hlen' : w'.length = S)
    (hones : wordOnes w = A) (hones' : wordOnes w' = A)
    (hx₀ : 2 ^ K ≤ x₀ ∧ x₀ < 2 ^ (K + 1)) (hx'₀ : 2 ^ K ≤ x'₀ ∧ x'₀ < 2 ^ (K + 1))
    (hpK : K ≤ p₁) (hpS : p₁ ≤ S) (htake : w.take p₁ = w'.take p₁)
    (horb : 2 ^ S * x_S = 3 ^ A * x₀ + bohmShortNum w)
    (horb' : 2 ^ S * x'_S = 3 ^ A * x'₀ + bohmShortNum w') :
    x'₀ = x₀ ∧ w' = w := by
  have hdvd := shared_prefix_two_pow_dvd_seed_diff w w' p₁ S A x₀ x'₀ x_S x'_S
    hlen hlen' hones hones' hpS htake horb horb'
  have h2K_dvd : (2 : ℤ) ^ K ∣ ((x'₀ : ℤ) - (x₀ : ℤ)) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hpK) hdvd
  have hx_eq : x'₀ = x₀ := by
    rcases h2K_dvd with ⟨q, hq⟩
    have h2K1 : (2 : ℤ) ^ (K + 1) = 2 * (2 : ℤ) ^ K := pow_succ' _ _
    have hlow : -((2 : ℤ) ^ K) < (x'₀ : ℤ) - (x₀ : ℤ) := by linarith [hx₀.2, hx'₀.1]
    have hhigh : (x'₀ : ℤ) - (x₀ : ℤ) < (2 : ℤ) ^ K := by linarith [hx₀.1, hx'₀.2]
    have hq0 : q = 0 := by
      by_contra hne
      rcases le_or_gt q (-1) with hle | hgt
      · have : (2 : ℤ) ^ K * q ≤ -((2 : ℤ) ^ K) := by
          nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) K]
        omega
      · have hge1 : 1 ≤ q := by omega
        have : (2 : ℤ) ^ K ≤ (2 : ℤ) ^ K * q := by
          nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) K]
        omega
    rw [hq0, mul_zero] at hq
    omega
  refine ⟨hx_eq, ?_⟩
  rw [hx_eq] at horb'
  have hw1 := word_eq_shortcutItinerary_of_dvd w x₀ ⟨x_S, by rw [hlen, hones, horb]⟩
  have hw2 := word_eq_shortcutItinerary_of_dvd w' x₀ ⟨x'_S, by rw [hlen', hones', horb']⟩
  rw [hw1, hw2, hlen, hlen']

private lemma window_weighted_bohmShortNum_lt
    (mid : List Bool) (hm : 1 ≤ mid.length) (pref suff : List Bool)
    (hw : IsStrictValleyWord (pref ++ mid ++ suff)) :
    2 * 3 ^ wordOnes suff * 2 ^ pref.length * bohmShortNum mid <
      mid.length * 3 ^ wordOnes (pref ++ mid ++ suff) := by
  induction mid using List.reverseRecOn generalizing suff with
  | nil => simp at hm
  | append_singleton u b ih =>
    have hassoc : pref ++ (u ++ [b]) ++ suff = pref ++ u ++ (b :: suff) := by
      simp [List.append_assoc]
    rw [hassoc] at hw ⊢
    rw [bohmShortNum_append, List.length_append, List.length_singleton]
    cases b
    · have hb : wordOnes [false] = 0 := by decide
      have hc : bohmShortNum [false] = 0 := by decide
      have hws : wordOnes (false :: suff) = wordOnes suff := by rw [wordOnes_cons]; simp
      rw [hb, hc, pow_zero, one_mul, mul_zero, add_zero]
      rcases eq_or_lt_of_le (Nat.zero_le u.length) with h0 | hpos
      · have hu0 : u = [] := List.length_eq_zero_iff.mp h0.symm
        subst hu0
        simp only [bohmShortNum, mul_zero, List.length_nil, zero_add, one_mul]
        exact pow_pos (by decide : 0 < 3) _
      · have ihu := ih hpos (false :: suff) hw
        rw [hws] at ihu
        have : u.length * 3 ^ wordOnes (pref ++ u ++ false :: suff) <
            (u.length + 1) * 3 ^ wordOnes (pref ++ u ++ false :: suff) := by
          have := pow_pos (by decide : 0 < 3) (wordOnes (pref ++ u ++ false :: suff))
          nlinarith
        exact lt_trans ihu this
    · have hb : wordOnes [true] = 1 := by decide
      have hc : bohmShortNum [true] = 1 := by decide
      have hws : wordOnes (true :: suff) = 1 + wordOnes suff := by rw [wordOnes_cons]; simp
      rw [hb, hc, pow_one, mul_one]
      have htop_idx : pref.length + u.length + 1 ≤ (pref ++ u ++ true :: suff).length := by simp
      have htop := hw (pref.length + u.length + 1) (by omega) htop_idx
      have htake : (pref ++ u ++ (true :: suff)).take (pref.length + u.length + 1) =
          pref ++ u ++ [true] := by
        rw [show pref ++ u ++ (true :: suff) = (pref ++ u ++ [true]) ++ suff by
          simp [List.append_assoc]]
        exact List.take_left' (by simp; omega)
      rw [htake] at htop
      have hones_split : wordOnes (pref ++ u ++ (true :: suff)) =
          wordOnes (pref ++ u ++ [true]) + wordOnes suff := by
        simp only [wordOnes_append, wordOnes_cons, wordOnes_nil, ↓reduceIte]
        ring
      have htail_bound : 3 ^ wordOnes suff * 2 ^ (pref.length + u.length + 1) <
          3 ^ wordOnes (pref ++ u ++ (true :: suff)) := by
        rw [hones_split, add_comm (wordOnes (pref ++ u ++ [true])), pow_add 3 (wordOnes suff)]
        exact Nat.mul_lt_mul_of_pos_left htop (pow_pos (by decide : 0 < 3) (wordOnes suff))
      have hpow_2 : 2 * 3 ^ wordOnes suff * 2 ^ pref.length * 2 ^ u.length =
          3 ^ wordOnes suff * 2 ^ (pref.length + u.length + 1) := by
        rw [pow_add, pow_add, pow_one]; ring
      have hpow_3 : 2 * 3 ^ wordOnes suff * 2 ^ pref.length * (3 * bohmShortNum u) =
          2 * 3 ^ wordOnes (true :: suff) * 2 ^ pref.length * bohmShortNum u := by
        rw [hws, pow_add, pow_one]; ring
      rcases eq_or_lt_of_le (Nat.zero_le u.length) with h0 | hpos
      · have hu0 : u = [] := List.length_eq_zero_iff.mp h0.symm
        subst hu0
        simp only [bohmShortNum, mul_zero, zero_add, List.length_nil, one_mul] at hpow_2 ⊢
        rw [hpow_2]; exact htail_bound
      · have ihu := ih hpos (true :: suff) hw
        calc 2 * 3 ^ wordOnes suff * 2 ^ pref.length * (3 * bohmShortNum u + 2 ^ u.length)
            = 2 * 3 ^ wordOnes (true :: suff) * 2 ^ pref.length * bohmShortNum u +
                3 ^ wordOnes suff * 2 ^ (pref.length + u.length + 1) := by
                rw [mul_add, hpow_3, hpow_2]
          _ < u.length * 3 ^ wordOnes (pref ++ u ++ (true :: suff)) +
                3 ^ wordOnes (pref ++ u ++ (true :: suff)) := Nat.add_lt_add ihu htail_bound
          _ = (u.length + 1) * 3 ^ wordOnes (pref ++ u ++ (true :: suff)) := by ring

/-- **Window-Localised Strict-Valley Drift Bound & Post-Exhaustion Non-Coalescence:**
Two distinct strict-valley words differing inside `[p₁, p₁ + W)` satisfy `2 * |ΔC| < W * 3^A`,
forcing `x'_S ≠ x_S` whenever `W ≤ 2^(p₁ + 1)` or `W ≤ 2 * |x'₀ - x₀|`. -/
theorem strict_valley_localised_non_coalescence
    (pref mid mid' suff : List Bool) (p₁ W S A x₀ x'₀ x_S x'_S : ℕ)
    (hp : pref.length = p₁) (hm1 : mid.length = W) (hm2 : mid'.length = W)
    (hlen : (pref ++ mid ++ suff).length = S)
    (hones : wordOnes (pref ++ mid ++ suff) = A)
    (hones' : wordOnes (pref ++ mid' ++ suff) = A)
    (hw : IsStrictValleyWord (pref ++ mid ++ suff))
    (hw' : IsStrictValleyWord (pref ++ mid' ++ suff))
    (hne : pref ++ mid ++ suff ≠ pref ++ mid' ++ suff)
    (horb : 2 ^ S * x_S = 3 ^ A * x₀ + bohmShortNum (pref ++ mid ++ suff))
    (horb' : 2 ^ S * x'_S = 3 ^ A * x'₀ + bohmShortNum (pref ++ mid' ++ suff)) :
    2 * ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
        (bohmShortNum (pref ++ mid ++ suff) : ℤ)).natAbs < W * 3 ^ A ∧
      ((W ≤ 2 ^ (p₁ + 1) ∨ W ≤ 2 * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs) → x'_S ≠ x_S) := by
  have hW_pos : 1 ≤ W := by
    by_contra h0
    have hmid0 : mid = [] := List.length_eq_zero_iff.mp (by omega)
    have hmid'0 : mid' = [] := List.length_eq_zero_iff.mp (by omega)
    exact hne (by subst hmid0 hmid'0; rfl)
  rcases localised_window_bohmShortNum_diff_factorisation pref mid mid' suff p₁ W
    hp hm1 hm2 (by omega) hne with ⟨hdiff_eq, hU_ne, _hU_pos, _⟩
  have hlt_m := window_weighted_bohmShortNum_lt mid (by omega) pref suff hw
  have hlt_m' := window_weighted_bohmShortNum_lt mid' (by omega) pref suff hw'
  rw [hp, hm1, hones] at hlt_m
  rw [hp, hm2, hones'] at hlt_m'
  have hdiff_nat :
      ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
        (bohmShortNum (pref ++ mid ++ suff) : ℤ)).natAbs =
        2 ^ p₁ * 3 ^ wordOnes suff * ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs := by
    rw [hdiff_eq, Int.natAbs_mul, Int.natAbs_mul]; simp
  have hsub_lt : ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs ≤
      max (bohmShortNum mid') (bohmShortNum mid) := by omega
  have hmax_lt : 2 * 3 ^ wordOnes suff * 2 ^ p₁ *
      max (bohmShortNum mid') (bohmShortNum mid) < W * 3 ^ A := by
    rcases le_total (bohmShortNum mid') (bohmShortNum mid) with hle | hle
    · rw [max_eq_right hle]; exact hlt_m
    · rw [max_eq_left hle]; exact hlt_m'
  have hdrift_lt : 2 * ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
      (bohmShortNum (pref ++ mid ++ suff) : ℤ)).natAbs < W * 3 ^ A := by
    rw [hdiff_nat]
    have hrew : 2 * (2 ^ p₁ * 3 ^ wordOnes suff *
        ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs) =
        2 * 3 ^ wordOnes suff * 2 ^ p₁ *
          ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs := by ring
    exact hrew ▸ lt_of_le_of_lt (Nat.mul_le_mul_left _ hsub_lt) hmax_lt
  refine ⟨hdrift_lt, fun hcond heq => ?_⟩
  rw [heq] at horb'
  have hbal : (3 : ℤ) ^ A * ((x'₀ : ℤ) - (x₀ : ℤ)) =
      -((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
        (bohmShortNum (pref ++ mid ++ suff) : ℤ)) := by
    have h1 : (2 : ℤ) ^ S * x_S = (3 : ℤ) ^ A * x₀ + bohmShortNum (pref ++ mid ++ suff) := by
      exact_mod_cast horb
    have h2 : (2 : ℤ) ^ S * x_S = (3 : ℤ) ^ A * x'₀ + bohmShortNum (pref ++ mid' ++ suff) := by
      exact_mod_cast horb'
    linarith
  have habs_eq : 3 ^ A * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs =
      ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
        (bohmShortNum (pref ++ mid ++ suff) : ℤ)).natAbs := by
    have h := congr_arg Int.natAbs hbal
    rw [Int.natAbs_mul, Int.natAbs_neg] at h
    exact h
  have hdx_ne : ((x'₀ : ℤ) - (x₀ : ℤ)) ≠ 0 := by
    intro h0
    have hC0 : 2 ^ p₁ * 3 ^ wordOnes suff *
        ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs = 0 := by
      rw [← hdiff_nat, ← habs_eq, h0]; simp
    have hUpos : 0 < ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs :=
      Int.natAbs_pos.mpr hU_ne
    have hpos : 0 < 2 ^ p₁ * 3 ^ wordOnes suff *
        ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs := by positivity
    omega
  have hpS : p₁ ≤ S := by rw [← hlen, List.length_append, List.length_append]; omega
  have htake : (pref ++ mid ++ suff).take p₁ = (pref ++ mid' ++ suff).take p₁ := by
    have ha1 : (pref ++ mid ++ suff).take p₁ = pref := by
      rw [List.append_assoc, ← hp]; exact List.take_left' rfl
    have ha2 : (pref ++ mid' ++ suff).take p₁ = pref := by
      rw [List.append_assoc, ← hp]; exact List.take_left' rfl
    rw [ha1, ha2]
  have hdvd2 := shared_prefix_two_pow_dvd_seed_diff
    (pref ++ mid ++ suff) (pref ++ mid' ++ suff) p₁ S A x₀ x'₀ x_S x_S
    hlen (by simp [List.length_append] at hlen ⊢; omega) hones hones' hpS htake horb horb'
  have hdvd_nat : 2 ^ p₁ ∣ ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs := by
    rcases hdvd2 with ⟨q, hq⟩
    exact ⟨q.natAbs, by simpa [Int.natAbs_mul] using congr_arg Int.natAbs hq⟩
  have hdx_ge_2p : 2 ^ p₁ ≤ ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hdx_ne) hdvd_nat
  have hW_lt_dx : W * 3 ^ A ≤ 2 * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs * 3 ^ A := by
    rcases hcond with hW2 | hWdx
    · have : W ≤ 2 * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs := by
        have hp1 : 2 ^ (p₁ + 1) = 2 * 2 ^ p₁ := pow_succ' _ _
        omega
      exact Nat.mul_le_mul_right _ this
    · exact Nat.mul_le_mul_right _ hWdx
  rw [← habs_eq] at hdrift_lt
  linarith [show 2 * (3 ^ A * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs) =
    2 * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs * 3 ^ A by ring]

/-! ## 3. Anti-Treadmill Floor Lemmas (`Paper 153 Guardrail B` & `Guardrail G3`) -/

/-- **Paper 153 Guardrail B (Unsigned Discrete Fejer Minimax Ceiling):**
For `h ∈ [949/1000, 1]` and any horizon slope `c`, `max (1 - (1 - h) c) (h c / 2) ≥ 949/1051 > 81/100`. -/
theorem unsigned_fejer_minimax_floor_above_krasikov (h c : ℝ)
    (hh_lo : (949 / 1000 : ℝ) ≤ h) (hh_hi : h ≤ 1) :
    (949 / 1051 : ℝ) ≤ max (1 - (1 - h) * c) (h * c / 2) ∧ (81 / 100 : ℝ) < 949 / 1051 := by
  refine ⟨?_, by norm_num⟩
  have h2mh_pos : 0 < 2 - h := by linarith
  have hmin_ge : (949 / 1051 : ℝ) ≤ h / (2 - h) := by rw [le_div_iff₀ h2mh_pos]; nlinarith
  have hmax_ge : h / (2 - h) ≤ max (1 - (1 - h) * c) (h * c / 2) := by
    by_cases hc : c ≤ 2 / (2 - h)
    · refine le_trans ?_ (le_max_left _ _)
      have hmul : (1 - h) * c ≤ (1 - h) * (2 / (2 - h)) :=
        mul_le_mul_of_nonneg_left hc (by linarith)
      have heq : 1 - (1 - h) * (2 / (2 - h)) = h / (2 - h) := by field_simp; ring
      linarith
    · refine le_trans ?_ (le_max_right _ _)
      have hmul : h * (2 / (2 - h)) / 2 ≤ h * c / 2 := by
        have h1 : h * (2 / (2 - h)) ≤ h * c :=
          mul_le_mul_of_nonneg_left (le_of_not_ge hc) (by linarith)
        linarith
      have heq : h * (2 / (2 - h)) / 2 = h / (2 - h) := by field_simp
      linarith
  exact le_trans hmin_ge hmax_ge

/-- **Guardrail G3 (`S - W > K` Suffix-Counting Obstruction):**
Because `log₂ 6 > 2`, any localised exclusion window `W ≤ ((α - 3) / log₂ 6) * K` (`α > 3`)
leaves remaining suffix length `α * K - W > K`. -/
theorem guardrail_g3_suffix_exceeds_shell_bits (α K W : ℝ)
    (hα : 3 < α) (hK : 0 < K)
    (hW : W ≤ ((α - 3) / (Real.log 6 / Real.log 2)) * K) :
    K < α * K - W := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6_gt : 2 * Real.log 2 < Real.log 6 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; ring]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hratio_gt : 2 < Real.log 6 / Real.log 2 := (lt_div_iff₀ hlog2_pos).mpr hlog6_gt
  have hcoeff_lt : (α - 3) / (Real.log 6 / Real.log 2) < (α - 3) / 2 :=
    div_lt_div_of_pos_left (by linarith) (by norm_num) hratio_gt
  have hW_lt : W < ((α - 3) / 2) * K := lt_of_le_of_lt hW (mul_lt_mul_of_pos_right hcoeff_lt hK)
  have hsub_gt : (α - (α - 3) / 2) * K < α * K - W := by linarith
  have hk_le : K ≤ (α - (α - 3) / 2) * K := by nlinarith
  linarith

end PostTaoBridge.StrictValleyDriftBase

-- APAF Bioinformatics | StrictValleyDriftBase.lean | Approved | 2026-12-13
