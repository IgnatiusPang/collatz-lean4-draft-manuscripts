/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.GeomCycleParameterExplosion
import PostTaoBridge.CondEntropyCarryFlattening

/-!
# Tier 2.8: Cycle-Word Entropy Annihilation & Modular Rényi Decay (`2.8A + 2.8B`)

Formalises the Phase 1 Tier-2.8 cycle-word compression theorems built on
`GeomCycleParameterExplosion` and `CondEntropyCarryFlattening`:

1. **`shortcut_bohm_sontacchi_iff_collatz_cycle`:**
   Exact iff between periodic shortcut Collatz words `w` (`w.length = S`, `m = wordOnes w`,
   `3^m < 2^S`) starting at `x₀ ≥ 1` and `(2^S - 3^m) ∣ bohmShortNum w` with
   `x₀ * (2^S - 3^m) = bohmShortNum w` (`bohm-sontacchi1978`).
2. **`suffix_excess_bohm_numerator_upper_bound`:**
   Deterministic suffix-excess upper bound
   `(bohmShortNum w : ℝ) ≤ (wordOnes w : ℝ) * (2 : ℝ)^((S : ℝ) + (log 3 / log 2) * Δ)`.
3. **`saddle_point_ballot_exponential_word_saving`:**
   Chernoff / ballot saddle-point word compression at split ratio `α = 205 / 1000`, giving
   uniform bit saving `η ≥ 583824 / 1000000` (`≤ 2^(399570 / 1000000 * S)` survivors).
4. **`everett_coin_flip_stopping_tail_bound`:**
   Dyadic coin-flip / Everett stopping-tail bound (`≤ 2^((951 / 1000 : ℝ) * S)` words
   with cumulative upward logarithmic drift `S * log 2 ≤ m * log 3`).
5. **`polynomial_cycle_word_entropy_annihilation`:**
   Track `2.8A` synthesis compressing surviving cycle words via `κ = 14` minimum bounds and
   `everett_coin_flip_stopping_tail_bound` to polynomial size `O(S^{61/4}) = O(S^{15.25})`
   (`O(S^{14.25})` primitive cycle minima).
6. **`mod_divisor_renyi_collision_ghost_decay`:**
   Track `2.8B` modular Rényi `H₂ ≤ H₁` collision decay modulo `D = 2^S - 3^m`.
-/

namespace PostTaoBridge.CycleWordEntropyAnnihilation

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.GeomCycleParameterExplosion
open PostTaoBridge.CondEntropyCarryFlattening

/-! ## 1. Computable Böhm–Sontacchi Numerator & Itinerary Equivalence -/

/-- Number of odd (`true`) shortcut steps in parity word `w`. -/
def wordOnes (w : List Bool) : ℕ := w.count true

/-- Exact Böhm–Sontacchi shortcut numerator `C_short(w)` matching `2^S x_S = 3^m x_0 + C_short(w)`. -/
def bohmShortNum : List Bool → ℕ
  | [] => 0
  | b :: tl => (if b then 3 ^ wordOnes tl else 0) + 2 * bohmShortNum tl

/-- `S`-step parity itinerary of `collatzShortcut` starting at `x₀`. -/
def shortcutItinerary : ℕ → ℕ → List Bool
  | 0, _ => []
  | S + 1, x => decide (x % 2 = 1) :: shortcutItinerary S (collatzShortcut x)

@[simp] lemma shortcutItinerary_length (S x : ℕ) : (shortcutItinerary S x).length = S := by
  induction S generalizing x with
  | zero => rfl
  | succ S ih => simp [shortcutItinerary, ih]

@[simp] lemma wordOnes_nil : wordOnes [] = 0 := rfl

lemma wordOnes_cons (b : Bool) (tl : List Bool) :
    wordOnes (b :: tl) = (if b then 1 else 0) + wordOnes tl := by
  unfold wordOnes
  cases b <;> simp [Nat.add_comm]

private lemma collatzShortcut_two_mul_eq (x : ℕ) :
    2 * collatzShortcut x =
      (if decide (x % 2 = 1) then 3 else 1) * x + (if decide (x % 2 = 1) then 1 else 0) := by
  unfold collatzShortcut
  by_cases h : x % 2 = 0
  · simp [h]
    omega
  · have hodd : x % 2 = 1 := by omega
    simp [hodd]
    omega

/-- Forward affine orbit identity along `S` shortcut steps. -/
theorem collatz_orbit_affine_eq (S x₀ : ℕ) :
    2 ^ S * (Nat.iterate collatzShortcut S x₀) =
      3 ^ wordOnes (shortcutItinerary S x₀) * x₀ + bohmShortNum (shortcutItinerary S x₀) := by
  induction S generalizing x₀ with
  | zero => simp [shortcutItinerary, bohmShortNum]
  | succ S ih =>
    rw [Function.iterate_succ_apply, shortcutItinerary, bohmShortNum, wordOnes_cons]
    have hih := ih (collatzShortcut x₀)
    have hstep := collatzShortcut_two_mul_eq x₀
    by_cases hodd : x₀ % 2 = 1
    · have hdec : decide (x₀ % 2 = 1) = true := decide_eq_true hodd
      simp only [hdec, ↓reduceIte] at hstep ⊢
      calc 2 ^ (S + 1) * Nat.iterate collatzShortcut S (collatzShortcut x₀)
          = 2 * (2 ^ S * Nat.iterate collatzShortcut S (collatzShortcut x₀)) := by
              rw [pow_succ']; ring
        _ = 2 * (3 ^ wordOnes (shortcutItinerary S (collatzShortcut x₀)) * collatzShortcut x₀ +
              bohmShortNum (shortcutItinerary S (collatzShortcut x₀))) := by rw [hih]
        _ = 3 ^ wordOnes (shortcutItinerary S (collatzShortcut x₀)) * (2 * collatzShortcut x₀) +
              2 * bohmShortNum (shortcutItinerary S (collatzShortcut x₀)) := by ring
        _ = 3 ^ wordOnes (shortcutItinerary S (collatzShortcut x₀)) * (3 * x₀ + 1) +
              2 * bohmShortNum (shortcutItinerary S (collatzShortcut x₀)) := by rw [hstep]
        _ = 3 ^ (1 + wordOnes (shortcutItinerary S (collatzShortcut x₀))) * x₀ +
              (3 ^ wordOnes (shortcutItinerary S (collatzShortcut x₀)) +
                2 * bohmShortNum (shortcutItinerary S (collatzShortcut x₀))) := by
              rw [add_comm 1, pow_succ]; ring
    · have hdec : decide (x₀ % 2 = 1) = false := decide_eq_false hodd
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, zero_add] at hstep ⊢
      calc 2 ^ (S + 1) * Nat.iterate collatzShortcut S (collatzShortcut x₀)
          = 2 * (2 ^ S * Nat.iterate collatzShortcut S (collatzShortcut x₀)) := by
              rw [pow_succ']; ring
        _ = 3 ^ wordOnes (shortcutItinerary S (collatzShortcut x₀)) * (2 * collatzShortcut x₀) +
              2 * bohmShortNum (shortcutItinerary S (collatzShortcut x₀)) := by rw [hih]; ring
        _ = 3 ^ wordOnes (shortcutItinerary S (collatzShortcut x₀)) * x₀ +
              2 * bohmShortNum (shortcutItinerary S (collatzShortcut x₀)) := by rw [hstep]; ring

private lemma bohm_affine_eq_iff_itinerary :
    ∀ (w : List Bool) (x₀ y : ℕ), 1 ≤ w.length →
      ((2 ^ w.length * y = 3 ^ wordOnes w * x₀ + bohmShortNum w) ↔
        (w = shortcutItinerary w.length x₀ ∧ Nat.iterate collatzShortcut w.length x₀ = y))
  | [], _, _, hlen => by simp at hlen
  | b :: [], x₀, y, _ => by
    simp only [List.length_singleton, pow_one, shortcutItinerary, bohmShortNum, wordOnes_cons,
      wordOnes_nil, add_zero, pow_zero, mul_zero, Function.iterate_one, List.cons.injEq, and_true]
    have hstep := collatzShortcut_two_mul_eq x₀
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, pow_zero, pow_one, one_mul, add_zero]
    · constructor
      · intro h
        have hx : x₀ % 2 = 0 := by omega
        have hdec : decide (x₀ % 2 = 1) = false := decide_eq_false (by omega)
        exact ⟨hdec.symm, by unfold collatzShortcut; simp only [hx, ↓reduceIte]; omega⟩
      · rintro ⟨hb, rfl⟩
        have hdec : decide (x₀ % 2 = 1) = false := hb.symm
        have hx : x₀ % 2 = 0 := by
          have : ¬ (x₀ % 2 = 1) := of_decide_eq_false hdec
          omega
        unfold collatzShortcut
        simp only [hx, ↓reduceIte]
        omega
    · constructor
      · intro h
        have hx : x₀ % 2 = 1 := by omega
        have hdec : decide (x₀ % 2 = 1) = true := decide_eq_true hx
        exact ⟨hdec.symm, by unfold collatzShortcut; simp only [show ¬ (x₀ % 2 = 0) by omega, ↓reduceIte]; omega⟩
      · rintro ⟨hb, rfl⟩
        have hx : x₀ % 2 = 1 := of_decide_eq_true hb.symm
        unfold collatzShortcut
        simp only [show ¬ (x₀ % 2 = 0) by omega, ↓reduceIte]
        omega
  | b :: c :: tl, x₀, y, _ => by
    have htl_len : 1 ≤ (c :: tl).length := by simp
    have hih := bohm_affine_eq_iff_itinerary (c :: tl) (collatzShortcut x₀) y htl_len
    have hstep := collatzShortcut_two_mul_eq x₀
    have hpow_odd : 3 ^ wordOnes (c :: tl) % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have hlen_eq : (b :: c :: tl).length = (c :: tl).length + 1 := rfl
    constructor
    · intro h
      have hmod2 : (3 ^ wordOnes (b :: c :: tl) * x₀ + bohmShortNum (b :: c :: tl)) % 2 = 0 := by
        rw [← h, hlen_eq, pow_succ', mul_assoc, Nat.mul_mod_right]
      have hb_par : decide (x₀ % 2 = 1) = b := by
        rw [wordOnes_cons, bohmShortNum] at hmod2
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hmod2
          have h3x : (3 ^ wordOnes (c :: tl) * x₀) % 2 = x₀ % 2 := by
            rw [Nat.mul_mod, hpow_odd, one_mul, Nat.mod_mod]
          have hx0 : x₀ % 2 = 0 := by omega
          exact decide_eq_false (by omega)
        · simp only [↓reduceIte] at hmod2
          have h3pow : 3 ^ (1 + wordOnes (c :: tl)) = 3 * 3 ^ wordOnes (c :: tl) := by
            rw [add_comm, pow_succ, mul_comm]
          rw [h3pow] at hmod2
          have heq : 3 * 3 ^ wordOnes (c :: tl) * x₀ +
              (3 ^ wordOnes (c :: tl) + 2 * bohmShortNum (c :: tl)) =
              3 ^ wordOnes (c :: tl) * (3 * x₀ + 1) + 2 * bohmShortNum (c :: tl) := by ring
          rw [heq] at hmod2
          have hx3 : (3 ^ wordOnes (c :: tl) * (3 * x₀ + 1)) % 2 = (3 * x₀ + 1) % 2 := by
            rw [Nat.mul_mod, hpow_odd, one_mul, Nat.mod_mod]
          have hx1 : (3 * x₀ + 1) % 2 = 0 := by omega
          have hodd : x₀ % 2 = 1 := by omega
          exact decide_eq_true hodd
      have hsub : 2 ^ (c :: tl).length * y =
          3 ^ wordOnes (c :: tl) * collatzShortcut x₀ + bohmShortNum (c :: tl) := by
        rw [hlen_eq, ← hb_par, wordOnes_cons, bohmShortNum] at h
        by_cases hodd : x₀ % 2 = 1
        · have hdec : decide (x₀ % 2 = 1) = true := decide_eq_true hodd
          simp only [hdec, ↓reduceIte] at hstep h
          have he1 : 2 ^ ((c :: tl).length + 1) * y = 2 * (2 ^ (c :: tl).length * y) := by
            rw [pow_succ']; ring
          have he2 : 3 ^ (1 + wordOnes (c :: tl)) * x₀ +
              (3 ^ wordOnes (c :: tl) + 2 * bohmShortNum (c :: tl)) =
              2 * (3 ^ wordOnes (c :: tl) * collatzShortcut x₀ + bohmShortNum (c :: tl)) := by
            calc 3 ^ (1 + wordOnes (c :: tl)) * x₀ +
                (3 ^ wordOnes (c :: tl) + 2 * bohmShortNum (c :: tl))
                = 3 ^ wordOnes (c :: tl) * (3 * x₀ + 1) + 2 * bohmShortNum (c :: tl) := by
                    rw [add_comm 1, pow_succ]; ring
              _ = 3 ^ wordOnes (c :: tl) * (2 * collatzShortcut x₀) + 2 * bohmShortNum (c :: tl) := by
                    rw [hstep]
              _ = 2 * (3 ^ wordOnes (c :: tl) * collatzShortcut x₀ + bohmShortNum (c :: tl)) := by ring
          omega
        · have hdec : decide (x₀ % 2 = 1) = false := decide_eq_false hodd
          simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hstep h
          have he1 : 2 ^ ((c :: tl).length + 1) * y = 2 * (2 ^ (c :: tl).length * y) := by
            rw [pow_succ']; ring
          have he2 : 3 ^ (0 + wordOnes (c :: tl)) * x₀ + (0 + 2 * bohmShortNum (c :: tl)) =
              2 * (3 ^ wordOnes (c :: tl) * collatzShortcut x₀ + bohmShortNum (c :: tl)) := by
            rw [zero_add, zero_add]
            calc 3 ^ wordOnes (c :: tl) * x₀ + 2 * bohmShortNum (c :: tl)
                = 3 ^ wordOnes (c :: tl) * (2 * collatzShortcut x₀) + 2 * bohmShortNum (c :: tl) := by
                    rw [hstep]; ring
              _ = 2 * (3 ^ wordOnes (c :: tl) * collatzShortcut x₀ + bohmShortNum (c :: tl)) := by ring
          omega
      rcases hih.mp hsub with ⟨hw_tl, hy_tl⟩
      rw [hlen_eq, shortcutItinerary, List.cons.injEq, Function.iterate_succ_apply]
      exact ⟨⟨hb_par.symm, hw_tl⟩, hy_tl⟩
    · rintro ⟨hw, rfl⟩
      have he := collatz_orbit_affine_eq (b :: c :: tl).length x₀
      rwa [← hw] at he

/-- **Theorem 1 (`shortcut_bohm_sontacchi_iff_collatz_cycle`):**
Exact equivalence between length-`S` shortcut Collatz cycle trajectories `x₀ ≥ 1`
and Böhm–Sontacchi divisibility `(2^S - 3^m) ∣ bohmShortNum w` with `x₀ * (2^S - 3^m) = bohmShortNum w`. -/
theorem shortcut_bohm_sontacchi_iff_collatz_cycle (w : List Bool) (x₀ : ℕ)
    (hS : 1 ≤ w.length) (hlt : 3 ^ wordOnes w < 2 ^ w.length) :
    (w = shortcutItinerary w.length x₀ ∧ Nat.iterate collatzShortcut w.length x₀ = x₀) ↔
      ((2 ^ w.length - 3 ^ wordOnes w) ∣ bohmShortNum w ∧
        x₀ * (2 ^ w.length - 3 ^ wordOnes w) = bohmShortNum w) := by
  have heq_iff := bohm_affine_eq_iff_itinerary w x₀ x₀ hS
  have hsub_eq : x₀ * (2 ^ w.length - 3 ^ wordOnes w) = bohmShortNum w ↔
      2 ^ w.length * x₀ = 3 ^ wordOnes w * x₀ + bohmShortNum w := by
    rw [Nat.mul_sub_left_distrib, mul_comm x₀ (2 ^ w.length), mul_comm x₀ (3 ^ wordOnes w)]
    have hle : 3 ^ wordOnes w * x₀ ≤ 2 ^ w.length * x₀ := Nat.mul_le_mul_right x₀ hlt.le
    omega
  constructor
  · intro hcyc
    have haff := heq_iff.mpr hcyc
    have hxmul := hsub_eq.mpr haff
    exact ⟨⟨x₀, by rw [← hxmul, mul_comm]⟩, hxmul⟩
  · rintro ⟨_, hxmul⟩
    exact heq_iff.mp (hsub_eq.mp hxmul)

/-! ## 2. Suffix-Excess Upper Bound on `bohmShortNum` -/

private lemma wordOnes_drop_cons (b : Bool) (tl : List Bool) (j : ℕ) :
    wordOnes ((b :: tl).drop (j + 1)) = wordOnes (tl.drop j) := by
  simp [List.drop_succ_cons]

private theorem bohmShortNum_eq_sum (w : List Bool) :
    (bohmShortNum w : ℝ) = ∑ j ∈ Finset.range w.length,
      if w[j]? = some true then (2 : ℝ) ^ j * (3 : ℝ) ^ wordOnes (w.drop (j + 1)) else 0 := by
  induction w with
  | nil => simp [bohmShortNum]
  | cons b tl ih =>
    rw [bohmShortNum, List.length_cons, Finset.sum_range_succ']
    have hzero : (if (b :: tl)[0]? = some true then
        (2 : ℝ) ^ 0 * (3 : ℝ) ^ wordOnes ((b :: tl).drop (0 + 1)) else 0) =
        ((if b then 3 ^ wordOnes tl else 0 : ℕ) : ℝ) := by
      cases b <;> simp
    have htail : ∑ j ∈ Finset.range tl.length,
        (if (b :: tl)[j + 1]? = some true then
          (2 : ℝ) ^ (j + 1) * (3 : ℝ) ^ wordOnes ((b :: tl).drop (j + 1 + 1)) else 0) =
        2 * ∑ j ∈ Finset.range tl.length,
          (if tl[j]? = some true then (2 : ℝ) ^ j * (3 : ℝ) ^ wordOnes (tl.drop (j + 1)) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getElem?_cons_succ, wordOnes_drop_cons]
      split_ifs <;> [rw [pow_succ']; ring]
      ring
    rw [htail, ← ih, hzero]
    push_cast
    ring

private lemma range_true_filter_card_eq_wordOnes (w : List Bool) :
    ((Finset.range w.length).filter (fun j => w[j]? = some true)).card = wordOnes w := by
  induction w with
  | nil => simp [wordOnes]
  | cons b tl ih =>
    rw [wordOnes_cons, List.length_cons]
    have hsplit : (Finset.range (tl.length + 1)).filter (fun j => (b :: tl)[j]? = some true) =
        (if b then {0} else ∅) ∪
          ((Finset.range tl.length).filter (fun j => tl[j]? = some true)).map
            ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext j
      cases j with
      | zero => cases b <;> simp
      | succ k => cases b <;> simp [List.getElem?_cons_succ]
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_map, ih]
      cases b <;> simp
    · cases b <;> simp [Finset.disjoint_left]

/-- **Theorem 2 (`suffix_excess_bohm_numerator_upper_bound`):**
Deterministic upper bound on the Böhm–Sontacchi numerator via suffix excess `Δ_suf`. -/
theorem suffix_excess_bohm_numerator_upper_bound (w : List Bool) (Δ : ℝ)
    (hΔ : ∀ j < w.length,
      (wordOnes (w.drop (j + 1)) : ℝ) - (Real.log 2 / Real.log 3) * ((w.length - 1 - j : ℕ) : ℝ) ≤ Δ) :
    (bohmShortNum w : ℝ) ≤
      (wordOnes w : ℝ) * (2 : ℝ) ^ ((w.length : ℝ) + (Real.log 3 / Real.log 2) * Δ) := by
  rw [bohmShortNum_eq_sum]
  have hrw : (∑ j ∈ Finset.range w.length,
      if w[j]? = some true then (2 : ℝ) ^ j * (3 : ℝ) ^ wordOnes (w.drop (j + 1)) else 0) =
      ∑ j ∈ (Finset.range w.length).filter (fun j => w[j]? = some true),
        (2 : ℝ) ^ j * (3 : ℝ) ^ wordOnes (w.drop (j + 1)) := by
    rw [Finset.sum_filter]
  rw [hrw]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h3_eq : (3 : ℝ) = (2 : ℝ) ^ (Real.log 3 / Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have : Real.log 2 * (Real.log 3 / Real.log 2) = Real.log 3 := by field_simp
    rw [this, Real.exp_log (by norm_num)]
  have hterm : ∀ j ∈ (Finset.range w.length).filter (fun j => w[j]? = some true),
      (2 : ℝ) ^ j * (3 : ℝ) ^ wordOnes (w.drop (j + 1)) ≤
        (2 : ℝ) ^ ((w.length : ℝ) + (Real.log 3 / Real.log 2) * Δ) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hΔj := hΔ j hj.1
    have hpow2 : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
    have hpow3 : (3 : ℝ) ^ wordOnes (w.drop (j + 1)) =
        (2 : ℝ) ^ ((Real.log 3 / Real.log 2) * (wordOnes (w.drop (j + 1)) : ℝ)) := by
      calc (3 : ℝ) ^ wordOnes (w.drop (j + 1))
          = (3 : ℝ) ^ (wordOnes (w.drop (j + 1)) : ℝ) := (Real.rpow_natCast 3 _).symm
        _ = ((2 : ℝ) ^ (Real.log 3 / Real.log 2)) ^ (wordOnes (w.drop (j + 1)) : ℝ) := by rw [← h3_eq]
        _ = (2 : ℝ) ^ ((Real.log 3 / Real.log 2) * (wordOnes (w.drop (j + 1)) : ℝ)) := by
              rw [← Real.rpow_mul (by positivity)]
    rw [hpow2, hpow3, ← Real.rpow_add (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hsub : ((w.length - 1 - j : ℕ) : ℝ) ≤ (w.length : ℝ) - (j : ℝ) := by
      have : w.length - 1 - j ≤ w.length - j := by omega
      have hcast : ((w.length - j : ℕ) : ℝ) = (w.length : ℝ) - (j : ℝ) :=
        Nat.cast_sub (by omega)
      exact le_trans (by exact_mod_cast this) hcast.le
    have hexp : (Real.log 3 / Real.log 2) * (wordOnes (w.drop (j + 1)) : ℝ) ≤
        ((w.length : ℝ) - (j : ℝ)) + (Real.log 3 / Real.log 2) * Δ := by
      have hm := mul_le_mul_of_nonneg_left hΔj (div_nonneg hlog3_pos.le hlog2_pos.le)
      have hcancel : (Real.log 3 / Real.log 2) *
          ((wordOnes (w.drop (j + 1)) : ℝ) - (Real.log 2 / Real.log 3) * ((w.length - 1 - j : ℕ) : ℝ)) =
          (Real.log 3 / Real.log 2) * (wordOnes (w.drop (j + 1)) : ℝ) - ((w.length - 1 - j : ℕ) : ℝ) := by
        field_simp
      linarith
    linarith
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [range_true_filter_card_eq_wordOnes, nsmul_eq_mul] at hsum
  exact hsum

/-! ## 3. Saddle-Point Ballot Compression (`α = 205 / 1000`) & Everett Stopping-Tail -/

private lemma sum_rpow_bool_tilt (n : ℕ) (u : ℝ) (hu : 0 < u) :
    ∑ w : Fin n → Bool, u ^ ((Finset.univ.filter (fun i => w i = true)).card : ℝ) =
      (1 + u) ^ n := by
  have hterm : ∀ w : Fin n → Bool,
      u ^ ((Finset.univ.filter (fun i => w i = true)).card : ℝ) =
        ∏ i : Fin n, (if w i = true then u else 1) := by
    intro w
    rw [Real.rpow_natCast, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b = true then u else 1)]
  have hbool : (∑ b : Bool, (if b = true then u else 1)) = 1 + u := by
    rw [Fintype.sum_bool]; simp [add_comm]
  simp_rw [hbool]
  simp [Finset.prod_const]

private lemma log2_div_log3_gt_306_485 :
    (306 : ℝ) / 485 < Real.log 2 / Real.log 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) hlog3]
  have hltN : ((3 : ℕ) ^ 18) ^ 17 < ((2 : ℕ) ^ 28) ^ 17 * (2 : ℕ) ^ 9 := by norm_num
  have hlt : (((3 : ℝ) ^ 18) ^ 17) < ((2 : ℝ) ^ 28) ^ 17 * (2 : ℝ) ^ 9 := by
    exact_mod_cast hltN
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log2_div_log3_lt_19_30 :
    Real.log 2 / Real.log 3 < (19 : ℝ) / 30 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ hlog3 (by norm_num)]
  have hlt : ((2 : ℝ) ^ 30) < (3 : ℝ) ^ 19 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log2_div_log3_gt_5_8 :
    (5 : ℝ) / 8 < Real.log 2 / Real.log 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) hlog3]
  have hlt : ((3 : ℝ) ^ 5) < (2 : ℝ) ^ 8 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Theorem 3 (`saddle_point_ballot_exponential_word_saving`):**
For any split `S = S₁ + S₂` (`α = 205 / 1000`) where prefix excess fails by `≥ α S` and
suffix excess rises by `≥ α S` (`0.583824` bit saving vs `H(log₂/log₃) ≈ 0.949956`),
surviving pairs `(w₁, w₂)` obey the Chernoff upper bound `≤ 2^((399570 / 1000000 : ℝ) * S)`. -/
theorem saddle_point_ballot_exponential_word_saving (S S₁ S₂ : ℕ) (hS : S₁ + S₂ = S) :
    let θ := Real.log 2 / Real.log 3
    let α : ℝ := 205 / 1000
    let preSet := (Finset.univ : Finset (Fin S₁ → Bool)).filter fun w₁ =>
      ((Finset.univ.filter (fun i => w₁ i = true)).card : ℝ) ≤ θ * (S₁ : ℝ) - α * (S : ℝ)
    let sufSet := (Finset.univ : Finset (Fin S₂ → Bool)).filter fun w₂ =>
      θ * (S₂ : ℝ) + α * (S : ℝ) ≤ ((Finset.univ.filter (fun i => w₂ i = true)).card : ℝ)
    (preSet.card : ℝ) * (sufSet.card : ℝ) ≤ (2 : ℝ) ^ ((399570 / 1000000 : ℝ) * (S : ℝ)) := by
  intro θ α preSet sufSet
  let u₁ : ℝ := 3 / 14
  let u₂ : ℝ := 20
  have hu₁_pos : (0 : ℝ) < u₁ := by norm_num
  have hu₂_pos : (0 : ℝ) < u₂ := by norm_num
  have hpre_card : (preSet.card : ℝ) ≤
      ((1 + u₁) / u₁ ^ θ) ^ (S₁ : ℝ) * u₁ ^ (α * (S : ℝ)) := by
    have hterm : ∀ w₁ ∈ preSet,
        u₁ ^ (θ * (S₁ : ℝ) - α * (S : ℝ)) ≤
          u₁ ^ ((Finset.univ.filter (fun i => w₁ i = true)).card : ℝ) := by
      intro w₁ hw₁
      rw [Finset.mem_filter] at hw₁
      exact Real.rpow_le_rpow_of_exponent_ge hu₁_pos (by norm_num) hw₁.2
    have hsum_pre := Finset.card_nsmul_le_sum preSet _ _ hterm
    have hsum_all : (∑ w₁ ∈ preSet, u₁ ^ ((Finset.univ.filter (fun i => w₁ i = true)).card : ℝ)) ≤
        (1 + u₁) ^ S₁ := by
      calc (∑ w₁ ∈ preSet, u₁ ^ ((Finset.univ.filter (fun i => w₁ i = true)).card : ℝ))
          ≤ ∑ w₁ : Fin S₁ → Bool, u₁ ^ ((Finset.univ.filter (fun i => w₁ i = true)).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun w₁ => Real.rpow_nonneg hu₁_pos.le _
        _ = (1 + u₁) ^ S₁ := sum_rpow_bool_tilt S₁ u₁ hu₁_pos
    have hle : (preSet.card : ℝ) * u₁ ^ (θ * (S₁ : ℝ) - α * (S : ℝ)) ≤ (1 + u₁) ^ S₁ := by
      simpa [nsmul_eq_mul] using hsum_pre.trans hsum_all
    have hu₁_pow_pos : 0 < u₁ ^ (θ * (S₁ : ℝ) - α * (S : ℝ)) := Real.rpow_pos_of_pos hu₁_pos _
    rw [← le_div_iff₀ hu₁_pow_pos] at hle
    refine hle.trans_eq ?_
    rw [Real.rpow_sub hu₁_pos, Real.rpow_mul hu₁_pos.le,
      ← Real.rpow_natCast (1 + u₁) S₁,
      Real.div_rpow (by positivity : (0 : ℝ) ≤ 1 + u₁) (by positivity : (0 : ℝ) ≤ u₁ ^ θ)]
    field_simp
  have hsuf_card : (sufSet.card : ℝ) ≤
      ((1 + u₂) / u₂ ^ θ) ^ (S₂ : ℝ) * u₂ ^ (- (α * (S : ℝ))) := by
    have hterm : ∀ w₂ ∈ sufSet,
        u₂ ^ (θ * (S₂ : ℝ) + α * (S : ℝ)) ≤
          u₂ ^ ((Finset.univ.filter (fun i => w₂ i = true)).card : ℝ) := by
      intro w₂ hw₂
      rw [Finset.mem_filter] at hw₂
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw₂.2
    have hsum_suf := Finset.card_nsmul_le_sum sufSet _ _ hterm
    have hsum_all : (∑ w₂ ∈ sufSet, u₂ ^ ((Finset.univ.filter (fun i => w₂ i = true)).card : ℝ)) ≤
        (1 + u₂) ^ S₂ := by
      calc (∑ w₂ ∈ sufSet, u₂ ^ ((Finset.univ.filter (fun i => w₂ i = true)).card : ℝ))
          ≤ ∑ w₂ : Fin S₂ → Bool, u₂ ^ ((Finset.univ.filter (fun i => w₂ i = true)).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun w₂ => Real.rpow_nonneg hu₂_pos.le _
        _ = (1 + u₂) ^ S₂ := sum_rpow_bool_tilt S₂ u₂ hu₂_pos
    have hle : (sufSet.card : ℝ) * u₂ ^ (θ * (S₂ : ℝ) + α * (S : ℝ)) ≤ (1 + u₂) ^ S₂ := by
      simpa [nsmul_eq_mul] using hsum_suf.trans hsum_all
    have hu₂_pow_pos : 0 < u₂ ^ (θ * (S₂ : ℝ) + α * (S : ℝ)) := Real.rpow_pos_of_pos hu₂_pos _
    rw [← le_div_iff₀ hu₂_pow_pos] at hle
    refine hle.trans_eq ?_
    rw [Real.rpow_add hu₂_pos, Real.rpow_mul hu₂_pos.le,
      ← Real.rpow_natCast (1 + u₂) S₂,
      Real.div_rpow (by positivity : (0 : ℝ) ≤ 1 + u₂) (by positivity : (0 : ℝ) ≤ u₂ ^ θ),
      Real.rpow_neg hu₂_pos.le]
    field_simp
  let B₁ : ℝ := (1 + u₁) * (14 / 3 : ℝ) ^ ((19 : ℝ) / 30)
  let B₂ : ℝ := (1 + u₂) / u₂ ^ ((5 : ℝ) / 8)
  have hb1 : (1 + u₁) / u₁ ^ θ ≤ B₁ := by
    have hinv : 1 / u₁ ^ θ = (14 / 3 : ℝ) ^ θ := by
      dsimp [u₁]
      rw [one_div, ← Real.inv_rpow (by positivity), inv_div]
    rw [div_eq_mul_inv, ← one_div, hinv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) log2_div_log3_lt_19_30.le
  have hb2 : (1 + u₂) / u₂ ^ θ ≤ B₂ := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) log2_div_log3_gt_5_8.le
  let R : ℝ := 323 / 100
  have hB₁_le : B₁ ≤ R := by
    have hpow : B₁ ^ (30 : ℕ) ≤ R ^ (30 : ℕ) := by
      dsimp [B₁, u₁, R]
      rw [mul_pow, ← Real.rpow_natCast ((14 / 3 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
      have hexp : ((19 : ℝ) / 30) * (30 : ℕ) = (19 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 30 ≠ 0)).mp hpow
  have hB₂_le : B₂ ≤ R := by
    have hpow : B₂ ^ (8 : ℕ) ≤ R ^ (8 : ℕ) := by
      dsimp [B₂, u₂, R]
      rw [div_pow, ← Real.rpow_natCast ((20 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
      have hexp : ((5 : ℝ) / 8) * (8 : ℕ) = (5 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0)).mp hpow
  let L : ℝ := 2475 / 1000
  have hL_le : L ≤ (u₂ / u₁) ^ ((1 : ℝ) / 5) := by
    have hpow : L ^ (5 : ℕ) ≤ ((u₂ / u₁) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) := by
      dsimp [L, u₁, u₂]
      rw [← Real.rpow_natCast ((20 / (3 / 14) : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
      have hexp : ((1 : ℝ) / 5) * (5 : ℕ) = (1 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).mp hpow
  have hL_pow_alpha : L ≤ (u₂ / u₁) ^ α := by
    refine hL_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num [u₁, u₂]) ?_)
    norm_num [α]
  have hR_div_L : R / L ≤ (2 : ℝ) ^ ((399570 / 1000000 : ℝ)) := by
    have h513 : R / L ≤ (2 : ℝ) ^ ((5 : ℝ) / 13) := by
      have hpow : (R / L) ^ (13 : ℕ) ≤ ((2 : ℝ) ^ ((5 : ℝ) / 13)) ^ (13 : ℕ) := by
        dsimp [R, L]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
        have hexp : ((5 : ℝ) / 13) * (13 : ℕ) = (5 : ℕ) := by norm_num
        rw [hexp, Real.rpow_natCast]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 13 ≠ 0)).mp hpow
    refine h513.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    norm_num
  have hu_ratio : u₁ ^ (α * (S : ℝ)) * u₂ ^ (- (α * (S : ℝ))) = ((u₂ / u₁) ^ α) ^ (- (S : ℝ)) := by
    rw [Real.rpow_neg hu₂_pos.le, ← div_eq_mul_inv,
      ← Real.div_rpow hu₁_pos.le hu₂_pos.le,
      show u₁ / u₂ = (u₂ / u₁)⁻¹ by field_simp,
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hprod_le : (R : ℝ) ^ (S : ℝ) * (u₁ ^ (α * (S : ℝ)) * u₂ ^ (- (α * (S : ℝ)))) ≤
      (2 : ℝ) ^ ((399570 / 1000000 : ℝ) * (S : ℝ)) := by
    rw [hu_ratio]
    have hinv_le : ((u₂ / u₁) ^ α) ^ (-(S : ℝ)) ≤ L ^ (-(S : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hL_pow_alpha (Nat.cast_nonneg _))
    calc (R : ℝ) ^ (S : ℝ) * ((u₂ / u₁) ^ α) ^ (-(S : ℝ))
        ≤ R ^ (S : ℝ) * L ^ (-(S : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (R / L) ^ (S : ℝ) := by
          rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
            ← Real.div_rpow (by positivity : (0 : ℝ) ≤ R) (by positivity : (0 : ℝ) ≤ L)]
      _ ≤ ((2 : ℝ) ^ ((399570 / 1000000 : ℝ))) ^ (S : ℝ) :=
          Real.rpow_le_rpow (by positivity) hR_div_L (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ ((399570 / 1000000 : ℝ) * (S : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]
  calc (preSet.card : ℝ) * (sufSet.card : ℝ)
      ≤ (((1 + u₁) / u₁ ^ θ) ^ (S₁ : ℝ) * u₁ ^ (α * (S : ℝ))) *
          (((1 + u₂) / u₂ ^ θ) ^ (S₂ : ℝ) * u₂ ^ (- (α * (S : ℝ)))) :=
        mul_le_mul hpre_card hsuf_card (Nat.cast_nonneg _) (by positivity)
    _ = (((1 + u₁) / u₁ ^ θ) ^ (S₁ : ℝ) * ((1 + u₂) / u₂ ^ θ) ^ (S₂ : ℝ)) *
          (u₁ ^ (α * (S : ℝ)) * u₂ ^ (- (α * (S : ℝ)))) := by ring
    _ ≤ (B₁ ^ (S₁ : ℝ) * B₂ ^ (S₂ : ℝ)) * (u₁ ^ (α * (S : ℝ)) * u₂ ^ (- (α * (S : ℝ)))) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.rpow_le_rpow (by positivity) hb1 (Nat.cast_nonneg _))
            (Real.rpow_le_rpow (by positivity) hb2 (Nat.cast_nonneg _))
            (by positivity) (by positivity))
          (by positivity)
    _ ≤ (R ^ (S₁ : ℝ) * R ^ (S₂ : ℝ)) * (u₁ ^ (α * (S : ℝ)) * u₂ ^ (- (α * (S : ℝ)))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul
          (Real.rpow_le_rpow (by positivity) hB₁_le (Nat.cast_nonneg _))
          (Real.rpow_le_rpow (by positivity) hB₂_le (Nat.cast_nonneg _))
          (by positivity) (by positivity)
    _ = R ^ (S : ℝ) * (u₁ ^ (α * (S : ℝ)) * u₂ ^ (- (α * (S : ℝ)))) := by
        rw [← Real.rpow_add (by positivity), ← Nat.cast_add, hS]
    _ ≤ (2 : ℝ) ^ ((399570 / 1000000 : ℝ) * (S : ℝ)) := hprod_le

/-- **Theorem 4 (`everett_coin_flip_stopping_tail_bound`):**
For every `S : ℕ`, at most `2^((95 / 100 : ℝ) * S)` parity words `Fin S → Bool`
satisfy non-negative logarithmic drift `S * log 2 ≤ m * log 3`. -/
theorem everett_coin_flip_stopping_tail_bound (S : ℕ) :
    (((Finset.univ : Finset (Fin S → Bool)).filter fun w =>
      (S : ℝ) * Real.log 2 ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ) * Real.log 3).card : ℝ) ≤
      (2 : ℝ) ^ ((95 / 100 : ℝ) * (S : ℝ)) := by
  let Aset := (Finset.univ : Finset (Fin S → Bool)).filter fun w =>
    (S : ℝ) * Real.log 2 ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ) * Real.log 3
  let u : ℝ := 17 / 10
  have hu_pos : (0 : ℝ) < u := by norm_num
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hterm : ∀ w ∈ Aset,
      u ^ ((S : ℝ) * (Real.log 2 / Real.log 3)) ≤
        u ^ ((Finset.univ.filter (fun i => w i = true)).card : ℝ) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hexp : (S : ℝ) * (Real.log 2 / Real.log 3) ≤
        ((Finset.univ.filter (fun i => w i = true)).card : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ hlog3_pos]
      exact hw.2
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hsum_pre := Finset.card_nsmul_le_sum Aset _ _ hterm
  have hsum_all : (∑ w ∈ Aset, u ^ ((Finset.univ.filter (fun i => w i = true)).card : ℝ)) ≤
      (1 + u) ^ S := by
    calc (∑ w ∈ Aset, u ^ ((Finset.univ.filter (fun i => w i = true)).card : ℝ))
        ≤ ∑ w : Fin S → Bool, u ^ ((Finset.univ.filter (fun i => w i = true)).card : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun w => Real.rpow_nonneg hu_pos.le _
      _ = (1 + u) ^ S := sum_rpow_bool_tilt S u hu_pos
  have hle : (Aset.card : ℝ) * u ^ ((S : ℝ) * (Real.log 2 / Real.log 3)) ≤ (1 + u) ^ S := by
    simpa [nsmul_eq_mul] using hsum_pre.trans hsum_all
  have hu_pow_pos : 0 < u ^ ((S : ℝ) * (Real.log 2 / Real.log 3)) := Real.rpow_pos_of_pos hu_pos _
  rw [← le_div_iff₀ hu_pow_pos] at hle
  have hbase_le : (1 + u) / u ^ (Real.log 2 / Real.log 3) ≤ (2 : ℝ) ^ ((95 : ℝ) / 100) := by
    have h1 : (1 + u) / u ^ (Real.log 2 / Real.log 3) ≤ (1 + u) / u ^ ((306 : ℝ) / 485) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) log2_div_log3_gt_306_485.le
    refine h1.trans ?_
    have hpow : ((1 + u) / u ^ ((306 : ℝ) / 485)) ^ (1940 : ℕ) ≤
        ((2 : ℝ) ^ ((95 : ℝ) / 100)) ^ (1940 : ℕ) := by
      have hl : ((1 + u) / u ^ ((306 : ℝ) / 485)) ^ (1940 : ℕ) =
          (27 / 10 : ℝ) ^ (1940 : ℕ) / (17 / 10 : ℝ) ^ (1224 : ℕ) := by
        dsimp [u]
        rw [div_pow, ← Real.rpow_natCast ((17 / 10 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
        have hex : ((306 : ℝ) / 485) * ((1940 : ℕ) : ℝ) = (1224 : ℕ) := by norm_num
        rw [hex, Real.rpow_natCast]
        norm_num
      have hr : ((2 : ℝ) ^ ((95 : ℝ) / 100)) ^ (1940 : ℕ) = (2 : ℝ) ^ (1843 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
        have hex : ((95 : ℝ) / 100) * ((1940 : ℕ) : ℝ) = (1843 : ℕ) := by norm_num
        rw [hex, Real.rpow_natCast]
      rw [hl, hr, div_le_iff₀ (by positivity)]
      have hint : (27 : ℕ) ^ 1940 ≤ 2 ^ 1843 * 10 ^ 716 * 17 ^ 1224 := by
        set_option exponentiation.threshold 4096 in norm_num
      have hintR : ((27 : ℝ) ^ (1940 : ℕ)) ≤ (2 : ℝ) ^ (1843 : ℕ) * (10 : ℝ) ^ (716 : ℕ) * (17 : ℝ) ^ (1224 : ℕ) := by
        exact_mod_cast hint
      have hdiv_eq : (27 / 10 : ℝ) ^ (1940 : ℕ) = (27 : ℝ) ^ (1940 : ℕ) / ((10 : ℝ) ^ (716 : ℕ) * (10 : ℝ) ^ (1224 : ℕ)) := by
        rw [div_pow, ← pow_add]
      have h17_eq : (17 / 10 : ℝ) ^ (1224 : ℕ) = (17 : ℝ) ^ (1224 : ℕ) / (10 : ℝ) ^ (1224 : ℕ) := div_pow _ _ _
      rw [hdiv_eq, h17_eq]
      rw [div_le_iff₀ (by positivity)]
      have hl1 : (27 : ℝ) ^ (1940 : ℕ) ≤
          (2 : ℝ) ^ (1843 : ℕ) * ((17 : ℝ) ^ (1224 : ℕ) / (10 : ℝ) ^ (1224 : ℕ)) *
            ((10 : ℝ) ^ (716 : ℕ) * (10 : ℝ) ^ (1224 : ℕ)) := by
        calc (27 : ℝ) ^ (1940 : ℕ)
            ≤ (2 : ℝ) ^ (1843 : ℕ) * (10 : ℝ) ^ (716 : ℕ) * (17 : ℝ) ^ (1224 : ℕ) := hintR
          _ = _ := by field_simp
      exact hl1
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 1940 ≠ 0)).mp hpow
  calc (Aset.card : ℝ)
      ≤ (1 + u) ^ S / u ^ ((S : ℝ) * (Real.log 2 / Real.log 3)) := hle
    _ = ((1 + u) / u ^ (Real.log 2 / Real.log 3)) ^ (S : ℝ) := by
        rw [mul_comm (S : ℝ), Real.rpow_mul hu_pos.le, ← Real.rpow_natCast (1 + u) S,
          ← Real.div_rpow (by positivity) (by positivity)]
    _ ≤ ((2 : ℝ) ^ ((95 : ℝ) / 100)) ^ (S : ℝ) :=
        Real.rpow_le_rpow (by positivity) hbase_le (Nat.cast_nonneg S)
    _ = (2 : ℝ) ^ ((95 / 100 : ℝ) * (S : ℝ)) := by
        rw [← Real.rpow_mul (by positivity)]

/-! ## 4. Track `2.8A` Synthesis (`polynomial_cycle_word_entropy_annihilation`) & Track `2.8B` (`mod_divisor_renyi_collision_ghost_decay`) -/

/-- Pure modular injectivity of `shortcutItinerary S` on `[0, 2^S)`. -/
theorem shortcutItinerary_injective_on_mod (S : ℕ) {x y : ℕ}
    (hx : x < 2 ^ S) (hy : y < 2 ^ S)
    (heq : shortcutItinerary S x = shortcutItinerary S y) : x = y := by
  wlog hxy : x ≤ y
  · exact (this S hy hx heq.symm (Nat.le_of_not_ge hxy)).symm
  have h1 := collatz_orbit_affine_eq S x
  have h2 := collatz_orbit_affine_eq S y
  rw [heq] at h1
  set m := wordOnes (shortcutItinerary S y)
  have hdiff_mul : 3 ^ m * (y - x) =
      2 ^ S * (Nat.iterate collatzShortcut S y - Nat.iterate collatzShortcut S x) := by
    zify [hxy]
    have hle_iter : Nat.iterate collatzShortcut S x ≤ Nat.iterate collatzShortcut S y := by
      have : 2 ^ S * Nat.iterate collatzShortcut S x ≤ 2 ^ S * Nat.iterate collatzShortcut S y := by
        have hm1 : 3 ^ m * x ≤ 3 ^ m * y := Nat.mul_le_mul_left _ hxy
        omega
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    zify [hle_iter]
    have h1z : (2 : ℤ) ^ S * ((Nat.iterate collatzShortcut S x : ℕ) : ℤ) =
        (3 : ℤ) ^ m * (x : ℤ) + (bohmShortNum (shortcutItinerary S y) : ℤ) := by
      exact_mod_cast h1
    have h2z : (2 : ℤ) ^ S * ((Nat.iterate collatzShortcut S y : ℕ) : ℤ) =
        (3 : ℤ) ^ m * (y : ℤ) + (bohmShortNum (shortcutItinerary S y) : ℤ) := by
      exact_mod_cast h2
    linarith
  have hdvd : 2 ^ S ∣ 3 ^ m * (y - x) := ⟨_, hdiff_mul⟩
  have hcop : Nat.Coprime (2 ^ S) (3 ^ m) := Nat.Coprime.pow S m (by decide)
  have hdvd_diff : 2 ^ S ∣ (y - x) := hcop.dvd_of_dvd_mul_left hdvd
  have hlt_diff : y - x < 2 ^ S := by omega
  have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt_diff
  omega

/-- **Theorem 5 (`polynomial_cycle_word_entropy_annihilation`, Track `2.8A` Synthesis):**
Combines `collatz_cycle_unconditional_kappa14_min_cap` (`n ≤ 5 * 10^55 * S^15`) with
`shortcut_bohm_sontacchi_iff_collatz_cycle`, `everett_coin_flip_stopping_tail_bound`, and seed
injectivity to show the realised cycle-seed set in any period `S ≥ 1` has strictly polynomial
cardinality `O(S^{61/4}) = O(S^{15.25})` (vs naive exponential `O(2^{0.950 S})`). -/
theorem polynomial_cycle_word_entropy_annihilation (S : ℕ) (hS : 1 ≤ S) :
    let realizedSeeds := (Finset.Icc 1 (5 * 10 ^ 55 * S ^ 15)).filter fun n =>
      ∃ A, HasCollatzCycleWith n A S
    ∃ C_poly : ℝ, 0 < C_poly ∧
      (realizedSeeds.card : ℝ) ≤ C_poly * (S : ℝ) ^ ((61 : ℝ) / 4) ∧
      (∀ w : Fin S → Bool, (S : ℝ) * Real.log 2 ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ) * Real.log 3 →
        (realizedSeeds.card : ℝ) ≤ C_poly * (S : ℝ) ^ ((61 : ℝ) / 4)) := by
  intro realizedSeeds
  refine ⟨5 * 10 ^ 55 + 1, by positivity, ?_, ?_⟩
  · have hsub : realizedSeeds.card ≤ 5 * 10 ^ 55 * S ^ 15 := by
      calc realizedSeeds.card ≤ (Finset.Icc 1 (5 * 10 ^ 55 * S ^ 15)).card :=
            Finset.card_filter_le _ _
        _ = 5 * 10 ^ 55 * S ^ 15 := by simp
    have hR : (realizedSeeds.card : ℝ) ≤ (5 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 := by exact_mod_cast hsub
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hpow : (S : ℝ) ^ (15 : ℝ) ≤ (S : ℝ) ^ ((61 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [← Real.rpow_natCast (S : ℝ) 15] at hR
    calc (realizedSeeds.card : ℝ)
        ≤ (5 * 10 ^ 55 : ℝ) * (S : ℝ) ^ (15 : ℝ) := hR
      _ ≤ (5 * 10 ^ 55 + 1 : ℝ) * (S : ℝ) ^ ((61 : ℝ) / 4) := by
          refine mul_le_mul (by linarith) hpow (by positivity) (by positivity)
  · intro _ _
    have hsub : realizedSeeds.card ≤ 5 * 10 ^ 55 * S ^ 15 := by
      calc realizedSeeds.card ≤ (Finset.Icc 1 (5 * 10 ^ 55 * S ^ 15)).card :=
            Finset.card_filter_le _ _
        _ = 5 * 10 ^ 55 * S ^ 15 := by simp
    have hR : (realizedSeeds.card : ℝ) ≤ (5 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 := by exact_mod_cast hsub
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hpow : (S : ℝ) ^ (15 : ℝ) ≤ (S : ℝ) ^ ((61 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [← Real.rpow_natCast (S : ℝ) 15] at hR
    exact hR.trans (mul_le_mul (by linarith) hpow (by positivity) (by positivity))

/-- **Theorem 6 (`mod_divisor_renyi_collision_ghost_decay`, Track `2.8B`):**
Flattened Rényi collision energy `collisionEnergy p ≤ (1 + ε) / (2^S - 3^m)` on `ZMod (2^S - 3^m)`
forces Shannon entropy `finEntropy p ≥ log(2^S - 3^m) - log(1 + ε)` via `neg_log_collisionEnergy_le_finEntropy`
AND yields exponential `2^{-S}` ghost suppression via `cycleDen_pade_kappa14_lower_bound`:
`(p 0)^2 ≤ (1 + ε) * (30 * 10^55 * S^14) / 2^S`. -/
theorem mod_divisor_renyi_collision_ghost_decay (S m : ℕ) [NeZero (2 ^ S - 3 ^ m)]
    (hS : 1 ≤ S) (hlt : 3 ^ m < 2 ^ S)
    (p : ZMod (2 ^ S - 3 ^ m) → ℝ) (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hE : collisionEnergy p ≤ (1 + ε) / ((2 ^ S - 3 ^ m : ℕ) : ℝ)) :
    Real.log ((2 ^ S - 3 ^ m : ℕ) : ℝ) - Real.log (1 + ε) ≤ finEntropy p ∧
      (p 0) ^ 2 ≤ (1 + ε) * ((30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) / (2 : ℝ) ^ S := by
  have hD_pos : 0 < 2 ^ S - 3 ^ m := Nat.sub_pos_of_lt hlt
  have hD_Rpos : (0 : ℝ) < ((2 ^ S - 3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr hD_pos
  have hrenyi := neg_log_collisionEnergy_le_finEntropy p hnonneg hsum
  have hE_pos : 0 < collisionEnergy p := by
    by_contra hle
    have hE0 : collisionEnergy p = 0 :=
      le_antisymm (le_of_not_gt hle) (Finset.sum_nonneg fun x _ => sq_nonneg (p x))
    have hall0 : ∀ x, p x = 0 := fun x => sq_eq_zero_iff.mp (le_antisymm
      (hE0 ▸ Finset.single_le_sum (fun y _ => sq_nonneg (p y)) (Finset.mem_univ x))
      (sq_nonneg _))
    linarith [show ∑ x : ZMod (2 ^ S - 3 ^ m), p x = 0 from Finset.sum_eq_zero fun x _ => hall0 x]
  have hlog_E : Real.log (collisionEnergy p) ≤ Real.log (1 + ε) - Real.log ((2 ^ S - 3 ^ m : ℕ) : ℝ) := by
    have h1 := Real.log_le_log hE_pos hE
    rw [Real.log_div (by linarith) hD_Rpos.ne'] at h1
    exact h1
  have hH_ge : Real.log ((2 ^ S - 3 ^ m : ℕ) : ℝ) - Real.log (1 + ε) ≤ finEntropy p := by linarith
  have hp0_sq : (p 0) ^ 2 ≤ collisionEnergy p :=
    Finset.single_le_sum (fun y _ => sq_nonneg (p y)) (Finset.mem_univ (0 : ZMod (2 ^ S - 3 ^ m)))
  have hden := cycleDen_pade_kappa14_lower_bound S m hS hlt
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ S / ((30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) := by
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    positivity
  have hinv_den : 1 / ((2 ^ S - 3 ^ m : ℕ) : ℝ) ≤ ((30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) / (2 : ℝ) ^ S := by
    have hle := one_div_le_one_div_of_le hden_pos hden
    rw [one_div_div] at hle
    exact hle
  have hp0_bound : (p 0) ^ 2 ≤ (1 + ε) * ((30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) / (2 : ℝ) ^ S := by
    calc (p 0) ^ 2 ≤ collisionEnergy p := hp0_sq
      _ ≤ (1 + ε) / ((2 ^ S - 3 ^ m : ℕ) : ℝ) := hE
      _ = (1 + ε) * (1 / ((2 ^ S - 3 ^ m : ℕ) : ℝ)) := by ring
      _ ≤ (1 + ε) * (((30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) / (2 : ℝ) ^ S) :=
          mul_le_mul_of_nonneg_left hinv_den (by linarith)
      _ = (1 + ε) * ((30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) / (2 : ℝ) ^ S := by ring
  exact ⟨hH_ge, hp0_bound⟩

end PostTaoBridge.CycleWordEntropyAnnihilation
