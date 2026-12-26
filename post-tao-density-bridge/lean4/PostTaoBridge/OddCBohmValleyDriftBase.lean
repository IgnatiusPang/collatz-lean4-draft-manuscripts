/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.CycleWordEntropyAnnihilation
import PostTaoBridge.StrictValleyDriftBase
import PostTaoBridge.OddCFixedFloorCheckpointCore

/-!
# Odd-`c` Böhm–Sontacchi Affine Cycle Identity & Strict-Valley Non-Coalescence Base (`#258` Base)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) universal odd-`c` lift of the core affine,
arithmetic, and strict-valley non-coalescence foundations from
`CycleWordEntropyAnnihilation.lean`, `SubQuinticNecklaceCollapse.lean`, and
`StrictValleyDriftBase.lean`:

1. **Exact `c`-linear Böhm–Sontacchi affine identity (`collatz_orbit_affine_eq_odd_c`):**
   `2^S * (collatzShortcutC c)^[S] x₀ = 3^(wordOnes w) * x₀ + c * bohmShortNum w`,
   with `bohmShortNum w` completely independent of `c`.
2. **Exact cycle iff & `3 ∤ c` arithmetic obstructions (`shortcut_bohm_sontacchi_iff_cycle_odd_c`,
   `odd_c_cycle_coprime_three_and_primitive_dvd`):**
   - For every odd `c ≥ 1` with `3 ∤ c` and any cycle word `w` with `1 ≤ wordOnes w`,
     `3 ∤ bohmShortNum w` forces `3 ∤ x₀` (sharpness witnessed by `c = 3`, `x₀ = 3`).
   - Primitive odd-`c` cycles satisfy `(c / gcd c x₀) ∣ (2^S - 3^m)`; whenever
     `gcd c (2^S - 3^m) = 1`, `c ∣ x₀` and `x₀ / c` is a genuine `3x + 1` cycle.
3. **Odd-`c` Terras parity-vector bijection mod `2^S` (`terras_parity_vector_bijection_mod_pow2_odd_c`):**
   For every odd `c ≥ 1` and `S : ℕ`, `terrasVecC c S` is a bijection `Fin (2^S) ≃ (Fin S → Bool)`.
4. **Odd-`c` suffix-excess cap, strict-valley endpoint lock, prefix uniqueness, &
   localised non-coalescence (`suffix_excess_bohm_numerator_upper_bound_odd_c`,
   `strict_valley_endpoint_lock_odd_c`, `strict_valley_shell_prefix_uniqueness_odd_c`,
   `strict_valley_localised_non_coalescence_odd_c`).
-/

namespace PostTaoBridge.OddCBohmValleyDriftBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.StrictValleyDriftBase
open PostTaoBridge.OddCFixedFloorCheckpointCore

/-! ## 1. Odd-`c` Parity Itinerary, Terras Vector, & Affine Orbit Identity -/

/-- `S`-step parity itinerary of `collatzShortcutC c` starting at `x₀`. -/
def shortcutItineraryC (c : ℕ) : ℕ → ℕ → List Bool
  | 0, _ => []
  | S + 1, x => decide (x % 2 = 1) :: shortcutItineraryC c S (collatzShortcutC c x)

/-- Odd-`c` Terras `S`-step parity vector on `Fin S → Bool`. -/
def terrasVecC (c S x : ℕ) : Fin S → Bool :=
  fun i => decide (Nat.iterate (collatzShortcutC c) i.1 x % 2 = 1)

/-- Predicate stating that `n ≥ 1` lies on an `S`-step odd-`c` shortcut cycle with `A` odd steps. -/
def HasOddCCycleWith (c n A S : ℕ) : Prop :=
  1 ≤ n ∧ 1 ≤ S ∧ Nat.iterate (collatzShortcutC c) S n = n ∧
    wordOnes (shortcutItineraryC c S n) = A

@[simp] lemma shortcutItineraryC_length (c S x : ℕ) :
    (shortcutItineraryC c S x).length = S := by
  induction S generalizing x with
  | zero => rfl
  | succ S ih => simp [shortcutItineraryC, ih]

lemma shortcutItineraryC_one (S x : ℕ) :
    shortcutItineraryC 1 S x = shortcutItinerary S x := by
  induction S generalizing x with
  | zero => rfl
  | succ S ih =>
    simp [shortcutItineraryC, shortcutItinerary, collatzShortcutC_one, ih]

/-- Exact odd-`c` single-step identity (`c` odd ensures `3 * x + c` is even when `x` is odd). -/
lemma collatzShortcutC_two_mul_eq_of_odd {c : ℕ} (hc_odd : c % 2 = 1) (x : ℕ) :
    2 * collatzShortcutC c x =
      (if decide (x % 2 = 1) then 3 else 1) * x + (if decide (x % 2 = 1) then c else 0) := by
  unfold collatzShortcutC
  by_cases h : x % 2 = 0
  · simp [h]; omega
  · have hodd : x % 2 = 1 := by omega
    simp [hodd]; omega

/-- Forward affine orbit identity along `S` odd-`c` shortcut steps. -/
theorem collatz_orbit_affine_eq_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (S x₀ : ℕ) :
    2 ^ S * Nat.iterate (collatzShortcutC c) S x₀ =
      3 ^ wordOnes (shortcutItineraryC c S x₀) * x₀ +
        c * bohmShortNum (shortcutItineraryC c S x₀) := by
  induction S generalizing x₀ with
  | zero => simp [shortcutItineraryC, bohmShortNum]
  | succ S ih =>
    rw [Function.iterate_succ_apply, shortcutItineraryC, bohmShortNum, wordOnes_cons]
    have hstep := ih (collatzShortcutC c x₀)
    have htwo := collatzShortcutC_two_mul_eq_of_odd hc_odd x₀
    by_cases h : x₀ % 2 = 1
    · simp only [h, decide_true, ↓reduceIte] at htwo ⊢
      have hpow : 2 ^ (S + 1) * Nat.iterate (collatzShortcutC c) S (collatzShortcutC c x₀) =
          2 * (2 ^ S * Nat.iterate (collatzShortcutC c) S (collatzShortcutC c x₀)) := by ring
      rw [hpow, hstep]
      have h3 : 3 ^ (1 + wordOnes (shortcutItineraryC c S (collatzShortcutC c x₀))) =
          3 ^ wordOnes (shortcutItineraryC c S (collatzShortcutC c x₀)) * 3 := by
        rw [pow_add, pow_one, mul_comm]
      rw [h3]
      calc 2 * (3 ^ wordOnes (shortcutItineraryC c S (collatzShortcutC c x₀)) *
              collatzShortcutC c x₀ +
              c * bohmShortNum (shortcutItineraryC c S (collatzShortcutC c x₀)))
          = 3 ^ wordOnes (shortcutItineraryC c S (collatzShortcutC c x₀)) *
              (2 * collatzShortcutC c x₀) +
              2 * c * bohmShortNum (shortcutItineraryC c S (collatzShortcutC c x₀)) := by ring
        _ = 3 ^ wordOnes (shortcutItineraryC c S (collatzShortcutC c x₀)) * (3 * x₀ + c) +
              2 * c * bohmShortNum (shortcutItineraryC c S (collatzShortcutC c x₀)) := by rw [htwo]
        _ = 3 ^ wordOnes (shortcutItineraryC c S (collatzShortcutC c x₀)) * 3 * x₀ +
              c * (3 ^ wordOnes (shortcutItineraryC c S (collatzShortcutC c x₀)) +
                2 * bohmShortNum (shortcutItineraryC c S (collatzShortcutC c x₀))) := by ring
    · have heven : x₀ % 2 = 0 := by omega
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add] at htwo ⊢
      have hpow : 2 ^ (S + 1) * Nat.iterate (collatzShortcutC c) S (collatzShortcutC c x₀) =
          2 * (2 ^ S * Nat.iterate (collatzShortcutC c) S (collatzShortcutC c x₀)) := by ring
      rw [hpow, hstep]
      calc 2 * (3 ^ wordOnes (shortcutItineraryC c S (collatzShortcutC c x₀)) *
              collatzShortcutC c x₀ +
              c * bohmShortNum (shortcutItineraryC c S (collatzShortcutC c x₀)))
          = 3 ^ wordOnes (shortcutItineraryC c S (collatzShortcutC c x₀)) *
              (2 * collatzShortcutC c x₀) +
              2 * c * bohmShortNum (shortcutItineraryC c S (collatzShortcutC c x₀)) := by ring
        _ = 3 ^ wordOnes (shortcutItineraryC c S (collatzShortcutC c x₀)) * x₀ +
              c * (2 * bohmShortNum (shortcutItineraryC c S (collatzShortcutC c x₀))) := by
            rw [htwo]; ring

/-- Divisibility by `2^|w|` of `3^(wordOnes w) * x₀ + c * bohmShortNum w` recovers `w`. -/
theorem word_eq_shortcutItineraryC_of_dvd {c : ℕ} (hc_odd : c % 2 = 1) (w : List Bool) (x₀ : ℕ)
    (hdvd : 2 ^ w.length ∣ 3 ^ wordOnes w * x₀ + c * bohmShortNum w) :
    w = shortcutItineraryC c w.length x₀ := by
  induction w generalizing x₀ with
  | nil => rfl
  | cons b tl ih =>
    rw [List.length_cons, shortcutItineraryC, List.cons.injEq]
    have h2dvd : 2 ∣ 3 ^ wordOnes (b :: tl) * x₀ + c * bohmShortNum (b :: tl) :=
      dvd_trans (by rw [List.length_cons, pow_succ']; exact dvd_mul_right 2 (2 ^ tl.length)) hdvd
    have h3odd : ∀ k : ℕ, 3 ^ k % 2 = 1 := fun k => by
      induction k with
      | zero => decide
      | succ k ihk => rw [pow_succ]; omega
    have hbmod : b = decide (x₀ % 2 = 1) := by
      rw [wordOnes_cons, bohmShortNum] at h2dvd
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h2dvd
        have hm0 : (3 ^ wordOnes tl * x₀ + c * (2 * bohmShortNum tl)) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd h2dvd
        have hmul0 : (3 ^ wordOnes tl * x₀) % 2 = x₀ % 2 := by
          rw [Nat.mul_mod, h3odd (wordOnes tl), one_mul, Nat.mod_mod]
        have hcm0 : (c * (2 * bohmShortNum tl)) % 2 = 0 := by
          rw [Nat.mul_mod]; simp
        have hx0 : x₀ % 2 = 0 := by omega
        simp [hx0]
      · simp only [↓reduceIte] at h2dvd
        have hm0 : (3 ^ (1 + wordOnes tl) * x₀ + c * (3 ^ wordOnes tl + 2 * bohmShortNum tl)) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd h2dvd
        have hmul0 : (3 ^ (1 + wordOnes tl) * x₀) % 2 = x₀ % 2 := by
          rw [Nat.mul_mod, h3odd (1 + wordOnes tl), one_mul, Nat.mod_mod]
        have hcm0 : (c * (3 ^ wordOnes tl + 2 * bohmShortNum tl)) % 2 = 1 := by
          rw [Nat.mul_mod, Nat.add_mod, h3odd (wordOnes tl), hc_odd]
          norm_num
        have hx1 : x₀ % 2 = 1 := by omega
        simp [hx1]
    refine ⟨hbmod, ?_⟩
    have hstep_eq : 3 ^ wordOnes (b :: tl) * x₀ + c * bohmShortNum (b :: tl) =
        2 * (3 ^ wordOnes tl * collatzShortcutC c x₀ + c * bohmShortNum tl) := by
      have htwo := collatzShortcutC_two_mul_eq_of_odd hc_odd x₀
      rw [wordOnes_cons, bohmShortNum]
      cases b
      · have hx0 : x₀ % 2 = 0 := by
          cases hdec : decide (x₀ % 2 = 1)
          · simp only [decide_eq_false_iff_not] at hdec; omega
          · rw [hdec] at hbmod; exact absurd hbmod (by decide)
        simp only [hx0, (by decide : (0 : ℕ) ≠ 1), decide_false, Bool.false_eq_true,
          ↓reduceIte, zero_add] at htwo ⊢
        calc 3 ^ wordOnes tl * x₀ + c * (2 * bohmShortNum tl)
            = 3 ^ wordOnes tl * (2 * collatzShortcutC c x₀) + 2 * c * bohmShortNum tl := by
              rw [htwo]; ring
          _ = 2 * (3 ^ wordOnes tl * collatzShortcutC c x₀ + c * bohmShortNum tl) := by ring
      · have hx1 : x₀ % 2 = 1 := by
          cases hdec : decide (x₀ % 2 = 1)
          · rw [hdec] at hbmod; exact absurd hbmod (by decide)
          · simp only [decide_eq_true_eq] at hdec; exact hdec
        simp only [hx1, decide_true, ↓reduceIte] at htwo ⊢
        have h3 : 3 ^ (1 + wordOnes tl) = 3 ^ wordOnes tl * 3 := by rw [pow_add, pow_one, mul_comm]
        rw [h3]
        calc 3 ^ wordOnes tl * 3 * x₀ + c * (3 ^ wordOnes tl + 2 * bohmShortNum tl)
            = 3 ^ wordOnes tl * (3 * x₀ + c) + 2 * c * bohmShortNum tl := by ring
          _ = 3 ^ wordOnes tl * (2 * collatzShortcutC c x₀) + 2 * c * bohmShortNum tl := by
              rw [htwo]
          _ = 2 * (3 ^ wordOnes tl * collatzShortcutC c x₀ + c * bohmShortNum tl) := by ring
    have hdvd_tl : 2 ^ tl.length ∣ 3 ^ wordOnes tl * collatzShortcutC c x₀ + c * bohmShortNum tl := by
      rw [hstep_eq, List.length_cons, pow_succ'] at hdvd
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
    exact ih (collatzShortcutC c x₀) hdvd_tl

/-- Exact affine Böhm–Sontacchi equivalence for odd-`c` shortcut orbits. -/
theorem bohm_affine_eq_iff_itinerary_odd_c {c : ℕ} (hc_odd : c % 2 = 1)
    (w : List Bool) (x₀ y : ℕ) :
    (w = shortcutItineraryC c w.length x₀ ∧ Nat.iterate (collatzShortcutC c) w.length x₀ = y) ↔
      2 ^ w.length * y = 3 ^ wordOnes w * x₀ + c * bohmShortNum w := by
  constructor
  · rintro ⟨hw, hy⟩
    have haff := collatz_orbit_affine_eq_odd_c hc_odd w.length x₀
    rw [← hw, hy] at haff
    exact haff
  · intro heq
    have hdvd : 2 ^ w.length ∣ 3 ^ wordOnes w * x₀ + c * bohmShortNum w := ⟨y, heq.symm⟩
    have hw := word_eq_shortcutItineraryC_of_dvd hc_odd w x₀ hdvd
    refine ⟨hw, ?_⟩
    have haff := collatz_orbit_affine_eq_odd_c hc_odd w.length x₀
    rw [← hw] at haff
    have hmul : 2 ^ w.length * Nat.iterate (collatzShortcutC c) w.length x₀ = 2 ^ w.length * y :=
      haff.trans heq.symm
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) w.length) hmul

/-- **Principal Lemma 1 (`shortcut_bohm_sontacchi_iff_cycle_odd_c`):**
Exact Böhm–Sontacchi cycle equivalence for every odd `c ≥ 1`. -/
theorem shortcut_bohm_sontacchi_iff_cycle_odd_c {c : ℕ} (hc_odd : c % 2 = 1)
    (w : List Bool) (x₀ : ℕ) (hlt : 3 ^ wordOnes w < 2 ^ w.length) :
    (w = shortcutItineraryC c w.length x₀ ∧ Nat.iterate (collatzShortcutC c) w.length x₀ = x₀) ↔
      ((2 ^ w.length - 3 ^ wordOnes w) ∣ c * bohmShortNum w ∧
        x₀ * (2 ^ w.length - 3 ^ wordOnes w) = c * bohmShortNum w) := by
  rw [bohm_affine_eq_iff_itinerary_odd_c hc_odd w x₀ x₀]
  have hsub_eq : x₀ * (2 ^ w.length - 3 ^ wordOnes w) = c * bohmShortNum w ↔
      2 ^ w.length * x₀ = 3 ^ wordOnes w * x₀ + c * bohmShortNum w := by
    rw [Nat.mul_sub_left_distrib]
    have hle : x₀ * 3 ^ wordOnes w ≤ x₀ * 2 ^ w.length := Nat.mul_le_mul_left x₀ hlt.le
    have hmc1 : x₀ * 2 ^ w.length = 2 ^ w.length * x₀ := Nat.mul_comm _ _
    have hmc2 : x₀ * 3 ^ wordOnes w = 3 ^ wordOnes w * x₀ := Nat.mul_comm _ _
    omega
  constructor
  · intro heq
    have hm := hsub_eq.mpr heq
    exact ⟨⟨x₀, by linarith⟩, hm⟩
  · rintro ⟨_, hm⟩
    exact hsub_eq.mp hm

/-! ## 2. `3 ∤ c` Non-Divisibility, Primitive Denominator Law, & Terras Bijection -/

/-- For any word containing at least one odd (`true`) step, `3 ∤ bohmShortNum w`. -/
lemma three_not_dvd_bohmShortNum_of_wordOnes_pos :
    ∀ w : List Bool, 1 ≤ wordOnes w → bohmShortNum w % 3 ≠ 0
  | [], h => by simp [wordOnes] at h
  | b :: tl, h => by
    rw [bohmShortNum]
    by_cases htl : 1 ≤ wordOnes tl
    · have ih := three_not_dvd_bohmShortNum_of_wordOnes_pos tl htl
      have h3dvd : (if b then 3 ^ wordOnes tl else 0) % 3 = 0 := by
        cases b
        · simp
        · simp only [↓reduceIte]
          exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
      omega
    · have htl0 : wordOnes tl = 0 := by omega
      have hb : b = true := by
        rw [wordOnes_cons] at h
        cases b <;> simp_all
      have hbohm0 : bohmShortNum tl = 0 := by
        clear h htl hb
        induction tl with
        | nil => rfl
        | cons d rest ihr =>
          rw [wordOnes_cons] at htl0
          cases d <;> simp_all [bohmShortNum]
      simp [hb, htl0, hbohm0]

/-- **Principal Lemma 2 (`odd_c_cycle_coprime_three_and_primitive_dvd`):**
For every odd `c ≥ 1` with `3 ∤ c`, any cycle `(x₀, w)` with `3^(wordOnes w) < 2^|w|` satisfies:
1. If `1 ≤ wordOnes w`, then `3 ∤ x₀` (sharpness: `c = 3` admits the cycle `3 → 6 → 3`).
2. `(c / gcd c x₀) ∣ (2^|w| - 3^(wordOnes w))`.
3. If `gcd c (2^|w| - 3^(wordOnes w)) = 1`, then `c ∣ x₀` and `x₀ / c` is a genuine `3x + 1` cycle
   with the exact same parity word `w`. -/
theorem odd_c_cycle_coprime_three_and_primitive_dvd {c : ℕ} (hc_odd : c % 2 = 1)
    (hc_three : c % 3 ≠ 0) (w : List Bool) (x₀ : ℕ)
    (hlt : 3 ^ wordOnes w < 2 ^ w.length)
    (hcyc : w = shortcutItineraryC c w.length x₀ ∧
      Nat.iterate (collatzShortcutC c) w.length x₀ = x₀) :
    (1 ≤ wordOnes w → x₀ % 3 ≠ 0) ∧
      (c / Nat.gcd c x₀) ∣ (2 ^ w.length - 3 ^ wordOnes w) ∧
      (Nat.gcd c (2 ^ w.length - 3 ^ wordOnes w) = 1 →
        c ∣ x₀ ∧ w = shortcutItinerary w.length (x₀ / c) ∧
          Nat.iterate collatzShortcut w.length (x₀ / c) = x₀ / c) := by
  have hbs := (shortcut_bohm_sontacchi_iff_cycle_odd_c hc_odd w x₀ hlt).mp hcyc
  set D := 2 ^ w.length - 3 ^ wordOnes w
  set B := bohmShortNum w
  have heq : x₀ * D = c * B := hbs.2
  have hnot3 : 1 ≤ wordOnes w → x₀ % 3 ≠ 0 := by
    intro hm hx3
    have hB3 := three_not_dvd_bohmShortNum_of_wordOnes_pos w hm
    have h3dvd_lhs : 3 ∣ x₀ * D := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hx3) D
    rw [heq] at h3dvd_lhs
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3dvd_lhs with h3c | h3B
    · exact hc_three (Nat.mod_eq_zero_of_dvd h3c)
    · exact hB3 (Nat.mod_eq_zero_of_dvd h3B)
  have hprim_dvd : (c / Nat.gcd c x₀) ∣ D := by
    set g := Nat.gcd c x₀
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x₀ (by omega)
    have hcop : Nat.Coprime (c / g) (x₀ / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hc_eq : c = g * (c / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c x₀)).symm
    have hx_eq : x₀ = g * (x₀ / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right c x₀)).symm
    have hred : (x₀ / g) * D = (c / g) * B := by
      have h1 : g * ((x₀ / g) * D) = g * ((c / g) * B) := by
        calc g * ((x₀ / g) * D) = (g * (x₀ / g)) * D := by ring
          _ = x₀ * D := by rw [← hx_eq]
          _ = c * B := heq
          _ = (g * (c / g)) * B := by congr 1
          _ = g * ((c / g) * B) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    exact (hcop.dvd_of_dvd_mul_left ⟨B, hred⟩)
  have hscaled : Nat.gcd c D = 1 →
      c ∣ x₀ ∧ w = shortcutItinerary w.length (x₀ / c) ∧
        Nat.iterate collatzShortcut w.length (x₀ / c) = x₀ / c := by
    intro hgcd
    have hc_dvd_x0 : c ∣ x₀ := Nat.Coprime.dvd_of_dvd_mul_right hgcd ⟨B, heq⟩
    have hc_pos : 0 < c := by omega
    have hq_eq : (x₀ / c) * D = B := by
      have h1 : c * ((x₀ / c) * D) = c * B := by
        calc c * ((x₀ / c) * D) = (c * (x₀ / c)) * D := by ring
          _ = x₀ * D := by rw [Nat.mul_div_cancel' hc_dvd_x0]
          _ = c * B := heq
      exact Nat.eq_of_mul_eq_mul_left hc_pos h1
    have h1_cyc :
        w = shortcutItineraryC 1 w.length (x₀ / c) ∧
          Nat.iterate (collatzShortcutC 1) w.length (x₀ / c) = x₀ / c :=
      (shortcut_bohm_sontacchi_iff_cycle_odd_c (by decide : 1 % 2 = 1) w (x₀ / c) hlt).mpr
        ⟨⟨x₀ / c, by linarith⟩, by simpa using hq_eq⟩
    refine ⟨hc_dvd_x0, ?_, ?_⟩
    · simpa [shortcutItineraryC_one] using h1_cyc.1
    · simpa [collatzShortcutC_one] using h1_cyc.2
  exact ⟨hnot3, hprim_dvd, hscaled⟩

/-- `shortcutItineraryC c S` is injective modulo `2^S` for every odd `c`. -/
theorem shortcutItineraryC_injective_on_mod {c : ℕ} (hc_odd : c % 2 = 1) (S : ℕ) {x y : ℕ}
    (hx : x < 2 ^ S) (hy : y < 2 ^ S)
    (heq : shortcutItineraryC c S x = shortcutItineraryC c S y) : x = y := by
  wlog hxy : x ≤ y
  · exact (this hc_odd S hy hx heq.symm (Nat.le_of_not_ge hxy)).symm
  have h1 := collatz_orbit_affine_eq_odd_c hc_odd S x
  have h2 := collatz_orbit_affine_eq_odd_c hc_odd S y
  rw [heq] at h1
  set m := wordOnes (shortcutItineraryC c S y)
  have hdiff : 2 ^ S * (Nat.iterate (collatzShortcutC c) S y -
      Nat.iterate (collatzShortcutC c) S x) = 3 ^ m * (y - x) := by
    have hle : Nat.iterate (collatzShortcutC c) S x ≤ Nat.iterate (collatzShortcutC c) S y := by
      have : 2 ^ S * Nat.iterate (collatzShortcutC c) S x ≤
          2 ^ S * Nat.iterate (collatzShortcutC c) S y := by
        rw [h1, h2]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left (3 ^ m) hxy) _
      exact Nat.le_of_mul_le_mul_left this (pow_pos (by decide : 0 < 2) S)
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, h1, h2]
    omega
  have hdvd : 2 ^ S ∣ 3 ^ m * (y - x) := ⟨_, hdiff.symm⟩
  have hcop : Nat.Coprime (2 ^ S) (3 ^ m) := Nat.Coprime.pow S m (by decide)
  have hdvd_sub : 2 ^ S ∣ y - x := hcop.dvd_of_dvd_mul_left hdvd
  have hsub_zero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub (by omega)
  omega

/-- The `i`-th entry of `shortcutItineraryC c S x` equals `terrasVecC c S x i`. -/
lemma shortcutItineraryC_getElem {c : ℕ} (S x : ℕ) (i : Fin S) :
    (shortcutItineraryC c S x)[i.1]'(by simp) = terrasVecC c S x i := by
  induction S generalizing x with
  | zero => exact Fin.elim0 i
  | succ S ih =>
    cases i using Fin.cases with
    | zero => simp [shortcutItineraryC, terrasVecC]; exact by by_cases h : x % 2 = 1 <;> simp [h]
    | succ j =>
      simp only [Fin.val_succ, shortcutItineraryC, List.getElem_cons_succ, terrasVecC,
        Function.iterate_succ_apply]
      exact ih (collatzShortcutC c x) j

/-- Counting `true` entries of `shortcutItineraryC c S x` matches `terrasVecC c S x`. -/
lemma wordOnes_shortcutItineraryC_eq_filter_true (c S x : ℕ) :
    wordOnes (shortcutItineraryC c S x) =
      (Finset.univ.filter fun i : Fin S => terrasVecC c S x i = true).card := by
  induction S generalizing x with
  | zero => simp [shortcutItineraryC, wordOnes]
  | succ S ih =>
    rw [shortcutItineraryC, wordOnes_cons, ih (collatzShortcutC c x)]
    have hsplit :
        (Finset.univ.filter fun i : Fin (S + 1) => terrasVecC c (S + 1) x i = true) =
          (if x % 2 = 1 then {(0 : Fin (S + 1))} else ∅) ∪
            (Finset.univ.filter fun j : Fin S => terrasVecC c S (collatzShortcutC c x) j = true).map
              ⟨Fin.succ, Fin.succ_injective S⟩ := by
      ext i
      cases i using Fin.cases with
      | zero =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_ne_zero, and_false,
          exists_false, or_false, terrasVecC, Fin.val_zero, Function.iterate_zero, id_eq,
          decide_eq_true_eq]
        split_ifs with h <;> simp [h]
      | succ j =>
        simp only [Finset.mem_union,
          Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right,
          terrasVecC]
        split_ifs <;> simp [Fin.succ_ne_zero]
    have hdisj : Disjoint (if x % 2 = 1 then {(0 : Fin (S + 1))} else ∅)
        ((Finset.univ.filter fun j : Fin S => terrasVecC c S (collatzShortcutC c x) j = true).map
          ⟨Fin.succ, Fin.succ_injective S⟩) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_map] at hi2
      rcases hi2 with ⟨j, _, rfl⟩
      split_ifs at hi1 with h
      · exact Fin.succ_ne_zero j (Finset.mem_singleton.mp hi1)
      · exact False.elim (Finset.notMem_empty _ hi1)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    by_cases hx : x % 2 = 1 <;> simp [hx]

/-- `shortcutItineraryC c S` depends only on `x % 2^S` for every odd `c`. -/
lemma shortcutItineraryC_mod_pow2 {c : ℕ} (hc_odd : c % 2 = 1) (S x : ℕ) :
    shortcutItineraryC c S (x % 2 ^ S) = shortcutItineraryC c S x := by
  have haff := collatz_orbit_affine_eq_odd_c hc_odd S x
  set w := shortcutItineraryC c S x
  have hlen : w.length = S := shortcutItineraryC_length c S x
  have hdvd_x : 2 ^ w.length ∣ 3 ^ wordOnes w * x + c * bohmShortNum w := by
    rw [hlen]; exact ⟨Nat.iterate (collatzShortcutC c) S x, haff.symm⟩
  have hsplit : x = 2 ^ S * (x / 2 ^ S) + x % 2 ^ S := (Nat.div_add_mod x (2 ^ S)).symm
  have hdvd_mod : 2 ^ w.length ∣ 3 ^ wordOnes w * (x % 2 ^ S) + c * bohmShortNum w := by
    have hrew : 3 ^ wordOnes w * x + c * bohmShortNum w =
        2 ^ S * (3 ^ wordOnes w * (x / 2 ^ S)) +
          (3 ^ wordOnes w * (x % 2 ^ S) + c * bohmShortNum w) := by
      calc 3 ^ wordOnes w * x + c * bohmShortNum w
          = 3 ^ wordOnes w * (2 ^ S * (x / 2 ^ S) + x % 2 ^ S) + c * bohmShortNum w := by
            conv_lhs => rw [hsplit]
        _ = 2 ^ S * (3 ^ wordOnes w * (x / 2 ^ S)) +
              (3 ^ wordOnes w * (x % 2 ^ S) + c * bohmShortNum w) := by ring
    rw [hrew, hlen] at hdvd_x
    rw [hlen]
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hdvd_x
  have hrec := word_eq_shortcutItineraryC_of_dvd hc_odd w (x % 2 ^ S) hdvd_mod
  rw [hlen] at hrec
  exact hrec.symm

/-- `terrasVecC c S x` depends only on `x % 2^S` for every odd `c`. -/
lemma terrasVecC_mod_pow2 {c : ℕ} (hc_odd : c % 2 = 1) (S x : ℕ) :
    terrasVecC c S (x % 2 ^ S) = terrasVecC c S x := by
  funext i
  rw [← shortcutItineraryC_getElem S (x % 2 ^ S) i, ← shortcutItineraryC_getElem S x i]
  simp [shortcutItineraryC_mod_pow2 hc_odd S x]

/-- **Principal Lemma 3 (`terras_parity_vector_bijection_mod_pow2_odd_c`):**
For every odd `c ≥ 1` and horizon `S`, `terrasVecC c S` is a bijection `Fin (2^S) ≃ (Fin S → Bool)`. -/
theorem terras_parity_vector_bijection_mod_pow2_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (S : ℕ) :
    ((Finset.range (2 ^ S)).image (terrasVecC c S)).card = 2 ^ S ∧
      Function.Bijective (fun x : Fin (2 ^ S) => terrasVecC c S x.1) := by
  have hinj_on : Set.InjOn (terrasVecC c S) (Finset.range (2 ^ S) : Set ℕ) := by
    intro x hx y hy hxy
    have hxl : x < 2 ^ S := Finset.mem_range.mp hx
    have hyl : y < 2 ^ S := Finset.mem_range.mp hy
    have hlist : shortcutItineraryC c S x = shortcutItineraryC c S y := by
      refine List.ext_getElem (by simp) fun i hi1 _hi2 => ?_
      have hi : i < S := by simpa using hi1
      rw [shortcutItineraryC_getElem S x ⟨i, hi⟩, shortcutItineraryC_getElem S y ⟨i, hi⟩, hxy]
    exact shortcutItineraryC_injective_on_mod hc_odd S hxl hyl hlist
  have hcard : ((Finset.range (2 ^ S)).image (terrasVecC c S)).card = 2 ^ S := by
    rw [Finset.card_image_of_injOn hinj_on, Finset.card_range]
  refine ⟨hcard, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_fin]⟩
  intro x y hxy
  exact Fin.ext (hinj_on (Finset.mem_range.mpr x.2) (Finset.mem_range.mpr y.2) hxy)

/-! ## 3. Odd-`c` Suffix-Excess Cap, Endpoint Lock, & Strict-Valley Non-Coalescence -/

/-- Exact `c`-scaled suffix-excess upper bound on `c * bohmShortNum w`. -/
theorem suffix_excess_bohm_numerator_upper_bound_odd_c (c : ℕ) (w : List Bool) (Δ : ℝ)
    (hΔ : ∀ j < w.length,
      (wordOnes (w.drop (j + 1)) : ℝ) -
        (Real.log 2 / Real.log 3) * ((w.length - 1 - j : ℕ) : ℝ) ≤ Δ) :
    ((c * bohmShortNum w : ℕ) : ℝ) ≤
      (c : ℝ) * (wordOnes w : ℝ) * (2 : ℝ) ^ ((w.length : ℝ) + (Real.log 3 / Real.log 2) * Δ) := by
  have hb := suffix_excess_bohm_numerator_upper_bound w Δ hΔ
  push_cast
  calc (c : ℝ) * (bohmShortNum w : ℝ)
      ≤ (c : ℝ) * ((wordOnes w : ℝ) * (2 : ℝ) ^ ((w.length : ℝ) + (Real.log 3 / Real.log 2) * Δ)) :=
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg c)
    _ = (c : ℝ) * (wordOnes w : ℝ) * (2 : ℝ) ^ ((w.length : ℝ) + (Real.log 3 / Real.log 2) * Δ) := by
        ring

/-- Odd-`c` strict-valley endpoint lock: `2^S * x_S ≤ 3^A * (2^(K+1) + 2 * c * A)`. -/
theorem strict_valley_endpoint_lock_odd_c (c : ℕ) (w : List Bool) (hw : IsStrictValleyWord w)
    (S A K x₀ x_S : ℕ) (_hlen : w.length = S) (hones : wordOnes w = A)
    (hx₀ : x₀ < 2 ^ (K + 1)) (horb : 2 ^ S * x_S = 3 ^ A * x₀ + c * bohmShortNum w) :
    2 ^ S * x_S ≤ 3 ^ A * (2 ^ (K + 1) + 2 * c * A) ∧
      (1 ≤ S →
        x_S ≤ ⌈((3 : ℝ) ^ A / (2 : ℝ) ^ S) * ((2 : ℝ) ^ (K + 1) + 2 * (c : ℝ) * (A : ℝ))⌉₊) := by
  have hdrift := strict_valley_two_mul_bohmShortNum_le w hw
  rw [hones] at hdrift
  have h2_bound : 2 * (2 ^ S * x_S) ≤ 2 * (3 ^ A * (2 ^ (K + 1) + c * A)) := by
    calc 2 * (2 ^ S * x_S) = 2 * 3 ^ A * x₀ + c * (2 * bohmShortNum w) := by rw [horb]; ring
      _ ≤ 2 * 3 ^ A * 2 ^ (K + 1) + c * (A * 3 ^ A) := by gcongr
      _ ≤ 2 * 3 ^ A * 2 ^ (K + 1) + 2 * c * (A * 3 ^ A) := by
          have : c * (A * 3 ^ A) ≤ (2 * c) * (A * 3 ^ A) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      _ = 2 * (3 ^ A * (2 ^ (K + 1) + c * A)) := by ring
  have hnat : 2 ^ S * x_S ≤ 3 ^ A * (2 ^ (K + 1) + 2 * c * A) := by
    have : 2 ^ S * x_S ≤ 3 ^ A * (2 ^ (K + 1) + c * A) := by omega
    have hle : 2 ^ (K + 1) + c * A ≤ 2 ^ (K + 1) + 2 * c * A := by
      have hcA : c * A ≤ (2 * c) * A := Nat.mul_le_mul_right A (by omega)
      omega
    exact this.trans (Nat.mul_le_mul_left (3 ^ A) hle)
  refine ⟨hnat, fun _hS => ?_⟩
  have hreal : (x_S : ℝ) ≤
      ((3 : ℝ) ^ A / (2 : ℝ) ^ S) * ((2 : ℝ) ^ (K + 1) + 2 * (c : ℝ) * (A : ℝ)) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
    have hcast : ((2 ^ S * x_S : ℕ) : ℝ) ≤ ((3 ^ A * (2 ^ (K + 1) + 2 * c * A) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  exact_mod_cast hreal.trans (Nat.le_ceil _)

/-- Odd-`c` shared-prefix divisibility: a shared `p₁`-step prefix forces `2^p₁ ∣ (x'₀ - x₀)`. -/
theorem shared_prefix_two_pow_dvd_seed_diff_odd_c
    (c : ℕ) (w w' : List Bool) (p₁ S A x₀ x'₀ x_S x'_S : ℕ)
    (hlen : w.length = S) (_hlen' : w'.length = S)
    (hones : wordOnes w = A) (hones' : wordOnes w' = A)
    (hp : p₁ ≤ S) (htake : w.take p₁ = w'.take p₁)
    (horb : 2 ^ S * x_S = 3 ^ A * x₀ + c * bohmShortNum w)
    (horb' : 2 ^ S * x'_S = 3 ^ A * x'₀ + c * bohmShortNum w') :
    ((2 : ℤ) ^ p₁) ∣ ((x'₀ : ℤ) - (x₀ : ℤ)) := by
  have hw_eq : w = w.take p₁ ++ w.drop p₁ := (List.take_append_drop p₁ w).symm
  have hw'_eq : w' = w'.take p₁ ++ w'.drop p₁ := (List.take_append_drop p₁ w').symm
  set pref := w.take p₁
  have hplen : pref.length = p₁ := List.length_take_of_le (by omega)
  have hdrop1 : (2 : ℤ) ^ p₁ ∣ ((c : ℤ) * ((bohmShortNum w' : ℤ) - (bohmShortNum w : ℤ))) := by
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
    have hcZ : (c : ℤ) * ((bohmShortNum w' : ℤ) - (bohmShortNum w : ℤ)) =
        (2 : ℤ) ^ p₁ * ((c : ℤ) *
          ((bohmShortNum (w'.drop p₁) : ℤ) - (bohmShortNum (w.drop p₁) : ℤ))) := by
      have h1 : (bohmShortNum w : ℤ) =
          (3 : ℤ) ^ wordOnes (w.drop p₁) * bohmShortNum pref +
            (2 : ℤ) ^ p₁ * bohmShortNum (w.drop p₁) := by exact_mod_cast hc
      have h2 : (bohmShortNum w' : ℤ) =
          (3 : ℤ) ^ wordOnes (w'.drop p₁) * bohmShortNum pref +
            (2 : ℤ) ^ p₁ * bohmShortNum (w'.drop p₁) := by exact_mod_cast hc'
      rw [h1, h2, hdw]; ring
    exact ⟨_, hcZ⟩
  have horbZ : (3 : ℤ) ^ A * ((x'₀ : ℤ) - (x₀ : ℤ)) =
      (2 : ℤ) ^ S * ((x'_S : ℤ) - (x_S : ℤ)) -
        (c : ℤ) * ((bohmShortNum w' : ℤ) - (bohmShortNum w : ℤ)) := by
    have h1 : (2 : ℤ) ^ S * x_S = (3 : ℤ) ^ A * x₀ + (c : ℤ) * bohmShortNum w := by
      exact_mod_cast horb
    have h2 : (2 : ℤ) ^ S * x'_S = (3 : ℤ) ^ A * x'₀ + (c : ℤ) * bohmShortNum w' := by
      exact_mod_cast horb'
    linarith
  have hdvd_2S : (2 : ℤ) ^ p₁ ∣ (2 : ℤ) ^ S * ((x'_S : ℤ) - (x_S : ℤ)) := by
    have hpow : (2 : ℤ) ^ S = (2 : ℤ) ^ p₁ * (2 : ℤ) ^ (S - p₁) := by
      rw [← pow_add, Nat.add_sub_cancel' hp]
    rw [hpow, mul_assoc]
    exact dvd_mul_right _ _
  have hcop : IsCoprime ((2 : ℤ) ^ p₁) ((3 : ℤ) ^ A) := IsCoprime.pow ⟨-1, 1, by ring⟩
  exact hcop.dvd_of_dvd_mul_left (horbZ ▸ dvd_sub hdvd_2S hdrop1)

/-- **Principal Lemma 4 (`strict_valley_shell_prefix_uniqueness_odd_c`):**
On `[2^K, 2^(K+1))`, any two odd-`c` (`c ≥ 1`) `S`-step, `A`-odd-step trajectories sharing a
`p₁ ≥ K` prefix must have the exact same seed `x₀ = x'₀` and (if `x_S = x'_S`) exact same word. -/
theorem strict_valley_shell_prefix_uniqueness_odd_c
    (c : ℕ) (hc_pos : 1 ≤ c) (w w' : List Bool) (K p₁ S A x₀ x'₀ x_S x'_S : ℕ)
    (hlen : w.length = S) (hlen' : w'.length = S)
    (hones : wordOnes w = A) (hones' : wordOnes w' = A)
    (hx₀ : 2 ^ K ≤ x₀ ∧ x₀ < 2 ^ (K + 1)) (hx'₀ : 2 ^ K ≤ x'₀ ∧ x'₀ < 2 ^ (K + 1))
    (hpK : K ≤ p₁) (hpS : p₁ ≤ S) (htake : w.take p₁ = w'.take p₁)
    (horb : 2 ^ S * x_S = 3 ^ A * x₀ + c * bohmShortNum w)
    (horb' : 2 ^ S * x'_S = 3 ^ A * x'₀ + c * bohmShortNum w') :
    x₀ = x'₀ ∧ (x_S = x'_S → w = w') := by
  have hdvd := shared_prefix_two_pow_dvd_seed_diff_odd_c c w w' p₁ S A x₀ x'₀ x_S x'_S
    hlen hlen' hones hones' hpS htake horb horb'
  have h2K_dvd : (2 : ℤ) ^ K ∣ ((x'₀ : ℤ) - (x₀ : ℤ)) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hpK) hdvd
  have hx_eq : x₀ = x'₀ := by
    rcases h2K_dvd with ⟨q, hq⟩
    have hK_lt : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    have hbound : |((x'₀ : ℤ) - (x₀ : ℤ))| < (2 : ℤ) ^ K := by
      rw [abs_lt]
      have h1 : (2 : ℤ) ^ K ≤ x₀ := by exact_mod_cast hx₀.1
      have h2 : (x₀ : ℤ) < 2 * (2 : ℤ) ^ K := by exact_mod_cast (hK_lt ▸ hx₀.2)
      have h3 : (2 : ℤ) ^ K ≤ x'₀ := by exact_mod_cast hx'₀.1
      have h4 : (x'₀ : ℤ) < 2 * (2 : ℤ) ^ K := by exact_mod_cast (hK_lt ▸ hx'₀.2)
      constructor <;> linarith
    have hq0 : q = 0 := by
      by_contra hne
      have habs : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
      have hge : (2 : ℤ) ^ K ≤ |(2 : ℤ) ^ K * q| := by
        rw [abs_mul, abs_of_pos (by positivity)]
        nlinarith [show (0 : ℤ) < (2 : ℤ) ^ K by positivity]
      rw [← hq] at hge
      linarith
    rw [hq0, mul_zero] at hq
    omega
  refine ⟨hx_eq, fun hxs => ?_⟩
  have hbohm_eq : bohmShortNum w = bohmShortNum w' := by
    rw [hx_eq, hxs] at horb
    have hmul : c * bohmShortNum w = c * bohmShortNum w' := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < c) hmul
  exact bohmShortNum_inj_of_length_ones (hlen.trans hlen'.symm) (hones.trans hones'.symm) hbohm_eq

/-- **Principal Lemma 5 (`strict_valley_localised_non_coalescence_odd_c`):**
Two distinct `S`-step, `A`-odd-step trajectories for odd `c ≥ 1` agreeing on `pref` (len `p₁`)
and `suff` while differing on window `mid ≠ mid'` (len `W`) cannot coalesce (`x_S = x'_S`)
whenever `3^A * |x'₀ - x₀| < c * 2^p₁`. -/
theorem strict_valley_localised_non_coalescence_odd_c
    (c : ℕ) (_hc_pos : 1 ≤ c) (pref mid mid' suff : List Bool) (p₁ W S A x₀ x'₀ x_S x'_S : ℕ)
    (hp : pref.length = p₁) (hm1 : mid.length = W) (hm2 : mid'.length = W)
    (_hlen : (pref ++ mid ++ suff).length = S)
    (hones : wordOnes (pref ++ mid ++ suff) = A)
    (hones' : wordOnes (pref ++ mid' ++ suff) = A)
    (hne : pref ++ mid ++ suff ≠ pref ++ mid' ++ suff)
    (horb : 2 ^ S * x_S = 3 ^ A * x₀ + c * bohmShortNum (pref ++ mid ++ suff))
    (horb' : 2 ^ S * x'_S = 3 ^ A * x'₀ + c * bohmShortNum (pref ++ mid' ++ suff))
    (hsmall : (3 : ℤ) ^ A * |((x'₀ : ℤ) - (x₀ : ℤ))| < (c : ℤ) * (2 : ℤ) ^ p₁) :
    x_S ≠ x'_S := by
  intro heq_end
  have hfac := localised_window_bohmShortNum_diff_factorisation pref mid mid' suff p₁ W
    hp hm1 hm2 (hones.trans hones'.symm) hne
  rcases hfac with ⟨hdiff_eq, hU_ne, _, _⟩
  have hzero : (3 : ℤ) ^ A * ((x'₀ : ℤ) - (x₀ : ℤ)) +
      (c : ℤ) * ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
        (bohmShortNum (pref ++ mid ++ suff) : ℤ)) = 0 := by
    have h1 : (2 : ℤ) ^ S * x_S = (3 : ℤ) ^ A * x₀ + (c : ℤ) * bohmShortNum (pref ++ mid ++ suff) := by
      exact_mod_cast horb
    have h2 : (2 : ℤ) ^ S * x'_S = (3 : ℤ) ^ A * x'₀ + (c : ℤ) * bohmShortNum (pref ++ mid' ++ suff) := by
      exact_mod_cast horb'
    rw [heq_end] at h1
    linarith
  rw [hdiff_eq] at hzero
  have hpos_U : (1 : ℤ) ≤ |(bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)| := Int.one_le_abs hU_ne
  have hpos_3s : (1 : ℤ) ≤ (3 : ℤ) ^ wordOnes suff := by
    exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < 3)
  have hlhs_ge : (c : ℤ) * (2 : ℤ) ^ p₁ ≤
      |(c : ℤ) * ((2 : ℤ) ^ p₁ * (3 : ℤ) ^ wordOnes suff *
        ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)))| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ c),
      abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ p₁),
      abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ wordOnes suff)]
    have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ wordOnes suff *
        |(bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)| := by nlinarith
    have h2 : (0 : ℤ) ≤ (c : ℤ) * (2 : ℤ) ^ p₁ := by positivity
    nlinarith
  have hrhs_lt : |(3 : ℤ) ^ A * ((x'₀ : ℤ) - (x₀ : ℤ))| < (c : ℤ) * (2 : ℤ) ^ p₁ := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ A)]
    exact hsmall
  have heq_abs : |(c : ℤ) * ((2 : ℤ) ^ p₁ * (3 : ℤ) ^ wordOnes suff *
      ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)))| =
      |(3 : ℤ) ^ A * ((x'₀ : ℤ) - (x₀ : ℤ))| := by
    have : (c : ℤ) * ((2 : ℤ) ^ p₁ * (3 : ℤ) ^ wordOnes suff *
        ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ))) =
        -((3 : ℤ) ^ A * ((x'₀ : ℤ) - (x₀ : ℤ))) := by linarith
    rw [this, abs_neg]
  linarith

end PostTaoBridge.OddCBohmValleyDriftBase

/- APAF Bioinformatics | OddCBohmValleyDriftBase.lean | Approved | 2026-12-26 -/
