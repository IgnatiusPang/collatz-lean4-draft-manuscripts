/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCBohmValleyDriftBase
import PostTaoBridge.OddCValleySparsityAndCycleCollapseCore
import PostTaoBridge.ConditionalCycleFiniteness

/-!
# Odd-`c` Short-Interval Branch-Return Sieve, `abc` Radical Collapse, & `κ`-Compression (`#259`)

Unconditional (`0` extra axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of the
non-overlapping core of `ShortIntervalBranchReturnSieve.lean` together with the valley-harmonic
minimum cap and conditional `κ = 1 + ε` sub-quadratic cycle exclusion from
`KappaOnePlusEpsCycleCompression.lean`, reusing `OddCBohmValleyDriftBase.lean` and
`OddCValleySparsityAndCycleCollapseCore.lean` with zero duplicated helpers:

1. **Global cycle `abc` radical collapse (`global_cycle_abc_collapses_to_denom_radical_odd_c`):**
   Along any contracting odd-`c` (`3 ∤ c`) cycle `3^m * x₀ + c * B = 2^S * x₀`, cancelling `x₀`
   gives `3^m + (2^S - 3^m) = 2^S`, `gcd (3^m) (2^S - 3^m) = 1`, `3 ∤ x₀` (for `m ≥ 1`),
   `(c / gcd c x₀) ∣ (2^S - 3^m)`, and
   `primeRadical ((2^S - 3^m) * 3^m * 2^S) ≤ 6 * primeRadical (2^S - 3^m)`.
2. **Short-interval parity-word injectivity (`short_interval_seed_to_parity_word_injective_odd_c`):**
   For every odd `c` and `X ≤ 2^S`, `shortcutItineraryC c S` is injective on `[1, X]` and preserves
   the cardinality of every sub-interval `[L₀, X]` (`1 ≤ L₀`).
3. **Dyadic prefix-branch affine progression (`prefix_branch_dyadic_affine_progression_odd_c`):**
   For every odd `c` and depth `H`, every arithmetic progression `r + 2^H * u` shares the exact
   prefix word `shortcutItineraryC c H r` and evaluates under `(collatzShortcutC c)^[H]` to
   `(collatzShortcutC c)^[H] r + 3^(wordOnes (shortcutItineraryC c H r)) * u`, showing exact
   `c`-independence of both period `2^H` and slope `3^(m_H(r))`.
4. **Affine preimage non-intersection iff & sharp `c`-scaled prime-power obstructions
   (`short_interval_affine_preimage_nonintersection_iff_no_cycle_odd_c`):**
   Characterises cycle absence on `[L₀, X]` by empty return preimages on every prefix branch
   `r < 2^H`, and proves both the `c`-scaled prime-power obstruction
   `M ∣ (2^S - 3^m) → ¬ M ∣ c * B → no return` and the reduced primitive obstruction
   `d ∣ (2^S - 3^m) / gcd c (2^S - 3^m) → ¬ d ∣ B → no return`.
5. **Odd-`c` valley-harmonic minimum cap & `κ = 1 + ε` sub-quadratic exclusion
   (`odd_c_valley_harmonic_xmin_cap`, `odd_c_kappa_one_plus_eps_compression_and_exclusion`):**
   Lifts the parametric valley-harmonic bound `x_min ≤ 2 * c * C_κ * V_cnt * P^κ` and shows that
   under `HasTwoLogMeasure (1 + ε) C_ε`, any asymptotic minimum floor `a * S^β ≤ x₀` with
   `β > 2 + ε` excludes all sufficiently large odd-`c` cycles.
6. **General odd-`c` Lock-A synthesis
   (`odd_c_lock_a_branch_equidistribution_implies_finitely_many_cycles`):**
   Under `HasTwoLogMeasure κ C_κ`, unbounded GPF of `2^S - 3^m`, and short-interval branch
   cancellation above any cutoff `X₀ ≥ 1`, all contracting odd-`c` cycles with `x₀ ≥ X₀` are
   bounded in both seed and period.
7. **Certified `3x + 5` trap-cycle compatibility & sharp obstruction witness
   (`odd_c_short_interval_five_trap_and_obstruction_cert`):**
   Verifies all three disjoint `3x + 5` trap cycles `{1, 19, 23}` satisfy the `abc` radical
   collapse and hit their exact `H = 2` affine-branch returns (`(2^S - 3^m) / gcd 5 (2^S - 3^m) = 1`),
   alongside a sharp non-returning witness at `(c = 5, S = 5, H = 2, r = 1, u = 0, d = 23)`.
-/

namespace PostTaoBridge.OddCShortIntervalBranchReturnCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCBohmValleyDriftBase
open PostTaoBridge.OddCValleySparsityAndCycleCollapseCore

/-! ## 1. Odd-`c` Global Cycle `abc` Radical Collapse -/

/-- Along any odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) cycle with `3^m < 2^S` and `1 ≤ x₀`, the common
factor `x₀` cancels identically, collapsing `3^m * x₀ + c * B = 2^S * x₀` to the coprime triple
`3^m + (2^S - 3^m) = 2^S` while preserving `3 ∤ x₀` (for `1 ≤ m`), the primitive divisor law
`(c / gcd c x₀) ∣ (2^S - 3^m)`, and the radical bound
`primeRadical ((2^S - 3^m) * 3^m * 2^S) ≤ 6 * primeRadical (2^S - 3^m)`. -/
theorem global_cycle_abc_collapses_to_denom_radical_odd_c {c : ℕ}
    (hc_odd : c % 2 = 1) (hc_three : c % 3 ≠ 0) (S x₀ : ℕ)
    (hx₀ : 1 ≤ x₀)
    (hlt : 3 ^ wordOnes (shortcutItineraryC c S x₀) < 2 ^ S)
    (hper : Nat.iterate (collatzShortcutC c) S x₀ = x₀) :
    let w := shortcutItineraryC c S x₀
    let m := wordOnes w
    Nat.gcd (3 ^ m * x₀) ((2 ^ S - 3 ^ m) * x₀) = x₀ ∧
      c * bohmShortNum w = (2 ^ S - 3 ^ m) * x₀ ∧
      3 ^ m + (2 ^ S - 3 ^ m) = 2 ^ S ∧
      Nat.Coprime (3 ^ m) (2 ^ S - 3 ^ m) ∧
      (1 ≤ m → x₀ % 3 ≠ 0) ∧
      (c / Nat.gcd c x₀) ∣ (2 ^ S - 3 ^ m) ∧
      primeRadical ((2 ^ S - 3 ^ m) * 3 ^ m * 2 ^ S) ≤ 6 * primeRadical (2 ^ S - 3 ^ m) := by
  have _ := hx₀
  intro w m
  have hlen : w.length = S := shortcutItineraryC_length c S x₀
  have hlt_w : 3 ^ wordOnes w < 2 ^ w.length := by rwa [hlen]
  have hcyc_pair : w = shortcutItineraryC c w.length x₀ ∧
      Nat.iterate (collatzShortcutC c) w.length x₀ = x₀ :=
    ⟨by simp [w, hlen], by rwa [hlen]⟩
  have haff := collatz_orbit_affine_eq_odd_c hc_odd S x₀
  rw [hper] at haff
  have hsum : 3 ^ m + (2 ^ S - 3 ^ m) = 2 ^ S := Nat.add_sub_cancel' hlt.le
  have hcop : Nat.Coprime (3 ^ m) (2 ^ S - 3 ^ m) := by
    have hc32 : Nat.Coprime (3 ^ m) (2 ^ S) := Nat.Coprime.pow m S (by decide)
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    have hd : Nat.gcd (3 ^ m) (2 ^ S - 3 ^ m) ∣ 2 ^ S := by
      calc Nat.gcd (3 ^ m) (2 ^ S - 3 ^ m)
          ∣ 3 ^ m + (2 ^ S - 3 ^ m) := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        _ = 2 ^ S := hsum
    have hg : Nat.gcd (3 ^ m) (2 ^ S - 3 ^ m) ∣ Nat.gcd (3 ^ m) (2 ^ S) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd
    rw [hc32.gcd_eq_one] at hg
    exact Nat.eq_one_of_dvd_one hg
  have hgcd : Nat.gcd (3 ^ m * x₀) ((2 ^ S - 3 ^ m) * x₀) = x₀ := by
    rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  have hC : c * bohmShortNum w = (2 ^ S - 3 ^ m) * x₀ := by
    have hmul : (2 ^ S - 3 ^ m) * x₀ = 2 ^ S * x₀ - 3 ^ m * x₀ := Nat.sub_mul _ _ _
    have haff' : 2 ^ S * x₀ = 3 ^ m * x₀ + c * bohmShortNum w := haff
    omega
  have hprim := odd_c_cycle_coprime_three_and_primitive_dvd hc_odd hc_three w x₀ hlt_w hcyc_pair
  have hnot3 : 1 ≤ m → x₀ % 3 ≠ 0 := hprim.1
  have hcdvd : (c / Nat.gcd c x₀) ∣ (2 ^ S - 3 ^ m) := by
    simpa [hlen, m] using hprim.2.1
  have hD_pos : 1 ≤ 2 ^ S - 3 ^ m := Nat.sub_pos_of_lt hlt
  have h3_pos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
  have h2_pos : 1 ≤ 2 ^ S := Nat.one_le_pow _ _ (by decide)
  have hrad : primeRadical ((2 ^ S - 3 ^ m) * 3 ^ m * 2 ^ S) ≤ 6 * primeRadical (2 ^ S - 3 ^ m) := by
    have h1 := primeRadical_mul_le ((2 ^ S - 3 ^ m) * 3 ^ m) (2 ^ S)
      (Nat.mul_pos hD_pos h3_pos) h2_pos
    have h2 := primeRadical_mul_le (2 ^ S - 3 ^ m) (3 ^ m) hD_pos h3_pos
    have h3 := primeRadical_prime_pow 3 m Nat.prime_three
    have h4 := primeRadical_prime_pow 2 S Nat.prime_two
    nlinarith
  exact ⟨hgcd, hC, hsum, hcop, hnot3, hcdvd, hrad⟩

/-! ## 2. Short-Interval Parity-Word Injectivity & Dyadic Affine Branch Progressions -/

/-- For every odd `c` and `X ≤ 2^S`, `shortcutItineraryC c S` is injective on `[1, X]`, so every
non-empty sub-interval `[L₀, X]` (`1 ≤ L₀`) maps bijectively onto its itinerary image of exact
cardinality `(Finset.Icc L₀ X).card`. -/
theorem short_interval_seed_to_parity_word_injective_odd_c {c : ℕ} (hc_odd : c % 2 = 1)
    (S L₀ X : ℕ) (hL : 1 ≤ L₀) (hX : X ≤ 2 ^ S) :
    Set.InjOn (shortcutItineraryC c S) (Set.Icc 1 X) ∧
      ((Finset.Icc L₀ X).image (shortcutItineraryC c S)).card = (Finset.Icc L₀ X).card := by
  have hinj : Set.InjOn (shortcutItineraryC c S) (Set.Icc 1 X) := by
    intro x hx y hy heq
    rw [Set.mem_Icc] at hx hy
    have heq_mod : shortcutItineraryC c S (x % 2 ^ S) = shortcutItineraryC c S (y % 2 ^ S) := by
      rw [shortcutItineraryC_mod_pow2 hc_odd, shortcutItineraryC_mod_pow2 hc_odd, heq]
    have h2pos : 0 < 2 ^ S := by positivity
    have hmod := shortcutItineraryC_injective_on_mod hc_odd S
      (Nat.mod_lt x h2pos) (Nat.mod_lt y h2pos) heq_mod
    by_cases hx_eq : x = 2 ^ S
    · by_cases hy_eq : y = 2 ^ S
      · omega
      · have hmx : x % 2 ^ S = 0 := by rw [hx_eq, Nat.mod_self]
        have hmy : y % 2 ^ S = y := Nat.mod_eq_of_lt (by omega)
        omega
    · have hmx : x % 2 ^ S = x := Nat.mod_eq_of_lt (by omega)
      by_cases hy_eq : y = 2 ^ S
      · have hmy : y % 2 ^ S = 0 := by rw [hy_eq, Nat.mod_self]
        omega
      · have hmy : y % 2 ^ S = y := Nat.mod_eq_of_lt (by omega)
        omega
  refine ⟨hinj, Finset.card_image_of_injOn ?_⟩
  intro x hx y hy heq
  rw [Finset.coe_Icc, Set.mem_Icc] at hx hy
  exact hinj ⟨by omega, hx.2⟩ ⟨by omega, hy.2⟩ heq

/-- Along any prefix depth `H` and odd `c`, every arithmetic progression `r + 2^H * u` shares the
exact `H`-step parity word `shortcutItineraryC c H r` and evaluates under `(collatzShortcutC c)^[H]`
to `(collatzShortcutC c)^[H] r + 3^(wordOnes (shortcutItineraryC c H r)) * u`. -/
theorem prefix_branch_dyadic_affine_progression_odd_c {c : ℕ} (hc_odd : c % 2 = 1)
    (H r u : ℕ) :
    shortcutItineraryC c H (r + 2 ^ H * u) = shortcutItineraryC c H r ∧
      Nat.iterate (collatzShortcutC c) H (r + 2 ^ H * u) =
        Nat.iterate (collatzShortcutC c) H r +
          3 ^ wordOnes (shortcutItineraryC c H r) * u := by
  induction H generalizing r u with
  | zero => simp [shortcutItineraryC, wordOnes]
  | succ H ih =>
    have hmod : (r + 2 ^ (H + 1) * u) % 2 = r % 2 := by
      rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
    rw [shortcutItineraryC, shortcutItineraryC, Function.iterate_succ_apply,
      Function.iterate_succ_apply, wordOnes_cons]
    by_cases hodd : r % 2 = 1
    · have hdec1 : decide ((r + 2 ^ (H + 1) * u) % 2 = 1) = true := by
        rw [hmod]; exact decide_eq_true hodd
      have hdec2 : decide (r % 2 = 1) = true := decide_eq_true hodd
      have hstep : collatzShortcutC c (r + 2 ^ (H + 1) * u) =
          collatzShortcutC c r + 2 ^ H * (3 * u) := by
        have h1 := collatzShortcutC_two_mul_eq_of_odd hc_odd (r + 2 ^ (H + 1) * u)
        have h2 := collatzShortcutC_two_mul_eq_of_odd hc_odd r
        have hmod1 : (r + 2 ^ (H + 1) * u) % 2 = 1 := by rw [hmod, hodd]
        simp [hmod1, hodd] at h1 h2
        have hpow : 2 ^ (H + 1) * u = 2 * (2 ^ H * u) := by rw [pow_succ', mul_assoc]
        have hmul3 : 2 ^ H * (3 * u) = 3 * (2 ^ H * u) := by ring
        omega
      rw [hdec1, hdec2, hstep]
      have ⟨hw, hit⟩ := ih (collatzShortcutC c r) (3 * u)
      refine ⟨by rw [hw], ?_⟩
      rw [hit]
      simp only [↓reduceIte]
      ring
    · have heven : r % 2 = 0 := by omega
      have hdec1 : decide ((r + 2 ^ (H + 1) * u) % 2 = 1) = false := by
        rw [hmod]; exact decide_eq_false hodd
      have hdec2 : decide (r % 2 = 1) = false := decide_eq_false hodd
      have hstep : collatzShortcutC c (r + 2 ^ (H + 1) * u) =
          collatzShortcutC c r + 2 ^ H * u := by
        have h1 := collatzShortcutC_two_mul_eq_of_odd hc_odd (r + 2 ^ (H + 1) * u)
        have h2 := collatzShortcutC_two_mul_eq_of_odd hc_odd r
        have hmod0 : (r + 2 ^ (H + 1) * u) % 2 = 0 := by rw [hmod, heven]
        simp [hmod0, heven] at h1 h2
        have hpow : 2 ^ (H + 1) * u = 2 * (2 ^ H * u) := by rw [pow_succ', mul_assoc]
        omega
      rw [hdec1, hdec2, hstep]
      have ⟨hw, hit⟩ := ih (collatzShortcutC c r) u
      refine ⟨by rw [hw], ?_⟩
      rw [hit]
      simp

/-! ## 3. Affine Preimage Non-Intersection Iff & Sharp `c`-Scaled Prime-Power Obstructions -/

/-- Exact odd-`c` branch-return equivalence and sharp prime-power divisibility obstructions:
(a) Contracting `S`-step odd-`c` cycles on `[L₀, X]` are absent iff for every `r < 2^H`, the affine
    progression `(collatzShortcutC c)^[H] r + 3^(m_H(r)) * u` misses every `(S - H)`-step return
    preimage of `r + 2^H * u ∈ [L₀, X]`.
(b) Any prime-power divisor `M = ∏ q ∈ P, q^(e q) ∣ (2^S - 3^m)` failing to divide
    `c * bohmShortNum (shortcutItineraryC c S (r + 2^H * u))` rules out return on branch `(r, u)`.
(c) Equivalently, any `d ∣ (2^S - 3^m) / Nat.gcd c (2^S - 3^m)` failing to divide
    `bohmShortNum (shortcutItineraryC c S (r + 2^H * u))` rules out return on branch `(r, u)`. -/
theorem short_interval_affine_preimage_nonintersection_iff_no_cycle_odd_c {c : ℕ}
    (hc_odd : c % 2 = 1) (S H L₀ X : ℕ) (hHS : H ≤ S) :
    ((∀ x₀ ∈ Finset.Icc L₀ X,
        ¬ (Nat.iterate (collatzShortcutC c) S x₀ = x₀ ∧
            3 ^ wordOnes (shortcutItineraryC c S x₀) < 2 ^ S)) ↔
      (∀ r < 2 ^ H,
        ((fun u => Nat.iterate (collatzShortcutC c) H r +
              3 ^ wordOnes (shortcutItineraryC c H r) * u) ''
            {u : ℕ | r + 2 ^ H * u ∈ Finset.Icc L₀ X ∧
              Nat.iterate (collatzShortcutC c) (S - H)
                (Nat.iterate (collatzShortcutC c) H r +
                  3 ^ wordOnes (shortcutItineraryC c H r) * u) =
                r + 2 ^ H * u ∧
              3 ^ wordOnes (shortcutItineraryC c S (r + 2 ^ H * u)) < 2 ^ S}) = ∅)) ∧
    (∀ (P : Finset ℕ) (e : ℕ → ℕ) (r u m : ℕ),
      (∏ q ∈ P, q ^ e q) ∣ (2 ^ S - 3 ^ m) →
      m = wordOnes (shortcutItineraryC c S (r + 2 ^ H * u)) →
      3 ^ m < 2 ^ S →
      ¬ ((∏ q ∈ P, q ^ e q) ∣ c * bohmShortNum (shortcutItineraryC c S (r + 2 ^ H * u))) →
      Nat.iterate (collatzShortcutC c) (S - H)
        (Nat.iterate (collatzShortcutC c) H r + 3 ^ wordOnes (shortcutItineraryC c H r) * u) ≠
        r + 2 ^ H * u) ∧
    (∀ (d r u m : ℕ),
      d ∣ (2 ^ S - 3 ^ m) / Nat.gcd c (2 ^ S - 3 ^ m) →
      m = wordOnes (shortcutItineraryC c S (r + 2 ^ H * u)) →
      3 ^ m < 2 ^ S →
      ¬ (d ∣ bohmShortNum (shortcutItineraryC c S (r + 2 ^ H * u))) →
      Nat.iterate (collatzShortcutC c) (S - H)
        (Nat.iterate (collatzShortcutC c) H r + 3 ^ wordOnes (shortcutItineraryC c H r) * u) ≠
        r + 2 ^ H * u) := by
  have hsplit : ∀ y : ℕ, Nat.iterate (collatzShortcutC c) S y =
      Nat.iterate (collatzShortcutC c) (S - H) (Nat.iterate (collatzShortcutC c) H y) := by
    intro y
    rw [← Function.iterate_add_apply, show (S - H) + H = S by omega]
  have hdvd_of_ret : ∀ r u m,
      m = wordOnes (shortcutItineraryC c S (r + 2 ^ H * u)) →
      3 ^ m < 2 ^ S →
      Nat.iterate (collatzShortcutC c) (S - H)
        (Nat.iterate (collatzShortcutC c) H r + 3 ^ wordOnes (shortcutItineraryC c H r) * u) =
        r + 2 ^ H * u →
      (2 ^ S - 3 ^ m) ∣ c * bohmShortNum (shortcutItineraryC c S (r + 2 ^ H * u)) := by
    intro r u m hm hlt hret
    let x₀ := r + 2 ^ H * u
    have haff := (prefix_branch_dyadic_affine_progression_odd_c hc_odd H r u).2
    have hper : Nat.iterate (collatzShortcutC c) S x₀ = x₀ := by
      dsimp [x₀]; rw [hsplit, haff]; exact hret
    let w := shortcutItineraryC c S x₀
    have hlen : w.length = S := shortcutItineraryC_length c S x₀
    have hlt_w : 3 ^ wordOnes w < 2 ^ w.length := by
      dsimp [w]; rw [hlen, ← hm]; exact hlt
    have hbs := (shortcut_bohm_sontacchi_iff_cycle_odd_c hc_odd w x₀ hlt_w).mp
      ⟨by simp [w, hlen], by simpa [w, hlen] using hper⟩
    have hd := hbs.1
    rw [hlen] at hd
    dsimp [w] at hd
    rwa [hm]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hno r _hr
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro u hu _hz
      have haff := (prefix_branch_dyadic_affine_progression_odd_c hc_odd H r u).2
      have hret := hu.2.1
      rw [← haff, ← hsplit] at hret
      exact hno (r + 2 ^ H * u) hu.1 ⟨hret, hu.2.2⟩
    · intro hempty x₀ hx₀ ⟨hret, hlt⟩
      let r := x₀ % 2 ^ H
      let u := x₀ / 2 ^ H
      have hr_lt : r < 2 ^ H := Nat.mod_lt x₀ (by positivity)
      have hx₀_eq : r + 2 ^ H * u = x₀ := by
        dsimp [r, u]; rw [Nat.mod_add_div]
      have haff := (prefix_branch_dyadic_affine_progression_odd_c hc_odd H r u).2
      have hret' : Nat.iterate (collatzShortcutC c) (S - H)
          (Nat.iterate (collatzShortcutC c) H r +
            3 ^ wordOnes (shortcutItineraryC c H r) * u) = r + 2 ^ H * u := by
        rw [← haff, hx₀_eq, ← hsplit]; exact hret
      have hmem : Nat.iterate (collatzShortcutC c) H r +
          3 ^ wordOnes (shortcutItineraryC c H r) * u ∈
          ((fun u => Nat.iterate (collatzShortcutC c) H r +
              3 ^ wordOnes (shortcutItineraryC c H r) * u) ''
            {u : ℕ | r + 2 ^ H * u ∈ Finset.Icc L₀ X ∧
              Nat.iterate (collatzShortcutC c) (S - H)
                (Nat.iterate (collatzShortcutC c) H r +
                  3 ^ wordOnes (shortcutItineraryC c H r) * u) =
                r + 2 ^ H * u ∧
              3 ^ wordOnes (shortcutItineraryC c S (r + 2 ^ H * u)) < 2 ^ S}) :=
        ⟨u, ⟨by simpa [hx₀_eq] using hx₀, hret', by simpa [hx₀_eq] using hlt⟩, rfl⟩
      rw [hempty r hr_lt] at hmem
      exact hmem
  · intro P e r u m hMdvd hm hlt hndvd hret
    exact hndvd (dvd_trans hMdvd (hdvd_of_ret r u m hm hlt hret))
  · intro d r u m hddvd hm hlt hndvd hret
    have hD_dvd := hdvd_of_ret r u m hm hlt hret
    set D := 2 ^ S - 3 ^ m
    set g := Nat.gcd c D
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c (Nat.sub_pos_of_lt hlt)
    have hred_dvd : (D / g) ∣ bohmShortNum (shortcutItineraryC c S (r + 2 ^ H * u)) := by
      have hcop : Nat.Coprime (D / g) (c / g) := by
        have hc := Nat.coprime_div_gcd_div_gcd hg_pos
        exact hc.symm
      have hmul_dvd : g * (D / g) ∣ g * ((c / g) * bohmShortNum (shortcutItineraryC c S (r + 2 ^ H * u))) := by
        have hgD : g * (D / g) = D := Nat.mul_div_cancel' (Nat.gcd_dvd_right c D)
        have hgc : g * (c / g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_left c D)
        rw [hgD, ← mul_assoc, hgc]
        exact hD_dvd
      have hdiv_dvd := (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul_dvd
      exact hcop.dvd_of_dvd_mul_left hdiv_dvd
    exact hndvd (dvd_trans hddvd hred_dvd)

/-! ## 4. Odd-`c` Valley-Harmonic Minimum Cap & `κ = 1 + ε` Sub-Quadratic Exclusion -/

/-- Unconditional odd-`c` lift of `valley_harmonic_parametric_xmin_cap`: for any `c ≥ 1` and
`HasTwoLogMeasure κ C_κ`, a valley-harmonic defect
`P * log 2 - m * log 3 ≤ 2 * c * V_cnt / x_min` forces `x_min ≤ 2 * c * C_κ * V_cnt * P^κ`
(and `x_min ≤ 2 * c * C_κ * P^(κ + 1)` whenever `V_cnt ≤ P`). -/
theorem odd_c_valley_harmonic_xmin_cap {c : ℕ} (hc : 1 ≤ c) (κ C_κ : ℝ)
    (hmeas : HasTwoLogMeasure κ C_κ) (P m V_cnt x_min : ℕ)
    (hP : 1 ≤ P) (hx : 1 ≤ x_min) (hmP : m ≤ P) (hpow : 3 ^ m < 2 ^ P)
    (hharm : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤
      2 * (c : ℝ) * (V_cnt : ℝ) / (x_min : ℝ)) :
    (x_min : ℝ) ≤ 2 * (c : ℝ) * C_κ * (V_cnt : ℝ) * (P : ℝ) ^ κ ∧
      (V_cnt ≤ P → (x_min : ℝ) ≤ 2 * (c : ℝ) * C_κ * (P : ℝ) ^ (κ + 1)) := by
  have _ := hc
  rcases hmeas with ⟨_hκ, hC_pos, hbound⟩
  have hlog_pos : 0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    have hltR : (3 : ℝ) ^ m < (2 : ℝ) ^ P := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hltR
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hlin := hbound P m hP hmP
  rw [abs_of_pos hlog_pos] at hlin
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx
  have hCS_pos : 0 < C_κ * (P : ℝ) ^ κ := mul_pos hC_pos (Real.rpow_pos_of_pos hP_pos κ)
  have hstep : 1 ≤ (2 * (c : ℝ) * (V_cnt : ℝ) / (x_min : ℝ)) * (C_κ * (P : ℝ) ^ κ) :=
    hlin.trans (mul_le_mul_of_nonneg_right hharm hCS_pos.le)
  have hx_cap : (x_min : ℝ) ≤ 2 * (c : ℝ) * C_κ * (V_cnt : ℝ) * (P : ℝ) ^ κ := by
    have hmul := mul_le_mul_of_nonneg_left hstep hx_pos.le
    have hid : (x_min : ℝ) * ((2 * (c : ℝ) * (V_cnt : ℝ) / (x_min : ℝ)) * (C_κ * (P : ℝ) ^ κ)) =
        2 * (c : ℝ) * C_κ * (V_cnt : ℝ) * (P : ℝ) ^ κ := by
      field_simp
    linarith
  refine ⟨hx_cap, fun hVP => ?_⟩
  have hVP_R : (V_cnt : ℝ) ≤ (P : ℝ) := by exact_mod_cast hVP
  have hnn : 0 ≤ 2 * (c : ℝ) * C_κ := by positivity
  have hmul_P : 2 * (c : ℝ) * C_κ * (V_cnt : ℝ) * (P : ℝ) ^ κ ≤
      2 * (c : ℝ) * C_κ * (P : ℝ) * (P : ℝ) ^ κ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVP_R hnn)
      (Real.rpow_pos_of_pos hP_pos κ).le
  refine (hx_cap.trans hmul_P).trans_eq ?_
  rw [Real.rpow_add hP_pos, Real.rpow_one]
  ring

/-- Helper reusing `odd_c_kappa_cycle_min_and_necklace_count` on a singleton cycle minimum. -/
private lemma odd_c_single_cycle_min_le_kappa {c : ℕ} (hc_odd : c % 2 = 1)
    (κ C_κ : ℝ) (hκ : HasTwoLogMeasure κ C_κ) (n A S : ℕ)
    (hC : HasOddCCycleWith c n A S)
    (hmin : ∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) :
    (n : ℝ) ≤ ((c : ℝ) * C_κ / 3) * (S : ℝ) ^ (κ + 1) := by
  have hres := odd_c_kappa_cycle_min_and_necklace_count hc_odd κ C_κ hκ S hC.2.1 {n}
    (fun x hx => by
      simp only [Finset.mem_singleton] at hx
      exact hx ▸ ⟨A, hC, hmin⟩)
    (n : ℝ) 0 (by exact_mod_cast hC.1)
    (by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hC.1
      simpa using h1)
  exact (hres.1 n (Finset.mem_singleton_self n)).2

/-- Conditional odd-`c` `κ = 1 + ε` cycle & valley compression and sub-quadratic `β > 2 + ε`
large-period exclusion: under `HasTwoLogMeasure (1 + ε) C_ε`, every odd-`c` cycle minimum obeys
`n ≤ (c * C_ε / 3) * S^(2 + ε)`, so any asymptotic minimum floor `a * S^β ≤ n` (`a > 0`,
`β > 2 + ε`) excludes all sufficiently large odd-`c` cycles. -/
theorem odd_c_kappa_one_plus_eps_compression_and_exclusion {c : ℕ}
    (hc_odd : c % 2 = 1) (ε C_ε : ℝ) (hmeas : HasTwoLogMeasure (1 + ε) C_ε) :
    (∀ n A S : ℕ, HasOddCCycleWith c n A S →
      (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) →
      (n : ℝ) ≤ ((c : ℝ) * C_ε / 3) * (S : ℝ) ^ (2 + ε)) ∧
    (∀ P m V_cnt x_min : ℕ, 1 ≤ P → 1 ≤ x_min → m ≤ P → 3 ^ m < 2 ^ P →
      (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤
        2 * (c : ℝ) * (V_cnt : ℝ) / (x_min : ℝ) →
      (x_min : ℝ) ≤ 2 * (c : ℝ) * C_ε * (V_cnt : ℝ) * (P : ℝ) ^ (1 + ε)) ∧
    (∀ (a β : ℝ) (S₁ : ℕ), 0 < a → 2 + ε < β →
      (∀ n A S : ℕ, S₁ ≤ S → HasOddCCycleWith c n A S →
        (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) →
        a * (S : ℝ) ^ β ≤ (n : ℝ)) →
      ∃ S₀ : ℕ, ∀ n A S : ℕ, S₀ ≤ S →
        (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) →
        ¬ HasOddCCycleWith c n A S) := by
  have hc_pos : 1 ≤ c := by omega
  have hcap : ∀ n A S : ℕ, HasOddCCycleWith c n A S →
      (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) →
      (n : ℝ) ≤ ((c : ℝ) * C_ε / 3) * (S : ℝ) ^ (2 + ε) := by
    intro n A S hC hmin
    have h := odd_c_single_cycle_min_le_kappa hc_odd (1 + ε) C_ε hmeas n A S hC hmin
    have hadd : (1 + ε) + 1 = 2 + ε := by ring
    rwa [hadd] at h
  refine ⟨hcap, ?_, ?_⟩
  · intro P m V_cnt x_min hP hx hmP hpow hharm
    exact (odd_c_valley_harmonic_xmin_cap hc_pos (1 + ε) C_ε hmeas P m V_cnt x_min
      hP hx hmP hpow hharm).1
  · intro a β S₁ ha hβ hfloor
    have hdiff_pos : 0 < β - (2 + ε) := by linarith
    have htend : Filter.Tendsto (fun S : ℕ => (S : ℝ) ^ (β - (2 + ε))) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨S₂, hS₂⟩ := htend (((c : ℝ) * C_ε / 3) / a + 1)
    refine ⟨max (max S₁ S₂) 1, fun n A S hS hmin hcyc => ?_⟩
    have hS1 : S₁ ≤ S := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hS
    have hS2 : S₂ ≤ S := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hS
    have hS_pos : 1 ≤ S := le_trans (le_max_right _ _) hS
    have hS_Rpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
    have hlow := hfloor n A S hS1 hcyc hmin
    have hup := hcap n A S hcyc hmin
    have hlt_ratio : ((c : ℝ) * C_ε / 3) / a < (S : ℝ) ^ (β - (2 + ε)) := by linarith [hS₂ S hS2]
    have hmul : (c : ℝ) * C_ε / 3 < a * (S : ℝ) ^ (β - (2 + ε)) :=
      (div_lt_iff₀ ha).mp hlt_ratio |>.trans_eq (by ring)
    have hS2e_pos : (0 : ℝ) < (S : ℝ) ^ (2 + ε) := Real.rpow_pos_of_pos hS_Rpos _
    have hmul_2e : ((c : ℝ) * C_ε / 3) * (S : ℝ) ^ (2 + ε) <
        (a * (S : ℝ) ^ (β - (2 + ε))) * (S : ℝ) ^ (2 + ε) :=
      mul_lt_mul_of_pos_right hmul hS2e_pos
    have hcomb : (a * (S : ℝ) ^ (β - (2 + ε))) * (S : ℝ) ^ (2 + ε) = a * (S : ℝ) ^ β := by
      rw [mul_assoc, ← Real.rpow_add hS_Rpos]
      ring_nf
    linarith

/-! ## 5. General Odd-`c` Lock-A Branch-Return Finiteness Synthesis -/

/-- General odd-`c` Lock-A synthesis: for any odd `c`, any `HasTwoLogMeasure κ C_κ`, and any lower
cutoff `X₀ ≥ 1`, unbounded greatest prime factors on `2^S - 3^m` paired with short-interval
affine-branch cancellation on `[X₀, ⌊(c * C_κ / 3) * S^(κ + 1)⌋]` bound every contracting odd-`c`
cycle minimum `x₀ ≥ X₀` in both seed and period. -/
theorem odd_c_lock_a_branch_equidistribution_implies_finitely_many_cycles {c : ℕ}
    (hc_odd : c % 2 = 1) (κ C_κ : ℝ) (hκ : HasTwoLogMeasure κ C_κ) (X₀ : ℕ) (hX₀ : 1 ≤ X₀)
    (hgpf : ∀ B : ℕ, ∃ S₀ : ℕ, ∀ S m : ℕ, S₀ ≤ S → 1 ≤ m → 3 ^ m < 2 ^ S →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ (2 ^ S - 3 ^ m) ∧ B < p)
    (hcancel : ∀ B : ℕ, ∃ S₁ : ℕ, ∀ S H m : ℕ, S₁ ≤ S → H ≤ S → 1 ≤ m → 3 ^ m < 2 ^ S →
      (∃ p : ℕ, Nat.Prime p ∧ p ∣ (2 ^ S - 3 ^ m) ∧ B < p) →
      ∀ r < 2 ^ H, ∀ u : ℕ,
        r + 2 ^ H * u ∈ Finset.Icc X₀ (Nat.floor (((c : ℝ) * C_κ / 3) * (S : ℝ) ^ (κ + 1))) →
        wordOnes (shortcutItineraryC c S (r + 2 ^ H * u)) = m →
        Nat.iterate (collatzShortcutC c) (S - H)
          (Nat.iterate (collatzShortcutC c) H r + 3 ^ wordOnes (shortcutItineraryC c H r) * u) ≠
          r + 2 ^ H * u) :
    ∃ N_max S_max : ℕ,
      ∀ x₀ S : ℕ, X₀ ≤ x₀ → 1 ≤ S →
        Nat.iterate (collatzShortcutC c) S x₀ = x₀ →
        1 ≤ wordOnes (shortcutItineraryC c S x₀) →
        3 ^ wordOnes (shortcutItineraryC c S x₀) < 2 ^ S →
        (∀ t < S, x₀ ≤ Nat.iterate (collatzShortcutC c) t x₀) →
        x₀ ≤ N_max ∧ S ≤ S_max ∧
          (x₀ : ℝ) ≤ ((c : ℝ) * C_κ / 3) * (S : ℝ) ^ (κ + 1) := by
  obtain ⟨S₀, hS₀⟩ := hgpf X₀
  obtain ⟨S₁, hS₁⟩ := hcancel X₀
  let S_max := max S₀ S₁
  let N_max := Nat.floor (((c : ℝ) * C_κ / 3) * (S_max : ℝ) ^ (κ + 1))
  refine ⟨N_max, S_max, fun x₀ S hxX hS hper hm hlt hmin => ?_⟩
  have hC : HasOddCCycleWith c x₀ (wordOnes (shortcutItineraryC c S x₀)) S :=
    ⟨le_trans hX₀ hxX, hS, hper, rfl⟩
  have hcap := odd_c_single_cycle_min_le_kappa hc_odd κ C_κ hκ x₀
    (wordOnes (shortcutItineraryC c S x₀)) S hC hmin
  have hS_lt : S < S_max := by
    by_contra hge
    push Not at hge
    have hS_gpf : S₀ ≤ S := le_trans (le_max_left S₀ S₁) hge
    have hS_can : S₁ ≤ S := le_trans (le_max_right S₀ S₁) hge
    obtain ⟨p, hp, hpdvd, hp_gt⟩ := hS₀ S (wordOnes (shortcutItineraryC c S x₀)) hS_gpf hm hlt
    have hfloor_mem : x₀ ∈ Finset.Icc X₀
        (Nat.floor (((c : ℝ) * C_κ / 3) * (S : ℝ) ^ (κ + 1))) := by
      rw [Finset.mem_Icc]
      exact ⟨hxX, Nat.le_floor hcap⟩
    have hne := hS₁ S 0 (wordOnes (shortcutItineraryC c S x₀)) hS_can (Nat.zero_le S) hm hlt
      ⟨p, hp, hpdvd, hp_gt⟩ 0 (by decide) x₀ (by simpa using hfloor_mem) (by simp)
    simp only [Nat.sub_zero, Function.iterate_zero, id_eq, shortcutItineraryC, wordOnes,
      List.count_nil, pow_zero, one_mul, zero_add] at hne
    exact hne hper
  have hS_le : S ≤ S_max := hS_lt.le
  have hC_nn : 0 ≤ (c : ℝ) * C_κ / 3 := by
    have := hκ.2.1
    positivity
  have hκ1_nn : 0 ≤ κ + 1 := by
    have := hκ.1
    linarith
  have hx_le_max : (x₀ : ℝ) ≤ ((c : ℝ) * C_κ / 3) * (S_max : ℝ) ^ (κ + 1) := by
    refine hcap.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hS_le) hκ1_nn
  exact ⟨Nat.le_floor hx_le_max, hS_le, hcap⟩

/-! ## 6. Certified `3x + 5` Trap-Cycle Compatibility & Sharp Obstruction Witness -/

/-- Exact compatibility of the three disjoint `3x + 5` trap cycles `{1, 19, 23}` with the `abc`
radical collapse, `H = 2` affine-branch returns, and reduced primitive denominator `1`, paired
with a sharp non-returning witness at `(c = 5, S = 5, H = 2, r = 1, u = 0, d = 23)` where the
prime-power obstruction rules out return. -/
theorem odd_c_short_interval_five_trap_and_obstruction_cert :
    (Nat.iterate (collatzShortcutC 5) 1 (Nat.iterate (collatzShortcutC 5) 2 1 +
        3 ^ wordOnes (shortcutItineraryC 5 2 1) * 0) = 1 + 2 ^ 2 * 0 ∧
      (2 ^ 3 - 3 ^ 1) / Nat.gcd 5 (2 ^ 3 - 3 ^ 1) = 1 ∧
      primeRadical ((2 ^ 3 - 3 ^ 1) * 3 ^ 1 * 2 ^ 3) ≤ 6 * primeRadical (2 ^ 3 - 3 ^ 1)) ∧
    (Nat.iterate (collatzShortcutC 5) 3 (Nat.iterate (collatzShortcutC 5) 2 3 +
        3 ^ wordOnes (shortcutItineraryC 5 2 3) * 4) = 3 + 2 ^ 2 * 4 ∧
      (2 ^ 5 - 3 ^ 3) / Nat.gcd 5 (2 ^ 5 - 3 ^ 3) = 1 ∧
      primeRadical ((2 ^ 5 - 3 ^ 3) * 3 ^ 3 * 2 ^ 5) ≤ 6 * primeRadical (2 ^ 5 - 3 ^ 3)) ∧
    (Nat.iterate (collatzShortcutC 5) 3 (Nat.iterate (collatzShortcutC 5) 2 3 +
        3 ^ wordOnes (shortcutItineraryC 5 2 3) * 5) = 3 + 2 ^ 2 * 5 ∧
      bohmShortNum (shortcutItineraryC 5 5 23) = 23 ∧
      5 * bohmShortNum (shortcutItineraryC 5 5 23) = (2 ^ 5 - 3 ^ 3) * 23) ∧
    (23 ∣ (2 ^ 5 - 3 ^ 2) ∧
      wordOnes (shortcutItineraryC 5 5 (1 + 2 ^ 2 * 0)) = 2 ∧
      ¬ (23 ∣ 5 * bohmShortNum (shortcutItineraryC 5 5 (1 + 2 ^ 2 * 0))) ∧
      Nat.iterate (collatzShortcutC 5) 3 (Nat.iterate (collatzShortcutC 5) 2 1 +
        3 ^ wordOnes (shortcutItineraryC 5 2 1) * 0) ≠ 1 + 2 ^ 2 * 0) := by
  have hrad1 := (global_cycle_abc_collapses_to_denom_radical_odd_c (c := 5)
    (by decide) (by decide) 3 1 (by decide) (by decide) (by decide)).2.2.2.2.2.2
  have hm1 : wordOnes (shortcutItineraryC 5 3 1) = 1 := by decide
  rw [hm1] at hrad1
  have hrad19 := (global_cycle_abc_collapses_to_denom_radical_odd_c (c := 5)
    (by decide) (by decide) 5 19 (by decide) (by decide) (by decide)).2.2.2.2.2.2
  have hm19 : wordOnes (shortcutItineraryC 5 5 19) = 3 := by decide
  rw [hm19] at hrad19
  have hobs := (short_interval_affine_preimage_nonintersection_iff_no_cycle_odd_c (c := 5)
    (by decide) 5 2 1 25 (by decide)).2.1 {23} (fun _ => 1) 1 0 2
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨by decide, by decide, hrad1⟩,
    ⟨by decide, by decide, hrad19⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by simpa using hobs⟩⟩

/-! ## 7. Unified Principal Declaration (`#259`) -/

/-- **PT `#259` (`odd_c_short_interval_branch_return_and_kappa_compression_core`):**
Unified unconditional (`0` extra axioms; `collatz_conjecture_closed = false`) universal odd-`c`
(`c % 2 = 1`, `c % 3 ≠ 0`) closure uniting:
1. Global cycle `abc` radical collapse (`primeRadical ≤ 6 * primeRadical (2^S - 3^m)`) with
   `3 ∤ x₀` and primitive divisor `(c / gcd c x₀) ∣ (2^S - 3^m)`;
2. Short-interval parity-word injectivity on `[1, X]` (`X ≤ 2^S`) and exact `c`-independent
   dyadic prefix-branch affine progression `T_c^H(r + 2^H u) = T_c^H(r) + 3^(m_H(r)) u`;
3. Exact affine-branch preimage non-intersection iff with sharp `c`-scaled prime-power and
   reduced primitive denominator divisibility obstructions;
4. Universal odd-`c` valley-harmonic minimum cap `x_min ≤ 2 c C_κ V_cnt P^κ` and
   `κ = 1 + ε` sub-quadratic (`β > 2 + ε`) large-period cycle exclusion;
5. Certified compatibility with all three disjoint `3x + 5` trap cycles `{1, 19, 23}` and a
   sharp prime-power non-return witness at `(c = 5, S = 5, H = 2, r = 1, u = 0, d = 23)`. -/
theorem odd_c_short_interval_branch_return_and_kappa_compression_core :
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      (∀ S x₀ : ℕ, 1 ≤ x₀ →
        3 ^ wordOnes (shortcutItineraryC c S x₀) < 2 ^ S →
        Nat.iterate (collatzShortcutC c) S x₀ = x₀ →
        let w := shortcutItineraryC c S x₀
        let m := wordOnes w
        c * bohmShortNum w = (2 ^ S - 3 ^ m) * x₀ ∧
          Nat.Coprime (3 ^ m) (2 ^ S - 3 ^ m) ∧
          (c / Nat.gcd c x₀) ∣ (2 ^ S - 3 ^ m) ∧
          primeRadical ((2 ^ S - 3 ^ m) * 3 ^ m * 2 ^ S) ≤ 6 * primeRadical (2 ^ S - 3 ^ m)) ∧
      (∀ S L₀ X : ℕ, 1 ≤ L₀ → X ≤ 2 ^ S →
        Set.InjOn (shortcutItineraryC c S) (Set.Icc 1 X) ∧
          ((Finset.Icc L₀ X).image (shortcutItineraryC c S)).card = (Finset.Icc L₀ X).card) ∧
      (∀ H r u : ℕ,
        shortcutItineraryC c H (r + 2 ^ H * u) = shortcutItineraryC c H r ∧
          Nat.iterate (collatzShortcutC c) H (r + 2 ^ H * u) =
            Nat.iterate (collatzShortcutC c) H r +
              3 ^ wordOnes (shortcutItineraryC c H r) * u) ∧
      (∀ (κ C_κ : ℝ), HasTwoLogMeasure κ C_κ →
        ∀ P m V_cnt x_min : ℕ, 1 ≤ P → 1 ≤ x_min → m ≤ P → 3 ^ m < 2 ^ P →
          (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤
            2 * (c : ℝ) * (V_cnt : ℝ) / (x_min : ℝ) →
          (x_min : ℝ) ≤ 2 * (c : ℝ) * C_κ * (V_cnt : ℝ) * (P : ℝ) ^ κ)) ∧
    ((HasOddCCycleWith 5 1 1 3 ∧ (2 ^ 3 - 3 ^ 1) / Nat.gcd 5 (2 ^ 3 - 3 ^ 1) = 1) ∧
     (HasOddCCycleWith 5 19 3 5 ∧ (2 ^ 5 - 3 ^ 3) / Nat.gcd 5 (2 ^ 5 - 3 ^ 3) = 1) ∧
     (HasOddCCycleWith 5 23 3 5 ∧ 5 * bohmShortNum (shortcutItineraryC 5 5 23) =
       (2 ^ 5 - 3 ^ 3) * 23) ∧
     (23 ∣ (2 ^ 5 - 3 ^ 2) ∧ ¬ (23 ∣ 5 * bohmShortNum (shortcutItineraryC 5 5 1)))) := by
  refine ⟨fun c hc_odd hc_three => ?_, ?_⟩
  · refine ⟨fun S x₀ hx₀ hlt hper => ?_,
      fun S L₀ X hL hX => short_interval_seed_to_parity_word_injective_odd_c hc_odd S L₀ X hL hX,
      prefix_branch_dyadic_affine_progression_odd_c hc_odd,
      fun κ C_κ hκ P m V_cnt x_min hP hx hmP hpow hharm =>
        (odd_c_valley_harmonic_xmin_cap (by omega) κ C_κ hκ P m V_cnt x_min hP hx hmP hpow hharm).1⟩
    have hg := global_cycle_abc_collapses_to_denom_radical_odd_c hc_odd hc_three S x₀ hx₀ hlt hper
    exact ⟨hg.2.1, hg.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2⟩
  · have htrap := odd_c_five_trap_cycles_and_c3_sharpness_cert
    have hcert := odd_c_short_interval_five_trap_and_obstruction_cert
    exact ⟨⟨htrap.1.1, hcert.1.2.1⟩,
      ⟨htrap.2.1.1, hcert.2.1.2.1⟩,
      ⟨htrap.2.2.1.1, hcert.2.2.1.2.2⟩,
      ⟨hcert.2.2.2.1, by simpa using hcert.2.2.2.2.2.1⟩⟩

end PostTaoBridge.OddCShortIntervalBranchReturnCore

/- APAF Bioinformatics | OddCShortIntervalBranchReturnCore.lean | Approved | 2026-12-26 -/
