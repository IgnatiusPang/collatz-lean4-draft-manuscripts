/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
import CollatzAnalytic.CycleBlindNonRepetitionAndOddFreqCore
import CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore

/-!
# Campaign 34 Breakthrough Reductions: Backward-Tree Kirchhoff Laws, `H-B2*`/`H-B3`, & Affine `H-C1*`

Unifies the Campaign 34 Lean 4 formalisations into three kernel-audited principal declarations (`315..317`):

1. **`campaign34_backward_tree_kirchhoff_and_odd_seed_equivalence` (`Track 34A` / `H-B1`):**
   Odd-target dyadic invariance (`ReachesSeed a (2^k * n) ↔ ReachesSeed a n`, contrasted with the
   even-target falsifier `a = 16, n = 1, k = 4`), `4`-step odd coprime-to-`3` ancestor theorem,
   equivalence `HasPositiveBackwardTreeDensity ↔ HasOddCoprime3SeedDensity`, and exact
   non-periodic Kirchhoff `seedReachCount` splitting.
2. **`campaign34_cycle_blind_nonrepetition_rho_orbit_and_odd_freq_exclusion` (`Track 34B` / `H-B2*`, `H-B3`):**
   Global injectivity of `UnboundedOrbit` and inclusion inside `windowInjectiveFinset A W X`,
   exact rho-orbit window non-repetition law `A + W < max A τ + p`, standalone and paired
   `H-B2*` closures of `Tier3C_NoUnboundedOrbits`, elementary pre-`1` window surplus barrier
   (`T4`), and `HB3_SubcriticalOddFreqLiminf → Tier3C_NoUnboundedOrbits`.
3. **`campaign34_affine_trapping_basin_dichotomy_and_scale_matched_cycle_reduction` (`Track 34C` / `H-C1*`, `DE-0101`):**
   Affine `3x + c` trapping-basin `y ≤ 2 * c` step cap, cycle product identity `2^P * ∏ x_t =
   ∏ (3x_t + c)`, scale-matched drift clamp `m < P < 2 * m` and `2^P * x_min^m ≤ (3x_min + c)^m`,
   contrapositive `2 * m ≤ P → ∃ t, x_t ≤ c`, certified `c = 19` trapping-basin cycle witness vs
   `c = 1` minimal scale-matched Syracuse extraction, and explicit `κ = 9` `ScaleMatchedCycleLengthLaw`
   reduction of `Tier3A_NoNontrivialPositiveCycles`.
-/

namespace CollatzAnalytic.Campaign34BreakthroughReductions

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
open CollatzAnalytic.CycleBlindNonRepetitionAndOddFreqCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore

/-- **Campaign 34 Principal Declaration 1 (`Track 34A` / `H-B1`):**
Unifies odd-target dyadic invariance (`a = 16` even falsifier), `4`-step odd coprime-to-`3`
ancestors, `HasPositiveBackwardTreeDensity ↔ HasOddCoprime3SeedDensity`, and exact non-periodic
Kirchhoff `seedReachCount` splitting. -/
theorem campaign34_backward_tree_kirchhoff_and_odd_seed_equivalence :
    ((∀ {a : ℕ}, a % 2 = 1 → ∀ k n : ℕ, ReachesSeed a (2 ^ k * n) ↔ ReachesSeed a n) ∧
     (ReachesSeed 16 (2 ^ 4 * 1) ∧ ¬ ReachesSeed 16 1)) ∧
    (∀ a : ℕ, 1 ≤ a → a % 3 ≠ 0 →
      ∃ u d : ℕ, 1 ≤ u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ d ≤ 4 ∧ iterShortcut d u = a ∧
        ∀ S : ℕ → Prop, IsBackwardCollatzClosed S → S a → S u) ∧
    (HasPositiveBackwardTreeDensity ↔ HasOddCoprime3SeedDensity) ∧
    (∀ {m : ℕ}, 1 ≤ m → (∀ t : ℕ, 1 ≤ t → iterShortcut t m ≠ m) →
      (m % 3 ≠ 2 →
        (∀ n : ℕ, 1 ≤ n → (ReachesSeed m n ↔ n = m ∨ ReachesSeed (2 * m) n)) ∧
        (∀ X : ℕ, seedReachCount (ReachesSeed m) X =
          seedReachCount (ReachesSeed (2 * m)) X + (if m ≤ X then 1 else 0))) ∧
      (m % 3 = 2 →
        (∀ n : ℕ, ¬ (ReachesSeed (2 * m) n ∧ ReachesSeed ((2 * m - 1) / 3) n)) ∧
        (∀ n : ℕ, 1 ≤ n →
          (ReachesSeed m n ↔ n = m ∨ ReachesSeed (2 * m) n ∨ ReachesSeed ((2 * m - 1) / 3) n)) ∧
        (∀ X : ℕ, seedReachCount (ReachesSeed m) X =
          seedReachCount (ReachesSeed (2 * m)) X +
            seedReachCount (ReachesSeed ((2 * m - 1) / 3)) X + (if m ≤ X then 1 else 0)))) :=
  ⟨odd_target_reachesSeed_two_pow_iff,
   coprime3_seed_has_odd_coprime3_ancestor_within_four,
   hasPositiveBackwardTreeDensity_iff_odd_coprime3_seeds,
   fun hm hnp => nonperiodic_reachesSeed_kirchhoff_split hm hnp⟩

/-- **Campaign 34 Principal Declaration 2 (`Track 34B` / `H-B2*`, `H-B3`):**
Unifies `UnboundedOrbit` global injectivity and `windowInjectiveFinset` containment, exact
rho-orbit window non-repetition `A + W < max A τ + p`, standalone and paired `H-B2*` closures,
pre-`1` odd-frequency window exclusion (`T4`), and `HB3_SubcriticalOddFreqLiminf → Tier3C`. -/
theorem campaign34_cycle_blind_nonrepetition_rho_orbit_and_odd_freq_exclusion :
    (∀ A W X : ℕ,
      (∀ n : ℕ, UnboundedOrbit n → Function.Injective (fun t : ℕ => iterShortcut t n)) ∧
      seedReachCount UnboundedOrbit X ≤ (windowInjectiveFinset A W X).card) ∧
    (∀ (f : ℕ → ℕ) (x τ p : ℕ), 1 ≤ p →
      (∀ i < τ + p, ∀ j < τ + p, f^[i] x = f^[j] x → i = j) →
      f^[τ + p] x = f^[τ] x →
      ∀ A W : ℕ,
        (∀ t₁ ∈ Finset.Icc A (A + W), ∀ t₂ ∈ Finset.Icc A (A + W),
          f^[t₁] x = f^[t₂] x → t₁ = t₂) ↔
          A + W < max A τ + p) ∧
    (((∃ C B : ℕ, HB2StarStandalone C B) → Tier3C_NoUnboundedOrbits) ∧
     (HasOddCoprime3SeedDensity → (∃ C B : ℕ, HB2StarSublinear C B) → Tier3C_NoUnboundedOrbits)) ∧
    (∀ {n T : ℕ}, iterShortcut T n = 1 → (∀ s < T, 2 ≤ iterShortcut s n) →
      ∀ {t₁ t₂ : ℕ}, t₁ < T → T ≤ t₂ →
        3 ^ (oddStepsTo t₂ n - oddStepsTo t₁ n) < 2 ^ (t₂ - t₁)) ∧
    ((∀ {n : ℕ}, 1 ≤ n → UnboundedOrbit n → ∀ ρ : ℝ, ρ < Real.log 2 / Real.log 3 →
        ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → ρ * (t : ℝ) < (oddStepsTo t n : ℝ)) ∧
     (HB3_SubcriticalOddFreqLiminf → Tier3C_NoUnboundedOrbits)) :=
  ⟨unboundedOrbit_injective_and_subset_window,
   fun f x τ p hp hinj hper A W => rho_orbit_window_injective_iff f x τ p hp hinj hper A W,
   hb2_star_standalone_and_paired_close_tier3c,
   no_surplus_window_into_one,
   hb3_liminf_excludes_unbounded⟩

/-- **Campaign 34 Principal Declaration 3 (`Track 34C` / `H-C1*`, `DE-0101`):**
Unifies the affine `3x + c` trapping-basin (`x ≤ c`) vs scale-matched (`c < x_t`) dichotomy,
multi-step `c = 19` trapping-basin witness vs `c = 1` scale-matched Syracuse extraction, and
explicit `κ = 9` cutoff reduction from `ScaleMatchedCycleLengthLaw A B` to `Tier3A`. -/
theorem campaign34_affine_trapping_basin_dichotomy_and_scale_matched_cycle_reduction :
    ((∀ {c x y a : ℕ}, 1 ≤ c → x ≤ c → 1 ≤ a → 2 ^ a * y = 3 * x + c → y ≤ 2 * c) ∧
     (∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ),
       1 ≤ c → (∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t) →
       (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
       let P := ∑ t : Fin m, a t
       (2 ^ P * ∏ t : Fin m, x t = ∏ t : Fin m, (3 * x t + c)) ∧
       ((∀ t : Fin m, c < x t) →
         3 ^ m < 2 ^ P ∧ 2 ^ P < 4 ^ m ∧ m < P ∧ P < 2 * m ∧
         ∀ x_min : ℕ, (∀ t : Fin m, x_min ≤ x t) → 2 ^ P * x_min ^ m ≤ (3 * x_min + c) ^ m) ∧
       (2 * m ≤ P → ∃ t : Fin m, x t ≤ c))) ∧
    ((let x : Fin 5 → ℕ := ![5, 17, 35, 31, 7]
      let a : Fin 5 → ℕ := ![1, 1, 2, 4, 3]
      2 * 5 ≤ (∑ t : Fin 5, a t) ∧ x ⟨0, by decide⟩ ≤ 19 ∧
        (∀ t : Fin 5, Nat.Coprime (x t) 19 ∧ x t % 2 = 1 ∧ x t % 3 ≠ 0 ∧
          2 ^ (a t) * x ⟨(t.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ = 3 * x t + 19)) ∧
     (∀ {x₀ S : ℕ}, 1 ≤ x₀ → 1 ≤ S → iterShortcut S x₀ = x₀ → x₀ ≠ 1 → x₀ ≠ 2 →
       ∃ (x_min P m : ℕ) (_hm : 2 ≤ m) (x a : Fin m → ℕ),
         7 ≤ x_min ∧ m < P ∧ P < 2 * m ∧ P ≤ S ∧
         Function.Injective x ∧ (∑ t : Fin m, a t) = P ∧
         (∀ t : Fin m, 1 < x t ∧ x_min ≤ x t ∧ x t % 2 = 1 ∧ x t % 3 ≠ 0) ∧
         (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) ∧
         2 ^ P * 7 ^ m ≤ 22 ^ m)) ∧
    (∀ A B : ℝ, ScaleMatchedCycleLengthLaw A B →
      let mMax := Nat.floor (max (A + B) 0)
      (∃ B_min : ℕ, 7 ≤ B_min ∧
        (∀ x₀ S : ℕ, 1 ≤ x₀ → 1 ≤ S → iterShortcut S x₀ = x₀ → x₀ ≠ 1 → x₀ ≠ 2 →
          ∃ x_min P : ℕ, 7 ≤ x_min ∧ x_min ≤ B_min ∧ 3 ≤ P ∧ P < 2 * (mMax + 1) ∧
            iterShortcut P x_min = x_min ∧ (∀ t : ℕ, x_min ≤ iterShortcut t x_min) ∧
            (∀ t : ℕ, iterShortcut t x_min ≠ 1)) ∧
        ((∀ P x_min : ℕ, 3 ≤ P → P < 2 * (mMax + 1) → 7 ≤ x_min → x_min ≤ B_min →
            (∀ t : ℕ, iterShortcut t x_min ≠ 1) → iterShortcut P x_min ≠ x_min) →
          Tier3A_NoNontrivialPositiveCycles)) ∧
      (A + B < 2 → Tier3A_NoNontrivialPositiveCycles)) :=
  ⟨affine_syracuse_trapping_basin_and_product_drift_dichotomy,
   foil_trapping_basin_high_halving_witness_and_c_one_scale_matched,
   scale_matched_cycle_length_law_reduces_tier3a_to_explicit_cutoff⟩

end CollatzAnalytic.Campaign34BreakthroughReductions

-- APAF Bioinformatics | Campaign34BreakthroughReductions.lean | Approved | 2026-12-11
