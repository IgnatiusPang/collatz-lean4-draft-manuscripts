/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic
import UnconditionalFlagships
import MainTheorem
import CollatzAnalytic.SharpK00PhaseTransitionCore
import CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore
import CollatzAnalytic.UnconditionalBlockCountWuFloorCore
import CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
import CollatzAnalytic.TruncatedSubshiftKirchhoffCore
import CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore
import CollatzAnalytic.GeneralPrimeKakutaniCornerCore
import CollatzAnalytic.MacroChainResolventKirchhoffCore
import CollatzAnalytic.SyracuseStepAlgebraAndAltCentreChainCore
import CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore
import CollatzAnalytic.SolutionBridgeHelpers
import CollatzAnalytic.SolutionBridgeHelpers2

/-!
# Zero-`sorry` Solution Bridge for Multi-Kernel Verification (`Solution`)

Proves every statement in the Mathlib-only contract `Challenge.lean` by thin definitional bridges
to `UnconditionalFlagships.lean`, `MainTheorem.lean`, `CollatzAnalytic.SolutionBridgeHelpers`,
and `CollatzAnalytic.SolutionBridgeHelpers2`,
with zero `sorry`, zero `native_decide`, and permitted axioms `[propext, Quot.sound, Classical.choice]`.

Note: `#print axioms` is intentionally omitted here so `AXIOM_AUDIT_LOG.txt` stays pinned to the
`650` principal declarations; `lake comparator --paranoid` independently enforces the permitted
axiom set on every exported declaration.
-/

open CollatzAnalytic.SolutionBridgeHelpers

namespace CollatzChallenge

open scoped BigOperators

/-- **Theorem 1 (Fast Tier; 7-file cone):** Closed-form single-monomial Christoffel congruence
modulo `2 ^ S - 3 ^ A` for coprime `1 ≤ A < S` and shift `c ≤ S - 2`. -/
theorem christoffel_closed_form_monomial_mod_cycle_den (A S c r jStar : ℕ)
    (hA : 1 ≤ A) (hAS : A < S) (hc : c ≤ S - 2) (hcop : Nat.Coprime A S)
    (hr : r < S) (hrm : (r * A) % S = S - 1)
    (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1) :
    let A_r := (r * A + 1) / S
    let christoffelSum : ℕ := ∑ j ∈ Finset.range A, 3 ^ (A - 1 - j) * 2 ^ ((j * S + c) / A)
    ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * (christoffelSum : ℤ) ≡
      (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + (jStar * S + c) / A)
        [ZMOD ((2 : ℤ) ^ S - (3 : ℤ) ^ A)] := by
  exact CollatzAnalytic.ChristoffelClosedFormModD.christoffelC_closed_form_monomial_mod_cycleDen
    A S c r jStar hA hAS hc hcop hr hrm hjStar hjStar_mod

/-- **Theorem 2 (Fast Tier; 7-file cone):** Uniform reciprocal `(19 / 20)`-power summability
along every injective (non-periodic) shortcut Collatz orbit starting at `x₀ ≥ 1`. -/
theorem nonperiodic_shortcut_orbit_nineteen_twentieths_summable :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → Function.Injective (fun n : ℕ => shortcut^[n] x₀) →
        Summable (fun n : ℕ => (1 : ℝ) / (shortcut^[n] x₀ : ℝ) ^ (19 / 20 : ℝ)) ∧
        ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (shortcut^[n] x₀ : ℝ) ^ (19 / 20 : ℝ) ≤ C :=
  sol_nonperiodic_summable_bridge

/-- **Theorem 3 (Fast Tier; 22-file cone):** Unconditional effective finiteness of
adjacent-swap (`(0, 1)`) perturbed mechanical Christoffel cycle equations. -/
theorem adjacent_swap_christoffel_effective_finiteness :
    ∃ S₀ : ℕ, ∀ (A S c : ℕ), S₀ ≤ S → 2 ≤ A → A < S → c ≤ S - 2 →
      Nat.Coprime A S → 3 ^ A < 2 ^ S →
      let wc : ℕ → Bool := fun k => decide (S ≤ ((k % S) * A + (S - 1 - c)) % S + A)
      let swap01 : ℕ → Bool :=
        fun k => if k % S = 0 then wc 1 else if k % S = 1 then wc 0 else wc k
      let onesAfter : ℕ → ℕ :=
        fun k => ((Finset.Ioo k S).filter (fun i => swap01 i = true)).card
      let wordSum : ℕ :=
        ∑ k ∈ Finset.range S, if swap01 k = true then 3 ^ onesAfter k * 2 ^ k else 0
      wc 0 ≠ wc 1 →
      ¬ ((2 ^ S - 3 ^ A) ∣ wordSum) :=
  sol_adjacent_swap_bridge

/-- **Theorem 4 (Fast Tier; 35-file cone):** Unconditional growth of the greatest prime factor
of `2 ^ S - 3 ^ A` as `S → ∞` (`p`-adic two-logarithm linear-forms bound). -/
theorem unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop :
    ∀ B : ℕ, ∃ S₀ : ℕ, ∀ S A : ℕ, S₀ ≤ S → 1 ≤ A → 3 ^ A < 2 ^ S →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ A) := by
  exact CollatzAnalytic.PadicTwoLogUnconditional.unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop

/-- **Theorem 5 (Full Tier; 65-file cone):** Unconditional natural-density-one orbit minimums
for the textbook `3n + 1` Collatz map (upgrade of Tao Remark 1.16). -/
theorem tao_remark_1_16_unconditional_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    Filter.Tendsto
      (fun N : ℕ =>
        (({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ k : ℕ, ((collatz^[k] n : ℕ) : ℝ) < f n}).ncard : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds 1) :=
  sol_tao_remark_1_16_bridge f hf

/-- **Theorem 6 (Full Tier; 82-file cone):** Unconditional Wu `κ = 9` polynomial minimum bound
`x_min ≤ (C₉ / 3) * S ^ 10` for every periodic shortcut Collatz orbit of period `S ≥ 1`. -/
theorem shortcut_cycle_kappa9_polynomial_min_bound :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ S x_min : ℕ, 1 ≤ S → 1 ≤ x_min →
        shortcut^[S] x_min = x_min →
        (∀ t : ℕ, x_min ≤ shortcut^[t] x_min) →
        (x_min : ℝ) ≤ (C₉ / 3) * (S : ℝ) ^ (10 : ℝ) :=
  sol_kappa9_bridge

/-- **Theorem 7 (Full Tier; Textbook Reduction):** Absence of non-trivial positive cycles under
the compressed shortcut map unconditionally implies every positive periodic orbit of the textbook
`3n + 1` map lies in `{1, 2, 4}`. -/
theorem shortcut_no_cycles_implies_textbook_collatz_no_nontrivial_cycles :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    (∀ S m : ℕ, 1 ≤ S → 1 ≤ m → shortcut^[S] m = m → m = 1 ∨ m = 2) →
      ∀ n ≥ 1, ∀ k ≥ 1, collatz^[k] n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  sol_textbook_cycles_bridge

/-- **Theorem 8 (Full Tier; `#620`):** Exact closed-form two-sided `k_00` phase transition at
`ρ* ≈ 0.0956425305` on actual unweighted strict-ballot words `C_L` (subcritical exponential
boundary-band decay vs. supercritical polynomial `c / (L + 1)^6` boundary-density converse). -/
theorem sharp_k00_phase_transition_subcritical_and_converse :
    let alphaBallot : ℝ := Real.log 2 / Real.log 3
    let rhoCrit : ℝ :=
      (Real.sqrt (alphaBallot * (1 - alphaBallot)) - (2 * alphaBallot - 1)) /
        (1 + Real.sqrt (alphaBallot / (1 - alphaBallot)))
    let onesPrefix : (L : ℕ) → (Fin L → Bool) → ℕ → ℕ :=
      fun L w k => ((Finset.range k).filter (fun i => if h : i < L then w ⟨i, h⟩ else false)).card
    let isStrictBallot : (L : ℕ) → (Fin L → Bool) → Bool :=
      fun L w => (List.range L).all (fun s => decide (2 ^ (s + 1) < 3 ^ onesPrefix L w (s + 1)))
    let count00 : (L : ℕ) → (Fin L → Bool) → ℕ :=
      fun L w =>
        ((Finset.range (L - 1)).filter
          (fun i => if h : i + 1 < L then !w ⟨i, Nat.lt_of_succ_lt h⟩ && !w ⟨i + 1, h⟩ else false)).card
    let minM : ℕ → ℕ :=
      fun t => ((List.range (t + 2)).find? (fun m => decide (2 ^ t < 3 ^ m))).getD (t + 1)
    ((95642 / 1000000 : ℝ) < rhoCrit ∧ rhoCrit < (95643 / 1000000 : ℝ)) ∧
    (∀ r : ℝ, 0 ≤ r → r < 1 - alphaBallot →
      (r < rhoCrit ↔
        (1 - alphaBallot) * (2 * alphaBallot - 1 + r) ^ 2 <
          alphaBallot * (1 - alphaBallot - r) ^ 2)) ∧
    (∀ α : ℝ, 0 ≤ α → α < rhoCrit →
      ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
        let K := Nat.floor (α * (L : ℝ))
        let B_L := Finset.univ.filter (fun w : Fin L → Bool =>
          isStrictBallot L w = true ∧ count00 L w ≤ K)
        ((B_L.filter (fun w => onesPrefix L w L ≤ minM L + Nat.floor (ε * (L : ℝ)))).card : ℝ) /
          (B_L.card : ℝ) ≤ C * (1 - η) ^ L) ∧
    (∀ α : ℝ, rhoCrit ≤ α → α ≤ 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let K := Nat.floor (α * (L : ℝ))
        let B_L := Finset.univ.filter (fun w : Fin L → Bool =>
          isStrictBallot L w = true ∧ count00 L w ≤ K)
        c / ((L + 1 : ℝ) ^ 6) ≤
          ((B_L.filter (fun w => onesPrefix L w L = minM L)).card : ℝ) / (B_L.card : ℝ)) :=
  sol_k00_bridge

/-- **Theorem 9 (Full Tier; `#621`):** Exact 2D `(k_00, k_000)` phase-transition frontier
`Γ*(ρ₂, ρ₃) = 0` on actual unweighted `C_L`: 3-binomial stars-and-bars identity, 6-digit brackets
for `ρ_{000}*` and `ρ_{clump}*`, two-sided `000`-free transition, and clumped 2D wedge witness
`(11 / 100, 9 / 100)` strictly past `#620`. -/
theorem sharp_2d_k00_k000_phase_transition_and_clumped_wedge :
    let alphaBallot : ℝ := Real.log 2 / Real.log 3
    let rhoCrit : ℝ :=
      (Real.sqrt (alphaBallot * (1 - alphaBallot)) - (2 * alphaBallot - 1)) /
        (1 + Real.sqrt (alphaBallot / (1 - alphaBallot)))
    let gammaStar2D : ℝ → ℝ → ℝ :=
      fun r₂ r₃ => alphaBallot * (1 - alphaBallot - 2 * r₂ + r₃) - (2 * alphaBallot - 1 + r₂) ^ 2
    let rhoCritNo000 : ℝ :=
      Real.sqrt (alphaBallot * (4 * alphaBallot - 1)) - (3 * alphaBallot - 1)
    let rhoCritClumpMax : ℝ :=
      ((Real.sqrt 5 - 5) * alphaBallot + 2) / 2
    let onesPrefix : (L : ℕ) → (Fin L → Bool) → ℕ → ℕ :=
      fun L w k => ((Finset.range k).filter (fun i => if h : i < L then w ⟨i, h⟩ else false)).card
    let isStrictBallot : (L : ℕ) → (Fin L → Bool) → Bool :=
      fun L w => (List.range L).all (fun s => decide (2 ^ (s + 1) < 3 ^ onesPrefix L w (s + 1)))
    let count00 : (L : ℕ) → (Fin L → Bool) → ℕ :=
      fun L w =>
        ((Finset.range (L - 1)).filter
          (fun i => if h : i + 1 < L then !w ⟨i, Nat.lt_of_succ_lt h⟩ && !w ⟨i + 1, h⟩ else false)).card
    let count000 : (L : ℕ) → (Fin L → Bool) → ℕ :=
      fun L w =>
        ((Finset.range (L - 2)).filter
          (fun i => if h : i + 2 < L then
            !w ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)⟩ &&
            !w ⟨i + 1, Nat.lt_of_succ_lt h⟩ && !w ⟨i + 2, h⟩
          else false)).card
    let minM : ℕ → ℕ :=
      fun t => ((List.range (t + 2)).find? (fun m => decide (2 ^ t < 3 ^ m))).getD (t + 1)
    (∀ L m k₂ k₃ : ℕ, 1 ≤ L → m < L →
      (Finset.univ.filter (fun w : Fin L → Bool =>
          onesPrefix L w L = m ∧ count00 L w = k₂ ∧ count000 L w = k₃)).card =
        if k₂ = 0 then (if k₃ = 0 then Nat.choose (m + 1) (L - m) else 0)
        else Nat.choose (m + 1) (L - m - k₂) * Nat.choose (L - m - k₂) (k₂ - k₃) *
          Nat.choose (k₂ - 1) k₃) ∧
    ((87700 / 1000000 : ℝ) < rhoCritNo000 ∧ rhoCritNo000 < (87701 / 1000000 : ℝ)) ∧
    ((128076 / 1000000 : ℝ) < rhoCritClumpMax ∧ rhoCritClumpMax < (128077 / 1000000 : ℝ) ∧
      (133 / 100 : ℝ) * rhoCrit < rhoCritClumpMax ∧
      gammaStar2D rhoCritClumpMax rhoCritClumpMax = 0) ∧
    (∀ α : ℝ, 0 ≤ α → α < rhoCritNo000 →
      ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
        let K := Nat.floor (α * (L : ℝ))
        let B_L := Finset.univ.filter (fun w : Fin L → Bool =>
          isStrictBallot L w = true ∧ count000 L w = 0 ∧ count00 L w ≤ K)
        ((B_L.filter (fun w => onesPrefix L w L ≤ minM L + Nat.floor (ε * (L : ℝ)))).card : ℝ) /
          (B_L.card : ℝ) ≤ C * (1 - η) ^ L) ∧
    (∀ α : ℝ, rhoCritNo000 ≤ α → α ≤ 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let K := Nat.floor (α * (L : ℝ))
        let B_L := Finset.univ.filter (fun w : Fin L → Bool =>
          isStrictBallot L w = true ∧ count000 L w = 0 ∧ count00 L w ≤ K)
        c / ((L + 1 : ℝ) ^ 5) ≤
          ((B_L.filter (fun w => onesPrefix L w L = minM L)).card : ℝ) / (B_L.card : ℝ)) ∧
    (rhoCrit < (11 / 100 : ℝ) ∧ 0 < gammaStar2D (11 / 100 : ℝ) (9 / 100 : ℝ) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 2 ≤ L₀ ∧
        ∀ L : ℕ, L₀ ≤ L →
          let W_L := Finset.univ.filter (fun w : Fin L → Bool =>
            isStrictBallot L w = true ∧
              count00 L w ≤ Nat.floor ((11 / 100 : ℝ) * (L : ℝ)) ∧
              Nat.ceil ((9 / 100 : ℝ) * (L : ℝ)) ≤ count000 L w)
          0 < W_L.card ∧
          ((W_L.filter (fun w => onesPrefix L w L ≤ minM L + Nat.floor (ε * (L : ℝ)))).card : ℝ) /
            (W_L.card : ℝ) ≤ C * (1 - η) ^ L) :=
  sol_2d_k00_k000_bridge

/-- **Theorem 10 (Full Tier; `#622`):** Unconditional `0`-axiom alternating-run block-count
Wu-floor exclusion (`R(w) ≤ c log L` for `c ≤ 2 / log(log 3 / log 2)` and `R(w) ≤ K`),
paired with universal even `3`-adic lifting-the-exponent. -/
theorem unconditional_zero_axiom_blockcount_wu_floor_exclusion :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    let parityWord : ℕ → ℕ → Bool := fun x₀ k => decide (shortcut^[k] x₀ % 2 = 1)
    let onesTotal : ℕ → (ℕ → Bool) → ℕ :=
      fun t w => ((Finset.range t).filter (fun i => w i = true)).card
    let isStrictBallot : ℕ → (ℕ → Bool) → Prop :=
      fun L w => ∀ t : ℕ, 1 ≤ t → t ≤ L → 2 ^ t < 3 ^ onesTotal t w
    let altRunCount : ℕ → (ℕ → Bool) → ℕ :=
      fun L w => if L = 0 then 0 else 1 + ((Finset.range (L - 1)).filter (fun t => w (t + 1) ≠ w t)).card
    (∀ r : ℕ, 2 ≤ r → 2 ∣ r → padicValNat 3 (2 ^ r - 1) = 1 + padicValNat 3 r) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      (∀ c : ℝ, c ≤ 2 / Real.log (Real.log 3 / Real.log 2) →
        ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
          3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
          isStrictBallot L (parityWord x₀) →
          ¬ ((altRunCount L (parityWord x₀) : ℝ) ≤ c * Real.log (L : ℝ))) ∧
      (∀ K : ℕ, ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        isStrictBallot L (parityWord x₀) →
        ¬ (altRunCount L (parityWord x₀) ≤ K))) :=
  sol_blockcount_bridge

/-- **Theorem 11 (Full Tier; `#623`/`#624`):** Universal all-`s > 0`, all-`r ≥ 1`, all-`3 ∤ c`
parametric `3`-adic Kirchhoff `r`-step rank-`1` nilpotency, odd-`c` conjugacy, unconditional `s = 1`
`L^2`/`L^p`/Orlicz bounds across every `3 ∤ c`, and sharp Kakutani singularity threshold
`s_sing = log_2(3 / 2)`. -/
theorem parametric_three_adic_kirchhoff_nilpotency_and_kakutani_threshold :
    let intMod3 : ℕ → ℤ → ℕ := fun r n => (n % ((3 : ℤ) ^ r)).toNat
    let mulMod3 : ℤ → ℕ → ℕ → ℕ := fun c r y => intMod3 r (c * (y : ℤ))
    let coprimeClasses : ℕ → Finset ℕ := fun r => (Finset.range (3 ^ r)).filter (fun x => x % 3 ≠ 0)
    let coprimeMean : ℕ → (ℕ → ℝ) → ℝ :=
      fun r f => (∑ x ∈ coprimeClasses r, f x) / ((coprimeClasses r).card : ℝ)
    let stepW : ℝ → ℕ → ℕ → ℝ :=
      fun s P a => (3 : ℝ) ^ s * (2 : ℝ) ^ (s * ((P - a : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1)
    let K_param : ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun c s r f y =>
        let Q : ℤ := (3 : ℤ) ^ r
        let P : ℕ := 2 * 3 ^ r
        let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
        (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, ∑ a ∈ Finset.Icc 1 P,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % 3 = 0 ∧ (intMod3 r (num / 3)) % 3 ≠ 0 then
            stepW s P a * f (intMod3 r (num / 3))
          else 0
    let lam3 : ℝ → ℝ := fun s => (3 : ℝ) ^ (s - 1) / ((2 : ℝ) ^ s - 1)
    let h_param : ℤ → ℝ → ℕ → ℕ → ℝ :=
      fun c s r y => (lam3 s)⁻¹ ^ r * ((K_param c s r)^[r] (fun _ => 1) y)
    let sSing : ℝ := Real.log (3 / 2) / Real.log 2
    (∀ (c : ℤ) (s : ℝ) (r : ℕ), 0 < s → 1 ≤ r → c % 3 ≠ 0 → ∀ (f : ℕ → ℝ) (y : ℕ),
      ((K_param c s r)^[r] f) y = (lam3 s) ^ r * h_param c s r y * coprimeMean r f ∧
      K_param c s r (h_param c s r) y = lam3 s * h_param c s r y ∧
      h_param c s r (mulMod3 c r y) = h_param 1 s r y) ∧
    ((∃ C_L2 : ℝ, 0 < C_L2 ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
        coprimeMean r (fun y => (h_param c 1 r y) ^ 2) ≤ C_L2 * ((r + 1 : ℕ) : ℝ) ^ 5) ∧
     (∀ {p : ℝ}, 1 < p → p < 2 → ∃ C_p : ℝ, 0 < C_p ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
        coprimeMean r (fun y => (h_param c 1 r y) ^ p) ≤ C_p) ∧
     (∃ C_orl : ℝ, 0 < C_orl ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
        coprimeMean r (fun y => h_param c 1 r y * Real.log (max (h_param c 1 r y) 1)) ≤ C_orl)) ∧
    (3 * (1 - (2 : ℝ) ^ (-sSing)) = 1 ∧
     ∀ (c : ℤ) (s : ℝ), sSing < s → c % 3 ≠ 0 → ∀ M : ℝ,
       ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ coprimeClasses r, M ≤ h_param c s r y) :=
  sol_parametric_kirchhoff_bridge

/-- **Theorem 12 (Full Tier; `#625`):** Universal all-odd-prime `p ≥ 3` backward Kirchhoff
`r`-step rank-`1` nilpotency (`λ_p(s) = p^(s - 1) / (2^s - 1)`) and `p ∤ c` conjugacy,
positivity vs. dead-coset dichotomy (`p = 3, 5` strictly positive vs. `p = 7` vanishing on
`{3, 5, 6}` while remaining rank `1`), and critical-slope dichotomy (`p = 3` vs. `∀ p ≥ 5`). -/
theorem general_prime_kirchhoff_nilpotency_dead_cosets_and_slope_dichotomy :
    let intModP : ℕ → ℕ → ℤ → ℕ := fun p r n => (n % ((p : ℤ) ^ r)).toNat
    let mulModP : ℕ → ℤ → ℕ → ℕ → ℕ := fun p c r y => intModP p r (c * (y : ℤ))
    let pClasses : ℕ → ℕ → Finset ℕ := fun p r => (Finset.range (p ^ r)).filter (fun x => x % p ≠ 0)
    let pMean : ℕ → ℕ → (ℕ → ℝ) → ℝ :=
      fun p r f => (∑ x ∈ pClasses p r, f x) / ((pClasses p r).card : ℝ)
    let pStepW : ℕ → ℝ → ℕ → ℕ → ℝ :=
      fun p s P a => (p : ℝ) ^ s * (2 : ℝ) ^ (s * ((P - a : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1)
    let K_prime : ℕ → ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s r f y =>
        let Q : ℤ := (p : ℤ) ^ r
        let P : ℕ := (p - 1) * p ^ r
        let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
        (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, ∑ a ∈ Finset.Icc 1 P,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % (p : ℤ) = 0 ∧ (intModP p r (num / (p : ℤ))) % p ≠ 0 then
            pStepW p s P a * f (intModP p r (num / (p : ℤ)))
          else 0
    let lamP : ℕ → ℝ → ℝ := fun p s => (p : ℝ) ^ (s - 1) / ((2 : ℝ) ^ s - 1)
    let h_prime : ℕ → ℤ → ℝ → ℕ → ℕ → ℝ :=
      fun p c s r y => (lamP p s)⁻¹ ^ r * ((K_prime p c s r)^[r] (fun _ => 1) y)
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (c : ℤ) (s : ℝ) (r : ℕ),
      0 < s → 1 ≤ r → c % (p : ℤ) ≠ 0 → ∀ (f : ℕ → ℝ) (y : ℕ),
        ((K_prime p c s r)^[r] f) y = (lamP p s) ^ r * h_prime p c s r y * pMean p r f ∧
        h_prime p c s r (mulModP p c r y) = h_prime p 1 s r y) ∧
    (∀ (s : ℝ), 0 < s →
      (∀ y ∈ pClasses 3 1, 0 < h_prime 3 1 s 1 y) ∧
      (∀ y ∈ pClasses 5 1, 0 < h_prime 5 1 s 1 y) ∧
      (∀ y ∈ ({1, 2, 4} : Finset ℕ), 0 < h_prime 7 1 s 1 y) ∧
      (∀ y ∈ ({3, 5, 6} : Finset ℕ), h_prime 7 1 s 1 y = 0)) ∧
    ((lamP 3 1 = 1 ∧
        (∀ s : ℝ, 0 < s → s < 1 → 1 < lamP 3 s) ∧
        (∀ s : ℝ, 1 < s → s < 2 → lamP 3 s < 1) ∧
        (∀ s : ℝ, 2 < s → 1 < lamP 3 s)) ∧
     (∀ p : ℕ, 5 ≤ p →
        lamP p 1 = 1 ∧
        ∃ sStar : ℝ, 0 < sStar ∧ sStar < 1 ∧ lamP p sStar = 1 ∧
          (∀ s : ℝ, 0 < s → s < sStar → 1 < lamP p s) ∧
          (∀ s : ℝ, sStar < s → s < 1 → lamP p s < 1)) ∧
     (1 < lamP 5 (1 / 2) ∧ lamP 5 (2 / 3) < 1)) := by
  obtain ⟨_, hnilp, hpos, hslope, _⟩ :=
    CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore.general_prime_kirchhoff_universal_nilpotency_dead_cosets_and_slope_dichotomy_core
  exact ⟨hnilp, hpos, hslope⟩

/-- **Theorem 13 (Full Tier; `#626`):** Universal truncated `0^A`-free subshift `3`-adic
Kirchhoff operator `r`-step rank-`1` nilpotency (`λ_3^{(A)}(s) = 3^(s - 1)(1 - 2^(-sA))/(2^s - 1)`),
odd-`c` conjugacy, and sharp volume-obstruction dichotomy (`A ∈ {1, 2, 3}` strictly `< 1` on
`(0, 1]` vs. `∀ A ≥ 4` unique root `s_*(A) ∈ (0, 1)` with `3/5 < s_*(4) < 2/3` and `s_*(A) → 1`). -/
theorem truncated_subshift_kirchhoff_nilpotency_and_volume_obstruction :
    let intMod3 : ℕ → ℤ → ℕ := fun r n => (n % ((3 : ℤ) ^ r)).toNat
    let mulMod3 : ℤ → ℕ → ℕ → ℕ := fun c r y => intMod3 r (c * (y : ℤ))
    let coprimeClasses : ℕ → Finset ℕ := fun r => (Finset.range (3 ^ r)).filter (fun x => x % 3 ≠ 0)
    let coprimeMean : ℕ → (ℕ → ℝ) → ℝ :=
      fun r f => (∑ x ∈ coprimeClasses r, f x) / ((coprimeClasses r).card : ℝ)
    let tStepW : ℝ → ℕ → ℝ := fun s a => (3 : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a : ℝ)))
    let K_trunc : ℤ → ℝ → ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun c s A r f y =>
        let Q : ℤ := (3 : ℤ) ^ r
        let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
        (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, ∑ a ∈ Finset.Icc 1 A,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % 3 = 0 ∧ (intMod3 r (num / 3)) % 3 ≠ 0 then
            tStepW s a * f (intMod3 r (num / 3))
          else 0
    let lamTrunc : ℕ → ℝ → ℝ :=
      fun A s => (3 : ℝ) ^ (s - 1) * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / ((2 : ℝ) ^ s - 1)
    let h_trunc : ℤ → ℝ → ℕ → ℕ → ℕ → ℝ :=
      fun c s A r y => (lamTrunc A s)⁻¹ ^ r * ((K_trunc c s A r)^[r] (fun _ => 1) y)
    (∀ (A : ℕ) (s : ℝ), 0 < s →
      lamTrunc A 1 = 1 - (2 : ℝ) ^ (-(A : ℝ)) ∧
      Filter.Tendsto (fun n : ℕ => lamTrunc n s) Filter.atTop (nhds ((3 : ℝ) ^ (s - 1) / ((2 : ℝ) ^ s - 1)))) ∧
    (∀ (c : ℤ) (s : ℝ) (A r : ℕ), 1 ≤ A → 0 < s → 1 ≤ r → c % 3 ≠ 0 → ∀ (f : ℕ → ℝ) (y : ℕ),
      ((K_trunc c s A r)^[r] f) y = (lamTrunc A s) ^ r * h_trunc c s A r y * coprimeMean r f ∧
      h_trunc c s A r (mulMod3 c r y) = h_trunc 1 s A r y) ∧
    ((∀ A ∈ ({1, 2, 3} : Finset ℕ), ∀ s : ℝ, 0 < s → s ≤ 1 → lamTrunc A s < 1) ∧
     (∀ A : ℕ, 4 ≤ A → ∃! sStar : ℝ, sStar ∈ Set.Ioo (0 : ℝ) 1 ∧ lamTrunc A sStar = 1 ∧
       (∀ s ∈ Set.Ioo (0 : ℝ) sStar, 1 < lamTrunc A s) ∧
       (∀ s ∈ Set.Ioc sStar 1, lamTrunc A s < 1)) ∧
     (1 < lamTrunc 4 (3 / 5) ∧ lamTrunc 4 (2 / 3) < 1) ∧
     (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ A₀ : ℕ, 4 ≤ A₀ ∧ ∀ A : ℕ, A₀ ≤ A →
       ∀ sStar ∈ Set.Ioo (0 : ℝ) 1, lamTrunc A sStar = 1 → 1 - ε < sStar)) := by
  obtain ⟨heig, htend, hnilp, _, _, hdich, _⟩ :=
    CollatzAnalytic.TruncatedSubshiftKirchhoffCore.truncated_subshift_kirchhoff_nilpotency_and_volume_obstruction_core
  refine ⟨fun A s hs => ⟨(heig A s hs).2.1, htend s hs⟩, ?_, hdich⟩
  intro c s A r hA hs hr hc f y
  obtain ⟨h1, _, h3⟩ := hnilp c s A r hA hs hr hc f y
  exact ⟨h1, h3⟩

/-- **Theorem 14 (Full Tier; `#627`):** Universal all-odd-prime `p ≥ 3`, all-`A ≥ 1`, all-`r ≥ 1`,
all-`s > 0`, all-`p ∤ c` truncated `0^A`-free Kirchhoff operator `r`-step rank-`1` nilpotency,
`p ∤ c` conjugacy, double dead-coset examples (`p = 3, 5, 7`), and prime-subshift critical-exponent
dichotomy (`A ≤ p` strictly `< 1` on `(0, 1]` vs. `A ≥ p + 1` unique root `s_*(p, A) ∈ (0, 1)` with
`1 / 4 < s_*(5, 6) < 1 / 3`). -/
theorem general_prime_truncated_subshift_kirchhoff_dichotomy :
    let intModP : ℕ → ℕ → ℤ → ℕ := fun p r n => (n % ((p : ℤ) ^ r)).toNat
    let mulModP : ℕ → ℤ → ℕ → ℕ → ℕ := fun p c r y => intModP p r (c * (y : ℤ))
    let pClasses : ℕ → ℕ → Finset ℕ := fun p r => (Finset.range (p ^ r)).filter (fun x => x % p ≠ 0)
    let pMean : ℕ → ℕ → (ℕ → ℝ) → ℝ :=
      fun p r f => (∑ x ∈ pClasses p r, f x) / ((pClasses p r).card : ℝ)
    let pTStepW : ℕ → ℝ → ℕ → ℝ := fun p s a => (p : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a : ℝ)))
    let K_truncP : ℕ → ℤ → ℝ → ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s A r f y =>
        let Q : ℤ := (p : ℤ) ^ r
        let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
        (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, ∑ a ∈ Finset.Icc 1 A,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % (p : ℤ) = 0 ∧ (intModP p r (num / (p : ℤ))) % p ≠ 0 then
            pTStepW p s a * f (intModP p r (num / (p : ℤ)))
          else 0
    let lamTruncP : ℕ → ℕ → ℝ → ℝ :=
      fun p A s => (p : ℝ) ^ (s - 1) * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / ((2 : ℝ) ^ s - 1)
    let h_truncP : ℕ → ℤ → ℝ → ℕ → ℕ → ℕ → ℝ :=
      fun p c s A r y => (lamTruncP p A s)⁻¹ ^ r * ((K_truncP p c s A r)^[r] (fun _ => 1) y)
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (c : ℤ) (s : ℝ) (A r : ℕ),
      1 ≤ A → 0 < s → 1 ≤ r → c % (p : ℤ) ≠ 0 → ∀ (f : ℕ → ℝ) (y : ℕ),
        ((K_truncP p c s A r)^[r] f) y =
          (lamTruncP p A s) ^ r * h_truncP p c s A r y * pMean p r f ∧
        h_truncP p c s A r (mulModP p c r y) = h_truncP p 1 s A r y) ∧
    ((∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ A : ℕ, 1 ≤ A → A ≤ p →
        ∀ s : ℝ, 0 < s → s ≤ 1 → lamTruncP p A s < 1) ∧
     (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ A : ℕ, p + 1 ≤ A →
        ∃! sStar : ℝ, sStar ∈ Set.Ioo (0 : ℝ) 1 ∧ lamTruncP p A sStar = 1 ∧
          (∀ s ∈ Set.Ioo (0 : ℝ) sStar, 1 < lamTruncP p A s) ∧
          (∀ s ∈ Set.Ioc sStar 1, lamTruncP p A s < 1)) ∧
     (1 < lamTruncP 5 6 (1 / 4) ∧ lamTruncP 5 6 (1 / 3) < 1)) ∧
    (∀ s : ℝ, 0 < s →
      (0 < h_truncP 3 1 s 1 1 2 ∧ h_truncP 3 1 s 1 1 1 = 0) ∧
      ((∀ y ∈ ({3, 4} : Finset ℕ), 0 < h_truncP 5 1 s 2 1 y) ∧
        (∀ y ∈ ({1, 2} : Finset ℕ), h_truncP 5 1 s 2 1 y = 0)) ∧
      (∀ A : ℕ, 1 ≤ A → ∀ y ∈ ({3, 5, 6} : Finset ℕ), h_truncP 7 1 s A 1 y = 0)) := by
  obtain ⟨_, _, hnilp, _, _, _, hdich, hdead, _, _⟩ :=
    CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore.general_prime_truncated_subshift_kirchhoff_nilpotency_dead_cosets_and_dichotomy_core
  refine ⟨fun p hp hp2 c s A r hA hs hr hc f y => ?_, hdich, hdead⟩
  obtain ⟨h1, _, h3⟩ := hnilp p hp hp2 c s A r hA hs hr hc f y
  exact ⟨h1, h3⟩

/-- **Theorem 15 (Full Tier; `#628`):** Universal all-odd-prime `p ≥ 3`, all-`A ≥ 1`, all-`r ≥ 1`,
all-`s > 0`, all-`p ∤ c` Kakutani corner-factor dichotomy (`s_sing(p) = log(p / (p - 1)) / log 2`,
truncated `A ≤ p` vs. `A ≥ p + 1` threshold converging to `s_sing(p)`, exact `A = 1` Dirac lower
bound `(p - 1) * p^(r - 1)`), moment-phase identity `Φ_{p, A}(s, q) = λ_p^{(A)}(s q) / λ_p^{(A)}(s)^q`,
and `∀ p ≥ 5, ∀ s > 1, 1 < λ_p(s)`. -/
theorem general_prime_kakutani_corner_dichotomy_and_moment_phase :
    let intModP : ℕ → ℕ → ℤ → ℕ := fun p r n => (n % ((p : ℤ) ^ r)).toNat
    let pClasses : ℕ → ℕ → Finset ℕ := fun p r => (Finset.range (p ^ r)).filter (fun x => x % p ≠ 0)
    let pStepW : ℕ → ℝ → ℕ → ℕ → ℝ :=
      fun p s P a => (p : ℝ) ^ s * (2 : ℝ) ^ (s * ((P - a : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1)
    let pTStepW : ℕ → ℝ → ℕ → ℝ := fun p s a => (p : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a : ℝ)))
    let K_prime : ℕ → ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s r f y =>
        let Q : ℤ := (p : ℤ) ^ r
        let P : ℕ := (p - 1) * p ^ r
        let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
        (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, ∑ a ∈ Finset.Icc 1 P,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % (p : ℤ) = 0 ∧ (intModP p r (num / (p : ℤ))) % p ≠ 0 then
            pStepW p s P a * f (intModP p r (num / (p : ℤ)))
          else 0
    let K_truncP : ℕ → ℤ → ℝ → ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s A r f y =>
        let Q : ℤ := (p : ℤ) ^ r
        let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
        (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, ∑ a ∈ Finset.Icc 1 A,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % (p : ℤ) = 0 ∧ (intModP p r (num / (p : ℤ))) % p ≠ 0 then
            pTStepW p s a * f (intModP p r (num / (p : ℤ)))
          else 0
    let lamP : ℕ → ℝ → ℝ := fun p s => (p : ℝ) ^ (s - 1) / ((2 : ℝ) ^ s - 1)
    let lamTruncP : ℕ → ℕ → ℝ → ℝ :=
      fun p A s => (p : ℝ) ^ (s - 1) * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / ((2 : ℝ) ^ s - 1)
    let h_prime : ℕ → ℤ → ℝ → ℕ → ℕ → ℝ :=
      fun p c s r y => (lamP p s)⁻¹ ^ r * ((K_prime p c s r)^[r] (fun _ => 1) y)
    let h_truncP : ℕ → ℤ → ℝ → ℕ → ℕ → ℕ → ℝ :=
      fun p c s A r y => (lamTruncP p A s)⁻¹ ^ r * ((K_truncP p c s A r)^[r] (fun _ => 1) y)
    let sSingP : ℕ → ℝ := fun p => Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2
    let alphaP : ℕ → ℝ → ℝ := fun p s => (p : ℝ) * (1 - (2 : ℝ) ^ (-s))
    let alphaTruncP : ℕ → ℕ → ℝ → ℝ :=
      fun p A s => (p : ℝ) * (1 - (2 : ℝ) ^ (-s)) / (1 - (2 : ℝ) ^ (-(s * (A : ℝ))))
    let momentTruncP : ℕ → ℕ → ℝ → ℝ → ℝ := fun p A s q =>
      let Z : ℝ := (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / ((2 : ℝ) ^ s - 1)
      (p : ℝ) ^ (q - 1) * ∑ a ∈ Finset.Icc 1 A, ((2 : ℝ) ^ (-(s * (a : ℝ))) / Z) ^ q
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 →
      0 < sSingP p ∧
      (∀ s : ℝ, 1 < alphaP p s ↔ sSingP p < s) ∧
      alphaP p (sSingP p) = 1 ∧
      (∀ (c : ℤ) (s : ℝ), sSingP p < s → c % (p : ℤ) ≠ 0 → ∀ M : ℝ,
        ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ pClasses p r, M ≤ h_prime p c s r y)) ∧
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 →
      (∀ A : ℕ, 1 ≤ A → A ≤ p → ∀ (c : ℤ) (s : ℝ), 0 < s → c % (p : ℤ) ≠ 0 →
        1 < alphaTruncP p A s ∧
        (∀ M : ℝ, ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ pClasses p r, M ≤ h_truncP p c s A r y)) ∧
      (∀ A : ℕ, p + 1 ≤ A →
        ∃! sSing : ℝ, sSing ∈ Set.Ioo (0 : ℝ) (sSingP p) ∧ alphaTruncP p A sSing = 1 ∧
          (∀ s : ℝ, 0 < s → s < sSing → alphaTruncP p A s < 1) ∧
          (∀ s : ℝ, sSing < s → 1 < alphaTruncP p A s ∧
            ∀ (c : ℤ), c % (p : ℤ) ≠ 0 → ∀ M : ℝ,
              ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ pClasses p r, M ≤ h_truncP p c s A r y)) ∧
      (∀ (s : ℝ) (r : ℕ), 0 < s → 1 ≤ r →
        ∃ y ∈ pClasses p r, ((p - 1 : ℝ) * (p : ℝ) ^ (r - 1)) ≤ h_truncP p 1 s 1 r y)) ∧
    ((∀ (p A : ℕ), Nat.Prime p → 1 ≤ A → ∀ (s q : ℝ), 0 < s → 0 < q →
        momentTruncP p A s q = lamTruncP p A (s * q) / (lamTruncP p A s) ^ q) ∧
     (∀ (p : ℕ), 5 ≤ p → ∀ (s : ℝ), 1 < s → 1 < lamP p s)) := by
  obtain ⟨hfp, huntr, htr, hmom, _⟩ :=
    CollatzAnalytic.GeneralPrimeKakutaniCornerCore.general_prime_kakutani_corner_dichotomy_and_moment_phase_core
  refine ⟨huntr, fun p hp hp2 => ?_, hmom⟩
  obtain ⟨hsub, hsup, _, hdirac⟩ := htr p hp hp2
  exact ⟨hsub, hsup, fun s r hs hr =>
    ⟨CollatzAnalytic.GeneralPrimeKakutaniCornerBase.primeCornerFixedPoint p r,
     (hfp p hp hp2 r hr).1, hdirac s r hs hr⟩⟩

/-- **Theorem 16 (Full Tier; `#629`):** Universal all-odd-prime `p ≥ 3` macro-chain resolvent
polynomial `R = (I - A_{p, r}^{(c)}(s))⁻¹`, Sherman-Morrison macro eigenvalue and amplification
law `μ_p(s) - 1 = (λ_p(s) - 1) / (1 - α_p(s))`, `r`-step rank-`1` nilpotency, `p ∤ c` conjugacy,
`s = 1` stationary-weight invariance, ascending `a = 1` chain endpoint lock, and `1`-circuit
Diophantine law. -/
theorem macro_chain_resolvent_sherman_morrison_and_endpoint_lock :
    let intModP : ℕ → ℕ → ℤ → ℕ := fun p r n => (n % ((p : ℤ) ^ r)).toNat
    let mulModP : ℕ → ℤ → ℕ → ℕ → ℕ := fun p c r y => intModP p r (c * (y : ℤ))
    let pClasses : ℕ → ℕ → Finset ℕ := fun p r => (Finset.range (p ^ r)).filter (fun x => x % p ≠ 0)
    let pMean : ℕ → ℕ → (ℕ → ℝ) → ℝ :=
      fun p r f => (∑ x ∈ pClasses p r, f x) / ((pClasses p r).card : ℝ)
    let pStepW : ℕ → ℝ → ℕ → ℕ → ℝ :=
      fun p s P a => (p : ℝ) ^ s * (2 : ℝ) ^ (s * ((P - a : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1)
    let pTStepW : ℕ → ℝ → ℕ → ℝ := fun p s a => (p : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a : ℝ)))
    let K_prime : ℕ → ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s r f y =>
        let Q : ℤ := (p : ℤ) ^ r
        let P : ℕ := (p - 1) * p ^ r
        let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
        (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, ∑ a ∈ Finset.Icc 1 P,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % (p : ℤ) = 0 ∧ (intModP p r (num / (p : ℤ))) % p ≠ 0 then
            pStepW p s P a * f (intModP p r (num / (p : ℤ)))
          else 0
    let A_chain : ℕ → ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s r f y =>
        let Q : ℤ := (p : ℤ) ^ r
        let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
        (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, ∑ a ∈ Finset.Icc 1 1,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % (p : ℤ) = 0 ∧ (intModP p r (num / (p : ℤ))) % p ≠ 0 then
            pTStepW p s a * f (intModP p r (num / (p : ℤ)))
          else 0
    let alphaChain : ℕ → ℝ → ℝ := fun p s => (p : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-s)
    let D_drop : ℕ → ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s r f y => K_prime p c s r f y - A_chain p c s r f y
    let R_chain : ℕ → ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s r f y =>
        (∑ k ∈ Finset.range r, ((A_chain p c s r)^[k] f) y) +
          (1 - alphaChain p s)⁻¹ * ((A_chain p c s r)^[r] f) y
    let M_macro : ℕ → ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s r f y => R_chain p c s r (D_drop p c s r f) y
    let lamP : ℕ → ℝ → ℝ := fun p s => (p : ℝ) ^ (s - 1) / ((2 : ℝ) ^ s - 1)
    let muMacro : ℕ → ℝ → ℝ :=
      fun p s => (lamP p s - alphaChain p s) / (1 - alphaChain p s)
    let h_prime : ℕ → ℤ → ℝ → ℕ → ℕ → ℝ :=
      fun p c s r y => (lamP p s)⁻¹ ^ r * ((K_prime p c s r)^[r] (fun _ => 1) y)
    let h_macro : ℕ → ℤ → ℝ → ℕ → ℕ → ℝ :=
      fun p c s r y => (muMacro p s)⁻¹ ^ r * ((M_macro p c s r)^[r] (fun _ => 1) y)
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (c : ℤ), c % (p : ℤ) ≠ 0 →
      ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ (r : ℕ), 1 ≤ r →
      (∀ f y,
        R_chain p c s r f y - A_chain p c s r (R_chain p c s r f) y = f y ∧
        R_chain p c s r (fun x => f x - A_chain p c s r f x) y = f y) ∧
      muMacro p s =
        (p : ℝ) ^ (s - 1) / (((2 : ℝ) ^ s - (p : ℝ) ^ (s - 1)) * ((2 : ℝ) ^ s - 1)) ∧
      muMacro p s - 1 = (lamP p s - 1) / (1 - alphaChain p s) ∧
      (∀ f y,
        ((M_macro p c s r)^[r] f) y =
          (muMacro p s) ^ r * h_macro p c s r y * pMean p r f) ∧
      (∀ y, h_macro p c s r (mulModP p c r y) = h_macro p 1 s r y) ∧
      (∀ y, M_macro p c 1 r (h_prime p c 1 r) y = h_prime p c 1 r y)) ∧
    (∀ (a c : ℤ) (x : ℕ → ℤ) (L : ℕ),
      (∀ k, k < L → a * x k + c = 2 * x (k + 1)) →
      (2 : ℤ) ^ L * ((a - 2) * x L + c) = a ^ L * ((a - 2) * x 0 + c)) ∧
    (∀ (c q x_first x_last : ℤ) (L a : ℕ), 1 ≤ a →
      x_first + c = (2 : ℤ) ^ (L + 1) * q →
      (2 : ℤ) ^ L * (x_last + c) = (3 : ℤ) ^ L * (x_first + c) →
      3 * x_last + c = (2 : ℤ) ^ a * x_first →
      q * ((2 : ℤ) ^ (L + a) - (3 : ℤ) ^ (L + 1)) = c * ((2 : ℤ) ^ (a - 1) - 1)) := by
  obtain ⟨h1, h2, h3, _⟩ :=
    CollatzAnalytic.MacroChainResolventKirchhoffCore.macro_chain_resolvent_kirchhoff_sherman_morrison_and_endpoint_lock_core
  exact ⟨h1, h2, h3⟩

/-- **Theorem 17 (Full Tier; `#630`):** Universal all-odd-prime `p ≥ 3` non-commutative signed-weight
Syracuse step algebra (inhomogeneous `r`-fold rank-`≤ 1` collapse, right-scalar absorption,
`(r + 1)`-nilpotent zero-mean ideal), arbitrary-threshold `0^A`-free subshift resolvent and
Sherman-Morrison macro operator, universal pointwise sub-eigenvector Bellman amplification,
constant-valuation `v` endpoint lock, `00`-free alternating-centre `±2c` block-pair dual identities,
and all-`M` `(1^1, 2^M)` positive `3x + 1` cycle exclusion. -/
theorem syracuse_step_algebra_subshift_resolvent_and_alt_centre_chain :
    let intModP : ℕ → ℕ → ℤ → ℕ := fun p r n => (n % ((p : ℤ) ^ r)).toNat
    let pClasses : ℕ → ℕ → Finset ℕ := fun p r => (Finset.range (p ^ r)).filter (fun x => x % p ≠ 0)
    let pMean : ℕ → ℕ → (ℕ → ℝ) → ℝ :=
      fun p r f => (∑ x ∈ pClasses p r, f x) / ((pClasses p r).card : ℝ)
    let pStepW : ℕ → ℝ → ℕ → ℕ → ℝ :=
      fun p s P a => (p : ℝ) ^ s * (2 : ℝ) ^ (s * ((P - a : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1)
    let pTStepW : ℕ → ℝ → ℕ → ℝ := fun p s a => (p : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a : ℝ)))
    let K_prime : ℕ → ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s r f y =>
        let Q : ℤ := (p : ℤ) ^ r
        let P : ℕ := (p - 1) * p ^ r
        let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
        (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, ∑ a ∈ Finset.Icc 1 P,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % (p : ℤ) = 0 ∧ (intModP p r (num / (p : ℤ))) % p ≠ 0 then
            pStepW p s P a * f (intModP p r (num / (p : ℤ)))
          else 0
    let K_truncP : ℕ → ℤ → ℝ → ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s A r f y =>
        let Q : ℤ := (p : ℤ) ^ r
        let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
        (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, ∑ a ∈ Finset.Icc 1 A,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % (p : ℤ) = 0 ∧ (intModP p r (num / (p : ℤ))) % p ≠ 0 then
            pTStepW p s a * f (intModP p r (num / (p : ℤ)))
          else 0
    let lamP : ℕ → ℝ → ℝ := fun p s => (p : ℝ) ^ (s - 1) / ((2 : ℝ) ^ s - 1)
    let lamTruncP : ℕ → ℕ → ℝ → ℝ :=
      fun p A s => (p : ℝ) ^ (s - 1) * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / ((2 : ℝ) ^ s - 1)
    let h_prime : ℕ → ℤ → ℝ → ℕ → ℕ → ℝ :=
      fun p c s r y => (lamP p s)⁻¹ ^ r * ((K_prime p c s r)^[r] (fun _ => 1) y)
    let S_single : ℕ → ℤ → ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c r a f y =>
        ((2 : ℝ) ^ a / (p : ℝ)) * (K_truncP p c 1 a r f y - K_truncP p c 1 (a - 1) r f y)
    let W_step : ℕ → ℤ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c A r w f y => ∑ a ∈ Finset.Icc 1 A, w a * S_single p c r a f y
    let W_mean : ℕ → ℕ → (ℕ → ℝ) → ℝ :=
      fun p A w => (1 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 A, w a
    let chainComp : ℕ → ℤ → ℕ → (ℕ → ℕ) → (ℕ → ℕ → ℝ) → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c r As W k =>
        Nat.rec (motive := fun _ => (ℕ → ℝ) → ℕ → ℝ) (fun f => f)
          (fun j ih f => W_step p c (As j) r (W j) (ih f)) k
    let R_sub : ℕ → ℤ → ℝ → ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s A r f y =>
        (∑ k ∈ Finset.range r, ((K_truncP p c s A r)^[k] f) y) +
          (1 - lamTruncP p A s)⁻¹ * ((K_truncP p c s A r)^[r] f) y
    let D_sub : ℕ → ℤ → ℝ → ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s A r f y => K_prime p c s r f y - K_truncP p c s A r f y
    let M_sub : ℕ → ℤ → ℝ → ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s A r f y => R_sub p c s A r (D_sub p c s A r f) y
    let muSub : ℕ → ℕ → ℝ → ℝ :=
      fun p A s => (lamP p s - lamTruncP p A s) / (1 - lamTruncP p A s)
    let h_sub : ℕ → ℤ → ℝ → ℕ → ℕ → ℕ → ℝ :=
      fun p c s A r y => (muSub p A s)⁻¹ ^ r * ((M_sub p c s A r)^[r] (fun _ => 1) y)
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (c : ℤ), c % (p : ℤ) ≠ 0 →
      ∀ (r : ℕ), 1 ≤ r → ∀ (As : ℕ → ℕ) (W : ℕ → ℕ → ℝ) (A₀ : ℕ) (w₀ f : ℕ → ℝ) (y : ℕ),
      chainComp p c r As W r f y =
        chainComp p c r As W r (fun _ => 1) y * pMean p r f ∧
      chainComp p c r As W r (W_step p c A₀ r w₀ f) y =
        W_mean p A₀ w₀ * chainComp p c r As W r f y ∧
      (W_mean p A₀ w₀ = 0 → ((W_step p c A₀ r w₀)^[r + 1] f) y = 0)) ∧
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (c : ℤ), c % (p : ℤ) ≠ 0 →
      ∀ (A : ℕ), 1 ≤ A → ∀ (r : ℕ), 1 ≤ r → ∀ (s : ℝ), 0 < s →
      lamTruncP p A s < 1 →
      (∀ f y,
        R_sub p c s A r f y - K_truncP p c s A r (R_sub p c s A r f) y = f y ∧
        R_sub p c s A r (fun x => f x - K_truncP p c s A r f x) y = f y) ∧
      muSub p A s - 1 = (lamP p s - 1) / (1 - lamTruncP p A s) ∧
      (∀ f y,
        ((M_sub p c s A r)^[r] f) y =
          (muSub p A s) ^ r * h_sub p c s A r y * pMean p r f) ∧
      (∀ y, M_sub p c 1 A r (h_prime p c 1 r) y = h_prime p c 1 r y) ∧
      (∀ (ρ : ℝ) (v d : ℕ → ℝ), (∀ x, 0 ≤ v x) → ρ ≤ 1 →
        (∀ x, K_truncP p c s A r v x + d x ≤ ρ * v x) →
        ∀ y, R_sub p c s A r d y ≤ ρ * v y)) ∧
    (∀ (a c : ℤ) (v L : ℕ) (x : ℕ → ℤ),
      (∀ k < L, a * x k + c = (2 : ℤ) ^ v * x (k + 1)) →
      (2 : ℤ) ^ (v * L) * ((a - (2 : ℤ) ^ v) * x L + c) =
        a ^ L * ((a - (2 : ℤ) ^ v) * x 0 + c)) ∧
    (∀ (c x0 xMid x1 : ℤ) (L M : ℕ),
      (2 : ℤ) ^ L * (xMid + c) = (3 : ℤ) ^ L * (x0 + c) →
      (4 : ℤ) ^ M * (x1 - c) = (3 : ℤ) ^ M * (xMid - c) →
      (2 : ℤ) ^ (L + 2 * M) * (x1 + c) =
        (3 : ℤ) ^ (L + M) * (x0 + c) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) ∧
      (2 : ℤ) ^ (L + 2 * M) * (x1 - c) =
        (3 : ℤ) ^ (L + M) * (x0 - c) + 2 * c * (3 : ℤ) ^ M * ((3 : ℤ) ^ L - (2 : ℤ) ^ L)) ∧
    (∀ (M : ℕ) (x0 : ℤ), 1 ≤ M → 1 ≤ x0 →
      (2 : ℤ) ^ (1 + 2 * M) * (x0 + 1) ≠
        (3 : ℤ) ^ (1 + M) * (x0 + 1) + 2 * (1 : ℤ) * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) := by
  obtain ⟨_, h2, h3, h4, h5⟩ :=
    CollatzAnalytic.SyracuseStepAlgebraAndAltCentreChainCore.syracuse_step_algebra_subshift_resolvent_and_alt_centre_chain_core
  exact ⟨fun p hp hp2 c hc r hr As W A₀ w₀ f y =>
    sol_step_algebra_first_part p hp hp2 c hc r hr As W A₀ w₀ f y, h2, h3, h4, h5⟩

/-- **Theorem 18 (Full Tier; `#631`):** Infinite-horizon `d`-periodic multiplier Kirchhoff algebra
(`r`-step rank-`≤ 1` collapse, degree-`r` resolvent, and strict root-of-unity halving-time
contraction `1 / (5 - 4 cos(2 π k / d)) < 1` with alternating-parity `-1 / 3`), composite-modulus
cross-prime Kirchhoff collapse and unique uniform mod-`q` equilibrium (vs. Foil-3 split),
`00`-free `{2, 3}`-Pillai dual divisibility lock, all-`L` `(1^L, 2^1)` and all-`M` `(1^2, 2^M)`
positive `3x + 1` exclusions, and inductive `k`-pair block-Horner telescoping identity. -/
theorem periodic_cross_prime_kirchhoff_and_multi_pair_pillai :
    let intModP : ℕ → ℕ → ℤ → ℕ := fun p r n => (n % ((p : ℤ) ^ r)).toNat
    let pClasses : ℕ → ℕ → Finset ℕ := fun p r => (Finset.range (p ^ r)).filter (fun x => x % p ≠ 0)
    let pMean : ℕ → ℕ → (ℕ → ℝ) → ℝ :=
      fun p r f => (∑ x ∈ pClasses p r, f x) / ((pClasses p r).card : ℝ)
    let pStepW : ℕ → ℝ → ℕ → ℕ → ℝ :=
      fun p s P a => (p : ℝ) ^ s * (2 : ℝ) ^ (s * ((P - a : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1)
    let pTStepW : ℕ → ℝ → ℕ → ℝ := fun p s a => (p : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a : ℝ)))
    let K_prime : ℕ → ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s r f y =>
        let Q : ℤ := (p : ℤ) ^ r
        let P : ℕ := (p - 1) * p ^ r
        let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
        (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, ∑ a ∈ Finset.Icc 1 P,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % (p : ℤ) = 0 ∧ (intModP p r (num / (p : ℤ))) % p ≠ 0 then
            pStepW p s P a * f (intModP p r (num / (p : ℤ)))
          else 0
    let K_truncP : ℕ → ℤ → ℝ → ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s A r f y =>
        let Q : ℤ := (p : ℤ) ^ r
        let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
        (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, ∑ a ∈ Finset.Icc 1 A,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % (p : ℤ) = 0 ∧ (intModP p r (num / (p : ℤ))) % p ≠ 0 then
            pTStepW p s a * f (intModP p r (num / (p : ℤ)))
          else 0
    let lamP : ℕ → ℝ → ℝ := fun p s => (p : ℝ) ^ (s - 1) / ((2 : ℝ) ^ s - 1)
    let h_prime : ℕ → ℤ → ℝ → ℕ → ℕ → ℝ :=
      fun p c s r y => (lamP p s)⁻¹ ^ r * ((K_prime p c s r)^[r] (fun _ => 1) y)
    let S_single : ℕ → ℤ → ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c r a f y =>
        ((2 : ℝ) ^ a / (p : ℝ)) * (K_truncP p c 1 a r f y - K_truncP p c 1 (a - 1) r f y)
    let W_step : ℕ → ℤ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c A r w f y => ∑ a ∈ Finset.Icc 1 A, w a * S_single p c r a f y
    let P_per : ℕ → ℤ → ℝ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s d r ψ f y =>
        let P : ℕ := d * ((p - 1) * p ^ r)
        W_step p c P r (fun a => pStepW p s P a * ψ a) f y
    let lamPer : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ :=
      fun p s d ψ =>
        ((p : ℝ) ^ (s - 1) / ((2 : ℝ) ^ (s * (d : ℝ)) - 1)) *
          ∑ a ∈ Finset.Icc 1 d, ψ a * (2 : ℝ) ^ (s * ((d - a : ℕ) : ℝ))
    let R_per : ℕ → ℤ → ℝ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c s d r ψ f y =>
        (∑ k ∈ Finset.range r, ((P_per p c s d r ψ)^[k] f) y) +
          (1 - lamPer p s d ψ)⁻¹ * ((P_per p c s d r ψ)^[r] f) y
    let tauQ : (p q : ℕ) → Nat.Coprime p q → ℤ → ℕ → ZMod q → ZMod q :=
      fun p q hpq c a v =>
        (((ZMod.unitOfCoprime p hpq)⁻¹ : (ZMod q)ˣ) : ZMod q) * ((2 : ZMod q) ^ a * v - (c : ZMod q))
    let K_cross : (p q : ℕ) → Nat.Coprime p q → ℤ → ℝ → ℕ →
        (ℕ → ZMod q → ℝ) → ℕ → ZMod q → ℝ :=
      fun p q hpq c s r f u v =>
        let L : ℕ := ((p - 1) * p ^ r) * Nat.totient q
        ∑ a ∈ Finset.Icc 1 L,
          pStepW p s L a * S_single p c r a (fun u' => f u' (tauQ p q hpq c a v)) u
    let Pi_q : (p q r : ℕ) → (ℕ → ZMod q → ℝ) → ℕ → ZMod q → ℝ :=
      fun p _q r f _u v => pMean p r (fun u' => f u' v)
    let Q_red : (p q : ℕ) → Nat.Coprime p q → ℤ → ℝ → (ZMod q → ℝ) → ZMod q → ℝ :=
      fun p q hpq c s g v =>
        (1 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 (Nat.totient q),
          pStepW p s (Nat.totient q) a * g (tauQ p q hpq c a v)
    let halvingSum : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ :=
      fun L M k => ∑ i ∈ Finset.range k, (L i + 2 * M i)
    let stepSum : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ :=
      fun L M k => ∑ i ∈ Finset.range k, (L i + M i)
    let impulseAccum : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℤ :=
      fun L M k =>
        Nat.rec (motive := fun _ => ℤ) 0
          (fun j acc =>
            (3 : ℤ) ^ (L j + M j) * acc +
              (2 : ℤ) ^ (halvingSum L M j + L j) * ((4 : ℤ) ^ (M j) - (3 : ℤ) ^ (M j))) k
    (∀ (p d r : ℕ), Nat.Prime p → p ≠ 2 → ∀ (c : ℤ), c % (p : ℤ) ≠ 0 →
      ∀ (s : ℝ), 0 < s → 1 ≤ d → 1 ≤ r → ∀ (ψ : ℕ → ℝ),
      (∀ a, ψ (a + d) = ψ a) → ∀ (f : ℕ → ℝ) (y : ℕ),
      ((P_per p c s d r ψ)^[r] f) y =
        ((P_per p c s d r ψ)^[r] (fun _ => 1) y) * pMean p r f ∧
      ((P_per p c s d r ψ)^[r + 1] f) y =
        lamPer p s d ψ * ((P_per p c s d r ψ)^[r] f) y ∧
      (lamPer p s d ψ ≠ 1 →
        R_per p c s d r ψ f y - P_per p c s d r ψ (R_per p c s d r ψ f) y = f y ∧
        R_per p c s d r ψ (fun x => f x - P_per p c s d r ψ f x) y = f y)) ∧
    (∀ (p d k : ℕ), 0 < p → 2 ≤ d → 1 ≤ k → k < d →
      let θ : ℝ := 2 * Real.pi * (k : ℝ) / (d : ℝ)
      (lamPer p 1 d (fun a => Real.cos ((a : ℝ) * θ))) ^ 2 +
        (lamPer p 1 d (fun a => Real.sin ((a : ℝ) * θ))) ^ 2 =
          1 / (5 - 4 * Real.cos θ) ∧
        1 / (5 - 4 * Real.cos θ) < 1) ∧
    (∀ (p : ℕ), 0 < p → lamPer p 1 2 (fun a => (-1 : ℝ) ^ a) = -1 / 3) ∧
    (∀ (p q r : ℕ) [NeZero q], Nat.Prime p → p ≠ 2 → 3 ≤ q →
      ∀ (hpq : Nat.Coprime p q), Nat.Coprime 2 q → ∀ (c : ℤ), 1 ≤ r → c % (p : ℤ) ≠ 0 →
      (∀ (f : ℕ → ZMod q → ℝ) (u : ℕ) (v : ZMod q),
        ((K_cross p q hpq c 1 r)^[r] f) u v =
          ((K_cross p q hpq c 1 r)^[r] (Pi_q p q r f)) u v) ∧
      (∀ (f : ℕ → ZMod q → ℝ) (v : ZMod q),
        pMean p r (fun u => K_cross p q hpq c 1 r f u v) =
          Q_red p q hpq c 1 (fun v' => pMean p r (fun u' => f u' v')) v) ∧
      (IsUnit (c : ZMod q) →
        ∀ f : ℕ → ZMod q → ℝ,
          (∀ u v, K_cross p q hpq c 1 r f u v = f u v) →
          ∀ u v, f u v = pMean p r (fun u' => f u' 0) * h_prime p c 1 r u) ∧
      ((c : ZMod q) = 0 →
        ∀ u v,
          K_cross p q hpq c 1 r
            (fun u' v' => (if v' = 0 then (1 : ℝ) else 0) * h_prime p c 1 r u') u v =
            (if v = 0 then (1 : ℝ) else 0) * h_prime p c 1 r u ∧
          K_cross p q hpq c 1 r
            (fun u' v' => (if v' ≠ 0 then (1 : ℝ) else 0) * h_prime p c 1 r u') u v =
            (if v ≠ 0 then (1 : ℝ) else 0) * h_prime p c 1 r u)) ∧
    (∀ (L M : ℕ), 1 ≤ L → 1 ≤ M → ∀ (c x0 : ℤ),
      (2 : ℤ) ^ (L + 2 * M) * (x0 + c) =
        (3 : ℤ) ^ (L + M) * (x0 + c) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) →
      (2 : ℤ) ^ (L + 2 * M) * (x0 - c) =
        (3 : ℤ) ^ (L + M) * (x0 - c) + 2 * c * (3 : ℤ) ^ M * ((3 : ℤ) ^ L - (2 : ℤ) ^ L) →
      ((2 : ℤ) ^ (L + 1)) ∣ (x0 + c) ∧ ((3 : ℤ) ^ M) ∣ (x0 - c)) ∧
    (∀ (L : ℕ) (x0 : ℤ), 1 ≤ L → 1 ≤ x0 →
      (2 : ℤ) ^ (L + 2 * 1) * (x0 + 1) ≠
        (3 : ℤ) ^ (L + 1) * (x0 + 1) + 2 * (1 : ℤ) * (2 : ℤ) ^ L * ((4 : ℤ) ^ 1 - (3 : ℤ) ^ 1)) ∧
    (∀ (M : ℕ) (x0 : ℤ), 1 ≤ M → 1 ≤ x0 →
      (2 : ℤ) ^ (2 + 2 * M) * (x0 + 1) ≠
        (3 : ℤ) ^ (2 + M) * (x0 + 1) + 2 * (1 : ℤ) * (2 : ℤ) ^ 2 * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) ∧
    (∀ (c : ℤ) (L M : ℕ → ℕ) (y : ℕ → ℤ) (k : ℕ),
      (∀ i < k,
        (2 : ℤ) ^ (L i + 2 * M i) * (y (i + 1) + c) =
          (3 : ℤ) ^ (L i + M i) * (y i + c) +
            2 * c * (2 : ℤ) ^ (L i) * ((4 : ℤ) ^ (M i) - (3 : ℤ) ^ (M i))) →
      (2 : ℤ) ^ (halvingSum L M k) * (y k + c) =
        (3 : ℤ) ^ (stepSum L M k) * (y 0 + c) +
          2 * c * impulseAccum L M k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore.periodic_cross_prime_kirchhoff_and_multi_pair_pillai_core
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  intro c L M y k hsteps
  dsimp only
  rw [sol_halvingSum_eq L M k, sol_stepSum_eq L M k, sol_impulseAccum_eq L M k]
  exact h8 c L M y k hsteps

/-- **Theorem 19 (Full Tier; `#649`/`#650`):** Odd-prime sub-unit `L^q` collapse ceiling,
`p ≥ 5` bounds `< 39/40` and `≤ 6/p`, `p = 3` sub-unit positivity `1 < λ_3(q)^{1/q}`,
all-`α > s_*(p)` Krasikov cutoff, and `p = 3` exponential freezing for `α ≥ 3/2`. -/
theorem odd_prime_subunit_collapse_and_above_sStar_krasikov_cutoff :
    let coprimeModP' : ℕ → ℕ → Finset ℕ :=
      fun p k => (Finset.range (p ^ k)).filter (fun r => r % p ≠ 0)
    let mul2PowP' : ℕ → ℕ → ℕ → ℕ → ℕ :=
      fun p k j r => (2 ^ j * r) % p ^ k
    let oddChildModP' : ℕ → ℤ → ℕ → ℕ → ℕ :=
      fun p c k r₀ =>
        ((((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat
    let dualCP' : ℕ → ℤ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c k lam s =>
        ∑ r₀ ∈ coprimeModP' p (k - 1), if oddChildModP' p c k r₀ = s then lam r₀ else 0
    let klCycleSum' : ℕ → ℤ → ℕ → ℝ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c k α lam r =>
        let D := Nat.totient (p ^ k)
        (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
          ∑ j ∈ Finset.range D,
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
              dualCP' p c k lam (mul2PowP' p k j r)
    let kirchhoffLamP' : ℕ → ℝ → ℝ :=
      fun p α => (p : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)
    let klLiftIter' : ℕ → ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℕ → ℝ :=
      fun p c α k₀ g₀ m =>
        Nat.rec (motive := fun _ => ℕ → ℝ) g₀
          (fun j acc => klCycleSum' p c (k₀ + j + 1) α acc) m
    let normSyrDens' : ℕ → ℤ → ℝ → ℕ → ℕ → ℝ :=
      fun p c α M r => klLiftIter' p c α 1 (fun _ => 1) M r / (kirchhoffLamP' p α) ^ M
    let minSyrDens' : ℕ → ℤ → ℝ → ℕ → ℝ :=
      fun p c α M =>
        if h : (coprimeModP' p (1 + M)).Nonempty then
          (coprimeModP' p (1 + M)).inf' h (normSyrDens' p c α M)
        else 0
    let feketeFloor' : ℕ → ℝ → ℝ :=
      fun p α => ⨆ M : {M : ℕ // 1 ≤ M}, (minSyrDens' p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))
    (∀ (p : ℕ) (α q : ℝ), p.Prime → p % 2 = 1 → 0 < α → 0 < q → q ≤ 1 →
      feketeFloor' p α ≤ (kirchhoffLamP' p (α * q)) ^ (1 / q) / kirchhoffLamP' p α) ∧
    (∀ (p : ℕ), p.Prime → 5 ≤ p →
      feketeFloor' p 1 < 39 / 40 ∧ feketeFloor' p 1 ≤ 6 / (p : ℝ)) ∧
    (∀ (q : ℝ), 0 < q → q < 1 → 1 < (kirchhoffLamP' 3 q) ^ (1 / q)) ∧
    (∀ (α : ℝ), 1 < α → feketeFloor' 3 α * kirchhoffLamP' 3 α < 1) ∧
    (∀ (α : ℝ), 3 / 2 ≤ α →
      feketeFloor' 3 α * kirchhoffLamP' 3 α ≤ (kirchhoffLamP' 3 (3 / 2)) ^ ((2 / 3 : ℝ) * α)) ∧
    (∀ (p : ℕ) (α s_star : ℝ), p.Prime → 5 ≤ p → 0 < s_star → s_star < 1 →
      kirchhoffLamP' p s_star = 1 → s_star < α →
      feketeFloor' p α * kirchhoffLamP' p α < 1) :=
  CollatzAnalytic.SolutionBridgeHelpers2.sol_krasikov_subunit_and_above_sStar_bridge

/-- **Theorem 20 (Full Tier; `#649`/`#650`):** Exact `p = 3, α = 1` `[3/4, 3/2]` Kirchhoff
sandwich, complete mutual singularity (`TV → 1`) of every sub-unit `p = 3, α = 1` eigenmeasure,
and exact non-singularity criterion (`∃ δ > 0, TV ≤ 1 - δ → μ = 1`). -/
theorem p3_kirchhoff_sandwich_and_haar_mutual_singularity_criterion :
    let coprimeModP' : ℕ → ℕ → Finset ℕ :=
      fun p k => (Finset.range (p ^ k)).filter (fun r => r % p ≠ 0)
    let mul2PowP' : ℕ → ℕ → ℕ → ℕ → ℕ :=
      fun p k j r => (2 ^ j * r) % p ^ k
    let oddChildModP' : ℕ → ℤ → ℕ → ℕ → ℕ :=
      fun p c k r₀ =>
        ((((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat
    let dualCP' : ℕ → ℤ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c k lam s =>
        ∑ r₀ ∈ coprimeModP' p (k - 1), if oddChildModP' p c k r₀ = s then lam r₀ else 0
    let klCycleSum' : ℕ → ℤ → ℕ → ℝ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c k α lam r =>
        let D := Nat.totient (p ^ k)
        (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
          ∑ j ∈ Finset.range D,
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
              dualCP' p c k lam (mul2PowP' p k j r)
    let klMatrixCoeff' : ℕ → ℤ → ℕ → ℝ → ℕ → ℕ → ℝ :=
      fun p c k α r u =>
        let D := Nat.totient (p ^ k)
        (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
          ∑ j ∈ Finset.range D,
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
              (if oddChildModP' p c k u = mul2PowP' p k j r then 1 else 0)
    let normSyrDens1' : ℤ → ℕ → ℕ → ℝ :=
      fun c M r =>
        Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 1)
          (fun j acc => klCycleSum' 3 c (1 + j + 1) 1 acc) M r /
        (((3 : ℝ) ^ ((1 : ℝ) - 1) / ((2 : ℝ) ^ (1 : ℝ) - 1)) ^ M)
    let finsetTV' : ℕ → ℕ → (ℕ → ℝ) → ℝ :=
      fun p k ν => (1 / 2 : ℝ) * ∑ r ∈ coprimeModP' p k, |ν r - 1 / ((coprimeModP' p k).card : ℝ)|
    let intMod3' : ℕ → ℤ → ℕ := fun r n => (n % ((3 : ℤ) ^ r)).toNat
    let kirchhoffOp' : ℤ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun c r f y =>
        let Q : ℤ := (3 : ℤ) ^ r
        let P : ℕ := 2 * 3 ^ r
        let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
        (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
          ∑ a ∈ Finset.Icc 1 P,
            let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
            if num % 3 = 0 ∧ (intMod3' r (num / 3)) % 3 ≠ 0 then
              ((3 : ℝ) * (2 : ℝ) ^ (P - a) / ((2 : ℝ) ^ P - 1)) * f (intMod3' r (num / 3))
            else 0
    let kirchhoffW3' : ℤ → ℕ → ℕ → ℝ := fun c r => (kirchhoffOp' c r)^[r] (fun _ => 1)
    let isProj3 : (ℕ → ℕ → ℝ) → Prop := fun σ =>
      (∀ k : ℕ, 1 ≤ k → ∀ r ∈ coprimeModP' 3 k, 0 ≤ σ k r) ∧
      (∀ k : ℕ, 1 ≤ k → ∑ r ∈ coprimeModP' 3 k, σ k r = 1) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP' 3 k,
        ∑ r ∈ (coprimeModP' 3 (k + 1)).filter (fun r => r % 3 ^ k = u), σ (k + 1) r = σ k u)
    let is1Step3 : ℤ → (ℕ → ℕ → ℝ) → ℝ → Prop := fun c σ μ =>
      ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP' 3 k,
        ∑ r ∈ coprimeModP' 3 (k + 1), σ (k + 1) r * klMatrixCoeff' 3 c (k + 1) 1 r u = μ * σ k u
    (∀ (c : ℤ), ¬ ((3 : ℤ) ∣ c) → ∀ (M : ℕ), ∀ y ∈ coprimeModP' 3 (1 + M),
      (3 / 4 : ℝ) * kirchhoffW3' c (1 + M) y ≤ normSyrDens1' c M y ∧
      normSyrDens1' c M y ≤ (3 / 2 : ℝ) * kirchhoffW3' c (1 + M) y) ∧
    (∀ (c : ℤ), ¬ ((3 : ℤ) ∣ c) → ∀ (σ : ℕ → ℕ → ℝ) (μ : ℝ),
      0 < μ → μ < 1 → isProj3 σ → is1Step3 c σ μ →
      Filter.Tendsto (fun M : ℕ => finsetTV' 3 (1 + M) (σ (1 + M))) Filter.atTop (nhds 1)) ∧
    (∀ (c : ℤ), ¬ ((3 : ℤ) ∣ c) → ∀ (σ : ℕ → ℕ → ℝ) (μ : ℝ),
      0 < μ → μ ≤ 1 → isProj3 σ → is1Step3 c σ μ →
      (∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, finsetTV' 3 (1 + M) (σ (1 + M)) ≤ 1 - δ) → μ = 1) :=
  CollatzAnalytic.SolutionBridgeHelpers2.sol_p3_kirchhoff_sandwich_and_mutual_singularity_bridge

end CollatzChallenge

-- APAF Bioinformatics | Solution.lean | Approved | 2026-12-24
