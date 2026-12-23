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

/-!
# Mathlib-Only Reviewer Contract for Multi-Kernel Verification (`Challenge`)

Self-contained specification module importing **only** Mathlib and Lean Core (zero imports from
`CollatzLean`, `CollatzAnalytic`, `CollatzSynthesis`, `MainTheorem`, or `UnconditionalFlagships`).
Each theorem statement is phrased directly using textbook inline definitions so external
reviewers can inspect every hypothesis and conclusion in under two minutes and verify `Solution`
against `Challenge` across all six independent Lean v4.36.0 kernels via:

```bash
lake comparator --config comparator.json --paranoid
lake comparator --config comparator_full.json --paranoid
```

Note on scope:
- Theorems 1 to 6 and 8 to 13 are unconditional machine-checked theorems proved in `Solution`
  with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Quot.sound, Classical.choice]`.
- Theorem 7 is an unconditional equivalence reduction (shortcut cycles imply textbook cycles);
  it does not assert that no non-trivial Collatz cycles exist.
- Note on scope: none of these theorems assert the full Collatz conjecture (`collatz_conjecture_closed = false`).
- All `sorry` bodies below are intentional comparator contract holes; `Challenge` is excluded
  from `defaultTargets` in `lakefile.toml` so `lake build` remains strictly zero-`sorry`.
-/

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
  sorry

/-- **Theorem 2 (Fast Tier; 7-file cone):** Uniform reciprocal `(19 / 20)`-power summability
along every injective (non-periodic) shortcut Collatz orbit starting at `x₀ ≥ 1`. -/
theorem nonperiodic_shortcut_orbit_nineteen_twentieths_summable :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → Function.Injective (fun n : ℕ => shortcut^[n] x₀) →
        Summable (fun n : ℕ => (1 : ℝ) / (shortcut^[n] x₀ : ℝ) ^ (19 / 20 : ℝ)) ∧
        ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (shortcut^[n] x₀ : ℝ) ^ (19 / 20 : ℝ) ≤ C := by
  sorry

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
      ¬ ((2 ^ S - 3 ^ A) ∣ wordSum) := by
  sorry

/-- **Theorem 4 (Fast Tier; 35-file cone):** Unconditional growth of the greatest prime factor
of `2 ^ S - 3 ^ A` as `S → ∞` (`p`-adic two-logarithm linear-forms bound). -/
theorem unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop :
    ∀ B : ℕ, ∃ S₀ : ℕ, ∀ S A : ℕ, S₀ ≤ S → 1 ≤ A → 3 ^ A < 2 ^ S →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ A) := by
  sorry

/-- **Theorem 5 (Full Tier; 65-file cone):** Unconditional natural-density-one orbit minimums
for the textbook `3n + 1` Collatz map (upgrade of Tao Remark 1.16). -/
theorem tao_remark_1_16_unconditional_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    Filter.Tendsto
      (fun N : ℕ =>
        (({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ k : ℕ, ((collatz^[k] n : ℕ) : ℝ) < f n}).ncard : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

/-- **Theorem 6 (Full Tier; 82-file cone):** Unconditional Wu `κ = 9` polynomial minimum bound
`x_min ≤ (C₉ / 3) * S ^ 10` for every periodic shortcut Collatz orbit of period `S ≥ 1`. -/
theorem shortcut_cycle_kappa9_polynomial_min_bound :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ S x_min : ℕ, 1 ≤ S → 1 ≤ x_min →
        shortcut^[S] x_min = x_min →
        (∀ t : ℕ, x_min ≤ shortcut^[t] x_min) →
        (x_min : ℝ) ≤ (C₉ / 3) * (S : ℝ) ^ (10 : ℝ) := by
  sorry

/-- **Theorem 7 (Full Tier; Textbook Reduction):** Absence of non-trivial positive cycles under
the compressed shortcut map unconditionally implies every positive periodic orbit of the textbook
`3n + 1` map lies in `{1, 2, 4}`. -/
theorem shortcut_no_cycles_implies_textbook_collatz_no_nontrivial_cycles :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    (∀ S m : ℕ, 1 ≤ S → 1 ≤ m → shortcut^[S] m = m → m = 1 ∨ m = 2) →
      ∀ n ≥ 1, ∀ k ≥ 1, collatz^[k] n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  sorry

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
          ((B_L.filter (fun w => onesPrefix L w L = minM L)).card : ℝ) / (B_L.card : ℝ)) := by
  sorry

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
            (W_L.card : ℝ) ≤ C * (1 - η) ^ L) := by
  sorry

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
        ¬ (altRunCount L (parityWord x₀) ≤ K))) := by
  sorry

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
       ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ coprimeClasses r, M ≤ h_param c s r y) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end CollatzChallenge

-- APAF Bioinformatics | Challenge.lean | Approved | 2026-12-24
