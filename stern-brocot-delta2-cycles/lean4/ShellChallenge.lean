/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Mathlib-Only Reviewer Contract for Fixed-Total Syracuse Shells (`ShellChallenge`)

Self-contained specification module for Paper 3 (Fixed-Total Syracuse Shells, Ramanujan Lift-Hit
Sign Dichotomy, Coarse-Fibre Telescoping, and Bilinear Off-Central Atom Floors) importing **only**
Mathlib and Lean Core (zero project imports). Every theorem is phrased directly with inline
textbook definitions via `let` bindings so external reviewers can audit all hypotheses and
conclusions directly and verify `ShellSolution` against `ShellChallenge` across independent
Lean `v4.36.0` kernels via:

```bash
lake comparator --config comparator_shell.json --paranoid
```

## Scope & Honest Closure Disclosure
- Theorems 1 to 6 are unconditional machine-checked theorems (`SB #763` to `SB #766`) proved in
  `ShellSolution` with zero `sorry`, zero `native_decide`, zero `maxHeartbeats` overrides, zero
  `MeasureTheory`, zero top-level `open Classical`, and permitted axioms strictly
  `[propext, Quot.sound, Classical.choice]`.
- Neither the Collatz conjecture nor our local proof of Wall 3 (`Q1`) or `p = 5` `p5_twin` `Q1`
  is closed (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
  `p5_twin_q1_closed_ours = false`).
- All `sorry` bodies below are intentional comparator contract holes; `ShellChallenge` is excluded
  from `defaultTargets` in `lakefile.toml` so plain `lake build` remains strictly zero-`sorry`.
-/

namespace ShellChallenge

open scoped BigOperators

/-- **Theorem 1 (`SB #763`, Zero-Jacobian Fixed-Total Shell Disintegration & Floor Transfer):**
For every prime `p`, integer `c`, tilting exponent `α > 0`, step count `n ≥ 1`, and residue `r`:
1. The `α`-tilted geometric word weight is constant on every fixed-total shell `posComps n s`;
2. Finite-horizon shell disintegration holds identically with zero Jacobian factor;
3. The negative-binomial shell weights sum to `1`;
4. The full shell mixture converges (`HasSum`) to the `α`-tilted Syracuse residue law;
5. Any finite shell window `W` of negative-binomial mass `≥ δ` carrying a per-shell density
   floor `≥ ℓ` transfers cleanly to `δ * ℓ ≤ p^n * tiltedLaw p c α n r`. -/
theorem fixed_total_shell_zero_jacobian_disintegration_and_floor_transfer :
    let posComps : ℕ → ℕ → Finset (List ℕ) :=
      Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩)
    let shellStep : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c m a z =>
      ((((p : ℤ) * (z : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat
    let shellWordRes : ℕ → ℤ → List ℕ → ℕ := fun p c =>
      List.rec (motive := fun _ => ℕ) 0 (fun a as acc => shellStep p c (as.length + 1) a acc)
    let shellCount : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c n s r =>
      (@Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
        (fun _ => Nat.decEq _ _) (posComps n s)).card
    let shellProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n s r =>
      (shellCount p c n s r : ℝ) / ((posComps n s).card : ℝ)
    let tiltedLetter : ℝ → ℕ → ℝ := fun α a =>
      ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-(α * (a : ℝ)))
    let tiltedWord : ℝ → List ℕ → ℝ := fun α w => (w.map (tiltedLetter α)).prod
    let negBinom : ℝ → ℕ → ℕ → ℝ := fun α n s =>
      (Nat.choose (s - 1) (n - 1) : ℝ) * ((2 : ℝ) ^ α - 1) ^ n * (2 : ℝ) ^ (-(α * (s : ℝ)))
    let tiltedLaw : ℕ → ℤ → ℝ → ℕ → ℕ → ℝ := fun p c α n r =>
      ∑' k : ℕ, negBinom α n (n + k) * shellProb p c n (n + k) r
    (∀ (α : ℝ) (n s : ℕ) (w : List ℕ), w ∈ posComps n s →
      tiltedWord α w = ((2 : ℝ) ^ α - 1) ^ n * (2 : ℝ) ^ (-(α * (s : ℝ)))) ∧
    (∀ (p : ℕ) (c : ℤ) (α : ℝ) (n S : ℕ) (_hn : 1 ≤ n) (r : ℕ),
      ∑ s ∈ Finset.Icc n S,
        ∑ w ∈ @Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
            (fun _ => Nat.decEq _ _) (posComps n s), tiltedWord α w =
      ∑ s ∈ Finset.Icc n S, negBinom α n s * shellProb p c n s r) ∧
    (∀ (α : ℝ) (_hα : 0 < α) (n : ℕ) (_hn : 1 ≤ n),
      HasSum (fun k : ℕ => negBinom α n (n + k)) 1) ∧
    (∀ (p : ℕ) (c : ℤ) (α : ℝ) (_hα : 0 < α) (n : ℕ) (_hn : 1 ≤ n) (r : ℕ),
      HasSum (fun k : ℕ => negBinom α n (n + k) * shellProb p c n (n + k) r)
        (tiltedLaw p c α n r) ∧
      (∀ (δ ℓ : ℝ) (W : Finset ℕ), 0 ≤ ℓ →
        δ ≤ ∑ k ∈ W, negBinom α n (n + k) →
        (∀ k ∈ W, ℓ ≤ (p : ℝ) ^ n * shellProb p c n (n + k) r) →
        δ * ℓ ≤ (p : ℝ) ^ n * tiltedLaw p c α n r)) := by
  sorry

/-- **Theorem 2 (`SB #763`, Universal Non-Primitive-Root Dead-Coset Vanishing & Locking):**
For every odd prime `p` with `orderOf (2 : ZMod p) < p - 1`, at least `φ(p^n) / 2` unit residues
carry exact zero count, probability, density, and `α`-tilted mixture mass for all `c, n ≥ 1, s`;
every unit-norm multiplicative character `χ : (ZMod p)ˣ →* ℂ` trivial on `2` locks on the unit
circle (`‖∑ U(r) χ(r)‖ = 1`); and explicit witnesses hold across `p ∈ {7, 17, 23, 31}` including
exact Legendre locking at `p = 7` and `25 * 31^(n - 1)` dead units at `p = 31`. -/
theorem non_primitive_root_dead_coset_vanishing_and_char_locking :
    let phiP : ℕ → ℕ → ℕ := fun p n => (p - 1) * p ^ (n - 1)
    let unitMod : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p)
    let posComps : ℕ → ℕ → Finset (List ℕ) :=
      Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩)
    let shellStep : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c m a z =>
      ((((p : ℤ) * (z : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat
    let shellWordRes : ℕ → ℤ → List ℕ → ℕ := fun p c =>
      List.rec (motive := fun _ => ℕ) 0 (fun a as acc => shellStep p c (as.length + 1) a acc)
    let shellCount : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c n s r =>
      (@Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
        (fun _ => Nat.decEq _ _) (posComps n s)).card
    let shellProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n s r =>
      (shellCount p c n s r : ℝ) / ((posComps n s).card : ℝ)
    let negBinom : ℝ → ℕ → ℕ → ℝ := fun α n s =>
      (Nat.choose (s - 1) (n - 1) : ℝ) * ((2 : ℝ) ^ α - 1) ^ n * (2 : ℝ) ^ (-(α * (s : ℝ)))
    let tiltedLaw : ℕ → ℤ → ℝ → ℕ → ℕ → ℝ := fun p c α n r =>
      ∑' k : ℕ, negBinom α n (n + k) * shellProb p c n (n + k) r
    let twoCoset : ℕ → ℤ → Finset ℕ := fun p c =>
      (Finset.range (orderOf (2 : ZMod p))).image
        (fun j => ((c * (2 : ℤ) ^ j).emod (p : ℤ)).toNat)
    let deadUnits : ℕ → ℤ → ℕ → Finset ℕ := fun p c n =>
      (unitMod p n).filter (fun r => r % p ∉ twoCoset p c)
    let leg7 : ℕ → ℂ := fun r =>
      if r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 4 then 1 else -1
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod p) < p - 1 →
      ∀ (c : ℤ) (n s : ℕ), 1 ≤ n →
        phiP p n ≤ 2 * (deadUnits p c n).card ∧
        ∃ r ∈ unitMod p n,
          shellCount p c n s r = 0 ∧ shellProb p c n s r = 0 ∧
          (p : ℝ) ^ n * shellProb p c n s r = 0 ∧
          ∀ α : ℝ, tiltedLaw p c α n r = 0) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) →
      ∀ (χ : ZMod p → ℂ), χ 2 = 1 → (∀ x y : ZMod p, χ (x * y) = χ x * χ y) →
        (∀ x : ZMod p, x ≠ 0 → ‖χ x‖ = 1) →
        ∀ (n s : ℕ), 1 ≤ n → n ≤ s →
          ‖∑ r ∈ unitMod p n, (shellProb p c n s r : ℂ) * χ (r : ZMod p)‖ = 1) ∧
    ((∀ (c : ℤ) (n s : ℕ), 1 ≤ n → n ≤ s → ¬ ((7 : ℤ) ∣ c) →
        phiP 7 n ≤ 2 * (deadUnits 7 c n).card ∧
        ‖∑ r ∈ unitMod 7 n, (shellProb 7 c n s r : ℂ) * leg7 r‖ = 1) ∧
      (∀ (c : ℤ) (n s : ℕ), 1 ≤ n → phiP 17 n ≤ 2 * (deadUnits 17 c n).card ∧
        ∃ r ∈ unitMod 17 n, shellCount 17 c n s r = 0) ∧
      (∀ (c : ℤ) (n s : ℕ), 1 ≤ n → phiP 23 n ≤ 2 * (deadUnits 23 c n).card ∧
        ∃ r ∈ unitMod 23 n, shellCount 23 c n s r = 0) ∧
      (∀ (c : ℤ) (n s : ℕ), 1 ≤ n → 25 * 31 ^ (n - 1) ≤ (deadUnits 31 c n).card ∧
        ∃ r ∈ unitMod 31 n, shellCount 31 c n s r = 0)) := by
  sorry

/-- **Theorem 3 (`SB #763`, `n = 2` Sub-Poissonian Anti-Clustering, Short-Excess Identity,
& Four-Regime Exponential Discrimination):**
Certifies exact `n = 2` sub-Poissonian anti-clustering with full-period extinction at
`s = m * p * (p - 1) + 1`, all-`n` diagonal `p`-cancellation convex average and short-excess
exact Poisson identity (`n ≤ s < n + p - 1`), and sharp exponential discrimination between
three unfrozen regimes (`(3, 1)`, subcritical `p = 3`, `p5_twin`) and two frozen regimes
(`(5, 1)`, `(3, 2)`) carrying permanent zero-mass units. -/
theorem shell_n2_anticlustering_short_excess_and_four_regime_discrimination :
    let phiP : ℕ → ℕ → ℕ := fun p n => (p - 1) * p ^ (n - 1)
    let unitMod : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p)
    let primModes : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (phiP p n)).filter (fun m => ¬ (p ∣ m))
    let posComps : ℕ → ℕ → Finset (List ℕ) :=
      Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩)
    let shellStep : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c m a z =>
      ((((p : ℤ) * (z : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat
    let shellWordRes : ℕ → ℤ → List ℕ → ℕ := fun p c =>
      List.rec (motive := fun _ => ℕ) 0 (fun a as acc => shellStep p c (as.length + 1) a acc)
    let shellCount : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c n s r =>
      (@Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
        (fun _ => Nat.decEq _ _) (posComps n s)).card
    let shellProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n s r =>
      (shellCount p c n s r : ℝ) / ((posComps n s).card : ℝ)
    let chiGen : ℕ → ℕ → ℕ → ℕ → ℂ := fun p M m w =>
      ∑ j ∈ Finset.range (phiP p M),
        if (2 ^ j) % p ^ M = w then
          Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) / (phiP p M : ℂ))
        else 0
    let shellFour : ℕ → ℤ → ℕ → ℕ → ℕ → ℂ := fun p c n s m =>
      ∑ r ∈ unitMod p n, (shellProb p c n s r : ℂ) * chiGen p n m r
    let shellPrimL2 : ℕ → ℤ → ℕ → ℕ → ℝ := fun p c n s =>
      ∑ m ∈ primModes p n, ‖shellFour p c n s m‖ ^ 2
    let shellFullL2 : ℕ → ℤ → ℕ → ℕ → ℝ := fun p c n s =>
      (phiP p n : ℝ) * ∑ r ∈ unitMod p n, (shellProb p c n s r) ^ 2
    let shellRandL2 : ℕ → ℕ → ℕ → ℝ := fun p n s =>
      ((p - 1 : ℝ) ^ 2 * (p : ℝ) ^ (n - 2)) / (Nat.choose (s - 1) (n - 1) : ℝ)
    let stepWt : ℕ → ℕ → ℕ → ℝ := fun n s a =>
      (Nat.choose (s - a - 1) (n - 1) : ℝ) / (Nat.choose (s - 1) n : ℝ)
    let liftFour : ℕ → ℕ → ℕ → ℕ → ℂ := fun p n s_prev m =>
      ∑ z ∈ unitMod p n,
        (shellProb p 1 n s_prev z : ℂ) * chiGen p (n + 1) m ((p * z + 1) % p ^ (n + 1))
    let shellDiagL2 : ℕ → ℕ → ℕ → ℝ := fun p n s =>
      ∑ a ∈ Finset.Icc 1 (s - n),
        (stepWt n s a) ^ 2 * ∑ m ∈ primModes p (n + 1), ‖liftFour p n (s - a) m‖ ^ 2
    ((∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
        ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) → ∀ (s : ℕ), 2 ≤ s →
          shellPrimL2 p c 2 s ≤ shellRandL2 p 2 s ∧
          (shellPrimL2 p c 2 s < shellRandL2 p 2 s ↔ p + 1 ≤ s) ∧
          (∀ m ≥ 1, shellPrimL2 p c 2 (m * p * (p - 1) + 1) = 0) ∧
          shellPrimL2 p c 2 s ≤ ((p : ℝ) * (p - 1 : ℝ)) ^ 2 / (4 * ((s - 1 : ℝ) ^ 2))) ∧
      (orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) ∧
       orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1))) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) →
        (∀ n ≥ 2, ∀ s ≥ n + 1,
          shellDiagL2 p n s / shellRandL2 p (n + 1) s =
            ∑ a ∈ Finset.Icc 1 (s - n),
              stepWt n s a * (shellPrimL2 p c n (s - a) / shellRandL2 p n (s - a))) ∧
        (∀ n ≥ 2, ∀ s, n ≤ s → s - n < p - 1 → shellPrimL2 p c n s = shellRandL2 p n s)) ∧
    ((Filter.Tendsto (fun n : ℕ => shellRandL2 3 n (2 * n)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n : ℕ => shellRandL2 3 n (3 * n)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ => shellRandL2 5 (4 * k) (11 * k)) Filter.atTop (nhds 0)) ∧
     ((∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) →
        Filter.Tendsto (fun n : ℕ => shellFullL2 5 c n (2 * n)) Filter.atTop Filter.atTop ∧
        ∀ n ≥ 1, ∃ r ∈ unitMod 5 n, shellCount 5 c n (2 * n) r = 0) ∧
      (∀ c : ℤ, ¬ ((3 : ℤ) ∣ c) →
        Filter.Tendsto (fun k : ℕ => shellFullL2 3 c (3 * k) (4 * k)) Filter.atTop Filter.atTop ∧
        ∀ k ≥ 1, ∃ r ∈ unitMod 3 (3 * k), shellCount 3 c (3 * k) (4 * k) r = 0))) := by
  sorry

/-- **Theorem 4 (`SB #764`--`#765`, All-`n` Same-Coset Cross-Term Decomposition, `n = 3`
Ramanujan Lift-Hit Sign Dichotomy, & Projected `m ≤ n` Parseval Mixing):**
Establishes the exact all-`n` diagonal-plus-same-coset cross-term decomposition, exact `n = 3`
Ramanujan lift-hit formula and sign dichotomy with certified witnesses (`p = 3, s = 5 → -1/3`,
`p = 3, s = 7 → -16/75`, `p = 5, s = 7 → 0`, `p = 5, s = 8 → -40/441`, `p = 5, s = 9 > 0`),
projected `m ≤ n` conductor-stratified Parseval, `L^2 → L^1` mixing, atom floors, and
zero-Jacobian mixture coupling with `p = 3` non-vacuity witness `1/4`. -/
theorem shell_same_coset_cross_ramanujan_sign_and_projected_mixing :
    let phiP : ℕ → ℕ → ℕ := fun p n => (p - 1) * p ^ (n - 1)
    let unitMod : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p)
    let primModes : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (phiP p n)).filter (fun m => ¬ (p ∣ m))
    let posComps : ℕ → ℕ → Finset (List ℕ) :=
      Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩)
    let shellStep : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c m a z =>
      ((((p : ℤ) * (z : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat
    let shellWordRes : ℕ → ℤ → List ℕ → ℕ := fun p c =>
      List.rec (motive := fun _ => ℕ) 0 (fun a as acc => shellStep p c (as.length + 1) a acc)
    let shellCount : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c n s r =>
      (@Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
        (fun _ => Nat.decEq _ _) (posComps n s)).card
    let shellProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n s r =>
      (shellCount p c n s r : ℝ) / ((posComps n s).card : ℝ)
    let chiGen : ℕ → ℕ → ℕ → ℕ → ℂ := fun p M m w =>
      ∑ j ∈ Finset.range (phiP p M),
        if (2 ^ j) % p ^ M = w then
          Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) / (phiP p M : ℂ))
        else 0
    let shellFour : ℕ → ℤ → ℕ → ℕ → ℕ → ℂ := fun p c n s m =>
      ∑ r ∈ unitMod p n, (shellProb p c n s r : ℂ) * chiGen p n m r
    let shellPrimL2 : ℕ → ℤ → ℕ → ℕ → ℝ := fun p c n s =>
      ∑ m ∈ primModes p n, ‖shellFour p c n s m‖ ^ 2
    let stepWt : ℕ → ℕ → ℕ → ℝ := fun n s a =>
      (Nat.choose (s - a - 1) (n - 1) : ℝ) / (Nat.choose (s - 1) n : ℝ)
    let liftFour : ℕ → ℕ → ℕ → ℕ → ℂ := fun p n s_prev m =>
      ∑ z ∈ unitMod p n,
        (shellProb p 1 n s_prev z : ℂ) * chiGen p (n + 1) m ((p * z + 1) % p ^ (n + 1))
    let shellDiagL2 : ℕ → ℕ → ℕ → ℝ := fun p n s =>
      ∑ a ∈ Finset.Icc 1 (s - n),
        (stepWt n s a) ^ 2 * ∑ m ∈ primModes p (n + 1), ‖liftFour p n (s - a) m‖ ^ 2
    let crossPairs : ℕ → ℕ → ℕ → Finset (ℕ × ℕ) := fun p n s =>
      ((Finset.Icc 1 (s - n)) ×ˢ (Finset.Icc 1 (s - n))).filter
        (fun ab => ab.1 ≠ ab.2 ∧ (p - 1 : ℤ) ∣ (ab.2 : ℤ) - ab.1)
    let sameCosetCross : ℕ → ℕ → ℕ → ℝ := fun p n s =>
      ∑ ab ∈ crossPairs p n s,
        stepWt n s ab.1 * stepWt n s ab.2 *
          (∑ m ∈ primModes p (n + 1),
            (starRingEnd ℂ (chiGen p (n + 1) m 2)) ^ ab.1 *
              (chiGen p (n + 1) m 2) ^ ab.2 *
              (liftFour p n (s - ab.1) m * starRingEnd ℂ (liftFour p n (s - ab.2) m))).re
    let n2Lift : ℕ → ℕ → ℕ → ℕ := fun p s_prev j =>
      let inv2 := (p ^ 2 + 1) / 2
      p * ((p * inv2 ^ s_prev + inv2 ^ j) % p ^ 2) + 1
    let posHits : ℕ → ℕ → ℕ := fun p s =>
      ∑ ab ∈ crossPairs p 2 s, ∑ j₁ ∈ Finset.Icc 1 (s - ab.1 - 1),
        ∑ j₂ ∈ Finset.Icc 1 (s - ab.2 - 1),
          if 2 ^ ab.2 * n2Lift p (s - ab.1) j₁ ≡
             2 ^ ab.1 * n2Lift p (s - ab.2) j₂ [MOD p ^ 3] then 1 else 0
    let negHits : ℕ → ℕ → ℕ := fun p s =>
      ∑ ab ∈ crossPairs p 2 s, ∑ j₁ ∈ Finset.Icc 1 (s - ab.1 - 1),
        ∑ j₂ ∈ Finset.Icc 1 (s - ab.2 - 1),
          if ¬ (2 ^ ab.2 * n2Lift p (s - ab.1) j₁ ≡
                2 ^ ab.1 * n2Lift p (s - ab.2) j₂ [MOD p ^ 3]) ∧
             (2 ^ ab.2 * n2Lift p (s - ab.1) j₁ ≡
              2 ^ ab.1 * n2Lift p (s - ab.2) j₂ [MOD p ^ 2]) then 1 else 0
    let projProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c n m s v =>
      ((∑ r ∈ (unitMod p n).filter (fun r => r % p ^ m = v),
          shellCount p c n s r : ℕ) : ℝ) / ((posComps n s).card : ℝ)
    let projFour : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℂ := fun p c n m s k =>
      ∑ v ∈ unitMod p m, (projProb p c n m s v : ℂ) * chiGen p m k v
    let projExcess : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n m s =>
      (phiP p m : ℝ) * ∑ v ∈ unitMod p m, (projProb p c n m s v - 1 / (phiP p m : ℝ)) ^ 2
    let projLevelL2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n j s =>
      ∑ k ∈ primModes p j, ‖projFour p c n j s k‖ ^ 2
    let projL1 : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n m s =>
      ∑ v ∈ unitMod p m, |projProb p c n m s v - 1 / (phiP p m : ℝ)|
    let negBinom : ℝ → ℕ → ℕ → ℝ := fun α n s =>
      (Nat.choose (s - 1) (n - 1) : ℝ) * ((2 : ℝ) ^ α - 1) ^ n * (2 : ℝ) ^ (-(α * (s : ℝ)))
    let tiltedProjLaw : ℕ → ℤ → ℝ → ℕ → ℕ → ℕ → ℝ := fun p c α n m v =>
      ∑' k : ℕ, negBinom α n (n + k) * projProb p c n m (n + k) v
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) → ∀ (n s : ℕ), 1 ≤ n → n + 1 ≤ s →
        shellPrimL2 p c (n + 1) s = shellDiagL2 p n s + sameCosetCross p n s ∧
        (s - (n + 1) < p - 1 → sameCosetCross p n s = 0)) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (s : ℕ), 3 ≤ s →
        sameCosetCross p 2 s =
          ((p * (p - 1) : ℕ) : ℝ) / ((Nat.choose (s - 1) 2 : ℝ) ^ 2) *
            (((p - 1 : ℕ) : ℝ) * (posHits p s : ℝ) - (negHits p s : ℝ)) ∧
        (0 < sameCosetCross p 2 s ↔ negHits p s < (p - 1) * posHits p s)) ∧
    (sameCosetCross 3 2 5 = -(1 / 3 : ℝ) ∧
      sameCosetCross 3 2 7 = -(16 / 75 : ℝ) ∧
      sameCosetCross 5 2 7 = 0 ∧
      sameCosetCross 5 2 8 = -(40 / 441 : ℝ) ∧
      0 < sameCosetCross 5 2 9) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) → ∀ (n m s : ℕ), 1 ≤ m → m ≤ n → n ≤ s →
        projExcess p c n m s = ∑ j ∈ Finset.Icc 1 m, projLevelL2 p c n j s ∧
        projL1 p c n m s ≤ Real.sqrt (projExcess p c n m s) ∧
        (∀ v ∈ unitMod p m,
          1 - Real.sqrt (phiP p m : ℝ) * Real.sqrt (projExcess p c n m s) ≤
            (phiP p m : ℝ) * projProb p c n m s v)) ∧
    ((∀ (p : ℕ) (c : ℤ) (α δ ℓ : ℝ), 0 < α → 0 ≤ ℓ →
        ∀ (n m : ℕ), 1 ≤ n → ∀ (v : ℕ) (W : Finset ℕ),
          δ ≤ ∑ k ∈ W, negBinom α n (n + k) →
          (∀ k ∈ W, ℓ ≤ (phiP p m : ℝ) * projProb p c n m (n + k) v) →
          δ * ℓ ≤ (phiP p m : ℝ) * tiltedProjLaw p c α n m v) ∧
      (1 / 4 : ℝ) ≤ (phiP 3 1 : ℝ) * tiltedProjLaw 3 1 1 2 1 1) := by
  sorry

/-- **Theorem 5 (`SB #765`, Coarse-Fibre Weighted High-Conductor Parseval, Telescoping Product
Floor, & Pure-Kernel Positive `p = 3` Witness):**
Decomposes high-conductor spectral energy `∑_{j = m0 + 1}^m L^2_prim(j)` into coarse-fibre
weighted `L^2` excesses, proves the within-fibre `L^2 → L^1` bound and all-depth finite telescoping
product floor `c0 * ∏_{k = m0}^{m - 1} (1 - δ_k) ≤ φ(p^m) P_m(r)`, and certifies the strictly
positive `p = 3` coarse-fibre witness at `(n, m0, m, s) = (3, 1, 2, 7)`. -/
theorem coarse_fibre_weighted_parseval_telescoping_and_p3_witness :
    let phiP : ℕ → ℕ → ℕ := fun p n => (p - 1) * p ^ (n - 1)
    let unitMod : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p)
    let primModes : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (phiP p n)).filter (fun m => ¬ (p ∣ m))
    let posComps : ℕ → ℕ → Finset (List ℕ) :=
      Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩)
    let shellStep : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c m a z =>
      ((((p : ℤ) * (z : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat
    let shellWordRes : ℕ → ℤ → List ℕ → ℕ := fun p c =>
      List.rec (motive := fun _ => ℕ) 0 (fun a as acc => shellStep p c (as.length + 1) a acc)
    let shellCount : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c n s r =>
      (@Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
        (fun _ => Nat.decEq _ _) (posComps n s)).card
    let projProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c n m s v =>
      ((∑ r ∈ (unitMod p n).filter (fun r => r % p ^ m = v),
          shellCount p c n s r : ℕ) : ℝ) / ((posComps n s).card : ℝ)
    let chiGen : ℕ → ℕ → ℕ → ℕ → ℂ := fun p M m w =>
      ∑ j ∈ Finset.range (phiP p M),
        if (2 ^ j) % p ^ M = w then
          Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) / (phiP p M : ℂ))
        else 0
    let projFour : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℂ := fun p c n m s k =>
      ∑ v ∈ unitMod p m, (projProb p c n m s v : ℂ) * chiGen p m k v
    let projLevelL2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n j s =>
      ∑ k ∈ primModes p j, ‖projFour p c n j s k‖ ^ 2
    let fibreUnits : ℕ → ℕ → ℕ → ℕ → Finset ℕ := fun p m0 m v =>
      (unitMod p m).filter (fun r => r % p ^ m0 = v)
    let fibreCond : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c n m0 m s v r =>
      projProb p c n m s r / projProb p c n m0 s v
    let fibreExcess : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c n m0 m s v =>
      (p ^ (m - m0) : ℝ) *
        ∑ r ∈ fibreUnits p m0 m v,
          (fibreCond p c n m0 m s v r - 1 / (p ^ (m - m0) : ℝ)) ^ 2
    let fibreL1 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c n m0 m s v =>
      ∑ r ∈ fibreUnits p m0 m v,
        |fibreCond p c n m0 m s v r - 1 / (p ^ (m - m0) : ℝ)|
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) → ∀ (n m0 m s : ℕ),
        1 ≤ m0 → m0 ≤ m → m ≤ n → n ≤ s →
        ∑ v ∈ unitMod p m0,
            (phiP p m0 : ℝ) * (projProb p c n m0 s v) ^ 2 * fibreExcess p c n m0 m s v =
          ∑ j ∈ Finset.Ioc m0 m, projLevelL2 p c n j s ∧
        ∀ v ∈ unitMod p m0,
          fibreL1 p c n m0 m s v ≤ Real.sqrt (fibreExcess p c n m0 m s v)) ∧
    (∀ (p : ℕ), p.Prime → ∀ (c : ℤ) (n m0 m s : ℕ) (c0 : ℝ) (δ : ℕ → ℝ),
      1 ≤ m0 → m0 ≤ m → 0 ≤ c0 →
      (∀ v ∈ unitMod p m0, c0 ≤ (phiP p m0 : ℝ) * projProb p c n m0 s v) →
      (∀ k ∈ Finset.Ico m0 m, 0 ≤ δ k ∧ δ k ≤ 1) →
      (∀ k ∈ Finset.Ico m0 m, ∀ v ∈ unitMod p k, 0 < projProb p c n k s v →
        Real.sqrt ((p : ℝ) * fibreExcess p c n k (k + 1) s v) ≤ δ k) →
      ∀ r ∈ unitMod p m,
        c0 * (∏ k ∈ Finset.Ico m0 m, (1 - δ k)) ≤ (phiP p m : ℝ) * projProb p c n m s r) ∧
    (fibreExcess 3 1 3 1 2 7 1 = (1 / 6 : ℝ) ∧
      fibreExcess 3 1 3 1 2 7 2 = (2 / 27 : ℝ) ∧
      (∀ v ∈ unitMod 3 1, 0 < 1 - Real.sqrt (3 * fibreExcess 3 1 3 1 2 7 v)) ∧
      (∀ r ∈ unitMod 3 2,
        (4 / 5 : ℝ) * (1 - Real.sqrt (1 / 2)) ≤ (phiP 3 2 : ℝ) * projProb 3 1 3 2 7 r ∧
        0 < (4 / 5 : ℝ) * (1 - Real.sqrt (1 / 2)))) := by
  sorry

/-- **Theorem 6 (`SB #766`, Bilinear Selected-Block `L^1 → L^∞` Atom Floor, Universal
Artin-Primitive `k = 2` Bijection, & Pure-Kernel `p = 3` / `p = 5` `m = 3` Witnesses):**
Proves the capped-multiplicity bilinear selected-block `L^1 → L^∞` atom floor on punctured coarse
fibres, the universal bijection `headRes p c m : posComps 2 (φ(p^m) + 1) → U_m` for every
Artin-primitive odd prime `p`, `p ∤ c`, and `m ≥ 2`, the resulting off-central closed-form floor
for `m ≥ 3`, and pure-kernel strictly positive witnesses on both `p = 3` (`n = 18, m = 3, s = 36`,
floor `27 / 756261275`) and `p = 5` `p5_twin` (`n = 58, m = 3, s = 160`). -/
theorem bilinear_selected_block_k2_bijection_and_p3_p5_witnesses :
    let phiP : ℕ → ℕ → ℕ := fun p n => (p - 1) * p ^ (n - 1)
    let unitMod : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p)
    let posComps : ℕ → ℕ → Finset (List ℕ) :=
      Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩)
    let shellStep : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c m a z =>
      ((((p : ℤ) * (z : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat
    let shellWordRes : ℕ → ℤ → List ℕ → ℕ := fun p c =>
      List.rec (motive := fun _ => ℕ) 0 (fun a as acc => shellStep p c (as.length + 1) a acc)
    let shellCount : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c n s r =>
      (@Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
        (fun _ => Nat.decEq _ _) (posComps n s)).card
    let projProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c n m s v =>
      ((∑ r ∈ (unitMod p n).filter (fun r => r % p ^ m = v),
          shellCount p c n s r : ℕ) : ℝ) / ((posComps n s).card : ℝ)
    let projL1 : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n m s =>
      ∑ v ∈ unitMod p m, |projProb p c n m s v - 1 / (phiP p m : ℝ)|
    let headRes : ℕ → ℤ → ℕ → List ℕ → ℕ := fun p c m =>
      List.rec (motive := fun _ => ℕ) 0 (fun a _ acc => shellStep p c m a acc)
    let headMult : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ := fun p c k m sA z =>
      (@Finset.filter (List ℕ) (fun u => headRes p c m u = z)
        (fun _ => Nat.decEq _ _) (posComps k sA)).card
    let punctFibre : ℕ → ℕ → ℕ → ℕ → Finset ℕ := fun p k m r =>
      ((unitMod p m).filter (fun z => z % p ^ k = r % p ^ k)).filter
        (fun z => z % p ^ (k + 1) ≠ r % p ^ (k + 1))
    let hyperW : ℕ → ℕ → ℕ → ℕ → ℝ := fun n s k sA =>
      ((Nat.choose (sA - 1) (k - 1) * Nat.choose (s - sA - 1) (n - k - 1) : ℕ) : ℝ) /
        (Nat.choose (s - 1) (n - 1) : ℝ)
    let headCapDens : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c k m sA Mcap r =>
      (1 / ((phiP p (m - k) : ℝ) * (Mcap : ℝ))) *
        ∑ z ∈ punctFibre p k m r, (min (headMult p c k m sA z) Mcap : ℝ)
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) →
      ∀ (n m s k : ℕ) (IA : Finset ℕ) (Mcap : ℕ → ℕ) (r : ℕ),
        1 ≤ k → k < m → m ≤ n → n ≤ s →
        IA ⊆ Finset.Icc k (s - (n - k)) → (∀ sA ∈ IA, 1 ≤ Mcap sA) →
        r ∈ unitMod p m →
        ∑ sA ∈ IA,
          hyperW n s k sA *
            ((Mcap sA : ℝ) * (phiP p m : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ)) *
            max 0 (headCapDens p c k m sA (Mcap sA) r -
              (1 / 2 : ℝ) * projL1 p c (n - k) (m - k) (s - sA)) ≤
        (phiP p m : ℝ) * projProb p c n m s r) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) → ∀ (m : ℕ), 2 ≤ m →
        Set.BijOn (headRes p c m)
          (↑(posComps 2 (phiP p m + 1)) : Set (List ℕ)) (↑(unitMod p m) : Set ℕ)) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) → ∀ (n m s r : ℕ),
        3 ≤ m → m ≤ n → phiP p m + n - 1 ≤ s → r ∈ unitMod p m →
        hyperW n s 2 (phiP p m + 1) *
          max 0 (1 - (1 / 2 : ℝ) * projL1 p c (n - 2) (m - 2) (s - phiP p m - 1)) ≤
        (phiP p m : ℝ) * projProb p c n m s r) ∧
    ((∀ r ∈ unitMod 3 3,
        (27 / 756261275 : ℝ) ≤ (phiP 3 3 : ℝ) * projProb 3 1 18 3 36 r) ∧
      0 < hyperW 58 160 2 101 * (35 / 116 : ℝ) ∧
      (∀ r ∈ unitMod 5 3,
        hyperW 58 160 2 101 * (35 / 116 : ℝ) ≤ (phiP 5 3 : ℝ) * projProb 5 1 58 3 160 r)) := by
  sorry

end ShellChallenge

/- APAF Bioinformatics | ShellChallenge.lean | Approved | 2027-01-01 -/
