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
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Mathlib-Only Reviewer Contract for the Odd-Prime Syracuse Spectral Atlas (`AtlasChallenge`)

Self-contained specification module for Paper 2 (`WALL3_Q1_LOCAL_DIMENSION_AND_BELLMAN_FRONTIER_FOR_HUMANS.pdf`)
importing **only** Mathlib and Lean Core (zero imports from `CollatzLean`, `CollatzAnalytic`,
`CollatzSynthesis`, `KernelVerification`, `MainTheorem`, `UnconditionalFlagships`, or
`AtlasSolution`). Every theorem is phrased directly with inline textbook definitions so external
reviewers can audit all hypotheses and conclusions in under two minutes and verify `AtlasSolution`
against `AtlasChallenge` across independent Lean `v4.36.0` kernels via:

```bash
lake comparator --config comparator_atlas.json --paranoid
```

## Scope & Honest Closure Disclosure (Gate D8 / Sin 41)
- Theorems 1 to 5 are unconditional machine-checked theorems (`SB #731`, `#752`/`#758`,
  `#758`/`#759`, `#677`, `#762`) proved in `AtlasSolution` with zero `sorry`, zero `native_decide`,
  and permitted axioms `[propext, Quot.sound, Classical.choice]`.
- Theorem 6 (`SB #760`) proves the unconditional all-`k ≥ 1`, all-`3 ∤ c` definitional equivalence
  and `c = 5, k = 2` twist-orientation separation between our `statSyracuseDensity` and Naoufal
  El Jaouhari's `SyracuseReport.density` (`doi:10.5281/zenodo.23377671`), together with the
  explicitly conditional transfer taking El Jaouhari's externally audited `MainTheoremA` floor as
  an explicit hypothesis to deduce `ρ_*(3, 1) = 1`.
- Neither the Collatz conjecture nor our own local proof of Wall 3 (`Q1`) or `p = 5` `p5_twin`
  `Q1` is closed (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
  `p5_twin_q1_closed_ours = false`).
- External attribution: Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`, `24665380`),
  `JMDJYS` (`syracuse-fourier-energy`), John Farrior & Eldar Sultanow (`preprints202612.2414.v1`),
  Maxwell Siegel & Rory O'Dwyer (`arXiv:2609.33018`), `rStation` (`collatz_336`, `collatz_420`,
  `collatz_489`, `collatz_491`, `post/194`), and Terence Tao (`arXiv:1909.03562`).
- All `sorry` bodies below are intentional comparator contract holes; `AtlasChallenge` is excluded
  from `defaultTargets` in `lakefile.toml` so plain `lake build` remains strictly zero-`sorry`.
-/

namespace AtlasChallenge

open scoped BigOperators ENNReal

/-- **Theorem 1 (`SB #731`, Unique `p = 5` Diagonal `L^2`-Supercriticality Trichotomy):**
For every prime `p ≥ 5` and unique twin-root exponent `α ∈ (0, 1)` solving `2^α - 1 = p^(α - 1)`,
the diagonal `L^2`-collision multiplier `c2 = p * (2^α - 1) / (2^α + 1)` equals
`p^α / (2^α + 1)`, exceeds `1` iff `p = 5` (`p < 3 + 2 * √2`, with `11 / 10 < c2`), and is `< 1`
for `p ≥ 7` (diagonal subcriticality alone does not imply `L^2` membership without controlling the
cross-term `I_k ≥ 0` in `E_k = c2 * E_{k-1} + I_k`, crediting `collatz_420`). -/
theorem odd_prime_l2_supercritical_iff_eq_five :
    ∀ (p : ℕ) (α : ℝ), p.Prime → 5 ≤ p → 0 < α → α < 1 →
      (2 : ℝ) ^ α - 1 = (p : ℝ) ^ (α - 1) →
      let c2 : ℝ := (p : ℝ) * ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1)
      c2 = (p : ℝ) ^ α / ((2 : ℝ) ^ α + 1) ∧
        (1 < c2 ↔ p = 5) ∧
        (p = 5 → (11 / 10 : ℝ) < c2) := by
  sorry

/-- **Theorem 2 (`SB #752` & `#758`, Universal Odd-Prime Postnikov Entry-Modulus Flatness):**
For every odd Artin-primitive prime `p` (`orderOf (2 : ZMod (p^2)) = p * (p - 1)`), depth `M ≥ 2`,
`p ∤ c`, primitive mode pair `(m, m')`, and primitive characters `χM, χM1`, each individual
1-step inter-level coupling entry of the rectangular `pN × N` (`N = (p-1)^2 p^{M-2}`) operator
has exact flat modulus `1 / ((p - 1) * p^((M - 2) / 2))` (distinct from `collatz_336` random-law
bounds and `JMDJYS` Mackey-shell norms; companion modules prove column isometry `G^* G = p I`). -/
theorem odd_prime_syracuse_complex_hadamard_flatness :
    ∀ (p : ℕ), p.Prime → p % 2 = 1 →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (M : ℕ), 2 ≤ M → ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) →
      ∀ (m m' : ℕ), m < (p - 1) * p ^ (M - 1) → ¬ (p ∣ m) →
        m' < (p - 1) * p ^ M → ¬ (p ∣ m') →
      ∀ (χM : ZMod (p ^ M) → ℂ) (χM1 : ZMod (p ^ (M + 1)) → ℂ),
        (∀ j : ℕ, χM ((2 : ZMod (p ^ M)) ^ j) =
          Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) /
            (((p - 1) * p ^ (M - 1) : ℕ) : ℂ))) →
        (∀ j : ℕ, χM1 ((2 : ZMod (p ^ (M + 1))) ^ j) =
          Complex.exp (2 * Real.pi * Complex.I * ((m' * j : ℕ) : ℂ) /
            (((p - 1) * p ^ M : ℕ) : ℂ))) →
        let G : ℂ := (1 / (((p - 1) * p ^ (M - 1) : ℕ) : ℂ)) *
          ∑ j ∈ Finset.range ((p - 1) * p ^ (M - 1)),
            χM ((2 : ZMod (p ^ M)) ^ j) *
              starRingEnd ℂ
                (χM1 ((((p : ℤ) * (((2 ^ j) % p ^ M : ℕ) : ℤ) + c) : ℤ) : ZMod (p ^ (M + 1))))
        ‖G‖ = 1 / ((p - 1 : ℝ) * (p : ℝ) ^ (((M : ℝ) - 2) / 2)) ∧
          ‖G‖ ^ 2 = 1 / ((p - 1 : ℝ) ^ 2 * (p : ℝ) ^ (M - 2)) := by
  sorry

/-- **Theorem 3 (`SB #758` & `#759`, Universal Aliasing Threshold, Sharp Fibre Oscillation,
Artin-Primitive Witnesses, and Non-Primitive / Wieferich Obstructions):**
Certifies across all odd `p ≥ 3`:
1. Exact Parseval contraction threshold `C_2(p, α) < 1 ↔ α < log_2((p + 1) / (p - 1))`;
2. Sharp zero-sum fibre oscillation constant `⌊p / 2⌋` with explicit sharpness witnesses;
3. Seven Artin-primitive witnesses `p ∈ {3, 5, 11, 13, 19, 29, 37}`, non-primitive obstructions
   at `p = 7` (with dead coset `{3, 5, 6}`) and `p = 17`, and the Wieferich prime obstruction at
   `p = 1093` (`orderOf (2 : ZMod (1093^2)) = orderOf (2 : ZMod 1093) = 364`). -/
theorem odd_prime_aliasing_fibre_oscillation_and_artin_wieferich :
    (∀ p : ℕ, 3 ≤ p → ∀ α : ℝ, 0 < α →
      ((p : ℝ) * (1 - (2 : ℝ) ^ (-α)) / (1 + (2 : ℝ) ^ (-α)) < 1 ↔
        α < Real.log (((p : ℝ) + 1) / ((p : ℝ) - 1)) / Real.log 2)) ∧
    (∀ (p : ℕ) [NeZero p], 3 ≤ p → p % 2 = 1 →
      (∀ a : Fin p → ℝ, ∀ B : ℝ, (∑ i : Fin p, a i) = 0 → (∀ i, |a i| ≤ B) →
        (∑ i : Fin p, max (a i) 0) ≤ ((p / 2 : ℕ) : ℝ) * B) ∧
      (∀ c a : Fin p → ℝ, ∀ B : ℝ, (∑ i : Fin p, a i) = 0 → (∀ i, |a i| ≤ B) →
        |∑ i : Fin p, c i * a i| ≤
          ((p / 2 : ℕ) : ℝ) *
            (Finset.univ.sup' Finset.univ_nonempty c -
              Finset.univ.inf' Finset.univ_nonempty c) * B) ∧
      (let a_sharp : Fin p → ℝ := fun i =>
          if i.val < p / 2 then 1 else if i.val = p / 2 then 0 else -1
       let c_sharp : Fin p → ℝ := fun i => if i.val < p / 2 then 1 else 0
       (∑ i : Fin p, a_sharp i) = 0 ∧
       (∀ i : Fin p, |a_sharp i| ≤ 1) ∧
       (∑ i : Fin p, max (a_sharp i) 0) = ((p / 2 : ℕ) : ℝ) ∧
       |∑ i : Fin p, c_sharp i * a_sharp i| = ((p / 2 : ℕ) : ℝ) ∧
       (Finset.univ.sup' Finset.univ_nonempty c_sharp -
         Finset.univ.inf' Finset.univ_nonempty c_sharp) = 1)) ∧
    (orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) ∧
      orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1) ∧
      orderOf (2 : ZMod (11 ^ 2)) = 11 * (11 - 1) ∧
      orderOf (2 : ZMod (13 ^ 2)) = 13 * (13 - 1) ∧
      orderOf (2 : ZMod (19 ^ 2)) = 19 * (19 - 1) ∧
      orderOf (2 : ZMod (29 ^ 2)) = 29 * (29 - 1) ∧
      orderOf (2 : ZMod (37 ^ 2)) = 37 * (37 - 1)) ∧
    ((orderOf (2 : ZMod 7) = 3 ∧ orderOf (2 : ZMod 7) < 6 ∧
        orderOf (2 : ZMod 49) = 21 ∧ orderOf (2 : ZMod 49) < 42 ∧
        ∀ j : ℕ, (2 ^ j * 3) % 7 ∈ ({3, 5, 6} : Finset ℕ)) ∧
      (orderOf (2 : ZMod 17) = 8 ∧ orderOf (2 : ZMod 17) < 16 ∧
        orderOf (2 : ZMod 289) = 136 ∧ orderOf (2 : ZMod 289) < 272)) ∧
    (Nat.Prime 1093 ∧
      2 ^ 1092 % (1093 ^ 2) = 1 ∧
      2 ^ 364 % (1093 ^ 2) = 1 ∧
      orderOf (2 : ZMod 1093) = 364 ∧
      orderOf (2 : ZMod 1093) < 1092 ∧
      orderOf (2 : ZMod (1093 ^ 2)) = 364 ∧
      orderOf (2 : ZMod (1093 ^ 2)) < 1093 * 1092) := by
  sorry

/-- **Theorem 4 (`SB #677`, Branching-Cascade Total-Mass vs. Negative-Leaf-Moment Separation):**
Scalar expectation-level separation on a `3`-adic branching cascade (Kahane-Peyrière 1976):
uniform total-mass `L^2` boundedness (`E[Z_M^2] ≤ 20198 / 19901` at `p_bad = c = 1 / 100`)
coexists with exponential expected negative single-leaf-moment blow-up
(`(1 / M) * log E[H_M(x)^(-q)] ≥ (q - 1) * log 100 > 0` for `q > 1`), while single-leaf variance
`E[H_M(x)^2] = (10099 / 10000)^M` diverges and expected all-cold leaf count `(3 / 100)^M → 0`. -/
theorem mandelbrot_cascade_l2_bounded_negative_moment_blowup :
    (∀ (p_bad c : ℝ), 0 < p_bad → p_bad < 1 → 0 < c → c < 1 →
      let wHi : ℝ := (1 - p_bad * c) / (1 - p_bad)
      let ew2 : ℝ := p_bad * c ^ 2 + (1 - p_bad) * wHi ^ 2
      let Z2 : ℕ → ℝ := Nat.rec 1 (fun _ z => (ew2 / 3) * z + (2 / 3) * ew2)
      let leafMom : ℝ → ℕ → ℝ := fun s M => (p_bad * c ^ s + (1 - p_bad) * wHi ^ s) ^ M
      p_bad * c + (1 - p_bad) * wHi = 1 ∧
      (ew2 < 3 → ∀ M : ℕ, Z2 M ≤ max 1 (2 * ew2 / (3 - ew2))) ∧
      (∀ q : ℝ, 0 < q → ∀ M : ℕ, 1 ≤ M →
        q * Real.log (1 / c) - Real.log (1 / p_bad) ≤ (1 / (M : ℝ)) * Real.log (leafMom (-q) M))) ∧
    (let p_bad : ℝ := 1 / 100
     let c : ℝ := 1 / 100
     let wHi : ℝ := (1 - p_bad * c) / (1 - p_bad)
     let ew2 : ℝ := p_bad * c ^ 2 + (1 - p_bad) * wHi ^ 2
     let Z2 : ℕ → ℝ := Nat.rec 1 (fun _ z => (ew2 / 3) * z + (2 / 3) * ew2)
     let leafMom : ℝ → ℕ → ℝ := fun s M => (p_bad * c ^ s + (1 - p_bad) * wHi ^ s) ^ M
     wHi = 101 / 100 ∧
     ew2 = 10099 / 10000 ∧
     ew2 / 3 < 1 ∧
     (∀ M : ℕ, Z2 M ≤ 20198 / 19901) ∧
     (∀ q : ℝ, 1 < q → ∀ M : ℕ, 1 ≤ M →
       0 < (q - 1) * Real.log 100 ∧
       (q - 1) * Real.log 100 ≤ (1 / (M : ℝ)) * Real.log (leafMom (-q) M))) := by
  sorry

/-- **Theorem 5 (`SB #762`, Pure-Kernel Level-`B = 6` `p = 5` Fekete Floor & `d_cyl < 9 / 7`):**
At the unique `p = 5` twin root `α = s_*(5) ∈ (0, 1)` solving `2^α - 1 = 5^(α - 1)`, the exact
Fekete Krasikov spectral floor `ρ_*(5, s_*(5))` satisfies `632 / 1000 ≤ ρ_*(5, s_*(5))`,
yielding the finite-level worst-cylinder exponent `d_cyl(5, s_*(5)) = 1 - log_5 ρ_* < 9 / 7`
(`< 13 / 10 < 7 / 4`) despite diagonal `L^2`-supercriticality (`c_2 > 1`), giving an upper bound
on pointwise upper local dimensions via positive level-1 seed comparison (not a formalised `=`). -/
theorem p5_twin_pure_kernel_fekete_floor_and_alpha_max_lt_nine_sevenths :
    ∀ α : ℝ, 0 < α → α < 1 → (2 : ℝ) ^ α - 1 = (5 : ℝ) ^ (α - 1) →
      let cop5 : ℕ → Finset ℕ := fun k => (Finset.range (5 ^ k)).filter (fun r => r % 5 ≠ 0)
      let oddChild5 : ℕ → ℕ → ℕ := fun k r₀ =>
        ((((5 : ℤ) * (r₀ : ℤ) + 1) * (((5 ^ k + 1) / 2 : ℕ) : ℤ)) % ((5 ^ k : ℕ) : ℤ)).toNat
      let klStep5 : ℕ → (ℕ → ℝ) → ℕ → ℝ := fun k lam r =>
        let D := Nat.totient (5 ^ k)
        (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
          ∑ j ∈ Finset.range D,
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
              ∑ r₀ ∈ cop5 (k - 1), if oddChild5 k r₀ = (2 ^ j * r) % 5 ^ k then lam r₀ else 0
      let klIter5 : ℕ → ℕ → ℝ := Nat.rec (fun _ => 1) (fun m g => klStep5 (m + 2) g)
      let lam5 : ℝ := (5 : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)
      let hNorm5 : ℕ → ℕ → ℝ := fun M r => klIter5 M r / lam5 ^ M
      let minH5 : ℕ → ℝ := fun M => sInf ((fun r => hNorm5 M r) '' (cop5 (1 + M) : Set ℕ))
      let rhoStar : ℝ := ⨆ M : {M : ℕ // 1 ≤ M}, (minH5 M.1) ^ ((1 : ℝ) / (M.1 : ℝ))
      (632 / 1000 : ℝ) ≤ rhoStar ∧
        1 - Real.log rhoStar / Real.log 5 < (9 / 7 : ℝ) ∧
        1 - Real.log rhoStar / Real.log 5 < (13 / 10 : ℝ) ∧
        1 - Real.log rhoStar / Real.log 5 < (7 / 4 : ℝ) := by
  sorry

/-- **Theorem 6 (`SB #760`, El Jaouhari `SyracuseReport.density` <-> `statSyracuseDensity`
Definitional Bridge, `c = 5, k = 2` Twist Separation, & Conditional `MainTheoremA` Transfer):**
1. Non-vacuity witness for the geometric letter law `P(a) = 2^(-a)` on `ℕ+`;
2. Unconditional all-`k ≥ 1`, all-`3 ∤ c` equality `stat3 c (k - 1) r = ejDensity k (c⁻¹ * r)`;
3. Exact `k = 2, c = 1, 5` evaluations separating `c⁻¹ * r` from `c * r`, `-r`, and `r`;
4. Explicit conditional transfer (`[conditional_external_bridge]`): given El Jaouhari's externally
   audited uniform atom floor (`doi:10.5281/zenodo.23377671`), deduces `ρ_*(3, 1) = 1`. -/
theorem eljaouhari_syracuse_density_c_inv_twist_bridge_and_separation :
    let cop3 : ℕ → Finset ℕ := fun k => (Finset.range (3 ^ k)).filter (fun r => r % 3 ≠ 0)
    let oddChild3 : ℤ → ℕ → ℕ → ℕ := fun c k r₀ =>
      ((((3 : ℤ) * (r₀ : ℤ) + c) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) % ((3 ^ k : ℕ) : ℤ)).toNat
    let klStep3 : ℤ → ℕ → (ℕ → ℝ) → ℕ → ℝ := fun c k lam r =>
      let D := Nat.totient (3 ^ k)
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ)))⁻¹ *
        ∑ j ∈ Finset.range D,
          (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * (3 / 2 : ℝ) *
            ∑ r₀ ∈ cop3 (k - 1), if oddChild3 c k r₀ = (2 ^ j * r) % 3 ^ k then lam r₀ else 0
    let hNorm3 : ℤ → ℕ → ℕ → ℝ := fun c => Nat.rec (fun _ => 1) (fun m g => klStep3 c (m + 2) g)
    let seed3 : ℤ → ℕ → ℝ := fun c u =>
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, hNorm3 c 1 (u + j * 3)
    let stat3 : ℤ → ℕ → ℕ → ℝ := fun c => Nat.rec (seed3 c) (fun m g => klStep3 c (m + 2) g)
    (∃ letterLaw : PMF ℕ+, ∀ a : ℕ+, letterLaw a = (2 : ℝ≥0∞)⁻¹ ^ (a : ℕ)) ∧
    ∀ letterLaw : PMF ℕ+, (∀ a : ℕ+, letterLaw a = (2 : ℝ≥0∞)⁻¹ ^ (a : ℕ)) →
      let affineStep : (n : ℕ) → ℕ+ → ZMod (3 ^ n) → ZMod (3 ^ (n + 1)) := fun n a z =>
        ((2 : ZMod (3 ^ (n + 1))) ^ (a : ℕ))⁻¹ * (3 * (z.val : ZMod (3 ^ (n + 1))) + 1)
      let ejLaw : (n : ℕ) → PMF (ZMod (3 ^ n)) :=
        Nat.rec (PMF.pure 0) (fun n law => letterLaw.bind (fun a => law.map (affineStep n a)))
      let ejDensity : (n : ℕ) → ZMod (3 ^ n) → ℝ := fun n r =>
        (2 / 3 : ℝ) * (3 : ℝ) ^ n * (ejLaw n r).toReal
      (∀ k : ℕ, 1 ≤ k → ∀ c : ℤ, ¬ ((3 : ℤ) ∣ c) → ∀ r ∈ cop3 k,
        stat3 c (k - 1) r = ejDensity k ((c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k)))) ∧
      (stat3 1 1 7 = 4 / 21 ∧
        ejDensity 2 (7 : ZMod 9) = 4 / 21 ∧
        stat3 5 1 1 = 32 / 21 ∧
        ejDensity 2 ((5 : ZMod 9)⁻¹ * (1 : ZMod 9)) = 32 / 21 ∧
        ejDensity 2 ((5 : ZMod 9) * (1 : ZMod 9)) ≠ 32 / 21 ∧
        ejDensity 2 (-(1 : ZMod 9)) ≠ 32 / 21 ∧
        ejDensity 2 (1 : ZMod 9) ≠ 32 / 21) ∧
      ((∃ ℓ : ℝ, 0 < ℓ ∧ ∀ n : ℕ, 1 ≤ n → ∀ r ∈ cop3 n,
          ℓ ≤ ejDensity n (r : ZMod (3 ^ n))) →
        (⨆ M : {M : ℕ // 1 ≤ M},
          (sInf ((fun r => hNorm3 1 M.1 r) '' (cop3 (1 + M.1) : Set ℕ))) ^
            ((1 : ℝ) / (M.1 : ℝ))) = 1) := by
  sorry

end AtlasChallenge

/- APAF Bioinformatics | AtlasChallenge.lean | Approved | 2027-01-01 -/
