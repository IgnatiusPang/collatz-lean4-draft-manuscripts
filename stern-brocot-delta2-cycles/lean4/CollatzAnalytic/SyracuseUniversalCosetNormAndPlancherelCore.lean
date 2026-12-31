/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseUniversalCosetToeplitzBase
import CollatzAnalytic.SyracuseUniversalCosetOperatorNormBase
import CollatzAnalytic.SyracuseUniversalPlancherelBase
import CollatzAnalytic.SyracuseUniversalFourthMomentBase
import CollatzAnalytic.SyracuseUniversalReachabilityBase
import CollatzAnalytic.SyracuseUniversalOddPrimeSpectralAtlasCore
import Mathlib.Tactic

/-!
# Universal Odd-Prime-`p` Coset Operator Norm and Plancherel Core (`SB #759`)

Unconditional zero-axiom Lean `v4.36.0` umbrella module unifying the five standalone `SB #759`
Base modules (`SyracuseUniversalCosetToeplitzBase`, `SyracuseUniversalCosetOperatorNormBase`,
`SyracuseUniversalPlancherelBase`, `SyracuseUniversalFourthMomentBase`, and
`SyracuseUniversalReachabilityBase`) with `SB #758`
(`SyracuseUniversalOddPrimeSpectralAtlasCore`), completing all-Artin-odd-prime-`p` coverage
across every pillar of the `SB #752..#759` Syracuse Spectral Atlas:

1. **Pillar 1 (Coset Hermitian Toeplitz norm):** `p(p - 1)`-mode coset block-diagonalisation,
   exact secular-equation one-step operator norm `sigmaPlusP p α ∈ (max(1, √C_2(p, α)), √p)`,
   exact recovery of `SB #752` (`p = 3`) and `SB #756` (`p = 5`), and asymptotic sharpness.
2. **Pillar 2 (Affine-autocorrelation Plancherel):** zero non-primitive leakage, `(p - 1)`-fold
   symmetry, exact `L^2` Parseval and `L^4` Plancherel identities on `H_{M+1}^{(p)}`, and exact
   real-cone pullback kurtosis blow-up `((p^2 - 3p + 3) / (2p)) * p^(M - 1)`.
3. **Pillar 3 (Universal finite-`M` fourth moment):** integral-free exact identity matching
   `aliasingFactorP p (qMP p M α)` minus the strictly positive palindromic penalty
   `fourthMomentPenaltyP p M α`, strict third-moment Cauchy-Schwarz bound, convergence to
   `eFour (2^{-α})`, and recovery of `SB #753` (`p = 3`) and `SB #757` (`p = 5`).
4. **Pillar 4 (Artin-primitive full-unit reachability vs. obstructions):** universal one-step
   full-unit reachability excluding proper backward-trapped subshifts and proving
   `0 < minSyracuseDensity p c α M` for every Artin-primitive odd prime `p` (`p ∤ c`, `α > 0`),
   contrasted with dead-coset obstructions and vanishing kernels at `p = 7, 17` and the
   Wieferich prime obstruction at `p = 1093`.

Attribution: explicitly credits `rStation` `collatz_489` and `collatz_491` by `cassian_mahler`
for the prose `5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)`, and `collatz_420` /
`post/218` for `a = 5` uniqueness.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`, `unconditional_c_prime_gt_cramer_achieved = false`.
-/

namespace CollatzAnalytic

open Finset Filter Topology
open scoped BigOperators
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase

/-! ## Section 1: Private Helpers (`sb759Core_`) -/

private lemma sb759Core_coprime_mem {p k r : ℕ} (hlt : r < p ^ k) (hmod : r % p ≠ 0) :
    r ∈ coprimeModP p k :=
  coprimeModP_mem_iff.mpr ⟨hlt, hmod⟩

private lemma sb759Core_sigmaPlusP_recover {p : ℕ} {α s : ℝ}
    (h : sigmaPlusPSq p α = s) : sigmaPlusP p α = Real.sqrt s := by
  unfold sigmaPlusP; rw [h]

/-! ## Section 2: Pillar Recovery, Reachability Separation, & Non-Vacuity Witnesses -/

/-- Exact recovery of the `p = 3` (`SB #752`/`#753`) and `p = 5` (`SB #754`/`#756`/`#757`)
operator-norm, fourth-moment, and reachability pillars from the universal `SB #759` theorems. -/
theorem sb759_universal_recovers_p3_and_p5_pillars :
    (∀ α : ℝ, 0 < α →
      sigmaPlusPSq 3 α = sigmaPlusSq α ∧
      sigmaPlusPSq 5 α = sigmaPlus5Sq α ∧
      sigmaPlusP 3 α = sigmaPlus α ∧
      sigmaPlusP 5 α = sigmaPlus5 α) ∧
    (∀ M : ℕ, 1 ≤ M → ∀ α : ℝ, 0 < α →
      primMeanLam4P 3 M α = primMeanLam4 M α ∧
      primMeanLam4P 5 M α = primMeanLam4_5 M α) ∧
    (pStepKernel 5 = p5StepKernel) ∧
    (∀ q : ℝ,
      aliasingFactorP 3 q = (1 - q ^ 2) / (1 + q + q ^ 2) ∧
      aliasingFactorP 5 q = (2 + q - q ^ 3 - 2 * q ^ 4) / (2 * (1 + q + q ^ 2 + q ^ 3 + q ^ 4))) := by
  refine ⟨fun α hα => ?_, fun M hM α hα => exact_finite_M_fourth_momentP_recovers_p3_and_p5 M hM hα,
    p_reachability_recovers_p5, aliasingFactorP_three_and_five_eq⟩
  have h := sigmaPlusPSq_recovers_p3_and_p5 hα
  exact ⟨h.1, h.2, sb759Core_sigmaPlusP_recover h.1, sb759Core_sigmaPlusP_recover h.2⟩

/-- Sharp separation between full-unit one-step reachability on all 7 certified Artin-primitive
odd primes `{3, 5, 11, 13, 19, 29, 37}` and dead-coset / Wieferich reachability obstructions at
`p = 7, 17, 1093`. -/
theorem sb759_artin_vs_obstructed_reachability_separation :
    ((∀ c : ℤ, ¬ ((3 : ℤ) ∣ c) → ∀ α > 0, ∀ M : ℕ, 0 < minSyracuseDensity 3 c α M) ∧
      (∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ α > 0, ∀ M : ℕ, 0 < minSyracuseDensity 5 c α M) ∧
      (∀ c : ℤ, ¬ ((11 : ℤ) ∣ c) → ∀ α > 0, ∀ M : ℕ, 0 < minSyracuseDensity 11 c α M) ∧
      (∀ c : ℤ, ¬ ((13 : ℤ) ∣ c) → ∀ α > 0, ∀ M : ℕ, 0 < minSyracuseDensity 13 c α M) ∧
      (∀ c : ℤ, ¬ ((19 : ℤ) ∣ c) → ∀ α > 0, ∀ M : ℕ, 0 < minSyracuseDensity 19 c α M) ∧
      (∀ c : ℤ, ¬ ((29 : ℤ) ∣ c) → ∀ α > 0, ∀ M : ℕ, 0 < minSyracuseDensity 29 c α M) ∧
      (∀ c : ℤ, ¬ ((37 : ℤ) ∣ c) → ∀ α > 0, ∀ M : ℕ, 0 < minSyracuseDensity 37 c α M)) ∧
    ((1 ∈ coprimeModP 7 1 ∧ 3 ∈ coprimeModP 7 1 ∧
        (∀ j : ℕ, mul2PowP 7 1 j 1 ≠ 3) ∧
        (∀ α > 0, ∀ u ∈ coprimeModP 7 1, pStepKernel 7 1 1 α 3 u = 0) ∧
        (∀ α > 0, minSyracuseDensity 7 1 α 1 = 0 ∧ feketeKrasikovFloor 7 α = 0)) ∧
      (1 ∈ coprimeModP 17 1 ∧ 3 ∈ coprimeModP 17 1 ∧
        (∀ j : ℕ, mul2PowP 17 1 j 1 ≠ 3) ∧
        (∀ α > 0, ∀ u ∈ coprimeModP 17 1, pStepKernel 17 1 1 α 3 u = 0)) ∧
      (1 ∈ coprimeModP 1093 2 ∧ 1094 ∈ coprimeModP 1093 2 ∧
        (∀ j : ℕ, mul2PowP 1093 2 j 1 ≠ 1094) ∧
        orderOf (2 : ZMod (1093 ^ 2)) = 364)) := by
  have hord := artin_primitive_prime_witness_family
  have hobs := dead_coset_reachability_obstructions_p7_p17_p1093
  have hw := wieferich_prime_1093_obstruction
  exact ⟨⟨fun c hc α hα M => p_minSyracuseDensity_pos_all (by decide) (by decide) hord.1 c hc α hα M,
      fun c hc α hα M => p_minSyracuseDensity_pos_all (by decide) (by decide) hord.2.1 c hc α hα M,
      fun c hc α hα M => p_minSyracuseDensity_pos_all (by decide) (by decide) hord.2.2.1 c hc α hα M,
      fun c hc α hα M => p_minSyracuseDensity_pos_all (by decide) (by decide) hord.2.2.2.1 c hc α hα M,
      fun c hc α hα M => p_minSyracuseDensity_pos_all (by decide) (by decide) hord.2.2.2.2.1 c hc α hα M,
      fun c hc α hα M => p_minSyracuseDensity_pos_all (by decide) (by decide) hord.2.2.2.2.2.1 c hc α hα M,
      fun c hc α hα M => p_minSyracuseDensity_pos_all (by decide) (by decide) hord.2.2.2.2.2.2 c hc α hα M⟩,
    ⟨⟨hobs.1.1, hobs.1.2.1, hobs.1.2.2.1, hobs.1.2.2.2, fun _ hα => p7_dead_coset_fekete_zero hα⟩,
      hobs.2.1,
      ⟨hobs.2.2.1, hobs.2.2.2.1, hobs.2.2.2.2, hw.2.2.2.2.2.1⟩⟩⟩

/-- Concrete non-vacuity witnesses at `p = 11, M = 2, α = 1` (real-cone pullback
`L^2 = 11 / 2`, `L^4 = 1001 / 800`, `kurtosis = 91 / 2`, coset operator norm `sigmaPlusP 11 1`
bounds, exact fourth-moment penalty positivity and strict upper bound, and
`0 < pStepKernel 11 1 1 1 1 1`), obstructed prime witnesses at `p = 7, 17, 1093`, and literal
integer cycle foils (`3x + 1`, `3x + 5`, `3x - 1`, `5x + 1`, `5x + 3`, `5x - 1`). -/
theorem sb759_nonvacuity_witnesses :
    (let δ11 : ℕ → ℝ := fun w => (chiPPow 11 3 1 ((11 * w + 1) % 11 ^ 3)).re
     (∑ m' ∈ primModesPPow 11 3, ‖syracusePreSpectrumP 11 2 δ11 m'‖ ^ 2 = (11 / 2 : ℝ)) ∧
     (∑ m' ∈ primModesPPow 11 3, ‖syracusePreSpectrumP 11 2 δ11 m'‖ ^ 4 = (1001 / 800 : ℝ)) ∧
     (kurtosisPre2P 11 2 δ11 = (91 / 2 : ℝ)) ∧
     (max 1 (Real.sqrt (cTwoP 11 1)) < sigmaPlusP 11 1 ∧ sigmaPlusP 11 1 < Real.sqrt 11) ∧
     (∀ p M : ℕ, p = 11 → M = 2 →
       0 < fourthMomentPenaltyP p M 1 ∧
       primMeanLam4P p M 1 =
         eFour ((2 : ℝ) ^ (-(1 : ℝ))) * (aliasingFactorP p (qMP p M 1) - fourthMomentPenaltyP p M 1) ∧
       primMeanLam4P p M 1 < eFour ((2 : ℝ) ^ (-(1 : ℝ)))) ∧
     (∀ p m₀ : ℕ, p = 11 → m₀ = 1 → 0 < pStepKernel p m₀ 1 1 1 1)) ∧
    ((∀ α > 0, ∀ u ∈ coprimeModP 7 1, pStepKernel 7 1 1 α 3 u = 0) ∧
      (∀ α > 0, ∀ u ∈ coprimeModP 17 1, pStepKernel 17 1 1 α 3 u = 0) ∧
      (∀ j : ℕ, mul2PowP 1093 2 j 1 ≠ 1094)) ∧
    ((3 * (1 : ℤ) + 1 = 2 ^ 2 * 1) ∧
      (¬ ((3 : ℤ) ∣ 5) ∧ 3 * (1 : ℤ) + 5 = 2 ^ 3 * 1 ∧ 3 * (5 : ℤ) + 5 = 2 ^ 2 * 5) ∧
      (¬ ((3 : ℤ) ∣ -1) ∧ 3 * (5 : ℤ) - 1 = 2 ^ 1 * 7 ∧ 3 * (7 : ℤ) - 1 = 2 ^ 2 * 5) ∧
      (¬ ((5 : ℤ) ∣ 1) ∧ 5 * (13 : ℤ) + 1 = 2 ^ 1 * 33 ∧ 5 * (33 : ℤ) + 1 = 2 ^ 1 * 83 ∧
        5 * (83 : ℤ) + 1 = 2 ^ 5 * 13) ∧
      (¬ ((5 : ℤ) ∣ 3) ∧ 5 * (1 : ℤ) + 3 = 2 ^ 3 * 1) ∧
      (¬ ((5 : ℤ) ∣ -1) ∧ 5 * (1 : ℤ) - 1 = 2 ^ 2 * 1)) := by
  have hord11 := artin_primitive_prime_witness_family.2.2.1
  have hpl := real_cone_pullback_blowupP (p := 11) (by decide) (by decide) hord11 2 (by decide)
  have hL2 : ∑ m' ∈ primModesPPow 11 3,
      ‖syracusePreSpectrumP 11 2 (fun w => (chiPPow 11 3 1 ((11 * w + 1) % 11 ^ 3)).re) m'‖ ^ 2 =
      (11 / 2 : ℝ) := hpl.2.2.2.1.trans (by norm_num)
  have hL4 : ∑ m' ∈ primModesPPow 11 3,
      ‖syracusePreSpectrumP 11 2 (fun w => (chiPPow 11 3 1 ((11 * w + 1) % 11 ^ 3)).re) m'‖ ^ 4 =
      (1001 / 800 : ℝ) := hpl.2.2.2.2.1.trans (by norm_num)
  have hkurt : kurtosisPre2P 11 2 (fun w => (chiPPow 11 3 1 ((11 * w + 1) % 11 ^ 3)).re) =
      (91 / 2 : ℝ) := hpl.2.2.2.2.2.trans (by norm_num)
  have hsig := sigmaPlusPSq_universal_bounds (p := 11) (by decide) (by decide) (α := 1) (by norm_num)
  have hfm_all : ∀ p M : ℕ, p = 11 → M = 2 →
      0 < fourthMomentPenaltyP p M 1 ∧
      primMeanLam4P p M 1 =
        eFour ((2 : ℝ) ^ (-(1 : ℝ))) * (aliasingFactorP p (qMP p M 1) - fourthMomentPenaltyP p M 1) ∧
      primMeanLam4P p M 1 < eFour ((2 : ℝ) ^ (-(1 : ℝ))) := fun p M hp hM => by
    have hpr : p.Prime := by rw [hp]; norm_num
    have hodd : p % 2 = 1 := by rw [hp]
    have hM1 : 1 ≤ M := by rw [hM]; norm_num
    exact ⟨fourthMomentPenaltyP_pos hpr hodd M hM1 one_pos,
      exact_finite_M_fourth_momentP hpr hodd M hM1 one_pos,
      (strict_fourth_and_third_moment_boundsP hpr hodd one_pos).2.1 M hM1⟩
  have hk11 : ∀ p m₀ : ℕ, p = 11 → m₀ = 1 → 0 < pStepKernel p m₀ 1 1 1 1 :=
    fun p m₀ hp hm₀ => by
      have hpr : p.Prime := by rw [hp]; norm_num
      have hodd : p % 2 = 1 := by rw [hp]
      have hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) := by rw [hp]; exact hord11
      have hm1 : 1 ≤ m₀ := by rw [hm₀]
      have hc : ¬ ((p : ℤ) ∣ 1) := by rw [hp]; decide
      have hr2 : 1 ∈ coprimeModP p (m₀ + 1) := by
        rw [hp, hm₀]; exact sb759Core_coprime_mem (by norm_num) (by decide)
      have hr1 : 1 ∈ coprimeModP p m₀ := by
        rw [hp, hm₀]; exact sb759Core_coprime_mem (by norm_num) (by decide)
      exact p_one_step_full_unit_reachability hpr hodd hord m₀ hm1 1 hc 1 one_pos 1 hr2 1 hr1
  have hobs := dead_coset_reachability_obstructions_p7_p17_p1093
  have hfoils := sb758_nonvacuity_witnesses.2
  exact ⟨⟨hL2, hL4, hkurt,
      ⟨by simpa using hsig.2.2.2.1, by simpa using hsig.2.2.2.2⟩,
      hfm_all, hk11⟩,
    ⟨hobs.1.2.2.2, hobs.2.1.2.2.2, hobs.2.2.2.2⟩,
    hfoils⟩

/-! ## Section 3: Principal `SB #759` Bundle Theorem -/

/-- Principal `SB #759` universal odd-prime-`p` coset operator norm, affine-autocorrelation
Plancherel kurtosis blow-up, finite-`M` primitive fourth moment, and Artin-primitive full-unit
reachability bundle theorem, uniting all five `SB #759` Base modules with `SB #758`.

Explicitly credits `rStation` `collatz_489` and `collatz_491` by `cassian_mahler` for the prose
`5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)`, and `collatz_420` / `post/218` for
`a = 5` uniqueness. Closure posture: `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`, `p5_twin_q1_closed_ours = false`. -/
theorem sb759_universal_odd_prime_coset_norm_and_plancherel_core :
    -- 1. Universal Artin-primitive odd-prime coset norm, Plancherel kurtosis, & full reachability
    (∀ {p : ℕ}, p.Prime → p % 2 = 1 →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      -- 1a. Coset secular operator norm & asymptotic sharpness
      ((∀ α : ℝ, 0 < α →
          max 1 (Real.sqrt (cTwoP (p : ℝ) α)) < sigmaPlusP p α ∧
          sigmaPlusP p α < Real.sqrt (p : ℝ)) ∧
        (∀ M : ℕ, 2 ≤ M → ∀ c : ℤ, ¬ ((p : ℤ) ∣ c) → ∀ α : ℝ, 0 < α → ∀ f : ℕ → ℂ,
          Real.sqrt (∑ m' ∈ primModesPPow p (M + 1),
            ‖∑ m ∈ primModesPPow p M, syracuseStepOperatorMatrixP p M c α m' m * f m‖ ^ 2) ≤
            sigmaPlusP p α * Real.sqrt (∑ m ∈ primModesPPow p M, ‖f m‖ ^ 2)) ∧
        (∀ c : ℤ, ¬ ((p : ℤ) ∣ c) → ∀ α : ℝ, 0 < α →
          ∃ f : ℕ → ℕ → ℂ, (∀ M : ℕ, 2 ≤ M → 0 < ∑ m ∈ primModesPPow p M, ‖f M m‖ ^ 2) ∧
            Tendsto (fun M : ℕ =>
              (∑ m' ∈ primModesPPow p (M + 1),
                ‖∑ m ∈ primModesPPow p M, syracuseStepOperatorMatrixP p M c α m' m * f M m‖ ^ 2) /
              (∑ m ∈ primModesPPow p M, ‖f M m‖ ^ 2)) atTop (nhds (sigmaPlusPSq p α)))) ∧
      -- 1b. Affine-autocorrelation Plancherel & real-cone pullback kurtosis blow-up
      (∀ M : ℕ, 2 ≤ M →
        (∀ δ : ℕ → ℝ, ZeroFibreSumP p M δ →
          (∑ m' ∈ primModesPPow p (M + 1), ‖syracusePreSpectrumP p M δ m'‖ ^ 2 =
            ((p : ℝ) ^ 2 / (((p - 1) * p ^ M : ℕ) : ℝ)) * affineAutocorrP p M δ 1) ∧
          (∑ m' ∈ primModesPPow p (M + 1), ‖syracusePreSpectrumP p M δ m'‖ ^ 4 =
            ((p : ℝ) ^ 4 / (((p - 1) * p ^ M : ℕ) : ℝ) ^ 3) *
              ∑ t ∈ subHPPow p M, (affineAutocorrP p M δ t) ^ 2)) ∧
        (let δ_pullP : ℕ → ℝ := fun w => (chiPPow p (M + 1) 1 ((p * w + 1) % p ^ (M + 1))).re
         kurtosisPre2P p M δ_pullP =
           ((p : ℝ) ^ 2 - 3 * (p : ℝ) + 3) / (2 * (p : ℝ)) * (p : ℝ) ^ (M - 1))) ∧
      -- 1c. Universal one-step full-unit reachability & strict density positivity
      ((∀ m₀ ≥ 1, ∀ c : ℤ, ¬ ((p : ℤ) ∣ c) → ∀ α > 0,
          ∀ r ∈ coprimeModP p (m₀ + 1), ∀ u ∈ coprimeModP p m₀,
            0 < pStepKernel p m₀ c α r u) ∧
        (∀ m₀ ≥ 1, ∀ c : ℤ, ¬ ((p : ℤ) ∣ c) → ∀ α > 0,
          ∀ S ⊆ coprimeModP p m₀, S.Nonempty → S ≠ coprimeModP p m₀ →
            ∀ r ∈ coprimeModP p (m₀ + 1), ∃ u ∈ coprimeModP p m₀ \ S,
              0 < pStepKernel p m₀ c α r u) ∧
        (∀ c : ℤ, ¬ ((p : ℤ) ∣ c) → ∀ α > 0, ∀ M : ℕ, 0 < minSyracuseDensity p c α M))) ∧
    -- 2. Universal finite-M primitive fourth-moment identity, strict bounds, & limit
    (∀ {p : ℕ}, p.Prime → p % 2 = 1 → ∀ α : ℝ, 0 < α →
      (∀ M : ℕ, 1 ≤ M →
        primMeanLam4P p M α =
          eFour ((2 : ℝ) ^ (-α)) * (aliasingFactorP p (qMP p M α) - fourthMomentPenaltyP p M α) ∧
        0 < fourthMomentPenaltyP p M α ∧
        primMeanLam4P p M α < eFour ((2 : ℝ) ^ (-α)) ∧
        primMeanLam3P p M α < Real.sqrt (eTwo ((2 : ℝ) ^ (-α)) * eFour ((2 : ℝ) ^ (-α)))) ∧
      Tendsto (fun M : ℕ => primMeanLam4P p M α) atTop (nhds (eFour ((2 : ℝ) ^ (-α))))) ∧
    -- 3. Exact p = 3 / p = 5 recovery, Artin vs. obstructed separation, & non-vacuity witnesses
    ((∀ α : ℝ, 0 < α → sigmaPlusP 3 α = sigmaPlus α ∧ sigmaPlusP 5 α = sigmaPlus5 α) ∧
      (∀ M : ℕ, 1 ≤ M → ∀ α : ℝ, 0 < α →
        primMeanLam4P 3 M α = primMeanLam4 M α ∧ primMeanLam4P 5 M α = primMeanLam4_5 M α) ∧
      (pStepKernel 5 = p5StepKernel) ∧
      (∀ α > 0, ∀ u ∈ coprimeModP 7 1, pStepKernel 7 1 1 α 3 u = 0) ∧
      (∀ α > 0, ∀ u ∈ coprimeModP 17 1, pStepKernel 17 1 1 α 3 u = 0) ∧
      (∀ j : ℕ, mul2PowP 1093 2 j 1 ≠ 1094) ∧
      (let δ11 : ℕ → ℝ := fun w => (chiPPow 11 3 1 ((11 * w + 1) % 11 ^ 3)).re
       ∑ m' ∈ primModesPPow 11 3, ‖syracusePreSpectrumP 11 2 δ11 m'‖ ^ 2 = (11 / 2 : ℝ) ∧
       ∑ m' ∈ primModesPPow 11 3, ‖syracusePreSpectrumP 11 2 δ11 m'‖ ^ 4 = (1001 / 800 : ℝ) ∧
       kurtosisPre2P 11 2 δ11 = (91 / 2 : ℝ) ∧
       ∀ p m₀ : ℕ, p = 11 → m₀ = 1 → 0 < pStepKernel p m₀ 1 1 1 1)) := by
  have hrec := sb759_universal_recovers_p3_and_p5_pillars
  obtain ⟨⟨hL2, hL4, hkurt, _, _, hk11⟩, ⟨h7, h17, h1093⟩, _⟩ := sb759_nonvacuity_witnesses
  refine ⟨fun {p} hp hp_odd hord =>
      ⟨⟨fun α hα => (sigmaPlusPSq_universal_bounds hp hp_odd hα).2.2.2,
        fun M hM c hc α hα f =>
          (syracuse_step_operatorP_l2_norm_le_sigmaPlusP hp hp_odd hord M hM c hc hα f).2,
        fun c hc α hα =>
          syracuse_step_operatorP_norm_asymptotic_sharpness hp hp_odd hord c hc hα⟩,
      fun M hM =>
        ⟨fun δ hδ => parseval_l2_and_plancherel_l4P hp hp_odd hord M hM δ hδ,
          (real_cone_pullback_blowupP hp hp_odd hord M hM).2.2.2.2.2⟩,
      ⟨p_one_step_full_unit_reachability hp hp_odd hord,
        p_no_proper_backward_trapped_subshift hp hp_odd hord,
        p_minSyracuseDensity_pos_all hp hp_odd hord⟩⟩,
    fun {p} hp hp_odd α hα => by
      have hb := strict_fourth_and_third_moment_boundsP hp hp_odd hα
      exact ⟨fun M hM => ⟨exact_finite_M_fourth_momentP hp hp_odd M hM hα,
          fourthMomentPenaltyP_pos hp hp_odd M hM hα, hb.2.1 M hM, hb.2.2.2.1 M hM⟩,
        hb.2.2.2.2⟩,
    ⟨fun α hα => ⟨(hrec.1 α hα).2.2.1, (hrec.1 α hα).2.2.2⟩,
      hrec.2.1, hrec.2.2.1, h7, h17, h1093, ⟨hL2, hL4, hkurt, hk11⟩⟩⟩

end CollatzAnalytic

/-!
APAF Bioinformatics | SyracuseUniversalCosetNormAndPlancherelCore.lean | Approved | 2026-12-31
-/
