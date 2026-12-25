/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KrasikovMultiplicativeConvolutionBase
import CollatzAnalytic.KrasikovDirichletConductorShiftBase
import CollatzAnalytic.KrasikovConductorCascadeBase

/-!
# Exact Multiplicative Convolution, Dirichlet Envelope, & Conductor-Shift Rigidity (`#651`)

Principal declaration `#651` (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`) unifying Bases 1, 2, and 3:

1. **All-odd-prime (`p ≥ 3`) Multiplicative Convolution & Young Non-Concentration (Base 1):**
   * `sigma_eq_geomKernel_mul_conv_tau`, `sigma_le_geomKernel_zero`,
     `sigma_lq_sum_le_geomKernel_lq`, `sigma_l2_sum_le_closed_form`,
     `shannonEntropy_ge_geomKernel_entropy`, `shannonEntropy_sub_tau_eq_weightedJS_div`,
     `shannonEntropy_step_identity`, and `p3_alpha1_level1_sandwich`.
2. **Primitive-Root Dirichlet-Fourier Envelope & Exact `C_k` Coupling (Base 2):**
   * `dirichletHat_sigma_eq_mul`, `dirichletHat_sigma_norm_le_envelope`,
     `dirichletHat_sigma_parity_le`, `dirichletHat_tau_eq_sum_conductorShift`,
     `conductorShiftMatrix_row_orthogonality`, and `conductorShiftMatrix_zero_col`.
3. **Conductor-Shift Nilpotency, Haar Rigidity, & Primitive Shell Cascade (Base 3):**
   * `conductorShiftMatrix_eq_zero_of_cond_le`, `conductorShiftMatrix_prim_vanishes_on_imprim`,
     `conductorShiftMatrix_imprim_nilpotent`, `primShellEnergy_cascade`,
     `p3_alpha1_primShellEnergy_boost`, and `locally_constant_haar_rigidity`.
-/

namespace CollatzAnalytic.KrasikovConvolutionConductorRigidityCore

noncomputable section

open scoped BigOperators Classical
open Complex Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase
open CollatzAnalytic.KrasikovMultiplicativeConvolutionBase
open CollatzAnalytic.KrasikovDirichletConductorShiftBase
open CollatzAnalytic.KrasikovConductorCascadeBase

/-- **Principal Declaration `#651` (`krasikov_convolution_dirichlet_envelope_and_conductor_shift_core`):**
Bundles unconditional (`0` axioms; `collatz_conjecture_closed = false`) exact multiplicative
convolution, Young `ℓ^∞ / ℓ^2 / ℓ^q` non-concentration, Shannon entropy floor and increment law,
`p = 3, α = 1` level-1 `[1/3, 2/3]` sandwich, Dirichlet-Fourier spectral envelope and parity
ceiling, exact conductor-shift vanishing, strict imprimitive nilpotency, locally-constant Haar
rigidity, and weighted/uniform primitive shell energy cascades. -/
theorem krasikov_convolution_dirichlet_envelope_and_conductor_shift_core :
    -- (1) All odd primes p ≥ 3: convolution, Young ceilings, entropy floor & step identity
    (∀ {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α → 0 < μ → μ ≤ kirchhoffLamP p α →
      IsProjectiveProbSystem p σ →
      (∀ u ∈ coprimeModP p k,
        ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
          (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u) →
      1 ≤ k →
      (∀ u ∈ coprimeModP p k,
        σ k u = ∑ j ∈ Finset.range (twoOrderP p k),
          geomKernelP p k α j * s1PullbackTau p k c α μ σ (div2PowP p k j u)) ∧
      (∀ u ∈ coprimeModP p k,
        σ k u ≤ (1 - (2 : ℝ) ^ (-α)) / (1 - (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α))) ∧
      (∑ u ∈ coprimeModP p k, (σ k u) ^ 2 ≤
        ((1 - (2 : ℝ) ^ (-α)) / (1 + (2 : ℝ) ^ (-α))) *
          ((1 + (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α)) / (1 - (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α)))) ∧
      (∀ q : ℝ, 1 ≤ q →
        ∑ u ∈ coprimeModP p k, (σ k u) ^ q ≤
          ∑ j ∈ Finset.range (twoOrderP p k), (geomKernelP p k α j) ^ q) ∧
      (∑ j ∈ Finset.range (twoOrderP p k), Real.negMulLog (geomKernelP p k α j) ≤
        shannonEntropy (coprimeModP p k) (σ k)) ∧
      (let w₀ : ℝ := (2 : ℝ) ^ (-α)
       let w₁ : ℝ := 1 - w₀
       let P₀ : ℕ → ℝ := fun u => σ k (div2ModP p k u)
       let P₁ : ℕ → ℝ := s1PullbackTau p k c α μ σ
       shannonEntropy (coprimeModP p k) (σ k) - shannonEntropy (coprimeModP p k) P₁ =
         weightedJS (coprimeModP p k) w₀ w₁ P₀ P₁ / w₁) ∧
      (let m₁ : ℝ := μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α
       let w₀ : ℝ := (2 : ℝ) ^ (-α)
       let w₁ : ℝ := 1 - w₀
       let P₀ : ℕ → ℝ := fun u => σ k (div2ModP p k u)
       let P₁ : ℕ → ℝ := s1PullbackTau p k c α μ σ
       let S₁c := coprimeModP p (k + 1) \ oddChildLevel2Shell p c k
       let P₁c : ℕ → ℝ := fun r => σ (k + 1) r / (1 - m₁)
       shannonEntropy (coprimeModP p (k + 1)) (σ (k + 1)) -
           shannonEntropy (coprimeModP p k) (σ k) =
         (Real.negMulLog m₁ + Real.negMulLog (1 - m₁)) -
           m₁ * (weightedJS (coprimeModP p k) w₀ w₁ P₀ P₁ / w₁) +
           (1 - m₁) * (shannonEntropy S₁c P₁c - shannonEntropy (coprimeModP p k) (σ k)))) ∧
    -- (2) Unconditional p = 3, α = 1 level-1 [1/3, 2/3] sandwich & shell boost
    (∀ {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ → ℝ},
      ¬ ((3 : ℤ) ∣ c) → 0 < μ → IsProjectiveProbSystem 3 σ →
      (∀ u ∈ coprimeModP 3 1,
        ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ 2 (oddChildModP 3 c 2 u) +
          (2 : ℝ) ^ (-(1 : ℝ)) * σ 1 (div2ModP 3 1 u) = σ 1 u) →
      (∀ u ∈ coprimeModP 3 1, (1 / 3 : ℝ) ≤ σ 1 u ∧ σ 1 u ≤ 2 / 3) ∧
      3 * μ ^ 2 * primShellEnergy 3 1 σ ≤ primShellEnergy 3 2 σ) ∧
    -- (3) Primitive-root primes: spectral envelope, parity cap, conductor shift, nilpotency, cascade
    (∀ {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      0 < α → 0 < μ → IsProjectiveProbSystem p σ →
      (∀ u ∈ coprimeModP p k,
        ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
          (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u) →
      1 ≤ k →
      (∀ t : ℕ, ‖dirichletHatP p k (σ k) t‖ ≤
        (1 - (2 : ℝ) ^ (-α)) / ‖(1 : ℂ) - (((2 : ℝ) ^ (-α) : ℝ) : ℂ) * dirichletCharP p k t 2‖) ∧
      ‖dirichletHatP p k (σ k) (Nat.totient (p ^ k) / 2)‖ ≤
        ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1) ∧
      (∀ t₁ t₂ : ℕ, t₁ < Nat.totient (p ^ k) → t₂ < Nat.totient (p ^ k) →
        ∑ s ∈ Finset.range (Nat.totient (p ^ (k + 1))),
          conductorShiftMatrix p k c t₁ s * star (conductorShiftMatrix p k c t₂ s) =
            if t₁ = t₂ then (1 / (p : ℂ)) else 0) ∧
      (∀ m t s : ℕ, 1 ≤ m → m ≤ k → 0 < t → t < Nat.totient (p ^ k) →
        p ^ (k + 1 - m) ∣ s → (m = 1 ∨ ¬ (p ^ (k + 1 - m) ∣ t)) →
        conductorShiftMatrix p k c t s = 0) ∧
      (let Dk := Nat.totient (p ^ k)
       let W : Matrix (Fin (Dk - 1)) (Fin (Dk - 1)) ℂ :=
         fun i j => conductorShiftMatrix p k c (i.val + 1) (p * (j.val + 1))
       W ^ k = 0) ∧
      (let m₁ : ℝ := μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α
       (μ ^ 2 / (p : ℝ) ^ (2 * α - 1)) *
         ∑ t ∈ primFreqSetP p k,
           ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 * ‖dirichletHatP p k (σ k) t‖ ^ 2 ≤
         primShellEnergy p (k + 1) σ ∧
       (p : ℝ) * m₁ ^ 2 * primShellEnergy p k σ ≤ primShellEnergy p (k + 1) σ)) ∧
    -- (4) Locally-constant Haar rigidity across all levels k ≥ 1
    (∀ {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      0 < α → 0 < μ → IsProjectiveProbSystem p σ →
      (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
        ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
          (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u) →
      (∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, K < m → primShellEnergy p m σ = 0) →
      (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k, σ k u = haarProbSystem p k u) ∧
      μ = kirchhoffLamP p α) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p k c α μ σ hp hp_odd hc hα hμ hμ_le hproj heq hk
    exact ⟨sigma_eq_geomKernel_mul_conv_tau hp hp_odd hα hμ heq hk,
      sigma_le_geomKernel_zero hp hp_odd hc hα hμ hproj heq hk,
      sigma_l2_sum_le_closed_form hp hp_odd hc hα hμ hproj heq hk,
      fun q hq => sigma_lq_sum_le_geomKernel_lq hp hp_odd hc hα hμ hq hproj heq hk,
      shannonEntropy_ge_geomKernel_entropy hp hp_odd hc hα hμ hproj heq hk,
      shannonEntropy_sub_tau_eq_weightedJS_div hp hp_odd hα hμ heq hk,
      shannonEntropy_step_identity hp hp_odd hc hα hμ hμ_le hproj heq hk⟩
  · intro c μ σ hc hμ hproj heq
    exact ⟨p3_alpha1_level1_sandwich hc hμ hproj heq,
      p3_alpha1_primShellEnergy_boost hc hμ heq⟩
  · intro p k c α μ σ hp hp_odd hc hord2 hα hμ hproj heq hk
    exact ⟨dirichletHat_sigma_norm_le_envelope hp hp_odd hc hord2 hα hμ hproj heq hk,
      dirichletHat_sigma_parity_le hp hp_odd hc hord2 hα hμ hproj heq hk,
      fun t₁ t₂ ht₁ ht₂ => conductorShiftMatrix_row_orthogonality hp hp_odd hc hord2 hk ht₁ ht₂,
      fun m t s hm1 hmk ht0 ht hs ht_nd =>
        conductorShiftMatrix_eq_zero_of_cond_le hp hp_odd hc hord2 hk hm1 hmk ht0 ht hs ht_nd,
      conductorShiftMatrix_imprim_nilpotent hp hp_odd hc hord2 hk,
      primShellEnergy_cascade hp hp_odd hc hord2 hα hμ heq hk⟩
  · intro p c α μ σ hp hp_odd hc hord2 hα hμ hproj heq hloc
    exact locally_constant_haar_rigidity hp hp_odd hc hord2 hα hμ hproj heq hloc

end

end CollatzAnalytic.KrasikovConvolutionConductorRigidityCore

/- APAF Bioinformatics | KrasikovConvolutionConductorRigidityCore.lean | Approved | 2026-12-24 -/
