/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KrasikovWordConservationBase
import CollatzAnalytic.KrasikovCycleDecayAndKakutaniBase
import CollatzAnalytic.KrasikovPlancherelEnergyBase
import CollatzAnalytic.KrasikovTwoMapDivergenceBase

/-!
# Parity-Word Conservation, `p`-Adic Cycle Decay, & Energy Divergence (`#652`)

Principal declaration `#652` (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`) unifying Bases 1, 2, and 3:

1. **All-odd-prime (`p ≥ 3`) Parity-Word Conservation (Base 1):**
   * `wordLiftState_image_eq_wordShellFinset`, `wordShellMass_k_independent`,
     `sigma_eq_wordLift_sum`, `wordShell_conservation`, `sigma_wordLift_le`, and
     `twoMapCollatzIter_adjoint_eq`.
2. **`p`-Adic Periodic-Orbit Decay & Kakutani Suppression (Base 2):**
   * `wordLiftState_periodicWordPoint`, `sigma_periodicWordPoint_iter_le`,
     `sigma_periodicWordPoint_tendsto_zero`, `periodicWordPoint_pos_atom_mu_floor`,
     `kakutaniCorner_oddChild_fixed`, `kakutaniCornerP_three_one`,
     `sigma_kakutaniCorner_exp_decay`, and `sigma_p3_alpha1_kakutaniCorner_le`
     (inverting `DE-0136`).
3. **Plancherel Primitive-Shell Decomposition & Unconditional `p = 3, α = 1` Divergences (Base 3):**
   * `plancherel_primShell_decomposition`, `four_tv_sq_le_sum_primShellEnergy`,
     `young_plancherel_primShell_ceiling`, `haarKL_ge_tv_log_bound`,
     `haarLq_ge_tv_power_bound`, `p3_twoMap_eigenmeasure_tv_tendsto_one_of_lt_one`,
     `p3_twoMap_haarKL_tendsto_atTop_of_lt_one`, `p3_twoMap_haarLq_tendsto_atTop_of_lt_one`,
     `p3_twoMap_sum_primShellEnergy_tendsto_atTop_of_lt_one`, and
     `p3_twoMap_bounded_criteria_eq_one`.
-/

namespace CollatzAnalytic.KrasikovWordConservationCycleDecayAndEnergyDivergenceCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapWordExpansionBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase
open CollatzAnalytic.KrasikovMultiplicativeConvolutionBase
open CollatzAnalytic.KrasikovDirichletConductorShiftBase
open CollatzAnalytic.KrasikovWordConservationBase
open CollatzAnalytic.KrasikovCycleDecayAndKakutaniBase
open CollatzAnalytic.KrasikovPlancherelEnergyBase
open CollatzAnalytic.KrasikovTwoMapDivergenceBase

/-- **Principal Declaration `#652` (`krasikov_word_conservation_cycle_decay_and_energy_divergence_core`):**
Bundles unconditional (`0` axioms; `collatz_conjecture_closed = false`) `n`-step parity-word
adjoint conservation, `p`-adic periodic-orbit cylinder decay and Kakutani-corner exponential
suppression (inverting `DE-0136`), exact Plancherel primitive-shell decomposition and TV/KL/`L^q`
lower bounds, and unconditional `p = 3, α = 1, 0 < μ < 1` divergence of `haarKL`, `L^q(Haar)`,
and `∑ E_prim` together with exact `μ = 1` boundedness criteria. -/
theorem krasikov_word_conservation_cycle_decay_and_energy_divergence_core :
    -- (1) All odd primes p ≥ 3: exact n-step word-adjoint identity, conservation & cylinder decay
    (∀ {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α → 0 < μ →
      IsProjectiveProbSystem p σ →
      (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
        ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
          (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u) →
      (∀ n k₀ u : ℕ, 1 ≤ k₀ → u ∈ coprimeModP p k₀ →
        σ k₀ u = ∑ w : Fin n → Bool,
          (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn w) *
            σ (k₀ + wordOnes (List.ofFn w)) (wordLiftState p c k₀ u (List.ofFn w))) ∧
      (∀ n : ℕ,
        ∑ w : Fin n → Bool,
          (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn w) *
            (∑ r ∈ wordShellFinset p c 1 (List.ofFn w), σ (1 + wordOnes (List.ofFn w)) r) = 1) ∧
      (∀ n : ℕ,
        ∑ r ∈ coprimeModP p (1 + n), σ (1 + n) r * twoMapCollatzIter p c α μ 1 (fun _ => 1) n r = 1) ∧
      (∀ w : List Bool, 1 ≤ wordOnes w →
        ((2 : ℝ) ^ ((w.length : ℝ) * α) * μ ^ wordOnes w < (p : ℝ) ^ ((wordOnes w : ℝ) * α) →
          Tendsto (fun r : ℕ => σ (1 + r) (periodicWordPoint p c w (1 + r))) atTop (𝓝 0)) ∧
        ((∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, 1 ≤ r → δ ≤ σ r (periodicWordPoint p c w r)) →
          (p : ℝ) ^ ((wordOnes w : ℝ) * α) ≤ (2 : ℝ) ^ ((w.length : ℝ) * α) * μ ^ wordOnes w)) ∧
      (∀ n : ℕ,
        σ (n + 1) (kakutaniCornerP p c (n + 1)) ≤
          (μ * (2 / (p : ℝ)) ^ α) ^ n * σ 1 (kakutaniCornerP p c 1))) ∧
    -- (2) p = 3, α = 1 Kakutani-corner suppression inverting DE-0136
    (∀ {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ → ℝ},
      ¬ ((3 : ℤ) ∣ c) → 0 < μ → μ ≤ 1 → IsProjectiveProbSystem 3 σ →
      (∀ j : ℕ, 1 ≤ j → ∀ u ∈ coprimeModP 3 j,
        ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ (j + 1) (oddChildModP 3 c (j + 1) u) +
          (2 : ℝ) ^ (-(1 : ℝ)) * σ j (div2ModP 3 j u) = σ j u) →
      (∀ r : ℕ, 1 ≤ r → kakutaniCornerP 3 1 r = 3 ^ r - 1) ∧
      (∀ n : ℕ,
        σ (n + 1) (kakutaniCornerP 3 c (n + 1)) ≤ μ ^ n * (2 / 3 : ℝ) ^ (n + 1) ∧
        σ (n + 1) (kakutaniCornerP 3 c (n + 1)) ≤ (2 / 3 : ℝ) ^ (n + 1))) ∧
    -- (3) Primitive-root primes: Plancherel primitive-shell decomposition & 4 TV^2 <= sum E_prim
    (∀ {p k : ℕ} {σ : ℕ → ℕ → ℝ},
      p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      IsProjectiveProbSystem p σ → 1 ≤ k →
      (Nat.totient (p ^ k) : ℝ) * ∑ u ∈ coprimeModP p k, (σ k u) ^ 2 =
        1 + ∑ m ∈ Finset.Icc 1 k, primShellEnergy p m σ ∧
      4 * (finsetTV p k (σ k)) ^ 2 ≤ ∑ m ∈ Finset.Icc 1 k, primShellEnergy p m σ) ∧
    -- (4) Unconditional p = 3, α = 1 divergences (0 < μ < 1) & exact μ = 1 boundedness criteria
    (∀ {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ → ℝ},
      ¬ ((3 : ℤ) ∣ c) → 0 < μ → μ < 1 → IsProjectiveProbSystem 3 σ →
      (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
        ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ (k + 1) (oddChildModP 3 c (k + 1) u) +
          (2 : ℝ) ^ (-(1 : ℝ)) * σ k (div2ModP 3 k u) = σ k u) →
      Tendsto (fun M : ℕ => finsetTV 3 (1 + M) (σ (1 + M))) atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ => haarKL 3 (1 + M) (σ (1 + M))) atTop atTop ∧
      Tendsto (fun M : ℕ => ∑ m ∈ Finset.Icc 1 (1 + M), primShellEnergy 3 m σ) atTop atTop ∧
      (∀ q : ℝ, 1 < q →
        Tendsto (fun M : ℕ =>
          ((coprimeModP 3 (1 + M)).card : ℝ) ^ (q - 1) *
            ∑ u ∈ coprimeModP 3 (1 + M), (σ (1 + M) u) ^ q) atTop atTop)) ∧
    (∀ {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ → ℝ},
      ¬ ((3 : ℤ) ∣ c) → 0 < μ → μ ≤ 1 → IsProjectiveProbSystem 3 σ →
      (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
        ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ (k + 1) (oddChildModP 3 c (k + 1) u) +
          (2 : ℝ) ^ (-(1 : ℝ)) * σ k (div2ModP 3 k u) = σ k u) →
      ((∃ C : ℝ, ∀ M : ℕ, haarKL 3 (1 + M) (σ (1 + M)) ≤ C) → μ = 1) ∧
      ((∃ C : ℝ, ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 (1 + M), primShellEnergy 3 m σ ≤ C) → μ = 1) ∧
      ((∃ q : ℝ, 1 < q ∧ ∃ C : ℝ, ∀ M : ℕ,
        ((coprimeModP 3 (1 + M)).card : ℝ) ^ (q - 1) *
          ∑ u ∈ coprimeModP 3 (1 + M), (σ (1 + M) u) ^ q ≤ C) → μ = 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p c α μ σ hp hp_odd hc hα hμ hproj heq
    exact ⟨fun n k₀ u hk₀ hu => sigma_eq_wordLift_sum hp hp_odd hc heq n k₀ u hk₀ hu,
      fun n => wordShell_conservation hp hp_odd hc hproj heq n,
      fun n => twoMapCollatzIter_adjoint_eq hp hp_odd hc hproj heq n,
      fun w hm => ⟨fun hsub => sigma_periodicWordPoint_tendsto_zero hp hp_odd hc hα hμ hm hproj heq hsub,
        fun hat => periodicWordPoint_pos_atom_mu_floor hp hp_odd hc hα hμ hm hproj heq hat⟩,
      fun n => sigma_kakutaniCorner_exp_decay hp hp_odd hc hα hμ hproj heq n⟩
  · intro c μ σ hc hμ hμ_le hproj heq
    exact ⟨fun r hr => kakutaniCornerP_three_one hr,
      fun n => sigma_p3_alpha1_kakutaniCorner_le hc hμ hμ_le hproj heq n⟩
  · intro p k σ hp hp_odd hord2 hproj hk
    exact ⟨(plancherel_primShell_decomposition hp hp_odd hord2 hproj hk).1,
      four_tv_sq_le_sum_primShellEnergy hp hp_odd hord2 hproj hk⟩
  · intro c μ σ hc hμ0 hμ1 hproj heq
    exact ⟨p3_twoMap_eigenmeasure_tv_tendsto_one_of_lt_one hc hμ0 hμ1 hproj heq,
      p3_twoMap_haarKL_tendsto_atTop_of_lt_one hc hμ0 hμ1 hproj heq,
      p3_twoMap_sum_primShellEnergy_tendsto_atTop_of_lt_one hc hμ0 hμ1 hproj heq,
      fun q hq => p3_twoMap_haarLq_tendsto_atTop_of_lt_one hc hμ0 hμ1 hq hproj heq⟩
  · intro c μ σ hc hμ0 hμ_le hproj heq
    exact p3_twoMap_bounded_criteria_eq_one hc hμ0 hμ_le hproj heq

end

end CollatzAnalytic.KrasikovWordConservationCycleDecayAndEnergyDivergenceCore

/- APAF Bioinformatics | KrasikovWordConservationCycleDecayAndEnergyDivergenceCore.lean | Approved | 2026-12-24 -/
