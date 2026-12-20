/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
import CollatzAnalytic.UnconditionalMinLoudRatioBase
import CollatzAnalytic.UnconditionalLinearDeltaSpectralGapBase
import CollatzAnalytic.UnconditionalSubLog23RunPairAltitudeBase

/-!
# Unconditional Bugeaud-Laurent Linear-`δ` Spectral Gap & Run-Pair Core (`#606`, `0` Axioms)

Packages all four unconditional (`0`-axiom, zero Diophantine hypotheses) advances of `#606`
into one principal theorem:
1. **Theorem 1 (`unconditional_bugeaud_laurent_two_adic_ratio_bound`):**
   Height-ratio `2`-adic two-logarithm bound `v_2(|3^e b - r|) ≤ C_BL * H * (log max(e/H, 4))^2`
   with `C_BL = 345,600` (a `272x` reduction over `#605`'s `C_2log = 94,080,000`).
2. **Corollary 1B (`unconditional_bugeaud_laurent_run_pair_cap`):**
   Matching height-ratio run-pair transition cap on `3^u * q + (2^r - 1)`.
3. **Theorem 2 (`unconditional_minLoud_ratio_bound`):**
   Ratio-dependent `minLoud` lower bound directly on the actual strict-ballot tree `C_L`.
4. **Theorem 3A (`unconditional_all_sublinear_ballot_fourier_decay`):**
   Effective uniform `o(1)` decay for every sublinear bandwidth `K(L) = o(L)` directly on `C_L`
   (completely removing `#603`'s `VariableRSchlickeweiProp` assumption).
5. **Theorems 3B & 3C (`unconditional_linear_delta_ballot_spectral_gap` & shifted version):**
   First `0`-axiom uniform linear-`δ` `L^∞` spectral gap `< 1` directly on `C_L` for all
   `0 < δ ≤ deltaBL = exp(-exp 18)` (and fixed odd shifts `c * r`, `0 < δ ≤ deltaBL / 2`).
6. **Theorems 4A & 4B (`unconditional_two_step_run_pair_altitude_contraction` & chain floor):**
   Strict sub-`(log₂ 3)²` two-step run-pair altitude contraction `A₂ ≤ gammaBL ^ 2 * A₀ + 6`
   (`gammaBL < log 3 / log 2`) and Wu-horizon zero-run lower floor on every positive `3x + 1` orbit.

Scientific scope: `Side A` **100% unconditional (`0`-axiom)** theorem suite. Explicitly **NOT**
a proof of `#604`'s full half-bandwidth `0 < δ < 1/2` unconditionally, **NOT** a crossing of
`#595`'s linear `δ = 0.06` `L^2` window-sum ceiling (`96.693%`), and **NOT** a closure of the
open aperiodic Collatz core `3 z_L^{+1}(w) > C₉ (L + 1)^{10}` on `C_L^{aper}`.
-/

namespace CollatzAnalytic.UnconditionalLinearDeltaBallotAndRunPairCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.UnconditionalMinLoudRatioBase
open CollatzAnalytic.UnconditionalLinearDeltaSpectralGapBase
open CollatzAnalytic.UnconditionalSubLog23RunPairAltitudeBase

/-- **Principal Declaration (`#606`, `0` Axioms, Zero Diophantine Hypotheses):**
Unconditional Bugeaud-Laurent height-ratio `2`-adic two-logarithm theorem (`C_BL = 345,600`),
run-pair transition cap, ratio-dependent `minLoud` bound, full sublinear `K(L) = o(L)` Fourier
decay, first `0`-axiom uniform linear-`δ` `L^∞` spectral gap `< 1` (unshifted and shifted)
directly on actual `C_L`, and strict sub-`(log₂ 3)²` two-step run-pair altitude contraction
and Wu-horizon zero-run lower floor on every positive `3x + 1` orbit. -/
theorem unconditional_bugeaud_laurent_linear_delta_spectral_gap_and_run_pair_core :
    (∀ (e H r : ℕ) (b : ℤ), Odd b → Odd r → 1 ≤ H → b.natAbs < 2 ^ H → r < 2 ^ H →
      (3 : ℤ) ^ e * b ≠ (r : ℤ) →
      (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ) ≤
        (C_BL : ℝ) * (H : ℝ) * (Real.log (max ((e : ℝ) / (H : ℝ)) 4)) ^ 2) ∧
    (∀ (u r H q : ℕ), Odd q → 1 ≤ H → q < 2 ^ H → r ≤ H →
      (padicValNat 2 (3 ^ u * q + (2 ^ r - 1)) : ℝ) ≤
        (C_BL : ℝ) * (H : ℝ) * (Real.log (max ((u : ℝ) / (H : ℝ)) 4)) ^ 2) ∧
    (∀ (L_eff K_eff r t m : ℕ), 16 ≤ L_eff → Odd r → r < 2 ^ K_eff →
      K_eff ≤ t → t < L_eff → L_eff ≤ 2 * (L_eff - t) → 2 ^ t ≤ 3 ^ m → m ≤ t →
      let Q : ℝ := ((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37)
      Real.log Q ≤
        (((minLoud L_eff (L_eff - 14) r t m : ℕ) : ℝ) + 2) *
          (Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (max (16 * Q) 4)))) ∧
    (∀ K : ℕ → ℕ, (∀ L, 1 ≤ K L) →
      Filter.Tendsto (fun L : ℕ => (K L : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) →
      (∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ,
        1 ≤ r.natAbs → r.natAbs < 2 ^ (K L) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
          Real.exp (-cRatioBL *
            (Real.log ((L : ℝ) / ((K L : ℝ) + 1)) /
              Real.log (Real.log ((L : ℝ) / ((K L : ℝ) + 1)))))) ∧
      (∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ,
        1 ≤ r.natAbs → r.natAbs < 2 ^ (K L) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ < η)) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ deltaBL →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ,
        1 ≤ r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
          Real.exp (-cRatioBL * (Real.log (1 / δ) / Real.log (Real.log (1 / δ))))) ∧
    (∀ c : ℤ, c ≠ 0 → ∀ δ : ℝ, 0 < δ → δ ≤ deltaBL / 2 →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ,
        1 ≤ r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
        ‖ballotNu 0 0 L ((c * r : ℤ) : ZMod (2 ^ L))‖ ≤
          Real.exp (-cRatioBL * (Real.log (1 / (2 * δ)) / Real.log (Real.log (1 / (2 * δ)))))) ∧
    (∀ (u₀ u₁ u₂ r₀ r₁ q₀ q₁ q₂ : ℕ),
      1 ≤ u₀ → 1 ≤ u₁ → 1 ≤ u₂ → 1 ≤ r₀ → 1 ≤ r₁ →
      Odd q₀ → Odd q₁ → Odd q₂ →
      2 ^ (r₀ + u₁) * q₁ = 3 ^ u₀ * q₀ + (2 ^ r₀ - 1) →
      2 ^ (r₁ + u₂) * q₂ = 3 ^ u₁ * q₁ + (2 ^ r₁ - 1) →
      let A₀ : ℝ := Real.log ((2 ^ u₀ * q₀ : ℕ) : ℝ) / Real.log 2
      let A₂ : ℝ := Real.log ((2 ^ u₂ * q₂ : ℕ) : ℝ) / Real.log 2
      A₂ ≤ gammaBL ^ 2 * A₀ + 6) ∧
    (∀ (u r q : ℕ → ℕ),
      (∀ j : ℕ, 1 ≤ u j) → (∀ j : ℕ, 1 ≤ r j) → (∀ j : ℕ, Odd (q j)) →
      (∀ j : ℕ, 2 ^ (r j + u (j + 1)) * q (j + 1) = 3 ^ u j * q j + (2 ^ r j - 1)) →
      let A : ℕ → ℝ := fun j => Real.log ((2 ^ u j * q j : ℕ) : ℝ) / Real.log 2
      (∀ m : ℕ, A (2 * m) ≤ gammaBL ^ (2 * m) * (A 0 + 12)) ∧
      (∀ m : ℕ,
        (∑ j ∈ Finset.range (2 * m), ((r j + u (j + 1) : ℕ) : ℝ)) ≤
          12 * gammaBL ^ (2 * m) * (A 0 + 12)) ∧
      (∀ (L m : ℕ), 1 ≤ L →
        A 0 ≤ 11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) →
        (L : ℝ) ≤ ∑ j ∈ Finset.range (2 * m), ((r j + u (j + 1) : ℕ) : ℝ) →
        Real.log (L : ℝ) -
            Real.log (12 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) ≤
          ((2 * m : ℕ) : ℝ) * Real.log gammaBL)) :=
  ⟨fun _ _ _ _ hb hr hH hbl hrl hne =>
     unconditional_bugeaud_laurent_two_adic_ratio_bound hb hr hH hbl hrl hne,
   fun _ _ _ _ hq hH hql hrl =>
     unconditional_bugeaud_laurent_run_pair_cap hq hH hql hrl,
   fun L_eff K_eff r t m hL hr hrlt hKt ht hh hle hmt =>
     unconditional_minLoud_ratio_bound L_eff K_eff r t m hL hr hrlt hKt ht hh hle hmt,
   fun K hK1 hsub => unconditional_all_sublinear_ballot_fourier_decay K hK1 hsub,
   fun δ hδ0 hδl => unconditional_linear_delta_ballot_spectral_gap δ hδ0 hδl,
   fun _ hc δ hδ0 hδl => unconditional_linear_delta_shifted_ballot_spectral_gap hc δ hδ0 hδl,
   fun _ _ _ _ _ _ _ _ hu0 hu1 hu2 hr0 hr1 hq0 hq1 hq2 hrec0 hrec1 =>
     unconditional_two_step_run_pair_altitude_contraction hu0 hu1 hu2 hr0 hr1 hq0 hq1 hq2 hrec0 hrec1,
   fun _ _ _ hu hr hq hrec =>
     unconditional_sub_log23_run_pair_chain_and_zero_run_floor hu hr hq hrec⟩

end

end CollatzAnalytic.UnconditionalLinearDeltaBallotAndRunPairCore

/- APAF Bioinformatics | UnconditionalLinearDeltaBallotAndRunPairCore.lean | Approved | 2026-12-20 -/
