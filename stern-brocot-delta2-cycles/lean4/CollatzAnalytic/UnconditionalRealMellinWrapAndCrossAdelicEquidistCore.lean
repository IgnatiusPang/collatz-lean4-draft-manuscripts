/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ExactIntegerWrapAndRealMellinTransferBase
import CollatzAnalytic.TranslationVarianceExtinctionBarrierBase
import CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase

/-!
# Real-Mellin Wrap, Poisson-Floor Barrier, & Cross-Adelic Equidistribution Core (`#612`)

Principal Declaration **`#612`** (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **Pillar 1 (`ExactIntegerWrapAndRealMellinTransferBase`):**
   - Zero-exception exact integer odd-wrap preimage formula (`exact_integer_odd_wrap_formula`).
   - Exact 1-step `ℝ_{>0} × ℤ_3 × ℤ_2` cubic-character decomposition of the smoothed real-Mellin
     sum `realMellinSum L R σ` with explicit wrapped-tail bound
     `0 ≤ W_wrap ≤ 3^σ * 2^{-σ * L} * |C_L|`.
   - Positivity suppression of `DE-0250`'s `1^K` Dirac residue for `3x + 1` vs `3x - 1`'s
     persistent `z = 1` fixed point (`positivity_kills_one_run_dirac_residue`).
2. **Pillar 2 (`TranslationVarianceExtinctionBarrierBase`, `Side B` Universal Barrier):**
   - Universal integer-count Poisson variance floor `μ * (1 - μ) ≤ winVar L W S` with equality
     iff every cyclic window holds at most `1` point, specialised to `ballotZSet L`.
3. **Pillar 3 (`RationalThreeAdicFreqVanishingBase`, `UnconditionalCrossAdelicThreeAdicEquidistBase`):**
   - Unconditional rational-frequency Fourier vanishing `‖ballotNu 0 0 L r‖ → 0` for every
     fixed `k : ℕ`, `b : ℤ \ {0}`, and `3^k * r = b` in `ZMod (2^L)`.
   - Unconditional joint `ℝ/ℤ × ℤ/3^k ℤ` exponential-sum vanishing directly on unweighted `C_L`.
   - Unconditional `ℤ/3^k ℤ` residue equidistribution (`→ 3^{-k}`) and `1/3` unwrapped
     `z_L(w) ≡ 2 (mod 3)` density.

Honest scope: this `Side A`/`Side B` unconditional package does **not** bypass `#595`'s linear
`δ = 0.06` `L^2` ceiling (`96.693%`, `DE-0271`), close Regime-B `h_min = 2` linear-arity chains,
or prove `3 z_L^{+1}(w) > C_9 (L + 1)^{10}` on `C_L^{aper}`.
-/

namespace CollatzAnalytic.UnconditionalRealMellinWrapAndCrossAdelicEquidistCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.ExactIntegerWrapAndRealMellinTransferBase
open CollatzAnalytic.TranslationVarianceExtinctionBarrierBase
open CollatzAnalytic.RationalThreeAdicFreqVanishingBase
open CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase

/-- **Principal Declaration `#612` (`0` Extra Axioms, `Side A`/`Side B` Unconditional Package):**
Bundles the zero-exception exact integer odd-wrap formula, exact 1-step `ℝ_{>0} × ℤ_3 × ℤ_2`
real-Mellin cubic-character decomposition and `1^K` Dirac suppression, the universal
translation-variance Poisson-floor barrier (`Side B`), unconditional `3`-adic rational-frequency
vanishing, and unconditional joint `ℝ/ℤ × ℤ/3^k ℤ` equidistribution on actual unweighted `C_L`. -/
theorem unconditional_real_mellin_wrap_and_cross_adelic_equidist_core :
    (∀ n y : ℕ, 1 ≤ n → y < 2 ^ (n - 1) →
      3 ∣ (2 * y + wrapKappa n y * 2 ^ n - 1) ∧
      oddWrapPreimage n y < 2 ^ n ∧
      (3 * oddWrapPreimage n y + 1) % 2 ^ n = (2 * y) % 2 ^ n ∧
      (wrapKappa n y = 0 ↔ y % 3 = 2) ∧
      (wrapKappa n y ≠ 0 → 2 ^ n ≤ 3 * oddWrapPreimage n y + 1)) ∧
    (∀ L : ℕ, ∀ R σ : ℝ, 2 ≤ L → 1 < R → 0 < σ →
      realMellinSum L R σ =
        ((3 / 2 : ℝ) ^ σ / 3) *
          (realMellinStepOneSum L R σ +
           2 * (eReal (-2 / 3) * realMellinStepOneChar L R σ).re) +
        realMellinWrapTail L R σ ∧
      0 ≤ realMellinWrapTail L R σ ∧
      realMellinWrapTail L R σ ≤
        (3 : ℝ) ^ σ * (2 : ℝ) ^ (-σ * (L : ℝ)) * (ballotCount 0 0 L : ℝ)) ∧
    (∀ K : ℕ, 1 ≤ K →
      (∀ z : ℕ, 1 ≤ z → 3 ^ K ∣ (z + 1) →
        3 ^ K - 1 ≤ z ∧
        ∀ R σ : ℝ, 0 < R → 0 < σ →
          ((z : ℝ) + R) ^ (-σ) ≤ (((3 ^ K - 1 : ℕ) : ℝ) + R) ^ (-σ)) ∧
      (∃ z : ℕ, 1 ≤ z ∧ z = 1 ∧ 3 ^ K ∣ (z - 1))) ∧
    (∀ L W : ℕ, W ≤ 2 ^ L → ∀ S : Finset (ZMod (2 ^ L)),
      winMean L W S * (1 - winMean L W S) ≤ winVar L W S ∧
      (winVar L W S = winMean L W S * (1 - winMean L W S) ↔
        ∀ a : ZMod (2 ^ L), winCount L W S a ≤ 1)) ∧
    (∀ k : ℕ, ∀ b : ℤ, b ≠ 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
      ∀ r : ZMod (2 ^ L), (3 : ZMod (2 ^ L)) ^ k * r = (b : ZMod (2 ^ L)) →
        ‖ballotNu 0 0 L r‖ < ε) ∧
    (∀ k a : ℕ, 1 ≤ k → ¬ (3 ∣ a) → ∀ s : ℤ,
      Filter.Tendsto
        (fun L : ℕ =>
          ‖(∑ w ∈ ballotFinset 0 0 L,
              eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L +
                     (a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ)‖)
        Filter.atTop (nhds 0)) ∧
    (∀ k c : ℕ, 1 ≤ k → c < 3 ^ k →
      Filter.Tendsto
        (fun L : ℕ =>
          (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % 3 ^ k = c)).card : ℝ) /
            (ballotCount 0 0 L : ℝ))
        Filter.atTop (nhds ((3 : ℝ) ^ (-(k : ℤ))))) ∧
    Filter.Tendsto
      (fun L : ℕ =>
        (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % 3 = 2)).card : ℝ) /
          (ballotCount 0 0 L : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / 3)) :=
  ⟨fun _ _ hn hy => exact_integer_odd_wrap_formula hn hy,
   fun _ _ _ hL hR hσ => realMellinSum_one_step_cubic_decomp_and_wrap_bound hL hR hσ,
   fun _ hK => positivity_kills_one_run_dirac_residue hK,
   fun _ _ hW S => translation_variance_ge_poisson_floor hW S,
   fun k b hb => unconditional_three_adic_rational_freq_ballot_vanishing k b hb,
   fun _ _ hk ha s => unconditional_actual_ballot_joint_real_three_adic_vanishing hk ha s,
   fun _ _ hk hc => unconditional_actual_ballot_three_adic_residue_equidist hk hc,
   unconditional_unwrapped_mod3_density_one_third⟩

end

end CollatzAnalytic.UnconditionalRealMellinWrapAndCrossAdelicEquidistCore

/- APAF Bioinformatics | UnconditionalRealMellinWrapAndCrossAdelicEquidistCore.lean | Approved | 2026-12-20 -/
