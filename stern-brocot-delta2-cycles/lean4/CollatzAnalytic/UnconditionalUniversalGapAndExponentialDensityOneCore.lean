/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UniversalAllFrequencySpectralGapAndMellinBase
import CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
import CollatzAnalytic.FreeDepthBridgeForcingAndWitnessBase
import CollatzAnalytic.FreeDepthUniqueLiftCardBase
import CollatzAnalytic.UnconditionalExponentialDensityOneDecayBase

/-!
# Unconditional Universal `7/8` Gap, Top-2 Mellin Vanishing, & Density-`1` Exponential Decay (`#609`)

Principal Declaration **`#609`** (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`):
unites four unconditional harmonic and combinatorial results directly on the actual unweighted
Collatz strict-ballot tree `C_L`:
1. **Theorems 1A, 1B, & 1C:** Exact conductor-shell marginal-bias ceiling, universal `15`-to-`1`
   branch ratio yielding `‖ballotNu 0 0 L r‖ ≤ 7 / 8` for all `L ≥ 3` and all `2^L - 4` non-trivial
   frequencies (`¬ 2^(L - 2) ∣ r.val`), plus `zPreimage L w ≡ 3 (mod 4)`, quarter-periodicity, and
   exact top-two-conductor Dirichlet-Mellin vanishing.
2. **Theorems 2A & 2B:** Exact Sturmian free-depth gap bounds (`Δ_j ∈ {2, 3}`, `8 * M ≤ 3 * L`
   for `L ≥ 8`) and the disjoint free-depth `h = 6` diamond supermartingale with decay factor
   `lambdaFree6 = 11999 / 12000`.
3. **Theorems 3A & 3B:** Exact `h = 6` three-step bridge integer forcing
   `signedRes n₁ j₁ r = 3^(j₂ - j₁) * signedRes n₂ j₂ r` and deterministic bottom-up unique-lift
   cardinality bound on `freeExceptionalSet L K`.
4. **Theorems 4A & 4B:** Calculus-free exponential exceptional-set bound
   `|freeExceptionalSet L ⌊L / 25⌋| ≤ 2^(3 * L / 4)` for all `L ≥ L₀` and unconditional exponential
   decay `‖ballotNu 0 0 L r‖ ≤ (11999 / 12000)^(L / 25)` on at least `2^(L - 1) - 2^(3 * L / 4)`
   odd frequencies (both unshifted and under every odd shift `c * r`).

This is a **`Side A` `0`-axiom unconditional harmonic advance**: it explicitly does **NOT** clear
the thin `O(2^(0.75 L))` exceptional set `freeExceptionalSet`, cross `#595`'s linear `δ = 0.06`
`L²` ceiling (`96.693%`), or close the open aperiodic Collatz core
`3 z_L^{+1}(w) > C_9 (L + 1)^{10}` on `C_L^{aper}`.
-/

namespace CollatzAnalytic.UnconditionalUniversalGapAndExponentialDensityOneCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.UniversalAllFrequencySpectralGapAndMellinBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.FreeDepthBridgeForcingAndWitnessBase
open CollatzAnalytic.FreeDepthUniqueLiftCardBase
open CollatzAnalytic.UnconditionalExponentialDensityOneDecayBase

/-- **Principal Declaration `#609` (`0` Extra Axioms, Zero `sorryAx`, Zero `Lean.ofReduceBool`):**
Unconditional universal `7/8` spectral gap on all `2^L - 4` non-trivial frequencies, exact
top-two-conductor Dirichlet-Mellin vanishing, Sturmian free-depth `{2, 3}`-gap diamond
supermartingale (`lambdaFree6 = 11999 / 12000`), `h = 6` three-step bridge integer forcing with
bottom-up unique-lift cardinality bound, and exponential Fourier decay on full density
`1 - 2^{-L/4 + 1}` of odd frequencies (unshifted and for every odd shift `c * r`) directly on `C_L`. -/
theorem unconditional_universal_gap_and_exponential_density_one_core :
    -- (1A) Conductor-shell marginal-bias ceiling on actual C_L
    (∀ {L l r₀ : ℕ}, 1 ≤ l → l ≤ L → Odd r₀ →
      ‖ballotNu 0 0 L (((2 ^ (L - l) * r₀ : ℕ) : ZMod (2 ^ L)))‖ ≤
        ((shellN1 L l : ℝ) - (shellN0 L l : ℝ)) / (ballotCount 0 0 L : ℝ)) ∧
    -- (1B) Universal 15-to-1 branch ratio & universal 7/8 spectral gap on all 2^L - 4 non-trivial r
    ((∀ {L l : ℕ}, 3 ≤ l → shellN1 L l ≤ 15 * shellN0 L l) ∧
      (∀ {L : ℕ}, 3 ≤ L → ∀ r : ZMod (2 ^ L), ¬ (2 ^ (L - 2) ∣ r.val) →
        ‖ballotNu 0 0 L r‖ ≤ (7 : ℝ) / 8)) ∧
    -- (1C) z_L(w) ≡ 3 (mod 4), quarter-periodicity, & exact top-two-conductor Mellin vanishing
    ((∀ {L : ℕ} (hL : 2 ≤ L) {w : Fin L → Bool}, w ∈ ballotFinset 0 0 L →
        ZMod.castHom
          (show 4 ∣ 2 ^ L by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hL)
          (ZMod 4) (zPreimage L w) = 3) ∧
      (∀ {L : ℕ}, 2 ≤ L → ∀ r : ZMod (2 ^ L),
        ‖ballotNu 0 0 L (r + ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)))‖ = ‖ballotNu 0 0 L r‖) ∧
      (∀ {L : ℕ}, 3 ≤ L → ∀ χ : (ZMod (2 ^ L))ˣ →* ℂ,
        (∃ g : (ZMod (2 ^ L))ˣ,
          ((g : ZMod (2 ^ L)) = 1 + ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)) ∨
           (g : ZMod (2 ^ L)) = 1 + ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L))) ∧ χ g ≠ 1) →
        ∑ u : (ZMod (2 ^ L))ˣ,
          χ u * ((‖ballotNu 0 0 L (u : ZMod (2 ^ L))‖ ^ 2 : ℝ) : ℂ) = 0)) ∧
    -- (2A) Sturmian free-depth {2, 3}-gap laws & 3/8 density cap
    ((∀ t : ℕ, isFreeDepth t = true → isFreeDepth (t + 1) = false) ∧
      (∀ t : ℕ, isFreeDepth t = true ∨ isFreeDepth (t + 1) = true ∨ isFreeDepth (t + 2) = true) ∧
      (∀ {L : ℕ}, 8 ≤ L → 8 * (freeDepthList L).length ≤ 3 * L)) ∧
    -- (2B) Disjoint free-depth h = 6 diamond supermartingale directly on C_L
    (∀ L r : ℕ,
      ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤ freeDiamondU2 r 0 0 L / (ballotCount 0 0 L : ℝ) ∧
      freeDiamondU2 r 0 0 L / (ballotCount 0 0 L : ℝ) ≤ lambdaFree6 ^ minLoudFree6 r 0 0 L) ∧
    -- (3A) Exact h = 6 three-step bridge integer forcing & quiet lift reconstruction
    (∀ {n₁ n₂ j₁ j₂ r : ℕ},
      6 ≤ n₂ → n₂ ≤ n₁ → n₁ - n₂ ≤ 3 → j₁ ≤ j₂ → j₂ - j₁ ≤ 3 →
      isQuiet6 n₁ j₁ r = true → isQuiet6 n₂ j₂ r = true →
      signedRes n₁ j₁ r = (3 : ℤ) ^ (j₂ - j₁) * signedRes n₂ j₂ r ∧
      (2 : ℤ) ^ n₁ ∣ ((3 : ℤ) ^ (1 + j₂) * signedRes n₂ j₂ r - (r : ℤ)) ∧
      liftQuiet n₁ n₂ j₂ (r % 2 ^ n₂) = r % 2 ^ n₁) ∧
    -- (3B) Bottom-up deterministic unique-lift cardinality bound on freeExceptionalSet
    (∀ {L K : ℕ}, 8 ≤ L →
      (freeExceptionalSet L K).card ≤
        2 ^ 10 * ∑ j ∈ Finset.range (K + 1),
          Nat.choose (freeDepthList L).length j * 2 ^ (6 * j) *
            Nat.choose (L + j + 1) (j + 1)) ∧
    -- (4A) Explicit & eventual exponential exceptional-set bound <= 2^(3L/4)
    ((∀ {L : ℕ}, 25 ≤ L →
        ((freeExceptionalSet L (L / 25)).card : ℝ) ≤
          cExcBase * ((L : ℝ) + 1) * (2 : ℝ) ^ (7 * L / 10 + 1)) ∧
      (∃ L₀ : ℕ, 25 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        (freeExceptionalSet L (L / 25)).card ≤ 2 ^ (3 * L / 4))) ∧
    -- (4B) Exponential Fourier decay on >= 2^(L-1) - 2^(3L/4) odd frequencies (unshifted & odd c)
    (∃ L₀ : ℕ, 25 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      (∃ F : Finset (ZMod (2 ^ L)),
        2 ^ (L - 1) - 2 ^ (3 * L / 4) ≤ F.card ∧
        ∀ r ∈ F, Odd r.val ∧ ‖ballotNu 0 0 L r‖ ≤ lambdaFree6 ^ (L / 25)) ∧
      (∀ c : ℤ, Odd c →
        ∃ F : Finset (ZMod (2 ^ L)),
          2 ^ (L - 1) - 2 ^ (3 * L / 4) ≤ F.card ∧
          ∀ r ∈ F, Odd r.val ∧
            ‖ballotNu 0 0 L ((c : ZMod (2 ^ L)) * r)‖ ≤ lambdaFree6 ^ (L / 25))) :=
  ⟨fun hl1 hlL hodd => norm_ballotNu_conductor_shell_le_marginal_bias hl1 hlL hodd,
   ⟨fun hl3 => shellN1_le_fifteen_mul_shellN0 hl3,
    fun hL r hnt => universal_seven_eighths_spectral_gap_all_nontrivial hL r hnt⟩,
   ⟨fun hL _ hw => zPreimage_mod_four_eq_three hL hw,
    fun hL r => norm_ballotNu_add_quarter_eq hL r,
    fun hL χ hcond => actual_ballot_top_two_mellin_conductor_vanishing hL χ hcond⟩,
   ⟨sturmian_free_depth_gap_ge_two,
    sturmian_free_depth_exists_in_three,
    fun hL => freeDepthList_length_mul_eight_le hL⟩,
   norm_ballotNu_le_freeDiamondU2_le_pow_minLoudFree6,
   fun hn₂ hn hnd hj hjd hq1 hq2 =>
     h6_three_step_bridge_exact_integer_forcing hn₂ hn hnd hj hjd hq1 hq2,
   fun hL => bottom_up_unique_lift_card_bound hL,
   freeExceptionalSet_card_le_two_pow_three_quarters,
   unconditional_exponential_decay_density_one_actual_ballot⟩

end

end CollatzAnalytic.UnconditionalUniversalGapAndExponentialDensityOneCore

/- APAF Bioinformatics | UnconditionalUniversalGapAndExponentialDensityOneCore.lean | Approved | 2026-12-20 -/
