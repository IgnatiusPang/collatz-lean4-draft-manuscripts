/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GrowingCodimensionShortIntervalBase
import CollatzAnalytic.GrowingOddModulusEquidistBase
import CollatzAnalytic.TwistedModQBallotSupermartingaleBase
import CollatzAnalytic.TwistedModQStreakBase
import CollatzAnalytic.TwistedModQBallotVanishingBase
import CollatzAnalytic.Z3OutputOddModulusEquidistBase
import CollatzAnalytic.ReflectionFourierBarrierBase
import CollatzAnalytic.PrunedBoundaryParityWaveBase

/-!
# Full `z3Output` Coprime-to-`3` Profinite Equidistribution & Reflection Barrier (`#614`)

Principal Declaration **`#614`** (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **Pillar 1 (`GrowingCodimensionShortIntervalBase`, `GrowingOddModulusEquidistBase`, `Side A`):**
   - Growing codimension `K(L) = ⌊c₁ log L / log log L⌋₊ → ∞` short-interval relative variance
     vanishing and `(1 - ε) * 2^L` shrinking-window translate equidistribution directly on `C_L`.
   - Growing odd modulus `Q(L) = ⌊exp(c₂ log L / log log L)⌋₊ → ∞` uniform relative-error
     equidistribution `q * |freq(z_L % q = c) - q⁻¹| < ε` over all odd `1 ≤ q ≤ Q(L)`.
2. **Pillar 2 (`TwistedModQBallotSupermartingaleBase`, `TwistedModQStreakBase`,
   `TwistedModQBallotVanishingBase`, `Z3OutputOddModulusEquidistBase`, `Side A`):**
   - Exact `z3Output mod q₀` tree factorisation and `ZMod (q₀ * 2^L)` phase unification.
   - Twist-invariant adaptive `U_2` supermartingale and unconditional `twistedQNu_int_tendsto_zero`
     for every odd `q₀ ≥ 1` coprime to `3`, `‖ζ‖ = 1`, and fixed `Δ : ℤ` with `¬ ((q₀ : ℤ) ∣ Δ)`.
   - Unconditional joint `ℝ/ℤ × ℤ/q₀ℤ` vanishing of `(zPreimage L w / 2^L, z3Output L w mod q₀)`
     and exact `q₀⁻¹` equidistribution of `z3Output L w % q₀` on actual `C_L`.
   - Exact `¬ (3 ∣ z3Output L w)` and `mod 18 ∈ {11, 17}` surviving pruned-boundary bounce lock.
3. **Pillar 3 (`ReflectionFourierBarrierBase`, `PrunedBoundaryParityWaveBase`, `Side B` + `Side A`):**
   - Exact `Z_L^{(+1)} ∩ Z_L^{(-1)} = ∅` disjointness and `50/50` Re/Im Parseval equipartition.
   - Universal origin-anchored Re/Im Fourier reflection barrier (`Side B`) for every strictly
     positive probability weight `μ` on `C_L`.
   - Exact odd-frequency parity-wave identity collapsing `ballotFourierSum 0 0 L r` onto `P_{L-1}`.

Honest scope: `collatz_conjecture_closed = False`. Explicitly does **not** bypass `#595`'s linear
`δ = 0.06` `L^2` ceiling (`96.693%`, `DE-0273`), `DE-0219`'s `0.475 L` Parseval ceiling, `#612`'s
Poisson variance floor, Regime-B `h_min = 2` linear-arity chains, or prove
`3 z_L^{+1}(w) > C_9 (L + 1)^{10}` on `C_L^{aper}`.
-/

namespace CollatzAnalytic.UnconditionalZ3ProfiniteOutputAndReflectionBarrierCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.ActualBallotShortIntervalVarianceBase
open CollatzAnalytic.PrunedBoundaryRigidityBase
open CollatzAnalytic.GrowingCodimensionShortIntervalBase
open CollatzAnalytic.GrowingOddModulusEquidistBase
open CollatzAnalytic.TwistedModQBallotSupermartingaleBase
open CollatzAnalytic.TwistedModQBallotVanishingBase
open CollatzAnalytic.Z3OutputOddModulusEquidistBase
open CollatzAnalytic.ReflectionFourierBarrierBase
open CollatzAnalytic.PrunedBoundaryParityWaveBase

/-- **Principal Declaration `#614` (`0` Extra Axioms, `Side A`/`Side B` Unconditional Package):**
Bundles growing codimension `K(L)` and growing odd modulus `Q(L)` equidistribution, full
`z3Output` coprime-to-`3` profinite equidistribution via `ZMod (q₀ * 2^L)` twisted supermartingale
vanishing, `¬ (3 ∣ z3Output)` and `mod 18 ∈ {11, 17}` bounce lock, exact `50/50` Re/Im Parseval
equipartition and universal origin-anchored Re/Im reflection barrier (`Side B`), and exact
odd-frequency parity-wave collapse on `P_{L-1}`. -/
theorem unconditional_z3_profinite_output_and_reflection_barrier_core :
    (∃ c₁ : ℝ, 0 < c₁ ∧
      let K : ℕ → ℕ := fun L => ⌊c₁ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))⌋₊
      Filter.Tendsto K Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun L : ℕ => ballotWindowRelVar L (K L)) Filter.atTop (nhds 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
        (1 - ε) * (2 : ℝ) ^ L ≤
          (((Finset.univ : Finset (ZMod (2 ^ L))).filter (fun a =>
            |(ballotWindowCount L (2 ^ (L - K L)) a : ℝ) / (ballotCount 0 0 L : ℝ) -
              (2 : ℝ) ^ (-(K L : ℤ))| ≤ ε * (2 : ℝ) ^ (-(K L : ℤ)))).card : ℝ)) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧
      let Q : ℕ → ℕ := fun L => ⌊Real.exp (c₂ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))⌋₊
      Filter.Tendsto Q Filter.atTop Filter.atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
        ∀ q : ℕ, 1 ≤ q → q ≤ Q L → Odd q → ∀ c : ℕ, c < q →
          (q : ℝ) *
            |(((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % q = c)).card : ℝ) /
              (ballotCount 0 0 L : ℝ) - (q : ℝ)⁻¹| < ε) ∧
    (∀ q₀ : ℕ, 1 ≤ q₀ → ¬ (3 ∣ q₀) → ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ Δ : ℤ, ¬ ((q₀ : ℤ) ∣ Δ) →
      Filter.Tendsto (fun L : ℕ => ‖twistedQNu q₀ ζ 0 0 L (Δ : ZMod (q₀ * 2 ^ L))‖)
        Filter.atTop (nhds 0)) ∧
    (∀ q₀ a : ℕ, Odd q₀ → 3 ≤ q₀ → ¬ (3 ∣ q₀) → ¬ (q₀ ∣ a) → ∀ s : ℤ,
      Filter.Tendsto
        (fun L : ℕ =>
          ‖(∑ w ∈ ballotFinset 0 0 L,
              eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L +
                     (a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ)‖)
        Filter.atTop (nhds 0)) ∧
    (∀ q₀ c : ℕ, Odd q₀ → ¬ (3 ∣ q₀) → c < q₀ →
      Filter.Tendsto
        (fun L : ℕ =>
          (((ballotFinset 0 0 L).filter (fun w => z3Output L w % q₀ = c)).card : ℝ) /
            (ballotCount 0 0 L : ℝ))
        Filter.atTop (nhds ((q₀ : ℝ)⁻¹))) ∧
    (∀ L : ℕ, 1 ≤ L → ∀ w ∈ ballotFinset 0 0 L,
      ¬ (3 ∣ z3Output L w) ∧
      (L ≥ 3 → isFreeDepth (L - 1) = false → w ∈ prunedBoundaryFinset L → Odd (z3Output L w) →
        z3Output L w % 18 = 11 ∨ z3Output L w % 18 = 17)) ∧
    (∀ L : ℕ, 2 ≤ L →
      (∀ w₁ ∈ ballotFinset 0 0 L, ∀ w₂ ∈ ballotFinset 0 0 L,
        zPreimage L w₁ ≠ -zPreimage L w₂) ∧
      (∑ r : ZMod (2 ^ L), (ballotNu 0 0 L r).re ^ 2 =
        (2 : ℝ) ^ L / (2 * (ballotCount 0 0 L : ℝ))) ∧
      (∑ r : ZMod (2 ^ L), (ballotNu 0 0 L r).im ^ 2 =
        (2 : ℝ) ^ L / (2 * (ballotCount 0 0 L : ℝ)))) ∧
    (∀ L W : ℕ, 1 ≤ L → 2 ≤ W → W ≤ 2 ^ L → ∀ μ : (Fin L → Bool) → ℝ,
      (∀ w ∈ ballotFinset 0 0 L, 0 < μ w) →
      (∑ w ∈ ballotFinset 0 0 L, μ w = 1) →
      ((W - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L +
          ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).re * (muHat L μ r).re =
        (muWindowPos L W μ + muWindowNeg L W μ) / 2 ∧
      μ (fun _ => true) / 2 ≤ (muWindowPos L W μ + muWindowNeg L W μ) / 2 ∧
      0 < μ (fun _ => true) / 2 ∧
      (muWindowPos L W μ = 0 →
        μ (fun _ => true) / 2 ≤
          ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).im * (muHat L μ r).im)) ∧
    (∀ L : ℕ, 2 ≤ L → isFreeDepth (L - 1) = false → ∀ r : ZMod (2 ^ L), Odd r.val →
      ballotFourierSum 0 0 L r =
        ∑ w ∈ (ballotFinset 0 0 (L - 1)).filter (fun w => finOnes (L - 1) w = ballotMinM (L - 1)),
          (if Odd (z3Output (L - 1) w) then (1 : ℂ) else -1) *
            addCharB L (r * ((zPreimage (L - 1) w).val : ZMod (2 ^ L)))) :=
  ⟨unconditional_growing_codimension_short_interval_equidist,
   unconditional_growing_odd_modulus_uniform_equidist,
   fun _ hq h3 _ hζ _ hΔ => twistedQNu_int_tendsto_zero hq h3 hζ hΔ,
   fun _ _ hq hq3 h3 ha s => unconditional_z3Output_joint_real_odd_coprime3_vanishing hq hq3 h3 ha s,
   fun _ _ hq h3 hc => unconditional_z3Output_odd_coprime3_equidist hq h3 hc,
   fun _ hL _ hw => z3Output_not_dvd_three_and_boundary_bounce_mod18 hL hw,
   fun _ hL => ballotZSet_disjoint_neg_and_parseval_equipartition hL,
   fun _ _ hL hW2 hWL μ hpos hsum => by
     have h := origin_anchored_real_imag_fourier_reflection_barrier hL hW2 hWL μ hpos hsum
     exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
   fun _ hL hpr _ hr => pruned_boundary_parity_wave_odd_freq_identity hL hpr hr⟩

end

end CollatzAnalytic.UnconditionalZ3ProfiniteOutputAndReflectionBarrierCore

/- APAF Bioinformatics | UnconditionalZ3ProfiniteOutputAndReflectionBarrierCore.lean | Approved | 2026-12-20 -/
