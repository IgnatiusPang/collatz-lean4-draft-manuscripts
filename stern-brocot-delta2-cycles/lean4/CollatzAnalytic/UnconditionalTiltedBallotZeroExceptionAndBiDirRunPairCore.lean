/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TiltedBallotSupercritExpBase
import CollatzAnalytic.ActualBallotShortIntervalVarianceBase
import CollatzAnalytic.UnconditionalBiDirBugeaudLaurentRunPairBase

/-!
# Zero-Exception Tilted Ballot Measures, Short-Interval Variance, & Bi-Dir BL Core (`#611`)

Principal Declaration **`#611`** (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **Pillar 1 (`TiltedBallotMeasureZeroExceptionBase`, `TiltedBallotCriticalOddBase`,
   `TiltedBallotSupercritExpBase`):**
   - Exact Collatz window-extinction equivalence (`tiltedBallot_window_zero_iff`) for every
     strictly positive matched-sibling tilted measure `μ_{L,d,θ}(w) ∝ θ^{m_{L-d}(w)}`.
   - Exact `2^d`-coset sibling annihilation (`norm_tiltedBallotNu_le_badPrefixRatio`).
   - Elementary continuous-slope Cycle Lemma (`cycle_lemma_ballotPrefixCount_lower`).
   - Critical zero-drift `O(1/L)` vanishing across `100%` of odd frequencies (zero exceptional
     set, eliminating `DE-0267`'s permanent `~0.010` spike).
   - Supercritical exponential vanishing across `100%` of top `⌊α₀ L⌋₊` dyadic shells for every
     `0 < α₀ < 1 - log₂3⁻¹` (zero exceptional set).
2. **Pillar 2 (`ActualBallotShortIntervalVarianceBase`):**
   - Exact dyadic-shell Parseval variance identity and `v_2(r) ≥ K` shell annihilation.
   - Unconditional `0`-axiom `ballotWindowRelVar L K → 0` and `(1 - ε)`-almost-all short-interval
     translate equidistribution directly on actual `C_L` for every fixed `K ≥ 1`.
3. **Pillar 3 (`UnconditionalBiDirBugeaudLaurentRunPairBase`):**
   - Exact `3`-adic parity-divisibility lock (`2 ∣ r → 3 ∣ q'`, `Odd r → ¬ (3 ∣ q')`) pairing
     `#606`'s forward `2`-adic and `#607`'s backward `3`-adic Bugeaud-Laurent run-pair caps,
     with non-vacuity on `x₀ = 27`'s first run-pair transition `(2, 1, 5, 7, 1)`.

Honest scope: this `Side A` unconditional package does **not** bypass `#595`'s linear `δ = 0.06`
`L^2` ceiling (`96.693%`, `DE-0270`), close Regime-B `h_min = 2` linear-arity chains, or prove
`3 z_L^{+1}(w) > C_9 (L + 1)^{10}` on `C_L^{aper}`.
-/

namespace CollatzAnalytic.UnconditionalTiltedBallotZeroExceptionAndBiDirRunPairCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.CentralBinomialAndAlphaBase
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
open CollatzAnalytic.TiltedBallotMeasureZeroExceptionBase
open CollatzAnalytic.TiltedBallotCriticalOddBase
open CollatzAnalytic.TiltedBallotSupercritExpBase
open CollatzAnalytic.ActualBallotShortIntervalVarianceBase
open CollatzAnalytic.UnconditionalBiDirBugeaudLaurentRunPairBase

/-- **Principal Declaration `#611` (`0` Extra Axioms, `Side A` Unconditional Package):**
Bundles zero-exception tilted ballot measures (exact equivalence, `2^d`-coset vanishing,
critical `O(1/L)` all-odd vanishing, supercritical exponential all-top-`d`-shell vanishing),
exact dyadic-shell Parseval short-interval variance & almost-all translate equidistribution
on `C_L`, and symmetric bi-directional `2`-adic / `3`-adic Bugeaud-Laurent run-pair locking. -/
theorem unconditional_tilted_ballot_zero_exception_and_bidir_run_pair_core :
    (∀ L d B : ℕ, ∀ θ : ℝ, 0 < θ →
      (tiltedBallotWindowMass L d θ B = 0 ↔
        ∀ w ∈ ballotFinset 0 0 L, ¬ (1 ≤ (zPreimage L w).val ∧ (zPreimage L w).val < 2 ^ B))) ∧
    (∀ L d : ℕ, ∀ θ : ℝ, d ≤ L → 0 < θ → ∀ r : ZMod (2 ^ L), ¬ (2 ^ d ∣ r.val) →
      ‖tiltedBallotNu L d θ r‖ ≤ tiltedBadPrefixWeight L d θ / tiltedTotalWeight L d θ) ∧
    (∃ C_crit : ℝ, 0 < C_crit ∧ ∀ L : ℕ, 2 ≤ L → ∀ r : ZMod (2 ^ L), Odd r.val →
      ‖tiltedBallotNu L 1 thetaCrit r‖ ≤ C_crit / (L : ℝ)) ∧
    (∀ α₀ : ℝ, 0 < α₀ → α₀ < 1 - alphaCollatz →
      ∃ θ : ℝ, 1 < θ ∧ ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, 4 ≤ L₀ ∧
        ∀ L : ℕ, L₀ ≤ L → ∀ r : ZMod (2 ^ L), ¬ (2 ^ ⌊α₀ * (L : ℝ)⌋₊ ∣ r.val) →
          ‖tiltedBallotNu L ⌊α₀ * (L : ℝ)⌋₊ θ r‖ ≤ Real.exp (-c * (L : ℝ))) ∧
    (∀ L K : ℕ, 1 ≤ K → K ≤ L →
      ballotWindowRelVar L K =
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
          ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 ∧
      ∀ r : ZMod (2 ^ L), r ≠ 0 → 2 ^ K ∣ r.val → normWindowHat L (2 ^ (L - K)) r = 0) ∧
    (∀ K : ℕ, 1 ≤ K →
      Filter.Tendsto (fun L : ℕ => ballotWindowRelVar L K) Filter.atTop (nhds 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
        (1 - ε) * (2 : ℝ) ^ L ≤
          (((Finset.univ : Finset (ZMod (2 ^ L))).filter (fun a =>
            |(ballotWindowCount L (2 ^ (L - K)) a : ℝ) / (ballotCount 0 0 L : ℝ) -
              (2 : ℝ) ^ (-(K : ℤ))| ≤ ε * (2 : ℝ) ^ (-(K : ℤ)))).card : ℝ)) ∧
    (∀ u r u' q q' : ℕ, 1 ≤ u → 1 ≤ r → Odd q → Odd q' →
      2 ^ (r + u') * q' = 3 ^ u * q + (2 ^ r - 1) →
      (2 ∣ r → 3 ∣ q') ∧
      (Odd r → ¬ (3 ∣ q') ∧
        ∀ H : ℕ, 1 ≤ H → q' < 3 ^ H → 2 ^ r < 3 ^ H →
          (u : ℝ) ≤ (C_BL3 : ℝ) * (H : ℝ) * (Real.log (max (((r + u' : ℕ) : ℝ) / (H : ℝ)) 4)) ^ 2)) ∧
    ((∀ u r u' q q' H₂ H₃ : ℕ,
      1 ≤ u → 1 ≤ r → Odd q → Odd q' → Odd r →
      2 ^ (r + u') * q' = 3 ^ u * q + (2 ^ r - 1) →
      1 ≤ H₂ → q < 2 ^ H₂ → r ≤ H₂ →
      1 ≤ H₃ → q' < 3 ^ H₃ → 2 ^ r < 3 ^ H₃ →
      ((r + u' : ℕ) : ℝ) ≤ (C_BL : ℝ) * (H₂ : ℝ) * (Real.log (max ((u : ℝ) / (H₂ : ℝ)) 4)) ^ 2 ∧
      (u : ℝ) ≤ (C_BL3 : ℝ) * (H₃ : ℝ) * (Real.log (max (((r + u' : ℕ) : ℝ) / (H₃ : ℝ)) 4)) ^ 2 ∧
      ¬ (3 ∣ q')) ∧
    (∃ u r u' q q' : ℕ,
      1 ≤ u ∧ 1 ≤ r ∧ Odd q ∧ Odd q' ∧ Odd r ∧ ¬ (3 ∣ q') ∧
      2 ^ (r + u') * q' = 3 ^ u * q + (2 ^ r - 1) ∧ 1 < q)) :=
  ⟨fun L d B θ hθ => tiltedBallot_window_zero_iff (L := L) (d := d) (B := B) (θ := θ) hθ,
   fun L d θ hd hθ r hr => norm_tiltedBallotNu_le_badPrefixRatio (L := L) (d := d) (θ := θ) hd hθ hr,
   tiltedBallotNu_critical_all_odd_O_inv_L,
   fun _ h0 h1 => tiltedBallotNu_supercritical_exp_decay h0 h1,
   fun _ _ hK1 hKL => ballotWindowRelVar_eq_parseval_and_shell_annihilation hK1 hKL,
   fun _ hK => unconditional_actual_ballot_short_interval_equidistribution hK,
   fun _ _ _ _ _ hu hr hq hq' hrec => run_pair_three_adic_parity_lock_and_backward_cap hu hr hq hq' hrec,
   unconditional_bidir_bugeaud_laurent_run_pair_envelope⟩

end

end CollatzAnalytic.UnconditionalTiltedBallotZeroExceptionAndBiDirRunPairCore

/- APAF Bioinformatics | UnconditionalTiltedBallotZeroExceptionAndBiDirRunPairCore.lean | Approved | 2026-12-20 -/
