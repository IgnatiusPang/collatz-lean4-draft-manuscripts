/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AllShellZeroDimSpectrumAndMomentBase
import CollatzAnalytic.ExactTwoSidedBallotOrderBase
import CollatzAnalytic.BallotExcursionTightnessBase
import CollatzAnalytic.PrunedBoundaryRigidityBase

/-!
# Zero-Dimension Spectrum, Ballot Excursion Tightness, & Boundary Rigidity Core (`#610`)

Principal Declaration **`#610`** (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **Zero-Dimension Exponential & Super-Polynomial Decay (`AllShellZeroDimSpectrumAndMomentBase`):**
   - `zero_dim_full_dual_group_exponential_decay`: for every `η > 0`, outside at most `2^{⌊η L⌋}`
     frequencies in `ZMod (2^L)`, `‖ballotNu 0 0 L r‖ ≤ lambdaFree6^{⌊c_dec L⌋}`, preserved under
     every odd dilation `r ↦ c r`.
   - `subexp_exceptional_superpoly_decay_full_dual_group`: super-polynomial decay
     `‖ballotNu 0 0 L r‖ ≤ (L + 1)^{-D}` outside at most `2^{⌊η L⌋}` frequencies.
   - `high_p_odd_shell_moment_collapse`: for every `η > 0`, for sufficiently large `p` and `L`,
     `∑_{r₀ odd < 2^L} ‖ballotNu 0 0 L r₀‖^p ≤ 2^{η L}`.
2. **Discrete Optional-Stopping Martingale Barrier (`DiscreteMartingaleBallotStoppingBase`):**
   - `walkSurviveProb_le_const_div_sqrt`: for `1/4 ≤ p ≤ 3/4`, `N : ℕ`, and `0 ≤ x`,
     `walkSurviveProb p N x ≤ 200 * (x + 1) / √(N + 1)`.
3. **Exact Two-Sided Ballot Order (`ExactTwoSidedBallotOrderBase`):**
   - `exact_two_sided_ballot_card_order`: `C(L, m_min(L)) / L ≤ |C_L| ≤ cBallotHi * C(L, m_min(L)) / L`
     for all `L ≥ 2`.
4. **Uniform Excursion Tightness & Almost-All Adelic Coupling (`BallotExcursionTightnessBase`):**
   - `uniform_ballot_excursion_carry_ratio_expectation_le` and
     `almost_all_sharp_adelic_zero_wrap_coupling`: `E_{C_L}[C_L / 3^{m_L}] ≤ C_exc` and at least
     `(1 - ε) |C_L|` words satisfy `0 < z3 / 3^{m_L} - z2 / 2^L ≤ C_exc / (ε * 2^L)`.
5. **Pruned Boundary-Slice `mod 3`/`mod 9` Rigidity & Spike Identity (`PrunedBoundaryRigidityBase`):**
   - `pruned_boundary_slice_mod3_mod9_rigidity_and_spike_identity`: at every pruned depth `L ≥ 2`,
     `prunedBoundaryFinset L` is non-empty, satisfies `z3 ≡ 2 (mod 3)`, `z3 mod 9 ∈ {2, 8}`,
     `1/2 ≤ ‖S_2‖` (for `L ≥ 3`), and represents every boundary spike `3^{m_0 - d}` identically.

Honest scope: this `Side A` unconditional package does **not** clear permanent boundary spikes
`3^{m_0 - O(1)}` on pruned depths, cross `#595`'s linear `δ = 0.06` `L^2` ceiling (`96.693%`), or
close the open aperiodic Collatz core `3 z_L^{+1}(w) > C_9 (L + 1)^{10}` on `C_L^{aper}`.
-/

namespace CollatzAnalytic.UnconditionalZeroDimSpectrumAndBallotExcursionCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.DiscreteMartingaleBallotStoppingBase
open CollatzAnalytic.AllShellZeroDimSpectrumAndMomentBase
open CollatzAnalytic.ExactTwoSidedBallotOrderBase
open CollatzAnalytic.BallotExcursionTightnessBase
open CollatzAnalytic.PrunedBoundaryRigidityBase

/-- **Principal Declaration `#610` (`0` Extra Axioms, `Side A` Unconditional Package):**
Bundles zero-dimension full-dual-group exponential and super-polynomial decay, high-`p` odd-shell
moment collapse, the discrete optional-stopping martingale ballot barrier, the exact two-sided
asymptotic order of `|C_L|`, uniform carry-ratio excursion tightness with Markov sharp adelic
coupling, and pruned boundary-slice `mod 3`/`mod 9` rigidity with exact boundary-spike identity. -/
theorem unconditional_zero_dim_spectrum_and_ballot_excursion_core :
    (∀ η : ℝ, 0 < η →
      ∃ c_dec : ℝ, 0 < c_dec ∧ ∃ L₀ : ℕ, 8 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        (∃ F : Finset (ZMod (2 ^ L)),
          2 ^ L - 2 ^ ⌊η * (L : ℝ)⌋₊ ≤ F.card ∧
          ∀ r ∈ F, ‖ballotNu 0 0 L r‖ ≤ lambdaFree6 ^ ⌊c_dec * (L : ℝ)⌋₊) ∧
        (∀ c : ℤ, Odd c →
          ∃ F : Finset (ZMod (2 ^ L)),
            2 ^ L - 2 ^ ⌊η * (L : ℝ)⌋₊ ≤ F.card ∧
            ∀ r ∈ F, ‖ballotNu 0 0 L ((c : ZMod (2 ^ L)) * r)‖ ≤
              lambdaFree6 ^ ⌊c_dec * (L : ℝ)⌋₊)) ∧
    (∀ η : ℝ, 0 < η → ∀ D : ℕ,
      ∃ L₀ : ℕ, 8 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∃ F : Finset (ZMod (2 ^ L)),
          2 ^ L - 2 ^ ⌊η * (L : ℝ)⌋₊ ≤ F.card ∧
          ∀ r ∈ F, ‖ballotNu 0 0 L r‖ ≤ ((L : ℝ) + 1) ^ (-(D : ℤ))) ∧
    (∀ η : ℝ, 0 < η →
      ∃ p₀ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ p : ℕ, p₀ ≤ p →
        ∑ r₀ ∈ (Finset.range (2 ^ L)).filter Odd,
          ‖ballotNu 0 0 L (r₀ : ZMod (2 ^ L))‖ ^ p ≤ (2 : ℝ) ^ (η * (L : ℝ))) ∧
    (∀ p : ℝ, (1 : ℝ) / 4 ≤ p → p ≤ (3 : ℝ) / 4 → ∀ N : ℕ, ∀ x : ℝ, 0 ≤ x →
      walkSurviveProb p N x ≤ 200 * (x + 1) / Real.sqrt ((N : ℝ) + 1)) ∧
    (∃ cBallotHi : ℝ, 0 < cBallotHi ∧ ∀ L : ℕ, 2 ≤ L →
      (Nat.choose L (ballotMinM L) : ℝ) / (L : ℝ) ≤ (ballotCount 0 0 L : ℝ) ∧
      (ballotCount 0 0 L : ℝ) ≤ cBallotHi * (Nat.choose L (ballotMinM L) : ℝ) / (L : ℝ)) ∧
    (∃ C_exc : ℝ, 0 < C_exc ∧ ∀ L : ℕ, 1 ≤ L →
      (∑ w ∈ ballotFinset 0 0 L, (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w) /
        (ballotCount 0 0 L : ℝ) ≤ C_exc ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (1 - ε) * (ballotCount 0 0 L : ℝ) ≤
          (((ballotFinset 0 0 L).filter (fun w =>
            0 < (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w - ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L ∧
            (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w - ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L ≤
              C_exc / (ε * (2 : ℝ) ^ L))).card : ℝ)) ∧
    (∀ L : ℕ, 2 ≤ L → isFreeDepth (L - 1) = false →
      0 < (prunedBoundaryFinset L).card ∧
      (∀ w ∈ prunedBoundaryFinset L,
        z3Output L w % 3 = 2 ∧ (L ≥ 3 → z3Output L w % 9 = 2 ∨ z3Output L w % 9 = 8)) ∧
      (L ≥ 3 → (1 : ℝ) / 2 ≤
        ‖(∑ w ∈ prunedBoundaryFinset L, eReal ((z3Output L w : ℝ) / 9)) /
          ((prunedBoundaryFinset L).card : ℂ)‖) ∧
      (∀ d : ℕ, d ≤ ballotMinM L →
        ballotNu 0 0 L ((3 ^ (ballotMinM L - d) : ℕ) : ZMod (2 ^ L)) =
          (∑ w ∈ prunedBoundaryFinset L,
            eReal ((z3Output L w : ℝ) / (3 : ℝ) ^ d -
              (finWordC L w : ℝ) / ((3 : ℝ) ^ d * (2 : ℝ) ^ L))) /
            ((ballotCount 0 0 L : ℝ) : ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact zero_dim_full_dual_group_exponential_decay
  · exact subexp_exceptional_superpoly_decay_full_dual_group
  · exact high_p_odd_shell_moment_collapse
  · intro p hp0 hp1 N x hx; exact walkSurviveProb_le_const_div_sqrt hp0 hp1 N x hx
  · exact exact_two_sided_ballot_card_order
  · obtain ⟨C_exc, hC, hbd⟩ := uniform_ballot_excursion_carry_ratio_expectation_le
    exact ⟨C_exc, hC, fun L hL => ⟨hbd L hL, fun ε hε0 hε1 =>
      almost_all_sharp_adelic_zero_wrap_coupling hC hε0 hε1 hL (hbd L hL)⟩⟩
  · intro L hL hpruned
    exact pruned_boundary_slice_mod3_mod9_rigidity_and_spike_identity hL hpruned

end

end CollatzAnalytic.UnconditionalZeroDimSpectrumAndBallotExcursionCore

/- APAF Bioinformatics | UnconditionalZeroDimSpectrumAndBallotExcursionCore.lean | Approved | 2026-12-20 -/
