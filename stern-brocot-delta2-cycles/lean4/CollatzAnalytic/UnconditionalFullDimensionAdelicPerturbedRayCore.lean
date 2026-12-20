/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicPrefixSuffixSplittingBase
import CollatzAnalytic.BallotShellParsevalBase
import CollatzAnalytic.BallotSlackConcentrationBase
import CollatzAnalytic.UnconditionalArbitraryNodeMinLoud3Base
import CollatzAnalytic.UnconditionalFullDimensionPerturbedRayBase
import CollatzAnalytic.UnconditionalFullDimensionLinearGapAndWitnessBase

/-!
# Unconditional Full-Dimension Adelic Perturbed-Ray & Shell `L²` Core (`#608`, `0` Axioms)

Principal Declaration **`#608`** (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`):
unites exact conductor-shell `L²` Parseval, Raney + exponential-tilt ballot-slack concentration,
bridge-free `2`-adic/`3`-adic prefix-suffix splitting, arbitrary-node `minLoud3` decay, and
full-dimension `2^{\lfloor (1 - ε) L \rfloor}` unconditional Fourier vanishing directly on the
actual unweighted Collatz strict-ballot tree `C_L`:
1. **Theorem 1:** Exact closed-form odd-shell `L²` Parseval for all `1 ≤ l ≤ L` and exact
   vanishing at pure-free Sturmian depths (`2^L < 3^{ballotMinM (L - 1)}`).
2. **Theorems 2A & 2B:** Raney cyclic-shift lower bound `choose L m ≤ L * |C_L|` and elementary
   exponential-tilt ballot-slack tail concentration bound on `P_{C_L}(m_{t₀} ≥ ballotMinM t₀ + G)`.
3. **Theorem 3A:** Exact bridge-free `2`-adic/`3`-adic prefix-suffix splitting eliminating any
   arbitrary integer perturbation `2^{L - t₀} * b` outside `ballotFourierSum3`.
4. **Theorem 3B:** Arbitrary-node ratio-dependent `minLoud3` lower bound from any alive `(t₀, m₀)`.
5. **Theorems 4A, 4B, & 4C:** Uniform `o(1)` vanishing (sublinear `K(L) = o(L)`), linear-cofactor
   spectral gap `< 1` (`0 < δ₃ ≤ ε² * deltaBL3 / 32`), and explicit zero-collision `Finset` witness
   of cardinality `2^{\lfloor (1 - ε) L \rfloor}` (both unshifted and fixed-shift `c * r`).

Explicitly does **NOT** clear generic unstructured frequencies outside these cosets, cross `#595`'s
linear `δ = 0.06` `L²` ceiling (`96.693%`), or close the open aperiodic Collatz core
`3 z_L^{+1}(w) > C_9 (L + 1)^{10}` on `C_L^{aper}`.
-/

namespace CollatzAnalytic.UnconditionalFullDimensionAdelicPerturbedRayCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
open CollatzAnalytic.ThreeAdicBallotSupermartingaleAndStreaksBase
open CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase
open CollatzAnalytic.AdelicPrefixSuffixSplittingBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.BallotSlackConcentrationBase
open CollatzAnalytic.UnconditionalMinLoud3RatioBase
open CollatzAnalytic.UnconditionalArbitraryNodeMinLoud3Base
open CollatzAnalytic.UnconditionalFullDimensionPerturbedRayBase
open CollatzAnalytic.UnconditionalFullDimensionLinearGapAndWitnessBase

/-- **Principal Declaration `#608` (`0` Extra Axioms, Zero `sorryAx`, Zero `Lean.ofReduceBool`):**
Unconditional exact conductor-shell `L²` Parseval, Raney + exponential-tilt ballot-slack
concentration, bridge-free `2`-adic/`3`-adic prefix-suffix splitting, arbitrary-node `minLoud3`
ratio bound, and full-dimension `2^{\lfloor (1 - ε) L \rfloor}` perturbed-ray Fourier vanishing
and linear-cofactor spectral gap directly on the actual unweighted Collatz strict-ballot tree `C_L`. -/
theorem unconditional_full_dimension_adelic_perturbed_ray_and_shell_l2_core :
    -- (1) Theorem 1: Exact conductor-shell L² Parseval & pure-free depth vanishing on C_L
    ((∀ {L l : ℕ}, 1 ≤ L → 1 ≤ l → l ≤ L →
        ∑ r₀ ∈ (Finset.range (2 ^ l)).filter Odd,
            ‖ballotNu 0 0 L (((2 ^ (L - l) * r₀ : ℕ) : ZMod (2 ^ L)))‖ ^ 2 =
          ((2 ^ (l - 1) : ℕ) : ℝ) / ((ballotCount 0 0 L : ℝ) ^ 2) *
            ∑ w' ∈ ballotFinset 0 0 (l - 1), (shellCountDiff L l (finOnes (l - 1) w') : ℝ) ^ 2) ∧
      (∀ {L : ℕ}, 2 ≤ L → 2 ^ L < 3 ^ ballotMinM (L - 1) →
        ∑ r₀ ∈ (Finset.range (2 ^ L)).filter Odd,
            ‖ballotNu 0 0 L ((r₀ : ZMod (2 ^ L)))‖ ^ 2 = 0)) ∧
    -- (2) Theorems 2A & 2B: Raney cyclic-shift lower bound & exponential-tilt slack concentration
    ((∀ {L m : ℕ}, 1 ≤ L → m ≤ L → 2 ^ L < 3 ^ m →
        Nat.choose L m ≤ L * ballotCount 0 0 L) ∧
      (∀ {L t₀ G : ℕ} {η : ℝ}, 1 ≤ L → t₀ ≤ L → 4 ≤ G → 0 ≤ η → η ≤ 1 →
        (((ballotFinset 0 0 L).filter
            (fun w => ballotMinM t₀ + G ≤ onesTotal t₀ (extWord L w))).card : ℝ) /
          (ballotCount 0 0 L : ℝ) ≤
          (L : ℝ) * ((L : ℝ) + 1) * (3 / 5 : ℝ) ^ (G / 2) +
          (L : ℝ) * ((L : ℝ) + 1) ^ 3 *
            Real.exp (-η * ((G : ℝ) / 2 - 1) + η ^ 2 * (t₀ : ℝ) / 4))) ∧
    -- (3) Theorem 3A: Bridge-free 2-adic/3-adic prefix-suffix splitting (arbitrary b : ℤ)
    (∀ {L t₀ u v a : ℕ} {r_base : ℤ}, 1 ≤ L → t₀ ≤ L → u ≤ L → 3 ^ v ≤ 2 ^ L →
      r_base.natAbs = 2 ^ u * a * 3 ^ v → ∀ b : ℤ,
        ‖ballotNu 0 0 L (((r_base + (2 : ℤ) ^ (L - t₀) * b : ℤ) : ZMod (2 ^ L)))‖ ≤
          2 * Real.pi * (r_base.natAbs : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L) +
          (∑ w_top ∈ ballotFinset 0 0 t₀,
            ‖ballotFourierSum3 (L - u) v a t₀ (finOnes t₀ w_top) (L - t₀)‖) /
          (ballotCount 0 0 L : ℝ)) ∧
    -- (4) Theorem 3B: Arbitrary-node ratio-dependent minLoud3 lower bound on C_L
    (∀ (L u v a K_a G D_3 t₀ m₀ : ℕ) (M_ratio : ℝ),
      u ≤ L → t₀ ≤ L - u → 2 ^ t₀ ≤ 3 ^ m₀ → Odd a → ¬ (3 ∣ a) → a < 3 ^ K_a →
      8 ≤ G → m₀ ≤ v + G → 1 ≤ D_3 → 3 ^ (v + D_3 + 11) ≤ 2 ^ (L - u) →
      1 ≤ M_ratio → ((L - u : ℕ) : ℝ) ≤ M_ratio * (D_3 : ℝ) →
      let Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 2 * (G : ℝ) + 37)
      Real.log Q ≤
        (((minLoud3 (L - u) v a t₀ m₀ : ℕ) : ℝ) + 2) *
          (Real.log (6 * (C_BL3 : ℝ)) + 2 * Real.log (Real.log (max (8 * M_ratio * Q) 4)))) ∧
    -- (5) Theorem 4A: Sublinear-cofactor perturbed smooth-ray vanishing (arbitrary b : ℤ)
    (∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ (K : ℕ → ℕ), (∀ L, 1 ≤ K L) →
      Filter.Tendsto (fun L : ℕ => (K L : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) →
      ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        ∀ (t₀ u v a : ℕ) (r_base b : ℤ),
          t₀ ≤ Nat.floor ((1 - ε) * (L : ℝ)) →
          u ≤ Nat.floor (ε * (L : ℝ) / 4) →
          r_base.natAbs = 2 ^ u * a * 3 ^ v →
          (r_base.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) →
          Odd a → ¬ (3 ∣ a) → a < 3 ^ (K L) → ballotMinM t₀ ≤ v + K L →
          ‖ballotNu 0 0 L (((r_base + (2 : ℤ) ^ (L - t₀) * b : ℤ) : ZMod (2 ^ L)))‖ < η) ∧
    -- (6) Theorem 4B: Linear-cofactor perturbed smooth-ray spectral gap < 1 (arbitrary b : ℤ)
    (∀ (ε δ₃ : ℝ), 0 < ε → ε ≤ 1 / 2 → 0 < δ₃ → δ₃ ≤ ε ^ 2 * deltaBL3 / 32 →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        ∀ (t₀ u v a : ℕ) (r_base b : ℤ),
          t₀ ≤ Nat.floor ((1 - ε) * (L : ℝ)) →
          u ≤ Nat.floor (ε * (L : ℝ) / 4) →
          r_base.natAbs = 2 ^ u * a * 3 ^ v →
          (r_base.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) →
          Odd a → ¬ (3 ∣ a) → a < 3 ^ Nat.floor (δ₃ * (L : ℝ)) →
          ballotMinM t₀ ≤ v + Nat.floor (δ₃ * (L : ℝ)) →
          ‖ballotNu 0 0 L (((r_base + (2 : ℤ) ^ (L - t₀) * b : ℤ) : ZMod (2 ^ L)))‖ ≤
            (1 + Real.exp (-cRatioBL3 *
              (Real.log (1 / (ε * deltaBL3)) / Real.log (Real.log (1 / (ε * deltaBL3)))))) / 2) ∧
    -- (7) Theorem 4C: Explicit zero-collision 2^{⌊(1 - ε) L⌋} vanishing family (unshifted & shifted)
    (∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 → ∀ (η : ℝ), 0 < η →
      (∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        ∃ F : Finset (ZMod (2 ^ L)),
          F.card = 2 ^ Nat.floor ((1 - ε) * (L : ℝ)) ∧
          ∀ r ∈ F, ‖ballotNu 0 0 L r‖ < η) ∧
      (∀ c : ℤ, c ≠ 0 → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        ∃ F : Finset (ZMod (2 ^ L)),
          F.card = 2 ^ Nat.floor ((1 - ε) * (L : ℝ)) ∧
          ∀ r ∈ F, ‖ballotNu 0 0 L ((c : ZMod (2 ^ L)) * r)‖ < η)) :=
  ⟨⟨fun hL hl1 hlL => exact_actual_ballot_conductor_shell_l2_parseval hL hl1 hlL,
    fun hL hfree => pure_free_depth_odd_shell_l2_eq_zero hL hfree⟩,
   ⟨fun hL hm hgt => raney_strict_ballot_choose_lower_bound hL hm hgt,
    fun hL ht₀ hG hη0 hη1 => actual_ballot_slack_tail_concentration_bound hL ht₀ hG hη0 hη1⟩,
   fun hL ht₀ hu hv hr_eq b => norm_ballotNu_perturbed_ray_le_prefix_suffix_split hL ht₀ hu hv hr_eq b,
   fun L u v a K_a G D_3 t₀ m₀ M_ratio hu ht₀_le hle₀ ha_odd ha3 ha_lt hG8 hm₀_hi hD1 hdepth hMR_pos htD =>
     unconditional_minLoud3_ratio_bound_from_node L u v a K_a G D_3 t₀ m₀ M_ratio
       hu ht₀_le hle₀ ha_odd ha3 ha_lt hG8 hm₀_hi hD1 hdepth hMR_pos htD,
   fun ε hε_pos hε_le K hK1 hsub η hη =>
     unconditional_perturbed_smooth_ray_sublinear_vanishing ε hε_pos hε_le K hK1 hsub η hη,
   fun ε δ₃ hε_pos hε_le hδ_pos hδ_le =>
     unconditional_perturbed_smooth_ray_linear_cofactor_gap ε δ₃ hε_pos hε_le hδ_pos hδ_le,
   fun ε hε_pos hε_le η hη =>
     unconditional_full_dimension_zero_collision_ballot_vanishing ε hε_pos hε_le η hη⟩

end

end CollatzAnalytic.UnconditionalFullDimensionAdelicPerturbedRayCore

/- APAF Bioinformatics | UnconditionalFullDimensionAdelicPerturbedRayCore.lean | Approved | 2026-12-20 -/
