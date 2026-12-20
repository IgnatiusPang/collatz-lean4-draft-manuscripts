/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.ThreeAdicBallotEquidistributionBase
import CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
import CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase
import CollatzAnalytic.ThreeAdicBallotSupermartingaleAndStreaksBase
import CollatzAnalytic.UnconditionalMinLoud3RatioBase
import CollatzAnalytic.UnconditionalHighRayBallotVanishingBase

/-!
# Unconditional Adelic `2`/`3`-Adic Duality, `3`-Adic Bugeaud-Laurent, & High-Ray Core (`#607`)

Principal Declaration **`#607`** (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`):
unites $\mathbb{R}_{>0}$, $\mathbb{Z}_2$, and $\mathbb{Z}_3$ directly on the actual unweighted
Collatz strict-ballot tree `C_L`:
1. **Theorem 1:** Universal zero-wrap `2`-adic <-> `3`-adic duality & exact Fourier transfer.
2. **Corollary 1B:** First `0`-axiom `3`-adic Weyl equidistribution & `exp(-c_disc * log L / log log L)`
   arc discrepancy of `z3Output L w / 3^{finOnes L w}` on `C_L`.
3. **Theorem 2 & Corollary 2B:** `0`-axiom `3`-adic Bugeaud-Laurent height-ratio two-logarithm
   theorem (`C_BL3 = 345,600`, `u₁ = 4 = 1 + 3`) and backward run-pair transition cap.
4. **Theorem 3:** Ratio-dependent `minLoud3` lower bound on `C_L` via adaptive `h₃ = 5` forcing.
5. **Theorems 4A, 4B, & 4C:** First `0`-axiom breaking of `#604`'s `0.50 L` half-bandwidth wall
   up to `(1 - ε) L` across `{2, 3}`-smooth composite rays `r = ± 2^u * a * 3^v` (sublinear
   cofactor `o(1)` vanishing, linear cofactor `0 < δ₃ ≤ ε^2 * deltaBL3` spectral gap `< 1`, and
   fixed nonzero shift `c * r`).

Explicitly does **NOT** clear generic unstructured high frequencies with large `3`-free cofactor
(`|a| ≈ 2^{0.5 L}`), cross `#595`'s linear `δ = 0.06` `L^2` ceiling (`96.693%`), or close the open
aperiodic Collatz core `3 z_L^{+1}(w) > C_9 (L + 1)^{10}` on `C_L^{aper}`.
-/

namespace CollatzAnalytic.UnconditionalAdelicDualityAndHighRayBallotCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.ThreeAdicBallotEquidistributionBase
open CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
open CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase
open CollatzAnalytic.ThreeAdicBallotSupermartingaleAndStreaksBase
open CollatzAnalytic.UnconditionalMinLoud3RatioBase
open CollatzAnalytic.UnconditionalHighRayBallotVanishingBase

/-- **Principal Declaration `#607` (`0` Extra Axioms, Zero `sorryAx`, Zero `Lean.ofReduceBool`):**
Unconditional adelic `2`-adic/`3`-adic duality, `3`-adic Weyl equidistribution & arc discrepancy,
`3`-adic Bugeaud-Laurent height-ratio two-logarithm theorem (`C_BL3 = 345,600`), ratio-dependent
`minLoud3` lower bound, and high-ray Fourier vanishing / spectral gap up to `(1 - ε) L` on the
actual unweighted Collatz strict-ballot tree `C_L`. -/
theorem unconditional_adelic_duality_three_adic_bugeaud_laurent_and_high_ray_core :
    -- (1) Theorem 1: Universal zero-wrap 2-adic <-> 3-adic duality & Fourier transfer on C_L
    (∀ (L : ℕ), 1 ≤ L → ∀ r : ℤ,
      (∀ w ∈ ballotFinset 0 0 L,
        2 ^ L * z3Output L w = 3 ^ finOnes L w * (zPreimage L w).val + finWordC L w ∧
        1 ≤ z3Output L w ∧ z3Output L w < 3 ^ finOnes L w) ∧
      ‖ballotNu 0 0 L (r : ZMod (2 ^ L)) - ballotNu3Raw L r‖ ≤
        2 * Real.pi * (r.natAbs : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L)) ∧
    -- (2) Corollary 1B: 0-axiom 3-adic Weyl equidistribution & arc discrepancy on C_L
    ((∀ c : ℤ, c ≠ 0 → ∀ (S : Finset ℤ) (a : ℤ → ℂ),
        Filter.Tendsto
          (fun L : ℕ =>
            (∑ w ∈ ballotFinset 0 0 L,
              ∑ r ∈ S, a r * eReal (((r * c : ℤ) : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)) /
            ((ballotCount 0 0 L : ℝ) : ℂ))
          Filter.atTop (nhds (if 0 ∈ S then a 0 else 0))) ∧
      (∃ (c_disc : ℝ) (L₀ : ℕ), 0 < c_disc ∧
        ∀ L : ℕ, L₀ ≤ L → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 →
          |(((ballotFinset 0 0 L).filter
              (fun w => α ≤ (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w ∧
                (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w < β)).card : ℝ) /
            (ballotCount 0 0 L : ℝ) - (β - α)| ≤
          Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))) ∧
    -- (3) Theorem 2 & Corollary 2B: 0-axiom 3-adic Bugeaud-Laurent theorem (C_BL3 = 345,600)
    ((∀ {e H : ℕ} {b a : ℤ}, ¬ ((3 : ℤ) ∣ b) → ¬ ((3 : ℤ) ∣ a) → 1 ≤ H →
        b.natAbs < 3 ^ H → a.natAbs < 3 ^ H → (2 : ℤ) ^ e * b ≠ a →
        (padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs : ℝ) ≤
          (C_BL3 : ℝ) * (H : ℝ) * (Real.log (max ((e : ℝ) / (H : ℝ)) 4)) ^ 2) ∧
      (∀ {u r H q : ℕ}, ¬ (3 ∣ q) → 1 ≤ H →
        q < 3 ^ H → 2 ^ r < 3 ^ H → 1 ≤ r → 2 ^ (r + u) * q ≠ 2 ^ r - 1 →
        (padicValNat 3 ((2 : ℤ) ^ (r + u) * (q : ℤ) - ((2 ^ r - 1 : ℕ) : ℤ)).natAbs : ℝ) ≤
          (C_BL3 : ℝ) * (H : ℝ) * (Real.log (max (((r + u : ℕ) : ℝ) / (H : ℝ)) 4)) ^ 2)) ∧
    -- (4) Theorem 3: Ratio-dependent minLoud3 lower bound on actual C_L
    (∀ (L u v a K_a D_3 : ℕ) (M_ratio : ℝ),
      u ≤ L → Odd a → ¬ (3 ∣ a) → a < 3 ^ K_a → 1 ≤ D_3 →
      3 ^ (v + D_3 + 11) ≤ 2 ^ (L - u) → 1 ≤ M_ratio →
      ((L - u : ℕ) : ℝ) ≤ M_ratio * (D_3 : ℝ) →
      let Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 37)
      Real.log Q ≤
        (((minLoud3 (L - u) v a 0 0 : ℕ) : ℝ) + 2) *
          (Real.log (6 * (C_BL3 : ℝ)) + 2 * Real.log (Real.log (max (8 * M_ratio * Q) 4)))) ∧
    -- (5) Theorem 4A: Sublinear-cofactor smooth-ray vanishing up to (1 - ε) L
    (∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ (K : ℕ → ℕ), (∀ L, 1 ≤ K L) →
      Filter.Tendsto (fun L : ℕ => (K L : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) →
      ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        ∀ (u v a : ℕ) (r : ℤ),
          r.natAbs = 2 ^ u * a * 3 ^ v →
          (r.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) →
          Odd a → ¬ (3 ∣ a) → a < 3 ^ (K L) →
          ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ < η) ∧
    -- (6) Theorem 4B: Linear-cofactor smooth-ray spectral gap up to (1 - ε) L (δ₃ ≤ ε^2 * deltaBL3)
    (∀ (ε δ₃ : ℝ), 0 < ε → ε ≤ 1 / 2 → 0 < δ₃ → δ₃ ≤ ε ^ 2 * deltaBL3 →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        ∀ (u v a : ℕ) (r : ℤ),
          r.natAbs = 2 ^ u * a * 3 ^ v →
          (r.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) →
          Odd a → ¬ (3 ∣ a) → a < 3 ^ Nat.floor (δ₃ * (L : ℝ)) →
          ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
            (1 + Real.exp (-cRatioBL3 *
              (Real.log (1 / (ε * deltaBL3)) / Real.log (Real.log (1 / (ε * deltaBL3)))))) / 2) ∧
    -- (7) Theorem 4C: Fixed nonzero shift c * r extension of Theorems 4A and 4B
    (∀ (c : ℤ), c ≠ 0 → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      (∀ (K : ℕ → ℕ), (∀ L, 1 ≤ K L) →
        Filter.Tendsto (fun L : ℕ => (K L : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) →
        ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          ∀ (u v a : ℕ) (r : ℤ),
            r.natAbs = 2 ^ u * a * 3 ^ v →
            (r.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) →
            Odd a → ¬ (3 ∣ a) → a < 3 ^ (K L) →
            ‖ballotNu 0 0 L (((c * r : ℤ) : ZMod (2 ^ L)))‖ < η) ∧
      (∀ δ₃ : ℝ, 0 < δ₃ → δ₃ ≤ ε ^ 2 * deltaBL3 / 8 →
        ∃ (γ : ℝ) (L₀ : ℕ), γ < 1 ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ (u v a : ℕ) (r : ℤ),
            r.natAbs = 2 ^ u * a * 3 ^ v →
            (r.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) →
            Odd a → ¬ (3 ∣ a) → a < 3 ^ Nat.floor (δ₃ * (L : ℝ)) →
            ‖ballotNu 0 0 L (((c * r : ℤ) : ZMod (2 ^ L)))‖ ≤ γ)) :=
  ⟨fun _ hL r =>
      ⟨fun _ hw =>
          let h := z3Output_exact_and_no_wrap hL hw
          ⟨h.1, h.2.1, h.2.2.1⟩,
        exact_adelic_two_three_duality_and_fourier_transfer hL r⟩,
    unconditional_actual_ballot_tree_three_adic_equidistribution_and_discrepancy,
    ⟨fun hb ha hH hbl hal hne =>
        unconditional_bugeaud_laurent_three_adic_ratio_bound hb ha hH hbl hal hne,
      fun hq3 hH hql h2l hr hne =>
        unconditional_bugeaud_laurent_three_adic_run_pair_cap hq3 hH hql h2l hr hne⟩,
    fun L u v a K_a D_3 M_ratio hu ha_odd ha3 ha_lt hD1 hdepth hMR_pos htD =>
      unconditional_minLoud3_ratio_bound L u v a K_a D_3 M_ratio
        hu ha_odd ha3 ha_lt hD1 hdepth hMR_pos htD,
    fun ε hε_pos hε_le K hK1 hsub η hη =>
      unconditional_smooth_ray_sublinear_cofactor_vanishing ε hε_pos hε_le K hK1 hsub η hη,
    fun ε δ₃ hε_pos hε_le hδ_pos hδ_le =>
      unconditional_smooth_ray_linear_cofactor_spectral_gap ε δ₃ hε_pos hε_le hδ_pos hδ_le,
    fun c hc ε hε_pos hε_le =>
      unconditional_smooth_ray_shifted_vanishing_and_gap c hc ε hε_pos hε_le⟩

end

end CollatzAnalytic.UnconditionalAdelicDualityAndHighRayBallotCore

/- APAF Bioinformatics | UnconditionalAdelicDualityAndHighRayBallotCore.lean | Approved | 2026-12-20 -/
