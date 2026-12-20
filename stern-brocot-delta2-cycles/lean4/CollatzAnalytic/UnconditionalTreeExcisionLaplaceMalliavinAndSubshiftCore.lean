/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PrefixSubtreeExcisionAndSignedParsevalBase
import CollatzAnalytic.TreeLaplaceRecursionAndBilinearSplitBase
import CollatzAnalytic.AllShellMalliavinCompletionDerivativeBase
import CollatzAnalytic.ZeroZeroFreeSupercriticalSubshiftBase
import CollatzAnalytic.ZeroZeroFreeBoundarySpikeDecayBase

/-!
# Tree Excision, Laplace-Bilinear Split, All-Shell Malliavin, & `00`-Free Subshift (`#615`)

Principal Declaration **`#615`** (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **Pillar 1 (`PrefixSubtreeExcisionAndSignedParsevalBase`, `Side A` + `Side B`):**
   - Exact first-zero `1^j 0 *` prefix-subtree partition and `2`-adic affine congruence
     (without inverting `2` modulo `2 ^ m`).
   - Exact `1^K`-excision removing `1^L` while preserving `100%` of `[0, 2^K - 1)` leaves.
   - Universal **arbitrary-signed-real** `50/50` Re/Im Parseval equipartition sharpening `#614`
     from positive probability measures to every `f : (Fin L → Bool) → ℝ`.
2. **Pillar 2 (`TreeLaplaceRecursionAndBilinearSplitBase`, `Side A`):**
   - Exact one-sided Tree Laplace free-depth factorisation and pruned-depth boundary-subtraction
     recursion, `exp(-1) * N_L(W) ≤ L_L(1/W)`, and `Foil 1a` `1^L` asymmetry.
   - Exact `t = B` bilinear tree-split congruence and integer unwrapping for `3^m < 2^{L - B}`.
3. **Pillar 3 (`AllShellMalliavinCompletionDerivativeBase`, `Side A`):**
   - Exact all-shell `v ≤ L - 2` Malliavin completion-derivative parity-wave identity generalising
     `#614`, closed-form dyadic-shell `L²` energy, and complete partition
     `∑_{v < L} E_v(L) = 2^L / |C_L| - 1`.
4. **Pillar 4 (`ZeroZeroFreeSupercriticalSubshiftBase`, `ZeroZeroFreeBoundarySpikeDecayBase`, `Side A`):**
   - Exact double-`r = 1` `mod 12` Syracuse lock (`q₁ % 12 ∈ {1, 11}`).
   - Supercritical Fibonacci lower bound on `no00BallotFinset L`, exponential vanishing of
     boundary-slice density and the linear boundary band `m ≤ ballotMinM L + L / 100`, and uniform
     exponential vanishing of boundary-slice Fourier sums across **all** frequencies `r`
     (resolving `DE-0267` on the `00`-free subshift).

Honest scope: `collatz_conjecture_closed = False`. Explicitly does **not** cross `#595`'s linear
`δ = 0.06` `L^2` ceiling (`96.693%`), `#612`'s Poisson variance floor, Regime-B `h_min = 2` on
`000`-free (`r_i ≤ 2`) or general `C_L^{aper}`, or prove `3 z_L^{+1}(w) > C_9 (L + 1)^{10}`.
-/

namespace CollatzAnalytic.UnconditionalTreeExcisionLaplaceMalliavinAndSubshiftCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.PrefixSubtreeExcisionAndSignedParsevalBase
open CollatzAnalytic.TreeLaplaceRecursionAndBilinearSplitBase
open CollatzAnalytic.AllShellMalliavinCompletionDerivativeBase
open CollatzAnalytic.ZeroZeroFreeSupercriticalSubshiftBase
open CollatzAnalytic.ZeroZeroFreeBoundarySpikeDecayBase

/-- **Principal Declaration `#615` (`0` Extra Axioms, `Side A`/`Side B` Unconditional Package):**
Bundles prefix-subtree excision and arbitrary-signed-real `50/50` Parseval equipartition,
one-sided Tree Laplace recursion and exact `t = B` bilinear tree split, all-shell Malliavin
parity-wave identity and complete dyadic-shell Parseval partition, and `00`-free supercritical
exponential boundary-density/band/Fourier-spike decay plus double-`r = 1` `mod 12` Syracuse lock. -/
theorem unconditional_tree_excision_laplace_malliavin_and_subshift_core :
    (∀ L : ℕ, 2 ≤ L → ∀ w ∈ ballotFinset 0 0 L,
      (w = (fun _ => true) ∧ zPreimage L w = -1) ∨
      (∃ j : ℕ, ∃ hj : j < L, 2 ≤ j ∧
        (∀ i : Fin L, i.val < j → w i = true) ∧
        w ⟨j, hj⟩ = false ∧
        (zPreimage L w).val % 2 ^ (j + 1) = 2 ^ j - 1 ∧
        let u : Fin (L - j - 1) → Bool := fun i => w ⟨j + 1 + i.val, by omega⟩
        let k : ℕ := (zPreimage L w).val / 2 ^ (j + 1)
        2 ^ (L - j) ∣
          (3 ^ j * (2 * k + 1) - (2 * (zPreimage (L - j - 1) u).val + 1) : ℤ).natAbs)) ∧
    (∀ L K W : ℕ, K ≤ L → W ≤ 2 ^ K - 1 →
      (fun _ : Fin L => true) ∉ excised1KFinset L K ∧
      ∀ w ∈ ballotFinset 0 0 L, (zPreimage L w).val < W → w ∈ excised1KFinset L K) ∧
    (∀ L : ℕ, 2 ≤ L → ∀ f : (Fin L → Bool) → ℝ,
      (∑ r : ZMod (2 ^ L), (signedHat L f r).re ^ 2 =
        ((2 : ℝ) ^ L / 2) * ∑ w ∈ ballotFinset 0 0 L, (f w) ^ 2) ∧
      (∑ r : ZMod (2 ^ L), (signedHat L f r).im ^ 2 =
        ((2 : ℝ) ^ L / 2) * ∑ w ∈ ballotFinset 0 0 L, (f w) ^ 2)) ∧
    (∀ L : ℕ, 2 ≤ L → isFreeDepth (L - 1) = true → ∀ lam : ℝ,
      treeLaplace L lam = (1 + Real.exp (-lam * (2 : ℝ) ^ (L - 1))) * treeLaplace (L - 1) lam) ∧
    (∀ L : ℕ, 2 ≤ L → isFreeDepth (L - 1) = false → ∀ lam : ℝ,
      treeLaplace L lam =
        (1 + Real.exp (-lam * (2 : ℝ) ^ (L - 1))) * treeLaplace (L - 1) lam -
          ∑ w ∈ (ballotFinset 0 0 (L - 1)).filter (fun w => finOnes (L - 1) w = ballotMinM (L - 1)),
            Real.exp (-lam * ((zPreimage (L - 1) w).val : ℝ)) *
              (if Odd (z3Output (L - 1) w) then Real.exp (-lam * (2 : ℝ) ^ (L - 1)) else 1)) ∧
    (∀ L W : ℕ, 1 ≤ W → ∀ lam : ℝ, 0 < lam →
      Real.exp (-1) * (posWindowCount L W : ℝ) ≤ treeLaplace L (1 / (W : ℝ)) ∧
      Real.exp (-lam) ≤ treeLaplaceNeg L lam) ∧
    (∀ B L : ℕ, 1 ≤ B → ∀ hBL : B < L, ∀ w ∈ ballotFinset 0 0 L,
      let u : Fin B → Bool := fun i => w ⟨i.val, lt_trans i.isLt hBL⟩
      let v : Fin (L - B) → Bool := fun i => w ⟨B + i.val, by omega⟩
      ((zPreimage L w).val < 2 ^ B ↔
        (z3Output B u : ZMod (2 ^ (L - B))) = zPreimage (L - B) v) ∧
      ((zPreimage L w).val < 2 ^ B → 3 ^ finOnes B u < 2 ^ (L - B) →
        z3Output B u = (zPreimage (L - B) v).val)) ∧
    (∀ L v : ℕ, 2 ≤ L → v ≤ L - 2 → ∀ s : ZMod (2 ^ (L - v)), Odd s.val →
      let t := L - v
      ballotFourierSum 0 0 L (((s.val * 2 ^ v : ℕ) : ZMod (2 ^ L))) =
        ∑ p ∈ ballotFinset 0 0 (t - 1),
          ((ballotCompletion L t (finOnes (t - 1) p + 1) -
            ballotCompletion L t (finOnes (t - 1) p) : ℕ) : ℂ) *
            (if Odd (z3Output (t - 1) p) then (1 : ℂ) else -1) *
            addCharB t (s * ((zPreimage (t - 1) p).val : ZMod (2 ^ t)))) ∧
    (∀ L : ℕ, 2 ≤ L →
      (∀ v : ℕ, v ≤ L - 2 →
        let t := L - v
        dyadicShellL2 L v =
          ((2 : ℝ) ^ (t - 1) / (ballotCount 0 0 L : ℝ) ^ 2) *
            ∑ p ∈ ballotFinset 0 0 (t - 1),
              ((ballotCompletion L t (finOnes (t - 1) p + 1) -
                ballotCompletion L t (finOnes (t - 1) p) : ℕ) : ℝ) ^ 2) ∧
      (dyadicShellL2 L (L - 1) = 1) ∧
      (∑ v ∈ Finset.range L, dyadicShellL2 L v = (2 : ℝ) ^ L / (ballotCount 0 0 L : ℝ) - 1)) ∧
    (∀ u₀ u₁ q₀ q₁ : ℕ, Odd q₁ → 2 ^ (1 + u₁) * q₁ = 3 ^ u₀ * q₀ + 1 →
      1 ≤ u₀ → 1 ≤ u₁ → ¬ (4 ∣ (3 ^ u₁ * q₁ - 1)) →
      (Odd u₁ → q₁ % 12 = 1) ∧ (Even u₁ → q₁ % 12 = 11) ∧ ¬ (3 ∣ q₁)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      (((no00BallotFinset L).filter (fun w => finOnes L w ≤ ballotMinM L + L / 100)).card : ℝ) /
        ((no00BallotFinset L).card : ℝ) ≤ C * (39 / 40 : ℝ) ^ L) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L → ∀ r : ZMod (2 ^ L),
      ‖(∑ w ∈ no00BoundaryFinset L, addCharB L (r * zPreimage L w)) /
        ((no00BallotFinset L).card : ℂ)‖ ≤ C * (39 / 40 : ℝ) ^ L) :=
  ⟨fun _ hL _ hw => prefix_subtree_partition_and_affine_law hL hw,
   fun _ _ _ hKL hWK => prefix_excision_preserves_pos_window_and_kills_allOnes hKL hWK,
   fun _ hL f => arbitrary_signed_real_parseval_equipartition hL f,
   fun _ hL hf lam => treeLaplace_free_depth_factorisation hL hf lam,
   fun _ hL hp lam => treeLaplace_pruned_depth_recursion hL hp lam,
   fun _ _ hW _ hlam => treeLaplace_window_lower_bound_and_foil1a_asymmetry hW hlam,
   fun _ _ hB hBL _ hw => bilinear_tree_split_exact_congruence_and_unwrap hB hBL hw,
   fun _ _ hL hv _ hs => all_shell_malliavin_parity_wave_identity hL hv hs,
   fun _ hL => exact_dyadic_shell_parseval_and_partition hL,
   fun _ _ _ _ hq hst hu0 hu1 hr1 => double_r1_syracuse_mod12_lock hq hst hu0 hu1 hr1,
   no00_linear_boundary_band_exponential_vanishing,
   no00_boundary_slice_fourier_uniform_exponential_vanishing⟩

end

end CollatzAnalytic.UnconditionalTreeExcisionLaplaceMalliavinAndSubshiftCore

/- APAF Bioinformatics | UnconditionalTreeExcisionLaplaceMalliavinAndSubshiftCore.lean | Approved | 2026-12-20 -/
