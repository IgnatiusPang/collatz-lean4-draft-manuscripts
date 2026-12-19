/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
import CollatzAnalytic.BlockPrefixRigidityAndCosetAMGMBase

/-!
# Transfer Operator, Prefix-Rigid Coset AM-GM, & Spike/L4 Barrier Core (`#592`)

Principal Declaration `#592` (`transfer_operator_coset_amgm_and_spike_barrier_core`):
1. **Twin-Lift `L^4` Parallelogram Identity & `1 + (2*p - 1)^4 > 1` Barrier (`DE-0217`):**
   Proves the exact complex `L^4` expansion
   `‖A + C‖^4 + ‖A - C‖^4 = 2*‖A‖^4 + 2*‖C‖^4 + 8*‖A‖^2*‖C‖^2 + 4*(A^2 * (starRingEnd ℂ C)^2).re`,
   its sharp upper bound `2*‖A‖^4 + 2*‖C‖^4 + 12*‖A‖^2*‖C‖^2`, and the exact identity
   `2*(1 - p)^4 + 2*p^4 + 12*p^2*(1 - p)^2 = 1 + (2*p - 1)^4 > 1` (`p ≠ 1/2`).
2. **`r = 3^m` Archimedean Unwrapping Congruence (`DE-0217`):**
   Proves `3^m * z_B(w) = -(3^(m - ones(w)) * C_B(w))` in `ZMod (2^B)` for all `ones(w) ≤ m`.
3. **Bundled `#592` Core:** Combines Module 1 (`muTwoAdic_succ`, `hammingSliceMu_succ`,
   `muTwoAdic_mul_two_pow`, `muTwoAdic_twin_parallelogram`, `hammingSliceMu_twin_parallelogram`,
   `muTwoAdic_all_shell_l2_eq`, `muTwoAdic_odd_shell_l2_eq`, `complex_convex_l2_deficit`,
   `muTwoAdic_minkowski_window_le`), Module 2 (`wordC_mod_two_pow_prefix_rigidity`,
   `wordC_mod_two_pow_pred_injective_of_onesTotal_eq`, `blockCosetMeanSq_le`,
   `blockCosetMeanSq_eq_inv_card_of_le_one`, `block_coset_orthogonality_sum`,
   `coset_geom_mean_le_of_mean_sq_le`), and Module 3's `L^4` / unwrapping barriers.
-/

namespace CollatzAnalytic.TransferOperatorCosetAMGMAndSpikeBarrierCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BlockPrefixRigidityAndCosetAMGMBase

/-! ## 1. Twin-Lift Complex L4 Parallelogram & 1 + (2*p - 1)^4 > 1 Barrier (DE-0217) -/

/-- **Exact Complex Twin-Lift `L^4` Parallelogram Identity (`DE-0217`):**
`‖A + C‖^4 + ‖A - C‖^4 = 2*‖A‖^4 + 2*‖C‖^4 + 8*‖A‖^2*‖C‖^2 + 4*(A^2 * (starRingEnd ℂ C)^2).re`. -/
theorem complex_twin_l4_parallelogram_eq (A C : ℂ) :
    ‖A + C‖ ^ 4 + ‖A - C‖ ^ 4 =
      2 * ‖A‖ ^ 4 + 2 * ‖C‖ ^ 4 + 8 * ‖A‖ ^ 2 * ‖C‖ ^ 2 +
        4 * (A ^ 2 * (starRingEnd ℂ C) ^ 2).re := by
  have hn4 : ∀ w : ℂ, ‖w‖ ^ 4 = (w.re ^ 2 + w.im ^ 2) ^ 2 := fun w => by
    have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    calc ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
      _ = (w.re ^ 2 + w.im ^ 2) ^ 2 := by rw [h2]
  have hn2 : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hn4 (A + C), hn4 (A - C), hn4 A, hn4 C, hn2 A, hn2 C]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, sq, Complex.conj_re, Complex.conj_im]
  ring

/-- Sharp non-oscillatory `L^4` upper bound `‖A + C‖^4 + ‖A - C‖^4 ≤ 2*‖A‖^4 + 2*‖C‖^4 + 12*‖A‖^2*‖C‖^2`. -/
theorem complex_twin_l4_parallelogram_le (A C : ℂ) :
    ‖A + C‖ ^ 4 + ‖A - C‖ ^ 4 ≤
      2 * ‖A‖ ^ 4 + 2 * ‖C‖ ^ 4 + 12 * ‖A‖ ^ 2 * ‖C‖ ^ 2 := by
  rw [complex_twin_l4_parallelogram_eq]
  have hre : (A ^ 2 * (starRingEnd ℂ C) ^ 2).re ≤ ‖A‖ ^ 2 * ‖C‖ ^ 2 := by
    calc (A ^ 2 * (starRingEnd ℂ C) ^ 2).re
        ≤ ‖A ^ 2 * (starRingEnd ℂ C) ^ 2‖ := Complex.re_le_norm _
      _ = ‖A‖ ^ 2 * ‖C‖ ^ 2 := by
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj]
  linarith

/-- **Global Odd-Shell `L^4` Expansion Coefficient (`DE-0217`):**
`2*(1 - p)^4 + 2*p^4 + 12*p^2*(1 - p)^2 = 1 + (2*p - 1)^4`, strictly `> 1` for all `p ≠ 1/2`. -/
theorem l4_global_odd_shell_coeff_eq_one_add_pow4 (p : ℝ) :
    2 * (1 - p) ^ 4 + 2 * p ^ 4 + 12 * p ^ 2 * (1 - p) ^ 2 = 1 + (2 * p - 1) ^ 4 ∧
      (p ≠ 1 / 2 → 1 < 2 * (1 - p) ^ 4 + 2 * p ^ 4 + 12 * p ^ 2 * (1 - p) ^ 2) := by
  have hid : 2 * (1 - p) ^ 4 + 2 * p ^ 4 + 12 * p ^ 2 * (1 - p) ^ 2 = 1 + (2 * p - 1) ^ 4 := by
    ring
  refine ⟨hid, fun hp => ?_⟩
  rw [hid]
  have hnz : 2 * p - 1 ≠ 0 := by
    intro h0
    apply hp
    linarith
  have hpos : 0 < (2 * p - 1) ^ 4 := by
    have h2 : 0 < (2 * p - 1) ^ 2 := sq_pos_of_ne_zero hnz
    calc (2 * p - 1) ^ 4 = ((2 * p - 1) ^ 2) ^ 2 := by ring
      _ > 0 := sq_pos_of_ne_zero h2.ne'
  linarith

/-! ## 2. `r = 3^m` Archimedean Unwrapping Congruence (DE-0217) -/

/-- **Exact `r = 3^m` Archimedean Unwrapping Identity (`DE-0217`):**
Whenever `finOnes B w ≤ m`, multiplying `zPreimage B w` by `3^m` completely cancels the 3-adic
denominator: `(3^m : ZMod (2^B)) * zPreimage B w = -(3^(m - finOnes B w) * finWordC B w)`. -/
theorem three_pow_archimedean_unwrapping_phase_eq (B m : ℕ) (w : Fin B → Bool)
    (hle : finOnes B w ≤ m) :
    ((3 ^ m : ℕ) : ZMod (2 ^ B)) * zPreimage B w =
      -((3 ^ (m - finOnes B w) * finWordC B w : ℕ) : ZMod (2 ^ B)) := by
  have hm : m = (m - finOnes B w) + finOnes B w := (Nat.sub_add_cancel hle).symm
  calc ((3 ^ m : ℕ) : ZMod (2 ^ B)) * zPreimage B w
      = ((3 ^ (m - finOnes B w) : ℕ) : ZMod (2 ^ B)) *
          ((3 : ZMod (2 ^ B)) ^ finOnes B w * zPreimage B w) := by
          conv_lhs => rw [hm, pow_add]
          push_cast
          ring
    _ = ((3 ^ (m - finOnes B w) : ℕ) : ZMod (2 ^ B)) *
          (-((finWordC B w : ℕ) : ZMod (2 ^ B))) := by
          rw [three_pow_mul_zPreimage]
    _ = -((3 ^ (m - finOnes B w) * finWordC B w : ℕ) : ZMod (2 ^ B)) := by
          push_cast
          ring

/-! ## 3. Bundled Principal Declaration `#592` -/

/-- **Principal Declaration `#592` (`transfer_operator_coset_amgm_and_spike_barrier_core`):**
Bundles:
1. Exact 1-step 2-adic Fourier transfer (`muTwoAdic_succ`) & Hamming-slice transfer (`hammingSliceMu_succ`),
2. Universal `2^v` scale collapse (`muTwoAdic_mul_two_pow`) & twin parallelogram (`muTwoAdic_twin_parallelogram`, `hammingSliceMu_twin_parallelogram`),
3. Closed-form full-shell `L^2` (`muTwoAdic_all_shell_l2_eq`) & odd-shell `L^2` (`muTwoAdic_odd_shell_l2_eq`),
4. Exact complex convexity deficit (`complex_convex_l2_deficit`) & Minkowski `ℓ^2` window bound (`muTwoAdic_minkowski_window_le`),
5. Universal `wordC mod 2^(L - v)` prefix rigidity (`wordC_mod_two_pow_prefix_rigidity`) & zero-loss `v = 1` fixed-popcount injectivity (`wordC_mod_two_pow_pred_injective_of_onesTotal_eq`),
6. Exact `2^(L - v)`-coset mean-square bound (`blockCosetMeanSq_le`), `v ≤ 1` exact inverse-cardinality law (`blockCosetMeanSq_eq_inv_card_of_le_one`), coset orthogonality (`block_coset_orthogonality_sum`), & AM-GM coset contraction (`coset_geom_mean_le_of_mean_sq_le`),
7. Global odd-shell `L^4` `1 + (2*p - 1)^4 > 1` barrier & `r = 3^m` Archimedean unwrapping (`DE-0217`). -/
theorem transfer_operator_coset_amgm_and_spike_barrier_core :
    (∀ (p : ℝ) (B : ℕ) (r : ZMod (2 ^ (B + 1))),
      muTwoAdic p (B + 1) r =
        ((1 - p : ℝ) : ℂ) *
            muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) +
          ((p : ℝ) : ℂ) * addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
            muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
              ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))) ∧
    (∀ (B m : ℕ) (r : ZMod (2 ^ (B + 1))),
      hammingSliceMu (B + 1) m r =
        hammingSliceMu B m (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) +
          (if m = 0 then 0 else
            addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
              hammingSliceMu B (m - 1) (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
                ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)))) ∧
    (∀ (p : ℝ) (B v u : ℕ),
      muTwoAdic p (B + v) ((2 ^ v * u : ℕ) : ZMod (2 ^ (B + v))) =
        muTwoAdic p B (u : ZMod (2 ^ B))) ∧
    (∀ (p : ℝ) (B : ℕ),
      (1 / (2 ^ B : ℝ)) * (∑ r ∈ Finset.range (2 ^ B), ‖muTwoAdic p B (r : ZMod (2 ^ B))‖ ^ 2) =
        (p ^ 2 + (1 - p) ^ 2) ^ B) ∧
    (∀ (p : ℝ) (B : ℕ), 1 ≤ B →
      (1 / (2 ^ (B - 1) : ℝ)) *
          (∑ u ∈ Finset.range (2 ^ (B - 1)), ‖muTwoAdic p B ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 2) =
        (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1)) ∧
    (∀ (p : ℝ) (z₀ z₁ : ℂ),
      ‖((1 - p : ℝ) : ℂ) * z₀ + ((p : ℝ) : ℂ) * z₁‖ ^ 2 =
        (1 - p) * ‖z₀‖ ^ 2 + p * ‖z₁‖ ^ 2 - p * (1 - p) * ‖z₀ - z₁‖ ^ 2) ∧
    (∀ (L v : ℕ), v ≤ L → ∀ (w₁ w₂ : ℕ → Bool),
      onesTotal L w₁ = onesTotal L w₂ →
      (wordC L w₁ % 2 ^ (L - v) = wordC L w₂ % 2 ^ (L - v) ↔ ∀ i < L - v, w₁ i = w₂ i)) ∧
    (∀ (L : ℕ), 1 ≤ L → ∀ (w₁ w₂ : ℕ → Bool),
      onesTotal L w₁ = onesTotal L w₂ →
      wordC L w₁ % 2 ^ (L - 1) = wordC L w₂ % 2 ^ (L - 1) →
      ∀ i < L, w₁ i = w₂ i) ∧
    (∀ (L v d : ℕ), v ≤ L → d ≤ L →
      blockCosetMeanSq L v d ≤ ((Nat.choose v (v / 2) : ℕ) : ℝ) / ((Nat.choose L d : ℕ) : ℝ)) ∧
    (∀ (L v d : ℕ), v ≤ 1 → v ≤ L → d ≤ L →
      blockCosetMeanSq L v d = 1 / ((Nat.choose L d : ℕ) : ℝ)) ∧
    (∀ (A C : ℂ),
      ‖A + C‖ ^ 4 + ‖A - C‖ ^ 4 ≤ 2 * ‖A‖ ^ 4 + 2 * ‖C‖ ^ 4 + 12 * ‖A‖ ^ 2 * ‖C‖ ^ 2) ∧
    (∀ (p : ℝ),
      2 * (1 - p) ^ 4 + 2 * p ^ 4 + 12 * p ^ 2 * (1 - p) ^ 2 = 1 + (2 * p - 1) ^ 4 ∧
        (p ≠ 1 / 2 → 1 < 2 * (1 - p) ^ 4 + 2 * p ^ 4 + 12 * p ^ 2 * (1 - p) ^ 2)) ∧
    (∀ (B m : ℕ) (w : Fin B → Bool), finOnes B w ≤ m →
      ((3 ^ m : ℕ) : ZMod (2 ^ B)) * zPreimage B w =
        -((3 ^ (m - finOnes B w) * finWordC B w : ℕ) : ZMod (2 ^ B))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p B r; exact muTwoAdic_succ p B r
  · intro B m r; exact hammingSliceMu_succ B m r
  · intro p B v u; exact muTwoAdic_mul_two_pow p B v u
  · intro p B; exact muTwoAdic_all_shell_l2_eq p B
  · intro p B hB; exact muTwoAdic_odd_shell_l2_eq p hB
  · intro p z₀ z₁; exact complex_convex_l2_deficit p z₀ z₁
  · intro L v hv w₁ w₂ hones; exact wordC_mod_two_pow_prefix_rigidity L v hv w₁ w₂ hones
  · intro L hL w₁ w₂ hones hmod; exact wordC_mod_two_pow_pred_injective_of_onesTotal_eq hL w₁ w₂ hones hmod
  · intro L v d hv hd; exact blockCosetMeanSq_le L v d hv hd
  · intro L v d hv1 hvL hd; exact blockCosetMeanSq_eq_inv_card_of_le_one L v d hv1 hvL hd
  · intro A C; exact complex_twin_l4_parallelogram_le A C
  · intro p; exact l4_global_odd_shell_coeff_eq_one_add_pow4 p
  · intro B m w hle; exact three_pow_archimedean_unwrapping_phase_eq B m w hle

end

end CollatzAnalytic.TransferOperatorCosetAMGMAndSpikeBarrierCore

/- APAF Bioinformatics | TransferOperatorCosetAMGMAndSpikeBarrierCore.lean | Approved | 2026-12-19 -/
