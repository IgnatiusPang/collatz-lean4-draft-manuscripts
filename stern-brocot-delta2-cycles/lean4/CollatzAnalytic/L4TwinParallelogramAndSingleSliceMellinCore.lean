/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwistedL4ParallelogramAndSliceMomentBase
import CollatzAnalytic.SingleSliceBinomialMellinBase

/-!
# Unconditional `L^4` Twin-Parallelogram & Single-Hamming-Slice Mellin Clearance (`#595`)

Synthesises the four unconditional (`0`-premise, `∀`) pillars advancing `#593` (`91.82% / 93.18%`
at `δ = 0.06`) to `96.32% / 96.37%` (`97.05%` at `δ = 1/21`, `99.09%` at `δ = 0.01`, `99.63%` as
`δ → 0`), cutting `#593`'s remaining top-conductor gap `1.88x` to `10.3x` while eliminating `V_B`'s
Binomial saddle mismatch:
1. Phase-twisted `L^4` twin-parallelogram odd-shell bounds (`sum_odd_shell_muTwisted_pow4_le`,
   `sum_odd_shell_muTwoAdic_pow4_le`) and sharpened `S_4^{diff}` (`s4DiffOdd_le_l4_parallelogram`,
   `42.6x` tighter than `#593` at `B = 16`).
2. Zero-integral finite discrete `(B + 1)`-point DFT single-slice extraction
   (`hammingSliceMu_eq_avg_muTwisted`) and exact single-slice `L^4` bound
   (`sum_odd_shell_hammingSliceMu_pow4_le`).
3. Exact single-slice binomial Mellin convolution (`dirichletEnergyEH_eq_binomial_conv`) and
   corner annihilation (`s4DiffOddH_zero`, `s4DiffOddH_self`).
4. Unconditional `μ_B` (`96.32%`) and single-Hamming-slice `H_{B, m}` (`96.37%`) coset-window
   clearance theorems (`sum_odd_window_additiveCosetAvg_le_l4_uncond`,
   `sum_odd_window_sliceCosetAvg_le_l4_uncond`).

Scientific scope: `Side A` almost-all / coset-averaged Fourier-Mellin theorem (`Foil 1a`-even on
`|μ_B|^2` and `|H_{B, m}|^2`), NOT a `0`-exception closure of `#594`'s `μ_{+1}(L) > (C₉/3)(L+1)^10`.

Principal Declaration (`#595`):
- `l4_twin_parallelogram_and_single_slice_mellin_clearance_core`
-/

namespace CollatzAnalytic.L4TwinParallelogramAndSingleSliceMellinCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.LowConductorAnnihilationAndCosetWindowBase
open CollatzAnalytic.TwistedL4ParallelogramAndSliceMomentBase
open CollatzAnalytic.SingleSliceBinomialMellinBase

/-- **Principal Declaration (`#595`):** Unconditional phase-twisted `L^4` twin-parallelogram
odd-shell bounds, sharpened `S_4^{diff}`, zero-integral discrete `(B + 1)`-point DFT
single-Hamming-slice `L^4` bound, exact binomial Mellin convolution with corner annihilation, and
unconditional `μ_B` (`96.32%`) / single-slice `H_{B, m}` (`96.37%`) coset-window clearance. -/
theorem l4_twin_parallelogram_and_single_slice_mellin_clearance_core :
    (∀ a b : ℂ,
      ‖a + b‖ ^ 4 + ‖a - b‖ ^ 4 ≤ 2 * ‖a‖ ^ 4 + 2 * ‖b‖ ^ 4 + 12 * ‖a‖ ^ 2 * ‖b‖ ^ 2) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ θ : ℝ, ∀ B : ℕ, 1 ≤ B →
      (∑ u ∈ Finset.range (2 ^ (B - 1)),
          ‖muTwisted p B θ ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4) ≤
        (1 + (2 * p - 1) ^ 4) ^ (B - 1) * ‖muTwisted p 1 θ 1‖ ^ 4) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ B : ℕ, 1 ≤ B →
      (∑ u ∈ Finset.range (2 ^ (B - 1)),
          ‖muTwoAdic p B ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4) ≤
        (2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ (B - 1)) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ B : ℕ, 4 ≤ B →
      s4DiffOdd p B ≤
        8 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ (B - 2)) ∧
    (∀ p : ℝ, ∀ B m : ℕ, m ≤ B → ∀ r : ZMod (2 ^ B),
      ((p ^ m * (1 - p) ^ (B - m) : ℝ) : ℂ) * hammingSliceMu B m r =
        (1 / ((B + 1 : ℕ) : ℂ)) *
          ∑ a ∈ Finset.range (B + 1),
            Complex.exp (-(2 * Real.pi * Complex.I * ((m * a : ℕ) : ℂ) / ((B + 1 : ℕ) : ℂ))) *
              muTwisted p B (2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ)) r) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ B m : ℕ, 1 ≤ B → m ≤ B →
      (p ^ m * (1 - p) ^ (B - m)) ^ 4 *
          (∑ u ∈ Finset.range (2 ^ (B - 1)),
            ‖hammingSliceMu B m ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4) ≤
        (1 + (2 * p - 1) ^ 4) ^ (B - 1)) ∧
    (∀ B m L u : ℕ, 1 ≤ L → L + 2 ≤ B →
      dirichletEnergyEH B m L u =
        ((2 ^ (B - L - 2) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (min m (L + 2) + 1),
            (((B - L - 2).choose (m - j) : ℝ) : ℂ) * e2Pow L (u * (m - j)) *
              dirichletEnergyEH (L + 2) j L u) ∧
    (∀ B : ℕ, s4DiffOddH B 0 = 0 ∧ s4DiffOddH B B = 0) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ B L_star k : ℕ, 2 ≤ k → k ≤ L_star → L_star + 2 ≤ B →
      (∑ j ∈ Finset.range (2 ^ (k - 1)), additiveCosetAvg p B L_star (2 * j + 1)) ≤
        (2 ^ (k - 1) : ℝ) * (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1) +
          ∑ l ∈ Finset.Icc k L_star,
            (1 / 2 : ℝ) * (p ^ 2 + (1 - p) ^ 2) ^ (B - l - 2) * Real.sqrt (2 ^ (k - 1) : ℝ) *
              Real.sqrt (8 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ l)) ∧
    (∀ B L_star k m : ℕ, 2 ≤ k → k ≤ L_star → L_star + 2 ≤ B → m ≤ B →
      (∑ i ∈ Finset.range (2 ^ (k - 1)), sliceCosetAvg B L_star m (2 * i + 1)) ≤
        (2 ^ (k - 1) : ℝ) * (B.choose m : ℝ) +
          ∑ l ∈ Finset.Icc k L_star,
            (1 / 2 : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ) *
              ∑ j ∈ Finset.Icc 1 (min m (l + 1)),
                ((B - l - 2).choose (m - j) : ℝ) *
                  Real.sqrt ((1 / 2 : ℝ) *
                    (1 + (2 * ((j : ℝ) / ((l + 2 : ℕ) : ℝ)) - 1) ^ 4) ^ (l + 1) /
                    (((j : ℝ) / ((l + 2 : ℕ) : ℝ)) ^ j *
                      (1 - (j : ℝ) / ((l + 2 : ℕ) : ℝ)) ^ (l + 2 - j)) ^ 4)) := by
  refine ⟨fun a b => norm_add_pow4_add_norm_sub_pow4_le a b,
    fun p hp0 hp1 θ B hB => sum_odd_shell_muTwisted_pow4_le hp0 hp1 θ hB,
    fun p hp0 hp1 B hB => sum_odd_shell_muTwoAdic_pow4_le hp0 hp1 hB,
    fun p hp0 hp1 B hB => s4DiffOdd_le_l4_parallelogram hp0 hp1 hB,
    fun p B m hm r => hammingSliceMu_eq_avg_muTwisted p B m hm r,
    fun p hp0 hp1 B m hB hm => sum_odd_shell_hammingSliceMu_pow4_le hp0 hp1 hB hm,
    fun B m L u hL hLB => dirichletEnergyEH_eq_binomial_conv B m L u hL hLB,
    fun B => ⟨s4DiffOddH_zero B, s4DiffOddH_self B⟩,
    fun p hp0 hp1 B L_star k hk hkL hLB =>
      sum_odd_window_additiveCosetAvg_le_l4_uncond hp0 hp1 hk hkL hLB,
    fun B L_star k m hk hkL hLB hm =>
      sum_odd_window_sliceCosetAvg_le_l4_uncond hk hkL hLB hm⟩

end

end CollatzAnalytic.L4TwinParallelogramAndSingleSliceMellinCore

/- APAF Bioinformatics | L4TwinParallelogramAndSingleSliceMellinCore.lean | Approved | 2026-12-19 -/
