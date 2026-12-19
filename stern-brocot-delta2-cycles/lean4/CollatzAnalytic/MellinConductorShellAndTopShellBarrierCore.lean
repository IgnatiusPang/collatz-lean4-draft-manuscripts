/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
import CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase
import CollatzAnalytic.HammingSliceOddShellAndVConservationBase
import CollatzAnalytic.DiscreteLogAndShortCharSumBase
import CollatzAnalytic.LowConductorAnnihilationAndCosetWindowBase

/-!
# Multiplicative Conductor-Shell Clearance & Top-Shell Mellin-CS Spike Barrier (`#593`, `DE-0218`)

Synthesises the four universal (`0`-premise, `∀`) pillars built on `#592`:
1. Exact LTE additive-multiplicative coset equivalence (`mult_coset_eq_add_coset_zmod`),
   zero-cross-term `Q_{B, L}` Markov recurrence (`cosetEnergyQ_succ`), Hamming-slice
   odd-shell exact average `2^(B - 1) * choose B m` (`hammingSliceMu_odd_shell_l2_sum_eq`),
   and `V_B` twin conservation / Binomial saddle cap (`weightedHammingV_twin_conservation`,
   `weightedHammingV_odd_shell_avg_eq_one`, `weighted_choose_sq_le_sqrt_sum_pow`).
2. Exact Dirichlet-character eigenvalue diagonalisation (`dirichletEnergyE_eq_lambda_pow_mul`)
   and odd-conductor cross-correlation source (`dirichletEnergyE_odd_source`).
3. Low-conductor short character annihilation (`shortCharSum_eq_zero_of_le_pred`), constant shell
   `L^2` energy (`shortCharSum_odd_shell_l2_eq`), and unconditional exponential clearance of
   `91.82%` / `93.18%` of bits (`sum_odd_window_additiveCosetAvg_le_uncond`,
   `sum_odd_window_weightedCosetAvgV_le_uncond`).
4. Sharp Top-Shell Mellin-CS & Dyadic-Clone / Hamming Partial-Unwrapping Spike Barrier (`DE-0218`):
   - `top_shell_mellin_cs_eq`: exact closed form `(1 / 2) * √(2^(k-1)) * √(S_4^{diff}(B))`
   - `dyadic_clone_three_pow_cong`: `(3 : ZMod (2^n))^(m₀ + t * 2^(n - 2)) = 3^m₀`
   - `hamming_partial_unwrapping_cong`: partial unwrapping congruence at `r = 3^(m - d)`.

Principal Declaration (`#593`):
- `mellin_conductor_shell_and_top_shell_barrier_core`
-/

namespace CollatzAnalytic.MellinConductorShellAndTopShellBarrierCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase
open CollatzAnalytic.HammingSliceOddShellAndVConservationBase
open CollatzAnalytic.DiscreteLogAndShortCharSumBase
open CollatzAnalytic.LowConductorAnnihilationAndCosetWindowBase

private lemma sum_odd_shell_dirichletEnergyE_sq_top (p : ℝ) {B : ℕ} (hB : 4 ≤ B) :
    (∑ j ∈ Finset.range (2 ^ (B - 3)),
        ‖dirichletEnergyE p B (B - 2) (2 * j + 1)‖ ^ 2) =
      (2 ^ (B - 3) : ℝ) * s4DiffOdd p B := by
  obtain ⟨L, rfl⟩ : ∃ L, B = L + 2 := ⟨B - 2, by omega⟩
  rw [show L + 2 - 2 = L by omega, show L + 2 - 3 = L - 1 by omega]
  exact sum_odd_shell_dirichletEnergyE_sq_eq p L (by omega)

/-- **Exact Top-Shell `L = B - 2` Mellin Cauchy-Schwarz Identity (`DE-0218`):**
For every `p`, `B ≥ 4`, and `2 ≤ k ≤ B - 2`,
`(1 / 2^(B - 2)) * √(∑_{u odd} |E_B(u / 2^(B-2))|^2 * ∑_{u odd} |C_k(u / 2^(B-2))|^2) = (1 / 2) * √(2^(k-1)) * √(S_4^{diff}(B))`. -/
theorem top_shell_mellin_cs_eq (p : ℝ) {B k : ℕ} (hB : 4 ≤ B) (hk : 2 ≤ k) (hkB : k ≤ B - 2) :
    (1 / (2 ^ (B - 2) : ℝ)) *
        Real.sqrt
          ((∑ j ∈ Finset.range (2 ^ (B - 3)), ‖dirichletEnergyE p B (B - 2) (2 * j + 1)‖ ^ 2) *
            (∑ j ∈ Finset.range (2 ^ (B - 3)), ‖shortCharSum k (B - 2) (2 * j + 1)‖ ^ 2)) =
      (1 / 2 : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ) * Real.sqrt (s4DiffOdd p B) := by
  have hE := sum_odd_shell_dirichletEnergyE_sq_top p hB
  have hC := shortCharSum_odd_shell_l2_eq hk hkB
  rw [show B - 2 - 1 = B - 3 by omega] at hC
  rw [hE, hC]
  have hprod : ((2 ^ (B - 3) : ℝ) * s4DiffOdd p B) * ((2 ^ (B - 3) : ℝ) * (2 ^ (k - 1) : ℝ)) =
      (2 ^ (B - 3) : ℝ) ^ 2 * ((2 ^ (k - 1) : ℝ) * s4DiffOdd p B) := by ring
  have hs4_nn : 0 ≤ s4DiffOdd p B :=
    Finset.sum_nonneg fun m _ => sq_nonneg _
  rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity)]
  have h2eq : (2 ^ (B - 2) : ℝ) = 2 * (2 ^ (B - 3) : ℝ) := by
    have hnat : 2 ^ (B - 2) = 2 * 2 ^ (B - 3) := by
      have : B - 2 = (B - 3) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    exact_mod_cast hnat
  have hnz : (2 ^ (B - 3) : ℝ) ≠ 0 := by positivity
  rw [h2eq]; field_simp [hnz]

/-- **Dyadic-Clone Periodicity Congruence (`DE-0218`):**
At every scale `n ≥ 3`, `3^(m₀ + t * 2^(n - 2)) ≡ 3^m₀ [MOD 2^n]`, lifting the single `r = 3^m`
archimedean unwrapping spike across dyadic clones and blocking `S_4^{diff}(B)` from cancelling it. -/
theorem dyadic_clone_three_pow_cong {n : ℕ} (hn : 3 ≤ n) (m₀ t : ℕ) :
    (3 : ZMod (2 ^ n)) ^ (m₀ + t * 2 ^ (n - 2)) = (3 : ZMod (2 ^ n)) ^ m₀ := by
  have hord := three_pow_two_pow_eq_one_zmod n hn
  rw [pow_add, mul_comm t (2 ^ (n - 2)), pow_mul, hord, one_pow, mul_one]

/-- **Hamming-Slice Partial-Unwrapping Congruence (`DE-0218`):**
At depth `d ≤ m`, `(3^d) * (3^(m - d) * zPreimage B w) = -(finWordC B w : ZMod (2^B))`
whenever `finOnes B w = m`, sustaining a macro-scale `r = 3^(m - d)` spike inside fixed popcount. -/
theorem hamming_partial_unwrapping_cong (B m d : ℕ) (hd : d ≤ m) (w : Fin B → Bool)
    (hw : finOnes B w = m) :
    (3 : ZMod (2 ^ B)) ^ d * (((3 : ZMod (2 ^ B)) ^ (m - d)) * zPreimage B w) =
      -((finWordC B w : ℕ) : ZMod (2 ^ B)) := by
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hd, ← hw]
  exact three_pow_mul_zPreimage B w

/-- **Principal Declaration (`#593`):** Multiplicative Dirichlet-character / Mellin
conductor-shell diagonalisation, LTE coset equivalence and `Q_{B,L}` / `V_B` conservation,
low-conductor `C_k(χ) = 0` annihilation with unconditional `91.82%` / `93.18%` bit-clearance bounds,
and the sharp top-shell Mellin-CS & dyadic-clone / partial-unwrapping spike barrier (`DE-0218`). -/
theorem mellin_conductor_shell_and_top_shell_barrier_core :
    (∀ B L r : ℕ, 1 ≤ L → L + 2 ≤ B → Odd r → ∀ f : ZMod (2 ^ B) → ℝ,
      (∑ t ∈ Finset.range (2 ^ (B - L - 2)),
          f ((r : ZMod (2 ^ B)) * (3 : ZMod (2 ^ B)) ^ (t * 2 ^ L))) =
        ∑ j ∈ Finset.range (2 ^ (B - L - 2)),
          f ((r : ZMod (2 ^ B)) + (j : ZMod (2 ^ B)) * ((2 ^ (L + 2) : ℕ) : ZMod (2 ^ B)))) ∧
    (∀ p : ℝ, ∀ B L a : ℕ, 3 ≤ B → 1 ≤ L → L + 2 ≤ B →
      cosetEnergyQ p (B + 1) L a =
        2 * (1 - p) ^ 2 * cosetEnergyQ p B L a +
          2 * p ^ 2 * cosetEnergyQ p B L ((a + 2 ^ L - 1) % 2 ^ L)) ∧
    (∀ B m : ℕ, 1 ≤ B →
      (∑ u ∈ Finset.range (2 ^ (B - 1)),
          ‖hammingSliceMu B m ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 2) =
        (2 ^ (B - 1) : ℝ) * (B.choose m : ℝ)) ∧
    (∀ p : ℝ, ∀ B : ℕ, ∀ r : ZMod (2 ^ (B + 1)),
      weightedHammingV p (B + 1) r +
          weightedHammingV p (B + 1) (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))) =
        2 * (1 - p) *
            weightedHammingV p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) +
          2 * p *
            weightedHammingV p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
              ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))) ∧
    (∀ p : ℝ, ∀ B : ℕ, 1 ≤ B →
      (1 / (2 ^ (B - 1) : ℝ)) *
          (∑ u ∈ Finset.range (2 ^ (B - 1)),
            weightedHammingV p B ((2 * u + 1 : ℕ) : ZMod (2 ^ B))) = 1) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * ((n.choose j : ℝ) ^ 2)) ≤
        (Real.sqrt p + Real.sqrt (1 - p)) ^ (2 * n)) ∧
    (∀ p : ℝ, ∀ B L u : ℕ, 1 ≤ L → L + 2 ≤ B →
      dirichletEnergyE p B L u = mellinLambda p L u ^ (B - L - 2) * dirichletEnergyE p (L + 2) L u) ∧
    (∀ p : ℝ, ∀ L u : ℕ, 2 ≤ L → Odd u →
      dirichletEnergyE p (L + 2) L u =
        ∑ m ∈ Finset.range (2 ^ (L - 1)), (crossSourceTerm p L m : ℂ) * e2Pow L (u * m)) ∧
    (∀ k L u : ℕ, 2 ≤ k → 1 ≤ L → L ≤ k - 1 → Odd u → shortCharSum k L u = 0) ∧
    (∀ k L : ℕ, 2 ≤ k → k ≤ L →
      (∑ j ∈ Finset.range (2 ^ (L - 1)), ‖shortCharSum k L (2 * j + 1)‖ ^ 2) =
        (2 ^ (L - 1) : ℝ) * (2 ^ (k - 1) : ℝ)) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ B L_star k : ℕ, 2 ≤ k → k ≤ L_star → L_star + 2 ≤ B →
      (∑ j ∈ Finset.range (2 ^ (k - 1)), additiveCosetAvg p B L_star (2 * j + 1)) ≤
        (2 ^ (k - 1) : ℝ) * (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1) +
          ∑ l ∈ Finset.Icc k L_star,
            (1 / 2 : ℝ) * (p ^ 2 + (1 - p) ^ 2) ^ (B - l - 2) * Real.sqrt (2 ^ (k - 1) : ℝ) *
              Real.sqrt ((1 / 2 : ℝ) * (2 * p - 1) ^ 2 * (2 * (p ^ 2 + (1 - p) ^ 2)) ^ (l + 1))) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ B L_star k : ℕ, 2 ≤ k → k ≤ L_star → L_star + 2 ≤ B →
      (∑ j ∈ Finset.range (2 ^ (k - 1)), weightedCosetAvgV p B L_star (2 * j + 1)) ≤
        (2 ^ (k - 1) : ℝ) +
          ∑ l ∈ Finset.Icc k L_star,
            (1 / 2 : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ) *
              Real.sqrt ((2 ^ l : ℝ) * (Real.sqrt p + Real.sqrt (1 - p)) ^ (2 * (l + 2)))) ∧
    (∀ p : ℝ, ∀ B k : ℕ, 4 ≤ B → 2 ≤ k → k ≤ B - 2 →
      (1 / (2 ^ (B - 2) : ℝ)) *
          Real.sqrt
            ((∑ j ∈ Finset.range (2 ^ (B - 3)), ‖dirichletEnergyE p B (B - 2) (2 * j + 1)‖ ^ 2) *
              (∑ j ∈ Finset.range (2 ^ (B - 3)), ‖shortCharSum k (B - 2) (2 * j + 1)‖ ^ 2)) =
        (1 / 2 : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ) * Real.sqrt (s4DiffOdd p B)) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ m₀ t : ℕ,
      (3 : ZMod (2 ^ n)) ^ (m₀ + t * 2 ^ (n - 2)) = (3 : ZMod (2 ^ n)) ^ m₀) ∧
    (∀ B m d : ℕ, d ≤ m → ∀ w : Fin B → Bool, finOnes B w = m →
      (3 : ZMod (2 ^ B)) ^ d * (((3 : ZMod (2 ^ B)) ^ (m - d)) * zPreimage B w) =
        -((finWordC B w : ℕ) : ZMod (2 ^ B))) := by
  refine ⟨fun B L r hL hLB hr f => mult_coset_eq_add_coset_zmod B L r hL hLB hr f,
    fun p B L a hB hL hLB => cosetEnergyQ_succ p B L a hB hL hLB,
    fun B m hB => hammingSliceMu_odd_shell_l2_sum_eq B m hB,
    fun p B r => weightedHammingV_twin_conservation p B r,
    fun p B hB => weightedHammingV_odd_shell_avg_eq_one p hB,
    fun p hp0 hp1 n => weighted_choose_sq_le_sqrt_sum_pow hp0 hp1 n,
    fun p B L u hL hLB => dirichletEnergyE_eq_lambda_pow_mul p B L u hL hLB,
    fun p L u hL hu => dirichletEnergyE_odd_source p L u hL hu,
    fun k L u hk hL hLk hu => shortCharSum_eq_zero_of_le_pred hk hL hLk hu,
    fun k L hk hkL => shortCharSum_odd_shell_l2_eq hk hkL,
    fun p hp0 hp1 B L_star k hk hkL hLB =>
      sum_odd_window_additiveCosetAvg_le_uncond hp0 hp1 hk hkL hLB,
    fun p hp0 hp1 B L_star k hk hkL hLB =>
      sum_odd_window_weightedCosetAvgV_le_uncond hp0 hp1 hk hkL hLB,
    fun p B k hB hk hkB => top_shell_mellin_cs_eq p hB hk hkB,
    fun n hn m₀ t => dyadic_clone_three_pow_cong hn m₀ t,
    fun B m d hd w hw => hamming_partial_unwrapping_cong B m d hd w hw⟩

end

end CollatzAnalytic.MellinConductorShellAndTopShellBarrierCore

/- APAF Bioinformatics | MellinConductorShellAndTopShellBarrierCore.lean | Approved | 2026-12-19 -/
