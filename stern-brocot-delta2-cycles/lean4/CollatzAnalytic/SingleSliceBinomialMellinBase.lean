/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DiscreteLogAndShortCharSumBase
import CollatzAnalytic.TwistedL4ParallelogramAndSliceMomentBase

/-!
# Unconditional `96.32%` `μ_B` & `96.37%` Single-Hamming-Slice Binomial Mellin Clearance (`#595` Base 2)

Builds on `TwistedL4ParallelogramAndSliceMomentBase` to prove unconditionally:
1. `sum_odd_window_additiveCosetAvg_le_l4_uncond`: sharpens `#593`'s `91.825%` `μ_B` coset-window
   clearance to `96.322%` at `δ = 0.06` (`99.627%` as `δ → 0`).
2. `dirichletEnergyEH_eq_binomial_conv`: exact single-Hamming-slice binomial Mellin convolution
   eliminating `V_B`'s Binomial saddle mismatch.
3. Corner annihilation (`s4DiffOddH_zero`, `s4DiffOddH_self`) and interior `L^4` bound
   (`s4DiffOddH_le_l4`, `1 ≤ j < B`).
4. `sum_odd_window_sliceCosetAvg_le_l4_uncond`: unconditional single-Hamming-slice coset-window
   clearance reaching `96.374%` at `δ = 0.06`, `97.045%` at `δ = 1/21`, `99.088%` at `δ = 0.01`,
   and `99.632%` as `δ → 0` (cutting `#593`'s top-conductor gap `1.88x` to `10.3x`).
-/

namespace CollatzAnalytic.SingleSliceBinomialMellinBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase
open CollatzAnalytic.HammingSliceOddShellAndVConservationBase
open CollatzAnalytic.DiscreteLogAndShortCharSumBase
open CollatzAnalytic.LowConductorAnnihilationAndCosetWindowBase
open CollatzAnalytic.TwistedL4ParallelogramAndSliceMomentBase

/-! ## 1. Unconditional `96.32%` `μ_B` Coset-Window Theorem -/

private lemma two_pow_half_match_l4 {B l : ℕ} (hl1 : 1 ≤ l) (hlB : l + 2 ≤ B) :
    (2 : ℝ) ^ (B - l - 2) * (2 ^ (l - 1) : ℝ) = (1 / 2 : ℝ) * (2 ^ (B - 2) : ℝ) := by
  have hnat : 2 * (2 ^ (B - l - 2) * 2 ^ (l - 1)) = 2 ^ (B - 2) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have hr : 2 * ((2 : ℝ) ^ (B - l - 2) * (2 ^ (l - 1) : ℝ)) = (2 ^ (B - 2) : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma odd_mu_l2_three_pow_l4 {p : ℝ} {B : ℕ} (hB : 3 ≤ B) :
    (∑ m ∈ Finset.range (2 ^ (B - 2)), ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2) =
      (2 ^ (B - 2) : ℝ) * (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1) := by
  have hbij := odd_shell_pm_three_pow_bij B hB (fun r => ‖muTwoAdic p B r‖ ^ 2)
  have heven : (∑ m ∈ Finset.range (2 ^ (B - 2)),
      (‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2 +
        ‖muTwoAdic p B (-((3 : ZMod (2 ^ B)) ^ m))‖ ^ 2)) =
      2 * ∑ m ∈ Finset.range (2 ^ (B - 2)), ‖muTwoAdic p B ((3 : ZMod (2 ^ B)) ^ m)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [muTwoAdic_neg_norm]; ring
  have hodd := muTwoAdic_odd_shell_l2_eq p (by omega : 1 ≤ B)
  have h2_sum : (∑ u ∈ Finset.range (2 ^ (B - 1)),
      ‖muTwoAdic p B ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 2) =
      (2 ^ (B - 1) : ℝ) * ((2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1)) := by
    have hnz : (2 ^ (B - 1) : ℝ) ≠ 0 := by positivity
    rw [← hodd]; field_simp [hnz]
  have h2B1 : (2 ^ (B - 1) : ℝ) = 2 * (2 ^ (B - 2) : ℝ) := by
    have hnat : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
      have : B - 1 = (B - 2) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    exact_mod_cast hnat
  rw [hbij, heven, h2B1] at h2_sum
  linarith

/-- **Unconditional `L^4`-Sharpened `μ_B` Coset-Window Bound (`96.32%` at `δ = 0.06`):**
For all `p ∈ [0, 1]`, `2 ≤ k ≤ L_star`, and `L_star + 2 ≤ B`. -/
theorem sum_odd_window_additiveCosetAvg_le_l4_uncond {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {B L_star k : ℕ} (hk : 2 ≤ k) (hkL : k ≤ L_star) (hLB : L_star + 2 ≤ B) :
    (∑ j ∈ Finset.range (2 ^ (k - 1)), additiveCosetAvg p B L_star (2 * j + 1)) ≤
      (2 ^ (k - 1) : ℝ) * (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1) +
        ∑ l ∈ Finset.Icc k L_star,
          (1 / 2 : ℝ) * (p ^ 2 + (1 - p) ^ 2) ^ (B - l - 2) * Real.sqrt (2 ^ (k - 1) : ℝ) *
            Real.sqrt (8 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ l) := by
  unfold additiveCosetAvg
  have heven : ∀ x : ZMod (2 ^ B), ‖muTwoAdic p B (-x)‖ ^ 2 = ‖muTwoAdic p B x‖ ^ 2 := fun x => by
    rw [muTwoAdic_neg_norm]
  refine mellin_coset_window_master_le hk hkL hLB (fun x => ‖muTwoAdic p B x‖ ^ 2) heven
    (fun l u => dirichletEnergyE p B l u)
    ((2 ^ (k - 1) : ℝ) * (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1))
    (fun l => (1 / 2 : ℝ) * (p ^ 2 + (1 - p) ^ 2) ^ (B - l - 2) * Real.sqrt (2 ^ (k - 1) : ℝ) *
      Real.sqrt (8 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ l))
    (fun _ => by unfold dirichletEnergyE; simp_rw [← Complex.ofReal_pow])
    (fun l hl u => dirichletEnergyE_scale_down (Finset.mem_Icc.mp hl).2)
    ?_ ?_
  · have h0 : dirichletEnergyE p B L_star 0 =
        (((2 ^ (B - 2) : ℝ) * (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1) : ℝ) : ℂ) := by
      unfold dirichletEnergyE
      simp only [zero_mul, e2Pow, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
        ← Complex.ofReal_pow, ← Complex.ofReal_sum]
      exact congrArg (fun x : ℝ => (x : ℂ)) (odd_mu_l2_three_pow_l4 (by omega : 3 ≤ B))
    rw [h0, show ((2 ^ (k - 1) : ℕ) : ℂ) = (((2 ^ (k - 1) : ℕ) : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    push_cast; nlinarith [le_refl (2 ^ (B - 2) : ℝ)]
  · intro l hl
    rcases Finset.mem_Icc.mp hl with ⟨hlk, hlL⟩
    have hl1 : 1 ≤ l := by omega
    have hlB : l + 2 ≤ B := by omega
    set rho := p ^ 2 + (1 - p) ^ 2
    have hlam_sq : ∀ j : ℕ, ‖dirichletEnergyE p B l (2 * j + 1)‖ ^ 2 ≤
        (2 * rho) ^ (2 * (B - l - 2)) * ‖dirichletEnergyE p (l + 2) l (2 * j + 1)‖ ^ 2 := fun j => by
      rw [dirichletEnergyE_eq_lambda_pow_mul p B l (2 * j + 1) hl1 hlB, norm_mul, norm_pow, mul_pow]
      have hlam := norm_mellinLambda_le hp0 hp1 l (2 * j + 1)
      rw [← pow_mul, mul_comm (B - l - 2) 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlam _) (sq_nonneg _)
    have hsum_le : (∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyE p B l (2 * j + 1)‖ ^ 2) ≤
        (2 * rho) ^ (2 * (B - l - 2)) * ((2 ^ (l - 1) : ℝ) * s4DiffOdd p (l + 2)) := by
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ (l - 1)),
            (2 * rho) ^ (2 * (B - l - 2)) * ‖dirichletEnergyE p (l + 2) l (2 * j + 1)‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => hlam_sq j
        _ = (2 * rho) ^ (2 * (B - l - 2)) *
              ∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyE p (l + 2) l (2 * j + 1)‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (2 * rho) ^ (2 * (B - l - 2)) * ((2 ^ (l - 1) : ℝ) * s4DiffOdd p (l + 2)) := by
            rw [sum_odd_shell_dirichletEnergyE_sq_eq p l hl1]
    have hs4 := s4DiffOdd_le_l4_parallelogram hp0 hp1 (by omega : 4 ≤ l + 2)
    rw [show l + 2 - 2 = l by omega] at hs4
    have hsqrt_le : Real.sqrt (∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyE p B l (2 * j + 1)‖ ^ 2) ≤
        (2 * rho) ^ (B - l - 2) * Real.sqrt (2 ^ (l - 1) : ℝ) *
          Real.sqrt (8 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ l) := by
      have hsub1 := (Real.sqrt_le_sqrt hsum_le).trans_eq
        (by rw [Real.sqrt_mul (by positivity), mul_comm 2 (B - l - 2), pow_mul,
          Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), ← mul_assoc])
      exact hsub1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs4) (by positivity))
    have h2_match := two_pow_half_match_l4 hl1 hlB
    calc Real.sqrt (∑ j ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyE p B l (2 * j + 1)‖ ^ 2) *
          Real.sqrt ((2 ^ (l - 1) : ℝ) * (2 ^ (k - 1) : ℝ))
        ≤ ((2 * rho) ^ (B - l - 2) * Real.sqrt (2 ^ (l - 1) : ℝ) *
            Real.sqrt (8 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ l)) *
            (Real.sqrt (2 ^ (l - 1) : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]
          exact mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      _ = ((2 : ℝ) ^ (B - l - 2) * (Real.sqrt (2 ^ (l - 1) : ℝ) * Real.sqrt (2 ^ (l - 1) : ℝ))) *
            (rho ^ (B - l - 2) * Real.sqrt (2 ^ (k - 1) : ℝ) *
              Real.sqrt (8 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ l)) := by
          rw [mul_pow]; ring
      _ = (2 ^ (B - 2) : ℝ) * ((1 / 2 : ℝ) * rho ^ (B - l - 2) * Real.sqrt (2 ^ (k - 1) : ℝ) *
            Real.sqrt (8 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ l)) := by
          rw [Real.mul_self_sqrt (by positivity), h2_match]; ring

/-! ## 2. Exact Single-Hamming-Slice Binomial Mellin Convolution -/

/-- Coset-averaged single-Hamming-slice energy `|H_{B, m}|^2` over `r + j * 2^(L+2)`. -/
def sliceCosetAvg (B L m r : ℕ) : ℝ :=
  (1 / (2 ^ (B - L - 2) : ℝ)) *
    ∑ j ∈ Finset.range (2 ^ (B - L - 2)),
      ‖hammingSliceMu B m
        ((r : ZMod (2 ^ B)) + (j : ZMod (2 ^ B)) * ((2 ^ (L + 2) : ℕ) : ZMod (2 ^ B)))‖ ^ 2

/-- Dirichlet-character moment of a single Hamming slice `H_{B, m}`. -/
def dirichletEnergyEH (B m L u : ℕ) : ℂ :=
  ∑ t ∈ Finset.range (2 ^ (B - 2)),
    ((‖hammingSliceMu B m ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 2 : ℝ) : ℂ) * e2Pow L (u * t)

/-- Odd-shell sibling-difference fourth moment of a single Hamming slice `H_{B, m}`. -/
def s4DiffOddH (B m : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (2 ^ (B - 3)),
    (‖hammingSliceMu B m ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 2 -
      ‖hammingSliceMu B m ((3 : ZMod (2 ^ B)) ^ (t + 2 ^ (B - 3)))‖ ^ 2) ^ 2

lemma norm_hammingSliceMu_zero (B : ℕ) (r : ZMod (2 ^ B)) :
    ‖hammingSliceMu B 0 r‖ = 1 := by
  unfold hammingSliceMu
  let w0 : Fin B → Bool := fun _ => false
  have h0_ones : finOnes B w0 = 0 := by
    simp only [finOnes, onesTotal, w0]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk; simp [extWord, Finset.mem_range.mp hk]
  have honly : ∀ w : Fin B → Bool, finOnes B w = 0 ↔ w = w0 := fun w => by
    constructor
    · intro hw
      ext i
      by_contra hne
      have ht : w i = true := by
        cases h : w i
        · exact absurd h (by simpa [w0] using hne)
        · rfl
      have hmem : i.1 ∈ (Finset.range B).filter (fun k => extWord B w k = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, by
          simp only [extWord, i.2, ↓reduceDIte, ht]⟩
      have hpos : 0 < finOnes B w := by
        unfold finOnes onesTotal; exact Finset.card_pos.mpr ⟨i.1, hmem⟩
      omega
    · rintro rfl; exact h0_ones
  rw [Finset.sum_eq_single w0]
  · simp [h0_ones, norm_addCharB]
  · intro w _ hne
    have hnot : finOnes B w ≠ 0 := fun h => hne ((honly w).mp h)
    simp [hnot]
  · intro hnot; exact absurd (Finset.mem_univ w0) hnot

lemma norm_hammingSliceMu_self (B : ℕ) (r : ZMod (2 ^ B)) :
    ‖hammingSliceMu B B r‖ = 1 := by
  unfold hammingSliceMu
  let w1 : Fin B → Bool := fun _ => true
  have h1_ones : finOnes B w1 = B := by
    simp [finOnes, onesTotal, w1, extWord]
    have : (Finset.range B).filter (fun k => k < B) = Finset.range B :=
      Finset.filter_true_of_mem fun _ hk => Finset.mem_range.mp hk
    rw [this, Finset.card_range]
  have honly : ∀ w : Fin B → Bool, finOnes B w = B ↔ w = w1 := fun w => by
    constructor
    · intro hw
      ext i
      by_contra hne
      have hf : w i = false := by
        cases h : w i
        · rfl
        · exact absurd h (by simpa [w1] using hne)
      have hsub : (Finset.range B).filter (fun k => extWord B w k = true) ⊂ Finset.range B := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        refine ⟨i.1, Finset.mem_range.mpr i.2, ?_⟩
        intro hmem
        have hx := (Finset.mem_filter.mp hmem).2
        simp only [extWord, i.2, ↓reduceDIte, hf, Bool.false_eq_true] at hx
      have hlt : finOnes B w < B := by
        simpa [finOnes, onesTotal] using Finset.card_lt_card hsub
      omega
    · rintro rfl; exact h1_ones
  rw [Finset.sum_eq_single w1]
  · simp [h1_ones, norm_addCharB]
  · intro w _ hne
    have hnot : finOnes B w ≠ B := fun h => hne ((honly w).mp h)
    simp [hnot]
  · intro hnot; exact absurd (Finset.mem_univ w1) hnot

@[simp] theorem s4DiffOddH_zero (B : ℕ) : s4DiffOddH B 0 = 0 := by
  unfold s4DiffOddH
  exact Finset.sum_eq_zero fun _ _ => by simp [norm_hammingSliceMu_zero]

@[simp] theorem s4DiffOddH_self (B : ℕ) : s4DiffOddH B B = 0 := by
  unfold s4DiffOddH
  exact Finset.sum_eq_zero fun _ _ => by simp [norm_hammingSliceMu_self]

theorem hammingSliceMu_twin_parallelogram_zero (B : ℕ) (r : ZMod (2 ^ (B + 1))) :
    ‖hammingSliceMu (B + 1) 0 r‖ ^ 2 +
        ‖hammingSliceMu (B + 1) 0 (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))‖ ^ 2 =
      2 * ‖hammingSliceMu B 0
        (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)‖ ^ 2 := by
  rw [norm_hammingSliceMu_zero, norm_hammingSliceMu_zero, norm_hammingSliceMu_zero]; norm_num

theorem dirichletEnergyEH_succ_zero (B L u : ℕ) (hB : 3 ≤ B) (hLB : L + 2 ≤ B) :
    dirichletEnergyEH (B + 1) 0 L u = (2 : ℂ) * dirichletEnergyEH B 0 L u := by
  unfold dirichletEnergyEH
  have hpow : 2 ^ (B + 1 - 2) = 2 * 2 ^ (B - 2) := by
    rw [show B + 1 - 2 = (B - 2) + 1 by omega, pow_succ']
  have hdvd : 2 ^ L ∣ 2 ^ (B - 2) := pow_dvd_pow 2 (by omega)
  rw [hpow]
  have hgen := dirichlet_twin_step_gen 2 0 L u (2 ^ (B - 2)) hdvd (by positivity)
    (fun t => ‖hammingSliceMu (B + 1) 0 ((3 : ZMod (2 ^ (B + 1))) ^ t)‖ ^ 2)
    (fun t => ‖hammingSliceMu B 0 ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 2)
    (fun t => ‖hammingSliceMu B 0 ((3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ t)‖ ^ 2)
    (fun t => e2Pow L (u * t))
    (fun t => e2Pow_congr (by
      rw [mul_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd u), add_zero,
        Nat.mod_mod]))
    (fun t => by rw [show u * (t + 1) = u + u * t by ring, e2Pow_add])
    (e2Pow_congr (by rw [mul_zero, Nat.zero_mod]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd u)))
    (fun t _ => by
      rw [twin_three_pow_half B t hB, hammingSliceMu_twin_parallelogram_zero,
        castHom_three_pow]; ring)
    (fun t _ => by rw [inv_three_mul_three_pow_succ])
    (by rw [three_pow_two_pow_eq_one_zmod B hB, pow_zero])
  simpa using hgen

theorem dirichletEnergyEH_succ_pos (B m L u : ℕ) (hB : 3 ≤ B) (hLB : L + 2 ≤ B) (hm : 1 ≤ m) :
    dirichletEnergyEH (B + 1) m L u =
      (2 : ℂ) * dirichletEnergyEH B m L u +
        (2 : ℂ) * e2Pow L u * dirichletEnergyEH B (m - 1) L u := by
  unfold dirichletEnergyEH
  set N := 2 ^ (B - 2)
  have hN : 0 < N := by positivity
  have hpow : 2 ^ (B + 1 - 2) = 2 * N := by
    rw [show B + 1 - 2 = (B - 2) + 1 by omega, pow_succ']
  have hdvd : 2 ^ L ∣ N := pow_dvd_pow 2 (by omega)
  have hep_shift : ∀ t : ℕ, e2Pow L (u * (t + N)) = e2Pow L (u * t) := fun t =>
    e2Pow_congr (by
      rw [mul_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd u), add_zero,
        Nat.mod_mod])
  have hsplit : (∑ t ∈ Finset.range (2 ^ (B + 1 - 2)),
      ((‖hammingSliceMu (B + 1) m ((3 : ZMod (2 ^ (B + 1))) ^ t)‖ ^ 2 : ℝ) : ℂ) *
        e2Pow L (u * t)) =
      ∑ t ∈ Finset.range N,
        (((‖hammingSliceMu (B + 1) m ((3 : ZMod (2 ^ (B + 1))) ^ t)‖ ^ 2 +
            ‖hammingSliceMu (B + 1) m ((3 : ZMod (2 ^ (B + 1))) ^ (t + N))‖ ^ 2 : ℝ) : ℂ) *
          e2Pow L (u * t)) := by
    rw [hpow, two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show N + t = t + N by omega, hep_shift t]; push_cast; ring
  have hstep : ∀ t ∈ Finset.range N,
      (((‖hammingSliceMu (B + 1) m ((3 : ZMod (2 ^ (B + 1))) ^ t)‖ ^ 2 +
          ‖hammingSliceMu (B + 1) m ((3 : ZMod (2 ^ (B + 1))) ^ (t + N))‖ ^ 2 : ℝ) : ℂ) *
        e2Pow L (u * t)) =
      (2 : ℂ) * (((‖hammingSliceMu B m ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 2 : ℝ) : ℂ) *
          e2Pow L (u * t)) +
        (2 : ℂ) * (((‖hammingSliceMu B (m - 1) ((3 : ZMod (2 ^ B))⁻¹ *
            (3 : ZMod (2 ^ B)) ^ t)‖ ^ 2 : ℝ) : ℂ) * e2Pow L (u * t)) := fun t _ => by
    have hpar := hammingSliceMu_twin_parallelogram B m hm ((3 : ZMod (2 ^ (B + 1))) ^ t)
    have hc1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
        ((3 : ZMod (2 ^ (B + 1))) ^ t) = (3 : ZMod (2 ^ B)) ^ t := castHom_three_pow B t
    have hc2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
        ((3 : ZMod (2 ^ (B + 1)))⁻¹ * (3 : ZMod (2 ^ (B + 1))) ^ t) =
        (3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ t := by
      rw [map_mul, castHom_three_inv, castHom_three_pow]
    rw [twin_three_pow_half B t hB, hpar, hc1, hc2]; push_cast; ring
  have hshift : (∑ t ∈ Finset.range N,
      ((‖hammingSliceMu B (m - 1) ((3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ t)‖ ^ 2 : ℝ) : ℂ) *
        e2Pow L (u * t)) =
      e2Pow L u * ∑ t ∈ Finset.range N,
        ((‖hammingSliceMu B (m - 1) ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 2 : ℝ) : ℂ) *
          e2Pow L (u * t) := by
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hord : (3 : ZMod (2 ^ B)) ^ N = 1 := three_pow_two_pow_eq_one_zmod B hB
    have h0_eq : (3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ 0 = (3 : ZMod (2 ^ B)) ^ M := by
      rw [pow_zero, mul_one]
      have hm1 : (3 : ZMod (2 ^ B)) * (3 : ZMod (2 ^ B)) ^ M = 1 := by
        rw [← pow_succ', ← hM, hord]
      exact zmod_inv_three_mul_left_cancel (by rw [three_mul_inv_zmod, hm1])
    have he_wrap : e2Pow L (u * 0) = e2Pow L u * e2Pow L (u * M) := by
      have h1 : e2Pow L (u * (M + 1)) = e2Pow L (u * 0) := by
        rw [← hM, mul_zero]
        exact e2Pow_congr (by simp [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd u)])
      rw [← h1, show u * (M + 1) = u + u * M by ring, e2Pow_add]
    have htail : (∑ t ∈ Finset.range M,
        ((‖hammingSliceMu B (m - 1) ((3 : ZMod (2 ^ B))⁻¹ * (3 : ZMod (2 ^ B)) ^ (t + 1))‖ ^ 2 : ℝ) : ℂ) *
          e2Pow L (u * (t + 1))) =
        e2Pow L u * ∑ t ∈ Finset.range M,
          ((‖hammingSliceMu B (m - 1) ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 2 : ℝ) : ℂ) *
            e2Pow L (u * t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [inv_three_mul_three_pow_succ, show u * (t + 1) = u + u * t by ring, e2Pow_add]; ring
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ, mul_add, h0_eq, he_wrap, htail]
    ring
  rw [hsplit, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hshift]
  ring

private lemma sum_binom_step_pascal (d m M : ℕ) (L u : ℕ) (E : ℕ → ℂ) :
    (∑ j ∈ Finset.range (min m M + 1),
        ((d.choose (m - j) : ℝ) : ℂ) * e2Pow L (u * (m - j)) * E j) +
      (if m = 0 then 0 else
        e2Pow L u * ∑ j ∈ Finset.range (min (m - 1) M + 1),
          ((d.choose (m - 1 - j) : ℝ) : ℂ) * e2Pow L (u * (m - 1 - j)) * E j) =
      ∑ j ∈ Finset.range (min m M + 1),
        (((d + 1).choose (m - j) : ℝ) : ℂ) * e2Pow L (u * (m - j)) * E j := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · simp only [hm0, ↓reduceIte]
    have hsplit : ∀ d' : ℕ,
        (∑ j ∈ Finset.range (min m M + 1),
          ((d'.choose (m - j) : ℝ) : ℂ) * e2Pow L (u * (m - j)) * E j) =
        (∑ j ∈ Finset.range (min (m - 1) M + 1),
          ((d'.choose (m - j) : ℝ) : ℂ) * e2Pow L (u * (m - j)) * E j) +
        (if m ≤ M then e2Pow L 0 * E m else 0) := fun d' => by
      by_cases hmM : m ≤ M
      · simp only [hmM, ↓reduceIte]
        rw [show min m M = m by omega, show min (m - 1) M = m - 1 by omega,
          show m = (m - 1) + 1 by omega, Finset.sum_range_succ,
          show (m - 1) + 1 - (m - 1 + 1) = 0 by omega, Nat.choose_zero_right, mul_zero]
        have hrange_m : Finset.range (m - 1 + 1) = Finset.range m :=
          congrArg Finset.range (by omega)
        simp only [Nat.cast_one, Complex.ofReal_one, one_mul]
        rw [show m - 1 + 1 = m by omega, hrange_m]
      · simp only [hmM, ↓reduceIte, add_zero, show min m M = M by omega,
          show min (m - 1) M = M by omega]
    rw [hsplit d, hsplit (d + 1), Finset.mul_sum]
    have hcomb : (∑ j ∈ Finset.range (min (m - 1) M + 1),
        ((d.choose (m - j) : ℝ) : ℂ) * e2Pow L (u * (m - j)) * E j) +
        (∑ j ∈ Finset.range (min (m - 1) M + 1),
          e2Pow L u * (((d.choose (m - 1 - j) : ℝ) : ℂ) * e2Pow L (u * (m - 1 - j)) * E j)) =
        ∑ j ∈ Finset.range (min (m - 1) M + 1),
          (((d + 1).choose (m - j) : ℝ) : ℂ) * e2Pow L (u * (m - j)) * E j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ m - 1 := by have := Finset.mem_range.mp hj; omega
      have hmj : m - j = (m - 1 - j) + 1 := by omega
      have hpas : (((d + 1).choose (m - j) : ℝ) : ℂ) =
          ((d.choose (m - 1 - j) : ℝ) : ℂ) + ((d.choose (m - j) : ℝ) : ℂ) := by
        have hp : (d + 1).choose (m - j) = d.choose (m - 1 - j) + d.choose (m - j) := by
          rw [hmj, Nat.choose_succ_succ]
        rw [hp]; push_cast; rfl
      have he : e2Pow L u * e2Pow L (u * (m - 1 - j)) = e2Pow L (u * (m - j)) := by
        rw [← e2Pow_add, hmj]; congr 1; ring
      rw [hpas]
      calc ((d.choose (m - j) : ℝ) : ℂ) * e2Pow L (u * (m - j)) * E j +
            e2Pow L u * (((d.choose (m - 1 - j) : ℝ) : ℂ) * e2Pow L (u * (m - 1 - j)) * E j)
          = ((d.choose (m - j) : ℝ) : ℂ) * e2Pow L (u * (m - j)) * E j +
            ((d.choose (m - 1 - j) : ℝ) : ℂ) * (e2Pow L u * e2Pow L (u * (m - 1 - j))) * E j := by ring
        _ = _ := by rw [he]; ring
    rw [show ∀ a b c : ℂ, a + b + c = (a + c) + b from fun _ _ _ => by ring, hcomb]

/-- **Exact Single-Hamming-Slice Binomial Mellin Convolution (`#595`):**
For every `L ≥ 1`, `L + 2 ≤ B`, `m`, and `u`. -/
theorem dirichletEnergyEH_eq_binomial_conv (B m L u : ℕ) (hL : 1 ≤ L) (hLB : L + 2 ≤ B) :
    dirichletEnergyEH B m L u =
      ((2 ^ (B - L - 2) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (min m (L + 2) + 1),
          (((B - L - 2).choose (m - j) : ℝ) : ℂ) * e2Pow L (u * (m - j)) *
            dirichletEnergyEH (L + 2) j L u := by
  obtain ⟨d, hd⟩ : ∃ d, B = (L + 2) + d := ⟨B - (L + 2), by omega⟩
  subst hd; clear hLB
  rw [show L + 2 + d - L - 2 = d by omega]
  induction d generalizing m with
  | zero =>
      simp only [add_zero, pow_zero, Complex.ofReal_one, one_mul]
      by_cases hmM : m ≤ L + 2
      · rw [show min m (L + 2) = m by omega, Finset.sum_eq_single m]
        · simp [e2Pow]
        · intro j hj hne
          have : m - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
          simp [Nat.choose_eq_zero_of_lt (by omega : 0 < m - j)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have hzero_lhs : dirichletEnergyEH (L + 2) m L u = 0 := by
          unfold dirichletEnergyEH
          refine Finset.sum_eq_zero fun t _ => ?_
          have hh : hammingSliceMu (L + 2) m ((3 : ZMod (2 ^ (L + 2))) ^ t) = 0 := by
            unfold hammingSliceMu
            exact Finset.sum_eq_zero fun w _ => by
              have hne : finOnes (L + 2) w ≠ m := by have := finOnes_le (L + 2) w; omega
              simp [hne]
          simp [hh]
        rw [hzero_lhs, eq_comm]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt : 0 < m - j := by have := Finset.mem_range.mp hj; omega
        simp [Nat.choose_eq_zero_of_lt hlt]
  | succ d' ih =>
      rw [show L + 2 + (d' + 1) = (L + 2 + d') + 1 by omega]
      have hB3 : 3 ≤ L + 2 + d' := by omega
      have hLB' : L + 2 ≤ L + 2 + d' := by omega
      by_cases hm0 : m = 0
      · subst hm0
        rw [dirichletEnergyEH_succ_zero (L + 2 + d') L u hB3 hLB', ih 0]
        simp only [Nat.zero_min, Nat.zero_add, Finset.sum_range_one, Nat.sub_self,
          Nat.choose_zero_right, mul_zero, pow_succ]
        push_cast; ring
      · rw [dirichletEnergyEH_succ_pos (L + 2 + d') m L u hB3 hLB' (by omega),
          ih m, ih (m - 1)]
        have hp := sum_binom_step_pascal d' m (L + 2) L u (fun j => dirichletEnergyEH (L + 2) j L u)
        simp only [hm0, ↓reduceIte] at hp
        have hmul_eq : (2 : ℂ) * (((2 ^ d' : ℝ) : ℂ) *
              ∑ j ∈ Finset.range (min m (L + 2) + 1),
                ((d'.choose (m - j) : ℝ) : ℂ) * e2Pow L (u * (m - j)) *
                  dirichletEnergyEH (L + 2) j L u) +
            (2 : ℂ) * e2Pow L u * (((2 ^ d' : ℝ) : ℂ) *
              ∑ j ∈ Finset.range (min (m - 1) (L + 2) + 1),
                ((d'.choose (m - 1 - j) : ℝ) : ℂ) * e2Pow L (u * (m - 1 - j)) *
                  dirichletEnergyEH (L + 2) j L u) =
            ((2 ^ (d' + 1) : ℝ) : ℂ) *
              ((∑ j ∈ Finset.range (min m (L + 2) + 1),
                  ((d'.choose (m - j) : ℝ) : ℂ) * e2Pow L (u * (m - j)) *
                    dirichletEnergyEH (L + 2) j L u) +
                e2Pow L u * ∑ j ∈ Finset.range (min (m - 1) (L + 2) + 1),
                  ((d'.choose (m - 1 - j) : ℝ) : ℂ) * e2Pow L (u * (m - 1 - j)) *
                    dirichletEnergyEH (L + 2) j L u) := by
          rw [pow_succ]; push_cast; ring
        rw [hmul_eq, hp]

/-! ## 3. Unconditional `96.37%` Single-Hamming-Slice Coset-Window Theorem -/

theorem s4DiffOddH_le_l4 {B j : ℕ} (hB : 3 ≤ B) (hj1 : 1 ≤ j) (hjB : j < B) :
    let pj : ℝ := (j : ℝ) / (B : ℝ)
    s4DiffOddH B j ≤
      (1 / 2 : ℝ) * (1 + (2 * pj - 1) ^ 4) ^ (B - 1) /
        (pj ^ j * (1 - pj) ^ (B - j)) ^ 4 := by
  intro pj
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hpj0 : 0 < pj := by dsimp [pj]; positivity
  have hpj1 : pj < 1 := by dsimp [pj]; rw [div_lt_one hBpos]; exact_mod_cast hjB
  have hwt_pos : 0 < (pj ^ j * (1 - pj) ^ (B - j)) ^ 4 := by
    have : 0 < 1 - pj := sub_pos.mpr hpj1
    positivity
  unfold s4DiffOddH
  have hle_sum : (∑ t ∈ Finset.range (2 ^ (B - 3)),
      (‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 2 -
        ‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ (t + 2 ^ (B - 3)))‖ ^ 2) ^ 2) ≤
      ∑ t ∈ Finset.range (2 ^ (B - 3)),
        (‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 4 +
          ‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ (t + 2 ^ (B - 3)))‖ ^ 4) := by
    refine Finset.sum_le_sum fun t _ => ?_
    nlinarith [sq_nonneg (‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 2),
      sq_nonneg (‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ (t + 2 ^ (B - 3)))‖ ^ 2)]
  have hsplit : (∑ t ∈ Finset.range (2 ^ (B - 3)),
      (‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 4 +
        ‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ (t + 2 ^ (B - 3)))‖ ^ 4)) =
      ∑ t ∈ Finset.range (2 ^ (B - 2)),
        ‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 4 := by
    have h2 : 2 ^ (B - 2) = 2 ^ (B - 3) + 2 ^ (B - 3) := by
      have : B - 2 = (B - 3) + 1 := by omega
      rw [this, pow_succ']; ring
    rw [h2, Finset.sum_range_add, Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun t _ =>
      congrArg (fun x : ℕ => ‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ x)‖ ^ 4) (add_comm t _))
  have hhalf : (∑ t ∈ Finset.range (2 ^ (B - 2)),
      ‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 4) =
      (1 / 2 : ℝ) * ∑ u ∈ Finset.range (2 ^ (B - 1)),
        ‖hammingSliceMu B j ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4 := by
    have hbij := odd_shell_pm_three_pow_bij B hB (fun r => ‖hammingSliceMu B j r‖ ^ 4)
    rw [hbij]
    have hev : (∑ t ∈ Finset.range (2 ^ (B - 2)),
        (‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 4 +
          ‖hammingSliceMu B j (-((3 : ZMod (2 ^ B)) ^ t))‖ ^ 4)) =
        2 * ∑ t ∈ Finset.range (2 ^ (B - 2)),
          ‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 4 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [hammingSliceMu_neg_norm]; ring
    rw [hev]; ring
  have hl4 := sum_odd_shell_hammingSliceMu_pow4_le hpj0.le hpj1.le (by omega : 1 ≤ B) hjB.le
  rw [le_div_iff₀ hwt_pos]
  calc (∑ t ∈ Finset.range (2 ^ (B - 3)),
          (‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 2 -
            ‖hammingSliceMu B j ((3 : ZMod (2 ^ B)) ^ (t + 2 ^ (B - 3)))‖ ^ 2) ^ 2) *
          (pj ^ j * (1 - pj) ^ (B - j)) ^ 4
      ≤ ((1 / 2 : ℝ) * ∑ u ∈ Finset.range (2 ^ (B - 1)),
            ‖hammingSliceMu B j ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4) *
          (pj ^ j * (1 - pj) ^ (B - j)) ^ 4 := by
        rw [← hhalf, ← hsplit]
        exact mul_le_mul_of_nonneg_right hle_sum hwt_pos.le
    _ = (1 / 2 : ℝ) * ((pj ^ j * (1 - pj) ^ (B - j)) ^ 4 *
          ∑ u ∈ Finset.range (2 ^ (B - 1)),
            ‖hammingSliceMu B j ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4) := by ring
    _ ≤ (1 / 2 : ℝ) * (1 + (2 * pj - 1) ^ 4) ^ (B - 1) :=
        mul_le_mul_of_nonneg_left hl4 (by norm_num)

private lemma sqrt_sum_norm_sum_sq_le {α β : Type*} (S : Finset α) (T : Finset β)
    (f : β → α → ℂ) :
    Real.sqrt (∑ x ∈ S, ‖∑ j ∈ T, f j x‖ ^ 2) ≤
      ∑ j ∈ T, Real.sqrt (∑ x ∈ S, ‖f j x‖ ^ 2) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have htri : ∀ x ∈ S, ‖f a x + ∑ j ∈ s, f j x‖ ^ 2 ≤
          (‖f a x‖ + ‖∑ j ∈ s, f j x‖) ^ 2 := fun x _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      set A := Real.sqrt (∑ x ∈ S, ‖f a x‖ ^ 2)
      set B := Real.sqrt (∑ x ∈ S, ‖∑ j ∈ s, f j x‖ ^ 2)
      have hA_sq : A ^ 2 = ∑ x ∈ S, ‖f a x‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hB_sq : B ^ 2 = ∑ x ∈ S, ‖∑ j ∈ s, f j x‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => ‖f a x‖) (fun x => ‖∑ j ∈ s, f j x‖)
      have hcross : (∑ x ∈ S, ‖f a x‖ * ‖∑ j ∈ s, f j x‖) ≤ A * B := by
        have hAB0 : 0 ≤ A * B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [← hA_sq, ← hB_sq] at hcs
        nlinarith [Finset.sum_nonneg fun x (_ : x ∈ S) => mul_nonneg (norm_nonneg (f a x)) (norm_nonneg (∑ j ∈ s, f j x))]
      have hsq_le : (∑ x ∈ S, ‖f a x + ∑ j ∈ s, f j x‖ ^ 2) ≤ (A + B) ^ 2 := by
        calc _ ≤ ∑ x ∈ S, (‖f a x‖ + ‖∑ j ∈ s, f j x‖) ^ 2 := Finset.sum_le_sum htri
          _ = A ^ 2 + B ^ 2 + 2 * ∑ x ∈ S, ‖f a x‖ * ‖∑ j ∈ s, f j x‖ := by
              rw [hA_sq, hB_sq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ A ^ 2 + B ^ 2 + 2 * (A * B) := by linarith
          _ = (A + B) ^ 2 := by ring
      have hsqrt := (Real.sqrt_le_sqrt hsq_le).trans_eq
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      exact hsqrt.trans (by linarith)

private lemma sum_odd_h_three_pow_eq (B m : ℕ) (hB : 3 ≤ B) :
    (∑ t ∈ Finset.range (2 ^ (B - 2)), ‖hammingSliceMu B m ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 2) =
      (2 ^ (B - 2) : ℝ) * (B.choose m : ℝ) := by
  have hbij := odd_shell_pm_three_pow_bij B hB (fun r => ‖hammingSliceMu B m r‖ ^ 2)
  have hev : (∑ t ∈ Finset.range (2 ^ (B - 2)),
      (‖hammingSliceMu B m ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 2 +
        ‖hammingSliceMu B m (-((3 : ZMod (2 ^ B)) ^ t))‖ ^ 2)) =
      2 * ∑ t ∈ Finset.range (2 ^ (B - 2)), ‖hammingSliceMu B m ((3 : ZMod (2 ^ B)) ^ t)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [hammingSliceMu_neg_norm]; ring
  have hodd := hammingSliceMu_odd_shell_l2_sum_eq B m (by omega : 1 ≤ B)
  have h2B1 : (2 ^ (B - 1) : ℝ) = 2 * (2 ^ (B - 2) : ℝ) := by
    have hnat : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
      have : B - 1 = (B - 2) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    exact_mod_cast hnat
  rw [hbij, hev, h2B1] at hodd
  linarith

/-- **Unconditional Single-Hamming-Slice Coset-Window Bound (`#595`, `96.37%` at `δ = 0.06`):**
For all `2 ≤ k ≤ L_star`, `L_star + 2 ≤ B`, and `m ≤ B`. -/
theorem sum_odd_window_sliceCosetAvg_le_l4_uncond {B L_star k m : ℕ}
    (hk : 2 ≤ k) (hkL : k ≤ L_star) (hLB : L_star + 2 ≤ B) (_hm : m ≤ B) :
    (∑ i ∈ Finset.range (2 ^ (k - 1)), sliceCosetAvg B L_star m (2 * i + 1)) ≤
      (2 ^ (k - 1) : ℝ) * (B.choose m : ℝ) +
        ∑ l ∈ Finset.Icc k L_star,
          (1 / 2 : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ) *
            ∑ j ∈ Finset.Icc 1 (min m (l + 1)),
              ((B - l - 2).choose (m - j) : ℝ) *
                Real.sqrt ((1 / 2 : ℝ) *
                  (1 + (2 * ((j : ℝ) / ((l + 2 : ℕ) : ℝ)) - 1) ^ 4) ^ (l + 1) /
                  (((j : ℝ) / ((l + 2 : ℕ) : ℝ)) ^ j *
                    (1 - (j : ℝ) / ((l + 2 : ℕ) : ℝ)) ^ (l + 2 - j)) ^ 4) := by
  unfold sliceCosetAvg
  have heven : ∀ x : ZMod (2 ^ B), ‖hammingSliceMu B m (-x)‖ ^ 2 = ‖hammingSliceMu B m x‖ ^ 2 :=
    fun x => by rw [hammingSliceMu_neg_norm]
  refine mellin_coset_window_master_le hk hkL hLB (fun x => ‖hammingSliceMu B m x‖ ^ 2) heven
    (fun l u => dirichletEnergyEH B m l u)
    ((2 ^ (k - 1) : ℝ) * (B.choose m : ℝ))
    (fun l => (1 / 2 : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ) *
      ∑ j ∈ Finset.Icc 1 (min m (l + 1)),
        ((B - l - 2).choose (m - j) : ℝ) *
          Real.sqrt ((1 / 2 : ℝ) *
            (1 + (2 * ((j : ℝ) / ((l + 2 : ℕ) : ℝ)) - 1) ^ 4) ^ (l + 1) /
            (((j : ℝ) / ((l + 2 : ℕ) : ℝ)) ^ j *
              (1 - (j : ℝ) / ((l + 2 : ℕ) : ℝ)) ^ (l + 2 - j)) ^ 4))
    (fun _ => by unfold dirichletEnergyEH; rfl)
    (fun l hl u => by
      unfold dirichletEnergyEH
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show u * 2 ^ (L_star - l) * t = (u * t) * 2 ^ (L_star - l) by ring,
        e2Pow_scale_down (Finset.mem_Icc.mp hl).2])
    ?_ ?_
  · have h0 : dirichletEnergyEH B m L_star 0 = (((2 ^ (B - 2) : ℝ) * (B.choose m : ℝ) : ℝ) : ℂ) := by
      unfold dirichletEnergyEH
      simp only [zero_mul, e2Pow, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
        ← Complex.ofReal_sum]
      exact congrArg (fun x : ℝ => (x : ℂ)) (sum_odd_h_three_pow_eq B m (by omega : 3 ≤ B))
    rw [h0, show ((2 ^ (k - 1) : ℕ) : ℂ) = (((2 ^ (k - 1) : ℕ) : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    push_cast; nlinarith [le_refl (2 ^ (B - 2) : ℝ)]
  · intro l hl
    rcases Finset.mem_Icc.mp hl with ⟨hlk, hlL⟩
    have hl1 : 1 ≤ l := by omega
    have hlB : l + 2 ≤ B := by omega
    have hconv_i : ∀ i : ℕ, dirichletEnergyEH B m l (2 * i + 1) =
        ((2 ^ (B - l - 2) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (min m (l + 2) + 1),
            (((B - l - 2).choose (m - j) : ℝ) : ℂ) * e2Pow l ((2 * i + 1) * (m - j)) *
              dirichletEnergyEH (l + 2) j l (2 * i + 1) :=
      fun i => dirichletEnergyEH_eq_binomial_conv B m l (2 * i + 1) hl1 hlB
    have hmink := sqrt_sum_norm_sum_sq_le (Finset.range (2 ^ (l - 1)))
      (Finset.range (min m (l + 2) + 1))
      (fun j i => (((B - l - 2).choose (m - j) : ℝ) : ℂ) * e2Pow l ((2 * i + 1) * (m - j)) *
        dirichletEnergyEH (l + 2) j l (2 * i + 1))
    have hterm_j : ∀ j ∈ Finset.range (min m (l + 2) + 1),
        Real.sqrt (∑ i ∈ Finset.range (2 ^ (l - 1)),
          ‖(((B - l - 2).choose (m - j) : ℝ) : ℂ) * e2Pow l ((2 * i + 1) * (m - j)) *
            dirichletEnergyEH (l + 2) j l (2 * i + 1)‖ ^ 2) =
        ((B - l - 2).choose (m - j) : ℝ) *
          (Real.sqrt (2 ^ (l - 1) : ℝ) * Real.sqrt (s4DiffOddH (l + 2) j)) := by
      intro j _
      have he_norm : ∀ i, ‖e2Pow l ((2 * i + 1) * (m - j))‖ = 1 := fun i => by
        rw [← addCharB_natCast]; exact norm_addCharB l _
      have hs_eq : (∑ i ∈ Finset.range (2 ^ (l - 1)),
          ‖(((B - l - 2).choose (m - j) : ℝ) : ℂ) * e2Pow l ((2 * i + 1) * (m - j)) *
            dirichletEnergyEH (l + 2) j l (2 * i + 1)‖ ^ 2) =
          ((B - l - 2).choose (m - j) : ℝ) ^ 2 *
            ∑ i ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyEH (l + 2) j l (2 * i + 1)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
          he_norm i, mul_one, mul_pow]
      have hdft_h : (∑ i ∈ Finset.range (2 ^ (l - 1)),
          ‖dirichletEnergyEH (l + 2) j l (2 * i + 1)‖ ^ 2) =
          (2 ^ (l - 1) : ℝ) * s4DiffOddH (l + 2) j := by
        unfold dirichletEnergyEH s4DiffOddH
        rw [show l + 2 - 2 = l by omega, show l + 2 - 3 = l - 1 by omega]
        exact sum_odd_shell_dft_diff_sq_eq l hl1
          (fun t => ‖hammingSliceMu (l + 2) j ((3 : ZMod (2 ^ (l + 2))) ^ t)‖ ^ 2)
      rw [hs_eq, hdft_h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
        Real.sqrt_mul (by positivity)]
    have hdrop_corners :
        (∑ j ∈ Finset.range (min m (l + 2) + 1),
          ((B - l - 2).choose (m - j) : ℝ) *
            (Real.sqrt (2 ^ (l - 1) : ℝ) * Real.sqrt (s4DiffOddH (l + 2) j))) ≤
        Real.sqrt (2 ^ (l - 1) : ℝ) *
          ∑ j ∈ Finset.Icc 1 (min m (l + 1)),
            ((B - l - 2).choose (m - j) : ℝ) *
              Real.sqrt ((1 / 2 : ℝ) *
                (1 + (2 * ((j : ℝ) / ((l + 2 : ℕ) : ℝ)) - 1) ^ 4) ^ (l + 1) /
                (((j : ℝ) / ((l + 2 : ℕ) : ℝ)) ^ j *
                  (1 - (j : ℝ) / ((l + 2 : ℕ) : ℝ)) ^ (l + 2 - j)) ^ 4) := by
      have hsub : Finset.Icc 1 (min m (l + 1)) ⊆ Finset.range (min m (l + 2) + 1) := by
        intro j hj; rcases Finset.mem_Icc.mp hj with ⟨_, hj2⟩
        exact Finset.mem_range.mpr (by omega)
      have hzero_out : ∀ j ∈ Finset.range (min m (l + 2) + 1),
          j ∉ Finset.Icc 1 (min m (l + 1)) →
          ((B - l - 2).choose (m - j) : ℝ) *
            (Real.sqrt (2 ^ (l - 1) : ℝ) * Real.sqrt (s4DiffOddH (l + 2) j)) = 0 := by
        intro j hj hnot
        have hj_lt := Finset.mem_range.mp hj
        have hcase : j = 0 ∨ j = l + 2 := by
          simp only [Finset.mem_Icc] at hnot; omega
        rcases hcase with rfl | rfl
        · simp [s4DiffOddH_zero]
        · simp [s4DiffOddH_self]
      rw [← Finset.sum_subset hsub hzero_out, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      have hs4 := s4DiffOddH_le_l4 (by omega : 3 ≤ l + 2) hj1 (by omega : j < l + 2)
      rw [show l + 2 - 1 = l + 1 by omega] at hs4
      calc ((B - l - 2).choose (m - j) : ℝ) *
              (Real.sqrt (2 ^ (l - 1) : ℝ) * Real.sqrt (s4DiffOddH (l + 2) j))
          = Real.sqrt (2 ^ (l - 1) : ℝ) *
              (((B - l - 2).choose (m - j) : ℝ) * Real.sqrt (s4DiffOddH (l + 2) j)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs4) (Nat.cast_nonneg _))
              (Real.sqrt_nonneg _)
    set SumJ : ℝ := ∑ j ∈ Finset.Icc 1 (min m (l + 1)),
      ((B - l - 2).choose (m - j) : ℝ) *
        Real.sqrt ((1 / 2 : ℝ) *
          (1 + (2 * ((j : ℝ) / ((l + 2 : ℕ) : ℝ)) - 1) ^ 4) ^ (l + 1) /
          (((j : ℝ) / ((l + 2 : ℕ) : ℝ)) ^ j *
            (1 - (j : ℝ) / ((l + 2 : ℕ) : ℝ)) ^ (l + 2 - j)) ^ 4)
    have hsqrt_all : Real.sqrt (∑ i ∈ Finset.range (2 ^ (l - 1)),
        ‖dirichletEnergyEH B m l (2 * i + 1)‖ ^ 2) ≤
        (2 : ℝ) ^ (B - l - 2) * Real.sqrt (2 ^ (l - 1) : ℝ) * SumJ := by
      have hconv_s : (∑ i ∈ Finset.range (2 ^ (l - 1)),
          ‖dirichletEnergyEH B m l (2 * i + 1)‖ ^ 2) =
          ((2 : ℝ) ^ (B - l - 2)) ^ 2 *
            ∑ i ∈ Finset.range (2 ^ (l - 1)),
              ‖∑ j ∈ Finset.range (min m (l + 2) + 1),
                (((B - l - 2).choose (m - j) : ℝ) : ℂ) * e2Pow l ((2 * i + 1) * (m - j)) *
                  dirichletEnergyEH (l + 2) j l (2 * i + 1)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hconv_i i, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (B - l - 2)), mul_pow]
      rw [hconv_s, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [Finset.sum_congr rfl hterm_j] at hmink
      calc (2 : ℝ) ^ (B - l - 2) *
              Real.sqrt (∑ i ∈ Finset.range (2 ^ (l - 1)),
                ‖∑ j ∈ Finset.range (min m (l + 2) + 1),
                  (((B - l - 2).choose (m - j) : ℝ) : ℂ) * e2Pow l ((2 * i + 1) * (m - j)) *
                    dirichletEnergyEH (l + 2) j l (2 * i + 1)‖ ^ 2)
          ≤ (2 : ℝ) ^ (B - l - 2) * (Real.sqrt (2 ^ (l - 1) : ℝ) * SumJ) :=
            mul_le_mul_of_nonneg_left (hmink.trans hdrop_corners) (by positivity)
        _ = (2 : ℝ) ^ (B - l - 2) * Real.sqrt (2 ^ (l - 1) : ℝ) * SumJ := by ring
    have h2_match := two_pow_half_match_l4 hl1 hlB
    calc Real.sqrt (∑ i ∈ Finset.range (2 ^ (l - 1)), ‖dirichletEnergyEH B m l (2 * i + 1)‖ ^ 2) *
          Real.sqrt ((2 ^ (l - 1) : ℝ) * (2 ^ (k - 1) : ℝ))
        ≤ ((2 : ℝ) ^ (B - l - 2) * Real.sqrt (2 ^ (l - 1) : ℝ) * SumJ) *
            (Real.sqrt (2 ^ (l - 1) : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]
          exact mul_le_mul_of_nonneg_right hsqrt_all (by positivity)
      _ = ((2 : ℝ) ^ (B - l - 2) * (Real.sqrt (2 ^ (l - 1) : ℝ) * Real.sqrt (2 ^ (l - 1) : ℝ))) *
            (Real.sqrt (2 ^ (k - 1) : ℝ) * SumJ) := by ring
      _ = (2 ^ (B - 2) : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (2 ^ (k - 1) : ℝ) * SumJ) := by
          rw [Real.mul_self_sqrt (by positivity), h2_match]; ring

end

end CollatzAnalytic.SingleSliceBinomialMellinBase

/- APAF Bioinformatics | SingleSliceBinomialMellinBase.lean | Approved | 2026-12-19 -/
