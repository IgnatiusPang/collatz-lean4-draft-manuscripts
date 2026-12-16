/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113DE0164CosetFibreResonantBarrierAndBohrProgressionReductionCore

/-!
# Bohr-Progression Dyadic Tail Compression & Prefix Plateau Cap (`Track 76B`, `#514`)

Builds directly on Track 76A (`#513`) to compress the `1 / k²` Bohr-progression tail to uniform
prefix-average caps and proves the unconditional `O(A₁ / |U₁|)` prefix plateau cap at the
balanced cut `2^M ≤ 3^{A₁} < 3 * 2^M`:

1. **Abel / Dyadic-Shell Bohr-Tail Compression (`0` Premises):**
   `bohr_progression_dyadic_tail_le`: if `∑_{k=1}^{L'} f k ≤ B * L'` for every `L ≤ L' ≤ N_half`,
   then `∑_{k=L+1}^{N_half} f k / k² ≤ 4 * B / L`, compressing Track 76A's full `#507` nonzero
   `3`-adic Fejér sum unconditionally to `≤ 40 * B` (`bohr_progression_avg_discharges_fejer_sum`).
2. **Unconditional Balanced-Cut Prefix Bohr-Plateau `L²` Cap (`0` Premises):**
   `balanced_cut_prefix_bohr_plateau_l2_cap`: at `2^M ≤ 3^{A₁} < 3 * 2^M` (`2^M ≤ 4 * L`,
   `L < 3^{A₁}`), proves injectivity of `k ↦ k s₁⁻¹ mod 3^{A₁}` on `1 ≤ k ≤ L` and applies `#507`
   Plancherel on `ZMod (3^{A₁})` to bound `(1 / L) ∑_{k=1}^L ‖ν̂₁(k s₁⁻¹)‖² ≤ 48 * A₁ / |U₁|`.
-/

namespace CollatzAnalytic.W113BohrProgressionDyadicShellsAndPrefixPlateauCapCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore
open CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore
open CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore
open CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore
open CollatzAnalytic.W113ThreeAdicFejerLeeDecayAndHighValuationTailCore
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreCore
open CollatzAnalytic.W113DE0164CosetFibreResonantBarrierAndBohrProgressionReductionCore

/-! ## 1. Abel / Dyadic-Shell Tail Compression (`0` Premises) -/

private lemma abel_inv_sq_step_le (f : ℕ → ℝ) (hf_nn : ∀ k, 0 ≤ f k) (L : ℕ) (hL : 1 ≤ L) :
    ∀ m : ℕ,
      ∑ k ∈ Finset.Icc (L + 1) (L + m), f k / (k : ℝ) ^ 2 ≤
        (∑ j ∈ Finset.Icc 1 (L + m), f j) / ((L + m : ℕ) : ℝ) ^ 2 +
          ∑ k ∈ Finset.Ico L (L + m),
            (∑ j ∈ Finset.Icc 1 k, f j) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)
  | 0 => by
      simp only [add_zero]
      have hIcc : Finset.Icc (L + 1) L = ∅ := Finset.Icc_eq_empty (by omega)
      have hIco : Finset.Ico L L = ∅ := Finset.Ico_self L
      rw [hIcc, hIco, Finset.sum_empty, Finset.sum_empty, add_zero]
      exact div_nonneg (Finset.sum_nonneg fun j _ => hf_nn j) (sq_nonneg _)
  | m + 1 => by
      have ih := abel_inv_sq_step_le f hf_nn L hL m
      let n : ℕ := L + m
      let S : ℕ → ℝ := fun t => ∑ j ∈ Finset.Icc 1 t, f j
      have hLmn : L + (m + 1) = n + 1 := by omega
      have hS_split : S (n + 1) = S n + f (n + 1) := by
        dsimp only [S]
        have hsub : Finset.Icc (1 : ℕ) (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n + 1 ∉ Finset.Icc (1 : ℕ) n := by simp
        rw [hsub, Finset.sum_insert hnot, add_comm]
      have hIcc_step : Finset.Icc (L + 1) (n + 1) = insert (n + 1) (Finset.Icc (L + 1) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_icc : n + 1 ∉ Finset.Icc (L + 1) n := by simp
      have hIco_step : Finset.Ico L (n + 1) = insert n (Finset.Ico L n) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot_ico : n ∉ Finset.Ico L n := by simp
      rw [hLmn, hIcc_step, Finset.sum_insert hnot_icc, hIco_step, Finset.sum_insert hnot_ico]
      have hdiff : S (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 +
            S n * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) =
          f (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 + S n / (n : ℝ) ^ 2 := by
        rw [hS_split]
        ring
      have hcomb : f (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 + ∑ k ∈ Finset.Icc (L + 1) n, f k / (k : ℝ) ^ 2 ≤
          f (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 +
            (S n / (n : ℝ) ^ 2 +
              ∑ k ∈ Finset.Ico L n, S k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
        add_le_add (le_refl _) ih
      linarith [hdiff, hcomb]

private lemma inv_sub_succ_telescope (L m : ℕ) (_hL : 1 ≤ L) :
    ∑ k ∈ Finset.Ico L (L + m), (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
      1 / (L : ℝ) - 1 / ((L + m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep : Finset.Ico L (L + (m + 1)) = insert (L + m) (Finset.Ico L (L + m)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hstep, Finset.sum_insert (by simp), ih]
      have hadd : L + (m + 1) = L + m + 1 := by omega
      rw [hadd]
      ring

/-- **Bohr-Progression Tail Compression (`0` Premises, `#514`):**
Under uniform prefix average bounds `∑_{k=1}^{L'} f k ≤ B * L'` (`L ≤ L' ≤ N_half`), proves
`∑_{k = L + 1}^{N_half} f k / k² ≤ 4 * B / L`. -/
theorem bohr_progression_dyadic_tail_le (f : ℕ → ℝ) (hf_nn : ∀ k, 0 ≤ f k)
    (L N_half : ℕ) (hL : 1 ≤ L) (hL_le : L ≤ N_half) {B : ℝ} (hB : 0 ≤ B)
    (havg : ∀ L' ∈ Finset.Icc L N_half, ∑ k ∈ Finset.Icc (1 : ℕ) L', f k ≤ B * (L' : ℝ)) :
    ∑ k ∈ Finset.Icc (L + 1) N_half, f k / (k : ℝ) ^ 2 ≤ 4 * B / (L : ℝ) := by
  let m := N_half - L
  have hm_eq : L + m = N_half := Nat.add_sub_cancel' hL_le
  have habel := abel_inv_sq_step_le f hf_nn L hL m
  rw [hm_eq] at habel
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hN_pos : (0 : ℝ) < (N_half : ℝ) := Nat.cast_pos.mpr (hL.trans hL_le)
  have hS_N : (∑ j ∈ Finset.Icc (1 : ℕ) N_half, f j) / (N_half : ℝ) ^ 2 ≤ B / (L : ℝ) := by
    have hbd := havg N_half (Finset.mem_Icc.mpr ⟨hL_le, le_refl N_half⟩)
    have hL_le_N : (L : ℝ) ≤ (N_half : ℝ) := Nat.cast_le.mpr hL_le
    calc (∑ j ∈ Finset.Icc (1 : ℕ) N_half, f j) / (N_half : ℝ) ^ 2
        ≤ (B * (N_half : ℝ)) / (N_half : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hbd (sq_nonneg _)
      _ = B / (N_half : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ B / (L : ℝ) := div_le_div_of_nonneg_left hB hL_pos hL_le_N
  have hIco_sum : ∑ k ∈ Finset.Ico L N_half,
        (∑ j ∈ Finset.Icc (1 : ℕ) k, f j) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      2 * B / (L : ℝ) := by
    have hpt : ∀ k ∈ Finset.Ico L N_half,
        (∑ j ∈ Finset.Icc (1 : ℕ) k, f j) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
          (2 * B) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := fun k hk => by
      have hk_ico := Finset.mem_Ico.mp hk
      have hk1 : 1 ≤ k := hL.trans hk_ico.1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hdiff_nn : 0 ≤ 1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have hsq : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast
          nlinarith
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) hsq)
      have hSk := havg k (Finset.mem_Icc.mpr ⟨hk_ico.1, hk_ico.2.le⟩)
      have hstep1 : (∑ j ∈ Finset.Icc (1 : ℕ) k, f j) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
          (B * (k : ℝ)) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hSk hdiff_nn
      have hstep2 : (B * (k : ℝ)) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
          (2 * B) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
        have hdiff_num : 2 * (k : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hfrac : (k : ℝ) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
            2 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          have hid1 : (k : ℝ) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) =
              (2 * (k : ℝ) + 1) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
            push_cast; field_simp [hk_pos.ne']; ring
          have hid2 : 2 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
              (2 * ((k + 1 : ℕ) : ℝ)) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
            push_cast; field_simp [hk_pos.ne']; ring
          rw [hid1, hid2]
          exact div_le_div_of_nonneg_right hdiff_num (by positivity)
        have hB_mul := mul_le_mul_of_nonneg_left hfrac hB
        linarith
      exact hstep1.trans hstep2
    have htel := inv_sub_succ_telescope L m hL
    rw [hm_eq] at htel
    calc ∑ k ∈ Finset.Ico L N_half,
          (∑ j ∈ Finset.Icc (1 : ℕ) k, f j) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.Ico L N_half, (2 * B) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (2 * B) * ∑ k ∈ Finset.Ico L N_half, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 * B) * (1 / (L : ℝ) - 1 / (N_half : ℝ)) := by rw [htel]
      _ ≤ (2 * B) * (1 / (L : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [show (0 : ℝ) ≤ 1 / (N_half : ℝ) by positivity]
      _ = 2 * B / (L : ℝ) := by ring
  have h3_le_4 : 3 * B / (L : ℝ) ≤ 4 * B / (L : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hL_pos.le
  have hsum3 : B / (L : ℝ) + 2 * B / (L : ℝ) = 3 * B / (L : ℝ) := by ring
  linarith [habel, hS_N, hIco_sum, hsum3, h3_le_4]

/-- **Uniform Bohr-Progression Cap Discharges `#507`'s Nonzero Fejér Sum (`0` Premises, `#514`):**
When `1 ≤ A`, `2 ≤ M`, `2^M ≤ 3^A`, `T = (2 * 3^A) / 2^M`, and `L = 2^M / 4`, a uniform average
cap `≤ B` across `L ≤ L' ≤ (3^A - 1) / 2` bounds `(2 / 3^A) ∑_{η ≠ 0} ‖ν̂(η)‖² F_T(η) ≤ 40 * B`. -/
theorem bohr_progression_avg_discharges_fejer_sum
    (A M : ℕ) (hA : 1 ≤ A) (hM2 : 2 ≤ M) (h2M_le : 2 ^ M ≤ 3 ^ A)
    (s s_inv : ZMod (3 ^ A)) (hinv : s_inv * s = 1) (ν : ZMod (3 ^ A) → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (havg : ∀ L' ∈ Finset.Icc (2 ^ M / 4 : ℕ) ((3 ^ A - 1) / 2),
      (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 ≤ B) :
    let T := (2 * 3 ^ A) / 2 ^ M
    (2 / (3 : ℝ) ^ A) * ∑ η ∈ Finset.univ.erase (0 : ZMod (3 ^ A)),
        ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T s η ≤
      40 * B := by
  intro T
  let L := 2 ^ M / 4
  have h4_le_2M : 4 ≤ 2 ^ M := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM2
  have h4L_eq : 4 * L = 2 ^ M := by
    have hd4 : 4 ∣ 2 ^ M := by
      have hM_eq : M = (M - 2) + 2 := (Nat.sub_add_cancel hM2).symm
      rw [hM_eq, pow_add]
      exact dvd_mul_left (2 ^ 2) _
    dsimp only [L]
    omega
  have hL1 : 1 ≤ L := by omega
  have h3_odd : 3 ^ A % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
  have h2M_lt : 2 ^ M < 3 ^ A := by
    rcases eq_or_lt_of_le h2M_le with heq | hlt
    · exfalso
      have h2even : 2 ^ M % 2 = 0 := by
        have hM_eq : M = (M - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        rw [hM_eq, pow_add]; omega
      omega
    · exact hlt
  have h4L_lt : 4 * L < 3 ^ A := h4L_eq.symm ▸ h2M_lt
  have hL_half : L ≤ (3 ^ A - 1) / 2 := by omega
  have hred := w113_three_adic_fejer_sum_le_bohr_progression_plateau_and_tail A T L hA hL1 hL_half
    s s_inv hinv ν
  let f : ℕ → ℝ := fun k => ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2
  have hf_nn : ∀ k, 0 ≤ f k := fun _ => sq_nonneg _
  have hsum_le : ∀ L' ∈ Finset.Icc L ((3 ^ A - 1) / 2), ∑ k ∈ Finset.Icc (1 : ℕ) L', f k ≤ B * (L' : ℝ) := by
    intro L' hL'
    have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr (hL1.trans (Finset.mem_Icc.mp hL').1)
    have hraw := havg L' hL'
    rwa [one_div_mul_eq_div, div_le_iff₀ hL'_pos] at hraw
  have hplat_sum : ∑ k ∈ Finset.Icc (1 : ℕ) L, f k ≤ B * (L : ℝ) :=
    hsum_le L (Finset.mem_Icc.mpr ⟨le_refl L, hL_half⟩)
  have htail_sum := bohr_progression_dyadic_tail_le f hf_nn L ((3 ^ A - 1) / 2) hL1 hL_half hB hsum_le
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have h3A_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have h4L_R : 4 * (L : ℝ) = (2 : ℝ) ^ M := by exact_mod_cast h4L_eq
  have hT_le : (T : ℝ) ≤ 2 * (3 : ℝ) ^ A / (2 : ℝ) ^ M := by
    have hnat : T * 2 ^ M ≤ 2 * 3 ^ A := Nat.div_mul_le_self _ _
    have hR : (T : ℝ) * (2 : ℝ) ^ M ≤ 2 * (3 : ℝ) ^ A := by exact_mod_cast hnat
    exact (le_div_iff₀ h2M_pos).mpr hR
  have hT_ge : 2 * (3 : ℝ) ^ A / (2 : ℝ) ^ M - 1 < (T : ℝ) := by
    have hnat : 2 * 3 ^ A < (T + 1) * 2 ^ M := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add (pow_pos (by decide) M)
    have hR : 2 * (3 : ℝ) ^ A < ((T : ℝ) + 1) * (2 : ℝ) ^ M := by exact_mod_cast hnat
    linarith [(div_lt_iff₀ h2M_pos).mpr hR]
  have h2M_le_3AR : (2 : ℝ) ^ M ≤ (3 : ℝ) ^ A := by exact_mod_cast h2M_le
  have h1_le_ratio : (1 : ℝ) ≤ (3 : ℝ) ^ A / (2 : ℝ) ^ M := (one_le_div₀ h2M_pos).mpr h2M_le_3AR
  have hrw2 : 2 * (3 : ℝ) ^ A / (2 : ℝ) ^ M = 2 * ((3 : ℝ) ^ A / (2 : ℝ) ^ M) := mul_div_assoc _ _ _
  have h2T1_le : 2 * (T : ℝ) + 1 ≤ 5 * ((3 : ℝ) ^ A / (2 : ℝ) ^ M) := by linarith [hT_le, h1_le_ratio, hrw2]
  have h2T1_ge : 3 * ((3 : ℝ) ^ A / (2 : ℝ) ^ M) ≤ 2 * (T : ℝ) + 1 := by linarith [hT_ge, h1_le_ratio, hrw2]
  have h2T1_pos : (0 : ℝ) < 2 * (T : ℝ) + 1 := by positivity
  have hplat_term : (4 * (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A) * ∑ k ∈ Finset.Icc (1 : ℕ) L, f k ≤ 5 * B := by
    have hstep1 := mul_le_mul_of_nonneg_left hplat_sum (by positivity : 0 ≤ 4 * (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A)
    have hcoeff : (4 * (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A) * (L : ℝ) ≤ 5 := by
      have hmul : 4 * (2 * (T : ℝ) + 1) * (L : ℝ) ≤ 5 * (3 : ℝ) ^ A := by
        calc 4 * (2 * (T : ℝ) + 1) * (L : ℝ)
            = (2 * (T : ℝ) + 1) * (4 * (L : ℝ)) := by ring
          _ = (2 * (T : ℝ) + 1) * (2 : ℝ) ^ M := by rw [h4L_R]
          _ ≤ (5 * ((3 : ℝ) ^ A / (2 : ℝ) ^ M)) * (2 : ℝ) ^ M := mul_le_mul_of_nonneg_right h2T1_le h2M_pos.le
          _ = 5 * (3 : ℝ) ^ A := by field_simp [h2M_pos.ne']
      rw [div_mul_eq_mul_div, div_le_iff₀ h3A_pos]
      linarith
    have hstep2 : (4 * (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A) * (B * (L : ℝ)) ≤ 5 * B := by
      have hrw : (4 * (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A) * (B * (L : ℝ)) =
          ((4 * (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A) * (L : ℝ)) * B := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right hcoeff hB
    exact hstep1.trans hstep2
  have htail_term : ((3 : ℝ) ^ A / (2 * (T : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc (L + 1) ((3 ^ A - 1) / 2), f k / (k : ℝ) ^ 2 ≤ 6 * B := by
    have hstep1 := mul_le_mul_of_nonneg_left htail_sum (by positivity : 0 ≤ (3 : ℝ) ^ A / (2 * (T : ℝ) + 1))
    have hcoeff : ((3 : ℝ) ^ A / (2 * (T : ℝ) + 1)) * (4 / (L : ℝ)) ≤ 6 := by
      have hdiv : (3 : ℝ) ^ A / (2 * (T : ℝ) + 1) ≤ (2 : ℝ) ^ M / 3 := by
        rw [div_le_div_iff₀ h2T1_pos (by norm_num)]
        have hrw : 3 * (3 : ℝ) ^ A = (3 * ((3 : ℝ) ^ A / (2 : ℝ) ^ M)) * (2 : ℝ) ^ M := by
          field_simp [h2M_pos.ne']
        nlinarith [mul_le_mul_of_nonneg_right h2T1_ge h2M_pos.le]
      have h4L_div : 4 / (L : ℝ) = 16 / (2 : ℝ) ^ M := by
        rw [← h4L_R]; field_simp [hL_pos.ne']; ring
      rw [h4L_div]
      calc ((3 : ℝ) ^ A / (2 * (T : ℝ) + 1)) * (16 / (2 : ℝ) ^ M)
          ≤ ((2 : ℝ) ^ M / 3) * (16 / (2 : ℝ) ^ M) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = 16 / 3 := by field_simp [h2M_pos.ne']
        _ ≤ 6 := by norm_num
    have hstep2 : ((3 : ℝ) ^ A / (2 * (T : ℝ) + 1)) * (4 * B / (L : ℝ)) ≤ 6 * B := by
      have hrw : ((3 : ℝ) ^ A / (2 * (T : ℝ) + 1)) * (4 * B / (L : ℝ)) =
          (((3 : ℝ) ^ A / (2 * (T : ℝ) + 1)) * (4 / (L : ℝ))) * B := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right hcoeff hB
    exact hstep1.trans hstep2
  dsimp only [f] at hplat_term htail_term
  linarith

/-! ## 2. Unconditional Balanced-Cut Prefix Bohr-Plateau `L²` Cap (`0` Premises) -/

/-- **Unconditional Balanced-Cut Prefix Bohr-Plateau `L²` Cap (`0` Premises, `#514`):**
At any balanced prefix cut `2^M ≤ 3^{A₁} < 3 * 2^M` (`2^M ≤ 4 * L`, `L < 3^{A₁}`, `1 ≤ A₁`),
Plancherel on `ZMod (3^{A₁})` + `#507` diagonal cap prove unconditionally:
`(1 / L) * ∑_{k = 1}^{L} ‖FT ν₁ (k * s₁⁻¹)‖² ≤ 48 * A₁ / |U₁|`. -/
theorem balanced_cut_prefix_bohr_plateau_l2_cap
    (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K₁ A₁ M L : ℕ) (hA1 : 1 ≤ A₁) (hL : 1 ≤ L)
    (h3A_lt : 3 ^ A₁ < 3 * 2 ^ M) (h2M_4L : 2 ^ M ≤ 4 * L) (hL_lt : L < 3 ^ A₁)
    (U₁ : Finset (Fin K₁ → Bool)) (hU1_ne : U₁.Nonempty)
    (hU1_sub : U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁)
    (s₁ s_inv₁ : ZMod (3 ^ A₁)) (hinv₁ : s_inv₁ * s₁ = 1) :
    let ν₁ := wordCThreeAdicMeasure K₁ A₁ U₁
    (1 / (L : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L,
        ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2 ≤
      48 * (A₁ : ℝ) / (U₁.card : ℝ) := by
  intro ν₁
  have hinj : Set.InjOn (fun k : ℕ => ((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)
      ((Finset.Icc (1 : ℕ) L : Finset ℕ) : Set ℕ) := by
    intro k₁ hk1 k₂ hk2 heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
    dsimp only at heq
    have hmul : (((k₁ : ℕ) : ZMod (3 ^ A₁)) * s_inv₁) * s₁ =
        (((k₂ : ℕ) : ZMod (3 ^ A₁)) * s_inv₁) * s₁ := by rw [heq]
    rw [mul_assoc, hinv₁, mul_one, mul_assoc, hinv₁, mul_one] at hmul
    have hv := congrArg ZMod.val hmul
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hk1.2.trans_lt hL_lt),
      Nat.mod_eq_of_lt (hk2.2.trans_lt hL_lt)] at hv
  have hsum_sub : ∑ k ∈ Finset.Icc (1 : ℕ) L,
        ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2 ≤
      ∑ η₁ : ZMod (3 ^ A₁), ‖zmodFT (3 ^ A₁) ν₁ η₁‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun η₁ => ‖zmodFT (3 ^ A₁) ν₁ η₁‖ ^ 2) hinj]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have h3A1_ge1 : 1 ≤ 3 ^ A₁ := Nat.one_le_pow A₁ 3 (by decide)
  have hpars := parseval_zmodFT (3 ^ A₁) h3A1_ge1 ν₁
  have hpowC : ((3 ^ A₁ : ℕ) : ℝ) = (3 : ℝ) ^ A₁ := by push_cast; rfl
  rw [hpowC] at hpars
  have hl2_1 := w113_subset_three_adic_l2_le a_base W_strip hW2 K₁ A₁ hA1 U₁ hU1_ne hU1_sub
  have hpars_bd : ∑ η₁ : ZMod (3 ^ A₁), ‖zmodFT (3 ^ A₁) ν₁ η₁‖ ^ 2 ≤
      (3 : ℝ) ^ A₁ * (3 * (A₁ : ℝ) / (U₁.card : ℝ)) := by
    rw [hpars]
    exact mul_le_mul_of_nonneg_left hl2_1 (by positivity)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h3A_12L : (3 : ℝ) ^ A₁ ≤ 12 * (L : ℝ) := by
    exact_mod_cast (by omega : 3 ^ A₁ ≤ 12 * L)
  calc (1 / (L : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L,
        ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2
      ≤ (1 / (L : ℝ)) * ((3 : ℝ) ^ A₁ * (3 * (A₁ : ℝ) / (U₁.card : ℝ))) :=
        mul_le_mul_of_nonneg_left (hsum_sub.trans hpars_bd) (by positivity)
    _ ≤ (1 / (L : ℝ)) * ((12 * (L : ℝ)) * (3 * (A₁ : ℝ) / (U₁.card : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3A_12L (by positivity)) (by positivity)
    _ = 36 * (A₁ : ℝ) / (U₁.card : ℝ) := by field_simp [hL_pos.ne']; ring
    _ ≤ 48 * (A₁ : ℝ) / (U₁.card : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        linarith [show (0 : ℝ) ≤ (A₁ : ℝ) by positivity]

/-! ## 3. Principal Declaration `#514` (`Track 76B`) -/

/-- **Principal Declaration `#514` (`Track 76B`: Dyadic Bohr-Shell Compression & Balanced-Cut Prefix Cap):**
1. Uniform Bohr-progression average bounds `≤ B` across `L ≤ L' ≤ (3^A - 1) / 2` bound
   `#507`'s full nonzero `3`-adic Fejér sum by `40 * B`.
2. At any balanced prefix cut (`3^{A₁} < 3 * 2^M`, `2^M ≤ 4 * L`, `L < 3^{A₁}`), the prefix Bohr
   plateau average obeys `≤ 48 * A₁ / |U₁|` unconditionally. -/
theorem w113_bohr_progression_dyadic_shells_and_prefix_plateau_cap :
    (∀ (A M : ℕ), 1 ≤ A → 2 ≤ M → 2 ^ M ≤ 3 ^ A →
      ∀ (s s_inv : ZMod (3 ^ A)), s_inv * s = 1 → ∀ (ν : ZMod (3 ^ A) → ℝ),
      ∀ {B : ℝ}, 0 ≤ B →
      (∀ L' ∈ Finset.Icc (2 ^ M / 4 : ℕ) ((3 ^ A - 1) / 2),
        (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
          ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 ≤ B) →
      (2 / (3 : ℝ) ^ A) * ∑ η ∈ Finset.univ.erase (0 : ZMod (3 ^ A)),
          ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) ((2 * 3 ^ A) / 2 ^ M) s η ≤
        40 * B) ∧
    (∀ (a_base W_strip : ℝ), W_strip < 2 →
      ∀ (K₁ A₁ M L : ℕ), 1 ≤ A₁ → 1 ≤ L →
      3 ^ A₁ < 3 * 2 ^ M → 2 ^ M ≤ 4 * L → L < 3 ^ A₁ →
      ∀ (U₁ : Finset (Fin K₁ → Bool)), U₁.Nonempty →
      U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁ →
      ∀ (s₁ s_inv₁ : ZMod (3 ^ A₁)), s_inv₁ * s₁ = 1 →
      (1 / (L : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L,
          ‖zmodFT (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)
            (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2 ≤
        48 * (A₁ : ℝ) / (U₁.card : ℝ)) :=
  ⟨fun A M hA hM2 h2M s s_inv hinv ν _ hB havg =>
      bohr_progression_avg_discharges_fejer_sum A M hA hM2 h2M s s_inv hinv ν hB havg,
   fun a_base W_strip hW2 K₁ A₁ M L hA1 hL h3A h2M4 hLlt U₁ hU1_ne hU1_sub s₁ s_inv₁ hinv₁ =>
      balanced_cut_prefix_bohr_plateau_l2_cap a_base W_strip hW2 K₁ A₁ M L hA1 hL h3A h2M4 hLlt
        U₁ hU1_ne hU1_sub s₁ s_inv₁ hinv₁⟩

end CollatzAnalytic.W113BohrProgressionDyadicShellsAndPrefixPlateauCapCore

-- APAF Bioinformatics | W113BohrProgressionDyadicShellsAndPrefixPlateauCapCore.lean | Approved | 2026-12-17
