/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore

/-!
# Non-Negative Fejér-Kernel Spectral Duality & `3`-Adic Bohr Split (`Track 74B`, `#506`)

Transforms Track 74A's shifted-autocorrelation bound over `t ∈ [-T, T]` on `ZMod (3^A)` into
a purely non-negative Parseval expression with a genuine triangular Fejér Bohr kernel:

1. **Exact Non-Negative Fejér-Kernel Spectral Duality (`0` Premises):**
   For any probability measure `ν : ZMod N → ℝ`, step `s : ZMod N`, and window `T : ℕ`,
   convolving `ν` with the symmetric progression indicator `fejerStepIndicator N T s` has
   every shift `t ∈ [-T, T]` occurring at least `T + 1` times, forcing
   `∑_{|t| ≤ T} ⟨ν, T_{t * s} ν⟩ ≤ 2 (2 T + 1) / N + (2 / N) ∑_{η ≠ 0} ‖ν̂(η)‖² * fejerBohrKernel N T s η`
   where `0 ≤ fejerBohrKernel N T s η`.
2. **Exact `O(1 / 2^M)` Zero-Mode & Bohr Minor/Major Split (`0` Premises):**
   When `N = 3^A`, `T = (2 * 3^A) / 2^M`, and `2^M ≤ 3^A`, the zero-mode is at most `10 / 2^M`,
   and splitting nonzero frequencies at any Bohr threshold `δ > 0` bounds the minor-arc sum via
   Parseval by `2 * δ * ∑_r ν(r)²`.
-/

namespace CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore
open CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore

private instance instNeZeroThreePowFBD (n : ℕ) : NeZero (3 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 3) n)⟩

/-! ## 1. Non-Negative Fejér Progression Indicator & Parseval Spectral Duality (`0` Premises) -/

/-- Progression indicator `∑_{j = 0}^{2T} δ_{j * s}` on `ZMod N`. -/
def fejerStepIndicator (N T : ℕ) [NeZero N] (s : ZMod N) (r : ZMod N) : ℝ :=
  ∑ j ∈ Finset.range (2 * T + 1), if ((j : ℕ) : ZMod N) * s = r then (1 : ℝ) else 0

/-- Normalised non-negative Fejér Bohr Fourier kernel `‖FT(fejerStepIndicator) η‖² / (2T + 1)`. -/
noncomputable def fejerBohrKernel (N T : ℕ) [NeZero N] (s : ZMod N) (η : ZMod N) : ℝ :=
  ‖zmodFT N (fejerStepIndicator N T s) η‖ ^ 2 / (2 * (T : ℝ) + 1)

lemma fejerBohrKernel_nonneg (N T : ℕ) [NeZero N] (s η : ZMod N) :
    0 ≤ fejerBohrKernel N T s η := by
  unfold fejerBohrKernel
  positivity

lemma fejerStepIndicator_sum (N T : ℕ) [NeZero N] (s : ZMod N) :
    ∑ r : ZMod N, fejerStepIndicator N T s r = 2 * (T : ℝ) + 1 := by
  unfold fejerStepIndicator
  rw [Finset.sum_comm]
  calc ∑ j ∈ Finset.range (2 * T + 1), ∑ r : ZMod N,
        (if ((j : ℕ) : ZMod N) * s = r then (1 : ℝ) else 0)
      = ∑ _j ∈ Finset.range (2 * T + 1), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_ite_eq Finset.univ (((j : ℕ) : ZMod N) * s) (fun _ => (1 : ℝ))]
          simp
    _ = 2 * (T : ℝ) + 1 := by simp

lemma addGroupConv_fejerStepIndicator_l2_eq (N T : ℕ) [NeZero N]
    (s : ZMod N) (ν : ZMod N → ℝ) :
    ∑ x : ZMod N, addGroupConv ν (fejerStepIndicator N T s) x ^ 2 =
      ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
        ∑ r : ZMod N, ν r * ν (r + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s) := by
  let κ := fejerStepIndicator N T s
  have hconv_exp : ∀ x : ZMod N,
      addGroupConv ν κ x ^ 2 = ∑ y₁ : ZMod N, ∑ y₂ : ZMod N,
        (ν y₁ * ν y₂) * (κ (x - y₁) * κ (x - y₂)) := fun x => by
    unfold addGroupConv
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => by ring
  have hsum_x : ∑ x : ZMod N, addGroupConv ν κ x ^ 2 =
      ∑ y₁ : ZMod N, ∑ y₂ : ZMod N,
        (ν y₁ * ν y₂) * ∑ x : ZMod N, κ (x - y₁) * κ (x - y₂) := by
    simp_rw [hconv_exp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.mul_sum]
  have hκ_pair : ∀ y₁ y₂ : ZMod N,
      ∑ x : ZMod N, κ (x - y₁) * κ (x - y₂) =
        ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
          if y₂ = y₁ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s then (1 : ℝ) else 0 := by
    intro y₁ y₂
    have hmul : ∀ x : ZMod N, κ (x - y₁) * κ (x - y₂) =
        ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
          if ((j₁ : ℕ) : ZMod N) * s = x - y₁ ∧ ((j₂ : ℕ) : ZMod N) * s = x - y₂
          then (1 : ℝ) else 0 := fun x => by
      dsimp [κ, fejerStepIndicator]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => by
        split_ifs <;> simp_all
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    have heq_cond : ∀ x : ZMod N,
        (((j₁ : ℕ) : ZMod N) * s = x - y₁ ∧ ((j₂ : ℕ) : ZMod N) * s = x - y₂) ↔
          (x = y₁ + ((j₁ : ℕ) : ZMod N) * s ∧
            y₂ = y₁ + (((j₁ : ℕ) : ZMod N) - ((j₂ : ℕ) : ZMod N)) * s) := fun x => by
      constructor
      · rintro ⟨h1, h2⟩
        have hx : x = y₁ + ((j₁ : ℕ) : ZMod N) * s := by rw [h1]; ring
        refine ⟨hx, ?_⟩
        linear_combination -h1 + h2
      · rintro ⟨hx, hy⟩
        constructor
        · rw [hx]; ring
        · rw [hx, hy]; ring
    have hif : ∀ x : ZMod N,
        (if x = y₁ + ((j₁ : ℕ) : ZMod N) * s ∧
            y₂ = y₁ + (((j₁ : ℕ) : ZMod N) - ((j₂ : ℕ) : ZMod N)) * s
          then (1 : ℝ) else 0) =
          if y₂ = y₁ + (((j₁ : ℕ) : ZMod N) - ((j₂ : ℕ) : ZMod N)) * s then
            (if x = y₁ + ((j₁ : ℕ) : ZMod N) * s then (1 : ℝ) else 0)
          else 0 := fun x => by
      by_cases hy : y₂ = y₁ + (((j₁ : ℕ) : ZMod N) - ((j₂ : ℕ) : ZMod N)) * s <;> simp [hy]
    have hcast_d : (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) = ((j₁ : ℕ) : ZMod N) - ((j₂ : ℕ) : ZMod N) := by
      push_cast; rfl
    rw [hcast_d]
    calc ∑ x : ZMod N,
          (if ((j₁ : ℕ) : ZMod N) * s = x - y₁ ∧ ((j₂ : ℕ) : ZMod N) * s = x - y₂
            then (1 : ℝ) else 0)
        = ∑ x : ZMod N,
            (if x = y₁ + ((j₁ : ℕ) : ZMod N) * s ∧
                y₂ = y₁ + (((j₁ : ℕ) : ZMod N) - ((j₂ : ℕ) : ZMod N)) * s
              then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact if_congr (heq_cond x) rfl rfl
      _ = ∑ x : ZMod N,
            if y₂ = y₁ + (((j₁ : ℕ) : ZMod N) - ((j₂ : ℕ) : ZMod N)) * s then
              (if x = y₁ + ((j₁ : ℕ) : ZMod N) * s then (1 : ℝ) else 0)
            else 0 := Finset.sum_congr rfl fun x _ => hif x
      _ = if y₂ = y₁ + (((j₁ : ℕ) : ZMod N) - ((j₂ : ℕ) : ZMod N)) * s then (1 : ℝ) else 0 := by
          by_cases hy : y₂ = y₁ + (((j₁ : ℕ) : ZMod N) - ((j₂ : ℕ) : ZMod N)) * s
          · simp [hy]
          · simp [hy]
  rw [hsum_x]
  simp_rw [hκ_pair]
  calc ∑ y₁ : ZMod N, ∑ y₂ : ZMod N,
        (ν y₁ * ν y₂) * ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
          (if y₂ = y₁ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s then (1 : ℝ) else 0)
      = ∑ y₁ : ZMod N, ∑ y₂ : ZMod N,
          ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
            (if y₂ = y₁ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s then ν y₁ * ν y₂ else 0) := by
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => by split_ifs <;> ring
    _ = ∑ y₁ : ZMod N, ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
          ∑ y₂ : ZMod N,
            (if y₂ = y₁ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s then ν y₁ * ν y₂ else 0) := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    _ = ∑ y₁ : ZMod N, ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
          ν y₁ * ν (y₁ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s) := by
        refine Finset.sum_congr rfl fun y₁ _ =>
          Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
        simp
    _ = ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
          ∑ y₁ : ZMod N, ν y₁ * ν (y₁ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm

/-- **Exact Non-Negative Fejér-Kernel Spectral Duality (`0` Premises, `#506`):**
Upper-bounds the symmetric `[-T, T]` shifted autocorrelation by the zero mode `2(2T + 1) / N` plus
a purely non-negative Fejér-weighted Fourier sum over `η ≠ 0`. -/
theorem three_adic_shifted_autocorr_le_fejer_parseval {N : ℕ} [NeZero N] (hN : 1 ≤ N)
    (T : ℕ) (s : ZMod N) (ν : ZMod N → ℝ) (hν_nn : ∀ r, 0 ≤ ν r) (hν_sum : ∑ r, ν r = 1) :
    ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
        ∑ r : ZMod N, ν r * ν (r + (t : ZMod N) * s) ≤
      2 * (2 * (T : ℝ) + 1) / (N : ℝ) +
        (2 / (N : ℝ)) * ∑ η ∈ Finset.univ.erase (0 : ZMod N),
          ‖zmodFT N ν η‖ ^ 2 * fejerBohrKernel N T s η := by
  let shifts : Finset ℤ := Finset.Icc (-(T : ℤ)) (T : ℤ)
  let dom : Finset (ℤ × ℕ) := shifts ×ˢ Finset.range (T + 1)
  let cod : Finset (ℕ × ℕ) := Finset.range (2 * T + 1) ×ˢ Finset.range (2 * T + 1)
  let phi : ℤ × ℕ → ℕ × ℕ := fun p =>
    if 0 ≤ p.1 then (p.2 + p.1.toNat, p.2) else (p.2, p.2 + (-p.1).toNat)
  have hphi_maps : Set.MapsTo phi (dom : Set (ℤ × ℕ)) (cod : Set (ℕ × ℕ)) := fun p hp => by
    have hpf := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    have ht := Finset.mem_Icc.mp hpf.1
    have hj := Finset.mem_range.mp hpf.2
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ?_)
    dsimp [phi]
    split_ifs with h0
    · constructor <;> refine Finset.mem_range.mpr ?_ <;> omega
    · constructor <;> refine Finset.mem_range.mpr ?_ <;> omega
  have hphi_diff : ∀ p : ℤ × ℕ, ((phi p).1 : ℤ) - ((phi p).2 : ℤ) = p.1 := fun p => by
    dsimp [phi]
    split_ifs with h0 <;> omega
  have hphi_inj : Set.InjOn phi (dom : Set (ℤ × ℕ)) := fun p _ q _ heq => by
    have hdiff : p.1 = q.1 := by
      have h := congrArg (fun x : ℕ × ℕ => (x.1 : ℤ) - (x.2 : ℤ)) heq
      simpa [hphi_diff p, hphi_diff q] using h
    have hp2 : p.2 = q.2 := by
      dsimp [phi] at heq
      rw [hdiff] at heq
      split_ifs at heq with h0
      · exact congrArg (Prod.snd : ℕ × ℕ → ℕ) heq
      · exact congrArg (Prod.fst : ℕ × ℕ → ℕ) heq
    exact Prod.ext hdiff hp2
  let f : ℕ × ℕ → ℝ := fun p =>
    ∑ r : ZMod N, ν r * ν (r + (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ZMod N) * s)
  have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ f p := fun _ =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hν_nn r) (hν_nn _)
  have hsum_dom : (T + 1 : ℝ) * ∑ t ∈ shifts, ∑ r : ZMod N, ν r * ν (r + (t : ZMod N) * s) =
      ∑ p ∈ dom, f (phi p) := by
    have hstep : ∑ p ∈ dom, f (phi p) =
        ∑ t ∈ shifts, ∑ _j ∈ Finset.range (T + 1),
          ∑ r : ZMod N, ν r * ν (r + (t : ZMod N) * s) := by
      dsimp [dom]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]
      rw [hphi_diff (t, j)]
    rw [hstep]
    have hinner : ∀ t : ℤ, ∑ _j ∈ Finset.range (T + 1),
          ∑ r : ZMod N, ν r * ν (r + (t : ZMod N) * s) =
        (T + 1 : ℝ) * ∑ r : ZMod N, ν r * ν (r + (t : ZMod N) * s) := fun t => by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; rfl
    simp_rw [hinner, ← Finset.mul_sum]
  have hsum_img_eq : ∑ p ∈ dom, f (phi p) = ∑ q ∈ dom.image phi, f q :=
    (Finset.sum_image (fun x hx y hy heq => hphi_inj hx hy heq)).symm
  have hsub_cod : dom.image phi ⊆ cod := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact Finset.mem_coe.mp (hphi_maps (Finset.mem_coe.mpr hp))
  have hsum_le_cod : ∑ q ∈ dom.image phi, f q ≤ ∑ q ∈ cod, f q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_cod fun q _ _ => hf_nn q
  have hcod_eq : ∑ q ∈ cod, f q =
      ∑ x : ZMod N, addGroupConv ν (fejerStepIndicator N T s) x ^ 2 := by
    rw [addGroupConv_fejerStepIndicator_l2_eq]
    dsimp [cod, f]
    rw [Finset.sum_product]
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have h2T1_pos : (0 : ℝ) < 2 * (T : ℝ) + 1 := by positivity
  have hscale : 1 / ((T : ℝ) + 1) ≤ 2 / (2 * (T : ℝ) + 1) := by
    rw [div_le_div_iff₀ hT1_pos h2T1_pos]
    linarith
  have hauto_nn : 0 ≤ ∑ t ∈ shifts, ∑ r : ZMod N, ν r * ν (r + (t : ZMod N) * s) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hν_nn _) (hν_nn _)
  have hbound_conv : ∑ t ∈ shifts, ∑ r : ZMod N, ν r * ν (r + (t : ZMod N) * s) ≤
      (2 / (2 * (T : ℝ) + 1)) *
        ∑ x : ZMod N, addGroupConv ν (fejerStepIndicator N T s) x ^ 2 := by
    have h1 : (T + 1 : ℝ) * ∑ t ∈ shifts, ∑ r : ZMod N, ν r * ν (r + (t : ZMod N) * s) ≤
        ∑ x : ZMod N, addGroupConv ν (fejerStepIndicator N T s) x ^ 2 := by
      rw [hsum_dom, hsum_img_eq, ← hcod_eq]; exact hsum_le_cod
    have h2 : ∑ t ∈ shifts, ∑ r : ZMod N, ν r * ν (r + (t : ZMod N) * s) ≤
        (1 / ((T : ℝ) + 1)) * ∑ x : ZMod N, addGroupConv ν (fejerStepIndicator N T s) x ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hT1_pos, mul_comm]
      exact h1
    have hconv_nn : 0 ≤ ∑ x : ZMod N, addGroupConv ν (fejerStepIndicator N T s) x ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact h2.trans (mul_le_mul_of_nonneg_right hscale hconv_nn)
  have hplanch := zmod_addGroupConv_plancherel_dc_ac_identity (N := N) hN
    ν (fejerStepIndicator N T s)
  rw [hν_sum, fejerStepIndicator_sum N T s] at hplanch
  rw [hplanch] at hbound_conv
  have hrhs_eq : (2 / (2 * (T : ℝ) + 1)) *
      ((1 / (N : ℝ)) * (1 : ℝ) ^ 2 * (2 * (T : ℝ) + 1) ^ 2 +
        (1 / (N : ℝ)) * ∑ η ∈ Finset.univ.erase (0 : ZMod N),
          ‖zmodFT N ν η‖ ^ 2 * ‖zmodFT N (fejerStepIndicator N T s) η‖ ^ 2) =
      2 * (2 * (T : ℝ) + 1) / (N : ℝ) +
        (2 / (N : ℝ)) * ∑ η ∈ Finset.univ.erase (0 : ZMod N),
          ‖zmodFT N ν η‖ ^ 2 * fejerBohrKernel N T s η := by
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    unfold fejerBohrKernel
    simp_rw [mul_div_assoc', ← Finset.sum_div]
    field_simp [h2T1_pos.ne', hN_ne]
  exact hbound_conv.trans_eq hrhs_eq

/-! ## 2. Exact `O(1 / 2^M)` Zero-Mode & Bohr Minor/Major Split (`0` Premises) -/

/-- Zero-mode cap `2 * (2 * T + 1) / 3^A ≤ 10 / 2^M` whenever `T = (2 * 3^A) / 2^M` and `2^M ≤ 3^A`. -/
theorem fejer_zero_mode_le_ten_div_two_pow_M (A M : ℕ) (h2M_le_3A : 2 ^ M ≤ 3 ^ A) :
    let T_bound : ℕ := (2 * 3 ^ A) / 2 ^ M
    2 * (2 * (T_bound : ℝ) + 1) / (3 : ℝ) ^ A ≤ 10 / (2 : ℝ) ^ M := by
  intro T_bound
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have h3A_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
  have hT_le : (T_bound : ℝ) ≤ 2 * (3 : ℝ) ^ A / (2 : ℝ) ^ M := by
    have hnat : T_bound * 2 ^ M ≤ 2 * 3 ^ A := Nat.div_mul_le_self _ _
    have hR : (T_bound : ℝ) * (2 : ℝ) ^ M ≤ 2 * (3 : ℝ) ^ A := by exact_mod_cast hnat
    exact (le_div_iff₀ h2M_pos).mpr hR
  have h2M_le_3AR : (2 : ℝ) ^ M ≤ (3 : ℝ) ^ A := by exact_mod_cast h2M_le_3A
  have h1_le : (1 : ℝ) ≤ (3 : ℝ) ^ A / (2 : ℝ) ^ M := (one_le_div₀ h2M_pos).mpr h2M_le_3AR
  have hnum : 2 * (2 * (T_bound : ℝ) + 1) ≤ 10 * ((3 : ℝ) ^ A / (2 : ℝ) ^ M) := calc
    2 * (2 * (T_bound : ℝ) + 1) = 4 * (T_bound : ℝ) + 2 * 1 := by ring
    _ ≤ 4 * (2 * (3 : ℝ) ^ A / (2 : ℝ) ^ M) + 2 * ((3 : ℝ) ^ A / (2 : ℝ) ^ M) := by
        linarith only [hT_le, h1_le]
    _ = 10 * ((3 : ℝ) ^ A / (2 : ℝ) ^ M) := by ring
  calc 2 * (2 * (T_bound : ℝ) + 1) / (3 : ℝ) ^ A
      ≤ (10 * ((3 : ℝ) ^ A / (2 : ℝ) ^ M)) / (3 : ℝ) ^ A :=
        div_le_div_of_nonneg_right hnum h3A_pos.le
    _ = 10 / (2 : ℝ) ^ M := by field_simp [h3A_pos.ne', h2M_pos.ne']

/-- **Bohr Minor/Major Arc Split (`0` Premises, `#506`):**
At any threshold `δ > 0`, splits nonzero frequencies into `fejerBohrKernel ≤ δ` (bounded via
Parseval by `2 * δ * ∑ ν²`) and the Bohr major-arc set `B_T(δ) = {η ≠ 0 | δ < fejerBohrKernel}`. -/
theorem fejer_bohr_minor_major_split (K M A : ℕ) (h2M_le_3A : 2 ^ M ≤ 3 ^ A)
    (ν : ZMod (3 ^ A) → ℝ) (hν_nn : ∀ r, 0 ≤ ν r) (hν_sum : ∑ r, ν r = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let T_bound : ℕ := (2 * 3 ^ A) / 2 ^ M
    let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
    let B : Finset (ZMod (3 ^ A)) :=
      (Finset.univ.erase (0 : ZMod (3 ^ A))).filter (fun η => δ < fejerBohrKernel (3 ^ A) T_bound s η)
    ∑ t ∈ Finset.Icc (-(T_bound : ℤ)) (T_bound : ℤ),
        ∑ r : ZMod (3 ^ A), ν r * ν (r + (t : ZMod (3 ^ A)) * s) ≤
      10 / (2 : ℝ) ^ M + 2 * δ * ∑ r : ZMod (3 ^ A), ν r ^ 2 +
        (2 / (3 : ℝ) ^ A) * ∑ η ∈ B,
          ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η := by
  intro T_bound s B
  have h3A_ge1 : 1 ≤ 3 ^ A := Nat.one_le_pow A 3 (by decide)
  have hfejer := three_adic_shifted_autocorr_le_fejer_parseval h3A_ge1 T_bound s ν hν_nn hν_sum
  have hzero := fejer_zero_mode_le_ten_div_two_pow_M A M h2M_le_3A
  dsimp only at hzero
  set T₀ := Finset.univ.erase (0 : ZMod (3 ^ A))
  set B_min := T₀.filter (fun η => ¬ (δ < fejerBohrKernel (3 ^ A) T_bound s η))
  have hpart : T₀ = B ∪ B_min := by
    ext η; simp only [Finset.mem_union, B, B_min, Finset.mem_filter]; tauto
  have hdisj : Disjoint B B_min := Finset.disjoint_left.mpr fun η h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsplit : ∑ η ∈ T₀, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η =
      ∑ η ∈ B, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η +
      ∑ η ∈ B_min, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η := by
    rw [hpart, Finset.sum_union hdisj]
  have hmin_le : ∑ η ∈ B_min, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η ≤
      δ * ((3 : ℝ) ^ A * ∑ r : ZMod (3 ^ A), ν r ^ 2) := by
    have hpt : ∀ η ∈ B_min, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η ≤
        δ * ‖zmodFT (3 ^ A) ν η‖ ^ 2 := fun η hη => by
      have hnot := (Finset.mem_filter.mp hη).2
      have hle : fejerBohrKernel (3 ^ A) T_bound s η ≤ δ := le_of_not_gt hnot
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hsum1 := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum1
    have hsub_univ : ∑ η ∈ B_min, ‖zmodFT (3 ^ A) ν η‖ ^ 2 ≤
        ∑ η : ZMod (3 ^ A), ‖zmodFT (3 ^ A) ν η‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hpars := parseval_zmodFT (3 ^ A) h3A_ge1 ν
    have hpowC : ((3 ^ A : ℕ) : ℝ) = (3 : ℝ) ^ A := by push_cast; rfl
    rw [hpowC] at hpars
    exact hsum1.trans (mul_le_mul_of_nonneg_left (hsub_univ.trans_eq hpars) hδ)
  have h3A_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
  have hcancel : (2 / (3 : ℝ) ^ A) * (δ * ((3 : ℝ) ^ A * ∑ r : ZMod (3 ^ A), ν r ^ 2)) =
      2 * δ * ∑ r : ZMod (3 ^ A), ν r ^ 2 := by
    field_simp [h3A_pos.ne']
  have hcomb : 2 * (2 * (T_bound : ℝ) + 1) / (3 : ℝ) ^ A +
      (2 / (3 : ℝ) ^ A) * ∑ η ∈ T₀, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η ≤
      10 / (2 : ℝ) ^ M + 2 * δ * ∑ r : ZMod (3 ^ A), ν r ^ 2 +
        (2 / (3 : ℝ) ^ A) * ∑ η ∈ B, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η := by
    have hmul_min : (2 / (3 : ℝ) ^ A) *
        ∑ η ∈ B_min, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η ≤
        2 * δ * ∑ r : ZMod (3 ^ A), ν r ^ 2 :=
      (mul_le_mul_of_nonneg_left hmin_le (by positivity)).trans_eq hcancel
    rw [hsplit, mul_add]
    have hrew : 2 * (2 * (T_bound : ℝ) + 1) / (3 : ℝ) ^ A =
        (2 * (2 * (T_bound : ℝ)) + 2 * 1) / (3 : ℝ) ^ A := by ring
    linarith [hzero, hmul_min, hrew]
  have hfejer' : ∑ t ∈ Finset.Icc (-(T_bound : ℤ)) (T_bound : ℤ),
      ∑ r : ZMod (3 ^ A), ν r * ν (r + (t : ZMod (3 ^ A)) * s) ≤
      2 * (2 * (T_bound : ℝ) + 1) / (3 : ℝ) ^ A +
        (2 / (3 : ℝ) ^ A) * ∑ η ∈ T₀, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η := by
    have hpowC : ((3 ^ A : ℕ) : ℝ) = (3 : ℝ) ^ A := by push_cast; rfl
    simpa [hpowC] using hfejer
  exact hfejer'.trans hcomb

/-- **Principal Declaration `#506` (`Track 74B`: Non-Negative Fejér-Kernel Spectral Duality & Bohr Split):** -/
theorem w113_three_adic_fejer_bohr_kernel_duality :
    (∀ (N T : ℕ) [NeZero N] (s η : ZMod N), 0 ≤ fejerBohrKernel N T s η) ∧
    (∀ {N : ℕ} [NeZero N], 1 ≤ N → ∀ (T : ℕ) (s : ZMod N) (ν : ZMod N → ℝ),
      (∀ r, 0 ≤ ν r) → (∑ r, ν r = 1) →
      ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ∑ r : ZMod N, ν r * ν (r + (t : ZMod N) * s) ≤
        2 * (2 * (T : ℝ) + 1) / (N : ℝ) +
          (2 / (N : ℝ)) * ∑ η ∈ Finset.univ.erase (0 : ZMod N),
            ‖zmodFT N ν η‖ ^ 2 * fejerBohrKernel N T s η) ∧
    (∀ (K M A : ℕ), 2 ^ M ≤ 3 ^ A →
      ∀ (ν : ZMod (3 ^ A) → ℝ), (∀ r, 0 ≤ ν r) → (∑ r, ν r = 1) →
      ∀ {δ : ℝ}, 0 ≤ δ →
      let T_bound : ℕ := (2 * 3 ^ A) / 2 ^ M
      let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
      let B : Finset (ZMod (3 ^ A)) :=
        (Finset.univ.erase (0 : ZMod (3 ^ A))).filter (fun η => δ < fejerBohrKernel (3 ^ A) T_bound s η)
      ∑ t ∈ Finset.Icc (-(T_bound : ℤ)) (T_bound : ℤ),
          ∑ r : ZMod (3 ^ A), ν r * ν (r + (t : ZMod (3 ^ A)) * s) ≤
        10 / (2 : ℝ) ^ M + 2 * δ * ∑ r : ZMod (3 ^ A), ν r ^ 2 +
          (2 / (3 : ℝ) ^ A) * ∑ η ∈ B,
            ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η) := by
  refine ⟨fun N T _ s η => fejerBohrKernel_nonneg N T s η,
    fun {N} _ hN T s ν hnn hsum => three_adic_shifted_autocorr_le_fejer_parseval hN T s ν hnn hsum,
    fun K M A h23 ν hnn hsum δ hδ => fejer_bohr_minor_major_split K M A h23 ν hnn hsum hδ⟩

end CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore

-- APAF Bioinformatics | W113ThreeAdicFejerBohrKernelDualityCore.lean | Approved | 2026-12-17
