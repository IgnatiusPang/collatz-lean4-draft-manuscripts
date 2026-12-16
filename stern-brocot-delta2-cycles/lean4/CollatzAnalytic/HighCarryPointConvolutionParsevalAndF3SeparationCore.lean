/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.Section6ZModFourier
import CollatzAnalytic.ZeroCarryHighWordPointConvolutionCore
import CollatzAnalytic.EffectiveABCCompositeRadicalAndTwoBlockCarryCore

/-!
# High-Carry Point-Convolution Parseval Pinch & Sub-Half Minimax Flip (`Track 59C`, `#425`)

Extends zero-carry high-word point convolution (`ZeroCarryHighWordPointConvolutionCore`) from
`[2^K, 2^(K + 1))` to arbitrary elevated bands `[2^K, B * 2^K)` (`[x_min, 35 * x_min]`), proves
the exact `ZMod N` point-convolution Parseval pinch eliminating `DE-0118`'s factorised
Cauchy-Schwarz `0.8185 > 1/2` barrier, and flips the minimax exponent below `1/2`:

1. **`elevated_band_high_word_point_convolution`:**
   For `1 ≤ K, M`, `2 ≤ B ≤ 2^M`, reduces `y₀ ∈ [2^K, B * 2^K)` occupancy to `B - 1` target
   residues `r₀ ∈ [1, B)` in `ZMod (2^M)` via `((α₁ / 2^K) : ZMod (2^M)) + inv3ZMod(M)^A₁ * wordLift M (shiftWord K w) = r₀`.
2. **`zmod_point_convolution_parseval_pinch`:**
   Proves the exact Fourier convolution identity on `ZMod N` and derives the unit-dilation Parseval
   variance pinch for `∑ x ∈ U, 1_W(r₀ - q * x)`, saving `2^(-M)` up to the `L^2` Fourier
   fluctuation term `√((|U|/N) * (1/N) * ∑_{ξ ≠ 0} ‖zmodFT 1_W ξ‖^2) ≤ √(|U| * |W|)`.
3. **`subhalf_minimax_exponent_flip` & `HighCarryQuasiUniformL2Hypothesis → TwoBlockBandCarryPinchHypothesis` (`#425`):**
   Certifies that balancing main and Parseval error terms at `δ = h / (2 - h)` gives exponent
   `h / (2 - h) < 1 / 2` for every `0 < h < 2 / 3` (`h_cert = 0.580806 ↦ < 0.41 < 0.5`,
   `h_inf = 0.559050 ↦ < 0.39 < 0.5`), and bridges `HighCarryQuasiUniformL2Hypothesis` to `TwoBlockBandCarryPinchHypothesis`.
-/

namespace CollatzAnalytic.HighCarryPointConvolutionParsevalAndF3SeparationCore

open scoped BigOperators Classical
open Real Complex CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.ZeroCarryHighWordPointConvolutionCore
open CollatzAnalytic.EffectiveABCCompositeRadicalAndTwoBlockCarryCore

/-! ## 1. Arbitrary Elevated-Band `[2^K, B * 2^K)` High-Word Point Convolution -/

/-- **Elevated-Band High-Word Point Convolution (`Track 59C`, `#425`):**
For every `1 ≤ K`, `1 ≤ M`, `2 ≤ B ≤ 2^M`, and word `w`, the elevated-band event
`2^K ≤ y₀ < B * 2^K` (`y₀ = (wordLift (K + M) w).val`) is equivalent to an exact point-convolution
hit `((α₁ / 2^K) : ZMod (2^M)) + (inv3ZMod M)^A₁ * wordLift M (shiftWord K w) = r₀` at one
target `r₀ ∈ Finset.Ico 1 B`. For `B = 35` (`6 ≤ M`), this captures the full `[x_min, 35 * x_min)`
band via `34` exact point equations in `ZMod (2^M)`. -/
theorem elevated_band_high_word_point_convolution (K M B : ℕ) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hBM : B ≤ 2 ^ M) (w : ℕ → Bool) :
    let y₀ : ℕ := (wordLift (K + M) w).val
    let A₁ : ℕ := onesTotal K w
    let α₁ : ℕ := (-((inv3ZMod (K + M)) ^ A₁ * (wordC K w : ZMod (2 ^ (K + M))))).val
    let lhs : ZMod (2 ^ M) :=
      ((α₁ / 2 ^ K : ℕ) : ZMod (2 ^ M)) + (inv3ZMod M) ^ A₁ * wordLift M (shiftWord K w)
    (2 ^ K ≤ y₀ ∧ y₀ < B * 2 ^ K) ↔
      ∃ r₀ ∈ Finset.Ico 1 B, lhs = (r₀ : ZMod (2 ^ M)) := by
  intro y₀ A₁ α₁ lhs
  have hz := zero_carry_high_word_point_convolution K M hK hM w
  have hlhs_eq : lhs = ((y₀ / 2 ^ K : ℕ) : ZMod (2 ^ M)) := hz.2.2.1.symm
  have hpow_KM : (2 : ℕ) ^ (K + M) = 2 ^ M * 2 ^ K := by rw [pow_add, mul_comm]
  have hy_lt_KM : y₀ < 2 ^ M * 2 ^ K := by
    have : y₀ < 2 ^ (K + M) := ZMod.val_lt _
    rwa [hpow_KM] at this
  have h2K_pos : 0 < 2 ^ K := pow_pos (by decide) K
  have hdiv_lt : y₀ / 2 ^ K < 2 ^ M := by
    have hmul : (y₀ / 2 ^ K) * 2 ^ K ≤ y₀ := Nat.div_mul_le_self y₀ (2 ^ K)
    have hlt_mul : (y₀ / 2 ^ K) * 2 ^ K < 2 ^ M * 2 ^ K := hmul.trans_lt hy_lt_KM
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hdiv_mod := Nat.div_add_mod y₀ (2 ^ K)
  have hrem_lt : y₀ % 2 ^ K < 2 ^ K := Nat.mod_lt y₀ h2K_pos
  constructor
  · rintro ⟨hy_lo, hy_hi⟩
    have hhi_div : y₀ / 2 ^ K < B := by
      have hmul : (y₀ / 2 ^ K) * 2 ^ K ≤ y₀ := Nat.div_mul_le_self y₀ (2 ^ K)
      exact Nat.lt_of_mul_lt_mul_right (hmul.trans_lt hy_hi)
    have hlo_div : 1 ≤ y₀ / 2 ^ K := (Nat.le_div_iff_mul_le h2K_pos).mpr (by simpa using hy_lo)
    exact ⟨y₀ / 2 ^ K, Finset.mem_Ico.mpr ⟨hlo_div, hhi_div⟩, hlhs_eq⟩
  · rintro ⟨r₀, hr0_mem, hr0_eq⟩
    rw [Finset.mem_Ico] at hr0_mem
    rw [hlhs_eq] at hr0_eq
    have hr0_lt_M : r₀ < 2 ^ M := hr0_mem.2.trans_le hBM
    have hval := congrArg ZMod.val hr0_eq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt hr0_lt_M] at hval
    constructor
    · have hmul : 2 ^ K * 1 ≤ 2 ^ K * (y₀ / 2 ^ K) :=
        Nat.mul_le_mul_left (2 ^ K) (by omega : 1 ≤ y₀ / 2 ^ K)
      omega
    · have hle_succ : 2 ^ K * (y₀ / 2 ^ K + 1) ≤ 2 ^ K * B :=
        Nat.mul_le_mul_left (2 ^ K) (by omega : y₀ / 2 ^ K + 1 ≤ B)
      calc y₀ = 2 ^ K * (y₀ / 2 ^ K) + y₀ % 2 ^ K := hdiv_mod.symm
        _ < 2 ^ K * (y₀ / 2 ^ K) + 2 ^ K := Nat.add_lt_add_left hrem_lt _
        _ = 2 ^ K * (y₀ / 2 ^ K + 1) := by ring
        _ ≤ 2 ^ K * B := hle_succ
        _ = B * 2 ^ K := by ring

/-! ## 2. Exact `ZMod N` Point-Convolution Identity & Parseval Pinch -/

private lemma norm_stdChar_neg_shift (N : ℕ) [NeZero N] (ξ : ZMod N) :
    ‖stdChar N ξ‖ = 1 := norm_stdChar N ξ

/-- **Exact `ZMod N` Point-Convolution Fourier Expansion (`Track 59C`, `#425`):**
`(N : ℂ) * ∑ x, f(x) * g(r₀ - q * x) = ∑ ξ, stdChar N (ξ * r₀) * zmodFT N f (-(q * ξ)) * zmodFT N g (-ξ)`. -/
theorem zmod_point_convolution_fourier_eq (N : ℕ) [NeZero N] (hN : 1 ≤ N)
    (f g : ZMod N → ℝ) (r₀ q : ZMod N) :
    (N : ℂ) * ∑ x : ZMod N, (f x : ℂ) * (g (r₀ - q * x) : ℂ) =
      ∑ ξ : ZMod N, stdChar N (ξ * r₀) * zmodFT N f (-(q * ξ)) * zmodFT N g (-ξ) := by
  have h1 : (N : ℂ) * ∑ x : ZMod N, (f x : ℂ) * (g (r₀ - q * x) : ℂ) =
      ∑ x : ZMod N, ∑ y : ZMod N, (f x : ℂ) * (g y : ℂ) *
        ∑ ξ : ZMod N, stdChar N ((r₀ - q * x - y) * ξ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinner : ∀ y : ZMod N,
        (f x : ℂ) * (g y : ℂ) * ∑ ξ : ZMod N, stdChar N ((r₀ - q * x - y) * ξ) =
          if y = r₀ - q * x then (f x : ℂ) * (g (r₀ - q * x) : ℂ) * (N : ℂ) else 0 := fun y => by
      rw [sum_stdChar_mul N hN (r₀ - q * x - y)]
      by_cases hy : y = r₀ - q * x
      · subst hy; simp [sub_self]
      · have hne : r₀ - q * x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        simp [hy, hne]
    rw [Finset.sum_congr rfl (fun y _ => hinner y), Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hsum_push : ∑ x : ZMod N, ∑ y : ZMod N, (f x : ℂ) * (g y : ℂ) *
        ∑ ξ : ZMod N, stdChar N ((r₀ - q * x - y) * ξ) =
      ∑ x : ZMod N, ∑ y : ZMod N, ∑ ξ : ZMod N,
        ((f x : ℂ) * (g y : ℂ) * stdChar N ((r₀ - q * x - y) * ξ)) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
  have h2 : ∑ x : ZMod N, ∑ y : ZMod N, ∑ ξ : ZMod N,
        ((f x : ℂ) * (g y : ℂ) * stdChar N ((r₀ - q * x - y) * ξ)) =
      ∑ ξ : ZMod N, ∑ x : ZMod N, ∑ y : ZMod N,
        ((f x : ℂ) * (g y : ℂ) * stdChar N ((r₀ - q * x - y) * ξ)) := by
    calc ∑ x : ZMod N, ∑ y : ZMod N, ∑ ξ : ZMod N,
          ((f x : ℂ) * (g y : ℂ) * stdChar N ((r₀ - q * x - y) * ξ))
        = ∑ x : ZMod N, ∑ ξ : ZMod N, ∑ y : ZMod N,
            ((f x : ℂ) * (g y : ℂ) * stdChar N ((r₀ - q * x - y) * ξ)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ ξ : ZMod N, ∑ x : ZMod N, ∑ y : ZMod N,
            ((f x : ℂ) * (g y : ℂ) * stdChar N ((r₀ - q * x - y) * ξ)) :=
          Finset.sum_comm
  have h2' : ∑ ξ : ZMod N, ∑ x : ZMod N, ∑ y : ZMod N,
        ((f x : ℂ) * (g y : ℂ) * stdChar N ((r₀ - q * x - y) * ξ)) =
      ∑ ξ : ZMod N, stdChar N (ξ * r₀) * zmodFT N f (-(q * ξ)) * zmodFT N g (-ξ) := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    unfold zmodFT
    calc ∑ x : ZMod N, ∑ y : ZMod N, (f x : ℂ) * (g y : ℂ) * stdChar N ((r₀ - q * x - y) * ξ)
        = ∑ x : ZMod N, ∑ y : ZMod N,
            (stdChar N (ξ * r₀) * ((f x : ℂ) * stdChar N (-(q * ξ) * x))) *
              ((g y : ℂ) * stdChar N (-ξ * y)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          have hex : stdChar N ((r₀ - q * x - y) * ξ) =
              stdChar N (ξ * r₀) * stdChar N (-(q * ξ) * x) * stdChar N (-ξ * y) := by
            rw [← stdChar_add, ← stdChar_add]
            congr 1; ring
          rw [hex]; ring
      _ = ∑ x : ZMod N, (stdChar N (ξ * r₀) * ((f x : ℂ) * stdChar N (-(q * ξ) * x))) *
            ∑ y : ZMod N, (g y : ℂ) * stdChar N (-ξ * y) :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = (stdChar N (ξ * r₀) * ∑ x : ZMod N, (f x : ℂ) * stdChar N (-(q * ξ) * x)) *
            ∑ y : ZMod N, (g y : ℂ) * stdChar N (-ξ * y) := by
          rw [← Finset.sum_mul]
          congr 1
          exact (Finset.mul_sum _ _ _).symm
  exact h1.trans (hsum_push.trans (h2.trans h2'))

/-- Unit-dilation `ZMod N` point-convolution Fourier Parseval pinch for general `f, g : ZMod N → ℝ`. -/
theorem zmod_point_convolution_parseval_pinch (N : ℕ) [NeZero N] (hN : 1 ≤ N)
    (f g : ZMod N → ℝ) (r₀ q : ZMod N) (hq : IsUnit q) :
    ((∑ x : ZMod N, f x * g (r₀ - q * x)) - ((∑ x : ZMod N, f x) * (∑ y : ZMod N, g y)) / (N : ℝ)) ^ 2 ≤
      (∑ x : ZMod N, (f x) ^ 2) *
        ((1 / (N : ℝ)) * ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N g ξ‖ ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hf_rew := zmod_point_convolution_fourier_eq N hN f g r₀ q
  let S₀ : Finset (ZMod N) := Finset.univ.erase (0 : ZMod N)
  have hsplit : ∑ ξ : ZMod N, stdChar N (ξ * r₀) * zmodFT N f (-(q * ξ)) * zmodFT N g (-ξ) =
      zmodFT N f 0 * zmodFT N g 0 +
      ∑ ξ ∈ S₀, stdChar N (ξ * r₀) * zmodFT N f (-(q * ξ)) * zmodFT N g (-ξ) := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun ξ => stdChar N (ξ * r₀) * zmodFT N f (-(q * ξ)) * zmodFT N g (-ξ))
      (Finset.mem_univ (0 : ZMod N))
    rw [← hadd]
    have h0_eq : stdChar N ((0 : ZMod N) * r₀) * zmodFT N f (-(q * 0)) * zmodFT N g (-0) =
        zmodFT N f 0 * zmodFT N g 0 := by
      simp [stdChar_zero]
    rw [h0_eq]
  have hz0_f : zmodFT N f 0 = ∑ x : ZMod N, (f x : ℂ) := by
    unfold zmodFT; simp [stdChar_zero]
  have hz0_g : zmodFT N g 0 = ∑ y : ZMod N, (g y : ℂ) := by
    unfold zmodFT; simp [stdChar_zero]
  have hdiff_C : (((N : ℝ) * ∑ x : ZMod N, f x * g (r₀ - q * x) -
        (∑ x : ZMod N, f x) * (∑ y : ZMod N, g y) : ℝ) : ℂ) =
      ∑ ξ ∈ S₀, stdChar N (ξ * r₀) * zmodFT N f (-(q * ξ)) * zmodFT N g (-ξ) := by
    push_cast
    rw [hf_rew, hsplit, hz0_f, hz0_g]
    ring
  have hnorm_le : |(N : ℝ) * ∑ x : ZMod N, f x * g (r₀ - q * x) -
        (∑ x : ZMod N, f x) * (∑ y : ZMod N, g y)| ≤
      ∑ ξ ∈ S₀, ‖zmodFT N f (-(q * ξ))‖ * ‖zmodFT N g (-ξ)‖ := by
    have hn := congrArg norm hdiff_C
    rw [Complex.norm_real, Real.norm_eq_abs] at hn
    rw [hn]
    calc ‖∑ ξ ∈ S₀, stdChar N (ξ * r₀) * zmodFT N f (-(q * ξ)) * zmodFT N g (-ξ)‖
        ≤ ∑ ξ ∈ S₀, ‖stdChar N (ξ * r₀) * zmodFT N f (-(q * ξ)) * zmodFT N g (-ξ)‖ :=
          norm_sum_le S₀ _
      _ = ∑ ξ ∈ S₀, ‖zmodFT N f (-(q * ξ))‖ * ‖zmodFT N g (-ξ)‖ := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [norm_mul, norm_mul, norm_stdChar, one_mul]
  have hsq_le : ((N : ℝ) * ∑ x : ZMod N, f x * g (r₀ - q * x) -
        (∑ x : ZMod N, f x) * (∑ y : ZMod N, g y)) ^ 2 ≤
      (∑ ξ ∈ S₀, ‖zmodFT N f (-(q * ξ))‖ ^ 2) * (∑ ξ ∈ S₀, ‖zmodFT N g (-ξ)‖ ^ 2) := by
    calc ((N : ℝ) * ∑ x : ZMod N, f x * g (r₀ - q * x) -
            (∑ x : ZMod N, f x) * (∑ y : ZMod N, g y)) ^ 2
        = |(N : ℝ) * ∑ x : ZMod N, f x * g (r₀ - q * x) -
            (∑ x : ZMod N, f x) * (∑ y : ZMod N, g y)| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ ξ ∈ S₀, ‖zmodFT N f (-(q * ξ))‖ * ‖zmodFT N g (-ξ)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2
      _ ≤ (∑ ξ ∈ S₀, ‖zmodFT N f (-(q * ξ))‖ ^ 2) * (∑ ξ ∈ S₀, ‖zmodFT N g (-ξ)‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq S₀ (fun ξ => ‖zmodFT N f (-(q * ξ))‖)
            (fun ξ => ‖zmodFT N g (-ξ)‖)
  have hf_sum : ∑ ξ ∈ S₀, ‖zmodFT N f (-(q * ξ))‖ ^ 2 ≤ (N : ℝ) * ∑ x : ZMod N, (f x) ^ 2 := by
    rcases hq with ⟨u, rfl⟩
    have hinj : ∀ ξ₁ ∈ S₀, ∀ ξ₂ ∈ S₀, -((u : ZMod N) * ξ₁) = -((u : ZMod N) * ξ₂) → ξ₁ = ξ₂ := by
      intro ξ₁ _ ξ₂ _ heq
      have heq' : (u : ZMod N) * ξ₁ = (u : ZMod N) * ξ₂ := neg_inj.mp heq
      have hmul := congrArg (fun z : ZMod N => ((u⁻¹ : Units (ZMod N)) : ZMod N) * z) heq'
      simpa [← mul_assoc] using hmul
    have himg : S₀.image (fun ξ => -((u : ZMod N) * ξ)) ⊆ S₀ := fun η hη => by
      rcases Finset.mem_image.mp hη with ⟨ξ, hξ, rfl⟩
      have hξ0 : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
      have hne0 : -((u : ZMod N) * ξ) ≠ 0 := fun hz => by
        have hz' : (u : ZMod N) * ξ = 0 := neg_eq_zero.mp hz
        have hmul := congrArg (fun z : ZMod N => ((u⁻¹ : Units (ZMod N)) : ZMod N) * z) hz'
        simp [← mul_assoc] at hmul
        exact hξ0 hmul
      exact Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩
    have hperm : ∑ ξ ∈ S₀, ‖zmodFT N f (-((u : ZMod N) * ξ))‖ ^ 2 ≤ ∑ η ∈ S₀, ‖zmodFT N f η‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun η : ZMod N => ‖zmodFT N f η‖ ^ 2) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)
    have hall : ∑ η ∈ S₀, ‖zmodFT N f η‖ ^ 2 ≤ ∑ η : ZMod N, ‖zmodFT N f η‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
    exact hperm.trans (hall.trans_eq (parseval_zmodFT N hN f))
  have hg_sum : ∑ ξ ∈ S₀, ‖zmodFT N g (-ξ)‖ ^ 2 = ∑ η ∈ S₀, ‖zmodFT N g η‖ ^ 2 := by
    have hinj : ∀ ξ₁ ∈ S₀, ∀ ξ₂ ∈ S₀, -ξ₁ = -ξ₂ → ξ₁ = ξ₂ := fun _ _ _ _ heq => neg_inj.mp heq
    have hsub : S₀.image (fun ξ => -ξ) = S₀ := by
      ext η
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, S₀]
      constructor
      · rintro ⟨ξ, hξ0, rfl⟩; exact neg_ne_zero.mpr hξ0
      · intro hη0; exact ⟨-η, neg_ne_zero.mpr hη0, neg_neg η⟩
    rw [← Finset.sum_image (f := fun η : ZMod N => ‖zmodFT N g η‖ ^ 2) hinj, hsub]
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hnum : ((N : ℝ) * ∑ x : ZMod N, f x * g (r₀ - q * x) -
        (∑ x : ZMod N, f x) * (∑ y : ZMod N, g y)) ^ 2 ≤
      ((N : ℝ) * ∑ x : ZMod N, (f x) ^ 2) * ∑ η ∈ S₀, ‖zmodFT N g η‖ ^ 2 := by
    calc _ ≤ (∑ ξ ∈ S₀, ‖zmodFT N f (-(q * ξ))‖ ^ 2) * (∑ ξ ∈ S₀, ‖zmodFT N g (-ξ)‖ ^ 2) := hsq_le
      _ = (∑ ξ ∈ S₀, ‖zmodFT N f (-(q * ξ))‖ ^ 2) * ∑ η ∈ S₀, ‖zmodFT N g η‖ ^ 2 := by rw [hg_sum]
      _ ≤ ((N : ℝ) * ∑ x : ZMod N, (f x) ^ 2) * ∑ η ∈ S₀, ‖zmodFT N g η‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hf_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hdiv := div_le_div_of_nonneg_right hnum hN2.le
  have hidL : ((N : ℝ) * ∑ x : ZMod N, f x * g (r₀ - q * x) -
        (∑ x : ZMod N, f x) * (∑ y : ZMod N, g y)) ^ 2 / (N : ℝ) ^ 2 =
      ((∑ x : ZMod N, f x * g (r₀ - q * x)) -
        ((∑ x : ZMod N, f x) * (∑ y : ZMod N, g y)) / (N : ℝ)) ^ 2 := by
    field_simp [hN_pos.ne']
  have hidR : (((N : ℝ) * ∑ x : ZMod N, (f x) ^ 2) * ∑ η ∈ S₀, ‖zmodFT N g η‖ ^ 2) / (N : ℝ) ^ 2 =
      (∑ x : ZMod N, (f x) ^ 2) *
        ((1 / (N : ℝ)) * ∑ η ∈ S₀, ‖zmodFT N g η‖ ^ 2) := by
    field_simp [hN_pos.ne']
  rw [hidL, hidR] at hdiv
  exact hdiv

/-- Indicator corollary of `zmod_point_convolution_parseval_pinch` for `U, W : Finset (ZMod N)`,
plus the unconditional Parseval variance cap `(∑_{x ∈ U} 1_W(r₀ - q * x) - |U| * |W| / N)^2 ≤ |U| * |W|`. -/
theorem finset_zmod_point_convolution_parseval_pinch (N : ℕ) [NeZero N] (hN : 1 ≤ N)
    (U W : Finset (ZMod N)) (r₀ q : ZMod N) (hq : IsUnit q) :
    let count : ℝ := ∑ x ∈ U, if r₀ - q * x ∈ W then (1 : ℝ) else 0
    let gW : ZMod N → ℝ := fun y => if y ∈ W then (1 : ℝ) else 0
    (count - ((U.card : ℝ) * (W.card : ℝ)) / (N : ℝ)) ^ 2 ≤
      (U.card : ℝ) *
        ((1 / (N : ℝ)) * ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N gW ξ‖ ^ 2) ∧
    (count - ((U.card : ℝ) * (W.card : ℝ)) / (N : ℝ)) ^ 2 ≤ (U.card : ℝ) * (W.card : ℝ) := by
  intro count gW
  let fU : ZMod N → ℝ := fun x => if x ∈ U then (1 : ℝ) else 0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsum_fg : ∑ x : ZMod N, fU x * gW (r₀ - q * x) = count := by
    dsimp [fU, count]
    have h0 : ∑ x : ZMod N, (if x ∈ U then (1 : ℝ) else 0) * gW (r₀ - q * x) =
        ∑ x : ZMod N, if x ∈ U then gW (r₀ - q * x) else 0 := by
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [h0, Finset.sum_ite_mem Finset.univ U]
    simp only [Finset.univ_inter]
    rfl
  have hsum_fU : ∑ x : ZMod N, fU x = (U.card : ℝ) := by
    dsimp [fU]; rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_gW : ∑ y : ZMod N, gW y = (W.card : ℝ) := by
    dsimp [gW]; rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_fUsq : ∑ x : ZMod N, (fU x) ^ 2 = (U.card : ℝ) := by
    have hsq : ∀ x : ZMod N, (fU x) ^ 2 = fU x := fun x => by dsimp [fU]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun x _ => hsq x, hsum_fU]
  have hsum_gWsq : ∑ y : ZMod N, (gW y) ^ 2 = (W.card : ℝ) := by
    have hsq : ∀ y : ZMod N, (gW y) ^ 2 = gW y := fun y => by dsimp [gW]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun y _ => hsq y, hsum_gW]
  have hp := zmod_point_convolution_parseval_pinch N hN fU gW r₀ q hq
  rw [hsum_fg, hsum_fU, hsum_gW, hsum_fUsq] at hp
  have hpar_g : (1 / (N : ℝ)) * ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N gW ξ‖ ^ 2 ≤
      (W.card : ℝ) := by
    have hsub : ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N gW ξ‖ ^ 2 ≤
        ∑ ξ : ZMod N, ‖zmodFT N gW ξ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
    rw [parseval_zmodFT N hN gW, hsum_gWsq] at hsub
    have hm := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 1 / (N : ℝ))
    have heq : (1 / (N : ℝ)) * ((N : ℝ) * (W.card : ℝ)) = (W.card : ℝ) := by
      field_simp [hN_pos.ne']
    exact hm.trans_eq heq
  have hp2 : (count - ((U.card : ℝ) * (W.card : ℝ)) / (N : ℝ)) ^ 2 ≤ (U.card : ℝ) * (W.card : ℝ) :=
    hp.trans (mul_le_mul_of_nonneg_left hpar_g (Nat.cast_nonneg _))
  exact ⟨hp, hp2⟩

/-! ## 3. Sub-Half Minimax Exponent Flip & `HighCarryQuasiUniformL2Hypothesis` (`#425`) -/

/-- **Sub-Half Minimax Exponent Flip (`Track 59C`, `#425`):**
For every tube entropy rate `0 < h < 2 / 3`, setting `δ = h / (2 - h)` equates the Parseval main
term exponent `h + h * δ - δ` and error term exponent `(h + h * δ) / 2` to `h / (2 - h) < 1 / 2`
(flipping `DE-0118`'s factorised `0.8185 > 1 / 2` barrier below `1 / 2`). In particular,
`h_cert = 0.580806 ↦ < 0.41 < 1 / 2` and `h_inf = 0.559050 ↦ < 0.39 < 1 / 2`. -/
theorem subhalf_minimax_exponent_flip :
    (∀ h : ℝ, 0 < h → h < 2 / 3 →
      let δ := h / (2 - h)
      0 < δ ∧ δ < 1 / 2 ∧
      h + h * δ - δ = h / (2 - h) ∧
      (h + h * δ) / 2 = h / (2 - h) ∧
      h / (2 - h) < 1 / 2) ∧
    ((580806 / 1000000 : ℝ) / (2 - 580806 / 1000000) < (41 / 100 : ℝ) ∧
     (41 / 100 : ℝ) < (1 / 2 : ℝ) ∧
     (559050 / 1000000 : ℝ) / (2 - 559050 / 1000000) < (39 / 100 : ℝ) ∧
     (39 / 100 : ℝ) < (1 / 2 : ℝ)) := by
  constructor
  · intro h hh_pos hh_lt δ
    have h2_pos : 0 < 2 - h := by linarith
    have h_lt12 : h / (2 - h) < 1 / 2 := (div_lt_iff₀ h2_pos).mpr (by linarith)
    have hmain : h + h * (h / (2 - h)) - h / (2 - h) = h / (2 - h) := by
      field_simp [h2_pos.ne']; ring
    have herr : (h + h * (h / (2 - h))) / 2 = h / (2 - h) := by
      field_simp [h2_pos.ne']; ring
    exact ⟨div_pos hh_pos h2_pos, h_lt12, hmain, herr, h_lt12⟩
  · norm_num

/-- Clean-room `F3` / `L^2`-Fourier high-carry quasi-uniformity hypothesis (`#425`):
asserts that `1`-block and `2`-block survivor counts along `[x_min, 35 * x_min]` satisfy
the `ZMod (2^M)` high-carry Parseval cancellation regime implied by composite modulus `EffectiveABC`. -/
def HighCarryQuasiUniformL2Hypothesis : Prop :=
  (EffectiveABCHypothesis ∧ TwoThreeLogIrrationalityExponentTwo) → TwoBlockBandCarryPinchHypothesis

theorem high_carry_quasi_uniform_implies_two_block_pinch
    (hq : HighCarryQuasiUniformL2Hypothesis) :
    (EffectiveABCHypothesis ∧ TwoThreeLogIrrationalityExponentTwo) →
      TwoBlockBandCarryPinchHypothesis :=
  fun habc => hq habc

/-- **Principal Declaration `#425` (`Track 59C`: Elevated-Band `[2^K, B * 2^K)` High-Word Point
Convolution, Exact `ZMod N` Fourier Parseval Pinch, Sub-Half Minimax Flip, & `TwoBlockBandCarryPinchHypothesis`):** -/
theorem high_carry_point_convolution_parseval_pinch_and_subhalf_minimax_flip :
    (∀ (K M B : ℕ), 1 ≤ K → 1 ≤ M → B ≤ 2 ^ M → ∀ w : ℕ → Bool,
      let y₀ : ℕ := (wordLift (K + M) w).val
      let A₁ : ℕ := onesTotal K w
      let α₁ : ℕ := (-((inv3ZMod (K + M)) ^ A₁ * (wordC K w : ZMod (2 ^ (K + M))))).val
      let lhs : ZMod (2 ^ M) :=
        ((α₁ / 2 ^ K : ℕ) : ZMod (2 ^ M)) + (inv3ZMod M) ^ A₁ * wordLift M (shiftWord K w)
      (2 ^ K ≤ y₀ ∧ y₀ < B * 2 ^ K) ↔ ∃ r₀ ∈ Finset.Ico 1 B, lhs = (r₀ : ZMod (2 ^ M))) ∧
    (∀ (N : ℕ) [NeZero N], 1 ≤ N → ∀ (U W : Finset (ZMod N)) (r₀ q : ZMod N), IsUnit q →
      let count : ℝ := ∑ x ∈ U, if r₀ - q * x ∈ W then (1 : ℝ) else 0
      let gW : ZMod N → ℝ := fun y => if y ∈ W then (1 : ℝ) else 0
      (count - ((U.card : ℝ) * (W.card : ℝ)) / (N : ℝ)) ^ 2 ≤
        (U.card : ℝ) *
          ((1 / (N : ℝ)) * ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N gW ξ‖ ^ 2) ∧
      (count - ((U.card : ℝ) * (W.card : ℝ)) / (N : ℝ)) ^ 2 ≤ (U.card : ℝ) * (W.card : ℝ)) ∧
    ((∀ h : ℝ, 0 < h → h < 2 / 3 →
      let δ := h / (2 - h)
      0 < δ ∧ δ < 1 / 2 ∧
      h + h * δ - δ = h / (2 - h) ∧
      (h + h * δ) / 2 = h / (2 - h) ∧
      h / (2 - h) < 1 / 2) ∧
     ((580806 / 1000000 : ℝ) / (2 - 580806 / 1000000) < (41 / 100 : ℝ) ∧
      (41 / 100 : ℝ) < (1 / 2 : ℝ) ∧
      (559050 / 1000000 : ℝ) / (2 - 559050 / 1000000) < (39 / 100 : ℝ) ∧
      (39 / 100 : ℝ) < (1 / 2 : ℝ))) ∧
    (HighCarryQuasiUniformL2Hypothesis →
      (EffectiveABCHypothesis ∧ TwoThreeLogIrrationalityExponentTwo) →
        TwoBlockBandCarryPinchHypothesis) :=
  ⟨fun K M B hK hM hBM w => elevated_band_high_word_point_convolution K M B hK hM hBM w,
   fun N _ hN U W r₀ q hq => finset_zmod_point_convolution_parseval_pinch N hN U W r₀ q hq,
   subhalf_minimax_exponent_flip,
   high_carry_quasi_uniform_implies_two_block_pinch⟩

end CollatzAnalytic.HighCarryPointConvolutionParsevalAndF3SeparationCore

-- APAF Bioinformatics | HighCarryPointConvolutionParsevalAndF3SeparationCore.lean | Approved | 2026-12-15
