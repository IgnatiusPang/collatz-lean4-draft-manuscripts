/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113ThreeAdicCosetFibrePhysicalInversionAndDiagonalSplitCore

/-!
# `DE-0164` Coset-Fibre Resonant Barrier & 1D Bohr-Progression Reduction (`Track 76A`, `#513`)

Establishes the sharp structural barrier `DE-0164` against `max_{η₁ ≠ 0} I_{U₂}(η₁)` and reduces
`#507`'s nonzero `3`-adic Fejér sum to a 1D Bohr-progression plateau plus `1 / k²` tail:

1. **`DE-0164` Coset-Fibre Resonant Lower Bound (`0` Premises):**
   `de0164_coset_fibre_resonant_lower_bound`: at the Bohr-resonant coset
   `η₁^* = s⁻¹ mod 3^{A₁}`, the single frequency `η^* = s⁻¹ mod 3^{A₁ + A₂}` satisfies
   `F_T(s⁻¹) ≥ (2 * T + 1) / 2` whenever `4 * (2 * T + 1) ≤ 3^{A₁ + A₂}`, forcing
   `((2 * T + 1) / (2 * 3^{A₂})) * ‖zmodFT(3^A) ν₂ s⁻¹‖² ≤ cosetFibreFejerAvg A₁ A₂ T s ν₂ η₁^*`.
2. **Exact 1D Bohr-Progression Plateau + Tail Reduction (`0` Premises):**
   `w113_three_adic_fejer_sum_le_bohr_progression_plateau_and_tail`: re-indexes nonzero `η` via
   `k ↦ ±k * s⁻¹ mod 3^A` (`1 ≤ k ≤ (3^A - 1) / 2`) using evenness and `#509` Lee-distance decay:
   `(2 / 3^A) ∑_{η ≠ 0} ‖ν̂(η)‖² F_T(η) ≤ (4 (2 T + 1) / 3^A) ∑_{k=1}^L ‖ν̂(k s⁻¹)‖²`
   `+ (3^A / (2 T + 1)) ∑_{k=L+1}^{(3^A - 1)/2} ‖ν̂(k s⁻¹)‖² / k²`.
-/

namespace CollatzAnalytic.W113DE0164CosetFibreResonantBarrierAndBohrProgressionReductionCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore
open CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore
open CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore
open CollatzAnalytic.W113ThreeAdicFejerLeeDecayAndHighValuationTailCore
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreCore
open CollatzAnalytic.W113ThreeAdicCosetFibrePhysicalInversionAndDiagonalSplitCore

/-! ## 1. Evenness, Upper Bound, and `DE-0164` Resonant Lower Bound (`0` Premises) -/

/-- Uniform Fejér kernel ceiling `fejerBohrKernel N T s η ≤ 2 * T + 1`. -/
lemma fejerBohrKernel_le_two_T_add_one (N T : ℕ) [NeZero N] (s η : ZMod N) :
    fejerBohrKernel N T s η ≤ 2 * (T : ℝ) + 1 := by
  have hnorm : ‖zmodFT N (fejerStepIndicator N T s) η‖ ≤ 2 * (T : ℝ) + 1 := by
    rw [zmodFT_fejerStepIndicator_eq_geom]
    calc ‖∑ j ∈ Finset.range (2 * T + 1), (stdChar N (η * s)) ^ j‖
        ≤ ∑ j ∈ Finset.range (2 * T + 1), ‖(stdChar N (η * s)) ^ j‖ := norm_sum_le _ _
      _ = ∑ _j ∈ Finset.range (2 * T + 1), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_pow, norm_stdChar, one_pow]
      _ = 2 * (T : ℝ) + 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          push_cast; ring
  have hsq : ‖zmodFT N (fejerStepIndicator N T s) η‖ ^ 2 ≤ (2 * (T : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have h2T1_pos : (0 : ℝ) < 2 * (T : ℝ) + 1 := by positivity
  unfold fejerBohrKernel
  rw [div_le_iff₀ h2T1_pos]
  linarith [hsq, show (2 * (T : ℝ) + 1) ^ 2 = (2 * (T : ℝ) + 1) * (2 * (T : ℝ) + 1) by ring]

/-- Frequency-negation invariance of `fejerBohrKernel`. -/
lemma fejerBohrKernel_neg (N T : ℕ) [NeZero N] (s η : ZMod N) :
    fejerBohrKernel N T s (-η) = fejerBohrKernel N T s η := by
  have hft : zmodFT N (fejerStepIndicator N T s) (-η) =
      star (zmodFT N (fejerStepIndicator N T s) η) := by
    rw [zmodFT_fejerStepIndicator_eq_geom, zmodFT_fejerStepIndicator_eq_geom, neg_mul,
      stdChar_neg_eq_star]
    calc ∑ j ∈ Finset.range (2 * T + 1), (star (stdChar N (η * s))) ^ j
        = ∑ j ∈ Finset.range (2 * T + 1), star ((stdChar N (η * s)) ^ j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← star_pow]
      _ = star (∑ j ∈ Finset.range (2 * T + 1), (stdChar N (η * s)) ^ j) := by
            rw [star_sum]
  unfold fejerBohrKernel
  rw [hft, norm_star]

/-- Frequency-negation invariance of `‖zmodFT N ν η‖²` for real-valued `ν`. -/
lemma norm_zmodFT_neg_sq (N : ℕ) [NeZero N] (ν : ZMod N → ℝ) (η : ZMod N) :
    ‖zmodFT N ν (-η)‖ ^ 2 = ‖zmodFT N ν η‖ ^ 2 := by
  have hft : zmodFT N ν (-η) = star (zmodFT N ν η) := by
    unfold zmodFT
    calc ∑ r : ZMod N, (ν r : ℂ) * stdChar N (-η * r)
        = ∑ r : ZMod N, star ((ν r : ℂ) * stdChar N (η * r)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [neg_mul, stdChar_neg_eq_star, star_mul, Complex.star_def, Complex.conj_ofReal,
              ← Complex.star_def, mul_comm]
      _ = star (∑ r : ZMod N, (ν r : ℂ) * stdChar N (η * r)) := by
            rw [star_sum]
  rw [hft, norm_star]

private lemma zmodFT_fejerStepIndicator_one_re_add_im_ge {N T : ℕ} [NeZero N]
    (hN : 4 * (2 * T + 1) ≤ N) (s s_inv : ZMod N) (hinv : s_inv * s = 1) :
    2 * (T : ℝ) + 1 ≤
      (zmodFT N (fejerStepIndicator N T s) s_inv).re +
        (zmodFT N (fejerStepIndicator N T s) s_inv).im := by
  rw [zmodFT_fejerStepIndicator_eq_geom, hinv]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hstd1 : stdChar N (1 : ZMod N) = Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    unfold stdChar
    have h1val : ((1 : ℕ) : ZMod N).val = 1 % N := ZMod.val_natCast (n := N) 1
    have h1_lt : 1 < N := by omega
    rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by simp, h1val, Nat.mod_eq_of_lt h1_lt]
    push_cast
    congr 1
    ring
  have hpow : ∀ j : ℕ, (stdChar N (1 : ZMod N)) ^ j =
      Complex.exp (((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := fun j => by
    rw [hstd1, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have hsum_re : (∑ j ∈ Finset.range (2 * T + 1), (stdChar N 1) ^ j).re =
      ∑ j ∈ Finset.range (2 * T + 1), Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpow j, Complex.exp_ofReal_mul_I_re]
  have hsum_im : (∑ j ∈ Finset.range (2 * T + 1), (stdChar N 1) ^ j).im =
      ∑ j ∈ Finset.range (2 * T + 1), Real.sin (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpow j, Complex.exp_ofReal_mul_I_im]
  rw [hsum_re, hsum_im, ← Finset.sum_add_distrib]
  calc 2 * (T : ℝ) + 1
      = ∑ _j ∈ Finset.range (2 * T + 1), (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          push_cast; ring
    _ ≤ ∑ j ∈ Finset.range (2 * T + 1),
          (Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) +
            Real.sin (2 * Real.pi * (j : ℝ) / (N : ℝ))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_lt : j < 2 * T + 1 := Finset.mem_range.mp hj
        have h4j : 4 * (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 * j ≤ N)
        have h0 : 0 ≤ 2 * Real.pi * (j : ℝ) / (N : ℝ) := by positivity
        have hpi : 2 * Real.pi * (j : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ hN_pos (by norm_num)]
          nlinarith [Real.pi_pos]
        exact cos_add_sin_ge_one_of_mem_Icc h0 hpi

/-- **Resonant Fejér Peak at `s⁻¹` (`0` Premises, `#513`):**
Whenever `4 * (2 * T + 1) ≤ N` and `s_inv * s = 1`, `fejerBohrKernel N T s s_inv ≥ (2 * T + 1) / 2`. -/
theorem fejerBohrKernel_inv_ge_half_of_quarter {N T : ℕ} [NeZero N]
    (hN : 4 * (2 * T + 1) ≤ N) (s s_inv : ZMod N) (hinv : s_inv * s = 1) :
    (2 * (T : ℝ) + 1) / 2 ≤ fejerBohrKernel N T s s_inv := by
  let z := zmodFT N (fejerStepIndicator N T s) s_inv
  have hsum_ge : 2 * (T : ℝ) + 1 ≤ z.re + z.im :=
    zmodFT_fejerStepIndicator_one_re_add_im_ge hN s s_inv hinv
  have h2T1_pos : (0 : ℝ) < 2 * (T : ℝ) + 1 := by positivity
  have hsq_ge : (2 * (T : ℝ) + 1) ^ 2 ≤ (z.re + z.im) ^ 2 :=
    pow_le_pow_left₀ h2T1_pos.le hsum_ge 2
  have hnorm_sq : (z.re + z.im) ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re - z.im)]
  have hhalf_le : (2 * (T : ℝ) + 1) ^ 2 / 2 ≤ ‖z‖ ^ 2 := by linarith
  unfold fejerBohrKernel
  rw [le_div_iff₀ h2T1_pos]
  linarith [hhalf_le, show ((2 * (T : ℝ) + 1) / 2) * (2 * (T : ℝ) + 1) =
    (2 * (T : ℝ) + 1) ^ 2 / 2 by ring]

/-- **`DE-0164` Coset-Fibre Resonant Barrier (`0` Premises, `#513`):**
At `η₁_star = s⁻¹ mod 3^{A₁}` (`1 ≤ A₁`, `4 * (2 * T + 1) ≤ 3^{A₁ + A₂}`), `η₁_star ≠ 0` and
`cosetFibreFejerAvg A₁ A₂ T s ν₂ η₁_star ≥ ((2 * T + 1) / (2 * 3^{A₂})) * ‖FT ν₂ s⁻¹‖²`,
blocking coset-supremum reduction `max_{η₁ ≠ 0} I_{U₂}(η₁)`. -/
theorem de0164_coset_fibre_resonant_lower_bound (A₁ A₂ T : ℕ) (hA1 : 1 ≤ A₁)
    (hT : 4 * (2 * T + 1) ≤ 3 ^ (A₁ + A₂)) (s s_inv : ZMod (3 ^ (A₁ + A₂)))
    (hinv : s_inv * s = 1) (ν₂ : ZMod (3 ^ (A₁ + A₂)) → ℝ) :
    let η₁_star : ZMod (3 ^ A₁) := (s_inv.val : ZMod (3 ^ A₁))
    η₁_star ≠ 0 ∧
      ((2 * (T : ℝ) + 1) / (2 * (3 : ℝ) ^ A₂)) * ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ s_inv‖ ^ 2 ≤
        cosetFibreFejerAvg A₁ A₂ T s ν₂ η₁_star := by
  intro η₁_star
  have hη1_ne : η₁_star ≠ 0 := by
    intro h0
    have hd3A1 : 3 ^ A₁ ∣ s_inv.val := (ZMod.natCast_eq_zero_iff s_inv.val (3 ^ A₁)).mp h0
    have hd3_sinv : 3 ∣ s_inv.val := (pow_dvd_pow 3 hA1).trans hd3A1
    have hd3_pow : 3 ∣ 3 ^ (A₁ + A₂) := dvd_pow_self 3 (by omega : A₁ + A₂ ≠ 0)
    have hmul_val : ((s_inv.val * s.val : ℕ) : ZMod (3 ^ (A₁ + A₂))) = 1 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hinv
    have hv := congrArg ZMod.val hmul_val
    have h1eq : (1 : ZMod (3 ^ (A₁ + A₂))) = ((1 : ℕ) : ZMod (3 ^ (A₁ + A₂))) := by simp
    rw [ZMod.val_natCast, h1eq, ZMod.val_natCast] at hv
    have h3_ge : 2 ≤ 3 ^ (A₁ + A₂) := by
      have h31 : 3 ^ 1 ≤ 3 ^ (A₁ + A₂) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [Nat.mod_eq_of_lt h3_ge] at hv
    have hd3_prod : 3 ∣ s_inv.val * s.val := dvd_mul_of_dvd_left hd3_sinv s.val
    have hd3_mod : 3 ∣ (s_inv.val * s.val) % 3 ^ (A₁ + A₂) :=
      (Nat.dvd_mod_iff hd3_pow).mpr hd3_prod
    rw [hv] at hd3_mod
    omega
  let η₂_star : ZMod (3 ^ A₂) := ((s_inv.val / 3 ^ A₁ : ℕ) : ZMod (3 ^ A₂))
  have hcos : cosetFreq A₁ A₂ η₁_star η₂_star = s_inv := by
    have h3pos : 0 < 3 ^ A₁ := pow_pos (by decide) A₁
    have hdiv_lt : s_inv.val / 3 ^ A₁ < 3 ^ A₂ := by
      rw [Nat.div_lt_iff_lt_mul h3pos]
      have hlt := ZMod.val_lt s_inv
      simpa [pow_add, mul_comm] using hlt
    have hv1 : η₁_star.val = s_inv.val % 3 ^ A₁ := ZMod.val_natCast (n := 3 ^ A₁) s_inv.val
    have hv2 : η₂_star.val = s_inv.val / 3 ^ A₁ := by
      rw [ZMod.val_natCast (n := 3 ^ A₂) (s_inv.val / 3 ^ A₁), Nat.mod_eq_of_lt hdiv_lt]
    unfold cosetFreq
    rw [hv1, hv2, show s_inv.val % 3 ^ A₁ + 3 ^ A₁ * (s_inv.val / 3 ^ A₁) = s_inv.val by
      linarith [Nat.div_add_mod s_inv.val (3 ^ A₁)]]
    exact ZMod.natCast_zmod_val s_inv
  have hfk_ge := fejerBohrKernel_inv_ge_half_of_quarter hT s s_inv hinv
  have hsingle : ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ s_inv‖ ^ 2 * ((2 * (T : ℝ) + 1) / 2) ≤
      ∑ η₂ : ZMod (3 ^ A₂),
        ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (cosetFreq A₁ A₂ η₁_star η₂)‖ ^ 2 *
          fejerBohrKernel (3 ^ (A₁ + A₂)) T s (cosetFreq A₁ A₂ η₁_star η₂) := by
    have hpt : ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ s_inv‖ ^ 2 * ((2 * (T : ℝ) + 1) / 2) ≤
        ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (cosetFreq A₁ A₂ η₁_star η₂_star)‖ ^ 2 *
          fejerBohrKernel (3 ^ (A₁ + A₂)) T s (cosetFreq A₁ A₂ η₁_star η₂_star) := by
      rw [hcos]
      exact mul_le_mul_of_nonneg_left hfk_ge (sq_nonneg _)
    have hmem := Finset.single_le_sum (f := fun η₂ : ZMod (3 ^ A₂) =>
        ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (cosetFreq A₁ A₂ η₁_star η₂)‖ ^ 2 *
          fejerBohrKernel (3 ^ (A₁ + A₂)) T s (cosetFreq A₁ A₂ η₁_star η₂))
      (fun _ _ => mul_nonneg (sq_nonneg _) (fejerBohrKernel_nonneg _ _ _ _)) (Finset.mem_univ η₂_star)
    exact hpt.trans hmem
  refine ⟨hη1_ne, ?_⟩
  unfold cosetFibreFejerAvg
  have h3A2_pos : (0 : ℝ) < (3 : ℝ) ^ A₂ := by positivity
  calc ((2 * (T : ℝ) + 1) / (2 * (3 : ℝ) ^ A₂)) * ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ s_inv‖ ^ 2
      = (1 / (3 : ℝ) ^ A₂) * (‖zmodFT (3 ^ (A₁ + A₂)) ν₂ s_inv‖ ^ 2 * ((2 * (T : ℝ) + 1) / 2)) := by
          field_simp [h3A2_pos.ne']
    _ ≤ (1 / (3 : ℝ) ^ A₂) * ∑ η₂ : ZMod (3 ^ A₂),
          ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (cosetFreq A₁ A₂ η₁_star η₂)‖ ^ 2 *
            fejerBohrKernel (3 ^ (A₁ + A₂)) T s (cosetFreq A₁ A₂ η₁_star η₂) :=
          mul_le_mul_of_nonneg_left hsingle (by positivity)

/-! ## 2. Exact 1D Bohr-Progression Re-Indexing & Plateau + Tail Cap (`0` Premises) -/

private lemma bohrPair_eq_zero_false (A : ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 ^ A)
    (s_inv s : ZMod (3 ^ A)) (hinv : s_inv * s = 1) (b : Bool) :
    (if b then (k : ZMod (3 ^ A)) else -((k : ZMod (3 ^ A)))) * s_inv ≠ 0 := by
  intro h0
  have hmul : ((if b then (k : ZMod (3 ^ A)) else -((k : ZMod (3 ^ A)))) * s_inv) * s = 0 := by
    rw [h0, zero_mul]
  rw [mul_assoc, hinv, mul_one] at hmul
  have hk0 : (k : ZMod (3 ^ A)) = 0 := by
    cases b
    · exact neg_eq_zero.mp (by simpa using hmul)
    · simpa using hmul
  have hdvd : 3 ^ A ∣ k := (ZMod.natCast_eq_zero_iff k (3 ^ A)).mp hk0
  have hle : 3 ^ A ≤ k := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma bohrPair_injOn (A : ℕ) (N_half : ℕ) (hN_half : 2 * N_half < 3 ^ A)
    (s_inv s : ZMod (3 ^ A)) (hinv : s_inv * s = 1) :
    Set.InjOn (fun p : ℕ × Bool => (if p.2 then (p.1 : ZMod (3 ^ A)) else -((p.1 : ZMod (3 ^ A)))) * s_inv)
      ((Finset.Icc 1 N_half ×ˢ ({true, false} : Finset Bool)) : Set (ℕ × Bool)) := by
  intro ⟨k₁, b₁⟩ h1 ⟨k₂, b₂⟩ h2 heq
  rw [Set.mem_prod, Finset.mem_coe, Finset.mem_Icc] at h1 h2
  dsimp only at h1 h2 heq
  have hk1 := h1.1
  have hk2 := h2.1
  have hmul : ((if b₁ then (k₁ : ZMod (3 ^ A)) else -((k₁ : ZMod (3 ^ A)))) * s_inv) * s =
      ((if b₂ then (k₂ : ZMod (3 ^ A)) else -((k₂ : ZMod (3 ^ A)))) * s_inv) * s := by
    rw [heq]
  rw [mul_assoc, hinv, mul_one, mul_assoc, hinv, mul_one] at hmul
  cases b₁ <;> cases b₂
  · have hmul' : -(k₁ : ZMod (3 ^ A)) = -(k₂ : ZMod (3 ^ A)) := by simpa using hmul
    have hneg : (k₁ : ZMod (3 ^ A)) = (k₂ : ZMod (3 ^ A)) := neg_inj.mp hmul'
    have hv := congrArg ZMod.val hneg
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact Prod.ext hv rfl
  · have hmul' : -(k₁ : ZMod (3 ^ A)) = (k₂ : ZMod (3 ^ A)) := by simpa using hmul
    have hsum0 : ((k₁ + k₂ : ℕ) : ZMod (3 ^ A)) = 0 := by
      push_cast
      linear_combination -hmul'
    have hdvd : 3 ^ A ∣ k₁ + k₂ := (ZMod.natCast_eq_zero_iff (k₁ + k₂) (3 ^ A)).mp hsum0
    have hle : 3 ^ A ≤ k₁ + k₂ := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hmul' : (k₁ : ZMod (3 ^ A)) = -(k₂ : ZMod (3 ^ A)) := by simpa using hmul
    have hsum0 : ((k₁ + k₂ : ℕ) : ZMod (3 ^ A)) = 0 := by
      push_cast
      linear_combination hmul'
    have hdvd : 3 ^ A ∣ k₁ + k₂ := (ZMod.natCast_eq_zero_iff (k₁ + k₂) (3 ^ A)).mp hsum0
    have hle : 3 ^ A ≤ k₁ + k₂ := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hmul' : (k₁ : ZMod (3 ^ A)) = (k₂ : ZMod (3 ^ A)) := by simpa using hmul
    have hv := congrArg ZMod.val hmul'
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact Prod.ext hv rfl

private lemma three_pow_sub_one_div_two_mul_two (A : ℕ) :
    2 * ((3 ^ A - 1) / 2) + 1 = 3 ^ A := by
  have hodd : 3 ^ A % 2 = 1 := by
    induction A with
    | zero => decide
    | succ a ih => rw [pow_succ]; omega
  have hge1 : 1 ≤ 3 ^ A := Nat.one_le_pow A 3 (by decide)
  omega

/-- **Exact 1D Bohr-Progression Symmetry Identity (`0` Premises, `#513`):**
For any real `ν` on `ZMod (3^A)` and unit pair `s_inv * s = 1`,
`∑_{η ≠ 0} ‖FT ν η‖² F_T(η) = 2 * ∑_{k = 1}^{(3^A - 1)/2} ‖FT ν (k s⁻¹)‖² F_T(k s⁻¹)`. -/
theorem sum_ne_zero_zmodFT_mul_fejer_eq_two_mul_bohr (A T : ℕ)
    (s s_inv : ZMod (3 ^ A)) (hinv : s_inv * s = 1) (ν : ZMod (3 ^ A) → ℝ) :
    ∑ η ∈ Finset.univ.erase (0 : ZMod (3 ^ A)),
        ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T s η =
      2 * ∑ k ∈ Finset.Icc (1 : ℕ) ((3 ^ A - 1) / 2),
        ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 *
          fejerBohrKernel (3 ^ A) T s (((k : ℕ) : ZMod (3 ^ A)) * s_inv) := by
  let N_half : ℕ := (3 ^ A - 1) / 2
  have h2N : 2 * N_half + 1 = 3 ^ A := three_pow_sub_one_div_two_mul_two A
  have hN_half_lt : 2 * N_half < 3 ^ A := by omega
  let S_dom : Finset (ℕ × Bool) := Finset.Icc 1 N_half ×ˢ ({true, false} : Finset Bool)
  let f : ℕ × Bool → ZMod (3 ^ A) := fun p =>
    (if p.2 then (p.1 : ZMod (3 ^ A)) else -((p.1 : ZMod (3 ^ A)))) * s_inv
  have hinj : Set.InjOn f (S_dom : Set (ℕ × Bool)) := by
    simpa [f, S_dom] using bohrPair_injOn A N_half hN_half_lt s_inv s hinv
  have hsub : S_dom.image f ⊆ Finset.univ.erase (0 : ZMod (3 ^ A)) := by
    intro η hη
    rcases Finset.mem_image.mp hη with ⟨⟨k, b⟩, hmem, rfl⟩
    have hk := Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1
    exact Finset.mem_erase.mpr ⟨bohrPair_eq_zero_false A k hk.1 (by omega) s_inv s hinv b, Finset.mem_univ _⟩
  have hcard_dom : S_dom.card = 2 * N_half := by
    rw [Finset.card_product, Nat.card_Icc]
    have htf : ({true, false} : Finset Bool).card = 2 := by decide
    rw [htf]; omega
  have hcard_er : (Finset.univ.erase (0 : ZMod (3 ^ A))).card = 2 * N_half := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card (3 ^ A)]
    omega
  have himg_eq : S_dom.image f = Finset.univ.erase (0 : ZMod (3 ^ A)) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinj, hcard_dom, hcard_er]
  rw [← himg_eq, Finset.sum_image (fun a ha b hb heq => hinj ha hb heq)]
  dsimp only [S_dom, f]
  rw [Finset.sum_product]
  have hpair : ∀ k ∈ Finset.Icc (1 : ℕ) N_half,
      (∑ b ∈ ({true, false} : Finset Bool),
        ‖zmodFT (3 ^ A) ν ((if b then (k : ZMod (3 ^ A)) else -((k : ZMod (3 ^ A)))) * s_inv)‖ ^ 2 *
          fejerBohrKernel (3 ^ A) T s ((if b then (k : ZMod (3 ^ A)) else -((k : ZMod (3 ^ A)))) * s_inv)) =
      2 * (‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 *
        fejerBohrKernel (3 ^ A) T s (((k : ℕ) : ZMod (3 ^ A)) * s_inv)) := fun k _ => by
    rw [Finset.sum_pair (by decide : true ≠ false)]
    have hfalse_eq : (if false = true then (k : ZMod (3 ^ A)) else -((k : ZMod (3 ^ A)))) * s_inv =
        -(((k : ℕ) : ZMod (3 ^ A)) * s_inv) := by
      simp [neg_mul]
    rw [hfalse_eq]
    simp only [↓reduceIte]
    rw [norm_zmodFT_neg_sq, fejerBohrKernel_neg]
    ring
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]

/-- **Exact 1D Bohr-Progression Plateau + `1 / k²` Tail Bound (`0` Premises, `#513`):**
For `1 ≤ A`, `1 ≤ L`, `L ≤ (3^A - 1) / 2`, and `s_inv * s = 1`, reduces `#507`'s nonzero `3`-adic
Fejér sum cleanly into a Bohr-progression plateau (`1 ≤ k ≤ L`) plus `1 / k²` tail (`L < k ≤ (3^A - 1) / 2`). -/
theorem w113_three_adic_fejer_sum_le_bohr_progression_plateau_and_tail
    (A T L : ℕ) (_hA : 1 ≤ A) (hL : 1 ≤ L) (hL_half : L ≤ (3 ^ A - 1) / 2)
    (s s_inv : ZMod (3 ^ A)) (hinv : s_inv * s = 1) (ν : ZMod (3 ^ A) → ℝ) :
    (2 / (3 : ℝ) ^ A) * ∑ η ∈ Finset.univ.erase (0 : ZMod (3 ^ A)),
        ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T s η ≤
      (4 * (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A) *
          ∑ k ∈ Finset.Icc (1 : ℕ) L, ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 +
        ((3 : ℝ) ^ A / (2 * (T : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc (L + 1) ((3 ^ A - 1) / 2),
            ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 / (k : ℝ) ^ 2 := by
  let N_half : ℕ := (3 ^ A - 1) / 2
  have h2N : 2 * N_half + 1 = 3 ^ A := three_pow_sub_one_div_two_mul_two A
  rw [sum_ne_zero_zmodFT_mul_fejer_eq_two_mul_bohr A T s s_inv hinv ν]
  have hsplit_set : Finset.Icc (1 : ℕ) N_half = Finset.Icc (1 : ℕ) L ∪ Finset.Icc (L + 1) N_half := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc (1 : ℕ) L) (Finset.Icc (L + 1) N_half) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    rw [Finset.mem_Icc] at h1 h2
    omega
  rw [hsplit_set, Finset.sum_union hdisj]
  have hplat : ∑ k ∈ Finset.Icc (1 : ℕ) L,
      ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 *
        fejerBohrKernel (3 ^ A) T s (((k : ℕ) : ZMod (3 ^ A)) * s_inv) ≤
      (2 * (T : ℝ) + 1) *
        ∑ k ∈ Finset.Icc (1 : ℕ) L, ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm (2 * (T : ℝ) + 1) _]
    exact mul_le_mul_of_nonneg_left (fejerBohrKernel_le_two_T_add_one (3 ^ A) T s _) (sq_nonneg _)
  have htail : ∑ k ∈ Finset.Icc (L + 1) N_half,
      ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 *
        fejerBohrKernel (3 ^ A) T s (((k : ℕ) : ZMod (3 ^ A)) * s_inv) ≤
      (((3 : ℝ) ^ A) ^ 2 / (4 * (2 * (T : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc (L + 1) N_half,
          ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 / (k : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_icc := Finset.mem_Icc.mp hk
    have hprod_eq : ((k : ZMod (3 ^ A)) * s_inv) * s = (k : ZMod (3 ^ A)) := by
      rw [mul_assoc, hinv, mul_one]
    have hne : ((k : ZMod (3 ^ A)) * s_inv) * s ≠ 0 := by
      rw [hprod_eq]
      have hz := bohrPair_eq_zero_false A k (by omega) (by omega) 1 1 (mul_one 1) true
      simpa using hz
    have hlee : zmodLeeDist (3 ^ A) (((k : ZMod (3 ^ A)) * s_inv) * s) = k := by
      rw [hprod_eq]
      unfold zmodLeeDist
      have hk_val : (k : ZMod (3 ^ A)).val = k := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hk_val]
      exact min_eq_left (by omega)
    have hfk := fejerBohrKernel_le_lee_inv_sq (3 ^ A) T s ((k : ZMod (3 ^ A)) * s_inv) hne
    rw [hlee] at hfk
    have hcast : (((3 ^ A : ℕ) : ℝ)) = (3 : ℝ) ^ A := by push_cast; rfl
    rw [hcast] at hfk
    have hstep1 := mul_le_mul_of_nonneg_left hfk (sq_nonneg (‖zmodFT (3 ^ A) ν ((k : ZMod (3 ^ A)) * s_inv)‖))
    have heq : ‖zmodFT (3 ^ A) ν ((k : ZMod (3 ^ A)) * s_inv)‖ ^ 2 *
          (((3 : ℝ) ^ A) ^ 2 / (4 * (2 * (T : ℝ) + 1) * (k : ℝ) ^ 2)) =
        (((3 : ℝ) ^ A) ^ 2 / (4 * (2 * (T : ℝ) + 1))) *
          (‖zmodFT (3 ^ A) ν ((k : ZMod (3 ^ A)) * s_inv)‖ ^ 2 / (k : ℝ) ^ 2) := by
      have hk_pos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk_pos]
    exact hstep1.trans_eq heq
  have h3A_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
  have h2T1_pos : (0 : ℝ) < 2 * (T : ℝ) + 1 := by positivity
  have hcoeff1 : (2 / (3 : ℝ) ^ A) * (2 * (2 * (T : ℝ) + 1)) = 4 * (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A := by
    ring
  have hcoeff2 : (2 / (3 : ℝ) ^ A) * (2 * (((3 : ℝ) ^ A) ^ 2 / (4 * (2 * (T : ℝ) + 1)))) =
      (3 : ℝ) ^ A / (2 * (T : ℝ) + 1) := by
    field_simp [h3A_pos.ne', h2T1_pos.ne']
    ring
  calc (2 / (3 : ℝ) ^ A) * (2 * (∑ k ∈ Finset.Icc (1 : ℕ) L, _ + ∑ k ∈ Finset.Icc (L + 1) N_half, _))
      ≤ (2 / (3 : ℝ) ^ A) * (2 * ((2 * (T : ℝ) + 1) * ∑ k ∈ Finset.Icc (1 : ℕ) L, _ +
          (((3 : ℝ) ^ A) ^ 2 / (4 * (2 * (T : ℝ) + 1))) * ∑ k ∈ Finset.Icc (L + 1) N_half, _)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hplat htail) (by norm_num))
          (by positivity)
    _ = (4 * (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A) * ∑ k ∈ Finset.Icc (1 : ℕ) L, _ +
          ((3 : ℝ) ^ A / (2 * (T : ℝ) + 1)) * ∑ k ∈ Finset.Icc (L + 1) N_half, _ := by
        rw [mul_add, mul_add]
        congr 1
        · ring
        · field_simp [h3A_pos.ne', h2T1_pos.ne']; ring

/-! ## 3. Principal Declaration `#513` (`Track 76A`) -/

/-- **Principal Declaration `#513` (`Track 76A`: `DE-0164` Resonant Barrier & 1D Bohr-Progression Reduction):**
1. Formalises `DE-0164`: `I_{U₂}(s⁻¹ mod 3^{A₁}) ≥ ((2 T + 1) / (2 * 3^{A₂})) ‖FT ν₂ s⁻¹‖²`.
2. Re-indexes `#507`'s nonzero `3`-adic Fejér sum onto the 1D Bohr progression `k s⁻¹ mod 3^A` as a
   plateau (`1 ≤ k ≤ L`) plus `1 / k²` tail (`L < k ≤ (3^A - 1) / 2`). -/
theorem w113_de0164_coset_fibre_resonant_barrier_and_bohr_progression_reduction :
    (∀ (A₁ A₂ T : ℕ), 1 ≤ A₁ → 4 * (2 * T + 1) ≤ 3 ^ (A₁ + A₂) →
      ∀ (s s_inv : ZMod (3 ^ (A₁ + A₂))), s_inv * s = 1 →
      ∀ (ν₂ : ZMod (3 ^ (A₁ + A₂)) → ℝ),
      let η₁_star : ZMod (3 ^ A₁) := (s_inv.val : ZMod (3 ^ A₁))
      η₁_star ≠ 0 ∧
        ((2 * (T : ℝ) + 1) / (2 * (3 : ℝ) ^ A₂)) * ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ s_inv‖ ^ 2 ≤
          cosetFibreFejerAvg A₁ A₂ T s ν₂ η₁_star) ∧
    (∀ (A T L : ℕ), 1 ≤ A → 1 ≤ L → L ≤ (3 ^ A - 1) / 2 →
      ∀ (s s_inv : ZMod (3 ^ A)), s_inv * s = 1 → ∀ (ν : ZMod (3 ^ A) → ℝ),
      (2 / (3 : ℝ) ^ A) * ∑ η ∈ Finset.univ.erase (0 : ZMod (3 ^ A)),
          ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T s η ≤
        (4 * (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A) *
            ∑ k ∈ Finset.Icc (1 : ℕ) L, ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 +
          ((3 : ℝ) ^ A / (2 * (T : ℝ) + 1)) *
            ∑ k ∈ Finset.Icc (L + 1) ((3 ^ A - 1) / 2),
              ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 / (k : ℝ) ^ 2) :=
  ⟨fun A₁ A₂ T hA1 hT s s_inv hinv ν₂ =>
      de0164_coset_fibre_resonant_lower_bound A₁ A₂ T hA1 hT s s_inv hinv ν₂,
   fun A T L hA hL hLh s s_inv hinv ν =>
      w113_three_adic_fejer_sum_le_bohr_progression_plateau_and_tail A T L hA hL hLh s s_inv hinv ν⟩

end CollatzAnalytic.W113DE0164CosetFibreResonantBarrierAndBohrProgressionReductionCore

-- APAF Bioinformatics | W113DE0164CosetFibreResonantBarrierAndBohrProgressionReductionCore.lean | Approved | 2026-12-17
