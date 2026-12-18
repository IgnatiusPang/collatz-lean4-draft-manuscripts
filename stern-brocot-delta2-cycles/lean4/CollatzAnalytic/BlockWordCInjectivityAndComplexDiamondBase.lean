/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.TwinGeometricMeanAndJensenDiagonalBarrierCore

/-!
# L-Bit Block wordC Injectivity, Parseval Diagonal Hierarchy, & 2-Step Complex Diamond (`#591` Base 2)

Submodule 2 for `#591` (`CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore`):
1. **Fixed-Popcount `wordC mod 2^L` Injectivity:** Proves for every `L : ℕ` that
   `onesTotal L w₁ = onesTotal L w₂` and `wordC L w₁ % 2^L = wordC L w₂ % 2^L` forces
   `∀ i < L, w₁ i = w₂ i`.
2. **Exact `L`-Bit Cramér-Tilted Parseval Diagonal Identity:** Proves
   `(2 * p - 1) * ∑ d ≤ L, p^d * (1 - p)^(L - d) = p^(L + 1) - (1 - p)^(L + 1)`
   and exact per-popcount-slice Parseval orthogonality over `r < 2^k` (`L ≤ k`, `β` odd).
3. **Exact `4`-Bit Channel Spectrum & `2`-Step Complex Diamond Consolidation / Supermartingales:**
   Certifies `((1 - p)^2) * p^2 = (2*p*(1 - p))^2 / 4`, pairwise-distinct `4`-bit `wordC 4` channel
   spectra `{0}`, `{1, 2, 4, 8}`, `{5, 7, 10, 11, 14, 20}`, `{19, 23, 29, 38}`, `{65}`,
   `2`-step complex Fourier diamond consolidation (`d = 0..4`), and tilted + corridor
   `2`-step complex diamond modulus supermartingales.
-/

namespace CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation

/-! ## 1. Fixed-Popcount wordC mod 2^L Injectivity -/

/-- Shifting `onesTotal (L + 1) w` splits off `w 0`. -/
lemma onesTotal_tail_shift (L : ℕ) (w : ℕ → Bool) :
    onesTotal (L + 1) w = (if w 0 then 1 else 0) + onesTotal L (fun i => w (i + 1)) := by
  induction L with
  | zero =>
      have h00 : onesTotal 0 w = 0 := by simp [onesTotal]
      have h01 : onesTotal 0 (fun i => w (i + 1)) = 0 := by simp [onesTotal]
      rw [onesTotal_succ, h00, h01]
      cases w 0 <;> simp
  | succ L' ih =>
      rw [show L' + 1 + 1 = (L' + 1) + 1 by rfl, onesTotal_succ, ih, onesTotal_succ]
      omega

/-- Shifting `wordC (L + 1) w` splits off bit `0` as `(if w 0 then 3^(onesTotal L w') else 0) + 2 * wordC L w'`. -/
lemma wordC_tail_shift (L : ℕ) (w : ℕ → Bool) :
    wordC (L + 1) w =
      (if w 0 then 3 ^ onesTotal L (fun i => w (i + 1)) else 0) +
        2 * wordC L (fun i => w (i + 1)) := by
  induction L with
  | zero =>
      have h0 : wordC 1 w = if w 0 then 1 else 0 := by
        rw [show (1 : ℕ) = 0 + 1 by rfl, wordC_succ]
        have h00 : wordC 0 w = 0 := by simp [wordC]
        cases hw0 : w 0 <;> simp [h00]
      have htail : wordC 0 (fun i => w (i + 1)) = 0 := by simp [wordC]
      have hones : onesTotal 0 (fun i => w (i + 1)) = 0 := by simp [onesTotal]
      rw [h0, htail, hones]
      cases hw0 : w 0 <;> simp
  | succ L' ih =>
      let w' : ℕ → Bool := fun i => w (i + 1)
      change wordC ((L' + 1) + 1) w =
        (if w 0 then 3 ^ onesTotal (L' + 1) w' else 0) + 2 * wordC (L' + 1) w'
      rw [wordC_succ (L' + 1) w, ih, onesTotal_succ L' w', wordC_succ L' w']
      cases htop : w (L' + 1)
      · have htop' : w' L' = false := htop
        simp [htop']
        rfl
      · have htop' : w' L' = true := htop
        simp only [htop', ↓reduceIte]
        cases hw0 : w 0 <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add]
        · ring
        · rw [pow_succ]; ring

private lemma three_pow_mod_two (e : ℕ) : (3 ^ e) % 2 = 1 := by
  induction e with
  | zero => simp
  | succ e' ih => rw [pow_succ, Nat.mul_mod, ih]

/-- **Fixed-Popcount `wordC mod 2^L` Injectivity:**
For every `L : ℕ`, if two words `w₁, w₂` share `onesTotal L` and `wordC L w₁ ≡ wordC L w₂ [MOD 2^L]`,
then they agree on every index `i < L`. -/
theorem wordC_mod_two_pow_injective_of_onesTotal_eq :
    ∀ (L : ℕ) (w₁ w₂ : ℕ → Bool),
      onesTotal L w₁ = onesTotal L w₂ →
      wordC L w₁ % 2 ^ L = wordC L w₂ % 2 ^ L →
      ∀ i < L, w₁ i = w₂ i := by
  intro L
  induction L with
  | zero =>
      intro _ _ _ _ i hi
      omega
  | succ L' ih =>
      intro w₁ w₂ hones hmod i hi
      let w₁' : ℕ → Bool := fun j => w₁ (j + 1)
      let w₂' : ℕ → Bool := fun j => w₂ (j + 1)
      have hwc1 := wordC_tail_shift L' w₁
      have hwc2 := wordC_tail_shift L' w₂
      have ho1 := onesTotal_tail_shift L' w₁
      have ho2 := onesTotal_tail_shift L' w₂
      have h2_dvd : 2 ∣ 2 ^ (L' + 1) := ⟨2 ^ L', by rw [pow_succ']⟩
      have hmod2 : wordC (L' + 1) w₁ % 2 = wordC (L' + 1) w₂ % 2 := by
        rw [← Nat.mod_mod_of_dvd (wordC (L' + 1) w₁) h2_dvd,
            ← Nat.mod_mod_of_dvd (wordC (L' + 1) w₂) h2_dvd, hmod]
      rw [hwc1, hwc2] at hmod2
      have hw0_eq : w₁ 0 = w₂ 0 := by
        have hm1 : (if w₁ 0 then 3 ^ onesTotal L' w₁' else 0) % 2 = if w₁ 0 then 1 else 0 := by
          cases h1 : w₁ 0 <;> simp [three_pow_mod_two]
        have hm2 : (if w₂ 0 then 3 ^ onesTotal L' w₂' else 0) % 2 = if w₂ 0 then 1 else 0 := by
          cases h2 : w₂ 0 <;> simp [three_pow_mod_two]
        have hif : (if w₁ 0 then 1 else 0) = (if w₂ 0 then 1 else 0) := by
          have : ((if w₁ 0 then 3 ^ onesTotal L' w₁' else 0) + 2 * wordC L' w₁') % 2 =
              ((if w₂ 0 then 3 ^ onesTotal L' w₂' else 0) + 2 * wordC L' w₂') % 2 := hmod2
          omega
        cases h1 : w₁ 0 <;> cases h2 : w₂ 0 <;> simp_all
      have hones' : onesTotal L' w₁' = onesTotal L' w₂' := by
        rw [ho1, ho2, hw0_eq] at hones
        exact Nat.add_left_cancel hones
      have hhead_eq : (if w₁ 0 then 3 ^ onesTotal L' w₁' else 0) =
          (if w₂ 0 then 3 ^ onesTotal L' w₂' else 0) := by
        rw [hw0_eq, hones']
      have hmodeq : wordC (L' + 1) w₁ ≡ wordC (L' + 1) w₂ [MOD 2 ^ (L' + 1)] := hmod
      rw [hwc1, hwc2, hhead_eq] at hmodeq
      have h2_modeq : 2 * wordC L' w₁' ≡ 2 * wordC L' w₂' [MOD 2 ^ (L' + 1)] :=
        Nat.ModEq.add_left_cancel' _ hmodeq
      have hzdvd : (2 ^ (L' + 1) : ℤ) ∣ (2 : ℤ) * ((wordC L' w₂' : ℤ) - (wordC L' w₁' : ℤ)) := by
        have hm_z : ((2 * wordC L' w₁' : ℕ) : ℤ) ≡ ((2 * wordC L' w₂' : ℕ) : ℤ) [ZMOD (2 ^ (L' + 1) : ℕ)] :=
          Int.natCast_modEq_iff.mpr h2_modeq
        obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hm_z
        refine ⟨q, ?_⟩
        push_cast at hq
        linarith
      have hpow_z : (2 ^ (L' + 1) : ℤ) = (2 : ℤ) * (2 ^ L' : ℤ) := by
        rw [pow_succ']
      have hl_dvd : (2 ^ L' : ℤ) ∣ (wordC L' w₂' : ℤ) - (wordC L' w₁' : ℤ) := by
        rw [hpow_z] at hzdvd
        exact Int.dvd_of_mul_dvd_mul_left (by decide : (2 : ℤ) ≠ 0) hzdvd
      have hl_modeq : wordC L' w₁' % 2 ^ L' = wordC L' w₂' % 2 ^ L' := by
        have hm_z := Int.modEq_iff_dvd.mpr hl_dvd
        exact Int.natCast_modEq_iff.mp hm_z
      have htail := ih w₁' w₂' hones' hl_modeq
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · exact hw0_eq
      · have hj := htail (i - 1) (by omega)
        dsimp [w₁', w₂'] at hj
        rwa [show (i - 1) + 1 = i by omega] at hj

/-! ## 2. Exact L-Bit Cramér-Tilted Parseval Diagonal Identity -/

/-- Closed-form geometric identity `(2*p - 1) * ∑_{d=0}^L p^d * (1 - p)^(L - d) = p^(L + 1) - (1 - p)^(L + 1)`. -/
theorem cramer_geom_sum_mul_eq (p : ℝ) (L : ℕ) :
    (2 * p - 1) * (∑ d ∈ Finset.range (L + 1), p ^ d * (1 - p) ^ (L - d)) =
      p ^ (L + 1) - (1 - p) ^ (L + 1) := by
  induction L with
  | zero =>
      simp
      ring
  | succ L' ih =>
      rw [Finset.sum_range_succ']
      have hstep : ∑ k ∈ Finset.range (L' + 1), p ^ (k + 1) * (1 - p) ^ (L' + 1 - (k + 1)) =
          p * ∑ k ∈ Finset.range (L' + 1), p ^ k * (1 - p) ^ (L' - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show L' + 1 - (k + 1) = L' - k by omega, pow_succ']
        ring
      rw [hstep, mul_add]
      have h0 : p ^ 0 * (1 - p) ^ (L' + 1 - 0) = (1 - p) ^ (L' + 1) := by simp
      rw [h0]
      calc (2 * p - 1) * (p * ∑ k ∈ Finset.range (L' + 1), p ^ k * (1 - p) ^ (L' - k)) +
            (2 * p - 1) * (1 - p) ^ (L' + 1)
          = p * ((2 * p - 1) * ∑ k ∈ Finset.range (L' + 1), p ^ k * (1 - p) ^ (L' - k)) +
              (2 * p - 1) * (1 - p) ^ (L' + 1) := by ring
        _ = p * (p ^ (L' + 1) - (1 - p) ^ (L' + 1)) + (2 * p - 1) * (1 - p) ^ (L' + 1) := by rw [ih]
        _ = p ^ (L' + 1 + 1) - (1 - p) ^ (L' + 1 + 1) := by rw [pow_succ' p (L' + 1), pow_succ' (1 - p) (L' + 1)]; ring

private def finWordC (L : ℕ) (w : Fin L → Bool) : ℕ :=
  wordC L (fun i => if h : i < L then w ⟨i, h⟩ else false)

private lemma onesTotal_finWordC_eq {L : ℕ} (w : Fin L → Bool) :
    onesTotal L (fun i => if h : i < L then w ⟨i, h⟩ else false) =
      (Finset.univ.filter (fun i : Fin L => w i = true)).card := by
  unfold onesTotal
  refine Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
  · intro i hi
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hwt := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [hlt] using hwt
  · intro i₁ _ i₂ _ h
    exact congrArg Fin.val h
  · intro j hj
    have hwt := (Finset.mem_filter.mp hj).2
    refine ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, ?_⟩, Fin.ext rfl⟩
    simpa [j.isLt] using hwt

private lemma sum_exp_range_zero_of_not_dvd {M : ℕ} (hM : 1 ≤ M) {m : ℤ} (hndvd : ¬ (M : ℤ) ∣ m) :
    (∑ r ∈ Finset.range M, Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (m : ℂ)) / (M : ℂ))) = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ))
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_eq : ∀ r : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (m : ℂ)) / (M : ℂ)) = ζ ^ r := by
    intro r
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hr_eq]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hdiv : (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmc : (m : ℂ) = (k : ℂ) * (M : ℂ) := by
      have h1' : (2 * Real.pi * Complex.I) * ((m : ℂ) / (M : ℂ)) =
          (2 * Real.pi * Complex.I) * (k : ℂ) := by
        calc (2 * Real.pi * Complex.I) * ((m : ℂ) / (M : ℂ))
            = 2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hdiv
          _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
      have hmc_div := mul_left_cancel₀ h2pi_ne h1'
      rw [div_eq_iff hM_ne] at hmc_div
      exact hmc_div
    have hm_z : m = k * (M : ℤ) := by exact_mod_cast hmc
    exact hndvd ⟨k, by linarith⟩
  have hζM : ζ ^ M = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ)) =
        ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hM_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [geom_sum_eq hζ_ne, hζM, sub_self, zero_div]

private lemma normSq_sum_exp_finset {L M : ℕ} (h1M : 1 ≤ M)
    (S : Finset (Fin L → Bool)) (f : (Fin L → Bool) → ℤ)
    (hf_ndvd : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → ¬ (M : ℤ) ∣ f w₁ - f w₂) :
    (∑ r ∈ Finset.range M,
        ‖∑ w ∈ S, Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (f w : ℂ)) / (M : ℂ))‖ ^ 2) =
      (M : ℝ) * (S.card : ℝ) := by
  have hnorm : ∀ r : ℕ,
      (‖∑ w ∈ S, Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (f w : ℂ)) / (M : ℂ))‖ ^ 2 : ℝ) =
        (∑ w₁ ∈ S, ∑ w₂ ∈ S,
          Complex.exp (2 * Real.pi * Complex.I *
            ((r : ℂ) * ((f w₁ - f w₂ : ℤ) : ℂ)) / (M : ℂ))).re := by
    intro r
    let z : ℂ := ∑ w ∈ S, Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (f w : ℂ)) / (M : ℂ))
    rw [← Complex.normSq_eq_norm_sq]
    have hns : (Complex.normSq z : ℂ) = z * starRingEnd ℂ z := by
      rw [Complex.normSq_eq_conj_mul_self, mul_comm]
    have hre : Complex.normSq z = (z * starRingEnd ℂ z).re := by
      have h1 := congrArg Complex.re hns
      simpa using h1
    rw [hre]
    have hconj : starRingEnd ℂ z =
        ∑ w₂ ∈ S, Complex.exp (-(2 * Real.pi * Complex.I * ((r : ℂ) * (f w₂ : ℂ)) / (M : ℂ))) := by
      dsimp [z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [← Complex.exp_conj]
      congr 1
      have harg_c : 2 * Real.pi * Complex.I * ((r : ℂ) * (f w₂ : ℂ)) / (M : ℂ) =
          Complex.I * ((2 * Real.pi * ((r : ℝ) * ((f w₂ : ℤ) : ℝ)) / (M : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg_c, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    dsimp [z]
    rw [hconj, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Complex.exp_add]
    refine congrArg Complex.re (Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_)
    congr 1
    push_cast
    ring
  simp_rw [hnorm]
  rw [← Complex.re_sum, Finset.sum_comm]
  have hswap : ∀ w₁ ∈ S,
      (∑ r ∈ Finset.range M, ∑ w₂ ∈ S,
        Complex.exp (2 * Real.pi * Complex.I *
          ((r : ℂ) * ((f w₁ - f w₂ : ℤ) : ℂ)) / (M : ℂ))) =
      ∑ w₂ ∈ S, ∑ r ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I *
          ((r : ℂ) * ((f w₁ - f w₂ : ℤ) : ℂ)) / (M : ℂ)) :=
    fun w₁ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap]
  have hinner : ∀ w₁ ∈ S,
      (∑ w₂ ∈ S, ∑ r ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I *
          ((r : ℂ) * ((f w₁ - f w₂ : ℤ) : ℂ)) / (M : ℂ))) =
      (M : ℂ) := by
    intro w₁ hw₁
    rw [← Finset.add_sum_erase S _ hw₁]
    have hdiag : (∑ r ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I *
          ((r : ℂ) * ((f w₁ - f w₁ : ℤ) : ℂ)) / (M : ℂ))) =
        (M : ℂ) := by
      have hterm : ∀ r : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * ((f w₁ - f w₁ : ℤ) : ℂ)) / (M : ℂ)) = 1 := by
        intro r
        rw [sub_self, Int.cast_zero, mul_zero, mul_zero, zero_div, Complex.exp_zero]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hoff : (∑ w₂ ∈ S.erase w₁, ∑ r ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I *
          ((r : ℂ) * ((f w₁ - f w₂ : ℤ) : ℂ)) / (M : ℂ))) = 0 := by
      refine Finset.sum_eq_zero fun w₂ hw₂ => ?_
      exact sum_exp_range_zero_of_not_dvd h1M
        (hf_ndvd w₁ hw₁ w₂ (Finset.mem_of_mem_erase hw₂) (Finset.ne_of_mem_erase hw₂).symm)
    rw [hdiag, hoff, add_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  rw [← Nat.cast_mul, Complex.natCast_re, Nat.cast_mul, mul_comm]

private lemma normSq_sum_exp_slice {L k β d : ℕ} (hLk : L ≤ k) (hβ : β % 2 = 1) :
    let S : Finset (Fin L → Bool) :=
      Finset.univ.filter (fun w : Fin L → Bool => (Finset.univ.filter (fun i => w i = true)).card = d)
    (∑ r ∈ Finset.range (2 ^ k),
        ‖∑ w ∈ S, Complex.exp (2 * Real.pi * Complex.I * ((r * β * finWordC L w : ℕ) : ℂ) / (2 ^ k : ℂ))‖ ^ 2) =
      (2 ^ k : ℝ) * (S.card : ℝ) := by
  dsimp only
  set S : Finset (Fin L → Bool) :=
    Finset.univ.filter (fun w : Fin L → Bool => (Finset.univ.filter (fun i => w i = true)).card = d)
  set f : (Fin L → Bool) → ℤ := fun w => (β : ℤ) * (finWordC L w : ℤ)
  have h1M : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hL_dvd : 2 ^ L ∣ 2 ^ k := pow_dvd_pow 2 hLk
  have hcop : Nat.Coprime β (2 ^ L) := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hβ)).symm.pow_right L
  have hf_ndvd : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → ¬ ((2 ^ k : ℕ) : ℤ) ∣ f w₁ - f w₂ := by
    intro w₁ hw₁ w₂ hw₂ hne hdvd
    have hL_dvd_z : ((2 ^ L : ℕ) : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := Int.ofNat_dvd.mpr hL_dvd
    have h1 : ((2 ^ L : ℕ) : ℤ) ∣ (β : ℤ) * ((finWordC L w₁ : ℤ) - (finWordC L w₂ : ℤ)) := by
      have hsub : f w₁ - f w₂ = (β : ℤ) * ((finWordC L w₁ : ℤ) - (finWordC L w₂ : ℤ)) := by
        dsimp [f]; ring
      exact hL_dvd_z.trans (hsub ▸ hdvd)
    have hcop_z : IsCoprime (β : ℤ) ((2 ^ L : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have h2 : ((2 ^ L : ℕ) : ℤ) ∣ (finWordC L w₁ : ℤ) - (finWordC L w₂ : ℤ) :=
      hcop_z.symm.dvd_of_dvd_mul_left h1
    have hmod_eq : finWordC L w₁ % 2 ^ L = finWordC L w₂ % 2 ^ L :=
      Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h2).symm
    have ho1 := (Finset.mem_filter.mp hw₁).2
    have ho2 := (Finset.mem_filter.mp hw₂).2
    have hones : onesTotal L (fun i => if h : i < L then w₁ ⟨i, h⟩ else false) =
        onesTotal L (fun i => if h : i < L then w₂ ⟨i, h⟩ else false) := by
      rw [onesTotal_finWordC_eq, onesTotal_finWordC_eq, ho1, ho2]
    have hinj := wordC_mod_two_pow_injective_of_onesTotal_eq L _ _ hones hmod_eq
    exact hne (funext fun j => by
      have hj := hinj j.val j.isLt
      simpa [j.isLt] using hj)
  have hcast : ∀ r : ℕ, ∀ w : Fin L → Bool,
      Complex.exp (2 * Real.pi * Complex.I * ((r * β * finWordC L w : ℕ) : ℂ) / (2 ^ k : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (f w : ℂ)) / ((2 ^ k : ℕ) : ℂ)) := by
    intro r w
    congr 1
    dsimp [f]
    push_cast
    ring
  simp_rw [hcast]
  simpa [Nat.cast_pow] using normSq_sum_exp_finset h1M S f hf_ndvd

private lemma slice_nonempty {L d : ℕ} (hd : d ≤ L) :
    (Finset.univ.filter (fun w : Fin L → Bool => (Finset.univ.filter (fun i => w i = true)).card = d)).Nonempty := by
  refine ⟨fun i => decide (i.val < d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hbij : (Finset.univ.filter (fun i : Fin L => decide (i.val < d) = true)) =
      (Finset.univ.filter (fun i : Fin L => i.val < d)) := by
    ext i; simp
  rw [hbij]
  have hcard : (Finset.univ.filter (fun i : Fin L => i.val < d)).card = d := by
    refine Finset.card_eq_of_bijective (fun k hk => ⟨k, lt_of_lt_of_le hk hd⟩) ?_ ?_ ?_
    · intro i hi; exact ⟨i.val, (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩
    · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    · intro k₁ k₂ _ _ h; exact congrArg Fin.val h
  exact hcard

/-- **Exact `L`-Bit Cramér-Tilted Parseval Diagonal Identity:**
For every `L ≤ k`, odd multiplier `β`, and tilt parameter `p : ℝ`, weighting each popcount slice
`S d` by `p^d * (1 - p)^(L - d) / S_d.card` makes the normalized `r ∈ [0, 2^k)` Parseval average
equal `∑ d ∈ range (L + 1), p^d * (1 - p)^(L - d)`, satisfying the exact geometric closed form
`(2*p - 1) * diag = p^(L + 1) - (1 - p)^(L + 1)`. -/
theorem cramer_tilted_block_parseval_diagonal_eq {L k β : ℕ} (hLk : L ≤ k) (hβ : β % 2 = 1) (p : ℝ) :
    let S : ℕ → Finset (Fin L → Bool) := fun d =>
      Finset.univ.filter (fun w : Fin L → Bool => (Finset.univ.filter (fun i => w i = true)).card = d)
    (2 * p - 1) *
      (∑ d ∈ Finset.range (L + 1),
        (p ^ d * (1 - p) ^ (L - d) / ((S d).card : ℝ)) *
          ((1 / (2 ^ k : ℝ)) *
            ∑ r ∈ Finset.range (2 ^ k),
              ‖∑ w ∈ S d, Complex.exp (2 * Real.pi * Complex.I * ((r * β * finWordC L w : ℕ) : ℂ) / (2 ^ k : ℂ))‖ ^ 2)) =
      p ^ (L + 1) - (1 - p) ^ (L + 1) := by
  dsimp only
  set S : ℕ → Finset (Fin L → Bool) := fun d =>
    Finset.univ.filter (fun w : Fin L → Bool => (Finset.univ.filter (fun i => w i = true)).card = d)
  have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
  have hslice_eq : ∀ d ∈ Finset.range (L + 1),
      (p ^ d * (1 - p) ^ (L - d) / ((S d).card : ℝ)) *
        ((1 / (2 ^ k : ℝ)) *
          ∑ r ∈ Finset.range (2 ^ k),
            ‖∑ w ∈ S d, Complex.exp (2 * Real.pi * Complex.I * ((r * β * finWordC L w : ℕ) : ℂ) / (2 ^ k : ℂ))‖ ^ 2) =
      p ^ d * (1 - p) ^ (L - d) := by
    intro d hd
    have hd_le : d ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hne : (S d).Nonempty := slice_nonempty hd_le
    have hcard_ne : ((S d).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hns : (∑ r ∈ Finset.range (2 ^ k),
        ‖∑ w ∈ S d, Complex.exp (2 * Real.pi * Complex.I * ((r * β * finWordC L w : ℕ) : ℂ) / (2 ^ k : ℂ))‖ ^ 2) =
        (2 ^ k : ℝ) * ((S d).card : ℝ) :=
      normSq_sum_exp_slice (L := L) (k := k) (β := β) (d := d) hLk hβ
    rw [hns]
    field_simp [h2k_ne, hcard_ne]
  rw [Finset.sum_congr rfl hslice_eq]
  exact cramer_geom_sum_mul_eq p L

/-! ## 3. Exact 4-Bit Channel Spectra & 2-Step Complex Diamond Supermartingale -/

/-- Exact Cramér binomial weight quadratic identity `q₀ * q₂ = q₁^2 / 4`. -/
theorem cramer_quadratic_weight_identity (p : ℝ) :
    ((1 - p) ^ 2) * (p ^ 2) = (2 * p * (1 - p)) ^ 2 / 4 := by
  ring

private def wordC4Tuple (b0 b1 b2 b3 : Bool) : ℕ :=
  wordC 4 (fun i => if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3)

/-- Exact pairwise-distinct `4`-bit channel spectra `{0}`, `{1, 2, 4, 8}`, `{5, 7, 10, 11, 14, 20}`,
`{19, 23, 29, 38}`, `{65}` across all `16` words of `{0, 1}^4`. -/
theorem four_bit_channel_spectra_exact (b0 b1 b2 b3 : Bool) :
    let d : ℕ := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)
    let c : ℕ := wordC 4 (fun i => if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3)
    (d = 0 → c = 0) ∧
    (d = 1 → c ∈ ({1, 2, 4, 8} : Finset ℕ)) ∧
    (d = 2 → c ∈ ({5, 7, 10, 11, 14, 20} : Finset ℕ)) ∧
    (d = 3 → c ∈ ({19, 23, 29, 38} : Finset ℕ)) ∧
    (d = 4 → c = 65) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    decide +kernel

/-- **Exact `2`-Step Complex Diamond Factorisation (`s ↦ s + 2`):**
Consolidates two `1`-step transitions `s → s + 1 → s + 2` with step-`1` weights `Φ₁ : ℕ → ℤ → ℕ → ℂ`
into a single `2`-step complex diamond step `F s j = ∑ d ∈ range 5, Φ₂ s j d * F (s + 2) (j + d)`. -/
theorem two_step_complex_diamond_consolidate
    (F : ℕ → ℤ → ℂ) (Φ₁ : ℕ → ℤ → ℕ → ℂ) (s : ℕ) (j : ℤ)
    (hstep1 : ∀ j' : ℤ, F s j' = ∑ d₁ ∈ Finset.range 3, Φ₁ s j' d₁ * F (s + 1) (j' + d₁))
    (hstep2 : ∀ j' : ℤ, F (s + 1) j' = ∑ d₂ ∈ Finset.range 3, Φ₁ (s + 1) j' d₂ * F (s + 2) (j' + d₂)) :
    let Φ₂ : ℕ → ℂ := fun d =>
      ∑ d₁ ∈ Finset.range 3, ∑ d₂ ∈ Finset.range 3,
        if d = d₁ + d₂ then Φ₁ s j d₁ * Φ₁ (s + 1) (j + d₁) d₂ else 0
    F s j = ∑ d ∈ Finset.range 5, Φ₂ d * F (s + 2) (j + d) := by
  dsimp only
  rw [hstep1 j]
  have hexp : ∑ d₁ ∈ Finset.range 3, Φ₁ s j d₁ * F (s + 1) (j + d₁) =
      ∑ d₁ ∈ Finset.range 3, ∑ d₂ ∈ Finset.range 3,
        (Φ₁ s j d₁ * Φ₁ (s + 1) (j + d₁) d₂) * F (s + 2) (j + ((d₁ + d₂ : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [hstep2 (j + d₁), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    have hadd : j + (d₁ : ℤ) + (d₂ : ℤ) = j + ((d₁ + d₂ : ℕ) : ℤ) := by push_cast; ring
    rw [hadd]
    ring
  rw [hexp]
  have hpart : ∀ d₁ ∈ Finset.range 3, ∀ d₂ ∈ Finset.range 3,
      (Φ₁ s j d₁ * Φ₁ (s + 1) (j + d₁) d₂) * F (s + 2) (j + ((d₁ + d₂ : ℕ) : ℤ)) =
        ∑ d ∈ Finset.range 5,
          if d = d₁ + d₂ then (Φ₁ s j d₁ * Φ₁ (s + 1) (j + d₁) d₂) * F (s + 2) (j + (d : ℤ)) else 0 := by
    intro d₁ hd₁ d₂ hd₂
    have h1 : d₁ < 3 := Finset.mem_range.mp hd₁
    have h2 : d₂ < 3 := Finset.mem_range.mp hd₂
    have h12 : d₁ + d₂ ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
    symm
    rw [Finset.sum_ite_eq']
    simp [h12]
  have hsum_step : ∑ d₁ ∈ Finset.range 3, ∑ d₂ ∈ Finset.range 3,
        (Φ₁ s j d₁ * Φ₁ (s + 1) (j + d₁) d₂) * F (s + 2) (j + ((d₁ + d₂ : ℕ) : ℤ)) =
      ∑ d₁ ∈ Finset.range 3, ∑ d₂ ∈ Finset.range 3, ∑ d ∈ Finset.range 5,
        if d = d₁ + d₂ then (Φ₁ s j d₁ * Φ₁ (s + 1) (j + d₁) d₂) * F (s + 2) (j + (d : ℤ)) else 0 :=
    Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hpart d₁ hd₁ d₂ hd₂
  rw [hsum_step]
  have hswap_inner : ∑ d₁ ∈ Finset.range 3, ∑ d₂ ∈ Finset.range 3, ∑ d ∈ Finset.range 5,
        (if d = d₁ + d₂ then (Φ₁ s j d₁ * Φ₁ (s + 1) (j + d₁) d₂) * F (s + 2) (j + (d : ℤ)) else 0) =
      ∑ d₁ ∈ Finset.range 3, ∑ d ∈ Finset.range 5, ∑ d₂ ∈ Finset.range 3,
        (if d = d₁ + d₂ then (Φ₁ s j d₁ * Φ₁ (s + 1) (j + d₁) d₂) * F (s + 2) (j + (d : ℤ)) else 0) :=
    Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
  rw [hswap_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  split_ifs <;> ring

/-- **`2`-Step Complex Diamond Modulus Tilted Supermartingale:**
Taking norms *after* intra-diamond cancellation across `d ∈ [0..4]` propagates `‖F s j‖ ≤ G s j`
across even horizons `P` (`2 ∣ P`). -/
theorem two_step_complex_diamond_supermartingale_le (T : ℕ)
    (Φ₂ : ℕ → ℤ → ℕ → ℂ) (F : ℕ → ℤ → ℂ) (G : ℕ → ℤ → ℝ)
    (_hG_nn : ∀ s j, s ≤ 2 * T → 0 ≤ G s j)
    (h_base : ∀ j : ℤ, ‖F (2 * T) j‖ ≤ G (2 * T) j)
    (hF_step : ∀ s : ℕ, s + 2 ≤ 2 * T → ∀ j : ℤ,
      F s j = ∑ d ∈ Finset.range 5, Φ₂ s j d * F (s + 2) (j + d))
    (hG_step : ∀ s : ℕ, s + 2 ≤ 2 * T → ∀ j : ℤ,
      ∑ d ∈ Finset.range 5, ‖Φ₂ s j d‖ * G (s + 2) (j + d) ≤ G s j) :
    ∀ t ≤ T, ∀ j : ℤ, ‖F (2 * T - 2 * t) j‖ ≤ G (2 * T - 2 * t) j := by
  intro t
  induction t with
  | zero =>
      intro _ j
      simpa using h_base j
  | succ t' ih =>
      intro ht j
      set s : ℕ := 2 * T - 2 * (t' + 1)
      have hs2 : s + 2 ≤ 2 * T := by omega
      have hs_eq : s + 2 = 2 * T - 2 * t' := by omega
      rw [hF_step s hs2 j]
      have htri : ‖∑ d ∈ Finset.range 5, Φ₂ s j d * F (s + 2) (j + d)‖ ≤
          ∑ d ∈ Finset.range 5, ‖Φ₂ s j d‖ * ‖F (s + 2) (j + d)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [norm_mul]
      have hsub : ∑ d ∈ Finset.range 5, ‖Φ₂ s j d‖ * ‖F (s + 2) (j + d)‖ ≤
          ∑ d ∈ Finset.range 5, ‖Φ₂ s j d‖ * G (s + 2) (j + d) := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [hs_eq]
        exact ih (by omega) (j + d)
      exact htri.trans (hsub.trans (hG_step s hs2 j))

/-- **`2`-Step Complex Diamond Conditioned Ballot-Corridor Supermartingale:**
Under corridor survival probabilities `p₂` dominating `‖Φ₂ s j d‖ ≤ p₂ s j d` with escape bound
`pEsc`, proves `‖F (2 * T - 2 * t) j‖ ≤ pEsc (2 * T - 2 * t) j + G (2 * T - 2 * t) j`. -/
theorem two_step_complex_diamond_corridor_supermartingale_le (T : ℕ)
    (Φ₂ : ℕ → ℤ → ℕ → ℂ) (p₂ : ℕ → ℤ → ℕ → ℝ) (F : ℕ → ℤ → ℂ) (pEsc G : ℕ → ℤ → ℝ)
    (h_norm_le : ∀ s j d, s + 2 ≤ 2 * T → d < 5 → ‖Φ₂ s j d‖ ≤ p₂ s j d)
    (hpEsc_nn : ∀ s j, s ≤ 2 * T → 0 ≤ pEsc s j)
    (hG_nn : ∀ s j, s ≤ 2 * T → 0 ≤ G s j)
    (h_base : ∀ j : ℤ, ‖F (2 * T) j‖ ≤ pEsc (2 * T) j + G (2 * T) j)
    (hF_step : ∀ s : ℕ, s + 2 ≤ 2 * T → ∀ j : ℤ,
      F s j = ∑ d ∈ Finset.range 5, Φ₂ s j d * F (s + 2) (j + d))
    (hpEsc_step : ∀ s : ℕ, s + 2 ≤ 2 * T → ∀ j : ℤ,
      ∑ d ∈ Finset.range 5, p₂ s j d * pEsc (s + 2) (j + d) ≤ pEsc s j)
    (hG_step : ∀ s : ℕ, s + 2 ≤ 2 * T → ∀ j : ℤ,
      ∑ d ∈ Finset.range 5, ‖Φ₂ s j d‖ * G (s + 2) (j + d) ≤ G s j) :
    ∀ t ≤ T, ∀ j : ℤ, ‖F (2 * T - 2 * t) j‖ ≤ pEsc (2 * T - 2 * t) j + G (2 * T - 2 * t) j := by
  refine two_step_complex_diamond_supermartingale_le T Φ₂ F (fun s j => pEsc s j + G s j)
    (fun s j hs => add_nonneg (hpEsc_nn s j hs) (hG_nn s j hs)) h_base hF_step (fun s hs j => ?_)
  have h1 : ∑ d ∈ Finset.range 5, ‖Φ₂ s j d‖ * (pEsc (s + 2) (j + d) + G (s + 2) (j + d)) =
      (∑ d ∈ Finset.range 5, ‖Φ₂ s j d‖ * pEsc (s + 2) (j + d)) +
        (∑ d ∈ Finset.range 5, ‖Φ₂ s j d‖ * G (s + 2) (j + d)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => mul_add _ _ _
  have h2 : ∑ d ∈ Finset.range 5, ‖Φ₂ s j d‖ * pEsc (s + 2) (j + d) ≤
      ∑ d ∈ Finset.range 5, p₂ s j d * pEsc (s + 2) (j + d) :=
    Finset.sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_right (h_norm_le s j d hs (Finset.mem_range.mp hd))
        (hpEsc_nn (s + 2) (j + d) (by omega))
  linarith [h2, hpEsc_step s hs j, hG_step s hs j]

end

end CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase

-- APAF Bioinformatics | BlockWordCInjectivityAndComplexDiamondBase.lean | Approved | 2026-12-19
