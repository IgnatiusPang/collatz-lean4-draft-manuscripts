/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
import CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase

/-!
# Exact 1D Pascal-Triangle Ray Green's Function (`#600` Base 1)

Unrolls `#592`'s exact 1-step `2`-adic Fourier transfer operator along every composite ray
`r_v = a * 3^v` into a closed 1D Pascal-triangle Negative-Binomial Green's expansion for both
`muTwoAdic` and `hammingSliceMu`, with:
1. Exact phase-defect bounds `≤ π * a * (3^v - 1) / 2^(B - t + 1)`.
2. Exact finite conservation `∑ NegBin + ∑ BinTail = 1`.
3. Exact Jensen bound `∑ NegBin * ρ^{-t} ≤ (2p - 1)^{-v}` (`1/2 < p ≤ 1`).
-/

namespace CollatzAnalytic.PascalRayGreensFunctionBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase

/-! ## 1. Character Conjugation & Linear Phase-Defect Bound -/

theorem addCharB_neg_eq_star (B : ℕ) (x : ZMod (2 ^ B)) :
    addCharB B (-x) = starRingEnd ℂ (addCharB B x) := by
  have hmul : addCharB B (-x) * addCharB B x = 1 := by
    rw [← addCharB_add, neg_add_cancel, addCharB_zero]
  have hn : ‖addCharB B x‖ = 1 := norm_addCharB B x
  have hconj : starRingEnd ℂ (addCharB B x) * addCharB B x = 1 := by
    rw [Complex.conj_mul', hn]; norm_num
  have hne : addCharB B x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; norm_num at hn
  exact mul_right_cancel₀ hne (hmul.trans hconj.symm)

theorem star_e2Pow_eq_addCharB_neg (B n : ℕ) :
    addCharB B (-(n : ZMod (2 ^ B))) = starRingEnd ℂ (e2Pow B n) := by
  rw [addCharB_neg_eq_star, addCharB_natCast]

private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
    have hre : (Complex.cos θ + Complex.sin θ * Complex.I - 1).re = Real.cos θ - 1 := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have him : (Complex.cos θ + Complex.sin θ * Complex.I - 1).im = Real.sin θ := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      exact h
    rw [hcos, hsin]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have h1 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = |2 * Real.sin (θ / 2)| := by
    have := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] using this
  rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  linarith

theorem norm_star_e2Pow_sub_one_le (B n : ℕ) :
    ‖starRingEnd ℂ (e2Pow B n) - 1‖ ≤ 2 * Real.pi * (n : ℝ) / (2 ^ B : ℝ) := by
  have hconj : ‖starRingEnd ℂ (e2Pow B n) - 1‖ = ‖e2Pow B n - 1‖ := by
    calc ‖starRingEnd ℂ (e2Pow B n) - 1‖
        = ‖starRingEnd ℂ (e2Pow B n - 1)‖ := by rw [map_sub, map_one]
      _ = ‖e2Pow B n - 1‖ := Complex.norm_conj _
  rw [hconj]; unfold e2Pow
  set θ : ℝ := 2 * Real.pi * ((n : ℝ) / (2 ^ B : ℝ))
  have harg : 2 * Real.pi * Complex.I * ((n : ℂ) / ((2 ^ B : ℕ) : ℂ)) = (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [harg]
  have hnn : 0 ≤ θ := by dsimp [θ]; positivity
  calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := norm_exp_I_mul_sub_one_le θ
    _ = θ := abs_of_nonneg hnn
    _ = 2 * Real.pi * (n : ℝ) / (2 ^ B : ℝ) := by dsimp [θ]; ring

theorem norm_star_e2Pow (B n : ℕ) : ‖starRingEnd ℂ (e2Pow B n)‖ = 1 := by
  rw [Complex.norm_conj, ← addCharB_natCast]; exact norm_addCharB B _

/-! ## 2. Exact 1-Step Ray Recurrences for `muTwoAdic` & `hammingSliceMu` -/

private lemma inv_three_mul_a_three_pow_succ (B a v : ℕ) :
    (3 : ZMod (2 ^ (B + 1)))⁻¹ * ((a * 3 ^ (v + 1) : ℕ) : ZMod (2 ^ (B + 1))) =
      ((a * 3 ^ v : ℕ) : ZMod (2 ^ (B + 1))) := by
  have hpow : ((a * 3 ^ (v + 1) : ℕ) : ZMod (2 ^ (B + 1))) =
      (3 : ZMod (2 ^ (B + 1))) * ((a * 3 ^ v : ℕ) : ZMod (2 ^ (B + 1))) := by
    rw [pow_succ]; push_cast; ring
  rw [hpow, ← mul_assoc, mul_comm (3 : ZMod (2 ^ (B + 1)))⁻¹, three_mul_inv_zmod, one_mul]

/-- **Exact 1-Step Pascal Ray Recurrence for `muTwoAdic`:** Along `r = a * 3^(v + 1)`. -/
theorem muTwoAdic_ray_succ (p : ℝ) (B a v : ℕ) :
    muTwoAdic p (B + 1) ((a * 3 ^ (v + 1) : ℕ) : ZMod (2 ^ (B + 1))) =
      ((1 - p : ℝ) : ℂ) * muTwoAdic p B ((a * 3 ^ (v + 1) : ℕ) : ZMod (2 ^ B)) +
        ((p : ℝ) : ℂ) * starRingEnd ℂ (e2Pow (B + 1) (a * 3 ^ v)) *
          muTwoAdic p B ((a * 3 ^ v : ℕ) : ZMod (2 ^ B)) := by
  rw [muTwoAdic_succ, inv_three_mul_a_three_pow_succ, map_natCast, map_natCast,
    star_e2Pow_eq_addCharB_neg]

/-- **Exact 1-Step Pascal Ray Recurrence for `hammingSliceMu`:** Parameter-free on `(B, m, v)`. -/
theorem hammingSliceMu_ray_succ (B m a v : ℕ) :
    hammingSliceMu (B + 1) (m + 1) ((a * 3 ^ (v + 1) : ℕ) : ZMod (2 ^ (B + 1))) =
      hammingSliceMu B (m + 1) ((a * 3 ^ (v + 1) : ℕ) : ZMod (2 ^ B)) +
        starRingEnd ℂ (e2Pow (B + 1) (a * 3 ^ v)) *
          hammingSliceMu B m ((a * 3 ^ v : ℕ) : ZMod (2 ^ B)) := by
  rw [hammingSliceMu_succ, inv_three_mul_a_three_pow_succ, map_natCast, map_natCast,
    star_e2Pow_eq_addCharB_neg]
  simp

/-! ## 3. Exact Unrolled Negative-Binomial Ray Green's Function -/

/-- Exact unrolled Green's kernel `K_p(a; B, v, t)` along the `a * 3^v` Pascal triangle. -/
def rayKernel (p : ℝ) (a : ℕ) : ℕ → ℕ → ℕ → ℂ
  | _, 0, t => if t = 0 then 1 else 0
  | 0, _ + 1, _ => 0
  | B + 1, v + 1, t =>
      if t = 0 then 0
      else
        ((1 - p : ℝ) : ℂ) * rayKernel p a B (v + 1) (t - 1) +
          ((p : ℝ) : ℂ) * starRingEnd ℂ (e2Pow (B + 1) (a * 3 ^ v)) * rayKernel p a B v (t - 1)

/-- Exact unrolled boundary tail `T_p(a; B, v)` (paths hitting `B' = 0` before `v' = 0`). -/
def rayTail (p : ℝ) (a : ℕ) : ℕ → ℕ → ℂ
  | _, 0 => 0
  | 0, _ + 1 => 1
  | B + 1, v + 1 =>
      ((1 - p : ℝ) : ℂ) * rayTail p a B (v + 1) +
        ((p : ℝ) : ℂ) * starRingEnd ℂ (e2Pow (B + 1) (a * 3 ^ v)) * rayTail p a B v

/-- Negative-Binomial hitting weight `C(t - 1, v - 1) * p^v * (1 - p)^(t - v)`. -/
def negBinWt (p : ℝ) (v t : ℕ) : ℝ :=
  ((t - 1).choose (v - 1) : ℝ) * p ^ v * (1 - p) ^ (t - v)

/-- Binomial tail weight `∑_{j < v} C(B, j) * p^j * (1 - p)^(B - j)`. -/
def binomTailWt (p : ℝ) (B v : ℕ) : ℝ :=
  ∑ j ∈ Finset.range v, (B.choose j : ℝ) * p ^ j * (1 - p) ^ (B - j)

private lemma negBinWt_succ (p : ℝ) (v' t' : ℕ) :
    negBinWt p (v' + 1) (t' + 1) =
      (1 - p) * (if v' + 1 ≤ t' then negBinWt p (v' + 1) t' else 0) +
        p * (if v' = 0 then (if t' = 0 then 1 else 0)
             else if v' ≤ t' then negBinWt p v' t' else 0) := by
  cases v' with
  | zero =>
      cases t' with
      | zero => simp [negBinWt]
      | succ t'' => simp [negBinWt]; ring
  | succ v'' =>
      cases t' with
      | zero => simp [negBinWt]
      | succ t'' =>
          by_cases hcmp : v'' + 2 ≤ t'' + 1
          · have hle1 : v'' + 1 ≤ t'' + 1 := by omega
            simp only [hcmp, hle1, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              negBinWt, Nat.add_sub_cancel]
            have hch_r : ((t'' + 1).choose (v'' + 1) : ℝ) =
                (t''.choose v'' : ℝ) + (t''.choose (v'' + 1) : ℝ) := by
              exact_mod_cast Nat.choose_succ_succ t'' v''
            rw [hch_r, show t'' + 1 - (v'' + 1) = t'' - v'' by omega,
              show t'' + 2 - (v'' + 2) = t'' - v'' by omega,
              show t'' + 1 - (v'' + 2) = t'' - v'' - 1 by omega]
            have hpow_q : (1 - p) ^ (t'' - v'') = (1 - p) * (1 - p) ^ (t'' - v'' - 1) := by
              conv_lhs => rw [show t'' - v'' = (t'' - v'' - 1) + 1 by omega, pow_succ']
            rw [hpow_q]; ring
          · by_cases heq : v'' + 1 = t'' + 1
            · have hv : t'' = v'' := by omega
              subst hv; simp [negBinWt]; ring
            · have hgt : t'' + 1 < v'' + 1 := by omega
              have hch1 : (t'' + 1).choose (v'' + 1) = 0 := Nat.choose_eq_zero_of_lt hgt
              simp [hcmp, show ¬ (v'' + 1 ≤ t'' + 1) by omega, negBinWt, hch1]

private lemma rayKernel_eq_zero_of_lt (p : ℝ) (a B v t : ℕ) (hlt : t < v) :
    rayKernel p a B v t = 0 := by
  induction B generalizing v t with
  | zero => cases v with | zero => omega | succ v' => rfl
  | succ B' ih =>
      cases v with
      | zero => omega
      | succ v' =>
          cases t with
          | zero => simp [rayKernel]
          | succ t' => simp [rayKernel, ih (v' + 1) t' (by omega), ih v' t' (by omega)]

private lemma Icc_succ_succ_eq_image (v B : ℕ) :
    Finset.Icc (v + 1) (B + 1) = (Finset.Icc v B).image (· + 1) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_image]
  exact ⟨fun ⟨h1, h2⟩ => ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩,
    fun ⟨y, ⟨h1, h2⟩, hy⟩ => ⟨by omega, by omega⟩⟩

/-- **Exact Unrolled Ray Green's Expansion for `muTwoAdic`:**
For all `p`, `a`, `B`, and `1 ≤ v`, `μ_B(a * 3^v)` equals a finite sum of `rayKernel * μ_{B - t}(a)`
over `t ∈ [v, B]` plus the boundary tail `rayTail`. -/
theorem muTwoAdic_ray_greens_eq (p : ℝ) (a B v : ℕ) (hv : 1 ≤ v) :
    muTwoAdic p B ((a * 3 ^ v : ℕ) : ZMod (2 ^ B)) =
      (∑ t ∈ Finset.Icc v B,
          rayKernel p a B v t * muTwoAdic p (B - t) ((a : ℕ) : ZMod (2 ^ (B - t)))) +
        rayTail p a B v := by
  induction B generalizing v with
  | zero =>
      have hI : Finset.Icc v 0 = ∅ := by ext t; simp; omega
      cases v with | zero => omega | succ v' => simp [hI, rayTail, muTwoAdic_zero]
  | succ B' ih =>
      cases v with
      | zero => omega
      | succ v' =>
          rw [muTwoAdic_ray_succ, ih (v' + 1) (by omega)]
          by_cases hle : v' ≤ B'
          · have h2_sum : muTwoAdic p B' ((a * 3 ^ v' : ℕ) : ZMod (2 ^ B')) =
                (∑ t ∈ Finset.Icc v' B',
                    rayKernel p a B' v' t * muTwoAdic p (B' - t) ((a : ℕ) : ZMod (2 ^ (B' - t)))) +
                  rayTail p a B' v' := by
              cases v' with
              | zero =>
                  rw [show Finset.Icc 0 B' = insert 0 (Finset.Icc 1 B') by ext x; simp; omega,
                    Finset.sum_insert (by simp)]
                  have hrest : (∑ t ∈ Finset.Icc 1 B',
                      rayKernel p a B' 0 t *
                        muTwoAdic p (B' - t) ((a : ℕ) : ZMod (2 ^ (B' - t)))) = 0 :=
                    Finset.sum_eq_zero fun t ht => by
                      simp [rayKernel, show t ≠ 0 by have := (Finset.mem_Icc.mp ht).1; omega]
                  simp [rayKernel, rayTail, hrest]
              | succ v'' => exact ih (v'' + 1) (by omega)
            rw [h2_sum, Icc_succ_succ_eq_image,
              Finset.sum_image (fun x _ y _ h => Nat.succ.inj h)]
            have hI_v : Finset.Icc v' B' = insert v' (Finset.Icc (v' + 1) B') := by
              ext x; simp; omega
            have hterm : ∀ t ∈ Finset.Icc v' B',
                rayKernel p a (B' + 1) (v' + 1) (t + 1) *
                  muTwoAdic p (B' + 1 - (t + 1)) ((a : ℕ) : ZMod (2 ^ (B' + 1 - (t + 1)))) =
                ((1 - p : ℝ) : ℂ) *
                    (rayKernel p a B' (v' + 1) t *
                      muTwoAdic p (B' - t) ((a : ℕ) : ZMod (2 ^ (B' - t)))) +
                  ((p : ℝ) : ℂ) * starRingEnd ℂ (e2Pow (B' + 1) (a * 3 ^ v')) *
                    (rayKernel p a B' v' t *
                      muTwoAdic p (B' - t) ((a : ℕ) : ZMod (2 ^ (B' - t)))) := fun t _ => by
              have hsub : B' + 1 - (t + 1) = B' - t := Nat.add_sub_add_right B' 1 t
              rw [hsub]
              simp only [rayKernel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel]; ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
            have hsum_shift :
                (∑ t ∈ Finset.Icc v' B',
                  rayKernel p a B' (v' + 1) t *
                    muTwoAdic p (B' - t) ((a : ℕ) : ZMod (2 ^ (B' - t)))) =
                ∑ t ∈ Finset.Icc (v' + 1) B',
                  rayKernel p a B' (v' + 1) t *
                    muTwoAdic p (B' - t) ((a : ℕ) : ZMod (2 ^ (B' - t))) := by
              rw [hI_v, Finset.sum_insert (by simp : v' ∉ Finset.Icc (v' + 1) B'),
                rayKernel_eq_zero_of_lt p a B' (v' + 1) v' (by omega), zero_mul, zero_add]
            rw [hsum_shift]; simp only [rayTail]; ring
          · have hI1 : Finset.Icc (v' + 1) (B' + 1) = ∅ := by ext x; simp; omega
            have hI2 : Finset.Icc (v' + 1) B' = ∅ := by ext x; simp; omega
            have h2_empty : muTwoAdic p B' ((a * 3 ^ v' : ℕ) : ZMod (2 ^ B')) = rayTail p a B' v' := by
              cases v' with
              | zero => omega
              | succ v'' =>
                  have := ih (v'' + 1) (by omega)
                  have hI3 : Finset.Icc (v'' + 1) B' = ∅ := by ext x; simp; omega
                  simpa [hI3] using this
            rw [h2_empty, hI1, hI2]; simp [rayTail]

/-- Exact unweighted Pascal-triangle Green's kernel for `hammingSliceMu`. -/
def sliceRayKernel (a : ℕ) : ℕ → ℕ → ℕ → ℂ
  | _, 0, t => if t = 0 then 1 else 0
  | 0, _ + 1, _ => 0
  | B + 1, v + 1, t =>
      if t = 0 then 0
      else sliceRayKernel a B (v + 1) (t - 1) +
        starRingEnd ℂ (e2Pow (B + 1) (a * 3 ^ v)) * sliceRayKernel a B v (t - 1)

private lemma sliceRayKernel_eq_zero_of_lt (a B v t : ℕ) (hlt : t < v) :
    sliceRayKernel a B v t = 0 := by
  induction B generalizing v t with
  | zero => cases v with | zero => omega | succ v' => rfl
  | succ B' ih =>
      cases v with
      | zero => omega
      | succ v' =>
          cases t with
          | zero => simp [sliceRayKernel]
          | succ t' => simp [sliceRayKernel, ih (v' + 1) t' (by omega), ih v' t' (by omega)]

/-- **Exact Single-Hamming-Slice Ray Green's Expansion (Unweighted):**
For all `a, B, m, v` with `1 ≤ v ≤ m`, `H_{B, m}(a * 3^v)` equals
`∑_{t=v}^B sliceRayKernel a B v t * H_{B - t, m - v}(a)`. -/
theorem hammingSliceMu_ray_greens_exact (a B m v : ℕ) (hv : 1 ≤ v) (hvm : v ≤ m) :
    hammingSliceMu B m ((a * 3 ^ v : ℕ) : ZMod (2 ^ B)) =
      ∑ t ∈ Finset.Icc v B,
        sliceRayKernel a B v t *
          hammingSliceMu (B - t) (m - v) ((a : ℕ) : ZMod (2 ^ (B - t))) := by
  induction B generalizing m v with
  | zero =>
      have hI : Finset.Icc v 0 = ∅ := by ext t; simp; omega
      rw [hI, Finset.sum_empty]
      unfold hammingSliceMu
      have h0 : ∀ w : Fin 0 → Bool, finOnes 0 w = 0 := fun w => Nat.eq_zero_of_le_zero (finOnes_le 0 w)
      exact Finset.sum_eq_zero fun w _ => by simp [h0 w, show 0 ≠ m by omega]
  | succ B' ih =>
      cases m with
      | zero => omega
      | succ m' =>
          cases v with
          | zero => omega
          | succ v' =>
              rw [hammingSliceMu_ray_succ, ih (m' + 1) (v' + 1) (by omega) (by omega)]
              by_cases hle : v' ≤ B'
              · have h2 : hammingSliceMu B' m' ((a * 3 ^ v' : ℕ) : ZMod (2 ^ B')) =
                    ∑ t ∈ Finset.Icc v' B',
                      sliceRayKernel a B' v' t *
                        hammingSliceMu (B' - t) (m' - v') ((a : ℕ) : ZMod (2 ^ (B' - t))) := by
                  cases v' with
                  | zero =>
                      rw [show Finset.Icc 0 B' = insert 0 (Finset.Icc 1 B') by ext x; simp; omega,
                        Finset.sum_insert (by simp)]
                      have hz : (∑ t ∈ Finset.Icc 1 B',
                          sliceRayKernel a B' 0 t *
                            hammingSliceMu (B' - t) (m' - 0) ((a : ℕ) : ZMod (2 ^ (B' - t)))) = 0 :=
                        Finset.sum_eq_zero fun t ht => by
                          simp [sliceRayKernel, show t ≠ 0 by have := (Finset.mem_Icc.mp ht).1; omega]
                      simp [sliceRayKernel, hz]
                  | succ v'' => exact ih m' (v'' + 1) (by omega) (by omega)
                rw [h2, Icc_succ_succ_eq_image,
                  Finset.sum_image (fun x _ y _ h => Nat.succ.inj h)]
                have hterm : ∀ t ∈ Finset.Icc v' B',
                    sliceRayKernel a (B' + 1) (v' + 1) (t + 1) *
                      hammingSliceMu (B' + 1 - (t + 1)) (m' + 1 - (v' + 1))
                        ((a : ℕ) : ZMod (2 ^ (B' + 1 - (t + 1)))) =
                    sliceRayKernel a B' (v' + 1) t *
                        hammingSliceMu (B' - t) (m' - v') ((a : ℕ) : ZMod (2 ^ (B' - t))) +
                      starRingEnd ℂ (e2Pow (B' + 1) (a * 3 ^ v')) *
                        (sliceRayKernel a B' v' t *
                          hammingSliceMu (B' - t) (m' - v') ((a : ℕ) : ZMod (2 ^ (B' - t)))) :=
                  fun t _ => by
                    have hsubB : B' + 1 - (t + 1) = B' - t := Nat.add_sub_add_right B' 1 t
                    have hsubm : m' + 1 - (v' + 1) = m' - v' := Nat.add_sub_add_right m' 1 v'
                    rw [hsubB, hsubm]
                    simp only [sliceRayKernel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                      ↓reduceIte, Nat.add_sub_cancel]; ring
                rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
                have hsum_sl :
                    (∑ t ∈ Finset.Icc v' B',
                      sliceRayKernel a B' (v' + 1) t *
                        hammingSliceMu (B' - t) (m' - v') ((a : ℕ) : ZMod (2 ^ (B' - t)))) =
                    ∑ t ∈ Finset.Icc (v' + 1) B',
                      sliceRayKernel a B' (v' + 1) t *
                        hammingSliceMu (B' - t) (m' - v') ((a : ℕ) : ZMod (2 ^ (B' - t))) := by
                  rw [show Finset.Icc v' B' = insert v' (Finset.Icc (v' + 1) B') by ext x; simp; omega,
                    Finset.sum_insert (by simp : v' ∉ Finset.Icc (v' + 1) B'),
                    sliceRayKernel_eq_zero_of_lt a B' (v' + 1) v' (by omega), zero_mul, zero_add]
                rw [hsum_sl]
                rw [Nat.add_sub_add_right m' 1 v']
              · have hI1 : Finset.Icc (v' + 1) (B' + 1) = ∅ := by ext x; simp; omega
                have hI2 : Finset.Icc (v' + 1) B' = ∅ := by ext x; simp; omega
                rw [hI1, hI2, Finset.sum_empty, Finset.sum_empty, zero_add]
                have h0_sl : hammingSliceMu B' m' ((a * 3 ^ v' : ℕ) : ZMod (2 ^ B')) = 0 := by
                  unfold hammingSliceMu
                  exact Finset.sum_eq_zero fun w _ => by
                    have hle_w := finOnes_le B' w
                    simp [show finOnes B' w ≠ m' by omega]
                rw [h0_sl, mul_zero]

/-! ## 4. Exact Norm, Phase-Defect, Conservation, & Jensen Bounds -/

theorem norm_rayKernel_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a B v t : ℕ) (hv : 1 ≤ v) (hvt : v ≤ t) (htB : t ≤ B) :
    ‖rayKernel p a B v t‖ ≤ negBinWt p v t := by
  induction B generalizing v t with
  | zero => omega
  | succ B' ih =>
      cases v with
      | zero => omega
      | succ v' =>
          cases t with
          | zero => omega
          | succ t' =>
              simp only [rayKernel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel]
              have hq_nn : 0 ≤ 1 - p := by linarith
              have h1 : ‖((1 - p : ℝ) : ℂ) * rayKernel p a B' (v' + 1) t'‖ ≤
                  (1 - p) * (if v' + 1 ≤ t' then negBinWt p (v' + 1) t' else 0) := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_nn]
                refine mul_le_mul_of_nonneg_left ?_ hq_nn
                split_ifs with h
                · exact ih (v' + 1) t' (by omega) h (by omega)
                · rw [rayKernel_eq_zero_of_lt p a B' (v' + 1) t' (by omega), norm_zero]
              have h2 : ‖((p : ℝ) : ℂ) * starRingEnd ℂ (e2Pow (B' + 1) (a * 3 ^ v')) *
                    rayKernel p a B' v' t'‖ ≤
                  p * (if v' = 0 then (if t' = 0 then 1 else 0)
                       else if v' ≤ t' then negBinWt p v' t' else 0) := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0,
                  norm_star_e2Pow, mul_one]
                refine mul_le_mul_of_nonneg_left ?_ hp0
                cases v' with
                | zero => simp only [↓reduceIte, rayKernel]; split_ifs <;> simp
                | succ v'' =>
                    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
                    split_ifs with h
                    · exact ih (v'' + 1) t' (by omega) h (by omega)
                    · rw [rayKernel_eq_zero_of_lt p a B' (v'' + 1) t' (by omega), norm_zero]
              exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (negBinWt_succ p v' t').symm)

theorem norm_rayKernel_sub_negBin_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a B v t : ℕ) (hv : 1 ≤ v) (hvt : v ≤ t) (htB : t ≤ B) :
    ‖rayKernel p a B v t - (negBinWt p v t : ℂ)‖ ≤
      negBinWt p v t * (Real.pi * (a : ℝ) * ((3 ^ v - 1 : ℕ) : ℝ) / (2 ^ (B - t + 1) : ℝ)) := by
  induction B generalizing v t with
  | zero => omega
  | succ B' ih =>
      cases v with
      | zero => omega
      | succ v' =>
          cases t with
          | zero => omega
          | succ t' =>
              have hsubB : B' + 1 - (t' + 1) = B' - t' := Nat.add_sub_add_right B' 1 t'
              rw [hsubB]
              simp only [rayKernel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel]
              set ph : ℂ := starRingEnd ℂ (e2Pow (B' + 1) (a * 3 ^ v'))
              set w1 : ℝ := if v' + 1 ≤ t' then negBinWt p (v' + 1) t' else 0
              set w2 : ℝ := if v' = 0 then (if t' = 0 then 1 else 0)
                else if v' ≤ t' then negBinWt p v' t' else 0
              have hq_nn : 0 ≤ 1 - p := by linarith
              have hstep_w : negBinWt p (v' + 1) (t' + 1) = (1 - p) * w1 + p * w2 :=
                negBinWt_succ p v' t'
              have hsplit : ((1 - p : ℝ) : ℂ) * rayKernel p a B' (v' + 1) t' +
                    ((p : ℝ) : ℂ) * ph * rayKernel p a B' v' t' -
                    (negBinWt p (v' + 1) (t' + 1) : ℂ) =
                  ((1 - p : ℝ) : ℂ) * (rayKernel p a B' (v' + 1) t' - (w1 : ℂ)) +
                    ((p : ℝ) : ℂ) * (ph * rayKernel p a B' v' t' - (w2 : ℂ)) := by
                rw [hstep_w]; push_cast; ring
              rw [hsplit]
              have hD_pos : (0 : ℝ) < (2 ^ (B' - t' + 1) : ℝ) := by positivity
              have hb1 : ‖((1 - p : ℝ) : ℂ) * (rayKernel p a B' (v' + 1) t' - (w1 : ℂ))‖ ≤
                  (1 - p) * w1 * (Real.pi * (a : ℝ) * ((3 ^ (v' + 1) - 1 : ℕ) : ℝ) /
                    (2 ^ (B' - t' + 1) : ℝ)) := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_nn, mul_assoc]
                refine mul_le_mul_of_nonneg_left ?_ hq_nn
                dsimp only [w1]
                split_ifs with h
                · exact ih (v' + 1) t' (by omega) h (by omega)
                · rw [rayKernel_eq_zero_of_lt p a B' (v' + 1) t' (by omega)]; simp
              have hph_bd : ‖ph - 1‖ ≤
                  2 * Real.pi * (a : ℝ) * (3 ^ v' : ℝ) / (2 ^ (B' - t' + 1) : ℝ) := by
                have hraw := norm_star_e2Pow_sub_one_le (B' + 1) (a * 3 ^ v')
                have hpow_le : (2 ^ (B' - t' + 1) : ℝ) ≤ (2 ^ (B' + 1) : ℝ) := by
                  exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : B' - t' + 1 ≤ B' + 1)
                have hnum : 2 * Real.pi * ((a * 3 ^ v' : ℕ) : ℝ) =
                    2 * Real.pi * (a : ℝ) * (3 ^ v' : ℝ) := by push_cast; ring
                rw [hnum] at hraw
                exact hraw.trans (div_le_div_of_nonneg_left (by positivity) hD_pos hpow_le)
              have h2_core : ‖ph * rayKernel p a B' v' t' - (w2 : ℂ)‖ ≤
                  w2 * (Real.pi * (a : ℝ) * ((3 ^ (v' + 1) - 1 : ℕ) : ℝ) /
                    (2 ^ (B' - t' + 1) : ℝ)) := by
                have heq_p : ph * rayKernel p a B' v' t' - (w2 : ℂ) =
                    (ph - 1) * rayKernel p a B' v' t' + (rayKernel p a B' v' t' - (w2 : ℂ)) := by ring
                rw [heq_p]
                have h3_id : (2 : ℝ) * (3 ^ v' : ℝ) + ((3 ^ v' - 1 : ℕ) : ℝ) =
                    ((3 ^ (v' + 1) - 1 : ℕ) : ℝ) := by
                  have h1p : 1 ≤ 3 ^ v' := Nat.one_le_pow v' 3 (by norm_num)
                  have hn : 2 * 3 ^ v' + (3 ^ v' - 1) = 3 ^ (v' + 1) - 1 := by rw [pow_succ']; omega
                  exact_mod_cast hn
                cases v' with
                | zero =>
                    cases t' with
                    | zero =>
                        have hph0 : ‖ph - 1‖ ≤
                            2 * Real.pi * (a : ℝ) * (3 ^ 0 : ℝ) / (2 ^ (B' - 0 + 1) : ℝ) := by
                          simpa using hph_bd
                        have h30 : ((3 ^ 1 - 1 : ℕ) : ℝ) = 2 * (3 ^ 0 : ℝ) := by norm_num
                        have hrhs : w2 * (Real.pi * (a : ℝ) * ((3 ^ (0 + 1) - 1 : ℕ) : ℝ) /
                              (2 ^ (B' - 0 + 1) : ℝ)) =
                            2 * Real.pi * (a : ℝ) * (3 ^ 0 : ℝ) / (2 ^ (B' - 0 + 1) : ℝ) := by
                          simp only [w2, ↓reduceIte, zero_add]; rw [h30]; ring
                        have hlhs : (ph - 1) * rayKernel p a B' 0 0 +
                              (rayKernel p a B' 0 0 - (w2 : ℂ)) = ph - 1 := by
                          simp [w2, rayKernel]
                        rw [hlhs, hrhs]; exact hph0
                    | succ t'' => simp [w2, rayKernel]
                | succ v'' =>
                    have hle_vt : v'' + 1 ≤ t' := by omega
                    have hnk : ‖rayKernel p a B' (v'' + 1) t'‖ ≤ w2 := by
                      simpa [w2, hle_vt] using norm_rayKernel_le hp0 hp1 a B' (v'' + 1) t' (by omega) hle_vt (by omega)
                    have hsub : ‖rayKernel p a B' (v'' + 1) t' - (w2 : ℂ)‖ ≤
                        w2 * (Real.pi * (a : ℝ) * ((3 ^ (v'' + 1) - 1 : ℕ) : ℝ) /
                          (2 ^ (B' - t' + 1) : ℝ)) := by
                      simpa [w2, hle_vt] using ih (v'' + 1) t' (by omega) hle_vt (by omega)
                    calc ‖(ph - 1) * rayKernel p a B' (v'' + 1) t' + (rayKernel p a B' (v'' + 1) t' - (w2 : ℂ))‖
                        ≤ ‖ph - 1‖ * ‖rayKernel p a B' (v'' + 1) t'‖ +
                            ‖rayKernel p a B' (v'' + 1) t' - (w2 : ℂ)‖ := by
                          rw [← norm_mul]; exact norm_add_le _ _
                      _ ≤ (2 * Real.pi * (a : ℝ) * (3 ^ (v'' + 1) : ℝ) / (2 ^ (B' - t' + 1) : ℝ)) * w2 +
                            w2 * (Real.pi * (a : ℝ) * ((3 ^ (v'' + 1) - 1 : ℕ) : ℝ) /
                              (2 ^ (B' - t' + 1) : ℝ)) :=
                          add_le_add (mul_le_mul hph_bd hnk (norm_nonneg _) (by positivity)) hsub
                      _ = w2 * (Real.pi * (a : ℝ) *
                            (2 * (3 ^ (v'' + 1) : ℝ) + ((3 ^ (v'' + 1) - 1 : ℕ) : ℝ)) /
                            (2 ^ (B' - t' + 1) : ℝ)) := by ring
                      _ = w2 * (Real.pi * (a : ℝ) * ((3 ^ (v'' + 2) - 1 : ℕ) : ℝ) /
                            (2 ^ (B' - t' + 1) : ℝ)) := by rw [h3_id]
              have hb2 : ‖((p : ℝ) : ℂ) * (ph * rayKernel p a B' v' t' - (w2 : ℂ))‖ ≤
                  p * w2 * (Real.pi * (a : ℝ) * ((3 ^ (v' + 1) - 1 : ℕ) : ℝ) /
                    (2 ^ (B' - t' + 1) : ℝ)) := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0, mul_assoc]
                exact mul_le_mul_of_nonneg_left h2_core hp0
              set d : ℝ := Real.pi * (a : ℝ) * ((3 ^ (v' + 1) - 1 : ℕ) : ℝ) / (2 ^ (B' - t' + 1) : ℝ)
              calc _ ≤ _ := norm_add_le _ _
                _ ≤ (1 - p) * w1 * d + p * w2 * d := add_le_add hb1 hb2
                _ = ((1 - p) * w1 + p * w2) * d := by ring
                _ = negBinWt p (v' + 1) (t' + 1) * d := by rw [hstep_w]

theorem binomTailWt_succ (p : ℝ) (B v : ℕ) (hv : 1 ≤ v) :
    binomTailWt p (B + 1) v = (1 - p) * binomTailWt p B v + p * binomTailWt p B (v - 1) := by
  unfold binomTailWt
  cases v with
  | zero => omega
  | succ v' =>
      have hterm : ∀ j ∈ Finset.range (v' + 1),
          ((B + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (B + 1 - j) =
            (1 - p) * ((B.choose j : ℝ) * p ^ j * (1 - p) ^ (B - j)) +
              p * (if j = 0 then 0 else (B.choose (j - 1) : ℝ) * p ^ (j - 1) * (1 - p) ^ (B - (j - 1))) := by
        intro j _
        cases j with
        | zero => simp [pow_succ]; ring
        | succ j' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            have hch_r : ((B + 1).choose (j' + 1) : ℝ) =
                (B.choose j' : ℝ) + (B.choose (j' + 1) : ℝ) := by
              exact_mod_cast Nat.choose_succ_succ B j'
            rw [hch_r]
            by_cases hjB : j' + 1 ≤ B
            · have hsub1 : B - j' = (B - (j' + 1)) + 1 := by omega
              rw [Nat.add_sub_add_right, hsub1]
              simp only [pow_succ]; ring
            · have hcz : B.choose (j' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              by_cases hje : j' = B
              · subst hje; simp [pow_succ]; ring
              · have hcz0 : B.choose j' = 0 := Nat.choose_eq_zero_of_lt (by omega)
                simp [hcz, hcz0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 2; rw [Finset.sum_range_succ']; simp

theorem norm_rayTail_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a B v : ℕ) :
    ‖rayTail p a B v‖ ≤ binomTailWt p B v := by
  induction B generalizing v with
  | zero =>
      cases v with
      | zero => simp [rayTail, binomTailWt]
      | succ v' => simp [rayTail, binomTailWt, Finset.sum_range_succ']
  | succ B' ih =>
      cases v with
      | zero => simp [rayTail, binomTailWt]
      | succ v' =>
          rw [rayTail, binomTailWt_succ p B' (v' + 1) (by omega), Nat.add_sub_cancel]
          have hq_nn : 0 ≤ 1 - p := by linarith
          calc _ ≤ ‖((1 - p : ℝ) : ℂ) * rayTail p a B' (v' + 1)‖ +
                  ‖((p : ℝ) : ℂ) * starRingEnd ℂ (e2Pow (B' + 1) (a * 3 ^ v')) * rayTail p a B' v'‖ :=
                norm_add_le _ _
            _ = (1 - p) * ‖rayTail p a B' (v' + 1)‖ + p * ‖rayTail p a B' v'‖ := by
                rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg hq_nn, Real.norm_of_nonneg hp0, norm_star_e2Pow, mul_one]
            _ ≤ (1 - p) * binomTailWt p B' (v' + 1) + p * binomTailWt p B' v' :=
                add_le_add (mul_le_mul_of_nonneg_left (ih (v' + 1)) hq_nn)
                  (mul_le_mul_of_nonneg_left (ih v') hp0)

/-- **Exact Finite Conservation:** `∑_{t=v}^B NegBin(v, t; p) + ∑_{j<v} Bin(B, j; p) = 1`. -/
theorem negBin_add_binomTail_eq_one (p : ℝ) (B v : ℕ) (hv : 1 ≤ v) :
    (∑ t ∈ Finset.Icc v B, negBinWt p v t) + binomTailWt p B v = 1 := by
  induction B generalizing v with
  | zero =>
      have hI : Finset.Icc v 0 = ∅ := by ext t; simp; omega
      cases v with | zero => omega | succ v' => simp [binomTailWt, Finset.sum_range_succ']
  | succ B' ih =>
      cases v with
      | zero => omega
      | succ v' =>
          by_cases hle : v' ≤ B'
          · rw [binomTailWt_succ p B' (v' + 1) (by omega), Nat.add_sub_cancel,
              Icc_succ_succ_eq_image, Finset.sum_image (fun x _ y _ h => Nat.succ.inj h)]
            rw [Finset.sum_congr rfl fun t _ => negBinWt_succ p v' t, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
            have hs1 : (∑ t ∈ Finset.Icc v' B',
                if v' + 1 ≤ t then negBinWt p (v' + 1) t else 0) =
                ∑ t ∈ Finset.Icc (v' + 1) B', negBinWt p (v' + 1) t := by
              rw [show Finset.Icc v' B' = insert v' (Finset.Icc (v' + 1) B') by ext x; simp; omega,
                Finset.sum_insert (by simp)]
              simp only [show ¬ (v' + 1 ≤ v') by omega, ↓reduceIte, zero_add]
              exact Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_Icc.mp ht).1]
            have hs2 : (∑ t ∈ Finset.Icc v' B',
                if v' = 0 then (if t = 0 then 1 else 0)
                else if v' ≤ t then negBinWt p v' t else 0) + binomTailWt p B' v' = 1 := by
              cases v' with
              | zero =>
                  rw [show Finset.Icc 0 B' = insert 0 (Finset.Icc 1 B') by ext x; simp; omega,
                    Finset.sum_insert (by simp)]
                  have hz : (∑ t ∈ Finset.Icc 1 B', if t = 0 then (1 : ℝ) else 0) = 0 :=
                    Finset.sum_eq_zero fun t ht => by
                      simp [show t ≠ 0 by have := (Finset.mem_Icc.mp ht).1; omega]
                  simp [hz, binomTailWt]
              | succ v'' =>
                  have hrew : (∑ t ∈ Finset.Icc (v'' + 1) B',
                      if v'' + 1 ≤ t then negBinWt p (v'' + 1) t else 0) =
                      ∑ t ∈ Finset.Icc (v'' + 1) B', negBinWt p (v'' + 1) t :=
                    Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_Icc.mp ht).1]
                  simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hrew]
                    using ih (v'' + 1) (by omega)
            rw [hs1]
            have h1 := ih (v' + 1) (by omega)
            calc (1 - p) * (∑ t ∈ Finset.Icc (v' + 1) B', negBinWt p (v' + 1) t) +
                    p * (∑ t ∈ Finset.Icc v' B',
                      if v' = 0 then (if t = 0 then (1 : ℝ) else 0)
                      else if v' ≤ t then negBinWt p v' t else 0) +
                    ((1 - p) * binomTailWt p B' (v' + 1) + p * binomTailWt p B' v')
                = (1 - p) * ((∑ t ∈ Finset.Icc (v' + 1) B', negBinWt p (v' + 1) t) +
                    binomTailWt p B' (v' + 1)) +
                  p * ((∑ t ∈ Finset.Icc v' B',
                    if v' = 0 then (if t = 0 then (1 : ℝ) else 0)
                    else if v' ≤ t then negBinWt p v' t else 0) + binomTailWt p B' v') := by ring
              _ = (1 - p) * 1 + p * 1 := by rw [h1, hs2]
              _ = 1 := by ring
          · have hI : Finset.Icc (v' + 1) (B' + 1) = ∅ := by ext x; simp; omega
            rw [hI, Finset.sum_empty, zero_add]; unfold binomTailWt
            have hfull : (∑ j ∈ Finset.range (v' + 1),
                ((B' + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (B' + 1 - j)) =
                ∑ j ∈ Finset.range (B' + 2),
                  ((B' + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (B' + 1 - j) :=
              (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => by
                rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega)]; simp).symm
            rw [hfull]
            have hb := add_pow p (1 - p) (B' + 1)
            rw [add_sub_cancel, one_pow] at hb
            calc _ = ∑ j ∈ Finset.range (B' + 2), p ^ j * (1 - p) ^ (B' + 1 - j) *
                      ((B' + 1).choose j : ℝ) := Finset.sum_congr rfl fun _ _ => by ring
              _ = 1 := hb.symm

/-- **Exact Jensen Upper Bound Along Any `a * 3^v` Ray:**
For `1/2 < p ≤ 1`, `ρ = p^2 + (1 - p)^2`, `1 ≤ v`, and all `B`:
`∑_{t=v}^B NegBin(v, t; p) * ρ^{-t} ≤ (2p - 1)^{-v}`. -/
theorem negBin_jensen_rho_inv_bound {p : ℝ} (hp_half : (1 / 2 : ℝ) < p) (hp1 : p ≤ 1)
    (B v : ℕ) (hv : 1 ≤ v) :
    let ρ := p ^ 2 + (1 - p) ^ 2
    (∑ t ∈ Finset.Icc v B, negBinWt p v t * ρ⁻¹ ^ t) ≤ (2 * p - 1)⁻¹ ^ v := by
  intro ρ
  have hp_pos : 0 < p := by linarith
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; nlinarith
  have h2p_pos : 0 < 2 * p - 1 := by linarith
  set r : ℝ := (1 - p) * ρ⁻¹
  set s : ℝ := p * ρ⁻¹
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
  have hr_lt : r < 1 := by
    dsimp only [r]; rw [← div_eq_mul_inv, div_lt_one hρ_pos]; dsimp only [ρ]; nlinarith
  have hs_div : s / (1 - r) = (2 * p - 1)⁻¹ := by
    have h1r : 1 - r = (2 * p - 1) * p * ρ⁻¹ := by
      dsimp only [r, ρ]; field_simp [ne_of_gt hρ_pos]; ring
    dsimp only [s]; rw [h1r]; field_simp [ne_of_gt hρ_pos, ne_of_gt hp_pos, ne_of_gt h2p_pos]
  have hgen : ∀ (v B : ℕ), 1 ≤ v →
      (∑ t ∈ Finset.Icc v B, negBinWt p v t * ρ⁻¹ ^ t) ≤ (s / (1 - r)) ^ v := by
    intro v
    induction v with
    | zero => intro _ h; omega
    | succ v' ih =>
        intro B _
        induction B with
        | zero =>
            rw [show Finset.Icc (v' + 1) 0 = ∅ by ext x; simp, Finset.sum_empty]
            exact pow_nonneg (div_nonneg hs_nn (by linarith)) _
        | succ B' ihB =>
            by_cases hle : v' ≤ B'
            · rw [Icc_succ_succ_eq_image, Finset.sum_image (fun x _ y _ h => Nat.succ.inj h)]
              have hterm : ∀ t ∈ Finset.Icc v' B',
                  negBinWt p (v' + 1) (t + 1) * ρ⁻¹ ^ (t + 1) =
                    r * (if v' + 1 ≤ t then negBinWt p (v' + 1) t * ρ⁻¹ ^ t else 0) +
                      s * (if v' = 0 then (if t = 0 then 1 else 0)
                           else if v' ≤ t then negBinWt p v' t * ρ⁻¹ ^ t else 0) := fun t _ => by
                rw [negBinWt_succ p v' t, pow_succ]
                dsimp only [r, s]
                have hif1 : (if v' + 1 ≤ t then negBinWt p (v' + 1) t * ρ⁻¹ ^ t else 0) =
                    (if v' + 1 ≤ t then negBinWt p (v' + 1) t else 0) * ρ⁻¹ ^ t := by
                  split_ifs <;> ring
                have hif2 : (if v' = 0 then (if t = 0 then (1 : ℝ) else 0)
                      else if v' ≤ t then negBinWt p v' t * ρ⁻¹ ^ t else 0) =
                    (if v' = 0 then (if t = 0 then (1 : ℝ) else 0)
                      else if v' ≤ t then negBinWt p v' t else 0) * ρ⁻¹ ^ t := by
                  by_cases h2 : v' = 0
                  · by_cases h3 : t = 0
                    · subst h3; simp [h2]
                    · simp [h2, h3]
                  · by_cases h3 : v' ≤ t <;> simp [h2, h3]
                rw [hif1, hif2]; ring
              rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum]
              have hs1 : (∑ t ∈ Finset.Icc v' B',
                  if v' + 1 ≤ t then negBinWt p (v' + 1) t * ρ⁻¹ ^ t else 0) =
                  ∑ t ∈ Finset.Icc (v' + 1) B', negBinWt p (v' + 1) t * ρ⁻¹ ^ t := by
                rw [show Finset.Icc v' B' = insert v' (Finset.Icc (v' + 1) B') by ext x; simp; omega,
                  Finset.sum_insert (by simp)]
                simp only [show ¬ (v' + 1 ≤ v') by omega, ↓reduceIte, zero_add]
                exact Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_Icc.mp ht).1]
              have hs2 : (∑ t ∈ Finset.Icc v' B',
                  if v' = 0 then (if t = 0 then 1 else 0)
                  else if v' ≤ t then negBinWt p v' t * ρ⁻¹ ^ t else 0) ≤ (s / (1 - r)) ^ v' := by
                cases v' with
                | zero =>
                    rw [show Finset.Icc 0 B' = insert 0 (Finset.Icc 1 B') by ext x; simp; omega,
                      Finset.sum_insert (by simp)]
                    have hz : (∑ t ∈ Finset.Icc 1 B', if t = 0 then (1 : ℝ) else 0) = 0 :=
                      Finset.sum_eq_zero fun t ht => by
                        simp [show t ≠ 0 by have := (Finset.mem_Icc.mp ht).1; omega]
                    simp [hz]
                | succ v'' =>
                    have hrew : (∑ t ∈ Finset.Icc (v'' + 1) B',
                        if v'' + 1 ≤ t then negBinWt p (v'' + 1) t * ρ⁻¹ ^ t else 0) =
                        ∑ t ∈ Finset.Icc (v'' + 1) B', negBinWt p (v'' + 1) t * ρ⁻¹ ^ t :=
                      Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_Icc.mp ht).1]
                    simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hrew]
                      using ih B' (by omega)
              rw [hs1]
              have hstep_le : r * (s / (1 - r)) ^ (v' + 1) + s * (s / (1 - r)) ^ v' =
                  (s / (1 - r)) ^ (v' + 1) := by
                have h1r_ne : 1 - r ≠ 0 := by linarith
                rw [pow_succ]; field_simp [h1r_ne]; ring
              exact (add_le_add (mul_le_mul_of_nonneg_left ihB hr_nn)
                (mul_le_mul_of_nonneg_left hs2 hs_nn)).trans_eq hstep_le
            · rw [show Finset.Icc (v' + 1) (B' + 1) = ∅ by ext x; simp; omega, Finset.sum_empty]
              exact pow_nonneg (div_nonneg hs_nn (by linarith)) _
  exact (hgen v B hv).trans_eq (by rw [hs_div])

end

end CollatzAnalytic.PascalRayGreensFunctionBase

/- APAF Bioinformatics | PascalRayGreensFunctionBase.lean | Approved | 2026-12-20 -/
