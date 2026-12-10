/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import CollatzAnalytic.ValuationShellCore
import CollatzAnalytic.LowPassFourierCore
import CollatzAnalytic.SwapGridConstantZCore

/-!
# Dual-Valuation Single-Step Row Contraction on Cushioned `swap3Avg` States (`Track 30A`)

Isolates the unconditional trigonometric Chebyshev-Bernstein bound powering Campaign 30 Track 30A:
1. `stateFactor1C`, `stateFactor2C`: pure `(r, a)` active-triple DFT factors depending only on `(L, ξ, r, a)`.
2. `proj3Residue`: signed projection `ZMod.castHom (ξ * inv3ZMod L ^ (a + 1)) : ZMod (2 ^ (L - 3 * r))`
   satisfying the exact mod-`3` dichotomy `3 * s₂ = s₁ ± 2 ^ (L - 3 * r)` whenever `3 ∤ srem (L - 3 * r) u₁`.
3. `dual_valuation_trig_row_le_43_div_50`: proves
   `(2 + 3 * ‖stateFactor1C L ξ r a‖ + 3 * ‖stateFactor2C L ξ r a‖) / 8 ≤ 43 / 50`
   across **all** `3 * r < L` whenever `¬ ((3 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a))`.
-/

namespace CollatzAnalytic.Swap3DualValuationTrigBound

open Real
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SwapGridConstantZCore

private instance instNeZeroTwoPowSDVT (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Pure-State Active-Triple DFT Factors & `ZMod (2 ^ (L - 3 * r))` Projection -/

/-- Pure-state weight-`1` active-triple character factor depending only on `(L, ξ, r, a)`. -/
noncomputable def stateFactor1C (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) : ℂ :=
  let Δ₁ : ZMod (2 ^ L) := (2 : ZMod (2 ^ L)) ^ (3 * r) * (inv3ZMod L) ^ (a + 1)
  (1 + eZMod L (-(ξ * Δ₁)) + eZMod L (-(3 * (ξ * Δ₁)))) / 3

/-- Pure-state weight-`2` active-triple character factor depending only on `(L, ξ, r, a)`. -/
noncomputable def stateFactor2C (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) : ℂ :=
  let Δ₂ : ZMod (2 ^ L) := (2 : ZMod (2 ^ L)) ^ (3 * r) * (inv3ZMod L) ^ (a + 2)
  (1 + eZMod L (-(2 * (ξ * Δ₂))) + eZMod L (-(5 * (ξ * Δ₂)))) / 3

/-- Projected dual residue `ξ * 3 ^ (-(a + 1))` modulo `2 ^ (L - 3 * r)`. -/
noncomputable def proj3Residue (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) : ZMod (2 ^ (L - 3 * r)) :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ (L - 3 * r)))
    (ξ * (inv3ZMod L) ^ (a + 1))

private lemma castHom_inv3ZMod {L M : ℕ} (hML : M ≤ L) :
    ZMod.castHom (pow_dvd_pow 2 hML) (ZMod (2 ^ M)) (inv3ZMod L) = inv3ZMod M := by
  let f := ZMod.castHom (pow_dvd_pow 2 hML) (ZMod (2 ^ M))
  have h1 : (3 : ZMod (2 ^ M)) * f (inv3ZMod L) = 1 := by
    have hz : f (3 : ZMod (2 ^ L)) = (3 : ZMod (2 ^ M)) := by
      change f ((3 : ℕ) : ZMod (2 ^ L)) = ((3 : ℕ) : ZMod (2 ^ M))
      exact map_natCast f 3
    calc (3 : ZMod (2 ^ M)) * f (inv3ZMod L)
        = f (3 : ZMod (2 ^ L)) * f (inv3ZMod L) := by rw [hz]
      _ = f ((3 : ZMod (2 ^ L)) * inv3ZMod L) := (map_mul f _ _).symm
      _ = f 1 := by rw [three_inv3_cancel L]
      _ = 1 := map_one f
  calc f (inv3ZMod L) = (inv3ZMod M * (3 : ZMod (2 ^ M))) * f (inv3ZMod L) := by
        rw [mul_comm (inv3ZMod M) 3, three_inv3_cancel M, one_mul]
    _ = inv3ZMod M * ((3 : ZMod (2 ^ M)) * f (inv3ZMod L)) := by ring
    _ = inv3ZMod M := by rw [h1, mul_one]

private lemma eZMod_two_pow_mul {L r : ℕ} (hr : 3 * r ≤ L) (y : ZMod (2 ^ L)) :
    let M := L - 3 * r
    let yM := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M)) y
    eZMod L ((2 : ZMod (2 ^ L)) ^ (3 * r) * y) = eZMod M yM := by
  intro M yM
  have hLM : 3 * r + M = L := by dsimp [M]; omega
  have hy_eq : (y.val : ZMod (2 ^ L)) = y := ZMod.natCast_zmod_val y
  have hyM_val : yM.val = y.val % 2 ^ M := by
    let g := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M))
    have hc : yM = ((y.val : ℕ) : ZMod (2 ^ M)) := by
      change g y = ((y.val : ℕ) : ZMod (2 ^ M))
      conv_lhs => rw [← hy_eq]
      exact map_natCast g y.val
    rw [hc, ZMod.val_natCast]
  have hdiv : y.val = 2 ^ M * (y.val / 2 ^ M) + yM.val := by
    rw [hyM_val]; exact (Nat.div_add_mod y.val (2 ^ M)).symm
  have hmod_eq : ((2 : ZMod (2 ^ L)) ^ (3 * r) * y) = ((2 ^ (3 * r) * yM.val : ℕ) : ZMod (2 ^ L)) := by
    conv_lhs => rw [← hy_eq, hdiv]
    push_cast
    have hpowL : ((2 ^ L : ℕ) : ZMod (2 ^ L)) = 0 := ZMod.natCast_self _
    have hpow_mul : (2 : ZMod (2 ^ L)) ^ (3 * r) * (2 : ZMod (2 ^ L)) ^ M = 0 := by
      rw [← pow_add, hLM]; exact_mod_cast hpowL
    calc (2 : ZMod (2 ^ L)) ^ (3 * r) * ((2 : ZMod (2 ^ L)) ^ M * ((y.val / 2 ^ M : ℕ) : ZMod (2 ^ L)) + (yM.val : ZMod (2 ^ L)))
        = ((2 : ZMod (2 ^ L)) ^ (3 * r) * (2 : ZMod (2 ^ L)) ^ M) * ((y.val / 2 ^ M : ℕ) : ZMod (2 ^ L)) +
            (2 : ZMod (2 ^ L)) ^ (3 * r) * (yM.val : ZMod (2 ^ L)) := by ring
      _ = (2 : ZMod (2 ^ L)) ^ (3 * r) * (yM.val : ZMod (2 ^ L)) := by rw [hpow_mul, zero_mul, zero_add]
  rw [hmod_eq, eZMod_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val yM, eZMod_natCast]
  congr 1
  have h2r_ne : ((2 ^ (3 * r) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero (3 * r) (by decide : 2 ≠ 0))
  have h2M_ne : ((2 ^ M : ℕ) : ℂ) ≠ 0 := two_pow_complex_ne_zero M
  have h2L_eq : ((2 ^ L : ℕ) : ℂ) = ((2 ^ (3 * r) : ℕ) : ℂ) * ((2 ^ M : ℕ) : ℂ) := by
    rw [← Nat.cast_mul, ← pow_add, hLM]
  rw [h2L_eq]
  push_cast
  field_simp [h2r_ne, h2M_ne]

private lemma eZMod_nat_mul_neg (M m : ℕ) (u : ZMod (2 ^ M)) :
    eZMod M (-((m : ℕ) * u)) = (eZMod M (-u)) ^ m := by
  induction m with
  | zero => simp [eZMod_zero]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add, eZMod_add, ih, pow_succ]

private lemma eZMod_eq_exp_srem (M : ℕ) (u : ZMod (2 ^ M)) :
    eZMod M (-u) = Complex.exp (((2 * Real.pi * (srem M u : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) * Complex.I) := by
  let s : ℤ := srem M u
  have h2M_posR : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
  have h2M_neC : ((2 ^ M : ℕ) : ℂ) ≠ 0 := two_pow_complex_ne_zero M
  have he : eZMod M u = Complex.exp (-((2 * Real.pi * (s : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) * Complex.I) := by
    unfold s srem
    split_ifs with hle
    · unfold eZMod; congr 1; push_cast; ring
    · unfold eZMod
      have hdiff : -(2 * (Real.pi : ℂ) * Complex.I * (u.val : ℂ) / ((2 ^ M : ℕ) : ℂ)) =
          -((2 * (Real.pi : ℝ) * (((u.val : ℤ) - (2 ^ M : ℤ) : ℤ) : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) * Complex.I +
            ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [h2M_neC]; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [eZMod_neg, he, ← Complex.exp_neg]
  congr 1; simp [s]

private lemma norm_sq_one_add_exp_add_exp (a b : ℝ) :
    ‖1 + Complex.exp ((a : ℂ) * Complex.I) + Complex.exp ((b : ℂ) * Complex.I)‖ ^ 2 =
      3 + 2 * Real.cos a + 2 * Real.cos b + 2 * Real.cos (b - a) := by
  let z : ℂ := 1 + Complex.exp ((a : ℂ) * Complex.I) + Complex.exp ((b : ℂ) * Complex.I)
  have hre : z.re = 1 + Real.cos a + Real.cos b := by
    simp [z, Complex.exp_mul_I, Complex.cos_ofReal_re, add_assoc]
  have him : z.im = Real.sin a + Real.sin b := by
    simp [z, Complex.exp_mul_I, Complex.sin_ofReal_re]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  have hcos := Real.cos_sub b a
  nlinarith [ha, hb, hcos]

/-! ## 2. Chebyshev Polynomial Identity & Exact Mod-`3` Dichotomy -/

private noncomputable def polyP1 (u : ℝ) : ℝ :=
  512 * u ^ 9 - 1152 * u ^ 7 + 64 * u ^ 6 + 864 * u ^ 5 - 96 * u ^ 4 -
    232 * u ^ 3 + 36 * u ^ 2 + 12 * u + 1

private noncomputable def polyP2 (u : ℝ) : ℝ :=
  32 * u ^ 5 - 32 * u ^ 3 + 4 * u ^ 2 + 4 * u + 1

private lemma chebyshev_poly_identities (θ : ℝ) :
    let u := Real.cos θ
    3 + 2 * Real.cos (3 * θ) + 2 * Real.cos (6 * θ) + 2 * Real.cos (9 * θ) = polyP1 u ∧
    3 + 2 * Real.cos (2 * θ) + 2 * Real.cos (3 * θ) + 2 * Real.cos (5 * θ) = polyP2 u := by
  intro u
  have hc2 : Real.cos (2 * θ) = 2 * u ^ 2 - 1 := by
    simpa [u] using Real.cos_two_mul θ
  have hc3 : Real.cos (3 * θ) = 4 * u ^ 3 - 3 * u := by
    have h := Real.cos_add (2 * θ) θ
    have hs : Real.sin (2 * θ) * Real.sin θ = 2 * u * (1 - u ^ 2) := by
      rw [Real.sin_two_mul]
      have hsq : Real.sin θ ^ 2 = 1 - u ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq θ
        dsimp [u]; linarith
      calc 2 * Real.sin θ * Real.cos θ * Real.sin θ
          = 2 * u * Real.sin θ ^ 2 := by dsimp [u]; ring
        _ = 2 * u * (1 - u ^ 2) := by rw [hsq]
    rw [show (3 : ℝ) * θ = 2 * θ + θ by ring, h, hc2, hs]; ring
  have hstep : ∀ k : ℕ, Real.cos (((k + 2 : ℕ) : ℝ) * θ) =
      2 * u * Real.cos (((k + 1 : ℕ) : ℝ) * θ) - Real.cos ((k : ℝ) * θ) := by
    intro k
    have hadd := Real.cos_add (((k + 1 : ℕ) : ℝ) * θ) θ
    have hsub := Real.cos_sub (((k + 1 : ℕ) : ℝ) * θ) θ
    have heq1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have heq0 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [heq1, heq0, hadd, hsub]; dsimp [u]; ring
  have hc4 : Real.cos (4 * θ) = 2 * u * Real.cos (3 * θ) - Real.cos (2 * θ) := by
    simpa [Nat.cast_ofNat] using hstep 2
  have hc5 : Real.cos (5 * θ) = 2 * u * Real.cos (4 * θ) - Real.cos (3 * θ) := by
    simpa [Nat.cast_ofNat] using hstep 3
  have hc6 : Real.cos (6 * θ) = 2 * u * Real.cos (5 * θ) - Real.cos (4 * θ) := by
    simpa [Nat.cast_ofNat] using hstep 4
  have hc7 : Real.cos (7 * θ) = 2 * u * Real.cos (6 * θ) - Real.cos (5 * θ) := by
    simpa [Nat.cast_ofNat] using hstep 5
  have hc8 : Real.cos (8 * θ) = 2 * u * Real.cos (7 * θ) - Real.cos (6 * θ) := by
    simpa [Nat.cast_ofNat] using hstep 6
  have hc9 : Real.cos (9 * θ) = 2 * u * Real.cos (8 * θ) - Real.cos (7 * θ) := by
    simpa [Nat.cast_ofNat] using hstep 7
  unfold polyP1 polyP2
  constructor
  · rw [hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2]; ring
  · rw [hc5, hc4, hc3, hc2]; ring

private lemma srem_step_three_dichotomy {L M : ℕ} (hML : M ≤ L) (u₁ : ZMod (2 ^ M))
    (u₂ : ZMod (2 ^ M)) (hu2 : u₂ = u₁ * inv3ZMod M) (hndvd3 : ¬ ((3 : ℤ) ∣ srem M u₁)) :
    3 * srem M u₂ = srem M u₁ + (2 : ℤ) ^ M ∨ 3 * srem M u₂ = srem M u₁ - (2 : ℤ) ^ M := by
  have _ := hML
  let s₁ := srem M u₁
  let s₂ := srem M u₂
  let q : ℤ := (2 : ℤ) ^ M
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hu_eq : (3 : ZMod (2 ^ M)) * u₂ = u₁ := by
    rw [hu2]; calc (3 : ZMod (2 ^ M)) * (u₁ * inv3ZMod M) = ((3 : ZMod (2 ^ M)) * inv3ZMod M) * u₁ := by ring
      _ = u₁ := by rw [three_inv3_cancel M, one_mul]
  have hdvd : q ∣ 3 * s₂ - s₁ := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * s₂ - s₁) (2 ^ M)).mp ?_
    dsimp [s₂, s₁]; push_cast
    rw [srem_cast_zmod, srem_cast_zmod, hu_eq, sub_self]
  rcases hdvd with ⟨m, hm⟩
  have hs1_bd : 2 * |s₁| ≤ q := abs_two_mul_srem_le M u₁
  have hs2_bd : 2 * |s₂| ≤ q := abs_two_mul_srem_le M u₂
  have hqm_bd : |q * m| ≤ 2 * q := by
    have htri : |3 * s₂ - s₁| ≤ |3 * s₂| + |s₁| := abs_sub (3 * s₂) s₁
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)] at htri
    change 3 * s₂ - s₁ = q * m at hm
    rw [hm] at htri
    linarith
  have hm_le2 : |m| ≤ 2 := by
    rw [abs_mul, abs_of_pos hq_pos] at hqm_bd
    nlinarith
  have hneg_q_lt : ∀ u : ZMod (2 ^ M), -q < 2 * srem M u := by
    intro u
    unfold srem
    split_ifs with hle
    · have _ : (0 : ℤ) ≤ (u.val : ℤ) := Int.natCast_nonneg _
      linarith
    · have hgtN : 2 ^ M < 2 * u.val := by omega
      have hgt : q < 2 * (u.val : ℤ) := by dsimp [q]; exact_mod_cast hgtN
      linarith
  have hm_ne2 : m ≠ 2 ∧ m ≠ -2 := by
    have hs1_neg := hneg_q_lt u₁
    have hs2_neg := hneg_q_lt u₂
    have hs1_abs2 : |2 * s₁| ≤ q := by
      rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]; exact hs1_bd
    have hs2_abs2 : |2 * s₂| ≤ q := by
      rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]; exact hs2_bd
    have hs1_le : 2 * s₁ ≤ q := (abs_le.mp hs1_abs2).2
    have hs2_le : 2 * s₂ ≤ q := (abs_le.mp hs2_abs2).2
    constructor <;> intro heq <;> subst heq <;> linarith
  have hm_ne0 : m ≠ 0 := by
    intro hm0; subst hm0; apply hndvd3; refine ⟨s₂, by linarith⟩
  have hm_cases : m = 1 ∨ m = -1 := by
    rcases abs_cases m with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rcases hm_cases with rfl | rfl
  · left; linarith
  · right; linarith

/-! ## 3. Exact Homogeneous Bernstein Positivity Certificates (`4` Subintervals) -/

private lemma polyP1_le_int1 {u : ℝ} (hlo : -1 ≤ u) (hhi : u ≤ -17 / 25) :
    polyP1 u ≤ (21 / 10 : ℝ) ^ 2 := by
  let t : ℝ := u - (-1)
  let s : ℝ := (-17 / 25 : ℝ) - u
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hid : (8 / 25 : ℝ) ^ 11 * ((21 / 10 : ℝ) ^ 2 - polyP1 u) =
      (341 / 100 : ℝ) * t ^ 0 * s ^ 11 + (59 / 20 : ℝ) * t ^ 1 * s ^ 10 +
      (56459 / 2500 : ℝ) * t ^ 2 * s ^ 9 + (747297 / 2500 : ℝ) * t ^ 3 * s ^ 8 +
      (856993041 / 781250 : ℝ) * t ^ 4 * s ^ 7 + (316401807 / 156250 : ℝ) * t ^ 5 * s ^ 6 +
      (216133570463 / 97656250 : ℝ) * t ^ 6 * s ^ 5 +
      (3676352074501 / 2441406250 : ℝ) * t ^ 7 * s ^ 4 +
      (385551597661937 / 610351562500 : ℝ) * t ^ 8 * s ^ 3 +
      (2313272485763331 / 15258789062500 : ℝ) * t ^ 9 * s ^ 2 +
      (254794479718887 / 15258789062500 : ℝ) * t ^ 10 * s ^ 1 +
      (3991737528981 / 15258789062500 : ℝ) * t ^ 11 * s ^ 0 := by
    dsimp [polyP1, t, s]; ring
  have hrhs : 0 ≤ (8 / 25 : ℝ) ^ 11 * ((21 / 10 : ℝ) ^ 2 - polyP1 u) := by
    rw [hid]; positivity
  have hq : 0 ≤ (21 / 10 : ℝ) ^ 2 - polyP1 u :=
    nonneg_of_mul_nonneg_right hrhs (by positivity)
  linarith

private lemma polyP2_le_int1 {u : ℝ} (hlo : -1 ≤ u) (hhi : u ≤ -17 / 25) :
    polyP2 u ≤ (139 / 50 : ℝ) ^ 2 := by
  let t : ℝ := u - (-1)
  let s : ℝ := (-17 / 25 : ℝ) - u
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hid : (8 / 25 : ℝ) ^ 5 * ((139 / 50 : ℝ) ^ 2 - polyP2 u) =
      (16821 / 2500 : ℝ) * t ^ 0 * s ^ 5 + (7221 / 500 : ℝ) * t ^ 1 * s ^ 4 +
      (3253 / 250 : ℝ) * t ^ 2 * s ^ 3 + (319713 / 31250 : ℝ) * t ^ 3 * s ^ 2 +
      (2259173 / 312500 : ℝ) * t ^ 4 * s ^ 1 + (85529821 / 39062500 : ℝ) * t ^ 5 * s ^ 0 := by
    dsimp [polyP2, t, s]; ring
  have hrhs : 0 ≤ (8 / 25 : ℝ) ^ 5 * ((139 / 50 : ℝ) ^ 2 - polyP2 u) := by
    rw [hid]; positivity
  have hq : 0 ≤ (139 / 50 : ℝ) ^ 2 - polyP2 u :=
    nonneg_of_mul_nonneg_right hrhs (by positivity)
  linarith

private lemma polyP1_le_int2a {u : ℝ} (hlo : -17 / 25 ≤ u) (hhi : u ≤ -3 / 5) :
    polyP1 u ≤ (243 / 50 + (7 / 2 : ℝ) * u) ^ 2 := by
  let t : ℝ := u - (-17 / 25)
  let s : ℝ := (-3 / 5 : ℝ) - u
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hid : (2 / 25 : ℝ) ^ 9 * ((243 / 50 + (7 / 2 : ℝ) * u) ^ 2 - polyP1 u) =
      (7637033503339 / 3814697265625 : ℝ) * t ^ 0 * s ^ 9 +
      (12170163532259 / 762939453125 : ℝ) * t ^ 1 * s ^ 8 +
      (8477442080349 / 152587890625 : ℝ) * t ^ 2 * s ^ 7 +
      (3381595631079 / 30517578125 : ℝ) * t ^ 3 * s ^ 6 +
      (849293571479 / 6103515625 : ℝ) * t ^ 4 * s ^ 5 +
      (138874010361 / 1220703125 : ℝ) * t ^ 5 * s ^ 4 +
      (14733472991 / 244140625 : ℝ) * t ^ 6 * s ^ 3 +
      (974127101 / 48828125 : ℝ) * t ^ 7 * s ^ 2 +
      (36290946 / 9765625 : ℝ) * t ^ 8 * s ^ 1 +
      (580096 / 1953125 : ℝ) * t ^ 9 * s ^ 0 := by
    dsimp [polyP1, t, s]; ring
  have hrhs : 0 ≤ (2 / 25 : ℝ) ^ 9 * ((243 / 50 + (7 / 2 : ℝ) * u) ^ 2 - polyP1 u) := by
    rw [hid]; positivity
  have hq : 0 ≤ (243 / 50 + (7 / 2 : ℝ) * u) ^ 2 - polyP1 u :=
    nonneg_of_mul_nonneg_right hrhs (by positivity)
  linarith

private lemma polyP1_le_int2b {u : ℝ} (hlo : -3 / 5 ≤ u) (hhi : u ≤ -13 / 25) :
    polyP1 u ≤ (243 / 50 + (7 / 2 : ℝ) * u) ^ 2 := by
  let t : ℝ := u - (-3 / 5)
  let s : ℝ := (-13 / 25 : ℝ) - u
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hid : (2 / 25 : ℝ) ^ 13 * ((243 / 50 + (7 / 2 : ℝ) * u) ^ 2 - polyP1 u) =
      (580096 / 1953125 : ℝ) * t ^ 0 * s ^ 13 + (27519614 / 9765625 : ℝ) * t ^ 1 * s ^ 12 +
      (564565301 / 48828125 : ℝ) * t ^ 2 * s ^ 11 + (6430481799 / 244140625 : ℝ) * t ^ 3 * s ^ 10 +
      (42738272731 / 1220703125 : ℝ) * t ^ 4 * s ^ 9 +
      (152276896191 / 6103515625 : ℝ) * t ^ 5 * s ^ 8 +
      (199519792114 / 30517578125 : ℝ) * t ^ 6 * s ^ 7 +
      (686321593526 / 152587890625 : ℝ) * t ^ 7 * s ^ 6 +
      (15831622624374 / 762939453125 : ℝ) * t ^ 8 * s ^ 5 +
      (121500137904956 / 3814697265625 : ℝ) * t ^ 9 * s ^ 4 +
      (96058519509749 / 3814697265625 : ℝ) * t ^ 10 * s ^ 3 +
      (43652682315211 / 3814697265625 : ℝ) * t ^ 11 * s ^ 2 +
      (10937439608299 / 3814697265625 : ℝ) * t ^ 12 * s ^ 1 +
      (1180765173351 / 3814697265625 : ℝ) * t ^ 13 * s ^ 0 := by
    dsimp [polyP1, t, s]; ring
  have hrhs : 0 ≤ (2 / 25 : ℝ) ^ 13 * ((243 / 50 + (7 / 2 : ℝ) * u) ^ 2 - polyP1 u) := by
    rw [hid]; positivity
  have hq : 0 ≤ (243 / 50 + (7 / 2 : ℝ) * u) ^ 2 - polyP1 u :=
    nonneg_of_mul_nonneg_right hrhs (by positivity)
  linarith

private lemma polyP2_le_int2 {u : ℝ} (hlo : -17 / 25 ≤ u) (hhi : u ≤ -13 / 25) :
    polyP2 u ≤ (1 / 50 - (7 / 2 : ℝ) * u) ^ 2 := by
  let t : ℝ := u - (-17 / 25)
  let s : ℝ := (-13 / 25 : ℝ) - u
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hid : (4 / 25 : ℝ) ^ 5 * ((1 / 50 - (7 / 2 : ℝ) * u) ^ 2 - polyP2 u) =
      (2159799 / 9765625 : ℝ) * t ^ 0 * s ^ 5 + (541111 / 1953125 : ℝ) * t ^ 1 * s ^ 4 +
      (24258 / 1953125 : ℝ) * t ^ 2 * s ^ 3 + (217962 / 1953125 : ℝ) * t ^ 3 * s ^ 2 +
      (507059 / 1953125 : ℝ) * t ^ 4 * s ^ 1 + (988251 / 9765625 : ℝ) * t ^ 5 * s ^ 0 := by
    dsimp [polyP2, t, s]; ring
  have hrhs : 0 ≤ (4 / 25 : ℝ) ^ 5 * ((1 / 50 - (7 / 2 : ℝ) * u) ^ 2 - polyP2 u) := by
    rw [hid]; positivity
  have hq : 0 ≤ (1 / 50 - (7 / 2 : ℝ) * u) ^ 2 - polyP2 u :=
    nonneg_of_mul_nonneg_right hrhs (by positivity)
  linarith

private lemma polyP2_le_int3 {u : ℝ} (hlo : -13 / 25 ≤ u) (hhi : u ≤ 1 / 2) :
    polyP2 u ≤ (47 / 25 : ℝ) ^ 2 := by
  let t : ℝ := u - (-13 / 25)
  let s : ℝ := (1 / 2 : ℝ) - u
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hid : (51 / 50 : ℝ) ^ 5 * ((47 / 25 : ℝ) ^ 2 - polyP2 u) =
      (2441376 / 9765625 : ℝ) * t ^ 0 * s ^ 5 + (1246734 / 78125 : ℝ) * t ^ 1 * s ^ 4 +
      (813231 / 15625 : ℝ) * t ^ 2 * s ^ 3 + (3141 / 625 : ℝ) * t ^ 3 * s ^ 2 +
      (819 / 125 : ℝ) * t ^ 4 * s ^ 1 + (1584 / 625 : ℝ) * t ^ 5 * s ^ 0 := by
    dsimp [polyP2, t, s]; ring
  have hrhs : 0 ≤ (51 / 50 : ℝ) ^ 5 * ((47 / 25 : ℝ) ^ 2 - polyP2 u) := by
    rw [hid]; positivity
  have hq : 0 ≤ (47 / 25 : ℝ) ^ 2 - polyP2 u :=
    nonneg_of_mul_nonneg_right hrhs (by positivity)
  linarith

private lemma norm_stateFactor1_le_one (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) :
    ‖stateFactor1C L ξ r a‖ ≤ 1 := by
  unfold stateFactor1C
  have htri : ‖1 + eZMod L (-(ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r) * (inv3ZMod L) ^ (a + 1)))) +
      eZMod L (-(3 * (ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r) * (inv3ZMod L) ^ (a + 1)))))‖ ≤ 3 := by
    calc _ ≤ ‖(1 : ℂ) + eZMod L _‖ + ‖eZMod L _‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖eZMod L _‖) + ‖eZMod L _‖ := by gcongr; exact norm_add_le _ _
      _ = 3 := by simp [norm_eZMod]; norm_num
  rw [norm_div, Complex.norm_ofNat]
  linarith

private lemma eZMod_factor_shift_eq {L r a m : ℕ} (hrL : 3 * r < L) (ξ : ZMod (2 ^ L)) :
    let u := proj3Residue L ξ r a
    let θ : ℝ := 2 * Real.pi * (srem (L - 3 * r) u : ℝ) / (2 ^ (L - 3 * r) : ℝ)
    eZMod L (-((m : ℕ) * (ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r) * (inv3ZMod L) ^ (a + 1))))) =
      Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) := by
  intro u θ
  have ha : -((m : ℕ) * (ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r) * (inv3ZMod L) ^ (a + 1)))) =
      (2 : ZMod (2 ^ L)) ^ (3 * r) * (-((m : ℕ) * (ξ * (inv3ZMod L) ^ (a + 1)))) := by
    ring
  rw [ha, eZMod_two_pow_mul (by omega : 3 * r ≤ L), map_neg, map_mul, map_natCast]
  change eZMod (L - 3 * r) (-((m : ℕ) * u)) = _
  rw [eZMod_nat_mul_neg (L - 3 * r) m u, eZMod_eq_exp_srem (L - 3 * r) u, ← Complex.exp_nat_mul]
  congr 1
  dsimp [θ]
  push_cast
  ring

private lemma stateFactor1_sq_eq {L r a : ℕ} (hrL : 3 * r < L) (ξ : ZMod (2 ^ L)) :
    let θ₁ : ℝ := 2 * Real.pi * (srem (L - 3 * r) (proj3Residue L ξ r a) : ℝ) / (2 ^ (L - 3 * r) : ℝ)
    (3 * ‖stateFactor1C L ξ r a‖) ^ 2 =
      3 + 2 * Real.cos θ₁ + 2 * Real.cos (2 * θ₁) + 2 * Real.cos (3 * θ₁) := by
  intro θ₁
  have hf1_eq : 3 * ‖stateFactor1C L ξ r a‖ =
      ‖1 + Complex.exp ((θ₁ : ℂ) * Complex.I) + Complex.exp (((3 * θ₁ : ℝ) : ℂ) * Complex.I)‖ := by
    unfold stateFactor1C
    rw [norm_div, Complex.norm_ofNat, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    have h1 := eZMod_factor_shift_eq (r := r) (a := a) (m := 1) hrL ξ
    have h3 := eZMod_factor_shift_eq (r := r) (a := a) (m := 3) hrL ξ
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h3
    rw [h1, h3]
  rw [hf1_eq, norm_sq_one_add_exp_add_exp, show (3 * θ₁ - θ₁ : ℝ) = 2 * θ₁ by ring]
  ring

private lemma stateFactor2_sq_eq {L r a : ℕ} (hrL : 3 * r < L) (ξ : ZMod (2 ^ L)) :
    let θ₂ : ℝ := 2 * Real.pi * (srem (L - 3 * r) (proj3Residue L ξ r (a + 1)) : ℝ) / (2 ^ (L - 3 * r) : ℝ)
    (3 * ‖stateFactor2C L ξ r a‖) ^ 2 =
      3 + 2 * Real.cos (2 * θ₂) + 2 * Real.cos (3 * θ₂) + 2 * Real.cos (5 * θ₂) := by
  intro θ₂
  have hf2_eq : 3 * ‖stateFactor2C L ξ r a‖ =
      ‖1 + Complex.exp (((2 * θ₂ : ℝ) : ℂ) * Complex.I) + Complex.exp (((5 * θ₂ : ℝ) : ℂ) * Complex.I)‖ := by
    unfold stateFactor2C
    rw [norm_div, Complex.norm_ofNat, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    have h2 := eZMod_factor_shift_eq (r := r) (a := a + 1) (m := 2) hrL ξ
    have h5 := eZMod_factor_shift_eq (r := r) (a := a + 1) (m := 5) hrL ξ
    simp only [Nat.cast_ofNat] at h2 h5
    rw [h2, h5]
  rw [hf2_eq, norm_sq_one_add_exp_add_exp, show (5 * θ₂ - 2 * θ₂ : ℝ) = 3 * θ₂ by ring]
  ring

private lemma stateFactor_real_bound {n1 n2 u : ℝ} (_hn1_nn : 0 ≤ n1) (_hn2_nn : 0 ≤ n2)
    (hn1_le3 : n1 ≤ 3) (hsq1 : n1 ^ 2 = polyP1 u) (hsq2 : n2 ^ 2 = polyP2 u)
    (hu_ge : -1 ≤ u) (hu_le : u ≤ 1 / 2) :
    (2 + n1 + n2) / 8 ≤ (43 / 50 : ℝ) := by
  have hsum_le : n1 + n2 ≤ 122 / 25 := by
    by_cases h1 : u ≤ -17 / 25
    · have ha : n1 ≤ 21 / 10 :=
        le_of_sq_le_sq (by linarith [polyP1_le_int1 hu_ge h1, hsq1]) (by norm_num)
      have hb : n2 ≤ 139 / 50 :=
        le_of_sq_le_sq (by linarith [polyP2_le_int1 hu_ge h1, hsq2]) (by norm_num)
      linarith
    · by_cases h2 : u ≤ -13 / 25
      · have h1' : -17 / 25 ≤ u := by linarith
        have ha_pos : 0 ≤ 243 / 50 + (7 / 2 : ℝ) * u := by linarith
        have hb_pos : 0 ≤ 1 / 50 - (7 / 2 : ℝ) * u := by linarith
        have ha : n1 ≤ 243 / 50 + (7 / 2 : ℝ) * u := by
          by_cases hmid : u ≤ -3 / 5
          · exact le_of_sq_le_sq (by linarith [polyP1_le_int2a h1' hmid, hsq1]) ha_pos
          · exact le_of_sq_le_sq (by linarith [polyP1_le_int2b (by linarith) h2, hsq1]) ha_pos
        have hb : n2 ≤ 1 / 50 - (7 / 2 : ℝ) * u :=
          le_of_sq_le_sq (by linarith [polyP2_le_int2 h1' h2, hsq2]) hb_pos
        linarith
      · have h2' : -13 / 25 ≤ u := by linarith
        have hb : n2 ≤ 47 / 25 :=
          le_of_sq_le_sq (by linarith [polyP2_le_int3 h2' hu_le, hsq2]) (by norm_num)
        linarith
  linarith

private lemma proj3Residue_succ_eq {L r a : ℕ} (ξ : ZMod (2 ^ L)) :
    proj3Residue L ξ r (a + 1) = proj3Residue L ξ r a * inv3ZMod (L - 3 * r) := by
  unfold proj3Residue
  rw [show a + 1 + 1 = (a + 1) + 1 by ring, pow_succ, ← mul_assoc, map_mul,
    castHom_inv3ZMod (Nat.sub_le L (3 * r))]

/-- **Dual-Valuation Trigonometric Row Contraction (`Track 30A`):**
whenever `3 * r < L` and `3 ∤ srem (L - 3 * r) (proj3Residue L ξ r a)`, the combined
weight-`1` and weight-`2` block transfer row contracts strictly below `43 / 50` (`0.86`). -/
theorem dual_valuation_trig_row_le_43_div_50 {L r a : ℕ} (hrL : 3 * r < L)
    (ξ : ZMod (2 ^ L))
    (hndvd3 : ¬ ((3 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a))) :
    (2 + 3 * ‖stateFactor1C L ξ r a‖ + 3 * ‖stateFactor2C L ξ r a‖) / 8 ≤ (43 / 50 : ℝ) := by
  let u₁ := proj3Residue L ξ r a
  let u₂ := proj3Residue L ξ r (a + 1)
  have hu2_eq : u₂ = u₁ * inv3ZMod (L - 3 * r) := proj3Residue_succ_eq ξ
  have h3d := srem_step_three_dichotomy (Nat.sub_le L (3 * r)) u₁ u₂ hu2_eq hndvd3
  let θ₁ : ℝ := 2 * Real.pi * (srem (L - 3 * r) u₁ : ℝ) / (2 ^ (L - 3 * r) : ℝ)
  let θ₂ : ℝ := 2 * Real.pi * (srem (L - 3 * r) u₂ : ℝ) / (2 ^ (L - 3 * r) : ℝ)
  have h2M_posR : (0 : ℝ) < (2 ^ (L - 3 * r) : ℝ) := by positivity
  have h3theta : θ₁ = 3 * θ₂ - 2 * Real.pi ∨ θ₁ = 3 * θ₂ + 2 * Real.pi := by
    rcases h3d with hplus | hminus
    · left
      have hR : (3 : ℝ) * (srem (L - 3 * r) u₂ : ℝ) = (srem (L - 3 * r) u₁ : ℝ) + (2 ^ (L - 3 * r) : ℝ) := by
        exact_mod_cast hplus
      dsimp [θ₁, θ₂]; field_simp [h2M_posR.ne']; linarith
    · right
      have hR : (3 : ℝ) * (srem (L - 3 * r) u₂ : ℝ) = (srem (L - 3 * r) u₁ : ℝ) - (2 ^ (L - 3 * r) : ℝ) := by
        exact_mod_cast hminus
      dsimp [θ₁, θ₂]; field_simp [h2M_posR.ne']; linarith
  have hcos_red :
      Real.cos θ₁ = Real.cos (3 * θ₂) ∧
      Real.cos (3 * θ₁) = Real.cos (9 * θ₂) ∧
      Real.cos (2 * θ₁) = Real.cos (6 * θ₂) := by
    rcases h3theta with h | h <;> rw [h]
    · refine ⟨Real.cos_sub_two_pi (3 * θ₂), ?_, ?_⟩
      · simpa [show 3 * (3 * θ₂ - 2 * Real.pi) = 9 * θ₂ - ((3 : ℕ) : ℝ) * (2 * Real.pi) by ring] using
          Real.cos_sub_nat_mul_two_pi (9 * θ₂) 3
      · simpa [show 2 * (3 * θ₂ - 2 * Real.pi) = 6 * θ₂ - ((2 : ℕ) : ℝ) * (2 * Real.pi) by ring] using
          Real.cos_sub_nat_mul_two_pi (6 * θ₂) 2
    · refine ⟨Real.cos_add_two_pi (3 * θ₂), ?_, ?_⟩
      · simpa [show 3 * (3 * θ₂ + 2 * Real.pi) = 9 * θ₂ + ((3 : ℕ) : ℝ) * (2 * Real.pi) by ring] using
          Real.cos_add_nat_mul_two_pi (9 * θ₂) 3
      · simpa [show 2 * (3 * θ₂ + 2 * Real.pi) = 6 * θ₂ + ((2 : ℕ) : ℝ) * (2 * Real.pi) by ring] using
          Real.cos_add_nat_mul_two_pi (6 * θ₂) 2
  let u : ℝ := Real.cos θ₂
  have hP_eq := chebyshev_poly_identities θ₂
  have hsq1 : (3 * ‖stateFactor1C L ξ r a‖) ^ 2 = polyP1 u := by
    have hs1 := stateFactor1_sq_eq (a := a) hrL ξ
    change (3 * ‖stateFactor1C L ξ r a‖) ^ 2 = 3 + 2 * Real.cos θ₁ + 2 * Real.cos (2 * θ₁) + 2 * Real.cos (3 * θ₁) at hs1
    rw [hs1, hcos_red.1, hcos_red.2.1, hcos_red.2.2]
    linarith [hP_eq.1]
  have hsq2 : (3 * ‖stateFactor2C L ξ r a‖) ^ 2 = polyP2 u := by
    have hs2 := stateFactor2_sq_eq (a := a) hrL ξ
    change (3 * ‖stateFactor2C L ξ r a‖) ^ 2 = 3 + 2 * Real.cos (2 * θ₂) + 2 * Real.cos (3 * θ₂) + 2 * Real.cos (5 * θ₂) at hs2
    linarith [hP_eq.2]
  have hu_ge : -1 ≤ u := Real.neg_one_le_cos θ₂
  have hu_le : u ≤ 1 / 2 := by
    have hs1_bd : |(srem (L - 3 * r) u₁ : ℝ)| ≤ (2 ^ (L - 3 * r) : ℝ) / 2 := by
      have hi : 2 * |srem (L - 3 * r) u₁| ≤ (2 : ℤ) ^ (L - 3 * r) := abs_two_mul_srem_le _ u₁
      have hR : 2 * |(srem (L - 3 * r) u₁ : ℝ)| ≤ (2 ^ (L - 3 * r) : ℝ) := by exact_mod_cast hi
      linarith
    have hs1_rng := abs_le.mp hs1_bd
    rcases h3d with hplus | hminus
    · have hR : 3 * (srem (L - 3 * r) u₂ : ℝ) = (srem (L - 3 * r) u₁ : ℝ) + (2 ^ (L - 3 * r) : ℝ) := by
        exact_mod_cast hplus
      have hlo : (2 ^ (L - 3 * r) : ℝ) / 6 ≤ (srem (L - 3 * r) u₂ : ℝ) := by linarith
      have hhi : (srem (L - 3 * r) u₂ : ℝ) ≤ (2 ^ (L - 3 * r) : ℝ) / 2 := by linarith
      have hθ_lo : Real.pi / 3 ≤ θ₂ := by
        dsimp [θ₂]; rw [div_le_div_iff₀ (by norm_num) h2M_posR]; nlinarith [Real.pi_pos]
      have hθ_hi : θ₂ ≤ Real.pi := by
        dsimp [θ₂]; rw [div_le_iff₀ h2M_posR]; nlinarith [Real.pi_pos]
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθ_hi hθ_lo
      simpa [Real.cos_pi_div_three] using hc
    · have hR : 3 * (srem (L - 3 * r) u₂ : ℝ) = (srem (L - 3 * r) u₁ : ℝ) - (2 ^ (L - 3 * r) : ℝ) := by
        exact_mod_cast hminus
      have hlo : (2 ^ (L - 3 * r) : ℝ) / 6 ≤ -(srem (L - 3 * r) u₂ : ℝ) := by linarith
      have hhi : -(srem (L - 3 * r) u₂ : ℝ) ≤ (2 ^ (L - 3 * r) : ℝ) / 2 := by linarith
      have hθ_lo : Real.pi / 3 ≤ -θ₂ := by
        dsimp [θ₂]; rw [← neg_div, ← mul_neg, div_le_div_iff₀ (by norm_num) h2M_posR]; nlinarith [Real.pi_pos]
      have hθ_hi : -θ₂ ≤ Real.pi := by
        dsimp [θ₂]; rw [← neg_div, ← mul_neg, div_le_iff₀ h2M_posR]; nlinarith [Real.pi_pos]
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθ_hi hθ_lo
      rw [Real.cos_neg, Real.cos_pi_div_three] at hc
      exact hc
  exact stateFactor_real_bound (by positivity) (by positivity)
    (by linarith [norm_stateFactor1_le_one L ξ r a]) hsq1 hsq2 hu_ge hu_le

end CollatzAnalytic.Swap3DualValuationTrigBound

-- APAF Bioinformatics | Swap3DualValuationTrigBound.lean | Approved | 2026-12-11
