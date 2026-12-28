/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7P5PascalAndPairCore
import CollatzAnalytic.Section7TriangleGeometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# `CollatzAnalytic.Section7P5TriangleWhiteMoat`

Stage A foundation (2 of 3) for `SB #729`: triangle geometry, white/black dichotomy,
`p = 5` valuation bound (`3 * d_l < 7 * k_l`), small-jump moat (`k_0 = 8, M_moat = 13`,
`25 + 2^13 < 5^6`), uniform white contraction `1 - whiteBetaP5 q₀ ≥ 5 / 10^12` and
crude moat-skip ratio `≤ 1/2` on `[163/256, 327/512]`, `whiteCountP5`, and the twisted
pair-step supermartingale reduction `norm_syracTwistedCharAtP5_shift_le_pair_expect`.

Exports: `isWhiteP5`, `black_pointVal2P5_three_lt_seven_k`,
`black_step_small_jump_same_wall_p5`, `whiteBetaP5`, `one_sub_whiteBetaP5_ge_uniform`,
`geomPairExpectQ0_moat_skip_le_p5`, `whiteCountP5`,
`norm_syracTwistedCharAtP5_shift_le_pair_expect`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Pure discrete `tsum` and `Finset.sum` arguments; zero Bochner integrals authored,
zero `sorryAx`, zero `native_decide`/`Lean.ofReduceBool`, zero `maxHeartbeats`,
and zero legacy hub imports (`ChristoffelCycles`, `NoChristoffelCycles`, `TwoSwapCycles`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open Filter Topology CollatzLean
noncomputable section
open Classical

/-! ## 1. `p = 5` Black/White Dichotomy, Valuation Bound, and Small-Jump Moat -/

/-- Black point predicate at threshold `5 ^ (k - 8)` (`9 ≤ k ≤ n`). -/
def isBlackP5 (n k l : ℕ) (ξ : ZMod (5 ^ n)) : Prop :=
  ∃ hk : k ≤ n, 9 ≤ k ∧
    |symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l))| < (5 : ℤ) ^ (k - 8)

/-- White point predicate (`9 ≤ k ≤ n` and `|symRep| ≥ 5 ^ (k - 8)`). -/
def isWhiteP5 (n k l : ℕ) (ξ : ZMod (5 ^ n)) : Prop :=
  ∃ hk : k ≤ n, 9 ≤ k ∧
    (5 : ℤ) ^ (k - 8) ≤ |symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l))|

theorem isBlackP5_or_isWhiteP5 {n k l : ℕ} (hk9 : 9 ≤ k) (hk : k ≤ n) (ξ : ZMod (5 ^ n)) :
    isBlackP5 n k l ξ ∨ isWhiteP5 n k l ξ := by
  by_cases h : |symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l))| < (5 : ℤ) ^ (k - 8)
  · exact Or.inl ⟨hk, hk9, h⟩
  · exact Or.inr ⟨hk, hk9, le_of_not_gt h⟩

/-- `2`-adic valuation `d_l = v_2(|symRep|)` of the centered representative mod `5 ^ k`. -/
def pointVal2P5 (n k l : ℕ) (ξ : ZMod (5 ^ n)) : ℕ :=
  if hk : k ≤ n then val2 (symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l))).natAbs
  else 0

private theorem mod_five_pow_ne_zero_of_not_dvd {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (5 ^ n)} (hξ : ¬ 5 ∣ ξ.val) :
    projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l) ≠ 0 := by
  let ψ : ZMod (5 ^ k) →+* ZMod 5 := ZMod.castHom (pow_dvd_pow 5 hk1) (ZMod 5)
  let φ0 : ZMod (5 ^ n) →+* ZMod 5 := ZMod.castHom (pow_dvd_pow 5 (le_trans hk1 hk)) (ZMod 5)
  have hψ_comp : ∀ z : ZMod (5 ^ n), ψ (projMod5Pow n k hk z) = φ0 z :=
    fun z => by simpa [ψ, φ0, projMod5Pow] using projMod5Pow_comp hk1 hk z
  have hφ0_half : φ0 (halfMod5Pow n) = (3 : ZMod 5) := by
    simpa [φ0, projMod5Pow, halfMod5Pow] using projMod5Pow_halfMod5Pow n 1 (le_trans hk1 hk)
  have hφ0_xi : φ0 ξ ≠ 0 := by
    have : NeZero (5 ^ n) := neZero_five_pow n
    have hval : φ0 ξ = (ξ.val : ZMod 5) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val ξ]; exact map_natCast φ0 ξ.val
    rw [hval]
    exact fun h0 => hξ ((ZMod.natCast_eq_zero_iff ξ.val 5).mp h0)
  intro hzero
  have h0 : ψ (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l)) = 0 := by rw [hzero, map_zero]
  rw [hψ_comp, map_mul, map_pow, hφ0_half] at h0
  have h2_mul : (2 : ZMod 5) ^ l * (3 : ZMod 5) ^ l = 1 := by
    rw [← mul_pow]; have : (2 : ZMod 5) * 3 = 1 := by decide
    rw [this, one_pow]
  exact hφ0_xi (calc
    φ0 ξ = φ0 ξ * ((3 : ZMod 5) ^ l * (2 : ZMod 5) ^ l) := by rw [mul_comm ((3 : ZMod 5) ^ l), h2_mul, mul_one]
    _ = (φ0 ξ * (3 : ZMod 5) ^ l) * (2 : ZMod 5) ^ l := by ring
    _ = 0 := by rw [h0, zero_mul])

theorem symRep_unit_ne_zero_p5 {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {ξ : ZMod (5 ^ n)}
    (hξ : ¬ 5 ∣ ξ.val) :
    symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l)) ≠ 0 := by
  have : NeZero (5 ^ k) := neZero_five_pow k
  intro h0
  have hcast := symRep_zmod (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l))
  rw [h0, Int.cast_zero] at hcast
  exact mod_five_pow_ne_zero_of_not_dvd hk1 hk hξ hcast.symm

/-- Exact valuation ceiling: `5^3 = 125 < 128 = 2^7` forces `3 * d_l < 7 * k`. -/
theorem black_pointVal2P5_three_lt_seven_k {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (5 ^ n)} (hξ : ¬ 5 ∣ ξ.val) :
    3 * pointVal2P5 n k l ξ < 7 * k := by
  have : NeZero (5 ^ k) := neZero_five_pow k
  set r := symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l))
  have hr_ne : r ≠ 0 := symRep_unit_ne_zero_p5 hk1 hk hξ
  have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  have h2_le : 2 ^ val2 r.natAbs ≤ r.natAbs := by
    have hf := two_pow_val2_mul_oddPart r.natAbs hr_pos
    have ho : 0 < oddPart r.natAbs := by have := oddPart_odd r.natAbs hr_pos; omega
    calc 2 ^ val2 r.natAbs = 2 ^ val2 r.natAbs * 1 := (mul_one _).symm
      _ ≤ 2 ^ val2 r.natAbs * oddPart r.natAbs := Nat.mul_le_mul_left _ ho
      _ = r.natAbs := hf
  have h2r : 2 * r.natAbs ≤ 5 ^ k := by
    have h := two_mul_abs_symRep_le (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l))
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hlt_5k : r.natAbs < 5 ^ k := by have : 0 < 5 ^ k := pow_pos (by decide) k; omega
  have hpow_lt : 2 ^ (3 * val2 r.natAbs) < 2 ^ (7 * k) := by
    calc 2 ^ (3 * val2 r.natAbs) = (2 ^ val2 r.natAbs) ^ 3 := by rw [mul_comm, pow_mul]
      _ ≤ r.natAbs ^ 3 := Nat.pow_le_pow_left h2_le 3
      _ < (5 ^ k) ^ 3 := Nat.pow_lt_pow_left hlt_5k (by decide)
      _ = (5 ^ 3) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      _ < (2 ^ 7) ^ k := Nat.pow_lt_pow_left (by decide : 5 ^ 3 < 2 ^ 7) (by omega)
      _ = 2 ^ (7 * k) := by rw [← pow_mul]
  have hd_eq : pointVal2P5 n k l ξ = val2 r.natAbs := by simp [pointVal2P5, hk, r]
  rw [hd_eq]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt

/-- Small-jump same-wall law for `p = 5` (`k_0 = 8`, `M_moat = 13`, `25 + 2^13 < 5^6`). -/
theorem black_step_small_jump_same_wall_p5 {n k l c : ℕ} (hk11 : 11 ≤ k) (hk : k ≤ n)
    (ξ : ZMod (5 ^ n))
    (hb1 : |symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l))| < (5 : ℤ) ^ (k - 8))
    (hb2 : |symRep (5 ^ (k - 2)) (projMod5Pow n (k - 2) (by omega) (ξ * (halfMod5Pow n) ^ (l + c)))| <
      (5 : ℤ) ^ (k - 10)) :
    symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l)) =
        (2 : ℤ) ^ c * symRep (5 ^ (k - 2)) (projMod5Pow n (k - 2) (by omega) (ξ * (halfMod5Pow n) ^ (l + c))) ∨
      14 ≤ c := by
  have : NeZero (5 ^ k) := neZero_five_pow k
  have : NeZero (5 ^ (k - 2)) := neZero_five_pow (k - 2)
  set r₁ := symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l))
  set r₂ := symRep (5 ^ (k - 2)) (projMod5Pow n (k - 2) (by omega) (ξ * (halfMod5Pow n) ^ (l + c)))
  by_cases h14 : 14 ≤ c
  · exact Or.inr h14
  · refine Or.inl ?_
    have hc_le : c ≤ 13 := by omega
    have hmod : (r₁ : ZMod (5 ^ (k - 2))) =
        (2 : ZMod (5 ^ (k - 2))) ^ c * (r₂ : ZMod (5 ^ (k - 2))) := by
      let ψ : ZMod (5 ^ k) →+* ZMod (5 ^ (k - 2)) :=
        ZMod.castHom (pow_dvd_pow 5 (by omega)) (ZMod (5 ^ (k - 2)))
      have hr1_z : (r₁ : ZMod (5 ^ (k - 2))) =
          projMod5Pow n (k - 2) (by omega) (ξ * (halfMod5Pow n) ^ l) := by
        have hcast := congrArg ψ (symRep_zmod (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l)))
        rw [projMod5Pow_comp (by omega) hk, map_intCast] at hcast
        exact hcast
      have hr2_z : (r₂ : ZMod (5 ^ (k - 2))) =
          projMod5Pow n (k - 2) (by omega) (ξ * (halfMod5Pow n) ^ (l + c)) :=
        symRep_zmod (5 ^ (k - 2)) _
      have hhalf := projMod5Pow_halfMod5Pow n (k - 2) (by omega)
      have hinv : (2 : ZMod (5 ^ (k - 2))) ^ c * (halfMod5Pow (k - 2)) ^ c = 1 := by
        rw [← mul_pow, two_mul_halfMod5Pow, one_pow]
      have hsplit2 : projMod5Pow n (k - 2) (by omega) (ξ * (halfMod5Pow n) ^ (l + c)) =
          projMod5Pow n (k - 2) (by omega) (ξ * (halfMod5Pow n) ^ l) * (halfMod5Pow (k - 2)) ^ c := by
        rw [pow_add, ← mul_assoc, map_mul, map_pow, hhalf]
      rw [hr1_z, hr2_z, hsplit2]
      calc projMod5Pow n (k - 2) (by omega) (ξ * halfMod5Pow n ^ l)
          = ((2 : ZMod (5 ^ (k - 2))) ^ c * (halfMod5Pow (k - 2)) ^ c) *
              projMod5Pow n (k - 2) (by omega) (ξ * halfMod5Pow n ^ l) := by rw [hinv, one_mul]
        _ = (2 : ZMod (5 ^ (k - 2))) ^ c *
              (projMod5Pow n (k - 2) (by omega) (ξ * halfMod5Pow n ^ l) * (halfMod5Pow (k - 2)) ^ c) := by ring
    have hdvd : ((5 ^ (k - 2) : ℕ) : ℤ) ∣ r₁ - (2 : ℤ) ^ c * r₂ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hmod
    have hpow13 : (2 : ℤ) ^ c ≤ 2 ^ 13 := pow_le_pow_right₀ (by norm_num) hc_le
    have hsplit_5 : (5 : ℤ) ^ (k - 2) = 5 ^ 8 * (5 : ℤ) ^ (k - 10) := by
      rw [← pow_add, show 8 + (k - 10) = k - 2 by omega]
    have hsplit_8 : (5 : ℤ) ^ (k - 8) = 25 * (5 : ℤ) ^ (k - 10) := by
      rw [show k - 8 = 2 + (k - 10) by omega, pow_add]; norm_num
    have hdiff_bd : |r₁ - (2 : ℤ) ^ c * r₂| < (5 : ℤ) ^ (k - 2) := by
      have htri : |r₁ - (2 : ℤ) ^ c * r₂| ≤ |r₁| + (2 : ℤ) ^ c * |r₂| := by
        have := abs_sub r₁ ((2 : ℤ) ^ c * r₂)
        rwa [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (2 : ℤ) ^ c by positivity)] at this
      have h2r : (2 : ℤ) ^ c * |r₂| ≤ (2 : ℤ) ^ 13 * (5 : ℤ) ^ (k - 10) :=
        mul_le_mul hpow13 hb2.le (abs_nonneg r₂) (by positivity)
      have h5p : (0 : ℤ) < (5 : ℤ) ^ (k - 10) := by positivity
      calc |r₁ - (2 : ℤ) ^ c * r₂| ≤ |r₁| + (2 : ℤ) ^ c * |r₂| := htri
        _ < (5 : ℤ) ^ (k - 8) + (2 : ℤ) ^ 13 * (5 : ℤ) ^ (k - 10) := by linarith
        _ = (25 + 2 ^ 13) * (5 : ℤ) ^ (k - 10) := by rw [hsplit_8]; ring
        _ < 5 ^ 6 * (5 : ℤ) ^ (k - 10) := by nlinarith
        _ < 5 ^ 8 * (5 : ℤ) ^ (k - 10) := by nlinarith
        _ = (5 : ℤ) ^ (k - 2) := hsplit_5.symm
    obtain ⟨q, hq⟩ := hdvd
    have hq' : r₁ - (2 : ℤ) ^ c * r₂ = (5 : ℤ) ^ (k - 2) * q := by simpa [Nat.cast_pow] using hq
    have hq0 : q = 0 := by
      by_contra hqne
      have h1q : 1 ≤ |q| := Int.one_le_abs hqne
      have h5nn : (0 : ℤ) ≤ (5 : ℤ) ^ (k - 2) := by positivity
      have hge : (5 : ℤ) ^ (k - 2) ≤ |(5 : ℤ) ^ (k - 2) * q| := by
        rw [abs_mul, abs_of_nonneg h5nn]; nlinarith
      rw [← hq'] at hge; omega
    rw [hq0, mul_zero] at hq'
    exact sub_eq_zero.mp hq'

/-! ## 2. Uniform White Contraction and Moat-Skip Bound on `[163/256, 327/512]` -/

/-- Uniform white-step contraction factor `ρ_w = √((1 + cos(2π / 5^8)) / 2) = cos(π / 5^8)`. -/
def whiteRhoP5 : ℝ :=
  Real.sqrt ((1 + Real.cos (2 * Real.pi / (5 ^ 8 : ℝ))) / 2)

/-- Effective pair-step discount factor `β_w(q₀) = 1 - 2 (1 - q₀)^2 q₀ (1 - ρ_w)`. -/
def whiteBetaP5 (q₀ : ℝ) : ℝ :=
  1 - 2 * (1 - q₀) ^ 2 * q₀ * (1 - whiteRhoP5)

private theorem whiteRhoP5_eq_cos : whiteRhoP5 = Real.cos (Real.pi / (5 ^ 8 : ℝ)) := by
  have hx0 : 0 ≤ Real.pi / (5 ^ 8 : ℝ) := by positivity
  have hx_pi2 : Real.pi / (5 ^ 8 : ℝ) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_nn : 0 ≤ Real.cos (Real.pi / (5 ^ 8 : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx_pi2⟩
  unfold whiteRhoP5
  have h2 : 2 * Real.pi / (5 ^ 8 : ℝ) = 2 * (Real.pi / (5 ^ 8 : ℝ)) := by ring
  rw [h2, Real.cos_two_mul, show (1 + (2 * Real.cos (Real.pi / (5 ^ 8 : ℝ)) ^ 2 - 1)) / 2 =
    Real.cos (Real.pi / (5 ^ 8 : ℝ)) ^ 2 by ring, Real.sqrt_sq hcos_nn]

theorem whiteRhoP5_pos_lt_one : 0 < whiteRhoP5 ∧ whiteRhoP5 < 1 := by
  rw [whiteRhoP5_eq_cos]
  have hx_pos : 0 < Real.pi / (5 ^ 8 : ℝ) := by positivity
  have hx_pi2 : Real.pi / (5 ^ 8 : ℝ) < Real.pi / 2 := by nlinarith [Real.pi_pos]
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx_pi2⟩, ?_⟩
  simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hx_pos

theorem whiteBetaP5_pos_lt_one {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) :
    0 < whiteBetaP5 q₀ ∧ whiteBetaP5 q₀ < 1 := by
  have ⟨hr0, hr1⟩ := whiteRhoP5_pos_lt_one
  have hp3_pos : 0 < 2 * (1 - q₀) ^ 2 * q₀ := by positivity
  have hp3_le : 2 * (1 - q₀) ^ 2 * q₀ ≤ 1 := by
    have h1 : 0 ≤ (1 - q₀) ^ 2 * (1 - 2 * q₀) + 2 * (1 - q₀) ^ 2 * q₀ := by nlinarith
    nlinarith [sq_nonneg (3 * q₀ - 1)]
  unfold whiteBetaP5
  constructor <;> nlinarith

private theorem sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hcos : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
    have hderiv : ∀ t, HasDerivAt g (-Real.sin t + t) t := fun t => by
      have h1 := Real.hasDerivAt_cos t
      have h2 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
      convert h1.sub h2 using 1; ring
    have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(hderiv t).deriv]; linarith [Real.sin_le (show 0 ≤ t by exact le_of_lt (by simpa using ht))]
    intro t ht; have := hmono (Set.mem_Ici.mpr le_rfl) ht ht; simp [g] at this; linarith
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hderiv : ∀ t, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := fun t => by
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (3 * t ^ 2 / 6) t :=
        (hasDerivAt_pow 3 t).div_const 6
      have hsub := (hasDerivAt_id t).sub hp
      convert hsub using 1
      · funext s; simp [sub_eq_add_neg]
      · ring
    exact (Real.hasDerivAt_sin t).sub h2
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (by fun_prop) (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [(hderiv t).deriv]; linarith [hcos t (le_of_lt (by simpa using ht))]
  have := hmono (Set.mem_Ici.mpr le_rfl) hx hx; simp [f] at this; linarith

/-- Uniform lower bound `1 - whiteBetaP5 q₀ ≥ 5 / 10 ^ 12` for all `q₀ ∈ [163/256, 327/512]`. -/
theorem one_sub_whiteBetaP5_ge_uniform {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    (5 : ℝ) / 10 ^ 12 ≤ 1 - whiteBetaP5 q₀ := by
  set x : ℝ := Real.pi / (5 ^ 8 : ℝ)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_gt : (314 / 100 : ℝ) / (5 ^ 8 : ℝ) < x :=
    div_lt_div_of_pos_right (by linarith [Real.pi_gt_d2]) (by positivity)
  have hx_lt : x < (1 : ℝ) / 1000 := by
    dsimp [x]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_lt_four]
  have h1_sub_rho : (4999 / 10000 : ℝ) * x ^ 2 ≤ 1 - whiteRhoP5 := by
    rw [whiteRhoP5_eq_cos]
    have hcos_half : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    have hsin_lb := sin_ge_sub_cube_div_six (by linarith : 0 ≤ x / 2)
    have hlin : (x / 2) * (99995 / 100000) ≤ Real.sin (x / 2) := by
      have : (x / 2) ^ 3 / 6 ≤ (x / 2) * (5 / 100000) := by
        rw [show (x / 2) ^ 3 = (x / 2) * (x / 2) ^ 2 by ring]; nlinarith
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hlin 2
    rw [hcos_half]; nlinarith
  have hx2_lb : ((314 / 100 : ℝ) / (5 ^ 8 : ℝ)) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx_gt.le 2
  have hp3_lb : 2 * (1 - (327 / 512 : ℝ)) ^ 2 * (327 / 512) ≤ 2 * (1 - q₀) ^ 2 * q₀ := by
    have heq : 2 * (1 - q₀) ^ 2 * q₀ - 2 * (1 - (327 / 512 : ℝ)) ^ 2 * (327 / 512) =
        2 * (327 / 512 - q₀) * (-q₀ ^ 2 + (2 - 327 / 512) * q₀ - (1 - 327 / 512) ^ 2) := by ring
    have : 0 ≤ 2 * (327 / 512 - q₀) * (-q₀ ^ 2 + (2 - 327 / 512) * q₀ - (1 - 327 / 512) ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hprod : (2 * (1 - (327 / 512 : ℝ)) ^ 2 * (327 / 512)) *
      ((4999 / 10000 : ℝ) * ((314 / 100 : ℝ) / (5 ^ 8 : ℝ)) ^ 2) ≤ 1 - whiteBetaP5 q₀ := by
    unfold whiteBetaP5; rw [show 1 - (1 - 2 * (1 - q₀) ^ 2 * q₀ * (1 - whiteRhoP5)) = 2 * (1 - q₀) ^ 2 * q₀ * (1 - whiteRhoP5) by ring]
    exact mul_le_mul hp3_lb ((mul_le_mul_of_nonneg_left hx2_lb (by norm_num)).trans h1_sub_rho) (by positivity) (by positivity)
  exact (by norm_num : (5 : ℝ) / 10 ^ 12 ≤ _).trans hprod

/-- Uniform crude moat-skip ratio `P(c ≥ d + 14) ≤ (1/2) * pascalWQ0 q₀ (d + 2)` on
    `[163/256, 327/512]` (matching `M_moat = 13`). -/
theorem geomPairExpectQ0_moat_skip_le_p5 {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    (d : ℕ) : geomPairExpectQ0 q₀ (fun c => if d + 14 ≤ c then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) * pascalWQ0 q₀ (d + 2) := by
  have hq0 : 0 ≤ q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have hpref : ∑ i ∈ Finset.range (d + 14), pascalWQ0 q₀ i * (if d + 14 ≤ i then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [show ¬ d + 14 ≤ i by have := Finset.mem_range.mp hi; omega]
  have htail_sum : HasSum (fun k : ℕ => pascalWQ0 q₀ (k + (d + 14)) *
      (if d + 14 ≤ k + (d + 14) then (1 : ℝ) else 0)) (q₀ ^ (d + 12) * (((d + 12 : ℕ) : ℝ) * (1 - q₀) + 1)) := by
    have hfn : (fun k : ℕ => pascalWQ0 q₀ (k + (d + 14)) * (if d + 14 ≤ k + (d + 14) then (1 : ℝ) else 0)) =
        fun k => ((1 - q₀) ^ 2 * q₀ ^ (d + 12)) * (((d + 12 : ℕ) : ℝ) * q₀ ^ k + ((k + 1 : ℕ) : ℝ) * q₀ ^ k) := by
      ext k; unfold pascalWQ0; rw [ite_eq_left (by omega), ite_eq_left (by omega), mul_one,
        show k + (d + 14) - 1 = (d + 12) + (k + 1) by omega, show k + (d + 14) - 2 = (d + 12) + k by omega, pow_add]; push_cast; ring
    rw [hfn]; convert (((hasSum_geometric_of_lt_one hq0 hq1).mul_left ((d + 12 : ℕ) : ℝ)).add
      (hasSum_coe_add_one_mul_pow hq0 hq1)).mul_left ((1 - q₀) ^ 2 * q₀ ^ (d + 12)) using 1
    field_simp [sub_ne_zero.mpr hq1.ne']
  have hsum_b : Summable (fun b : ℕ => pascalWQ0 q₀ b * (if d + 14 ≤ b then (1 : ℝ) else 0)) :=
    Summable.of_nonneg_of_le (fun b => mul_nonneg (pascalWQ0_nonneg hq0 b) (by split_ifs <;> norm_num))
      (fun b => mul_le_of_le_one_right (pascalWQ0_nonneg hq0 b) (by split_ifs <;> norm_num))
      (hasSum_pascalWQ0 hq0 hq1).summable
  have hs_eq := (hasSum_nat_add_iff' (d + 14)).mpr hsum_b.hasSum
  rw [hpref, sub_zero] at hs_eq
  rw [geomPairExpectQ0_eq_pascal_tsum, hs_eq.unique htail_sum]
  rw [show pascalWQ0 q₀ (d + 2) = ((d + 1 : ℕ) : ℝ) * (1 - q₀) ^ 2 * q₀ ^ d by
    unfold pascalWQ0; rw [ite_eq_left (by omega), show d + 2 - 1 = d + 1 by omega, show d + 2 - 2 = d by omega]]
  rw [pow_add]
  have hc0 : q₀ ^ 12 * (12 * (1 - q₀) + 1) ≤ (1 / 2 : ℝ) * (1 - q₀) ^ 2 :=
    (mul_le_mul (pow_le_pow_left₀ hq0 hhi 12) (by linarith : 12 * (1 - q₀) + 1 ≤ 12 * (1 - 163 / 256) + 1) (by positivity) (by positivity)).trans
      ((by norm_num : (327 / 512 : ℝ) ^ 12 * _ ≤ (1 / 2) * (1 - 327 / 512) ^ 2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) 2) (by norm_num)))
  have hc1 : q₀ ^ 12 * (1 - q₀) ≤ (1 / 2 : ℝ) * (1 - q₀) ^ 2 := by
    have h2q : q₀ ^ 12 ≤ (1 / 2 : ℝ) * (1 - q₀) := (pow_le_pow_left₀ hq0 hhi 12).trans ((by norm_num : (327 / 512 : ℝ) ^ 12 ≤ (1 / 2) * (1 - 327 / 512)).trans (by linarith)); nlinarith
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  calc q₀ ^ d * q₀ ^ 12 * ((((d + 12 : ℕ) : ℝ) * (1 - q₀)) + 1)
      = q₀ ^ d * (q₀ ^ 12 * (((d : ℝ) + 12) * (1 - q₀) + 1)) := by push_cast; ring
    _ ≤ q₀ ^ d * ((1 / 2 : ℝ) * ((d : ℝ) + 1) * (1 - q₀) ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hq0 d)
    _ = (1 / 2 : ℝ) * (((d + 1 : ℕ) : ℝ) * (1 - q₀) ^ 2 * q₀ ^ d) := by push_cast; ring

/-! ## 3. Twisted `p = 5` Pair-Step Supermartingale Reduction -/

/-- Pair-average contraction factor mod `5 ^ k` for pair sum `c = a₁ + a₂ ≥ 2`. -/
def geomPairFactorP5 (n k L c : ℕ) (ξ : ZMod (5 ^ n)) : ℝ :=
  if c < 2 then 1 else
    if hk : k ≤ n then
      ((c - 1 : ℝ)⁻¹) *
        ‖∑ i ∈ Finset.range (c - 1),
          stdChar (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ (L + i + 1)))‖
    else 1

theorem geomPairFactorP5_nonneg (n k L c : ℕ) (ξ : ZMod (5 ^ n)) : 0 ≤ geomPairFactorP5 n k L c ξ := by
  unfold geomPairFactorP5; split_ifs with hc hk
  · norm_num
  · exact mul_nonneg (inv_nonneg.mpr (by
      have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.le_of_not_lt hc
      linarith)) (norm_nonneg _)
  · norm_num

theorem geomPairFactorP5_le_one (n k L c : ℕ) (ξ : ZMod (5 ^ n)) : geomPairFactorP5 n k L c ξ ≤ 1 := by
  unfold geomPairFactorP5; split_ifs with hc hk
  · exact le_rfl
  · have hpos : (0 : ℝ) < (c : ℝ) - 1 := by
      have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.le_of_not_lt hc
      linarith
    rw [inv_mul_le_one₀ hpos]
    exact (norm_sum_le _ _).trans_eq (by simp [norm_stdChar, Nat.cast_sub (by have := Nat.le_of_not_lt hc; omega : 1 ≤ c)])
  · exact le_rfl

private theorem stdChar_add_le_two_whiteRhoP5 {M : ℕ} [NeZero M] (z₁ z₂ : ZMod M)
    (hge : (M : ℝ) ≤ (5 ^ 8 : ℝ) * ((|symRep M (z₁ - z₂)| : ℤ) : ℝ)) :
    ‖stdChar M z₁ + stdChar M z₂‖ ≤ 2 * whiteRhoP5 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hfac : stdChar M z₁ + stdChar M z₂ = stdChar M z₂ * (stdChar M (z₁ - z₂) + 1) := by
    conv_lhs => rw [show z₁ = z₂ + (z₁ - z₂) by ring, stdChar_add]
    ring
  rw [hfac, norm_mul, norm_stdChar, one_mul]
  set r : ℤ := symRep M (z₁ - z₂)
  set θ : ℝ := 2 * Real.pi * (r : ℝ) / (M : ℝ)
  have hchar : stdChar M (z₁ - z₂) = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hdiff : ((z₁ - z₂).val : ℂ) = (r : ℂ) ∨ ((z₁ - z₂).val : ℂ) = (r : ℂ) + (M : ℂ) := by
      dsimp [r, symRep]; split_ifs <;> [left; right] <;> push_cast <;> ring
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    unfold stdChar θ
    rcases hdiff with h | h
    · rw [h]; push_cast; ring_nf
    · rw [h, show 2 * Real.pi * Complex.I * ((r : ℂ) + (M : ℂ)) / (M : ℂ) =
        (2 * Real.pi * (r : ℝ) / (M : ℝ) : ℝ) * Complex.I + 2 * Real.pi * Complex.I by
          push_cast; field_simp [hM0], Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hnorm_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 = 2 + 2 * Real.cos θ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.normSq_one, map_one, mul_one,
      Complex.exp_ofReal_mul_I_re]; ring
  have hθ_le : |θ| ≤ Real.pi := by
    have h2r : 2 * ((|r| : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast two_mul_abs_symRep_le M (z₁ - z₂)
    dsimp [θ]; rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
    have hrc : |(r : ℝ)| = ((|r| : ℤ) : ℝ) := by exact_mod_cast (rfl : |r| = |r|)
    rw [hrc]; nlinarith [Real.pi_pos]
  have hθ_ge : 2 * Real.pi / (5 ^ 8 : ℝ) ≤ |θ| := by
    dsimp [θ]; rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, abs_of_pos hM_pos, div_le_div_iff₀ (by positivity) hM_pos]
    have hrc : |(r : ℝ)| = ((|r| : ℤ) : ℝ) := by exact_mod_cast (rfl : |r| = |r|)
    rw [hrc]; nlinarith [Real.pi_pos, hge]
  have hcos_le : Real.cos θ ≤ Real.cos (2 * Real.pi / (5 ^ 8 : ℝ)) := by
    rw [show Real.cos θ = Real.cos |θ| by rcases le_total 0 θ with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_nonpos h, Real.cos_neg]]]
    rcases eq_or_lt_of_le hθ_ge with heq | hlt
    · rw [heq]
    · exact (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hθ_le hlt).le
  refine (Real.le_sqrt_of_sq_le (by rw [hchar, hnorm_sq]; linarith :
    ‖stdChar M (z₁ - z₂) + 1‖ ^ 2 ≤ 4 * ((1 + Real.cos (2 * Real.pi / (5 ^ 8 : ℝ))) / 2))).trans_eq ?_
  unfold whiteRhoP5
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem geomPairFactorP5_white_three_le {n k L : ℕ} (_hk9 : 9 ≤ k) (hk : k ≤ n) (ξ : ZMod (5 ^ n))
    (hwhite : (5 : ℤ) ^ (k - 8) ≤
      |symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ (L + 2)))|) :
    geomPairFactorP5 n k L 3 ξ ≤ whiteRhoP5 := by
  unfold geomPairFactorP5; rw [ite_eq_right (by omega), dite_eq_left hk]
  have hsum2 : (∑ i ∈ Finset.range (3 - 1),
      stdChar (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ (L + i + 1)))) =
      stdChar (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ (L + 0 + 1))) +
        stdChar (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ (L + 1 + 1))) := by
    rw [show (3 : ℕ) - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum2, show ((3 : ℕ) : ℝ) - 1 = (2 : ℝ) by norm_num]
  have hdiff : projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ (L + 0 + 1)) -
      projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ (L + 1 + 1)) =
      projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ (L + 2)) := by
    rw [← map_sub]; congr 1; rw [add_zero, show L + 1 + 1 = L + 2 by omega]
    calc ξ * (halfMod5Pow n) ^ (L + 1) - ξ * (halfMod5Pow n) ^ (L + 2)
        = ξ * (halfMod5Pow n) ^ L * (halfMod5Pow n - (halfMod5Pow n) ^ 2) := by
          rw [pow_add, pow_add, pow_one]; ring
      _ = ξ * (halfMod5Pow n) ^ (L + 2) := by rw [halfMod5Pow_sub_sq, pow_add, mul_assoc]
  have : NeZero (5 ^ k) := neZero_five_pow k
  have hpow5 : ((5 ^ k : ℕ) : ℝ) ≤ (5 ^ 8 : ℝ) *
      ((|symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ (L + 2)))| : ℤ) : ℝ) := by
    have h1 : ((5 ^ k : ℕ) : ℝ) = (5 ^ 8 : ℝ) * (5 : ℝ) ^ (k - 8) := by
      push_cast; rw [← pow_add, show 8 + (k - 8) = k by omega]
    have h2 : (5 : ℝ) ^ (k - 8) ≤
        ((|symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ (L + 2)))| : ℤ) : ℝ) := by
      exact_mod_cast hwhite
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) 8]
  rw [← hdiff] at hpow5
  calc (2 : ℝ)⁻¹ * _ ≤ (2 : ℝ)⁻¹ * (2 * whiteRhoP5) :=
        mul_le_mul_of_nonneg_left (stdChar_add_le_two_whiteRhoP5 _ _ hpow5) (by norm_num)
    _ = whiteRhoP5 := by ring

private theorem stdChar_mul_five_pow {n t : ℕ} (ht : t ≤ n) (z : ZMod (5 ^ n)) :
    stdChar (5 ^ n) ((5 : ZMod (5 ^ n)) ^ t * z) =
      stdChar (5 ^ (n - t)) (projMod5Pow n (n - t) (Nat.sub_le n t) z) := by
  have : NeZero (5 ^ n) := neZero_five_pow n
  have : NeZero (5 ^ (n - t)) := neZero_five_pow (n - t)
  have hleft : ((5 : ZMod (5 ^ n)) ^ t * z) = ((5 ^ t * z.val : ℕ) : ZMod (5 ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    push_cast; rfl
  have hright : projMod5Pow n (n - t) (Nat.sub_le n t) z = (z.val : ZMod (5 ^ (n - t))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]; exact map_natCast _ _
  rw [hleft, hright, stdChar_natCast_eq_pow, pow_mul, stdChar_natCast_eq_pow]
  congr 1; rw [← Complex.exp_nat_mul]; congr 1
  have h5nt : ((5 ^ (n - t) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero (n - t) (by omega))
  have h5s : ((5 ^ n : ℕ) : ℂ) = ((5 ^ t : ℕ) : ℂ) * ((5 ^ (n - t) : ℕ) : ℂ) := by
    push_cast; rw [← pow_add, Nat.add_sub_cancel' ht]
  rw [h5s]; field_simp [h5nt]

private theorem norm_geomExpectQ0_pair_le_diag {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (F : ℕ → ℕ → ℂ) (hF : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1) :
    ‖geomExpectQ0 q₀ (fun a₁ => geomExpectQ0 q₀ (fun a₂ => F a₁ a₂))‖ ≤
      ∑' s : ℕ, ((1 - q₀) ^ 2 * q₀ ^ s) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ := by
  let w : ℕ → ℝ := fun k => (1 - q₀) * q₀ ^ k
  have hw0 : ∀ k, 0 ≤ w k := fun k => mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 k)
  have hsum_w := hasSum_q0_geom hq0 hq1
  have hsum_w_le : ∀ N, ∑ k ∈ Finset.range N, w k ≤ 1 := fun N =>
    (hsum_w.summable.sum_le_tsum (Finset.range N) fun k _ => hw0 k).trans_eq hsum_w.tsum_eq
  have htail_eq : ∀ N : ℕ, (∑' r : ℕ, w (r + N)) = q₀ ^ N := fun N => by
    have hfn : (fun r : ℕ => w (r + N)) = fun r => q₀ ^ N * w r := by
      ext r; dsimp [w]; rw [pow_add]; ring
    rw [hfn, tsum_mul_left, hsum_w.tsum_eq, mul_one]
  let G : ℕ → ℕ → ℂ := fun k₁ k₂ => ((w k₁ * w k₂ : ℝ) : ℂ) * F (k₁ + 1) (k₂ + 1)
  have hG_bd : ∀ k₁ k₂, ‖G k₁ k₂‖ ≤ w k₁ * w k₂ := fun k₁ k₂ => by
    dsimp [G]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hw0 k₁) (hw0 k₂))]
    exact mul_le_of_le_one_right (mul_nonneg (hw0 k₁) (hw0 k₂)) (hF _ _)
  have houter_sum : Summable (fun k₁ : ℕ => (w k₁ : ℂ) * geomExpectQ0 q₀ (fun a₂ => F (k₁ + 1) a₂)) :=
    Summable.of_norm_bounded (g := w) hsum_w.summable fun k₁ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 k₁)]
      exact mul_le_of_le_one_right (hw0 k₁) (geomExpectQ0_norm_le_one hq0 hq1 _ fun a₂ => hF _ a₂)
  have hRHS_sum : Summable (fun s : ℕ => ((1 - q₀) ^ 2 * q₀ ^ s) *
      ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖) :=
    Summable.of_norm_bounded (g := fun s => (((s + 1 : ℕ) : ℝ) * (1 - q₀) ^ 2 * q₀ ^ s) * 1)
      (summable_diag_pair_weights_q0 hq0 hq1 1) fun s => by
        rw [Real.norm_of_nonneg (by positivity)]
        have htri : ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ ≤ ((s + 1 : ℕ) : ℝ) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hF _ _).trans_eq (by simp))
        nlinarith [mul_nonneg (sq_nonneg (1 - q₀)) (pow_nonneg hq0 s)]
  let sq (N : ℕ) : ℂ := ∑ k₁ ∈ Finset.range N, (w k₁ : ℂ) * geomExpectQ0 q₀ (fun a₂ => F (k₁ + 1) a₂)
  have hsq_le : ∀ N : ℕ, ‖sq N‖ ≤
      (∑' s : ℕ, ((1 - q₀) ^ 2 * q₀ ^ s) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖) +
        4 * q₀ ^ N := fun N => by
    let sqT : ℂ := ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, G k₁ k₂
    let tri : ℂ := ∑ k₁ ∈ Finset.range (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂
    have h1 : ‖sq N - sqT‖ ≤ q₀ ^ N := by
      dsimp [sq, sqT]; rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k₁ _ => ?_).trans
        (by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (pow_nonneg hq0 N) (hsum_w_le N)))
      have hin : (w k₁ : ℂ) * geomExpectQ0 q₀ (fun a₂ => F (k₁ + 1) a₂) = ∑' k₂, G k₁ k₂ := by
        unfold geomExpectQ0; rw [← tsum_mul_left]; congr 1; funext k₂
        dsimp [G, w]; push_cast; ring
      have hsk : Summable (G k₁) := Summable.of_norm_bounded (g := fun k₂ => w k₁ * w k₂)
        (hsum_w.summable.mul_left (w k₁)) (hG_bd k₁)
      rw [hin, show (∑' k₂, G k₁ k₂) - ∑ k₂ ∈ Finset.range N, G k₁ k₂ = ∑' r, G k₁ (r + N) by
        rw [← hsk.sum_add_tsum_nat_add N]; ring]
      have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => hG_bd k₁ (r + N))
        ((summable_nat_add_iff N).mpr hsum_w.summable |>.mul_left (w k₁))
      exact (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum (fun r => hG_bd k₁ (r + N))
        (((summable_nat_add_iff N).mpr hsum_w.summable).mul_left (w k₁))).trans_eq
        (by rw [tsum_mul_left, htail_eq N]))
    have h2 : ‖sqT - tri‖ ≤ 3 * q₀ ^ N := by
      have hsplit : tri - sqT =
          (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂) +
            ∑ k₁ ∈ Finset.Ico N (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂ := by
        have h2N := (Finset.sum_range_add_sum_Ico (fun k₁ => ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂)
          (by omega : N ≤ 2 * N)).symm
        have hs : (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂) - sqT =
            ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂ := by
          dsimp [sqT]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
          have hlt : k₁ < N := Finset.mem_range.mp hk₁
          rw [← Finset.sum_range_add_sum_Ico (fun k₂ => G k₁ k₂) (by omega : N ≤ 2 * N - k₁)]; ring
        change tri = _ at h2N; rw [h2N, add_sub_right_comm, hs]
      rw [norm_sub_rev, hsplit]
      have ht1 : ‖∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂‖ ≤ q₀ ^ N := by
        have hrow : ∀ k₁ : ℕ, ‖∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂‖ ≤ w k₁ * q₀ ^ N := fun k₁ => by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k₂ _ => hG_bd k₁ k₂).trans ?_)
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (hw0 k₁)
          by_cases hle : N ≤ 2 * N - k₁
          · rw [Finset.sum_bij (s := Finset.Ico N (2 * N - k₁)) (t := Finset.range (2 * N - k₁ - N))
              (fun k₂ _ => k₂ - N)
              (fun _ h => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp h; omega))
              (fun _ h1 _ h2 he => by have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
              (fun r hr => ⟨r + N, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
              (fun k₂ hk₂ => by congr 1; exact (Nat.sub_add_cancel (Finset.mem_Ico.mp hk₂).1).symm)
              (g := fun r => w (r + N))]
            exact (((summable_nat_add_iff N).mpr hsum_w.summable).sum_le_tsum _ fun _ _ => hw0 _).trans_eq (htail_eq N)
          · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]; exact pow_nonneg hq0 N
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k₁ _ => hrow k₁).trans ?_)
        rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (pow_nonneg hq0 N) (hsum_w_le N)
      have ht2 : ‖∑ k₁ ∈ Finset.Ico N (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂‖ ≤ q₀ ^ N := by
        have hrow : ∀ k₁ : ℕ, ‖∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂‖ ≤ w k₁ := fun k₁ =>
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k₂ _ => hG_bd k₁ k₂).trans
            (by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (hw0 k₁) (hsum_w_le _)))
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k₁ _ => hrow k₁).trans ?_)
        rw [Finset.sum_bij (s := Finset.Ico N (2 * N)) (t := Finset.range N)
          (fun k₁ _ => k₁ - N)
          (fun _ h => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp h; omega))
          (fun _ h1 _ h2 he => by have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
          (fun r hr => ⟨r + N, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
          (fun k₁ hk₁ => by congr 1; exact (Nat.sub_add_cancel (Finset.mem_Ico.mp hk₁).1).symm)
          (g := fun r => w (r + N))]
        exact (((summable_nat_add_iff N).mpr hsum_w.summable).sum_le_tsum _ fun _ _ => hw0 _).trans_eq (htail_eq N)
      exact (norm_add_le _ _).trans (by linarith [pow_nonneg hq0 N])
    have h3 : ‖tri‖ ≤ ∑' s : ℕ, ((1 - q₀) ^ 2 * q₀ ^ s) *
        ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ := by
      rw [show tri = ∑ s ∈ Finset.range (2 * N), ∑ i ∈ Finset.range (s + 1), G i (s - i) from
        (sum_diag_eq_tri (2 * N) G).symm]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => le_of_eq ?_).trans
        (hRHS_sum.sum_le_tsum _ fun _ _ => by positivity))
      have hfac : ∑ i ∈ Finset.range (s + 1), G i (s - i) =
          (((1 - q₀) ^ 2 * q₀ ^ s : ℝ) : ℂ) * ∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < s + 1 := Finset.mem_range.mp hi
        dsimp [G, w]
        rw [show s - i + 1 = s + 1 - i by omega]
        have hpow : (q₀ : ℂ) ^ i * (q₀ : ℂ) ^ (s - i) = (q₀ : ℂ) ^ s := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        push_cast
        rw [show (1 - (q₀ : ℂ)) * (q₀ : ℂ) ^ i * ((1 - (q₀ : ℂ)) * (q₀ : ℂ) ^ (s - i)) =
          (1 - (q₀ : ℂ)) ^ 2 * ((q₀ : ℂ) ^ i * (q₀ : ℂ) ^ (s - i)) by ring, hpow]
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri_sq : ‖sq N‖ ≤ ‖sq N - sqT‖ + ‖sqT - tri‖ + ‖tri‖ := by
      calc ‖sq N‖ = ‖(sq N - sqT) + ((sqT - tri) + tri)‖ := by ring_nf
        _ ≤ ‖sq N - sqT‖ + ‖(sqT - tri) + tri‖ := norm_add_le _ _
        _ ≤ ‖sq N - sqT‖ + (‖sqT - tri‖ + ‖tri‖) := add_le_add le_rfl (norm_add_le _ _)
        _ = _ := by ring
    linarith
  set R_val : ℝ := ∑' s : ℕ, ((1 - q₀) ^ 2 * q₀ ^ s) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖
  have hRHS_tend : Tendsto (fun N : ℕ => R_val + 4 * q₀ ^ N) atTop (nhds R_val) := by
    simpa using (tendsto_const_nhds (x := R_val)).add ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (4 : ℝ))
  exact le_of_tendsto_of_tendsto houter_sum.hasSum.tendsto_sum_nat.norm hRHS_tend
    (Eventually.of_forall hsq_le)

/-- Number of white points `isWhiteP5 n (n - (t + 2 * j)) (L + C_j + 2) ξ` along `cs`. -/
def whiteCountP5 (n t L : ℕ) (ξ : ZMod (5 ^ n)) : List ℕ → ℕ
  | [] => 0
  | c :: cs =>
    (if isWhiteP5 n (n - t) (L + 2) ξ then 1 else 0) + whiteCountP5 n (t + 2) (L + c) ξ cs

private theorem syracTwistedShiftCharP5_pair_le_expect {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (θ : ℝ) (n t L m rem : ℕ) (ht : t ≤ n) (ξ : ZMod (5 ^ n)) :
    ‖syracTwistedShiftCharP5 q₀ θ n t L (2 * (m + 1) + rem) ξ‖ ≤
      geomPairExpectQ0 q₀ (fun c => geomPairFactorP5 n (n - t) L c ξ *
        ‖syracTwistedShiftCharP5 q₀ θ n (t + 2) (L + c) (2 * m + rem) ξ‖) := by
  let F : ℕ → ℕ → ℂ := fun a₁ a₂ =>
    Complex.exp (((θ * ((a₁ + a₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
      stdChar (5 ^ n) (ξ * (5 : ZMod (5 ^ n)) ^ t * (halfMod5Pow n) ^ (L + a₁)) *
      stdChar (5 ^ n) (ξ * (5 : ZMod (5 ^ n)) ^ (t + 1) * (halfMod5Pow n) ^ (L + a₁ + a₂)) *
        syracTwistedShiftCharP5 q₀ θ n (t + 2) (L + a₁ + a₂) (2 * m + rem) ξ
  have hdecomp : syracTwistedShiftCharP5 q₀ θ n t L (2 * (m + 1) + rem) ξ =
      geomExpectQ0 q₀ (fun a₁ => geomExpectQ0 q₀ (fun a₂ => F a₁ a₂)) := by
    unfold syracTwistedShiftCharP5
    rw [show 2 * (m + 1) + rem = ((2 * m + rem) + 1) + 1 by omega]
    simp only [geomTupleExpectQ0]; congr 1; funext a₁; congr 1; funext a₂
    have hcon : geomTupleExpectQ0 q₀ (2 * m + rem) (fun l =>
          Complex.exp (((θ * ((a₁ :: a₂ :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I) *
            stdChar (5 ^ n) (ξ * 5 ^ t * halfMod5Pow n ^ L * syracIterOffsetP5 (halfMod5Pow n) (a₁ :: a₂ :: l))) =
        geomTupleExpectQ0 q₀ (2 * m + rem) (fun l =>
          (Complex.exp (((θ * ((a₁ + a₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            stdChar (5 ^ n) (ξ * 5 ^ t * halfMod5Pow n ^ (L + a₁)) *
            stdChar (5 ^ n) (ξ * 5 ^ (t + 1) * halfMod5Pow n ^ (L + a₁ + a₂))) *
          (Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
            stdChar (5 ^ n) (ξ * 5 ^ (t + 2) * halfMod5Pow n ^ (L + a₁ + a₂) *
              syracIterOffsetP5 (halfMod5Pow n) l))) := by
      refine geomTupleExpectQ0_congr_len q₀ (2 * m + rem) _ _ fun l _ => ?_
      have : NeZero (5 ^ n) := neZero_five_pow n
      have htw : Complex.exp (((θ * ((a₁ :: a₂ :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((θ * ((a₁ + a₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; simp only [List.sum_cons]; push_cast; ring
      rw [htw]
      have hch : stdChar (5 ^ n) (ξ * 5 ^ t * halfMod5Pow n ^ L * syracIterOffsetP5 (halfMod5Pow n) (a₁ :: a₂ :: l)) =
          stdChar (5 ^ n) (ξ * 5 ^ t * halfMod5Pow n ^ (L + a₁)) *
            stdChar (5 ^ n) (ξ * 5 ^ (t + 1) * halfMod5Pow n ^ (L + a₁ + a₂)) *
            stdChar (5 ^ n) (ξ * 5 ^ (t + 2) * halfMod5Pow n ^ (L + a₁ + a₂) *
              syracIterOffsetP5 (halfMod5Pow n) l) := by
        rw [← stdChar_add, ← stdChar_add]; congr 1
        simp only [syracIterOffsetP5_cons, pow_add, pow_succ]; ring
      rw [hch]; ring
    rw [hcon, geomTupleExpectQ0_mul_left]; rfl
  have hF_bd : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1 := fun a₁ a₂ => by
    dsimp [F]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_stdChar, norm_stdChar]
    simpa using norm_syracTwistedShiftCharP5_le_one hq0 hq1 θ n (t + 2) (L + a₁ + a₂) (2 * m + rem) ξ
  have hpd := norm_geomExpectQ0_pair_le_diag hq0 hq1 F hF_bd
  rw [← hdecomp] at hpd
  refine hpd.trans_eq (by
    unfold geomPairExpectQ0; refine tsum_congr fun s => ?_
    have hsum_eq : ∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i) =
        (Complex.exp (((θ * ((s + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          stdChar (5 ^ n) (ξ * 5 ^ (t + 1) * halfMod5Pow n ^ (L + (s + 2))) *
          syracTwistedShiftCharP5 q₀ θ n (t + 2) (L + (s + 2)) (2 * m + rem) ξ) *
          ∑ i ∈ Finset.range (s + 1),
            stdChar (5 ^ (n - t)) (projMod5Pow n (n - t) (Nat.sub_le n t) (ξ * halfMod5Pow n ^ (L + i + 1))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : i < s + 1 := Finset.mem_range.mp hi
      have h1 : (i + 1) + (s + 1 - i) = s + 2 := by omega
      have h2 : L + (i + 1) + (s + 1 - i) = L + (s + 2) := by omega
      have hst : stdChar (5 ^ n) (ξ * 5 ^ t * halfMod5Pow n ^ (L + (i + 1))) =
          stdChar (5 ^ (n - t)) (projMod5Pow n (n - t) (Nat.sub_le n t) (ξ * halfMod5Pow n ^ (L + i + 1))) := by
        rw [show ξ * (5 : ZMod (5 ^ n)) ^ t * halfMod5Pow n ^ (L + (i + 1)) =
          (5 : ZMod (5 ^ n)) ^ t * (ξ * halfMod5Pow n ^ (L + i + 1)) by rw [add_assoc]; ring]
        exact stdChar_mul_five_pow ht _
      dsimp [F]; rw [h1, h2, hst]; ring
    rw [hsum_eq, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_stdChar, one_mul, one_mul]
    have hgf : geomPairFactorP5 n (n - t) L (s + 2) ξ = ((s + 1 : ℝ)⁻¹) *
        ‖∑ i ∈ Finset.range (s + 1),
          stdChar (5 ^ (n - t)) (projMod5Pow n (n - t) (Nat.sub_le n t) (ξ * halfMod5Pow n ^ (L + i + 1)))‖ := by
      unfold geomPairFactorP5; rw [ite_eq_right (by omega), dite_eq_left (Nat.sub_le n t),
        show ((s + 2 : ℕ) : ℝ) - 1 = (s : ℝ) + 1 by push_cast; ring, show s + 2 - 1 = s + 1 by omega]
    dsimp only; rw [hgf]; push_cast; field_simp [show (s : ℝ) + 1 ≠ 0 by positivity])

/-- Twisted `p = 5` supermartingale reduction: bounds `‖syracTwistedShiftCharP5‖` uniformly
    in `θ : ℝ` by `whiteBetaP5 q₀ ^ R + ℙ_{q₀}(whiteCountP5 < R)`. -/
theorem norm_syracTwistedCharAtP5_shift_le_pair_expect {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (θ : ℝ) (n t L m rem R : ℕ) (htm : t + 2 * m ≤ n) (ξ : ZMod (5 ^ n)) :
    ‖syracTwistedShiftCharP5 q₀ θ n t L (2 * m + rem) ξ‖ ≤
      whiteBetaP5 q₀ ^ R + geomPairTupleExpectQ0 q₀ m (fun cs => if whiteCountP5 n t L ξ cs < R then 1 else 0) := by
  have hρ0 := whiteRhoP5_pos_lt_one.1.le; have hρ1 := whiteRhoP5_pos_lt_one.2.le
  have hβ0 : 0 ≤ whiteBetaP5 q₀ := by
    have hp3 : 2 * (1 - q₀) ^ 2 * q₀ ≤ 1 := by
      have h1 : (1 - q₀) ^ 2 ≤ 1 - q₀ := by nlinarith
      have h2 : q₀ * (1 - q₀) ≤ 1 / 4 := by nlinarith [sq_nonneg (q₀ - 1 / 2)]
      nlinarith
    unfold whiteBetaP5; nlinarith
  have hβ1 : whiteBetaP5 q₀ ≤ 1 := by unfold whiteBetaP5; nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (1 - q₀)) hq0) (sub_nonneg.mpr hρ1)]
  induction m generalizing t L R with
  | zero =>
    have hbd1 := norm_syracTwistedShiftCharP5_le_one hq0 hq1 θ n t L (2 * 0 + rem) ξ
    cases R with
    | zero =>
      simp only [pow_zero]
      linarith [geomPairTupleExpectQ0_nonneg hq0 (m := 0) (G := fun cs => if whiteCountP5 n t L ξ cs < 0 then (1 : ℝ) else 0) fun _ _ _ => by split_ifs <;> norm_num]
    | succ R' =>
      simp only [geomPairTupleExpectQ0, whiteCountP5, Nat.zero_lt_succ, ↓reduceIte]; linarith [pow_nonneg hβ0 (R' + 1)]
  | succ m ih =>
    cases R with
    | zero =>
      simp only [pow_zero]
      linarith [norm_syracTwistedShiftCharP5_le_one hq0 hq1 θ n t L (2 * (m + 1) + rem) ξ,
        geomPairTupleExpectQ0_nonneg hq0 (m := m + 1) (G := fun cs => if whiteCountP5 n t L ξ cs < 0 then (1 : ℝ) else 0) fun _ _ _ => by split_ifs <;> norm_num]
    | succ R' =>
      have hpair := syracTwistedShiftCharP5_pair_le_expect hq0 hq1 θ n t L m rem (by omega) ξ
      let rest : ℕ → ℝ := fun c => ‖syracTwistedShiftCharP5 q₀ θ n (t + 2) (L + c) (2 * m + rem) ξ‖
      let ind : ℕ → ℝ := fun c => geomPairTupleExpectQ0 q₀ m (fun cs => if whiteCountP5 n t L ξ (c :: cs) < R' + 1 then (1 : ℝ) else 0)
      have hrest : ∀ c, 2 ≤ c → 0 ≤ rest c ∧ rest c ≤ 1 := fun c _ => ⟨norm_nonneg _, norm_syracTwistedShiftCharP5_le_one hq0 hq1 θ n (t + 2) (L + c) (2 * m + rem) ξ⟩
      have hind : ∀ c, 2 ≤ c → 0 ≤ ind c ∧ ind c ≤ 1 := fun c _ =>
        ⟨geomPairTupleExpectQ0_nonneg hq0 fun _ _ _ => by split_ifs <;> norm_num, geomPairTupleExpectQ0_le_const hq0 hq1 m 1 _ fun _ _ _ => by split_ifs <;> constructor <;> norm_num⟩
      change ‖syracTwistedShiftCharP5 q₀ θ n t L (2 * (m + 1) + rem) ξ‖ ≤ geomPairExpectQ0 q₀ (fun c => geomPairFactorP5 n (n - t) L c ξ * rest c) at hpair
      change ‖syracTwistedShiftCharP5 q₀ θ n t L (2 * (m + 1) + rem) ξ‖ ≤ whiteBetaP5 q₀ ^ (R' + 1) + geomPairExpectQ0 q₀ ind
      by_cases hw : isWhiteP5 n (n - t) (L + 2) ξ
      · rcases hw with ⟨hk_le, hk9, hwhite⟩
        let wf : ℕ → ℝ := fun c => if c = 3 then whiteRhoP5 else 1
        have hstep := geomPairExpectQ0_mono_of_bd hq0 hq1 2 (f := fun c => geomPairFactorP5 n (n - t) L c ξ * rest c)
          (g := fun c => wf c * whiteBetaP5 q₀ ^ R' + ind c)
          (fun c hc => mul_nonneg (geomPairFactorP5_nonneg n (n - t) L c ξ) (hrest c hc).1)
          (fun c hc => by
            have hwf_ge : geomPairFactorP5 n (n - t) L c ξ ≤ wf c := by dsimp [wf]; split_ifs with h3 <;> [exact h3 ▸ geomPairFactorP5_white_three_le hk9 hk_le ξ hwhite; exact geomPairFactorP5_le_one _ _ _ _ _]
            have hwf0 : 0 ≤ wf c := by dsimp [wf]; split_ifs <;> linarith
            have hwf1 : wf c ≤ 1 := by dsimp [wf]; split_ifs <;> linarith
            have hrec := ih (t + 2) (L + c) R' (by omega)
            have hwt : isWhiteP5 n (n - t) (L + 2) ξ := ⟨hk_le, hk9, hwhite⟩
            have hcg : geomPairTupleExpectQ0 q₀ m (fun cs => if whiteCountP5 n (t + 2) (L + c) ξ cs < R' then (1 : ℝ) else 0) = ind c :=
              geomPairTupleExpectQ0_congr_len q₀ m _ _ fun cs _ _ => by
                simp only [whiteCountP5, hwt, ↓reduceIte]; by_cases hlt : whiteCountP5 n (t + 2) (L + c) ξ cs < R' <;> [rw [ite_eq_left hlt, ite_eq_left (by omega)]; rw [ite_eq_right hlt, ite_eq_right (by omega)]]
            rw [hcg] at hrec
            exact (mul_le_mul_of_nonneg_right hwf_ge (hrest c hc).1).trans
              ((mul_le_mul_of_nonneg_left hrec hwf0).trans (by rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left (hind c hc).1 hwf1))))
          (fun c hc => by
            have hwf1 : wf c ≤ 1 := by dsimp [wf]; split_ifs <;> linarith
            have hwb : wf c * whiteBetaP5 q₀ ^ R' ≤ 1 :=
              (mul_le_of_le_one_left (pow_nonneg hβ0 R') hwf1).trans (pow_le_one₀ hβ0 hβ1)
            linarith [(hind c hc).2])
        refine hpair.trans (hstep.trans_eq ?_)
        rw [geomPairExpectQ0_add_of_bd hq0 hq1 1 (fun c _ => ⟨mul_nonneg (by dsimp [wf]; split_ifs <;> linarith) (pow_nonneg hβ0 R'),
          (mul_le_of_le_one_left (pow_nonneg hβ0 R') (by dsimp [wf]; split_ifs <;> linarith)).trans (pow_le_one₀ hβ0 hβ1)⟩) hind]
        congr 1; rw [geomPairExpectQ0_eq_pascal_tsum]
        have hs1 := (hasSum_pascalWQ0 hq0 hq1).summable.mul_right (whiteBetaP5 q₀ ^ R')
        have hsub : (fun b : ℕ => pascalWQ0 q₀ b * (wf b * whiteBetaP5 q₀ ^ R')) = fun b => pascalWQ0 q₀ b * whiteBetaP5 q₀ ^ R' - if b = 3 then pascalWQ0 q₀ 3 * ((1 - whiteRhoP5) * whiteBetaP5 q₀ ^ R') else 0 := by
          ext b; by_cases hb : b = 3
          · subst hb; simp [wf]; ring
          · simp [wf, hb]
        rw [hsub, hs1.tsum_sub (summable_of_ne_finset_zero (s := {3}) fun b hb => ite_eq_right fun h => hb (Finset.mem_singleton.mpr h)),
          tsum_mul_right, (hasSum_pascalWQ0 hq0 hq1).tsum_eq, one_mul, tsum_ite_eq 3, pascalWQ0_three, pow_succ' (whiteBetaP5 q₀) R']
        unfold whiteBetaP5; ring
      · have hstep := geomPairExpectQ0_mono_of_bd hq0 hq1 2 (f := fun c => geomPairFactorP5 n (n - t) L c ξ * rest c)
          (g := fun c => whiteBetaP5 q₀ ^ (R' + 1) + ind c)
          (fun c hc => mul_nonneg (geomPairFactorP5_nonneg n (n - t) L c ξ) (hrest c hc).1)
          (fun c hc => by
            have hrec := ih (t + 2) (L + c) (R' + 1) (by omega)
            rw [geomPairTupleExpectQ0_congr_len q₀ m _ (fun cs => if whiteCountP5 n t L ξ (c :: cs) < R' + 1 then (1 : ℝ) else 0) fun cs _ _ => by simp only [whiteCountP5, hw, ↓reduceIte, zero_add]] at hrec
            exact (mul_le_of_le_one_left (hrest c hc).1 (geomPairFactorP5_le_one _ _ _ _ _)).trans hrec)
          (fun c hc => by linarith [pow_le_one₀ hβ0 hβ1 (n := R' + 1), (hind c hc).2])
        exact hpair.trans (hstep.trans_eq (by rw [geomPairExpectQ0_add_of_bd hq0 hq1 1 (fun _ _ => ⟨pow_nonneg hβ0 (R' + 1), pow_le_one₀ hβ0 hβ1⟩) hind, geomPairExpectQ0_const hq0 hq1]))

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7P5TriangleWhiteMoat.lean | Approved | 2026-12-28 -/
