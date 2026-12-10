/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import CollatzAnalytic.LowPassFourierCore
import CollatzAnalytic.WassersteinIntervalCore

/-!
# Supporting Core: Discrete Fejér-Triangle Short-Interval Kernel (`Track 27A`)

Isolates the zero-Parseval non-negative discrete Fejér-triangle kernel `fejerTriangle` on
`ZMod (2 ^ L)`:
1. `boxInd`, `fejerTriangle`, `fejerTriangle_nonneg`, `fejerTriangle_zero_eq_one`.
2. `dftZMod_fejerTriangle_eq`: exact non-negative real DFT `‖boxInd̂(ξ)‖^2 / Q`.
3. `fejerTriangle_ge_half_on_dyadic` & `fejerTriangle_short_interval_low_pass_bound`:
   zero-Parseval dyadic short-interval bound using `∑ ξ, ‖K̂(ξ)‖ = 2^L` and geometric-sum
   tail decay `1 / (circDist L ξ)^2`.
-/

namespace CollatzAnalytic.FejerShortIntervalCore

open scoped BigOperators
open Real
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore

private instance instNeZeroTwoPowFSI (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-- Interval indicator `[0, Q)` on `ZMod (2 ^ L)`. -/
def boxInd (L Q : ℕ) (x : ZMod (2 ^ L)) : ℝ :=
  if x.val < Q then 1 else 0

/-- Self-convolution Fejér-triangle kernel `(1 / Q) ∑ u, boxInd u * boxInd (u - x)`. -/
noncomputable def fejerTriangle (L Q : ℕ) (x : ZMod (2 ^ L)) : ℝ :=
  (1 / (Q : ℝ)) * ∑ u : ZMod (2 ^ L), boxInd L Q u * boxInd L Q (u - x)

lemma fejerTriangle_nonneg (L Q : ℕ) (x : ZMod (2 ^ L)) : 0 ≤ fejerTriangle L Q x := by
  unfold fejerTriangle boxInd
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))

private lemma card_boxInd_lt_eq {L Q : ℕ} (hQL : Q ≤ 2 ^ L) :
    (Finset.univ.filter (fun u : ZMod (2 ^ L) => u.val < Q)).card = Q := by
  have heq : Finset.univ.filter (fun u : ZMod (2 ^ L) => u.val < Q) =
      (Finset.range Q).image (fun k : ℕ => (k : ZMod (2 ^ L))) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hu; exact ⟨u.val, hu, ZMod.natCast_zmod_val u⟩
    · rintro ⟨k, hk, hku⟩; rw [← hku, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hk hQL)]; exact hk
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk₁) hQL),
    ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk₂) hQL)] at hv
  exact hv

private lemma fejerTriangle_eq_card_div (L Q : ℕ) (y : ZMod (2 ^ L)) :
    fejerTriangle L Q y =
      ((Finset.univ.filter (fun u : ZMod (2 ^ L) => u.val < Q ∧ (u - y).val < Q)).card : ℝ) / (Q : ℝ) := by
  unfold fejerTriangle boxInd
  have hterm : ∀ u : ZMod (2 ^ L),
      (if u.val < Q then (1 : ℝ) else 0) * (if (u - y).val < Q then 1 else 0) =
        if u.val < Q ∧ (u - y).val < Q then 1 else 0 := fun u => by split_ifs <;> simp_all
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

lemma fejerTriangle_zero_eq_one {L Q : ℕ} (hQ1 : 1 ≤ Q) (hQL : Q ≤ 2 ^ L) :
    fejerTriangle L Q 0 = 1 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  rw [fejerTriangle_eq_card_div]
  simp only [sub_zero, and_self, card_boxInd_lt_eq hQL]
  field_simp [hQ_pos.ne']

lemma dftZMod_fejerTriangle_eq (L Q : ℕ) (ξ : ZMod (2 ^ L)) :
    dftZMod L (fejerTriangle L Q) ξ = (((‖dftZMod L (boxInd L Q) ξ‖ ^ 2 / (Q : ℝ)) : ℝ) : ℂ) := by
  have hnormSq : ((‖dftZMod L (boxInd L Q) ξ‖ ^ 2 : ℝ) : ℂ) =
      dftZMod L (boxInd L Q) ξ * star (dftZMod L (boxInd L Q) ξ) := by
    rw [← Complex.normSq_eq_norm_sq]
    change (Complex.normSq (dftZMod L (boxInd L Q) ξ) : ℂ) =
      dftZMod L (boxInd L Q) ξ * (starRingEnd ℂ) (dftZMod L (boxInd L Q) ξ)
    exact (Complex.mul_conj _).symm
  have hstar : star (dftZMod L (boxInd L Q) ξ) =
      ∑ v : ZMod (2 ^ L), (boxInd L Q v : ℂ) * eZMod L (-(ξ * v)) := by
    unfold dftZMod
    simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun v _ => by
      change (boxInd L Q v : ℂ) * star (eZMod L (ξ * v)) = (boxInd L Q v : ℂ) * eZMod L (-(ξ * v))
      rw [star_eZMod]
  have hrhs : ((((‖dftZMod L (boxInd L Q) ξ‖ ^ 2 / (Q : ℝ)) : ℝ) : ℂ)) =
      ((1 / (Q : ℝ) : ℝ) : ℂ) * (dftZMod L (boxInd L Q) ξ * star (dftZMod L (boxInd L Q) ξ)) := by
    push_cast; rw [← hnormSq]; push_cast; ring
  rw [hrhs, hstar]
  unfold dftZMod fejerTriangle
  simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_mul, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Fintype.sum_equiv (Equiv.subLeft u)
    (fun x : ZMod (2 ^ L) => (boxInd L Q u : ℂ) * (boxInd L Q (u - x) : ℂ) * eZMod L (ξ * x))
    (fun v : ZMod (2 ^ L) => (boxInd L Q u : ℂ) * eZMod L (ξ * u) *
      ((boxInd L Q v : ℂ) * eZMod L (-(ξ * v))))
    fun x => ?_
  dsimp [Equiv.subLeft]
  have he : eZMod L (ξ * u) * eZMod L (-(ξ * (u - x))) = eZMod L (ξ * x) := by
    rw [← eZMod_add]; congr 1; ring
  calc (boxInd L Q u : ℂ) * (boxInd L Q (u - x) : ℂ) * eZMod L (ξ * x)
      = (boxInd L Q u : ℂ) * (boxInd L Q (u - x) : ℂ) *
          (eZMod L (ξ * u) * eZMod L (-(ξ * (u - x)))) := by rw [he]
    _ = _ := by ring

lemma fejerTriangle_ge_half_on_dyadic {K M : ℕ} (hK : 1 ≤ K) (_hM : 1 ≤ M)
    (x : ZMod (2 ^ (K + M))) (hx_lo : 2 ^ K ≤ x.val) (hx_hi : x.val < 2 ^ (K + 1)) :
    let x₀ : ZMod (2 ^ (K + M)) := ((2 ^ K + 2 ^ (K - 1) : ℕ) : ZMod (2 ^ (K + M)))
    (1 / 2 : ℝ) ≤ fejerTriangle (K + M) (2 ^ K) (x - x₀) := by
  intro x₀
  let L := K + M
  let Q := 2 ^ K
  have hQ_pos : 0 < Q := pow_pos (by decide : 0 < 2) K
  have h2K_half : Q = 2 * 2 ^ (K - 1) := by
    dsimp [Q]; conv_lhs => rw [← Nat.sub_add_cancel hK, pow_add, pow_one, mul_comm]
  have hQL : 2 ^ (K + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hx0_lt : 2 ^ K + 2 ^ (K - 1) < 2 ^ L := by
    have : 2 ^ K + 2 ^ (K - 1) < 2 ^ (K + 1) := by rw [pow_succ]; omega
    exact lt_of_lt_of_le this hQL
  have hx0_val : x₀.val = 2 ^ K + 2 ^ (K - 1) := by
    dsimp [x₀]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx0_lt]
  let gmap : ℕ → ZMod (2 ^ L) := fun k => if x.val < x₀.val then (k : ZMod (2 ^ L))
    else ((2 ^ (K - 1) + k : ℕ) : ZMod (2 ^ L))
  have hin : ∀ k ∈ Finset.range (2 ^ (K - 1)),
      (gmap k).val < Q ∧ (gmap k - (x - x₀)).val < Q := by
    intro k hk
    have hk_lt : k < 2 ^ (K - 1) := Finset.mem_range.mp hk
    by_cases hlt : x.val < x₀.val
    · have hk2_lt : k + (x₀.val - x.val) < Q := by omega
      have hku : (((k : ℕ) : ZMod (2 ^ L))).val = k := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hdiff_eq : ((k : ZMod (2 ^ L)) - (x - x₀)) = ((k + (x₀.val - x.val) : ℕ) : ZMod (2 ^ L)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val x₀]
        rw [Nat.cast_add, Nat.cast_sub hlt.le]; ring
      have hdv : ((k : ZMod (2 ^ L)) - (x - x₀)).val = k + (x₀.val - x.val) := by
        rw [hdiff_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by dsimp [gmap]; simp only [hlt, ↓reduceIte, hku]; omega,
        by dsimp [gmap]; simp only [hlt, ↓reduceIte, hdv]; exact hk2_lt⟩
    · have hle : x₀.val ≤ x.val := le_of_not_gt hlt
      have hsub_le : x.val - x₀.val ≤ 2 ^ (K - 1) + k := by rw [pow_succ] at hx_hi; omega
      have hk1_lt : 2 ^ (K - 1) + k < Q := by omega
      have hku : (((2 ^ (K - 1) + k : ℕ) : ZMod (2 ^ L))).val = 2 ^ (K - 1) + k := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hdiff_eq : (((2 ^ (K - 1) + k : ℕ) : ZMod (2 ^ L)) - (x - x₀)) =
          ((2 ^ (K - 1) + k - (x.val - x₀.val) : ℕ) : ZMod (2 ^ L)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val x₀]
        rw [Nat.cast_sub hsub_le, Nat.cast_sub hle]
      have hdv : (((2 ^ (K - 1) + k : ℕ) : ZMod (2 ^ L)) - (x - x₀)).val =
          2 ^ (K - 1) + k - (x.val - x₀.val) := by
        rw [hdiff_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by dsimp [gmap]; simp only [hlt, ↓reduceIte, hku]; exact hk1_lt,
        by dsimp [gmap]; simp only [hlt, ↓reduceIte, hdv]; omega⟩
  have hinj : Set.InjOn gmap ↑(Finset.range (2 ^ (K - 1))) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' : k₁ < 2 ^ (K - 1) := Finset.mem_range.mp hk₁
    have hk₂' : k₂ < 2 ^ (K - 1) := Finset.mem_range.mp hk₂
    have hval := congrArg ZMod.val heq
    dsimp [gmap] at hval
    by_cases hlt : x.val < x₀.val
    · simp only [hlt, ↓reduceIte, ZMod.val_natCast] at hval
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    · simp only [hlt, ↓reduceIte, ZMod.val_natCast] at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
  have hcard : 2 ^ (K - 1) ≤ (Finset.univ.filter (fun u : ZMod (2 ^ L) => u.val < Q ∧ (u - (x - x₀)).val < Q)).card := by
    calc 2 ^ (K - 1) = (Finset.range (2 ^ (K - 1))).card := (Finset.card_range _).symm
      _ ≤ _ := Finset.card_le_card_of_injOn gmap
          (fun k hk => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin k hk⟩)) hinj
  change (1 / 2 : ℝ) ≤ fejerTriangle L Q (x - x₀)
  rw [fejerTriangle_eq_card_div]
  have hQ_posR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
  have hcardR : ((2 ^ (K - 1) : ℕ) : ℝ) ≤
      ((Finset.univ.filter (fun u : ZMod (2 ^ L) => u.val < Q ∧ (u - (x - x₀)).val < Q)).card : ℝ) := by
    exact_mod_cast hcard
  have hQ_eqR : (Q : ℝ) = 2 * ((2 ^ (K - 1) : ℕ) : ℝ) := by exact_mod_cast h2K_half
  calc (1 / 2 : ℝ) = ((2 ^ (K - 1) : ℕ) : ℝ) / (Q : ℝ) := by
        rw [hQ_eqR]
        have hne : ((2 ^ (K - 1) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ _ := div_le_div_of_nonneg_right hcardR hQ_posR.le

private lemma one_sub_mul_geom_sum (z : ℂ) :
    ∀ Q : ℕ, (1 - z) * ∑ k ∈ Finset.range Q, z ^ k = 1 - z ^ Q
  | 0 => by simp
  | Q + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum z Q, pow_succ]
    ring

private lemma norm_one_sub_exp_neg_mul_I (θ : ℝ) (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    2 * θ / Real.pi ≤ ‖(1 : ℂ) - Complex.exp (-((θ : ℂ) * Complex.I))‖ := by
  let z : ℂ := 1 - Complex.exp (-((θ : ℂ) * Complex.I))
  have hnsq : ‖z‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : z.re = 1 - Real.cos θ := by
      dsimp [z]
      rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      simp [Real.cos_neg, Complex.cos_ofReal_re]
    have him : z.im = Real.sin θ := by
      dsimp [z]
      rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      simp [Real.sin_neg, Complex.sin_ofReal_re]
    rw [hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2)
      have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h1 := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h1
    have hsc : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcos, hsin]
    calc (1 - (1 - 2 * Real.sin (θ / 2) ^ 2)) * (1 - (1 - 2 * Real.sin (θ / 2) ^ 2)) +
          (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) * (2 * Real.sin (θ / 2) * Real.cos (θ / 2))
        = (2 * Real.sin (θ / 2)) ^ 2 * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
      _ = (2 * Real.sin (θ / 2)) ^ 2 := by rw [hsc, mul_one]
  have hsin_lb : 2 * θ / Real.pi ≤ 2 * Real.sin (θ / 2) := by
    have hml := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdiv : (2 / Real.pi) * (θ / 2) = θ / Real.pi := by field_simp [hpi_ne]
    have hsin_half : θ / Real.pi ≤ Real.sin (θ / 2) := by rwa [← hdiv]
    linarith [hsin_half, show 2 * (θ / Real.pi) = 2 * θ / Real.pi by ring]
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlin_nn : 0 ≤ 2 * θ / Real.pi := div_nonneg (by linarith) hpi_pos.le
  have hsq : (2 * θ / Real.pi) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hnsq]
    exact pow_le_pow_left₀ hlin_nn hsin_lb 2
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hlin_nn, Real.sqrt_sq (norm_nonneg z)] at hsqrt

private lemma eZMod_mul_nat_eq_pow (L : ℕ) (ζ : ZMod (2 ^ L)) :
    ∀ k : ℕ, eZMod L (ζ * (k : ZMod (2 ^ L))) = (eZMod L ζ) ^ k
  | 0 => by simp [eZMod_zero]
  | k + 1 => by
    rw [Nat.cast_succ, mul_add, mul_one, eZMod_add, eZMod_mul_nat_eq_pow L ζ k, pow_succ]

private lemma zmod_val_eq_zero_iff_eq_zero {N : ℕ} [NeZero N] (a : ZMod N) : a.val = 0 → a = 0 :=
  fun h => @ZMod.val_injective N _ a 0 (h.trans ZMod.val_zero.symm)

lemma norm_dftZMod_real_neg (L : ℕ) (f : ZMod (2 ^ L) → ℝ) (ξ : ZMod (2 ^ L)) :
    ‖dftZMod L f (-ξ)‖ = ‖dftZMod L f ξ‖ := by
  have hstar : dftZMod L f (-ξ) = star (dftZMod L f ξ) := by
    unfold dftZMod
    simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun x _ => by
      change (f x : ℂ) * eZMod L (-ξ * x) = (f x : ℂ) * star (eZMod L (ξ * x))
      rw [star_eZMod, neg_mul]
  rw [hstar, norm_star]

lemma norm_dftZMod_boxInd_le {L Q : ℕ} (hQL : Q ≤ 2 ^ L) {ξ : ZMod (2 ^ L)} (hξ : ξ ≠ 0) :
    ‖dftZMod L (boxInd L Q) ξ‖ ≤ (2 ^ L : ℝ) / (2 * (circDist L ξ : ℝ)) := by
  have hL0 : L ≠ 0 := by
    rintro rfl
    have hv : ξ.val < 2 ^ 0 := ξ.val_lt
    exact hξ (zmod_val_eq_zero_iff_eq_zero ξ (by simpa using hv))
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
  have hsym : ∀ ζ : ZMod (2 ^ L), ζ ≠ 0 → ζ.val ≤ 2 ^ (L - 1) →
      ‖dftZMod L (boxInd L Q) ζ‖ ≤ (2 ^ L : ℝ) / (2 * (ζ.val : ℝ)) := by
    intro ζ hζ_ne hζ_half
    have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
    have hζ_pos : 0 < ζ.val := Nat.pos_of_ne_zero fun hz => hζ_ne (zmod_val_eq_zero_iff_eq_zero ζ hz)
    have hζ_posR : (0 : ℝ) < (ζ.val : ℝ) := Nat.cast_pos.mpr hζ_pos
    have h2L_half : (2 : ℕ) * 2 ^ (L - 1) = 2 ^ L := by
      conv_rhs => rw [← Nat.sub_add_cancel hL1, pow_add, pow_one, mul_comm]
    have hdft_sum : dftZMod L (boxInd L Q) ζ = ∑ k ∈ Finset.range Q, (eZMod L ζ) ^ k := by
      unfold dftZMod boxInd
      have hsub : Finset.univ.filter (fun x : ZMod (2 ^ L) => x.val < Q) =
          (Finset.range Q).image (fun k : ℕ => (k : ZMod (2 ^ L))) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx; exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
        · rintro ⟨k, hk, rfl⟩; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hk hQL)]; exact hk
      have hinj : Set.InjOn (fun k : ℕ => (k : ZMod (2 ^ L))) ↑(Finset.range Q) := by
        intro a ha b hb heq
        have ha' : a < 2 ^ L := lt_of_lt_of_le (Finset.mem_range.mp ha) hQL
        have hb' : b < 2 ^ L := lt_of_lt_of_le (Finset.mem_range.mp hb) hQL
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv
      have hite : (∑ x : ZMod (2 ^ L), ((if x.val < Q then (1 : ℝ) else 0 : ℝ) : ℂ) * eZMod L (ζ * x)) =
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => x.val < Q), eZMod L (ζ * x) := by
        have hterm : ∀ x : ZMod (2 ^ L),
            ((if x.val < Q then (1 : ℝ) else 0 : ℝ) : ℂ) * eZMod L (ζ * x) =
              if x.val < Q then eZMod L (ζ * x) else 0 := fun x => by
          split_ifs <;> simp
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      rw [hite, hsub, Finset.sum_image (fun a ha b hb heq => hinj ha hb heq)]
      refine Finset.sum_congr rfl fun k _ => eZMod_mul_nat_eq_pow L ζ k
    have hgeom : (1 - eZMod L ζ) * dftZMod L (boxInd L Q) ζ = 1 - (eZMod L ζ) ^ Q := by
      rw [hdft_sum, one_sub_mul_geom_sum]
    have hnum_le : ‖(1 : ℂ) - (eZMod L ζ) ^ Q‖ ≤ 2 := by
      calc ‖(1 : ℂ) - (eZMod L ζ) ^ Q‖ ≤ ‖(1 : ℂ)‖ + ‖(eZMod L ζ) ^ Q‖ := norm_sub_le _ _
        _ = 1 + ‖eZMod L ζ‖ ^ Q := by simp
        _ = 2 := by rw [norm_eZMod, one_pow]; ring
    have hnorm_prod : ‖1 - eZMod L ζ‖ * ‖dftZMod L (boxInd L Q) ζ‖ ≤ 2 := by
      rw [← norm_mul, hgeom]; exact hnum_le
    let θ : ℝ := 2 * Real.pi * (ζ.val : ℝ) / (2 ^ L : ℝ)
    have hθ_nonneg : 0 ≤ θ := by positivity
    have hθ_le : θ ≤ Real.pi := by
      dsimp [θ]; rw [div_le_iff₀ h2L_pos]
      have : (2 : ℝ) * (ζ.val : ℝ) ≤ (2 ^ L : ℝ) := by exact_mod_cast (by omega : 2 * ζ.val ≤ 2 ^ L)
      nlinarith [Real.pi_pos]
    have he_eq : eZMod L ζ = Complex.exp (-((θ : ℂ) * Complex.I)) := by
      unfold eZMod
      conv_lhs => rw [← ZMod.natCast_zmod_val ζ]
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ζ.val_lt]
      dsimp [θ]; push_cast
      have h2L_neC : ((2 : ℂ) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
      congr 1; field_simp [h2L_neC]
    have hden_lb : 4 * (ζ.val : ℝ) / (2 ^ L : ℝ) ≤ ‖1 - eZMod L ζ‖ := by
      rw [he_eq]
      have hraw := norm_one_sub_exp_neg_mul_I θ hθ_nonneg hθ_le
      have hθ_calc : 2 * θ / Real.pi = 4 * (ζ.val : ℝ) / (2 ^ L : ℝ) := by
        dsimp [θ]; field_simp [Real.pi_ne_zero, h2L_pos.ne']; ring
      linarith
    have hstep : (4 * (ζ.val : ℝ) / (2 ^ L : ℝ)) * ‖dftZMod L (boxInd L Q) ζ‖ ≤ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hden_lb (norm_nonneg _)) hnorm_prod
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ h2L_pos] at hstep
    linarith
  have hneg_ne : -ξ ≠ 0 := neg_ne_zero.mpr hξ
  have hneg_val : (-ξ).val = 2 ^ L - ξ.val := by
    have := ZMod.neg_val ξ
    simp only [hξ, ↓reduceIte] at this
    exact this
  have h2L_half : 2 * 2 ^ (L - 1) = 2 ^ L := by
    conv_rhs => rw [← Nat.sub_add_cancel hL1, pow_add, pow_one, mul_comm]
  by_cases hle : ξ.val ≤ (-ξ).val
  · have hhalf : ξ.val ≤ 2 ^ (L - 1) := by omega
    have hcd : circDist L ξ = ξ.val := by
      unfold circDist; rw [← hneg_val]; exact min_eq_left hle
    rw [hcd]; exact hsym ξ hξ hhalf
  · have hlt : (-ξ).val ≤ ξ.val := le_of_not_ge hle
    have hhalf : (-ξ).val ≤ 2 ^ (L - 1) := by omega
    have hcd : circDist L ξ = (-ξ).val := by
      unfold circDist; rw [← hneg_val]; exact min_eq_right hlt
    rw [hcd, ← norm_dftZMod_real_neg L (boxInd L Q) ξ]
    exact hsym (-ξ) hneg_ne hhalf

lemma inv_sq_sum_Ioc_le {R N : ℕ} (hR : 2 ≤ R) :
    ∑ d ∈ Finset.Icc R N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 / (R : ℝ) := by
  have htel : ∀ d : ℕ, R ≤ d → (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) := by
    intro d hd
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans hR hd
    have hsub : 0 < (d : ℝ) - 1 := by linarith
    have hd_pos : 0 < (d : ℝ) := by linarith
    rw [div_sub_div _ _ hsub.ne' hd_pos.ne', one_mul, mul_one,
      show (d : ℝ) - ((d : ℝ) - 1) = 1 by ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum_le : ∑ d ∈ Finset.Icc R N, (1 : ℝ) / (d : ℝ) ^ 2 ≤
      ∑ d ∈ Finset.Icc R N, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) :=
    Finset.sum_le_sum fun d hd => htel d (Finset.mem_Icc.mp hd).1
  by_cases hRN : N < R
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  have hRN' : R ≤ N := le_of_not_gt hRN
  have hshift : ∀ M : ℕ, R ≤ M →
      ∑ d ∈ Finset.Icc R M, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) = 1 / ((R : ℝ) - 1) - 1 / (M : ℝ) := by
    intro M hRM
    induction M, hRM using Nat.le_induction with
    | base => simp [Finset.Icc_self]
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast; ring
  have hbound : 1 / ((R : ℝ) - 1) - 1 / (N : ℝ) ≤ 2 / (R : ℝ) := by
    have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hRN'
    have hsub : 0 < (R : ℝ) - 1 := by linarith
    have h1 : 1 / ((R : ℝ) - 1) ≤ 2 / (R : ℝ) := by
      rw [div_le_div_iff₀ hsub (by linarith)]; linarith
    have h2 : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith
  exact hsum_le.trans ((hshift N hRN').le.trans hbound)

lemma fejerTriangle_fourier_l1_eq_one {L Q : ℕ} (hQ : 1 ≤ Q) (hQL : Q ≤ 2 ^ L) :
    (1 / (2 ^ L : ℝ)) * ∑ ξ : ZMod (2 ^ L), ‖dftZMod L (fejerTriangle L Q) ξ‖ = 1 := by
  let δ : ZMod (2 ^ L) → ℝ := fun x => if x = 0 then 1 else 0
  have hdftδ : ∀ ξ : ZMod (2 ^ L), dftZMod L δ ξ = 1 := by
    intro ξ; unfold dftZMod δ
    rw [Finset.sum_eq_single (0 : ZMod (2 ^ L))]
    · simp [eZMod_zero]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hpars := dftZMod_parseval_inner L (fejerTriangle L Q) δ
  have hlhs : ∑ x : ZMod (2 ^ L), (fejerTriangle L Q x : ℂ) * (δ x : ℂ) = 1 := by
    rw [Finset.sum_eq_single (0 : ZMod (2 ^ L))]
    · simp [δ, fejerTriangle_zero_eq_one hQ hQL]
    · intro b _ hb; simp [δ, hb]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hrhs_term : ∀ ξ : ZMod (2 ^ L),
      dftZMod L (fejerTriangle L Q) ξ * star (dftZMod L δ ξ) =
        ((‖dftZMod L (boxInd L Q) ξ‖ ^ 2 / (Q : ℝ) : ℝ) : ℂ) := by
    intro ξ
    rw [hdftδ ξ, star_one, mul_one, dftZMod_fejerTriangle_eq L Q ξ]
  simp_rw [Complex.ofReal_mul] at hpars
  simp_rw [hrhs_term] at hpars
  rw [hlhs, mul_one] at hpars
  have hre := congrArg Complex.re hpars
  have h2L_re : (((2 : ℂ) ^ L : ℂ)).re = (2 ^ L : ℝ) := by norm_cast
  have hrhs_re : (∑ ξ : ZMod (2 ^ L), ((‖dftZMod L (boxInd L Q) ξ‖ ^ 2 / (Q : ℝ) : ℝ) : ℂ)).re =
      ∑ ξ : ZMod (2 ^ L), ‖dftZMod L (boxInd L Q) ξ‖ ^ 2 / (Q : ℝ) := by
    rw [← Complex.ofReal_sum]; exact Complex.ofReal_re _
  rw [show (↑(2 ^ L : ℕ) : ℂ) = (2 : ℂ) ^ L by push_cast; rfl] at hre
  rw [h2L_re, hrhs_re] at hre
  have hnorm_eq : ∀ ξ : ZMod (2 ^ L),
      ‖dftZMod L (fejerTriangle L Q) ξ‖ = ‖dftZMod L (boxInd L Q) ξ‖ ^ 2 / (Q : ℝ) := by
    intro ξ
    rw [dftZMod_fejerTriangle_eq L Q ξ, Complex.norm_of_nonneg (by positivity)]
  simp_rw [hnorm_eq]
  have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  rw [one_div_mul_eq_div, div_eq_one_iff_eq h2L_pos.ne']
  exact hre.symm

lemma fejerTriangle_short_interval_low_pass_bound {K M R : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hR : 2 ≤ R)
    (w : ZMod (2 ^ (K + M)) → ℝ) (hw : IsProbWeight (K + M) w)
    (ε : ℝ) (hε_nn : 0 ≤ ε)
    (hlow : ∀ ξ : ZMod (2 ^ (K + M)), ξ ≠ 0 → circDist (K + M) ξ < R →
      ‖dftZMod (K + M) w ξ‖ ≤ ε) :
    let L := K + M
    let Q := 2 ^ K
    ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => Q ≤ x.val ∧ x.val < 2 ^ (K + 1)), w x ≤
      2 * ((Q : ℝ) / (2 ^ L : ℝ) + ε + (2 ^ L : ℝ) / ((Q : ℝ) * (R : ℝ))) := by
  intro L Q
  have hQ : 1 ≤ Q := Nat.one_le_pow K 2 (by decide)
  have hQL : Q ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  let x₀ : ZMod (2 ^ L) := ((2 ^ K + 2 ^ (K - 1) : ℕ) : ZMod (2 ^ L))
  let φ : ZMod (2 ^ L) → ℝ := fun x => fejerTriangle L Q (x - x₀)
  have hbox_le :
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => Q ≤ x.val ∧ x.val < 2 ^ (K + 1)), w x ≤
        2 * ∑ x : ZMod (2 ^ L), φ x * w x := by
    calc ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => Q ≤ x.val ∧ x.val < 2 ^ (K + 1)), w x
        ≤ ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => Q ≤ x.val ∧ x.val < 2 ^ (K + 1)), 2 * (φ x * w x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hmem := (Finset.mem_filter.mp hx).2
          have hhalf : (1 / 2 : ℝ) ≤ φ x := fejerTriangle_ge_half_on_dyadic hK hM x hmem.1 hmem.2
          have hwx : 0 ≤ w x := hw.1 x
          nlinarith
      _ = 2 * ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => Q ≤ x.val ∧ x.val < 2 ^ (K + 1)), φ x * w x := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ x : ZMod (2 ^ L), φ x * w x := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun x => ?_) (by norm_num)
          exact mul_nonneg (fejerTriangle_nonneg L Q _) (hw.1 x)
  have hpars := dftZMod_parseval_inner L φ w
  have hdft_φ : ∀ ξ : ZMod (2 ^ L), dftZMod L φ ξ = eZMod L (ξ * x₀) * dftZMod L (fejerTriangle L Q) ξ := by
    intro ξ; unfold φ dftZMod
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight x₀ : ZMod (2 ^ L) ≃ ZMod (2 ^ L)) _ _ fun y => ?_
    have he' : eZMod L (ξ * y) = eZMod L (ξ * x₀) * eZMod L (ξ * (y - x₀)) := by
      rw [← eZMod_add]; congr 1; ring
    change (fejerTriangle L Q (y - x₀) : ℂ) * eZMod L (ξ * y) =
      eZMod L (ξ * x₀) * ((fejerTriangle L Q (y - x₀) : ℂ) * eZMod L (ξ * (y - x₀)))
    rw [he']; ring
  have hdft_φ0 : dftZMod L φ 0 = (Q : ℂ) := by
    rw [hdft_φ 0, zero_mul, eZMod_zero, one_mul, dftZMod_fejerTriangle_eq L Q 0]
    have hdftb0 : dftZMod L (boxInd L Q) 0 = (Q : ℂ) := by
      unfold dftZMod boxInd
      simp only [zero_mul, eZMod_zero, mul_one]
      have hcard : (∑ x : ZMod (2 ^ L), (if x.val < Q then (1 : ℝ) else 0)) = (Q : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_boxInd_lt_eq hQL]
      rw [← Complex.ofReal_sum, hcard]
      exact Complex.ofReal_natCast Q
    rw [hdftb0, Complex.norm_natCast]
    have hq_eq : (Q : ℝ) ^ 2 / (Q : ℝ) = (Q : ℝ) := by field_simp [hQ_pos.ne']
    rw [hq_eq]
    exact Complex.ofReal_natCast Q
  have hdft_w0 : dftZMod L w 0 = 1 := by
    unfold dftZMod
    simp only [zero_mul, eZMod_zero, mul_one]
    rw [← Complex.ofReal_sum, hw.2, Complex.ofReal_one]
  have hdft_w_le_1 : ∀ ξ : ZMod (2 ^ L), ‖dftZMod L w ξ‖ ≤ 1 := by
    intro ξ; unfold dftZMod
    calc ‖∑ x : ZMod (2 ^ L), (w x : ℂ) * eZMod L (ξ * x)‖
        ≤ ∑ x : ZMod (2 ^ L), ‖(w x : ℂ) * eZMod L (ξ * x)‖ := norm_sum_le _ _
      _ = ∑ x : ZMod (2 ^ L), w x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [norm_mul, norm_eZMod, mul_one, Complex.norm_of_nonneg (hw.1 x)]
      _ = 1 := hw.2
  have hre_sum : ∑ x : ZMod (2 ^ L), φ x * w x ≤
      (Q : ℝ) / (2 ^ L : ℝ) + (1 / (2 ^ L : ℝ)) *
        ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ := by
    have hnorm := congrArg (fun z : ℂ => z.re) hpars
    have hlhs_re : (((2 ^ L : ℕ) : ℂ) * ∑ d : ZMod (2 ^ L), ((φ d * w d : ℝ) : ℂ)).re =
        (2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), φ x * w x := by
      have : (((2 ^ L : ℕ) : ℂ) * ∑ d : ZMod (2 ^ L), ((φ d * w d : ℝ) : ℂ)) =
          ((((2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), φ x * w x : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast (2 ^ L), ← Complex.ofReal_mul]
        congr 2; exact Nat.cast_pow 2 L
      rw [this, Complex.ofReal_re]
    have hrhs_re : (∑ ξ : ZMod (2 ^ L), dftZMod L φ ξ * star (dftZMod L w ξ)).re ≤
        (Q : ℝ) + ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (2 ^ L)))]
      rw [Complex.add_re]
      have h0_term : (dftZMod L φ 0 * star (dftZMod L w 0)).re = (Q : ℝ) := by
        rw [hdft_φ0, hdft_w0, star_one, mul_one]; simp
      rw [h0_term]
      have hsum_le : (∑ x ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), dftZMod L φ x * star (dftZMod L w x)).re ≤
          ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ := by
        rw [Complex.re_sum]
        refine Finset.sum_le_sum fun ξ _ => ?_
        calc (dftZMod L φ ξ * star (dftZMod L w ξ)).re
            ≤ ‖dftZMod L φ ξ * star (dftZMod L w ξ)‖ := Complex.re_le_norm _
          _ = ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ := by rw [norm_mul, norm_star]
      exact add_le_add (le_refl (Q : ℝ)) hsum_le
    have hmul_le : (2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), φ x * w x ≤
        (Q : ℝ) + ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ := by
      linarith [hlhs_re, hnorm, hrhs_re]
    have hdiv := div_le_div_of_nonneg_right hmul_le h2L_pos.le
    have h2L_ne : ((2 ^ L : ℝ)) ≠ 0 := h2L_pos.ne'
    calc ∑ x : ZMod (2 ^ L), φ x * w x
        = ((2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), φ x * w x) / (2 ^ L : ℝ) := by field_simp [h2L_ne]
      _ ≤ ((Q : ℝ) + ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖) / (2 ^ L : ℝ) := hdiv
      _ = (Q : ℝ) / (2 ^ L : ℝ) + (1 / (2 ^ L : ℝ)) *
            ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ := by ring
  have hnorm_φ : ∀ ξ : ZMod (2 ^ L), ‖dftZMod L φ ξ‖ = ‖dftZMod L (fejerTriangle L Q) ξ‖ := by
    intro ξ; rw [hdft_φ ξ, norm_mul, norm_eZMod, one_mul]
  let S_low := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < R)
  let S_hi := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => R ≤ circDist L ξ)
  have hsplit : ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ =
      (∑ ξ ∈ S_low, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖) +
      (∑ ξ ∈ S_hi, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase 0) (fun ξ => circDist L ξ < R)]
    dsimp [S_low, S_hi]; congr 2; ext ξ; simp [not_lt]
  have hlow_sum : (1 / (2 ^ L : ℝ)) * ∑ ξ ∈ S_low, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ ≤ ε := by
    calc (1 / (2 ^ L : ℝ)) * ∑ ξ ∈ S_low, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖
        ≤ (1 / (2 ^ L : ℝ)) * ∑ ξ ∈ S_low, ‖dftZMod L (fejerTriangle L Q) ξ‖ * ε := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ hξ => ?_) (by positivity)
          have hf := Finset.mem_filter.mp hξ
          have hne := (Finset.mem_erase.mp hf.1).1
          rw [hnorm_φ ξ]
          exact mul_le_mul_of_nonneg_left (hlow ξ hne hf.2) (norm_nonneg _)
      _ = ((1 / (2 ^ L : ℝ)) * ∑ ξ ∈ S_low, ‖dftZMod L (fejerTriangle L Q) ξ‖) * ε := by
          rw [← Finset.sum_mul]; ring
      _ ≤ 1 * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε_nn
          calc (1 / (2 ^ L : ℝ)) * ∑ ξ ∈ S_low, ‖dftZMod L (fejerTriangle L Q) ξ‖
              ≤ (1 / (2 ^ L : ℝ)) * ∑ ξ : ZMod (2 ^ L), ‖dftZMod L (fejerTriangle L Q) ξ‖ :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _) (by positivity)
            _ = 1 := fejerTriangle_fourier_l1_eq_one hQ hQL
      _ = ε := one_mul ε
  have hhi_sum : (1 / (2 ^ L : ℝ)) * ∑ ξ ∈ S_hi, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ ≤
      (2 ^ L : ℝ) / ((Q : ℝ) * (R : ℝ)) := by
    have hterm_le : ∀ ξ ∈ S_hi, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ ≤
        (2 ^ L : ℝ) ^ 2 / (4 * (Q : ℝ) * (circDist L ξ : ℝ) ^ 2) := by
      intro ξ hξ
      have hf := Finset.mem_filter.mp hξ
      have hne : ξ ≠ 0 := (Finset.mem_erase.mp hf.1).1
      have hbox := norm_dftZMod_boxInd_le hQL hne
      have hfe : ‖dftZMod L φ ξ‖ ≤ ((2 ^ L : ℝ) / (2 * (circDist L ξ : ℝ))) ^ 2 / (Q : ℝ) := by
        rw [hnorm_φ ξ, dftZMod_fejerTriangle_eq L Q ξ, Complex.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbox 2) hQ_pos.le
      calc ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖
          ≤ ‖dftZMod L φ ξ‖ * 1 := mul_le_mul_of_nonneg_left (hdft_w_le_1 ξ) (norm_nonneg _)
        _ = ‖dftZMod L φ ξ‖ := mul_one _
        _ ≤ ((2 ^ L : ℝ) / (2 * (circDist L ξ : ℝ))) ^ 2 / (Q : ℝ) := hfe
        _ = (2 ^ L : ℝ) ^ 2 / (4 * (Q : ℝ) * (circDist L ξ : ℝ) ^ 2) := by ring
    let F : ZMod (2 ^ L) → ℝ := fun ξ => (2 ^ L : ℝ) ^ 2 / (4 * (Q : ℝ) * (circDist L ξ : ℝ) ^ 2)
    let g : ℕ → ℝ := fun d => (2 ^ L : ℝ) ^ 2 / (4 * (Q : ℝ) * (d : ℝ) ^ 2)
    have hfiber : ∑ ξ ∈ S_hi, F ξ ≤ ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), 2 * g d := by
      have h_le_fib : ∑ ξ ∈ S_hi, F ξ = ∑ d ∈ Finset.Icc R (2 ^ (L - 1)),
          ∑ ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), F ξ := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext ξ; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
          constructor
          · intro hξ
            have hcd_ge : R ≤ circDist L ξ := (Finset.mem_filter.mp hξ).2
            have hcd_le : circDist L ξ ≤ 2 ^ (L - 1) := by
              have hne : ξ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hξ).1).1
              have hneg_val : (-ξ).val = 2 ^ L - ξ.val := by
                have := ZMod.neg_val ξ; simp only [hne, ↓reduceIte] at this; exact this
              have hL1 : 1 ≤ L := by omega
              have h2L_half : 2 * 2 ^ (L - 1) = 2 ^ L := by
                conv_rhs => rw [← Nat.sub_add_cancel hL1, pow_add, pow_one, mul_comm]
              unfold circDist; omega
            exact ⟨circDist L ξ, ⟨hcd_ge, hcd_le⟩, hξ, rfl⟩
          · rintro ⟨d, _, hξ, _⟩; exact hξ
        · intro d₁ _ d₂ _ hne s hs₁ hs₂ x hx
          have hx1 := (Finset.mem_filter.mp (hs₁ hx)).2
          have hx2 := (Finset.mem_filter.mp (hs₂ hx)).2
          exact absurd (hx1.symm.trans hx2) hne
      rw [h_le_fib]
      refine Finset.sum_le_sum fun d hd => ?_
      have hsum_gd : ∑ ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), F ξ =
          ((S_hi.filter (fun ξ => circDist L ξ = d)).card : ℝ) * g d := by
        calc ∑ ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), F ξ
            = ∑ _ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), g d :=
              Finset.sum_congr rfl fun ξ hξ => by dsimp [F, g]; rw [(Finset.mem_filter.mp hξ).2]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_gd]
      have hcard_le_2 : (S_hi.filter (fun ξ => circDist L ξ = d)).card ≤ 2 := by
        have hsub : S_hi.filter (fun ξ => circDist L ξ = d) ⊆
            ({(d : ZMod (2 ^ L)), (-(d : ZMod (2 ^ L)))} : Finset (ZMod (2 ^ L))) := by
          intro ξ hξ
          have hmem := Finset.mem_filter.mp hξ
          have hne : ξ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hmem.1).1).1
          have hneg_val : (-ξ).val = 2 ^ L - ξ.val := by
            have := ZMod.neg_val ξ; simp only [hne, ↓reduceIte] at this; exact this
          have hcd : circDist L ξ = d := hmem.2
          have hL1 : 1 ≤ L := by omega
          have hd_lt : d < 2 ^ L := by
            have h2L_half : 2 * 2 ^ (L - 1) = 2 ^ L := by
              conv_rhs => rw [← Nat.sub_add_cancel hL1, pow_add, pow_one, mul_comm]
            have := (Finset.mem_Icc.mp hd).2; omega
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases min_cases ξ.val (-ξ).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · left; apply ZMod.val_injective; unfold circDist at hcd
            rw [← hneg_val] at hcd
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt, ← hcd, hmin]
          · right; rw [← neg_eq_iff_eq_neg]; apply ZMod.val_injective; unfold circDist at hcd
            rw [← hneg_val] at hcd
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt, ← hcd, hmin]
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      have hcard_leR : ((S_hi.filter (fun ξ => circDist L ξ = d)).card : ℝ) ≤ 2 := by exact_mod_cast hcard_le_2
      exact mul_le_mul_of_nonneg_right hcard_leR (by dsimp [g]; positivity)
    have hsum_rewrite : (1 / (2 ^ L : ℝ)) * ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), 2 * g d =
        ((2 ^ L : ℝ) / (2 * (Q : ℝ))) * ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), (1 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp [g]
      have h2L_ne : ((2 ^ L : ℝ)) ≠ 0 := h2L_pos.ne'
      calc (1 / (2 ^ L : ℝ)) * (2 * ((2 ^ L : ℝ) ^ 2 / (4 * (Q : ℝ) * (d : ℝ) ^ 2)))
          = ((2 ^ L : ℝ) * (2 ^ L : ℝ)) / (2 ^ L : ℝ) / (2 * (Q : ℝ) * (d : ℝ) ^ 2) := by ring
        _ = (2 ^ L : ℝ) / (2 * (Q : ℝ) * (d : ℝ) ^ 2) := by rw [mul_div_cancel_left₀ _ h2L_ne]
        _ = ((2 ^ L : ℝ) / (2 * (Q : ℝ))) * ((1 : ℝ) / (d : ℝ) ^ 2) := by ring
    calc (1 / (2 ^ L : ℝ)) * ∑ ξ ∈ S_hi, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖
        ≤ (1 / (2 ^ L : ℝ)) * ∑ ξ ∈ S_hi, F ξ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ ≤ (1 / (2 ^ L : ℝ)) * ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), 2 * g d :=
          mul_le_mul_of_nonneg_left hfiber (by positivity)
      _ = ((2 ^ L : ℝ) / (2 * (Q : ℝ))) * ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), (1 : ℝ) / (d : ℝ) ^ 2 :=
          hsum_rewrite
      _ ≤ ((2 ^ L : ℝ) / (2 * (Q : ℝ))) * (2 / (R : ℝ)) :=
          mul_le_mul_of_nonneg_left (inv_sq_sum_Ioc_le hR) (by positivity)
      _ = (2 ^ L : ℝ) / ((Q : ℝ) * (R : ℝ)) := by ring
  have hcomb : ∑ x : ZMod (2 ^ L), φ x * w x ≤
      (Q : ℝ) / (2 ^ L : ℝ) + ε + (2 ^ L : ℝ) / ((Q : ℝ) * (R : ℝ)) := by
    rw [hsplit, mul_add] at hre_sum
    linarith [hre_sum, hlow_sum, hhi_sum]
  linarith [hbox_le, hcomb]

end CollatzAnalytic.FejerShortIntervalCore

-- APAF Bioinformatics | FejerShortIntervalCore.lean | Approved | 2026-12-10

