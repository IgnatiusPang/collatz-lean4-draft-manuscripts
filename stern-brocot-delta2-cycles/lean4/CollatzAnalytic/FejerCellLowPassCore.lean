/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.PrependingCellTransportCore
import CollatzAnalytic.FejerShortIntervalCore
import CollatzAnalytic.SwapHypercubeFourierCore

/-!
# Supporting Core: Zero-Parseval Fejér-Smoothed `cellTV` Bound (`Track 28A`)

Defines the physical-space smoothed indicator `smoothBox L Q H` on `ZMod (2 ^ L)` and proves the
zero-Parseval low-pass Fejér `cellTV` bound connecting `cellTV a L w` to low-pass Fourier modes
`1 ≤ circDist L ξ < R` (instantiated with `swapCosineAvg`).
-/

namespace CollatzAnalytic.FejerCellLowPassCore

open scoped BigOperators
open Real
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.FejerShortIntervalCore
open CollatzAnalytic.SwapHypercubeFourierCore

private instance instNeZeroTwoPowFCL (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-- Convolution of `boxInd L Q` with uniform `(1 / H) * boxInd L H` on `ZMod (2 ^ L)`. -/
noncomputable def smoothBox (L Q H : ℕ) (x : ZMod (2 ^ L)) : ℝ :=
  (1 / (H : ℝ)) * ∑ u : ZMod (2 ^ L), boxInd L Q (x - u) * boxInd L H u

lemma smoothBox_nonneg (L Q H : ℕ) (x : ZMod (2 ^ L)) : 0 ≤ smoothBox L Q H x := by
  unfold smoothBox boxInd
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))

private lemma sum_boxInd_eq {L N : ℕ} (hNL : N ≤ 2 ^ L) :
    ∑ y : ZMod (2 ^ L), boxInd L N y = (N : ℝ) := by
  unfold boxInd
  have hsub : Finset.univ.filter (fun u : ZMod (2 ^ L) => u.val < N) =
      (Finset.range N).image (fun k : ℕ => (k : ZMod (2 ^ L))) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hu; exact ⟨u.val, hu, ZMod.natCast_zmod_val u⟩
    · rintro ⟨k, hk, rfl⟩; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hk hNL)]; exact hk
  have hcard : (Finset.univ.filter (fun u : ZMod (2 ^ L) => u.val < N)).card = N := by
    rw [hsub, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb heq
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp ha) hNL),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hb) hNL)] at hv
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

lemma smoothBox_le_one {L Q H : ℕ} (hH1 : 1 ≤ H) (hHL : H ≤ 2 ^ L) (x : ZMod (2 ^ L)) :
    smoothBox L Q H x ≤ 1 := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH1
  unfold smoothBox
  calc (1 / (H : ℝ)) * ∑ u : ZMod (2 ^ L), boxInd L Q (x - u) * boxInd L H u
      ≤ (1 / (H : ℝ)) * ∑ u : ZMod (2 ^ L), boxInd L H u := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
        unfold boxInd; split_ifs <;> norm_num
    _ = (1 / (H : ℝ)) * (H : ℝ) := by rw [sum_boxInd_eq hHL]
    _ = 1 := one_div_mul_cancel hH_pos.ne'

lemma sum_smoothBox {L Q H : ℕ} (hQL : Q ≤ 2 ^ L) (hH1 : 1 ≤ H) (hHL : H ≤ 2 ^ L) :
    ∑ x : ZMod (2 ^ L), smoothBox L Q H x = (Q : ℝ) := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH1
  unfold smoothBox
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∑ u : ZMod (2 ^ L), ∑ x : ZMod (2 ^ L), boxInd L Q (x - u) * boxInd L H u =
      (Q : ℝ) * (H : ℝ) := by
    calc ∑ u : ZMod (2 ^ L), ∑ x : ZMod (2 ^ L), boxInd L Q (x - u) * boxInd L H u
        = ∑ u : ZMod (2 ^ L), (∑ y : ZMod (2 ^ L), boxInd L Q y) * boxInd L H u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          exact Fintype.sum_equiv (Equiv.subRight u) _ _ fun _ => rfl
      _ = (Q : ℝ) * ∑ u : ZMod (2 ^ L), boxInd L H u := by rw [sum_boxInd_eq hQL, ← Finset.mul_sum]
      _ = (Q : ℝ) * (H : ℝ) := by rw [sum_boxInd_eq hHL]
  rw [hinner]; field_simp [hH_pos.ne']

lemma smoothBox_eq_one_on_interior {L Q H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ 2 ^ L)
    (z : ZMod (2 ^ L)) (hz1 : H ≤ z.val) (hz2 : z.val < Q) :
    smoothBox L Q H z = 1 := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH1
  unfold smoothBox
  have hterm : ∀ u : ZMod (2 ^ L), boxInd L Q (z - u) * boxInd L H u = boxInd L H u := by
    intro u; unfold boxInd
    by_cases hu : u.val < H
    · have hsub_val : (z - u).val = z.val - u.val := ZMod.val_sub (by omega : u.val ≤ z.val)
      have hlt : (z - u).val < Q := by omega
      simp [hu, hlt]
    · simp [hu]
  simp_rw [hterm, sum_boxInd_eq hH]
  exact one_div_mul_cancel hH_pos.ne'

lemma smoothBox_eq_zero_of_ge {L Q H : ℕ} (hHQ : H ≤ Q)
    (z : ZMod (2 ^ L)) (hz : Q ≤ z.val) :
    smoothBox L (Q - H) H z = 0 := by
  unfold smoothBox
  have hterm : ∀ u : ZMod (2 ^ L), boxInd L (Q - H) (z - u) * boxInd L H u = 0 := by
    intro u; unfold boxInd
    by_cases hu : u.val < H
    · have hsub_val : (z - u).val = z.val - u.val := ZMod.val_sub (by omega : u.val ≤ z.val)
      have hnlt : ¬ ((z - u).val < Q - H) := by omega
      simp [hu, hnlt]
    · simp [hu]
  simp_rw [hterm, Finset.sum_const_zero, mul_zero]

lemma dftZMod_smoothBox_eq (L Q H : ℕ) (ξ : ZMod (2 ^ L)) :
    dftZMod L (smoothBox L Q H) ξ =
      ((1 / (H : ℝ) : ℝ) : ℂ) * dftZMod L (boxInd L Q) ξ * dftZMod L (boxInd L H) ξ := by
  unfold dftZMod smoothBox
  calc ∑ x : ZMod (2 ^ L), (((1 / (H : ℝ) * ∑ u : ZMod (2 ^ L), boxInd L Q (x - u) * boxInd L H u : ℝ) : ℂ) * eZMod L (ξ * x))
      = ∑ x : ZMod (2 ^ L), ∑ u : ZMod (2 ^ L),
          ((1 / (H : ℝ) : ℝ) : ℂ) * (((boxInd L Q (x - u) : ℝ) : ℂ) * ((boxInd L H u : ℝ) : ℂ)) * eZMod L (ξ * x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Complex.ofReal_mul]; ring
    _ = ∑ u : ZMod (2 ^ L), ∑ x : ZMod (2 ^ L),
          ((1 / (H : ℝ) : ℝ) : ℂ) * (((boxInd L Q (x - u) : ℝ) : ℂ) * ((boxInd L H u : ℝ) : ℂ)) * eZMod L (ξ * x) :=
        Finset.sum_comm
    _ = ∑ u : ZMod (2 ^ L), ((1 / (H : ℝ) : ℝ) : ℂ) *
          ((∑ y : ZMod (2 ^ L), ((boxInd L Q y : ℝ) : ℂ) * eZMod L (ξ * y)) *
            (((boxInd L H u : ℝ) : ℂ) * eZMod L (ξ * u))) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hre : (∑ x : ZMod (2 ^ L),
              ((boxInd L Q (x - u) : ℝ) : ℂ) * ((boxInd L H u : ℝ) : ℂ) * eZMod L (ξ * x)) =
            (∑ y : ZMod (2 ^ L), ((boxInd L Q y : ℝ) : ℂ) * eZMod L (ξ * y)) *
              (((boxInd L H u : ℝ) : ℂ) * eZMod L (ξ * u)) := by
          rw [Finset.sum_mul]
          refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun x => ?_
          have hexp : eZMod L (ξ * x) = eZMod L (ξ * (x - u)) * eZMod L (ξ * u) := by
            rw [← eZMod_add]; congr 1; ring
          change ((boxInd L Q (x - u) : ℝ) : ℂ) * ((boxInd L H u : ℝ) : ℂ) * eZMod L (ξ * x) =
            ((boxInd L Q (x - u) : ℝ) : ℂ) * eZMod L (ξ * (x - u)) * (((boxInd L H u : ℝ) : ℂ) * eZMod L (ξ * u))
          rw [hexp]; ring
        calc ∑ x : ZMod (2 ^ L),
              ((1 / (H : ℝ) : ℝ) : ℂ) *
                (((boxInd L Q (x - u) : ℝ) : ℂ) * ((boxInd L H u : ℝ) : ℂ)) * eZMod L (ξ * x)
            = ((1 / (H : ℝ) : ℝ) : ℂ) *
                ∑ x : ZMod (2 ^ L), ((boxInd L Q (x - u) : ℝ) : ℂ) * ((boxInd L H u : ℝ) : ℂ) * eZMod L (ξ * x) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = _ := by rw [hre]
    _ = ((1 / (H : ℝ) : ℝ) : ℂ) *
          ((∑ y : ZMod (2 ^ L), ((boxInd L Q y : ℝ) : ℂ) * eZMod L (ξ * y)) *
            ∑ u : ZMod (2 ^ L), ((boxInd L H u : ℝ) : ℂ) * eZMod L (ξ * u)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = ((1 / (H : ℝ) : ℝ) : ℂ) * dftZMod L (boxInd L Q) ξ * dftZMod L (boxInd L H) ξ := by
        unfold dftZMod; ring

private lemma abs_sum_shift_smoothBox_sub_le {L Q H R : ℕ}
    (hH1 : 1 ≤ H) (hQL : Q ≤ 2 ^ L) (hHL : H ≤ 2 ^ L) (hR : 2 ≤ R)
    (hRL : R ≤ 2 ^ L)
    (w : ZMod (2 ^ L) → ℝ) (hw : IsProbWeight L w)
    (ε : ℝ) (hε_nn : 0 ≤ ε)
    (hlow : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R → ‖dftZMod L w ξ‖ ≤ ε)
    (shift : ZMod (2 ^ L)) :
    |∑ x : ZMod (2 ^ L), smoothBox L Q H (x - shift) * w x - (Q : ℝ) / (2 ^ L : ℝ)| ≤
      2 * (Q : ℝ) / (2 ^ L : ℝ) * (R : ℝ) * ε + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) := by
  have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  let φ : ZMod (2 ^ L) → ℝ := fun x => smoothBox L Q H (x - shift)
  have hdft_φ : ∀ ξ : ZMod (2 ^ L), dftZMod L φ ξ = eZMod L (ξ * shift) * dftZMod L (smoothBox L Q H) ξ := by
    intro ξ; unfold φ dftZMod
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight shift) _ _ fun y => ?_
    have he : eZMod L (ξ * y) = eZMod L (ξ * shift) * eZMod L (ξ * (y - shift)) := by
      rw [← eZMod_add]; congr 1; ring
    change (smoothBox L Q H (y - shift) : ℂ) * eZMod L (ξ * y) =
      eZMod L (ξ * shift) * ((smoothBox L Q H (y - shift) : ℂ) * eZMod L (ξ * (y - shift)))
    rw [he]; ring
  have hdft_φ0 : dftZMod L φ 0 = (Q : ℂ) := by
    rw [hdft_φ 0, zero_mul, eZMod_zero, one_mul]
    unfold dftZMod
    have he1 : ∀ x : ZMod (2 ^ L), (smoothBox L Q H x : ℂ) * eZMod L (0 * x) = (smoothBox L Q H x : ℂ) := by
      intro x; rw [zero_mul, eZMod_zero, mul_one]
    simp_rw [he1, ← Complex.ofReal_sum]
    rw [sum_smoothBox hQL hH1 hHL, Complex.ofReal_natCast]
  have hdft_w0 : dftZMod L w 0 = 1 := by
    unfold dftZMod
    have he1 : ∀ x : ZMod (2 ^ L), (w x : ℂ) * eZMod L (0 * x) = (w x : ℂ) := by
      intro x; rw [zero_mul, eZMod_zero, mul_one]
    simp_rw [he1, ← Complex.ofReal_sum]
    rw [hw.2, Complex.ofReal_one]
  have hdft_w_le1 : ∀ ξ : ZMod (2 ^ L), ‖dftZMod L w ξ‖ ≤ 1 := by
    intro ξ; unfold dftZMod
    calc ‖∑ x : ZMod (2 ^ L), (w x : ℂ) * eZMod L (ξ * x)‖
        ≤ ∑ x : ZMod (2 ^ L), ‖(w x : ℂ) * eZMod L (ξ * x)‖ := norm_sum_le _ _
      _ = ∑ x : ZMod (2 ^ L), w x := Finset.sum_congr rfl fun x _ => by
          rw [norm_mul, norm_eZMod, mul_one, Complex.norm_of_nonneg (hw.1 x)]
      _ = 1 := hw.2
  have hpars := dftZMod_parseval_inner L φ w
  have hre_sub : |(2 ^ L : ℝ) * (∑ x : ZMod (2 ^ L), φ x * w x) - (Q : ℝ)| ≤
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ := by
    have hnorm := congrArg (fun z : ℂ => z.re) hpars
    have hlhs_re : (((2 ^ L : ℕ) : ℂ) * ∑ d : ZMod (2 ^ L), ((φ d * w d : ℝ) : ℂ)).re =
        (2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), φ x * w x := by
      have : (((2 ^ L : ℕ) : ℂ) * ∑ d : ZMod (2 ^ L), ((φ d * w d : ℝ) : ℂ)) =
          (((2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), φ x * w x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast (2 ^ L), ← Complex.ofReal_mul]
        congr 2; exact Nat.cast_pow 2 L
      rw [this, Complex.ofReal_re]
    have hsplit0 : (∑ ξ : ZMod (2 ^ L), dftZMod L φ ξ * star (dftZMod L w ξ)).re =
        (Q : ℝ) + ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (dftZMod L φ ξ * star (dftZMod L w ξ)).re := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (2 ^ L))), Complex.add_re, Complex.re_sum]
      congr 1; rw [hdft_φ0, hdft_w0, star_one, mul_one]; simp
    have hdiff_eq : (2 ^ L : ℝ) * (∑ x : ZMod (2 ^ L), φ x * w x) - (Q : ℝ) =
        ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (dftZMod L φ ξ * star (dftZMod L w ξ)).re := by
      linarith [hlhs_re, hnorm, hsplit0]
    rw [hdiff_eq]
    calc |∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (dftZMod L φ ξ * star (dftZMod L w ξ)).re|
        ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), |(dftZMod L φ ξ * star (dftZMod L w ξ)).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ :=
          Finset.sum_le_sum fun ξ _ =>
            (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
  have hnorm_φ : ∀ ξ : ZMod (2 ^ L), ‖dftZMod L φ ξ‖ = ‖dftZMod L (smoothBox L Q H) ξ‖ := fun ξ => by
    rw [hdft_φ ξ, norm_mul, norm_eZMod, one_mul]
  have hφ_le_Q : ∀ ξ : ZMod (2 ^ L), ‖dftZMod L φ ξ‖ ≤ (Q : ℝ) := fun ξ => by
    rw [hnorm_φ ξ]; unfold dftZMod
    calc ‖∑ x : ZMod (2 ^ L), (smoothBox L Q H x : ℂ) * eZMod L (ξ * x)‖
        ≤ ∑ x : ZMod (2 ^ L), ‖(smoothBox L Q H x : ℂ) * eZMod L (ξ * x)‖ := norm_sum_le _ _
      _ = ∑ x : ZMod (2 ^ L), smoothBox L Q H x := Finset.sum_congr rfl fun x _ => by
          rw [norm_mul, norm_eZMod, mul_one, Complex.norm_of_nonneg (smoothBox_nonneg L Q H x)]
      _ = (Q : ℝ) := sum_smoothBox hQL hH1 hHL
  let S_low := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < R)
  let S_hi := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => R ≤ circDist L ξ)
  have hsplit : ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ =
      (∑ ξ ∈ S_low, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖) +
      (∑ ξ ∈ S_hi, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase 0) (fun ξ => circDist L ξ < R)]
    dsimp [S_low, S_hi]; congr 2; ext ξ; simp [not_lt]
  have hL1 : 1 ≤ L := by
    by_contra hlt
    have hL0 : L = 0 := by omega
    subst hL0
    have hR1 : R ≤ 1 := by simpa using hRL
    exact absurd hR1 (by omega)
  have hSlow_card : S_low.card ≤ 2 * R := by
    have hsub : S_low ⊆ (Finset.range R).biUnion (fun d =>
        ({(d : ZMod (2 ^ L)), (-(d : ZMod (2 ^ L)))} : Finset (ZMod (2 ^ L)))) := by
      intro ξ hξ
      have hf := Finset.mem_filter.mp hξ
      have hne : ξ ≠ 0 := (Finset.mem_erase.mp hf.1).1
      have hneg_val : (-ξ).val = 2 ^ L - ξ.val := by
        have := ZMod.neg_val ξ; simp only [hne, ↓reduceIte] at this; exact this
      rw [Finset.mem_biUnion]
      refine ⟨circDist L ξ, Finset.mem_range.mpr hf.2, ?_⟩
      have hcd_lt : circDist L ξ < 2 ^ L := lt_of_lt_of_le hf.2 hRL
      have hcd_eq : min ξ.val (-ξ).val = circDist L ξ := by unfold circDist; rw [hneg_val]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases min_cases ξ.val (-ξ).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · left; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hcd_lt, ← hcd_eq, hmin]
      · right; rw [← neg_eq_iff_eq_neg]; apply ZMod.val_injective
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hcd_lt, ← hcd_eq, hmin]
    calc S_low.card ≤ ((Finset.range R).biUnion (fun d =>
            ({(d : ZMod (2 ^ L)), (-(d : ZMod (2 ^ L)))} : Finset (ZMod (2 ^ L))))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ d ∈ Finset.range R, ({(d : ZMod (2 ^ L)), (-(d : ZMod (2 ^ L)))} : Finset (ZMod (2 ^ L))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Finset.range R, (2 : ℕ) := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * R := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hlow_sum : ∑ ξ ∈ S_low, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ ≤ 2 * (Q : ℝ) * (R : ℝ) * ε := by
    calc ∑ ξ ∈ S_low, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖
        ≤ ∑ _ξ ∈ S_low, (Q : ℝ) * ε := Finset.sum_le_sum fun ξ hξ => by
          have hf := Finset.mem_filter.mp hξ
          exact mul_le_mul (hφ_le_Q ξ) (hlow ξ (Finset.mem_erase.mp hf.1).1 hf.2) (norm_nonneg _) (Nat.cast_nonneg Q)
      _ = (S_low.card : ℝ) * ((Q : ℝ) * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (R : ℝ)) * ((Q : ℝ) * ε) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hSlow_card
      _ = 2 * (Q : ℝ) * (R : ℝ) * ε := by ring
  have hhi_sum : ∑ ξ ∈ S_hi, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ ≤
      (2 ^ L : ℝ) ^ 2 / ((H : ℝ) * (R : ℝ)) := by
    have hterm_le : ∀ ξ ∈ S_hi, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ ≤
        (2 ^ L : ℝ) ^ 2 / (4 * (H : ℝ) * (circDist L ξ : ℝ) ^ 2) := by
      intro ξ hξ
      have hne : ξ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hξ).1).1
      have hsm : ‖dftZMod L φ ξ‖ ≤
          (1 / (H : ℝ)) * ((2 ^ L : ℝ) / (2 * (circDist L ξ : ℝ))) * ((2 ^ L : ℝ) / (2 * (circDist L ξ : ℝ))) := by
        rw [hnorm_φ ξ, dftZMod_smoothBox_eq L Q H ξ, norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_dftZMod_boxInd_le hQL hne) (by positivity))
          (norm_dftZMod_boxInd_le hHL hne) (norm_nonneg _) (by positivity)
      calc ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖
          ≤ ‖dftZMod L φ ξ‖ * 1 := mul_le_mul_of_nonneg_left (hdft_w_le1 ξ) (norm_nonneg _)
        _ = ‖dftZMod L φ ξ‖ := mul_one _
        _ ≤ _ := hsm
        _ = (2 ^ L : ℝ) ^ 2 / (4 * (H : ℝ) * (circDist L ξ : ℝ) ^ 2) := by ring
    let F : ZMod (2 ^ L) → ℝ := fun ξ => (2 ^ L : ℝ) ^ 2 / (4 * (H : ℝ) * (circDist L ξ : ℝ) ^ 2)
    let g : ℕ → ℝ := fun d => (2 ^ L : ℝ) ^ 2 / (4 * (H : ℝ) * (d : ℝ) ^ 2)
    have hfiber : ∑ ξ ∈ S_hi, F ξ ≤ ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), 2 * g d := by
      have h_le_fib : ∑ ξ ∈ S_hi, F ξ = ∑ d ∈ Finset.Icc R (2 ^ (L - 1)),
          ∑ ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), F ξ := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext ξ; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
          constructor
          · intro hξ
            have hcd_le : circDist L ξ ≤ 2 ^ (L - 1) := by
              have hne : ξ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hξ).1).1
              have hneg_val : (-ξ).val = 2 ^ L - ξ.val := by
                have := ZMod.neg_val ξ; simp only [hne, ↓reduceIte] at this; exact this
              have h2L_half : 2 * 2 ^ (L - 1) = 2 ^ L := by
                conv_rhs => rw [← Nat.sub_add_cancel hL1, pow_add, pow_one, mul_comm]
              unfold circDist; omega
            exact ⟨circDist L ξ, ⟨(Finset.mem_filter.mp hξ).2, hcd_le⟩, hξ, rfl⟩
          · rintro ⟨d, _, hξ, _⟩; exact hξ
        · intro d₁ _ d₂ _ hne s hs₁ hs₂ x hx
          exact absurd ((Finset.mem_filter.mp (hs₁ hx)).2.symm.trans (Finset.mem_filter.mp (hs₂ hx)).2) hne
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
          have h2L_half : 2 * 2 ^ (L - 1) = 2 ^ L := by
            conv_rhs => rw [← Nat.sub_add_cancel hL1, pow_add, pow_one, mul_comm]
          have hd_lt : d < 2 ^ L := by have := (Finset.mem_Icc.mp hd).2; omega
          have hcd_eq : min ξ.val (-ξ).val = d := by
            have h1 : circDist L ξ = d := hmem.2
            unfold circDist at h1; rwa [← hneg_val] at h1
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases min_cases ξ.val (-ξ).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · left; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt, ← hcd_eq, hmin]
          · right; rw [← neg_eq_iff_eq_neg]; apply ZMod.val_injective
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt, ← hcd_eq, hmin]
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le_2) (by dsimp [g]; positivity)
    have hsum_rewrite : ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), 2 * g d =
        ((2 ^ L : ℝ) ^ 2 / (2 * (H : ℝ))) * ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), (1 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_; dsimp [g]; ring
    calc ∑ ξ ∈ S_hi, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖
        ≤ ∑ ξ ∈ S_hi, F ξ := Finset.sum_le_sum hterm_le
      _ ≤ ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), 2 * g d := hfiber
      _ = ((2 ^ L : ℝ) ^ 2 / (2 * (H : ℝ))) * ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), (1 : ℝ) / (d : ℝ) ^ 2 := hsum_rewrite
      _ ≤ ((2 ^ L : ℝ) ^ 2 / (2 * (H : ℝ))) * (2 / (R : ℝ)) :=
          mul_le_mul_of_nonneg_left (inv_sq_sum_Ioc_le hR) (by positivity)
      _ = (2 ^ L : ℝ) ^ 2 / ((H : ℝ) * (R : ℝ)) := by ring
  have hdiv := div_le_div_of_nonneg_right (hre_sub.trans (hsplit ▸ add_le_add hlow_sum hhi_sum)) h2L_pos.le
  have hdiv_lhs : |(2 ^ L : ℝ) * (∑ x : ZMod (2 ^ L), φ x * w x) - (Q : ℝ)| / (2 ^ L : ℝ) =
      |∑ x : ZMod (2 ^ L), φ x * w x - (Q : ℝ) / (2 ^ L : ℝ)| := by
    rw [← abs_of_pos h2L_pos, ← abs_div, abs_of_pos h2L_pos]
    congr 1; field_simp [h2L_pos.ne']
  rw [hdiv_lhs] at hdiv
  calc |∑ x : ZMod (2 ^ L), φ x * w x - (Q : ℝ) / (2 ^ L : ℝ)|
      ≤ (2 * (Q : ℝ) * (R : ℝ) * ε + (2 ^ L : ℝ) ^ 2 / ((H : ℝ) * (R : ℝ))) / (2 ^ L : ℝ) := hdiv
    _ = 2 * (Q : ℝ) / (2 ^ L : ℝ) * (R : ℝ) * ε + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) := by
        field_simp [h2L_pos.ne']

theorem cellTV_le_low_pass_fejer {a L H R : ℕ}
    (_ha : 1 ≤ a) (hH1 : 1 ≤ H) (hR : 2 ≤ R) (hRL : R ≤ 2 ^ L)
    (hHL : H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L)
    (w : ZMod (2 ^ L) → ℝ) (hw : IsProbWeight L w)
    (ε : ℝ) (hε_nn : 0 ≤ ε)
    (hlow : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R → ‖dftZMod L w ξ‖ ≤ ε) :
    cellTV a L w ≤
      ((3 ^ a : ℝ) / 2) *
        (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) +
      (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε := by
  let q := 3 ^ a
  let n2 := 2 ^ L
  have hq : 0 < q := pow_pos (by decide : 0 < 3) a
  have hn2 : 0 < n2 := pow_pos (by decide : 0 < 2) L
  have hper_r : ∀ r ∈ Finset.range q,
      |cellMass a L w r - 1 / (q : ℝ)| ≤
        1 / (n2 : ℝ) + (2 * (H : ℝ) / (n2 : ℝ) + (n2 : ℝ) / ((H : ℝ) * (R : ℝ))) +
          2 * (((((r + 1) * n2 + q - 1) / q - (r * n2 + q - 1) / q : ℕ) : ℝ) + (H : ℝ)) /
            (n2 : ℝ) * (R : ℝ) * ε := by
    intro r hr
    have hrq : r < q := Finset.mem_range.mp hr
    let lo : ℕ := (r * n2 + q - 1) / q
    let hi : ℕ := ((r + 1) * n2 + q - 1) / q
    let Q : ℕ := hi - lo
    have hlo_b : r * n2 ≤ q * lo ∧ q * lo ≤ r * n2 + q - 1 := by
      have hrem := (Nat.div_add_mod (r * n2 + q - 1) q).symm
      have hm := Nat.mod_lt (r * n2 + q - 1) hq
      change r * n2 + q - 1 = q * lo + (r * n2 + q - 1) % q at hrem; omega
    have hhi_b : (r + 1) * n2 ≤ q * hi ∧ q * hi ≤ (r + 1) * n2 + q - 1 := by
      have hrem := (Nat.div_add_mod ((r + 1) * n2 + q - 1) q).symm
      have hm := Nat.mod_lt ((r + 1) * n2 + q - 1) hq
      change (r + 1) * n2 + q - 1 = q * hi + ((r + 1) * n2 + q - 1) % q at hrem; omega
    have hlo_le_hi : lo ≤ hi := by
      refine Nat.div_le_div_right ?_
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hhi_le_n2 : hi ≤ n2 := by
      have hnum : (r + 1) * n2 + q - 1 ≤ q * n2 + (q - 1) := by
        have hr1 : r + 1 ≤ q := hrq
        have hm := Nat.mul_le_mul_right n2 hr1
        omega
      have hdiv_ub : (q * n2 + (q - 1)) / q = n2 :=
        Nat.div_eq_of_lt_le (by nlinarith) (calc q * n2 + (q - 1) < q * n2 + q := by omega
          _ = (n2 + 1) * q := by ring)
      exact le_trans (Nat.div_le_div_right hnum) (by rw [hdiv_ub])
    have hQ_ub : Q ≤ (n2 + q - 1) / q := by
      have hqQ : q * Q ≤ n2 + q - 1 := by
        have h1 : q * Q + q * lo = q * hi := by
          dsimp [Q]; zify [hlo_le_hi]; ring
        have hmul : (r + 1) * n2 = r * n2 + n2 := by ring
        omega
      have hrem := (Nat.div_add_mod (n2 + q - 1) q).symm
      have hm := Nat.mod_lt (n2 + q - 1) hq
      by_contra hbad
      have hge : (n2 + q - 1) / q + 1 ≤ Q := by omega
      have h2 : q * ((n2 + q - 1) / q + 1) ≤ q * Q := Nat.mul_le_mul_left q hge
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    have hQH_le : Q + H ≤ n2 := by
      have : H + (n2 + q - 1) / q + 1 ≤ n2 := hHL
      change hi - lo + H ≤ 2 ^ L
      omega
    have hQ_card_diff : |((Q : ℝ) / (n2 : ℝ)) - 1 / (q : ℝ)| ≤ 1 / (n2 : ℝ) := by
      have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hn2R : (0 : ℝ) < n2 := Nat.cast_pos.mpr hn2
      have hmul : (r + 1) * n2 = r * n2 + n2 := by ring
      have hqQ_lo : (q : ℝ) * (Q : ℝ) ≥ (n2 : ℝ) - (q : ℝ) := by
        have hsubN : n2 ≤ q * Q + q := by
          have : q * Q + q * lo = q * hi := by dsimp [Q]; zify [hlo_le_hi]; ring
          omega
        exact_mod_cast (by linarith : (n2 : ℤ) - q ≤ q * Q)
      have hqQ_hi : (q : ℝ) * (Q : ℝ) ≤ (n2 : ℝ) + (q : ℝ) := by
        have haddN : q * Q ≤ n2 + q := by
          have : q * Q + q * lo = q * hi := by dsimp [Q]; zify [hlo_le_hi]; ring
          omega
        exact_mod_cast (by linarith : (q : ℤ) * Q ≤ n2 + q)
      have hnum : |(Q : ℝ) * (q : ℝ) - (n2 : ℝ)| ≤ (q : ℝ) := by
        rw [abs_sub_le_iff]; constructor <;> linarith
      calc |(Q : ℝ) / (n2 : ℝ) - 1 / (q : ℝ)|
          = |(Q : ℝ) * (q : ℝ) - (n2 : ℝ)| / ((n2 : ℝ) * (q : ℝ)) := by
            rw [div_sub_div _ _ hn2R.ne' hqR.ne', abs_div, abs_of_pos (mul_pos hn2R hqR)]
            congr 1; ring
        _ ≤ (q : ℝ) / ((n2 : ℝ) * (q : ℝ)) := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 1 / (n2 : ℝ) := by field_simp [hqR.ne', hn2R.ne']
    have hcell_eq : cellMass a L w r =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => lo ≤ x.val ∧ x.val < hi), w x := by
      unfold cellMass; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold realCell
      constructor
      · intro hrx
        have hdiv := (Nat.div_add_mod (q * x.val) n2).symm
        have hm := Nat.mod_lt (q * x.val) hn2
        rw [hrx, mul_comm n2 r] at hdiv
        constructor <;> by_contra hbad
        · have h1 : q * x.val + q ≤ q * lo := by
            calc q * x.val + q = q * (x.val + 1) := by ring
              _ ≤ q * lo := Nat.mul_le_mul_left q (by omega)
          omega
        · have h1 : (r + 1) * n2 ≤ q * x.val :=
            le_trans hhi_b.1 (Nat.mul_le_mul_left q (by omega))
          have hmul : (r + 1) * n2 = r * n2 + n2 := by ring
          omega
      · intro hx
        have h1 : r * n2 ≤ q * x.val := le_trans hlo_b.1 (Nat.mul_le_mul_left q hx.1)
        have h2 : q * x.val < (r + 1) * n2 := by
          have hqx : q * x.val + q ≤ q * hi := by
            calc q * x.val + q = q * (x.val + 1) := by ring
              _ ≤ q * hi := Nat.mul_le_mul_left q hx.2
          omega
        exact Nat.div_eq_of_lt_le h1 h2
    let shPlus : ZMod (2 ^ L) := (lo : ZMod (2 ^ L)) - (H : ZMod (2 ^ L))
    have hupper_dom : cellMass a L w r ≤ ∑ x : ZMod (2 ^ L), smoothBox L (Q + H) H (x - shPlus) * w x := by
      rw [hcell_eq]
      calc ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => lo ≤ x.val ∧ x.val < hi), w x
          ≤ ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => lo ≤ x.val ∧ x.val < hi),
              smoothBox L (Q + H) H (x - shPlus) * w x := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hmem := (Finset.mem_filter.mp hx).2
            have hdiff_eq : x - shPlus = (((x.val - lo + H : ℕ) : ZMod (2 ^ L))) := by
              have hxv : (x : ZMod (2 ^ L)) = (x.val : ZMod (2 ^ L)) := (ZMod.natCast_zmod_val x).symm
              dsimp [shPlus]
              conv_lhs => rw [hxv]
              rw [show (x.val - lo + H : ℕ) = x.val + H - lo by omega, Nat.cast_sub (by omega), Nat.cast_add]
              ring
            have hval_eq : (x - shPlus).val = x.val - lo + H := by
              rw [hdiff_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            rw [smoothBox_eq_one_on_interior hH1 (by omega) (x - shPlus) (by omega) (by omega), one_mul]
        _ ≤ ∑ x : ZMod (2 ^ L), smoothBox L (Q + H) H (x - shPlus) * w x :=
            Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (smoothBox_nonneg _ _ _ _) (hw.1 x)
    have hn2_eqR : (n2 : ℝ) = (2 : ℝ) ^ L := by dsimp [n2]; push_cast; rfl
    have hq_eqR : (q : ℝ) = (3 : ℝ) ^ a := by dsimp [q]; push_cast; rfl
    have hupper_bnd := abs_sum_shift_smoothBox_sub_le hH1 hQH_le (by omega) hR hRL w hw ε hε_nn hlow shPlus
    have hcell_ub : cellMass a L w r - (Q : ℝ) / (n2 : ℝ) ≤
        (H : ℝ) / (n2 : ℝ) +
          (2 * ((Q : ℝ) + (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε + (n2 : ℝ) / ((H : ℝ) * (R : ℝ))) := by
      have h1 := (abs_le.mp hupper_bnd).2
      have hQH_R : ((Q + H : ℕ) : ℝ) = (Q : ℝ) + (H : ℝ) := by push_cast; ring
      rw [← hn2_eqR] at h1
      change ∑ x : ZMod (2 ^ L), smoothBox L (Q + H) H (x - shPlus) * w x - ((Q + H : ℕ) : ℝ) / (n2 : ℝ) ≤ _ at h1
      rw [hQH_R] at h1
      linarith [hupper_dom, h1, show ((Q : ℝ) + (H : ℝ)) / (n2 : ℝ) - (Q : ℝ) / (n2 : ℝ) = (H : ℝ) / (n2 : ℝ) by ring]
    have hcell_lb : -((H : ℝ) / (n2 : ℝ) +
          (2 * ((Q : ℝ) + (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε + (n2 : ℝ) / ((H : ℝ) * (R : ℝ)))) ≤
        cellMass a L w r - (Q : ℝ) / (n2 : ℝ) := by
      rcases le_or_gt Q H with hQH | hHQ
      · have hcm_nn : 0 ≤ cellMass a L w r := by unfold cellMass; exact Finset.sum_nonneg fun x _ => hw.1 x
        have hn2R : (0 : ℝ) < n2 := Nat.cast_pos.mpr hn2
        have hQR_le : (Q : ℝ) / (n2 : ℝ) ≤ (H : ℝ) / (n2 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hQH) hn2R.le
        have hpos_tail : 0 ≤ 2 * ((Q : ℝ) + (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε + (n2 : ℝ) / ((H : ℝ) * (R : ℝ)) := by
          positivity
        linarith
      · let shMinus : ZMod (2 ^ L) := (lo : ZMod (2 ^ L))
        have hQ_sub_le : Q - H ≤ 2 ^ L := by omega
        have hlower_dom : ∑ x : ZMod (2 ^ L), smoothBox L (Q - H) H (x - shMinus) * w x ≤ cellMass a L w r := by
          rw [hcell_eq]
          calc ∑ x : ZMod (2 ^ L), smoothBox L (Q - H) H (x - shMinus) * w x
              = ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => lo ≤ x.val ∧ x.val < hi),
                  smoothBox L (Q - H) H (x - shMinus) * w x := by
                refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hxnot => ?_).symm
                have hnot : ¬ (lo ≤ x.val ∧ x.val < hi) := fun h => hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have hz_ge : Q ≤ (x - shMinus).val := by
                  have hshv : shMinus.val = lo := by
                    dsimp [shMinus]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
                  have hshv_le : shMinus.val ≤ 2 ^ L := shMinus.val_lt.le
                  rcases lt_or_ge x.val lo with hlt | hge
                  · have hadd : ((x - shMinus) + shMinus).val = x.val := by rw [sub_add_cancel]
                    rw [ZMod.val_add, hshv] at hadd
                    have hlt2 : (x - shMinus).val < 2 ^ L := (x - shMinus).val_lt
                    by_cases hsum : (x - shMinus).val + lo < 2 ^ L
                    · rw [Nat.mod_eq_of_lt hsum] at hadd; omega
                    · have hmod : ((x - shMinus).val + lo) % 2 ^ L = (x - shMinus).val + lo - 2 ^ L := by
                        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                      rw [hmod] at hadd
                      omega
                  · have hge_hi : hi ≤ x.val := by omega
                    have hpos : (x - shMinus).val = x.val - lo := by
                      have h1 := @ZMod.val_sub (2 ^ L) _ x shMinus (by rw [hshv]; exact hge)
                      rwa [hshv] at h1
                    omega
                rw [smoothBox_eq_zero_of_ge hHQ.le (x - shMinus) hz_ge, zero_mul]
            _ ≤ ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => lo ≤ x.val ∧ x.val < hi), 1 * w x :=
                Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
                  (smoothBox_le_one hH1 (by omega) _) (hw.1 x)
            _ = ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => lo ≤ x.val ∧ x.val < hi), w x := by
                simp only [one_mul]
        have hlower_bnd := abs_sum_shift_smoothBox_sub_le hH1 hQ_sub_le (by omega) hR hRL w hw ε hε_nn hlow shMinus
        have h1 := (abs_le.mp hlower_bnd).1
        have hQsub_R : ((Q - H : ℕ) : ℝ) = (Q : ℝ) - (H : ℝ) := by rw [Nat.cast_sub hHQ.le]
        rw [← hn2_eqR] at h1
        change -((2 * ((Q - H : ℕ) : ℝ) / (n2 : ℝ) * (R : ℝ) * ε + (n2 : ℝ) / ((H : ℝ) * (R : ℝ)))) ≤
          ∑ x : ZMod (2 ^ L), smoothBox L (Q - H) H (x - shMinus) * w x - ((Q - H : ℕ) : ℝ) / (n2 : ℝ) at h1
        rw [hQsub_R] at h1
        have hterm_le : 2 * ((Q : ℝ) - (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε ≤
            2 * ((Q : ℝ) + (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε := by
          have hn2R : (0 : ℝ) < n2 := Nat.cast_pos.mpr hn2
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) hn2R.le)
              (Nat.cast_nonneg R))
            hε_nn
        linarith [hlower_dom, h1, hterm_le, show ((Q : ℝ) - (H : ℝ)) / (n2 : ℝ) - (Q : ℝ) / (n2 : ℝ) = -((H : ℝ) / (n2 : ℝ)) by ring]
    have hcell_Q : |cellMass a L w r - (Q : ℝ) / (n2 : ℝ)| ≤
        (H : ℝ) / (n2 : ℝ) + (2 * ((Q : ℝ) + (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε + (n2 : ℝ) / ((H : ℝ) * (R : ℝ))) :=
      abs_le.mpr ⟨hcell_lb, hcell_ub⟩
    have htri : |cellMass a L w r - 1 / (q : ℝ)| ≤
        |cellMass a L w r - (Q : ℝ) / (n2 : ℝ)| + |(Q : ℝ) / (n2 : ℝ) - 1 / (q : ℝ)| := abs_sub_le _ _ _
    have h1_le : (H : ℝ) / (n2 : ℝ) ≤ 2 * (H : ℝ) / (n2 : ℝ) := by
      have hnn : 0 ≤ (H : ℝ) / (n2 : ℝ) := by positivity
      rw [mul_div_assoc]
      linarith
    linarith [htri, hcell_Q, hQ_card_diff, h1_le]
  have hsum_Q : (∑ r ∈ Finset.range q,
      ((((r + 1) * n2 + q - 1) / q - (r * n2 + q - 1) / q : ℕ) : ℝ)) = (n2 : ℝ) := by
    have hsplit : ∀ r : ℕ, r ∈ Finset.range q →
        ((((r + 1) * n2 + q - 1) / q - (r * n2 + q - 1) / q : ℕ) : ℝ) =
          ((((r + 1) * n2 + q - 1) / q : ℕ) : ℝ) - (((r * n2 + q - 1) / q : ℕ) : ℝ) := by
      intro r _
      refine Nat.cast_sub (Nat.div_le_div_right ?_)
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_range_sub (fun r => (((r * n2 + q - 1) / q : ℕ) : ℝ))]
    have h0 : (0 * n2 + q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
    have hq_end : (q * n2 + q - 1) / q = n2 :=
      Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (calc q * n2 + q - 1 < q * n2 + q := by omega
        _ = (n2 + 1) * q := by ring)
    rw [h0, hq_end, Nat.cast_zero, sub_zero]
  have hn2_eqR : (n2 : ℝ) = (2 : ℝ) ^ L := by dsimp [n2]; push_cast; rfl
  have hq_eqR : (q : ℝ) = (3 : ℝ) ^ a := by dsimp [q]; push_cast; rfl
  unfold cellTV
  calc (1 / 2 : ℝ) * ∑ r ∈ Finset.range (3 ^ a), |cellMass a L w r - 1 / (3 ^ a : ℝ)|
      = (1 / 2 : ℝ) * ∑ r ∈ Finset.range q, |cellMass a L w r - 1 / (q : ℝ)| := by
        rw [hq_eqR]
    _ ≤ (1 / 2 : ℝ) * ∑ r ∈ Finset.range q,
          (1 / (n2 : ℝ) + (2 * (H : ℝ) / (n2 : ℝ) + (n2 : ℝ) / ((H : ℝ) * (R : ℝ))) +
            2 * (((((r + 1) * n2 + q - 1) / q - (r * n2 + q - 1) / q : ℕ) : ℝ) + (H : ℝ)) /
              (n2 : ℝ) * (R : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_r) (by norm_num)
    _ = ((q : ℝ) / 2) * (2 * (H : ℝ) / (n2 : ℝ) + 1 / (n2 : ℝ) + (n2 : ℝ) / ((H : ℝ) * (R : ℝ))) +
          ((n2 : ℝ) + (q : ℝ) * (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hsec : (∑ r ∈ Finset.range q,
              2 * (((((r + 1) * n2 + q - 1) / q - (r * n2 + q - 1) / q : ℕ) : ℝ) + (H : ℝ)) /
                (n2 : ℝ) * (R : ℝ) * ε) =
              2 * ((n2 : ℝ) + (q : ℝ) * (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε := by
            have hfac : ∀ r ∈ Finset.range q,
                2 * (((((r + 1) * n2 + q - 1) / q - (r * n2 + q - 1) / q : ℕ) : ℝ) + (H : ℝ)) /
                  (n2 : ℝ) * (R : ℝ) * ε =
                (2 * (R : ℝ) * ε / (n2 : ℝ)) *
                  (((((r + 1) * n2 + q - 1) / q - (r * n2 + q - 1) / q : ℕ) : ℝ) + (H : ℝ)) := fun _ _ => by ring
            rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_Q,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          rw [hsec]; ring
    _ ≤ ((3 ^ a : ℝ) / 2) *
          (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) +
        (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε := by
          rw [← hn2_eqR, ← hq_eqR]
          have hn2_ne : (n2 : ℝ) ≠ 0 := by positivity
          have heq1 : ((n2 : ℝ) + (q : ℝ) * (H : ℝ)) / (n2 : ℝ) = 1 + (q : ℝ) * (H : ℝ) / (n2 : ℝ) := by
            field_simp [hn2_ne]
          rw [heq1]
          have hle_eps : (1 + (q : ℝ) * (H : ℝ) / (n2 : ℝ)) * (R : ℝ) * ε ≤
              (1 + (q : ℝ) * ((H : ℝ) + 1) / (n2 : ℝ)) * (R : ℝ) * ε := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg R)) hε_nn
            have : (q : ℝ) * (H : ℝ) / (n2 : ℝ) ≤ (q : ℝ) * ((H : ℝ) + 1) / (n2 : ℝ) :=
              div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]) (by positivity)
            linarith
          linarith

lemma ballot_cellTV_le_swapCosineAvg {a L H R : ℕ}
    (ha : 1 ≤ a) (hH1 : 1 ≤ H) (hR : 2 ≤ R) (hRL : R ≤ 2 ^ L)
    (hHL : H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L)
    (hpos : 0 < ∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y)
    (ε : ℝ) (hε_nn : 0 ≤ ε)
    (hcos : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R → swapCosineAvg L ξ ≤ ε) :
    cellTV a L (ballotProbH 1 1 L) ≤
      ((3 ^ a : ℝ) / 2) *
        (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) +
      (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε := by
  refine cellTV_le_low_pass_fejer ha hH1 hR hRL hHL (ballotProbH 1 1 L)
    (ballotProbH_isProbWeight hpos) ε hε_nn fun ξ hne hdist => ?_
  exact (norm_dftZMod_ballotProbH_le_swapCosineAvg hpos ξ).trans (hcos ξ hne hdist)

end CollatzAnalytic.FejerCellLowPassCore

-- APAF Bioinformatics | FejerCellLowPassCore.lean | Approved | 2026-12-10
