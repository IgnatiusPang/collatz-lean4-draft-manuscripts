/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section6ZModFourier
import CollatzAnalytic.Section6PrefixInjectivity

/-!
# `CollatzSynthesis.TwistedZModFourierCore`
-/

namespace CollatzSynthesis.Tier3BClosure

open scoped BigOperators Classical
open CollatzLean CollatzAnalytic CollatzSynthesis
noncomputable section

/-- Non-vanishing `NeZero (3 ^ k)` instance for `ZMod (3 ^ k)` sums. -/
instance neZero_three_pow_syn (k : ℕ) : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩

/-- Unit-modulus helper for real halving-sum twists `exp(i * θ * n)`. -/
theorem norm_exp_twist (θ : ℝ) (n : ℕ) :
    ‖Complex.exp (((θ * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (θ * (n : ℝ))

private lemma t22Four_three_pow_mod_two (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [pow_succ]; omega

/-- Complex-valued discrete Fourier transform on `ZMod M`. -/
def zmodFTC (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (ξ : ZMod M) : ℂ :=
  ∑ w : ZMod M, f w * stdChar M (ξ * w)

private lemma t22Four_normSq_eq_mul_star (z : ℂ) : (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Complex Parseval identity on `ZMod M`: `∑ ξ, ‖zmodFTC M f ξ‖^2 = M * ∑ w, ‖f w‖^2`. -/
theorem parseval_zmodFTC (M : ℕ) [NeZero M] (hM : 1 ≤ M) (f : ZMod M → ℂ) :
    ∑ ξ : ZMod M, ‖zmodFTC M f ξ‖ ^ 2 = (M : ℝ) * ∑ w : ZMod M, ‖f w‖ ^ 2 := by
  have hcomplex :
      (∑ ξ : ZMod M, zmodFTC M f ξ * star (zmodFTC M f ξ)) =
        (M : ℂ) * ∑ w : ZMod M, f w * star (f w) := by
    have hstar : ∀ ξ : ZMod M,
        star (zmodFTC M f ξ) = ∑ v : ZMod M, star (f v) * stdChar M (-ξ * v) := by
      intro ξ
      unfold zmodFTC
      rw [star_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [star_mul, mul_comm (star (stdChar M (ξ * v)))]
      congr 1
      rw [Complex.star_def]
      have hmul : stdChar M (ξ * v) * stdChar M (-ξ * v) = 1 := by
        rw [← stdChar_add]; simp
      have hunit : stdChar M (ξ * v) * (starRingEnd ℂ) (stdChar M (ξ * v)) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_stdChar]; norm_num
      exact mul_left_cancel₀ (fun h0 => by
        have := congrArg norm h0; simp [norm_stdChar] at this) (hunit.trans hmul.symm)
    calc ∑ ξ : ZMod M, zmodFTC M f ξ * star (zmodFTC M f ξ)
        = ∑ ξ : ZMod M, ∑ w : ZMod M, ∑ v : ZMod M,
            (f w * stdChar M (ξ * w)) * (star (f v) * stdChar M (-ξ * v)) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [hstar, zmodFTC, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ w : ZMod M, ∑ v : ZMod M, (f w * star (f v)) *
            ∑ ξ : ZMod M, stdChar M ((w - v) * ξ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          have hex : stdChar M (ξ * w) * stdChar M (-ξ * v) = stdChar M ((w - v) * ξ) := by
            rw [← stdChar_add]; congr 1; ring
          calc (f w * stdChar M (ξ * w)) * (star (f v) * stdChar M (-ξ * v))
              = (f w * star (f v)) * (stdChar M (ξ * w) * stdChar M (-ξ * v)) := by ring
            _ = (f w * star (f v)) * stdChar M ((w - v) * ξ) := by rw [hex]
      _ = ∑ w : ZMod M, ∑ v : ZMod M,
            if w = v then (f w * star (f v)) * (M : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
          rw [sum_stdChar_mul M hM (w - v)]
          by_cases hwv : w = v
          · simp [hwv]
          · simp [hwv, sub_ne_zero.mpr hwv]
      _ = (M : ℂ) * ∑ w : ZMod M, f w * star (f w) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_ite_eq Finset.univ w (fun v => (f w * star (f v)) * (M : ℂ))]
          simp [mul_comm]
  have hre := congrArg Complex.re hcomplex
  have hL : (∑ ξ : ZMod M, zmodFTC M f ξ * star (zmodFTC M f ξ)).re =
      ∑ ξ : ZMod M, ‖zmodFTC M f ξ‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => (t22Four_normSq_eq_mul_star _).symm
  have hR : ((M : ℂ) * ∑ w : ZMod M, f w * star (f w)).re =
      (M : ℝ) * ∑ w : ZMod M, ‖f w‖ ^ 2 := by
    have hsum_eq : ∑ w : ZMod M, f w * star (f w) =
        ((∑ w : ZMod M, ‖f w‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hsum_eq]; norm_cast
  linarith

/-- Complex marginal pushforward `ZMod (3^N) → ZMod (3^k)`. -/
def marginal3C (N k : ℕ) (hk : k ≤ N) (f : ZMod (3 ^ N) → ℂ) (y : ZMod (3 ^ k)) : ℂ :=
  ∑ x : ZMod (3 ^ N), if projMod3Pow N k hk x = y then f x else 0

/-- Complex single-step lift difference `f(w) - (1/3) · marginal3C(f)(proj w)` on `ZMod (3^(j+1))`. -/
def liftDiffC (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℂ) (w : ZMod (3 ^ (j + 1))) : ℂ :=
  f w - (1 / 3 : ℂ) * marginal3C (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w)

private lemma t22Four_liftDiffC_re_im (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℂ)
    (w : ZMod (3 ^ (j + 1))) :
    liftDiffC j f w =
      (liftDiff j (fun x => (f x).re) w : ℂ) +
        (liftDiff j (fun x => (f x).im) w : ℂ) * Complex.I := by
  unfold liftDiffC liftDiff marginal3C marginal3
  have hm_re : (∑ x : ZMod (3 ^ (j + 1)),
      if projMod3Pow (j + 1) j (Nat.le_succ j) x =
          projMod3Pow (j + 1) j (Nat.le_succ j) w then (f x).re else 0) =
      (∑ x : ZMod (3 ^ (j + 1)),
        if projMod3Pow (j + 1) j (Nat.le_succ j) x =
            projMod3Pow (j + 1) j (Nat.le_succ j) w then f x else 0).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have hm_im : (∑ x : ZMod (3 ^ (j + 1)),
      if projMod3Pow (j + 1) j (Nat.le_succ j) x =
          projMod3Pow (j + 1) j (Nat.le_succ j) w then (f x).im else 0) =
      (∑ x : ZMod (3 ^ (j + 1)),
        if projMod3Pow (j + 1) j (Nat.le_succ j) x =
            projMod3Pow (j + 1) j (Nat.le_succ j) w then f x else 0).im := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hm_re, hm_im]
  set S := ∑ x : ZMod (3 ^ (j + 1)),
    if projMod3Pow (j + 1) j (Nat.le_succ j) x =
        projMod3Pow (j + 1) j (Nat.le_succ j) w then f x else 0
  push_cast
  have hf := (Complex.re_add_im (f w)).symm
  have hS := (Complex.re_add_im S).symm
  linear_combination hf - (1 / 3 : ℂ) * hS

/-- Fourier transform of `liftDiffC j f` kills `3 ∣ ξ.val` and preserves primitive frequencies. -/
theorem zmodFTC_liftDiffC (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℂ) (ξ : ZMod (3 ^ (j + 1))) :
    zmodFTC (3 ^ (j + 1)) (liftDiffC j f) ξ =
      if 3 ∣ ξ.val then 0 else zmodFTC (3 ^ (j + 1)) f ξ := by
  have hlin : ∀ g₁ g₂ : ZMod (3 ^ (j + 1)) → ℝ,
      zmodFTC (3 ^ (j + 1)) (fun w => (g₁ w : ℂ) + (g₂ w : ℂ) * Complex.I) ξ =
        zmodFT (3 ^ (j + 1)) g₁ ξ + Complex.I * zmodFT (3 ^ (j + 1)) g₂ ξ := by
    intro g₁ g₂
    unfold zmodFTC zmodFT
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hld : zmodFTC (3 ^ (j + 1)) (liftDiffC j f) ξ =
      zmodFT (3 ^ (j + 1)) (liftDiff j fun x => (f x).re) ξ +
        Complex.I * zmodFT (3 ^ (j + 1)) (liftDiff j fun x => (f x).im) ξ := by
    rw [← hlin]
    exact Finset.sum_congr rfl fun w _ => by rw [t22Four_liftDiffC_re_im]
  have hf_eq : zmodFTC (3 ^ (j + 1)) f ξ =
      zmodFT (3 ^ (j + 1)) (fun x => (f x).re) ξ +
        Complex.I * zmodFT (3 ^ (j + 1)) (fun x => (f x).im) ξ := by
    rw [← hlin]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only
    rw [Complex.re_add_im]
  rw [hld, zmodFT_liftDiff, zmodFT_liftDiff, hf_eq]
  split_ifs <;> ring

private lemma t22Four_projMod3Pow_add_kernel (j r : ℕ) (w : ZMod (3 ^ (j + 1))) :
    projMod3Pow (j + 1) j (Nat.le_succ j) (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
      projMod3Pow (j + 1) j (Nat.le_succ j) w := by
  rw [map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem sum_fiber_eq_marginal3C (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℂ) (w : ZMod (3 ^ (j + 1))) :
    ∑ r ∈ Finset.range 3, f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
      marginal3C (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) := by
  unfold marginal3C
  have hfib :
      (Finset.univ.filter fun x : ZMod (3 ^ (j + 1)) =>
        projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w) =
      (Finset.range 3).image (fun r => w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      have hdiff_proj : projMod3Pow (j + 1) j (Nat.le_succ j) (x - w) = 0 := by
        rw [map_sub, hx, sub_self]
      have hdvd : ((3 ^ j : ℕ) : ℤ) ∣ ((x - w).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h1 : projMod3Pow (j + 1) j (Nat.le_succ j) (((x - w).val : ℕ) : ZMod (3 ^ (j + 1))) =
            (((x - w).val : ℕ) : ZMod (3 ^ j)) := map_natCast _ _
        rw [ZMod.natCast_zmod_val] at h1
        simpa using h1.symm.trans hdiff_proj
      obtain ⟨r, hr_eq⟩ := Int.ofNat_dvd.mp hdvd
      have hr_lt : r < 3 := by
        have hlt : 3 ^ j * r < 3 ^ (j + 1) := by rw [← hr_eq]; exact ZMod.val_lt _
        rw [pow_succ] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨r, hr_lt, ?_⟩
      have hcast : ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))) = x - w := by
        rw [← hr_eq, ZMod.natCast_zmod_val]
      rw [hcast]; ring
    · rintro ⟨r, _, rfl⟩
      exact t22Four_projMod3Pow_add_kernel j r w
  have hinj : Set.InjOn (fun r => w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) (Finset.range 3) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hlt1 : r₁ < 3 := Finset.mem_range.mp hr₁
    have hlt2 : r₂ < 3 := Finset.mem_range.mp hr₂
    have hval := congrArg ZMod.val (add_left_cancel heq)
    have hm1 : 3 ^ j * r₁ < 3 ^ (j + 1) := by
      rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left hlt1 (pow_pos (by decide) j)
    have hm2 : 3 ^ j * r₂ < 3 ^ (j + 1) := by
      rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left hlt2 (pow_pos (by decide) j)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at hval
    exact Nat.mul_left_cancel (pow_pos (by decide) j) hval
  rw [← Finset.sum_filter, hfib, Finset.sum_image hinj]

theorem sum_liftDiffC_norm_le_two (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℂ) :
    ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j f w‖ ≤ 2 * ∑ w : ZMod (3 ^ (j + 1)), ‖f w‖ := by
  let proj := projMod3Pow (j + 1) j (Nat.le_succ j)
  have hpt : ∀ w, ‖liftDiffC j f w‖ ≤
      ‖f w‖ + (1 / 3 : ℝ) * ∑ x : ZMod (3 ^ (j + 1)), if proj x = proj w then ‖f x‖ else 0 := by
    intro w
    unfold liftDiffC marginal3C
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun x _ => by split_ifs <;> simp)) (by norm_num)
  refine (Finset.sum_le_sum fun w _ => hpt w).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hfib3 : ∀ x : ZMod (3 ^ (j + 1)),
      (∑ w : ZMod (3 ^ (j + 1)), if proj x = proj w then ‖f x‖ else 0) = 3 * ‖f x‖ := by
    intro x
    have hc := congrArg Complex.re (sum_fiber_eq_marginal3C j (fun _ => (1 : ℂ)) x)
    unfold marginal3C at hc
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.re_sum] at hc
    have h1 : (∑ w : ZMod (3 ^ (j + 1)),
        (if proj w = proj x then (1 : ℂ) else 0).re) = 3 := by
      push_cast at hc; exact hc.symm
    have hrw : (∑ w : ZMod (3 ^ (j + 1)), if proj x = proj w then ‖f x‖ else 0) =
        ‖f x‖ * ∑ w : ZMod (3 ^ (j + 1)), (if proj w = proj x then (1 : ℂ) else 0).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hxw : proj w = proj x
      · simp [hxw]
      · have hwx : proj x ≠ proj w := fun h => hxw h.symm
        simp [hxw, hwx]
    rw [hrw, h1]; ring
  simp_rw [hfib3, ← Finset.mul_sum]; ring

theorem stdChar_mul_three_pow_proj {j j₀ j₁ : ℕ} (hadd : j₀ + j₁ = j + 1) (_hj₁ : 1 ≤ j₁)
    (ξ x : ZMod (3 ^ (j + 1))) :
    stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) * x) =
      stdChar (3 ^ j₁) (projMod3Pow (j + 1) j₁ (by omega) ξ * projMod3Pow (j + 1) j₁ (by omega) x) := by
  unfold stdChar; congr 1
  rw [← map_mul (projMod3Pow (j + 1) j₁ (by omega)) ξ x]
  have hval_mod : (projMod3Pow (j + 1) j₁ (by omega) (ξ * x)).val = (ξ * x).val % 3 ^ j₁ := by
    have h1 : projMod3Pow (j + 1) j₁ (by omega) (ξ * x) = (((ξ * x).val : ℕ) : ZMod (3 ^ j₁)) := by
      simpa [ZMod.natCast_zmod_val] using
        map_natCast (projMod3Pow (j + 1) j₁ (by omega)) (ξ * x).val
    rw [h1, ZMod.val_natCast]
  have h3pow : 3 ^ (j + 1) = 3 ^ j₁ * 3 ^ j₀ := by rw [← pow_add, add_comm j₁ j₀, hadd]
  have hmul_val : (ξ * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) * x).val =
      ((ξ * x).val % 3 ^ j₁) * 3 ^ j₀ := by
    have h1 : ξ * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) * x =
        (((ξ * x).val * 3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; ring
    have hmod : (ξ * x).val * 3 ^ j₀ % 3 ^ (j + 1) = (ξ * x).val % 3 ^ j₁ * 3 ^ j₀ := by
      let v : ℕ := (ξ * x).val
      change v * 3 ^ j₀ % 3 ^ (j + 1) = v % 3 ^ j₁ * 3 ^ j₀
      rw [h3pow, Nat.mul_mod_mul_right]
    rw [h1, ZMod.val_natCast, hmod]
  have h3c : ((3 ^ (j + 1) : ℕ) : ℂ) = ((3 ^ j₁ * 3 ^ j₀ : ℕ) : ℂ) := by rw [h3pow]
  rw [hmul_val, hval_mod, h3c]
  have h3j0_ne : ((3 ^ j₀ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  push_cast; field_simp [h3j0_ne]

theorem not_three_dvd_mul_halfMod3Pow {n L₀ : ℕ} (hn1 : 1 ≤ n) {ξ : ZMod (3 ^ n)}
    (hξ : ¬ 3 ∣ ξ.val) :
    ¬ 3 ∣ (ξ * (halfMod3Pow n) ^ L₀).val := by
  intro hdvd
  let φ : ZMod (3 ^ n) →+* ZMod 3 :=
    ZMod.castHom (dvd_pow_self 3 (by omega : n ≠ 0)) (ZMod 3)
  have hφ_prod : φ (ξ * (halfMod3Pow n) ^ L₀) = 0 := by
    have hcast : ξ * (halfMod3Pow n) ^ L₀ =
        (((ξ * (halfMod3Pow n) ^ L₀).val : ℕ) : ZMod (3 ^ n)) := (ZMod.natCast_zmod_val _).symm
    rw [hcast, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd
  have htwo_half : (2 : ZMod (3 ^ n)) * halfMod3Pow n = 1 := by
    have hodd : 3 ^ n % 2 = 1 := t22Four_three_pow_mod_two n
    have hnat : 2 * ((3 ^ n + 1) / 2) = 3 ^ n + 1 := by omega
    have hc := congrArg (Nat.cast : ℕ → ZMod (3 ^ n)) hnat
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self, zero_add,
      Nat.cast_one] at hc
    simpa [halfMod3Pow] using hc
  have hinv2 : (2 : ZMod 3) ^ L₀ * φ ((halfMod3Pow n) ^ L₀) = 1 := by
    rw [map_pow, ← mul_pow]
    have hm := congrArg φ htwo_half
    rw [map_mul, map_ofNat, map_one] at hm
    rw [hm, one_pow]
  have hφ_ξ : φ ξ = 0 := by
    calc φ ξ = φ ξ * ((2 : ZMod 3) ^ L₀ * φ ((halfMod3Pow n) ^ L₀)) := by rw [hinv2, mul_one]
      _ = (2 : ZMod 3) ^ L₀ * (φ ξ * φ ((halfMod3Pow n) ^ L₀)) := by ring
      _ = (2 : ZMod 3) ^ L₀ * φ (ξ * (halfMod3Pow n) ^ L₀) := by rw [map_mul, map_pow]
      _ = 0 := by rw [hφ_prod, mul_zero]
  have hφ_val : φ ξ = (ξ.val : ZMod 3) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
    exact map_natCast φ ξ.val
  rw [hφ_val] at hφ_ξ
  exact hξ ((ZMod.natCast_eq_zero_iff ξ.val 3).mp hφ_ξ)

theorem geomTupleExpect_mul_right (m : ℕ) (c : ℂ) (G : List ℕ → ℂ) :
    geomTupleExpect m (fun l => G l * c) = geomTupleExpect m G * c := by
  have h : (fun l => G l * c) = fun l => c * G l := by funext l; ring
  rw [h, geomTupleExpect_mul_left, mul_comm]

theorem geomTupleExpect_append_mul (m₁ m₂ : ℕ)
    (G₁ : List ℕ → ℂ) (G₂ : List ℕ → List ℕ → ℂ) :
    geomTupleExpect (m₁ + m₂) (fun l => G₁ (l.take m₁) * G₂ (l.take m₁) (l.drop m₁)) =
      geomTupleExpect m₁ (fun l₁ => G₁ l₁ * geomTupleExpect m₂ (fun l₂ => G₂ l₁ l₂)) := by
  induction m₁ generalizing G₁ G₂ with
  | zero =>
    simp only [zero_add, List.take_zero, List.drop_zero, geomTupleExpect]
    exact geomTupleExpect_mul_left m₂ (G₁ []) (fun l₂ => G₂ [] l₂)
  | succ m₁ ih =>
    rw [Nat.succ_add]
    simp only [geomTupleExpect, geomExpect]
    congr 1; funext k; congr 1
    exact ih (fun l₁ => G₁ ((k + 1) :: l₁)) (fun l₁ l₂ => G₂ ((k + 1) :: l₁) l₂)

theorem norm_geomTupleExpect_le (m : ℕ) (B : ℝ) (_hB : 0 ≤ B) (G : List ℕ → ℂ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ B) :
    ‖geomTupleExpect m G‖ ≤ B := by
  induction m generalizing G with
  | zero => exact hG [] rfl fun _ h => by simp at h
  | succ m ih =>
    simp only [geomTupleExpect, geomExpect]
    have hstep : ∀ k : ℕ, ‖geomTupleExpect m (fun l => G ((k + 1) :: l))‖ ≤ B := fun k =>
      ih _ fun l hl hm => hG ((k + 1) :: l) (by simp [hl])
        fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem]
    have hs_norm : Summable (fun k : ℕ => ‖(1 / 2 : ℂ) ^ (k + 1) *
        geomTupleExpect m (fun l => G ((k + 1) :: l))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2))
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_succ]
      calc (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * ‖geomTupleExpect m (fun l => G ((k + 1) :: l))‖
          ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * B := mul_le_mul_of_nonneg_left (hstep k) (by positivity)
        _ = (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    have hs_bd : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * B) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2) |>.congr fun k => by
        rw [pow_succ']; ring
    have htsum_half : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
      simpa [geomRealExpect, mul_one] using geomRealExpect_const_one
    calc ‖∑' k : ℕ, (1 / 2 : ℂ) ^ (k + 1) * geomTupleExpect m (fun l => G ((k + 1) :: l))‖
        ≤ ∑' k : ℕ, ‖(1 / 2 : ℂ) ^ (k + 1) * geomTupleExpect m (fun l => G ((k + 1) :: l))‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * B := by
          refine hs_norm.tsum_le_tsum (fun k => ?_) hs_bd
          rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
          exact mul_le_mul_of_nonneg_left (hstep k) (by positivity)
      _ = B := by rw [tsum_mul_right, htsum_half, one_mul]

theorem geomTupleExpect_add_of_bd (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (G₁ G₂ : List ℕ → ℂ)
    (h1 : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → ‖G₁ l‖ ≤ B)
    (h2 : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → ‖G₂ l‖ ≤ B) :
    geomTupleExpect m (fun l => G₁ l + G₂ l) =
      geomTupleExpect m G₁ + geomTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => rfl
  | succ m ih =>
    simp only [geomTupleExpect, geomExpect]
    have hstep : ∀ k : ℕ,
        geomTupleExpect m (fun l => G₁ ((k + 1) :: l) + G₂ ((k + 1) :: l)) =
          geomTupleExpect m (fun l => G₁ ((k + 1) :: l)) +
            geomTupleExpect m (fun l => G₂ ((k + 1) :: l)) := fun k =>
      ih _ _
        (fun l hl hm => h1 _ (by simp [hl])
          fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem])
        (fun l hl hm => h2 _ (by simp [hl])
          fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem])
    simp_rw [hstep, mul_add]
    have hgeom : Summable (fun k : ℕ => (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2)
    have hs1 : Summable (fun k : ℕ => (1 / 2 : ℂ) ^ (k + 1) *
        geomTupleExpect m (fun l => G₁ ((k + 1) :: l))) := by
      refine Summable.of_norm_bounded_eventually_nat hgeom (Filter.Eventually.of_forall fun k => ?_)
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_succ]
      have hbd1 := norm_geomTupleExpect_le m B hB _ fun l hl hm => h1 ((k + 1) :: l) (by simp [hl])
        fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem]
      calc (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * ‖geomTupleExpect m (fun l => G₁ ((k + 1) :: l))‖
          ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * B := mul_le_mul_of_nonneg_left hbd1 (by positivity)
        _ = (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    have hs2 : Summable (fun k : ℕ => (1 / 2 : ℂ) ^ (k + 1) *
        geomTupleExpect m (fun l => G₂ ((k + 1) :: l))) := by
      refine Summable.of_norm_bounded_eventually_nat hgeom (Filter.Eventually.of_forall fun k => ?_)
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_succ]
      have hbd2 := norm_geomTupleExpect_le m B hB _ fun l hl hm => h2 ((k + 1) :: l) (by simp [hl])
        fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem]
      calc (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * ‖geomTupleExpect m (fun l => G₂ ((k + 1) :: l))‖
          ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * B := mul_le_mul_of_nonneg_left hbd2 (by positivity)
        _ = (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    exact hs1.tsum_add hs2

theorem geomTupleExpect_finset_sum_of_bd {ι : Type*} (s : Finset ι) (m : ℕ)
    (B : ℝ) (hB : 0 ≤ B) (F : ι → List ℕ → ℂ)
    (hbd : ∀ i ∈ s, ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → ‖F i l‖ ≤ B) :
    geomTupleExpect m (fun l => ∑ i ∈ s, F i l) =
      ∑ i ∈ s, geomTupleExpect m (F i) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (fun _ : List ℕ => (0 : ℂ)) = fun _ => (0 : ℂ) * 1 by funext _; ring,
      geomTupleExpect_mul_left, zero_mul]
  | @insert a s ha ih =>
    have hsum_fn : (fun l => ∑ i ∈ insert a s, F i l) = fun l => F a l + ∑ i ∈ s, F i l :=
      funext fun _ => Finset.sum_insert ha
    rw [hsum_fn]
    have ha_bd := hbd a (Finset.mem_insert_self _ _)
    have hs_bd : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → ‖∑ i ∈ s, F i l‖ ≤ (s.card : ℝ) * B := by
      intro l hl hm
      calc ‖∑ i ∈ s, F i l‖ ≤ ∑ i ∈ s, ‖F i l‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum fun i hi => hbd i (Finset.mem_insert_of_mem hi) l hl hm
        _ = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    have hadd := geomTupleExpect_add_of_bd m (max B ((s.card : ℝ) * B)) (le_max_of_le_left hB)
      (F a) (fun l => ∑ i ∈ s, F i l)
      (fun l hl hm => (ha_bd l hl hm).trans (le_max_left _ _))
      (fun l hl hm => (hs_bd l hl hm).trans (le_max_right _ _))
    rw [hadd, Finset.sum_insert ha, ih (fun i hi => hbd i (Finset.mem_insert_of_mem hi))]

theorem zmodFTC_geomComplexPushforward (M m : ℕ) [NeZero M]
    (B : ℝ) (hB : 0 ≤ B) (Φ : List ℕ → ℂ)
    (hΦ : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖Φ l‖ ≤ B)
    (ψ : List ℕ → ZMod M) (ξ : ZMod M) :
    zmodFTC M (fun w => geomTupleExpect m (fun l => if ψ l = w then Φ l else 0)) ξ =
      geomTupleExpect m (fun l => Φ l * stdChar M (ξ * ψ l)) := by
  unfold zmodFTC
  have hpull : ∀ w : ZMod M,
      geomTupleExpect m (fun l => if ψ l = w then Φ l else 0) * stdChar M (ξ * w) =
        geomTupleExpect m (fun l => if ψ l = w then Φ l * stdChar M (ξ * w) else 0) := by
    intro w
    rw [← geomTupleExpect_mul_right]
    refine geomTupleExpect_congr_len m _ _ fun l _ => ?_
    split_ifs <;> ring
  simp_rw [hpull]
  rw [← geomTupleExpect_finset_sum_of_bd Finset.univ m B hB
    (fun w l => if ψ l = w then Φ l * stdChar M (ξ * w) else 0)
    (fun w _ l hl hm => by
      split_ifs
      · rw [norm_mul, norm_stdChar, mul_one]; exact hΦ l hl hm
      · rw [norm_zero]; exact hB)]
  refine geomTupleExpect_congr_len m _ _ fun l _ => ?_
  have heq : (∑ w : ZMod M, if ψ l = w then Φ l * stdChar M (ξ * w) else 0) =
      ∑ w : ZMod M, if w = ψ l then Φ l * stdChar M (ξ * ψ l) else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : ψ l = w
    · subst hw; simp
    · simp [hw, Ne.symm hw]
  rw [heq, Finset.sum_ite_eq' Finset.univ (ψ l)]
  simp

theorem geomTupleExpect_eq_finset_sum_of_sum_eq (m S B : ℕ) (hSB : S ≤ B)
    (P : List ℕ → Prop) [DecidablePred P] :
    geomTupleExpect m (fun l => if l.sum = S ∧ P l then (1 : ℂ) else 0) =
      (((boundedTuples B m).filter (fun l => l.sum = S ∧ P l)).card : ℂ) * (1 / 2 : ℂ) ^ S := by
  induction m generalizing S P with
  | zero =>
    cases S with
    | zero =>
      by_cases hP : P []
      · have hf : (boundedTuples B 0).filter (fun l => l.sum = 0 ∧ P l) = {[]} := by
          ext l; simp only [boundedTuples, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => by subst h; exact ⟨rfl, by simp, hP⟩⟩
        rw [hf]; simp [geomTupleExpect, hP]
      · have hf : (boundedTuples B 0).filter (fun l => l.sum = 0 ∧ P l) = ∅ := by
          ext l; simp only [boundedTuples, Finset.mem_filter, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨rfl, _, hp⟩; exact hP hp
        rw [hf]; simp [geomTupleExpect, hP]
    | succ S =>
      have hf : (boundedTuples B 0).filter (fun l => l.sum = S + 1 ∧ P l) = ∅ := by
        ext l; simp only [boundedTuples, Finset.mem_filter, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hsum, _⟩; simp at hsum
      rw [hf]; simp [geomTupleExpect]
  | succ m ih =>
    simp only [geomTupleExpect]
    have hcut : ∀ k : ℕ, S ≤ k →
        geomTupleExpect m
          (fun l => if ((k + 1) :: l).sum = S ∧ P ((k + 1) :: l) then (1 : ℂ) else 0) = 0 := by
      intro k hk
      calc geomTupleExpect m
            (fun l => if ((k + 1) :: l).sum = S ∧ P ((k + 1) :: l) then (1 : ℂ) else 0)
          = geomTupleExpect m (fun _ => (0 : ℂ)) := by
            refine geomTupleExpect_congr_len _ _ _ fun l _ => ?_
            simp [List.sum_cons, show ¬ k + 1 + l.sum = S by omega]
        _ = 0 := by
            rw [show (fun _ : List ℕ => (0 : ℂ)) = fun _ => (0 : ℂ) * 1 by funext _; ring,
              geomTupleExpect_mul_left, zero_mul]
    let gStep : ℕ → ℂ := fun a =>
      geomTupleExpect m (fun l => if (a :: l).sum = S ∧ P (a :: l) then (1 : ℂ) else 0)
    have hgStep_bd : ∀ a : ℕ, ‖gStep a‖ ≤ 1 := fun _ =>
      norm_geomTupleExpect_le m 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num
    have hsum_finite :
        geomExpect gStep =
          ∑ k ∈ Finset.range B, (1 / 2 : ℂ) ^ (k + 1) *
            geomTupleExpect m (fun l => if (k + 1) + l.sum = S ∧ P ((k + 1) :: l) then (1 : ℂ) else 0) := by
      unfold geomExpect
      have hsumm : Summable (fun k : ℕ => (1 / 2 : ℂ) ^ (k + 1) * gStep (k + 1)) := by
        refine Summable.of_norm_bounded_eventually_nat
          ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2))
          (Filter.Eventually.of_forall fun k => ?_)
        rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_succ']
        calc (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * ‖gStep (k + 1)‖
            ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left (hgStep_bd _) (by positivity)
          _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := mul_one _
      rw [← hsumm.sum_add_tsum_nat_add B]
      have htail0 : ∑' r : ℕ, (1 / 2 : ℂ) ^ (r + B + 1) * gStep (r + B + 1) = 0 := by
        have hzero : (fun r : ℕ => (1 / 2 : ℂ) ^ (r + B + 1) * gStep (r + B + 1)) = fun _ => 0 := by
          funext r
          change (1 / 2 : ℂ) ^ (r + B + 1) * geomTupleExpect m _ = 0
          rw [hcut (r + B) (by omega), mul_zero]
        rw [hzero, tsum_zero]
      rw [htail0, add_zero]; rfl
    change geomExpect gStep = _
    rw [hsum_finite]
    have hterm_eq : ∀ k ∈ Finset.range B,
        (1 / 2 : ℂ) ^ (k + 1) *
          geomTupleExpect m (fun l => if (k + 1) + l.sum = S ∧ P ((k + 1) :: l) then (1 : ℂ) else 0) =
        (((boundedTuples B m).filter (fun l => l.sum = S - (k + 1) ∧ (k + 1 ≤ S ∧ P ((k + 1) :: l)))).card : ℂ) *
          (1 / 2 : ℂ) ^ S := by
      intro k _
      by_cases hks : k + 1 ≤ S
      · have heq : (fun l : List ℕ => if (k + 1) + l.sum = S ∧ P ((k + 1) :: l) then (1 : ℂ) else 0) =
            fun l => if l.sum = S - (k + 1) ∧ (k + 1 ≤ S ∧ P ((k + 1) :: l)) then 1 else 0 := by
          funext l
          have hs_eq : (k + 1) + l.sum = S ↔ l.sum = S - (k + 1) := by omega
          simp only [hs_eq, hks, true_and]
        rw [heq, ih (S - (k + 1)) (by omega) (fun l => k + 1 ≤ S ∧ P ((k + 1) :: l)),
          mul_left_comm, ← pow_add, Nat.add_sub_cancel' hks]
      · have hzero_fn : (fun l : List ℕ => if (k + 1) + l.sum = S ∧ P ((k + 1) :: l) then (1 : ℂ) else 0) =
            fun _ => 0 := funext fun l => by simp [show ¬ (k + 1) + l.sum = S by omega]
        rw [hzero_fn, show (fun _ : List ℕ => (0 : ℂ)) = fun _ => (0 : ℂ) * 1 by funext _; ring,
          geomTupleExpect_mul_left, zero_mul, mul_zero]
        have hflt : (boundedTuples B m).filter
            (fun l => l.sum = S - (k + 1) ∧ (k + 1 ≤ S ∧ P ((k + 1) :: l))) = ∅ := by
          ext l; simp [hks]
        rw [hflt, Finset.card_empty, Nat.cast_zero, zero_mul]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul]
    congr 1
    have hcard_eq :
        ((boundedTuples B (m + 1)).filter (fun l => l.sum = S ∧ P l)) =
        (Finset.range B).biUnion fun k =>
          ((boundedTuples B m).filter (fun l => l.sum = S - (k + 1) ∧ (k + 1 ≤ S ∧ P ((k + 1) :: l)))).image
            (fun l => (k + 1) :: l) := by
      ext l
      simp only [Finset.mem_filter, mem_boundedTuples_iff, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hlen, hmem⟩, hsum, hP⟩
        cases l with
        | nil => simp at hlen
        | cons a l' =>
          have ha := hmem a (by simp)
          refine ⟨a - 1, by omega, l', ⟨⟨by simp at hlen; exact hlen,
            fun x hx => hmem x (by simp [hx])⟩, ?_, ?_⟩, ?_⟩
          · simp only [List.sum_cons] at hsum; omega
          · refine ⟨by simp only [List.sum_cons] at hsum; omega, ?_⟩
            rwa [show a - 1 + 1 = a by omega]
          · simp [show a - 1 + 1 = a by omega]
      · rintro ⟨k, hk, l', ⟨⟨hlen, hmem⟩, hsum, hks, hP⟩, rfl⟩
        refine ⟨⟨by simp [hlen], fun x hx => ?_⟩, ?_, hP⟩
        · rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hmem x hm]
        · simp only [List.sum_cons]; omega
    rw [hcard_eq, Finset.card_biUnion]
    · norm_cast
      exact Finset.sum_congr rfl fun _ _ =>
        (Finset.card_image_of_injective _ (fun _ _ h => List.cons_injective h)).symm
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun l h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hcons⟩
      injection hcons with hhd _; omega

end
end CollatzSynthesis.Tier3BClosure

/- APAF Bioinformatics | TwistedZModFourierCore.lean | Approved | 2026-12-07 -/
