/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import PostTaoBridge.TwistedPrefixGoodInjectivity

/-!
# Campaign 16 Phase 2A (Part 2): Complex `ZMod` Parseval, `liftDiffC`, & `AllLevelTwistedFourierDecay`

Establishes complex-valued `ZMod M` Fourier orthogonality (`zmodFTC`, `parseval_zmodFTC`),
primitive-frequency projection (`zmodFTC_liftDiffC`), complex `Geom(1/2)^m` pushforward
factorisation (`zmodFTC_geomComplexPushforward`), and `AllLevelTwistedFourierDecay`.
-/

namespace PostTaoBridge.TwistedPrefixGoodInjectivity

open scoped BigOperators Classical

noncomputable section

private lemma twFour_neZero_three_pow (k : ℕ) : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩

/-! ## 1. Complex `ZMod M` Characters, `zmodFTC`, `liftDiffC`, & Parseval -/

/-- Standard additive character `x ↦ exp(2π i x / M)` on `ZMod M`. -/
def stdChar (M : ℕ) (x : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ))

@[simp] theorem stdChar_zero (M : ℕ) : stdChar M 0 = 1 := by simp [stdChar]

theorem norm_stdChar (M : ℕ) (x : ZMod M) : ‖stdChar M x‖ = 1 := by
  have hrew : (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ)) =
      ((2 * Real.pi * (x.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  unfold stdChar; rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I _

theorem stdChar_add (M : ℕ) [NeZero M] (x y : ZMod M) :
    stdChar M (x + y) = stdChar M x * stdChar M y := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hmod : (x + y).val = (x.val + y.val) % M := ZMod.val_add x y
  have hdm : ((x.val + y.val : ℕ) : ℂ) =
      (M : ℂ) * (((x.val + y.val) / M : ℕ) : ℂ) + (((x + y).val : ℕ) : ℂ) := by
    rw [hmod]
    exact_mod_cast (Nat.div_add_mod (x.val + y.val) M).symm
  unfold stdChar
  rw [← Complex.exp_add]
  have harg :
      2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ) +
        2 * Real.pi * Complex.I * (y.val : ℂ) / (M : ℂ) =
      2 * Real.pi * Complex.I * ((x + y).val : ℂ) / (M : ℂ) +
        (((x.val + y.val) / M : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hsum_cast : (x.val : ℂ) + (y.val : ℂ) = ((x.val + y.val : ℕ) : ℂ) := by push_cast; rfl
    have hlhs :
        2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ) +
          2 * Real.pi * Complex.I * (y.val : ℂ) / (M : ℂ) =
        2 * Real.pi * Complex.I * ((x.val + y.val : ℕ) : ℂ) / (M : ℂ) := by
      rw [← hsum_cast]; field_simp [hM0]
    rw [hlhs, hdm]; field_simp [hM0]; ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

theorem sum_stdChar_mul (M : ℕ) [NeZero M] (hM : 1 ≤ M) (η : ZMod M) :
    ∑ w : ZMod M, stdChar M (η * w) = if η = 0 then (M : ℂ) else 0 := by
  by_cases h0 : η = 0
  · subst h0; simp [Finset.sum_const, nsmul_eq_mul]
  · simp only [h0, ↓reduceIte]
    have hshift :
        stdChar M η * (∑ w : ZMod M, stdChar M (η * w)) = ∑ w : ZMod M, stdChar M (η * w) := by
      rw [Finset.mul_sum]
      calc ∑ w : ZMod M, stdChar M η * stdChar M (η * w)
          = ∑ w : ZMod M, stdChar M (η * (w + 1)) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← stdChar_add, mul_add, mul_one, add_comm]
        _ = ∑ w : ZMod M, stdChar M (η * w) :=
            Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun w => stdChar M (η * w))
    have hne1 : stdChar M η ≠ 1 := by
      intro heq
      unfold stdChar at heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk_int : (η.val : ℝ) = (k : ℝ) * (M : ℝ) := by
        have hmul := congrArg (fun z : ℂ => z * (M : ℂ)) hk
        rw [div_mul_cancel₀ _ hM_ne,
          show ((k : ℂ) * (2 * Real.pi * Complex.I)) * (M : ℂ) =
            (2 * Real.pi * Complex.I) * ((k : ℂ) * (M : ℂ)) by ring] at hmul
        have hre := congrArg Complex.re (mul_left_cancel₀ hpi_ne hmul)
        rw [← Complex.ofReal_natCast, Complex.ofReal_re, ← Complex.ofReal_intCast,
          ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
        exact hre
      have hη_lt : η.val < M := ZMod.val_lt η
      have hη_pos : 0 < η.val := by
        by_contra hnot
        have hv0 : η.val = 0 := by omega
        exact h0 (by simpa [hv0] using (ZMod.natCast_zmod_val η).symm)
      have hlt : (k : ℝ) * (M : ℝ) < (M : ℝ) := by rw [← hk_int]; exact_mod_cast hη_lt
      have hgt : (0 : ℝ) < (k : ℝ) * (M : ℝ) := by rw [← hk_int]; exact_mod_cast hη_pos
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hk1 : k < 1 := by
        by_contra hk_ge
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith
      have hk0 : 0 < k := by
        by_contra hk_le
        have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
        nlinarith
      omega
    have hfac : (stdChar M η - 1) * (∑ w : ZMod M, stdChar M (η * w)) = 0 := by
      calc (stdChar M η - 1) * (∑ w : ZMod M, stdChar M (η * w))
          = stdChar M η * (∑ w : ZMod M, stdChar M (η * w)) - ∑ w : ZMod M, stdChar M (η * w) := by ring
        _ = 0 := sub_eq_zero.mpr hshift
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

/-- Complex-valued discrete Fourier transform on `ZMod M`. -/
def zmodFTC (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (ξ : ZMod M) : ℂ :=
  ∑ w : ZMod M, f w * stdChar M (ξ * w)

private lemma twFour_normSq_eq_mul_star (z : ℂ) : (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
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
          exact Finset.sum_congr rfl fun w _ => Finset.mul_sum _ _ _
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
    exact Finset.sum_congr rfl fun _ _ => (twFour_normSq_eq_mul_star _).symm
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
  have := twFour_neZero_three_pow N
  ∑ x : ZMod (3 ^ N), if projMod3Pow N k hk x = y then f x else 0

/-- Complex single-step lift difference `f(w) - (1/3) · marginal3C(f)(proj w)` on `ZMod (3^(j+1))`. -/
def liftDiffC (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℂ) (w : ZMod (3 ^ (j + 1))) : ℂ :=
  have := twFour_neZero_three_pow (j + 1)
  have := twFour_neZero_three_pow j
  f w - (1 / 3 : ℂ) * marginal3C (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w)

theorem projMod3Pow_add_kernel (j r : ℕ) (w : ZMod (3 ^ (j + 1))) :
    projMod3Pow (j + 1) j (Nat.le_succ j) (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
      projMod3Pow (j + 1) j (Nat.le_succ j) w := by
  have := twFour_neZero_three_pow (j + 1)
  have := twFour_neZero_three_pow j
  rw [map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem sum_fiber_eq_marginal3C (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℂ) (w : ZMod (3 ^ (j + 1))) :
    ∑ r ∈ Finset.range 3, f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
      marginal3C (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) := by
  have := twFour_neZero_three_pow (j + 1)
  have := twFour_neZero_three_pow j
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
      exact projMod3Pow_add_kernel j r w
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

private lemma twFour_stdChar_add_kernel_sum_zero (j : ℕ) {ξ : ZMod (3 ^ (j + 1))}
    (hndvd : ¬ 3 ∣ ξ.val) :
    ∑ r ∈ Finset.range 3, stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) = 0 := by
  have := twFour_neZero_three_pow (j + 1)
  let ω : ℂ := stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))))
  have hpow : ∀ r : ℕ,
      stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) = ω ^ r := by
    intro r
    induction r with
    | zero => simp [ω]
    | succ r ih =>
      have hmul : ξ * ((3 ^ j * (r + 1) : ℕ) : ZMod (3 ^ (j + 1))) =
          ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))) + ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) := by
        rw [show 3 ^ j * (r + 1) = 3 ^ j * r + 3 ^ j by ring, Nat.cast_add, mul_add]
      rw [hmul, stdChar_add (3 ^ (j + 1)), ih]
      exact (pow_succ ω r).symm
  have hsum_ω :
      ∑ r ∈ Finset.range 3, stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
        1 + ω + ω ^ 2 := by
    simp only [hpow, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one]
  have hω3 : ω ^ 3 = 1 := by
    rw [← hpow 3, show 3 ^ j * 3 = 3 ^ (j + 1) by ring, ZMod.natCast_self, mul_zero, stdChar_zero]
  have hω_ne : ω ≠ 1 := by
    intro h1
    dsimp [ω] at h1; unfold stdChar at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hM_ne : ((3 ^ (j + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hk_eq : ((ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val : ℝ) =
        (k : ℝ) * ((3 ^ (j + 1) : ℕ) : ℝ) := by
      have hmul := congrArg (fun z : ℂ => z * ((3 ^ (j + 1) : ℕ) : ℂ)) hk
      rw [div_mul_cancel₀ _ hM_ne,
        show ((k : ℂ) * (2 * Real.pi * Complex.I)) * ((3 ^ (j + 1) : ℕ) : ℂ) =
          (2 * Real.pi * Complex.I) * ((k : ℂ) * ((3 ^ (j + 1) : ℕ) : ℂ)) by ring] at hmul
      have hre := congrArg Complex.re (mul_left_cancel₀ hpi_ne hmul)
      rw [← Complex.ofReal_natCast, Complex.ofReal_re, ← Complex.ofReal_intCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
      exact hre
    have hval_lt : (ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val < 3 ^ (j + 1) := ZMod.val_lt _
    have hk0 : k = 0 := by
      have hM_pos : (0 : ℝ) < ((3 ^ (j + 1) : ℕ) : ℝ) := by positivity
      have hlt : (k : ℝ) * ((3 ^ (j + 1) : ℕ) : ℝ) < ((3 ^ (j + 1) : ℕ) : ℝ) := by
        rw [← hk_eq]; exact_mod_cast hval_lt
      have hge0 : (0 : ℝ) ≤ (k : ℝ) * ((3 ^ (j + 1) : ℕ) : ℝ) := by rw [← hk_eq]; positivity
      have hk_lt1 : k < 1 := by
        by_contra hc; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith
      have hk_ge0 : 0 ≤ k := by
        by_contra hc; have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        nlinarith
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hk_eq
    have hv0 : (ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val = 0 := by exact_mod_cast hk_eq
    have hmod0 : (ξ.val * 3 ^ j) % 3 ^ (j + 1) = 0 := by
      have hcast : ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) =
          ((ξ.val * 3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast] at hv0
      exact hv0
    have hdvd : 3 ^ j * 3 ∣ 3 ^ j * ξ.val := by
      simpa [show 3 ^ (j + 1) = 3 ^ j * 3 by ring, mul_comm] using Nat.dvd_of_mod_eq_zero hmod0
    exact hndvd (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) j) hdvd)
  have hprod : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    calc (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hω3
  rw [hsum_ω]
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hω_ne)

/-- Fourier transform of `liftDiffC j f` kills `3 ∣ ξ.val` and preserves primitive frequencies. -/
theorem zmodFTC_liftDiffC (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℂ) (ξ : ZMod (3 ^ (j + 1))) :
    have := twFour_neZero_three_pow (j + 1)
    zmodFTC (3 ^ (j + 1)) (liftDiffC j f) ξ =
      if 3 ∣ ξ.val then 0 else zmodFTC (3 ^ (j + 1)) f ξ := by
  have := twFour_neZero_three_pow (j + 1)
  have := twFour_neZero_three_pow j
  unfold zmodFTC liftDiffC
  have hsplit :
      ∑ w : ZMod (3 ^ (j + 1)),
        (f w - (1 / 3 : ℂ) * marginal3C (j + 1) j (Nat.le_succ j) f
          (projMod3Pow (j + 1) j (Nat.le_succ j) w)) * stdChar (3 ^ (j + 1)) (ξ * w) =
      (∑ w : ZMod (3 ^ (j + 1)), f w * stdChar (3 ^ (j + 1)) (ξ * w)) -
        (1 / 3 : ℂ) * ∑ w : ZMod (3 ^ (j + 1)),
          marginal3C (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) *
            stdChar (3 ^ (j + 1)) (ξ * w) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  refine hsplit.trans ?_
  by_cases hdvd : 3 ∣ ξ.val
  · simp only [hdvd, ↓reduceIte]
    have hξ0 : ∀ r : ℕ, ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))) = 0 := by
      intro r
      obtain ⟨q, hq⟩ := hdvd
      have hnat : ξ.val * (3 ^ j * r) = 3 ^ (j + 1) * (q * r) := by
        rw [hq, show 3 ^ (j + 1) = 3 * 3 ^ j by ring]; ring
      rw [← ZMod.natCast_zmod_val ξ, ← Nat.cast_mul, hnat, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have havg :
        ∑ r ∈ Finset.range 3,
          ∑ w : ZMod (3 ^ (j + 1)), f w * stdChar (3 ^ (j + 1)) (ξ * w) =
        ∑ w : ZMod (3 ^ (j + 1)),
          marginal3C (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) *
            stdChar (3 ^ (j + 1)) (ξ * w) := by
      have hcomp : ∀ r : ℕ,
          ∑ w : ZMod (3 ^ (j + 1)), f w * stdChar (3 ^ (j + 1)) (ξ * w) =
          ∑ w : ZMod (3 ^ (j + 1)),
            f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) * stdChar (3 ^ (j + 1)) (ξ * w) := by
        intro r
        rw [← Equiv.sum_comp (Equiv.addRight ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))
          (fun w => f w * stdChar (3 ^ (j + 1)) (ξ * w))]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp only [Equiv.coe_addRight]
        rw [mul_add, hξ0 r, add_zero]
      calc ∑ r ∈ Finset.range 3, ∑ w : ZMod (3 ^ (j + 1)), f w * stdChar (3 ^ (j + 1)) (ξ * w)
          = ∑ r ∈ Finset.range 3, ∑ w : ZMod (3 ^ (j + 1)),
              f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) * stdChar (3 ^ (j + 1)) (ξ * w) :=
            Finset.sum_congr rfl fun r _ => hcomp r
        _ = ∑ w : ZMod (3 ^ (j + 1)),
              (∑ r ∈ Finset.range 3, f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) *
                stdChar (3 ^ (j + 1)) (ξ * w) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ w : ZMod (3 ^ (j + 1)),
              marginal3C (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) *
                stdChar (3 ^ (j + 1)) (ξ * w) := by
            refine Finset.sum_congr rfl fun w _ => by rw [sum_fiber_eq_marginal3C]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at havg
    have hshift_f :
        (∑ w : ZMod (3 ^ (j + 1)), f w * stdChar (3 ^ (j + 1)) (ξ * w)) =
          (1 / 3 : ℂ) * ∑ w : ZMod (3 ^ (j + 1)),
            marginal3C (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) *
              stdChar (3 ^ (j + 1)) (ξ * w) := by
      rw [← havg]; norm_num; ring
    exact sub_eq_zero.mpr hshift_f
  · simp only [hdvd, ↓reduceIte]
    let S_mrg : ℂ := ∑ w : ZMod (3 ^ (j + 1)),
      marginal3C (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) *
        stdChar (3 ^ (j + 1)) (ξ * w)
    have h3m : (3 : ℂ) * S_mrg = 0 := by
      have hconst : (3 : ℂ) * S_mrg =
          ∑ r ∈ Finset.range 3, ∑ w : ZMod (3 ^ (j + 1)),
            marginal3C (j + 1) j (Nat.le_succ j) f
              (projMod3Pow (j + 1) j (Nat.le_succ j) (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) *
              stdChar (3 ^ (j + 1)) (ξ * (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) := by
        have h3s : (3 : ℂ) * S_mrg = ∑ _r ∈ Finset.range 3, S_mrg := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
        rw [h3s]
        refine Finset.sum_congr rfl fun r _ => ?_
        exact (Equiv.sum_comp (Equiv.addRight ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))
          (fun w => marginal3C (j + 1) j (Nat.le_succ j) f
            (projMod3Pow (j + 1) j (Nat.le_succ j) w) * stdChar (3 ^ (j + 1)) (ξ * w))).symm
      have hfac :
          ∑ r ∈ Finset.range 3, ∑ w : ZMod (3 ^ (j + 1)),
            marginal3C (j + 1) j (Nat.le_succ j) f
              (projMod3Pow (j + 1) j (Nat.le_succ j) (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) *
              stdChar (3 ^ (j + 1)) (ξ * (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) =
          S_mrg * ∑ r ∈ Finset.range 3,
            stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) := by
        dsimp [S_mrg]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [projMod3Pow_add_kernel, mul_add, stdChar_add (3 ^ (j + 1))]; ring
      rw [hconst, hfac, twFour_stdChar_add_kernel_sum_zero j hdvd, mul_zero]
    have hm_zero : S_mrg = 0 := (mul_eq_zero.mp h3m).resolve_left (by norm_num)
    change _ - (1 / 3 : ℂ) * S_mrg = _
    rw [hm_zero, mul_zero, sub_zero]

theorem stdChar_mul_three_pow_proj {j j₀ j₁ : ℕ} (hadd : j₀ + j₁ = j + 1) (_hj₁ : 1 ≤ j₁)
    (ξ x : ZMod (3 ^ (j + 1))) :
    stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) * x) =
      stdChar (3 ^ j₁) (projMod3Pow (j + 1) j₁ (by omega) ξ * projMod3Pow (j + 1) j₁ (by omega) x) := by
  have := twFour_neZero_three_pow (j + 1)
  have := twFour_neZero_three_pow j₁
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

/-! ## 2. Complex `Geom(1/2)^m` Expectations, `AllLevelTwistedFourierDecay`, & Pushforward -/

/-- Single-step complex `Geom(1/2)` expectation `∑_{a ≥ 1} 2^(-a) * g(a)`. -/
def geomExpect (g : ℕ → ℂ) : ℂ :=
  ∑' k : ℕ, ((1 / 2 : ℂ) ^ (k + 1)) * g (k + 1)

/-- Iterated complex `Geom(1/2)^m` expectation over `m`-tuples `List ℕ`. -/
def geomTupleExpect : ℕ → (List ℕ → ℂ) → ℂ
  | 0, G => G []
  | m + 1, G => geomExpect (fun a => geomTupleExpect m (fun l => G (a :: l)))

/-- Top-level `m`-step Syracuse characteristic function at scale `3^N` twisted by `exp(i * θ * l.sum)`. -/
def syracTwistedCharAt (θ : ℝ) (N m : ℕ) (ξ : ZMod (3 ^ N)) : ℂ :=
  geomTupleExpect m (fun l =>
    Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
      stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) l))

/-- Uniform superpolynomial Fourier decay predicate across all levels `1 ≤ N ≤ m`, primitive
    frequencies `¬ 3 ∣ ξ.val`, and real halving-sum twists `θ : ℝ` (proved unconditionally in
    `Tao2022` as `tao_twisted_proposition_1_17`). -/
def AllLevelTwistedFourierDecay : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N m : ℕ, 1 ≤ N → N ≤ m →
    ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
      ‖syracTwistedCharAt θ N m ξ‖ ≤ C * (N : ℝ) ^ (-(A : ℝ))

theorem geomExpect_const_one : geomExpect (fun _ => 1) = 1 := by
  unfold geomExpect
  have h : (fun k : ℕ => ((1 / 2 : ℂ) ^ (k + 1)) * (1 : ℂ)) =
      fun k => (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ k := by funext k; rw [pow_succ']; ring
  rw [h, tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num)]
  norm_num

theorem geomTupleExpect_const_one (m : ℕ) : geomTupleExpect m (fun _ => 1) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [geomTupleExpect, ih, geomExpect_const_one]

theorem geomExpect_mul_left (c : ℂ) (g : ℕ → ℂ) :
    geomExpect (fun a => c * g a) = c * geomExpect g := by
  unfold geomExpect
  have h : (fun k : ℕ => ((1 / 2 : ℂ) ^ (k + 1)) * (c * g (k + 1))) =
      fun k => c * (((1 / 2 : ℂ) ^ (k + 1)) * g (k + 1)) := by funext k; ring
  rw [h, tsum_mul_left]

theorem geomTupleExpect_mul_left (m : ℕ) (c : ℂ) (G : List ℕ → ℂ) :
    geomTupleExpect m (fun l => c * G l) = c * geomTupleExpect m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih => simp only [geomTupleExpect]; simp_rw [ih]; exact geomExpect_mul_left c _

theorem geomTupleExpect_mul_right (m : ℕ) (c : ℂ) (G : List ℕ → ℂ) :
    geomTupleExpect m (fun l => G l * c) = geomTupleExpect m G * c := by
  have h : (fun l => G l * c) = fun l => c * G l := by funext l; ring
  rw [h, geomTupleExpect_mul_left, mul_comm]

theorem geomTupleExpect_congr_len (m : ℕ) (G₁ G₂ : List ℕ → ℂ)
    (h : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → G₁ l = G₂ l) :
    geomTupleExpect m G₁ = geomTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h [] rfl fun _ hm => by simp at hm
  | succ m ih =>
    simp only [geomTupleExpect, geomExpect]
    congr 1; funext k; congr 1
    exact ih _ _ fun l hl hm => h ((k + 1) :: l) (by simp [hl])
      fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem]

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
      have hfn : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
        funext fun k => pow_succ' _ k
      rw [hfn, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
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

/-- Complex `zmodFTC` of a `Geom(1/2)^m` pushforward equals the complex `geomTupleExpect`. -/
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
    refine geomTupleExpect_congr_len m _ _ fun l _ _ => ?_
    split_ifs <;> ring
  simp_rw [hpull]
  rw [← geomTupleExpect_finset_sum_of_bd Finset.univ m B hB
    (fun w l => if ψ l = w then Φ l * stdChar M (ξ * w) else 0)
    (fun w _ l hl hm => by
      split_ifs
      · rw [norm_mul, norm_stdChar, mul_one]; exact hΦ l hl hm
      · rw [norm_zero]; exact hB)]
  refine geomTupleExpect_congr_len m _ _ fun l _ _ => ?_
  have heq : (∑ w : ZMod M, if ψ l = w then Φ l * stdChar M (ξ * w) else 0) =
      ∑ w : ZMod M, if w = ψ l then Φ l * stdChar M (ξ * ψ l) else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : ψ l = w
    · subst hw; simp
    · simp [hw, Ne.symm hw]
  rw [heq, Finset.sum_ite_eq' Finset.univ (ψ l)]
  simp

/-- Finite-sum collapse of `geomTupleExpect` on fixed-sum slice `l.sum = S` (`S ≤ B`). -/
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
            refine geomTupleExpect_congr_len _ _ _ fun l _ _ => ?_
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
end PostTaoBridge.TwistedPrefixGoodInjectivity

/- APAF Bioinformatics | TwistedComplexZModFourier.lean | Approved | 2026-12-07 -/
