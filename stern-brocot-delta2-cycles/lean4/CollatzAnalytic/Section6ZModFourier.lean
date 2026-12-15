/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzAnalytic.Section7TriangleGeometry
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# `CollatzAnalytic.Section6ZModFourier`
-/

namespace CollatzAnalytic

noncomputable section

/-- Marginal distribution of `p : ZMod (3 ^ N) → ℝ` pushed forward along `projMod3Pow N k`. -/
def marginal3 (N k : ℕ) (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ k)) : ℝ :=
  have := neZero_three_pow N
  ∑ x : ZMod (3 ^ N), if projMod3Pow N k hk x = y then p x else 0

theorem marginal3_nonneg {N k : ℕ} (hk : k ≤ N) {p : ZMod (3 ^ N) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (y : ZMod (3 ^ k)) : 0 ≤ marginal3 N k hk p y := by
  have := neZero_three_pow N
  unfold marginal3
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs <;> [exact hp x; exact le_rfl]

theorem marginal3_sum {N k : ℕ} (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ) :
    have := neZero_three_pow N
    have := neZero_three_pow k
    ∑ y : ZMod (3 ^ k), marginal3 N k hk p y = ∑ x : ZMod (3 ^ N), p x := by
  have := neZero_three_pow N
  have := neZero_three_pow k
  unfold marginal3
  have hcomm : (∑ y : ZMod (3 ^ k), ∑ x : ZMod (3 ^ N), if projMod3Pow N k hk x = y then p x else 0) =
      ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ k), if projMod3Pow N k hk x = y then p x else 0 :=
    Finset.sum_comm
  refine hcomm.trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (projMod3Pow N k hk x) (fun _ => p x)]
  simp

/-- Additive character sum over `ZMod M`: zero for nonzero frequencies `η ≠ 0`. -/
theorem sum_stdChar_mul (M : ℕ) [NeZero M] (hM : 1 ≤ M) (η : ZMod M) :
    ∑ w : ZMod M, stdChar M (η * w) = if η = 0 then (M : ℂ) else 0 := by
  by_cases h0 : η = 0
  · subst h0
    simp [Finset.sum_const, nsmul_eq_mul]
  · simp only [h0, ↓reduceIte]
    have hshift :
        stdChar M η * (∑ w : ZMod M, stdChar M (η * w)) = ∑ w : ZMod M, stdChar M (η * w) := by
      rw [Finset.mul_sum]
      calc ∑ w : ZMod M, stdChar M η * stdChar M (η * w)
          = ∑ w : ZMod M, stdChar M (η * (w + 1)) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← stdChar_add, mul_add, mul_one, add_comm]
        _ = ∑ w : ZMod M, stdChar M (η * w) := by
            exact Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun w => stdChar M (η * w))
    have hne1 : stdChar M η ≠ 1 := by
      intro heq
      unfold stdChar at heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk_int : (η.val : ℝ) = (k : ℝ) * (M : ℝ) := by
        have hmul := congrArg (fun z : ℂ => z * (M : ℂ)) hk
        have h1 : (2 * Real.pi * Complex.I * (η.val : ℂ) / (M : ℂ)) * (M : ℂ) =
            (2 * Real.pi * Complex.I) * (η.val : ℂ) := by
          rw [div_mul_cancel₀ _ hM_ne]
        have h2 : ((k : ℂ) * (2 * Real.pi * Complex.I)) * (M : ℂ) =
            (2 * Real.pi * Complex.I) * ((k : ℂ) * (M : ℂ)) := by ring
        rw [h1, h2] at hmul
        have hceq := mul_left_cancel₀ hpi_ne hmul
        have hre := congrArg Complex.re hceq
        have hL : ((η.val : ℕ) : ℂ).re = (η.val : ℝ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_re]
        have hR : ((k : ℂ) * (M : ℂ)).re = (k : ℝ) * (M : ℝ) := by
          rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        rw [hL, hR] at hre
        exact hre
      have hη_lt : η.val < M := ZMod.val_lt η
      have hη_pos : 0 < η.val := by
        by_contra hnot
        have hv0 : η.val = 0 := by omega
        apply h0
        simpa [hv0] using (ZMod.natCast_zmod_val η).symm
      have hlt : (k : ℝ) * (M : ℝ) < (M : ℝ) := by
        rw [← hk_int]; exact_mod_cast hη_lt
      have hgt : (0 : ℝ) < (k : ℝ) * (M : ℝ) := by
        rw [← hk_int]; exact_mod_cast hη_pos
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
          = stdChar M η * (∑ w : ZMod M, stdChar M (η * w)) - ∑ w : ZMod M, stdChar M (η * w) := by
            ring
        _ = 0 := sub_eq_zero.mpr hshift
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

/-- Discrete Fourier transform on `ZMod M`. -/
def zmodFT (M : ℕ) [NeZero M] (f : ZMod M → ℝ) (ξ : ZMod M) : ℂ :=
  ∑ w : ZMod M, (f w : ℂ) * stdChar M (ξ * w)

private theorem normSq_eq_mul_star (z : ℂ) : (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Finite Abelian Parseval identity on `ZMod M`:
    `∑ ξ : ZMod M, ‖zmodFT M f ξ‖ ^ 2 = M * ∑ w : ZMod M, (f w) ^ 2`. -/
theorem parseval_zmodFT (M : ℕ) [NeZero M] (hM : 1 ≤ M) (f : ZMod M → ℝ) :
    ∑ ξ : ZMod M, ‖zmodFT M f ξ‖ ^ 2 = (M : ℝ) * ∑ w : ZMod M, (f w) ^ 2 := by
  have hcomplex :
      (∑ ξ : ZMod M, zmodFT M f ξ * star (zmodFT M f ξ)) =
        ((M : ℂ) * ∑ w : ZMod M, ((f w : ℂ) * (f w : ℂ))) := by
    have hstar : ∀ ξ : ZMod M,
        star (zmodFT M f ξ) = ∑ v : ZMod M, (f v : ℂ) * stdChar M (-ξ * v) := by
      intro ξ
      unfold zmodFT
      rw [star_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
      have hinv : (starRingEnd ℂ) (stdChar M (ξ * v)) = stdChar M (-ξ * v) := by
        have hmul : stdChar M (ξ * v) * stdChar M (-ξ * v) = 1 := by
          rw [← stdChar_add]
          simp
        have hunit : stdChar M (ξ * v) * (starRingEnd ℂ) (stdChar M (ξ * v)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_stdChar]
          norm_num
        exact mul_left_cancel₀ (fun h0 => by
          have := congrArg norm h0
          simp [norm_stdChar] at this) (hunit.trans hmul.symm)
      rw [hinv, mul_comm]
    calc ∑ ξ : ZMod M, zmodFT M f ξ * star (zmodFT M f ξ)
        = ∑ ξ : ZMod M, ∑ w : ZMod M, ∑ v : ZMod M,
            ((f w : ℂ) * stdChar M (ξ * w)) * ((f v : ℂ) * stdChar M (-ξ * v)) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [hstar, zmodFT, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => Finset.mul_sum _ _ _
      _ = ∑ w : ZMod M, ∑ v : ZMod M, ∑ ξ : ZMod M,
            (f w : ℂ) * (f v : ℂ) * stdChar M ((w - v) * ξ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ξ _ => ?_
          have hex : stdChar M (ξ * w) * stdChar M (-ξ * v) = stdChar M ((w - v) * ξ) := by
            rw [← stdChar_add]
            congr 1; ring
          calc (f w : ℂ) * stdChar M (ξ * w) * ((f v : ℂ) * stdChar M (-ξ * v))
              = (f w : ℂ) * (f v : ℂ) * (stdChar M (ξ * w) * stdChar M (-ξ * v)) := by ring
            _ = (f w : ℂ) * (f v : ℂ) * stdChar M ((w - v) * ξ) := by rw [hex]
      _ = ∑ w : ZMod M, ∑ v : ZMod M, (f w : ℂ) * (f v : ℂ) *
            ∑ ξ : ZMod M, stdChar M ((w - v) * ξ) := by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
          exact (Finset.mul_sum _ _ _).symm
      _ = ∑ w : ZMod M, ∑ v : ZMod M,
            if w = v then (f w : ℂ) * (f v : ℂ) * (M : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
          rw [sum_stdChar_mul M hM (w - v)]
          by_cases hwv : w = v
          · simp [hwv]
          · have hsub : w - v ≠ 0 := sub_ne_zero.mpr hwv
            simp [hwv, hsub]
      _ = (M : ℂ) * ∑ w : ZMod M, (f w : ℂ) * (f w : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_ite_eq Finset.univ w (fun v => (f w : ℂ) * (f v : ℂ) * (M : ℂ))]
          simp [mul_comm]
  have hre := congrArg Complex.re hcomplex
  have hL : (∑ ξ : ZMod M, zmodFT M f ξ * star (zmodFT M f ξ)).re =
      ∑ ξ : ZMod M, ‖zmodFT M f ξ‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ξ _ => (normSq_eq_mul_star _).symm
  have hR : ((M : ℂ) * ∑ w : ZMod M, ((f w : ℂ) * (f w : ℂ))).re =
      (M : ℝ) * ∑ w : ZMod M, (f w) ^ 2 := by
    rw [show ∑ w : ZMod M, ((f w : ℂ) * (f w : ℂ)) =
        ((∑ w : ZMod M, (f w) ^ 2 : ℝ) : ℂ) by
      push_cast; refine Finset.sum_congr rfl fun w _ => by ring]
    norm_cast
  linarith

/-- Pushforward distribution of `m`-step Syracuse offsets `syracIterOffset (halfMod3Pow k) l`
    on `ZMod (3 ^ k)` under the i.i.d. `Geom(1/2)` valuation law. -/
def syracIterDist (m k : ℕ) (w : ZMod (3 ^ k)) : ℝ :=
  geomRealTupleExpect m (fun l => if syracIterOffset (halfMod3Pow k) l = w then 1 else 0)

theorem syracIterDist_nonneg (m k : ℕ) (w : ZMod (3 ^ k)) :
    0 ≤ syracIterDist m k w :=
  geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num

theorem syracIterDist_le_one (m k : ℕ) (w : ZMod (3 ^ k)) :
    syracIterDist m k w ≤ 1 :=
  geomRealTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num

theorem syracIterDist_sum_eq_one (m k : ℕ) :
    letI := neZero_three_pow k
    ∑ w : ZMod (3 ^ k), syracIterDist m k w = 1 := by
  have : NeZero (3 ^ k) := neZero_three_pow k
  unfold syracIterDist
  rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 1 (by norm_num)
    (fun w l => if syracIterOffset (halfMod3Pow k) l = w then (1 : ℝ) else 0)
    (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
  have h1 : (fun l => ∑ w : ZMod (3 ^ k),
      if syracIterOffset (halfMod3Pow k) l = w then (1 : ℝ) else 0) = fun _ => (1 : ℝ) := by
    funext l
    rw [Finset.sum_ite_eq Finset.univ (syracIterOffset (halfMod3Pow k) l)]
    simp
  rw [h1, geomRealTupleExpect_const_one]

theorem syracIterDist_eq_of_le {m k : ℕ} (hkm : k ≤ m) (w : ZMod (3 ^ k)) :
    syracIterDist m k w = syracIterDist k k w := by
  unfold syracIterDist
  have hm : m = k + (m - k) := by omega
  rw [hm]
  have htake : geomRealTupleExpect (k + (m - k))
      (fun l => if syracIterOffset (halfMod3Pow k) l = w then (1 : ℝ) else 0) =
      geomRealTupleExpect (k + (m - k))
        (fun l => if syracIterOffset (halfMod3Pow k) (l.take k) = w then (1 : ℝ) else 0) := by
    refine geomRealTupleExpect_congr_len _ _ _ fun l hlen _ => ?_
    have hl_take : (l.take k).length = k := List.length_take_of_le (by omega)
    conv_lhs => rw [← List.take_append_drop k l]
    rw [syracIterOffset_append, hl_take]
    have h3 : ((3 : ZMod (3 ^ k)) ^ k) = 0 := by
      have hk : ((3 ^ k : ℕ) : ZMod (3 ^ k)) = 0 := ZMod.natCast_self (3 ^ k)
      rw [Nat.cast_pow] at hk
      exact hk
    simp [h3]
  rw [htake, geomRealTupleExpect_append_split k (m - k)
    (fun l₁ _ => if syracIterOffset (halfMod3Pow k) l₁ = w then (1 : ℝ) else 0)]
  congr 1; funext l₁
  rw [show (fun _ : List ℕ => if syracIterOffset (halfMod3Pow k) l₁ = w then (1 : ℝ) else 0) =
      fun _ => (if syracIterOffset (halfMod3Pow k) l₁ = w then (1 : ℝ) else 0) * 1 by
    funext _; ring,
    geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]

theorem marginal3_syracIterDist {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (w : ZMod (3 ^ k₁)) :
    marginal3 k₂ k₁ hk (syracIterDist m k₂) w = syracIterDist m k₁ w := by
  have : NeZero (3 ^ k₂) := neZero_three_pow k₂
  unfold marginal3 syracIterDist
  have hpull :
      (∑ x : ZMod (3 ^ k₂),
        if projMod3Pow k₂ k₁ hk x = w then
          geomRealTupleExpect m (fun l => if syracIterOffset (halfMod3Pow k₂) l = x then 1 else 0)
        else 0) =
        ∑ x : ZMod (3 ^ k₂), geomRealTupleExpect m (fun l =>
          if projMod3Pow k₂ k₁ hk x = w then
            (if syracIterOffset (halfMod3Pow k₂) l = x then (1 : ℝ) else 0)
          else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hpx : projMod3Pow k₂ k₁ hk x = w
    · simp [hpx]
    · simp only [hpx, ↓reduceIte]
      rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
        geomRealTupleExpect_mul_left, zero_mul]
  rw [hpull, ← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 1 (by norm_num)
    (fun x l => if projMod3Pow k₂ k₁ hk x = w then
      (if syracIterOffset (halfMod3Pow k₂) l = x then (1 : ℝ) else 0) else 0)
    (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
  congr 1; funext l
  have heq : (∑ x : ZMod (3 ^ k₂),
      if projMod3Pow k₂ k₁ hk x = w then
        (if syracIterOffset (halfMod3Pow k₂) l = x then (1 : ℝ) else 0)
      else 0) =
      ∑ x : ZMod (3 ^ k₂),
        if x = syracIterOffset (halfMod3Pow k₂) l then
          (if projMod3Pow k₂ k₁ hk (syracIterOffset (halfMod3Pow k₂) l) = w then (1 : ℝ) else 0)
        else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = syracIterOffset (halfMod3Pow k₂) l
    · subst hx; simp
    · have hx' : syracIterOffset (halfMod3Pow k₂) l ≠ x := fun h => hx h.symm
      simp [hx, hx']
  rw [heq, Finset.sum_ite_eq' Finset.univ (syracIterOffset (halfMod3Pow k₂) l)]
  have hproj : projMod3Pow k₂ k₁ hk (syracIterOffset (halfMod3Pow k₂) l) =
      syracIterOffset (halfMod3Pow k₁) l := by
    rw [map_syracIterOffset]
    congr 1
    exact projMod3Pow_halfMod3Pow k₂ k₁ hk
  simp [hproj]

/-- Fine-scale single-step difference `f(w) - (1/3) · marginal(f)(proj w)` on `ZMod (3 ^ (j + 1))`. -/
def liftDiff (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℝ) (w : ZMod (3 ^ (j + 1))) : ℝ :=
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j
  f w - (1 / 3 : ℝ) * marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w)

theorem projMod3Pow_add_kernel (j r : ℕ) (w : ZMod (3 ^ (j + 1))) :
    have := neZero_three_pow (j + 1)
    have := neZero_three_pow j
    projMod3Pow (j + 1) j (Nat.le_succ j) (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
      projMod3Pow (j + 1) j (Nat.le_succ j) w := by
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j
  rw [map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

private theorem stdChar_add_kernel_sum_zero (j : ℕ) {ξ : ZMod (3 ^ (j + 1))} (hndvd : ¬ 3 ∣ ξ.val) :
    have := neZero_three_pow (j + 1)
    ∑ r ∈ Finset.range 3, stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) = 0 := by
  have := neZero_three_pow (j + 1)
  let ω : ℂ := stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))))
  have hpow : ∀ r : ℕ,
      stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) = ω ^ r := by
    intro r
    induction r with
    | zero => simp [ω]
    | succ r ih =>
      have hnat : 3 ^ j * (r + 1) = 3 ^ j * r + 3 ^ j := by ring
      have hmul : ξ * ((3 ^ j * (r + 1) : ℕ) : ZMod (3 ^ (j + 1))) =
          ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))) +
            ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) := by
        rw [hnat, Nat.cast_add, mul_add]
      rw [hmul, stdChar_add (3 ^ (j + 1)), ih]
      exact (pow_succ ω r).symm
  have hsum_ω :
      ∑ r ∈ Finset.range 3, stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
        1 + ω + ω ^ 2 := by
    simp only [hpow, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one]
  have hω3 : ω ^ 3 = 1 := by
    rw [← hpow 3]
    have h3j : 3 ^ j * 3 = 3 ^ (j + 1) := by ring
    rw [h3j, ZMod.natCast_self, mul_zero, stdChar_zero]
  have hω_ne : ω ≠ 1 := by
    intro h1
    dsimp [ω] at h1
    unfold stdChar at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hM_ne : ((3 ^ (j + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hk_eq : ((ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val : ℝ) =
        (k : ℝ) * ((3 ^ (j + 1) : ℕ) : ℝ) := by
      have hmul := congrArg (fun z : ℂ => z * ((3 ^ (j + 1) : ℕ) : ℂ)) hk
      have hL : (2 * Real.pi * Complex.I *
          (((ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val : ℕ) : ℂ) /
            ((3 ^ (j + 1) : ℕ) : ℂ)) * ((3 ^ (j + 1) : ℕ) : ℂ) =
          (2 * Real.pi * Complex.I) *
            (((ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val : ℕ) : ℂ) := by
        rw [div_mul_cancel₀ _ hM_ne]
      have hR : ((k : ℂ) * (2 * Real.pi * Complex.I)) * ((3 ^ (j + 1) : ℕ) : ℂ) =
          (2 * Real.pi * Complex.I) * ((k : ℂ) * ((3 ^ (j + 1) : ℕ) : ℂ)) := by ring
      rw [hL, hR] at hmul
      have hceq := mul_left_cancel₀ hpi_ne hmul
      have hre := congrArg Complex.re hceq
      have hc1 : (((ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val : ℕ) : ℂ).re =
          ((ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_re]
      have hc2 : ((k : ℂ) * ((3 ^ (j + 1) : ℕ) : ℂ)).re =
          (k : ℝ) * ((3 ^ (j + 1) : ℕ) : ℝ) := by
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [hc1, hc2] at hre
      exact hre
    have hval_lt : (ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val < 3 ^ (j + 1) := ZMod.val_lt _
    have hk0 : k = 0 := by
      have hM_pos : (0 : ℝ) < ((3 ^ (j + 1) : ℕ) : ℝ) := by positivity
      have hlt : (k : ℝ) * ((3 ^ (j + 1) : ℕ) : ℝ) < ((3 ^ (j + 1) : ℕ) : ℝ) := by
        rw [← hk_eq]; exact_mod_cast hval_lt
      have hge0 : (0 : ℝ) ≤ (k : ℝ) * ((3 ^ (j + 1) : ℕ) : ℝ) := by
        rw [← hk_eq]; positivity
      have hk_lt1 : k < 1 := by
        by_contra hc
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith
      have hk_ge0 : 0 ≤ k := by
        by_contra hc
        have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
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
    have hdvd : 3 ^ (j + 1) ∣ ξ.val * 3 ^ j := Nat.dvd_of_mod_eq_zero hmod0
    have hpow3 : 3 ^ (j + 1) = 3 ^ j * 3 := by ring
    have hdvd' : 3 ^ j * 3 ∣ 3 ^ j * ξ.val := by simpa [hpow3, mul_comm] using hdvd
    have h3dvd : 3 ∣ ξ.val := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) j) hdvd'
    exact hndvd h3dvd
  have hprod : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    calc (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hω3
  rw [hsum_ω]
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hω_ne)

theorem sum_fiber_eq_marginal3 (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℝ) (w : ZMod (3 ^ (j + 1))) :
    have := neZero_three_pow (j + 1)
    have := neZero_three_pow j
    ∑ r ∈ Finset.range 3, f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
      marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) := by
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j
  unfold marginal3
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
        have h2 : (((x - w).val : ℕ) : ZMod (3 ^ j)) = 0 := h1.symm.trans hdiff_proj
        simpa using h2
      have hdvd_nat : 3 ^ j ∣ (x - w).val := Int.ofNat_dvd.mp hdvd
      obtain ⟨r, hr_eq⟩ := hdvd_nat
      have hr_lt : r < 3 := by
        have hlt : 3 ^ j * r < 3 ^ (j + 1) := by rw [← hr_eq]; exact ZMod.val_lt _
        rw [pow_succ] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨r, hr_lt, ?_⟩
      have hcast : ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))) = x - w := by
        rw [← hr_eq, ZMod.natCast_zmod_val]
      rw [hcast]
      ring
    · rintro ⟨r, _, rfl⟩
      exact projMod3Pow_add_kernel j r w
  have hinj : Set.InjOn (fun r => w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) (Finset.range 3) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hlt1 : r₁ < 3 := Finset.mem_range.mp hr₁
    have hlt2 : r₂ < 3 := Finset.mem_range.mp hr₂
    have hsub : ((3 ^ j * r₁ : ℕ) : ZMod (3 ^ (j + 1))) =
        ((3 ^ j * r₂ : ℕ) : ZMod (3 ^ (j + 1))) := add_left_cancel heq
    have hval := congrArg ZMod.val hsub
    have hm1 : 3 ^ j * r₁ < 3 ^ (j + 1) := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left hlt1 (pow_pos (by decide) j)
    have hm2 : 3 ^ j * r₂ < 3 ^ (j + 1) := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left hlt2 (pow_pos (by decide) j)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at hval
    exact Nat.mul_left_cancel (pow_pos (by decide) j) hval
  rw [← Finset.sum_filter, hfib, Finset.sum_image hinj]

/-- Fourier transform of `liftDiff j f` vanishes at `3 ∣ ξ.val` and preserves all primitive modes. -/
theorem zmodFT_liftDiff (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℝ) (ξ : ZMod (3 ^ (j + 1))) :
    have := neZero_three_pow (j + 1)
    zmodFT (3 ^ (j + 1)) (liftDiff j f) ξ =
      if 3 ∣ ξ.val then 0 else zmodFT (3 ^ (j + 1)) f ξ := by
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j
  unfold zmodFT liftDiff
  have hsplit :
      ∑ w : ZMod (3 ^ (j + 1)),
        ((f w - (1 / 3 : ℝ) * marginal3 (j + 1) j (Nat.le_succ j) f
          (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℝ) : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w) =
      (∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w)) -
        (1 / 3 : ℂ) * ∑ w : ZMod (3 ^ (j + 1)),
          (marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
            stdChar (3 ^ (j + 1)) (ξ * w) := by
    have hsum1 :
        ∑ w : ZMod (3 ^ (j + 1)),
          ((f w - (1 / 3 : ℝ) * marginal3 (j + 1) j (Nat.le_succ j) f
            (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℝ) : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w) =
        ∑ w : ZMod (3 ^ (j + 1)), ((f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w) -
          (1 / 3 : ℂ) * ((marginal3 (j + 1) j (Nat.le_succ j) f
            (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w))) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      push_cast; ring
    have hmul_sum :
        (1 / 3 : ℂ) * ∑ w : ZMod (3 ^ (j + 1)),
            (marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
              stdChar (3 ^ (j + 1)) (ξ * w) =
          ∑ w : ZMod (3 ^ (j + 1)),
            (1 / 3 : ℂ) * ((marginal3 (j + 1) j (Nat.le_succ j) f
              (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w)) :=
      Finset.mul_sum _ _ _
    rw [hsum1, Finset.sum_sub_distrib, hmul_sum]
  refine hsplit.trans ?_
  by_cases hdvd : 3 ∣ ξ.val
  · simp only [hdvd, ↓reduceIte]
    have hξ0 : ∀ r : ℕ, ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))) = 0 := by
      intro r
      obtain ⟨q, hq⟩ := hdvd
      have h3N : 3 ^ (j + 1) = 3 * 3 ^ j := by ring
      have hnat : ξ.val * (3 ^ j * r) = 3 ^ (j + 1) * (q * r) := by rw [hq, h3N]; ring
      rw [← ZMod.natCast_zmod_val ξ, ← Nat.cast_mul, hnat, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hshift_f :
        (∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w)) =
          (1 / 3 : ℂ) * ∑ w : ZMod (3 ^ (j + 1)),
            (marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
              stdChar (3 ^ (j + 1)) (ξ * w) := by
      have havg :
          ∑ r ∈ Finset.range 3,
            ∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w) =
          ∑ w : ZMod (3 ^ (j + 1)),
            (marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
              stdChar (3 ^ (j + 1)) (ξ * w) := by
        have hcomp : ∀ r : ℕ,
            ∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w) =
            ∑ w : ZMod (3 ^ (j + 1)),
              (f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) : ℂ) *
                stdChar (3 ^ (j + 1)) (ξ * w) := by
          intro r
          rw [← Equiv.sum_comp (Equiv.addRight ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))
            (fun w => (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w))]
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp only [Equiv.coe_addRight]
          have hex : ξ * (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) = ξ * w := by
            rw [mul_add, hξ0 r, add_zero]
          rw [hex]
        calc ∑ r ∈ Finset.range 3,
              ∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w)
            = ∑ r ∈ Finset.range 3,
                ∑ w : ZMod (3 ^ (j + 1)),
                  (f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) : ℂ) *
                    stdChar (3 ^ (j + 1)) (ξ * w) :=
              Finset.sum_congr rfl fun r _ => hcomp r
          _ = ∑ w : ZMod (3 ^ (j + 1)),
                (∑ r ∈ Finset.range 3,
                  (f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) : ℂ)) *
                  stdChar (3 ^ (j + 1)) (ξ * w) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ w : ZMod (3 ^ (j + 1)),
                (marginal3 (j + 1) j (Nat.le_succ j) f
                  (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
                  stdChar (3 ^ (j + 1)) (ξ * w) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [← Complex.ofReal_sum, sum_fiber_eq_marginal3 j f w]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at havg
      calc ∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w)
          = (1 / 3 : ℂ) * (((3 : ℕ) : ℂ) *
              ∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w)) := by
            norm_num; ring
        _ = (1 / 3 : ℂ) * ∑ w : ZMod (3 ^ (j + 1)),
              (marginal3 (j + 1) j (Nat.le_succ j) f
                (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
                stdChar (3 ^ (j + 1)) (ξ * w) := by rw [havg]
    exact sub_eq_zero.mpr hshift_f
  · simp only [hdvd, ↓reduceIte]
    have hm_zero :
        ∑ w : ZMod (3 ^ (j + 1)),
          (marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
            stdChar (3 ^ (j + 1)) (ξ * w) = 0 := by
      let S_mrg : ℂ := ∑ w : ZMod (3 ^ (j + 1)),
        (marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
          stdChar (3 ^ (j + 1)) (ξ * w)
      have h3m : (3 : ℂ) * S_mrg = 0 := by
        have hconst : (3 : ℂ) * S_mrg =
            ∑ r ∈ Finset.range 3, ∑ w : ZMod (3 ^ (j + 1)),
              (marginal3 (j + 1) j (Nat.le_succ j) f
                (projMod3Pow (j + 1) j (Nat.le_succ j) (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) : ℂ) *
                stdChar (3 ^ (j + 1)) (ξ * (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) := by
          have h3s : (3 : ℂ) * S_mrg = ∑ _r ∈ Finset.range 3, S_mrg := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
          rw [h3s]
          refine Finset.sum_congr rfl fun r _ => ?_
          exact (Equiv.sum_comp (Equiv.addRight ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))
            (fun w => (marginal3 (j + 1) j (Nat.le_succ j) f
              (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
              stdChar (3 ^ (j + 1)) (ξ * w))).symm
        rw [hconst]
        have hfac :
            ∑ r ∈ Finset.range 3, ∑ w : ZMod (3 ^ (j + 1)),
              (marginal3 (j + 1) j (Nat.le_succ j) f
                (projMod3Pow (j + 1) j (Nat.le_succ j) (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) : ℂ) *
                stdChar (3 ^ (j + 1)) (ξ * (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) =
            S_mrg *
              ∑ r ∈ Finset.range 3,
                stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) := by
          dsimp [S_mrg]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [projMod3Pow_add_kernel, mul_add, stdChar_add (3 ^ (j + 1))]
          ring
        rw [hfac, stdChar_add_kernel_sum_zero j hdvd, mul_zero]
      exact (mul_eq_zero.mp h3m).resolve_left (by norm_num)
    rw [hm_zero, mul_zero, sub_zero]

end
end CollatzAnalytic

/- APAF Bioinformatics | Section6ZModFourier.lean | Approved | 2026-12-07 -/
