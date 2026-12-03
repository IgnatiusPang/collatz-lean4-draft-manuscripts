import CollatzAnalytic.TwoLogIntegral

/-!
# Phase 40C: analytic bounds for the two-logarithm integrals

* `kernel_bound`: `3000 (u-8)² |u-9|³ (12-u)⁶ ≤ u⁶` on `[8, 12]` (true maximum of the ratio is
  about `1/3842`), by subdividing the interval.
* `twoJ1 ν < 0 < twoJ2 ν` for odd `ν`; both shrink by `3000⁻²` when `ν` increases by `2`.
* `|twoJ1 ν| ≤ 3000⁻ν / 8`, `|twoJ2 ν| ≤ 3000⁻ν · 3 / 8`.
* `1 ≤ twoQ ν ≤ 237081600 ^ ν`, and `twoQ` is nondecreasing.
-/

namespace CollatzAnalytic

open Polynomial

/-! ## The kernel inequality -/

theorem kernel_piece_lo (l h u : ℝ) (hl : 8 ≤ l) (hlu : l ≤ u) (huh : u ≤ h) (hh : h ≤ 9)
    (hk : 3000 * ((h - 8) ^ 2 * (9 - l) ^ 3 * (12 - l) ^ 6) ≤ l ^ 6) :
    3000 * ((u - 8) ^ 2 * |u - 9| ^ 3 * (12 - u) ^ 6) ≤ u ^ 6 := by
  have e : |u - 9| = 9 - u := by rw [abs_of_nonpos (by linarith)]; ring
  rw [e]
  have h1 : (u - 8) ^ 2 ≤ (h - 8) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : (9 - u) ^ 3 ≤ (9 - l) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h3 : (12 - u) ^ 6 ≤ (12 - l) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
  have h4 : l ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by linarith) hlu 6
  have h5 : (u - 8) ^ 2 * (9 - u) ^ 3 * (12 - u) ^ 6
      ≤ (h - 8) ^ 2 * (9 - l) ^ 3 * (12 - l) ^ 6 :=
    mul_le_mul (mul_le_mul h1 h2 (pow_nonneg (by linarith) 3) (pow_nonneg (by linarith) 2)) h3
      (pow_nonneg (by linarith) 6)
      (mul_nonneg (pow_nonneg (by linarith) 2) (pow_nonneg (by linarith) 3))
  linarith

theorem kernel_piece_hi (l h u : ℝ) (hl : 9 ≤ l) (hlu : l ≤ u) (huh : u ≤ h) (hh : h ≤ 12)
    (hk : 3000 * ((h - 8) ^ 2 * (h - 9) ^ 3 * (12 - l) ^ 6) ≤ l ^ 6) :
    3000 * ((u - 8) ^ 2 * |u - 9| ^ 3 * (12 - u) ^ 6) ≤ u ^ 6 := by
  have e : |u - 9| = u - 9 := abs_of_nonneg (by linarith)
  rw [e]
  have h1 : (u - 8) ^ 2 ≤ (h - 8) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : (u - 9) ^ 3 ≤ (h - 9) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h3 : (12 - u) ^ 6 ≤ (12 - l) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
  have h4 : l ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by linarith) hlu 6
  have h5 : (u - 8) ^ 2 * (u - 9) ^ 3 * (12 - u) ^ 6
      ≤ (h - 8) ^ 2 * (h - 9) ^ 3 * (12 - l) ^ 6 :=
    mul_le_mul (mul_le_mul h1 h2 (pow_nonneg (by linarith) 3) (pow_nonneg (by linarith) 2)) h3
      (pow_nonneg (by linarith) 6)
      (mul_nonneg (pow_nonneg (by linarith) 2) (pow_nonneg (by linarith) 3))
  linarith

/-- **Kernel inequality** on `[8, 12]`. -/
theorem kernel_bound (u : ℝ) (h8 : 8 ≤ u) (h12 : u ≤ 12) :
    3000 * ((u - 8) ^ 2 * |u - 9| ^ 3 * (12 - u) ^ 6) ≤ u ^ 6 := by
  by_cases hc1 : u ≤ (407 / 50)
  · exact kernel_piece_lo 8 (407 / 50) u (by norm_num) h8 hc1 (by norm_num) (by norm_num)
  by_cases hc2 : u ≤ (821 / 100)
  · exact kernel_piece_lo (407 / 50) (821 / 100) u (by norm_num) (le_of_lt (not_le.mp hc1)) hc2 (by norm_num) (by norm_num)
  by_cases hc3 : u ≤ (413 / 50)
  · exact kernel_piece_lo (821 / 100) (413 / 50) u (by norm_num) (le_of_lt (not_le.mp hc2)) hc3 (by norm_num) (by norm_num)
  by_cases hc4 : u ≤ (83 / 10)
  · exact kernel_piece_lo (413 / 50) (83 / 10) u (by norm_num) (le_of_lt (not_le.mp hc3)) hc4 (by norm_num) (by norm_num)
  by_cases hc5 : u ≤ (167 / 20)
  · exact kernel_piece_lo (83 / 10) (167 / 20) u (by norm_num) (le_of_lt (not_le.mp hc4)) hc5 (by norm_num) (by norm_num)
  by_cases hc6 : u ≤ (841 / 100)
  · exact kernel_piece_lo (167 / 20) (841 / 100) u (by norm_num) (le_of_lt (not_le.mp hc5)) hc6 (by norm_num) (by norm_num)
  by_cases hc7 : u ≤ (851 / 100)
  · exact kernel_piece_lo (841 / 100) (851 / 100) u (by norm_num) (le_of_lt (not_le.mp hc6)) hc7 (by norm_num) (by norm_num)
  by_cases hc8 : u ≤ (877 / 100)
  · exact kernel_piece_lo (851 / 100) (877 / 100) u (by norm_num) (le_of_lt (not_le.mp hc7)) hc8 (by norm_num) (by norm_num)
  by_cases hc9 : u ≤ 9
  · exact kernel_piece_lo (877 / 100) 9 u (by norm_num) (le_of_lt (not_le.mp hc8)) hc9 (by norm_num) (by norm_num)
  by_cases hc10 : u ≤ (237 / 25)
  · exact kernel_piece_hi 9 (237 / 25) u (by norm_num) (le_of_lt (not_le.mp hc9)) hc10 (by norm_num) (by norm_num)
  by_cases hc11 : u ≤ (969 / 100)
  · exact kernel_piece_hi (237 / 25) (969 / 100) u (by norm_num) (le_of_lt (not_le.mp hc10)) hc11 (by norm_num) (by norm_num)
  by_cases hc12 : u ≤ (981 / 100)
  · exact kernel_piece_hi (969 / 100) (981 / 100) u (by norm_num) (le_of_lt (not_le.mp hc11)) hc12 (by norm_num) (by norm_num)
  by_cases hc13 : u ≤ (99 / 10)
  · exact kernel_piece_hi (981 / 100) (99 / 10) u (by norm_num) (le_of_lt (not_le.mp hc12)) hc13 (by norm_num) (by norm_num)
  by_cases hc14 : u ≤ (997 / 100)
  · exact kernel_piece_hi (99 / 10) (997 / 100) u (by norm_num) (le_of_lt (not_le.mp hc13)) hc14 (by norm_num) (by norm_num)
  by_cases hc15 : u ≤ (1003 / 100)
  · exact kernel_piece_hi (997 / 100) (1003 / 100) u (by norm_num) (le_of_lt (not_le.mp hc14)) hc15 (by norm_num) (by norm_num)
  by_cases hc16 : u ≤ (1009 / 100)
  · exact kernel_piece_hi (1003 / 100) (1009 / 100) u (by norm_num) (le_of_lt (not_le.mp hc15)) hc16 (by norm_num) (by norm_num)
  by_cases hc17 : u ≤ (203 / 20)
  · exact kernel_piece_hi (1009 / 100) (203 / 20) u (by norm_num) (le_of_lt (not_le.mp hc16)) hc17 (by norm_num) (by norm_num)
  by_cases hc18 : u ≤ (511 / 50)
  · exact kernel_piece_hi (203 / 20) (511 / 50) u (by norm_num) (le_of_lt (not_le.mp hc17)) hc18 (by norm_num) (by norm_num)
  by_cases hc19 : u ≤ (103 / 10)
  · exact kernel_piece_hi (511 / 50) (103 / 10) u (by norm_num) (le_of_lt (not_le.mp hc18)) hc19 (by norm_num) (by norm_num)
  by_cases hc20 : u ≤ (1041 / 100)
  · exact kernel_piece_hi (103 / 10) (1041 / 100) u (by norm_num) (le_of_lt (not_le.mp hc19)) hc20 (by norm_num) (by norm_num)
  by_cases hc21 : u ≤ (1057 / 100)
  · exact kernel_piece_hi (1041 / 100) (1057 / 100) u (by norm_num) (le_of_lt (not_le.mp hc20)) hc21 (by norm_num) (by norm_num)
  by_cases hc22 : u ≤ (1087 / 100)
  · exact kernel_piece_hi (1057 / 100) (1087 / 100) u (by norm_num) (le_of_lt (not_le.mp hc21)) hc22 (by norm_num) (by norm_num)
  by_cases hc23 : u ≤ (292 / 25)
  · exact kernel_piece_hi (1087 / 100) (292 / 25) u (by norm_num) (le_of_lt (not_le.mp hc22)) hc23 (by norm_num) (by norm_num)
  exact kernel_piece_hi (292 / 25) 12 u (by norm_num) (le_of_lt (not_le.mp hc23)) h12 (by norm_num) (by norm_num)

/-- The kernel: `twoG ν t = twoK t ^ ν / t`. -/
noncomputable def twoK (t : ℝ) : ℝ := (t + 8) ^ 2 * (t + 9) ^ 3 * (t + 12) ^ 6 / t ^ 6

theorem twoK_abs_le (t : ℝ) (h1 : -12 ≤ t) (h2 : t ≤ -8) : |twoK t| ≤ 1 / 3000 := by
  have hk := kernel_bound (-t) (by linarith) (by linarith)
  have ht6 : 0 < t ^ 6 := Even.pow_pos ⟨3, rfl⟩ (ne_of_lt (by linarith))
  unfold twoK
  rw [abs_div, abs_of_pos ht6, div_le_iff₀ ht6, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have e1 : |t + 8| ^ 2 = (-t - 8) ^ 2 := by rw [sq_abs]; ring
  have e2 : |t + 9| = |-t - 9| := by rw [← abs_neg]; congr 1; ring
  have e3 : |t + 12| ^ 6 = (12 - -t) ^ 6 := by rw [abs_of_nonneg (by linarith)]; ring
  have e4 : (-t) ^ 6 = t ^ 6 := by ring
  rw [e1, e2, e3]
  rw [e4] at hk
  linarith

theorem twoK_sq_le (t : ℝ) (h1 : -12 ≤ t) (h2 : t ≤ -8) : twoK t ^ 2 ≤ (1 / 3000 : ℝ) ^ 2 := by
  have h := abs_le.mp (twoK_abs_le t h1 h2)
  exact sq_le_sq' h.1 h.2

theorem twoG_eq (ν : ℕ) (t : ℝ) : twoG ν t = twoK t ^ ν / t := by
  unfold twoG twoK
  rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, div_div, ← pow_succ]

theorem twoG_add_two (ν : ℕ) (t : ℝ) : twoG (ν + 2) t = twoG ν t * twoK t ^ 2 := by
  rw [twoG_eq, twoG_eq, pow_add]; ring

theorem twoK_nonneg (t : ℝ) (h1 : -9 ≤ t) (_h2 : t ≤ -8) : 0 ≤ twoK t := by
  unfold twoK
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 3))
    (pow_nonneg (by linarith) 6)) (Even.pow_nonneg ⟨3, rfl⟩ _)

theorem twoK_pos (t : ℝ) (h1 : -9 < t) (h2 : t < -8) : 0 < twoK t := by
  unfold twoK
  exact div_pos (mul_pos (mul_pos (Even.pow_pos ⟨1, rfl⟩ (ne_of_lt (by linarith)))
    (pow_pos (by linarith) 3)) (pow_pos (by linarith) 6))
    (Even.pow_pos ⟨3, rfl⟩ (ne_of_lt (by linarith)))

theorem twoK_nonpos (t : ℝ) (h1 : -12 ≤ t) (h2 : t ≤ -9) : twoK t ≤ 0 := by
  unfold twoK
  apply div_nonpos_of_nonpos_of_nonneg _ (Even.pow_nonneg ⟨3, rfl⟩ _)
  apply mul_nonpos_of_nonpos_of_nonneg _ (pow_nonneg (by linarith) 6)
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (Odd.pow_nonpos ⟨1, rfl⟩ (by linarith))

theorem twoK_neg (t : ℝ) (h1 : -12 < t) (h2 : t < -9) : twoK t < 0 := by
  unfold twoK
  apply div_neg_of_neg_of_pos _ (Even.pow_pos ⟨3, rfl⟩ (ne_of_lt (by linarith)))
  apply mul_neg_of_neg_of_pos _ (pow_pos (by linarith) 6)
  exact mul_neg_of_pos_of_neg (Even.pow_pos ⟨1, rfl⟩ (ne_of_lt (by linarith)))
    (Odd.pow_neg ⟨1, rfl⟩ (by linarith))

/-! ## The two integrals -/

noncomputable def twoJ1 (ν : ℕ) : ℝ := ∫ t in (-9 : ℝ)..(-8), twoG ν t
noncomputable def twoJ2 (ν : ℕ) : ℝ := ∫ t in (-12 : ℝ)..(-9), twoG ν t

theorem twoG_integrable (ν : ℕ) (a b : ℝ) (ha : a < 0) (hb : b < 0) :
    IntervalIntegrable (fun t => twoG ν t) MeasureTheory.volume a b := by
  have hnum : Continuous fun t : ℝ => (t + 8) ^ (2 * ν) * (t + 9) ^ (3 * ν) * (t + 12) ^ (6 * ν) := by
    fun_prop
  have hden : Continuous fun t : ℝ => t ^ (6 * ν + 1) := by fun_prop
  have hc : ContinuousOn (fun t => twoG ν t) (Set.uIcc a b) := by
    unfold twoG
    refine hnum.continuousOn.div hden.continuousOn ?_
    intro t ht
    exact pow_ne_zero _ (fun h => zero_notMem_uIcc_neg ha hb (h ▸ ht))
  exact hc.intervalIntegrable

theorem twoG_nonpos_one (ν : ℕ) (t : ℝ) (h1 : -9 ≤ t) (h2 : t ≤ -8) : twoG ν t ≤ 0 := by
  rw [twoG_eq]
  exact div_nonpos_of_nonneg_of_nonpos (pow_nonneg (twoK_nonneg t h1 h2) ν) (by linarith)

theorem twoG_nonneg_two (ν : ℕ) (hν : Odd ν) (t : ℝ) (h1 : -12 ≤ t) (h2 : t ≤ -9) :
    0 ≤ twoG ν t := by
  rw [twoG_eq]
  exact div_nonneg_of_nonpos (hν.pow_nonpos (twoK_nonpos t h1 h2)) (by linarith)

theorem twoJ1_neg (ν : ℕ) : twoJ1 ν < 0 := by
  have h : 0 < ∫ t in (-9 : ℝ)..(-8), -twoG ν t := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (twoG_integrable ν _ _ (by norm_num) (by norm_num)).neg _ (by norm_num)
    intro t ht
    show 0 < -twoG ν t
    rw [twoG_eq, neg_pos]
    exact div_neg_of_pos_of_neg (pow_pos (twoK_pos t ht.1 ht.2) ν) (by linarith [ht.2])
  rw [intervalIntegral.integral_neg] at h
  unfold twoJ1
  linarith

theorem twoJ2_pos (ν : ℕ) (hν : Odd ν) : 0 < twoJ2 ν := by
  unfold twoJ2
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (twoG_integrable ν _ _ (by norm_num) (by norm_num)) _ (by norm_num)
  intro t ht
  rw [twoG_eq]
  exact div_pos_of_neg_of_neg (hν.pow_neg (twoK_neg t ht.1 ht.2)) (by linarith [ht.2])

theorem twoJ1_add_two (ν : ℕ) : -twoJ1 (ν + 2) ≤ (1 / 3000 : ℝ) ^ 2 * -twoJ1 ν := by
  have e1 : -twoJ1 (ν + 2) = ∫ t in (-9 : ℝ)..(-8), -twoG (ν + 2) t := by
    rw [intervalIntegral.integral_neg]; rfl
  have e2 : (1 / 3000 : ℝ) ^ 2 * -twoJ1 ν
      = ∫ t in (-9 : ℝ)..(-8), (1 / 3000 : ℝ) ^ 2 * -twoG ν t := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]; rfl
  rw [e1, e2]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (twoG_integrable (ν + 2) _ _ (by norm_num) (by norm_num)).neg
    ((twoG_integrable ν _ _ (by norm_num) (by norm_num)).neg.const_mul _)
  intro t ht
  show -twoG (ν + 2) t ≤ (1 / 3000 : ℝ) ^ 2 * -twoG ν t
  rw [twoG_add_two]
  have hn : 0 ≤ -twoG ν t := by linarith [twoG_nonpos_one ν t ht.1 ht.2]
  have hk := twoK_sq_le t (by linarith [ht.1]) ht.2
  nlinarith [mul_le_mul_of_nonneg_left hk hn]

theorem twoJ2_add_two (ν : ℕ) (hν : Odd ν) : twoJ2 (ν + 2) ≤ (1 / 3000 : ℝ) ^ 2 * twoJ2 ν := by
  have e2 : (1 / 3000 : ℝ) ^ 2 * twoJ2 ν
      = ∫ t in (-12 : ℝ)..(-9), (1 / 3000 : ℝ) ^ 2 * twoG ν t := by
    rw [intervalIntegral.integral_const_mul]; rfl
  rw [e2]
  unfold twoJ2
  apply intervalIntegral.integral_mono_on (by norm_num)
    (twoG_integrable (ν + 2) _ _ (by norm_num) (by norm_num))
    ((twoG_integrable ν _ _ (by norm_num) (by norm_num)).const_mul _)
  intro t ht
  rw [twoG_add_two]
  have hn := twoG_nonneg_two ν hν t ht.1 ht.2
  have hk := twoK_sq_le t ht.1 (by linarith [ht.2])
  nlinarith [mul_le_mul_of_nonneg_left hk hn]

theorem twoG_abs_le (ν : ℕ) (t : ℝ) (h1 : -12 ≤ t) (h2 : t ≤ -8) :
    |twoG ν t| ≤ (1 / 3000 : ℝ) ^ ν / 8 := by
  rw [twoG_eq, abs_div, abs_pow, abs_of_neg (by linarith : t < 0)]
  exact div_le_div₀ (by positivity)
    (pow_le_pow_left₀ (abs_nonneg _) (twoK_abs_le t h1 h2) ν) (by norm_num) (by linarith)

theorem twoJ1_abs_le (ν : ℕ) : |twoJ1 ν| ≤ (1 / 3000 : ℝ) ^ ν / 8 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-9 : ℝ)) (b := -8)
    (f := fun t => twoG ν t) (C := (1 / 3000 : ℝ) ^ ν / 8) (by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num)] at ht
      rw [Real.norm_eq_abs]
      exact twoG_abs_le ν t (by linarith [ht.1]) ht.2)
  rw [Real.norm_eq_abs] at h
  unfold twoJ1
  have e : |(-8 : ℝ) - -9| = 1 := by norm_num
  rw [e, mul_one] at h
  exact h

theorem twoJ2_abs_le (ν : ℕ) : |twoJ2 ν| ≤ (1 / 3000 : ℝ) ^ ν / 8 * 3 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-12 : ℝ)) (b := -9)
    (f := fun t => twoG ν t) (C := (1 / 3000 : ℝ) ^ ν / 8) (by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num)] at ht
      rw [Real.norm_eq_abs]
      exact twoG_abs_le ν t (by linarith [ht.1]) (by linarith [ht.2]))
  rw [Real.norm_eq_abs] at h
  unfold twoJ2
  have e : |(-9 : ℝ) - -12| = 3 := by norm_num
  rw [e] at h
  exact h

/-! ## The central coefficient -/

theorem coeff_mul_pow_le_eval (p : ℕ[X]) (r m : ℕ) : p.coeff m * r ^ m ≤ p.eval r := by
  rw [eval_eq_sum_range]
  by_cases hm : m ≤ p.natDegree
  · exact Finset.single_le_sum (f := fun i => p.coeff i * r ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem coeff_mul_ge (p q : ℕ[X]) (i j : ℕ) : p.coeff i * q.coeff j ≤ (p * q).coeff (i + j) := by
  rw [coeff_mul]
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ => p.coeff x.1 * q.coeff x.2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_antidiagonal.mpr (rfl : (i, j).1 + (i, j).2 = i + j))

theorem twoQ_le (ν : ℕ) : twoQ ν ≤ 237081600 ^ ν := by
  have h := coeff_mul_pow_le_eval (twoPoly ν) 12 (6 * ν)
  have e : (twoPoly ν).eval 12 = 237081600 ^ ν * 12 ^ (6 * ν) := by
    unfold twoPoly
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
    rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
    norm_num
  rw [e] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

theorem twoPoly_succ (ν : ℕ) :
    twoPoly (ν + 1) = twoPoly ν * ((X + C 8) ^ 2 * (X + C 9) ^ 3) * (X + C 12) ^ 6 := by
  unfold twoPoly
  ring

theorem twoQ_mono (ν : ℕ) : twoQ ν ≤ twoQ (ν + 1) := by
  have h1 := coeff_mul_ge (twoPoly ν * ((X + C 8) ^ 2 * (X + C 9) ^ 3)) ((X + C 12) ^ 6)
    (6 * ν + 0) 6
  have h2 := coeff_mul_ge (twoPoly ν) ((X + C 8) ^ 2 * (X + C 9) ^ 3 : ℕ[X]) (6 * ν) 0
  have c6 : ((X + C 12 : ℕ[X]) ^ 6).coeff 6 = 1 := by
    rw [coeff_X_add_C_pow]; simp
  have c0 : (((X + C 8) ^ 2 * (X + C 9) ^ 3 : ℕ[X])).coeff 0 = 46656 := by
    rw [mul_coeff_zero, coeff_X_add_C_pow, coeff_X_add_C_pow]; simp
  rw [c6, mul_one, ← twoPoly_succ] at h1
  rw [c0] at h2
  have e : 6 * (ν + 1) = 6 * ν + 0 + 6 := by ring
  unfold twoQ
  rw [e]
  have h3 : (twoPoly ν).coeff (6 * ν) ≤ (twoPoly ν).coeff (6 * ν) * 46656 :=
    Nat.le_mul_of_pos_right _ (by norm_num)
  exact le_trans h3 (le_trans h2 h1)

theorem twoQ_pos (ν : ℕ) : 1 ≤ twoQ ν := by
  induction ν with
  | zero => simp [twoQ, twoPoly]
  | succ n ih => exact le_trans ih (twoQ_mono n)

theorem twoQ_le_add_two (ν : ℕ) : twoQ ν ≤ twoQ (ν + 2) :=
  le_trans (twoQ_mono ν) (twoQ_mono (ν + 1))

end CollatzAnalytic
