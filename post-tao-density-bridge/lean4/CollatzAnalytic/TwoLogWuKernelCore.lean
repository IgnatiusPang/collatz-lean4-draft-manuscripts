/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoLogIntegral
import CollatzAnalytic.TwoLogWuKernelCert

/-!
# Core Integral Algebra & `[8, 12]` Kernel Bound for Wu's `κ = 9` Simultaneous Padé Measure

Defines `wuPolyQ`, `wuPoly`, `wuQ`, `wuK`, `wuG`, `wuJ1`, and `wuJ2`, proves exact `ScaledDvd`
divisibility at `α ∈ {8, 9, 12}`, derives `wuInt_arithmetic`, and establishes the uniform kernel
decay bound `|wuK t| ≤ 1 / wuMK` on `[-12, -8]` from `TwoLogWuKernelCert`.
-/

namespace CollatzAnalytic.TwoLogWuKernelCore

open scoped BigOperators
open Real Polynomial
open CollatzAnalytic
open CollatzAnalytic.TwoLogWuKernelCert

/-! ## 1. Numerator Polynomial & `ScaledDvd` Divisibility at `α ∈ {8, 9, 12}` -/

noncomputable def wuPolyQ : ℕ[X] :=
  (X + C 8) ^ 12 * (X + C 9) ^ 20 * (X + C 10) ^ 4 * (X + C 11) *
    (X + C 12) ^ 22 * (C 3 * X + C 32) ^ 3

noncomputable def wuPoly (ν : ℕ) : ℕ[X] :=
  (X + C 9) * wuPolyQ ^ (2 * ν)

noncomputable def wuQ (ν : ℕ) : ℕ :=
  (wuPoly ν).coeff (62 * ν)

private lemma scaledDvd_C_mul_X_add_C (a b α d : ℕ) (hb : d ∣ b) (ha : d ∣ a * α) :
    ScaledDvd (C a * X + C b) α d := by
  intro m
  rw [coeff_add, coeff_C_mul_X, coeff_C]
  rcases m with _ | _ | m
  · simpa using hb
  · simpa using ha
  · simp

private lemma wuPolyQ_scaled_eight : ScaledDvd wuPolyQ 8 (8 ^ 31) := by
  have h1 := (scaledDvd_X_add_C 8 8 8 dvd_rfl dvd_rfl).pow 12
  have h2 := (scaledDvd_X_add_C 9 8 1 (one_dvd _) (one_dvd _)).pow 20
  have h3 := (scaledDvd_X_add_C 10 8 2 ⟨5, rfl⟩ ⟨4, rfl⟩).pow 4
  have h4 := scaledDvd_X_add_C 11 8 1 (one_dvd _) (one_dvd _)
  have h5 := (scaledDvd_X_add_C 12 8 4 ⟨3, rfl⟩ ⟨2, rfl⟩).pow 22
  have h6 := (scaledDvd_C_mul_X_add_C 3 32 8 8 ⟨4, rfl⟩ ⟨3, rfl⟩).pow 3
  have hall := ((((h1.mul h2).mul h3).mul h4).mul h5).mul h6
  have he : 8 ^ 12 * 1 ^ 20 * 2 ^ 4 * 1 * 4 ^ 22 * 8 ^ 3 = 8 ^ 31 := by norm_num
  unfold wuPolyQ
  rwa [he] at hall

private lemma wuPolyQ_scaled_nine : ScaledDvd wuPolyQ 9 (9 ^ 31) := by
  have h1 := (scaledDvd_X_add_C 8 9 1 (one_dvd _) (one_dvd _)).pow 12
  have h2 := (scaledDvd_X_add_C 9 9 9 dvd_rfl dvd_rfl).pow 20
  have h3 := (scaledDvd_X_add_C 10 9 1 (one_dvd _) (one_dvd _)).pow 4
  have h4 := scaledDvd_X_add_C 11 9 1 (one_dvd _) (one_dvd _)
  have h5 := (scaledDvd_X_add_C 12 9 3 ⟨4, rfl⟩ ⟨3, rfl⟩).pow 22
  have h6 := (scaledDvd_C_mul_X_add_C 3 32 9 1 (one_dvd _) (one_dvd _)).pow 3
  have hall := ((((h1.mul h2).mul h3).mul h4).mul h5).mul h6
  have he : 1 ^ 12 * 9 ^ 20 * 1 ^ 4 * 1 * 3 ^ 22 * 1 ^ 3 = 9 ^ 31 := by norm_num
  unfold wuPolyQ
  rwa [he] at hall

private lemma wuPolyQ_scaled_twelve : ScaledDvd wuPolyQ 12 (12 ^ 31) := by
  have h1 := (scaledDvd_X_add_C 8 12 4 ⟨2, rfl⟩ ⟨3, rfl⟩).pow 12
  have h2 := (scaledDvd_X_add_C 9 12 3 ⟨3, rfl⟩ ⟨4, rfl⟩).pow 20
  have h3 := (scaledDvd_X_add_C 10 12 2 ⟨5, rfl⟩ ⟨6, rfl⟩).pow 4
  have h4 := scaledDvd_X_add_C 11 12 1 (one_dvd _) (one_dvd _)
  have h5 := (scaledDvd_X_add_C 12 12 12 dvd_rfl dvd_rfl).pow 22
  have h6 := (scaledDvd_C_mul_X_add_C 3 32 12 4 ⟨8, rfl⟩ ⟨9, rfl⟩).pow 3
  have hall := ((((h1.mul h2).mul h3).mul h4).mul h5).mul h6
  have hd : 12 ^ 31 ∣ 4 ^ 12 * 3 ^ 20 * 2 ^ 4 * 1 * 12 ^ 22 * 4 ^ 3 := by norm_num
  intro m
  exact hd.trans (hall m)

private lemma wuPoly_scaled (ν m α : ℕ) (hα : α = 8 ∨ α = 9 ∨ α = 12) :
    α ^ (62 * ν) ∣ (wuPoly ν).coeff m * α ^ m := by
  have hQ : ScaledDvd wuPolyQ α (α ^ 31) := by
    rcases hα with rfl | rfl | rfl
    · exact wuPolyQ_scaled_eight
    · exact wuPolyQ_scaled_nine
    · exact wuPolyQ_scaled_twelve
  have hpow := hQ.pow (2 * ν)
  have hl := scaledDvd_X_add_C 9 α 1 (one_dvd _) (one_dvd _)
  have hall := hl.mul hpow
  have he : 1 * (α ^ 31) ^ (2 * ν) = α ^ (62 * ν) := by
    rw [one_mul, ← pow_mul]; congr 1; ring
  unfold wuPoly
  rw [← he]
  exact hall m

private lemma wu_coeff_zpow_int (ν m α : ℕ) (hα : α = 8 ∨ α = 9 ∨ α = 12) :
    ∃ z : ℤ, ((wuPoly ν).coeff m : ℝ) * (-(α : ℝ)) ^ ((m : ℤ) - ((62 * ν : ℕ) : ℤ)) = z := by
  obtain ⟨w, hw⟩ := wuPoly_scaled ν m α hα
  have hα0 : (α : ℝ) ≠ 0 := by rcases hα with rfl | rfl | rfl <;> norm_num
  refine ⟨(-1) ^ m * w, ?_⟩
  have hwR : ((wuPoly ν).coeff m : ℝ) * (α : ℝ) ^ m = (α : ℝ) ^ (62 * ν) * w := by
    exact_mod_cast hw
  have hpow : (α : ℝ) ^ (62 * ν) ≠ 0 := pow_ne_zero _ hα0
  have h1 : (-(α : ℝ)) ^ (62 * ν) = (α : ℝ) ^ (62 * ν) := Even.neg_pow ⟨31 * ν, by ring⟩ _
  have h2 : (-(α : ℝ)) ^ m = (-1) ^ m * (α : ℝ) ^ m := neg_pow _ _
  rw [zpow_sub₀ (neg_ne_zero.mpr hα0), zpow_natCast, zpow_natCast, h1, h2]
  push_cast
  field_simp
  linear_combination hwR

/-! ## 2. Kernel Algebra, Integrability, & Exact Linear-Form Arithmetic -/

noncomputable def wuK (t : ℝ) : ℝ :=
  (t + 8) ^ 12 * (t + 9) ^ 20 * (t + 10) ^ 4 * (t + 11) * (t + 12) ^ 22 *
    (3 * t + 32) ^ 3 / t ^ 31

noncomputable def wuG (ν : ℕ) (t : ℝ) : ℝ :=
  (t + 9) * (wuK t) ^ (2 * ν) / t

noncomputable def wuJ1 (ν : ℕ) : ℝ := ∫ t in (-9 : ℝ)..(-8), wuG ν t
noncomputable def wuJ2 (ν : ℕ) : ℝ := ∫ t in (-12 : ℝ)..(-9), wuG ν t

private lemma wuPolyQ_natDegree_le : wuPolyQ.natDegree ≤ 62 := by
  unfold wuPolyQ
  compute_degree

private lemma wuPoly_natDegree_lt (ν : ℕ) : (wuPoly ν).natDegree < 124 * ν + 2 := by
  have h1 : (X + C 9 : ℕ[X]).natDegree ≤ 1 := by compute_degree
  have h2 : (wuPolyQ ^ (2 * ν)).natDegree ≤ 62 * (2 * ν) :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left _ wuPolyQ_natDegree_le).trans_eq (by ring))
  have h3 : (wuPoly ν).natDegree ≤ 1 + 62 * (2 * ν) := by
    unfold wuPoly
    exact natDegree_mul_le.trans (Nat.add_le_add h1 h2)
  omega

private lemma wuPoly_eval₂ (ν : ℕ) (t : ℝ) :
    (wuPoly ν).eval₂ (Nat.castRingHom ℝ) t =
      (t + 9) * ((t + 8) ^ 12 * (t + 9) ^ 20 * (t + 10) ^ 4 * (t + 11) * (t + 12) ^ 22 *
        (3 * t + 32) ^ 3) ^ (2 * ν) := by
  unfold wuPoly wuPolyQ
  simp [eval₂_mul, eval₂_pow, eval₂_add, eval₂_X]

private lemma wuG_eq_eval (ν : ℕ) (t : ℝ) (ht : t ≠ 0) :
    wuG ν t = (wuPoly ν).eval₂ (Nat.castRingHom ℝ) t / t ^ (62 * ν + 1) := by
  unfold wuG wuK
  rw [wuPoly_eval₂, div_pow, ← pow_mul, show 31 * (2 * ν) = 62 * ν by ring, pow_succ]
  field_simp
  ring

private lemma wuG_expand (ν : ℕ) (t : ℝ) (ht : t ≠ 0) :
    wuG ν t = ∑ m ∈ Finset.range (124 * ν + 2),
      ((wuPoly ν).coeff m : ℝ) * t ^ ((m : ℤ) - ((62 * ν : ℕ) : ℤ) - 1) := by
  rw [wuG_eq_eval ν t ht,
    eval₂_eq_sum_range' (Nat.castRingHom ℝ) (wuPoly_natDegree_lt ν) t, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  have hz : t ^ ((m : ℤ) - ((62 * ν : ℕ) : ℤ) - 1) = t ^ m / t ^ (62 * ν + 1) := by
    rw [show ((m : ℤ) - ((62 * ν : ℕ) : ℤ) - 1) = (m : ℤ) - ((62 * ν + 1 : ℕ) : ℤ) by
      push_cast; ring, zpow_sub₀ ht, zpow_natCast, zpow_natCast]
  rw [hz, eq_natCast, mul_div_assoc]

theorem wuG_integrable (ν : ℕ) (a b : ℝ) (ha : a < 0) (hb : b < 0) :
    IntervalIntegrable (fun t => wuG ν t) MeasureTheory.volume a b := by
  have hnum : Continuous fun t : ℝ =>
      (t + 9) * ((t + 8) ^ 12 * (t + 9) ^ 20 * (t + 10) ^ 4 * (t + 11) * (t + 12) ^ 22 *
        (3 * t + 32) ^ 3) ^ (2 * ν) := by fun_prop
  have hden : Continuous fun t : ℝ => t ^ (62 * ν + 1) := by fun_prop
  have hc : ContinuousOn (fun t => wuG ν t) (Set.uIcc a b) := by
    have hcon : Set.EqOn (fun t => wuG ν t)
        (fun t => (wuPoly ν).eval₂ (Nat.castRingHom ℝ) t / t ^ (62 * ν + 1)) (Set.uIcc a b) :=
      fun t ht => wuG_eq_eval ν t (fun h => zero_notMem_uIcc_neg ha hb (h ▸ ht))
    refine ContinuousOn.congr ?_ hcon
    have hnum2 : ContinuousOn (fun t => (wuPoly ν).eval₂ (Nat.castRingHom ℝ) t) (Set.uIcc a b) := by
      have heq : (fun t : ℝ => (wuPoly ν).eval₂ (Nat.castRingHom ℝ) t) =
          fun t => (t + 9) * ((t + 8) ^ 12 * (t + 9) ^ 20 * (t + 10) ^ 4 * (t + 11) *
            (t + 12) ^ 22 * (3 * t + 32) ^ 3) ^ (2 * ν) := funext (wuPoly_eval₂ ν)
      rw [heq]
      exact hnum.continuousOn
    exact hnum2.div hden.continuousOn fun t ht =>
      pow_ne_zero _ (fun h => zero_notMem_uIcc_neg ha hb (h ▸ ht))
  exact hc.intervalIntegrable

theorem wuInt_arithmetic (ν αa αb : ℕ) (ha : αa = 8 ∨ αa = 9 ∨ αa = 12)
    (hb : αb = 8 ∨ αb = 9 ∨ αb = 12) :
    ∃ z : ℤ, (lcmUpTo (62 * ν + 1) : ℝ) * ∫ t in (-(αa : ℝ))..(-(αb : ℝ)), wuG ν t
      = ((lcmUpTo (62 * ν + 1) * wuQ ν : ℕ) : ℝ) * Real.log ((αb : ℝ) / αa) + z := by
  have hpa : (0 : ℝ) < αa := by rcases ha with rfl | rfl | rfl <;> norm_num
  have hpb : (0 : ℝ) < αb := by rcases hb with rfl | rfl | rfl <;> norm_num
  have h0 : (0 : ℝ) ∉ Set.uIcc (-(αa : ℝ)) (-(αb : ℝ)) :=
    zero_notMem_uIcc_neg (by linarith) (by linarith)
  have hexp : (∫ t in (-(αa : ℝ))..(-(αb : ℝ)), wuG ν t)
      = ∑ m ∈ Finset.range (124 * ν + 2), ∫ t in (-(αa : ℝ))..(-(αb : ℝ)),
          ((wuPoly ν).coeff m : ℝ) * t ^ ((m : ℤ) - ((62 * ν : ℕ) : ℤ) - 1) := by
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro t ht
      exact wuG_expand ν t (fun h => h0 (h ▸ ht))
    · intro m _
      exact (intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).const_mul _
  have hmem : 62 * ν ∈ Finset.range (124 * ν + 2) := Finset.mem_range.mpr (by omega)
  have hcentral : (∫ t in (-(αa : ℝ))..(-(αb : ℝ)),
      ((wuPoly ν).coeff (62 * ν) : ℝ) * t ^ (((62 * ν : ℕ) : ℤ) - ((62 * ν : ℕ) : ℤ) - 1))
      = (wuQ ν : ℝ) * Real.log ((αb : ℝ) / αa) := by
    have e1 : (((62 * ν : ℕ) : ℤ) - ((62 * ν : ℕ) : ℤ) - 1) = -1 := by ring
    rw [e1, intervalIntegral.integral_const_mul]
    simp only [zpow_neg_one]
    rw [integral_inv h0, neg_div_neg_eq]
    rfl
  have hrest : ∃ s : ℤ, (lcmUpTo (62 * ν + 1) : ℝ) *
      ∑ m ∈ (Finset.range (124 * ν + 2)).erase (62 * ν),
        ∫ t in (-(αa : ℝ))..(-(αb : ℝ)),
          ((wuPoly ν).coeff m : ℝ) * t ^ ((m : ℤ) - ((62 * ν : ℕ) : ℤ) - 1) = s := by
    rw [Finset.mul_sum]
    apply Finset.sum_induction _ (fun x : ℝ => ∃ s : ℤ, x = s)
    · rintro x y ⟨sx, rfl⟩ ⟨sy, rfl⟩; exact ⟨sx + sy, by push_cast; ring⟩
    · exact ⟨0, by simp⟩
    · intro m hm
      rw [Finset.mem_erase, Finset.mem_range] at hm
      obtain ⟨_, _⟩ := hm
      obtain ⟨e, he⟩ : ∃ e : ℤ, e = (m : ℤ) - ((62 * ν : ℕ) : ℤ) := ⟨_, rfl⟩
      have he0 : e ≠ 0 := by rw [he]; push_cast; omega
      have hee : (m : ℤ) - ((62 * ν : ℕ) : ℤ) - 1 + 1 = e := by rw [he]; ring
      rw [zpow_term_integral _ _ h0 _ _ (by rw [← he]; omega), hee]
      have hcast : (((m : ℤ) - ((62 * ν : ℕ) : ℤ) - 1 : ℤ) : ℝ) + 1 = (e : ℝ) := by
        rw [he]; push_cast; ring
      rw [hcast]
      obtain ⟨za, hza⟩ := wu_coeff_zpow_int ν m αa ha
      obtain ⟨zb, hzb⟩ := wu_coeff_zpow_int ν m αb hb
      rw [← he] at hza hzb
      have hdvd : e ∣ ((lcmUpTo (62 * ν + 1) : ℕ) : ℤ) := by
        rw [← Int.natAbs_dvd]
        have h1 : 1 ≤ e.natAbs := Int.natAbs_pos.mpr he0
        have h2 : e.natAbs ≤ 62 * ν + 1 := by rw [he]; push_cast; omega
        exact_mod_cast dvd_lcmUpTo h1 h2
      obtain ⟨d, hd⟩ := hdvd
      have hD : (lcmUpTo (62 * ν + 1) : ℝ) = (e : ℝ) * (d : ℝ) := by exact_mod_cast hd
      have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he0
      refine ⟨d * (zb - za), ?_⟩
      rw [hD]; push_cast; rw [← hzb, ← hza]; field_simp
  obtain ⟨s, hs⟩ := hrest
  refine ⟨s, ?_⟩
  rw [hexp, ← Finset.add_sum_erase _ _ hmem, mul_add, hs, hcentral]
  push_cast; ring

/-! ## 3. Sharpened `1 / (25 * 10^20)` Kernel Bound on `[-12, -8]` -/

noncomputable def wuMK : ℝ := 25 * 10 ^ 20

private lemma wu_kernel_scale_box {t : ℝ} {a : ℕ} {f8 f9 f10 f11 f12 f32 : ℝ}
    (ha : 12288 ≤ a)
    (h8 : |1536 * (-t) - 12288| ≤ f8) (h9 : |1536 * (-t) - 13824| ≤ f9)
    (h10 : |1536 * (-t) - 15360| ≤ f10) (h11 : |1536 * (-t) - 16896| ≤ f11)
    (h12 : |18432 - 1536 * (-t)| ≤ f12) (h32 : |3 * (1536 * (-t)) - 49152| ≤ f32)
    (hau : (a : ℝ) ≤ 1536 * (-t))
    (hcell : 25 * 10 ^ 20 * f8 ^ 12 * f9 ^ 20 * f10 ^ 4 * f11 * f12 ^ 22 * f32 ^ 3 ≤
      1536 ^ 31 * (a : ℝ) ^ 31) :
    |wuK t| ≤ 1 / wuMK := by
  have haR : (12288 : ℝ) ≤ a := by exact_mod_cast ha
  have ht_neg : t < 0 := by linarith
  have hf8 : 0 ≤ f8 := (abs_nonneg _).trans h8
  have hf9 : 0 ≤ f9 := (abs_nonneg _).trans h9
  have hf10 : 0 ≤ f10 := (abs_nonneg _).trans h10
  have hf11 : 0 ≤ f11 := (abs_nonneg _).trans h11
  have hf12 : 0 ≤ f12 := (abs_nonneg _).trans h12
  have hf32 : 0 ≤ f32 := (abs_nonneg _).trans h32
  have hnum_le :
      |1536 * (-t) - 12288| ^ 12 * |1536 * (-t) - 13824| ^ 20 * |1536 * (-t) - 15360| ^ 4 *
        |1536 * (-t) - 16896| * |18432 - 1536 * (-t)| ^ 22 * |3 * (1536 * (-t)) - 49152| ^ 3 ≤
      f8 ^ 12 * f9 ^ 20 * f10 ^ 4 * f11 * f12 ^ 22 * f32 ^ 3 := by
    have p1 : |1536 * (-t) - 12288| ^ 12 ≤ f8 ^ 12 := pow_le_pow_left₀ (abs_nonneg _) h8 12
    have p2 : |1536 * (-t) - 13824| ^ 20 ≤ f9 ^ 20 := pow_le_pow_left₀ (abs_nonneg _) h9 20
    have p3 : |1536 * (-t) - 15360| ^ 4 ≤ f10 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h10 4
    have p4 : |18432 - 1536 * (-t)| ^ 22 ≤ f12 ^ 22 := pow_le_pow_left₀ (abs_nonneg _) h12 22
    have p5 : |3 * (1536 * (-t)) - 49152| ^ 3 ≤ f32 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h32 3
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul p1 p2 (by positivity)
      (by positivity)) p3 (by positivity) (by positivity)) h11 (by positivity) (by positivity))
      p4 (by positivity) (by positivity)) p5 (by positivity) (by positivity)
  have hden_le : (a : ℝ) ^ 31 ≤ (1536 * (-t)) ^ 31 :=
    pow_le_pow_left₀ (by positivity) hau 31
  have hscaled :
      25 * 10 ^ 20 * (|1536 * (-t) - 12288| ^ 12 * |1536 * (-t) - 13824| ^ 20 *
        |1536 * (-t) - 15360| ^ 4 * |1536 * (-t) - 16896| * |18432 - 1536 * (-t)| ^ 22 *
        |3 * (1536 * (-t)) - 49152| ^ 3) ≤ 1536 ^ 31 * (1536 * (-t)) ^ 31 := by
    calc 25 * 10 ^ 20 * (|1536 * (-t) - 12288| ^ 12 * |1536 * (-t) - 13824| ^ 20 *
          |1536 * (-t) - 15360| ^ 4 * |1536 * (-t) - 16896| * |18432 - 1536 * (-t)| ^ 22 *
          |3 * (1536 * (-t)) - 49152| ^ 3)
        ≤ 25 * 10 ^ 20 * (f8 ^ 12 * f9 ^ 20 * f10 ^ 4 * f11 * f12 ^ 22 * f32 ^ 3) :=
          mul_le_mul_of_nonneg_left hnum_le (by positivity)
      _ = 25 * 10 ^ 20 * f8 ^ 12 * f9 ^ 20 * f10 ^ 4 * f11 * f12 ^ 22 * f32 ^ 3 := by ring
      _ ≤ 1536 ^ 31 * (a : ℝ) ^ 31 := hcell
      _ ≤ 1536 ^ 31 * (1536 * (-t)) ^ 31 := mul_le_mul_of_nonneg_left hden_le (by positivity)
  have hL : 1536 ^ 62 * (wuMK * (|t + 8| ^ 12 * |t + 9| ^ 20 * |t + 10| ^ 4 * |t + 11| *
      |t + 12| ^ 22 * |3 * t + 32| ^ 3)) =
      25 * 10 ^ 20 * (|1536 * (-t) - 12288| ^ 12 * |1536 * (-t) - 13824| ^ 20 *
        |1536 * (-t) - 15360| ^ 4 * |1536 * (-t) - 16896| * |18432 - 1536 * (-t)| ^ 22 *
        |3 * (1536 * (-t)) - 49152| ^ 3) := by
    have e8 : |1536 * (-t) - 12288| = 1536 * |t + 8| := by
      rw [show 1536 * (-t) - 12288 = (-1536) * (t + 8) by ring, abs_mul,
        show |(-1536 : ℝ)| = 1536 by norm_num]
    have e9 : |1536 * (-t) - 13824| = 1536 * |t + 9| := by
      rw [show 1536 * (-t) - 13824 = (-1536) * (t + 9) by ring, abs_mul,
        show |(-1536 : ℝ)| = 1536 by norm_num]
    have e10 : |1536 * (-t) - 15360| = 1536 * |t + 10| := by
      rw [show 1536 * (-t) - 15360 = (-1536) * (t + 10) by ring, abs_mul,
        show |(-1536 : ℝ)| = 1536 by norm_num]
    have e11 : |1536 * (-t) - 16896| = 1536 * |t + 11| := by
      rw [show 1536 * (-t) - 16896 = (-1536) * (t + 11) by ring, abs_mul,
        show |(-1536 : ℝ)| = 1536 by norm_num]
    have e12 : |18432 - 1536 * (-t)| = 1536 * |t + 12| := by
      rw [show 18432 - 1536 * (-t) = 1536 * (t + 12) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1536)]
    have e32 : |3 * (1536 * (-t)) - 49152| = 1536 * |3 * t + 32| := by
      rw [show 3 * (1536 * (-t)) - 49152 = (-1536) * (3 * t + 32) by ring, abs_mul,
        show |(-1536 : ℝ)| = 1536 by norm_num]
    rw [e8, e9, e10, e11, e12, e32]
    unfold wuMK; ring
  have hR : 1536 ^ 62 * (-t) ^ 31 = 1536 ^ 31 * (1536 * (-t)) ^ 31 := by ring
  have hprod : wuMK * (|t + 8| ^ 12 * |t + 9| ^ 20 * |t + 10| ^ 4 * |t + 11| *
      |t + 12| ^ 22 * |3 * t + 32| ^ 3) ≤ (-t) ^ 31 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 1536 ^ 62)
    rw [hL, hR]; exact hscaled
  have ht31 : 0 < (-t) ^ 31 := pow_pos (by linarith) 31
  have habs_den : |t ^ 31| = (-t) ^ 31 := by rw [abs_pow, abs_of_neg ht_neg]
  have hwuMK : 0 < wuMK := by unfold wuMK; positivity
  have hnum_abs : |(t + 8) ^ 12 * (t + 9) ^ 20 * (t + 10) ^ 4 * (t + 11) * (t + 12) ^ 22 *
      (3 * t + 32) ^ 3| =
      |t + 8| ^ 12 * |t + 9| ^ 20 * |t + 10| ^ 4 * |t + 11| * |t + 12| ^ 22 * |3 * t + 32| ^ 3 := by
    simp only [abs_mul, abs_pow]
  unfold wuK
  rw [abs_div, habs_den, hnum_abs, div_le_div_iff₀ ht31 hwuMK, one_mul, mul_comm]
  exact hprod

theorem wuK_abs_le (t : ℝ) (hlo : -12 ≤ t) (hhi : t ≤ -8) : |wuK t| ≤ 1 / wuMK := by
  rcases le_or_gt (1536 * (-t)) 13824 with h0 | h0'
  · obtain ⟨a, b, _, hcell, hau, hub⟩ := wu_region0_cell (1536 * (-t)) (by linarith) h0
    unfold wuCell0B at hcell; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
    obtain ⟨⟨ha, hb⟩, hnum⟩ := hcell
    have haR : (12288 : ℝ) ≤ a := by exact_mod_cast ha
    have hbR : (b : ℝ) ≤ 13824 := by exact_mod_cast hb
    have hnumR : 25 * 10 ^ 20 * ((b - 12288 : ℕ) : ℝ) ^ 12 * ((13824 - a : ℕ) : ℝ) ^ 20 *
        ((15360 - a : ℕ) : ℝ) ^ 4 * ((16896 - a : ℕ) : ℝ) * ((18432 - a : ℕ) : ℝ) ^ 22 *
        ((49152 - 3 * a : ℕ) : ℝ) ^ 3 ≤ 1536 ^ 31 * (a : ℝ) ^ 31 := by exact_mod_cast hnum
    refine wu_kernel_scale_box ha ?_ ?_ ?_ ?_ ?_ ?_ hau hnumR
    · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
    · rw [abs_of_nonpos (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
    · rw [abs_of_nonpos (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
    · rw [abs_of_nonpos (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
    · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
    · rw [abs_of_nonpos (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
  · rcases le_or_gt (1536 * (-t)) 15360 with h1 | h1'
    · obtain ⟨a, b, _, hcell, hau, hub⟩ := wu_region1_cell (1536 * (-t)) h0'.le h1
      unfold wuCell1B at hcell; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
      obtain ⟨⟨ha, hb⟩, hnum⟩ := hcell
      have haR : (13824 : ℝ) ≤ a := by exact_mod_cast ha
      have hbR : (b : ℝ) ≤ 15360 := by exact_mod_cast hb
      have hnumR : 25 * 10 ^ 20 * ((b - 12288 : ℕ) : ℝ) ^ 12 * ((b - 13824 : ℕ) : ℝ) ^ 20 *
          ((15360 - a : ℕ) : ℝ) ^ 4 * ((16896 - a : ℕ) : ℝ) * ((18432 - a : ℕ) : ℝ) ^ 22 *
          ((49152 - 3 * a : ℕ) : ℝ) ^ 3 ≤ 1536 ^ 31 * (a : ℝ) ^ 31 := by exact_mod_cast hnum
      refine wu_kernel_scale_box (by omega) ?_ ?_ ?_ ?_ ?_ ?_ hau hnumR
      · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
      · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
      · rw [abs_of_nonpos (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
      · rw [abs_of_nonpos (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
      · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
      · rw [abs_of_nonpos (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
    · rcases le_or_gt (1536 * (-t)) 16384 with h2 | h2'
      · obtain ⟨a, b, _, hcell, hau, hub⟩ := wu_region2_cell (1536 * (-t)) h1'.le h2
        unfold wuCell2B at hcell; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
        obtain ⟨⟨ha, hb⟩, hnum⟩ := hcell
        have haR : (15360 : ℝ) ≤ a := by exact_mod_cast ha
        have hbR : (b : ℝ) ≤ 16384 := by exact_mod_cast hb
        have hnumR : 25 * 10 ^ 20 * ((b - 12288 : ℕ) : ℝ) ^ 12 * ((b - 13824 : ℕ) : ℝ) ^ 20 *
            ((b - 15360 : ℕ) : ℝ) ^ 4 * ((16896 - a : ℕ) : ℝ) * ((18432 - a : ℕ) : ℝ) ^ 22 *
            ((49152 - 3 * a : ℕ) : ℝ) ^ 3 ≤ 1536 ^ 31 * (a : ℝ) ^ 31 := by exact_mod_cast hnum
        refine wu_kernel_scale_box (by omega) ?_ ?_ ?_ ?_ ?_ ?_ hau hnumR
        · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
        · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
        · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
        · rw [abs_of_nonpos (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
        · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
        · rw [abs_of_nonpos (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
      · rcases le_or_gt (1536 * (-t)) 16896 with h3 | h3'
        · obtain ⟨a, b, _, hcell, hau, hub⟩ := wu_region3_cell (1536 * (-t)) h2'.le h3
          unfold wuCell3B at hcell; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
          obtain ⟨⟨ha, hb⟩, hnum⟩ := hcell
          have haR : (16384 : ℝ) ≤ a := by exact_mod_cast ha
          have hbR : (b : ℝ) ≤ 16896 := by exact_mod_cast hb
          have hnumR : 25 * 10 ^ 20 * ((b - 12288 : ℕ) : ℝ) ^ 12 * ((b - 13824 : ℕ) : ℝ) ^ 20 *
              ((b - 15360 : ℕ) : ℝ) ^ 4 * ((16896 - a : ℕ) : ℝ) * ((18432 - a : ℕ) : ℝ) ^ 22 *
              ((3 * b - 49152 : ℕ) : ℝ) ^ 3 ≤ 1536 ^ 31 * (a : ℝ) ^ 31 := by exact_mod_cast hnum
          refine wu_kernel_scale_box (by omega) ?_ ?_ ?_ ?_ ?_ ?_ hau hnumR
          · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
          · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
          · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
          · rw [abs_of_nonpos (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
          · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
          · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
        · obtain ⟨a, b, _, hcell, hau, hub⟩ := wu_region4_cell (1536 * (-t)) h3'.le (by linarith)
          unfold wuCell4B at hcell; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
          obtain ⟨⟨ha, hb⟩, hnum⟩ := hcell
          have haR : (16896 : ℝ) ≤ a := by exact_mod_cast ha
          have hbR : (b : ℝ) ≤ 18432 := by exact_mod_cast hb
          have hnumR : 25 * 10 ^ 20 * ((b - 12288 : ℕ) : ℝ) ^ 12 * ((b - 13824 : ℕ) : ℝ) ^ 20 *
              ((b - 15360 : ℕ) : ℝ) ^ 4 * ((b - 16896 : ℕ) : ℝ) * ((18432 - a : ℕ) : ℝ) ^ 22 *
              ((3 * b - 49152 : ℕ) : ℝ) ^ 3 ≤ 1536 ^ 31 * (a : ℝ) ^ 31 := by exact_mod_cast hnum
          refine wu_kernel_scale_box (by omega) ?_ ?_ ?_ ?_ ?_ ?_ hau hnumR
          · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
          · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
          · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
          · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
          · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith
          · rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega)]; push_cast; linarith

end CollatzAnalytic.TwoLogWuKernelCore

/- APAF Bioinformatics | TwoLogWuKernelCore.lean | Approved | 2026-12-10 -/
