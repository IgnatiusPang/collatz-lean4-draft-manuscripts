import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CollatzAnalytic.LcmBound

/-!
# Phase 40B: integrals giving simultaneous approximations of `log(9/8)` and `log(4/3)`

`twoG ν t = (t+8)^(2ν) (t+9)^(3ν) (t+12)^(6ν) / t^(6ν+1)`, integrated over `[-9,-8]` and
`[-12,-9]`.

* `twoPoly ν ∈ ℕ[X]` is the numerator; `twoQ ν` its coefficient of `X^(6ν)`.
* `twoPoly_scaled`: for `α ∈ {8, 9, 12}`, `α^(6ν) ∣ coeff m * α^m`. So the negative powers of
  the endpoints cost nothing.
* `twoInt_arithmetic`: `lcm(1..6ν) * ∫ twoG ν` over `[-αa, -αb]` equals
  `lcm(1..6ν) * twoQ ν * log(αb/αa)` plus an integer.
-/

namespace CollatzAnalytic

open Polynomial

/-! ## The numerator polynomial -/

noncomputable def twoPoly (ν : ℕ) : ℕ[X] :=
  (X + C 8) ^ (2 * ν) * (X + C 9) ^ (3 * ν) * (X + C 12) ^ (6 * ν)

/-- Coefficient of `X^(6ν)`: the common denominator before clearing `lcm(1..6ν)`. -/
noncomputable def twoQ (ν : ℕ) : ℕ := (twoPoly ν).coeff (6 * ν)

/-- `d` divides every coefficient of `p(αX)`. -/
def ScaledDvd (p : ℕ[X]) (α d : ℕ) : Prop := ∀ m, d ∣ p.coeff m * α ^ m

theorem ScaledDvd.mul {p q : ℕ[X]} {α d e : ℕ} (hp : ScaledDvd p α d) (hq : ScaledDvd q α e) :
    ScaledDvd (p * q) α (d * e) := by
  intro m
  rw [coeff_mul, Finset.sum_mul]
  apply Finset.dvd_sum
  intro x hx
  have hm : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have e1 : p.coeff x.1 * q.coeff x.2 * α ^ m
      = (p.coeff x.1 * α ^ x.1) * (q.coeff x.2 * α ^ x.2) := by
    rw [← hm, pow_add]; ring
  rw [e1]
  exact mul_dvd_mul (hp x.1) (hq x.2)

theorem ScaledDvd.pow {p : ℕ[X]} {α d : ℕ} (hp : ScaledDvd p α d) (n : ℕ) :
    ScaledDvd (p ^ n) α (d ^ n) := by
  induction n with
  | zero =>
    intro m
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hp

theorem scaledDvd_X_add_C (c α d : ℕ) (hc : d ∣ c) (hα : d ∣ α) : ScaledDvd (X + C c) α d := by
  intro m
  rw [coeff_add, coeff_X, coeff_C]
  rcases m with _ | _ | m
  · simpa using hc
  · simpa using hα
  · simp

theorem twoPoly_scaled_eight (ν m : ℕ) : 8 ^ (6 * ν) ∣ (twoPoly ν).coeff m * 8 ^ m := by
  have h := (((scaledDvd_X_add_C 8 8 8 dvd_rfl dvd_rfl).pow (2 * ν)).mul
    ((scaledDvd_X_add_C 9 8 1 (one_dvd _) (one_dvd _)).pow (3 * ν))).mul
    ((scaledDvd_X_add_C 12 8 4 ⟨3, rfl⟩ ⟨2, rfl⟩).pow (6 * ν))
  have e : 8 ^ (2 * ν) * 1 ^ (3 * ν) * 4 ^ (6 * ν) = 8 ^ (6 * ν) := by
    rw [one_pow, mul_one, pow_mul, pow_mul, pow_mul, ← mul_pow]; norm_num
  rw [← e]
  exact h m

theorem twoPoly_scaled_nine (ν m : ℕ) : 9 ^ (6 * ν) ∣ (twoPoly ν).coeff m * 9 ^ m := by
  have h := (((scaledDvd_X_add_C 8 9 1 (one_dvd _) (one_dvd _)).pow (2 * ν)).mul
    ((scaledDvd_X_add_C 9 9 9 dvd_rfl dvd_rfl).pow (3 * ν))).mul
    ((scaledDvd_X_add_C 12 9 3 ⟨4, rfl⟩ ⟨3, rfl⟩).pow (6 * ν))
  have e : 1 ^ (2 * ν) * 9 ^ (3 * ν) * 3 ^ (6 * ν) = 9 ^ (6 * ν) := by
    rw [one_pow, one_mul, pow_mul, pow_mul, pow_mul, ← mul_pow]; norm_num
  rw [← e]
  exact h m

theorem twoPoly_scaled_twelve (ν m : ℕ) : 12 ^ (6 * ν) ∣ (twoPoly ν).coeff m * 12 ^ m := by
  have h := (((scaledDvd_X_add_C 8 12 4 ⟨2, rfl⟩ ⟨3, rfl⟩).pow (2 * ν)).mul
    ((scaledDvd_X_add_C 9 12 3 ⟨3, rfl⟩ ⟨4, rfl⟩).pow (3 * ν))).mul
    ((scaledDvd_X_add_C 12 12 12 dvd_rfl dvd_rfl).pow (6 * ν))
  exact (dvd_mul_left _ _).trans (h m)

theorem twoPoly_scaled (ν m α : ℕ) (hα : α = 8 ∨ α = 9 ∨ α = 12) :
    α ^ (6 * ν) ∣ (twoPoly ν).coeff m * α ^ m := by
  rcases hα with rfl | rfl | rfl
  · exact twoPoly_scaled_eight ν m
  · exact twoPoly_scaled_nine ν m
  · exact twoPoly_scaled_twelve ν m

/-- A coefficient times an integer power (possibly negative) of `-α` is an integer. -/
theorem coeff_zpow_int (ν m α : ℕ) (hα : α = 8 ∨ α = 9 ∨ α = 12) :
    ∃ z : ℤ, ((twoPoly ν).coeff m : ℝ) * (-(α : ℝ)) ^ ((m : ℤ) - ((6 * ν : ℕ) : ℤ)) = z := by
  obtain ⟨w, hw⟩ := twoPoly_scaled ν m α hα
  have hα0 : (α : ℝ) ≠ 0 := by rcases hα with rfl | rfl | rfl <;> norm_num
  refine ⟨(-1) ^ m * w, ?_⟩
  have hwR : ((twoPoly ν).coeff m : ℝ) * (α : ℝ) ^ m = (α : ℝ) ^ (6 * ν) * w := by
    exact_mod_cast hw
  have hpow : ((α : ℝ)) ^ (6 * ν) ≠ 0 := pow_ne_zero _ hα0
  have h1 : (-(α : ℝ)) ^ (6 * ν) = (α : ℝ) ^ (6 * ν) := Even.neg_pow ⟨3 * ν, by ring⟩ _
  have h2 : (-(α : ℝ)) ^ m = (-1) ^ m * (α : ℝ) ^ m := neg_pow _ _
  rw [zpow_sub₀ (neg_ne_zero.mpr hα0), zpow_natCast, zpow_natCast, h1, h2]
  push_cast
  field_simp
  linear_combination hwR

/-! ## The integrand as a Laurent polynomial -/

/-- The integrand. -/
noncomputable def twoG (ν : ℕ) (t : ℝ) : ℝ :=
  (t + 8) ^ (2 * ν) * (t + 9) ^ (3 * ν) * (t + 12) ^ (6 * ν) / t ^ (6 * ν + 1)

theorem twoPoly_natDegree_lt (ν : ℕ) : (twoPoly ν).natDegree < 11 * ν + 1 := by
  have h : (twoPoly ν).natDegree ≤ 11 * ν := by
    unfold twoPoly
    compute_degree
    omega
  omega

theorem twoPoly_eval₂ (ν : ℕ) (t : ℝ) :
    (twoPoly ν).eval₂ (Nat.castRingHom ℝ) t
      = (t + 8) ^ (2 * ν) * (t + 9) ^ (3 * ν) * (t + 12) ^ (6 * ν) := by
  unfold twoPoly
  simp [eval₂_mul, eval₂_pow, eval₂_add, eval₂_X]

theorem twoG_expand (ν : ℕ) (t : ℝ) (ht : t ≠ 0) :
    twoG ν t = ∑ m ∈ Finset.range (11 * ν + 1),
      ((twoPoly ν).coeff m : ℝ) * t ^ ((m : ℤ) - ((6 * ν : ℕ) : ℤ) - 1) := by
  unfold twoG
  rw [← twoPoly_eval₂, eval₂_eq_sum_range' (Nat.castRingHom ℝ) (twoPoly_natDegree_lt ν) t,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  have hz : t ^ ((m : ℤ) - ((6 * ν : ℕ) : ℤ) - 1) = t ^ m / t ^ (6 * ν + 1) := by
    rw [show ((m : ℤ) - ((6 * ν : ℕ) : ℤ) - 1) = (m : ℤ) - ((6 * ν + 1 : ℕ) : ℤ) by
      push_cast; ring, zpow_sub₀ ht, zpow_natCast, zpow_natCast]
  rw [hz, eq_natCast, mul_div_assoc]

/-! ## Term-by-term integration -/

theorem zero_notMem_uIcc_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) : (0 : ℝ) ∉ Set.uIcc a b := by
  intro h
  rcases Set.mem_uIcc.mp h with h | h <;> linarith [h.1, h.2]

theorem zpow_term_integral (a b : ℝ) (h0 : (0 : ℝ) ∉ Set.uIcc a b) (c : ℝ) (e : ℤ)
    (he : e ≠ -1) :
    ∫ t in a..b, c * t ^ e = c * ((b ^ (e + 1) - a ^ (e + 1)) / ((e : ℝ) + 1)) := by
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨he, h0⟩)]

/-- **Arithmetic of the integrals.** -/
theorem twoInt_arithmetic (ν αa αb : ℕ) (ha : αa = 8 ∨ αa = 9 ∨ αa = 12)
    (hb : αb = 8 ∨ αb = 9 ∨ αb = 12) :
    ∃ z : ℤ, (lcmUpTo (6 * ν) : ℝ) * ∫ t in (-(αa : ℝ))..(-(αb : ℝ)), twoG ν t
      = ((lcmUpTo (6 * ν) * twoQ ν : ℕ) : ℝ) * Real.log ((αb : ℝ) / αa) + z := by
  have hpa : (0 : ℝ) < αa := by rcases ha with rfl | rfl | rfl <;> norm_num
  have hpb : (0 : ℝ) < αb := by rcases hb with rfl | rfl | rfl <;> norm_num
  have h0 : (0 : ℝ) ∉ Set.uIcc (-(αa : ℝ)) (-(αb : ℝ)) :=
    zero_notMem_uIcc_neg (by linarith) (by linarith)
  have hexp : (∫ t in (-(αa : ℝ))..(-(αb : ℝ)), twoG ν t)
      = ∑ m ∈ Finset.range (11 * ν + 1), ∫ t in (-(αa : ℝ))..(-(αb : ℝ)),
          ((twoPoly ν).coeff m : ℝ) * t ^ ((m : ℤ) - ((6 * ν : ℕ) : ℤ) - 1) := by
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro t ht
      exact twoG_expand ν t (fun h => h0 (h ▸ ht))
    · intro m _
      exact (intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).const_mul _
  have hmem : 6 * ν ∈ Finset.range (11 * ν + 1) := Finset.mem_range.mpr (by omega)
  have hcentral : (∫ t in (-(αa : ℝ))..(-(αb : ℝ)),
      ((twoPoly ν).coeff (6 * ν) : ℝ) * t ^ (((6 * ν : ℕ) : ℤ) - ((6 * ν : ℕ) : ℤ) - 1))
      = (twoQ ν : ℝ) * Real.log ((αb : ℝ) / αa) := by
    have e1 : (((6 * ν : ℕ) : ℤ) - ((6 * ν : ℕ) : ℤ) - 1) = -1 := by ring
    rw [e1, intervalIntegral.integral_const_mul]
    simp only [zpow_neg_one]
    rw [integral_inv h0, neg_div_neg_eq]
    rfl
  have hrest : ∃ s : ℤ, (lcmUpTo (6 * ν) : ℝ) * ∑ m ∈ (Finset.range (11 * ν + 1)).erase (6 * ν),
      ∫ t in (-(αa : ℝ))..(-(αb : ℝ)),
        ((twoPoly ν).coeff m : ℝ) * t ^ ((m : ℤ) - ((6 * ν : ℕ) : ℤ) - 1) = s := by
    rw [Finset.mul_sum]
    apply Finset.sum_induction _ (fun x : ℝ => ∃ s : ℤ, x = s)
    · rintro x y ⟨sx, rfl⟩ ⟨sy, rfl⟩
      exact ⟨sx + sy, by push_cast; ring⟩
    · exact ⟨0, by simp⟩
    · intro m hm
      rw [Finset.mem_erase, Finset.mem_range] at hm
      obtain ⟨hm6, hm11⟩ := hm
      obtain ⟨e, he⟩ : ∃ e : ℤ, e = (m : ℤ) - ((6 * ν : ℕ) : ℤ) := ⟨_, rfl⟩
      have he0 : e ≠ 0 := by
        rw [he]; push_cast; omega
      have hee : (m : ℤ) - ((6 * ν : ℕ) : ℤ) - 1 + 1 = e := by rw [he]; ring
      rw [zpow_term_integral _ _ h0 _ _ (by rw [← he]; omega), hee]
      have hcast : (((m : ℤ) - ((6 * ν : ℕ) : ℤ) - 1 : ℤ) : ℝ) + 1 = (e : ℝ) := by
        rw [he]; push_cast; ring
      rw [hcast]
      obtain ⟨za, hza⟩ := coeff_zpow_int ν m αa ha
      obtain ⟨zb, hzb⟩ := coeff_zpow_int ν m αb hb
      rw [← he] at hza hzb
      have hdvd : e ∣ ((lcmUpTo (6 * ν) : ℕ) : ℤ) := by
        rw [← Int.natAbs_dvd]
        have h1 : 1 ≤ e.natAbs := Int.natAbs_pos.mpr he0
        have h2 : e.natAbs ≤ 6 * ν := by
          rw [he]; push_cast; omega
        exact_mod_cast dvd_lcmUpTo h1 h2
      obtain ⟨d, hd⟩ := hdvd
      have hD : (lcmUpTo (6 * ν) : ℝ) = (e : ℝ) * (d : ℝ) := by exact_mod_cast hd
      have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he0
      refine ⟨d * (zb - za), ?_⟩
      rw [hD]
      push_cast
      rw [← hzb, ← hza]
      field_simp
  obtain ⟨s, hs⟩ := hrest
  refine ⟨s, ?_⟩
  rw [hexp, ← Finset.add_sum_erase _ _ hmem, mul_add, hs, hcentral]
  push_cast
  ring

end CollatzAnalytic
