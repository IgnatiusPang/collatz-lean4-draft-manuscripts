import CollatzAnalytic.Kappa9CycleAndValleyUpgrades
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finset.Sort

/-!
# Cycle Distinctness Packing & Valuation Stratification (`CollatzAnalytic.CycleDistinctnessPackingCore`)

Formalises Track 28C (`c = 1` non-scale-invariant distinct-odd coprime-to-`3` packing)
and `Novel N17` (`2`-adic valuation-stratified packing):
1. `two_mul_div_two_add_le_log_one_add`: sharp logarithmic lower bound `2t/(2 + t) ≤ log(1 + t)`.
2. `distinct_odd_coprime3_gap` & `distinct_odd_coprime3_log_packing`: `O(m^{1/9})` packing ceiling.
3. `syracuse_cycle_product_identity` & `distinct_odd_coprime3_xmin_free_ceiling`: `2^S ≤ 3^m (1 + 3m/2)^{1/9}`.
4. `valuation_stratified_log_packing` (`Novel N17`): exponential-denominator tightening `1 / (9 * 2^k)`.
5. `primitive_affine_cycle_c_dvd_D` & `foil_f2_c7_violates_c1_packing`: exact `c = 7` refutation witness.
6. Campaign 22 `κ = 9` coupled packing lock (`shortcut_cycle_kappa9_and_packing_lock`).
-/

namespace CollatzAnalytic.CycleDistinctnessPackingCore

open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.Kappa9CycleAndValleyUpgrades

/-! ## 1. Analytic Logarithm Lower Bound & Telescoping Packing Inequalities -/

/-- For every `t ≥ 0`, `2t / (2 + t) ≤ log(1 + t)`. -/
theorem two_mul_div_two_add_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    2 * t / (2 + t) ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun u => Real.log (1 + u) - 2 * u / (2 + u)
  have hcont : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn ?_
      intro u hu
      exact (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (Set.mem_Ici.mp hu)).ne'
    · refine ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
        (continuous_const.add continuous_id).continuousOn ?_
      intro u hu
      exact (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 2) (Set.mem_Ici.mp hu)).ne'
  have hderiv : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv f u := by
    intro u hu
    rw [interior_Ici] at hu
    have hu0 : (0 : ℝ) < u := hu
    have h1 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + u)⁻¹ * 1) u := by
      have hid := (hasDerivAt_id u).const_add (1 : ℝ)
      exact Real.hasDerivAt_log (by linarith : 1 + u ≠ 0) |>.comp u hid
    have h2 : HasDerivAt (fun x => 2 * x / (2 + x))
        ((2 * (2 + u) - 2 * u * 1) / (2 + u) ^ 2) u := by
      have hnum : HasDerivAt (fun x => 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun x => 2 + x) 1 u := by
        simpa using (hasDerivAt_id u).const_add (2 : ℝ)
      exact hnum.div hden (by linarith : 2 + u ≠ 0)
    have hdiff : HasDerivAt f ((1 + u)⁻¹ * 1 - (2 * (2 + u) - 2 * u * 1) / (2 + u) ^ 2) u :=
      h1.sub h2
    rw [hdiff.deriv]
    have heq : (1 + u)⁻¹ * 1 - (2 * (2 + u) - 2 * u * 1) / (2 + u) ^ 2 =
        u ^ 2 / ((1 + u) * (2 + u) ^ 2) := by
      field_simp [show (1 + u : ℝ) ≠ 0 by linarith, show (2 + u : ℝ) ≠ 0 by linarith]
      ring
    rw [heq]
    positivity
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun u hu => by
        rw [interior_Ici] at hu
        have hu0 : (0 : ℝ) < u := hu
        have h1 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + u)⁻¹ * 1) u :=
          (Real.hasDerivAt_log (by linarith)).comp u ((hasDerivAt_id u).const_add 1)
        have hnum : HasDerivAt (fun x => 2 * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        have hden : HasDerivAt (fun x => 2 + x) 1 u := by
          simpa using (hasDerivAt_id u).const_add (2 : ℝ)
        have h2 := hnum.div hden (by linarith : 2 + u ≠ 0)
        exact (h1.sub h2).differentiableAt.differentiableWithinAt)
      hderiv
  have hf0 : f 0 = 0 := by simp [f]
  have hle := hmono (by exact (le_rfl : (0 : ℝ) ≤ 0)) ht ht
  simp only [f] at hle
  norm_num at hle
  linarith

/-- Two-step gap of at least `6` for three strictly increasing odd integers coprime to `3`. -/
private lemma two_step_odd_coprime3_gap {a b c : ℕ}
    (ha : a % 2 = 1 ∧ a % 3 ≠ 0) (hb : b % 2 = 1 ∧ b % 3 ≠ 0) (hc : c % 2 = 1 ∧ c % 3 ≠ 0)
    (hab : a < b) (hbc : b < c) :
    a + 6 ≤ c := by
  have ha6 : a % 6 = 1 ∨ a % 6 = 5 := by omega
  have hb6 : b % 6 = 1 ∨ b % 6 = 5 := by omega
  have hc6 : c % 6 = 1 ∨ c % 6 = 5 := by omega
  omega

/-- Distinct strictly increasing odd integers coprime to `3` satisfy `x 0 + 3 * j ≤ x j + 1`. -/
theorem distinct_odd_coprime3_gap {m : ℕ} (x : Fin m → ℕ) (hmono : StrictMono x)
    (hodd : ∀ j : Fin m, x j % 2 = 1 ∧ x j % 3 ≠ 0) :
    ∀ j : Fin m, (h0 : 0 < m) → x ⟨0, h0⟩ + 3 * j.1 ≤ x j + 1 := by
  intro j h0
  have hgen : ∀ k : ℕ, (hk : k < m) → x ⟨0, h0⟩ + 3 * k ≤ x ⟨k, hk⟩ + 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      match k with
      | 0 => exact Nat.le_succ _
      | 1 =>
        have hx01 : x ⟨0, h0⟩ < x ⟨1, hk⟩ := hmono (Fin.mk_lt_mk.mpr (by decide))
        have h0o := (hodd ⟨0, h0⟩).1
        have h1o := (hodd ⟨1, hk⟩).1
        omega
      | r + 2 =>
        have hr_lt : r < m := by omega
        have hr1_lt : r + 1 < m := by omega
        have hih := ih r (by omega) hr_lt
        have h2 := two_step_odd_coprime3_gap (hodd ⟨r, hr_lt⟩) (hodd ⟨r + 1, hr1_lt⟩)
          (hodd ⟨r + 2, hk⟩)
          (hmono (Fin.mk_lt_mk.mpr (by omega)))
          (hmono (Fin.mk_lt_mk.mpr (by omega)))
        omega
  exact hgen j.1 j.2

/-- Core non-scale-invariant `c = 1` logarithmic packing bound on `m` distinct odd integers
coprime to `3` bounded below by `x_min ≥ 5`. -/
theorem distinct_odd_coprime3_log_packing {m x_min : ℕ} (hm : 1 ≤ m) (hxmin : 5 ≤ x_min)
    (x : Fin m → ℕ) (hmono : StrictMono x) (hodd : ∀ j : Fin m, x j % 2 = 1 ∧ x j % 3 ≠ 0)
    (hmin : ∀ j : Fin m, x_min ≤ x j) :
    ∑ j : Fin m, Real.log (1 + 1 / (3 * (x j : ℝ))) ≤
      (1 / 9 : ℝ) * Real.log (1 + 3 * (m : ℝ) / ((x_min : ℝ) - 3)) := by
  let a : ℕ → ℝ := fun j => ((x_min : ℝ) - 3) + 3 * (j : ℝ)
  have ha_pos : ∀ j : ℕ, 0 < a j := by
    intro j
    have : (5 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin
    have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    dsimp [a]; linarith
  have hterm : ∀ j : Fin m,
      Real.log (1 + 1 / (3 * (x j : ℝ))) ≤ (1 / 9 : ℝ) * (Real.log (a (j.1 + 1)) - Real.log (a j.1)) := by
    intro j
    have hj0 : 0 < m := hm
    have hgap : x_min + 3 * j.1 ≤ x j + 1 := by
      have := distinct_odd_coprime3_gap x hmono hodd j hj0
      have hx0 := hmin ⟨0, hj0⟩
      omega
    have hxj_pos : (0 : ℝ) < (x j : ℝ) := by
      have : 5 ≤ x j := le_trans hxmin (hmin j)
      have : (0 : ℝ) < (x j : ℝ) := by exact_mod_cast (by omega : 0 < x j)
      exact this
    have hlog_le : Real.log (1 + 1 / (3 * (x j : ℝ))) ≤ 1 / (3 * (x j : ℝ)) := by
      have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (x j : ℝ)))
      linarith
    have hgapR : (x_min : ℝ) + 3 * (j.1 : ℝ) - 1 ≤ (x j : ℝ) := by
      have : (x_min : ℝ) + 3 * (j.1 : ℝ) ≤ (x j : ℝ) + 1 := by exact_mod_cast hgap
      linarith
    have ha_diff : a (j.1 + 1) = a j.1 + 3 := by
      dsimp [a]; push_cast; ring
    have ha_div : Real.log (a (j.1 + 1)) - Real.log (a j.1) = Real.log (1 + 3 / a j.1) := by
      rw [← Real.log_div (ha_pos (j.1 + 1)).ne' (ha_pos j.1).ne', ha_diff,
        show (a j.1 + 3) / a j.1 = 1 + 3 / a j.1 by field_simp [(ha_pos j.1).ne']]
    have hquad := @two_mul_div_two_add_le_log_one_add (3 / a j.1) (div_nonneg (by norm_num) (ha_pos j.1).le)
    have hlin_low : (1 / (3 * (x j : ℝ))) ≤ (1 / 9 : ℝ) * (2 * (3 / a j.1) / (2 + 3 / a j.1)) := by
      have ha0 : a j.1 ≠ 0 := (ha_pos j.1).ne'
      have h2a0 : 2 + 3 / a j.1 ≠ 0 := by
        have := ha_pos j.1
        positivity
      have hsimp : (1 / 9 : ℝ) * (2 * (3 / a j.1) / (2 + 3 / a j.1)) =
          1 / (3 * ((x_min : ℝ) + 3 * (j.1 : ℝ) - 3 / 2)) := by
        have hden0 : (x_min : ℝ) + 3 * (j.1 : ℝ) - 3 / 2 ≠ 0 := by
          have : (5 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin
          have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
          linarith
        field_simp [ha0, h2a0, hden0]
        dsimp [a]
        ring
      rw [hsimp]
      refine one_div_le_one_div_of_le (by
        have : (5 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin
        have hjR : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
        linarith) (by linarith)
    rw [ha_div]
    exact hlog_le.trans (hlin_low.trans (mul_le_mul_of_nonneg_left hquad (by norm_num)))
  have hsum_fin : ∑ j : Fin m, Real.log (1 + 1 / (3 * (x j : ℝ))) ≤
      (1 / 9 : ℝ) * ∑ j ∈ Finset.range m, (Real.log (a (j + 1)) - Real.log (a j)) := by
    have hs : ∑ j : Fin m, Real.log (1 + 1 / (3 * (x j : ℝ))) ≤
        ∑ j : Fin m, (1 / 9 : ℝ) * (Real.log (a (j.1 + 1)) - Real.log (a j.1)) :=
      Finset.sum_le_sum fun j _ => hterm j
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.log (a (j + 1)) - Real.log (a j))] at hs
    exact hs
  have htel : ∑ j ∈ Finset.range m, (Real.log (a (j + 1)) - Real.log (a j)) =
      Real.log (a m) - Real.log (a 0) :=
    Finset.sum_range_sub (fun j => Real.log (a j)) m
  have hfinal : Real.log (a m) - Real.log (a 0) = Real.log (1 + 3 * (m : ℝ) / ((x_min : ℝ) - 3)) := by
    rw [← Real.log_div (ha_pos m).ne' (ha_pos 0).ne']
    congr 1
    dsimp [a]
    have hx3 : (x_min : ℝ) - 3 ≠ 0 := by
      have : (5 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin
      linarith
    field_simp [hx3]
    ring
  rw [htel, hfinal] at hsum_fin
  exact hsum_fin

/-- Lifting a setwise sum over sorted elements matches any injective enumeration of a cycle. -/
theorem distinct_odd_coprime3_inj_log_packing {m x_min : ℕ} (hm : 1 ≤ m) (hxmin : 5 ≤ x_min)
    (x : Fin m → ℕ) (hinj : Function.Injective x)
    (hodd : ∀ j : Fin m, x j % 2 = 1 ∧ x j % 3 ≠ 0) (hmin : ∀ j : Fin m, x_min ≤ x j) :
    ∑ t : Fin m, Real.log (1 + 1 / (3 * (x t : ℝ))) ≤
      (1 / 9 : ℝ) * Real.log (1 + 3 * (m : ℝ) / ((x_min : ℝ) - 3)) := by
  let s : Finset ℕ := Finset.univ.image x
  have hcard : s.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let e : Fin m ↪o ℕ := s.orderEmbOfFin hcard
  have hsum_eq : ∑ t : Fin m, Real.log (1 + 1 / (3 * (x t : ℝ))) =
      ∑ j : Fin m, Real.log (1 + 1 / (3 * (e j : ℝ))) := by
    have hs1 : ∑ t : Fin m, Real.log (1 + 1 / (3 * (x t : ℝ))) =
        ∑ y ∈ s, Real.log (1 + 1 / (3 * (y : ℝ))) := by
      dsimp [s]
      exact (Finset.sum_image (f := fun y : ℕ => Real.log (1 + 1 / (3 * (y : ℝ))))
        (fun a _ b _ hab => hinj hab)).symm
    have himg : Finset.univ.image e = s :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun j _ => Finset.orderEmbOfFin_mem s hcard j)
        (by rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin, hcard])
    have hs2 : ∑ j : Fin m, Real.log (1 + 1 / (3 * (e j : ℝ))) =
        ∑ y ∈ s, Real.log (1 + 1 / (3 * (y : ℝ))) := by
      rw [← himg]
      exact (Finset.sum_image (f := fun y : ℕ => Real.log (1 + 1 / (3 * (y : ℝ))))
        (fun a _ b _ hab => e.injective hab)).symm
    exact hs1.trans hs2.symm
  have he_mem : ∀ j : Fin m, e j ∈ s := fun j => Finset.orderEmbOfFin_mem s hcard j
  have he_odd : ∀ j : Fin m, e j % 2 = 1 ∧ e j % 3 ≠ 0 := by
    intro j
    rcases Finset.mem_image.mp (he_mem j) with ⟨t, _, hteq⟩
    rw [← hteq]; exact hodd t
  have he_min : ∀ j : Fin m, x_min ≤ e j := by
    intro j
    rcases Finset.mem_image.mp (he_mem j) with ⟨t, _, hteq⟩
    rw [← hteq]; exact hmin t
  rw [hsum_eq]
  exact distinct_odd_coprime3_log_packing hm hxmin e e.strictMono he_odd he_min

/-! ## 2. Syracuse Cycle Product Identity & `x_min`-Free Packing Ceiling -/

/-- Exact product identity across an affine `3x + c` Syracuse cycle of `m ≥ 1` steps:
`2^S * ∏ x_t = ∏ (3 x_t + c)` where `S = ∑ a_t`. -/
theorem syracuse_cycle_product_identity {m c : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩ = 3 * x t + c) :
    2 ^ (∑ t : Fin m, a t) * (∏ t : Fin m, x t) = ∏ t : Fin m, (3 * x t + c) := by
  let shift : Equiv.Perm (Fin m) :=
    { toFun := fun t => ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩
      invFun := fun t => ⟨(t.1 + m - 1) % m, Nat.mod_lt _ hm⟩
      left_inv := fun t => by
        ext
        have hlt : t.1 < m := t.2
        by_cases htop : t.1 + 1 = m
        · have hm1 : m - 1 < m := by omega
          simp [htop, Nat.mod_eq_of_lt hm1]; omega
        · have hlt1 : t.1 + 1 < m := by omega
          dsimp
          rw [Nat.mod_eq_of_lt hlt1, show t.1 + 1 + m - 1 = m + t.1 by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      right_inv := fun t => by
        ext
        have hlt : t.1 < m := t.2
        by_cases hz : t.1 = 0
        · have hm1 : m - 1 < m := by omega
          dsimp
          rw [hz, Nat.zero_add, Nat.mod_eq_of_lt hm1, show m - 1 + 1 = m by omega, Nat.mod_self]
        · have hm1 : t.1 - 1 < m := by omega
          dsimp
          rw [show t.1 + m - 1 = (t.1 - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hm1, show t.1 - 1 + 1 = t.1 by omega, Nat.mod_eq_of_lt hlt] }
  have hprod_eq : (∏ t : Fin m, x (shift t)) = ∏ t : Fin m, x t :=
    Fintype.prod_equiv shift (fun t => x (shift t)) x (fun _ => rfl)
  have hmul : ∏ t : Fin m, (2 ^ (a t) * x (shift t)) = ∏ t : Fin m, (3 * x t + c) :=
    Finset.prod_congr rfl fun t _ => hstep t
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hprod_eq] at hmul
  exact hmul

/-- Logarithmic form for `c = 1`: `S * log 2 - m * log 3 = ∑_t log(1 + 1 / (3 x_t))`. -/
theorem syracuse_c1_log_identity {m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (hx : ∀ t : Fin m, 1 ≤ x t)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩ = 3 * x t + 1) :
    ((∑ t : Fin m, a t : ℕ) : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 =
      ∑ t : Fin m, Real.log (1 + 1 / (3 * (x t : ℝ))) := by
  have hprod := syracuse_cycle_product_identity hm x a hstep
  have hprodR : (2 : ℝ) ^ (∑ t : Fin m, a t) * ∏ t : Fin m, (x t : ℝ) =
      ∏ t : Fin m, (3 * (x t : ℝ) + 1) := by exact_mod_cast hprod
  have hxpos : ∀ t : Fin m, (0 : ℝ) < (x t : ℝ) := fun t => by exact_mod_cast (hx t)
  have hlhs_pos : 0 < ∏ t : Fin m, (x t : ℝ) := Finset.prod_pos fun t _ => hxpos t
  have hdiv : (2 : ℝ) ^ (∑ t : Fin m, a t) / (3 : ℝ) ^ m =
      ∏ t : Fin m, (1 + 1 / (3 * (x t : ℝ))) := by
    have hsplit : (∏ t : Fin m, (3 * (x t : ℝ) + 1)) =
        (3 : ℝ) ^ m * (∏ t : Fin m, (x t : ℝ)) * ∏ t : Fin m, (1 + 1 / (3 * (x t : ℝ))) := by
      have hterm : ∀ t : Fin m, 3 * (x t : ℝ) + 1 =
          3 * (x t : ℝ) * (1 + 1 / (3 * (x t : ℝ))) := fun t => by
        field_simp [(hxpos t).ne']
      calc ∏ t : Fin m, (3 * (x t : ℝ) + 1)
          = ∏ t : Fin m, ((3 * (x t : ℝ)) * (1 + 1 / (3 * (x t : ℝ)))) :=
            Finset.prod_congr rfl fun t _ => hterm t
        _ = (∏ t : Fin m, (3 * (x t : ℝ))) * ∏ t : Fin m, (1 + 1 / (3 * (x t : ℝ))) :=
            Finset.prod_mul_distrib
        _ = (∏ _t : Fin m, (3 : ℝ)) * (∏ t : Fin m, (x t : ℝ)) *
              ∏ t : Fin m, (1 + 1 / (3 * (x t : ℝ))) := by
            rw [Finset.prod_mul_distrib (f := fun _ : Fin m => (3 : ℝ)) (g := fun t : Fin m => (x t : ℝ))]
        _ = (3 : ℝ) ^ m * (∏ t : Fin m, (x t : ℝ)) * ∏ t : Fin m, (1 + 1 / (3 * (x t : ℝ))) := by
            simp [Finset.prod_const]
    have hmul : (2 : ℝ) ^ (∑ t : Fin m, a t) * ∏ t : Fin m, (x t : ℝ) =
        (3 : ℝ) ^ m * (∏ t : Fin m, (1 + 1 / (3 * (x t : ℝ)))) * ∏ t : Fin m, (x t : ℝ) := by
      calc (2 : ℝ) ^ (∑ t : Fin m, a t) * ∏ t : Fin m, (x t : ℝ)
          = (3 : ℝ) ^ m * (∏ t : Fin m, (x t : ℝ)) * ∏ t : Fin m, (1 + 1 / (3 * (x t : ℝ))) :=
            hprodR.trans hsplit
        _ = (3 : ℝ) ^ m * (∏ t : Fin m, (1 + 1 / (3 * (x t : ℝ)))) * ∏ t : Fin m, (x t : ℝ) := by ring
    have hcancel := mul_right_cancel₀ hlhs_pos.ne' hmul
    rw [hcancel, mul_div_cancel_left₀ _ (pow_pos (by norm_num : (0 : ℝ) < 3) m).ne']
  have hlog := congrArg Real.log hdiv
  rw [Real.log_div (pow_pos (by norm_num) _).ne' (pow_pos (by norm_num) _).ne',
    Real.log_pow, Real.log_pow, Real.log_prod (fun t _ => by have := hxpos t; positivity)] at hlog
  exact hlog

/-- Non-scale-invariant `c = 1` polynomial-ratio ceiling (`x_min`-free for `x_min ≥ 5`):
`2^S ≤ 3^m (1 + 3m / 2)^(1/9)`. -/
theorem distinct_odd_coprime3_xmin_free_ceiling {m x_min : ℕ} (hm : 1 ≤ m) (hxmin : 5 ≤ x_min)
    (x a : Fin m → ℕ) (hinj : Function.Injective x)
    (hodd : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0) (hmin : ∀ t : Fin m, x_min ≤ x t)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩ = 3 * x t + 1) :
    (2 : ℝ) ^ (∑ t : Fin m, a t) ≤
      (3 : ℝ) ^ m * (1 + 3 * (m : ℝ) / 2) ^ ((1 : ℝ) / 9) := by
  let S := ∑ t : Fin m, a t
  have hx1 : ∀ t : Fin m, 1 ≤ x t := fun t => by have := hmin t; omega
  have hlog_id := syracuse_c1_log_identity hm x a hx1 hstep
  have hpack := distinct_odd_coprime3_inj_log_packing hm hxmin x hinj hodd hmin
  have hxminR : (2 : ℝ) ≤ (x_min : ℝ) - 3 := by
    have : (5 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin
    linarith
  have hlog_free : (1 / 9 : ℝ) * Real.log (1 + 3 * (m : ℝ) / ((x_min : ℝ) - 3)) ≤
      (1 / 9 : ℝ) * Real.log (1 + 3 * (m : ℝ) / 2) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
    gcongr
  have hlog_bd : Real.log ((2 : ℝ) ^ S / (3 : ℝ) ^ m) ≤
      Real.log ((1 + 3 * (m : ℝ) / 2) ^ ((1 : ℝ) / 9)) := by
    rw [Real.log_div (pow_pos (by norm_num) S).ne' (pow_pos (by norm_num) m).ne',
      Real.log_pow, Real.log_pow, Real.log_rpow (by positivity)]
    linarith
  have hdiv_le : (2 : ℝ) ^ S / (3 : ℝ) ^ m ≤ (1 + 3 * (m : ℝ) / 2) ^ ((1 : ℝ) / 9) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_bd
  simpa only [mul_comm ((3 : ℝ) ^ m) _] using (div_le_iff₀ (pow_pos (by norm_num) m)).mp hdiv_le

/-! ## 3. `Novel N17`: `2`-Adic Valuation-Stratified Distinctness Packing -/

private lemma val_step_two_pow_dvd {k u v : ℕ} (hk : 1 ≤ k) (huv : u < v)
    (hu : (3 * u + 1) % 2 ^ (k + 1) = 2 ^ k) (hv : (3 * v + 1) % 2 ^ (k + 1) = 2 ^ k) :
    2 ^ (k + 1) ∣ (v - u) := by
  have h3dvd : 2 ^ (k + 1) ∣ 3 * (v - u) := by
    have hq_le : (3 * u + 1) / 2 ^ (k + 1) ≤ (3 * v + 1) / 2 ^ (k + 1) :=
      Nat.div_le_div_right (by omega)
    have hu_eq : 3 * u + 1 = 2 ^ (k + 1) * ((3 * u + 1) / 2 ^ (k + 1)) + 2 ^ k := by
      rw [← hu]; exact (Nat.div_add_mod (3 * u + 1) (2 ^ (k + 1))).symm
    have hv_eq : 3 * v + 1 = 2 ^ (k + 1) * ((3 * v + 1) / 2 ^ (k + 1)) + 2 ^ k := by
      rw [← hv]; exact (Nat.div_add_mod (3 * v + 1) (2 ^ (k + 1))).symm
    have hdiff : 3 * (v - u) = 2 ^ (k + 1) * ((3 * v + 1) / 2 ^ (k + 1) - (3 * u + 1) / 2 ^ (k + 1)) := by
      rw [Nat.mul_sub_left_distrib 3 v u, Nat.mul_sub_left_distrib (2 ^ (k + 1))]
      omega
    rw [hdiff]; exact dvd_mul_right _ _
  have hcop : Nat.Coprime (2 ^ (k + 1)) 3 :=
    (Nat.coprime_pow_left_iff (by omega) 2 3).mpr (by decide)
  exact hcop.dvd_of_dvd_mul_left h3dvd

private lemma two_step_val_stratified_gap {k a b c : ℕ} (hk : 1 ≤ k)
    (ha3 : a % 3 ≠ 0) (hb3 : b % 3 ≠ 0) (hc3 : c % 3 ≠ 0)
    (hab : a < b) (hbc : b < c)
    (ha : (3 * a + 1) % 2 ^ (k + 1) = 2 ^ k)
    (hb : (3 * b + 1) % 2 ^ (k + 1) = 2 ^ k)
    (hc : (3 * c + 1) % 2 ^ (k + 1) = 2 ^ k) :
    a + 3 * 2 ^ (k + 1) ≤ c := by
  obtain ⟨d1, hd1⟩ := val_step_two_pow_dvd hk hab ha hb
  obtain ⟨d2, hd2⟩ := val_step_two_pow_dvd hk hbc hb hc
  have hd1_pos : 1 ≤ d1 := by
    by_contra h0
    have hdz : d1 = 0 := by omega
    rw [hdz, mul_zero] at hd1; omega
  have hd2_pos : 1 ≤ d2 := by
    by_contra h0
    have hdz : d2 = 0 := by omega
    rw [hdz, mul_zero] at hd2; omega
  have hsum_ge : 3 ≤ d1 + d2 := by
    by_contra hlt
    have h11 : d1 = 1 ∧ d2 = 1 := by omega
    have hb_eq : b = a + 2 ^ (k + 1) := by rw [h11.1, mul_one] at hd1; omega
    have hc_eq : c = a + 2 * 2 ^ (k + 1) := by rw [h11.2, mul_one] at hd2; omega
    have h2mod3 : (2 ^ (k + 1)) % 3 = 1 ∨ (2 ^ (k + 1)) % 3 = 2 := by
      have hndvd : ¬ 3 ∣ 2 ^ (k + 1) := fun hd => by
        have h := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
        omega
      omega
    have hbm : b % 3 = (a % 3 + 2 ^ (k + 1) % 3) % 3 := by rw [hb_eq, Nat.add_mod]
    have hcm : c % 3 = (a % 3 + (2 * 2 ^ (k + 1)) % 3) % 3 := by rw [hc_eq, Nat.add_mod]
    have h2m : (2 * 2 ^ (k + 1)) % 3 = (2 * (2 ^ (k + 1) % 3)) % 3 := by rw [Nat.mul_mod]
    omega
  have hc_eq : c = a + (d1 + d2) * 2 ^ (k + 1) := by
    calc c = b + 2 ^ (k + 1) * d2 := by omega
      _ = a + 2 ^ (k + 1) * d1 + 2 ^ (k + 1) * d2 := by omega
      _ = a + (d1 + d2) * 2 ^ (k + 1) := by ring
  nlinarith

/-- `Novel N17`: `2`-adic valuation-stratified gap inside the level set `v₂(3y + 1) = k`:
`y 0 + 3 * 2^k * j ≤ y j + 2^k`. -/
theorem valuation_stratified_gap {k m_k : ℕ} (hk : 1 ≤ k) (y : Fin m_k → ℕ)
    (hmono : StrictMono y) (hy3 : ∀ j : Fin m_k, y j % 3 ≠ 0)
    (hval : ∀ j : Fin m_k, (3 * y j + 1) % 2 ^ (k + 1) = 2 ^ k) :
    ∀ j : Fin m_k, (h0 : 0 < m_k) → y ⟨0, h0⟩ + 3 * 2 ^ k * j.1 ≤ y j + 2 ^ k := by
  intro j h0
  have hgen : ∀ r : ℕ, (hr : r < m_k) → y ⟨0, h0⟩ + 3 * 2 ^ k * r ≤ y ⟨r, hr⟩ + 2 ^ k := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      match r with
      | 0 => exact Nat.le_add_right _ _
      | 1 =>
        have h01 : y ⟨0, h0⟩ < y ⟨1, hr⟩ := hmono (Fin.mk_lt_mk.mpr (by decide))
        obtain ⟨d, hd⟩ := val_step_two_pow_dvd hk h01 (hval ⟨0, h0⟩) (hval ⟨1, hr⟩)
        have hdpos : 1 ≤ d := by
          by_contra h0d
          have hdz : d = 0 := by omega
          rw [hdz, mul_zero] at hd; omega
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        have hsub : y ⟨1, hr⟩ = y ⟨0, h0⟩ + 2 ^ (k + 1) * d := by omega
        nlinarith
      | s + 2 =>
        have hs_lt : s < m_k := by omega
        have hs1_lt : s + 1 < m_k := by omega
        have hih := ih s (by omega) hs_lt
        have h2 := two_step_val_stratified_gap hk (hy3 ⟨s, hs_lt⟩) (hy3 ⟨s + 1, hs1_lt⟩)
          (hy3 ⟨s + 2, hr⟩)
          (hmono (Fin.mk_lt_mk.mpr (by omega)))
          (hmono (Fin.mk_lt_mk.mpr (by omega)))
          (hval ⟨s, hs_lt⟩) (hval ⟨s + 1, hs1_lt⟩) (hval ⟨s + 2, hr⟩)
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        nlinarith
  exact hgen j.1 j.2

/-- **`Novel N17` (`2`-Adic Valuation-Stratified Distinctness Packing):**
within a single valuation stratum `v₂(3y + 1) = k ≥ 1`, the logarithmic defect drops exponentially
to `1 / (9 · 2^k)`. -/
theorem valuation_stratified_log_packing {k m_k x_min : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m_k) (hxmin : 1 ≤ x_min)
    (y : Fin m_k → ℕ) (hmono : StrictMono y) (hy3 : ∀ j : Fin m_k, y j % 3 ≠ 0)
    (hval : ∀ j : Fin m_k, (3 * y j + 1) % 2 ^ (k + 1) = 2 ^ k)
    (hmin : ∀ j : Fin m_k, x_min ≤ y j) :
    ∑ j : Fin m_k, Real.log (1 + 1 / (3 * (y j : ℝ))) ≤
      Real.log (1 + 1 / (3 * (x_min : ℝ))) +
        (1 / (9 * (2 : ℝ) ^ k)) *
          Real.log (1 + 3 * (2 : ℝ) ^ k * ((m_k - 1 : ℕ) : ℝ) / ((x_min : ℝ) + (2 : ℝ) ^ (k - 1))) := by
  let U : ℝ := (2 : ℝ) ^ k
  have hUpos : 0 < U := by positivity
  let b₀ : ℝ := (x_min : ℝ) + (2 : ℝ) ^ (k - 1)
  have hb₀pos : 0 < b₀ := by
    have : (1 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin
    dsimp [b₀]; positivity
  let a : ℕ → ℝ := fun t => b₀ + 3 * U * (t : ℝ)
  have ha_pos : ∀ t : ℕ, 0 < a t := fun t => by
    dsimp [a]; have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t; positivity
  have hhead_le : Real.log (1 + 1 / (3 * (y ⟨0, hm⟩ : ℝ))) ≤
      Real.log (1 + 1 / (3 * (x_min : ℝ))) := by
    have h0 := hmin ⟨0, hm⟩
    have hxR : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hxmin
    have hy0R : (x_min : ℝ) ≤ (y ⟨0, hm⟩ : ℝ) := by exact_mod_cast h0
    exact Real.log_le_log (by positivity) (by gcongr)
  have hsplit : m_k = 1 + (m_k - 1) := by omega
  let e : Fin (1 + (m_k - 1)) ≃ Fin m_k := finCongr hsplit.symm
  have heq1 : ∑ j : Fin m_k, Real.log (1 + 1 / (3 * (y j : ℝ))) =
      Real.log (1 + 1 / (3 * (y ⟨0, hm⟩ : ℝ))) +
        ∑ t : Fin (m_k - 1), Real.log (1 + 1 / (3 * (y ⟨t.1 + 1, by omega⟩ : ℝ))) := by
    rw [← Fintype.sum_equiv e (fun u => Real.log (1 + 1 / (3 * (y (e u) : ℝ))))
      (fun j => Real.log (1 + 1 / (3 * (y j : ℝ)))) (fun _ => rfl), Fin.sum_univ_add]
    congr 1
    · rw [Fin.sum_univ_one, show e (Fin.castAdd (m_k - 1) 0) = ⟨0, hm⟩ by ext; rfl]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have he_val : e (Fin.natAdd 1 t) = ⟨t.1 + 1, by omega⟩ := by
        ext; dsimp [e]; omega
      rw [he_val]
  have htail_fin : ∑ t : Fin (m_k - 1), Real.log (1 + 1 / (3 * (y ⟨t.1 + 1, by omega⟩ : ℝ))) ≤
      (1 / (9 * U)) * Real.log (1 + 3 * U * ((m_k - 1 : ℕ) : ℝ) / b₀) := by
    have hterm : ∀ t : Fin (m_k - 1),
        Real.log (1 + 1 / (3 * (y ⟨t.1 + 1, by omega⟩ : ℝ))) ≤
          (1 / (9 * U)) * (Real.log (a (t.1 + 1)) - Real.log (a t.1)) := by
      intro t
      have ht_lt : t.1 + 1 < m_k := by omega
      have hgap := valuation_stratified_gap hk y hmono hy3 hval ⟨t.1 + 1, ht_lt⟩ hm
      dsimp only at hgap
      have hy0 := hmin ⟨0, hm⟩
      have hy_pos : (0 : ℝ) < (y ⟨t.1 + 1, ht_lt⟩ : ℝ) := by
        have := hmin ⟨t.1 + 1, ht_lt⟩; exact_mod_cast (by omega : 0 < y ⟨t.1 + 1, ht_lt⟩)
      have hlog_le : Real.log (1 + 1 / (3 * (y ⟨t.1 + 1, ht_lt⟩ : ℝ))) ≤
          1 / (3 * (y ⟨t.1 + 1, ht_lt⟩ : ℝ)) := by
        have hle := Real.log_le_sub_one_of_pos
          (by positivity : (0 : ℝ) < 1 + 1 / (3 * (y ⟨t.1 + 1, ht_lt⟩ : ℝ)))
        linarith
      have hgapR : (x_min : ℝ) + 3 * U * ((t.1 : ℝ) + 1) - U ≤ (y ⟨t.1 + 1, ht_lt⟩ : ℝ) := by
        have hnat : x_min + 3 * 2 ^ k * (t.1 + 1) ≤ y ⟨t.1 + 1, ht_lt⟩ + 2 ^ k := by omega
        have hR : (x_min : ℝ) + 3 * U * ((t.1 : ℝ) + 1) ≤ (y ⟨t.1 + 1, ht_lt⟩ : ℝ) + U := by
          dsimp [U]; exact_mod_cast hnat
        linarith
      have ha_diff : a (t.1 + 1) = a t.1 + 3 * U := by dsimp [a]; push_cast; ring
      have ha_div : Real.log (a (t.1 + 1)) - Real.log (a t.1) = Real.log (1 + 3 * U / a t.1) := by
        rw [← Real.log_div (ha_pos (t.1 + 1)).ne' (ha_pos t.1).ne', ha_diff,
          show (a t.1 + 3 * U) / a t.1 = 1 + 3 * U / a t.1 by field_simp [(ha_pos t.1).ne']]
      have hquad := @two_mul_div_two_add_le_log_one_add (3 * U / a t.1)
        (div_nonneg (by positivity) (ha_pos t.1).le)
      have h2k : (2 : ℝ) * (2 : ℝ) ^ (k - 1) = U := by
        dsimp [U]; rw [← pow_succ', show (k - 1) + 1 = k by omega]
      have hlin_low : 1 / (3 * (y ⟨t.1 + 1, ht_lt⟩ : ℝ)) ≤
          (1 / (9 * U)) * (2 * (3 * U / a t.1) / (2 + 3 * U / a t.1)) := by
        have ha0 : a t.1 ≠ 0 := (ha_pos t.1).ne'
        have h2a0 : 2 + 3 * U / a t.1 ≠ 0 := by have := ha_pos t.1; positivity
        have hden0 : b₀ + 3 * U * (t.1 : ℝ) + (3 / 2) * U ≠ 0 := by positivity
        have heq_sub : 2 * (3 * U / a t.1) / (2 + 3 * U / a t.1) =
            3 * U / (b₀ + 3 * U * (t.1 : ℝ) + (3 / 2) * U) := by
          rw [div_eq_div_iff h2a0 hden0]
          field_simp [ha0]
          dsimp [a]
        have hsimp : (1 / (9 * U)) * (2 * (3 * U / a t.1) / (2 + 3 * U / a t.1)) =
            1 / (3 * (b₀ + 3 * U * (t.1 : ℝ) + (3 / 2) * U)) := by
          rw [heq_sub]
          field_simp [hUpos.ne', hden0]
          norm_num
        rw [hsimp]
        have hden_le : b₀ + 3 * U * (t.1 : ℝ) + (3 / 2) * U ≤ (y ⟨t.1 + 1, ht_lt⟩ : ℝ) := by
          dsimp [b₀]; linarith
        refine one_div_le_one_div_of_le (by positivity) (by linarith)
      rw [ha_div]
      exact hlog_le.trans (hlin_low.trans (mul_le_mul_of_nonneg_left hquad (by positivity)))
    have hs1 : ∑ t : Fin (m_k - 1), Real.log (1 + 1 / (3 * (y ⟨t.1 + 1, by omega⟩ : ℝ))) ≤
        ∑ t : Fin (m_k - 1), (1 / (9 * U)) * (Real.log (a (t.1 + 1)) - Real.log (a t.1)) :=
      Finset.sum_le_sum fun t _ => hterm t
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun t : ℕ => Real.log (a (t + 1)) - Real.log (a t)),
      Finset.sum_range_sub (fun t => Real.log (a t)) (m_k - 1)] at hs1
    have hlog_final : Real.log (a (m_k - 1)) - Real.log (a 0) =
        Real.log (1 + 3 * U * ((m_k - 1 : ℕ) : ℝ) / b₀) := by
      rw [← Real.log_div (ha_pos (m_k - 1)).ne' (ha_pos 0).ne']
      congr 1; dsimp [a]; field_simp [hb₀pos.ne']; ring
    rw [hlog_final] at hs1
    exact hs1
  rw [heq1]
  linarith

/-! ## 4. Primitive `F2` (`c ∣ D`), `c = 7` Violation Witness, & Campaign 22 `κ = 9` Lock -/

/-- For any primitive `3x + c` cycle satisfying `(2^S - 3^m) x₀ = c * C` with `Nat.Coprime c x₀`,
necessarily `c ∣ (2^S - 3^m)`. -/
theorem primitive_affine_cycle_c_dvd_D {x₀ c C D : ℕ}
    (hcyc : D * x₀ = c * C) (hcop : Nat.Coprime c x₀) :
    c ∣ D :=
  hcop.dvd_of_dvd_mul_right ⟨C, hcyc⟩

/-- Concrete `F2` (`c = 7`, `x = {5, 11}`, `m = 2`, `S = 4`) refutation witness showing that
`F2` satisfies `(3x + 7)` cycle Closure (`7 ∣ 2^4 - 3^2`) yet strictly violates the `c = 1`
distinct-odd `x_min`-free packing ceiling `2^4 ≤ 3^2 (1 + 3·2/2)^{1/9}`. -/
theorem foil_f2_c7_violates_c1_packing :
    let x : Fin 2 → ℕ := ![5, 11]
    let a : Fin 2 → ℕ := ![1, 3]
    (∀ t : Fin 2, 2 ^ (a t) * x ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ = 3 * x t + 7) ∧
      (7 ∣ (2 ^ (∑ t : Fin 2, a t) - 3 ^ 2)) ∧
      ((3 : ℝ) ^ 2 * (1 + 3 * (2 : ℝ) / 2) ^ ((1 : ℝ) / 9) < (2 : ℝ) ^ (∑ t : Fin 2, a t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t; fin_cases t <;> decide
  · decide
  · have hsum : (∑ t : Fin 2, (![1, 3] : Fin 2 → ℕ) t) = 4 := by decide
    rw [hsum]
    have hpow : (((3 : ℝ) ^ 2 * (1 + 3 * (2 : ℝ) / 2) ^ ((1 : ℝ) / 9)) ^ 9) < ((2 : ℝ) ^ 4) ^ 9 := by
      have hr9 : ((1 + 3 * (2 : ℝ) / 2) ^ ((1 : ℝ) / 9)) ^ (9 : ℕ) = 4 := by
        rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [mul_pow, hr9]
      norm_num
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 9 ≠ 0)).mp hpow

/-- **Campaign 22 `κ = 9` + Distinctness Packing Coupled Lock:**
every minimal nontrivial `3x + 1` shortcut cycle (`iterShortcut S x_min = x_min`, `5 ≤ x_min`,
with `m ≥ 1` distinct odd iterates) simultaneously satisfies the Campaign 22 Baker/Pade ceiling
`x_min ≤ (C₉ / 3) S^10` and the `c = 1` distinct-odd packing ceiling `2^S ≤ 3^m (1 + 3m/2)^{1/9}`. -/
theorem shortcut_cycle_kappa9_and_packing_lock :
    (∃ C₉ : ℝ, 0 < C₉ ∧ ∀ (S x_min : ℕ), 1 ≤ S → 1 ≤ x_min →
      iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        (x_min : ℝ) ≤ (C₉ / 3) * (S : ℝ) ^ (10 : ℝ)) ∧
    (∀ {m x_min : ℕ} (hm : 1 ≤ m), 5 ≤ x_min →
      ∀ (x a : Fin m → ℕ), Function.Injective x →
        (∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0) →
        (∀ t : Fin m, x_min ≤ x t) →
        (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩ = 3 * x t + 1) →
        (2 : ℝ) ^ (∑ t : Fin m, a t) ≤
          (3 : ℝ) ^ m * (1 + 3 * (m : ℝ) / 2) ^ ((1 : ℝ) / 9)) :=
  ⟨shortcut_cycle_kappa9_unconditional_min_cap.1,
    fun hm hxmin x a hinj hodd hmin hstep =>
      distinct_odd_coprime3_xmin_free_ceiling hm hxmin x a hinj hodd hmin hstep⟩

end CollatzAnalytic.CycleDistinctnessPackingCore

-- APAF Bioinformatics | CycleDistinctnessPackingCore.lean | Approved | 2026-12-10
