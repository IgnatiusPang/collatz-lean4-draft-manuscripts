/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PositiveBroxSteinerClosure
import CollatzAnalytic.MyhillPythagoreanSpread

/-!
# Stab #3 Side A: `(4/3) log |Γ|` Brox–Steiner Closure, Near-Linear Poly-Spread Descents & Narrow-Spread Myhill Clamp

Combines Brox–Steiner few-descents closure with archimedean Myhill spread bounds:

1. **`no_nontrivial_positive_cycle_descents_le_four_thirds_log` & `sieve2_71_no_nontrivial_positive_cycle_descents_le_five_thirds_log`:**
   Sharpens `PositiveBroxSteinerClosure` unconditionally from `(6 / 5) * log |oddPart|` (`1.20`)
   to `(4 / 3) * Real.log (oddPart C).card` (`1.333...`), and under `SieveFloor (2 ^ 71)`
   up to `(5 / 3) * Real.log (oddPart C).card` (`1.666...`).
2. **`validCircuits_odd_pow_le_max` & `positive_cycle_bounded_max_descents_lower_bound`:**
   For every valid circuit chain bounded by `M` (`2 ^ totalOddCircuits cs ≤ (M + 1) ^ cs.length`),
   forcing near-linear descents `|oddPart C| * log 2 ≤ |descentPart C| * log(M + 1)`, and
   on any polynomial-spread nontrivial cycle (`M ≤ P * x_min`) forcing
   `|oddPart C| * log 2 ≤ |descentPart C| * (log P + 147 + 15 * log |oddPart C|)`.
3. **`narrow_spread_four_forces_myhill_dissonance_le_two`:**
   Any trajectory bounded in `[x_min, 4 * x_min]` (`1 ≤ x_min`) must have bounded Myhill
   interval dissonance `spanWeight w k r₁ ≤ spanWeight w k r₂ + 2` for every `k` with `2 * k ≤ 3 * x_min`.
-/

namespace CollatzAnalytic.PolynomialSpreadBroxMyhill

open scoped BigOperators
open Real
open CollatzAnalytic.BroxFewDescentsCycles
open CollatzAnalytic.PositiveBroxSteinerClosure
open CollatzAnalytic.MyhillPythagoreanSpread

/-! ## 1. Sharpened `(4/3) log |Γ|` & `2^71`-Conditional `(5/3) log |Γ|` Positive Brox–Steiner Closure -/

private lemma exp_one_gt_163_div_60' : (163 / 60 : ℝ) < Real.exp 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 7
  have hrat : (163 / 60 : ℝ) < ∑ i ∈ Finset.range 7, (1 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hrat hsum

private lemma theta_lt_65_div_41' : Real.log 3 / Real.log 2 < (65 / 41 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog2]
  have h3_41 : (3 : ℕ) ^ 41 < 2 ^ 65 := by norm_num
  have hcast : ((3 ^ 41 : ℕ) : ℝ) < ((2 ^ 65 : ℕ) : ℝ) := Nat.cast_lt.mpr h3_41
  have hlog := Real.log_lt_log (Nat.cast_pos.mpr (by positivity)) hcast
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma theta_gt_79_div_50 : (79 / 50 : ℝ) < Real.log 3 / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog2]
  have h2_79 : (2 : ℕ) ^ 79 < 3 ^ 50 := by norm_num
  have hcast : ((2 ^ 79 : ℕ) : ℝ) < ((3 ^ 50 : ℕ) : ℝ) := Nat.cast_lt.mpr h2_79
  have hlog := Real.log_lt_log (Nat.cast_pos.mpr (by positivity)) hcast
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

set_option exponentiation.threshold 500 in
private lemma two_mul_log_theta_lt_13_div_14' :
    2 * Real.log (Real.log 3 / Real.log 2) < (13 / 14 : ℝ) := by
  have hθ_pos : 0 < Real.log 3 / Real.log 2 :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hlt1 : Real.log (Real.log 3 / Real.log 2) < Real.log (65 / 41 : ℝ) :=
    Real.log_lt_log hθ_pos theta_lt_65_div_41'
  have hpow28 : ((65 / 41 : ℝ) ^ 28) < ((163 / 60 : ℝ) ^ 13) := by norm_num
  have hexp13 : ((163 / 60 : ℝ) ^ 13) < Real.exp 13 := by
    have h := pow_lt_pow_left₀ exp_one_gt_163_div_60' (by positivity) (by decide : 13 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    simpa using h
  have hlog28 : Real.log (((65 / 41 : ℝ) ^ 28)) < 13 := by
    rw [Real.log_lt_iff_lt_exp (pow_pos (by norm_num) 28)]
    exact lt_trans hpow28 hexp13
  rw [Real.log_pow] at hlog28
  push_cast at hlog28
  linarith [hlt1]

private lemma log_ten_lt_24_div_10 : Real.log (10 : ℝ) < (24 / 10 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hpow := pow_lt_pow_left₀ exp_one_gt_163_div_60' (by positivity) (by decide : 12 ≠ 0)
  rw [← Real.exp_nat_mul] at hpow
  have h10 : ((10 : ℝ) ^ 5) < (163 / 60 : ℝ) ^ 12 := by norm_num
  have h12 : (10 : ℝ) ^ 5 < (Real.exp (24 / 10 : ℝ)) ^ 5 := by
    rw [← Real.exp_nat_mul]
    simpa [show (5 : ℝ) * (24 / 10) = 12 by norm_num] using lt_trans h10 hpow
  exact lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le h12

set_option exponentiation.threshold 500 in
/-- **Sharpened Unconditional Positive Brox–Steiner Bound (`δ(C) ≤ (4/3) log |Γ(C)|`):**
every positive `ℤ`-cycle `C` satisfying `(descentPart C).card ≤ (4 / 3) * Real.log (oddPart C).card`
is `{1, 2}`. -/
theorem no_nontrivial_positive_cycle_descents_le_four_thirds_log {C : Finset ℤ}
    (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (hdesc : ((descentPart C).card : ℝ) ≤ (4 / 3 : ℝ) * Real.log ((oddPart C).card : ℝ)) :
    C = ({1, 2} : Finset ℤ) := by
  by_contra hne12
  have h35 : 35 ≤ (descentPart C).card := by
    by_contra hle34
    exact hne12 (no_nontrivial_positive_cycle_descents_le_34 hC hpos (by omega))
  set δ : ℕ := (descentPart C).card
  set K : ℕ := (oddPart C).card
  have hK1 : 1 ≤ K := Finset.card_pos.mpr (oddPart_nonempty hC)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hlogK_ge : (105 / 4 : ℝ) ≤ Real.log (K : ℝ) := by
    have hδ35 : (35 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast h35
    linarith
  have hne_neg1 : C ≠ {-1} := by
    intro heq
    have hneg : (-1 : ℤ) ∈ C := by rw [heq]; decide
    have := hpos (-1) hneg
    omega
  obtain ⟨x₀, hx₀odd, hmin⟩ := exists_min_abs_mem_oddPart hC
  have hx₀ : x₀ ∈ C := oddPart_subset C hx₀odd
  have hkappa := min_abs_add_one_le_kappa14 hC hne_neg1 hx₀ hmin
  obtain ⟨hd1, hcirc⟩ := descent_circuit_bound hC hne_neg1 hx₀ hmin
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_gt1 : 1 < θ := lt_trans (by norm_num) theta_gt_79_div_50
  have hθ_pow : θ ^ (δ - 1) * θ ≤ (K : ℝ) ^ (13 / 21 : ℝ) := by
    have hpow_eq : θ ^ (δ - 1) * θ = θ ^ δ := by
      rw [← pow_succ, show δ - 1 + 1 = δ by omega]
    rw [hpow_eq, ← Real.rpow_natCast θ δ]
    have h1 : θ ^ (δ : ℝ) ≤ θ ^ ((4 / 3 : ℝ) * Real.log (K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hθ_gt1.le hdesc
    have h2 : θ ^ ((4 / 3 : ℝ) * Real.log (K : ℝ)) = (K : ℝ) ^ ((4 / 3 : ℝ) * Real.log θ) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hK_pos]
      congr 1; ring
    have h3 : (K : ℝ) ^ ((4 / 3 : ℝ) * Real.log θ) ≤ (K : ℝ) ^ (13 / 21 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith [two_mul_log_theta_lt_13_div_14'])
    exact le_trans h1 (le_trans (le_of_eq h2) h3)
  set u : ℝ := (K : ℝ) ^ (1 / 21 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hK_pos _
  have hu_ge : (17 / 5 : ℝ) ≤ u := by
    have hlog_u : (5 / 4 : ℝ) ≤ Real.log u := by
      dsimp [u]
      rw [Real.log_rpow hK_pos]
      linarith
    have hlog_175 : Real.log (17 / 5 : ℝ) < (5 / 4 : ℝ) := by
      have hexp5 : ((17 / 5 : ℝ) ^ 4) < Real.exp 5 := by
        have h1 : ((17 / 5 : ℝ) ^ 4) < (163 / 60 : ℝ) ^ 5 := by norm_num
        have h2 := pow_lt_pow_left₀ exp_one_gt_163_div_60' (by positivity) (by decide : 5 ≠ 0)
        rw [← Real.exp_nat_mul] at h2
        simpa using lt_trans h1 h2
      have h4 : (4 : ℝ) * Real.log (17 / 5 : ℝ) < 5 := by
        rw [show (4 : ℝ) * Real.log (17 / 5 : ℝ) = Real.log ((17 / 5 : ℝ) ^ 4) by
          rw [Real.log_pow]; norm_num]
        exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp5
      linarith
    have hlt_log : Real.log (17 / 5 : ℝ) < Real.log u := lt_of_lt_of_le hlog_175 hlog_u
    exact ((Real.log_lt_log_iff (by norm_num) hu_pos).mp hlt_log).le
  have hlogK_le_u : Real.log (K : ℝ) ≤ (105 / 17 : ℝ) * u + (21 / 4 : ℝ) := by
    have hlog_u : Real.log u = (1 / 21 : ℝ) * Real.log (K : ℝ) := by
      dsimp [u]; rw [Real.log_rpow hK_pos]
    have hdiv_log : Real.log (u / (17 / 5 : ℝ)) ≤ u / (17 / 5 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hu_pos.ne' (by norm_num)] at hdiv_log
    have hlog_175 : Real.log (17 / 5 : ℝ) < (5 / 4 : ℝ) := by
      have hexp5 : ((17 / 5 : ℝ) ^ 4) < Real.exp 5 := by
        have h1 : ((17 / 5 : ℝ) ^ 4) < (163 / 60 : ℝ) ^ 5 := by norm_num
        have h2 := pow_lt_pow_left₀ exp_one_gt_163_div_60' (by positivity) (by decide : 5 ≠ 0)
        rw [← Real.exp_nat_mul] at h2
        simpa using lt_trans h1 h2
      have h4 : (4 : ℝ) * Real.log (17 / 5 : ℝ) < 5 := by
        rw [show (4 : ℝ) * Real.log (17 / 5 : ℝ) = Real.log ((17 / 5 : ℝ) ^ 4) by
          rw [Real.log_pow]; norm_num]
        exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp5
      linarith
    linarith
  have hlogK_le_525 : Real.log (K : ℝ) ≤ (525 / 68 : ℝ) * u := by linarith
  have hlogM_le : Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤ 147 + 15 * Real.log (K : ℝ) := by
    have hpos1 : (0 : ℝ) < ((x₀.natAbs + 1 : ℕ) : ℝ) := by positivity
    have hle1 : ((x₀.natAbs + 1 : ℕ) : ℝ) ≤ ((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15 := by
      exact_mod_cast hkappa
    have h1 : Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤
        Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
      calc Real.log ((x₀.natAbs + 1 : ℕ) : ℝ)
          ≤ Real.log (((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15) := Real.log_le_log hpos1 hle1
        _ = Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
    have h10_61 : Real.log ((10 ^ 61 : ℕ) : ℝ) ≤ 147 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      push_cast
      linarith [log_ten_lt_24_div_10]
    linarith
  have hlogM_le_u : Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤ (10815 / 68 : ℝ) * u := by linarith
  have hδ_le_u : (δ : ℝ) ≤ (175 / 17 : ℝ) * u := by linarith
  have h_log2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hLHS : (K : ℝ) * (69 / 100 : ℝ) * (79 / 50 : ℝ) < (K : ℝ) * Real.log 2 * θ := by
    have h1 : (K : ℝ) * (69 / 100 : ℝ) < (K : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left h_log2_gt hK_pos
    exact mul_lt_mul h1 theta_gt_79_div_50.le (by positivity) (by positivity)
  have hcirc_mul : (K : ℝ) * Real.log 2 * θ ≤
      (δ : ℝ) * (θ ^ (δ - 1) * θ) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hcirc (by linarith : 0 ≤ θ)
    linarith [show (δ : ℝ) * θ ^ (δ - 1) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) * θ =
        (δ : ℝ) * (θ ^ (δ - 1) * θ) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) by ring]
  have hRHS : (δ : ℝ) * (θ ^ (δ - 1) * θ) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤
      ((175 / 17 : ℝ) * u) * (K : ℝ) ^ (13 / 21 : ℝ) * ((10815 / 68 : ℝ) * u) := by
    have hθ_nn : 0 ≤ θ ^ (δ - 1) * θ := by positivity
    have h13_nn : 0 ≤ (K : ℝ) ^ (13 / 21 : ℝ) := Real.rpow_nonneg hK_pos.le _
    refine mul_le_mul (mul_le_mul hδ_le_u hθ_pow hθ_nn (by positivity)) hlogM_le_u
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x₀.natAbs + 1)))
      (mul_nonneg (by positivity) h13_nn)
  have hK_split : (K : ℝ) = (K : ℝ) ^ (13 / 21 : ℝ) * u ^ 8 := by
    have hu8 : u ^ 8 = (K : ℝ) ^ (8 / 21 : ℝ) := by
      dsimp [u]
      rw [← Real.rpow_natCast ((K : ℝ) ^ (1 / 21 : ℝ)) 8, ← Real.rpow_mul hK_pos.le]
      norm_num
    rw [hu8, ← Real.rpow_add hK_pos]
    norm_num
  have hu6 : ((17 / 5 : ℝ) ^ 6) ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) hu_ge 6
  have hpoly_u : ((175 / 17 : ℝ) * (10815 / 68 : ℝ)) * u ^ 2 ≤
      (69 / 100 : ℝ) * (79 / 50 : ℝ) * u ^ 8 := by
    have hcoef : (175 / 17 : ℝ) * (10815 / 68 : ℝ) ≤
        (69 / 100 : ℝ) * (79 / 50 : ℝ) * ((17 / 5 : ℝ) ^ 6) := by norm_num
    have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
    calc
      ((175 / 17 : ℝ) * (10815 / 68 : ℝ)) * u ^ 2
          ≤ ((69 / 100 : ℝ) * (79 / 50 : ℝ) * ((17 / 5 : ℝ) ^ 6)) * u ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef hu2_nn
      _ ≤ ((69 / 100 : ℝ) * (79 / 50 : ℝ) * u ^ 6) * u ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ hu2_nn
            exact mul_le_mul_of_nonneg_left hu6 (by norm_num)
      _ = (69 / 100 : ℝ) * (79 / 50 : ℝ) * u ^ 8 := by ring
  have hK13_nn : 0 ≤ (K : ℝ) ^ (13 / 21 : ℝ) := Real.rpow_nonneg hK_pos.le _
  have hRHS_eq : ((175 / 17 : ℝ) * u) * (K : ℝ) ^ (13 / 21 : ℝ) * ((10815 / 68 : ℝ) * u) =
      (K : ℝ) ^ (13 / 21 : ℝ) * (((175 / 17 : ℝ) * (10815 / 68 : ℝ)) * u ^ 2) := by ring
  have hLHS_eq : (K : ℝ) * (69 / 100 : ℝ) * (79 / 50 : ℝ) =
      (K : ℝ) ^ (13 / 21 : ℝ) * ((69 / 100 : ℝ) * (79 / 50 : ℝ) * u ^ 8) := by
    conv_lhs => rw [hK_split]
    ring
  have hcmp : ((175 / 17 : ℝ) * u) * (K : ℝ) ^ (13 / 21 : ℝ) * ((10815 / 68 : ℝ) * u) ≤
      (K : ℝ) * (69 / 100 : ℝ) * (79 / 50 : ℝ) := by
    rw [hRHS_eq, hLHS_eq]
    exact mul_le_mul_of_nonneg_left hpoly_u hK13_nn
  linarith

set_option exponentiation.threshold 1000 in
/-- **Conditional `2^71` Positive Brox–Steiner Companion (`δ(C) ≤ (5/3) log |Γ(C)|`):**
under `CollatzLean.SieveFloor (2 ^ 71)`, every positive `ℤ`-cycle `C` satisfying
`(descentPart C).card ≤ (5 / 3) * Real.log (oddPart C).card` is `{1, 2}`. -/
theorem sieve2_71_no_nontrivial_positive_cycle_descents_le_five_thirds_log
    (hfloor : CollatzLean.SieveFloor (2 ^ 71))
    {C : Finset ℤ} (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (hdesc : ((descentPart C).card : ℝ) ≤ (5 / 3 : ℝ) * Real.log ((oddPart C).card : ℝ)) :
    C = ({1, 2} : Finset ℤ) := by
  by_contra hne12
  have h96 : 96 ≤ (descentPart C).card := by
    by_contra hle95
    exact hne12 (sieve2_71_no_nontrivial_positive_cycle_descents_le_95 hfloor hC hpos (by omega))
  set δ : ℕ := (descentPart C).card
  set K : ℕ := (oddPart C).card
  have hK1 : 1 ≤ K := Finset.card_pos.mpr (oddPart_nonempty hC)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hlogK_ge : (288 / 5 : ℝ) ≤ Real.log (K : ℝ) := by
    have hδ96 : (96 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast h96
    linarith
  have hne_neg1 : C ≠ {-1} := by
    intro heq
    have hneg : (-1 : ℤ) ∈ C := by rw [heq]; decide
    have := hpos (-1) hneg
    omega
  obtain ⟨x₀, hx₀odd, hmin⟩ := exists_min_abs_mem_oddPart hC
  have hx₀ : x₀ ∈ C := oddPart_subset C hx₀odd
  have hkappa := min_abs_add_one_le_kappa14 hC hne_neg1 hx₀ hmin
  obtain ⟨hd1, hcirc⟩ := descent_circuit_bound hC hne_neg1 hx₀ hmin
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_gt1 : 1 < θ := lt_trans (by norm_num) theta_gt_79_div_50
  have hθ_pow : θ ^ (δ - 1) * θ ≤ (K : ℝ) ^ (65 / 84 : ℝ) := by
    have hpow_eq : θ ^ (δ - 1) * θ = θ ^ δ := by
      rw [← pow_succ, show δ - 1 + 1 = δ by omega]
    rw [hpow_eq, ← Real.rpow_natCast θ δ]
    have h1 : θ ^ (δ : ℝ) ≤ θ ^ ((5 / 3 : ℝ) * Real.log (K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hθ_gt1.le hdesc
    have h2 : θ ^ ((5 / 3 : ℝ) * Real.log (K : ℝ)) = (K : ℝ) ^ ((5 / 3 : ℝ) * Real.log θ) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hK_pos]
      congr 1; ring
    have h3 : (K : ℝ) ^ ((5 / 3 : ℝ) * Real.log θ) ≤ (K : ℝ) ^ (65 / 84 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith [two_mul_log_theta_lt_13_div_14'])
    exact le_trans h1 (le_trans (le_of_eq h2) h3)
  set v : ℝ := (K : ℝ) ^ (1 / 84 : ℝ)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hK_pos _
  have hlog_1910 : Real.log (19 / 10 : ℝ) < (24 / 35 : ℝ) := by
    have hexp24 : ((19 / 10 : ℝ) ^ 35) < Real.exp 24 := by
      have h1 : ((19 / 10 : ℝ) ^ 35) < (163 / 60 : ℝ) ^ 24 := by norm_num
      have h2 := pow_lt_pow_left₀ exp_one_gt_163_div_60' (by positivity) (by decide : 24 ≠ 0)
      rw [← Real.exp_nat_mul] at h2
      simpa using lt_trans h1 h2
    have h35 : (35 : ℝ) * Real.log (19 / 10 : ℝ) < 24 := by
      rw [show (35 : ℝ) * Real.log (19 / 10 : ℝ) = Real.log ((19 / 10 : ℝ) ^ 35) by
        rw [Real.log_pow]; norm_num]
      exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp24
    linarith
  have hv_ge : (19 / 10 : ℝ) ≤ v := by
    have hlog_v : (24 / 35 : ℝ) ≤ Real.log v := by
      dsimp [v]
      rw [Real.log_rpow hK_pos]
      linarith
    exact ((Real.log_lt_log_iff (by norm_num) hv_pos).mp (lt_of_lt_of_le hlog_1910 hlog_v)).le
  have hlogK_le_v : Real.log (K : ℝ) ≤ (840 / 19 : ℝ) * v - (924 / 35 : ℝ) := by
    have hlog_v : Real.log v = (1 / 84 : ℝ) * Real.log (K : ℝ) := by
      dsimp [v]; rw [Real.log_rpow hK_pos]
    have hdiv_log : Real.log (v / (19 / 10 : ℝ)) ≤ v / (19 / 10 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hv_pos.ne' (by norm_num)] at hdiv_log
    linarith
  have hlogK_le_45v : Real.log (K : ℝ) ≤ 45 * v := by linarith
  have hlogM_le : Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤ 147 + 15 * Real.log (K : ℝ) := by
    have hpos1 : (0 : ℝ) < ((x₀.natAbs + 1 : ℕ) : ℝ) := by positivity
    have hle1 : ((x₀.natAbs + 1 : ℕ) : ℝ) ≤ ((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15 := by
      exact_mod_cast hkappa
    have h1 : Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤
        Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
      calc Real.log ((x₀.natAbs + 1 : ℕ) : ℝ)
          ≤ Real.log (((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15) := Real.log_le_log hpos1 hle1
        _ = Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
    have h10_61 : Real.log ((10 ^ 61 : ℕ) : ℝ) ≤ 147 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      push_cast
      linarith [log_ten_lt_24_div_10]
    linarith
  have hlogM_le_v : Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤ (755 : ℝ) * v := by linarith
  have hδ_le_v : (δ : ℝ) ≤ (75 : ℝ) * v := by linarith
  have h_log2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hLHS : (K : ℝ) * (69 / 100 : ℝ) * (79 / 50 : ℝ) < (K : ℝ) * Real.log 2 * θ := by
    have h1 : (K : ℝ) * (69 / 100 : ℝ) < (K : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left h_log2_gt hK_pos
    exact mul_lt_mul h1 theta_gt_79_div_50.le (by positivity) (by positivity)
  have hcirc_mul : (K : ℝ) * Real.log 2 * θ ≤
      (δ : ℝ) * (θ ^ (δ - 1) * θ) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hcirc (by linarith : 0 ≤ θ)
    linarith [show (δ : ℝ) * θ ^ (δ - 1) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) * θ =
        (δ : ℝ) * (θ ^ (δ - 1) * θ) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) by ring]
  have hRHS : (δ : ℝ) * (θ ^ (δ - 1) * θ) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤
      ((75 : ℝ) * v) * (K : ℝ) ^ (65 / 84 : ℝ) * ((755 : ℝ) * v) := by
    have hθ_nn : 0 ≤ θ ^ (δ - 1) * θ := by positivity
    have h65_nn : 0 ≤ (K : ℝ) ^ (65 / 84 : ℝ) := Real.rpow_nonneg hK_pos.le _
    refine mul_le_mul (mul_le_mul hδ_le_v hθ_pow hθ_nn (by positivity)) hlogM_le_v
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x₀.natAbs + 1)))
      (mul_nonneg (by positivity) h65_nn)
  have hK_split : (K : ℝ) = (K : ℝ) ^ (65 / 84 : ℝ) * v ^ 19 := by
    have hv19 : v ^ 19 = (K : ℝ) ^ (19 / 84 : ℝ) := by
      dsimp [v]
      rw [← Real.rpow_natCast ((K : ℝ) ^ (1 / 84 : ℝ)) 19, ← Real.rpow_mul hK_pos.le]
      norm_num
    rw [hv19, ← Real.rpow_add hK_pos]
    norm_num
  have hv17 : ((19 / 10 : ℝ) ^ 17) ≤ v ^ 17 := pow_le_pow_left₀ (by norm_num) hv_ge 17
  have hpoly_v : (75 * 755 : ℝ) * v ^ 2 ≤ (69 / 100 : ℝ) * (79 / 50 : ℝ) * v ^ 19 := by
    have hcoef : (75 * 755 : ℝ) ≤ (69 / 100 : ℝ) * (79 / 50 : ℝ) * ((19 / 10 : ℝ) ^ 17) := by norm_num
    have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
    calc
      (75 * 755 : ℝ) * v ^ 2
          ≤ ((69 / 100 : ℝ) * (79 / 50 : ℝ) * ((19 / 10 : ℝ) ^ 17)) * v ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef hv2_nn
      _ ≤ ((69 / 100 : ℝ) * (79 / 50 : ℝ) * v ^ 17) * v ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ hv2_nn
            exact mul_le_mul_of_nonneg_left hv17 (by norm_num)
      _ = (69 / 100 : ℝ) * (79 / 50 : ℝ) * v ^ 19 := by ring
  have hK65_nn : 0 ≤ (K : ℝ) ^ (65 / 84 : ℝ) := Real.rpow_nonneg hK_pos.le _
  have hRHS_eq : ((75 : ℝ) * v) * (K : ℝ) ^ (65 / 84 : ℝ) * ((755 : ℝ) * v) =
      (K : ℝ) ^ (65 / 84 : ℝ) * ((75 * 755 : ℝ) * v ^ 2) := by ring
  have hLHS_eq : (K : ℝ) * (69 / 100 : ℝ) * (79 / 50 : ℝ) =
      (K : ℝ) ^ (65 / 84 : ℝ) * ((69 / 100 : ℝ) * (79 / 50 : ℝ) * v ^ 19) := by
    conv_lhs => rw [hK_split]
    ring
  have hcmp : ((75 : ℝ) * v) * (K : ℝ) ^ (65 / 84 : ℝ) * ((755 : ℝ) * v) ≤
      (K : ℝ) * (69 / 100 : ℝ) * (79 / 50 : ℝ) := by
    rw [hRHS_eq, hLHS_eq]
    exact mul_le_mul_of_nonneg_left hpoly_v hK65_nn
  linarith

/-! ## 2. Exact `ValidCircuits` Near-Linear Bound & Narrow-Spread Myhill Clamp `Δ_k ≤ 2` -/

private lemma allOddSteps_two_pow_dvd (a x : ℕ) (hodd : CollatzLean.AllOddSteps a x) :
    2 ^ a ∣ x + 1 := by
  have hpow : 2 ^ a * (CollatzLean.iterShortcut a x + 1) = 3 ^ a * (x + 1) := by
    induction a generalizing x with
    | zero => simp [CollatzLean.iterShortcut]
    | succ a ih =>
      rcases hodd with ⟨hx_odd, hrest⟩
      have hid := CollatzLean.odd_shortcut_step_identity x hx_odd
      have ih' := ih (CollatzLean.shortcutStep x) hrest
      rw [pow_succ, pow_succ]
      change 2 ^ a * 2 * (CollatzLean.iterShortcut a (CollatzLean.shortcutStep x) + 1) =
        3 ^ a * 3 * (x + 1)
      calc
        2 ^ a * 2 * (CollatzLean.iterShortcut a (CollatzLean.shortcutStep x) + 1)
            = 2 * (2 ^ a * (CollatzLean.iterShortcut a (CollatzLean.shortcutStep x) + 1)) := by ring
        _ = 2 * (3 ^ a * (CollatzLean.shortcutStep x + 1)) := by rw [ih']
        _ = 3 ^ a * (2 * (CollatzLean.shortcutStep x + 1)) := by ring
        _ = 3 ^ a * (3 * (x + 1)) := by rw [hid]
        _ = 3 ^ a * 3 * (x + 1) := by ring
  have hcop : Nat.Coprime (2 ^ a) (3 ^ a) := (by decide : Nat.Coprime 2 3).pow a a
  exact hcop.dvd_of_dvd_mul_left ⟨CollatzLean.iterShortcut a x + 1, by linarith⟩

/-- **Steiner–Brox Circuit Power Bound (`validCircuits_odd_pow_le_max`):**
along any valid circuit chain `cs` starting at `n` whose orbit stays bounded by `M`,
`2 ^ totalOddCircuits cs ≤ (M + 1) ^ cs.length`. -/
theorem validCircuits_odd_pow_le_max (cs : List (ℕ × ℕ)) (n M : ℕ)
    (hv : CollatzLean.ValidCircuits cs n)
    (hle : ∀ k ≤ CollatzLean.totalStepsCircuits cs, CollatzLean.iterShortcut k n ≤ M) :
    2 ^ CollatzLean.totalOddCircuits cs ≤ (M + 1) ^ cs.length := by
  induction cs generalizing n with
  | nil => simp [CollatzLean.totalOddCircuits]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rcases hv with ⟨_, _, hodd, _, hv_tl⟩
    have hn_le : n ≤ M := hle 0 (Nat.zero_le _)
    have hdvd : 2 ^ a ∣ n + 1 := allOddSteps_two_pow_dvd a n hodd
    have h2a_le : 2 ^ a ≤ M + 1 := Nat.le_trans (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have htl := ih (CollatzLean.iterShortcut (a + b) n) hv_tl fun k hk => by
      rw [← CollatzLean.iterShortcut_add]
      exact hle (a + b + k) (by simp only [CollatzLean.totalStepsCircuits]; omega)
    simp only [CollatzLean.totalOddCircuits, List.length_cons, pow_add, pow_succ']
    exact Nat.mul_le_mul h2a_le htl

/-- **Polynomial/Bounded-Height Near-Linear Descents (`positive_cycle_bounded_max_descents_lower_bound`):**
on every positive `ℤ`-cycle `C` with `∀ x ∈ C, x.natAbs ≤ M`,
`(oddPart C).card * Real.log 2 ≤ (descentPart C).card * Real.log (M + 1)`.
Hence any polynomial-spread (`M ≤ P * x_min`) cycle satisfies `δ ≥ Ω(K / log K)`. -/
theorem positive_cycle_bounded_max_descents_lower_bound {C : Finset ℤ}
    (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (M : ℕ) (hmax : ∀ x ∈ C, x.natAbs ≤ M) :
    ((oddPart C).card : ℝ) * Real.log 2 ≤
      ((descentPart C).card : ℝ) * Real.log ((M + 1 : ℕ) : ℝ) := by
  obtain ⟨n₀, cs, hn₀_odd, hn₀_pos, _, _, hv, hsteps, hodd, hlen, _⟩ :=
    positive_cycle_descents_eq_circuits hC hpos
  have hbound : ∀ k ≤ CollatzLean.totalStepsCircuits cs, CollatzLean.iterShortcut k n₀ ≤ M := by
    intro k _
    have hx₀ : (n₀ : ℤ) ∈ C := oddPart_subset C hn₀_odd
    have hmem : intShortcut^[k] (n₀ : ℤ) ∈ C := intShortcut_iter_mem hC.closed hx₀ k
    rw [intShortcut_iter_natCast] at hmem
    simpa using hmax _ hmem
  have hpow := validCircuits_odd_pow_le_max cs n₀ M hv hbound
  rw [hodd, hlen] at hpow
  have hcast : ((2 ^ (oddPart C).card : ℕ) : ℝ) ≤ (((M + 1) ^ (descentPart C).card : ℕ) : ℝ) :=
    Nat.cast_le.mpr hpow
  have hlog := Real.log_le_log (by positivity) hcast
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog
  exact hlog

/-- **Polynomial-Spread Near-Linear Descents Corollary (`positive_cycle_poly_spread_descents_lower_bound`):**
if every element of a positive cycle `C ≠ {-1}` satisfies `x.natAbs ≤ P * x₀.natAbs`,
then `K * log 2 ≤ δ * (log P + 147 + 15 * log K)`. -/
theorem positive_cycle_poly_spread_descents_lower_bound {C : Finset ℤ}
    (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x) (P : ℕ) (hP : 1 ≤ P)
    (hspread : ∀ x ∈ C, ∀ x₀ ∈ C, x.natAbs ≤ P * x₀.natAbs) :
    ((oddPart C).card : ℝ) * Real.log 2 ≤
      ((descentPart C).card : ℝ) *
        (Real.log (P : ℝ) + 147 + 15 * Real.log ((oddPart C).card : ℝ)) := by
  have hne : C ≠ {-1} := by
    intro heq
    have : (-1 : ℤ) ∈ C := by rw [heq]; decide
    have := hpos (-1) this
    omega
  obtain ⟨x₀, hx₀odd, hmin⟩ := exists_min_abs_mem_oddPart hC
  have hx₀ : x₀ ∈ C := oddPart_subset C hx₀odd
  have hkappa := min_abs_add_one_le_kappa14 hC hne hx₀ hmin
  have hM := positive_cycle_bounded_max_descents_lower_bound hC hpos (P * x₀.natAbs)
    (fun x hx => hspread x hx x₀ hx₀)
  have hle_mul : (P * x₀.natAbs + 1 : ℕ) ≤ P * (x₀.natAbs + 1) := by nlinarith
  have hpos1 : (0 : ℝ) < ((P * x₀.natAbs + 1 : ℕ) : ℝ) := by positivity
  have hlogM : Real.log ((P * x₀.natAbs + 1 : ℕ) : ℝ) ≤
      Real.log (P : ℝ) + 147 + 15 * Real.log ((oddPart C).card : ℝ) := by
    have h1 : ((P * x₀.natAbs + 1 : ℕ) : ℝ) ≤
        (P : ℝ) * (((10 ^ 61 : ℕ) : ℝ) * ((oddPart C).card : ℝ) ^ 15) := by
      have hc1 : ((P * x₀.natAbs + 1 : ℕ) : ℝ) ≤ (P : ℝ) * ((x₀.natAbs + 1 : ℕ) : ℝ) := by
        exact_mod_cast hle_mul
      have hc2 : ((x₀.natAbs + 1 : ℕ) : ℝ) ≤
          ((10 ^ 61 : ℕ) : ℝ) * ((oddPart C).card : ℝ) ^ 15 := by exact_mod_cast hkappa
      nlinarith [show (0 : ℝ) ≤ (P : ℝ) by positivity]
    have hKpos : (0 : ℝ) < ((oddPart C).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (oddPart_nonempty hC))
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
    have h2 : Real.log ((P * x₀.natAbs + 1 : ℕ) : ℝ) ≤
        Real.log (P : ℝ) + Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log ((oddPart C).card : ℝ) := by
      calc Real.log ((P * x₀.natAbs + 1 : ℕ) : ℝ)
          ≤ Real.log ((P : ℝ) * (((10 ^ 61 : ℕ) : ℝ) * ((oddPart C).card : ℝ) ^ 15)) :=
            Real.log_le_log hpos1 h1
        _ = Real.log (P : ℝ) + Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log ((oddPart C).card : ℝ) := by
            rw [Real.log_mul hPpos.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
              Real.log_pow]
            push_cast; ring
    have h10_61 : Real.log ((10 ^ 61 : ℕ) : ℝ) ≤ 147 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      push_cast; linarith [log_ten_lt_24_div_10]
    linarith
  have hδnn : (0 : ℝ) ≤ ((descentPart C).card : ℝ) := Nat.cast_nonneg _
  exact le_trans hM (mul_le_mul_of_nonneg_left hlogM hδnn)

private lemma spanWeight_le (w : ℕ → Bool) (k r : ℕ) : spanWeight w k r ≤ k := by
  induction k with
  | zero => simp [spanWeight_zero]
  | succ k ih =>
    rw [spanWeight_succ]
    cases w (r + k) <;> simp <;> omega

/-- **Narrow-Spread `[x_min, 4 * x_min]` Myhill Dissonance Clamp (`narrow_spread_four_forces_myhill_dissonance_le_two`):**
for **every** `x_min ≥ 1` and every Collatz trajectory bounded in `[x_min, 4 * x_min]`,
any window length `k` with `2 * k ≤ 3 * x_min` satisfies `spanWeight w k r₁ ≤ spanWeight w k r₂ + 2`
(`Δ_k(w) ≤ 2` globally). -/
-- [Manuscript: Section 2, Proposition 2.2(1) (prop:spread-four-clamp)]
theorem narrow_spread_four_forces_myhill_dissonance_le_two (w : ℕ → Bool) (x : ℕ → ℕ)
    (x_min x_max k r₁ r₂ : ℕ) (hx_pos : 1 ≤ x_min) (hx_spread : x_max ≤ 4 * x_min)
    (hk : 2 * k ≤ 3 * x_min)
    (hstep : ∀ j, CollatzAnalytic.NoChristoffelCycles.IsCollatzStep (w j) (x j) (x (j + 1)))
    (hbounds : ∀ j, x_min ≤ x j ∧ x j ≤ x_max) :
    spanWeight w k r₁ ≤ spanWeight w k r₂ + 2 := by
  by_contra hlt
  have hdiff : spanWeight w k r₂ + 3 ≤ spanWeight w k r₁ := by omega
  have hpump := pythagorean_comma_myhill_spread_pump w x x_min x_max k r₁ r₂ 3 hstep hbounds hdiff
  set W : ℕ := spanWeight w k r₂
  have hWk : W ≤ k := spanWeight_le w k r₂
  have h2W : 2 * W ≤ 3 * x_min := by omega
  have hxmax_sq : x_max ^ 2 ≤ 16 * x_min ^ 2 := by nlinarith
  have h27 : 27 * (3 * x_min) ^ W * x_min ^ 2 ≤ (3 * x_min + 1) ^ W * (16 * x_min ^ 2) := by
    calc 27 * (3 * x_min) ^ W * x_min ^ 2
        ≤ (3 * x_min + 1) ^ W * x_max ^ 2 := by simpa using hpump
      _ ≤ (3 * x_min + 1) ^ W * (16 * x_min ^ 2) := Nat.mul_le_mul_left _ hxmax_sq
  have hxsq_pos : 0 < x_min ^ 2 := by positivity
  have h27' : 27 * (3 * x_min) ^ W ≤ 16 * (3 * x_min + 1) ^ W := by
    have hre : 27 * (3 * x_min) ^ W * x_min ^ 2 ≤ (16 * (3 * x_min + 1) ^ W) * x_min ^ 2 := by
      linarith
    exact Nat.le_of_mul_le_mul_right hre hxsq_pos
  have h27R : (27 : ℝ) * ((3 * x_min : ℕ) : ℝ) ^ W ≤
      (16 : ℝ) * ((3 * x_min + 1 : ℕ) : ℝ) ^ W := by exact_mod_cast h27'
  have hxm_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx_pos
  have hbase_le : ((3 * x_min + 1 : ℕ) : ℝ) / ((3 * x_min : ℕ) : ℝ) ≤
      Real.exp (1 / (3 * (x_min : ℝ))) := by
    have heq : ((3 * x_min + 1 : ℕ) : ℝ) / ((3 * x_min : ℕ) : ℝ) =
        1 + 1 / (3 * (x_min : ℝ)) := by
      push_cast; field_simp
    rw [heq, add_comm]
    exact Real.add_one_le_exp _
  have hpow_le : (((3 * x_min + 1 : ℕ) : ℝ) / ((3 * x_min : ℕ) : ℝ)) ^ W ≤
      Real.exp ((W : ℝ) / (3 * (x_min : ℝ))) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase_le W
    rw [← Real.exp_nat_mul] at h1
    simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h1
  have hW_div : (W : ℝ) / (3 * (x_min : ℝ)) ≤ (1 / 2 : ℝ) := by
    have h2WR : (2 : ℝ) * (W : ℝ) ≤ 3 * (x_min : ℝ) := by exact_mod_cast h2W
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) < (27 / 16 : ℝ) := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < ((27 / 16 : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul]
      have h1 : Real.exp ((2 : ℕ) * (1 / 2 : ℝ)) = Real.exp 1 := by norm_num
      rw [h1]
      have hlt := Real.exp_one_lt_d9
      norm_num at hlt ⊢
      linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hratio_lt : (((3 * x_min + 1 : ℕ) : ℝ) / ((3 * x_min : ℕ) : ℝ)) ^ W < (27 / 16 : ℝ) :=
    lt_of_le_of_lt (le_trans hpow_le (Real.exp_le_exp.mpr hW_div)) hexp_half
  rw [div_pow] at hratio_lt
  have h3xW_pos : (0 : ℝ) < ((3 * x_min : ℕ) : ℝ) ^ W := by positivity
  rw [div_lt_iff₀ h3xW_pos] at hratio_lt
  linarith

/-- **Foil #1 (`3n - 1`) Separation for `(4 / 3) * log |Γ|`:**
`negativeCycle17` has `7` odd elements and `2 ≤ (4 / 3) * Real.log 7`, yet `negativeCycle17 ≠ {1, 2}`! -/
theorem negative_cycle_17_satisfies_four_thirds_log :
    ((descentPart negativeCycle17).card : ℝ) ≤
      (4 / 3 : ℝ) * Real.log ((oddPart negativeCycle17).card : ℝ) ∧
    negativeCycle17 ≠ ({1, 2} : Finset ℤ) := by
  have h65 := negative_cycle_17_satisfies_six_fifths_log
  have hK1 : 1 ≤ (oddPart negativeCycle17).card := by decide
  have hlog_nn : 0 ≤ Real.log ((oddPart negativeCycle17).card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hK1)
  exact ⟨le_trans h65.2.2.1 (by nlinarith), h65.2.2.2⟩

/-- Non-vacuity (`> 2^27`) & 5-foil contrast:
exercises `positive_cycle_bounded_max_descents_lower_bound` on `{1, 2}`, separates `3n-1` (`-17`),
and verifies `> 2^27` scale alongside `5n+1` (`13`) and `3n+13` (`211`). -/
example :
    134217728 = 2 ^ 27 ∧ 2 ^ 27 < 2 ^ 28 ∧
    ((oddPart ({1, 2} : Finset ℤ)).card : ℝ) * Real.log 2 ≤
      ((descentPart ({1, 2} : Finset ℤ)).card : ℝ) * Real.log ((2 + 1 : ℕ) : ℝ) ∧
    ((descentPart negativeCycle17).card : ℝ) ≤
      (4 / 3 : ℝ) * Real.log ((oddPart negativeCycle17).card : ℝ) ∧
    (2 ^ 7 - 5 ^ 3 = 3) ∧
    (2 ^ 8 - 3 ^ 5 = 13) := by
  refine ⟨rfl, by decide, ?_, negative_cycle_17_satisfies_four_thirds_log.1, by decide, by decide⟩
  have ho : (oddPart ({1, 2} : Finset ℤ)).card = 1 := by decide
  have hd : (descentPart ({1, 2} : Finset ℤ)).card = 1 := by decide
  rw [ho, hd]
  push_cast
  have hlt : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  linarith

end CollatzAnalytic.PolynomialSpreadBroxMyhill

#print axioms CollatzAnalytic.PolynomialSpreadBroxMyhill.no_nontrivial_positive_cycle_descents_le_four_thirds_log
#print axioms CollatzAnalytic.PolynomialSpreadBroxMyhill.sieve2_71_no_nontrivial_positive_cycle_descents_le_five_thirds_log
#print axioms CollatzAnalytic.PolynomialSpreadBroxMyhill.validCircuits_odd_pow_le_max
#print axioms CollatzAnalytic.PolynomialSpreadBroxMyhill.positive_cycle_bounded_max_descents_lower_bound
#print axioms CollatzAnalytic.PolynomialSpreadBroxMyhill.positive_cycle_poly_spread_descents_lower_bound
#print axioms CollatzAnalytic.PolynomialSpreadBroxMyhill.narrow_spread_four_forces_myhill_dissonance_le_two
#print axioms CollatzAnalytic.PolynomialSpreadBroxMyhill.negative_cycle_17_satisfies_four_thirds_log
