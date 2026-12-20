/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase

/-!
# Discrete Two-Window Trapezoid Discrepancy on `ZMod (2^L)` (`#605` Base C)

Unconditional (`0`-axiom) quantitative Erdős-Turán-type discrepancy inequality on `ZMod (2^L)`
for the actual unweighted Collatz strict-ballot tree `C_L` via two-window trapezoid smoothing,
reusing public `addCharB_zero`, `addCharB_add`, and `norm_addCharB` from
`TwoAdicFourierTransferAndOddShellBase`.
-/

namespace CollatzAnalytic.BallotTrapezoidDiscrepancyBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase

/-! ## 1. Elementary Geometric-Sum & Harmonic-Sum Bounds -/

private lemma addCharB_neg (L : ℕ) (a : ZMod (2 ^ L)) :
    addCharB L (-a) = star (addCharB L a) := by
  have h1 : addCharB L a * addCharB L (-a) = 1 := by
    rw [← addCharB_add, add_neg_cancel, addCharB_zero]
  have hmul : addCharB L a * star (addCharB L a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_addCharB]; norm_num
  have hne : addCharB L a ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans hmul.symm)

private lemma addCharB_nat_mul (L k : ℕ) (a : ZMod (2 ^ L)) :
    addCharB L ((k : ZMod (2 ^ L)) * a) = (addCharB L a) ^ k := by
  induction k with
  | zero => simp [addCharB_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, addCharB_add, ih, pow_succ]

private lemma norm_one_sub_addCharB_ge {L r : ℕ} (hL : 1 ≤ L) (hr1 : 1 ≤ r) (hr_hi : r ≤ 2 ^ (L - 1)) :
    4 * (r : ℝ) / (2 : ℝ) ^ L ≤ ‖1 - addCharB L (r : ZMod (2 ^ L))‖ := by
  haveI : NeZero (2 ^ L) := ⟨by positivity⟩
  have hN_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hval : ((r : ZMod (2 ^ L)).val : ℕ) = r := by
    rw [ZMod.val_natCast_of_lt (by
      have : 2 ^ (L - 1) < 2 ^ L := Nat.pow_lt_pow_right (by decide) (by omega); omega)]
  set θ : ℝ := Real.pi * (r : ℝ) / (2 : ℝ) ^ L
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    have h2r : (2 * r : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast (show 2 * r ≤ 2 ^ L by
        calc 2 * r ≤ 2 * 2 ^ (L - 1) := Nat.mul_le_mul_left 2 hr_hi
          _ = 2 ^ L := by rw [← pow_succ', show L - 1 + 1 = L by omega])
    dsimp only [θ]
    rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hnorm_eq : ‖1 - addCharB L (r : ZMod (2 ^ L))‖ = 2 * Real.sin θ := by
    unfold addCharB e2Pow
    rw [hval]
    set φ : ℝ := 2 * θ
    have harg : 2 * ↑Real.pi * Complex.I * ((r : ℂ) / ((2 ^ L : ℕ) : ℂ)) = (φ : ℂ) * Complex.I := by
      dsimp only [φ, θ]; push_cast; ring
    rw [harg, Complex.exp_mul_I]
    have hre : (1 - (Complex.cos φ + Complex.sin φ * Complex.I)).re = 1 - Real.cos φ := by
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    have him : (1 - (Complex.cos φ + Complex.sin φ * Complex.I)).im = -Real.sin φ := by
      simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
        Complex.sin_ofReal_re]
    have hsq : ‖1 - (Complex.cos φ + Complex.sin φ * Complex.I)‖ ^ 2 = (2 * Real.sin θ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hcos2 : Real.cos φ = 1 - 2 * Real.sin θ ^ 2 := by
        dsimp only [φ]; rw [Real.cos_two_mul, Real.cos_sq']; ring
      have hsin2 : Real.sin φ = 2 * Real.sin θ * Real.cos θ := by
        dsimp only [φ]; rw [Real.sin_two_mul]
      rw [hcos2, hsin2]
      have hpy : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith [Real.pi_pos])
    nlinarith [norm_nonneg (1 - (Complex.cos φ + Complex.sin φ * Complex.I))]
  have hjordan : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ_nn hθ_le
  rw [hnorm_eq]
  have heq : 2 * (2 / Real.pi * θ) = 4 * (r : ℝ) / (2 : ℝ) ^ L := by
    dsimp only [θ]; field_simp [Real.pi_ne_zero]; ring
  linarith

private lemma geom_sum_ident (z : ℂ) (M : ℕ) :
    (1 - z) * ∑ y ∈ Finset.range M, z ^ y = 1 - z ^ M := by
  induction M with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Geometric-sum bound `‖∑_{y < M} addCharB L (r * y)‖ ≤ 2^L / (2 * r)` for `1 ≤ r ≤ 2^(L - 1)`. -/
lemma norm_geom_sum_addCharB_le {L r M : ℕ} (hL : 1 ≤ L) (hr1 : 1 ≤ r) (hr_hi : r ≤ 2 ^ (L - 1)) :
    ‖∑ y ∈ Finset.range M, addCharB L ((r * y : ℕ) : ZMod (2 ^ L))‖ ≤ (2 : ℝ) ^ L / (2 * (r : ℝ)) := by
  have hgeom : (1 - addCharB L (r : ZMod (2 ^ L))) *
      ∑ y ∈ Finset.range M, addCharB L ((r * y : ℕ) : ZMod (2 ^ L)) =
      1 - (addCharB L (r : ZMod (2 ^ L))) ^ M := by
    have hrew : ∀ y : ℕ, addCharB L ((r * y : ℕ) : ZMod (2 ^ L)) =
        (addCharB L (r : ZMod (2 ^ L))) ^ y := fun y => by
      rw [Nat.cast_mul, mul_comm, addCharB_nat_mul]
    simp_rw [hrew]; exact geom_sum_ident _ M
  have hnum : ‖1 - (addCharB L (r : ZMod (2 ^ L))) ^ M‖ ≤ 2 := by
    calc ‖1 - (addCharB L (r : ZMod (2 ^ L))) ^ M‖
        ≤ ‖(1 : ℂ)‖ + ‖(addCharB L (r : ZMod (2 ^ L))) ^ M‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, norm_pow, norm_addCharB, one_pow]; norm_num
  have hden := norm_one_sub_addCharB_ge hL hr1 hr_hi
  have hden_pos : 0 < 4 * (r : ℝ) / (2 : ℝ) ^ L := by positivity
  have hmul : (4 * (r : ℝ) / (2 : ℝ) ^ L) *
      ‖∑ y ∈ Finset.range M, addCharB L ((r * y : ℕ) : ZMod (2 ^ L))‖ ≤ 2 := by
    calc _ ≤ ‖1 - addCharB L (r : ZMod (2 ^ L))‖ *
            ‖∑ y ∈ Finset.range M, addCharB L ((r * y : ℕ) : ZMod (2 ^ L))‖ :=
          mul_le_mul_of_nonneg_right hden (norm_nonneg _)
      _ = ‖(1 - addCharB L (r : ZMod (2 ^ L))) *
            ∑ y ∈ Finset.range M, addCharB L ((r * y : ℕ) : ZMod (2 ^ L))‖ := (norm_mul _ _).symm
      _ = ‖1 - (addCharB L (r : ZMod (2 ^ L))) ^ M‖ := by rw [hgeom]
      _ ≤ 2 := hnum
  have hdiv := (le_div_iff₀' hden_pos).mpr hmul
  have heq : (2 : ℝ) / (4 * (r : ℝ) / (2 : ℝ) ^ L) = (2 : ℝ) ^ L / (2 * (r : ℝ)) := by
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    have hN_ne : (2 : ℝ) ^ L ≠ 0 := by positivity
    field_simp [hr_ne, hN_ne]; ring
  linarith

/-- Elementary harmonic-sum upper bound `∑_{r=1}^{R} 1/r ≤ 1 + log R` for `R ≥ 1`. -/
lemma harmonic_sum_le_one_add_log {R : ℕ} (hR : 1 ≤ R) :
    ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log (R : ℝ) := by
  induction R with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    · have hk1 : 1 ≤ k := by omega
      have hsplit : ∑ r ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / (r : ℝ) =
          (∑ r ∈ Finset.Icc 1 k, (1 : ℝ) / (r : ℝ)) + 1 / ((k + 1 : ℕ) : ℝ) :=
        Finset.sum_Icc_succ_top (by omega) _
      have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        have h2 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      linarith [ih hk1]

private lemma inv_sq_tail_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ s ∈ Finset.Ioc a b, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  have htele : ∀ n : ℕ, a ≤ n →
      ∑ s ∈ Finset.Ioc a n, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 1 / (a : ℝ) - 1 / (n : ℝ) := by
    intro n han
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hka : a = k + 1
      · subst hka; simp
      · have hsplit : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          rw [show (1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
            1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) by field_simp [hk_pos.ne', hk1_pos.ne']; push_cast; ring]
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_; push_cast; nlinarith
        linarith [ih (by omega)]
  exact (htele b hab).trans (sub_le_self _ (by positivity))

/-! ## 2. Discrete Two-Window Trapezoid Smoothing on `ZMod (2^L)` -/

private lemma zmod_fourier_orthogonality (L : ℕ) (x : ZMod (2 ^ L)) :
    ∑ r : ZMod (2 ^ L), addCharB L (r * x) = if x = 0 then ((2 ^ L : ℕ) : ℂ) else 0 := by
  haveI : NeZero (2 ^ L) := ⟨by positivity⟩
  by_cases hx : x = 0
  · subst hx; simp [addCharB_zero]
  · rw [if_neg hx]
    have hshift : addCharB L x * ∑ r : ZMod (2 ^ L), addCharB L (r * x) =
        ∑ r : ZMod (2 ^ L), addCharB L (r * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => r + 1) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => add_right_cancel h)
        (fun r _ => ⟨r - 1, Finset.mem_univ _, by ring⟩)
        (fun r _ => by rw [add_mul, one_mul, addCharB_add]; ring)
    have hne1 : addCharB L x ≠ 1 := by
      intro h1
      have hpos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h0 => hx ((ZMod.val_eq_zero x).mp h0)
      have hlt : x.val < 2 ^ L := x.val_lt
      have hL1 : 1 ≤ L := by
        by_contra h0; push Not at h0
        have hL0 : L = 0 := by omega
        subst hL0; omega
      have hhalf_eq : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', show L - 1 + 1 = L by omega]
      by_cases hhalf : x.val ≤ 2 ^ (L - 1)
      · have hge := norm_one_sub_addCharB_ge hL1 hpos hhalf
        rw [ZMod.natCast_zmod_val x, h1, sub_self, norm_zero] at hge
        have hp : (0 : ℝ) < 4 * (x.val : ℝ) / (2 : ℝ) ^ L := by positivity
        linarith
      · have hv : (-x).val = 2 ^ L - x.val := by rw [ZMod.neg_val, ite_eq_right hx]
        have hge := norm_one_sub_addCharB_ge hL1 (by omega : 1 ≤ (-x).val)
          (by omega : (-x).val ≤ 2 ^ (L - 1))
        have hneg1 : addCharB L (-x) = 1 := by rw [addCharB_neg, h1, star_one]
        rw [ZMod.natCast_zmod_val (-x), hneg1, sub_self, norm_zero] at hge
        have hval_pos : (0 : ℝ) < ((-x).val : ℝ) := by exact_mod_cast (by omega : 0 < (-x).val)
        have hp : (0 : ℝ) < 4 * ((-x).val : ℝ) / (2 : ℝ) ^ L := by positivity
        linarith
    have hmul0 : (addCharB L x - 1) * ∑ r : ZMod (2 ^ L), addCharB L (r * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

private def trapKernel (L Δ M : ℕ) (A x : ZMod (2 ^ L)) : ℝ :=
  (1 / (Δ : ℝ)) * ∑ y ∈ Finset.range Δ, if (x + (y : ZMod (2 ^ L)) - A).val < M then (1 : ℝ) else 0

private def trapCoeff (L Δ M : ℕ) (A r : ZMod (2 ^ L)) : ℂ :=
  ((1 / ((Δ * 2 ^ L : ℕ) : ℝ) : ℝ) : ℂ) * addCharB L (-r * A) *
    (∑ y ∈ Finset.range Δ, addCharB L (r * (y : ZMod (2 ^ L)))) *
    (∑ u ∈ Finset.range M, addCharB L (-r * (u : ZMod (2 ^ L))))

private lemma trapKernel_upper_sandwich {L Δ W : ℕ} (A x : ZMod (2 ^ L))
    (hΔ : 1 ≤ Δ) (hWΔ : W + Δ ≤ 2 ^ L) :
    (if (x - A).val < W then (1 : ℝ) else 0) ≤ trapKernel L Δ (W + Δ) A x := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  unfold trapKernel
  by_cases hmem : (x - A).val < W
  · rw [ite_eq_left hmem]
    have hall : ∀ y ∈ Finset.range Δ, (x + (y : ZMod (2 ^ L)) - A).val < W + Δ := fun y hy => by
      have hy_lt : y < Δ := Finset.mem_range.mp hy
      rw [show x + (y : ZMod (2 ^ L)) - A = (x - A) + (y : ZMod (2 ^ L)) by ring,
        ZMod.val_add, ZMod.val_natCast_of_lt (by omega : y < 2 ^ L),
        Nat.mod_eq_of_lt (by omega : (x - A).val + y < 2 ^ L)]
      omega
    have hsum : (∑ y ∈ Finset.range Δ,
        if (x + (y : ZMod (2 ^ L)) - A).val < W + Δ then (1 : ℝ) else 0) = (Δ : ℝ) := by
      rw [Finset.sum_congr rfl fun y hy => ite_eq_left (hall y hy)]; simp
    rw [hsum, one_div_mul_cancel (by positivity : (Δ : ℝ) ≠ 0)]
  · rw [ite_eq_right hmem]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

private lemma trapKernel_lower_sandwich {L Δ W : ℕ} (A x : ZMod (2 ^ L))
    (hΔ : 1 ≤ Δ) (hΔW : Δ ≤ W) (hW_le : W ≤ 2 ^ L) :
    trapKernel L Δ (W - Δ) (A + (Δ : ZMod (2 ^ L))) x ≤
      (if (x - A).val < W then (1 : ℝ) else 0) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  unfold trapKernel
  by_cases hmem : (x - A).val < W
  · rw [ite_eq_left hmem]
    have hsum : (∑ y ∈ Finset.range Δ,
        if (x + (y : ZMod (2 ^ L)) - (A + (Δ : ZMod (2 ^ L)))).val < W - Δ
        then (1 : ℝ) else 0) ≤ (Δ : ℝ) :=
      (Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num :
        _ ≤ ∑ _y ∈ Finset.range Δ, (1 : ℝ)).trans_eq (by simp)
    calc (1 / (Δ : ℝ)) * _ ≤ (1 / (Δ : ℝ)) * (Δ : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity : (Δ : ℝ) ≠ 0)
  · rw [ite_eq_right hmem]
    have hnone : ∀ y ∈ Finset.range Δ,
        ¬ ((x + (y : ZMod (2 ^ L)) - (A + (Δ : ZMod (2 ^ L)))).val < W - Δ) := fun y hy hlt => by
      have hy_lt : y < Δ := Finset.mem_range.mp hy
      set z := x + (y : ZMod (2 ^ L)) - (A + (Δ : ZMod (2 ^ L)))
      have hre : x - A = z + ((Δ - y : ℕ) : ZMod (2 ^ L)) := by
        dsimp only [z]; rw [Nat.cast_sub hy_lt.le]; ring
      exact hmem (by
        rw [hre, ZMod.val_add, ZMod.val_natCast_of_lt (by omega : Δ - y < 2 ^ L),
          Nat.mod_eq_of_lt (by omega : z.val + (Δ - y) < 2 ^ L)]
        omega)
    rw [Finset.sum_eq_zero fun y hy => ite_eq_right (hnone y hy), mul_zero]

private lemma trapKernel_fourier_eq {L Δ M : ℕ} (_hΔ : 1 ≤ Δ) (hM : M ≤ 2 ^ L)
    (A x : ZMod (2 ^ L)) :
    ((trapKernel L Δ M A x : ℝ) : ℂ) = ∑ r : ZMod (2 ^ L), trapCoeff L Δ M A r * addCharB L (r * x) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hind : ∀ y : ℕ,
      ((if (x + (y : ZMod (2 ^ L)) - A).val < M then (1 : ℝ) else 0 : ℝ) : ℂ) =
      ((1 / ((2 ^ L : ℕ) : ℝ) : ℝ) : ℂ) * ∑ u ∈ Finset.range M, ∑ r : ZMod (2 ^ L),
        addCharB L (r * (x + (y : ZMod (2 ^ L)) - A - (u : ZMod (2 ^ L)))) := fun y => by
    have ht : ∀ u : ℕ,
        ((1 / ((2 ^ L : ℕ) : ℝ) : ℝ) : ℂ) * ∑ r : ZMod (2 ^ L),
          addCharB L (r * (x + (y : ZMod (2 ^ L)) - A - (u : ZMod (2 ^ L)))) =
        if x + (y : ZMod (2 ^ L)) - A - (u : ZMod (2 ^ L)) = 0 then (1 : ℂ) else 0 := fun u => by
      rw [zmod_fourier_orthogonality]
      split_ifs
      · have hne : ((2 ^ L : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        push_cast; field_simp [hne]
      · simp
    rw [Finset.mul_sum]; simp_rw [ht]
    by_cases hlt : (x + (y : ZMod (2 ^ L)) - A).val < M
    · rw [ite_eq_left hlt, Complex.ofReal_one, Finset.sum_eq_single (x + (y : ZMod (2 ^ L)) - A).val]
      · simp
      · intro u hu hne; rw [ite_eq_right]; intro hz
        have hv := congrArg ZMod.val (sub_eq_zero.mp hz)
        rw [ZMod.val_natCast_of_lt (by have := Finset.mem_range.mp hu; omega)] at hv
        exact hne hv.symm
      · intro hm; exact False.elim (hm (Finset.mem_range.mpr hlt))
    · rw [ite_eq_right hlt, Complex.ofReal_zero, eq_comm]
      refine Finset.sum_eq_zero fun u hu => ite_eq_right fun hz => ?_
      have hv := congrArg ZMod.val (sub_eq_zero.mp hz)
      rw [ZMod.val_natCast_of_lt (by have := Finset.mem_range.mp hu; omega)] at hv
      exact hlt (hv ▸ Finset.mem_range.mp hu)
  unfold trapKernel; push_cast; simp_rw [hind, ← Finset.mul_sum]
  have hfac : ∀ (y u : ℕ) (r : ZMod (2 ^ L)),
      addCharB L (r * (x + (y : ZMod (2 ^ L)) - A - (u : ZMod (2 ^ L)))) =
      addCharB L (-r * A) * addCharB L (r * (y : ZMod (2 ^ L))) *
        addCharB L (-r * (u : ZMod (2 ^ L))) * addCharB L (r * x) := fun y u r => by
    rw [← addCharB_add, ← addCharB_add, ← addCharB_add]; congr 1; ring
  have hswap :
      ∑ y ∈ Finset.range Δ, ∑ u ∈ Finset.range M, ∑ r : ZMod (2 ^ L),
        addCharB L (r * (x + (y : ZMod (2 ^ L)) - A - (u : ZMod (2 ^ L)))) =
      ∑ r : ZMod (2 ^ L), addCharB L (-r * A) *
        (∑ y ∈ Finset.range Δ, addCharB L (r * (y : ZMod (2 ^ L)))) *
        (∑ u ∈ Finset.range M, addCharB L (-r * (u : ZMod (2 ^ L)))) * addCharB L (r * x) := by
    simp_rw [hfac]
    calc _ = ∑ y ∈ Finset.range Δ, ∑ r : ZMod (2 ^ L), ∑ u ∈ Finset.range M,
            addCharB L (-r * A) * addCharB L (r * (y : ZMod (2 ^ L))) *
              addCharB L (-r * (u : ZMod (2 ^ L))) * addCharB L (r * x) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : ZMod (2 ^ L), ∑ y ∈ Finset.range Δ, ∑ u ∈ Finset.range M,
            addCharB L (-r * A) * addCharB L (r * (y : ZMod (2 ^ L))) *
              addCharB L (-r * (u : ZMod (2 ^ L))) * addCharB L (r * x) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun r _ => by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            congr 1; rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hswap]
  have hsc : (1 / (Δ : ℂ)) * ((1 / ((2 ^ L : ℕ) : ℝ) : ℝ) : ℂ) =
      ((1 / ((Δ * 2 ^ L : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [← mul_assoc, hsc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by dsimp only [trapCoeff]; ring

private lemma norm_trapCoeff_le {L Δ M s : ℕ} (hL : 1 ≤ L) (hΔ : 1 ≤ Δ)
    (hs1 : 1 ≤ s) (hs_hi : s ≤ 2 ^ (L - 1)) (A : ZMod (2 ^ L)) :
    ‖trapCoeff L Δ M A (s : ZMod (2 ^ L))‖ ≤
      min (1 / (s : ℝ)) ((2 : ℝ) ^ L / (4 * (Δ : ℝ) * (s : ℝ) ^ 2)) := by
  unfold trapCoeff
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((Δ * 2 ^ L : ℕ) : ℝ)),
    norm_addCharB, mul_one]
  have hy_triv : ‖∑ y ∈ Finset.range Δ, addCharB L ((s : ZMod (2 ^ L)) * (y : ZMod (2 ^ L)))‖ ≤ (Δ : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp_rw [norm_addCharB]; simp)
  have hy_geo : ‖∑ y ∈ Finset.range Δ, addCharB L ((s : ZMod (2 ^ L)) * (y : ZMod (2 ^ L)))‖ ≤
      (2 : ℝ) ^ L / (2 * (s : ℝ)) := by
    have hc : ∀ y : ℕ, (s : ZMod (2 ^ L)) * (y : ZMod (2 ^ L)) = ((s * y : ℕ) : ZMod (2 ^ L)) :=
      fun y => (Nat.cast_mul s y).symm
    simp_rw [hc]; exact norm_geom_sum_addCharB_le hL hs1 hs_hi
  have hu_geo : ‖∑ u ∈ Finset.range M, addCharB L (-(s : ZMod (2 ^ L)) * (u : ZMod (2 ^ L)))‖ ≤
      (2 : ℝ) ^ L / (2 * (s : ℝ)) := by
    have hconj : ∑ u ∈ Finset.range M, addCharB L (-(s : ZMod (2 ^ L)) * (u : ZMod (2 ^ L))) =
        star (∑ u ∈ Finset.range M, addCharB L ((s * u : ℕ) : ZMod (2 ^ L))) := by
      rw [star_sum]; exact Finset.sum_congr rfl fun u _ => by rw [neg_mul, addCharB_neg, Nat.cast_mul]
    rw [hconj, norm_star]; exact norm_geom_sum_addCharB_le hL hs1 hs_hi
  have hΔ0 : (Δ : ℝ) ≠ 0 := by positivity
  have hN0 : (2 : ℝ) ^ L ≠ 0 := by positivity
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  refine le_min ?_ ?_
  · calc (1 / ((Δ * 2 ^ L : ℕ) : ℝ)) * _ * _
        ≤ (1 / ((Δ * 2 ^ L : ℕ) : ℝ)) * (Δ : ℝ) * ((2 : ℝ) ^ L / (2 * (s : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy_triv (by positivity)) hu_geo (norm_nonneg _) (by positivity)
      _ = 1 / (2 * (s : ℝ)) := by push_cast; field_simp [hΔ0, hN0]
      _ ≤ 1 / (s : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · calc (1 / ((Δ * 2 ^ L : ℕ) : ℝ)) * _ * _
        ≤ (1 / ((Δ * 2 ^ L : ℕ) : ℝ)) * ((2 : ℝ) ^ L / (2 * (s : ℝ))) * ((2 : ℝ) ^ L / (2 * (s : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy_geo (by positivity)) hu_geo (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ L / (4 * (Δ : ℝ) * (s : ℝ) ^ 2) := by push_cast; field_simp [hΔ0, hN0, hs0]; ring

private lemma norm_trapCoeff_neg (L Δ M s : ℕ) (A : ZMod (2 ^ L)) :
    ‖trapCoeff L Δ M A (-(s : ZMod (2 ^ L)))‖ = ‖trapCoeff L Δ M A (s : ZMod (2 ^ L))‖ := by
  unfold trapCoeff
  have hy : ∑ y ∈ Finset.range Δ, addCharB L (-(s : ZMod (2 ^ L)) * (y : ZMod (2 ^ L))) =
      star (∑ y ∈ Finset.range Δ, addCharB L ((s : ZMod (2 ^ L)) * (y : ZMod (2 ^ L)))) := by
    rw [star_sum]; exact Finset.sum_congr rfl fun y _ => by rw [neg_mul, addCharB_neg]
  have hu : ∑ u ∈ Finset.range M, addCharB L (- -(s : ZMod (2 ^ L)) * (u : ZMod (2 ^ L))) =
      star (∑ u ∈ Finset.range M, addCharB L (-(s : ZMod (2 ^ L)) * (u : ZMod (2 ^ L)))) := by
    rw [star_sum]; exact Finset.sum_congr rfl fun u _ => by
      rw [neg_neg, show -(s : ZMod (2 ^ L)) * (u : ZMod (2 ^ L)) =
        -((s : ZMod (2 ^ L)) * (u : ZMod (2 ^ L))) by ring, addCharB_neg, star_star]
  rw [hy, hu]; simp only [norm_mul, norm_addCharB, mul_one, norm_star]

private lemma sum_zmod_erase_zero_le_two_half {L : ℕ} (hL : 1 ≤ L)
    (g : ZMod (2 ^ L) → ℝ) (hg_nn : ∀ r, 0 ≤ g r) (hg_sym : ∀ s : ℕ, g (-(s : ZMod (2 ^ L))) = g (s : ZMod (2 ^ L))) :
    ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), g r ≤
      2 * ∑ s ∈ (Finset.Icc 1 (2 ^ (L - 1)) : Finset ℕ), g (s : ZMod (2 ^ L)) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  let half : Finset ℕ := Finset.Icc 1 (2 ^ (L - 1))
  have hhalf_eq : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', show L - 1 + 1 = L by omega]
  have hcov : Finset.univ.erase (0 : ZMod (2 ^ L)) ⊆
      (half.image fun s : ℕ => (s : ZMod (2 ^ L))) ∪ (half.image fun s : ℕ => -(s : ZMod (2 ^ L))) := by
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
    have hv_pos : 1 ≤ r.val := Nat.pos_of_ne_zero fun h0 => hr0 ((ZMod.val_eq_zero r).mp h0)
    have hv_lt : r.val < 2 ^ L := r.val_lt
    by_cases hle : r.val ≤ 2 ^ (L - 1)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨r.val, Finset.mem_Icc.mpr ⟨hv_pos, hle⟩, ZMod.natCast_zmod_val r⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨2 ^ L - r.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
      rw [Nat.cast_sub hv_lt.le, ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_zmod_val]
  have hunion : ∀ A B : Finset (ZMod (2 ^ L)), ∑ x ∈ A ∪ B, g x ≤ ∑ x ∈ A, g x + ∑ x ∈ B, g x := by
    intro A B
    have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g)
    have hi : 0 ≤ ∑ x ∈ A ∩ B, g x := Finset.sum_nonneg fun _ _ => hg_nn _
    linarith
  have hinj1 : Set.InjOn (fun s : ℕ => (s : ZMod (2 ^ L))) (half : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  have hinj2 : Set.InjOn (fun s : ℕ => -(s : ZMod (2 ^ L))) (half : Set ℕ) := by
    intro a ha b hb hab; exact hinj1 ha hb (neg_injective hab)
  have h1 : ∑ r ∈ half.image (fun s : ℕ => (s : ZMod (2 ^ L))), g r =
      ∑ s ∈ half, g (s : ZMod (2 ^ L)) := Finset.sum_image hinj1
  have h2 : ∑ r ∈ half.image (fun s : ℕ => -(s : ZMod (2 ^ L))), g r =
      ∑ s ∈ half, g (-(s : ZMod (2 ^ L))) := Finset.sum_image hinj2
  have h2_eq : ∑ s ∈ half, g (-(s : ZMod (2 ^ L))) = ∑ s ∈ half, g (s : ZMod (2 ^ L)) :=
    Finset.sum_congr rfl fun s _ => hg_sym s
  calc ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), g r
      ≤ ∑ r ∈ (half.image fun s : ℕ => (s : ZMod (2 ^ L))) ∪
          (half.image fun s : ℕ => -(s : ZMod (2 ^ L))), g r :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => hg_nn _
    _ ≤ (∑ r ∈ half.image fun s : ℕ => (s : ZMod (2 ^ L)), g r) +
        (∑ r ∈ half.image fun s : ℕ => -(s : ZMod (2 ^ L)), g r) := hunion _ _
    _ = _ := by rw [h1, h2, h2_eq]; dsimp only [half]; ring

private lemma norm_ballotNu_le_one (L : ℕ) (z : ZMod (2 ^ L)) : ‖ballotNu 0 0 L z‖ ≤ 1 := by
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
  unfold ballotNu ballotFourierSum
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcnt_pos.le]
  calc ‖∑ w ∈ ballotFinset 0 0 L, addCharB L (z * zPreimage L w)‖ / (ballotCount 0 0 L : ℝ)
      ≤ (∑ w ∈ ballotFinset 0 0 L, ‖addCharB L (z * zPreimage L w)‖) / (ballotCount 0 0 L : ℝ) :=
        div_le_div_of_nonneg_right (norm_sum_le _ _) hcnt_pos.le
    _ = 1 := by
        simp_rw [norm_addCharB, Finset.sum_const, nsmul_eq_mul, mul_one]
        change ((ballotFinset 0 0 L).card : ℝ) / (ballotCount 0 0 L : ℝ) = 1
        rw [show (ballotFinset 0 0 L).card = ballotCount 0 0 L from rfl, div_self hcnt_pos.ne']

private lemma ballot_trapKernel_avg_err {L Δ M R : ℕ} {c : ℤ}
    (hL : 2 ≤ L) (hΔ : 1 ≤ Δ) (hM : M ≤ 2 ^ L)
    (hR1 : 1 ≤ R) (hR_hi : R ≤ 2 ^ (L - 2))
    (A : ZMod (2 ^ L)) :
    |(∑ w ∈ ballotFinset 0 0 L, trapKernel L Δ M A ((c : ZMod (2 ^ L)) * zPreimage L w)) /
        (ballotCount 0 0 L : ℝ) - (M : ℝ) / (2 : ℝ) ^ L| ≤
      (2 : ℝ) ^ L / ((Δ : ℝ) * (R : ℝ)) +
        2 * (1 + Real.log (R : ℝ)) *
          ((Finset.Icc 1 R).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩⟩
            (fun r => ‖ballotNu 0 0 L ((c * (r : ℤ) : ℤ) : ZMod (2 ^ L))‖)) := by
  haveI : NeZero (2 ^ L) := ⟨by positivity⟩
  have hR_half : R ≤ 2 ^ (L - 1) := hR_hi.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have havg : (((∑ w ∈ ballotFinset 0 0 L,
        trapKernel L Δ M A ((c : ZMod (2 ^ L)) * zPreimage L w)) / (ballotCount 0 0 L : ℝ) : ℝ) : ℂ) =
      ∑ r : ZMod (2 ^ L), trapCoeff L Δ M A r * ballotNu 0 0 L (r * (c : ZMod (2 ^ L))) := by
    push_cast; simp_rw [trapKernel_fourier_eq hΔ hM A]; rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold ballotNu ballotFourierSum
    have hrw : ∀ w, trapCoeff L Δ M A r * addCharB L (r * ((c : ZMod (2 ^ L)) * zPreimage L w)) =
        trapCoeff L Δ M A r * addCharB L ((r * (c : ZMod (2 ^ L))) * zPreimage L w) := fun w => by
      congr 2; ring
    simp_rw [hrw, ← Finset.mul_sum, mul_div_assoc, Complex.ofReal_natCast]
  have hc0 : trapCoeff L Δ M A 0 = (((M : ℝ) / (2 : ℝ) ^ L : ℝ) : ℂ) := by
    unfold trapCoeff
    simp only [neg_zero, zero_mul, addCharB_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    have hΔ_ne : (Δ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN_ne : ((2 ^ L : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    push_cast; field_simp [hΔ_ne, hN_ne]
  have hdiff_c :
      (((∑ w ∈ ballotFinset 0 0 L,
          trapKernel L Δ M A ((c : ZMod (2 ^ L)) * zPreimage L w)) / (ballotCount 0 0 L : ℝ) -
        (M : ℝ) / (2 : ℝ) ^ L : ℝ) : ℂ) =
      ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
        trapCoeff L Δ M A r * ballotNu 0 0 L (r * (c : ZMod (2 ^ L))) := by
    rw [Complex.ofReal_sub, havg, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (2 ^ L))),
      zero_mul, ballotNu_zero_freq (by decide : 2 ^ 0 ≤ 3 ^ 0), mul_one, hc0, add_sub_cancel_left]
  let g : ZMod (2 ^ L) → ℝ := fun r => ‖trapCoeff L Δ M A r‖ * ‖ballotNu 0 0 L (r * (c : ZMod (2 ^ L)))‖
  have hg_sym : ∀ s : ℕ, g (-(s : ZMod (2 ^ L))) = g (s : ZMod (2 ^ L)) := fun s => by
    dsimp only [g]
    rw [norm_trapCoeff_neg,
      show -(s : ZMod (2 ^ L)) * (c : ZMod (2 ^ L)) = -((s : ZMod (2 ^ L)) * (c : ZMod (2 ^ L))) by ring,
      norm_ballotNu_neg_eq]
  have hpair := sum_zmod_erase_zero_le_two_half (by omega : 1 ≤ L) g (fun _ => by positivity) hg_sym
  let supNu : ℝ := (Finset.Icc 1 R).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩⟩
    (fun r => ‖ballotNu 0 0 L ((c * (r : ℤ) : ℤ) : ZMod (2 ^ L))‖)
  have hlow : ∑ s ∈ Finset.Icc 1 R, g (s : ZMod (2 ^ L)) ≤ (1 + Real.log (R : ℝ)) * supNu := by
    have hsup_nn : 0 ≤ supNu :=
      (norm_nonneg (ballotNu 0 0 L ((c * (1 : ℤ) : ℤ) : ZMod (2 ^ L)))).trans
        (Finset.le_sup' (fun r : ℕ => ‖ballotNu 0 0 L ((c * (r : ℤ) : ℤ) : ZMod (2 ^ L))‖)
          (Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩))
    calc _ ≤ ∑ s ∈ Finset.Icc 1 R, (1 / (s : ℝ)) * supNu := Finset.sum_le_sum fun s hs => by
          have hs' := Finset.mem_Icc.mp hs
          dsimp only [g]
          rw [show (s : ZMod (2 ^ L)) * (c : ZMod (2 ^ L)) = ((c * (s : ℤ) : ℤ) : ZMod (2 ^ L))
            by push_cast; ring]
          exact mul_le_mul ((norm_trapCoeff_le (by omega) hΔ hs'.1 (hs'.2.trans hR_half) A).trans
            (min_le_left _ _))
            (Finset.le_sup' (fun r : ℕ => ‖ballotNu 0 0 L ((c * (r : ℤ) : ℤ) : ZMod (2 ^ L))‖) hs)
            (norm_nonneg _) (by positivity)
      _ = (∑ s ∈ Finset.Icc 1 R, (1 : ℝ) / (s : ℝ)) * supNu := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + Real.log (R : ℝ)) * supNu := mul_le_mul_of_nonneg_right (harmonic_sum_le_one_add_log hR1) hsup_nn
  have htail : ∑ s ∈ Finset.Ioc R (2 ^ (L - 1)), g (s : ZMod (2 ^ L)) ≤
      (2 : ℝ) ^ L / (4 * (Δ : ℝ) * (R : ℝ)) := by
    calc _ ≤ ∑ s ∈ Finset.Ioc R (2 ^ (L - 1)), ((2 : ℝ) ^ L / (4 * (Δ : ℝ))) * (1 / ((s : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun s hs => by
            have hs' := Finset.mem_Ioc.mp hs
            dsimp only [g]
            have h1 : ‖trapCoeff L Δ M A (s : ZMod (2 ^ L))‖ ≤
                (2 : ℝ) ^ L / (4 * (Δ : ℝ) * (s : ℝ) ^ 2) :=
              (norm_trapCoeff_le (by omega) hΔ (by omega) hs'.2 A).trans (min_le_right _ _)
            have h2 : ‖ballotNu 0 0 L ((s : ZMod (2 ^ L)) * (c : ZMod (2 ^ L)))‖ ≤ 1 :=
              norm_ballotNu_le_one L _
            have hΔ0 : (Δ : ℝ) ≠ 0 := by positivity
            have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
            calc ‖trapCoeff L Δ M A (s : ZMod (2 ^ L))‖ * ‖ballotNu 0 0 L ((s : ZMod (2 ^ L)) * (c : ZMod (2 ^ L)))‖
                ≤ ((2 : ℝ) ^ L / (4 * (Δ : ℝ) * (s : ℝ) ^ 2)) * 1 :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ = ((2 : ℝ) ^ L / (4 * (Δ : ℝ))) * (1 / ((s : ℝ) ^ 2)) := by
                  field_simp [hΔ0, hs0]
      _ = ((2 : ℝ) ^ L / (4 * (Δ : ℝ))) * ∑ s ∈ Finset.Ioc R (2 ^ (L - 1)), (1 : ℝ) / ((s : ℝ) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ L / (4 * (Δ : ℝ))) * (1 / (R : ℝ)) :=
          mul_le_mul_of_nonneg_left (inv_sq_tail_le hR1 hR_half) (by positivity)
      _ = (2 : ℝ) ^ L / (4 * (Δ : ℝ) * (R : ℝ)) := by ring
  have hsplit : Finset.Icc 1 (2 ^ (L - 1)) = Finset.Icc 1 R ∪ Finset.Ioc R (2 ^ (L - 1)) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 R) (Finset.Ioc R (2 ^ (L - 1))) :=
    Finset.disjoint_left.mpr fun s h1 h2 => by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  have hfinal_c : |(∑ w ∈ ballotFinset 0 0 L,
        trapKernel L Δ M A ((c : ZMod (2 ^ L)) * zPreimage L w)) / (ballotCount 0 0 L : ℝ) -
        (M : ℝ) / (2 : ℝ) ^ L| =
      ‖∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
        trapCoeff L Δ M A r * ballotNu 0 0 L (r * (c : ZMod (2 ^ L)))‖ := by
    rw [← hdiff_c, Complex.norm_real, Real.norm_eq_abs]
  rw [hfinal_c]
  have hle_sum : ‖∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
        trapCoeff L Δ M A r * ballotNu 0 0 L (r * (c : ZMod (2 ^ L)))‖ ≤
      2 * ∑ s ∈ (Finset.Icc 1 (2 ^ (L - 1)) : Finset ℕ), g (s : ZMod (2 ^ L)) :=
    ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)).trans hpair
  rw [hsplit, Finset.sum_union hdisj] at hle_sum
  have htail_r : 2 * ((2 : ℝ) ^ L / (4 * (Δ : ℝ) * (R : ℝ))) ≤ (2 : ℝ) ^ L / ((Δ : ℝ) * (R : ℝ)) := by
    have heq : 2 * ((2 : ℝ) ^ L / (4 * (Δ : ℝ) * (R : ℝ))) = (2 : ℝ) ^ L / (2 * (Δ : ℝ) * (R : ℝ)) := by
      have hΔ0 : (Δ : ℝ) ≠ 0 := by positivity
      have hR0 : (R : ℝ) ≠ 0 := by positivity
      field_simp [hΔ0, hR0]; ring
    rw [heq]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  linarith

/-- **Unconditional (`0`-Axiom) Discrete Two-Window Trapezoid Discrepancy Inequality on `C_L`:**
For any `L ≥ 2`, `c : ℤ`, modular arc `I(A, W)` (`W ≤ 2^L`), smoothing `1 ≤ Δ ≤ 2^(L - 2)`,
and Fourier cutoff `1 ≤ R ≤ 2^(L - 2)`. -/
theorem ballot_arc_discrepancy_le_trapezoid {L Δ R W : ℕ} {c : ℤ}
    (hL : 2 ≤ L) (hΔ1 : 1 ≤ Δ) (_hΔ_hi : Δ ≤ 2 ^ (L - 2))
    (hR1 : 1 ≤ R) (hR_hi : R ≤ 2 ^ (L - 2)) (hW : W ≤ 2 ^ L)
    (A : ZMod (2 ^ L)) :
    |(((ballotFinset 0 0 L).filter
        (fun w => ((c : ZMod (2 ^ L)) * zPreimage L w - A).val < W)).card : ℝ) /
        (ballotCount 0 0 L : ℝ) - (W : ℝ) / (2 : ℝ) ^ L| ≤
      2 * (Δ : ℝ) / (2 : ℝ) ^ L + (2 : ℝ) ^ L / ((Δ : ℝ) * (R : ℝ)) +
        2 * (1 + Real.log (R : ℝ)) *
          ((Finset.Icc 1 R).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩⟩
            (fun r => ‖ballotNu 0 0 L ((c * (r : ℤ) : ℤ) : ZMod (2 ^ L))‖)) := by
  haveI : NeZero (2 ^ L) := ⟨by positivity⟩
  set cnt : ℝ := (ballotCount 0 0 L : ℝ)
  have hcnt_pos : 0 < cnt := by
    change (0 : ℝ) < (ballotCount 0 0 L : ℝ)
    exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
  have hN_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  set freqCard : ℝ := (((ballotFinset 0 0 L).filter
    (fun w => ((c : ZMod (2 ^ L)) * zPreimage L w - A).val < W)).card : ℝ)
  have hfreq_eq : freqCard =
      ∑ w ∈ ballotFinset 0 0 L, if ((c : ZMod (2 ^ L)) * zPreimage L w - A).val < W then (1 : ℝ) else 0 := by
    simp [freqCard, Finset.sum_boole]
  set E_err : ℝ := (2 : ℝ) ^ L / ((Δ : ℝ) * (R : ℝ)) +
    2 * (1 + Real.log (R : ℝ)) *
      ((Finset.Icc 1 R).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩⟩
        (fun r => ‖ballotNu 0 0 L ((c * (r : ℤ) : ℤ) : ZMod (2 ^ L))‖))
  have hE_nn : 0 ≤ E_err := by
    have hlog_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR1)
    have hsup_nn : 0 ≤ (Finset.Icc 1 R).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩⟩
        (fun r => ‖ballotNu 0 0 L ((c * (r : ℤ) : ℤ) : ZMod (2 ^ L))‖) :=
      (norm_nonneg (ballotNu 0 0 L ((c * (1 : ℤ) : ℤ) : ZMod (2 ^ L)))).trans
        (Finset.le_sup' (fun r : ℕ => ‖ballotNu 0 0 L ((c * (r : ℤ) : ℤ) : ZMod (2 ^ L))‖)
          (Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩))
    have h1 : 0 ≤ (2 : ℝ) ^ L / ((Δ : ℝ) * (R : ℝ)) := by positivity
    have h2 : 0 ≤ 2 * (1 + Real.log (R : ℝ)) *
        ((Finset.Icc 1 R).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩⟩
          (fun r => ‖ballotNu 0 0 L ((c * (r : ℤ) : ℤ) : ZMod (2 ^ L))‖)) := by positivity
    dsimp only [E_err]; linarith
  have hub : freqCard / cnt - (W : ℝ) / (2 : ℝ) ^ L ≤ (Δ : ℝ) / (2 : ℝ) ^ L + E_err := by
    by_cases hhi : W + Δ ≤ 2 ^ L
    · have hle : freqCard ≤
          ∑ w ∈ ballotFinset 0 0 L, trapKernel L Δ (W + Δ) A ((c : ZMod (2 ^ L)) * zPreimage L w) := by
        rw [hfreq_eq]; exact Finset.sum_le_sum fun w _ => trapKernel_upper_sandwich A _ hΔ1 hhi
      have havg := (abs_le.mp (ballot_trapKernel_avg_err (c := c) hL hΔ1 hhi hR1 hR_hi A)).2
      have hdiv := div_le_div_of_nonneg_right hle hcnt_pos.le
      rw [Nat.cast_add, add_div] at havg; linarith
    · have hf_le : freqCard / cnt ≤ 1 := by
        refine (div_le_one hcnt_pos).mpr ?_
        change (((ballotFinset 0 0 L).filter _).card : ℝ) ≤ (ballotCount 0 0 L : ℝ)
        exact_mod_cast (Finset.card_filter_le _ _)
      have hW_gt : (2 : ℝ) ^ L - (Δ : ℝ) ≤ (W : ℝ) := by
        have h1 : (2 : ℝ) ^ L ≤ (W : ℝ) + (Δ : ℝ) := by
          have hn : 2 ^ L ≤ W + Δ := by omega
          exact_mod_cast hn
        linarith
      have : 1 - (W : ℝ) / (2 : ℝ) ^ L ≤ (Δ : ℝ) / (2 : ℝ) ^ L := by
        rw [show (1 : ℝ) - (W : ℝ) / (2 : ℝ) ^ L = ((2 : ℝ) ^ L - (W : ℝ)) / (2 : ℝ) ^ L
          by field_simp [hN_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
      linarith
  have hlb : -((Δ : ℝ) / (2 : ℝ) ^ L + E_err) ≤ freqCard / cnt - (W : ℝ) / (2 : ℝ) ^ L := by
    by_cases hlo : Δ ≤ W
    · have hge : ∑ w ∈ ballotFinset 0 0 L,
            trapKernel L Δ (W - Δ) (A + (Δ : ZMod (2 ^ L))) ((c : ZMod (2 ^ L)) * zPreimage L w) ≤ freqCard := by
        rw [hfreq_eq]; exact Finset.sum_le_sum fun w _ => trapKernel_lower_sandwich A _ hΔ1 hlo hW
      have havg := (abs_le.mp (ballot_trapKernel_avg_err (c := c) hL hΔ1 (by omega : W - Δ ≤ 2 ^ L)
        hR1 hR_hi (A + (Δ : ZMod (2 ^ L))))).1
      have hdiv := div_le_div_of_nonneg_right hge hcnt_pos.le
      rw [Nat.cast_sub hlo, sub_div] at havg; linarith
    · have hf_nn : 0 ≤ freqCard / cnt := by positivity
      have hW_le_Δ : (W : ℝ) / (2 : ℝ) ^ L ≤ (Δ : ℝ) / (2 : ℝ) ^ L :=
        div_le_div_of_nonneg_right (by
          have hn : W ≤ Δ := by omega
          exact_mod_cast hn) hN_pos.le
      linarith
  have h2 : 2 * (Δ : ℝ) / (2 : ℝ) ^ L = (Δ : ℝ) / (2 : ℝ) ^ L + (Δ : ℝ) / (2 : ℝ) ^ L := by ring
  have hΔ_div_nn : 0 ≤ (Δ : ℝ) / (2 : ℝ) ^ L := by positivity
  have hgoal_eq : 2 * (Δ : ℝ) / (2 : ℝ) ^ L + (2 : ℝ) ^ L / ((Δ : ℝ) * (R : ℝ)) +
      2 * (1 + Real.log (R : ℝ)) *
        ((Finset.Icc 1 R).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩⟩
          (fun r => ‖ballotNu 0 0 L ((c * (r : ℤ) : ℤ) : ZMod (2 ^ L))‖)) =
      2 * (Δ : ℝ) / (2 : ℝ) ^ L + E_err := by dsimp only [E_err]; ring
  rw [hgoal_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end CollatzAnalytic.BallotTrapezoidDiscrepancyBase

/- APAF Bioinformatics | BallotTrapezoidDiscrepancyBase.lean | Approved | 2026-12-20 -/
