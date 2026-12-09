/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import PostTaoBridge.PreExhaustionNegBinCore
import PostTaoBridge.TwistedMultiscaleL1Decay
import PostTaoBridge.TwistedRealGeomChernoff

/-!
# Track A4 (Module 2): Elementary Narrow Gaussian Negative-Binomial Window (Zero Stirling)

Establishes sharp polynomial lower bounds and polynomial tail-mass decay on the narrow
Gaussian drift window `|a - (2s - 1)| ≤ √((η / 2) * s * log s)` inside `canonicalDriftSlice s`
using purely elementary calculus (`deriv` monotonicity), consecutive Negative-Binomial ratios,
and quadratic MGF bounds (zero Stirling approximation):

1. **`negBinProb_peak_ge_inv_thirty_sqrt` & `negBinProb_gaussian_lower_bound`:**
   Proves `negBinProb s (2*s - 1) ≥ 1 / (30 √s)` (`256 ≤ s`) and
   `negBinProb s a ≥ (1 / (30 √s)) * exp(-(k^2 + k)/s)` on `k = |a - (2s - 1)| ≤ s/4`.
2. **`negBin_narrow_window_lower_and_tail_bounds`:**
   For every `η ∈ (0, 1/4)`, there exist `s₀ ≥ 256` and `C_nb > 0` such that for all `s ≥ s₀`:
   - every `a ∈ narrowDriftSlice η s` has `q_s(a) ≥ (1 / 30) * s^(-(1/2 + 3*η/4))`, and
   - the complement mass `∑_{a ∈ canonicalDriftSlice s \ narrowDriftSlice η s} q_s(a) ≤ C_nb * s^(-(η / 32))`.
-/

namespace PostTaoBridge.NegBinGaussianWindow

open scoped BigOperators Classical
open Real
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.UnifiedSyracuseFrontierBridge

noncomputable section

/-- Narrow Gaussian drift radius `⌊√((η / 2) · s · log s)⌋`. -/
def narrowDriftRadius (η : ℝ) (s : ℕ) : ℕ :=
  Nat.floor (Real.sqrt ((η / 2) * (s : ℝ) * Real.log (s : ℝ)))

/-- Narrow Gaussian sub-window of `canonicalDriftSlice s` around `2s - 1`. -/
def narrowDriftSlice (η : ℝ) (s : ℕ) : Finset ℕ :=
  (canonicalDriftSlice s).filter fun a =>
    Int.natAbs ((a : ℤ) - (2 * (s : ℤ) - 1)) ≤ narrowDriftRadius η s

/-! ## 1. Elementary Exponential & MGF Inequalities -/

theorem one_sub_ge_exp_neg_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  let g : ℝ → ℝ := fun x => (1 - x) * Real.exp (2 * x)
  have hderiv : ∀ x : ℝ, HasDerivAt g ((1 - 2 * x) * Real.exp (2 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      have hsub := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have h0 : (0 : ℝ) - 1 = -1 := by ring
      exact h0 ▸ hsub
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * x) * 2) x := by
      have hm : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 x := by
        have hm0 : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) ((2 : ℝ) * 1) x :=
          (hasDerivAt_id x).const_mul (2 : ℝ)
        exact hm0.congr_deriv (by ring)
      exact hm.exp
    have hm := h1.mul h2
    have heq : (-1) * Real.exp (2 * x) + (1 - x) * (Real.exp (2 * x) * 2) =
        (1 - 2 * x) * Real.exp (2 * x) := by ring
    exact heq ▸ hm
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      exact mul_nonneg (by linarith [hx.2]) (Real.exp_pos _).le
  have hgu : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu12⟩ hu0
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hgu
  rw [show (-2 * u : ℝ) = -(2 * u) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_iff₀ (Real.exp_pos (2 * u))]
  linarith

private lemma exp_le_one_add_add_two_thirds_sq {x : ℝ} (hx : |x| ≤ 1 / 4) :
    Real.exp x ≤ 1 + x + (2 / 3 : ℝ) * x ^ 2 := by
  have hx_bounds := abs_le.mp hx
  have hexp_q : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he_lt : Real.exp 1 < (4 / 3 : ℝ) ^ 4 := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢; linarith
    have hp : (Real.exp (1 / 4 : ℝ)) ^ 4 < (4 / 3 : ℝ) ^ 4 := by linarith
    exact le_of_lt ((pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : 4 ≠ 0)).mp hp)
  let h : ℝ → ℝ := fun t => 1 + t + (2 / 3 : ℝ) * t ^ 2 - Real.exp t
  let h' : ℝ → ℝ := fun t => 1 + (4 / 3 : ℝ) * t - Real.exp t
  have hd1 : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have hpow : HasDerivAt (fun u : ℝ => (2 / 3 : ℝ) * u ^ 2) ((4 / 3 : ℝ) * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul (2 / 3 : ℝ)
      have heq : (2 / 3 : ℝ) * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) = (4 / 3 : ℝ) * t := by norm_num; ring
      exact heq ▸ hp
    have hl := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add hpow
    have hc : (0 : ℝ) + 1 + (4 / 3 : ℝ) * t = 1 + (4 / 3 : ℝ) * t := by ring
    exact (hc ▸ hl).sub (hasDerivAt_exp t)
  have hd2 : ∀ t : ℝ, HasDerivAt h' ((4 / 3 : ℝ) - Real.exp t) t := by
    intro t
    have hm0 := (hasDerivAt_id t).const_mul (4 / 3 : ℝ)
    have hm1 : (4 / 3 : ℝ) * 1 = (4 / 3 : ℝ) := by ring
    have h1 := (hasDerivAt_const t (1 : ℝ)).add (hm1 ▸ hm0)
    have hc : (0 : ℝ) + (4 / 3 : ℝ) = (4 / 3 : ℝ) := by ring
    exact (hc ▸ h1).sub (hasDerivAt_exp t)
  have h'_mono : MonotoneOn h' (Set.Icc (-1 / 4 : ℝ) (1 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (Continuous.continuousOn (by fun_prop))
      (fun t _ => (hd2 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd2 t).deriv]
    linarith [Real.exp_le_exp.mpr ht.2.le, hexp_q]
  have h'_0 : h' 0 = 0 := by simp [h']
  have h0 : h 0 = 0 := by simp [h]
  have h_nn : 0 ≤ h x := by
    rcases le_or_gt 0 x with hx0 | hx0
    · have hpos_mono : MonotoneOn h (Set.Icc 0 (1 / 4)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4)) (Continuous.continuousOn (by fun_prop))
          (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [interior_Icc] at ht
        rw [(hd1 t).deriv]
        have := h'_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2.le⟩ ht.1.le
        linarith
      have hge := hpos_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx_bounds.2⟩ hx0
      linarith
    · have hneg_mono : MonotoneOn (-h) (Set.Icc (-1 / 4 : ℝ) 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (Continuous.continuousOn (by fun_prop))
          (fun t _ => (hd1 t).neg.differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [interior_Icc] at ht
        rw [(hd1 t).neg.deriv]
        have := h'_mono ⟨ht.1.le, by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩ ht.2.le
        linarith
      have hge := hneg_mono ⟨by linarith [hx_bounds.1], hx0.le⟩ ⟨by norm_num, le_rfl⟩ hx0.le
      change -h x ≤ -h 0 at hge
      linarith
  dsimp [h] at h_nn; linarith

theorem exp_add_exp_neg_sub_two_sq_le_two {t : ℝ} (ht : |t| ≤ 1 / 8) :
    Real.exp t + Real.exp (-t - 2 * t ^ 2) ≤ 2 := by
  have ht_b := abs_le.mp ht
  have ht14 : |t| ≤ 1 / 4 := by linarith
  have hy14 : |-t - 2 * t ^ 2| ≤ 1 / 4 := by
    rw [abs_le]
    have hsq0 : 0 ≤ t ^ 2 := sq_nonneg t
    have hsq : t ^ 2 ≤ 1 / 64 := by nlinarith
    constructor <;> linarith
  have h1 := exp_le_one_add_add_two_thirds_sq ht14
  have h2 := exp_le_one_add_add_two_thirds_sq hy14
  have hpoly : 1 + t + (2 / 3 : ℝ) * t ^ 2 + (1 + (-t - 2 * t ^ 2) + (2 / 3 : ℝ) * (-t - 2 * t ^ 2) ^ 2) =
      2 - (t ^ 2 / 3) * (2 - 8 * t - 8 * t ^ 2) := by ring
  have hpos_f : 0 ≤ (t ^ 2 / 3) * (2 - 8 * t - 8 * t ^ 2) := by
    have hsq_le : t ^ 2 ≤ 1 / 64 := by nlinarith
    have h8t : 8 * t ≤ 1 := by linarith
    exact mul_nonneg (by positivity) (by linarith)
  linarith

/-! ## 2. Exponential Two-Sided Tail & Gaussian Peak Lower Bounds -/

private lemma list_map_exp_prod (c : ℝ) (l : List ℕ) :
    (l.map fun a : ℕ => Real.exp (c * ((a : ℝ) - 2))).prod =
      Real.exp (c * ((l.sum : ℝ) - 2 * (l.length : ℝ))) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, ih, ← Real.exp_add]
    congr 1; push_cast; ring

private lemma geomRealExpect_exp_step_mgf {u : ℝ} (hu : |u| ≤ 1 / 8) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * Real.exp (u * (((k + 1 : ℕ) : ℝ) - 2))) ∧
      geomRealExpect (fun a : ℕ => Real.exp (u * ((a : ℝ) - 2))) ≤ Real.exp (2 * u ^ 2) := by
  have hu_b := abs_le.mp hu
  have hexp_lt2 : Real.exp u < 2 := by
    have h1 := exp_le_one_add_add_two_thirds_sq (show |u| ≤ 1 / 4 by rw [abs_le]; constructor <;> linarith)
    have hsq : u ^ 2 ≤ 1 / 64 := by nlinarith
    linarith
  have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * Real.exp (u * (((k + 1 : ℕ) : ℝ) - 2))) =
      fun k => ((1 / 2 : ℝ) * Real.exp (-u)) * ((1 / 2 : ℝ) * Real.exp u) ^ k := by
    funext k
    have heq_arg : u * (((k + 1 : ℕ) : ℝ) - 2) = (-u) + (k : ℝ) * u := by push_cast; ring
    rw [pow_succ', heq_arg, Real.exp_add, Real.exp_nat_mul, mul_pow]
    ring
  have hr_nn : 0 ≤ (1 / 2 : ℝ) * Real.exp u := by positivity
  have hr_lt1 : (1 / 2 : ℝ) * Real.exp u < 1 := by linarith
  have hsum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * Real.exp (u * (((k + 1 : ℕ) : ℝ) - 2))) := by
    rw [hrew]; exact (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
  refine ⟨hsum, ?_⟩
  unfold geomRealExpect
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
  have hmgf := exp_add_exp_neg_sub_two_sq_le_two hu
  have h2m_pos : 0 < 2 - Real.exp u := by linarith
  have hfrac : (1 / 2 : ℝ) * Real.exp (-u) * (1 - (1 / 2 : ℝ) * Real.exp u)⁻¹ =
      Real.exp (-u) / (2 - Real.exp u) := by
    field_simp [h2m_pos.ne']
  rw [hfrac, div_le_iff₀ h2m_pos]
  calc Real.exp (-u) = Real.exp (2 * u ^ 2) * Real.exp (-u - 2 * u ^ 2) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (2 * u ^ 2) * (2 - Real.exp u) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

theorem geomReal_dev_gt_tail_le {s R : ℕ} (hs : 1 ≤ s) (hR : R ≤ s / 2) :
    geomRealTupleExpect s (fun l => if R < Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) then 1 else 0) ≤
      2 * Real.exp (-((R : ℝ) ^ 2 / (8 * (s : ℝ)))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  let t : ℝ := (R : ℝ) / (4 * (s : ℝ))
  have ht0 : 0 ≤ t := by positivity
  have ht_le : t ≤ 1 / 8 := by
    dsimp [t]; rw [div_le_iff₀ (by positivity)]
    have hRs : (R : ℝ) ≤ (s : ℝ) / 2 := by
      have : (2 * R : ℕ) ≤ s := by omega
      have hr : (2 : ℝ) * (R : ℝ) ≤ (s : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have ht_abs : |t| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, ht_le⟩
  have hnt_abs : |-t| ≤ 1 / 8 := by rwa [abs_neg]
  obtain ⟨hsum_pos, hmgf_pos⟩ := geomRealExpect_exp_step_mgf ht_abs
  obtain ⟨hsum_neg, hmgf_neg⟩ := geomRealExpect_exp_step_mgf hnt_abs
  have hhi : geomRealTupleExpect s (fun l => if 2 * s + R < l.sum then 1 else 0) ≤
      Real.exp (-((R : ℝ) ^ 2 / (8 * (s : ℝ)))) := by
    have hind := geomRealTupleExpect_indicator_le_prod (m := s)
      (P := fun l => 2 * s + R < l.sum) (f := fun a => Real.exp (t * ((a : ℝ) - 2)))
      (C := Real.exp (-t * (R : ℝ))) (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) hsum_pos
      (fun l hl _ hlt => by
        rw [list_map_exp_prod, hl, ← Real.exp_add]
        rw [Real.one_le_exp_iff]
        have hlt_r : 2 * (s : ℝ) + (R : ℝ) ≤ (l.sum : ℝ) := by exact_mod_cast hlt.le
        nlinarith)
    have hpow : (geomRealExpect (fun a : ℕ => Real.exp (t * ((a : ℝ) - 2)))) ^ s ≤
        (Real.exp (2 * t ^ 2)) ^ s :=
      pow_le_pow_left₀ (by
        unfold geomRealExpect
        exact tsum_nonneg fun k => mul_nonneg (by positivity) (Real.exp_pos _).le) hmgf_pos s
    calc geomRealTupleExpect s (fun l => if 2 * s + R < l.sum then 1 else 0)
        ≤ Real.exp (-t * (R : ℝ)) * (Real.exp (2 * t ^ 2)) ^ s :=
          hind.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
      _ = Real.exp (-t * (R : ℝ) + (s : ℝ) * (2 * t ^ 2)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ = Real.exp (-((R : ℝ) ^ 2 / (8 * (s : ℝ)))) := by
          congr 1; dsimp [t]; field_simp [hs_pos.ne']; ring
  have hlo : geomRealTupleExpect s (fun l => if l.sum + R < 2 * s then 1 else 0) ≤
      Real.exp (-((R : ℝ) ^ 2 / (8 * (s : ℝ)))) := by
    have hind := geomRealTupleExpect_indicator_le_prod (m := s)
      (P := fun l => l.sum + R < 2 * s) (f := fun a => Real.exp (-t * ((a : ℝ) - 2)))
      (C := Real.exp (-t * (R : ℝ))) (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) hsum_neg
      (fun l hl _ hlt => by
        rw [list_map_exp_prod, hl, ← Real.exp_add]
        rw [Real.one_le_exp_iff]
        have hlt_r : (l.sum : ℝ) + (R : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hlt.le
        nlinarith)
    have hpow : (geomRealExpect (fun a : ℕ => Real.exp (-t * ((a : ℝ) - 2)))) ^ s ≤
        (Real.exp (2 * (-t) ^ 2)) ^ s :=
      pow_le_pow_left₀ (by
        unfold geomRealExpect
        exact tsum_nonneg fun k => mul_nonneg (by positivity) (Real.exp_pos _).le) hmgf_neg s
    calc geomRealTupleExpect s (fun l => if l.sum + R < 2 * s then 1 else 0)
        ≤ Real.exp (-t * (R : ℝ)) * (Real.exp (2 * (-t) ^ 2)) ^ s :=
          hind.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
      _ = Real.exp (-t * (R : ℝ) + (s : ℝ) * (2 * t ^ 2)) := by
          rw [neg_sq, ← Real.exp_nat_mul, ← Real.exp_add]
      _ = Real.exp (-((R : ℝ) ^ 2 / (8 * (s : ℝ)))) := by
          congr 1; dsimp [t]; field_simp [hs_pos.ne']; ring
  have hsplit := geomRealTupleExpect_add_of_bd s 2 (by norm_num)
    (fun l => if 2 * s + R < l.sum then (1 : ℝ) else 0)
    (fun l => if l.sum + R < 2 * s then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
  have hmono := geomRealTupleExpect_mono_of_bd s 2 (by norm_num)
    (fun l => if R < Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) then (1 : ℝ) else 0)
    (fun l => (if 2 * s + R < l.sum then (1 : ℝ) else 0) +
      (if l.sum + R < 2 * s then (1 : ℝ) else 0))
    (fun _ _ _ => by split_ifs <;> norm_num)
    (fun _ _ _ => ⟨by positivity, by split_ifs <;> norm_num⟩)
    (fun l _ _ => by
      by_cases hgt : R < Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ))
      · have hcases : 2 * s + R < l.sum ∨ l.sum + R < 2 * s := by omega
        rcases hcases with h1 | h2
        · have hnot : ¬ (l.sum + R < 2 * s) := by omega
          simp only [hgt, h1, hnot, ↓reduceIte, add_zero, le_refl]
        · have hnot : ¬ (2 * s + R < l.sum) := by omega
          simp only [hgt, h2, hnot, ↓reduceIte, zero_add, le_refl]
      · simp only [hgt, ↓reduceIte]
        split_ifs <;> norm_num)
  linarith

theorem negBinProb_peak_ge_inv_thirty_sqrt {s : ℕ} (hs : 256 ≤ s) :
    1 / (30 * Real.sqrt (s : ℝ)) ≤ negBinProb s (2 * s - 1) := by
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  set R : ℕ := 6 * (Nat.sqrt s + 1)
  have hns_ge16 : 16 ≤ Nat.sqrt s := by
    have : 16 * 16 ≤ s := by omega
    exact (Nat.le_sqrt).mpr this
  have hns_sq : Nat.sqrt s * Nat.sqrt s ≤ s := Nat.sqrt_le s
  have hR_le : R ≤ s / 2 := by
    have h12 : 12 * (Nat.sqrt s + 1) ≤ Nat.sqrt s * Nat.sqrt s := by nlinarith
    have : 2 * R ≤ s := by dsimp [R]; omega
    omega
  have htail := geomReal_dev_gt_tail_le hs1 hR_le
  have hR_sq_gt : (s : ℝ) < ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast (Nat.lt_succ_sqrt s)
  have hexp_tail : 2 * Real.exp (-((R : ℝ) ^ 2 / (8 * (s : ℝ)))) ≤ 1 / 2 := by
    have harg : (2 : ℝ) ≤ (R : ℝ) ^ 2 / (8 * (s : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hR_def : (R : ℝ) = 6 * ((Nat.sqrt s + 1 : ℕ) : ℝ) := by dsimp [R]; push_cast; rfl
      rw [hR_def, mul_pow]
      nlinarith
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have he1 := Real.exp_one_gt_d9
      have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith
    have h1 : Real.exp (-((R : ℝ) ^ 2 / (8 * (s : ℝ)))) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
    have hneg := h1.trans h2
    linarith
  have htot : geomRealTupleExpect s (fun _ => (1 : ℝ)) = 1 := geomRealTupleExpect_const_one s
  have hcore_ge : 1 / 2 ≤ geomRealTupleExpect s
      (fun l => if Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) ≤ R then (1 : ℝ) else 0) := by
    have hadd := geomRealTupleExpect_add_of_bd s 1 (by norm_num)
      (fun l => if Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) ≤ R then (1 : ℝ) else 0)
      (fun l => if R < Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) then (1 : ℝ) else 0)
      (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
    have hsum1 : geomRealTupleExpect s
        (fun l => (if Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) ≤ R then (1 : ℝ) else 0) +
          (if R < Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) then (1 : ℝ) else 0)) = 1 :=
      (geomRealTupleExpect_congr_len s _ _ fun l _ _ => by
        by_cases h : Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) ≤ R
        · have hn : ¬ R < Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) := by omega
          simp only [h, hn, ↓reduceIte, add_zero]
        · have hg : R < Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) := by omega
          simp only [h, hg, ↓reduceIte, zero_add]).trans htot
    linarith
  let J : Finset ℕ := Finset.Icc (2 * s - R) (2 * s + R)
  have hJ_sum : geomRealTupleExpect s
      (fun l => if Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) ≤ R then (1 : ℝ) else 0) =
      ∑ a ∈ J, negBinProb s a := by
    have hF_sub : J ⊆ Finset.range (3 * s + 1) := fun a ha => by
      dsimp [J] at ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
    have hmass := trk31_slice_mass_eq_geomReal s (3 * s) J hF_sub
    have hq_nb : ∑ a ∈ J, syrSliceQ s J (syrTupleJointLaw s (3 * s)) a = ∑ a ∈ J, negBinProb s a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      dsimp [J] at ha; rw [Finset.mem_Icc] at ha
      exact syrSliceQ_eq_negBinProb hs1 (by omega) (by omega) J
    rw [← hq_nb, hmass]
    refine geomRealTupleExpect_congr_len s _ _ fun l _ _ => ?_
    by_cases hl : Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) ≤ R
    · have hm : l.sum ∈ J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [hl, hm, ↓reduceIte]
    · have hm : l.sum ∉ J := fun h => hl (by dsimp [J] at h; rw [Finset.mem_Icc] at h; omega)
      simp only [hl, hm, ↓reduceIte]
  have hJ_le_peak : ∑ a ∈ J, negBinProb s a ≤ (J.card : ℝ) * negBinProb s (2 * s - 1) := by
    have hpt : ∀ a ∈ J, negBinProb s a ≤ negBinProb s (2 * s - 1) := fun a ha => by
      dsimp [J] at ha; rw [Finset.mem_Icc] at ha
      by_cases hle : a ≤ 2 * s - 1
      · exact preNB_negBinProb_mono_up hs1 (by omega) hle le_rfl
      · exact preNB_negBinProb_mono_down hs1 le_rfl (by omega)
    exact (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hJ_card : (J.card : ℝ) ≤ 15 * Real.sqrt (s : ℝ) := by
    have hc : J.card ≤ 2 * R + 1 := by dsimp [J]; rw [Nat.card_Icc]; omega
    have hns_le : (Nat.sqrt s : ℝ) ≤ Real.sqrt (s : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast hns_sq)
    have hsq_ge16 : (16 : ℝ) ≤ Real.sqrt (s : ℝ) := by
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 16 ^ 2 ≤ s))
    have hc_r : (J.card : ℝ) ≤ 12 * (Nat.sqrt s : ℝ) + 13 := by
      exact_mod_cast (show J.card ≤ 12 * Nat.sqrt s + 13 by dsimp [R] at hc; omega)
    linarith
  have hnb_nn : 0 ≤ negBinProb s (2 * s - 1) := by unfold negBinProb; positivity
  have hhalf_le : 1 / 2 ≤ (15 * Real.sqrt (s : ℝ)) * negBinProb s (2 * s - 1) := by
    calc 1 / 2 ≤ ∑ a ∈ J, negBinProb s a := hJ_sum ▸ hcore_ge
      _ ≤ (J.card : ℝ) * negBinProb s (2 * s - 1) := hJ_le_peak
      _ ≤ (15 * Real.sqrt (s : ℝ)) * negBinProb s (2 * s - 1) :=
          mul_le_mul_of_nonneg_right hJ_card hnb_nn
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem negBinProb_gaussian_lower_bound {s a : ℕ} (hs : 256 ≤ s)
    (hk : Int.natAbs ((a : ℤ) - (2 * (s : ℤ) - 1)) ≤ s / 4) :
    (1 / (30 * Real.sqrt (s : ℝ))) *
        Real.exp (-((((Int.natAbs ((a : ℤ) - (2 * (s : ℤ) - 1)) : ℝ) ^ 2 +
          (Int.natAbs ((a : ℤ) - (2 * (s : ℤ) - 1)) : ℝ)) / (s : ℝ)))) ≤
      negBinProb s a := by
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hpeak := negBinProb_peak_ge_inv_thirty_sqrt hs
  have hright : ∀ k : ℕ, k ≤ s / 4 →
      negBinProb s (2 * s - 1) * Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (2 * (s : ℝ)))) ≤
        negBinProb s (2 * s - 1 + k) := by
    intro k hk_le
    induction k with
    | zero => simp
    | succ k ih =>
      have ihk := ih (by omega)
      have hrat := preNB_negBinProb_step_ratio hs1 (a := 2 * s - 1 + k) (by omega)
      have hsub_eq : 2 * s - 1 + k + 1 - s = s + k := by omega
      rw [hsub_eq] at hrat
      let u : ℝ := ((k + 1 : ℕ) : ℝ) / (2 * (s : ℝ))
      have hu0 : 0 ≤ u := by positivity
      have hu12 : u ≤ 1 / 2 := by
        dsimp [u]; rw [div_le_iff₀ (by positivity)]
        have hk_nat : 4 * (k + 1) ≤ s := by omega
        have hk_r : (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hk_nat
        linarith
      have h1mu := one_sub_ge_exp_neg_two_mul hu0 hu12
      have hden_pos : (0 : ℝ) < 2 * ((s + k : ℕ) : ℝ) := by positivity
      have hstep : negBinProb s (2 * s - 1 + k) * Real.exp (-2 * u) ≤
          negBinProb s (2 * s - 1 + k + 1) := by
        have hnb_nn : 0 ≤ negBinProb s (2 * s - 1 + k) := by unfold negBinProb; positivity
        have hmul : 2 * ((s + k : ℕ) : ℝ) * (negBinProb s (2 * s - 1 + k) * (1 - u)) ≤
            2 * ((s + k : ℕ) : ℝ) * negBinProb s (2 * s - 1 + k + 1) := by
          rw [hrat]
          have hcoeff : 2 * ((s + k : ℕ) : ℝ) * (1 - u) ≤ ((2 * s - 1 + k : ℕ) : ℝ) := by
            have heq1 : ((s + k : ℕ) : ℝ) = (s : ℝ) + (k : ℝ) := by push_cast; rfl
            have heq2 : ((2 * s - 1 + k : ℕ) : ℝ) = 2 * (s : ℝ) - 1 + (k : ℝ) := by
              rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
            dsimp [u]
            rw [heq1, heq2]
            have hu_split : 2 * ((s : ℝ) + (k : ℝ)) * (1 - ((k + 1 : ℕ) : ℝ) / (2 * (s : ℝ))) =
                2 * (s : ℝ) - 1 + (k : ℝ) - ((k : ℝ) * ((k : ℝ) + 1) / (s : ℝ)) := by
              push_cast; field_simp [hs_pos.ne']; ring
            rw [hu_split]
            linarith [show 0 ≤ (k : ℝ) * ((k : ℝ) + 1) / (s : ℝ) by positivity]
          calc 2 * ((s + k : ℕ) : ℝ) * (negBinProb s (2 * s - 1 + k) * (1 - u))
              = (2 * ((s + k : ℕ) : ℝ) * (1 - u)) * negBinProb s (2 * s - 1 + k) := by ring
            _ ≤ ((2 * s - 1 + k : ℕ) : ℝ) * negBinProb s (2 * s - 1 + k) :=
                mul_le_mul_of_nonneg_right hcoeff hnb_nn
        calc negBinProb s (2 * s - 1 + k) * Real.exp (-2 * u)
            ≤ negBinProb s (2 * s - 1 + k) * (1 - u) :=
              mul_le_mul_of_nonneg_left h1mu hnb_nn
          _ ≤ negBinProb s (2 * s - 1 + k + 1) := le_of_mul_le_mul_left hmul hden_pos
      have hexp_eq : -(((k : ℝ) ^ 2 + (k : ℝ)) / (2 * (s : ℝ))) + (-2 * u) =
          -((((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) / (2 * (s : ℝ))) := by
        dsimp [u]; push_cast; field_simp [hs_pos.ne']; ring
      calc negBinProb s (2 * s - 1) * Real.exp (-((((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) / (2 * (s : ℝ))))
          = (negBinProb s (2 * s - 1) * Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (2 * (s : ℝ))))) *
              Real.exp (-2 * u) := by rw [← hexp_eq, Real.exp_add, mul_assoc]
        _ ≤ negBinProb s (2 * s - 1 + k) * Real.exp (-2 * u) :=
            mul_le_mul_of_nonneg_right ihk (Real.exp_pos _).le
        _ ≤ negBinProb s (2 * s - 1 + k + 1) := hstep
  have hleft : ∀ k : ℕ, k ≤ s / 4 →
      negBinProb s (2 * s - 1) * Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ))) ≤
        negBinProb s (2 * s - 1 - k) := by
    intro k hk_le
    induction k with
    | zero => simp
    | succ k ih =>
      have ihk := ih (by omega)
      have hrat := preNB_negBinProb_step_ratio hs1 (a := 2 * s - 1 - (k + 1)) (by omega)
      have hsub1 : 2 * s - 1 - (k + 1) + 1 = 2 * s - 1 - k := by omega
      have hsub2 : 2 * s - 1 - (k + 1) + 1 - s = s - 1 - k := by omega
      have hrat' : 2 * ((s - 1 - k : ℕ) : ℝ) * negBinProb s (2 * s - 1 - k) =
          ((2 * s - 1 - (k + 1) : ℕ) : ℝ) * negBinProb s (2 * s - 1 - (k + 1)) := by
        rw [← hsub1, ← hsub2]; exact hrat
      let u : ℝ := ((k + 1 : ℕ) : ℝ) / (s : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hu12 : u ≤ 1 / 2 := by
        dsimp [u]; rw [div_le_iff₀ hs_pos]
        have hk_nat : 4 * (k + 1) ≤ s := by omega
        have hk_r : (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hk_nat
        linarith
      have h1mu := one_sub_ge_exp_neg_two_mul hu0 hu12
      have hden_pos : (0 : ℝ) < ((2 * s - 1 - (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * s - 1 - (k + 1))
      have hstep : negBinProb s (2 * s - 1 - k) * Real.exp (-2 * u) ≤
          negBinProb s (2 * s - 1 - (k + 1)) := by
        have hnb_nn : 0 ≤ negBinProb s (2 * s - 1 - k) := by unfold negBinProb; positivity
        have hmul : ((2 * s - 1 - (k + 1) : ℕ) : ℝ) * (negBinProb s (2 * s - 1 - k) * (1 - u)) ≤
            ((2 * s - 1 - (k + 1) : ℕ) : ℝ) * negBinProb s (2 * s - 1 - (k + 1)) := by
          rw [← hrat']
          have hcoeff : ((2 * s - 1 - (k + 1) : ℕ) : ℝ) * (1 - u) ≤ 2 * ((s - 1 - k : ℕ) : ℝ) := by
            have heq1 : ((2 * s - 1 - (k + 1) : ℕ) : ℝ) = 2 * (s : ℝ) - (k : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; ring
            have heq2 : ((s - 1 - k : ℕ) : ℝ) = (s : ℝ) - 1 - (k : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
            have heq_mul : ((2 * s - 1 - (k + 1) : ℕ) : ℝ) * (1 - u) =
                ((2 * (s : ℝ) - (k : ℝ) - 2) * ((s : ℝ) - 1 - (k : ℝ))) / (s : ℝ) := by
              dsimp [u]; rw [heq1]; push_cast; field_simp [hs_pos.ne']; ring
            rw [heq_mul, heq2, div_le_iff₀ hs_pos]
            have hsk1 : 0 ≤ (s : ℝ) - 1 - (k : ℝ) := by
              have : k + 1 ≤ s := by omega
              have hr : ((k + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast this
              push_cast at hr; linarith
            nlinarith [show 0 ≤ (k : ℝ) + 2 by positivity]
          calc ((2 * s - 1 - (k + 1) : ℕ) : ℝ) * (negBinProb s (2 * s - 1 - k) * (1 - u))
              = (((2 * s - 1 - (k + 1) : ℕ) : ℝ) * (1 - u)) * negBinProb s (2 * s - 1 - k) := by ring
            _ ≤ (2 * ((s - 1 - k : ℕ) : ℝ)) * negBinProb s (2 * s - 1 - k) :=
                mul_le_mul_of_nonneg_right hcoeff hnb_nn
        calc negBinProb s (2 * s - 1 - k) * Real.exp (-2 * u)
            ≤ negBinProb s (2 * s - 1 - k) * (1 - u) :=
              mul_le_mul_of_nonneg_left h1mu hnb_nn
          _ ≤ negBinProb s (2 * s - 1 - (k + 1)) := le_of_mul_le_mul_left hmul hden_pos
      have hexp_eq : -(((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ)) + (-2 * u) =
          -((((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) / (s : ℝ)) := by
        dsimp [u]; push_cast; field_simp [hs_pos.ne']; ring
      calc negBinProb s (2 * s - 1) * Real.exp (-((((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) / (s : ℝ)))
          = (negBinProb s (2 * s - 1) * Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ)))) *
              Real.exp (-2 * u) := by rw [← hexp_eq, Real.exp_add, mul_assoc]
        _ ≤ negBinProb s (2 * s - 1 - k) * Real.exp (-2 * u) :=
            mul_le_mul_of_nonneg_right ihk (Real.exp_pos _).le
        _ ≤ negBinProb s (2 * s - 1 - (k + 1)) := hstep
  set k := Int.natAbs ((a : ℤ) - (2 * (s : ℤ) - 1))
  have hnb_pos : 0 ≤ Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ))) := (Real.exp_pos _).le
  by_cases ha_ge : 2 * s - 1 ≤ a
  · have ha_eq : a = 2 * s - 1 + k := by dsimp [k]; omega
    have h12 : Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ))) ≤
        Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (2 * (s : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ ((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ) := by positivity
      linarith [show ((k : ℝ) ^ 2 + (k : ℝ)) / (2 * (s : ℝ)) =
        (((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ)) / 2 by ring]
    calc (1 / (30 * Real.sqrt (s : ℝ))) * Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ)))
        ≤ negBinProb s (2 * s - 1) * Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (2 * (s : ℝ)))) :=
          mul_le_mul hpeak h12 hnb_pos (by unfold negBinProb; positivity)
      _ ≤ negBinProb s (2 * s - 1 + k) := hright k hk
      _ = negBinProb s a := by rw [← ha_eq]
  · have ha_eq : a = 2 * s - 1 - k := by dsimp [k]; omega
    calc (1 / (30 * Real.sqrt (s : ℝ))) * Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ)))
        ≤ negBinProb s (2 * s - 1) * Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ))) :=
          mul_le_mul_of_nonneg_right hpeak hnb_pos
      _ ≤ negBinProb s (2 * s - 1 - k) := hleft k hk
      _ = negBinProb s a := by rw [← ha_eq]

/-! ## 3. Principal Declaration 2 (`negBin_narrow_window_lower_and_tail_bounds`) -/

/-- **Principal Declaration 2 (`negBin_narrow_window_lower_and_tail_bounds`):**
    For every `η ∈ (0, 1/4)`, there exist `s₀ ≥ 256` and `C_nb > 0` such that for all `s ≥ s₀`:
    1. Every `a ∈ narrowDriftSlice η s` satisfies `q_s(a) ≥ (1 / 30) * s^(-(1/2 + 3*η/4))`;
    2. The off-window mass `∑_{a ∈ canonicalDriftSlice s \ narrowDriftSlice η s} q_s(a)` is at most
       `C_nb * s^(-(η / 32))`. -/
theorem negBin_narrow_window_lower_and_tail_bounds
    (η : ℝ) (hη0 : 0 < η) (hη14 : η < 1 / 4) :
    ∃ s₀ : ℕ, 256 ≤ s₀ ∧ ∃ C_nb : ℝ, 0 < C_nb ∧ ∀ s : ℕ, s₀ ≤ s →
      (∀ a ∈ narrowDriftSlice η s,
        (1 / 30 : ℝ) * (s : ℝ) ^ (-(1 / 2 : ℝ) - (3 / 4 : ℝ) * η) ≤
          syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a) ∧
      (∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
        syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a ≤
          C_nb * (s : ℝ) ^ (-(η / 32))) := by
  let s₀ : ℕ := max 256 (Nat.ceil (256 / η) + 1)
  refine ⟨s₀, le_max_left _ _, 2, by norm_num, fun s hs => ?_⟩
  have hs256 : 256 ≤ s := le_trans (le_max_left _ _) hs
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hs_ge_eta : 256 / η ≤ (s : ℝ) := by
    have hceil : 256 / η ≤ (Nat.ceil (256 / η) : ℝ) := Nat.le_ceil _
    have hnat : Nat.ceil (256 / η) + 1 ≤ s := le_trans (le_max_right _ _) hs
    have hnat_r : ((Nat.ceil (256 / η) + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hnat
    push_cast at hnat_r; linarith
  have hs_ge_eta64 : 64 / η ≤ (s : ℝ) := by
    have : 64 / η ≤ 256 / η := div_le_div_of_nonneg_right (by norm_num) hη0.le
    exact this.trans hs_ge_eta
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (s : ℝ) := by
    have : Real.exp 1 ≤ (s : ℝ) := by
      have := Real.exp_one_lt_d9
      have hs_r : (256 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs256
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (s : ℝ) := Real.log_le_log (Real.exp_pos 1) this
  have hlog_le_4 : Real.log (s : ℝ) ≤ 4 * (s : ℝ) ^ ((1 / 4 : ℝ)) := by
    have hs4_pos : 0 < (s : ℝ) ^ ((1 / 4 : ℝ)) := Real.rpow_pos_of_pos hs_pos _
    have h1 := Real.log_le_sub_one_of_pos hs4_pos
    have h2 : Real.log (s : ℝ) = 4 * Real.log ((s : ℝ) ^ ((1 / 4 : ℝ))) := by
      rw [Real.log_rpow hs_pos]; ring
    linarith
  let radR : ℝ := Real.sqrt ((η / 2) * (s : ℝ) * Real.log (s : ℝ))
  have hradR_nn : 0 ≤ radR := Real.sqrt_nonneg _
  have hradR_sq : radR ^ 2 = (η / 2) * (s : ℝ) * Real.log (s : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hrad_ge8 : (8 : ℝ) ≤ radR := by
    have hsq64 : (64 : ℝ) ≤ (η / 2) * (s : ℝ) * Real.log (s : ℝ) := by
      have h128 : (128 : ℝ) ≤ (η / 2) * (s : ℝ) := by
        have h256 : 256 ≤ (s : ℝ) * η := (div_le_iff₀ hη0).mp hs_ge_eta
        linarith
      nlinarith
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hrad_floor_ge4 : 4 ≤ narrowDriftRadius η s := Nat.le_floor (by linarith)
  have hrad_le_s4 : (narrowDriftRadius η s : ℝ) ≤ (s : ℝ) / 4 := by
    have hrad_p8 : radR ^ 8 ≤ ((s : ℝ) / 4) ^ 8 := by
      have hstep1 : radR ^ 2 ≤ (1 / 2 : ℝ) * (s : ℝ) * (s : ℝ) ^ ((1 / 4 : ℝ)) := by
        rw [hradR_sq]
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : η / 2 ≤ 1 / 8) hs_pos.le)
          hlog_le_4 (by positivity) (by positivity)
        linarith
      have hpow4 : (radR ^ 2) ^ 4 ≤ ((1 / 2 : ℝ) * (s : ℝ) * (s : ℝ) ^ ((1 / 4 : ℝ))) ^ 4 :=
        pow_le_pow_left₀ (sq_nonneg _) hstep1 4
      have hr4 : ((s : ℝ) ^ ((1 / 4 : ℝ))) ^ 4 = (s : ℝ) := by
        rw [← Real.rpow_natCast ((s : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hs_pos.le]
        norm_num
      have hlhs8 : (radR ^ 2) ^ 4 = radR ^ 8 := by ring
      have hrhs4 : ((1 / 2 : ℝ) * (s : ℝ) * (s : ℝ) ^ ((1 / 4 : ℝ))) ^ 4 =
          (1 / 16 : ℝ) * (s : ℝ) ^ 5 := by
        calc ((1 / 2 : ℝ) * (s : ℝ) * (s : ℝ) ^ ((1 / 4 : ℝ))) ^ 4
            = (1 / 16 : ℝ) * (s : ℝ) ^ 4 * ((s : ℝ) ^ ((1 / 4 : ℝ))) ^ 4 := by ring
          _ = (1 / 16 : ℝ) * (s : ℝ) ^ 5 := by rw [hr4]; ring
      rw [hlhs8, hrhs4] at hpow4
      have hs_r : (256 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs256
      have hs3 : (4096 : ℝ) ≤ (s : ℝ) ^ 3 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hs_r 3)
      have hs5_pos : 0 ≤ (s : ℝ) ^ 5 := by positivity
      calc radR ^ 8 ≤ (1 / 16 : ℝ) * (s : ℝ) ^ 5 := hpow4
        _ ≤ ((s : ℝ) ^ 3 / 65536 : ℝ) * (s : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_right (by linarith) hs5_pos
        _ = ((s : ℝ) / 4) ^ 8 := by ring
    have hrad_le : radR ≤ (s : ℝ) / 4 :=
      (pow_le_pow_iff_left₀ hradR_nn (by positivity) (by decide : 8 ≠ 0)).mp hrad_p8
    exact (Nat.floor_le hradR_nn).trans hrad_le
  have hrad_nat_le : narrowDriftRadius η s ≤ s / 4 := by
    have hr : (narrowDriftRadius η s : ℝ) * 4 ≤ (s : ℝ) := by linarith
    have hnat : narrowDriftRadius η s * 4 ≤ s := by exact_mod_cast hr
    omega
  constructor
  · intro a ha
    have ha_flt := Finset.mem_filter.mp ha
    have haF := Finset.mem_filter.mp ha_flt.1
    have haM : a ≤ 3 * s + 1 := (Finset.mem_range.mp haF.1).le
    have hsa : s ≤ a := by have := haF.2.1; omega
    rw [syrSliceQ_eq_negBinProb hs1 hsa haM]
    set k := Int.natAbs ((a : ℤ) - (2 * (s : ℤ) - 1))
    have hk_rad : k ≤ narrowDriftRadius η s := ha_flt.2
    have hlb := negBinProb_gaussian_lower_bound hs256 (hk_rad.trans hrad_nat_le)
    have hk_r_le : (k : ℝ) ≤ radR :=
      (Nat.cast_le.mpr hk_rad).trans (Nat.floor_le hradR_nn)
    have hk2_le : (k : ℝ) ^ 2 / (s : ℝ) ≤ (η / 2) * Real.log (s : ℝ) := by
      have h1 : (k : ℝ) ^ 2 ≤ radR ^ 2 := pow_le_pow_left₀ (by positivity) hk_r_le 2
      rw [hradR_sq] at h1
      rw [div_le_iff₀ hs_pos]
      linarith
    have hk1_le : (k : ℝ) / (s : ℝ) ≤ (η / 4) * Real.log (s : ℝ) := by
      have hsq : ((k : ℝ) / (s : ℝ)) ^ 2 ≤ ((η / 4) * Real.log (s : ℝ)) ^ 2 := by
        calc ((k : ℝ) / (s : ℝ)) ^ 2
            = ((k : ℝ) ^ 2 / (s : ℝ)) / (s : ℝ) := by ring
          _ ≤ ((η / 2) * Real.log (s : ℝ)) / (s : ℝ) := div_le_div_of_nonneg_right hk2_le hs_pos.le
          _ ≤ ((η / 2) * Real.log (s : ℝ)) / (64 / η) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hs_ge_eta64
          _ = (η ^ 2 / 128) * Real.log (s : ℝ) := by field_simp [hη0.ne']; ring
          _ ≤ (η ^ 2 / 16) * (Real.log (s : ℝ)) ^ 2 := by
              have hlsq : Real.log (s : ℝ) ≤ (Real.log (s : ℝ)) ^ 2 := by nlinarith
              nlinarith [sq_nonneg η]
          _ = ((η / 4) * Real.log (s : ℝ)) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hsq
    have hexp_ge : (s : ℝ) ^ (-((3 / 4 : ℝ) * η)) ≤ Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ))) := by
      rw [Real.rpow_def_of_pos hs_pos]
      apply Real.exp_le_exp.mpr
      have : ((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ) = (k : ℝ) ^ 2 / (s : ℝ) + (k : ℝ) / (s : ℝ) := by ring
      linarith
    have hsqrt_eq : 1 / (30 * Real.sqrt (s : ℝ)) = (1 / 30 : ℝ) * (s : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hs_pos.le, one_div]; ring
    have hrpow_add : (1 / 30 : ℝ) * (s : ℝ) ^ (-(1 / 2 : ℝ) - (3 / 4 : ℝ) * η) =
        (1 / (30 * Real.sqrt (s : ℝ))) * (s : ℝ) ^ (-((3 / 4 : ℝ) * η)) := by
      rw [hsqrt_eq, sub_eq_add_neg, Real.rpow_add hs_pos]; ring
    calc (1 / 30 : ℝ) * (s : ℝ) ^ (-(1 / 2 : ℝ) - (3 / 4 : ℝ) * η)
        = (1 / (30 * Real.sqrt (s : ℝ))) * (s : ℝ) ^ (-((3 / 4 : ℝ) * η)) := hrpow_add
      _ ≤ (1 / (30 * Real.sqrt (s : ℝ))) * Real.exp (-(((k : ℝ) ^ 2 + (k : ℝ)) / (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ ≤ negBinProb s a := hlb
  · set R_tail : ℕ := narrowDriftRadius η s - 1
    have hR_tail_le : R_tail ≤ s / 2 := by omega
    have hsub_tail : canonicalDriftSlice s \ narrowDriftSlice η s ⊆
        (canonicalDriftSlice s).filter (fun a : ℕ => R_tail < Int.natAbs ((a : ℤ) - 2 * (s : ℤ))) := by
      intro a ha
      rw [Finset.mem_sdiff] at ha
      have haF := ha.1
      have hnot := ha.2
      simp only [narrowDriftSlice, Finset.mem_filter] at hnot
      have hgt : narrowDriftRadius η s < Int.natAbs ((a : ℤ) - (2 * (s : ℤ) - 1)) := by
        by_contra hle; exact hnot ⟨haF, by omega⟩
      exact Finset.mem_filter.mpr ⟨haF, by dsimp [R_tail]; omega⟩
    have hq_nn : ∀ a, 0 ≤ syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
      fun a => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub_tail (fun a _ _ => hq_nn a)
    have hexp_tail := geomReal_dev_gt_tail_le hs1 hR_tail_le
    let F_tail : Finset ℕ :=
      (canonicalDriftSlice s).filter (fun a : ℕ => R_tail < Int.natAbs ((a : ℤ) - 2 * (s : ℤ)))
    have hF_sub : F_tail ⊆ Finset.range (3 * s + 2) := fun a ha => by
      dsimp [F_tail] at ha
      have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      exact Finset.mem_range.mpr (by omega)
    have hq_eq : ∑ a ∈ F_tail, syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a ≤
        geomRealTupleExpect s (fun l => if R_tail < Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) then 1 else 0) := by
      have hq_item : ∀ a ∈ F_tail,
          syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a =
            syrSliceQ s F_tail (syrTupleJointLaw s (3 * s + 1)) a := fun _ _ => rfl
      rw [Finset.sum_congr rfl hq_item, trk31_slice_mass_eq_geomReal s (3 * s + 1) F_tail hF_sub]
      refine geomRealTupleExpect_mono_of_bd s 1 (by norm_num) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun l _ _ => by
          by_cases hm : l.sum ∈ F_tail
          · have hlt : R_tail < Int.natAbs ((l.sum : ℤ) - 2 * (s : ℤ)) :=
              (Finset.mem_filter.mp hm).2
            simp only [hm, hlt, ↓reduceIte, le_refl]
          · simp only [hm, ↓reduceIte]; split_ifs <;> norm_num)
    have hR_tail_ge : (3 / 4 : ℝ) * radR ≤ (R_tail : ℝ) := by
      have h1 : radR - 2 ≤ (R_tail : ℝ) := by
        have hlt : radR < (narrowDriftRadius η s : ℝ) + 1 := Nat.lt_floor_add_one _
        have hsub : ((narrowDriftRadius η s - 1 : ℕ) : ℝ) = (narrowDriftRadius η s : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        dsimp [R_tail]; linarith
      linarith
    have hexp_dec : 2 * Real.exp (-((R_tail : ℝ) ^ 2 / (8 * (s : ℝ)))) ≤ 2 * (s : ℝ) ^ (-(η / 32)) := by
      have hR_sq : (9 / 16 : ℝ) * radR ^ 2 ≤ (R_tail : ℝ) ^ 2 := by
        have : ((3 / 4 : ℝ) * radR) ^ 2 ≤ (R_tail : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hR_tail_ge 2
        linarith
      have harg : (η / 32 : ℝ) * Real.log (s : ℝ) ≤ (R_tail : ℝ) ^ 2 / (8 * (s : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        rw [hradR_sq] at hR_sq
        nlinarith
      rw [Real.rpow_def_of_pos hs_pos]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      linarith
    exact hsum_sub.trans (hq_eq.trans (hexp_tail.trans hexp_dec))

end
end PostTaoBridge.NegBinGaussianWindow

/- APAF Bioinformatics | NegBinGaussianWindow.lean | Approved | 2026-12-09 -/
