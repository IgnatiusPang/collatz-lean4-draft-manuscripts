/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCForwardLargeDeviationBase
import PostTaoBridge.OddCUniversalPAndLogDensityBase

/-!
# Optimal Single-Shot `2`-Adic Korec Scaling Base (`PT #314` Base)

Elementary second-derivative KL bounds, parametric `p, c`-independent finite-`N` two-sided
valuation-sum Chernoff inequalities, suffix lower-tail and all-`t ≤ k` prefix upper-tail
bounds, and core definitions (`kEta`, `etaOfPEps`, `M0OfEta`, `X0Korec`, `SKorecSet`)
supporting `OddCKorecOptimalScalingCore` (`PT #314`).

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCKorecOptimalScalingBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCUniversalPAndLogDensityBase

/-! ## 1. Elementary Second-Derivative KL & Exponential Inequalities -/

lemma log_two_lt_one_elem : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h

lemma exp_neg_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (by nlinarith [log_two_lt_one_elem])

lemma two_rpow_le_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (2 : ℝ) ^ t ≤ 1 + t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have hlhs : (2 : ℝ) ^ t = Real.exp (t * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [hlhs]; linarith

lemma nodip_base_le_two_rpow_neg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    (2 + δ) / (2 * (1 + δ)) ≤ (2 : ℝ) ^ (-(δ / 3)) := by
  have h1 : (2 + δ) / (2 * (1 + δ)) ≤ 1 - 2 * δ / 5 := by
    rw [div_le_iff₀ (by linarith : 0 < 2 * (1 + δ))]; nlinarith
  have h2 : 1 - 2 * δ / 5 ≤ Real.exp (-(2 * δ / 5)) := by
    linarith [Real.add_one_le_exp (-(2 * δ / 5))]
  have h3 : Real.exp (-(2 * δ / 5)) ≤ (2 : ℝ) ^ (-(2 * δ / 5)) :=
    exp_neg_le_two_rpow_neg (by linarith)
  have h4 : (2 : ℝ) ^ (-(2 * δ / 5)) ≤ (2 : ℝ) ^ (-(δ / 3)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

private lemma hasDerivAt_kl_upper_d1 {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun x : ℝ => Real.log ((2 + x) / (2 * (1 + x))))
      (-(1 / ((1 + t) * (2 + t)))) t := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 2 + t := by linarith
  have hnum : HasDerivAt (fun x : ℝ => 2 + x) 1 t := (hasDerivAt_id t).const_add 2
  have hden : HasDerivAt (fun x : ℝ => 2 * (1 + x)) 2 t := by
    have h := ((hasDerivAt_id t).const_add 1).const_mul 2
    rw [mul_one] at h; exact h
  have hlog := (hnum.div hden (by linarith : 2 * (1 + t) ≠ 0)).log (div_pos h2 (by linarith)).ne'
  convert hlog using 1; simp only [Pi.div_apply]; field_simp [h1.ne', h2.ne']; ring

private lemma hasDerivAt_kl_upper {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun x : ℝ => (2 + x) * Real.log ((2 + x) / 2) - (1 + x) * Real.log (1 + x))
      (Real.log ((2 + t) / (2 * (1 + t)))) t := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 2 + t := by linarith
  have h2a : HasDerivAt (fun x : ℝ => 2 + x) 1 t := (hasDerivAt_id t).const_add 2
  have h1a : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have ha := h2a.mul ((h2a.div_const 2).log (by linarith : (2 + t) / 2 ≠ 0))
  have hb := h1a.mul (h1a.log h1.ne')
  convert ha.sub hb using 1
  rw [show (2 + t) / (2 * (1 + t)) = ((2 + t) / 2) / (1 + t) by rw [div_div],
    Real.log_div (by positivity) h1.ne']
  have h2d : (2 + t) / 2 ≠ 0 := by linarith
  field_simp [h1.ne', h2.ne', h2d]; ring

/-- Elementary second-derivative KL upper bound: `f(δ) ≤ -δ² / 6` on `[0, 1/4]`. -/
theorem kl_upper_le_neg_sq_div_six {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    (2 + δ) * Real.log ((2 + δ) / 2) - (1 + δ) * Real.log (1 + δ) ≤ -(δ ^ 2) / 6 := by
  let f : ℝ → ℝ := fun x => (2 + x) * Real.log ((2 + x) / 2) - (1 + x) * Real.log (1 + x)
  let f' : ℝ → ℝ := fun x => Real.log ((2 + x) / (2 * (1 + x)))
  have h1_anti : AntitoneOn (fun x => f' x + x / 3) (Set.Icc (0 : ℝ) (1 / 4)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 4))
      (fun t ht => ((hasDerivAt_kl_upper_d1 (by linarith [ht.1])).add
        ((hasDerivAt_id t).div_const 3)).continuousAt.continuousWithinAt)
      (fun t ht => ((hasDerivAt_kl_upper_d1 (by linarith [(interior_subset ht).1])).add
        ((hasDerivAt_id t).div_const 3)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htm := interior_subset ht
    have hd : HasDerivAt (fun x => f' x + x / 3) (-(1 / ((1 + t) * (2 + t))) + 1 / 3) t :=
      (hasDerivAt_kl_upper_d1 (by linarith [htm.1])).add ((hasDerivAt_id t).div_const 3)
    rw [hd.deriv]
    have hle : 1 / 3 ≤ 1 / ((1 + t) * (2 + t)) :=
      one_div_le_one_div_of_le (by nlinarith [htm.1]) (by nlinarith [htm.1, htm.2])
    linarith
  have hf'_le : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), f' t + t / 3 ≤ 0 := fun t ht => by
    have h0 := h1_anti ⟨le_rfl, by norm_num⟩ ht ht.1
    simpa [f'] using h0
  have h0_anti : AntitoneOn (fun x => f x + x ^ 2 / 6) (Set.Icc (0 : ℝ) (1 / 4)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 4))
      (fun t ht => ((hasDerivAt_kl_upper (by linarith [ht.1])).add
        ((hasDerivAt_pow 2 t).div_const 6)).continuousAt.continuousWithinAt)
      (fun t ht => ((hasDerivAt_kl_upper (by linarith [(interior_subset ht).1])).add
        ((hasDerivAt_pow 2 t).div_const 6)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htm := interior_subset ht
    have hd : HasDerivAt (fun x => f x + x ^ 2 / 6) (f' t + ((2 : ℕ) * t ^ 1) / 6) t :=
      (hasDerivAt_kl_upper (by linarith [htm.1])).add ((hasDerivAt_pow 2 t).div_const 6)
    rw [hd.deriv]; have := hf'_le t htm; norm_num at *; linarith
  have hfinal := h0_anti ⟨le_rfl, by norm_num⟩ ⟨hδ0, hδ1⟩ hδ0
  dsimp [f] at hfinal; norm_num at hfinal; linarith

private lemma hasDerivAt_kl_lower_d1 {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun x : ℝ => Real.log (2 * (1 - x) / (2 - x)))
      (-(1 / ((1 - t) * (2 - t)))) t := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 2 - t := by linarith
  have hnum : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) t := by
    have h1s : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      rw [zero_sub] at this; exact this
    have := h1s.const_mul 2; norm_num at this; exact this
  have hden : HasDerivAt (fun x : ℝ => 2 - x) (-1) t := by
    have := (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)
    rw [zero_sub] at this; exact this
  have hq : HasDerivAt (fun x : ℝ => 2 * (1 - x) / (2 - x))
      ((-2 * (2 - t) - 2 * (1 - t) * (-1)) / (2 - t) ^ 2) t := hnum.div hden h2.ne'
  have hlog := hq.log (by positivity)
  convert hlog using 1; field_simp [h1.ne', h2.ne']; ring

private lemma hasDerivAt_kl_lower {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun x : ℝ => (2 - x) * Real.log ((2 - x) / 2) - (1 - x) * Real.log (1 - x))
      (Real.log (2 * (1 - t) / (2 - t))) t := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 2 - t := by linarith
  have h2s : HasDerivAt (fun x : ℝ => 2 - x) (-1) t := by
    have := (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)
    rw [zero_sub] at this; exact this
  have h1s : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    rw [zero_sub] at this; exact this
  have ha := h2s.mul ((h2s.div_const 2).log (by linarith : (2 - t) / 2 ≠ 0))
  have hb := h1s.mul (h1s.log h1.ne')
  convert ha.sub hb using 1
  rw [show 2 * (1 - t) / (2 - t) = (1 - t) / ((2 - t) / 2) by field_simp [h2.ne'],
    Real.log_div h1.ne' (by positivity)]
  have h2d : (2 - t) / 2 ≠ 0 := by linarith
  field_simp [h1.ne', h2.ne', h2d]; ring

/-- Elementary second-derivative KL lower bound: `g(δ) ≤ -δ² / 4` on `[0, 1)`. -/
theorem kl_lower_le_neg_sq_div_four {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (2 - δ) * Real.log ((2 - δ) / 2) - (1 - δ) * Real.log (1 - δ) ≤ -(δ ^ 2) / 4 := by
  let g : ℝ → ℝ := fun x => (2 - x) * Real.log ((2 - x) / 2) - (1 - x) * Real.log (1 - x)
  let g' : ℝ → ℝ := fun x => Real.log (2 * (1 - x) / (2 - x))
  have h1_anti : AntitoneOn (fun x => g' x + x / 2) (Set.Icc (0 : ℝ) δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 δ)
      (fun t ht => ((hasDerivAt_kl_lower_d1 (by linarith [ht.2])).add
        ((hasDerivAt_id t).div_const 2)).continuousAt.continuousWithinAt)
      (fun t ht => ((hasDerivAt_kl_lower_d1 (by linarith [(interior_subset ht).2])).add
        ((hasDerivAt_id t).div_const 2)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htm := interior_subset ht
    have hd : HasDerivAt (fun x => g' x + x / 2) (-(1 / ((1 - t) * (2 - t))) + 1 / 2) t :=
      (hasDerivAt_kl_lower_d1 (by linarith [htm.2])).add ((hasDerivAt_id t).div_const 2)
    rw [hd.deriv]
    have hle : 1 / 2 ≤ 1 / ((1 - t) * (2 - t)) :=
      one_div_le_one_div_of_le (by nlinarith [htm.2]) (by nlinarith [htm.1, htm.2])
    linarith
  have hg'_le : ∀ t ∈ Set.Icc (0 : ℝ) δ, g' t + t / 2 ≤ 0 := fun t ht => by
    have h0 := h1_anti ⟨le_rfl, hδ0⟩ ht ht.1
    simpa [g'] using h0
  have h0_anti : AntitoneOn (fun x => g x + x ^ 2 / 4) (Set.Icc (0 : ℝ) δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 δ)
      (fun t ht => ((hasDerivAt_kl_lower (by linarith [ht.2])).add
        ((hasDerivAt_pow 2 t).div_const 4)).continuousAt.continuousWithinAt)
      (fun t ht => ((hasDerivAt_kl_lower (by linarith [(interior_subset ht).2])).add
        ((hasDerivAt_pow 2 t).div_const 4)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htm := interior_subset ht
    have hd : HasDerivAt (fun x => g x + x ^ 2 / 4) (g' t + ((2 : ℕ) * t ^ 1) / 4) t :=
      (hasDerivAt_kl_lower (by linarith [htm.2])).add ((hasDerivAt_pow 2 t).div_const 4)
    rw [hd.deriv]; have := hg'_le t htm; norm_num at *; linarith
  have hfinal := h0_anti ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
  dsimp [g] at hfinal; norm_num at hfinal; linarith

/-! ## 2. Shared `log_2` Helpers & Parametric Finite-`N` Tail Bounds -/

lemma log2_nat_bounds {N : ℕ} (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 ∧
      Real.log (N : ℝ) / Real.log 2 < (Nat.log 2 N : ℝ) + 1 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [le_div_iff₀ hl2]
    simpa [Real.log_pow] using Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ N)
  · rw [div_lt_iff₀ hl2]
    simpa [Real.log_pow] using Real.log_lt_log (by exact_mod_cast hN)
      (by exact_mod_cast Nat.lt_pow_succ_log_self (by omega) N :
        (N : ℝ) < (2 ^ (Nat.log 2 N + 1) : ℕ))

lemma two_rpow_log2_eq {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ (Real.log (N : ℝ) / Real.log 2) = (N : ℝ) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log (by exact_mod_cast hN)]

lemma two_rpow_log4_eq {x : ℕ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ (Real.log (x : ℝ) / Real.log 4) = (x : ℝ) ^ ((1 : ℝ) / 2) := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hlog4, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by exact_mod_cast hx : (0 : ℝ) < x)]
  congr 1; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

lemma rpow_log4_eq {p x : ℕ} (hp : 1 ≤ p) (hx : 1 ≤ x) :
    (p : ℝ) ^ (Real.log (x : ℝ) / Real.log 4) = (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp : (0 : ℝ) < p),
    Real.rpow_def_of_pos (by exact_mod_cast hx : (0 : ℝ) < x)]
  congr 1; ring

lemma syrTupleCP_pos {p c x k : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k) : 0 < syrTupleCP p c x k := by
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [hk']; simp only [syrTupleCP]
  exact Nat.add_pos_right _ (Nat.mul_pos hc (by positivity))

private lemma card_odd_mod_class_le_param {M N r : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (x - 1) / 2 % M = r)).card : ℝ) ≤
      (N : ℝ) / (M : ℝ) := by
  let L := (N + 1) / 2
  let Q := (L + M - 1) / M
  have hle_nat : ((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (x - 1) / 2 % M = r)).card ≤ Q := by
    have hcard : ((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (x - 1) / 2 % M = r)).card ≤
        (Finset.range Q).card := by
      refine Finset.card_le_card_of_injOn (fun x => (x - 1) / 2 / M) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hx ⊢
        have hq : (x - 1) / 2 / M * M ≤ (x - 1) / 2 := Nat.div_mul_le_self _ _
        have hL : L ≤ Q * M := by
          have hd := Nat.div_add_mod (L + M - 1) M
          have hm := Nat.mod_lt (L + M - 1) hM
          have hc : Q * M = M * Q := mul_comm Q M
          change M * Q + (L + M - 1) % M = L + M - 1 at hd
          omega
        exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hq (lt_of_lt_of_le (by omega) hL))
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
        dsimp only at heq
        have h1 := Nat.div_add_mod ((x1 - 1) / 2) M
        have h2 := Nat.div_add_mod ((x2 - 1) / 2) M
        rw [heq, hx1.2.2, ← hx2.2.2] at h1
        have : (x1 - 1) / 2 = (x2 - 1) / 2 := by linarith
        have hx1p : 1 ≤ x1 := (Finset.mem_Icc.mp hx1.1).1
        have hx2p : 1 ≤ x2 := (Finset.mem_Icc.mp hx2.1).1
        omega
    rwa [Finset.card_range] at hcard
  have hQM : Q * M ≤ N := by
    have h1 : Q * M ≤ L + M - 1 := Nat.div_mul_le_self (L + M - 1) M
    omega
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [le_div_iff₀ hM_pos]
  calc (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (x - 1) / 2 % M = r)).card : ℝ) * M
      ≤ (Q : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hle_nat) hM_pos.le
    _ ≤ (N : ℝ) := by exact_mod_cast hQM

/-- Parametric `p, c`-independent finite-`N` two-sided valuation-sum Chernoff theorem. -/
theorem all_odd_p_two_sided_valsum_chernoff {p c k N : ℕ} {δ : ℝ}
    (hp_odd : p % 2 = 1) (hc_odd : c % 2 = 1) (hk : 1 ≤ k)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hN : 16 ≤ N)
    (hlo_le : Nat.ceil ((2 - δ) * (k : ℝ)) ≤ Nat.log 2 N)
    (hhi_le : Nat.floor ((2 + δ) * (k : ℝ)) ≤ Nat.log 2 N) :
    let Slo := Nat.ceil ((2 - δ) * (k : ℝ))
    let Shi := Nat.floor ((2 + δ) * (k : ℝ))
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ Shi ≤ syrValSumP p c x k)).card : ℝ) ≤
      (N : ℝ) * (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 6)) ∧
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Slo)).card : ℝ) ≤
      (N : ℝ) * (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 4)) := by
  intro Slo Shi
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hSlo_k : k ≤ Slo := by
    have : (k : ℝ) ≤ (2 - δ) * (k : ℝ) := by nlinarith
    exact_mod_cast le_trans this (Nat.le_ceil _)
  have hShi_k : k ≤ Shi := by
    refine Nat.le_floor ?_
    have : (k : ℝ) ≤ (2 + δ) * (k : ℝ) := by nlinarith
    exact this
  have hpow_lo : 2 ^ Slo ≤ N :=
    le_trans (Nat.pow_le_pow_right (by omega) hlo_le) (Nat.pow_log_le_self 2 (by omega))
  have hpow_hi : 2 ^ Shi ≤ N :=
    le_trans (Nat.pow_le_pow_right (by omega) hhi_le) (Nat.pow_log_le_self 2 (by omega))
  constructor
  · have htail := finite_N_prefix_stopping_upper_tail p c k Shi N hp_odd hc_odd hk hShi_k hpow_hi
    set s : ℝ := 1 / (1 + δ)
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hb := div_le_div_of_nonneg_right (binomial_lower_chernoff (Shi - 1) k hs0 hs1)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (Shi - 1))
    have hch : (∑ j ∈ Finset.range k, (Nat.choose (Shi - 1) j : ℝ)) / (2 : ℝ) ^ (Shi - 1) ≤
        s * ((1 + s) / 2) ^ (Shi - 1) * s⁻¹ ^ k := by
      refine hb.trans_eq ?_
      have h1 : (1 + s) ^ (Shi - 1) / (2 : ℝ) ^ (Shi - 1) = ((1 + s) / 2) ^ (Shi - 1) :=
        (div_pow _ _ _).symm
      have h2 : (s ^ k)⁻¹ = s⁻¹ ^ k := (inv_pow s k).symm
      calc (1 + s) ^ (Shi - 1) * s / s ^ k / (2 : ℝ) ^ (Shi - 1)
          = s * ((1 + s) ^ (Shi - 1) / (2 : ℝ) ^ (Shi - 1)) * (s ^ k)⁻¹ := by ring
        _ = s * ((1 + s) / 2) ^ (Shi - 1) * s⁻¹ ^ k := by rw [h1, h2]
    have hbase_eq : (1 + s) / 2 = (2 + δ) / (2 * (1 + δ)) := by
      dsimp [s]; field_simp [show (1 + δ : ℝ) ≠ 0 by linarith]; ring
    have hbase_pos : 0 < (1 + s) / 2 := by positivity
    have hbase_lt1 : (1 + s) / 2 < 1 := by rw [hbase_eq, div_lt_one (by linarith)]; linarith
    have hShi_lb : (2 + δ) * (k : ℝ) - 2 ≤ ((Shi - 1 : ℕ) : ℝ) := by
      have hlt : (2 + δ) * (k : ℝ) < (Shi : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [Nat.cast_sub (by omega : 1 ≤ Shi), Nat.cast_one]; linarith
    have hpow_le : ((1 + s) / 2) ^ (Shi - 1) ≤
        ((1 + s) / 2) ^ (-(2 : ℝ)) * ((1 + s) / 2) ^ ((2 + δ) * (k : ℝ)) := by
      rw [← Real.rpow_natCast ((1 + s) / 2), ← Real.rpow_add hbase_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_lt1.le (by linarith)
    have hpref : s * ((1 + s) / 2) ^ (-(2 : ℝ)) ≤ 1 := by
      rw [hbase_eq, Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, div_pow, inv_div]
      dsimp [s]; field_simp [show (1 + δ : ℝ) ≠ 0 by linarith, show (2 + δ : ℝ) ≠ 0 by linarith]
      nlinarith
    have hkl_eq : ((1 + s) / 2) ^ ((2 + δ) * (k : ℝ)) * s⁻¹ ^ k =
        Real.exp ((k : ℝ) * ((2 + δ) * Real.log ((2 + δ) / 2) - (1 + δ) * Real.log (1 + δ))) := by
      have hsi : s⁻¹ = 1 + δ := by dsimp [s]; field_simp [show (1 + δ : ℝ) ≠ 0 by linarith]
      have h1p : 0 < 1 + δ := by linarith
      have h2p : 0 < 2 + δ := by linarith
      have hlog_eq : Real.log ((2 + δ) / (2 * (1 + δ))) =
          Real.log ((2 + δ) / 2) - Real.log (1 + δ) := by
        rw [show (2 + δ) / (2 * (1 + δ)) = ((2 + δ) / 2) / (1 + δ) by rw [div_div],
          Real.log_div (by positivity) h1p.ne']
      rw [hbase_eq, hsi, ← Real.rpow_natCast (1 + δ) k,
        Real.rpow_def_of_pos (div_pos h2p (by linarith : 0 < 2 * (1 + δ))),
        Real.rpow_def_of_pos h1p, ← Real.exp_add, hlog_eq]
      congr 1; ring
    have hexp_bd : Real.exp ((k : ℝ) * ((2 + δ) * Real.log ((2 + δ) / 2) -
        (1 + δ) * Real.log (1 + δ))) ≤ (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 6)) := by
      have hf := kl_upper_le_neg_sq_div_six hδ0.le hδ1
      calc _ ≤ Real.exp (-(δ ^ 2 * (k : ℝ) / 6)) :=
              Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 6)) := exp_neg_le_two_rpow_neg (by positivity)
    have hratio : (∑ j ∈ Finset.range k, (Nat.choose (Shi - 1) j : ℝ)) / (2 : ℝ) ^ (Shi - 1) ≤
        (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 6)) := by
      calc _ ≤ s * (((1 + s) / 2) ^ (-(2 : ℝ)) * ((1 + s) / 2) ^ ((2 + δ) * (k : ℝ))) * s⁻¹ ^ k :=
              le_trans hch (by gcongr)
        _ = (s * ((1 + s) / 2) ^ (-(2 : ℝ))) * (((1 + s) / 2) ^ ((2 + δ) * (k : ℝ)) * s⁻¹ ^ k) := by ring
        _ ≤ 1 * (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 6)) := by
              rw [hkl_eq]; exact mul_le_mul hpref hexp_bd (Real.exp_pos _).le (by norm_num)
        _ = (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 6)) := one_mul _
    rw [mul_div_assoc] at htail
    exact le_trans htail (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _))
  · have htail := finite_N_prefix_stopping_lower_tail p c k Slo N hp_odd hc_odd hk hSlo_k hpow_lo
    set t : ℝ := 1 / (1 - δ)
    have ht1 : 1 ≤ t := by rw [le_div_iff₀ (by linarith)]; linarith
    have ht0 : 0 < t := by linarith
    have hb := div_le_div_of_nonneg_right (binomial_upper_chernoff (Slo - 1) k ht1)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (Slo - 1))
    rw [show Slo - 1 + 1 = Slo by omega] at hb
    have hch : (∑ j ∈ Finset.Ico k Slo, (Nat.choose (Slo - 1) j : ℝ)) / (2 : ℝ) ^ (Slo - 1) ≤
        ((1 + t) / 2) ^ (Slo - 1) * t⁻¹ ^ k := by
      refine hb.trans_eq ?_
      have h1 : (1 + t) ^ (Slo - 1) / (2 : ℝ) ^ (Slo - 1) = ((1 + t) / 2) ^ (Slo - 1) :=
        (div_pow _ _ _).symm
      have h2 : (t ^ k)⁻¹ = t⁻¹ ^ k := (inv_pow t k).symm
      calc (1 + t) ^ (Slo - 1) / t ^ k / (2 : ℝ) ^ (Slo - 1)
          = ((1 + t) ^ (Slo - 1) / (2 : ℝ) ^ (Slo - 1)) * (t ^ k)⁻¹ := by ring
        _ = ((1 + t) / 2) ^ (Slo - 1) * t⁻¹ ^ k := by rw [h1, h2]
    have hbase_eq : (1 + t) / 2 = (2 - δ) / (2 * (1 - δ)) := by
      dsimp [t]; field_simp [show (1 - δ : ℝ) ≠ 0 by linarith]; ring
    have hbase_gt1 : 1 ≤ (1 + t) / 2 := by rw [hbase_eq, le_div_iff₀ (by linarith)]; linarith
    have hSlo_ub : ((Slo - 1 : ℕ) : ℝ) ≤ (2 - δ) * (k : ℝ) := by
      have hlt : (Slo : ℝ) < (2 - δ) * (k : ℝ) + 1 := Nat.ceil_lt_add_one (by nlinarith)
      rw [Nat.cast_sub (by omega : 1 ≤ Slo), Nat.cast_one]; linarith
    have hpow_le : ((1 + t) / 2) ^ (Slo - 1) ≤ ((1 + t) / 2) ^ ((2 - δ) * (k : ℝ)) := by
      rw [← Real.rpow_natCast ((1 + t) / 2)]
      exact Real.rpow_le_rpow_of_exponent_le hbase_gt1 hSlo_ub
    have hkl_eq : ((1 + t) / 2) ^ ((2 - δ) * (k : ℝ)) * t⁻¹ ^ k =
        Real.exp ((k : ℝ) * ((2 - δ) * Real.log ((2 - δ) / 2) - (1 - δ) * Real.log (1 - δ))) := by
      have hti : t⁻¹ = 1 - δ := by dsimp [t]; field_simp [show (1 - δ : ℝ) ≠ 0 by linarith]
      have h2m : 0 < 2 - δ := by linarith
      have h1m : 0 < 1 - δ := by linarith
      have hlog_eq : Real.log ((2 - δ) / (2 * (1 - δ))) =
          Real.log ((2 - δ) / 2) - Real.log (1 - δ) := by
        rw [show (2 - δ) / (2 * (1 - δ)) = ((2 - δ) / 2) / (1 - δ) by rw [div_div],
          Real.log_div (by positivity) h1m.ne']
      rw [hbase_eq, hti, ← Real.rpow_natCast (1 - δ) k,
        Real.rpow_def_of_pos (div_pos h2m (by linarith : 0 < 2 * (1 - δ))),
        Real.rpow_def_of_pos h1m, ← Real.exp_add, hlog_eq]
      congr 1; ring
    have hexp_bd : Real.exp ((k : ℝ) * ((2 - δ) * Real.log ((2 - δ) / 2) -
        (1 - δ) * Real.log (1 - δ))) ≤ (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 4)) := by
      have hg := kl_lower_le_neg_sq_div_four hδ0.le (by linarith)
      calc _ ≤ Real.exp (-(δ ^ 2 * (k : ℝ) / 4)) := Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 4)) := exp_neg_le_two_rpow_neg (by positivity)
    have hratio : (∑ j ∈ Finset.Ico k Slo, (Nat.choose (Slo - 1) j : ℝ)) / (2 : ℝ) ^ (Slo - 1) ≤
        (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 4)) := by
      calc _ ≤ ((1 + t) / 2) ^ ((2 - δ) * (k : ℝ)) * t⁻¹ ^ k := le_trans hch (by gcongr)
        _ ≤ (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 4)) := hkl_eq ▸ hexp_bd
    rw [mul_div_assoc] at htail
    exact le_trans htail (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _))

/-- Parametric `p, c`-independent suffix lower-tail bound (`S_k - S_{k-r} < (2 - δ) r - β log_2 N`). -/
theorem all_odd_p_suffix_lower_tail_param {p c k r N : ℕ} {δ β : ℝ}
    (hp_odd : p % 2 = 1) (hc_odd : c % 2 = 1) (hr : r ≤ k)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hβ0 : 0 < β) (hN : 16 ≤ N)
    (hhi_le : Nat.floor ((2 + δ) * (k : ℝ)) ≤ Nat.log 2 N) :
    let Shi := Nat.floor ((2 + δ) * (k : ℝ))
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Shi ∧
        ((syrValSumP p c x k - syrValSumP p c x (k - r) : ℕ) : ℝ) <
          (2 - δ) * (r : ℝ) - β * (Real.log (N : ℝ) / Real.log 2))).card : ℝ) ≤
      (N : ℝ) * (N : ℝ) ^ (-(δ * β / 2)) := by
  intro Shi
  have hShi : 2 ^ Shi ≤ N :=
    le_trans (Nat.pow_le_pow_right (by omega) hhi_le) (Nat.pow_log_le_self 2 (by omega))
  set u : ℝ := (2 - δ) / (2 * (1 - δ))
  have hu1 : 1 < u := by dsimp [u]; rw [one_lt_div (by linarith)]; linarith
  have hu0 : 0 < u := by linarith
  have h2u : 2 * u - 1 = 1 / (1 - δ) := by
    dsimp [u]; field_simp [show (1 - δ : ℝ) ≠ 0 by linarith]; ring
  set L : ℝ := Real.log (N : ℝ) / Real.log 2
  have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
    (Real.log_pos (by norm_num)).le
  have hbd := finite_N_suffix_tail_bound (M := (2 - δ) * (r : ℝ) - β * L)
    hp_odd hc_odd hr hShi hu1
  have hu_kl : u ^ ((2 - δ) * (r : ℝ)) * (2 * u - 1)⁻¹ ^ r ≤ 1 := by
    rw [h2u, one_div, inv_inv, ← Real.rpow_natCast (1 - δ) r,
      Real.rpow_def_of_pos hu0, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 - δ),
      ← Real.exp_add]
    have hg := kl_lower_le_neg_sq_div_four hδ0.le (by linarith)
    have hlog : Real.log u = Real.log ((2 - δ) / 2) - Real.log (1 - δ) := by
      dsimp [u]; rw [show (2 - δ) / (2 * (1 - δ)) = ((2 - δ) / 2) / (1 - δ) by rw [div_div],
        Real.log_div (div_pos (by linarith) (by norm_num)).ne' (by linarith)]
    rw [hlog]
    exact Real.exp_le_one_iff.mpr (by
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hsq : -(δ ^ 2) / 4 ≤ 0 := by nlinarith [sq_nonneg δ]
      nlinarith)
  have hu_lb : (2 : ℝ) ^ (δ / 2) ≤ u := by
    have h1 := two_rpow_le_one_add (by linarith : 0 ≤ δ / 2) (by linarith : δ / 2 ≤ 1)
    have h2 : 1 + δ / 2 ≤ u := by dsimp [u]; rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hu_neg : u ^ (-(β * L)) ≤ (N : ℝ) ^ (-(δ * β / 2)) := by
    calc u ^ (-(β * L))
        ≤ ((2 : ℝ) ^ (δ / 2)) ^ (-(β * L)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hu_lb (by nlinarith)
      _ = ((2 : ℝ) ^ L) ^ (-(δ * β / 2)) := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ = (N : ℝ) ^ (-(δ * β / 2)) := by rw [two_rpow_log2_eq (by omega)]
  have hsplit : u ^ ((2 - δ) * (r : ℝ) - β * L) * (2 * u - 1)⁻¹ ^ r =
      (u ^ ((2 - δ) * (r : ℝ)) * (2 * u - 1)⁻¹ ^ r) * u ^ (-(β * L)) := by
    rw [sub_eq_add_neg, Real.rpow_add hu0]; ring
  calc _ ≤ (N : ℝ) * (u ^ ((2 - δ) * (r : ℝ) - β * L) * (2 * u - 1)⁻¹ ^ r) := by
          linarith
    _ = (N : ℝ) * ((u ^ ((2 - δ) * (r : ℝ)) * (2 * u - 1)⁻¹ ^ r) * u ^ (-(β * L))) := by
          rw [hsplit]
    _ ≤ (N : ℝ) * (1 * (N : ℝ) ^ (-(δ * β / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hu_kl hu_neg (by positivity) (by norm_num))
            (Nat.cast_nonneg _)
    _ = (N : ℝ) * (N : ℝ) ^ (-(δ * β / 2)) := by ring

/-- Parametric `p, c`-independent all-`t ≤ k` prefix upper-tail bound
(`S_t ≥ (2 + δ) t + β log_2 N`) reusing `valVecP_injective_mod` and `geom_Icc_sum_le`. -/
theorem all_odd_p_prefix_upper_tail_all_t {p c k t N : ℕ} {δ β : ℝ}
    (hp_odd : p % 2 = 1) (hc_odd : c % 2 = 1) (ht : t ≤ k)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hβ0 : 0 < β) (hN : 16 ≤ N)
    (hhi_le : Nat.floor ((2 + δ) * (k : ℝ)) ≤ Nat.log 2 N) :
    let Shi := Nat.floor ((2 + δ) * (k : ℝ))
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Shi ∧
        (2 + δ) * (t : ℝ) + β * (Real.log (N : ℝ) / Real.log 2) ≤
          (syrValSumP p c x t : ℝ))).card : ℝ) ≤
      (N : ℝ) * (N : ℝ) ^ (-(2 * δ * β / 5)) := by
  intro Shi
  have hShi : 2 ^ Shi ≤ N :=
    le_trans (Nat.pow_le_pow_right (by omega) hhi_le) (Nat.pow_log_le_self 2 (by omega))
  set u : ℝ := (2 + δ) / (2 * (1 + δ))
  have hu_gt_half : (1 : ℝ) / 2 < u := by dsimp [u]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hu0 : 0 < u := by linarith
  have hu_lt1 : u < 1 := by dsimp [u]; rw [div_lt_one (by linarith)]; linarith
  have h2u : 2 * u - 1 = 1 / (1 + δ) := by
    dsimp [u]; field_simp [show (1 + δ : ℝ) ≠ 0 by linarith]; ring
  set L : ℝ := Real.log (N : ℝ) / Real.log 2
  have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
    (Real.log_pos (by norm_num)).le
  set M : ℝ := (2 + δ) * (t : ℝ) + β * L
  let bad := (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Shi ∧
    M ≤ (syrValSumP p c x t : ℝ))
  let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 Shi)
  let Vbad := box.filter (fun v => (∑ j : Fin k, v j) < Shi ∧
    M ≤ ∑ j : Fin k, if j.val < t then (v j : ℝ) else 0)
  have hpref_eq : ∀ x : ℕ,
      (∑ j : Fin k, if j.val < t then valVecP p c x k j else 0) = syrValSumP p c x t := by
    intro x
    have haux : ∀ n m : ℕ, m ≤ n →
        (∑ j : Fin n, if j.val < m then valVecP p c x n j else 0) = syrValSumP p c x m := by
      intro n; induction n with
      | zero => intro m hm; simp [show m = 0 by omega, syrValSumP]
      | succ n ih =>
          intro m hm
          by_cases hmn : m ≤ n
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_last, show ¬ (n < m) by omega, ↓reduceIte, add_zero]
            simpa [valVecP] using ih m hmn
          · have : m = n + 1 := by omega
            subst this; rw [syrValSumP_eq_sum_valVec]
            exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    exact haux k t ht
  have hmap : ∀ x ∈ bad, valVecP p c x k ∈ Vbad := fun x hx => by
    simp only [bad, Finset.mem_filter, Finset.mem_Icc] at hx
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_, ?_, ?_⟩
    · have hv1 := (syrOddStepP_spec hp_odd hc_odd
        (syrOddStepP_iter_odd (k := j.val) hp_odd hc_odd hx.2.1)).1
      have hle := Finset.single_le_sum (f := valVecP p c x k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [← syrValSumP_eq_sum_valVec] at hle; exact ⟨hv1, by omega⟩
    · rw [← syrValSumP_eq_sum_valVec]; exact hx.2.2.1
    · have hsub : (syrValSumP p c x t : ℝ) =
          ∑ j : Fin k, if j.val < t then (valVecP p c x k j : ℝ) else 0 := by
        rw [← hpref_eq x]; push_cast
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [← hsub]; exact hx.2.2.2
  have hfibre : ∀ v ∈ Vbad,
      ((bad.filter (fun x => valVecP p c x k = v)).card : ℝ) ≤
        (N : ℝ) / (2 : ℝ) ^ (∑ j : Fin k, v j) := by
    intro v hv
    set m := ∑ j : Fin k, v j
    have h2m : 2 * 2 ^ m ≤ N := le_trans (by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt (Finset.mem_filter.mp hv).2.1)) hShi
    by_cases hne : (bad.filter (fun x => valVecP p c x k = v)).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hsub : bad.filter (fun x => valVecP p c x k = v) ⊆
          (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (x - 1) / 2 % 2 ^ m = (x0 - 1) / 2 % 2 ^ m) := by
        intro x hx; simp only [Finset.mem_filter, bad] at hx0 hx ⊢; refine ⟨hx.1.1, hx.1.2.1, ?_⟩
        have hdvd := valVecP_injective_mod p c k x x0 hp_odd hc_odd hx.1.2.1 hx0.1.2.1
          (hx.2.trans hx0.2.symm)
        rw [syrValSumP_eq_sum_valVec, hx.2, show (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m by ring,
          show (x : ℤ) - x0 = 2 * (((x - 1) / 2 : ℤ) - (x0 - 1) / 2) by omega] at hdvd
        have hnat := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
          ((mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd))
        rw [show (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) by have := (Finset.mem_Icc.mp hx.1.1).1; omega,
          show (x0 : ℤ) - 1 = ((x0 - 1 : ℕ) : ℤ) by have := (Finset.mem_Icc.mp hx0.1.1).1; omega] at hnat
        exact_mod_cast hnat
      simpa using le_trans (by exact_mod_cast Finset.card_le_card hsub)
        (card_odd_mod_class_le_param (M := 2 ^ m) (r := (x0 - 1) / 2 % 2 ^ m)
          (Nat.one_le_pow m 2 (by decide)) h2m)
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  let wt : Fin k → ℕ → ℝ := fun j a => if j.val < t then (2 * u)⁻¹ ^ a else (2 : ℝ)⁻¹ ^ a
  have hwt_nn : ∀ j a, 0 ≤ wt j a := fun _ _ => by dsimp [wt]; split_ifs <;> positivity
  have hterm : ∀ v ∈ Vbad,
      ((2 : ℝ) ^ (∑ j : Fin k, v j))⁻¹ ≤ u ^ M * ∏ j : Fin k, wt j (v j) := fun v hv => by
    set ss : ℝ := ∑ j : Fin k, if j.val < t then (v j : ℝ) else 0
    have hprod : ∏ j : Fin k, wt j (v j) = ((2 : ℝ) ^ (∑ j : Fin k, v j))⁻¹ * (u ^ ss)⁻¹ := by
      have h1 : ∀ j : Fin k, wt j (v j) =
          (2 : ℝ)⁻¹ ^ v j * u ^ (-(if j.val < t then (v j : ℝ) else 0)) := fun j => by
        dsimp [wt]; split_ifs
        · rw [mul_inv, mul_pow, inv_pow, inv_pow, Real.rpow_neg hu0.le, Real.rpow_natCast]
        · simp
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← Real.rpow_sum_of_pos hu0, Finset.sum_neg_distrib, inv_pow, Real.rpow_neg hu0.le]
      rfl
    rw [hprod]
    have hle : u ^ ss ≤ u ^ M :=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu_lt1.le (Finset.mem_filter.mp hv).2.2
    have hpos : 0 < u ^ ss := Real.rpow_pos_of_pos hu0 ss
    calc ((2 : ℝ) ^ (∑ j : Fin k, v j))⁻¹
        = (u ^ ss) * (((2 : ℝ) ^ (∑ j : Fin k, v j))⁻¹ * (u ^ ss)⁻¹) := by field_simp [hpos.ne']
      _ ≤ u ^ M * (((2 : ℝ) ^ (∑ j : Fin k, v j))⁻¹ * (u ^ ss)⁻¹) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg (by positivity) (inv_nonneg.mpr hpos.le))
  have hcol : ∀ j : Fin k,
      ∑ a ∈ Finset.Icc 1 Shi, wt j a ≤ if j.val < t then (2 * u - 1)⁻¹ else 1 := fun j => by
    dsimp [wt]; split_ifs
    · have h2u_pos : 0 < 2 * u - 1 := by linarith
      exact (geom_Icc_sum_le (by positivity) (by rw [inv_lt_one_iff₀]; right; linarith)).trans_eq
        (by field_simp [hu0.ne', h2u_pos.ne'])
    · linarith [geom_Icc_sum_le (M := Shi) (q := (2 : ℝ)⁻¹) (by positivity) (by norm_num)]
  have hcpref : (Finset.univ.filter (fun j : Fin k => j.val < t)).card = t :=
    (Finset.card_bij (fun j _ => j.val)
      (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun a ha => ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans
      (Finset.card_range t)
  have hpart : (bad.card : ℝ) = ∑ v ∈ Vbad, ((bad.filter (fun x => valVecP p c x k = v)).card : ℝ) := by
    have : bad = Vbad.biUnion (fun v => bad.filter (fun x => valVecP p c x k = v)) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hx => ⟨valVecP p c x k, hmap x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    conv_lhs => rw [this]
    rw [Finset.card_biUnion (fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    push_cast; rfl
  have hstep : (bad.card : ℝ) ≤ (N : ℝ) * (u ^ M * (2 * u - 1)⁻¹ ^ t) := by
    calc (bad.card : ℝ)
        ≤ ∑ v ∈ Vbad, (N : ℝ) / (2 : ℝ) ^ (∑ j : Fin k, v j) :=
            hpart ▸ Finset.sum_le_sum hfibre
      _ = (N : ℝ) * ∑ v ∈ Vbad, ((2 : ℝ) ^ (∑ j : Fin k, v j))⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => div_eq_mul_inv _ _
      _ ≤ (N : ℝ) * u ^ M * ∑ v ∈ box, ∏ j : Fin k, wt j (v j) := by
            have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg N)
            have h2 : ∑ v ∈ Vbad, ∏ j : Fin k, wt j (v j) ≤ ∑ v ∈ box, ∏ j : Fin k, wt j (v j) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun v _ _ => Finset.prod_nonneg fun j _ => hwt_nn j (v j))
            rw [← Finset.mul_sum] at h1
            have h3 := mul_le_mul_of_nonneg_left h2
              (mul_nonneg (Nat.cast_nonneg N) (Real.rpow_pos_of_pos hu0 M).le)
            linarith [show (N : ℝ) * (u ^ M * ∑ v ∈ Vbad, ∏ j : Fin k, wt j (v j)) =
              (N : ℝ) * u ^ M * ∑ v ∈ Vbad, ∏ j : Fin k, wt j (v j) by ring]
      _ = (N : ℝ) * u ^ M * ∏ j : Fin k, ∑ a ∈ Finset.Icc 1 Shi, wt j a := by
            rw [Finset.prod_univ_sum]
      _ ≤ (N : ℝ) * u ^ M * (2 * u - 1)⁻¹ ^ t := by
            have hp : ∏ j : Fin k, ∑ a ∈ Finset.Icc 1 Shi, wt j a ≤
                ∏ j : Fin k, (if j.val < t then (2 * u - 1)⁻¹ else 1) := by
              gcongr with j _; exact hcol j
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcpref] at hp
            exact mul_le_mul_of_nonneg_left hp
              (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hu0 M).le)
      _ = (N : ℝ) * (u ^ M * (2 * u - 1)⁻¹ ^ t) := by ring
  have hu_kl : u ^ ((2 + δ) * (t : ℝ)) * (2 * u - 1)⁻¹ ^ t ≤ 1 := by
    rw [h2u, one_div, inv_inv, ← Real.rpow_natCast (1 + δ) t,
      Real.rpow_def_of_pos hu0, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + δ),
      ← Real.exp_add]
    have hf := kl_upper_le_neg_sq_div_six hδ0.le hδ1
    have hlog : Real.log u = Real.log ((2 + δ) / 2) - Real.log (1 + δ) := by
      dsimp [u]; rw [show (2 + δ) / (2 * (1 + δ)) = ((2 + δ) / 2) / (1 + δ) by rw [div_div],
        Real.log_div (by positivity) (by linarith)]
    rw [hlog]
    exact Real.exp_le_one_iff.mpr (by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have hsq : -(δ ^ 2) / 6 ≤ 0 := by nlinarith [sq_nonneg δ]
      nlinarith)
  have hu_ub : u ≤ (2 : ℝ) ^ (-(2 * δ / 5)) := by
    have h1 : u ≤ 1 - 2 * δ / 5 := by dsimp [u]; rw [div_le_iff₀ (by linarith)]; nlinarith
    exact le_trans h1 (le_trans (by linarith [Real.add_one_le_exp (-(2 * δ / 5))])
      (exp_neg_le_two_rpow_neg (by linarith)))
  have hu_pos_exp : u ^ (β * L) ≤ (N : ℝ) ^ (-(2 * δ * β / 5)) := by
    calc u ^ (β * L)
        ≤ ((2 : ℝ) ^ (-(2 * δ / 5))) ^ (β * L) :=
          Real.rpow_le_rpow hu0.le hu_ub (by nlinarith)
      _ = ((2 : ℝ) ^ L) ^ (-(2 * δ * β / 5)) := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ = (N : ℝ) ^ (-(2 * δ * β / 5)) := by rw [two_rpow_log2_eq (by omega)]
  have hsplit : u ^ M * (2 * u - 1)⁻¹ ^ t =
      (u ^ ((2 + δ) * (t : ℝ)) * (2 * u - 1)⁻¹ ^ t) * u ^ (β * L) := by
    dsimp [M]; rw [Real.rpow_add hu0]; ring
  calc (bad.card : ℝ)
      ≤ (N : ℝ) * ((u ^ ((2 + δ) * (t : ℝ)) * (2 * u - 1)⁻¹ ^ t) * u ^ (β * L)) :=
        hsplit ▸ hstep
    _ ≤ (N : ℝ) * (1 * (N : ℝ) ^ (-(2 * δ * β / 5))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu_kl hu_pos_exp (by positivity) (by norm_num))
          (Nat.cast_nonneg _)
    _ = (N : ℝ) * (N : ℝ) ^ (-(2 * δ * β / 5)) := by ring

end PostTaoBridge.OddCKorecOptimalScalingBase

/- APAF Bioinformatics | OddCKorecOptimalScalingBase.lean | Approved | 2026-12-28 -/
