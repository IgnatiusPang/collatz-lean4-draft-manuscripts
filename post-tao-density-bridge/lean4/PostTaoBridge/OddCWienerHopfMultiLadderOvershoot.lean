/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import PostTaoBridge.OddCWienerHopfMultiLadderConc

/-!
# `r`-Record Ladder-Time Moments & `NegBin(r, 1/2)` Overshoot MGF (`PT #321`)

Builds on `OddCWienerHopfMultiLadderConc`:
1. `oddShell_p3_rth_desc_time_moment_hierarchy`:
   `shellDescRthMoment 3 c M K r k ≤ (C_3(19 / 18)^r + 1) * k! * 19^k` under `3 * K ≤ M - 1`.
2. `cumMinDropFrom`, `cumMinDropFrom_bounds`, `negbin_overshoot_tsum_exact`,
   `cyl_negbin_overshoot_bound_gen`, and `negbin_overshoot_mgf_exact_and_cyl_bound`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfMultiLadderOvershoot

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfCramerSharpening
open PostTaoBridge.OddCWienerHopfDownwardSharpening
open PostTaoBridge.OddCWienerHopfP3Renewal
open PostTaoBridge.OddCWienerHopfSpitzerBase
open PostTaoBridge.OddCWienerHopfSpitzerMoments
open PostTaoBridge.OddCWienerHopfMultiLadderBase
open PostTaoBridge.OddCWienerHopfMultiLadderP3GF
open PostTaoBridge.OddCWienerHopfMultiLadderPge5GF
open PostTaoBridge.OddCWienerHopfMultiLadderConc

/-! ## 1. All-Order `r`-Record Ladder-Time Moments (`p = 3`, `dyadicOddShell M`) -/

/-- `k`-th moment `E_shell[(tau_-^(r) ∧ K)^k]` on `dyadicOddShell M`. -/
noncomputable def shellDescRthMoment (p c M K r k : ℕ) : ℝ :=
  (∑ x ∈ dyadicOddShell M, (rthDescTruncTau p c x r 1 K : ℝ) ^ k) / ((dyadicOddShell M).card : ℝ)

/-- All-order `r`-record ladder-time moment hierarchy on `dyadicOddShell M` (`p = 3`, `3 * K ≤ M - 1`). -/
theorem oddShell_p3_rth_desc_time_moment_hierarchy {c M K r k : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hr : 1 ≤ r) (hk : 1 ≤ k) (h3K : 3 * K ≤ M - 1) :
    shellDescRthMoment 3 c M K r k ≤
      (((2 : ℝ) ^ (1 + theta1P 3 (19 / 18)) - 1) ^ r + 1) * (k.factorial : ℝ) * (19 : ℝ) ^ k := by
  have hs_le : (19 : ℝ) / 18 ≤ sStarP 3 := p3_rho_star_lt_eighteen_nineteenths.2.1.le
  set C3 := (2 : ℝ) ^ (1 + theta1P 3 (19 / 18)) - 1
  have hC3_pos : 0 < C3 := by linarith [(p3_C3_eq_s_mul_three_rpow (by norm_num) hs_le).2.1]
  have htail_bd : ∀ t < K,
      (((dyadicOddShell M).filter (fun x => t < rthDescTruncTau 3 c x r 1 K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ (C3 ^ r + 1) * (18 / 19 : ℝ) ^ t := fun t ht => by
    have heq : (dyadicOddShell M).filter (fun x => t < rthDescTruncTau 3 c x r 1 K) =
        (dyadicOddShell M).filter (fun x => numDescRec 3 c x t < r) := by
      ext x; simp only [Finset.mem_filter, rthDescTruncTau_gt_iff hr K t ht]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h0; by_contra hge; push Not at hge
        have := (rthDescStep_pos_iff_le_descRecFrom (p := 3) (by decide) hr).mpr hge
        omega
      · intro hlt; by_contra hne
        have hle : r ≤ numDescRec 3 c x t :=
          (rthDescStep_pos_iff_le_descRecFrom (p := 3) (by decide) hr).mp (by omega)
        omega
    rw [heq]
    have hgen := oddShell_p3_desc_rec_lower_tail_gen (c := c) (M := M) (K := t) (r := r) (s := 19 / 18)
      hc hM hr (by norm_num) hs_le
    have hinv : ((19 : ℝ) / 18) ^ (-(t : ℤ)) = (18 / 19 : ℝ) ^ t := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
    have hch := shell_valsum_gt_pred_chernoff_of_3K (p := 3) (c := c) (M := M) (K := t)
      (by decide) (by decide) hc hM (by omega : 3 * t ≤ M - 1)
    have hch1 : (2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (M - 1) ≤ (18 / 19 : ℝ) ^ t := by
      have h34 : (3 / 4 : ℝ) ^ (M - 1) ≤ (3 / 4 : ℝ) ^ (3 * t) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 * t ≤ M - 1)
      have h27 : (2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (3 * t) = (27 / 32 : ℝ) ^ t := by
        rw [pow_mul, ← mul_pow]; norm_num
      exact le_trans (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity]) hch.2.1
    rw [hinv] at hgen; linarith
  unfold shellDescRthMoment
  rw [shell_moment_eq_sum_tail (dyadicOddShell M) (fun x => rthDescTruncTau 3 c x r 1 K) K k hk
    (fun x _ => rthDescTruncTau_le_steps 3 c x r 1 K)]
  calc ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k) * _
      ≤ ∑ t ∈ Finset.range K, ((k.factorial : ℝ) * (Nat.choose (t + k - 1) (k - 1) : ℝ)) *
          ((C3 ^ r + 1) * (18 / 19 : ℝ) ^ t) :=
        Finset.sum_le_sum fun t ht => mul_le_mul (pow_succ_sub_le_fact_choose t k hk)
          (htail_bd t (Finset.mem_range.mp ht)) (by positivity) (by positivity)
    _ = (C3 ^ r + 1) * (k.factorial : ℝ) * ∑ t ∈ Finset.range K,
          (Nat.choose (t + (k - 1)) (k - 1) : ℝ) * (18 / 19 : ℝ) ^ t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [show t + k - 1 = t + (k - 1) by omega]; ring
    _ ≤ (C3 ^ r + 1) * (k.factorial : ℝ) * (1 / (1 - 18 / 19 : ℝ) ^ ((k - 1) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le (by norm_num) (by norm_num) (k - 1) K)
          (by positivity)
    _ = (C3 ^ r + 1) * (k.factorial : ℝ) * (19 : ℝ) ^ k := by
        rw [Nat.sub_add_cancel hk, show (1 - 18 / 19 : ℝ) = 1 / 19 by norm_num, one_div_pow, one_div_one_div]

/-! ## 2. Exact `NegBin(r, 1/2)` Cumulative Downward Overshoot MGF -/

/-- Exact cumulative minimum downward drop `min(1, lam * min_{1 ≤ t ≤ K} p^t / 2^{S_t})`
for `lam ∈ (0, 1]`. -/
noncomputable def cumMinDropFrom (p c x : ℕ) (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | K + 1 =>
      let v := padicValNat 2 (p * x + c)
      let lam' := lam * (2 : ℝ) ^ v / (p : ℝ)
      if 1 < lam' then (1 / lam') * cumMinDropFrom p c (syrOddStepP p c x) 1 K
      else cumMinDropFrom p c (syrOddStepP p c x) lam' K

lemma cumMinDropFrom_bounds {p c : ℕ} (hp : 1 ≤ p) :
    ∀ (K x : ℕ) (lam : ℝ), 0 < lam → lam ≤ 1 →
      0 < cumMinDropFrom p c x lam K ∧ cumMinDropFrom p c x lam K ≤ 1 ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ K →
        cumMinDropFrom p c x lam K ≤ (1 / lam) * ((p : ℝ) ^ t / (2 : ℝ) ^ syrValSumP p c x t))
  | 0, _, _, _, _ => ⟨by simp [cumMinDropFrom], by simp [cumMinDropFrom], fun _ h1 h0 => by omega⟩
  | K + 1, x, lam, hlam0, hlam1 => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      set v := padicValNat 2 (p * x + c)
      set lam' := lam * (2 : ℝ) ^ v / (p : ℝ)
      have hlam'_pos : 0 < lam' := by dsimp [lam']; positivity
      have hinv1 : 1 / lam' = (1 / lam) * ((p : ℝ) / (2 : ℝ) ^ v) := by
        dsimp [lam']; field_simp [hlam0.ne', hp_pos.ne', (by positivity : (2 : ℝ) ^ v ≠ 0)]
      by_cases hrec : 1 < lam'
      · have ih := cumMinDropFrom_bounds (p := p) (c := c) hp K (syrOddStepP p c x) 1 one_pos le_rfl
        have hdrop_lt : 1 / lam' < 1 := (div_lt_one (by linarith)).mpr hrec
        have hdef : cumMinDropFrom p c x lam (K + 1) =
            (1 / lam') * cumMinDropFrom p c (syrOddStepP p c x) 1 K := by
          simp [cumMinDropFrom, v, lam', hrec]
        rw [hdef]
        refine ⟨mul_pos (div_pos one_pos (by linarith)) ih.1,
          by nlinarith [ih.1, ih.2.1, hdrop_lt], fun t ht1 htK => ?_⟩
        cases t with
        | zero => omega
        | succ t' =>
            cases t' with
            | zero =>
                simp only [syrValSumP, add_zero, zero_add, pow_one]; rw [hinv1]
                change (1 / lam) * ((p : ℝ) / (2 : ℝ) ^ v) * cumMinDropFrom p c (syrOddStepP p c x) 1 K ≤
                  (1 / lam) * ((p : ℝ) / (2 : ℝ) ^ v)
                nlinarith [ih.2.1, show (0 : ℝ) ≤ (1 / lam) * ((p : ℝ) / (2 : ℝ) ^ v) by positivity]
            | succ t'' =>
                have hi := ih.2.2 (t'' + 1) (by omega) (by omega)
                rw [one_div_one, one_mul] at hi
                simp only [syrValSumP]
                have halg : (1 / lam') * ((p : ℝ) ^ (t'' + 1) / (2 : ℝ) ^ syrValSumP p c (syrOddStepP p c x) (t'' + 1)) =
                    (1 / lam) * ((p : ℝ) ^ (t'' + 2) / (2 : ℝ) ^ (v + syrValSumP p c (syrOddStepP p c x) (t'' + 1))) := by
                  rw [hinv1, pow_add, pow_succ']; ring
                calc _ ≤ (1 / lam') * ((p : ℝ) ^ (t'' + 1) / (2 : ℝ) ^ syrValSumP p c (syrOddStepP p c x) (t'' + 1)) :=
                      mul_le_mul_of_nonneg_left hi (by positivity)
                  _ = _ := halg
      · have ih := cumMinDropFrom_bounds (p := p) (c := c) hp K (syrOddStepP p c x) lam' hlam'_pos (not_lt.mp hrec)
        have hdef : cumMinDropFrom p c x lam (K + 1) =
            cumMinDropFrom p c (syrOddStepP p c x) lam' K := by
          simp [cumMinDropFrom, v, lam', hrec]
        rw [hdef]
        refine ⟨ih.1, ih.2.1, fun t ht1 htK => ?_⟩
        cases t with
        | zero => omega
        | succ t' =>
            cases t' with
            | zero =>
                simp only [syrValSumP, add_zero, zero_add, pow_one]
                have hge1 : (1 : ℝ) ≤ 1 / lam' := (one_le_div hlam'_pos).mpr (not_lt.mp hrec)
                rw [hinv1] at hge1
                change cumMinDropFrom p c (syrOddStepP p c x) lam' K ≤ (1 / lam) * ((p : ℝ) / (2 : ℝ) ^ v)
                linarith [ih.2.1]
            | succ t'' =>
                have hi := ih.2.2 (t'' + 1) (by omega) (by omega)
                have hS : syrValSumP p c x (t'' + 1 + 1) =
                    v + syrValSumP p c (syrOddStepP p c x) (t'' + 1) := by simp [syrValSumP, v]
                rw [hS]
                have halg : (1 / lam') * ((p : ℝ) ^ (t'' + 1) / (2 : ℝ) ^ syrValSumP p c (syrOddStepP p c x) (t'' + 1)) =
                    (1 / lam) * ((p : ℝ) ^ (t'' + 1 + 1) / (2 : ℝ) ^ (v + syrValSumP p c (syrOddStepP p c x) (t'' + 1))) := by
                  rw [hinv1, pow_add, pow_succ']; ring
                linarith

/-- Exact truncated cylinder expectation `E_cyl[cumMinDropFrom^β * 1_{descRec ≥ r ∧ S_K ≤ R}]`. -/
noncomputable def cylMinRatioPowCond (p c K R x0 a r : ℕ) (β : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (2 ^ R),
    if r ≤ numDescRec p c (x0 + 2 * a * j) K ∧ syrValSumP p c (x0 + 2 * a * j) K ≤ R then
      (cumMinDropFrom p c (x0 + 2 * a * j) 1 K) ^ β
    else 0) / (2 : ℝ) ^ R

/-- Exact `NegBin(r, 1/2)` MGF via Cauchy-product induction on `r ≥ 1`. -/
lemma negbin_overshoot_tsum_exact {β : ℝ} (hβ : -1 < β) :
    ∀ r : ℕ, 1 ≤ r →
      (∑' w : ℕ, (Nat.choose (w + r - 1) (r - 1) : ℝ) *
        (1 / (2 : ℝ) ^ (w + r)) * (2 : ℝ) ^ (-β * (w : ℝ))) =
      (1 / (2 - (2 : ℝ) ^ (-β))) ^ r := by
  intro r hr
  have hsum_term : ∀ m : ℕ, Summable (fun w : ℕ =>
      (Nat.choose (w + m) m : ℝ) * (1 / (2 : ℝ) ^ (w + m + 1)) * (2 : ℝ) ^ (-β * (w : ℝ))) := by
    intro m
    have hr_lt1 : (2 : ℝ) ^ (-(β + 1)) < 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : -(β + 1) < 0)
    have hbd : ∀ w : ℕ, (Nat.choose (w + m) m : ℝ) * (1 / (2 : ℝ) ^ (w + m + 1)) *
        (2 : ℝ) ^ (-β * (w : ℝ)) =
        (1 / (2 : ℝ) ^ (m + 1)) * ((Nat.choose (w + m) m : ℝ) * ((2 : ℝ) ^ (-(β + 1))) ^ w) := by
      intro w
      have h2split : (1 : ℝ) / (2 : ℝ) ^ (w + m + 1) = (1 / (2 : ℝ) ^ (m + 1)) * (1 / (2 : ℝ) ^ w) := by
        rw [one_div_mul_one_div, ← pow_add]; congr 2; omega
      have hbw : (1 / (2 : ℝ) ^ w) * (2 : ℝ) ^ (-β * (w : ℝ)) = ((2 : ℝ) ^ (-(β + 1))) ^ w := by
        rw [one_div, ← Real.rpow_natCast (2 : ℝ) w, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(β + 1))) w,
          ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [h2split]
      calc (Nat.choose (w + m) m : ℝ) * ((1 / (2 : ℝ) ^ (m + 1)) * (1 / (2 : ℝ) ^ w)) * (2 : ℝ) ^ (-β * (w : ℝ))
          = (1 / (2 : ℝ) ^ (m + 1)) * ((Nat.choose (w + m) m : ℝ) *
              ((1 / (2 : ℝ) ^ w) * (2 : ℝ) ^ (-β * (w : ℝ)))) := by ring
        _ = _ := by rw [hbw]
    have hsum_m : ∀ k : ℕ, Summable (fun w : ℕ => (Nat.choose (w + k) k : ℝ) * ((2 : ℝ) ^ (-(β + 1))) ^ w) := by
      intro k
      exact summable_of_sum_range_le (c := 1 / (1 - (2 : ℝ) ^ (-(β + 1))) ^ (k + 1))
        (fun w => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) w))
        (fun N => sum_choose_mul_pow_le (by positivity) hr_lt1 k N)
    exact (hsum_m m).mul_left (1 / (2 : ℝ) ^ (m + 1)) |>.congr (fun w => (hbd w).symm)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction m with
  | zero =>
      simp only [zero_add, Nat.add_sub_cancel, pow_one]
      have h1 : (fun w : ℕ => (Nat.choose w 0 : ℝ) * (1 / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (-β * (w : ℝ))) =
          fun w : ℕ => (1 / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (-β * (w : ℝ)) :=
        funext fun w => by simp
      rw [h1]; exact geom0_inf_mgf_exact hβ
  | succ m ih =>
      have hf := hsum_term m
      have hg := hsum_term 0
      simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at hg
      have hf_n : Summable (fun w : ℕ => ‖(Nat.choose (w + m) m : ℝ) * (1 / (2 : ℝ) ^ (w + m + 1)) * (2 : ℝ) ^ (-β * (w : ℝ))‖) :=
        hf.congr fun w => (Real.norm_of_nonneg (by positivity)).symm
      have hg_n : Summable (fun w : ℕ => ‖(1 / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (-β * (w : ℝ))‖) :=
        hg.congr fun w => (Real.norm_of_nonneg (by positivity)).symm
      have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_n hg_n
      have hconv : ∀ w : ℕ,
          ∑ a ∈ Finset.range (w + 1),
            ((Nat.choose (a + m) m : ℝ) * (1 / (2 : ℝ) ^ (a + m + 1)) * (2 : ℝ) ^ (-β * (a : ℝ))) *
            ((1 / (2 : ℝ) ^ (w - a + 1)) * (2 : ℝ) ^ (-β * ((w - a : ℕ) : ℝ))) =
          (Nat.choose (w + (m + 1)) (m + 1) : ℝ) * (1 / (2 : ℝ) ^ (w + (m + 1) + 1)) *
            (2 : ℝ) ^ (-β * (w : ℝ)) := fun w => by
        have hterm : ∀ a ∈ Finset.range (w + 1),
            ((Nat.choose (a + m) m : ℝ) * (1 / (2 : ℝ) ^ (a + m + 1)) * (2 : ℝ) ^ (-β * (a : ℝ))) *
            ((1 / (2 : ℝ) ^ (w - a + 1)) * (2 : ℝ) ^ (-β * ((w - a : ℕ) : ℝ))) =
            (Nat.choose (a + m) m : ℝ) * ((1 / (2 : ℝ) ^ (w + (m + 1) + 1)) * (2 : ℝ) ^ (-β * (w : ℝ))) :=
          fun a ha => by
            have haw : a ≤ w := by have := Finset.mem_range.mp ha; omega
            have h2p : (1 / (2 : ℝ) ^ (a + m + 1)) * (1 / (2 : ℝ) ^ (w - a + 1)) =
                1 / (2 : ℝ) ^ (w + (m + 1) + 1) := by
              rw [one_div_mul_one_div, ← pow_add]; congr 2; omega
            have hbp : (2 : ℝ) ^ (-β * (a : ℝ)) * (2 : ℝ) ^ (-β * ((w - a : ℕ) : ℝ)) =
                (2 : ℝ) ^ (-β * (w : ℝ)) := by
              rw [← Real.rpow_add (by norm_num), Nat.cast_sub haw]; congr 1; ring
            calc _ = (Nat.choose (a + m) m : ℝ) *
                  (((1 / (2 : ℝ) ^ (a + m + 1)) * (1 / (2 : ℝ) ^ (w - a + 1))) *
                   ((2 : ℝ) ^ (-β * (a : ℝ)) * (2 : ℝ) ^ (-β * ((w - a : ℕ) : ℝ)))) := by ring
              _ = _ := by rw [h2p, hbp]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
        have hhock : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), Nat.choose (a + m) m = Nat.choose (n + m + 1) (m + 1) := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
              rw [Finset.sum_range_succ, ihn]
              have hch := Nat.choose_succ_succ (n + m + 1) m
              rw [show n + 1 + m + 1 = (n + m + 1).succ by omega,
                show n + 1 + m = n + m + 1 by omega]
              linarith
        have hhock_r : ∑ a ∈ Finset.range (w + 1), (Nat.choose (a + m) m : ℝ) =
            (Nat.choose (w + (m + 1)) (m + 1) : ℝ) := by
          exact_mod_cast (by have := hhock w; rwa [show w + (m + 1) = w + m + 1 by omega])
        rw [hhock_r]; ring
      have htsum_eq : (∑' w : ℕ, (Nat.choose (w + (m + 1)) (m + 1) : ℝ) *
          (1 / (2 : ℝ) ^ (w + (m + 1) + 1)) * (2 : ℝ) ^ (-β * (w : ℝ))) =
          (∑' w : ℕ, (Nat.choose (w + m) m : ℝ) * (1 / (2 : ℝ) ^ (w + m + 1)) *
            (2 : ℝ) ^ (-β * (w : ℝ))) *
          (∑' w : ℕ, (1 / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (-β * (w : ℝ))) := by
        rw [hprod]; exact tsum_congr fun w => (hconv w).symm
      rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 = (m + 1) + 1 by omega]
      simp_rw [show ∀ w : ℕ, w + (m + 1 + 1) - 1 = w + (m + 1) by intro w; omega]
      have hres : (∑' w : ℕ, (Nat.choose (w + (m + 1)) (m + 1) : ℝ) *
          (1 / (2 : ℝ) ^ (w + (m + 1) + 1)) * (2 : ℝ) ^ (-β * (w : ℝ))) =
          (1 / (2 - (2 : ℝ) ^ (-β))) ^ (m + 1) * (1 / (2 - (2 : ℝ) ^ (-β))) := by
        have ih' : (∑' w : ℕ, (Nat.choose (w + m) m : ℝ) * (1 / (2 : ℝ) ^ (w + m + 1)) *
            (2 : ℝ) ^ (-β * (w : ℝ))) = (1 / (2 - (2 : ℝ) ^ (-β))) ^ (m + 1) := by
          simpa only [Nat.add_sub_cancel, show ∀ w : ℕ, w + (m + 1) - 1 = w + m by intro w; omega,
            show ∀ w : ℕ, w + (m + 1) = w + m + 1 by intro w; omega] using ih
        rw [htsum_eq, ih', geom0_inf_mgf_exact hβ]
      rw [show (1 / (2 - (2 : ℝ) ^ (-β))) ^ (m + 1 + 1) =
        (1 / (2 - (2 : ℝ) ^ (-β))) ^ (m + 1) * (1 / (2 - (2 : ℝ) ^ (-β))) from pow_succ _ _]
      exact hres

/-- Exact `2`-adic cylinder cumulative downward overshoot bound (`p = 3`, all `K, R, r`, `β > 0`):
`E_cyl[cumMinDropFrom^β * 1_{descRec ≥ r ∧ S_K ≤ R}] ≤ (1 / (2 - 2^(-β)))^r`. -/
lemma cyl_negbin_overshoot_bound_gen {c : ℕ} {β : ℝ} (hc : c % 2 = 1) (hβ : 0 < β) :
    ∀ (K R x0 a r : ℕ) (lam : ℝ),
      x0 % 2 = 1 → a % 2 = 1 → 0 < lam → lam ≤ 1 →
      (∑ j ∈ Finset.range (2 ^ R),
        if r ≤ descRecFrom 3 c (x0 + 2 * a * j) lam K ∧
            syrValSumP 3 c (x0 + 2 * a * j) K ≤ R then
          (cumMinDropFrom 3 c (x0 + 2 * a * j) lam K) ^ β
        else 0) / (2 : ℝ) ^ R ≤ (1 / (2 - (2 : ℝ) ^ (-β))) ^ r := by
  set q : ℝ := 1 / (2 - (2 : ℝ) ^ (-β))
  have h2nb_lt1 : (2 : ℝ) ^ (-β) < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : -β < 0)
  have h2nb_pos : 0 < (2 : ℝ) ^ (-β) := by positivity
  have hq_pos : 0 < q := by dsimp [q]; exact div_pos one_pos (by linarith)
  have hq_lt1 : q < 1 := by dsimp [q]; rw [div_lt_one (by linarith)]; linarith
  have hgeom_q : ∀ N : ℕ, ∑ w ∈ Finset.range N, (1 / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (-β * (w : ℝ)) ≤ q :=
    fun N => by
      have hterm : ∀ w : ℕ, (1 / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (-β * (w : ℝ)) =
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(β + 1))) ^ w := fun w => by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(β + 1))) w, ← Real.rpow_mul (by norm_num),
          show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num),
          one_div, ← Real.rpow_natCast (2 : ℝ) (w + 1), ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      have hrat_lt1 : (2 : ℝ) ^ (-(β + 1)) < 1 := by
        simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (by linarith : -(β + 1) < 0)
      rw [Finset.sum_congr rfl fun w _ => hterm w, ← Finset.mul_sum]
      have hgs := sum_choose_mul_pow_le (ρ := (2 : ℝ) ^ (-(β + 1))) (by positivity) hrat_lt1 0 N
      simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one] at hgs
      have hinv : (2 : ℝ) ^ (-(β + 1)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-β) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hval : (1 / 2 : ℝ) * (1 / (1 - (2 : ℝ) ^ (-(β + 1)))) = q := by
        rw [hinv]; dsimp [q]; field_simp [show 2 - (2 : ℝ) ^ (-β) ≠ 0 by linarith]
      calc (1 / 2 : ℝ) * ∑ w ∈ Finset.range N, ((2 : ℝ) ^ (-(β + 1))) ^ w
          ≤ (1 / 2 : ℝ) * (1 / (1 - (2 : ℝ) ^ (-(β + 1)))) :=
            mul_le_mul_of_nonneg_left hgs (by norm_num)
        _ = q := hval
  have hgeom_q_pos : 0 < q := hq_pos
  intro K; induction K with
  | zero =>
      intro R x0 a r lam _ _ hlam0 hlam1
      cases r with
      | zero =>
          simp only [pow_zero]
          refine (div_le_one (by positivity)).mpr ?_
          calc _ ≤ ∑ _j ∈ Finset.range (2 ^ R), (1 : ℝ) :=
                Finset.sum_le_sum fun j _ => by simp only [cumMinDropFrom, Real.one_rpow]; split_ifs <;> norm_num
            _ = (2 : ℝ) ^ R := by simp
      | succ r' =>
          simp only [descRecFrom, show ¬ (r' + 1 ≤ 0) by omega, false_and, ↓reduceIte,
            Finset.sum_const_zero, zero_div]
          positivity
  | succ K ih =>
      intro R x0 a r lam hx0 ha hlam0 hlam1
      cases r with
      | zero =>
          simp only [pow_zero]
          refine (div_le_one (by positivity)).mpr ?_
          calc _ ≤ ∑ _j ∈ Finset.range (2 ^ R), (1 : ℝ) :=
                Finset.sum_le_sum fun j _ => by
                  split_ifs
                  · exact Real.rpow_le_one
                      (cumMinDropFrom_bounds (p := 3) (by decide) (K + 1) _ lam hlam0 hlam1).1.le
                      (cumMinDropFrom_bounds (p := 3) (by decide) (K + 1) _ lam hlam0 hlam1).2.1 hβ.le
                  · norm_num
            _ = (2 : ℝ) ^ R := by simp
      | succ r' =>
          set μ : ℝ := 1 / lam
          have hμ_ge1 : 1 ≤ μ := (one_le_div hlam0).mpr hlam1
          set ks := kLo 3 μ 1
          have hk := kLo_one_spec (p := 3) (by decide) hμ_ge1
          set r0 : ℝ := μ * 3 / (2 : ℝ) ^ ks
          obtain ⟨hfib, _⟩ := two_adic_step_partition (p := 3) (c := c) (x0 := x0) (a := a)
            (R := R) (by decide) hc hx0 ha
          let f : ℕ → ℝ := fun j =>
            if r' + 1 ≤ descRecFrom 3 c (x0 + 2 * a * j) lam (K + 1) ∧
                syrValSumP 3 c (x0 + 2 * a * j) (K + 1) ≤ R then
              (cumMinDropFrom 3 c (x0 + 2 * a * j) lam (K + 1)) ^ β
            else 0
          have hov_zero : ∑ j ∈ (Finset.range (2 ^ R)).filter
              (fun j => R + 1 ≤ padicValNat 2 (3 * (x0 + 2 * a * j) + c)), f j = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have hv := (Finset.mem_filter.mp hj).2
              have hnot : ¬ syrValSumP 3 c (x0 + 2 * a * j) (K + 1) ≤ R := by
                simp only [syrValSumP]; omega
              simp [f, hnot]
          have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
              ∑ j ∈ (Finset.range (2 ^ R)).filter
                (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v), f j ≤
                (2 : ℝ) ^ R * (if 1 < lam * (2 : ℝ) ^ v / 3 then
                  (1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) * q ^ r'
                else
                  (1 / (2 : ℝ) ^ v) * q ^ (r' + 1)) := fun v hv => by
            obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
            obtain ⟨yv, hyv_odd, g, hg_map, hg_surj⟩ := hfib v hv
            have hsub : (Finset.range (2 ^ R)).filter
                (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v) =
                (Finset.range (2 ^ (R - v))).image g := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
              exact ⟨fun ⟨hj, hvj⟩ => let ⟨q, hq, hgq⟩ := hg_surj j hj hvj; ⟨q, hq, hgq⟩,
                by rintro ⟨q, hq, rfl⟩; exact ⟨(hg_map q hq).1, (hg_map q hq).2.1⟩⟩
            have hinj : Set.InjOn g (Finset.range (2 ^ (R - v)) : Set ℕ) :=
              Finset.injOn_of_card_image_eq (by
                rw [← hsub, show ((Finset.range (2 ^ R)).filter
                  (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card = 2 ^ (R - v) by
                    simpa [matchesValWord] using cylinder_word_card (p := 3) (c := c) (by decide) hc
                      [v] R x0 a (by simp [hv1]) (by simp [hvR]) hx0 ha]; simp)
            rw [hsub, Finset.sum_image hinj]
            have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) := by
              rw [← pow_add, Nat.add_sub_of_le hvR]
            set lam' : ℝ := lam * (2 : ℝ) ^ v / 3
            have hlam'_pos : 0 < lam' := by dsimp [lam']; positivity
            by_cases hrec : 1 < lam'
            · simp only [hrec, ↓reduceIte]
              have hvk : ks ≤ v := by
                by_contra hlt; push Not at hlt
                have hgt := hk.2.2.2 v hv1 hlt
                have hprod : lam' * (μ * 3 / (2 : ℝ) ^ v) = 1 := by
                  dsimp [lam', μ]; field_simp [hlam0.ne', (by positivity : (2 : ℝ) ^ v ≠ 0)]
                have hpos : 0 < μ * 3 / (2 : ℝ) ^ v := by positivity
                nlinarith
              have hdrop_le : 1 / lam' ≤ (2 : ℝ) ^ (-((v - ks : ℕ) : ℝ)) := by
                have hinv : 1 / lam' = r0 * (2 : ℝ) ^ (-((v - ks : ℕ) : ℝ)) := by
                  dsimp [lam', r0, μ]
                  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
                  have h2v : (2 : ℝ) ^ v = (2 : ℝ) ^ ks * (2 : ℝ) ^ (v - ks) := by
                    rw [← pow_add, Nat.add_sub_of_le hvk]
                  rw [h2v]; field_simp [hlam0.ne', (by positivity : (2 : ℝ) ^ ks ≠ 0),
                    (by positivity : (2 : ℝ) ^ (v - ks) ≠ 0)]
                rw [hinv]; have : r0 ≤ 1 := by simpa [r0] using hk.2.1
                nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-((v - ks : ℕ) : ℝ)) by positivity]
              have hpow_drop : (1 / lam') ^ β ≤ (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) := by
                have hr := Real.rpow_le_rpow (by positivity) hdrop_le hβ.le
                rw [← Real.rpow_mul (by norm_num)] at hr
                rwa [show -((v - ks : ℕ) : ℝ) * β = -β * ((v - ks : ℕ) : ℝ) by ring] at hr
              have hval : ∀ j ∈ Finset.range (2 ^ (R - v)),
                  f (g j) ≤ (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) *
                    (if r' ≤ descRecFrom 3 c (yv + 2 * (3 * a) * j) 1 K ∧
                        syrValSumP 3 c (yv + 2 * (3 * a) * j) K ≤ R - v then
                      (cumMinDropFrom 3 c (yv + 2 * (3 * a) * j) 1 K) ^ β else 0) := fun j hj => by
                have hm := hg_map j (Finset.mem_range.mp hj)
                have hiff : v + syrValSumP 3 c (yv + 2 * (3 * a) * j) K ≤ R ↔
                    syrValSumP 3 c (yv + 2 * (3 * a) * j) K ≤ R - v := by omega
                have hrec' : 1 < lam * (2 : ℝ) ^ v / ((3 : ℕ) : ℝ) := by simpa [lam'] using hrec
                dsimp [f]; simp only [descRecFrom, syrValSumP, cumMinDropFrom, hm.2.1, hm.2.2,
                  hrec', hiff, ↓reduceIte]
                have hcnt : (r' + 1 ≤ 1 + descRecFrom 3 c (yv + 2 * (3 * a) * j) 1 K) ↔
                    (r' ≤ descRecFrom 3 c (yv + 2 * (3 * a) * j) 1 K) := by omega
                simp only [hcnt]
                split_ifs
                · have hcm_nn := (cumMinDropFrom_bounds (p := 3) (c := c) (by decide) K
                    (yv + 2 * (3 * a) * j) 1 one_pos le_rfl).1.le
                  rw [Real.mul_rpow (by positivity) hcm_nn]
                  exact mul_le_mul_of_nonneg_right hpow_drop (Real.rpow_nonneg hcm_nn β)
                · simp
              have hih_q := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
                (ih (R - v) yv (3 * a) r' 1 hyv_odd (by rw [Nat.mul_mod, ha]) one_pos le_rfl)
              calc ∑ j ∈ Finset.range (2 ^ (R - v)), f (g j)
                  ≤ (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) *
                      ∑ j ∈ Finset.range (2 ^ (R - v)), _ := by
                        rw [Finset.mul_sum]; exact Finset.sum_le_sum hval
                _ ≤ (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) * (q ^ r' * (2 : ℝ) ^ (R - v)) :=
                      mul_le_mul_of_nonneg_left hih_q (by positivity)
                _ = (2 : ℝ) ^ R * ((1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) * q ^ r') := by
                      rw [h2R]; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
            · push Not at hrec; simp only [not_lt.mpr hrec, ↓reduceIte]
              have hval : ∀ j ∈ Finset.range (2 ^ (R - v)),
                  f (g j) = if r' + 1 ≤ descRecFrom 3 c (yv + 2 * (3 * a) * j) lam' K ∧
                      syrValSumP 3 c (yv + 2 * (3 * a) * j) K ≤ R - v then
                    (cumMinDropFrom 3 c (yv + 2 * (3 * a) * j) lam' K) ^ β else 0 := fun j hj => by
                have hm := hg_map j (Finset.mem_range.mp hj)
                have hiff : v + syrValSumP 3 c (yv + 2 * (3 * a) * j) K ≤ R ↔
                    syrValSumP 3 c (yv + 2 * (3 * a) * j) K ≤ R - v := by omega
                have hnot' : ¬ (1 < lam * (2 : ℝ) ^ v / ((3 : ℕ) : ℝ)) := by simpa [lam'] using not_lt.mpr hrec
                dsimp [f]; simp only [descRecFrom, syrValSumP, cumMinDropFrom, hm.2.1, hm.2.2,
                  hnot', hiff, ↓reduceIte]
                have hlam'_cast : lam * (2 : ℝ) ^ v / ((3 : ℕ) : ℝ) = lam' := by simp [lam']
                rw [hlam'_cast]
              rw [Finset.sum_congr rfl hval]
              have hih_q := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
                (ih (R - v) yv (3 * a) (r' + 1) lam' hyv_odd (by rw [Nat.mul_mod, ha]) hlam'_pos hrec)
              calc _ ≤ q ^ (r' + 1) * (2 : ℝ) ^ (R - v) := hih_q
                _ = (2 : ℝ) ^ R * ((1 / (2 : ℝ) ^ v) * q ^ (r' + 1)) := by
                      rw [h2R]; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
          have hstep_le : ∑ v ∈ Finset.Icc 1 R,
              (if 1 < lam * (2 : ℝ) ^ v / 3 then
                (1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) * q ^ r'
              else (1 / (2 : ℝ) ^ v) * q ^ (r' + 1)) ≤ q ^ (r' + 1) := by
            set N := max R ks
            have hsub_u : Finset.Icc 1 R ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (le_max_left R ks)
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ => by split_ifs <;> positivity) ?_
            have hsp : Finset.Icc 1 N = Finset.Icc 1 (ks - 1) ∪ Finset.Icc ks N := by
              ext v; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
              simp only [Finset.mem_Icc] at h1 h2; omega)]
            have hleft : ∑ v ∈ Finset.Icc 1 (ks - 1),
                (if 1 < lam * (2 : ℝ) ^ v / 3 then
                  (1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) * q ^ r'
                else (1 / (2 : ℝ) ^ v) * q ^ (r' + 1)) =
                (1 - 1 / (2 : ℝ) ^ (ks - 1)) * q ^ (r' + 1) := by
              have heq : ∑ v ∈ Finset.Icc 1 (ks - 1),
                  (if 1 < lam * (2 : ℝ) ^ v / 3 then
                    (1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) * q ^ r'
                  else (1 / (2 : ℝ) ^ v) * q ^ (r' + 1)) =
                  (∑ v ∈ Finset.Icc 1 (ks - 1), (1 : ℝ) / (2 : ℝ) ^ v) * q ^ (r' + 1) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v hv => ?_
                have hgt := hk.2.2.2 v (Finset.mem_Icc.mp hv).1 (by have := (Finset.mem_Icc.mp hv).2; omega)
                have hnot : ¬ (1 < lam * (2 : ℝ) ^ v / 3) := by
                  intro hlt
                  have hprod : (lam * (2 : ℝ) ^ v / 3) * (μ * 3 / (2 : ℝ) ^ v) = 1 := by
                    dsimp [μ]; field_simp [hlam0.ne', (by positivity : (2 : ℝ) ^ v ≠ 0)]
                  have hpos : 0 < μ * 3 / (2 : ℝ) ^ v := by positivity
                  nlinarith
                simp only [hnot, ↓reduceIte]
              rw [heq]
              have hg := geom_half_tail_sum (a := 0) (R := ks - 1) (Nat.zero_le _)
              simp only [pow_zero, div_one, zero_add] at hg; rw [hg]
            rw [hleft]
            by_cases hr0_lt1 : r0 < 1
            · have hright : ∑ v ∈ Finset.Icc ks N,
                  (if 1 < lam * (2 : ℝ) ^ v / 3 then
                    (1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) * q ^ r'
                  else (1 / (2 : ℝ) ^ v) * q ^ (r' + 1)) ≤
                  (1 / (2 : ℝ) ^ (ks - 1)) * q ^ (r' + 1) := by
                have hbij : ∑ v ∈ Finset.Icc ks N,
                    (if 1 < lam * (2 : ℝ) ^ v / 3 then
                      (1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) * q ^ r'
                    else (1 / (2 : ℝ) ^ v) * q ^ (r' + 1)) =
                    (1 / (2 : ℝ) ^ (ks - 1)) * q ^ r' *
                      ∑ w ∈ Finset.range (N - ks + 1),
                        (1 / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (-β * (w : ℝ)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_bij (fun v _ => v - ks)
                    (fun v hv => by simp only [Finset.mem_Icc, Finset.mem_range] at hv ⊢; omega)
                    (fun v1 hv1 v2 hv2 he => by simp only [Finset.mem_Icc] at hv1 hv2; omega)
                    (fun w hw => ⟨w + ks, by simp only [Finset.mem_Icc, Finset.mem_range] at hw ⊢; omega, by omega⟩)
                    (fun v hv => by
                      have hvk := (Finset.mem_Icc.mp hv).1
                      have hμ'_lt1 : μ * 3 / (2 : ℝ) ^ v < 1 := lt_of_le_of_lt
                        (div_le_div_of_nonneg_left (by positivity) (by positivity)
                          (pow_le_pow_right₀ (by norm_num) hvk)) hr0_lt1
                      have hgt : 1 < lam * (2 : ℝ) ^ v / 3 := by
                        have hprod : (lam * (2 : ℝ) ^ v / 3) * (μ * 3 / (2 : ℝ) ^ v) = 1 := by
                          dsimp [μ]; field_simp [hlam0.ne', (by positivity : (2 : ℝ) ^ v ≠ 0)]
                        have hpos : 0 < μ * 3 / (2 : ℝ) ^ v := by positivity
                        nlinarith
                      simp only [hgt, ↓reduceIte]
                      have h2v : (2 : ℝ) ^ v = (2 : ℝ) ^ (ks - 1) * (2 : ℝ) ^ (v - ks + 1) := by
                        rw [← pow_add]; congr 1; omega
                      rw [h2v]; ring)
                rw [hbij, pow_succ]
                calc (1 / (2 : ℝ) ^ (ks - 1)) * q ^ r' *
                      ∑ w ∈ Finset.range (N - ks + 1), (1 / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (-β * (w : ℝ))
                    ≤ (1 / (2 : ℝ) ^ (ks - 1)) * q ^ r' * q :=
                      mul_le_mul_of_nonneg_left (hgeom_q _) (by positivity)
                  _ = (1 / (2 : ℝ) ^ (ks - 1)) * (q ^ r' * q) := by ring
              linarith
            · have hr0_eq1 : r0 = 1 := le_antisymm hk.2.1 (not_lt.mp hr0_lt1)
              have hsp2 : Finset.Icc ks N = insert ks (Finset.Icc (ks + 1) N) := by
                ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsp2, Finset.sum_insert (by simp)]
              have hlam_ks : lam * (2 : ℝ) ^ ks / 3 = 1 := by
                have hprod : (lam * (2 : ℝ) ^ ks / 3) * r0 = 1 := by
                  dsimp [r0, μ]; field_simp [hlam0.ne', (by positivity : (2 : ℝ) ^ ks ≠ 0)]
                rwa [hr0_eq1, mul_one] at hprod
              have hhead : (if 1 < lam * (2 : ℝ) ^ ks / 3 then
                  (1 / (2 : ℝ) ^ ks) * (2 : ℝ) ^ (-β * ((ks - ks : ℕ) : ℝ)) * q ^ r'
                else (1 / (2 : ℝ) ^ ks) * q ^ (r' + 1)) = (1 / (2 : ℝ) ^ ks) * q ^ (r' + 1) := by
                simp [hlam_ks]
              have htail : ∑ v ∈ Finset.Icc (ks + 1) N,
                  (if 1 < lam * (2 : ℝ) ^ v / 3 then
                    (1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) * q ^ r'
                  else (1 / (2 : ℝ) ^ v) * q ^ (r' + 1)) ≤ (1 / (2 : ℝ) ^ ks) * q ^ (r' + 1) := by
                have hbij : ∑ v ∈ Finset.Icc (ks + 1) N,
                    (if 1 < lam * (2 : ℝ) ^ v / 3 then
                      (1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) * q ^ r'
                    else (1 / (2 : ℝ) ^ v) * q ^ (r' + 1)) =
                    (1 / (2 : ℝ) ^ ks) * (2 : ℝ) ^ (-β) * q ^ r' *
                      ∑ u ∈ Finset.range (N - ks),
                        (1 / (2 : ℝ) ^ (u + 1)) * (2 : ℝ) ^ (-β * (u : ℝ)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_bij (fun v _ => v - (ks + 1))
                    (fun v hv => by simp only [Finset.mem_Icc, Finset.mem_range] at hv ⊢; omega)
                    (fun v1 hv1 v2 hv2 he => by simp only [Finset.mem_Icc] at hv1 hv2; omega)
                    (fun u hu => ⟨u + ks + 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hu ⊢; omega, by omega⟩)
                    (fun v hv => by
                      have hvk : ks < v := by have := (Finset.mem_Icc.mp hv).1; omega
                      have hgt : 1 < lam * (2 : ℝ) ^ v / 3 := by
                        rw [← hlam_ks]; exact div_lt_div_of_pos_right
                          (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hvk) hlam0) (by norm_num)
                      simp only [hgt, ↓reduceIte]
                      have h2v : (2 : ℝ) ^ v = (2 : ℝ) ^ ks * (2 : ℝ) ^ (v - (ks + 1) + 1) := by
                        rw [← pow_add]; congr 1; omega
                      have hbp : (2 : ℝ) ^ (-β * ((v - ks : ℕ) : ℝ)) =
                          (2 : ℝ) ^ (-β) * (2 : ℝ) ^ (-β * ((v - (ks + 1) : ℕ) : ℝ)) := by
                        rw [← Real.rpow_add (by norm_num)]
                        congr 1; rw [show v - ks = (v - (ks + 1)) + 1 by omega]; push_cast; ring
                      rw [h2v, hbp]; ring)
                rw [hbij, pow_succ]
                calc _ ≤ (1 / (2 : ℝ) ^ ks) * (2 : ℝ) ^ (-β) * q ^ r' * q :=
                      mul_le_mul_of_nonneg_left (hgeom_q _) (by positivity)
                  _ ≤ (1 / (2 : ℝ) ^ ks) * 1 * q ^ r' * q := by
                      nlinarith [show (0 : ℝ) ≤ (1 / (2 : ℝ) ^ ks) * q ^ r' * q by positivity]
                  _ = (1 / (2 : ℝ) ^ ks) * (q ^ r' * q) := by ring
              have h2ks : (1 : ℝ) / (2 : ℝ) ^ (ks - 1) = 2 * (1 / (2 : ℝ) ^ ks) := by
                have h2 : (2 : ℝ) ^ ks = 2 * (2 : ℝ) ^ (ks - 1) := by
                  conv_lhs => rw [show ks = (ks - 1) + 1 by omega, pow_succ']
                rw [h2]; field_simp [(by positivity : (2 : ℝ) ^ (ks - 1) ≠ 0)]
              rw [hhead]; rw [h2ks] at *; linarith
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R),
            cylinder_step_sum_split (p := 3) (by decide) hc hx0 f, hov_zero, add_zero]
          have hs1_bd := Finset.sum_le_sum hfib_bd
          rw [← Finset.mul_sum] at hs1_bd
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]

/-- Exact `NegBin(r, 1/2)` cumulative downward overshoot MGF theorem (both infinite `tsum`
and `2`-adic cylinder bound). -/
theorem negbin_overshoot_mgf_exact_and_cyl_bound {c K R x0 a r : ℕ} {β : ℝ}
    (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1) (hβ : 0 < β) :
    cylMinRatioPowCond 3 c K R x0 a r β ≤ (1 / (2 - (2 : ℝ) ^ (-β))) ^ r ∧
    (1 ≤ r →
      (∑' w : ℕ, (Nat.choose (w + r - 1) (r - 1) : ℝ) *
        (1 / (2 : ℝ) ^ (w + r)) * (2 : ℝ) ^ (-β * (w : ℝ))) =
      (1 / (2 - (2 : ℝ) ^ (-β))) ^ r) :=
  ⟨by unfold cylMinRatioPowCond numDescRec
      simpa only [one_div_one, one_mul] using
        cyl_negbin_overshoot_bound_gen hc hβ K R x0 a r 1 hx0 ha one_pos le_rfl,
    fun hr => negbin_overshoot_tsum_exact (by linarith) r hr⟩

end PostTaoBridge.OddCWienerHopfMultiLadderOvershoot

/- APAF Bioinformatics | OddCWienerHopfMultiLadderOvershoot.lean | Approved | 2026-12-28 -/
