/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovSubBudgetMprefLqBase
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sharp `theta_q` Phase Boundary, Exact Exponential Growth Limit, and Linear-`d` `L^1 -> L^q` Reduction (`SB #732`)

Unconditional, non-closing Side-A structural and sharpness formalisation on `p = 3`,
all `3 ∤ c`, `α = 1`, and `1 < q < 2` (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#689` hub imports).
-/

namespace CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore

noncomputable section

open scoped BigOperators Classical
open Filter Topology Real CollatzLean CollatzAnalytic CollatzSynthesis
open CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningShifted
open CollatzAnalytic.KrasikovT0PrefixFlatteningUnshifted
open CollatzAnalytic.KrasikovSubBudgetMprefLqBase

/-! ## 1. Critical Aspect Ratio `thetaQ`, Exact Budget Equivalence, and Brackets -/

/-- Critical linear aspect ratio `θ_q = log(2^q - 1) / ((q - 1) * log 3) - 1`. -/
def thetaQ (q : ℝ) : ℝ := Real.log ((2 : ℝ) ^ q - 1) / ((q - 1) * Real.log 3) - 1

/-- Limiting critical aspect ratio `θ_{1+} = 2 * log 2 / log 3 - 1`. -/
def thetaOnePlus : ℝ := 2 * Real.log 2 / Real.log 3 - 1

lemma two_rpow_sub_one_pos {q : ℝ} (hq1 : 1 < q) : 0 < (2 : ℝ) ^ q - 1 := by
  linarith [show (2 : ℝ) < (2 : ℝ) ^ q by simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hq1]

/-- Exact equivalence between the `SB #724(i)` sub-budget inequality and `d ≤ thetaQ q * b`. -/
theorem budget_le_iff_le_thetaQ {q : ℝ} (hq1 : 1 < q) {b d : ℕ} (hb : 1 ≤ b) :
    (3 : ℝ) ^ ((q - 1) * ((b + d : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ q - 1) ^ b ↔ (d : ℝ) ≤ thetaQ q * (b : ℝ) := by
  have h2p := two_rpow_sub_one_pos hq1
  have hden : 0 < (q - 1) * Real.log 3 := mul_pos (by linarith) (Real.log_pos (by norm_num))
  have _hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (pow_pos h2p b), Real.log_rpow (by norm_num), Real.log_pow]
  unfold thetaQ; constructor
  · intro h; have h2 : (b : ℝ) + (d : ℝ) ≤ (b : ℝ) * (Real.log ((2 : ℝ) ^ q - 1) / ((q - 1) * Real.log 3)) := by
      rw [← mul_div_assoc, le_div_iff₀ hden]; push_cast at h; linarith
    linarith
  · intro h; have h1 : (b : ℝ) + (d : ℝ) ≤ (b : ℝ) * (Real.log ((2 : ℝ) ^ q - 1) / ((q - 1) * Real.log 3)) := by linarith
    rw [← mul_div_assoc, le_div_iff₀ hden] at h1; push_cast; linarith

/-- Strict reverse equivalence between the supercritical budget gap and `thetaQ q * b < d`. -/
theorem budget_lt_iff_thetaQ_lt {q : ℝ} (hq1 : 1 < q) {b d : ℕ} (hb : 1 ≤ b) :
    ((2 : ℝ) ^ q - 1) ^ b < (3 : ℝ) ^ ((q - 1) * ((b + d : ℕ) : ℝ)) ↔ thetaQ q * (b : ℝ) < (d : ℝ) := by
  rw [← not_le, ← not_le, budget_le_iff_le_thetaQ hq1 hb]

/-- Strict positivity `0 < thetaQ q` for all `1 < q < 2`. -/
theorem thetaQ_pos {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) : 0 < thetaQ q := by
  have hden : 0 < (q - 1) * Real.log 3 := mul_pos (by linarith) (Real.log_pos (by norm_num))
  have hlog : (q - 1) * Real.log 3 < Real.log ((2 : ℝ) ^ q - 1) := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
    exact Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) (sb_two_rpow_sub_one_gt_three_rpow hq1 hq2)
  unfold thetaQ; linarith [(one_lt_div hden).mpr hlog]

/-- Exact endpoint value `thetaQ 2 = 0`. -/
theorem thetaQ_two : thetaQ 2 = 0 := by
  unfold thetaQ
  rw [show (2 : ℝ) ^ (2 : ℝ) - 1 = 3 by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
    show ((2 : ℝ) - 1) * Real.log 3 = Real.log 3 by ring, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']; norm_num

/-- Sharp universal upper bound `thetaQ q < thetaOnePlus` via `(2^(q - 1) - 1)^2 > 0`. -/
theorem thetaQ_lt_thetaOnePlus {q : ℝ} (hq1 : 1 < q) : thetaQ q < thetaOnePlus := by
  have h2p := two_rpow_sub_one_pos hq1
  have hqm1 : 0 < q - 1 := by linarith
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set u : ℝ := (2 : ℝ) ^ (q - 1)
  have hu_gt1 : 1 < u := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hqm1
  have h2q : (2 : ℝ) ^ q = 2 * u := by
    calc (2 : ℝ) ^ q = (2 : ℝ) ^ (1 + (q - 1)) := by congr 1; ring
      _ = 2 * u := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hineq : (2 : ℝ) ^ q - 1 < (2 : ℝ) ^ (2 * (q - 1)) := by
    have hr : (2 : ℝ) ^ (2 * (q - 1)) = u ^ 2 := by
      rw [← Real.rpow_natCast u 2]; dsimp [u]; rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [h2q, hr]; nlinarith [pow_pos (by linarith : 0 < u - 1) 2]
  have hlog : Real.log ((2 : ℝ) ^ q - 1) < (q - 1) * (2 * Real.log 2) := by
    have h1 := Real.log_lt_log h2p hineq; rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1; linarith
  unfold thetaQ thetaOnePlus
  linarith [show Real.log ((2 : ℝ) ^ q - 1) / ((q - 1) * Real.log 3) < 2 * Real.log 2 / Real.log 3 by
    rw [div_lt_div_iff₀ (mul_pos hqm1 hl3) hl3]; nlinarith [hlog, hl3]]

private lemma sb732_artanh_sandwich {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    2 * (t + t ^ 3 / 3) ≤ Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 4) := by
  have hlog_d : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3), HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) (2 / (1 - x ^ 2)) x := fun x hx => by
    have h1 : 0 < 1 + x := by linarith [hx.1]
    have h2 : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := (hasDerivAt_id x).const_add 1
    have hd2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add (1 : ℝ)
    refine ((hd1.div hd2 h2.ne').log (div_pos h1 h2).ne').congr_deriv ?_
    simp only [Pi.div_apply]; field_simp [h1.ne', h2.ne', (by nlinarith [hx.1, hx.2] : 1 - x ^ 2 ≠ 0)]; ring
  have hpoly1 : ∀ x : ℝ, HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3)) (2 * (1 + x ^ 2)) x := fun x =>
    ((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3)).const_mul 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp)).congr_deriv (by norm_num)
  have hpoly2 : ∀ x : ℝ, HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 4)) (2 * (1 + x ^ 2 + 5 / 4 * x ^ 4)) x := fun x =>
    (((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3)).add ((hasDerivAt_pow 5 x).div_const 4)).const_mul 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp)).congr_deriv (by norm_num; ring)
  constructor
  · have h := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 3))
      (fun x hx => ((hlog_d x hx).sub (hpoly1 x)).continuousAt.continuousWithinAt)
      (fun x hx => ((hlog_d x (interior_subset hx)).sub (hpoly1 x)).hasDerivWithinAt)
      (fun x hx => by
        have hm := interior_subset hx; have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hm.1, hm.2]
        rw [show 2 / (1 - x ^ 2) - 2 * (1 + x ^ 2) = 2 * x ^ 4 / (1 - x ^ 2) by field_simp [h1mx.ne']; ring]; positivity))
      ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0; norm_num at h; linarith
  · have h := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 3))
      (fun x hx => ((hpoly2 x).sub (hlog_d x hx)).continuousAt.continuousWithinAt)
      (fun x hx => ((hpoly2 x).sub (hlog_d x (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => by
        have hm := interior_subset hx; have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hm.1, hm.2]
        rw [show 2 * (1 + x ^ 2 + 5 / 4 * x ^ 4) - 2 / (1 - x ^ 2) = x ^ 4 * (1 - 5 * x ^ 2) / (2 * (1 - x ^ 2)) by field_simp [h1mx.ne']; ring]
        exact div_nonneg (mul_nonneg (by positivity) (by nlinarith [hm.1, hm.2])) (by positivity)))
      ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0; norm_num at h; linarith

private lemma sb732_log_three_bracket : (1098612 / 1000000 : ℝ) < Real.log 3 ∧ Real.log 3 < 1098613 / 1000000 := by
  have hs := sb732_artanh_sandwich (t := (1 / 17 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 by norm_num] at hs
  have hlog3 : Real.log 3 = (3 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (9 / 8) := by
    have h1 : Real.log (9 / 8 : ℝ) = 2 * Real.log 3 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_pow]; push_cast; ring
    linarith
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  constructor <;> [linarith [hs.1, hl2_lo, hlog3]; linarith [hs.2, hl2_hi, hlog3]]

/-- Certified rational bracket `thetaOnePlus ∈ (2618/10000, 2619/10000)`. -/
theorem thetaOnePlus_bracket : (2618 / 10000 : ℝ) < thetaOnePlus ∧ thetaOnePlus < 2619 / 10000 := by
  have ⟨hl3_lo, hl3_hi⟩ := sb732_log_three_bracket
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl3_pos : 0 < Real.log 3 := by linarith
  unfold thetaOnePlus; constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hl3_pos]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hl3_pos]; linarith

private lemma sb732_log_from_div_two {r t : ℝ} (hr : 0 < r) (ht : t = (2 - r) / (2 + r)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    Real.log 2 - 2 * (t + t ^ 3 / 3 + t ^ 5 / 4) ≤ Real.log r ∧ Real.log r ≤ Real.log 2 - 2 * (t + t ^ 3 / 3) := by
  have hs := sb732_artanh_sandwich ht0 ht1
  rw [show (1 + t) / (1 - t) = 2 / r by rw [ht]; field_simp [hr.ne', (by linarith : 2 + r ≠ 0)]; ring,
    Real.log_div (by norm_num) hr.ne'] at hs
  constructor <;> linarith [hs.1, hs.2]

private lemma sb732_thetaQ_bracket {q r₁ r₂ t₁ t₂ lo hi : ℝ} (hq1 : 1 < q) (hlo0 : 0 < 1 + lo) (hhi0 : 0 < 1 + hi)
    (hr₁ : 0 < r₁) (hv₁ : r₁ ≤ (2 : ℝ) ^ q - 1) (hv₂ : (2 : ℝ) ^ q - 1 ≤ r₂)
    (ht₁_eq : t₁ = (2 - r₁) / (2 + r₁)) (ht₂_eq : t₂ = (2 - r₂) / (2 + r₂))
    (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1 / 3) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1 / 3)
    (hlo : (q - 1) * (1 + lo) * (1098613 / 1000000) < 0.6931471803 - 2 * (t₁ + t₁ ^ 3 / 3 + t₁ ^ 5 / 4))
    (hhi : 0.6931471808 - 2 * (t₂ + t₂ ^ 3 / 3) < (q - 1) * (1 + hi) * (1098612 / 1000000)) :
    lo < thetaQ q ∧ thetaQ q < hi := by
  have ⟨hl3_lo, hl3_hi⟩ := sb732_log_three_bracket
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hs₁ := (sb732_log_from_div_two hr₁ ht₁_eq ht₁0 ht₁1).1
  have hs₂ := (sb732_log_from_div_two (by linarith [two_rpow_sub_one_pos hq1] : 0 < r₂) ht₂_eq ht₂0 ht₂1).2
  have hden : 0 < (q - 1) * Real.log 3 := mul_pos (by linarith) (by linarith)
  have h1 : (lo + 1) * ((q - 1) * Real.log 3) < (q - 1) * (1 + lo) * (1098613 / 1000000) := by
    have := mul_lt_mul_of_pos_left hl3_hi (mul_pos (by linarith : 0 < q - 1) hlo0); linarith
  have h2 : (q - 1) * (1 + hi) * (1098612 / 1000000) < (hi + 1) * ((q - 1) * Real.log 3) := by
    have := mul_lt_mul_of_pos_left hl3_lo (mul_pos (by linarith : 0 < q - 1) hhi0); linarith
  unfold thetaQ; exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ hden]; linarith [Real.log_le_log hr₁ hv₁],
    by rw [sub_lt_iff_lt_add, div_lt_iff₀ hden]; linarith [Real.log_le_log (two_rpow_sub_one_pos hq1) hv₂]⟩

/-- Certified rational bracket `thetaQ (3 / 2) ∈ (98/1000, 99/1000)`. -/
theorem thetaQ_three_halves_bracket : (98 / 1000 : ℝ) < thetaQ (3 / 2) ∧ thetaQ (3 / 2) < 99 / 1000 := by
  have h2_sq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2_pos : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  exact sb732_thetaQ_bracket (r₁ := 18284 / 10000) (r₂ := 18285 / 10000) (t₁ := 1716 / 38284) (t₂ := 1715 / 38285)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified rational bracket `thetaQ (5 / 4) ∈ (168/1000, 170/1000)`. -/
theorem thetaQ_five_quarters_bracket : (168 / 1000 : ℝ) < thetaQ (5 / 4) ∧ thetaQ (5 / 4) < 170 / 1000 := by
  have h2_q4 : ((2 : ℝ) ^ (5 / 4 : ℝ)) ^ 4 = 32 := by rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2_pos : 0 < (2 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  exact sb732_thetaQ_bracket (r₁ := 13784 / 10000) (r₂ := 13785 / 10000) (t₁ := 6216 / 33784) (t₂ := 6215 / 33785)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [(pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 23784 / 10000) h2_pos.le (by decide : 4 ≠ 0)).mp (by rw [h2_q4]; norm_num)])
    (by linarith [(pow_le_pow_iff_left₀ h2_pos.le (by norm_num : (0 : ℝ) ≤ 23785 / 10000) (by decide : 4 ≠ 0)).mp (by rw [h2_q4]; norm_num)])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## 2. Exact Unit-Haar `lpMean` Identity, Negative Control, and Sharp Lower Bound -/

/-- Exact unit-Haar `lpMean` identity in terms of the `b`-step Syracuse offset distribution. -/
theorem lpMean_p3PrefDensityOnUnit_eq {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq_pos : 0 < q) (b d : ℕ) (hb : 1 ≤ b) :
    lpMean q (p3PrefDensityOnUnit c b d hb) =
      (Nat.totient (3 ^ (b + d)) : ℝ) ^ (q - 1) * ∑ u : ZMod (3 ^ (b + d)), (syracIterDist b (b + d) u) ^ q := by
  have := neZero_three_pow (b + d)
  set φ : ℝ := (Nat.totient (3 ^ (b + d)) : ℝ)
  have hφ_pos : 0 < φ := by dsimp [φ]; exact_mod_cast Nat.totient_pos.mpr (pow_pos (by decide) _)
  have hsum_u : ∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb y| ^ q = φ ^ q * ∑ u : ZMod (3 ^ (b + d)), (syracIterDist b (b + d) u) ^ q := by
    dsimp only [p3PrefDensityOnUnit]; rw [Fintype.sum_equiv (p3UnitLiftEquiv b d hb) _ (fun z => |p3PrefDensity c b d z.val| ^ q) (fun _ => rfl)]
    let S := (Finset.univ : Finset (ZMod (3 ^ (b + d)))).filter (fun w => ¬ 3 ∣ w.val)
    have hfilt : ∑ z : P3Unit (b + d), |p3PrefDensity c b d z.val| ^ q = ∑ w : ZMod (3 ^ (b + d)), |p3PrefDensity c b d w| ^ q :=
      (Finset.sum_bij (fun (z : P3Unit (b + d)) _ => z.val) (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl) :
        _ = ∑ w ∈ S, |p3PrefDensity c b d w| ^ q).trans (Finset.sum_subset (Finset.subset_univ S) fun w _ hw => by
          rw [(sh_avg_over_units_eq c hc b d hb).1 w (by simpa [S] using hw), abs_zero, Real.zero_rpow hq_pos.ne'])
    rw [hfilt, show ∑ w : ZMod (3 ^ (b + d)), |p3PrefDensity c b d w| ^ q = ∑ u : ZMod (3 ^ (b + d)), |φ * syracIterDist b (b + d) u| ^ q by
      unfold p3PrefDensity p3PrefDist; exact Fintype.sum_equiv (shMulEquiv hc (b + d)) _ _ fun _ => rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by
      rw [abs_of_nonneg (mul_nonneg hφ_pos.le (syracIterDist_nonneg b (b + d) u)), Real.mul_rpow hφ_pos.le (syracIterDist_nonneg b (b + d) u)]
  unfold lpMean; rw [sh_card_p3Unit_prod b d hb, hsum_u]
  change (φ ^ q * ∑ u, (syracIterDist b (b + d) u) ^ q) / φ = _
  rw [mul_div_right_comm, ← Real.rpow_sub_one hφ_pos.ne']

/-- Exact `q = 1` negative control: `lpNorm 1 (p3PrefDensityOnUnit c b d hb) = 1` identically. -/
theorem lpNorm_one_p3PrefDensityOnUnit_eq_one {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b d : ℕ) (hb : 1 ≤ b) :
    lpNorm 1 (p3PrefDensityOnUnit c b d hb) = 1 := by
  have := neZero_three_pow (b + d)
  unfold lpNorm; rw [lpMean_p3PrefDensityOnUnit_eq hc zero_lt_one b d hb]
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, one_div_one]; unfold syracIterDist
  rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
  exact (geomRealTupleExpect_congr_len b _ (fun _ => 1) fun l _ _ => by
    rw [Finset.sum_eq_single (syracIterOffset (halfMod3Pow (b + d)) l) (fun _ _ hne => by simp [Ne.symm hne]) (by simp)]; simp).trans
    (geomRealTupleExpect_const_one b)

/-- Jensen lower bound `1 ≤ lpNorm q (p3PrefDensityOnUnit c b d hb)` for all `1 ≤ q`. -/
theorem one_le_lpNorm_p3PrefDensityOnUnit {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq1 : 1 ≤ q) (b d : ℕ) (hb : 1 ≤ b) : 1 ≤ lpNorm q (p3PrefDensityOnUnit c b d hb) := by
  have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
  have hk : (0 : ℝ) < (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hj := (convexOn_rpow hq1).map_sum_le (t := Finset.univ)
    (w := fun _ => (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ)⁻¹)
    (p := fun y => |p3PrefDensityOnUnit c b d hb y|) (fun _ _ => inv_nonneg.mpr hk.le)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
    (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))
  simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] at hj
  rw [show (∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb y|) /
      (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) = 1 by
        simpa [lpNorm, lpMean, Real.rpow_one] using lpNorm_one_p3PrefDensityOnUnit_eq_one hc b d hb,
    Real.one_rpow] at hj
  simpa [lpNorm, lpMean, Real.one_rpow] using Real.rpow_le_rpow (by norm_num) hj (by positivity : (0 : ℝ) ≤ 1 / q)

private lemma sb732_sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) {q : ℝ} (hq1 : 1 ≤ q) : ∑ i ∈ s, (x i) ^ q ≤ (∑ i ∈ s, x i) ^ q := by
  have hS_nn : 0 ≤ ∑ j ∈ s, x j := Finset.sum_nonneg hx
  have hqm1 : 0 ≤ q - 1 := by linarith
  calc ∑ i ∈ s, (x i) ^ q
      = ∑ i ∈ s, (x i) ^ (q - 1) * x i := Finset.sum_congr rfl fun i hi => by
        rw [show (x i) ^ q = (x i) ^ ((q - 1) + 1) by congr 1; ring, Real.rpow_add_of_nonneg (hx i hi) hqm1 zero_le_one, Real.rpow_one]
    _ ≤ ∑ i ∈ s, (∑ j ∈ s, x j) ^ (q - 1) * x i := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hx i hi) (Finset.single_le_sum hx hi) hqm1) (hx i hi)
    _ = (∑ j ∈ s, x j) ^ (q - 1) * (∑ j ∈ s, x j) ^ (1 : ℝ) := by rw [← Finset.mul_sum, Real.rpow_one]
    _ = (∑ i ∈ s, x i) ^ q := by rw [← Real.rpow_add_of_nonneg hS_nn hqm1 zero_le_one]; congr 1; ring

private def sb732BoxSum (N : ℕ) (r : ℝ) : ℕ → (List ℕ → ℝ) → ℝ
  | 0, G => G []
  | m + 1, G => ∑ k ∈ Finset.range N, r ^ (k + 1) * sb732BoxSum N r m (fun l => G ((k + 1) :: l))

private lemma sb732BoxSum_nonneg (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∀ (m : ℕ) (G : List ℕ → ℝ), (∀ l, 0 ≤ G l) → 0 ≤ sb732BoxSum N r m G
  | 0, _, hG => hG []
  | m + 1, _, hG => Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hr _) (sb732BoxSum_nonneg N hr m _ fun _ => hG _)

private lemma sb732BoxSum_const_one (N : ℕ) (r : ℝ) :
    ∀ m : ℕ, sb732BoxSum N r m (fun _ => 1) = (∑ k ∈ Finset.range N, r ^ (k + 1)) ^ m
  | 0 => by simp [sb732BoxSum]
  | m + 1 => by
    simp only [sb732BoxSum, sb732BoxSum_const_one N r m, ← Finset.sum_mul, pow_succ']

private lemma sb732BoxSum_finset_sum {ι : Type*} (s : Finset ι) (N : ℕ) (r : ℝ) :
    ∀ (m : ℕ) (F : ι → List ℕ → ℝ), ∑ i ∈ s, sb732BoxSum N r m (F i) = sb732BoxSum N r m (fun l => ∑ i ∈ s, F i l)
  | 0, _ => rfl
  | m + 1, F => by
    simp only [sb732BoxSum, ← sb732BoxSum_finset_sum s N r m, Finset.mul_sum]; rw [Finset.sum_comm]

private lemma sb732BoxSum_rpow_le (N : ℕ) {t q : ℝ} (ht : 0 ≤ t) (hq1 : 1 ≤ q) :
    ∀ (m : ℕ) (G : List ℕ → ℝ), (∀ l, 0 ≤ G l) →
      sb732BoxSum N (t ^ q) m (fun l => (G l) ^ q) ≤ (sb732BoxSum N t m G) ^ q := by
  intro m; induction m with
  | zero => intro G _; exact le_rfl
  | succ m ih =>
    intro G hG
    have hstep : ∀ k ∈ Finset.range N,
        (t ^ q) ^ (k + 1) * sb732BoxSum N (t ^ q) m (fun l => (G ((k + 1) :: l)) ^ q) ≤
          (t ^ (k + 1) * sb732BoxSum N t m (fun l => G ((k + 1) :: l))) ^ q := fun k _ => by
      have h2 := mul_le_mul_of_nonneg_left (ih (fun l => G ((k + 1) :: l)) (fun _ => hG _))
        (pow_nonneg (Real.rpow_nonneg ht q) (k + 1))
      exact h2.trans_eq (by
        rw [Real.mul_rpow (pow_nonneg ht _) (sb732BoxSum_nonneg N ht m _ fun _ => hG _),
          ← Real.rpow_natCast (t ^ q) (k + 1), ← Real.rpow_mul ht,
          ← Real.rpow_natCast t (k + 1), ← Real.rpow_mul ht, mul_comm q])
    exact (Finset.sum_le_sum hstep).trans
      (sb732_sum_rpow_le_rpow_sum _ _ (fun _ _ => mul_nonneg (pow_nonneg ht _) (sb732BoxSum_nonneg N ht m _ fun _ => hG _)) hq1)

private lemma sb732BoxSum_le_geomRealTupleExpect (N : ℕ) :
    ∀ (m : ℕ) (G : List ℕ → ℝ), (∀ l, 0 ≤ G l) → (∀ l, G l ≤ 1) → sb732BoxSum N (1 / 2) m G ≤ geomRealTupleExpect m G := by
  intro m; induction m with
  | zero => intro G _ _; exact le_rfl
  | succ m ih =>
    intro G hG0 hG1
    change ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * sb732BoxSum N (1 / 2) m (fun l => G ((k + 1) :: l)) ≤
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G ((k + 1) :: l))
    have hsumm : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G ((k + 1) :: l))) :=
      summable_geomRealExpect_of_bounded (g := fun a => geomRealTupleExpect m (fun l => G (a :: l))) 1 fun _ _ => by
        rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun _ _ _ => hG0 _)]
        exact geomRealTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => ⟨hG0 _, hG1 _⟩
    exact (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (ih (fun l => G ((k + 1) :: l)) (fun _ => hG0 _) (fun _ => hG1 _)) (by positivity)).trans
      (hsumm.sum_le_tsum (Finset.range N) fun _ _ => mul_nonneg (by positivity) (geomRealTupleExpect_nonneg fun _ _ _ => hG0 _))

/-- **Theorem 1a (Exact superadditivity sharpness lower bound on `lpMean`).** -/
theorem p3_a1_pref_lpMean_sharp_lower_bound {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq1 : 1 ≤ q) (b d : ℕ) (hb : 1 ≤ b) :
    (Nat.totient (3 ^ (b + d)) : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) ^ b ≤ lpMean q (p3PrefDensityOnUnit c b d hb) := by
  have hq_pos : 0 < q := by linarith
  rw [lpMean_p3PrefDensityOnUnit_eq hc hq_pos b d hb, div_eq_mul_inv, inv_eq_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set r : ℝ := (1 / 2 : ℝ) ^ q
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hq_pos
  have hbox : ∀ N : ℕ, (∑ k ∈ Finset.range N, r ^ (k + 1)) ^ b ≤ ∑ u : ZMod (3 ^ (b + d)), (syracIterDist b (b + d) u) ^ q := fun N => by
    let ind : ZMod (3 ^ (b + d)) → List ℕ → ℝ := fun u l => if syracIterOffset (halfMod3Pow (b + d)) l = u then 1 else 0
    have hind_pow : ∀ u l, (ind u l) ^ q = ind u l := fun u l => by dsimp [ind]; split_ifs <;> simp [Real.zero_rpow hq_pos.ne']
    have hind_01 : ∀ u l, 0 ≤ ind u l ∧ ind u l ≤ 1 := fun _ _ => by dsimp [ind]; split_ifs <;> constructor <;> norm_num
    calc (∑ k ∈ Finset.range N, r ^ (k + 1)) ^ b
        = ∑ u : ZMod (3 ^ (b + d)), sb732BoxSum N r b (ind u) := by
          rw [← sb732BoxSum_const_one N r b, sb732BoxSum_finset_sum]; congr 1; funext l; dsimp [ind]
          rw [Finset.sum_eq_single (syracIterOffset (halfMod3Pow (b + d)) l) (fun _ _ hne => by simp [Ne.symm hne]) (by simp)]; simp
      _ ≤ ∑ u : ZMod (3 ^ (b + d)), (syracIterDist b (b + d) u) ^ q := Finset.sum_le_sum fun u _ => by
          have h1 := sb732BoxSum_rpow_le N (by norm_num : (0 : ℝ) ≤ 1 / 2) hq1 b (ind u) (fun l => (hind_01 u l).1)
          simp_rw [hind_pow] at h1
          exact h1.trans (Real.rpow_le_rpow (sb732BoxSum_nonneg N (by norm_num) b _ fun l => (hind_01 u l).1)
            (sb732BoxSum_le_geomRealTupleExpect N b (ind u) (fun l => (hind_01 u l).1) (fun l => (hind_01 u l).2)) hq_pos.le)
  have htend : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, r ^ (k + 1)) ^ b) atTop (nhds ((r / (1 - r)) ^ b)) :=
    Tendsto.pow (by
      rw [show (fun N : ℕ => ∑ k ∈ Finset.range N, r ^ (k + 1)) = fun N => r * ∑ k ∈ Finset.range N, r ^ k from
        funext fun N => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']]
      simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr_pos.le hr_lt1).tendsto_sum_nat.const_mul r) b
  rw [← (show (r / (1 - r)) ^ b = 1 / ((2 : ℝ) ^ q - 1) ^ b by
    rw [one_div, ← inv_pow]; congr 1
    have h2q : (2 : ℝ) ^ q * r = 1 := by dsimp [r]; rw [one_div, Real.inv_rpow (by norm_num), mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) q).ne']
    rw [div_eq_iff (by linarith : 1 - r ≠ 0), inv_mul_eq_div, eq_div_iff (by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hq_pos] : (2 : ℝ) ^ q - 1 ≠ 0)]; linarith [h2q])]
  exact le_of_tendsto htend (Filter.Eventually.of_forall hbox)

/-- **Theorem 1b (Exact superadditivity sharpness lower bound on `lpNorm`).** -/
theorem p3_a1_pref_lpNorm_sharp_lower_bound {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) {q : ℝ} (hq1 : 1 ≤ q) (b d : ℕ) (hb : 1 ≤ b) :
    ((Nat.totient (3 ^ (b + d)) : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) ^ b) ^ (1 / q) ≤ lpNorm q (p3PrefDensityOnUnit c b d hb) :=
  Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (pow_nonneg (by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < q)] : 0 ≤ (2 : ℝ) ^ q - 1) b))
    (p3_a1_pref_lpMean_sharp_lower_bound hc hq1 b d hb) (by positivity)

/-! ## 3. Supercritical Blow-Up and Exact Two-Sided Exponential Growth-Rate Limit -/

private lemma sb732_ratio_eq_rpow {q : ℝ} (hq1 : 1 < q) (b d : ℕ) :
    (3 : ℝ) ^ ((q - 1) * ((b + d : ℕ) : ℝ)) / ((2 : ℝ) ^ q - 1) ^ b =
      (3 : ℝ) ^ ((q - 1) * ((d : ℝ) - thetaQ q * (b : ℝ))) := by
  have h2eq : (2 : ℝ) ^ q - 1 = (3 : ℝ) ^ ((q - 1) * (1 + thetaQ q)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      show Real.log 3 * ((q - 1) * (1 + thetaQ q)) = Real.log ((2 : ℝ) ^ q - 1) by
        unfold thetaQ; field_simp [(by linarith : q - 1 ≠ 0), (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']; ring,
      Real.exp_log (two_rpow_sub_one_pos hq1)]
  rw [h2eq, ← Real.rpow_natCast ((3 : ℝ) ^ ((q - 1) * (1 + thetaQ q))) b,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 3)]
  congr 1; push_cast; ring

private lemma sb732_totient_ratio_rpow_eq {q : ℝ} (hq1 : 1 < q) {b d : ℕ} (hb : 1 ≤ b) :
    ((Nat.totient (3 ^ (b + d)) : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) ^ b) ^ (1 / q) =
      (2 / 3 : ℝ) ^ ((q - 1) / q) * (3 : ℝ) ^ (((q - 1) / q) * ((d : ℝ) - thetaQ q * (b : ℝ))) := by
  have h2p := two_rpow_sub_one_pos hq1
  rw [totient_three_pow_eq_two_thirds (b + d) (by omega),
    Real.mul_rpow (by norm_num) (pow_nonneg (by norm_num) _),
    ← Real.rpow_natCast (3 : ℝ) (b + d), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    mul_comm ((b + d : ℕ) : ℝ) (q - 1), mul_div_assoc,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (div_nonneg (Real.rpow_nonneg (by norm_num) _) (pow_nonneg h2p.le b)),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
    sb732_ratio_eq_rpow hq1 b d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 2 <;> ring

/-- **Theorem 1c (Supercritical exponential blow-up for `θ > thetaQ q`).** -/
theorem p3_a1_pref_supercritical_blowup {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q θ : ℝ} (hq1 : 1 < q) (hθ : thetaQ q < θ) :
    ∀ M : ℝ, ∃ B₀ : ℕ, ∀ b : ℕ, ∀ hb : 1 ≤ b, B₀ ≤ b → ∀ d : ℕ, θ * (b : ℝ) ≤ (d : ℝ) →
      M ≤ lpNorm q (p3PrefDensityOnUnit c b d hb) := by
  intro M; set α : ℝ := ((q - 1) / q) * (θ - thetaQ q)
  have hγ_gt1 : 1 < (3 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) (mul_pos (div_pos (by linarith) (by linarith)) (by linarith))
  have hκ_pos : 0 < (2 / 3 : ℝ) ^ ((q - 1) / q) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp
    ((Filter.Tendsto.const_mul_atTop hκ_pos (tendsto_pow_atTop_atTop_of_one_lt hγ_gt1)).eventually_ge_atTop M)
  refine ⟨B₀, fun b hb hbge d hd => (hB₀ b hbge).trans ?_⟩
  have hstep : (2 / 3 : ℝ) ^ ((q - 1) / q) * ((3 : ℝ) ^ α) ^ b ≤
      ((Nat.totient (3 ^ (b + d)) : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) ^ b) ^ (1 / q) := by
    rw [sb732_totient_ratio_rpow_eq hq1 hb]
    refine mul_le_mul_of_nonneg_left ?_ hκ_pos.le
    rw [← Real.rpow_natCast ((3 : ℝ) ^ α) b, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      ((by dsimp [α]; ring : α * (b : ℝ) = ((q - 1) / q) * ((θ - thetaQ q) * (b : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left (by linarith : (θ - thetaQ q) * (b : ℝ) ≤ (d : ℝ) - thetaQ q * (b : ℝ))
          (div_nonneg (by linarith : 0 ≤ q - 1) (by linarith : 0 ≤ q))))
  exact hstep.trans (p3_a1_pref_lpNorm_sharp_lower_bound hc hq1.le b d hb)

private lemma sb732_const_mul_sq_rpow_inv_tendsto_one {C : ℝ} (hC : 0 < C) :
    Tendsto (fun b : ℕ => (C * ((b + 2 : ℕ) : ℝ) ^ 2) ^ (1 / ((b + 1 : ℕ) : ℝ))) atTop (nhds 1) := by
  have ht1 : Tendsto (fun b : ℕ => Real.log C / ((b + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have ht2 : Tendsto (fun b : ℕ => Real.log ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero (fun b => div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b + 2))) (by positivity))
      (fun b => ?_) (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))) :
        Tendsto (fun b : ℕ => 4 / Real.sqrt ((b + 1 : ℕ) : ℝ)) atTop (nhds 0))
    have hsq : Real.log ((b + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((b + 2 : ℕ) : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((b + 2 : ℕ) : ℝ))); rw [Real.log_sqrt (by positivity)] at h; linarith
    have hsr : Real.sqrt ((b + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((b + 1 : ℕ) : ℝ) := by
      have h1 := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : b + 2 ≤ 2 * (b + 1)) : ((b + 2 : ℕ) : ℝ) ≤ 2 * ((b + 1 : ℕ) : ℝ))
      rw [Real.sqrt_mul (by norm_num)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]) (Real.sqrt_nonneg _))
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))]
    exact (mul_le_mul_of_nonneg_right (by linarith : Real.log ((b + 2 : ℕ) : ℝ) ≤ 4 * Real.sqrt ((b + 1 : ℕ) : ℝ))
      (Real.sqrt_nonneg _)).trans_eq (by rw [mul_assoc, Real.mul_self_sqrt (by positivity)])
  have hlog_t : Tendsto (fun b : ℕ => Real.log (C * ((b + 2 : ℕ) : ℝ) ^ 2) / ((b + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    (show (fun b : ℕ => Real.log (C * ((b + 2 : ℕ) : ℝ) ^ 2) / ((b + 1 : ℕ) : ℝ)) =
      fun b => Real.log C / ((b + 1 : ℕ) : ℝ) + 2 * (Real.log ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) from
      funext fun b => by rw [Real.log_mul hC.ne' (by positivity), Real.log_pow]; push_cast; ring) ▸ (by simpa using ht1.add (ht2.const_mul 2))
  have hcomp := (Real.continuous_exp.continuousAt.tendsto (x := (0 : ℝ))).comp hlog_t; rw [Real.exp_zero] at hcomp
  exact (show (fun b : ℕ => (C * ((b + 2 : ℕ) : ℝ) ^ 2) ^ (1 / ((b + 1 : ℕ) : ℝ))) =
    (Real.exp ∘ fun b => Real.log (C * ((b + 2 : ℕ) : ℝ) ^ 2) / ((b + 1 : ℕ) : ℝ)) from
    funext fun b => by dsimp; rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring) ▸ hcomp

/-- **Theorem 1d (Exact two-sided exponential growth-rate limit on `0 ≤ θ ≤ 1`).** -/
theorem p3_a1_pref_exact_growth_rate_limit {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q θ : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Tendsto (fun b : ℕ => (lpNorm q (p3PrefDensityOnUnit c (b + 1) (Nat.floor (θ * ((b + 1 : ℕ) : ℝ))) (Nat.succ_pos b))) ^ (1 / ((b + 1 : ℕ) : ℝ)))
      atTop (nhds (max 1 ((3 : ℝ) ^ (((q - 1) / q) * (θ - thetaQ q))))) := by
  set α : ℝ := ((q - 1) / q) * (θ - thetaQ q)
  set L : ℝ := max 1 ((3 : ℝ) ^ α)
  have hL_ge1 : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith
  have hqm1_pos : 0 < q - 1 := by linarith
  have hq_pos : 0 < q := by linarith
  set κ : ℝ := (2 / 9 : ℝ) ^ ((q - 1) / q)
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos (by norm_num) _
  have hκ_le1 : κ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (div_nonneg hqm1_pos.le hq_pos.le)
  have ht_low : Tendsto (fun b : ℕ => κ ^ (1 / ((b + 1 : ℕ) : ℝ)) * L) atTop (nhds L) := by
    have hcomp := (Real.continuous_exp.continuousAt.tendsto (x := (0 : ℝ))).comp
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)) :
        Tendsto (fun b : ℕ => Real.log κ / ((b + 1 : ℕ) : ℝ)) atTop (nhds 0)); rw [Real.exp_zero] at hcomp
    have h1 : Tendsto (fun b : ℕ => κ ^ (1 / ((b + 1 : ℕ) : ℝ))) atTop (nhds 1) := by
      rw [show (fun b : ℕ => κ ^ (1 / ((b + 1 : ℕ) : ℝ))) = (Real.exp ∘ fun b => Real.log κ / ((b + 1 : ℕ) : ℝ)) from
        funext fun b => by dsimp; rw [Real.rpow_def_of_pos hκ_pos]; congr 1; ring]; exact hcomp
    simpa [one_mul] using h1.mul_const L
  have ht_hi : Tendsto (fun b : ℕ => (subBudgetConst q * ((b + 2 : ℕ) : ℝ) ^ 2) ^ (1 / ((b + 1 : ℕ) : ℝ)) * L) atTop (nhds L) := by
    simpa [one_mul] using (sb732_const_mul_sq_rpow_inv_tendsto_one (subBudgetConst_pos hq1 hq2)).mul_const L
  have hroot : ∀ {A : ℝ} (hA : 0 ≤ A) (b' : ℕ), 0 < (b' : ℝ) → (A * L ^ b') ^ (1 / (b' : ℝ)) = A ^ (1 / (b' : ℝ)) * L := fun hA b' hb' => by
    rw [Real.mul_rpow hA (pow_nonneg hL_pos.le b'), ← Real.rpow_natCast L b', ← Real.rpow_mul hL_pos.le, mul_one_div_cancel hb'.ne', Real.rpow_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht_low ht_hi (fun b => ?_) (fun b => ?_)
  · set b' : ℕ := b + 1; set d : ℕ := Nat.floor (θ * (b' : ℝ))
    have hb'_pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast Nat.succ_pos b
    have hd_lo : θ * (b' : ℝ) - 1 ≤ (d : ℝ) := by linarith [Nat.lt_floor_add_one (θ * (b' : ℝ))]
    have hlow_norm : κ * L ^ b' ≤ lpNorm q (p3PrefDensityOnUnit c b' d (Nat.succ_pos b)) := by
      rcases max_choice 1 ((3 : ℝ) ^ α) with hL1 | hL2
      · simp only [L, hL1, one_pow, mul_one]; exact hκ_le1.trans (one_le_lpNorm_p3PrefDensityOnUnit hc hq1.le b' d (Nat.succ_pos b))
      · simp only [L, hL2]; refine (?_ : κ * ((3 : ℝ) ^ α) ^ b' ≤ _).trans (p3_a1_pref_lpNorm_sharp_lower_bound hc hq1.le b' d (Nat.succ_pos b))
        rw [sb732_totient_ratio_rpow_eq hq1 (Nat.succ_pos b)]; dsimp [κ]
        rw [show (2 / 9 : ℝ) = (2 / 3 : ℝ) * (3 : ℝ) ^ (-(1 : ℝ)) by norm_num, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_natCast ((3 : ℝ) ^ α) b', ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (by have hm := mul_le_mul_of_nonneg_left (show (θ - thetaQ q) * (b' : ℝ) - 1 ≤ (d : ℝ) - thetaQ q * (b' : ℝ) by linarith)
                (div_nonneg hqm1_pos.le hq_pos.le); dsimp [α]; linarith)) (Real.rpow_nonneg (by norm_num) _)
    rw [← hroot hκ_pos.le b' hb'_pos]; exact Real.rpow_le_rpow (by positivity) hlow_norm (by positivity)
  · set b' : ℕ := b + 1; set d : ℕ := Nat.floor (θ * (b' : ℝ))
    have hb'_pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast Nat.succ_pos b
    have hd_hi : (d : ℝ) ≤ θ * (b' : ℝ) := Nat.floor_le (by positivity)
    have hhi_norm : lpNorm q (p3PrefDensityOnUnit c b' d (Nat.succ_pos b)) ≤ (subBudgetConst q * ((b + 2 : ℕ) : ℝ) ^ 2) * L ^ b' := by
      refine (p3_a1_pref_subbudget_lq_poly_bound_with_factor hc hq1 hq2 b' d (Nat.succ_pos b)
        (by exact_mod_cast (hd_hi.trans (by nlinarith) : (d : ℝ) ≤ (b' : ℝ)))).trans
        (mul_le_mul_of_nonneg_left (max_le (one_le_pow₀ hL_ge1) ?_) (mul_nonneg (subBudgetConst_pos hq1 hq2).le (sq_nonneg _)))
      rw [sb732_ratio_eq_rpow hq1 b' d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      exact (show (3 : ℝ) ^ ((q - 1) * ((d : ℝ) - thetaQ q * (b' : ℝ)) * (1 / q)) ≤ ((3 : ℝ) ^ α) ^ b' by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ α) b', ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          ((by ring : (q - 1) * ((d : ℝ) - thetaQ q * (b' : ℝ)) * (1 / q) = ((q - 1) / q) * ((d : ℝ) - thetaQ q * (b' : ℝ))).trans_le
            ((mul_le_mul_of_nonneg_left (by linarith : (d : ℝ) - thetaQ q * (b' : ℝ) ≤ (θ - thetaQ q) * (b' : ℝ))
              (div_nonneg hqm1_pos.le hq_pos.le)).trans_eq (by dsimp [α]; ring)))).trans
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) b')
    rw [← hroot (mul_nonneg (subBudgetConst_pos hq1 hq2).le (sq_nonneg _)) b' hb'_pos]
    exact Real.rpow_le_rpow (lpNorm_nonneg q _) hhi_norm (by positivity)

/-! ## 4. Unconditional Linear-`d` `L^1 -> L^q` Reductions -/

/-- Pure-`Finset` Hölder interpolation expressed directly in terms of `lpNorm`. -/
theorem finset_lpNorm_holder_interp {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) {q q' L1 Mqp : ℝ} (hq1 : 1 < q) (hqq' : q < q') (hL1 : 0 ≤ L1) (hMqp : 0 < Mqp)
    (h1 : lpNorm 1 f ≤ L1) (h2 : lpNorm q' f ≤ Mqp) :
    let lam : ℝ := (q' - q) / (q * (q' - 1))
    lpNorm q f ≤ L1 ^ lam * Mqp ^ (1 - lam) := by
  intro lam
  have hβ_eq : 1 - q' * (q - 1) / (q * (q' - 1)) = lam := by
    dsimp [lam]; field_simp [(by linarith : q ≠ 0), (by linarith : q' - 1 ≠ 0)]; ring
  have hres := sb_holder_interp_l1_lqp (fun x => |f x|) (fun _ => abs_nonneg _) hq1 hqq' hL1 hMqp
    (by simpa [lpNorm, lpMean, Real.rpow_one] using h1) (by simpa [lpNorm, lpMean, abs_abs] using h2)
  change ((∑ x : α, |f x| ^ q) / (Fintype.card α : ℝ)) ^ (1 / q) ≤
    L1 ^ (1 - q' * (q - 1) / (q * (q' - 1))) * Mqp ^ (q' * (q - 1) / (q * (q' - 1))) at hres
  rw [hβ_eq, show q' * (q - 1) / (q * (q' - 1)) = 1 - lam by linarith [hβ_eq]] at hres; exact hres

private lemma sb732_martingale_avg_eq {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b d : ℕ) (hb : 1 ≤ b) (x : P3Unit b) :
    (∑ c' : ZMod (3 ^ d), p3PrefDensityOnUnit c b d hb (x, c')) / (Fintype.card (ZMod (3 ^ d)) : ℝ) = p3HbOnUnit c b x := by
  unfold p3PrefDensityOnUnit p3HbOnUnit p3PrefDensity
  rw [← Finset.mul_sum, sh_pref_sum_eq hc b d hb x, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    totient_three_pow_eq_two_thirds (b + d) (by omega), totient_three_pow_eq_two_thirds b hb, pow_add]
  field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]

private lemma sb732_pullback_hb_lpNorm_eq {c : ℤ} (b d : ℕ) (hb : 1 ≤ b) (hc : ¬ ((3 : ℤ) ∣ c)) (q' : ℝ) :
    lpNorm q' (fun y : P3Unit b × ZMod (3 ^ d) => p3HbOnUnit c b y.1) = lpNorm q' (p3PrefDensityOnUnit c b 0 hb) := by
  have h0_eq : ∀ x : P3Unit b, ∀ z : ZMod (3 ^ 0), p3PrefDensityOnUnit c b 0 hb (x, z) = p3HbOnUnit c b x := fun x z => by
    have h := sb732_martingale_avg_eq hc b 0 hb x
    have hss : Subsingleton (ZMod (3 ^ 0)) := by change Subsingleton (ZMod 1); infer_instance
    rw [show (Finset.univ : Finset (ZMod (3 ^ 0))) = {z} from by
        ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact hss.elim u z,
      Finset.sum_singleton, ZMod.card, show ((3 ^ 0 : ℕ) : ℝ) = 1 by norm_num, div_one] at h; exact h
  apply congrArg (· ^ (1 / q'))
  change (∑ y : P3Unit b × ZMod (3 ^ d), |p3HbOnUnit c b y.1| ^ q') / (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) =
    (∑ y : P3Unit b × ZMod (3 ^ 0), |p3PrefDensityOnUnit c b 0 hb y| ^ q') / (Fintype.card (P3Unit b × ZMod (3 ^ 0)) : ℝ)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
  simp_rw [h0_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast; field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]

/-- **Theorem 2a (General `L^1 + L^{q'} -> L^q` bound for centred prefix increments).** -/
theorem p3_a1_linear_d_l1_to_lq_bound {c : ℤ} (_hc : ¬ ((3 : ℤ) ∣ c))
    {q q' L1 Mqp : ℝ} (hq1 : 1 < q) (hqq' : q < q') (hL1 : 0 ≤ L1) (hMqp : 0 < Mqp) (b d : ℕ) (hb : 1 ≤ b)
    (hl1 : lpNorm 1 (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ L1)
    (hlqp : lpNorm q' (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ Mqp) :
    let lam : ℝ := (q' - q) / (q * (q' - 1))
    lpNorm q (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ L1 ^ lam * Mqp ^ (1 - lam) := by
  have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
  exact finset_lpNorm_holder_interp _ hq1 hqq' hL1 hMqp hl1 hlqp

/-- **Theorem 2b (Polynomial-weighted `T0` reduction on linear `d ≤ thetaQ q' * b`).** -/
theorem p3_a1_linear_d_poly_weighted_t0_reduction {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q q' : ℝ} (hq1 : 1 < q) (hqq' : q < q') (hq'2 : q' < 2) {b d : ℕ} (hb : 1 ≤ b) (hd : (d : ℝ) ≤ thetaQ q' * (b : ℝ))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hl1 : lpNorm 1 (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ ε * ((b + 1 : ℕ) : ℝ) ^ (-(2 * q' * (q - 1) / (q' - q)))) :
    let lam : ℝ := (q' - q) / (q * (q' - 1))
    lpNorm q (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ ε ^ lam * (2 * subBudgetConst q') ^ (1 - lam) ∧
    nuExpect (p3HbOnUnit c b) (fun x => (d : ℝ) * condGamma 3 d q (rawCarry (p3HbOnUnit c b) (p3PrefDensityOnUnit c b d hb) x)) ≤
      (q / ((q - 1) * Real.log 3)) * (ε ^ lam * (2 * subBudgetConst q') ^ (1 - lam)) := by
  intro lam; have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
  have hq'1 : 1 < q' := by linarith
  have hCsub_pos := subBudgetConst_pos hq'1 hq'2; have hden_pos : 0 < ((2 : ℝ) ^ q' - 1) ^ b := pow_pos (two_rpow_sub_one_pos hq'1) b
  have hd_le_b : d ≤ b := by exact_mod_cast (hd.trans (by nlinarith [thetaQ_lt_thetaOnePlus hq'1, thetaOnePlus_bracket.2, Nat.cast_nonneg (α := ℝ) b]) : (d : ℝ) ≤ (b : ℝ))
  have hbd_of_le : ∀ k ≤ b, (k : ℝ) ≤ thetaQ q' * (b : ℝ) → lpNorm q' (p3PrefDensityOnUnit c b k hb) ≤ subBudgetConst q' * ((b + 1 : ℕ) : ℝ) ^ 2 := fun k hkb hkd => by
    have h0 := p3_a1_pref_subbudget_lq_poly_bound_with_factor hc hq'1 hq'2 b k hb hkb
    have h1 := (Real.rpow_le_rpow (by positivity) ((div_le_one hden_pos).mpr ((budget_le_iff_le_thetaQ hq'1 hb).mpr hkd)) (by positivity : 0 ≤ 1 / q')).trans_eq (Real.one_rpow _)
    rwa [max_eq_left h1, mul_one] at h0
  have hneg_eq : lpNorm q' (fun y : P3Unit b × ZMod (3 ^ d) => -p3HbOnUnit c b y.1) = lpNorm q' (fun y : P3Unit b × ZMod (3 ^ d) => p3HbOnUnit c b y.1) := by
    unfold lpNorm lpMean; congr 2; exact Finset.sum_congr rfl fun _ _ => by rw [abs_neg]
  have hdiff_lqp : lpNorm q' (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ 2 * subBudgetConst q' * ((b + 1 : ℕ) : ℝ) ^ 2 := by
    rw [show (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) = fun y => p3PrefDensityOnUnit c b d hb y + (-p3HbOnUnit c b y.1) from funext fun _ => by ring]
    exact (core_lpNorm_triangle hq'1.le _ _).trans (by
      rw [hneg_eq, sb732_pullback_hb_lpNorm_eq b d hb hc q']
      linarith [hbd_of_le d hd_le_b hd, hbd_of_le 0 (Nat.zero_le b) (by simp only [Nat.cast_zero]; exact mul_nonneg (thetaQ_pos hq'1 hq'2).le (Nat.cast_nonneg b))])
  have h1mlam_eq : 1 - lam = q' * (q - 1) / (q * (q' - 1)) := by dsimp [lam]; field_simp [(by linarith : q ≠ 0), (by linarith : q' - 1 ≠ 0)]; ring
  have hdiff_lq : lpNorm q (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ ε ^ lam * (2 * subBudgetConst q') ^ (1 - lam) := by
    refine (p3_a1_linear_d_l1_to_lq_bound hc hq1 hqq' (mul_nonneg hε (Real.rpow_nonneg (by positivity) _)) (by positivity) b d hb hl1 hdiff_lqp).trans_eq ?_
    have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    rw [Real.mul_rpow hε (Real.rpow_nonneg hb1_pos.le _), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hb1_pos.le, ← Real.rpow_natCast ((b + 1 : ℕ) : ℝ) 2, ← Real.rpow_mul hb1_pos.le]
    have hmul_b : ((b + 1 : ℕ) : ℝ) ^ (-(2 * q' * (q - 1) / (q' - q)) * lam) * ((b + 1 : ℕ) : ℝ) ^ (((2 : ℕ) : ℝ) * (1 - lam)) = 1 := by
      rw [← Real.rpow_add hb1_pos, show -(2 * q' * (q - 1) / (q' - q)) * lam + ((2 : ℕ) : ℝ) * (1 - lam) = 0 by
        rw [h1mlam_eq]; dsimp [lam]; field_simp [(by linarith : q ≠ 0), (by linarith : q' - 1 ≠ 0), (by linarith : q' - q ≠ 0)]; ring, Real.rpow_zero]
    exact (by ring : _ = ε ^ lam * (2 * subBudgetConst q') ^ (1 - lam) *
      (((b + 1 : ℕ) : ℝ) ^ (-(2 * q' * (q - 1) / (q' - q)) * lam) * ((b + 1 : ℕ) : ℝ) ^ (((2 : ℕ) : ℝ) * (1 - lam)))).trans (by rw [hmul_b, mul_one])
  refine ⟨hdiff_lq, ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; simp [nuExpect]; exact mul_nonneg (div_nonneg (by linarith) (mul_nonneg (by linarith) (Real.log_pos (by norm_num)).le)) (by positivity)
  · exact (pref_carry_minkowski_jensen_c0_free (κ := P3Unit b) (γ := ZMod (3 ^ d)) (p := 3) (d := d)
      (by decide) (Nat.pos_of_ne_zero hd0) hq1 (p3_unit_Hb_pos hc b hb)
      (fun y => p3PrefDensity_nonneg c b d (p3UnitLiftEquiv b d hb y).val) (sb732_martingale_avg_eq hc b d hb)).trans
      (mul_le_mul_of_nonneg_left hdiff_lq (div_nonneg (by linarith) (mul_nonneg (by linarith) (Real.log_pos (by norm_num)).le)))

/-- **Theorem 2c (Uniform-`L^{q'}` `L^1 -> L^q` `o(1)` reduction).** -/
theorem p3_a1_uniform_lqp_l1_to_lq_reduction {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q q' Mqp : ℝ} (hq1 : 1 < q) (hqq' : q < q') (hMqp : 0 < Mqp) (d : ℕ → ℕ)
    (hlqp : ∀ b : ℕ, lpNorm q' (fun y => p3PrefDensityOnUnit c (b + 1) (d (b + 1)) (Nat.succ_pos b) y - p3HbOnUnit c (b + 1) y.1) ≤ Mqp)
    (hl1 : Tendsto (fun b : ℕ => lpNorm 1 (fun y => p3PrefDensityOnUnit c (b + 1) (d (b + 1)) (Nat.succ_pos b) y - p3HbOnUnit c (b + 1) y.1)) atTop (nhds 0)) :
    Tendsto (fun b : ℕ => lpNorm q (fun y => p3PrefDensityOnUnit c (b + 1) (d (b + 1)) (Nat.succ_pos b) y - p3HbOnUnit c (b + 1) y.1)) atTop (nhds 0) := by
  set lam : ℝ := (q' - q) / (q * (q' - 1)); have hlam_pos : 0 < lam := div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have h1 := (Real.continuous_rpow_const hlam_pos.le).continuousAt.tendsto.comp hl1; rw [Real.zero_rpow hlam_pos.ne'] at h1
  exact squeeze_zero (fun b => lpNorm_nonneg q _)
    (fun b => p3_a1_linear_d_l1_to_lq_bound hc hq1 hqq' (lpNorm_nonneg 1 _) hMqp (b + 1) (d (b + 1)) (Nat.succ_pos b) le_rfl (hlqp b))
    (by simpa using h1.mul_const (Mqp ^ (1 - lam)))

/-! ## 5. Non-Vacuity Witnesses and Bundled Principal Declaration -/

/-- Explicit non-vacuity witnesses (`c = 1, 5`, `q = 5/4, 3/2`) and `q = 1` negative control. -/
theorem krasikov_sharp_theta_q_nonvacuity_witness :
    (¬ ((3 : ℤ) ∣ 1) ∧ ¬ ((3 : ℤ) ∣ 5)) ∧ ((1 : ℝ) < 5 / 4 ∧ (5 / 4 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2) ∧
    (0 < thetaQ (3 / 2) ∧ thetaQ (3 / 2) < thetaOnePlus) ∧ (0 < thetaQ (5 / 4) ∧ thetaQ (5 / 4) < thetaOnePlus) ∧
    ((98 / 1000 : ℝ) < thetaQ (3 / 2) ∧ thetaQ (3 / 2) < 99 / 1000) ∧ ((168 / 1000 : ℝ) < thetaQ (5 / 4) ∧ thetaQ (5 / 4) < 170 / 1000) ∧
    ((2618 / 10000 : ℝ) < thetaOnePlus ∧ thetaOnePlus < 2619 / 10000) ∧
    (lpNorm 1 (p3PrefDensityOnUnit 1 1 1 le_rfl) = 1 ∧ lpNorm 1 (p3PrefDensityOnUnit 5 1 1 le_rfl) = 1 ∧ 1 ≤ lpNorm (3 / 2) (p3PrefDensityOnUnit 1 1 1 le_rfl)) :=
  ⟨⟨by decide, by decide⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨thetaQ_pos (by norm_num) (by norm_num), thetaQ_lt_thetaOnePlus (by norm_num)⟩, ⟨thetaQ_pos (by norm_num) (by norm_num), thetaQ_lt_thetaOnePlus (by norm_num)⟩,
    thetaQ_three_halves_bracket, thetaQ_five_quarters_bracket, thetaOnePlus_bracket,
    ⟨lpNorm_one_p3PrefDensityOnUnit_eq_one (by decide) 1 1 le_rfl, lpNorm_one_p3PrefDensityOnUnit_eq_one (by decide) 1 1 le_rfl,
      one_le_lpNorm_p3PrefDensityOnUnit (by decide) (by norm_num) 1 1 le_rfl⟩⟩

/-- **Principal bundled declaration (`SB #732`):** sharp `theta_q` phase boundary, exact growth-rate limit,
supercritical blow-up, and linear-`d` `L^1 -> L^q` reductions (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`). -/
theorem krasikov_sharp_theta_q_phase_boundary_core :
    (thetaQ 2 = 0) ∧
    ((∀ {q : ℝ}, 1 < q → q < 2 → 0 < thetaQ q) ∧ (∀ {q : ℝ}, 1 < q → thetaQ q < thetaOnePlus)) ∧
    (((2618 / 10000 : ℝ) < thetaOnePlus ∧ thetaOnePlus < 2619 / 10000) ∧
      ((98 / 1000 : ℝ) < thetaQ (3 / 2) ∧ thetaQ (3 / 2) < 99 / 1000) ∧ ((168 / 1000 : ℝ) < thetaQ (5 / 4) ∧ thetaQ (5 / 4) < 170 / 1000)) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ b d : ℕ, ∀ hb : 1 ≤ b, lpNorm 1 (p3PrefDensityOnUnit c b d hb) = 1) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ {q : ℝ}, 1 ≤ q → ∀ b d : ℕ, ∀ hb : 1 ≤ b,
      (Nat.totient (3 ^ (b + d)) : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) ^ b ≤ lpMean q (p3PrefDensityOnUnit c b d hb)) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ {q θ : ℝ}, 1 < q → thetaQ q < θ →
      ∀ M : ℝ, ∃ B₀ : ℕ, ∀ b : ℕ, ∀ hb : 1 ≤ b, B₀ ≤ b → ∀ d : ℕ, θ * (b : ℝ) ≤ (d : ℝ) → M ≤ lpNorm q (p3PrefDensityOnUnit c b d hb)) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ {q θ : ℝ}, 1 < q → q < 2 → 0 ≤ θ → θ ≤ 1 →
      Tendsto (fun b : ℕ => (lpNorm q (p3PrefDensityOnUnit c (b + 1) (Nat.floor (θ * ((b + 1 : ℕ) : ℝ))) (Nat.succ_pos b))) ^ (1 / ((b + 1 : ℕ) : ℝ)))
        atTop (nhds (max 1 ((3 : ℝ) ^ (((q - 1) / q) * (θ - thetaQ q)))))) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ {q q' : ℝ}, 1 < q → q < q' → q' < 2 →
      ∀ {b d : ℕ}, ∀ hb : 1 ≤ b, (d : ℝ) ≤ thetaQ q' * (b : ℝ) → ∀ {ε : ℝ}, 0 ≤ ε →
        lpNorm 1 (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ ε * ((b + 1 : ℕ) : ℝ) ^ (-(2 * q' * (q - 1) / (q' - q))) →
        let lam : ℝ := (q' - q) / (q * (q' - 1))
        lpNorm q (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ ε ^ lam * (2 * subBudgetConst q') ^ (1 - lam)) :=
  ⟨thetaQ_two, ⟨fun h1 h2 => thetaQ_pos h1 h2, fun h1 => thetaQ_lt_thetaOnePlus h1⟩,
    ⟨thetaOnePlus_bracket, thetaQ_three_halves_bracket, thetaQ_five_quarters_bracket⟩,
    fun hc b d hb => lpNorm_one_p3PrefDensityOnUnit_eq_one hc b d hb,
    fun hc _ hq1 b d hb => p3_a1_pref_lpMean_sharp_lower_bound hc hq1 b d hb,
    fun hc _ _ hq1 hθ => p3_a1_pref_supercritical_blowup hc hq1 hθ,
    fun hc _ _ hq1 hq2 hθ0 hθ1 => p3_a1_pref_exact_growth_rate_limit hc hq1 hq2 hθ0 hθ1,
    fun hc _ _ hq1 hqq' hq'2 _ _ hb hd _ hε hl1 => (p3_a1_linear_d_poly_weighted_t0_reduction hc hq1 hqq' hq'2 hb hd hε hl1).1⟩

end

end CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore

/- APAF Bioinformatics | KrasikovSharpThetaQPhaseBoundaryCore.lean | Approved | 2026-12-29 -/
