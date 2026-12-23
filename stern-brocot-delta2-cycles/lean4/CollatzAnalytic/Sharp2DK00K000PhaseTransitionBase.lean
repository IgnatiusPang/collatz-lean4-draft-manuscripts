/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SharpK00PhaseTransitionBase
import CollatzAnalytic.K00K000StarsAndBarsBase
import CollatzAnalytic.K00K000RaneyAndGfBase

/-!
# Sharp 2D `(k_00, k_000)` Phase-Transition Curve `Γ*(ρ₂, ρ₃)` & Rate Base (`#621` Base 2)

Defines the exact 2D saddle-point frontier `gammaStar2D` on actual unweighted `C_L`:
1. `gammaStar2D`, `rho3CritCurve`, `rhoCritNo000`, `rhoPeakNo000`, and `rhoCritClumpMax`.
2. Exact algebraic equivalences (`000`-free quadratic, `#620` 1D-saddle slice, 2D wedge).
3. Exact 6-digit rational brackets (`87700/10^6 < ρ_{000}* < 87701/10^6` and
   `128076/10^6 < ρ_{clump}* < 128077/10^6`, exceeding `(133/100) * rhoCritK00`).
4. `sliceRateNo000`, `gfValNo000`, `sliceRate2D`, `gfVal2D`, exact affine generating-function
   upper bounds, Stirling-free `slice2DEnd1` lower bounds, Lipschitz box bounds, and simplex bounds.

Honest scope: helper base for `#621`; does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.Sharp2DK00K000PhaseTransitionBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.SharpK00PhaseTransitionBase
open CollatzAnalytic.K00CyclicShiftAndBinomLowerBase
open CollatzAnalytic.K00K000StarsAndBarsBase
open CollatzAnalytic.K00K000RaneyAndGfBase

/-! ## 1. Exact 2D Frontier `Γ*`, Corner Thresholds, & Rational Brackets -/

/-- Exact 2D joint `(ρ₂, ρ₃)` critical polynomial (`> 0` is subcritical). -/
def gammaStar2D (r₂ r₃ : ℝ) : ℝ :=
  alphaBallot * (1 - alphaBallot - 2 * r₂ + r₃) - (2 * alphaBallot - 1 + r₂) ^ 2

/-- Exact critical `000`-triple curve `ρ₃*(ρ₂)` where `gammaStar2D r₂ (rho3CritCurve r₂) = 0`. -/
def rho3CritCurve (r₂ : ℝ) : ℝ :=
  (2 * alphaBallot - 1 + r₂) ^ 2 / alphaBallot - (1 - alphaBallot - 2 * r₂)

/-- Exact `000`-free critical `00`-pair threshold (`≈ 0.0877002406`). -/
def rhoCritNo000 : ℝ :=
  Real.sqrt (alphaBallot * (4 * alphaBallot - 1)) - (3 * alphaBallot - 1)

/-- Exact `000`-free entropy-peak `00`-pair density on `a = alphaBallot`. -/
def rhoPeakNo000 : ℝ :=
  ((3 - 2 * alphaBallot) - Real.sqrt (-8 * alphaBallot ^ 2 + 12 * alphaBallot - 3)) / 6

/-- Exact maximally clumped (`ρ₃ = ρ₂`) critical `00`-pair ceiling (`≈ 0.1280765251`). -/
def rhoCritClumpMax : ℝ :=
  ((Real.sqrt 5 - 5) * alphaBallot + 2) / 2

lemma gammaStar2D_pos_iff_rho3CritCurve (r₂ r₃ : ℝ) :
    0 < gammaStar2D r₂ r₃ ↔ rho3CritCurve r₂ < r₃ := by
  have ha0 : 0 < alphaBallot := alphaBallot_pos
  unfold gammaStar2D rho3CritCurve
  rw [sub_lt_iff_lt_add, div_lt_iff₀ ha0]
  constructor <;> intro h <;> linarith

lemma gammaStar2D_at_1d_saddle_eq (r₂ : ℝ) :
    gammaStar2D r₂ (r₂ ^ 2 / (1 - alphaBallot)) =
      (alphaBallot * (1 - alphaBallot - r₂) ^ 2 -
        (1 - alphaBallot) * (2 * alphaBallot - 1 + r₂) ^ 2) / (1 - alphaBallot) := by
  have h1a : 1 - alphaBallot ≠ 0 := by linarith [alphaBallot_lt_one]
  unfold gammaStar2D; field_simp [h1a]; ring

lemma gammaStar2D_no000_pos_iff {r₂ : ℝ} (hr0 : 0 ≤ r₂) :
    0 < gammaStar2D r₂ 0 ↔ r₂ < rhoCritNo000 := by
  set a := alphaBallot
  have ha_lo : (1 / 2 : ℝ) < a := alphaBallot_gt_half
  have hdisc : 0 < a * (4 * a - 1) := by nlinarith
  have hcomp : gammaStar2D r₂ 0 = a * (4 * a - 1) - (r₂ + (3 * a - 1)) ^ 2 := by
    unfold gammaStar2D; ring
  have hpos_lhs : 0 < r₂ + (3 * a - 1) := by linarith
  have hs_pos : 0 < Real.sqrt (a * (4 * a - 1)) := Real.sqrt_pos.mpr hdisc
  rw [hcomp, sub_pos]
  unfold rhoCritNo000
  change (r₂ + (3 * a - 1)) ^ 2 < a * (4 * a - 1) ↔ r₂ < Real.sqrt (a * (4 * a - 1)) - (3 * a - 1)
  rw [show r₂ < Real.sqrt (a * (4 * a - 1)) - (3 * a - 1) ↔
      r₂ + (3 * a - 1) < Real.sqrt (a * (4 * a - 1)) by constructor <;> intro h <;> linarith]
  constructor
  · intro h
    by_contra hge; push Not at hge
    have hsq := pow_le_pow_left₀ hs_pos.le hge 2
    rw [Real.sq_sqrt hdisc.le] at hsq; linarith
  · intro h
    have hsq := pow_lt_pow_left₀ h hpos_lhs.le (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hdisc.le] at hsq

lemma rhoCritNo000_decimal_bracket :
    (87700 / 1000000 : ℝ) < rhoCritNo000 ∧ rhoCritNo000 < (87701 / 1000000 : ℝ) := by
  have ⟨hlo, hhi⟩ := alphaBallot_bracket
  set a := alphaBallot
  have hdec : ∀ x y r : ℝ, 0.63 ≤ x → x ≤ y → y ≤ 0.632 → 0.087 ≤ r → r ≤ 0.088 →
      y * (1 - y - 2 * r) - (2 * y - 1 + r) ^ 2 ≤ x * (1 - x - 2 * r) - (2 * x - 1 + r) ^ 2 := by
    intro x y r _ hxy hy hr0 hr1
    have hf : (x * (1 - x - 2 * r) - (2 * x - 1 + r) ^ 2) -
        (y * (1 - y - 2 * r) - (2 * y - 1 + r) ^ 2) =
        (y - x) * (5 * x + 5 * y + 6 * r - 5) := by ring
    nlinarith [show 0 ≤ y - x by linarith, show 0 ≤ 5 * x + 5 * y + 6 * r - 5 by nlinarith]
  have hp_lo : (0 : ℝ) < (63092976 / 10 ^ 8) * (1 - 63092976 / 10 ^ 8 - 2 * (87700 / 1000000)) -
      (2 * (63092976 / 10 ^ 8) - 1 + 87700 / 1000000) ^ 2 := by norm_num
  have hp_hi : ((63092974 / 10 ^ 8 : ℝ)) * (1 - 63092974 / 10 ^ 8 - 2 * (87701 / 1000000)) -
      (2 * (63092974 / 10 ^ 8) - 1 + 87701 / 1000000) ^ 2 < 0 := by norm_num
  constructor
  · rw [← gammaStar2D_no000_pos_iff (by norm_num)]
    unfold gammaStar2D
    have hm := hdec a (63092976 / 10 ^ 8) (87700 / 1000000) (by linarith) hhi.le (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have hm := hdec (63092974 / 10 ^ 8) a (87701 / 1000000) (by norm_num) hlo.le (by linarith) (by norm_num) (by norm_num)
    have hneg : gammaStar2D (87701 / 1000000) 0 < 0 := by unfold gammaStar2D; linarith
    have hnot : ¬ (87701 / 1000000 : ℝ) < rhoCritNo000 :=
      mt (gammaStar2D_no000_pos_iff (by norm_num)).mpr (not_lt.mpr hneg.le)
    have hne : rhoCritNo000 ≠ (87701 / 1000000 : ℝ) := fun heq => by
      have ha_lo : (1 / 2 : ℝ) < a := alphaBallot_gt_half
      have hdisc : 0 < a * (4 * a - 1) := by nlinarith
      have hsq : ((87701 / 1000000 : ℝ) + (3 * a - 1)) ^ 2 = a * (4 * a - 1) := by
        have h1 : (87701 / 1000000 : ℝ) + (3 * a - 1) = Real.sqrt (a * (4 * a - 1)) := by
          unfold rhoCritNo000 at heq; linarith
        rw [h1, Real.sq_sqrt hdisc.le]
      have hg0 : gammaStar2D (87701 / 1000000) 0 = 0 := by unfold gammaStar2D; linarith
      linarith
    exact lt_of_le_of_ne (not_lt.mp hnot) hne

lemma rhoPeakNo000_spec :
    rhoCritNo000 < rhoPeakNo000 ∧ rhoPeakNo000 < (94 / 1000 : ℝ) ∧
    (1 - alphaBallot - 2 * rhoPeakNo000) ^ 2 =
      rhoPeakNo000 * (2 * alphaBallot - 1 + rhoPeakNo000) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ rhoPeakNo000 →
      r * (2 * alphaBallot - 1 + r) ≤ (1 - alphaBallot - 2 * r) ^ 2) := by
  set a := alphaBallot
  have ⟨hlo, hhi⟩ := alphaBallot_bracket
  have hdisc : 0 < -8 * a ^ 2 + 12 * a - 3 := by nlinarith
  have hsd_lo : (1.175 : ℝ) < Real.sqrt (-8 * a ^ 2 + 12 * a - 3) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hsd_hi : Real.sqrt (-8 * a ^ 2 + 12 * a - 3) < (1.18 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have hquad_eq : 3 * rhoPeakNo000 ^ 2 - (3 - 2 * a) * rhoPeakNo000 + (1 - a) ^ 2 = 0 := by
    have h1 : 6 * rhoPeakNo000 - (3 - 2 * a) = -Real.sqrt (-8 * a ^ 2 + 12 * a - 3) := by
      unfold rhoPeakNo000; ring
    have hsq := congrArg (fun t : ℝ => t ^ 2) h1
    rw [neg_sq, Real.sq_sqrt hdisc.le] at hsq
    linarith
  have hdiff_id : ∀ r : ℝ,
      (1 - a - 2 * r) ^ 2 - r * (2 * a - 1 + r) = 3 * r ^ 2 - (3 - 2 * a) * r + (1 - a) ^ 2 :=
    fun r => by ring
  have hrp_lo : (93 / 1000 : ℝ) < rhoPeakNo000 := by unfold rhoPeakNo000; linarith
  have hrp_hi : rhoPeakNo000 < (94 / 1000 : ℝ) := by unfold rhoPeakNo000; linarith
  refine ⟨lt_trans rhoCritNo000_decimal_bracket.2 (by linarith), hrp_hi, by linarith [hdiff_id rhoPeakNo000, hquad_eq],
    fun r hr0 hrr => ?_⟩
  have hfac : (3 * r ^ 2 - (3 - 2 * a) * r + (1 - a) ^ 2) -
      (3 * rhoPeakNo000 ^ 2 - (3 - 2 * a) * rhoPeakNo000 + (1 - a) ^ 2) =
      (rhoPeakNo000 - r) * ((3 - 2 * a) - 3 * (r + rhoPeakNo000)) := by ring
  have hp : 0 ≤ (3 - 2 * a) - 3 * (r + rhoPeakNo000) := by linarith
  have : 0 ≤ (rhoPeakNo000 - r) * ((3 - 2 * a) - 3 * (r + rhoPeakNo000)) :=
    mul_nonneg (by linarith) hp
  linarith [hdiff_id r, hquad_eq, hfac]

lemma rhoCritClumpMax_decimal_bracket :
    (128076 / 1000000 : ℝ) < rhoCritClumpMax ∧ rhoCritClumpMax < (128077 / 1000000 : ℝ) ∧
    (133 / 100 : ℝ) * rhoCritK00 < rhoCritClumpMax ∧
    gammaStar2D rhoCritClumpMax rhoCritClumpMax = 0 := by
  have ⟨hlo, hhi⟩ := alphaBallot_bracket
  have hs5_lo : (223606797 : ℝ) / 10 ^ 8 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_hi : Real.sqrt 5 < (223606798 : ℝ) / 10 ^ 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcm_lo : (128076 / 1000000 : ℝ) < rhoCritClumpMax := by unfold rhoCritClumpMax; nlinarith
  have hcm_hi : rhoCritClumpMax < (128077 / 1000000 : ℝ) := by unfold rhoCritClumpMax; nlinarith
  have hgain : (133 / 100 : ℝ) * rhoCritK00 < rhoCritClumpMax := by
    have := rhoCritK00_decimal_bracket.2; linarith
  have hzero : gammaStar2D rhoCritClumpMax rhoCritClumpMax = 0 := by
    unfold gammaStar2D
    have h1 : 2 * rhoCritClumpMax - 2 + 5 * alphaBallot = Real.sqrt 5 * alphaBallot := by
      unfold rhoCritClumpMax; ring
    have hsq := congrArg (fun t : ℝ => t ^ 2) h1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
    nlinarith
  exact ⟨hcm_lo, hcm_hi, hgain, hzero⟩

/-! ## 2. Exact `000`-Free Rate, Generating Function, Saddle & Lipschitz Base -/

/-- Exact exponential growth rate of `|k00k000Slice L (m*L) (r₂*L) 0|` (4 terms; `1-m-r₂` cancels). -/
def sliceRateNo000 (m r₂ : ℝ) : ℝ :=
  m * Real.log m - (2 * m - 1 + r₂) * Real.log (2 * m - 1 + r₂) -
    (1 - m - 2 * r₂) * Real.log (1 - m - 2 * r₂) - r₂ * Real.log r₂

/-- Exact generating-function log rate for `000`-free slices. -/
def gfValNo000 (m r₂ x₁ x₂ : ℝ) : ℝ :=
  m * Real.log (1 + x₁) + (1 - m - r₂) * Real.log (1 + x₂) -
    (1 - m - r₂) * Real.log x₁ - r₂ * Real.log x₂

lemma gfValNo000_affine_diff (m r₂ m₀ r₀ x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    gfValNo000 m r₂ x₁ x₂ =
      gfValNo000 m₀ r₀ x₁ x₂ +
        (m - m₀) * Real.log (x₁ * (1 + x₁) / (1 + x₂)) +
        (r₂ - r₀) * Real.log (x₁ / (x₂ * (1 + x₂))) := by
  unfold gfValNo000
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul hx₁.ne' (by positivity),
    Real.log_div hx₁.ne' (by positivity),
    Real.log_mul hx₂.ne' (by positivity)]
  ring

lemma sliceRateNo000_eq_saddle_gf {m r₂ : ℝ} (hm0 : 0 < m)
    (hr0 : 0 < r₂) (ha : 0 < 1 - m - 2 * r₂) (hb : 0 < 2 * m - 1 + r₂) :
    let x₁ := (1 - m - r₂) / (2 * m - 1 + r₂)
    let x₂ := r₂ / (1 - m - 2 * r₂)
    gfValNo000 m r₂ x₁ x₂ = sliceRateNo000 m r₂ := by
  intro x₁ x₂
  have hz : 0 < 1 - m - r₂ := by linarith
  have h1x : 1 + x₁ = m / (2 * m - 1 + r₂) := by dsimp only [x₁]; rw [one_add_div hb.ne']; congr 1; ring
  have h2x : 1 + x₂ = (1 - m - r₂) / (1 - m - 2 * r₂) := by dsimp only [x₂]; rw [one_add_div ha.ne']; congr 1; ring
  unfold gfValNo000 sliceRateNo000
  rw [h1x, h2x, show x₁ = (1 - m - r₂) / (2 * m - 1 + r₂) from rfl,
    show x₂ = r₂ / (1 - m - 2 * r₂) from rfl,
    Real.log_div hm0.ne' hb.ne', Real.log_div hz.ne' ha.ne',
    Real.log_div hz.ne' hb.ne', Real.log_div hr0.ne' ha.ne']
  ring

lemma no000_saddle_dm_factor_eq {m r₂ : ℝ} (ha : 0 < 1 - m - 2 * r₂) (hb : 0 < 2 * m - 1 + r₂)
    (hr0 : 0 ≤ r₂ := by linarith) :
    let x₁ := (1 - m - r₂) / (2 * m - 1 + r₂)
    let x₂ := r₂ / (1 - m - 2 * r₂)
    x₁ * (1 + x₁) / (1 + x₂) = m * (1 - m - 2 * r₂) / (2 * m - 1 + r₂) ^ 2 := by
  intro x₁ x₂
  have hz : 0 < 1 - m - r₂ := by linarith
  have h1x : 1 + x₁ = m / (2 * m - 1 + r₂) := by dsimp only [x₁]; rw [one_add_div hb.ne']; congr 1; ring
  have h2x : 1 + x₂ = (1 - m - r₂) / (1 - m - 2 * r₂) := by dsimp only [x₂]; rw [one_add_div ha.ne']; congr 1; ring
  rw [h1x, h2x]; dsimp only [x₁]; field_simp [hb.ne', ha.ne', hz.ne']

lemma no000_saddle_dr_factor_eq {m r₂ : ℝ} (hr0 : 0 < r₂) (ha : 0 < 1 - m - 2 * r₂)
    (_hb : 0 < 2 * m - 1 + r₂) :
    let x₁ := (1 - m - r₂) / (2 * m - 1 + r₂)
    let x₂ := r₂ / (1 - m - 2 * r₂)
    x₁ / (x₂ * (1 + x₂)) = (1 - m - 2 * r₂) ^ 2 / (r₂ * (2 * m - 1 + r₂)) := by
  intro x₁ x₂
  have hz : 0 < 1 - m - r₂ := by linarith
  have h2x : 1 + x₂ = (1 - m - r₂) / (1 - m - 2 * r₂) := by dsimp only [x₂]; rw [one_add_div ha.ne']; congr 1; ring
  rw [h2x]; dsimp only [x₁, x₂]; field_simp [hr0.ne', ha.ne', _hb.ne', hz.ne']

lemma no000_slice_card_le_exp_gfVal {L m k₂ : ℕ} (hL : 1 ≤ L) (hm : m < L)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    ((k00k000Slice L m k₂ 0).card : ℝ) ≤
      (1 + x₁) * Real.exp ((L : ℝ) * gfValNo000 ((m : ℝ) / (L : ℝ)) ((k₂ : ℝ) / (L : ℝ)) x₁ x₂) := by
  by_cases hkle : k₂ ≤ L - m
  · have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    refine (no000_slice_card_le_two_var_rat hL hm hx₁ hx₂).trans (le_of_eq ?_)
    have he : ∀ (a : ℝ) (n : ℕ), 0 < a → a ^ n = Real.exp ((n : ℝ) * Real.log a) := fun a n ha => by
      rw [mul_comm, Real.exp_mul, Real.exp_log ha, Real.rpow_natCast]
    have hL_mul : (L : ℝ) * gfValNo000 ((m : ℝ) / (L : ℝ)) ((k₂ : ℝ) / (L : ℝ)) x₁ x₂ =
        (m : ℝ) * Real.log (1 + x₁) + ((L - m - k₂ : ℕ) : ℝ) * Real.log (1 + x₂) -
          ((L - m - k₂ : ℕ) : ℝ) * Real.log x₁ - (k₂ : ℝ) * Real.log x₂ := by
      unfold gfValNo000
      rw [Nat.cast_sub hkle, Nat.cast_sub (by omega : m ≤ L)]; field_simp [hL_pos.ne']
    rw [pow_succ', hL_mul,
      show (m : ℝ) * Real.log (1 + x₁) + ((L - m - k₂ : ℕ) : ℝ) * Real.log (1 + x₂) -
            ((L - m - k₂ : ℕ) : ℝ) * Real.log x₁ - (k₂ : ℝ) * Real.log x₂ =
          ((m : ℝ) * Real.log (1 + x₁) + ((L - m - k₂ : ℕ) : ℝ) * Real.log (1 + x₂)) -
            (((L - m - k₂ : ℕ) : ℝ) * Real.log x₁ + (k₂ : ℝ) * Real.log x₂) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_add,
      ← he (1 + x₁) m (by linarith), ← he (1 + x₂) (L - m - k₂) (by linarith),
      ← he x₁ (L - m - k₂) hx₁, ← he x₂ k₂ hx₂]
    ring
  · rw [exact_no000_slice_card hL hm, Nat.choose_eq_zero_of_lt (by omega : L - m - k₂ < k₂)]
    simp; positivity

lemma no000_slice_end1_card_ge_exp_sliceRate {L m k₂ : ℕ} (hL : 1 ≤ L) (hm : m < L)
    (hk1 : 1 ≤ k₂) (ha : 1 ≤ L - m - 2 * k₂) (hb : 1 ≤ 2 * m + k₂ - L) :
    Real.exp ((L : ℝ) * sliceRateNo000 ((m : ℝ) / (L : ℝ)) ((k₂ : ℝ) / (L : ℝ))) / ((L + 1 : ℝ) ^ 2) ≤
      ((slice2DEnd1 L m k₂ 0).card : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  set zN : ℕ := L - m - k₂
  set bN : ℕ := m - zN
  set aN : ℕ := zN - k₂
  have hz_lt_m : zN < m := by omega
  have hk_lt_z : k₂ < zN := by omega
  have he1 := choose_ge_rpow_entropy (N := m) (r := zN) (by omega) hz_lt_m
  have he2 := choose_ge_rpow_entropy (N := zN) (r := k₂) hk1 hk_lt_z
  have hden1 : (m + 1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ L + 1)
  have hden2 : (zN + 1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : zN + 1 ≤ L + 1)
  have hprod :
      ((m : ℝ) ^ m / ((bN : ℝ) ^ bN * (aN : ℝ) ^ aN * (k₂ : ℝ) ^ k₂)) / ((L + 1 : ℝ) ^ 2) ≤
        ((slice2DEnd1 L m k₂ 0).card : ℝ) := by
    rw [exact_no000_slice_end1_card hL hm]; push_cast
    have h1 := (div_le_div_of_nonneg_left (by positivity) (by positivity) hden1).trans he1
    have h2 := (div_le_div_of_nonneg_left (by positivity) (by positivity) hden2).trans he2
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    refine le_trans ?_ hmul
    dsimp only [bN, aN]; apply le_of_eq; field_simp
  refine le_trans ?_ hprod
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_of_eq
  have hpm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpb : (0 : ℝ) < (bN : ℝ) := by exact_mod_cast (by omega : 0 < bN)
  have hpa : (0 : ℝ) < (aN : ℝ) := by exact_mod_cast (by omega : 0 < aN)
  have hpk : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 0 < k₂)
  have he : ∀ (n : ℕ), (0 : ℝ) < (n : ℝ) → Real.exp ((n : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ n := fun n hn => by
    rw [mul_comm, Real.exp_mul, Real.exp_log hn, Real.rpow_natCast]
  have hlog_eq : (L : ℝ) * sliceRateNo000 ((m : ℝ) / (L : ℝ)) ((k₂ : ℝ) / (L : ℝ)) =
      (m : ℝ) * Real.log (m : ℝ) - (bN : ℝ) * Real.log (bN : ℝ) -
        (aN : ℝ) * Real.log (aN : ℝ) - (k₂ : ℝ) * Real.log (k₂ : ℝ) := by
    have hbm : (bN : ℝ) = 2 * (m : ℝ) + (k₂ : ℝ) - (L : ℝ) := by
      have : bN = 2 * m + k₂ - L := by dsimp only [bN, zN]; omega
      rw [this, Nat.cast_sub (by omega)]; push_cast; ring
    have ham : (aN : ℝ) = (L : ℝ) - (m : ℝ) - 2 * (k₂ : ℝ) := by
      have : aN = L - m - 2 * k₂ := by dsimp only [aN, zN]; omega
      rw [this, Nat.cast_sub (by omega : 2 * k₂ ≤ L - m), Nat.cast_sub (by omega : m ≤ L)]
      push_cast; ring
    unfold sliceRateNo000
    rw [show 2 * ((m : ℝ) / (L : ℝ)) - 1 + (k₂ : ℝ) / (L : ℝ) = (bN : ℝ) / (L : ℝ) by rw [hbm]; field_simp [hL_pos.ne']; ring,
      show 1 - (m : ℝ) / (L : ℝ) - 2 * ((k₂ : ℝ) / (L : ℝ)) = (aN : ℝ) / (L : ℝ) by rw [ham]; field_simp [hL_pos.ne'],
      Real.log_div hpm.ne' hL_pos.ne', Real.log_div hpb.ne' hL_pos.ne',
      Real.log_div hpa.ne' hL_pos.ne', Real.log_div hpk.ne' hL_pos.ne']
    have hsum : (m : ℝ) = (bN : ℝ) + (aN : ℝ) + (k₂ : ℝ) := by linarith [hbm, ham]
    field_simp [hL_pos.ne']; linear_combination -(Real.log (L : ℝ)) * hsum
  rw [hlog_eq,
    show (m : ℝ) * Real.log (m : ℝ) - (bN : ℝ) * Real.log (bN : ℝ) -
          (aN : ℝ) * Real.log (aN : ℝ) - (k₂ : ℝ) * Real.log (k₂ : ℝ) =
        (m : ℝ) * Real.log (m : ℝ) - ((bN : ℝ) * Real.log (bN : ℝ) +
          ((aN : ℝ) * Real.log (aN : ℝ) + (k₂ : ℝ) * Real.log (k₂ : ℝ))) by ring,
    Real.exp_sub, Real.exp_add, Real.exp_add, he m hpm, he bN hpb, he aN hpa, he k₂ hpk]
  ring

lemma sliceRateNo000_lipschitz_box {δ m₁ r₁ m₂ r₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm₁ : δ ≤ m₁ ∧ m₁ ≤ 1) (hr₁ : δ ≤ r₁ ∧ r₁ ≤ 1)
    (ha₁ : δ ≤ 1 - m₁ - 2 * r₁) (hb₁ : δ ≤ 2 * m₁ - 1 + r₁)
    (hm₂ : δ ≤ m₂ ∧ m₂ ≤ 1) (hr₂ : δ ≤ r₂ ∧ r₂ ≤ 1)
    (ha₂ : δ ≤ 1 - m₂ - 2 * r₂) (hb₂ : δ ≤ 2 * m₂ - 1 + r₂) :
    |sliceRateNo000 m₁ r₁ - sliceRateNo000 m₂ r₂| ≤
      12 * (|Real.log δ| + 1) * (|m₁ - m₂| + |r₁ - r₂|) := by
  set K := |Real.log δ| + 1
  have hK : 0 ≤ K := by positivity
  have t1 := abs_mul_log_sub_le hδ0 hδ1 hm₁.1 hm₁.2 hm₂.1 hm₂.2
  have t2 := abs_mul_log_sub_le hδ0 hδ1 hb₁ (by linarith) hb₂ (by linarith)
  have t3 := abs_mul_log_sub_le hδ0 hδ1 ha₁ (by linarith) ha₂ (by linarith)
  have t4 := abs_mul_log_sub_le hδ0 hδ1 hr₁.1 hr₁.2 hr₂.1 hr₂.2
  have hs2 : |(2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂)| ≤ 2 * |m₁ - m₂| + |r₁ - r₂| := by
    rw [show (2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂) = 2 * (m₁ - m₂) + (r₁ - r₂) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hs3 : |(1 - m₁ - 2 * r₁) - (1 - m₂ - 2 * r₂)| ≤ |m₁ - m₂| + 2 * |r₁ - r₂| := by
    rw [show (1 - m₁ - 2 * r₁) - (1 - m₂ - 2 * r₂) = -((m₁ - m₂) + 2 * (r₁ - r₂)) by ring, abs_neg]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  have htri : |sliceRateNo000 m₁ r₁ - sliceRateNo000 m₂ r₂| ≤
      |m₁ * Real.log m₁ - m₂ * Real.log m₂| +
      |(2 * m₁ - 1 + r₁) * Real.log (2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂) * Real.log (2 * m₂ - 1 + r₂)| +
      |(1 - m₁ - 2 * r₁) * Real.log (1 - m₁ - 2 * r₁) - (1 - m₂ - 2 * r₂) * Real.log (1 - m₂ - 2 * r₂)| +
      |r₁ * Real.log r₁ - r₂ * Real.log r₂| := by
    unfold sliceRateNo000
    rw [show (m₁ * Real.log m₁ - (2 * m₁ - 1 + r₁) * Real.log (2 * m₁ - 1 + r₁) -
              (1 - m₁ - 2 * r₁) * Real.log (1 - m₁ - 2 * r₁) - r₁ * Real.log r₁) -
            (m₂ * Real.log m₂ - (2 * m₂ - 1 + r₂) * Real.log (2 * m₂ - 1 + r₂) -
              (1 - m₂ - 2 * r₂) * Real.log (1 - m₂ - 2 * r₂) - r₂ * Real.log r₂) =
        (m₁ * Real.log m₁ - m₂ * Real.log m₂) +
        (-((2 * m₁ - 1 + r₁) * Real.log (2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂) * Real.log (2 * m₂ - 1 + r₂))) +
        (-((1 - m₁ - 2 * r₁) * Real.log (1 - m₁ - 2 * r₁) - (1 - m₂ - 2 * r₂) * Real.log (1 - m₂ - 2 * r₂))) +
        (-(r₁ * Real.log r₁ - r₂ * Real.log r₂)) by ring]
    have h1 := abs_add_le
      ((m₁ * Real.log m₁ - m₂ * Real.log m₂) +
        (-((2 * m₁ - 1 + r₁) * Real.log (2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂) * Real.log (2 * m₂ - 1 + r₂))) +
        (-((1 - m₁ - 2 * r₁) * Real.log (1 - m₁ - 2 * r₁) - (1 - m₂ - 2 * r₂) * Real.log (1 - m₂ - 2 * r₂))))
      (-(r₁ * Real.log r₁ - r₂ * Real.log r₂))
    have h2 := abs_add_le
      ((m₁ * Real.log m₁ - m₂ * Real.log m₂) +
        (-((2 * m₁ - 1 + r₁) * Real.log (2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂) * Real.log (2 * m₂ - 1 + r₂))))
      (-((1 - m₁ - 2 * r₁) * Real.log (1 - m₁ - 2 * r₁) - (1 - m₂ - 2 * r₂) * Real.log (1 - m₂ - 2 * r₂)))
    have h3 := abs_add_le (m₁ * Real.log m₁ - m₂ * Real.log m₂)
      (-((2 * m₁ - 1 + r₁) * Real.log (2 * m₁ - 1 + r₁) - (2 * m₂ - 1 + r₂) * Real.log (2 * m₂ - 1 + r₂)))
    rw [abs_neg] at h1 h2 h3; linarith
  nlinarith [t1, t2, t3, t4, hs2, hs3, hK, abs_nonneg (m₁ - m₂), abs_nonneg (r₁ - r₂)]

lemma bin_ent_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ -(p * Real.log p + (1 - p) * Real.log (1 - p)) ∧
    -(p * Real.log p + (1 - p) * Real.log (1 - p)) ≤ 1 := by
  constructor
  · linarith [mul_nonpos_of_nonneg_of_nonpos hp0.le (Real.log_nonpos hp0.le hp1.le),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - p by linarith)
        (Real.log_nonpos (show 0 ≤ 1 - p by linarith) (show 1 - p ≤ 1 by linarith))]
  · have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - p)) by positivity)
    have hm1 := mul_le_mul_of_nonneg_left h1 hp0.le
    have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - p)
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp0.ne'] at hm1
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (show 1 - p ≠ 0 by linarith)] at hm2
    have he1 : p * ((2 * p)⁻¹ - 1) = 1 / 2 - p := by field_simp [hp0.ne']
    have he2 : (1 - p) * ((2 * (1 - p))⁻¹ - 1) = 1 / 2 - (1 - p) := by
      field_simp [(show 1 - p ≠ 0 by linarith)]
    linarith [Real.log_two_lt_d9]

lemma sliceRateNo000_bounds_in_simplex {m r₂ : ℝ} (hm0 : 0 < m) (hr0 : 0 < r₂)
    (ha : 0 < 1 - m - 2 * r₂) (hb : 0 < 2 * m - 1 + r₂) :
    0 ≤ sliceRateNo000 m r₂ ∧ sliceRateNo000 m r₂ ≤ 2 := by
  have hz : 0 < 1 - m - r₂ := by linarith
  have heq : sliceRateNo000 m r₂ =
      m * (-((1 - m - r₂) / m * Real.log ((1 - m - r₂) / m) +
        (1 - (1 - m - r₂) / m) * Real.log (1 - (1 - m - r₂) / m))) +
      (1 - m - r₂) * (-(r₂ / (1 - m - r₂) * Real.log (r₂ / (1 - m - r₂)) +
        (1 - r₂ / (1 - m - r₂)) * Real.log (1 - r₂ / (1 - m - r₂)))) := by
    rw [show 1 - (1 - m - r₂) / m = (2 * m - 1 + r₂) / m by field_simp [hm0.ne']; ring,
      show 1 - r₂ / (1 - m - r₂) = (1 - m - 2 * r₂) / (1 - m - r₂) by field_simp [hz.ne']; ring,
      Real.log_div hz.ne' hm0.ne', Real.log_div hb.ne' hm0.ne',
      Real.log_div hr0.ne' hz.ne', Real.log_div ha.ne' hz.ne']
    unfold sliceRateNo000; field_simp [hm0.ne', hz.ne']; ring
  have h1 := bin_ent_bounds (div_pos hz hm0) ((div_lt_one hm0).mpr (by linarith))
  have h2 := bin_ent_bounds (div_pos hr0 hz) ((div_lt_one hz).mpr (by linarith))
  rw [heq]; constructor <;> nlinarith

/-! ## 3. Exact General 2D Rate, Generating Function, Saddle & Lipschitz Base -/

/-- Exact exponential growth rate of `|k00k000Slice L (m*L) (r₂*L) (r₃*L)|`. -/
def sliceRate2D (m r₂ r₃ : ℝ) : ℝ :=
  m * Real.log m - (2 * m - 1 + r₂) * Real.log (2 * m - 1 + r₂) -
    (1 - m - 2 * r₂ + r₃) * Real.log (1 - m - 2 * r₂ + r₃) +
    r₂ * Real.log r₂ - 2 * (r₂ - r₃) * Real.log (r₂ - r₃) - r₃ * Real.log r₃

/-- Exact 3-variable generating-function log rate for general `(k₂, k₃)` slices. -/
def gfVal2D (m r₂ r₃ x₁ x₂ v : ℝ) : ℝ :=
  m * Real.log (1 + x₁) + (1 - m - r₂) * Real.log (1 + x₂) + r₂ * Real.log (1 + v) -
    (1 - m - r₂) * Real.log x₁ - (r₂ - r₃) * Real.log x₂ - r₃ * Real.log v

lemma gfVal2D_affine_diff (m r₂ r₃ m₀ r₂₀ r₃₀ x₁ x₂ v : ℝ)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hv : 0 < v) :
    gfVal2D m r₂ r₃ x₁ x₂ v =
      gfVal2D m₀ r₂₀ r₃₀ x₁ x₂ v +
        (m - m₀) * Real.log (x₁ * (1 + x₁) / (1 + x₂)) +
        (r₂ - r₂₀) * Real.log (x₁ * (1 + v) / (x₂ * (1 + x₂))) +
        (r₃ - r₃₀) * Real.log (x₂ / v) := by
  unfold gfVal2D
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hx₁.ne' (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul hx₁.ne' (by positivity),
    Real.log_mul hx₂.ne' (by positivity), Real.log_div hx₂.ne' hv.ne']
  ring

lemma sliceRate2D_eq_saddle_gf {m r₂ r₃ : ℝ} (hm0 : 0 < m)
    (hr₃ : 0 < r₃) (hd : 0 < r₂ - r₃) (ha : 0 < 1 - m - 2 * r₂ + r₃) (hb : 0 < 2 * m - 1 + r₂) :
    let x₁ := (1 - m - r₂) / (2 * m - 1 + r₂)
    let x₂ := (r₂ - r₃) / (1 - m - 2 * r₂ + r₃)
    let v := r₃ / (r₂ - r₃)
    gfVal2D m r₂ r₃ x₁ x₂ v = sliceRate2D m r₂ r₃ := by
  intro x₁ x₂ v
  have hz : 0 < 1 - m - r₂ := by linarith
  have hr₂ : 0 < r₂ := by linarith
  have h1x : 1 + x₁ = m / (2 * m - 1 + r₂) := by dsimp only [x₁]; rw [one_add_div hb.ne']; congr 1; ring
  have h2x : 1 + x₂ = (1 - m - r₂) / (1 - m - 2 * r₂ + r₃) := by dsimp only [x₂]; rw [one_add_div ha.ne']; congr 1; ring
  have h1v : 1 + v = r₂ / (r₂ - r₃) := by dsimp only [v]; rw [one_add_div hd.ne']; congr 1; ring
  unfold gfVal2D sliceRate2D
  rw [h1x, h2x, h1v,
    show x₁ = (1 - m - r₂) / (2 * m - 1 + r₂) from rfl,
    show x₂ = (r₂ - r₃) / (1 - m - 2 * r₂ + r₃) from rfl,
    show v = r₃ / (r₂ - r₃) from rfl,
    Real.log_div hm0.ne' hb.ne', Real.log_div hz.ne' ha.ne', Real.log_div hr₂.ne' hd.ne',
    Real.log_div hz.ne' hb.ne', Real.log_div hd.ne' ha.ne', Real.log_div hr₃.ne' hd.ne']
  ring

lemma saddle2D_dm_factor_eq {m r₂ r₃ : ℝ} (hd : 0 < r₂ - r₃)
    (ha : 0 < 1 - m - 2 * r₂ + r₃) (hb : 0 < 2 * m - 1 + r₂) :
    let x₁ := (1 - m - r₂) / (2 * m - 1 + r₂)
    let x₂ := (r₂ - r₃) / (1 - m - 2 * r₂ + r₃)
    x₁ * (1 + x₁) / (1 + x₂) = m * (1 - m - 2 * r₂ + r₃) / (2 * m - 1 + r₂) ^ 2 := by
  intro x₁ x₂
  have hz : 0 < 1 - m - r₂ := by linarith
  have h1x : 1 + x₁ = m / (2 * m - 1 + r₂) := by dsimp only [x₁]; rw [one_add_div hb.ne']; congr 1; ring
  have h2x : 1 + x₂ = (1 - m - r₂) / (1 - m - 2 * r₂ + r₃) := by dsimp only [x₂]; rw [one_add_div ha.ne']; congr 1; ring
  rw [h1x, h2x]; dsimp only [x₁]; field_simp [hb.ne', ha.ne', hz.ne']

lemma saddle2D_dr2_factor_eq {m r₂ r₃ : ℝ} (hd : 0 < r₂ - r₃)
    (ha : 0 < 1 - m - 2 * r₂ + r₃) (_hb : 0 < 2 * m - 1 + r₂) :
    let x₁ := (1 - m - r₂) / (2 * m - 1 + r₂)
    let x₂ := (r₂ - r₃) / (1 - m - 2 * r₂ + r₃)
    let v := r₃ / (r₂ - r₃)
    x₁ * (1 + v) / (x₂ * (1 + x₂)) =
      r₂ * (1 - m - 2 * r₂ + r₃) ^ 2 / ((r₂ - r₃) ^ 2 * (2 * m - 1 + r₂)) := by
  intro x₁ x₂ v
  have hz : 0 < 1 - m - r₂ := by linarith
  have h2x : 1 + x₂ = (1 - m - r₂) / (1 - m - 2 * r₂ + r₃) := by dsimp only [x₂]; rw [one_add_div ha.ne']; congr 1; ring
  have h1v : 1 + v = r₂ / (r₂ - r₃) := by dsimp only [v]; rw [one_add_div hd.ne']; congr 1; ring
  rw [h2x, h1v]; dsimp only [x₁, x₂]; field_simp [hd.ne', ha.ne', _hb.ne', hz.ne']

lemma saddle2D_dr3_factor_eq {m r₂ r₃ : ℝ} (hr₃ : 0 < r₃) (hd : 0 < r₂ - r₃)
    (_ha : 0 < 1 - m - 2 * r₂ + r₃) :
    let x₂ := (r₂ - r₃) / (1 - m - 2 * r₂ + r₃)
    let v := r₃ / (r₂ - r₃)
    x₂ / v = (r₂ - r₃) ^ 2 / (r₃ * (1 - m - 2 * r₂ + r₃)) := by
  intro x₂ v; dsimp only [x₂, v]; field_simp [hr₃.ne', hd.ne', _ha.ne']

lemma k00k000_slice_card_le_exp_gfVal2D {L m k₂ k₃ : ℕ} (hL : 1 ≤ L) (hm : m < L)
    (hk₂ : k₂ ≤ L - m) (hk₃ : k₃ ≤ k₂) {x₁ x₂ v : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hv : 0 < v) :
    ((k00k000Slice L m k₂ k₃).card : ℝ) ≤
      (1 + x₁) * Real.exp ((L : ℝ) * gfVal2D ((m : ℝ) / (L : ℝ)) ((k₂ : ℝ) / (L : ℝ)) ((k₃ : ℝ) / (L : ℝ)) x₁ x₂ v) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  refine (k00k000_slice_card_le_three_var_rat hL hm hx₁ hx₂ hv).trans (le_of_eq ?_)
  have he : ∀ (a : ℝ) (n : ℕ), 0 < a → a ^ n = Real.exp ((n : ℝ) * Real.log a) := fun a n ha => by
    rw [mul_comm, Real.exp_mul, Real.exp_log ha, Real.rpow_natCast]
  have hL_mul : (L : ℝ) * gfVal2D ((m : ℝ) / (L : ℝ)) ((k₂ : ℝ) / (L : ℝ)) ((k₃ : ℝ) / (L : ℝ)) x₁ x₂ v =
      ((m : ℝ) * Real.log (1 + x₁) + ((L - m - k₂ : ℕ) : ℝ) * Real.log (1 + x₂) + (k₂ : ℝ) * Real.log (1 + v)) -
      (((L - m - k₂ : ℕ) : ℝ) * Real.log x₁ + ((k₂ - k₃ : ℕ) : ℝ) * Real.log x₂ + (k₃ : ℝ) * Real.log v) := by
    unfold gfVal2D
    rw [Nat.cast_sub hk₂, Nat.cast_sub (by omega : m ≤ L), Nat.cast_sub hk₃]
    field_simp [hL_pos.ne']; ring
  rw [pow_succ', hL_mul, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    ← he (1 + x₁) m (by linarith), ← he (1 + x₂) (L - m - k₂) (by linarith), ← he (1 + v) k₂ (by linarith),
    ← he x₁ (L - m - k₂) hx₁, ← he x₂ (k₂ - k₃) hx₂, ← he v k₃ hv]
  ring

lemma k00k000_slice_end1_card_ge_exp_sliceRate2D {L m k₂ k₃ : ℕ} (hL : 1 ≤ L) (hm : m < L)
    (hk₃ : 1 ≤ k₃) (hd : 1 ≤ k₂ - k₃) (ha : 2 * k₂ < L - m + k₃) (hb : 1 ≤ 2 * m + k₂ - L) :
    Real.exp ((L : ℝ) * sliceRate2D ((m : ℝ) / (L : ℝ)) ((k₂ : ℝ) / (L : ℝ)) ((k₃ : ℝ) / (L : ℝ))) /
        ((L + 1 : ℝ) ^ 4) ≤ ((slice2DEnd1 L m k₂ k₃).card : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  set zN : ℕ := L - m - k₂
  set bN : ℕ := m - zN
  set dN : ℕ := k₂ - k₃
  set aN : ℕ := zN - dN
  have he1 := choose_ge_rpow_entropy (N := m) (r := zN) (by omega) (by omega)
  have he2 := choose_ge_rpow_entropy (N := zN) (r := dN) hd (by omega)
  have he3 := choose_ge_rpow_entropy (N := k₂) (r := k₃) hk₃ (by omega)
  have hch3 : (Nat.choose k₂ k₃ : ℝ) / (L + 1 : ℝ) ≤ (Nat.choose (k₂ - 1) k₃ : ℝ) := by
    have hmul : k₂ * Nat.choose (k₂ - 1) k₃ = dN * Nat.choose k₂ k₃ := by
      have h3 := Nat.choose_symm_of_eq_add (show k₂ = dN + k₃ by omega)
      have h4 := Nat.choose_symm_of_eq_add (show k₂ - 1 = (dN - 1) + k₃ by omega)
      have h5 := Nat.add_one_mul_choose_eq (k₂ - 1) (dN - 1)
      rw [show k₂ - 1 + 1 = k₂ by omega, show dN - 1 + 1 = dN by omega, h3, h4] at h5; linarith
    have hle_m : Nat.choose k₂ k₃ ≤ (L + 1) * Nat.choose (k₂ - 1) k₃ :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < dN)).trans
        (hmul.symm.le.trans (Nat.mul_le_mul_right _ (by omega : k₂ ≤ L + 1)))
    exact (div_le_iff₀' (by positivity)).mpr (by exact_mod_cast hle_m)
  have hden1 : (m + 1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ L + 1)
  have hden2 : (zN + 1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : zN + 1 ≤ L + 1)
  have hden3 : (k₂ + 1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : k₂ + 1 ≤ L + 1)
  have hprod :
      ((m : ℝ) ^ m * (k₂ : ℝ) ^ k₂ /
        ((bN : ℝ) ^ bN * (aN : ℝ) ^ aN * (dN : ℝ) ^ dN * (dN : ℝ) ^ dN * (k₃ : ℝ) ^ k₃)) /
        ((L + 1 : ℝ) ^ 4) ≤ ((slice2DEnd1 L m k₂ k₃).card : ℝ) := by
    rw [exact_k00k000_slice_end1_card hL hm, ite_eq_right (by omega : k₂ ≠ 0)]; push_cast
    have h1 := (div_le_div_of_nonneg_left (by positivity) (by positivity) hden1).trans he1
    have h2 := (div_le_div_of_nonneg_left (by positivity) (by positivity) hden2).trans he2
    have h3 := (div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden3).trans he3) (by positivity : (0 : ℝ) ≤ L + 1)).trans hch3
    have hmul := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
    refine le_trans ?_ hmul
    dsimp only [bN, aN, dN]; apply le_of_eq; field_simp
  refine le_trans ?_ hprod
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_of_eq
  have hpm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpb : (0 : ℝ) < (bN : ℝ) := by exact_mod_cast (by omega : 0 < bN)
  have hpa : (0 : ℝ) < (aN : ℝ) := by exact_mod_cast (by omega : 0 < aN)
  have hpk2 : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 0 < k₂)
  have hpd : (0 : ℝ) < (dN : ℝ) := by exact_mod_cast (by omega : 0 < dN)
  have hpk3 : (0 : ℝ) < (k₃ : ℝ) := by exact_mod_cast (by omega : 0 < k₃)
  have he : ∀ (n : ℕ), (0 : ℝ) < (n : ℝ) → Real.exp ((n : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ n := fun n hn => by
    rw [mul_comm, Real.exp_mul, Real.exp_log hn, Real.rpow_natCast]
  have hlog_eq : (L : ℝ) * sliceRate2D ((m : ℝ) / (L : ℝ)) ((k₂ : ℝ) / (L : ℝ)) ((k₃ : ℝ) / (L : ℝ)) =
      (m : ℝ) * Real.log (m : ℝ) + (k₂ : ℝ) * Real.log (k₂ : ℝ) -
        ((bN : ℝ) * Real.log (bN : ℝ) + (aN : ℝ) * Real.log (aN : ℝ) +
          (dN : ℝ) * Real.log (dN : ℝ) + (dN : ℝ) * Real.log (dN : ℝ) + (k₃ : ℝ) * Real.log (k₃ : ℝ)) := by
    have hbm : (bN : ℝ) = 2 * (m : ℝ) + (k₂ : ℝ) - (L : ℝ) := by
      have : bN = 2 * m + k₂ - L := by dsimp only [bN, zN]; omega
      rw [this, Nat.cast_sub (by omega)]; push_cast; ring
    have ham : (aN : ℝ) = (L : ℝ) - (m : ℝ) - 2 * (k₂ : ℝ) + (k₃ : ℝ) := by
      have hz' : (aN : ℤ) = (L : ℤ) - (m : ℤ) - 2 * (k₂ : ℤ) + (k₃ : ℤ) := by
        dsimp only [aN, zN, dN]; omega
      have hr : (aN : ℝ) = ((L : ℤ) - (m : ℤ) - 2 * (k₂ : ℤ) + (k₃ : ℤ) : ℤ) := by exact_mod_cast hz'
      push_cast at hr; exact hr
    have hdm : (dN : ℝ) = (k₂ : ℝ) - (k₃ : ℝ) := by dsimp only [dN]; rw [Nat.cast_sub (by omega)]
    unfold sliceRate2D
    rw [show 2 * ((m : ℝ) / (L : ℝ)) - 1 + (k₂ : ℝ) / (L : ℝ) = (bN : ℝ) / (L : ℝ) by rw [hbm]; field_simp [hL_pos.ne']; ring,
      show 1 - (m : ℝ) / (L : ℝ) - 2 * ((k₂ : ℝ) / (L : ℝ)) + (k₃ : ℝ) / (L : ℝ) = (aN : ℝ) / (L : ℝ) by rw [ham]; field_simp [hL_pos.ne'],
      show (k₂ : ℝ) / (L : ℝ) - (k₃ : ℝ) / (L : ℝ) = (dN : ℝ) / (L : ℝ) by rw [hdm]; field_simp [hL_pos.ne'],
      Real.log_div hpm.ne' hL_pos.ne', Real.log_div hpb.ne' hL_pos.ne',
      Real.log_div hpa.ne' hL_pos.ne', Real.log_div hpk2.ne' hL_pos.ne',
      Real.log_div hpd.ne' hL_pos.ne', Real.log_div hpk3.ne' hL_pos.ne']
    have hsum : (m : ℝ) + (k₂ : ℝ) = (bN : ℝ) + (aN : ℝ) + 2 * (dN : ℝ) + (k₃ : ℝ) := by
      linarith [hbm, ham, hdm]
    field_simp [hL_pos.ne']; linear_combination -(Real.log (L : ℝ)) * hsum
  rw [hlog_eq, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    he m hpm, he k₂ hpk2, he bN hpb, he aN hpa, he dN hpd, he k₃ hpk3]

lemma sliceRate2D_bounds_in_simplex {m r₂ r₃ : ℝ} (hm0 : 0 < m)
    (hr₃ : 0 < r₃) (hd : 0 < r₂ - r₃) (ha : 0 < 1 - m - 2 * r₂ + r₃) (hb : 0 < 2 * m - 1 + r₂) :
    0 ≤ sliceRate2D m r₂ r₃ ∧ sliceRate2D m r₂ r₃ ≤ 3 := by
  have hz : 0 < 1 - m - r₂ := by linarith
  have hr₂ : 0 < r₂ := by linarith
  have heq : sliceRate2D m r₂ r₃ =
      m * (-((1 - m - r₂) / m * Real.log ((1 - m - r₂) / m) +
        (1 - (1 - m - r₂) / m) * Real.log (1 - (1 - m - r₂) / m))) +
      (1 - m - r₂) * (-((r₂ - r₃) / (1 - m - r₂) * Real.log ((r₂ - r₃) / (1 - m - r₂)) +
        (1 - (r₂ - r₃) / (1 - m - r₂)) * Real.log (1 - (r₂ - r₃) / (1 - m - r₂)))) +
      r₂ * (-(r₃ / r₂ * Real.log (r₃ / r₂) + (1 - r₃ / r₂) * Real.log (1 - r₃ / r₂))) := by
    rw [show 1 - (1 - m - r₂) / m = (2 * m - 1 + r₂) / m by field_simp [hm0.ne']; ring,
      show 1 - (r₂ - r₃) / (1 - m - r₂) = (1 - m - 2 * r₂ + r₃) / (1 - m - r₂) by field_simp [hz.ne']; ring,
      show 1 - r₃ / r₂ = (r₂ - r₃) / r₂ by field_simp [hr₂.ne'],
      Real.log_div hz.ne' hm0.ne', Real.log_div hb.ne' hm0.ne',
      Real.log_div hd.ne' hz.ne', Real.log_div ha.ne' hz.ne',
      Real.log_div hr₃.ne' hr₂.ne', Real.log_div hd.ne' hr₂.ne']
    unfold sliceRate2D; field_simp [hm0.ne', hz.ne', hr₂.ne']; ring
  have h1 := bin_ent_bounds (div_pos hz hm0) ((div_lt_one hm0).mpr (by linarith))
  have h2 := bin_ent_bounds (div_pos hd hz) ((div_lt_one hz).mpr (by linarith))
  have h3 := bin_ent_bounds (div_pos hr₃ hr₂) ((div_lt_one hr₂).mpr (by linarith))
  rw [heq]; constructor <;> nlinarith

end

end CollatzAnalytic.Sharp2DK00K000PhaseTransitionBase

/- APAF Bioinformatics | Sharp2DK00K000PhaseTransitionBase.lean | Approved | 2026-12-23 -/
