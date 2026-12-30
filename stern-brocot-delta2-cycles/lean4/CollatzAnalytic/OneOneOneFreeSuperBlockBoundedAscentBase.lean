/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPeriodicBlockCentreBase
import CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase
import CollatzAnalytic.TwoLogWuPadeKappa9
import CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
import CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase

/-!
# `111`-Free Super-Block Contraction & Bounded-Ascent Staircase Spectrum (`SB #745` Base)

Pure-Mathlib, zero-axiom foundational module covering `W92-C2a` and `W92-C2b` (zero legacy
`#613`/`#614`/`#689` hub imports, zero `MeasureTheory`, zero `Mathlib.NumberTheory.Padics`,
zero `maxHeartbeats` overrides, zero `sorryAx`, zero `Lean.ofReduceBool`;
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`):

1. **High-precision `log₂ 3` certificate:** `176251 / 111202 < log₂ 3 < 125743 / 79335`
   (error `< 7e-11`, `10^18`-scaled arithmetic).
2. **`W92-C2a` (`111`-free exclusion past `SB #622`):** `(110)^k` `2`-adic lock
   (`2 * 8^k ∣ x_0 + 5`), zero-constant contraction `A(x_k) ≤ (2α / 3) A(x_0)`, separator
   bound `c_sep_10 = 2 / log₂(5/4)`, full prefactor `134.549346...`, Wu `κ = 9` coupling
   giving `K_{110} ≥ 18.15 ln S`, `R_sb ≥ 36.30 ln S`, `R(w) ≥ 72.60 ln S` (`> 16.7x` `SB #622`),
   `{10, 110}*` MiM base `1.04555...`, strict-ballot witness `59 → 67 → 76`, and `3x - 1@5` foil.
3. **`W92-C2b` (reconciled bounded-ascent staircase ladder):** exact `gammaBi` cutoff
   `gammaAsc uMax < gammaBi ↔ uMax ≤ 358,872,302` (`358,872,303` exceeds `gammaBi`), plus
   reconciled `uMax = 2..8` growth-base and `rate_1 / rate_2 / rate_4` rational brackets.
-/

namespace CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase

/-! ## 1. High-Precision `log₂ 3` Certificate (`10^18`-Scaled Arithmetic) -/

private lemma sc_le {a b c : ℕ} {x y : ℝ} (_hx : 0 ≤ x) (hx_le : x ≤ (a : ℝ) / 10 ^ 18)
    (hy : 0 ≤ y) (hy_le : y ≤ (b : ℝ) / 10 ^ 18) (hab : a * b ≤ c * 10 ^ 18) :
    x * y ≤ (c : ℝ) / 10 ^ 18 := by
  have hS : (0 : ℝ) < 10 ^ 18 := by norm_num
  have h1 : x * y ≤ ((a : ℝ) * b) / (10 ^ 18 * 10 ^ 18) := by
    simpa only [div_mul_div_comm] using mul_le_mul hx_le hy_le hy (div_nonneg (Nat.cast_nonneg a) hS.le)
  have h2 : (a : ℝ) * b ≤ (c : ℝ) * 10 ^ 18 := by exact_mod_cast hab
  exact h1.trans (by rw [div_le_div_iff₀ (mul_pos hS hS) hS]; nlinarith)

private lemma sc_ge {a b c : ℕ} {x y : ℝ} (ha : (a : ℝ) / 10 ^ 18 ≤ x)
    (hb : (b : ℝ) / 10 ^ 18 ≤ y) (hab : c * 10 ^ 18 ≤ a * b) : (c : ℝ) / 10 ^ 18 ≤ x * y := by
  have hS : (0 : ℝ) < 10 ^ 18 := by norm_num
  have h1 : ((a : ℝ) * b) / (10 ^ 18 * 10 ^ 18) ≤ x * y := by
    simpa only [div_mul_div_comm] using mul_le_mul ha hb (div_nonneg (Nat.cast_nonneg b) hS.le)
      (le_trans (div_nonneg (Nat.cast_nonneg a) hS.le) ha)
  have h2 : (c : ℝ) * 10 ^ 18 ≤ (a : ℝ) * b := by exact_mod_cast hab
  exact (show (c : ℝ) / 10 ^ 18 ≤ ((a : ℝ) * b) / (10 ^ 18 * 10 ^ 18) by
    rw [div_le_div_iff₀ hS (mul_pos hS hS)]; nlinarith).trans h1

private lemma ratio_485_1054_bounds_aux (r a b : ℝ)
    (hr : r = (2 : ℝ) ^ 19 / 3 ^ 12) (ha : a = r ^ 25 * ((2 : ℝ) ^ 10 / 3 ^ 6))
    (hb : b = a ^ 2 * ((2 : ℝ) ^ 84 / 3 ^ 53)) :
    (1001022761796411727 : ℝ) / 10 ^ 18 ≤ a ∧ a ≤ (1001022761796411783 : ℝ) / 10 ^ 18 ∧
    (999956346842238087 : ℝ) / 10 ^ 18 ≤ b ∧ b ≤ (999956346842238202 : ℝ) / 10 ^ 18 := by
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have rl : (986540368545144239 : ℝ) / 10 ^ 18 ≤ r := by rw [hr]; norm_num
  have rh : r ≤ (986540368545144240 : ℝ) / 10 ^ 18 := by rw [hr]; norm_num
  have r2l : (973261898769189020 : ℝ) / 10 ^ 18 ≤ r ^ 2 := by rw [sq]; exact sc_ge rl rl (by norm_num)
  have r4l : (947238723595807135 : ℝ) / 10 ^ 18 ≤ r ^ 4 := by rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]; exact sc_ge r2l r2l (by norm_num)
  have r8l : (897261199479413908 : ℝ) / 10 ^ 18 ≤ r ^ 8 := by rw [show r ^ 8 = r ^ 4 * r ^ 4 by ring]; exact sc_ge r4l r4l (by norm_num)
  have r16l : (805077660091236597 : ℝ) / 10 ^ 18 ≤ r ^ 16 := by rw [show r ^ 16 = r ^ 8 * r ^ 8 by ring]; exact sc_ge r8l r8l (by norm_num)
  have r24l : (722364946967542825 : ℝ) / 10 ^ 18 ≤ r ^ 24 := by rw [show r ^ 24 = r ^ 16 * r ^ 8 by ring]; exact sc_ge r16l r8l (by norm_num)
  have r25l : (712642181005453271 : ℝ) / 10 ^ 18 ≤ r ^ 25 := by rw [show r ^ 25 = r ^ 24 * r by ring]; exact sc_ge r24l rl (by norm_num)
  have r2h : r ^ 2 ≤ (973261898769189023 : ℝ) / 10 ^ 18 := by rw [sq]; exact sc_le hr0 rh hr0 rh (by norm_num)
  have r4h : r ^ 4 ≤ (947238723595807142 : ℝ) / 10 ^ 18 := by rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]; exact sc_le (pow_nonneg hr0 2) r2h (pow_nonneg hr0 2) r2h (by norm_num)
  have r8h : r ^ 8 ≤ (897261199479413923 : ℝ) / 10 ^ 18 := by rw [show r ^ 8 = r ^ 4 * r ^ 4 by ring]; exact sc_le (pow_nonneg hr0 4) r4h (pow_nonneg hr0 4) r4h (by norm_num)
  have r16h : r ^ 16 ≤ (805077660091236624 : ℝ) / 10 ^ 18 := by rw [show r ^ 16 = r ^ 8 * r ^ 8 by ring]; exact sc_le (pow_nonneg hr0 8) r8h (pow_nonneg hr0 8) r8h (by norm_num)
  have r24h : r ^ 24 ≤ (722364946967542862 : ℝ) / 10 ^ 18 := by rw [show r ^ 24 = r ^ 16 * r ^ 8 by ring]; exact sc_le (pow_nonneg hr0 16) r16h (pow_nonneg hr0 8) r8h (by norm_num)
  have r25h : r ^ 25 ≤ (712642181005453310 : ℝ) / 10 ^ 18 := by rw [show r ^ 25 = r ^ 24 * r by ring]; exact sc_le (pow_nonneg hr0 24) r24h hr0 rh (by norm_num)
  have al : (1001022761796411727 : ℝ) / 10 ^ 18 ≤ a := by
    rw [ha]; exact sc_ge r25l (by norm_num : (1404663923182441700 : ℝ) / 10 ^ 18 ≤ (2 : ℝ) ^ 10 / 3 ^ 6) (by norm_num)
  have ah : a ≤ (1001022761796411783 : ℝ) / 10 ^ 18 := by
    rw [ha]; exact sc_le (pow_nonneg hr0 25) r25h (by norm_num) (by norm_num : (2 : ℝ) ^ 10 / 3 ^ 6 ≤ (1404663923182441701 : ℝ) / 10 ^ 18) (by norm_num)
  have ha0 : 0 ≤ a := le_trans (by norm_num) al
  have a2l : (1002046569634515653 : ℝ) / 10 ^ 18 ≤ a ^ 2 := by rw [sq]; exact sc_ge al al (by norm_num)
  have a2h : a ^ 2 ≤ (1002046569634515766 : ℝ) / 10 ^ 18 := by rw [sq]; exact sc_le ha0 ah ha0 ah (by norm_num)
  have bl : (999956346842238087 : ℝ) / 10 ^ 18 ≤ b := by
    rw [hb]; exact sc_ge a2l (by norm_num : (997914046257311226 : ℝ) / 10 ^ 18 ≤ (2 : ℝ) ^ 84 / 3 ^ 53) (by norm_num)
  have bh : b ≤ (999956346842238202 : ℝ) / 10 ^ 18 := by
    rw [hb]; exact sc_le (pow_nonneg ha0 2) a2h (by norm_num) (by norm_num : (2 : ℝ) ^ 84 / 3 ^ 53 ≤ (997914046257311227 : ℝ) / 10 ^ 18) (by norm_num)
  exact ⟨al, ah, bl, bh⟩

private lemma a7_b164_lt_one_aux (a b : ℝ)
    (ha0 : 0 ≤ a) (ah : a ≤ (1001022761796411783 : ℝ) / 10 ^ 18)
    (hb0 : 0 ≤ b) (bh : b ≤ (999956346842238202 : ℝ) / 10 ^ 18) : a ^ 7 * (b ^ 4) ^ 41 < 1 := by
  have a2h : a ^ 2 ≤ (1002046569634515766 : ℝ) / 10 ^ 18 := by rw [sq]; exact sc_le ha0 ah ha0 ah (by norm_num)
  have a4h : a ^ 4 ≤ (1004097327716300454 : ℝ) / 10 ^ 18 := by rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring]; exact sc_le (pow_nonneg ha0 2) a2h (pow_nonneg ha0 2) a2h (by norm_num)
  have a5h : a ^ 5 ≤ (1005124280102967849 : ℝ) / 10 ^ 18 := by rw [show a ^ 5 = a ^ 4 * a by ring]; exact sc_le (pow_nonneg ha0 4) a4h ha0 ah (by norm_num)
  have a7h : a ^ 7 ≤ (1007181336933541103 : ℝ) / 10 ^ 18 := by rw [show a ^ 7 = a ^ 5 * a ^ 2 by ring]; exact sc_le (pow_nonneg ha0 5) a5h (pow_nonneg ha0 2) a2h (by norm_num)
  have b2h : b ^ 2 ≤ (999912695590074587 : ℝ) / 10 ^ 18 := by rw [sq]; exact sc_le hb0 bh hb0 bh (by norm_num)
  have b4h : b ^ 4 ≤ (999825398802209167 : ℝ) / 10 ^ 18 := by rw [show b ^ 4 = b ^ 2 * b ^ 2 by ring]; exact sc_le (pow_nonneg hb0 2) b2h (pow_nonneg hb0 2) b2h (by norm_num)
  set c := b ^ 4; have hc0 : 0 ≤ c := pow_nonneg hb0 4
  have c2h : c ^ 2 ≤ (999650828089996604 : ℝ) / 10 ^ 18 := by rw [sq]; exact sc_le hc0 b4h hc0 b4h (by norm_num)
  have c4h : c ^ 4 ≤ (999301778101015944 : ℝ) / 10 ^ 18 := by rw [show c ^ 4 = c ^ 2 * c ^ 2 by ring]; exact sc_le (pow_nonneg hc0 2) c2h (pow_nonneg hc0 2) c2h (by norm_num)
  have c8h : c ^ 8 ≤ (998604043715852109 : ℝ) / 10 ^ 18 := by rw [show c ^ 8 = c ^ 4 * c ^ 4 by ring]; exact sc_le (pow_nonneg hc0 4) c4h (pow_nonneg hc0 4) c4h (by norm_num)
  have c16h : c ^ 16 ≤ (997210036125651470 : ℝ) / 10 ^ 18 := by rw [show c ^ 16 = c ^ 8 * c ^ 8 by ring]; exact sc_le (pow_nonneg hc0 8) c8h (pow_nonneg hc0 8) c8h (by norm_num)
  have c32h : c ^ 32 ≤ (994427856149723110 : ℝ) / 10 ^ 18 := by rw [show c ^ 32 = c ^ 16 * c ^ 16 by ring]; exact sc_le (pow_nonneg hc0 16) c16h (pow_nonneg hc0 16) c16h (by norm_num)
  have c40h : c ^ 40 ≤ (993039678334799190 : ℝ) / 10 ^ 18 := by rw [show c ^ 40 = c ^ 32 * c ^ 8 by rw [← pow_add]]; exact sc_le (pow_nonneg hc0 32) c32h (pow_nonneg hc0 8) c8h (by norm_num)
  have c41h : c ^ 41 ≤ (992866292417508111 : ℝ) / 10 ^ 18 := by rw [show c ^ 41 = c ^ 40 * c by rw [← pow_succ]]; exact sc_le (pow_nonneg hc0 40) c40h hc0 b4h (by norm_num)
  have hfin : a ^ 7 * c ^ 41 ≤ (999996399793313983 : ℝ) / 10 ^ 18 :=
    sc_le (pow_nonneg ha0 7) a7h (pow_nonneg hc0 41) c41h (by norm_num)
  exact hfin.trans_lt (by norm_num)

private lemma one_lt_a5_b117_aux (a b : ℝ)
    (al : (1001022761796411727 : ℝ) / 10 ^ 18 ≤ a)
    (bl : (999956346842238087 : ℝ) / 10 ^ 18 ≤ b) : 1 < a ^ 5 * (b ^ 9) ^ 13 := by
  have a2l : (1002046569634515653 : ℝ) / 10 ^ 18 ≤ a ^ 2 := by rw [sq]; exact sc_ge al al (by norm_num)
  have a4l : (1004097327716300227 : ℝ) / 10 ^ 18 ≤ a ^ 4 := by rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring]; exact sc_ge a2l a2l (by norm_num)
  have a5l : (1005124280102967564 : ℝ) / 10 ^ 18 ≤ a ^ 5 := by rw [show a ^ 5 = a ^ 4 * a by ring]; exact sc_ge a4l al (by norm_num)
  have b2l : (999912695590074356 : ℝ) / 10 ^ 18 ≤ b ^ 2 := by rw [sq]; exact sc_ge bl bl (by norm_num)
  have b4l : (999825398802208704 : ℝ) / 10 ^ 18 ≤ b ^ 4 := by rw [show b ^ 4 = b ^ 2 * b ^ 2 by ring]; exact sc_ge b2l b2l (by norm_num)
  have b8l : (999650828089995678 : ℝ) / 10 ^ 18 ≤ b ^ 8 := by rw [show b ^ 8 = b ^ 4 * b ^ 4 by ring]; exact sc_ge b4l b4l (by norm_num)
  have b9l : (999607190174690238 : ℝ) / 10 ^ 18 ≤ b ^ 9 := by rw [show b ^ 9 = b ^ 8 * b by rw [← pow_succ]]; exact sc_ge b8l bl (by norm_num)
  set c := b ^ 9
  have c2l : (999214534648939335 : ℝ) / 10 ^ 18 ≤ c ^ 2 := by rw [sq]; exact sc_ge b9l b9l (by norm_num)
  have c4l : (998429686253696386 : ℝ) / 10 ^ 18 ≤ c ^ 4 := by rw [show c ^ 4 = c ^ 2 * c ^ 2 by ring]; exact sc_ge c2l c2l (by norm_num)
  have c8l : (996861838392654602 : ℝ) / 10 ^ 18 ≤ c ^ 8 := by rw [show c ^ 8 = c ^ 4 * c ^ 4 by ring]; exact sc_ge c4l c4l (by norm_num)
  have c12l : (995296452544661124 : ℝ) / 10 ^ 18 ≤ c ^ 12 := by rw [show c ^ 12 = c ^ 8 * c ^ 4 by rw [← pow_add]]; exact sc_ge c8l c4l (by norm_num)
  have c13l : (994905490319005629 : ℝ) / 10 ^ 18 ≤ c ^ 13 := by rw [show c ^ 13 = c ^ 12 * c by rw [← pow_succ]]; exact sc_ge c12l b9l (by norm_num)
  have hfin : (1000003664727380497 : ℝ) / 10 ^ 18 ≤ a ^ 5 * c ^ 13 :=
    sc_ge a5l c13l (by norm_num)
  exact lt_of_lt_of_le (by norm_num) hfin

/-- **High-Precision `log₂ 3` Certificate (`0` Axioms, error `< 7e-11`).** -/
theorem log2_3_high_precision_bounds :
    (176251 / 111202 : ℝ) < Real.log 3 / Real.log 2 ∧
    Real.log 3 / Real.log 2 < (125743 / 79335 : ℝ) := by
  obtain ⟨r, hr⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ 19 / 3 ^ 12 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ x : ℝ, x = r ^ 25 * ((2 : ℝ) ^ 10 / 3 ^ 6) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ x : ℝ, x = a ^ 2 * ((2 : ℝ) ^ 84 / 3 ^ 53) := ⟨_, rfl⟩
  obtain ⟨al, ah, bl, bh⟩ := ratio_485_1054_bounds_aux r a b hr ha hb
  have hr_pos : 0 < r := by rw [hr]; positivity
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) al
  have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num) bl
  have hlog_a : Real.log a = 485 * Real.log 2 - 306 * Real.log 3 := by
    rw [ha, Real.log_mul (pow_ne_zero _ hr_pos.ne') (by positivity),
      Real.log_pow, hr, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog_b : Real.log b = 1054 * Real.log 2 - 665 * Real.log 3 := by
    rw [hb, Real.log_mul (pow_ne_zero _ ha_pos.ne') (by positivity),
      Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, hlog_a]; push_cast; ring
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (176251 : ℝ) * Real.log 2 < 111202 * Real.log 3 := by
    have hl := Real.log_lt_log (mul_pos (pow_pos ha_pos 7) (pow_pos (pow_pos hb_pos 4) 41))
      (a7_b164_lt_one_aux a b ha_pos.le ah hb_pos.le bh)
    rw [Real.log_mul (pow_ne_zero 7 ha_pos.ne') (pow_ne_zero 41 (pow_ne_zero 4 hb_pos.ne')),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_one, hlog_a, hlog_b] at hl
    push_cast at hl; linarith
  have h2 : (79335 : ℝ) * Real.log 3 < 125743 * Real.log 2 := by
    have hl := Real.log_lt_log zero_lt_one (one_lt_a5_b117_aux a b al bl)
    rw [Real.log_mul (pow_ne_zero 5 ha_pos.ne') (pow_ne_zero 13 (pow_ne_zero 9 hb_pos.ne')),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_one, hlog_a, hlog_b] at hl
    push_cast at hl; linarith
  exact ⟨(div_lt_div_iff₀ (by norm_num) hl2).mpr (by linarith), (div_lt_div_iff₀ hl2 (by norm_num)).mpr (by linarith)⟩

/-! ## 2. `W92-C2a`: `111`-Free `(110)^k` Super-Block Lock Past `SB #622` -/

/-- Super-block growth base `γ_{110} = 2 * log₂ 3 / 3 ≈ 1.056641667`. -/
noncomputable def gamma110 : ℝ := 2 * (Real.log 3 / Real.log 2) / 3

/-- Separator constant `c_sep_10 = 2 / log₂(5/4) ≈ 6.212567439`. -/
noncomputable def cSep10 : ℝ := 2 / (Real.log (5 / 4) / Real.log 2)

/-- Full prefactor `(1 + c_sep_10) * γ_{110} / (γ_{110} - 1) ≈ 134.549346214`. -/
noncomputable def fullPrefactor111Free : ℝ := (1 + cSep10) * (gamma110 / (gamma110 - 1))

/-- Symmetric `{10, 110}*` MiM base `exp(log γ_{110} * log(2/α) / log(4/3)) ≈ 1.045550937`. -/
noncomputable def gamma110_10_mim : ℝ :=
  Real.exp (Real.log gamma110 * Real.log (2 / (Real.log 3 / Real.log 2)) / Real.log (4 / 3))

/-- **Exact `(110)^k` `2`-Adic Lock & Zero-Constant Altitude Contraction (`W92-C2a`).** -/
theorem superblock_110_iter_2adic_lock {k : ℕ} {x0 xk : ℤ}
    (hx0 : 1 ≤ x0) (hstep : (8 : ℤ) ^ k * xk = (9 : ℤ) ^ k * x0 + 5 * ((9 : ℤ) ^ k - (8 : ℤ) ^ k)) :
    (8 : ℤ) ^ k * (xk + 5) = (9 : ℤ) ^ k * (x0 + 5) ∧
    ((8 : ℤ) ^ k) ∣ (x0 + 5) ∧
    (Odd xk → 2 * (8 : ℤ) ^ k ∣ (x0 + 5)) ∧
    (3 * (k : ℝ) ≤ Real.log ((x0 : ℝ) + 5) / Real.log 2) ∧
    Real.log ((xk : ℝ) + 5) / Real.log 2 ≤ gamma110 * (Real.log ((x0 : ℝ) + 5) / Real.log 2) := by
  have heq : (8 : ℤ) ^ k * (xk + 5) = (9 : ℤ) ^ k * (x0 + 5) := by linarith
  have hcop89 : IsCoprime ((8 : ℤ) ^ k) ((9 : ℤ) ^ k) :=
    (show IsCoprime (8 : ℤ) (9 : ℤ) from ⟨-1, 1, by norm_num⟩).pow
  have hdvd8 : ((8 : ℤ) ^ k) ∣ (x0 + 5) := hcop89.dvd_of_dvd_mul_left ⟨xk + 5, by linarith⟩
  have hdvd28 : Odd xk → 2 * (8 : ℤ) ^ k ∣ (x0 + 5) := fun ⟨t, ht⟩ => by
    have h9odd : ((9 : ℤ) ^ k) % 2 = 1 := by
      have hgen : ∀ n : ℕ, (9 : ℤ) ^ n % 2 = 1 := fun n => by
        induction n with | zero => norm_num | succ _ ih => rw [pow_succ']; omega
      exact hgen k
    have hcop2 : IsCoprime (2 : ℤ) ((9 : ℤ) ^ k) :=
      ⟨-((9 : ℤ) ^ k / 2), 1, by
        have h := Int.mul_ediv_add_emod ((9 : ℤ) ^ k) 2; rw [h9odd] at h; linarith⟩
    exact (hcop2.mul_left hcop89).dvd_of_dvd_mul_left ⟨t + 3, by rw [ht] at heq; linarith⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3k : 3 * (k : ℝ) ≤ Real.log ((x0 : ℝ) + 5) / Real.log 2 := by
    have h8le : (8 : ℝ) ^ k ≤ (x0 : ℝ) + 5 := by
      have hz : (((8 : ℤ) ^ k : ℤ) : ℝ) ≤ ((x0 + 5 : ℤ) : ℝ) :=
        Int.cast_le.mpr (Int.le_of_dvd (by omega) hdvd8)
      simpa only [Int.cast_pow, Int.cast_ofNat, Int.cast_add] using hz
    have hR : (2 : ℝ) ^ (3 * k) ≤ (x0 : ℝ) + 5 := by rwa [pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num]
    have hl := Real.log_le_log (by positivity) hR; rw [Real.log_pow] at hl
    have : ((3 * k : ℕ) : ℝ) * Real.log 2 = 3 * (k : ℝ) * Real.log 2 := by push_cast; ring
    exact (le_div_iff₀ hl2).mpr (by linarith)
  have halt : Real.log ((xk : ℝ) + 5) / Real.log 2 ≤ gamma110 * (Real.log ((x0 : ℝ) + 5) / Real.log 2) := by
    have heqR : (8 : ℝ) ^ k * ((xk : ℝ) + 5) = (9 : ℝ) ^ k * ((x0 : ℝ) + 5) := by exact_mod_cast heq
    have hxk5_pos : 0 < (xk : ℝ) + 5 :=
      pos_of_mul_pos_right (heqR ▸ (by positivity : (0 : ℝ) < (9 : ℝ) ^ k * ((x0 : ℝ) + 5))) (by positivity)
    have hl := congrArg Real.log heqR
    rw [Real.log_mul (by positivity) hxk5_pos.ne', Real.log_mul (by positivity) (by positivity),
      show (8 : ℝ) ^ k = (2 : ℝ) ^ (3 * k) by rw [pow_mul]; norm_num,
      show (9 : ℝ) ^ k = (3 : ℝ) ^ (2 * k) by rw [pow_mul]; norm_num,
      Real.log_pow, Real.log_pow] at hl
    have hlog_eq : Real.log ((xk : ℝ) + 5) / Real.log 2 =
        Real.log ((x0 : ℝ) + 5) / Real.log 2 + (k : ℝ) * (2 * (Real.log 3 / Real.log 2) - 3) := by
      field_simp [hl2.ne']; push_cast at hl; linarith
    rw [hlog_eq]; unfold gamma110; nlinarith [log2_3_high_precision_bounds.1]
  exact ⟨heq, hdvd8, hdvd28, h3k, halt⟩

/-- **Exact Separator Contraction Bounds (`10^r` with `r ≥ 1`, `110^r` with `r ≥ 2`, `x ≥ 5`).** -/
theorem separator_10r_and_110r_contraction_bounds {x x' : ℤ} {r : ℕ} (hx : 5 ≤ x) (hx' : 1 ≤ x') :
    (1 ≤ r → (2 : ℤ) ^ (r + 1) * x' = 3 * x + 1 →
      (x' : ℝ) ≤ (4 / 5 : ℝ) ^ r * (x : ℝ) ∧
      ((r + 1 : ℕ) : ℝ) ≤ cSep10 * (Real.log (x : ℝ) / Real.log 2 - Real.log (x' : ℝ) / Real.log 2)) ∧
    (2 ≤ r → (2 : ℤ) ^ (r + 2) * x' = 9 * x + 5 →
      (x' : ℝ) ≤ (4 / 5 : ℝ) ^ r * (x : ℝ) ∧
      ((r + 2 : ℕ) : ℝ) ≤ cSep10 * (Real.log (x : ℝ) / Real.log 2 - Real.log (x' : ℝ) / Real.log 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog54_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hdrop : ∀ (k : ℕ), (x' : ℝ) ≤ (4 / 5 : ℝ) ^ r * (x : ℝ) → (k : ℝ) ≤ 2 * (r : ℝ) →
      (k : ℝ) ≤ cSep10 * (Real.log (x : ℝ) / Real.log 2 - Real.log (x' : ℝ) / Real.log 2) := fun k hle hkr => by
    have hx_ne : (x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < x')) hle
    rw [Real.log_mul (by positivity) hx_ne, Real.log_pow,
      show Real.log (4 / 5 : ℝ) = -Real.log (5 / 4) by rw [← Real.log_inv]; norm_num] at hl
    have hr_bd : (r : ℝ) * (Real.log (5 / 4) / Real.log 2) ≤
        Real.log (x : ℝ) / Real.log 2 - Real.log (x' : ℝ) / Real.log 2 := by
      rw [← sub_div, le_div_iff₀ hl2]
      have heq : (r : ℝ) * (Real.log (5 / 4) / Real.log 2) * Real.log 2 = (r : ℝ) * Real.log (5 / 4) := by
        field_simp [hl2.ne']
      rw [heq]; linarith
    have hc_mul : cSep10 * (Real.log (5 / 4) / Real.log 2) = 2 := by unfold cSep10; field_simp [hlog54_pos.ne', hl2.ne']
    have h2r : 2 * (r : ℝ) = cSep10 * ((r : ℝ) * (Real.log (5 / 4) / Real.log 2)) := by
      calc 2 * (r : ℝ) = (cSep10 * (Real.log (5 / 4) / Real.log 2)) * (r : ℝ) := by rw [hc_mul]
        _ = cSep10 * ((r : ℝ) * (Real.log (5 / 4) / Real.log 2)) := by ring
    exact hkr.trans (h2r.symm ▸ mul_le_mul_of_nonneg_left hr_bd (by unfold cSep10; positivity))
  have hxR : (5 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  constructor
  · intro hr hst
    have hpow : (2 : ℝ) ^ (r + 1) * (x' : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast hst
    have hp : (2 : ℝ) ^ (r + 1) = 4 * (2 : ℝ) ^ (r - 1) := by
      rw [show r + 1 = 2 + (r - 1) by omega, pow_add]; norm_num
    rw [hp] at hpow
    have h1 : (x' : ℝ) ≤ (4 / 5 : ℝ) * (1 / 2 : ℝ) ^ (r - 1) * (x : ℝ) := by
      rw [one_div, inv_pow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (r - 1)).ne']; linarith
    have hle : (x' : ℝ) ≤ (4 / 5 : ℝ) ^ r * (x : ℝ) := h1.trans (by
      have hm := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5) (r - 1)) (by norm_num : (0 : ℝ) ≤ 4 / 5)
      rw [← pow_succ', show r - 1 + 1 = r by omega] at hm; exact mul_le_mul_of_nonneg_right hm (by positivity))
    exact ⟨hle, hdrop (r + 1) hle (by exact_mod_cast (by omega : r + 1 ≤ 2 * r))⟩
  · intro hr hst
    have hpow : (2 : ℝ) ^ (r + 2) * (x' : ℝ) = 9 * (x : ℝ) + 5 := by exact_mod_cast hst
    have hp : (2 : ℝ) ^ (r + 2) = 16 * (2 : ℝ) ^ (r - 2) := by
      rw [show r + 2 = 4 + (r - 2) by omega, pow_add]; norm_num
    rw [hp] at hpow
    have h1 : (x' : ℝ) ≤ (5 / 8 : ℝ) * (1 / 2 : ℝ) ^ (r - 2) * (x : ℝ) := by
      rw [one_div, inv_pow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (r - 2)).ne']; linarith
    have hle : (x' : ℝ) ≤ (4 / 5 : ℝ) ^ r * (x : ℝ) := h1.trans (by
      have hm := mul_le_mul (by norm_num : (5 / 8 : ℝ) ≤ (4 / 5 : ℝ) ^ 2)
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5) (r - 2)) (by positivity) (by positivity)
      rw [← pow_add, show 2 + (r - 2) = r by omega] at hm; exact mul_le_mul_of_nonneg_right hm (by positivity))
    exact ⟨hle, hdrop (r + 2) hle (by exact_mod_cast (by omega : r + 2 ≤ 2 * r))⟩

private lemma log_lt_of_sum_exp {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (n : ℕ)
    (h : x < ∑ i ∈ Finset.range n, y ^ i / (Nat.factorial i : ℝ)) : Real.log x < y := by
  have hl := Real.log_lt_log hx (h.trans_le (Real.sum_le_exp_of_nonneg hy n))
  rwa [Real.log_exp] at hl

private lemma lt_log_of_exp_bound {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 0 < n)
    (h : (∑ i ∈ Finset.range n, x ^ i / (Nat.factorial i : ℝ)) +
      x ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) < y) : x < Real.log y := by
  have hb := Real.exp_bound (x := x) (n := n) (by rwa [abs_of_nonneg hx]) hn
  rw [abs_of_nonneg hx] at hb
  have hl := Real.log_lt_log (Real.exp_pos x) (by linarith [(abs_le.mp hb).2] : Real.exp x < y)
  rwa [Real.log_exp] at hl

private lemma inv_log_bracket {x : ℝ} (gLo gHi rLo rHi : ℝ)
    (hx_lo : gLo < x) (hx_hi : x < gHi) (h1 : 1 < gLo)
    (hrLo_pos : 0 < rLo) (hrHi_pos : 0 < rHi) (hinvHi : 1 / rHi ≤ 1)
    (h_up : gHi < ∑ i ∈ Finset.range 6, (1 / rLo) ^ i / (Nat.factorial i : ℝ))
    (h_dn : (∑ i ∈ Finset.range 6, (1 / rHi) ^ i / (Nat.factorial i : ℝ)) +
      (1 / rHi) ^ 6 * ((7 : ℝ) / ((Nat.factorial 6 : ℝ) * (6 : ℝ))) < gLo) :
    rLo < 1 / Real.log x ∧ 1 / Real.log x < rHi := by
  have hlog_pos : 0 < Real.log x := Real.log_pos (h1.trans hx_lo)
  have hlt : Real.log x < 1 / rLo :=
    log_lt_of_sum_exp (by linarith) (by positivity) 6 (hx_hi.trans h_up)
  have hgt : 1 / rHi < Real.log x :=
    lt_log_of_exp_bound (by positivity) hinvHi 6 (by decide) (h_dn.trans hx_lo)
  exact ⟨(lt_div_iff₀ hlog_pos).mpr (by nlinarith [div_mul_cancel₀ (1 : ℝ) hrLo_pos.ne']),
    (div_lt_iff₀ hlog_pos).mpr (by nlinarith [div_mul_cancel₀ (1 : ℝ) hrHi_pos.ne'])⟩

/-- Exact bracket certificate for `gamma110`, `cSep10`, `fullPrefactor111Free`,
`gamma110_10_mim`, and the `> 16.7x` improvement over `SB #622` (`gammaBi`). -/
theorem oneOneOneFree_constants_beat_sb622 :
    (105664 / 100000 : ℝ) < gamma110 ∧ gamma110 < (105665 / 100000 : ℝ) ∧
    (621 / 100 : ℝ) < cSep10 ∧ cSep10 < (622 / 100 : ℝ) ∧
    (1865 / 100 : ℝ) < gamma110 / (gamma110 - 1) ∧ gamma110 / (gamma110 - 1) < (1866 / 100 : ℝ) ∧
    (1344 / 10 : ℝ) < fullPrefactor111Free ∧ fullPrefactor111Free < (1348 / 10 : ℝ) ∧
    (1815 / 100 : ℝ) < 1 / Real.log gamma110 ∧ (3630 / 100 : ℝ) < 2 / Real.log gamma110 ∧
    (7260 / 100 : ℝ) < 4 / Real.log gamma110 ∧ 2 / Real.log gammaBi < (4343 / 1000 : ℝ) ∧
    (167 / 10 : ℝ) * (2 / Real.log gammaBi) < 4 / Real.log gamma110 ∧
    (224 / 10 : ℝ) < 1 / Real.log gamma110_10_mim := by
  have ⟨hα_lo, hα_hi⟩ := log2_3_high_precision_bounds
  have hg_lo : (10566416 / 10000000 : ℝ) < gamma110 := by unfold gamma110; linarith
  have hg_hi : gamma110 < (10566417 / 10000000 : ℝ) := by unfold gamma110; linarith
  have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
  have hlog54_lo : (223 / 1000 : ℝ) < Real.log (5 / 4) :=
    lt_log_of_exp_bound (by norm_num) (by norm_num) 4 (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hlog54_hi : Real.log (5 / 4) < (2232 / 10000 : ℝ) :=
    log_lt_of_sum_exp (by norm_num) (by norm_num) 5 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hq_hi : Real.log (5 / 4) / Real.log 2 < 2 / (621 / 100 : ℝ) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hq_lo : 2 / (622 / 100 : ℝ) < Real.log (5 / 4) / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hcsep_lo : (621 / 100 : ℝ) < cSep10 := by
    unfold cSep10; rw [lt_div_iff₀ (div_pos (by linarith) (by linarith))]; linarith [hq_hi]
  have hcsep_hi : cSep10 < (622 / 100 : ℝ) := by
    unfold cSep10; rw [div_lt_iff₀ (div_pos (by linarith) (by linarith))]; linarith [hq_lo]
  have hsf_lo : (1865 / 100 : ℝ) < gamma110 / (gamma110 - 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hsf_hi : gamma110 / (gamma110 - 1) < (1866 / 100 : ℝ) := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hlog_g110_pos : 0 < Real.log gamma110 := Real.log_pos (by linarith)
  have hlog_g110_lt : Real.log gamma110 < 1 / (1815 / 100 : ℝ) :=
    log_lt_of_sum_exp (by linarith) (by norm_num) 5 (by
      have hval : (10566417 / 10000000 : ℝ) < ∑ i ∈ Finset.range 5, (1 / (1815 / 100 : ℝ)) ^ i / (Nat.factorial i : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith)
  have hr1 : (1815 / 100 : ℝ) < 1 / Real.log gamma110 := by
    rw [lt_div_iff₀ hlog_g110_pos]; nlinarith [hlog_g110_lt]
  have hgb_lo : (158496 / 100000 : ℝ) < gammaBi := by
    have hsq := gammaBi_sq_eq; have hnn : 0 ≤ gammaBi := Real.sqrt_nonneg _
    unfold epsRunBi at hsq; nlinarith [hsq, hα_lo, hnn]
  have hlog_gb_gt : (2 / (4343 / 1000 : ℝ)) < Real.log gammaBi :=
    lt_log_of_exp_bound (by norm_num) (by norm_num) 6 (by decide) (by
      have : (∑ i ∈ Finset.range 6, (2 / (4343 / 1000 : ℝ)) ^ i / (Nat.factorial i : ℝ)) +
          (2 / (4343 / 1000 : ℝ)) ^ 6 * ((7 : ℝ) / ((Nat.factorial 6 : ℝ) * (6 : ℝ))) < 158496 / 100000 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith)
  have hsb_hi : 2 / Real.log gammaBi < (4343 / 1000 : ℝ) := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hlog_43_gt : (2876 / 10000 : ℝ) < Real.log (4 / 3) :=
    lt_log_of_exp_bound (by norm_num) (by norm_num) 5 (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hlog_2a_lt : Real.log (2 / (Real.log 3 / Real.log 2)) < (2327 / 10000 : ℝ) :=
    log_lt_of_sum_exp (by positivity) (by norm_num) 5 (by
      have h1 : 2 / (Real.log 3 / Real.log 2) < 12619 / 10000 := by rw [div_lt_iff₀ (by linarith)]; linarith
      have h2 : (12619 / 10000 : ℝ) < ∑ i ∈ Finset.range 5, (2327 / 10000 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith)
  have hlog_mim_pos : 0 < Real.log gamma110_10_mim := by
    unfold gamma110_10_mim; rw [Real.log_exp]
    have : 0 < Real.log (2 / (Real.log 3 / Real.log 2)) := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
    positivity
  have hlog_mim_lt : Real.log gamma110_10_mim < 1 / (224 / 10 : ℝ) := by
    unfold gamma110_10_mim; rw [Real.log_exp, div_lt_iff₀ (by linarith)]; nlinarith
  have hr2 : (3630 / 100 : ℝ) < 2 / Real.log gamma110 := by
    rw [show 2 / Real.log gamma110 = 2 * (1 / Real.log gamma110) by ring]; linarith
  have hr4 : (7260 / 100 : ℝ) < 4 / Real.log gamma110 := by
    rw [show 4 / Real.log gamma110 = 4 * (1 / Real.log gamma110) by ring]; linarith
  exact ⟨by linarith, by linarith, hcsep_lo, hcsep_hi, hsf_lo, hsf_hi,
    by unfold fullPrefactor111Free; nlinarith, by unfold fullPrefactor111Free; nlinarith,
    hr1, hr2, hr4, hsb_hi, by linarith, by rw [lt_div_iff₀ hlog_mim_pos]; linarith⟩

/-- **Unconditional `111`-Free Super-Block & Alternating-Run Lower Bound Past `SB #622` (`W92-C2a`).** -/
theorem oneOneOneFree_110_superblock_altRun_lower_bound_past_sb622
    {S K110 R_sb Rw : ℕ} {A0 : ℝ} (hS : 1 ≤ S) (hA0 : 0 < A0)
    (hperiod : (S : ℝ) ≤ fullPrefactor111Free * (gamma110 ^ K110 - 1) * A0)
    (hRsb : R_sb = 2 * K110) (hRw : 4 * K110 ≤ Rw) :
    (1815 / 100 : ℝ) * Real.log ((S : ℝ) / (fullPrefactor111Free * A0)) ≤ (K110 : ℝ) ∧
    (3630 / 100 : ℝ) * Real.log ((S : ℝ) / (fullPrefactor111Free * A0)) ≤ (R_sb : ℝ) ∧
    (7260 / 100 : ℝ) * Real.log ((S : ℝ) / (fullPrefactor111Free * A0)) ≤ (Rw : ℝ) ∧
    (167 / 10 : ℝ) * (2 / Real.log gammaBi) < 4 / Real.log gamma110 := by
  have hc := oneOneOneFree_constants_beat_sb622
  have hpf_pos : 0 < fullPrefactor111Free := by linarith [hc.2.2.2.2.2.2.1]
  have hlog_g_pos : 0 < Real.log gamma110 := Real.log_pos (by linarith [hc.1])
  have hpow : (S : ℝ) / (fullPrefactor111Free * A0) ≤ gamma110 ^ K110 := by
    rw [div_le_iff₀ (mul_pos hpf_pos hA0)]; nlinarith
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hK_real : Real.log ((S : ℝ) / (fullPrefactor111Free * A0)) / Real.log gamma110 ≤ (K110 : ℝ) :=
    (div_le_iff₀ hlog_g_pos).mpr (by
      have h := Real.log_le_log (div_pos hS_pos (mul_pos hpf_pos hA0)) hpow; rwa [Real.log_pow] at h)
  have hK_lo : (1815 / 100 : ℝ) * Real.log ((S : ℝ) / (fullPrefactor111Free * A0)) ≤ (K110 : ℝ) := by
    by_cases hp : 0 ≤ Real.log ((S : ℝ) / (fullPrefactor111Free * A0))
    · have h := mul_le_mul_of_nonneg_right hc.2.2.2.2.2.2.2.2.1.le hp
      rw [one_div_mul_eq_div] at h; exact h.trans hK_real
    · push Not at hp; nlinarith [Nat.cast_nonneg (α := ℝ) K110]
  have hRsb_R : (R_sb : ℝ) = 2 * (K110 : ℝ) := by exact_mod_cast hRsb
  have hRw_R : 4 * (K110 : ℝ) ≤ (Rw : ℝ) := by exact_mod_cast hRw
  exact ⟨hK_lo, by linarith, by linarith, hc.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Wu `κ = 9` coupling eliminating `A_0` in favour of `log₂ S` on any positive `3x + 1` cycle. -/
theorem wu_kappa9_period_A0_bound :
    ∃ C₉ : ℝ, HasTwoLogMeasure 9 C₉ ∧
      ∀ (S m : ℕ) (x0 : ℤ), 1 ≤ x0 → 1 ≤ m → m ≤ S →
        (3 : ℤ) ^ m < (2 : ℤ) ^ S → (2 : ℤ) ^ S * x0 ^ m ≤ (3 * x0 + 1) ^ m →
        Real.log ((x0 : ℝ) + 5) / Real.log 2 ≤
          Real.log (C₉ / 3 + 5) / Real.log 2 + 10 * (Real.log (S : ℝ) / Real.log 2) := by
  obtain ⟨C₉, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨C₉, hmeas, fun S m x0 hx0 hm hmS hlo hhi => ?_⟩
  have hfl := UniversalSlopeConesGFloorAndDispersionBase.reduced_ray_wu_kappa9_period_floor
    hmeas le_rfl hx0 (by decide : 1 ≤ 1) hm hmS hlo hhi
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hS10 : (1 : ℝ) ≤ (S : ℝ) ^ (10 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ S))
  have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < x0 + 5))
    (by nlinarith [hfl.2.1, hS10] : (x0 : ℝ) + 5 ≤ (C₉ / 3 + 5) * (S : ℝ) ^ (10 : ℕ))
  have hC_pos : 0 < C₉ / 3 + 5 := by linarith [hmeas.2.1]
  rw [Real.log_mul hC_pos.ne' (pow_ne_zero 10 hS_pos.ne'), Real.log_pow] at hl
  have hd := div_le_div_of_nonneg_right hl (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact hd.trans_eq (by push_cast; ring)

/-- Non-closed strict-ballot `(110)^2` witness (`59 → 67 → 76`, `R ≥ 4*2 - 2 = 6`) and `3x - 1@5` foil. -/
theorem w92_c2a_strict_ballot_and_foil_witnesses :
    ((3 * 59 + 1) / 2 = 89 ∧ (3 * 89 + 1) / 2 = 134 ∧ 134 / 2 = 67 ∧
     (3 * 67 + 1) / 2 = 101 ∧ (3 * 101 + 1) / 2 = 152 ∧ 152 / 2 = 76 ∧
     (8 : ℤ) ^ 2 ∣ (59 + 5) ∧ ¬ (2 * (8 : ℤ) ^ 2 ∣ (59 + 5))) ∧
    ((8 : ℤ) * (5 - 5) = (9 : ℤ) * (5 - 5) ∧ (8 : ℤ) * (5 + 5) ≠ (9 : ℤ) * (5 + 5)) := by decide

/-! ## 3. `W92-C2b`: Bounded-Ascent Growth-Base Spectrum & Exact `358,872,302` Cutoff -/

/-- Bounded-ascent growth base `γ(u_max) = u_max * log₂ 3 / (u_max + 1)`. -/
noncomputable def gammaAsc (uMax : ℕ) : ℝ :=
  (uMax : ℝ) * (Real.log 3 / Real.log 2) / ((uMax : ℝ) + 1)

/-- **Exact `gammaBi` Cutoff Theorem (`W92-C2b`, Defects 1 & 2 Reconciled, `0` Axioms).** -/
theorem bounded_ascent_staircase_growth_base_lt_gammaBi_le_358872302 :
    (∀ u1 u2 : ℕ, u1 ≤ u2 → gammaAsc u1 ≤ gammaAsc u2) ∧
    (∀ uMax : ℕ, gammaAsc uMax < Real.log 3 / Real.log 2) ∧
    (∀ uMax : ℕ, 1 ≤ uMax → (gammaAsc uMax < gammaBi ↔ uMax ≤ 358872302)) ∧
    gammaAsc 358872302 < gammaBi ∧ gammaBi < gammaAsc 358872303 := by
  have ⟨hα_lo, hα_hi⟩ := log2_3_high_precision_bounds
  have hsq := gammaBi_sq_eq; have hgb_nn : 0 ≤ gammaBi := Real.sqrt_nonneg _
  have hgb_lo : (1584962496 / 1000000000 : ℝ) < gammaBi := by unfold epsRunBi at hsq; nlinarith
  have hgb_hi : gammaBi < (1584962497 / 1000000000 : ℝ) := by unfold epsRunBi at hsq; nlinarith
  have hiff_lin : ∀ u : ℕ, gammaAsc u < gammaBi ↔
      (u : ℝ) * epsRunBi < gammaBi * (Real.log 3 / Real.log 2 + gammaBi) := fun u => by
    unfold gammaAsc; rw [div_lt_iff₀ (by positivity)]
    have hsp : 0 < Real.log 3 / Real.log 2 + gammaBi := by linarith
    constructor
    · intro h; nlinarith [mul_lt_mul_of_pos_right (by linarith : (u : ℝ) * (Real.log 3 / Real.log 2 - gammaBi) < gammaBi) hsp, hsq]
    · intro h; linarith [lt_of_mul_lt_mul_right (by nlinarith [hsq] : (u : ℝ) * (Real.log 3 / Real.log 2 - gammaBi) * (Real.log 3 / Real.log 2 + gammaBi) < gammaBi * (Real.log 3 / Real.log 2 + gammaBi)) hsp.le]
  have hcut_lo : gammaAsc 358872302 < gammaBi := (hiff_lin 358872302).mpr (by unfold epsRunBi; nlinarith)
  have hcut_hi : gammaBi < gammaAsc 358872303 := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := (hiff_lin 358872303).mp hlt; unfold epsRunBi at this; nlinarith
    · unfold gammaAsc at heq
      have h1 := (div_eq_iff (by positivity : (358872303 : ℝ) + 1 ≠ 0)).mp heq
      unfold epsRunBi at hsq; nlinarith
  have hmono : ∀ u1 u2 : ℕ, u1 ≤ u2 → gammaAsc u1 ≤ gammaAsc u2 := fun u1 u2 h => by
    unfold gammaAsc; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_le (α := ℝ).mpr h]
  refine ⟨hmono, fun u => by unfold gammaAsc; rw [div_lt_iff₀ (by positivity)]; linarith,
    fun u _ => ⟨fun h => ?_, fun h => lt_of_le_of_lt (hmono u 358872302 h) hcut_lo⟩, hcut_lo, hcut_hi⟩
  by_contra hgt; push Not at hgt
  exact absurd (hcut_hi.trans_le (hmono 358872303 u (by omega))) (not_lt_of_gt h)

/-- Reconciled rational brackets for `gammaAsc uMax` across `uMax = 2..8`. -/
theorem bounded_ascent_spectrum_u2_to_u8_brackets :
    (10566 / 10000 < gammaAsc 2 ∧ gammaAsc 2 < 10567 / 10000) ∧
    (11887 / 10000 < gammaAsc 3 ∧ gammaAsc 3 < 11888 / 10000) ∧
    (12679 / 10000 < gammaAsc 4 ∧ gammaAsc 4 < 12680 / 10000) ∧
    (13208 / 10000 < gammaAsc 5 ∧ gammaAsc 5 < 13209 / 10000) ∧
    (13585 / 10000 < gammaAsc 6 ∧ gammaAsc 6 < 13586 / 10000) ∧
    (13868 / 10000 < gammaAsc 7 ∧ gammaAsc 7 < 13869 / 10000) ∧
    (14088 / 10000 < gammaAsc 8 ∧ gammaAsc 8 < 14089 / 10000) := by
  have ⟨hα_lo, hα_hi⟩ := log2_3_high_precision_bounds
  exact ⟨⟨by unfold gammaAsc; norm_num; linarith, by unfold gammaAsc; norm_num; linarith⟩,
    ⟨by unfold gammaAsc; norm_num; linarith, by unfold gammaAsc; norm_num; linarith⟩,
    ⟨by unfold gammaAsc; norm_num; linarith, by unfold gammaAsc; norm_num; linarith⟩,
    ⟨by unfold gammaAsc; norm_num; linarith, by unfold gammaAsc; norm_num; linarith⟩,
    ⟨by unfold gammaAsc; norm_num; linarith, by unfold gammaAsc; norm_num; linarith⟩,
    ⟨by unfold gammaAsc; norm_num; linarith, by unfold gammaAsc; norm_num; linarith⟩,
    ⟨by unfold gammaAsc; norm_num; linarith, by unfold gammaAsc; norm_num; linarith⟩⟩

/-- Reconciled exact rate brackets `1 / log(gammaAsc uMax)` (and `2x`, `4x`) for `uMax = 2..8`
(Defect `W92-D2` reconciled against `mpmath(110)`). -/
theorem bounded_ascent_spectrum_u2_to_u8_rate_brackets :
    (1815 / 100 < 1 / Real.log (gammaAsc 2) ∧ 1 / Real.log (gammaAsc 2) < 1816 / 100) ∧
    (5784 / 1000 < 1 / Real.log (gammaAsc 3) ∧ 1 / Real.log (gammaAsc 3) < 5785 / 1000) ∧
    (4211 / 1000 < 1 / Real.log (gammaAsc 4) ∧ 1 / Real.log (gammaAsc 4) < 4212 / 1000) ∧
    (3594 / 1000 < 1 / Real.log (gammaAsc 5) ∧ 1 / Real.log (gammaAsc 5) < 3595 / 1000) ∧
    (3263 / 1000 < 1 / Real.log (gammaAsc 6) ∧ 1 / Real.log (gammaAsc 6) < 3264 / 1000) ∧
    (3057 / 1000 < 1 / Real.log (gammaAsc 7) ∧ 1 / Real.log (gammaAsc 7) < 3058 / 1000) ∧
    (2917 / 1000 < 1 / Real.log (gammaAsc 8) ∧ 1 / Real.log (gammaAsc 8) < 2918 / 1000) := by
  have ⟨hα_lo, hα_hi⟩ := log2_3_high_precision_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inv_log_bracket (2 * (176251 / 111202) / 3) (2 * (125743 / 79335) / 3) (1815 / 100) (1816 / 100)
      (by unfold gammaAsc; norm_num; linarith) (by unfold gammaAsc; norm_num; linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact inv_log_bracket (3 * (176251 / 111202) / 4) (3 * (125743 / 79335) / 4) (5784 / 1000) (5785 / 1000)
      (by unfold gammaAsc; norm_num; linarith) (by unfold gammaAsc; norm_num; linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact inv_log_bracket (4 * (176251 / 111202) / 5) (4 * (125743 / 79335) / 5) (4211 / 1000) (4212 / 1000)
      (by unfold gammaAsc; norm_num; linarith) (by unfold gammaAsc; norm_num; linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact inv_log_bracket (5 * (176251 / 111202) / 6) (5 * (125743 / 79335) / 6) (3594 / 1000) (3595 / 1000)
      (by unfold gammaAsc; norm_num; linarith) (by unfold gammaAsc; norm_num; linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact inv_log_bracket (6 * (176251 / 111202) / 7) (6 * (125743 / 79335) / 7) (3263 / 1000) (3264 / 1000)
      (by unfold gammaAsc; norm_num; linarith) (by unfold gammaAsc; norm_num; linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact inv_log_bracket (7 * (176251 / 111202) / 8) (7 * (125743 / 79335) / 8) (3057 / 1000) (3058 / 1000)
      (by unfold gammaAsc; norm_num; linarith) (by unfold gammaAsc; norm_num; linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact inv_log_bracket (8 * (176251 / 111202) / 9) (8 * (125743 / 79335) / 9) (2917 / 1000) (2918 / 1000)
      (by unfold gammaAsc; norm_num; linarith) (by unfold gammaAsc; norm_num; linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])

end

end CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase

/- APAF Bioinformatics | OneOneOneFreeSuperBlockBoundedAscentBase.lean | Approved | 2026-12-30 -/
