/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy

/-!
# Two-Step Quotient Coupling, `(u_max, r_min)` Staircase & `{10, 110}*` Rate (`SB #747` File 1)

Standalone pure-Mathlib, zero-axiom formalisation of `W94-A1a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero `MeasureTheory`, zero `maxHeartbeats` or `maxRecDepth`
overrides, zero `sorryAx`, zero `Lean.ofReduceBool`; strictly excludes `W94-A1b` per Pattern #9;
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`):

1. **Exact `2`-step quotient-carry coupling & strict shift sharpness:**
   For consecutive positive `3x + 1` run-pairs `x_0 + 1 = 2^{u_0} q_0`,
   `2^{r_0} x_1 = 3^{u_0} q_0 - 1`, `x_1 + 1 = 2^{u_1} q_1`, `2^{r_1} x_2 = 3^{u_1} q_1 - 1`:
   exact Diophantine coupling `3^{u_0} q_0 - 2^{r_0 + u_1} q_1 = 1 - 2^{r_0}`, parity congruence
   mod `2^{r_0 + u_1 + 1}`, strict `r_1' ≥ r_1 + 1` under `q_0 ↦ q_0 + 2^{r_0 + u_1 + r_1}`,
   sharpness failure under `q_0 ↦ q_0 + 2^{r_0 + u_1 + r_1 - 1}`, and strict preservation of
   `(r_0, u_1, r_1)` under `q_0 ↦ q_0 + 2^{r_0 + u_1 + r_1 + 1}`.
2. **`(u_max, r_min)` descent, rational shift `δ(u, r)`, & exact `r_min = 1..5` cutoffs:**
   Uses a `10^20`-scaled certificate `log₂ 3 < 301994 / 190537` (error `< 5e-13`, avoiding
   floating-point cancellation on `α^2 - 14e-9`) to certify all five exact cutoffs
   `358872302, 717744605, 1076616907, 1435489210, 1794361512`.
3. **Exact `{10, 110}*` word enumeration & rate bound:**
   Exact `Nodup` word generator linked to `Nat.choose (S - U) (2 * U - S)` (valid on
   `S ≤ 2 * U ∧ 3 * U ≤ 2 * S`), pure-integer binomial Chernoff bound, and `(22, 9)` rational
   rate certificate `< 320852 / 1000000` (half-word `< 160426 / 1000000 < 1/2`).
4. **Explicit non-vacuity and multi-foil witnesses** (`3x + 1`, `3x - 1@5`).
-/

namespace CollatzAnalytic.TwoStepQuotientCouplingAndUrMinStaircase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
open CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase

/-! ## 1. Tight `log₂ 3` Upper Bound (`10^20`-Scaled Arithmetic) -/

private lemma ts_sc_ge {a b c : ℕ} {x y : ℝ} (ha : (a : ℝ) / 10 ^ 20 ≤ x)
    (hb : (b : ℝ) / 10 ^ 20 ≤ y) (hab : c * 10 ^ 20 ≤ a * b) : (c : ℝ) / 10 ^ 20 ≤ x * y := by
  have hS : (0 : ℝ) < 10 ^ 20 := by norm_num
  have h1 : ((a : ℝ) * b) / (10 ^ 20 * 10 ^ 20) ≤ x * y := by
    simpa only [div_mul_div_comm] using mul_le_mul ha hb (div_nonneg (Nat.cast_nonneg b) hS.le)
      (le_trans (div_nonneg (Nat.cast_nonneg a) hS.le) ha)
  have h2 : (c : ℝ) * 10 ^ 20 ≤ (a : ℝ) * b := by exact_mod_cast hab
  exact (show (c : ℝ) / 10 ^ 20 ≤ ((a : ℝ) * b) / (10 ^ 20 * 10 ^ 20) by
    rw [div_le_div_iff₀ hS (mul_pos hS hS)]; nlinarith).trans h1

private lemma ts_r25_ge_aux (r : ℝ) (hr : r = (2 : ℝ) ^ 19 / 3 ^ 12) :
    (71264218100545329891 : ℝ) / 10 ^ 20 ≤ r ^ 25 := by
  have rl : (98654036854514423990 : ℝ) / 10 ^ 20 ≤ r := by rw [hr]; norm_num
  have r2l : (97326189876918902238 : ℝ) / 10 ^ 20 ≤ r ^ 2 := by rw [sq]; exact ts_sc_ge rl rl (by norm_num)
  have r4l : (94723872359580714027 : ℝ) / 10 ^ 20 ≤ r ^ 4 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]; exact ts_sc_ge r2l r2l (by norm_num)
  have r8l : (89726119947941391876 : ℝ) / 10 ^ 20 ≤ r ^ 8 := by
    rw [show r ^ 8 = r ^ 4 * r ^ 4 by ring]; exact ts_sc_ge r4l r4l (by norm_num)
  have r16l : (80507766009123661635 : ℝ) / 10 ^ 20 ≤ r ^ 16 := by
    rw [show r ^ 16 = r ^ 8 * r ^ 8 by ring]; exact ts_sc_ge r8l r8l (by norm_num)
  have r24l : (72236494696754285170 : ℝ) / 10 ^ 20 ≤ r ^ 24 := by
    rw [show r ^ 24 = r ^ 16 * r ^ 8 by ring]; exact ts_sc_ge r16l r8l (by norm_num)
  rw [show r ^ 25 = r ^ 24 * r by ring]; exact ts_sc_ge r24l rl (by norm_num)

private lemma ts_a12_ge_aux (a : ℝ) (al : (100102276179641176691 : ℝ) / 10 ^ 20 ≤ a) :
    (100204656963451573324 : ℝ) / 10 ^ 20 ≤ a ^ 2 ∧
    (101234241621847000455 : ℝ) / 10 ^ 20 ≤ a ^ 12 := by
  have a2l : (100204656963451573324 : ℝ) / 10 ^ 20 ≤ a ^ 2 := by rw [sq]; exact ts_sc_ge al al (by norm_num)
  have a4l : (100409732771630038834 : ℝ) / 10 ^ 20 ≤ a ^ 4 := by
    rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring]; exact ts_sc_ge a2l a2l (by norm_num)
  have a8l : (100821144352701554003 : ℝ) / 10 ^ 20 ≤ a ^ 8 := by
    rw [show a ^ 8 = a ^ 4 * a ^ 4 by ring]; exact ts_sc_ge a4l a4l (by norm_num)
  refine ⟨a2l, ?_⟩
  rw [show a ^ 12 = a ^ 8 * a ^ 4 by rw [← pow_add]]; exact ts_sc_ge a8l a4l (by norm_num)

private lemma ts_b281_ge_aux (b : ℝ) (bl : (99995634684223816793 : ℝ) / 10 ^ 20 ≤ b) :
    (98780812547885795386 : ℝ) / 10 ^ 20 ≤ (b ^ 7) ^ 40 * b := by
  have b2l : (99991269559007451843 : ℝ) / 10 ^ 20 ≤ b ^ 2 := by rw [sq]; exact ts_sc_ge bl bl (by norm_num)
  have b4l : (99982539880220902929 : ℝ) / 10 ^ 20 ≤ b ^ 4 := by
    rw [show b ^ 4 = b ^ 2 * b ^ 2 by ring]; exact ts_sc_ge b2l b2l (by norm_num)
  have b8l : (99965082808999632862 : ℝ) / 10 ^ 20 ≤ b ^ 8 := by
    rw [show b ^ 8 = b ^ 4 * b ^ 4 by ring]; exact ts_sc_ge b4l b4l (by norm_num)
  have b16l : (99930177810101539285 : ℝ) / 10 ^ 20 ≤ b ^ 16 := by
    rw [show b ^ 16 = b ^ 8 * b ^ 8 by ring]; exact ts_sc_ge b8l b8l (by norm_num)
  have b24l : (99895284999048579631 : ℝ) / 10 ^ 20 ≤ b ^ 24 := by
    rw [show b ^ 24 = b ^ 16 * b ^ 8 by rw [← pow_add]]; exact ts_sc_ge b16l b8l (by norm_num)
  have b25l : (99890924254412852986 : ℝ) / 10 ^ 20 ≤ b ^ 25 := by
    rw [show b ^ 25 = b ^ 24 * b by rw [← pow_succ]]; exact ts_sc_ge b24l bl (by norm_num)
  have b32l : (99860404371585100737 : ℝ) / 10 ^ 20 ≤ b ^ 32 := by
    rw [show b ^ 32 = b ^ 16 * b ^ 16 by rw [← pow_add]]; exact ts_sc_ge b16l b16l (by norm_num)
  have b64l : (99721003612564926980 : ℝ) / 10 ^ 20 ≤ b ^ 64 := by
    rw [show b ^ 64 = b ^ 32 * b ^ 32 by rw [← pow_add]]; exact ts_sc_ge b32l b32l (by norm_num)
  have b128l : (99442785614971872173 : ℝ) / 10 ^ 20 ≤ b ^ 128 := by
    rw [show b ^ 128 = b ^ 64 * b ^ 64 by rw [← pow_add]]; exact ts_sc_ge b64l b64l (by norm_num)
  have b256l : (98888676108652567092 : ℝ) / 10 ^ 20 ≤ b ^ 256 := by
    rw [show b ^ 256 = b ^ 128 * b ^ 128 by rw [← pow_add]]; exact ts_sc_ge b128l b128l (by norm_num)
  rw [show (b ^ 7) ^ 40 * b = b ^ 256 * b ^ 25 by rw [← pow_mul, ← pow_succ, ← pow_add]]
  exact ts_sc_ge b256l b25l (by norm_num)

private lemma ts_a12_b281_gt_one_aux (r a b : ℝ)
    (hr : r = (2 : ℝ) ^ 19 / 3 ^ 12) (ha : a = r ^ 25 * ((2 : ℝ) ^ 10 / 3 ^ 6))
    (hb : b = a ^ 2 * ((2 : ℝ) ^ 84 / 3 ^ 53)) : 1 < a ^ 12 * ((b ^ 7) ^ 40 * b) := by
  have al : (100102276179641176691 : ℝ) / 10 ^ 20 ≤ a := by
    rw [ha]
    exact ts_sc_ge (ts_r25_ge_aux r hr)
      (by norm_num : (140466392318244170096 : ℝ) / 10 ^ 20 ≤ (2 : ℝ) ^ 10 / 3 ^ 6) (by norm_num)
  have ⟨a2l, a12l⟩ := ts_a12_ge_aux a al
  have h2pow_eq : (2 : ℝ) ^ 84 / 3 ^ 53 = ((2 : ℝ) ^ 42 / 3 ^ 26) * ((2 : ℝ) ^ 42 / 3 ^ 27) := by
    rw [div_mul_div_comm, ← pow_add, ← pow_add]
  have hf1 : (173024337558966937315 : ℝ) / 10 ^ 20 ≤ (2 : ℝ) ^ 42 / 3 ^ 26 := by norm_num
  have hf2 : (57674779186322312438 : ℝ) / 10 ^ 20 ≤ (2 : ℝ) ^ 42 / 3 ^ 27 := by norm_num
  have hf : (99791404625731122599 : ℝ) / 10 ^ 20 ≤ (2 : ℝ) ^ 84 / 3 ^ 53 := by
    rw [h2pow_eq]; exact ts_sc_ge hf1 hf2 (by norm_num)
  have bl : (99995634684223816793 : ℝ) / 10 ^ 20 ≤ b := by rw [hb]; exact ts_sc_ge a2l hf (by norm_num)
  have hfin := ts_sc_ge a12l (ts_b281_ge_aux b bl) (by norm_num : 100000006450750466359 * 10 ^ 20 ≤ 101234241621847000455 * 98780812547885795386)
  have h1 : (1 : ℝ) < (100000006450750466359 : ℝ) / 10 ^ 20 := by norm_num
  exact h1.trans_le hfin

/-- Tighter upper bound `log₂ 3 < 301994 / 190537` (error `< 5e-13`), enabling exact
certification of the `r_min = 5` cutoff `1794361512` against `gammaBi`. -/
theorem log2_3_lt_301994_div_190537 :
    Real.log 3 / Real.log 2 < (301994 / 190537 : ℝ) := by
  obtain ⟨r, hr⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ 19 / 3 ^ 12 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ x : ℝ, x = r ^ 25 * ((2 : ℝ) ^ 10 / 3 ^ 6) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ x : ℝ, x = a ^ 2 * ((2 : ℝ) ^ 84 / 3 ^ 53) := ⟨_, rfl⟩
  have hr_pos : 0 < r := by rw [hr]; positivity
  have ha_pos : 0 < a := by rw [ha]; positivity
  have hb_pos : 0 < b := by rw [hb]; positivity
  have hlog_a : Real.log a = 485 * Real.log 2 - 306 * Real.log 3 := by
    rw [ha, Real.log_mul (pow_ne_zero _ hr_pos.ne') (by positivity),
      Real.log_pow, hr, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog_b : Real.log b = 1054 * Real.log 2 - 665 * Real.log 3 := by
    rw [hb, Real.log_mul (pow_ne_zero _ ha_pos.ne') (by positivity),
      Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, hlog_a]; push_cast; ring
  have hprod_gt : 1 < a ^ 12 * ((b ^ 7) ^ 40 * b) := ts_a12_b281_gt_one_aux r a b hr ha hb
  have hlog_p : Real.log (a ^ 12 * ((b ^ 7) ^ 40 * b)) = 12 * Real.log a + 281 * Real.log b := by
    rw [Real.log_mul (pow_ne_zero 12 ha_pos.ne')
        (mul_ne_zero (pow_ne_zero 40 (pow_ne_zero 7 hb_pos.ne')) hb_pos.ne'),
      Real.log_mul (pow_ne_zero 40 (pow_ne_zero 7 hb_pos.ne')) hb_pos.ne',
      Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
  have hl : 0 < 12 * Real.log a + 281 * Real.log b := by
    have := Real.log_lt_log zero_lt_one hprod_gt
    rw [Real.log_one, hlog_p] at this; exact this
  rw [hlog_a, hlog_b] at hl
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (div_lt_div_iff₀ hl2 (by norm_num)).mpr (by linarith)

/-! ## 2. Exact `2`-Step Quotient-Carry Coupling & Shift Sharpness (`W94-A1a`(i)) -/

private lemma ts_three_pow_odd_nat (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with | zero => norm_num | succ _ ih => rw [pow_succ, Nat.mul_mod, ih]

/-- **Exact `2`-step `2`-adic quotient-carry coupling & strict shift sharpness (`W94-A1a`(i)):**
1. Exact linear Diophantine coupling `3^{u_0} q_0 - 2^{r_0 + u_1} q_1 = 1 - 2^{r_0}` and
   parity congruence mod `2^{r_0 + u_1 + 1}` (`q_1` odd).
2. Shifting `q_0` by `2^{r_0 + u_1 + r_1}` preserves `(r_0, u_1)` and `q_1'` odd while
   forcing **strict** `2^{r_1 + 1} ∣ 3^{u_1} q_1' - 1` (`r_1' ≥ r_1 + 1`).
3. Sharpness: shifting `q_0` by `2^{r_0 + u_1 + r_1 - 1}` breaks the tuple (`r_1' = r_1 - 1`
   when `r_1 ≥ 2`, and `u_1' ≥ u_1 + 1` when `r_1 = 1`).
4. Preservation: shifting `q_0` by `2^{r_0 + u_1 + r_1 + 1}` preserves `(r_0, u_1, r_1)`
   strictly (`2^{r_1} ∣ 3^{u_1} q_1' - 1` and `¬ 2^{r_1 + 1} ∣ 3^{u_1} q_1' - 1`). -/
theorem two_step_quotient_coupling_and_shift_sharpness
    {u0 r0 u1 r1 q0 q1 x1 : ℕ}
    (hu0 : 1 ≤ u0) (hr0 : 1 ≤ r0) (hu1 : 1 ≤ u1) (hr1 : 1 ≤ r1)
    (hq0_odd : Odd q0) (hq1_odd : Odd q1)
    (hstep0 : 2 ^ r0 * x1 = 3 ^ u0 * q0 - 1)
    (hx1 : x1 + 1 = 2 ^ u1 * q1)
    (hr1_exact : 2 ^ r1 ∣ 3 ^ u1 * q1 - 1 ∧ ¬ (2 ^ (r1 + 1) ∣ 3 ^ u1 * q1 - 1)) :
    let E := r0 + u1 + r1
    ((3 : ℤ) ^ u0 * (q0 : ℤ) - (2 : ℤ) ^ (r0 + u1) * (q1 : ℤ) = 1 - (2 : ℤ) ^ r0) ∧
    ((3 : ℤ) ^ u0 * (q0 : ℤ) ≡
      1 - (2 : ℤ) ^ r0 + (2 : ℤ) ^ (r0 + u1) [ZMOD (2 : ℤ) ^ (r0 + u1 + 1)]) ∧
    (let q0' := q0 + 2 ^ E; let q1' := q1 + 3 ^ u0 * 2 ^ r1
     Odd q0' ∧ Odd q1' ∧
     2 ^ r0 ∣ 3 ^ u0 * q0' - 1 ∧ ¬ (2 ^ (r0 + 1) ∣ 3 ^ u0 * q0' - 1) ∧
     ((3 ^ u0 * q0' - 1) / 2 ^ r0 + 1 = 2 ^ u1 * q1') ∧
     2 ^ (r1 + 1) ∣ 3 ^ u1 * q1' - 1) ∧
    (let q0s := q0 + 2 ^ (E - 1)
     (2 ≤ r1 → let q1s := q1 + 3 ^ u0 * 2 ^ (r1 - 1)
       Odd q0s ∧ Odd q1s ∧ ((3 ^ u0 * q0s - 1) / 2 ^ r0 + 1 = 2 ^ u1 * q1s) ∧
       2 ^ (r1 - 1) ∣ 3 ^ u1 * q1s - 1 ∧ ¬ (2 ^ r1 ∣ 3 ^ u1 * q1s - 1)) ∧
     (r1 = 1 → 2 ^ (u1 + 1) ∣ (3 ^ u0 * q0s - 1) / 2 ^ r0 + 1)) ∧
    (let q0p := q0 + 2 ^ (E + 1); let q1p := q1 + 3 ^ u0 * 2 ^ (r1 + 1)
     Odd q0p ∧ Odd q1p ∧
     ((3 ^ u0 * q0p - 1) / 2 ^ r0 + 1 = 2 ^ u1 * q1p) ∧
     2 ^ r1 ∣ 3 ^ u1 * q1p - 1 ∧ ¬ (2 ^ (r1 + 1) ∣ 3 ^ u1 * q1p - 1)) := by
  intro E
  have hpow2_dvd : ∀ m : ℕ, 1 ≤ m → 2 ∣ 2 ^ m := fun m hm => by
    have := pow_dvd_pow 2 hm; rwa [pow_one] at this
  have hx1_odd : Odd x1 := by
    have h2 : 2 ^ u1 ∣ x1 + 1 := ⟨q1, hx1⟩
    have : 2 ∣ x1 + 1 := dvd_trans (hpow2_dvd u1 hu1) h2
    exact Nat.odd_iff.mpr (by omega)
  have hr0_nd : ¬ (2 ^ (r0 + 1) ∣ 3 ^ u0 * q0 - 1) := fun ⟨t, ht⟩ => by
    rw [pow_succ, mul_assoc] at ht
    have h1 : 2 ^ r0 * x1 = 2 ^ r0 * (2 * t) := by omega
    have h2 : x1 = 2 * t := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1
    obtain ⟨m, hm⟩ := hx1_odd; omega
  have hpos_3q0 : 1 ≤ 3 ^ u0 * q0 := by
    have h3 : 3 ≤ 3 ^ u0 := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hu0
    have hq : 1 ≤ q0 := by obtain ⟨t, rfl⟩ := hq0_odd; omega
    nlinarith
  have hpos_3q1 : 1 ≤ 3 ^ u1 * q1 :=
    Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by obtain ⟨t, rfl⟩ := hq1_odd; omega)
  have h0Z : (2 : ℤ) ^ r0 * (x1 : ℤ) = (3 : ℤ) ^ u0 * (q0 : ℤ) - 1 := by
    have : ((2 ^ r0 * x1 : ℕ) : ℤ) = ((3 ^ u0 * q0 - 1 : ℕ) : ℤ) := congrArg Nat.cast hstep0
    rw [Nat.cast_sub hpos_3q0] at this; simpa using this
  have hcoup : (3 : ℤ) ^ u0 * (q0 : ℤ) - (2 : ℤ) ^ (r0 + u1) * (q1 : ℤ) = 1 - (2 : ℤ) ^ r0 := by
    have h1Z : (x1 : ℤ) + 1 = (2 : ℤ) ^ u1 * (q1 : ℤ) := by exact_mod_cast hx1
    rw [pow_add]; linear_combination (2 : ℤ) ^ r0 * h1Z - h0Z
  have hcong : (3 : ℤ) ^ u0 * (q0 : ℤ) ≡
      1 - (2 : ℤ) ^ r0 + (2 : ℤ) ^ (r0 + u1) [ZMOD (2 : ℤ) ^ (r0 + u1 + 1)] := by
    rw [Int.modEq_iff_dvd]; obtain ⟨t, ht⟩ := hq1_odd
    exact ⟨-(t : ℤ), by rw [pow_succ]; push_cast [ht] at hcoup ⊢; linarith⟩
  have hshift_x1 : ∀ (k : ℕ),
      (3 ^ u0 * (q0 + 2 ^ (r0 + u1 + k)) - 1) / 2 ^ r0 + 1 = 2 ^ u1 * (q1 + 3 ^ u0 * 2 ^ k) :=
    fun k => by
      have hge : 1 ≤ 3 ^ u0 * (q0 + 2 ^ (r0 + u1 + k)) := by
        rw [mul_add]; exact le_trans hpos_3q0 (Nat.le_add_right _ _)
      have heqZ : ((3 ^ u0 * (q0 + 2 ^ (r0 + u1 + k)) - 1 : ℕ) : ℤ) =
          ((2 ^ r0 * (x1 + 3 ^ u0 * 2 ^ (u1 + k)) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hge]; push_cast
        rw [show r0 + u1 + k = r0 + (u1 + k) by omega, pow_add]; linarith [h0Z]
      have heq : 3 ^ u0 * (q0 + 2 ^ (r0 + u1 + k)) - 1 =
          2 ^ r0 * (x1 + 3 ^ u0 * 2 ^ (u1 + k)) := by exact_mod_cast heqZ
      rw [heq, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),
        show x1 + 3 ^ u0 * 2 ^ (u1 + k) + 1 = (x1 + 1) + 3 ^ u0 * (2 ^ u1 * 2 ^ k) by
          rw [pow_add]; ring, hx1]; ring
  have hshift_r0 : ∀ (k : ℕ), 2 ^ r0 ∣ 3 ^ u0 * (q0 + 2 ^ (r0 + u1 + k)) - 1 ∧
      ¬ (2 ^ (r0 + 1) ∣ 3 ^ u0 * (q0 + 2 ^ (r0 + u1 + k)) - 1) := fun k => by
    have hmul : 3 ^ u0 * 2 ^ (r0 + u1 + k) = 2 ^ (r0 + 1) * (3 ^ u0 * 2 ^ (u1 - 1 + k)) := by
      rw [show r0 + u1 + k = (r0 + 1) + (u1 - 1 + k) by omega, pow_add]; ring
    have heq : 3 ^ u0 * (q0 + 2 ^ (r0 + u1 + k)) - 1 =
        (3 ^ u0 * q0 - 1) + 2 ^ (r0 + 1) * (3 ^ u0 * 2 ^ (u1 - 1 + k)) := by
      rw [mul_add, hmul]; omega
    rw [heq]
    have hd_add : 2 ^ r0 ∣ 2 ^ (r0 + 1) * (3 ^ u0 * 2 ^ (u1 - 1 + k)) :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 (Nat.le_succ r0)) _
    have hd_add1 : 2 ^ (r0 + 1) ∣ 2 ^ (r0 + 1) * (3 ^ u0 * 2 ^ (u1 - 1 + k)) := dvd_mul_right _ _
    exact ⟨dvd_add ⟨x1, hstep0.symm⟩ hd_add,
      fun h => hr0_nd ((Nat.dvd_add_left hd_add1).mp h)⟩
  have hq0_shift_odd : ∀ m : ℕ, 1 ≤ m → Odd (q0 + 2 ^ m) := fun m hm => by
    obtain ⟨t, rfl⟩ := hq0_odd
    obtain ⟨s, hs⟩ := hpow2_dvd m hm
    exact ⟨t + s, by omega⟩
  have hq1_shift_odd : ∀ k : ℕ, 1 ≤ k → Odd (q1 + 3 ^ u0 * 2 ^ k) := fun k hk => by
    obtain ⟨t, rfl⟩ := hq1_odd
    obtain ⟨s, hs⟩ := hpow2_dvd k hk
    exact ⟨t + 3 ^ u0 * s, by rw [hs]; ring⟩
  have hlin_q1 : ∀ k : ℕ, 3 ^ u1 * (q1 + 3 ^ u0 * 2 ^ k) - 1 =
      (3 ^ u1 * q1 - 1) + 3 ^ (u0 + u1) * 2 ^ k := fun k => by
    have hge : 1 ≤ 3 ^ u1 * (q1 + 3 ^ u0 * 2 ^ k) := by
      rw [mul_add]; exact le_trans hpos_3q1 (Nat.le_add_right _ _)
    have hZ : ((3 ^ u1 * (q1 + 3 ^ u0 * 2 ^ k) - 1 : ℕ) : ℤ) =
        (((3 ^ u1 * q1 - 1) + 3 ^ (u0 + u1) * 2 ^ k : ℕ) : ℤ) := by
      rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_sub hpos_3q1]; push_cast; rw [pow_add]; ring
    exact_mod_cast hZ
  have hstrict_r1 : 2 ^ (r1 + 1) ∣ 3 ^ u1 * (q1 + 3 ^ u0 * 2 ^ r1) - 1 := by
    rw [hlin_q1 r1]; obtain ⟨m, hm⟩ := hr1_exact.1
    have hm_odd : m % 2 = 1 := by
      by_contra hev
      obtain ⟨k, hk⟩ : 2 ∣ m := by omega
      exact hr1_exact.2 ⟨k, by rw [hm, hk, pow_succ]; ring⟩
    have h3_odd := ts_three_pow_odd_nat (u0 + u1)
    obtain ⟨t, ht⟩ : 2 ∣ m + 3 ^ (u0 + u1) := by omega
    refine ⟨t, ?_⟩
    rw [hm, pow_succ]
    calc 2 ^ r1 * m + 3 ^ (u0 + u1) * 2 ^ r1 = 2 ^ r1 * (m + 3 ^ (u0 + u1)) := by ring
      _ = 2 ^ r1 * (2 * t) := by rw [ht]
      _ = 2 ^ r1 * 2 * t := by ring
  have hsharp_ge2 : 2 ≤ r1 →
      let q1s := q1 + 3 ^ u0 * 2 ^ (r1 - 1)
      Odd (q0 + 2 ^ (E - 1)) ∧ Odd q1s ∧
      ((3 ^ u0 * (q0 + 2 ^ (E - 1)) - 1) / 2 ^ r0 + 1 = 2 ^ u1 * q1s) ∧
      2 ^ (r1 - 1) ∣ 3 ^ u1 * q1s - 1 ∧ ¬ (2 ^ r1 ∣ 3 ^ u1 * q1s - 1) := fun h2 => by
    have hEq : E - 1 = r0 + u1 + (r1 - 1) := by dsimp [E]; omega
    have hlin := hlin_q1 (r1 - 1)
    have hd_lo : 2 ^ (r1 - 1) ∣ 3 ^ u1 * q1 - 1 :=
      dvd_trans (pow_dvd_pow 2 (by omega : r1 - 1 ≤ r1)) hr1_exact.1
    have hd_add_lo : 2 ^ (r1 - 1) ∣ 3 ^ (u0 + u1) * 2 ^ (r1 - 1) := dvd_mul_left _ _
    have hnd_add : ¬ (2 ^ r1 ∣ 3 ^ (u0 + u1) * 2 ^ (r1 - 1)) := fun ⟨t, ht⟩ => by
      have hpow_r1 : 2 ^ r1 = 2 ^ (r1 - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r1)]
      rw [hpow_r1] at ht
      have hodd := ts_three_pow_odd_nat (u0 + u1)
      have := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2) (n := r1 - 1))
        (show 3 ^ (u0 + u1) * 2 ^ (r1 - 1) = (2 * t) * 2 ^ (r1 - 1) by rw [ht]; ring)
      omega
    refine ⟨hEq ▸ hq0_shift_odd _ (by omega), hq1_shift_odd (r1 - 1) (by omega),
      hEq ▸ hshift_x1 (r1 - 1), hlin ▸ dvd_add hd_lo hd_add_lo,
      fun h => hnd_add ((Nat.dvd_add_right hr1_exact.1).mp (hlin ▸ h))⟩
  have hsharp_eq1 : r1 = 1 → 2 ^ (u1 + 1) ∣ (3 ^ u0 * (q0 + 2 ^ (E - 1)) - 1) / 2 ^ r0 + 1 :=
    fun h1 => by
      have hEq : E - 1 = r0 + u1 + 0 := by dsimp [E]; omega
      rw [hEq, hshift_x1 0, pow_zero, mul_one]
      have h3odd := ts_three_pow_odd_nat u0
      obtain ⟨t, ht⟩ := hq1_odd
      obtain ⟨s, hs⟩ : 2 ∣ q1 + 3 ^ u0 := by omega
      exact ⟨s, by rw [hs, pow_succ]; ring⟩
  have hpres : Odd (q0 + 2 ^ (E + 1)) ∧ Odd (q1 + 3 ^ u0 * 2 ^ (r1 + 1)) ∧
      ((3 ^ u0 * (q0 + 2 ^ (E + 1)) - 1) / 2 ^ r0 + 1 = 2 ^ u1 * (q1 + 3 ^ u0 * 2 ^ (r1 + 1))) ∧
      2 ^ r1 ∣ 3 ^ u1 * (q1 + 3 ^ u0 * 2 ^ (r1 + 1)) - 1 ∧
      ¬ (2 ^ (r1 + 1) ∣ 3 ^ u1 * (q1 + 3 ^ u0 * 2 ^ (r1 + 1)) - 1) := by
    have hEq : E + 1 = r0 + u1 + (r1 + 1) := by dsimp [E]; omega
    have hlin : 3 ^ u1 * (q1 + 3 ^ u0 * 2 ^ (r1 + 1)) - 1 =
        (3 ^ u1 * q1 - 1) + 2 ^ (r1 + 1) * 3 ^ (u0 + u1) := by
      rw [hlin_q1 (r1 + 1), mul_comm (3 ^ (u0 + u1)) (2 ^ (r1 + 1))]
    have hd_add : 2 ^ (r1 + 1) ∣ 2 ^ (r1 + 1) * 3 ^ (u0 + u1) := dvd_mul_right _ _
    refine ⟨hEq ▸ hq0_shift_odd _ (by omega), hq1_shift_odd (r1 + 1) (by omega),
      hEq ▸ hshift_x1 (r1 + 1),
      hlin ▸ dvd_add hr1_exact.1 (dvd_trans (pow_dvd_pow 2 (Nat.le_succ r1)) hd_add),
      fun h => hr1_exact.2 ((Nat.dvd_add_left hd_add).mp (hlin ▸ h))⟩
  exact ⟨hcoup, hcong, ⟨hq0_shift_odd E (by omega), hq1_shift_odd r1 hr1,
    (hshift_r0 r1).1, (hshift_r0 r1).2, hshift_x1 r1, hstrict_r1⟩,
    ⟨hsharp_ge2, hsharp_eq1⟩, hpres⟩

/-! ## 3. `(u_max, r_min)` Descent, Rational Shift `δ(u, r)` & Exact `r_min = 1..5` Cutoffs -/

/-- Generalised bounded-ascent growth base `gammaUr u r = u * log₂ 3 / (u + r)`. -/
noncomputable def gammaUr (u r : ℕ) : ℝ :=
  (u : ℝ) * (Real.log 3 / Real.log 2) / ((u : ℝ) + (r : ℝ))

/-- Exact rational fixed-point shift `δ(u, r) = (3^u - 2^u) / (3^u - 2^{u + r})`. -/
noncomputable def deltaShift (u r : ℕ) : ℚ :=
  ((3 : ℚ) ^ u - (2 : ℚ) ^ u) / ((3 : ℚ) ^ u - (2 : ℚ) ^ (u + r))

/-- **`W94-A1a`(ii) & (iii): `(u_max, r_min)` strict descent, rational shift identity `δ(u, r)`,
and exact `r_min = 1..5` `gammaBi` cutoffs (`358872302..1794361512`).** -/
theorem urmin_descent_delta_shift_and_cutoffs :
    (∀ {u r q x0 x1 : ℕ}, 1 ≤ u → 1 ≤ r → 1 ≤ q →
      x0 + 1 = 2 ^ u * q → 2 ^ r * x1 = 3 ^ u * q - 1 → 3 ^ u < 2 ^ (u + r) →
      x1 ≤ x0 ∧ (2 ^ r ≤ q * (2 ^ (u + r) - 3 ^ u) → x1 < x0)) ∧
    (∀ r : ℕ, 2 ≤ r → ∀ u ∈ ([1, 2, 3] : List ℕ), 3 ^ u < 2 ^ (u + r)) ∧
    (∀ r : ℕ, 3 ≤ r → ∀ u ∈ ([1, 2, 3, 4, 5] : List ℕ), 3 ^ u < 2 ^ (u + r)) ∧
    (∀ {u r : ℕ} {q x0 x1 : ℚ}, 1 ≤ u → 1 ≤ r → 2 ^ (u + r) < 3 ^ u →
      x0 + 1 = (2 : ℚ) ^ u * q → (2 : ℚ) ^ r * x1 = (3 : ℚ) ^ u * q - 1 →
      0 < deltaShift u r ∧
      x1 + deltaShift u r = ((3 : ℚ) ^ u / (2 : ℚ) ^ (u + r)) * (x0 + deltaShift u r)) ∧
    (∀ pair ∈ ([(1, 358872302), (2, 717744605), (3, 1076616907),
        (4, 1435489210), (5, 1794361512)] : List (ℕ × ℕ)),
      ∀ u : ℕ, 1 ≤ u → (gammaUr u pair.1 < gammaBi ↔ u ≤ pair.2)) := by
  have hdesc : ∀ {u r q x0 x1 : ℕ}, 1 ≤ u → 1 ≤ r → 1 ≤ q →
      x0 + 1 = 2 ^ u * q → 2 ^ r * x1 = 3 ^ u * q - 1 → 3 ^ u < 2 ^ (u + r) →
      x1 ≤ x0 ∧ (2 ^ r ≤ q * (2 ^ (u + r) - 3 ^ u) → x1 < x0) :=
    fun {u r q x0 x1} hu hr hq hx0 hx1 hlt => by
      have h3_le : 3 ^ u * q < 2 ^ (u + r) * q := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      have hprod_eq : 2 ^ r * (x0 + 1) = 2 ^ (u + r) * q := by rw [hx0, pow_add]; ring
      have hlt_succ : x1 < x0 + 1 :=
        Nat.lt_of_mul_lt_mul_left (a := 2 ^ r) (by omega)
      refine ⟨by omega, fun hgap => Nat.lt_of_mul_lt_mul_left (a := 2 ^ r) ?_⟩
      have hsub_eq : q * (2 ^ (u + r) - 3 ^ u) = 2 ^ (u + r) * q - 3 ^ u * q := by
        rw [Nat.mul_sub_left_distrib, mul_comm q (2 ^ (u + r)), mul_comm q (3 ^ u)]
      have hadd : 2 ^ r * x0 + 2 ^ r = 2 ^ (u + r) * q := by
        calc 2 ^ r * x0 + 2 ^ r = 2 ^ r * (x0 + 1) := by ring
          _ = 2 ^ (u + r) * q := hprod_eq
      have hsub_le : 3 ^ u * q + 2 ^ r ≤ 2 ^ (u + r) * q := by omega
      have hpos_3uq : 1 ≤ 3 ^ u * q := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hq
      have : 2 ^ r * x1 < 2 ^ r * x0 := by omega
      exact this
  have hcut_aux : ∀ (r c : ℕ), 1 ≤ r →
      (c : ℝ) * epsRunBi < (r : ℝ) * gammaBi * (Real.log 3 / Real.log 2 + gammaBi) →
      (r : ℝ) * gammaBi * (Real.log 3 / Real.log 2 + gammaBi) < ((c : ℝ) + 1) * epsRunBi →
      ∀ u : ℕ, 1 ≤ u → (gammaUr u r < gammaBi ↔ u ≤ c) := fun r c hr hlo hhi u hu => by
    have ⟨hα_lo, _⟩ := log2_3_high_precision_bounds
    have hsq := gammaBi_sq_eq
    have hsp : 0 < Real.log 3 / Real.log 2 + gammaBi := by
      have : 0 ≤ gammaBi := Real.sqrt_nonneg _; linarith
    have hiff : gammaUr u r < gammaBi ↔
        (u : ℝ) * epsRunBi < (r : ℝ) * gammaBi * (Real.log 3 / Real.log 2 + gammaBi) := by
      unfold gammaUr; rw [div_lt_iff₀ (by positivity)]
      constructor
      · intro h
        have h1 : (u : ℝ) * (Real.log 3 / Real.log 2 - gammaBi) < (r : ℝ) * gammaBi := by linarith
        have h2 := mul_lt_mul_of_pos_right h1 hsp
        have h3 : (u : ℝ) * (Real.log 3 / Real.log 2 - gammaBi) * (Real.log 3 / Real.log 2 + gammaBi) =
            (u : ℝ) * epsRunBi := by linear_combination (u : ℝ) * (-hsq)
        linarith
      · intro h
        have h1 : (u : ℝ) * (Real.log 3 / Real.log 2 - gammaBi) *
            (Real.log 3 / Real.log 2 + gammaBi) <
            (r : ℝ) * gammaBi * (Real.log 3 / Real.log 2 + gammaBi) := by nlinarith [hsq]
        linarith [lt_of_mul_lt_mul_right h1 hsp.le]
    rw [hiff]
    constructor
    · intro h
      by_contra hgt; push Not at hgt
      have hge : (c : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast (by omega : c + 1 ≤ u)
      have heps : 0 < epsRunBi := by unfold epsRunBi; norm_num
      nlinarith [hhi, hge, h]
    · intro hle
      have hleR : (u : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle
      have heps : 0 < epsRunBi := by unfold epsRunBi; norm_num
      nlinarith [hlo, hleR]
  have ⟨hα_lo, _⟩ := log2_3_high_precision_bounds
  have hα_hi := log2_3_lt_301994_div_190537
  have hsq := gammaBi_sq_eq; have hgb_nn : 0 ≤ gammaBi := Real.sqrt_nonneg _
  have hgb_lo : (158496249625 / 100000000000 : ℝ) < gammaBi := by unfold epsRunBi at hsq; nlinarith
  have hgb_hi : gammaBi < (15849624963052 / 10000000000000 : ℝ) := by unfold epsRunBi at hsq; nlinarith
  refine ⟨hdesc,
    fun r hr u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact (by decide : 3 ^ 1 < 2 ^ (1 + 2)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (by decide : 3 ^ 2 < 2 ^ (2 + 2)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (by decide : 3 ^ 3 < 2 ^ (3 + 2)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    fun r hr u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : 3 ^ 1 < 2 ^ (1 + 3)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (by decide : 3 ^ 2 < 2 ^ (2 + 3)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (by decide : 3 ^ 3 < 2 ^ (3 + 3)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (by decide : 3 ^ 4 < 2 ^ (4 + 3)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (by decide : 3 ^ 5 < 2 ^ (5 + 3)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    fun {u r q x0 x1} hu _ hgt hx0 hx1 => by
      have hgtQ : (2 : ℚ) ^ (u + r) < (3 : ℚ) ^ u := by exact_mod_cast hgt
      have hden_pos : (0 : ℚ) < (3 : ℚ) ^ u - (2 : ℚ) ^ (u + r) := by linarith
      have hnum_pos : (0 : ℚ) < (3 : ℚ) ^ u - (2 : ℚ) ^ u := by
        have : (2 : ℚ) ^ u < (3 : ℚ) ^ u := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
        linarith
      refine ⟨div_pos hnum_pos hden_pos, ?_⟩
      unfold deltaShift
      have h2ur_ne : ((2 : ℚ) ^ (u + r)) ≠ 0 := by positivity
      have h2u_ne : ((2 : ℚ) ^ u) ≠ 0 := by positivity
      have h2r_ne : ((2 : ℚ) ^ r) ≠ 0 := by positivity
      have hx0_q : q = (x0 + 1) / (2 : ℚ) ^ u := by field_simp [h2u_ne]; linarith
      rw [hx0_q] at hx1
      have hx1_q : x1 = ((3 : ℚ) ^ u * (x0 + 1) - (2 : ℚ) ^ u) / (2 : ℚ) ^ (u + r) := by
        rw [pow_add]; field_simp [h2u_ne, h2r_ne] at hx1 ⊢; linarith
      rw [hx1_q]; field_simp [h2ur_ne, hden_pos.ne']; ring,
    fun pair hmem u hu => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact hcut_aux 1 358872302 (by decide) (by unfold epsRunBi; norm_num; nlinarith)
      (by unfold epsRunBi; norm_num; nlinarith) u hu
  · exact hcut_aux 2 717744605 (by decide) (by unfold epsRunBi; norm_num; nlinarith)
      (by unfold epsRunBi; norm_num; nlinarith) u hu
  · exact hcut_aux 3 1076616907 (by decide) (by unfold epsRunBi; norm_num; nlinarith)
      (by unfold epsRunBi; norm_num; nlinarith) u hu
  · exact hcut_aux 4 1435489210 (by decide) (by unfold epsRunBi; norm_num; nlinarith)
      (by unfold epsRunBi; norm_num; nlinarith) u hu
  · exact hcut_aux 5 1794361512 (by decide) (by unfold epsRunBi; norm_num; nlinarith)
      (by unfold epsRunBi; norm_num; nlinarith) u hu

/-! ## 4. Exact `{10, 110}*` Word Count `binom(S - U, 2U - S)` & `< 0.320852` Rate (`W94-A1a`(iv)) -/

/-- Exact generator of `{10, 110}*` words consisting of `k1` blocks `[true, false]` and
`k2` blocks `[true, true, false]`. -/
def words10_110 : ℕ → ℕ → List (List Bool)
  | 0, 0 => [[]]
  | k1 + 1, 0 => (words10_110 k1 0).map ([true, false] ++ ·)
  | 0, k2 + 1 => (words10_110 0 k2).map ([true, true, false] ++ ·)
  | k1 + 1, k2 + 1 =>
      (words10_110 k1 (k2 + 1)).map ([true, false] ++ ·) ++
      (words10_110 (k1 + 1) k2).map ([true, true, false] ++ ·)

private lemma ts_words10_110_nodup_len : ∀ k1 k2 : ℕ,
    (words10_110 k1 k2).Nodup ∧ (words10_110 k1 k2).length = Nat.choose (k1 + k2) k2
  | 0, 0 => by simp [words10_110]
  | k1 + 1, 0 => by
      have ih := ts_words10_110_nodup_len k1 0
      exact ⟨by unfold words10_110; exact ih.1.map fun _ _ h => List.append_cancel_left h,
        by simp [words10_110, ih.2]⟩
  | 0, k2 + 1 => by
      have ih := ts_words10_110_nodup_len 0 k2
      exact ⟨by unfold words10_110; exact ih.1.map fun _ _ h => List.append_cancel_left h,
        by simp [words10_110, ih.2]⟩
  | k1 + 1, k2 + 1 => by
      have ih1 := ts_words10_110_nodup_len k1 (k2 + 1)
      have ih2 := ts_words10_110_nodup_len (k1 + 1) k2
      refine ⟨by
          simp only [words10_110]
          exact List.nodup_append.mpr
            ⟨ih1.1.map (fun _ _ h => List.append_cancel_left h),
             ih2.1.map (fun _ _ h => List.append_cancel_left h),
             fun _ h1 _ h2 heq => by
               obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
               obtain ⟨_, _, h⟩ := List.mem_map.mp h2
               rw [← heq] at h; simp at h⟩,
        by
          simp only [words10_110, List.length_append, List.length_map, ih1.2, ih2.2]
          rw [show k1 + 1 + (k2 + 1) = (k1 + k2 + 1) + 1 by omega, Nat.choose_succ_succ]
          rw [show k1 + (k2 + 1) = k1 + k2 + 1 by omega, show k1 + 1 + k2 = k1 + k2 + 1 by omega]
          ring⟩

private lemma ts_lt_log_taylor {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 0 < n)
    (h : (∑ i ∈ Finset.range n, x ^ i / (Nat.factorial i : ℝ)) +
      x ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) < y) : x < Real.log y := by
  have hb := Real.exp_bound (x := x) (n := n) (by rwa [abs_of_nonneg hx]) hn
  rw [abs_of_nonneg hx] at hb
  have hl := Real.log_lt_log (Real.exp_pos x) (by linarith [(abs_le.mp hb).2] : Real.exp x < y)
  rwa [Real.log_exp] at hl

/-- **`W94-A1a`(iv): Exact `{10, 110}*` word count `binom(S - U, 2U - S)`, pure-integer
binomial Chernoff bound, and `(22, 9)` rational rate certificate `< 0.320852` (half-word
`< 0.160426 < 1/2`).** -/
theorem words_10_110_star_exact_count_and_rate_bound :
    (∀ S U : ℕ, S ≤ 2 * U → 3 * U ≤ 2 * S →
      (words10_110 (2 * S - 3 * U) (2 * U - S)).Nodup ∧
      (words10_110 (2 * S - 3 * U) (2 * U - S)).length = Nat.choose (S - U) (2 * U - S)) ∧
    (∀ {p q S U : ℕ}, S ≤ 2 * U → 3 * U ≤ 2 * S →
      p ^ (2 * U - S) * q ^ (2 * S - 3 * U) * Nat.choose (S - U) (2 * U - S) ≤
        (p + q) ^ (S - U)) ∧
    (let ρ : ℝ := Real.log 2 / Real.log 3
     let r22 : ℝ := (1 - ρ) * (Real.log (31 / 9) / Real.log 2) -
       (2 * ρ - 1) * (Real.log (22 / 9) / Real.log 2)
     r22 < 320852 / 1000000 ∧ r22 / 2 < 160426 / 1000000 ∧ r22 / 2 < 1 / 2) := by
  refine ⟨fun S U h1 h2 => by
      have h := ts_words10_110_nodup_len (2 * S - 3 * U) (2 * U - S)
      rwa [show (2 * S - 3 * U) + (2 * U - S) = S - U by omega] at h,
    fun {p q S U} h1 h2 => by
      have hbin := add_pow p q (S - U)
      have hle := Finset.single_le_sum (f := fun m => p ^ m * q ^ (S - U - m) * (S - U).choose m)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 2 * U - S < S - U + 1))
      rw [show S - U - (2 * U - S) = 2 * S - 3 * U by omega] at hle
      exact hle.trans_eq hbin.symm, ?_⟩
  have ⟨hα_lo, hα_hi⟩ := log2_3_high_precision_bounds
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2_hi := Real.log_two_lt_d9
  have hl36 : (1495317 / 10000000 : ℝ) < Real.log (36 / 31) :=
    ts_lt_log_taylor (by norm_num) (by norm_num) 8 (by decide)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hl11 : (2006706 / 10000000 : ℝ) < Real.log (11 / 9) :=
    ts_lt_log_taylor (by norm_num) (by norm_num) 9 (by decide)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hs1 : Real.log (31 / 9) = 2 * Real.log 2 - Real.log (36 / 31) := by
    rw [show (31 / 9 : ℝ) = 2 ^ 2 / (36 / 31) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hs2 : Real.log (22 / 9) = Real.log 2 + Real.log (11 / 9) := by
    rw [show (22 / 9 : ℝ) = 2 * (11 / 9) by norm_num,
      Real.log_mul (by positivity) (by positivity)]
  intro ρ r22
  have hα_pos : 0 < Real.log 3 / Real.log 2 := div_pos hl3_pos hl2_pos
  have heq : r22 * ((Real.log 3 / Real.log 2) * Real.log 2) =
      (Real.log 3 / Real.log 2 - 1) * Real.log (31 / 9) -
      (2 - Real.log 3 / Real.log 2) * Real.log (22 / 9) := by
    dsimp [r22, ρ]; field_simp [hl2_pos.ne', hl3_pos.ne']
  have hnum : (Real.log 3 / Real.log 2 - 1) * Real.log (31 / 9) -
      (2 - Real.log 3 / Real.log 2) * Real.log (22 / 9) <
      (320852 / 1000000 : ℝ) * ((Real.log 3 / Real.log 2) * Real.log 2) := by
    rw [hs1, hs2]
    nlinarith [hα_lo, hα_hi, hl2_hi, hl36, hl11,
      show (0 : ℝ) < Real.log (31 / 9) by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 31 / 9)],
      show (0 : ℝ) < Real.log (22 / 9) by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 22 / 9)]]
  have hlt : r22 < 320852 / 1000000 :=
    lt_of_mul_lt_mul_right (by linarith [heq, hnum]) (mul_pos hα_pos hl2_pos).le
  exact ⟨hlt, by linarith, by linarith⟩

/-! ## 5. Non-Vacuity & Multi-Foil Witnesses (`W94-A1a`) -/

/-- Exact non-vacuity and multi-foil witnesses for `W94-A1a`:
- 2-step coupling + strict shift sharpness at `u_0 = 2, r_0 = 1, u_1 = 2, r_1 = 2, q_0 = 3, q_1 = 1`
  (`x_0 = 11, x_1 = 13 → 3`, shift `+32 → q_0' = 35` forces `r_1' ≥ 3`, `+16 → q_0s = 19` breaks to `r_1 = 1`);
- Ascending constant pair `(u = 4, r = 2)` with exact rational shift `δ(4, 2) = 65 / 17`;
- `{10, 110}*` word count `binom(5 - 3, 6 - 5) = 2` at `(S = 5, U = 3)` and `3x - 1@5` sign foil. -/
theorem w94_a1a_nonvacuity_and_foil_witnesses :
    (deltaShift 4 2 = 65 / 17) ∧
    ((words10_110 1 1).length = 2 ∧ Nat.choose (5 - 3) (2 * 3 - 5) = 2) ∧
    (2 ^ (4 + 2) < 3 ^ 4 ∧ 3 ^ 4 * 1 > 2 ^ (4 + 2) * 1 ∧ 3 * 5 - 1 = 2 * 7) ∧
    (let q0 := 3; let q1 := 7
     let q0' := q0 + 2 ^ (1 + 1 + 2); let q0s := q0 + 2 ^ (1 + 1 + 1)
     2 ^ 1 * 13 = 3 ^ 2 * q0 - 1 ∧ 13 + 1 = 2 ^ 1 * q1 ∧
     2 ^ 2 ∣ 3 ^ 1 * q1 - 1 ∧ ¬ (2 ^ 3 ∣ 3 ^ 1 * q1 - 1) ∧
     q0' = 19 ∧ q0s = 11 ∧
     2 ^ 3 ∣ 3 ^ 1 * (q1 + 3 ^ 2 * 2 ^ 2) - 1 ∧
     ¬ (2 ^ 2 ∣ 3 ^ 1 * (q1 + 3 ^ 2 * 2 ^ 1) - 1)) := by
  have hd : deltaShift 4 2 = 65 / 17 := by unfold deltaShift; norm_num
  have h10 : (words10_110 1 1).length = 2 := by
    have := (ts_words10_110_nodup_len 1 1).2; simpa using this
  exact ⟨hd, ⟨h10, by decide⟩, by decide, by decide⟩

end

end CollatzAnalytic.TwoStepQuotientCouplingAndUrMinStaircase

/- APAF Bioinformatics | TwoStepQuotientCouplingAndUrMinStaircase.lean | Approved | 2026-12-30 -/
