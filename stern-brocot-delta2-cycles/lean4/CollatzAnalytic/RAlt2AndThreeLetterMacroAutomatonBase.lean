/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase

/-!
# `R_alt = 2` Finiteness & Three-Letter `{10, 110, 1110}*` Automaton (`SB #751` File 1)

Standalone pure-Mathlib, zero-axiom formalisation of `W98-C1a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero direct `MeasureTheory`, zero direct `Padic`,
zero `maxHeartbeats`/`maxRecDepth`, zero `sorryAx`, zero `Lean.ofReduceBool`;
excludes `W98-C1b` per Pattern #9; `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`). Reconciles `W98-CAVEAT-1`, `W98-CAVEAT-2`, `W98-CAVEAT-5`:

1. `R_alt = 2` `L_1` bound (`4.5126 < coef < 4.51277`), Cramer cancellations & `HasTwoLogMeasure 9 C₉` finiteness (`S ≤ 368` at `(1, 1)`, `W98-CAVEAT-5`).
2. `1^u 0` exit mod-3 invariance `x' ≡ c [ZMOD 3]` for all `u ≥ 1` and odd `c`.
3. `{10, 110, 1110}*` coupled `(2, 3)`-adic automaton, valuation locks (`¬ 3 ∣ c`, `z_prev ≡ c [ZMOD 3]`, `W98-CAVEAT-2`), and `Matrix.det = 11 D`.
4. Complete `(1110)^q (10)^s` exclusion (`11 D p = 5 c (27^q - 16^q)`, `D n = 5 c (4^s - 3^s)`, `20 q < 11 s`, `s ≤ 41`, `W98-CAVEAT-1`), separating `3x + 13 @ 283`.
5. Three-letter MiM growth constant `1.104 < gammaThree < 1.105` and rate `10.0 < 1 / ln(gammaThree) < 10.2`.
-/

namespace CollatzAnalytic.RAlt2AndThreeLetterMacroAutomatonBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase
open CollatzAnalytic.CyclicReturnBoundedDropBase

/-! ## 1. Shared Exported Helpers -/

/-- Exact `exp` lower bound `3^U * (S log 2 - U log 3) ≤ 2^S - 3^U` when `3^U < 2^S`. -/
lemma pow_two_sub_three_ge_log_gap (S U : ℕ) (hcyc : 3 ^ U < 2 ^ S) :
    (3 : ℝ) ^ U * ((S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3) ≤ ((2 ^ S - 3 ^ U : ℕ) : ℝ) := by
  have hrat : (2 : ℝ) ^ S / (3 : ℝ) ^ U = Real.exp ((S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3) := by
    rw [Real.exp_sub, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have hexp := Real.add_one_le_exp ((S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3); rw [← hrat] at hexp
  have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ U)
  have hc : (3 : ℝ) ^ U * ((2 : ℝ) ^ S / (3 : ℝ) ^ U) = (2 : ℝ) ^ S := by field_simp [show (3 : ℝ) ^ U ≠ 0 by positivity]
  rw [Nat.cast_sub hcyc.le]; push_cast; rw [mul_add, hc, mul_one] at hmul; linarith

/-- Exact `padicValNat` evaluation from `p^k ∣ n` and `¬ p^(k+1) ∣ n`. -/
lemma padicValNat_eq_of_dvd_not_dvd {p n k : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0)
    (hd : p ^ k ∣ n) (hnd : ¬ p ^ (k + 1) ∣ n) : padicValNat p n = k := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [Nat.padicValNat_def, ← Nat.factorization_def n hp]
  have hge := (hp.pow_dvd_iff_le_factorization hn).mp hd
  have hlt : n.factorization p < k + 1 := by by_contra hg; push Not at hg; exact hnd ((hp.pow_dvd_iff_le_factorization hn).mpr hg)
  omega

/-- Exact `R_alt = 2` `L_1` coefficient `1 + 2α/3 + 2/α + 3/α^2`. -/
def rAlt2L1Coeff : ℝ := let α : ℝ := Real.log 3 / Real.log 2; 1 + 2 * α / 3 + 2 / α + 3 / α ^ 2

/-- Three-letter bidirectional MiM constant `exp(ln(3α/4) ln(2/α) / ln(3/2))`. -/
def gammaThree : ℝ :=
  let α : ℝ := Real.log 3 / Real.log 2
  Real.exp (Real.log (3 * α / 4) * Real.log (2 / α) / Real.log (3 / 2))

private lemma ralt2_coeff_bounds : (4.5126 : ℝ) < rAlt2L1Coeff ∧ rAlt2L1Coeff < 4.51277 := by
  have hα := alpha_log2_three_bounds; set α : ℝ := Real.log 3 / Real.log 2
  have hlo : (1.58495 : ℝ) < α := by dsimp [α]; linarith [hα.1]
  have hhi : α < (1.58498 : ℝ) := by dsimp [α]; linarith [hα.2]
  have hαp : 0 < α := by linarith
  have h2a_lo : (1.26184 : ℝ) < 2 / α := (lt_div_iff₀ hαp).mpr (by nlinarith)
  have h2a_hi : 2 / α < (1.26187 : ℝ) := (div_lt_iff₀ hαp).mpr (by nlinarith)
  have h3a_lo : (1.19417 : ℝ) < 3 / α ^ 2 := (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
  have h3a_hi : 3 / α ^ 2 < (1.19424 : ℝ) := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have h23_lo : (1.05663 : ℝ) < 2 * α / 3 := by linarith
  have h23_hi : 2 * α / 3 < (1.05666 : ℝ) := by linarith
  change (4.5126 : ℝ) < 1 + 2 * α / 3 + 2 / α + 3 / α ^ 2 ∧ 1 + 2 * α / 3 + 2 / α + 3 / α ^ 2 < 4.51277
  constructor <;> linarith

private lemma ralt2_nat_369_bound : (369 : ℕ) ^ 10 + 10 < 39 * (2 ^ 20) ^ 4 := by
  have h1 : (369 : ℕ) ^ 2 = 136161 := by decide
  have h2 : (136161 : ℕ) ^ 2 < 1854 * 10 ^ 7 := by decide
  have h3 : (369 : ℕ) ^ 4 < 1854 * 10 ^ 7 := by rw [show (369 : ℕ) ^ 4 = ((369 : ℕ) ^ 2) ^ 2 by ring, h1]; exact h2
  have h4 : (369 : ℕ) ^ 8 < (1854 * 10 ^ 7) ^ 2 := by rw [show (369 : ℕ) ^ 8 = ((369 : ℕ) ^ 4) ^ 2 by ring]; exact Nat.pow_lt_pow_left h3 (by decide)
  have h5 : (369 : ℕ) ^ 10 < (1854 * 10 ^ 7) ^ 2 * 136161 := by rw [show (369 : ℕ) ^ 10 = (369 : ℕ) ^ 8 * (369 : ℕ) ^ 2 by ring, h1]; exact Nat.mul_lt_mul_of_pos_right h4 (by decide)
  rw [show (2 ^ 20 : ℕ) = 1048576 by decide]
  exact lt_of_lt_of_le (Nat.add_lt_add_right h5 10) (by decide : (1854 * 10 ^ 7) ^ 2 * 136161 + 10 ≤ 39 * (1048576 : ℕ) ^ 4)

private lemma ralt2_log_step_369 (S : ℝ) (hS : 369 ≤ S) :
    rAlt2L1Coeff * (Real.log ((S ^ 10 / 2 + 5) / 6) / Real.log 2) < S := by
  have hcoef := ralt2_coeff_bounds.2; have hl2_gt : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_pos : 0 < Real.log 2 := by linarith
  let g : ℝ → ℝ := fun x => x - 4.51277 * (Real.log ((x ^ 10 / 2 + 5) / 6) / Real.log 2)
  have hg369 : 0 < g 369 := by
    have hlog_step : ∀ (a b : ℝ), 0 < a → 0 < b → a + 10 < 39 * b →
        Real.log ((a / 2 + 5) / 6) < Real.log (2 * b) + Real.log (13 / 8) := fun a b ha hb hab => by
      have h := Real.log_lt_log (by linarith) (show (a / 2 + 5) / 6 < 2 * b * (13 / 8) by linarith)
      rwa [Real.log_mul (by linarith) (by norm_num)] at h
    have hl1 : Real.log (((369 : ℝ) ^ 10 / 2 + 5) / 6) < 81 * Real.log 2 + Real.log (13 / 8) := by
      have h1 : (369 : ℝ) ^ 10 + 10 < 39 * ((2 : ℝ) ^ 20) ^ 4 := by exact_mod_cast ralt2_nat_369_bound
      have hstep := hlog_step ((369 : ℝ) ^ 10) (((2 : ℝ) ^ 20) ^ 4) (pow_pos (by norm_num) 10) (pow_pos (pow_pos (by norm_num) 20) 4) h1
      have h281 : Real.log (2 * ((2 : ℝ) ^ 20) ^ 4) = 81 * Real.log 2 := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 4 (pow_ne_zero 20 (by norm_num))), Real.log_pow, Real.log_pow]; norm_num; ring
      rwa [h281] at hstep
    have hl2 : 4 * Real.log (13 / 8 : ℝ) < 3 * Real.log 2 := by
      have h := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 13 / 8) 4) (show ((13 / 8 : ℝ) ^ (4 : ℕ)) < (2 : ℝ) ^ (3 : ℕ) by norm_num)
      rw [Real.log_pow, Real.log_pow] at h; simpa only [Nat.cast_ofNat] using h
    have hlb : Real.log (((369 : ℝ) ^ 10 / 2 + 5) / 6) / Real.log 2 < 81.75 := by rw [div_lt_iff₀ hl2_pos]; linarith
    dsimp [g]; linarith
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt g (1 - 4.51277 * (10 * t ^ 9 / (t ^ 10 + 10) / Real.log 2)) t := fun t ht => by
    have hp : HasDerivAt (fun x : ℝ => (x ^ 10 / 2 + 5) / 6) (10 * t ^ 9 / 12) t := by
      convert ((((hasDerivAt_pow 10 t).div_const 2).add_const 5).div_const 6) using 1; ring
    have hsub := (hasDerivAt_id t).sub (((hp.log (by positivity)).div_const (Real.log 2)).const_mul 4.51277)
    have hval : 1 - 4.51277 * (10 * t ^ 9 / 12 / ((t ^ 10 / 2 + 5) / 6) / Real.log 2) =
        1 - 4.51277 * (10 * t ^ 9 / (t ^ 10 + 10) / Real.log 2) := by
      field_simp [ht.ne', hl2_pos.ne', (show t ^ 10 + 10 ≠ 0 by positivity)]; ring
    rw [hval] at hsub; exact hsub
  have hmono : MonotoneOn g (Set.Ici 369) := monotoneOn_of_deriv_nonneg (convex_Ici 369)
    (fun t ht => (hderiv t (by linarith [show 369 ≤ t from ht])).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (by linarith [show 369 < t by simpa [interior_Ici] using ht])).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht369 : 369 < t := by simpa [interior_Ici] using ht
      have htp : 0 < t := by linarith
      rw [(hderiv t htp).deriv]
      have hf : 10 * t ^ 9 / (t ^ 10 + 10) < 10 / t := by rw [div_lt_div_iff₀ (by positivity) htp]; nlinarith [pow_pos htp 9]
      have hf2 : 10 * t ^ 9 / (t ^ 10 + 10) / Real.log 2 < 10 / (t * Real.log 2) := by
        rw [div_div]; exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [(div_lt_div_iff₀ (by positivity) htp).mp hf, hl2_pos])
      have hbd : 4.51277 * (10 / (t * Real.log 2)) < 1 := by
        rw [show 4.51277 * (10 / (t * Real.log 2)) = 45.1277 / (t * Real.log 2) by ring, div_lt_one (by positivity)]; nlinarith [hl2_gt, ht369]
      nlinarith)
  have hgS : 0 < g S := lt_of_lt_of_le hg369 (hmono (by simp : (369 : ℝ) ∈ Set.Ici 369) hS hS)
  have hlp : 0 ≤ Real.log ((S ^ 10 / 2 + 5) / 6) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 369) hS 10, (show (100 : ℝ) < (369 : ℝ) ^ 10 by norm_num)])) hl2_pos.le
  dsimp [g] at hgS; nlinarith [hcoef, hlp, hgS]

private lemma ralt2_l1_leg1 {r1 s1 x1 y1 m1 n1 c : ℕ}
    (hc : 1 ≤ c) (hm1 : 1 ≤ m1) (hn1 : 1 ≤ n1)
    (hxm1 : x1 + 5 * c = 6 * 8 ^ r1 * m1) (hym1 : y1 + 5 * c = 6 * 9 ^ r1 * m1)
    (hyn1 : y1 - c = 6 * 4 ^ s1 * n1) :
    let L1 : ℝ := Real.log (((x1 + 5 * c : ℕ) : ℝ) / 6) / Real.log 2
    let α : ℝ := Real.log 3 / Real.log 2
    3 * (r1 : ℝ) ≤ L1 ∧ 2 * (s1 : ℝ) < (2 * α / 3) * L1 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num); have hα := alpha_log2_three_bounds
  set α : ℝ := Real.log 3 / Real.log 2; set L1 : ℝ := Real.log (((x1 + 5 * c : ℕ) : ℝ) / 6) / Real.log 2
  have hxp1 : (0 : ℝ) < ((x1 + 5 * c : ℕ) : ℝ) / 6 := div_pos (by exact_mod_cast (by rw [hxm1]; positivity : 0 < x1 + 5 * c)) (by norm_num)
  have h3r1 : 3 * (r1 : ℝ) ≤ L1 := by
    dsimp [L1]; rw [le_div_iff₀ hl2]
    have h8 : (2 : ℝ) ^ (3 * r1) ≤ ((x1 + 5 * c : ℕ) : ℝ) / 6 := by
      have hr : ((x1 + 5 * c : ℕ) : ℝ) / 6 = (8 : ℝ) ^ r1 * (m1 : ℝ) := by
        have h : ((x1 + 5 * c : ℕ) : ℝ) = 6 * (8 : ℝ) ^ r1 * (m1 : ℝ) := by exact_mod_cast hxm1
        rw [h]; ring
      rw [hr, show (2 : ℝ) ^ (3 * r1) = (8 : ℝ) ^ r1 by rw [pow_mul]; norm_num]
      exact le_mul_of_one_le_right (pow_nonneg (by norm_num) r1) (by exact_mod_cast hm1)
    have h := Real.log_le_log (pow_pos (by norm_num) (3 * r1)) h8; rw [Real.log_pow] at h
    exact (by push_cast; rfl : ((3 * r1 : ℕ) : ℝ) * Real.log 2 = 3 * (r1 : ℝ) * Real.log 2) ▸ h
  have hLy1 : Real.log (((y1 + 5 * c : ℕ) : ℝ) / 6) / Real.log 2 ≤ (2 * α / 3) * L1 := by
    have heq : ((y1 + 5 * c : ℕ) : ℝ) / 6 = ((9 : ℝ) / 8) ^ r1 * (((x1 + 5 * c : ℕ) : ℝ) / 6) := by
      have hx : ((x1 + 5 * c : ℕ) : ℝ) = 6 * (8 : ℝ) ^ r1 * (m1 : ℝ) := by exact_mod_cast hxm1
      have hy : ((y1 + 5 * c : ℕ) : ℝ) = 6 * (9 : ℝ) ^ r1 * (m1 : ℝ) := by exact_mod_cast hym1
      rw [hx, hy, div_pow]; field_simp [pow_ne_zero r1 (by norm_num : (8 : ℝ) ≠ 0)]
    have hL : Real.log (((y1 + 5 * c : ℕ) : ℝ) / 6) / Real.log 2 = L1 + (r1 : ℝ) * (2 * α - 3) := by
      dsimp [L1, α]; rw [heq, Real.log_mul (pow_ne_zero r1 (by norm_num)) hxp1.ne', Real.log_pow,
        Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num,
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
      field_simp [hl2.ne']; ring
    have h23 : 0 < 2 * α - 3 := by dsimp [α]; linarith [hα.1]
    have hmul : 3 * (r1 : ℝ) * ((2 * α - 3) / 3) ≤ L1 * ((2 * α - 3) / 3) := mul_le_mul_of_nonneg_right h3r1 (by linarith)
    linarith [hL, hmul, show 3 * (r1 : ℝ) * ((2 * α - 3) / 3) = (r1 : ℝ) * (2 * α - 3) by ring, show L1 + L1 * ((2 * α - 3) / 3) = (2 * α / 3) * L1 by ring]
  have h2s1 : 2 * (s1 : ℝ) < (2 * α / 3) * L1 := by
    have hgt : 6 * 4 ^ s1 < y1 + 5 * c := by
      have : 6 * 4 ^ s1 ≤ y1 - c := by rw [hyn1]; nlinarith
      omega
    have h4 : (2 : ℝ) ^ (2 * s1) < ((y1 + 5 * c : ℕ) : ℝ) / 6 := by
      rw [show (2 : ℝ) ^ (2 * s1) = (4 : ℝ) ^ s1 by rw [pow_mul]; norm_num]
      exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr (by exact_mod_cast (by linarith : 4 ^ s1 * 6 < y1 + 5 * c))
    have h := Real.log_lt_log (pow_pos (by norm_num) (2 * s1)) h4; rw [Real.log_pow] at h
    exact lt_of_lt_of_le ((lt_div_iff₀ hl2).mpr ((by push_cast; rfl : ((2 * s1 : ℕ) : ℝ) * Real.log 2 = 2 * (s1 : ℝ) * Real.log 2) ▸ h)) hLy1
  exact ⟨h3r1, h2s1⟩

private lemma ralt2_l1_step_proof
    (r1 s1 r2 s2 x1 y1 x2 y2 m1 n1 m2 n2 c : ℕ)
    (hc : 1 ≤ c) (hx1 : c < x1) (_hr1 : 1 ≤ r1) (_hs1 : 1 ≤ s1) (_hr2 : 1 ≤ r2) (hs2 : 1 ≤ s2)
    (hm1 : 1 ≤ m1) (hn1 : 1 ≤ n1) (hm2 : 1 ≤ m2) (hn2 : 1 ≤ n2)
    (hxm1 : x1 + 5 * c = 6 * 8 ^ r1 * m1) (hym1 : y1 + 5 * c = 6 * 9 ^ r1 * m1)
    (hyn1 : y1 - c = 6 * 4 ^ s1 * n1) (_hxn1 : x2 - c = 6 * 3 ^ s1 * n1)
    (_hxm2 : x2 + 5 * c = 6 * 8 ^ r2 * m2) (hym2 : y2 + 5 * c = 6 * 9 ^ r2 * m2)
    (hyn2 : y2 - c = 6 * 4 ^ s2 * n2) (hxn2 : x1 - c = 6 * 3 ^ s2 * n2) :
    let L1 : ℝ := Real.log (((x1 + 5 * c : ℕ) : ℝ) / 6) / Real.log 2
    let α : ℝ := Real.log 3 / Real.log 2
    3 * (r1 : ℝ) ≤ L1 ∧ 2 * (s1 : ℝ) < (2 * α / 3) * L1 ∧
    2 * (s2 : ℝ) < (2 / α) * L1 ∧ 3 * (r2 : ℝ) < (3 / α ^ 2) * L1 ∧
    ((3 * r1 + 2 * s1 + 3 * r2 + 2 * s2 : ℕ) : ℝ) < rAlt2L1Coeff * L1 := by
  obtain ⟨h3r1, h2s1⟩ := ralt2_l1_leg1 hc hm1 hn1 hxm1 hym1 hyn1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num); have hα := alpha_log2_three_bounds
  set α : ℝ := Real.log 3 / Real.log 2; have hαp : 0 < α := by dsimp [α]; linarith [hα.1]
  set L1 : ℝ := Real.log (((x1 + 5 * c : ℕ) : ℝ) / 6) / Real.log 2
  have hxp1 : (0 : ℝ) < ((x1 + 5 * c : ℕ) : ℝ) / 6 := div_pos (by exact_mod_cast (by omega : 0 < x1 + 5 * c)) (by norm_num)
  have hyp2 : (0 : ℝ) < ((y2 + 5 * c : ℕ) : ℝ) / 6 := div_pos (by exact_mod_cast (by rw [hym2]; positivity : 0 < y2 + 5 * c)) (by norm_num)
  have hs2a : (s2 : ℝ) * α < L1 := by
    have hgt : 6 * 3 ^ s2 < x1 + 5 * c := by
      have : 6 * 3 ^ s2 ≤ x1 - c := by rw [hxn2]; nlinarith
      omega
    have h3 : (3 : ℝ) ^ s2 < ((x1 + 5 * c : ℕ) : ℝ) / 6 :=
      (lt_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr (by exact_mod_cast (by linarith : 3 ^ s2 * 6 < x1 + 5 * c))
    have h := Real.log_lt_log (pow_pos (by norm_num) s2) h3; rw [Real.log_pow] at h
    dsimp [L1, α]; rw [show (s2 : ℝ) * (Real.log 3 / Real.log 2) = (s2 : ℝ) * Real.log 3 / Real.log 2 by ring]
    exact div_lt_div_of_pos_right h hl2
  have h2s2 : 2 * (s2 : ℝ) < (2 / α) * L1 := by
    have := (lt_div_iff₀ hαp).mpr hs2a; rw [show 2 / α * L1 = 2 * (L1 / α) by ring]; linarith
  have hLy2 : Real.log (((y2 + 5 * c : ℕ) : ℝ) / 6) / Real.log 2 < (2 / α) * L1 := by
    have hcy2 : c ≤ y2 := by by_contra hlt'; have : y2 - c = 0 := by omega
                             rw [this] at hyn2; exact absurd hyn2.symm (by positivity)
    have hlt : ((y2 + 5 * c : ℕ) : ℝ) / 6 < ((4 : ℝ) / 3) ^ s2 * (((x1 + 5 * c : ℕ) : ℝ) / 6) := by
      have hc1 : ((y2 + 5 * c : ℕ) : ℝ) / 6 = (4 : ℝ) ^ s2 * (n2 : ℝ) + (c : ℝ) := by
        have : (y2 : ℤ) + 5 * c = 6 * ((4 : ℤ) ^ s2 * n2 + c) := by zify [hcy2] at hyn2; linarith
        have hr : (y2 : ℝ) + 5 * (c : ℝ) = 6 * ((4 : ℝ) ^ s2 * (n2 : ℝ) + (c : ℝ)) := by exact_mod_cast this
        rw [Nat.cast_add, Nat.cast_mul]; push_cast; linarith
      have hc2 : ((x1 + 5 * c : ℕ) : ℝ) / 6 = (3 : ℝ) ^ s2 * (n2 : ℝ) + (c : ℝ) := by
        have : (x1 : ℤ) + 5 * c = 6 * ((3 : ℤ) ^ s2 * n2 + c) := by zify [hx1.le] at hxn2; linarith
        have hr : (x1 : ℝ) + 5 * (c : ℝ) = 6 * ((3 : ℝ) ^ s2 * (n2 : ℝ) + (c : ℝ)) := by exact_mod_cast this
        rw [Nat.cast_add, Nat.cast_mul]; push_cast; linarith
      rw [hc1, hc2, div_pow, mul_add, show (4 : ℝ) ^ s2 / (3 : ℝ) ^ s2 * ((3 : ℝ) ^ s2 * (n2 : ℝ)) =
          (4 : ℝ) ^ s2 * (n2 : ℝ) by field_simp [pow_ne_zero s2 (by norm_num : (3 : ℝ) ≠ 0)]]
      have hrat : (1 : ℝ) < (4 : ℝ) ^ s2 / (3 : ℝ) ^ s2 :=
        (one_lt_div (pow_pos (by norm_num) s2)).mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hs2))
      exact add_lt_add_right (lt_mul_of_one_lt_left (by exact_mod_cast hc) hrat) _
    have hl43 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlog := Real.log_lt_log hyp2 hlt; rw [Real.log_mul (pow_ne_zero s2 (by norm_num)) hxp1.ne', Real.log_pow, hl43] at hlog
    have hLy : Real.log (((y2 + 5 * c : ℕ) : ℝ) / 6) / Real.log 2 < L1 + (s2 : ℝ) * (2 - α) := by
      dsimp [L1, α]; rw [div_lt_iff₀ hl2]
      have hrew : (Real.log (((x1 + 5 * c : ℕ) : ℝ) / 6) / Real.log 2 + (s2 : ℝ) * (2 - Real.log 3 / Real.log 2)) * Real.log 2 =
          (s2 : ℝ) * (2 * Real.log 2 - Real.log 3) + Real.log (((x1 + 5 * c : ℕ) : ℝ) / 6) := by field_simp [hl2.ne']; ring
      linarith
    have hlin : L1 + L1 / α * (2 - α) = 2 / α * L1 := by field_simp [hαp.ne']; ring
    have hmul := mul_lt_mul_of_pos_right ((lt_div_iff₀ hαp).mpr hs2a) (show 0 < 2 - α by dsimp [α]; linarith [hα.2])
    exact lt_trans hLy (by rw [← hlin]; exact add_lt_add_right hmul L1)
  have h3r2 : 3 * (r2 : ℝ) < (3 / α ^ 2) * L1 := by
    have h9 : (9 : ℝ) ^ r2 ≤ ((y2 + 5 * c : ℕ) : ℝ) / 6 := by
      have hr : ((y2 + 5 * c : ℕ) : ℝ) / 6 = (9 : ℝ) ^ r2 * (m2 : ℝ) := by
        have h : ((y2 + 5 * c : ℕ) : ℝ) = 6 * (9 : ℝ) ^ r2 * (m2 : ℝ) := by exact_mod_cast hym2
        rw [h]; ring
      rw [hr]; exact le_mul_of_one_le_right (pow_nonneg (by norm_num) r2) (by exact_mod_cast hm2)
    have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 9) r2) h9
    have hlog9 : Real.log ((9 : ℝ) ^ r2) = (2 * (r2 : ℝ)) * Real.log 3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, Real.log_pow]; push_cast; ring
    rw [hlog9] at h
    have hle : 2 * (r2 : ℝ) * α ≤ Real.log (((y2 + 5 * c : ℕ) : ℝ) / 6) / Real.log 2 := by
      rw [le_div_iff₀ hl2]
      have hrew : 2 * (r2 : ℝ) * α * Real.log 2 = 2 * (r2 : ℝ) * Real.log 3 := by dsimp [α]; field_simp [hl2.ne']
      exact hrew.symm ▸ h
    have hlt : (r2 : ℝ) < L1 / α ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hαp 2)]
      have h2 := mul_lt_mul_of_pos_right (lt_of_le_of_lt hle hLy2) hαp
      have hL : 2 * (r2 : ℝ) * α * α = 2 * ((r2 : ℝ) * α ^ 2) := by ring
      have hR : 2 / α * L1 * α = 2 * L1 := by field_simp [hαp.ne']
      rw [hL, hR] at h2; exact lt_of_mul_lt_mul_left h2 (by norm_num : (0 : ℝ) ≤ 2)
    exact (show 3 * (L1 / α ^ 2) = 3 / α ^ 2 * L1 by ring) ▸ mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 3)
  refine ⟨h3r1, h2s1, h2s2, h3r2, ?_⟩
  change ((3 * r1 + 2 * s1 + 3 * r2 + 2 * s2 : ℕ) : ℝ) < (1 + 2 * α / 3 + 2 / α + 3 / α ^ 2) * L1
  have hsum : ((3 * r1 + 2 * s1 + 3 * r2 + 2 * s2 : ℕ) : ℝ) = 3 * (r1 : ℝ) + 2 * (s1 : ℝ) + 3 * (r2 : ℝ) + 2 * (s2 : ℝ) := by push_cast; ring
  have hcoeff : (1 + 2 * α / 3 + 2 / α + 3 / α ^ 2) * L1 = L1 + (2 * α / 3) * L1 + (3 / α ^ 2) * L1 + (2 / α) * L1 := by ring
  rw [hsum, hcoeff]; exact add_lt_add (add_lt_add (add_lt_add_of_le_of_lt h3r1 h2s1) h3r2) h2s2

/-! ## 2. `R_alt = 2` Elementary `L_1` Bound, Cramer Cancellations & Finiteness (`W98-C1a`(i)) -/

/-- **`W98-C1a`(i): `R_alt = 2` elementary `L_1` bound, Cramer cancellations & effective
finiteness (`W98-CAVEAT-5`).** -/
theorem ralt2_l1_bound_and_effective_finiteness :
    ((4.5126 : ℝ) < rAlt2L1Coeff ∧ rAlt2L1Coeff < 4.51277) ∧
    (∀ (r1 s1 r2 s2 x1 y1 x2 y2 m1 n1 m2 n2 c : ℕ),
      1 ≤ c → c < x1 → 1 ≤ r1 → 1 ≤ s1 → 1 ≤ r2 → 1 ≤ s2 →
      1 ≤ m1 → 1 ≤ n1 → 1 ≤ m2 → 1 ≤ n2 →
      x1 + 5 * c = 6 * 8 ^ r1 * m1 → y1 + 5 * c = 6 * 9 ^ r1 * m1 →
      y1 - c = 6 * 4 ^ s1 * n1 → x2 - c = 6 * 3 ^ s1 * n1 →
      x2 + 5 * c = 6 * 8 ^ r2 * m2 → y2 + 5 * c = 6 * 9 ^ r2 * m2 →
      y2 - c = 6 * 4 ^ s2 * n2 → x1 - c = 6 * 3 ^ s2 * n2 →
      let L1 : ℝ := Real.log (((x1 + 5 * c : ℕ) : ℝ) / 6) / Real.log 2
      let α : ℝ := Real.log 3 / Real.log 2
      3 * (r1 : ℝ) ≤ L1 ∧ 2 * (s1 : ℝ) < (2 * α / 3) * L1 ∧
      2 * (s2 : ℝ) < (2 / α) * L1 ∧ 3 * (r2 : ℝ) < (3 / α ^ 2) * L1 ∧
      ((3 * r1 + 2 * s1 + 3 * r2 + 2 * s2 : ℕ) : ℝ) < rAlt2L1Coeff * L1) ∧
    (∀ {C₉ : ℝ} {S U c x1 Cw : ℕ},
      HasTwoLogMeasure 9 C₉ → 1 ≤ c → 1 ≤ S → U ≤ S → 3 ^ U < 2 ^ S →
      (2 ^ S - 3 ^ U) * x1 = c * Cw → (Cw : ℝ) / (3 : ℝ) ^ U < (S : ℝ) / 2 →
      (x1 : ℝ) < C₉ * ((S : ℝ) / 2) * (c : ℝ) * (S : ℝ) ^ 9) ∧
    (∀ (r1 s1 r2 s2 : ℕ) (m1 n1 m2 n2 c : ℤ),
      0 < c → 1 ≤ r1 → 1 ≤ s1 → 1 ≤ r2 → 1 ≤ s2 →
      (9 : ℤ) ^ r1 * m1 - (4 : ℤ) ^ s1 * n1 = c → (8 : ℤ) ^ r2 * m2 - (3 : ℤ) ^ s1 * n1 = c →
      (9 : ℤ) ^ r2 * m2 - (4 : ℤ) ^ s2 * n2 = c → (8 : ℤ) ^ r1 * m1 - (3 : ℤ) ^ s2 * n2 = c →
      let D : ℝ := (2 : ℝ) ^ (2 * (s1 + s2) + 3 * (r1 + r2)) - (3 : ℝ) ^ ((s1 + s2) + 2 * (r1 + r2))
      let threeU : ℝ := (3 : ℝ) ^ ((s1 + s2) + 2 * (r1 + r2))
      D * (n1 : ℝ) / threeU < ((c : ℝ) / (3 : ℝ) ^ s1) * (((8 : ℝ) / 9) ^ r2 * ((4 : ℝ) / 3) ^ s2 + 1) ∧
      D * (m1 : ℝ) / threeU < (c : ℝ) * (((4 : ℝ) / 3) ^ s1 / (9 : ℝ) ^ r1) * (((8 : ℝ) / 9) ^ r2 * ((4 : ℝ) / 3) ^ s2 + 1)) ∧
    (∀ S : ℕ, 369 ≤ S → rAlt2L1Coeff * (Real.log ((((S : ℝ) ^ 10 / 2 + 5) / 6)) / Real.log 2) < (S : ℝ)) ∧
    (∀ (C₉ : ℝ) (c : ℕ), 0 < C₉ → 1 ≤ c →
      ∃ Smax : ℝ, 2 ≤ Smax ∧ ∀ S : ℝ, Smax ≤ S →
        rAlt2L1Coeff * (Real.log ((C₉ * (S / 2) * (c : ℝ) * S ^ 9 + 5 * (c : ℝ)) / 6) / Real.log 2) < S) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨ralt2_coeff_bounds, ralt2_l1_step_proof, ?_, ?_, fun S hS => ralt2_log_step_369 S (by exact_mod_cast hS), ?_⟩
  · intro C₉ S U c x1 Cw hmeas hc hS hUS hcyc hDx hCr
    have hlp : 0 < (S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 := by
      have h := Real.log_lt_log (by positivity) (by exact_mod_cast hcyc : (3 : ℝ) ^ U < (2 : ℝ) ^ S); rw [Real.log_pow, Real.log_pow] at h; linarith
    have hm := hmeas.2.2 S U hS hUS
    rw [abs_of_pos hlp, show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) from Real.rpow_natCast _ 9] at hm
    have hD_lb : (3 : ℝ) ^ U ≤ ((2 ^ S - 3 ^ U : ℕ) : ℝ) * (C₉ * (S : ℝ) ^ 9) := by
      have h1 := mul_le_mul_of_nonneg_right (pow_two_sub_three_ge_log_gap S U hcyc) (mul_nonneg hmeas.2.1.le (pow_nonneg (Nat.cast_nonneg S) 9))
      have h2 := mul_le_mul_of_nonneg_left hm (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) U)
      calc (3 : ℝ) ^ U = (3 : ℝ) ^ U * 1 := (mul_one _).symm
        _ ≤ (3 : ℝ) ^ U * (((S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3) * (C₉ * (S : ℝ) ^ 9)) := h2
        _ = (3 : ℝ) ^ U * ((S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3) * (C₉ * (S : ℝ) ^ 9) := by ring
        _ ≤ ((2 ^ S - 3 ^ U : ℕ) : ℝ) * (C₉ * (S : ℝ) ^ 9) := h1
    have hD_pos : (0 : ℝ) < ((2 ^ S - 3 ^ U : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hcyc
    have hDxr : ((2 ^ S - 3 ^ U : ℕ) : ℝ) * (x1 : ℝ) = (c : ℝ) * (Cw : ℝ) := by exact_mod_cast hDx
    have hC_lt : (Cw : ℝ) < ((S : ℝ) / 2) * (3 : ℝ) ^ U := (div_lt_iff₀ (by positivity)).mp hCr
    exact lt_of_mul_lt_mul_left (calc
      ((2 ^ S - 3 ^ U : ℕ) : ℝ) * (x1 : ℝ) = (c : ℝ) * (Cw : ℝ) := hDxr
      _ < (c : ℝ) * (((S : ℝ) / 2) * (3 : ℝ) ^ U) := mul_lt_mul_of_pos_left hC_lt (by exact_mod_cast hc)
      _ ≤ (c : ℝ) * (((S : ℝ) / 2) * (((2 ^ S - 3 ^ U : ℕ) : ℝ) * (C₉ * (S : ℝ) ^ 9))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD_lb (by positivity)) (by positivity)
      _ = ((2 ^ S - 3 ^ U : ℕ) : ℝ) * (C₉ * ((S : ℝ) / 2) * (c : ℝ) * (S : ℝ) ^ 9) := by ring) hD_pos.le
  · intro r1 s1 r2 s2 m1 n1 m2 n2 c hc _hr1 _hs1 _hr2 _hs2 h1 h2 h3 h4
    have hcr := b2_ralt_1_2_cramer_formulas.2 r1 s1 r2 s2 m1 n1 m2 n2 c h1 h2 h3 h4
    have h3_eq : (3 : ℝ) ^ ((s1 + s2) + 2 * (r1 + r2)) = (3 : ℝ) ^ s1 * (3 : ℝ) ^ s2 * (9 : ℝ) ^ r1 * (9 : ℝ) ^ r2 := by
      rw [show (s1 + s2) + 2 * (r1 + r2) = s1 + s2 + 2 * r1 + 2 * r2 by omega]; simp only [pow_add, pow_mul]; norm_num
    have hcr_m : ((2 : ℝ) ^ (2 * (s1 + s2) + 3 * (r1 + r2)) - (3 : ℝ) ^ ((s1 + s2) + 2 * (r1 + r2))) * (m1 : ℝ) =
        (c : ℝ) * ((4 : ℝ) ^ s1 * (8 : ℝ) ^ r2 * ((4 : ℝ) ^ s2 - (3 : ℝ) ^ s2) + (3 : ℝ) ^ s2 * (9 : ℝ) ^ r2 * ((4 : ℝ) ^ s1 - (3 : ℝ) ^ s1)) := by exact_mod_cast hcr.1
    have hcr_n : ((2 : ℝ) ^ (2 * (s1 + s2) + 3 * (r1 + r2)) - (3 : ℝ) ^ ((s1 + s2) + 2 * (r1 + r2))) * (n1 : ℝ) =
        (c : ℝ) * ((8 : ℝ) ^ r2 * (4 : ℝ) ^ s2 * ((9 : ℝ) ^ r1 - (8 : ℝ) ^ r1) + (9 : ℝ) ^ r1 * (3 : ℝ) ^ s2 * ((9 : ℝ) ^ r2 - (8 : ℝ) ^ r2)) := by exact_mod_cast hcr.2
    have hcr' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    constructor
    · rw [hcr_n, h3_eq, div_lt_iff₀ (by positivity)]
      have heq : (c : ℝ) / (3 : ℝ) ^ s1 * (((8 : ℝ) / 9) ^ r2 * ((4 : ℝ) / 3) ^ s2 + 1) * ((3 : ℝ) ^ s1 * (3 : ℝ) ^ s2 * (9 : ℝ) ^ r1 * (9 : ℝ) ^ r2) =
          (c : ℝ) * ((8 : ℝ) ^ r2 * (4 : ℝ) ^ s2 * (9 : ℝ) ^ r1 + (9 : ℝ) ^ r1 * (3 : ℝ) ^ s2 * (9 : ℝ) ^ r2) := by
        rw [div_pow, div_pow]; field_simp [show (3 : ℝ) ^ s1 ≠ 0 by positivity, show (3 : ℝ) ^ s2 ≠ 0 by positivity, show (9 : ℝ) ^ r2 ≠ 0 by positivity]
      rw [heq]
      exact mul_lt_mul_of_pos_left (add_lt_add
        (mul_lt_mul_of_pos_left (by linarith [pow_pos (by norm_num : (0 : ℝ) < 8) r1]) (by positivity))
        (mul_lt_mul_of_pos_left (by linarith [pow_pos (by norm_num : (0 : ℝ) < 8) r2]) (by positivity))) hcr'
    · rw [hcr_m, h3_eq, div_lt_iff₀ (by positivity)]
      have heq : (c : ℝ) * ((4 : ℝ) / 3) ^ s1 / (9 : ℝ) ^ r1 * (((8 : ℝ) / 9) ^ r2 * ((4 : ℝ) / 3) ^ s2 + 1) * ((3 : ℝ) ^ s1 * (3 : ℝ) ^ s2 * (9 : ℝ) ^ r1 * (9 : ℝ) ^ r2) =
          (c : ℝ) * ((4 : ℝ) ^ s1 * (8 : ℝ) ^ r2 * (4 : ℝ) ^ s2 + (3 : ℝ) ^ s2 * (9 : ℝ) ^ r2 * (4 : ℝ) ^ s1) := by
        rw [div_pow, div_pow, div_pow]; field_simp [show (3 : ℝ) ^ s1 ≠ 0 by positivity, show (3 : ℝ) ^ s2 ≠ 0 by positivity, show (9 : ℝ) ^ r1 ≠ 0 by positivity, show (9 : ℝ) ^ r2 ≠ 0 by positivity]
      rw [show (c : ℝ) * (((4 : ℝ) / 3) ^ s1 / (9 : ℝ) ^ r1) * (((8 : ℝ) / 9) ^ r2 * ((4 : ℝ) / 3) ^ s2 + 1) *
          ((3 : ℝ) ^ s1 * (3 : ℝ) ^ s2 * (9 : ℝ) ^ r1 * (9 : ℝ) ^ r2) =
          (c : ℝ) * ((4 : ℝ) ^ s1 * (8 : ℝ) ^ r2 * (4 : ℝ) ^ s2 + (3 : ℝ) ^ s2 * (9 : ℝ) ^ r2 * (4 : ℝ) ^ s1) by rw [← mul_div_assoc]; exact heq]
      exact mul_lt_mul_of_pos_left (add_lt_add
        (mul_lt_mul_of_pos_left (by linarith [pow_pos (by norm_num : (0 : ℝ) < 3) s2]) (by positivity))
        (mul_lt_mul_of_pos_left (by linarith [pow_pos (by norm_num : (0 : ℝ) < 3) s1]) (by positivity))) hcr'
  · intro C₉ c hC₉ hc
    set A := rAlt2L1Coeff / Real.log 2; set B := (C₉ * (c : ℝ) / 2 + 5 * (c : ℝ)) / 6
    have hA : 0 < A := div_pos (by linarith [ralt2_coeff_bounds.1]) hl2
    have hB : 0 < B := by dsimp [B]; positivity
    refine ⟨max 2 ((40 * A) ^ 2 + max (2 * A * Real.log (B + 1)) 1 + 1), le_max_left _ _, fun S hS => ?_⟩
    have hS2 : 2 ≤ S := le_trans (le_max_left _ _) hS
    have hS_hi : (40 * A) ^ 2 + max (2 * A * Real.log (B + 1)) 1 + 1 ≤ S := le_trans (le_max_right _ _) hS
    have harg : (C₉ * (S / 2) * (c : ℝ) * S ^ 9 + 5 * (c : ℝ)) / 6 ≤ B * S ^ 10 := by
      dsimp [B]; rw [show C₉ * (S / 2) * (c : ℝ) * S ^ 9 = (C₉ * (c : ℝ) / 2) * S ^ 10 by ring]
      have h5c : 5 * (c : ℝ) ≤ 5 * (c : ℝ) * S ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      linarith
    have hlog_le : Real.log ((C₉ * (S / 2) * (c : ℝ) * S ^ 9 + 5 * (c : ℝ)) / 6) ≤ Real.log (B + 1) + 10 * Real.log S := by
      have hBS : B * S ^ 10 ≤ (B + 1) * S ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc Real.log ((C₉ * (S / 2) * (c : ℝ) * S ^ 9 + 5 * (c : ℝ)) / 6)
          ≤ Real.log ((B + 1) * S ^ 10) := Real.log_le_log (by positivity) (harg.trans hBS)
        _ = Real.log (B + 1) + 10 * Real.log S := by rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; ring
    have hlS : Real.log S ≤ 2 * Real.sqrt S := by
      have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < S))
      have he : Real.log S = 2 * Real.log (Real.sqrt S) := by
        have := congrArg Real.log (Real.sq_sqrt (by linarith : 0 ≤ S)); rw [Real.log_pow] at this; push_cast at this; linarith
      linarith
    have hsqrt_gt : 40 * A < Real.sqrt S := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 40 * A)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [le_max_right (2 * A * Real.log (B + 1)) 1])
    have h10A : 10 * A * Real.log S < S / 2 := by
      nlinarith [hlS, hsqrt_gt, Real.mul_self_sqrt (by linarith : 0 ≤ S), Real.sqrt_pos.mpr (by linarith : 0 < S)]
    have hB_le : A * Real.log (B + 1) ≤ S / 2 := by linarith [le_max_left (2 * A * Real.log (B + 1)) 1, sq_nonneg (40 * A)]
    have hrew : rAlt2L1Coeff * (Real.log ((C₉ * (S / 2) * (c : ℝ) * S ^ 9 + 5 * (c : ℝ)) / 6) / Real.log 2) =
        A * Real.log ((C₉ * (S / 2) * (c : ℝ) * S ^ 9 + 5 * (c : ℝ)) / 6) := by dsimp [A]; ring
    rw [hrew]; nlinarith [hlog_le, hA, h10A, hB_le]

/-! ## 3. Universal `1^u 0` Exit Mod-3 Invariance & 3-Letter Automaton (`W98-C1a`(ii, iii)) -/

/-- **`W98-C1a`(ii): Universal `1^u 0` block-exit mod-3 invariance (`∀ u ≥ 1`).** -/
theorem universal_one_run_exit_mod3_invariance
    (u : ℕ) (z x' c : ℤ) (hu : 1 ≤ u)
    (heq : (2 : ℤ) ^ (u + 1) * x' = (3 : ℤ) ^ u * z + c * ((3 : ℤ) ^ u - (2 : ℤ) ^ u)) :
    x' ≡ c [ZMOD 3] := by
  have hd3 : (3 : ℤ) ∣ (2 : ℤ) ^ (u + 1) * (x' - c) := by
    refine ⟨(3 : ℤ) ^ (u - 1) * (z + c) - (2 : ℤ) ^ u * c, ?_⟩
    have h3u : (3 : ℤ) ^ u = 3 * (3 : ℤ) ^ (u - 1) := by conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
    have h2u : (2 : ℤ) ^ (u + 1) = 2 * (2 : ℤ) ^ u := pow_succ' 2 u
    rw [h3u] at heq; rw [h2u] at heq ⊢; linarith
  exact Int.modEq_iff_dvd.mpr
    ((((Int.isCoprime_iff_nat_coprime (a := (3 : ℤ)) (b := (2 : ℤ))).mpr (by decide)).pow_right).dvd_of_dvd_mul_left
      hd3 |> fun ⟨t, ht⟩ => ⟨-t, by linarith⟩)

/-- **`W98-C1a`(iii): Three-letter `{10, 110, 1110}*` coupled `(2, 3)`-adic automaton,
transition valuation locks (`¬ 3 ∣ c` and `z_prev ≡ c [ZMOD 3]`, `W98-CAVEAT-2`),
and exact `Matrix.det = 11 D` cyclic matrices.** -/
theorem three_letter_macro_automaton_and_locks :
    (∀ c : ℤ, c - (-5 * c) = 6 * c ∧ 11 * c - (-19 * c) = 30 * c ∧ 11 * (-5 * c) - (-19 * c) = -36 * c) ∧
    (∀ (q : ℕ) (z z' c : ℤ),
      (16 : ℤ) ^ q * (11 * z' + 19 * c) = (27 : ℤ) ^ q * (11 * z + 19 * c) ↔
      (16 : ℤ) ^ q * z' = (27 : ℤ) ^ q * z + 19 * c * ((27 : ℤ) ^ q - (16 : ℤ) ^ q) / 11) ∧
    (∀ (zPrev z c : ℤ), c % 2 = 1 → ¬ (3 : ℤ) ∣ c → zPrev ≡ c [ZMOD 3] →
      (4 * z = 3 * zPrev + c → padicValNat 3 (11 * z + 19 * c).natAbs = 1) ∧
      (8 * z = 9 * zPrev + 5 * c → padicValNat 3 (11 * z + 19 * c).natAbs = 2)) ∧
    (∀ (z zNext c : ℤ), c % 2 = 1 → zNext % 2 = 1 →
      (4 * zNext = 3 * z + c → padicValNat 2 (11 * z + 19 * c).natAbs = 1) ∧
      (8 * zNext = 9 * z + 5 * c → padicValNat 2 (11 * z + 19 * c).natAbs = 2)) ∧
    (∀ q s : ℕ,
      Matrix.det (Matrix.of ![![(11 : ℤ) * (27 : ℤ) ^ q, -(11 : ℤ) * (16 : ℤ) ^ q],
                              ![(4 : ℤ) ^ s, -(3 : ℤ) ^ s]]) =
        11 * ((2 : ℤ) ^ (4 * q + 2 * s) - (3 : ℤ) ^ (3 * q + s))) ∧
    (∀ q r s : ℕ,
      Matrix.det (Matrix.of ![![-(11 : ℤ) * (27 : ℤ) ^ q, (11 : ℤ) * (16 : ℤ) ^ q, 0],
                              ![0, (9 : ℤ) ^ r, -(8 : ℤ) ^ r],
                              ![-(4 : ℤ) ^ s, 0, (3 : ℤ) ^ s]]) =
        11 * ((2 : ℤ) ^ (4 * q + 3 * r + 2 * s) - (3 : ℤ) ^ (3 * q + 2 * r + s))) := by
  have hdvd_nat : ∀ {p : ℕ} {z : ℤ}, (p : ℤ) ∣ z ↔ p ∣ z.natAbs := fun {p z} =>
    ⟨fun h => Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h), fun h => Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)⟩
  refine ⟨fun c => by refine ⟨by ring, by ring, by ring⟩, fun q z z' c => ?_, fun zPrev z c _hco hc3 hzp => ?_,
    fun z zNext c hco hzn => ?_, fun q s => ?_, fun q r s => ?_⟩
  · have h11 : (11 : ℤ) ∣ (27 : ℤ) ^ q - (16 : ℤ) ^ q :=
      Int.modEq_iff_dvd.mp (((by decide : (27 : ℤ) ≡ (16 : ℤ) [ZMOD 11]).pow q).symm)
    obtain ⟨t, ht⟩ := h11
    have hdiv : 19 * c * ((27 : ℤ) ^ q - (16 : ℤ) ^ q) / 11 = 19 * c * t := by
      rw [ht, show 19 * c * (11 * t) = 11 * (19 * c * t) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hdiv]
    constructor <;> intro h
    · exact mul_left_cancel₀ (by norm_num : (11 : ℤ) ≠ 0) (by linear_combination h + 19 * c * ht)
    · linear_combination 11 * h - 19 * c * ht
  · obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hzp.symm
    have hcop94 : IsCoprime (9 : ℤ) 4 := (Int.isCoprime_iff_nat_coprime).mpr (by decide)
    have hcop278 : IsCoprime (27 : ℤ) 8 := (Int.isCoprime_iff_nat_coprime).mpr (by decide)
    constructor
    · intro h10
      obtain ⟨k, hk⟩ := hcop94.dvd_of_dvd_mul_left (show (9 : ℤ) ∣ 4 * (z - c) from ⟨t, by linarith⟩)
      have hne : (11 * z + 19 * c).natAbs ≠ 0 := fun h0 => hc3 <| by
        have hz0 : 11 * z + 19 * c = 0 := Int.natAbs_eq_zero.mp h0; exact ⟨-11 * k - 3 * c, by linarith⟩
      exact padicValNat_eq_of_dvd_not_dvd (by decide) hne
        (by rw [pow_one, ← hdvd_nat]; exact ⟨3 * (11 * k + 3 * c) + c, by push_cast; linarith⟩)
        (fun h9 => hc3 <| by obtain ⟨u, hu⟩ := hdvd_nat.mpr (by simpa using h9); push_cast at hu; exact ⟨u - 11 * k - 3 * c, by linarith⟩)
    · intro h110
      obtain ⟨k, hk⟩ := hcop278.dvd_of_dvd_mul_left (show (27 : ℤ) ∣ 8 * (z + 5 * c) from ⟨t + 2 * c, by linarith⟩)
      have hne : (11 * z + 19 * c).natAbs ≠ 0 := fun h0 => hc3 <| by
        have hz0 : 11 * z + 19 * c = 0 := Int.natAbs_eq_zero.mp h0; exact ⟨11 * k - c, by linarith⟩
      exact padicValNat_eq_of_dvd_not_dvd (by decide) hne
        (by rw [← hdvd_nat]; exact ⟨3 * (11 * k - c) - c, by norm_num; linarith⟩)
        (fun h27 => hc3 <| by obtain ⟨u, hu⟩ := hdvd_nat.mpr (by simpa using h27); push_cast at hu; exact ⟨11 * k - c - u, by linarith⟩)
  · have hcop43 : IsCoprime (4 : ℤ) 3 := (Int.isCoprime_iff_nat_coprime).mpr (by decide)
    have hcop89 : IsCoprime (8 : ℤ) 9 := (Int.isCoprime_iff_nat_coprime).mpr (by decide)
    constructor
    · intro h10
      obtain ⟨k, hk⟩ := hcop43.dvd_of_dvd_mul_left (show (4 : ℤ) ∣ 3 * (z - c) from ⟨zNext - c, by linarith⟩)
      have hne : (11 * z + 19 * c).natAbs ≠ 0 := fun h0 => by have hz0 : 11 * z + 19 * c = 0 := Int.natAbs_eq_zero.mp h0; omega
      exact padicValNat_eq_of_dvd_not_dvd Nat.prime_two hne
        (by rw [pow_one, ← hdvd_nat]; exact ⟨2 * (11 * k + 7 * c) + c, by push_cast; linarith⟩)
        (fun h4 => by obtain ⟨u, hu⟩ := hdvd_nat.mpr (by simpa using h4); push_cast at hu; omega)
    · intro h110
      obtain ⟨k, hk⟩ := hcop89.dvd_of_dvd_mul_left (show (8 : ℤ) ∣ 9 * (z + 5 * c) from ⟨zNext + 5 * c, by linarith⟩)
      have hne : (11 * z + 19 * c).natAbs ≠ 0 := fun h0 => by have hz0 : 11 * z + 19 * c = 0 := Int.natAbs_eq_zero.mp h0; omega
      exact padicValNat_eq_of_dvd_not_dvd Nat.prime_two hne
        (by rw [← hdvd_nat]; exact ⟨2 * (11 * k - 5 * c) + c, by norm_num; linarith⟩)
        (fun h8 => by obtain ⟨u, hu⟩ := hdvd_nat.mpr (by simpa using h8); push_cast at hu; omega)
  · rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pow_add, pow_add, show (2 : ℤ) ^ (4 * q) = (16 : ℤ) ^ q by rw [pow_mul]; norm_num,
      show (2 : ℤ) ^ (2 * s) = (4 : ℤ) ^ s by rw [pow_mul]; norm_num,
      show (3 : ℤ) ^ (3 * q) = (27 : ℤ) ^ q by rw [pow_mul]; norm_num]; ring
  · rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pow_add]
    rw [show (2 : ℤ) ^ (4 * q) = (16 : ℤ) ^ q by rw [pow_mul]; norm_num,
      show (2 : ℤ) ^ (3 * r) = (8 : ℤ) ^ r by rw [pow_mul]; norm_num,
      show (2 : ℤ) ^ (2 * s) = (4 : ℤ) ^ s by rw [pow_mul]; norm_num,
      show (3 : ℤ) ^ (3 * q) = (27 : ℤ) ^ q by rw [pow_mul]; norm_num,
      show (3 : ℤ) ^ (2 * r) = (9 : ℤ) ^ r by rw [pow_mul]; norm_num]; ring

/-! ## 4. Complete `(1110)^q (10)^s` Exclusion & 3-Letter MiM Rate (`W98-C1a`(iv, v)) -/

private def qsQMaxTable : List ℕ :=
  [1,1,2,2,3,3,4,4,5,6,6,7,7,8,8,9,9,10,10,11,12,12,13,13,14,14,15,15,16,17,17,18,18,19,19,20,20,21,21,22]

private lemma qs_table_ok :
    (List.range 40).all (fun i =>
      let s := i + 2; let q0 := qsQMaxTable.getD i 0
      decide (16 ^ (q0 + 1) * 4 ^ s ≤ 27 ^ (q0 + 1) * 3 ^ s) &&
        decide (5 * 27 ^ q0 < 11 * (16 ^ q0 * 4 ^ s - 27 ^ q0 * 3 ^ s))) = true := by decide

private lemma qs_three_pow_gt_42s_pow9 : ∀ s : ℕ, 42 ≤ s → 5 * (21 * s) ^ 9 < 11 * 3 ^ s * 5 ^ 9 := by
  intro s hs; induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
      have hp9 : (s + 1) ^ 9 * 42 ^ 9 ≤ 43 ^ 9 * s ^ 9 := by
        simpa [mul_pow] using Nat.pow_le_pow_left (show (s + 1) * 42 ≤ 43 * s by omega) 9
      have hstep : (s + 1) ^ 9 ≤ 3 * s ^ 9 := Nat.le_of_mul_le_mul_right
        (calc (s + 1) ^ 9 * 42 ^ 9 ≤ 43 ^ 9 * s ^ 9 := hp9
          _ ≤ (3 * 42 ^ 9) * s ^ 9 := Nat.mul_le_mul_right _ (by norm_num)
          _ = (3 * s ^ 9) * 42 ^ 9 := by ring) (by positivity)
      calc 5 * (21 * (s + 1)) ^ 9 = 5 * 21 ^ 9 * (s + 1) ^ 9 := by rw [mul_pow]; ring
        _ ≤ 5 * 21 ^ 9 * (3 * s ^ 9) := Nat.mul_le_mul_left _ hstep
        _ = 3 * (5 * (21 * s) ^ 9) := by rw [mul_pow]; ring
        _ < 3 * (11 * 3 ^ s * 5 ^ 9) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 11 * 3 ^ (s + 1) * 5 ^ 9 := by rw [pow_succ']; ring

/-- **`W98-C1a`(iv): Exact `(1110)^q (10)^s` Cramer identities (`W98-CAVEAT-1`), slope
bound `20 q < 11 s`, and complete `HasTwoLogMeasure 9 1` exclusion (`c = 1, s ≤ 41`).** -/
theorem three_letter_qs_cramer_and_complete_c1_exclusion :
    (∀ (q s : ℕ) (x1 x2 p n c : ℤ),
      x1 - c = 6 * (3 : ℤ) ^ s * p → 11 * x1 + 19 * c = 6 * (16 : ℤ) ^ q * n →
      (16 : ℤ) ^ q * (11 * x2 + 19 * c) = (27 : ℤ) ^ q * (11 * x1 + 19 * c) →
      (4 : ℤ) ^ s * (x1 - c) = (3 : ℤ) ^ s * (x2 - c) →
      let D : ℤ := (2 : ℤ) ^ (4 * q + 2 * s) - (3 : ℤ) ^ (3 * q + s)
      11 * D * p = 5 * c * ((27 : ℤ) ^ q - (16 : ℤ) ^ q) ∧ D * n = 5 * c * ((4 : ℤ) ^ s - (3 : ℤ) ^ s)) ∧
    (∀ q s : ℕ, 1 ≤ s → 3 ^ (3 * q + s) < 2 ^ (4 * q + 2 * s) →
      20 * q < 11 * s ∧ 5 * (4 * q + 2 * s) < 21 * s) ∧
    (HasTwoLogMeasure 9 1 →
      ∀ q s p n : ℕ, 1 ≤ q → 1 ≤ s → 1 ≤ p → 1 ≤ n →
      3 ^ (3 * q + s) < 2 ^ (4 * q + 2 * s) →
      let D := 2 ^ (4 * q + 2 * s) - 3 ^ (3 * q + s)
      ¬ (11 * D * p = 5 * (27 ^ q - 16 ^ q) ∧ D * n = 5 * (4 ^ s - 3 ^ s))) := by
  have hslope : ∀ q s : ℕ, 1 ≤ s → 3 ^ (3 * q + s) < 2 ^ (4 * q + 2 * s) →
      20 * q < 11 * s ∧ 5 * (4 * q + 2 * s) < 21 * s := fun q s _hs hcyc => by
    have hq : 20 * q < 11 * s := by
      by_contra hge; push Not at hge; set d := 20 * q - 11 * s
      have h1 : 2 ^ (84 * q) < 3 ^ (53 * q) := by
        rw [pow_mul, pow_mul]; exact Nat.pow_lt_pow_left (by norm_num : 2 ^ 84 < 3 ^ 53) (by omega)
      have h34 : 3 ^ d ≤ 2 ^ (2 * d) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) d
      have h11 : 2 ^ (11 * (4 * q + 2 * s)) < 3 ^ (11 * (3 * q + s)) := by
        have hmul : 2 ^ (11 * (4 * q + 2 * s)) * 3 ^ d < 3 ^ (11 * (3 * q + s)) * 3 ^ d :=
          calc 2 ^ (11 * (4 * q + 2 * s)) * 3 ^ d
              ≤ 2 ^ (11 * (4 * q + 2 * s)) * 2 ^ (2 * d) := Nat.mul_le_mul_left _ h34
            _ = 2 ^ (84 * q) := by rw [← pow_add, show 11 * (4 * q + 2 * s) + 2 * d = 84 * q by omega]
            _ < 3 ^ (53 * q) := h1
            _ = 3 ^ (11 * (3 * q + s)) * 3 ^ d := by rw [← show 11 * (3 * q + s) + d = 53 * q by omega, pow_add]
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hlt := Nat.pow_lt_pow_left hcyc (by decide : 11 ≠ 0)
      rw [← pow_mul, ← pow_mul, mul_comm _ 11, mul_comm _ 11] at hlt
      exact absurd h11 (not_lt.mpr hlt.le)
    exact ⟨hq, by omega⟩
  refine ⟨fun q s x1 x2 p n c hp hn h1110 h10 => ?_, hslope, fun hmeas q s p n hq hs hp hn hcyc ⟨hDp, _hDn⟩ => ?_⟩
  · have hD_eq : (2 : ℤ) ^ (4 * q + 2 * s) - (3 : ℤ) ^ (3 * q + s) = (16 : ℤ) ^ q * (4 : ℤ) ^ s - (27 : ℤ) ^ q * (3 : ℤ) ^ s := by
      rw [pow_add, pow_add, show (2 : ℤ) ^ (4 * q) = (16 : ℤ) ^ q by rw [pow_mul]; norm_num,
        show (2 : ℤ) ^ (2 * s) = (4 : ℤ) ^ s by rw [pow_mul]; norm_num, show (3 : ℤ) ^ (3 * q) = (27 : ℤ) ^ q by rw [pow_mul]; norm_num]
    have hx2_p : x2 - c = 6 * (4 : ℤ) ^ s * p := mul_left_cancel₀ (by positivity : (3 : ℤ) ^ s ≠ 0) (by linarith [h10, congrArg ((4 : ℤ) ^ s * ·) hp])
    have hx2_n : 11 * x2 + 19 * c = 6 * (27 : ℤ) ^ q * n := mul_left_cancel₀ (by positivity : (16 : ℤ) ^ q ≠ 0) (by linarith [h1110, congrArg ((27 : ℤ) ^ q * ·) hn])
    have h6p : 6 * (11 * ((16 : ℤ) ^ q * (4 : ℤ) ^ s - (27 : ℤ) ^ q * (3 : ℤ) ^ s) * p) = 6 * (5 * c * ((27 : ℤ) ^ q - (16 : ℤ) ^ q)) := by
      have hx2p_eq : 11 * (x2 - c) = 66 * (4 : ℤ) ^ s * p := by linarith [hx2_p]
      have hp_eq : 11 * (x1 - c) = 66 * (3 : ℤ) ^ s * p := by linarith [hp]
      linear_combination -(16 : ℤ) ^ q * hx2p_eq + (27 : ℤ) ^ q * hp_eq + h1110
    have h6n : 6 * (((16 : ℤ) ^ q * (4 : ℤ) ^ s - (27 : ℤ) ^ q * (3 : ℤ) ^ s) * n) = 6 * (5 * c * ((4 : ℤ) ^ s - (3 : ℤ) ^ s)) := by
      linear_combination -(4 : ℤ) ^ s * hn + (3 : ℤ) ^ s * hx2_n + 11 * h10
    exact ⟨by rw [hD_eq]; exact mul_left_cancel₀ (by norm_num) h6p, by rw [hD_eq]; exact mul_left_cancel₀ (by norm_num) h6n⟩
  · set S := 4 * q + 2 * s; set U := 3 * q + s
    have hD_eq : 2 ^ S - 3 ^ U = 16 ^ q * 4 ^ s - 27 ^ q * 3 ^ s := by
      dsimp [S, U]; rw [pow_add, pow_add, show 2 ^ (4 * q) = 16 ^ q by rw [pow_mul]; norm_num,
        show 2 ^ (2 * s) = 4 ^ s by rw [pow_mul]; norm_num, show 3 ^ (3 * q) = 27 ^ q by rw [pow_mul]; norm_num]
    have hD_lt : 11 * (2 ^ S - 3 ^ U) < 5 * 27 ^ q :=
      calc 11 * (2 ^ S - 3 ^ U) ≤ 11 * (2 ^ S - 3 ^ U) * p := Nat.le_mul_of_pos_right _ hp
        _ = 5 * (27 ^ q - 16 ^ q) := hDp
        _ < 5 * 27 ^ q := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by positivity) (by positivity)) (by decide)
    have hlp : 0 < (S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 := by
      have h := Real.log_lt_log (by positivity) (by exact_mod_cast hcyc : (3 : ℝ) ^ U < (2 : ℝ) ^ S); rw [Real.log_pow, Real.log_pow] at h; linarith
    have hm_ineq := hmeas.2.2 S U (by omega) (by omega)
    rw [abs_of_pos hlp, one_mul, show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) from Real.rpow_natCast _ 9] at hm_ineq
    have h3U : (11 : ℝ) * (3 : ℝ) ^ U < 5 * (27 : ℝ) ^ q * (S : ℝ) ^ 9 := by
      have h1 := mul_le_mul_of_nonneg_right (pow_two_sub_three_ge_log_gap S U hcyc) (by positivity : (0 : ℝ) ≤ (S : ℝ) ^ 9)
      have h2 := mul_le_mul_of_nonneg_left hm_ineq (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ U)
      have h3 : (11 : ℝ) * ((2 ^ S - 3 ^ U : ℕ) : ℝ) < 5 * (27 : ℝ) ^ q := by exact_mod_cast hD_lt
      nlinarith [h1, h2, h3, show (0 : ℝ) < (S : ℝ) ^ 9 by positivity]
    rw [show (3 : ℝ) ^ U = (27 : ℝ) ^ q * (3 : ℝ) ^ s by dsimp [U]; rw [pow_add, pow_mul]; norm_num] at h3U
    have h3s : (11 : ℝ) * (3 : ℝ) ^ s < 5 * (S : ℝ) ^ 9 :=
      lt_of_mul_lt_mul_right (by linarith [h3U] : (11 * (3 : ℝ) ^ s) * (27 : ℝ) ^ q < (5 * (S : ℝ) ^ 9) * (27 : ℝ) ^ q) (by positivity)
    have hnat : 11 * 3 ^ s * 5 ^ 9 < 5 * (21 * s) ^ 9 := by
      have h1 : (11 : ℝ) * (3 : ℝ) ^ s * (5 : ℝ) ^ 9 < 5 * ((5 * S : ℕ) : ℝ) ^ 9 := by rw [Nat.cast_mul, mul_pow]; push_cast; nlinarith [h3s]
      have h2 : (11 : ℝ) * (3 : ℝ) ^ s * (5 : ℝ) ^ 9 < 5 * ((21 * s : ℕ) : ℝ) ^ 9 :=
        lt_trans h1 (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by exact_mod_cast (hslope q s hs hcyc).2) (by positivity) (by decide)) (by norm_num))
      exact_mod_cast h2
    have hs_le41 : s ≤ 41 := by by_contra hgt; push Not at hgt; exact absurd hnat (not_lt.mpr (qs_three_pow_gt_42s_pow9 s (by omega)).le)
    by_cases hs1 : s = 1
    · subst hs1; have := (hslope q 1 (by decide) hcyc).1; omega
    · have hok := (List.all_eq_true.mp qs_table_ok) (s - 2) (List.mem_range.mpr (by omega))
      simp only [show s - 2 + 2 = s by omega, Bool.and_eq_true, decide_eq_true_eq] at hok
      set q0 := qsQMaxTable.getD (s - 2) 0
      have hmono : ∀ {a b : ℕ}, 16 ^ a * 4 ^ s ≤ 27 ^ a * 3 ^ s → a ≤ b → 16 ^ b * 4 ^ s ≤ 27 ^ b * 3 ^ s := fun {a b} ha hab => by
        rw [show b = a + (b - a) by omega, pow_add, pow_add]
        calc 16 ^ a * 16 ^ (b - a) * 4 ^ s = (16 ^ a * 4 ^ s) * 16 ^ (b - a) := by ring
          _ ≤ (27 ^ a * 3 ^ s) * 27 ^ (b - a) := Nat.mul_le_mul ha (Nat.pow_le_pow_left (by decide) _)
          _ = 27 ^ a * 27 ^ (b - a) * 3 ^ s := by ring
      have hpos : 27 ^ q * 3 ^ s < 16 ^ q * 4 ^ s := by
        rwa [pow_add, pow_add, show 2 ^ (4 * q) = 16 ^ q by rw [pow_mul]; norm_num,
          show 2 ^ (2 * s) = 4 ^ s by rw [pow_mul]; norm_num, show 3 ^ (3 * q) = 27 ^ q by rw [pow_mul]; norm_num] at hcyc
      have hq_le : q ≤ q0 := by by_contra hgt; push Not at hgt; exact absurd hpos (not_lt.mpr (hmono hok.1 hgt))
      rw [hD_eq] at hD_lt
      by_cases heq : q = q0
      · subst heq; exact absurd hD_lt (not_lt.mpr hok.2.le)
      · have hnext : 27 ^ (q + 1) * 3 ^ s < 16 ^ (q + 1) * 4 ^ s := by
          by_contra hge; push Not at hge; have hle := hmono hge (by omega : q + 1 ≤ q0); have hD0 := hok.2; omega
        rw [pow_succ, pow_succ] at hnext
        have h16D : 11 * (27 ^ q * 3 ^ s) < 16 * (16 ^ q * 4 ^ s - 27 ^ q * 3 ^ s) := by
          have hle : 27 ^ q * 3 ^ s ≤ 16 ^ q * 4 ^ s := hpos.le; zify [hle] at hnext ⊢; linarith
        have h3ge9 : 9 ≤ 3 ^ s := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 2 ≤ s)
        have h9q : 9 * 27 ^ q ≤ 27 ^ q * 3 ^ s := by simpa [mul_comm] using Nat.mul_le_mul_left (27 ^ q) h3ge9
        nlinarith [h16D, h9q, hD_lt]

/-- **`W98-C1a`(v): Three-letter bidirectional MiM growth constant & rate (`10.08388...`).** -/
theorem three_letter_mim_growth_bounds :
    let α : ℝ := Real.log 3 / Real.log 2
    (3 * α / 4) * (2 / α) = 3 / 2 ∧
    (1.104 : ℝ) < gammaThree ∧ gammaThree < 1.105 ∧
    (10.0 : ℝ) < 1 / Real.log gammaThree ∧ 1 / Real.log gammaThree < 10.2 := by
  have hα := alpha_log2_three_bounds
  set α : ℝ := Real.log 3 / Real.log 2; set g : ℝ := 3 * α / 4; set b : ℝ := 2 / α
  have hαp : 0 < α := by dsimp [α]; linarith [hα.1]
  have hg_lo : (1.18871 : ℝ) < g := by dsimp [g]; linarith [hα.1]
  have hg_hi : g < (1.18874 : ℝ) := by dsimp [g]; linarith [hα.2]
  have hb_lo : (1.26184 : ℝ) < b := (lt_div_iff₀ hαp).mpr (by dsimp [α]; nlinarith [hα.2])
  have hb_hi : b < (1.26187 : ℝ) := (div_lt_iff₀ hαp).mpr (by dsimp [α]; nlinarith [hα.1])
  have hlg_ub : Real.log g < 0.17295 := by
    have hg4 : g ^ 4 < (1.997 : ℝ) := lt_trans (pow_lt_pow_left₀ hg_hi (by linarith) (by decide)) (by norm_num)
    have hsplit : Real.log (1.997 : ℝ) = Real.log 2 + Real.log (1.997 / 2) := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h := Real.log_lt_log (by positivity) hg4; rw [Real.log_pow] at h; push_cast at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.997 / 2), (Real.log_two_lt_d9 : Real.log 2 < 0.6931471808)]
  have hlg_lb : (0.1728 : ℝ) < Real.log g := by
    have hg4 : (1.9963 : ℝ) < g ^ 4 := lt_trans (by norm_num) (pow_lt_pow_left₀ hg_lo (by norm_num) (by decide))
    have hsplit : Real.log (1.9963 : ℝ) = Real.log 2 + Real.log (1.9963 / 2) := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1.9963 / 2 : ℝ)⁻¹); rw [Real.log_inv] at h4
    have h := Real.log_lt_log (by norm_num) hg4; rw [Real.log_pow] at h; push_cast at h
    linarith [(Real.log_two_gt_d9 : (0.6931471803 : ℝ) < Real.log 2)]
  have hlb_ub : Real.log b < 0.23266 := by
    have hb3 : b ^ 3 < (2.0094 : ℝ) := lt_trans (pow_lt_pow_left₀ hb_hi (by linarith) (by decide)) (by norm_num)
    have hsplit : Real.log (2.0094 : ℝ) = Real.log 2 + Real.log (2.0094 / 2) := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h := Real.log_lt_log (by positivity) hb3; rw [Real.log_pow] at h; push_cast at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2.0094 / 2), (Real.log_two_lt_d9 : Real.log 2 < 0.6931471808)]
  have hlb_lb : (0.23245 : ℝ) < Real.log b := by
    have hb3 : (2.0085 : ℝ) < b ^ 3 := lt_trans (by norm_num) (pow_lt_pow_left₀ hb_lo (by norm_num) (by decide))
    have hsplit : Real.log (2.0085 : ℝ) = Real.log 2 + Real.log (2.0085 / 2) := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hr := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2.0085 / 2 : ℝ)⁻¹); rw [Real.log_inv] at hr
    have h := Real.log_lt_log (by norm_num) hb3; rw [Real.log_pow] at h; push_cast at h
    linarith [(Real.log_two_gt_d9 : (0.6931471803 : ℝ) < Real.log 2)]
  have hl32_eq : Real.log (3 / 2) = Real.log g + Real.log b := by rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; dsimp [g, b]; field_simp [hαp.ne']; norm_num
  have hlgam_eq : Real.log gammaThree = Real.log g * Real.log b / Real.log (3 / 2) := Real.log_exp _
  have hl32_pos : 0 < Real.log (3 / 2) := by linarith
  have hlgam_lo : (0.0990 : ℝ) < Real.log gammaThree := by rw [hlgam_eq, lt_div_iff₀ hl32_pos]; nlinarith [hlg_lb, hlg_ub, hlb_lb, hlb_ub, hl32_eq]
  have hlgam_hi : Real.log gammaThree < (0.0993 : ℝ) := by rw [hlgam_eq, div_lt_iff₀ hl32_pos]; nlinarith [hlg_lb, hlg_ub, hlb_lb, hlb_ub, hl32_eq]
  have hexp_eq : Real.exp (Real.log gammaThree) = gammaThree := Real.exp_log (Real.exp_pos _)
  have hgam_lo : (1.104 : ℝ) < gammaThree := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ Real.log gammaThree) 4
    rw [hexp_eq] at h; simp [Finset.sum_range_succ, Nat.factorial] at h
    have h2 : (0.0990 : ℝ) ^ 2 < (Real.log gammaThree) ^ 2 := pow_lt_pow_left₀ hlgam_lo (by norm_num) (by decide)
    have h3 : (0.0990 : ℝ) ^ 3 < (Real.log gammaThree) ^ 3 := pow_lt_pow_left₀ hlgam_lo (by norm_num) (by decide)
    norm_num at h2 h3; linarith
  have hgam_hi : gammaThree < (1.105 : ℝ) := by
    have h := Real.exp_bound (by rw [abs_of_pos (by linarith)]; linarith : |Real.log gammaThree| ≤ 1) (n := 4) (by decide)
    rw [hexp_eq] at h; simp [Finset.sum_range_succ, Nat.factorial, abs_of_pos (by linarith : 0 < Real.log gammaThree)] at h
    have h2 : (Real.log gammaThree) ^ 2 < (0.0993 : ℝ) ^ 2 := pow_lt_pow_left₀ hlgam_hi (by linarith) (by decide)
    have h3 : (Real.log gammaThree) ^ 3 < (0.0993 : ℝ) ^ 3 := pow_lt_pow_left₀ hlgam_hi (by linarith) (by decide)
    have h4 : (Real.log gammaThree) ^ 4 < (0.0993 : ℝ) ^ 4 := pow_lt_pow_left₀ hlgam_hi (by linarith) (by decide)
    norm_num at h2 h3 h4; linarith [(abs_le.mp h).2]
  refine ⟨by field_simp [hαp.ne']; norm_num, hgam_lo, hgam_hi, (lt_div_iff₀ (by linarith)).mpr (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

/-! ## 5. Non-Vacuity & Multi-Foil Witnesses (`W98-C1a`) -/

/-- Exact non-vacuity and multi-foil witnesses for `W98-C1a`: `3x + 13 @ 283` (`11101010`,
`283 ->[1110]-> 493 ->[10]-> 373 ->[10]-> 283`, `q = 1, s = 2, D = 13 = c`, `p = 5, n = 35`),
`c = 9` transition-lock failure, and `2^84 < 3^53`. -/
theorem w98_c1a_nonvacuity_and_foil_witnesses :
    ((2 : ℤ) ^ (4 * 1 + 2 * 2) - (3 : ℤ) ^ (3 * 1 + 2) = 13 ∧
      283 - 13 = 6 * (3 : ℤ) ^ 2 * 5 ∧ 11 * 283 + 19 * 13 = 6 * (16 : ℤ) ^ 1 * 35 ∧
      11 * 13 * 5 = 5 * 13 * ((27 : ℤ) ^ 1 - (16 : ℤ) ^ 1) ∧
      13 * 35 = 5 * 13 * ((4 : ℤ) ^ 2 - (3 : ℤ) ^ 2)) ∧
    ((16 : ℤ) * 493 = 27 * 283 + 19 * 13 ∧ 4 * 373 = 3 * 493 + 13 ∧ 4 * 283 = 3 * 373 + 13) ∧
    (padicValNat 3 (11 * (13 : ℤ) + 19 * 9).natAbs ≠ 1) ∧
    ((2 : ℤ) ^ 84 < (3 : ℤ) ^ 53) := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  have h314 : (11 * (13 : ℤ) + 19 * 9).natAbs = 314 := by decide
  rw [h314]
  have h0 : padicValNat 3 314 = 0 := padicValNat_eq_of_dvd_not_dvd (by decide) (by decide) (by decide) (by decide)
  omega

end

end CollatzAnalytic.RAlt2AndThreeLetterMacroAutomatonBase

/- APAF Bioinformatics | RAlt2AndThreeLetterMacroAutomatonBase.lean | Approved | 2026-12-30 -/
