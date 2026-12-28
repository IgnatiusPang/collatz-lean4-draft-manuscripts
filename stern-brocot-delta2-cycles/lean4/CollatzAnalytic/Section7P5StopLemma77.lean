/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7P5StopChernoff

/-!
# `CollatzAnalytic.Section7P5StopLemma77`

Stage B (2 of 6) for `SB #729`: proves `tao_lemma_7_7_p5_stop`, giving local
`O(max(r, 1)^{-1/2} G_r(c |L - μ₂(q₀) r|) e^{-c |j - r|})` concentration and
Chernoff tail `O(G_r(c λ))` for the general-`q₀` `p = 5` stopping process
`stopAtQ0 q₀ r` uniformly across `q₀ ∈ [163 / 256, 327 / 512]`.

Exports: `tao_lemma_7_7_p5_stop`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Pure discrete `tsum` and `Finset.sum` arguments; zero Bochner integrals authored,
zero `sorryAx`, zero `native_decide`/`Lean.ofReduceBool`, zero `maxHeartbeats`,
and zero legacy hub imports (`ChristoffelCycles`, `NoChristoffelCycles`, `TwoSwapCycles`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open Filter Topology
noncomputable section
open Classical

/-! ## 1. Tail Bound for `stopAtQ0` -/

private theorem tao_lemma_7_7_p5_tail_aux {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    ∃ c_tail : ℝ, 0 < c_tail ∧ ∀ c : ℝ, 0 < c → c ≤ c_tail → ∀ (r : ℕ) (lam : ℝ), 0 ≤ lam →
      (∑' v : Fin 2 → ℤ, if lam ≤ |(v 1 : ℝ) - (2 / (1 - q₀)) * (r : ℝ)| then stopAtQ0 q₀ r v else 0) ≤
        4 * taoG r (c * lam) := by
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  set μ₂ : ℝ := 2 / (1 - q₀)
  have ⟨hμ_lo, hμ_hi⟩ := mu2_bounds_p5 hlo hhi
  have h1p_le : 1 - p3Q0 q₀ ≤ (9 / 10 : ℝ) := one_sub_p3Q0_le_nine_tenths hlo hhi
  have hp3 := p3Q0_pos_lt_one hq0 hq1
  obtain ⟨c_mgf, C_mgf, hcm_pos, hCm_pos, hchern⟩ := stopAtQ0_drift_chernoff hlo hhi
  set c_tail : ℝ := min (Real.log (10 / 9) / 12) (min (c_mgf / 4) (Real.sqrt (1 / (16 * C_mgf))))
  have hct_pos : 0 < c_tail :=
    lt_min (div_pos (Real.log_pos (by norm_num)) (by norm_num))
      (lt_min (div_pos hcm_pos (by norm_num)) (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨c_tail, hct_pos, fun c hc_pos hc_le r lam hlam => ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    by_cases hlam0 : lam = 0
    · subst hlam0
      have hle : ∀ v : Fin 2 → ℤ, (if (0 : ℝ) ≤ |(v 1 : ℝ) - μ₂ * ((0 : ℕ) : ℝ)| then stopAtQ0 q₀ 0 v else 0) ≤ stopAtQ0 q₀ 0 v :=
        fun v => by split_ifs; exact le_rfl; exact stopAtQ0_nonneg hq0 hq1 0 v
      have hs := Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAtQ0_nonneg hq0 hq1 0 v; exact le_rfl)
        hle (stopAtQ0_isDiscretePMF hq0 hq1 0).summable
      have h1 := (hs.tsum_le_tsum hle (stopAtQ0_isDiscretePMF hq0 hq1 0).summable).trans_eq
        (stopAtQ0_isDiscretePMF hq0 hq1 0).tsum_eq_one
      have htg0 : taoG 0 (c * 0) = 1 := by simp [taoG]
      rw [htg0]; linarith
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
      have hz : (fun v : Fin 2 → ℤ => if lam ≤ |(v 1 : ℝ) - μ₂ * ((0 : ℕ) : ℝ)| then stopAtQ0 q₀ 0 v else 0) = fun _ => 0 := by
        ext v; split_ifs with h
        · by_cases hv : v = 0
          · subst hv; simp only [Nat.cast_zero, mul_zero, sub_zero, Pi.zero_apply, Int.cast_zero, abs_zero] at h; linarith
          · simp [stopAtQ0, hv]
        · rfl
      rw [hz, tsum_zero]; exact mul_nonneg (by norm_num) (taoG_nonneg _ _)
  set K : ℕ := Nat.floor (lam / 12)
  have hK_le : (K : ℝ) ≤ lam / 12 := Nat.floor_le (by positivity)
  have hK_ge : lam / 12 - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have hpt_split : ∀ v : Fin 2 → ℤ,
      (if lam ≤ |(v 1 : ℝ) - μ₂ * (r : ℝ)| then stopAtQ0 q₀ r v else 0) ≤
        (if (r + K : ℤ) ≤ v 0 then stopAtQ0 q₀ r v else 0) +
          (if lam / 2 ≤ |(v 1 : ℝ) - μ₂ * (v 0 : ℝ)| then stopAtQ0 q₀ r v else 0) := fun v => by
    have hif_nn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then stopAtQ0 q₀ r v else 0 := fun P _ => by
      split_ifs; exact stopAtQ0_nonneg hq0 hq1 r v; exact le_rfl
    by_cases hsv : stopAtQ0 q₀ r v = 0
    · simp [hsv]
    have hv0 : (r : ℤ) ≤ v 0 := stopAtQ0_support_ge hsv
    by_cases h1 : lam ≤ |(v 1 : ℝ) - μ₂ * (r : ℝ)|
    · by_cases h2 : (r + K : ℤ) ≤ v 0
      · rw [ite_eq_left h1, ite_eq_left h2]; linarith only [hif_nn (lam / 2 ≤ |(v 1 : ℝ) - μ₂ * (v 0 : ℝ)|)]
      · have hv_lt : (v 0 : ℝ) - (r : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : v 0 - (r : ℤ) < (K : ℤ))
        have h0 : 0 ≤ (v 0 : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hv0)
        have htri : |(v 1 : ℝ) - μ₂ * (r : ℝ)| ≤ |(v 1 : ℝ) - μ₂ * (v 0 : ℝ)| + μ₂ * ((v 0 : ℝ) - (r : ℝ)) := by
          rw [show (v 1 : ℝ) - μ₂ * (r : ℝ) = ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)) + μ₂ * ((v 0 : ℝ) - (r : ℝ)) by ring]
          linarith [abs_add_le ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)) (μ₂ * ((v 0 : ℝ) - (r : ℝ))),
            abs_of_nonneg (by nlinarith : 0 ≤ μ₂ * ((v 0 : ℝ) - (r : ℝ)))]
        have h2' : lam / 2 ≤ |(v 1 : ℝ) - μ₂ * (v 0 : ℝ)| := by nlinarith
        rw [ite_eq_left h1, ite_eq_left h2']; linarith only [hif_nn ((r + K : ℤ) ≤ v 0)]
    · rw [ite_eq_right h1]; exact add_nonneg (hif_nn _) (hif_nn _)
  have hs_ind : ∀ (P : (Fin 2 → ℤ) → Prop) [DecidablePred P],
      Summable (fun v => if P v then stopAtQ0 q₀ r v else 0) := fun P _ =>
    Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAtQ0_nonneg hq0 hq1 _ _; exact le_rfl)
      (fun v => by split_ifs; exact le_rfl; exact stopAtQ0_nonneg hq0 hq1 _ _)
      (stopAtQ0_isDiscretePMF hq0 hq1 r).summable
  have hsum_le : (∑' v, if lam ≤ |(v 1 : ℝ) - μ₂ * (r : ℝ)| then stopAtQ0 q₀ r v else 0) ≤
      (∑' v, if (r + K : ℤ) ≤ v 0 then stopAtQ0 q₀ r v else 0) +
        (∑' v, if lam / 2 ≤ |(v 1 : ℝ) - μ₂ * (v 0 : ℝ)| then stopAtQ0 q₀ r v else 0) := by
    rw [← (hs_ind _).tsum_add (hs_ind _)]
    exact (hs_ind _).tsum_le_tsum hpt_split ((hs_ind _).add (hs_ind _))
  have hA_bd : (∑' v, if (r + K : ℤ) ≤ v 0 then stopAtQ0 q₀ r v else 0) ≤ 2 * taoG r (c * lam) := by
    have hov := (stopAtQ0_overshoot_tail hq0 hq1 r K).trans
      (pow_le_pow_left₀ (by linarith [hp3.2]) h1p_le K)
    have hlog_bd : (9 / 10 : ℝ) ^ K ≤ (10 / 9 : ℝ) * Real.exp (-(c * lam)) := by
      have hlog : (9 / 10 : ℝ) = Real.exp (-Real.log (10 / 9)) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      rw [hlog, ← Real.exp_nat_mul]
      have hc_lt : c ≤ Real.log (10 / 9) / 12 := le_trans hc_le (min_le_left _ _)
      calc Real.exp ((K : ℝ) * -Real.log (10 / 9))
          ≤ Real.exp (Real.log (10 / 9) - c * lam) := Real.exp_le_exp.mpr
              (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 10 / 9)])
        _ = (10 / 9 : ℝ) * Real.exp (-(c * lam)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
    have hexp_tg : Real.exp (-(c * lam)) ≤ taoG r (c * lam) := by
      unfold taoG; rw [ite_eq_right hr0, abs_of_nonneg (mul_nonneg hc_pos.le hlam)]
      linarith [Real.exp_pos (-((c * lam) ^ 2 / (r : ℝ)))]
    exact hov.trans (hlog_bd.trans (by linarith [taoG_nonneg r (c * lam)]))
  have hB_bd : (∑' v, if lam / 2 ≤ |(v 1 : ℝ) - μ₂ * (v 0 : ℝ)| then stopAtQ0 q₀ r v else 0) ≤
      2 * taoG r (c * lam) := by
    set t₀ : ℝ := min c_mgf (lam / (4 * C_mgf * (max r 1 : ℝ)))
    have ht0_nn : 0 ≤ t₀ := le_min hcm_pos.le (by positivity)
    have ht0_le : |t₀| ≤ c_mgf := by rw [abs_of_nonneg ht0_nn]; exact min_le_left _ _
    obtain ⟨hs_pos, hbd_pos⟩ := hchern r t₀ ht0_le
    obtain ⟨hs_neg, hbd_neg⟩ := hchern r (-t₀) (by rwa [abs_neg])
    have hmkv : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
        Summable (fun v : Fin 2 → ℤ => stopAtQ0 q₀ r v * Real.exp ((sgn * t₀) * ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)))) →
        (∑' v : Fin 2 → ℤ, stopAtQ0 q₀ r v * Real.exp ((sgn * t₀) * ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)))) ≤
          Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2) →
        (∑' v : Fin 2 → ℤ, if lam / 2 ≤ sgn * ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)) then stopAtQ0 q₀ r v else 0) ≤
          Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2)) := fun sgn _ hs_s hbd_s => by
      have hpt : ∀ v : Fin 2 → ℤ,
          (if lam / 2 ≤ sgn * ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)) then stopAtQ0 q₀ r v else 0) ≤
            Real.exp (-(t₀ * (lam / 2))) *
              (stopAtQ0 q₀ r v * Real.exp ((sgn * t₀) * ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)))) := fun v => by
        split_ifs with h
        · rw [← mul_assoc, mul_comm (Real.exp _) (stopAtQ0 q₀ r v), mul_assoc, ← Real.exp_add]
          exact le_mul_of_one_le_right (stopAtQ0_nonneg hq0 hq1 r v) (Real.one_le_exp (by nlinarith))
        · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (stopAtQ0_nonneg hq0 hq1 _ _) (Real.exp_pos _).le)
      refine ((hs_ind _).tsum_le_tsum hpt (hs_s.mul_left _)).trans ?_
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left hbd_s (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    have hmp := hmkv 1 (Or.inl rfl) (by simpa using hs_pos) (by simpa using hbd_pos)
    have hmn := hmkv (-1) (Or.inr rfl) (by simpa using hs_neg) (by simpa using hbd_neg)
    have hunion : (∑' v, if lam / 2 ≤ |(v 1 : ℝ) - μ₂ * (v 0 : ℝ)| then stopAtQ0 q₀ r v else 0) ≤
        (∑' v, if lam / 2 ≤ (1 : ℝ) * ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)) then stopAtQ0 q₀ r v else 0) +
          (∑' v, if lam / 2 ≤ (-1 : ℝ) * ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)) then stopAtQ0 q₀ r v else 0) := by
      rw [← (hs_ind _).tsum_add (hs_ind _)]
      refine (hs_ind _).tsum_le_tsum (fun v => ?_) ((hs_ind _).add (hs_ind _))
      have hif_nn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then stopAtQ0 q₀ r v else 0 := fun P _ => by
        split_ifs; exact stopAtQ0_nonneg hq0 hq1 r v; exact le_rfl
      by_cases h : lam / 2 ≤ |(v 1 : ℝ) - μ₂ * (v 0 : ℝ)|
      · rw [ite_eq_left h]
        rcases le_abs.mp h with hp | hn
        · rw [ite_eq_left (by linarith : lam / 2 ≤ 1 * ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)))]
          linarith only [hif_nn (lam / 2 ≤ (-1 : ℝ) * ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)))]
        · rw [ite_eq_left (by linarith : lam / 2 ≤ (-1 : ℝ) * ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)))]
          linarith only [hif_nn (lam / 2 ≤ (1 : ℝ) * ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)))]
      · rw [ite_eq_right h]; exact add_nonneg (hif_nn _) (hif_nn _)
    have hexp_tg : Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2)) ≤ taoG r (c * lam) := by
      have hmr : (r : ℝ) ≤ (max r 1 : ℝ) := by exact_mod_cast le_max_left r 1
      have hquad_le : C_mgf * (r : ℝ) * t₀ ^ 2 ≤ t₀ * (lam / 4) := by
        have hm1 : C_mgf * (max r 1 : ℝ) * t₀ ≤ lam / 4 := by
          have := mul_le_mul_of_nonneg_left (min_le_right c_mgf (lam / (4 * C_mgf * (max r 1 : ℝ))))
            (by positivity : 0 ≤ C_mgf * (max r 1 : ℝ))
          have hne : (max r 1 : ℝ) ≠ 0 := by positivity
          linarith only [this, (by field_simp [hCm_pos.ne', hne] :
            C_mgf * (max r 1 : ℝ) * (lam / (4 * C_mgf * (max r 1 : ℝ))) = lam / 4)]
        have hmr1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmr hCm_pos.le) ht0_nn
        calc C_mgf * (r : ℝ) * t₀ ^ 2 = t₀ * (C_mgf * (r : ℝ) * t₀) := by ring
          _ ≤ t₀ * (lam / 4) := mul_le_mul_of_nonneg_left (hmr1.trans hm1) ht0_nn
      refine (Real.exp_le_exp.mpr (by linarith : C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2) ≤ -(t₀ * (lam / 4)))).trans ?_
      unfold taoG
      have hc1 : c ≤ c_mgf / 4 := le_trans hc_le (le_trans (min_le_right _ _) (min_le_left _ _))
      have hc2 : c ≤ Real.sqrt (1 / (16 * C_mgf)) := le_trans hc_le (le_trans (min_le_right _ _) (min_le_right _ _))
      by_cases hbr : c_mgf ≤ lam / (4 * C_mgf * (max r 1 : ℝ))
      · rw [show t₀ = c_mgf from min_eq_left hbr, ite_eq_right hr0]
        have hlin : -(c_mgf * (lam / 4)) ≤ -|c * lam| := by
          rw [abs_of_nonneg (mul_nonneg hc_pos.le hlam)]; nlinarith
        linarith [Real.exp_le_exp.mpr hlin, Real.exp_pos (-((c * lam) ^ 2 / (r : ℝ)))]
      · rw [show t₀ = lam / (4 * C_mgf * (max r 1 : ℝ)) from min_eq_right (le_of_not_ge hbr),
          ite_eq_right hr0, max_eq_left (by exact_mod_cast Nat.pos_of_ne_zero hr0)]
        have hsq_c : c ^ 2 ≤ 1 / (16 * C_mgf) :=
          (pow_le_pow_left₀ hc_pos.le hc2 2).trans_eq (Real.sq_sqrt (by positivity))
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
        have hqexp : -((lam / (4 * C_mgf * (r : ℝ))) * (lam / 4)) ≤ -((c * lam) ^ 2 / (r : ℝ)) := by
          rw [show (lam / (4 * C_mgf * (r : ℝ))) * (lam / 4) = ((1 / (16 * C_mgf)) * lam ^ 2) / (r : ℝ) by ring,
            neg_le_neg_iff, mul_pow, show c ^ 2 * lam ^ 2 / (r : ℝ) = (c ^ 2 * lam ^ 2) / (r : ℝ) by ring]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq_c (sq_nonneg lam)) hr_pos.le
        linarith [Real.exp_le_exp.mpr hqexp, Real.exp_pos (-|c * lam|)]
    linarith
  linarith

/-! ## 2. Low-Walk and Pointwise Concentration Auxiliaries -/

private theorem tao_lemma_7_7_p5_low_aux {q₀ c₀ C₀ c_pt c_s C_q C_e1 : ℝ}
    (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    (hc₀_eq : c₀ = Real.log (101 / 100) / 2) (hC₀_eq : C₀ = (101 / 100 : ℝ) ^ 3)
    (hc₀_pos : 0 < c₀) (hC₀_pos : 0 < C₀) (hcpt_pos : 0 < c_pt) (hcs_pos : 0 < c_s) (hCq_pos : 0 < C_q)
    (hcpt_le_cs2 : c_pt ≤ c_s / 2) (hcpt_le_c096 : c_pt ≤ c₀ / 128)
    (hcs_le_80 : c_s ≤ c₀ / 80) (hcs_le_sq : c_s ≤ Real.sqrt (c₀ / (16 * (49 * C_q + 1))))
    (hquad_m : ∀ lam : Fin 2 → ℝ, vecL2Norm lam ≤ c₀ / (4 * (max (2 : ℕ) 1 : ℝ)) →
      Real.exp (-vecDot lam (pmfMean (holdPMFQ0 q₀))) * realMGF (holdPMFQ0 q₀) lam ≤
        1 + C_q * vecL2Norm lam ^ 2)
    (hCe1 : ∀ r : ℕ, 1 ≤ r → (r : ℝ) * Real.exp (-(c₀ / 16) * (r : ℝ)) ≤ C_e1 * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    {R : ℕ} (hR1 : 1 ≤ R) {v : Fin 2 → ℤ} (hv0 : (R : ℤ) ≤ v 0)
    (htg_exp : ∀ x : ℝ, 0 ≤ x → Real.exp (-c_pt * x) ≤ taoG R (c_pt * x)) :
    (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ,
        if 2 * w 0 < (R : ℤ) then stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0) ≤
      2 * C₀ * C_e1 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
        taoG R (c_pt * |(v 1 : ℝ) - (2 / (1 - q₀)) * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  set μ₂ : ℝ := 2 / (1 - q₀)
  have ⟨hμ_lo, hμ_hi⟩ := mu2_bounds_p5 hlo hhi
  have hpmf := holdPMFQ0_isDiscretePMF hq0 hq1
  have htail : HasExpTail (holdPMFQ0 q₀) c₀ C₀ := hc₀_eq ▸ hC₀_eq ▸ holdPMFQ0_hasExpTail hlo hhi
  let lamP : Fin 2 → ℝ := ![-(μ₂ * c_s), c_s]
  let lamN : Fin 2 → ℝ := ![μ₂ * c_s, -c_s]
  have hnorm_le7 : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      vecL2Norm ![-(sgn * μ₂ * c_s), sgn * c_s] ≤ 7 * c_s ∧
      vecL2Norm ![-(sgn * μ₂ * c_s), sgn * c_s] ^ 2 ≤ 49 * c_s ^ 2 := fun sgn hs => by
    have hsq1 : sgn ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsq : vecL2Norm ![-(sgn * μ₂ * c_s), sgn * c_s] ^ 2 = (μ₂ ^ 2 + 1) * c_s ^ 2 := by
      rw [vecL2Norm_sq, Fin.sum_univ_two]; dsimp; rw [show (-(sgn * μ₂ * c_s)) ^ 2 + (sgn * c_s) ^ 2 = sgn ^ 2 * ((μ₂ ^ 2 + 1) * c_s ^ 2) by ring, hsq1, one_mul]
    have h49 : vecL2Norm ![-(sgn * μ₂ * c_s), sgn * c_s] ^ 2 ≤ 49 * c_s ^ 2 := by
      rw [hsq]; exact mul_le_mul_of_nonneg_right (by nlinarith only [hμ_lo, hμ_hi]) (sq_nonneg c_s)
    have h7 := Real.sqrt_le_sqrt (by linarith [h49] : vecL2Norm ![-(sgn * μ₂ * c_s), sgn * c_s] ^ 2 ≤ (7 * c_s) ^ 2)
    rw [Real.sqrt_sq (vecL2Norm_nonneg _), Real.sqrt_sq (by positivity)] at h7
    exact ⟨h7, h49⟩
  have hm_term : ∀ m ∈ Finset.Ico 1 R,
      (∑' w : Fin 2 → ℤ, if 2 * w 0 < (R : ℤ) then stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0) ≤
        2 * C₀ * Real.exp (-(c₀ / 16) * (R : ℝ)) *
          Real.exp (-c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
    intro m hm
    have hmR : m < R := (Finset.mem_Ico.mp hm).2
    have hnormP : vecL2Norm lamP ≤ c₀ / (4 * (max (2 : ℕ) 1 : ℝ)) := by
      rw [show (4 * (max (2 : ℕ) 1 : ℝ)) = 8 by norm_num]
      have h1 : vecL2Norm lamP ≤ 7 * c_s := by simpa [lamP] using (hnorm_le7 1 (Or.inl rfl)).1
      linarith only [h1, hcs_le_80, hc₀_pos]
    have hnormN : vecL2Norm lamN ≤ c₀ / (4 * (max (2 : ℕ) 1 : ℝ)) := by
      rw [show (4 * (max (2 : ℕ) 1 : ℝ)) = 8 by norm_num]
      have h1 : vecL2Norm lamN ≤ 7 * c_s := by simpa [lamN] using (hnorm_le7 (-1) (Or.inr rfl)).1
      linarith only [h1, hcs_le_80, hc₀_pos]
    have hconvP := pmfConv_tilted_summable_and_tsum (holdPMFQ0_nonneg hq0 hq1) lamP
      (tilted_term_summable hpmf htail hnormP) m
    have hconvN := pmfConv_tilted_summable_and_tsum (holdPMFQ0_nonneg hq0 hq1) lamN
      (tilted_term_summable hpmf htail hnormN) m
    have hmgf_le : ∀ lam : Fin 2 → ℝ, vecL2Norm lam ≤ c₀ / (4 * (max (2 : ℕ) 1 : ℝ)) →
        vecL2Norm lam ^ 2 ≤ 49 * c_s ^ 2 → vecDot lam (pmfMean (holdPMFQ0 q₀)) = 0 →
        (∑' u : Fin 2 → ℤ, holdPMFQ0 q₀ u * Real.exp (vecDot lam (fun i => (u i : ℝ)))) ≤
          Real.exp (49 * C_q * c_s ^ 2) := fun lam hnl hsq hd0 => by
      have hq := hquad_m lam hnl; rw [hd0, neg_zero, Real.exp_zero, one_mul] at hq
      exact (hq.trans (by nlinarith [hCq_pos] : 1 + C_q * vecL2Norm lam ^ 2 ≤ 1 + 49 * C_q * c_s ^ 2)).trans
        ((add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _))
    have hmean0 : vecDot lamP (pmfMean (holdPMFQ0 q₀)) = 0 := by
      unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lamP, μ₂]
      rw [holdPMFQ0_mean_zero hq0 hq1, holdPMFQ0_mean_one hq0 hq1]
      field_simp [(p3Q0_pos_lt_one hq0 hq1).1.ne', sub_ne_zero.mpr hq1.ne']; ring
    have hmeanN : vecDot lamN (pmfMean (holdPMFQ0 q₀)) = 0 := by
      unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lamN, μ₂]
      rw [holdPMFQ0_mean_zero hq0 hq1, holdPMFQ0_mean_one hq0 hq1]
      field_simp [(p3Q0_pos_lt_one hq0 hq1).1.ne', sub_ne_zero.mpr hq1.ne']; ring
    have hMGF_P := hmgf_le lamP hnormP (by simpa [lamP] using (hnorm_le7 1 (Or.inl rfl)).2) hmean0
    have hMGF_N := hmgf_le lamN hnormN (by simpa [lamN] using (hnorm_le7 (-1) (Or.inr rfl)).2) hmeanN
    have hpow_cs : (m : ℝ) * (49 * C_q * c_s ^ 2) ≤ (c₀ / 16) * (R : ℝ) := by
      have hcs2 := (pow_le_pow_left₀ hcs_pos.le hcs_le_sq 2).trans_eq (Real.sq_sqrt (by positivity))
      have h1 : 49 * C_q * c_s ^ 2 ≤ c₀ / 16 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
        have hle' := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (49 * C_q + 1))).mp hcs2
        nlinarith [sq_nonneg c_s]
      exact (mul_le_mul (by exact_mod_cast hmR.le : (m : ℝ) ≤ (R : ℝ)) h1 (by positivity) (Nat.cast_nonneg R)).trans_eq
        (mul_comm _ _)
    have hpt_w : ∀ w : Fin 2 → ℤ,
        (if 2 * w 0 < (R : ℤ) then stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0) ≤
          C₀ * Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) *
            Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
            (pmfConv (holdPMFQ0 q₀) m w * Real.exp (vecDot lamP (fun i => (w i : ℝ))) +
             pmfConv (holdPMFQ0 q₀) m w * Real.exp (vecDot lamN (fun i => (w i : ℝ)))) := by
      intro w; split_ifs with hw_lt
      · by_cases hw0_z : stopPreQ0 q₀ m R w = 0
        · rw [hw0_z, zero_mul]
          exact mul_nonneg (by positivity) (add_nonneg
            (mul_nonneg (pmfConv_nonneg (holdPMFQ0_nonneg hq0 hq1) _ _) (Real.exp_pos _).le)
            (mul_nonneg (pmfConv_nonneg (holdPMFQ0_nonneg hq0 hq1) _ _) (Real.exp_pos _).le))
        obtain ⟨hm_le, hwR, _⟩ := stopPreQ0_support hw0_z
        have hzw0 : (R : ℝ) / 2 ≤ ((v - w) 0 : ℝ) := by
          have h2 : (R : ℝ) ≤ 2 * ((v - w) 0 : ℝ) := by exact_mod_cast (by simp; omega : (R : ℤ) ≤ 2 * (v - w) 0)
          linarith
        have hv0r : |(v 0 : ℝ) - (R : ℝ)| ≤ ((v - w) 0 : ℝ) := by
          rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hv0))]
          have : (w 0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hwR.le
          simp; linarith
        have hnorm_ge0 : (R : ℝ) / 2 ≤ intVecL2Norm (v - w) :=
          hzw0.trans ((le_abs_self _).trans (abs_coord_le_vecL2Norm _ 0))
        have hnorm_ge_v0 : |(v 0 : ℝ) - (R : ℝ)| ≤ intVecL2Norm (v - w) :=
          hv0r.trans ((le_abs_self _).trans (abs_coord_le_vecL2Norm _ 0))
        have hnorm_ge1 : |((v - w) 1 : ℝ)| ≤ intVecL2Norm (v - w) := abs_coord_le_vecL2Norm _ 1
        have hhold_vw : holdPMFQ0 q₀ (v - w) ≤ C₀ * Real.exp (-c₀ * intVecL2Norm (v - w)) := htail.2.2 (v - w)
        have hcs_abs : Real.exp (c_s * |(w 1 : ℝ) - μ₂ * (w 0 : ℝ)|) ≤
            Real.exp (vecDot lamP (fun i => (w i : ℝ))) + Real.exp (vecDot lamN (fun i => (w i : ℝ))) := by
          have hdp : vecDot lamP (fun i => (w i : ℝ)) = c_s * ((w 1 : ℝ) - μ₂ * (w 0 : ℝ)) := by
            unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lamP]; ring
          have hdn : vecDot lamN (fun i => (w i : ℝ)) = -(c_s * ((w 1 : ℝ) - μ₂ * (w 0 : ℝ))) := by
            unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lamN]; ring
          rw [hdp, hdn]
          rcases le_total 0 ((w 1 : ℝ) - μ₂ * (w 0 : ℝ)) with hp | hn
          · rw [abs_of_nonneg hp]; linarith [Real.exp_pos (-(c_s * ((w 1 : ℝ) - μ₂ * (w 0 : ℝ))))]
          · rw [abs_of_nonpos hn, mul_neg]; linarith [Real.exp_pos (c_s * ((w 1 : ℝ) - μ₂ * (w 0 : ℝ)))]
        have hexp_pt : Real.exp (-c₀ * intVecL2Norm (v - w)) ≤
            Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) *
              Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * Real.exp (c_s * |(w 1 : ℝ) - μ₂ * (w 0 : ℝ)|) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hN_nn : 0 ≤ intVecL2Norm (v - w) := vecL2Norm_nonneg _
          by_cases hv1R : |(v 1 : ℝ) - μ₂ * (R : ℝ)| ≤ 12 * (R : ℝ)
          · have h1 : c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)| ≤ (c₀ / 8) * (R : ℝ) := by
              have h1a := mul_le_mul_of_nonneg_left hv1R hcpt_pos.le
              have h1b : 12 * c_pt ≤ c₀ / 8 := by linarith
              exact h1a.trans ((by ring : c_pt * (12 * (R : ℝ)) = (12 * c_pt) * (R : ℝ)) ▸
                mul_le_mul_of_nonneg_right h1b (Nat.cast_nonneg R))
            have h2 := mul_le_mul (hcpt_le_c096.trans (by linarith : c₀ / 128 ≤ c₀ / 8)) hnorm_ge_v0 (abs_nonneg _) (by positivity)
            have h3 := mul_le_mul_of_nonneg_left hnorm_ge0 (by positivity : 0 ≤ c₀ / 2)
            nlinarith [mul_nonneg hcs_pos.le (abs_nonneg ((w 1 : ℝ) - μ₂ * (w 0 : ℝ)))]
          · have h12R : 12 * (R : ℝ) < |(v 1 : ℝ) - μ₂ * (R : ℝ)| := lt_of_not_ge hv1R
            have hw0_nn : (0 : ℝ) ≤ (w 0 : ℝ) := by exact_mod_cast (by omega : 0 ≤ w 0)
            have hwR_r : (w 0 : ℝ) < (R : ℝ) := by exact_mod_cast hwR
            have hμwR : μ₂ * |(w 0 : ℝ) - (R : ℝ)| ≤ 6 * (R : ℝ) := by
              rw [abs_of_nonpos (by linarith only [hwR_r])]
              have hle_diff : (R : ℝ) - (w 0 : ℝ) ≤ (R : ℝ) := by linarith only [hw0_nn]
              have hμ6 : μ₂ ≤ 6 := by linarith only [hμ_hi]
              exact (mul_le_mul hμ6 (by linarith only [hle_diff]) (by linarith only [hwR_r]) (by norm_num)).trans_eq (by ring)
            have htri : |(v 1 : ℝ) - μ₂ * (R : ℝ)| ≤
                |((v - w) 1 : ℝ)| + |(w 1 : ℝ) - μ₂ * (w 0 : ℝ)| + μ₂ * |(w 0 : ℝ) - (R : ℝ)| := by
              rw [show (v 1 : ℝ) - μ₂ * (R : ℝ) = ((v - w) 1 : ℝ) + ((w 1 : ℝ) - μ₂ * (w 0 : ℝ)) + μ₂ * ((w 0 : ℝ) - (R : ℝ)) by simp; ring]
              have h1 := abs_add_le (((v - w) 1 : ℝ) + ((w 1 : ℝ) - μ₂ * (w 0 : ℝ))) (μ₂ * ((w 0 : ℝ) - (R : ℝ)))
              have h2 := abs_add_le ((v - w) 1 : ℝ) ((w 1 : ℝ) - μ₂ * (w 0 : ℝ))
              rw [abs_mul, abs_of_nonneg (by linarith only [hμ_lo] : 0 ≤ μ₂)] at h1; linarith only [h1, h2]
            have hhalf : |(v 1 : ℝ) - μ₂ * (R : ℝ)| ≤ 2 * |((v - w) 1 : ℝ)| + 2 * |(w 1 : ℝ) - μ₂ * (w 0 : ℝ)| := by
              linarith only [h12R, hμwR, htri]
            have h1 : c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)| ≤ (c₀ / 4) * intVecL2Norm (v - w) + c_s * |(w 1 : ℝ) - μ₂ * (w 0 : ℝ)| := by
              have ha := mul_le_mul_of_nonneg_left hhalf hcpt_pos.le
              have h2cp : 2 * c_pt ≤ c₀ / 4 := by linarith only [hcpt_le_c096, hc₀_pos]
              have h2cs : 2 * c_pt ≤ c_s := by linarith only [hcpt_le_cs2]
              have hb := mul_le_mul h2cp hnorm_ge1 (abs_nonneg _) (by linarith only [hc₀_pos] : 0 ≤ c₀ / 4)
              have hc' := mul_le_mul_of_nonneg_right h2cs (abs_nonneg ((w 1 : ℝ) - μ₂ * (w 0 : ℝ)))
              linarith only [ha, hb, hc']
            have h2 := mul_le_mul (by linarith only [hcpt_le_c096, hc₀_pos] : c_pt ≤ c₀ / 4) hnorm_ge_v0 (abs_nonneg _) (by linarith only [hc₀_pos] : 0 ≤ c₀ / 4)
            have h3 : (c₀ / 8) * (R : ℝ) ≤ (c₀ / 4) * intVecL2Norm (v - w) := by
              have := mul_le_mul_of_nonneg_left hnorm_ge0 (by linarith only [hc₀_pos] : 0 ≤ c₀ / 4)
              linarith only [this]
            have h4 : (c₀ / 4) * intVecL2Norm (v - w) ≤ (c₀ / 4) * intVecL2Norm (v - w) := le_rfl
            have hN_nn : 0 ≤ c₀ * intVecL2Norm (v - w) := mul_nonneg hc₀_pos.le hN_nn
            linarith only [h1, h2, h3, h4, hN_nn]
        calc stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w)
            ≤ pmfConv (holdPMFQ0 q₀) m w * (C₀ * Real.exp (-c₀ * intVecL2Norm (v - w))) :=
              mul_le_mul (stopPreQ0_le_pmfConv hq0 hq1 m R w) hhold_vw (holdPMFQ0_nonneg hq0 hq1 _)
                (pmfConv_nonneg (holdPMFQ0_nonneg hq0 hq1) _ _)
          _ ≤ pmfConv (holdPMFQ0 q₀) m w * (C₀ * (Real.exp (-(c₀ / 8) * (R : ℝ)) *
                Real.exp (-c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
                (Real.exp (vecDot lamP (fun i => (w i : ℝ))) + Real.exp (vecDot lamN (fun i => (w i : ℝ)))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (hexp_pt.trans (mul_le_mul_of_nonneg_left hcs_abs (by positivity))) hC₀_pos.le)
                (pmfConv_nonneg (holdPMFQ0_nonneg hq0 hq1) _ _)
          _ = _ := by ring
      · exact mul_nonneg (by positivity) (add_nonneg
          (mul_nonneg (pmfConv_nonneg (holdPMFQ0_nonneg hq0 hq1) _ _) (Real.exp_pos _).le)
          (mul_nonneg (pmfConv_nonneg (holdPMFQ0_nonneg hq0 hq1) _ _) (Real.exp_pos _).le))
    have hs_term : Summable (fun w : Fin 2 → ℤ =>
        if 2 * w 0 < (R : ℤ) then stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0) :=
      Summable.of_nonneg_of_le (fun w => by split_ifs; exact mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (holdPMFQ0_nonneg hq0 hq1 _); exact le_rfl)
        (fun w => by
          split_ifs
          · exact mul_le_of_le_one_right (stopPreQ0_nonneg hq0 hq1 _ _ _)
              ((hpmf.summable.le_tsum (v - w) fun _ _ => holdPMFQ0_nonneg hq0 hq1 _).trans_eq hpmf.tsum_eq_one)
          · exact stopPreQ0_nonneg hq0 hq1 m R w)
        (stopPreQ0_summable hq0 hq1 m R)
    refine (hs_term.tsum_le_tsum hpt_w ((hconvP.1.add hconvN.1).mul_left _)).trans ?_
    rw [tsum_mul_left, hconvP.1.tsum_add hconvN.1, hconvP.2, hconvN.2]
    have hpow_bd : ∀ lam : Fin 2 → ℝ,
        (∑' u : Fin 2 → ℤ, holdPMFQ0 q₀ u * Real.exp (vecDot lam (fun i => (u i : ℝ)))) ≤
          Real.exp (49 * C_q * c_s ^ 2) →
        (∑' u : Fin 2 → ℤ, holdPMFQ0 q₀ u * Real.exp (vecDot lam (fun i => (u i : ℝ)))) ^ m ≤
          Real.exp ((c₀ / 16) * (R : ℝ)) := fun lam hmb =>
      ((pow_le_pow_left₀ (tsum_nonneg fun _ => mul_nonneg (holdPMFQ0_nonneg hq0 hq1 _) (Real.exp_pos _).le) hmb m).trans_eq
        (by rw [← Real.exp_nat_mul])).trans (Real.exp_le_exp.mpr hpow_cs)
    calc _ ≤ C₀ * Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) *
              Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * (2 * Real.exp ((c₀ / 16) * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith [hpow_bd lamP hMGF_P, hpow_bd lamN hMGF_N]) (by positivity)
      _ = 2 * C₀ * (Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp ((c₀ / 16) * (R : ℝ))) *
            Real.exp (-c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 4; ring
  refine (Finset.sum_le_sum hm_term).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hR_le : ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : R - 1 ≤ R)
  have hRe := hCe1 R hR1
  calc _ ≤ 2 * C₀ * ((R : ℝ) * Real.exp (-(c₀ / 16) * (R : ℝ))) *
            Real.exp (-c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
          linarith [mul_le_mul_of_nonneg_right hR_le
            (by positivity : 0 ≤ 2 * C₀ * Real.exp (-(c₀ / 16) * (R : ℝ)) *
              Real.exp (-c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|))]
    _ ≤ 2 * C₀ * (C_e1 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
          taoG R (c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hRe (by positivity))
          (htg_exp _ (abs_nonneg _)) (Real.exp_pos _).le
          (mul_nonneg (by positivity) (le_trans (mul_nonneg (Nat.cast_nonneg R) (Real.exp_pos _).le) hRe)))
          (Real.exp_pos _).le
    _ = _ := by ring

private theorem tao_lemma_7_7_p5_pointwise_aux {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    ∃ c_pt C_pt : ℝ, 0 < c_pt ∧ 0 < C_pt ∧ ∀ (r : ℕ) (v : Fin 2 → ℤ),
      stopAtQ0 q₀ r v ≤
        C_pt * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
          taoG r (c_pt * |(v 1 : ℝ) - (2 / (1 - q₀)) * (r : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (r : ℝ)|) := by
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  set μ₂ : ℝ := 2 / (1 - q₀)
  have ⟨hμ_lo, hμ_hi⟩ := mu2_bounds_p5 hlo hhi
  have ⟨hp3_lo, hp3_hi⟩ := p3Q0_bounds_p5 hlo hhi
  have hμ1_lo : 5 ≤ 1 / p3Q0 q₀ := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hμ1_hi : 1 / p3Q0 q₀ ≤ 7 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hpmf := holdPMFQ0_isDiscretePMF hq0 hq1
  set c₀ : ℝ := Real.log (101 / 100) / 2
  set C₀ : ℝ := (101 / 100 : ℝ) ^ 3
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have htail : HasExpTail (holdPMFQ0 q₀) c₀ C₀ := holdPMFQ0_hasExpTail hlo hhi
  obtain ⟨c_h, C_h, hch_pos, hCh_pos, hhold_pt, _⟩ := tao_lemma_7_6_p5_hold hlo hhi
  obtain ⟨C_Ico, hCI_pos, hIco⟩ := sum_Ico_m_inv_taoG_mu_le (c := c_h / 2) (by positivity) hμ1_lo hμ1_hi
  obtain ⟨C_q, hCq_pos, hquad_m⟩ := centered_mgf_quad_bound hpmf htail
  have hμ1_eq : 2 / ((1 - q₀) * p3Q0 q₀) = μ₂ * (1 / p3Q0 q₀) := by
    dsimp [μ₂]; field_simp [(p3Q0_pos_lt_one hq0 hq1).1.ne', sub_ne_zero.mpr hq1.ne']
  set c_s : ℝ := min (c₀ / 80) (Real.sqrt (c₀ / (16 * (49 * C_q + 1))))
  have hcs_pos : 0 < c_s := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  set c_pt : ℝ := min (min (c_h / 56) (c₀ / 128)) (c_s / 2)
  have hcpt_pos : 0 < c_pt := lt_min (lt_min (by positivity) (by positivity)) (half_pos hcs_pos)
  have hcpt_le_ch56 : c_pt ≤ c_h / 56 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hcpt_le_c0128 : c_pt ≤ c₀ / 128 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hcpt_le_cs2 : c_pt ≤ c_s / 2 := min_le_right _ _
  obtain ⟨C_e0, hCe0_pos, hCe0⟩ := hr_exp_le_rpow (a := c₀ / 4) (by positivity)
  obtain ⟨C_e1, hCe1_pos, hCe1⟩ := hr_exp_le_rpow (a := c₀ / 16) (by positivity)
  have hz_sum := summable_exp_neg_intVecL2Norm (c := c₀ / 8) (by positivity)
  set C_zsum : ℝ := ∑' z : Fin 2 → ℤ, Real.exp (-(c₀ / 8) * intVecL2Norm z)
  have hCz_nn : 0 ≤ C_zsum := tsum_nonneg fun _ => (Real.exp_pos _).le
  set C_pt : ℝ := max 1 (C₀ * C_e0 + 2 * C₀ * C_e1 + 2 * C_h * C_Ico * C₀ * C_zsum)
  have hCpt_pos : 0 < C_pt := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c_pt, C_pt, hcpt_pos, hCpt_pos, fun r v => ?_⟩
  by_cases hsv : stopAtQ0 q₀ r v = 0
  · rw [hsv]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCpt_pos.le
      (Real.rpow_nonneg (le_trans zero_le_one (by exact_mod_cast le_max_right r 1)) _)) (taoG_nonneg _ _))
      (Real.exp_pos _).le
  have hv0 : (r : ℤ) ≤ v 0 := stopAtQ0_support_ge hsv
  cases r with
  | zero =>
    have hv_eq : v = 0 := by by_contra hne; unfold stopAtQ0 at hsv; simp [hne] at hsv
    subst hv_eq; rw [stopAtQ0]
    simp only [Pi.zero_apply, Int.cast_zero, Nat.cast_zero, mul_zero, sub_self, abs_zero,
      max_eq_right zero_le_one, Real.one_rpow, mul_one, taoG, ↓reduceIte, neg_zero, Real.exp_zero]
    exact le_max_left 1 _
  | succ r =>
    set R : ℕ := r + 1
    have hR1 : 1 ≤ R := by omega
    have htg_exp : ∀ x : ℝ, 0 ≤ x → Real.exp (-c_pt * x) ≤ taoG R (c_pt * x) := fun x hx => by
      unfold taoG; rw [ite_eq_right (by omega : R ≠ 0), abs_of_nonneg (mul_nonneg hcpt_pos.le hx),
        show -c_pt * x = -(c_pt * x) by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    have hstop_val : stopAtQ0 q₀ R v =
        (∑' w, stopPreQ0 q₀ 0 R w * holdPMFQ0 q₀ (v - w)) +
          ∑ m ∈ Finset.Ico 1 R, ∑' w, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) := by
      change (if (R : ℤ) ≤ v 0 then ∑ m ∈ Finset.range R, ∑' w, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0) = _
      rw [ite_eq_left hv0, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hR1]
    have hm0_val : ∑' w, stopPreQ0 q₀ 0 R w * holdPMFQ0 q₀ (v - w) = holdPMFQ0 q₀ v := by
      rw [show (fun w => stopPreQ0 q₀ 0 R w * holdPMFQ0 q₀ (v - w)) = fun w => if w = 0 then holdPMFQ0 q₀ v else 0 by
        ext w; unfold stopPreQ0; by_cases hw : w = 0 <;> simp [hw, hR1], tsum_ite_eq]
    have hm0_bd : holdPMFQ0 q₀ v ≤
        C₀ * C_e0 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
          taoG R (c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
      have hnorm_R : (R : ℝ) ≤ intVecL2Norm v :=
        (by exact_mod_cast hv0 : (R : ℝ) ≤ (v 0 : ℝ)).trans ((le_abs_self _).trans (abs_coord_le_vecL2Norm _ 0))
      have hnorm_v0 : |(v 0 : ℝ) - (R : ℝ)| ≤ intVecL2Norm v := by
        have h0 : |(v 0 : ℝ)| ≤ intVecL2Norm v := abs_coord_le_vecL2Norm (fun i => (v i : ℝ)) 0
        have hvr : (R : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast hv0
        rw [abs_of_nonneg (sub_nonneg.mpr hvr)]; rw [abs_of_nonneg (by linarith only [hvr, Nat.cast_nonneg (α := ℝ) R])] at h0
        linarith only [h0, Nat.cast_nonneg (α := ℝ) R]
      have hnorm_v1 : |(v 1 : ℝ) - μ₂ * (R : ℝ)| ≤ 7 * intVecL2Norm v := by
        have h1 : |(v 1 : ℝ)| ≤ intVecL2Norm v := abs_coord_le_vecL2Norm (fun i => (v i : ℝ)) 1
        have htri := abs_sub (v 1 : ℝ) (μ₂ * (R : ℝ))
        rw [abs_of_nonneg (by positivity : 0 ≤ μ₂ * (R : ℝ))] at htri
        have hμR : μ₂ * (R : ℝ) ≤ 6 * intVecL2Norm v :=
          (mul_le_mul (by linarith only [hμ_hi] : μ₂ ≤ 6) hnorm_R (Nat.cast_nonneg R) (by norm_num)).trans_eq (by ring)
        linarith only [h1, htri, hμR]
      have hexp_split : Real.exp (-c₀ * intVecL2Norm v) ≤
          Real.exp (-(c₀ / 4) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) *
            Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
        rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul (hcpt_le_c0128.trans (by linarith : c₀ / 128 ≤ c₀ / 14)) hnorm_v1 (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul (hcpt_le_c0128.trans (by linarith : c₀ / 128 ≤ c₀ / 4)) hnorm_v0 (abs_nonneg _) (by positivity)
        nlinarith
      have hR1_le : Real.exp (-(c₀ / 4) * (R : ℝ)) ≤ C_e0 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        (le_mul_of_one_le_left (Real.exp_pos _).le (by exact_mod_cast hR1)).trans (hCe0 R hR1)
      exact (htail.2.2 v).trans ((mul_le_mul_of_nonneg_left hexp_split hC₀_pos.le).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul hR1_le (htg_exp _ (abs_nonneg _)) (Real.exp_pos _).le (by positivity))
          (Real.exp_pos _).le) hC₀_pos.le).trans_eq (by ring)))
    have hm_split : ∑ m ∈ Finset.Ico 1 R, ∑' w, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) =
        (∑ m ∈ Finset.Ico 1 R, ∑' w, if 2 * w 0 < (R : ℤ) then stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0) +
        (∑ m ∈ Finset.Ico 1 R, ∑' w, if (R : ℤ) ≤ 2 * w 0 then stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
      have hsa : Summable (fun w => stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w)) :=
        Summable.of_nonneg_of_le (fun w => mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (holdPMFQ0_nonneg hq0 hq1 _))
          (fun w => mul_le_of_le_one_right (stopPreQ0_nonneg hq0 hq1 _ _ _)
            ((hpmf.summable.le_tsum (v - w) fun _ _ => holdPMFQ0_nonneg hq0 hq1 _).trans_eq hpmf.tsum_eq_one))
          (stopPreQ0_summable hq0 hq1 m R)
      have hs1 := Summable.of_nonneg_of_le (g := fun w => if 2 * w 0 < (R : ℤ) then stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0)
        (fun w => by split_ifs; exact mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (holdPMFQ0_nonneg hq0 hq1 _); exact le_rfl)
        (fun w => by split_ifs; exact le_rfl; exact mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (holdPMFQ0_nonneg hq0 hq1 _)) hsa
      have hs2 := Summable.of_nonneg_of_le (g := fun w => if (R : ℤ) ≤ 2 * w 0 then stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0)
        (fun w => by split_ifs; exact mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (holdPMFQ0_nonneg hq0 hq1 _); exact le_rfl)
        (fun w => by split_ifs; exact le_rfl; exact mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (holdPMFQ0_nonneg hq0 hq1 _)) hsa
      rw [← hs1.tsum_add hs2]
      exact tsum_congr fun w => by by_cases h : 2 * w 0 < (R : ℤ) <;> [simp [h, show ¬ (R : ℤ) ≤ 2 * w 0 by omega]; simp [h, show (R : ℤ) ≤ 2 * w 0 by omega]]
    have hlow_bd := tao_lemma_7_7_p5_low_aux hlo hhi rfl rfl hc₀_pos hC₀_pos hcpt_pos hcs_pos hCq_pos
      hcpt_le_cs2 hcpt_le_c0128 (min_le_left _ _) (min_le_right _ _) hquad_m hCe1 hR1 hv0 htg_exp
    have hhigh_bd : (∑ m ∈ Finset.Ico 1 R, ∑' w, if (R : ℤ) ≤ 2 * w 0 then stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0) ≤
        2 * C_h * C_Ico * C₀ * C_zsum * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
          taoG R (c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
      let G_z : ℕ → (Fin 2 → ℤ) → ℝ := fun m z =>
        if (R : ℤ) ≤ 2 * (v - z) 0 ∧ (v - z) 0 < (R : ℤ) then stopPreQ0 q₀ m R (v - z) * holdPMFQ0 q₀ z else 0
      have hre : ∀ m ∈ Finset.Ico 1 R, (∑' w, if (R : ℤ) ≤ 2 * w 0 then stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0) =
          ∑' z, G_z m z := fun m _ => by
        let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := ⟨fun z => v - z, fun w => v - w, fun _ => by simp, fun _ => by simp⟩
        rw [← e.tsum_eq]; refine tsum_congr fun z => ?_
        have hss : v - (v - z) = z := by ext i; simp
        change (if (R : ℤ) ≤ 2 * (v - z) 0 then stopPreQ0 q₀ m R (v - z) * holdPMFQ0 q₀ (v - (v - z)) else 0) = _
        rw [hss]; dsimp only [G_z]
        by_cases hs : stopPreQ0 q₀ m R (v - z) = 0
        · simp [hs]
        · have hlt : (v - z) 0 < (R : ℤ) := (stopPreQ0_support hs).2.1
          by_cases h1 : (R : ℤ) ≤ 2 * (v - z) 0
          · rw [ite_eq_left h1, ite_eq_left ⟨h1, hlt⟩]
          · rw [ite_eq_right h1, ite_eq_right fun hh => h1 hh.1]
      have hG_sum : ∀ m, Summable (G_z m) := fun m =>
        Summable.of_nonneg_of_le (fun z => by dsimp [G_z]; split_ifs; exact mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (holdPMFQ0_nonneg hq0 hq1 _); exact le_rfl)
          (fun z => by
            dsimp [G_z]; split_ifs
            · exact mul_le_of_le_one_left (holdPMFQ0_nonneg hq0 hq1 z)
                ((stopPreQ0_le_pmfConv hq0 hq1 _ _ _).trans (pmfConv_le_one hpmf _ _))
            · exact holdPMFQ0_nonneg hq0 hq1 z) hpmf.summable
      rw [Finset.sum_congr rfl hre, ← tsum_finset_sum' (Finset.Ico 1 R) fun m _ => hG_sum m]
      have hz_pt : ∀ z : Fin 2 → ℤ, (∑ m ∈ Finset.Ico 1 R, G_z m z) ≤
          2 * C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            taoG R (c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
            Real.exp (-(c₀ / 8) * intVecL2Norm z) := fun z => by
        by_cases hzc : (R : ℤ) ≤ 2 * (v - z) 0 ∧ (v - z) 0 < (R : ℤ)
        · have hhalf : (R : ℝ) / 2 ≤ ((v - z) 0 : ℝ) := by
            have : (R : ℝ) ≤ 2 * ((v - z) 0 : ℝ) := by exact_mod_cast hzc.1
            linarith
          have hz0_ge : |(v 0 : ℝ) - (R : ℝ)| ≤ intVecL2Norm z := by
            rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hv0))]
            have h2 : (v 0 : ℝ) - (R : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast (by simp at hzc; omega : v 0 - (R : ℤ) ≤ z 0)
            exact h2.trans ((le_abs_self _).trans (abs_coord_le_vecL2Norm _ 0))
          have hm_le : ∀ m ∈ Finset.Ico 1 R, G_z m z ≤
              holdPMFQ0 q₀ z * (C_h * (m : ℝ)⁻¹ *
                taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - (1 / p3Q0 q₀) * (m : ℝ)|) *
                taoG R ((c_h / 14) * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)|)) := fun m hm => by
            have hm1 := (Finset.mem_Ico.mp hm).1; have hmR := (Finset.mem_Ico.mp hm).2
            change (if (R : ℤ) ≤ 2 * (v - z) 0 ∧ (v - z) 0 < (R : ℤ) then stopPreQ0 q₀ m R (v - z) * holdPMFQ0 q₀ z else 0) ≤ _
            rw [ite_eq_left hzc, mul_comm]
            exact mul_le_mul_of_nonneg_left
              ((stopPreQ0_le_pmfConv hq0 hq1 m R (v - z)).trans
                (tao_lemma_7_7_p5_hold_diag_le hlo hhi rfl hch_pos hCh_pos hhold_pt hm1 hmR (v - z)))
              (holdPMFQ0_nonneg hq0 hq1 z)
          have hIco_use := hIco R ((v - z) 0 : ℝ) hR1 hhalf
          have hsum_m : ∑ m ∈ Finset.Ico 1 R, G_z m z ≤
              holdPMFQ0 q₀ z * C_h * C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                taoG R ((c_h / 14) * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)|) := by
            refine (Finset.sum_le_sum hm_le).trans ?_
            rw [Finset.sum_congr rfl fun (m : ℕ) _ => (by ring :
              holdPMFQ0 q₀ z * (C_h * (m : ℝ)⁻¹ * taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - (1 / p3Q0 q₀) * (m : ℝ)|) *
                taoG R ((c_h / 14) * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)|)) =
              (holdPMFQ0 q₀ z * C_h * taoG R ((c_h / 14) * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)|)) *
                ((m : ℝ)⁻¹ * taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - (1 / p3Q0 q₀) * (m : ℝ)|))), ← Finset.mul_sum]
            exact (mul_le_mul_of_nonneg_left hIco_use (mul_nonneg (mul_nonneg (holdPMFQ0_nonneg hq0 hq1 z) hCh_pos.le) (taoG_nonneg _ _))).trans_eq (by ring)
          have htg_shift : Real.exp (-(c₀ / 4) * intVecL2Norm z) *
              taoG R ((c_h / 14) * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)|) ≤
              2 * taoG R (c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) := by
            by_cases hzv : |(v 1 : ℝ) - μ₂ * (R : ℝ)| ≤ 24 * intVecL2Norm z
            · have h1 : Real.exp (-(c₀ / 4) * intVecL2Norm z) ≤ Real.exp (-c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) :=
                Real.exp_le_exp.mpr (by
                  have hnn : 0 ≤ intVecL2Norm z := vecL2Norm_nonneg _
                  have ha := mul_le_mul_of_nonneg_left hzv hcpt_pos.le
                  have hb := mul_le_mul_of_nonneg_right hcpt_le_c0128 hnn
                  linarith only [ha, hb, mul_nonneg hc₀_pos.le hnn])
              have htg2 : taoG R ((c_h / 14) * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)|) ≤ 2 := by
                unfold taoG; rw [ite_eq_right (by omega : R ≠ 0)]
                linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ ((c_h / 14) * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)|) ^ 2 / (R : ℝ))),
                  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg ((c_h / 14) * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)|)))]
              exact (mul_le_mul (h1.trans (htg_exp _ (abs_nonneg _))) htg2 (taoG_nonneg _ _) (taoG_nonneg _ _)).trans_eq (mul_comm _ _)
            · have hgt := lt_of_not_ge hzv
              have htri : |(v 1 : ℝ) - μ₂ * (R : ℝ)| ≤
                  |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)| + |(z 1 : ℝ)| + μ₂ * |(z 0 : ℝ)| + μ₂ * |(v 0 : ℝ) - (R : ℝ)| := by
                rw [show (v 1 : ℝ) - μ₂ * (R : ℝ) = (((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)) + (z 1 : ℝ) - μ₂ * (z 0 : ℝ) + μ₂ * ((v 0 : ℝ) - (R : ℝ)) by simp; ring]
                have h1 := abs_add_le ((((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)) + (z 1 : ℝ) - μ₂ * (z 0 : ℝ)) (μ₂ * ((v 0 : ℝ) - (R : ℝ)))
                have h2 := abs_sub ((((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)) + (z 1 : ℝ)) (μ₂ * (z 0 : ℝ))
                have h3 := abs_add_le (((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)) (z 1 : ℝ)
                rw [abs_mul, abs_of_nonneg (by linarith only [hμ_lo] : 0 ≤ μ₂)] at h1 h2; linarith only [h1, h2, h3]
              have h4th : |(v 1 : ℝ) - μ₂ * (R : ℝ)| ≤ 4 * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)| := by
                have hz0 : |(z 0 : ℝ)| ≤ intVecL2Norm z := abs_coord_le_vecL2Norm (fun i => (z i : ℝ)) 0
                have hz1 : |(z 1 : ℝ)| ≤ intVecL2Norm z := abs_coord_le_vecL2Norm (fun i => (z i : ℝ)) 1
                have hμ6 : μ₂ ≤ 6 := by linarith only [hμ_hi]
                have hμ_z0 : μ₂ * |(z 0 : ℝ)| ≤ 6 * intVecL2Norm z := mul_le_mul hμ6 hz0 (abs_nonneg _) (by norm_num)
                have hμ_v0 : μ₂ * |(v 0 : ℝ) - (R : ℝ)| ≤ 6 * intVecL2Norm z := mul_le_mul hμ6 hz0_ge (abs_nonneg _) (by norm_num)
                have hnn : 0 ≤ intVecL2Norm z := vecL2Norm_nonneg _
                linarith only [hgt, htri, hz1, hμ_z0, hμ_v0, hnn]
              have hmono := taoG_mono_abs (n := R) (y := c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|)
                (x := (c_h / 14) * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)|) (by
                  rw [abs_of_nonneg (mul_nonneg hcpt_pos.le (abs_nonneg _)),
                    abs_of_nonneg (mul_nonneg (by linarith only [hch_pos] : 0 ≤ c_h / 14) (abs_nonneg _))]
                  exact (mul_le_mul hcpt_le_ch56 h4th (abs_nonneg _) (by linarith only [hch_pos] : 0 ≤ c_h / 56)).trans_eq (by ring))
              have he1 := Real.exp_le_one_iff.mpr (by
                have hnn : 0 ≤ intVecL2Norm z := vecL2Norm_nonneg _
                exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc₀_pos]) hnn : -(c₀ / 4) * intVecL2Norm z ≤ 0)
              linarith only [mul_le_mul he1 hmono (taoG_nonneg _ _) zero_le_one, taoG_nonneg R (c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|)]
          have hz_rem := Real.exp_le_exp.mpr (by
            have hnn : 0 ≤ intVecL2Norm z := vecL2Norm_nonneg _
            have ha := mul_le_mul hcpt_le_c0128 hz0_ge (abs_nonneg _) (by positivity)
            linarith only [ha, mul_nonneg hc₀_pos.le hnn] :
            -(3 * c₀ / 4) * intVecL2Norm z ≤ -c_pt * |(v 0 : ℝ) - (R : ℝ)| + -(c₀ / 8) * intVecL2Norm z)
          rw [Real.exp_add] at hz_rem
          have hmax_nn : 0 ≤ (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_nonneg (le_trans zero_le_one (by exact_mod_cast le_max_right R 1)) _
          have hC_nn : 0 ≤ C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_nonneg (mul_nonneg (mul_nonneg hCh_pos.le hCI_pos.le) hC₀_pos.le) hmax_nn
          refine hsum_m.trans ?_
          calc holdPMFQ0 q₀ z * C_h * C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                  taoG R ((c_h / 14) * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)|)
              ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm z)) * C_h * C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                  taoG R ((c_h / 14) * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)|) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (htail.2.2 z) hCh_pos.le) hCI_pos.le) hmax_nn) (taoG_nonneg _ _)
            _ = C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                  (Real.exp (-(c₀ / 4) * intVecL2Norm z) * taoG R ((c_h / 14) * |((v - z) 1 : ℝ) - μ₂ * ((v - z) 0 : ℝ)|)) *
                  Real.exp (-(3 * c₀ / 4) * intVecL2Norm z) := by
                rw [show Real.exp (-c₀ * intVecL2Norm z) =
                  Real.exp (-(c₀ / 4) * intVecL2Norm z) * Real.exp (-(3 * c₀ / 4) * intVecL2Norm z) by
                    rw [← Real.exp_add]; congr 1; ring]; ring
            _ ≤ (C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                  (2 * taoG R (c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|))) *
                  (Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * Real.exp (-(c₀ / 8) * intVecL2Norm z)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left htg_shift hC_nn) hz_rem
                  (Real.exp_pos _).le (mul_nonneg hC_nn (mul_nonneg (by norm_num) (taoG_nonneg _ _)))
            _ = _ := by ring
        · have hz0 : ∑ m ∈ Finset.Ico 1 R, G_z m z = 0 :=
            Finset.sum_eq_zero fun m _ => by
              change (if (R : ℤ) ≤ 2 * (v - z) 0 ∧ (v - z) 0 < (R : ℤ) then _ else 0) = 0
              exact ite_eq_right hzc
          rw [hz0]
          have hmax_nn : 0 ≤ (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_nonneg (le_trans zero_le_one (by exact_mod_cast le_max_right R 1)) _
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCh_pos.le) hCI_pos.le) hC₀_pos.le) hmax_nn) (taoG_nonneg _ _)) (Real.exp_pos _).le) (Real.exp_pos _).le
      exact ((summable_sum fun m _ => hG_sum m).tsum_le_tsum hz_pt (hz_sum.mul_left _)).trans_eq
        (by rw [tsum_mul_left]; ring)
    rw [hstop_val, hm0_val, hm_split]
    have hCpt_le := le_max_right 1 (C₀ * C_e0 + 2 * C₀ * C_e1 + 2 * C_h * C_Ico * C₀ * C_zsum)
    exact (by linarith : _ ≤ (C₀ * C_e0 + 2 * C₀ * C_e1 + 2 * C_h * C_Ico * C₀ * C_zsum) *
      (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) * taoG R (c_pt * |(v 1 : ℝ) - μ₂ * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpt_le (by positivity)) (taoG_nonneg _ _)) (Real.exp_pos _).le)

/-! ## 3. Main `p = 5` Lemma 7.7 (`tao_lemma_7_7_p5_stop`) -/

/-- **Tao (2022), Lemma 7.7 for `p = 5` (`stopAtQ0`):**
    Local `O(max(r, 1)^{-1/2} G_r(c |L - μ₂(q₀) r|) e^{-c |j - r|})` concentration and
    Chernoff tail `O(G_r(c λ))` uniformly for `q₀ ∈ [163 / 256, 327 / 512]`. -/
theorem tao_lemma_7_7_p5_stop {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (r : ℕ) (v : Fin 2 → ℤ),
        stopAtQ0 q₀ r v ≤
          C * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            taoG r (c * |(v 1 : ℝ) - (2 / (1 - q₀)) * (r : ℝ)|) * Real.exp (-c * |(v 0 : ℝ) - (r : ℝ)|)) ∧
      (∀ (r : ℕ) (lam : ℝ), 0 ≤ lam →
        (∑' v : Fin 2 → ℤ, if lam ≤ |(v 1 : ℝ) - (2 / (1 - q₀)) * (r : ℝ)| then stopAtQ0 q₀ r v else 0) ≤
          C * taoG r (c * lam)) := by
  obtain ⟨c_tail, hct_pos, htail_bd⟩ := tao_lemma_7_7_p5_tail_aux hlo hhi
  obtain ⟨c_pt, C_pt, hcpt_pos, hCpt_pos, hpt_bd⟩ := tao_lemma_7_7_p5_pointwise_aux hlo hhi
  set c : ℝ := min c_tail c_pt
  refine ⟨c, max 4 C_pt, lt_min hct_pos hcpt_pos, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_, ?_⟩
  · intro r v
    have hmono := taoG_mono_abs (n := r)
      (y := c * |(v 1 : ℝ) - (2 / (1 - q₀)) * (r : ℝ)|)
      (x := c_pt * |(v 1 : ℝ) - (2 / (1 - q₀)) * (r : ℝ)|) (by
        rw [abs_of_nonneg (mul_nonneg (lt_min hct_pos hcpt_pos).le (abs_nonneg _)),
          abs_of_nonneg (mul_nonneg hcpt_pos.le (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c_tail c_pt)) (abs_nonneg ((v 0 : ℝ) - (r : ℝ))))
    exact (hpt_bd r v).trans (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 4 C_pt) (Real.rpow_nonneg (le_trans zero_le_one (by exact_mod_cast le_max_right r 1)) _)) hmono (taoG_nonneg _ _)
        (mul_nonneg (le_trans (by norm_num) (le_max_left 4 C_pt)) (Real.rpow_nonneg (le_trans zero_le_one (by exact_mod_cast le_max_right r 1)) _)))
      hexp (Real.exp_pos _).le (mul_nonneg (mul_nonneg (le_trans (by norm_num) (le_max_left 4 C_pt)) (Real.rpow_nonneg (le_trans zero_le_one (by exact_mod_cast le_max_right r 1)) _)) (taoG_nonneg _ _)))
  · intro r lam hlam
    exact (htail_bd c (lt_min hct_pos hcpt_pos) (min_le_left _ _) r lam hlam).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (taoG_nonneg _ _))

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7P5StopLemma77.lean | Approved | 2026-12-28 -/
