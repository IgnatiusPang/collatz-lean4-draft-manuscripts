/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import PostTaoBridge.OddCTwoBarrierIterBase

/-!
# Exact Two-Barrier Gambler's Ruin, Wald Exit Time, & Carry Transfer (`PT #318` Ruin & Wald)

Builds on `OddCTwoBarrierOvershootBase` and `OddCTwoBarrierIterBase`:

1. **Exact `p = 3` martingale conservation, overshoot brackets, and geometric `q_K` decay**:
   `twoBarrierIter_p3_martingale_and_q`.
2. **Exact all-odd `p ≥ 5` martingale conservation, overshoot brackets, and geometric `q_K`
   decay**: `twoBarrierIter_p_ge5_martingale_and_q`.
3. **Two-barrier exit-probability brackets and two-sided Wald expected exit-time bounds**:
   - `two_barrier_p3_exit_and_wald`: finite-`K` brackets, `K → ∞` limit
     `(6 - 4A) / (9B - 4A) ≤ pB ≤ (3 - A) / (3B - A)`, Wald bounds, and universal
     `(a + 2) / negMu3`.
   - `two_barrier_p_ge5_exit_and_wald`: finite-`K` brackets, strict `(p / 2)^(-θ_-(p))`
     sharpening over `PT #317`, Wald bounds, and universal `(b + log_2(p / 2)) / muP p`.
4. **Exact actual-orbit carry transfers on `dyadicOddShell M`**:
   - `oddShell_downward_carry_transfer` (all odd `p ≥ 3`, odd `c ≥ 1`, zero carry loss).
   - `oddShell_p3_upward_carry_transfer` (`p = 3`, `M ≥ max 13 (2 * Nat.log 2 c + 6)`, factor `2`).

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCTwoBarrierRuinAndWald

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCLundbergRuinAndExcursionDualityCore
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCTwoBarrierIterBase

/-! ## 1. Exact `p = 3` and All-Odd `p ≥ 5` Martingale & `q_K` Decay Laws -/

/-- Exact `p = 3` martingale conservation, overshoot brackets, and geometric `q_K` decay. -/
theorem twoBarrierIter_p3_martingale_and_q {A B : ℝ} (hA : 0 < A) (_hAB : A < B) :
    ∀ (K : ℕ) (r : ℝ), A < r → r < B →
      let st := twoBarrierIter 3 1 A B K r
      (A / 3) * st.pA ≤ st.sumRA ∧ st.sumRA ≤ (2 * A / 3) * st.pA ∧
      B * st.pB ≤ st.sumRB ∧ st.sumRB ≤ (3 * B / 2) * st.pB ∧
      A * st.q ≤ st.sumRRem ∧ st.sumRRem ≤ B * st.q ∧
      st.sumRA + st.sumRB + st.sumRRem = r ∧
      (∀ α : ℝ, 0 < α → α < 1 → st.q ≤ (r / A) ^ α * phiUp 3 α ^ K) := by
  intro K
  induction K with
  | zero =>
      intro r hAr hrB
      simp only [twoBarrierIter, mul_zero, le_refl, true_and, mul_one, hAr.le, hrB.le, pow_zero]
      exact ⟨by ring, fun α hα0 _ =>
        Real.one_le_rpow ((one_le_div hA).mpr hAr.le) hα0.le⟩
  | succ K ih =>
      intro r hAr hrB
      have hr_pos : 0 < r := lt_trans hA hAr
      have hB_pos : 0 < B := lt_trans hr_pos hrB
      set kL := kLo 3 r A; set kH := kHiNat 3 r B
      set wA := (1 / 2 : ℝ) ^ (kL - 1); set r0 := r * (3 : ℝ) / (2 : ℝ) ^ kL
      set up := Finset.Icc 1 kH; set act := Finset.Ico (kH + 1) kL
      set step := fun v : ℕ => twoBarrierIter 3 1 A B K (r * (3 : ℝ) / (2 : ℝ) ^ v)
      have hkL_spec := kLo_spec (p := 3) (by decide) hA hAr
      have hkH_lt : kH < kL := kHiNat_lt_kLo (p := 3) (by decide) hA hAr hrB
      have hact_mem : ∀ v ∈ act, A < r * 3 / (2 : ℝ) ^ v ∧ r * 3 / (2 : ℝ) ^ v < B := fun v hv => by
        obtain ⟨hv1, hv2⟩ := Finset.mem_Ico.mp hv
        refine ⟨hkL_spec.2.2.2.1 v (by omega) hv2, ?_⟩
        by_contra hge; push Not at hge
        have := (kHiNat_spec hr_pos hB_pos (by decide : 3 ≤ 3) v (by omega)).mp hge; omega
      have hup_mem : ∀ v ∈ up, B ≤ r * 3 / (2 : ℝ) ^ v ∧ r * 3 / (2 : ℝ) ^ v < (3 * B / 2) := fun v hv => by
        obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
        have hbd := upward_overshoot_bounds (p := 3) (by decide) hv1 hB_pos hrB
          ((kHiNat_spec hr_pos hB_pos (by decide : 3 ≤ 3) v hv1).mpr hv2)
        exact ⟨hbd.1, by linarith [hbd.2.1]⟩
      have hih_v := fun v (hv : v ∈ act) => ih _ (hact_mem v hv).1 (hact_mem v hv).2
      have hlow_bd := (downward_overshoot_brackets hA hAr).1
      have hlow_eq : r * 3 / (2 : ℝ) ^ kL / A * A * (2 / 3 : ℝ) = (2 / 3 : ℝ) * r0 := by
        dsimp [r0]; rw [div_mul_cancel₀ _ hA.ne']; ring
      have hlow_lo : A / 3 ≤ (2 / 3 : ℝ) * r0 := by linarith [hlow_bd.1, hlow_eq]
      have hlow_hi : (2 / 3 : ℝ) * r0 ≤ 2 * A / 3 := by linarith [hlow_bd.2, hlow_eq]
      have hcons : (twoBarrierIter 3 1 A B (K + 1) r).sumRA +
          (twoBarrierIter 3 1 A B (K + 1) r).sumRB + (twoBarrierIter 3 1 A B (K + 1) r).sumRRem = r := by
        change (wA * ((2 / 3 : ℝ) * r0) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRA) +
          ((∑ v ∈ up, (1 / 2 : ℝ) ^ v * (r * 3 / (2 : ℝ) ^ v)) +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRB) +
          (∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRRem) = r
        have hact_eq : ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRA +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRB +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRRem =
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (r * 3 / (2 : ℝ) ^ v) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v hv => by
            have := (hih_v v hv).2.2.2.2.2.2.1
            calc _ = (1 / 2 : ℝ) ^ v * ((step v).sumRA + (step v).sumRB + (step v).sumRRem) := by ring
              _ = _ := by rw [this]
        have htail_r : (∑' w : ℕ, (1 / 2 : ℝ) ^ (kL + w) * (r * 3 / (2 : ℝ) ^ (kL + w))) =
            wA * ((2 / 3 : ℝ) * r0) := by
          have heq : (fun w : ℕ => (1 / 2 : ℝ) ^ (kL + w) * (r * 3 / (2 : ℝ) ^ (kL + w))) =
              fun w : ℕ => wA * r0 * (((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((1 : ℝ) / (2 : ℝ) ^ w)) :=
            funext fun w => by
              have hdiv : r * 3 / (2 : ℝ) ^ (kL + w) = r0 * ((1 : ℝ) / (2 : ℝ) ^ w) := by
                dsimp [r0]; rw [pow_add, ← div_div]; ring
              rw [pow_half_add_split (by omega), hdiv]; ring
          rw [heq, tsum_mul_left, geom0_mass_value_and_log_tsum.2.1]; ring
        have hfull_r : (∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1) * (r * 3 / (2 : ℝ) ^ (w + 1))) = r := by
          have h := (geom_half_char_and_mean_tsums (p := 3) (by decide)).2.2.1 1 one_pos
          norm_num at h
          have heq : (fun w : ℕ => (1 / 2 : ℝ) ^ (w + 1) * (r * 3 / (2 : ℝ) ^ (w + 1))) =
              fun w : ℕ => r * ((1 / 2 : ℝ) ^ (w + 1) * (3 / (2 : ℝ) ^ (w + 1))) :=
            funext fun w => by ring
          rw [heq, tsum_mul_left, h, phiUp_three_root_unique.1, mul_one]
        have hs_r : Summable (fun v : ℕ => (1 / 2 : ℝ) ^ v * (r * 3 / (2 : ℝ) ^ v)) := by
          have heq : (fun v : ℕ => (1 / 2 : ℝ) ^ v * (r * 3 / (2 : ℝ) ^ v)) =
              fun v : ℕ => (r * 3) * (1 / 4 : ℝ) ^ v := funext fun v => by
            rw [one_div_pow, one_div_pow, show (4 : ℝ) ^ v = (2 : ℝ) ^ v * (2 : ℝ) ^ v by
              rw [← mul_pow]; norm_num]
            field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
          rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have hsplit := sum_range_add_tail_tsum hs_r (k := kL) (by omega)
        have hunion := Icc_union_Ico_eq_Ico hkH_lt (fun v => (1 / 2 : ℝ) ^ v * (r * 3 / (2 : ℝ) ^ v))
        linarith
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hcons, ?_⟩
      · change (A / 3) * (wA + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pA) ≤
          wA * ((2 / 3 : ℝ) * r0) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRA
        rw [mul_add, Finset.mul_sum]
        refine add_le_add (by nlinarith [show 0 ≤ wA by positivity])
          (Finset.sum_le_sum fun v hv => by
            have h := (hih_v v hv).1; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity])
      · change wA * ((2 / 3 : ℝ) * r0) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRA ≤
          (2 * A / 3) * (wA + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pA)
        rw [mul_add, Finset.mul_sum]
        refine add_le_add (by nlinarith [show 0 ≤ wA by positivity])
          (Finset.sum_le_sum fun v hv => by
            have h := (hih_v v hv).2.1; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity])
      · change B * ((∑ v ∈ up, (1 / 2 : ℝ) ^ v) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pB) ≤
          (∑ v ∈ up, (1 / 2 : ℝ) ^ v * (r * 3 / (2 : ℝ) ^ v)) +
          ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRB
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        refine add_le_add (Finset.sum_le_sum fun v hv => by
            nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity, (hup_mem v hv).1])
          (Finset.sum_le_sum fun v hv => by
            have h := (hih_v v hv).2.2.1; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity])
      · change (∑ v ∈ up, (1 / 2 : ℝ) ^ v * (r * 3 / (2 : ℝ) ^ v)) +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRB ≤
          (3 * B / 2) * ((∑ v ∈ up, (1 / 2 : ℝ) ^ v) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pB)
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        refine add_le_add (Finset.sum_le_sum fun v hv => by
            nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity, (hup_mem v hv).2])
          (Finset.sum_le_sum fun v hv => by
            have h := (hih_v v hv).2.2.2.1; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity])
      · change A * (∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q) ≤
          ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRRem
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun v hv => by
          have h := (hih_v v hv).2.2.2.2.1; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity]
      · change ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRRem ≤
          B * (∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun v hv => by
          have h := (hih_v v hv).2.2.2.2.2.1; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity]
      · intro α hα0 hα1
        change ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q ≤ (r / A) ^ α * phiUp 3 α ^ (K + 1)
        have hs_q := summable_up_char_term (p := 3) (by decide) hα0
        calc ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q
            ≤ ∑ v ∈ act, (1 / 2 : ℝ) ^ v * ((r * 3 / (2 : ℝ) ^ v / A) ^ α * phiUp 3 α ^ K) :=
              Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
                ((hih_v v hv).2.2.2.2.2.2.2 α hα0 hα1) (by positivity)
          _ = (r / A) ^ α * phiUp 3 α ^ K *
                ∑ v ∈ act, (1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
              rw [show r * 3 / (2 : ℝ) ^ v / A = (r / A) * (3 / (2 : ℝ) ^ v) by ring,
                Real.mul_rpow (by positivity) (by positivity)]; ring
          _ ≤ (r / A) ^ α * phiUp 3 α ^ K *
                ∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1) * ((3 : ℝ) / (2 : ℝ) ^ (w + 1)) ^ α := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (pow_nonneg (phiUp_three_rhoStar_bounds.1 α hα0 hα1).1.le K))
              have hfin_eq : ∑ v ∈ act, (1 / 2 : ℝ) ^ v * ((3 : ℝ) / (2 : ℝ) ^ v) ^ α =
                  ∑ w ∈ act.image (fun v => v - 1),
                    (1 / 2 : ℝ) ^ (w + 1) * ((3 : ℝ) / (2 : ℝ) ^ (w + 1)) ^ α := by
                rw [Finset.sum_image (fun v1 h1 v2 h2 heq => by
                  have h1' := (Finset.mem_Ico.mp h1).1
                  have h2' := (Finset.mem_Ico.mp h2).1; omega)]
                exact Finset.sum_congr rfl fun v hv => by
                  have hv1 : 1 ≤ v := by have := (Finset.mem_Ico.mp hv).1; omega
                  rw [Nat.sub_add_cancel hv1]
              rw [hfin_eq]; exact hs_q.sum_le_tsum _ fun _ _ => by positivity
          _ = (r / A) ^ α * phiUp 3 α ^ (K + 1) := by
              have h := (geom_half_char_and_mean_tsums (p := 3) (by decide)).2.2.1 α hα0
              norm_num at h; rw [h, pow_succ]; ring

/-- Exact all-odd `p ≥ 5` martingale conservation, overshoot brackets, and geometric `q_K` decay. -/
theorem twoBarrierIter_p_ge5_martingale_and_q {p : ℕ} (hp5 : 5 ≤ p)
    {A B : ℝ} (hA : 0 < A) (_hAB : A < B) :
    let θ := thetaMinusP p
    ∀ (K : ℕ) (r : ℝ), A < r → r < B →
      let st := twoBarrierIter p θ A B K r
      ((p : ℝ) / 2) ^ θ * A ^ (-θ) * st.pA ≤ st.sumMA ∧
      st.sumMA ≤ (p : ℝ) ^ θ * A ^ (-θ) * st.pA ∧
      ((p : ℝ) / 2) ^ (-θ) * B ^ (-θ) * st.pB ≤ st.sumMB ∧
      st.sumMB ≤ B ^ (-θ) * st.pB ∧
      B ^ (-θ) * st.q ≤ st.sumMRem ∧ st.sumMRem ≤ A ^ (-θ) * st.q ∧
      st.sumMA + st.sumMB + st.sumMRem = r ^ (-θ) ∧
      (∀ α : ℝ, 0 < α → α < θ → st.q ≤ (B / r) ^ α * phiDown p α ^ K) := by
  intro θ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have ⟨hθ0, hθ1, _, hphi1, _⟩ := thetaMinusP_char_mono_tendsto_and_duality.1 p hp5
  intro K
  induction K with
  | zero =>
      intro r hAr hrB
      simp only [twoBarrierIter, mul_zero, le_refl, true_and, mul_one, pow_zero]
      refine ⟨Real.rpow_le_rpow_of_nonpos (by linarith) hrB.le (by linarith),
        Real.rpow_le_rpow_of_nonpos hA hAr.le (by linarith), by ring, fun α hα0 _ =>
          Real.one_le_rpow ((one_le_div (by linarith)).mpr hrB.le) hα0.le⟩
  | succ K ih =>
      intro r hAr hrB
      have hr_pos : 0 < r := lt_trans hA hAr
      have hB_pos : 0 < B := lt_trans hr_pos hrB
      set kL := kLo p r A; set kH := kHiNat p r B
      set wA := (1 / 2 : ℝ) ^ (kL - 1); set r0 := r * (p : ℝ) / (2 : ℝ) ^ kL
      set up := Finset.Icc 1 kH; set act := Finset.Ico (kH + 1) kL
      set step := fun v : ℕ => twoBarrierIter p θ A B K (r * (p : ℝ) / (2 : ℝ) ^ v)
      have hkL_spec := kLo_spec (p := p) (by omega) hA hAr
      have hkH_lt : kH < kL := kHiNat_lt_kLo (p := p) (by omega) hA hAr hrB
      have hact_mem : ∀ v ∈ act, A < r * (p : ℝ) / (2 : ℝ) ^ v ∧ r * (p : ℝ) / (2 : ℝ) ^ v < B := fun v hv => by
        obtain ⟨hv1, hv2⟩ := Finset.mem_Ico.mp hv
        refine ⟨hkL_spec.2.2.2.1 v (by omega) hv2, ?_⟩
        by_contra hge; push Not at hge
        have := (kHiNat_spec hr_pos hB_pos (by omega) v (by omega)).mp hge; omega
      have hup_mem : ∀ v ∈ up, B ≤ r * (p : ℝ) / (2 : ℝ) ^ v ∧
          r * (p : ℝ) / (2 : ℝ) ^ v < ((p : ℝ) / 2) * B := fun v hv => by
        obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
        have hbd := upward_overshoot_bounds (p := p) (by omega) hv1 hB_pos hrB
          ((kHiNat_spec hr_pos hB_pos (by omega) v hv1).mpr hv2)
        exact ⟨hbd.1, hbd.2.1⟩
      have hih_v := fun v (hv : v ∈ act) => ih _ (hact_mem v hv).1 (hact_mem v hv).2
      have hlow_bd := (downward_overshoot_brackets hA hAr).2.1 p hp5
      have hlow_eq : r * (p : ℝ) / (2 : ℝ) ^ kL / A * A = r0 := div_mul_cancel₀ _ hA.ne'
      have hlow_lo : ((p : ℝ) / 2) ^ θ * A ^ (-θ) ≤ r0 ^ (-θ) * ((p : ℝ) / 2) ^ θ := by
        have h := hlow_bd.1; rw [show r * (p : ℝ) / (2 : ℝ) ^ kLo p r A / A * A = r0 from hlow_eq] at h
        exact h
      have hlow_hi : r0 ^ (-θ) * ((p : ℝ) / 2) ^ θ ≤ (p : ℝ) ^ θ * A ^ (-θ) := by
        have h := hlow_bd.2; rw [show r * (p : ℝ) / (2 : ℝ) ^ kLo p r A / A * A = r0 from hlow_eq] at h
        exact h.le
      have hcons : (twoBarrierIter p θ A B (K + 1) r).sumMA +
          (twoBarrierIter p θ A B (K + 1) r).sumMB + (twoBarrierIter p θ A B (K + 1) r).sumMRem = r ^ (-θ) := by
        change (wA * (r0 ^ (-θ) * ((p : ℝ) / 2) ^ θ) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMA) +
          ((∑ v ∈ up, (1 / 2 : ℝ) ^ v * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ (-θ)) +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMB) +
          (∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMRem) = r ^ (-θ)
        have hact_eq : ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMA +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMB +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMRem =
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ (-θ) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v hv => by
            have := (hih_v v hv).2.2.2.2.2.2.1
            calc _ = (1 / 2 : ℝ) ^ v * ((step v).sumMA + (step v).sumMB + (step v).sumMRem) := by ring
              _ = _ := by rw [this]
        have htail_m : (∑' w : ℕ, (1 / 2 : ℝ) ^ (kL + w) * (r * (p : ℝ) / (2 : ℝ) ^ (kL + w)) ^ (-θ)) =
            wA * (r0 ^ (-θ) * ((p : ℝ) / 2) ^ θ) := by
          have heq : (fun w : ℕ => (1 / 2 : ℝ) ^ (kL + w) * (r * (p : ℝ) / (2 : ℝ) ^ (kL + w)) ^ (-θ)) =
              fun w : ℕ => wA * r0 ^ (-θ) * (((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (θ * (w : ℝ))) :=
            funext fun w => by
              have hdiv : (r * (p : ℝ) / (2 : ℝ) ^ (kL + w)) ^ (-θ) = r0 ^ (-θ) * (2 : ℝ) ^ (θ * (w : ℝ)) := by
                have hsp : r * (p : ℝ) / (2 : ℝ) ^ (kL + w) = r0 / (2 : ℝ) ^ w := by
                  dsimp [r0]; rw [pow_add, ← div_div]
                rw [hsp, Real.div_rpow (by linarith [hkL_spec.2.2.1]) (by positivity) (-θ),
                  ← Real.rpow_natCast (2 : ℝ) w, ← Real.rpow_mul (by norm_num),
                  div_eq_mul_inv, ← Real.rpow_neg (by norm_num), show -((w : ℝ) * -θ) = θ * (w : ℝ) by ring]
              rw [pow_half_add_split (by omega), hdiv]; ring
          rw [heq, tsum_mul_left, (p_ge5_lundberg_overshoot_exact hp5 0).2.1]; ring
        have hfull_m : (∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1) * (r * (p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ (-θ)) = r ^ (-θ) := by
          have h := (geom_half_char_and_mean_tsums (p := p) (by omega)).2.2.2.1 θ hθ1
          have heq : (fun w : ℕ => (1 / 2 : ℝ) ^ (w + 1) * (r * (p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ (-θ)) =
              fun w : ℕ => r ^ (-θ) * ((1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ (-θ)) :=
            funext fun w => by
              rw [show r * (p : ℝ) / (2 : ℝ) ^ (w + 1) = r * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) by ring,
                Real.mul_rpow hr_pos.le (by positivity)]; ring
          rw [heq, tsum_mul_left, h, hphi1, mul_one]
        have hs_m : Summable (fun v : ℕ => (1 / 2 : ℝ) ^ v * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ (-θ)) := by
          have hs_s := (summable_down_char_term (p := p) (by omega) hθ1).mul_left (r ^ (-θ))
          exact (summable_nat_add_iff 1).mp (hs_s.congr fun w => by
            rw [show r * (p : ℝ) / (2 : ℝ) ^ (w + 1) = r * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) by ring,
              Real.mul_rpow hr_pos.le (by positivity)]; ring)
        have hsplit := sum_range_add_tail_tsum hs_m (k := kL) (by omega)
        have hunion := Icc_union_Ico_eq_Ico hkH_lt
          (fun v => (1 / 2 : ℝ) ^ v * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ (-θ))
        linarith
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hcons, ?_⟩
      · change ((p : ℝ) / 2) ^ θ * A ^ (-θ) * (wA + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pA) ≤
          wA * (r0 ^ (-θ) * ((p : ℝ) / 2) ^ θ) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMA
        rw [mul_add, Finset.mul_sum]
        refine add_le_add (by nlinarith [show 0 ≤ wA by positivity])
          (Finset.sum_le_sum fun v hv => by
            have h := (hih_v v hv).1; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity])
      · change wA * (r0 ^ (-θ) * ((p : ℝ) / 2) ^ θ) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMA ≤
          (p : ℝ) ^ θ * A ^ (-θ) * (wA + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pA)
        rw [mul_add, Finset.mul_sum]
        refine add_le_add (by nlinarith [show 0 ≤ wA by positivity])
          (Finset.sum_le_sum fun v hv => by
            have h := (hih_v v hv).2.1; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity])
      · change ((p : ℝ) / 2) ^ (-θ) * B ^ (-θ) *
            ((∑ v ∈ up, (1 / 2 : ℝ) ^ v) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pB) ≤
          (∑ v ∈ up, (1 / 2 : ℝ) ^ v * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ (-θ)) +
          ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMB
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv => by
            have h := (hih_v v hv).2.2.1; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity])
        have hm := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hB_pos (hup_mem v hv).1)
          (hup_mem v hv).2.le (by linarith : -θ ≤ 0)
        rw [Real.mul_rpow (by positivity) hB_pos.le] at hm
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity]
      · change (∑ v ∈ up, (1 / 2 : ℝ) ^ v * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ (-θ)) +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMB ≤
          B ^ (-θ) * ((∑ v ∈ up, (1 / 2 : ℝ) ^ v) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pB)
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv => by
            have h := (hih_v v hv).2.2.2.1; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity])
        have hm := Real.rpow_le_rpow_of_nonpos hB_pos (hup_mem v hv).1 (by linarith : -θ ≤ 0)
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity]
      · change B ^ (-θ) * (∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q) ≤
          ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMRem
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun v hv => by
          have h := (hih_v v hv).2.2.2.2.1; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity]
      · change ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMRem ≤
          A ^ (-θ) * (∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun v hv => by
          have h := (hih_v v hv).2.2.2.2.2.1; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity]
      · intro α hα0 hαθ
        change ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q ≤ (B / r) ^ α * phiDown p α ^ (K + 1)
        have hα1 : α < 1 := lt_trans hαθ hθ1
        have hs_q := summable_down_char_term (p := p) (by omega) hα1
        calc ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q
            ≤ ∑ v ∈ act, (1 / 2 : ℝ) ^ v * ((B / (r * (p : ℝ) / (2 : ℝ) ^ v)) ^ α * phiDown p α ^ K) :=
              Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
                ((hih_v v hv).2.2.2.2.2.2.2 α hα0 hαθ) (by positivity)
          _ = (B / r) ^ α * phiDown p α ^ K *
                ∑ v ∈ act, (1 / 2 : ℝ) ^ v * ((p : ℝ) / (2 : ℝ) ^ v) ^ (-α) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
              have hdiv_eq : B / (r * (p : ℝ) / (2 : ℝ) ^ v) = (B / r) * ((p : ℝ) / (2 : ℝ) ^ v)⁻¹ := by
                field_simp [hr_pos.ne', hp_pos.ne', (by positivity : (2 : ℝ) ^ v ≠ 0)]
              rw [hdiv_eq, Real.mul_rpow (by positivity) (by positivity),
                Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]; ring
          _ ≤ (B / r) ^ α * phiDown p α ^ K *
                ∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ (-α) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (pow_nonneg ((phiDown_lt_one_and_rhoStar_bounds hp5).1 α hα0 hαθ).1.le K))
              have hfin_eq : ∑ v ∈ act, (1 / 2 : ℝ) ^ v * ((p : ℝ) / (2 : ℝ) ^ v) ^ (-α) =
                  ∑ w ∈ act.image (fun v => v - 1),
                    (1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ (-α) := by
                rw [Finset.sum_image (fun v1 h1 v2 h2 heq => by
                  have h1' := (Finset.mem_Ico.mp h1).1
                  have h2' := (Finset.mem_Ico.mp h2).1; omega)]
                exact Finset.sum_congr rfl fun v hv => by
                  have hv1 : 1 ≤ v := by have := (Finset.mem_Ico.mp hv).1; omega
                  rw [Nat.sub_add_cancel hv1]
              rw [hfin_eq]; exact hs_q.sum_le_tsum _ fun _ _ => by positivity
          _ = (B / r) ^ α * phiDown p α ^ (K + 1) := by
              rw [(geom_half_char_and_mean_tsums (p := p) (by omega)).2.2.2.1 α hα1, pow_succ]; ring

/-! ## 2. Two-Barrier Exit-Probability Brackets & Wald Expected Exit-Time Bounds -/

/-- Exact `p = 3` two-barrier exit-probability brackets, finite-horizon remainder `q_K`,
and two-sided Wald expected exit-time bounds (starting at `r = 1`, `0 < A < 1 < B`). -/
theorem two_barrier_p3_exit_and_wald {A B : ℝ} (hA : 0 < A) (hA1 : A < 1) (h1B : 1 < B) (K : ℕ) :
    let st := twoBarrierIter 3 1 A B K 1
    let a := -Real.logb 2 A
    let b := Real.logb 2 B
    (6 - 4 * A - (6 * B - 4 * A) * st.q) / (9 * B - 4 * A) ≤ st.pB ∧
    st.pB ≤ (3 - A) / (3 * B - A) ∧
    (∀ α : ℝ, 0 < α → α < 1 → st.q ≤ A ^ (-α) * phiUp 3 α ^ K) ∧
    (st.pA * (a + 1) - st.pB * (b + Real.logb 2 (3 / 2)) - b * st.q) / negMu3 ≤ st.eTau ∧
    st.eTau ≤ (st.pA * (a + 2) - st.pB * b + a * st.q) / negMu3 ∧
    st.eTau ≤ (a + 2) / negMu3 := by
  intro st a b
  have hp_inv := twoBarrierIter_prob_and_wald_invariants (p := 3) (by decide) 1 hA (lt_trans hA1 h1B) K 1 hA1 h1B
  have hm_inv := twoBarrierIter_p3_martingale_and_q hA (lt_trans hA1 h1B) K 1 hA1 h1B
  have hprob : st.pA + st.pB + st.q = 1 := hp_inv.2.2.2.2.1
  have hq_nn : 0 ≤ st.q := hp_inv.2.2.1
  have hpB_nn : 0 ≤ st.pB := hp_inv.2.1
  have hlogA_eq : -Real.logb 2 (1 / A) = -a := by dsimp [a]; rw [one_div, Real.logb_inv]
  have ha_pos : 0 < a := by
    dsimp [a]; linarith [Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hA hA1, Real.logb_one (b := (2 : ℝ))]
  have hb_pos : 0 < b := by
    dsimp [b]; linarith [Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) one_pos h1B, Real.logb_one (b := (2 : ℝ))]
  have hpb_lo : (6 - 4 * A - (6 * B - 4 * A) * st.q) / (9 * B - 4 * A) ≤ st.pB := by
    rw [div_le_iff₀ (by linarith : 0 < 9 * B - 4 * A)]
    nlinarith [hm_inv.2.1, hm_inv.2.2.2.1, hm_inv.2.2.2.2.2.1, hm_inv.2.2.2.2.2.2.1]
  have hpb_hi : st.pB ≤ (3 - A) / (3 * B - A) := by
    rw [le_div_iff₀ (by linarith : 0 < 3 * B - A)]
    nlinarith [hm_inv.1, hm_inv.2.2.1, hm_inv.2.2.2.2.1, hm_inv.2.2.2.2.2.2.1]
  have hq_bd : ∀ α : ℝ, 0 < α → α < 1 → st.q ≤ A ^ (-α) * phiUp 3 α ^ K := fun α h0 h1 => by
    have h := hm_inv.2.2.2.2.2.2.2 α h0 h1
    rwa [one_div, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le] at h
  have hwald_eq : st.sumLogA + st.sumLogB + st.sumLogRem = -negMu3 * st.eTau := by
    have h := hp_inv.2.2.2.2.2.2.2.2.2.2.2
    rw [Real.logb_one, zero_add, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num] at h
    unfold negMu3; linarith
  have hloA := hp_inv.2.2.2.2.2.1; rw [hlogA_eq] at hloA
  have hhiA := hp_inv.2.2.2.2.2.2.1; rw [hlogA_eq] at hhiA
  have hloB := hp_inv.2.2.2.2.2.2.2.1
  have hhiB := hp_inv.2.2.2.2.2.2.2.2.1
  have hloR := hp_inv.2.2.2.2.2.2.2.2.2.1
  have hhiR := hp_inv.2.2.2.2.2.2.2.2.2.2.1
  have hneg_mu := negMu3_pos
  have hetau_lo : (st.pA * (a + 1) - st.pB * (b + Real.logb 2 (3 / 2)) - b * st.q) / negMu3 ≤ st.eTau := by
    rw [div_le_iff₀ hneg_mu]; dsimp [a, b] at *; linarith
  have hetau_hi : st.eTau ≤ (st.pA * (a + 2) - st.pB * b + a * st.q) / negMu3 := by
    rw [le_div_iff₀ hneg_mu]; dsimp [a, b] at *; linarith
  have hetau_univ : st.eTau ≤ (a + 2) / negMu3 :=
    le_trans hetau_hi (div_le_div_of_nonneg_right (by nlinarith) hneg_mu.le)
  exact ⟨hpb_lo, hpb_hi, hq_bd, hetau_lo, hetau_hi, hetau_univ⟩

/-- Exact all-odd `p ≥ 5` two-barrier exit-probability brackets (strictly sharpening `PT #317`
by `(p / 2)^(-θ_-(p))` as `B → ∞`), finite-horizon `q_K`, and Wald exit-time bounds. -/
theorem two_barrier_p_ge5_exit_and_wald {p : ℕ} (hp5 : 5 ≤ p)
    {A B : ℝ} (hA : 0 < A) (hA1 : A < 1) (h1B : 1 < B) (K : ℕ) :
    let θ := thetaMinusP p
    let st := twoBarrierIter p θ A B K 1
    let a := -Real.logb 2 A
    let b := Real.logb 2 B
    (A ^ θ * (B ^ θ - 1) - (B ^ θ - A ^ θ) * st.q) / ((p : ℝ) ^ θ * B ^ θ - A ^ θ) ≤ st.pA ∧
    st.pA ≤ (A ^ θ * (B ^ θ - ((p : ℝ) / 2) ^ (-θ))) /
      (((p : ℝ) / 2) ^ θ * B ^ θ - ((p : ℝ) / 2) ^ (-θ) * A ^ θ) ∧
    (A ^ θ * (B ^ θ - ((p : ℝ) / 2) ^ (-θ))) /
      (((p : ℝ) / 2) ^ θ * B ^ θ - ((p : ℝ) / 2) ^ (-θ) * A ^ θ) <
      ((p : ℝ) / 2) ^ (-θ) * A ^ θ ∧
    ((p : ℝ) / 2) ^ (-θ) * A ^ θ < A ^ θ ∧
    (∀ α : ℝ, 0 < α → α < θ → st.q ≤ B ^ α * phiDown p α ^ K) ∧
    (st.pB * b - st.pA * (a + 2) - a * st.q) / muP p ≤ st.eTau ∧
    st.eTau ≤ (st.pB * (b + Real.logb 2 ((p : ℝ) / 2)) - st.pA * (a + 1) + b * st.q) / muP p ∧
    st.eTau ≤ (b + Real.logb 2 ((p : ℝ) / 2)) / muP p := by
  intro θ st a b
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hθ0 : 0 < θ := (qDown_sign_of_root hp5).1
  have hB_pos : 0 < B := lt_trans one_pos h1B
  have hAB : A < B := lt_trans hA1 h1B
  have hp_inv := twoBarrierIter_prob_and_wald_invariants (p := p) (by omega) θ hA hAB K 1 hA1 h1B
  have hm_inv := twoBarrierIter_p_ge5_martingale_and_q hp5 hA hAB K 1 hA1 h1B
  have hprob : st.pA + st.pB + st.q = 1 := hp_inv.2.2.2.2.1
  have hq_nn : 0 ≤ st.q := hp_inv.2.2.1
  have hpA_nn : 0 ≤ st.pA := hp_inv.1
  have hAθ_pos : 0 < A ^ θ := Real.rpow_pos_of_pos hA θ
  have hBθ_pos : 0 < B ^ θ := Real.rpow_pos_of_pos hB_pos θ
  have hhp_gt1 : 1 < (p : ℝ) / 2 := by
    have h5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    linarith
  have hhpθ_gt1 : 1 < ((p : ℝ) / 2) ^ θ := by
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hhp_gt1 hθ0
  have hhpθ_pos : 0 < ((p : ℝ) / 2) ^ θ := by linarith
  have hpθ_gt1 : 1 < (p : ℝ) ^ θ := by
    have h1p : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt h1p hθ0
  have hAθ_lt1 : A ^ θ < 1 := by
    simpa [Real.one_rpow] using Real.rpow_lt_rpow hA.le hA1 hθ0
  have hBθ_gt1 : 1 < B ^ θ := by
    simpa [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one h1B hθ0
  have hAA : A ^ θ * A ^ (-θ) = 1 := by rw [← Real.rpow_add hA, add_neg_cancel, Real.rpow_zero]
  have hBB : B ^ θ * B ^ (-θ) = 1 := by rw [← Real.rpow_add hB_pos, add_neg_cancel, Real.rpow_zero]
  have hpa_lo : (A ^ θ * (B ^ θ - 1) - (B ^ θ - A ^ θ) * st.q) /
      ((p : ℝ) ^ θ * B ^ θ - A ^ θ) ≤ st.pA := by
    rw [div_le_iff₀ (by nlinarith : 0 < (p : ℝ) ^ θ * B ^ θ - A ^ θ)]
    have hbase : (1 : ℝ) ≤ (p : ℝ) ^ θ * A ^ (-θ) * st.pA +
        B ^ (-θ) * (1 - st.pA - st.q) + A ^ (-θ) * st.q := by
      have h4 := hm_inv.2.2.2.2.2.2.1; rw [Real.one_rpow] at h4
      have hpb_eq : st.pB = 1 - st.pA - st.q := by linarith
      have hm1 := hm_inv.2.1; have hm2 := hm_inv.2.2.2.1; have hm3 := hm_inv.2.2.2.2.2.1
      change st.sumMA ≤ _ at hm1; change st.sumMB ≤ _ at hm2; change st.sumMRem ≤ _ at hm3
      change st.sumMA + st.sumMB + st.sumMRem = 1 at h4
      rw [hpb_eq] at hm2; linarith
    have hmul := mul_le_mul_of_nonneg_left hbase (mul_pos hAθ_pos hBθ_pos).le
    have e1 : A ^ θ * B ^ θ * ((p : ℝ) ^ θ * A ^ (-θ) * st.pA) =
        (A ^ θ * A ^ (-θ)) * ((p : ℝ) ^ θ * B ^ θ * st.pA) := by ring
    have e2 : A ^ θ * B ^ θ * (B ^ (-θ) * (1 - st.pA - st.q)) =
        (B ^ θ * B ^ (-θ)) * (A ^ θ * (1 - st.pA - st.q)) := by ring
    have e3 : A ^ θ * B ^ θ * (A ^ (-θ) * st.q) =
        (A ^ θ * A ^ (-θ)) * (B ^ θ * st.q) := by ring
    rw [mul_add, mul_add, e1, e2, e3, hAA, hBB] at hmul; linarith
  have hinv_lt1 : ((p : ℝ) / 2) ^ (-θ) < 1 := by
    rw [Real.rpow_neg (by positivity)]; exact (inv_lt_one₀ hhpθ_pos).mpr hhpθ_gt1
  have hpa_hi : st.pA ≤ (A ^ θ * (B ^ θ - ((p : ℝ) / 2) ^ (-θ))) /
      (((p : ℝ) / 2) ^ θ * B ^ θ - ((p : ℝ) / 2) ^ (-θ) * A ^ θ) := by
    rw [le_div_iff₀ (by nlinarith : 0 < ((p : ℝ) / 2) ^ θ * B ^ θ - ((p : ℝ) / 2) ^ (-θ) * A ^ θ)]
    have hq_drop : ((p : ℝ) / 2) ^ (-θ) * B ^ (-θ) * st.q ≤ B ^ (-θ) * st.q := by
      have h1 : ((p : ℝ) / 2) ^ (-θ) * B ^ (-θ) ≤ B ^ (-θ) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hinv_lt1.le (Real.rpow_pos_of_pos hB_pos (-θ)).le
      exact mul_le_mul_of_nonneg_right h1 hq_nn
    have hineq : ((p : ℝ) / 2) ^ θ * A ^ (-θ) * st.pA +
        ((p : ℝ) / 2) ^ (-θ) * B ^ (-θ) * (1 - st.pA) ≤ 1 := by
      have h4 := hm_inv.2.2.2.2.2.2.1; rw [Real.one_rpow] at h4
      have hpb_eq : st.pB = 1 - st.pA - st.q := by linarith
      have hm1 := hm_inv.1; have hm2 := hm_inv.2.2.1; have hm3 := hm_inv.2.2.2.2.1
      change _ ≤ st.sumMA at hm1; change _ ≤ st.sumMB at hm2; change _ ≤ st.sumMRem at hm3
      change st.sumMA + st.sumMB + st.sumMRem = 1 at h4
      rw [hpb_eq] at hm2; linarith
    have hmul := mul_le_mul_of_nonneg_left hineq (mul_pos hAθ_pos hBθ_pos).le
    have e1 : A ^ θ * B ^ θ * (((p : ℝ) / 2) ^ θ * A ^ (-θ) * st.pA) =
        (A ^ θ * A ^ (-θ)) * (((p : ℝ) / 2) ^ θ * B ^ θ * st.pA) := by ring
    have e2 : A ^ θ * B ^ θ * (((p : ℝ) / 2) ^ (-θ) * B ^ (-θ) * (1 - st.pA)) =
        (B ^ θ * B ^ (-θ)) * (((p : ℝ) / 2) ^ (-θ) * A ^ θ * (1 - st.pA)) := by ring
    rw [mul_add, e1, e2, hAA, hBB] at hmul; linarith
  have hsharp : (A ^ θ * (B ^ θ - ((p : ℝ) / 2) ^ (-θ))) /
      (((p : ℝ) / 2) ^ θ * B ^ θ - ((p : ℝ) / 2) ^ (-θ) * A ^ θ) <
      ((p : ℝ) / 2) ^ (-θ) * A ^ θ := by
    have hinv_pos : 0 < ((p : ℝ) / 2) ^ (-θ) := Real.rpow_pos_of_pos (by positivity) (-θ)
    have hpp : ((p : ℝ) / 2) ^ (-θ) * ((p : ℝ) / 2) ^ θ = 1 := by
      rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    rw [div_lt_iff₀ (by nlinarith : 0 < ((p : ℝ) / 2) ^ θ * B ^ θ - ((p : ℝ) / 2) ^ (-θ) * A ^ θ)]
    have hrhs : ((p : ℝ) / 2) ^ (-θ) * A ^ θ *
        (((p : ℝ) / 2) ^ θ * B ^ θ - ((p : ℝ) / 2) ^ (-θ) * A ^ θ) =
        A ^ θ * B ^ θ - (((p : ℝ) / 2) ^ (-θ)) ^ 2 * A ^ θ * A ^ θ := by
      calc _ = (((p : ℝ) / 2) ^ (-θ) * ((p : ℝ) / 2) ^ θ) * (A ^ θ * B ^ θ) -
              (((p : ℝ) / 2) ^ (-θ)) ^ 2 * A ^ θ * A ^ θ := by ring
        _ = _ := by rw [hpp, one_mul]
    rw [hrhs]
    nlinarith [mul_pos hAθ_pos hinv_pos, mul_lt_mul_of_pos_left hAθ_lt1 hinv_pos]
  have hstrict_pt317 : ((p : ℝ) / 2) ^ (-θ) * A ^ θ < A ^ θ := by nlinarith
  have hq_bd : ∀ α : ℝ, 0 < α → α < θ → st.q ≤ B ^ α * phiDown p α ^ K := fun α h0 hlt => by
    simpa [div_one] using hm_inv.2.2.2.2.2.2.2 α h0 hlt
  have hwald_eq : st.sumLogA + st.sumLogB + st.sumLogRem = muP p * st.eTau := by
    have h := hp_inv.2.2.2.2.2.2.2.2.2.2.2
    rw [Real.logb_one, zero_add] at h; unfold muP; linarith
  have hlogA_eq : -Real.logb 2 (1 / A) = -a := by dsimp [a]; rw [one_div, Real.logb_inv]
  have hloA := hp_inv.2.2.2.2.2.1; rw [hlogA_eq] at hloA
  have hhiA := hp_inv.2.2.2.2.2.2.1; rw [hlogA_eq] at hhiA
  have hloB := hp_inv.2.2.2.2.2.2.2.1
  have hhiB := hp_inv.2.2.2.2.2.2.2.2.1
  have hloR := hp_inv.2.2.2.2.2.2.2.2.2.1
  have hhiR := hp_inv.2.2.2.2.2.2.2.2.2.2.1
  have hmu := muP_pos hp5
  have ha_pos : 0 < a := by
    dsimp [a]; linarith [Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hA hA1, Real.logb_one (b := (2 : ℝ))]
  have hb_pos : 0 < b := by
    dsimp [b]; linarith [Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) one_pos h1B, Real.logb_one (b := (2 : ℝ))]
  have hlogp2_pos : 0 < Real.logb 2 ((p : ℝ) / 2) := Real.logb_pos (by norm_num) hhp_gt1
  have hetau_lo : (st.pB * b - st.pA * (a + 2) - a * st.q) / muP p ≤ st.eTau := by
    rw [div_le_iff₀ hmu]; dsimp [a, b] at *; linarith
  have hetau_hi : st.eTau ≤ (st.pB * (b + Real.logb 2 ((p : ℝ) / 2)) - st.pA * (a + 1) + b * st.q) / muP p := by
    rw [le_div_iff₀ hmu]; dsimp [a, b] at *; linarith
  have hetau_univ : st.eTau ≤ (b + Real.logb 2 ((p : ℝ) / 2)) / muP p :=
    le_trans hetau_hi (div_le_div_of_nonneg_right (by nlinarith) hmu.le)
  exact ⟨hpa_lo, hpa_hi, hsharp, hstrict_pt317, hq_bd, hetau_lo, hetau_hi, hetau_univ⟩

/-! ## 3. Exact Actual-Orbit Carry Transfers on `dyadicOddShell M` -/

/-- Zero-carry-loss downward transfer on `dyadicOddShell M` for all odd `p ≥ 3` and odd `c ≥ 1`:
`T_{p,c}^t(x) ≤ A * x` implies `p^t / 2^{S_t(x)} ≤ A`. -/
theorem oddShell_downward_carry_transfer {p c M t x : ℕ} {A : ℝ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx : x ∈ dyadicOddShell M)
    (hdown : ((syrOddStepP p c)^[t] x : ℝ) ≤ A * (x : ℝ)) :
    (p : ℝ) ^ t / (2 : ℝ) ^ syrValSumP p c x t ≤ A := by
  have hmem := Finset.mem_filter.mp hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) (Finset.mem_Ico.mp hmem.1).1
  have haff : (2 : ℝ) ^ syrValSumP p c x t * ((syrOddStepP p c)^[t] x : ℝ) =
      (p : ℝ) ^ t * (x : ℝ) + (syrTupleCP p c x t : ℝ) := by
    exact_mod_cast syr_affine_identity_general_p p c t x hp hc hmem.2
  rw [div_le_iff₀ (by positivity)]
  have h1 : (p : ℝ) ^ t * (x : ℝ) ≤ A * (2 : ℝ) ^ syrValSumP p c x t * (x : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hdown (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ syrValSumP p c x t)
    nlinarith [Nat.cast_nonneg (α := ℝ) (syrTupleCP p c x t)]
  exact le_of_mul_le_mul_right h1 hx_pos

/-- Factor-`2` upward carry transfer on `dyadicOddShell M` for `p = 3` and odd `c ≥ 1`:
for `M ≥ max 13 (2 * Nat.log 2 c + 6)` and `t ≤ M / 2 + 1`, `2 * B * x ≤ T_{3,c}^t(x)`
implies `B ≤ 3^t / 2^{S_t(x)}`. -/
theorem oddShell_p3_upward_carry_transfer {c M t x : ℕ} {B : ℝ}
    (hc : c % 2 = 1) (hM : max 13 (2 * Nat.log 2 c + 6) ≤ M) (ht : t ≤ M / 2 + 1)
    (hx : x ∈ dyadicOddShell M) (hB : 1 ≤ B)
    (hup : 2 * B * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) :
    B ≤ (3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t := by
  have hmem := Finset.mem_filter.mp hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) (Finset.mem_Ico.mp hmem.1).1
  have haff : (2 : ℝ) ^ syrValSumP 3 c x t * ((syrOddStepP 3 c)^[t] x : ℝ) =
      (3 : ℝ) ^ t * (x : ℝ) + (syrTupleCP 3 c x t : ℝ) := by
    exact_mod_cast syr_affine_identity_general_p 3 c t x (by decide) hc hmem.2
  have hcarry := p3_carry_le_x_on_shell hc hM ht hx
  have hEq : ((syrOddStepP 3 c)^[t] x : ℝ) =
      (x : ℝ) * ((3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t) +
      (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t := by
    field_simp [(by positivity : (2 : ℝ) ^ syrValSumP 3 c x t ≠ 0)]; linarith
  nlinarith

end PostTaoBridge.OddCTwoBarrierRuinAndWald

/- APAF Bioinformatics | OddCTwoBarrierRuinAndWald.lean | Approved | 2026-12-28 -/
