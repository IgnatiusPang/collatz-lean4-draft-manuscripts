/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import PostTaoBridge.OddCWienerHopfSpitzerBase

/-!
# Super-Unit Bounds, All-Order Moment Hierarchy, Wald Brackets, & Carry Transfer (`PT #320`)

Builds on `OddCWienerHopfSpitzerBase`:

1. **Finite-shell stopping time & super-unit GF bounds (`s ∈ [1, sStarP p]`)**:
   - `p3_finite_shell_superunit_gf_bound`: `shellTauGF 3 c K M s ≤ log 2 / log (3 / 2)`;
   - `p_ge5_finite_shell_superunit_gf_and_defective_survival`: `shellTauGF < 1` and
     `1 - uDownP p ≤ shellSurvProb p c K M`.
2. **Pure-ratio exponential survival tail** `cylSurvProb_p3_le_rho_pow`:
   `P(τ_- > t) ≤ r^(thetaStarP 3) * (rhoStarP 3)^t < (18 / 19)^t` for `r = 1`.
3. **All-order moment hierarchy** `p3_all_order_stopping_time_moment_hierarchy`:
   `shellTauMoment 3 c K M k ≤ k! / (1 - 18 / 19)^k` for all `k ≥ 1` (`≤ 19, 703, 41154` at `k = 1, 2, 3`).
4. Shared helpers `sum_choose_mul_pow_le` and `pow_succ_sub_le_fact_choose` reused downstream.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfSpitzerMoments

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfCramerSharpening
open PostTaoBridge.OddCWienerHopfDownwardSharpening
open PostTaoBridge.OddCWienerHopfSpitzerBase

/-! ## 1. Finite-Shell Stopping Time & Super-Unit GF Bounds (`s ∈ [1, sStarP p]`) -/

/-- Exact first downward-crossing time `τ_- ∈ {1, ..., K}` at or below `1` from ratio `r`
(`0` indicates survival `τ_- > K`; `≤ 1` and `< 1` coincide on `r = 1` by `odd_pow_ne_two_pow`). -/
noncomputable def firstDownStep (p c x : ℕ) (r : ℝ) : ℕ → ℕ
  | 0 => 0
  | K + 1 =>
      let v := padicValNat 2 (p * x + c)
      let r' := r * (p : ℝ) / (2 : ℝ) ^ v
      if r' ≤ 1 then 1
      else
        let nxt := firstDownStep p c (syrOddStepP p c x) r' K
        if nxt = 0 then 0 else nxt + 1

/-- Finite-shell generating function `E_shell[s^(τ_-) 1_{τ_- ≤ K}]` on `Finset.range (2^R)`. -/
noncomputable def cylTauGF (p c K R x0 a : ℕ) (r s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (2 ^ R),
    let τ := firstDownStep p c (x0 + 2 * a * j) r K
    if 1 ≤ τ then s ^ τ else 0) / (2 : ℝ) ^ R

/-- Dyadic odd shell generating function `E_shell[s^(τ_-) 1_{τ_- ≤ K}]` (`R = M - 1`). -/
noncomputable def shellTauGF (p c K M : ℕ) (s : ℝ) : ℝ :=
  cylTauGF p c K (M - 1) (2 ^ M + 1) 1 1 s

/-- Finite-shell survival probability `P_shell(τ_- > K)` on `Finset.range (2^R)`. -/
noncomputable def cylSurvProb (p c K R x0 a : ℕ) (r : ℝ) : ℝ :=
  (((Finset.range (2 ^ R)).filter
    (fun j => firstDownStep p c (x0 + 2 * a * j) r K = 0)).card : ℝ) / (2 : ℝ) ^ R

/-- Dyadic odd shell survival probability `P_shell(τ_- > K)` (`R = M - 1`). -/
noncomputable def shellSurvProb (p c K M : ℕ) : ℝ :=
  cylSurvProb p c K (M - 1) (2 ^ M + 1) 1 1

lemma firstDownStep_eq_zero_iff {p c : ℕ} (hp : 1 ≤ p) :
    ∀ (K x : ℕ) (r : ℝ),
      firstDownStep p c x r K = 0 ↔
        ∀ t : ℕ, 1 ≤ t → t ≤ K → (2 : ℝ) ^ syrValSumP p c x t < r * (p : ℝ) ^ t
  | 0, _, _ => by simp only [firstDownStep, true_iff]; intro t ht1 ht0; omega
  | K + 1, x, r => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      simp only [firstDownStep]
      set v := padicValNat 2 (p * x + c)
      set r' := r * (p : ℝ) / (2 : ℝ) ^ v
      by_cases hle : r' ≤ 1
      · simp only [hle, ↓reduceIte, one_ne_zero, false_iff, not_forall, not_lt]
        exact ⟨1, by decide, by omega, by
          simp only [syrValSumP, add_zero]
          simpa using (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)).mp hle⟩
      · have hgt : 1 < r' := not_le.mp hle
        simp only [hle, ↓reduceIte, ite_eq_left_iff, Nat.succ_ne_zero, imp_false, not_not]
        rw [firstDownStep_eq_zero_iff hp K (syrOddStepP p c x) r']
        constructor
        · intro hall t ht1 htK
          cases t with
          | zero => omega
          | succ t' =>
              cases t' with
              | zero =>
                  simp only [syrValSumP, add_zero]
                  simpa using (one_lt_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)).mp hgt
              | succ t'' =>
                  have h1 := hall (t'' + 1) (by omega) (by omega)
                  have hv_eq : syrValSumP p c x (t'' + 2) =
                      v + syrValSumP p c (syrOddStepP p c x) (t'' + 1) := by
                    simp [syrValSumP, v]
                  rw [hv_eq, pow_add, show r * (p : ℝ) ^ (t'' + 2) =
                    (r * (p : ℝ)) * (p : ℝ) ^ (t'' + 1) by rw [pow_succ']; ring]
                  dsimp [r'] at h1; rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h1
                  linarith
        · intro hall t' ht1 htK
          have h1 := hall (t' + 1) (by omega) (by omega)
          have hv_eq : syrValSumP p c x (t' + 1) =
              v + syrValSumP p c (syrOddStepP p c x) t' := by simp [syrValSumP, v]
          rw [hv_eq, pow_add, show r * (p : ℝ) ^ (t' + 1) =
            (r * (p : ℝ)) * (p : ℝ) ^ t' by rw [pow_succ']; ring] at h1
          dsimp [r']; rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; linarith

lemma firstDownStep_one_eq_zero_iff_le {p c K x : ℕ} (hp : p % 2 = 1) (hp3 : 3 ≤ p) :
    firstDownStep p c x 1 K = 0 ↔
      ∀ t : ℕ, 1 ≤ t → t ≤ K → (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t := by
  rw [firstDownStep_eq_zero_iff (by omega)]
  refine ⟨fun h t ht1 htK => by simpa using (h t ht1 htK).le, fun h t ht1 htK => ?_⟩
  have hne : (2 : ℝ) ^ syrValSumP p c x t ≠ (p : ℝ) ^ t := fun heq =>
    (odd_pow_ne_two_pow hp hp3 ht1).1 (by exact_mod_cast heq.symm)
  simpa using lt_of_le_of_ne (h t ht1 htK) hne

/-- Shared helper for exact `2`-adic valuation cylinder sum splitting on `Finset.range (2^R)`. -/
private lemma fiber_card_real {p c R x0 a v : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1)
    (hv1 : 1 ≤ v) (hvR : v ≤ R) :
    (((Finset.range (2 ^ R)).filter
      (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) =
      (2 : ℝ) ^ R / (2 : ℝ) ^ v := by
  have hc_eq : ((Finset.range (2 ^ R)).filter
      (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card = 2 ^ (R - v) := by
    simpa [matchesValWord] using cylinder_word_card (p := p) (c := c) hp hc [v] R x0 a
      (by simp [hv1]) (by simp [hvR]) hx0 ha
  rw [hc_eq, eq_div_iff (by positivity)]
  exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel hvR] : 2 ^ (R - v) * 2 ^ v = 2 ^ R)

/-- Universal zero-overflow-loss finite-shell supermartingale bound for `s ∈ [1, sStarP p]`. -/
lemma cylTauGF_superunit_le {p c : ℕ} (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hc : c % 2 = 1)
    {s C : ℝ} (hs1 : 1 ≤ s) (hs : s ≤ sStarP p) (hC_pos : 0 < C)
    (hC_step : ∀ r0 : ℝ, 1 / 2 < r0 → r0 ≤ 1 → s ≤ C * (2 * r0 / (p : ℝ)) ^ (theta1P p s)) :
    ∀ (K R x0 a : ℕ) (r : ℝ),
      x0 % 2 = 1 → a % 2 = 1 → 1 ≤ r → r * (p : ℝ) ^ K < (2 : ℝ) ^ (R + 1) →
      cylTauGF p c K R x0 a r s ≤ C * r ^ (theta1P p s) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hθ := theta1P_spec hp3 (by linarith) hs
  have hs_phi : s * phiUp p (theta1P p s) = 1 := by
    linarith [(wiener_hopf_symbol_factorisation_id hp3 hθ.1).2.2.mpr hθ.2.2.1]
  intro K; induction K with
  | zero =>
      intro R _ _ r _ _ hr _; unfold cylTauGF
      simp only [firstDownStep, show ¬(1 ≤ 0) by decide, ↓reduceIte, Finset.sum_const_zero, zero_div]
      positivity
  | succ K ih =>
      intro R x0 a r hx0 ha hr hcond
      set θ := theta1P p s; set ks := kLo p r 1
      have hk := kLo_one_spec hp3 hr
      have hks_le : ks ≤ R + 1 := by
        by_contra hgt; push Not at hgt
        have h1 := (one_lt_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R + 1))).mp
          (hk.2.2.2 (R + 1) (by omega) (by omega))
        have h2 : r * (p : ℝ) ≤ r * (p : ℝ) ^ (K + 1) := by
          have hp_le : (p : ℝ) ≤ (p : ℝ) ^ (K + 1) := by
            simpa only [pow_one] using pow_le_pow_right₀
              (by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ p)
              (Nat.succ_le_succ (Nat.zero_le K))
          exact mul_le_mul_of_nonneg_left hp_le (by linarith)
        linarith
      obtain ⟨hfib, hov_le⟩ := two_adic_step_partition (p := p) (c := c) (x0 := x0) (a := a)
        (R := R) hp hc hx0 ha
      let f : ℕ → ℝ := fun j =>
        let τ := firstDownStep p c (x0 + 2 * a * j) r (K + 1)
        if 1 ≤ τ then s ^ τ else 0
      have hsplit : ∑ j ∈ Finset.range (2 ^ R), f j =
          (∑ v ∈ Finset.Icc 1 (ks - 1), ∑ j ∈ (Finset.range (2 ^ R)).filter
            (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v), f j) +
          (∑ v ∈ Finset.Icc ks R, ∑ j ∈ (Finset.range (2 ^ R)).filter
            (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v), f j) +
          ∑ j ∈ (Finset.range (2 ^ R)).filter
            (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)), f j := by
        rw [← Finset.sum_biUnion (fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)),
          ← Finset.sum_biUnion (fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)),
          ← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => by
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc] at h1 h2
            obtain ⟨_, _, _, e1⟩ := h1; obtain ⟨_, _, _, e2⟩ := h2; omega),
          ← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => by
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc] at h1 h2
            rcases h1 with ⟨_, _, _, e1⟩ | ⟨_, _, _, e1⟩ <;> omega)]
        congr 1; ext j; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun hj => ?_, by rintro ((⟨_, _, hj, _⟩ | ⟨_, _, hj, _⟩) | ⟨hj, _⟩) <;> exact hj⟩
        have hv1 := (syrOddStepP_spec hp hc (show (x0 + 2 * a * j) % 2 = 1 by
          rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0])).1
        by_cases h1 : padicValNat 2 (p * (x0 + 2 * a * j) + c) < ks
        · exact Or.inl (Or.inl ⟨_, ⟨hv1, by omega⟩, hj, rfl⟩)
        · by_cases h2 : padicValNat 2 (p * (x0 + 2 * a * j) + c) ≤ R
          · exact Or.inl (Or.inr ⟨_, ⟨by omega, h2⟩, hj, rfl⟩)
          · exact Or.inr ⟨hj, by omega⟩
      have halive_bd : ∀ v ∈ Finset.Icc 1 (ks - 1),
          ∑ j ∈ (Finset.range (2 ^ R)).filter
            (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v), f j ≤
            (2 : ℝ) ^ R * ((s / (2 : ℝ) ^ v) * (C * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ θ)) := fun v hv => by
        obtain ⟨hv1, hvm⟩ := Finset.mem_Icc.mp hv; have hvR : v ≤ R := by omega
        obtain ⟨yv, hyv_odd, g, hg_map, hg_surj⟩ := hfib v (Finset.mem_Icc.mpr ⟨hv1, hvR⟩)
        set r' : ℝ := r * (p : ℝ) / (2 : ℝ) ^ v
        have hr'_gt : 1 < r' := hk.2.2.2 v hv1 (by omega)
        have hcond' : r' * (p : ℝ) ^ K < (2 : ℝ) ^ ((R - v) + 1) := by
          have h2R : (2 : ℝ) ^ v * (2 : ℝ) ^ ((R - v) + 1) = (2 : ℝ) ^ (R + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [show r' * (p : ℝ) ^ K = r * (p : ℝ) ^ (K + 1) / (2 : ℝ) ^ v by
            dsimp [r']; rw [pow_succ']; ring, div_lt_iff₀ (by positivity)]; linarith
        have hsub : (Finset.range (2 ^ R)).filter
            (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v) =
            (Finset.range (2 ^ (R - v))).image g := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          exact ⟨fun ⟨hj, hvj⟩ => let ⟨q, hq, hgq⟩ := hg_surj j hj hvj; ⟨q, hq, hgq⟩,
            by rintro ⟨q, hq, rfl⟩; exact ⟨(hg_map q hq).1, (hg_map q hq).2.1⟩⟩
        have hinj : Set.InjOn g (Finset.range (2 ^ (R - v)) : Set ℕ) :=
          Finset.injOn_of_card_image_eq (by
            rw [← hsub, show ((Finset.range (2 ^ R)).filter
              (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card = 2 ^ (R - v) by
                simpa [matchesValWord] using cylinder_word_card (p := p) (c := c) hp hc [v] R x0 a
                  (by simp [hv1]) (by simp [hvR]) hx0 ha]; simp)
        rw [hsub, Finset.sum_image hinj]
        have hval : ∀ q ∈ Finset.range (2 ^ (R - v)),
            f (g q) = s * (let τ := firstDownStep p c (yv + 2 * (p * a) * q) r' K
              if 1 ≤ τ then s ^ τ else 0) := fun q hq => by
          have hm := hg_map q (Finset.mem_range.mp hq)
          have hnot : ¬ r * (p : ℝ) / (2 : ℝ) ^ v ≤ 1 := not_le.mpr hr'_gt
          dsimp [f]; simp only [firstDownStep, hm.2.1, hm.2.2, hnot, ↓reduceIte]
          cases firstDownStep p c (yv + 2 * (p * a) * q) r' K <;> simp [pow_succ']
        rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
        have hsum_bd := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
          (ih (R - v) yv (p * a) r' hyv_odd (by rw [Nat.mul_mod, hp, ha]) hr'_gt.le hcond')
        have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) := by
          rw [← pow_add, Nat.add_sub_of_le hvR]
        calc s * ∑ q ∈ Finset.range (2 ^ (R - v)), _
            ≤ s * (C * r' ^ θ * (2 : ℝ) ^ (R - v)) := mul_le_mul_of_nonneg_left hsum_bd (by linarith)
          _ = (2 : ℝ) ^ R * ((s / (2 : ℝ) ^ v) * (C * r' ^ θ)) := by
              rw [h2R]; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
      have hdrop_bd : ∀ v ∈ Finset.Icc ks R,
          ∑ j ∈ (Finset.range (2 ^ R)).filter
            (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v), f j =
            (2 : ℝ) ^ R * (s / (2 : ℝ) ^ v) := fun v hv => by
        obtain ⟨hvk, hvR⟩ := Finset.mem_Icc.mp hv
        have hval : ∀ j ∈ (Finset.range (2 ^ R)).filter
            (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v), f j = s := fun j hj => by
          have hr'_le : r * (p : ℝ) / (2 : ℝ) ^ v ≤ 1 := le_trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ (by norm_num) hvk)) hk.2.1
          dsimp [f]; simp [firstDownStep, (Finset.mem_filter.mp hj).2, hr'_le]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
          fiber_card_real hp hc hx0 ha (by omega) hvR]; ring
      have hov_bd : ∑ j ∈ (Finset.range (2 ^ R)).filter
          (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)), f j ≤ s := by
        have hval : ∀ j ∈ (Finset.range (2 ^ R)).filter
            (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)), f j = s := fun j hj => by
          have hle : r * (p : ℝ) / (2 : ℝ) ^ padicValNat 2 (p * (x0 + 2 * a * j) + c) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have h1 : (p : ℝ) ≤ (p : ℝ) ^ (K + 1) := by
              simpa only [pow_one] using pow_le_pow_right₀
                (by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ p)
                (Nat.succ_le_succ (Nat.zero_le K))
            have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ r)
            have h3 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_filter.mp hj).2
            linarith
          have hf1 : firstDownStep p c (x0 + 2 * a * j) r (K + 1) = 1 := by simp [firstDownStep, hle]
          dsimp [f]; rw [hf1]; simp
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        nlinarith [show (((Finset.range (2 ^ R)).filter
          (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))).card : ℝ) ≤ 1 by
            exact_mod_cast hov_le]
      have htot_drop : (∑ v ∈ Finset.Icc ks R, (2 : ℝ) ^ R * (s / (2 : ℝ) ^ v)) + s =
          (2 : ℝ) ^ R * (s * (1 / (2 : ℝ) ^ (ks - 1))) := by
        have hgs : ∑ v ∈ Finset.Icc ks R, (1 : ℝ) / (2 : ℝ) ^ v =
            1 / (2 : ℝ) ^ (ks - 1) - 1 / (2 : ℝ) ^ R := by
          conv_lhs => rw [show ks = (ks - 1) + 1 by omega]; exact geom_half_tail_sum (by omega)
        have hmul : ∑ v ∈ Finset.Icc ks R, (2 : ℝ) ^ R * (s / (2 : ℝ) ^ v) =
            (2 : ℝ) ^ R * s * ∑ v ∈ Finset.Icc ks R, (1 : ℝ) / (2 : ℝ) ^ v := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hmul, hgs]; field_simp [(by positivity : (2 : ℝ) ^ R ≠ 0)]; ring
      have hstep_sum : ∑ v ∈ Finset.Icc 1 (ks - 1),
          (s / (2 : ℝ) ^ v) * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ θ =
          r ^ θ * (1 - (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ))) := by
        have heq : ∀ v ∈ Finset.Icc 1 (ks - 1),
            (s / (2 : ℝ) ^ v) * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ θ =
              s * r ^ θ * ((1 / (2 : ℝ) ^ v) * ((p : ℝ) / (2 : ℝ) ^ v) ^ θ) := fun v _ => by
          rw [show r * (p : ℝ) / (2 : ℝ) ^ v = r * ((p : ℝ) / (2 : ℝ) ^ v) by ring,
            Real.mul_rpow (by linarith) (by positivity)]; ring
        rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, finite_phiUp_sum_id (ks - 1) hθ.1]
        calc s * r ^ θ * (phiUp p θ * (1 - (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ))))
            = r ^ θ * (s * phiUp p θ) * (1 - (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hs_phi, mul_one]
      have htail_id := step_tail_rpow_id (θ := θ) hp3 hr
      have hc_bd := hC_step (r * (p : ℝ) / (2 : ℝ) ^ ks) hk.2.2.1 hk.2.1
      unfold cylTauGF; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R), hsplit]
      have hsum1 := Finset.sum_le_sum halive_bd
      have hsum2 := Finset.sum_congr rfl hdrop_bd
      have hrew : ∑ v ∈ Finset.Icc 1 (ks - 1),
          (2 : ℝ) ^ R * ((s / (2 : ℝ) ^ v) * (C * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ θ)) =
          (2 : ℝ) ^ R * C * ∑ v ∈ Finset.Icc 1 (ks - 1),
            (s / (2 : ℝ) ^ v) * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ θ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew, hstep_sum] at hsum1
      have hnet : s * (1 / (2 : ℝ) ^ (ks - 1)) -
          C * ((2 * (r * (p : ℝ) / (2 : ℝ) ^ ks) / (p : ℝ)) ^ θ * (1 / (2 : ℝ) ^ (ks - 1))) ≤ 0 := by
        nlinarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (ks - 1) by positivity]
      have hcomb : C * (r ^ θ * (1 - (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ)))) +
          s * (1 / (2 : ℝ) ^ (ks - 1)) ≤ C * r ^ θ := by
        rw [show C * (r ^ θ * (1 - (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ)))) =
          C * r ^ θ - C * (r ^ θ * (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ))) by ring, htail_id]
        linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]

/-- Zero-overflow-loss `p = 3` finite-shell super-unit GF bound (`s ∈ [1, sStarP 3]`). -/
theorem p3_finite_shell_superunit_gf_bound {c K M : ℕ} {s : ℝ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hs1 : 1 ≤ s) (hs : s ≤ sStarP 3)
    (hcond : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    shellTauGF 3 c K M s ≤ (2 : ℝ) ^ (1 + theta1P 3 s) - 1 ∧
    shellTauGF 3 c K M s ≤ Real.log 2 / Real.log (3 / 2) := by
  have hθ := theta1P_spec (p := 3) (by decide) (by linarith) hs
  have hC_eq : (2 : ℝ) ^ (1 + theta1P 3 s) - 1 = s * (3 : ℝ) ^ (theta1P 3 s) := by
    have hz : s * ((3 : ℝ) / 2) ^ (theta1P 3 s) = 2 - (2 : ℝ) ^ (-theta1P 3 s) := by
      have := hθ.2.2.1; unfold hChar at this; linarith
    have hm := congrArg (fun x => (2 : ℝ) ^ (theta1P 3 s) * x) hz
    have hl : (2 : ℝ) ^ (theta1P 3 s) * (s * ((3 : ℝ) / 2) ^ (theta1P 3 s)) =
        s * (3 : ℝ) ^ (theta1P 3 s) := by
      rw [mul_left_comm, ← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
    have hr : (2 : ℝ) ^ (theta1P 3 s) * (2 - (2 : ℝ) ^ (-theta1P 3 s)) =
        (2 : ℝ) ^ (1 + theta1P 3 s) - 1 := by
      rw [mul_sub, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      conv_lhs => arg 1; arg 2; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num)]; congr 1; congr 1; ring
    linarith
  have hC_pos : 0 < (2 : ℝ) ^ (1 + theta1P 3 s) - 1 := by rw [hC_eq]; positivity
  have hC_step : ∀ r0 : ℝ, 1 / 2 < r0 → r0 ≤ 1 →
      s ≤ ((2 : ℝ) ^ (1 + theta1P 3 s) - 1) * (2 * r0 / 3) ^ (theta1P 3 s) := fun r0 hr0 _ => by
    rw [hC_eq, mul_assoc, ← Real.mul_rpow (by norm_num) (by linarith),
      show (3 : ℝ) * (2 * r0 / 3) = 2 * r0 by ring]
    nlinarith [Real.one_le_rpow (by linarith : 1 ≤ 2 * r0) (hθ.2.2.2.1 hs1 rfl)]
  have h1 : shellTauGF 3 c K M s ≤ (2 : ℝ) ^ (1 + theta1P 3 s) - 1 := by
    unfold shellTauGF
    have h2lt : (2 : ℝ) ^ (M - 1) < (2 : ℝ) ^ ((M - 1) + 1) :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (Nat.lt_succ_self (M - 1))
    have hr_lt : (1 : ℝ) * ((3 : ℕ) : ℝ) ^ K < (2 : ℝ) ^ ((M - 1) + 1) := by
      rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num]; linarith
    have h0 := cylTauGF_superunit_le (p := 3) (c := c) (by decide) (by decide) hc hs1 hs hC_pos hC_step
      K (M - 1) (2 ^ M + 1) 1 1 (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide)
      le_rfl hr_lt
    simpa only [Real.one_rpow, mul_one] using h0
  refine ⟨h1, le_trans h1 ?_⟩
  rw [← p3_rho_star_lt_eighteen_nineteenths.2.2.2.2]
  linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by linarith [hθ.2.1] : 1 + theta1P 3 s ≤ 1 + thetaStarP 3)]

/-- Zero-overflow-loss all-odd `p ≥ 5` finite-shell super-unit GF bound (`< 1`) and
defective survival lower bound (`≥ 1 - uDownP p > 0`). -/
theorem p_ge5_finite_shell_superunit_gf_and_defective_survival {p c K M : ℕ} {s : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M)
    (hs1 : 1 ≤ s) (hs : s ≤ sStarP p) (hcond : (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    shellTauGF p c K M s < 1 ∧ 1 - uDownP p ≤ shellSurvProb p c K M ∧ 0 < 1 - uDownP p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hθ := theta1P_spec (p := p) (by omega) (by linarith) hs
  have hθ_neg : theta1P p s < 0 := (hθ.2.2.2.2 hs1 hp5).2
  set C : ℝ := 2 - (2 : ℝ) ^ (-theta1P p s)
  have hC_eq : C = s * ((p : ℝ) / 2) ^ (theta1P p s) := by
    have := hθ.2.2.1; unfold hChar at this; dsimp [C]; linarith
  have hC_lt1 : C < 1 := by
    linarith [show (1 : ℝ) < (2 : ℝ) ^ (-theta1P p s) by
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : 0 < -theta1P p s)]
  have hC_step : ∀ r0 : ℝ, 1 / 2 < r0 → r0 ≤ 1 →
      s ≤ C * (2 * r0 / (p : ℝ)) ^ (theta1P p s) := fun r0 hr0 hr0_le => by
    rw [hC_eq, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      show ((p : ℝ) / 2) * (2 * r0 / (p : ℝ)) = r0 by field_simp [hp_pos.ne']]
    nlinarith [show 1 ≤ r0 ^ (theta1P p s) by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos (by linarith) hr0_le hθ_neg.le]
  have hgf_le : shellTauGF p c K M s ≤ C := by
    unfold shellTauGF
    have h2lt : (2 : ℝ) ^ (M - 1) < (2 : ℝ) ^ ((M - 1) + 1) :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (Nat.lt_succ_self (M - 1))
    have hr_lt : (1 : ℝ) * (p : ℝ) ^ K < (2 : ℝ) ^ ((M - 1) + 1) := by
      rw [one_mul]; exact lt_of_le_of_lt hcond h2lt
    simpa using cylTauGF_superunit_le (p := p) (c := c) hp (by omega) hc hs1 hs
      (by rw [hC_eq]; positivity) hC_step K (M - 1) (2 ^ M + 1) 1 1
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) le_rfl hr_lt
  have hu_b := uDownP_sum_id_and_strict_bounds hp hp5
  have hsurv : 1 - uDownP p ≤ shellSurvProb p c K M := by
    unfold shellSurvProb cylSurvProb
    by_cases hK0 : K = 0
    · subst hK0; simp [firstDownStep]; linarith [show 0 < uDownP p by linarith [hu_b.2.1, show (0 : ℝ) < 1 / (2 : ℝ) ^ Nat.log 2 p by positivity]]
    · have hhit_bd := (p_ge5_p_desc_closed_form_bracket hp hp5 hc (by omega : 1 ≤ K)
        (x0 := 2 ^ M + 1) (a := 1) (R := M - 1)
        (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) hcond).2.2.2
      have hsub : (Finset.range (2 ^ (M - 1))).filter
            (fun j => ¬ firstDownStep p c (2 ^ M + 1 + 2 * 1 * j) 1 K = 0) ⊆
          (Finset.range (2 ^ (M - 1))).filter
            (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
              (p : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP p c (2 ^ M + 1 + 2 * 1 * j) t) := fun j hj => by
        obtain ⟨hjR, hne⟩ := Finset.mem_filter.mp hj
        rw [firstDownStep_one_eq_zero_iff_le hp (by omega)] at hne; push Not at hne
        obtain ⟨t, ht1, htK, hlt⟩ := hne; exact Finset.mem_filter.mpr ⟨hjR, t, ht1, htK, hlt.le⟩
      have hcomp_r : (((Finset.range (2 ^ (M - 1))).filter
          (fun j => firstDownStep p c (2 ^ M + 1 + 2 * 1 * j) 1 K = 0)).card : ℝ) / (2 : ℝ) ^ (M - 1) +
        (((Finset.range (2 ^ (M - 1))).filter
          (fun j => ¬ firstDownStep p c (2 ^ M + 1 + 2 * 1 * j) 1 K = 0)).card : ℝ) / (2 : ℝ) ^ (M - 1) = 1 := by
        rw [← add_div, div_eq_one_iff_eq (by positivity)]
        exact_mod_cast (by rw [Finset.card_filter_add_card_filter_not, Finset.card_range])
      linarith [le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)) hhit_bd]
  exact ⟨lt_of_le_of_lt hgf_le hC_lt1, hsurv, by linarith [hu_b.2.2.1, hu_b.2.2.2]⟩

/-! ## 2. Pure-Ratio Survival Tail & All-Order Moment Hierarchy (`p = 3`) -/

/-- Exact pure-ratio survival tail on `Finset.range (2^R)` for `p = 3`:
`cylSurvProb 3 c K R x0 a r ≤ r^(thetaStarP 3) * (rhoStarP 3)^K` under `r * 3^K < 2^(R + 1)`. -/
theorem cylSurvProb_p3_le_rho_pow {c : ℕ} (hc : c % 2 = 1) :
    ∀ (K R x0 a : ℕ) (r : ℝ),
      x0 % 2 = 1 → a % 2 = 1 → 1 ≤ r → r * (3 : ℝ) ^ K < (2 : ℝ) ^ (R + 1) →
      cylSurvProb 3 c K R x0 a r ≤ r ^ (thetaStarP 3) * (rhoStarP 3) ^ K := by
  have hθ := thetaStarP_basic (p := 3) (by decide)
  have hθ_pos : 0 < thetaStarP 3 := (thetaStarP_sign_dichotomy (by decide)).1 rfl
  intro K; induction K with
  | zero =>
      intro R x0 a r _ _ hr _; unfold cylSurvProb
      have hcard : ((Finset.range (2 ^ R)).filter (fun j => firstDownStep 3 c (x0 + 2 * a * j) r 0 = 0)).card = 2 ^ R := by
        simp [firstDownStep]
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity : (2 : ℝ) ^ R ≠ 0), pow_zero, mul_one]
      exact Real.one_le_rpow hr hθ_pos.le
  | succ K ih =>
      intro R x0 a r hx0 ha hr hcond
      set θ := thetaStarP 3; set ks := kLo 3 r 1
      have hk := kLo_one_spec (p := 3) (by decide) hr
      have hks_le : ks ≤ R + 1 := by
        by_contra hgt; push Not at hgt
        have h1 := (one_lt_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R + 1))).mp
          (hk.2.2.2 (R + 1) (by omega) (by omega))
        have h2 : r * ((3 : ℕ) : ℝ) ≤ r * (3 : ℝ) ^ (K + 1) := by
          have hp_le : (3 : ℝ) ≤ (3 : ℝ) ^ (K + 1) := by
            simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
              (Nat.succ_le_succ (Nat.zero_le K))
          push_cast; exact mul_le_mul_of_nonneg_left hp_le (by linarith)
        linarith
      obtain ⟨hfib, _⟩ := two_adic_step_partition (p := 3) (c := c) (x0 := x0) (a := a)
        (R := R) (by decide) hc hx0 ha
      set S := (Finset.range (2 ^ R)).filter
        (fun j => firstDownStep 3 c (x0 + 2 * a * j) r (K + 1) = 0)
      have hpart : S ⊆ (Finset.Icc 1 (ks - 1)).biUnion
          (fun v => S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)) := by
        intro j hj; obtain ⟨hjR, h0⟩ := Finset.mem_filter.mp hj
        have hv1 := (syrOddStepP_spec (p := 3) (by decide) hc (show (x0 + 2 * a * j) % 2 = 1 by
          rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0])).1
        have hv_lt : padicValNat 2 (3 * (x0 + 2 * a * j) + c) < ks := by
          by_contra hge; push Not at hge
          have h1 := (firstDownStep_eq_zero_iff (p := 3) (c := c) (by decide) (K + 1) _ r).mp h0 1
            (by decide) (by omega)
          simp only [syrValSumP, add_zero, pow_one] at h1
          have hle := le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by norm_num) hge)) hk.2.1
          have := (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ padicValNat 2 (3 * (x0 + 2 * a * j) + c))).mp hle
          linarith
        exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_Icc.mpr ⟨hv1, by omega⟩, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
      have hfib_bd : ∀ v ∈ Finset.Icc 1 (ks - 1),
          ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
            (2 : ℝ) ^ R * r ^ θ * (rhoStarP 3) ^ K * ((1 / (2 : ℝ) ^ v) * ((3 : ℝ) / (2 : ℝ) ^ v) ^ θ) :=
        fun v hv => by
          obtain ⟨hv1, hvm⟩ := Finset.mem_Icc.mp hv; have hvR : v ≤ R := by omega
          obtain ⟨yv, hyv_odd, g, hg_map, hg_surj⟩ := hfib v (Finset.mem_Icc.mpr ⟨hv1, hvR⟩)
          set r' : ℝ := r * 3 / (2 : ℝ) ^ v
          have hr'_gt : 1 < r' := hk.2.2.2 v hv1 (by omega)
          have hcond' : r' * (3 : ℝ) ^ K < (2 : ℝ) ^ ((R - v) + 1) := by
            have h2R : (2 : ℝ) ^ v * (2 : ℝ) ^ ((R - v) + 1) = (2 : ℝ) ^ (R + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [show r' * (3 : ℝ) ^ K = r * (3 : ℝ) ^ (K + 1) / (2 : ℝ) ^ v by
              dsimp [r']; rw [pow_succ']; ring, div_lt_iff₀ (by positivity)]; linarith
          have hsub : S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v) ⊆
              ((Finset.range (2 ^ (R - v))).filter
                (fun q => firstDownStep 3 c (yv + 2 * (3 * a) * q) r' K = 0)).image g := by
            intro j hj; obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
            obtain ⟨hjR, h0⟩ := Finset.mem_filter.mp hjS
            obtain ⟨q, hq, hgq⟩ := hg_surj j (Finset.mem_range.mp hjR) hvj
            have hstep := (hg_map q hq).2.2; rw [hgq] at hstep
            refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, ?_⟩, hgq⟩
            have hnot : ¬ r * ((3 : ℕ) : ℝ) / (2 : ℝ) ^ v ≤ 1 := not_le.mpr (by simpa [r'] using hr'_gt)
            simp only [firstDownStep, hvj, hstep, hnot, ↓reduceIte] at h0
            cases hn : firstDownStep 3 c (yv + 2 * (3 * a) * q) r' K with
            | zero => rfl
            | succ n => simp [r', hn] at h0
          have hih := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
            (ih (R - v) yv (3 * a) r' hyv_odd (by rw [Nat.mul_mod, ha]) hr'_gt.le hcond')
          have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) := by
            rw [← pow_add, Nat.add_sub_of_le hvR]
          have hcard : ((S.filter (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
              r' ^ θ * (rhoStarP 3) ^ K * (2 : ℝ) ^ (R - v) :=
            le_trans (by exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_image_le) hih
          have halg : r' ^ θ * (rhoStarP 3) ^ K * (2 : ℝ) ^ (R - v) =
              (2 : ℝ) ^ R * r ^ θ * (rhoStarP 3) ^ K * ((1 / (2 : ℝ) ^ v) * ((3 : ℝ) / (2 : ℝ) ^ v) ^ θ) := by
            dsimp [r']; rw [show r * 3 / (2 : ℝ) ^ v = r * (3 / (2 : ℝ) ^ v) by ring,
              Real.mul_rpow (by linarith) (by positivity), h2R]
            field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
          linarith
      unfold cylSurvProb; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R)]
      have hbi : (S.card : ℝ) ≤ (2 : ℝ) ^ R * r ^ θ * (rhoStarP 3) ^ K *
          ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * ((3 : ℝ) / (2 : ℝ) ^ v) ^ θ := by
        rw [Finset.mul_sum]
        exact le_trans (by exact_mod_cast le_trans (Finset.card_le_card hpart) Finset.card_biUnion_le)
          (Finset.sum_le_sum hfib_bd)
      have hsum_le : ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * ((3 : ℝ) / (2 : ℝ) ^ v) ^ θ ≤
          rhoStarP 3 := by
        have hfid := finite_phiUp_sum_id (p := 3) (θ := θ) (ks - 1) hθ.1
        rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num] at hfid
        rw [hfid]
        have hpos_r : 0 ≤ (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ)) := by positivity
        change phiUp 3 θ * (1 - (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ))) ≤ phiUp 3 θ
        nlinarith [show 0 < phiUp 3 θ from hθ.2.2.2.2.1]
      have hmul := mul_le_mul_of_nonneg_left hsum_le
        (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ R)
          (Real.rpow_nonneg (by linarith : 0 ≤ r) θ)) (pow_nonneg hθ.2.2.2.2.1.le K))
      calc (S.card : ℝ) ≤ (2 : ℝ) ^ R * r ^ θ * (rhoStarP 3) ^ K * rhoStarP 3 := le_trans hbi hmul
        _ = r ^ θ * (rhoStarP 3) ^ (K + 1) * (2 : ℝ) ^ R := by rw [pow_succ]; ring

/-- Truncated stopping time `τ_- ∧ K` (returns `K` on survival `firstDownStep = 0`). -/
noncomputable def truncTau (p c x K : ℕ) : ℕ :=
  let τ := firstDownStep p c x 1 K
  if τ = 0 then K else τ

/-- `k`-th moment `E_shell[(τ_- ∧ K)^k]` on `dyadicOddShell M` (`R = M - 1`). -/
noncomputable def shellTauMoment (p c K M k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (2 ^ (M - 1)),
    ((truncTau p c (2 ^ M + 1 + 2 * j) K : ℕ) : ℝ) ^ k) / (2 : ℝ) ^ (M - 1)

lemma sum_choose_mul_pow_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∀ (m N : ℕ), ∑ t ∈ Finset.range N, (Nat.choose (t + m) m : ℝ) * ρ ^ t ≤ 1 / (1 - ρ) ^ (m + 1)
  | 0, N => by
      simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
      rw [geom_sum_eq h1.ne, show (ρ ^ N - 1) / (ρ - 1) = (1 - ρ ^ N) / (1 - ρ) by
        field_simp [show 1 - ρ ≠ 0 by linarith, show ρ - 1 ≠ 0 by linarith]; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 N]) (by linarith)
  | m + 1, N => by
      set S := ∑ t ∈ Finset.range N, (Nat.choose (t + (m + 1)) (m + 1) : ℝ) * ρ ^ t
      have htel : (1 - ρ) * S ≤ ∑ t ∈ Finset.range N, (Nat.choose (t + m) m : ℝ) * ρ ^ t := by
        induction N with
        | zero => simp [S]
        | succ n ih =>
            have hrel : ∀ (f : ℕ → ℝ) (k : ℕ),
                (1 - ρ) * (∑ t ∈ Finset.range (k + 1), f t * ρ ^ t) =
                f 0 + (∑ t ∈ Finset.range k, (f (t + 1) - f t) * ρ ^ (t + 1)) - f k * ρ ^ (k + 1) := by
              intro f k; induction k with
              | zero => simp; ring
              | succ k ihk =>
                  rw [Finset.sum_range_succ, mul_add, ihk, Finset.sum_range_succ]; ring
            have hdiff := hrel (fun t => (Nat.choose (t + (m + 1)) (m + 1) : ℝ)) n
            have hpas : ∀ t : ℕ, (Nat.choose (t + 1 + (m + 1)) (m + 1) : ℝ) -
                (Nat.choose (t + (m + 1)) (m + 1) : ℝ) = (Nat.choose (t + 1 + m) m : ℝ) := fun t => by
              have h : Nat.choose (t + 1 + (m + 1)) (m + 1) =
                  Nat.choose (t + (m + 1)) m + Nat.choose (t + (m + 1)) (m + 1) := by
                have := Nat.choose_succ_succ (t + (m + 1)) m
                rwa [show (t + (m + 1)).succ = t + 1 + (m + 1) by omega] at this
              have h' : (Nat.choose (t + 1 + (m + 1)) (m + 1) : ℝ) =
                  (Nat.choose (t + (m + 1)) m : ℝ) + (Nat.choose (t + (m + 1)) (m + 1) : ℝ) := by
                exact_mod_cast h
              rw [show t + 1 + m = t + (m + 1) by omega]; linarith
            rw [hdiff, Finset.sum_congr rfl fun t _ => by rw [hpas t]]
            have hrhs : ∑ t ∈ Finset.range (n + 1), (Nat.choose (t + m) m : ℝ) * ρ ^ t =
                (Nat.choose m m : ℝ) + ∑ t ∈ Finset.range n, (Nat.choose (t + 1 + m) m : ℝ) * ρ ^ (t + 1) := by
              rw [Finset.sum_range_succ', zero_add, add_comm]
              refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun t _ => by
                rw [show t + 1 + m = t + (m + 1) by omega])
            rw [hrhs, zero_add, Nat.choose_self, Nat.choose_self]
            linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose (n + (m + 1)) (m + 1))) (pow_nonneg h0 (n + 1))]
      have hbd := le_trans htel (sum_choose_mul_pow_le h0 h1 m N)
      rw [pow_succ, ← div_div]; exact (le_div_iff₀' (by linarith : 0 < 1 - ρ)).mpr hbd

lemma pow_succ_sub_le_fact_choose (t k : ℕ) (hk : 1 ≤ k) :
    ((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k ≤
      (k.factorial : ℝ) * (Nat.choose (t + k - 1) (k - 1) : ℝ) := by
  have h1 : ∀ n : ℕ, ((t + 1 : ℕ) : ℝ) ^ n - (t : ℝ) ^ n ≤ (n : ℝ) * ((t + 1 : ℕ) : ℝ) ^ (n - 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        cases n with
        | zero => simp
        | succ m =>
            have hstep : ((t + 1 : ℕ) : ℝ) ^ (m + 2) - (t : ℝ) ^ (m + 2) =
                ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) ^ (m + 1) - (t : ℝ) ^ (m + 1)) + (t : ℝ) ^ (m + 1) := by
              push_cast; ring
            have hle1 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ))
            have hle2 : (t : ℝ) ^ (m + 1) ≤ ((t + 1 : ℕ) : ℝ) ^ (m + 1) :=
              pow_le_pow_left₀ (Nat.cast_nonneg t) (by push_cast; linarith) _
            have hmul : ((t + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) ^ m) =
                ((m + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) ^ (m + 1) := by rw [pow_succ']; ring
            simp only [Nat.add_sub_cancel] at hle1 ⊢; push_cast at hstep hmul hle1 hle2 ⊢; linarith
  have h2 : (t + 1) ^ (k - 1) ≤ (k - 1).factorial * Nat.choose (t + k - 1) (k - 1) := by
    have hdm : ∀ (n m : ℕ), n ^ m ≤ Nat.descFactorial (n + m - 1) m := fun n m => by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ', show n + (m + 1) - 1 = (n + m) by omega,
            Nat.descFactorial_eq_prod_range, Finset.prod_range_succ', Nat.sub_zero]
          have h1 : n ^ m ≤ ∏ i ∈ Finset.range m, (n + m - (i + 1)) := by
            have hgen : ∀ (r : ℕ), r ≤ m → n ^ r ≤ ∏ i ∈ Finset.range r, (n + m - (i + 1)) := fun r => by
              induction r with
              | zero => intro _; simp
              | succ r ihr =>
                  intro hrm; rw [pow_succ, Finset.prod_range_succ]
                  exact Nat.mul_le_mul (ihr (by omega)) (by omega)
            exact hgen m le_rfl
          have h2' : n ≤ n + m := by omega
          simpa [Nat.mul_comm] using Nat.mul_le_mul h2' h1
    have hdesc : Nat.descFactorial (t + (k - 1)) (k - 1) = (k - 1).factorial * Nat.choose (t + (k - 1)) (k - 1) :=
      Nat.descFactorial_eq_factorial_mul_choose _ _
    have hd := hdm (t + 1) (k - 1)
    rw [show t + 1 + (k - 1) - 1 = t + (k - 1) by omega] at hd
    rw [show t + k - 1 = t + (k - 1) by omega, ← hdesc]; exact hd
  have hf : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast (by rw [← Nat.mul_factorial_pred (by omega : k ≠ 0)] : k * (k - 1).factorial = k.factorial)
  calc ((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k
      ≤ (k : ℝ) * ((t + 1 : ℕ) : ℝ) ^ (k - 1) := h1 k
    _ ≤ (k : ℝ) * (((k - 1).factorial : ℝ) * (Nat.choose (t + k - 1) (k - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (Nat.cast_nonneg k)
    _ = (k.factorial : ℝ) * (Nat.choose (t + k - 1) (k - 1) : ℝ) := by rw [← mul_assoc, hf]

private lemma firstDownStep_le_and_truncTau_gt {p c : ℕ} :
    (∀ K x r, firstDownStep p c x r K ≤ K) ∧
    (∀ K x r t, t < K → (t < (if firstDownStep p c x r K = 0 then K else firstDownStep p c x r K) ↔
      firstDownStep p c x r t = 0)) := by
  have hle : ∀ K x r, firstDownStep p c x r K ≤ K := fun K => by
    induction K with
    | zero => intro _ _; simp [firstDownStep]
    | succ K ih =>
        intro x r; simp only [firstDownStep]
        split_ifs; · omega
        · omega
        · have := ih (syrOddStepP p c x) (r * (p : ℝ) / (2 : ℝ) ^ padicValNat 2 (p * x + c)); omega
  have hgt : ∀ K x r t, t < K → (t < (if firstDownStep p c x r K = 0 then K else firstDownStep p c x r K) ↔
      firstDownStep p c x r t = 0) := fun K => by
    induction K with
    | zero => intro _ _ t ht; omega
    | succ K ih =>
        intro x r t ht
        set r' := r * (p : ℝ) / (2 : ℝ) ^ padicValNat 2 (p * x + c)
        by_cases hdrop : r' ≤ 1
        · have hf1 : firstDownStep p c x r (K + 1) = 1 := by simp [firstDownStep, r', hdrop]
          rw [hf1]; simp only [one_ne_zero, ↓reduceIte]
          cases t with
          | zero => simp [firstDownStep]
          | succ t' => simp [firstDownStep, r', hdrop]
        · have hnot : ¬ r * (p : ℝ) / (2 : ℝ) ^ padicValNat 2 (p * x + c) ≤ 1 := hdrop
          cases t with
          | zero =>
              simp only [firstDownStep, hnot, ↓reduceIte, iff_true]
              cases firstDownStep p c (syrOddStepP p c x) r' K <;> simp
          | succ t' =>
              have hi := ih (syrOddStepP p c x) r' t' (by omega)
              have hstep : firstDownStep p c x r (t' + 1) = 0 ↔
                  firstDownStep p c (syrOddStepP p c x) r' t' = 0 := by
                simp only [firstDownStep, hnot, ↓reduceIte]
                cases firstDownStep p c (syrOddStepP p c x) r' t' <;> simp
              have hstepK : firstDownStep p c x r (K + 1) =
                  let n := firstDownStep p c (syrOddStepP p c x) r' K
                  if n = 0 then 0 else n + 1 := by simp [firstDownStep, r', hnot]
              rw [hstep, ← hi, hstepK]
              cases firstDownStep p c (syrOddStepP p c x) r' K <;> simp
  exact ⟨hle, hgt⟩

private lemma truncTau_gt_iff {p c x K t : ℕ} (htK : t < K) :
    t < truncTau p c x K ↔ firstDownStep p c x 1 t = 0 :=
  (firstDownStep_le_and_truncTau_gt).2 K x 1 t htK

/-- All-order stopping-time moment hierarchy for `p = 3` (`k ≥ 1`, all odd `c`, `3^K ≤ 2^(M - 1)`). -/
theorem p3_all_order_stopping_time_moment_hierarchy {c K M k : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hk : 1 ≤ k) (hcond : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    shellTauMoment 3 c K M k ≤ (k.factorial : ℝ) / (1 - 18 / 19 : ℝ) ^ k ∧
    (k = 1 → shellTauMoment 3 c K M 1 ≤ 19) ∧
    (k = 2 → shellTauMoment 3 c K M 2 ≤ 703) ∧
    (k = 3 → shellTauMoment 3 c K M 3 ≤ 41154) := by
  have hρ_lt : rhoStarP 3 < 18 / 19 := p3_rho_star_lt_eighteen_nineteenths.1
  have hρ_pos : 0 < rhoStarP 3 := (thetaStarP_basic (p := 3) (by decide)).2.2.2.2.1
  have htail_bd : ∀ t < K,
      (((Finset.range (2 ^ (M - 1))).filter
        (fun j => t < truncTau 3 c (2 ^ M + 1 + 2 * j) K)).card : ℝ) / (2 : ℝ) ^ (M - 1) ≤
      (18 / 19 : ℝ) ^ t := fun t ht => by
    have heq : (Finset.range (2 ^ (M - 1))).filter
        (fun j => t < truncTau 3 c (2 ^ M + 1 + 2 * j) K) =
        (Finset.range (2 ^ (M - 1))).filter
          (fun j => firstDownStep 3 c (2 ^ M + 1 + 2 * 1 * j) 1 t = 0) := by
      ext j; simp [truncTau_gt_iff ht]
    rw [heq]
    have h3t : (1 : ℝ) * ((3 : ℕ) : ℝ) ^ t < (2 : ℝ) ^ ((M - 1) + 1) := by
      have h1 : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) ht.le
      have h2 : (2 : ℝ) ^ (M - 1) < (2 : ℝ) ^ ((M - 1) + 1) :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (Nat.lt_succ_self (M - 1))
      rw [one_mul, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num]; exact lt_of_le_of_lt (le_trans h1 hcond) h2
    have hs := cylSurvProb_p3_le_rho_pow hc t (M - 1) (2 ^ M + 1) 1 1
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) le_rfl h3t
    rw [Real.one_rpow, one_mul] at hs
    exact le_trans hs (pow_le_pow_left₀ hρ_pos.le hρ_lt.le t)
  have htel_eq : ∀ d : ℕ, 1 ≤ d → shellTauMoment 3 c K M d =
      ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ d - (t : ℝ) ^ d) *
        ((((Finset.range (2 ^ (M - 1))).filter
          (fun j => t < truncTau 3 c (2 ^ M + 1 + 2 * j) K)).card : ℝ) / (2 : ℝ) ^ (M - 1)) := by
    intro d hd; unfold shellTauMoment
    have hi : ∀ j ∈ Finset.range (2 ^ (M - 1)),
        ((truncTau 3 c (2 ^ M + 1 + 2 * j) K : ℕ) : ℝ) ^ d =
        ∑ t ∈ Finset.range K, if t < truncTau 3 c (2 ^ M + 1 + 2 * j) K then
          ((t + 1 : ℕ) : ℝ) ^ d - (t : ℝ) ^ d else 0 := fun j _ => by
      have hle : truncTau 3 c (2 ^ M + 1 + 2 * j) K ≤ K := by
        unfold truncTau; dsimp only; split_ifs; exact le_rfl
        exact (firstDownStep_le_and_truncTau_gt).1 K _ 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        show (Finset.range K).filter (fun t => t < truncTau 3 c (2 ^ M + 1 + 2 * j) K) =
          Finset.range (truncTau 3 c (2 ^ M + 1 + 2 * j) K) by
            ext t; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hle, h⟩⟩,
        Finset.sum_range_sub (fun t => (t : ℝ) ^ d)]
      cases d with
      | zero => omega
      | succ d' => simp [zero_pow (Nat.succ_ne_zero d')]
    rw [Finset.sum_congr rfl hi, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
  have hmain : shellTauMoment 3 c K M k ≤ (k.factorial : ℝ) / (1 - 18 / 19 : ℝ) ^ k := by
    rw [htel_eq k hk]
    calc ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k) * _
        ≤ ∑ t ∈ Finset.range K, ((k.factorial : ℝ) * (Nat.choose (t + k - 1) (k - 1) : ℝ)) *
            (18 / 19 : ℝ) ^ t :=
          Finset.sum_le_sum fun t ht => mul_le_mul (pow_succ_sub_le_fact_choose t k hk)
            (htail_bd t (Finset.mem_range.mp ht)) (by positivity) (by positivity)
      _ = (k.factorial : ℝ) * ∑ t ∈ Finset.range K,
            (Nat.choose (t + (k - 1)) (k - 1) : ℝ) * (18 / 19 : ℝ) ^ t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
          rw [show t + k - 1 = t + (k - 1) by omega]; ring
      _ ≤ (k.factorial : ℝ) * (1 / (1 - 18 / 19 : ℝ) ^ ((k - 1) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le (by norm_num) (by norm_num) (k - 1) K)
            (Nat.cast_nonneg _)
      _ = (k.factorial : ℝ) / (1 - 18 / 19 : ℝ) ^ k := by rw [Nat.sub_add_cancel hk]; ring
  have h2_ub : shellTauMoment 3 c K M 2 ≤ 703 := by
    rw [htel_eq 2 (by decide)]
    have hs := Finset.sum_le_sum fun t (ht : t ∈ Finset.range K) =>
      mul_le_mul_of_nonneg_left (htail_bd t (Finset.mem_range.mp ht))
        (by rw [show ((t + 1 : ℕ) : ℝ) ^ 2 - (t : ℝ) ^ 2 = 2 * (t : ℝ) + 1 by push_cast; ring]; positivity :
          (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ 2 - (t : ℝ) ^ 2)
    have hsum_t : ∑ t ∈ Finset.range K, (t : ℝ) * (18 / 19 : ℝ) ^ t ≤
        (18 / 19 : ℝ) / (1 - 18 / 19 : ℝ) ^ 2 := by
      cases K with
      | zero => norm_num
      | succ K' =>
          rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
          have heq : ∑ u ∈ Finset.range K', ((u + 1 : ℕ) : ℝ) * (18 / 19 : ℝ) ^ (u + 1) =
              (18 / 19 : ℝ) * ∑ u ∈ Finset.range K', (Nat.choose (u + 1) 1 : ℝ) * (18 / 19 : ℝ) ^ u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Nat.choose_one_right, pow_succ']; ring
          rw [heq]; have := sum_choose_mul_pow_le (ρ := 18 / 19) (by norm_num) (by norm_num) 1 K'
          norm_num at this ⊢; linarith
    have hsum_0 := sum_choose_mul_pow_le (ρ := 18 / 19) (by norm_num) (by norm_num) 0 K
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one] at hsum_0
    have hsplit : ∑ t ∈ Finset.range K, (((t + 1 : ℕ) : ℝ) ^ 2 - (t : ℝ) ^ 2) * (18 / 19 : ℝ) ^ t =
        (∑ t ∈ Finset.range K, (18 / 19 : ℝ) ^ t) +
        2 * ∑ t ∈ Finset.range K, (t : ℝ) * (18 / 19 : ℝ) ^ t := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by push_cast; ring
    rw [hsplit] at hs; norm_num at hsum_0 hsum_t; linarith
  exact ⟨hmain,
    fun h => by subst h; norm_num at hmain; exact hmain,
    fun _ => h2_ub,
    fun h => by subst h; norm_num at hmain; exact hmain⟩

end PostTaoBridge.OddCWienerHopfSpitzerMoments

/- APAF Bioinformatics | OddCWienerHopfSpitzerMoments.lean | Approved | 2026-12-28 -/
