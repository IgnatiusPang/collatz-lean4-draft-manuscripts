/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PostTaoBridge.OddCWienerHopfMultiLadderBase

/-!
# `p = 3` Multi-Record Descending Super-Unit Generating Function (`PT #321`)

Builds on `OddCWienerHopfMultiLadderBase`:
- `p3_C3_s_star_lt_twelve_sevenths` (`2^7 * 2^12 = 524288 < 531441 = 3^12`);
- `p3_C3_eq_s_mul_three_rpow`;
- `p3_cyl_desc_rth_superunit_gf` (exact `r`-fold descending GF bound with `S_K ≤ R`, valid for
  all `K, R : ℕ`, `r : ℕ`, `lam ∈ (0, 1]`, and `s ∈ [1, sStarP 3]`).

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfMultiLadderP3GF

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfCramerSharpening
open PostTaoBridge.OddCWienerHopfP3Renewal
open PostTaoBridge.OddCWienerHopfSpitzerBase
open PostTaoBridge.OddCWienerHopfSpitzerMoments
open PostTaoBridge.OddCWienerHopfMultiLadderBase

/-! ## 3. Exact `p = 3` Multi-Record Descending Super-Unit GF (`S_K ≤ R`) -/

/-- Exact truncated multi-record descending GF `E_cyl[s^(tau_-^(r) ∧ K) * 1_{S_K ≤ R}]`. -/
noncomputable def cylDescRthTruncGF (p c K R x0 a r : ℕ) (lam s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (2 ^ R),
    if syrValSumP p c (x0 + 2 * a * j) K ≤ R then
      s ^ rthDescTruncTau p c (x0 + 2 * a * j) r lam K
    else 0) / (2 : ℝ) ^ R

/-- Exact rational certificate `C_3(sStarP 3) = log 2 / log (3 / 2) < 12 / 7` from
`2^7 * 2^12 = 524288 < 531441 = 3^12` (gap `7153`). -/
theorem p3_C3_s_star_lt_twelve_sevenths :
    (2 : ℝ) ^ (1 + thetaStarP 3) - 1 = Real.log 2 / Real.log (3 / 2) ∧
    (2 : ℝ) ^ (1 + thetaStarP 3) - 1 < 12 / 7 ∧
    (2 : ℕ) ^ 7 * 2 ^ 12 = 524288 ∧ (3 : ℕ) ^ 12 = 531441 := by
  have heq := p3_rho_star_lt_eighteen_nineteenths.2.2.2.2
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlt_pow : (2 : ℝ) ^ 7 < ((3 : ℝ) / 2) ^ 12 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hlt_pow
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
  have hlt : Real.log 2 / Real.log (3 / 2) < 12 / 7 := by
    rw [div_lt_div_iff₀ hlog32 (by norm_num)]; linarith
  exact ⟨heq, heq ▸ hlt, by decide, by decide⟩

/-- Algebraic relation `C_3(s) = 2^(1 + θ_1(3, s)) - 1 = s * 3^(θ_1(3, s))` on `[1, sStarP 3]`. -/
lemma p3_C3_eq_s_mul_three_rpow {s : ℝ} (hs1 : 1 ≤ s) (hs : s ≤ sStarP 3) :
    (2 : ℝ) ^ (1 + theta1P 3 s) - 1 = s * (3 : ℝ) ^ (theta1P 3 s) ∧
    1 ≤ (2 : ℝ) ^ (1 + theta1P 3 s) - 1 ∧
    (2 : ℝ) ^ (1 + theta1P 3 s) - 1 < 12 / 7 := by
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
  have hge1 : 1 ≤ (2 : ℝ) ^ (1 + theta1P 3 s) - 1 := by
    rw [hC_eq]
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (theta1P 3 s) :=
      Real.one_le_rpow (by norm_num) (hθ.2.2.2.1 hs1 rfl)
    nlinarith
  have hlt : (2 : ℝ) ^ (1 + theta1P 3 s) - 1 < 12 / 7 := by
    have hle : (2 : ℝ) ^ (1 + theta1P 3 s) - 1 ≤ (2 : ℝ) ^ (1 + thetaStarP 3) - 1 := by
      linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith [hθ.2.1] : 1 + theta1P 3 s ≤ 1 + thetaStarP 3)]
    exact lt_of_le_of_lt hle p3_C3_s_star_lt_twelve_sevenths.2.1
  exact ⟨hC_eq, hge1, hlt⟩

/-- Exact `p = 3` `r`-fold descending super-unit GF bound (`S_K ≤ R`, valid for ALL `K, R`). -/
theorem p3_cyl_desc_rth_superunit_gf {c K R x0 a r : ℕ} {lam s : ℝ}
    (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hs1 : 1 ≤ s) (hs : s ≤ sStarP 3) :
    cylDescRthTruncGF 3 c K R x0 a r lam s ≤
      ((2 : ℝ) ^ (1 + theta1P 3 s) - 1) ^ r * lam ^ (-(theta1P 3 s)) := by
  have hθ := theta1P_spec (p := 3) (by decide) (by linarith) hs
  have hθ0 : 0 ≤ theta1P 3 s := hθ.2.2.2.1 hs1 rfl
  set θ := theta1P 3 s
  set C3 := (2 : ℝ) ^ (1 + θ) - 1
  obtain ⟨hC3_eq, hC3_ge1, _⟩ := p3_C3_eq_s_mul_three_rpow hs1 hs
  have hs_phi : s * phiUp 3 θ = 1 := by
    linarith [(wiener_hopf_symbol_factorisation_id (p := 3) (by decide) hθ.1).2.2.mpr hθ.2.2.1]
  revert R x0 a r lam
  induction K with
  | zero =>
      intro R x0 a r lam _ _ hlam0 hlam1
      unfold cylDescRthTruncGF
      have hr_le : ∀ j, rthDescTruncTau 3 c (x0 + 2 * a * j) r lam 0 = 0 := fun j => by
        unfold rthDescTruncTau; simp [rthDescStep]
      have hsum : ∑ j ∈ Finset.range (2 ^ R),
          (if syrValSumP 3 c (x0 + 2 * a * j) 0 ≤ R then
            s ^ rthDescTruncTau 3 c (x0 + 2 * a * j) r lam 0 else 0) ≤ (2 : ℝ) ^ R := by
        calc _ ≤ ∑ _j ∈ Finset.range (2 ^ R), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => by simp only [hr_le j, pow_zero]; split_ifs <;> norm_num
          _ = (2 : ℝ) ^ R := by simp
      have hdiv : _ / (2 : ℝ) ^ R ≤ 1 := (div_le_one (by positivity)).mpr hsum
      have h1 : (1 : ℝ) ≤ C3 ^ r := one_le_pow₀ hC3_ge1
      have h2 : (1 : ℝ) ≤ lam ^ (-θ) := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hlam0 hlam1 (by linarith)
      nlinarith
  | succ K ih =>
      intro R x0 a r lam hx0 ha hlam0 hlam1
      by_cases hr0 : r = 0
      · subst hr0; unfold cylDescRthTruncGF
        have hsum : ∑ j ∈ Finset.range (2 ^ R),
            (if syrValSumP 3 c (x0 + 2 * a * j) (K + 1) ≤ R then
              s ^ rthDescTruncTau 3 c (x0 + 2 * a * j) 0 lam (K + 1) else 0) ≤ (2 : ℝ) ^ R := by
          calc _ ≤ ∑ _j ∈ Finset.range (2 ^ R), (1 : ℝ) :=
                Finset.sum_le_sum fun j _ => by unfold rthDescTruncTau; simp; split_ifs <;> norm_num
            _ = (2 : ℝ) ^ R := by simp
        have hdiv := (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ R)).mpr hsum
        have h2 : (1 : ℝ) ≤ lam ^ (-θ) := by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hlam0 hlam1 (by linarith)
        rw [pow_zero, one_mul]; linarith
      have hr1 : 1 ≤ r := by omega
      set μ : ℝ := 1 / lam
      have hμ_ge1 : 1 ≤ μ := (one_le_div hlam0).mpr hlam1
      have hμ_eq : μ ^ θ = lam ^ (-θ) := by
        dsimp [μ]; rw [one_div, Real.inv_rpow hlam0.le, ← Real.rpow_neg hlam0.le]
      set ks := kLo 3 μ 1
      have hk := kLo_one_spec (p := 3) (by decide) hμ_ge1
      set r0 : ℝ := μ * 3 / (2 : ℝ) ^ ks
      obtain ⟨hfib, _⟩ := two_adic_step_partition (p := 3) (c := c) (x0 := x0) (a := a)
        (R := R) (by decide) hc hx0 ha
      let f : ℕ → ℝ := fun j =>
        if syrValSumP 3 c (x0 + 2 * a * j) (K + 1) ≤ R then
          s ^ rthDescTruncTau 3 c (x0 + 2 * a * j) r lam (K + 1)
        else 0
      have hov_zero : ∑ j ∈ (Finset.range (2 ^ R)).filter
          (fun j => R + 1 ≤ padicValNat 2 (3 * (x0 + 2 * a * j) + c)), f j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hv := (Finset.mem_filter.mp hj).2
          have hnot : ¬ syrValSumP 3 c (x0 + 2 * a * j) (K + 1) ≤ R := by
            simp only [syrValSumP]; omega
          simp [f, hnot]
      have hfib_rec_or_stay : ∀ v ∈ Finset.Icc 1 R,
          ∑ j ∈ (Finset.range (2 ^ R)).filter
            (fun j => padicValNat 2 (3 * (x0 + 2 * a * j) + c) = v), f j ≤
            (2 : ℝ) ^ R * (if 1 < lam * (2 : ℝ) ^ v / 3 then
              (s / (2 : ℝ) ^ v) * C3 ^ (r - 1)
            else
              (s / (2 : ℝ) ^ v) * (C3 ^ r * (μ * 3 / (2 : ℝ) ^ v) ^ θ)) := fun v hv => by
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
          have hval : ∀ q ∈ Finset.range (2 ^ (R - v)),
              f (g q) = s * (if syrValSumP 3 c (yv + 2 * (3 * a) * q) K ≤ R - v then
                s ^ rthDescTruncTau 3 c (yv + 2 * (3 * a) * q) (r - 1) 1 K else 0) := fun q hq => by
            have hm := hg_map q (Finset.mem_range.mp hq)
            have hiff : v + syrValSumP 3 c (yv + 2 * (3 * a) * q) K ≤ R ↔
                syrValSumP 3 c (yv + 2 * (3 * a) * q) K ≤ R - v := by omega
            have htau : rthDescTruncTau 3 c (x0 + 2 * a * g q) r lam (K + 1) =
                1 + rthDescTruncTau 3 c (yv + 2 * (3 * a) * q) (r - 1) 1 K := by
              unfold rthDescTruncTau
              simp only [hr0, ↓reduceIte, rthDescStep, hm.2.1, hm.2.2,
                show 1 < lam * (2 : ℝ) ^ v / ((3 : ℕ) : ℝ) by simpa [lam'] using hrec]
              by_cases hr_eq1 : r = 1
              · subst hr_eq1; simp
              · simp only [hr_eq1, show r - 1 ≠ 0 by omega, ↓reduceIte]
                cases rthDescStep 3 c (yv + 2 * (3 * a) * q) (r - 1) 1 K <;> simp <;> omega
            dsimp [f]; simp only [syrValSumP, hm.2.1, hm.2.2, hiff, htau]
            split_ifs
            · rw [pow_add, pow_one]
            · ring
          rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
          have hih_q := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
            (ih (R := R - v) (x0 := yv) (a := 3 * a) (r := r - 1) (lam := 1)
              hyv_odd (by rw [Nat.mul_mod, ha]) one_pos le_rfl)
          rw [Real.one_rpow, mul_one] at hih_q
          calc s * _ ≤ s * (C3 ^ (r - 1) * (2 : ℝ) ^ (R - v)) :=
                mul_le_mul_of_nonneg_left hih_q (by linarith)
            _ = (2 : ℝ) ^ R * ((s / (2 : ℝ) ^ v) * C3 ^ (r - 1)) := by
                rw [h2R]; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
        · push Not at hrec; simp only [not_lt.mpr hrec, ↓reduceIte]
          have hval : ∀ q ∈ Finset.range (2 ^ (R - v)),
              f (g q) = s * (if syrValSumP 3 c (yv + 2 * (3 * a) * q) K ≤ R - v then
                s ^ rthDescTruncTau 3 c (yv + 2 * (3 * a) * q) r lam' K else 0) := fun q hq => by
            have hm := hg_map q (Finset.mem_range.mp hq)
            have hiff : v + syrValSumP 3 c (yv + 2 * (3 * a) * q) K ≤ R ↔
                syrValSumP 3 c (yv + 2 * (3 * a) * q) K ≤ R - v := by omega
            have htau : rthDescTruncTau 3 c (x0 + 2 * a * g q) r lam (K + 1) =
                1 + rthDescTruncTau 3 c (yv + 2 * (3 * a) * q) r lam' K := by
              unfold rthDescTruncTau
              simp only [hr0, ↓reduceIte, rthDescStep, hm.2.1, hm.2.2,
                show ¬ (1 < lam * (2 : ℝ) ^ v / ((3 : ℕ) : ℝ)) by simpa [lam'] using hrec]
              cases rthDescStep 3 c (yv + 2 * (3 * a) * q) r lam' K <;> simp <;> omega
            dsimp [f]; simp only [syrValSumP, hm.2.1, hm.2.2, hiff, htau]
            split_ifs
            · rw [pow_add, pow_one]
            · ring
          rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
          have hih_q := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
            (ih (R := R - v) (x0 := yv) (a := 3 * a) (r := r) (lam := lam')
              hyv_odd (by rw [Nat.mul_mod, ha]) hlam'_pos hrec)
          have hinv_eq : lam' ^ (-θ) = (μ * 3 / (2 : ℝ) ^ v) ^ θ := by
            have he : 1 / lam' = μ * 3 / (2 : ℝ) ^ v := by
              dsimp [lam', μ]; field_simp [hlam0.ne', (by positivity : (2 : ℝ) ^ v ≠ 0)]
            rw [← he, one_div, Real.inv_rpow hlam'_pos.le, ← Real.rpow_neg hlam'_pos.le]
          rw [hinv_eq] at hih_q
          calc s * _ ≤ s * (C3 ^ r * (μ * 3 / (2 : ℝ) ^ v) ^ θ * (2 : ℝ) ^ (R - v)) :=
                mul_le_mul_of_nonneg_left hih_q (by linarith)
            _ = (2 : ℝ) ^ R * ((s / (2 : ℝ) ^ v) * (C3 ^ r * (μ * 3 / (2 : ℝ) ^ v) ^ θ)) := by
                rw [h2R]; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
      have hstep_stay : ∑ v ∈ Finset.Icc 1 (ks - 1),
          (s / (2 : ℝ) ^ v) * (C3 ^ r * (μ * 3 / (2 : ℝ) ^ v) ^ θ) =
          C3 ^ r * μ ^ θ - C3 ^ r * (2 * r0 / 3) ^ θ * (1 / (2 : ℝ) ^ (ks - 1)) := by
        have heq : ∀ v ∈ Finset.Icc 1 (ks - 1),
            (s / (2 : ℝ) ^ v) * (C3 ^ r * (μ * 3 / (2 : ℝ) ^ v) ^ θ) =
              C3 ^ r * s * μ ^ θ * ((1 / (2 : ℝ) ^ v) * ((3 : ℝ) / (2 : ℝ) ^ v) ^ θ) := fun v _ => by
          rw [show μ * 3 / (2 : ℝ) ^ v = μ * (3 / (2 : ℝ) ^ v) by ring,
            Real.mul_rpow (by linarith) (by positivity)]; ring
        rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
        have hfid := finite_phiUp_sum_id (p := 3) (θ := θ) (ks - 1) hθ.1
        rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num] at hfid
        rw [hfid]
        have h1 : C3 ^ r * s * μ ^ θ * (phiUp 3 θ * (1 - (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ)))) =
            C3 ^ r * (μ ^ θ - μ ^ θ * (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ))) := by
          calc _ = C3 ^ r * (s * phiUp 3 θ) * μ ^ θ * (1 - (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ))) := by ring
            _ = _ := by rw [hs_phi, mul_one]; ring
        have htid := step_tail_rpow_id (p := 3) (θ := θ) (r := μ) (by decide) hμ_ge1
        rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num] at htid
        rw [h1, htid]; ring
      have hC3_pow_split : C3 ^ r = C3 ^ (r - 1) * C3 := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      have hC3_tail : C3 * (2 * r0 / 3) ^ θ = s * (2 * r0) ^ θ := by
        change ((2 : ℝ) ^ (1 + theta1P 3 s) - 1) * (2 * r0 / 3) ^ θ = s * (2 * r0) ^ θ
        rw [hC3_eq, mul_assoc, ← Real.mul_rpow (by norm_num) (by linarith [hk.2.2.1])]
        congr 1; congr 1; ring
      have hsum_step_le : ∑ v ∈ Finset.Icc 1 R,
          (if 1 < lam * (2 : ℝ) ^ v / 3 then (s / (2 : ℝ) ^ v) * C3 ^ (r - 1)
           else (s / (2 : ℝ) ^ v) * (C3 ^ r * (μ * 3 / (2 : ℝ) ^ v) ^ θ)) ≤ C3 ^ r * μ ^ θ := by
        have hpos_term : ∀ v : ℕ, 0 ≤ (if 1 < lam * (2 : ℝ) ^ v / 3 then (s / (2 : ℝ) ^ v) * C3 ^ (r - 1)
            else (s / (2 : ℝ) ^ v) * (C3 ^ r * (μ * 3 / (2 : ℝ) ^ v) ^ θ)) := fun v => by
          split_ifs <;> positivity
        have hsub_u : Finset.Icc 1 R ⊆ Finset.Icc 1 (max R ks) :=
          Finset.Icc_subset_Icc_right (le_max_left R ks)
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun v _ _ => hpos_term v) ?_
        set N := max R ks
        have hsp_ks : Finset.Icc 1 N = Finset.Icc 1 (ks - 1) ∪ Finset.Icc ks N := by
          ext v; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [hsp_ks, Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
          simp only [Finset.mem_Icc] at h1 h2; omega)]
        have hleft_eq : ∑ v ∈ Finset.Icc 1 (ks - 1),
            (if 1 < lam * (2 : ℝ) ^ v / 3 then (s / (2 : ℝ) ^ v) * C3 ^ (r - 1)
             else (s / (2 : ℝ) ^ v) * (C3 ^ r * (μ * 3 / (2 : ℝ) ^ v) ^ θ)) =
            C3 ^ r * μ ^ θ - C3 ^ r * (2 * r0 / 3) ^ θ * (1 / (2 : ℝ) ^ (ks - 1)) := by
          rw [← hstep_stay]; refine Finset.sum_congr rfl fun v hv => ?_
          have hgt := hk.2.2.2 v (Finset.mem_Icc.mp hv).1 (by have := (Finset.mem_Icc.mp hv).2; omega)
          have hnot : ¬ (1 < lam * (2 : ℝ) ^ v / 3) := by
            intro hlt
            have h1 := mul_lt_mul_of_pos_right hlt (by positivity : 0 < μ * 3 / (2 : ℝ) ^ v)
            have hprod : (lam * (2 : ℝ) ^ v / 3) * (μ * 3 / (2 : ℝ) ^ v) = 1 := by
              dsimp [μ]; field_simp [hlam0.ne', (by positivity : (2 : ℝ) ^ v ≠ 0)]
            rw [one_mul, hprod] at h1; linarith
          simp only [hnot, ↓reduceIte]
        rw [hleft_eq]
        by_cases hr0_lt1 : r0 < 1
        · have hright_eq : ∑ v ∈ Finset.Icc ks N,
              (if 1 < lam * (2 : ℝ) ^ v / 3 then (s / (2 : ℝ) ^ v) * C3 ^ (r - 1)
               else (s / (2 : ℝ) ^ v) * (C3 ^ r * (μ * 3 / (2 : ℝ) ^ v) ^ θ)) =
              s * C3 ^ (r - 1) * ∑ v ∈ Finset.Icc ks N, 1 / (2 : ℝ) ^ v := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
            have hvk := (Finset.mem_Icc.mp hv).1
            have hμ'_lt1 : μ * 3 / (2 : ℝ) ^ v < 1 := lt_of_le_of_lt
              (div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_right₀ (by norm_num) hvk)) hr0_lt1
            have hlam'_gt1 : 1 < lam * (2 : ℝ) ^ v / 3 := by
              have hprod : (lam * (2 : ℝ) ^ v / 3) * (μ * 3 / (2 : ℝ) ^ v) = 1 := by
                dsimp [μ]; field_simp [hlam0.ne', (by positivity : (2 : ℝ) ^ v ≠ 0)]
              have hpos : 0 < μ * 3 / (2 : ℝ) ^ v := by positivity
              nlinarith
            simp only [hlam'_gt1, ↓reduceIte]; ring
          have hgs : ∑ v ∈ Finset.Icc ks N, (1 : ℝ) / (2 : ℝ) ^ v ≤ 1 / (2 : ℝ) ^ (ks - 1) := by
            have hg := geom_half_tail_sum (a := ks - 1) (R := N) (by omega)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ ks)] at hg
            linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ N by positivity]
          rw [hright_eq]
          have h2r0_ge1 : 1 ≤ (2 * r0) ^ θ := Real.one_le_rpow (by linarith [hk.2.2.1]) hθ0
          have hsub_ge : s * C3 ^ (r - 1) * (1 / (2 : ℝ) ^ (ks - 1)) ≤
              C3 ^ r * (2 * r0 / 3) ^ θ * (1 / (2 : ℝ) ^ (ks - 1)) := by
            rw [hC3_pow_split, mul_assoc (C3 ^ (r - 1)), hC3_tail]
            have h1 : s ≤ s * (2 * r0) ^ θ := le_mul_of_one_le_right (by linarith) h2r0_ge1
            calc s * C3 ^ (r - 1) * (1 / (2 : ℝ) ^ (ks - 1))
                = C3 ^ (r - 1) * s * (1 / (2 : ℝ) ^ (ks - 1)) := by ring
              _ ≤ C3 ^ (r - 1) * (s * (2 * r0) ^ θ) * (1 / (2 : ℝ) ^ (ks - 1)) := by
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
                    (by positivity)
          calc C3 ^ r * μ ^ θ - C3 ^ r * (2 * r0 / 3) ^ θ * (1 / (2 : ℝ) ^ (ks - 1)) +
                s * C3 ^ (r - 1) * ∑ v ∈ Finset.Icc ks N, 1 / (2 : ℝ) ^ v
              ≤ C3 ^ r * μ ^ θ - C3 ^ r * (2 * r0 / 3) ^ θ * (1 / (2 : ℝ) ^ (ks - 1)) +
                s * C3 ^ (r - 1) * (1 / (2 : ℝ) ^ (ks - 1)) := by
                  nlinarith [show (0 : ℝ) ≤ s * C3 ^ (r - 1) by positivity]
            _ ≤ C3 ^ r * μ ^ θ := by linarith
        · have hr0_eq1 : r0 = 1 := le_antisymm hk.2.1 (not_lt.mp hr0_lt1)
          have hsp2 : Finset.Icc ks N = insert ks (Finset.Icc (ks + 1) N) := by
            ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp2, Finset.sum_insert (by simp)]
          have hhead : (if 1 < lam * (2 : ℝ) ^ ks / 3 then (s / (2 : ℝ) ^ ks) * C3 ^ (r - 1)
              else (s / (2 : ℝ) ^ ks) * (C3 ^ r * (μ * 3 / (2 : ℝ) ^ ks) ^ θ)) =
              (s / (2 : ℝ) ^ ks) * C3 ^ r := by
            have hprod : (lam * (2 : ℝ) ^ ks / 3) * r0 = 1 := by
              dsimp [r0, μ]; field_simp [hlam0.ne', (by positivity : (2 : ℝ) ^ ks ≠ 0)]
            rw [hr0_eq1, mul_one] at hprod
            simp [hprod, show μ * 3 / (2 : ℝ) ^ ks = 1 from hr0_eq1]
          have htail : ∑ v ∈ Finset.Icc (ks + 1) N,
              (if 1 < lam * (2 : ℝ) ^ v / 3 then (s / (2 : ℝ) ^ v) * C3 ^ (r - 1)
               else (s / (2 : ℝ) ^ v) * (C3 ^ r * (μ * 3 / (2 : ℝ) ^ v) ^ θ)) ≤
              (s / (2 : ℝ) ^ ks) * C3 ^ (r - 1) := by
            have heq : ∑ v ∈ Finset.Icc (ks + 1) N,
                (if 1 < lam * (2 : ℝ) ^ v / 3 then (s / (2 : ℝ) ^ v) * C3 ^ (r - 1)
                 else (s / (2 : ℝ) ^ v) * (C3 ^ r * (μ * 3 / (2 : ℝ) ^ v) ^ θ)) =
                s * C3 ^ (r - 1) * ∑ v ∈ Finset.Icc (ks + 1) N, 1 / (2 : ℝ) ^ v := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
              have hv_gt : ks < v := by have := (Finset.mem_Icc.mp hv).1; omega
              have h2lt : (2 : ℝ) ^ ks < (2 : ℝ) ^ v := pow_lt_pow_right₀ (by norm_num) hv_gt
              have hlam_ks : lam * (2 : ℝ) ^ ks / 3 = 1 := by
                have hprod : (lam * (2 : ℝ) ^ ks / 3) * r0 = 1 := by
                  dsimp [r0, μ]; field_simp [hlam0.ne', (by positivity : (2 : ℝ) ^ ks ≠ 0)]
                rwa [hr0_eq1, mul_one] at hprod
              have hgt : 1 < lam * (2 : ℝ) ^ v / 3 := by
                rw [← hlam_ks]; exact div_lt_div_of_pos_right
                  (mul_lt_mul_of_pos_left h2lt hlam0) (by norm_num)
              simp only [hgt, ↓reduceIte]; ring
            rw [heq]
            have hgs := geom_half_tail_sum (a := ks) (R := N) (le_max_right R ks)
            rw [hgs]
            have hle_t : 1 / (2 : ℝ) ^ ks - 1 / (2 : ℝ) ^ N ≤ 1 / (2 : ℝ) ^ ks := by
              linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ N by positivity]
            calc s * C3 ^ (r - 1) * (1 / (2 : ℝ) ^ ks - 1 / (2 : ℝ) ^ N)
                ≤ s * C3 ^ (r - 1) * (1 / (2 : ℝ) ^ ks) :=
                  mul_le_mul_of_nonneg_left hle_t (by positivity)
              _ = s / (2 : ℝ) ^ ks * C3 ^ (r - 1) := by ring
          have h2ks : (2 : ℝ) ^ ks = 2 * (2 : ℝ) ^ (ks - 1) := by
            conv_lhs => rw [show ks = (ks - 1) + 1 by omega, pow_succ']
          have hcancel : (s / (2 : ℝ) ^ ks) * C3 ^ r + (s / (2 : ℝ) ^ ks) * C3 ^ (r - 1) =
              C3 ^ r * (2 * r0 / 3) ^ θ * (1 / (2 : ℝ) ^ (ks - 1)) := by
            rw [hC3_pow_split, mul_assoc (C3 ^ (r - 1)), hC3_tail, hr0_eq1, mul_one, h2ks]
            have hC3p1 : C3 + 1 = 2 * (2 : ℝ) ^ θ := by
              dsimp [C3]; rw [sub_add_cancel, Real.rpow_add (by norm_num), Real.rpow_one]
            calc (s / (2 * (2 : ℝ) ^ (ks - 1))) * (C3 ^ (r - 1) * C3) +
                  (s / (2 * (2 : ℝ) ^ (ks - 1))) * C3 ^ (r - 1)
                = C3 ^ (r - 1) * (s * (C3 + 1) / (2 * (2 : ℝ) ^ (ks - 1))) := by ring
              _ = C3 ^ (r - 1) * (s * (2 * (2 : ℝ) ^ θ) / (2 * (2 : ℝ) ^ (ks - 1))) := by rw [hC3p1]
              _ = _ := by field_simp [(by positivity : (2 : ℝ) ^ (ks - 1) ≠ 0)]
          linarith
      unfold cylDescRthTruncGF
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R),
        cylinder_step_sum_split (p := 3) (by decide) hc hx0 f, hov_zero, add_zero]
      have hs1_bd := Finset.sum_le_sum hfib_rec_or_stay
      rw [← Finset.mul_sum] at hs1_bd
      rw [← hμ_eq]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]

end PostTaoBridge.OddCWienerHopfMultiLadderP3GF

/- APAF Bioinformatics | OddCWienerHopfMultiLadderP3GF.lean | Approved | 2026-12-28 -/
