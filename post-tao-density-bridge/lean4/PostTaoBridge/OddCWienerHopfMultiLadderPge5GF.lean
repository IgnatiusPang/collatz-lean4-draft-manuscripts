/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PostTaoBridge.OddCWienerHopfMultiLadderBase

/-!
# All Odd `p ≥ 5` Multi-Record Ascending Super-Unit Generating Function (`PT #321`)

Builds on `OddCWienerHopfMultiLadderBase`:
- `p5_s_star_gt_fifty_fortyninths` (`phiUp 5 (-1 / 5) < 49 / 50`);
- `p_ge5_cyl_asc_rth_trunc_superunit_gf` (`S_K ≤ R`, valid for all `K, R : ℕ`, `r : ℕ`, `lam ≥ 1`);
- `p_ge5_cyl_asc_rth_superunit_gf` (zero-overflow indicator GF under `p^K ≤ lam * 2^R`).

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfMultiLadderPge5GF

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

/-! ## 4. All Odd `p ≥ 5` Multi-Record Ascending Super-Unit GF & `p = 5` Certificate -/

/-- Indicator multi-record ascending GF `E_cyl[s^(tau_+^(r)) * 1_{tau_+^(r) ≤ K}]`. -/
noncomputable def cylAscRthGF (p c K R x0 a r : ℕ) (lam s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (2 ^ R),
    let τ := rthAscStep p c (x0 + 2 * a * j) r lam K
    if 1 ≤ τ then s ^ τ else 0) / (2 : ℝ) ^ R

/-- Truncated multi-record ascending GF `E_cyl[s^(tau_+^(r) ∧ K) * 1_{S_K ≤ R}]`. -/
noncomputable def cylAscRthTruncGF (p c K R x0 a r : ℕ) (lam s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (2 ^ R),
    if syrValSumP p c (x0 + 2 * a * j) K ≤ R then
      s ^ rthAscTruncTau p c (x0 + 2 * a * j) r lam K
    else 0) / (2 : ℝ) ^ R

/-- Exact rational certificate `50 / 49 < sStarP 5` from `phiUp 5 (-1 / 5) < 49 / 50`. -/
theorem p5_s_star_gt_fifty_fortyninths :
    phiUp 5 (-1 / 5 : ℝ) < 49 / 50 ∧ (50 : ℝ) / 49 < sStarP 5 := by
  have h5_lt : (5 : ℝ) ^ (1 / 5 : ℝ) < 138 / 100 := by
    have hp := Real.rpow_lt_rpow (by positivity) (by norm_num : (5 : ℝ) < (138 / 100 : ℝ) ^ 5)
      (by norm_num : (0 : ℝ) < 1 / 5)
    rw [← Real.rpow_natCast (138 / 100 : ℝ) 5, ← Real.rpow_mul (by norm_num)] at hp
    norm_num at hp; linarith
  have h80_gt : (2402 / 1000 : ℝ) < (80 : ℝ) ^ (1 / 5 : ℝ) := by
    have hp := Real.rpow_lt_rpow (by positivity) (by norm_num : (2402 / 1000 : ℝ) ^ 5 < 80)
      (by norm_num : (0 : ℝ) < 1 / 5)
    rw [← Real.rpow_natCast (2402 / 1000 : ℝ) 5, ← Real.rpow_mul (by norm_num)] at hp
    norm_num at hp; linarith
  have hprod : (5 : ℝ) ^ (1 / 5 : ℝ) * (2 : ℝ) ^ (4 / 5 : ℝ) = (80 : ℝ) ^ (1 / 5 : ℝ) := by
    have h2 : (2 : ℝ) ^ (4 / 5 : ℝ) = (16 : ℝ) ^ (1 / 5 : ℝ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hden_pos : 0 < (2 : ℝ) ^ (-1 / 5 + 1 : ℝ) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (4 / 5 : ℝ) := by
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 4 / 5)
    norm_num at this ⊢; linarith
  have hphi_lt : phiUp 5 (-1 / 5 : ℝ) < 49 / 50 := by
    unfold phiUp; rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    have h5inv : (5 : ℝ) ^ (-1 / 5 : ℝ) = 1 / (5 : ℝ) ^ (1 / 5 : ℝ) := by
      rw [show (-1 / 5 : ℝ) = -(1 / 5) by norm_num, Real.rpow_neg (by norm_num), one_div]
      norm_num
    rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num, h5inv, show (-1 / 5 + 1 : ℝ) = 4 / 5 by norm_num]
    have h5pos : 0 < (5 : ℝ) ^ (1 / 5 : ℝ) := by positivity
    have hmul : 50 * (1 / (5 : ℝ) ^ (1 / 5 : ℝ)) * (5 : ℝ) ^ (1 / 5 : ℝ) <
        49 * ((2 : ℝ) ^ (4 / 5 : ℝ) - 1) * (5 : ℝ) ^ (1 / 5 : ℝ) := by
      have hl : 50 * (1 / (5 : ℝ) ^ (1 / 5 : ℝ)) * (5 : ℝ) ^ (1 / 5 : ℝ) = 50 := by
        field_simp [h5pos.ne']
      have hr : 49 * ((2 : ℝ) ^ (4 / 5 : ℝ) - 1) * (5 : ℝ) ^ (1 / 5 : ℝ) =
          49 * ((80 : ℝ) ^ (1 / 5 : ℝ) - (5 : ℝ) ^ (1 / 5 : ℝ)) := by rw [← hprod]; ring
      rw [hl, hr]; linarith
    rw [mul_comm (1 / (5 : ℝ) ^ (1 / 5 : ℝ)) 50]
    exact lt_of_mul_lt_mul_right hmul h5pos.le
  have hrho_le := rhoStarP_le_phiUp (p := 5) (θ := -1 / 5) (by decide) (by norm_num)
  have hrho_pos := (thetaStarP_basic (p := 5) (by decide)).2.2.2.2.1
  refine ⟨hphi_lt, ?_⟩
  unfold sStarP; rw [div_lt_div_iff₀ (by norm_num) hrho_pos]; linarith

/-- Shared one-step ascending sum bound for odd `p ≥ 5`. -/
private lemma p_ge5_asc_step_sum_le {p R : ℕ} {s : ℝ}
    (hp5 : 5 ≤ p) (hs1 : 1 ≤ s) (hs : s ≤ sStarP p) :
    ∑ v ∈ Finset.Icc 1 R, (s / (2 : ℝ) ^ v) * ((2 : ℝ) ^ v / (p : ℝ)) ^ (-(theta1P p s)) ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hθ := theta1P_spec (p := p) (by omega) (by linarith) hs
  have hs_phi : s * phiUp p (theta1P p s) = 1 := by
    linarith [(wiener_hopf_symbol_factorisation_id (p := p) (by omega) hθ.1).2.2.mpr hθ.2.2.1]
  have heq : ∀ v ∈ Finset.Icc 1 R,
      (s / (2 : ℝ) ^ v) * ((2 : ℝ) ^ v / (p : ℝ)) ^ (-(theta1P p s)) =
        s * ((1 / (2 : ℝ) ^ v) * ((p : ℝ) / (2 : ℝ) ^ v) ^ (theta1P p s)) := fun v _ => by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]; ring
  rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, finite_phiUp_sum_id R hθ.1]
  have h1 : 0 ≤ (2 : ℝ) ^ (-(theta1P p s + 1) * (R : ℝ)) := by positivity
  have hphi_pos : 0 < phiUp p (theta1P p s) := by
    have : 0 < s * phiUp p (theta1P p s) := by linarith
    exact pos_of_mul_pos_right this (by linarith)
  nlinarith

/-- All odd `p ≥ 5` truncated `r`-fold ascending super-unit GF bound (`S_K ≤ R`, all `K, R`). -/
theorem p_ge5_cyl_asc_rth_trunc_superunit_gf {p c K R x0 a r : ℕ} {lam s : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1)
    (hlam : 1 ≤ lam) (hs1 : 1 ≤ s) (hs : s ≤ sStarP p) :
    cylAscRthTruncGF p c K R x0 a r lam s ≤
      ((p : ℝ) / 2) ^ (-(r : ℝ) * theta1P p s) * lam ^ (-(theta1P p s)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hθ := theta1P_spec (p := p) (by omega) (by linarith) hs
  set α : ℝ := -(theta1P p s)
  have hα_pos : 0 < α := by dsimp [α]; linarith [(hθ.2.2.2.2 hs1 hp5).2]
  set Cp : ℝ := ((p : ℝ) / 2) ^ α
  have hCp_ge1 : 1 ≤ Cp := Real.one_le_rpow (by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    linarith) hα_pos.le
  have hpow_eq : ∀ m : ℕ, Cp ^ m = ((p : ℝ) / 2) ^ (-(m : ℝ) * theta1P p s) := fun m => by
    dsimp [Cp, α]; rw [← Real.rpow_natCast (((p : ℝ) / 2) ^ (-theta1P p s)) m,
      ← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [← hpow_eq r]
  revert R x0 a r lam
  induction K with
  | zero =>
      intro R x0 a r lam _ _ hlam
      unfold cylAscRthTruncGF
      have hsum : ∑ j ∈ Finset.range (2 ^ R),
          (if syrValSumP p c (x0 + 2 * a * j) 0 ≤ R then
            s ^ rthAscTruncTau p c (x0 + 2 * a * j) r lam 0 else 0) ≤ (2 : ℝ) ^ R := by
        calc _ ≤ ∑ _j ∈ Finset.range (2 ^ R), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => by
                unfold rthAscTruncTau; simp only [rthAscStep, ite_self, pow_zero]
                split_ifs <;> norm_num
          _ = (2 : ℝ) ^ R := by simp
      have hdiv := (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ R)).mpr hsum
      have h1 : (1 : ℝ) ≤ Cp ^ r := one_le_pow₀ hCp_ge1
      have h2 : (1 : ℝ) ≤ lam ^ α := Real.one_le_rpow hlam hα_pos.le
      nlinarith
  | succ K ih =>
      intro R x0 a r lam hx0 ha hlam
      by_cases hr0 : r = 0
      · subst hr0; unfold cylAscRthTruncGF
        have hsum : ∑ j ∈ Finset.range (2 ^ R),
            (if syrValSumP p c (x0 + 2 * a * j) (K + 1) ≤ R then
              s ^ rthAscTruncTau p c (x0 + 2 * a * j) 0 lam (K + 1) else 0) ≤ (2 : ℝ) ^ R := by
          calc _ ≤ ∑ _j ∈ Finset.range (2 ^ R), (1 : ℝ) :=
                Finset.sum_le_sum fun j _ => by unfold rthAscTruncTau; simp; split_ifs <;> norm_num
            _ = (2 : ℝ) ^ R := by simp
        have hdiv := (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ R)).mpr hsum
        have h2 : (1 : ℝ) ≤ lam ^ α := Real.one_le_rpow hlam hα_pos.le
        rw [pow_zero, one_mul]; linarith
      have hr1 : 1 ≤ r := by omega
      obtain ⟨hfib, _⟩ := two_adic_step_partition (p := p) (c := c) (x0 := x0) (a := a)
        (R := R) hp hc hx0 ha
      let f : ℕ → ℝ := fun j =>
        if syrValSumP p c (x0 + 2 * a * j) (K + 1) ≤ R then
          s ^ rthAscTruncTau p c (x0 + 2 * a * j) r lam (K + 1)
        else 0
      have hov_zero : ∑ j ∈ (Finset.range (2 ^ R)).filter
          (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)), f j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hv := (Finset.mem_filter.mp hj).2
          have hnot : ¬ syrValSumP p c (x0 + 2 * a * j) (K + 1) ≤ R := by
            simp only [syrValSumP]; omega
          simp [f, hnot]
      have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
          ∑ j ∈ (Finset.range (2 ^ R)).filter
            (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v), f j ≤
            (2 : ℝ) ^ R * Cp ^ r * lam ^ α *
              ((s / (2 : ℝ) ^ v) * ((2 : ℝ) ^ v / (p : ℝ)) ^ α) := fun v hv => by
        obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
        obtain ⟨yv, hyv_odd, g, hg_map, hg_surj⟩ := hfib v hv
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
        have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) := by
          rw [← pow_add, Nat.add_sub_of_le hvR]
        set lam' : ℝ := lam * (2 : ℝ) ^ v / (p : ℝ)
        have hlam'_eq : lam' ^ α = lam ^ α * ((2 : ℝ) ^ v / (p : ℝ)) ^ α := by
          dsimp [lam']; rw [show lam * (2 : ℝ) ^ v / (p : ℝ) = lam * ((2 : ℝ) ^ v / (p : ℝ)) by ring,
            Real.mul_rpow (by linarith) (by positivity)]
        by_cases hrec : lam' < 1
        · have hval : ∀ q ∈ Finset.range (2 ^ (R - v)),
              f (g q) = s * (if syrValSumP p c (yv + 2 * (p * a) * q) K ≤ R - v then
                s ^ rthAscTruncTau p c (yv + 2 * (p * a) * q) (r - 1) 1 K else 0) := fun q hq => by
            have hm := hg_map q (Finset.mem_range.mp hq)
            have hiff : v + syrValSumP p c (yv + 2 * (p * a) * q) K ≤ R ↔
                syrValSumP p c (yv + 2 * (p * a) * q) K ≤ R - v := by omega
            have htau : rthAscTruncTau p c (x0 + 2 * a * g q) r lam (K + 1) =
                1 + rthAscTruncTau p c (yv + 2 * (p * a) * q) (r - 1) 1 K := by
              unfold rthAscTruncTau
              simp only [hr0, ↓reduceIte, rthAscStep, hm.2.1, hm.2.2,
                show lam * (2 : ℝ) ^ v / (p : ℝ) < 1 from hrec]
              by_cases hr_eq1 : r = 1
              · subst hr_eq1; simp
              · simp only [hr_eq1, show r - 1 ≠ 0 by omega, ↓reduceIte]
                cases rthAscStep p c (yv + 2 * (p * a) * q) (r - 1) 1 K <;> simp <;> omega
            dsimp [f]; simp only [syrValSumP, hm.2.1, hm.2.2, hiff, htau]
            split_ifs
            · rw [pow_add, pow_one]
            · ring
          rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
          have hih_q := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
            (ih (R := R - v) (x0 := yv) (a := p * a) (r := r - 1) (lam := 1)
              hyv_odd (by rw [Nat.mul_mod, hp, ha]) le_rfl)
          rw [Real.one_rpow, mul_one] at hih_q
          have h1_le_Cp_lam' : 1 ≤ Cp * lam' ^ α := by
            dsimp [Cp]; rw [← Real.mul_rpow (by positivity) (by dsimp [lam']; positivity)]
            have h2v : (2 : ℝ) ≤ (2 : ℝ) ^ v :=
              le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hv1)
            have hge1 : 1 ≤ ((p : ℝ) / 2) * lam' := by
              dsimp [lam']; field_simp [hp_pos.ne']; nlinarith
            exact Real.one_le_rpow hge1 hα_pos.le
          have hCp_r : Cp ^ (r - 1) ≤ Cp ^ r * lam' ^ α := by
            conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_assoc]
            nlinarith [pow_nonneg (by positivity : 0 ≤ Cp) (r - 1)]
          calc s * _ ≤ s * (Cp ^ (r - 1) * (2 : ℝ) ^ (R - v)) :=
                mul_le_mul_of_nonneg_left hih_q (by linarith)
            _ ≤ s * (Cp ^ r * lam' ^ α * (2 : ℝ) ^ (R - v)) := by
                nlinarith [show (0 : ℝ) ≤ s * (2 : ℝ) ^ (R - v) by positivity]
            _ = (2 : ℝ) ^ R * Cp ^ r * lam ^ α *
                  ((s / (2 : ℝ) ^ v) * ((2 : ℝ) ^ v / (p : ℝ)) ^ α) := by
                rw [hlam'_eq, h2R]; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
        · push Not at hrec
          have hval : ∀ q ∈ Finset.range (2 ^ (R - v)),
              f (g q) = s * (if syrValSumP p c (yv + 2 * (p * a) * q) K ≤ R - v then
                s ^ rthAscTruncTau p c (yv + 2 * (p * a) * q) r lam' K else 0) := fun q hq => by
            have hm := hg_map q (Finset.mem_range.mp hq)
            have hiff : v + syrValSumP p c (yv + 2 * (p * a) * q) K ≤ R ↔
                syrValSumP p c (yv + 2 * (p * a) * q) K ≤ R - v := by omega
            have htau : rthAscTruncTau p c (x0 + 2 * a * g q) r lam (K + 1) =
                1 + rthAscTruncTau p c (yv + 2 * (p * a) * q) r lam' K := by
              unfold rthAscTruncTau
              simp only [hr0, ↓reduceIte, rthAscStep, hm.2.1, hm.2.2,
                show ¬ (lam * (2 : ℝ) ^ v / (p : ℝ) < 1) from not_lt.mpr hrec]
              cases rthAscStep p c (yv + 2 * (p * a) * q) r lam' K <;> simp <;> omega
            dsimp [f]; simp only [syrValSumP, hm.2.1, hm.2.2, hiff, htau]
            split_ifs
            · rw [pow_add, pow_one]
            · ring
          rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
          have hih_q := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
            (ih (R := R - v) (x0 := yv) (a := p * a) (r := r) (lam := lam')
              hyv_odd (by rw [Nat.mul_mod, hp, ha]) hrec)
          calc s * _ ≤ s * (Cp ^ r * lam' ^ α * (2 : ℝ) ^ (R - v)) :=
                mul_le_mul_of_nonneg_left hih_q (by linarith)
            _ = (2 : ℝ) ^ R * Cp ^ r * lam ^ α *
                  ((s / (2 : ℝ) ^ v) * ((2 : ℝ) ^ v / (p : ℝ)) ^ α) := by
                rw [hlam'_eq, h2R]; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
      unfold cylAscRthTruncGF
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R),
        cylinder_step_sum_split hp hc hx0 f, hov_zero, add_zero]
      have hs1_bd := Finset.sum_le_sum hfib_bd
      rw [← Finset.mul_sum] at hs1_bd
      have hst := p_ge5_asc_step_sum_le (R := R) hp5 hs1 hs
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ R * Cp ^ r * lam ^ α by positivity]

/-- Exact zero-overflow indicator `r`-fold ascending super-unit GF bound for all odd `p ≥ 5`
under `p^K ≤ lam * 2^R`. -/
theorem p_ge5_cyl_asc_rth_superunit_gf {p c K R x0 a r : ℕ} {lam s : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1)
    (hr : 1 ≤ r) (hlam : 1 ≤ lam) (hs1 : 1 ≤ s) (hs : s ≤ sStarP p)
    (hcond : (p : ℝ) ^ K ≤ lam * (2 : ℝ) ^ R) :
    cylAscRthGF p c K R x0 a r lam s ≤
      ((p : ℝ) / 2) ^ (-(r : ℝ) * theta1P p s) * lam ^ (-(theta1P p s)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hθ := theta1P_spec (p := p) (by omega) (by linarith) hs
  set α : ℝ := -(theta1P p s)
  have hα_pos : 0 < α := by dsimp [α]; linarith [(hθ.2.2.2.2 hs1 hp5).2]
  set Cp : ℝ := ((p : ℝ) / 2) ^ α
  have hCp_ge1 : 1 ≤ Cp := Real.one_le_rpow (by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    linarith) hα_pos.le
  have hpow_eq : ∀ m : ℕ, Cp ^ m = ((p : ℝ) / 2) ^ (-(m : ℝ) * theta1P p s) := fun m => by
    dsimp [Cp, α]; rw [← Real.rpow_natCast (((p : ℝ) / 2) ^ (-theta1P p s)) m,
      ← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [← hpow_eq r]
  have hind : ∀ (n R x0 a r : ℕ) (lam : ℝ),
      x0 % 2 = 1 → a % 2 = 1 → 1 ≤ r → 1 ≤ lam → (p : ℝ) ^ n ≤ lam * (2 : ℝ) ^ R →
      cylAscRthGF p c n R x0 a r lam s ≤ Cp ^ r * lam ^ α := by
    intro n; induction n with
    | zero =>
        intro R _ _ r lam _ _ _ hlam _; unfold cylAscRthGF
        simp only [rthAscStep, show ¬(1 ≤ 0) by decide, ↓reduceIte, Finset.sum_const_zero, zero_div]
        positivity
    | succ n ih =>
        intro R x0 a r lam hx0 ha hr hlam hcond
        have hr0 : r ≠ 0 := by omega
        obtain ⟨hfib, _⟩ := two_adic_step_partition (p := p) (c := c) (x0 := x0) (a := a)
          (R := R) hp hc hx0 ha
        let f : ℕ → ℝ := fun j =>
          let τ := rthAscStep p c (x0 + 2 * a * j) r lam (n + 1)
          if 1 ≤ τ then s ^ τ else 0
        have hv_geR_zero : ∀ j ∈ Finset.range (2 ^ R),
            R ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c) → f j = 0 := fun j _ hvR => by
          by_contra hne
          have hτ : 1 ≤ rthAscStep p c (x0 + 2 * a * j) r lam (n + 1) := by
            by_contra hlt; dsimp [f] at hne; simp [hlt] at hne
          have h1 : 1 ≤ ascRecFrom p c (x0 + 2 * a * j) lam (n + 1) :=
            le_trans hr ((rthAscStep_pos_iff_le_ascRecFrom (by omega) hr).mp hτ)
          obtain ⟨t, ht1, htn, hlt⟩ := (ascRecFrom_pos_iff (by omega) (n + 1) _ lam).mp h1
          have hodd : (x0 + 2 * a * j) % 2 = 1 := by
            rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
          have hS_ge : R ≤ syrValSumP p c (x0 + 2 * a * j) t := by
            cases R with
            | zero => exact Nat.zero_le _
            | succ R' =>
                exact le_trans (by omega : R' + 1 ≤ R' + t)
                  (valsum_ge_of_first_ge (p := p) (c := c) (R := R') hp hc hodd ht1 hvR)
          have h2_ge : (2 : ℝ) ^ R ≤ (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t :=
            pow_le_pow_right₀ (by norm_num) hS_ge
          have hp_le : (p : ℝ) ^ t ≤ (p : ℝ) ^ (n + 1) :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) htn
          nlinarith
        have hov_zero : ∑ j ∈ (Finset.range (2 ^ R)).filter
            (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)), f j = 0 :=
          Finset.sum_eq_zero fun j hj =>
            hv_geR_zero j (Finset.mem_filter.mp hj).1 (by have := (Finset.mem_filter.mp hj).2; omega)
        have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
            ∑ j ∈ (Finset.range (2 ^ R)).filter
              (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v), f j ≤
              (2 : ℝ) ^ R * Cp ^ r * lam ^ α *
                ((s / (2 : ℝ) ^ v) * ((2 : ℝ) ^ v / (p : ℝ)) ^ α) := fun v hv => by
          obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
          by_cases hv_eq : v = R
          · subst hv_eq
            rw [Finset.sum_eq_zero fun j hj =>
              hv_geR_zero j (Finset.mem_filter.mp hj).1 (by rw [(Finset.mem_filter.mp hj).2])]
            positivity
          obtain ⟨yv, hyv_odd, g, hg_map, hg_surj⟩ := hfib v hv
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
          have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) := by
            rw [← pow_add, Nat.add_sub_of_le hvR]
          set lam' : ℝ := lam * (2 : ℝ) ^ v / (p : ℝ)
          have hlam'_eq : lam' ^ α = lam ^ α * ((2 : ℝ) ^ v / (p : ℝ)) ^ α := by
            dsimp [lam']; rw [show lam * (2 : ℝ) ^ v / (p : ℝ) = lam * ((2 : ℝ) ^ v / (p : ℝ)) by ring,
              Real.mul_rpow (by linarith) (by positivity)]
          have hcond_step : (p : ℝ) ^ n ≤ lam' * (2 : ℝ) ^ (R - v) := by
            dsimp [lam']; rw [div_mul_eq_mul_div, mul_assoc, ← h2R, le_div_iff₀ hp_pos]
            rw [pow_succ'] at hcond; linarith
          by_cases hrec : lam' < 1
          · by_cases hr1 : r = 1
            · subst hr1
              have hval : ∀ q ∈ Finset.range (2 ^ (R - v)), f (g q) = s := fun q hq => by
                have hm := hg_map q (Finset.mem_range.mp hq)
                dsimp [f]; simp [rthAscStep, hm.2.1,
                  show lam * (2 : ℝ) ^ v / (p : ℝ) < 1 from hrec]
              rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat, pow_one]
              have h1_le_Cp_lam' : 1 ≤ Cp * lam' ^ α := by
                dsimp [Cp]; rw [← Real.mul_rpow (by positivity) (by dsimp [lam']; positivity)]
                have h2v : (2 : ℝ) ≤ (2 : ℝ) ^ v :=
                  le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hv1)
                exact Real.one_le_rpow (by dsimp [lam']; field_simp [hp_pos.ne']; nlinarith) hα_pos.le
              calc (2 : ℝ) ^ (R - v) * s
                  ≤ (2 : ℝ) ^ (R - v) * s * (Cp * lam' ^ α) := by
                    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (R - v) * s by positivity]
                _ = (2 : ℝ) ^ R * Cp * lam ^ α *
                      ((s / (2 : ℝ) ^ v) * ((2 : ℝ) ^ v / (p : ℝ)) ^ α) := by
                    rw [hlam'_eq, h2R]; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
            · have hval : ∀ q ∈ Finset.range (2 ^ (R - v)),
                  f (g q) = s * (let τ := rthAscStep p c (yv + 2 * (p * a) * q) (r - 1) 1 n
                    if 1 ≤ τ then s ^ τ else 0) := fun q hq => by
                have hm := hg_map q (Finset.mem_range.mp hq)
                dsimp [f]; simp only [rthAscStep, hr0, hr1, hm.2.1, hm.2.2,
                  show lam * (2 : ℝ) ^ v / (p : ℝ) < 1 from hrec, ↓reduceIte]
                cases rthAscStep p c (yv + 2 * (p * a) * q) (r - 1) 1 n <;> simp [pow_succ']
              rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
              have hih_q := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
                (ih (R - v) yv (p * a) (r - 1) 1 hyv_odd (by rw [Nat.mul_mod, hp, ha])
                  (by omega) le_rfl (by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (R - v) by positivity]))
              rw [Real.one_rpow, mul_one] at hih_q
              have h1_le_Cp_lam' : 1 ≤ Cp * lam' ^ α := by
                dsimp [Cp]; rw [← Real.mul_rpow (by positivity) (by dsimp [lam']; positivity)]
                have h2v : (2 : ℝ) ≤ (2 : ℝ) ^ v :=
                  le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hv1)
                exact Real.one_le_rpow (by dsimp [lam']; field_simp [hp_pos.ne']; nlinarith) hα_pos.le
              have hCp_r : Cp ^ (r - 1) ≤ Cp ^ r * lam' ^ α := by
                conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_assoc]
                nlinarith [pow_nonneg (by positivity : 0 ≤ Cp) (r - 1)]
              calc s * _ ≤ s * (Cp ^ (r - 1) * (2 : ℝ) ^ (R - v)) :=
                    mul_le_mul_of_nonneg_left hih_q (by linarith)
                _ ≤ s * (Cp ^ r * lam' ^ α * (2 : ℝ) ^ (R - v)) := by
                    nlinarith [show (0 : ℝ) ≤ s * (2 : ℝ) ^ (R - v) by positivity]
                _ = (2 : ℝ) ^ R * Cp ^ r * lam ^ α *
                      ((s / (2 : ℝ) ^ v) * ((2 : ℝ) ^ v / (p : ℝ)) ^ α) := by
                    rw [hlam'_eq, h2R]; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
          · push Not at hrec
            have hval : ∀ q ∈ Finset.range (2 ^ (R - v)),
                f (g q) = s * (let τ := rthAscStep p c (yv + 2 * (p * a) * q) r lam' n
                  if 1 ≤ τ then s ^ τ else 0) := fun q hq => by
              have hm := hg_map q (Finset.mem_range.mp hq)
              dsimp [f]; simp only [rthAscStep, hr0, hm.2.1, hm.2.2,
                show ¬ (lam * (2 : ℝ) ^ v / (p : ℝ) < 1) from not_lt.mpr hrec, ↓reduceIte]
              cases rthAscStep p c (yv + 2 * (p * a) * q) r lam' n <;> simp [pow_succ']
            rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
            have hih_q := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
              (ih (R - v) yv (p * a) r lam' hyv_odd (by rw [Nat.mul_mod, hp, ha])
                hr hrec hcond_step)
            calc s * _ ≤ s * (Cp ^ r * lam' ^ α * (2 : ℝ) ^ (R - v)) :=
                  mul_le_mul_of_nonneg_left hih_q (by linarith)
              _ = (2 : ℝ) ^ R * Cp ^ r * lam ^ α *
                    ((s / (2 : ℝ) ^ v) * ((2 : ℝ) ^ v / (p : ℝ)) ^ α) := by
                  rw [hlam'_eq, h2R]; field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]
        unfold cylAscRthGF
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R),
          cylinder_step_sum_split hp hc hx0 f, hov_zero, add_zero]
        have hs1_bd := Finset.sum_le_sum hfib_bd
        rw [← Finset.mul_sum] at hs1_bd
        have hst := p_ge5_asc_step_sum_le (R := R) hp5 hs1 hs
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ R * Cp ^ r * lam ^ α by positivity]
  exact hind K R x0 a r lam hx0 ha hr hlam hcond

end PostTaoBridge.OddCWienerHopfMultiLadderPge5GF

/- APAF Bioinformatics | OddCWienerHopfMultiLadderPge5GF.lean | Approved | 2026-12-28 -/
