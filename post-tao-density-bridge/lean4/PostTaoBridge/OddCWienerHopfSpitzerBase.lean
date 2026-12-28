/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import PostTaoBridge.OddCWienerHopfPge5Renewal

/-!
# Branching Singularity `s_*(p)` & Joint Generating Functions (`PT #320` Base)

Foundational module for `OddCWienerHopfSpitzerCouplingCore` (`PT #320`):

1. **Reusable helpers** `kLo_one_spec` and `finite_phiUp_sum_id`.
2. **Exact branching singularity** `thetaStarP p`, `rhoStarP p = phiUp p (thetaStarP p)`,
   and `sStarP p = 1 / rhoStarP p > 1` for all odd `p ≥ 3`:
   - `2^(thetaStarP p + 1) = log p / log (p / 2)`, global minimum of `phiUp p` on `(-1, ∞)`;
   - sign dichotomy `thetaStarP 3 > 0` vs `thetaStarP p < 0` for all `p ≥ 5`;
   - exact rational certificate `rhoStarP 3 < 18 / 19` and `19 / 18 < sStarP 3` from
     `228^2 * 3 = 155952 < 156025 = 395^2` (gap `73`);
   - analytic continuation of the two real roots `theta1P p s < thetaStarP p < theta2P p s`
     of `hChar p s θ = 0` on `s ∈ (0, sStarP p)` and double root at `s = sStarP p`.
3. **Exact memoryless `Geom_0(1/2)` excess MGF & finite-depth truncation identity**:
   `truncGeom0Mgf β D = (1 + (1 - 2^(-β)) * 2^(-(β + 1) * D)) / (2 - 2^(-β))`
   for all `-1 < β` and `D : ℕ`, plus infinite `tsum` `1 / (2 - 2^(-β))`.
4. **Exact joint `(tau_-, w_{tau_-})` generating-function factorisation** on the
   `Geom_1(1/2)` walk (`jointTauOvershootGF p s β = tauGFInf p s / (2 - 2^(-β))`) with
   two-sided sub-unit sandwich for `s ∈ (0, 1)`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfSpitzerBase

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfCramerSharpening

lemma kLo_one_spec {p : ℕ} {r : ℝ} (hp3 : 3 ≤ p) (hr : 1 ≤ r) :
    let ks := kLo p r 1
    2 ≤ ks ∧ r * (p : ℝ) / (2 : ℝ) ^ ks ≤ 1 ∧ 1 / 2 < r * (p : ℝ) / (2 : ℝ) ^ ks ∧
    (∀ v : ℕ, 1 ≤ v → v < ks → 1 < r * (p : ℝ) / (2 : ℝ) ^ v) := by
  by_cases hgt : 1 < r
  · have hsp := kLo_spec hp3 one_pos hgt
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, fun v hv1 hvm => hsp.2.2.2.1 v hv1 hvm⟩
  · have heq : r = 1 := le_antisymm (not_lt.mp hgt) hr; subst heq
    have hex : ∃ v : ℕ, 1 ≤ v ∧ 1 * ((p : ℕ) : ℝ) / (2 : ℝ) ^ v ≤ 1 := by
      obtain ⟨n, hn⟩ := exists_nat_gt (p : ℝ)
      refine ⟨n + 1, by omega, (div_le_one (by positivity)).mpr ?_⟩
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        exact_mod_cast (Nat.lt_pow_self (n := n + 1) (a := 2) (by decide)).le
      push_cast at h2 ⊢; linarith
    have hk_eq : kLo p 1 1 = Nat.find hex := by unfold kLo; simp only [hex, ↓reduceDIte]
    have ⟨_, hk_le⟩ := Nat.find_spec hex
    have hk2 : 2 ≤ kLo p 1 1 := by
      rw [hk_eq]; by_contra hlt
      rw [show Nat.find hex = 1 by omega] at hk_le; norm_num at hk_le
      linarith [show (3 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp3]
    have hmin : ∀ v : ℕ, 1 ≤ v → v < kLo p 1 1 → 1 < 1 * (p : ℝ) / (2 : ℝ) ^ v := fun v hv1 hvm => by
      by_contra hle; push Not at hle
      exact Nat.find_min hex (by rw [← hk_eq]; exact hvm) ⟨hv1, by simpa using hle⟩
    have hgt_half : 1 / 2 < 1 * (p : ℝ) / (2 : ℝ) ^ kLo p 1 1 := by
      have hp1 := hmin (kLo p 1 1 - 1) (by omega) (by omega)
      have h2k : (2 : ℝ) ^ kLo p 1 1 = 2 * (2 : ℝ) ^ (kLo p 1 1 - 1) := by
        conv_lhs => rw [show kLo p 1 1 = (kLo p 1 1 - 1) + 1 by omega, pow_succ']
      rw [h2k]; linarith [show 1 * (p : ℝ) / (2 * (2 : ℝ) ^ (kLo p 1 1 - 1)) =
        (1 * (p : ℝ) / (2 : ℝ) ^ (kLo p 1 1 - 1)) / 2 by ring]
    exact ⟨hk2, hk_eq ▸ hk_le, hgt_half, hmin⟩

/-- Exact finite geometric partial sum identity for `phiUp p θ` (`θ > -1`). -/
lemma finite_phiUp_sum_id {p : ℕ} {θ : ℝ} (n : ℕ) (hθ : -1 < θ) :
    ∑ v ∈ Finset.Icc 1 n, (1 / (2 : ℝ) ^ v) * ((p : ℝ) / (2 : ℝ) ^ v) ^ θ =
      phiUp p θ * (1 - (2 : ℝ) ^ (-(θ + 1) * (n : ℝ))) := by
  have hden_pos : 0 < (2 : ℝ) ^ (θ + 1) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (θ + 1) := by
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : (0 : ℝ) < θ + 1)
    linarith
  have htel : ∑ v ∈ Finset.Icc 1 n,
      ((2 : ℝ) ^ (θ + 1) - 1) * (2 : ℝ) ^ (-(θ + 1) * (v : ℝ)) =
      1 - (2 : ℝ) ^ (-(θ + 1) * (n : ℝ)) := by
    induction n with
    | zero => simp
    | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, sub_mul, one_mul,
          ← Real.rpow_add (by norm_num),
          show (θ + 1) + -(θ + 1) * ((k + 1 : ℕ) : ℝ) = -(θ + 1) * (k : ℝ) by push_cast; ring]
        ring
  have hterm : ∀ v ∈ Finset.Icc 1 n,
      (1 / (2 : ℝ) ^ v) * ((p : ℝ) / (2 : ℝ) ^ v) ^ θ =
        phiUp p θ * (((2 : ℝ) ^ (θ + 1) - 1) * (2 : ℝ) ^ (-(θ + 1) * (v : ℝ))) := fun v _ => by
    have hpow : (1 / (2 : ℝ) ^ v) * ((p : ℝ) / (2 : ℝ) ^ v) ^ θ =
        (p : ℝ) ^ θ * (2 : ℝ) ^ (-(θ + 1) * (v : ℝ)) := by
      rw [Real.div_rpow (Nat.cast_nonneg p) (by positivity),
        ← Real.rpow_natCast (2 : ℝ) v, ← Real.rpow_mul (by norm_num),
        one_div, div_eq_mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num)]
      calc (2 : ℝ) ^ (-(v : ℝ)) * ((p : ℝ) ^ θ * (2 : ℝ) ^ (-((v : ℝ) * θ)))
          = (p : ℝ) ^ θ * ((2 : ℝ) ^ (-(v : ℝ)) * (2 : ℝ) ^ (-((v : ℝ) * θ))) := by ring
        _ = (p : ℝ) ^ θ * (2 : ℝ) ^ (-(θ + 1) * (v : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; congr 1; ring
    rw [hpow]; unfold phiUp; field_simp [hden_pos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, htel]

/-! ## 2. Branching Singularity `thetaStarP`, `rhoStarP`, `sStarP` & Root Continuation -/

/-- Unique minimiser `θ_*(p) = log_2(log p / log (p / 2)) - 1` of `phiUp p` on `(-1, ∞)`. -/
noncomputable def thetaStarP (p : ℕ) : ℝ :=
  Real.log (Real.log (p : ℝ) / Real.log ((p : ℝ) / 2)) / Real.log 2 - 1

/-- Exact minimum `ρ_*(p) = phiUp p (thetaStarP p) ∈ (0, 1)`. -/
noncomputable def rhoStarP (p : ℕ) : ℝ := phiUp p (thetaStarP p)

/-- Exact branching singularity `s_*(p) = 1 / ρ_*(p) > 1`. -/
noncomputable def sStarP (p : ℕ) : ℝ := 1 / rhoStarP p

lemma thetaStarP_basic {p : ℕ} (hp3 : 3 ≤ p) :
    -1 < thetaStarP p ∧
    (2 : ℝ) ^ (thetaStarP p + 1) = Real.log (p : ℝ) / Real.log ((p : ℝ) / 2) ∧
    (2 : ℝ) ^ (thetaStarP p + 1) - 1 = Real.log 2 / Real.log ((p : ℝ) / 2) ∧
    rhoStarP p = (Real.log ((p : ℝ) / 2) / Real.log 2) * (p : ℝ) ^ (thetaStarP p) ∧
    0 < rhoStarP p ∧ 0 < sStarP p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp2 : 0 < Real.log ((p : ℝ) / 2) := Real.log_pos (by linarith [show (2 : ℝ) < (p : ℝ) by exact_mod_cast (by omega : 2 < p)])
  have hlog_eq : Real.log (p : ℝ) = Real.log ((p : ℝ) / 2) + Real.log 2 := by rw [Real.log_div hp_pos.ne' (by norm_num)]; ring
  have hratio_gt1 : 1 < Real.log (p : ℝ) / Real.log ((p : ℝ) / 2) := by rw [one_lt_div hlogp2]; linarith
  have hgt : -1 < thetaStarP p := by unfold thetaStarP; linarith [div_pos (Real.log_pos hratio_gt1) hlog2]
  have h2pow : (2 : ℝ) ^ (thetaStarP p + 1) = Real.log (p : ℝ) / Real.log ((p : ℝ) / 2) := by
    unfold thetaStarP; rw [sub_add_cancel, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ hlog2.ne', Real.exp_log (by linarith)]
  have hden : (2 : ℝ) ^ (thetaStarP p + 1) - 1 = Real.log 2 / Real.log ((p : ℝ) / 2) := by
    rw [h2pow, hlog_eq]; field_simp [hlogp2.ne']; ring
  have hrho_eq : rhoStarP p = (Real.log ((p : ℝ) / 2) / Real.log 2) * (p : ℝ) ^ (thetaStarP p) := by
    unfold rhoStarP phiUp; rw [hden]; field_simp [hlog2.ne', hlogp2.ne']
  exact ⟨hgt, h2pow, hden, hrho_eq, by rw [hrho_eq]; positivity, by unfold sStarP; rw [hrho_eq]; positivity⟩

lemma thetaStarP_sign_dichotomy {p : ℕ} (hp3 : 3 ≤ p) :
    (p = 3 → 0 < thetaStarP p) ∧ (5 ≤ p → thetaStarP p < 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp2_gt1 : (1 : ℝ) < (p : ℝ) / 2 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    linarith
  have hlogp2 : 0 < Real.log ((p : ℝ) / 2) := Real.log_pos hp2_gt1
  constructor
  · intro hp; subst hp; unfold thetaStarP
    have hlog_lt := Real.log_lt_log (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ 2)
      (by norm_num : (3 / 2 : ℝ) ^ 2 < 3)
    rw [Real.log_pow] at hlog_lt; push_cast at hlog_lt
    have hr : (2 : ℝ) < Real.log 3 / Real.log (3 / 2) := (lt_div_iff₀ (by positivity)).mpr hlog_lt
    have := (one_lt_div hlog2).mpr (Real.log_lt_log (by norm_num) hr)
    push_cast; linarith
  · intro hp5; unfold thetaStarP
    have hp4 : (4 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 4 < p)
    have hlog_lt := Real.log_lt_log hp_pos (by nlinarith : (p : ℝ) < ((p : ℝ) / 2) ^ 2)
    rw [Real.log_pow] at hlog_lt; push_cast at hlog_lt
    have hr : Real.log (p : ℝ) / Real.log ((p : ℝ) / 2) < 2 := (div_lt_iff₀ hlogp2).mpr hlog_lt
    have := (div_lt_one hlog2).mpr
      (Real.log_lt_log (div_pos (Real.log_pos (by linarith)) hlogp2) hr)
    linarith

private lemma hasDerivAt_const_rpow {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => c ^ x) (c ^ θ * Real.log c) θ := by
  have heq : (fun x : ℝ => c ^ x) = fun x : ℝ => Real.exp (x * Real.log c) :=
    funext fun x => by rw [Real.rpow_def_of_pos hc, mul_comm]
  rw [heq]
  have hlin : HasDerivAt (fun x : ℝ => x * Real.log c) (Real.log c) θ := by
    simpa only [one_mul, id_eq] using (hasDerivAt_id' θ).mul_const (Real.log c)
  simpa only [Real.rpow_def_of_pos hc, mul_comm (Real.log c)] using hlin.exp

/-- Stationarity and strict global maximality of `hChar p (sStarP p)` at `thetaStarP p`. -/
lemma hChar_sStar_zero_and_deriv {p : ℕ} (hp3 : 3 ≤ p) :
    hChar p (sStarP p) (thetaStarP p) = 0 ∧
    HasDerivAt (hChar p (sStarP p)) 0 (thetaStarP p) ∧
    (∀ θ : ℝ, θ ≠ thetaStarP p → hChar p (sStarP p) θ < 0) := by
  have hb := thetaStarP_basic hp3
  have hlogp2 : 0 < Real.log ((p : ℝ) / 2) := Real.log_pos (by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    linarith)
  have hz : hChar p (sStarP p) (thetaStarP p) = 0 := by
    rw [← (wiener_hopf_symbol_factorisation_id hp3 hb.1).2.2]
    change 1 - (1 / rhoStarP p) * rhoStarP p = 0
    rw [one_div_mul_cancel hb.2.2.2.2.1.ne', sub_self]
  have hd1 : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ (-x)) (-(2 : ℝ) ^ (-thetaStarP p) * Real.log 2)
      (thetaStarP p) := by
    have hcomp := HasDerivAt.comp (thetaStarP p)
      (hasDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2) (-thetaStarP p))
      (hasDerivAt_id' (thetaStarP p)).neg
    have hfn : (fun x : ℝ => (2 : ℝ) ^ x) ∘ Neg.neg = fun x : ℝ => (2 : ℝ) ^ (-x) := rfl
    rw [hfn] at hcomp; convert hcomp using 1; ring
  have hd2 : HasDerivAt (fun x : ℝ => sStarP p * ((p : ℝ) / 2) ^ x)
      (sStarP p * ((p : ℝ) / 2) ^ (thetaStarP p) * Real.log ((p : ℝ) / 2)) (thetaStarP p) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hcomp := (hasDerivAt_const_rpow (by positivity : (0 : ℝ) < (p : ℝ) / 2)
      (thetaStarP p)).const_mul (sStarP p)
    convert hcomp using 1; ring
  have hd_val : 0 - (-(2 : ℝ) ^ (-thetaStarP p) * Real.log 2) -
      sStarP p * ((p : ℝ) / 2) ^ (thetaStarP p) * Real.log ((p : ℝ) / 2) = 0 := by
    have hs_eq : sStarP p * ((p : ℝ) / 2) ^ (thetaStarP p) = 2 - (2 : ℝ) ^ (-thetaStarP p) := by
      unfold hChar at hz; linarith
    have h2_rel : 2 - (2 : ℝ) ^ (-thetaStarP p) =
        (2 : ℝ) ^ (-thetaStarP p) * ((2 : ℝ) ^ (thetaStarP p + 1) - 1) := by
      rw [mul_sub, mul_one, ← Real.rpow_add (by norm_num),
        show -thetaStarP p + (thetaStarP p + 1) = 1 by ring, Real.rpow_one]
    rw [hs_eq, h2_rel, hb.2.2.1]; field_simp [hlogp2.ne']; ring
  have hderiv : HasDerivAt (hChar p (sStarP p)) 0 (thetaStarP p) := by
    unfold hChar; have hsub := ((hasDerivAt_const (thetaStarP p) (2 : ℝ)).sub hd1).sub hd2
    rwa [hd_val] at hsub
  have hstrict : ∀ θ : ℝ, θ ≠ thetaStarP p → hChar p (sStarP p) θ < 0 := fun θ hne => by
    have hconc := hChar_strictConcave hp3 hb.2.2.2.2.2
    set m : ℝ := (thetaStarP p + θ) / 2
    have hlin : HasDerivAt (fun u : ℝ => thetaStarP p + u * (θ - thetaStarP p))
        (θ - thetaStarP p) 0 := by
      simpa only [one_mul, id_eq, zero_add] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (θ - thetaStarP p)).const_add (thetaStarP p)
    have hdiff_lim : Tendsto (fun u : ℝ =>
        (hChar p (sStarP p) (thetaStarP p + u * (θ - thetaStarP p)) -
          hChar p (sStarP p) (thetaStarP p)) / u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcomp := HasDerivAt.comp (0 : ℝ) (by simpa using hderiv) hlin
      rw [zero_mul] at hcomp
      have hl := hcomp.tendsto_slope_zero_right
      simpa [Function.comp_def, slope_def_field, div_eq_inv_mul, smul_eq_mul] using hl
    by_contra hge; push Not at hge
    have hs := hconc.2 (Set.mem_univ (thetaStarP p)) (Set.mem_univ θ) hne.symm
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hs
    rw [show (1 / 2 : ℝ) * thetaStarP p + (1 / 2 : ℝ) * θ = m by dsimp [m]; ring,
      hz, mul_zero, zero_add] at hs
    have hmid_pos : 0 < hChar p (sStarP p) m := by linarith
    have hev_pos : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0),
        2 * hChar p (sStarP p) m ≤
          (hChar p (sStarP p) (thetaStarP p + u * (θ - thetaStarP p)) -
            hChar p (sStarP p) (thetaStarP p)) / u := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u hu0 hu1
      have hu0' : 0 < u := hu0
      have hu1' : u < 1 / 2 := hu1
      have hs2 := hconc.2 (Set.mem_univ (thetaStarP p)) (Set.mem_univ m)
        (by dsimp [m]; intro heq; exact hne (by linarith))
        (by linarith : 0 < 1 - 2 * u) (by linarith : 0 < 2 * u) (by ring)
      simp only [smul_eq_mul] at hs2
      rw [show (1 - 2 * u) * thetaStarP p + 2 * u * m = thetaStarP p + u * (θ - thetaStarP p) by
            dsimp [m]; ring, hz, mul_zero, zero_add] at hs2
      rw [hz, sub_zero, le_div_iff₀ hu0']; linarith
    linarith [ge_of_tendsto hdiff_lim hev_pos]
  exact ⟨hz, hderiv, hstrict⟩

/-- Global minimality of `rhoStarP p` for `phiUp p` on `(-1, ∞)`. -/
lemma rhoStarP_le_phiUp {p : ℕ} {θ : ℝ} (hp3 : 3 ≤ p) (hθ : -1 < θ) :
    rhoStarP p ≤ phiUp p θ := by
  have hb := thetaStarP_basic hp3
  have hspec : hChar p (sStarP p) θ ≤ 0 := by
    by_cases heq : θ = thetaStarP p
    · rw [heq]; exact (hChar_sStar_zero_and_deriv hp3).1.le
    · exact ((hChar_sStar_zero_and_deriv hp3).2.2 θ heq).le
  have hmul : (2 : ℝ) ^ θ * hChar p (sStarP p) θ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hspec
  rw [(wiener_hopf_symbol_factorisation_id hp3 (s := sStarP p) hθ).1] at hmul
  have hden_pos : 0 < (2 : ℝ) ^ (θ + 1) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (θ + 1) := by
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : (0 : ℝ) < θ + 1)
    linarith
  have h1 : 1 - sStarP p * phiUp p θ ≤ 0 := by
    rw [(wiener_hopf_symbol_factorisation_id hp3 (s := sStarP p) hθ).2.1]
    exact div_nonpos_of_nonpos_of_nonneg hmul hden_pos.le
  unfold sStarP at h1
  have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ 1 / rhoStarP p * phiUp p θ by linarith)
    hb.2.2.2.2.1.le
  rw [mul_one, ← mul_assoc, mul_one_div_cancel hb.2.2.2.2.1.ne', one_mul] at h2
  exact h2

/-- Existence of the two distinct real roots of `hChar p s θ = 0` for `s ∈ (0, sStarP p)`. -/
lemma exists_wh_roots_super {p : ℕ} {s : ℝ} (hp3 : 3 ≤ p) (hs0 : 0 < s) (hs : s < sStarP p) :
    ∃ θ1 θ2 : ℝ, -1 < θ1 ∧ θ1 < thetaStarP p ∧ thetaStarP p < θ2 ∧
      hChar p s θ1 = 0 ∧ hChar p s θ2 = 0 := by
  have hb := thetaStarP_basic hp3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hm1 : hChar p s (-1) < 0 := by
    unfold hChar; norm_num; rw [Real.rpow_neg_one, inv_div]; positivity
  have hmid : 0 < hChar p s (thetaStarP p) := by
    have hz := (hChar_sStar_zero_and_deriv hp3).1
    have hrel : hChar p s (thetaStarP p) =
        hChar p (sStarP p) (thetaStarP p) + (sStarP p - s) * ((p : ℝ) / 2) ^ (thetaStarP p) := by
      unfold hChar; ring
    rw [hrel, hz, zero_add]
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (by positivity) _)
  have hp2_gt1 : (1 : ℝ) < (p : ℝ) / 2 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 / s) / ((p : ℝ) / 2 - 1))
  set B : ℝ := max (thetaStarP p + 1) ((n + 1 : ℕ) : ℝ)
  have hB_gt : thetaStarP p < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hB_neg : hChar p s B < 0 := by
    have h1 : 2 / s < ((p : ℝ) / 2) ^ ((n + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (p : ℝ) / 2 - 1) (n + 1)
      rw [show 1 + ((p : ℝ) / 2 - 1) = (p : ℝ) / 2 by ring] at hbern
      have := (div_lt_iff₀ (by linarith : 0 < (p : ℝ) / 2 - 1)).mp hn
      push_cast at hbern ⊢; nlinarith
    have hpow_gt : 2 / s < ((p : ℝ) / 2) ^ B :=
      lt_of_lt_of_le h1 (Real.rpow_le_rpow_of_exponent_le hp2_gt1.le (le_max_right (thetaStarP p + 1) _))
    unfold hChar
    have hsB : 2 < s * ((p : ℝ) / 2) ^ B := by have := (div_lt_iff₀ hs0).mp hpow_gt; linarith
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-B)]
  have hcont := hChar_continuous hp3 s
  obtain ⟨θ1, h1m, h1z⟩ := intermediate_value_Icc hb.1.le hcont.continuousOn ⟨hm1.le, hmid.le⟩
  obtain ⟨θ2, h2m, h2z⟩ := intermediate_value_Icc' hB_gt.le hcont.continuousOn ⟨hB_neg.le, hmid.le⟩
  refine ⟨θ1, θ2,
    lt_of_le_of_ne h1m.1 fun heq => by linarith [heq ▸ h1z],
    lt_of_le_of_ne h1m.2 fun heq => by linarith [heq ▸ h1z],
    lt_of_le_of_ne h2m.1 fun heq => by linarith [heq.symm ▸ h2z], h1z, h2z⟩

/-- Continued lower root `θ_1(p, s) ∈ (-1, thetaStarP p]` for `s ∈ (0, sStarP p]`. -/
noncomputable def theta1P (p : ℕ) (s : ℝ) : ℝ :=
  if h : 3 ≤ p ∧ 0 < s ∧ s < sStarP p then
    Classical.choose (exists_wh_roots_super h.1 h.2.1 h.2.2)
  else thetaStarP p

/-- Sign bounds for `theta1P p s` across `s ∈ [1, sStarP p]`. -/
lemma theta1P_spec {p : ℕ} {s : ℝ} (hp3 : 3 ≤ p) (hs0 : 0 < s) (hs : s ≤ sStarP p) :
    -1 < theta1P p s ∧ theta1P p s ≤ thetaStarP p ∧
    hChar p s (theta1P p s) = 0 ∧
    (1 ≤ s → p = 3 → 0 ≤ theta1P 3 s) ∧
    (1 ≤ s → 5 ≤ p → -thetaMinusP p ≤ theta1P p s ∧ theta1P p s < 0) := by
  have hb := thetaStarP_basic hp3
  have hd := thetaStarP_sign_dichotomy hp3
  have hcore : -1 < theta1P p s ∧ theta1P p s ≤ thetaStarP p ∧ hChar p s (theta1P p s) = 0 := by
    by_cases hlt : s < sStarP p
    · have hc : 3 ≤ p ∧ 0 < s ∧ s < sStarP p := ⟨hp3, hs0, hlt⟩
      have hsp := Classical.choose_spec (Classical.choose_spec (exists_wh_roots_super hp3 hs0 hlt))
      rw [show theta1P p s = Classical.choose (exists_wh_roots_super hp3 hs0 hlt) by
        unfold theta1P; simp [hc]]; exact ⟨hsp.1, hsp.2.1.le, hsp.2.2.2.1⟩
    · rw [show theta1P p s = thetaStarP p by unfold theta1P; simp [not_lt.mp hlt],
        le_antisymm hs (not_lt.mp hlt)]
      exact ⟨hb.1, le_rfl, (hChar_sStar_zero_and_deriv hp3).1⟩
  have hmid_nn : 0 ≤ hChar p s (thetaStarP p) := by
    have hz := (hChar_sStar_zero_and_deriv hp3).1
    have hrel : hChar p s (thetaStarP p) =
        hChar p (sStarP p) (thetaStarP p) + (sStarP p - s) * ((p : ℝ) / 2) ^ (thetaStarP p) := by
      unfold hChar; ring
    rw [hrel, hz, zero_add]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  have hleft_le_theta1 : ∀ a : ℝ, a < thetaStarP p → hChar p s a ≤ 0 → a ≤ theta1P p s := by
    intro a ha hfa; by_contra hlt; push Not at hlt
    have hden_pos : 0 < thetaStarP p - theta1P p s := by linarith
    have hs' := (hChar_strictConcave hp3 hs0).2
      (Set.mem_univ (theta1P p s)) (Set.mem_univ (thetaStarP p)) (by linarith)
      (div_pos (by linarith : 0 < thetaStarP p - a) hden_pos)
      (div_pos (by linarith : 0 < a - theta1P p s) hden_pos)
      (by field_simp [hden_pos.ne']; ring)
    have hpt : (thetaStarP p - a) / (thetaStarP p - theta1P p s) * theta1P p s +
        (a - theta1P p s) / (thetaStarP p - theta1P p s) * thetaStarP p = a := by
      field_simp [hden_pos.ne']; ring
    simp only [smul_eq_mul] at hs'; rw [hpt, hcore.2.2, mul_zero, zero_add] at hs'
    linarith [mul_nonneg (div_nonneg (by linarith : 0 ≤ a - theta1P p s) hden_pos.le) hmid_nn]
  have h3_ge0 : 1 ≤ s → p = 3 → 0 ≤ theta1P 3 s := fun hs1 hp => by
    subst hp; exact hleft_le_theta1 0 (hd.1 rfl) (by unfold hChar; norm_num; linarith)
  have h5_bd : 1 ≤ s → 5 ≤ p → -thetaMinusP p ≤ theta1P p s ∧ theta1P p s < 0 := fun hs1 hp5 => by
    have hth := qDown_sign_of_root hp5
    have h_p2_inv : ∀ θ : ℝ, ((p : ℝ) / 2) ^ θ = ((2 : ℝ) / (p : ℝ)) ^ (-θ) := fun θ => by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have h_rel_q : ∀ (t θ : ℝ), hChar p t (-θ) = qDown p θ + (1 - t) * ((2 : ℝ) / (p : ℝ)) ^ θ :=
      fun t θ => by unfold hChar qDown; rw [neg_neg, h_p2_inv (-θ), neg_neg]; ring
    have h_le : hChar p s (-thetaMinusP p) ≤ 0 := by
      rw [h_rel_q, hth.2.2.1, zero_add]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hth_lt : -thetaMinusP p < thetaStarP p := by
      by_contra hge; push Not at hge
      have hs_gt1 : 1 < sStarP p := by
        have h0neg := (hChar_sStar_zero_and_deriv hp3).2.2 0 (by linarith [hd.2 hp5])
        unfold hChar at h0neg; norm_num at h0neg; linarith
      have h1_eq : hChar p 1 (-thetaMinusP p) = 0 := by
        rw [h_rel_q, hth.2.2.1]; ring
      have h1_pos : 0 < hChar p 1 (thetaStarP p) := by
        have : hChar p 1 (thetaStarP p) = hChar p (sStarP p) (thetaStarP p) +
            (sStarP p - 1) * ((p : ℝ) / 2) ^ (thetaStarP p) := by unfold hChar; ring
        rw [this, (hChar_sStar_zero_and_deriv hp3).1, zero_add]
        exact mul_pos (by linarith) (Real.rpow_pos_of_pos (by positivity) _)
      have hq_pos : 0 < qDown p (-thetaStarP p) := by
        have heq := h_rel_q 1 (-thetaStarP p); rw [neg_neg, sub_self, zero_mul, add_zero] at heq
        linarith
      have hneg_lt : -thetaStarP p < thetaMinusP p := by
        by_contra hge'; push Not at hge'
        rcases eq_or_lt_of_le hge' with heq | hgt
        · rw [← heq] at hq_pos; linarith [hth.2.2.1]
        · linarith [hth.2.2.2.2 (-thetaStarP p) hgt]
      linarith
    exact ⟨hleft_le_theta1 (-thetaMinusP p) hth_lt h_le, lt_of_le_of_lt hcore.2.1 (hd.2 hp5)⟩
  exact ⟨hcore.1, hcore.2.1, hcore.2.2, h3_ge0, h5_bd⟩

/-- Exact branching singularity theorem and root continuation for all odd `p ≥ 3`. -/
theorem wiener_hopf_branching_singularity_and_root_continuation {p : ℕ}
    (hp : p % 2 = 1) (hp3 : 3 ≤ p) :
    1 < sStarP p ∧ rhoStarP p < 1 ∧
    (p = 3 → 0 < thetaStarP p) ∧ (5 ≤ p → thetaStarP p < 0) ∧
    (∀ s : ℝ, 0 < s → s < sStarP p →
      ∃ θ1 θ2 : ℝ, -1 < θ1 ∧ θ1 < thetaStarP p ∧ thetaStarP p < θ2 ∧
        hChar p s θ1 = 0 ∧ hChar p s θ2 = 0) := by
  have hb := thetaStarP_basic hp3
  have hd := thetaStarP_sign_dichotomy hp3
  have hne0 : (0 : ℝ) ≠ thetaStarP p := by
    by_cases h3 : p = 3
    · linarith [hd.1 h3]
    · linarith [hd.2 (by omega : 5 ≤ p)]
  have h0neg : hChar p (sStarP p) 0 < 0 := (hChar_sStar_zero_and_deriv hp3).2.2 0 hne0
  have hs_gt1 : 1 < sStarP p := by unfold hChar at h0neg; norm_num at h0neg; linarith
  have hrho_lt1 : rhoStarP p < 1 := (one_lt_div hb.2.2.2.2.1).mp hs_gt1
  exact ⟨hs_gt1, hrho_lt1, hd.1, hd.2, fun s hs0 hs => exists_wh_roots_super hp3 hs0 hs⟩

/-- Exact rational certificate `rhoStarP 3 < 18 / 19` and `19 / 18 < sStarP 3` from
`228^2 * 3 = 155952 < 156025 = 395^2` (gap `73`). -/
theorem p3_rho_star_lt_eighteen_nineteenths :
    rhoStarP 3 < 18 / 19 ∧ 19 / 18 < sStarP 3 ∧
    (228 : ℕ) ^ 2 * 3 = 155952 ∧ (395 : ℕ) ^ 2 = 156025 ∧
    (2 : ℝ) ^ (1 + thetaStarP 3) - 1 = Real.log 2 / Real.log (3 / 2) := by
  have hb := thetaStarP_basic (p := 3) (by decide)
  have hhalf_lt : phiUp 3 (1 / 2) < 18 / 19 := by
    rw [phiUp_three_half_exact_and_bracket.1]
    have hden_pos : 0 < 2 * Real.sqrt 2 - 1 := by
      have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    rw [div_lt_iff₀ hden_pos]
    have hsq : (228 * Real.sqrt 3) ^ 2 < (395 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlin : 228 * Real.sqrt 3 < 395 := by nlinarith [Real.sqrt_nonneg 3]
    have hsq2 : (19 * Real.sqrt 3 + 18) ^ 2 < (36 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [Real.sqrt_nonneg 3]
  have hrho_lt : rhoStarP 3 < 18 / 19 :=
    lt_of_le_of_lt (rhoStarP_le_phiUp (p := 3) (by decide) (by norm_num)) hhalf_lt
  have hs_gt : 19 / 18 < sStarP 3 := by
    unfold sStarP; rw [lt_div_iff₀ hb.2.2.2.2.1]; linarith
  refine ⟨hrho_lt, hs_gt, by decide, by decide, ?_⟩
  rw [add_comm 1 (thetaStarP 3)]; simpa using hb.2.2.1

/-! ## 3. Exact `Geom_0(1/2)` Excess MGF & Finite-Depth Truncation Identity -/

/-- Exact finite-depth truncated `Geom_0(1/2)` MGF `E[2^(-β min(w, D))]`. -/
noncomputable def truncGeom0Mgf (β : ℝ) (D : ℕ) : ℝ :=
  (∑ j ∈ Finset.range D, (2 : ℝ) ^ (-(j + 1 : ℝ)) * (2 : ℝ) ^ (-β * (j : ℝ))) +
    (2 : ℝ) ^ (-(D : ℝ)) * (2 : ℝ) ^ (-β * (D : ℝ))

/-- Exact finite-depth truncation identity for `Geom_0(1/2)` excess MGF (`-1 < β`, all `D : ℕ`). -/
theorem geom0_trunc_mgf_exact_closed_form {β : ℝ} (hβ : -1 < β) (D : ℕ) :
    truncGeom0Mgf β D =
      (1 + (1 - (2 : ℝ) ^ (-β)) * (2 : ℝ) ^ (-(β + 1) * (D : ℝ))) / (2 - (2 : ℝ) ^ (-β)) := by
  have hq_lt2 : (2 : ℝ) ^ (-β) < 2 := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -β < 1)
  have hden_ne : 2 - (2 : ℝ) ^ (-β) ≠ 0 := by linarith
  induction D with
  | zero => unfold truncGeom0Mgf; simp; field_simp [hden_ne]; ring
  | succ D ih =>
      have hstep : truncGeom0Mgf β (D + 1) = truncGeom0Mgf β D +
          (2 : ℝ) ^ (-(D + 1 : ℝ)) * (2 : ℝ) ^ (-β * (D : ℝ)) * ((2 : ℝ) ^ (-β) - 1) := by
        unfold truncGeom0Mgf; rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        have h1 : (2 : ℝ) ^ (-((D : ℝ) + 1)) * (2 : ℝ) ^ (-β * ((D : ℝ) + 1)) =
            (2 : ℝ) ^ (-(D + 1 : ℝ)) * (2 : ℝ) ^ (-β * (D : ℝ)) * (2 : ℝ) ^ (-β) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
        have h2 : (2 : ℝ) ^ (-(D : ℝ)) * (2 : ℝ) ^ (-β * (D : ℝ)) =
            2 * ((2 : ℝ) ^ (-(D + 1 : ℝ)) * (2 : ℝ) ^ (-β * (D : ℝ))) := by
          rw [← mul_assoc]; congr 1
          conv_rhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        rw [h1, h2]; ring
      have hc1 : (2 : ℝ) ^ (-(D + 1 : ℝ)) * (2 : ℝ) ^ (-β * (D : ℝ)) = (1 / 2) * (2 : ℝ) ^ (-(β + 1) * (D : ℝ)) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
      have hc2 : (2 : ℝ) ^ (-(β + 1) * ((D + 1 : ℕ) : ℝ)) = (1 / 2) * (2 : ℝ) ^ (-β) * (2 : ℝ) ^ (-(β + 1) * (D : ℝ)) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      rw [hstep, ih, hc1, hc2]; field_simp [hden_ne]; ring

/-- Infinite `Geom_0(1/2)` excess MGF `∑' w, 2^(-(w+1)) * 2^(-β w) = 1 / (2 - 2^(-β))`. -/
lemma geom0_inf_mgf_exact {β : ℝ} (hβ : -1 < β) :
    (∑' w : ℕ, (1 / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (-β * (w : ℝ))) = 1 / (2 - (2 : ℝ) ^ (-β)) := by
  have h_inv_sym : (2 : ℝ) ^ (-(β + 1)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-β) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]; congr 1; ring
  have hterm : (fun w : ℕ => (1 / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (-β * (w : ℝ))) =
      fun w : ℕ => (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(β + 1))) ^ w := funext fun w => by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(β + 1))) w, ← Real.rpow_mul (by norm_num),
      show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num),
      one_div, ← Real.rpow_natCast (2 : ℝ) (w + 1), ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hne : 2 - (2 : ℝ) ^ (-β) ≠ 0 := by
    linarith [show (2 : ℝ) ^ (-β) < 2 by simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -β < 1)]
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (by simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -(β + 1) < 0)),
    h_inv_sym]; field_simp [hne]

/-! ## 4. Exact Joint `(τ_-, w_{τ_-})` GF Factorisation & Sub-Unit Sandwich -/

/-- Finite-horizon first-passage GF `E[s^(τ_-) 1_{τ_- ≤ K}]` on the `Geom_1(1/2)` walk. -/
noncomputable def walkTauGF (p : ℕ) (s r : ℝ) : ℕ → ℝ
  | 0 => 0
  | K + 1 =>
      if r < 1 then 1
      else
        let ks := kLo p r 1
        s * (1 / (2 : ℝ) ^ (ks - 1)) +
          ∑ v ∈ Finset.Icc 1 (ks - 1), (s / (2 : ℝ) ^ v) * walkTauGF p s (r * (p : ℝ) / (2 : ℝ) ^ v) K

/-- Finite-horizon survival probability `P(τ_- > K)` on the `Geom_1(1/2)` walk. -/
noncomputable def walkSurvProb (p : ℕ) (r : ℝ) : ℕ → ℝ
  | 0 => if r < 1 then 0 else 1
  | K + 1 =>
      if r < 1 then 0
      else
        let ks := kLo p r 1
        ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * walkSurvProb p (r * (p : ℝ) / (2 : ℝ) ^ v) K

/-- Finite-horizon joint `(τ_-, w_{τ_-})` GF on the `Geom_1(1/2)` walk. -/
noncomputable def walkJointGF (p : ℕ) (s β r : ℝ) : ℕ → ℝ
  | 0 => 0
  | K + 1 =>
      if r < 1 then 1
      else
        let ks := kLo p r 1
        s * (1 / (2 : ℝ) ^ (ks - 1)) *
            (∑' w : ℕ, (1 / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (-β * (w : ℝ))) +
          ∑ v ∈ Finset.Icc 1 (ks - 1),
            (s / (2 : ℝ) ^ v) * walkJointGF p s β (r * (p : ℝ) / (2 : ℝ) ^ v) K

/-- Infinite-horizon first-passage GF `E[s^(τ_-) 1_{τ_- < ∞}]` from `r = 1`. -/
noncomputable def tauGFInf (p : ℕ) (s : ℝ) : ℝ := sSup (Set.range (walkTauGF p s 1))

/-- Infinite-horizon joint GF `E[s^(τ_-) 2^(-β w_{τ_-}) 1_{τ_- < ∞}]` from `r = 1`. -/
noncomputable def jointTauOvershootGF (p : ℕ) (s β : ℝ) : ℝ :=
  sSup (Set.range (walkJointGF p s β 1))

lemma walkSurvProb_le_one (p : ℕ) : ∀ (K : ℕ) (r : ℝ), 0 ≤ walkSurvProb p r K ∧ walkSurvProb p r K ≤ 1
  | 0, r => by unfold walkSurvProb; split_ifs <;> norm_num
  | K + 1, r => by
      unfold walkSurvProb; split_ifs
      · norm_num
      · refine ⟨Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (walkSurvProb_le_one p K _).1, ?_⟩
        calc ∑ v ∈ Finset.Icc 1 (kLo p r 1 - 1),
              (1 / (2 : ℝ) ^ v) * walkSurvProb p (r * (p : ℝ) / (2 : ℝ) ^ v) K
            ≤ ∑ v ∈ Finset.Icc 1 (kLo p r 1 - 1), (1 / (2 : ℝ) ^ v) * 1 :=
              Finset.sum_le_sum fun v _ =>
                mul_le_mul_of_nonneg_left (walkSurvProb_le_one p K _).2 (by positivity)
          _ = 1 - 1 / (2 : ℝ) ^ (kLo p r 1 - 1) := by
              have h := geom_half_tail_sum (a := 0) (R := kLo p r 1 - 1) (Nat.zero_le _)
              simpa using h
          _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (kLo p r 1 - 1) by positivity]

lemma walkJointGF_eq_factor {p : ℕ} (hp3 : 3 ≤ p) {s β : ℝ} (hβ : -1 < β) :
    ∀ (K : ℕ) (r : ℝ), 1 ≤ r →
      walkJointGF p s β r K = (1 / (2 - (2 : ℝ) ^ (-β))) * walkTauGF p s r K
  | 0, _, _ => by simp [walkJointGF, walkTauGF]
  | K + 1, r, hr => by
      have hk := kLo_one_spec hp3 hr
      simp only [walkJointGF, walkTauGF, not_lt.mpr hr, ↓reduceIte, geom0_inf_mgf_exact hβ,
        mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun v hv => ?_)
      have hge := (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 (by have := (Finset.mem_Icc.mp hv).2; omega)).le
      rw [walkJointGF_eq_factor hp3 hβ K _ hge]; ring

/-- Exact tail scaling identity for `r^θ * 2^(-(θ + 1) * (ks - 1))` at `ks = kLo p r 1`. -/
lemma step_tail_rpow_id {p : ℕ} {θ r : ℝ} (hp3 : 3 ≤ p) (hr : 1 ≤ r) :
    let ks := kLo p r 1
    let r0 := r * (p : ℝ) / (2 : ℝ) ^ ks
    r ^ θ * (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ)) =
      (2 * r0 / (p : ℝ)) ^ θ * (1 / (2 : ℝ) ^ (ks - 1)) := by
  intro ks r0
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hk := kLo_one_spec hp3 hr
  have hr_eq : r = r0 * (2 : ℝ) ^ ks / (p : ℝ) := by dsimp [r0]; field_simp [hp_pos.ne', (by positivity : (2 : ℝ) ^ ks ≠ 0)]
  have h2ks : (2 : ℝ) ^ ks = 2 * (2 : ℝ) ^ (ks - 1) := by conv_lhs => rw [show ks = (ks - 1) + 1 by omega, pow_succ']
  rw [hr_eq, h2ks, show r0 * (2 * (2 : ℝ) ^ (ks - 1)) / (p : ℝ) = (2 * r0 / (p : ℝ)) * (2 : ℝ) ^ (ks - 1) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) (ks - 1), ← Real.rpow_mul (by norm_num),
    mul_assoc, ← Real.rpow_add (by norm_num), one_div, ← Real.rpow_neg (by norm_num)]; congr 1; congr 1; ring

/-- Exact one-step supermartingale identity for `r^θ` when `hChar p s θ = 0` and `θ < 0`. -/
lemma step_gf_bracket_neg_theta {p : ℕ} {s θ r : ℝ}
    (hp3 : 3 ≤ p) (hs0 : 0 < s) (hθ_gt : -1 < θ) (hθ_lt : θ < 0)
    (hchar : hChar p s θ = 0) (hr : 1 ≤ r) :
    let ks := kLo p r 1
    let cHi := 2 - (2 : ℝ) ^ (-θ)
    let cLo := (2 : ℝ) ^ θ * cHi
    (s * (1 / (2 : ℝ) ^ (ks - 1)) +
      ∑ v ∈ Finset.Icc 1 (ks - 1),
        (s / (2 : ℝ) ^ v) * (cHi * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ θ) ≤ cHi * r ^ θ) ∧
    (cLo * r ^ θ ≤ s * (1 / (2 : ℝ) ^ (ks - 1)) +
      ∑ v ∈ Finset.Icc 1 (ks - 1),
        (s / (2 : ℝ) ^ v) * (cLo * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ θ)) := by
  intro ks cHi cLo
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hk := kLo_one_spec hp3 hr
  have hs_phi : s * phiUp p θ = 1 := by
    have := (wiener_hopf_symbol_factorisation_id hp3 hθ_gt).2.2.mpr hchar; linarith
  have hsum_step : ∑ v ∈ Finset.Icc 1 (ks - 1),
      (s / (2 : ℝ) ^ v) * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ θ =
      r ^ θ * (1 - (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ))) := by
    have heq : ∀ v ∈ Finset.Icc 1 (ks - 1),
        (s / (2 : ℝ) ^ v) * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ θ =
          s * r ^ θ * ((1 / (2 : ℝ) ^ v) * ((p : ℝ) / (2 : ℝ) ^ v) ^ θ) := fun v _ => by
      rw [show r * (p : ℝ) / (2 : ℝ) ^ v = r * ((p : ℝ) / (2 : ℝ) ^ v) by ring,
        Real.mul_rpow (by linarith) (by positivity)]; ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, finite_phiUp_sum_id (ks - 1) hθ_gt]
    calc s * r ^ θ * (phiUp p θ * (1 - (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ))))
        = r ^ θ * (s * phiUp p θ) * (1 - (2 : ℝ) ^ (-(θ + 1) * ((ks - 1 : ℕ) : ℝ))) := by ring
      _ = _ := by rw [hs_phi, mul_one]
  set r0 : ℝ := r * (p : ℝ) / (2 : ℝ) ^ ks
  have htail_id := step_tail_rpow_id (θ := θ) hp3 hr
  have hcHi_eq : cHi = s * ((p : ℝ) / 2) ^ θ := by unfold hChar at hchar; dsimp [cHi]; linarith
  have hcLo_eq : cLo = s * (p : ℝ) ^ θ := by
    dsimp [cLo]; rw [hcHi_eq, mul_left_comm, ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; congr 1; ring
  have hpull : ∀ c : ℝ, ∑ v ∈ Finset.Icc 1 (ks - 1),
      (s / (2 : ℝ) ^ v) * (c * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ θ) =
      c * r ^ θ - c * (2 * r0 / (p : ℝ)) ^ θ * (1 / (2 : ℝ) ^ (ks - 1)) := fun c => by
    have h : ∑ v ∈ Finset.Icc 1 (ks - 1),
        (s / (2 : ℝ) ^ v) * (c * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ θ) =
        c * ∑ v ∈ Finset.Icc 1 (ks - 1),
          (s / (2 : ℝ) ^ v) * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ θ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h, hsum_step, mul_sub, mul_one, mul_assoc, htail_id]; ring
  have hHi_cmp : s ≤ cHi * (2 * r0 / (p : ℝ)) ^ θ := by
    rw [hcHi_eq, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      show ((p : ℝ) / 2) * (2 * r0 / (p : ℝ)) = r0 by field_simp [hp_pos.ne']]
    have hr0_ge : 1 ≤ r0 ^ θ := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos (by linarith [hk.2.2.1]) hk.2.1 hθ_lt.le
    nlinarith
  have hLo_cmp : cLo * (2 * r0 / (p : ℝ)) ^ θ ≤ s := by
    rw [hcLo_eq, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      show (p : ℝ) * (2 * r0 / (p : ℝ)) = 2 * r0 by field_simp [hp_pos.ne']]
    have hr0_le : (2 * r0) ^ θ ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
        (by linarith [hk.2.2.1] : 1 ≤ 2 * r0) hθ_lt.le
    nlinarith
  constructor
  · rw [hpull cHi]; nlinarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (ks - 1) by positivity]
  · rw [hpull cLo]; nlinarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (ks - 1) by positivity]

/-- Exact sub-unit two-sided joint `(τ_-, w_{τ_-})` GF factorisation and sandwich (`s ∈ (0, 1)`). -/
theorem wiener_hopf_joint_tau_overshoot_gf_factorisation {p : ℕ} (hp3 : 3 ≤ p)
    {s β : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hβ : -1 < β) :
    let α := alphaMinus p s
    jointTauOvershootGF p s β = tauGFInf p s / (2 - (2 : ℝ) ^ (-β)) ∧
    (2 : ℝ) ^ (-α) * (2 - (2 : ℝ) ^ α) / (2 - (2 : ℝ) ^ (-β)) ≤ jointTauOvershootGF p s β ∧
    jointTauOvershootGF p s β ≤ (2 - (2 : ℝ) ^ α) / (2 - (2 : ℝ) ^ (-β)) := by
  intro α
  have hrt := (wiener_hopf_discounted_roots_unique hp3).1 s hs0 hs1
  have hchar : hChar p s (-α) = 0 :=
    (wiener_hopf_symbol_factorisation_id hp3 (s := s) (θ := -α) (by linarith [hrt.2.1])).2.2.mp
      hrt.2.2.2.1
  set cHi : ℝ := 2 - (2 : ℝ) ^ α
  set cLo : ℝ := (2 : ℝ) ^ (-α) * cHi
  have hcHi_eq : cHi = 2 - (2 : ℝ) ^ (-(-α)) := by simp [cHi]
  have hcLo_eq : cLo = (2 : ℝ) ^ (-α) * cHi := rfl
  have hcHi_pos : 0 < cHi := by
    have : (2 : ℝ) ^ α < 2 := by
      simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hrt.2.1
    dsimp [cHi]; linarith
  have hcLo_pos : 0 < cLo := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hcHi_pos
  have hub_K : ∀ K r, 1 ≤ r → walkTauGF p s r K ≤ cHi * r ^ (-α) := fun K => by
    induction K with
    | zero => intro r _; simp only [walkTauGF]; positivity
    | succ K ih =>
        intro r hr; have hk := kLo_one_spec hp3 hr
        simp only [walkTauGF, not_lt.mpr hr, ↓reduceIte]
        have hs1_bd : ∑ v ∈ Finset.Icc 1 (kLo p r 1 - 1),
            (s / (2 : ℝ) ^ v) * walkTauGF p s (r * (p : ℝ) / (2 : ℝ) ^ v) K ≤
            ∑ v ∈ Finset.Icc 1 (kLo p r 1 - 1),
              (s / (2 : ℝ) ^ v) * (cHi * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ (-α)) :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
            (ih (r * (p : ℝ) / (2 : ℝ) ^ v)
              (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 (by have := (Finset.mem_Icc.mp hv).2; omega)).le)
            (by positivity)
        have hst := (step_gf_bracket_neg_theta hp3 hs0 (by linarith [hrt.2.1])
          (by linarith [hrt.1]) hchar hr).1
        rw [← hcHi_eq] at hst; linarith
  have hlb_K : ∀ K r, 1 ≤ r →
      cLo * r ^ (-α) ≤ walkTauGF p s r K + cLo * s ^ K * walkSurvProb p r K := fun K => by
    induction K with
    | zero =>
        intro r hr; simp only [walkTauGF, walkSurvProb, not_lt.mpr hr, ↓reduceIte, pow_zero,
          mul_one, zero_add]
        have hr_le : r ^ (-α) ≤ 1 := by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hr (by linarith [hrt.1])
        nlinarith
    | succ K ih =>
        intro r hr; have hk := kLo_one_spec hp3 hr
        simp only [walkTauGF, walkSurvProb, not_lt.mpr hr, ↓reduceIte]
        have hsum_lb : ∑ v ∈ Finset.Icc 1 (kLo p r 1 - 1),
            (s / (2 : ℝ) ^ v) * (cLo * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ (-α)) ≤
            ∑ v ∈ Finset.Icc 1 (kLo p r 1 - 1),
              (s / (2 : ℝ) ^ v) * (walkTauGF p s (r * (p : ℝ) / (2 : ℝ) ^ v) K +
                cLo * s ^ K * walkSurvProb p (r * (p : ℝ) / (2 : ℝ) ^ v) K) :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
            (ih (r * (p : ℝ) / (2 : ℝ) ^ v)
              (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 (by have := (Finset.mem_Icc.mp hv).2; omega)).le)
            (by positivity)
        have hst := (step_gf_bracket_neg_theta hp3 hs0 (by linarith [hrt.2.1])
          (by linarith [hrt.1]) hchar hr).2
        rw [← hcHi_eq] at hst
        have hrew : ∑ v ∈ Finset.Icc 1 (kLo p r 1 - 1),
            (s / (2 : ℝ) ^ v) * (walkTauGF p s (r * (p : ℝ) / (2 : ℝ) ^ v) K +
              cLo * s ^ K * walkSurvProb p (r * (p : ℝ) / (2 : ℝ) ^ v) K) =
            (∑ v ∈ Finset.Icc 1 (kLo p r 1 - 1),
              (s / (2 : ℝ) ^ v) * walkTauGF p s (r * (p : ℝ) / (2 : ℝ) ^ v) K) +
            cLo * s ^ (K + 1) * ∑ v ∈ Finset.Icc 1 (kLo p r 1 - 1),
              (1 / (2 : ℝ) ^ v) * walkSurvProb p (r * (p : ℝ) / (2 : ℝ) ^ v) K := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by rw [pow_succ']; ring
        rw [hrew] at hsum_lb; linarith
  have hbdd : BddAbove (Set.range (walkTauGF p s 1)) :=
    ⟨cHi, by rintro _ ⟨K, rfl⟩; simpa using hub_K K 1 le_rfl⟩
  have htau_ub : tauGFInf p s ≤ cHi :=
    csSup_le ⟨walkTauGF p s 1 0, 0, rfl⟩ (by rintro _ ⟨K, rfl⟩; simpa using hub_K K 1 le_rfl)
  have htau_lb : cLo ≤ tauGFInf p s := by
    have hlim : Tendsto (fun K : ℕ => cLo * (1 - s ^ K)) atTop (nhds cLo) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1)).const_mul cLo
    refine le_of_tendsto hlim (Eventually.of_forall fun K => ?_)
    have h1 := hlb_K K 1 le_rfl; rw [Real.one_rpow, mul_one] at h1
    have hmul := mul_le_mul_of_nonneg_left (walkSurvProb_le_one p K 1).2 (mul_nonneg hcLo_pos.le (pow_nonneg hs0.le K))
    exact le_trans (by linarith) (le_csSup hbdd ⟨K, rfl⟩)
  have hden_pos : 0 < 2 - (2 : ℝ) ^ (-β) := by
    linarith [show (2 : ℝ) ^ (-β) < 2 by
      simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -β < 1)]
  have hfac_eq : jointTauOvershootGF p s β = tauGFInf p s / (2 - (2 : ℝ) ^ (-β)) := by
    unfold jointTauOvershootGF tauGFInf
    set invd : ℝ := 1 / (2 - (2 : ℝ) ^ (-β))
    have hpos : 0 < invd := by positivity
    have hrange : Set.range (walkJointGF p s β 1) = (fun x => invd * x) '' Set.range (walkTauGF p s 1) := by
      ext y; simp only [Set.mem_range, Set.mem_image]
      exact ⟨by rintro ⟨K, rfl⟩; exact ⟨_, ⟨K, rfl⟩, (walkJointGF_eq_factor hp3 hβ K 1 le_rfl).symm⟩,
        by rintro ⟨_, ⟨K, rfl⟩, rfl⟩; exact ⟨K, walkJointGF_eq_factor hp3 hβ K 1 le_rfl⟩⟩
    rw [hrange]; have hne : (Set.range (walkTauGF p s 1)).Nonempty := ⟨_, 0, rfl⟩
    have hle : sSup ((fun x => invd * x) '' Set.range (walkTauGF p s 1)) ≤ invd * sSup (Set.range (walkTauGF p s 1)) :=
      csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hpos.le)
    have hge : invd * sSup (Set.range (walkTauGF p s 1)) ≤ sSup ((fun x => invd * x) '' Set.range (walkTauGF p s 1)) := by
      have hbi : BddAbove ((fun x => invd * x) '' Set.range (walkTauGF p s 1)) :=
        ⟨invd * cHi, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (le_trans (le_csSup hbdd hx) htau_ub) hpos.le⟩
      exact (le_div_iff₀' hpos).mp (csSup_le hne fun x hx => (le_div_iff₀' hpos).mpr (le_csSup hbi ⟨x, hx, rfl⟩))
    linarith [show invd * sSup (Set.range (walkTauGF p s 1)) = sSup (Set.range (walkTauGF p s 1)) / (2 - (2 : ℝ) ^ (-β)) by dsimp [invd]; ring]
  exact ⟨hfac_eq,
    by rw [hfac_eq]; exact div_le_div_of_nonneg_right htau_lb hden_pos.le,
    by rw [hfac_eq]; exact div_le_div_of_nonneg_right htau_ub hden_pos.le⟩

end PostTaoBridge.OddCWienerHopfSpitzerBase

/- APAF Bioinformatics | OddCWienerHopfSpitzerBase.lean | Approved | 2026-12-28 -/
