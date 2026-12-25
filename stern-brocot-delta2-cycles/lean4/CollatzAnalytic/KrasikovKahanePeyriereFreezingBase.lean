/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
import CollatzAnalytic.KrasikovFeketeSpectralCollapseCore

/-!
# Kahane-Peyriere Critical Curve, Freezing, & All-`α > s_*(p)` Cutoff (`#650` Base 1)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) upgrades on top of `#649` and `#638`:

1. `kirchhoffLamP_three_at_two` and `kirchhoffLamP_three_at_three_halves_lt_one`.
2. Strict convexity of `s ↦ Real.log (kirchhoffLamP p s)` on `(0, ∞)` and exact derivative
   `deriv (fun s => Real.log (kirchhoffLamP p s)) s = log p - 2^s * log 2 / (2^s - 1)`.
3. Universal all-`α > s_*(p)` Krasikov collapse:
   * `feketeKrasikovFloor_mul_lam_lt_one_of_gt_one_p3` (incl. `α = 2` where `λ_3(2) = 1`),
   * `feketeKrasikovFloor_mul_lam_lt_one_of_gt_sStar` (all primes `p ≥ 5`),
   * `no_krasikov_dual_feasible_above_sStar` (all odd primes `p ≥ 3`).
4. Exact Kahane-Peyriere / Derrida-Spohn function `kpDerivP p α`:
   * `kpDerivP_at_one : kpDerivP p 1 = Real.log (p / 4)`,
   * `kpDerivP_at_one_neg_iff_three : kpDerivP p 1 < 0 ↔ p = 3`,
   * `exists_unique_alphaKP` with `1 < α_kp` (`p = 3`) and `α_kp < 1` (`p ≥ 5`),
   * `feketeKrasikovFloor_mul_lam_freezing_of_ge_alphaKP`.
-/

namespace CollatzAnalytic.KrasikovKahanePeyriereFreezingBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovFeketeSpectralCollapseCore
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore

/-! ## 1. Elementary Evaluations & Log-Convexity of `kirchhoffLamP` -/

lemma kirchhoffLamP_three_at_two : kirchhoffLamP 3 2 = 1 := by
  unfold kirchhoffLamP; norm_num

lemma kirchhoffLamP_three_at_three_halves_lt_one : kirchhoffLamP 3 (3 / 2) < 1 := by
  unfold kirchhoffLamP
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) - 1 := by
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3 / 2)]
  rw [div_lt_one hden_pos]
  have h3h : (3 : ℝ) ^ (3 / 2 - 1 : ℝ) = Real.sqrt 3 := by
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have h2h : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
  push_cast at *
  rw [h3h, h2h]
  have hs2 : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3 : Real.sqrt 3 < (1.733 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma log_kirchhoffLamP_eq {p : ℕ} {s : ℝ} (hp : p.Prime) (hs : 0 < s) :
    Real.log (kirchhoffLamP p s) = (s - 1) * Real.log (p : ℝ) - Real.log ((2 : ℝ) ^ s - 1) := by
  unfold kirchhoffLamP
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hden : 0 < (2 : ℝ) ^ s - 1 := by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hs]
  rw [Real.log_div (Real.rpow_pos_of_pos hp_pos _).ne' hden.ne', Real.log_rpow hp_pos]

private lemma hasDerivAt_log_kirchhoffLamP {p : ℕ} {s : ℝ} (hp : p.Prime) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => (t - 1) * Real.log (p : ℝ) - Real.log ((2 : ℝ) ^ t - 1))
      (Real.log (p : ℝ) - (2 : ℝ) ^ s * Real.log 2 / ((2 : ℝ) ^ s - 1)) s := by
  have hden : (2 : ℝ) ^ s - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hs))
  have h1 : HasDerivAt (fun t : ℝ => (t - 1) * Real.log (p : ℝ)) (Real.log (p : ℝ)) s := by
    simpa using ((hasDerivAt_id s).sub_const 1).mul_const (Real.log (p : ℝ))
  have h2 : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t - 1) ((2 : ℝ) ^ s * Real.log 2) s := by
    have := (hasDerivAt_id s).const_rpow (by norm_num : (0 : ℝ) < 2)
    simpa [mul_comm, mul_one] using this.sub_const 1
  exact h1.sub (h2.log hden)

private lemma strictAntiOn_two_rpow_div_sub_one :
    StrictAntiOn (fun s : ℝ => (2 : ℝ) ^ s / ((2 : ℝ) ^ s - 1)) (Ioi 0) := by
  intro a ha b hb hab
  have ha2 : (1 : ℝ) < (2 : ℝ) ^ a := Real.one_lt_rpow (by norm_num) ha
  have hb2 : (1 : ℝ) < (2 : ℝ) ^ b := Real.one_lt_rpow (by norm_num) hb
  have hlt : (2 : ℝ) ^ a < (2 : ℝ) ^ b := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hab
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma strictConvexOn_log_kirchhoffLamP {p : ℕ} (hp : p.Prime) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ => Real.log (kirchhoffLamP p s)) := by
  let g : ℝ → ℝ := fun t => (t - 1) * Real.log (p : ℝ) - Real.log ((2 : ℝ) ^ t - 1)
  have hmono : StrictMonoOn (deriv g) (interior (Ioi (0 : ℝ))) := by
    intro a ha b hb hab
    rw [interior_Ioi] at ha hb
    rw [(hasDerivAt_log_kirchhoffLamP hp ha).deriv, (hasDerivAt_log_kirchhoffLamP hp hb).deriv]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hanti := strictAntiOn_two_rpow_div_sub_one ha hb hab
    have h1 : (2 : ℝ) ^ b * Real.log 2 / ((2 : ℝ) ^ b - 1) <
        (2 : ℝ) ^ a * Real.log 2 / ((2 : ℝ) ^ a - 1) := by
      simpa [mul_div_right_comm] using mul_lt_mul_of_pos_right hanti hl2
    linarith
  have hconv_g : StrictConvexOn ℝ (Ioi (0 : ℝ)) g :=
    hmono.strictConvexOn_of_deriv (convex_Ioi 0) fun s hs =>
      (hasDerivAt_log_kirchhoffLamP hp hs).continuousAt.continuousWithinAt
  exact hconv_g.congr fun s hs => (log_kirchhoffLamP_eq hp hs).symm

lemma kirchhoffLamP_lt_one_between {p : ℕ} {a b c : ℝ} (hp : p.Prime)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hla : kirchhoffLamP p a ≤ 1) (hlc : kirchhoffLamP p c ≤ 1) :
    kirchhoffLamP p b < 1 := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hconv := strictConvexOn_log_kirchhoffLamP hp
  set t : ℝ := (b - a) / (c - a)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))
  have ht1 : 0 < 1 - t := by
    rw [sub_pos, div_lt_one (sub_pos.mpr (hab.trans hbc))]; linarith
  have hcomb : (1 - t) • a + t • c = b := by
    simp only [smul_eq_mul, t]; field_simp [(sub_pos.mpr (hab.trans hbc)).ne']; ring
  have hlt := hconv.2 ha hc (ne_of_lt (hab.trans hbc)) ht1 ht0 (by ring)
  rw [hcomb] at hlt
  have hloga : Real.log (kirchhoffLamP p a) ≤ 0 :=
    Real.log_nonpos (kirchhoffLamP_pos hp ha).le hla
  have hlogc : Real.log (kirchhoffLamP p c) ≤ 0 :=
    Real.log_nonpos (kirchhoffLamP_pos hp hc).le hlc
  have hlogb : Real.log (kirchhoffLamP p b) < 0 := by
    simp only [smul_eq_mul] at hlt; nlinarith
  by_contra hge; push Not at hge
  linarith [Real.log_nonneg hge]

/-! ## 2. Sub-Unit Product Ceiling & All-`α > s_*(p)` Cutoff -/

lemma feketeKrasikovFloor_mul_lam_le_rpow {p : ℕ} {α t : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (ht0 : 0 < t) (htα : t ≤ α) :
    feketeKrasikovFloor p α * kirchhoffLamP p α ≤ (kirchhoffLamP p t) ^ (α / t) := by
  have hα : 0 < α := ht0.trans_le htα
  have hlam_pos : 0 < kirchhoffLamP p α := kirchhoffLamP_pos hp hα
  have hb := feketeKrasikovFloor_le_subunit_rpow_lam hp hp_odd hα (div_pos ht0 hα) ((div_le_one hα).mpr htα)
  have hm := mul_le_mul_of_nonneg_right hb hlam_pos.le
  rw [div_mul_cancel₀ _ hlam_pos.ne', mul_div_cancel₀ _ hα.ne', one_div_div] at hm
  exact hm

/-- For `p = 3` and every `α > 1`, `feketeKrasikovFloor 3 α * kirchhoffLamP 3 α < 1`,
and for `α ≥ 3 / 2`, it freezes exponentially at `λ_3(3 / 2) ^ ((2 / 3) * α)`. -/
theorem feketeKrasikovFloor_mul_lam_lt_one_of_gt_one_p3 {α : ℝ} (hα : 1 < α) :
    feketeKrasikovFloor 3 α * kirchhoffLamP 3 α < 1 := by
  have hp3 : Nat.Prime 3 := by decide
  have hodd3 : 3 % 2 = 1 := by decide
  set t : ℝ := min α (3 / 2)
  have ht1 : 1 < t := lt_min hα (by norm_num)
  have ht_lt2 : t < 2 := (min_le_right α (3 / 2)).trans_lt (by norm_num)
  have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  have ht_lt1 : kirchhoffLamP 3 t < 1 :=
    kirchhoffLamP_lt_one_between hp3 one_pos ht1 ht_lt2 hlam1.le kirchhoffLamP_three_at_two.le
  exact (feketeKrasikovFloor_mul_lam_le_rpow hp3 hodd3 (by linarith) (min_le_left _ _)).trans_lt
    (Real.rpow_lt_one (kirchhoffLamP_pos hp3 (by linarith)).le ht_lt1 (div_pos (by linarith) (by linarith)))

theorem feketeKrasikovFloor_p3_freezing_ge_three_halves {α : ℝ} (hα : 3 / 2 ≤ α) :
    feketeKrasikovFloor 3 α * kirchhoffLamP 3 α ≤
      (kirchhoffLamP 3 (3 / 2)) ^ ((2 / 3 : ℝ) * α) := by
  have hb := feketeKrasikovFloor_mul_lam_le_rpow (by decide : Nat.Prime 3) (by decide)
    (by norm_num : (0 : ℝ) < 3 / 2) hα
  exact hb.trans_eq (by congr 1; ring)

/-- For every prime `p ≥ 5`, its critical root `s_star ∈ (0, 1)` of `kirchhoffLamP p s = 1`,
and every `α > s_star`, `feketeKrasikovFloor p α * kirchhoffLamP p α < 1`. -/
theorem feketeKrasikovFloor_mul_lam_lt_one_of_gt_sStar {p : ℕ} {α s_star : ℝ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hs0 : 0 < s_star) (hs1 : s_star < 1)
    (hroot : kirchhoffLamP p s_star = 1) (hα : s_star < α) :
    feketeKrasikovFloor p α * kirchhoffLamP p α < 1 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set t : ℝ := (s_star + min α 1) / 2
  have hmin_gt : s_star < min α 1 := lt_min hα hs1
  have ht_gt : s_star < t := by dsimp [t]; linarith
  have ht_lt1 : t < 1 := by dsimp [t]; linarith [min_le_right α 1]
  have ht_leα : t ≤ α := by dsimp [t]; linarith [min_le_left α 1]
  have hlam1 : kirchhoffLamP p 1 = 1 := by unfold kirchhoffLamP; norm_num
  have hlt1 : kirchhoffLamP p t < 1 :=
    kirchhoffLamP_lt_one_between hp hs0 ht_gt ht_lt1 hroot.le hlam1.le
  exact (feketeKrasikovFloor_mul_lam_le_rpow hp hp_odd (hs0.trans ht_gt) ht_leα).trans_lt
    (Real.rpow_lt_one (kirchhoffLamP_pos hp (hs0.trans ht_gt)).le hlt1
      (div_pos (hs0.trans hα) (hs0.trans ht_gt)))

/-- No finite-level `KrasikovDualFeasible` certificate exists above `s_*(p)` for any odd prime `p`. -/
theorem no_krasikov_dual_feasible_above_sStar {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hlt : feketeKrasikovFloor p α * kirchhoffLamP p α < 1) :
    ∀ k : ℕ, 2 ≤ k → ¬ KrasikovDualFeasible p c k α := fun k hk hfeas => by
  have hiff := krasikov_exists_level_iff_zero_lp_and_fekete hp hp_odd hc hα
  have h1 : 1 < feketeKrasikovFloor p α * kirchhoffLamP p α :=
    hiff.2.2.mp (hiff.2.1.mp (hiff.1.mp ⟨k, hk, hfeas⟩))
  linarith

/-! ## 3. Exact Kahane-Peyriere / Derrida-Spohn Critical Curve `α_KP(p)` -/

/-- Exact derivative numerator of `q ↦ q⁻¹ * log (kirchhoffLamP p q)`:
`ψ_p(α) = log p + log (2^α - 1) - (α * 2^α * log 2) / (2^α - 1)`. -/
def kpDerivP (p : ℕ) (α : ℝ) : ℝ :=
  Real.log (p : ℝ) + Real.log ((2 : ℝ) ^ α - 1) -
    (α * (2 : ℝ) ^ α * Real.log 2) / ((2 : ℝ) ^ α - 1)

lemma kpDerivP_at_one {p : ℕ} (hp : p.Prime) : kpDerivP p 1 = Real.log ((p : ℝ) / 4) := by
  unfold kpDerivP
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [Real.rpow_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, add_zero, div_one, one_mul,
      Real.log_div hp_pos.ne' (by norm_num : (4 : ℝ) ≠ 0),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast; ring

lemma kpDerivP_at_one_neg_iff_three {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    kpDerivP p 1 < 0 ↔ p = 3 := by
  rw [kpDerivP_at_one hp]
  constructor
  · intro hlt
    have hp4_r : (p : ℝ) / 4 < 1 := by
      by_contra hge; push Not at hge; linarith [Real.log_nonneg hge]
    have hp4 : p < 4 := by exact_mod_cast (by linarith : (p : ℝ) < 4)
    have hp2 : 2 ≤ p := hp.two_le
    omega
  · rintro rfl; exact Real.log_neg (by norm_num) (by norm_num)

private lemma hasDerivAt_kpDerivP {p : ℕ} {α : ℝ} (hα : 0 < α) :
    HasDerivAt (kpDerivP p)
      (α * (2 : ℝ) ^ α * (Real.log 2) ^ 2 / ((2 : ℝ) ^ α - 1) ^ 2) α := by
  have hden_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)
  have hden : (2 : ℝ) ^ α - 1 ≠ 0 := hden_pos.ne'
  have h2a : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t) ((2 : ℝ) ^ α * Real.log 2) α := by
    simpa [mul_comm, mul_one] using (hasDerivAt_id α).const_rpow (by norm_num : (0 : ℝ) < 2)
  have hsub : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t - 1) ((2 : ℝ) ^ α * Real.log 2) α :=
    h2a.sub_const 1
  have hlog : HasDerivAt (fun t : ℝ => Real.log (p : ℝ) + Real.log ((2 : ℝ) ^ t - 1))
      ((2 : ℝ) ^ α * Real.log 2 / ((2 : ℝ) ^ α - 1)) α := by
    simpa only [zero_add] using (hsub.log hden).const_add (Real.log (p : ℝ))
  have hnum : HasDerivAt (fun t : ℝ => t * (2 : ℝ) ^ t * Real.log 2)
      (((2 : ℝ) ^ α + α * ((2 : ℝ) ^ α * Real.log 2)) * Real.log 2) α := by
    have hmul := (hasDerivAt_id α).mul h2a
    simpa [one_mul, add_comm] using hmul.mul_const (Real.log 2)
  have hq := hlog.sub (hnum.div hsub hden)
  refine hq.congr_deriv ?_
  field_simp [hden]
  ring

lemma kpDerivP_strictMonoOn (p : ℕ) : StrictMonoOn (kpDerivP p) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun α hα => (hasDerivAt_kpDerivP hα).continuousAt.continuousWithinAt
  · intro α hα
    have hα0 : 0 < α := by rwa [interior_Ioi] at hα
    rw [(hasDerivAt_kpDerivP hα0).deriv]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hden_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα0)
    positivity

private lemma hasDerivAt_inv_mul_log_lam {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) :
    HasDerivAt (fun t : ℝ => Real.log (kirchhoffLamP p t) / t) (kpDerivP p α / α ^ 2) α := by
  let g : ℝ → ℝ := fun t => (t - 1) * Real.log (p : ℝ) - Real.log ((2 : ℝ) ^ t - 1)
  have hgd := hasDerivAt_log_kirchhoffLamP hp hα
  have hq := hgd.div (hasDerivAt_id α) hα.ne'
  have hcongr : (fun t : ℝ => g t / t) =ᶠ[nhds α] (fun t : ℝ => Real.log (kirchhoffLamP p t) / t) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hα) fun t ht => by
      dsimp [g]; rw [log_kirchhoffLamP_eq hp ht]
  refine (hq.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  unfold kpDerivP; dsimp [g]
  have hden : (2 : ℝ) ^ α - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα))
  field_simp [hα.ne', hden]; ring

/-- Existence, uniqueness, sign separation, and prime dichotomy of the Kahane-Peyriere
critical exponent `α_KP(p) > 0` for every odd prime `p ≥ 3`. -/
theorem exists_unique_alphaKP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ∃ α_kp : ℝ, 0 < α_kp ∧ kpDerivP p α_kp = 0 ∧
      (∀ α : ℝ, 0 < α → α < α_kp → kpDerivP p α < 0) ∧
      (∀ α : ℝ, α_kp < α → 0 < kpDerivP p α) ∧
      (p = 3 → 1 < α_kp) ∧ (5 ≤ p → α_kp < 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Find a small point `a > 0` with `kpDerivP p a < 0`
  have hsmall : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ kpDerivP p a < 0 := by
    have hlim : Tendsto (fun t : ℝ => (2 : ℝ) ^ t - 1) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun t : ℝ => (2 : ℝ) ^ t - 1) :=
        (continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))).sub continuous_const
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlt_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
        (2 : ℝ) ^ t - 1 < Real.exp (-(Real.log (p : ℝ) + 1)) :=
      hlim.eventually (gt_mem_nhds (Real.exp_pos _))
    have hmem := (hlt_ev.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
    rcases hmem with ⟨a, hda, ha0, ha1⟩
    have hden_pos : 0 < (2 : ℝ) ^ a - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha0)
    have hlog_lt : Real.log ((2 : ℝ) ^ a - 1) < -(Real.log (p : ℝ) + 1) := by
      simpa [Real.log_exp] using Real.log_lt_log hden_pos hda
    have hfrac_nn : 0 ≤ a * (2 : ℝ) ^ a * Real.log 2 / ((2 : ℝ) ^ a - 1) := by positivity
    exact ⟨a, ha0, ha1, by unfold kpDerivP; linarith⟩
  -- Find a large point `b > 1` with `kpDerivP p b > 0` using `ψ_p(b) = log p + log(1 - 2^{-b}) - b log 2 / (2^b - 1)`
  have hlarge : ∃ b : ℝ, 1 < b ∧ 0 < kpDerivP p b := by
    set b : ℝ := max 2 (10 / Real.log 2)
    have hb2 : 2 ≤ b := le_max_left _ _
    have hb_big : 10 ≤ b * Real.log 2 := by
      have := le_max_right (2 : ℝ) (10 / Real.log 2)
      exact (div_le_iff₀ hl2).mp this
    refine ⟨b, by linarith, ?_⟩
    have h2b_eq : (2 : ℝ) ^ b = Real.exp (b * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have h2b_ge : 1 + b * Real.log 2 + (b * Real.log 2) ^ 2 / 2 ≤ (2 : ℝ) ^ b := by
      rw [h2b_eq]
      have hx : 0 ≤ b * Real.log 2 := by linarith
      have := Real.sum_le_exp_of_nonneg hx 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hden_pos : 0 < (2 : ℝ) ^ b - 1 := by nlinarith
    have h2b_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ b := by nlinarith
    have hlog_sub : Real.log ((2 : ℝ) ^ b - 1) - b * Real.log 2 ≥ -Real.log 2 := by
      have hhalf : (2 : ℝ) ^ b / 2 ≤ (2 : ℝ) ^ b - 1 := by linarith
      have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ b / 2) hhalf
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num)] at hl
      linarith
    have hfrac_le : b * Real.log 2 / ((2 : ℝ) ^ b - 1) ≤ 1 / 5 := by
      rw [div_le_iff₀ hden_pos]; nlinarith
    have hrewrite : kpDerivP p b =
        Real.log (p : ℝ) + (Real.log ((2 : ℝ) ^ b - 1) - b * Real.log 2) -
          b * Real.log 2 / ((2 : ℝ) ^ b - 1) := by
      unfold kpDerivP
      have h1 : b * (2 : ℝ) ^ b * Real.log 2 / ((2 : ℝ) ^ b - 1) =
          b * Real.log 2 + b * Real.log 2 / ((2 : ℝ) ^ b - 1) := by
        field_simp [hden_pos.ne']; ring
      linarith
    have hlogp_ge3 : Real.log 3 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by
        have hp2 := hp.two_le
        have : 3 ≤ p := by omega
        exact_mod_cast this)
    have hlog32_gt : (1 / 3 : ℝ) < Real.log 3 - Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have hlt : (1 : ℝ) < Real.log (((3 / 2 : ℝ)) ^ (3 : ℕ)) := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have := Real.exp_one_lt_d9
        norm_num at this ⊢; linarith
      rw [Real.log_pow] at hlt; push_cast at hlt; linarith
    rw [hrewrite]; linarith
  obtain ⟨a, ha0, ha1, hfa⟩ := hsmall
  obtain ⟨b, hb1, hfb⟩ := hlarge
  have hcont : ContinuousOn (kpDerivP p) (Icc a b) := fun α hα =>
    (hasDerivAt_kpDerivP (ha0.trans_le hα.1)).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Icc (kpDerivP p a) (kpDerivP p b) := ⟨hfa.le, hfb.le⟩
  obtain ⟨α_kp, hmem, hroot⟩ := intermediate_value_Icc (ha1.trans hb1).le hcont h0_mem
  have hα0 : 0 < α_kp := ha0.trans_le hmem.1
  have hmono := kpDerivP_strictMonoOn p
  refine ⟨α_kp, hα0, hroot,
    fun α h0 hlt => by simpa [hroot] using hmono h0 hα0 hlt,
    fun α hgt => by simpa [hroot] using hmono hα0 (hα0.trans hgt) hgt,
    fun hp3 => ?_, fun hp5 => ?_⟩
  · have h1 := (kpDerivP_at_one_neg_iff_three hp hp_odd).mpr hp3
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · linarith [hmono (Set.mem_Ioi.mpr hα0) (Set.mem_Ioi.mpr one_pos) hlt]
  · have h1 : 0 < kpDerivP p 1 := by
      rw [kpDerivP_at_one hp]
      have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      exact Real.log_pos (by linarith)
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · linarith
    · linarith [hmono (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hα0) hlt]

/-- Exponential freezing for all `α ≥ α_KP(p)`. -/
theorem feketeKrasikovFloor_mul_lam_freezing_of_ge_alphaKP {p : ℕ} {α_kp α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα_kp : 0 < α_kp) (hge : α_kp ≤ α) :
    feketeKrasikovFloor p α * kirchhoffLamP p α ≤
      ((kirchhoffLamP p α_kp) ^ (1 / α_kp)) ^ α := by
  have hb := feketeKrasikovFloor_mul_lam_le_rpow hp hp_odd hα_kp hge
  refine hb.trans_eq ?_
  rw [← Real.rpow_mul (kirchhoffLamP_pos hp hα_kp).le]
  congr 1; ring

end

end CollatzAnalytic.KrasikovKahanePeyriereFreezingBase

/- APAF Bioinformatics | KrasikovKahanePeyriereFreezingBase.lean | Approved | 2026-12-24 -/
