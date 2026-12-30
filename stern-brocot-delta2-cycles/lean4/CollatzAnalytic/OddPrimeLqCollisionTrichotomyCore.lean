/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Odd-Prime `L^q`-Collision Threshold, Unique `p = 5` `L^2` Supercriticality, and `T_m` Parseval Decomposition

Standalone pure-Mathlib core module for `SB #731` (zero legacy hub imports, zero `MeasureTheory`,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`; `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`).
- For `p = 3, α = 1`, Theorem 2 recovers `q_*(3) = 2`, matching **Naoufal El Jaouhari's**
  `MainTheoremB` (`neljaouh/uniform-syracuse-atoms-lean`, `doi:10.5281/zenodo.23377671`).
- Twin-root balance `2^α - 1 = p^(α - 1)` links to **Maxwell Siegel & Rory O'Dwyer** (`arXiv:2609.33018`).
- Unconditional `L^2` boundedness for `p ≥ 11` is explicitly NOT claimed.
-/

namespace CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore

noncomputable section

open scoped BigOperators Classical
open Real Set
open CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase

export CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase (
  sum_rpow_le_rpow_sum jensen_rpow_mean_ge periodic_geom_rpow_sum_ge
  cQDiag_eq_lam_ratio klCycleSum_lq_superadditive statSyracuseDensity_lq_exp_lower_bound
)

/-! ## 3. Theorem 2: Exact Closed-Form Threshold `q_*(p) = 1 / s_*(p)` -/

private def twinPhi (p α : ℝ) : ℝ := Real.log ((2 : ℝ) ^ α - 1) + (1 - α) * Real.log p
private def twinDPhi (p α : ℝ) : ℝ := gammaAlpha α * Real.log 2 - Real.log p

private lemma hasDerivAt_twinPhi (p α : ℝ) (hα : 0 < α) : HasDerivAt (twinPhi p) (twinDPhi p α) α := by
  have h2pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα)
  have hpow : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x - 1) ((2 : ℝ) ^ α * Real.log 2) α := by
    have he : HasDerivAt (fun x : ℝ => Real.exp (Real.log 2 * x) - 1) (Real.exp (Real.log 2 * α) * Real.log 2) α :=
      ((Real.hasDerivAt_exp (Real.log 2 * α)).comp α ((hasDerivAt_id α).const_mul (Real.log 2))).sub_const 1
        |>.congr_deriv (by ring)
    have hfeq : (fun x : ℝ => Real.exp (Real.log 2 * x) - 1) = fun x : ℝ => (2 : ℝ) ^ x - 1 := by funext x; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hfeq, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at he; exact he
  exact ((hpow.log h2pos.ne').fun_add (by simpa using ((hasDerivAt_const α (1 : ℝ)).fun_sub (hasDerivAt_id α)).mul_const (Real.log p))).congr_deriv (by unfold twinDPhi gammaAlpha; ring)

private lemma twinDPhi_strictAntiOn (p : ℝ) : StrictAntiOn (twinDPhi p) (Set.Ioi 0) := fun x hx y _ hxy => by
  have h2x : (1 : ℝ) < (2 : ℝ) ^ x := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hx
  have hlt : (2 : ℝ) ^ x < (2 : ℝ) ^ y := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hxy
  have hgx : gammaAlpha x = 1 + 1 / ((2 : ℝ) ^ x - 1) := by unfold gammaAlpha; field_simp [sub_ne_zero.mpr h2x.ne']; ring
  have hgy : gammaAlpha y = 1 + 1 / ((2 : ℝ) ^ y - 1) := by unfold gammaAlpha; field_simp [sub_ne_zero.mpr (by linarith : (2 : ℝ) ^ y ≠ 1)]; ring
  unfold twinDPhi; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2),
    one_div_lt_one_div_of_lt (by linarith : 0 < (2 : ℝ) ^ x - 1) (by linarith : (2 : ℝ) ^ x - 1 < (2 : ℝ) ^ y - 1)]

private lemma twinPhi_sign_trichotomy {p x₁ x₂ x : ℝ} (hx₁ : 0 < x₁) (h12 : x₁ < x₂)
    (hz1 : twinPhi p x₁ = 0) (hz2 : twinPhi p x₂ = 0) (hx : 0 < x) :
    (twinPhi p x = 0 ↔ x = x₁ ∨ x = x₂) ∧ (0 < twinPhi p x ↔ x₁ < x ∧ x < x₂) ∧ (twinPhi p x < 0 ↔ x < x₁ ∨ x₂ < x) := by
  obtain ⟨c, ⟨h1c, hc2⟩, hdc⟩ := exists_hasDerivAt_eq_zero h12
    (fun z hz => (hasDerivAt_twinPhi p z (lt_of_lt_of_le hx₁ hz.1)).continuousAt.continuousWithinAt)
    (hz1.trans hz2.symm) (fun z hz => hasDerivAt_twinPhi p z (lt_trans hx₁ hz.1))
  have hc_pos : 0 < c := lt_trans hx₁ h1c
  have hinc : StrictMonoOn (twinPhi p) (Set.Ioc 0 c) := strictMonoOn_of_deriv_pos (convex_Ioc 0 c)
    (fun z hz => (hasDerivAt_twinPhi p z hz.1).continuousAt.continuousWithinAt)
    (fun z hz => by rw [interior_Ioc] at hz; rw [(hasDerivAt_twinPhi p z hz.1).deriv]; linarith [twinDPhi_strictAntiOn p hz.1 hc_pos hz.2])
  have hdec : StrictAntiOn (twinPhi p) (Set.Ici c) := strictAntiOn_of_deriv_neg (convex_Ici c)
    (fun z hz => (hasDerivAt_twinPhi p z (lt_of_lt_of_le hc_pos hz)).continuousAt.continuousWithinAt)
    (fun z hz => by rw [interior_Ici] at hz; rw [(hasDerivAt_twinPhi p z (lt_trans hc_pos hz)).deriv]; linarith [twinDPhi_strictAntiOn p hc_pos (lt_trans hc_pos hz) hz])
  have hpos : 0 < twinPhi p x ↔ x₁ < x ∧ x < x₂ := by
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
    · by_contra hle; push Not at hle; rcases hle.eq_or_lt with rfl | hlt
      · linarith
      · linarith [hinc ⟨hx, by linarith⟩ ⟨hx₁, h1c.le⟩ hlt]
    · by_contra hge; push Not at hge; rcases hge.eq_or_lt with rfl | hgt
      · linarith
      · linarith [hdec hc2.le (le_of_lt (lt_trans hc2 hgt)) hgt]
    · by_cases hxc : x ≤ c
      · linarith [hinc ⟨hx₁, h1c.le⟩ ⟨hx, hxc⟩ h1]
      · linarith [hdec (show c ≤ x by linarith) hc2.le h2]
  have hneg : twinPhi p x < 0 ↔ x < x₁ ∨ x₂ < x := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hno; push Not at hno
      rcases hno.1.eq_or_lt with rfl | h1; · linarith
      rcases hno.2.eq_or_lt with rfl | h2; · linarith
      linarith [hpos.mpr ⟨h1, h2⟩]
    · rcases h with h1 | h2
      · linarith [hinc ⟨hx, by linarith⟩ ⟨hx₁, h1c.le⟩ h1]
      · linarith [hdec hc2.le (hc2.le.trans h2.le) h2]
  have hzero : twinPhi p x = 0 ↔ x = x₁ ∨ x = x₂ := by
    refine ⟨fun h => ?_, fun h => by rcases h with rfl | rfl <;> assumption⟩
    by_contra hne; push Not at hne
    rcases lt_or_gt_of_ne hne.1 with h1 | h1; · linarith [hneg.mpr (Or.inl h1)]
    rcases lt_or_gt_of_ne hne.2 with h2 | h2; · linarith [hpos.mpr ⟨h1, h2⟩]
    linarith [hneg.mpr (Or.inr h2)]
  exact ⟨hzero, hpos, hneg⟩

private lemma kirchhoffLamP_eq_exp_neg_twinPhi {p : ℕ} {x : ℝ} (hp : p.Prime) (hx : 0 < x) :
    kirchhoffLamP p x = Real.exp (-twinPhi (p : ℝ) x) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2pos : 0 < (2 : ℝ) ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hx)
  unfold kirchhoffLamP twinPhi
  rw [show -(Real.log ((2 : ℝ) ^ x - 1) + (1 - x) * Real.log (p : ℝ)) = (x - 1) * Real.log (p : ℝ) - Real.log ((2 : ℝ) ^ x - 1) by ring,
    Real.exp_sub, Real.exp_log h2pos, mul_comm, ← Real.rpow_def_of_pos hp_pos]

/-- **Theorem 2:** Exact threshold `q_*(p) = 1 / s_*(p)` for `p ≥ 5`, recovering `q_*(3) = 2`
(El Jaouhari `MainTheoremB`, `doi:10.5281/zenodo.23377671`). -/
theorem cq_twin_threshold_trichotomy {p : ℕ} {α q : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hα0 : 0 < α) (hlam : kirchhoffLamP p α = 1) (hpair : (p = 3 ∧ α = 1) ∨ (5 ≤ p ∧ α < 1)) (hq : 1 ≤ q) :
    let qStar := if p = 3 then (2 : ℝ) else 1 / α
    (cQDiag (p : ℝ) α q = 1 ↔ q = 1 ∨ q = qStar) ∧ (cQDiag (p : ℝ) α q < 1 ↔ 1 < q ∧ q < qStar) ∧ (1 < cQDiag (p : ℝ) α q ↔ qStar < q) := by
  have _ := hp_odd; have hq_pos : 0 < q := by linarith
  have hqa_pos : 0 < q * α := mul_pos hq_pos hα0
  have hcq_eq : cQDiag (p : ℝ) α q = Real.exp (-twinPhi (p : ℝ) (q * α)) := by
    rw [cQDiag_eq_lam_ratio hp hα0 hq, hlam, Real.one_rpow, div_one, kirchhoffLamP_eq_exp_neg_twinPhi hp hqa_pos]
  have hz_α : twinPhi (p : ℝ) α = 0 := by
    have h := kirchhoffLamP_eq_exp_neg_twinPhi hp hα0; rw [hlam] at h
    have : -twinPhi (p : ℝ) α = 0 := (Real.exp_eq_one_iff (-twinPhi (p : ℝ) α)).mp h.symm
    linarith
  rw [hcq_eq, Real.exp_eq_one_iff, Real.exp_lt_one_iff, Real.one_lt_exp_iff]
  rcases hpair with ⟨rfl, rfl⟩ | ⟨hp5, hα1⟩
  · simp only [↓reduceIte, mul_one] at hz_α ⊢
    obtain ⟨hz, hpos, hneg⟩ := twinPhi_sign_trichotomy (p := (3 : ℝ)) one_pos (by norm_num) hz_α (by unfold twinPhi; norm_num : twinPhi (3 : ℝ) 2 = 0) hq_pos
    exact ⟨by rw [neg_eq_zero]; exact hz, by rw [neg_lt_zero]; exact hpos,
      by rw [neg_pos]; exact hneg.trans ⟨fun h => h.elim (fun h1 => by linarith) id, Or.inr⟩⟩
  · simp only [show p ≠ 3 by omega, ↓reduceIte]
    obtain ⟨hz, hpos, hneg⟩ := twinPhi_sign_trichotomy (p := (p : ℝ)) hα0 hα1 hz_α (by unfold twinPhi; norm_num : twinPhi (p : ℝ) 1 = 0) hqa_pos
    refine ⟨?_, ?_, ?_⟩
    · rw [neg_eq_zero, hz]; exact ⟨fun h => h.elim (fun h1 => Or.inl (mul_right_cancel₀ hα0.ne' (by linarith)))
        (fun h2 => Or.inr (by field_simp [hα0.ne']; linarith)), fun h => h.elim (fun h1 => Or.inl (by rw [h1, one_mul])) (fun h2 => Or.inr (by rw [h2]; field_simp [hα0.ne']))⟩
    · rw [neg_lt_zero, hpos]; exact ⟨fun ⟨h1, h2⟩ => ⟨by nlinarith, (lt_div_iff₀ hα0).mpr (by linarith)⟩, fun ⟨h1, h2⟩ => ⟨by nlinarith, by linarith [(lt_div_iff₀ hα0).mp h2]⟩⟩
    · rw [neg_pos, hneg]; exact ⟨fun h => h.elim (fun h1 => by exfalso; nlinarith) (fun h2 => (div_lt_iff₀ hα0).mpr (by linarith)), fun h => Or.inr (by linarith [(div_lt_iff₀ hα0).mp h])⟩

/-! ## 4. Theorem 3: Exact `3 + 2√2` Uniqueness of `p = 5` `L^2` Supercriticality -/

private lemma rpow_lt_of_pow_lt {a b e : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 ≤ b) (he : a ^ (e * n) < b ^ n) : a ^ e < b := by
  by_contra hge; push Not at hge; have hp := pow_le_pow_left₀ hb hge n; rw [← Real.rpow_natCast (a ^ e) n, ← Real.rpow_mul ha.le] at hp; linarith
private lemma lt_rpow_of_pow_lt {a b e : ℝ} {n : ℕ} (ha : 0 < a) (he : b ^ n < a ^ (e * n)) : b < a ^ e := by
  by_contra hge; push Not at hge; have hp := pow_le_pow_left₀ (Real.rpow_pos_of_pos ha e).le hge n; rw [← Real.rpow_natCast (a ^ e) n, ← Real.rpow_mul ha.le] at hp; linarith

private lemma twinPhi_five_11_17_neg : twinPhi 5 ((11 : ℝ) / 17) < 0 := by
  have h2 : (2 : ℝ) ^ ((11 : ℝ) / 17) < (83 : ℝ) / 53 := rpow_lt_of_pow_lt (by norm_num) (by norm_num) (n := 17) (by norm_num)
  have h5 : (30 : ℝ) / 53 < (5 : ℝ) ^ (((11 : ℝ) / 17) - 1) :=
    lt_rpow_of_pow_lt (by norm_num) (n := 17) (by push_cast; rw [show (((11 : ℝ) / 17) - 1) * 17 = -6 by norm_num]; norm_num)
  unfold twinPhi; have hl := Real.log_lt_log (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)))
    (by linarith : (2 : ℝ) ^ ((11 : ℝ) / 17) - 1 < (5 : ℝ) ^ (((11 : ℝ) / 17) - 1))
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at hl; linarith

theorem l2_unique_p5_supercritical_trichotomy {p : ℕ} {α : ℝ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hα0 : 0 < α) (hα1 : α < 1) (htwin : (2 : ℝ) ^ α - 1 = (p : ℝ) ^ (α - 1)) :
    cQDiag (p : ℝ) α 2 = (p : ℝ) ^ α / ((2 : ℝ) ^ α + 1) ∧ (1 < cQDiag (p : ℝ) α 2 ↔ p = 5) ∧ (p = 5 → (11 : ℝ) / 10 < cQDiag 5 α 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα0
  have hlam : kirchhoffLamP p α = 1 := by unfold kirchhoffLamP; rw [htwin, div_self (by linarith)]
  have hpa_eq : (p : ℝ) ^ α = (p : ℝ) * ((2 : ℝ) ^ α - 1) := by
    rw [htwin, show (p : ℝ) * (p : ℝ) ^ (α - 1) = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (α - 1) by simp, ← Real.rpow_add hp_pos]; congr 1; ring
  have hz_α : twinPhi (p : ℝ) α = 0 := by unfold twinPhi; have := congrArg Real.log htwin; rw [Real.log_rpow hp_pos] at this; linarith
  have hz1 : twinPhi (p : ℝ) 1 = 0 := by unfold twinPhi; norm_num
  have hp_odd : p % 2 = 1 := by rcases hp.eq_two_or_odd with rfl | ho; omega; exact ho
  have hiff_half : (1 : ℝ) < cQDiag (p : ℝ) α 2 ↔ (1 : ℝ) / 2 < α := by
    have htri := (cq_twin_threshold_trichotomy hp hp_odd hα0 hlam (Or.inr ⟨h5, hα1⟩) (by norm_num : (1 : ℝ) ≤ 2)).2.2
    simp only [show p ≠ 3 by omega, ↓reduceIte] at htri; rw [htri, div_lt_iff₀ hα0]; exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hhalf_iff_p5 : (1 : ℝ) / 2 < α ↔ p = 5 := by
    have hneg := (twinPhi_sign_trichotomy (p := (p : ℝ)) hα0 hα1 hz_α hz1 (by norm_num : (0 : ℝ) < 1 / 2)).2.2
    have hs2_gt1 : 1 < Real.sqrt 2 := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
    have hphi_half : twinPhi (p : ℝ) (1 / 2) < 0 ↔ (p : ℝ) < 3 + 2 * Real.sqrt 2 := by
      unfold twinPhi
      rw [← Real.sqrt_eq_rpow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show (1 / 2 : ℝ) * Real.log (p : ℝ) = Real.log (Real.sqrt (p : ℝ)) by rw [Real.sqrt_eq_rpow, Real.log_rpow hp_pos],
        ← Real.log_mul (by linarith) (Real.sqrt_pos.mpr hp_pos).ne', mul_comm, Real.log_neg_iff (mul_pos (Real.sqrt_pos.mpr hp_pos) (by linarith))]
      have hsq : (Real.sqrt 2 + 1) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hinv : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hs : Real.sqrt (p : ℝ) < Real.sqrt 2 + 1 := by
          have := mul_lt_mul_of_pos_right h (by linarith : 0 < Real.sqrt 2 + 1)
          rw [mul_assoc, hinv, mul_one, one_mul] at this; exact this
        nlinarith [Real.sq_sqrt hp_pos.le, Real.sqrt_nonneg (p : ℝ)]
      · have hs : Real.sqrt (p : ℝ) < Real.sqrt 2 + 1 := by nlinarith [Real.sq_sqrt hp_pos.le, Real.sqrt_nonneg 2]
        have := mul_lt_mul_of_pos_right hs (by linarith : 0 < Real.sqrt 2 - 1)
        rwa [mul_comm (Real.sqrt 2 + 1), hinv] at this
    refine ⟨fun h => ?_, fun h => by subst h; rcases hneg.mp (hphi_half.mpr (by linarith : (5 : ℝ) < 3 + 2 * Real.sqrt 2)) with h | h <;> linarith⟩
    have h3s : 3 + 2 * Real.sqrt 2 < (6 : ℝ) := by
      have hs2 : Real.sqrt 2 < (3 : ℝ) / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      linarith
    have hp6 : p < 6 := by exact_mod_cast (hphi_half.mp (hneg.mpr (Or.inl h))).trans h3s
    omega
  refine ⟨by rw [cQDiag_two_eq hα0, hpa_eq], hiff_half.trans hhalf_iff_p5, ?_⟩
  rintro rfl
  have hα_gt : (11 : ℝ) / 17 < α := by
    rcases (twinPhi_sign_trichotomy hα0 hα1 hz_α hz1 (by norm_num : (0 : ℝ) < 11 / 17)).2.2.mp twinPhi_five_11_17_neg with h | h
    · exact h
    · linarith
  have h2a_gt : (61 : ℝ) / 39 < (2 : ℝ) ^ α := (lt_rpow_of_pow_lt (by norm_num) (n := 17) (by norm_num)).trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα_gt)
  rw [cQDiag_two_eq hα0, lt_div_iff₀ (by linarith)]; linarith

/-! ## 5. Theorem 4: Two-Map `L^2` Energy Identity, `T_m` Affine-Shift Expansion, and CS Ceiling -/

theorem klCycleSum_l2_two_map_energy_identity_standalone {p k : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (hα : 0 < α) :
    let g := fun r => klCycleSum p c k α f r / kirchhoffLamP p α
    primeHaarMean p k (fun r => (g r) ^ 2) = cQDiag (p : ℝ) α 2 * primeHaarMean p (k - 1) (fun w => (f w) ^ 2) +
      (2 / ((2 : ℝ) ^ α + 1)) * primeHaarMean p (k - 1) (fun w => g (mul2ModP p k (oddChildModP p c k w)) * f w) := by
  intro g; set a := (2 : ℝ) ^ (-α); have ha_lt1 : a < 1 := two_rpow_neg_lt_one hα
  have hsum_id : (1 - a ^ 2) * ∑ r ∈ coprimeModP p k, (g r) ^ 2 = ((p : ℝ) * (1 - a)) ^ 2 * ∑ w ∈ coprimeModP p (k - 1), (f w) ^ 2 +
      2 * a * (p : ℝ) * (1 - a) * ∑ w ∈ coprimeModP p (k - 1), g (mul2ModP p k (oddChildModP p c k w)) * f w := by
    have hsum := Finset.sum_congr rfl fun r hr => by
      have hrec := klCycleSum_two_map_recurrence (p := p) (k := k) (c := c) (α := α) (f := f) hp hp_odd hα hr
      change (g r) ^ 2 = a ^ 2 * (g (mul2ModP p k r)) ^ 2 + ((p : ℝ) * (1 - a)) ^ 2 * (dualCP p c k f r) ^ 2 +
        2 * a * (p : ℝ) * (1 - a) * (g (mul2ModP p k r) * dualCP p c k f r)
      change g r = a * g (mul2ModP p k r) + (p : ℝ) * (1 - a) * dualCP p c k f r at hrec; rw [hrec]; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hbij2 : ∑ r ∈ coprimeModP p k, (g (mul2ModP p k r)) ^ 2 = ∑ r ∈ coprimeModP p k, (g r) ^ 2 := by
      simpa [mul2ModP, mul2PowP] using sum_coprimeModP_mul2PowP (g := fun s => (g s) ^ 2) hp hp_odd (by omega) (j := 1)
    have hd2 := sum_coprimeModP_dualCP_mul (p := p) (k := k) (c := c) (f := f) (ψ := fun _ => 1) (φ := fun x => x ^ 2) hp hp_odd hc (by omega) (by norm_num)
    simp only [one_mul] at hd2
    have hcr := sum_coprimeModP_dualCP_mul (p := p) (k := k) (c := c) (f := f) (ψ := fun s => g (mul2ModP p k s)) (φ := id) hp hp_odd hc (by omega) rfl
    simp only [id] at hcr; rw [hbij2, hd2, hcr] at hsum; linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα
  have hc2_eq : (p : ℝ) * (1 - a) / (1 + a) = cQDiag (p : ℝ) α 2 := by
    rw [cQDiag_two_eq hα]; change (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) / (1 + (2 : ℝ) ^ (-α)) = _
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [h2pos.ne', (by linarith : (2 : ℝ) ^ α + 1 ≠ 0)]
  have hcx_eq : 2 * a / (1 + a) = 2 / ((2 : ℝ) ^ α + 1) := by
    change 2 * (2 : ℝ) ^ (-α) / (1 + (2 : ℝ) ^ (-α)) = _
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [h2pos.ne', (by linarith : (2 : ℝ) ^ α + 1 ≠ 0)]
  unfold primeHaarMean; rw [card_coprimeModP_succ hp hk, ← hc2_eq, ← hcx_eq]
  field_simp [(by exact_mod_cast hp.pos.ne' : (p : ℝ) ≠ 0),
    (by exact_mod_cast (card_coprimeModP_pos hp (by omega)).ne' : ((coprimeModP p (k - 1)).card : ℝ) ≠ 0),
    (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-α)] : 1 + a ≠ 0), (by linarith : 1 - a ≠ 0)]; nlinarith

private lemma orderOfTwoModP_pos {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) : 0 < orderOfTwoModP p := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := fun h => by have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); have := hp.two_le; omega
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, Nat.sub_pos_of_lt hp.one_lt, ZMod.pow_card_sub_one_eq_one h2ne⟩)

private lemma dualCP_mul2PowP_oddChildModP {p k j w : ℕ} {c : ℤ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) :
    dualCP p c k f (mul2PowP p k (j + 1) (oddChildModP p c k w)) =
      if orderOfTwoModP p ∣ (j + 1) then coprimeEval p (k - 1) f (affineShiftTm p c k ((j + 1) / orderOfTwoModP p) w) else 0 := by
  have : Fact p.Prime := ⟨hp⟩; set d1 := orderOfTwoModP p
  have hmod_child : (2 : ℤ) * (mul2PowP p k (j + 1) (oddChildModP p c k w) : ℤ) ≡ (2 : ℤ) ^ (j + 1) * ((p : ℤ) * w + c) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    have h1 : ((mul2PowP p k (j + 1) (oddChildModP p c k w) : ℕ) : ℤ) ≡ (2 : ℤ) ^ (j + 1) * (oddChildModP p c k w : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      unfold mul2PowP; rw [Int.natCast_emod]; simpa [Nat.cast_mul, Nat.cast_pow] using Int.mod_modEq ((2 ^ (j + 1) * oddChildModP p c k w : ℕ) : ℤ) ((p ^ k : ℕ) : ℤ)
    exact (h1.mul_left 2).trans (by
      rw [show (2 : ℤ) * ((2 : ℤ) ^ (j + 1) * (oddChildModP p c k w : ℤ)) = (2 : ℤ) ^ (j + 1) * ((2 : ℤ) * (oddChildModP p c k w : ℤ)) by ring]
      exact (two_mul_oddChildModP_modEq (p := p) (k := k) (r₀ := w) (c := c) hp hp_odd).mul_left ((2 : ℤ) ^ (j + 1)))
  by_cases hdvd : d1 ∣ (j + 1)
  · rw [ite_eq_left hdvd]
    have hmul_eq : ((j + 1) / d1) * d1 = j + 1 := Nat.div_mul_cancel hdvd
    have h1pow : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    have hp_dvd_2 : p ∣ 2 ^ (j + 1) - 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub h1pow]; push_cast
      have h2p : (2 : ZMod p) ^ (j + 1) = 1 := by
        rw [← hmul_eq, mul_comm, pow_mul]; change ((2 : ZMod p) ^ orderOf (2 : ZMod p)) ^ _ = 1; rw [pow_orderOf_eq_one, one_pow]
      simp [h2p])
    have hqp : (p : ℤ) * (((2 ^ (j + 1) - 1) / p : ℕ) : ℤ) = (2 : ℤ) ^ (j + 1) - 1 := by
      have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.mul_div_cancel' hp_dvd_2)
      rw [Nat.cast_mul, Nat.cast_sub h1pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h; exact h
    set w' := affineShiftTm p c k ((j + 1) / d1) w
    have hpos_k1 : (0 : ℤ) < ((p ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos (k - 1)
    have hw'_eq : (w' : ℤ) = (((2 ^ (j + 1) : ℕ) : ℤ) * w + (((2 ^ (j + 1) - 1) / p : ℕ) : ℤ) * c) % ((p ^ (k - 1) : ℕ) : ℤ) := by
      dsimp [w']; unfold affineShiftTm; dsimp only; rw [hmul_eq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpos_k1.ne')
    have hpk_eq : ((p ^ k : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast pow_split_succ (by omega : 1 ≤ k)
    have hchild_eq : mul2PowP p k (j + 1) (oddChildModP p c k w) = oddChildModP p c k w' := by
      have h3 : (p : ℤ) * w' + c ≡ (2 : ℤ) ^ (j + 1) * ((p : ℤ) * w + c) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
        rw [hw'_eq]; rcases Int.modEq_iff_dvd.mp (Int.mod_modEq (((2 ^ (j + 1) : ℕ) : ℤ) * w + (((2 ^ (j + 1) - 1) / p : ℕ) : ℤ) * c) ((p ^ (k - 1) : ℕ) : ℤ)) with ⟨q, hq⟩
        refine Int.modEq_iff_dvd.mpr ⟨q, ?_⟩
        rw [hpk_eq]
        have hqp_c : (p : ℤ) * (((2 ^ (j + 1) - 1) / p : ℕ) : ℤ) * c = ((2 : ℤ) ^ (j + 1) - 1) * c := by rw [hqp]
        have hpm := congrArg (fun x => (p : ℤ) * x) hq; push_cast at hpm hqp_c ⊢
        linarith
      have hd_mul : ((p ^ k : ℕ) : ℤ) ∣ (2 : ℤ) * ((oddChildModP p c k w' : ℤ) - (mul2PowP p k (j + 1) (oddChildModP p c k w) : ℤ)) := by
        rcases Int.modEq_iff_dvd.mp ((hmod_child.trans h3.symm).trans (two_mul_oddChildModP_modEq (p := p) (k := k) (r₀ := w') (c := c) hp hp_odd).symm) with ⟨q, hq⟩
        exact ⟨q, by linarith⟩
      have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) (2 : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
        change Nat.Coprime (p ^ k) 2
        simpa only [pow_one] using (coprime_two_pow_p_pow hp_odd 1 k).symm
      have hnat : mul2PowP p k (j + 1) (oddChildModP p c k w) % p ^ k = oddChildModP p c k w' % p ^ k :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left hd_mul))
      rw [Nat.mod_eq_of_lt (by unfold mul2PowP; exact Nat.mod_lt _ (pow_pos hp.pos k)), Nat.mod_eq_of_lt (oddChildModP_lt hp)] at hnat; exact hnat
    rw [hchild_eq]; unfold coprimeEval; split_ifs with hw'
    · exact dualCP_apply_oddChildModP hp hp_odd (by omega) hw'
    · have hlt_w' : w' < p ^ (k - 1) := by
        have := Int.emod_lt_of_pos (((2 ^ (j + 1) : ℕ) : ℤ) * w + (((2 ^ (j + 1) - 1) / p : ℕ) : ℤ) * c) hpos_k1
        have := Int.emod_nonneg (((2 ^ (j + 1) : ℕ) : ℤ) * w + (((2 ^ (j + 1) - 1) / p : ℕ) : ℤ) * c) hpos_k1.ne'
        rw [← hw'_eq] at *; omega
      exact Finset.sum_eq_zero fun u hu => ite_eq_right fun heq => hw'
        ((eq_of_oddChildModP_eq hp hp_odd (by omega) (Finset.mem_range.mp (Finset.mem_filter.mp hu).1) hlt_w' heq) ▸ hu)
  · rw [ite_eq_right hdvd]; exact Finset.sum_eq_zero fun u _ => ite_eq_right fun heq => hdvd (by
      have h1 := hmod_child.of_dvd (show (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (by omega))
      have h2 := (two_mul_oddChildModP_modEq (p := p) (k := k) (r₀ := u) (c := c) hp hp_odd).of_dvd
        (show (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (by omega))
      rw [← heq] at h1; rcases Int.modEq_iff_dvd.mp (h1.symm.trans h2) with ⟨q, hq⟩
      have hc_nat : ¬ (p ∣ c.natAbs) := fun h => hc (Int.natCast_dvd.mpr h)
      have hcop_p : IsCoprime (p : ℤ) c := Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast]; exact hp.coprime_iff_not_dvd.mpr hc_nat)
      have hd2 : (p : ℤ) ∣ ((2 : ℤ) ^ (j + 1) - 1) :=
        hcop_p.dvd_of_dvd_mul_right ⟨(u : ℤ) - (2 : ℤ) ^ (j + 1) * w - q, by linarith⟩
      exact orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp (by
        have hz : ((((2 : ℤ) ^ (j + 1) - 1) : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd2
        push_cast at hz; exact hz)))

theorem klCycleSum_l2_affine_shift_tm_identity {p k : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (hα : 0 < α) :
    let D := Nat.totient (p ^ k); let d1 := orderOfTwoModP p
    let g := fun r => klCycleSum p c k α f r / kirchhoffLamP p α
    primeHaarMean p k (fun r => (g r) ^ 2) = cQDiag (p : ℝ) α 2 * (primeHaarMean p (k - 1) (fun w => (f w) ^ 2) +
      (2 / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))) * ∑ m ∈ Finset.Icc 1 (D / d1), (2 : ℝ) ^ (-(((m * d1 : ℕ) : ℝ) * α)) *
        primeHaarMean p (k - 1) (fun w => coprimeEval p (k - 1) f (affineShiftTm p c k m w) * f w)) := by
  intro D d1 g; have hd1_pos : 0 < d1 := orderOfTwoModP_pos hp hp_odd
  rw [klCycleSum_l2_two_map_energy_identity_standalone hp hp_odd hc hk hα]
  have hcoeff : ∀ m : ℕ, 1 ≤ m → (2 / ((2 : ℝ) ^ α + 1)) * (periodicGeomWt D (m * d1 - 1) α * (p : ℝ)) =
      cQDiag (p : ℝ) α 2 * ((2 / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))) * (2 : ℝ) ^ (-(((m * d1 : ℕ) : ℝ) * α))) := fun m hm => by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα
    have hexp : (2 : ℝ) ^ (-((m * d1 - 1 : ℕ) : ℝ) * α) = (2 : ℝ) ^ (-(((m * d1 : ℕ) : ℝ) * α)) * (2 : ℝ) ^ α := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_sub (Nat.mul_pos hm hd1_pos)]; ring_nf
    unfold periodicGeomWt; rw [cQDiag_two_eq hα, hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [h2pos.ne', (by linarith : (2 : ℝ) ^ α + 1 ≠ 0)]
  have hpt : ∀ w : ℕ, g (mul2ModP p k (oddChildModP p c k w)) =
      ∑ m ∈ Finset.Icc 1 (D / d1), periodicGeomWt D (m * d1 - 1) α * ((p : ℝ) * coprimeEval p (k - 1) f (affineShiftTm p c k m w)) := fun w => by
    change klCycleSum p c k α f _ / kirchhoffLamP p α = _
    have hsum_rw : ∑ j ∈ Finset.range D, periodicGeomWt D j α * ((p : ℝ) * dualCP p c k f (mul2PowP p k j (mul2ModP p k (oddChildModP p c k w)))) =
        ∑ j ∈ Finset.range D, if d1 ∣ (j + 1) then periodicGeomWt D j α * ((p : ℝ) * coprimeEval p (k - 1) f (affineShiftTm p c k ((j + 1) / d1) w)) else 0 :=
      Finset.sum_congr rfl fun j _ => by
        rw [show mul2ModP p k (oddChildModP p c k w) = mul2PowP p k 1 (oddChildModP p c k w) by simp [mul2ModP, mul2PowP],
          mul2PowP_add, dualCP_mul2PowP_oddChildModP hp hp_odd hc hk]
        split_ifs <;> ring
    rw [klCycleSum_div_lam_eq_periodic_sum hp hα, hsum_rw, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => (j + 1) / d1)
      (fun j hj => by rcases Finset.mem_filter.mp hj with ⟨hjR, hdv⟩; have := Finset.mem_range.mp hjR
                      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdv) hd1_pos, Nat.div_le_div_right (by omega)⟩)
      (fun j₁ h₁ j₂ h₂ heq => by
        have hmul := congrArg (· * d1) heq
        rw [Nat.div_mul_cancel (Finset.mem_filter.mp h₁).2, Nat.div_mul_cancel (Finset.mem_filter.mp h₂).2] at hmul
        exact Nat.succ_injective hmul)
      (fun m hm => by rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩; have hml := (Nat.le_div_iff_mul_le hd1_pos).mp hm2; have hmp := Nat.mul_pos hm1 hd1_pos
                      exact ⟨m * d1 - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨m, by rw [Nat.sub_add_cancel hmp, mul_comm]⟩⟩, by rw [Nat.sub_add_cancel hmp, Nat.mul_div_cancel m hd1_pos]⟩)
      (fun j hj => by have := Nat.div_mul_cancel (Finset.mem_filter.mp hj).2; rw [this, Nat.add_sub_cancel])
  have hcross : (2 / ((2 : ℝ) ^ α + 1)) * primeHaarMean p (k - 1) (fun w => g (mul2ModP p k (oddChildModP p c k w)) * f w) =
      cQDiag (p : ℝ) α 2 * ((2 / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))) * ∑ m ∈ Finset.Icc 1 (D / d1), (2 : ℝ) ^ (-(((m * d1 : ℕ) : ℝ) * α)) *
        primeHaarMean p (k - 1) (fun w => coprimeEval p (k - 1) f (affineShiftTm p c k m w) * f w)) := by
    unfold primeHaarMean; simp_rw [hpt, Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hstep : ∀ m ∈ Finset.Icc 1 (D / d1),
        ∑ w ∈ coprimeModP p (k - 1), (2 / ((2 : ℝ) ^ α + 1)) * (1 / ((coprimeModP p (k - 1)).card : ℝ) *
          (periodicGeomWt D (m * d1 - 1) α * ((p : ℝ) * coprimeEval p (k - 1) f (affineShiftTm p c k m w)) * f w)) =
        cQDiag (p : ℝ) α 2 * (2 / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))) * ((2 : ℝ) ^ (-(((m * d1 : ℕ) : ℝ) * α)) *
          (1 / ((coprimeModP p (k - 1)).card : ℝ) * ∑ w ∈ coprimeModP p (k - 1), coprimeEval p (k - 1) f (affineShiftTm p c k m w) * f w)) := fun m hm => by
      have hfac : ∑ w ∈ coprimeModP p (k - 1), (2 / ((2 : ℝ) ^ α + 1)) * (1 / ((coprimeModP p (k - 1)).card : ℝ) *
            (periodicGeomWt D (m * d1 - 1) α * ((p : ℝ) * coprimeEval p (k - 1) f (affineShiftTm p c k m w)) * f w)) =
          ((2 / ((2 : ℝ) ^ α + 1)) * (periodicGeomWt D (m * d1 - 1) α * (p : ℝ))) *
            (1 / ((coprimeModP p (k - 1)).card : ℝ) * ∑ w ∈ coprimeModP p (k - 1), coprimeEval p (k - 1) f (affineShiftTm p c k m w) * f w) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac, hcoeff m (Finset.mem_Icc.mp hm).1]; ring
    have hsw : ∑ m ∈ Finset.Icc 1 (D / d1), ∑ w ∈ coprimeModP p (k - 1),
          (2 / ((2 : ℝ) ^ α + 1)) * (1 / ((coprimeModP p (k - 1)).card : ℝ) *
            (periodicGeomWt D (m * d1 - 1) α * ((p : ℝ) * coprimeEval p (k - 1) f (affineShiftTm p c k m w)) * f w)) =
        cQDiag (p : ℝ) α 2 * ((2 / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))) *
          ∑ m ∈ Finset.Icc 1 (D / d1), (2 : ℝ) ^ (-(((m * d1 : ℕ) : ℝ) * α)) * (1 / ((coprimeModP p (k - 1)).card : ℝ) *
            ∑ w ∈ coprimeModP p (k - 1), coprimeEval p (k - 1) f (affineShiftTm p c k m w) * f w)) := by
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, mul_assoc]
    have hrhs_eq : ∑ m ∈ Finset.Icc 1 (D / d1), ∑ w ∈ coprimeModP p (k - 1),
          cQDiag (p : ℝ) α 2 * (2 / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) * ((2 : ℝ) ^ (-(((m * d1 : ℕ) : ℝ) * α)) *
            (1 / ((coprimeModP p (k - 1)).card : ℝ) * (coprimeEval p (k - 1) f (affineShiftTm p c k m w) * f w)))) =
        cQDiag (p : ℝ) α 2 * (2 / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) *
          ∑ m ∈ Finset.Icc 1 (D / d1), (2 : ℝ) ^ (-(((m * d1 : ℕ) : ℝ) * α)) * (1 / ((coprimeModP p (k - 1)).card : ℝ) *
            ∑ w ∈ coprimeModP p (k - 1), coprimeEval p (k - 1) f (affineShiftTm p c k m w) * f w)) := by
      simp_rw [← Finset.mul_sum]
    exact hsw.trans hrhs_eq.symm
  exact (congrArg (fun x => cQDiag (p : ℝ) α 2 * primeHaarMean p (k - 1) (fun w => (f w) ^ 2) + x) hcross).trans
    (mul_add _ _ _).symm

theorem klCycleSum_l2_cs_upper_bound_eq_p {p k : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (hα : 0 < α) :
    let g := fun r => klCycleSum p c k α f r / kirchhoffLamP p α
    primeHaarMean p k (fun r => (g r) ^ 2) ≤ (p : ℝ) * primeHaarMean p (k - 1) (fun w => (f w) ^ 2) := by
  intro g; set Eg := primeHaarMean p k (fun r => (g r) ^ 2); set Ef := primeHaarMean p (k - 1) (fun w => (f w) ^ 2)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hEg_nn : 0 ≤ Eg := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hEf_nn : 0 ≤ Ef := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsub_sum : ∑ w ∈ coprimeModP p (k - 1), (g (mul2ModP p k (oddChildModP p c k w))) ^ 2 ≤ ∑ r ∈ coprimeModP p k, (g r) ^ 2 := by
    have hinj : Set.InjOn (fun w => mul2ModP p k (oddChildModP p c k w)) (coprimeModP p (k - 1)) :=
      fun _ hw₁ _ hw₂ heq => oddChildModP_injOn hp hp_odd (by omega) hw₁ hw₂
        (mul2PowP_injOn (j := 1) hp_odd (oddChildModP_mem_coprimeModP hp hp_odd hc (by omega))
          (oddChildModP_mem_coprimeModP hp hp_odd hc (by omega)) (by simpa [mul2ModP, mul2PowP] using heq))
    rw [← Finset.sum_image (f := fun r => (g r) ^ 2) hinj]
    have hsub_mem : ∀ s ∈ (coprimeModP p (k - 1)).image (fun w => mul2ModP p k (oddChildModP p c k w)), s ∈ coprimeModP p k := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨w, _, rfl⟩
      have h1k : 1 ≤ k := by omega
      have hm := mul2PowP_mem_coprimeModP (j := 1) hp hp_odd h1k (oddChildModP_mem_coprimeModP (r₀ := w) hp hp_odd hc h1k)
      simpa [mul2ModP, mul2PowP] using hm
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_mem (fun _ _ _ => sq_nonneg _)
  have hcross_sq : (primeHaarMean p (k - 1) (fun w => g (mul2ModP p k (oddChildModP p c k w)) * f w)) ^ 2 ≤ (p : ℝ) * Eg * Ef := by
    unfold primeHaarMean; dsimp [Eg, Ef]; unfold primeHaarMean; rw [card_coprimeModP_succ hp hk]
    have hc_pos : (0 : ℝ) < ((coprimeModP p (k - 1)).card : ℝ) := by exact_mod_cast card_coprimeModP_pos hp (by omega)
    have hmul := (Finset.sum_mul_sq_le_sq_mul_sq (coprimeModP p (k - 1)) (fun w => g (mul2ModP p k (oddChildModP p c k w))) f).trans
      (mul_le_mul_of_nonneg_right hsub_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [mul_pow, show (1 / ((coprimeModP p (k - 1)).card : ℝ)) ^ 2 = ((p : ℝ) * (1 / ((p : ℝ) * ((coprimeModP p (k - 1)).card : ℝ)))) *
      (1 / ((coprimeModP p (k - 1)).card : ℝ)) by field_simp [hp_pos.ne', hc_pos.ne']]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = _ := by ring
  set u := Real.sqrt Eg; set v := Real.sqrt Ef; have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα
  have hcross_le : primeHaarMean p (k - 1) (fun w => g (mul2ModP p k (oddChildModP p c k w)) * f w) ≤ Real.sqrt (p : ℝ) * u * v := by
    have hsq : (Real.sqrt (p : ℝ) * u * v) ^ 2 = (p : ℝ) * Eg * Ef := by
      calc _ = (Real.sqrt (p : ℝ)) ^ 2 * u ^ 2 * v ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hp_pos.le, Real.sq_sqrt hEg_nn, Real.sq_sqrt hEf_nn]
    nlinarith [show 0 ≤ Real.sqrt (p : ℝ) * u * v by positivity]
  have hid : Eg = (p : ℝ) * ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1) * Ef +
      (2 / ((2 : ℝ) ^ α + 1)) * primeHaarMean p (k - 1) (fun w => g (mul2ModP p k (oddChildModP p c k w)) * f w) := by
    have h := klCycleSum_l2_two_map_energy_identity_standalone (p := p) (k := k) (c := c) (α := α) (f := f) hp hp_odd hc hk hα
    rwa [cQDiag_two_eq hα] at h
  have hfac : (u - Real.sqrt (p : ℝ) * v) * (u + ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1) * Real.sqrt (p : ℝ) * v) ≤ 0 := by
    have hsqp : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
    have hpoly : (u - Real.sqrt (p : ℝ) * v) * (u + ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1) * Real.sqrt (p : ℝ) * v) =
        u ^ 2 - (p : ℝ) * ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1) * v ^ 2 - (2 / ((2 : ℝ) ^ α + 1)) * (Real.sqrt (p : ℝ) * u * v) := by
      have hd : (2 : ℝ) ^ α + 1 ≠ 0 := by linarith
      field_simp [hd]
      calc (u - Real.sqrt (p : ℝ) * v) * (u * ((2 : ℝ) ^ α + 1) + Real.sqrt (p : ℝ) * v * ((2 : ℝ) ^ α - 1))
          = u ^ 2 * ((2 : ℝ) ^ α + 1) - (Real.sqrt (p : ℝ)) ^ 2 * v ^ 2 * ((2 : ℝ) ^ α - 1) - 2 * Real.sqrt (p : ℝ) * u * v := by ring
        _ = u ^ 2 * ((2 : ℝ) ^ α + 1) - v ^ 2 * ((2 : ℝ) ^ α - 1) * (p : ℝ) - u * Real.sqrt (p : ℝ) * v * 2 := by rw [hsqp]; ring
    rw [hpoly, Real.sq_sqrt hEg_nn, Real.sq_sqrt hEf_nn]
    linarith [mul_le_mul_of_nonneg_left hcross_le (by positivity : (0 : ℝ) ≤ 2 / ((2 : ℝ) ^ α + 1))]
  have hu_le : u ≤ Real.sqrt (p : ℝ) * v := by
    by_contra hgt; push Not at hgt
    have : 0 ≤ ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1) * Real.sqrt (p : ℝ) * v :=
      mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    nlinarith [lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hgt]
  calc Eg = u ^ 2 := (Real.sq_sqrt hEg_nn).symm
    _ ≤ (Real.sqrt (p : ℝ) * v) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu_le 2
    _ = (p : ℝ) * Ef := by rw [mul_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt hEf_nn]

/-- **Theorem 4d (Strictly Conditional):** Uniform `L^2` boundedness under uniform `T_m` correlation bound. -/
theorem uniform_l2_bounded_of_shift_corr_bound {C2 r ρmax Δ0 E0 : ℝ} {Kseq : ℕ → ℕ}
    {Δ : ℕ → ℝ} {corr : ℕ → ℕ → ℝ} {M0 : ℕ}
    (hC2_pos : 0 < C2) (hC2_lt1 : C2 < 1) (hr_pos : 0 < r) (hr_lt1 : r < 1)
    (hρ_nn : 0 ≤ ρmax) (hρ_lt : ρmax < ((1 - C2) / (2 * C2)) * ((1 - r) / r))
    (hΔ_nn : ∀ M, M0 ≤ M → 0 ≤ Δ M) (hΔ0 : Δ M0 ≤ Δ0) (hK_ge : ∀ M, M0 ≤ M → 1 ≤ Kseq M)
    (hK_small : ∀ M, M0 ≤ M → 2 * C2 * r ^ Kseq M / (1 - r ^ Kseq M) ≤ (1 - C2 * (1 + 2 * ρmax * r / (1 - r))) / 2)
    (hrec : ∀ M, M0 ≤ M → Δ (M + 1) = C2 * (Δ M + (2 / (1 - r ^ Kseq M)) * (∑ m ∈ Finset.Icc 1 (Kseq M - 1), r ^ m * corr M m + r ^ Kseq M * Δ M)))
    (hcorr : ∀ M, M0 ≤ M → ∀ m ∈ Finset.Icc 1 (Kseq M - 1), corr M m ≤ ρmax * Δ M) :
    ∃ γ : ℝ, γ < 1 ∧ 0 < γ ∧ (∀ M, M0 ≤ M → Δ (M + 1) ≤ γ * Δ M) ∧ (∀ n : ℕ, E0 + ∑ j ∈ Finset.range n, Δ (M0 + j) ≤ E0 + Δ0 / (1 - γ)) := by
  have _ := hC2_lt1; set γ0 := C2 * (1 + 2 * ρmax * r / (1 - r)) with hγ0_def
  have hγ0_pos : 0 < γ0 := by rw [hγ0_def]; exact mul_pos hC2_pos (by linarith [div_nonneg (show 0 ≤ 2 * ρmax * r by nlinarith) (show 0 ≤ 1 - r by linarith)])
  have hγ0_lt1 : γ0 < 1 := by
    have hmul := mul_lt_mul_of_pos_right hρ_lt (div_pos hr_pos (by linarith : 0 < 1 - r))
    rw [mul_assoc, div_mul_div_cancel₀ hr_pos.ne', div_self (by linarith : 1 - r ≠ 0), mul_one] at hmul
    have h2 := mul_lt_mul_of_pos_left hmul (by linarith : 0 < 2 * C2); rw [mul_div_cancel₀ _ (by linarith : 2 * C2 ≠ 0)] at h2
    rw [hγ0_def]; linarith [show C2 * (1 + 2 * ρmax * r / (1 - r)) = C2 + 2 * C2 * (ρmax * (r / (1 - r))) by ring]
  set γ := (1 + γ0) / 2 with hγ_def
  have hγ_pos : 0 < γ := by rw [hγ_def]; linarith
  have hγ_lt1 : γ < 1 := by rw [hγ_def]; linarith
  have hstep : ∀ M, M0 ≤ M → Δ (M + 1) ≤ γ * Δ M := fun M hM => by
    have hK1 : 1 ≤ Kseq M := hK_ge M hM
    have h1rK : 0 < 1 - r ^ Kseq M := by linarith [pow_lt_one₀ hr_pos.le hr_lt1 (by omega : Kseq M ≠ 0)]
    have hsum_le : ∑ m ∈ Finset.Icc 1 (Kseq M - 1), r ^ m * corr M m ≤ ρmax * Δ M * (r * (1 - r ^ Kseq M) / (1 - r)) := by
      have h1 : ∑ m ∈ Finset.Icc 1 (Kseq M - 1), r ^ m * corr M m ≤ ρmax * Δ M * ∑ m ∈ Finset.Icc 1 (Kseq M - 1), r ^ m := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m hm => by linarith [mul_le_mul_of_nonneg_left (hcorr M hM m hm) (pow_nonneg hr_pos.le m)]
      have hgeom : ∑ m ∈ Finset.Icc 1 (Kseq M - 1), r ^ m = r * (1 - r ^ (Kseq M - 1)) / (1 - r) := by
        have hbij : ∑ m ∈ Finset.Icc 1 (Kseq M - 1), r ^ m = r * ∑ j ∈ Finset.range (Kseq M - 1), r ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_bij (fun m _ => m - 1)
            (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
            (fun _ h₁ _ h₂ h => by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
            (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
            (fun m hm => by rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1])
        rw [hbij, geom_sum_eq hr_lt1.ne]; field_simp [(by linarith : 1 - r ≠ 0), (by linarith : r - 1 ≠ 0)]; ring
      have hmono : r * (1 - r ^ (Kseq M - 1)) / (1 - r) ≤ r * (1 - r ^ Kseq M) / (1 - r) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hr_pos.le) (by linarith)
        have : r ^ Kseq M ≤ r ^ (Kseq M - 1) := by rw [show Kseq M = (Kseq M - 1) + 1 by omega, pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr_pos.le _) hr_lt1.le
        linarith
      exact h1.trans (by rw [hgeom]; exact mul_le_mul_of_nonneg_left hmono (mul_nonneg hρ_nn (hΔ_nn M hM)))
    rw [hrec M hM]
    calc _ ≤ C2 * (Δ M + (2 / (1 - r ^ Kseq M)) * (ρmax * Δ M * (r * (1 - r ^ Kseq M) / (1 - r)) + r ^ Kseq M * Δ M)) :=
          mul_le_mul_of_nonneg_left (by gcongr) hC2_pos.le
      _ = (γ0 + 2 * C2 * r ^ Kseq M / (1 - r ^ Kseq M)) * Δ M := by rw [hγ0_def]; field_simp [h1rK.ne', (by linarith : 1 - r ≠ 0)]; ring
      _ ≤ γ * Δ M := mul_le_mul_of_nonneg_right (by rw [hγ_def]; linarith [hK_small M hM]) (hΔ_nn M hM)
  have hpow : ∀ j : ℕ, Δ (M0 + j) ≤ γ ^ j * Δ0 := fun j => by
    induction j with
    | zero => simpa using hΔ0
    | succ j ih => rw [show M0 + (j + 1) = (M0 + j) + 1 by omega, pow_succ']
                   exact (hstep (M0 + j) (by omega)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih hγ_pos.le)
  refine ⟨γ, hγ_lt1, hγ_pos, hstep, fun n => ?_⟩
  have hsum : ∑ j ∈ Finset.range n, Δ (M0 + j) ≤ Δ0 / (1 - γ) := by
    calc _ ≤ ∑ j ∈ Finset.range n, γ ^ j * Δ0 := Finset.sum_le_sum fun j _ => hpow j
      _ = ((1 - γ ^ n) / (1 - γ)) * Δ0 := by rw [← Finset.sum_mul, geom_sum_eq hγ_lt1.ne,
          show (γ ^ n - 1) / (γ - 1) = (1 - γ ^ n) / (1 - γ) by rw [div_eq_div_iff (by linarith) (by linarith)]; ring]
      _ ≤ (1 / (1 - γ)) * Δ0 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [pow_nonneg hγ_pos.le n]) (by linarith)) ((hΔ_nn M0 le_rfl).trans hΔ0)
      _ = Δ0 / (1 - γ) := by ring
  linarith

/-! ## 6. Four-Regime Non-Vacuity Witnesses and Bundled Principal Theorem -/

theorem four_regime_nonvacuity_witnesses :
    (cQDiag 3 1 2 = 1) ∧
    (∃ α5 : ℝ, 0 < α5 ∧ α5 < 1 ∧ (2 : ℝ) ^ α5 - 1 = (5 : ℝ) ^ (α5 - 1) ∧ (11 : ℝ) / 10 < cQDiag 5 α5 2) ∧
    (cQDiag 3 2 2 = 9 / 5) ∧ (cQDiag 5 1 2 = 5 / 3) := by
  have hphi_hi : 0 < twinPhi 5 ((2 : ℝ) / 3) := by
    have h2 : (1587 : ℝ) / 1000 < (2 : ℝ) ^ ((2 : ℝ) / 3) := lt_rpow_of_pow_lt (by norm_num) (n := 3) (by norm_num)
    have h5 : (5 : ℝ) ^ (((2 : ℝ) / 3) - 1) < (585 : ℝ) / 1000 :=
      rpow_lt_of_pow_lt (by norm_num) (by norm_num) (n := 3) (by push_cast; rw [show (((2 : ℝ) / 3) - 1) * 3 = -1 by norm_num]; norm_num)
    unfold twinPhi; have hl := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) _) (by linarith : (5 : ℝ) ^ (((2 : ℝ) / 3) - 1) < (2 : ℝ) ^ ((2 : ℝ) / 3) - 1)
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at hl; linarith
  obtain ⟨α5, ⟨hlo, hhi⟩, hz⟩ := intermediate_value_Icc (by norm_num : (11 : ℝ) / 17 ≤ 2 / 3)
    (fun x hx => (hasDerivAt_twinPhi 5 x (by linarith [hx.1])).continuousAt.continuousWithinAt) ⟨twinPhi_five_11_17_neg.le, hphi_hi.le⟩
  have hα5_pos : 0 < α5 := by linarith
  have hα5_lt1 : α5 < 1 := by linarith
  have htwin5 : (2 : ℝ) ^ α5 - 1 = (5 : ℝ) ^ (α5 - 1) := by
    unfold twinPhi at hz
    have hlog_eq : Real.log ((2 : ℝ) ^ α5 - 1) = Real.log ((5 : ℝ) ^ (α5 - 1)) := by
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 5)]; linarith
    exact Real.log_injOn_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα5_pos))
      (Real.rpow_pos_of_pos (by norm_num) _) hlog_eq
  exact ⟨by unfold cQDiag; norm_num, ⟨α5, hα5_pos, hα5_lt1, htwin5,
    (l2_unique_p5_supercritical_trichotomy (by decide : Nat.Prime 5) (by decide) hα5_pos hα5_lt1 htwin5).2.2 rfl⟩,
    by unfold cQDiag; norm_num, by unfold cQDiag; norm_num⟩

/-- Bundled principal theorem for `SB #731` (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`). -/
theorem odd_prime_lq_collision_trichotomy_core :
    (∀ (p : ℕ) (c : ℤ) (α q : ℝ) (M : ℕ), p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α → 1 ≤ q → 1 ≤ M →
      (cQDiag (p : ℝ) α q) ^ (M - 1) ≤ primeHaarMean p M (fun r => (statSyracuseDensity p c α (M - 1) r) ^ q)) ∧
    (∀ (p : ℕ) (α q : ℝ), p.Prime → p % 2 = 1 → 0 < α → kirchhoffLamP p α = 1 → ((p = 3 ∧ α = 1) ∨ (5 ≤ p ∧ α < 1)) → 1 ≤ q →
      let qStar := if p = 3 then (2 : ℝ) else 1 / α
      (cQDiag (p : ℝ) α q = 1 ↔ q = 1 ∨ q = qStar) ∧ (cQDiag (p : ℝ) α q < 1 ↔ 1 < q ∧ q < qStar) ∧ (1 < cQDiag (p : ℝ) α q ↔ qStar < q)) ∧
    (∀ (p : ℕ) (α : ℝ), p.Prime → 5 ≤ p → 0 < α → α < 1 → (2 : ℝ) ^ α - 1 = (p : ℝ) ^ (α - 1) →
      cQDiag (p : ℝ) α 2 = (p : ℝ) ^ α / ((2 : ℝ) ^ α + 1) ∧ (1 < cQDiag (p : ℝ) α 2 ↔ p = 5) ∧ (p = 5 → (11 : ℝ) / 10 < cQDiag 5 α 2)) ∧
    (∀ (p k : ℕ) (c : ℤ) (α : ℝ) (f : ℕ → ℝ), p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ k → 0 < α →
      let D := Nat.totient (p ^ k); let d1 := orderOfTwoModP p; let g := fun r => klCycleSum p c k α f r / kirchhoffLamP p α
      primeHaarMean p k (fun r => (g r) ^ 2) = cQDiag (p : ℝ) α 2 * (primeHaarMean p (k - 1) (fun w => (f w) ^ 2) +
        (2 / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))) * ∑ m ∈ Finset.Icc 1 (D / d1), (2 : ℝ) ^ (-(((m * d1 : ℕ) : ℝ) * α)) *
          primeHaarMean p (k - 1) (fun w => coprimeEval p (k - 1) f (affineShiftTm p c k m w) * f w)) ∧
      primeHaarMean p k (fun r => (g r) ^ 2) ≤ (p : ℝ) * primeHaarMean p (k - 1) (fun w => (f w) ^ 2)) ∧
    ((cQDiag 3 1 2 = 1) ∧ (∃ α5 : ℝ, 0 < α5 ∧ α5 < 1 ∧ (2 : ℝ) ^ α5 - 1 = (5 : ℝ) ^ (α5 - 1) ∧ (11 : ℝ) / 10 < cQDiag 5 α5 2) ∧
      (cQDiag 3 2 2 = 9 / 5) ∧ (cQDiag 5 1 2 = 5 / 3)) :=
  ⟨fun _ _ _ _ _ hp ho hc hα hq hM => statSyracuseDensity_lq_exp_lower_bound hp ho hc hα hq hM,
   fun _ _ _ hp ho hα hl hpr hq => cq_twin_threshold_trichotomy hp ho hα hl hpr hq,
   fun _ _ hp h5 hα0 hα1 ht => l2_unique_p5_supercritical_trichotomy hp h5 hα0 hα1 ht,
   fun _ _ _ _ _ hp ho hc hk hα => ⟨klCycleSum_l2_affine_shift_tm_identity hp ho hc hk hα, klCycleSum_l2_cs_upper_bound_eq_p hp ho hc hk hα⟩,
   four_regime_nonvacuity_witnesses⟩

end

end CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore
