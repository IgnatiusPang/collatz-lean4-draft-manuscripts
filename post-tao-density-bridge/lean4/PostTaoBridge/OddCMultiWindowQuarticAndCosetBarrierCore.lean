import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import PostTaoBridge.OddCTier3CramerRationalBoundsBase
import PostTaoBridge.OddCMultiWindowQuarticAndCosetBarrierBase
import PostTaoBridge.OddCArchimedeanLiftAndZeroDispersionBase

/-!
# OddCMultiWindowQuarticAndCosetBarrierCore

Core Lean 4 bundle for Wave 128 (Option B, Milestone B3 Part 2, PT #339).
Combines Pillar 1 (`OddCMultiWindowQuarticAndCosetBarrierBase`), Pillar 2
(`OddCArchimedeanLiftAndZeroDispersionBase`), and PT #336's pure-kernel
rational artanh bounds (`OddCTier3CramerRationalBoundsBase`) to establish:

1. `DE-0670(a)`: closed-form optimum cap `cEffTrivialFourth lam < 4854 / 100000`
   for all `lam > 0`, full rational chain against `1 / 20`,
   `cramerPowerSavingCeiling`, `1 / 10`, `1`, and `14273 * cPrimeNashida`.
2. `DE-0673(c)`: pure-kernel rational enclosures for `lamS`, satellite growth
   exponent `logb 2 (2 * (1 + lamS^2) / (1 + lamS)^2) ∈ (95681/10^6, 95683/10^6)`,
   and fourth-moment spike average exponent
   `logb 2 ((1 + lamS)^4 / (2 * (1 + lamS^2)^2)) > 808636/10^6 > 772162/10^6`,
   linked directly to Pillar 1's `coset_subexp_excision_fourth_moment_lower_bound`.
3. `DE-0675(a)` and `DE-0676(a)`: pure-kernel `lamS < Real.sqrt 3`, rational
   enclosures for `betaArch`, `betaMax`, and `betaArch 1 / (1 - cramerPowerSavingCeiling)`,
   plus `eps_no_y0_gt_cramer_ceiling` linking Pillar 2's `> 1/2` zero-dispersion
   gap directly to `cramerPowerSavingCeiling`.
4. Non-vacuity witnesses for all four barriers, `y0SignedC` foil separation,
   axiom-free `7/7` multi-foil minimal cycles, `c = 3` scaling ideal, and honest
   closure flag `collatz_conjecture_closed = false`.

Zero `sorry`, zero `native_decide`, zero `maxHeartbeats` overrides, zero
`MeasureTheory` or Bochner integrals, zero `Mathlib.NumberTheory.Padics`, and
zero legacy hub imports.

External attributions: rStation `collatz_55`, `collatz_67`, `collatz_93`,
`collatz_102`, `collatz_448`, `collatz_484`, `collatz_498`, `post/235`;
Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`);
Idris Ali Shaik (`doi:10.5281/zenodo.23132901`, `SSRN 7290240`, `aiXiv:2610.02411`,
`LossTransport.lean`); Lech Mazur (`aiXiv:2609.01706`); Naoufal El Jaouhari
(`doi:10.5281/zenodo.23377671`, `24143728`, `24665380`); Akram Younso
(`hexagon:2612.01860v1`); Jaan Allikvere (`doi:10.5281/zenodo.21499244`);
Maxwell Siegel and Rory O'Dwyer (`arXiv:2609.33018`);
Terence Tao (`arXiv:1909.03562`).
-/

namespace PostTaoBridge.OddCMultiWindowQuarticAndCosetBarrierCore

open scoped BigOperators
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCShaikEntropyBarrierBase
open PostTaoBridge.OddCSharpCramerFixedBarrierCore
open PostTaoBridge.OddCTier1FixedBarrierHeadlineCore
open PostTaoBridge.OddCTier3CramerRationalBoundsBase
open PostTaoBridge.OddCTwoWindowFixedSliceFourierBase
open PostTaoBridge.OddCMultiWindowQuarticAndCosetBarrierBase
open PostTaoBridge.OddCArchimedeanLiftAndZeroDispersionBase

noncomputable section

/-! ## Section 1: Pure-kernel rational helper lemmas -/

private lemma log_ratio_bounds_of_artanh (n : ℕ) {v xLo xHi xRem : ℝ}
    (hxLo0 : 0 ≤ xLo) (hxLo1 : xLo < 1)
    (hxHi0 : 0 ≤ xHi) (hxHi1 : xHi < 1)
    (hxRem : xHi ≤ xRem) (hxRem1 : xRem < 1)
    (hlo : (1 + xLo) / (1 - xLo) ≤ v) (hhi : v ≤ (1 + xHi) / (1 - xHi)) :
    artanhSum n xLo ≤ Real.log v ∧
    Real.log v ≤ artanhSum n xHi +
      2 * xRem ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - xRem ^ 2)) := by
  have h1pLo : 0 < (1 + xLo) / (1 - xLo) := div_pos (by linarith) (by linarith)
  have hv_pos : 0 < v := lt_of_lt_of_le h1pLo hlo
  have haLo := (artanh_log_bounds n hxLo0 hxLo1).1
  have haHi := (artanh_log_bounds n hxHi0 hxHi1).2
  have hrem_le :
      2 * xHi ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - xHi ^ 2)) ≤
      2 * xRem ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - xRem ^ 2)) := by
    have hxRem0 : 0 ≤ xRem := le_trans hxHi0 hxRem
    have hnum : 2 * xHi ^ (2 * n + 1) ≤ 2 * xRem ^ (2 * n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxHi0 hxRem _) (by norm_num)
    have hden_pos : 0 < (2 * (n : ℝ) + 1) * (1 - xRem ^ 2) :=
      mul_pos (by positivity) (by nlinarith)
    have hsq_le : xHi ^ 2 ≤ xRem ^ 2 := pow_le_pow_left₀ hxHi0 hxRem 2
    have hden_le : (2 * (n : ℝ) + 1) * (1 - xRem ^ 2) ≤ (2 * (n : ℝ) + 1) * (1 - xHi ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact div_le_div₀ (by positivity) hnum hden_pos hden_le
  exact ⟨haLo.trans (Real.log_le_log h1pLo hlo),
    by linarith [(Real.log_le_log hv_pos hhi).trans haHi, hrem_le]⟩

/-- Saddle tilt parameter `lamS = (1 / logTwoThree) / (1 - 1 / logTwoThree)`. -/
def lamS : ℝ := (1 / logTwoThree) / (1 - 1 / logTwoThree)

/-- Exact effective quartic exponent from the trivial fourth-moment base bound (`DE-0670(a)`). -/
def cEffTrivialFourth (lam : ℝ) : ℝ :=
  3 / 4 - Real.logb 2 (1 + 6 * lam ^ 2 + lam ^ 4) / 4 + (1 / logTwoThree) * Real.logb 2 lam

/-- Shifted Archimedean threshold exponent `betaArch lam = 2 log_2((1 + lam) / (1 + lam / sqrt 3))`. -/
def betaArch (lam : ℝ) : ℝ :=
  2 * Real.logb 2 ((1 + lam) / (1 + lam / Real.sqrt 3))

/-- Diagonal threshold exponent `betaMax lam = log_2((1 + lam)^2 / (1 + lam^2))`. -/
def betaMax (lam : ℝ) : ℝ :=
  Real.logb 2 ((1 + lam) ^ 2 / (1 + lam ^ 2))

private lemma lamS_eq_inv : lamS = 1 / (logTwoThree - 1) := by
  have ht := logTwoThree_artanh_bounds
  have ht_ne : logTwoThree ≠ 0 := by linarith [ht.1]
  have h1_ne : logTwoThree - 1 ≠ 0 := by linarith [ht.1]
  unfold lamS; field_simp [ht_ne, h1_ne]

/-- Pure-kernel rational enclosure of `lamS` in `(170951128 / 10^8, 170951130 / 10^8)`. -/
theorem lamS_rational_bounds :
    (170951128 / 100000000 : ℝ) < lamS ∧ lamS < (170951130 / 100000000 : ℝ) := by
  have ht := logTwoThree_artanh_bounds
  have hd_pos : 0 < logTwoThree - 1 := by linarith [ht.1]
  rw [lamS_eq_inv]
  exact ⟨(lt_div_iff₀ hd_pos).mpr (by linarith [ht.2]),
    (div_lt_iff₀ hd_pos).mpr (by linarith [ht.1])⟩

private lemma sqrt3_rational_bounds :
    (173205080 / 100000000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (173205081 / 100000000 : ℝ) := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-! ## Section 2: `DE-0670(a)` quartic optimum no-go and Cramer rational chain -/

private lemma cEffTrivialFourth_eq_g (lam : ℝ) :
    cEffTrivialFourth lam =
      3 / 4 - Real.log (1 + 6 * lam ^ 2 + (lam ^ 2) ^ 2) / (4 * Real.log 2) +
        (1 / logTwoThree) * Real.log (lam ^ 2) / (2 * Real.log 2) := by
  unfold cEffTrivialFourth
  rw [Real.logb, Real.logb, Real.log_pow, show (lam ^ 2) ^ 2 = lam ^ 4 by ring]
  push_cast; ring

/-- Universal pure-kernel upper bound `cEffTrivialFourth lam < 4854 / 100000` for all `lam > 0`. -/
theorem cEffTrivialFourth_lt_target : ∀ lam : ℝ, 0 < lam → cEffTrivialFourth lam < 4854 / 100000 := by
  intro lam hlam
  have hl2 := log_two_artanh_bounds
  have hl2_pos : 0 < Real.log 2 := by linarith [hl2.1]
  have ht23 := logTwoThree_artanh_bounds
  have ht23_pos : 0 < logTwoThree := by linarith [ht23.1]
  set p0 : ℝ := 1 / logTwoThree
  have hp0_lo : (1 / (1584962502 / 1000000000 : ℝ)) ≤ p0 :=
    one_div_le_one_div_of_le ht23_pos ht23.2
  have hp0_hi : p0 ≤ (1 / (1584962500 / 1000000000 : ℝ)) :=
    one_div_le_one_div_of_le (by norm_num) ht23.1
  set g : ℝ → ℝ := fun t =>
    3 / 4 - Real.log (1 + 6 * t + t ^ 2) / (4 * Real.log 2) +
      p0 * Real.log t / (2 * Real.log 2)
  set Q : ℝ → ℝ := fun t => -(1 - p0) * t ^ 2 + (6 * p0 - 3) * t + p0
  have hdg : ∀ t : ℝ, 0 < t →
      HasDerivAt g (Q t / (2 * Real.log 2 * t * (1 + 6 * t + t ^ 2))) t := by
    intro t ht
    have hv_pos : 0 < 1 + 6 * t + t ^ 2 := by positivity
    have dpoly : HasDerivAt (fun s : ℝ => 1 + 6 * s + s ^ 2) (6 + 2 * t) t := by
      have d1 : HasDerivAt (fun s : ℝ => 1 + 6 * s) 6 t := by
        simpa using ((hasDerivAt_id t).const_mul 6).const_add 1
      have d2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact d1.add d2
    have dterm1 : HasDerivAt (fun s : ℝ => Real.log (1 + 6 * s + s ^ 2) / (4 * Real.log 2))
        (((6 + 2 * t) / (1 + 6 * t + t ^ 2)) / (4 * Real.log 2)) t :=
      (dpoly.log hv_pos.ne').div_const (4 * Real.log 2)
    have dterm2 : HasDerivAt (fun s : ℝ => p0 * Real.log s / (2 * Real.log 2))
        ((p0 * t⁻¹) / (2 * Real.log 2)) t :=
      ((Real.hasDerivAt_log ht.ne').const_mul p0).div_const (2 * Real.log 2)
    refine (((hasDerivAt_const t (3 / 4 : ℝ)).sub dterm1).add dterm2).congr_deriv ?_
    dsimp only [Q]; field_simp [hl2_pos.ne', ht.ne', hv_pos.ne']; ring
  set tLo : ℝ := 275014 / 100000
  set tHi : ℝ := 275015 / 100000
  have hQ_lo : 0 < Q tLo := by dsimp only [Q, tLo]; nlinarith [hp0_lo, hp0_hi]
  have hQ_hi : Q tHi < 0 := by dsimp only [Q, tHi]; nlinarith [hp0_lo, hp0_hi]
  have hQ_pos_left : ∀ s : ℝ, 0 < s → s ≤ tLo → 0 ≤ Q s := fun s hs0 hsLo => by
    have hdiff : Q s - Q tLo = (tLo - s) * ((1 - p0) * (tLo + s) - (6 * p0 - 3)) := by
      dsimp only [Q]; ring
    have hlin : 0 ≤ (1 - p0) * (tLo + s) - (6 * p0 - 3) := by
      dsimp only [tLo]; nlinarith [hp0_lo, hp0_hi, hs0]
    nlinarith
  have hQ_neg_right : ∀ s : ℝ, tHi ≤ s → Q s ≤ 0 := fun s hsHi => by
    have hcoeff : 0 < 1 - p0 := by linarith [hp0_hi]
    have hdiff : Q tHi - Q s = (s - tHi) * ((1 - p0) * (s + tHi) - (6 * p0 - 3)) := by
      dsimp only [Q]; ring
    have hbase : 0 ≤ (1 - p0) * (2 * tHi) - (6 * p0 - 3) := by
      dsimp only [tHi]; nlinarith [hp0_lo, hp0_hi]
    have hlin : 0 ≤ (1 - p0) * (s + tHi) - (6 * p0 - 3) := by nlinarith [hcoeff, hsHi, hbase]
    nlinarith
  set t : ℝ := lam ^ 2
  have ht_pos : 0 < t := sq_pos_of_pos hlam
  have hcap_g : g t ≤
      3 / 4 - Real.log (1 + 6 * tLo + tLo ^ 2) / (4 * Real.log 2) +
        p0 * Real.log tHi / (2 * Real.log 2) := by
    have hstep_mid : ∀ s : ℝ, tLo ≤ s → s ≤ tHi →
        g s ≤ 3 / 4 - Real.log (1 + 6 * tLo + tLo ^ 2) / (4 * Real.log 2) +
          p0 * Real.log tHi / (2 * Real.log 2) := fun s hs1 hs2 => by
      have htLo_pos : 0 < tLo := by dsimp [tLo]; norm_num
      have hv_pos : 0 < 1 + 6 * tLo + tLo ^ 2 := by positivity
      have hs_pos : 0 < s := lt_of_lt_of_le htLo_pos hs1
      have hlog1 : Real.log (1 + 6 * tLo + tLo ^ 2) ≤ Real.log (1 + 6 * s + s ^ 2) :=
        Real.log_le_log hv_pos (by nlinarith [hs1, htLo_pos])
      have hlog2 : Real.log s ≤ Real.log tHi := Real.log_le_log hs_pos hs2
      have h1 := div_le_div_of_nonneg_right hlog1 (by positivity : (0 : ℝ) ≤ 4 * Real.log 2)
      have h2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ p0))
        (by positivity : (0 : ℝ) ≤ 2 * Real.log 2)
      dsimp only [g]; linarith
    by_cases h1 : t < tLo
    · have hmono : MonotoneOn g (Set.Icc t tLo) := monotoneOn_of_deriv_nonneg (convex_Icc t tLo)
        (fun s hs => (hdg s (lt_of_lt_of_le ht_pos hs.1)).continuousAt.continuousWithinAt)
        (fun s hs => (hdg s (lt_of_lt_of_le ht_pos (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hm := interior_subset hs
          have hs_pos : 0 < s := lt_of_lt_of_le ht_pos hm.1
          rw [(hdg s hs_pos).deriv]
          exact div_nonneg (hQ_pos_left s hs_pos hm.2) (by positivity))
      exact (hmono ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1.le).trans
        (hstep_mid tLo le_rfl (by dsimp [tLo, tHi]; norm_num))
    · by_cases h2 : tHi < t
      · have htHi_pos : 0 < tHi := by dsimp [tHi]; norm_num
        have hanti : AntitoneOn g (Set.Icc tHi t) := antitoneOn_of_deriv_nonpos (convex_Icc tHi t)
          (fun s hs => (hdg s (lt_of_lt_of_le htHi_pos hs.1)).continuousAt.continuousWithinAt)
          (fun s hs => (hdg s (lt_of_lt_of_le htHi_pos (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hm := interior_subset hs
            have hs_pos : 0 < s := lt_of_lt_of_le htHi_pos hm.1
            rw [(hdg s hs_pos).deriv]
            exact div_nonpos_of_nonpos_of_nonneg (hQ_neg_right s hm.1) (by positivity))
        exact (hanti ⟨le_rfl, h2.le⟩ ⟨h2.le, le_rfl⟩ h2.le).trans
          (hstep_mid tHi (by dsimp [tLo, tHi]; norm_num) le_rfl)
      · exact hstep_mid t (le_of_not_gt h1) (le_of_not_gt h2)
  have hlog_v_lo :
      3 * Real.log 2 + Real.log 3 + artanhSum 2 (21688 / 1000000) ≤
        Real.log (1 + 6 * tLo + tLo ^ 2) := by
    have hv_eq : 1 + 6 * tLo + tLo ^ 2 = 24 * ((1 + 6 * tLo + tLo ^ 2) / 24) := by ring
    have hlog24 : Real.log 24 = 3 * Real.log 2 + Real.log 3 := by
      rw [show (24 : ℝ) = (2 : ℝ) ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; push_cast; ring
    have ha := (artanh_log_bounds 2 (x := (21688 / 1000000 : ℝ)) (by norm_num) (by norm_num)).1
    have hcmp : (1 + (21688 / 1000000 : ℝ)) / (1 - 21688 / 1000000) ≤
        (1 + 6 * tLo + tLo ^ 2) / 24 := by dsimp [tLo]; norm_num
    rw [hv_eq, Real.log_mul (by norm_num) (by dsimp [tLo]; norm_num), hlog24]
    linarith [ha.trans (Real.log_le_log (by norm_num) hcmp)]
  have hlog_t_hi : Real.log tHi ≤ Real.log 3 - artanhSum 2 (43451 / 1000000) := by
    have ht_eq : tHi = 3 / (3 / tHi) := by dsimp [tHi]; norm_num
    have ha := (artanh_log_bounds 2 (x := (43451 / 1000000 : ℝ)) (by norm_num) (by norm_num)).1
    have hcmp : (1 + (43451 / 1000000 : ℝ)) / (1 - 43451 / 1000000) ≤ 3 / tHi := by
      dsimp [tHi]; norm_num
    rw [ht_eq, Real.log_div (by norm_num) (by dsimp [tHi]; norm_num)]
    linarith [ha.trans (Real.log_le_log (by norm_num) hcmp)]
  have hcancel : p0 * Real.log 3 / (2 * Real.log 2) = 1 / 2 := by
    dsimp only [p0]; unfold logTwoThree
    have hl3_ne : Real.log 3 ≠ 0 := by linarith [log_three_artanh_bounds.1]
    field_simp [hl2_pos.ne', hl3_ne]
  have hred :
      3 / 4 - Real.log (1 + 6 * tLo + tLo ^ 2) / (4 * Real.log 2) +
        p0 * Real.log tHi / (2 * Real.log 2) ≤
      1 / 2 - logTwoThree / 4 - artanhSum 2 (21688 / 1000000) / (4 * Real.log 2) -
        p0 * artanhSum 2 (43451 / 1000000) / (2 * Real.log 2) := by
    have h1 := div_le_div_of_nonneg_right hlog_v_lo (by positivity : (0 : ℝ) ≤ 4 * Real.log 2)
    have h2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_t_hi (by positivity : 0 ≤ p0))
      (by positivity : (0 : ℝ) ≤ 2 * Real.log 2)
    have hsimp1 : (3 * Real.log 2 + Real.log 3 + artanhSum 2 (21688 / 1000000)) / (4 * Real.log 2) =
        3 / 4 + logTwoThree / 4 + artanhSum 2 (21688 / 1000000) / (4 * Real.log 2) := by
      unfold logTwoThree; field_simp [hl2_pos.ne']
    have hsimp2 : p0 * (Real.log 3 - artanhSum 2 (43451 / 1000000)) / (2 * Real.log 2) =
        1 / 2 - p0 * artanhSum 2 (43451 / 1000000) / (2 * Real.log 2) := by
      rw [mul_sub, sub_div, hcancel]
    linarith
  have hv_art : (433828 / 10000000 : ℝ) ≤ artanhSum 2 (21688 / 1000000) := by
    unfold artanhSum; simp [Finset.sum_range_succ]; norm_num
  have ht_art : (869566 / 10000000 : ℝ) ≤ artanhSum 2 (43451 / 1000000) := by
    unfold artanhSum; simp [Finset.sum_range_succ]; norm_num
  have hv_div : (433828 / 10000000 : ℝ) / (4 * (6931471806 / 10000000000 : ℝ)) ≤
      artanhSum 2 (21688 / 1000000) / (4 * Real.log 2) :=
    div_le_div₀ (by linarith [hv_art]) hv_art (by positivity) (by linarith [hl2.2])
  have ht_div : (1 / (1584962502 / 1000000000 : ℝ)) * (869566 / 10000000 : ℝ) /
        (2 * (6931471806 / 10000000000 : ℝ)) ≤
      p0 * artanhSum 2 (43451 / 1000000) / (2 * Real.log 2) :=
    div_le_div₀ (by positivity)
      (mul_le_mul hp0_lo ht_art (by norm_num) (by positivity))
      (by positivity) (by linarith [hl2.2])
  have hnum_final :
      1 / 2 - (1584962500 / 1000000000 : ℝ) / 4 -
        (433828 / 10000000 : ℝ) / (4 * (6931471806 / 10000000000 : ℝ)) -
        (1 / (1584962502 / 1000000000 : ℝ)) * (869566 / 10000000 : ℝ) /
          (2 * (6931471806 / 10000000000 : ℝ)) < 4854 / 100000 := by norm_num
  rw [cEffTrivialFourth_eq_g lam]
  change g t < 4854 / 100000
  linarith [hcap_g, hred, ht23.1, hv_div, ht_div, hnum_final]

/-- Full `DE-0670(a)` quartic no-go and Cramer rational chain. -/
theorem de0670a_quartic_nogo_and_cramer_chain :
    (∀ lam : ℝ, 0 < lam → cEffTrivialFourth lam < 4854 / 100000) ∧
    (4854 / 100000 : ℝ) < 1 / 20 ∧
    (1 / 20 : ℝ) < cramerPowerSavingCeiling ∧
    cramerPowerSavingCeiling < 1 / 10 ∧
    (1 / 10 : ℝ) < 1 ∧
    14273 * cPrimeNashida < cramerPowerSavingCeiling := by
  have ht3 := tier3_cramer_nashida_comparisons
  exact ⟨cEffTrivialFourth_lt_target, by norm_num, ht3.1, ht3.2.2.1, ht3.2.2.2.1, ht3.2.2.2.2.2⟩

/-! ## Section 3: `DE-0673(c)` Coset-Parseval satellite kernel chain -/

private lemma growth_ratio_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    2 * (1 + x ^ 2) / (1 + x) ^ 2 ≤ 2 * (1 + y ^ 2) / (1 + y) ^ 2 := by
  have hx1 : 0 < (1 + x) ^ 2 := by nlinarith
  have hy1 : 0 < (1 + y) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hx1 hy1]
  have hdiff : 2 * (1 + y ^ 2) * (1 + x) ^ 2 - 2 * (1 + x ^ 2) * (1 + y) ^ 2 =
      4 * (y - x) * (x * y - 1) := by ring
  have hxy1 : 0 ≤ x * y - 1 := by nlinarith
  nlinarith

private lemma growth_exp_lamS_lt_tight :
    Real.logb 2 (2 * (1 + lamS ^ 2) / (1 + lamS) ^ 2) < (95682 / 1000000 : ℝ) := by
  have hl2 := log_two_artanh_bounds
  have hl2_pos : 0 < Real.log 2 := by linarith [hl2.1]
  have hls := lamS_rational_bounds
  have hgr_hi : 2 * (1 + lamS ^ 2) / (1 + lamS) ^ 2 ≤
      (1 + (33148692 / 1000000000 : ℝ)) / (1 - 33148692 / 1000000000) :=
    (growth_ratio_mono (by linarith [hls.1]) hls.2.le).trans (by norm_num)
  have hlog_hi := (log_ratio_bounds_of_artanh 3 (xLo := (3314869 / 100000000 : ℝ))
    (xHi := (33148692 / 1000000000 : ℝ)) (xRem := (34 / 1000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl).2
  have hs_hi : artanhSum 3 (33148692 / 1000000000) +
      2 * (34 / 1000 : ℝ) ^ (2 * 3 + 1) / ((2 * (3 : ℝ) + 1) * (1 - (34 / 1000 : ℝ) ^ 2)) ≤
      (663217 / 10000000 : ℝ) := by
    unfold artanhSum; simp [Finset.sum_range_succ]; norm_num
  rw [Real.logb, div_lt_iff₀ hl2_pos]
  have hgr_pos : 0 < 2 * (1 + lamS ^ 2) / (1 + lamS) ^ 2 :=
    div_pos (by positivity) (by nlinarith [hls.1])
  linarith [(Real.log_le_log hgr_pos hgr_hi).trans (hlog_hi.trans hs_hi), hl2.1]

/-- Pure-kernel rational enclosure of the satellite growth exponent
`logb 2 (2 * (1 + lamS^2) / (1 + lamS)^2) ∈ (95681 / 10^6, 95683 / 10^6)`. -/
theorem coset_growth_exp_lamS_bounds :
    (95681 / 1000000 : ℝ) < Real.logb 2 (2 * (1 + lamS ^ 2) / (1 + lamS) ^ 2) ∧
    Real.logb 2 (2 * (1 + lamS ^ 2) / (1 + lamS) ^ 2) < (95683 / 1000000 : ℝ) := by
  have hl2 := log_two_artanh_bounds
  have hl2_pos : 0 < Real.log 2 := by linarith [hl2.1]
  have hls := lamS_rational_bounds
  have hgr_lo : (1 + (3314869 / 100000000 : ℝ)) / (1 - 3314869 / 100000000) ≤
      2 * (1 + lamS ^ 2) / (1 + lamS) ^ 2 :=
    (by norm_num : _ ≤ 2 * (1 + (170951128 / 100000000 : ℝ) ^ 2) /
      (1 + (170951128 / 100000000 : ℝ)) ^ 2).trans (growth_ratio_mono (by norm_num) hls.1.le)
  have haLo := (artanh_log_bounds 3 (x := (3314869 / 100000000 : ℝ)) (by norm_num) (by norm_num)).1
  have hs_lo : (663216 / 10000000 : ℝ) ≤ artanhSum 3 (3314869 / 100000000) := by
    unfold artanhSum; simp [Finset.sum_range_succ]; norm_num
  have hlo : (95681 / 1000000 : ℝ) < Real.logb 2 (2 * (1 + lamS ^ 2) / (1 + lamS) ^ 2) := by
    rw [Real.logb, lt_div_iff₀ hl2_pos]
    linarith [haLo.trans (Real.log_le_log (by norm_num) hgr_lo), hs_lo, hl2.2]
  exact ⟨hlo, growth_exp_lamS_lt_tight.trans (by norm_num)⟩

private lemma gamma4_eq_one_sub_two_growth_exp {lam : ℝ} (hlam : 0 < lam) :
    Real.logb 2 ((1 + lam) ^ 4 / (2 * (1 + lam ^ 2) ^ 2)) =
      1 - 2 * Real.logb 2 (2 * (1 + lam ^ 2) / (1 + lam) ^ 2) := by
  have h1 : 0 < 1 + lam := by linarith
  have h2 : 0 < 1 + lam ^ 2 := by positivity
  have hratio : (1 + lam) ^ 4 / (2 * (1 + lam ^ 2) ^ 2) =
      2 / (2 * (1 + lam ^ 2) / (1 + lam) ^ 2) ^ 2 := by
    field_simp [h1.ne', h2.ne']
  rw [hratio, Real.logb_div (by norm_num) (by positivity),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Real.logb_pow]
  push_cast; ring

/-- Full `DE-0673(c)` kernel chain linking rational saddle bounds to Pillar 1's
universal sub-exponential excision blocking theorem. -/
theorem de0673c_coset_satellite_kernel_chain :
    ((170951128 / 100000000 : ℝ) < lamS ∧ lamS < (170951130 / 100000000 : ℝ)) ∧
    ((95681 / 1000000 : ℝ) < Real.logb 2 (2 * (1 + lamS ^ 2) / (1 + lamS) ^ 2) ∧
      Real.logb 2 (2 * (1 + lamS ^ 2) / (1 + lamS) ^ 2) < (95683 / 1000000 : ℝ)) ∧
    0 < Real.logb 2 (2 * (1 + lamS ^ 2) / (1 + lamS) ^ 2) ∧
    (808636 / 1000000 : ℝ) < Real.logb 2 ((1 + lamS) ^ 4 / (2 * (1 + lamS ^ 2) ^ 2)) ∧
    (772162 / 1000000 : ℝ) < (808636 / 1000000 : ℝ) ∧
    (∀ (m k E_max : ℕ), k ≤ m → ∀ (c_pk U : ℝ), 0 < c_pk → 0 ≤ U →
      ∀ (shift : ℕ → ZMod (2 ^ m) → ZMod (2 ^ m))
        (phi : (Fin k → Bool) → ZMod (2 ^ k)), Function.Bijective phi →
      ∀ (phase : ZMod (2 ^ m) → (Fin k → Bool) → ℂ), (∀ v0 w1, ‖phase v0 w1‖ = 1) →
      ∀ (Gm Gsub : ZMod (2 ^ m) → ℂ),
        (∀ v0 t, Gm (cosetPoint m k v0 t) =
          ∑ w1 : Fin k → Bool,
            ((lamS ^ wCount w1 : ℝ) : ℂ) * eChar (2 ^ k) (t * phi w1) *
              phase v0 w1 * Gsub (shift (wCount w1) v0)) →
      ∀ (uStar : ZMod (2 ^ m)), c_pk * (1 + lamS) ^ (m - k) ≤ ‖Gsub uStar‖ →
        (∀ j ∈ Finset.range (k + 1), ∃ v0 : ZMod (2 ^ m), shift j v0 = uStar) →
      ∀ (E : Finset (ZMod (2 ^ m))), E.card ≤ E_max → (∀ v ∈ E, ‖Gm v‖ ^ 2 ≤ U ^ 2) →
        (E_max : ℝ) * U ^ 2 ≤
          ((2 : ℝ) ^ k * ((1 + lamS ^ 2) ^ k / ((k : ℝ) + 1)) *
            c_pk ^ 2 * (1 + lamS) ^ (2 * (m - k))) / 2 →
      ∃ v0 : ZMod (2 ^ m),
        (c_pk ^ 4 / (4 * ((k : ℝ) + 1) ^ 2)) *
            ((1 + lamS) ^ 4 / (2 * (1 + lamS ^ 2) ^ 2)) ^ (m - k) ≤
          ((2 : ℝ) ^ m * (1 + lamS ^ 2) ^ (2 * m))⁻¹ *
            ∑ v ∈ (Finset.univ.image (cosetPoint m k v0)) \ E, ‖Gm v‖ ^ 4) := by
  have hls := lamS_rational_bounds
  have hls_pos : 0 < lamS := by linarith [hls.1]
  have hge := coset_growth_exp_lamS_bounds
  have hgamma4 : (808636 / 1000000 : ℝ) <
      Real.logb 2 ((1 + lamS) ^ 4 / (2 * (1 + lamS ^ 2) ^ 2)) := by
    rw [gamma4_eq_one_sub_two_growth_exp hls_pos]; linarith [growth_exp_lamS_lt_tight]
  exact ⟨hls, hge, by linarith [hge.1], hgamma4, by norm_num,
    fun m k E_max hk c_pk U hcpk hU shift phi hphi phase hphase Gm Gsub hG uStar hspike
      hshift E hEcard hexc hsmall =>
      coset_subexp_excision_fourth_moment_lower_bound m k E_max hk lamS c_pk U
        hls_pos hcpk hU shift phi hphi phase hphase Gm Gsub hG uStar hspike hshift
        E hEcard hexc hsmall⟩

/-! ## Section 4: `DE-0675(a)` and `DE-0676(a)` kernel chain -/

private lemma betaMax_eq_one_sub_growth_exp {lam : ℝ} (hlam : 0 < lam) :
    betaMax lam = 1 - Real.logb 2 (2 * (1 + lam ^ 2) / (1 + lam) ^ 2) := by
  have h1 : 0 < 1 + lam := by linarith
  have h2 : 0 < 1 + lam ^ 2 := by positivity
  have hratio : (1 + lam) ^ 2 / (1 + lam ^ 2) = 2 / (2 * (1 + lam ^ 2) / (1 + lam) ^ 2) := by
    field_simp [h1.ne', h2.ne']
  unfold betaMax
  rw [hratio, Real.logb_div (by norm_num) (by positivity),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-- Full `DE-0675(a)` and `DE-0676(a)` pure-kernel chain linking Pillar 2's
shifted Archimedean crossing and `> 1/2` zero-`y_0`-dispersion gap to
`cramerPowerSavingCeiling`. -/
theorem de0675a_de0676a_kernel_chain :
    lamS < Real.sqrt 3 ∧
    1 + lamS ^ 2 < (1 + lamS / Real.sqrt 3) ^ 2 ∧
    ((894900 / 1000000 : ℝ) < betaArch lamS ∧ betaArch lamS < (894902 / 1000000 : ℝ)) ∧
    ((904318 / 1000000 : ℝ) < betaMax lamS ∧ betaMax lamS < (904319 / 1000000 : ℝ)) ∧
    betaArch lamS < betaMax lamS ∧
    ((684993 / 1000000 : ℝ) < betaArch 1 ∧ betaArch 1 < (684995 / 1000000 : ℝ)) ∧
    ((721079 / 1000000 : ℝ) < betaArch 1 / (1 - cramerPowerSavingCeiling) ∧
      betaArch 1 / (1 - cramerPowerSavingCeiling) < (721081 / 1000000 : ℝ)) ∧
    (∀ β : ℝ, (721081 / 1000000 : ℝ) ≤ β →
      cramerPowerSavingCeiling < 1 - betaArch 1 / β) ∧
    (∀ α β : ℝ, 0 ≤ α → 2 * α < β →
      1 / 2 < 1 - α / β ∧ cramerPowerSavingCeiling < 1 - α / β ∧
      cramerPowerSavingCeiling * (1 - 2 * α / β) + 1 / 2 < 1 - α / β) := by
  have hl2 := log_two_artanh_bounds
  have hl2_pos : 0 < Real.log 2 := by linarith [hl2.1]
  have hls := lamS_rational_bounds
  have hls_pos : 0 < lamS := by linarith [hls.1]
  have hs3 := sqrt3_rational_bounds
  have hs3_pos : 0 < Real.sqrt 3 := by linarith [hs3.1]
  have hc0 := cramerPowerSavingCeiling_rational_bounds
  have hls_lt_s3 : lamS < Real.sqrt 3 := by linarith [hls.2, hs3.1]
  have hcross : 1 + lamS ^ 2 < (1 + lamS / Real.sqrt 3) ^ 2 :=
    (de0675a_archimedean_iff hls_pos).mpr hls_lt_s3
  have hr_lo : (1 + (15384323 / 100000000 : ℝ)) / (1 - 15384323 / 100000000) ≤
      (1 + lamS) / (1 + lamS / Real.sqrt 3) := by
    have hstepA : (1 + (170951128 / 100000000 : ℝ)) /
        (1 + (170951128 / 100000000 : ℝ) / (173205080 / 100000000 : ℝ)) ≤
        (1 + (170951128 / 100000000 : ℝ)) /
          (1 + (170951128 / 100000000 : ℝ) / Real.sqrt 3) := by
      have hd := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 170951128 / 100000000)
        (by norm_num : (0 : ℝ) < 173205080 / 100000000) hs3.1.le
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hstepB : (1 + (170951128 / 100000000 : ℝ)) /
          (1 + (170951128 / 100000000 : ℝ) / Real.sqrt 3) ≤
        (1 + lamS) / (1 + lamS / Real.sqrt 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hinv_lt : 1 / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr (by linarith [hs3.1])
      have hdiff : (1 + lamS) * (1 + (170951128 / 100000000 : ℝ) / Real.sqrt 3) -
          (1 + (170951128 / 100000000 : ℝ)) * (1 + lamS / Real.sqrt 3) =
          (lamS - 170951128 / 100000000) * (1 - 1 / Real.sqrt 3) := by ring
      nlinarith [hls.1]
    exact (by norm_num : (1 + (15384323 / 100000000 : ℝ)) / (1 - 15384323 / 100000000) ≤ _).trans
      (hstepA.trans hstepB)
  have hr_hi : (1 + lamS) / (1 + lamS / Real.sqrt 3) ≤
      (1 + (15384325 / 100000000 : ℝ)) / (1 - 15384325 / 100000000) := by
    have hstepA : (1 + lamS) / (1 + lamS / Real.sqrt 3) ≤
        (1 + lamS) / (1 + lamS / (173205081 / 100000000 : ℝ)) := by
      have hd := div_le_div_of_nonneg_left hls_pos.le hs3_pos hs3.2.le
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have hstepB : (1 + lamS) / (1 + lamS / (173205081 / 100000000 : ℝ)) ≤
        (1 + (170951130 / 100000000 : ℝ)) /
          (1 + (170951130 / 100000000 : ℝ) / (173205081 / 100000000 : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hls.2]
    exact (hstepA.trans hstepB).trans (by norm_num)
  have hlog_r := log_ratio_bounds_of_artanh 4 (xLo := (15384323 / 100000000 : ℝ))
    (xHi := (15384325 / 100000000 : ℝ)) (xRem := (154 / 1000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hr_lo hr_hi
  have hr_sum_lo : (31014892 / 100000000 : ℝ) ≤ artanhSum 4 (15384323 / 100000000) := by
    unfold artanhSum; simp [Finset.sum_range_succ]; norm_num
  have hr_sum_hi : artanhSum 4 (15384325 / 100000000) +
      2 * (154 / 1000 : ℝ) ^ (2 * 4 + 1) / ((2 * (4 : ℝ) + 1) * (1 - (154 / 1000 : ℝ) ^ 2)) ≤
      (31014917 / 100000000 : ℝ) := by
    unfold artanhSum; simp [Finset.sum_range_succ]; norm_num
  have hba_lo : (894900 / 1000000 : ℝ) < betaArch lamS := by
    unfold betaArch; rw [Real.logb, ← mul_div_assoc, lt_div_iff₀ hl2_pos]
    linarith [hlog_r.1, hr_sum_lo, hl2.2]
  have hba_hi : betaArch lamS < (894902 / 1000000 : ℝ) := by
    unfold betaArch; rw [Real.logb, ← mul_div_assoc, div_lt_iff₀ hl2_pos]
    linarith [hlog_r.2, hr_sum_hi, hl2.1]
  have hge := coset_growth_exp_lamS_bounds
  have hbm_lo : (904318 / 1000000 : ℝ) < betaMax lamS := by
    rw [betaMax_eq_one_sub_growth_exp hls_pos]; linarith [growth_exp_lamS_lt_tight]
  have hbm_hi : betaMax lamS < (904319 / 1000000 : ℝ) := by
    rw [betaMax_eq_one_sub_growth_exp hls_pos]; linarith [hge.1]
  have hu_eq : (1 + (1 : ℝ)) / (1 + 1 / Real.sqrt 3) = 3 - Real.sqrt 3 := by
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hs3_pos.ne']; nlinarith [hsq]
  have hu_lo : (1 + (11814602 / 100000000 : ℝ)) / (1 - 11814602 / 100000000) ≤
      3 - Real.sqrt 3 := by
    linarith [hs3.2, (by norm_num : (1 + (11814602 / 100000000 : ℝ)) /
      (1 - 11814602 / 100000000) ≤ 3 - 173205081 / 100000000)]
  have hu_hi : 3 - Real.sqrt 3 ≤
      (1 + (11814604 / 100000000 : ℝ)) / (1 - 11814604 / 100000000) := by
    linarith [hs3.1, (by norm_num : 3 - (173205080 / 100000000 : ℝ) ≤
      (1 + (11814604 / 100000000 : ℝ)) / (1 - 11814604 / 100000000))]
  have hlog_u := log_ratio_bounds_of_artanh 4 (xLo := (11814602 / 100000000 : ℝ))
    (xHi := (11814604 / 100000000 : ℝ)) (xRem := (119 / 1000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hu_lo hu_hi
  have hu_sum_lo : (23740072 / 100000000 : ℝ) ≤ artanhSum 4 (11814602 / 100000000) := by
    unfold artanhSum; simp [Finset.sum_range_succ]; norm_num
  have hu_sum_hi : artanhSum 4 (11814604 / 100000000) +
      2 * (119 / 1000 : ℝ) ^ (2 * 4 + 1) / ((2 * (4 : ℝ) + 1) * (1 - (119 / 1000 : ℝ) ^ 2)) ≤
      (23740081 / 100000000 : ℝ) := by
    unfold artanhSum; simp [Finset.sum_range_succ]; norm_num
  have hb1_lo : (684993 / 1000000 : ℝ) < betaArch 1 := by
    unfold betaArch; rw [hu_eq, Real.logb, ← mul_div_assoc, lt_div_iff₀ hl2_pos]
    linarith [hlog_u.1, hu_sum_lo, hl2.2]
  have hb1_hi_tight : betaArch 1 < (684994 / 1000000 : ℝ) := by
    unfold betaArch; rw [hu_eq, Real.logb, ← mul_div_assoc, div_lt_iff₀ hl2_pos]
    linarith [hlog_u.2, hu_sum_hi, hl2.1]
  have hb1_hi : betaArch 1 < (684995 / 1000000 : ℝ) := hb1_hi_tight.trans (by norm_num)
  have h1mc0_pos : 0 < 1 - cramerPowerSavingCeiling := by linarith [hc0.2]
  have hbb_lo : (721079 / 1000000 : ℝ) < betaArch 1 / (1 - cramerPowerSavingCeiling) := by
    rw [lt_div_iff₀ h1mc0_pos]; linarith [hb1_lo, hc0.1]
  have hbb_hi : betaArch 1 / (1 - cramerPowerSavingCeiling) < (721081 / 1000000 : ℝ) := by
    rw [div_lt_iff₀ h1mc0_pos]; linarith [hb1_hi_tight, hc0.2]
  have hbreak_lam1 : ∀ β : ℝ, (721081 / 1000000 : ℝ) ≤ β →
      cramerPowerSavingCeiling < 1 - betaArch 1 / β := fun β hβ => by
    have hβ_pos : 0 < β := by linarith
    have hmul : betaArch 1 < (721081 / 1000000 : ℝ) * (1 - cramerPowerSavingCeiling) :=
      (div_lt_iff₀ h1mc0_pos).mp hbb_hi
    have hstep : (721081 / 1000000 : ℝ) * (1 - cramerPowerSavingCeiling) ≤
        β * (1 - cramerPowerSavingCeiling) := mul_le_mul_of_nonneg_right hβ h1mc0_pos.le
    have hdiv : betaArch 1 / β < 1 - cramerPowerSavingCeiling :=
      (div_lt_iff₀ hβ_pos).mpr (by linarith)
    linarith
  have heps_gap : ∀ α β : ℝ, 0 ≤ α → 2 * α < β →
      1 / 2 < 1 - α / β ∧ cramerPowerSavingCeiling < 1 - α / β ∧
      cramerPowerSavingCeiling * (1 - 2 * α / β) + 1 / 2 < 1 - α / β :=
    fun α β hα hβα => eps_no_y0_barrier cramerPowerSavingCeiling_pos (by linarith [hc0.2]) hα hβα
  exact ⟨hls_lt_s3, hcross, ⟨hba_lo, hba_hi⟩, ⟨hbm_lo, hbm_hi⟩, by linarith [hba_hi, hbm_lo],
    ⟨hb1_lo, hb1_hi⟩, ⟨hbb_lo, hbb_hi⟩, hbreak_lam1, heps_gap⟩

/-! ## Section 5: Non-vacuity, `7/7` multi-foil bundle, and principal declaration -/

/-- Exact `5x + 1` shortcut step on `ℕ` for multi-foil cycle verification. -/
def shortcut5x1 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (5 * n + 1) / 2

/-- Axiom-free `7/7` multi-foil minimal cycles across `3x+1`, `3x+5`, `3x-1`, and `5x+1`. -/
theorem pt339_multi_foil_7_of_7_cycles :
    ((collatzShortcutC 1)^[2] 1 = 1 ∧
      PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[3] 1 = 1) ∧
    ((collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23) ∧
    ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5 ∧
      (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[11] 17 = 17) ∧
    (shortcut5x1^[7] 13 = 13 ∧ shortcut5x1^[7] 17 = 17) := by
  decide

/-- Explicit non-vacuity and multi-foil bundle for `PT #339`. -/
theorem pt339_nonvacuity_and_foil_bundle :
    (cEffTrivialFourth 1 < 4854 / 100000 ∧ cEffTrivialFourth (166 / 100) < 4854 / 100000) ∧
    ((1 : ℝ) < 2 * (1 + (2 : ℝ) ^ 2) / (1 + (2 : ℝ)) ^ 2 ∧
      (∃ j ∈ Finset.range 3,
        (1 + (2 : ℝ) ^ 2) ^ 2 / ((2 : ℝ) + 1) ≤ (Nat.choose 2 j : ℝ) * (2 : ℝ) ^ (2 * j))) ∧
    ((1 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 ∧
      (1 : ℝ) + 1 ^ 2 < (1 + 1 / Real.sqrt 3) ^ 2 ∧
      (1 + (2 : ℝ) / Real.sqrt 3) ^ 2 < 1 + (2 : ℝ) ^ 2) ∧
    (dirichletKernel 3 1 ((4 : ZMod 8) * ((3 ^ 1 : ℕ) : ZMod 8)) = 0 ∧
      ∑ v : ZMod 8, ‖dirichletKernel 3 1 v‖ ^ 2 = 4 ∧
      (4 : ℝ) / 5 ≤ oneAddRNoY0 4 3 1 1) ∧
    (y0SignedC 1 [true] = 2 ∧ y0SignedC (-1) [true] = 1 ∧ y0SignedC 5 [true] = 4 ∧
      y0SignedC 1 [true, true] = 8 ∧ y0SignedC (-1) [true, true] = 1 ∧
      y0SignedC 5 [true, true] = 13) ∧
    (((collatzShortcutC 1)^[2] 1 = 1 ∧
        PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[3] 1 = 1) ∧
      ((collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5 ∧
        (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[11] 17 = 17) ∧
      (shortcut5x1^[7] 13 = 13 ∧ shortcut5x1^[7] 17 = 17)) ∧
    (∀ n : ℕ, collatzShortcutC 3 (3 * n) = 3 * collatzShortcutC 1 n) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have h1_lt : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2_gt : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2_fail : (1 + (2 : ℝ) / Real.sqrt 3) ^ 2 < 1 + (2 : ℝ) ^ 2 := by
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_pos : 0 < Real.sqrt 3 := by linarith
    have hdiff : (1 + (2 : ℝ) ^ 2) - (1 + (2 : ℝ) / Real.sqrt 3) ^ 2 =
        (4 / 3) * (2 - Real.sqrt 3) := by field_simp [hs3_pos.ne']; nlinarith [hsq]
    linarith [mul_pos (by norm_num : (0 : ℝ) < 4 / 3) (by linarith : (0 : ℝ) < 2 - Real.sqrt 3)]
  have hp1 := OddCMultiWindowQuarticAndCosetBarrierBase.pillar1_nonvacuity_witness
  have hp2 := pillar2_nonvacuity_witness
  have hc3 : ∀ n : ℕ, collatzShortcutC 3 (3 * n) = 3 * collatzShortcutC 1 n := fun n => by
    unfold collatzShortcutC
    by_cases hn : n % 2 = 0
    · have h3n : (3 * n) % 2 = 0 := by omega
      simp [hn, h3n]; omega
    · have h3n : (3 * n) % 2 = 1 := by omega
      simp [hn, h3n]; omega
  exact ⟨⟨cEffTrivialFourth_lt_target 1 (by norm_num),
      cEffTrivialFourth_lt_target (166 / 100) (by norm_num)⟩,
    ⟨hp1.2.2.2.1, hp1.2.2.2.2.1⟩,
    ⟨h1_lt, h2_gt, hp2.1.1, h2_fail⟩,
    ⟨hp2.2.1, hp2.2.2.1, hp2.2.2.2.1⟩,
    y0SignedC_foil_separation,
    pt339_multi_foil_7_of_7_cycles,
    hc3,
    ⟨false, rfl⟩⟩

/-- **Principal Exported Declaration (`PT #339`):**
`PostTaoBridge.OddCMultiWindowQuarticAndCosetBarrierCore.odd_c_multi_window_quartic_and_coset_barrier_core`. -/
theorem odd_c_multi_window_quartic_and_coset_barrier_core :
    ((∀ lam : ℝ, 0 < lam → cEffTrivialFourth lam < 4854 / 100000) ∧
      (4854 / 100000 : ℝ) < 1 / 20 ∧ (1 / 20 : ℝ) < cramerPowerSavingCeiling ∧
      cramerPowerSavingCeiling < 1 / 10 ∧ (1 / 10 : ℝ) < 1 ∧
      14273 * cPrimeNashida < cramerPowerSavingCeiling) ∧
    (∀ {p' lam delta p0 mu : ℝ}, 2 ≤ p' → 0 < lam → 0 < delta → 0 < p0 → p0 < 1 →
      1 - Real.binEntropy p0 / Real.log 2 < 1 / 2 → Real.logb 2 (1 + lam) - 1 / p' ≤ mu / p' →
      1 - (1 - Real.binEntropy p0 / Real.log 2) <
        1 / p' + (1 + delta) * (mu / p' - p0 * Real.logb 2 lam)) ∧
    (((170951128 / 100000000 : ℝ) < lamS ∧ lamS < (170951130 / 100000000 : ℝ)) ∧
      ((95681 / 1000000 : ℝ) < Real.logb 2 (2 * (1 + lamS ^ 2) / (1 + lamS) ^ 2) ∧
        Real.logb 2 (2 * (1 + lamS ^ 2) / (1 + lamS) ^ 2) < (95683 / 1000000 : ℝ)) ∧
      (808636 / 1000000 : ℝ) < Real.logb 2 ((1 + lamS) ^ 4 / (2 * (1 + lamS ^ 2) ^ 2)) ∧
      (772162 / 1000000 : ℝ) < (808636 / 1000000 : ℝ)) ∧
    (lamS < Real.sqrt 3 ∧ 1 + lamS ^ 2 < (1 + lamS / Real.sqrt 3) ^ 2 ∧
      ((894900 / 1000000 : ℝ) < betaArch lamS ∧ betaArch lamS < (894902 / 1000000 : ℝ)) ∧
      ((904318 / 1000000 : ℝ) < betaMax lamS ∧ betaMax lamS < (904319 / 1000000 : ℝ)) ∧
      betaArch lamS < betaMax lamS ∧
      ((684993 / 1000000 : ℝ) < betaArch 1 ∧ betaArch 1 < (684995 / 1000000 : ℝ)) ∧
      ((721079 / 1000000 : ℝ) < betaArch 1 / (1 - cramerPowerSavingCeiling) ∧
        betaArch 1 / (1 - cramerPowerSavingCeiling) < (721081 / 1000000 : ℝ)) ∧
      (∀ β : ℝ, (721081 / 1000000 : ℝ) ≤ β → cramerPowerSavingCeiling < 1 - betaArch 1 / β) ∧
      (∀ α β : ℝ, 0 ≤ α → 2 * α < β →
        1 / 2 < 1 - α / β ∧ cramerPowerSavingCeiling < 1 - α / β ∧
        cramerPowerSavingCeiling * (1 - 2 * α / β) + 1 / 2 < 1 - α / β)) ∧
    (∀ (a q2 ku : ℕ), Odd a → ∀ y0u : ZMod (2 ^ q2),
      Function.Bijective
        (fun x0v : ZMod (2 ^ q2) => (((a ^ ku : ℕ) : ZMod (2 ^ q2))⁻¹) * (x0v - y0u))) ∧
    (((collatzShortcutC 1)^[2] 1 = 1 ∧
        PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[3] 1 = 1) ∧
      ((collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5 ∧
        (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[11] 17 = 17) ∧
      (shortcut5x1^[7] 13 = 13 ∧ shortcut5x1^[7] 17 = 17)) ∧
    (∀ n : ℕ, collatzShortcutC 3 (3 * n) = 3 * collatzShortcutC 1 n) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have h70 := de0670a_quartic_nogo_and_cramer_chain
  have h73 := de0673c_coset_satellite_kernel_chain
  have h75 := de0675a_de0676a_kernel_chain
  have hnv := pt339_nonvacuity_and_foil_bundle
  exact ⟨h70,
    fun hp' hlam hdelta hp0 hp1 hc0 hmu =>
      unexcised_ridge_barrier_p_ge_two hp' hlam hdelta hp0 hp1 hc0 hmu,
    ⟨h73.1, h73.2.1, h73.2.2.2.1, h73.2.2.2.2.1⟩,
    h75,
    fun a q2 ku ha y0u => de0676b_prefix_suffix_bijection a q2 ku ha y0u,
    hnv.2.2.2.2.2.1,
    hnv.2.2.2.2.2.2.1,
    hnv.2.2.2.2.2.2.2⟩

end

end PostTaoBridge.OddCMultiWindowQuarticAndCosetBarrierCore

/- APAF Bioinformatics | OddCMultiWindowQuarticAndCosetBarrierCore.lean | Approved | 2026-12-31 -/
