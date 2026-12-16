module

public import Mathlib
import OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace
import OAI.NumberTheory.Transcendence.Curves.Algebra

/-!
# Family `382` Bridge: Discharging `OpenAILogTwoDivLogThreeExponentTwo` from OAI `CurvePeriods`

Proves:
1. `irrational_log_two_div_log_three : Irrational (Real.log 2 / Real.log 3)`.
2. `real_log_nat_mem_curvePeriodField : (Real.log (n : ℝ) : ℂ) ∈ curvePeriodField` for `2 ≤ n`
   using the smooth rank-`1` curve `𝔾_m = Spec ℚ̄[t, t⁻¹]` along `s ↦ 1 + (n - 1) * s`.
3. `log_two_div_log_three_mem_curvePeriodField : ((Real.log 2 / Real.log 3 : ℝ) : ℂ) ∈ curvePeriodField`.
4. `oai_family382_discharges_openAILogTwoDivLogThreeExponentTwo : OpenAILogTwoDivLogThreeExponentTwo`.
-/

namespace CollatzOAIBridge.Family382LogTwoDivLogThree

open scoped BigOperators Topology
open Filter Polynomial MeasureTheory
open OAI.NumberTheory.Transcendence.CurvePeriods

private noncomputable abbrev qbar : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/-- Verbatim clean-room OpenAI Family `382` period-ratio irrationality exponent `2` signature matching
`CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore.OpenAILogTwoDivLogThreeExponentTwo`. -/
@[expose] public def OpenAILogTwoDivLogThreeExponentTwo : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c_ε : ℝ, 0 < c_ε ∧
    ∀ (p : ℕ) (q : ℤ), 1 ≤ p →
      c_ε / (p : ℝ) ^ (2 + ε) ≤ |(Real.log 2 / Real.log 3) - (q : ℝ) / (p : ℝ)|

/-! ## 1. Irrationality of `Real.log 2 / Real.log 3` -/

private lemma irrational_log_two_div_log_three_helper (a b : ℤ) (hb : 0 < b)
    (h : Real.log 2 / Real.log 3 = (a : ℝ) / (b : ℝ)) : False := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hrat_pos : 0 < Real.log 2 / Real.log 3 := div_pos hl2 hl3
  have ha : 0 < a := by
    have hdiv : 0 < (a : ℝ) / (b : ℝ) := h ▸ hrat_pos
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have haR : (0 : ℝ) < (a : ℝ) := (div_pos_iff_of_pos_right hbR).mp hdiv
    exact_mod_cast haR
  have hbR : (b : ℝ) ≠ 0 := by positivity
  have hmul : (b : ℝ) * Real.log 2 = (a : ℝ) * Real.log 3 := by
    rw [div_eq_div_iff hl3.ne' hbR] at h
    linarith only [h]
  let p : ℕ := b.natAbs
  let q : ℕ := a.natAbs
  have hp : 1 ≤ p := by omega
  have hpR : (b : ℝ) = (p : ℝ) := by
    have : b = (p : ℤ) := by omega
    exact_mod_cast this
  have hqR : (a : ℝ) = (q : ℝ) := by
    have : a = (q : ℤ) := by omega
    exact_mod_cast this
  have hexp := congrArg Real.exp hmul
  rw [hpR, hqR, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
    Real.exp_log (by norm_num)] at hexp
  have hnat : 2 ^ p = 3 ^ q := by
    exact_mod_cast hexp
  have hdvd2 : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
  have hcop : Nat.Coprime (2 : ℕ) (3 ^ q) := Nat.Coprime.pow_right q (by decide : Nat.Coprime 2 3)
  have hdvd3 : 2 ∣ 3 ^ q := hnat ▸ hdvd2
  exact absurd (Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by simpa using hdvd3))) (by decide)

/-- `Real.log 2 / Real.log 3` is irrational. -/
public theorem irrational_log_two_div_log_three : Irrational (Real.log 2 / Real.log 3) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hab
  rcases lt_or_gt_of_ne hb with hbneg | hbpos
  · apply irrational_log_two_div_log_three_helper (-a) (-b) (by omega)
    rw [hab, Int.cast_neg, Int.cast_neg, neg_div_neg_eq]
  · exact irrational_log_two_div_log_three_helper a b hbpos hab

/-! ## 2. `Real.log n ∈ curvePeriodField` for `2 ≤ n` -/

private noncomputable def gmSeg (n : ℕ) (s : ℝ) : ℝ :=
  1 + ((n : ℝ) - 1) * s

private noncomputable def gmComplex (n : ℕ) (s : ℝ) : ℂ :=
  ((gmSeg n s : ℝ) : ℂ)

private noncomputable def gmUnitComplex (n : ℕ) (s : ℝ) : ℂ :=
  if gmSeg n s = 0 then 1 else gmComplex n s

private lemma gmUnitComplex_ne_zero (n : ℕ) (s : ℝ) : gmUnitComplex n s ≠ 0 := by
  unfold gmUnitComplex
  split_ifs with h
  · exact one_ne_zero
  · exact Complex.ofReal_ne_zero.mpr h

private lemma gmSeg_pos_of_mem_Ioi {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : s ∈ Set.Ioi (-1 / ((n : ℝ) - 1))) : 0 < gmSeg n s := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [this]
  have hs' : -1 / ((n : ℝ) - 1) < s := hs
  have hmul : -1 < ((n : ℝ) - 1) * s := by
    have := mul_lt_mul_of_pos_left hs' hn1
    field_simp [hn1.ne'] at this
    exact this
  unfold gmSeg
  linarith only [hmul]

private lemma gmUnitComplex_eq_gmComplex_on_Ioi {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : s ∈ Set.Ioi (-1 / ((n : ℝ) - 1))) : gmUnitComplex n s = gmComplex n s := by
  unfold gmUnitComplex
  split_ifs with h
  · exfalso
    linarith only [h, gmSeg_pos_of_mem_Ioi hn hs]
  · rfl

private lemma mem_Ioi_of_mem_Icc {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    s ∈ Set.Ioi (-1 / ((n : ℝ) - 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [this]
  have hneg : -1 / ((n : ℝ) - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hn1
  exact lt_of_lt_of_le hneg hs.1

private abbrev GmAlg : Type :=
  Localization.Away (Polynomial.X : Polynomial qbar)

private noncomputable def gmPath (n : ℕ) (s : ℝ) : GmAlg →ₐ[qbar] ℂ :=
  IsLocalization.Away.liftAlgHom (Polynomial.X : Polynomial qbar) (P := ℂ)
    (f := Polynomial.aeval (gmUnitComplex n s))
    (isUnit_iff_ne_zero.mpr (by simpa using gmUnitComplex_ne_zero n s))

private lemma gmPath_X (n : ℕ) (s : ℝ) :
    gmPath n s (algebraMap (Polynomial qbar) GmAlg Polynomial.X) = gmUnitComplex n s := by
  unfold gmPath
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  simp

private lemma gmPath_endpoint_zero (n : ℕ) (f : GmAlg) : gmPath n 0 f ∈ qbar := by
  have h1 : (1 : qbar) ≠ 0 := one_ne_zero
  let c0 : GmAlg →ₐ[qbar] qbar :=
    IsLocalization.Away.liftAlgHom (Polynomial.X : Polynomial qbar) (P := qbar)
      (f := Polynomial.aeval (1 : qbar))
      (isUnit_iff_ne_zero.mpr (by simp [h1]))
  have heq : gmPath n 0 = (Algebra.ofId qbar ℂ).comp c0 := by
    apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X : Polynomial qbar))
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply]
    change gmPath n 0 (algebraMap (Polynomial qbar) GmAlg Polynomial.X) =
      algebraMap qbar ℂ (c0 (algebraMap (Polynomial qbar) GmAlg Polynomial.X))
    rw [gmPath_X]
    have h0 : gmSeg n 0 = 1 := by simp [gmSeg]
    simp only [c0, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
      gmUnitComplex, gmComplex, h0]
    simp
  rw [heq, AlgHom.comp_apply]
  exact (c0 f).2

private lemma gmPath_endpoint_one {n : ℕ} (hn : 2 ≤ n) (f : GmAlg) : gmPath n 1 f ∈ qbar := by
  have hn_ne : (n : qbar) ≠ 0 := by
    have : 0 < n := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  let c1 : GmAlg →ₐ[qbar] qbar :=
    IsLocalization.Away.liftAlgHom (Polynomial.X : Polynomial qbar) (P := qbar)
      (f := Polynomial.aeval (n : qbar))
      (isUnit_iff_ne_zero.mpr (by simpa using hn_ne))
  have hseg : gmSeg n 1 = (n : ℝ) := by
    unfold gmSeg
    ring
  have heq : gmPath n 1 = (Algebra.ofId qbar ℂ).comp c1 := by
    apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X : Polynomial qbar))
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply]
    change gmPath n 1 (algebraMap (Polynomial qbar) GmAlg Polynomial.X) =
      algebraMap qbar ℂ (c1 (algebraMap (Polynomial qbar) GmAlg Polynomial.X))
    rw [gmPath_X]
    simp only [c1, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
      gmUnitComplex, gmComplex, hseg]
    have hnR : (n : ℝ) ≠ 0 := by
      have : 0 < n := by omega
      positivity
    simp [hnR]
  rw [heq, AlgHom.comp_apply]
  exact (c1 f).2

private lemma gmPath_eq_div_on_Icc {n : ℕ} (hn : 2 ≤ n) (f : GmAlg) :
    ∃ (P : Polynomial qbar) (k : ℕ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      gmPath n s f = Polynomial.aeval (gmComplex n s) P / (gmComplex n s) ^ k := by
  obtain ⟨⟨P, ⟨m, hm⟩⟩, hsurj⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial qbar)) f
  rcases hm with ⟨k, rfl⟩
  refine ⟨P, k, fun s hs => ?_⟩
  have hz_eq : gmUnitComplex n s = gmComplex n s :=
    gmUnitComplex_eq_gmComplex_on_Ioi hn (mem_Ioi_of_mem_Icc hn hs)
  have hz_ne : gmComplex n s ≠ 0 := by
    rw [← hz_eq]
    exact gmUnitComplex_ne_zero n s
  have hpow_ne : (gmComplex n s) ^ k ≠ 0 := pow_ne_zero k hz_ne
  have h_apply := congrArg (gmPath n s) hsurj
  simp only [map_mul, map_pow] at h_apply
  have hleft : gmPath n s (algebraMap (Polynomial qbar) GmAlg Polynomial.X) = gmComplex n s := by
    rw [gmPath_X, hz_eq]
  have hright : gmPath n s (algebraMap (Polynomial qbar) GmAlg P) = Polynomial.aeval (gmComplex n s) P := by
    unfold gmPath
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, hz_eq]
    rfl
  rw [hleft, hright] at h_apply
  exact eq_div_of_mul_eq hpow_ne (by simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h_apply)

private lemma contDiff_gmComplex (n : ℕ) : ContDiff ℝ 1 (gmComplex n) := by
  have hseg : ContDiff ℝ 1 (gmSeg n) := by
    unfold gmSeg
    fun_prop
  change ContDiff ℝ 1 (fun s : ℝ => Complex.ofRealCLM (gmSeg n s))
  exact Complex.ofRealCLM.contDiff.comp hseg

private lemma contDiffOn_aeval_gmComplex (n : ℕ) (P : Polynomial qbar) :
    ContDiffOn ℝ 1 (fun s => Polynomial.aeval (gmComplex n s) P) (Set.Icc 0 1) := by
  induction P using Polynomial.induction_on with
  | C a =>
    simpa only [Polynomial.aeval_C] using
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => (algebraMap qbar ℂ a : ℂ)) (Set.Icc 0 1))
  | add P Q hP hQ =>
    simpa only [map_add] using hP.add hQ
  | monomial k a _ =>
    have hpow : ContDiffOn ℝ 1 (fun s => (gmComplex n s) ^ (k + 1)) (Set.Icc 0 1) :=
      ((contDiff_gmComplex n).pow (k + 1)).contDiffOn
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    exact contDiffOn_const.mul hpow

private lemma contDiffOn_gmPath {n : ℕ} (hn : 2 ≤ n) (f : GmAlg) :
    ContDiffOn ℝ 1 (fun s => gmPath n s f) (Set.Icc 0 1) := by
  obtain ⟨P, k, hdiv⟩ := gmPath_eq_div_on_Icc hn f
  have hnum : ContDiffOn ℝ 1 (fun s => Polynomial.aeval (gmComplex n s) P) (Set.Icc 0 1) :=
    contDiffOn_aeval_gmComplex n P
  have hden : ContDiffOn ℝ 1 (fun s => (gmComplex n s) ^ k) (Set.Icc 0 1) :=
    ((contDiff_gmComplex n).pow k).contDiffOn
  have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, (gmComplex n s) ^ k ≠ 0 := by
    intro s hs
    have hpos := gmSeg_pos_of_mem_Ioi hn (mem_Ioi_of_mem_Icc hn hs)
    exact pow_ne_zero k (Complex.ofReal_ne_zero.mpr hpos.ne')
  exact (hnum.mul (hden.inv hne)).congr fun s hs => by
    rw [hdiv s hs, div_eq_mul_inv, Pi.inv_apply]

private lemma gmPath_integral_eq_log {n : ℕ} (hn : 2 ≤ n) :
    let tA : GmAlg := algebraMap (Polynomial qbar) GmAlg Polynomial.X
    let tInv : GmAlg := IsLocalization.Away.invSelf (R := Polynomial qbar) (S := GmAlg) Polynomial.X
    iteratedIntegral (fun s => gmPath n s) [[(tInv, tA)]] 1 = (Real.log (n : ℝ) : ℂ) := by
  intro tA tInv
  simp only [iteratedIntegral, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    mul_one]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [this]
  have h_integrand : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      gmPath n s tInv * deriv (fun u => gmPath n u tA) s =
        Complex.ofRealCLM (((n : ℝ) - 1) / gmSeg n s) := by
    intro s hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
    have hs_ioi : s ∈ Set.Ioi (-1 / ((n : ℝ) - 1)) := mem_Ioi_of_mem_Icc hn hs_icc
    have h_mul : tInv * tA = 1 := by
      rw [mul_comm]
      exact IsLocalization.Away.mul_invSelf (R := Polynomial qbar) (S := GmAlg) Polynomial.X
    have h_inv_val : gmPath n s tInv = (gmComplex n s)⁻¹ := by
      have h1 : gmPath n s tInv * gmPath n s tA = 1 := by
        rw [← map_mul, h_mul, map_one]
      have htA : gmPath n s tA = gmComplex n s := by
        rw [show gmPath n s tA = gmUnitComplex n s from gmPath_X n s,
          gmUnitComplex_eq_gmComplex_on_Ioi hn hs_ioi]
      rw [htA] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have h_ev : (fun u => gmPath n u tA) =ᶠ[𝓝 s] gmComplex n := by
      filter_upwards [isOpen_Ioi.mem_nhds hs_ioi] with u hu
      rw [gmPath_X, gmUnitComplex_eq_gmComplex_on_Ioi hn hu]
    have h_hasDeriv_seg : HasDerivAt (gmSeg n) ((n : ℝ) - 1) s := by
      unfold gmSeg
      simpa using ((hasDerivAt_id s).const_mul ((n : ℝ) - 1)).const_add 1
    have h_hasDeriv : HasDerivAt (gmComplex n) (((n : ℝ) - 1 : ℝ) : ℂ) s := by
      change HasDerivAt (fun u => Complex.ofRealCLM (gmSeg n u)) (Complex.ofRealCLM ((n : ℝ) - 1)) s
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h_hasDeriv_seg
    rw [h_inv_val, h_ev.deriv_eq, h_hasDeriv.deriv]
    simp only [Complex.ofRealCLM_apply, gmComplex, Complex.ofReal_div]
    ring
  rw [intervalIntegral.integral_congr h_integrand]
  let F : ℝ → ℂ := fun s => (Real.log (gmSeg n s) : ℂ)
  have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Complex.ofRealCLM (((n : ℝ) - 1) / gmSeg n s)) s := by
    intro s hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
    have hpos : 0 < gmSeg n s := gmSeg_pos_of_mem_Ioi hn (mem_Ioi_of_mem_Icc hn hs_icc)
    have h_seg : HasDerivAt (gmSeg n) ((n : ℝ) - 1) s := by
      unfold gmSeg
      simpa using ((hasDerivAt_id s).const_mul ((n : ℝ) - 1)).const_add 1
    have h_logR : HasDerivAt (fun u => Real.log (gmSeg n u)) (((n : ℝ) - 1) / gmSeg n s) s :=
      ((Real.hasDerivAt_log hpos.ne').comp s h_seg).congr_deriv (by
        rw [div_eq_mul_inv, mul_comm])
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h_logR
  have hcont_int : ContinuousOn (fun s => Complex.ofRealCLM (((n : ℝ) - 1) / gmSeg n s))
      (Set.uIcc 0 1) := by
    have hne : ∀ s ∈ Set.uIcc (0 : ℝ) 1, gmSeg n s ≠ 0 := by
      intro s hs
      have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
      exact (gmSeg_pos_of_mem_Ioi hn (mem_Ioi_of_mem_Icc hn hs_icc)).ne'
    have hR : ContinuousOn (fun s => ((n : ℝ) - 1) / gmSeg n s) (Set.uIcc 0 1) :=
      continuousOn_const.div (by unfold gmSeg; fun_prop) hne
    exact Complex.ofRealCLM.continuous.comp_continuousOn hR
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont_int.intervalIntegrable]
  have h1 : F 1 = (Real.log (n : ℝ) : ℂ) := by
    simp [F, gmSeg]
  have h0 : F 0 = 0 := by
    simp [F, gmSeg]
  rw [h1, h0, sub_zero]

/-- For every integer `n ≥ 2`, `(Real.log n : ℂ)` lies in `curvePeriodField`. -/
theorem real_log_nat_mem_curvePeriodField (n : ℕ) (hn : 2 ≤ n) :
    (Real.log (n : ℝ) : ℂ) ∈ curvePeriodField := by
  refine IntermediateField.subset_adjoin qbar _ ?_
  have hsc : OAI.NumberTheory.Transcendence.Curves.SmoothCurve qbar GmAlg := inferInstance
  let tA : GmAlg := algebraMap (Polynomial qbar) GmAlg Polynomial.X
  let tInv : GmAlg := IsLocalization.Away.invSelf (R := Polynomial qbar) (S := GmAlg) Polynomial.X
  refine ⟨GmAlg, inferInstance, inferInstance, hsc.toSmooth, gmPath n, hsc.rankAtStalk,
    ?_, ?_, gmPath_endpoint_zero n, gmPath_endpoint_one hn, [[(tInv, tA)]],
    (gmPath_integral_eq_log hn).symm⟩
  · intro f
    exact (contDiffOn_gmPath hn f).continuousOn
  · refine ⟨1, fun k => if k = 0 then 0 else 1, rfl, rfl, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    refine ⟨by norm_num, fun f => ?_⟩
    simpa using contDiffOn_gmPath hn f

/-- `(Real.log 2 / Real.log 3 : ℂ)` lies in `curvePeriodField`. -/
theorem log_two_div_log_three_mem_curvePeriodField :
    ((Real.log 2 / Real.log 3 : ℝ) : ℂ) ∈ curvePeriodField := by
  rw [Complex.ofReal_div]
  exact curvePeriodField.div_mem
    (real_log_nat_mem_curvePeriodField 2 (by omega))
    (real_log_nat_mem_curvePeriodField 3 (by omega))

/-! ## 3. Discharging `OpenAILogTwoDivLogThreeExponentTwo` -/

private lemma exists_tail_exponent_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ P₀ : ℕ, 1 ≤ P₀ ∧ ∀ (p : ℕ) (q : ℤ), P₀ ≤ p →
      (1 : ℝ) / (p : ℝ) ^ (2 + ε) ≤ |(Real.log 2 / Real.log 3) - (q : ℝ) / (p : ℝ)| := by
  let ξ : ℝ := Real.log 2 / Real.log 3
  have hξ_mem : (ξ : ℂ) ∈ curvePeriodField := log_two_div_log_three_mem_curvePeriodField
  have hξ_irr : Irrational ξ := irrational_log_two_div_log_three
  have hsup := irrationality_exponent ξ hξ_mem hξ_irr
  let w : ℝ := 2 + ε / 2
  have h_not_freq :
      ¬ ∃ᶠ p : ℕ in atTop, ∃ q : ℤ, ξ ≠ q / p ∧ |ξ - q / p| < (p : ℝ) ^ (-w) := by
    intro hfreq
    have hle : (w : EReal) ≤
        (⨆ w' : ℝ, ⨆ (_ : ∃ᶠ p : ℕ in atTop, ∃ q : ℤ,
          ξ ≠ q / p ∧ |ξ - q / p| < (p : ℝ) ^ (-w')), (w' : EReal)) := by
      refine le_trans ?_ (le_iSup (fun w' : ℝ =>
        ⨆ (_ : ∃ᶠ p : ℕ in atTop, ∃ q : ℤ, ξ ≠ q / p ∧ |ξ - q / p| < (p : ℝ) ^ (-w')),
          (w' : EReal)) w)
      exact le_iSup (fun _ => (w : EReal)) hfreq
    rw [hsup] at hle
    have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := by
      rw [← Nat.cast_two (R := EReal), ← EReal.coe_coe_eq_natCast 2]
      norm_num
    have hw2 : w ≤ 2 := EReal.coe_le_coe_iff.mp (hle.trans_eq h2)
    dsimp [w] at hw2
    linarith only [hε, hw2]
  rw [Filter.not_frequently] at h_not_freq
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp h_not_freq
  refine ⟨max P₀ 1, le_max_right P₀ 1, fun p q hp => ?_⟩
  have h_all := hP₀ p (le_trans (le_max_left P₀ 1) hp)
  push Not at h_all
  have hne : ξ ≠ (q : ℝ) / (p : ℝ) := hξ_irr.ne_rational q p
  have hw_le : (p : ℝ) ^ (-w) ≤ |ξ - (q : ℝ) / (p : ℝ)| := h_all q hne
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    have : 1 ≤ p := le_trans (le_max_right P₀ 1) hp
    exact_mod_cast this
  have hexp_le : -(2 + ε) ≤ -w := by
    dsimp [w]
    linarith only [hε]
  have hrpow_le : (p : ℝ) ^ (-(2 + ε)) ≤ (p : ℝ) ^ (-w) :=
    Real.rpow_le_rpow_of_exponent_le hp1 hexp_le
  rw [Real.rpow_neg (by positivity)] at hrpow_le
  simpa [ξ, one_div] using le_trans hrpow_le hw_le

private lemma min_gap_for_fixed_denom (ξ : ℝ) (hξ : Irrational ξ) (p : ℕ) (hp : 1 ≤ p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℤ, δ ≤ |ξ - (q : ℝ) / (p : ℝ)| := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let k : ℤ := ⌊(p : ℝ) * ξ⌋
  have hk_le : (k : ℝ) ≤ (p : ℝ) * ξ := Int.floor_le _
  have hk_lt : (p : ℝ) * ξ < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h_low : (k : ℝ) / (p : ℝ) < ξ := by
    have hle : (k : ℝ) / (p : ℝ) ≤ ξ := (div_le_iff₀ hp_pos).mpr (by linarith only [hk_le])
    exact lt_of_le_of_ne hle fun h => hξ.ne_rational k p h.symm
  have h_high : ξ < ((k + 1 : ℤ) : ℝ) / (p : ℝ) := by
    have h1 : (p : ℝ) * ξ < ((k + 1 : ℤ) : ℝ) := by exact_mod_cast hk_lt
    exact (lt_div_iff₀ hp_pos).mpr (by linarith only [h1])
  refine ⟨min (ξ - (k : ℝ) / (p : ℝ)) (((k + 1 : ℤ) : ℝ) / (p : ℝ) - ξ),
    lt_min (sub_pos.mpr h_low) (sub_pos.mpr h_high), fun q => ?_⟩
  rcases le_or_gt q k with hqk | hqk
  · have hqp : (q : ℝ) / (p : ℝ) ≤ (k : ℝ) / (p : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hqk) hp_pos.le
    have hsub : ξ - (k : ℝ) / (p : ℝ) ≤ ξ - (q : ℝ) / (p : ℝ) := by linarith only [hqp]
    exact le_trans (min_le_left _ _) (le_trans hsub (le_abs_self _))
  · have hq1 : k + 1 ≤ q := by omega
    have hqp : ((k + 1 : ℤ) : ℝ) / (p : ℝ) ≤ (q : ℝ) / (p : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hq1) hp_pos.le
    have hsub : ((k + 1 : ℤ) : ℝ) / (p : ℝ) - ξ ≤ (q : ℝ) / (p : ℝ) - ξ := by linarith only [hqp]
    have habs : (q : ℝ) / (p : ℝ) - ξ ≤ |ξ - (q : ℝ) / (p : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self (((q : ℝ) / (p : ℝ)) - ξ)
    exact le_trans (min_le_right _ _) (le_trans hsub habs)

/-- **Family `382` Discharge Theorem (`Track 81B`):**
Unconditionally discharges `OpenAILogTwoDivLogThreeExponentTwo` from
`OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`. -/
public theorem oai_family382_discharges_openAILogTwoDivLogThreeExponentTwo :
    OpenAILogTwoDivLogThreeExponentTwo := by
  intro ε hε
  obtain ⟨P₀, hP₀_ge1, h_tail⟩ := exists_tail_exponent_bound ε hε
  let ξ : ℝ := Real.log 2 / Real.log 3
  have hξ_irr : Irrational ξ := irrational_log_two_div_log_three
  have h_fin : ∀ p ∈ Finset.Ico 1 P₀,
      ∃ c_p : ℝ, 0 < c_p ∧ ∀ q : ℤ, c_p / (p : ℝ) ^ (2 + ε) ≤ |ξ - (q : ℝ) / (p : ℝ)| := by
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Ico.mp hp).1
    obtain ⟨δ, hδ_pos, hδ⟩ := min_gap_for_fixed_denom ξ hξ_irr p hp1
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ (2 + ε) := by positivity
    refine ⟨δ * (p : ℝ) ^ (2 + ε), mul_pos hδ_pos hp_pos, fun q => ?_⟩
    rw [mul_div_cancel_right₀ _ hp_pos.ne']
    exact hδ q
  choose c_p hc_p_pos hc_p_bd using h_fin
  let S : Finset ℕ := Finset.Ico 1 P₀
  by_cases hS : S.Nonempty
  · let c_fin : ℝ := S.inf' hS fun p => if hp : p ∈ S then c_p p hp else 1
    have hc_fin_pos : 0 < c_fin := by
      refine (Finset.lt_inf'_iff hS).mpr fun p hp => ?_
      simp [hp, hc_p_pos p hp]
    refine ⟨min 1 c_fin, lt_min zero_lt_one hc_fin_pos, fun p q hp => ?_⟩
    by_cases hp_lt : p < P₀
    · have hpS : p ∈ S := Finset.mem_Ico.mpr ⟨hp, hp_lt⟩
      have hcle : min 1 c_fin ≤ c_p p hpS := by
        have hinf : c_fin ≤ if h : p ∈ S then c_p p h else 1 := Finset.inf'_le _ hpS
        simp only [hpS, ↓reduceDIte] at hinf
        exact le_trans (min_le_right _ _) hinf
      have hdiv : min 1 c_fin / (p : ℝ) ^ (2 + ε) ≤ c_p p hpS / (p : ℝ) ^ (2 + ε) :=
        div_le_div_of_nonneg_right hcle (by positivity)
      exact le_trans hdiv (hc_p_bd p hpS q)
    · have hpP₀ : P₀ ≤ p := by omega
      have hdiv : min 1 c_fin / (p : ℝ) ^ (2 + ε) ≤ 1 / (p : ℝ) ^ (2 + ε) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      exact le_trans hdiv (h_tail p q hpP₀)
  · refine ⟨1, zero_lt_one, fun p q hp => ?_⟩
    have hpP₀ : P₀ ≤ p := by
      by_contra hlt
      exact hS ⟨p, Finset.mem_Ico.mpr ⟨hp, by omega⟩⟩
    exact h_tail p q hpP₀

end CollatzOAIBridge.Family382LogTwoDivLogThree

-- APAF Bioinformatics | Family382LogTwoDivLogThree.lean | Approved | 2026-12-17
