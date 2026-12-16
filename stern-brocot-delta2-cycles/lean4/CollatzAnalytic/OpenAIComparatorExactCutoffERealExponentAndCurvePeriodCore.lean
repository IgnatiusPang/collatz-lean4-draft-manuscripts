/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.EReal.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import CollatzAnalytic.OpenAIExplicitABCTowerAndIrrationalLogRatioBridgeCore
import CollatzAnalytic.OpenAIFamily148FrostmanClosePairAndDisjointAPWindowCore
import CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
import CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
import CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore

/-!
# Verbatim OpenAI `EffectiveABC` 5-Step Cutoff, `EReal` Irrationality Exponent, & `𝔾ₘ` Period Integrals (`Track 62D`, `#444`)

1. **Verbatim OpenAI `EffectiveABC.lean` Tower & Unconditional Optimal Multiplier (`0` Premises):**
   Defines `oaiExactEta`, `oaiWittLength`, `oaiDigitCount`, `oaiHeightThreshold`, `oaiExactCutoff`,
   `oaiCut`, `oaiRatio`, `oaiOptimum`, `oaiMultipliers` using `radNat`, proves `(oaiCut δ).Finite`,
   `(1, 1, 2) ∈ oaiCut δ`, `0 < oaiOptimum δ`, and `IsGreatest (oaiRatio δ '' oaiCut δ) (oaiOptimum δ)`
   unconditionally, and deduces `IsLeast (oaiMultipliers δ) (oaiOptimum δ)` + `EffectiveABCHypothesis`
   from `OAIExactStrictCutoff`.
2. **Verbatim OpenAI `CurvePeriodApproximation.lean` `EReal` `iSup` Exponent (`0` Premises):**
   Proves `(2 : EReal) ≤ oaiERealIrrationalityExponent ξ` for every `Irrational ξ`, instantiates at
   `Real.log 2 / Real.log 3`, and proves
   `(oaiERealIrrationalityExponent (Real.log 2 / Real.log 3) = 2) ↔ TwoThreeLogIrrationalityExponentTwo`.
3. **Exact `𝔾ₘ` Algebraic-Path Period Integrals (`0` Premises):**
   Proves `∫ s in (0 : ℝ)..1, (1 + s)⁻¹ = Real.log 2` and
   `∫ s in (0 : ℝ)..1, 2 * (1 + 2 * s)⁻¹ = Real.log 3`.
-/

namespace CollatzAnalytic.OpenAIComparatorExactCutoffERealExponentAndCurvePeriodCore

open scoped BigOperators Classical
open Real Filter Set
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore
open CollatzAnalytic.OpenAIExplicitABCTowerAndIrrationalLogRatioBridgeCore
open CollatzAnalytic.UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore
open CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
open CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore
open CollatzAnalytic.OpenAIFamily148FrostmanClosePairAndDisjointAPWindowCore
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore

/-! ## 1. Verbatim OpenAI `EffectiveABC.lean` 5-Step Tower & Optimal Multiplier (`0` Premises) -/

/-- Radical saving parameter `η = δ / (1 + 2 δ)` from OpenAI `EffectiveABC.lean`. -/
noncomputable def oaiExactEta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)

/-- Witt length parameter `2 ^ ⌈64000 / η⌉₊`. -/
noncomputable def oaiWittLength (η : ℝ) : ℕ := 2 ^ Nat.ceil (64000 / η)

/-- Digit count `2 ^ (wittLength η ^ 50)`. -/
noncomputable def oaiDigitCount (η : ℝ) : ℕ := 2 ^ ((oaiWittLength η) ^ 50)

/-- Height threshold `2 ^ (digitCount η ^ 3)`. -/
noncomputable def oaiHeightThreshold (η : ℝ) : ℕ := 2 ^ ((oaiDigitCount η) ^ 3)

/-- Effective `abc` cutoff `3 ^ heightThreshold (eta δ)`. -/
noncomputable def oaiExactCutoff (δ : ℝ) : ℕ := 3 ^ oaiHeightThreshold (oaiExactEta δ)

/-- Ordered raw triples `(a, b, c)`. -/
abbrev OAIRawTriple := ℕ × ℕ × ℕ

/-- Primitive positive triples `0 < a`, `0 < b`, `a + b = c`, `Nat.Coprime a b`. -/
abbrev OAIAdmissible (t : OAIRawTriple) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1

/-- Finite search space of admissible triples with `c < oaiExactCutoff δ`. -/
def oaiCut (δ : ℝ) : Set OAIRawTriple := {t | OAIAdmissible t ∧ t.2.2 < oaiExactCutoff δ}

/-- Quality ratio `c / rad(a b c)^(1 + δ)`. -/
noncomputable def oaiRatio (δ : ℝ) (t : OAIRawTriple) : ℝ :=
  (t.2.2 : ℝ) / (radNat (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + δ)

/-- Supremum of `oaiRatio δ` below `oaiExactCutoff δ`. -/
noncomputable def oaiOptimum (δ : ℝ) : ℝ := sSup (oaiRatio δ '' oaiCut δ)

/-- Set of valid global Effective `abc` multipliers at exponent `1 + δ`. -/
def oaiMultipliers (δ : ℝ) : Set ℝ :=
  {C | ∀ a b c : ℕ, OAIAdmissible (a, b, c) →
    (c : ℝ) ≤ C * (radNat (a * b * c) : ℝ) ^ (1 + δ)}

/-- OpenAI `strict_cutoff`: every admissible triple at or above `oaiExactCutoff δ` has strictly
smaller ratio than `(1, 1, 2)`. -/
def OAIExactStrictCutoff : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ t : OAIRawTriple, OAIAdmissible t →
    oaiExactCutoff δ ≤ t.2.2 → oaiRatio δ t < oaiRatio δ (1, 1, 2)

private lemma radNat_pos_of_pos {n : ℕ} (_hn : 0 < n) : 0 < radNat n := by
  unfold radNat
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma oaiExactCutoff_ge_three (δ : ℝ) : 3 ≤ oaiExactCutoff δ := by
  have hht : 1 ≤ oaiHeightThreshold (oaiExactEta δ) := by
    unfold oaiHeightThreshold; exact Nat.one_le_pow _ _ (by decide)
  unfold oaiExactCutoff
  exact le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hht)

/-- **Unconditional Finiteness & Attainment Below Cutoff (`0` Premises, `Track 62D`, `#444`):**
Without invoking `strict_cutoff`, proves `(oaiCut δ).Finite`, `(1, 1, 2) ∈ oaiCut δ`,
`0 < oaiOptimum δ`, and `IsGreatest (oaiRatio δ '' oaiCut δ) (oaiOptimum δ)`. -/
theorem oaiCut_finite_and_optimal_attained (δ : ℝ) :
    (oaiCut δ).Finite ∧
    ((1, 1, 2) ∈ oaiCut δ) ∧
    0 < oaiOptimum δ ∧
    IsGreatest (oaiRatio δ '' oaiCut δ) (oaiOptimum δ) := by
  have h112_adm : OAIAdmissible (1, 1, 2) := ⟨by decide, by decide, by decide, by decide⟩
  have h112_lt : (2 : ℕ) < oaiExactCutoff δ := lt_of_lt_of_le (by decide : 2 < 3) (oaiExactCutoff_ge_three δ)
  have h112_mem : (1, 1, 2) ∈ oaiCut δ := ⟨h112_adm, h112_lt⟩
  let B : ℕ := oaiExactCutoff δ
  let box : Finset OAIRawTriple := Finset.Icc 1 B ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B)
  have hsub : oaiCut δ ⊆ (box : Set OAIRawTriple) := fun t ht => by
    rcases ht with ⟨⟨h1, h2, hadd, _⟩, hlt⟩
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
      Finset.mem_Icc]
    refine ⟨⟨h1, by omega⟩, ⟨h2, by omega⟩, ⟨by omega, hlt.le⟩⟩
  have hfin_cut : (oaiCut δ).Finite := box.finite_toSet.subset hsub
  have hfin_img : (oaiRatio δ '' oaiCut δ).Finite := hfin_cut.image (oaiRatio δ)
  have hne_img : (oaiRatio δ '' oaiCut δ).Nonempty := ⟨oaiRatio δ (1, 1, 2), (1, 1, 2), h112_mem, rfl⟩
  have hmax : oaiOptimum δ ∈ oaiRatio δ '' oaiCut δ :=
    IsClosed.csSup_mem hfin_img.isClosed hne_img hfin_img.bddAbove
  have hub : BddAbove (oaiRatio δ '' oaiCut δ) := hfin_img.bddAbove
  have hgr : IsGreatest (oaiRatio δ '' oaiCut δ) (oaiOptimum δ) :=
    ⟨hmax, fun _ hx => le_csSup hub hx⟩
  have hr112_pos : 0 < oaiRatio δ (1, 1, 2) := by
    unfold oaiRatio
    have hrad : (0 : ℝ) < (radNat (1 * 1 * 2) : ℝ) := by exact_mod_cast radNat_pos_of_pos (by decide : 0 < 1 * 1 * 2)
    positivity
  have hopt_pos : 0 < oaiOptimum δ := lt_of_lt_of_le hr112_pos (hgr.2 ⟨(1, 1, 2), h112_mem, rfl⟩)
  exact ⟨hfin_cut, h112_mem, hopt_pos, hgr⟩

/-- **Verbatim OpenAI `strict_cutoff` Implies Optimal Multiplier & `EffectiveABC` (`0` Extra Premises):** -/
theorem oai_strict_cutoff_implies_optimal_multiplier_and_effective_abc :
    OAIExactStrictCutoff →
    (∀ δ : ℝ, 0 < δ → IsLeast (oaiMultipliers δ) (oaiOptimum δ)) ∧
    EffectiveABCHypothesis := by
  intro hsc
  have hleast : ∀ δ : ℝ, 0 < δ → IsLeast (oaiMultipliers δ) (oaiOptimum δ) := fun δ hδ => by
    obtain ⟨_, h112, _, hgr⟩ := oaiCut_finite_and_optimal_attained δ
    refine ⟨fun a b c hadm => ?_, fun C hC => ?_⟩
    · have hrad_pos : (0 : ℝ) < (radNat (a * b * c) : ℝ) := by
        rcases hadm with ⟨ha, hb, hadd, _⟩
        simp only at ha hb hadd
        have hmul : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) (by omega)
        exact_mod_cast radNat_pos_of_pos hmul
      have hpow_pos : (0 : ℝ) < (radNat (a * b * c) : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hrad_pos _
      have hratio_le : oaiRatio δ (a, b, c) ≤ oaiOptimum δ := by
        by_cases hlt : c < oaiExactCutoff δ
        · exact hgr.2 ⟨(a, b, c), ⟨hadm, hlt⟩, rfl⟩
        · have hge : oaiExactCutoff δ ≤ c := not_lt.mp hlt
          have hlt1 := hsc δ hδ (a, b, c) hadm hge
          exact le_trans hlt1.le (hgr.2 ⟨(1, 1, 2), h112, rfl⟩)
      have hmul := (div_le_iff₀ hpow_pos).mp (by simpa [oaiRatio] using hratio_le)
      exact hmul
    · rcases hgr.1 with ⟨t, ht_cut, ht_eq⟩
      rcases t with ⟨a, b, c⟩
      have hadm := ht_cut.1
      have hrad_pos : (0 : ℝ) < (radNat (a * b * c) : ℝ) := by
        rcases hadm with ⟨ha, hb, hadd, _⟩
        simp only at ha hb hadd
        exact_mod_cast radNat_pos_of_pos (Nat.mul_pos (Nat.mul_pos ha hb) (by omega))
      have hpow_pos : (0 : ℝ) < (radNat (a * b * c) : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hrad_pos _
      have hC_bd := hC a b c hadm
      have hdiv : (c : ℝ) / (radNat (a * b * c) : ℝ) ^ (1 + δ) ≤ C := (div_le_iff₀ hpow_pos).mpr hC_bd
      have hratio_eq : oaiRatio δ (a, b, c) = oaiOptimum δ := ht_eq
      dsimp [oaiRatio] at hratio_eq
      rw [← hratio_eq]
      exact hdiv
  refine ⟨hleast, fun ε hε => ?_⟩
  obtain ⟨_, _, hopt_pos, _⟩ := oaiCut_finite_and_optimal_attained ε
  refine ⟨oaiOptimum ε, hopt_pos, fun a b c ha hb hadd hcop => ?_⟩
  exact (hleast ε hε).1 a b c ⟨ha, hb, hadd, hcop⟩

/-! ## 2. Verbatim OpenAI `CurvePeriodApproximation.lean` `EReal` `iSup` Irrationality Exponent -/

/-- Irrationality exponent `μ(ξ) ∈ EReal` from OpenAI `CurvePeriodApproximation.lean`. -/
noncomputable def oaiERealIrrationalityExponent (ξ : ℝ) : EReal :=
  ⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
    ξ ≠ (m : ℝ) / (n : ℝ) ∧ |ξ - (m : ℝ) / (n : ℝ)| < (n : ℝ) ^ (-w)), (w : EReal)

/-- **Universal Dirichlet Lower Bound `(2 : EReal) ≤ μ(ξ)` (`0` Premises, `Track 62D`, `#444`):** -/
theorem oai_ereal_exponent_ge_two_of_irrational {ξ : ℝ} (hξ : Irrational ξ) :
    (2 : EReal) ≤ oaiERealIrrationalityExponent ξ := by
  have hlt2 : ∀ w : ℝ, w < 2 → (w : EReal) ≤ oaiERealIrrationalityExponent ξ := fun w hw => by
    have hinf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hξ
    have hfreq : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
        ξ ≠ (m : ℝ) / (n : ℝ) ∧ |ξ - (m : ℝ) / (n : ℝ)| < (n : ℝ) ^ (-w) := by
      rw [Filter.frequently_atTop]
      intro N₀
      let N := max N₀ 2
      let B_num : ℕ := Nat.ceil ((|ξ| + 1) * (N : ℝ)) + 1
      let badFin : Finset (ℤ × ℕ) := Finset.Icc (-(B_num : ℤ)) (B_num : ℤ) ×ˢ Finset.Ico 1 N
      let goodQs : Set ℚ := {q : ℚ | |ξ - q| < 1 / (q.den : ℝ) ^ 2}
      let lowQs : Set ℚ := {q ∈ goodQs | q.den < N}
      have hinj : Set.InjOn (fun q : ℚ => (q.num, q.den)) lowQs := fun q₁ _ q₂ _ heq => by
        exact Rat.ext (Prod.ext_iff.mp heq).1 (Prod.ext_iff.mp heq).2
      have hmaps : Set.MapsTo (fun q : ℚ => (q.num, q.den)) lowQs (badFin : Set (ℤ × ℕ)) := by
        intro q hq
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico]
        refine ⟨?_, ⟨q.pos, hq.2⟩⟩
        have hq_lt1 : |(q : ℝ)| ≤ |ξ| + 1 := by
          have hd_ge1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
          have hsq1 : (1 : ℝ) / (q.den : ℝ) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]; exact one_le_pow₀ hd_ge1
          have htri : |(q : ℝ)| - |ξ| ≤ |(q : ℝ) - ξ| := abs_sub_abs_le_abs_sub _ _
          have hlt : |ξ - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 := hq.1
          rw [abs_sub_comm] at hlt
          linarith only [htri, hlt, hsq1]
        have hnum_le : |(q.num : ℝ)| ≤ (|ξ| + 1) * (N : ℝ) := by
          have hq_rat : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
          have hd_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
          have hd_ltN : (q.den : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq.2.le
          rw [hq_rat, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos] at hq_lt1
          exact hq_lt1.trans (mul_le_mul_of_nonneg_left hd_ltN (by positivity))
        have hc := Nat.le_ceil ((|ξ| + 1) * (N : ℝ))
        have hB : (|(q.num : ℝ)|) ≤ (B_num : ℝ) := by
          dsimp [B_num]; push_cast; linarith only [hnum_le, hc]
        rw [← Int.cast_abs] at hB
        have hI : |q.num| ≤ (B_num : ℤ) := by exact_mod_cast hB
        exact abs_le.mp hI
      have hfin_low : lowQs.Finite :=
        Set.Finite.of_finite_image (badFin.finite_toSet.subset (Set.image_subset_iff.mpr hmaps)) hinj
      have hnon : (goodQs \ lowQs).Nonempty := (hinf.sdiff hfin_low).nonempty
      rcases hnon with ⟨q, hq_good, hq_nlow⟩
      have hden_ge : N ≤ q.den := by
        by_contra hlt
        exact hq_nlow ⟨hq_good, not_le.mp hlt⟩
      refine ⟨q.den, le_trans (le_max_left _ _) hden_ge, q.num, ?_, ?_⟩
      · have hne := hξ.ne_rat q
        rw [Rat.cast_def] at hne
        exact hne
      · have hd_gt1 : (1 : ℝ) < (q.den : ℝ) := by exact_mod_cast (by omega : 1 < q.den)
        have h2w : -(2 : ℝ) < -w := by linarith only [hw]
        have hrpow : (1 : ℝ) / (q.den : ℝ) ^ (2 : ℕ) < (q.den : ℝ) ^ (-w) := by
          rw [← Real.rpow_natCast (q.den : ℝ) 2, one_div, ← Real.rpow_neg (by positivity)]
          exact Real.rpow_lt_rpow_of_exponent_lt hd_gt1 h2w
        have hq_bd : |ξ - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 := hq_good
        rw [Rat.cast_def] at hq_bd
        exact hq_bd.trans hrpow
    unfold oaiERealIrrationalityExponent
    exact le_iSup_of_le w (le_iSup (fun _ : ∃ᶠ n : ℕ in atTop, _ => (w : EReal)) hfreq)
  by_contra hnot
  have hlt : oaiERealIrrationalityExponent ξ < (2 : EReal) := lt_of_not_ge hnot
  cases hL : oaiERealIrrationalityExponent ξ using EReal.rec with
  | bot =>
    have h0 := hlt2 0 (by norm_num)
    rw [hL] at h0
    simp at h0
  | top =>
    rw [hL] at hlt
    exact not_top_lt hlt
  | coe r =>
    rw [hL] at hlt
    have hr2 : r < 2 := EReal.coe_lt_coe_iff.mp hlt
    have hmid := hlt2 ((r + 2) / 2) (by linarith only [hr2])
    rw [hL] at hmid
    have hmR := EReal.coe_le_coe_iff.mp hmid
    linarith only [hr2, hmR]

/-- **Exact OpenAI Family 382 Equivalence (`0` Premises, `Track 62D`, `#444`):**
`(oaiERealIrrationalityExponent (Real.log 2 / Real.log 3) = 2) ↔ TwoThreeLogIrrationalityExponentTwo`. -/
theorem oai_ereal_exponent_two_iff_two_three_log_exponent_two :
    (oaiERealIrrationalityExponent (Real.log 2 / Real.log 3) = (2 : EReal)) ↔
      TwoThreeLogIrrationalityExponentTwo := by
  let α : ℝ := Real.log 2 / Real.log 3
  have hirr : Irrational α := irrational_log_two_div_log_three
  rw [← openai_period_exponent_two_iff_two_three_log_exponent_two]
  constructor
  · intro heq ε hε
    let w : ℝ := 2 + ε
    have hnot_freq : ¬ ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
        α ≠ (m : ℝ) / (n : ℝ) ∧ |α - (m : ℝ) / (n : ℝ)| < (n : ℝ) ^ (-w) := by
      intro hfreq
      have hle : (w : EReal) ≤ oaiERealIrrationalityExponent α := by
        unfold oaiERealIrrationalityExponent
        exact le_iSup_of_le w (le_iSup (fun _ => (w : EReal)) hfreq)
      rw [heq] at hle
      have hw2 : w ≤ 2 := EReal.coe_le_coe_iff.mp hle
      dsimp [w] at hw2; linarith only [hε, hw2]
    rw [Filter.not_frequently, Filter.eventually_atTop] at hnot_freq
    obtain ⟨N₀, hN0⟩ := hnot_freq
    have hev_rat : ∀ n : ℕ, 1 ≤ n → ∀ m : ℤ, α ≠ (m : ℝ) / (n : ℝ) := fun n hn m heq_rat => by
      have hq : α = ((m / n : ℚ) : ℝ) := by push_cast; exact heq_rat
      exact hirr.ne_rat (m / n) hq
    have htail : ∀ n : ℕ, N₀ ≤ n → 1 ≤ n → ∀ m : ℤ, (n : ℝ) ^ (-(2 + ε)) ≤ |α - (m : ℝ) / (n : ℝ)| := by
      intro n hn hn1 m
      have h := hN0 n hn
      push Not at h
      exact h m (hev_rat n hn1 m)
    have hfin_min : ∀ n : ℕ, 1 ≤ n → ∃ c_n : ℝ, 0 < c_n ∧
        ∀ m : ℤ, c_n ≤ |α - (m : ℝ) / (n : ℝ)| := fun n hn => by
      let k : ℤ := ⌊(n : ℝ) * α⌋
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hk_ne1 : α ≠ (k : ℝ) / (n : ℝ) := hev_rat n hn k
      have hk_ne2 : α ≠ ((k + 1 : ℤ) : ℝ) / (n : ℝ) := hev_rat n hn (k + 1)
      let c_n : ℝ := min |α - (k : ℝ) / (n : ℝ)| |α - ((k + 1 : ℤ) : ℝ) / (n : ℝ)|
      have hcn_pos : 0 < c_n := lt_min (abs_pos.mpr (sub_ne_zero.mpr hk_ne1))
        (abs_pos.mpr (sub_ne_zero.mpr hk_ne2))
      refine ⟨c_n, hcn_pos, fun m => ?_⟩
      have hk_le : (k : ℝ) ≤ (n : ℝ) * α := Int.floor_le ((n : ℝ) * α)
      have hk_lt1 : (n : ℝ) * α < (k : ℝ) + 1 := Int.lt_floor_add_one ((n : ℝ) * α)
      by_cases hm : m ≤ k
      · have hm_le : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
        have hmk : (m : ℝ) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hm_le hn_pos.le
        have hka : (k : ℝ) / (n : ℝ) ≤ α := (div_le_iff₀ hn_pos).mpr (by linarith only [hk_le])
        have hdiff : α - (k : ℝ) / (n : ℝ) ≤ α - (m : ℝ) / (n : ℝ) := by linarith only [hmk]
        calc c_n ≤ |α - (k : ℝ) / (n : ℝ)| := min_le_left _ _
          _ = α - (k : ℝ) / (n : ℝ) := abs_of_nonneg (by linarith only [hka])
          _ ≤ α - (m : ℝ) / (n : ℝ) := hdiff
          _ ≤ |α - (m : ℝ) / (n : ℝ)| := le_abs_self _
      · have hm_ge : k + 1 ≤ m := by omega
        have hm_geR : ((k + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        have hk1_le : ((k + 1 : ℤ) : ℝ) / (n : ℝ) ≤ (m : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right hm_geR hn_pos.le
        have hak1 : α < ((k + 1 : ℤ) : ℝ) / (n : ℝ) := by
          rw [lt_div_iff₀ hn_pos]; push_cast; linarith only [hk_lt1]
        have hdiff : ((k + 1 : ℤ) : ℝ) / (n : ℝ) - α ≤ (m : ℝ) / (n : ℝ) - α := by linarith only [hk1_le]
        calc c_n ≤ |α - ((k + 1 : ℤ) : ℝ) / (n : ℝ)| := min_le_right _ _
          _ = ((k + 1 : ℤ) : ℝ) / (n : ℝ) - α := by
              rw [abs_sub_comm]; exact abs_of_nonneg (by linarith only [hak1])
          _ ≤ (m : ℝ) / (n : ℝ) - α := hdiff
          _ ≤ |α - (m : ℝ) / (n : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
    have hlow : ∃ c_low : ℝ, 0 < c_low ∧
        ∀ n ∈ Finset.Ico 1 (max N₀ 1), ∀ m : ℤ, c_low ≤ |α - (m : ℝ) / (n : ℝ)| := by
      have hfin : ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) →
          ∃ c : ℝ, 0 < c ∧ ∀ n ∈ S, ∀ m : ℤ, c ≤ |α - (m : ℝ) / (n : ℝ)| := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; exact ⟨1, one_pos, fun _ hx => by simp at hx⟩
        | @insert a s ha ih =>
          intro hs
          obtain ⟨ca, hca, hPa⟩ := hfin_min a (hs a (Finset.mem_insert_self a s))
          obtain ⟨cs, hcs, hPs⟩ := ih fun n hn => hs n (Finset.mem_insert_of_mem hn)
          refine ⟨min ca cs, lt_min hca hcs, fun n hn m => ?_⟩
          rcases Finset.mem_insert.mp hn with rfl | hns
          · exact (min_le_left _ _).trans (hPa m)
          · exact (min_le_right _ _).trans (hPs n hns m)
      exact hfin (Finset.Ico 1 (max N₀ 1)) fun n hn => (Finset.mem_Ico.mp hn).1
    obtain ⟨c_low, hc_pos, hlow_bd⟩ := hlow
    refine ⟨min c_low 1, lt_min hc_pos one_pos, fun n m hn1 => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 + ε) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
    by_cases hn_lt : n < max N₀ 1
    · have hmem : n ∈ Finset.Ico 1 (max N₀ 1) := Finset.mem_Ico.mpr ⟨hn1, hn_lt⟩
      calc min c_low 1 / (n : ℝ) ^ (2 + ε) ≤ min c_low 1 := div_le_self (by positivity) hpow_ge1
        _ ≤ c_low := min_le_left _ _
        _ ≤ |α - (m : ℝ) / (n : ℝ)| := hlow_bd n hmem m
    · have hN0_le : N₀ ≤ n := by omega
      have ht := htail n hN0_le hn1 m
      have hneg : (n : ℝ) ^ (-(2 + ε)) = 1 / (n : ℝ) ^ (2 + ε) := by
        rw [Real.rpow_neg hn_pos.le, one_div]
      rw [hneg] at ht
      have hm_div : min c_low 1 / (n : ℝ) ^ (2 + ε) ≤ 1 / (n : ℝ) ^ (2 + ε) :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      exact hm_div.trans ht
  · intro h_oai
    refine le_antisymm ?_ (oai_ereal_exponent_ge_two_of_irrational hirr)
    unfold oaiERealIrrationalityExponent
    refine iSup_le fun w => iSup_le fun hfreq => ?_
    by_contra hnot
    have hlt_w : (2 : EReal) < (w : EReal) := lt_of_not_ge hnot
    have hw_gt2 : 2 < w := EReal.coe_lt_coe_iff.mp hlt_w
    let ε : ℝ := (w - 2) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith only [hw_gt2]
    obtain ⟨c, hc_pos, hbd⟩ := h_oai ε hε
    let N_cut : ℕ := Nat.ceil ((1 / c) ^ (1 / ε)) + 2
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨n, hn_ge, m, _, hlt_n⟩ := hfreq N_cut
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h1c_lt : (1 / c) ^ (1 / ε) < (n : ℝ) := by
      have hc := Nat.le_ceil ((1 / c) ^ (1 / ε))
      have hN : ((N_cut : ℕ) : ℝ) = (Nat.ceil ((1 / c) ^ (1 / ε)) : ℝ) + 2 := by
        dsimp [N_cut]; push_cast; ring
      have hnR : (N_cut : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      linarith only [hc, hN, hnR]
    have hpow_eps : 1 / c < (n : ℝ) ^ ε := by
      have h1 := Real.rpow_lt_rpow (by positivity) h1c_lt hε
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
    have hc_n : 1 < c * (n : ℝ) ^ ε := by
      have hm := (div_lt_iff₀ hc_pos).mp hpow_eps
      linarith only [hm]
    have hdiv_lt : (n : ℝ) ^ (-w) < c / (n : ℝ) ^ (2 + ε) := by
      rw [Real.rpow_neg hn_pos.le, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpow_w : (n : ℝ) ^ w = (n : ℝ) ^ (2 + ε) * (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn_pos]; congr 1; dsimp [ε]; ring
      calc (1 : ℝ) * (n : ℝ) ^ (2 + ε) = (n : ℝ) ^ (2 + ε) * 1 := by ring
        _ < (n : ℝ) ^ (2 + ε) * (c * (n : ℝ) ^ ε) := mul_lt_mul_of_pos_left hc_n (by positivity)
        _ = c * (n : ℝ) ^ w := by rw [hpow_w]; ring
    exact lt_irrefl _ ((hbd n m hn1).trans_lt (hlt_n.trans hdiv_lt))

/-! ## 3. Exact `𝔾ₘ` Curve-Period Integrals for `Real.log 2` & `Real.log 3` (`0` Premises) -/

/-- **Exact `𝔾ₘ` Algebraic-Path Curve-Period Integrals (`0` Premises, `Track 62D`, `#444`):**
`∫ s in 0..1, (1 + s)⁻¹ = Real.log 2` and `∫ s in 0..1, 2 * (1 + 2 * s)⁻¹ = Real.log 3`. -/
theorem gm_algebraic_path_log_period_integral :
    (∫ s in (0 : ℝ)..1, (1 + s)⁻¹ = Real.log 2) ∧
    (∫ s in (0 : ℝ)..1, 2 * (1 + 2 * s)⁻¹ = Real.log 3) := by
  constructor
  · have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => Real.log (1 + x)) ((1 + s)⁻¹) s := fun s hs => by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hs0 : 0 ≤ s := hs.1
      have hne : 1 + s ≠ 0 := by positivity
      have hd_aff : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id s).const_add 1
      have hl := hd_aff.log hne
      convert hl using 1
      ring
    have hcont : ContinuousOn (fun s : ℝ => (1 + s)⁻¹) (uIcc 0 1) := by
      refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hs0 : 0 ≤ s := hs.1
      exact (by positivity : (0 : ℝ) < 1 + s).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h11 : (1 : ℝ) + 1 = 2 := by ring
    have h10 : (1 : ℝ) + 0 = 1 := by ring
    rw [h11, h10, Real.log_one, sub_zero]
  · have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => Real.log (1 + 2 * x)) (2 * (1 + 2 * s)⁻¹) s := fun s hs => by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hs0 : 0 ≤ s := hs.1
      have hne : 1 + 2 * s ≠ 0 := by positivity
      have hd_aff : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 s := by
        simpa using ((hasDerivAt_id s).const_mul 2).const_add 1
      have hl := hd_aff.log hne
      convert hl using 1
      rw [div_eq_mul_inv, mul_comm]
    have hcont : ContinuousOn (fun s : ℝ => 2 * (1 + 2 * s)⁻¹) (uIcc 0 1) := by
      refine ContinuousOn.mul continuousOn_const
        (ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun s hs => ?_)
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hs0 : 0 ≤ s := hs.1
      exact (by positivity : (0 : ℝ) < 1 + 2 * s).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h2 : (1 : ℝ) + 2 * 1 = 3 := by ring
    have h0 : (1 : ℝ) + 2 * 0 = 1 := by ring
    rw [h2, h0, Real.log_one, sub_zero]

/-! ## 4. Principal Declaration `#444` (`Campaign 62 Synthesis`) -/

/-- **Principal Declaration `#444` (`Track 62D`: Verbatim OpenAI `EffectiveABC` 5-Step Cutoff,
`EReal` `iSup` Irrationality Exponent Bridge, `𝔾ₘ` Period Integrals, & Campaign 62 Summary):** -/
theorem openai_exact_comparator_cutoff_ereal_exponent_and_gm_period_synthesis :
    (∀ δ : ℝ, (oaiCut δ).Finite ∧ ((1, 1, 2) ∈ oaiCut δ) ∧ 0 < oaiOptimum δ ∧
      IsGreatest (oaiRatio δ '' oaiCut δ) (oaiOptimum δ)) ∧
    (OAIExactStrictCutoff →
      (∀ δ : ℝ, 0 < δ → IsLeast (oaiMultipliers δ) (oaiOptimum δ)) ∧
      EffectiveABCHypothesis) ∧
    ((2 : EReal) ≤ oaiERealIrrationalityExponent (Real.log 2 / Real.log 3) ∧
      ((oaiERealIrrationalityExponent (Real.log 2 / Real.log 3) = (2 : EReal)) ↔
        TwoThreeLogIrrationalityExponentTwo)) ∧
    (∫ s in (0 : ℝ)..1, (1 + s)⁻¹ = Real.log 2 ∧
      ∫ s in (0 : ℝ)..1, 2 * (1 + 2 * s)⁻¹ = Real.log 3) :=
  ⟨oaiCut_finite_and_optimal_attained,
   oai_strict_cutoff_implies_optimal_multiplier_and_effective_abc,
   ⟨oai_ereal_exponent_ge_two_of_irrational irrational_log_two_div_log_three,
    oai_ereal_exponent_two_iff_two_three_log_exponent_two⟩,
   gm_algebraic_path_log_period_integral⟩

end CollatzAnalytic.OpenAIComparatorExactCutoffERealExponentAndCurvePeriodCore

-- APAF Bioinformatics | OpenAIComparatorExactCutoffERealExponentAndCurvePeriodCore.lean | Approved | 2026-12-16
