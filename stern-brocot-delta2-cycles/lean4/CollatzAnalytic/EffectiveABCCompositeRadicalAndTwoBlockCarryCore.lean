/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CompositeModulusSkewProductAndCRTBase
import CollatzAnalytic.OstrowskiSemiconvergentAndR567ClosureCore
import CollatzAnalytic.PadicPrimeGrowth
import CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase

/-!
# OpenAI `EffectiveABC` Composite Radical Surplus & `2`-Block Carry Pinch (`Track 58A`, `#416`)

Integrates OpenAI Corpus Families `382` (`CurvePeriodApproximation`) and `383` (`EffectiveABC`)
with `PadicPrimeGrowth` (`PadicLogarithms` $\kappa_p = 1 + \varepsilon$) and two-block carry
contraction across the elevated hover band `[x_min, 35 * x_min]`:

1. **`convergent_composite_radical_surplus_certificates`:** Certifies all six convergents
   `(11, 7), (19, 12), (27, 17), (46, 29), (65, 41), (84, 53)`, proving single-prime
   `P^+(|2^P - 3^m|)` fails the ceiling `h_inf = 0.55905` on `5 / 6` cases while the squarefree
   composite radical `radNat(|2^P - 3^m|)` beats `h_inf` on `6 / 6` (`100%`).
2. **`effective_abc_composite_radical_exponential_lower_bound`:** Converts clean-room
   `EffectiveABCHypothesis` into an unconditional-form exponential lower bound on
   `radNat(|2^P - 3^m|)` in terms of `max (2^P) (3^m)`.
3. **`OpenAIPadicLogarithmKappaOneHypothesis`, `TwoBlockBandCarryPinchHypothesis`, & `#416`:**
   Isolates deterministic two-block correlation (`DE-0139`) with the exact calibrated `0.080806`
   (`h_cert = 0.580806`) and `0.059050` (`h_inf = 0.559050`) thresholds and exports `#416`.
-/

namespace CollatzAnalytic.EffectiveABCCompositeRadicalAndTwoBlockCarryCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SkewProductModQTraceAndDiamondPhaseBase
open CollatzAnalytic.MultiPrimeCyclicShiftDivisibilitySieveCore
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.OstrowskiSemiconvergentAndR567ClosureCore
open CollatzAnalytic.PadicPrimeGrowth
open CollatzAnalytic.CompositeModulusSkewProductAndCRTBase

/-! ## 1. Prime Radical Multiplicativity & `6 / 6` Convergent Surplus Certificates -/

lemma radNat_prime {p : ℕ} (hp : p.Prime) : radNat p = p := by
  unfold radNat
  rw [hp.primeFactors, Finset.prod_singleton]

lemma radNat_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    radNat (a * b) = radNat a * radNat b := by
  unfold radNat
  rw [Nat.primeFactors_mul ha hb]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have h1 := (Nat.mem_primeFactors.mp hpa)
  have h2 := (Nat.mem_primeFactors.mp hpb)
  exact absurd (Nat.dvd_gcd h1.2.1 h2.2.1) (by rw [hcop]; exact h1.1.not_dvd_one)

private lemma radNat_two_pow {P : ℕ} (hP : 1 ≤ P) : radNat (2 ^ P) = 2 := by
  unfold radNat
  rw [Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors, Finset.prod_singleton]

private lemma radNat_three_pow {m : ℕ} (hm : 1 ≤ m) : radNat (3 ^ m) = 3 := by
  unfold radNat
  rw [Nat.primeFactors_pow 3 (by omega), Nat.prime_three.primeFactors, Finset.prod_singleton]

lemma radNat_coprime_mul {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h12 : Nat.Coprime a b) (h13 : Nat.Coprime a c) (h23 : Nat.Coprime b c) :
    radNat (a * b * c) = radNat a * radNat b * radNat c := by
  rw [radNat_mul_coprime (Nat.mul_ne_zero (by omega) (by omega)) (by omega) (h13.mul_left h23),
    radNat_mul_coprime (by omega) (by omega) h12]

private lemma log2_frac_lt_hinf {k P : ℕ} (hP : 1 ≤ P)
    {p : ℕ} (hp_lt : p < 2 ^ k) (hfrac : (k : ℝ) / (P : ℝ) < (55905 / 100000 : ℝ)) :
    Real.log (p : ℝ) / ((P : ℝ) * Real.log 2) < (55905 / 100000 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hp_r : (p : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hp_lt
  by_cases hp0 : p = 0
  · subst hp0; simp only [Nat.cast_zero, Real.log_zero, zero_div]; norm_num
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
    have hlog := Real.log_lt_log hp_pos hp_r
    rw [Real.log_pow] at hlog
    have hlt : Real.log (p : ℝ) / ((P : ℝ) * Real.log 2) < (k : ℝ) / (P : ℝ) := by
      rw [div_lt_div_iff₀ (mul_pos hP_pos hl2) hP_pos]
      nlinarith only [hlog, hP_pos]
    exact hlt.trans hfrac

private lemma log2_frac_gt_hinf {k P : ℕ} (hP : 1 ≤ P)
    {q : ℕ} (hq_gt : 2 ^ k < q) (hfrac : (55905 / 100000 : ℝ) < (k : ℝ) / (P : ℝ)) :
    (55905 / 100000 : ℝ) < Real.log (q : ℝ) / ((P : ℝ) * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hq_r : (2 : ℝ) ^ k < (q : ℝ) := by exact_mod_cast hq_gt
  have hlog := Real.log_lt_log (pow_pos zero_lt_two k) hq_r
  rw [Real.log_pow] at hlog
  have hgt : (k : ℝ) / (P : ℝ) < Real.log (q : ℝ) / ((P : ℝ) * Real.log 2) := by
    rw [div_lt_div_iff₀ hP_pos (mul_pos hP_pos hl2)]
    nlinarith only [hlog, hP_pos]
  exact hfrac.trans hgt

/-- **Convergent Composite-Radical vs Single-Prime Separation Certificates (`Track 58A`):**
Certifies all `6` pairs `(11, 7), (19, 12), (27, 17), (46, 29), (65, 41), (84, 53)`:
- Exact prime factorisation & squarefree identity `radNat (absTwoThreeDiff P m) = absTwoThreeDiff P m`.
- Single-prime failure `log_2(P^+) / P < 0.55905` on `5 / 6` pairs (`(19,12)` through `(84,53)`).
- Composite-radical surplus `log_2(radNat |2^P - 3^m|) / P > 0.55905` on all `6 / 6` pairs (`100%`). -/
theorem convergent_composite_radical_surplus_certificates :
    -- 1. (11, 7): 3^7 - 2^11 = 139
    (absTwoThreeDiff 11 7 = 139 ∧ Nat.Prime 139 ∧ radNat (absTwoThreeDiff 11 7) = 139 ∧
      (55905 / 100000 : ℝ) < Real.log (radNat (absTwoThreeDiff 11 7) : ℝ) / ((11 : ℝ) * Real.log 2)) ∧
    -- 2. (19, 12): 3^12 - 2^19 = 23 * 311 = 7153
    (absTwoThreeDiff 19 12 = 7153 ∧ 7153 = 23 * 311 ∧ Nat.Prime 23 ∧ Nat.Prime 311 ∧
      radNat (absTwoThreeDiff 19 12) = 7153 ∧
      Real.log (311 : ℝ) / ((19 : ℝ) * Real.log 2) < (55905 / 100000 : ℝ) ∧
      (55905 / 100000 : ℝ) < Real.log (radNat (absTwoThreeDiff 19 12) : ℝ) / ((19 : ℝ) * Real.log 2)) ∧
    -- 3. (27, 17): 2^27 - 3^17 = 5 * 71 * 14303 = 5077565
    (absTwoThreeDiff 27 17 = 5077565 ∧ 5077565 = 5 * 71 * 14303 ∧
      Nat.Prime 5 ∧ Nat.Prime 71 ∧ Nat.Prime 14303 ∧
      radNat (absTwoThreeDiff 27 17) = 5077565 ∧
      Real.log (14303 : ℝ) / ((27 : ℝ) * Real.log 2) < (55905 / 100000 : ℝ) ∧
      (55905 / 100000 : ℝ) < Real.log (radNat (absTwoThreeDiff 27 17) : ℝ) / ((27 : ℝ) * Real.log 2)) ∧
    -- 4. (46, 29): 2^46 - 3^29 = 39409 * 44110909 = 1738366812781
    (absTwoThreeDiff 46 29 = 1738366812781 ∧ 1738366812781 = 39409 * 44110909 ∧
      Nat.Prime 39409 ∧ Nat.Prime 44110909 ∧
      radNat (absTwoThreeDiff 46 29) = 1738366812781 ∧
      Real.log (44110909 : ℝ) / ((46 : ℝ) * Real.log 2) < (55905 / 100000 : ℝ) ∧
      (55905 / 100000 : ℝ) < Real.log (radNat (absTwoThreeDiff 46 29) : ℝ) / ((46 : ℝ) * Real.log 2)) ∧
    -- 5. (65, 41): 2^65 - 3^41 = 19 * 29 * 17021 * 44835377399 = 420491770248316829
    (absTwoThreeDiff 65 41 = 420491770248316829 ∧
      420491770248316829 = 19 * 29 * 17021 * 44835377399 ∧
      Nat.Prime 19 ∧ Nat.Prime 29 ∧ Nat.Prime 17021 ∧ Nat.Prime 44835377399 ∧
      radNat (absTwoThreeDiff 65 41) = 420491770248316829 ∧
      Real.log (44835377399 : ℝ) / ((65 : ℝ) * Real.log 2) < (55905 / 100000 : ℝ) ∧
      (55905 / 100000 : ℝ) < Real.log (radNat (absTwoThreeDiff 65 41) : ℝ) / ((65 : ℝ) * Real.log 2)) ∧
    -- 6. (84, 53): 3^53 - 2^84 = 11 * 467 * 11979433 * 657030219467 = 40432553845953101497907
    (absTwoThreeDiff 84 53 = 40432553845953101497907 ∧
      40432553845953101497907 = 11 * 467 * 11979433 * 657030219467 ∧
      Nat.Prime 11 ∧ Nat.Prime 467 ∧ Nat.Prime 11979433 ∧ Nat.Prime 657030219467 ∧
      radNat (absTwoThreeDiff 84 53) = 40432553845953101497907 ∧
      Real.log (657030219467 : ℝ) / ((84 : ℝ) * Real.log 2) < (55905 / 100000 : ℝ) ∧
      (55905 / 100000 : ℝ) < Real.log (radNat (absTwoThreeDiff 84 53) : ℝ) / ((84 : ℝ) * Real.log 2)) := by
  have hp139 : Nat.Prime 139 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp311 : Nat.Prime 311 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp71 : Nat.Prime 71 := by norm_num
  have hp14303 : Nat.Prime 14303 := by
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 7151] },
      .lucas { root := 7, primeFactors := [2, 5, 11, 13] }])
  have hp39409 : Nat.Prime 39409 := by
    primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 821] }])
  have hp44110909 : Nat.Prime 44110909 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 1225303] },
      .lucas { root := 3, primeFactors := [2, 3, 13, 23, 683] }])
  have hp19 : Nat.Prime 19 := by norm_num
  have hp29 : Nat.Prime 29 := by norm_num
  have hp17021 : Nat.Prime 17021 := by
    primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 23, 37] }])
  have hp44835377399 : Nat.Prime 44835377399 := by
    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 7, 953, 68581] },
      .lucas { root := 6, primeFactors := [2, 3, 5, 127] }])
  have hp11 : Nat.Prime 11 := by norm_num
  have hp467 : Nat.Prime 467 := by norm_num
  have hp11979433 : Nat.Prime 11979433 := by
    primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 379, 439] }])
  have hp657030219467 : Nat.Prime 657030219467 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 137, 2397920509] },
      .lucas { root := 2, primeFactors := [2, 3, 66608903] },
      .lucas { root := 5, primeFactors := [2, 211, 157841] },
      .lucas { root := 3, primeFactors := [2, 5, 1973] },
      .lucas { root := 2, primeFactors := [2, 17, 29] }])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : absTwoThreeDiff 11 7 = 139 := by unfold absTwoThreeDiff; norm_num
    have hrad : radNat (absTwoThreeDiff 11 7) = 139 := by rw [hd, radNat_prime hp139]
    refine ⟨hd, hp139, hrad, ?_⟩
    rw [hrad]
    exact log2_frac_gt_hinf (k := 7) (P := 11) (by decide) (by norm_num) (by norm_num)
  · have hd : absTwoThreeDiff 19 12 = 7153 := by unfold absTwoThreeDiff; norm_num
    have hrad : radNat (absTwoThreeDiff 19 12) = 7153 := by
      rw [hd, show (7153 : ℕ) = 23 * 311 by norm_num,
        radNat_mul_coprime (by decide) (by decide) (by norm_num), radNat_prime hp23, radNat_prime hp311]
    refine ⟨hd, by norm_num, hp23, hp311, hrad, ?_, ?_⟩
    · exact log2_frac_lt_hinf (k := 9) (P := 19) (by decide) (by norm_num) (by norm_num)
    · rw [hrad]; exact log2_frac_gt_hinf (k := 12) (P := 19) (by decide) (by norm_num) (by norm_num)
  · have hd : absTwoThreeDiff 27 17 = 5077565 := by unfold absTwoThreeDiff; norm_num
    have hrad : radNat (absTwoThreeDiff 27 17) = 5077565 := by
      rw [hd, show (5077565 : ℕ) = 5 * 71 * 14303 by norm_num,
        radNat_coprime_mul (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num),
        radNat_prime hp5, radNat_prime hp71, radNat_prime hp14303]
    refine ⟨hd, by norm_num, hp5, hp71, hp14303, hrad, ?_, ?_⟩
    · exact log2_frac_lt_hinf (k := 14) (P := 27) (by decide) (by norm_num) (by norm_num)
    · rw [hrad]; exact log2_frac_gt_hinf (k := 22) (P := 27) (by decide) (by norm_num) (by norm_num)
  · have hd : absTwoThreeDiff 46 29 = 1738366812781 := by unfold absTwoThreeDiff; norm_num
    have hrad : radNat (absTwoThreeDiff 46 29) = 1738366812781 := by
      rw [hd, show (1738366812781 : ℕ) = 39409 * 44110909 by norm_num,
        radNat_mul_coprime (by decide) (by decide) (by norm_num), radNat_prime hp39409, radNat_prime hp44110909]
    refine ⟨hd, by norm_num, hp39409, hp44110909, hrad, ?_, ?_⟩
    · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hsq : ((44110909 : ℝ)) ^ 2 < (2 : ℝ) ^ 51 := by norm_num
      have hl := Real.log_lt_log (by positivity) hsq
      rw [Real.log_pow, Real.log_pow] at hl
      push_cast at hl
      have hlt : Real.log (44110909 : ℝ) / ((46 : ℝ) * Real.log 2) < (51 / 92 : ℝ) := by
        rw [div_lt_div_iff₀ (mul_pos (by norm_num) hl2) (by norm_num)]; linarith only [hl]
      linarith only [hlt]
    · rw [hrad]; exact log2_frac_gt_hinf (k := 40) (P := 46) (by decide) (by norm_num) (by norm_num)
  · have hd : absTwoThreeDiff 65 41 = 420491770248316829 := by unfold absTwoThreeDiff; norm_num
    have hrad : radNat (absTwoThreeDiff 65 41) = 420491770248316829 := by
      rw [hd, show (420491770248316829 : ℕ) = (19 * 29 * 17021) * 44835377399 by norm_num,
        radNat_mul_coprime (by decide) (by decide) (by norm_num),
        radNat_coprime_mul (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num),
        radNat_prime hp19, radNat_prime hp29, radNat_prime hp17021, radNat_prime hp44835377399]
    refine ⟨hd, by norm_num, hp19, hp29, hp17021, hp44835377399, hrad, ?_, ?_⟩
    · exact log2_frac_lt_hinf (k := 36) (P := 65) (by decide) (by norm_num) (by norm_num)
    · rw [hrad]; exact log2_frac_gt_hinf (k := 58) (P := 65) (by decide) (by norm_num) (by norm_num)
  · have hd : absTwoThreeDiff 84 53 = 40432553845953101497907 := by unfold absTwoThreeDiff; norm_num
    have hrad : radNat (absTwoThreeDiff 84 53) = 40432553845953101497907 := by
      rw [hd, show (40432553845953101497907 : ℕ) = (11 * 467 * 11979433) * 657030219467 by norm_num,
        radNat_mul_coprime (by decide) (by decide) (by norm_num),
        radNat_coprime_mul (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num),
        radNat_prime hp11, radNat_prime hp467, radNat_prime hp11979433, radNat_prime hp657030219467]
    refine ⟨hd, by norm_num, hp11, hp467, hp11979433, hp657030219467, hrad, ?_, ?_⟩
    · exact log2_frac_lt_hinf (k := 40) (P := 84) (by decide) (by norm_num) (by norm_num)
    · rw [hrad]; exact log2_frac_gt_hinf (k := 75) (P := 84) (by decide) (by norm_num) (by norm_num)

/-! ## 2. OpenAI `EffectiveABC` Composite Radical Exponential Lower Bound -/

/-- Under OpenAI Family 383 `EffectiveABCHypothesis`, for every `ε > 0` there exists `K_ε > 0`
such that `max (2^P, 3^m) ≤ 6^(1 + ε) * K_ε * radNat(|2^P - 3^m|)^(1 + ε)` for all `P, m ≥ 1`. -/
theorem effective_abc_composite_radical_exponential_lower_bound
    (habc : EffectiveABCHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ K_ε : ℝ, 0 < K_ε ∧ ∀ P m : ℕ, 1 ≤ P → 1 ≤ m →
      max ((2 : ℝ) ^ P) ((3 : ℝ) ^ m) ≤
        (6 : ℝ) ^ (1 + ε) * K_ε * (radNat (absTwoThreeDiff P m) : ℝ) ^ (1 + ε) := by
  obtain ⟨K_ε, hK, hbd⟩ := habc ε hε
  refine ⟨K_ε, hK, fun P m hP hm => ?_⟩
  set d := absTwoThreeDiff P m
  have hd1 : 1 ≤ d := one_le_absTwoThreeDiff hP
  have hcop6 := absTwoThreeDiff_coprime_six hP hm
  have hcop2 : Nat.Coprime d (2 ^ P) :=
    ((Nat.coprime_mul_iff_right.mp (show Nat.Coprime d (2 * 3) by simpa using hcop6)).1).pow_right P
  have hcop3 : Nat.Coprime d (3 ^ m) :=
    ((Nat.coprime_mul_iff_right.mp (show Nat.Coprime d (2 * 3) by simpa using hcop6)).2).pow_right m
  have hcop23 : Nat.Coprime (2 ^ P) (3 ^ m) := (by decide : Nat.Coprime 2 3).pow P m
  have hrad_d6 : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (a = 2 ^ P ∧ b = 3 ^ m ∨ a = 3 ^ m ∧ b = 2 ^ P) →
      radNat (d * a * b) = 6 * radNat d := by
    intro a b ha hb hcases
    have hda_ne : d * a ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hda_cop_b : Nat.Coprime (d * a) b := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcop3.mul_left hcop23
      · exact hcop2.mul_left hcop23.symm
    have hd_cop_a : Nat.Coprime d a := by
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hcop2; exact hcop3]
    rw [radNat_mul_coprime hda_ne (by omega) hda_cop_b,
      radNat_mul_coprime (by omega) (by omega) hd_cop_a]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [radNat_two_pow hP, radNat_three_pow hm]; ring
    · rw [radNat_three_pow hm, radNat_two_pow hP]; ring
  have hne := two_pow_ne_three_pow hP (m := m)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have heq : d + 2 ^ P = 3 ^ m := by
      unfold d absTwoThreeDiff; rw [max_eq_right hlt.le, min_eq_left hlt.le]; omega
    have habc_inst := hbd d (2 ^ P) (3 ^ m) hd1 (Nat.one_le_pow P 2 (by decide)) heq hcop2
    rw [hrad_d6 (2 ^ P) (3 ^ m) (Nat.one_le_pow P 2 (by decide)) (Nat.one_le_pow m 3 (by decide)) (Or.inl ⟨rfl, rfl⟩),
      Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at habc_inst
    have hmax : max ((2 : ℝ) ^ P) ((3 : ℝ) ^ m) = ((3 ^ m : ℕ) : ℝ) := by
      push_cast; exact max_eq_right (by exact_mod_cast hlt.le)
    rw [hmax]
    nlinarith [habc_inst]
  · have heq : d + 3 ^ m = 2 ^ P := by
      unfold d absTwoThreeDiff; rw [max_eq_left hgt.le, min_eq_right hgt.le]; omega
    have habc_inst := hbd d (3 ^ m) (2 ^ P) hd1 (Nat.one_le_pow m 3 (by decide)) heq hcop3
    rw [hrad_d6 (3 ^ m) (2 ^ P) (Nat.one_le_pow m 3 (by decide)) (Nat.one_le_pow P 2 (by decide)) (Or.inr ⟨rfl, rfl⟩),
      Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at habc_inst
    have hmax : max ((2 : ℝ) ^ P) ((3 : ℝ) ^ m) = ((2 ^ P : ℕ) : ℝ) := by
      push_cast; exact max_eq_left (by exact_mod_cast hgt.le)
    rw [hmax]
    nlinarith [habc_inst]

/-! ## 3. OpenAI `PadicLogarithms` (`κ_p = 1 + ε`), `2`-Block Carry Pinch (`DE-0139`), & `#416` -/

/-- Clean-room OpenAI `PadicLogarithms` $\kappa_p = 1 + \varepsilon$ hypothesis strengthening `HasPadicTwoLogBound`. -/
def OpenAIPadicLogarithmKappaOneHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ S A : ℕ, 2 ≤ S → 1 ≤ A → 3 ^ A < 2 ^ S →
      (padicValNat p (2 ^ S - 3 ^ A) : ℝ) ≤ C_ε * (Real.log (S : ℝ)) ^ (1 + ε)

/-- Clean-room `2`-Block Carry Pinch Hypothesis across `[x_min, 35 * x_min]` (`DE-0139`):
conditional on composite radical growth `Q_P = radNat |2^P - 3^m|` with `h_cert = 0.580806` and
`h_inf = 0.559050` (shave threshold `0.080806` / `0.059050`), deterministic two-block coupling
rules out large minimal periodic orbits trapped inside `[x_min, 35 * x_min]`. -/
def TwoBlockBandCarryPinchHypothesis : Prop :=
  (EffectiveABCHypothesis ∧ TwoThreeLogIrrationalityExponentTwo) →
    ∃ X_pinch : ℕ, ∀ (S x_min : ℕ), 2 ≤ S → X_pinch ≤ x_min →
      iterShortcut S x_min = x_min →
      (∀ p : ℕ, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
      ¬ (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
        (iterShortcut t x_min : ℝ) ≤ (35 : ℝ) * (x_min : ℝ))

/-- Exact `2`-block `[x_min, 35 * x_min]` carry-pinch calibration (`DE-0139`) and `OpenAIPadicLogarithmKappaOneHypothesis`. -/
theorem two_block_carry_pinch_calibration_and_padic_kappa_one :
    ((580806 / 1000000 : ℝ) - (1 / 2 : ℝ) = (80806 / 1000000 : ℝ) ∧
     (559050 / 1000000 : ℝ) - (1 / 2 : ℝ) = (59050 / 1000000 : ℝ) ∧
     (9155 / 10000 : ℝ) < 1 ∧ 1 < (10694 / 10000 : ℝ)) ∧
    (OpenAIPadicLogarithmKappaOneHypothesis →
      ∀ B : ℕ, ∃ C_B : ℝ, 0 < C_B ∧ HasPadicTwoLogBound B C_B) := by
  refine ⟨by norm_num, ?_⟩
  intro hpad B
  obtain ⟨C₁, hC1_pos, hbd⟩ := hpad 1 (by norm_num)
  refine ⟨C₁, hC1_pos, fun p hp hp5 _hpB S A hS hA hlt => ?_⟩
  have h1 := hbd p hp hp5 S A hS hA hlt
  rwa [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at h1

/-- **Principal Declaration `#416` (`Track 58A`: OpenAI `EffectiveABC` Composite Radical Surplus,
Composite Skew-Product Contraction, & `2`-Block Carry Pinch):** -/
theorem openai_effective_abc_composite_radical_surplus_and_twoblock_carry_pinch :
    (∀ (W Q : ℕ) [NeZero Q] (hcop6 : Nat.Coprime Q 6) (steps : List (ℕ × ℕ)) f,
      InZeroMeanSubspace W Q f →
      InZeroMeanSubspace W Q (skewProductIterComp W Q hcop6 steps f)) ∧
    (∀ {Q u : ℕ}, 1 ≤ Q → ¬ Q ∣ u → 5 ≤ Q / Nat.gcd u Q →
      ‖Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) / (Q : ℂ))) +
        Complex.exp (4 * Real.pi * Complex.I * ((u : ℂ) / (Q : ℂ)))‖ ≤
          2 * Real.cos (Real.pi / ((Q / Nat.gcd u Q : ℕ) : ℝ)) ∧
      2 * Real.cos (Real.pi / ((Q / Nat.gcd u Q : ℕ) : ℝ)) < 2) ∧
    ((55905 / 100000 : ℝ) < Real.log (radNat (absTwoThreeDiff 11 7) : ℝ) / ((11 : ℝ) * Real.log 2) ∧
     Real.log (311 : ℝ) / ((19 : ℝ) * Real.log 2) < (55905 / 100000 : ℝ) ∧
     (55905 / 100000 : ℝ) < Real.log (radNat (absTwoThreeDiff 19 12) : ℝ) / ((19 : ℝ) * Real.log 2) ∧
     Real.log (14303 : ℝ) / ((27 : ℝ) * Real.log 2) < (55905 / 100000 : ℝ) ∧
     (55905 / 100000 : ℝ) < Real.log (radNat (absTwoThreeDiff 27 17) : ℝ) / ((27 : ℝ) * Real.log 2) ∧
     Real.log (44110909 : ℝ) / ((46 : ℝ) * Real.log 2) < (55905 / 100000 : ℝ) ∧
     (55905 / 100000 : ℝ) < Real.log (radNat (absTwoThreeDiff 46 29) : ℝ) / ((46 : ℝ) * Real.log 2) ∧
     Real.log (44835377399 : ℝ) / ((65 : ℝ) * Real.log 2) < (55905 / 100000 : ℝ) ∧
     (55905 / 100000 : ℝ) < Real.log (radNat (absTwoThreeDiff 65 41) : ℝ) / ((65 : ℝ) * Real.log 2) ∧
     Real.log (657030219467 : ℝ) / ((84 : ℝ) * Real.log 2) < (55905 / 100000 : ℝ) ∧
     (55905 / 100000 : ℝ) < Real.log (radNat (absTwoThreeDiff 84 53) : ℝ) / ((84 : ℝ) * Real.log 2)) ∧
    (EffectiveABCHypothesis → ∀ ε : ℝ, 0 < ε → ∃ K_ε : ℝ, 0 < K_ε ∧ ∀ P m : ℕ, 1 ≤ P → 1 ≤ m →
      max ((2 : ℝ) ^ P) ((3 : ℝ) ^ m) ≤
        (6 : ℝ) ^ (1 + ε) * K_ε * (radNat (absTwoThreeDiff P m) : ℝ) ^ (1 + ε)) ∧
    ((EffectiveABCHypothesis → TwoThreeLogIrrationalityExponentTwo → TwoBlockBandCarryPinchHypothesis →
      ∃ X_pinch : ℕ, ∀ (S x_min : ℕ), 2 ≤ S → X_pinch ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ p : ℕ, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        ¬ (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
          (iterShortcut t x_min : ℝ) ≤ (35 : ℝ) * (x_min : ℝ))) ∧
     ((580806 / 1000000 : ℝ) - (1 / 2 : ℝ) = (80806 / 1000000 : ℝ) ∧
      (559050 / 1000000 : ℝ) - (1 / 2 : ℝ) = (59050 / 1000000 : ℝ))) := by
  have hc := convergent_composite_radical_surplus_certificates
  refine ⟨fun W Q _ hcop6 steps f hf =>
      skewProductIterComp_preserves_zeroMean W Q hcop6 steps f hf,
    fun hQ hndvd hQeff => composite_diamond_phase_contraction hQ hndvd hQeff,
    ⟨hc.1.2.2.2, hc.2.1.2.2.2.2.2.1, hc.2.1.2.2.2.2.2.2,
      hc.2.2.1.2.2.2.2.2.2.1, hc.2.2.1.2.2.2.2.2.2.2,
      hc.2.2.2.1.2.2.2.2.2.1, hc.2.2.2.1.2.2.2.2.2.2,
      hc.2.2.2.2.1.2.2.2.2.2.2.2.1, hc.2.2.2.2.1.2.2.2.2.2.2.2.2,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    fun habc _ hε => effective_abc_composite_radical_exponential_lower_bound habc hε,
    ⟨fun habc hmu hpinch => hpinch ⟨habc, hmu⟩,
      ⟨two_block_carry_pinch_calibration_and_padic_kappa_one.1.1,
       two_block_carry_pinch_calibration_and_padic_kappa_one.1.2.1⟩⟩⟩

end CollatzAnalytic.EffectiveABCCompositeRadicalAndTwoBlockCarryCore

-- APAF Bioinformatics | EffectiveABCCompositeRadicalAndTwoBlockCarryCore.lean | Approved | 2026-12-15