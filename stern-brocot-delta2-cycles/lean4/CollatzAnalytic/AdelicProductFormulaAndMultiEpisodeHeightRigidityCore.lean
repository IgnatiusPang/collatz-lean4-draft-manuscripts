/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CanonicalZeroClimbValleyDecompositionAndMultiValleyABCCore
import CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore

/-!
# Rational Adelic Product Formula & `{∞, 2, 3, p ≥ 5}` Multi-Episode Height Rigidity (`#464`)

Resolves Track 66B (`OAI/NumberTheory/Adeles` rational product formula on `ℚˣ` coupled with
canonical zero-climb `1`-valley `{2, 3}`-adic norms, unconditional supercritical `exp(C / 3)`
drift rigidity, and tame-prime radical growth):
1. **Clean-Room `OAI/NumberTheory/Adeles` Rational Product Formula (`0` Premises):**
   Defines `adelicInfNorm q := |(q : ℝ)|` and `adelicPrimeNorm p q := p^{v_p(q.den) - v_p(q.num)}`,
   and proves for every nonzero rational `q ≠ 0` and every `S ⊇ adelicSupport q`:
   `adelicInfNorm q * ∏ p ∈ S, adelicPrimeNorm p q = 1`,
   along with the explicit `{∞, 2, 3}` vs tame-prime (`p ∉ {2, 3}`) factorisation.
2. **Canonical Zero-Climb `1`-Valley `{∞, 2, 3}`-Adic Valuation:**
   Evaluates `adelicInfNorm`, `adelicPrimeNorm 2`, and the adelic product law on `#459`'s
   canonical valley step ratio `canonValleyStepRat` and gap ratio `canonValleyGapRat`,
   showing unconditionally `adelicPrimeNorm 2 = 2^{a_t + K_{2, t}}`.
3. **Unconditional `exp(C / 3)` Supercritical Multiplicative Drift & Tame Radical Chain:**
   Proves `2^{ΔS_K(N)} u(N + K) ≤ exp(C / 3) * 3^K u(N)` across arbitrary horizons `K` and
   `r`-episode canonical chains (`∀ u, ∑ 1/u ≤ C`), plus conditional `EffectiveABC` tame radical growth.
-/

namespace CollatzAnalytic.AdelicProductFormulaAndMultiEpisodeHeightRigidityCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore
open CollatzAnalytic.CanonicalZeroClimbValleyDecompositionAndMultiValleyABCCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore

/-! ## 1. Clean-Room `OAI/NumberTheory/Adeles` Rational Product Formula on `ℚˣ` -/

/-- Archimedean absolute value `|q|_∞` on `ℚ`. -/
noncomputable def adelicInfNorm (q : ℚ) : ℝ :=
  |(q : ℝ)|

/-- `p`-adic absolute value `p^{-v_p(n)}` on nonzero natural numbers `n`. -/
noncomputable def natPrimeNorm (p n : ℕ) : ℝ :=
  (p : ℝ) ^ (-(n.factorization p : ℤ))

/-- `p`-adic absolute value `|q|_p = p^{v_p(q.den) - v_p(q.num.natAbs)}` on `ℚ`. -/
noncomputable def adelicPrimeNorm (p : ℕ) (q : ℚ) : ℝ :=
  (p : ℝ) ^ ((q.den.factorization p : ℤ) - (q.num.natAbs.factorization p : ℤ))

/-- Finite prime support of `q : ℚ` combining numerator and denominator prime factors. -/
def adelicSupport (q : ℚ) : Finset ℕ :=
  q.num.natAbs.factorization.support ∪ q.den.factorization.support

/-- Every prime in `adelicSupport q` is at least `2`. -/
lemma apfm_two_le_of_mem_support {q : ℚ} {p : ℕ} (hp : p ∈ adelicSupport q) : 2 ≤ p := by
  unfold adelicSupport at hp
  rcases Finset.mem_union.mp hp with hnum | hden
  · exact (Nat.prime_of_mem_primeFactors (Nat.support_factorization _ ▸ hnum)).two_le
  · exact (Nat.prime_of_mem_primeFactors (Nat.support_factorization _ ▸ hden)).two_le

/-- Outside `adelicSupport q`, every `p`-adic norm `adelicPrimeNorm p q` equals `1`. -/
lemma apfm_adelicPrimeNorm_eq_one_of_not_mem {q : ℚ} {p : ℕ} (hp : p ∉ adelicSupport q) :
    adelicPrimeNorm p q = 1 := by
  unfold adelicSupport at hp
  rw [Finset.mem_union, not_or] at hp
  have h1 : q.num.natAbs.factorization p = 0 := by
    by_contra hne
    exact hp.1 (Finsupp.mem_support_iff.mpr hne)
  have h2 : q.den.factorization p = 0 := by
    by_contra hne
    exact hp.2 (Finsupp.mem_support_iff.mpr hne)
  simp [adelicPrimeNorm, h1, h2]

/-- Exact finite-product factorisation of `natPrimeNorm p n` for any `n ≠ 0` and any
`S ⊇ n.factorization.support`. -/
theorem apfm_nat_prod_primeNorm {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.factorization.support ⊆ S) :
    ∏ p ∈ S, natPrimeNorm p n = (1 : ℝ) / (n : ℝ) := by
  have hfac : ∏ p ∈ n.factorization.support, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hfacR : (∏ p ∈ n.factorization.support, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℝ) hfac
  have hsub_supp : ∏ p ∈ n.factorization.support, natPrimeNorm p n = (1 : ℝ) / (n : ℝ) := by
    have hpt : ∀ p ∈ n.factorization.support,
        natPrimeNorm p n = ((p : ℝ) ^ n.factorization p)⁻¹ := by
      intro p _
      unfold natPrimeNorm
      rw [zpow_neg, zpow_natCast]
    calc ∏ p ∈ n.factorization.support, natPrimeNorm p n
        = ∏ p ∈ n.factorization.support, ((p : ℝ) ^ n.factorization p)⁻¹ :=
            Finset.prod_congr rfl hpt
      _ = (∏ p ∈ n.factorization.support, (p : ℝ) ^ n.factorization p)⁻¹ := by
            simp only [Finset.prod_inv_distrib]
      _ = ((n : ℝ))⁻¹ := by rw [hfacR]
      _ = (1 : ℝ) / (n : ℝ) := (one_div _).symm
  have hsub_S : ∏ p ∈ S, natPrimeNorm p n = ∏ p ∈ n.factorization.support, natPrimeNorm p n := by
    symm
    refine Finset.prod_subset hS fun p _ hp_not => ?_
    have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp_not
    simp [natPrimeNorm, h0]
  rw [hsub_S, hsub_supp]

/-- Multiplicative splitting `adelicPrimeNorm p q = natPrimeNorm p q.num.natAbs / natPrimeNorm p q.den`
whenever `p ≠ 0` or `p ∈ adelicSupport q`. -/
lemma apfm_adelicPrimeNorm_eq_ratio {q : ℚ} {p : ℕ} (hp : p ≠ 0) :
    adelicPrimeNorm p q = natPrimeNorm p q.num.natAbs / natPrimeNorm p q.den := by
  unfold adelicPrimeNorm natPrimeNorm
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  rw [zpow_sub₀ hpR, zpow_neg, zpow_neg]
  field_simp [zpow_ne_zero _ hpR]

/-- **Exact `0`-Premise Rational Adelic Product Formula on `ℚˣ`:**
For every `q : ℚ` (`q ≠ 0`) and every finite set `S` containing `adelicSupport q`,
`adelicInfNorm q * ∏ p ∈ S, adelicPrimeNorm p q = 1`. -/
theorem apfm_rational_adelic_product_formula {q : ℚ} (hq : q ≠ 0) {S : Finset ℕ}
    (hS : adelicSupport q ⊆ S) :
    adelicInfNorm q * ∏ p ∈ S, adelicPrimeNorm p q = 1 := by
  have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hden_ne : q.den ≠ 0 := q.den_nz
  have hnum_supp : q.num.natAbs.factorization.support ⊆ adelicSupport q := Finset.subset_union_left
  have hden_supp : q.den.factorization.support ⊆ adelicSupport q := Finset.subset_union_right
  have hsupp_prod : ∏ p ∈ adelicSupport q, adelicPrimeNorm p q =
      (q.den : ℝ) / (q.num.natAbs : ℝ) := by
    have hpt : ∀ p ∈ adelicSupport q,
        adelicPrimeNorm p q = natPrimeNorm p q.num.natAbs / natPrimeNorm p q.den := by
      intro p hp
      have hp2 := apfm_two_le_of_mem_support hp
      exact apfm_adelicPrimeNorm_eq_ratio (by omega)
    rw [Finset.prod_congr rfl hpt, Finset.prod_div_distrib]
    rw [apfm_nat_prod_primeNorm hnum_ne hnum_supp, apfm_nat_prod_primeNorm hden_ne hden_supp]
    have hnumR : (q.num.natAbs : ℝ) ≠ 0 := by exact_mod_cast hnum_ne
    have hdenR : (q.den : ℝ) ≠ 0 := by exact_mod_cast hden_ne
    field_simp [hnumR, hdenR]
  have hS_prod : ∏ p ∈ S, adelicPrimeNorm p q = ∏ p ∈ adelicSupport q, adelicPrimeNorm p q := by
    symm
    refine Finset.prod_subset hS fun p _ hp_not => apfm_adelicPrimeNorm_eq_one_of_not_mem hp_not
  have hinf : adelicInfNorm q = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    unfold adelicInfNorm
    rw [Rat.cast_def, abs_div]
    have hnum_abs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hden_abs : |(q.den : ℝ)| = (q.den : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [hnum_abs, hden_abs]
  rw [hS_prod, hsupp_prod, hinf]
  have hnumR : (q.num.natAbs : ℝ) ≠ 0 := by exact_mod_cast hnum_ne
  have hdenR : (q.den : ℝ) ≠ 0 := by exact_mod_cast hden_ne
  field_simp [hnumR, hdenR]

/-- **`{∞, 2, 3}` vs Tame-Prime (`p ∉ {2, 3}`) Adelic Splitting Formula (`0` Premises):**
For every `q ≠ 0` and every `S ⊇ adelicSupport q ∪ {2, 3}`,
`adelicInfNorm q * adelicPrimeNorm 2 q * adelicPrimeNorm 3 q * ∏_{p ∈ (S.erase 2).erase 3} adelicPrimeNorm p q = 1`. -/
theorem apfm_rational_adelic_two_three_tame_split {q : ℚ} (hq : q ≠ 0) {S : Finset ℕ}
    (hS : adelicSupport q ⊆ S) (h2 : 2 ∈ S) (h3 : 3 ∈ S) :
    adelicInfNorm q * adelicPrimeNorm 2 q * adelicPrimeNorm 3 q *
      (∏ p ∈ (S.erase 2).erase 3, adelicPrimeNorm p q) = 1 := by
  have h3_mem : 3 ∈ S.erase 2 := Finset.mem_erase.mpr ⟨by decide, h3⟩
  have hprod23 : ∏ p ∈ S, adelicPrimeNorm p q =
      adelicPrimeNorm 2 q * (adelicPrimeNorm 3 q * ∏ p ∈ (S.erase 2).erase 3, adelicPrimeNorm p q) := by
    rw [← Finset.mul_prod_erase S (fun p => adelicPrimeNorm p q) h2,
      ← Finset.mul_prod_erase (S.erase 2) (fun p => adelicPrimeNorm p q) h3_mem]
  have hfull := apfm_rational_adelic_product_formula hq hS
  rw [hprod23] at hfull
  simpa [mul_assoc] using hfull

/-! ## 2. Canonical Zero-Climb `1`-Valley `{∞, 2, 3}`-Adic Evaluations (`#459`) -/

/-- Canonical `1`-valley gap ratio `(2^{a - 1} - 1) / (2^{a + K₂} * m₁)` on `ℚ`. -/
noncomputable def canonValleyGapRat (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) : ℚ :=
  let K1 := canonClimbLen u N
  let K2 := canonClimbLen u (canonNextStep u N)
  let a := syrExp u hu (N + K1)
  let m1 := canonOddCore u (canonNextStep u N)
  ((2 ^ (a - 1) - 1 : ℕ) : ℚ) / ((2 ^ (a + K2) * m1 : ℕ) : ℚ)

/-- Canonical `1`-valley step ratio `3^{K₁ + 1} m₀ / (2^{a + K₂} * m₁)` on `ℚ`. -/
noncomputable def canonValleyStepRat (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) : ℚ :=
  let K1 := canonClimbLen u N
  let K2 := canonClimbLen u (canonNextStep u N)
  let a := syrExp u hu (N + K1)
  let m0 := canonOddCore u N
  let m1 := canonOddCore u (canonNextStep u N)
  ((3 ^ (K1 + 1) * m0 : ℕ) : ℚ) / ((2 ^ (a + K2) * m1 : ℕ) : ℚ)

private lemma apfm_rat_two_adic_odd_over_pow2_mul_odd {A B m : ℕ} (k : ℕ)
    (hA_odd : A % 2 = 1) (hm_odd : m % 2 = 1) (hB : B = 2 ^ k * m) :
    adelicPrimeNorm 2 ((A : ℚ) / (B : ℚ)) = (2 : ℝ) ^ k := by
  have hA_pos : 0 < A := by omega
  have hm_pos : 0 < m := by omega
  have hB_pos : 0 < B := by rw [hB]; positivity
  have hB_ne : B ≠ 0 := by omega
  let q : ℚ := (A : ℚ) / (B : ℚ)
  have hnum_mul : q.num.natAbs * B = A * q.den := by
    have hq_rat : (q.num : ℚ) / (q.den : ℚ) = (A : ℚ) / (B : ℚ) := by
      rw [Rat.num_div_den]
    have hdenQ : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hBQ : (B : ℚ) ≠ 0 := by exact_mod_cast hB_ne
    have hQ : (q.num : ℚ) * (B : ℚ) = (A : ℚ) * (q.den : ℚ) := by
      field_simp [hdenQ, hBQ] at hq_rat
      linarith
    have hZ : q.num * (B : ℤ) = (A : ℤ) * (q.den : ℤ) := by exact_mod_cast hQ
    have hZ_abs := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul] using hZ_abs
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hnum_dvd : q.num.natAbs ∣ A := by
    have h1 : q.num.natAbs ∣ A * q.den := ⟨B, hnum_mul.symm⟩
    exact hcop.dvd_of_dvd_mul_right h1
  have hnum_odd : q.num.natAbs % 2 = 1 := by
    rcases hnum_dvd with ⟨t, ht⟩
    have hmul : (q.num.natAbs * t) % 2 = 1 := by simpa [ht] using hA_odd
    rw [Nat.mul_mod] at hmul
    rcases Nat.mod_two_eq_zero_or_one q.num.natAbs with h0 | h1 <;> simp_all
  have hnum_fac2 : q.num.natAbs.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have h2pow_dvd : 2 ^ k ∣ q.den := by
    have h2dvd_lhs : 2 ^ k ∣ q.num.natAbs * B := by
      rw [hB]
      exact ⟨q.num.natAbs * m, by ring⟩
    rw [hnum_mul] at h2dvd_lhs
    have hcop_A : Nat.Coprime (2 ^ k) A := by
      refine Nat.Coprime.pow_left k ?_
      rw [Nat.prime_two.coprime_iff_not_dvd]
      omega
    exact hcop_A.dvd_of_dvd_mul_left h2dvd_lhs
  rcases h2pow_dvd with ⟨r, hr⟩
  have hmul_cancel : q.num.natAbs * m = A * r := by
    have h1 : 2 ^ k * (q.num.natAbs * m) = 2 ^ k * (A * r) := by
      calc 2 ^ k * (q.num.natAbs * m)
          = q.num.natAbs * (2 ^ k * m) := by ring
        _ = q.num.natAbs * B := by rw [hB]
        _ = A * q.den := hnum_mul
        _ = A * (2 ^ k * r) := by rw [hr]
        _ = 2 ^ k * (A * r) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1
  have hr_odd : r % 2 = 1 := by
    have hodd_lhs : (q.num.natAbs * m) % 2 = 1 := by
      rw [Nat.mul_mod, hnum_odd, hm_odd]
    rw [hmul_cancel, Nat.mul_mod] at hodd_lhs
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1 <;> simp_all
  have hr_ne : r ≠ 0 := by omega
  have hr_fac2 : r.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hden_fac2 : q.den.factorization 2 = k := by
    rw [hr, Nat.factorization_mul (by positivity) hr_ne, Finsupp.add_apply, hr_fac2, add_zero,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  change adelicPrimeNorm 2 q = (2 : ℝ) ^ k
  unfold adelicPrimeNorm
  rw [hden_fac2, hnum_fac2, Nat.cast_zero, sub_zero, zpow_natCast]
  norm_num

/-- **Exact `{∞, 2, 3, p ≥ 5}` Adelic Evaluation on `#459`'s Canonical `1`-Valley:**
Both `canonValleyStepRat` and `canonValleyGapRat` sum to `1`, satisfy exact `2`-adic valuation
`|·|_2 = 2^{a_t + K_{2, t}}` (`0` premises), and obey the exact adelic product formula over
`{∞, 2, 3, p ≥ 5}`. -/
theorem apfm_canonical_valley_adelic_identity {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) :
    canonValleyStepRat u hu N + canonValleyGapRat u hu N = 1 ∧
    adelicPrimeNorm 2 (canonValleyStepRat u hu N) =
      (2 : ℝ) ^ (syrExp u hu (N + canonClimbLen u N) + canonClimbLen u (canonNextStep u N)) ∧
    adelicPrimeNorm 2 (canonValleyGapRat u hu N) =
      (2 : ℝ) ^ (syrExp u hu (N + canonClimbLen u N) + canonClimbLen u (canonNextStep u N)) ∧
    ∀ {S : Finset ℕ}, adelicSupport (canonValleyGapRat u hu N) ⊆ S → 2 ∈ S → 3 ∈ S →
      adelicInfNorm (canonValleyGapRat u hu N) *
        adelicPrimeNorm 2 (canonValleyGapRat u hu N) *
        adelicPrimeNorm 3 (canonValleyGapRat u hu N) *
        (∏ p ∈ (S.erase 2).erase 3, adelicPrimeNorm p (canonValleyGapRat u hu N)) = 1 := by
  have hc := canonical_zero_climb_valley_identity hu N
  rcases hc with ⟨_, _, _, hid, hm0_pos, hm0_odd, hm1_pos, hm1_odd, hgap_pos, hgap_odd⟩
  let K1 := canonClimbLen u N
  let K2 := canonClimbLen u (canonNextStep u N)
  let a := syrExp u hu (N + K1)
  let m0 := canonOddCore u N
  let m1 := canonOddCore u (canonNextStep u N)
  have hden_pos : 0 < 2 ^ (a + K2) * m1 := Nat.mul_pos (Nat.pow_pos (by decide)) hm1_pos
  have hdenQ : ((2 ^ (a + K2) * m1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hstep_gap_sum : canonValleyStepRat u hu N + canonValleyGapRat u hu N = 1 := by
    unfold canonValleyStepRat canonValleyGapRat
    rw [← add_div]
    have hidQ : ((3 ^ (K1 + 1) * m0 : ℕ) : ℚ) + ((2 ^ (a - 1) - 1 : ℕ) : ℚ) =
        ((2 ^ (a + K2) * m1 : ℕ) : ℚ) := by
      exact_mod_cast hid
    rw [hidQ, div_self hdenQ]
  have hnum_step_odd : (3 ^ (K1 + 1) * m0) % 2 = 1 := by
    have h3 : (3 ^ (K1 + 1)) % 2 = 1 := by
      have hpow : 3 ^ (K1 + 1) ≡ 1 ^ (K1 + 1) [MOD 2] := Nat.ModEq.pow (K1 + 1) rfl
      simpa [Nat.ModEq] using hpow
    rw [Nat.mul_mod, h3, hm0_odd]
  have hgap_ne : canonValleyGapRat u hu N ≠ 0 := by
    unfold canonValleyGapRat
    have hgapQ : ((2 ^ (a - 1) - 1 : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hgap_pos
    exact div_ne_zero hgapQ hdenQ
  refine ⟨hstep_gap_sum, ?_, ?_, ?_⟩
  · exact apfm_rat_two_adic_odd_over_pow2_mul_odd (a + K2) hnum_step_odd hm1_odd rfl
  · exact apfm_rat_two_adic_odd_over_pow2_mul_odd (a + K2) hgap_odd hm1_odd rfl
  · intro S hS h2 h3
    exact apfm_rational_adelic_two_three_tame_split hgap_ne hS h2 h3

/-! ## 3. Unconditional `exp(C / 3)` Supercritical Multiplicative Drift & Tame Radicals -/

/-- **Unconditional `0`-Premise Supercritical `exp(C / 3)` Multiplicative Drift Rigidity:**
Along every non-periodic Syracuse orbit satisfying `∑_{t ∈ [1, M]} 1 / u(t) ≤ C`, every horizon
`K` (and in particular every `r`-episode canonical chain) obeys:
`2^{ΔS_K(N)} * u(N + K) ≤ exp(C / 3) * 3^K * u(N)`. -/
theorem apfm_unconditional_supercritical_exp_third_drift {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (_hC : 0 < C)
    (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C)
    {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    (2 : ℝ) ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) * (u (N + K) : ℝ) ≤
      Real.exp ((1 / 3 : ℝ) * C) * (3 : ℝ) ^ K * (u N : ℝ) := by
  let S_K : ℕ := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
  have hprod_all : ∀ M : ℕ,
      ((2 : ℝ) ^ (∑ j ∈ Finset.range M, syrExp u hu (N + j)) * (u (N + M) : ℝ)) /
          ((3 : ℝ) ^ M * (u N : ℝ)) =
        ∏ j ∈ Finset.range M, (1 + (1 : ℝ) / (3 * (u (N + j) : ℝ))) := by
    intro M
    induction M with
    | zero => simp [Nat.ne_of_gt (hu.1 N).1]
    | succ M ih =>
        have hstep := (syrExp_spec hu (N + M)).2
        have hstepR : (2 : ℝ) ^ syrExp u hu (N + M) * (u (N + M + 1) : ℝ) =
            3 * (u (N + M) : ℝ) + 1 := by exact_mod_cast hstep
        have huNM_pos : (0 : ℝ) < (u (N + M) : ℝ) := by exact_mod_cast (hu.1 (N + M)).1
        have hstep_ratio :
            ((2 : ℝ) ^ syrExp u hu (N + M) * (u (N + (M + 1)) : ℝ)) /
                (3 * (u (N + M) : ℝ)) =
              1 + (1 : ℝ) / (3 * (u (N + M) : ℝ)) := by
          rw [show N + (M + 1) = N + M + 1 by omega]
          field_simp [huNM_pos.ne']
          linarith only [hstepR]
        have hS_succ : ∑ j ∈ Finset.range (M + 1), syrExp u hu (N + j) =
            (∑ j ∈ Finset.range M, syrExp u hu (N + j)) + syrExp u hu (N + M) :=
          Finset.sum_range_succ _ M
        rw [Finset.prod_range_succ, ← ih, hS_succ, pow_add, pow_succ, ← hstep_ratio]
        have h3_ne : (3 : ℝ) ^ M ≠ 0 := by positivity
        have huN_ne : (u N : ℝ) ≠ 0 := huN_pos.ne'
        have huNM_ne : (u (N + M) : ℝ) ≠ 0 := huNM_pos.ne'
        field_simp [h3_ne, huN_ne, huNM_ne]
  have htel : ((2 : ℝ) ^ S_K * (u (N + K) : ℝ)) / ((3 : ℝ) ^ K * (u N : ℝ)) ≤
      Real.exp ((1 / 3 : ℝ) * ∑ j ∈ Finset.range K, (1 : ℝ) / (u (N + j) : ℝ)) := by
    rw [show S_K = ∑ j ∈ Finset.range K, syrExp u hu (N + j) from rfl, hprod_all K,
      Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    have h1 := Real.add_one_le_exp ((1 : ℝ) / (3 * (u (N + j) : ℝ)))
    have heq : (1 / 3 : ℝ) * ((1 : ℝ) / (u (N + j) : ℝ)) = (1 : ℝ) / (3 * (u (N + j) : ℝ)) := by
      ring
    rw [heq]
    linarith only [h1]
  have hsum_le_C : ∑ j ∈ Finset.range K, (1 : ℝ) / (u (N + j) : ℝ) ≤ C := by
    have hinj : ∀ a b : ℕ, N + a = N + b → a = b := fun a b h => by omega
    have hsub : Finset.image (fun j => N + j) (Finset.range K) ⊆ Finset.Icc 1 (N + K) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      have hjK := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc ∑ j ∈ Finset.range K, (1 : ℝ) / (u (N + j) : ℝ)
        = ∑ t ∈ Finset.image (fun j => N + j) (Finset.range K), (1 : ℝ) / (u t : ℝ) := by
            symm
            exact Finset.sum_image fun a _ b _ h => hinj a b h
      _ ≤ ∑ t ∈ Finset.Icc 1 (N + K), (1 : ℝ) / (u t : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ C := hser (N + K)
  have hexp_le : Real.exp ((1 / 3 : ℝ) * ∑ j ∈ Finset.range K, (1 : ℝ) / (u (N + j) : ℝ)) ≤
      Real.exp ((1 / 3 : ℝ) * C) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le_C (by norm_num))
  have hcomb : ((2 : ℝ) ^ S_K * (u (N + K) : ℝ)) / ((3 : ℝ) ^ K * (u N : ℝ)) ≤
      Real.exp ((1 / 3 : ℝ) * C) := htel.trans hexp_le
  have hden_pos : (0 : ℝ) < (3 : ℝ) ^ K * (u N : ℝ) := by positivity
  simpa [S_K, mul_assoc] using (div_le_iff₀ hden_pos).mp hcomb

/-- **Unified Track 66B Principal Theorem (`#464`):**
Combines (1) the clean-room `OAI/NumberTheory/Adeles` rational product formula on `ℚˣ`,
(2) `{∞, 2, 3, p ≥ 5}` evaluation on `#459`'s canonical `1`-valley ratio,
(3) unconditional `0`-premise `exp(C / 3)` supercritical multiplicative drift rigidity, and
(4) `#459`'s multiplicative `EffectiveABC` radical growth across `r` canonical episodes. -/
theorem adelic_rational_product_formula_and_multivalley_height_rigidity :
    (∀ {q : ℚ}, q ≠ 0 → ∀ {S : Finset ℕ}, adelicSupport q ⊆ S →
      adelicInfNorm q * ∏ p ∈ S, adelicPrimeNorm p q = 1) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
      canonValleyStepRat u hu N + canonValleyGapRat u hu N = 1 ∧
      adelicPrimeNorm 2 (canonValleyGapRat u hu N) =
        (2 : ℝ) ^ (syrExp u hu (N + canonClimbLen u N) + canonClimbLen u (canonNextStep u N))) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
        (2 : ℝ) ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) * (u (N + K) : ℝ) ≤
          Real.exp ((1 / 3 : ℝ) * C) * (3 : ℝ) ^ K * (u N : ℝ)) ∧
    (EffectiveABCHypothesis → ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
      {ε : ℝ}, 0 < ε →
      ∃ K_ε : ℝ, 0 < K_ε ∧ ∀ (N r : ℕ),
        (∏ j ∈ Finset.range r,
          let N_j := iterCanonEpisode u j N
          let K_j := canonClimbLen u N_j
          let K_nxt := canonClimbLen u (canonNextStep u N_j)
          let a_j := syrExp u hu (N_j + K_j)
          (2 : ℝ) ^ (a_j + K_nxt)) ≤
        K_ε ^ r * ∏ j ∈ Finset.range r,
          let N_j := iterCanonEpisode u j N
          let K_j := canonClimbLen u N_j
          let a_j := syrExp u hu (N_j + K_j)
          let m_j := canonOddCore u N_j
          let m_nxt := canonOddCore u (canonNextStep u N_j)
          ((6 * (radNat m_j : ℝ) * (radNat (2 ^ (a_j - 1) - 1) : ℝ)) ^ (1 + ε)) *
            ((m_nxt : ℝ) ^ ε)) := by
  refine ⟨fun hq S hS => apfm_rational_adelic_product_formula hq hS, ?_, ?_, ?_⟩
  · intro u hu N
    have hc := apfm_canonical_valley_adelic_identity hu N
    exact ⟨hc.1, hc.2.2.1⟩
  · intro u hu C hC hser N hN K
    exact apfm_unconditional_supercritical_exp_third_drift hu hC hser hN K
  · intro habc u hu ε hε
    exact multivalley_effective_abc_chain habc hu hε

end CollatzAnalytic.AdelicProductFormulaAndMultiEpisodeHeightRigidityCore
