/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore
import CollatzAnalytic.AdaptiveModThreePowKirchhoffTaoCascadeCore
import CollatzAnalytic.EffectiveABCCompositeRadicalAndTwoBlockCarryCore

/-!
# Supercritical Ballot Cone Dichotomy & `EffectiveABC` Radical Growth (`Track 60B`, `#429`)

Closes the unconditional structural analysis of the supercritical convergent regime
`∑_{t=1}^N 1 / u(t) ≤ C` along any `IsNonperiodicSyracuseOrbit u`:

1. **`supercritical_asymptotic_halving_starvation`:**
   Proves unconditionally (`0` extra hypotheses) that `2^(S_K) * u K < 3^K * α(u)` for all `K`
   and `lim sup (S_K / K) ≤ log 3 / log 2` (`∀ ε > 0, ∃ K₀, ∀ K ≥ K₀, S_K / K < log 3 / log 2 + ε`).
2. **`supercritical_post_record_forever_cone_or_linear_tail_dichotomy`:**
   Proves unconditionally (`0` extra hypotheses) at every strict tail record `N` (`5 ≤ u N`) that
   either `(∀ K ≥ 1, 2^(ΔS_K) < 3^K)` forever (eternal supercritical Raney ballot cone), or
   `Real.log (1 + 2 / (u N + 1)) < syrValleyHarmonicTail u hu N` and `1 / u N < syrValleyHarmonicTail u hu N`
   (sharpening Track 49B's polynomial `(u N + 1)^(-log 3 / log 2)` floor to linear `1 / u N`).
3. **`effective_abc_supercritical_even_peak_radical_growth` (`#429`):**
   Under `EffectiveABCHypothesis`, proves exponential radical growth
   `(3 : ℝ) ^ K ≤ K_ε * (6 * (u N + 1))^(1 + ε) * radNat((u (N + K) + 1) * D)^(1 + ε)`
   along every even-exponent peak `K ≥ v₂(u N + 1)`.
-/

namespace CollatzAnalytic.SupercriticalBallotConeDichotomyAndEffectiveABCCore

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore
open CollatzAnalytic.AdaptiveModThreePowKirchhoffTaoCascadeCore
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.EffectiveABCCompositeRadicalAndTwoBlockCarryCore

/-! ## 1. Asymptotic Halving Starvation Under `∑ 1 / u(t) ≤ C` -/

/-- **Unconditional Supercritical Halving Starvation (`0` Extra Premises, `Track 60B`):**
Under `∑_{t=1}^N 1 / u(t) ≤ C`, every `K` obeys `2^(S_K) * u K < 3^K * syrArchimedeanLimit u hu`
and `S_K / K` stays asymptotically below `log 3 / log 2 + ε` for every `ε > 0`. -/
theorem supercritical_asymptotic_halving_starvation
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    (∀ K : ℕ, (2 : ℝ) ^ (∑ i ∈ Finset.range K, syrExp u hu i) * (u K : ℝ) <
      (3 : ℝ) ^ K * syrArchimedeanLimit u hu) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ((∑ i ∈ Finset.range K, syrExp u hu i : ℕ) : ℝ) / (K : ℝ) <
        Real.log 3 / Real.log 2 + ε) := by
  have henv := syr_dual_remainder_infinite_product_envelope hu hC hser
  have h1 : ∀ K : ℕ, (2 : ℝ) ^ (∑ i ∈ Finset.range K, syrExp u hu i) * (u K : ℝ) <
      (3 : ℝ) ^ K * syrArchimedeanLimit u hu := fun K => by
    have hid := henv.1 K
    have hr := (henv.2.1 K).1
    have hpow2 : 0 < (2 : ℝ) ^ (∑ i ∈ Finset.range K, syrExp u hu i) := by positivity
    nlinarith only [hid, hr, hpow2]
  have hα_gt1 : 1 < syrArchimedeanLimit u hu := by
    have h0 := h1 0
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul] at h0
    have hu0 : (3 : ℝ) ≤ (u 0 : ℝ) := by exact_mod_cast nonperiodic_syracuse_ge_three hu 0
    linarith only [h0, hu0]
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_log_nn : 0 ≤ Real.log (syrArchimedeanLimit u hu) := Real.log_nonneg hα_gt1.le
  refine ⟨h1, fun ε hε => ?_⟩
  obtain ⟨K₀, hK0⟩ := exists_nat_gt (Real.log (syrArchimedeanLimit u hu) / (ε * Real.log 2))
  refine ⟨max K₀ 1, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := (le_max_right K₀ 1).trans hK
  have hK0_le : K₀ ≤ K := (le_max_left K₀ 1).trans hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hpow_lt : (2 : ℝ) ^ (∑ i ∈ Finset.range K, syrExp u hu i) <
      (3 : ℝ) ^ K * syrArchimedeanLimit u hu := by
    have huK : (3 : ℝ) ≤ (u K : ℝ) := by exact_mod_cast nonperiodic_syracuse_ge_three hu K
    have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (∑ i ∈ Finset.range K, syrExp u hu i) := by positivity
    nlinarith only [h1 K, huK, hpow2]
  have hlog := Real.log_lt_log (by positivity) hpow_lt
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hdiv : ((∑ i ∈ Finset.range K, syrExp u hu i : ℕ) : ℝ) / (K : ℝ) <
      Real.log 3 / Real.log 2 + Real.log (syrArchimedeanLimit u hu) / ((K : ℝ) * Real.log 2) := by
    rw [div_add_div _ _ hl2_pos.ne' (mul_pos hK_pos hl2_pos).ne']
    have hden_pos : 0 < Real.log 2 * ((K : ℝ) * Real.log 2) := by positivity
    rw [div_lt_div_iff₀ hK_pos hden_pos]
    have hlhs_alg : ((∑ i ∈ Finset.range K, syrExp u hu i : ℕ) : ℝ) * (Real.log 2 * ((K : ℝ) * Real.log 2)) =
        (((∑ i ∈ Finset.range K, syrExp u hu i : ℕ) : ℝ) * Real.log 2) * ((K : ℝ) * Real.log 2) := by ring
    have hrhs_alg : (Real.log 3 * ((K : ℝ) * Real.log 2) + Real.log 2 * Real.log (syrArchimedeanLimit u hu)) * (K : ℝ) =
        ((K : ℝ) * Real.log 3 + Real.log (syrArchimedeanLimit u hu)) * ((K : ℝ) * Real.log 2) := by ring
    rw [hlhs_alg, hrhs_alg]
    exact mul_lt_mul_of_pos_right hlog (mul_pos hK_pos hl2_pos)
  have herr_lt : Real.log (syrArchimedeanLimit u hu) / ((K : ℝ) * Real.log 2) < ε := by
    have hK0_lt_K : Real.log (syrArchimedeanLimit u hu) / (ε * Real.log 2) < (K : ℝ) :=
      lt_of_lt_of_le hK0 (by exact_mod_cast hK0_le)
    have hmul := (div_lt_iff₀ (mul_pos hε hl2_pos)).mp hK0_lt_K
    rw [div_lt_iff₀ (mul_pos hK_pos hl2_pos)]
    nlinarith only [hmul]
  linarith only [hdiv, herr_lt]

/-! ## 2. Eternal Supercritical Cone vs Linear `1 / u(N) < V_N` Tail Dichotomy -/

private lemma two_pow_ne_three_pow_succ {A B : ℕ} (hB : 1 ≤ B) : 2 ^ A ≠ 3 ^ B := by
  intro heq
  have h3odd : ∀ t : ℕ, 3 ^ t % 2 = 1 := fun t => by
    induction t with
    | zero => simp
    | succ s ih => rw [pow_succ, Nat.mul_mod, ih]
  have h2dvd : 2 ∣ 2 ^ A := dvd_pow_self 2 fun hA0 => by
    rw [hA0, pow_zero] at heq
    have h3 : 3 ≤ 3 ^ B := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hB)
    omega
  have := h3odd B
  omega

/-- **Unconditional Supercritical Cone vs Linear Valley-Tail Dichotomy (`Track 60B`, `#429`):**
At every strict tail record `N` (`5 ≤ u N`, `∀ M > N, u N + 2 ≤ u M`), either the orbit stays
forever inside the supercritical Raney ballot cone `2 ^ ΔS_K < 3 ^ K` (`∀ K ≥ 1`), or
`Real.log (1 + 2 / (u N + 1)) < syrValleyHarmonicTail u hu N` and `(1 : ℝ) / u N < syrValleyHarmonicTail u hu N`. -/
theorem supercritical_post_record_forever_cone_or_linear_tail_dichotomy
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
    {N : ℕ} (huN5 : 5 ≤ u N) (hrec : ∀ M : ℕ, N < M → u N + 2 ≤ u M) :
    (∀ K : ℕ, 1 ≤ K → 2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) < 3 ^ K) ∨
    (Real.log (1 + 2 / ((u N : ℝ) + 1)) < syrValleyHarmonicTail u hu N ∧
      (1 : ℝ) / (u N : ℝ) < syrValleyHarmonicTail u hu N) := by
  by_cases hcone : ∀ K : ℕ, 1 ≤ K → 2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) < 3 ^ K
  · exact Or.inl hcone
  · right
    push Not at hcone
    rcases hcone with ⟨K, hK1, hK_ge⟩
    set ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
    have h32 : 3 ^ K < 2 ^ ΔS :=
      lt_of_le_of_ne hK_ge (two_pow_ne_three_pow_succ hK1).symm
    have hsand := syr_excess_ratio_two_sided_valley_tail_sandwich hu hC hser
    have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
    have hdual := (syr_dual_remainder_infinite_product_envelope hu hC hser).1
    let S : ℕ → ℕ := fun t => ∑ i ∈ Finset.range t, syrExp u hu i
    have huN_pos : (0 : ℝ) < (u N : ℝ) + 1 := by positivity
    have hBN_pos : 0 < (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N := by positivity
    have hS_split : S (N + K) = S N + ΔS := by dsimp [S, ΔS]; rw [Finset.sum_range_add]
    have hBNK_le : (2 : ℝ) ^ S (N + K) * ((u (N + K) : ℝ) + 1) / (3 : ℝ) ^ (N + K) ≤
        syrArchimedeanLimit u hu := by
      dsimp only [S]
      exact (hboot.2.2.2.2.1 (N + K)).2.le
    have hBNK_eq : (2 : ℝ) ^ S (N + K) * ((u (N + K) : ℝ) + 1) / (3 : ℝ) ^ (N + K) =
        ((2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N) *
          (((2 : ℝ) ^ ΔS / (3 : ℝ) ^ K) * (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1))) := by
      rw [hS_split, pow_add (2 : ℝ), pow_add (3 : ℝ) N K]
      have h2 : (2 : ℝ) ^ S N ≠ 0 := by positivity
      have h3 : (3 : ℝ) ^ N ≠ 0 := by positivity
      have h3K : (3 : ℝ) ^ K ≠ 0 := by positivity
      field_simp [h2, h3, h3K, huN_pos.ne']
    have hα_eq : syrArchimedeanLimit u hu =
        ((2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N) *
          (1 + (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1)) := by
      have hd := hdual N
      have h3 : (3 : ℝ) ^ N ≠ 0 := by positivity
      dsimp [S] at hd ⊢
      field_simp [huN_pos.ne', h3]
      linarith only [hd]
    rw [hBNK_eq, hα_eq] at hBNK_le
    have hratio_le := le_of_mul_le_mul_left hBNK_le hBN_pos
    have hV_hi := (hsand.2.2 N).2
    have hlog_le : Real.log (((2 : ℝ) ^ ΔS / (3 : ℝ) ^ K) * (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1))) ≤
        syrValleyHarmonicTail u hu N :=
      (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith only [hratio_le, hV_hi])
    have hlog_split : Real.log (((2 : ℝ) ^ ΔS / (3 : ℝ) ^ K) * (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1))) =
        (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
          Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hgap_pos : 0 < (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      have h32R : (3 : ℝ) ^ K < (2 : ℝ) ^ ΔS := by exact_mod_cast h32
      have hln := Real.log_lt_log (by positivity) h32R
      rw [Real.log_pow, Real.log_pow] at hln; linarith only [hln]
    have huNK_ge : u N + 2 ≤ u (N + K) := hrec (N + K) (by omega)
    have hratio_u : 1 + 2 / ((u N : ℝ) + 1) ≤ ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) := by
      have h12 : (u N : ℝ) + 1 + 2 ≤ (u (N + K) : ℝ) + 1 := by exact_mod_cast (by omega : u N + 1 + 2 ≤ u (N + K) + 1)
      have hdiv := div_le_div_of_nonneg_right h12 huN_pos.le
      have heq : ((u N : ℝ) + 1 + 2) / ((u N : ℝ) + 1) = 1 + 2 / ((u N : ℝ) + 1) := by
        field_simp [huN_pos.ne']
      linarith only [hdiv, heq]
    have hlog_u_ge : Real.log (1 + 2 / ((u N : ℝ) + 1)) ≤ Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) :=
      Real.log_le_log (by positivity) hratio_u
    have hlog_lt_V : Real.log (1 + 2 / ((u N : ℝ) + 1)) < syrValleyHarmonicTail u hu N := by
      linarith only [hlog_le, hlog_split, hgap_pos, hlog_u_ge]
    have hinv_u_lt : (1 : ℝ) / (u N : ℝ) < Real.log (1 + 2 / ((u N : ℝ) + 1)) := by
      have huN3_pos : (0 : ℝ) < (u N : ℝ) + 3 := by linarith
      have huN_ge5 : (5 : ℝ) ≤ (u N : ℝ) := by exact_mod_cast huN5
      have hinv_eq : (1 + 2 / ((u N : ℝ) + 1))⁻¹ = ((u N : ℝ) + 1) / ((u N : ℝ) + 3) := by
        field_simp [huN_pos.ne', huN3_pos.ne']; ring
      have hlog_inv := Real.log_le_sub_one_of_pos (div_pos huN_pos huN3_pos)
      rw [← hinv_eq, Real.log_inv, hinv_eq] at hlog_inv
      have htwo_le : 2 / ((u N : ℝ) + 3) ≤ Real.log (1 + 2 / ((u N : ℝ) + 1)) := by
        have hid : 1 - ((u N : ℝ) + 1) / ((u N : ℝ) + 3) = 2 / ((u N : ℝ) + 3) := by
          field_simp [huN3_pos.ne']; ring
        linarith only [hlog_inv, hid]
      have hlt_frac : (1 : ℝ) / (u N : ℝ) < 2 / ((u N : ℝ) + 3) := by
        rw [div_lt_div_iff₀ (by linarith) huN3_pos]; linarith only [huN_ge5]
      linarith only [hlt_frac, htwo_le]
    exact ⟨hlog_lt_V, hinv_u_lt.trans hlog_lt_V⟩

/-! ## 3. `EffectiveABC` Exponential Radical Growth Along Even-Peak Prefixes (`#429`) -/

private lemma radNat_mono_of_dvd {a b : ℕ} (hb : 1 ≤ b) (hdvd : a ∣ b) : radNat a ≤ radNat b := by
  unfold radNat
  have ha0 : a ≠ 0 := fun h => by subst h; simp at hdvd; omega
  have hsub : a.primeFactors ⊆ b.primeFactors := fun p hp => by
    have hmem := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hmem.1, hmem.2.1.trans hdvd, by omega⟩
  exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos

private lemma radNat_pos (n : ℕ) : 1 ≤ radNat n :=
  Finset.one_le_prod fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma radNat_mul_le (a b : ℕ) : radNat (a * b) ≤ radNat a * radNat b := by
  by_cases ha : a = 0
  · subst ha; simpa [radNat] using radNat_pos b
  by_cases hb : b = 0
  · subst hb; simpa [radNat] using radNat_pos a
  unfold radNat
  rw [Nat.primeFactors_mul ha hb]
  have hmul := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := fun p : ℕ => p)
  have h1 : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.one_le_prod fun _p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
      = (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * 1 := (mul_one _).symm
    _ ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
        Nat.mul_le_mul_left _ h1
    _ = (∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p := hmul

private lemma syr_even_peak_rhs_not_dvd_three {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {N K : ℕ} (hK1 : 1 ≤ K) (heven : syrExp u hu (N + (K - 1)) % 2 = 0) :
    ¬ (3 ∣ u (N + K) + 1) := by
  have hstep := (syrExp_spec hu (N + (K - 1))).2
  rw [show N + (K - 1) + 1 = N + K by omega] at hstep
  have h2pow_mod3 : ∀ m : ℕ, m % 2 = 0 → 2 ^ m % 3 = 1 := fun m hm => by
    obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
    rw [pow_mul, Nat.pow_mod]
    simp
  have hm2 : 2 ^ syrExp u hu (N + (K - 1)) % 3 = 1 := h2pow_mod3 _ heven
  have hmul_mod := congrArg (· % 3) hstep
  rw [Nat.mul_mod, hm2, one_mul, Nat.mod_mod] at hmul_mod
  omega

/-- **`EffectiveABC` Exponential Radical Growth Along Even-Peak Prefixes (`Track 60B`, `#429`):**
Under `EffectiveABCHypothesis`, at every prefix `K ≥ v₂(u N + 1)` terminating at an even exponent
`syrExp u hu (N + (K - 1)) % 2 = 0`, the arithmetic difference `D = 2^ΔS (u(N+K)+1) - 3^K (u N + 1)`
obeys `(3 : ℝ) ^ K ≤ K_ε * (6 * (u N + 1))^(1 + ε) * radNat((u (N + K) + 1) * D)^(1 + ε)`. -/
theorem effective_abc_supercritical_even_peak_radical_growth
    (habc : EffectiveABCHypothesis) {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hC : 0 < C) (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
    (N K : ℕ) (hK : padicValNat 2 (u N + 1) ≤ K)
    (heven : syrExp u hu (N + (K - 1)) % 2 = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ K_ε : ℝ, 0 < K_ε ∧
      let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
      let D := 2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1)
      (3 : ℝ) ^ K ≤ K_ε * ((6 * (u N + 1) : ℕ) : ℝ) ^ (1 + ε) *
        (radNat ((u (N + K) + 1) * D) : ℝ) ^ (1 + ε) := by
  intro ε hε
  obtain ⟨K_ε, hKε_pos, hbd⟩ := habc ε hε
  refine ⟨K_ε, hKε_pos, ?_⟩
  dsimp only
  set ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
  set D := 2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1)
  have hlock := syr_first_peak_v2_lock_and_finite_diff_valuation hu hC hser N
  have hv1 : 1 ≤ padicValNat 2 (u N + 1) := hlock.1
  have hK1 : 1 ≤ K := hv1.trans hK
  have hlt := (hlock.2.2.2 K hK).1
  change 3 ^ K * (u N + 1) < 2 ^ ΔS * (u (N + K) + 1) at hlt
  have hnd3_uNK : ¬ (3 ∣ u (N + K) + 1) := syr_even_peak_rhs_not_dvd_three hu hK1 heven
  have hcop3_2Δ : Nat.Coprime 3 (2 ^ ΔS) := (by decide : Nat.Coprime 3 2).pow_right ΔS
  have hnd3_rhs : ¬ (3 ∣ 2 ^ ΔS * (u (N + K) + 1)) := fun hd =>
    hnd3_uNK (hcop3_2Δ.dvd_of_dvd_mul_left hd)
  set A := 3 ^ K * (u N + 1)
  set B := 2 ^ ΔS * (u (N + K) + 1)
  have hD_eq : D + A = B := by dsimp [D, A, B]; omega
  have hD_pos : 1 ≤ D := by omega
  have hA_pos : 1 ≤ A := Nat.mul_pos (pow_pos (by decide) K) (by omega)
  have hB_pos : 1 ≤ B := by omega
  set g := Nat.gcd A B
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left B hA_pos
  have hg_dvd_A : g ∣ A := Nat.gcd_dvd_left A B
  have hg_dvd_B : g ∣ B := Nat.gcd_dvd_right A B
  have hg_dvd_D : g ∣ D := (Nat.dvd_add_left hg_dvd_A).mp (hD_eq ▸ hg_dvd_B)
  have hnd3_g : ¬ (3 ∣ g) := fun hd => hnd3_rhs (hd.trans hg_dvd_B)
  have hcop_g_3K : Nat.Coprime g (3 ^ K) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd3_g).symm.pow_right K
  have hg_dvd_uN : g ∣ (u N + 1) := hcop_g_3K.dvd_of_dvd_mul_left hg_dvd_A
  have hg_le_uN : g ≤ u N + 1 := Nat.le_of_dvd (by omega) hg_dvd_uN
  let a := D / g
  let b := A / g
  let c := B / g
  have ha1 : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd hD_pos hg_dvd_D) hg_pos
  have hb1 : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd hA_pos hg_dvd_A) hg_pos
  have hga : g * a = D := Nat.mul_div_cancel' hg_dvd_D
  have hgb : g * b = A := Nat.mul_div_cancel' hg_dvd_A
  have hgc : g * c = B := Nat.mul_div_cancel' hg_dvd_B
  have habc_eq : a + b = c := by
    have hmul : g * (a + b) = g * c := by rw [mul_add, hga, hgb, hgc, hD_eq]
    exact Nat.mul_left_cancel hg_pos hmul
  have hcop_bc : Nat.Coprime b c := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_ab : Nat.Coprime a b :=
    (Nat.coprime_self_add_right.mp (by rw [add_comm, habc_eq]; exact hcop_bc)).symm
  have h3K_le_c : 3 ^ K ≤ c := by
    have hmul : g * 3 ^ K < g * c := by
      calc g * 3 ^ K ≤ (u N + 1) * 3 ^ K := Nat.mul_le_mul_right _ hg_le_uN
        _ = A := by dsimp [A]; ring
        _ < B := hlt
        _ = g * c := hgc.symm
    exact (Nat.lt_of_mul_lt_mul_left hmul).le
  have habc_bd := hbd a b c ha1 hb1 habc_eq hcop_ab
  have hdvd_prod : a * b * c ∣ (6 * (u N + 1)) * (2 ^ ΔS * 3 ^ K * ((u (N + K) + 1) * D)) := by
    have haD : a ∣ D := ⟨g, hga.symm.trans (mul_comm _ _)⟩
    have hbA : b ∣ 3 ^ K * (u N + 1) := ⟨g, hgb.symm.trans (mul_comm _ _)⟩
    have hcB : c ∣ 2 ^ ΔS * (u (N + K) + 1) := ⟨g, hgc.symm.trans (mul_comm _ _)⟩
    have hm1 := mul_dvd_mul (mul_dvd_mul haD hbA) hcB
    refine hm1.trans ⟨6, ?_⟩
    ring
  have hrad_le : radNat (a * b * c) ≤ 6 * (u N + 1) * radNat ((u (N + K) + 1) * D) := by
    have hr1 : radNat (a * b * c) ≤ radNat (2 ^ ΔS * 3 ^ K * (6 * (u N + 1) * ((u (N + K) + 1) * D))) := by
      refine radNat_mono_of_dvd (Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity))
        (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.mul_pos (by omega) hD_pos))) ?_
      refine hdvd_prod.trans ⟨1, ?_⟩
      ring
    have hr2 : radNat (2 ^ ΔS * 3 ^ K * (6 * (u N + 1) * ((u (N + K) + 1) * D))) ≤
        6 * radNat ((u N + 1) * ((u (N + K) + 1) * D)) := by
      have hsub : (2 ^ ΔS * 3 ^ K * (6 * (u N + 1) * ((u (N + K) + 1) * D))).primeFactors ⊆
          ({2, 3} : Finset ℕ) ∪ ((u N + 1) * ((u (N + K) + 1) * D)).primeFactors := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hd := Nat.dvd_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp hd with h23 | hrest
        · rcases hpr.dvd_mul.mp h23 with h2 | h3
          · simp [(Nat.dvd_prime Nat.prime_two).mp (hpr.dvd_of_dvd_pow h2) |>.resolve_left hpr.ne_one]
          · simp [(Nat.dvd_prime Nat.prime_three).mp (hpr.dvd_of_dvd_pow h3) |>.resolve_left hpr.ne_one]
        · rcases hpr.dvd_mul.mp hrest with h6u | huD
          · rcases hpr.dvd_mul.mp h6u with h6 | hu
            · have : p = 2 ∨ p = 3 := by
                rw [show (6 : ℕ) = 2 * 3 by decide] at h6
                rcases hpr.dvd_mul.mp h6 with h2 | h3
                · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hpr.ne_one)
                · exact Or.inr ((Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hpr.ne_one)
              rcases this with rfl | rfl <;> simp
            · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_left hu _, by positivity⟩)
          · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_right huD _, by positivity⟩)
      have hp1 : ∏ p ∈ ({2, 3} : Finset ℕ) ∪ ((u N + 1) * ((u (N + K) + 1) * D)).primeFactors, p ≤
          (∏ p ∈ ({2, 3} : Finset ℕ), p) * ∏ p ∈ ((u N + 1) * ((u (N + K) + 1) * D)).primeFactors, p := by
        have hmul := Finset.prod_union_inter (s₁ := ({2, 3} : Finset ℕ))
          (s₂ := ((u N + 1) * ((u (N + K) + 1) * D)).primeFactors) (f := fun p : ℕ => p)
        have h1 : 1 ≤ ∏ p ∈ ({2, 3} : Finset ℕ) ∩ ((u N + 1) * ((u (N + K) + 1) * D)).primeFactors, p :=
          Finset.one_le_prod fun _p hp => by
            rcases Finset.mem_insert.mp (Finset.mem_inter.mp hp).1 with rfl | h3
            · decide
            · rw [Finset.mem_singleton.mp h3]; decide
        calc ∏ p ∈ ({2, 3} : Finset ℕ) ∪ ((u N + 1) * ((u (N + K) + 1) * D)).primeFactors, p
            = (∏ p ∈ ({2, 3} : Finset ℕ) ∪ ((u N + 1) * ((u (N + K) + 1) * D)).primeFactors, p) * 1 := (mul_one _).symm
          _ ≤ (∏ p ∈ ({2, 3} : Finset ℕ) ∪ ((u N + 1) * ((u (N + K) + 1) * D)).primeFactors, p) *
                ∏ p ∈ ({2, 3} : Finset ℕ) ∩ ((u N + 1) * ((u (N + K) + 1) * D)).primeFactors, p :=
              Nat.mul_le_mul_left _ h1
          _ = (∏ p ∈ ({2, 3} : Finset ℕ), p) * ∏ p ∈ ((u N + 1) * ((u (N + K) + 1) * D)).primeFactors, p := hmul
      have h6_eq : (∏ p ∈ ({2, 3} : Finset ℕ), p) = 6 := by decide
      calc radNat (2 ^ ΔS * 3 ^ K * (6 * (u N + 1) * ((u (N + K) + 1) * D)))
          ≤ ∏ p ∈ ({2, 3} : Finset ℕ) ∪ ((u N + 1) * ((u (N + K) + 1) * D)).primeFactors, p :=
            Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => by
              rcases Finset.mem_union.mp hp with h23 | hr
              · rcases Finset.mem_insert.mp h23 with rfl | h3
                · decide
                · rw [Finset.mem_singleton.mp h3]; decide
              · exact (Nat.prime_of_mem_primeFactors hr).pos
        _ ≤ 6 * radNat ((u N + 1) * ((u (N + K) + 1) * D)) := by unfold radNat; rwa [h6_eq] at hp1
    have hr3 : 6 * radNat ((u N + 1) * ((u (N + K) + 1) * D)) ≤
        6 * (u N + 1) * radNat ((u (N + K) + 1) * D) := by
      have hm := radNat_mul_le (u N + 1) ((u (N + K) + 1) * D)
      have hs : radNat (u N + 1) ≤ u N + 1 := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (u N + 1))
      nlinarith only [hm, hs]
    exact hr1.trans (hr2.trans hr3)
  have h3K_R : (3 : ℝ) ^ K ≤ (c : ℝ) := by exact_mod_cast h3K_le_c
  have hrad_R : (radNat (a * b * c) : ℝ) ^ (1 + ε) ≤
      ((6 * (u N + 1) : ℕ) : ℝ) ^ (1 + ε) * (radNat ((u (N + K) + 1) * D) : ℝ) ^ (1 + ε) := by
    have hleR : (radNat (a * b * c) : ℝ) ≤ ((6 * (u N + 1) : ℕ) : ℝ) * (radNat ((u (N + K) + 1) * D) : ℝ) := by
      exact_mod_cast hrad_le
    calc (radNat (a * b * c) : ℝ) ^ (1 + ε)
        ≤ (((6 * (u N + 1) : ℕ) : ℝ) * (radNat ((u (N + K) + 1) * D) : ℝ)) ^ (1 + ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hleR (by positivity)
      _ = ((6 * (u N + 1) : ℕ) : ℝ) ^ (1 + ε) * (radNat ((u (N + K) + 1) * D) : ℝ) ^ (1 + ε) :=
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc (3 : ℝ) ^ K ≤ (c : ℝ) := h3K_R
    _ ≤ K_ε * (radNat (a * b * c) : ℝ) ^ (1 + ε) := habc_bd
    _ ≤ K_ε * (((6 * (u N + 1) : ℕ) : ℝ) ^ (1 + ε) * (radNat ((u (N + K) + 1) * D) : ℝ) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left hrad_R hKε_pos.le
    _ = K_ε * ((6 * (u N + 1) : ℕ) : ℝ) ^ (1 + ε) * (radNat ((u (N + K) + 1) * D) : ℝ) ^ (1 + ε) := by ring

/-- **Principal Declaration `#429` (`Track 60B`: Supercritical Asymptotic Halving Starvation,
Forever Cone vs Linear Tail `1/u(N) < V_N` Dichotomy, & Even-Peak `EffectiveABC` Radical Growth):** -/
theorem supercritical_cone_linear_tail_dichotomy_and_effective_abc_radical :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (_hC : 0 < C)
      (_hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C),
      (∀ K : ℕ, (2 : ℝ) ^ (∑ i ∈ Finset.range K, syrExp u hu i) * (u K : ℝ) <
        (3 : ℝ) ^ K * syrArchimedeanLimit u hu) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
        ((∑ i ∈ Finset.range K, syrExp u hu i : ℕ) : ℝ) / (K : ℝ) <
          Real.log 3 / Real.log 2 + ε)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (_hC : 0 < C)
      (_hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
      {N : ℕ}, 5 ≤ u N → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
      (∀ K : ℕ, 1 ≤ K → 2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) < 3 ^ K) ∨
      (Real.log (1 + 2 / ((u N : ℝ) + 1)) < syrValleyHarmonicTail u hu N ∧
        (1 : ℝ) / (u N : ℝ) < syrValleyHarmonicTail u hu N)) ∧
    (EffectiveABCHypothesis → ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
      {C : ℝ} (_hC : 0 < C) (_hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
      (N K : ℕ), padicValNat 2 (u N + 1) ≤ K → syrExp u hu (N + (K - 1)) % 2 = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ K_ε : ℝ, 0 < K_ε ∧
        let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
        let D := 2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1)
        (3 : ℝ) ^ K ≤ K_ε * ((6 * (u N + 1) : ℕ) : ℝ) ^ (1 + ε) *
          (radNat ((u (N + K) + 1) * D) : ℝ) ^ (1 + ε)) :=
  ⟨fun {_u} hu {_C} hC hser => supercritical_asymptotic_halving_starvation hu hC hser,
   fun {_u} hu {_C} hC hser {_N} hu5 hrec =>
     supercritical_post_record_forever_cone_or_linear_tail_dichotomy hu hC hser hu5 hrec,
   fun habc {_u} hu {_C} hC hser N K hK heven ε hε =>
     effective_abc_supercritical_even_peak_radical_growth habc hu hC hser N K hK heven ε hε⟩

end CollatzAnalytic.SupercriticalBallotConeDichotomyAndEffectiveABCCore

-- APAF Bioinformatics | SupercriticalBallotConeDichotomyAndEffectiveABCCore.lean | Approved | 2026-12-16
