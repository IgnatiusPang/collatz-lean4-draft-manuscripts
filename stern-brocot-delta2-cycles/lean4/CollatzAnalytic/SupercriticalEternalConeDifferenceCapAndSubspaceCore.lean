/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SupercriticalBallotConeDichotomyAndEffectiveABCCore

/-!
# Supercritical Valley-Tail Difference Cap & `{2, 3}`-Subspace Cone Bridge (`Track 61B`, `#435`)

Advances the `∑_{t=1}^N 1/u(t) ≤ C` supercritical regime beyond Campaign 60 (`#429`):

1. **`supercritical_valley_tail_difference_exponential_cap` (`0` extra premises):**
   Couples `#429`'s exact `2`-adic lock (`v₂(D_K) = v₂(u N + 1)`) with `syr_excess_ratio_two_sided_valley_tail_sandwich`
   to cap the finite difference `D_K = 2^ΔS * (u (N + K) + 1) - 3^K * (u N + 1)` by
   `0 < D_K < (Real.exp (syrValleyHarmonicTail u hu N) - 1) * 3^K * (u N + 1)` (`V_N → 0`).
2. **`eternal_supercritical_cone_raw_drift_and_strict_subspace_monotonicity` (`0` extra premises):**
   Proves exact raw Syracuse telescoping (`2^ΔS * u(N+K) = 3^K * u N + syrRawDrift`), shows
   `StrictMono (syrProjectiveRatio u hu N)` so every nonzero `(a, b) : ℤ × ℤ` ray hits at most
   one `K`, caps `1 ≤ syrRawDrift ≤ K * 3^(K - 1)` inside eternal cones `2^ΔS < 3^K`, and bounds
   `(u (N + K) + 1) / (u N + 1)` between `3^K / 2^ΔS` and `exp(V_N) * 3^K / 2^ΔS`.
3. **`OpenAITwoThreeIntegerSubspaceHypothesis` & `#435`:**
   Translates OpenAI Family 382 `CurvePeriodSubspace.integer_subspace` on `S = {2, 3}` via strict
   projective monotonicity into an exponential-growth obstruction `2^(-ε ΔS_K) << K * 3^(K-1) / 2^ΔS_K`
   along any eternal supercritical Raney cone.
-/

namespace CollatzAnalytic.SupercriticalEternalConeDifferenceCapAndSubspaceCore

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore
open CollatzAnalytic.SupercriticalBallotConeDichotomyAndEffectiveABCCore

/-! ## 1. Supercritical Valley-Tail Finite-Difference Exponential Cap -/

/-- **Unconditional Supercritical Valley-Tail Difference Cap (`0` Extra Premises, `Track 61B`, `#435`):**
Under `∑_{t=1}^N 1 / u(t) ≤ C`, for every `N` and `K ≥ v₂(u N + 1)`, the exact finite difference
`D_K = 2^ΔS * (u(N + K) + 1) - 3^K * (u N + 1)` obeys `1 ≤ D_K`, `v₂(D_K) = v₂(u N + 1)`, and
`(D_K : ℝ) < (Real.exp (syrValleyHarmonicTail u hu N) - 1) * (3 : ℝ)^K * ((u N : ℝ) + 1)`. -/
theorem supercritical_valley_tail_difference_exponential_cap
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
    (N K : ℕ) (hK : padicValNat 2 (u N + 1) ≤ K) :
    let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
    let D := 2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1)
    1 ≤ D ∧
    padicValNat 2 D = padicValNat 2 (u N + 1) ∧
    (D : ℝ) < (Real.exp (syrValleyHarmonicTail u hu N) - 1) * (3 : ℝ) ^ K * ((u N : ℝ) + 1) := by
  intro ΔS D
  have hlock := (syr_first_peak_v2_lock_and_finite_diff_valuation hu hC hser N).2.2.2 K hK
  have hsand := (syr_excess_ratio_two_sided_valley_tail_sandwich hu hC hser).2.2 N
  have hlt_nat : 3 ^ K * (u N + 1) < 2 ^ ΔS * (u (N + K) + 1) := hlock.1
  have hD1 : 1 ≤ D := by dsimp [D]; omega
  have huN_pos : (0 : ℝ) < (u N : ℝ) + 1 := by positivity
  have hrem_le : syrArchimedeanRemainder u hu N - 1 ≤
      (Real.exp (syrValleyHarmonicTail u hu N) - 1) * ((u N : ℝ) + 1) :=
    (div_le_iff₀ huN_pos).mp hsand.2
  have hD_lt_rem : (D : ℝ) < (3 : ℝ) ^ K * (syrArchimedeanRemainder u hu N - 1) := hlock.2.2.1
  have h3K_nn : (0 : ℝ) ≤ (3 : ℝ) ^ K := by positivity
  have hD_cap : (D : ℝ) < (Real.exp (syrValleyHarmonicTail u hu N) - 1) * (3 : ℝ) ^ K * ((u N : ℝ) + 1) := by
    calc (D : ℝ) < (3 : ℝ) ^ K * (syrArchimedeanRemainder u hu N - 1) := hD_lt_rem
      _ ≤ (3 : ℝ) ^ K * ((Real.exp (syrValleyHarmonicTail u hu N) - 1) * ((u N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hrem_le h3K_nn
      _ = (Real.exp (syrValleyHarmonicTail u hu N) - 1) * (3 : ℝ) ^ K * ((u N : ℝ) + 1) := by ring
  exact ⟨hD1, hlock.2.2.2, hD_cap⟩

/-! ## 2. Exact Raw Drift, Strict Projective Monotonicity, & Eternal Raney Cone Sandwich -/

/-- Exact raw Syracuse affine drift `∑_{j=0}^{K-1} 3^{K-1-j} 2^{ΔS_j}` along `u(N .. N + K)`. -/
noncomputable def syrRawDrift (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (N K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K,
    3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i))

/-- Projective ratio `(2^ΔS_K * u(N + K)) / (3^K * u N)` along `u` starting at `N`. -/
noncomputable def syrProjectiveRatio (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u)
    (N K : ℕ) : ℝ :=
  ((2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) * u (N + K) : ℕ) : ℝ) /
    ((3 ^ K * u N : ℕ) : ℝ)

lemma syr_raw_telescoping {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K : ℕ) :
    2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) * u (N + K) =
      3 ^ K * u N + syrRawDrift u hu N K := by
  induction K with
  | zero => simp [syrRawDrift]
  | succ k ih =>
      set S_k := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
      have hstep := (syrExp_spec hu (N + k)).2
      have hnext : 2 ^ (S_k + syrExp u hu (N + k)) * u (N + k + 1) =
          3 * (2 ^ S_k * u (N + k)) + 2 ^ S_k := by
        rw [pow_add, mul_assoc, hstep]; ring
      have hsum_shift : 3 * syrRawDrift u hu N k =
          ∑ j ∈ Finset.range k,
            3 ^ (k - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) := by
        unfold syrRawDrift; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ']; ring
      have hdrift_succ : syrRawDrift u hu N (k + 1) =
          3 * syrRawDrift u hu N k + 2 ^ S_k := by
        conv_lhs => unfold syrRawDrift
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, ← hsum_shift]
      rw [Finset.sum_range_succ, show N + (k + 1) = N + k + 1 by omega, hnext, ih,
        mul_add, hdrift_succ, show 3 * (3 ^ k * u N) = 3 ^ (k + 1) * u N by rw [pow_succ']; ring]
      ring

theorem syrProjectiveRatio_strictMono {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) :
    StrictMono (syrProjectiveRatio u hu N) := by
  refine strictMono_nat_of_lt_succ fun K => ?_
  set ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
  have hstep := (syrExp_spec hu (N + K)).2
  have hstepR : (2 : ℝ) ^ syrExp u hu (N + K) * (u (N + (K + 1)) : ℝ) =
      3 * (u (N + K) : ℝ) + 1 := by
    rw [show N + (K + 1) = N + K + 1 by omega]; exact_mod_cast hstep
  have hsplit : ∑ j ∈ Finset.range (K + 1), syrExp u hu (N + j) = ΔS + syrExp u hu (N + K) :=
    Finset.sum_range_succ _ _
  have hdenK : (0 : ℝ) < (3 : ℝ) ^ K * (u N : ℝ) := by positivity
  have hdenK1 : (0 : ℝ) < (3 : ℝ) ^ (K + 1) * (u N : ℝ) := by positivity
  have heq : syrProjectiveRatio u hu N (K + 1) - syrProjectiveRatio u hu N K =
      (2 : ℝ) ^ ΔS / ((3 : ℝ) ^ (K + 1) * (u N : ℝ)) := by
    unfold syrProjectiveRatio
    rw [hsplit]
    push_cast
    rw [pow_add (2 : ℝ) ΔS (syrExp u hu (N + K)), mul_assoc, hstepR, pow_succ (3 : ℝ) K]
    field_simp [hdenK.ne', hdenK1.ne', huN_pos.ne']
    ring
  have hdiff_pos : 0 < syrProjectiveRatio u hu N (K + 1) - syrProjectiveRatio u hu N K := by
    rw [heq]; positivity
  linarith only [hdiff_pos]

/-- **Eternal Raney Cone Raw Drift Cap & Two-Sided Valley-Tail Sandwich (`Track 61B`, `#435`):** -/
theorem eternal_supercritical_cone_raw_drift_and_subspace_monotonicity
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ)
    (hcone : ∀ K : ℕ, 1 ≤ K → 2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) < 3 ^ K) :
    (∀ K : ℕ, 1 ≤ K → 1 ≤ syrRawDrift u hu N K ∧ syrRawDrift u hu N K ≤ K * 3 ^ (K - 1)) ∧
    (∀ (a b : ℤ), (a, b) ≠ (0, 0) → ∀ K₁ K₂ : ℕ,
      a * ((2 ^ (∑ j ∈ Finset.range K₁, syrExp u hu (N + j)) * u (N + K₁) : ℕ) : ℤ) =
        b * ((3 ^ K₁ * u N : ℕ) : ℤ) →
      a * ((2 ^ (∑ j ∈ Finset.range K₂, syrExp u hu (N + j)) * u (N + K₂) : ℕ) : ℤ) =
        b * ((3 ^ K₂ * u N : ℕ) : ℤ) →
      K₁ = K₂) ∧
    (∀ {C : ℝ}, 0 < C → (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ K : ℕ, padicValNat 2 (u N + 1) ≤ K →
        let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
        (3 : ℝ) ^ K / (2 : ℝ) ^ ΔS < ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) ∧
        ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) <
          Real.exp (syrValleyHarmonicTail u hu N) * ((3 : ℝ) ^ K / (2 : ℝ) ^ ΔS)) := by
  refine ⟨fun K hK => ?_, fun a b hab K₁ K₂ hk1 hk2 => ?_, fun hC hser K hK => ?_⟩
  · have hpos : 1 ≤ syrRawDrift u hu N K := by
      have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr hK
      have hterm0 : 3 ^ (K - 1 - 0) * 2 ^ (∑ i ∈ Finset.range 0, syrExp u hu (N + i)) = 3 ^ (K - 1) := by
        simp
      have h1 : 1 ≤ 3 ^ (K - 1) := Nat.one_le_pow _ 3 (by decide)
      have hsing := Finset.single_le_sum (f := fun j =>
        3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)))
        (fun _ _ => Nat.zero_le _) h0
      unfold syrRawDrift; linarith only [h1, hsing, hterm0]
    have hle : syrRawDrift u hu N K ≤ K * 3 ^ (K - 1) := by
      unfold syrRawDrift
      have hpt : ∀ j ∈ Finset.range K,
          3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) ≤ 3 ^ (K - 1) := fun j hj => by
        have hjk : j < K := Finset.mem_range.mp hj
        by_cases hj0 : j = 0
        · subst hj0; simp
        · have h2le : 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) ≤ 3 ^ j := (hcone j (by omega)).le
          calc 3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i))
              ≤ 3 ^ (K - 1 - j) * 3 ^ j := Nat.mul_le_mul_left _ h2le
            _ = 3 ^ (K - 1) := by rw [← pow_add, show K - 1 - j + j = K - 1 by omega]
      calc ∑ j ∈ Finset.range K, 3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i))
          ≤ ∑ _j ∈ Finset.range K, 3 ^ (K - 1) := Finset.sum_le_sum hpt
        _ = K * 3 ^ (K - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact ⟨hpos, hle⟩
  · have ha0 : a ≠ 0 := by
      intro ha_eq
      rw [ha_eq, zero_mul] at hk1
      have hden1_pos : (0 : ℤ) < ((3 ^ K₁ * u N : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_pos (pow_pos (by decide) K₁) (hu.1 N).1
      have hb0 : b = 0 := by nlinarith only [hk1, hden1_pos]
      exact hab (Prod.ext ha_eq hb0)
    have hsm := syrProjectiveRatio_strictMono hu N
    have heq_rat : syrProjectiveRatio u hu N K₁ = syrProjectiveRatio u hu N K₂ := by
      have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
      have hk1R : (a : ℝ) * ((2 ^ (∑ j ∈ Finset.range K₁, syrExp u hu (N + j)) * u (N + K₁) : ℕ) : ℝ) =
          (b : ℝ) * ((3 ^ K₁ * u N : ℕ) : ℝ) := by exact_mod_cast hk1
      have hk2R : (a : ℝ) * ((2 ^ (∑ j ∈ Finset.range K₂, syrExp u hu (N + j)) * u (N + K₂) : ℕ) : ℝ) =
          (b : ℝ) * ((3 ^ K₂ * u N : ℕ) : ℝ) := by exact_mod_cast hk2
      have hd1 : ((3 ^ K₁ * u N : ℕ) : ℝ) ≠ 0 := by
        have : 0 < 3 ^ K₁ * u N := Nat.mul_pos (pow_pos (by decide) K₁) (hu.1 N).1
        exact_mod_cast this.ne'
      have hd2 : ((3 ^ K₂ * u N : ℕ) : ℝ) ≠ 0 := by
        have : 0 < 3 ^ K₂ * u N := Nat.mul_pos (pow_pos (by decide) K₂) (hu.1 N).1
        exact_mod_cast this.ne'
      unfold syrProjectiveRatio
      have hr1 : ((2 ^ (∑ j ∈ Finset.range K₁, syrExp u hu (N + j)) * u (N + K₁) : ℕ) : ℝ) /
          ((3 ^ K₁ * u N : ℕ) : ℝ) = (b : ℝ) / (a : ℝ) := by
        rw [div_eq_div_iff hd1 haR]; linarith only [hk1R]
      have hr2 : ((2 ^ (∑ j ∈ Finset.range K₂, syrExp u hu (N + j)) * u (N + K₂) : ℕ) : ℝ) /
          ((3 ^ K₂ * u N : ℕ) : ℝ) = (b : ℝ) / (a : ℝ) := by
        rw [div_eq_div_iff hd2 haR]; linarith only [hk2R]
      exact hr1.trans hr2.symm
    exact hsm.injective heq_rat
  · intro ΔS
    have hcap := supercritical_valley_tail_difference_exponential_cap hu hC hser N K hK
    have huN_pos : (0 : ℝ) < (u N : ℝ) + 1 := by positivity
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ΔS := by positivity
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
    have hlt_nat : 3 ^ K * (u N + 1) < 2 ^ ΔS * (u (N + K) + 1) := by
      have := hcap.1; dsimp [ΔS] at *; omega
    have hlt_R : (3 : ℝ) ^ K * ((u N : ℝ) + 1) < (2 : ℝ) ^ ΔS * ((u (N + K) : ℝ) + 1) := by
      exact_mod_cast hlt_nat
    have hlo : (3 : ℝ) ^ K / (2 : ℝ) ^ ΔS < ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) := by
      rw [div_lt_div_iff₀ h2_pos huN_pos]; linarith only [hlt_R]
    have hD_eq : (2 : ℝ) ^ ΔS * ((u (N + K) : ℝ) + 1) - (3 : ℝ) ^ K * ((u N : ℝ) + 1) =
        ((2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hlt_nat.le]; push_cast; rfl
    have hhi_num : (2 : ℝ) ^ ΔS * ((u (N + K) : ℝ) + 1) <
        Real.exp (syrValleyHarmonicTail u hu N) * (3 : ℝ) ^ K * ((u N : ℝ) + 1) := by
      have h3 := hcap.2.2
      dsimp only [ΔS] at h3 ⊢
      linarith only [hD_eq, h3]
    have hhi : ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) <
        Real.exp (syrValleyHarmonicTail u hu N) * ((3 : ℝ) ^ K / (2 : ℝ) ^ ΔS) := by
      have hid : Real.exp (syrValleyHarmonicTail u hu N) * ((3 : ℝ) ^ K / (2 : ℝ) ^ ΔS) =
          (Real.exp (syrValleyHarmonicTail u hu N) * (3 : ℝ) ^ K) / (2 : ℝ) ^ ΔS := by ring
      rw [hid, div_lt_div_iff₀ huN_pos h2_pos]
      linarith only [hhi_num]
    exact ⟨hlo, hhi⟩

/-! ## 3. Clean-Room OpenAI Family 382 `{2, 3}`-Subspace Bridge (`#435`) -/

/-- Clean-room OpenAI Family 382 `CurvePeriodSubspace.integer_subspace` predicate specialised to
`d = Fin 2`, linear forms `(1, -1)` at infinity (`S = {2, 3}` finite places): if `|x₁ - x₂| * x₂ / (2^e₂ 3^e₃) ≤ ‖x‖^(-ε)`,
then `x` lies in one of finitely many proper lines `ab.1 * x₁ = ab.2 * x₂` (`(0, 0) ∉ L`). -/
def OpenAITwoThreeIntegerSubspaceHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : Finset (ℤ × ℤ), (0, 0) ∉ L ∧
    ∀ (e₂ e₃ m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → 3 ^ e₃ * m₂ < 2 ^ e₂ * m₁ →
      ((((2 ^ e₂ * m₁ - 3 ^ e₃ * m₂ : ℕ) : ℝ) * ((3 ^ e₃ * m₂ : ℕ) : ℝ)) /
        (((2 : ℝ) ^ e₂) * ((3 : ℝ) ^ e₃))) ≤ ((2 ^ e₂ * m₁ : ℕ) : ℝ) ^ (-ε) →
      ∃ ab ∈ L, ab.1 * ((2 ^ e₂ * m₁ : ℕ) : ℤ) = ab.2 * ((3 ^ e₃ * m₂ : ℕ) : ℤ)

/-- **OpenAI `{2, 3}`-Subspace Eternal-Cone Growth Dichotomy (`Track 61B`, `#435`):**
Under `OpenAITwoThreeIntegerSubspaceHypothesis`, along any eternal supercritical Raney cone
(`∀ K ≥ 1, 2^ΔS_K < 3^K`), strict projective monotonicity restricts the finite subspace family
`L` to at most one hit per line `ab ∈ L`, forcing `(2^ΔS_K * u(N+K))^(-ε) < K * 3^(K-1) * u N / 2^ΔS_K`
for all sufficiently large `K ≥ K₀`. -/
theorem openai_subspace_forces_eternal_cone_two_pow_growth
    (hsub : OpenAITwoThreeIntegerSubspaceHypothesis)
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ)
    (hcone : ∀ K : ℕ, 1 ≤ K → 2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) < 3 ^ K) :
    ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
      ((2 ^ ΔS * u (N + K) : ℕ) : ℝ) ^ (-ε) <
        ((K : ℝ) * (3 : ℝ) ^ (K - 1) * (u N : ℝ)) / (2 : ℝ) ^ ΔS := by
  intro ε hε
  obtain ⟨L, h00, hL⟩ := hsub ε hε
  have hmono_uniq := (eternal_supercritical_cone_raw_drift_and_subspace_monotonicity hu N hcone).2.1
  let hitSet : Finset ℕ := L.biUnion fun ab =>
    if h : ∃ K : ℕ, ab.1 * ((2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) * u (N + K) : ℕ) : ℤ) =
        ab.2 * ((3 ^ K * u N : ℕ) : ℤ) then {h.choose} else ∅
  let K₀ : ℕ := hitSet.sup id + 1
  refine ⟨max K₀ 1, le_max_right _ _, fun K hK => ?_⟩
  intro ΔS
  have hK1 : 1 ≤ K := (le_max_right K₀ 1).trans hK
  have hK_gt_sup : hitSet.sup id < K := by
    have hK0 : K₀ ≤ K := (le_max_left K₀ 1).trans hK
    dsimp [K₀] at hK0; omega
  have hnot_hit : ∀ ab ∈ L,
      ab.1 * ((2 ^ ΔS * u (N + K) : ℕ) : ℤ) ≠ ab.2 * ((3 ^ K * u N : ℕ) : ℤ) := fun ab hab heq => by
    have hmem_ne : ab ≠ (0, 0) := fun h => h00 (h ▸ hab)
    have hex : ∃ K' : ℕ, ab.1 * ((2 ^ (∑ j ∈ Finset.range K', syrExp u hu (N + j)) * u (N + K') : ℕ) : ℤ) =
        ab.2 * ((3 ^ K' * u N : ℕ) : ℤ) := ⟨K, heq⟩
    have hch_eq : hex.choose = K := hmono_uniq ab.1 ab.2 hmem_ne hex.choose K hex.choose_spec heq
    have hK_in : K ∈ hitSet := Finset.mem_biUnion.mpr ⟨ab, hab, by
      simp only [hex, ↓reduceDIte, Finset.mem_singleton, hch_eq]⟩
    have hle_sup := Finset.le_sup (f := id) hK_in
    dsimp [id] at hle_sup
    omega
  have htel := syr_raw_telescoping hu N K
  have hdrift_bd := (eternal_supercritical_cone_raw_drift_and_subspace_monotonicity hu N hcone).1 K hK1
  have h3lt2 : 3 ^ K * u N < 2 ^ ΔS * u (N + K) := by
    have := hdrift_bd.1; dsimp [ΔS] at *; omega
  have huNK1 : 1 ≤ u (N + K) := (hu.1 (N + K)).1
  have huN1 : 1 ≤ u N := (hu.1 N).1
  have hgt_sub : ((2 ^ ΔS * u (N + K) : ℕ) : ℝ) ^ (-ε) <
      ((((2 ^ ΔS * u (N + K) - 3 ^ K * u N : ℕ) : ℝ) * ((3 ^ K * u N : ℕ) : ℝ)) /
        (((2 : ℝ) ^ ΔS) * ((3 : ℝ) ^ K))) := by
    by_contra hle
    obtain ⟨ab, hab, heq⟩ := hL ΔS K (u (N + K)) (u N) huNK1 huN1 h3lt2 (not_lt.mp hle)
    exact hnot_hit ab hab heq
  have hdiff_eq : 2 ^ ΔS * u (N + K) - 3 ^ K * u N = syrRawDrift u hu N K := by
    dsimp [ΔS] at htel ⊢; omega
  have hle_rhs : ((((2 ^ ΔS * u (N + K) - 3 ^ K * u N : ℕ) : ℝ) * ((3 ^ K * u N : ℕ) : ℝ)) /
      (((2 : ℝ) ^ ΔS) * ((3 : ℝ) ^ K))) ≤
      ((K : ℝ) * (3 : ℝ) ^ (K - 1) * (u N : ℝ)) / (2 : ℝ) ^ ΔS := by
    rw [hdiff_eq]
    have h3K_ne : (3 : ℝ) ^ K ≠ 0 := by positivity
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ΔS := by positivity
    have hdrift_R : (syrRawDrift u hu N K : ℝ) ≤ (K : ℝ) * (3 : ℝ) ^ (K - 1) := by
      exact_mod_cast hdrift_bd.2
    push_cast
    calc ((syrRawDrift u hu N K : ℝ) * ((3 : ℝ) ^ K * (u N : ℝ))) / ((2 : ℝ) ^ ΔS * (3 : ℝ) ^ K)
        = (syrRawDrift u hu N K : ℝ) * (u N : ℝ) / (2 : ℝ) ^ ΔS := by field_simp [h3K_ne, h2_pos.ne']
      _ ≤ ((K : ℝ) * (3 : ℝ) ^ (K - 1) * (u N : ℝ)) / (2 : ℝ) ^ ΔS :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdrift_R (Nat.cast_nonneg _)) h2_pos.le
  exact hgt_sub.trans_le hle_rhs

/-- **Principal Declaration `#435` (`Track 61B`: Supercritical Valley-Tail Difference Cap,
Strict Projective Monotonicity, & OpenAI `{2, 3}`-Subspace Eternal-Cone Bridge):** -/
theorem supercritical_valley_tail_diff_cap_and_subspace_monotone_cone :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (_hC : 0 < C)
      (_hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
      (N K : ℕ), padicValNat 2 (u N + 1) ≤ K →
      let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
      let D := 2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1)
      1 ≤ D ∧ padicValNat 2 D = padicValNat 2 (u N + 1) ∧
      (D : ℝ) < (Real.exp (syrValleyHarmonicTail u hu N) - 1) * (3 : ℝ) ^ K * ((u N : ℝ) + 1)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ), StrictMono (syrProjectiveRatio u hu N)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
      (∀ K : ℕ, 1 ≤ K → 2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) < 3 ^ K) →
      ∀ K : ℕ, 1 ≤ K → 1 ≤ syrRawDrift u hu N K ∧ syrRawDrift u hu N K ≤ K * 3 ^ (K - 1)) ∧
    (OpenAITwoThreeIntegerSubspaceHypothesis →
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
      (∀ K : ℕ, 1 ≤ K → 2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) < 3 ^ K) →
      ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
        ((2 ^ ΔS * u (N + K) : ℕ) : ℝ) ^ (-ε) <
          ((K : ℝ) * (3 : ℝ) ^ (K - 1) * (u N : ℝ)) / (2 : ℝ) ^ ΔS) :=
  ⟨fun {_u} hu {_C} hC hser N K hK => supercritical_valley_tail_difference_exponential_cap hu hC hser N K hK,
   fun {_u} hu N => syrProjectiveRatio_strictMono hu N,
   fun {_u} hu N hcone => (eternal_supercritical_cone_raw_drift_and_subspace_monotonicity hu N hcone).1,
   fun hsub {_u} hu N hcone ε hε => openai_subspace_forces_eternal_cone_two_pow_growth hsub hu N hcone ε hε⟩

end CollatzAnalytic.SupercriticalEternalConeDifferenceCapAndSubspaceCore

-- APAF Bioinformatics | SupercriticalEternalConeDifferenceCapAndSubspaceCore.lean | Approved | 2026-12-16
