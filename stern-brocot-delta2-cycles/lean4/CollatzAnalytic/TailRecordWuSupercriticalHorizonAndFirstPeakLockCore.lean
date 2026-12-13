/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# First-Peak `2`-Adic Lock & Wu–Baker (`κ = 9`) Tail-Record Supercritical Horizon (`Campaign 50`, Track 50B)

Advances `Tier 3C` unconditionally on every non-periodic Syracuse orbit (`u_t ≥ 3` odd) satisfying
harmonic convergence (`∑_{t=1}^N 1 / u_t ≤ C`):

1. **`syr_first_peak_v2_lock_and_finite_diff_valuation`:**
   Establishes the exact first-peak offset `r_N + 1 = padicValNat 2 (u N + 1)`, exact finite
   `{2, 3}` difference telescoping, and exact `2`-adic valuation lock
   `padicValNat 2 (2^ΔS * (u (N + K) + 1) - 3^K * (u N + 1)) = padicValNat 2 (u N + 1)`
   for every `K ≥ padicValNat 2 (u N + 1)`.
2. **`syr_three_log_valley_tail_sandwich`:**
   Proves the exact three-logarithm sandwich
   `0 < ΔS * log 2 - K * log 3 + log((u (N + K) + 1) / (u N + 1)) ≤ syrValleyHarmonicTail u hu N`
   for every `K ≥ padicValNat 2 (u N + 1)`.
3. **`syr_tail_record_wu_baker_supercritical_horizon_lock` & Tao + Cesàro Corollary:**
   Proves `u_t → ∞` and infinitely many strict tail-record valleys (`u N + 2 ≤ u M` for all `M > N`),
   where Wu–Baker (`κ = 9`) locks every post-record prefix satisfying
   `(ΔS_k : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1` strictly inside the supercritical
   ballot cone `2 ^ ΔS_k < 3 ^ k`, alongside the unconditional Tao (2019) + Cesàro corollary.
-/

namespace CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.GlobalBoundedOrbitAntichainAndBetaOneCollapseCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.TwoLogWuPadeKappa9

/-! ## 1. Exact First-Peak `v₂` Offset & Finite-Difference `2`-Adic Lock -/

private lemma trw_sum_syrExp_ge_self {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K : ℕ) :
    K ≤ ∑ j ∈ Finset.range K, syrExp u hu (N + j) := by
  induction K with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have ha1 := (syrExp_spec hu (N + k)).1
      omega

private lemma trw_rising_run_eq {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N r : ℕ)
    (hr : ∀ j : ℕ, j < r → syrExp u hu (N + j) = 1) :
    (∑ j ∈ Finset.range r, syrExp u hu (N + j)) = r ∧
    2 ^ r * (u (N + r) + 1) = 3 ^ r * (u N + 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
      have hk := ih (fun j hj => hr j (by omega))
      have ha_k : syrExp u hu (N + k) = 1 := hr k (Nat.lt_succ_self k)
      have hstep := (syrExp_spec hu (N + k)).2
      rw [ha_k, pow_one] at hstep
      have h21 : 2 * (u (N + (k + 1)) + 1) = 3 * (u (N + k) + 1) := by
        rw [show N + (k + 1) = N + k + 1 by omega]; linarith only [hstep]
      refine ⟨by rw [Finset.sum_range_succ, ha_k, hk.1], ?_⟩
      calc 2 ^ (k + 1) * (u (N + (k + 1)) + 1)
          = 2 ^ k * (2 * (u (N + (k + 1)) + 1)) := by rw [pow_succ]; ring
        _ = 2 ^ k * (3 * (u (N + k) + 1)) := by rw [h21]
        _ = 3 * (2 ^ k * (u (N + k) + 1)) := by ring
        _ = 3 * (3 ^ k * (u N + 1)) := by rw [hk.2]
        _ = 3 ^ (k + 1) * (u N + 1) := by rw [pow_succ]; ring

private lemma trw_padicValNat_mul {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
    Nat.factorization_mul ha.ne' hb.ne', Finsupp.coe_add, Pi.add_apply]

private lemma trw_padicValNat_pow {p a k : ℕ} (hp : p.Prime) (_ha : 0 < a) :
    padicValNat p (a ^ k) = k * padicValNat p a := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def,
    ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp, Nat.factorization_pow,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma trw_padicValNat_self {p : ℕ} (hp : p.Prime) : padicValNat p p = 1 := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp, hp.factorization_self]

private lemma trw_padicValNat_eq_zero {p a : ℕ} (hp : p.Prime) (ha : ¬ (p ∣ a)) :
    padicValNat p a = 0 := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp, Nat.factorization_eq_zero_of_not_dvd ha]

private lemma trw_padicValNat_two_pow_sub_two {a : ℕ} (ha : 2 ≤ a) :
    padicValNat 2 (2 ^ a - 2) = 1 := by
  have h1 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow (a - 1) 2 (by decide)
  have hpow : 2 ^ a - 2 = 2 * (2 ^ (a - 1) - 1) := by
    have h2 : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', show a - 1 + 1 = a by omega]
    omega
  have h2m1_ge2 : 2 ≤ 2 ^ (a - 1) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ a - 1))
  have hodd : (2 ^ (a - 1) - 1) % 2 = 1 := by
    have hev : 2 ^ (a - 1) % 2 = 0 := by rw [show a - 1 = (a - 2) + 1 by omega, pow_succ]; omega
    omega
  rw [hpow, trw_padicValNat_mul (by decide) (by decide) (by omega),
    trw_padicValNat_self (by decide), trw_padicValNat_eq_zero (by decide) (by omega)]

private lemma trw_finite_diff_telescoping {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K : ℕ) :
    2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) * (u (N + K) + 1) =
      3 ^ K * (u N + 1) +
        ∑ j ∈ Finset.range K,
          3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) *
            (2 ^ syrExp u hu (N + j) - 2) := by
  induction K with
  | zero => simp
  | succ k ih =>
      set S_k := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
      have ha1 := (syrExp_spec hu (N + k)).1
      have hstep := (syrExp_spec hu (N + k)).2
      have h2a_ge : 2 ≤ 2 ^ syrExp u hu (N + k) :=
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
      have hnext_eq : 2 ^ (S_k + syrExp u hu (N + k)) * (u (N + k + 1) + 1) =
          3 * (2 ^ S_k * (u (N + k) + 1)) + 2 ^ S_k * (2 ^ syrExp u hu (N + k) - 2) := by
        zify [h2a_ge]
        have hstZ : (2 : ℤ) ^ syrExp u hu (N + k) * (u (N + k + 1) : ℤ) = 3 * (u (N + k) : ℤ) + 1 := by
          exact_mod_cast hstep
        rw [pow_add]
        calc (2 : ℤ) ^ S_k * (2 : ℤ) ^ syrExp u hu (N + k) * ((u (N + k + 1) : ℤ) + 1)
            = (2 : ℤ) ^ S_k * ((2 : ℤ) ^ syrExp u hu (N + k) * (u (N + k + 1) : ℤ) +
                (2 : ℤ) ^ syrExp u hu (N + k)) := by ring
          _ = (2 : ℤ) ^ S_k * (3 * (u (N + k) : ℤ) + 1 + (2 : ℤ) ^ syrExp u hu (N + k)) := by rw [hstZ]
          _ = 3 * ((2 : ℤ) ^ S_k * ((u (N + k) : ℤ) + 1)) +
                (2 : ℤ) ^ S_k * ((2 : ℤ) ^ syrExp u hu (N + k) - 2) := by ring
      have hsum_shift : 3 * ∑ j ∈ Finset.range k,
            3 ^ (k - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) *
              (2 ^ syrExp u hu (N + j) - 2) =
          ∑ j ∈ Finset.range k,
            3 ^ (k + 1 - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) *
              (2 ^ syrExp u hu (N + j) - 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, pow_succ']; ring
      have hlhs_sum : ∑ j ∈ Finset.range (k + 1), syrExp u hu (N + j) = S_k + syrExp u hu (N + k) := by
        rw [Finset.sum_range_succ]
      have hrhs_sum : ∑ j ∈ Finset.range (k + 1),
            3 ^ (k + 1 - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) *
              (2 ^ syrExp u hu (N + j) - 2) =
          (∑ j ∈ Finset.range k,
            3 ^ (k + 1 - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) *
              (2 ^ syrExp u hu (N + j) - 2)) +
          2 ^ S_k * (2 ^ syrExp u hu (N + k) - 2) := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      rw [hlhs_sum, show N + (k + 1) = N + k + 1 by omega, hnext_eq, ih, mul_add, hsum_shift, hrhs_sum,
        show 3 * (3 ^ k * (u N + 1)) = 3 ^ (k + 1) * (u N + 1) by rw [pow_succ']; ring]
      ring

/-- **First-Peak `v₂` Lock & Finite-Difference `2`-Adic Lock (`Track 50B`):** -/
theorem syr_first_peak_v2_lock_and_finite_diff_valuation
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    ∀ N : ℕ,
      let v := padicValNat 2 (u N + 1)
      let r_N := Nat.find ((syr_excess_exact_two_three_series_representation hu hC hser).2 N)
      1 ≤ v ∧ r_N + 1 = v ∧
      2 ^ r_N * (u (N + r_N) + 1) = 3 ^ r_N * (u N + 1) ∧
      ∀ K : ℕ, v ≤ K →
        let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
        3 ^ K * (u N + 1) < 2 ^ ΔS * (u (N + K) + 1) ∧
        2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1) =
          ∑ j ∈ Finset.range K,
            3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) *
              (2 ^ syrExp u hu (N + j) - 2) ∧
        ((2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1) : ℕ) : ℝ) <
          (3 : ℝ) ^ K * (syrArchimedeanRemainder u hu N - 1) ∧
        padicValNat 2 (2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1)) = v := by
  intro N v r_N
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hex := syr_excess_exact_two_three_series_representation hu hC hser
  have hr_spec : 2 ≤ syrExp u hu (N + r_N) := Nat.find_spec (hex.2 N)
  have hr_min : ∀ j : ℕ, j < r_N → syrExp u hu (N + j) = 1 := fun j hj => by
    have ha1 := (syrExp_spec hu (N + j)).1
    have hnot : ¬ (2 ≤ syrExp u hu (N + j)) := Nat.find_min (hex.2 N) hj
    omega
  obtain ⟨hS_rN, hpow_rN⟩ := trw_rising_run_eq hu N r_N hr_min
  have hv_rN : r_N + 1 = v := by
    have hstep := (syrExp_spec hu (N + r_N)).2
    have hu_rN_odd := (hu.1 (N + r_N + 1)).2
    have h4dvd : 4 ∣ 3 * u (N + r_N) + 1 := by
      have hpow : 4 ∣ 2 ^ syrExp u hu (N + r_N) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact Nat.pow_dvd_pow 2 hr_spec
      rw [← hstep]; exact dvd_mul_of_dvd_left hpow _
    have hmod4 : u (N + r_N) % 4 = 1 := by omega
    have hnd4 : ¬ (4 ∣ u (N + r_N) + 1) := by omega
    have heven : 2 ∣ u (N + r_N) + 1 := by omega
    have hv_peak : padicValNat 2 (u (N + r_N) + 1) = 1 := by
      obtain ⟨m, hm⟩ := heven
      have hm_odd : m % 2 = 1 := by omega
      rw [hm, trw_padicValNat_mul (by decide) (by decide) (by omega),
        trw_padicValNat_self (by decide), trw_padicValNat_eq_zero (by decide) (by omega)]
    have h3_nd : ¬ (2 ∣ 3 ^ r_N) := fun hd => by
      have h23 := (by decide : Nat.Prime 2).dvd_of_dvd_pow hd; omega
    have hmul := congrArg (padicValNat 2) hpow_rN
    rw [trw_padicValNat_mul (by decide) (by positivity) (by omega),
      trw_padicValNat_mul (by decide) (by positivity) (by omega),
      trw_padicValNat_pow (by decide) (by decide), trw_padicValNat_self (by decide),
      mul_one, hv_peak, trw_padicValNat_eq_zero (by decide) h3_nd, zero_add] at hmul
    exact hmul
  have hv1 : 1 ≤ v := by omega
  refine ⟨hv1, hv_rN, hpow_rN, fun K hK => ?_⟩
  intro ΔS
  have hr_lt_K : r_N < K := by omega
  have htel := trw_finite_diff_telescoping hu N K
  have hdiff_eq : 2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1) =
      ∑ j ∈ Finset.range K,
        3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) *
          (2 ^ syrExp u hu (N + j) - 2) := by
    change 2 ^ ΔS * (u (N + K) + 1) = _ at htel; omega
  have hr_term_ge : 2 ^ (r_N + 1) ≤
      3 ^ (K - 1 - r_N) * 2 ^ (∑ i ∈ Finset.range r_N, syrExp u hu (N + i)) *
        (2 ^ syrExp u hu (N + r_N) - 2) := by
    rw [hS_rN]
    have h3pos : 1 ≤ 3 ^ (K - 1 - r_N) := Nat.one_le_pow _ 3 (by decide)
    have h4le : 4 ≤ 2 ^ syrExp u hu (N + r_N) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hr_spec)
    have h2m2 : 2 ≤ 2 ^ syrExp u hu (N + r_N) - 2 := by omega
    calc 2 ^ (r_N + 1) = 2 ^ r_N * 2 := by rw [pow_succ]
      _ ≤ (3 ^ (K - 1 - r_N) * 2 ^ r_N) * 2 :=
          Nat.mul_le_mul_right 2 (Nat.le_mul_of_pos_left _ h3pos)
      _ ≤ 3 ^ (K - 1 - r_N) * 2 ^ r_N * (2 ^ syrExp u hu (N + r_N) - 2) :=
          Nat.mul_le_mul_left _ h2m2
  have hsum_ge_r : 2 ^ (r_N + 1) ≤
      ∑ j ∈ Finset.range K,
        3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) *
          (2 ^ syrExp u hu (N + j) - 2) :=
    hr_term_ge.trans (Finset.single_le_sum
      (f := fun j => 3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) *
        (2 ^ syrExp u hu (N + j) - 2))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr_lt_K))
  have hlt : 3 ^ K * (u N + 1) < 2 ^ ΔS * (u (N + K) + 1) := by
    have hpow_pos : 0 < 2 ^ (r_N + 1) := by positivity
    omega
  have hcap : ((2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1) : ℕ) : ℝ) <
      (3 : ℝ) ^ K * (syrArchimedeanRemainder u hu N - 1) := by
    have hE_eq := (hex.1 N).2
    have hsum_all := (hex.1 N).1
    let term : ℕ → ℝ := fun k =>
      ((2 : ℝ) ^ (∑ j ∈ Finset.range k, syrExp u hu (N + j)) / (3 : ℝ) ^ (k + 1)) *
        ((2 : ℝ) ^ syrExp u hu (N + k) - 2)
    have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun k => by
      dsimp [term]
      have ha1 := (syrExp_spec hu (N + k)).1
      have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ syrExp u hu (N + k) := by
        exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
      exact mul_nonneg (by positivity) (by linarith only [h2ge])
    obtain ⟨kp, hkp_spec⟩ := hex.2 (N + K)
    have htail_pos : 0 < term (K + kp) := by
      dsimp [term]
      have h4ge : (4 : ℝ) ≤ (2 : ℝ) ^ syrExp u hu (N + (K + kp)) := by
        exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by simpa [Nat.add_assoc] using hkp_spec))
      exact mul_pos (by positivity) (by linarith only [h4ge])
    have hpart_lt : ∑ k ∈ Finset.range K, term k < syrArchimedeanRemainder u hu N - 1 := by
      have hsub : ∑ k ∈ Finset.range (K + kp + 1), term k ≤ ∑' k : ℕ, term k :=
        hsum_all.sum_le_tsum (Finset.range (K + kp + 1)) (fun k _ => hterm_nn k)
      have hmid : ∑ k ∈ Finset.range K, term k + term (K + kp) ≤ ∑ k ∈ Finset.range (K + kp + 1), term k := by
        have hsplit := Finset.sum_range_add (f := term) K (kp + 1)
        have hkp_mem : kp ∈ Finset.range (kp + 1) := Finset.mem_range.mpr (Nat.lt_succ_self kp)
        have hsing := Finset.single_le_sum (f := fun j => term (K + j)) (fun j _ => hterm_nn (K + j)) hkp_mem
        rw [show K + (kp + 1) = K + kp + 1 by omega] at hsplit
        linarith only [hsplit, hsing]
      rw [← hE_eq] at hsub
      linarith only [hsub, hmid, htail_pos]
    have h3K_pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
    have hmul_eq : (3 : ℝ) ^ K * ∑ k ∈ Finset.range K, term k =
        ((2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1) : ℕ) : ℝ) := by
      rw [hdiff_eq, Finset.mul_sum]; push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < K := Finset.mem_range.mp hk
      have ha1 := (syrExp_spec hu (N + k)).1
      have h2a_ge : 2 ≤ 2 ^ syrExp u hu (N + k) :=
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
      have h2m2 : ((2 ^ syrExp u hu (N + k) - 2 : ℕ) : ℝ) = (2 : ℝ) ^ syrExp u hu (N + k) - 2 := by
        rw [Nat.cast_sub h2a_ge]; push_cast; rfl
      have h3K_split : (3 : ℝ) ^ K = (3 : ℝ) ^ (K - 1 - k) * (3 : ℝ) ^ (k + 1) := by
        rw [← pow_add, show K - 1 - k + (k + 1) = K by omega]
      have h3kp : (3 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      dsimp [term]
      rw [h2m2]; conv_lhs => rw [h3K_split]
      field_simp [h3kp]
    rw [← hmul_eq]
    exact mul_lt_mul_of_pos_left hpart_lt h3K_pos
  have hval_lock : padicValNat 2 (2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1)) = v := by
    rw [hdiff_eq, ← hv_rN]
    let termN : ℕ → ℕ := fun j =>
      3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) *
        (2 ^ syrExp u hu (N + j) - 2)
    have hsplit_sum : ∑ j ∈ Finset.range K, termN j = termN r_N +
        ∑ j ∈ (Finset.range K).erase r_N, termN j :=
      (Finset.add_sum_erase (Finset.range K) termN (Finset.mem_range.mpr hr_lt_K)).symm
    have hr_val1 : 2 ^ (r_N + 1) ∣ termN r_N ∧ ¬ (2 ^ (r_N + 2) ∣ termN r_N) := by
      have hr_pow2 : padicValNat 2 (termN r_N) = r_N + 1 := by
        dsimp [termN]
        have h2nz : 0 < 2 ^ syrExp u hu (N + r_N) - 2 := by
          have : 4 ≤ 2 ^ syrExp u hu (N + r_N) :=
            le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hr_spec)
          omega
        have h3nd : ¬ (2 ∣ 3 ^ (K - 1 - r_N)) := fun hd => by
          have := (by decide : Nat.Prime 2).dvd_of_dvd_pow hd; omega
        rw [trw_padicValNat_mul (by decide) (by positivity) h2nz,
          trw_padicValNat_mul (by decide) (by positivity) (by positivity),
          hS_rN, trw_padicValNat_eq_zero (by decide) h3nd, zero_add,
          trw_padicValNat_pow (by decide) (by decide), trw_padicValNat_self (by decide),
          mul_one, trw_padicValNat_two_pow_sub_two hr_spec]
      have hne : termN r_N ≠ 0 := by
        have hpos2 : 0 < 2 ^ (r_N + 1) := by positivity
        have hle2 := hr_term_ge
        dsimp [termN] at hle2 ⊢
        omega
      rw [Nat.padicValNat_def] at hr_pow2
      refine ⟨?_, ?_⟩
      · exact (multiplicity_dvd_iff_le hne).mpr (by rw [hr_pow2])
      · intro hd
        have hle := (multiplicity_dvd_iff_le hne).mp hd
        rw [hr_pow2] at hle
        exact absurd (Nat.cast_le.mp hle) (by omega)
    have hrest_dvd : 2 ^ (r_N + 2) ∣ ∑ j ∈ (Finset.range K).erase r_N, termN j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj_ne : j ≠ r_N := (Finset.mem_erase.mp hj).1
      rcases lt_or_gt_of_ne hj_ne with hj_lt | hj_gt
      · have h0 : termN j = 0 := by
          dsimp [termN]; rw [hr_min j hj_lt]; simp
        rw [h0]; exact dvd_zero _
      · have hsum_ge : r_N + 2 ≤ ∑ i ∈ Finset.range j, syrExp u hu (N + i) := by
          have hsub : Finset.range (r_N + 1) ⊆ Finset.range j := Finset.range_mono hj_gt
          have hs := Finset.sum_le_sum_of_subset hsub (f := fun i => syrExp u hu (N + i))
          rw [Finset.sum_range_succ, hS_rN] at hs
          omega
        dsimp [termN]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hsum_ge) _) _
    have htotal_dvd : 2 ^ (r_N + 1) ∣ ∑ j ∈ Finset.range K, termN j := by
      rw [hsplit_sum]
      exact dvd_add hr_val1.1 (dvd_trans (Nat.pow_dvd_pow 2 (by omega : r_N + 1 ≤ r_N + 2)) hrest_dvd)
    have htotal_nd : ¬ (2 ^ (r_N + 2) ∣ ∑ j ∈ Finset.range K, termN j) := fun hd => by
      rw [hsplit_sum] at hd
      exact hr_val1.2 ((Nat.dvd_add_left hrest_dvd).mp hd)
    have hne : ∑ j ∈ Finset.range K, termN j ≠ 0 := by
      have hpos2 : 0 < 2 ^ (r_N + 1) := by positivity
      have hge2 : 2 ^ (r_N + 1) ≤ ∑ j ∈ Finset.range K, termN j := hsum_ge_r
      omega
    set pv := padicValNat 2 (∑ j ∈ Finset.range K, termN j)
    have h1 : r_N + 1 ≤ pv := by
      dsimp only [pv]; rw [Nat.padicValNat_def, ← multiplicity_dvd_iff_le hne]; exact htotal_dvd
    have h2 : ¬ (r_N + 2 ≤ pv) := by
      dsimp only [pv]; rw [Nat.padicValNat_def, ← multiplicity_dvd_iff_le hne]; exact htotal_nd
    change pv = r_N + 1
    omega
  exact ⟨hlt, hdiff_eq, hcap, hval_lock⟩

/-! ## 2. Exact Three-Logarithm Sandwich & Wu–Baker (`κ = 9`) Tail-Record Horizon -/

/-- **Exact Three-Logarithm Valley-Tail Sandwich (`Track 50B`):** -/
theorem syr_three_log_valley_tail_sandwich
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    ∀ N K : ℕ, padicValNat 2 (u N + 1) ≤ K →
      let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
      0 < (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
            Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ∧
      (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
            Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ≤
          syrValleyHarmonicTail u hu N := by
  intro N K hK ΔS
  have hlock := (syr_first_peak_v2_lock_and_finite_diff_valuation hu hC hser N).2.2.2 K hK
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  have hsand := syr_excess_ratio_two_sided_valley_tail_sandwich hu hC hser
  have hdual := (syr_dual_remainder_infinite_product_envelope hu hC hser).1
  let S : ℕ → ℕ := fun t => ∑ i ∈ Finset.range t, syrExp u hu i
  have hS_split : S (N + K) = S N + ΔS := by
    dsimp [S, ΔS]; rw [Finset.sum_range_add]
  have hBNK_le : ((2 : ℝ) ^ S (N + K) * ((u (N + K) : ℝ) + 1) / (3 : ℝ) ^ (N + K)) ≤
      syrArchimedeanLimit u hu := (hboot.2.2.2.2.1 (N + K)).2.le
  have huN_pos : (0 : ℝ) < (u N : ℝ) + 1 := by positivity
  have huNK_pos : (0 : ℝ) < (u (N + K) : ℝ) + 1 := by positivity
  have hBN_pos : 0 < (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N := by positivity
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
  have hratio_le : ((2 : ℝ) ^ ΔS / (3 : ℝ) ^ K) * (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ≤
      1 + (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) :=
    le_of_mul_le_mul_left hBNK_le hBN_pos
  have hratio_gt1 : 1 < ((2 : ℝ) ^ ΔS / (3 : ℝ) ^ K) * (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) := by
    have hnat : ((3 ^ K * (u N + 1) : ℕ) : ℝ) < ((2 ^ ΔS * (u (N + K) + 1) : ℕ) : ℝ) := by
      exact_mod_cast hlock.1
    push_cast at hnat
    have hden_pos : 0 < (3 : ℝ) ^ K * ((u N : ℝ) + 1) := by positivity
    have h3K : (3 : ℝ) ^ K ≠ 0 := by positivity
    have heq : ((2 : ℝ) ^ ΔS / (3 : ℝ) ^ K) * (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) =
        ((2 : ℝ) ^ ΔS * ((u (N + K) : ℝ) + 1)) / ((3 : ℝ) ^ K * ((u N : ℝ) + 1)) := by
      field_simp [h3K, huN_pos.ne']
    rw [heq]
    exact (one_lt_div hden_pos).mpr hnat
  have hlog_eq : Real.log (((2 : ℝ) ^ ΔS / (3 : ℝ) ^ K) * (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1))) =
      (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
        Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hV_hi := (hsand.2.2 N).2
  have hratio_exp : ((2 : ℝ) ^ ΔS / (3 : ℝ) ^ K) * (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ≤
      Real.exp (syrValleyHarmonicTail u hu N) := by
    linarith only [hratio_le, hV_hi]
  refine ⟨?_, ?_⟩
  · rw [← hlog_eq]; exact Real.log_pos hratio_gt1
  · rw [← hlog_eq]; exact (Real.log_le_iff_le_exp (by positivity)).mpr hratio_exp

private lemma trw_nonperiodic_tendsto_atTop {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    Tendsto u atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  by_contra hnone
  push Not at hnone
  have hinf : Set.Infinite {n : ℕ | u n < B} := by
    rw [Set.infinite_iff_exists_gt]; intro a
    obtain ⟨m, hm, hbm⟩ := hnone (a + 1)
    exact ⟨m, hbm, by omega⟩
  have h_fin : ({n : ℕ | u n < B}).Finite := by
    refine Set.Finite.of_finite_image (f := u) ?_ hu.2.1.injOn
    exact (Set.finite_lt_nat B).subset fun y ⟨n, hn, hy⟩ => hy ▸ hn
  exact hinf h_fin

private lemma trw_exists_strict_tail_record {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∀ M : ℕ, N < M → u N + 2 ≤ u M := by
  obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp (trw_nonperiodic_tendsto_atTop hu)) (u N₀ + 2)
  let S := Finset.Icc N₀ (max N₀ T)
  have hS_ne : S.Nonempty := ⟨N₀, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  obtain ⟨N, hN_mem, hN_min⟩ := Finset.exists_min_image S u hS_ne
  have hN_icc := Finset.mem_Icc.mp hN_mem
  have hN_le_u0 : u N ≤ u N₀ := hN_min N₀ (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  refine ⟨N, hN_icc.1, fun M hNM => ?_⟩
  have hne_u : u N ≠ u M := fun heq => by have := hu.2.1 heq; omega
  have hle : u N ≤ u M := by
    by_cases hMT : M ≤ max N₀ T
    · exact hN_min M (Finset.mem_Icc.mpr ⟨by omega, hMT⟩)
    · have hT_le_M : T ≤ M := by omega
      exact le_trans hN_le_u0 (le_trans (by omega) (hT M hT_le_M))
  have hodd_N := (hu.1 N).2
  have hodd_M := (hu.1 M).2
  omega

/-- **Tail-Record Wu–Baker (`κ = 9`) Supercritical Ballot Horizon (`Track 50B`):** -/
theorem syr_tail_record_wu_baker_supercritical_horizon_lock
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    ∃ C₉ : ℝ, 0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
      Tendsto u atTop atTop ∧
      Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
      (∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
        0 < syrValleyHarmonicTail u hu N ∧
        ∀ k : ℕ, 1 ≤ k →
          let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
          ((ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
          (3 ^ k < 2 ^ ΔS → 1 < C₉ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ 9)) := by
  obtain ⟨C₉, _, hC9_pos, hwu⟩ := linear_form_two_log_kappa9_unconditional
  have hC9_meas : HasTwoLogMeasure 9 C₉ := ⟨by norm_num, hC9_pos, hwu⟩
  have hsand := syr_excess_ratio_two_sided_valley_tail_sandwich hu hC hser
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  have hdual := (syr_dual_remainder_infinite_product_envelope hu hC hser).1
  have htail_tau := syrHarmonicTail_pos_and_tendsto_zero hu hC hser
  have hV_le_tau : ∀ N : ℕ, syrValleyHarmonicTail u hu N ≤ syrHarmonicTail u N := fun N => by
    have hsum_v := (hsand.1 N).2.1
    have htau_split : syrHarmonicTail u N = (1 : ℝ) / (u N : ℝ) + syrHarmonicTail u (N + 1) :=
      (htail_tau.1 N).2.2
    have htau_next : syrHarmonicTail u (N + 1) = ∑' k : ℕ, (1 : ℝ) / (u (N + k + 1) : ℝ) := by
      unfold syrHarmonicTail; exact tsum_congr fun k => by rw [show N + 1 + k = N + k + 1 by omega]
    have hV_le_next : syrValleyHarmonicTail u hu N ≤ syrHarmonicTail u (N + 1) := by
      rw [htau_next]; unfold syrValleyHarmonicTail
      exact hsum_v.tsum_le_tsum (fun k => by split_ifs <;> [exact le_rfl; positivity])
        (by have := (syr_inv_summable hu hC hser).2 (N + 1)
            simpa only [show ∀ k : ℕ, N + 1 + k = N + k + 1 by intro k; omega] using this)
    have hhead_nn : (0 : ℝ) ≤ (1 : ℝ) / (u N : ℝ) := by positivity
    linarith only [htau_split, hV_le_next, hhead_nn]
  have hV_nn : ∀ N : ℕ, 0 ≤ syrValleyHarmonicTail u hu N := fun N =>
    tsum_nonneg fun k => by split_ifs <;> positivity
  have hV_tend : Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_tau.2 hV_nn hV_le_tau
  refine ⟨C₉, hC9_pos, hC9_meas, trw_nonperiodic_tendsto_atTop hu, hV_tend, fun N₀ => ?_⟩
  obtain ⟨N, hNN₀, hrec⟩ := trw_exists_strict_tail_record hu N₀
  have hE_pos : 0 < syrArchimedeanRemainder u hu N - 1 := by linarith only [hboot.2.1 N]
  have hV_pos : 0 < syrValleyHarmonicTail u hu N := by
    have h1 := (hsand.2.2 N).2
    have huN_pos : (0 : ℝ) < (u N : ℝ) + 1 := by positivity
    have hpos_E : 0 < (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) := div_pos hE_pos huN_pos
    by_contra hnot
    have hle0 : syrValleyHarmonicTail u hu N ≤ 0 := not_lt.mp hnot
    have hexp1 : Real.exp (syrValleyHarmonicTail u hu N) ≤ 1 := Real.exp_le_one_iff.mpr hle0
    linarith only [h1, hpos_E, hexp1]
  refine ⟨N, hNN₀, hrec, hV_pos, fun k hk => ?_⟩
  intro ΔS
  have hΔS_ge_k : k ≤ ΔS := trw_sum_syrExp_ge_self hu N k
  have h_inv : 3 ^ k < 2 ^ ΔS → 1 < C₉ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ 9 := by
    intro h32
    have hk_le_ΔS : k ≤ ΔS := hΔS_ge_k
    let S : ℕ → ℕ := fun t => ∑ i ∈ Finset.range t, syrExp u hu i
    have huN_pos : (0 : ℝ) < (u N : ℝ) + 1 := by positivity
    have hBN_pos : 0 < (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N := by positivity
    have hS_split : S (N + k) = S N + ΔS := by dsimp [S, ΔS]; rw [Finset.sum_range_add]
    have hBNK_le : ((2 : ℝ) ^ S (N + k) * ((u (N + k) : ℝ) + 1) / (3 : ℝ) ^ (N + k)) ≤
        syrArchimedeanLimit u hu := (hboot.2.2.2.2.1 (N + k)).2.le
    have hBNK_eq : (2 : ℝ) ^ S (N + k) * ((u (N + k) : ℝ) + 1) / (3 : ℝ) ^ (N + k) =
        ((2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N) *
          (((2 : ℝ) ^ ΔS / (3 : ℝ) ^ k) * (((u (N + k) : ℝ) + 1) / ((u N : ℝ) + 1))) := by
      rw [hS_split, pow_add (2 : ℝ), pow_add (3 : ℝ) N k]
      have h2 : (2 : ℝ) ^ S N ≠ 0 := by positivity
      have h3 : (3 : ℝ) ^ N ≠ 0 := by positivity
      have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2, h3, h3k, huN_pos.ne']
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
    have hlog_le : Real.log (((2 : ℝ) ^ ΔS / (3 : ℝ) ^ k) * (((u (N + k) : ℝ) + 1) / ((u N : ℝ) + 1))) ≤
        syrValleyHarmonicTail u hu N :=
      (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith only [hratio_le, hV_hi])
    have hu_lt : u N + 1 < u (N + k) + 1 := by have := hrec (N + k) (by omega); omega
    have hlog_u_pos : 0 < Real.log (((u (N + k) : ℝ) + 1) / ((u N : ℝ) + 1)) := by
      refine Real.log_pos ((one_lt_div huN_pos).mpr ?_)
      exact_mod_cast hu_lt
    have hlog_split : Real.log (((2 : ℝ) ^ ΔS / (3 : ℝ) ^ k) * (((u (N + k) : ℝ) + 1) / ((u N : ℝ) + 1))) =
        (ΔS : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 +
          Real.log (((u (N + k) : ℝ) + 1) / ((u N : ℝ) + 1)) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hgap_lt_V : (ΔS : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < syrValleyHarmonicTail u hu N := by
      linarith only [hlog_le, hlog_split, hlog_u_pos]
    have hgap_pos : 0 < (ΔS : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
      have h32R : (3 : ℝ) ^ k < (2 : ℝ) ^ ΔS := by exact_mod_cast h32
      have hln := Real.log_lt_log (by positivity) h32R
      rw [Real.log_pow, Real.log_pow] at hln; linarith only [hln]
    have hmeas := hwu ΔS k (by omega) hk_le_ΔS
    have h9_eq : (ΔS : ℝ) ^ (9 : ℝ) = (ΔS : ℝ) ^ (9 : ℕ) := Real.rpow_natCast _ 9
    rw [abs_of_pos hgap_pos, h9_eq] at hmeas
    have hCΔ_pos : 0 < C₉ * (ΔS : ℝ) ^ (9 : ℕ) := by
      have hΔpos : (0 : ℝ) < (ΔS : ℝ) := by exact_mod_cast (by omega : 0 < ΔS)
      positivity
    have hlt_mul := mul_lt_mul_of_pos_right hgap_lt_V hCΔ_pos
    have hle1 : 1 < syrValleyHarmonicTail u hu N * (C₉ * (ΔS : ℝ) ^ 9) := lt_of_le_of_lt hmeas hlt_mul
    linarith only [hle1]
  refine ⟨fun hle => ?_, h_inv⟩
  by_contra hnot
  have hle_pow : 3 ^ k ≤ 2 ^ ΔS := Nat.le_of_not_lt hnot
  have hne_pow : 2 ^ ΔS ≠ 3 ^ k := by
    intro heq
    have h2dvd : 2 ∣ 2 ^ ΔS := dvd_pow_self 2 (by omega)
    have h3odd : ∀ t : ℕ, 3 ^ t % 2 = 1 := fun t => by
      induction t with
      | zero => simp
      | succ s ihs => rw [pow_succ, Nat.mul_mod, ihs]
    have h3odd_k := h3odd k
    omega
  have hlt := h_inv (lt_of_le_of_ne hle_pow (Ne.symm hne_pow))
  linarith only [hlt, hle]

/-- **Tao (2019) + Cesàro Valley Side-Root Supercritical Ballot Horizon Corollary (`Track 50B`):** -/
theorem tao_2019_plus_cesaro_valley_forces_tail_record_supercritical_horizon
    (htao : TaoAlmostAllArbitrarilySmall) (hces : CesaroValleySideRootLinearLogDensity)
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C₉ : ℝ),
      0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
      Tendsto u atTop atTop ∧
      Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
      (∀ N K : ℕ, padicValNat 2 (u N + 1) ≤ K →
        let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
        padicValNat 2 (2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1)) = padicValNat 2 (u N + 1) ∧
        0 < (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
              Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ∧
        (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
              Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ≤
            syrValleyHarmonicTail u hu N) ∧
      (∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
        0 < syrValleyHarmonicTail u hu N ∧
        ∀ k : ℕ, 1 ≤ k →
          let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
          (ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) := by
  obtain ⟨u, hu, C, hC_pos, hser, _⟩ :=
    tao_2019_plus_cesaro_valley_side_root_forces_dual_remainder_cascade htao hces hx0 hunb
  obtain ⟨C₉, hC9_pos, hC9_meas, hu_top, hV_zero, hrec_lock⟩ :=
    syr_tail_record_wu_baker_supercritical_horizon_lock hu hC_pos hser
  refine ⟨u, hu, C₉, hC9_pos, hC9_meas, hu_top, hV_zero, fun N K hK => ?_, fun N₀ => ?_⟩
  · have hfd := (syr_first_peak_v2_lock_and_finite_diff_valuation hu hC_pos hser N).2.2.2 K hK
    have hsw := syr_three_log_valley_tail_sandwich hu hC_pos hser N K hK
    exact ⟨hfd.2.2.2, hsw.1, hsw.2⟩
  · obtain ⟨N, hN, hr, hVp, hloc⟩ := hrec_lock N₀
    exact ⟨N, hN, hr, hVp, fun k hk => (hloc k hk).1⟩

end CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore

-- APAF Bioinformatics | TailRecordWuSupercriticalHorizonAndFirstPeakLockCore.lean | Approved | 2026-12-13
