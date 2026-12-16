/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SupercriticalLinearRankGrowthAndTandemClimbABCCore

/-!
# Canonical Zero-Climb Valley Decomposition, `DE-0153`, & Multi-Valley `EffectiveABC` Chaining (`#459`)

Resolves Tier 3C / 3A Open Question 2 Part 2 from Campaign 64 (`#453`):
1. **Canonical `2`-Adic Run-Block Valley Decomposition (`0` Premises, All `K₁, K₂ ≥ 0`):**
   Every odd step `u N` of any non-periodic Syracuse orbit admits unique canonical climb length
   `K₁ := canonClimbLen u N := padicValNat 2 (u N + 1) - 1 ≥ 0` and odd core `m₀ := canonOddCore u N`
   such that `u` executes `K₁` consecutive `a = 1` climb steps into an **automatic** strict
   valley `2 ≤ syrExp u hu (N + K₁)` (`0` climb preconditions!), yielding unconditionally:
   `3^{K₁ + 1} m₀ + (2^{a - 1} - 1) = 2^{a + K₂} m₁` for all `K₁, K₂ ≥ 0` (covering consecutive
   valleys `K₁ = 0` and post-valley `K₂ = 0`).
2. **`DE-0153` `2`-Valley Mixed-Base Drift Explosion & Coprimality Barrier (`0` Premises):**
   Additive elimination of `m₁` across two episodes `(K₁, a₁) → (K₂, a₂) → K₃` creates the mixed
   middle term `twoValleyMixedDrift K₂ a₁ a₂ = 3^{K₂ + 1}(2^{a₁ - 1} - 1) + 2^{a₁ + K₂}(2^{a₂ - 1} - 1)`,
   which grows exponentially in `K₂` and is coprime to `6` whenever `(2^{a₂ - 1} - 1) % 3 ≠ 0`,
   destroying `{2, 3}`-exponent radical collapse.
3. **Multiplicative Multi-Episode `EffectiveABC` Valley-Chain Bound:**
   Chaining canonical episodes `r ≥ 1` times preserves `{2, 3}` collapse multiplicatively with
   a single universal constant `K_ε^r`.
-/

namespace CollatzAnalytic.CanonicalZeroClimbValleyDecompositionAndMultiValleyABCCore

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.EffectiveABCCompositeRadicalAndTwoBlockCarryCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.SupercriticalLinearRankGrowthAndTandemClimbABCCore

/-! ## 1. Canonical `2`-Adic Run-Block Valley Extraction (`0` Premises, All `K₁, K₂ ≥ 0`) -/

/-- Canonical consecutive `a = 1` climb run length `v₂(u(N) + 1) - 1 ≥ 0` starting at `N`. -/
def canonClimbLen (u : ℕ → ℕ) (N : ℕ) : ℕ :=
  padicValNat 2 (u N + 1) - 1

/-- Canonical odd core `m₀ = (u(N) + 1) / 2^{v₂(u(N) + 1)}` starting at `N`. -/
def canonOddCore (u : ℕ → ℕ) (N : ℕ) : ℕ :=
  (u N + 1) / 2 ^ (canonClimbLen u N + 1)

/-- Canonical valley-end step `N + canonClimbLen u N + 1` beginning the next climb-valley episode. -/
def canonNextStep (u : ℕ → ℕ) (N : ℕ) : ℕ :=
  N + canonClimbLen u N + 1

/-- Iterated `r`-th canonical episode starting index. -/
def iterCanonEpisode (u : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, N => N
  | r + 1, N => canonNextStep u (iterCanonEpisode u r N)

private lemma czv_three_pow_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma czv_two_pow_mul_odd_eq {a b x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (heq : 2 ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exfalso
    rw [show 2 ^ b = 2 ^ a * 2 ^ (b - a) by rw [← pow_add, Nat.add_sub_cancel' hab.le], mul_assoc] at heq
    have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a) heq
    rcases (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ (b - a)) with ⟨m, hm⟩
    rw [hm, mul_assoc] at hmul; omega
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a) heq⟩
  · exfalso
    rw [show 2 ^ a = 2 ^ b * 2 ^ (a - b) by rw [← pow_add, Nat.add_sub_cancel' hba.le], mul_assoc] at heq
    have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) b) heq
    rcases (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ (a - b)) with ⟨m, hm⟩
    rw [hm, mul_assoc] at hmul; omega

/-- Basic `2`-adic factorisation of `u N + 1` into `2^{K₁ + 1} * m₀` with `m₀` odd (`0` premises). -/
lemma canonClimbLen_spec {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) :
    u N + 1 = 2 ^ (canonClimbLen u N + 1) * canonOddCore u N ∧
    1 ≤ canonOddCore u N ∧ canonOddCore u N % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd := (hu.1 N).2
  have hnz : u N + 1 ≠ 0 := by omega
  have hdvd2 : 2 ^ 1 ∣ u N + 1 := ⟨(u N + 1) / 2, by omega⟩
  have hpad_eq : padicValNat 2 (u N + 1) = multiplicity 2 (u N + 1) := by
    rw [Nat.padicValNat_def]
  have hv_ge1 : 1 ≤ padicValNat 2 (u N + 1) := by
    rw [hpad_eq]
    exact (multiplicity_dvd_iff_le hnz).mp hdvd2
  have hvk : canonClimbLen u N + 1 = padicValNat 2 (u N + 1) := by
    unfold canonClimbLen; omega
  have hdvd_pow : 2 ^ (canonClimbLen u N + 1) ∣ u N + 1 := by
    rw [hvk, hpad_eq]
    exact pow_multiplicity_dvd 2 (u N + 1)
  have hmul : 2 ^ (canonClimbLen u N + 1) * canonOddCore u N = u N + 1 := by
    unfold canonOddCore; exact Nat.mul_div_cancel' hdvd_pow
  have hm0_pos : 1 ≤ canonOddCore u N := by
    by_contra h0
    have hz : canonOddCore u N = 0 := by omega
    rw [hz, mul_zero] at hmul; omega
  have hm0_odd : canonOddCore u N % 2 = 1 := by
    by_contra hne
    have h2m : 2 ∣ canonOddCore u N := ⟨canonOddCore u N / 2, by omega⟩
    rcases h2m with ⟨q, hq⟩
    have hdvd_succ : 2 ^ (multiplicity 2 (u N + 1) + 1) ∣ u N + 1 := by
      refine ⟨q, ?_⟩
      calc u N + 1 = 2 ^ (canonClimbLen u N + 1) * canonOddCore u N := hmul.symm
        _ = 2 ^ (multiplicity 2 (u N + 1)) * (2 * q) := by rw [hvk, hpad_eq, hq]
        _ = 2 ^ (multiplicity 2 (u N + 1) + 1) * q := by rw [pow_succ]; ring
    have hle := (multiplicity_dvd_iff_le hnz).mp hdvd_succ
    omega
  exact ⟨hmul.symm, hm0_pos, hm0_odd⟩

private lemma canon_climb_step_invariant {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) :
    ∀ j : ℕ, j ≤ canonClimbLen u N →
      u (N + j) + 1 = 2 ^ (canonClimbLen u N + 1 - j) * 3 ^ j * canonOddCore u N ∧
      (j < canonClimbLen u N → syrExp u hu (N + j) = 1) := by
  intro j
  induction j with
  | zero =>
      intro _
      obtain ⟨hsp, _, hm_odd⟩ := canonClimbLen_spec hu N
      refine ⟨by simpa using hsp, fun hlt => ?_⟩
      have hK_ge1 : 1 ≤ canonClimbLen u N := hlt
      have he_pow : 2 ^ (canonClimbLen u N + 1) = 4 * 2 ^ (canonClimbLen u N - 1) := by
        rw [show canonClimbLen u N + 1 = 2 + (canonClimbLen u N - 1) by omega, pow_add]
        norm_num
      have h3u1 : 3 * u N + 1 = 2 * (2 ^ canonClimbLen u N * 3 * canonOddCore u N - 1) := by
        have hp1 : 1 ≤ 2 ^ canonClimbLen u N := Nat.one_le_pow _ 2 (by decide)
        have hm1 : 1 ≤ canonOddCore u N := (canonClimbLen_spec hu N).2.1
        have hp_mul : 1 ≤ 2 ^ canonClimbLen u N * 3 * canonOddCore u N := by nlinarith
        have h2p : 2 ^ (canonClimbLen u N + 1) = 2 * 2 ^ canonClimbLen u N := by rw [pow_succ']
        have hsp' : 3 * (u N + 1) = 2 * (2 ^ canonClimbLen u N * 3 * canonOddCore u N) := by
          calc 3 * (u N + 1) = 3 * (2 ^ (canonClimbLen u N + 1) * canonOddCore u N) := by rw [hsp]
            _ = 3 * (2 * 2 ^ canonClimbLen u N * canonOddCore u N) := by rw [h2p]
            _ = 2 * (2 ^ canonClimbLen u N * 3 * canonOddCore u N) := by ring
        omega
      have h2K_ev : (2 ^ canonClimbLen u N * 3 * canonOddCore u N) % 2 = 0 := by
        have h2 : 2 ∣ 2 ^ canonClimbLen u N := dvd_pow_self 2 (by omega)
        have h2' : 2 ∣ 2 ^ canonClimbLen u N * 3 * canonOddCore u N :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 3) _
        omega
      have hrhs_odd : (2 ^ canonClimbLen u N * 3 * canonOddCore u N - 1) % 2 = 1 := by omega
      have hstep := (syrExp_spec hu (N + 0)).2
      rw [Nat.add_zero, h3u1] at hstep
      have hstep' : 2 ^ syrExp u hu N * u (N + 1) =
          2 ^ 1 * (2 ^ canonClimbLen u N * 3 * canonOddCore u N - 1) := by
        simpa [pow_one] using hstep
      exact (czv_two_pow_mul_odd_eq (hu.1 (N + 1)).2 hrhs_odd hstep').1
  | succ j ih =>
      intro hj_le
      obtain ⟨ih_eq, ih_exp⟩ := ih (by omega)
      have hj_lt : j < canonClimbLen u N := by omega
      have hexp_j : syrExp u hu (N + j) = 1 := ih_exp hj_lt
      have hspec := (syrExp_spec hu (N + j)).2
      rw [hexp_j, pow_one] at hspec
      have hmul_j : u (N + (j + 1)) + 1 =
          2 ^ (canonClimbLen u N + 1 - (j + 1)) * 3 ^ (j + 1) * canonOddCore u N := by
        have he_ge1 : 1 ≤ canonClimbLen u N - j := by omega
        have hpow_eq : 2 ^ (canonClimbLen u N + 1 - j) = 2 * 2 ^ (canonClimbLen u N + 1 - (j + 1)) := by
          rw [show canonClimbLen u N + 1 - j = 1 + (canonClimbLen u N + 1 - (j + 1)) by omega,
            pow_add, pow_one]
        rw [hpow_eq] at ih_eq
        have hmul2 : 2 * (u (N + (j + 1)) + 1) =
            2 * (2 ^ (canonClimbLen u N + 1 - (j + 1)) * 3 ^ (j + 1) * canonOddCore u N) := by
          have h3p : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ']
          rw [h3p]
          have hnj : N + (j + 1) = N + j + 1 := by omega
          rw [hnj]
          linarith [hspec, ih_eq]
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul2
      refine ⟨hmul_j, fun hj1_lt => ?_⟩
      have he_ge1 : 1 ≤ canonClimbLen u N - (j + 1) := by omega
      have hpow_split : 2 ^ (canonClimbLen u N + 1 - (j + 1)) =
          2 * 2 ^ (canonClimbLen u N - (j + 1)) := by
        rw [show canonClimbLen u N + 1 - (j + 1) = 1 + (canonClimbLen u N - (j + 1)) by omega,
          pow_add, pow_one]
      have hm1 : 1 ≤ canonOddCore u N := (canonClimbLen_spec hu N).2.1
      have hp1 : 1 ≤ 2 ^ (canonClimbLen u N - (j + 1)) := Nat.one_le_pow _ 2 (by decide)
      have h3p : 1 ≤ 3 ^ (j + 2) := Nat.one_le_pow _ 3 (by decide)
      have hge1_mid : 1 ≤ 2 ^ (canonClimbLen u N - (j + 1)) * 3 ^ (j + 2) * canonOddCore u N :=
        Nat.mul_pos (Nat.mul_pos hp1 h3p) hm1
      have h3u1 : 3 * u (N + (j + 1)) + 1 =
          2 ^ 1 * (2 ^ (canonClimbLen u N - (j + 1)) * 3 ^ (j + 2) * canonOddCore u N - 1) := by
        rw [hpow_split] at hmul_j
        have h3p2 : 3 ^ (j + 2) = 3 * 3 ^ (j + 1) := by rw [pow_succ']
        have hmul_j3 :
            3 * (u (N + (j + 1)) + 1) =
              2 * (2 ^ (canonClimbLen u N - (j + 1)) * 3 ^ (j + 2) * canonOddCore u N) := by
          rw [hmul_j, h3p2]; ring
        rw [pow_one]; omega
      have h2_ev : (2 ^ (canonClimbLen u N - (j + 1)) * 3 ^ (j + 2) * canonOddCore u N) % 2 = 0 := by
        have h2 : 2 ∣ 2 ^ (canonClimbLen u N - (j + 1)) := dvd_pow_self 2 (by omega)
        have h2' : 2 ∣ 2 ^ (canonClimbLen u N - (j + 1)) * 3 ^ (j + 2) * canonOddCore u N :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
        omega
      have hrhs_odd : (2 ^ (canonClimbLen u N - (j + 1)) * 3 ^ (j + 2) * canonOddCore u N - 1) % 2 = 1 := by
        omega
      have hspec2 := (syrExp_spec hu (N + (j + 1))).2
      rw [h3u1] at hspec2
      exact (czv_two_pow_mul_odd_eq (hu.1 (N + (j + 1) + 1)).2 hrhs_odd hspec2).1

/-- **Canonical Zero-Climb-Inclusive `1`-Valley Decomposition (`0` Premises, All `K₁, K₂ ≥ 0`):**
At **every** step `N : ℕ` (with zero climb preconditions, covering consecutive valleys `K₁ = 0` and
`K₂ = 0`), `u` climbs `K₁ := canonClimbLen u N` steps (`a = 1`), hits an **automatic** strict
valley `a := syrExp u hu (N + K₁) ≥ 2`, and satisfies
`3^{K₁ + 1} m₀ + (2^{a - 1} - 1) = 2^{a + K₂} m₁`. -/
theorem canonical_zero_climb_valley_identity {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (N : ℕ) :
    let K₁ := canonClimbLen u N
    let K₂ := canonClimbLen u (canonNextStep u N)
    let m₀ := canonOddCore u N
    let m₁ := canonOddCore u (canonNextStep u N)
    let a := syrExp u hu (N + K₁)
    (∀ j : ℕ, j < K₁ → syrExp u hu (N + j) = 1) ∧
    2 ≤ a ∧
    u (N + K₁) + 1 = 2 * 3 ^ K₁ * m₀ ∧
    3 ^ (K₁ + 1) * m₀ + (2 ^ (a - 1) - 1) = 2 ^ (a + K₂) * m₁ ∧
    1 ≤ m₀ ∧ m₀ % 2 = 1 ∧ 1 ≤ m₁ ∧ m₁ % 2 = 1 ∧
    1 ≤ 2 ^ (a - 1) - 1 ∧ (2 ^ (a - 1) - 1) % 2 = 1 := by
  intro K₁ K₂ m₀ m₁ a
  have hsp0 := canonClimbLen_spec hu N
  have hsp1 := canonClimbLen_spec hu (canonNextStep u N)
  have hinv := canon_climb_step_invariant hu N
  have hclimb : ∀ j : ℕ, j < K₁ → syrExp u hu (N + j) = 1 := fun j hj =>
    (hinv j hj.le).2 hj
  have hK1_eq : u (N + K₁) + 1 = 2 * 3 ^ K₁ * m₀ := by
    have h := (hinv K₁ le_rfl).1
    have hexp1 : K₁ + 1 - K₁ = 1 := by omega
    dsimp [K₁, m₀] at h ⊢
    rw [hexp1] at h
    simpa [pow_one] using h
  have ha2 : 2 ≤ a := by
    have hstep := (syrExp_spec hu (N + K₁)).2
    have h3u1 : 3 * u (N + K₁) + 1 = 2 * (3 ^ (K₁ + 1) * m₀ - 1) := by
      have hm1 : 1 ≤ 3 ^ (K₁ + 1) * m₀ := Nat.mul_pos (Nat.pow_pos (by decide)) hsp0.2.1
      have h3p : 3 ^ (K₁ + 1) = 3 * 3 ^ K₁ := by rw [pow_succ']
      have hm3u : 3 * (u (N + K₁) + 1) = 2 * (3 ^ (K₁ + 1) * m₀) := by
        rw [hK1_eq, h3p]; ring
      omega
    have h3m_odd : (3 ^ (K₁ + 1) * m₀) % 2 = 1 := by
      rw [Nat.mul_mod, czv_three_pow_odd, hsp0.2.2]
    have hdiv2 : 2 ∣ (3 ^ (K₁ + 1) * m₀ - 1) := by omega
    rcases hdiv2 with ⟨q, hq⟩
    have hdiv4 : 4 ∣ 2 ^ a * u (N + K₁ + 1) := by
      refine ⟨q, ?_⟩
      change 2 ^ a * u (N + K₁ + 1) = 3 * u (N + K₁) + 1 at hstep
      rw [hstep, h3u1, hq]; ring
    by_contra ha_lt
    have ha1 : a = 1 := by
      have ha_pos := (syrExp_spec hu (N + K₁)).1
      omega
    rw [ha1, pow_one] at hdiv4
    have hu_odd := (hu.1 (N + K₁ + 1)).2
    rcases hdiv4 with ⟨t, ht⟩
    omega
  have htc := (tandem_climb_exact_diophantine_cancellation_and_effective_abc_repulsion).1
    hu N K₁ K₂ m₀ m₁ hsp0.1 hclimb ha2 hsp1.1
  exact ⟨hclimb, ha2, htc.1, htc.2.1, htc.2.2.1, htc.2.2.2.1, htc.2.2.2.2.1, hsp1.2.2,
    htc.2.2.2.2.2.1, htc.2.2.2.2.2.2⟩

/-! ## 2. `DE-0153` `2`-Valley Mixed-Base Drift Barrier (`0` Premises) -/

/-- Eliminated mixed-base `2`-valley middle drift
`3^{K₂ + 1} (2^{a₁ - 1} - 1) + 2^{a₁ + K₂} (2^{a₂ - 1} - 1)`. -/
def twoValleyMixedDrift (K₂ a₁ a₂ : ℕ) : ℕ :=
  3 ^ (K₂ + 1) * (2 ^ (a₁ - 1) - 1) + 2 ^ (a₁ + K₂) * (2 ^ (a₂ - 1) - 1)

/-- **`DE-0153` `2`-Valley Eliminated Identity & Coprimality / Exponential Drift Barrier (`0` Premises):**
1. Eliminating `m₁` across two consecutive canonical episodes yields
   `3^{K₁ + K₂ + 2} m₀ + twoValleyMixedDrift K₂ a₁ a₂ = 2^{a₁ + a₂ + K₂ + K₃} m₂`.
2. Whenever `2 ≤ a₁` and `2 ≤ a₂`, `twoValleyMixedDrift K₂ a₁ a₂ % 2 = 1` and grows exponentially
   (`3^{K₂ + 1} < twoValleyMixedDrift K₂ a₁ a₂`).
3. Whenever `(2^{a₂ - 1} - 1) % 3 ≠ 0`, `Nat.Coprime (twoValleyMixedDrift K₂ a₁ a₂) 6`,
   destroying `{2, 3}`-exponent radical collapse across additive `2`-valley elimination. -/
theorem de0153_two_valley_eliminated_drift_and_coprime_barrier
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) :
    let N₁ := canonNextStep u N
    let N₂ := canonNextStep u N₁
    let K₁ := canonClimbLen u N
    let K₂ := canonClimbLen u N₁
    let K₃ := canonClimbLen u N₂
    let m₀ := canonOddCore u N
    let m₂ := canonOddCore u N₂
    let a₁ := syrExp u hu (N + K₁)
    let a₂ := syrExp u hu (N₁ + K₂)
    3 ^ (K₁ + K₂ + 2) * m₀ + twoValleyMixedDrift K₂ a₁ a₂ = 2 ^ (a₁ + a₂ + K₂ + K₃) * m₂ ∧
    twoValleyMixedDrift K₂ a₁ a₂ % 2 = 1 ∧
    3 ^ (K₂ + 1) < twoValleyMixedDrift K₂ a₁ a₂ ∧
    ((2 ^ (a₂ - 1) - 1) % 3 ≠ 0 → Nat.Coprime (twoValleyMixedDrift K₂ a₁ a₂) 6) := by
  intro N₁ N₂ K₁ K₂ K₃ m₀ m₂ a₁ a₂
  have h1 := canonical_zero_climb_valley_identity hu N
  have h2 := canonical_zero_climb_valley_identity hu N₁
  have ha1 : 2 ≤ a₁ := h1.2.1
  have ha2 : 2 ≤ a₂ := h2.2.1
  have heq1 : 3 ^ (K₁ + 1) * canonOddCore u N + (2 ^ (a₁ - 1) - 1) =
      2 ^ (a₁ + K₂) * canonOddCore u N₁ := h1.2.2.2.1
  have heq2 : 3 ^ (K₂ + 1) * canonOddCore u N₁ + (2 ^ (a₂ - 1) - 1) =
      2 ^ (a₂ + K₃) * canonOddCore u N₂ := h2.2.2.2.1
  have helim : 3 ^ (K₁ + K₂ + 2) * m₀ + twoValleyMixedDrift K₂ a₁ a₂ =
      2 ^ (a₁ + a₂ + K₂ + K₃) * m₂ := by
    have hmul1 : 3 ^ (K₂ + 1) * (3 ^ (K₁ + 1) * m₀ + (2 ^ (a₁ - 1) - 1)) =
        3 ^ (K₂ + 1) * (2 ^ (a₁ + K₂) * canonOddCore u N₁) := congrArg (3 ^ (K₂ + 1) * ·) heq1
    have hmul2 : 2 ^ (a₁ + K₂) * (3 ^ (K₂ + 1) * canonOddCore u N₁ + (2 ^ (a₂ - 1) - 1)) =
        2 ^ (a₁ + K₂) * (2 ^ (a₂ + K₃) * m₂) := congrArg (2 ^ (a₁ + K₂) * ·) heq2
    have h3p : 3 ^ (K₂ + 1) * (3 ^ (K₁ + 1) * m₀) = 3 ^ (K₁ + K₂ + 2) * m₀ := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    have h2p : 2 ^ (a₁ + K₂) * (2 ^ (a₂ + K₃) * m₂) = 2 ^ (a₁ + a₂ + K₂ + K₃) * m₂ := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    unfold twoValleyMixedDrift
    linarith [hmul1, hmul2, h3p, h2p]
  have h2a1_ev : 2 ^ (a₁ + K₂) % 2 = 0 := by
    have : 2 ∣ 2 ^ (a₁ + K₂) := dvd_pow_self 2 (by omega)
    omega
  have hB1_odd : (2 ^ (a₁ - 1) - 1) % 2 = 1 := h1.2.2.2.2.2.2.2.2.2
  have hB2_odd : (2 ^ (a₂ - 1) - 1) % 2 = 1 := h2.2.2.2.2.2.2.2.2.2
  have hdrift_odd : twoValleyMixedDrift K₂ a₁ a₂ % 2 = 1 := by
    unfold twoValleyMixedDrift
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod (2 ^ (a₁ + K₂)), czv_three_pow_odd, hB1_odd,
      h2a1_ev, zero_mul, Nat.zero_mod]
  have hB1_pos : 1 ≤ 2 ^ (a₁ - 1) - 1 := h1.2.2.2.2.2.2.2.2.1
  have hB2_pos : 1 ≤ 2 ^ (a₂ - 1) - 1 := h2.2.2.2.2.2.2.2.2.1
  have h2p_pos : 1 ≤ 2 ^ (a₁ + K₂) := Nat.one_le_pow _ 2 (by decide)
  have hgt : 3 ^ (K₂ + 1) < twoValleyMixedDrift K₂ a₁ a₂ := by
    unfold twoValleyMixedDrift
    have hm1 : 3 ^ (K₂ + 1) ≤ 3 ^ (K₂ + 1) * (2 ^ (a₁ - 1) - 1) :=
      Nat.le_mul_of_pos_right _ hB1_pos
    have hm2 : 1 ≤ 2 ^ (a₁ + K₂) * (2 ^ (a₂ - 1) - 1) := Nat.mul_pos h2p_pos hB2_pos
    omega
  refine ⟨helim, hdrift_odd, hgt, fun hmod3 => ?_⟩
  have hnot2 : ¬ (2 ∣ twoValleyMixedDrift K₂ a₁ a₂) := by omega
  have hnot3 : ¬ (3 ∣ twoValleyMixedDrift K₂ a₁ a₂) := by
    intro h3
    have h3_pow : 3 ∣ 3 ^ (K₂ + 1) := dvd_pow_self 3 (by omega)
    have h3_first : 3 ∣ 3 ^ (K₂ + 1) * (2 ^ (a₁ - 1) - 1) := dvd_mul_of_dvd_left h3_pow _
    have h3_second : 3 ∣ 2 ^ (a₁ + K₂) * (2 ^ (a₂ - 1) - 1) := by
      unfold twoValleyMixedDrift at h3
      exact (Nat.dvd_add_right h3_first).mp h3
    have hcop23 : Nat.Coprime 3 (2 ^ (a₁ + K₂)) :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (fun hd => by
        have hp : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hd
        omega)
    have h3_b2 : 3 ∣ 2 ^ (a₂ - 1) - 1 := hcop23.dvd_of_dvd_mul_left h3_second
    omega
  have hcop2 : Nat.Coprime (twoValleyMixedDrift K₂ a₁ a₂) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm
  have hcop3 : Nat.Coprime (twoValleyMixedDrift K₂ a₁ a₂) 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnot3).symm
  simpa [show (6 : ℕ) = 2 * 3 by norm_num] using hcop2.mul_right hcop3

/-! ## 3. Multiplicative Multi-Episode `EffectiveABC` Valley-Chain Bound -/

private lemma czv_one_episode_abc_uniform {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {ε K_ε : ℝ} (hε : 0 < ε) (hKε : 0 < K_ε)
    (hbound : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c → a.Coprime b →
      (c : ℝ) ≤ K_ε * (radNat (a * b * c) : ℝ) ^ (1 + ε))
    (N : ℕ) :
    let K₁ := canonClimbLen u N
    let K₂ := canonClimbLen u (canonNextStep u N)
    let m₀ := canonOddCore u N
    let m₁ := canonOddCore u (canonNextStep u N)
    let a := syrExp u hu (N + K₁)
    (2 : ℝ) ^ (a + K₂) ≤
      K_ε * ((6 * (radNat m₀ : ℝ) * (radNat (2 ^ (a - 1) - 1) : ℝ)) ^ (1 + ε)) *
        ((m₁ : ℝ) ^ ε) := by
  intro K₁ K₂ m₀ m₁ a
  have hc := canonical_zero_climb_valley_identity hu N
  have hcancel : 3 ^ (K₁ + 1) * m₀ + (2 ^ (a - 1) - 1) = 2 ^ (a + K₂) * m₁ := hc.2.2.2.1
  have hm₀1 : 1 ≤ m₀ := hc.2.2.2.2.1
  have hm₁1 : 1 ≤ m₁ := hc.2.2.2.2.2.2.1
  have hB1 : 1 ≤ 2 ^ (a - 1) - 1 := hc.2.2.2.2.2.2.2.2.1
  have hB_odd : (2 ^ (a - 1) - 1) % 2 = 1 := hc.2.2.2.2.2.2.2.2.2
  let A := 3 ^ (K₁ + 1) * m₀
  let B := 2 ^ (a - 1) - 1
  let C_rhs := 2 ^ (a + K₂) * m₁
  have hraw : A + B = C_rhs := hcancel
  have hA1 : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by decide)) hm₀1
  let g := Nat.gcd A B
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left B hA1
  have hga : g ∣ A := Nat.gcd_dvd_left A B
  have hgb : g ∣ B := Nat.gcd_dvd_right A B
  have hgc : g ∣ C_rhs := hraw ▸ dvd_add hga hgb
  have hg_odd : ¬ (2 ∣ g) := fun h2 => by
    have hBeven : B % 2 = 0 := Nat.mod_eq_zero_of_dvd (h2.trans hgb)
    change B % 2 = 1 at hB_odd
    omega
  have hgcop2 : Nat.Coprime g (2 ^ (a + K₂)) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hg_odd |>.symm.pow_right (a + K₂)
  have hgm₁ : g ∣ m₁ := hgcop2.dvd_of_dvd_mul_left hgc
  let a' := A / g
  let b' := B / g
  let m₁' := m₁ / g
  let c' := 2 ^ (a + K₂) * m₁'
  have ha'_eq : g * a' = A := Nat.mul_div_cancel' hga
  have hb'_eq : g * b' = B := Nat.mul_div_cancel' hgb
  have hm₁'_eq : g * m₁' = m₁ := Nat.mul_div_cancel' hgm₁
  have hc'_eq : g * c' = C_rhs := by
    calc g * c' = 2 ^ (a + K₂) * (g * m₁') := by dsimp [c']; ring
      _ = 2 ^ (a + K₂) * m₁ := by rw [hm₁'_eq]
  have ha'1 : 1 ≤ a' := Nat.div_pos (Nat.gcd_le_left B hA1) hg1
  have hb'1 : 1 ≤ b' := Nat.div_pos (Nat.gcd_le_right A hB1) hg1
  have hm₁'1 : 1 ≤ m₁' := Nat.div_pos (Nat.le_of_dvd hm₁1 hgm₁) hg1
  have hm₁'_le : m₁' ≤ m₁ := Nat.div_le_self m₁ g
  have hsum' : a' + b' = c' := by
    have : g * (a' + b') = g * c' := by rw [mul_add, ha'_eq, hb'_eq, hc'_eq, hraw]
    exact Nat.eq_of_mul_eq_mul_left hg1 this
  have hcop' : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hg1
  have habc_bd := hbound a' b' c' ha'1 hb'1 hsum' hcop'
  have hrad_le : radNat (a' * b' * c') ≤ 6 * radNat m₀ * radNat B * m₁' := by
    have ha'd : a' ∣ A := ⟨g, by rw [mul_comm]; exact ha'_eq.symm⟩
    have hb'd : b' ∣ B := ⟨g, by rw [mul_comm]; exact hb'_eq.symm⟩
    have hprod : a' * b' * c' ∣ (3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * m₀ * B * m₁' := by
      have h1 : a' * b' * c' ∣ A * B * c' := mul_dvd_mul (mul_dvd_mul ha'd hb'd) dvd_rfl
      have hre : A * B * c' = (3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * m₀ * B * m₁' := by
        dsimp [A, c']; ring
      rwa [hre] at h1
    have hnz : (3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * m₀ * B * m₁' ≠ 0 := by positivity
    calc radNat (a' * b' * c')
        ≤ radNat ((3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * m₀ * B * m₁') :=
          radNat_mono_of_dvd_local hnz hprod
      _ ≤ radNat ((3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * m₀ * B) * radNat m₁' :=
          radNat_mul_le_local _ _
      _ ≤ (radNat ((3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * m₀) * radNat B) * m₁' :=
          Nat.mul_le_mul (radNat_mul_le_local _ _) (radNat_le_self_local hm₁'1)
      _ ≤ ((radNat (3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * radNat m₀) * radNat B) * m₁' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (radNat_mul_le_local _ _))
      _ ≤ ((6 * radNat m₀) * radNat B) * m₁' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (radNat_two_three_pow_le (K₁ + 1) (a + K₂))))
  have hrad_r : (radNat (a' * b' * c') : ℝ) ≤
      (6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) * (m₁' : ℝ) := by
    exact_mod_cast hrad_le
  have hexp_pos : (0 : ℝ) ≤ 1 + ε := by linarith
  have hm₁'_posR : (0 : ℝ) < (m₁' : ℝ) := by exact_mod_cast hm₁'1
  have hm₁_rpow : (m₁' : ℝ) ^ (1 + ε) = (m₁' : ℝ) * (m₁' : ℝ) ^ ε := by
    rw [Real.rpow_add hm₁'_posR, Real.rpow_one]
  have hrad_pow :
      (radNat (a' * b' * c') : ℝ) ^ (1 + ε) ≤
        ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * ((m₁' : ℝ) * (m₁' : ℝ) ^ ε) := by
    calc (radNat (a' * b' * c') : ℝ) ^ (1 + ε)
        ≤ ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) * (m₁' : ℝ)) ^ (1 + ε) :=
          Real.rpow_le_rpow (by positivity) hrad_r hexp_pos
      _ = ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * (m₁' : ℝ) ^ (1 + ε) :=
          Real.mul_rpow (by positivity) hm₁'_posR.le
      _ = ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * ((m₁' : ℝ) * (m₁' : ℝ) ^ ε) := by
          rw [hm₁_rpow]
  have hc'_r : (c' : ℝ) = (2 : ℝ) ^ (a + K₂) * (m₁' : ℝ) := by
    dsimp [c']; push_cast; rfl
  have hmain_mul :
      (2 : ℝ) ^ (a + K₂) * (m₁' : ℝ) ≤
        (K_ε * ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * (m₁' : ℝ) ^ ε) * (m₁' : ℝ) := by
    calc (2 : ℝ) ^ (a + K₂) * (m₁' : ℝ) = (c' : ℝ) := hc'_r.symm
      _ ≤ K_ε * (radNat (a' * b' * c') : ℝ) ^ (1 + ε) := habc_bd
      _ ≤ K_ε * (((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * ((m₁' : ℝ) * (m₁' : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left hrad_pow hKε.le
      _ = (K_ε * ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * (m₁' : ℝ) ^ ε) * (m₁' : ℝ) := by
          ring
  have hcanc := le_of_mul_le_mul_right hmain_mul hm₁'_posR
  have hm₁_eps : (m₁' : ℝ) ^ ε ≤ (m₁ : ℝ) ^ ε :=
    Real.rpow_le_rpow hm₁'_posR.le (by exact_mod_cast hm₁'_le) hε.le
  calc (2 : ℝ) ^ (a + K₂)
      ≤ K_ε * ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * (m₁' : ℝ) ^ ε := hcanc
    _ ≤ K_ε * ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * (m₁ : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hm₁_eps (by positivity)

/-- **Multiplicative `r`-Episode `EffectiveABC` Valley-Chain Bound (`K₁, K₂ ≥ 0` Unrestricted):**
Avoids `DE-0153` by chaining canonical episodes multiplicatively across `r` steps with a
single universal `EffectiveABC` constant `K_ε`. -/
theorem multivalley_effective_abc_chain (habc : EffectiveABCHypothesis)
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {ε : ℝ} (hε : 0 < ε) :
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
        ((6 * (radNat m_j : ℝ) * (radNat (2 ^ (a_j - 1) - 1) : ℝ)) ^ (1 + ε)) * ((m_nxt : ℝ) ^ ε) := by
  obtain ⟨K_ε, hKε, hbound⟩ := habc ε hε
  refine ⟨K_ε, hKε, fun N r => ?_⟩
  have heach : ∀ j ∈ Finset.range r,
      (let N_j := iterCanonEpisode u j N
       let K_j := canonClimbLen u N_j
       let K_nxt := canonClimbLen u (canonNextStep u N_j)
       let a_j := syrExp u hu (N_j + K_j)
       (2 : ℝ) ^ (a_j + K_nxt)) ≤
      (let N_j := iterCanonEpisode u j N
       let K_j := canonClimbLen u N_j
       let a_j := syrExp u hu (N_j + K_j)
       let m_j := canonOddCore u N_j
       let m_nxt := canonOddCore u (canonNextStep u N_j)
       K_ε * (((6 * (radNat m_j : ℝ) * (radNat (2 ^ (a_j - 1) - 1) : ℝ)) ^ (1 + ε)) *
         ((m_nxt : ℝ) ^ ε))) := fun j _ => by
    simpa [mul_assoc] using czv_one_episode_abc_uniform hu hε hKε hbound (iterCanonEpisode u j N)
  have hprod :
      (∏ j ∈ Finset.range r,
        let N_j := iterCanonEpisode u j N
        let K_j := canonClimbLen u N_j
        let K_nxt := canonClimbLen u (canonNextStep u N_j)
        let a_j := syrExp u hu (N_j + K_j)
        (2 : ℝ) ^ (a_j + K_nxt)) ≤
      ∏ j ∈ Finset.range r,
        (let N_j := iterCanonEpisode u j N
         let K_j := canonClimbLen u N_j
         let a_j := syrExp u hu (N_j + K_j)
         let m_j := canonOddCore u N_j
         let m_nxt := canonOddCore u (canonNextStep u N_j)
         K_ε * (((6 * (radNat m_j : ℝ) * (radNat (2 ^ (a_j - 1) - 1) : ℝ)) ^ (1 + ε)) *
           ((m_nxt : ℝ) ^ ε))) :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity) heach
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
  exact hprod

/-- **Principal Declaration `#459`:**
Canonical zero-climb-inclusive `1`-valley decomposition (`0` premises, covering consecutive valleys
`K₁ = 0` and `K₂ = 0`), `DE-0153` `2`-valley eliminated mixed-base drift explosion & coprimality
barrier (`Nat.Coprime drift 6`), and multiplicative `r`-episode `EffectiveABC` valley-chain bound. -/
theorem canonical_zero_climb_valley_decomposition_de0153_and_multivalley_abc_chain :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
      let K₁ := canonClimbLen u N
      let K₂ := canonClimbLen u (canonNextStep u N)
      let m₀ := canonOddCore u N
      let m₁ := canonOddCore u (canonNextStep u N)
      let a := syrExp u hu (N + K₁)
      (∀ j : ℕ, j < K₁ → syrExp u hu (N + j) = 1) ∧
      2 ≤ a ∧
      3 ^ (K₁ + 1) * m₀ + (2 ^ (a - 1) - 1) = 2 ^ (a + K₂) * m₁ ∧
      1 ≤ m₀ ∧ m₀ % 2 = 1 ∧ 1 ≤ m₁ ∧ m₁ % 2 = 1) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
      let N₁ := canonNextStep u N
      let N₂ := canonNextStep u N₁
      let K₁ := canonClimbLen u N
      let K₂ := canonClimbLen u N₁
      let K₃ := canonClimbLen u N₂
      let m₀ := canonOddCore u N
      let m₂ := canonOddCore u N₂
      let a₁ := syrExp u hu (N + K₁)
      let a₂ := syrExp u hu (N₁ + K₂)
      3 ^ (K₁ + K₂ + 2) * m₀ + twoValleyMixedDrift K₂ a₁ a₂ = 2 ^ (a₁ + a₂ + K₂ + K₃) * m₂ ∧
      twoValleyMixedDrift K₂ a₁ a₂ % 2 = 1 ∧
      3 ^ (K₂ + 1) < twoValleyMixedDrift K₂ a₁ a₂ ∧
      ((2 ^ (a₂ - 1) - 1) % 3 ≠ 0 → Nat.Coprime (twoValleyMixedDrift K₂ a₁ a₂) 6)) ∧
    (EffectiveABCHypothesis → ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
      {ε : ℝ}, 0 < ε → ∃ K_ε : ℝ, 0 < K_ε ∧ ∀ (N r : ℕ),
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
          ((6 * (radNat m_j : ℝ) * (radNat (2 ^ (a_j - 1) - 1) : ℝ)) ^ (1 + ε)) * ((m_nxt : ℝ) ^ ε)) :=
  ⟨fun {_u} hu N =>
    let h := canonical_zero_climb_valley_identity hu N
    ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩,
   fun {_u} hu N => de0153_two_valley_eliminated_drift_and_coprime_barrier hu N,
   fun habc {_u} hu {_ε} hε => multivalley_effective_abc_chain habc hu hε⟩

end CollatzAnalytic.CanonicalZeroClimbValleyDecompositionAndMultiValleyABCCore

-- APAF Bioinformatics | CanonicalZeroClimbValleyDecompositionAndMultiValleyABCCore.lean | Approved | 2026-12-16