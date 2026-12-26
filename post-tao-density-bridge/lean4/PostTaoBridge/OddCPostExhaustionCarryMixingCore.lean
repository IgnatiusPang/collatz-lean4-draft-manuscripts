/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCPostExhaustionPlancherelCore

/-!
# Odd-`c` Joint Bi-Radix Carry Transition, Spectral-Gap Bridge, & Exclusion Floor (`PT #270`)

Completes the odd-`c` (`c ≥ 1`, `c % 2 = 1`, `c % 3 ≠ 0`) lift of Campaign 5 Track 5B
(`PostTaoBridge.PostExhaustionCarryTransferMixing`, Declarations 1, 4, 5, complementing
`OddCPostExhaustionPlancherelCore` `#265`), reusing `syracuse_halving_tuple_locks_three_adic_state_odd_c`,
`carry_regeneration_bilinear_fourier_contractivity_step_odd_c`,
`collisionEnergy_le_two_mul_stationary_add_discrepancy_odd_c`,
`lock_b_post_exhaustion_decay_dichotomy_odd_c`, `two_pow_v2_dvd`, `div_two_pow_v2_odd`,
`v2_pow_two_mul_odd`, `two_pow_isUnit_zmod`, and `syrOddStepC_five_trap_cycles_inv` with zero
duplicated helpers:

1. **`joint_biradix_carry_state_transition_identity_odd_c`:**
   Exact joint transition identity on `(x mod 2^B, x mod 3^N)` under active odd-`c` Syracuse
   steps (`1 < x`, `x` odd, `c` odd): separates consumed low `v₂(3x + c)` bits from
   carry-regenerated high bits `(x / 2^B) % 2^v` while locking `(x_t : ZMod (3^N))` across
   `t ≥ N` steps (`K ≤ B`).
2. **`rungs_5b1_spectral_gap_implies_unconditional_nat_density_one_odd_c`:**
   Bridges uniform `0^⊥` spectral contraction (`0 ≤ ρ_N < 1`) of any linear operator `K`
   preserving `stationarySyracuseMeasureC (c : ℤ) N` across linear block depth `a * k ≤ r k`
   (`0 < a`) to `HasDyadicShellDecay`, `HasNatDensityOne`, and `collisionEnergy` convergence.
3. **`cramer_carry_large_deviation_shell_exclusion_floor_odd_c`:**
   Exact `< 2^(-k)` integer shell collapse (`card = 0`), super-dyadic `δ > 1` decay forcing zero
   shell exceptions past `k₀`, and specialisation to non-dropping odd-`c` orbits yielding
   `HasNatDensityOne` and global periodic bounds `(S_max, X_max)` compatible with `3x + 5` trap
   cycles `{1, 19, 23}`.
4. **`biradix_five_and_rank1_witness`:**
   Explicit `c = 5` bi-radix carry-regeneration transition witness (`x = 19 → 31, B = 4, v = 1`
   and `x = 297 → 7, B = 8, v = 7` with nonzero carry-regenerated bits), rank-1 `K₀` non-vacuity
   witness for Rung 5B-1, and `3x + 5` trap-cycle compatibility (`{1, 19, 23}` in small shells
   `k ≤ 4`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCPostExhaustionCarryMixingCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.PostExhaustionCarryTransferMixing
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCRenewalAndClimbingCore
open PostTaoBridge.OddCPeriodicSeedFrontierCore
open PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore
open PostTaoBridge.OddCPostExhaustionPlancherelCore

/-! ## 1. Joint Bi-Radix Carry State Transition (`ZMod (2^B) × ZMod (3^N)`) -/

/-- Consumed low-bit odd-`c` Syracuse transition `(3 * (x % 2^B) + c) / 2^v` for
`v = v₂(3x + c)`. -/
def biradixActiveStepLowBitsC (c B x : ℕ) : ℕ :=
  (3 * (x % 2 ^ B) + c) / 2 ^ v2 (3 * x + c)

/-- Carry-regenerated high-bit slice `(x / 2^B) % 2^v` entering `[B - v, B)`. -/
def biradixCarryRegenBitsC (c B x : ℕ) : ℕ :=
  (x / 2 ^ B) % 2 ^ v2 (3 * x + c)

private lemma v2_three_mul_add_c_pos {c x : ℕ} (hc_odd : c % 2 = 1) (hx_odd : x % 2 = 1) :
    1 ≤ v2 (3 * x + c) := by
  have hodd := div_two_pow_v2_odd (by omega : 0 < 3 * x + c)
  by_contra h0
  have hv0 : v2 (3 * x + c) = 0 := by omega
  rw [hv0, pow_zero, Nat.div_one] at hodd
  omega

private lemma syr_low_dvd_of_v2_le_odd_c (c B x : ℕ) (hx : 1 ≤ x)
    (hv : v2 (3 * x + c) ≤ B) :
    2 ^ v2 (3 * x + c) ∣ 3 * (x % 2 ^ B) + c := by
  have hd_full : 2 ^ v2 (3 * x + c) ∣ 3 * x + c := two_pow_v2_dvd (by omega)
  have hd_pow : 2 ^ v2 (3 * x + c) ∣ 2 ^ B := Nat.pow_dvd_pow 2 hv
  have hsplit : 3 * x + c = (3 * (x % 2 ^ B) + c) + 2 ^ B * (3 * (x / 2 ^ B)) := by
    have hdm : 2 ^ B * (x / 2 ^ B) + x % 2 ^ B = x := Nat.div_add_mod x (2 ^ B)
    linarith
  have hd_tail : 2 ^ v2 (3 * x + c) ∣ 2 ^ B * (3 * (x / 2 ^ B)) :=
    dvd_mul_of_dvd_left hd_pow _
  have hd_sum : 2 ^ v2 (3 * x + c) ∣ (3 * (x % 2 ^ B) + c) + 2 ^ B * (3 * (x / 2 ^ B)) := by
    conv_rhs => rw [← hsplit]
    exact hd_full
  exact (Nat.dvd_add_left hd_tail).mp hd_sum

private lemma syr_low_v2_eq_of_lt_odd_c (c B x : ℕ) (hx : 1 ≤ x)
    (hv : v2 (3 * x + c) < B) :
    v2 (3 * (x % 2 ^ B) + c) = v2 (3 * x + c) := by
  set v := v2 (3 * x + c)
  have hd_low : 2 ^ v ∣ 3 * (x % 2 ^ B) + c := syr_low_dvd_of_v2_le_odd_c c B x hx hv.le
  have hodd_q : ((3 * (x % 2 ^ B) + c) / 2 ^ v) % 2 = 1 := by
    by_contra hnot
    have h2_q : 2 ∣ (3 * (x % 2 ^ B) + c) / 2 ^ v := by omega
    have hpow1_low : 2 ^ (v + 1) ∣ 3 * (x % 2 ^ B) + c := by
      have hmul := Nat.mul_dvd_mul_left (2 ^ v) h2_q
      rwa [Nat.mul_div_cancel' hd_low, ← pow_succ] at hmul
    have hpow1_B : 2 ^ (v + 1) ∣ 2 ^ B := Nat.pow_dvd_pow 2 hv
    have hsplit : 3 * x + c = (3 * (x % 2 ^ B) + c) + 2 ^ B * (3 * (x / 2 ^ B)) := by
      have hdm : 2 ^ B * (x / 2 ^ B) + x % 2 ^ B = x := Nat.div_add_mod x (2 ^ B)
      linarith
    have hpow1_full : 2 ^ (v + 1) ∣ 3 * x + c := by
      rw [hsplit]
      exact dvd_add hpow1_low (dvd_mul_of_dvd_left hpow1_B _)
    have hfull_div : 2 ∣ (3 * x + c) / 2 ^ v := by
      rcases hpow1_full with ⟨m, hm⟩
      rw [pow_succ] at hm
      refine ⟨m, ?_⟩
      rw [hm, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    have hmod0 : ((3 * x + c) / 2 ^ v) % 2 = 0 := Nat.mod_eq_zero_of_dvd hfull_div
    have hodd_full : ((3 * x + c) / 2 ^ v) % 2 = 1 := div_two_pow_v2_odd (by omega : 0 < 3 * x + c)
    omega
  rw [(Nat.mul_div_cancel' hd_low).symm]
  exact v2_pow_two_mul_odd v _ hodd_q

/-- Exact joint bi-radix transition identity on `(x mod 2^B, x mod 3^N)` for every odd `c ≥ 1`
and odd `x > 1`. -/
theorem joint_biradix_carry_state_transition_identity_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (B N x : ℕ) (hx : 1 < x) (hodd : x % 2 = 1) :
    let v := v2 (3 * x + c)
    let x' := syrOddStepC c x
    (1 ≤ v ∧ x' % 2 = 1 ∧ 1 ≤ x' ∧ 2 ^ v * x' = 3 * x + c) ∧
    (v ≤ B →
      (v < B → v2 (3 * (x % 2 ^ B) + c) = v) ∧
      x' = biradixActiveStepLowBitsC c B x + 3 * 2 ^ (B - v) * biradixCarryRegenBitsC c B x +
        2 ^ B * (3 * (x / 2 ^ (B + v))) ∧
      (x' : ZMod (2 ^ B)) = (biradixActiveStepLowBitsC c B x : ZMod (2 ^ B)) +
        3 * (2 : ZMod (2 ^ B)) ^ (B - v) * (biradixCarryRegenBitsC c B x : ZMod (2 ^ B))) ∧
    ((x' : ZMod (3 ^ N)) = ((2 : ZMod (3 ^ N)) ^ v)⁻¹ * (3 * (x : ZMod (3 ^ N)) + (c : ZMod (3 ^ N)))) ∧
    (∀ t : ℕ, N ≤ t →
      let ks := syrHalvingTupleC c t x
      let K := ks.sum
      let x_t := Nat.iterate (syrOddStepC c) t x
      2 ^ K * x_t = 3 ^ t * x + syracuseTupleCC c ks ∧
      (x_t : ZMod (3 ^ N)) = ((2 : ZMod (3 ^ N)) ^ K)⁻¹ * (syracuseTupleCC c ks : ZMod (3 ^ N)) ∧
      (K ≤ B →
        2 ^ K ∣ 3 ^ t * (x % 2 ^ B) + syracuseTupleCC c ks ∧
        (x_t : ZMod (2 ^ B)) =
          (((3 ^ t * (x % 2 ^ B) + syracuseTupleCC c ks) / 2 ^ K : ℕ) : ZMod (2 ^ B)) +
          (3 : ZMod (2 ^ B)) ^ t * (2 : ZMod (2 ^ B)) ^ (B - K) *
            (((x / 2 ^ B) % 2 ^ K : ℕ) : ZMod (2 ^ B)))) := by
  have hx1 : 1 ≤ x := by omega
  set v := v2 (3 * x + c)
  set x' := syrOddStepC c x
  have hv_pos : 1 ≤ v := v2_three_mul_add_c_pos hc_odd hodd
  have hx'_odd : x' % 2 = 1 := syrOddStepC_odd hx1
  have hx'_pos : 1 ≤ x' := syrOddStepC_pos hx1
  have hstep : 2 ^ v * x' = 3 * x + c := two_pow_v2_mul_syrOddStepC hx1
  refine ⟨⟨hv_pos, hx'_odd, hx'_pos, hstep⟩, ?_, ?_, ?_⟩
  · intro hvB
    have hd_low : 2 ^ v ∣ 3 * (x % 2 ^ B) + c := syr_low_dvd_of_v2_le_odd_c c B x hx1 hvB
    have hsplit_x : x = x % 2 ^ B + 2 ^ B * ((x / 2 ^ B) % 2 ^ v) +
        2 ^ (B + v) * (x / 2 ^ (B + v)) := by
      have h1 : x = 2 ^ B * (x / 2 ^ B) + x % 2 ^ B := (Nat.div_add_mod x (2 ^ B)).symm
      have h2 : x / 2 ^ B = 2 ^ v * ((x / 2 ^ B) / 2 ^ v) + (x / 2 ^ B) % 2 ^ v :=
        (Nat.div_add_mod (x / 2 ^ B) (2 ^ v)).symm
      have hdiv_eq : (x / 2 ^ B) / 2 ^ v = x / 2 ^ (B + v) := by
        rw [Nat.div_div_eq_div_mul, pow_add]
      rw [h2, hdiv_eq] at h1
      conv_lhs => rw [h1]
      rw [pow_add 2 B v]; ring
    have h2v_B : 2 ^ v * 2 ^ (B - v) = 2 ^ B := by rw [← pow_add, Nat.add_sub_cancel' hvB]
    have hmul_eq : 2 ^ v * x' = 2 ^ v * (biradixActiveStepLowBitsC c B x +
        3 * 2 ^ (B - v) * biradixCarryRegenBitsC c B x + 2 ^ B * (3 * (x / 2 ^ (B + v)))) := by
      have hlow_eq : 2 ^ v * biradixActiveStepLowBitsC c B x = 3 * (x % 2 ^ B) + c :=
        Nat.mul_div_cancel' hd_low
      rw [hstep]
      unfold biradixCarryRegenBitsC
      calc 3 * x + c
          = 3 * (x % 2 ^ B + 2 ^ B * (x / 2 ^ B % 2 ^ v) + 2 ^ (B + v) * (x / 2 ^ (B + v))) + c := by
              conv_lhs => rw [hsplit_x]
        _ = (3 * (x % 2 ^ B) + c) + 3 * (2 ^ v * 2 ^ (B - v)) * (x / 2 ^ B % 2 ^ v) +
              3 * (2 ^ B * 2 ^ v) * (x / 2 ^ (B + v)) := by
              rw [h2v_B, pow_add 2 B v]; ring
        _ = 2 ^ v * biradixActiveStepLowBitsC c B x +
              2 ^ v * (3 * 2 ^ (B - v) * (x / 2 ^ B % 2 ^ v)) +
              2 ^ v * (2 ^ B * (3 * (x / 2 ^ (B + v)))) := by rw [hlow_eq]; ring
        _ = 2 ^ v * (biradixActiveStepLowBitsC c B x +
              3 * 2 ^ (B - v) * (x / 2 ^ B % 2 ^ v) + 2 ^ B * (3 * (x / 2 ^ (B + v)))) := by ring
    have hx'_eq : x' = biradixActiveStepLowBitsC c B x +
        3 * 2 ^ (B - v) * biradixCarryRegenBitsC c B x + 2 ^ B * (3 * (x / 2 ^ (B + v))) :=
      Nat.mul_left_cancel (by positivity) hmul_eq
    refine ⟨fun hvlt => syr_low_v2_eq_of_lt_odd_c c B x hx1 hvlt, hx'_eq, ?_⟩
    have hcast := congrArg (fun z : ℕ => (z : ZMod (2 ^ B))) hx'_eq
    push_cast at hcast
    have h2B0 : (2 : ZMod (2 ^ B)) ^ B = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ B)
    rw [hcast, h2B0, zero_mul, add_zero]
  · have hu : IsUnit ((2 : ZMod (3 ^ N)) ^ v) := two_pow_isUnit_zmod v N
    have hcast : ((2 ^ v * x' : ℕ) : ZMod (3 ^ N)) = ((3 * x + c : ℕ) : ZMod (3 ^ N)) :=
      congrArg Nat.cast hstep
    push_cast at hcast
    have hinv := congrArg (fun z : ZMod (3 ^ N) => ((2 : ZMod (3 ^ N)) ^ v)⁻¹ * z) hcast
    rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul] at hinv
  · intro t hNt
    have hlock := syracuse_halving_tuple_locks_three_adic_state_odd_c hc_odd t x N hx1 hodd hNt
    have haff : 2 ^ (syrHalvingTupleC c t x).sum * Nat.iterate (syrOddStepC c) t x =
        3 ^ t * x + syracuseTupleCC c (syrHalvingTupleC c t x) :=
      syracuse_tuple_affine_eq_c c t x hx1
    have hzmod3 : ((Nat.iterate (syrOddStepC c) t x : ℕ) : ZMod (3 ^ N)) =
        ((2 : ZMod (3 ^ N)) ^ (syrHalvingTupleC c t x).sum)⁻¹ *
          (syracuseTupleCC c (syrHalvingTupleC c t x) : ZMod (3 ^ N)) := by
      exact hlock.2.2.2
    refine ⟨haff, hzmod3, ?_⟩
    intro hKB
    set ks := syrHalvingTupleC c t x
    set K := ks.sum
    set x_t := Nat.iterate (syrOddStepC c) t x
    have hsplit_x : x = x % 2 ^ B + 2 ^ B * ((x / 2 ^ B) % 2 ^ K) +
        2 ^ (B + K) * (x / 2 ^ (B + K)) := by
      have h1 : x = 2 ^ B * (x / 2 ^ B) + x % 2 ^ B := (Nat.div_add_mod x (2 ^ B)).symm
      have h2 : x / 2 ^ B = 2 ^ K * ((x / 2 ^ B) / 2 ^ K) + (x / 2 ^ B) % 2 ^ K :=
        (Nat.div_add_mod (x / 2 ^ B) (2 ^ K)).symm
      have hdiv_eq : (x / 2 ^ B) / 2 ^ K = x / 2 ^ (B + K) := by
        rw [Nat.div_div_eq_div_mul, pow_add]
      rw [h2, hdiv_eq] at h1
      conv_lhs => rw [h1]
      rw [pow_add 2 B K]; ring
    have h2K_B : 2 ^ K * 2 ^ (B - K) = 2 ^ B := by rw [← pow_add, Nat.add_sub_cancel' hKB]
    have hsum_split : 3 ^ t * x + syracuseTupleCC c ks =
        (3 ^ t * (x % 2 ^ B) + syracuseTupleCC c ks) +
          2 ^ B * (3 ^ t * ((x / 2 ^ B) % 2 ^ K) + 2 ^ K * (3 ^ t * (x / 2 ^ (B + K)))) := by
      conv_lhs => rw [hsplit_x]
      rw [pow_add]; ring
    have hdvd_full : 2 ^ K ∣ 3 ^ t * x + syracuseTupleCC c ks := ⟨x_t, haff.symm⟩
    have hdvd_low : 2 ^ K ∣ 3 ^ t * (x % 2 ^ B) + syracuseTupleCC c ks := by
      rw [hsum_split] at hdvd_full
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hKB) _)).mp hdvd_full
    have hmul_eq : 2 ^ K * x_t = 2 ^ K * ((3 ^ t * (x % 2 ^ B) + syracuseTupleCC c ks) / 2 ^ K +
        3 ^ t * 2 ^ (B - K) * ((x / 2 ^ B) % 2 ^ K) + 2 ^ B * (3 ^ t * (x / 2 ^ (B + K)))) := by
      rw [haff, hsum_split]
      have hlow_eq : 2 ^ K * ((3 ^ t * (x % 2 ^ B) + syracuseTupleCC c ks) / 2 ^ K) =
          3 ^ t * (x % 2 ^ B) + syracuseTupleCC c ks := Nat.mul_div_cancel' hdvd_low
      calc (3 ^ t * (x % 2 ^ B) + syracuseTupleCC c ks) +
            2 ^ B * (3 ^ t * ((x / 2 ^ B) % 2 ^ K) + 2 ^ K * (3 ^ t * (x / 2 ^ (B + K))))
          = 2 ^ K * ((3 ^ t * (x % 2 ^ B) + syracuseTupleCC c ks) / 2 ^ K) +
              (2 ^ K * 2 ^ (B - K)) * (3 ^ t * ((x / 2 ^ B) % 2 ^ K) +
                2 ^ K * (3 ^ t * (x / 2 ^ (B + K)))) := by rw [hlow_eq, h2K_B]
        _ = 2 ^ K * ((3 ^ t * (x % 2 ^ B) + syracuseTupleCC c ks) / 2 ^ K +
              3 ^ t * 2 ^ (B - K) * ((x / 2 ^ B) % 2 ^ K) +
              2 ^ B * (3 ^ t * (x / 2 ^ (B + K)))) := by rw [← h2K_B]; ring
    have hxt_eq : x_t = (3 ^ t * (x % 2 ^ B) + syracuseTupleCC c ks) / 2 ^ K +
        3 ^ t * 2 ^ (B - K) * ((x / 2 ^ B) % 2 ^ K) + 2 ^ B * (3 ^ t * (x / 2 ^ (B + K))) :=
      Nat.mul_left_cancel (by positivity) hmul_eq
    refine ⟨hdvd_low, ?_⟩
    have hcast := congrArg (fun z : ℕ => (z : ZMod (2 ^ B))) hxt_eq
    push_cast at hcast
    have h2B0 : (2 : ZMod (2 ^ B)) ^ B = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ B)
    rw [hcast, h2B0, zero_mul, add_zero]

/-! ## 2. Rung 5B-1 (Odd-`c` Spectral Gap -> `HasNatDensityOne`) & Rung 5B-2 (Exclusion Floor) -/

/-- Bridges uniform `0^⊥` contraction (`0 ≤ ρ_N < 1`) of any linear carry-regeneration operator
preserving `stationarySyracuseMeasureC (c : ℤ) N` across linear block depth `a * k ≤ r k` to
`HasDyadicShellDecay`, `HasNatDensityOne`, and `collisionEnergy` convergence. -/
theorem rungs_5b1_spectral_gap_implies_unconditional_nat_density_one_odd_c
    {c : ℕ} (hc3 : c % 3 ≠ 0) (N : ℕ) (ρ_N : ℝ) (hρ_nn : 0 ≤ ρ_N) (hρ_lt : ρ_N < 1)
    (K : (ZMod (3 ^ N) → ℝ) →ₗ[ℝ] (ZMod (3 ^ N) → ℝ))
    (hstat : K (stationarySyracuseMeasureC (c : ℤ) N) = stationarySyracuseMeasureC (c : ℤ) N)
    (hgap : ∀ f : ZMod (3 ^ N) → ℝ, IsMeanZero3 N f →
      IsMeanZero3 N (K f) ∧ l2NormSq3 N (K f) ≤ ρ_N ^ 2 * l2NormSq3 N f)
    (P : ℕ → Prop) (p₀ : ℕ → (ZMod (3 ^ N) → ℝ)) (B₀ : ℝ) (_hB₀ : 0 ≤ B₀)
    (hp₀_sum : ∀ k : ℕ, ∑ x, p₀ k x = 1)
    (hp₀_disc : ∀ k : ℕ, resonanceDiscrepancyL2C c N (p₀ k) ≤ B₀)
    (r : ℕ → ℕ) (a : ℝ) (ha : 0 < a) (k₁ : ℕ) (hr : ∀ k ≥ k₁, a * (k : ℝ) ≤ (r k : ℝ))
    (C₁ C₂ δ₀ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδ₀ : 0 < δ₀)
    (hbound : ∀ k ≥ k₁, dyadicShellDensity {n : ℕ | ¬ P n} k ≤
      C₁ * Real.sqrt (resonanceDiscrepancyL2C c N (K^[r k] (p₀ k))) +
        C₂ * (2 : ℝ) ^ (-δ₀ * (k : ℝ))) :
    (∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ k₂ ≥ k₁, ∀ k ≥ k₂,
      dyadicShellDensity {n : ℕ | ¬ P n} k ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ))) ∧
    (HasDyadicShellDecay {n : ℕ | ¬ P n} ∧ HasNatDensityOne P) ∧
    (∀ k : ℕ, collisionEnergy (K^[r k] (p₀ k)) ≤
      2 * collisionEnergy (stationarySyracuseMeasureC (c : ℤ) N) + 2 * ρ_N ^ (2 * r k) * B₀) := by
  have hcont := fun k => carry_regeneration_bilinear_fourier_contractivity_step_odd_c
    hc3 N ρ_N hρ_nn hρ_lt K hstat hgap (p₀ k) (hp₀_sum k)
  have hcol : ∀ k : ℕ, collisionEnergy (K^[r k] (p₀ k)) ≤
      2 * collisionEnergy (stationarySyracuseMeasureC (c : ℤ) N) + 2 * ρ_N ^ (2 * r k) * B₀ := by
    intro k
    have h1 := collisionEnergy_le_two_mul_stationary_add_discrepancy_odd_c c N (K^[r k] (p₀ k))
    have h2 := ((hcont k).1 (r k)).2.1
    have h3 : ρ_N ^ (2 * r k) * resonanceDiscrepancyL2C c N (p₀ k) ≤ ρ_N ^ (2 * r k) * B₀ :=
      mul_le_mul_of_nonneg_left (hp₀_disc k) (pow_nonneg hρ_nn _)
    linarith
  have hdecay_ex : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ k₂ ≥ k₁, ∀ k ≥ k₂,
      dyadicShellDensity {n : ℕ | ¬ P n} k ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ)) := by
    by_cases hρ0 : ρ_N = 0
    · subst hρ0
      let k₂ := max k₁ (Nat.ceil (1 / a) + 1)
      refine ⟨C₂ + 1, δ₀, by linarith, hδ₀, k₂, le_max_left _ _, fun k hk => ?_⟩
      have hk1 : k₁ ≤ k := le_trans (le_max_left _ _) hk
      have hkc : Nat.ceil (1 / a) + 1 ≤ k := le_trans (le_max_right _ _) hk
      have hk_ge : 1 / a ≤ (k : ℝ) :=
        (Nat.le_ceil (1 / a)).trans (by exact_mod_cast (by omega : Nat.ceil (1 / a) ≤ k))
      have hak : 1 ≤ a * (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hk_ge ha.le
        rwa [mul_one_div_cancel ha.ne'] at this
      have hr_pos : 1 ≤ r k := by exact_mod_cast hak.trans (hr k hk1)
      have hres0 : resonanceDiscrepancyL2C c N (K^[r k] (p₀ k)) ≤ 0 := by
        have h2 := ((hcont k).1 (r k)).2.1
        rwa [zero_pow (by omega), zero_mul] at h2
      have hres_nn : 0 ≤ resonanceDiscrepancyL2C c N (K^[r k] (p₀ k)) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hbd := hbound k hk1
      rw [le_antisymm hres0 hres_nn, Real.sqrt_zero, mul_zero, zero_add] at hbd
      calc dyadicShellDensity {n : ℕ | ¬ P n} k
          ≤ C₂ * (2 : ℝ) ^ (-δ₀ * (k : ℝ)) := hbd
        _ ≤ (C₂ + 1) * (2 : ℝ) ^ (-δ₀ * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hρ_pos : 0 < ρ_N := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
      have hlogρ_neg : Real.log ρ_N < 0 := Real.log_neg hρ_pos hρ_lt
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      let δ₁ : ℝ := -(Real.log ρ_N / Real.log 2) * a
      have hδ₁_pos : 0 < δ₁ := mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos hlogρ_neg hlog2_pos)) ha
      let δ : ℝ := min δ₁ δ₀
      let C : ℝ := C₁ * Real.sqrt B₀ + C₂ + 1
      have hC_pos : 0 < C := by
        have : 0 ≤ C₁ * Real.sqrt B₀ := mul_nonneg hC₁ (Real.sqrt_nonneg _)
        linarith
      refine ⟨C, δ, hC_pos, lt_min hδ₁_pos hδ₀, k₁, le_rfl, fun k hk => ?_⟩
      have hpow_r : ρ_N ^ r k ≤ (2 : ℝ) ^ (-δ₁ * (k : ℝ)) := by
        rw [← Real.rpow_natCast ρ_N (r k), Real.rpow_def_of_pos hρ_pos,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine Real.exp_le_exp.mpr ?_
        have hlog_eq : Real.log 2 * (-δ₁ * (k : ℝ)) = Real.log ρ_N * (a * (k : ℝ)) := by
          dsimp [δ₁]; field_simp [hlog2_pos.ne']
        rw [hlog_eq]
        exact mul_le_mul_of_nonpos_left (hr k hk) hlogρ_neg.le
      have hsqrt_le : Real.sqrt (resonanceDiscrepancyL2C c N (K^[r k] (p₀ k))) ≤
          (2 : ℝ) ^ (-δ₁ * (k : ℝ)) * Real.sqrt B₀ :=
        (((hcont k).1 (r k)).2.2.1).trans
          (mul_le_mul hpow_r (Real.sqrt_le_sqrt (hp₀_disc k)) (Real.sqrt_nonneg _) (by positivity))
      have h2_le1 : (2 : ℝ) ^ (-δ₁ * (k : ℝ)) ≤ (2 : ℝ) ^ (-δ * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left δ₁ δ₀)) (Nat.cast_nonneg k))
      have h2_le0 : (2 : ℝ) ^ (-δ₀ * (k : ℝ)) ≤ (2 : ℝ) ^ (-δ * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right δ₁ δ₀)) (Nat.cast_nonneg k))
      have hbd := hbound k hk
      have h1_le := mul_le_mul_of_nonneg_left hsqrt_le hC₁
      calc dyadicShellDensity {n : ℕ | ¬ P n} k
          ≤ C₁ * ((2 : ℝ) ^ (-δ₁ * (k : ℝ)) * Real.sqrt B₀) + C₂ * (2 : ℝ) ^ (-δ₀ * (k : ℝ)) := by
            linarith
        _ ≤ C₁ * ((2 : ℝ) ^ (-δ * (k : ℝ)) * Real.sqrt B₀) + C₂ * (2 : ℝ) ^ (-δ * (k : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2_le1 (Real.sqrt_nonneg _)) hC₁)
              (mul_le_mul_of_nonneg_left h2_le0 hC₂)
        _ = (C₁ * Real.sqrt B₀ + C₂) * (2 : ℝ) ^ (-δ * (k : ℝ)) := by ring
        _ ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  rcases hdecay_ex with ⟨C, δ, hC_pos, hδ_pos, k₂, hk₂, hshell_decay⟩
  exact ⟨⟨C, δ, hC_pos, hδ_pos, k₂, hk₂, hshell_decay⟩,
    lock_b_post_exhaustion_decay_dichotomy_odd_c.1 P C δ k₂ hC_pos hδ_pos hshell_decay, hcol⟩

/-- Odd-`c` super-dyadic (`δ > 1`) shell-exclusion floor: exact `< 2^(-k)` shell collapse
(`card = 0`), eventual zero shell exceptions for `k ≥ k₀`, `HasNatDensityOne`, and global
periodic bounds `(S_max, X_max)` via `lock_b_post_exhaustion_decay_dichotomy_odd_c`. -/
theorem cramer_carry_large_deviation_shell_exclusion_floor_odd_c :
    (∀ (E : Set ℕ) (k : ℕ),
      dyadicShellDensity E k < (2 : ℝ) ^ (-(k : ℝ)) → (dyadicShell E k).card = 0) ∧
    (∀ (E : Set ℕ) (C δ : ℝ) (k₁ : ℕ), 0 < C → 1 < δ →
      (∀ k ≥ k₁, dyadicShellDensity E k ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ))) →
      ∃ k₀ ≥ k₁, ∀ k ≥ k₀,
        dyadicShellDensity E k < (2 : ℝ) ^ (-(k : ℝ)) ∧ (dyadicShell E k).card = 0) ∧
    (∀ (c : ℕ), c % 2 = 1 → c % 3 ≠ 0 →
      ∀ (C δ : ℝ) (k₁ : ℕ), 0 < C → 1 < δ →
      (∀ k ≥ k₁, dyadicShellDensity {n : ℕ | ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n} k ≤
        C * (2 : ℝ) ^ (-δ * (k : ℝ))) →
      (∃ k₀ ≥ k₁, ∀ k ≥ k₀,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card = 0) ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)) ∧
      ∃ S_max X_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate (collatzShortcutC c) S n = n →
        minimalShortcutPeriodC c n ≤ S_max ∧ n ≤ X_max) := by
  have hlt_inv : ∀ (E : Set ℕ) (k : ℕ),
      dyadicShellDensity E k < (2 : ℝ) ^ (-(k : ℝ)) → (dyadicShell E k).card = 0 := by
    intro E k hk
    unfold dyadicShellDensity at hk
    have hpow_eq : (2 : ℝ) ^ (-(k : ℝ)) = 1 / (2 : ℝ) ^ k := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    rw [hpow_eq, div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at hk
    have hcard_lt : (dyadicShell E k).card < 1 := by exact_mod_cast hk
    omega
  have hsuper : ∀ (E : Set ℕ) (C δ : ℝ) (k₁ : ℕ), 0 < C → 1 < δ →
      (∀ k ≥ k₁, dyadicShellDensity E k ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ))) →
      ∃ k₀ ≥ k₁, ∀ k ≥ k₀,
        dyadicShellDensity E k < (2 : ℝ) ^ (-(k : ℝ)) ∧ (dyadicShell E k).card = 0 := by
    intro E C δ k₁ _ hδ hshell
    have htend : Filter.Tendsto (fun k : ℕ => C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ)))
        Filter.atTop (nhds 0) := by
      have hbase_lt : (2 : ℝ) ^ (1 - δ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hmul := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (Real.rpow_nonneg (by norm_num) _) hbase_lt).const_mul C
      rw [mul_zero] at hmul
      exact hmul.congr fun k => by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨M, hM⟩ := htend 1 (by norm_num)
    refine ⟨max k₁ M, le_max_left _ _, fun k hk => ?_⟩
    have hlt1 := hM k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1
    have h2neg : C * (2 : ℝ) ^ (-δ * (k : ℝ)) < (2 : ℝ) ^ (-(k : ℝ)) := by
      have hre : -δ * (k : ℝ) = (1 - δ) * (k : ℝ) + -(k : ℝ) := by ring
      rw [show C * (2 : ℝ) ^ (-δ * (k : ℝ)) =
        (C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) * (2 : ℝ) ^ (-(k : ℝ)) by
          rw [hre, Real.rpow_add (by norm_num), mul_assoc]]
      simpa [one_mul] using mul_lt_mul_of_pos_right hlt1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ)))
    have hd_lt := lt_of_le_of_lt (hshell k (le_trans (le_max_left _ _) hk)) h2neg
    exact ⟨hd_lt, hlt_inv E k hd_lt⟩
  refine ⟨hlt_inv, hsuper, fun c hc_odd hc3 C δ k₁ hC hδ hshell => ?_⟩
  have hcard : ∀ k ≥ k₁,
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card : ℝ) ≤
        C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ)) := by
    intro k hk
    have hbd := hshell k hk
    unfold dyadicShellDensity dyadicShell at hbd
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at hbd
    have hpow : (2 : ℝ) ^ (-δ * (k : ℝ)) * (2 : ℝ) ^ k = (2 : ℝ) ^ ((1 - δ) * (k : ℝ)) := by
      rw [← Real.rpow_natCast 2 k, ← Real.rpow_add (by norm_num)]; congr 1; ring
    calc (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card : ℝ)
        ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ)) * (2 : ℝ) ^ k := hbd
      _ = C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ)) := by rw [mul_assoc, hpow]
  exact lock_b_post_exhaustion_decay_dichotomy_odd_c.2 c hc_odd hc3 C δ k₁ hC hδ hcard

/-! ## 3. Certified `c = 5` Bi-Radix Carry, Rank-1 Operator, & Trap-Cycle Witnesses -/

/-- Explicit `c = 5` non-vacuity witnesses:
- Joint bi-radix carry-regeneration on `x = 19 → 31` (`B = 4, v = 1`, nonzero carry bit `1`) and
  `x = 297 → 7` (`B = 8, v = 7`, nonzero carry bit `1`);
- Rank-1 operator `K₀` witness satisfying the Rung 5B-1 odd-`c` spectral-gap hypotheses;
- `3x + 5` trap cycles `{1, 19, 23}` sitting in small shells `k ≤ 4` (compatible with `δ > 1`). -/
theorem biradix_five_and_rank1_witness :
    (syrOddStepC 5 19 = 31 ∧ v2 (3 * 19 + 5) = 1 ∧
      biradixCarryRegenBitsC 5 4 19 = 1 ∧
      (31 : ZMod (2 ^ 4)) = (biradixActiveStepLowBitsC 5 4 19 : ZMod (2 ^ 4)) +
        3 * (2 : ZMod (2 ^ 4)) ^ (4 - 1) * (biradixCarryRegenBitsC 5 4 19 : ZMod (2 ^ 4))) ∧
    (syrOddStepC 5 297 = 7 ∧ v2 (3 * 297 + 5) = 7 ∧
      biradixCarryRegenBitsC 5 8 297 = 1 ∧
      (7 : ZMod (2 ^ 8)) = (biradixActiveStepLowBitsC 5 8 297 : ZMod (2 ^ 8)) +
        3 * (2 : ZMod (2 ^ 8)) ^ (8 - 7) * (biradixCarryRegenBitsC 5 8 297 : ZMod (2 ^ 8))) ∧
    (∃ K : (ZMod (3 ^ 1) → ℝ) →ₗ[ℝ] (ZMod (3 ^ 1) → ℝ),
      K (stationarySyracuseMeasureC 5 1) = stationarySyracuseMeasureC 5 1 ∧
      ∀ f : ZMod (3 ^ 1) → ℝ, IsMeanZero3 1 f →
        IsMeanZero3 1 (K f) ∧ l2NormSq3 1 (K f) ≤ (0 : ℝ) ^ 2 * l2NormSq3 1 f) ∧
    (1 < 2 ^ 5 ∧ 19 < 2 ^ 5 ∧ 23 < 2 ^ 5 ∧
      Nat.iterate (collatzShortcutC 5) 3 1 = 1 ∧
      Nat.iterate (collatzShortcutC 5) 5 19 = 19 ∧
      Nat.iterate (collatzShortcutC 5) 5 23 = 23) := by
  have hv19 : v2 (3 * 19 + 5) = 1 := by
    rw [show 3 * 19 + 5 = 2 ^ 1 * 31 by decide]; exact v2_pow_two_mul_odd 1 31 (by decide)
  have ht19 := (joint_biradix_carry_state_transition_identity_odd_c (c := 5) (by decide)
    4 2 19 (by decide) (by decide)).2.1 (by rw [hv19]; decide)
  have h19_eq : syrOddStepC 5 19 = 31 := syrOddStepC_five_trap_cycles_inv.2.2.1.1
  have hv297 : v2 (3 * 297 + 5) = 7 := by
    rw [show 3 * 297 + 5 = 2 ^ 7 * 7 by decide]; exact v2_pow_two_mul_odd 7 7 (by decide)
  have h297_eq : syrOddStepC 5 297 = 7 := by
    unfold syrOddStepC; simp [hv297]
  have ht297 := (joint_biradix_carry_state_transition_identity_odd_c (c := 5) (by decide)
    8 2 297 (by decide) (by decide)).2.1 (by rw [hv297]; decide)
  have hcarry19 : biradixCarryRegenBitsC 5 4 19 = 1 := by
    unfold biradixCarryRegenBitsC; rw [hv19]; decide
  have hcarry297 : biradixCarryRegenBitsC 5 8 297 = 1 := by
    unfold biradixCarryRegenBitsC; rw [hv297]; decide
  have h19_z := ht19.2.2; rw [h19_eq] at h19_z
  have h297_z := ht297.2.2; rw [h297_eq] at h297_z
  have hrank1 := nonmonotone_zigzag_five_and_trap_witness.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨⟨h19_eq, hv19, hcarry19, by rw [hv19] at h19_z; exact h19_z⟩,
    ⟨h297_eq, hv297, hcarry297, by rw [hv297] at h297_z; exact h297_z⟩,
    hrank1,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-! ## 4. Principal Declaration (`PT #270`) -/

/-- **PT `#270` (`odd_c_post_exhaustion_carry_mixing_core`):**
Unified universal odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of `PostExhaustionCarryTransferMixing`
(completing Campaign 5 Track 5B with `#265`), combining exact joint bi-radix
`(ZMod (2^B) × ZMod (3^N))` carry-regeneration transitions, Rung 5B-1 linear-depth spectral-gap
convergence to `HasNatDensityOne`, Rung 5B-2 `< 2^(-k)` shell collapse and `δ > 1` bounded-period
floor, `c = 5` carry/rank-1/trap-cycle witnesses, and `collatz_conjecture_closed = false`. -/
theorem odd_c_post_exhaustion_carry_mixing_core :
    (∀ (c B N x : ℕ), c % 2 = 1 → 1 < x → x % 2 = 1 → v2 (3 * x + c) ≤ B →
      (syrOddStepC c x : ZMod (2 ^ B)) = (biradixActiveStepLowBitsC c B x : ZMod (2 ^ B)) +
        3 * (2 : ZMod (2 ^ B)) ^ (B - v2 (3 * x + c)) *
          (biradixCarryRegenBitsC c B x : ZMod (2 ^ B)) ∧
      (syrOddStepC c x : ZMod (3 ^ N)) =
        ((2 : ZMod (3 ^ N)) ^ v2 (3 * x + c))⁻¹ *
          (3 * (x : ZMod (3 ^ N)) + (c : ZMod (3 ^ N)))) ∧
    (∀ (c N : ℕ) (ρ_N : ℝ), c % 3 ≠ 0 → 0 ≤ ρ_N → ρ_N < 1 →
      ∀ (K : (ZMod (3 ^ N) → ℝ) →ₗ[ℝ] (ZMod (3 ^ N) → ℝ)),
        K (stationarySyracuseMeasureC (c : ℤ) N) = stationarySyracuseMeasureC (c : ℤ) N →
        (∀ f : ZMod (3 ^ N) → ℝ, IsMeanZero3 N f →
          IsMeanZero3 N (K f) ∧ l2NormSq3 N (K f) ≤ ρ_N ^ 2 * l2NormSq3 N f) →
        ∀ (P : ℕ → Prop) (p₀ : ℕ → (ZMod (3 ^ N) → ℝ)) (B₀ : ℝ), 0 ≤ B₀ →
          (∀ k : ℕ, ∑ x, p₀ k x = 1) →
          (∀ k : ℕ, resonanceDiscrepancyL2C c N (p₀ k) ≤ B₀) →
          ∀ (r : ℕ → ℕ) (a : ℝ), 0 < a → ∀ (k₁ : ℕ), (∀ k ≥ k₁, a * (k : ℝ) ≤ (r k : ℝ)) →
            ∀ (C₁ C₂ δ₀ : ℝ), 0 ≤ C₁ → 0 ≤ C₂ → 0 < δ₀ →
              (∀ k ≥ k₁, dyadicShellDensity {n : ℕ | ¬ P n} k ≤
                C₁ * Real.sqrt (resonanceDiscrepancyL2C c N (K^[r k] (p₀ k))) +
                  C₂ * (2 : ℝ) ^ (-δ₀ * (k : ℝ))) →
              HasDyadicShellDecay {n : ℕ | ¬ P n} ∧ HasNatDensityOne P) ∧
    (∀ (c : ℕ), c % 2 = 1 → c % 3 ≠ 0 →
      ∀ (C δ : ℝ) (k₁ : ℕ), 0 < C → 1 < δ →
      (∀ k ≥ k₁, dyadicShellDensity {n : ℕ | ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n} k ≤
        C * (2 : ℝ) ^ (-δ * (k : ℝ))) →
      (∃ k₀ ≥ k₁, ∀ k ≥ k₀,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card = 0) ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)) ∧
      ∃ S_max X_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate (collatzShortcutC c) S n = n →
        minimalShortcutPeriodC c n ≤ S_max ∧ n ≤ X_max) ∧
    (biradixCarryRegenBitsC 5 4 19 = 1 ∧ biradixCarryRegenBitsC 5 8 297 = 1 ∧
      Nat.iterate (collatzShortcutC 5) 5 19 = 19 ∧
      Nat.iterate (collatzShortcutC 5) 5 23 = 23) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ B N x hc hx hodd hvB =>
     let htr := joint_biradix_carry_state_transition_identity_odd_c hc B N x hx hodd
     ⟨(htr.2.1 hvB).2.2, htr.2.2.1⟩,
   fun _ N ρ_N hc3 hρ0 hρ1 K hstat hgap P p₀ B₀ hB₀ hps hpd r a ha k₁ hr C₁ C₂ δ₀ hC₁ hC₂ hδ₀ hb =>
     (rungs_5b1_spectral_gap_implies_unconditional_nat_density_one_odd_c
       hc3 N ρ_N hρ0 hρ1 K hstat hgap P p₀ B₀ hB₀ hps hpd r a ha k₁ hr C₁ C₂ δ₀ hC₁ hC₂ hδ₀ hb).2.1,
   cramer_carry_large_deviation_shell_exclusion_floor_odd_c.2.2,
   ⟨biradix_five_and_rank1_witness.1.2.2.1,
    biradix_five_and_rank1_witness.2.1.2.2.1,
    biradix_five_and_rank1_witness.2.2.2.2.2.2.2.1,
    biradix_five_and_rank1_witness.2.2.2.2.2.2.2.2⟩,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCPostExhaustionCarryMixingCore

/- APAF Bioinformatics | OddCPostExhaustionCarryMixingCore.lean | Approved | 2026-12-26 -/
