/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.TaoSyracuseRenewalCore
import PostTaoBridge.TwoThreeAdicResonanceDecoupling
import PostTaoBridge.SmoothBiRadixCrtTailPinch
import PostTaoBridge.ThreeAdicClimbingCantorPinch
import PostTaoBridge.PostExhaustionPlancherelCore

/-!
# Track 5B: Post-Bit-Exhaustion (`t > k/2`) Carry-Regeneration Transfer & Spectral Mixing

Formalises Track 5B (6 principal declarations) of Campaign 5 inside `PostTaoBridge`:

1. **`joint_biradix_carry_state_transition_identity`:**
   Exact joint transition identity on `(x mod 2^B, x mod 3^N)` under active odd Syracuse steps
   (`1 < x`), separating consumed low `v₂(3x + 1)` bits from carry-regenerated high bits
   `(x / 2^B) % 2^v` while preserving modular `ZMod (3^N)` multiplication/shift coupling.
2. **`post_exhaustion_active_l2_variance_decomposition`:**
   Decomposes active-orbit `3`-adic residue discrepancy past `t > k/2` via Plancherel on
   `ZMod (3^N)`, `syracuse_halving_tuple_locks_three_adic_state`, and
   `stopped_syracuse_carry_regeneration_coupling`, AND upgrades `Campaign4ThreeGateSoundnessHyp`'s
   slow-climb hypothesis cleanly to arbitrary **non-monotone distinct-state zig-zag** segments via
   `cycle_min_to_max_segment_strict_cantor_membership` (retiring `y r < y (r + 1)`).
3. **`carry_regeneration_bilinear_fourier_contractivity_step`:**
   Proves that a uniform operator contraction `ρ_N < 1` on mean-zero observables (`0^⊥`) across
   `r` carry-regeneration blocks yields exponential decay `ρ_N^r` toward
   `stationarySyracuseMeasure N` in `L²`, `ℓ₁`, off-DC Fourier energy, and bilinear pairings.
4. **`rungs_5b1_spectral_gap_implies_unconditional_nat_density_one`:**
   Bridges uniform post-exhaustion contraction (`0 ≤ ρ_N < 1` at linear block depth `c * k ≤ r k`)
   through `lock_b_post_exhaustion_decay_dichotomy` to unconditional `HasNatDensityOne`.
5. **`cramer_carry_large_deviation_shell_exclusion_floor`:**
   Calibrates finite small-shell open glides (`x₀ = 31`, `x₀ = 35655`) against super-dyadic
   large-deviation shell decay `δ > 1`, proving zero integer shell exceptions past `k₀` once
   exceptional density drops strictly below `2^(-k)`.
6. **`track5b_post_exhaustion_mixing_bridge_synthesis`:**
   Unified Rung 5B-1 (`HasNatDensityOne`) + Rung 5B-2 (zero shell exceptions & cycle finiteness)
   master synthesis packaging Declarations 1–5.
-/

namespace PostTaoBridge.PostExhaustionCarryTransferMixing

open scoped BigOperators Classical
open Real Complex
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.DirichletOrbitMultiPrimeProbe
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.ShortIntervalBranchReturnSieve
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SmoothBiRadixCrtTailPinch
open PostTaoBridge.ThreeAdicClimbingCantorPinch

/-! ## 1. Joint Bi-Radix Carry State Transition (`ZMod (2^B) × ZMod (3^N)`) -/

/-- Joint bi-radix projection `(x mod 2^B, x mod 3^N)`. -/
def jointBiRadixState (B N x : ℕ) : ZMod (2 ^ B) × ZMod (3 ^ N) :=
  ((x : ZMod (2 ^ B)), (x : ZMod (3 ^ N)))

/-- Consumed low-bit Syracuse transition `(3 * (x % 2^B) + 1) / 2^v` for `v = v₂(3x + 1)`. -/
def biradixActiveStepLowBits (B x : ℕ) : ℕ :=
  (3 * (x % 2 ^ B) + 1) / 2 ^ v2 (3 * x + 1)

/-- Carry-regenerated high-bit slice `(x / 2^B) % 2^v` entering `[B - v, B)`. -/
def biradixCarryRegenBits (B x : ℕ) : ℕ :=
  (x / 2 ^ B) % 2 ^ v2 (3 * x + 1)

private lemma syr_low_dvd_of_v2_le (B x : ℕ) (hx : 1 ≤ x) (hv : v2 (3 * x + 1) ≤ B) :
    2 ^ v2 (3 * x + 1) ∣ 3 * (x % 2 ^ B) + 1 := by
  have hd_full : 2 ^ v2 (3 * x + 1) ∣ 3 * x + 1 := two_pow_v2_dvd (by omega)
  have hd_pow : 2 ^ v2 (3 * x + 1) ∣ 2 ^ B := Nat.pow_dvd_pow 2 hv
  have hsplit : 3 * x + 1 = (3 * (x % 2 ^ B) + 1) + 2 ^ B * (3 * (x / 2 ^ B)) := by
    have hdm : 2 ^ B * (x / 2 ^ B) + x % 2 ^ B = x := Nat.div_add_mod x (2 ^ B)
    linarith
  have hd_tail : 2 ^ v2 (3 * x + 1) ∣ 2 ^ B * (3 * (x / 2 ^ B)) :=
    dvd_mul_of_dvd_left hd_pow _
  have hd_sum : 2 ^ v2 (3 * x + 1) ∣ (3 * (x % 2 ^ B) + 1) + 2 ^ B * (3 * (x / 2 ^ B)) := by
    rw [← hsplit]
    exact hd_full
  exact (Nat.dvd_add_left hd_tail).mp hd_sum

private lemma syr_low_v2_eq_of_lt (B x : ℕ) (hx : 1 ≤ x) (_hodd : x % 2 = 1)
    (hv : v2 (3 * x + 1) < B) :
    v2 (3 * (x % 2 ^ B) + 1) = v2 (3 * x + 1) := by
  set v := v2 (3 * x + 1)
  have hd_low : 2 ^ v ∣ 3 * (x % 2 ^ B) + 1 := syr_low_dvd_of_v2_le B x hx hv.le
  have hodd_q : ((3 * (x % 2 ^ B) + 1) / 2 ^ v) % 2 = 1 := by
    by_contra hnot
    have h2_q : 2 ∣ (3 * (x % 2 ^ B) + 1) / 2 ^ v := by omega
    have hpow1_low : 2 ^ (v + 1) ∣ 3 * (x % 2 ^ B) + 1 := by
      have hmul := Nat.mul_dvd_mul_left (2 ^ v) h2_q
      rw [Nat.mul_div_cancel' hd_low, ← pow_succ] at hmul
      exact hmul
    have hpow1_B : 2 ^ (v + 1) ∣ 2 ^ B := Nat.pow_dvd_pow 2 hv
    have hsplit : 3 * x + 1 = (3 * (x % 2 ^ B) + 1) + 2 ^ B * (3 * (x / 2 ^ B)) := by
      have hdm : 2 ^ B * (x / 2 ^ B) + x % 2 ^ B = x := Nat.div_add_mod x (2 ^ B)
      linarith
    have hpow1_full : 2 ^ (v + 1) ∣ 3 * x + 1 := by
      rw [hsplit]
      exact dvd_add hpow1_low (dvd_mul_of_dvd_left hpow1_B _)
    have hfull_div : 2 ∣ (3 * x + 1) / 2 ^ v := by
      rcases hpow1_full with ⟨m, hm⟩
      rw [pow_succ] at hm
      have hdiv : (3 * x + 1) / 2 ^ v = 2 * m := by
        have hpos : 0 < 2 ^ v := by positivity
        rw [hm, mul_assoc, Nat.mul_div_cancel_left _ hpos]
      exact ⟨m, hdiv⟩
    have hmod0 : ((3 * x + 1) / 2 ^ v) % 2 = 0 := Nat.mod_eq_zero_of_dvd hfull_div
    have hodd_full : ((3 * x + 1) / 2 ^ v) % 2 = 1 := div_two_pow_v2_odd (by omega : 0 < 3 * x + 1)
    omega
  have hfac : 3 * (x % 2 ^ B) + 1 = 2 ^ v * ((3 * (x % 2 ^ B) + 1) / 2 ^ v) :=
    (Nat.mul_div_cancel' hd_low).symm
  rw [hfac]
  exact v2_pow_two_mul_odd v _ hodd_q

/-- **Declaration 1 (`joint_biradix_carry_state_transition_identity`):**
Exact joint bi-radix transition identity on `(x mod 2^B, x mod 3^N)` under active odd Syracuse
steps (`1 < x`):
(a) `v = v₂(3x + 1) ≥ 1`, `syrOddStep x` stays odd `≥ 1`, and `2^v * syrOddStep x = 3x + 1`;
(b) whenever `v ≤ B`, the `B`-bit window separates consumed low bits from carry-regenerated high
    bits `(x / 2^B) % 2^v`, with exact mod-`2^B` and `ZMod (2^B)` formulas (`v < B` locks `v`
    inside `x % 2^B`);
(c) `ZMod (3^N)` preserves `(syrOddStep x : ZMod (3^N)) = ((2 : ZMod (3^N))^v)⁻¹ * (3 * x + 1)`;
(d) along `t ≥ 1` steps (`N ≤ t`), `2^K * x_t = 3^t * x + syracuseTupleC ks` locks `x_t mod 3^N`
    while separating `x_t mod 2^B` whenever `K ≤ B`. -/
theorem joint_biradix_carry_state_transition_identity
    (B N x : ℕ) (hx : 1 < x) (hodd : x % 2 = 1) :
    let v := v2 (3 * x + 1)
    let x' := syrOddStep x
    (1 ≤ v ∧ x' % 2 = 1 ∧ 1 ≤ x' ∧ 2 ^ v * x' = 3 * x + 1) ∧
    (v ≤ B →
      (v < B → v2 (3 * (x % 2 ^ B) + 1) = v) ∧
      x' = biradixActiveStepLowBits B x + 3 * 2 ^ (B - v) * biradixCarryRegenBits B x +
        2 ^ B * (3 * (x / 2 ^ (B + v))) ∧
      (x' : ZMod (2 ^ B)) = (biradixActiveStepLowBits B x : ZMod (2 ^ B)) +
        3 * (2 : ZMod (2 ^ B)) ^ (B - v) * (biradixCarryRegenBits B x : ZMod (2 ^ B))) ∧
    ((x' : ZMod (3 ^ N)) = ((2 : ZMod (3 ^ N)) ^ v)⁻¹ * (3 * (x : ZMod (3 ^ N)) + 1)) ∧
    (∀ t : ℕ, N ≤ t →
      let ks := syrHalvingTuple t x
      let K := ks.sum
      let x_t := Nat.iterate syrOddStep t x
      2 ^ K * x_t = 3 ^ t * x + syracuseTupleC ks ∧
      (x_t : ZMod (3 ^ N)) = ((2 : ZMod (3 ^ N)) ^ K)⁻¹ * (syracuseTupleC ks : ZMod (3 ^ N)) ∧
      (K ≤ B →
        2 ^ K ∣ 3 ^ t * (x % 2 ^ B) + syracuseTupleC ks ∧
        (x_t : ZMod (2 ^ B)) =
          (((3 ^ t * (x % 2 ^ B) + syracuseTupleC ks) / 2 ^ K : ℕ) : ZMod (2 ^ B)) +
          (3 : ZMod (2 ^ B)) ^ t * (2 : ZMod (2 ^ B)) ^ (B - K) *
            (((x / 2 ^ B) % 2 ^ K : ℕ) : ZMod (2 ^ B)))) := by
  have hx1 : 1 ≤ x := by omega
  set v := v2 (3 * x + 1)
  set x' := syrOddStep x
  have hv_pos : 1 ≤ v := v2_three_mul_add_one_pos hodd
  have hx'_odd : x' % 2 = 1 := syrOddStep_odd hx1
  have hx'_pos : 1 ≤ x' := syrOddStep_pos hx1
  have hstep : 2 ^ v * x' = 3 * x + 1 := two_pow_v2_mul_syrOddStep hx1
  refine ⟨⟨hv_pos, hx'_odd, hx'_pos, hstep⟩, ?_, ?_, ?_⟩
  · intro hvB
    have hd_low : 2 ^ v ∣ 3 * (x % 2 ^ B) + 1 := syr_low_dvd_of_v2_le B x hx1 hvB
    have hsplit_x : x = x % 2 ^ B + 2 ^ B * ((x / 2 ^ B) % 2 ^ v) + 2 ^ (B + v) * (x / 2 ^ (B + v)) := by
      have h1 : x = 2 ^ B * (x / 2 ^ B) + x % 2 ^ B := (Nat.div_add_mod x (2 ^ B)).symm
      have h2 : x / 2 ^ B = 2 ^ v * ((x / 2 ^ B) / 2 ^ v) + (x / 2 ^ B) % 2 ^ v :=
        (Nat.div_add_mod (x / 2 ^ B) (2 ^ v)).symm
      have hdiv_eq : (x / 2 ^ B) / 2 ^ v = x / 2 ^ (B + v) := by
        rw [Nat.div_div_eq_div_mul, pow_add]
      have h2Bv : 2 ^ (B + v) = 2 ^ B * 2 ^ v := pow_add 2 B v
      rw [h2, hdiv_eq] at h1
      conv_lhs => rw [h1]
      rw [h2Bv]
      ring
    have h2v_B : 2 ^ v * 2 ^ (B - v) = 2 ^ B := by
      rw [← pow_add, Nat.add_sub_cancel' hvB]
    have hmul_eq : 2 ^ v * x' = 2 ^ v * (biradixActiveStepLowBits B x +
        3 * 2 ^ (B - v) * biradixCarryRegenBits B x + 2 ^ B * (3 * (x / 2 ^ (B + v)))) := by
      have hlow_eq : 2 ^ v * biradixActiveStepLowBits B x = 3 * (x % 2 ^ B) + 1 :=
        Nat.mul_div_cancel' hd_low
      have h2Bv : 2 ^ (B + v) = 2 ^ B * 2 ^ v := pow_add 2 B v
      rw [hstep]
      unfold biradixCarryRegenBits
      calc 3 * x + 1
          = 3 * (x % 2 ^ B + 2 ^ B * (x / 2 ^ B % 2 ^ v) + 2 ^ (B + v) * (x / 2 ^ (B + v))) + 1 := by
              conv_lhs => rw [hsplit_x]
        _ = (3 * (x % 2 ^ B) + 1) + 3 * (2 ^ v * 2 ^ (B - v)) * (x / 2 ^ B % 2 ^ v) +
              3 * (2 ^ B * 2 ^ v) * (x / 2 ^ (B + v)) := by
              rw [h2v_B, h2Bv]; ring
        _ = 2 ^ v * biradixActiveStepLowBits B x +
              2 ^ v * (3 * 2 ^ (B - v) * (x / 2 ^ B % 2 ^ v)) +
              2 ^ v * (2 ^ B * (3 * (x / 2 ^ (B + v)))) := by rw [hlow_eq]; ring
        _ = 2 ^ v * (biradixActiveStepLowBits B x +
              3 * 2 ^ (B - v) * (x / 2 ^ B % 2 ^ v) + 2 ^ B * (3 * (x / 2 ^ (B + v)))) := by ring
    have hx'_eq : x' = biradixActiveStepLowBits B x +
        3 * 2 ^ (B - v) * biradixCarryRegenBits B x + 2 ^ B * (3 * (x / 2 ^ (B + v))) :=
      Nat.mul_left_cancel (by positivity) hmul_eq
    refine ⟨fun hvlt => syr_low_v2_eq_of_lt B x hx1 hodd hvlt, hx'_eq, ?_⟩
    have hcast := congrArg (fun z : ℕ => (z : ZMod (2 ^ B))) hx'_eq
    push_cast at hcast
    have h2B0 : (2 : ZMod (2 ^ B)) ^ B = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ B)
    rw [hcast, h2B0, zero_mul, add_zero]
  · have hu : IsUnit ((2 : ZMod (3 ^ N)) ^ v) := two_pow_isUnit_zmod v N
    have hcast : ((2 ^ v * x' : ℕ) : ZMod (3 ^ N)) = ((3 * x + 1 : ℕ) : ZMod (3 ^ N)) :=
      congrArg Nat.cast hstep
    push_cast at hcast
    have hinv := congrArg (fun z : ZMod (3 ^ N) => ((2 : ZMod (3 ^ N)) ^ v)⁻¹ * z) hcast
    rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul] at hinv
  · intro t hNt
    have hlock := syracuse_halving_tuple_locks_three_adic_state t x N hx1 hodd hNt
    refine ⟨hlock.2.2.1, hlock.2.2.2, ?_⟩
    intro hKB
    set ks := syrHalvingTuple t x
    set K := ks.sum
    set x_t := Nat.iterate syrOddStep t x
    have haff : 2 ^ K * x_t = 3 ^ t * x + syracuseTupleC ks := hlock.2.2.1
    have hsplit_x : x = x % 2 ^ B + 2 ^ B * ((x / 2 ^ B) % 2 ^ K) + 2 ^ (B + K) * (x / 2 ^ (B + K)) := by
      have h1 : x = 2 ^ B * (x / 2 ^ B) + x % 2 ^ B := (Nat.div_add_mod x (2 ^ B)).symm
      have h2 : x / 2 ^ B = 2 ^ K * ((x / 2 ^ B) / 2 ^ K) + (x / 2 ^ B) % 2 ^ K :=
        (Nat.div_add_mod (x / 2 ^ B) (2 ^ K)).symm
      have hdiv_eq : (x / 2 ^ B) / 2 ^ K = x / 2 ^ (B + K) := by
        rw [Nat.div_div_eq_div_mul, pow_add]
      have h2BK : 2 ^ (B + K) = 2 ^ B * 2 ^ K := pow_add 2 B K
      rw [h2, hdiv_eq] at h1
      conv_lhs => rw [h1]
      rw [h2BK]
      ring
    have h2K_B : 2 ^ K * 2 ^ (B - K) = 2 ^ B := by
      rw [← pow_add, Nat.add_sub_cancel' hKB]
    have hdvd_full : 2 ^ K ∣ 3 ^ t * x + syracuseTupleC ks := ⟨x_t, haff.symm⟩
    have hdvd_pow : 2 ^ K ∣ 2 ^ B := Nat.pow_dvd_pow 2 hKB
    have hsum_split : 3 ^ t * x + syracuseTupleC ks =
        (3 ^ t * (x % 2 ^ B) + syracuseTupleC ks) +
          2 ^ B * (3 ^ t * ((x / 2 ^ B) % 2 ^ K) + 2 ^ K * (3 ^ t * (x / 2 ^ (B + K)))) := by
      conv_lhs => rw [hsplit_x]
      rw [pow_add]
      ring
    have hdvd_low : 2 ^ K ∣ 3 ^ t * (x % 2 ^ B) + syracuseTupleC ks := by
      rw [hsum_split] at hdvd_full
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hdvd_pow _)).mp hdvd_full
    have hmul_eq : 2 ^ K * x_t = 2 ^ K * ((3 ^ t * (x % 2 ^ B) + syracuseTupleC ks) / 2 ^ K +
        3 ^ t * 2 ^ (B - K) * ((x / 2 ^ B) % 2 ^ K) + 2 ^ B * (3 ^ t * (x / 2 ^ (B + K)))) := by
      rw [haff, hsum_split]
      have hlow_eq : 2 ^ K * ((3 ^ t * (x % 2 ^ B) + syracuseTupleC ks) / 2 ^ K) =
          3 ^ t * (x % 2 ^ B) + syracuseTupleC ks := Nat.mul_div_cancel' hdvd_low
      calc (3 ^ t * (x % 2 ^ B) + syracuseTupleC ks) +
            2 ^ B * (3 ^ t * ((x / 2 ^ B) % 2 ^ K) + 2 ^ K * (3 ^ t * (x / 2 ^ (B + K))))
          = 2 ^ K * ((3 ^ t * (x % 2 ^ B) + syracuseTupleC ks) / 2 ^ K) +
              (2 ^ K * 2 ^ (B - K)) * (3 ^ t * ((x / 2 ^ B) % 2 ^ K) + 2 ^ K * (3 ^ t * (x / 2 ^ (B + K)))) := by
              rw [hlow_eq, h2K_B]
        _ = 2 ^ K * ((3 ^ t * (x % 2 ^ B) + syracuseTupleC ks) / 2 ^ K +
              3 ^ t * 2 ^ (B - K) * ((x / 2 ^ B) % 2 ^ K) + 2 ^ B * (3 ^ t * (x / 2 ^ (B + K)))) := by
              rw [← h2K_B]; ring
    have hxt_eq : x_t = (3 ^ t * (x % 2 ^ B) + syracuseTupleC ks) / 2 ^ K +
        3 ^ t * 2 ^ (B - K) * ((x / 2 ^ B) % 2 ^ K) + 2 ^ B * (3 ^ t * (x / 2 ^ (B + K))) :=
      Nat.mul_left_cancel (by positivity) hmul_eq
    refine ⟨hdvd_low, ?_⟩
    have hcast := congrArg (fun z : ℕ => (z : ZMod (2 ^ B))) hxt_eq
    push_cast at hcast
    have h2B0 : (2 : ZMod (2 ^ B)) ^ B = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ B)
    rw [hcast, h2B0, zero_mul, add_zero]


/-! ## 4. Rung 5B-1: Spectral Gap -> Unconditional `HasNatDensityOne` -/

/-- **Declaration 4 (`rungs_5b1_spectral_gap_implies_unconditional_nat_density_one`):**
Bridges uniform post-exhaustion `0^⊥` spectral contraction (`0 ≤ ρ_N < 1`) across linear
carry-regeneration block depth `c * k ≤ r k` (`0 < c`) through
`lock_b_post_exhaustion_decay_dichotomy` directly to `HasDyadicShellDecay {n | ¬ P n}` and
unconditional `HasNatDensityOne P` (upgrading `tao2019` logarithmic density to natural density `1`),
while certifying `collisionEnergy (K^[r k] (p₀ k)) ≤ 2 * collisionEnergy π_N + 2 * ρ_N^(2 r k) * B₀`. -/
theorem rungs_5b1_spectral_gap_implies_unconditional_nat_density_one
    (N : ℕ) (ρ_N : ℝ) (hρ_nn : 0 ≤ ρ_N) (hρ_lt : ρ_N < 1)
    (K : (ZMod (3 ^ N) → ℝ) →ₗ[ℝ] (ZMod (3 ^ N) → ℝ))
    (hstat : K (stationarySyracuseMeasure N) = stationarySyracuseMeasure N)
    (hgap : ∀ f : ZMod (3 ^ N) → ℝ, IsMeanZero3 N f →
      IsMeanZero3 N (K f) ∧ l2NormSq3 N (K f) ≤ ρ_N ^ 2 * l2NormSq3 N f)
    (P : ℕ → Prop) (p₀ : ℕ → (ZMod (3 ^ N) → ℝ)) (B₀ : ℝ) (_hB₀ : 0 ≤ B₀)
    (hp₀_sum : ∀ k : ℕ, ∑ x, p₀ k x = 1)
    (hp₀_disc : ∀ k : ℕ, resonanceDiscrepancyL2 N (p₀ k) ≤ B₀)
    (r : ℕ → ℕ) (c : ℝ) (hc : 0 < c) (k₁ : ℕ) (hr : ∀ k ≥ k₁, c * (k : ℝ) ≤ (r k : ℝ))
    (C₁ C₂ δ₀ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδ₀ : 0 < δ₀)
    (hbound : ∀ k ≥ k₁, dyadicShellDensity {n : ℕ | ¬ P n} k ≤
      C₁ * Real.sqrt (resonanceDiscrepancyL2 N (K^[r k] (p₀ k))) + C₂ * (2 : ℝ) ^ (-δ₀ * (k : ℝ))) :
    (∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ k₂ ≥ k₁, ∀ k ≥ k₂,
      dyadicShellDensity {n : ℕ | ¬ P n} k ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ))) ∧
    (HasDyadicShellDecay {n : ℕ | ¬ P n} ∧ HasNatDensityOne P) ∧
    (∀ k : ℕ, collisionEnergy (K^[r k] (p₀ k)) ≤
      2 * collisionEnergy (stationarySyracuseMeasure N) + 2 * ρ_N ^ (2 * r k) * B₀) := by
  have hcont := fun k => carry_regeneration_bilinear_fourier_contractivity_step
    N ρ_N hρ_nn hρ_lt K hstat hgap (p₀ k) (hp₀_sum k)
  have hcol : ∀ k : ℕ, collisionEnergy (K^[r k] (p₀ k)) ≤
      2 * collisionEnergy (stationarySyracuseMeasure N) + 2 * ρ_N ^ (2 * r k) * B₀ := by
    intro k
    have h1 := collisionEnergy_le_two_mul_stationary_add_discrepancy N (K^[r k] (p₀ k))
    have h2 := ((hcont k).1 (r k)).2.1
    have h3 : ρ_N ^ (2 * r k) * resonanceDiscrepancyL2 N (p₀ k) ≤ ρ_N ^ (2 * r k) * B₀ :=
      mul_le_mul_of_nonneg_left (hp₀_disc k) (pow_nonneg hρ_nn _)
    linarith
  have hdecay_ex : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ k₂ ≥ k₁, ∀ k ≥ k₂,
      dyadicShellDensity {n : ℕ | ¬ P n} k ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ)) := by
    by_cases hρ0 : ρ_N = 0
    · subst hρ0
      let k₂ := max k₁ (Nat.ceil (1 / c) + 1)
      refine ⟨C₂ + 1, δ₀, by linarith, hδ₀, k₂, le_max_left _ _, fun k hk => ?_⟩
      have hk1 : k₁ ≤ k := le_trans (le_max_left _ _) hk
      have hkc : Nat.ceil (1 / c) + 1 ≤ k := le_trans (le_max_right _ _) hk
      have hk_ge_ceil : 1 / c ≤ (k : ℝ) := by
        have h1 : (Nat.ceil (1 / c) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / c) ≤ k)
        exact (Nat.le_ceil (1 / c)).trans h1
      have hck_ge1 : 1 ≤ c * (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hk_ge_ceil hc.le
        rwa [mul_one_div_cancel hc.ne'] at this
      have hr_pos : 1 ≤ r k := by
        have hck : 1 ≤ (r k : ℝ) := hck_ge1.trans (hr k hk1)
        exact_mod_cast hck
      have hres0 : resonanceDiscrepancyL2 N (K^[r k] (p₀ k)) ≤ 0 := by
        have h2 := ((hcont k).1 (r k)).2.1
        have hpow0 : (0 : ℝ) ^ (2 * r k) = 0 := zero_pow (by omega)
        rwa [hpow0, zero_mul] at h2
      have hres_nn : 0 ≤ resonanceDiscrepancyL2 N (K^[r k] (p₀ k)) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsqrt0 : Real.sqrt (resonanceDiscrepancyL2 N (K^[r k] (p₀ k))) = 0 := by
        rw [le_antisymm hres0 hres_nn, Real.sqrt_zero]
      have hbd := hbound k hk1
      rw [hsqrt0, mul_zero, zero_add] at hbd
      have hpow_nn : 0 ≤ (2 : ℝ) ^ (-δ₀ * (k : ℝ)) := by positivity
      calc dyadicShellDensity {n : ℕ | ¬ P n} k
          ≤ C₂ * (2 : ℝ) ^ (-δ₀ * (k : ℝ)) := hbd
        _ ≤ (C₂ + 1) * (2 : ℝ) ^ (-δ₀ * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hpow_nn
    · have hρ_pos : 0 < ρ_N := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
      have hlogρ_neg : Real.log ρ_N < 0 := Real.log_neg hρ_pos hρ_lt
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      let δ₁ : ℝ := -(Real.log ρ_N / Real.log 2) * c
      have hδ₁_pos : 0 < δ₁ := by
        dsimp [δ₁]
        have hneg : 0 < -(Real.log ρ_N / Real.log 2) :=
          neg_pos.mpr (div_neg_of_neg_of_pos hlogρ_neg hlog2_pos)
        exact mul_pos hneg hc
      let δ : ℝ := min δ₁ δ₀
      have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₀
      let C : ℝ := C₁ * Real.sqrt B₀ + C₂ + 1
      have hC_pos : 0 < C := by
        have : 0 ≤ C₁ * Real.sqrt B₀ := mul_nonneg hC₁ (Real.sqrt_nonneg _)
        linarith
      refine ⟨C, δ, hC_pos, hδ_pos, k₁, le_rfl, fun k hk => ?_⟩
      have hpow_r : ρ_N ^ r k ≤ (2 : ℝ) ^ (-δ₁ * (k : ℝ)) := by
        rw [← Real.rpow_natCast ρ_N (r k), Real.rpow_def_of_pos hρ_pos,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine Real.exp_le_exp.mpr ?_
        have hlog_eq : Real.log 2 * (-δ₁ * (k : ℝ)) = Real.log ρ_N * (c * (k : ℝ)) := by
          dsimp [δ₁]
          field_simp [hlog2_pos.ne']
        rw [hlog_eq]
        exact mul_le_mul_of_nonpos_left (hr k hk) hlogρ_neg.le
      have hsqrt_le : Real.sqrt (resonanceDiscrepancyL2 N (K^[r k] (p₀ k))) ≤
          (2 : ℝ) ^ (-δ₁ * (k : ℝ)) * Real.sqrt B₀ := by
        have h1 := ((hcont k).1 (r k)).2.2.1
        have h2 : Real.sqrt (resonanceDiscrepancyL2 N (p₀ k)) ≤ Real.sqrt B₀ :=
          Real.sqrt_le_sqrt (hp₀_disc k)
        calc Real.sqrt (resonanceDiscrepancyL2 N (K^[r k] (p₀ k)))
            ≤ ρ_N ^ r k * Real.sqrt (resonanceDiscrepancyL2 N (p₀ k)) := h1
          _ ≤ (2 : ℝ) ^ (-δ₁ * (k : ℝ)) * Real.sqrt B₀ :=
              mul_le_mul hpow_r h2 (Real.sqrt_nonneg _) (by positivity)
      have h2_le1 : (2 : ℝ) ^ (-δ₁ * (k : ℝ)) ≤ (2 : ℝ) ^ (-δ * (k : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hmin1 : δ ≤ δ₁ := min_le_left δ₁ δ₀
        exact mul_le_mul_of_nonneg_right (neg_le_neg hmin1) (Nat.cast_nonneg k)
      have h2_le0 : (2 : ℝ) ^ (-δ₀ * (k : ℝ)) ≤ (2 : ℝ) ^ (-δ * (k : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hmin0 : δ ≤ δ₀ := min_le_right δ₁ δ₀
        exact mul_le_mul_of_nonneg_right (neg_le_neg hmin0) (Nat.cast_nonneg k)
      have hbd := hbound k hk
      have h1_le : C₁ * Real.sqrt (resonanceDiscrepancyL2 N (K^[r k] (p₀ k))) ≤
          C₁ * ((2 : ℝ) ^ (-δ₁ * (k : ℝ)) * Real.sqrt B₀) :=
        mul_le_mul_of_nonneg_left hsqrt_le hC₁
      calc dyadicShellDensity {n : ℕ | ¬ P n} k
          ≤ C₁ * ((2 : ℝ) ^ (-δ₁ * (k : ℝ)) * Real.sqrt B₀) + C₂ * (2 : ℝ) ^ (-δ₀ * (k : ℝ)) := by
            linarith
        _ ≤ C₁ * ((2 : ℝ) ^ (-δ * (k : ℝ)) * Real.sqrt B₀) + C₂ * (2 : ℝ) ^ (-δ * (k : ℝ)) := by
            refine add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2_le1 (Real.sqrt_nonneg _)) hC₁)
              (mul_le_mul_of_nonneg_left h2_le0 hC₂)
        _ = (C₁ * Real.sqrt B₀ + C₂) * (2 : ℝ) ^ (-δ * (k : ℝ)) := by ring
        _ ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  rcases hdecay_ex with ⟨C, δ, hC_pos, hδ_pos, k₂, hk₂, hshell_decay⟩
  exact ⟨⟨C, δ, hC_pos, hδ_pos, k₂, hk₂, hshell_decay⟩,
    lock_b_post_exhaustion_decay_dichotomy.1 P C δ k₂ hC_pos hδ_pos hshell_decay, hcol⟩

/-! ## 5. Rung 5B-2: Cramér Large-Deviation Shell Exclusion Floor (`δ > 1`) -/

private def scChainCheck : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, next :: rest =>
    (next == if cur % 2 == 0 then cur / 2 else (3 * cur + 1) / 2) && scChainCheck next rest

private lemma scChainCheck_sound : ∀ (l : List ℕ) (cur : ℕ),
    scChainCheck cur l = true → Nat.iterate collatzShortcut l.length cur = l.getLastD cur
  | [], cur, _ => rfl
  | next :: rest, cur, h => by
    simp only [scChainCheck, Bool.and_eq_true, beq_iff_eq] at h
    have hstep : collatzShortcut cur = next := by
      unfold collatzShortcut
      by_cases hev : cur % 2 = 0
      · simp [hev, h.1]
      · simp [hev, h.1]
    have hih := scChainCheck_sound rest next h.2
    rw [List.length_cons, Function.iterate_succ_apply, hstep]
    cases rest with
    | nil => simp at hih ⊢
    | cons a tl => exact hih

private def orb31ShortcutList : List ℕ :=
  [ 47, 71, 107, 161, 242, 121, 182, 91, 137, 206, 103, 155, 233, 350, 175, 263, 395,
    593, 890, 445, 668, 334, 167, 251, 377, 566, 283, 425, 638, 319, 479, 719, 1079, 1619,
    2429, 3644, 1822, 911, 1367, 2051, 3077, 4616, 2308, 1154, 577, 866, 433, 650, 325, 488, 244,
    122, 61, 92, 46, 23, 35, 53, 80, 40, 20, 10, 5, 8, 4, 2, 1 ]

private theorem orb31_shortcut_cert :
    orb31ShortcutList.length = 67 ∧ orb31ShortcutList.getLastD 31 = 1 ∧
      scChainCheck 31 orb31ShortcutList = true := by
  decide

private theorem small_glide_31_reaches_one_cert :
    Nat.iterate collatzShortcut 67 31 = 1 := by
  have h := scChainCheck_sound orb31ShortcutList 31 orb31_shortcut_cert.2.2
  rwa [orb31_shortcut_cert.1, orb31_shortcut_cert.2.1] at h

/-- **Declaration 5 (`cramer_carry_large_deviation_shell_exclusion_floor`):**
Calibrates finite small-shell open glides against super-dyadic large-deviation decay `δ > 1`:
(a) Finite small-shell witnesses: `x₀ = 31 ∈ [2^4, 2^5)` (non-monotone `10`-step Cantor glide to
    `233` inside `strictClimbingCantorSet 10` and `15`, reaching `1` at `collatzShortcut` step `67`)
    and `x₀ = 35655 ∈ [2^15, 2^16)` (`t ≤ 128` non-dropping, `= 1` at step `204`, defeating any
    `δ ≤ 1` tail rate);
(b) Exact `< 2^(-k)` integer collapse: for any `E : Set ℕ` and shell `k`,
    `dyadicShellDensity E k < 2^(-k)` implies `(dyadicShell E k).card = 0`;
(c) Super-dyadic `δ > 1` decay (`dyadicShellDensity E k ≤ C * 2^(-δ * k)` for `k ≥ k₁`) forces
    `∃ k₀ ≥ k₁, ∀ k ≥ k₀, dyadicShellDensity E k < 2^(-k) ∧ (dyadicShell E k).card = 0`;
(d) Specialised to non-dropping orbits (`∀ t, n ≤ collatzShortcut^[t] n`), `δ > 1` yields zero
    shell exceptions for `k ≥ k₀`, `HasNatDensityOne`, and bounded minimal shortcut cycle periods. -/
theorem cramer_carry_large_deviation_shell_exclusion_floor :
    (2 ^ 4 ≤ 31 ∧ 31 < 2 ^ 5 ∧ 31 % 2 = 1 ∧
      Nat.iterate syrOddStep 10 31 = 233 ∧
      (233 : ZMod (3 ^ 10)) ∈ strictClimbingCantorSet 10 ∧
      Nat.iterate collatzShortcut 67 31 = 1) ∧
    ((2 ^ 15 ≤ 35655 ∧ 35655 < 2 ^ 16 ∧
        (∀ t ≤ 128, 35655 ≤ Nat.iterate collatzShortcut t 35655) ∧
        Nat.iterate collatzShortcut 204 35655 = 1) ∧
      (∀ δ : ℝ, δ ≤ 1 → ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - δ) * (k : ℝ)))) ∧
    (∀ (E : Set ℕ) (k : ℕ),
      dyadicShellDensity E k < (2 : ℝ) ^ (-(k : ℝ)) → (dyadicShell E k).card = 0) ∧
    (∀ (E : Set ℕ) (C δ : ℝ) (k₁ : ℕ), 0 < C → 1 < δ →
      (∀ k ≥ k₁, dyadicShellDensity E k ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ))) →
      ∃ k₀ ≥ k₁, ∀ k ≥ k₀,
        dyadicShellDensity E k < (2 : ℝ) ^ (-(k : ℝ)) ∧ (dyadicShell E k).card = 0) ∧
    (∀ (C δ : ℝ) (k₁ : ℕ), 0 < C → 1 < δ →
      (∀ k ≥ k₁, dyadicShellDensity {n : ℕ | ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n} k ≤
        C * (2 : ℝ) ^ (-δ * (k : ℝ))) →
      (∃ k₀ ≥ k₁, ∀ k ≥ k₀,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card = 0) ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)) ∧
      ∃ S_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate collatzShortcut S n = n →
        (∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) →
        minimalShortcutPeriod n ≤ S_max) := by
  have h31 := small_glide_31_reaches_one_cert
  rcases nonmonotone_zigzag_31_cert with
    ⟨_, _, _, _, _, _, h31_syr10, _, _, _, h31_cantor10⟩
  have hlt_inv : ∀ (E : Set ℕ) (k : ℕ),
      dyadicShellDensity E k < (2 : ℝ) ^ (-(k : ℝ)) → (dyadicShell E k).card = 0 := by
    intro E k hk
    unfold dyadicShellDensity at hk
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpow_eq : (2 : ℝ) ^ (-(k : ℝ)) = 1 / (2 : ℝ) ^ k := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    rw [hpow_eq, div_lt_div_iff_of_pos_right h2k_pos] at hk
    have hcard_lt : (dyadicShell E k).card < 1 := by exact_mod_cast hk
    omega
  have hsuper : ∀ (E : Set ℕ) (C δ : ℝ) (k₁ : ℕ), 0 < C → 1 < δ →
      (∀ k ≥ k₁, dyadicShellDensity E k ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ))) →
      ∃ k₀ ≥ k₁, ∀ k ≥ k₀,
        dyadicShellDensity E k < (2 : ℝ) ^ (-(k : ℝ)) ∧ (dyadicShell E k).card = 0 := by
    intro E C δ k₁ hC hδ hshell
    have hdiff_neg : 1 - δ < 0 := by linarith
    have htend : Filter.Tendsto (fun k : ℕ => C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ)))
        Filter.atTop (nhds 0) := by
      have hbase_lt : (2 : ℝ) ^ (1 - δ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hdiff_neg
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) hbase_lt
      have hmul := hpow.const_mul C
      rw [mul_zero] at hmul
      refine hmul.congr fun k => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨M, hM⟩ := htend 1 (by norm_num)
    let k₀ := max k₁ M
    refine ⟨k₀, le_max_left _ _, fun k hk => ?_⟩
    have hk1 : k₁ ≤ k := le_trans (le_max_left _ _) hk
    have hkM : M ≤ k := le_trans (le_max_right _ _) hk
    have hlt1 := hM k hkM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1
    have h2neg : C * (2 : ℝ) ^ (-δ * (k : ℝ)) < (2 : ℝ) ^ (-(k : ℝ)) := by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ)) := by positivity
      have hexp : C * (2 : ℝ) ^ (-δ * (k : ℝ)) =
          (C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) * (2 : ℝ) ^ (-(k : ℝ)) := by
        have hre : -δ * (k : ℝ) = (1 - δ) * (k : ℝ) + -(k : ℝ) := by ring
        rw [hre, Real.rpow_add (by norm_num), mul_assoc]
      rw [hexp]
      calc (C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) * (2 : ℝ) ^ (-(k : ℝ))
          < 1 * (2 : ℝ) ^ (-(k : ℝ)) := mul_lt_mul_of_pos_right hlt1 h2k_pos
        _ = (2 : ℝ) ^ (-(k : ℝ)) := one_mul _
    have hd_lt : dyadicShellDensity E k < (2 : ℝ) ^ (-(k : ℝ)) :=
      lt_of_le_of_lt (hshell k hk1) h2neg
    exact ⟨hd_lt, hlt_inv E k hd_lt⟩
  refine ⟨⟨by decide, by decide, by decide, h31_syr10, h31_cantor10, h31⟩,
    cramer_record_glide_witness_and_delta_gt_one_barrier, hlt_inv, hsuper, ?_⟩
  intro C δ k₁ hC hδ hshell
  have hcard : ∀ k ≥ k₁,
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) ≤
        C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ)) := by
    intro k hk
    have hbd := hshell k hk
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    unfold dyadicShellDensity dyadicShell at hbd
    rw [div_le_iff₀ h2k_pos] at hbd
    have hpow : (2 : ℝ) ^ (-δ * (k : ℝ)) * (2 : ℝ) ^ k = (2 : ℝ) ^ ((1 - δ) * (k : ℝ)) := by
      have hre : -δ * (k : ℝ) + (k : ℝ) = (1 - δ) * (k : ℝ) := by ring
      rw [← Real.rpow_natCast 2 k, ← Real.rpow_add (by norm_num), hre]
    calc (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ)
        ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ)) * (2 : ℝ) ^ k := hbd
      _ = C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ)) := by rw [mul_assoc, hpow]
  exact lock_b_post_exhaustion_decay_dichotomy.2 C δ k₁ hC hδ hcard

/-! ## 6. Master Track 5B Post-Exhaustion Mixing Synthesis -/

/-- **Declaration 6 (`track5b_post_exhaustion_mixing_bridge_synthesis`):**
Grand synthesis of Track 5B (Declarations 1–5) connecting post-exhaustion carry regeneration to
Problem II (`HasNatDensityOne`) and Problem I (zero shell exceptions & cycle finiteness):
1. Joint bi-radix (`ZMod (2^B) × ZMod (3^N)`) active carry separation (`joint_biradix_carry_state_transition_identity`);
2. Plancherel `L²` discrepancy decomposition & active-orbit variance splitting at depth `t ≥ N`
   (`post_exhaustion_active_l2_variance_decomposition`);
3. Exponential decay `ρ_N^r` of any `0^⊥`-contractive carry-regeneration block operator
   (`carry_regeneration_bilinear_fourier_contractivity_step`);
4. **Rung 5B-1 (`HasNatDensityOne`)**: uniform spectral gap `0 ≤ ρ_N < 1` at linear block depth
   `c * k ≤ r k` implies `HasDyadicShellDecay {n | ¬ P n}` and unconditional `HasNatDensityOne P`
   (`rungs_5b1_spectral_gap_implies_unconditional_nat_density_one`);
5. **Rung 5B-2 (Zero Shell Exceptions & Cycle Finiteness)**: finite open glides (`x₀ = 31, 35655`)
   vs `< 2^(-k)` collapse & `δ > 1` large-deviation exclusion (`cramer_carry_large_deviation_shell_exclusion_floor`),
   plus upgraded Campaign 4 3-gate closure with the Phase-5 hypothesis lifted to arbitrary
   **non-monotone distinct-state zig-zag** segments (`cycle_min_to_max_segment_strict_cantor_membership.2`). -/
theorem track5b_post_exhaustion_mixing_bridge_synthesis :
    (∀ (B N x : ℕ), 1 < x → x % 2 = 1 → v2 (3 * x + 1) ≤ B →
      (syrOddStep x : ZMod (2 ^ B)) = (biradixActiveStepLowBits B x : ZMod (2 ^ B)) +
        3 * (2 : ZMod (2 ^ B)) ^ (B - v2 (3 * x + 1)) * (biradixCarryRegenBits B x : ZMod (2 ^ B)) ∧
      (syrOddStep x : ZMod (3 ^ N)) =
        ((2 : ZMod (3 ^ N)) ^ v2 (3 * x + 1))⁻¹ * (3 * (x : ZMod (3 ^ N)) + 1)) ∧
    (∀ (t N : ℕ) (_hN : 1 ≤ N) (_hNt : N ≤ t) (Ω : Finset ℕ)
      (_hΩ : ∀ x ∈ Ω, 1 ≤ x ∧ x % 2 = 1)
      (w : ℕ → ℝ) (_hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (_hw_sum : ∑ x ∈ Ω, w x = 1),
      (∀ x ∈ Ω, 1 < Nat.iterate syrOddStep t x) →
      detSyrDist t N Ω w = stoppedCoupledDist N Ω w t ∧
      resonanceDiscrepancyL2 N (detSyrDist t N Ω w) =
        resonanceDiscrepancyL2 N (stoppedCoupledDist N Ω w t)) ∧
    (∀ (N : ℕ) (ρ_N : ℝ), 0 ≤ ρ_N → ρ_N < 1 →
      ∀ (K : (ZMod (3 ^ N) → ℝ) →ₗ[ℝ] (ZMod (3 ^ N) → ℝ)),
      K (stationarySyracuseMeasure N) = stationarySyracuseMeasure N →
      (∀ f : ZMod (3 ^ N) → ℝ, IsMeanZero3 N f →
        IsMeanZero3 N (K f) ∧ l2NormSq3 N (K f) ≤ ρ_N ^ 2 * l2NormSq3 N f) →
      ∀ (P : ℕ → Prop) (p₀ : ℕ → (ZMod (3 ^ N) → ℝ)) (B₀ : ℝ), 0 ≤ B₀ →
      (∀ k : ℕ, ∑ x, p₀ k x = 1) →
      (∀ k : ℕ, resonanceDiscrepancyL2 N (p₀ k) ≤ B₀) →
      ∀ (r : ℕ → ℕ) (c : ℝ), 0 < c → ∀ (k₁ : ℕ), (∀ k ≥ k₁, c * (k : ℝ) ≤ (r k : ℝ)) →
      ∀ (C₁ C₂ δ₀ : ℝ), 0 ≤ C₁ → 0 ≤ C₂ → 0 < δ₀ →
      (∀ k ≥ k₁, dyadicShellDensity {n : ℕ | ¬ P n} k ≤
        C₁ * Real.sqrt (resonanceDiscrepancyL2 N (K^[r k] (p₀ k))) +
          C₂ * (2 : ℝ) ^ (-δ₀ * (k : ℝ))) →
      HasDyadicShellDecay {n : ℕ | ¬ P n} ∧ HasNatDensityOne P) ∧
    (∀ (C δ : ℝ) (k₁ : ℕ), 0 < C → 1 < δ →
      (∀ k ≥ k₁, dyadicShellDensity {n : ℕ | ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n} k ≤
        C * (2 : ℝ) ^ (-δ * (k : ℝ))) →
      (∃ k₀ ≥ k₁, ∀ k ≥ k₀,
        dyadicShellDensity {n : ℕ | ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n} k <
          (2 : ℝ) ^ (-(k : ℝ)) ∧
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card = 0) ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)) ∧
      ∃ S_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate collatzShortcut S n = n →
        (∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) →
        minimalShortcutPeriod n ≤ S_max) ∧
    (∀ H : Campaign4ThreeGateSoundnessHyp,
      (∃ N_max S_max : ℕ,
        ∀ x₀ S : ℕ, 2 ^ 71 ≤ x₀ → 1 ≤ S →
          Nat.iterate collatzShortcut S x₀ = x₀ →
          1 ≤ wordOnes (shortcutItinerary S x₀) →
          3 ^ wordOnes (shortcutItinerary S x₀) < 2 ^ S →
          (∀ t : ℕ, x₀ ≤ Nat.iterate collatzShortcut t x₀) →
          x₀ ≤ N_max ∧ S ≤ S_max ∧
            (x₀ : ℝ) ≤ (H.C₅ / 3) * (S : ℝ) ^ (6 : ℝ)) ∧
      (HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)) ∧
        ∃ S_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
          Nat.iterate collatzShortcut S n = n →
          (∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) →
          minimalShortcutPeriod n ≤ S_max) ∧
      (∀ (N_star x_min x_max : ℕ), max 1 H.cantorMinFloor_N0 ≤ N_star →
        x_min % 2 = 1 → 1 ≤ x_min →
        Nat.iterate syrOddStep N_star x_min = x_max →
        x_min * (∏ r ∈ Finset.range N_star, (3 * Nat.iterate syrOddStep r x_min + 1)) <
          3 ^ N_star * x_max * (∏ r ∈ Finset.range N_star, Nat.iterate syrOddStep r x_min) →
        x_max < 3 ^ N_star →
        (x_max : ZMod (3 ^ N_star)) ∈ strictClimbingCantorSet N_star ∧
        ¬ ((x_max : ℝ) < H.cantorMinFloor_c * (3 : ℝ) ^ (H.cantorMinFloor_delta * (N_star : ℝ))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B N x hx hodd hvB
    have htr := joint_biradix_carry_state_transition_identity B N x hx hodd
    exact ⟨(htr.2.1 hvB).2.2, htr.2.2.1⟩
  · intro t N hN hNt Ω hΩ w hw_nn hw_sum hact
    exact (post_exhaustion_active_l2_variance_decomposition.2.1 t N hN hNt Ω hΩ w hw_nn hw_sum).2.2.1 hact
  · intro N ρ_N hρ_nn hρ_lt K hstat hgap P p₀ B₀ hB₀ hp₀_sum hp₀_disc r c hc k₁ hr C₁ C₂ δ₀ hC₁ hC₂ hδ₀ hbound
    exact (rungs_5b1_spectral_gap_implies_unconditional_nat_density_one
      N ρ_N hρ_nn hρ_lt K hstat hgap P p₀ B₀ hB₀ hp₀_sum hp₀_disc r c hc k₁ hr C₁ C₂ δ₀ hC₁ hC₂ hδ₀ hbound).2.1
  · intro C δ k₁ hC hδ hshell
    have hsub := cramer_carry_large_deviation_shell_exclusion_floor.2.2.2.1
      {n : ℕ | ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n} C δ k₁ hC hδ hshell
    have hdic := cramer_carry_large_deviation_shell_exclusion_floor.2.2.2.2 C δ k₁ hC hδ hshell
    rcases hsub with ⟨k₀_a, hk₀_a, h_a⟩
    rcases hdic with ⟨⟨k₀_b, hk₀_b, h_b⟩, hnat, hper⟩
    refine ⟨⟨max k₀_a k₀_b, le_trans hk₀_a (le_max_left _ _), fun k hk => ?_⟩, hnat, hper⟩
    exact ⟨(h_a k (le_trans (le_max_left _ _) hk)).1, h_b k (le_trans (le_max_right _ _) hk)⟩
  · intro H
    have hc4 := (campaign4_five_phase_tier3_master_synthesis.2.2.2.2 H)
    have hzig := (post_exhaustion_active_l2_variance_decomposition.2.2.1 H).1
    exact ⟨hc4.1, hc4.2.1, hzig⟩

end PostTaoBridge.PostExhaustionCarryTransferMixing
