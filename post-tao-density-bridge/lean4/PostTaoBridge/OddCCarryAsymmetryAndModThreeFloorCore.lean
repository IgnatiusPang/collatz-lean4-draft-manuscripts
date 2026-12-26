/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.CondEntropyCarryFlattening
import PostTaoBridge.TaoSyracuseRenewalCore
import PostTaoBridge.OddCModularTwistedTransferCore
import PostTaoBridge.OddCStationaryMomentsAndCheckpointCore
import PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingBase

/-!
# Odd-`c` Base-`2`/`3` Carry Asymmetry & Mod-`3` Renewal Floor (`PT #273`)

Universal odd-`c` (`c : ℕ`, `c % 2 = 1`, `c % 3 ≠ 0`, and `c : ℤ`, `c % 3 ≠ 0`) lift of the
un-lifted base-`2`/`3` carry asymmetry theorems in `CondEntropyCarryFlattening` and renewal
floor theorems in `TaoSyracuseRenewalCore` (Declarations `#75, #77, #78`), reusing `popcount2`,
`carries2`, `syracusePeriod`, `syracuseWeight`, `zmodChar3`, `fourierCoeff3`,
`syracuseRenewalOpC`, `stationarySyracuseMeasureC`, `mulOddCEquiv`,
`stationarySyracuseMeasure_one_vals`, and `coarse_mod_three_collision_floor_barrier` with zero
cloned helpers:

1. **`carries2_three_mul_add_c_eq`:**
   Exact binary carry-deficit identity `carries2 (2 * n) (n + c) + popcount2 (3 * n + c) = popcount2 n + popcount2 (n + c)`
   for all `c, n : ℕ`.
2. **`carry_asymmetry_three_mul_add_vs_sub_odd_c`:**
   For every odd `c ≥ 1` and every odd `n ≥ 1` with `c < 3 * n`,
   `min (padicValNat 2 (3 * n + c)) (padicValNat 2 (3 * n - c)) = 1`.
3. **`odd_run_two_pow_sub_one_v2_odd_c`:**
   For every odd `c ≥ 1` with `c % 3 ≠ 0`, writing `v₀ := padicValNat 2 (Int.natAbs ((c : ℤ) - 3))`,
   one has `1 ≤ v₀` and `padicValNat 2 (3 * (2 ^ r - 1) + c) = v₀` for all `r > v₀` (specialising
   to `1` for all `r ≥ 2` at both `c = 1` and `c = 5`, while `c = 3` yields unbounded `r`).
4. **`syracuseRenewalOpC_fourier_valuation_shift`:**
   Exact one-step additive Fourier shift formula for `syracuseRenewalOpC c N`, `3 ^ t`-divisibility
   of shifted frequencies, and `N`-step annihilation `(3 : ZMod (3 ^ N)) ^ N * ξ = 0` for all `c : ℤ`.
5. **`coarse_mod_three_collision_floor_barrier_odd_c` & `tao2019_fine_coset_condEntropy3_saturation_odd_c`:**
   Exact mod-`3` stationary marginals (`(0, 1/3, 2/3)` for `c % 3 = 1`, `(0, 2/3, 1/3)` for
   `c % 3 = 2`), exact `finEntropy (stationarySyracuseMeasureC c 1) = log 3 - (2 / 3) * log 2`,
   anti-trap `L²` floor `(5 / 3) ≤ 3 ^ N * collisionEnergy (stationarySyracuseMeasureC c N)`, and
   fine-coset `condEntropy3` saturation under `marginal3 N 1 hN p = stationarySyracuseMeasureC c 1`.
6. **`carry_and_mod_three_five_trap_and_sharpness_witness`:**
   Certifies `3x + 5` compatibility (`{1, 19, 23}` carry valuations, `v₂(3*(2^r-1)+5) = 1`,
   `stationarySyracuseMeasureC 5 1 = (0, 2/3, 1/3)`), even-`c` sharpness (`c = 2`), and `c = 3`
   sharpness (unbounded run exit `r` and `stationarySyracuseMeasureC 3 1 0 = 1`, `finEntropy = 0`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCCarryAsymmetryAndModThreeFloorCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCStationaryMomentsAndCheckpointCore

/-! ## 1. Universal Odd-`c` Binary Carry Deficit, Complementarity, & Ascending-Run Exit -/

/-- Exact binary carry-deficit identity for `3 * n + c` (`∀ c n : ℕ`). -/
theorem carries2_three_mul_add_c_eq (c n : ℕ) :
    carries2 (2 * n) (n + c) + popcount2 (3 * n + c) = popcount2 n + popcount2 (n + c) := by
  unfold carries2
  have h2n : popcount2 (2 * n) = popcount2 n := popcount2_two_mul n
  have hadd : 2 * n + (n + c) = 3 * n + c := by ring
  have hle := popcount2_add_le (2 * n) (n + c)
  rw [hadd, h2n] at hle ⊢
  omega

/-- Parity-carry complementarity for all odd `c` and odd `n` with `c < 3 * n`:
`min (padicValNat 2 (3 * n + c)) (padicValNat 2 (3 * n - c)) = 1`. -/
theorem carry_asymmetry_three_mul_add_vs_sub_odd_c {c n : ℕ}
    (hc_odd : c % 2 = 1) (hn_odd : n % 2 = 1) (hlt : c < 3 * n) :
    min (padicValNat 2 (3 * n + c)) (padicValNat 2 (3 * n - c)) = 1 := by
  have h2ne1 : (2 : ℕ) ≠ 1 := by decide
  have hpos1 : 3 * n + c ≠ 0 := by omega
  have hpos2 : 3 * n - c ≠ 0 := by omega
  have hdvd1 : 2 ^ 1 ∣ 3 * n + c := by omega
  have hdvd2 : 2 ^ 1 ∣ 3 * n - c := by omega
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  have hv1 : 1 ≤ multiplicity 2 (3 * n + c) :=
    (Nat.pow_dvd_iff_le_multiplicity h2ne1 hpos1).mp hdvd1
  have hv2 : 1 ≤ multiplicity 2 (3 * n - c) :=
    (Nat.pow_dvd_iff_le_multiplicity h2ne1 hpos2).mp hdvd2
  have hnot_both : ¬ (4 ∣ 3 * n + c ∧ 4 ∣ 3 * n - c) := by
    rintro ⟨h41, h42⟩
    have hdiff : 4 ∣ (3 * n + c) - (3 * n - c) := Nat.dvd_sub h41 h42
    have heq : (3 * n + c) - (3 * n - c) = 2 * c := by omega
    rw [heq] at hdiff
    omega
  by_cases h41 : 4 ∣ 3 * n + c
  · have hn42 : ¬ (4 ∣ 3 * n - c) := fun h => hnot_both ⟨h41, h⟩
    have hle1 : multiplicity 2 (3 * n - c) ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ multiplicity 2 (3 * n - c) := by omega
      exact hn42 (by simpa using (Nat.pow_dvd_iff_le_multiplicity h2ne1 hpos2).mpr hge2)
    omega
  · have hle1 : multiplicity 2 (3 * n + c) ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ multiplicity 2 (3 * n + c) := by omega
      exact h41 (by simpa using (Nat.pow_dvd_iff_le_multiplicity h2ne1 hpos1).mpr hge2)
    omega

/-- Exact ascending-run exit valuation for every odd `c` with `c % 3 ≠ 0`:
for all `r > v₀ := padicValNat 2 (Int.natAbs ((c : ℤ) - 3))`,
`padicValNat 2 (3 * (2 ^ r - 1) + c) = v₀` (and `1 ≤ v₀`). -/
theorem odd_run_two_pow_sub_one_v2_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (hc_three : c % 3 ≠ 0) :
    let v₀ := padicValNat 2 (Int.natAbs ((c : ℤ) - 3))
    1 ≤ v₀ ∧ ∀ r : ℕ, v₀ < r → padicValNat 2 (3 * (2 ^ r - 1) + c) = v₀ := by
  intro v₀
  have h2ne1 : (2 : ℕ) ≠ 1 := by decide
  set d : ℕ := Int.natAbs ((c : ℤ) - 3)
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hc3 : (c : ℤ) - 3 = 0 := Int.natAbs_eq_zero.mp hd0
    have : c = 3 := by omega
    omega
  have hd_even : 2 ^ 1 ∣ d := by
    have : ((c : ℤ) - 3) % 2 = 0 := by omega
    have hnat : d % 2 = 0 := by dsimp [d]; omega
    exact by simpa using Nat.dvd_of_mod_eq_zero hnat
  have hv0_pos : 1 ≤ v₀ := by
    dsimp [v₀]
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity h2ne1 hd_ne).mp hd_even
  refine ⟨hv0_pos, fun r hr => ?_⟩
  have hpow_ge1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  set m : ℕ := 3 * (2 ^ r - 1) + c
  have hm_ne : m ≠ 0 := by
    have hc_pos : 1 ≤ c := by omega
    dsimp [m]; omega
  have hm_int : (m : ℤ) = 3 * (2 : ℤ) ^ r + ((c : ℤ) - 3) := by
    dsimp [m]
    push_cast [hpow_ge1]
    ring
  have hdvd_v0_d : 2 ^ v₀ ∣ d := by
    dsimp [v₀]
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity h2ne1 hd_ne).mpr le_rfl
  have hndvd_succ_d : ¬ 2 ^ (v₀ + 1) ∣ d := by
    intro hdvd
    have hle := (Nat.pow_dvd_iff_le_multiplicity h2ne1 hd_ne).mp hdvd
    have hv₀_eq : v₀ = multiplicity 2 d := Nat.padicValNat_def
    omega
  have hdvd_v0_c3 : (2 : ℤ) ^ v₀ ∣ (c : ℤ) - 3 :=
    Int.dvd_natAbs.mp (by exact_mod_cast hdvd_v0_d)
  have hdvd_v0_2r : (2 : ℤ) ^ v₀ ∣ 3 * (2 : ℤ) ^ r :=
    dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) hr.le) 3
  have hdvd_v0_m : 2 ^ v₀ ∣ m := by
    have hz : (2 : ℤ) ^ v₀ ∣ (m : ℤ) := by
      rw [hm_int]; exact dvd_add hdvd_v0_2r hdvd_v0_c3
    exact_mod_cast hz
  have hndvd_succ_m : ¬ 2 ^ (v₀ + 1) ∣ m := by
    intro hdvd
    have hz : (2 : ℤ) ^ (v₀ + 1) ∣ (m : ℤ) := by exact_mod_cast hdvd
    have h2r : (2 : ℤ) ^ (v₀ + 1) ∣ 3 * (2 : ℤ) ^ r :=
      dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) (by omega : v₀ + 1 ≤ r)) 3
    have hc3_dvd : (2 : ℤ) ^ (v₀ + 1) ∣ (c : ℤ) - 3 := by
      have hsub := dvd_sub hz h2r
      rwa [hm_int, add_sub_cancel_left] at hsub
    exact hndvd_succ_d (by exact_mod_cast Int.dvd_natAbs.mpr hc3_dvd)
  rw [Nat.padicValNat_def]
  refine le_antisymm ?_ ((Nat.pow_dvd_iff_le_multiplicity h2ne1 hm_ne).mp hdvd_v0_m)
  by_contra hgt
  exact hndvd_succ_m ((Nat.pow_dvd_iff_le_multiplicity h2ne1 hm_ne).mpr (by omega))

/-! ## 2. Odd-`c` Additive Fourier Valuation Shift (`syracuseRenewalOpC`) -/

private lemma fourierCoeff3_syracuseRenewalOpC (c : ℤ) (N : ℕ) (p : ZMod (3 ^ N) → ℝ)
    (ξ : ZMod (3 ^ N)) :
    fourierCoeff3 N (syracuseRenewalOpC c N p) ξ =
      ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
        (syracuseWeight N k : ℂ) *
          zmodChar3 N ξ ((c : ZMod (3 ^ N)) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) *
          fourierCoeff3 N p (3 * ξ * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) := by
  let wSum : ZMod (3 ^ N) → ZMod (3 ^ N) → ℝ := fun x y =>
    ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
      if stepMapC c N k x = y then syracuseWeight N k else 0
  have hrew : syracuseRenewalOpC c N p = fun y => ∑ x : ZMod (3 ^ N), p x * wSum x y := rfl
  unfold fourierCoeff3
  rw [hrew]
  have h1 : ∀ y : ZMod (3 ^ N),
      ((∑ x : ZMod (3 ^ N), p x * wSum x y : ℝ) : ℂ) * zmodChar3 N ξ y =
      ∑ x : ZMod (3 ^ N), ((p x : ℂ) * (wSum x y : ℂ)) * zmodChar3 N ξ y := by
    intro y
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_mul]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : ZMod (3 ^ N),
      (∑ y : ZMod (3 ^ N), ((p x : ℂ) * (wSum x y : ℂ)) * zmodChar3 N ξ y) =
      ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
        (syracuseWeight N k : ℂ) *
          zmodChar3 N ξ ((c : ZMod (3 ^ N)) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) *
          ((p x : ℂ) * zmodChar3 N (3 * ξ * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) x) := by
    intro x
    have hy : ∀ y : ZMod (3 ^ N),
        ((p x : ℂ) * (wSum x y : ℂ)) * zmodChar3 N ξ y =
        ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
          (p x : ℂ) *
            (if stepMapC c N k x = y then (syracuseWeight N k : ℂ) * zmodChar3 N ξ y else 0) := by
      intro y
      dsimp only [wSum]
      rw [Complex.ofReal_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    simp_rw [hy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    have hsumy : (∑ y : ZMod (3 ^ N),
        (if stepMapC c N k x = y then (syracuseWeight N k : ℂ) * zmodChar3 N ξ y else 0)) =
        (syracuseWeight N k : ℂ) * zmodChar3 N ξ (stepMapC c N k x) := by
      simp [eq_comm]
    rw [hsumy]
    unfold stepMapC
    have hring : (3 * x + (c : ZMod (3 ^ N))) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) =
        (c : ZMod (3 ^ N)) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) +
          (3 * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) * x := by ring
    rw [hring, zmodChar3_add_right,
      zmodChar3_mul_right N ξ (3 * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) x]
    have hcoef : 3 * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) * ξ =
        3 * ξ * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) := by ring
    rw [hcoef]
    ring
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]

/-- Exact additive Fourier mode shift for `syracuseRenewalOpC c N`, `3 ^ t`-divisibility of
shifted frequencies, and `N`-step annihilation `(3 : ZMod (3 ^ N)) ^ N * ξ = 0` (`∀ c : ℤ`). -/
theorem syracuseRenewalOpC_fourier_valuation_shift (c : ℤ) (N : ℕ) :
    (∀ (p : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)),
      fourierCoeff3 N (syracuseRenewalOpC c N p) ξ =
        ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
          (syracuseWeight N k : ℂ) *
            zmodChar3 N ξ ((c : ZMod (3 ^ N)) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) *
            fourierCoeff3 N p (3 * ξ * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k))) ∧
    (∀ (t : ℕ), t ≤ N → ∀ (ξ u : ZMod (3 ^ N)),
      3 ^ t ∣ ((3 : ZMod (3 ^ N)) ^ t * u * ξ).val) ∧
    (∀ (t : ℕ) (p q : ZMod (3 ^ N) → ℝ), ∑ x, p x = ∑ x, q x →
      ∀ ξ : ZMod (3 ^ N), (3 : ZMod (3 ^ N)) ^ t * ξ = 0 →
        fourierCoeff3 N ((syracuseRenewalOpC c N)^[t] p) ξ =
          fourierCoeff3 N ((syracuseRenewalOpC c N)^[t] q) ξ) ∧
    (∀ ξ : ZMod (3 ^ N), (3 : ZMod (3 ^ N)) ^ N * ξ = 0) := by
  have hbase := syracuseRenewalOp_fourier_valuation_shift N
  refine ⟨fourierCoeff3_syracuseRenewalOpC c N, hbase.2.1, ?_, hbase.2.2.2⟩
  intro t
  induction t with
  | zero =>
    intro p q hsum ξ hξ
    simp only [pow_zero, one_mul] at hξ
    subst hξ
    simp only [Function.iterate_zero, id_eq, fourierCoeff3, zmodChar3_zero_left, mul_one]
    exact_mod_cast hsum
  | succ t ih =>
    intro p q hsum ξ hξ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      fourierCoeff3_syracuseRenewalOpC, fourierCoeff3_syracuseRenewalOpC]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine ih p q hsum (3 * ξ * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) ?_
    calc (3 : ZMod (3 ^ N)) ^ t * (3 * ξ * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k))
        = ((3 : ZMod (3 ^ N)) ^ (t + 1) * ξ) *
            (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) := by rw [pow_succ]; ring
      _ = 0 * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) := by rw [hξ]
      _ = 0 := zero_mul _

/-! ## 3. Odd-`c` Mod-`3` Marginals, `5 / 3` Collision Floor, & Fine-Coset `condEntropy3` -/

/-- Exact mod-`3` marginals of `stationarySyracuseMeasureC c N` for every `c : ℤ` with
`c % 3 ≠ 0` and `1 ≤ N`: `(0, 1/3, 2/3)` when `c % 3 = 1` and `(0, 2/3, 1/3)` when `c % 3 = 2`. -/
theorem marginal3_stationaryC_vals {c : ℤ} (hc : c % 3 ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    (marginal3 N 1 hN (stationarySyracuseMeasureC c N) 0 = 0) ∧
    (c % 3 = 1 →
      marginal3 N 1 hN (stationarySyracuseMeasureC c N) 1 = 1 / 3 ∧
        marginal3 N 1 hN (stationarySyracuseMeasureC c N) 2 = 2 / 3) ∧
    (c % 3 = 2 →
      marginal3 N 1 hN (stationarySyracuseMeasureC c N) 1 = 2 / 3 ∧
        marginal3 N 1 hN (stationarySyracuseMeasureC c N) 2 = 1 / 3) := by
  let eN := mulOddCEquiv c N hc
  let e1 := mulOddCEquiv c 1 hc
  have hm_eq : ∀ u : ZMod (3 ^ 1),
      marginal3 N 1 hN (stationarySyracuseMeasureC c N) (e1 u) =
        marginal3 N 1 hN (stationarySyracuseMeasure N) u := fun u => by
    unfold marginal3
    rw [← Equiv.sum_comp eN]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hproj : ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1)) (eN x) =
        e1 (ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1)) x) :=
      projMod3Pow_mulOddC c 1 N hN x
    have hval : stationarySyracuseMeasureC c N (eN x) = stationarySyracuseMeasure N x :=
      stationarySyracuseMeasureC_mul c N hc x
    simp only [hproj, e1.injective.eq_iff, hval]
  have hbase := marginal3_stationary_vals hN
  refine ⟨?_, ?_, ?_⟩
  · have hz : e1 0 = 0 := by change (c : ZMod (3 ^ 1)) * 0 = 0; simp
    rw [← hz, hm_eq 0, hbase.1]
  · intro hc1
    have hcast : (c : ZMod (3 ^ 1)) = 1 := by
      have hmod : ((c : ℤ) : ZMod 3) = ((c % 3 : ℤ) : ZMod 3) := (ZMod.intCast_mod c 3).symm
      rw [hc1] at hmod
      simpa using hmod
    have h1 : e1 1 = 1 := by change (c : ZMod (3 ^ 1)) * 1 = 1; rw [hcast, one_mul]
    have h2 : e1 2 = 2 := by change (c : ZMod (3 ^ 1)) * 2 = 2; rw [hcast, one_mul]
    exact ⟨by rw [← h1, hm_eq 1, hbase.2.1], by rw [← h2, hm_eq 2, hbase.2.2]⟩
  · intro hc2
    have hcast : (c : ZMod (3 ^ 1)) = 2 := by
      have hmod : ((c : ℤ) : ZMod 3) = ((c % 3 : ℤ) : ZMod 3) := (ZMod.intCast_mod c 3).symm
      rw [hc2] at hmod
      simpa using hmod
    have h1 : e1 2 = 1 := by
      change (c : ZMod (3 ^ 1)) * 2 = 1; rw [hcast]; decide
    have h2 : e1 1 = 2 := by
      change (c : ZMod (3 ^ 1)) * 1 = 2; rw [hcast]; decide
    exact ⟨by rw [← h1, hm_eq 2, hbase.2.2], by rw [← h2, hm_eq 1, hbase.2.1]⟩

/-- Exact `finEntropy` of `stationarySyracuseMeasureC c 1` for every `c : ℤ` with `c % 3 ≠ 0`. -/
theorem finEntropy_stationarySyracuseMeasureC_one {c : ℤ} (hc : c % 3 ≠ 0) :
    finEntropy (stationarySyracuseMeasureC c 1) = Real.log 3 - (2 / 3 : ℝ) * Real.log 2 := by
  have hm := marginal3_stationaryC_vals hc (N := 1) le_rfl
  have hid : ∀ z : ZMod (3 ^ 1),
      marginal3 1 1 le_rfl (stationarySyracuseMeasureC c 1) z = stationarySyracuseMeasureC c 1 z := by
    intro z
    unfold marginal3
    have hcast_id : ∀ x : ZMod (3 ^ 1),
        ZMod.castHom (Nat.pow_dvd_pow 3 le_rfl) (ZMod (3 ^ 1)) x = x := by
      intro x; rw [ZMod.castHom_self]; rfl
    simp_rw [hcast_id]; simp [eq_comm]
  have h0 : stationarySyracuseMeasureC c 1 0 = 0 := by rw [← hid 0]; exact hm.1
  have huni1 : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  unfold finEntropy
  rw [huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h0]
  have h13_ne : (1 / 3 : ℝ) ≠ 0 := by norm_num
  have h23_ne : (2 / 3 : ℝ) ≠ 0 := by norm_num
  have hcases : c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases hcases with hc1 | hc2
  · have h1 : stationarySyracuseMeasureC c 1 1 = 1 / 3 := by rw [← hid 1]; exact (hm.2.1 hc1).1
    have h2 : stationarySyracuseMeasureC c 1 2 = 2 / 3 := by rw [← hid 2]; exact (hm.2.1 hc1).2
    rw [h1, h2]
    simp only [↓reduceIte, h13_ne, h23_ne]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    ring
  · have h1 : stationarySyracuseMeasureC c 1 1 = 2 / 3 := by rw [← hid 1]; exact (hm.2.2 hc2).1
    have h2 : stationarySyracuseMeasureC c 1 2 = 1 / 3 := by rw [← hid 2]; exact (hm.2.2 hc2).2
    rw [h1, h2]
    simp only [↓reduceIte, h13_ne, h23_ne]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    ring

/-- Anti-trap `L²` collision floor for every `c : ℤ` with `c % 3 ≠ 0` and every `1 ≤ N`:
`(5 / 3 : ℝ) ≤ (3 ^ N : ℝ) * collisionEnergy (stationarySyracuseMeasureC c N)`. -/
theorem coarse_mod_three_collision_floor_barrier_odd_c {c : ℤ} (hc : c % 3 ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) :
    collisionEnergy (stationarySyracuseMeasureC c N) =
        collisionEnergy (stationarySyracuseMeasure N) ∧
      (5 / 3 : ℝ) ≤ (3 ^ N : ℝ) * collisionEnergy (stationarySyracuseMeasureC c N) := by
  have heq : collisionEnergy (stationarySyracuseMeasureC c N) =
      collisionEnergy (stationarySyracuseMeasure N) := by
    unfold collisionEnergy
    rw [← Equiv.sum_comp (mulOddCEquiv c N hc)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show mulOddCEquiv c N hc x = (c : ZMod (3 ^ N)) * x from rfl,
      stationarySyracuseMeasureC_mul c N hc x]
  exact ⟨heq, heq ▸ coarse_mod_three_collision_floor_barrier hN⟩

/-- Fine-coset `condEntropy3` saturation under the odd-`c` stationary mod-`3` marginal
for every `c : ℤ` with `c % 3 ≠ 0` and every `1 ≤ N`. -/
theorem tao2019_fine_coset_condEntropy3_saturation_odd_c {c : ℤ} (hc : c % 3 ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) (p : ZMod (3 ^ N) → ℝ)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hmarg : marginal3 N 1 hN p = stationarySyracuseMeasureC c 1)
    {ε : ℝ} (_hε : 0 ≤ ε)
    (hE : collisionEnergy p ≤ (5 / 3 : ℝ) * (1 + ε) / (3 : ℝ) ^ N) :
    ((N - 1 : ℕ) : ℝ) * Real.log 3 + ((2 / 3 : ℝ) * Real.log 2 - Real.log (5 / 3)) -
      Real.log (1 + ε) ≤ condEntropy3 N 1 hN p := by
  have hE_pos : 0 < collisionEnergy p := by
    by_contra hle
    have h0 : collisionEnergy p = 0 :=
      le_antisymm (le_of_not_gt hle) (Finset.sum_nonneg fun x _ => sq_nonneg _)
    have hall0 : ∀ x, p x = 0 := fun x => sq_eq_zero_iff.mp (le_antisymm
      (h0 ▸ Finset.single_le_sum (fun y _ => sq_nonneg (p y)) (Finset.mem_univ x))
      (sq_nonneg _))
    linarith [show ∑ x, p x = 0 from Finset.sum_eq_zero fun x _ => hall0 x]
  have hlow := neg_log_collisionEnergy_le_finEntropy p hnonneg hsum
  have hlog_E : Real.log (collisionEnergy p) ≤
      Real.log (5 / 3) + Real.log (1 + ε) - (N : ℝ) * Real.log 3 := by
    have h1 := Real.log_le_log hE_pos hE
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith), Real.log_pow] at h1
    exact h1
  unfold condEntropy3
  rw [hmarg, finEntropy_stationarySyracuseMeasureC_one hc]
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN]; norm_num
  rw [hN1]
  linarith

/-! ## 4. `3x + 5` Trap-Cycle Checks, Even-`c` / `c = 3` Sharpness, & Principal `#273` -/

private lemma padicValNat_two_eq_of_pow_mul_odd (k m : ℕ) (hm : m % 2 = 1) :
    padicValNat 2 (2 ^ k * m) = k := by
  have h2ne1 : (2 : ℕ) ≠ 1 := by decide
  have hm_ne : m ≠ 0 := by omega
  have hne : 2 ^ k * m ≠ 0 := Nat.mul_ne_zero (pow_ne_zero k (by decide)) hm_ne
  rw [Nat.padicValNat_def]
  refine le_antisymm ?_ ((Nat.pow_dvd_iff_le_multiplicity h2ne1 hne).mp (dvd_mul_right _ _))
  by_contra hgt
  have hd := (Nat.pow_dvd_iff_le_multiplicity h2ne1 hne).mpr (by omega : k + 1 ≤ multiplicity 2 (2 ^ k * m))
  rw [pow_succ] at hd
  have h2m : 2 ∣ m := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) k)).mp hd
  omega

/-- Certified `3x + 5` compatibility checks, even-`c` complementarity failure (`c = 2`),
and `c = 3` ascending-run / mod-`3` collapse sharpness. -/
theorem carry_and_mod_three_five_trap_and_sharpness_witness :
    (padicValNat 2 (3 * 19 + 5) = 1 ∧ padicValNat 2 (3 * 19 - 5) = 2 ∧
      padicValNat 2 (3 * 23 + 5) = 1 ∧ padicValNat 2 (3 * 23 - 5) = 6 ∧
      (∀ r : ℕ, 2 ≤ r → padicValNat 2 (3 * (2 ^ r - 1) + 5) = 1) ∧
      stationarySyracuseMeasureC 5 1 0 = 0 ∧
      stationarySyracuseMeasureC 5 1 1 = 2 / 3 ∧
      stationarySyracuseMeasureC 5 1 2 = 1 / 3) ∧
    (min (padicValNat 2 (3 * 1 + 2)) (padicValNat 2 (3 * 1 - 2)) = 0 ∧
      min (padicValNat 2 (3 * 2 + 2)) (padicValNat 2 (3 * 2 - 2)) = 2) ∧
    ((∀ r : ℕ, padicValNat 2 (3 * (2 ^ r - 1) + 3) = r) ∧
      stationarySyracuseMeasureC 3 1 0 = 1 ∧
      finEntropy (stationarySyracuseMeasureC 3 1) = 0) := by
  have hv5_run : ∀ r : ℕ, 2 ≤ r → padicValNat 2 (3 * (2 ^ r - 1) + 5) = 1 := by
    have hrun := (odd_run_two_pow_sub_one_v2_odd_c (c := 5) (by decide) (by decide)).2
    have hv0 : padicValNat 2 (Int.natAbs (((5 : ℕ) : ℤ) - 3)) = 1 := by
      have h2 : Int.natAbs (((5 : ℕ) : ℤ) - 3) = 2 ^ 1 * 1 := by decide
      rw [h2]
      exact padicValNat_two_eq_of_pow_mul_odd 1 1 (by decide)
    intro r hr
    rw [hv0] at hrun
    exact hrun r (by omega)
  have hpi5_m := marginal3_stationaryC_vals (c := 5) (by decide) (N := 1) le_rfl
  have hid1 : ∀ (c : ℤ) (z : ZMod (3 ^ 1)),
      marginal3 1 1 le_rfl (stationarySyracuseMeasureC c 1) z = stationarySyracuseMeasureC c 1 z := by
    intro c z; unfold marginal3
    have hcast_id : ∀ x : ZMod (3 ^ 1),
        ZMod.castHom (Nat.pow_dvd_pow 3 le_rfl) (ZMod (3 ^ 1)) x = x := by
      intro x; rw [ZMod.castHom_self]; rfl
    simp_rw [hcast_id]; simp [eq_comm]
  have hpi5_0 : stationarySyracuseMeasureC 5 1 0 = 0 := by rw [← hid1 5 0]; exact hpi5_m.1
  have hpi5_1 : stationarySyracuseMeasureC 5 1 1 = 2 / 3 := by
    rw [← hid1 5 1]; exact (hpi5_m.2.2 (by decide)).1
  have hpi5_2 : stationarySyracuseMeasureC 5 1 2 = 1 / 3 := by
    rw [← hid1 5 2]; exact (hpi5_m.2.2 (by decide)).2
  have hv_5_19a : padicValNat 2 (3 * 19 + 5) = 1 := by
    rw [show 3 * 19 + 5 = 2 ^ 1 * 31 by decide]
    exact padicValNat_two_eq_of_pow_mul_odd 1 31 (by decide)
  have hv_5_19b : padicValNat 2 (3 * 19 - 5) = 2 := by
    rw [show 3 * 19 - 5 = 2 ^ 2 * 13 by decide]
    exact padicValNat_two_eq_of_pow_mul_odd 2 13 (by decide)
  have hv_5_23a : padicValNat 2 (3 * 23 + 5) = 1 := by
    rw [show 3 * 23 + 5 = 2 ^ 1 * 37 by decide]
    exact padicValNat_two_eq_of_pow_mul_odd 1 37 (by decide)
  have hv_5_23b : padicValNat 2 (3 * 23 - 5) = 6 := by
    rw [show 3 * 23 - 5 = 2 ^ 6 * 1 by decide]
    exact padicValNat_two_eq_of_pow_mul_odd 6 1 (by decide)
  have hev1 : min (padicValNat 2 (3 * 1 + 2)) (padicValNat 2 (3 * 1 - 2)) = 0 := by
    rw [show 3 * 1 + 2 = 2 ^ 0 * 5 by decide, show 3 * 1 - 2 = 2 ^ 0 * 1 by decide,
      padicValNat_two_eq_of_pow_mul_odd 0 5 (by decide),
      padicValNat_two_eq_of_pow_mul_odd 0 1 (by decide)]
    decide
  have hev2 : min (padicValNat 2 (3 * 2 + 2)) (padicValNat 2 (3 * 2 - 2)) = 2 := by
    rw [show 3 * 2 + 2 = 2 ^ 3 * 1 by decide, show 3 * 2 - 2 = 2 ^ 2 * 1 by decide,
      padicValNat_two_eq_of_pow_mul_odd 3 1 (by decide),
      padicValNat_two_eq_of_pow_mul_odd 2 1 (by decide)]
    decide
  have hc3_run : ∀ r : ℕ, padicValNat 2 (3 * (2 ^ r - 1) + 3) = r := fun r => by
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have heq : 3 * (2 ^ r - 1) + 3 = 2 ^ r * 3 := by omega
    rw [heq]
    exact padicValNat_two_eq_of_pow_mul_odd r 3 (by decide)
  have hc3_vals : ∀ z : ZMod (3 ^ 1),
      stationarySyracuseMeasureC 3 1 z = if z = 0 then 1 else 0 := by
    intro z
    have hstep0 : ∀ (x : ZMod (3 ^ 1)) (k : ℕ), stepMapC 3 1 k x = 0 := fun x k => by
      unfold stepMapC
      have h30 : ((3 : ℤ) : ZMod (3 ^ 1)) = 0 := by decide
      have h3n : (3 : ZMod (3 ^ 1)) = 0 := by decide
      rw [h3n, h30, zero_mul, zero_add, zero_mul]
    unfold stationarySyracuseMeasureC
    simp only [Function.iterate_one, syracuseRenewalOpC]
    have hterm : ∀ x : ZMod (3 ^ 1),
        (if x = 0 then (1 : ℝ) else 0) *
          ∑ k ∈ Finset.Icc 1 (syracusePeriod 1),
            (if (3 * x + ((3 : ℤ) : ZMod (3 ^ 1))) * (2 : ZMod (3 ^ 1)) ^ (syracusePeriod 1 - k) = z
              then syracuseWeight 1 k else 0) =
        if x = 0 then (if z = 0 then 1 else 0) else 0 := fun x => by
      by_cases hx : x = 0
      · subst hx
        simp only [↓reduceIte, one_mul]
        have hs : ∀ k : ℕ,
            (3 * (0 : ZMod (3 ^ 1)) + ((3 : ℤ) : ZMod (3 ^ 1))) *
              (2 : ZMod (3 ^ 1)) ^ (syracusePeriod 1 - k) = 0 := hstep0 0
        by_cases hz : z = 0
        · subst hz
          simp only [hs, ↓reduceIte]
          exact sum_syracuseWeight_eq_one 1
        · simp only [hs, Ne.symm hz, hz, ↓reduceIte, Finset.sum_const_zero]
      · simp [hx]
    have hrw : (∑ x : ZMod (3 ^ 1),
        (if x = 0 then (1 : ℝ) else 0) *
          ∑ k ∈ Finset.Icc 1 (syracusePeriod 1),
            (if (3 * x + ((3 : ℤ) : ZMod (3 ^ 1))) * (2 : ZMod (3 ^ 1)) ^ (syracusePeriod 1 - k) = z
              then syracuseWeight 1 k else 0)) =
        ∑ x : ZMod (3 ^ 1), if x = 0 then (if z = 0 then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun x _ => hterm x
    unfold stepMapC
    rw [hrw]; simp
  have hpi3_0 : stationarySyracuseMeasureC 3 1 0 = 1 := by simp [hc3_vals]
  have hpi3_ent : finEntropy (stationarySyracuseMeasureC 3 1) = 0 := by
    unfold finEntropy
    have huni1 : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
    have h10 : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
    have h20 : (2 : ZMod (3 ^ 1)) ≠ 0 := by decide
    rw [huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hc3_vals, h10, h20, Real.log_one]
  exact ⟨⟨hv_5_19a, hv_5_19b, hv_5_23a, hv_5_23b, hv5_run, hpi5_0, hpi5_1, hpi5_2⟩,
    ⟨hev1, hev2⟩, ⟨hc3_run, hpi3_0, hpi3_ent⟩⟩

/-- **PT `#273` (`odd_c_carry_asymmetry_and_mod_three_floor_core`):**
Universal odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of base-`2`/`3` carry asymmetry
(`CondEntropyCarryFlattening`) and renewal Fourier shift / mod-`3` floor / fine-coset entropy
saturation (`TaoSyracuseRenewalCore` `#75, #77, #78`), with `3x + 5` compatibility, even-`c`
and `c = 3` sharpness witnesses, and `collatz_conjecture_closed = false`. -/
theorem odd_c_carry_asymmetry_and_mod_three_floor_core :
    (∀ c n : ℕ, carries2 (2 * n) (n + c) + popcount2 (3 * n + c) =
      popcount2 n + popcount2 (n + c)) ∧
    (∀ c n : ℕ, c % 2 = 1 → n % 2 = 1 → c < 3 * n →
      min (padicValNat 2 (3 * n + c)) (padicValNat 2 (3 * n - c)) = 1) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let v₀ := padicValNat 2 (Int.natAbs ((c : ℤ) - 3))
      1 ≤ v₀ ∧ ∀ r : ℕ, v₀ < r → padicValNat 2 (3 * (2 ^ r - 1) + c) = v₀) ∧
    (∀ (c : ℤ) (N t : ℕ) (p q : ZMod (3 ^ N) → ℝ), ∑ x, p x = ∑ x, q x →
      ∀ ξ : ZMod (3 ^ N), (3 : ZMod (3 ^ N)) ^ t * ξ = 0 →
        fourierCoeff3 N ((syracuseRenewalOpC c N)^[t] p) ξ =
          fourierCoeff3 N ((syracuseRenewalOpC c N)^[t] q) ξ) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (N : ℕ), 1 ≤ N →
      (5 / 3 : ℝ) ≤ (3 ^ N : ℝ) * collisionEnergy (stationarySyracuseMeasureC c N) ∧
      finEntropy (stationarySyracuseMeasureC c 1) = Real.log 3 - (2 / 3 : ℝ) * Real.log 2) ∧
    ((∀ r : ℕ, 2 ≤ r → padicValNat 2 (3 * (2 ^ r - 1) + 5) = 1) ∧
      min (padicValNat 2 (3 * 1 + 2)) (padicValNat 2 (3 * 1 - 2)) = 0 ∧
      (∀ r : ℕ, padicValNat 2 (3 * (2 ^ r - 1) + 3) = r) ∧
      stationarySyracuseMeasureC 5 1 1 = 2 / 3 ∧
      stationarySyracuseMeasureC 3 1 0 = 1) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨carries2_three_mul_add_c_eq,
   fun _ _ hc hn hlt => carry_asymmetry_three_mul_add_vs_sub_odd_c hc hn hlt,
   fun _ hc h3 => odd_run_two_pow_sub_one_v2_odd_c hc h3,
   fun c N t p q hsum ξ hξ => (syracuseRenewalOpC_fourier_valuation_shift c N).2.2.1 t p q hsum ξ hξ,
   fun _ hc _ hN =>
     ⟨(coarse_mod_three_collision_floor_barrier_odd_c hc hN).2,
      finEntropy_stationarySyracuseMeasureC_one hc⟩,
   ⟨carry_and_mod_three_five_trap_and_sharpness_witness.1.2.2.2.2.1,
    carry_and_mod_three_five_trap_and_sharpness_witness.2.1.1,
    carry_and_mod_three_five_trap_and_sharpness_witness.2.2.1,
    carry_and_mod_three_five_trap_and_sharpness_witness.1.2.2.2.2.2.2.1,
    carry_and_mod_three_five_trap_and_sharpness_witness.2.2.2.1⟩,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCCarryAsymmetryAndModThreeFloorCore

/- APAF Bioinformatics | OddCCarryAsymmetryAndModThreeFloorCore.lean | Approved | 2026-12-26 -/
