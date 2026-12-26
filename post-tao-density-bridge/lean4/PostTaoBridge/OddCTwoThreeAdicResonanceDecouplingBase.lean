/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.OddCRenewalAndClimbingCore

/-!
# Odd-`c` Resonance Decoupling Base: Trap Sets, Renewal Erasure, Cosets & Bias (`PT #263` Base)

Foundational half of the uniform odd-`c` (`c ≥ 1`, `3 ∤ c`) lift of
`PostTaoBridge.TwoThreeAdicResonanceDecoupling` (Declarations 8 and 10 plus `syracuseRenewalOpC`
memory erasure and `3x + 5` trap-cycle invariance), staying strictly decoupled from
`OddCDirichletMultiPrimeAndCrtCore`:

1. **`syrOddStepC_self_of_odd`, `fiveTrapSet`, `syrOddStepC_five_trap_cycles_inv`:**
   Universal trivial fixed point `syrOddStepC c c = c` and forward invariance of the four
   disjoint `3x + 5` odd Syracuse trap cycles `{1}`, `{5}`, `{19, 31, 49}`, and `{23, 29, 37}`.
2. **`syracuseRenewalOpC_pow_eq_stationary_pi` & `syracuseRenewalOpC_pow_eq_scaled_stationary_pi`:**
   Positivity, monotonicity, mass preservation, homogeneity, pushforward iteration, and exact
   `N`-step rank-1 memory erasure to `(∑ x, p x) * stationarySyracuseMeasureC c N`.
3. **`dyadic_shell_halving_tuple_uniform_discrepancy_odd_c_full`:**
   Full odd-`c` Declaration 8 lift giving the unique odd mod-`2^(K + 1)` coset residue `r`,
   exact cardinality `2^(k - 2 - K)`, ratio `2^(-K)`, and discrepancy `0 ≤ 2^(-(k - 2))`.
4. **`absorbing_fixed_point_and_trap_set_bias_barrier_odd_c`:**
   Full odd-`c` Declaration 10 lift proving `π_c(c) ≤ 1 / 3`, `π_c(z) ≤ 2 / 3` (`∀ z`), and
   `2 * (α - ∑ y ∈ T, π_c y) ≤ ∑ y, |p y - π_c y|` for every finite residue set `T`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCMultiLegCoalescenceCore
open PostTaoBridge.OddCRenewalAndClimbingCore

/-! ## 1. Universal Odd-`c` Fixed Point, `3x + 5` Trap Sets, & `syracuseRenewalOpC` Erasure -/

private lemma syrOddStepC_eq_of_fac {c x k q : ℕ} (hx : 1 ≤ x) (hq : q % 2 = 1)
    (h : 3 * x + c = 2 ^ k * q) : syrOddStepC c x = q := by
  unfold syrOddStepC
  simp only [show x ≠ 0 by omega, ↓reduceIte, h, v2_pow_two_mul_odd k q hq]
  exact Nat.mul_div_cancel_left q (by positivity)

/-- Every odd `c ≥ 1` fixes itself under `syrOddStepC c` because `3 * c + c = 2^2 * c`. -/
theorem syrOddStepC_self_of_odd {c : ℕ} (hc_odd : c % 2 = 1) : syrOddStepC c c = c :=
  syrOddStepC_eq_of_fac (k := 2) (by omega) hc_odd (by ring)

/-- Union of the four disjoint odd Syracuse trap cycles of `3x + 5`:
`{1}`, `{5}`, `{19, 31, 49}`, and `{23, 29, 37}`. -/
def fiveTrapSet : Finset ℕ := {1, 5, 19, 31, 49, 23, 29, 37}

/-- Forward invariance of all four disjoint `3x + 5` odd Syracuse trap cycles and `fiveTrapSet`. -/
theorem syrOddStepC_five_trap_cycles_inv :
    syrOddStepC 5 1 = 1 ∧
      syrOddStepC 5 5 = 5 ∧
      (syrOddStepC 5 19 = 31 ∧ syrOddStepC 5 31 = 49 ∧ syrOddStepC 5 49 = 19) ∧
      (syrOddStepC 5 23 = 37 ∧ syrOddStepC 5 37 = 29 ∧ syrOddStepC 5 29 = 23) ∧
      (∀ x ∈ fiveTrapSet, syrOddStepC 5 x ∈ fiveTrapSet) := by
  have h1 : syrOddStepC 5 1 = 1 := syrOddStepC_five_one
  have h5 : syrOddStepC 5 5 = 5 := syrOddStepC_self_of_odd (by decide)
  have h19 : syrOddStepC 5 19 = 31 := syrOddStepC_eq_of_fac (k := 1) (by decide) (by decide) (by decide)
  have h31 : syrOddStepC 5 31 = 49 := syrOddStepC_eq_of_fac (k := 1) (by decide) (by decide) (by decide)
  have h49 : syrOddStepC 5 49 = 19 := syrOddStepC_eq_of_fac (k := 3) (by decide) (by decide) (by decide)
  have h23 : syrOddStepC 5 23 = 37 := syrOddStepC_eq_of_fac (k := 1) (by decide) (by decide) (by decide)
  have h37 : syrOddStepC 5 37 = 29 := syrOddStepC_eq_of_fac (k := 2) (by decide) (by decide) (by decide)
  have h29 : syrOddStepC 5 29 = 23 := syrOddStepC_eq_of_fac (k := 2) (by decide) (by decide) (by decide)
  refine ⟨h1, h5, ⟨h19, h31, h49⟩, ⟨h23, h37, h29⟩, fun x hx => ?_⟩
  simp only [fiveTrapSet, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h1, h5, h19, h31, h49, h23, h37, h29]

lemma iterate_mem_of_forward_inv {f : ℕ → ℕ} {T : Finset ℕ}
    (hinv : ∀ x ∈ T, f x ∈ T) {x : ℕ} (hx : x ∈ T) (t : ℕ) :
    Nat.iterate f t x ∈ T := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [Function.iterate_succ_apply']; exact hinv _ ih

lemma syracuseRenewalOpC_nonneg (c : ℤ) (N : ℕ) (p : ZMod (3 ^ N) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (y : ZMod (3 ^ N)) :
    0 ≤ syracuseRenewalOpC c N p y := by
  unfold syracuseRenewalOpC
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x)
    (Finset.sum_nonneg fun k _ => by split_ifs <;> [exact syracuseWeight_nonneg N k; exact le_rfl])

lemma syracuseRenewalOpC_mono (c : ℤ) (N : ℕ) {p q : ZMod (3 ^ N) → ℝ}
    (hpq : ∀ x, p x ≤ q x) (y : ZMod (3 ^ N)) :
    syracuseRenewalOpC c N p y ≤ syracuseRenewalOpC c N q y := by
  unfold syracuseRenewalOpC
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hpq x) ?_
  exact Finset.sum_nonneg fun k _ => by
    split_ifs <;> [exact syracuseWeight_nonneg N k; exact le_rfl]

lemma syracuseRenewalOpC_sum_eq (c : ℤ) (N : ℕ) (p : ZMod (3 ^ N) → ℝ) :
    ∑ y : ZMod (3 ^ N), syracuseRenewalOpC c N p y = ∑ x : ZMod (3 ^ N), p x := by
  unfold syracuseRenewalOpC
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∑ k ∈ Finset.Icc 1 (syracusePeriod N), ∑ y : ZMod (3 ^ N),
      (if stepMapC c N k x = y then syracuseWeight N k else 0) =
      ∑ k ∈ Finset.Icc 1 (syracusePeriod N), syracuseWeight N k :=
    Finset.sum_congr rfl fun k _ => by simp [eq_comm]
  rw [hinner, sum_syracuseWeight_eq_one N, mul_one]

lemma syracuseRenewalOpC_smul (c : ℤ) (N : ℕ) (α : ℝ) (p : ZMod (3 ^ N) → ℝ) :
    syracuseRenewalOpC c N (fun x => α * p x) = fun y => α * syracuseRenewalOpC c N p y := by
  funext y
  unfold syracuseRenewalOpC
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma syracuseRenewalOpC_iter_smul (c : ℤ) (N t : ℕ) (α : ℝ) (p : ZMod (3 ^ N) → ℝ) :
    (syracuseRenewalOpC c N)^[t] (fun x => α * p x) =
      fun y => α * (syracuseRenewalOpC c N)^[t] p y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, syracuseRenewalOpC_smul]

lemma syracuseRenewalOpC_iter_pushforward (c : ℤ) (N : ℕ) (hc : c % 3 ≠ 0)
    (t : ℕ) (p : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) :
    ((syracuseRenewalOpC c N)^[t] (fun x => p ((mulOddCEquiv c N hc).symm x)))
      (mulOddCEquiv c N hc y) =
      ((syracuseRenewalOp N)^[t] p) y := by
  let e := mulOddCEquiv c N hc
  induction t generalizing y with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfn : (syracuseRenewalOpC c N)^[t] (fun x => p (e.symm x)) =
        fun x => ((syracuseRenewalOp N)^[t] p) (e.symm x) := by
      funext x
      have h := ih (e.symm x)
      rwa [e.apply_symm_apply] at h
    rw [hfn]
    exact syracuseRenewalOpC_pushforward c N hc ((syracuseRenewalOp N)^[t] p) y

/-- Exact `N`-step rank-1 memory erasure for `syracuseRenewalOpC` (`c % 3 ≠ 0`, `1 ≤ N`). -/
theorem syracuseRenewalOpC_pow_eq_stationary_pi {c : ℤ} (hc : c % 3 ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (p : ZMod (3 ^ N) → ℝ) (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    (syracuseRenewalOpC c N)^[N] p = stationarySyracuseMeasureC c N := by
  let e := mulOddCEquiv c N hc
  let p₀ : ZMod (3 ^ N) → ℝ := fun x => p (e x)
  have hp₀_nn : ∀ x, 0 ≤ p₀ x := fun x => hp_nn (e x)
  have hp₀_sum : ∑ x : ZMod (3 ^ N), p₀ x = 1 := by
    change ∑ x : ZMod (3 ^ N), p (e x) = 1
    rw [Equiv.sum_comp e]; exact hp_sum
  have hp_eq : p = fun x => p₀ (e.symm x) := by
    funext x; dsimp only [p₀]; rw [e.apply_symm_apply]
  funext z
  rw [hp_eq]
  have h1 := syracuseRenewalOpC_iter_pushforward c N hc N p₀ (e.symm z)
  rw [e.apply_symm_apply] at h1
  rw [h1, syracuseRenewalOp_pow_eq_stationary_pi hN p₀ hp₀_nn hp₀_sum]
  have hm := stationarySyracuseMeasureC_mul c N hc (e.symm z)
  have hz : (c : ZMod (3 ^ N)) * e.symm z = z := e.apply_symm_apply z
  rw [hz] at hm
  exact hm.symm

/-- Scaled `N`-step memory erasure: for any non-negative `p`, `(syracuseRenewalOpC c N)^[N] p`
equals `(∑ x, p x) * stationarySyracuseMeasureC c N`. -/
theorem syracuseRenewalOpC_pow_eq_scaled_stationary_pi {c : ℤ} (hc : c % 3 ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) (p : ZMod (3 ^ N) → ℝ) (hp_nn : ∀ x, 0 ≤ p x) :
    (syracuseRenewalOpC c N)^[N] p =
      fun y => (∑ x : ZMod (3 ^ N), p x) * stationarySyracuseMeasureC c N y := by
  set α := ∑ x : ZMod (3 ^ N), p x
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun x _ => hp_nn x
  by_cases hα0 : α = 0
  · have hp0 : p = fun _ => 0 := by
      funext x
      have hle : p x ≤ α := Finset.single_le_sum (fun y _ => hp_nn y) (Finset.mem_univ x)
      linarith [hp_nn x]
    rw [hp0, hα0]
    simpa only [zero_mul] using syracuseRenewalOpC_iter_smul c N N 0 (fun _ => 0)
  · have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
    let q : ZMod (3 ^ N) → ℝ := fun x => α⁻¹ * p x
    have hq_nn : ∀ x, 0 ≤ q x := fun x => mul_nonneg (inv_nonneg.mpr hα_pos.le) (hp_nn x)
    have hq_sum : ∑ x : ZMod (3 ^ N), q x = 1 := by
      unfold q; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hα_pos.ne'
    have hp_smul : p = fun x => α * q x := by
      funext x; dsimp only [q]; rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
    rw [hp_smul, syracuseRenewalOpC_iter_smul,
      syracuseRenewalOpC_pow_eq_stationary_pi hc hN q hq_nn hq_sum]

/-! ## 2. Full Odd-`c` Mod-`2^(K + 1)` Coset Uniqueness & Discrepancy (Declaration 8 Lift) -/

/-- **Odd-`c` Declaration 8 (`dyadic_shell_halving_tuple_uniform_discrepancy_odd_c_full`):**
For every odd `c ≥ 1`, `2 ≤ k`, and positive `t`-tuple `ks` with `K = ks.sum ≤ k - 2`,
odd seeds in `[2^(k - 1), 2^k)` realising `ks` under `syrHalvingTupleC c` form a unique
mod-`2^(K + 1)` odd coset of exact cardinality `2^(k - 2 - K)`, ratio `2^(-(K : ℝ))`, and
discrepancy `0 ≤ 2^(-(k - 2 : ℝ))`. -/
theorem dyadic_shell_halving_tuple_uniform_discrepancy_odd_c_full
    {c k : ℕ} (hc_odd : c % 2 = 1) (hk : 2 ≤ k) (ks : List ℕ)
    (hpos : ∀ a ∈ ks, 1 ≤ a) (hK : ks.sum ≤ k - 2) :
    let K := ks.sum
    let hits := (oddDyadicShell k).filter (fun x => syrHalvingTupleC c ks.length x = ks)
    (∃! r : ℕ, r < 2 ^ (K + 1) ∧ r % 2 = 1 ∧
      ∀ x ∈ oddDyadicShell k, syrHalvingTupleC c ks.length x = ks ↔ x % 2 ^ (K + 1) = r) ∧
    hits.card = 2 ^ (k - 2 - K) ∧
    (hits.card : ℝ) / ((oddDyadicShell k).card : ℝ) = (2 : ℝ) ^ (-(K : ℝ)) ∧
    |(hits.card : ℝ) / ((oddDyadicShell k).card : ℝ) - (2 : ℝ) ^ (-(K : ℝ))| ≤
      (2 : ℝ) ^ (-((k - 2 : ℕ) : ℝ)) := by
  intro K hits
  obtain ⟨r₁, ⟨hr₁_lt, hr₁_odd, hr₁_iff⟩, _hr₁_uniq⟩ :=
    (dyadic_shell_halving_tuple_uniform_discrepancy k hk ks hpos hK).1
  set M := 2 ^ (K + 1)
  have hM_pos : 0 < M := by positivity
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hcop : Nat.Coprime c M :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)).symm.pow_right (K + 1)
  have hu : IsUnit (c : ZMod M) := (ZMod.isUnit_iff_coprime c M).mpr hcop
  let r : ℕ := (c * r₁) % M
  have hr_lt : r < M := Nat.mod_lt _ hM_pos
  have hr_odd : r % 2 = 1 := by
    calc r % 2 = (c * r₁) % 2 := Nat.mod_mod_of_dvd (c * r₁) (dvd_pow_self 2 (by omega))
      _ = 1 := by rw [Nat.mul_mod, hc_odd, hr₁_odd]
  have h2k : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    nth_rw 1 [show k = (k - 1) + 1 by omega]; rw [pow_succ]; ring
  have h2k1_even : 2 ^ (k - 1) % 2 = 0 := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, Nat.mul_mod_left]
  have hpow_le : M ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcoset_all : ∀ x : ℕ, 1 ≤ x → x % 2 = 1 →
      (syrHalvingTupleC c ks.length x = ks ↔ x % M = r) := by
    intro x hx hodd
    let y₀ : ZMod M := (c : ZMod M)⁻¹ * (x : ZMod M)
    let y : ℕ := 2 ^ (k - 1) + y₀.val
    have hy0_lt : y₀.val < M := ZMod.val_lt y₀
    have hdiv_M : M ∣ 2 ^ (k - 1) := Nat.pow_dvd_pow 2 (by omega)
    have hcy_mod_x : (c * y) % M = x % M := by
      have hz : ((c * y : ℕ) : ZMod M) = (x : ZMod M) := by
        push_cast
        have hy_z : (y : ZMod M) = y₀ := by
          dsimp only [y]
          rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ M).mpr hdiv_M, zero_add,
            ZMod.natCast_zmod_val]
        rw [hy_z]; dsimp only [y₀]; rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
    have hy_mem : y ∈ oddDyadicShell k := by
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
      have h2M : 2 ∣ M := dvd_pow_self 2 (by omega)
      have hmod2 : (c * y) % 2 = x % 2 := by
        calc (c * y) % 2 = ((c * y) % M) % 2 := (Nat.mod_mod_of_dvd _ h2M).symm
          _ = (x % M) % 2 := by rw [hcy_mod_x]
          _ = x % 2 := Nat.mod_mod_of_dvd _ h2M
      have hy_odd : y % 2 = 1 := by
        rw [Nat.mul_mod, hc_odd, one_mul, Nat.mod_mod] at hmod2; omega
      exact ⟨⟨by dsimp [y]; omega, by dsimp [y]; omega⟩, hy_odd⟩
    have hy_pos : 1 ≤ y := le_trans (Nat.one_le_pow (k - 1) 2 (by decide)) (by dsimp [y]; omega)
    have hiff_x_cy := syrHalvingTupleC_iff_of_mod_eq (c := c) ks hx
      (Nat.mul_pos (show 0 < c by omega) hy_pos) hcy_mod_x.symm
    have hiff_mod : y % M = r₁ ↔ x % M = r := by
      constructor
      · intro h1; rw [← hcy_mod_x, Nat.mul_mod, h1]; dsimp only [r]; simp [Nat.mul_mod]
      · intro h2
        have hz : ((c : ZMod M) * (y : ZMod M)) = ((c : ZMod M) * (r₁ : ZMod M)) := by
          have hl : ((c * y : ℕ) : ZMod M) = ((c * r₁ : ℕ) : ZMod M) := by
            rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (c * r₁), hcy_mod_x, h2]
          simpa only [Nat.cast_mul] using hl
        have hv := congrArg ZMod.val (hu.mul_left_cancel hz)
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr₁_lt] at hv
    exact hiff_x_cy.trans (by
      rw [syrHalvingTupleC_mul_scaling hc_odd]
      exact (hr₁_iff y hy_mem).trans hiff_mod)
  have huniq : ∃! r₀ : ℕ, r₀ < M ∧ r₀ % 2 = 1 ∧
      ∀ x ∈ oddDyadicShell k, syrHalvingTupleC c ks.length x = ks ↔ x % M = r₀ := by
    refine ⟨r, ⟨hr_lt, hr_odd, fun x hx => ?_⟩, fun r₀ ⟨hr0_lt, hr0_odd, hr0_iff⟩ => ?_⟩
    · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx
      exact hcoset_all x (le_trans (Nat.one_le_pow _ _ (by decide)) hx.1.1) hx.2
    · let x₀ := 2 ^ (k - 1) + r₀
      have hx₀_mem : x₀ ∈ oddDyadicShell k := by
        rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by dsimp [x₀]; omega, by dsimp [x₀]; omega⟩, by dsimp [x₀]; omega⟩
      have hx₀_mod : x₀ % M = r₀ := by
        rcases Nat.pow_dvd_pow 2 (by omega : K + 1 ≤ k - 1) with ⟨q, hq⟩
        dsimp only [x₀]; rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0_lt]
      have hx₀_pos : 1 ≤ x₀ := le_trans (Nat.one_le_pow (k - 1) 2 (by decide)) (by dsimp [x₀]; omega)
      have h2 := (hcoset_all x₀ hx₀_pos (Finset.mem_filter.mp hx₀_mem).2).mp
        ((hr0_iff x₀ hx₀_mem).mpr hx₀_mod)
      rwa [hx₀_mod] at h2
  obtain ⟨hcard, hrat⟩ := dyadic_shell_halving_tuple_uniform_discrepancy_odd_c hc_odd hk ks hpos hK
  exact ⟨huniq, hcard, hrat, by rw [hrat, sub_self, abs_zero]; positivity⟩

/-! ## 3. Odd-`c` Absorbing Fixed-Point & Finite Trap-Set `ℓ₁` Bias Barrier (Declaration 10 Lift) -/

private lemma stationarySyracuseMeasure_le_marginal_val {N : ℕ} (hN : 1 ≤ N)
    (w : ZMod (3 ^ N)) :
    stationarySyracuseMeasure N w ≤
      marginal3 N 1 hN (stationarySyracuseMeasure N)
        (ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1)) w) := by
  unfold marginal3
  have hpi := (stationarySyracuseMeasure_prob N).1
  have hle := Finset.single_le_sum
    (f := fun x : ZMod (3 ^ N) =>
      if ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1)) x =
          ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1)) w
        then stationarySyracuseMeasure N x else 0)
    (fun x _ => by split_ifs <;> [exact hpi x; exact le_rfl])
    (Finset.mem_univ w)
  simpa only [↓reduceIte] using hle

/-- **Odd-`c` Declaration 10 (`absorbing_fixed_point_and_trap_set_bias_barrier_odd_c`):**
For every odd `c ≥ 1` with `3 ∤ c` and every `1 ≤ N`:
(a) `syrOddStepC c c = c`;
(b) `stationarySyracuseMeasureC (c : ℤ) N (c : ZMod (3^N)) ≤ 1 / 3` (hence `< 1`);
(c) `stationarySyracuseMeasureC (c : ℤ) N z ≤ 2 / 3` (hence `< 1`) for every `z : ZMod (3^N)`;
(d) for every finite residue set `T : Finset (ZMod (3^N))`, any simplex distribution `p` with
    `α ≤ ∑ y ∈ T, p y` obeys
    `2 * (α - ∑ y ∈ T, π_c y) ≤ ∑ y : ZMod (3^N), |p y - π_c y|`. -/
theorem absorbing_fixed_point_and_trap_set_bias_barrier_odd_c
    {c N : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hN : 1 ≤ N) :
    syrOddStepC c c = c ∧
      stationarySyracuseMeasureC (c : ℤ) N (c : ZMod (3 ^ N)) ≤ 1 / 3 ∧
      (∀ z : ZMod (3 ^ N), stationarySyracuseMeasureC (c : ℤ) N z ≤ 2 / 3) ∧
      (∀ (T : Finset (ZMod (3 ^ N))) (p : ZMod (3 ^ N) → ℝ) (α : ℝ),
        ∑ y, p y = 1 → α ≤ ∑ y ∈ T, p y →
        2 * (α - ∑ y ∈ T, stationarySyracuseMeasureC (c : ℤ) N y) ≤
          ∑ y : ZMod (3 ^ N), |p y - stationarySyracuseMeasureC (c : ℤ) N y|) := by
  have hcZ : (c : ℤ) % 3 ≠ 0 := by omega
  have hpi := stationarySyracuseMeasureC_prob hc3 N
  have hm := marginal3_stationary_vals hN
  have hc_val : stationarySyracuseMeasureC (c : ℤ) N (c : ZMod (3 ^ N)) ≤ 1 / 3 := by
    have hmul := stationarySyracuseMeasureC_mul (c : ℤ) N hcZ 1
    simp only [Int.cast_natCast, mul_one] at hmul
    rw [hmul]
    have hle := stationarySyracuseMeasure_le_marginal_val hN 1
    rw [map_one] at hle
    exact hle.trans_eq hm.2.1
  have hall_val : ∀ z : ZMod (3 ^ N), stationarySyracuseMeasureC (c : ℤ) N z ≤ 2 / 3 := by
    intro z
    let e := mulOddCEquiv (c : ℤ) N hcZ
    let w := e.symm z
    have hmul := stationarySyracuseMeasureC_mul (c : ℤ) N hcZ w
    have hzw : ((c : ℤ) : ZMod (3 ^ N)) * w = z := e.apply_symm_apply z
    rw [hzw] at hmul
    rw [hmul]
    have hle := stationarySyracuseMeasure_le_marginal_val hN w
    let v : ZMod (3 ^ 1) := ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1)) w
    have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 :=
      (show ∀ u : ZMod (3 ^ 1), u = 0 ∨ u = 1 ∨ u = 2 by decide) v
    rcases hv_cases with hv0 | hv1 | hv2
    · exact hle.trans (by rw [show ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1)) w = 0 from hv0, hm.1]; norm_num)
    · exact hle.trans (by rw [show ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1)) w = 1 from hv1, hm.2.1]; norm_num)
    · exact hle.trans (by rw [show ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1)) w = 2 from hv2, hm.2.2])
  refine ⟨syrOddStepC_self_of_odd hc_odd, hc_val, hall_val, fun T p α hpsum hα => ?_⟩
  let μ := stationarySyracuseMeasureC (c : ℤ) N
  have hsplit : ∑ y : ZMod (3 ^ N), |p y - μ y| =
      (∑ y ∈ T, |p y - μ y|) + ∑ y ∈ Tᶜ, |p y - μ y| :=
    (Finset.sum_add_sum_compl T (fun y => |p y - μ y|)).symm
  have hT_ge : (∑ y ∈ T, (p y - μ y)) ≤ ∑ y ∈ T, |p y - μ y| :=
    Finset.sum_le_sum fun y _ => le_abs_self _
  have hC_ge : (∑ y ∈ Tᶜ, (μ y - p y)) ≤ ∑ y ∈ Tᶜ, |p y - μ y| :=
    Finset.sum_le_sum fun y _ => by rw [abs_sub_comm]; exact le_abs_self _
  have hC_eq : ∑ y ∈ Tᶜ, (μ y - p y) = ∑ y ∈ T, (p y - μ y) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith [Finset.sum_add_sum_compl T μ, Finset.sum_add_sum_compl T p, hpi.2, hpsum]
  have hT_sub : ∑ y ∈ T, (p y - μ y) = (∑ y ∈ T, p y) - ∑ y ∈ T, μ y := Finset.sum_sub_distrib ..
  linarith

end PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore

/- APAF Bioinformatics | OddCTwoThreeAdicResonanceDecouplingBase.lean | Approved | 2026-12-26 -/
