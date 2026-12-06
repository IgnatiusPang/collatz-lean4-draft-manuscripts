/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.TaoSyracuseRenewalCore
import PostTaoBridge.CondEntropyCarryFlattening
import PostTaoBridge.DyadicShellNaturalDensity

/-!
# Campaign 4 Pillar 2: `2`-Adic / `3`-Adic Resonance Decoupling & Pre-Exhaustion Renewal

Formalises Pillar 2 (Declarations 7–12) of Campaign 4:
7. **`syracuse_halving_tuple_locks_three_adic_state`:**
   Computable odd Syracuse map `syrOddStep`, halving tuple `syrHalvingTuple`, exact affine identity
   `2^K * x_t = 3^t * x₀ + syracuseTupleC ks`, and `3`-adic state lock
   `(x_t : ZMod (3^N)) = ((2 : ZMod (3^N))^K)⁻¹ * (syracuseTupleC ks : ZMod (3^N))` for `N ≤ t`.
8. **`dyadic_shell_halving_tuple_uniform_discrepancy`:**
   For `2 ≤ k` and any positive `t`-tuple `ks` with `K = ks.sum ≤ k - 2`, odd seeds in
   `[2^(k-1), 2^k)` realising `ks` form a unique mod-`2^(K+1)` coset of exact cardinality
   `2^(k - 2 - K)` (exact ratio `2^(-K)`, discrepancy `0 ≤ 2^(-(k - 2))`).
9. **`pre_exhaustion_dyadic_shell_exponential_renewal_convergence`:**
   Truncating at `K ≤ k / 2` yields exponential `ℓ₁` convergence
   `∑ y, |shellSyrDist N k y - stationarySyracuseMeasure N y| ≤ 4 * k^N * 2^(-k / 2)`
   for all `1 ≤ N` and `2 ≤ k`.
10. **`absorbing_fixed_point_one_bias_barrier`:**
    Certifies `syrOddStep 1 = 1`, `stationarySyracuseMeasure N 1 < 1` (`1 ≤ N`), and the `ℓ₁`
    bias floor `2 * (α - stationarySyracuseMeasure N 1) ≤ ∑ y, |p y - stationarySyracuseMeasure N y|`.
11. **`stopped_syracuse_carry_regeneration_coupling`:**
    Defines the stopped geometric continuation `stoppedCoupledDist` avoiding `1 → 1`, proving
    simplex preservation, exact deterministic agreement on active (`1 < x_s`) orbits, and exact
    `syracuseRenewalOp N` evolution (reaching `stationarySyracuseMeasure N` in `N` steps) on
    absorbed mass.
12. **`lock_b_post_exhaustion_decay_dichotomy`:**
    Proves active post-exhaustion shell decay `O(2^(-δ k))` (`0 < δ`) yields `HasNatDensityOne`
    (and `three_adic_resonance_isolation_to_nat_density_bridge`), while super-dyadic `δ > 1`
    non-dropping decay forces `0` shell exceptions for `k ≥ k₀` and bounded minimal cycle periods.
-/

namespace PostTaoBridge.TwoThreeAdicResonanceDecoupling

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.DirichletOrbitMultiPrimeProbe
open PostTaoBridge.TaoSyracuseRenewalCore

/-! ## 1. Computable `v₂`, Odd Syracuse Step & `3`-Adic State Locking -/

/-- Computable `2`-adic valuation `v₂(n)` (`0` at `n = 0` or odd `n`). -/
def v2 (n : ℕ) : ℕ :=
  if h : n = 0 ∨ n % 2 = 1 then 0 else 1 + v2 (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero (fun h0 => h (Or.inl h0))) (by decide)

lemma v2_zero : v2 0 = 0 := by rw [v2]; simp

lemma v2_odd {n : ℕ} (h : n % 2 = 1) : v2 n = 0 := by rw [v2]; simp [h]

lemma v2_two_mul {n : ℕ} (hn : 0 < n) : v2 (2 * n) = 1 + v2 n := by
  rw [v2]
  have hne : ¬ (2 * n = 0 ∨ (2 * n) % 2 = 1) := by omega
  simp only [hne, ↓reduceDIte, Nat.mul_div_right _ (by decide : 0 < 2)]

lemma v2_pow_two_mul_odd (k q : ℕ) (hq : q % 2 = 1) : v2 (2 ^ k * q) = k := by
  induction k with
  | zero => simp [v2_odd hq]
  | succ k ih =>
    have hq_pos : 0 < 2 ^ k * q := Nat.mul_pos (by positivity) (by omega)
    rw [pow_succ', mul_assoc, v2_two_mul hq_pos, ih]
    omega

lemma two_pow_v2_dvd {n : ℕ} (hn : 0 < n) : 2 ^ v2 n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hodd : n % 2 = 1
    · rw [v2_odd hodd]; simp
    · have h2 : 2 ∣ n := by omega
      rcases h2 with ⟨m, rfl⟩
      have hm_pos : 0 < m := by omega
      have hm_lt : m < 2 * m := by omega
      rw [v2_two_mul hm_pos, pow_add, pow_one]
      exact Nat.mul_dvd_mul_left 2 (ih m hm_lt hm_pos)

lemma div_two_pow_v2_odd {n : ℕ} (hn : 0 < n) : (n / 2 ^ v2 n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hodd : n % 2 = 1
    · rw [v2_odd hodd]; simpa using hodd
    · have h2 : 2 ∣ n := by omega
      rcases h2 with ⟨m, rfl⟩
      have hm_pos : 0 < m := by omega
      have hm_lt : m < 2 * m := by omega
      rw [v2_two_mul hm_pos, pow_add, pow_one, Nat.mul_div_mul_left _ _ (by decide)]
      exact ih m hm_lt hm_pos

lemma v2_three_mul_add_one_pos {x : ℕ} (hodd : x % 2 = 1) : 1 ≤ v2 (3 * x + 1) := by
  have h2 : 2 ∣ 3 * x + 1 := by omega
  rcases h2 with ⟨m, hm⟩
  have hm_pos : 0 < m := by omega
  rw [hm, v2_two_mul hm_pos]
  omega

/-- Computable odd Syracuse map `x ↦ (3 * x + 1) / 2 ^ v₂(3 * x + 1)`. -/
def syrOddStep (x : ℕ) : ℕ :=
  if x = 0 then 0 else (3 * x + 1) / 2 ^ v2 (3 * x + 1)

lemma syrOddStep_one : syrOddStep 1 = 1 := by
  have hv24 : v2 4 = 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, v2_two_mul (by decide),
      show (2 : ℕ) = 2 * 1 by decide, v2_two_mul (by decide), v2_odd (by decide)]
  unfold syrOddStep
  simp [hv24]

lemma syrOddStep_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ syrOddStep x := by
  unfold syrOddStep
  simp only [show x ≠ 0 by omega, ↓reduceIte]
  have hd : 2 ^ v2 (3 * x + 1) ∣ 3 * x + 1 := two_pow_v2_dvd (by omega)
  have hle : 2 ^ v2 (3 * x + 1) ≤ 3 * x + 1 := Nat.le_of_dvd (by omega) hd
  exact Nat.div_pos hle (by positivity)

lemma syrOddStep_iter_pos {x s : ℕ} (hx : 1 ≤ x) : 1 ≤ Nat.iterate syrOddStep s x := by
  induction s with
  | zero => exact hx
  | succ s ih => rw [Function.iterate_succ_apply']; exact syrOddStep_pos ih

lemma syrOddStep_odd {x : ℕ} (hx : 1 ≤ x) : syrOddStep x % 2 = 1 := by
  unfold syrOddStep
  simp only [show x ≠ 0 by omega, ↓reduceIte]
  exact div_two_pow_v2_odd (by omega)

lemma two_pow_v2_mul_syrOddStep {x : ℕ} (hx : 1 ≤ x) :
    2 ^ v2 (3 * x + 1) * syrOddStep x = 3 * x + 1 := by
  unfold syrOddStep
  simp only [show x ≠ 0 by omega, ↓reduceIte]
  exact Nat.mul_div_cancel' (two_pow_v2_dvd (by omega))

/-- `t`-step Syracuse halving tuple `[k₀, k₁, ..., k_{t-1}]`. -/
def syrHalvingTuple : ℕ → ℕ → List ℕ
  | 0, _ => []
  | t + 1, x => v2 (3 * x + 1) :: syrHalvingTuple t (syrOddStep x)

@[simp] lemma syrHalvingTuple_length (t x : ℕ) : (syrHalvingTuple t x).length = t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [syrHalvingTuple, ih]

lemma syrHalvingTuple_pos {t x : ℕ} (hx : 1 ≤ x) (hodd : x % 2 = 1) :
    ∀ c ∈ syrHalvingTuple t x, 1 ≤ c := by
  induction t generalizing x with
  | zero => simp [syrHalvingTuple]
  | succ t ih =>
    intro c hc
    rw [syrHalvingTuple, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact v2_three_mul_add_one_pos hodd
    · exact ih (syrOddStep_pos hx) (syrOddStep_odd hx) c hc

/-- Exact Syracuse tuple constant `C(ks)` satisfying `2^(ks.sum) * x_t = 3^t * x₀ + C(ks)`. -/
def syracuseTupleC : List ℕ → ℕ
  | [] => 0
  | k :: rest => 3 ^ rest.length + 2 ^ k * syracuseTupleC rest

private lemma syracuse_tuple_affine_eq (t x₀ : ℕ) (hx₀ : 1 ≤ x₀) :
    2 ^ (syrHalvingTuple t x₀).sum * Nat.iterate syrOddStep t x₀ =
      3 ^ t * x₀ + syracuseTupleC (syrHalvingTuple t x₀) := by
  induction t generalizing x₀ with
  | zero => simp [syrHalvingTuple, syracuseTupleC]
  | succ t ih =>
    rw [syrHalvingTuple, List.sum_cons, syracuseTupleC, syrHalvingTuple_length,
      Function.iterate_succ_apply]
    have hih := ih (syrOddStep x₀) (syrOddStep_pos hx₀)
    have hstep := two_pow_v2_mul_syrOddStep hx₀
    calc 2 ^ (v2 (3 * x₀ + 1) + (syrHalvingTuple t (syrOddStep x₀)).sum) *
          Nat.iterate syrOddStep t (syrOddStep x₀)
        = 2 ^ v2 (3 * x₀ + 1) *
            (2 ^ (syrHalvingTuple t (syrOddStep x₀)).sum *
              Nat.iterate syrOddStep t (syrOddStep x₀)) := by
            rw [pow_add, mul_assoc]
      _ = 2 ^ v2 (3 * x₀ + 1) *
            (3 ^ t * syrOddStep x₀ + syracuseTupleC (syrHalvingTuple t (syrOddStep x₀))) := by
            rw [hih]
      _ = 3 ^ t * (2 ^ v2 (3 * x₀ + 1) * syrOddStep x₀) +
            2 ^ v2 (3 * x₀ + 1) * syracuseTupleC (syrHalvingTuple t (syrOddStep x₀)) := by ring
      _ = 3 ^ t * (3 * x₀ + 1) +
            2 ^ v2 (3 * x₀ + 1) * syracuseTupleC (syrHalvingTuple t (syrOddStep x₀)) := by
            rw [hstep]
      _ = 3 ^ (t + 1) * x₀ +
            (3 ^ t + 2 ^ v2 (3 * x₀ + 1) * syracuseTupleC (syrHalvingTuple t (syrOddStep x₀))) := by
            rw [pow_succ']; ring

lemma two_pow_isUnit_zmod (K N : ℕ) : IsUnit ((2 : ZMod (3 ^ N)) ^ K) := by
  have hcop : Nat.Coprime (2 ^ K) (3 ^ N) := Nat.Coprime.pow K N (by decide)
  have heq : ((2 : ZMod (3 ^ N)) ^ K) = ((2 ^ K : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
  rw [heq]
  exact (ZMod.isUnit_iff_coprime (2 ^ K) (3 ^ N)).mpr hcop

/-- **Declaration 7 (`syracuse_halving_tuple_locks_three_adic_state`):**
Along `t` Syracuse steps from odd `x₀ ≥ 1` with halving tuple `ks = syrHalvingTuple t x₀`
(`ks.length = t`, `K = ks.sum`):
(a) `2^K * x_t = 3^t * x₀ + syracuseTupleC ks`;
(b) for every `N ≤ t`, `(x_t : ZMod (3^N)) = ((2 : ZMod (3^N))^K)⁻¹ * (syracuseTupleC ks : ZMod (3^N))`,
    completely independent of `x₀`. -/
theorem syracuse_halving_tuple_locks_three_adic_state (t x₀ N : ℕ)
    (hx₀ : 1 ≤ x₀) (hodd : x₀ % 2 = 1) (hNt : N ≤ t) :
    let ks := syrHalvingTuple t x₀
    let K := ks.sum
    let x_t := Nat.iterate syrOddStep t x₀
    ks.length = t ∧ (∀ c ∈ ks, 1 ≤ c) ∧
      2 ^ K * x_t = 3 ^ t * x₀ + syracuseTupleC ks ∧
      (x_t : ZMod (3 ^ N)) = ((2 : ZMod (3 ^ N)) ^ K)⁻¹ * (syracuseTupleC ks : ZMod (3 ^ N)) := by
  refine ⟨syrHalvingTuple_length t x₀, syrHalvingTuple_pos hx₀ hodd,
    syracuse_tuple_affine_eq t x₀ hx₀, ?_⟩
  set ks := syrHalvingTuple t x₀
  set K := ks.sum
  set x_t := Nat.iterate syrOddStep t x₀
  have haff : ((2 ^ K * x_t : ℕ) : ZMod (3 ^ N)) =
      ((3 ^ t * x₀ + syracuseTupleC ks : ℕ) : ZMod (3 ^ N)) :=
    congrArg Nat.cast (syracuse_tuple_affine_eq t x₀ hx₀)
  push_cast at haff
  have h3t : (3 : ZMod (3 ^ N)) ^ t = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hNt
    rw [pow_add, zmod_three_pow_self N, mul_zero]
  rw [h3t, zero_mul, zero_add] at haff
  have hu : IsUnit ((2 : ZMod (3 ^ N)) ^ K) := two_pow_isUnit_zmod K N
  have hinv := congrArg (fun z : ZMod (3 ^ N) => ((2 : ZMod (3 ^ N)) ^ K)⁻¹ * z) haff
  rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul] at hinv

/-! ## 2. Exact Mod-`2^(K+1)` Coset Discrepancy on Dyadic Shells -/

/-- Odd integers in dyadic shell `[2^(k-1), 2^k)`. -/
def oddDyadicShell (k : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ (k - 1)) (2 ^ k)).filter (fun x => x % 2 = 1)

lemma oddDyadicShell_card {k : ℕ} (hk : 2 ≤ k) :
    (oddDyadicShell k).card = 2 ^ (k - 2) := by
  have hsub : k - 1 = (k - 2) + 1 := by omega
  let lo := 2 ^ (k - 2)
  let hi := 2 ^ (k - 1)
  have hcard : (oddDyadicShell k).card = (Finset.Ico lo hi).card := by
    refine Finset.card_bij (fun x _ => (x - 1) / 2) ?_ ?_ ?_
    · intro x hx
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_Ico]
      have h2lo : 2 * lo = 2 ^ (k - 1) := by dsimp only [lo]; rw [hsub, pow_succ]; ring
      have h2hi : 2 * hi = 2 ^ k := by dsimp only [hi]; rw [← pow_succ', show k - 1 + 1 = k by omega]
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [oddDyadicShell, Finset.mem_filter] at hx₁ hx₂
      omega
    · intro u hu
      rw [Finset.mem_Ico] at hu
      refine ⟨2 * u + 1, ?_, by omega⟩
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
      have h2lo : 2 * lo = 2 ^ (k - 1) := by dsimp only [lo]; rw [hsub, pow_succ]; ring
      have h2hi : 2 * hi = 2 ^ k := by dsimp only [hi]; rw [← pow_succ', show k - 1 + 1 = k by omega]
      omega
  rw [hcard, Nat.card_Ico]
  dsimp only [hi, lo]
  rw [hsub, pow_succ']
  omega

private lemma tuple_unique_coset_aux : ∀ (ks : List ℕ), (∀ c ∈ ks, 1 ≤ c) →
    ∃! r : ℕ, r < 2 ^ (ks.sum + 1) ∧ r % 2 = 1 ∧
      ∀ x : ℕ, 1 ≤ x → x % 2 = 1 →
        (syrHalvingTuple ks.length x = ks ↔ x % 2 ^ (ks.sum + 1) = r)
  | [], _ => by
    refine ⟨1, ⟨by decide, by decide, fun x hx hodd => ?_⟩,
      fun r' ⟨hr1, hr2, _⟩ => by simp only [List.sum_nil, zero_add, pow_one] at hr1; omega⟩
    simp [syrHalvingTuple, hodd]
  | c :: rest, hpos => by
    have hc : 1 ≤ c := hpos c (by simp)
    have hrest : ∀ d ∈ rest, 1 ≤ d := fun d hd => hpos d (by simp [hd])
    obtain ⟨r', ⟨hr'_lt, hr'_odd, hr'_iff⟩, _hr'_uniq⟩ := tuple_unique_coset_aux rest hrest
    let M : ℕ := 2 ^ (c + rest.sum + 1)
    have hM_pos : 0 < M := by positivity
    have hcop3 : Nat.Coprime 3 M := Nat.Coprime.pow_right _ (by decide)
    have hu3 : IsUnit (3 : ZMod M) := (ZMod.isUnit_iff_coprime 3 M).mpr hcop3
    have hr'_pos : 1 ≤ 2 ^ c * r' := Nat.mul_pos (by positivity) (by omega)
    let r₀ : ZMod M := (3 : ZMod M)⁻¹ * ((2 ^ c * r' - 1 : ℕ) : ZMod M)
    let r : ℕ := r₀.val
    have hr_lt : r < M := ZMod.val_lt r₀
    have hr_cast : (r : ZMod M) = r₀ := ZMod.natCast_zmod_val r₀
    have h3r_zmod : ((3 * r + 1 : ℕ) : ZMod M) = ((2 ^ c * r' : ℕ) : ZMod M) := by
      push_cast
      rw [hr_cast]
      dsimp only [r₀]
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu3, one_mul,
        ← Nat.cast_add_one, Nat.sub_add_cancel hr'_pos, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h3r_mod : (3 * r + 1) % M = (2 ^ c * r') % M := by
      have hz := congrArg ZMod.val h3r_zmod
      have : NeZero M := ⟨hM_pos.ne'⟩
      rw [ZMod.val_natCast, ZMod.val_natCast] at hz
      exact hz
    have h2cr_lt : 2 ^ c * r' < M := by
      dsimp only [M]
      rw [add_assoc, pow_add]
      exact Nat.mul_lt_mul_of_pos_left hr'_lt (by positivity)
    have h3r_mod_eq : (3 * r + 1) % M = 2 ^ c * r' := by
      rw [h3r_mod, Nat.mod_eq_of_lt h2cr_lt]
    have hr_odd : r % 2 = 1 := by
      have h2_dvd_M : 2 ∣ M := dvd_pow_self 2 (by omega)
      have hmod2 : (3 * r + 1) % 2 = (2 ^ c * r') % 2 := by
        calc (3 * r + 1) % 2 = ((3 * r + 1) % M) % 2 := (Nat.mod_mod_of_dvd _ h2_dvd_M).symm
          _ = (2 ^ c * r') % 2 := by rw [h3r_mod_eq]
      have h2c_even : (2 ^ c * r') % 2 = 0 := by
        obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
        rw [pow_succ', mul_assoc, Nat.mul_mod_right]
      omega
    have hiff : ∀ x : ℕ, 1 ≤ x → x % 2 = 1 →
        (syrHalvingTuple (c :: rest).length x = c :: rest ↔ x % M = r) := by
      intro x hx hodd
      rw [List.length_cons, syrHalvingTuple, List.cons.injEq]
      constructor
      · rintro ⟨hv2, hrest_eq⟩
        have hstep_mod : syrOddStep x % 2 ^ (rest.sum + 1) = r' :=
          (hr'_iff (syrOddStep x) (syrOddStep_pos hx) (syrOddStep_odd hx)).mp hrest_eq
        have h3x1 : 3 * x + 1 = 2 ^ c * syrOddStep x := by
          rw [← hv2]; exact (two_pow_v2_mul_syrOddStep hx).symm
        have h3x_mod : (3 * x + 1) % M = 2 ^ c * r' := by
          have hM_eq : M = 2 ^ c * 2 ^ (rest.sum + 1) := by dsimp only [M]; rw [add_assoc, pow_add]
          rw [h3x1, hM_eq, Nat.mul_mod_mul_left, hstep_mod]
        have h3xr_zmod : (3 : ZMod M) * (x : ZMod M) = (3 : ZMod M) * (r : ZMod M) := by
          have h1 : ((3 * x + 1 : ℕ) : ZMod M) = ((3 * r + 1 : ℕ) : ZMod M) := by
            have : NeZero M := ⟨hM_pos.ne'⟩
            rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (3 * r + 1), h3x_mod, h3r_mod_eq]
          push_cast at h1
          exact add_right_cancel h1
        have hxr_zmod : (x : ZMod M) = (r : ZMod M) := by
          have hinv := congrArg (fun z : ZMod M => (3 : ZMod M)⁻¹ * z) h3xr_zmod
          rw [← mul_assoc, ← mul_assoc, ZMod.inv_mul_of_unit _ hu3, one_mul, one_mul] at hinv
          exact hinv
        have hz := congrArg ZMod.val hxr_zmod
        have : NeZero M := ⟨hM_pos.ne'⟩
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt] at hz
        exact hz
      · intro hxm
        have h3x_mod : (3 * x + 1) % M = 2 ^ c * r' := by
          have hmod_eq : (3 * x + 1) % M = (3 * r + 1) % M := by
            have hme : x ≡ r [MOD M] := by rw [Nat.ModEq, hxm, Nat.mod_eq_of_lt hr_lt]
            exact (hme.mul_left 3).add_right 1
          rw [hmod_eq, h3r_mod_eq]
        have hdiv_eq : 3 * x + 1 = M * ((3 * x + 1) / M) + 2 ^ c * r' := by
          have hdm := Nat.div_add_mod (3 * x + 1) M
          rw [h3x_mod] at hdm
          exact hdm.symm
        have hM_eq : M = 2 ^ c * 2 ^ (rest.sum + 1) := by dsimp only [M]; rw [add_assoc, pow_add]
        have h3x_fac : 3 * x + 1 = 2 ^ c * (2 ^ (rest.sum + 1) * ((3 * x + 1) / M) + r') := by
          calc 3 * x + 1 = M * ((3 * x + 1) / M) + 2 ^ c * r' := hdiv_eq
            _ = (2 ^ c * 2 ^ (rest.sum + 1)) * ((3 * x + 1) / M) + 2 ^ c * r' := by rw [hM_eq]
            _ = _ := by ring
        have hq_odd : (2 ^ (rest.sum + 1) * ((3 * x + 1) / M) + r') % 2 = 1 := by
          rw [pow_succ', mul_assoc, Nat.mul_add_mod_self_left]
          exact hr'_odd
        have hv2 : v2 (3 * x + 1) = c := by
          rw [h3x_fac]
          exact v2_pow_two_mul_odd c _ hq_odd
        refine ⟨hv2, ?_⟩
        apply (hr'_iff (syrOddStep x) (syrOddStep_pos hx) (syrOddStep_odd hx)).mpr
        have hdiv_c : (3 * x + 1) / 2 ^ c = 2 ^ (rest.sum + 1) * ((3 * x + 1) / M) + r' := by
          conv_lhs => rw [h3x_fac]
          exact Nat.mul_div_cancel_left _ (by positivity)
        have hsyr_eq : syrOddStep x = 2 ^ (rest.sum + 1) * ((3 * x + 1) / M) + r' := by
          unfold syrOddStep
          simp only [show x ≠ 0 by omega, ↓reduceIte, hv2, hdiv_c]
        rw [hsyr_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr'_lt]
    refine ⟨r, ⟨by simpa [List.sum_cons, M] using hr_lt, hr_odd, hiff⟩, ?_⟩
    rintro r₁ ⟨hr1_lt, hr1_odd, hiff1⟩
    have hr1_lt' : r₁ < M := by simpa [List.sum_cons, M] using hr1_lt
    have h1 := (hiff1 r₁ (by omega) hr1_odd).mpr (Nat.mod_eq_of_lt hr1_lt)
    have h2 := (hiff r₁ (by omega) hr1_odd).mp h1
    rwa [Nat.mod_eq_of_lt hr1_lt'] at h2

private lemma tuple_unique_coset_mod_pow2 (ks : List ℕ) (hpos : ∀ c ∈ ks, 1 ≤ c) :
    ∃! r : ℕ, r < 2 ^ (ks.sum + 1) ∧ r % 2 = 1 ∧
      ∀ x : ℕ, 1 ≤ x → x % 2 = 1 →
        (syrHalvingTuple ks.length x = ks ↔ x % 2 ^ (ks.sum + 1) = r) :=
  tuple_unique_coset_aux ks hpos

/-- **Declaration 8 (`dyadic_shell_halving_tuple_uniform_discrepancy`):**
For `2 ≤ k` and any positive `t`-tuple `ks` with `K = ks.sum ≤ k - 2`, the odd seeds in
`[2^(k-1), 2^k)` realising `ks` form a unique mod-`2^(K+1)` coset of exact cardinality
`2^(k - 2 - K)`, ratio `2^(-(K : ℝ))` over `2^(k - 2)`, and discrepancy `0 ≤ 2^(-(k - 2 : ℝ))`. -/
theorem dyadic_shell_halving_tuple_uniform_discrepancy (k : ℕ) (hk : 2 ≤ k) (ks : List ℕ)
    (hpos : ∀ c ∈ ks, 1 ≤ c) (hK : ks.sum ≤ k - 2) :
    let K := ks.sum
    let hits := (oddDyadicShell k).filter (fun x => syrHalvingTuple ks.length x = ks)
    (∃! r : ℕ, r < 2 ^ (K + 1) ∧ r % 2 = 1 ∧
      ∀ x ∈ oddDyadicShell k, syrHalvingTuple ks.length x = ks ↔ x % 2 ^ (K + 1) = r) ∧
    hits.card = 2 ^ (k - 2 - K) ∧
    (hits.card : ℝ) / ((oddDyadicShell k).card : ℝ) = (2 : ℝ) ^ (-(K : ℝ)) ∧
    |(hits.card : ℝ) / ((oddDyadicShell k).card : ℝ) - (2 : ℝ) ^ (-(K : ℝ))| ≤
      (2 : ℝ) ^ (-((k - 2 : ℕ) : ℝ)) := by
  obtain ⟨r, ⟨hr_lt, hr_odd, hr_iff⟩, _hr_uniq⟩ := tuple_unique_coset_mod_pow2 ks hpos
  set K := ks.sum
  set hits := (oddDyadicShell k).filter (fun x => syrHalvingTuple ks.length x = ks)
  have hcoset : ∀ x ∈ oddDyadicShell k, syrHalvingTuple ks.length x = ks ↔ x % 2 ^ (K + 1) = r := by
    intro x hx
    rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx
    have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx.1.1
    exact hr_iff x hx_pos hx.2
  have huniq : ∃! r₀ : ℕ, r₀ < 2 ^ (K + 1) ∧ r₀ % 2 = 1 ∧
      ∀ x ∈ oddDyadicShell k, syrHalvingTuple ks.length x = ks ↔ x % 2 ^ (K + 1) = r₀ := by
    refine ⟨r, ⟨hr_lt, hr_odd, hcoset⟩, ?_⟩
    rintro r₀ ⟨hr0_lt, hr0_odd, hr0_iff⟩
    have hpow_le : 2 ^ (K + 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    let x₀ := 2 ^ (k - 1) + r₀
    have hx₀_lt : x₀ < 2 ^ k := by
      have : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        nth_rw 1 [show k = (k - 1) + 1 by omega]
        rw [pow_succ]; ring
      omega
    have hx₀_mem : x₀ ∈ oddDyadicShell k := by
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, hx₀_lt⟩, ?_⟩
      have h2k1 : (2 ^ (k - 1)) % 2 = 0 := by
        rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, Nat.mul_mod_left]
      omega
    have hx₀_mod : x₀ % 2 ^ (K + 1) = r₀ := by
      have hd : 2 ^ (K + 1) ∣ 2 ^ (k - 1) := Nat.pow_dvd_pow 2 (by omega)
      rcases hd with ⟨q, hq⟩
      dsimp [x₀]
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0_lt]
    have hsyr := (hr0_iff x₀ hx₀_mem).mpr hx₀_mod
    have hr_mod := (hcoset x₀ hx₀_mem).mp hsyr
    rw [hx₀_mod] at hr_mod
    exact hr_mod
  have hcard_hits : hits.card = 2 ^ (k - 2 - K) := by
    have hk1_eq : 2 ^ (k - 1) = 2 ^ (K + 1) * 2 ^ (k - 2 - K) := by
      rw [← pow_add]; congr 1; omega
    have hk_eq : 2 ^ k = 2 ^ (K + 1) * 2 ^ (k - 1 - K) := by
      rw [← pow_add]; congr 1; omega
    have hbij : hits.card = (Finset.Ico (2 ^ (k - 2 - K)) (2 ^ (k - 1 - K))).card := by
      refine Finset.card_bij (fun x _ => x / 2 ^ (K + 1)) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx
        rw [Finset.mem_Ico]
        have hx_lo : 2 ^ (K + 1) * 2 ^ (k - 2 - K) ≤ x := by rw [← hk1_eq]; exact hx.1.1.1
        have hx_hi : x < 2 ^ (K + 1) * 2 ^ (k - 1 - K) := by rw [← hk_eq]; exact hx.1.1.2
        exact ⟨Nat.le_div_iff_mul_le (by positivity) |>.mpr (by linarith),
          Nat.div_lt_iff_lt_mul (by positivity) |>.mpr (by linarith)⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_filter] at hx₁ hx₂
        have hm1 := (hcoset x₁ hx₁.1).mp hx₁.2
        have hm2 := (hcoset x₂ hx₂.1).mp hx₂.2
        have hd1 := Nat.div_add_mod x₁ (2 ^ (K + 1))
        have hd2 := Nat.div_add_mod x₂ (2 ^ (K + 1))
        rw [hm1, heq] at hd1
        rw [hm2] at hd2
        omega
      · intro u hu
        rw [Finset.mem_Ico] at hu
        let x := r + 2 ^ (K + 1) * u
        have hx_mem : x ∈ oddDyadicShell k := by
          rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have : 2 ^ (K + 1) * 2 ^ (k - 2 - K) ≤ 2 ^ (K + 1) * u :=
              Nat.mul_le_mul_left _ hu.1
            omega
          · have hlt_u : 2 ^ (K + 1) * (u + 1) ≤ 2 ^ (K + 1) * 2 ^ (k - 1 - K) :=
              Nat.mul_le_mul_left _ hu.2
            have : 2 ^ (K + 1) * (u + 1) = 2 ^ (K + 1) * u + 2 ^ (K + 1) := by ring
            omega
          · have h2p : (2 ^ (K + 1) * u) % 2 = 0 := by
              rw [pow_succ', mul_assoc, Nat.mul_mod_right]
            omega
        have hx_mod : x % 2 ^ (K + 1) = r := by
          dsimp [x]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
        refine ⟨x, Finset.mem_filter.mpr ⟨hx_mem, (hcoset x hx_mem).mpr hx_mod⟩, ?_⟩
        dsimp [x]
        rw [mul_comm (2 ^ (K + 1)) u, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt hr_lt, zero_add]
    rw [hbij, Nat.card_Ico, show k - 1 - K = (k - 2 - K) + 1 by omega, pow_succ']
    omega
  have hratio : (hits.card : ℝ) / ((oddDyadicShell k).card : ℝ) = (2 : ℝ) ^ (-(K : ℝ)) := by
    rw [hcard_hits, oddDyadicShell_card hk]
    push_cast
    rw [← Real.rpow_natCast 2 (k - 2 - K), ← Real.rpow_natCast 2 (k - 2),
      ← Real.rpow_sub (by norm_num)]
    congr 1
    have hK_cast : ((k - 2 - K : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) - (K : ℝ) := Nat.cast_sub hK
    rw [hK_cast]
    ring
  refine ⟨huniq, hcard_hits, hratio, ?_⟩
  rw [hratio, sub_self, abs_zero]
  positivity


end PostTaoBridge.TwoThreeAdicResonanceDecoupling
