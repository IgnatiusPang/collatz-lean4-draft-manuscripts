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

private lemma oddDyadicShell_card {k : ℕ} (hk : 2 ≤ k) :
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

/-! ## 3. Pre-Exhaustion `ℓ₁` Renewal Convergence & `1 → 1` Bias Barrier -/

/-- Exact `N`-step deterministic Syracuse shell distribution on `ZMod (3^N)` over `[2^(k-1), 2^k)`. -/
noncomputable def shellSyrDist (N k : ℕ) : ZMod (3 ^ N) → ℝ :=
  fun y => (((oddDyadicShell k).filter
    (fun x => ((Nat.iterate syrOddStep N x : ℕ) : ZMod (3 ^ N)) = y)).card : ℝ) /
    ((oddDyadicShell k).card : ℝ)

private lemma shellSyrDist_prob (N k : ℕ) (hk : 2 ≤ k) :
    (∀ y, 0 ≤ shellSyrDist N k y) ∧ ∑ y : ZMod (3 ^ N), shellSyrDist N k y = 1 := by
  have hcard : 0 < (oddDyadicShell k).card := by rw [oddDyadicShell_card hk]; positivity
  refine ⟨fun y => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  unfold shellSyrDist
  rw [← Finset.sum_div]
  have hsum_card : (∑ y : ZMod (3 ^ N), ((oddDyadicShell k).filter
      (fun x => ((Nat.iterate syrOddStep N x : ℕ) : ZMod (3 ^ N)) = y)).card) =
      (oddDyadicShell k).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨_, hx, rfl⟩⟩
    · intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hcast : (∑ y : ZMod (3 ^ N), (((oddDyadicShell k).filter
      (fun x => ((Nat.iterate syrOddStep N x : ℕ) : ZMod (3 ^ N)) = y)).card : ℝ)) =
      ((oddDyadicShell k).card : ℝ) := by
    exact_mod_cast hsum_card
  rw [hcast, div_self (Nat.cast_ne_zero.mpr hcard.ne')]

/-- Finite collection of all positive `N`-tuples summing to at most `M`. -/
def posTuplesLe : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | N + 1, M =>
    (Finset.Icc 1 M).biUnion fun c =>
      (posTuplesLe N (M - c)).image (fun rest => c :: rest)

lemma posTuplesLe_mem_iff : ∀ (N M : ℕ) (ks : List ℕ),
    ks ∈ posTuplesLe N M ↔ (ks.length = N ∧ (∀ c ∈ ks, 1 ≤ c) ∧ ks.sum ≤ M)
  | 0, M, ks => by
    simp only [posTuplesLe, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, _⟩; rfl
  | N + 1, M, ks => by
    simp only [posTuplesLe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨c, ⟨hc1, hcM⟩, rest, hrest, rfl⟩
      obtain ⟨hlen, hpos, hsum⟩ := (posTuplesLe_mem_iff N (M - c) rest).mp hrest
      refine ⟨by simp [hlen], ?_, by simp; omega⟩
      intro d hd
      rw [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hc1
      · exact hpos d hd
    · rintro ⟨hlen, hpos, hsum⟩
      rcases ks with _ | ⟨c, rest⟩
      · simp at hlen
      · simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hlen hsum
        have hc1 : 1 ≤ c := hpos c (by simp)
        have hrest_pos : ∀ d ∈ rest, 1 ≤ d := fun d hd => hpos d (by simp [hd])
        refine ⟨c, ⟨hc1, by omega⟩, rest, ?_, rfl⟩
        exact (posTuplesLe_mem_iff N (M - c) rest).mpr ⟨hlen, hrest_pos, by omega⟩

private lemma posTuplesLe_sum_weight (N M : ℕ) :
    (1 : ℝ) - ∑ ks ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ ks.sum =
      (1 / 2 : ℝ) ^ M * ∑ j ∈ Finset.range N, (Nat.choose M j : ℝ) := by
  induction N generalizing M with
  | zero => simp [posTuplesLe]
  | succ N ih =>
    induction M with
    | zero =>
      simp only [posTuplesLe]
      rw [Finset.sum_range_succ']
      simp [Nat.choose_zero_succ]
    | succ M ihM =>
      have hsplit : posTuplesLe (N + 1) (M + 1) =
          (posTuplesLe N M).image (fun rest => 1 :: rest) ∪
          ((posTuplesLe (N + 1) M).image fun ks => match ks with | [] => [] | c :: r => (c + 1) :: r) := by
        ext ks
        simp only [Finset.mem_union, Finset.mem_image, posTuplesLe_mem_iff]
        constructor
        · rintro ⟨hlen, hpos, hsum⟩
          rcases ks with _ | ⟨c, rest⟩
          · simp at hlen
          · simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hlen hsum
            have hc : 1 ≤ c := hpos c (by simp)
            have hrp : ∀ d ∈ rest, 1 ≤ d := fun d hd => hpos d (by simp [hd])
            by_cases hc1 : c = 1
            · subst hc1
              exact Or.inl ⟨rest, ⟨hlen, hrp, by omega⟩, rfl⟩
            · refine Or.inr ⟨(c - 1) :: rest, ⟨by simp [hlen], ?_, by simp; omega⟩, ?_⟩
              · intro d hd
                rw [List.mem_cons] at hd
                rcases hd with rfl | hd
                · omega
                · exact hrp d hd
              · simp [show c - 1 + 1 = c by omega]
        · rintro (⟨rest, ⟨hlen, hrp, hsum⟩, rfl⟩ | ⟨ks', ⟨hlen, hpos', hsum'⟩, hks⟩)
          · refine ⟨by simp [hlen], ?_, by simp; omega⟩
            intro d hd
            rw [List.mem_cons] at hd
            rcases hd with rfl | hd <;> [exact le_rfl; exact hrp d hd]
          · rcases ks' with _ | ⟨c, rest⟩
            · simp at hlen
            · dsimp only at hks
              rw [← hks]
              simp only [List.length_cons, List.sum_cons] at hlen hsum' ⊢
              refine ⟨hlen, ?_, by omega⟩
              intro d hd
              rw [List.mem_cons] at hd
              rcases hd with rfl | hd
              · omega
              · exact hpos' d (by simp [hd])
      have hdisj : Disjoint ((posTuplesLe N M).image (fun rest => 1 :: rest))
          ((posTuplesLe (N + 1) M).image fun ks => match ks with | [] => [] | c :: r => (c + 1) :: r) := by
        rw [Finset.disjoint_left]
        intro ks h1 h2
        simp only [Finset.mem_image, posTuplesLe_mem_iff] at h1 h2
        rcases h1 with ⟨rest, _, rfl⟩
        rcases h2 with ⟨ks', ⟨hlen, hpos', _⟩, hks⟩
        rcases ks' with _ | ⟨c, r⟩
        · simp at hlen
        · dsimp only at hks
          have hc1 : 1 ≤ c := hpos' c (by simp)
          injection hks with hc_eq _
          omega
      have hinj1 : Set.InjOn (fun rest => (1 :: rest : List ℕ)) (posTuplesLe N M) := by
        intro a _ b _ hab; injection hab
      have hinj2 : Set.InjOn (fun ks : List ℕ => match ks with | [] => [] | c :: r => (c + 1) :: r)
          (posTuplesLe (N + 1) M) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, posTuplesLe_mem_iff] at ha hb
        rcases a with _ | ⟨ca, ra⟩
        · simp at ha
        · rcases b with _ | ⟨cb, rb⟩
          · simp at hb
          · dsimp only at hab
            injection hab with hc hr
            congr 1; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a ha b hb h => hinj1 ha hb h),
        Finset.sum_image (fun a ha b hb h => hinj2 ha hb h)]
      have hsum1 : ∑ rest ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ (1 :: rest).sum =
          (1 / 2 : ℝ) * ∑ rest ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ rest.sum := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun rest _ => ?_
        rw [List.sum_cons, pow_add, pow_one]
      have hsum2 : ∑ ks ∈ posTuplesLe (N + 1) M,
          (1 / 2 : ℝ) ^ (match ks with | [] => [] | c :: r => (c + 1) :: r).sum =
          (1 / 2 : ℝ) * ∑ ks ∈ posTuplesLe (N + 1) M, (1 / 2 : ℝ) ^ ks.sum := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ks hks => ?_
        rw [posTuplesLe_mem_iff] at hks
        rcases ks with _ | ⟨c, r⟩
        · simp at hks
        · dsimp only
          rw [List.sum_cons, List.sum_cons, add_assoc, add_comm 1 r.sum, ← add_assoc,
            pow_add, pow_one, mul_comm]
      rw [hsum1, hsum2]
      have ih_M := ih M
      have hpascal : ∑ j ∈ Finset.range (N + 1), (Nat.choose (M + 1) j : ℝ) =
          ∑ j ∈ Finset.range N, (Nat.choose M j : ℝ) +
          ∑ j ∈ Finset.range (N + 1), (Nat.choose M j : ℝ) := by
        have hstep : ∑ j ∈ Finset.range (N + 1), (Nat.choose (M + 1) j : ℝ) =
            1 + ∑ j ∈ Finset.range N, ((Nat.choose M (j + 1) : ℝ) + (Nat.choose M j : ℝ)) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.cast_one]
          rw [add_comm _ (1 : ℝ)]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.choose_succ_succ, add_comm (Nat.choose M j)]
          push_cast; rfl
        rw [hstep, Finset.sum_add_distrib]
        have hshift : 1 + ∑ j ∈ Finset.range N, (Nat.choose M (j + 1) : ℝ) =
            ∑ j ∈ Finset.range (N + 1), (Nat.choose M j : ℝ) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.cast_one]
          ring
        linarith
      rw [hpascal, pow_succ']
      linarith

private lemma choose_le_pow_nat (M j : ℕ) : Nat.choose M j ≤ M ^ j := by
  have hdesc : Nat.descFactorial M j ≤ M ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le M j) ih
  have hmul : Nat.factorial j * Nat.choose M j = Nat.descFactorial M j :=
    (Nat.descFactorial_eq_factorial_mul_choose M j).symm
  have h1 : Nat.choose M j ≤ Nat.factorial j * Nat.choose M j :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
  omega

/-- Left-fold Syracuse step on `ZMod (3^N)` along halving tuple `ks`. -/
def foldSyrZMod (N : ℕ) (ks : List ℕ) (z : ZMod (3 ^ N)) : ZMod (3 ^ N) :=
  ks.foldl (fun acc c => stepMap N ((c - 1) % syracusePeriod N + 1) acc) z

private lemma stepMap_modPeriod_eq (N : ℕ) (hN : 1 ≤ N) (c : ℕ) (hc : 1 ≤ c) (x : ℕ)
    (hstep : 2 ^ c * syrOddStep x = 3 * x + 1) :
    (syrOddStep x : ZMod (3 ^ N)) =
      stepMap N ((c - 1) % syracusePeriod N + 1) (x : ZMod (3 ^ N)) := by
  set L := syracusePeriod N
  have hL : 1 ≤ L := syracusePeriod_pos N
  have hmod_lt : (c - 1) % L + 1 ≤ L := Nat.succ_le_of_lt (Nat.mod_lt (c - 1) hL)
  have h2L : (2 : ZMod (3 ^ N)) ^ L = 1 := two_pow_syracusePeriod_eq_one hN
  have hsum_exp : c + (L - ((c - 1) % L + 1)) = ((c - 1) / L + 1) * L := by
    have hmod_lt' : (c - 1) % L < L := Nat.mod_lt (c - 1) hL
    have hdm := Nat.div_add_mod (c - 1) L
    calc c + (L - ((c - 1) % L + 1))
        = (c - 1) + 1 + L - ((c - 1) % L + 1) := by omega
      _ = (L * ((c - 1) / L) + (c - 1) % L) + 1 + L - ((c - 1) % L + 1) := by rw [hdm]
      _ = L * ((c - 1) / L) + L := by omega
      _ = ((c - 1) / L + 1) * L := by ring
  have h2_mul : (2 : ZMod (3 ^ N)) ^ c * (2 : ZMod (3 ^ N)) ^ (L - ((c - 1) % L + 1)) = 1 := by
    rw [← pow_add, hsum_exp, mul_comm, pow_mul, h2L, one_pow]
  have hu : IsUnit ((2 : ZMod (3 ^ N)) ^ c) := two_pow_isUnit_zmod c N
  have hlhs : (2 : ZMod (3 ^ N)) ^ c * (syrOddStep x : ZMod (3 ^ N)) =
      3 * (x : ZMod (3 ^ N)) + 1 := by
    have hcast : ((2 ^ c * syrOddStep x : ℕ) : ZMod (3 ^ N)) =
        ((3 * x + 1 : ℕ) : ZMod (3 ^ N)) := congrArg Nat.cast hstep
    push_cast at hcast
    exact hcast
  have hrhs : (2 : ZMod (3 ^ N)) ^ c * stepMap N ((c - 1) % L + 1) (x : ZMod (3 ^ N)) =
      3 * (x : ZMod (3 ^ N)) + 1 := by
    unfold stepMap
    calc (2 : ZMod (3 ^ N)) ^ c * ((3 * (x : ZMod (3 ^ N)) + 1) * (2 : ZMod (3 ^ N)) ^ (L - ((c - 1) % L + 1)))
        = (3 * (x : ZMod (3 ^ N)) + 1) * ((2 : ZMod (3 ^ N)) ^ c * (2 : ZMod (3 ^ N)) ^ (L - ((c - 1) % L + 1))) := by ring
      _ = 3 * (x : ZMod (3 ^ N)) + 1 := by rw [h2_mul, mul_one]
  exact hu.mul_left_cancel (hlhs.trans hrhs.symm)

private lemma syrOddStep_iter_eq_foldSyrZMod (N : ℕ) (hN : 1 ≤ N) :
    ∀ (t x : ℕ), 1 ≤ x → x % 2 = 1 →
      ((Nat.iterate syrOddStep t x : ℕ) : ZMod (3 ^ N)) =
        foldSyrZMod N (syrHalvingTuple t x) (x : ZMod (3 ^ N))
  | 0, x, _, _ => by simp [syrHalvingTuple, foldSyrZMod]
  | t + 1, x, hx, hodd => by
    rw [Function.iterate_succ_apply, syrHalvingTuple, foldSyrZMod, List.foldl_cons]
    have h1 := syrOddStep_iter_eq_foldSyrZMod N hN t (syrOddStep x) (syrOddStep_pos hx) (syrOddStep_odd hx)
    have h2 := stepMap_modPeriod_eq N hN (v2 (3 * x + 1)) (v2_three_mul_add_one_pos hodd) x
      (two_pow_v2_mul_syrOddStep hx)
    rw [← h2]
    exact h1

private lemma foldSyrZMod_sub (N : ℕ) (ks : List ℕ) (a b : ZMod (3 ^ N)) :
    ∃ u : ZMod (3 ^ N), foldSyrZMod N ks a - foldSyrZMod N ks b = (3 : ZMod (3 ^ N)) ^ ks.length * u * (a - b) := by
  induction ks generalizing a b with
  | nil =>
    refine ⟨1, ?_⟩
    simp [foldSyrZMod]
  | cons c rest ih =>
    simp only [foldSyrZMod, List.foldl_cons, List.length_cons]
    have hstep : stepMap N ((c - 1) % syracusePeriod N + 1) a -
        stepMap N ((c - 1) % syracusePeriod N + 1) b =
        3 * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - ((c - 1) % syracusePeriod N + 1)) * (a - b) := by
      unfold stepMap; ring
    obtain ⟨u, hu⟩ := ih (stepMap N ((c - 1) % syracusePeriod N + 1) a)
      (stepMap N ((c - 1) % syracusePeriod N + 1) b)
    refine ⟨u * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - ((c - 1) % syracusePeriod N + 1)), ?_⟩
    unfold foldSyrZMod at hu
    rw [hu, hstep, pow_succ']
    ring

private lemma foldSyrZMod_eq_zero_seed (N : ℕ) (ks : List ℕ) (hlen : ks.length = N)
    (z : ZMod (3 ^ N)) :
    foldSyrZMod N ks z = foldSyrZMod N ks 0 := by
  obtain ⟨u, hu⟩ := foldSyrZMod_sub N ks z 0
  rw [hlen, zmod_three_pow_self N, zero_mul, zero_mul] at hu
  exact sub_eq_zero.mp hu

private lemma foldSyrZMod_modPeriod (N : ℕ) (ks : List ℕ) (z : ZMod (3 ^ N)) :
    foldSyrZMod N (ks.map fun c => (c - 1) % syracusePeriod N + 1) z = foldSyrZMod N ks z := by
  induction ks generalizing z with
  | nil => rfl
  | cons c rest ih =>
    simp only [foldSyrZMod, List.map_cons, List.foldl_cons, Nat.add_sub_cancel]
    have hL : 0 < syracusePeriod N := syracusePeriod_pos N
    rw [Nat.mod_eq_of_lt (Nat.mod_lt (c - 1) hL)]
    exact ih _

private lemma syracuseRenewalOp_iter_eq_fin (N t : ℕ) (p : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) :
    (syracuseRenewalOp N)^[t] p y =
      ∑ w : Fin t → Fin (syracusePeriod N),
        ∑ x : ZMod (3 ^ N), p x *
          if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = y
          then ∏ i : Fin t, syracuseWeight N ((w i).1 + 1) else 0 := by
  induction t generalizing y with
  | zero =>
    simp only [Function.iterate_zero, id_eq, List.ofFn_zero, foldSyrZMod, List.foldl_nil,
      Finset.univ_unique, mul_ite, mul_zero]
    simp [eq_comm]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hop : syracuseRenewalOp N ((syracuseRenewalOp N)^[t] p) y =
        ∑ z : ZMod (3 ^ N), (syracuseRenewalOp N)^[t] p z *
          ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
            if stepMap N k z = y then syracuseWeight N k else 0 := rfl
    rw [hop]
    simp_rw [ih]
    have hIcc : ∀ z : ZMod (3 ^ N),
        (∑ k ∈ Finset.Icc 1 (syracusePeriod N),
          if stepMap N k z = y then syracuseWeight N k else 0) =
        ∑ a : Fin (syracusePeriod N),
          if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0 := by
      intro z
      rw [← Finset.sum_coe_sort (Finset.Icc 1 (syracusePeriod N))]
      let e : Fin (syracusePeriod N) ≃ Finset.Icc 1 (syracusePeriod N) :=
        { toFun := fun a => ⟨a.1 + 1, Finset.mem_Icc.mpr ⟨by omega, a.isLt⟩⟩
          invFun := fun k => ⟨k.1 - 1, by have hk := Finset.mem_Icc.mp k.2; omega⟩
          left_inv := fun a => by ext; simp
          right_inv := fun k => by ext; have hk := Finset.mem_Icc.mp k.2; simp; omega }
      exact (Fintype.sum_equiv e
        (fun a => if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0)
        (fun k => if stepMap N k.1 z = y then syracuseWeight N k.1 else 0) (fun _ => rfl)).symm
    simp_rw [hIcc]
    let hsnoc : (Fin (t + 1) → Fin (syracusePeriod N)) ≃
        (Fin t → Fin (syracusePeriod N)) × Fin (syracusePeriod N) :=
      { toFun := fun w => (fun i => w (Fin.castSucc i), w (Fin.last t))
        invFun := fun p => Fin.snoc (α := fun _ => Fin (syracusePeriod N)) p.1 p.2
        left_inv := fun w => by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro j; simp [Fin.snoc_castSucc]
        right_inv := fun p => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    rw [Fintype.sum_equiv hsnoc
      (fun (w : Fin (t + 1) → Fin (syracusePeriod N)) =>
        ∑ x : ZMod (3 ^ N), p x *
          if foldSyrZMod N (List.ofFn fun i : Fin (t + 1) => (w i).1 + 1) x = y
          then ∏ i : Fin (t + 1), syracuseWeight N ((w i).1 + 1) else 0)
      (fun (wa : (Fin t → Fin (syracusePeriod N)) × Fin (syracusePeriod N)) =>
        ∑ x : ZMod (3 ^ N), p x *
          if foldSyrZMod N (List.ofFn fun i : Fin (t + 1) =>
              (Fin.snoc (α := fun _ => Fin (syracusePeriod N)) wa.1 wa.2 i).1 + 1) x = y
          then ∏ i : Fin (t + 1), syracuseWeight N
              ((Fin.snoc (α := fun _ => Fin (syracusePeriod N)) wa.1 wa.2 i).1 + 1) else 0)
      (fun w => by
        have hsn : Fin.snoc (α := fun _ => Fin (syracusePeriod N)) (hsnoc w).1 (hsnoc w).2 = w := by
          ext i; refine Fin.lastCases ?_ ?_ i
          · simp [hsnoc, Fin.snoc_last]
          · intro j; simp [hsnoc, Fin.snoc_castSucc]
        rw [hsn])]
    rw [Fintype.sum_prod_type]
    have hfold_snoc : ∀ (w : Fin t → Fin (syracusePeriod N)) (a : Fin (syracusePeriod N)) (x : ZMod (3 ^ N)),
        foldSyrZMod N (List.ofFn fun i : Fin (t + 1) =>
            (Fin.snoc (α := fun _ => Fin (syracusePeriod N)) w a i).1 + 1) x =
          stepMap N (a.1 + 1) (foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x) := by
      intro w a x
      have hlist : (List.ofFn fun i : Fin (t + 1) =>
            (Fin.snoc (α := fun _ => Fin (syracusePeriod N)) w a i).1 + 1) =
          (List.ofFn fun i : Fin t => (w i).1 + 1) ++ [a.1 + 1] := by
        rw [List.ofFn_succ']
        have hcomp : (fun i : Fin t =>
            (Fin.snoc (α := fun _ => Fin (syracusePeriod N)) w a (Fin.castSucc i)).1 + 1) =
            (fun i : Fin t => (w i).1 + 1) := by
          ext i; simp [Fin.snoc_castSucc]
        have hlast : (Fin.snoc (α := fun _ => Fin (syracusePeriod N)) w a (Fin.last t)).1 + 1 =
            a.1 + 1 := by simp [Fin.snoc_last]
        rw [hcomp, hlast, List.concat_eq_append]
      have hL : 0 < syracusePeriod N := syracusePeriod_pos N
      unfold foldSyrZMod
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel,
        Nat.mod_eq_of_lt a.isLt]
    have hprod_snoc : ∀ (w : Fin t → Fin (syracusePeriod N)) (a : Fin (syracusePeriod N)),
        (∏ i : Fin (t + 1), syracuseWeight N
            ((Fin.snoc (α := fun _ => Fin (syracusePeriod N)) w a i).1 + 1)) =
          (∏ i : Fin t, syracuseWeight N ((w i).1 + 1)) * syracuseWeight N (a.1 + 1) := by
      intro w a
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hfold_snoc, hprod_snoc]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hinner_swap : (∑ x : ZMod (3 ^ N), ∑ z : ZMod (3 ^ N), ∑ a : Fin (syracusePeriod N),
        (p x * if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = z
            then ∏ i : Fin t, syracuseWeight N ((w i).1 + 1) else 0) *
          if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0) =
        ∑ a : Fin (syracusePeriod N), ∑ x : ZMod (3 ^ N), ∑ z : ZMod (3 ^ N),
        (p x * if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = z
            then ∏ i : Fin t, syracuseWeight N ((w i).1 + 1) else 0) *
          if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0 := by
      have h1 : ∀ x : ZMod (3 ^ N),
          (∑ z : ZMod (3 ^ N), ∑ a : Fin (syracusePeriod N),
            (p x * if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = z
                then ∏ i : Fin t, syracuseWeight N ((w i).1 + 1) else 0) *
              if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0) =
          ∑ a : Fin (syracusePeriod N), ∑ z : ZMod (3 ^ N),
            (p x * if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = z
                then ∏ i : Fin t, syracuseWeight N ((w i).1 + 1) else 0) *
              if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0 :=
        fun x => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [Finset.sum_comm, hinner_swap]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    have hterm : ∀ z : ZMod (3 ^ N),
        p x * (if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = z
            then ∏ i : Fin t, syracuseWeight N ((w i).1 + 1) else 0) *
          (if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0) =
        if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = z then
          p x * ((∏ i : Fin t, syracuseWeight N ((w i).1 + 1)) *
            if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0)
        else 0 := by
      intro z
      split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring

private lemma syracuseWeight_ge_geom_prefix (N c M : ℕ) (_hc : 1 ≤ c) (hcL : c ≤ syracusePeriod N) :
    ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ (c + j * syracusePeriod N) ≤ syracuseWeight N c := by
  set L := syracusePeriod N
  have hL : 1 ≤ L := syracusePeriod_pos N
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
    have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL
    linarith
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ L - 1 := by linarith
  have hgeom : (∑ j ∈ Finset.range (M + 1), ((1 / 2 : ℝ) ^ L) ^ j) * ((2 : ℝ) ^ L - 1) =
      (2 : ℝ) ^ L * (1 - ((1 / 2 : ℝ) ^ L) ^ (M + 1)) := by
    have hne : (1 / 2 : ℝ) ^ L ≠ 1 := by
      have hlt : (1 / 2 : ℝ) ^ L < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
      linarith
    rw [geom_sum_eq hne]
    have h2L_ne : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hpow_inv : (1 / 2 : ℝ) ^ L = 1 / (2 : ℝ) ^ L := by rw [one_div, inv_pow, one_div]
    rw [hpow_inv]
    field_simp [h2L_ne, show (1 - (2 : ℝ) ^ L) ≠ 0 by linarith]
    ring
  have hgeom_le : (∑ j ∈ Finset.range (M + 1), ((1 / 2 : ℝ) ^ L) ^ j) * ((2 : ℝ) ^ L - 1) ≤
      (2 : ℝ) ^ L := by
    rw [hgeom]
    have hnn : 0 ≤ ((1 / 2 : ℝ) ^ L) ^ (M + 1) := by positivity
    nlinarith
  have hsum_le : ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ (c + j * L) ≤
      (1 / 2 : ℝ) ^ c * ((2 : ℝ) ^ L / ((2 : ℝ) ^ L - 1)) := by
    have hfac : ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ (c + j * L) =
        (1 / 2 : ℝ) ^ c * ∑ j ∈ Finset.range (M + 1), ((1 / 2 : ℝ) ^ L) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, mul_comm j L, pow_mul]
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (le_div_iff₀ hden_pos).mpr hgeom_le
  refine hsum_le.trans_eq ?_
  unfold syracuseWeight
  have hc_sub : (2 : ℝ) ^ L * (1 / 2 : ℝ) ^ c = (2 : ℝ) ^ (L - c) := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity : (2 : ℝ) ^ c ≠ 0),
      ← pow_add, Nat.sub_add_cancel hcL]
  calc (1 / 2 : ℝ) ^ c * ((2 : ℝ) ^ L / ((2 : ℝ) ^ L - 1))
      = ((2 : ℝ) ^ L * (1 / 2 : ℝ) ^ c) / ((2 : ℝ) ^ L - 1) := by ring
    _ = (2 : ℝ) ^ (L - c) / ((2 : ℝ) ^ L - 1) := by rw [hc_sub]

private lemma stationarySyracuseMeasure_ge_posTuplesLe (N M : ℕ) (_hN : 1 ≤ N)
    (y : ZMod (3 ^ N)) :
    (∑ ks ∈ posTuplesLe N M, if foldSyrZMod N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0) ≤
      stationarySyracuseMeasure N y := by
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  unfold stationarySyracuseMeasure
  rw [syracuseRenewalOp_iter_eq_fin]
  have hdelta : ∀ (w : Fin N → Fin (syracusePeriod N)),
      (∑ x : ZMod (3 ^ N), (if x = 0 then (1 : ℝ) else 0) *
        if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = y
        then ∏ i : Fin N, syracuseWeight N ((w i).1 + 1) else 0) =
      if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) 0 = y
      then ∏ i : Fin N, syracuseWeight N ((w i).1 + 1) else 0 := by
    intro w
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx; simp [hx]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  simp_rw [hdelta]
  set L := syracusePeriod N
  have hL : 1 ≤ L := syracusePeriod_pos N
  have hprod_ge : ∀ w : Fin N → Fin L,
      (∑ j : Fin N → Fin (M + 1), (1 / 2 : ℝ) ^ (∑ i : Fin N, ((w i).1 + 1 + (j i).1 * L))) ≤
        ∏ i : Fin N, syracuseWeight N ((w i).1 + 1) := by
    intro w
    have hprod_sum : (∑ j : Fin N → Fin (M + 1), (1 / 2 : ℝ) ^ (∑ i : Fin N, ((w i).1 + 1 + (j i).1 * L))) =
        ∏ i : Fin N, ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ ((w i).1 + 1 + j * L) := by
      have h1 : ∀ j : Fin N → Fin (M + 1),
          (1 / 2 : ℝ) ^ (∑ i : Fin N, ((w i).1 + 1 + (j i).1 * L)) =
          ∏ i : Fin N, (1 / 2 : ℝ) ^ ((w i).1 + 1 + (j i).1 * L) := by
        intro j
        have hpow_fin : ∀ s : Finset (Fin N),
            (1 / 2 : ℝ) ^ (∑ i ∈ s, ((w i).1 + 1 + (j i).1 * L)) =
            ∏ i ∈ s, (1 / 2 : ℝ) ^ ((w i).1 + 1 + (j i).1 * L) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]
        exact hpow_fin Finset.univ
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun i (j : Fin (M + 1)) => (1 / 2 : ℝ) ^ ((w i).1 + 1 + j.1 * L))]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ ((w i).1 + 1 + j * L)) (M + 1)
    rw [hprod_sum]
    have hprod_ind : ∀ s : Finset (Fin N),
        (∏ i ∈ s, ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ ((w i).1 + 1 + j * L)) ≤
          ∏ i ∈ s, syracuseWeight N ((w i).1 + 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (syracuseWeight_ge_geom_prefix N ((w a).1 + 1) M (by omega) (w a).isLt)
          ih (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity)
          (syracuseWeight_nonneg N ((w a).1 + 1))
    exact hprod_ind Finset.univ
  have hsum_le : (∑ w : Fin N → Fin L,
        if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) 0 = y
        then ∑ j : Fin N → Fin (M + 1), (1 / 2 : ℝ) ^ (∑ i : Fin N, ((w i).1 + 1 + (j i).1 * L))
        else 0) ≤
      ∑ w : Fin N → Fin L,
        if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) 0 = y
        then ∏ i : Fin N, syracuseWeight N ((w i).1 + 1) else 0 := by
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact hprod_ge w
    · exact le_rfl
  refine le_trans ?_ hsum_le
  let g : (Fin N → Fin L) × (Fin N → Fin (M + 1)) → List ℕ := fun p =>
    List.ofFn fun i : Fin N => (p.1 i).1 + 1 + (p.2 i).1 * L
  have hg_inj : Function.Injective g := by
    intro ⟨w₁, j₁⟩ ⟨w₂, j₂⟩ heq
    have hget : ∀ i : Fin N, (w₁ i).1 + 1 + (j₁ i).1 * L = (w₂ i).1 + 1 + (j₂ i).1 * L := by
      intro i
      have hi := congrArg (fun l : List ℕ => l[i.1]?) heq
      simpa [g] using hi
    have hw : w₁ = w₂ := by
      ext i
      have hi := hget i
      have hmod : ((w₁ i).1 + (j₁ i).1 * L) % L = ((w₂ i).1 + (j₂ i).1 * L) % L := by
        congr 1; omega
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (w₁ i).isLt, Nat.mod_eq_of_lt (w₂ i).isLt] at hmod
      exact hmod
    have hj : j₁ = j₂ := by
      ext i
      have hi := hget i
      have hw_i : (w₁ i).1 = (w₂ i).1 := congrArg (fun f : Fin N → Fin L => (f i).1) hw
      have hmul : (j₁ i).1 * L = (j₂ i).1 * L := by omega
      exact Nat.mul_right_cancel hL hmul
    exact Prod.ext hw hj
  have hg_fold : ∀ p : (Fin N → Fin L) × (Fin N → Fin (M + 1)),
      foldSyrZMod N (g p) 0 = foldSyrZMod N (List.ofFn fun i => (p.1 i).1 + 1) 0 := by
    intro ⟨w, j⟩
    rw [← foldSyrZMod_modPeriod N (g (w, j)) 0]
    congr 1
    dsimp [g]
    rw [List.map_ofFn]
    congr 1
    ext i
    simp only [Function.comp_apply]
    have hmod : ((w i).1 + 1 + (j i).1 * L - 1) % L + 1 = (w i).1 + 1 := by
      rw [show (w i).1 + 1 + (j i).1 * L - 1 = (w i).1 + (j i).1 * L by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (w i).isLt]
    exact hmod
  have hg_sum : ∀ p : (Fin N → Fin L) × (Fin N → Fin (M + 1)),
      (g p).sum = ∑ i : Fin N, ((p.1 i).1 + 1 + (p.2 i).1 * L) := by
    intro ⟨w, j⟩
    dsimp [g]
    rw [List.sum_ofFn]
  have hsub_img : posTuplesLe N M ⊆ (Finset.univ : Finset ((Fin N → Fin L) × (Fin N → Fin (M + 1)))).image g := by
    intro ks hks
    rw [posTuplesLe_mem_iff] at hks
    obtain ⟨hlen, hpos, hsum⟩ := hks
    have hlt_M1 : ∀ i : Fin N, (ks[i.1]'(by omega) - 1) / L < M + 1 := by
      intro i
      have hle_sum : ks[i.1]'(by omega) ≤ ks.sum :=
        List.le_sum_of_mem (List.getElem_mem (by omega))
      have h1 : ks[i.1]'(by omega) - 1 < M + 1 := by omega
      exact lt_of_le_of_lt (Nat.div_le_self _ _) h1
    let w : Fin N → Fin L := fun i => ⟨(ks[i.1]'(by omega) - 1) % L, Nat.mod_lt _ hL⟩
    let j : Fin N → Fin (M + 1) := fun i => ⟨(ks[i.1]'(by omega) - 1) / L, hlt_M1 i⟩
    refine Finset.mem_image.mpr ⟨(w, j), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem
    · simp [g, hlen]
    · intro i hi1 hi2
      dsimp only [g, w, j]
      rw [List.getElem_ofFn]
      have hk_pos : 1 ≤ ks[i] := hpos _ (List.getElem_mem hi2)
      have hdm := Nat.div_add_mod (ks[i] - 1) L
      have hmc : (ks[i] - 1) / L * L = L * ((ks[i] - 1) / L) := mul_comm _ _
      change (ks[i] - 1) % L + 1 + (ks[i] - 1) / L * L = ks[i]
      rw [hmc]
      omega
  calc (∑ ks ∈ posTuplesLe N M, if foldSyrZMod N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0)
      ≤ ∑ ks ∈ (Finset.univ : Finset ((Fin N → Fin L) × (Fin N → Fin (M + 1)))).image g,
          if foldSyrZMod N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun ks _ _ => ?_
        split_ifs <;> positivity
    _ = ∑ p : (Fin N → Fin L) × (Fin N → Fin (M + 1)),
          if foldSyrZMod N (g p) 0 = y then (1 / 2 : ℝ) ^ (g p).sum else 0 := by
        rw [Finset.sum_image (fun a _ b _ hab => hg_inj hab)]
    _ = ∑ w : Fin N → Fin L, ∑ j : Fin N → Fin (M + 1),
          if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) 0 = y
          then (1 / 2 : ℝ) ^ (∑ i : Fin N, ((w i).1 + 1 + (j i).1 * L)) else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hg_fold (w, j), hg_sum (w, j)]
    _ = ∑ w : Fin N → Fin L,
          if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) 0 = y
          then ∑ j : Fin N → Fin (M + 1), (1 / 2 : ℝ) ^ (∑ i : Fin N, ((w i).1 + 1 + (j i).1 * L))
          else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs with hw
        · rfl
        · simp

private lemma shellSyrDist_ge_posTuplesLe (N k : ℕ) (hN : 1 ≤ N) (_hk4 : 4 ≤ k) (_h2N : 2 * N ≤ k)
    (y : ZMod (3 ^ N)) :
    (∑ ks ∈ posTuplesLe N (k / 2), if foldSyrZMod N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0) ≤
      shellSyrDist N k y := by
  have hk2 : 2 ≤ k := by omega
  let M := k / 2
  let T := (posTuplesLe N M).filter (fun ks => foldSyrZMod N ks 0 = y)
  let hits : List ℕ → Finset ℕ := fun ks =>
    (oddDyadicShell k).filter (fun x => syrHalvingTuple N x = ks)
  have hsub : T.biUnion hits ⊆
      (oddDyadicShell k).filter (fun x => ((Nat.iterate syrOddStep N x : ℕ) : ZMod (3 ^ N)) = y) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨ks, hks, hx_hit⟩ := hx
    rw [Finset.mem_filter, posTuplesLe_mem_iff] at hks
    rw [Finset.mem_filter] at hx_hit
    rw [Finset.mem_filter]
    refine ⟨hx_hit.1, ?_⟩
    have hx_odd := (Finset.mem_filter.mp hx_hit.1)
    have hx_ico := Finset.mem_Ico.mp hx_odd.1
    have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx_ico.1
    rw [syrOddStep_iter_eq_foldSyrZMod N hN N x hx_pos hx_odd.2, hx_hit.2,
      foldSyrZMod_eq_zero_seed N ks hks.1.1 (x : ZMod (3 ^ N)), hks.2]
  have hdisj : (T : Set (List ℕ)).PairwiseDisjoint hits := by
    intro ks₁ _ ks₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [hits, Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hcard_le : ∑ ks ∈ T, (hits ks).card ≤
      ((oddDyadicShell k).filter (fun x => ((Nat.iterate syrOddStep N x : ℕ) : ZMod (3 ^ N)) = y)).card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hcard_pos : (0 : ℝ) < ((oddDyadicShell k).card : ℝ) := by
    rw [oddDyadicShell_card hk2]; positivity
  have hdiv_le : (∑ ks ∈ T, ((hits ks).card : ℝ) / ((oddDyadicShell k).card : ℝ)) ≤
      shellSyrDist N k y := by
    unfold shellSyrDist
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    exact_mod_cast hcard_le
  have hterm_eq : ∀ ks ∈ T, ((hits ks).card : ℝ) / ((oddDyadicShell k).card : ℝ) =
      (1 / 2 : ℝ) ^ ks.sum := by
    intro ks hks
    rw [Finset.mem_filter, posTuplesLe_mem_iff] at hks
    have hK_le : ks.sum ≤ k - 2 := by omega
    have hdisc := dyadic_shell_halving_tuple_uniform_discrepancy k hk2 ks hks.1.2.1 hK_le
    have hhit_eq : (oddDyadicShell k).filter (fun x => syrHalvingTuple ks.length x = ks) = hits ks := by
      congr 1
      ext x
      rw [hks.1.1]
    have hrat := hdisc.2.2.1
    rw [hhit_eq] at hrat
    rw [hrat, ← Real.rpow_natCast (1 / 2 : ℝ) ks.sum, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  rw [← Finset.sum_filter (p := fun ks => foldSyrZMod N ks 0 = y)
    (f := fun ks => (1 / 2 : ℝ) ^ ks.sum)]
  calc (∑ ks ∈ T, (1 / 2 : ℝ) ^ ks.sum)
      = ∑ ks ∈ T, ((hits ks).card : ℝ) / ((oddDyadicShell k).card : ℝ) :=
        Finset.sum_congr rfl (fun ks hks => (hterm_eq ks hks).symm)
    _ ≤ shellSyrDist N k y := hdiv_le

/-- **Declaration 9 (`pre_exhaustion_dyadic_shell_exponential_renewal_convergence`):**
Pre-exhaustion `ℓ₁` convergence of the exact `N`-step deterministic Syracuse shell distribution
on `[2^(k-1), 2^k)` to `stationarySyracuseMeasure N`: for all `1 ≤ N` and `2 ≤ k`,
`∑ y, |shellSyrDist N k y - stationarySyracuseMeasure N y| ≤ 4 * (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2)`. -/
theorem pre_exhaustion_dyadic_shell_exponential_renewal_convergence (N : ℕ) (hN : 1 ≤ N) :
    ∀ k : ℕ, 2 ≤ k →
      ∑ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y| ≤
        4 * (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  intro k hk
  have hp := shellSyrDist_prob N k hk
  have hpi := stationarySyracuseMeasure_prob N
  have htriv : ∑ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y| ≤ 2 := by
    calc ∑ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y|
        ≤ ∑ y : ZMod (3 ^ N), (shellSyrDist N k y + stationarySyracuseMeasure N y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp.1 y), abs_of_nonneg (hpi.1 y)])
      _ = (∑ y, shellSyrDist N k y) + (∑ y, stationarySyracuseMeasure N y) := Finset.sum_add_distrib
      _ = 2 := by rw [hp.2, hpi.2]; norm_num
  by_cases hpre : 4 ≤ k ∧ 2 * N ≤ k
  · obtain ⟨hk4, h2N⟩ := hpre
    let M := k / 2
    let q : ZMod (3 ^ N) → ℝ := fun y =>
      ∑ ks ∈ posTuplesLe N M, if foldSyrZMod N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0
    have hq_p : ∀ y, q y ≤ shellSyrDist N k y := shellSyrDist_ge_posTuplesLe N k hN hk4 h2N
    have hq_pi : ∀ y, q y ≤ stationarySyracuseMeasure N y :=
      stationarySyracuseMeasure_ge_posTuplesLe N M hN
    have hq_sum : ∑ y : ZMod (3 ^ N), q y =
        ∑ ks ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ ks.sum := by
      unfold q
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ks _ => ?_
      simp [eq_comm]
    have hl1_le : ∑ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y| ≤
        2 * (1 - ∑ ks ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ ks.sum) := by
      have hpt : ∀ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y| ≤
          (shellSyrDist N k y - q y) + (stationarySyracuseMeasure N y - q y) := by
        intro y
        have h1 := hq_p y
        have h2 := hq_pi y
        rw [abs_le]
        constructor <;> linarith
      calc ∑ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y|
          ≤ ∑ y : ZMod (3 ^ N), ((shellSyrDist N k y - q y) + (stationarySyracuseMeasure N y - q y)) :=
            Finset.sum_le_sum fun y _ => hpt y
        _ = (∑ y, shellSyrDist N k y - ∑ y, q y) + (∑ y, stationarySyracuseMeasure N y - ∑ y, q y) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = 2 * (1 - ∑ ks ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ ks.sum) := by
            rw [hp.2, hpi.2, hq_sum]; ring
    rw [posTuplesLe_sum_weight] at hl1_le
    have hM_ge1 : 1 ≤ M := by dsimp [M]; omega
    have hM_le_k : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_le_self k 2
    have hN_le_k : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
    have hbinom_le : ∑ j ∈ Finset.range N, (Nat.choose M j : ℝ) ≤ (k : ℝ) ^ N := by
      have hterm : ∀ j ∈ Finset.range N, (Nat.choose M j : ℝ) ≤ (k : ℝ) ^ (N - 1) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hch : (Nat.choose M j : ℝ) ≤ (M : ℝ) ^ j := by exact_mod_cast choose_le_pow_nat M j
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
        have hp1 : (M : ℝ) ^ j ≤ (M : ℝ) ^ (N - 1) := pow_le_pow_right₀ hM1 (by omega)
        have hp2 : (M : ℝ) ^ (N - 1) ≤ (k : ℝ) ^ (N - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_k _
        exact hch.trans (hp1.trans hp2)
      have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
      rw [Finset.card_range, nsmul_eq_mul] at hsum
      refine hsum.trans ?_
      have h1 : (N : ℝ) * (k : ℝ) ^ (N - 1) ≤ (k : ℝ) * (k : ℝ) ^ (N - 1) :=
        mul_le_mul_of_nonneg_right hN_le_k (by positivity)
      rwa [← pow_succ', show N - 1 + 1 = N by omega] at h1
    have hhalf_le : (1 / 2 : ℝ) ^ M ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast 2 M, ← Real.rpow_neg (by norm_num)]
      have h2_eq : (2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) = (2 : ℝ) ^ (1 - (k : ℝ) / 2) := by
        calc (2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2)
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (1 + -(k : ℝ) / 2) := (Real.rpow_add (by norm_num) 1 (-(k : ℝ) / 2)).symm
          _ = (2 : ℝ) ^ (1 - (k : ℝ) / 2) := by congr 1; ring
      rw [h2_eq]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hk_div : (k : ℝ) / 2 ≤ (M : ℝ) + 1 := by
        have hdm : k ≤ 2 * M + 1 := by dsimp [M]; omega
        have hdmR : (k : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast hdm
        linarith
      linarith
    calc ∑ y : ZMod (3 ^ N), |shellSyrDist N k y - stationarySyracuseMeasure N y|
        ≤ 2 * ((1 / 2 : ℝ) ^ M * ∑ j ∈ Finset.range N, (Nat.choose M j : ℝ)) := hl1_le
      _ ≤ 2 * ((2 * (2 : ℝ) ^ (-(k : ℝ) / 2)) * (k : ℝ) ^ N) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hhalf_le hbinom_le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = 4 * (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) := by ring
  · have hcases : k < 4 ∨ k < 2 * N := by omega
    have hge_half : (1 / 2 : ℝ) ≤ (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      rcases hcases with hk4 | hk2N
      · have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hk_le4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk4.le
        have hkN : (2 : ℝ) ≤ (k : ℝ) ^ N := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
            _ ≤ (k : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) hk_ge2 N
        have h2neg : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          linarith
        nlinarith
      · have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h2N_ge : (2 : ℝ) ^ (-(k : ℝ) / 2) ≥ (2 : ℝ) ^ (-(N : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hk2N_R : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk2N.le
          linarith
        have hkN_ge : (2 : ℝ) ^ (N : ℝ) ≤ (k : ℝ) ^ N := by
          rw [Real.rpow_natCast]
          exact pow_le_pow_left₀ (by norm_num) hk_ge2 N
        have hprod1 : (1 : ℝ) ≤ (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          calc (1 : ℝ) = (2 : ℝ) ^ (N : ℝ) * (2 : ℝ) ^ (-(N : ℝ)) := by
                rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
            _ ≤ (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) :=
                mul_le_mul hkN_ge h2N_ge (by positivity) (by positivity)
        linarith
    linarith

/-- **Declaration 10 (`absorbing_fixed_point_one_bias_barrier`):**
Certifies:
(a) `syrOddStep 1 = 1`;
(b) `stationarySyracuseMeasure N 1 ≤ 1 / 3 < 1` for every `1 ≤ N`;
(c) whenever `∑ y, p y = 1` and `α ≤ p 1`, `2 * (α - stationarySyracuseMeasure N 1) ≤ ∑ y, |p y - stationarySyracuseMeasure N y|`. -/
theorem absorbing_fixed_point_one_bias_barrier (N : ℕ) (hN : 1 ≤ N) :
    syrOddStep 1 = 1 ∧
      stationarySyracuseMeasure N 1 < 1 ∧
      (∀ (p : ZMod (3 ^ N) → ℝ) (α : ℝ), ∑ y, p y = 1 → α ≤ p 1 →
        2 * (α - stationarySyracuseMeasure N 1) ≤
          ∑ y : ZMod (3 ^ N), |p y - stationarySyracuseMeasure N y|) := by
  have hpi := stationarySyracuseMeasure_prob N
  have hm := marginal3_stationary_vals hN
  let φ := ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1))
  let F₂ : Finset (ZMod (3 ^ N)) := Finset.univ.filter (fun y => φ y = 2)
  have h1_not_F2 : (1 : ZMod (3 ^ N)) ∉ F₂ := by
    simp only [F₂, Finset.mem_filter, Finset.mem_univ, true_and, map_one]
    decide
  have hF2_sum : ∑ y ∈ F₂, stationarySyracuseMeasure N y = 2 / 3 := by
    have heq : ∑ y ∈ F₂, stationarySyracuseMeasure N y =
        marginal3 N 1 hN (stationarySyracuseMeasure N) 2 := by
      unfold marginal3
      rw [← Finset.sum_filter]
    exact heq.trans hm.2.2
  have hsub_sum : stationarySyracuseMeasure N 1 + ∑ y ∈ F₂, stationarySyracuseMeasure N y ≤
      ∑ y : ZMod (3 ^ N), stationarySyracuseMeasure N y := by
    have hdisj : Disjoint {(1 : ZMod (3 ^ N))} F₂ := by simpa using h1_not_F2
    calc stationarySyracuseMeasure N 1 + ∑ y ∈ F₂, stationarySyracuseMeasure N y
        = ∑ y ∈ insert (1 : ZMod (3 ^ N)) F₂, stationarySyracuseMeasure N y := by
          rw [Finset.sum_insert h1_not_F2]
      _ ≤ ∑ y : ZMod (3 ^ N), stationarySyracuseMeasure N y :=
          Finset.sum_le_univ_sum_of_nonneg hpi.1
  have hpi1_lt : stationarySyracuseMeasure N 1 < 1 := by linarith [hpi.2]
  refine ⟨syrOddStep_one, hpi1_lt, fun p α hpsum hα => ?_⟩
  have hsplit : ∑ y : ZMod (3 ^ N), |p y - stationarySyracuseMeasure N y| =
      |p 1 - stationarySyracuseMeasure N 1| +
        ∑ y ∈ Finset.univ.erase (1 : ZMod (3 ^ N)), |p y - stationarySyracuseMeasure N y| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod (3 ^ N)))]
  have h1_ge : p 1 - stationarySyracuseMeasure N 1 ≤ |p 1 - stationarySyracuseMeasure N 1| :=
    le_abs_self _
  have hrest_ge : (∑ y ∈ Finset.univ.erase (1 : ZMod (3 ^ N)), (stationarySyracuseMeasure N y - p y)) ≤
      ∑ y ∈ Finset.univ.erase (1 : ZMod (3 ^ N)), |p y - stationarySyracuseMeasure N y| := by
    refine Finset.sum_le_sum fun y _ => ?_
    rw [abs_sub_comm (p y) (stationarySyracuseMeasure N y)]
    exact le_abs_self _
  have hrest_eq : ∑ y ∈ Finset.univ.erase (1 : ZMod (3 ^ N)), (stationarySyracuseMeasure N y - p y) =
      p 1 - stationarySyracuseMeasure N 1 := by
    rw [Finset.sum_sub_distrib]
    have hpi_e := Finset.add_sum_erase Finset.univ (stationarySyracuseMeasure N) (Finset.mem_univ (1 : ZMod (3 ^ N)))
    have hp_e := Finset.add_sum_erase Finset.univ p (Finset.mem_univ (1 : ZMod (3 ^ N)))
    linarith [hpi.2, hpsum]
  linarith

/-! ## 4. Stopped Geometric Continuation & Lock B Post-Exhaustion Dichotomy -/

/-- Absorbed mass distribution on `ZMod (3^N)` evolving via `syracuseRenewalOp N` once `x_s = 1`. -/
noncomputable def stoppedAbsorbedMass (N : ℕ) (Ω : Finset ℕ) (w : ℕ → ℝ) :
    ℕ → ZMod (3 ^ N) → ℝ
  | 0, y => ∑ x ∈ Ω, if Nat.iterate syrOddStep 0 x = 1 then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0
  | s + 1, y => syracuseRenewalOp N (stoppedAbsorbedMass N Ω w s) y +
      ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep s x ∧ Nat.iterate syrOddStep (s + 1) x = 1
        then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0

/-- Stopped geometric continuation avoiding `1 → 1`: active (`1 < x_s`) orbits follow `syrOddStep`,
while absorbed orbits evolve by `syracuseRenewalOp N`. -/
noncomputable def stoppedCoupledDist (N : ℕ) (Ω : Finset ℕ) (w : ℕ → ℝ) (s : ℕ)
    (y : ZMod (3 ^ N)) : ℝ :=
  (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep s x ∧
      ((Nat.iterate syrOddStep s x : ℕ) : ZMod (3 ^ N)) = y
      then w x else 0) +
    stoppedAbsorbedMass N Ω w s y

private lemma syrOddStep_iter_one_of_eq_one {x s t : ℕ} (h : Nat.iterate syrOddStep s x = 1) :
    Nat.iterate syrOddStep (s + t) x = 1 := by
  induction t with
  | zero => exact h
  | succ t ih => rw [← add_assoc, Function.iterate_succ_apply', ih, syrOddStep_one]

private lemma syrOddStep_iter_pos {x s : ℕ} (hx : 1 ≤ x) : 1 ≤ Nat.iterate syrOddStep s x := by
  induction s with
  | zero => exact hx
  | succ s ih => rw [Function.iterate_succ_apply']; exact syrOddStep_pos ih

private lemma stoppedAbsorbedMass_nonneg (N : ℕ) (Ω : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ x ∈ Ω, 0 ≤ w x) : ∀ s y, 0 ≤ stoppedAbsorbedMass N Ω w s y
  | 0, y => Finset.sum_nonneg fun x hx => by
      split_ifs
      · exact hw x hx
      · exact le_rfl
      · exact le_rfl
  | s + 1, y => by
    refine add_nonneg (syracuseRenewalOp_nonneg N _ (stoppedAbsorbedMass_nonneg N Ω w hw s) y) ?_
    exact Finset.sum_nonneg fun x hx => by
      split_ifs
      · exact hw x hx
      · exact le_rfl
      · exact le_rfl

/-- **Declaration 11 (`stopped_syracuse_carry_regeneration_coupling`):**
Stopped geometric continuation `stoppedCoupledDist` avoiding `1 → 1`:
(a) preserves the probability simplex (`0 ≤ p` and `∑ y, p y = 1`) for every step `s`;
(b) agrees identically with the deterministic `syrOddStep` distribution on active (`1 < x_s`) orbits;
(c) once all trajectories are absorbed at step `s`, evolves purely by `syracuseRenewalOp N` and
    equals `stationarySyracuseMeasure N` identically after `N` further steps (`1 ≤ N`). -/
theorem stopped_syracuse_carry_regeneration_coupling (N : ℕ) (hN : 1 ≤ N)
    (Ω : Finset ℕ) (hΩ : ∀ x ∈ Ω, 1 ≤ x)
    (w : ℕ → ℝ) (hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (hw_sum : ∑ x ∈ Ω, w x = 1) :
    (∀ s y, 0 ≤ stoppedCoupledDist N Ω w s y) ∧
    (∀ s, ∑ y : ZMod (3 ^ N), stoppedCoupledDist N Ω w s y = 1) ∧
    (∀ s, (∀ x ∈ Ω, 1 < Nat.iterate syrOddStep s x) →
      ∀ y, stoppedCoupledDist N Ω w s y =
        ∑ x ∈ Ω, if ((Nat.iterate syrOddStep s x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) ∧
    (∀ s, (∀ x ∈ Ω, Nat.iterate syrOddStep s x = 1) →
      (∀ t, stoppedCoupledDist N Ω w (s + t) =
        (syracuseRenewalOp N)^[t] (stoppedCoupledDist N Ω w s)) ∧
      stoppedCoupledDist N Ω w (s + N) = stationarySyracuseMeasure N) := by
  have hnn : ∀ s y, 0 ≤ stoppedCoupledDist N Ω w s y := by
    intro s y
    refine add_nonneg ?_ (stoppedAbsorbedMass_nonneg N Ω w hw_nn s y)
    exact Finset.sum_nonneg fun x hx => by
      split_ifs
      · exact hw_nn x hx
      · exact le_rfl
  have hsum : ∀ s, ∑ y : ZMod (3 ^ N), stoppedCoupledDist N Ω w s y = 1 := by
    intro s
    have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
    have hsplit_sum : ∀ t, ∑ y : ZMod (3 ^ N), stoppedCoupledDist N Ω w t y =
        (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x then w x else 0) +
          ∑ y : ZMod (3 ^ N), stoppedAbsorbedMass N Ω w t y := by
      intro t
      unfold stoppedCoupledDist
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : 1 < Nat.iterate syrOddStep t x
      · simp [h1, eq_comm]
      · simp [h1]
    have habs_sum : ∀ t, ∑ y : ZMod (3 ^ N), stoppedAbsorbedMass N Ω w t y =
        ∑ x ∈ Ω, if Nat.iterate syrOddStep t x = 1 then w x else 0 := by
      intro t
      induction t with
      | zero =>
        unfold stoppedAbsorbedMass
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h1 : Nat.iterate syrOddStep 0 x = 1
        · simp only [h1, ↓reduceIte]
          simp [eq_comm]
        · simp only [h1, ↓reduceIte, Finset.sum_const_zero]
      | succ t ih =>
        have hstep : stoppedAbsorbedMass N Ω w (t + 1) = fun y =>
            syracuseRenewalOp N (stoppedAbsorbedMass N Ω w t) y +
              ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x ∧ Nat.iterate syrOddStep (t + 1) x = 1
                then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0 := by
          funext y; rfl
        rw [hstep, Finset.sum_add_distrib, syracuseRenewalOp_sum_eq, ih, Finset.sum_comm]
        have htail : (∑ x ∈ Ω, ∑ y : ZMod (3 ^ N),
            if 1 < Nat.iterate syrOddStep t x ∧ Nat.iterate syrOddStep (t + 1) x = 1
              then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0) =
            ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x ∧ Nat.iterate syrOddStep (t + 1) x = 1
              then w x else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs
          · simp [eq_comm]
          · simp
        rw [htail, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx_pos := syrOddStep_iter_pos (s := t) (hΩ x hx)
        by_cases ht1 : Nat.iterate syrOddStep t x = 1
        · have ht2 : Nat.iterate syrOddStep (t + 1) x = 1 :=
            syrOddStep_iter_one_of_eq_one (t := 1) ht1
          simp only [ht1, ht2, lt_self_iff_false, false_and, ↓reduceIte, add_zero]
        · have hgt : 1 < Nat.iterate syrOddStep t x := by omega
          by_cases hnext : Nat.iterate syrOddStep (t + 1) x = 1
          · simp only [ht1, hgt, hnext, and_self, ↓reduceIte, zero_add]
          · have hgt2 : 1 < Nat.iterate syrOddStep (t + 1) x := by
              have hx_pos2 := syrOddStep_iter_pos (s := t + 1) (hΩ x hx)
              omega
            simp only [ht1, hgt, hnext, and_false, ↓reduceIte, add_zero]
    rw [hsplit_sum s, habs_sum s, ← Finset.sum_add_distrib]
    calc ∑ x ∈ Ω, ((if 1 < Nat.iterate syrOddStep s x then w x else 0) +
            if Nat.iterate syrOddStep s x = 1 then w x else 0)
        = ∑ x ∈ Ω, w x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx_pos := syrOddStep_iter_pos (s := s) (hΩ x hx)
          by_cases h1 : Nat.iterate syrOddStep s x = 1
          · simp [h1]
          · have hgt : 1 < Nat.iterate syrOddStep s x := by omega
            simp [h1, hgt]
      _ = 1 := hw_sum
  refine ⟨hnn, hsum, ?_, ?_⟩
  · intro s hact y
    have habs_zero : ∀ t ≤ s, stoppedAbsorbedMass N Ω w t y = 0 := by
      intro t
      induction t generalizing y with
      | zero =>
        intro _h0
        unfold stoppedAbsorbedMass
        refine Finset.sum_eq_zero fun x hx => ?_
        have hgt : 1 < Nat.iterate syrOddStep 0 x := by
          by_contra hle
          have hx0 := hΩ x hx
          have hx1 : Nat.iterate syrOddStep 0 x = 1 := by simp at hle ⊢; omega
          have := hact x hx
          have h1s := syrOddStep_iter_one_of_eq_one (t := s) hx1
          simp at h1s; omega
        have hne : Nat.iterate syrOddStep 0 x ≠ 1 := by omega
        simp only [hne, ↓reduceIte]
      | succ t ih =>
        intro hts
        have hstep : stoppedAbsorbedMass N Ω w (t + 1) y =
            syracuseRenewalOp N (stoppedAbsorbedMass N Ω w t) y +
              ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x ∧ Nat.iterate syrOddStep (t + 1) x = 1
                then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0 := rfl
        rw [hstep]
        have hih_all : ∀ z, stoppedAbsorbedMass N Ω w t z = 0 := fun z => ih z (by omega)
        have hop0 : syracuseRenewalOp N (stoppedAbsorbedMass N Ω w t) y = 0 := by
          unfold syracuseRenewalOp
          exact Finset.sum_eq_zero fun x _ => by rw [hih_all x, zero_mul]
        have hsum0 : (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x ∧ Nat.iterate syrOddStep (t + 1) x = 1
              then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hne : Nat.iterate syrOddStep (t + 1) x ≠ 1 := by
            intro h1
            have h1s := syrOddStep_iter_one_of_eq_one (t := s - (t + 1)) h1
            rw [show t + 1 + (s - (t + 1)) = s by omega] at h1s
            have := hact x hx
            omega
          simp only [hne, and_false, ↓reduceIte]
        rw [hop0, hsum0, add_zero]
    unfold stoppedCoupledDist
    rw [habs_zero s le_rfl, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [hact x hx]
  · intro s habs
    have hact_zero : ∀ t, ∀ y,
        (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep (s + t) x ∧
            ((Nat.iterate syrOddStep (s + t) x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) = 0 := by
      intro t y
      refine Finset.sum_eq_zero fun x hx => ?_
      have h1 : Nat.iterate syrOddStep (s + t) x = 1 :=
        syrOddStep_iter_one_of_eq_one (habs x hx)
      simp [h1]
    have hevol : ∀ t, stoppedAbsorbedMass N Ω w (s + t) =
        (syracuseRenewalOp N)^[t] (stoppedAbsorbedMass N Ω w s) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        funext y
        rw [← add_assoc, Function.iterate_succ_apply']
        have hstep : stoppedAbsorbedMass N Ω w (s + t + 1) y =
            syracuseRenewalOp N (stoppedAbsorbedMass N Ω w (s + t)) y +
              ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep (s + t) x ∧
                  Nat.iterate syrOddStep (s + t + 1) x = 1
                then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0 := rfl
        have hzero : (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep (s + t) x ∧
            Nat.iterate syrOddStep (s + t + 1) x = 1
              then (if (1 : ZMod (3 ^ N)) = y then w x else 0) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have h1 : Nat.iterate syrOddStep (s + t) x = 1 :=
            syrOddStep_iter_one_of_eq_one (habs x hx)
          simp [h1]
        rw [hstep, hzero, add_zero, ih]
    have hcoup_eq : ∀ t, stoppedCoupledDist N Ω w (s + t) =
        (syracuseRenewalOp N)^[t] (stoppedCoupledDist N Ω w s) := by
      intro t
      have hs0 : stoppedCoupledDist N Ω w s = stoppedAbsorbedMass N Ω w s := by
        funext y
        unfold stoppedCoupledDist
        have h0 := hact_zero 0 y
        simp only [add_zero] at h0
        rw [h0, zero_add]
      funext y
      change (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep (s + t) x ∧
            ((Nat.iterate syrOddStep (s + t) x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) +
          stoppedAbsorbedMass N Ω w (s + t) y =
        (syracuseRenewalOp N)^[t] (stoppedCoupledDist N Ω w s) y
      rw [hact_zero t y, zero_add, hs0, hevol t]
    refine ⟨hcoup_eq, ?_⟩
    rw [hcoup_eq N]
    exact syracuseRenewalOp_pow_eq_stationary_pi hN _ (hnn s) (hsum s)

/-- **Declaration 12 (`lock_b_post_exhaustion_decay_dichotomy`):**
Post-exhaustion dyadic-shell decay dichotomy:
(a) Active decay `dyadicShellDensity {n | ¬ P n} k ≤ C * 2^(-δ * k)` (`0 < C`, `0 < δ`) yields
    `HasDyadicShellDecay {n | ¬ P n} ∧ HasNatDensityOne P` (and bridges into
    `three_adic_resonance_isolation_to_nat_density_bridge` under power-saving `collisionEnergy`).
(b) Super-dyadic `δ > 1` non-dropping decay `card ≤ C * 2^((1 - δ) * k)` forces `0` shell
    exceptions for all `k ≥ k₀`, `HasNatDensityOne`, and bounded minimal shortcut cycle periods
    `minimalShortcutPeriod n ≤ S_max`. -/
theorem lock_b_post_exhaustion_decay_dichotomy :
    (∀ (P : ℕ → Prop) (C δ : ℝ) (k₁ : ℕ), 0 < C → 0 < δ →
      (∀ k ≥ k₁, dyadicShellDensity {n : ℕ | ¬ P n} k ≤ C * (2 : ℝ) ^ (-δ * (k : ℝ))) →
      HasDyadicShellDecay {n : ℕ | ¬ P n} ∧ HasNatDensityOne P) ∧
    (∀ (C δ : ℝ) (k₁ : ℕ), 0 < C → 1 < δ →
      (∀ k ≥ k₁,
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) ≤
          C * (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) →
      (∃ k₀ ≥ k₁, ∀ k ≥ k₀,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card = 0) ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)) ∧
      ∃ S_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate collatzShortcut S n = n →
        (∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) →
        minimalShortcutPeriod n ≤ S_max) := by
  constructor
  · intro P C δ k₁ hC hδ hshell
    let err : ℕ → ℝ := fun k => if k < k₁ then 1 else C * (2 : ℝ) ^ (-δ * (k : ℝ))
    have htend : Filter.Tendsto (fun k : ℕ => C * (2 : ℝ) ^ (-δ * (k : ℝ))) Filter.atTop (nhds 0) := by
      have hbase_lt : (2 : ℝ) ^ (-δ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) hbase_lt
      have hmul := hpow.const_mul C
      rw [mul_zero] at hmul
      refine hmul.congr fun k => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have herr_tend : Filter.Tendsto err Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at htend ⊢
      intro r hr
      obtain ⟨M, hM⟩ := htend r hr
      refine ⟨max M k₁, fun k hk => ?_⟩
      have hk1 : ¬ (k < k₁) := by have := le_trans (le_max_right M k₁) hk; omega
      dsimp [err]
      simp only [hk1, ↓reduceIte]
      exact hM k (le_trans (le_max_left M k₁) hk)
    refine hasNatDensityOne_of_shell_energy_flattening P err herr_tend fun k => ?_
    generalize hE : ({n : ℕ | ¬ P n} : Set ℕ) = E
    dsimp [err]
    by_cases hk : k < k₁
    · simp only [hk, ↓reduceIte]
      unfold dyadicShellDensity
      rw [div_le_one (by positivity)]
      have hcard : (dyadicShell E k).card ≤ 2 ^ k := by
        calc (dyadicShell E k).card
            ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card := Finset.card_filter_le _ _
          _ = 2 ^ k := by simp [Nat.pow_succ, Nat.mul_two]
      exact_mod_cast hcard
    · simp only [hk, ↓reduceIte]
      rw [← hE]
      exact hshell k (by omega)
  · intro C δ k₁ hC hδ hflat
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
    have hzero : ∀ k ≥ k₀,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card = 0 := by
      intro k hk
      have hk1 : k₁ ≤ k := le_trans (le_max_left k₁ M) hk
      have hkM : M ≤ k := le_trans (le_max_right k₁ M) hk
      have hbound := hflat k hk1
      have hlt1 := hM k hkM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1
      have hcard_lt : (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) < 1 :=
        lt_of_le_of_lt hbound hlt1
      have hnat : ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card < 1 := by
        exact_mod_cast hcard_lt
      omega
    have htail0 : ∀ k ≥ k₀,
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) ≤
          (2 : ℝ) ^ ((1 - δ) * (k : ℝ)) := by
      intro k hk
      rw [hzero k hk, Nat.cast_zero]
      positivity
    have hbridge := three_adic_resonance_isolation_to_nat_density_bridge 1 0 (by decide)
      (stationarySyracuseMeasure 1) (stationarySyracuseMeasure_prob 1).1
      (stationarySyracuseMeasure_prob 1).2 0
      (by
        have h1 := stationarySyracuseMeasure_one_vals
        unfold collisionEnergy
        have hu : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
        rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          h1.1, h1.2.1, h1.2.2]
        norm_num)
      (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n))
      (fun k => if k < k₀ then 1 else 0)
      (by
        rw [Metric.tendsto_atTop]
        intro r hr
        exact ⟨k₀, fun k hk => by simp [show ¬ (k < k₀) by omega, hr]⟩)
      (fun k => by
        generalize hE : ({n : ℕ | ¬ ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)} : Set ℕ) = E
        by_cases hk : k < k₀
        · simp only [hk, ↓reduceIte]
          unfold dyadicShellDensity
          rw [div_le_one (by positivity)]
          have hcard : (dyadicShell E k).card ≤ 2 ^ k := by
            calc (dyadicShell E k).card
                ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card := Finset.card_filter_le _ _
              _ = 2 ^ k := by simp [Nat.pow_succ, Nat.mul_two]
          exact_mod_cast hcard
        · simp only [hk, ↓reduceIte]
          unfold dyadicShellDensity
          have hsub : dyadicShell E k ⊆
              (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
                (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) := by
            intro x hx
            rw [dyadicShell, Finset.mem_filter] at hx
            rw [Finset.mem_filter]
            refine ⟨hx.1, ?_⟩
            have hx2 := hx.2
            rw [← hE] at hx2
            dsimp at hx2
            push Not at hx2
            exact hx2.2
          have hc0 : (dyadicShell E k).card = 0 := by
            have hle := Finset.card_le_card hsub
            rw [hzero k (by omega)] at hle
            omega
          rw [hc0, Nat.cast_zero, zero_div])
      k₀ δ hδ htail0
    exact ⟨⟨k₀, le_max_left _ _, hzero⟩, hbridge.2.2.2.1, hbridge.2.2.2.2⟩

end PostTaoBridge.TwoThreeAdicResonanceDecoupling

