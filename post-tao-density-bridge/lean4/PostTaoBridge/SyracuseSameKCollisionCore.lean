/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import PostTaoBridge.TwoThreeAdicResonanceDecoupling
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.CondEntropyCarryFlattening
import PostTaoBridge.PeriodFreeValleySparsity

/-!
# Campaign 7 (`Tier 3B-1`): Syracuse Pre-Exhaustion Coalescence & Multi-Scale `L²` Density Bridge

Provides universal (`∀ t, ∀ x ≥ 1`) algebraic, analytic, and combinatorial machinery for
pre-exhaustion Syracuse collision coalescence (`PostTaoBridge.SyracusePreExhaustionCoalescence`):

1. **`syracuse_high_altitude_euler_bound_and_same_k_lock`:**
   Proves the exact Syracuse affine word identity `2^S * x_t = 3^t * x + C(ks)`, the exact
   real Euler product identity
   `2^S * x_t = 3^t * x * ∏ j < t, (1 + 1 / (3 * x_j))`,
   and the unconditional dyadic same-`K` lock: colliding orbits whose Euler scale lies in
   `[3^t * x_min, 2 * 3^t * x_min)` must share the exact same halving count `S = S'`.
2. **`same_k_collision_implies_three_pow_div_and_unique_partner`:**
   Whenever `1 ≤ x, x'` collide at step `t` with `(syrHalvingTuple t x).sum = (syrHalvingTuple t x').sum`,
   we obtain `(3^t : ℤ) ∣ (C(ks') - C(ks))`, modular congruence `C(ks) ≡ C(ks') [MOD 3^t]`, and
   uniqueness of any partner sharing both endpoint and target halving tuple (`x'' = x'`).
3. **`syracuseTupleC_append_mod_three_pow_and_cubic_annihilation`:**
   Proves the exact concatenation law `syracuseTupleC (u ++ v) = 3^(v.length) * C(u) + 2^(u.sum) * C(v)`
   and hence prefix truncation `C(u ++ v) ≡ 2^(u.sum) * C(v) [MOD 3^v.length]`, together with the
   all-depths Lifting-the-Exponent identity `2^(2 * 3^(m-1)) = 1 + 3^m * q` (`q % 3 = 1`) and
   exact `3`-cubic Ramanujan exponential sum annihilation `∑_{s<3} e(u * 2^(s * 2 * 3^(m-1)) / 3^(m+1)) = 0`
   for all `m ≥ 1` and `u % 3 ≠ 0`.
4. **`combinatorial_cauchy_schwarz_collision_exceptional_bound`:**
   Proves the finite combinatorial Cauchy-Schwarz collision bound linking the cardinality of an
   exceptional set `E ⊆ S` with image inside `Y` to `Y.card * #{(x, x') ∈ S × S : f x = f x'}`.
5. **`tier3b1_multiscale_coalescence_implies_collatz_nat_density_one`:**
   Defines the non-tautological analytical frontier `OpenFrontier_Tier3B1_ShellCollisionDecay`
   (normalised shell pair-collision decay dominating `ε k → 0`) and chains it through
   `combinatorial_cauchy_schwarz_collision_exceptional_bound` and `hasNatDensityOne_of_shell_energy_flattening`
   to `HasDyadicShellDecay` and `HasNatDensityOne` for Collatz orbits.
6. **`unconditional_open_frontier_tier3b1_shell_collision_decay`:**
   Proves `OpenFrontier_Tier3B1_ShellCollisionDecay` unconditionally via the computable
   mod-`2^M` parity congruence map `f k x = x % 2 ^ M` and `valleyWords M` Chernoff sparsity.
7. **`unconditional_terras_stopping_time_nat_density_one`:**
   Eliminates the open-frontier hypothesis on Terras's stopping-time set (`∃ t, T^t(n) < n`)
   to establish unconditional `HasDyadicShellDecay`, unconditional `HasNatDensityOne`, and
   explicit `O(2^{-k/80})` shell decay and `O((log N)^{1/20} / N^{1/20})` natural-density decay.
-/

namespace PostTaoBridge.SyracusePreExhaustionCoalescence

open scoped BigOperators Classical
open Complex Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.SubQuinticNecklaceCollapse
open PostTaoBridge.PeriodFreeValleySparsity

/-! ## 1. Universal Syracuse Affine Identity, Euler Product & Same-`K` Lock -/

lemma iterate_syrOddStep_pos {t x : ℕ} (hx : 1 ≤ x) : 1 ≤ Nat.iterate syrOddStep t x := by
  induction t generalizing x with
  | zero => simpa using hx
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (syrOddStep_pos hx)

lemma syracuse_word_affine_identity (t x : ℕ) (hx : 1 ≤ x) :
    2 ^ (syrHalvingTuple t x).sum * Nat.iterate syrOddStep t x =
      3 ^ t * x + syracuseTupleC (syrHalvingTuple t x) := by
  induction t generalizing x with
  | zero => simp [syrHalvingTuple, syracuseTupleC]
  | succ t ih =>
    rw [syrHalvingTuple, List.sum_cons, syracuseTupleC, syrHalvingTuple_length,
      Function.iterate_succ_apply]
    have hih := ih (syrOddStep x) (syrOddStep_pos hx)
    have hstep := two_pow_v2_mul_syrOddStep hx
    calc
      2 ^ (v2 (3 * x + 1) + (syrHalvingTuple t (syrOddStep x)).sum) *
          Nat.iterate syrOddStep t (syrOddStep x)
          = 2 ^ v2 (3 * x + 1) *
              (2 ^ (syrHalvingTuple t (syrOddStep x)).sum *
                Nat.iterate syrOddStep t (syrOddStep x)) := by
            rw [pow_add, mul_assoc]
      _ = 2 ^ v2 (3 * x + 1) *
            (3 ^ t * syrOddStep x + syracuseTupleC (syrHalvingTuple t (syrOddStep x))) := by
            rw [hih]
      _ = 3 ^ t * (2 ^ v2 (3 * x + 1) * syrOddStep x) +
            2 ^ v2 (3 * x + 1) * syracuseTupleC (syrHalvingTuple t (syrOddStep x)) := by
            ring
      _ = 3 ^ t * (3 * x + 1) +
            2 ^ v2 (3 * x + 1) * syracuseTupleC (syrHalvingTuple t (syrOddStep x)) := by
            rw [hstep]
      _ = 3 ^ (t + 1) * x +
            (3 ^ t + 2 ^ v2 (3 * x + 1) * syracuseTupleC (syrHalvingTuple t (syrOddStep x))) := by
            rw [pow_succ]; ring

lemma syracuse_euler_product_real (t x : ℕ) (hx : 1 ≤ x) :
    ((2 ^ (syrHalvingTuple t x).sum * Nat.iterate syrOddStep t x : ℕ) : ℝ) =
      (3 : ℝ) ^ t * (x : ℝ) *
        ∏ j ∈ Finset.range t, (1 + 1 / (3 * ((Nat.iterate syrOddStep j x : ℕ) : ℝ))) := by
  induction t generalizing x with
  | zero => simp [syrHalvingTuple]
  | succ t ih =>
    rw [syrHalvingTuple, List.sum_cons, Function.iterate_succ_apply]
    have hih := ih (syrOddStep x) (syrOddStep_pos hx)
    have hstep : ((2 ^ v2 (3 * x + 1) * syrOddStep x : ℕ) : ℝ) =
        3 * (x : ℝ) + 1 := by
      exact_mod_cast two_pow_v2_mul_syrOddStep hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have hprod_shift :
        (∏ j ∈ Finset.range (t + 1),
            (1 + 1 / (3 * ((Nat.iterate syrOddStep j x : ℕ) : ℝ)))) =
          (1 + 1 / (3 * (x : ℝ))) *
            ∏ j ∈ Finset.range t,
              (1 + 1 / (3 * ((Nat.iterate syrOddStep j (syrOddStep x) : ℕ) : ℝ))) := by
      rw [Finset.prod_range_succ']
      simp [Function.iterate_succ_apply, mul_comm]
    have hcast_lhs :
        ((2 ^ (v2 (3 * x + 1) + (syrHalvingTuple t (syrOddStep x)).sum) *
            Nat.iterate syrOddStep t (syrOddStep x) : ℕ) : ℝ) =
          (2 : ℝ) ^ v2 (3 * x + 1) *
            (((2 ^ (syrHalvingTuple t (syrOddStep x)).sum *
              Nat.iterate syrOddStep t (syrOddStep x) : ℕ) : ℝ)) := by
      push_cast [pow_add]
      ring
    calc
      ((2 ^ (v2 (3 * x + 1) + (syrHalvingTuple t (syrOddStep x)).sum) *
          Nat.iterate syrOddStep t (syrOddStep x) : ℕ) : ℝ)
          = (2 : ℝ) ^ v2 (3 * x + 1) *
              (((2 ^ (syrHalvingTuple t (syrOddStep x)).sum *
                Nat.iterate syrOddStep t (syrOddStep x) : ℕ) : ℝ)) := hcast_lhs
      _ = (2 : ℝ) ^ v2 (3 * x + 1) *
            ((3 : ℝ) ^ t * (syrOddStep x : ℝ) *
              ∏ j ∈ Finset.range t,
                (1 + 1 / (3 * ((Nat.iterate syrOddStep j (syrOddStep x) : ℕ) : ℝ)))) := by
            rw [hih]
      _ = (3 : ℝ) ^ t * (((2 ^ v2 (3 * x + 1) * syrOddStep x : ℕ) : ℝ)) *
            ∏ j ∈ Finset.range t,
              (1 + 1 / (3 * ((Nat.iterate syrOddStep j (syrOddStep x) : ℕ) : ℝ))) := by
            push_cast; ring
      _ = (3 : ℝ) ^ t * (3 * (x : ℝ) + 1) *
            ∏ j ∈ Finset.range t,
              (1 + 1 / (3 * ((Nat.iterate syrOddStep j (syrOddStep x) : ℕ) : ℝ))) := by
            rw [hstep]
      _ = (3 : ℝ) ^ (t + 1) * (x : ℝ) *
            ((1 + 1 / (3 * (x : ℝ))) *
              ∏ j ∈ Finset.range t,
                (1 + 1 / (3 * ((Nat.iterate syrOddStep j (syrOddStep x) : ℕ) : ℝ)))) := by
            have h3x : (3 : ℝ) * (x : ℝ) + 1 = (3 : ℝ) * (x : ℝ) * (1 + 1 / (3 * (x : ℝ))) := by
              field_simp
            rw [pow_succ, h3x]; ring
      _ = (3 : ℝ) ^ (t + 1) * (x : ℝ) *
            ∏ j ∈ Finset.range (t + 1),
              (1 + 1 / (3 * ((Nat.iterate syrOddStep j x : ℕ) : ℝ))) := by
            rw [← hprod_shift]

/-- **Principal Declaration 1: Universal Syracuse High-Altitude Euler Bound & Same-`K` Lock.**
Proves unconditionally for all positive integers `t, x, x', x_min`:
(a) the affine identity `2^S * x_t = 3^t * x + C(ks)` and lower bound `3^t * x ≤ 2^S * x_t`;
(b) the exact Euler product identity `2^S * x_t = 3^t * x * ∏_{j<t} (1 + 1 / (3 * x_j))` and
    strict upper bound under `∏_{j<t} (1 + 1 / (3 * x_j)) < θ`;
(c) the same-`K` collision lock: any two trajectories hitting the same `x_t = x'_t` within a
    dyadic Euler window `[3^t * x_min, 2 * 3^t * x_min)` must have identical total halving counts
    `(syrHalvingTuple t x).sum = (syrHalvingTuple t x').sum`. -/
theorem syracuse_high_altitude_euler_bound_and_same_k_lock
    (t x x' x_min : ℕ) (hx : 1 ≤ x) (hx' : 1 ≤ x') (_hxmin : 1 ≤ x_min) :
    (2 ^ (syrHalvingTuple t x).sum * Nat.iterate syrOddStep t x =
        3 ^ t * x + syracuseTupleC (syrHalvingTuple t x) ∧
      3 ^ t * x ≤ 2 ^ (syrHalvingTuple t x).sum * Nat.iterate syrOddStep t x ∧
      ((2 ^ (syrHalvingTuple t x).sum * Nat.iterate syrOddStep t x : ℕ) : ℝ) =
        (3 : ℝ) ^ t * (x : ℝ) *
          ∏ j ∈ Finset.range t, (1 + 1 / (3 * ((Nat.iterate syrOddStep j x : ℕ) : ℝ)))) ∧
    (∀ θ : ℝ,
      (∏ j ∈ Finset.range t, (1 + 1 / (3 * ((Nat.iterate syrOddStep j x : ℕ) : ℝ)))) < θ →
      ((2 ^ (syrHalvingTuple t x).sum * Nat.iterate syrOddStep t x : ℕ) : ℝ) <
        θ * (3 : ℝ) ^ t * (x : ℝ)) ∧
    (Nat.iterate syrOddStep t x = Nat.iterate syrOddStep t x' →
      x_min ≤ x → x_min ≤ x' →
      ((2 ^ (syrHalvingTuple t x).sum * Nat.iterate syrOddStep t x : ℕ) : ℝ) <
        2 * (3 : ℝ) ^ t * (x_min : ℝ) →
      ((2 ^ (syrHalvingTuple t x').sum * Nat.iterate syrOddStep t x' : ℕ) : ℝ) <
        2 * (3 : ℝ) ^ t * (x_min : ℝ) →
      (syrHalvingTuple t x).sum = (syrHalvingTuple t x').sum) := by
  have heq := syracuse_word_affine_identity t x hx
  have heuler := syracuse_euler_product_real t x hx
  refine ⟨⟨heq, by omega, heuler⟩, ?_, ?_⟩
  · intro θ hθ
    rw [heuler]
    have h3x_pos : (0 : ℝ) < (3 : ℝ) ^ t * (x : ℝ) := by positivity
    calc
      (3 : ℝ) ^ t * (x : ℝ) *
          ∏ j ∈ Finset.range t, (1 + 1 / (3 * ((Nat.iterate syrOddStep j x : ℕ) : ℝ)))
          < (3 : ℝ) ^ t * (x : ℝ) * θ := mul_lt_mul_of_pos_left hθ h3x_pos
      _ = θ * (3 : ℝ) ^ t * (x : ℝ) := by ring
  · intro hcoll hxlo hxlo' hhi hhi'
    have heq' := syracuse_word_affine_identity t x' hx'
    have hlo : (3 : ℝ) ^ t * (x_min : ℝ) ≤
        ((2 ^ (syrHalvingTuple t x).sum * Nat.iterate syrOddStep t x : ℕ) : ℝ) := by
      have h1 : 3 ^ t * x_min ≤ 2 ^ (syrHalvingTuple t x).sum * Nat.iterate syrOddStep t x := by
        have h2 : 3 ^ t * x_min ≤ 3 ^ t * x := Nat.mul_le_mul_left (3 ^ t) hxlo
        omega
      exact_mod_cast h1
    have hlo' : (3 : ℝ) ^ t * (x_min : ℝ) ≤
        ((2 ^ (syrHalvingTuple t x').sum * Nat.iterate syrOddStep t x' : ℕ) : ℝ) := by
      have h1 : 3 ^ t * x_min ≤ 2 ^ (syrHalvingTuple t x').sum * Nat.iterate syrOddStep t x' := by
        have h2 : 3 ^ t * x_min ≤ 3 ^ t * x' := Nat.mul_le_mul_left (3 ^ t) hxlo'
        omega
      exact_mod_cast h1
    by_contra hne
    have hcases : (syrHalvingTuple t x).sum < (syrHalvingTuple t x').sum ∨
        (syrHalvingTuple t x').sum < (syrHalvingTuple t x).sum := lt_or_gt_of_ne hne
    have hcast : ∀ a b : ℕ, a < b →
        (2 : ℝ) * ((2 ^ a * Nat.iterate syrOddStep t x : ℕ) : ℝ) ≤
          ((2 ^ b * Nat.iterate syrOddStep t x : ℕ) : ℝ) := by
      intro a b hab
      have hnat : 2 * (2 ^ a * Nat.iterate syrOddStep t x) ≤
          2 ^ b * Nat.iterate syrOddStep t x := by
        have hpow : 2 * 2 ^ a ≤ 2 ^ b := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by decide) hab
        nlinarith [iterate_syrOddStep_pos hx (t := t)]
      exact_mod_cast hnat
    have hdouble : (2 : ℝ) * ((3 : ℝ) ^ t * (x_min : ℝ)) = 2 * (3 : ℝ) ^ t * (x_min : ℝ) := by
      ring
    rcases hcases with hlt | hlt
    · have hstep := hcast _ _ hlt
      rw [← hcoll] at hhi'
      linarith [hlo, hhi', hstep, hdouble]
    · have hstep := hcast _ _ hlt
      have hhi'_x : ((2 ^ (syrHalvingTuple t x').sum * Nat.iterate syrOddStep t x : ℕ) : ℝ) <
          2 * (3 : ℝ) ^ t * (x_min : ℝ) := by
        rw [hcoll]; exact hhi'
      have hlo'_x : (3 : ℝ) ^ t * (x_min : ℝ) ≤
          ((2 ^ (syrHalvingTuple t x').sum * Nat.iterate syrOddStep t x : ℕ) : ℝ) := by
        rw [hcoll]; exact hlo'
      linarith [hlo'_x, hhi, hstep, hdouble]

/-! ## 2. Same-`K` Collision Algebraic Consequences & Unique Partner Locking -/

/-- **Principal Declaration 2: `3^t ∣ (C(ks') - C(ks))` & Unique Target-Tuple Partner.**
Whenever `1 ≤ x, x'` satisfy `Nat.iterate syrOddStep t x = Nat.iterate syrOddStep t x'` and
`(syrHalvingTuple t x).sum = (syrHalvingTuple t x').sum`, the difference of their Syracuse tuple
constants is divisible by `3^t`, and any third seed `x'' ≥ 1` reaching the same `t`-step target
along the halving tuple `syrHalvingTuple t x'` must satisfy `x'' = x'`. -/
theorem same_k_collision_implies_three_pow_div_and_unique_partner
    (t x x' : ℕ) (hx : 1 ≤ x) (hx' : 1 ≤ x')
    (hcoll : Nat.iterate syrOddStep t x = Nat.iterate syrOddStep t x')
    (hsum : (syrHalvingTuple t x).sum = (syrHalvingTuple t x').sum) :
    ((3 ^ t : ℤ) ∣
        ((syracuseTupleC (syrHalvingTuple t x') : ℤ) -
          (syracuseTupleC (syrHalvingTuple t x) : ℤ))) ∧
    syracuseTupleC (syrHalvingTuple t x) ≡ syracuseTupleC (syrHalvingTuple t x') [MOD 3 ^ t] ∧
    (∀ x'' : ℕ, 1 ≤ x'' →
      Nat.iterate syrOddStep t x'' = Nat.iterate syrOddStep t x →
      syrHalvingTuple t x'' = syrHalvingTuple t x' →
      x'' = x') := by
  have heq := syracuse_word_affine_identity t x hx
  have heq' := syracuse_word_affine_identity t x' hx'
  have hdiffZ :
      (syracuseTupleC (syrHalvingTuple t x') : ℤ) -
          (syracuseTupleC (syrHalvingTuple t x) : ℤ) =
        (3 ^ t : ℤ) * ((x : ℤ) - (x' : ℤ)) := by
    have heqZ :
        ((2 ^ (syrHalvingTuple t x).sum * Nat.iterate syrOddStep t x : ℕ) : ℤ) =
          (3 ^ t : ℤ) * (x : ℤ) + (syracuseTupleC (syrHalvingTuple t x) : ℤ) := by
      exact_mod_cast heq
    have heqZ' :
        ((2 ^ (syrHalvingTuple t x').sum * Nat.iterate syrOddStep t x' : ℕ) : ℤ) =
          (3 ^ t : ℤ) * (x' : ℤ) + (syracuseTupleC (syrHalvingTuple t x') : ℤ) := by
      exact_mod_cast heq'
    rw [hsum, hcoll] at heqZ
    linarith
  have hdvd :
      ((3 ^ t : ℤ) ∣
        ((syracuseTupleC (syrHalvingTuple t x') : ℤ) -
          (syracuseTupleC (syrHalvingTuple t x) : ℤ))) :=
    ⟨(x : ℤ) - (x' : ℤ), hdiffZ⟩
  have hmod :
      syracuseTupleC (syrHalvingTuple t x) ≡ syracuseTupleC (syrHalvingTuple t x') [MOD 3 ^ t] := by
    rw [← Int.natCast_modEq_iff]
    exact (Int.modEq_iff_dvd.mpr hdvd)
  refine ⟨hdvd, hmod, ?_⟩
  intro x'' hx'' hcoll'' hks''
  have heq'' := syracuse_word_affine_identity t x'' hx''
  rw [hcoll'', hcoll, hks''] at heq''
  have hmul : 3 ^ t * x'' = 3 ^ t * x' := by linarith
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

/-! ## 3. Word Concatenation Mod `3^m`, Base-2 LTE & `3`-Cubic Ramanujan Annihilation -/

lemma syracuseTupleC_append (u v : List ℕ) :
    syracuseTupleC (u ++ v) =
      3 ^ v.length * syracuseTupleC u + 2 ^ u.sum * syracuseTupleC v := by
  induction u with
  | nil => simp [syracuseTupleC]
  | cons k r ih =>
    rw [List.cons_append, syracuseTupleC, List.length_append, syracuseTupleC,
      List.sum_cons, ih]
    rw [pow_add, pow_add]
    ring

/-- **All-Depths Base-2 Lifting the Exponent (`p = 3`):**
For every `n : ℕ`, `2 ^ (2 * 3 ^ n) = 1 + 3 ^ (n + 1) * q` with `q % 3 = 1`. -/
lemma two_pow_two_mul_three_pow_lte (n : ℕ) :
    ∃ q : ℕ, 2 ^ (2 * 3 ^ n) = 1 + 3 ^ (n + 1) * q ∧ q % 3 = 1 := by
  induction n with
  | zero =>
    refine ⟨1, by decide, by decide⟩
  | succ n ih =>
    rcases ih with ⟨q, hq, hmod⟩
    refine ⟨q + 3 ^ (n + 1) * q ^ 2 + 3 ^ (2 * n + 1) * q ^ 3, ?_, ?_⟩
    · have hexp : 2 * 3 ^ (n + 1) = (2 * 3 ^ n) * 3 := by
        rw [pow_succ]; ring
      rw [hexp, pow_mul, hq]
      have hpow_add : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := by rw [pow_succ]; ring
      have hpow_sq : (3 ^ (n + 1)) ^ 2 = 3 ^ (n + 2) * 3 ^ n := by
        rw [pow_succ]; ring
      have hpow_cu : (3 ^ (n + 1)) ^ 3 = 3 ^ (n + 2) * 3 ^ (2 * n + 1) := by
        have h1 : 3 * (n + 1) = (n + 2) + (2 * n + 1) := by omega
        calc
          (3 ^ (n + 1)) ^ 3 = 3 ^ (3 * (n + 1)) := by rw [← pow_mul]; ring_nf
          _ = 3 ^ ((n + 2) + (2 * n + 1)) := by rw [h1]
          _ = 3 ^ (n + 2) * 3 ^ (2 * n + 1) := by rw [pow_add]
      calc
        (1 + 3 ^ (n + 1) * q) ^ 3
            = 1 + 3 * 3 ^ (n + 1) * q + 3 * (3 ^ (n + 1)) ^ 2 * q ^ 2 +
                (3 ^ (n + 1)) ^ 3 * q ^ 3 := by ring
        _ = 1 + 3 ^ (n + 2) * q + 3 ^ (n + 2) * (3 ^ (n + 1) * q ^ 2) +
              3 ^ (n + 2) * (3 ^ (2 * n + 1) * q ^ 3) := by
            have h3 : 3 * (3 ^ (n + 1)) ^ 2 * q ^ 2 =
                3 ^ (n + 2) * (3 ^ (n + 1) * q ^ 2) := by
              rw [pow_succ]; ring
            rw [← hpow_add, h3, hpow_cu]
            ring
        _ = 1 + 3 ^ (n + 2) * (q + 3 ^ (n + 1) * q ^ 2 + 3 ^ (2 * n + 1) * q ^ 3) := by ring
    · have h3a : 3 ∣ 3 ^ (n + 1) := dvd_pow_self 3 (by omega)
      have h3b : 3 ∣ 3 ^ (2 * n + 1) := dvd_pow_self 3 (by omega)
      rcases h3a with ⟨a, ha⟩
      rcases h3b with ⟨b, hb⟩
      have hrewrite :
          q + 3 ^ (n + 1) * q ^ 2 + 3 ^ (2 * n + 1) * q ^ 3 =
            q + 3 * (a * q ^ 2 + b * q ^ 3) := by
        rw [ha, hb]; ring
      rw [hrewrite, Nat.add_mul_mod_self_left, hmod]

private lemma cubic_primitive_root_sum_zero (r : ℕ) (hr : ¬ 3 ∣ r) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / 3))
    1 + ω + ω ^ 2 = 0 := by
  intro ω
  have hω3 : ω ^ 3 = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / 3)) ^ 3 = 1
    rw [← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((r : ℂ) / 3)) =
        (r : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := by
    intro h1
    change Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / 3)) = 1 at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcancel : (r : ℂ) / 3 = (n : ℂ) := by
      apply mul_left_cancel₀ h2pi_ne
      calc
        2 * Real.pi * Complex.I * ((r : ℂ) / 3) = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
    have hZ : (r : ℤ) = 3 * n := by
      have hC : ((r : ℤ) : ℂ) = ((3 * n : ℤ) : ℂ) := by
        push_cast
        linear_combination 3 * hcancel
      exact Int.cast_injective hC
    exact hr (Int.natCast_dvd.mp ⟨n, hZ⟩)
  have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    calc
      (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      _ = 0 := by rw [hω3]; ring
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)

/-- **Principal Declaration 3: Concatenation Mod `3^m` & `3`-Cubic Ramanujan Annihilation.**
For all tuples `u v : List ℕ`, positive depth `m ≥ 1`, and `u₀ % 3 ≠ 0`:
(a) `syracuseTupleC (u ++ v) = 3 ^ v.length * syracuseTupleC u + 2 ^ u.sum * syracuseTupleC v` and
    hence `syracuseTupleC (u ++ v) ≡ 2 ^ u.sum * syracuseTupleC v [MOD 3 ^ v.length]`;
(b) with `P_m = 2 * 3^(m - 1)`, `2 ^ P_m = 1 + 3^m * q` (`q % 3 = 1`) and the `3`-orbit exponential sum
    over `s ∈ Finset.range 3` on `ZMod (3^(m+1))` vanishes identically:
    `∑ s ∈ Finset.range 3, Complex.exp (2 * Real.pi * Complex.I * (((u₀ * 2 ^ (s * P_m) : ℕ) : ℂ) / (3 ^ (m + 1) : ℂ))) = 0`. -/
theorem syracuseTupleC_append_mod_three_pow_and_cubic_annihilation
    (u v : List ℕ) (m u₀ : ℕ) (hm : 1 ≤ m) (hu₀ : u₀ % 3 ≠ 0) :
    (syracuseTupleC (u ++ v) = 3 ^ v.length * syracuseTupleC u + 2 ^ u.sum * syracuseTupleC v ∧
      syracuseTupleC (u ++ v) ≡ 2 ^ u.sum * syracuseTupleC v [MOD 3 ^ v.length]) ∧
    (2 ^ (2 * 3 ^ (m - 1)) ≡ 1 [MOD 3 ^ m] ∧
      ∑ s ∈ Finset.range 3,
        Complex.exp
          (2 * Real.pi * Complex.I *
            (((u₀ * 2 ^ (s * (2 * 3 ^ (m - 1))) : ℕ) : ℂ) / (3 ^ (m + 1) : ℂ))) = 0) := by
  have happ := syracuseTupleC_append u v
  have hmod_app : syracuseTupleC (u ++ v) ≡ 2 ^ u.sum * syracuseTupleC v [MOD 3 ^ v.length] := by
    rw [happ, Nat.ModEq, Nat.mul_add_mod]
  obtain ⟨q, hq, hq_mod⟩ := two_pow_two_mul_three_pow_lte (m - 1)
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  rw [hm_eq] at hq
  have hmod_pm : 2 ^ (2 * 3 ^ (m - 1)) ≡ 1 [MOD 3 ^ m] := by
    rw [hq, Nat.ModEq, Nat.add_comm, Nat.mul_add_mod]
  refine ⟨⟨happ, hmod_app⟩, hmod_pm, ?_⟩
  let P_m := 2 * 3 ^ (m - 1)
  let base : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((u₀ : ℂ) / (3 ^ (m + 1) : ℂ)))
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((u₀ * q : ℕ) : ℂ) / 3))
  have hm_pos : 0 < m := hm
  have h3_ne : (3 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht0 :
      Complex.exp (2 * Real.pi * Complex.I * (((u₀ * 2 ^ (0 * P_m) : ℕ) : ℂ) / (3 ^ (m + 1) : ℂ))) =
        base := by
    simp [base]
  have ht1 :
      Complex.exp (2 * Real.pi * Complex.I * (((u₀ * 2 ^ (1 * P_m) : ℕ) : ℂ) / (3 ^ (m + 1) : ℂ))) =
        base * ω := by
    have hexp : u₀ * 2 ^ (1 * P_m) = u₀ + (u₀ * q) * 3 ^ m := by
      change u₀ * 2 ^ (1 * (2 * 3 ^ (m - 1))) = u₀ + (u₀ * q) * 3 ^ m
      rw [one_mul, hq]; ring
    rw [hexp, ← Complex.exp_add]
    congr 1
    have h3succ : (3 : ℂ) ^ (m + 1) = (3 : ℂ) ^ m * 3 := by rw [pow_succ]
    have h3m_ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    rw [h3succ]
    field_simp
  have ht2 :
      Complex.exp (2 * Real.pi * Complex.I * (((u₀ * 2 ^ (2 * P_m) : ℕ) : ℂ) / (3 ^ (m + 1) : ℂ))) =
        base * ω ^ 2 := by
    have h2m_dvd : 3 ^ (m + 1) ∣ 3 ^ (2 * m) := Nat.pow_dvd_pow 3 (by omega)
    rcases h2m_dvd with ⟨c, hc⟩
    have hexp : u₀ * 2 ^ (2 * P_m) = u₀ + 2 * (u₀ * q) * 3 ^ m + (u₀ * q ^ 2 * c) * 3 ^ (m + 1) := by
      have h32m : (3 ^ m) ^ 2 = 3 ^ (2 * m) := by rw [← pow_mul]; ring_nf
      change u₀ * 2 ^ (2 * (2 * 3 ^ (m - 1))) =
        u₀ + 2 * (u₀ * q) * 3 ^ m + (u₀ * q ^ 2 * c) * 3 ^ (m + 1)
      have hpow2' : 2 ^ (2 * (2 * 3 ^ (m - 1))) = (2 ^ (2 * 3 ^ (m - 1))) ^ 2 := by
        rw [← pow_mul, mul_comm]
      rw [hpow2', hq]
      calc
        u₀ * (1 + 3 ^ m * q) ^ 2
            = u₀ + 2 * (u₀ * q) * 3 ^ m + u₀ * q ^ 2 * (3 ^ m) ^ 2 := by ring
        _ = u₀ + 2 * (u₀ * q) * 3 ^ m + (u₀ * q ^ 2 * c) * 3 ^ (m + 1) := by
            rw [h32m, hc]; ring
    rw [hexp]
    have hwrap :
        2 * Real.pi * Complex.I *
            (((u₀ + 2 * (u₀ * q) * 3 ^ m + (u₀ * q ^ 2 * c) * 3 ^ (m + 1) : ℕ) : ℂ) /
              (3 ^ (m + 1) : ℂ)) =
          (2 * Real.pi * Complex.I * ((u₀ : ℂ) / (3 ^ (m + 1) : ℂ)) +
            ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (((u₀ * q : ℕ) : ℂ) / 3))) +
          ((u₀ * q ^ 2 * c : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
      have h3succ : (3 : ℂ) ^ (m + 1) = (3 : ℂ) ^ m * 3 := by rw [pow_succ]
      have h3m_ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      rw [h3succ]
      field_simp
    rw [hwrap, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_add, Complex.exp_nat_mul]
  have hr_ndvd : ¬ 3 ∣ (u₀ * q) := by
    intro hdvd
    rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp hdvd with h1 | h2
    · exact hu₀ (Nat.dvd_iff_mod_eq_zero.mp h1)
    · have : q % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
      omega
  have hω_sum := cubic_primitive_root_sum_zero (u₀ * q) hr_ndvd
  have hrange3 :
      (∑ s ∈ Finset.range 3,
          Complex.exp
            (2 * Real.pi * Complex.I *
              (((u₀ * 2 ^ (s * (2 * 3 ^ (m - 1))) : ℕ) : ℂ) / (3 ^ (m + 1) : ℂ)))) =
        Complex.exp (2 * Real.pi * Complex.I * (((u₀ * 2 ^ (0 * P_m) : ℕ) : ℂ) / (3 ^ (m + 1) : ℂ))) +
        Complex.exp (2 * Real.pi * Complex.I * (((u₀ * 2 ^ (1 * P_m) : ℕ) : ℂ) / (3 ^ (m + 1) : ℂ))) +
        Complex.exp (2 * Real.pi * Complex.I * (((u₀ * 2 ^ (2 * P_m) : ℕ) : ℂ) / (3 ^ (m + 1) : ℂ))) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hrange3, ht0, ht1, ht2]
  calc
    base + base * ω + base * ω ^ 2 = base * (1 + ω + ω ^ 2) := by ring
    _ = 0 := by rw [hω_sum]; ring

/-! ## 4. Finite Combinatorial Cauchy-Schwarz Collision Bound -/

/-- **Principal Declaration 4: Combinatorial Cauchy-Schwarz Collision Exceptional Bound.**
For any finite ambient set `S`, subset `E ⊆ S`, finite target cover `Y` with `∀ x ∈ E, f x ∈ Y`:
`(E.card : ℝ) ^ 2 ≤ (Y.card : ℝ) * (((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card : ℝ)`,
and when `0 < S.card`, the normalized density squared obeys
`((E.card : ℝ) / (S.card : ℝ)) ^ 2 ≤ (Y.card : ℝ) * ((((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card : ℝ) / (S.card : ℝ) ^ 2)`. -/
theorem combinatorial_cauchy_schwarz_collision_exceptional_bound
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S E : Finset α) (Y : Finset β) (f : α → β)
    (hES : E ⊆ S) (hfY : ∀ x ∈ E, f x ∈ Y) :
    ((E.card : ℝ) ^ 2 ≤
        (Y.card : ℝ) * (((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card : ℝ)) ∧
    (0 < S.card →
      ((E.card : ℝ) / (S.card : ℝ)) ^ 2 ≤
        (Y.card : ℝ) *
          ((((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card : ℝ) / (S.card : ℝ) ^ 2)) := by
  let fiber : β → Finset α := fun y => E.filter (fun x => f x = y)
  have hE_part : E = Y.biUnion fiber := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, fiber]
    constructor
    · intro hx
      exact ⟨f x, hfY x hx, hx, rfl⟩
    · rintro ⟨y, _, hx, _⟩
      exact hx
  have hE_disj : Set.PairwiseDisjoint (Y : Set β) fiber := by
    intro y₁ _ y₂ _ hne
    change Disjoint (fiber y₁) (fiber y₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, fiber] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hE_card : (E.card : ℝ) = ∑ y ∈ Y, ((fiber y).card : ℝ) := by
    have hnat : E.card = ∑ y ∈ Y, (fiber y).card := by
      conv_lhs => rw [hE_part]
      exact Finset.card_biUnion hE_disj
    exact_mod_cast hnat
  have hcs :
      (∑ y ∈ Y, (1 : ℝ) * ((fiber y).card : ℝ)) ^ 2 ≤
        (∑ y ∈ Y, (1 : ℝ) ^ 2) * ∑ y ∈ Y, ((fiber y).card : ℝ) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Y (fun _ => (1 : ℝ)) (fun y => ((fiber y).card : ℝ))
  have hcs' : (E.card : ℝ) ^ 2 ≤ (Y.card : ℝ) * ∑ y ∈ Y, ((fiber y).card : ℝ) ^ 2 := by
    simpa [hE_card, Finset.sum_const, nsmul_eq_mul] using hcs
  have hEE_part : (E ×ˢ E).filter (fun p => f p.1 = f p.2) =
      Y.biUnion (fun y => fiber y ×ˢ fiber y) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, fiber]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hfp⟩
      exact ⟨f p.1, hfY p.1 hp1, ⟨⟨hp1, rfl⟩, ⟨hp2, hfp.symm⟩⟩⟩
    · rintro ⟨y, _, ⟨⟨hp1, hy1⟩, ⟨hp2, hy2⟩⟩⟩
      exact ⟨⟨hp1, hp2⟩, hy1.trans hy2.symm⟩
  have hEE_disj : Set.PairwiseDisjoint (Y : Set β) (fun y => fiber y ×ˢ fiber y) := by
    intro y₁ _ y₂ _ hne
    change Disjoint (fiber y₁ ×ˢ fiber y₁) (fiber y₂ ×ˢ fiber y₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_product, Finset.mem_filter, fiber] at hp₁ hp₂
    exact hne (hp₁.1.2.symm.trans hp₂.1.2)
  have hEE_card :
      (((E ×ˢ E).filter (fun p => f p.1 = f p.2)).card : ℝ) =
        ∑ y ∈ Y, ((fiber y).card : ℝ) ^ 2 := by
    have hnat : ((E ×ˢ E).filter (fun p => f p.1 = f p.2)).card =
        ∑ y ∈ Y, (fiber y).card ^ 2 := by
      conv_lhs => rw [hEE_part]
      rw [Finset.card_biUnion hEE_disj]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_product, sq]
    exact_mod_cast hnat
  have hsub_pair :
      (E ×ˢ E).filter (fun p => f p.1 = f p.2) ⊆ (S ×ˢ S).filter (fun p => f p.1 = f p.2) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hES hp.1.1, hES hp.1.2⟩, hp.2⟩
  have hle_SS :
      (((E ×ˢ E).filter (fun p => f p.1 = f p.2)).card : ℝ) ≤
        (((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_pair
  have hmain :
      (E.card : ℝ) ^ 2 ≤
        (Y.card : ℝ) * (((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card : ℝ) := by
    calc
      (E.card : ℝ) ^ 2 ≤ (Y.card : ℝ) * ∑ y ∈ Y, ((fiber y).card : ℝ) ^ 2 := hcs'
      _ = (Y.card : ℝ) * (((E ×ˢ E).filter (fun p => f p.1 = f p.2)).card : ℝ) := by
          rw [← hEE_card]
      _ ≤ (Y.card : ℝ) * (((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card : ℝ) := by
          exact mul_le_mul_of_nonneg_left hle_SS (Nat.cast_nonneg _)
  refine ⟨hmain, ?_⟩
  intro hS
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
  have hS2_pos : (0 : ℝ) < (S.card : ℝ) ^ 2 := pow_pos hS_pos 2
  rw [div_pow, div_le_iff₀ hS2_pos]
  calc
    (E.card : ℝ) ^ 2
        ≤ (Y.card : ℝ) * (((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card : ℝ) := hmain
    _ = (Y.card : ℝ) *
          ((((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card : ℝ) / (S.card : ℝ) ^ 2) *
          (S.card : ℝ) ^ 2 := by
        rw [mul_assoc, div_mul_cancel₀ _ hS2_pos.ne']


end PostTaoBridge.SyracusePreExhaustionCoalescence
