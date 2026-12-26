/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import PostTaoBridge.SyracuseSameKCollisionCore
import PostTaoBridge.OddCHalvingTupleTransferBase
import PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingBase

/-!
# Odd-`c` Real Euler Product, Same-`K` Collision Lock, & `3`-Cubic Ramanujan Annihilation (`PT #268`)

Completes the odd-`c` (`c ≥ 1`, `c % 3 ≠ 0`) lift of the remaining un-lifted theorems from
`PostTaoBridge.SyracuseSameKCollisionCore` (complementing `OddCMultiLegCoalescenceCore`, `#233`),
reusing `syracuse_tuple_affine_eq_c`, `syrOddStepC_pos`, `two_pow_v2_mul_syrOddStepC`,
`syracuseTupleC_append`, `syracuseTupleC_append_mod_three_pow_and_cubic_annihilation`, and
`syrOddStepC_five_trap_cycles_inv` with zero duplicated helpers:

1. **`syracuse_euler_product_real_odd_c`:**
   Exact real odd-`c` Euler product identity
   `2 ^ (syrHalvingTupleC c t x).sum * (syrOddStepC c)^[t] x = 3 ^ t * x * ∏_{j < t} (1 + c / (3 * x_j))`.
2. **`syracuse_high_altitude_euler_bound_and_same_k_lock_odd_c`:**
   Strict Euler-window upper bound and unconditional odd-`c` dyadic same-`K` lock:
   colliding trajectories in `[3 ^ t * x_min, 2 * 3 ^ t * x_min)` must share identical total
   halving counts `(syrHalvingTupleC c t x).sum = (syrHalvingTupleC c t x').sum`.
3. **`syracuseTupleCC_append_mod_three_pow_and_cubic_annihilation_odd_c`:**
   Exact concatenation law and mod-`3 ^ v.length` truncation for `syracuseTupleCC c (u ++ v)`
   together with all-depths odd-`c` `3`-cubic Ramanujan exponential-sum annihilation
   (`∑_{s < 3} exp(2πi (c * u₀ * 2 ^ (s * 2 * 3 ^ (m - 1))) / 3 ^ (m + 1)) = 0`) for all `m ≥ 1`,
   `c % 3 ≠ 0`, `u₀ % 3 ≠ 0`.
4. **`cubic_ramanujan_sum_sharpness_c3` & `five_trap_cycles_euler_and_same_k_witness`:**
   Certifies `c = 3` sharpness (`‖sum‖ = 3 ≠ 0`) and `c = 9` exact collapse (`sum = 3 ≠ 0`),
   exact odd-`c` Euler products on all three disjoint `3x + 5` trap cycles (`{1}`, `{19, 31, 49}`,
   `{23, 37, 29}`), and a non-trivial distinct-seed `c = 5, t = 2` same-`K` collision witness
   (`x = 297, x' = 367, x_2 = 13, S = 8`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSyracuseEulerAndCubicCore

open scoped BigOperators Classical
open Complex Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore

/-! ## 1. Exact Odd-`c` Real Euler Product & Dyadic Same-`K` Collision Lock -/

/-- Exact real odd-`c` Euler product identity along `t` Syracuse steps (`1 ≤ x`). -/
theorem syracuse_euler_product_real_odd_c (c t x : ℕ) (hx : 1 ≤ x) :
    ((2 ^ (syrHalvingTupleC c t x).sum * Nat.iterate (syrOddStepC c) t x : ℕ) : ℝ) =
      (3 : ℝ) ^ t * (x : ℝ) *
        ∏ j ∈ Finset.range t, (1 + (c : ℝ) / (3 * ((Nat.iterate (syrOddStepC c) j x : ℕ) : ℝ))) := by
  induction t generalizing x with
  | zero => simp [syrHalvingTupleC]
  | succ t ih =>
    rw [syrHalvingTupleC, List.sum_cons, Function.iterate_succ_apply]
    have hih := ih (syrOddStepC c x) (syrOddStepC_pos hx)
    have hstep : ((2 ^ v2 (3 * x + c) * syrOddStepC c x : ℕ) : ℝ) =
        3 * (x : ℝ) + (c : ℝ) := by
      exact_mod_cast two_pow_v2_mul_syrOddStepC (c := c) hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have hprod_shift :
        (∏ j ∈ Finset.range (t + 1),
            (1 + (c : ℝ) / (3 * ((Nat.iterate (syrOddStepC c) j x : ℕ) : ℝ)))) =
          (1 + (c : ℝ) / (3 * (x : ℝ))) *
            ∏ j ∈ Finset.range t,
              (1 + (c : ℝ) / (3 * ((Nat.iterate (syrOddStepC c) j (syrOddStepC c x) : ℕ) : ℝ))) := by
      rw [Finset.prod_range_succ']
      simp [Function.iterate_succ_apply, mul_comm]
    have hcast_lhs :
        ((2 ^ (v2 (3 * x + c) + (syrHalvingTupleC c t (syrOddStepC c x)).sum) *
            Nat.iterate (syrOddStepC c) t (syrOddStepC c x) : ℕ) : ℝ) =
          (2 : ℝ) ^ v2 (3 * x + c) *
            ((2 ^ (syrHalvingTupleC c t (syrOddStepC c x)).sum *
              Nat.iterate (syrOddStepC c) t (syrOddStepC c x) : ℕ) : ℝ) := by
      push_cast [pow_add]
      ring
    calc
      ((2 ^ (v2 (3 * x + c) + (syrHalvingTupleC c t (syrOddStepC c x)).sum) *
          Nat.iterate (syrOddStepC c) t (syrOddStepC c x) : ℕ) : ℝ)
          = (2 : ℝ) ^ v2 (3 * x + c) *
              ((2 ^ (syrHalvingTupleC c t (syrOddStepC c x)).sum *
                Nat.iterate (syrOddStepC c) t (syrOddStepC c x) : ℕ) : ℝ) := hcast_lhs
      _ = (2 : ℝ) ^ v2 (3 * x + c) *
            ((3 : ℝ) ^ t * (syrOddStepC c x : ℝ) *
              ∏ j ∈ Finset.range t,
                (1 + (c : ℝ) / (3 * ((Nat.iterate (syrOddStepC c) j (syrOddStepC c x) : ℕ) : ℝ)))) := by
            rw [hih]
      _ = (3 : ℝ) ^ t * ((2 ^ v2 (3 * x + c) * syrOddStepC c x : ℕ) : ℝ) *
            ∏ j ∈ Finset.range t,
              (1 + (c : ℝ) / (3 * ((Nat.iterate (syrOddStepC c) j (syrOddStepC c x) : ℕ) : ℝ))) := by
            push_cast; ring
      _ = (3 : ℝ) ^ t * (3 * (x : ℝ) + (c : ℝ)) *
            ∏ j ∈ Finset.range t,
              (1 + (c : ℝ) / (3 * ((Nat.iterate (syrOddStepC c) j (syrOddStepC c x) : ℕ) : ℝ))) := by
            rw [hstep]
      _ = (3 : ℝ) ^ (t + 1) * (x : ℝ) *
            ((1 + (c : ℝ) / (3 * (x : ℝ))) *
              ∏ j ∈ Finset.range t,
                (1 + (c : ℝ) / (3 * ((Nat.iterate (syrOddStepC c) j (syrOddStepC c x) : ℕ) : ℝ)))) := by
            have h3x : (3 : ℝ) * (x : ℝ) + (c : ℝ) =
                (3 : ℝ) * (x : ℝ) * (1 + (c : ℝ) / (3 * (x : ℝ))) := by
              field_simp
            rw [pow_succ, h3x]; ring
      _ = (3 : ℝ) ^ (t + 1) * (x : ℝ) *
            ∏ j ∈ Finset.range (t + 1),
              (1 + (c : ℝ) / (3 * ((Nat.iterate (syrOddStepC c) j x : ℕ) : ℝ))) := by
            rw [← hprod_shift]

/-- **Odd-`c` High-Altitude Euler Bound & Dyadic Same-`K` Collision Lock:**
For every `c, t, x, x', x_min : ℕ` with `1 ≤ x` and `1 ≤ x'`:
1. Exact affine identity, lower bound `3 ^ t * x ≤ 2 ^ S * x_t`, and exact real odd-`c` Euler product;
2. Strict upper bound `(∏_{j < t} (1 + c / (3 * x_j))) < θ → 2 ^ S * x_t < θ * 3 ^ t * x`;
3. Dyadic same-`K` lock: colliding trajectories in `[3 ^ t * x_min, 2 * 3 ^ t * x_min)` must share
   the exact same total halving count `(syrHalvingTupleC c t x).sum = (syrHalvingTupleC c t x').sum`. -/
theorem syracuse_high_altitude_euler_bound_and_same_k_lock_odd_c
    (c t x x' x_min : ℕ) (hx : 1 ≤ x) (hx' : 1 ≤ x') :
    (2 ^ (syrHalvingTupleC c t x).sum * Nat.iterate (syrOddStepC c) t x =
        3 ^ t * x + syracuseTupleCC c (syrHalvingTupleC c t x) ∧
      3 ^ t * x ≤ 2 ^ (syrHalvingTupleC c t x).sum * Nat.iterate (syrOddStepC c) t x ∧
      ((2 ^ (syrHalvingTupleC c t x).sum * Nat.iterate (syrOddStepC c) t x : ℕ) : ℝ) =
        (3 : ℝ) ^ t * (x : ℝ) *
          ∏ j ∈ Finset.range t, (1 + (c : ℝ) / (3 * ((Nat.iterate (syrOddStepC c) j x : ℕ) : ℝ)))) ∧
    (∀ θ : ℝ,
      (∏ j ∈ Finset.range t, (1 + (c : ℝ) / (3 * ((Nat.iterate (syrOddStepC c) j x : ℕ) : ℝ)))) < θ →
      ((2 ^ (syrHalvingTupleC c t x).sum * Nat.iterate (syrOddStepC c) t x : ℕ) : ℝ) <
        θ * (3 : ℝ) ^ t * (x : ℝ)) ∧
    (Nat.iterate (syrOddStepC c) t x = Nat.iterate (syrOddStepC c) t x' →
      x_min ≤ x → x_min ≤ x' →
      ((2 ^ (syrHalvingTupleC c t x).sum * Nat.iterate (syrOddStepC c) t x : ℕ) : ℝ) <
        2 * (3 : ℝ) ^ t * (x_min : ℝ) →
      ((2 ^ (syrHalvingTupleC c t x').sum * Nat.iterate (syrOddStepC c) t x' : ℕ) : ℝ) <
        2 * (3 : ℝ) ^ t * (x_min : ℝ) →
      (syrHalvingTupleC c t x).sum = (syrHalvingTupleC c t x').sum) := by
  have heq := syracuse_tuple_affine_eq_c c t x hx
  have heuler := syracuse_euler_product_real_odd_c c t x hx
  refine ⟨⟨heq, by omega, heuler⟩, ?_, ?_⟩
  · intro θ hθ
    rw [heuler]
    have h3x_pos : (0 : ℝ) < (3 : ℝ) ^ t * (x : ℝ) := by positivity
    calc
      (3 : ℝ) ^ t * (x : ℝ) *
          ∏ j ∈ Finset.range t, (1 + (c : ℝ) / (3 * ((Nat.iterate (syrOddStepC c) j x : ℕ) : ℝ)))
          < (3 : ℝ) ^ t * (x : ℝ) * θ := mul_lt_mul_of_pos_left hθ h3x_pos
      _ = θ * (3 : ℝ) ^ t * (x : ℝ) := by ring
  · intro hcoll hxlo hxlo' hhi hhi'
    have heq' := syracuse_tuple_affine_eq_c c t x' hx'
    have hlo : (3 : ℝ) ^ t * (x_min : ℝ) ≤
        ((2 ^ (syrHalvingTupleC c t x).sum * Nat.iterate (syrOddStepC c) t x : ℕ) : ℝ) := by
      have h1 : 3 ^ t * x_min ≤ 2 ^ (syrHalvingTupleC c t x).sum * Nat.iterate (syrOddStepC c) t x := by
        have h2 : 3 ^ t * x_min ≤ 3 ^ t * x := Nat.mul_le_mul_left (3 ^ t) hxlo
        omega
      exact_mod_cast h1
    have hlo' : (3 : ℝ) ^ t * (x_min : ℝ) ≤
        ((2 ^ (syrHalvingTupleC c t x').sum * Nat.iterate (syrOddStepC c) t x' : ℕ) : ℝ) := by
      have h1 : 3 ^ t * x_min ≤ 2 ^ (syrHalvingTupleC c t x').sum * Nat.iterate (syrOddStepC c) t x' := by
        have h2 : 3 ^ t * x_min ≤ 3 ^ t * x' := Nat.mul_le_mul_left (3 ^ t) hxlo'
        omega
      exact_mod_cast h1
    by_contra hne
    have hcast : ∀ a b : ℕ, a < b →
        (2 : ℝ) * ((2 ^ a * Nat.iterate (syrOddStepC c) t x : ℕ) : ℝ) ≤
          ((2 ^ b * Nat.iterate (syrOddStepC c) t x : ℕ) : ℝ) := by
      intro a b hab
      have hnat : 2 * (2 ^ a * Nat.iterate (syrOddStepC c) t x) ≤
          2 ^ b * Nat.iterate (syrOddStepC c) t x := by
        have hpow : 2 * 2 ^ a ≤ 2 ^ b := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by decide) hab
        nlinarith [syrOddStepC_iter_pos (c := c) (t := t) hx]
      exact_mod_cast hnat
    have hdouble : (2 : ℝ) * ((3 : ℝ) ^ t * (x_min : ℝ)) = 2 * (3 : ℝ) ^ t * (x_min : ℝ) := by
      ring
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hstep := hcast _ _ hlt
      rw [← hcoll] at hhi'
      linarith [hlo, hhi', hstep, hdouble]
    · have hstep := hcast _ _ hlt
      have hhi'_x : ((2 ^ (syrHalvingTupleC c t x').sum * Nat.iterate (syrOddStepC c) t x : ℕ) : ℝ) <
          2 * (3 : ℝ) ^ t * (x_min : ℝ) := by
        rw [hcoll]; exact hhi'
      have hlo'_x : (3 : ℝ) ^ t * (x_min : ℝ) ≤
          ((2 ^ (syrHalvingTupleC c t x').sum * Nat.iterate (syrOddStepC c) t x : ℕ) : ℝ) := by
        rw [hcoll]; exact hlo'
      linarith [hlo'_x, hhi, hstep, hdouble]

/-! ## 2. Odd-`c` Concatenation Truncation & `3`-Cubic Ramanujan Annihilation -/

/-- For all `u v : List ℕ`, `c, m, u₀ : ℕ` with `1 ≤ m`, `c % 3 ≠ 0`, and `u₀ % 3 ≠ 0`:
1. Exact concatenation identity and mod-`3 ^ v.length` truncation for `syracuseTupleCC c`;
2. All-depths odd-`c` `3`-cubic Ramanujan exponential-sum annihilation via base-2 LTE. -/
theorem syracuseTupleCC_append_mod_three_pow_and_cubic_annihilation_odd_c
    (u v : List ℕ) (c m u₀ : ℕ) (hm : 1 ≤ m) (hc3 : c % 3 ≠ 0) (hu₀ : u₀ % 3 ≠ 0) :
    (syracuseTupleCC c (u ++ v) =
        3 ^ v.length * syracuseTupleCC c u + 2 ^ u.sum * syracuseTupleCC c v ∧
      syracuseTupleCC c (u ++ v) ≡ 2 ^ u.sum * syracuseTupleCC c v [MOD 3 ^ v.length]) ∧
    (2 ^ (2 * 3 ^ (m - 1)) ≡ 1 [MOD 3 ^ m] ∧
      ∑ s ∈ Finset.range 3,
        Complex.exp
          (2 * Real.pi * Complex.I *
            (((c * u₀ * 2 ^ (s * (2 * 3 ^ (m - 1))) : ℕ) : ℂ) / (3 ^ (m + 1) : ℂ))) = 0) := by
  have hcu₀ : (c * u₀) % 3 ≠ 0 := by
    rw [Nat.mul_mod]
    have hc_cases : c % 3 = 1 ∨ c % 3 = 2 := by omega
    have hu_cases : u₀ % 3 = 1 ∨ u₀ % 3 = 2 := by omega
    rcases hc_cases with hc | hc <;> rcases hu_cases with hu | hu <;> simp [hc, hu]
  have hbase := syracuseTupleC_append_mod_three_pow_and_cubic_annihilation u v m (c * u₀) hm hcu₀
  have happ : syracuseTupleCC c (u ++ v) =
      3 ^ v.length * syracuseTupleCC c u + 2 ^ u.sum * syracuseTupleCC c v := by
    unfold syracuseTupleCC
    rw [hbase.1.1]
    ring
  have hmod : syracuseTupleCC c (u ++ v) ≡ 2 ^ u.sum * syracuseTupleCC c v [MOD 3 ^ v.length] := by
    rw [happ, Nat.ModEq, Nat.mul_add_mod]
  exact ⟨⟨happ, hmod⟩, hbase.2.1, hbase.2.2⟩

/-! ## 3. `c = 3` / `c = 9` Sharpness & `3x + 5` Trap-Cycle Witnesses -/

/-- Sharpness witnesses proving `c % 3 ≠ 0` cannot be dropped from `3`-cubic Ramanujan
annihilation: at `m = 1, u₀ = 1`, `c = 3` yields norm `3` (`≠ 0`) and `c = 9` yields `3` (`≠ 0`). -/
theorem cubic_ramanujan_sum_sharpness_c3 :
    let sumC := fun c : ℕ =>
      ∑ s ∈ Finset.range 3,
        Complex.exp
          (2 * Real.pi * Complex.I * (((c * 1 * 2 ^ (s * (2 * 3 ^ (1 - 1))) : ℕ) : ℂ) / (3 ^ (1 + 1) : ℂ)))
    sumC 3 = 3 * Complex.exp (2 * Real.pi * Complex.I / 3) ∧
      ‖sumC 3‖ = 3 ∧ sumC 3 ≠ 0 ∧ sumC 9 = 3 ∧ sumC 9 ≠ 0 := by
  intro sumC
  have hterm3 : ∀ s ∈ Finset.range 3,
      Complex.exp (2 * Real.pi * Complex.I * (((3 * 1 * 2 ^ (s * (2 * 3 ^ (1 - 1))) : ℕ) : ℂ) /
          (3 ^ (1 + 1) : ℂ))) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hsplit : ∀ k : ℕ, 3 * 1 * 2 ^ (s * 2) = 3 + 9 * k →
        Complex.exp (2 * Real.pi * Complex.I * (((3 * 1 * 2 ^ (s * (2 * 3 ^ (1 - 1))) : ℕ) : ℂ) /
            (3 ^ (1 + 1) : ℂ))) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
      intro k hk
      have hk' : 3 * 1 * 2 ^ (s * (2 * 3 ^ (1 - 1))) = 3 + 9 * k := by simpa using hk
      rw [hk']
      have harg :
          2 * Real.pi * Complex.I * (((3 + 9 * k : ℕ) : ℂ) / (3 ^ (1 + 1) : ℂ)) =
            2 * Real.pi * Complex.I / 3 + (k : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    interval_cases s
    · exact hsplit 0 (by decide)
    · exact hsplit 1 (by decide)
    · exact hsplit 5 (by decide)
  have hs3 : sumC 3 = 3 * Complex.exp (2 * Real.pi * Complex.I / 3) := by
    have hcongr : sumC 3 = ∑ _s ∈ Finset.range 3, Complex.exp (2 * Real.pi * Complex.I / 3) :=
      Finset.sum_congr rfl hterm3
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hnorm3 : ‖sumC 3‖ = 3 := by
    rw [hs3, norm_mul]
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I / 3)‖ = 1 := by
      have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one]; norm_num
  have hne3 : sumC 3 ≠ 0 := fun h => by rw [h, norm_zero] at hnorm3; norm_num at hnorm3
  have hterm9 : ∀ s ∈ Finset.range 3,
      Complex.exp (2 * Real.pi * Complex.I * (((9 * 1 * 2 ^ (s * (2 * 3 ^ (1 - 1))) : ℕ) : ℂ) /
          (3 ^ (1 + 1) : ℂ))) = 1 := by
    intro s _
    have harg :
        2 * Real.pi * Complex.I * (((9 * 1 * 2 ^ (s * (2 * 3 ^ (1 - 1))) : ℕ) : ℂ) /
            (3 ^ (1 + 1) : ℂ)) =
          ((2 ^ (s * 2) : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
      have hpow : 2 * 3 ^ (1 - 1) = 2 := by decide
      rw [hpow]; push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hs9 : sumC 9 = 3 := by
    have hcongr : sumC 9 = ∑ _s ∈ Finset.range 3, (1 : ℂ) :=
      Finset.sum_congr rfl hterm9
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hne9 : sumC 9 ≠ 0 := by rw [hs9]; norm_num
  exact ⟨hs3, hnorm3, hne3, hs9, hne9⟩

/-- Exact `3x + 5` trap-cycle Euler products (`{1}`, `{19, 31, 49}`, `{23, 37, 29}`) plus a
non-trivial distinct-seed `c = 5, t = 2` dyadic same-`K` collision witness (`x = 297, x' = 367`). -/
theorem five_trap_cycles_euler_and_same_k_witness :
    ((∏ j ∈ Finset.range 1, (1 + (5 : ℝ) / (3 * ((Nat.iterate (syrOddStepC 5) j 1 : ℕ) : ℝ)))) = 8 / 3) ∧
    ((∏ j ∈ Finset.range 3, (1 + (5 : ℝ) / (3 * ((Nat.iterate (syrOddStepC 5) j 19 : ℕ) : ℝ)))) = 32 / 27) ∧
    ((∏ j ∈ Finset.range 3, (1 + (5 : ℝ) / (3 * ((Nat.iterate (syrOddStepC 5) j 23 : ℕ) : ℝ)))) = 32 / 27) ∧
    ((297 : ℕ) ≠ 367 ∧
      Nat.iterate (syrOddStepC 5) 2 297 = 13 ∧
      Nat.iterate (syrOddStepC 5) 2 367 = 13 ∧
      ((2 ^ (syrHalvingTupleC 5 2 297).sum * Nat.iterate (syrOddStepC 5) 2 297 : ℕ) : ℝ) <
        2 * (3 : ℝ) ^ 2 * (297 : ℝ) ∧
      ((2 ^ (syrHalvingTupleC 5 2 367).sum * Nat.iterate (syrOddStepC 5) 2 367 : ℕ) : ℝ) <
        2 * (3 : ℝ) ^ 2 * (297 : ℝ) ∧
      (syrHalvingTupleC 5 2 297).sum = 8 ∧
      (syrHalvingTupleC 5 2 297).sum = (syrHalvingTupleC 5 2 367).sum) := by
  have htrap := syrOddStepC_five_trap_cycles_inv
  have h19 : (∏ j ∈ Finset.range 3,
      (1 + (5 : ℝ) / (3 * ((Nat.iterate (syrOddStepC 5) j 19 : ℕ) : ℝ)))) = 32 / 27 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    change (1 + (5 : ℝ) / (3 * (19 : ℝ))) *
      (1 + (5 : ℝ) / (3 * (syrOddStepC 5 19 : ℝ))) *
      (1 + (5 : ℝ) / (3 * (syrOddStepC 5 (syrOddStepC 5 19) : ℝ))) = 32 / 27
    rw [htrap.2.2.1.1, htrap.2.2.1.2.1]
    norm_num
  have h23 : (∏ j ∈ Finset.range 3,
      (1 + (5 : ℝ) / (3 * ((Nat.iterate (syrOddStepC 5) j 23 : ℕ) : ℝ)))) = 32 / 27 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    change (1 + (5 : ℝ) / (3 * (23 : ℝ))) *
      (1 + (5 : ℝ) / (3 * (syrOddStepC 5 23 : ℝ))) *
      (1 + (5 : ℝ) / (3 * (syrOddStepC 5 (syrOddStepC 5 23) : ℝ))) = 32 / 27
    rw [htrap.2.2.2.1.1, htrap.2.2.2.1.2.1]
    norm_num
  have h297_s1 : syrOddStepC 5 297 = 7 := by
    have hv : v2 896 = 7 := by
      have : 896 = 2 ^ 7 * 7 := by decide
      rw [this]; exact v2_pow_two_mul_odd 7 7 (by decide)
    unfold syrOddStepC; simp [hv]
  have h7_s1 : syrOddStepC 5 7 = 13 := by
    have hv : v2 26 = 1 := by
      have : 26 = 2 ^ 1 * 13 := by decide
      rw [this]; exact v2_pow_two_mul_odd 1 13 (by decide)
    unfold syrOddStepC; simp [hv]
  have h367_s1 : syrOddStepC 5 367 = 553 := by
    have hv : v2 1106 = 1 := by
      have : 1106 = 2 ^ 1 * 553 := by decide
      rw [this]; exact v2_pow_two_mul_odd 1 553 (by decide)
    unfold syrOddStepC; simp [hv]
  have h553_s1 : syrOddStepC 5 553 = 13 := by
    have hv : v2 1664 = 7 := by
      have : 1664 = 2 ^ 7 * 13 := by decide
      rw [this]; exact v2_pow_two_mul_odd 7 13 (by decide)
    unfold syrOddStepC; simp [hv]
  have h297_iter : Nat.iterate (syrOddStepC 5) 2 297 = 13 := by
    change syrOddStepC 5 (syrOddStepC 5 297) = 13; rw [h297_s1, h7_s1]
  have h367_iter : Nat.iterate (syrOddStepC 5) 2 367 = 13 := by
    change syrOddStepC 5 (syrOddStepC 5 367) = 13; rw [h367_s1, h553_s1]
  have h297_sum : (syrHalvingTupleC 5 2 297).sum = 8 := by
    change v2 (3 * 297 + 5) + (v2 (3 * syrOddStepC 5 297 + 5) + 0) = 8
    rw [h297_s1]
    have hv1 : v2 896 = 7 := by rw [show 896 = 2 ^ 7 * 7 by decide]; exact v2_pow_two_mul_odd 7 7 (by decide)
    have hv2 : v2 26 = 1 := by rw [show 26 = 2 ^ 1 * 13 by decide]; exact v2_pow_two_mul_odd 1 13 (by decide)
    norm_num [hv1, hv2]
  have h367_sum : (syrHalvingTupleC 5 2 367).sum = 8 := by
    change v2 (3 * 367 + 5) + (v2 (3 * syrOddStepC 5 367 + 5) + 0) = 8
    rw [h367_s1]
    have hv1 : v2 1106 = 1 := by rw [show 1106 = 2 ^ 1 * 553 by decide]; exact v2_pow_two_mul_odd 1 553 (by decide)
    have hv2 : v2 1664 = 7 := by rw [show 1664 = 2 ^ 7 * 13 by decide]; exact v2_pow_two_mul_odd 7 13 (by decide)
    norm_num [hv1, hv2]
  have hhi297 : ((2 ^ (syrHalvingTupleC 5 2 297).sum * Nat.iterate (syrOddStepC 5) 2 297 : ℕ) : ℝ) <
      2 * (3 : ℝ) ^ 2 * (297 : ℝ) := by
    rw [h297_sum, h297_iter]; norm_num
  have hhi367 : ((2 ^ (syrHalvingTupleC 5 2 367).sum * Nat.iterate (syrOddStepC 5) 2 367 : ℕ) : ℝ) <
      2 * (3 : ℝ) ^ 2 * (297 : ℝ) := by
    rw [h367_sum, h367_iter]; norm_num
  have hlock := (syracuse_high_altitude_euler_bound_and_same_k_lock_odd_c 5 2 297 367 297
    (by decide) (by decide)).2.2 (h297_iter.trans h367_iter.symm) le_rfl (by decide) hhi297 hhi367
  exact ⟨by norm_num, h19, h23, by decide, h297_iter, h367_iter, hhi297, hhi367, h297_sum, hlock⟩

/-! ## 4. Principal Declaration (`PT #268`) -/

/-- **PT `#268` (`odd_c_syracuse_euler_same_k_and_cubic_ramanujan_core`):**
Bundles the exact odd-`c` real Euler product, dyadic same-`K` collision lock, concatenation
mod-`3 ^ v.length` truncation, all-depths odd-`c` (`c % 3 ≠ 0`) `3`-cubic Ramanujan annihilation,
`c = 3` / `c = 9` sharpness, `3x + 5` trap-cycle Euler products and same-`K` witness, and
`collatz_conjecture_closed = false`. -/
theorem odd_c_syracuse_euler_same_k_and_cubic_ramanujan_core :
    (∀ (c t x x' x_min : ℕ), 1 ≤ x → 1 ≤ x' →
      ((2 ^ (syrHalvingTupleC c t x).sum * Nat.iterate (syrOddStepC c) t x : ℕ) : ℝ) =
        (3 : ℝ) ^ t * (x : ℝ) *
          ∏ j ∈ Finset.range t, (1 + (c : ℝ) / (3 * ((Nat.iterate (syrOddStepC c) j x : ℕ) : ℝ))) ∧
      (Nat.iterate (syrOddStepC c) t x = Nat.iterate (syrOddStepC c) t x' →
        x_min ≤ x → x_min ≤ x' →
        ((2 ^ (syrHalvingTupleC c t x).sum * Nat.iterate (syrOddStepC c) t x : ℕ) : ℝ) <
          2 * (3 : ℝ) ^ t * (x_min : ℝ) →
        ((2 ^ (syrHalvingTupleC c t x').sum * Nat.iterate (syrOddStepC c) t x' : ℕ) : ℝ) <
          2 * (3 : ℝ) ^ t * (x_min : ℝ) →
        (syrHalvingTupleC c t x).sum = (syrHalvingTupleC c t x').sum)) ∧
    (∀ (u v : List ℕ) (c m u₀ : ℕ), 1 ≤ m → c % 3 ≠ 0 → u₀ % 3 ≠ 0 →
      syracuseTupleCC c (u ++ v) ≡ 2 ^ u.sum * syracuseTupleCC c v [MOD 3 ^ v.length] ∧
      ∑ s ∈ Finset.range 3,
        Complex.exp
          (2 * Real.pi * Complex.I *
            (((c * u₀ * 2 ^ (s * (2 * 3 ^ (m - 1))) : ℕ) : ℂ) / (3 ^ (m + 1) : ℂ))) = 0) ∧
    (∃ z : ℂ, z = ∑ s ∈ Finset.range 3,
        Complex.exp
          (2 * Real.pi * Complex.I * (((3 * 1 * 2 ^ (s * (2 * 3 ^ (1 - 1))) : ℕ) : ℂ) / (3 ^ (1 + 1) : ℂ))) ∧
      ‖z‖ = 3 ∧ z ≠ 0) ∧
    ((∏ j ∈ Finset.range 3, (1 + (5 : ℝ) / (3 * ((Nat.iterate (syrOddStepC 5) j 19 : ℕ) : ℝ)))) = 32 / 27 ∧
      (∏ j ∈ Finset.range 3, (1 + (5 : ℝ) / (3 * ((Nat.iterate (syrOddStepC 5) j 23 : ℕ) : ℝ)))) = 32 / 27 ∧
      (syrHalvingTupleC 5 2 297).sum = (syrHalvingTupleC 5 2 367).sum) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun c t x x' x_min hx hx' =>
     let h := syracuse_high_altitude_euler_bound_and_same_k_lock_odd_c c t x x' x_min hx hx'
     ⟨h.1.2.2, h.2.2⟩,
   fun u v c m u₀ hm hc3 hu₀ =>
     let h := syracuseTupleCC_append_mod_three_pow_and_cubic_annihilation_odd_c u v c m u₀ hm hc3 hu₀
     ⟨h.1.2, h.2.2⟩,
   ⟨_, rfl, cubic_ramanujan_sum_sharpness_c3.2.1, cubic_ramanujan_sum_sharpness_c3.2.2.1⟩,
   ⟨five_trap_cycles_euler_and_same_k_witness.2.1,
    five_trap_cycles_euler_and_same_k_witness.2.2.1,
    five_trap_cycles_euler_and_same_k_witness.2.2.2.2.2.2.2.2.2⟩,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCSyracuseEulerAndCubicCore

/- APAF Bioinformatics | OddCSyracuseEulerAndCubicCore.lean | Approved | 2026-12-26 -/
