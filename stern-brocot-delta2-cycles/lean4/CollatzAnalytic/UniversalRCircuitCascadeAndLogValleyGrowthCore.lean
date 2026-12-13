/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore

/-!
# Universal `r`-Circuit Valley Cascade, Effective Finiteness, & `log m` Growth (`Track 40C`)

Closes the finite-`r` / non-constant-`r` cycle gap left open at Track 39C (`r = 1`) for ALL
scale-matched primitive Collatz cycles (`c = 1`, `1 < x_t`):

1. **`min_elem_mem_cycleValleys`:**
   Every global minimum `t_min` along a scale-matched primitive affine `3x + c` cycle must be a
   local valley (`a_{prev(t_min)} ≥ 2`), preventing rising runs into `t_min`.
2. **`scale_matched_valley_cascade_step_and_eight_fifths`:**
   Enumerating `V := cycleValleys hm a` (`r := V.card`) cyclically from a global minimum `v_min`
   yields `1 ≤ r ≤ P - m`, `r < m`, exact `2^(k_j + 1) ∥ (x_{v_j} + c)` jumps
   `2^(h_j) * (x_{v_{j+1}} + c) < 3^(h_j) * (x_{v_j} + c)`, pure-integer `(x_{v_{j+1}} + c)^5 < (x_{v_j} + c)^8`,
   exponential cascade `log₂(x_{v_j} + c) ≤ (8 / 5)^j * log₂(x_min + c)`, and the closed-form sum
   `m ≤ (5 / 3) * ((8 / 5)^r - 1) * log₂(x_min + c)`.
3. **`collatz_all_r_circuits_effective_finiteness`:**
   Unconditionally for every fixed `r ≥ 1`, there is an explicit `M₀(r)` such that NO scale-matched
   primitive Collatz (`c = 1`) `r`-circuit of odd length `m ≥ M₀(r)` exists (`m < M₀(r)`).
4. **`collatz_nontrivial_cycle_valley_count_log_growth`:**
   Any scale-matched primitive Collatz cycle satisfies `(8 / 5)^r ≥ 1 + (3 / 5) * m / log₂(x_min + 1)`
   and the `m`-only `Ω(log m)` lower bound `m ≤ (5 / 3) * ((8 / 5)^r - 1) * log₂(C_log * m^10 + 2)`,
   forcing `(cycleValleys hm a).card → ∞` as `m → ∞`, paired with explicit `Foil F2` (`c = 5`)
   `r = 1` (`[19, 31, 49]`) and `r = 2` (`[23, 37, 29]`) counterexamples.
-/

namespace CollatzAnalytic.UniversalRCircuitCascadeAndLogValleyGrowthCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore

/-! ## 1. Cyclic Arithmetic Helpers & Global-Minimum Valley Theorem -/

private def urcShift {m : ℕ} (hm : 1 ≤ m) (t : Fin m) (j : ℕ) : Fin m :=
  ⟨(t.1 + j) % m, Nat.mod_lt _ hm⟩

private def urcNext {m : ℕ} (hm : 1 ≤ m) (t : Fin m) : Fin m :=
  urcShift hm t 1

private def urcPrev {m : ℕ} (hm : 1 ≤ m) (t : Fin m) : Fin m :=
  ⟨(t.1 + m - 1) % m, Nat.mod_lt _ hm⟩

private lemma urc_shift_zero {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    urcShift hm t 0 = t := by
  apply Fin.ext; simp [urcShift, Nat.mod_eq_of_lt t.isLt]

private lemma urc_shift_add {m : ℕ} (hm : 1 ≤ m) (t : Fin m) (j₁ j₂ : ℕ) :
    urcShift hm (urcShift hm t j₁) j₂ = urcShift hm t (j₁ + j₂) := by
  apply Fin.ext
  change ((t.1 + j₁) % m + j₂) % m = (t.1 + (j₁ + j₂)) % m
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma urc_next_prev {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    urcNext hm (urcPrev hm t) = t := by
  apply Fin.ext
  have ht : t.1 < m := t.2
  change ((t.1 + m - 1) % m + 1) % m = t.1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t.1 + m - 1 + 1 = t.1 + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private lemma urc_prev_next {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    urcPrev hm (urcNext hm t) = t := by
  apply Fin.ext
  have ht : t.1 < m := t.2
  change ((t.1 + 1) % m + m - 1) % m = t.1
  rw [show (t.1 + 1) % m + m - 1 = (t.1 + 1) % m + (m - 1) by omega, Nat.add_mod, Nat.mod_mod,
    ← Nat.add_mod, show t.1 + 1 + (m - 1) = t.1 + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt ht]

private lemma urc_shift_m {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    urcShift hm t m = t := by
  apply Fin.ext; simp [urcShift, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

private lemma urc_prev_inj {m : ℕ} (hm : 1 ≤ m) : Function.Injective (urcPrev hm) := by
  intro t₁ t₂ h
  have := congrArg (urcNext hm) h
  rwa [urc_next_prev, urc_next_prev] at this

private lemma urc_shift_offset_eq {m : ℕ} (hm : 1 ≤ m) (v₀ t : Fin m) :
    urcShift hm v₀ ((t.1 + m - v₀.1) % m) = t := by
  apply Fin.ext
  change (v₀.1 + (t.1 + m - v₀.1) % m) % m = t.1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hv0 : v₀.1 < m := v₀.2
  have ht : t.1 < m := t.2
  rw [show v₀.1 + (t.1 + m - v₀.1) = t.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private lemma urc_offset_inj {m : ℕ} (hm : 1 ≤ m) (v₀ : Fin m) :
    Function.Injective (fun t : Fin m => (t.1 + m - v₀.1) % m) := by
  intro t₁ t₂ h
  have hsh := congrArg (urcShift hm v₀) h
  rwa [urc_shift_offset_eq, urc_shift_offset_eq] at hsh

/-- **Global Minimum Is Always a Valley (`Track 40C`):**
On any scale-matched primitive affine `3x + c` cycle (`∀ t, c < x t`), any global minimum
`t_min` belongs to `cycleValleys hm a` (`a_{prev(t_min)} ≥ 2`). -/
theorem min_elem_mem_cycleValleys {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    (t_min : Fin m) (hmin : ∀ t : Fin m, x t_min ≤ x t) :
    t_min ∈ cycleValleys hp.2.2.2.1 a := by
  rcases hp with ⟨_, _, _, hm, _, hprops, hstep⟩
  unfold cycleValleys
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  let prev : Fin m := urcPrev hm t_min
  change 2 ≤ a prev
  by_contra hlt2
  have ha1 : a prev = 1 := by have := (hprops prev).1; omega
  have hst := hstep prev
  have hnp : (⟨(prev.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = t_min := urc_next_prev hm t_min
  rw [ha1, pow_one, hnp] at hst
  have hc_prev := hgt prev
  have hle_prev := hmin prev
  omega

/-! ## 2. Exact Valley Cascade, `8/5` Power Bound, & Closed-Form `m` Ceiling -/

private lemma urc_all_ge2_absurd {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    (hall : ∀ t : Fin m, 2 ≤ a t) : False := by
  have hm := hp.2.2.2.1
  have hstep := hp.2.2.2.2.2.2
  rcases Finset.exists_min_image Finset.univ x ⟨⟨0, hm⟩, Finset.mem_univ _⟩ with ⟨v_min, _, hvmin⟩
  have hst := hstep v_min
  have h2a : 4 ≤ 2 ^ a v_min :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (hall v_min))
  have hmul : 4 * x (urcNext hm v_min) ≤ 2 ^ a v_min * x (urcNext hm v_min) := Nat.mul_le_mul_right _ h2a
  have hnp : (⟨(v_min.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = urcNext hm v_min := rfl
  rw [hnp] at hst
  have hc_min := hgt v_min
  have hle : x v_min ≤ x (urcNext hm v_min) := hvmin (urcNext hm v_min) (Finset.mem_univ _)
  have h4_le : 4 * x (urcNext hm v_min) ≤ 3 * x v_min + c := hmul.trans_eq hst
  omega

private lemma urc_card_valleys_lt_m {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t) :
    (cycleValleys hp.2.2.2.1 a).card < m := by
  have hm := hp.2.2.2.1
  have hle : (cycleValleys hm a).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
  rw [Finset.card_fin] at hle
  by_contra hlt
  have hV_univ : cycleValleys hm a = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_fin]; omega)
  apply urc_all_ge2_absurd x a hp hgt
  intro t
  have hnxt : urcNext hm t ∈ cycleValleys hm a := by rw [hV_univ]; exact Finset.mem_univ _
  have hge := (Finset.mem_filter.mp hnxt).2
  change 2 ≤ a (urcPrev hm (urcNext hm t)) at hge
  rwa [urc_prev_next] at hge

private lemma urc_r_le_P_sub_m {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) :
    (cycleValleys hp.2.2.2.1 a).card ≤ ∑ t : Fin m, a t - m := by
  have hm := hp.2.2.2.1
  have hprops := hp.2.2.2.2.2.1
  let V := cycleValleys hm a
  let PV : Finset (Fin m) := V.image (urcPrev hm)
  have hcard_PV : PV.card = (cycleValleys hm a).card :=
    Finset.card_image_of_injective V (fun _ _ h => urc_prev_inj hm h)
  have hsub_sum : ∑ t ∈ PV, (a t - 1) ≤ ∑ t : Fin m, (a t - 1) :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hPV_lb : PV.card ≤ ∑ t ∈ PV, (a t - 1) := by
    calc PV.card = ∑ _t ∈ PV, 1 := by simp
      _ ≤ ∑ t ∈ PV, (a t - 1) := Finset.sum_le_sum fun t ht => by
          rcases Finset.mem_image.mp ht with ⟨v, hv, rfl⟩
          have hv2 : 2 ≤ a (urcPrev hm v) := (Finset.mem_filter.mp hv).2
          omega
  have hdiff_sum : ∑ t : Fin m, (a t - 1) + m = ∑ t : Fin m, a t := by
    calc ∑ t : Fin m, (a t - 1) + m
        = ∑ t : Fin m, (a t - 1) + ∑ _t : Fin m, 1 := by simp
      _ = ∑ t : Fin m, ((a t - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ t : Fin m, a t := Finset.sum_congr rfl fun t _ => by have := (hprops t).1; omega
  have hle_sum : (cycleValleys hm a).card + m ≤ ∑ t : Fin m, a t := by linarith only [hcard_PV, hPV_lb, hsub_sum, hdiff_sum]
  exact Nat.le_sub_of_add_le hle_sum

private lemma urc_step_cascade_int {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (hc : 1 ≤ c) (hcodd : c % 2 = 1) (hxodd : ∀ t : Fin m, x t % 2 = 1)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x (urcNext hm t) = 3 * x t + c)
    (hgt : ∀ t : Fin m, c < x t)
    (t₀ t_next : Fin m) (k : ℕ) (hones : ∀ j < k, a (urcShift hm t₀ j) = 1)
    (hpeak : 2 ≤ a (urcShift hm t₀ k)) (htn : urcNext hm (urcShift hm t₀ k) = t_next) :
    let h := k + 1
    2 ^ h ≤ x t₀ + c ∧
    2 ^ h * (x t_next + c) < 3 ^ h * (x t₀ + c) ∧
    (x t_next + c) ^ 5 < (x t₀ + c) ^ 8 := by
  have hstep_e : ∀ t : Fin m, 2 ^ (a t) * x (⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩) = 3 * x t + c := hstep
  have hr := rising_run_valley_two_pow_succ_divisibility hm x a hc hcodd hxodd hstep_e t₀ k hones hpeak
  rcases hr with ⟨_, _, hu1, _, hd1, hx0_eq, _, hxn_eq, _⟩
  have hxn_eq' : 2 ^ (a (urcShift hm t₀ k) - 1) * x (⟨((t₀.1 + k) % m + 1) % m, Nat.mod_lt _ hm⟩) + c =
      3 ^ (k + 1) * ((x t₀ + c) / 2 ^ (k + 1)) := hxn_eq
  have htn_eq : (⟨((t₀.1 + k) % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = t_next := by
    dsimp [urcNext, urcShift] at htn; exact htn
  rw [htn_eq] at hxn_eq'
  let h := k + 1
  let d := a (urcShift hm t₀ k) - 1
  let u := (x t₀ + c) / 2 ^ h
  change 2 ^ h ≤ x t₀ + c ∧ 2 ^ h * (x t_next + c) < 3 ^ h * (x t₀ + c) ∧
    (x t_next + c) ^ 5 < (x t₀ + c) ^ 8
  have h2h_le : 2 ^ h ≤ x t₀ + c := by
    rw [hx0_eq]; exact Nat.le_mul_of_pos_right _ hu1
  have h2d_ge : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd1)
  have hxn_lt : x t_next + c < 3 ^ h * u := by
    have hc_lt := hgt t_next
    have hmul : 2 * x t_next ≤ 2 ^ d * x t_next := Nat.mul_le_mul_right _ h2d_ge
    change 2 ^ d * x t_next + c = 3 ^ h * u at hxn_eq'
    omega
  have hmul_lt : 2 ^ h * (x t_next + c) < 3 ^ h * (x t₀ + c) := by
    calc 2 ^ h * (x t_next + c) < 2 ^ h * (3 ^ h * u) :=
          Nat.mul_lt_mul_of_pos_left hxn_lt (pow_pos (by decide) h)
      _ = 3 ^ h * (2 ^ h * u) := by ring
      _ = 3 ^ h * (x t₀ + c) := by rw [← hx0_eq]
  have h5_lt_8 : (x t_next + c) ^ 5 < (x t₀ + c) ^ 8 := by
    have hpow5 : (2 ^ h * (x t_next + c)) ^ 5 < (3 ^ h * (x t₀ + c)) ^ 5 :=
      Nat.pow_lt_pow_left hmul_lt (by decide)
    have h35_le_28 : (3 ^ h) ^ 5 ≤ (2 ^ h) ^ 8 := by
      rw [← pow_mul, ← pow_mul, mul_comm h 5, mul_comm h 8, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) h
    have h23_le : (2 ^ h) ^ 3 ≤ (x t₀ + c) ^ 3 := Nat.pow_le_pow_left h2h_le 3
    have hmul_eq : (2 ^ h) ^ 5 * (x t_next + c) ^ 5 < (2 ^ h) ^ 5 * (x t₀ + c) ^ 8 := by
      calc (2 ^ h) ^ 5 * (x t_next + c) ^ 5
          = (2 ^ h * (x t_next + c)) ^ 5 := (mul_pow _ _ 5).symm
        _ < (3 ^ h * (x t₀ + c)) ^ 5 := hpow5
        _ = (3 ^ h) ^ 5 * (x t₀ + c) ^ 5 := mul_pow _ _ 5
        _ ≤ (2 ^ h) ^ 8 * (x t₀ + c) ^ 5 := Nat.mul_le_mul_right _ h35_le_28
        _ = (2 ^ h) ^ 5 * ((2 ^ h) ^ 3 * (x t₀ + c) ^ 5) := by
            rw [show (8 : ℕ) = 5 + 3 by decide, pow_add]; ring
        _ ≤ (2 ^ h) ^ 5 * ((x t₀ + c) ^ 3 * (x t₀ + c) ^ 5) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h23_le)
        _ = (2 ^ h) ^ 5 * (x t₀ + c) ^ 8 := by rw [← pow_add]
    exact Nat.lt_of_mul_lt_mul_left hmul_eq
  exact ⟨h2h_le, hmul_lt, h5_lt_8⟩

/-- **Scale-Matched Valley Cascade & Closed-Form `(5/3)·((8/5)^r - 1)·log₂(x_min + c)` Ceiling (`Track 40C`):**
Enumerating `V := cycleValleys hm a` (`r = V.card`) cyclically from a global minimum `v_min` gives
`1 ≤ r ≤ P - m`, `r < m`, step jumps `2^(h_j) * (x_{v_{j+1}} + c) < 3^(h_j) * (x_{v_j} + c)`,
pure-integer `(x_{v_{j+1}} + c)^5 < (x_{v_j} + c)^8`, and the explicit geometric bound
`m ≤ (5 / 3) * ((8 / 5)^r - 1) * log₂(x_min + c)`. -/
theorem scale_matched_valley_cascade_step_and_eight_fifths {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let r := V.card
    let P := ∑ t : Fin m, a t
    ∃ v_min : Fin m, ∃ v : ℕ → Fin m, ∃ h : ℕ → ℕ,
      v 0 = v_min ∧
      v_min ∈ V ∧ (∀ t : Fin m, x v_min ≤ x t) ∧
      1 ≤ r ∧ r ≤ P - m ∧ r < m ∧
      (∀ j : ℕ, j < r →
        v j ∈ V ∧ 1 ≤ h j ∧ 2 ^ (h j) ≤ x (v j) + c ∧
        2 ^ (h j) * (x (v (j + 1)) + c) < 3 ^ (h j) * (x (v j) + c) ∧
        (x (v (j + 1)) + c) ^ 5 < (x (v j) + c) ^ 8) ∧
      (∀ j : ℕ, j ≤ r →
        Real.logb 2 ((x (v j) + c : ℕ) : ℝ) ≤ (8 / 5 : ℝ) ^ j * Real.logb 2 ((x v_min + c : ℕ) : ℝ)) ∧
      (m : ℝ) ≤ ((5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ r - 1)) * Real.logb 2 ((x v_min + c : ℕ) : ℝ) := by
  have hm := hp.2.2.2.1
  let V := cycleValleys hm a
  let r := V.card
  let P := ∑ t : Fin m, a t
  rcases Finset.exists_min_image Finset.univ x ⟨⟨0, hm⟩, Finset.mem_univ _⟩ with ⟨v_min, _, hvmin_min⟩
  have hvmin_le : ∀ t : Fin m, x v_min ≤ x t := fun t => hvmin_min t (Finset.mem_univ t)
  have hvmin_mem : v_min ∈ V := min_elem_mem_cycleValleys x a hp hgt v_min hvmin_le
  have hr1 : 1 ≤ r := Finset.Nonempty.card_pos ⟨v_min, hvmin_mem⟩
  have hr_Pm : r ≤ P - m := urc_r_le_P_sub_m x a hp
  have hr_lt_m : r < m := urc_card_valleys_lt_m x a hp hgt
  let pos : Fin m → ℕ := fun t => (t.1 + m - v_min.1) % m
  let S : Finset ℕ := V.image pos
  have hS_card : S.card = r := Finset.card_image_of_injective V (fun _ _ h => urc_offset_inj hm v_min h)
  let e : Fin r ↪o ℕ := S.orderEmbOfFin hS_card
  have he_mem : ∀ k : Fin r, e k ∈ S := fun k => S.orderEmbOfFin_mem hS_card k
  have hpos_v_min : pos v_min = 0 := by
    change (v_min.1 + m - v_min.1) % m = 0
    have : v_min.1 < m := v_min.2
    rw [show v_min.1 + m - v_min.1 = m by omega, Nat.mod_self]
  have hS_img : Finset.univ.image e = S := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩; exact he_mem k
    · rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin, hS_card]
  have h0_mem : 0 ∈ S := Finset.mem_image.mpr ⟨v_min, hvmin_mem, hpos_v_min⟩
  have he0 : e ⟨0, hr1⟩ = 0 := by
    have h0_img : 0 ∈ Finset.univ.image e := hS_img.symm ▸ h0_mem
    rcases Finset.mem_image.mp h0_img with ⟨k, _, hk⟩
    by_cases hk0 : k = ⟨0, hr1⟩
    · subst hk0; exact hk
    · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun hz => hk0 (Fin.ext hz)
      have hlt : (⟨0, hr1⟩ : Fin r) < k := Fin.lt_def.mpr hk_pos
      have := e.strictMono hlt
      omega
  let p : ℕ → ℕ := fun j => if hj : j < r then e ⟨j, hj⟩ else m
  let v : ℕ → Fin m := fun j => urcShift hm v_min (p j)
  let hlen : ℕ → ℕ := fun j => p (j + 1) - p j
  have hp_mono : ∀ j : ℕ, j < r → p j < p (j + 1) ∧ p (j + 1) ≤ m := fun j hj => by
    have hlt_S : ∀ k : Fin r, e k < m := fun k => by
      rcases Finset.mem_image.mp (he_mem k) with ⟨t, _, ht⟩
      rw [← ht]; exact Nat.mod_lt _ hm
    dsimp [p]
    by_cases h1 : j + 1 < r
    · simp only [hj, h1, ↓reduceDIte]
      exact ⟨e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j)), (hlt_S ⟨j + 1, h1⟩).le⟩
    · simp only [hj, h1, ↓reduceDIte]
      exact ⟨hlt_S ⟨j, hj⟩, le_rfl⟩
  have hp0 : p 0 = 0 := by dsimp [p]; split_ifs <;> [exact he0; omega]
  have hv0 : v 0 = v_min := by dsimp [v]; rw [hp0, urc_shift_zero]
  have hvr : v r = v_min := by dsimp [v, p]; split_ifs with hr <;> [exact absurd hr (lt_irrefl r); exact urc_shift_m hm v_min]
  have hv_mem : ∀ j : ℕ, j ≤ r → v j ∈ V := fun j hj => by
    rcases eq_or_lt_of_le hj with rfl | hjlt
    · rw [hvr]; exact hvmin_mem
    · have hpj : p j ∈ S := by dsimp [p]; split_ifs <;> [exact he_mem ⟨j, hjlt⟩; contradiction]
      rcases Finset.mem_image.mp hpj with ⟨t, htV, hpt⟩
      dsimp [v]; rw [← hpt, urc_shift_offset_eq]; exact htV
  have hrun_and_peak : ∀ j (hj : j < r),
      let k := hlen j - 1
      (∀ s < k, a (urcShift hm (v j) s) = 1) ∧
      2 ≤ a (urcShift hm (v j) k) ∧
      urcNext hm (urcShift hm (v j) k) = v (j + 1) := by
    intro j hj
    have hpm := hp_mono j hj
    have hlen1 : 1 ≤ hlen j := by dsimp [hlen]; omega
    let k := hlen j - 1
    have hnext_eq : urcNext hm (urcShift hm (v j) k) = v (j + 1) := by
      dsimp [urcNext, v, k, hlen]
      rw [urc_shift_add, urc_shift_add]
      congr 1
      omega
    have hvj1_mem : v (j + 1) ∈ V := hv_mem (j + 1) hj
    have hpeak : 2 ≤ a (urcShift hm (v j) k) := by
      have ha_prev : 2 ≤ a (urcPrev hm (v (j + 1))) := (Finset.mem_filter.mp hvj1_mem).2
      have hp_eq : urcPrev hm (v (j + 1)) = urcShift hm (v j) k := by
        rw [← hnext_eq, urc_prev_next]
      rwa [hp_eq] at ha_prev
    have hones : ∀ s < k, a (urcShift hm (v j) s) = 1 := fun s hs => by
      by_contra hne1
      have hge2 : 2 ≤ a (urcShift hm (v j) s) := by
        have := (hp.2.2.2.2.2.1 (urcShift hm (v j) s)).1; omega
      let w := urcNext hm (urcShift hm (v j) s)
      have hw_prev : urcPrev hm w = urcShift hm (v j) s := urc_prev_next hm _
      have hw_mem : w ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change 2 ≤ a (urcPrev hm w); rwa [hw_prev]⟩
      have hw_sh : w = urcShift hm v_min (p j + s + 1) := by
        dsimp [w, urcNext, v]
        rw [urc_shift_add, urc_shift_add, add_assoc]
      have hw_lt_m : p j + s + 1 < m := by dsimp [k, hlen] at hs; omega
      have hpos_w : pos w = p j + s + 1 := by
        rw [hw_sh]
        change ((v_min.1 + (p j + s + 1)) % m + m - v_min.1) % m = p j + s + 1
        have hv_lt : v_min.1 < m := v_min.2
        rcases Nat.lt_or_ge (v_min.1 + (p j + s + 1)) m with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt,
            show v_min.1 + (p j + s + 1) + m - v_min.1 = (p j + s + 1) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hw_lt_m]
        · have hmod_sub : (v_min.1 + (p j + s + 1)) % m = v_min.1 + (p j + s + 1) - m := by
            nth_rw 1 [← Nat.add_sub_of_le hge]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_sub, show v_min.1 + (p j + s + 1) - m + m - v_min.1 = p j + s + 1 by omega,
            Nat.mod_eq_of_lt hw_lt_m]
      have hw_S : p j + s + 1 ∈ S := by rw [← hpos_w]; exact Finset.mem_image_of_mem pos hw_mem
      have hw_img : p j + s + 1 ∈ Finset.univ.image e := hS_img.symm ▸ hw_S
      rcases Finset.mem_image.mp hw_img with ⟨q, _, hq⟩
      have hlt_jq : e ⟨j, hj⟩ < e q := by
        have hpj_eq : e ⟨j, hj⟩ = p j := by dsimp [p]; split_ifs; rfl
        rw [hpj_eq, hq]; omega
      have hj_q : j < q.1 := Fin.lt_def.mp ((OrderEmbedding.lt_iff_lt e).mp hlt_jq)
      by_cases hj1 : j + 1 < r
      · have hq_j1 : e q < e ⟨j + 1, hj1⟩ := by
          have hpj1_eq : e ⟨j + 1, hj1⟩ = p (j + 1) := by dsimp [p]; split_ifs; rfl
          rw [hpj1_eq, hq]; dsimp [k, hlen] at hs; omega
        have hq_lt : q.1 < j + 1 := Fin.lt_def.mp ((OrderEmbedding.lt_iff_lt e).mp hq_j1)
        omega
      · have hqr : q.1 < r := q.2
        omega
    exact ⟨hones, hpeak, hnext_eq⟩
  have hstep_all : ∀ j : ℕ, j < r →
      v j ∈ V ∧ 1 ≤ hlen j ∧
      2 ^ (hlen j) ≤ x (v j) + c ∧
      2 ^ (hlen j) * (x (v (j + 1)) + c) < 3 ^ (hlen j) * (x (v j) + c) ∧
      (x (v (j + 1)) + c) ^ 5 < (x (v j) + c) ^ 8 := fun j hj => by
    have hrp := hrun_and_peak j hj
    have hpm := hp_mono j hj
    have hlen1 : 1 ≤ hlen j := by dsimp [hlen]; omega
    have hsc := urc_step_cascade_int hm x a hp.1 hp.2.1 (fun t => (hp.2.2.2.2.2.1 t).2.1)
      hp.2.2.2.2.2.2 hgt (v j) (v (j + 1)) (hlen j - 1) hrp.1 hrp.2.1 hrp.2.2
    rw [show hlen j - 1 + 1 = hlen j by omega] at hsc
    exact ⟨hv_mem j hj.le, hlen1, hsc.1, hsc.2.1, hsc.2.2⟩
  have hlog_pos : ∀ j : ℕ, 0 < Real.logb 2 ((x (v j) + c : ℕ) : ℝ) := fun j => by
    have hc1 := hp.1
    have hgtv := hgt (v j)
    have h3_le : (2 : ℝ) ≤ ((x (v j) + c : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ x (v j) + c)
    exact Real.logb_pos (by norm_num) (by linarith)
  have hlog_casc : ∀ j : ℕ, j ≤ r →
      Real.logb 2 ((x (v j) + c : ℕ) : ℝ) ≤
        (8 / 5 : ℝ) ^ j * Real.logb 2 ((x v_min + c : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero => intro _; rw [pow_zero, one_mul, hv0]
    | succ j ih =>
        intro hj1
        have hj : j < r := by omega
        have hih := ih hj.le
        have hstep58 := (hstep_all j hj).2.2.2.2
        have hA_pos : (0 : ℝ) < ((x (v j) + c : ℕ) : ℝ) := by exact_mod_cast (by have := hp.1; omega : 0 < x (v j) + c)
        have hB_pos : (0 : ℝ) < ((x (v (j + 1)) + c : ℕ) : ℝ) := by exact_mod_cast (by have := hp.1; omega : 0 < x (v (j + 1)) + c)
        have hpowR : ((x (v (j + 1)) + c : ℕ) : ℝ) ^ 5 < ((x (v j) + c : ℕ) : ℝ) ^ 8 := by
          exact_mod_cast hstep58
        have hlogR : Real.log (((x (v (j + 1)) + c : ℕ) : ℝ) ^ 5) <
            Real.log (((x (v j) + c : ℕ) : ℝ) ^ 8) :=
          Real.log_lt_log (by positivity) hpowR
        rw [Real.log_pow, Real.log_pow] at hlogR
        simp only [Nat.cast_ofNat] at hlogR
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hstep_logb : Real.logb 2 ((x (v (j + 1)) + c : ℕ) : ℝ) ≤
            (8 / 5 : ℝ) * Real.logb 2 ((x (v j) + c : ℕ) : ℝ) := by
          rw [Real.logb, Real.logb, div_le_iff₀ hlog2_pos]
          have hle_log : Real.log ((x (v (j + 1)) + c : ℕ) : ℝ) ≤
              (8 / 5 : ℝ) * Real.log ((x (v j) + c : ℕ) : ℝ) := by linarith only [hlogR]
          calc Real.log ((x (v (j + 1)) + c : ℕ) : ℝ) ≤ (8 / 5 : ℝ) * Real.log ((x (v j) + c : ℕ) : ℝ) := hle_log
            _ = ((8 / 5 : ℝ) * (Real.log ((x (v j) + c : ℕ) : ℝ) / Real.log 2)) * Real.log 2 := by
                field_simp [hlog2_pos.ne']
        calc Real.logb 2 ((x (v (j + 1)) + c : ℕ) : ℝ)
            ≤ (8 / 5 : ℝ) * Real.logb 2 ((x (v j) + c : ℕ) : ℝ) := hstep_logb
          _ ≤ (8 / 5 : ℝ) * ((8 / 5 : ℝ) ^ j * Real.logb 2 ((x v_min + c : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hih (by norm_num)
          _ = (8 / 5 : ℝ) ^ (j + 1) * Real.logb 2 ((x v_min + c : ℕ) : ℝ) := by
              rw [pow_succ']; ring
  have hsum_hlen : ∑ j ∈ Finset.range r, hlen j = m := by
    have htele : ∀ N : ℕ, N ≤ r → ∑ j ∈ Finset.range N, (p (j + 1) - p j) = p N := by
      intro N
      induction N with
      | zero => intro _; simp [hp0]
      | succ N ih =>
          intro hN
          have hpm := hp_mono N (by omega)
          rw [Finset.sum_range_succ, ih (by omega)]
          omega
    calc ∑ j ∈ Finset.range r, hlen j = p r := htele r le_rfl
      _ = m := by dsimp [p]; split_ifs with hr <;> [exact absurd hr (lt_irrefl r); rfl]
  have hm_ub : (m : ℝ) ≤ ((5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ r - 1)) * Real.logb 2 ((x v_min + c : ℕ) : ℝ) := by
    have hgeom : ∑ j ∈ Finset.range r, (8 / 5 : ℝ) ^ j = (5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ r - 1) := by
      have hgm := geom_sum_mul (8 / 5 : ℝ) r
      linarith only [hgm]
    have hterm : ∀ j ∈ Finset.range r,
        (hlen j : ℝ) ≤ (8 / 5 : ℝ) ^ j * Real.logb 2 ((x v_min + c : ℕ) : ℝ) := fun j hj => by
      have hjr := Finset.mem_range.mp hj
      have h2h : (2 : ℝ) ^ (hlen j) ≤ ((x (v j) + c : ℕ) : ℝ) := by exact_mod_cast (hstep_all j hjr).2.2.1
      have hlog_h : (hlen j : ℝ) ≤ Real.logb 2 ((x (v j) + c : ℕ) : ℝ) := by
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (hlen j) := by positivity
        have hl : Real.log ((2 : ℝ) ^ (hlen j)) ≤ Real.log ((x (v j) + c : ℕ) : ℝ) :=
          Real.log_le_log hpos2 h2h
        rw [Real.log_pow] at hl
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [Real.logb, le_div_iff₀ hlog2_pos]
        exact hl
      exact hlog_h.trans (hlog_casc j hjr.le)
    calc (m : ℝ) = ((∑ j ∈ Finset.range r, hlen j : ℕ) : ℝ) := by rw [hsum_hlen]
      _ = ∑ j ∈ Finset.range r, (hlen j : ℝ) := by push_cast; rfl
      _ ≤ ∑ j ∈ Finset.range r, (8 / 5 : ℝ) ^ j * Real.logb 2 ((x v_min + c : ℕ) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range r, (8 / 5 : ℝ) ^ j) * Real.logb 2 ((x v_min + c : ℕ) : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ = ((5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ r - 1)) * Real.logb 2 ((x v_min + c : ℕ) : ℝ) := by rw [hgeom]
  exact ⟨v_min, v, hlen, hv0, hvmin_mem, hvmin_le, hr1, hr_Pm, hr_lt_m, hstep_all, hlog_casc, hm_ub⟩

/-! ## 3. Effective Finiteness for ALL `r`-Circuits & `Ω(log m)` Valley-Count Growth -/

private lemma urc_pow10_le_two_pow : ∀ k : ℕ, 60 ≤ k → k ^ 10 ≤ 2 ^ k
  | 0, h => by omega
  | k + 1, h => by
      rcases eq_or_lt_of_le h with h60 | hgt
      · obtain rfl : k = 59 := by omega
        decide
      · have ih := urc_pow10_le_two_pow k (by omega)
        have hstep : (k + 1) ^ 10 ≤ 2 * k ^ 10 := by
          have hk60 : 60 ≤ k := by omega
          have h10_11 : (k + 1 : ℝ) ^ 10 ≤ 2 * (k : ℝ) ^ 10 := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
            have hfrac : (k + 1 : ℝ) / (k : ℝ) ≤ 61 / 60 := by
              rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith [show (60 : ℝ) ≤ k by exact_mod_cast hk60]
            have hpow : ((k + 1 : ℝ) / (k : ℝ)) ^ 10 ≤ (61 / 60 : ℝ) ^ 10 :=
              pow_le_pow_left₀ (by positivity) hfrac 10
            have hnum : (61 / 60 : ℝ) ^ 10 ≤ 2 := by norm_num
            rw [div_pow, div_le_iff₀ (by positivity)] at hpow
            linarith [hpow.trans (mul_le_mul_of_nonneg_right hnum (by positivity))]
          exact_mod_cast h10_11
        calc (k + 1) ^ 10 ≤ 2 * k ^ 10 := hstep
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma urc_cycle_xmin_upper_bound :
    ∃ C₉ : ℝ, 0 < C₉ ∧ ∀ {m : ℕ} (x a : Fin m → ℕ)
      (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (_hgt : ∀ t : Fin m, 1 < x t)
      (v_min : Fin m) (_ : ∀ t : Fin m, x v_min ≤ x t),
      (x v_min : ℝ) ≤ C₉ * ((cycleValleys hp.2.2.2.1 a).card : ℝ) * (2 * (m : ℝ)) ^ 9 := by
  obtain ⟨C₉, hC9_pos, hkap⟩ := primitive_scale_matched_r_valley_geometric_steiner_and_one_circuit
  obtain ⟨C₉', _, hC9'_pos, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨max C₉ C₉', lt_of_lt_of_le hC9_pos (le_max_left _ _), fun {m} x a hp hgt v_min hvmin => ?_⟩
  have hm := hp.2.2.2.1
  have hxa : ∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t := fun t => ⟨by have := hgt t; omega, (hp.2.2.2.2.2.1 t).1⟩
  have hstep := hp.2.2.2.2.2.2
  have hdich := affine_syracuse_trapping_basin_and_product_drift_dichotomy.2 hm x a le_rfl hxa hstep
  have hm_lt_P : m < ∑ t : Fin m, a t := (hdich.2.1 hgt).2.2.1
  have hP_lt_2m : ∑ t : Fin m, a t < 2 * m := (hdich.2.1 hgt).2.2.2.1
  let P := ∑ t : Fin m, a t
  let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
  have hid := steiner_log_sum_identity hm x a le_rfl hgt hstep
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    rw [hid]
    refine Finset.sum_pos (fun t _ => ?_) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hxt_pos : (0 : ℝ) < (x t : ℝ) := by exact_mod_cast (hxa t).1
    exact Real.log_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < 3 * (x t : ℝ))])
  have hm9 := hmeas P m (by omega) hm_lt_P.le
  have hpow9 : ((P : ℝ) ^ (9 : ℝ)) = (P : ℝ) ^ 9 := Real.rpow_natCast (P : ℝ) 9
  rw [hpow9, abs_of_pos hδ_pos] at hm9
  have hkap_v := hkap x a (x v_min) hp hgt ⟨v_min, rfl⟩ hvmin
  have hδ_V : δ < ∑ v ∈ cycleValleys hm a, (1 : ℝ) / (x v : ℝ) := hkap_v.2.2.2.1
  have hsum_V : ∑ v ∈ cycleValleys hm a, (1 : ℝ) / (x v : ℝ) ≤
      ((cycleValleys hm a).card : ℝ) / (x v_min : ℝ) := by
    calc ∑ v ∈ cycleValleys hm a, (1 : ℝ) / (x v : ℝ)
        ≤ ∑ _v ∈ cycleValleys hm a, (1 : ℝ) / (x v_min : ℝ) :=
          Finset.sum_le_sum fun v _ => div_le_div_of_nonneg_left (by norm_num)
            (by exact_mod_cast (hxa v_min).1) (by exact_mod_cast hvmin v)
      _ = ((cycleValleys hm a).card : ℝ) * ((1 : ℝ) / (x v_min : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((cycleValleys hm a).card : ℝ) / (x v_min : ℝ) := by rw [mul_one_div]
  have hxmin_pos : (0 : ℝ) < (x v_min : ℝ) := by exact_mod_cast (hxa v_min).1
  have h1_le : 1 ≤ (C₉' * (P : ℝ) ^ 9) * (((cycleValleys hm a).card : ℝ) / (x v_min : ℝ)) := calc
    (1 : ℝ) ≤ δ * (C₉' * (P : ℝ) ^ 9) := hm9
    _ = (C₉' * (P : ℝ) ^ 9) * δ := by ring
    _ ≤ (C₉' * (P : ℝ) ^ 9) * (((cycleValleys hm a).card : ℝ) / (x v_min : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans hδ_V.le hsum_V) (by positivity)
  have hxmin_le : (x v_min : ℝ) ≤ C₉' * ((cycleValleys hm a).card : ℝ) * (P : ℝ) ^ 9 := by
    rw [show (C₉' * (P : ℝ) ^ 9) * (((cycleValleys hm a).card : ℝ) / (x v_min : ℝ)) =
        (C₉' * ((cycleValleys hm a).card : ℝ) * (P : ℝ) ^ 9) / (x v_min : ℝ) by ring,
      le_div_iff₀ hxmin_pos] at h1_le
    linarith
  have hP_le : (P : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hP_lt_2m.le
  calc (x v_min : ℝ) ≤ C₉' * ((cycleValleys hm a).card : ℝ) * (P : ℝ) ^ 9 := hxmin_le
    _ ≤ (max C₉ C₉') * ((cycleValleys hm a).card : ℝ) * (2 * (m : ℝ)) ^ 9 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hP_le 9) (by positivity) (by positivity)

/-- **Effective Finiteness of ALL Scale-Matched `r`-Circuits (`Track 40C`):**
For EVERY fixed `r ≥ 1`, there exists an explicit `M₀(r)` such that no primitive scale-matched
Collatz (`c = 1`, `∀ t, 1 < x t`) cycle of odd length `m ≥ M₀(r)` has `(cycleValleys hm a).card = r`
(`m < M₀(r)`). -/
theorem collatz_all_r_circuits_effective_finiteness :
    ∀ r : ℕ, 1 ≤ r → ∃ M₀ : ℕ, ∀ (m : ℕ) (x a : Fin m → ℕ)
      (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
      (∀ t : Fin m, 1 < x t) → (cycleValleys hp.2.2.2.1 a).card = r → m < M₀ := by
  obtain ⟨C₉, hC9_pos, hxmin_ub⟩ := urc_cycle_xmin_upper_bound
  intro r hr1
  obtain ⟨K, hK1, hK_ge⟩ : ∃ K : ℕ, 1 ≤ K ∧ (5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ r - 1) ≤ (K : ℝ) :=
    ⟨Nat.ceil ((5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ r - 1)) + 1, by omega,
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)⟩
  obtain ⟨B, hB2, hB_ge⟩ : ∃ B : ℕ, 2 ≤ B ∧ C₉ * (r : ℝ) * (2 : ℝ) ^ 9 + 1 ≤ (B : ℝ) :=
    ⟨Nat.ceil (C₉ * (r : ℝ) * (2 : ℝ) ^ 9) + 2, by omega, by
      have hc := Nat.le_ceil (C₉ * (r : ℝ) * (2 : ℝ) ^ 9)
      push_cast; linarith⟩
  let k₀ : ℕ := max 60 (B * (4 * K) ^ 9)
  refine ⟨2 * K * k₀ + 2 * K, fun m x a hp hgt hr_eq => ?_⟩
  by_contra hm_ge
  have hm_large : 2 * K * k₀ + 2 * K ≤ m := Nat.le_of_not_lt hm_ge
  have hm1 := hp.2.2.2.1
  rcases scale_matched_valley_cascade_step_and_eight_fifths x a hp hgt with
    ⟨v_min, _, _, _, _, hvmin_le, _, _, _, _, _, hm_logb⟩
  have hx_ub := hxmin_ub x a hp hgt v_min hvmin_le
  rw [hr_eq] at hx_ub hm_logb
  have hx_pos : (0 : ℝ) < ((x v_min + 1 : ℕ) : ℝ) := by positivity
  have hlog_ge : (m : ℝ) / (K : ℝ) ≤ Real.logb 2 ((x v_min + 1 : ℕ) : ℝ) := by
    have hlogb_nn : 0 ≤ Real.logb 2 ((x v_min + 1 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ ((x v_min + 1 : ℕ) : ℝ) := by exact_mod_cast (by have := hgt v_min; omega : 2 ≤ x v_min + 1)
      exact (Real.logb_pos (by norm_num) (by linarith)).le
    rw [div_le_iff₀ (by exact_mod_cast hK1)]
    calc (m : ℝ) ≤ ((5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ r - 1)) * Real.logb 2 ((x v_min + 1 : ℕ) : ℝ) := hm_logb
      _ ≤ Real.logb 2 ((x v_min + 1 : ℕ) : ℝ) * (K : ℝ) := by
          rw [mul_comm _ (K : ℝ)]
          exact mul_le_mul_of_nonneg_right hK_ge hlogb_nn
  have h2mK_le : (2 : ℝ) ^ ((m : ℝ) / (K : ℝ)) ≤ ((x v_min + 1 : ℕ) : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num)]
    calc Real.exp (Real.log 2 * ((m : ℝ) / (K : ℝ)))
        ≤ Real.exp (Real.log 2 * Real.logb 2 ((x v_min + 1 : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_ge hlog2_pos.le)
      _ = Real.exp (Real.log ((x v_min + 1 : ℕ) : ℝ)) := by
          rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
      _ = ((x v_min + 1 : ℕ) : ℝ) := Real.exp_log hx_pos
  let k := m / (2 * K)
  have hk_ge : k₀ ≤ k := by
    dsimp [k]
    refine (Nat.le_div_iff_mul_le (by omega : 0 < 2 * K)).mpr ?_
    nlinarith only [hm_large]
  have hk60 : 60 ≤ k := le_trans (le_max_left _ _) hk_ge
  have hk_B : B * (4 * K) ^ 9 ≤ k := le_trans (le_max_right _ _) hk_ge
  have h2k_div : (2 * k : ℝ) ≤ (m : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hK1)]
    have hkm : 2 * k * K ≤ m := by
      calc 2 * k * K = (2 * K) * k := by ring
        _ ≤ m := Nat.mul_div_le m (2 * K)
    exact_mod_cast hkm
  have hm_lt_4Kk : m < 4 * K * k := by
    have hdiv : m < 2 * K * (k + 1) := by
      have hm_eq := Nat.div_add_mod m (2 * K)
      have hmod := Nat.mod_lt m (by omega : 0 < 2 * K)
      change 2 * K * k + m % (2 * K) = m at hm_eq
      linarith only [hm_eq, hmod]
    have hk1_le : k + 1 ≤ 2 * k := by omega
    calc m < 2 * K * (k + 1) := hdiv
      _ ≤ 2 * K * (2 * k) := Nat.mul_le_mul_left _ hk1_le
      _ = 4 * K * k := by ring
  have hx_Bm : ((x v_min + 1 : ℕ) : ℝ) ≤ (B : ℝ) * (m : ℝ) ^ 9 := calc
    ((x v_min + 1 : ℕ) : ℝ) = (x v_min : ℝ) + 1 := by push_cast; rfl
    _ ≤ C₉ * (r : ℝ) * (2 * (m : ℝ)) ^ 9 + 1 := by linarith
    _ = (C₉ * (r : ℝ) * (2 : ℝ) ^ 9) * (m : ℝ) ^ 9 + 1 := by rw [mul_pow]; ring
    _ ≤ (C₉ * (r : ℝ) * (2 : ℝ) ^ 9) * (m : ℝ) ^ 9 + 1 * (m : ℝ) ^ 9 := by
        have h1m : (1 : ℝ) ≤ (m : ℝ) ^ 9 := by exact_mod_cast Nat.one_le_pow 9 m hm1
        linarith
    _ = (C₉ * (r : ℝ) * (2 : ℝ) ^ 9 + 1) * (m : ℝ) ^ 9 := by ring
    _ ≤ (B : ℝ) * (m : ℝ) ^ 9 := mul_le_mul_of_nonneg_right hB_ge (by positivity)
  have h2pow_le : (2 : ℝ) ^ (2 * k) ≤ (B : ℝ) * (m : ℝ) ^ 9 := calc
    (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ ((2 * k : ℕ) : ℝ) := (Real.rpow_natCast 2 (2 * k)).symm
    _ ≤ (2 : ℝ) ^ ((m : ℝ) / (K : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast; exact h2k_div
    _ ≤ ((x v_min + 1 : ℕ) : ℝ) := h2mK_le
    _ ≤ (B : ℝ) * (m : ℝ) ^ 9 := hx_Bm
  have hnat_le : 2 ^ (2 * k) ≤ B * m ^ 9 := by exact_mod_cast h2pow_le
  have hnat_lt : B * m ^ 9 < 2 ^ (2 * k) := calc
    B * m ^ 9 ≤ B * (4 * K * k) ^ 9 := Nat.mul_le_mul_left B (Nat.pow_le_pow_left hm_lt_4Kk.le 9)
    _ = (B * (4 * K) ^ 9) * k ^ 9 := by rw [mul_pow]; ring
    _ ≤ k * k ^ 9 := Nat.mul_le_mul_right _ hk_B
    _ = k ^ 10 := by rw [show k ^ 10 = k * k ^ 9 by ring]
    _ ≤ 2 ^ k := urc_pow10_le_two_pow k hk60
    _ < 2 ^ k * 2 ^ k := by
        have h2k_gt1 : 1 < 2 ^ k := lt_of_lt_of_le (by decide : 1 < 2 ^ 60) (Nat.pow_le_pow_right (by decide) hk60)
        nlinarith only [h2k_gt1, show 1 ≤ 2 ^ k by omega]
    _ = 2 ^ (2 * k) := by rw [← pow_add, show k + k = 2 * k by ring]
  exact absurd (hnat_le.trans_lt hnat_lt) (lt_irrefl _)

/-- **`Ω(log m)` Growth of Cycle Valleys & Scale-Matched `Foil F2` Multi-Circuit Contrast (`Track 40C`):**
1. Any scale-matched primitive Collatz cycle (`c = 1`, `∀ t, 1 < x t`) satisfies:
   * `(8/5)^r ≥ 1 + (3/5) * m / log₂(x_min + 1)`, and
   * the `m`-only lower bound `m ≤ (5/3) * ((8/5)^r - 1) * log₂(C_log * m^10 + 2)`, forcing
     `(cycleValleys hp.2.2.2.1 a).card → ∞` as `m → ∞` (`∀ R₀, ∃ M₀, M₀ ≤ m → R₀ < r`).
2. `Foil F2` (`c = 5`) escapes BOTH `r = 1` (`[19, 31, 49]`) and `r = 2` (`[23, 37, 29]`) at `m = 3`. -/
theorem collatz_nontrivial_cycle_valley_count_log_growth :
    (∃ C_log : ℝ, 0 < C_log ∧
      (∀ (m : ℕ) (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
        (_hgt : ∀ t : Fin m, 1 < x t) (x_min : ℕ),
        (∃ t₀ : Fin m, x t₀ = x_min) → (∀ t : Fin m, x_min ≤ x t) →
        let r := (cycleValleys hp.2.2.2.1 a).card
        (1 : ℝ) + (3 / 5 : ℝ) * (m : ℝ) / Real.logb 2 ((x_min + 1 : ℕ) : ℝ) ≤ (8 / 5 : ℝ) ^ r ∧
        (m : ℝ) ≤ ((5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ r - 1)) * Real.logb 2 (C_log * (m : ℝ) ^ 10 + 2)) ∧
      (∀ R₀ : ℕ, ∃ M₀ : ℕ, ∀ (m : ℕ) (x a : Fin m → ℕ)
        (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
        (∀ t : Fin m, 1 < x t) → M₀ ≤ m → R₀ < (cycleValleys hp.2.2.2.1 a).card)) ∧
    (∃ hp₁ : IsPrimitiveAffineSyracuseCycle 5 3 ![19, 31, 49] ![1, 1, 3],
      (∀ t : Fin 3, 5 < ![19, 31, 49] t) ∧ (cycleValleys hp₁.2.2.2.1 ![1, 1, 3]).card = 1) ∧
    (∃ hp₂ : IsPrimitiveAffineSyracuseCycle 5 3 ![23, 37, 29] ![1, 2, 2],
      (∀ t : Fin 3, 5 < ![23, 37, 29] t) ∧ (cycleValleys hp₂.2.2.2.1 ![1, 2, 2]).card = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C₉, hC9_pos, hxmin_ub⟩ := urc_cycle_xmin_upper_bound
    let C_log : ℝ := C₉ * (2 : ℝ) ^ 9 + 1
    refine ⟨C_log, by positivity, ?_, ?_⟩
    · intro m x a hp hgt x_min ⟨t_min, htm⟩ hmin
      dsimp only
      rcases scale_matched_valley_cascade_step_and_eight_fifths x a hp hgt with
        ⟨v_min, _, _, _, _, hvmin_le, _, _, hr_lt_m, _, _, hm_logb⟩
      have hx_eq : x v_min = x_min := le_antisymm (hvmin_le t_min |>.trans_eq htm) (hmin v_min)
      rw [hx_eq] at hm_logb
      have hx_ub := hxmin_ub x a hp hgt v_min hvmin_le
      rw [hx_eq] at hx_ub
      have hx2 : 2 ≤ x_min + 1 := by have := hgt t_min; omega
      have hlogb_pos : 0 < Real.logb 2 ((x_min + 1 : ℕ) : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast hx2)
      have h85_lb : (1 : ℝ) + (3 / 5 : ℝ) * (m : ℝ) / Real.logb 2 ((x_min + 1 : ℕ) : ℝ) ≤
          (8 / 5 : ℝ) ^ (cycleValleys hp.2.2.2.1 a).card := by
        have hm_div : (3 / 5 : ℝ) * (m : ℝ) / Real.logb 2 ((x_min + 1 : ℕ) : ℝ) ≤
            (8 / 5 : ℝ) ^ (cycleValleys hp.2.2.2.1 a).card - 1 := by
          rw [div_le_iff₀ hlogb_pos]
          linarith only [hm_logb]
        linarith
      have hx_clog : ((x_min + 1 : ℕ) : ℝ) ≤ C_log * (m : ℝ) ^ 10 + 2 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hp.2.2.2.1
        have hr_m : ((cycleValleys hp.2.2.2.1 a).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr_lt_m.le
        calc ((x_min + 1 : ℕ) : ℝ) = (x_min : ℝ) + 1 := by push_cast; rfl
          _ ≤ C₉ * ((cycleValleys hp.2.2.2.1 a).card : ℝ) * (2 * (m : ℝ)) ^ 9 + 1 := by linarith
          _ = (C₉ * (2 : ℝ) ^ 9) * (((cycleValleys hp.2.2.2.1 a).card : ℝ) * (m : ℝ) ^ 9) + 1 := by
              rw [mul_pow]; ring
          _ ≤ (C₉ * (2 : ℝ) ^ 9) * ((m : ℝ) * (m : ℝ) ^ 9) + 1 := by
              gcongr
          _ = (C₉ * (2 : ℝ) ^ 9) * (m : ℝ) ^ 10 + 1 := by ring
          _ ≤ C_log * (m : ℝ) ^ 10 + 2 := by
              dsimp [C_log]
              have hm10 : 0 ≤ (m : ℝ) ^ 10 := by positivity
              linarith
      have hlog_mono : Real.logb 2 ((x_min + 1 : ℕ) : ℝ) ≤ Real.logb 2 (C_log * (m : ℝ) ^ 10 + 2) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [Real.logb, Real.logb]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < x_min + 1)) hx_clog) hlog2_pos.le
      have h85_pos : 0 ≤ (5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ (cycleValleys hp.2.2.2.1 a).card - 1) := by
        have : (1 : ℝ) ≤ (8 / 5 : ℝ) ^ (cycleValleys hp.2.2.2.1 a).card := one_le_pow₀ (by norm_num)
        linarith
      exact ⟨h85_lb, hm_logb.trans (mul_le_mul_of_nonneg_left hlog_mono h85_pos)⟩
    · intro R₀
      let M_fn : ℕ → ℕ := fun r =>
        if hr : 1 ≤ r then (collatz_all_r_circuits_effective_finiteness r hr).choose else 0
      refine ⟨(Finset.Icc 1 R₀).sup M_fn + 1, fun m x a hp hgt hm_ge => ?_⟩
      rcases scale_matched_valley_cascade_step_and_eight_fifths x a hp hgt with
        ⟨_, _, _, _, _, _, hr1, _, _, _, _, _⟩
      by_contra hle
      have hrmem : (cycleValleys hp.2.2.2.1 a).card ∈ Finset.Icc 1 R₀ :=
        Finset.mem_Icc.mpr ⟨hr1, Nat.le_of_not_lt hle⟩
      have hM_le := Finset.le_sup (f := M_fn) hrmem
      have hspec := (collatz_all_r_circuits_effective_finiteness (cycleValleys hp.2.2.2.1 a).card hr1).choose_spec
        m x a hp hgt rfl
      have hM_eq : M_fn (cycleValleys hp.2.2.2.1 a).card =
          (collatz_all_r_circuits_effective_finiteness (cycleValleys hp.2.2.2.1 a).card hr1).choose := by
        dsimp [M_fn]; split_ifs; rfl
      omega
  · refine ⟨⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
    · intro t; fin_cases t <;> decide
    · intro t; fin_cases t <;> decide
    · intro t; fin_cases t <;> decide
    · decide
  · refine ⟨⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
    · intro t; fin_cases t <;> decide
    · intro t; fin_cases t <;> decide
    · intro t; fin_cases t <;> decide
    · decide

end CollatzAnalytic.UniversalRCircuitCascadeAndLogValleyGrowthCore

-- APAF Bioinformatics | UniversalRCircuitCascadeAndLogValleyGrowthCore.lean | Approved | 2026-12-13
