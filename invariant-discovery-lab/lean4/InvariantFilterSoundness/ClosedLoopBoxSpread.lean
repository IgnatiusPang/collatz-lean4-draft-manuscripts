/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic
import InvariantFilterSoundness.CarryPolyFoundations
import InvariantFilterSoundness.CuttingPlaneMahlerIntegralityGate
import InvariantFilterSoundness.BiRadixFrobeniusHankel
import InvariantFilterSoundness.PhantomGateSoundness
import InvariantFilterSoundness.MultiRootSpectralRigidity
import InvariantFilterSoundness.ClosedLoopBiRadixCore
import InvariantFilterSoundness.ClosedLoopParityCarry

/-!
# Track 5A Polynomial-Height `3`-Adic Box Embedding (`ClosedLoopBoxSpread`)

Declaration 5 (`polynomial_height_cycle_three_adic_box_embedding`) and strict `3`-adic Cantor
box / zig-zag segment product-spread helpers.
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

/-! ## Declaration 5: Polynomial-Height `3`-Adic Box Embedding & Zig-Zag Segment Spread Lift -/

/-- Strict `3`-adic halving budget `⌊log₂(3^N - 1)⌋`. -/
def strictCantorMaxHalving (N : ℕ) : ℕ :=
  Nat.log 2 (3 ^ N - 1)

/-- Syracuse affine numerator `C_syr(ks)` for halving list `ks`, satisfying
`2^{ks.sum} y_t = 3^{ks.length} y_0 + C_syr(ks)`. -/
def syrTupleCLocal (ks : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range ks.length, 3 ^ (ks.length - 1 - j) * 2 ^ (ks.take j).sum

/-- Residue `((2^ks.sum)⁻¹ * C_syr(ks))` in `ZMod (3^N)`. -/
def cantorBoxState (N : ℕ) (ks : List ℕ) : ZMod (3 ^ N) :=
  ((2 : ZMod (3 ^ N)) ^ ks.sum)⁻¹ * (syrTupleCLocal ks : ZMod (3 ^ N))

/-- `t`-step Syracuse halving tuple starting from `x`. -/
def syrHalvingSeq (t x : ℕ) : List ℕ :=
  List.ofFn fun i : Fin t => padicValNat 2 (3 * syracuseOdd^[i.val] x + 1)

/-- Strict `3`-adic Cantor box membership predicate in `ZMod (3^N)`. -/
def inStrictThreeAdicCantorBox (N : ℕ) (y : ZMod (3 ^ N)) : Prop :=
  ∃ ks : List ℕ, ks.length = N ∧ (∀ k ∈ ks, 1 ≤ k) ∧
    ks.sum ≤ strictCantorMaxHalving N ∧ y = cantorBoxState N ks

private lemma syrHalvingSeq_take_eq {t j x : ℕ} (hj : j ≤ t) :
    (syrHalvingSeq t x).take j = syrHalvingSeq j x := by
  apply List.ext_getElem
  · simp [syrHalvingSeq]; omega
  · intro i hi1 hi2
    simp [syrHalvingSeq]

private lemma syrTupleCLocal_step_eq (t x : ℕ) (hx : 1 ≤ x) :
    2 ^ (syrHalvingSeq t x).sum * syracuseOdd^[t] x =
      3 ^ t * x + syrTupleCLocal (syrHalvingSeq t x) := by
  induction t with
  | zero =>
    simp [syrHalvingSeq, syrTupleCLocal]
  | succ t ih =>
    have hlen : (syrHalvingSeq t x).length = t := by simp [syrHalvingSeq]
    have hlen1 : (syrHalvingSeq (t + 1) x).length = t + 1 := by simp [syrHalvingSeq]
    have htake_t : (syrHalvingSeq (t + 1) x).take t = syrHalvingSeq t x :=
      syrHalvingSeq_take_eq (le_of_eq rfl |>.trans (Nat.le_succ t))
    have hsum_succ : (syrHalvingSeq (t + 1) x).sum =
        (syrHalvingSeq t x).sum + padicValNat 2 (3 * syracuseOdd^[t] x + 1) := by
      have hdrop : syrHalvingSeq (t + 1) x =
          syrHalvingSeq t x ++ [padicValNat 2 (3 * syracuseOdd^[t] x + 1)] := by
        apply List.ext_getElem
        · simp [syrHalvingSeq]
        · intro i hi1 hi2
          simp only [syrHalvingSeq, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
            List.getElem_singleton]
          split_ifs with hlt
          · rfl
          · have hit : i = t := by simp [syrHalvingSeq] at hi1; omega
            subst hit; rfl
      rw [hdrop, List.sum_append, List.sum_singleton]
    have hC_succ : syrTupleCLocal (syrHalvingSeq (t + 1) x) =
        3 * syrTupleCLocal (syrHalvingSeq t x) + 2 ^ (syrHalvingSeq t x).sum := by
      dsimp [syrTupleCLocal]
      rw [hlen1, hlen, Finset.sum_range_succ, htake_t, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj_lt : j < t := Finset.mem_range.mp hj
      have hsub : t - j = (t - 1 - j) + 1 := by omega
      rw [syrHalvingSeq_take_eq (by omega), syrHalvingSeq_take_eq (by omega), hsub, pow_succ']
      ring
    have hyt_pos : 1 ≤ syracuseOdd^[t] x := by
      clear * - hx
      induction t with
      | zero => exact hx
      | succ t ih => rw [Function.iterate_succ_apply']; exact syracuseOdd_pos' ih
    have hstep_t : 2 ^ padicValNat 2 (3 * syracuseOdd^[t] x + 1) * syracuseOdd^[t + 1] x =
        3 * syracuseOdd^[t] x + 1 := by
      rw [Function.iterate_succ_apply']
      exact two_pow_padicVal_mul_syracuseOdd hyt_pos
    rw [hsum_succ, hC_succ, pow_add, mul_assoc, hstep_t]
    calc 2 ^ (syrHalvingSeq t x).sum * (3 * syracuseOdd^[t] x + 1)
        = 3 * (2 ^ (syrHalvingSeq t x).sum * syracuseOdd^[t] x) + 2 ^ (syrHalvingSeq t x).sum := by ring
      _ = 3 * (3 ^ t * x + syrTupleCLocal (syrHalvingSeq t x)) + 2 ^ (syrHalvingSeq t x).sum := by
          rw [ih]
      _ = 3 ^ (t + 1) * x + (3 * syrTupleCLocal (syrHalvingSeq t x) + 2 ^ (syrHalvingSeq t x).sum) := by
          rw [pow_succ']; ring

private lemma syrTupleCLocal_not_dvd_three (ks : List ℕ) (hne : ks ≠ []) :
    ¬ 3 ∣ syrTupleCLocal ks := by
  have hlen : 1 ≤ ks.length := List.length_pos_of_ne_nil hne
  have hm1 : ks.length = (ks.length - 1) + 1 := by omega
  dsimp [syrTupleCLocal]
  have hsplit : (∑ j ∈ Finset.range ks.length, 3 ^ (ks.length - 1 - j) * 2 ^ (ks.take j).sum) =
      (∑ j ∈ Finset.range (ks.length - 1), 3 ^ (ks.length - 1 - j) * 2 ^ (ks.take j).sum) +
        2 ^ (ks.take (ks.length - 1)).sum := by
    conv_lhs => rw [hm1, Finset.sum_range_succ]
    simp
  rw [hsplit]
  have h3_sum : 3 ∣ ∑ j ∈ Finset.range (ks.length - 1),
      3 ^ (ks.length - 1 - j) * 2 ^ (ks.take j).sum := by
    refine Finset.dvd_sum ?_
    intro j hj
    have hj_lt : j < ks.length - 1 := Finset.mem_range.mp hj
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
  intro hdvd
  have h2dvd : 3 ∣ 2 ^ (ks.take (ks.length - 1)).sum := (Nat.dvd_add_right h3_sum).mp hdvd
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2dvd
  omega

private lemma syr_telescoping_prod_local :
    ∀ (t x : ℕ), 1 ≤ x →
      2 ^ (syrHalvingSeq t x).sum *
          (∏ r ∈ Finset.range t, syracuseOdd^[r + 1] x) =
        ∏ r ∈ Finset.range t, (3 * syracuseOdd^[r] x + 1) := by
  intro t
  induction t with
  | zero => intro x _; simp [syrHalvingSeq]
  | succ t ih =>
    intro x hx
    have hx1 : 1 ≤ syracuseOdd x := syracuseOdd_pos' hx
    have hih := ih (syracuseOdd x) hx1
    have hdy := two_pow_padicVal_mul_syracuseOdd hx
    have hseq : syrHalvingSeq (t + 1) x =
        padicValNat 2 (3 * x + 1) :: syrHalvingSeq t (syracuseOdd x) := by
      apply List.ext_getElem
      · simp [syrHalvingSeq]
      · intro i hi1 hi2
        cases i with
        | zero => simp [syrHalvingSeq]
        | succ i =>
          simp only [syrHalvingSeq, List.getElem_cons_succ, List.getElem_ofFn,
            Function.iterate_succ_apply]
    have hprod_y : (∏ r ∈ Finset.range (t + 1), syracuseOdd^[r + 1] x) =
        syracuseOdd x * ∏ r ∈ Finset.range t, syracuseOdd^[r + 1] (syracuseOdd x) := by
      rw [Finset.prod_range_succ']
      simp [Function.iterate_succ_apply, mul_comm]
    have hprod_rhs : (∏ r ∈ Finset.range (t + 1), (3 * syracuseOdd^[r] x + 1)) =
        (3 * x + 1) * ∏ r ∈ Finset.range t, (3 * syracuseOdd^[r] (syracuseOdd x) + 1) := by
      rw [Finset.prod_range_succ']
      simp [Function.iterate_succ_apply, mul_comm]
    rw [hseq, List.sum_cons, pow_add, hprod_y, hprod_rhs]
    calc (2 ^ padicValNat 2 (3 * x + 1) * 2 ^ (syrHalvingSeq t (syracuseOdd x)).sum) *
          (syracuseOdd x * ∏ r ∈ Finset.range t, syracuseOdd^[r + 1] (syracuseOdd x))
        = (2 ^ padicValNat 2 (3 * x + 1) * syracuseOdd x) *
            (2 ^ (syrHalvingSeq t (syracuseOdd x)).sum *
              ∏ r ∈ Finset.range t, syracuseOdd^[r + 1] (syracuseOdd x)) := by ring
      _ = (3 * x + 1) * ∏ r ∈ Finset.range t, (3 * syracuseOdd^[r] (syracuseOdd x) + 1) := by
            rw [hdy, hih]

private lemma syr_prod_shift_local (t x : ℕ) :
    x * (∏ r ∈ Finset.range t, syracuseOdd^[r + 1] x) =
      syracuseOdd^[t] x * (∏ r ∈ Finset.range t, syracuseOdd^[r] x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih]
    ring

/-- **Declaration 5 (`polynomial_height_cycle_three_adic_box_embedding`):**
1. For `S ≥ 2` and `A : ℕ`, `N = Nat.ceil (((A : ℝ) + 1) * Real.logb 3 S)` satisfies
   `1 ≤ N` and `S^A < 3^N`.
2. For any positive cycle/orbit `x : ℕ → ℕ` with `∀ t, 1 ≤ x t ∧ x t ≤ x_max`, `x_max ≤ S^A`,
   and `S^A < 3^N`, every state embeds injectively into `[1, 3^N)` (zero modular wrap-around in
   `ZMod (3^N)`).
3. **General Non-Monotone Zig-Zag Segment Product-Spread Lifting:** Along any `N_star`-step odd
   Syracuse segment `y 0 = x_min → ... → y N_star = x_max` (without requiring step-by-step
   `y r < y (r + 1)` monotonicity), the product-spread condition
   `x_min * ∏ (3 * y r + 1) < 3^N_star * x_max * ∏ y r` forces `2^{K_star} < 3^{N_star}`,
   `K_star ≤ strictCantorMaxHalving N_star`, `(x_max : ZMod (3^N_star)) ∈ inStrictThreeAdicCantorBox`,
   and `IsUnit (x_max : ZMod (3^N_star))` (in particular `¬ (3 ∣ x_max)`). -/
theorem polynomial_height_cycle_three_adic_box_embedding :
    (∀ (S A : ℕ), 2 ≤ S →
      let N := Nat.ceil (((A : ℝ) + 1) * Real.logb 3 S)
      1 ≤ N ∧ S ^ A < 3 ^ N) ∧
    (∀ (S A N x_max : ℕ) (x : ℕ → ℕ),
      S ^ A < 3 ^ N →
      (∀ t, 1 ≤ x t ∧ x t ≤ x_max) →
      x_max ≤ S ^ A →
      (∀ t, 1 ≤ x t ∧ x t < 3 ^ N) ∧
      (∀ t, ((x t : ℕ) : ZMod (3 ^ N)).val = x t) ∧
      (∀ t₁ t₂, ((x t₁ : ℕ) : ZMod (3 ^ N)) = ((x t₂ : ℕ) : ZMod (3 ^ N)) ↔ x t₁ = x t₂)) ∧
    (∀ (N_star x_min x_max : ℕ), 1 ≤ N_star →
      let y : ℕ → ℕ := fun r => syracuseOdd^[r] x_min
      x_min % 2 = 1 → 1 ≤ x_min →
      y N_star = x_max →
      x_min * (∏ r ∈ Finset.range N_star, (3 * y r + 1)) <
        3 ^ N_star * x_max * (∏ r ∈ Finset.range N_star, y r) →
      let ks := syrHalvingSeq N_star x_min
      2 ^ ks.sum < 3 ^ N_star ∧
      ks.sum ≤ strictCantorMaxHalving N_star ∧
      inStrictThreeAdicCantorBox N_star (x_max : ZMod (3 ^ N_star)) ∧
      IsUnit (x_max : ZMod (3 ^ N_star))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S A hS N
    have hS1 : (1 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 1 < S)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlogS_pos : 0 < Real.log (S : ℝ) := Real.log_pos hS1
    have hlogb_pos : 0 < Real.logb 3 S := div_pos hlogS_pos hlog3_pos
    have hA_lt : (A : ℝ) * Real.logb 3 S < ((A : ℝ) + 1) * Real.logb 3 S := by nlinarith
    have hpos_val : 0 < ((A : ℝ) + 1) * Real.logb 3 S := mul_pos (by positivity) hlogb_pos
    have hN_ge1 : 1 ≤ N := Nat.ceil_pos.mpr hpos_val
    have hlt_N : (A : ℝ) * Real.logb 3 S < (N : ℝ) := lt_of_lt_of_le hA_lt (Nat.le_ceil _)
    have hSA_eq : (S : ℝ) ^ (A : ℝ) = (3 : ℝ) ^ ((A : ℝ) * Real.logb 3 S) := by
      have h3 : (3 : ℝ) ^ Real.logb 3 S = (S : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
      calc (S : ℝ) ^ (A : ℝ) = ((3 : ℝ) ^ Real.logb 3 S) ^ (A : ℝ) := by rw [h3]
        _ = (3 : ℝ) ^ (Real.logb 3 S * (A : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = (3 : ℝ) ^ ((A : ℝ) * Real.logb 3 S) := by ring_nf
    have hpow_lt : (3 : ℝ) ^ ((A : ℝ) * Real.logb 3 S) < (3 : ℝ) ^ (N : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hlt_N
    have hSA_lt_3N : ((S ^ A : ℕ) : ℝ) < ((3 ^ N : ℕ) : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast (S : ℝ) A, ← Real.rpow_natCast (3 : ℝ) N, hSA_eq]
      exact hpow_lt
    exact ⟨hN_ge1, by exact_mod_cast hSA_lt_3N⟩
  · intro S A N x_max x hSA3N hx hxmax
    have hx_lt : ∀ t, x t < 3 ^ N := fun t => lt_of_le_of_lt ((hx t).2.trans hxmax) hSA3N
    have hne0 : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
    have hval : ∀ t, ((x t : ℕ) : ZMod (3 ^ N)).val = x t := by
      intro t
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hx_lt t)]
    refine ⟨fun t => ⟨(hx t).1, hx_lt t⟩, hval, ?_⟩
    intro t₁ t₂
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rwa [hval t₁, hval t₂] at hv
    · intro h
      rw [h]
  · intro N_star x_min x_max hN y hodd hx_pos hyN hspread ks
    have hy_pos : ∀ r : ℕ, 1 ≤ y r := by
      intro r
      induction r with
      | zero => exact hx_pos
      | succ r ih =>
        dsimp only [y]
        rw [Function.iterate_succ_apply']
        exact syracuseOdd_pos' ih
    have hy_odd : ∀ r : ℕ, y r % 2 = 1 := by
      intro r
      induction r with
      | zero => exact hodd
      | succ r _ =>
        dsimp only [y]
        rw [Function.iterate_succ_apply']
        exact syracuseOdd_odd' (hy_pos r)
    have htel := syr_telescoping_prod_local N_star x_min hx_pos
    have hsh := syr_prod_shift_local N_star x_min
    have hlhs : 2 ^ ks.sum * (x_max * ∏ r ∈ Finset.range N_star, y r) =
        x_min * ∏ r ∈ Finset.range N_star, (3 * y r + 1) := by
      rw [← hyN]
      calc 2 ^ ks.sum * (y N_star * ∏ r ∈ Finset.range N_star, y r)
          = 2 ^ ks.sum * (x_min * ∏ r ∈ Finset.range N_star, y (r + 1)) := by rw [← hsh]
        _ = x_min * (2 ^ ks.sum * ∏ r ∈ Finset.range N_star, y (r + 1)) := by ring
        _ = x_min * ∏ r ∈ Finset.range N_star, (3 * y r + 1) := by rw [htel]
    have hmul_lt : 2 ^ ks.sum * (x_max * ∏ r ∈ Finset.range N_star, y r) <
        3 ^ N_star * (x_max * ∏ r ∈ Finset.range N_star, y r) := by
      rw [hlhs]
      calc x_min * ∏ r ∈ Finset.range N_star, (3 * y r + 1)
          < 3 ^ N_star * x_max * ∏ r ∈ Finset.range N_star, y r := hspread
        _ = 3 ^ N_star * (x_max * ∏ r ∈ Finset.range N_star, y r) := by ring
    have hsum_lt : 2 ^ ks.sum < 3 ^ N_star := lt_of_mul_lt_mul_right hmul_lt (Nat.zero_le _)
    have hbudget : ks.sum ≤ strictCantorMaxHalving N_star := by
      have h3_ge : 3 ≤ 3 ^ N_star := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hN)
      unfold strictCantorMaxHalving
      by_contra hnot
      have hge : Nat.log 2 (3 ^ N_star - 1) + 1 ≤ ks.sum := by omega
      have h1 : 2 ^ (Nat.log 2 (3 ^ N_star - 1) + 1) ≤ 2 ^ ks.sum :=
        Nat.pow_le_pow_right (by decide) hge
      have h2 : 3 ^ N_star - 1 < 2 ^ (Nat.log 2 (3 ^ N_star - 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (3 ^ N_star - 1)
      have h3 : 3 ^ N_star - 1 < 2 ^ ks.sum := lt_of_lt_of_le h2 h1
      have hcontra : 3 ^ N_star - 1 < 3 ^ N_star - 1 := by
        have hle1 : 3 ^ N_star ≤ 2 ^ ks.sum := by omega
        omega
      exact lt_irrefl _ hcontra
    have hlen : ks.length = N_star := by simp [ks, syrHalvingSeq]
    have hpos_mem : ∀ k ∈ ks, 1 ≤ k := by
      intro k hk
      dsimp [ks, syrHalvingSeq] at hk
      rw [List.mem_ofFn] at hk
      rcases hk with ⟨i, rfl⟩
      exact padicValNat_three_mul_add_one_pos (hy_odd i.val)
    have hstep_eq : 2 ^ ks.sum * x_max = 3 ^ N_star * x_min + syrTupleCLocal ks := by
      have h := syrTupleCLocal_step_eq N_star x_min hx_pos
      change 2 ^ ks.sum * y N_star = 3 ^ N_star * x_min + syrTupleCLocal ks at h
      rwa [hyN] at h
    have hne0 : NeZero (3 ^ N_star) := ⟨pow_ne_zero N_star (by decide)⟩
    have hcop2 : Nat.Coprime (2 ^ ks.sum) (3 ^ N_star) :=
      (Nat.Coprime.pow_left ks.sum (Nat.Coprime.pow_right N_star (by decide)))
    have hu2 : IsUnit ((2 : ZMod (3 ^ N_star)) ^ ks.sum) := by
      have h := (ZMod.isUnit_iff_coprime (2 ^ ks.sum) (3 ^ N_star)).mpr hcop2
      push_cast at h
      exact h
    have hzmod_eq : ((2 : ZMod (3 ^ N_star)) ^ ks.sum) * (x_max : ZMod (3 ^ N_star)) =
        (syrTupleCLocal ks : ZMod (3 ^ N_star)) := by
      have hcast := congrArg (Nat.cast : ℕ → ZMod (3 ^ N_star)) hstep_eq
      push_cast at hcast
      have h3zero : ((3 : ZMod (3 ^ N_star)) ^ N_star) = 0 := by
        have : ((3 ^ N_star : ℕ) : ZMod (3 ^ N_star)) = 0 := ZMod.natCast_self (3 ^ N_star)
        push_cast at this
        exact this
      rw [h3zero, zero_mul, zero_add] at hcast
      exact hcast
    have hbox_eq : (x_max : ZMod (3 ^ N_star)) = cantorBoxState N_star ks := by
      have hm := congrArg (fun z : ZMod (3 ^ N_star) => ((2 : ZMod (3 ^ N_star)) ^ ks.sum)⁻¹ * z) hzmod_eq
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu2, one_mul] at hm
      exact hm
    have hks_ne : ks ≠ [] := by
      intro h0
      rw [h0, List.length_nil] at hlen
      omega
    have hndvd3 : ¬ 3 ∣ syrTupleCLocal ks := syrTupleCLocal_not_dvd_three ks hks_ne
    have hcop_C : Nat.Coprime (syrTupleCLocal ks) (3 ^ N_star) :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hndvd3).symm.pow_right N_star
    have huC : IsUnit (syrTupleCLocal ks : ZMod (3 ^ N_star)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop_C
    have hu2_inv : IsUnit (((2 : ZMod (3 ^ N_star)) ^ ks.sum)⁻¹) :=
      isUnit_iff_exists_inv.mpr ⟨(2 : ZMod (3 ^ N_star)) ^ ks.sum, ZMod.inv_mul_of_unit _ hu2⟩
    refine ⟨hsum_lt, hbudget, ⟨ks, hlen, hpos_mem, hbudget, hbox_eq⟩, ?_⟩
    rw [hbox_eq]
    exact hu2_inv.mul huC

end InvariantFilterSoundness
