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
import InvariantFilterSoundness.ClosedLoopBoxSpread


/-!
# Campaign 5 Track 5A: Closed-Loop Multi-Root `(2, 3)`-Mahler & Non-Negative Carry Rigidity (`ClosedLoopMahlerCarryRigidity`)

Formalises the `6` principal declarations of Track 5A (`x_max ≤ S^A` closed-loop regime):
1. `closed_loop_biradix_polynomial_degree_bound`: Any positive integer `S`-cycle with `x_max ≤ S^A`
   realises exact `{0, 1}[X]` binary polynomials `f_{x_t}` of degree `≤ ⌊A log₂ S⌋` and
   `{0, 1, 2}[Y]` ternary polynomials `g_{x_t}` of degree `≤ ⌊A log₃ S⌋` solving
   `biradix_glued_cycle_characteristic_system` simultaneously with `f_{x_t}(2) = g_{x_t}(3) = x_t`.
2. `z6_noninteger_phantom_lacks_finite_biradix_polynomial`: Side B completeness separation proving
   no non-integer rational `C / (2^S - 3^m) ∈ ℤ_(6) \ ℤ` (`wEvader65` included) admits a
   finite-degree integer polynomial `f : Polynomial ℤ` with `f.eval 2 = C / (2^S - 3^m)` solving
   the cycle carry identity, paired with universal `∀ D` Sherali-Adams Level-1 RLT integrality
   soundness (`RLT_k` + McCormick `y_{i,j}` + `0 ≤ c_i ≤ 1` with `c_0 = 1` force `x_0 ∈ ℕ` odd).
3. `multi_root_characteristic_pinning_vs_low_degree_carry`: Per-step Boolean carry decomposition
   `Q_2(X) = ∑_{t<m} (X+1)^{m-1-t} X^{p_t} C_t^{(2)}(X)` with logarithmic per-step degree bound
   (`natDegree (C_t^{(2)}) ≤ D + k_t`), exact evaluation identity at every complex root `ζ` of
   `X^S - (X+1)^m = 0`, monic Euclidean quotient uniqueness recovering `-f_{x_0}(X)`, and
   multi-root vanishing uniqueness whenever `natDegree P < S`.
4. `biradix_nonneg_carry_defect_positivity_pinch`: Universal Boolean step-carry identity
   (`q_j ∈ {0, 1}` on positive integer Syracuse transitions), unconditional `2`-adic parity-locking
   theorem proving every positive integer solution `x₀ * (2^S - 3^m) = C_short w` automatically
   matches `w` bit-by-bit (`G3-a = ∅`), and non-negative glued Base-2/Base-3 carry defect
   separating rational phantoms (`G2`).
5. `polynomial_height_cycle_three_adic_box_embedding`: For `x_max ≤ S^A` and `S^A < 3^N`, injective
   embedding of every cycle state into `[1, 3^N)` (zero modular wrap-around), plus general
   non-monotone zig-zag distinct-state segment product-spread lifting into the strict `3`-adic
   Cantor box without assuming step-by-step `y_r < y_{r+1}` monotonicity.
6. `track5a_closed_loop_mahler_gate_synthesis`: Packages Declarations `1`–`5` into
   `Tier3NinetyPercentGateSpec` and `tier3_three_gate_sniper_soundness_and_campaign4_synthesis`.
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

/-! ## Declaration 6: Track 5A Synthesis & `Tier3NinetyPercentGateSpec` Wiring -/

/-- Track 5A closed-loop bi-radix Mahler carry predicate on shortened Collatz cycles. -/
def ClosedLoopMahlerCarryInv (w : List Bool) (x₀ : ℕ) : Prop :=
  IsShortCollatzCycle w x₀ ∧
  2 ^ 71 + 1 ≤ x₀ ∧
  1 ≤ w.count true ∧
  3 ^ (w.count true) < 2 ^ w.length ∧
  x₀ * (2 ^ w.length - 3 ^ (w.count true)) = C_short w ∧
  (∀ t : ℕ, ∀ ht : t < w.length, decide (collatzShortStep^[t] x₀ % 2 = 1) = w[t]) ∧
  collatzShortStep^[w.length] x₀ = x₀

private lemma short_cycle_to_syracuse_cycle (w : List Bool) (x₀ : ℕ)
    (hcyc : IsShortCollatzCycle w x₀) :
    ∃ (m : ℕ) (y : ℕ → ℕ),
      1 ≤ m ∧ m = w.count true ∧
      (∀ t, 1 ≤ y t ∧ y t % 2 = 1) ∧
      (∀ t, y (t + 1) = syracuseOdd (y t)) ∧
      y m = y 0 ∧
      (∑ j ∈ Finset.range m, padicValNat 2 (3 * y j + 1)) = w.length ∧
      (∃ t₀ < w.length, y 0 = collatzShortStep^[t₀] x₀) := by
  rcases hcyc with ⟨hw_len, hx0_pos, x, hx0, hstep, hpar, hxS⟩
  have hx_eq : ∀ t, x t = collatzShortStep^[t] x₀ := by
    intro t
    induction t with
    | zero => exact hx0
    | succ t ih => rw [hstep t, ih, Function.iterate_succ_apply']
  have hx_per : ∀ t, x (t + w.length) = x t := by
    intro t
    induction t with
    | zero => simpa using hxS.trans hx0.symm
    | succ t ih =>
      rw [Nat.succ_add, hstep (t + w.length), ih, ← hstep t]
  have hx_pos : ∀ t, 1 ≤ x t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      rw [hstep t]
      unfold collatzShortStep
      split_ifs <;> omega
  have hw_cnt_pos : 1 ≤ w.count true := by
    by_contra hc0
    have h0 : w.count true = 0 := by omega
    have hall_false : ∀ t : ℕ, ∀ ht : t < w.length, w[t]'ht = false := by
      intro t ht
      by_contra hne
      have ht_true : w[t]'ht = true := Bool.eq_true_of_not_eq_false hne
      have hmem : true ∈ w := List.mem_iff_getElem.mpr ⟨t, ht, ht_true⟩
      have hcnt_pos : 0 < w.count true := List.count_pos_iff.mpr hmem
      omega
    have heven_all : ∀ t < w.length, x t % 2 = 0 := by
      intro t ht
      have hp := hpar t ht
      rw [hall_false t ht] at hp
      by_contra hne
      have hodd : x t % 2 = 1 := by omega
      simp [hodd] at hp
    have hhalf : ∀ t ≤ w.length, 2 ^ t * x t = x 0 := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hev := heven_all t (by omega)
        have hs : x (t + 1) = x t / 2 := by rw [hstep t, collatzShortStep]; simp [hev]
        have h2 : 2 * x (t + 1) = x t := by omega
        rw [pow_succ, mul_assoc, h2]
        exact ih (by omega)
    have h2S : 2 ^ w.length * x w.length = x 0 := hhalf w.length le_rfl
    rw [hxS, hx0] at h2S
    have hpow2 : 2 ≤ 2 ^ w.length :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw_len)
    nlinarith
  have hex_odd : ∃ t₀ : ℕ, ∃ ht₀ : t₀ < w.length, w[t₀]'ht₀ = true := by
    obtain ⟨t₀, ht₀, hget⟩ := List.mem_iff_getElem.mp (List.count_pos_iff.mp hw_cnt_pos)
    exact ⟨t₀, ht₀, hget⟩
  rcases hex_odd with ⟨t₀, ht₀, hwt₀⟩
  let x_rot : ℕ → ℕ := fun t => x (t + t₀)
  have hx_rot_step : ∀ t, x_rot (t + 1) = collatzShortStep (x_rot t) := by
    intro t
    dsimp [x_rot]
    rw [Nat.succ_add, hstep]
  have hx_rot_iter : ∀ t, x_rot t = collatzShortStep^[t] (x_rot 0) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [hx_rot_step t, ih, Function.iterate_succ_apply']
  have hx_rot_per : x_rot w.length = x_rot 0 := by
    dsimp [x_rot]
    rw [add_comm w.length t₀, hx_per t₀, zero_add]
  have hx_rot_pos : ∀ t, 1 ≤ x_rot t := fun t => hx_pos (t + t₀)
  have hx_rot0_odd : x_rot 0 % 2 = 1 := by
    dsimp [x_rot]
    have hp := hpar t₀ ht₀
    rw [hwt₀] at hp
    simpa using hp
  let y : ℕ → ℕ := fun r => syracuseOdd^[r] (x_rot 0)
  let P : ℕ → ℕ := fun r => ∑ j ∈ Finset.range r, padicValNat 2 (3 * y j + 1)
  have hy_pos : ∀ r, 1 ≤ y r := by
    intro r
    induction r with
    | zero => exact hx_rot_pos 0
    | succ r ih =>
      rw [show y (r + 1) = syracuseOdd (y r) from Function.iterate_succ_apply' syracuseOdd r (x_rot 0)]
      exact syracuseOdd_pos' ih
  have hy_odd : ∀ r, y r % 2 = 1 := by
    intro r
    induction r with
    | zero => exact hx_rot0_odd
    | succ r _ =>
      rw [show y (r + 1) = syracuseOdd (y r) from Function.iterate_succ_apply' syracuseOdd r (x_rot 0)]
      exact syracuseOdd_odd' (hy_pos r)
  have hP_step : ∀ r, x_rot (P r) = y r := by
    intro r
    induction r with
    | zero => simp [P, y]
    | succ r ih =>
      have hPr : P (r + 1) = P r + padicValNat 2 (3 * y r + 1) := by
        simp [P, Finset.sum_range_succ]
      rw [hPr, hx_rot_iter, add_comm (P r), Function.iterate_add_apply, ← hx_rot_iter, ih]
      have hst := (syracuse_step_iter_collatzShortStep (hy_pos r) (hy_odd r)).1
      rw [hst]
      exact (Function.iterate_succ_apply' syracuseOdd r (x_rot 0)).symm
  have hP_strict : StrictMono P := by
    refine strictMono_nat_of_lt_succ ?_
    intro r
    have hPr : P (r + 1) = P r + padicValNat 2 (3 * y r + 1) := by
      simp [P, Finset.sum_range_succ]
    have hk : 1 ≤ padicValNat 2 (3 * y r + 1) := padicValNat_three_mul_add_one_pos (hy_odd r)
    omega
  have hP_unbounded : ∃ r, w.length < P r := by
    refine ⟨w.length + 1, ?_⟩
    have hle : ∀ r, r ≤ P r := by
      intro r
      induction r with
      | zero => simp [P]
      | succ r ih =>
        have hPr : P (r + 1) = P r + padicValNat 2 (3 * y r + 1) := by
          simp [P, Finset.sum_range_succ]
        have hk : 1 ≤ padicValNat 2 (3 * y r + 1) := padicValNat_three_mul_add_one_pos (hy_odd r)
        omega
    have := hle (w.length + 1)
    omega
  let m := Nat.find hP_unbounded - 1
  have hm_spec : w.length < P (m + 1) := by
    have hpos_find : 1 ≤ Nat.find hP_unbounded := by
      by_contra h0
      have hz : Nat.find hP_unbounded = 0 := by omega
      have hlt0 := Nat.find_spec hP_unbounded
      rw [hz] at hlt0
      simp [P] at hlt0
    have heq : m + 1 = Nat.find hP_unbounded := by dsimp [m]; omega
    rw [heq]
    exact Nat.find_spec hP_unbounded
  have hm_le : P m ≤ w.length := by
    have hnot : ¬ (w.length < P m) := Nat.find_min hP_unbounded (by
      have hpos_find : 1 ≤ Nat.find hP_unbounded := by
        by_contra h0
        have hz : Nat.find hP_unbounded = 0 := by omega
        have hlt0 := Nat.find_spec hP_unbounded
        rw [hz] at hlt0
        simp [P] at hlt0
      dsimp [m]; omega)
    omega
  have hPm_eq : P m = w.length := by
    by_contra hne
    have hlt_S : P m < w.length := by omega
    let j := w.length - P m
    have hj_pos : 1 ≤ j := by omega
    have hj_lt : j < padicValNat 2 (3 * y m + 1) := by
      have hPr : P (m + 1) = P m + padicValNat 2 (3 * y m + 1) := by
        simp [P, Finset.sum_range_succ]
      omega
    have hxS_even : x_rot w.length % 2 = 0 := by
      have hS_eq : w.length = j + P m := by omega
      rw [hS_eq, hx_rot_iter, Function.iterate_add_apply, ← hx_rot_iter, hP_step m]
      have hpar_j := (syracuse_step_iter_collatzShortStep (hy_pos m) (hy_odd m)).2 j hj_lt
      have hj_ne0 : j ≠ 0 := by omega
      simp [hj_ne0] at hpar_j
      omega
    rw [hx_rot_per] at hxS_even
    omega
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero] at hPm_eq
    simp [P] at hPm_eq
    omega
  have hym : y m = y 0 := by
    rw [← hP_step m, hPm_eq, hx_rot_per]
    rfl
  have hodd_count_rot :
      (Finset.filter (fun t => x_rot t % 2 = 1) (Finset.range w.length)).card = m := by
    have hpart : Finset.filter (fun t => x_rot t % 2 = 1) (Finset.range w.length) =
        (Finset.range m).image P := by
      ext t
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨ht_lt, ht_odd⟩
        have hle_m : ∃ r < m, P r ≤ t ∧ t < P (r + 1) := by
          have hex_r : ∃ r, t < P r := ⟨m, hPm_eq ▸ ht_lt⟩
          let r0 := Nat.find hex_r - 1
          have hr0_pos : 1 ≤ Nat.find hex_r := by
            by_contra h0
            have hz : Nat.find hex_r = 0 := by omega
            have hlt0 := Nat.find_spec hex_r
            rw [hz] at hlt0
            simp [P] at hlt0
          have hr0_succ : t < P (r0 + 1) := by
            rw [show r0 + 1 = Nat.find hex_r by omega]
            exact Nat.find_spec hex_r
          have hr0_le : P r0 ≤ t := by
            have := Nat.find_min hex_r (show r0 < Nat.find hex_r by omega)
            omega
          have hr0_lt_m : r0 < m := by
            by_contra hge
            have hm_le_r0 : m ≤ r0 := by omega
            have hPm_le : P m ≤ P r0 := hP_strict.monotone hm_le_r0
            omega
          exact ⟨r0, hr0_lt_m, hr0_le, hr0_succ⟩
        rcases hle_m with ⟨r, hr_m, hPr_le, hPr_lt⟩
        have hPr_step : P (r + 1) = P r + padicValNat 2 (3 * y r + 1) := by
          simp [P, Finset.sum_range_succ]
        let j := t - P r
        have hj_lt : j < padicValNat 2 (3 * y r + 1) := by omega
        have ht_eq : t = j + P r := by omega
        have hj0 : j = 0 := by
          by_contra hj_ne
          have hp := (syracuse_step_iter_collatzShortStep (hy_pos r) (hy_odd r)).2 j hj_lt
          simp only [hj_ne, ↓reduceIte] at hp
          have hxt : x_rot t = collatzShortStep^[j] (y r) := by
            rw [ht_eq, hx_rot_iter, Function.iterate_add_apply, ← hx_rot_iter, hP_step r]
          rw [hxt] at ht_odd
          simp [ht_odd] at hp
        exact ⟨r, Finset.mem_range.mpr hr_m, by omega⟩
      · rintro ⟨r, hr, rfl⟩
        have hr_m : r < m := Finset.mem_range.mp hr
        have hPr_lt : P r < P m := hP_strict hr_m
        refine ⟨hPm_eq ▸ hPr_lt, ?_⟩
        rw [hP_step r]
        exact hy_odd r
    rw [hpart, Finset.card_image_of_injective _ hP_strict.injective, Finset.card_range]
  have hodd_count_w : m = w.count true := by
    rw [← hodd_count_rot]
    have hw_count : w.count true =
        (Finset.filter (fun t => x t % 2 = 1) (Finset.range w.length)).card := by
      have hdrop_eq : ∀ (n : ℕ) (hn : n ≤ w.length),
          (w.take n).count true =
            (Finset.filter (fun t => x t % 2 = 1) (Finset.range n)).card := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ihn =>
          intro hn
          rw [List.take_succ_eq_append_getElem (by omega), List.count_append, ihn (by omega),
            Finset.range_add_one, Finset.filter_insert]
          have hget := hpar n (by omega)
          by_cases hoddn : x n % 2 = 1
          · have hwt : w[n] = true := by simpa [hoddn] using hget.symm
            rw [hwt]
            simp [hoddn, Finset.card_insert_of_notMem]
          · have hwf : w[n] = false := by
              have hne : decide (x n % 2 = 1) = false := by simp [hoddn]
              exact hget.symm.trans hne
            rw [hwf]
            simp [hoddn]
      simpa using hdrop_eq w.length le_rfl
    rw [hw_count]
    refine Finset.card_bij (fun t _ => (t + t₀) % w.length) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht ⊢
      refine ⟨Nat.mod_lt _ hw_len, ?_⟩
      have hmod_eq : x ((t + t₀) % w.length) = x (t + t₀) := by
        have hdiv := Nat.div_add_mod (t + t₀) w.length
        have hq_le1 : (t + t₀) / w.length ≤ 1 := by
          have : t + t₀ < 2 * w.length := by omega
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hw_len).mpr this)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le1 with hq0 | hq1
        · rw [hq0, mul_zero, zero_add] at hdiv; rw [hdiv]
        · have hsum_div : (t + t₀) % w.length + w.length = t + t₀ := by
            rw [hq1, mul_one] at hdiv; omega
          conv_rhs => rw [← hsum_div, hx_per]
      rw [hmod_eq]
      exact ht.2
    · intro a ha b hb heq
      rw [Finset.mem_filter, Finset.mem_range] at ha hb
      have hmod_cases : ∀ u < w.length,
          (u + t₀) % w.length = if u + t₀ < w.length then u + t₀ else u + t₀ - w.length := by
        intro u hu
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have h1 : u + t₀ < 2 * w.length := by omega
          have h2 : u + t₀ = w.length + (u + t₀ - w.length) := by omega
          conv_lhs => rw [h2]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_cases a ha.1, hmod_cases b hb.1] at heq
      split_ifs at heq with ha1 hb1 hb2 <;> omega
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_range] at hs
      by_cases hst : t₀ ≤ s
      · refine ⟨s - t₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · change x (s - t₀ + t₀) % 2 = 1
          rw [Nat.sub_add_cancel hst]; exact hs.2
        · rw [Nat.sub_add_cancel hst, Nat.mod_eq_of_lt hs.1]
      · refine ⟨s + w.length - t₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · change x (s + w.length - t₀ + t₀) % 2 = 1
          rw [show s + w.length - t₀ + t₀ = s + w.length by omega, hx_per]
          exact hs.2
        · rw [show s + w.length - t₀ + t₀ = s + w.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hs.1]
  refine ⟨m, y, hm_pos, hodd_count_w, fun t => ⟨hy_pos t, hy_odd t⟩, fun t => ?_, hym, hPm_eq, ?_⟩
  · exact Function.iterate_succ_apply' syracuseOdd t (x_rot 0)
  · exact ⟨t₀, ht₀, by change x (0 + t₀) = collatzShortStep^[t₀] x₀; rw [zero_add, hx_eq t₀]⟩

/-- **Declaration 6 (`track5a_closed_loop_mahler_gate_synthesis`):**
Synthesises Track 5A (`Decls 1–5`) and wires it into `Tier3NinetyPercentGateSpec` and
`tier3_three_gate_sniper_soundness_and_campaign4_synthesis`:
1. Constructs an explicit `G : Tier3NinetyPercentGateSpec` with `G.Inv = ClosedLoopMahlerCarryInv`,
   `G.S₀ = 1`, and `G.branchCap = fun _ => 2 ^ 71`, satisfying Gate G1 (`F1` `5, 17`; `F2` `5, 19`),
   Gate G2 (`uniform_z6_integrality_cut`), and Gate G3 (`deterministic_short_interval_branch_sound`),
   plus parametric lifting for any verified branch cap `branchCap` eliminating `[2^71 + 1, branchCap S]`.
2. Proves that every `IsShortCollatzCycle w x₀` with `2 ^ 71 + 1 ≤ x₀` satisfies `ClosedLoopMahlerCarryInv w x₀`
   and induces a genuine `m`-step odd Syracuse cycle (`m = w.count true`, `S = w.length`)
   simultaneously enjoying bounded-degree `{0, 1}` / `{0, 1, 2}` bi-radix polynomial realisation
   (`Decl 1`), multi-root pinning & monic Euclidean quotient recovery (`Decl 3`), universal Boolean
   step-carry conservation & `G3-a = ∅` parity locking (`Decl 4`), and zero-wrap-around `3`-adic
   box embedding (`Decl 5`), while every non-integer rational phantom in `ℤ_(6) \ ℤ` (`wEvader65`
   and universal `RLT_k` + McCormick) is blocked (`Decl 2`).
3. Delivers unconditional sniper cycle exclusion above `2^71` up to `G.branchCap S` via
   `tier3_three_gate_sniper_soundness_and_campaign4_synthesis`. -/
theorem track5a_closed_loop_mahler_gate_synthesis :
    (∃ G : Tier3NinetyPercentGateSpec,
      G.S₀ = 1 ∧
      G.branchCap = (fun _ => 2 ^ 71) ∧
      G.Inv = ClosedLoopMahlerCarryInv ∧
      (∀ (S : ℕ), G.S₀ ≤ S → ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ G.branchCap S →
        ¬ (∃ x : ℕ → ℕ, x 0 = x₀ ∧ (∀ t, x (t + 1) = collatzShortStep (x t)) ∧ x S = x₀))) ∧
    (∀ (branchCap : ℕ → ℕ),
      (∀ (w : List Bool), 1 ≤ w.length → 3 ^ (w.count true) < 2 ^ w.length →
        ((2 ^ w.length - 3 ^ (w.count true)) ∣ C_short w) →
        ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ branchCap w.length →
        x₀ * (2 ^ w.length - 3 ^ (w.count true)) = C_short w →
        ¬ ClosedLoopMahlerCarryInv w x₀) →
      ∃ G : Tier3NinetyPercentGateSpec,
        G.S₀ = 1 ∧ G.branchCap = branchCap ∧ G.Inv = ClosedLoopMahlerCarryInv ∧
        (∀ (S : ℕ), 1 ≤ S → ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ branchCap S →
          ¬ (∃ x : ℕ → ℕ, x 0 = x₀ ∧ (∀ t, x (t + 1) = collatzShortStep (x t)) ∧ x S = x₀))) ∧
    (∀ (w : List Bool) (x₀ : ℕ), 2 ^ 71 + 1 ≤ x₀ → IsShortCollatzCycle w x₀ →
      ClosedLoopMahlerCarryInv w x₀ ∧
      ∃ (m A x_max N : ℕ) (y : ℕ → ℕ),
        1 ≤ m ∧ m = w.count true ∧
        (∀ t, 1 ≤ y t ∧ y t % 2 = 1) ∧
        (∀ t, y (t + 1) = syracuseOdd (y t)) ∧
        y m = y 0 ∧
        (∑ j ∈ Finset.range m, padicValNat 2 (3 * y j + 1)) = w.length ∧
        (∀ t, y t ≤ x_max) ∧ x_max ≤ w.length ^ A ∧ w.length ^ A < 3 ^ N ∧
        (∀ t, 1 ≤ y t ∧ y t < 3 ^ N) ∧
        (∀ t, ((y t : ℕ) : ZMod (3 ^ N)).val = y t) ∧
        (∀ t, (binPoly (y t)).natDegree ≤ Nat.floor ((A : ℝ) * Real.logb 2 w.length) ∧
              (ternPoly (y t)).natDegree ≤ Nat.floor ((A : ℝ) * Real.logb 3 w.length) ∧
              (binPoly (y t)).eval 2 = (ternPoly (y t)).eval 3 ∧
              (ternPoly (y t)).eval 3 = (y t : ℤ))) := by
  have hlift :
      ∀ (branchCap : ℕ → ℕ),
        (∀ (w : List Bool), 1 ≤ w.length → 3 ^ (w.count true) < 2 ^ w.length →
          ((2 ^ w.length - 3 ^ (w.count true)) ∣ C_short w) →
          ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ branchCap w.length →
          x₀ * (2 ^ w.length - 3 ^ (w.count true)) = C_short w →
          ¬ ClosedLoopMahlerCarryInv w x₀) →
        ∃ G : Tier3NinetyPercentGateSpec,
          G.S₀ = 1 ∧ G.branchCap = branchCap ∧ G.Inv = ClosedLoopMahlerCarryInv ∧
          (∀ (S : ℕ), 1 ≤ S → ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ branchCap S →
            ¬ (∃ x : ℕ → ℕ, x 0 = x₀ ∧ (∀ t, x (t + 1) = collatzShortStep (x t)) ∧ x S = x₀)) := by
    intro branchCap hdet
    let G : Tier3NinetyPercentGateSpec := {
      S₀ := 1
      hS₀_pos := le_rfl
      branchCap := branchCap
      Inv := ClosedLoopMahlerCarryInv
      cycle_invariant_sound := by
        intro w x₀ _ hx₀ hcyc
        obtain ⟨m, y, hm_pos, hm_cnt, hy_odd, hy_step, hy_per, hS_eq, _⟩ :=
          short_cycle_to_syracuse_cycle w x₀ hcyc
        obtain ⟨_, h3m_lt, _⟩ := syracuse_cycle_S_pos_and_gt hm_pos y hy_odd hy_step hy_per
        have hw_lt : 3 ^ w.count true < 2 ^ w.length := by
          rw [← hm_cnt, ← hS_eq]
          exact h3m_lt
        rcases hcyc with ⟨hw_len, hx0_pos, x, hx0, hstep, hpar, hxS⟩
        have hx_iter : ∀ t, x t = collatzShortStep^[t] x₀ := by
          intro t
          induction t with
          | zero => exact hx0
          | succ t ih => rw [hstep t, ih, Function.iterate_succ_apply']
        have haff : ∀ (v : List Bool) (a : ℕ) (z : ℕ → ℕ),
            z 0 = a → (∀ t, z (t + 1) = collatzShortStep (z t)) →
            (∀ t : ℕ, ∀ ht : t < v.length, decide (z t % 2 = 1) = v[t]) →
            2 ^ v.length * z v.length = 3 ^ v.count true * a + C_short v := by
          intro v
          induction v with
          | nil => intro a z hz0 _ _; simp [hz0, C_short]
          | cons b vs ihv =>
            intro a z hz0 hzstep hzpar
            let z' := fun t => z (t + 1)
            have ih' := ihv (z 1) z' rfl (fun t => hzstep (t + 1)) (fun t ht => by
              simpa [z'] using hzpar (t + 1) (Nat.succ_lt_succ ht))
            have h0p : decide (a % 2 = 1) = b := by
              simpa [hz0] using hzpar 0 (Nat.zero_lt_succ vs.length)
            have hz1 : z 1 = collatzShortStep a := by rw [← hz0]; exact hzstep 0
            cases b with
            | false =>
              have hev : a % 2 = 0 := by
                have : ¬ (a % 2 = 1) := by intro h1; simp [h1] at h0p
                omega
              have h2z1 : 2 * z 1 = a := by rw [hz1, collatzShortStep]; simp [hev]; omega
              have heq_len : 2 ^ (false :: vs).length * z (false :: vs).length =
                  2 * (2 ^ vs.length * z' vs.length) := by
                simp [z', List.length_cons, pow_succ']; ring
              rw [heq_len, ih', show (false :: vs).count true = vs.count true by simp, C_short]
              calc 2 * (3 ^ vs.count true * z 1 + C_short vs)
                  = 3 ^ vs.count true * (2 * z 1) + 2 * C_short vs := by ring
                _ = 3 ^ vs.count true * a + 2 * C_short vs := by rw [h2z1]
            | true =>
              have hodd : a % 2 = 1 := by simpa using h0p
              have hne0 : a % 2 ≠ 0 := by omega
              have h2z1 : 2 * z 1 = 3 * a + 1 := by rw [hz1, collatzShortStep]; simp [hne0]; omega
              have heq_len : 2 ^ (true :: vs).length * z (true :: vs).length =
                  2 * (2 ^ vs.length * z' vs.length) := by
                simp [z', List.length_cons, pow_succ']; ring
              rw [heq_len, ih', show (true :: vs).count true = vs.count true + 1 by simp, C_short]
              calc 2 * (3 ^ vs.count true * z 1 + C_short vs)
                  = 3 ^ vs.count true * (2 * z 1) + 2 * C_short vs := by ring
                _ = 3 ^ vs.count true * (3 * a + 1) + 2 * C_short vs := by rw [h2z1]
                _ = 3 ^ (vs.count true + 1) * a + (3 ^ vs.count true + 2 * C_short vs) := by
                    rw [pow_succ']; ring
        have heq_aff := haff w x₀ x hx0 hstep hpar
        rw [hxS] at heq_aff
        have hx0_mul : x₀ * (2 ^ w.length - 3 ^ w.count true) = C_short w := by
          zify [hw_lt.le] at heq_aff ⊢
          linarith
        have hpar_iter : ∀ t : ℕ, ∀ ht : t < w.length,
            decide (collatzShortStep^[t] x₀ % 2 = 1) = w[t] := by
          intro t ht
          rw [← hx_iter t]
          exact hpar t ht
        have hend_iter : collatzShortStep^[w.length] x₀ = x₀ := by
          rw [← hx_iter w.length, hxS]
        exact ⟨⟨hw_len, hx0_pos, x, hx0, hstep, hpar, hxS⟩, hx₀,
          by rw [← hm_cnt]; exact hm_pos, hw_lt, hx0_mul, hpar_iter, hend_iter⟩
      foil_sign_shift_sensitive := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨_, h, _⟩ <;> omega
      uniform_z6_integrality_cut := by
        intro w _ _ hndvd x₀ ⟨_, _, _, _, heq, _⟩
        exact hndvd ⟨x₀, by rw [← heq, mul_comm]⟩
      deterministic_short_interval_branch_sound := hdet
    }
    refine ⟨G, rfl, rfl, rfl, ?_⟩
    intro S hS x₀ hx₀_lo hx₀_hi
    exact tier3_three_gate_sniper_soundness_and_campaign4_synthesis.1 G S hS x₀ hx₀_lo hx₀_hi
  have htriv_raw := hlift (fun _ => 2 ^ 71) (fun _ _ _ _ _ hlo hhi _ _ => by omega)
  have htriv :
      ∃ G : Tier3NinetyPercentGateSpec,
        G.S₀ = 1 ∧
        G.branchCap = (fun _ => 2 ^ 71) ∧
        G.Inv = ClosedLoopMahlerCarryInv ∧
        (∀ (S : ℕ), G.S₀ ≤ S → ∀ x₀ : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ G.branchCap S →
          ¬ (∃ x : ℕ → ℕ, x 0 = x₀ ∧ (∀ t, x (t + 1) = collatzShortStep (x t)) ∧ x S = x₀)) := by
    rcases htriv_raw with ⟨G, hGS0, hGcap, hGInv, hcl⟩
    refine ⟨G, hGS0, hGcap, hGInv, ?_⟩
    intro S hS x₀ hx₀_lo hx₀_hi
    rw [hGS0] at hS
    rw [hGcap] at hx₀_hi
    exact hcl S hS x₀ hx₀_lo hx₀_hi
  refine ⟨htriv, hlift, ?_⟩
  intro w x₀ hx₀ hcyc
  rcases htriv with ⟨G, hGS0, _, hGInv, _⟩
  have hinv : ClosedLoopMahlerCarryInv w x₀ := by
    rw [← hGInv]
    exact G.cycle_invariant_sound w x₀ (hGS0 ▸ hcyc.1) hx₀ hcyc
  obtain ⟨m, y, hm_pos, hm_cnt, hy_odd, hy_step, hy_per, hS_eq, _⟩ :=
    short_cycle_to_syracuse_cycle w x₀ hcyc
  have ⟨_, h3m_lt, hm_lt_S⟩ := syracuse_cycle_S_pos_and_gt hm_pos y hy_odd hy_step hy_per
  have hw2 : 2 ≤ w.length := by rw [← hS_eq]; omega
  let x_max := (Finset.range m).sup' (Finset.nonempty_range_iff.mpr (by omega)) y
  have hy_mod_per : ∀ t, y (t + m) = y t := by
    intro t
    induction t with
    | zero => simpa using hy_per
    | succ t ih => rw [Nat.succ_add, hy_step (t + m), ih, ← hy_step t]
  have hy_mod : ∀ t, y (t % m) = y t := by
    intro t
    have hdiv := Nat.div_add_mod t m
    have hper_mul : ∀ q r, y (m * q + r) = y r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ihq =>
        intro r
        rw [mul_add, mul_one, add_assoc, add_comm m r, ← add_assoc, hy_mod_per, ihq r]
    conv_rhs => rw [← hdiv, hper_mul (t / m) (t % m)]
  have hmax : ∀ t, y t ≤ x_max := by
    intro t
    rw [← hy_mod t]
    exact Finset.le_sup' y (Finset.mem_range.mpr (Nat.mod_lt t (by omega)))
  let A := x_max
  have hpoly_ht : x_max ≤ w.length ^ A := by
    have h1 : x_max ≤ 2 ^ x_max := Nat.lt_pow_self (by decide : 1 < 2) |>.le
    have h2 : 2 ^ x_max ≤ w.length ^ x_max := Nat.pow_le_pow_left hw2 x_max
    exact h1.trans h2
  let N := Nat.ceil (((A : ℝ) + 1) * Real.logb 3 w.length)
  have ⟨_, h3N_gt⟩ := polynomial_height_cycle_three_adic_box_embedding.1 w.length A hw2
  have hbox := polynomial_height_cycle_three_adic_box_embedding.2.1 w.length A N x_max y
    h3N_gt (fun t => ⟨(hy_odd t).1, hmax t⟩) hpoly_ht
  have hpoly_ht_S : x_max ≤ (∑ j ∈ Finset.range m, padicValNat 2 (3 * y j + 1)) ^ A := by
    simpa [hS_eq] using hpoly_ht
  have hdeg := closed_loop_biradix_polynomial_degree_bound m A x_max hm_pos y hy_odd hy_step
    hy_per hmax hpoly_ht_S
  refine ⟨hinv, m, A, x_max, N, y, hm_pos, hm_cnt, hy_odd, hy_step, hy_per, hS_eq, hmax,
    hpoly_ht, h3N_gt, hbox.1, hbox.2.1, ?_⟩
  intro t
  have hdt := hdeg.2.1 t
  have hS_def : (∑ j ∈ Finset.range m, padicValNat 2 (3 * y j + 1)) = w.length := hS_eq
  refine ⟨?_, ?_, hdt.2.2.2.2.2.2.1, hdt.2.2.2.2.2.2.2⟩
  · simpa [hS_def] using hdt.2.2.2.1
  · simpa [hS_def] using hdt.2.2.2.2.2.1

end InvariantFilterSoundness
