/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UniversalCycleMedianFloorAndTwoSidedBallotCore
import CollatzAnalytic.AscRunAllGlideWuFloorAndWall2Core
import CollatzAnalytic.SubspaceNonDegeneracyAndSuperlogZeroRunCore

/-!
# `FrontierCycleWitness` `ascRunCount` Wu Floor & `00`-Free Super-Block Schlickewei Upgrade (`#637`)

Unifies two clean structural results (zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`):

1. **Pillar 1 (`frontier_cycle_wu_horizon_forces_log_ascRun`, `0` Axioms):**
   Combines `#542` (`universal_frontier_cycle_median_floor_and_two_sided_ballot_repulsion`) with
   `#635` (`unconditional_log_ascRun_elimination_below_one_over_log_gammaSuper`) to prove that
   every sufficiently large `FrontierCycleWitness` (`M₀ ≤ W.x_min`) unconditionally satisfies
   `(1 / 40) * log (W.x_min) ≤ ascRunCount L (shortcutParityWord W.x_min)` along its forward
   Wu-horizon strict-ballot block `L = Nat.floor ((3 * W.x_min / (2 * C₉)) ^ (1 / 10))`.
2. **Pillar 2 (`zeroZeroFree_superblock_schlickewei_contraction`, Conditional on `#598`):**
   On `00`-free (`v ∈ {1, 2}`), `2^v - 3 ∈ {-1, +1}` are units in `ℤ`, introducing **zero**
   prime factors outside `{2, 3}`. Every `d`-pair `00`-free chain `(L_j, M_j)` compiles into an
   exact `K = 0`-slack, `B_ht = 4` `OrderedUnitTerm` system of length `2 * d` with alternating
   coefficients `[-2, +2, ...]`, discharging directly via `#598`'s textbook Schlickewei (1977)
   interface `SchlickeweiSAdicSubspaceProp`.
-/

namespace CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore

noncomputable section

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.IterShortcutRunPairExtractionBase
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
open CollatzAnalytic.UnconditionalBlockCountWuFloorCore
open CollatzAnalytic.UniversalCycleMedianFloorAndTwoSidedBallotCore
open CollatzAnalytic.ConstantValSuperBlockContractionBase
open CollatzAnalytic.AscRunSeparationFamilyBase
open CollatzAnalytic.AscRunAllGlideWuFloorAndWall2Core
open CollatzAnalytic.TwoAdicValuationPeelingBase
open CollatzAnalytic.SchlickeweiOrderedSlackBase

/-! ## 1. Pillar 1: Unconditional `0`-Axiom `FrontierCycleWitness` `ascRunCount` Wu Floor -/

/-- **Unconditional `0`-Axiom `FrontierCycleWitness` `ascRunCount` Floor:**
Every non-trivial `3x + 1` cycle `W : FrontierCycleWitness` with `M₀ ≤ W.x_min` satisfies
`IsStrictBallotWord L (shortcutParityWord W.x_min)` and
`(1 / 40) * log (W.x_min) ≤ ascRunCount L (shortcutParityWord W.x_min)` along its forward
Wu-horizon block `L = Nat.floor ((3 * W.x_min / (2 * C₉)) ^ (1 / 10))`. -/
theorem frontier_cycle_wu_horizon_forces_log_ascRun :
    ∃ (C₉ : ℝ) (M₀ : ℕ), 0 < C₉ ∧ 4 ≤ M₀ ∧
      ∀ W : FrontierCycleWitness, M₀ ≤ W.x_min →
        let L := Nat.floor ((3 * (W.x_min : ℝ) / (2 * C₉)) ^ ((1 : ℝ) / 10))
        1 ≤ L ∧
        IsStrictBallotWord L (shortcutParityWord W.x_min) ∧
        (1 / 40 : ℝ) * Real.log (W.x_min : ℝ) ≤
          (ascRunCount L (shortcutParityWord W.x_min) : ℝ) := by
  obtain ⟨_, _, _, ⟨C₉, hC9_pos, h542⟩, _⟩ :=
    universal_frontier_cycle_median_floor_and_two_sided_ballot_repulsion
  have h1_lt : (1 : ℝ) < 1 / Real.log gammaSuper := by
    have hlog_pos : 0 < Real.log gammaSuper := Real.log_pos (by linarith [gammaSuper_bounds.1])
    have hlog_lt1 : Real.log gammaSuper < 1 := by
      have hlt2 : gammaSuper < 2 := by linarith [gammaSuper_bounds.2.2.1, log2_3_tight_bounds_bi.2]
      exact (Real.log_le_log (by linarith [gammaSuper_bounds.1]) hlt2.le).trans_lt
        (by linarith [Real.log_two_lt_d9])
    rw [lt_div_iff₀ hlog_pos]; linarith
  obtain ⟨L_asc, hL_asc, h_el⟩ :=
    unconditional_log_ascRun_elimination_below_one_over_log_gammaSuper (2 * C₉) (by positivity) 1 h1_lt
  set L_req : ℕ := max L_asc 4
  set M₀ : ℕ := max 4 (max (Nat.ceil ((2 * C₉ / 3) * (L_req : ℝ) ^ (10 : ℕ)))
    (Nat.ceil ((2 * C₉ / 3) ^ (2 : ℕ))))
  refine ⟨C₉, M₀, hC9_pos, le_max_left _ _, fun W hM₀ => ?_⟩
  have hx_pos : (0 : ℝ) < (W.x_min : ℝ) := by exact_mod_cast (by have := W.hx_ge3; omega : 0 < W.x_min)
  have hx_ge_Lreq : (2 * C₉ / 3) * (L_req : ℝ) ^ (10 : ℕ) ≤ (W.x_min : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM₀)))
  have hx_ge_sq : (2 * C₉ / 3) ^ (2 : ℕ) ≤ (W.x_min : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM₀)))
  set rL : ℝ := (3 * (W.x_min : ℝ) / (2 * C₉)) ^ ((1 : ℝ) / 10)
  have hrL_ge : (L_req : ℝ) ≤ rL := by
    have hd : (L_req : ℝ) ^ (10 : ℕ) ≤ 3 * (W.x_min : ℝ) / (2 * C₉) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hp := Real.rpow_le_rpow (by positivity) hd (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity),
      show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  set L : ℕ := Nat.floor rL
  have hL_ge_Lreq : L_req ≤ L := Nat.le_floor hrL_ge
  have hL_ge4 : 4 ≤ L := (le_max_right _ _).trans hL_ge_Lreq
  have hL_rpow : (L : ℝ) ^ (10 : ℕ) ≤ 3 * (W.x_min : ℝ) / (2 * C₉) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ rL)
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg L) hfl (by norm_num : (0 : ℝ) ≤ 10)
    have hrp : rL ^ (10 : ℝ) = 3 * (W.x_min : ℝ) / (2 * C₉) := by
      dsimp only [rL]
      rw [← Real.rpow_mul (by positivity), show (1 / 10 : ℝ) * 10 = 1 by norm_num, Real.rpow_one]
    rwa [hrp, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp
  have hC9_L : C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (W.x_min : ℝ) := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₉)).mp hL_rpow; nlinarith
  have hbal : IsStrictBallotWord L (shortcutParityWord W.x_min) := fun j hj1 hjL => by
    have hj_big : C₉ * (j : ℝ) ^ (10 : ℕ) < 3 * (W.x_min : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast hjL) 10) hC9_pos.le) hC9_L
    exact (h542 W hj1 hj_big).1
  have hL1_pow : 3 * (W.x_min : ℝ) / (2 * C₉) ≤ ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
    have hlt : rL < ((L + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one rL
    have hp := Real.rpow_le_rpow (by positivity) hlt.le (by norm_num : (0 : ℝ) ≤ 10)
    have hrp : rL ^ (10 : ℝ) = 3 * (W.x_min : ℝ) / (2 * C₉) := by
      dsimp only [rL]
      rw [← Real.rpow_mul (by positivity), show (1 / 10 : ℝ) * 10 = 1 by norm_num, Real.rpow_one]
    rwa [hrp, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp
  have hwu_W : 3 * (W.x_min : ℝ) ≤ (2 * C₉) * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C₉)).mp hL1_pow; linarith
  have hasc_gt : 1 * Real.log (L : ℝ) < (ascRunCount L (shortcutParityWord W.x_min) : ℝ) := by
    by_contra hle
    exact h_el L ((le_max_left _ _).trans hL_ge_Lreq) W.x_min hwu_W hbal (not_lt.mp hle)
  have hlogL_lb : (1 / 40 : ℝ) * Real.log (W.x_min : ℝ) ≤ Real.log (L : ℝ) := by
    have h2L : 3 * (W.x_min : ℝ) / (2 * C₉) ≤ (2 * (L : ℝ)) ^ (10 : ℕ) :=
      hL1_pow.trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (by omega : L + 1 ≤ 2 * L)) 10)
    have hsqrt_le : Real.sqrt (W.x_min : ℝ) ≤ 3 * (W.x_min : ℝ) / (2 * C₉) := by
      have hs : 2 * C₉ / 3 ≤ Real.sqrt (W.x_min : ℝ) := by
        rw [Real.le_sqrt (by positivity) hx_pos.le]; exact hx_ge_sq
      have hrew : 3 * (W.x_min : ℝ) / (2 * C₉) = (W.x_min : ℝ) / (2 * C₉ / 3) := by
        field_simp [hC9_pos.ne']
      rw [hrew, le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (W.x_min : ℝ))
      rw [Real.mul_self_sqrt hx_pos.le] at hm; linarith
    have h20 : (W.x_min : ℝ) ≤ (2 * (L : ℝ)) ^ (20 : ℕ) := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsqrt_le.trans h2L) 2
      rwa [Real.sq_sqrt hx_pos.le, ← pow_mul] at hsq
    have hlg := Real.log_le_log hx_pos h20
    rw [Real.log_pow, show ((20 : ℕ) : ℝ) = 20 by norm_num] at hlg
    have hL4R : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge4
    have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
    have hlog_2L : Real.log (2 * (L : ℝ)) ≤ 2 * Real.log (L : ℝ) := by
      have h := Real.log_le_log (by linarith) (by nlinarith : 2 * (L : ℝ) ≤ (L : ℝ) ^ (2 : ℕ))
      rwa [Real.log_pow, show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
    linarith
  exact ⟨by omega, hbal, by linarith⟩

/-! ## 2. Pillar 2: Exact `00`-Free Unit-Denominator Super-Block `{2, 3}`-Unit Elimination -/

/-- Alternating coefficient list `[-2, 2, -2, 2, ...]` of length `2 * d`. -/
def altTwoCoeffs : ℕ → List ℤ
  | 0 => []
  | d + 1 => -2 :: 2 :: altTwoCoeffs d

lemma altTwoCoeffs_length (d : ℕ) : (altTwoCoeffs d).length = 2 * d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [altTwoCoeffs, ih]; omega

lemma altTwoCoeffs_ne_zero (d : ℕ) : ∀ c ∈ altTwoCoeffs d, c ≠ 0 := by
  induction d with
  | zero => intro _ h; simp [altTwoCoeffs] at h
  | succ d ih =>
      intro c hc
      simp only [altTwoCoeffs, List.mem_cons] at hc
      rcases hc with rfl | rfl | h <;> [norm_num; norm_num; exact ih c h]

/-- Cumulative `3`-exponents `N(m) = ∑_{i < m} (L_i + M_i)`. -/
def pairExpN (L M : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, (L i + M i)

/-- Cumulative `2`-exponents `S(m) = ∑_{i < m} (L_i + 2 * M_i)`. -/
def pairExpS (L M : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, (L i + 2 * M i)

/-- Explicit `2 * d`-term `OrderedUnitTerm` list for a `d`-pair `00`-free chain. -/
def zeroZeroFreeTerms (L M : ℕ → ℕ) (d : ℕ) : List OrderedUnitTerm :=
  (List.range d).flatMap fun j =>
    [⟨-2, pairExpN L M d - pairExpN L M j - L j, pairExpS L M j + L j - L 0⟩,
     ⟨2, pairExpN L M d - pairExpN L M (j + 1), pairExpS L M (j + 1) - L 0⟩]

private lemma pairExpN_succ (L M : ℕ → ℕ) (j : ℕ) :
    pairExpN L M (j + 1) = pairExpN L M j + L j + M j := by
  unfold pairExpN; rw [Finset.sum_range_succ]; omega

private lemma pairExpS_succ (L M : ℕ → ℕ) (j : ℕ) :
    pairExpS L M (j + 1) = pairExpS L M j + L j + 2 * M j := by
  unfold pairExpS; rw [Finset.sum_range_succ]; omega

private lemma pairExpN_mono (L M : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    pairExpN L M i ≤ pairExpN L M j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hij)

private lemma pairExpS_ge_L0 (L M : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    L 0 ≤ pairExpS L M j := by
  have h0 : L 0 ≤ pairExpS L M 1 := by simp [pairExpS]
  exact h0.trans (Finset.sum_le_sum_of_subset (Finset.range_mono hj))

private lemma four_pow_le_four_mul_sub_three_pow {m : ℕ} (hm : 1 ≤ m) :
    (4 : ℤ) ^ m ≤ 4 * ((4 : ℤ) ^ m - (3 : ℤ) ^ m) := by
  have h : (3 : ℤ) ^ m ≤ 3 * (4 : ℤ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ']
    have h34 : (3 : ℤ) ^ (m - 1) ≤ (4 : ℤ) ^ (m - 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    linarith
  have h4 : (4 : ℤ) ^ m = 4 * (4 : ℤ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ']
  linarith

private lemma pair_sum_identity (L M : ℕ → ℕ) (d j : ℕ) (hj : j < d)
    (hL0 : L 0 ≤ pairExpS L M j + L j) :
    let t0 : OrderedUnitTerm :=
      ⟨-2, pairExpN L M d - pairExpN L M j - L j, pairExpS L M j + L j - L 0⟩
    let t1 : OrderedUnitTerm :=
      ⟨2, pairExpN L M d - pairExpN L M (j + 1), pairExpS L M (j + 1) - L 0⟩
    t0.eval + t1.eval =
      2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
        (2 : ℤ) ^ (pairExpS L M j + L j - L 0) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by
  intro t0 t1
  have hN_le : pairExpN L M (j + 1) ≤ pairExpN L M d := pairExpN_mono L M hj
  have hN_sp : pairExpN L M d - pairExpN L M j - L j =
      (pairExpN L M d - pairExpN L M (j + 1)) + M j := by
    rw [pairExpN_succ] at hN_le ⊢; omega
  have hS_sp : pairExpS L M (j + 1) - L 0 =
      (pairExpS L M j + L j - L 0) + 2 * M j := by
    rw [pairExpS_succ]; omega
  dsimp only [t0, t1, OrderedUnitTerm.eval]
  rw [hN_sp, hS_sp, pow_add, pow_add, show (2 : ℤ) ^ (2 * M j) = (4 : ℤ) ^ M j by
    rw [pow_mul]; norm_num]
  ring

/-- **Exact `d`-Pair `00`-Free Chain Elimination** into `X₀ + unitSum ts = 2^T * q_d`. -/
theorem zeroZeroFree_chain_ordered_unit_system
    {d : ℕ} (hd : 1 ≤ d) {L M : ℕ → ℕ} {x : ℕ → ℤ} {q₀ : ℤ}
    (hL : ∀ j < d, 1 ≤ L j) (hM : ∀ j < d, 1 ≤ M j)
    (hx_odd_end : x d % 2 = 1) (hx_pos_end : 1 ≤ x d)
    (hq0_eq : x 0 + 1 = (2 : ℤ) ^ L 0 * q₀) (hq0_pos : 1 ≤ q₀)
    (hpair : ∀ j < d,
      (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + 1) =
        (3 : ℤ) ^ (L j + M j) * (x j + 1) +
          2 * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) :
    let T : ℕ := pairExpS L M d - L 0 + 1
    let X₀ : ℤ := (3 : ℤ) ^ pairExpN L M d * q₀
    let q_d : ℤ := (x d + 1) / 2
    let ts : List OrderedUnitTerm := zeroZeroFreeTerms L M d
    1 ≤ T ∧ 1 ≤ |q_d| ∧
    ts.map (·.coeff) = altTwoCoeffs d ∧
    IsOrderedSlack 0 T ts ∧
    (∀ h : 0 < ts.length, (ts[0]'h).E = 0) ∧
    X₀ + unitSum ts = (2 : ℤ) ^ T * q_d ∧
    (∀ t ∈ ts, |(t.eval : ℝ)| ≤ 4 * (2 : ℝ) ^ T * |(q_d : ℝ)|) := by
  intro T X₀ q_d ts
  have hL0_le_Sd : L 0 ≤ pairExpS L M d := pairExpS_ge_L0 L M hd
  have hT_ge1 : 1 ≤ T := by dsimp only [T]; omega
  have hqd_ge1 : 1 ≤ q_d := by dsimp only [q_d]; omega
  have hqd_eq : 2 * q_d = x d + 1 := by dsimp only [q_d]; omega
  have hpair_pos : ∀ j < d,
      0 < 2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
        (2 : ℤ) ^ (pairExpS L M j + L j - L 0) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := fun j hj => by
    have h43 : (3 : ℤ) ^ M j < (4 : ℤ) ^ M j :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by have := hM j hj; omega)
    exact mul_pos (mul_pos (mul_pos (by norm_num) (by positivity)) (by positivity)) (by linarith)
  have hunitSum_eq : unitSum ts =
      ∑ j ∈ Finset.range d,
        2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
          (2 : ℤ) ^ (pairExpS L M j + L j - L 0) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by
    have hgen : ∀ l : List ℕ, (∀ j ∈ l, j < d) →
        unitSum (l.flatMap fun j =>
          [⟨-2, pairExpN L M d - pairExpN L M j - L j, pairExpS L M j + L j - L 0⟩,
           ⟨2, pairExpN L M d - pairExpN L M (j + 1), pairExpS L M (j + 1) - L 0⟩]) =
        (l.map fun j =>
          2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
            (2 : ℤ) ^ (pairExpS L M j + L j - L 0) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons j rest ih =>
          intro hl
          have hj : j < d := hl j (by simp)
          have hL0j : L 0 ≤ pairExpS L M j + L j := by
            cases j with
            | zero => simp [pairExpS]
            | succ j' => have := pairExpS_ge_L0 L M (by omega : 1 ≤ j' + 1); omega
          simp only [List.flatMap_cons, List.map_cons, List.sum_cons, unitSum_append,
            unitSum_cons, unitSum_nil, add_zero]
          rw [pair_sum_identity L M d j hj hL0j, ih (fun i hi => hl i (by simp [hi]))]
    dsimp only [ts, zeroZeroFreeTerms]
    rw [hgen (List.range d) (fun j hj => List.mem_range.mp hj)]
    set f : ℕ → ℤ := fun j =>
      2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
        (2 : ℤ) ^ (pairExpS L M j + L j - L 0) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)
    have hsum_range : ∀ n : ℕ, ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
    exact hsum_range d
  -- Telescoping recurrence across `m = 0..d`.
  have htel : ∀ m : ℕ, m ≤ d →
      (2 : ℤ) ^ pairExpS L M m * (x m + 1) =
        (3 : ℤ) ^ pairExpN L M m * (x 0 + 1) +
          ∑ j ∈ Finset.range m,
            2 * (3 : ℤ) ^ (pairExpN L M m - pairExpN L M (j + 1)) *
              (2 : ℤ) ^ (pairExpS L M j + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by
    intro m; induction m with
    | zero => intro _; simp [pairExpS, pairExpN]
    | succ m ih =>
        intro hm
        have hp_m := hpair m (by omega)
        have ih_m := ih (by omega)
        have hS1 : pairExpS L M (m + 1) = pairExpS L M m + (L m + 2 * M m) := by
          rw [pairExpS_succ]; omega
        have hN1 : pairExpN L M (m + 1) = pairExpN L M m + (L m + M m) := by
          rw [pairExpN_succ]; omega
        rw [hS1, pow_add, mul_assoc, hp_m, mul_add,
          show (2 : ℤ) ^ pairExpS L M m * ((3 : ℤ) ^ (L m + M m) * (x m + 1)) =
            (3 : ℤ) ^ (L m + M m) * ((2 : ℤ) ^ pairExpS L M m * (x m + 1)) by ring,
          ih_m, mul_add, ← mul_assoc, ← pow_add, add_comm (L m + M m), ← hN1,
          Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
        have hsum_eq : ∑ j ∈ Finset.range m,
            (3 : ℤ) ^ (L m + M m) *
              (2 * (3 : ℤ) ^ (pairExpN L M m - pairExpN L M (j + 1)) *
                (2 : ℤ) ^ (pairExpS L M j + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) =
            ∑ j ∈ Finset.range m,
              2 * (3 : ℤ) ^ (pairExpN L M (m + 1) - pairExpN L M (j + 1)) *
                (2 : ℤ) ^ (pairExpS L M j + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) :=
          Finset.sum_congr rfl fun j hj => by
            have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
            have hNm := pairExpN_mono L M hjm
            have hsp : (L m + M m) + (pairExpN L M m - pairExpN L M (j + 1)) =
                pairExpN L M (m + 1) - pairExpN L M (j + 1) := by rw [hN1]; omega
            rw [← hsp, pow_add]; ring
        rw [hsum_eq, add_assoc]; congr 1; congr 1; rw [pow_add]; ring
  have hsum_scaled : X₀ + unitSum ts = (2 : ℤ) ^ T * q_d := by
    have hfull := htel d le_rfl
    have hmul_eq : (2 : ℤ) ^ L 0 * (X₀ + unitSum ts) = (2 : ℤ) ^ L 0 * ((2 : ℤ) ^ T * q_d) := by
      have h2L0_sum : (2 : ℤ) ^ L 0 * unitSum ts =
          ∑ j ∈ Finset.range d,
            2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
              (2 : ℤ) ^ (pairExpS L M j + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by
        rw [hunitSum_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hL0j : L 0 ≤ pairExpS L M j + L j := by
          cases j with
          | zero => simp [pairExpS]
          | succ j' => have := pairExpS_ge_L0 L M (by omega : 1 ≤ j' + 1); omega
        have hsp : L 0 + (pairExpS L M j + L j - L 0) = pairExpS L M j + L j := by omega
        calc (2 : ℤ) ^ L 0 * (2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
                (2 : ℤ) ^ (pairExpS L M j + L j - L 0) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j))
            = 2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
                ((2 : ℤ) ^ L 0 * (2 : ℤ) ^ (pairExpS L M j + L j - L 0)) *
                  ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by ring
          _ = _ := by rw [← pow_add, hsp]
      have h2L0_X0 : (2 : ℤ) ^ L 0 * X₀ = (3 : ℤ) ^ pairExpN L M d * (x 0 + 1) := by
        dsimp only [X₀]; rw [hq0_eq]; ring
      have h2L0_rhs : (2 : ℤ) ^ L 0 * ((2 : ℤ) ^ T * q_d) = (2 : ℤ) ^ pairExpS L M d * (x d + 1) := by
        dsimp only [T]
        rw [← hqd_eq, show (2 : ℤ) ^ L 0 * ((2 : ℤ) ^ (pairExpS L M d - L 0 + 1) * q_d) =
          (2 : ℤ) ^ (L 0 + (pairExpS L M d - L 0)) * (2 * q_d) by rw [pow_add, pow_succ]; ring,
          show L 0 + (pairExpS L M d - L 0) = pairExpS L M d by omega]
      rw [mul_add, h2L0_X0, h2L0_sum, h2L0_rhs, ← hfull]
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)) hmul_eq
  have hcoeff : ts.map (·.coeff) = altTwoCoeffs d := by
    have hgen : ∀ n : ℕ,
        ((List.range n).flatMap fun j =>
          ([⟨-2, pairExpN L M d - pairExpN L M j - L j, pairExpS L M j + L j - L 0⟩,
            ⟨2, pairExpN L M d - pairExpN L M (j + 1), pairExpS L M (j + 1) - L 0⟩] :
              List OrderedUnitTerm)).map (·.coeff) =
        altTwoCoeffs n := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [List.range_succ, List.flatMap_append, List.map_append, ih]
          simp only [List.flatMap_singleton, List.map_cons, List.map_nil]
          have hcons : ∀ m : ℕ, altTwoCoeffs m ++ [-2, 2] = altTwoCoeffs (m + 1) := fun m => by
            induction m with
            | zero => rfl
            | succ m ihn => simp [altTwoCoeffs] at ihn ⊢; exact ihn
          exact hcons n
    exact hgen d
  have hslack : IsOrderedSlack 0 T ts := by
    have hsuf : ∀ (r k : ℕ), 1 ≤ r → k + r = d →
        IsOrderedSlack 0 T (((List.range r).map (k + ·)).flatMap fun j =>
          ([⟨-2, pairExpN L M d - pairExpN L M j - L j, pairExpS L M j + L j - L 0⟩,
            ⟨2, pairExpN L M d - pairExpN L M (j + 1), pairExpS L M (j + 1) - L 0⟩] :
              List OrderedUnitTerm)) := by
      intro r
      induction r with
      | zero => intro _ h; omega
      | succ r ih =>
          intro k _ hkr
          have hk : k < d := by omega
          have hL0k : L 0 ≤ pairExpS L M k + L k := by
            cases k with
            | zero => simp [pairExpS]
            | succ k' => have := pairExpS_ge_L0 L M (by omega : 1 ≤ k' + 1); omega
          have hLk : 1 ≤ L k := hL k hk
          have hMk : 1 ≤ M k := hM k hk
          have hNk1_le : pairExpN L M (k + 1) ≤ pairExpN L M d := pairExpN_mono L M hk
          have hSk1_le : pairExpS L M (k + 1) ≤ pairExpS L M d :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hk)
          have hrw_r : (List.range (r + 1)).map (k + ·) =
              k :: (List.range r).map ((k + 1) + ·) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [add_zero]; congr 1
            exact List.map_congr_left fun i _ => by dsimp only [Function.comp]; omega
          rw [hrw_r, List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append]
          cases r with
          | zero =>
              have hkd : k + 1 = d := by omega
              simp only [List.range_zero, List.map_nil, List.flatMap_nil]
              refine ⟨by norm_num, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
              · change pairExpS L M k + L k - L 0 < pairExpS L M (k + 1) - L 0
                rw [pairExpS_succ]; omega
              · change pairExpN L M d - pairExpN L M (k + 1) ≤ pairExpN L M d - pairExpN L M k - L k
                rw [pairExpN_succ] at hNk1_le ⊢; omega
              · change pairExpN L M d - pairExpN L M k - L k - (pairExpN L M d - pairExpN L M (k + 1)) ≤
                    pairExpS L M (k + 1) - L 0 - (pairExpS L M k + L k - L 0) + 0
                rw [pairExpN_succ] at hNk1_le ⊢; rw [pairExpS_succ]; omega
              · change pairExpS L M (k + 1) - L 0 < T
                dsimp only [T]; rw [hkd]; omega
              · change pairExpN L M d - pairExpN L M (k + 1) ≤ T - (pairExpS L M (k + 1) - L 0) + 0
                rw [hkd, Nat.sub_self]; omega
          | succ r' =>
              have hk1_lt : k + 1 < d := by omega
              have htail := ih (k + 1) (by omega) (by omega)
              have hrw_tail : (List.range (r' + 1)).map ((k + 1) + ·) =
                  (k + 1) :: (List.range r').map ((k + 2) + ·) := by
                rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                simp only [add_zero]; congr 1
                exact List.map_congr_left fun i _ => by dsimp only [Function.comp]; omega
              rw [hrw_tail, List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append] at htail ⊢
              have hL0k1 : L 0 ≤ pairExpS L M (k + 1) := pairExpS_ge_L0 L M (by omega)
              have hLk1 : 1 ≤ L (k + 1) := hL (k + 1) hk1_lt
              have hNk2_le : pairExpN L M (k + 2) ≤ pairExpN L M d := pairExpN_mono L M hk1_lt
              refine ⟨by norm_num, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, htail⟩
              · change pairExpS L M k + L k - L 0 < pairExpS L M (k + 1) - L 0
                rw [pairExpS_succ]; omega
              · change pairExpN L M d - pairExpN L M (k + 1) ≤ pairExpN L M d - pairExpN L M k - L k
                rw [pairExpN_succ] at hNk1_le ⊢; omega
              · change pairExpN L M d - pairExpN L M k - L k - (pairExpN L M d - pairExpN L M (k + 1)) ≤
                    pairExpS L M (k + 1) - L 0 - (pairExpS L M k + L k - L 0) + 0
                rw [pairExpN_succ] at hNk1_le ⊢; rw [pairExpS_succ]; omega
              · change pairExpS L M (k + 1) - L 0 < pairExpS L M (k + 1) + L (k + 1) - L 0
                omega
              · change pairExpN L M d - pairExpN L M (k + 1) - L (k + 1) ≤
                    pairExpN L M d - pairExpN L M (k + 1)
                omega
              · change pairExpN L M d - pairExpN L M (k + 1) -
                    (pairExpN L M d - pairExpN L M (k + 1) - L (k + 1)) ≤
                    pairExpS L M (k + 1) + L (k + 1) - L 0 - (pairExpS L M (k + 1) - L 0) + 0
                omega
    have h0 := hsuf d 0 hd (by omega)
    simpa [ts, zeroZeroFreeTerms] using h0
  have hE0 : ∀ h : 0 < ts.length, (ts[0]'h).E = 0 := by
    intro _
    have hdef : List.range d = 0 :: (List.range (d - 1)).map (· + 1) := by
      rw [show d = (d - 1) + 1 by omega, List.range_succ_eq_map]; rfl
    simp [ts, zeroZeroFreeTerms, hdef, pairExpS]
  have hht : ∀ t ∈ ts, |(t.eval : ℝ)| ≤ 4 * (2 : ℝ) ^ T * |(q_d : ℝ)| := by
    intro t ht
    dsimp only [ts, zeroZeroFreeTerms] at ht
    rcases List.mem_flatMap.mp ht with ⟨j, hjr, htj⟩
    have hj : j < d := List.mem_range.mp hjr
    have hL0j : L 0 ≤ pairExpS L M j + L j := by
      cases j with
      | zero => simp [pairExpS]
      | succ j' => have := pairExpS_ge_L0 L M (by omega : 1 ≤ j' + 1); omega
    have hpair_le :
        2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
          (2 : ℤ) ^ (pairExpS L M j + L j - L 0) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) ≤
        (2 : ℤ) ^ T * q_d := by
      have hsingle :
          2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
            (2 : ℤ) ^ (pairExpS L M j + L j - L 0) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) ≤ unitSum ts := by
        rw [hunitSum_eq]
        exact Finset.single_le_sum (fun i hi => (hpair_pos i (Finset.mem_range.mp hi)).le)
          (Finset.mem_range.mpr hj)
      have hX0_nn : 0 ≤ X₀ := by dsimp only [X₀]; positivity
      linarith
    have ht1_le :
        2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
          (2 : ℤ) ^ (pairExpS L M (j + 1) - L 0) ≤
        4 * ((2 : ℤ) ^ T * q_d) := by
      have hS_sp : pairExpS L M (j + 1) - L 0 = (pairExpS L M j + L j - L 0) + 2 * M j := by
        rw [pairExpS_succ]; omega
      rw [hS_sp, pow_add, show (2 : ℤ) ^ (2 * M j) = (4 : ℤ) ^ M j by rw [pow_mul]; norm_num]
      have h4 := four_pow_le_four_mul_sub_three_pow (hM j hj)
      have hfac_nn : 0 ≤ 2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
          (2 : ℤ) ^ (pairExpS L M j + L j - L 0) := by positivity
      nlinarith
    have hbd_Z : |t.eval| ≤ 4 * ((2 : ℤ) ^ T * q_d) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at htj
      rcases htj with rfl | rfl
      · have hN_le : pairExpN L M (j + 1) ≤ pairExpN L M d := pairExpN_mono L M hj
        have hN_sp : pairExpN L M d - pairExpN L M j - L j =
            (pairExpN L M d - pairExpN L M (j + 1)) + M j := by
          rw [pairExpN_succ] at hN_le ⊢; omega
        have hS_sp : pairExpS L M (j + 1) - L 0 = (pairExpS L M j + L j - L 0) + 2 * M j := by
          rw [pairExpS_succ]; omega
        have h34 : (3 : ℤ) ^ M j ≤ (4 : ℤ) ^ M j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hfac_nn : 0 ≤ 2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
            (2 : ℤ) ^ (pairExpS L M j + L j - L 0) := by positivity
        change |-2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M j - L j) *
            (2 : ℤ) ^ (pairExpS L M j + L j - L 0)| ≤ _
        rw [show -2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M j - L j) *
            (2 : ℤ) ^ (pairExpS L M j + L j - L 0) =
          -(2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
            (2 : ℤ) ^ (pairExpS L M j + L j - L 0) * (3 : ℤ) ^ M j) by
          rw [hN_sp, pow_add]; ring, abs_neg, abs_of_nonneg (by positivity)]
        rw [hS_sp, pow_add, show (2 : ℤ) ^ (2 * M j) = (4 : ℤ) ^ M j by rw [pow_mul]; norm_num] at ht1_le
        nlinarith
      · change |2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
            (2 : ℤ) ^ (pairExpS L M (j + 1) - L 0)| ≤ _
        rw [abs_of_nonneg (by positivity)]
        exact ht1_le
    have hbd_R : |(t.eval : ℝ)| ≤ 4 * ((2 : ℝ) ^ T * (q_d : ℝ)) := by exact_mod_cast hbd_Z
    have hqd_abs_R : |(q_d : ℝ)| = (q_d : ℝ) := abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ q_d))
    rw [hqd_abs_R]; linarith
  have hqd_abs : 1 ≤ |q_d| := by rw [abs_of_nonneg (by omega : 0 ≤ q_d)]; exact hqd_ge1
  exact ⟨hT_ge1, hqd_abs, hcoeff, hslack, hE0, hsum_scaled, hht⟩

/-- **Conditional `#598` Schlickewei Upgrade on `00`-Free Super-Blocks (`K = 0`, `B_ht = 4`):**
Zero extra primes beyond `{2, 3}` because `2^v - 3 ∈ {-1, +1}` for `v ∈ {1, 2}`. -/
theorem zeroZeroFree_superblock_schlickewei_contraction
    (hsch : SchlickeweiSAdicSubspaceProp) (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L M : ℕ → ℕ) (x : ℕ → ℤ) (q₀ : ℤ),
        (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
        x d % 2 = 1 → 1 ≤ x d →
        x 0 + 1 = (2 : ℤ) ^ L 0 * q₀ → q₀ % 2 = 1 → 1 ≤ q₀ →
        (∀ j < d,
          (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + 1) =
            (3 : ℤ) ^ (L j + M j) * (x j + 1) +
              2 * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
        (x d + 1 : ℝ) ≤ C ∨
          (2 : ℝ) ^ (pairExpS L M d - L 0 + 1) ≤
            C * (q₀ : ℝ) *
              ((2 : ℝ) ^ (pairExpS L M d - L 0 + 1) * (((x d + 1) / 2 : ℤ) : ℝ)) ^ ε := by
  have hcs_ne : altTwoCoeffs d ≠ [] := by
    intro h; have := altTwoCoeffs_length d; rw [h] at this; simp at this; omega
  obtain ⟨C, hC_pos, hbd⟩ := schlickewei_discharges_ordered_slack_system hsch
    (altTwoCoeffs d) 0 4 ε hcs_ne (altTwoCoeffs_ne_zero d) (by norm_num) hε
  refine ⟨C, hC_pos, fun L M x q₀ hL hM hxd_odd hxd_pos hq0_eq hq0_odd hq0_pos hpair => ?_⟩
  obtain ⟨hT1, hqd1, hcmap, hsl, hE0, hsum, hht⟩ :=
    zeroZeroFree_chain_ordered_unit_system hd hL hM hxd_odd hxd_pos hq0_eq hq0_pos hpair
  set T : ℕ := pairExpS L M d - L 0 + 1
  set X₀ : ℤ := (3 : ℤ) ^ pairExpN L M d * q₀
  set q_d : ℤ := (x d + 1) / 2
  set ts : List OrderedUnitTerm := zeroZeroFreeTerms L M d
  have hX0_odd : X₀ % 2 = 1 := by
    have h3odd : ∀ n : ℕ, ((3 : ℤ) ^ n) % 2 = 1 := fun n => by
      induction n with
      | zero => norm_num
      | succ n ih => rw [pow_succ']; omega
    dsimp only [X₀]
    rw [Int.mul_emod, h3odd, hq0_odd]; norm_num
  have hq0_abs : 1 ≤ |q₀| := by rw [abs_of_nonneg (by omega : 0 ≤ q₀)]; exact hq0_pos
  have hres := hbd T X₀ q_d q₀ ts hT1 hX0_odd hq0_abs hqd1
    ⟨pairExpN L M d, rfl⟩ hcmap hsl hE0 hsum hht
  have hqd_eq : 2 * q_d = x d + 1 := by dsimp only [q_d]; omega
  rcases hres with ⟨hl, hcol⟩ | hgrow
  · left
    have hE_lt : (ts[ts.length - 1]'hl).E < T := isOrderedSlack_E_lt_T hsl _ hl
    have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (T - (ts[ts.length - 1]'hl).E) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (T - (ts[ts.length - 1]'hl).E) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have hqd_pos : (0 : ℝ) < (q_d : ℝ) := by exact_mod_cast (by omega : 0 < q_d)
    rw [abs_of_pos hqd_pos] at hcol
    have hxd_eqR : (x d + 1 : ℝ) = 2 * (q_d : ℝ) := by exact_mod_cast hqd_eq.symm
    nlinarith
  · right
    rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ q₀) : (0 : ℝ) ≤ (q₀ : ℝ)),
      abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ q_d) : (0 : ℝ) ≤ (q_d : ℝ))] at hgrow
    exact hgrow

/-! ## 3. Principal Declaration (`#637`) -/

/-- **Principal `#637` Bundle (`0` Axioms for Pillar 1, Conditional `#598` Schlickewei for Pillar 2).** -/
theorem frontier_cycle_asc_run_wu_floor_and_superblock_schlickewei_core :
    (∃ (C₉ : ℝ) (M₀ : ℕ), 0 < C₉ ∧ 4 ≤ M₀ ∧
      ∀ W : FrontierCycleWitness, M₀ ≤ W.x_min →
        let L := Nat.floor ((3 * (W.x_min : ℝ) / (2 * C₉)) ^ ((1 : ℝ) / 10))
        1 ≤ L ∧
        IsStrictBallotWord L (shortcutParityWord W.x_min) ∧
        (1 / 40 : ℝ) * Real.log (W.x_min : ℝ) ≤
          (ascRunCount L (shortcutParityWord W.x_min) : ℝ)) ∧
    (SchlickeweiSAdicSubspaceProp → ∀ (d : ℕ), 1 ≤ d → ∀ (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (L M : ℕ → ℕ) (x : ℕ → ℤ) (q₀ : ℤ),
          (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
          x d % 2 = 1 → 1 ≤ x d →
          x 0 + 1 = (2 : ℤ) ^ L 0 * q₀ → q₀ % 2 = 1 → 1 ≤ q₀ →
          (∀ j < d,
            (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + 1) =
              (3 : ℤ) ^ (L j + M j) * (x j + 1) +
                2 * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
          (x d + 1 : ℝ) ≤ C ∨
            (2 : ℝ) ^ (pairExpS L M d - L 0 + 1) ≤
              C * (q₀ : ℝ) *
                ((2 : ℝ) ^ (pairExpS L M d - L 0 + 1) * (((x d + 1) / 2 : ℤ) : ℝ)) ^ ε) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨frontier_cycle_wu_horizon_forces_log_ascRun,
   fun hsch d hd ε hε => zeroZeroFree_superblock_schlickewei_contraction hsch d hd ε hε,
   ⟨false, rfl⟩⟩

lemma pair_small_step_bound_c {c : ℤ} {Lj Mj : ℕ} {xj xj1 : ℤ} {b : ℕ}
    (hc : 1 ≤ c) (_hb : 1 ≤ b) (_hL : 1 ≤ Lj) (_hM : 1 ≤ Mj) (_hxj_gt : c < xj) (hxj1_gt : c < xj1)
    (hxj_le : xj + c ≤ (b : ℤ)) (hdvd : (2 : ℤ) ^ Lj ∣ (xj + c))
    (hpair : (2 : ℤ) ^ (Lj + 2 * Mj) * (xj1 + c) =
      (3 : ℤ) ^ (Lj + Mj) * (xj + c) + 2 * c * (2 : ℤ) ^ Lj * ((4 : ℤ) ^ Mj - (3 : ℤ) ^ Mj)) :
    Lj + 2 * Mj ≤ 3 * b ^ 2 ∧ xj1 + c ≤ ((b ^ 2 : ℕ) : ℤ) := by
  have h2L_le : (2 : ℤ) ^ Lj ≤ xj + c := Int.le_of_dvd (by omega) hdvd
  have hL_le : Lj ≤ b := by
    have hlt : (Lj : ℤ) < (2 : ℤ) ^ Lj := by exact_mod_cast (Nat.lt_two_pow_self (n := Lj))
    exact_mod_cast (by linarith : (Lj : ℤ) ≤ (b : ℤ))
  rcases hdvd with ⟨qj, hqj⟩
  have hqj_pos : 1 ≤ qj := by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) Lj]
  have hdiv4 : (4 : ℤ) ^ Mj * (xj1 - c) = (3 : ℤ) ^ Mj * ((3 : ℤ) ^ Lj * qj - 2 * c) := by
    have h2m : (2 : ℤ) ^ (Lj + 2 * Mj) = (2 : ℤ) ^ Lj * (4 : ℤ) ^ Mj := by
      rw [pow_add, pow_mul]; norm_num
    have h3m : (3 : ℤ) ^ (Lj + Mj) = (3 : ℤ) ^ Lj * (3 : ℤ) ^ Mj := by rw [pow_add]
    have heq : (2 : ℤ) ^ Lj * ((4 : ℤ) ^ Mj * (xj1 - c)) =
        (2 : ℤ) ^ Lj * ((3 : ℤ) ^ Mj * ((3 : ℤ) ^ Lj * qj - 2 * c)) := by
      rw [hqj, h2m, h3m] at hpair; linarith
    exact mul_left_cancel₀ (pow_pos (by norm_num : (0 : ℤ) < 2) Lj).ne' heq
  have hxp_gt : 2 * c < (3 : ℤ) ^ Lj * qj := by
    have hpos_l : 0 < (4 : ℤ) ^ Mj * (xj1 - c) := mul_pos (by positivity) (by omega)
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) Mj]
  have hxp_le : (3 : ℤ) ^ Lj * qj ≤ (b : ℤ) ^ 2 := by
    have h32 : (3 : ℤ) ^ Lj ≤ (2 : ℤ) ^ Lj * (2 : ℤ) ^ Lj := by
      have h : (3 : ℤ) ^ Lj ≤ (4 : ℤ) ^ Lj := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rwa [show (4 : ℤ) ^ Lj = (2 : ℤ) ^ Lj * (2 : ℤ) ^ Lj by rw [← mul_pow]; norm_num] at h
    have h1 : (3 : ℤ) ^ Lj * qj ≤ (2 : ℤ) ^ Lj * (xj + c) := by nlinarith [hqj]
    nlinarith
  have h3M_le : (3 : ℤ) ^ Mj ≤ (3 : ℤ) ^ Lj * qj - 2 * c := by
    have hcop : IsCoprime ((3 : ℤ) ^ Mj) ((4 : ℤ) ^ Mj) := (by decide : IsCoprime (3 : ℤ) 4).pow
    have h4 : (4 : ℤ) ^ Mj ∣ ((3 : ℤ) ^ Lj * qj - 2 * c) :=
      hcop.symm.dvd_of_dvd_mul_left ⟨xj1 - c, by linarith⟩
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans (Int.le_of_dvd (by omega) h4)
  have hM_le : Mj ≤ b ^ 2 := by
    have hlt : (Mj : ℤ) < (3 : ℤ) ^ Mj := by
      have h1 : Mj < 2 ^ Mj := Nat.lt_two_pow_self
      have h2 : 2 ^ Mj ≤ 3 ^ Mj := Nat.pow_le_pow_left (by decide) _
      exact_mod_cast (by omega : Mj < 3 ^ Mj)
    exact_mod_cast (by linarith : (Mj : ℤ) ≤ (b : ℤ) ^ 2)
  have hx1_le : xj1 - c ≤ (3 : ℤ) ^ Lj * qj - 2 * c := by
    have h34 : (3 : ℤ) ^ Mj ≤ (4 : ℤ) ^ Mj := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 4) Mj]
  refine ⟨by nlinarith, ?_⟩
  push_cast; linarith

end

end CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore

/- APAF Bioinformatics | CycleAscRunWuFloorAndSuperBlockSchlickeweiCore.lean | Approved | 2026-12-24 -/
