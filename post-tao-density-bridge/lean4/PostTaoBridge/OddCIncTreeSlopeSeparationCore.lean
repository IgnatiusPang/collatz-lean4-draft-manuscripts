/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCAboveMinBackwardTreeBase
import PostTaoBridge.OddCIncTreeSlopeSeparationCert

/-!
# Odd-`c` Strictly-Increasing Backward-Tree Slope Separation (`PT #311` Core)

Unconditional, `c`-independent, zero-`PT #298`, zero-legacy-hub main theorems built on
`PostTaoBridge.OddCIncTreeSlopeSeparationCert` and `PostTaoBridge.OddCAboveMinBackwardTreeBase`:

1. **`incTree5_card_le_zero_state_eleven_twentieths`** (`α = 11/20`, `C = 78`):
   `0`-state closed-form upper bound on `incTreeP 5 c b N`.
2. **`incTree5_card_le_mod5_seven_twentieths`** (`α = 7/20`, `C = 209`):
   `4`-state mod-`5` / `20`-lift mod-`25` upper bound with exact period-`4` tail.
3. **`incTree5_card_le_mod5_two_fifths`** (`α = 2/5`, `C = 29`):
   tighter `4`-state mod-`5` / `20`-lift mod-`25` upper bound.
4. **`three_x_c_vs_five_x_c_inc_tree_power_law_separation`**:
   unconditional `O(N^{-1/20})` power-law separation pairing
   `incTree5_card_le_mod5_seven_twentieths` with `incTree3_card_ge_two_fifths` (`PT #308`
   mod-`9` / mod-`27` certificate).
5. **`five_x_one_descending_a1_chain_obstruction`**:
   infinite family of length `4 * m + 2` descending `a = 1` chains for `5x + 1`.
6. **`pt311_nonvacuity_and_foil_witnesses`** and principal bundle
   **`odd_c_inc_tree_slope_separation_core`**.

**Scope limit:** Separates strictly-increasing backward trees `incTreeP 3` and `incTreeP 5` only.
Does not bound the full `5x + 1` basin (which contains descending `a = 1, 2` steps), and does not
close the Collatz conjecture or Wall 3 Q1.

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCIncTreeSlopeSeparationCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCAboveMinBackwardTreeBase
open PostTaoBridge.OddCIncTreeSlopeSeparationCert

/-! ## 1. `incTreeP 5` Union Bound & Upper Bounds (`0`-State `11/20`, Mod-`5` `7/20`, `2/5`) -/

private lemma incTree5_union_bound {c u N u25 : ℕ} (hc_pos : 1 ≤ c) (hc5 : c % 5 ≠ 0)
    (hu5 : u % 5 ≠ 0) (hu25_eq : (u25 * c) % 25 = u % 25) :
    let A := (Finset.range (5 * N + c + 1)).filter
      (fun a => 3 ≤ a ∧ (2 ^ a * u25) % 5 = 1 ∧ ((2 ^ a * u25 - 1) / 5) % 5 ≠ 0)
    (incTreeP 5 c u N).card ≤ 1 + ∑ a ∈ A, (incTreeP 5 c ((2 ^ a * u - c) / 5) N).card := by
  intro A
  let sub : ℕ → Finset ℕ := fun a => incTreeP 5 c ((2 ^ a * u - c) / 5) N
  have hsub_all : incTreeP 5 c u N ⊆ insert u (A.biUnion sub) := fun z hz => by
    have hz' := mem_incTreeP.mp hz
    rcases reachesIncP_head_step hz'.2.2 with rfl | ⟨y, huy, hyz⟩
    · exact Finset.mem_insert_self _ _
    · obtain ⟨_, _, _, hy5, hlt, a, _, heq⟩ := huy
      have ha3 : 3 ≤ a := isIncStep5_exp_ge_three hc_pos hlt heq
      have hy_le_N : y ≤ N :=
        le_trans (reachesIncP_le hyz) (Nat.le_of_lt_succ (Finset.mem_Ico.mp hz'.1).2)
      have hprops := child5_mod25_props hc5 hu5 hy5 hu25_eq ha3 heq
      have ha_lt : a < 5 * N + c + 1 := by
        have h1 : a < 2 ^ a := Nat.lt_two_pow_self
        have hu_pos : 1 ≤ u := by omega
        have h2 : 2 ^ a ≤ 2 ^ a * u := Nat.le_mul_of_pos_right _ hu_pos
        omega
      have ha_mem : a ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ha_lt, ha3, hprops.1, hprops.2.2.1⟩
      have hy_eq : (2 ^ a * u - c) / 5 = y := by omega
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, ha_mem, ?_⟩)
      exact mem_incTreeP.mpr ⟨hz'.1, hz'.2.1, hy_eq ▸ hyz⟩
  calc (incTreeP 5 c u N).card
      ≤ (insert u (A.biUnion sub)).card := Finset.card_le_card hsub_all
    _ ≤ 1 + (A.biUnion sub).card := by
        calc (insert u (A.biUnion sub)).card ≤ (A.biUnion sub).card + 1 := Finset.card_insert_le _ _
          _ = 1 + (A.biUnion sub).card := add_comm _ _
    _ ≤ 1 + ∑ a ∈ A, (sub a).card := Nat.add_le_add_left Finset.card_biUnion_le 1

private lemma incTree5_empty_of_gt {c y N : ℕ} (hy : N < y) : incTreeP 5 c y N = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  have hz' := mem_incTreeP.mp hz
  have hle := reachesIncP_le hz'.2.2
  have hzN := Nat.le_of_lt_succ (Finset.mem_Ico.mp hz'.1).2
  omega

/-- Pillar 1: `0`-state closed-form `5x + c` upper bound (`α = 11/20`, `C = 78`). -/
theorem incTree5_card_le_zero_state_eleven_twentieths {c b N : ℕ}
    (hc_odd : c % 2 = 1) (hc5 : c % 5 ≠ 0)
    (hb_odd : b % 2 = 1) (hb5 : b % 5 ≠ 0) (hbc : c < 3 * b) (hN : b ≤ N) :
    ((incTreeP 5 c b N).card : ℝ) ≤
      78 * (((N : ℝ) - (c : ℝ) / 3) / ((b : ℝ) - (c : ℝ) / 3)) ^ ((11 : ℝ) / 20) := by
  have hc_pos : 1 ≤ c := by omega
  have hu58 : ((5 : ℝ) / 8) ^ ((11 : ℝ) / 20) ≤ (772208 : ℝ) / 1000000 := by
    have h := rpow_le_div_of_pow_le (p := 11) (q := 20) (num := 5) (den := 8)
      (w := 772208) (S := 1000000) (by decide) (by decide) (by decide) (by norm_num)
    simpa using h
  have hu16 : ((1 : ℝ) / 16) ^ ((11 : ℝ) / 20) ≤ (217638 : ℝ) / 1000000 := by
    have h := rpow_le_div_of_pow_le (p := 11) (q := 20) (num := 1) (den := 16)
      (w := 217638) (S := 1000000) (by decide) (by decide) (by decide) (by norm_num)
    simpa using h
  have hrho : ((5 : ℝ) / (2 : ℝ) ^ (3 : ℕ)) ^ ((11 : ℝ) / 20) /
      (1 - ((1 : ℝ) / 16) ^ ((11 : ℝ) / 20)) ≤ (77 : ℝ) / 78 := by
    have hden : (782362 : ℝ) / 1000000 ≤ 1 - ((1 : ℝ) / 16) ^ ((11 : ℝ) / 20) := by linarith
    rw [show ((5 : ℝ) / (2 : ℝ) ^ (3 : ℕ)) = (5 : ℝ) / 8 by norm_num]
    calc ((5 : ℝ) / 8) ^ ((11 : ℝ) / 20) / (1 - ((1 : ℝ) / 16) ^ ((11 : ℝ) / 20))
        ≤ ((772208 : ℝ) / 1000000) / ((782362 : ℝ) / 1000000) :=
          div_le_div₀ (by norm_num) hu58 (by norm_num) hden
      _ ≤ (77 : ℝ) / 78 := by norm_num
  suffices hmain : ∀ d u : ℕ, u % 2 = 1 → u % 5 ≠ 0 → c < 3 * u → u ≤ N → N - u = d →
      ((incTreeP 5 c u N).card : ℝ) ≤
        78 * (((N : ℝ) - (c : ℝ) / 3) / ((u : ℝ) - (c : ℝ) / 3)) ^ ((11 : ℝ) / 20) from
    hmain (N - b) b hb_odd hb5 hbc hN rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u _ hu5 huc huN hd
    obtain ⟨u25, _, hu25_5, hu25_eq⟩ := exists_norm_lift25 hc5 hu5
    let A := (Finset.range (5 * N + c + 1)).filter
      (fun a => 3 ≤ a ∧ (2 ^ a * u25) % 5 = 1 ∧ ((2 ^ a * u25 - 1) / 5) % 5 ≠ 0)
    let child : ℕ → ℕ := fun a => (2 ^ a * u - c) / 5
    have hcard_le : ((incTreeP 5 c u N).card : ℝ) ≤
        1 + ∑ a ∈ A, ((incTreeP 5 c (child a) N).card : ℝ) := by
      exact_mod_cast incTree5_union_bound hc_pos hc5 hu5 hu25_eq
    set x : ℝ := ((N : ℝ) - (c : ℝ) / 3) / ((u : ℝ) - (c : ℝ) / 3)
    have hu_pos : 0 < (u : ℝ) - (c : ℝ) / 3 := by
      have : (c : ℝ) < 3 * (u : ℝ) := by exact_mod_cast huc
      linarith
    have hx_ge1 : 1 ≤ x := by
      rw [le_div_iff₀ hu_pos]
      have : (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast huN
      linarith
    have hxpow_ge1 : 1 ≤ x ^ ((11 : ℝ) / 20) := Real.one_le_rpow hx_ge1 (by norm_num)
    have hterm : ∀ a ∈ A, ((incTreeP 5 c (child a) N).card : ℝ) ≤
        78 * x ^ ((11 : ℝ) / 20) * ((5 : ℝ) / (2 : ℝ) ^ a) ^ ((11 : ℝ) / 20) := by
      intro a ha
      have ⟨ha3, hmod1, hq5⟩ := (Finset.mem_filter.mp ha).2
      have hst := child5_step_props hc_odd hc5 hu5 huc hu25_5 hu25_eq ha3 hmod1 hq5
      have huy : u < child a := hst.2.1
      by_cases hyN : child a ≤ N
      · have hih := ih (N - child a) (by omega) (child a)
          hst.2.2.1 hst.2.2.2.1 (by omega) hyN rfl
        have hratio := inc5_shift_ratio_le huc huy hyN ha3 hst.1
        have hN_nn : 0 ≤ (N : ℝ) - (c : ℝ) / 3 := by
          have : (child a : ℝ) ≤ (N : ℝ) := by exact_mod_cast hyN
          have : (u : ℝ) < (child a : ℝ) := by exact_mod_cast huy
          linarith
        have hy_pos : 0 < (child a : ℝ) - (c : ℝ) / 3 := by
          have : (u : ℝ) < (child a : ℝ) := by exact_mod_cast huy
          linarith
        have hpow := Real.rpow_le_rpow (div_nonneg hN_nn hy_pos.le) hratio
          (by norm_num : (0 : ℝ) ≤ (11 : ℝ) / 20)
        rw [Real.mul_rpow (by positivity) (div_nonneg hN_nn hu_pos.le)] at hpow
        calc ((incTreeP 5 c (child a) N).card : ℝ)
            ≤ 78 * (((N : ℝ) - (c : ℝ) / 3) / ((child a : ℝ) - (c : ℝ) / 3)) ^ ((11 : ℝ) / 20) := hih
          _ ≤ 78 * (((5 : ℝ) / (2 : ℝ) ^ a) ^ ((11 : ℝ) / 20) * x ^ ((11 : ℝ) / 20)) :=
              mul_le_mul_of_nonneg_left hpow (by norm_num)
          _ = 78 * x ^ ((11 : ℝ) / 20) * ((5 : ℝ) / (2 : ℝ) ^ a) ^ ((11 : ℝ) / 20) := by ring
      · rw [incTree5_empty_of_gt (by omega), Finset.card_empty, Nat.cast_zero]; positivity
    have hsum : ∑ a ∈ A, ((5 : ℝ) / (2 : ℝ) ^ a) ^ ((11 : ℝ) / 20) ≤ (77 : ℝ) / 78 :=
      (mod4_geom_sum_le (a_min := 3) (by norm_num)
        (fun a ha => (Finset.mem_filter.mp ha).2.1)
        (fun a ha => (Finset.mem_filter.mp ha).2.2.1)).trans hrho
    calc ((incTreeP 5 c u N).card : ℝ)
        ≤ 1 + ∑ a ∈ A, 78 * x ^ ((11 : ℝ) / 20) * ((5 : ℝ) / (2 : ℝ) ^ a) ^ ((11 : ℝ) / 20) := by
          linarith [Finset.sum_le_sum hterm]
      _ = 1 + 78 * x ^ ((11 : ℝ) / 20) * ∑ a ∈ A, ((5 : ℝ) / (2 : ℝ) ^ a) ^ ((11 : ℝ) / 20) := by
          rw [← Finset.mul_sum]
      _ ≤ 1 + 78 * x ^ ((11 : ℝ) / 20) * ((77 : ℝ) / 78) := by
          have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 78 * x ^ ((11 : ℝ) / 20))
          linarith
      _ ≤ 78 * x ^ ((11 : ℝ) / 20) := by linarith

/-- Generic mod-`5` / `20`-lift mod-`25` upper-bound engine for `incTreeP 5`. -/
private lemma incTree5_card_le_mod5_generic {lam w : ℕ → ℕ} {w_tail C : ℕ} {α : ℝ}
    (hα : 0 < α)
    (hlam_le : ∀ s, 1 ≤ s → s ≤ 4 → lam s ≤ 1000)
    (hw_ge : ∀ a, 3 ≤ a → a ≤ 22 → ((5 : ℝ) / (2 : ℝ) ^ a) ^ α ≤ (w a : ℝ) / 1000000)
    (htail_ge : ((5 : ℝ) / (2 : ℝ) ^ (23 : ℕ)) ^ α / (1 - ((1 : ℝ) / 16) ^ α) ≤
      (w_tail : ℝ) / 1000000)
    (hlift : ∀ u25 < 25, u25 % 5 ≠ 0 →
      1000 * 1000000 + C * (certChildSum5 lam w u25 + w_tail * 1000) ≤
        C * (lam (u25 % 5) * 1000000))
    {c b N : ℕ} (hc_odd : c % 2 = 1) (hc5 : c % 5 ≠ 0)
    (hb_odd : b % 2 = 1) (hb5 : b % 5 ≠ 0) (hbc : c < 3 * b) (hN : b ≤ N) :
    ((incTreeP 5 c b N).card : ℝ) ≤
      (C : ℝ) * (((N : ℝ) - (c : ℝ) / 3) / ((b : ℝ) - (c : ℝ) / 3)) ^ α := by
  have hc_pos : 1 ≤ c := by omega
  have hmain : ∀ d u : ℕ, u % 2 = 1 → u % 5 ≠ 0 → c < 3 * u → u ≤ N → N - u = d →
      ((incTreeP 5 c u N).card : ℝ) ≤
        (C : ℝ) * ((lam (normState5 c u) : ℝ) / 1000) *
          (((N : ℝ) - (c : ℝ) / 3) / ((u : ℝ) - (c : ℝ) / 3)) ^ α := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro u _ hu5 huc huN hd
      obtain ⟨u25, hu25_lt, hu25_5, hu25_eq⟩ := exists_norm_lift25 hc5 hu5
      have hu25_mod5 : normState5 c u = u25 % 5 := by
        refine normState5_eq_of_mul_mod5 hc5 hu5 (Nat.mod_lt _ (by decide)) ?_
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have := congrArg (· % 5) hu25_eq
        simpa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)] using this
      let A := (Finset.range (5 * N + c + 1)).filter
        (fun a => 3 ≤ a ∧ (2 ^ a * u25) % 5 = 1 ∧ ((2 ^ a * u25 - 1) / 5) % 5 ≠ 0)
      let child : ℕ → ℕ := fun a => (2 ^ a * u - c) / 5
      have hcard_le : ((incTreeP 5 c u N).card : ℝ) ≤
          1 + ∑ a ∈ A, ((incTreeP 5 c (child a) N).card : ℝ) := by
        exact_mod_cast incTree5_union_bound hc_pos hc5 hu5 hu25_eq
      set x : ℝ := ((N : ℝ) - (c : ℝ) / 3) / ((u : ℝ) - (c : ℝ) / 3)
      have hu_pos : 0 < (u : ℝ) - (c : ℝ) / 3 := by
        have : (c : ℝ) < 3 * (u : ℝ) := by exact_mod_cast huc
        linarith
      have hx_ge1 : 1 ≤ x := by
        rw [le_div_iff₀ hu_pos]
        have : (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast huN
        linarith
      have hxpow_ge1 : 1 ≤ x ^ α := Real.one_le_rpow hx_ge1 hα.le
      let f : ℕ → ℝ := fun a =>
        ((5 : ℝ) / (2 : ℝ) ^ a) ^ α * (lam (((2 ^ a * u25 - 1) / 5) % 5) : ℝ)
      have hterm : ∀ a ∈ A, ((incTreeP 5 c (child a) N).card : ℝ) ≤
          (C : ℝ) * x ^ α / 1000 * f a := by
        intro a ha
        have ⟨ha3, hmod1, hq5⟩ := (Finset.mem_filter.mp ha).2
        have hst := child5_step_props hc_odd hc5 hu5 huc hu25_5 hu25_eq ha3 hmod1 hq5
        have huy : u < child a := hst.2.1
        by_cases hyN : child a ≤ N
        · have hih := ih (N - child a) (by omega) (child a)
            hst.2.2.1 hst.2.2.2.1 (by omega) hyN rfl
          have hratio := inc5_shift_ratio_le huc huy hyN ha3 hst.1
          have hN_nn : 0 ≤ (N : ℝ) - (c : ℝ) / 3 := by
            have : (child a : ℝ) ≤ (N : ℝ) := by exact_mod_cast hyN
            have : (u : ℝ) < (child a : ℝ) := by exact_mod_cast huy
            linarith
          have hy_pos : 0 < (child a : ℝ) - (c : ℝ) / 3 := by
            have : (u : ℝ) < (child a : ℝ) := by exact_mod_cast huy
            linarith
          have hpow := Real.rpow_le_rpow (div_nonneg hN_nn hy_pos.le) hratio hα.le
          rw [Real.mul_rpow (by positivity) (div_nonneg hN_nn hu_pos.le)] at hpow
          rw [hst.2.2.2.2] at hih
          calc ((incTreeP 5 c (child a) N).card : ℝ)
              ≤ (C : ℝ) * ((lam (((2 ^ a * u25 - 1) / 5) % 5) : ℝ) / 1000) *
                  (((N : ℝ) - (c : ℝ) / 3) / ((child a : ℝ) - (c : ℝ) / 3)) ^ α := hih
            _ ≤ (C : ℝ) * ((lam (((2 ^ a * u25 - 1) / 5) % 5) : ℝ) / 1000) *
                  (((5 : ℝ) / (2 : ℝ) ^ a) ^ α * x ^ α) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = (C : ℝ) * x ^ α / 1000 * f a := by dsimp only [f]; ring
        · rw [incTree5_empty_of_gt (by omega), Finset.card_empty, Nat.cast_zero]; positivity
      let Alo := A.filter (fun a => a ≤ 22)
      let Ahi := A.filter (fun a => 23 ≤ a)
      have hsplit_sum : ∑ a ∈ A, f a = ∑ a ∈ Alo, f a + ∑ a ∈ Ahi, f a := by
        have hunion : A = Alo ∪ Ahi := by
          ext a
          simp only [Alo, Ahi, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro ha; by_cases h : a ≤ 22
            · exact Or.inl ⟨ha, h⟩
            · exact Or.inr ⟨ha, by omega⟩
          · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
        have hdisj : Disjoint Alo Ahi := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        conv_lhs => rw [hunion]
        exact Finset.sum_union hdisj
      have hlo_sub : Alo ⊆ certExpList5.toFinset.filter (fun a => certValidExp5 u25 a = true) := by
        intro a ha
        have ⟨haA, ha22⟩ := Finset.mem_filter.mp ha
        have ⟨ha3, hmod1, hq5⟩ := (Finset.mem_filter.mp haA).2
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, ?_⟩
        · simp only [certExpList5, List.mem_cons, List.not_mem_nil, or_false]; omega
        · simp only [certValidExp5, decide_eq_true_eq]
          have hu25_pos : 1 ≤ u25 := by
            by_contra h0
            have hz : u25 = 0 := by omega
            rw [hz] at hu25_5
            exact hu25_5 rfl
          have h2ge : 8 ≤ 2 ^ a := calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha3
          have hge : 1 ≤ 2 ^ a * u25 := by nlinarith
          exact ⟨by omega, hq5⟩
      have hlo_le : ∑ a ∈ Alo, f a ≤ (certChildSum5 lam w u25 : ℝ) / 1000000 := by
        rw [certChildSum5_eq_finset_sum]
        calc ∑ a ∈ Alo, f a
            ≤ ∑ a ∈ certExpList5.toFinset.filter (fun a => certValidExp5 u25 a = true), f a :=
              Finset.sum_le_sum_of_subset_of_nonneg hlo_sub fun _ _ _ => by positivity
          _ ≤ ∑ a ∈ certExpList5.toFinset.filter (fun a => certValidExp5 u25 a = true),
                ((w a : ℝ) / 1000000) * (lam (((2 ^ a * u25 - 1) / 5) % 5) : ℝ) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have hmem := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
              have hbd : 3 ≤ a ∧ a ≤ 22 := by
                simp only [certExpList5, List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
              exact mul_le_mul_of_nonneg_right (hw_ge a hbd.1 hbd.2) (by positivity)
          _ = ((∑ a ∈ certExpList5.toFinset.filter (fun a => certValidExp5 u25 a = true),
                w a * lam (((2 ^ a * u25 - 1) / 5) % 5) : ℕ) : ℝ) / 1000000 := by
              rw [Nat.cast_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun a _ => by push_cast; ring
      have hhi_le : ∑ a ∈ Ahi, f a ≤ ((w_tail * 1000 : ℕ) : ℝ) / 1000000 := by
        calc ∑ a ∈ Ahi, f a
            ≤ ∑ a ∈ Ahi, ((5 : ℝ) / (2 : ℝ) ^ a) ^ α * 1000 := by
              refine Finset.sum_le_sum fun a ha => ?_
              have hq5 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2.2
              have hlt5 : ((2 ^ a * u25 - 1) / 5) % 5 < 5 := Nat.mod_lt _ (by decide)
              have hlam_bd : (lam (((2 ^ a * u25 - 1) / 5) % 5) : ℝ) ≤ 1000 := by
                exact_mod_cast hlam_le _ (by omega) (by omega)
              exact mul_le_mul_of_nonneg_left hlam_bd (by positivity)
          _ = (∑ a ∈ Ahi, ((5 : ℝ) / (2 : ℝ) ^ a) ^ α) * 1000 := (Finset.sum_mul _ _ _).symm
          _ ≤ (((5 : ℝ) / (2 : ℝ) ^ (23 : ℕ)) ^ α / (1 - ((1 : ℝ) / 16) ^ α)) * 1000 := by
              refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
              exact mod4_geom_sum_le (a_min := 23) hα
                (fun a ha => (Finset.mem_filter.mp ha).2)
                (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2.1)
          _ ≤ ((w_tail : ℝ) / 1000000) * 1000 :=
              mul_le_mul_of_nonneg_right htail_ge (by norm_num)
          _ = ((w_tail * 1000 : ℕ) : ℝ) / 1000000 := by push_cast; ring
      have htot : ∑ a ∈ A, f a ≤ ((certChildSum5 lam w u25 + w_tail * 1000 : ℕ) : ℝ) / 1000000 := by
        rw [hsplit_sum, Nat.cast_add, add_div]; linarith
      have hl_r : (1000 : ℝ) * 1000000 + (C : ℝ) * ((certChildSum5 lam w u25 + w_tail * 1000 : ℕ) : ℝ) ≤
          (C : ℝ) * ((lam (u25 % 5) : ℝ) * 1000000) := by
        exact_mod_cast hlift u25 hu25_lt hu25_5
      have hcoef : 1 + (C : ℝ) * (((certChildSum5 lam w u25 + w_tail * 1000 : ℕ) : ℝ) / 1000000) / 1000 ≤
          (C : ℝ) * ((lam (u25 % 5) : ℝ) / 1000) := by linarith
      rw [hu25_mod5]
      calc ((incTreeP 5 c u N).card : ℝ)
          ≤ 1 + ∑ a ∈ A, (C : ℝ) * x ^ α / 1000 * f a := by
            linarith [Finset.sum_le_sum hterm]
        _ = 1 + (C : ℝ) * x ^ α / 1000 * ∑ a ∈ A, f a := by rw [← Finset.mul_sum]
        _ ≤ 1 + (C : ℝ) * x ^ α / 1000 *
              (((certChildSum5 lam w u25 + w_tail * 1000 : ℕ) : ℝ) / 1000000) := by
            have := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ (C : ℝ) * x ^ α / 1000)
            linarith
        _ ≤ x ^ α * (1 + (C : ℝ) *
              (((certChildSum5 lam w u25 + w_tail * 1000 : ℕ) : ℝ) / 1000000) / 1000) := by
            linarith [hxpow_ge1]
        _ ≤ x ^ α * ((C : ℝ) * ((lam (u25 % 5) : ℝ) / 1000)) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = (C : ℝ) * ((lam (u25 % 5) : ℝ) / 1000) * x ^ α := by ring
  have hres := hmain (N - b) b hb_odd hb5 hbc hN rfl
  have hns := normState5_spec hc5 hb5
  have hlam_bd : (lam (normState5 c b) : ℝ) ≤ 1000 := by
    exact_mod_cast hlam_le _ (by omega) (by omega)
  have hfac : (lam (normState5 c b) : ℝ) / 1000 ≤ 1 := by linarith
  have hb_pos : 0 < (b : ℝ) - (c : ℝ) / 3 := by
    have : (c : ℝ) < 3 * (b : ℝ) := by exact_mod_cast hbc
    linarith
  have hN_nn : 0 ≤ (N : ℝ) - (c : ℝ) / 3 := by
    have : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  calc ((incTreeP 5 c b N).card : ℝ)
      ≤ (C : ℝ) * ((lam (normState5 c b) : ℝ) / 1000) *
          (((N : ℝ) - (c : ℝ) / 3) / ((b : ℝ) - (c : ℝ) / 3)) ^ α := hres
    _ ≤ (C : ℝ) * 1 * (((N : ℝ) - (c : ℝ) / 3) / ((b : ℝ) - (c : ℝ) / 3)) ^ α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity))
          (Real.rpow_nonneg (div_nonneg hN_nn hb_pos.le) _)
    _ = (C : ℝ) * (((N : ℝ) - (c : ℝ) / 3) / ((b : ℝ) - (c : ℝ) / 3)) ^ α := by ring

/-- Pillar 2: `4`-state mod-`5` / `20`-lift mod-`25` upper bound (`α = 7/20`, `C = 209`). -/
theorem incTree5_card_le_mod5_seven_twentieths {c b N : ℕ}
    (hc_odd : c % 2 = 1) (hc5 : c % 5 ≠ 0)
    (hb_odd : b % 2 = 1) (hb5 : b % 5 ≠ 0) (hbc : c < 3 * b) (hN : b ≤ N) :
    ((incTreeP 5 c b N).card : ℝ) ≤
      209 * (((N : ℝ) - (c : ℝ) / 3) / ((b : ℝ) - (c : ℝ) / 3)) ^ ((7 : ℝ) / 20) :=
  incTree5_card_le_mod5_generic (lam := certLam720) (w := certW720) (w_tail := 10672) (C := 209)
    (α := (7 : ℝ) / 20) (by norm_num)
    (fun s h1 h4 => by interval_cases s <;> decide)
    certW720_rpow_ge cert720_tail_le cert720_lift_ineq
    hc_odd hc5 hb_odd hb5 hbc hN

/-- Pillar 3: tighter `4`-state mod-`5` / `20`-lift mod-`25` upper bound (`α = 2/5`, `C = 29`). -/
theorem incTree5_card_le_mod5_two_fifths {c b N : ℕ}
    (hc_odd : c % 2 = 1) (hc5 : c % 5 ≠ 0)
    (hb_odd : b % 2 = 1) (hb5 : b % 5 ≠ 0) (hbc : c < 3 * b) (hN : b ≤ N) :
    ((incTreeP 5 c b N).card : ℝ) ≤
      29 * (((N : ℝ) - (c : ℝ) / 3) / ((b : ℝ) - (c : ℝ) / 3)) ^ ((2 : ℝ) / 5) :=
  incTree5_card_le_mod5_generic (lam := certLam25) (w := certW25) (w_tail := 4831) (C := 29)
    (α := (2 : ℝ) / 5) (by norm_num)
    (fun s h1 h4 => by interval_cases s <;> decide)
    certW25_rpow_ge cert25_tail_le cert25_lift_ineq
    hc_odd hc5 hb_odd hb5 hbc hN

/-! ## 2. `3x + c` Lower Bound (Reusing `PT #308`) & `O(N^{-1/20})` Separation -/

private lemma incTree3_two_pow_17_div_3_rpow_le_128 :
    ((2 : ℝ) ^ (17 : ℕ) / 3) ^ ((2 : ℝ) / 5) ≤ 128 := by
  have hsq : ((2 : ℝ) ^ (17 : ℕ) / 3) ^ (2 : ℕ) ≤ (128 : ℝ) ^ (5 : ℕ) := by norm_num
  have hroot := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hl : (((2 : ℝ) ^ (17 : ℕ) / 3) ^ (2 : ℕ)) ^ ((1 : ℝ) / 5) =
      ((2 : ℝ) ^ (17 : ℕ) / 3) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hr : ((128 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = 128 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 128)]; norm_num
  rwa [hl, hr] at hroot

/-- Matching `2/5` lower bound directly on `incTreeP 3 c b N`, reusing `PT #308`'s exact
    `6`-state mod-`9` / `18`-lift mod-`27` certificate from `OddCAboveMinBackwardTreeBase`. -/
theorem incTree3_card_ge_two_fifths {c b N : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hb_odd : b % 2 = 1) (hb3 : b % 3 ≠ 0) (hcb : c < b) (hN : b ≤ N) :
    (N : ℝ) ^ ((2 : ℝ) / 5) ≤
      600 * (b : ℝ) ^ ((2 : ℝ) / 5) * ((incTreeP 3 c b N).card : ℝ) := by
  have hmain : ∀ d u : ℕ, u % 2 = 1 → u % 3 ≠ 0 → c < u → u ≤ N → N - u = d →
      ((certLam (normStateC c u) : ℝ) / (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) ≤
        ((incTreeP 3 c u N).card : ℝ) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro u hu_odd hu3 hcu huN hd
      have hns := normStateC_spec hc3 hu3
      have hlam_bd := certLam_bounds hns.2.1 hns.1
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      by_cases hbase : 3 * N < 2 ^ 17 * u
      · have hmem : u ∈ incTreeP 3 c u N :=
          mem_incTreeP.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hu_odd, ReachesIncP.refl⟩
        have hcard1 : (1 : ℝ) ≤ ((incTreeP 3 c u N).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨u, hmem⟩
        have hratio_le : (N : ℝ) / (u : ℝ) ≤ (2 : ℝ) ^ (17 : ℕ) / 3 := by
          rw [div_le_div_iff₀ hu_pos (by norm_num : (0 : ℝ) < 3)]
          have : (3 * N : ℝ) ≤ (2 ^ 17 * u : ℝ) := by exact_mod_cast hbase.le
          linarith
        have hpow_le : ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) ≤ 128 :=
          (Real.rpow_le_rpow (div_nonneg hN_pos.le hu_pos.le) hratio_le
            (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 5)).trans incTree3_two_pow_17_div_3_rpow_le_128
        have hlam_le : (certLam (normStateC c u) : ℝ) ≤ 1000 := by exact_mod_cast hlam_bd.2
        have h1 : (certLam (normStateC c u) : ℝ) / (1000 * 128) ≤ 1 / 128 := by linarith
        have hprod := mul_le_mul h1 hpow_le
          (Real.rpow_nonneg (div_nonneg hN_pos.le hu_pos.le) _) (by norm_num)
        linarith
      · have hbig : 2 ^ 17 * u ≤ 3 * N := by omega
        obtain ⟨u27, hu27_lt, hu27_3, hu27_eq⟩ := exists_norm_lift27 hc3 hu3
        have hu27_mod9 : normStateC c u = u27 % 9 := by
          refine normStateC_eq_of_mul_mod9 hc3 hu3 (Nat.mod_lt _ (by decide)) ?_
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have := congrArg (· % 9) hu27_eq
          simpa [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)] using this
        let A := certExpList.toFinset.filter (fun a => certValidExp u27 a = true)
        let child : ℕ → ℕ := fun a => (2 ^ a * u - c) / 3
        let sub : ℕ → Finset ℕ := fun a => incTreeP 3 c (child a) N
        have hA_bd : ∀ a ∈ A, 2 ≤ a ∧ a ≤ 17 := fun a ha => by
          have hmem := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
          simp only [certExpList, List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
        have hdisj : (A : Set ℕ).PairwiseDisjoint sub := fun a₁ ha₁ a₂ ha₂ hne => by
          have hp₁ := backward_child_props hc_odd hc3 hu_odd hu3 hcu hu27_eq (hA_bd a₁ ha₁).1
            (Finset.mem_filter.mp ha₁).2
          have hp₂ := backward_child_props hc_odd hc3 hu_odd hu3 hcu hu27_eq (hA_bd a₂ ha₂).1
            (Finset.mem_filter.mp ha₂).2
          refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
          have hr₁ := reachesIncP3_imp_reachesStrictlyAboveC (mem_incTreeP.mp hz₁).2.2
          have hr₂ := reachesIncP3_imp_reachesStrictlyAboveC (mem_incTreeP.mp hz₂).2.2
          have hy_eq : child a₁ = child a₂ :=
            reachesStrictlyAboveC_children_disjoint hp₁.2.2.2.2.2.1 hp₂.2.2.2.2.2.1
              hp₁.1 hp₂.1 hr₁ hr₂
          have h2eq : 2 ^ a₁ * u = 2 ^ a₂ * u := by
            dsimp only [child] at hy_eq
            exact hp₁.2.2.1.symm.trans (by rw [hy_eq]; exact hp₂.2.2.1)
          exact hne (Nat.pow_right_injective (by decide : 2 ≤ 2)
            (Nat.eq_of_mul_eq_mul_right (by omega) h2eq))
        have hsub_all : A.biUnion sub ⊆ incTreeP 3 c u N :=
          Finset.biUnion_subset.mpr fun a ha z haz => by
            have ha2 := (hA_bd a ha).1
            have hp := backward_child_props hc_odd hc3 hu_odd hu3 hcu hu27_eq ha2
              (Finset.mem_filter.mp ha).2
            have hz' := mem_incTreeP.mp haz
            have hstep : IsIncStepP 3 c u (child a) :=
              ⟨hu_odd, hu3, hp.2.2.2.1, hp.2.2.2.2.1, hp.1, a, by omega, hp.2.2.1⟩
            exact mem_incTreeP.mpr ⟨hz'.1, hz'.2.1, reachesIncP_prepend hstep hz'.2.2⟩
        have hcard_ge : ∑ a ∈ A, ((sub a).card : ℝ) ≤ ((incTreeP 3 c u N).card : ℝ) := by
          have hc : ∑ a ∈ A, (sub a).card ≤ (incTreeP 3 c u N).card := by
            calc ∑ a ∈ A, (sub a).card = (A.biUnion sub).card := (Finset.card_biUnion hdisj).symm
              _ ≤ (incTreeP 3 c u N).card := Finset.card_le_card hsub_all
          exact_mod_cast hc
        have hchild_sum : ∀ a ∈ A,
            ((certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℕ) : ℝ) /
              (1000000 * (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) ≤ ((sub a).card : ℝ) := by
          intro a ha
          have ⟨ha2, ha17⟩ := hA_bd a ha
          have hp := backward_child_props hc_odd hc3 hu_odd hu3 hcu hu27_eq ha2
            (Finset.mem_filter.mp ha).2
          have hy_le_N : child a ≤ N := by
            have hpow_le : 2 ^ a ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) ha17
            have : 3 * child a ≤ 3 * N := calc 3 * child a ≤ 2 ^ a * u := hp.2.1
              _ ≤ 2 ^ 17 * u := Nat.mul_le_mul_right u hpow_le
              _ ≤ 3 * N := hbig
            omega
          have huy : u < child a := hp.1
          have hih := ih (N - child a) (by omega) (child a) hp.2.2.2.1
            hp.2.2.2.2.1 (by omega) hy_le_N rfl
          have hy_pos : (0 : ℝ) < (child a : ℝ) := by exact_mod_cast (show 0 < child a by omega)
          have hratio_ge : (3 : ℝ) / (2 : ℝ) ^ a * ((N : ℝ) / (u : ℝ)) ≤ (N : ℝ) / (child a : ℝ) := by
            have h3y_r : (3 : ℝ) * (child a : ℝ) ≤ (2 : ℝ) ^ a * (u : ℝ) := by exact_mod_cast hp.2.1
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hy_pos]
            calc 3 * (N : ℝ) * (child a : ℝ) = (N : ℝ) * (3 * (child a : ℝ)) := by ring
              _ ≤ (N : ℝ) * ((2 : ℝ) ^ a * (u : ℝ)) := mul_le_mul_of_nonneg_left h3y_r hN_pos.le
          have hpow_ge : ((3 : ℝ) / (2 : ℝ) ^ a) ^ ((2 : ℝ) / 5) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) ≤
              ((N : ℝ) / (child a : ℝ)) ^ ((2 : ℝ) / 5) := by
            rw [← Real.mul_rpow (by positivity) (div_nonneg hN_pos.le hu_pos.le)]
            exact Real.rpow_le_rpow (mul_nonneg (by positivity) (div_nonneg hN_pos.le hu_pos.le))
              hratio_ge (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 5)
          rw [hp.2.2.2.2.2.2] at hih
          have hw := certWNum_rpow_le a ha2 ha17
          have hlam_nn : (0 : ℝ) ≤ (certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℝ) / (1000 * 128) := by
            positivity
          have hNu_nn : (0 : ℝ) ≤ ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) :=
            Real.rpow_nonneg (div_nonneg hN_pos.le hu_pos.le) _
          calc ((certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℕ) : ℝ) /
                  (1000000 * (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5)
              = ((certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℝ) / (1000 * 128)) *
                  (((certWNum a : ℝ) / 1000000) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5)) := by
                push_cast; ring
            _ ≤ ((certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℝ) / (1000 * 128)) *
                  (((3 : ℝ) / (2 : ℝ) ^ a) ^ ((2 : ℝ) / 5) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hNu_nn) hlam_nn
            _ ≤ ((certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℝ) / (1000 * 128)) *
                  ((N : ℝ) / (child a : ℝ)) ^ ((2 : ℝ) / 5) :=
                mul_le_mul_of_nonneg_left hpow_ge hlam_nn
            _ ≤ ((sub a).card : ℝ) := hih
        have hcert := cert_lift_ineq u27 hu27_lt hu27_3
        have hsum_eq : certChildSumList u27 =
            ∑ a ∈ A, certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9) := by
          unfold certChildSumList
          rw [foldl_add_eq_sum_pt, zero_add]
          have hnd : (certExpList.filter (certValidExp u27)).Nodup :=
            List.Nodup.filter _ (by decide)
          rw [← List.sum_toFinset _ hnd, List.toFinset_filter]
        rw [hsum_eq] at hcert
        have hcert_r : (certLam (u27 % 9) : ℝ) * 1000000 ≤
            ∑ a ∈ A, ((certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℕ) : ℝ) := by
          exact_mod_cast hcert
        rw [hu27_mod9]
        calc ((certLam (u27 % 9) : ℝ) / (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5)
            = ((certLam (u27 % 9) : ℝ) * 1000000) / (1000000 * (1000 * 128)) *
                ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) := by ring
          _ ≤ (∑ a ∈ A, ((certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℕ) : ℝ)) /
                (1000000 * (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hcert_r (by norm_num)) (by positivity)
          _ = ∑ a ∈ A, ((certWNum a * certLam (((2 ^ a * u27 - 1) / 3) % 9) : ℕ) : ℝ) /
                (1000000 * (1000 * 128)) * ((N : ℝ) / (u : ℝ)) ^ ((2 : ℝ) / 5) := by
              rw [Finset.sum_div, Finset.sum_mul]
          _ ≤ ∑ a ∈ A, ((sub a).card : ℝ) := Finset.sum_le_sum hchild_sum
          _ ≤ ((incTreeP 3 c u N).card : ℝ) := hcard_ge
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlb := hmain (N - b) b hb_odd hb3 hcb hN rfl
  have hns := normStateC_spec hc3 hb3
  have hlam_ge : (429 : ℝ) ≤ (certLam (normStateC c b) : ℝ) := by
    exact_mod_cast (certLam_bounds hns.2.1 hns.1).1
  have hfac : (1 : ℝ) / 600 ≤ (certLam (normStateC c b) : ℝ) / (1000 * 128) := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  have hratio : ((N : ℝ) / (b : ℝ)) ^ ((2 : ℝ) / 5) ≤ 600 * ((incTreeP 3 c b N).card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hfac
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) / (b : ℝ)) ((2 : ℝ) / 5))
    linarith
  rw [Real.div_rpow (by positivity) hb_pos.le, div_le_iff₀ (by positivity)] at hratio
  linarith

/-- Pillar 4: Unconditional `O(N^{-1/20})` power-law slope-foil separation pairing `incTree5`
    (`α = 7/20`, `C = 209`) with `incTree3` (`α = 2/5`, `K = 600`). -/
theorem three_x_c_vs_five_x_c_inc_tree_power_law_separation {c3 b3 c5 b5 N : ℕ}
    (hc3_odd : c3 % 2 = 1) (hc3 : c3 % 3 ≠ 0)
    (hb3_odd : b3 % 2 = 1) (hb3 : b3 % 3 ≠ 0) (hcb3 : c3 < b3)
    (hc5_odd : c5 % 2 = 1) (hc5 : c5 % 5 ≠ 0)
    (hb5_odd : b5 % 2 = 1) (hb5 : b5 % 5 ≠ 0) (hbc5 : c5 < 3 * b5)
    (hN : max b3 b5 ≤ N) :
    ((incTreeP 5 c5 b5 N).card : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 20) ≤
      209 * 600 * ((b3 : ℝ) ^ ((2 : ℝ) / 5) / ((b5 : ℝ) - (c5 : ℝ) / 3) ^ ((7 : ℝ) / 20)) *
        ((incTreeP 3 c3 b3 N).card : ℝ) := by
  have hN3 : b3 ≤ N := le_trans (le_max_left _ _) hN
  have hN5 : b5 ≤ N := le_trans (le_max_right _ _) hN
  have hub := incTree5_card_le_mod5_seven_twentieths hc5_odd hc5 hb5_odd hb5 hbc5 hN5
  have hlb := incTree3_card_ge_two_fifths hc3_odd hc3 hb3_odd hb3 hcb3 hN3
  have hb5_pos : 0 < (b5 : ℝ) - (c5 : ℝ) / 3 := by
    have : (c5 : ℝ) < 3 * (b5 : ℝ) := by exact_mod_cast hbc5
    linarith
  have hN5_nn : 0 ≤ (N : ℝ) - (c5 : ℝ) / 3 := by
    have : (b5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
    linarith
  have hN5_le : (N : ℝ) - (c5 : ℝ) / 3 ≤ (N : ℝ) := by
    have : (0 : ℝ) ≤ (c5 : ℝ) := by exact_mod_cast (Nat.zero_le c5)
    linarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.zero_le N)
  have hfrac_le : (((N : ℝ) - (c5 : ℝ) / 3) / ((b5 : ℝ) - (c5 : ℝ) / 3)) ^ ((7 : ℝ) / 20) ≤
      (N : ℝ) ^ ((7 : ℝ) / 20) / ((b5 : ℝ) - (c5 : ℝ) / 3) ^ ((7 : ℝ) / 20) := by
    rw [← Real.div_rpow hN_nn hb5_pos.le]
    exact Real.rpow_le_rpow (div_nonneg hN5_nn hb5_pos.le)
      (div_le_div_of_nonneg_right hN5_le hb5_pos.le) (by norm_num)
  have hpow_merge : (N : ℝ) ^ ((7 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) =
      (N : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_add' hN_nn (by norm_num)]; norm_num
  calc ((incTreeP 5 c5 b5 N).card : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 20)
      ≤ (209 * ((N : ℝ) ^ ((7 : ℝ) / 20) / ((b5 : ℝ) - (c5 : ℝ) / 3) ^ ((7 : ℝ) / 20))) *
          (N : ℝ) ^ ((1 : ℝ) / 20) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact hub.trans (mul_le_mul_of_nonneg_left hfrac_le (by norm_num))
    _ = 209 / ((b5 : ℝ) - (c5 : ℝ) / 3) ^ ((7 : ℝ) / 20) *
          ((N : ℝ) ^ ((7 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20)) := by ring
    _ = 209 / ((b5 : ℝ) - (c5 : ℝ) / 3) ^ ((7 : ℝ) / 20) * (N : ℝ) ^ ((2 : ℝ) / 5) := by
        rw [hpow_merge]
    _ ≤ 209 / ((b5 : ℝ) - (c5 : ℝ) / 3) ^ ((7 : ℝ) / 20) *
          (600 * (b3 : ℝ) ^ ((2 : ℝ) / 5) * ((incTreeP 3 c3 b3 N).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hlb (by positivity)
    _ = 209 * 600 * ((b3 : ℝ) ^ ((2 : ℝ) / 5) / ((b5 : ℝ) - (c5 : ℝ) / 3) ^ ((7 : ℝ) / 20)) *
          ((incTreeP 3 c3 b3 N).card : ℝ) := by ring

/-! ## 3. Descending `a = 1` Chain Obstruction & Non-Vacuity / Foil Witnesses -/

/-- Pillar 5: Exact infinite descending `a = 1` chain family for `5x + 1` (`K = 4 * m + 1`). -/
theorem five_x_one_descending_a1_chain_obstruction (m : ℕ) :
    let K := 4 * m + 1
    let y : ℕ → ℕ := fun j => (2 ^ (j + 1) * 5 ^ (K - j) - 1) / 3
    (∀ j ≤ K, 3 * y j + 1 = 2 ^ (j + 1) * 5 ^ (K - j) ∧ y j % 2 = 1 ∧ y j % 5 ≠ 0) ∧
    (∀ j < K, 5 * y (j + 1) + 1 = 2 * y j) := by
  intro K y
  have hmod3 : ∀ t : ℕ, 2 ^ (2 * t) % 3 = 1 := fun t => by
    rw [pow_mul, Nat.pow_mod]; norm_num
  have h3y : ∀ j ≤ K, 3 * y j + 1 = 2 ^ (j + 1) * 5 ^ (K - j) := fun j hj => by
    have hpow_mod3 : (2 ^ (j + 1) * 5 ^ (K - j)) % 3 = 1 := by
      have h5m : 5 ^ (K - j) % 3 = 2 ^ (K - j) % 3 := by
        rw [Nat.pow_mod 5, show 5 % 3 = 2 by norm_num]
      rw [Nat.mul_mod, h5m, ← Nat.mul_mod, ← pow_add,
        show (j + 1) + (K - j) = 2 * (2 * m + 1) by omega]
      exact hmod3 (2 * m + 1)
    have hpos : 1 ≤ 2 ^ (j + 1) * 5 ^ (K - j) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
    have hd3 : 3 ∣ 2 ^ (j + 1) * 5 ^ (K - j) - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hmul : 3 * y j = 2 ^ (j + 1) * 5 ^ (K - j) - 1 := Nat.mul_div_cancel' hd3
    omega
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have heq := h3y j hj
    have hodd : y j % 2 = 1 := by
      have h2e : (2 ^ (j + 1)) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero j))
      have hpe : (2 ^ (j + 1) * 5 ^ (K - j)) % 2 = 0 := by
        rw [Nat.mul_mod, h2e, zero_mul, Nat.zero_mod]
      omega
    have hnd5 : y j % 5 ≠ 0 := by
      intro h0
      have h3m : (2 ^ (j + 1) * 5 ^ (K - j)) % 5 = 1 := by omega
      rcases lt_or_eq_of_le hj with hlt | rfl
      · have hd5 : 5 ∣ 5 ^ (K - j) := dvd_pow_self 5 (by omega)
        have h0' : (2 ^ (j + 1) * 5 ^ (K - j)) % 5 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd5 _)
        omega
      · rw [Nat.sub_self, pow_zero, mul_one,
          show K + 1 = 4 * m + 2 by omega, pow_add, pow_mul,
          Nat.mul_mod, Nat.pow_mod (2 ^ 4)] at h3m
        norm_num at h3m
    exact ⟨heq, hodd, hnd5⟩
  · have h1 := h3y j hj.le
    have h2 : 3 * y (j + 1) + 1 = 2 ^ (j + 2) * 5 ^ (K - (j + 1)) := by
      simpa [show j + 1 + 1 = j + 2 by omega] using h3y (j + 1) hj
    have hrel : 5 * (2 ^ (j + 2) * 5 ^ (K - (j + 1))) = 2 * (2 ^ (j + 1) * 5 ^ (K - j)) := by
      have hk : K - j = (K - (j + 1)) + 1 := by omega
      rw [hk, pow_succ (5 : ℕ), pow_succ (2 : ℕ) (j + 1)]; ring
    omega

/-- Non-vacuity and concrete foil-separation witnesses across `5x + 1`, `5x + 3`, `3x + 5`,
    and the `m = 1` (`K = 5`) descending `a = 1` chain. -/
theorem pt311_nonvacuity_and_foil_witnesses :
    (3 ∈ incTreeP 5 1 1 19 ∧ 19 ∈ incTreeP 5 1 1 19) ∧
    (89 ∈ incTreeP 5 3 7 89 ∧ 17 ∈ incTreeP 3 5 7 17) ∧
    ((incTreeP 5 3 7 89).card : ℝ) * (89 : ℝ) ^ ((1 : ℝ) / 20) ≤
      209 * 600 * ((7 : ℝ) ^ ((2 : ℝ) / 5) / ((7 : ℝ) - (3 : ℝ) / 3) ^ ((7 : ℝ) / 20)) *
        ((incTreeP 3 5 7 89).card : ℝ) ∧
    (5 * 833 + 1 = 2 * 2083 ∧ 5 * 21 + 1 = 2 * 53) := by
  have hs13 : IsIncStepP 5 1 1 3 := ⟨by decide, by decide, by decide, by decide, by decide, 4, by decide, by norm_num⟩
  have hs319 : IsIncStepP 5 1 3 19 := ⟨by decide, by decide, by decide, by decide, by decide, 5, by decide, by norm_num⟩
  have h3 : 3 ∈ incTreeP 5 1 1 19 :=
    mem_incTreeP.mpr ⟨by decide, by decide, ReachesIncP.step ReachesIncP.refl hs13⟩
  have h19 : 19 ∈ incTreeP 5 1 1 19 :=
    mem_incTreeP.mpr ⟨by decide, by decide,
      ReachesIncP.step (ReachesIncP.step ReachesIncP.refl hs13) hs319⟩
  have hs789 : IsIncStepP 5 3 7 89 := ⟨by decide, by decide, by decide, by decide, by decide, 6, by decide, by norm_num⟩
  have h89 : 89 ∈ incTreeP 5 3 7 89 :=
    mem_incTreeP.mpr ⟨by decide, by decide, ReachesIncP.step ReachesIncP.refl hs789⟩
  have hs717 : IsIncStepP 3 5 7 17 := ⟨by decide, by decide, by decide, by decide, by decide, 3, by decide, by norm_num⟩
  have h17 : 17 ∈ incTreeP 3 5 7 17 :=
    mem_incTreeP.mpr ⟨by decide, by decide, ReachesIncP.step ReachesIncP.refl hs717⟩
  have hsep := three_x_c_vs_five_x_c_inc_tree_power_law_separation
    (c3 := 5) (b3 := 7) (c5 := 3) (b5 := 7) (N := 89)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨h3, h19⟩, ⟨h89, h17⟩, hsep, ⟨by norm_num, by norm_num⟩⟩

/-- Principal bundled declaration for `PT #311` (`odd_c_inc_tree_slope_separation_core`):
    collects all five unconditional structural pillars together with concrete non-vacuity and
    foil-separation witnesses. -/
theorem odd_c_inc_tree_slope_separation_core :
    (∀ {c b N : ℕ}, c % 2 = 1 → c % 5 ≠ 0 → b % 2 = 1 → b % 5 ≠ 0 → c < 3 * b → b ≤ N →
      ((incTreeP 5 c b N).card : ℝ) ≤
        78 * (((N : ℝ) - (c : ℝ) / 3) / ((b : ℝ) - (c : ℝ) / 3)) ^ ((11 : ℝ) / 20)) ∧
    (∀ {c b N : ℕ}, c % 2 = 1 → c % 5 ≠ 0 → b % 2 = 1 → b % 5 ≠ 0 → c < 3 * b → b ≤ N →
      ((incTreeP 5 c b N).card : ℝ) ≤
        209 * (((N : ℝ) - (c : ℝ) / 3) / ((b : ℝ) - (c : ℝ) / 3)) ^ ((7 : ℝ) / 20)) ∧
    (∀ {c b N : ℕ}, c % 2 = 1 → c % 5 ≠ 0 → b % 2 = 1 → b % 5 ≠ 0 → c < 3 * b → b ≤ N →
      ((incTreeP 5 c b N).card : ℝ) ≤
        29 * (((N : ℝ) - (c : ℝ) / 3) / ((b : ℝ) - (c : ℝ) / 3)) ^ ((2 : ℝ) / 5)) ∧
    (∀ {c3 b3 c5 b5 N : ℕ},
      c3 % 2 = 1 → c3 % 3 ≠ 0 → b3 % 2 = 1 → b3 % 3 ≠ 0 → c3 < b3 →
      c5 % 2 = 1 → c5 % 5 ≠ 0 → b5 % 2 = 1 → b5 % 5 ≠ 0 → c5 < 3 * b5 →
      max b3 b5 ≤ N →
      ((incTreeP 5 c5 b5 N).card : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 20) ≤
        209 * 600 * ((b3 : ℝ) ^ ((2 : ℝ) / 5) / ((b5 : ℝ) - (c5 : ℝ) / 3) ^ ((7 : ℝ) / 20)) *
          ((incTreeP 3 c3 b3 N).card : ℝ)) ∧
    (∀ m : ℕ,
      let K := 4 * m + 1
      let y : ℕ → ℕ := fun j => (2 ^ (j + 1) * 5 ^ (K - j) - 1) / 3
      (∀ j ≤ K, 3 * y j + 1 = 2 ^ (j + 1) * 5 ^ (K - j) ∧ y j % 2 = 1 ∧ y j % 5 ≠ 0) ∧
      (∀ j < K, 5 * y (j + 1) + 1 = 2 * y j)) ∧
    ((3 ∈ incTreeP 5 1 1 19 ∧ 19 ∈ incTreeP 5 1 1 19) ∧
      (89 ∈ incTreeP 5 3 7 89 ∧ 17 ∈ incTreeP 3 5 7 17) ∧
      ((incTreeP 5 3 7 89).card : ℝ) * (89 : ℝ) ^ ((1 : ℝ) / 20) ≤
        209 * 600 * ((7 : ℝ) ^ ((2 : ℝ) / 5) / ((7 : ℝ) - (3 : ℝ) / 3) ^ ((7 : ℝ) / 20)) *
          ((incTreeP 3 5 7 89).card : ℝ) ∧
      (5 * 833 + 1 = 2 * 2083 ∧ 5 * 21 + 1 = 2 * 53)) :=
  ⟨fun h1 h2 h3 h4 h5 h6 => incTree5_card_le_zero_state_eleven_twentieths h1 h2 h3 h4 h5 h6,
   fun h1 h2 h3 h4 h5 h6 => incTree5_card_le_mod5_seven_twentieths h1 h2 h3 h4 h5 h6,
   fun h1 h2 h3 h4 h5 h6 => incTree5_card_le_mod5_two_fifths h1 h2 h3 h4 h5 h6,
   fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
     three_x_c_vs_five_x_c_inc_tree_power_law_separation h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
   five_x_one_descending_a1_chain_obstruction,
   pt311_nonvacuity_and_foil_witnesses⟩

end PostTaoBridge.OddCIncTreeSlopeSeparationCore

/- APAF Bioinformatics | OddCIncTreeSlopeSeparationCore.lean | Approved | 2026-12-28 -/
