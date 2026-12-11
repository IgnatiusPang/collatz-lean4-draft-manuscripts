/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CycleIntegralPlusOneHeightCore

/-!
# Backward `3`-Adic Integrality Tower & `k`-Step Cycle Pruning (`Track 31C`)

Formalises the `c = 1`-specific backward `3`-adic integrality tree `2 ^ a * z = 3 * x + 1`:
1. **`admitsBackwardRun_mod_eq_iff`:** exact invariance of `k`-step backward admissibility
   `AdmitsBackwardRun as z` modulo `2 * 3 ^ (as.length + 1)`.
2. **`all_ones_backward_run_two_classes_iff` & `cycle_all_ones_run_two_mul_three_pow_le`:** exact
   closed-form proof that for every `k ≥ 1`, ONLY two residue classes modulo `2 * 3 ^ (k + 1)`
   (`2 * (1 + k % 2) * 3 ^ k - 1` and `2 * 3 ^ (k + 1) - 1`, density `3 ^ (-k)`) admit `k`
   consecutive `a = 1` backward steps coprime to `6`, forcing `2 * 3 ^ r ≤ z + 1` on any cycle.
3. **`cycle_kstep_sliding_window_height_nonneg` & `critical_slope_k3_pruning_17_of_54`:** computable
   `k`-step pruning operator `minWindowHalvingK`, universal cycle sliding-window lower bound
   `∑ t, minWindowHalvingK k B (x t) ≤ k * ∑ t, a t`, exact `17 / 54` (`k = 3, B = 5`) critical-slope
   pruning certificate modulo `162`, `F1` (`min = 17`) refutation, and autonomous wrapper
   `autonomous_cycle_backward_3adic_tower_and_all_ones_cap`.
-/

namespace CollatzAnalytic.Backward3AdicIntegralityTowerCore

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AutonomousShortcutCycleSyracuseCore
open CollatzAnalytic.CycleIntegralPlusOneHeightCore

/-! ## 1. Backward `3`-Adic Admissibility & Modulo `2 * 3 ^ (k + 1)` Periodicity -/

/-- Exact backward `3`-adic admissibility predicate: starting from an odd `z` (`3 ∤ z`),
each exponent `a ∈ as` solves `2 ^ a * z = 3 * x + 1` with `1 ≤ a` and continues on `x`. -/
def AdmitsBackwardRun : List ℕ → ℕ → Prop
  | [], z => z % 2 = 1 ∧ z % 3 ≠ 0
  | a :: as, z =>
    1 ≤ a ∧ z % 2 = 1 ∧ z % 3 ≠ 0 ∧ ∃ x : ℕ, 2 ^ a * z = 3 * x + 1 ∧ AdmitsBackwardRun as x

private lemma mod_mul_three_add_one {x M : ℕ} (hM : 0 < M) :
    (3 * x + 1) % (3 * M) = 3 * (x % M) + 1 := by
  have hx : x = M * (x / M) + x % M := (Nat.div_add_mod x M).symm
  have hlt : 3 * (x % M) + 1 < 3 * M := by
    have hr := Nat.mod_lt x hM; omega
  have heq : 3 * x + 1 = (3 * M) * (x / M) + (3 * (x % M) + 1) := by
    conv_lhs => rw [hx]
    ring
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Exact periodicity of backward `3`-adic admissibility modulo `2 * 3 ^ (as.length + 1)`. -/
theorem admitsBackwardRun_mod_eq_iff (as : List ℕ) :
    ∀ {z₁ z₂ : ℕ}, z₁ % (2 * 3 ^ (as.length + 1)) = z₂ % (2 * 3 ^ (as.length + 1)) →
      (AdmitsBackwardRun as z₁ ↔ AdmitsBackwardRun as z₂) := by
  induction as with
  | nil =>
    intro z₁ z₂ hmod
    simp only [List.length_nil, zero_add, pow_one] at hmod
    have h2 : z₁ % 2 = z₂ % 2 := by
      have hm := congrArg (· % 2) hmod
      simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 * 3)] using hm
    have h3 : z₁ % 3 = z₂ % 3 := by
      have hm := congrArg (· % 3) hmod
      simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 2 * 3)] using hm
    simp [AdmitsBackwardRun, h2, h3]
  | cons a as ih =>
    intro z₁ z₂ hmod
    simp only [List.length_cons] at hmod
    set M := 2 * 3 ^ (as.length + 1)
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hmod_step : z₁ % (3 * M) = z₂ % (3 * M) := by
      simpa [M, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hmod
    have hdvd2 : 2 ∣ 3 * M := dvd_mul_of_dvd_right (dvd_mul_right 2 _) 3
    have hdvd3 : 3 ∣ 3 * M := dvd_mul_right 3 M
    have hstep_fwd : ∀ u₁ u₂ : ℕ, u₁ % (3 * M) = u₂ % (3 * M) →
        AdmitsBackwardRun (a :: as) u₁ → AdmitsBackwardRun (a :: as) u₂ := by
      intro u₁ u₂ hu h1
      rcases h1 with ⟨ha1, _, _, x₁, hx1, hadm1⟩
      have hu2_odd : u₂ % 2 = 1 := by
        have hm := congrArg (· % 2) hu
        rw [Nat.mod_mod_of_dvd _ hdvd2, Nat.mod_mod_of_dvd _ hdvd2] at hm; omega
      have hu2_3 : u₂ % 3 ≠ 0 := by
        have hm := congrArg (· % 3) hu
        rw [Nat.mod_mod_of_dvd _ hdvd3, Nat.mod_mod_of_dvd _ hdvd3] at hm; omega
      have hmul_mod : (2 ^ a * u₁) % (3 * M) = (2 ^ a * u₂) % (3 * M) := by
        rw [Nat.mul_mod, hu, ← Nat.mul_mod]
      have hu2_pos : 1 ≤ 2 ^ a * u₂ := Nat.mul_pos (Nat.one_le_pow a 2 (by decide)) (by omega)
      have hmod3_eq : (2 ^ a * u₂) % 3 = 1 := by
        have hm := congrArg (· % 3) hmul_mod.symm
        rw [Nat.mod_mod_of_dvd _ hdvd3, Nat.mod_mod_of_dvd _ hdvd3, hx1] at hm
        omega
      let x₂ := (2 ^ a * u₂ - 1) / 3
      have hx2 : 2 ^ a * u₂ = 3 * x₂ + 1 := by dsimp [x₂]; omega
      rw [hx1, hx2, mod_mul_three_add_one hM_pos, mod_mul_three_add_one hM_pos] at hmul_mod
      have hx_mod : x₁ % M = x₂ % M := by omega
      exact ⟨ha1, hu2_odd, hu2_3, x₂, hx2, (ih hx_mod).mp hadm1⟩
    exact ⟨hstep_fwd z₁ z₂ hmod_step, hstep_fwd z₂ z₁ hmod_step.symm⟩

/-! ## 2. Exact `2`-Class Closed-Form Theorem for All-Ones Backward Runs -/

/-- Lower surviving residue modulo `2 * 3 ^ (k + 1)` admitting `k` consecutive `a = 1` backward steps. -/
def allOnesResA (k : ℕ) : ℕ := 2 * (1 + k % 2) * 3 ^ k - 1

/-- Upper surviving residue modulo `2 * 3 ^ (k + 1)` admitting `k` consecutive `a = 1` backward steps. -/
def allOnesResB (k : ℕ) : ℕ := 2 * 3 ^ (k + 1) - 1

private lemma three_pow_odd_and_dvd3 {k : ℕ} (hk : 1 ≤ k) :
    3 ^ k % 2 = 1 ∧ 3 ∣ 3 ^ k := by
  refine ⟨?_, dvd_pow_self 3 (by omega)⟩
  induction k with
  | zero => omega
  | succ n ih =>
    rcases (by omega : n = 0 ∨ 1 ≤ n) with rfl | hn1
    · decide
    · rw [pow_succ, Nat.mul_mod, ih hn1]

lemma allOnesResA_lt_B {k : ℕ} :
    allOnesResA k < allOnesResB k ∧ allOnesResB k < 2 * 3 ^ (k + 1) ∧ 2 * 3 ^ k - 1 ≤ allOnesResA k := by
  have hp : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  unfold allOnesResA allOnesResB
  rw [pow_succ]
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · rw [hk0]; omega
  · rw [hk1]; omega

/-- **Exact `2`-Class Theorem for All-Ones Runs:** for every `k ≥ 1`, `AdmitsBackwardRun (List.replicate k 1) z`
holds if and only if `z % (2 * 3 ^ (k + 1))` equals `allOnesResA k` or `allOnesResB k`. -/
theorem all_ones_backward_run_two_classes_iff {k : ℕ} (hk : 1 ≤ k) (z : ℕ) :
    AdmitsBackwardRun (List.replicate k 1) z ↔
      z % (2 * 3 ^ (k + 1)) = allOnesResA k ∨ z % (2 * 3 ^ (k + 1)) = allOnesResB k := by
  induction k generalizing z with
  | zero => omega
  | succ k ih =>
    rcases (by omega : k = 0 ∨ 1 ≤ k) with rfl | hk1
    · rw [show List.replicate 1 1 = [1] by rfl]
      rw [admitsBackwardRun_mod_eq_iff [1] (z₁ := z) (z₂ := z % 18) (by simp)]
      have hfin18 : ∀ r : ℕ, r < 18 → (AdmitsBackwardRun [1] r ↔ r = 11 ∨ r = 17) := by
        intro r hr
        constructor
        · rintro ⟨_, hro, hr3, x, hx, hx_odd, hx3⟩
          rw [pow_one] at hx
          omega
        · rintro (rfl | rfl)
          · exact ⟨le_rfl, by decide, by decide, 7, by decide, ⟨by decide, by decide⟩⟩
          · exact ⟨le_rfl, by decide, by decide, 11, by decide, ⟨by decide, by decide⟩⟩
      simpa [allOnesResA, allOnesResB] using hfin18 (z % 18) (Nat.mod_lt z (by decide))
    · set P := 3 ^ k
      have hP_pos : 3 ≤ P := calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk1
      rcases three_pow_odd_and_dvd3 hk1 with ⟨hP_odd, ⟨p3, hp3⟩⟩
      have hM_eq : 2 * 3 ^ (k + 1) = 6 * P := by dsimp [P]; rw [pow_succ]; ring
      have hM2_eq : 2 * 3 ^ (k + 1 + 1) = 18 * P := by dsimp [P]; rw [pow_succ, pow_succ]; ring
      have hmod_iff := admitsBackwardRun_mod_eq_iff (List.replicate (k + 1) 1)
        (z₁ := z) (z₂ := z % (2 * 3 ^ (k + 1 + 1))) (by simp)
      rw [hmod_iff, List.replicate_succ]
      set r := z % (2 * 3 ^ (k + 1 + 1))
      have hr_lt : r < 18 * P := by rw [← hM2_eq]; exact Nat.mod_lt z (by positivity)
      have hresA0 : k % 2 = 0 → allOnesResA k = 2 * P - 1 ∧ allOnesResA (k + 1) = 12 * P - 1 := by
        intro hk0; dsimp [allOnesResA, P]; rw [hk0, pow_succ, show (k + 1) % 2 = 1 by omega]
        constructor <;> omega
      have hresA1 : k % 2 = 1 → allOnesResA k = 4 * P - 1 ∧ allOnesResA (k + 1) = 6 * P - 1 := by
        intro hk1'; dsimp [allOnesResA, P]; rw [hk1', pow_succ, show (k + 1) % 2 = 0 by omega]
        constructor <;> omega
      have hresB_k : allOnesResB k = 6 * P - 1 := by dsimp [allOnesResB, P]; rw [pow_succ]; omega
      have hresB_next : allOnesResB (k + 1) = 18 * P - 1 := by
        dsimp [allOnesResB, P]; rw [pow_succ, pow_succ]; omega
      constructor
      · rintro ⟨_, hro, _, x, hx, hadmx⟩
        rw [pow_one] at hx
        have hih := (ih hk1 x).mp hadmx
        have hx_div := (Nat.div_add_mod x (6 * P)).symm
        have hlt2 : x / (6 * P) < 2 := by
          by_contra hge
          have hge2 : 2 ≤ x / (6 * P) := Nat.le_of_not_lt hge
          have h12 : 12 * P ≤ x := le_trans (by nlinarith) (Nat.mul_div_le x (6 * P))
          linarith only [h12, hx, hr_lt]
        have hq01 : x / (6 * P) = 0 ∨ x / (6 * P) = 1 :=
          Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt2)
        rcases hq01 with hq | hq <;> rcases hih with hA | hB
        · rw [hM_eq] at hA; rw [hq, hA] at hx_div
          rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk0 | hk1'
          · exfalso; rw [(hresA0 hk0).1] at hx_div; omega
          · left; rw [(hresA1 hk1').1] at hx_div; rw [(hresA1 hk1').2]; omega
        · exfalso; rw [hM_eq] at hB; rw [hq, hB, hresB_k] at hx_div; omega
        · rw [hM_eq] at hA; rw [hq, hA] at hx_div
          rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk0 | hk1'
          · left; rw [(hresA0 hk0).1] at hx_div; rw [(hresA0 hk0).2]; omega
          · exfalso; rw [(hresA1 hk1').1] at hx_div; omega
        · right; rw [hM_eq] at hB; rw [hq, hB, hresB_k] at hx_div; rw [hresB_next]; omega
      · rintro (hrA | hrB)
        · rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk0 | hk1'
          · rw [hrA, (hresA0 hk0).2]
            refine ⟨le_rfl, by omega, by omega, 8 * P - 1, by rw [pow_one]; omega, (ih hk1 _).mpr (Or.inl ?_)⟩
            rw [hM_eq, (hresA0 hk0).1, show 8 * P - 1 = 6 * P * 1 + (2 * P - 1) by omega, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega)]
          · rw [hrA, (hresA1 hk1').2]
            refine ⟨le_rfl, by omega, by omega, 4 * P - 1, by rw [pow_one]; omega, (ih hk1 _).mpr (Or.inl ?_)⟩
            rw [hM_eq, (hresA1 hk1').1, Nat.mod_eq_of_lt (by omega)]
        · rw [hrB, hresB_next]
          refine ⟨le_rfl, by omega, by omega, 12 * P - 1, by rw [pow_one]; omega, (ih hk1 _).mpr (Or.inr ?_)⟩
          rw [hM_eq, hresB_k, show 12 * P - 1 = 6 * P * 1 + (6 * P - 1) by omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega)]

/-- Exactly `2` residues in `[0, 2 * 3 ^ (k + 1))` admit `k` consecutive `a = 1` backward steps,
and both satisfy `2 * 3 ^ k - 1 ≤ z`. -/
theorem card_all_ones_residues_eq_two {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.range (2 * 3 ^ (k + 1))).filter
      (fun z => z = allOnesResA k ∨ z = allOnesResB k)).card = 2 ∧
    (∀ z : ℕ, AdmitsBackwardRun (List.replicate k 1) z → 2 * 3 ^ k ≤ z + 1) := by
  rcases allOnesResA_lt_B (k := k) with ⟨hlt_AB, hlt_BM, hgeA⟩
  have hlt_AM : allOnesResA k < 2 * 3 ^ (k + 1) := lt_trans hlt_AB hlt_BM
  have hset : (Finset.range (2 * 3 ^ (k + 1))).filter
      (fun z => z = allOnesResA k ∨ z = allOnesResB k) = {allOnesResA k, allOnesResB k} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl) <;> exact ⟨by assumption, by tauto⟩
  refine ⟨?_, fun z hadm => ?_⟩
  · rw [hset, Finset.card_pair (Nat.ne_of_lt hlt_AB)]
  · rcases (all_ones_backward_run_two_classes_iff hk z).mp hadm with hA | hB
    · have hle : z % (2 * 3 ^ (k + 1)) ≤ z := Nat.mod_le z _
      omega
    · have hle : z % (2 * 3 ^ (k + 1)) ≤ z := Nat.mod_le z _
      omega

/-! ## 3. Computable `k`-Step Backward Pruning (`minWindowHalvingK`) & Cycle Bounds -/

/-- Decidable `k`-step backward admissibility check for `2 ^ a * z = 3 * x + 1`. -/
def admitsBackwardRunB : List ℕ → ℕ → Bool
  | [], z => (z % 2 == 1) && (z % 3 != 0)
  | a :: as, z =>
    decide (1 ≤ a) && (z % 2 == 1) && (z % 3 != 0) &&
      ((2 ^ a * z - 1) % 3 == 0) && admitsBackwardRunB as ((2 ^ a * z - 1) / 3)

lemma admitsBackwardRunB_eq_true_iff (as : List ℕ) (z : ℕ) :
    admitsBackwardRunB as z = true ↔ AdmitsBackwardRun as z := by
  induction as generalizing z with
  | nil => simp [admitsBackwardRunB, AdmitsBackwardRun]
  | cons a as ih =>
    simp only [admitsBackwardRunB, AdmitsBackwardRun, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne]
    constructor
    · rintro ⟨⟨⟨⟨ha1, hz2⟩, hz3⟩, hdiv3⟩, hadm⟩
      have hpos : 1 ≤ 2 ^ a * z := Nat.mul_pos (Nat.one_le_pow a 2 (by decide)) (by omega)
      refine ⟨ha1, hz2, hz3, (2 ^ a * z - 1) / 3, by omega, (ih _).mp hadm⟩
    · rintro ⟨ha1, hz2, hz3, x, hx, hadm⟩
      have hmod3 : (2 ^ a * z - 1) % 3 = 0 := by omega
      have hx_eq : (2 ^ a * z - 1) / 3 = x := by omega
      exact ⟨⟨⟨⟨ha1, hz2⟩, hz3⟩, hmod3⟩, (ih _).mpr (hx_eq ▸ hadm)⟩

/-- All length-`k` lists of positive integers `1 ≤ a` whose sum is at most `B`. -/
def expListsWithin : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, B => (List.range B).flatMap fun d =>
      (expListsWithin k (B - (d + 1))).map fun tail => (d + 1) :: tail

lemma mem_expListsWithin_of_length_sum {as : List ℕ} :
    ∀ {k B : ℕ}, as.length = k → (∀ a ∈ as, 1 ≤ a) → as.sum ≤ B → as ∈ expListsWithin k B := by
  induction as with
  | nil =>
    intro k B hk _ _; subst hk; simp [expListsWithin]
  | cons a as ih =>
    intro k B hk hpos hsum
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [List.length_cons, Nat.succ.injEq] at hk
      have ha1 : 1 ≤ a := hpos a (by simp)
      have ha_leB : a ≤ B := le_trans (by simp [List.sum_cons]) hsum
      have htail_sum : as.sum ≤ B - a := by simp only [List.sum_cons] at hsum; omega
      have htail_mem := ih hk (fun b hb => hpos b (by simp [hb])) htail_sum
      simp only [expListsWithin, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨a - 1, by omega, as, ?_, ?_⟩
      · simpa [show a - 1 + 1 = a by omega] using htail_mem
      · simp [show a - 1 + 1 = a by omega]

/-- Minimum `k`-step backward halving sum `∑_{j=1}^k a_j` below ceiling `B` (`B + 1` if pruned). -/
def minWindowHalvingK (k B z : ℕ) : ℕ :=
  ((expListsWithin k B).filter (fun as => admitsBackwardRunB as z)).foldr
    (fun as acc => min as.sum acc) (B + 1)

private lemma foldr_min_le_of_mem {α : Type*} (f : α → ℕ) (init : ℕ) :
    ∀ (l : List α) {x : α}, x ∈ l → l.foldr (fun y acc => min (f y) acc) init ≤ f x
  | [], _, hx => by simp at hx
  | y :: ys, x, hx => by
    simp only [List.foldr_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hmem
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (foldr_min_le_of_mem f init ys hmem)

private lemma foldr_min_le_init {α : Type*} (f : α → ℕ) (init : ℕ) :
    ∀ l : List α, l.foldr (fun y acc => min (f y) acc) init ≤ init
  | [] => le_rfl
  | _ :: ys => le_trans (min_le_right _ _) (foldr_min_le_init f init ys)

/-- Soundness of `minWindowHalvingK`: every `k`-step backward run into `z` satisfies
`minWindowHalvingK k B z ≤ as.sum`. -/
theorem admitsBackwardRun_sum_ge_minWindowHalvingK {as : List ℕ} {B z : ℕ}
    (hadm : AdmitsBackwardRun as z) :
    minWindowHalvingK as.length B z ≤ as.sum := by
  by_cases hle : as.sum ≤ B
  · have hpos : ∀ a ∈ as, 1 ≤ a := by
      clear hle
      induction as generalizing z with
      | nil => intro a ha; simp at ha
      | cons a tail ih =>
        rcases hadm with ⟨ha1, _, _, x, _, htail⟩
        intro b hb; simp only [List.mem_cons] at hb
        rcases hb with rfl | hb'
        · exact ha1
        · exact ih htail b hb'
    have hmem : as ∈ (expListsWithin as.length B).filter (fun as => admitsBackwardRunB as z) :=
      List.mem_filter.mpr ⟨mem_expListsWithin_of_length_sum rfl hpos hle,
        (admitsBackwardRunB_eq_true_iff as z).mpr hadm⟩
    exact foldr_min_le_of_mem List.sum (B + 1) _ hmem
  · exact le_trans (foldr_min_le_init List.sum (B + 1) _) (by omega)

/-- Cyclic predecessor index on `Fin m`. -/
private def cycPrev {m : ℕ} (hm : 1 ≤ m) (t : Fin m) : Fin m :=
  ⟨(t.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩

private lemma cycPrev_succ {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    (⟨((cycPrev hm t).1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = t := by
  apply Fin.ext; dsimp [cycPrev]; rw [Nat.mod_add_mod]
  by_cases ht0 : t.1 = 0
  · rw [ht0, zero_add, show m - 1 + 1 = m by omega, Nat.mod_self]
  · rw [show t.1 + m - 1 + 1 = m + t.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt t.2]

private lemma sum_cycPrev {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℕ) :
    ∑ t : Fin m, f (cycPrev hm t) = ∑ t : Fin m, f t := by
  refine Finset.sum_bij (fun t _ => cycPrev hm t) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro t₁ _ t₂ _ heq
    have h1 := cycPrev_succ hm t₁
    have h2 := cycPrev_succ hm t₂
    rw [heq] at h1; exact h1.symm.trans h2
  · intro u _
    refine ⟨⟨(u.1 + 1) % m, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext; dsimp [cycPrev]
    rw [show (u.1 + 1) % m + m - 1 = (u.1 + 1) % m + (m - 1) by omega, Nat.mod_add_mod,
      show u.1 + 1 + (m - 1) = u.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt u.2]

/-- Backward `k`-step halving exponent list terminating at cycle index `t`. -/
def backwardExps {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) : ℕ → Fin m → List ℕ
  | 0, _ => []
  | k + 1, t => a (cycPrev hm t) :: backwardExps hm a k (cycPrev hm t)

private lemma backwardExps_length {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (k : ℕ) (t : Fin m) :
    (backwardExps hm a k t).length = k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp [backwardExps, ih]

private lemma backwardExps_admits {m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (ha1 : ∀ t : Fin m, 1 ≤ a t) (hx_props : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) :
    ∀ k : ℕ, ∀ t : Fin m, AdmitsBackwardRun (backwardExps hm a k t) (x t)
  | 0, t => hx_props t
  | k + 1, t => by
    let u := cycPrev hm t
    have hsu := hstep u
    rw [cycPrev_succ hm t] at hsu
    exact ⟨ha1 u, (hx_props t).1, (hx_props t).2, x u, hsu, backwardExps_admits hm x a ha1 hx_props hstep k u⟩

/-- **Universal Cycle All-Ones Run Cap (`2 * 3 ^ r ≤ z + 1`):** any run of `r ≥ 1` consecutive
single halvings `a = 1` on a Syracuse cycle `(x, a)` forces endpoint `z ≥ 2 * 3 ^ r - 1`. -/
theorem cycle_all_ones_run_two_mul_three_pow_le {m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (ha1 : ∀ t : Fin m, 1 ≤ a t) (hx_props : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1)
    (t₀ : Fin m) {r : ℕ} (hr : 1 ≤ r)
    (hones : ∀ j : ℕ, j < r → a ⟨(t₀.1 + j) % m, Nat.mod_lt _ (by omega)⟩ = 1) :
    2 * 3 ^ r ≤ x ⟨(t₀.1 + r) % m, Nat.mod_lt _ (by omega)⟩ + 1 := by
  have hrep : ∀ s ≤ r,
      backwardExps hm a s ⟨(t₀.1 + s) % m, Nat.mod_lt _ (by omega)⟩ = List.replicate s 1 := by
    intro s hs
    induction s with
    | zero => rfl
    | succ k ih =>
      let tk1 : Fin m := ⟨(t₀.1 + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩
      let tk : Fin m := ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩
      have hprev : cycPrev hm tk1 = tk := by
        apply Fin.ext; dsimp [cycPrev, tk1, tk]
        rw [show (t₀.1 + (k + 1)) % m + m - 1 = (t₀.1 + (k + 1)) % m + (m - 1) by omega,
          Nat.mod_add_mod, show t₀.1 + (k + 1) + (m - 1) = (t₀.1 + k) + m by omega, Nat.add_mod_right]
      have ha_k : a tk = 1 := hones k (by omega)
      change a (cycPrev hm tk1) :: backwardExps hm a k (cycPrev hm tk1) = List.replicate (k + 1) 1
      rw [hprev, ha_k, ih (by omega), List.replicate_succ]
  have hadm := backwardExps_admits hm x a ha1 hx_props hstep r ⟨(t₀.1 + r) % m, Nat.mod_lt _ (by omega)⟩
  rw [hrep r le_rfl] at hadm
  exact (card_all_ones_residues_eq_two hr).2 _ hadm

/-- **Universal `k`-Step Sliding-Window Cycle Height Inequality (`H_k ≥ 0`):**
on every `c = 1` Syracuse cycle `(x, a)` and every `(k, B)`,
`∑ t : Fin m, minWindowHalvingK k B (x t) ≤ k * ∑ t : Fin m, a t`. -/
theorem cycle_kstep_sliding_window_height_nonneg {m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (ha1 : ∀ t : Fin m, 1 ≤ a t) (hx_props : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1)
    (k B : ℕ) :
    ∑ t : Fin m, minWindowHalvingK k B (x t) ≤ k * ∑ t : Fin m, a t := by
  have hsum_b : ∑ t : Fin m, (backwardExps hm a k t).sum = k * ∑ t : Fin m, a t := by
    induction k with
    | zero => simp [backwardExps]
    | succ k ih =>
      simp only [backwardExps, List.sum_cons, Finset.sum_add_distrib]
      rw [sum_cycPrev hm (fun t => a t), sum_cycPrev hm (fun t => (backwardExps hm a k t).sum), ih]
      ring
  calc ∑ t : Fin m, minWindowHalvingK k B (x t)
      ≤ ∑ t : Fin m, (backwardExps hm a k t).sum := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hlen := backwardExps_length hm a k t
        have hge := admitsBackwardRun_sum_ge_minWindowHalvingK (B := B)
          (backwardExps_admits hm x a ha1 hx_props hstep k t)
        rwa [hlen] at hge
    _ = k * ∑ t : Fin m, a t := hsum_b

/-- **Critical-Slope `k = 3, B = 5` Pruning Certificate (`17 / 54` mod `162`) & `F1` (`min = 17`) Refutation:**
out of `54` coprime-to-`6` residues modulo `162`, exactly `17` admit `k = 3` halving sum `≤ 5`
(`37` force `≥ 6`), and the `F1` `min = 17` cycle violates `3 * ∑ a ≤ ∑ minWindowHalvingK 3 5`. -/
theorem critical_slope_k3_pruning_17_of_54 :
    ((Finset.range 162).filter (fun z => z % 2 = 1 ∧ z % 3 ≠ 0 ∧ minWindowHalvingK 3 5 z ≤ 5)).card = 17 ∧
    ((Finset.range 162).filter (fun z => z % 2 = 1 ∧ z % 3 ≠ 0 ∧ 6 ≤ minWindowHalvingK 3 5 z)).card = 37 ∧
    (let x₃ : Fin 7 → ℕ := ![17, 25, 37, 55, 41, 61, 91]
     let a₃ : Fin 7 → ℕ := ![1, 1, 1, 2, 1, 1, 4]
     (∀ t : Fin 7, 2 ^ (a₃ t) * x₃ ⟨(t.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ = 3 * x₃ t - 1) ∧
       3 * ∑ t : Fin 7, a₃ t < ∑ t : Fin 7, minWindowHalvingK 3 5 (x₃ t)) := by
  decide

/-- **Autonomous Shortcut-Cycle Backward `3`-Adic Tower & All-Ones Run Cap (`Track 31C`):**
extracted directly from raw periodic `iterShortcut` hypotheses `(1 ≤ x₀, 1 ≤ S, iterShortcut S x₀ = x₀, ∀ t, iterShortcut t x₀ ≠ 1)`. -/
theorem autonomous_cycle_backward_3adic_tower_and_all_ones_cap {x₀ S : ℕ}
    (hx₀ : 1 ≤ x₀) (hS : 1 ≤ S) (hcyc : iterShortcut S x₀ = x₀)
    (hno1 : ∀ t : ℕ, iterShortcut t x₀ ≠ 1) :
    ∃ (x_min P m : ℕ) (_hm : 2 ≤ m) (x a : Fin m → ℕ),
      7 ≤ x_min ∧ m < P ∧ P ≤ S ∧ (∑ t : Fin m, a t) = P ∧
      (∀ t : Fin m, x_min ≤ x t ∧ 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) ∧
      (∀ k B : ℕ, ∑ t : Fin m, minWindowHalvingK k B (x t) ≤ k * P) ∧
      (∀ (t₀ : Fin m) (r : ℕ), 1 ≤ r →
        (∀ j : ℕ, j < r → a ⟨(t₀.1 + j) % m, Nat.mod_lt _ (by omega)⟩ = 1) →
        2 * 3 ^ r ≤ x ⟨(t₀.1 + r) % m, Nat.mod_lt _ (by omega)⟩ + 1) := by
  rcases minimal_shortcut_cycle_syracuse_extraction hx₀ hS hcyc hno1 with
    ⟨x_min, P, m, hm, x, a, hx7, hmP, hPS, _hx_inj, ha_sum, hx_props, hstep⟩
  have hm1 : 1 ≤ m := by omega
  have ha1 : ∀ t : Fin m, 1 ≤ a t := by
    intro t; by_contra h0
    have ha0 : a t = 0 := by omega
    have hst := hstep t; rw [ha0, pow_zero, one_mul] at hst
    have h1 := (hx_props ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).1
    have h2 := (hx_props t).1
    omega
  have hx23 : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0 := fun t => ⟨(hx_props t).1, (hx_props t).2.1⟩
  refine ⟨x_min, P, m, hm, x, a, hx7, hmP, hPS, ha_sum, fun t => ⟨(hx_props t).2.2, hstep t⟩, ?_, ?_⟩
  · intro k B
    rw [← ha_sum]
    exact cycle_kstep_sliding_window_height_nonneg hm1 x a ha1 hx23 hstep k B
  · intro t₀ r hr hones
    exact cycle_all_ones_run_two_mul_three_pow_le hm1 x a ha1 hx23 hstep t₀ hr hones

end CollatzAnalytic.Backward3AdicIntegralityTowerCore

-- APAF Bioinformatics | Backward3AdicIntegralityTowerCore.lean | Approved | 2026-12-11
