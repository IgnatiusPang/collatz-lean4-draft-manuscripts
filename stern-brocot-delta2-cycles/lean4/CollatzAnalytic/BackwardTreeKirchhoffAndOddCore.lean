/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore

/-!
# Odd-Seed Equivalence & Kirchhoff Backward-Tree Conservation (`Track 34A` / `H-B1`)

Formalises the exact backward-tree structural reductions screened in Campaign 34 Phase 0 (`T2`):
1. **`odd_target_reachesSeed_two_pow_iff`:** For every odd target `a`, `ReachesSeed a (2^k * n) ↔
   ReachesSeed a n`, contrasted with the even-target falsifier `ReachesSeed 16 (2^4 * 1) ∧
   ¬ ReachesSeed 16 1`.
2. **`coprime3_seed_has_odd_coprime3_ancestor_within_four`:** Every seed `a ≥ 1` with `3 ∤ a` has
   an odd coprime-to-`3` ancestor `u` reaching `a` in at most `4` shortcut steps inside every
   backward Collatz-closed set containing `a`.
3. **`hasPositiveBackwardTreeDensity_iff_odd_coprime3_seeds`:** Exact logical equivalence between
   `HasPositiveBackwardTreeDensity` (arbitrary backward-closed sets `S`) and
   `HasOddCoprime3SeedDensity` (explicit `ReachesSeed u` trees at odd coprime-to-`3` roots `u`).
4. **`nonperiodic_reachesSeed_kirchhoff_split`:** Exact Kirchhoff preimage count decomposition for
   every non-periodic node `m ≥ 1` (`m % 3 ≠ 2` vs `m % 3 = 2`), showing why `m = 2` (periodic)
   loses conservation.
-/

namespace CollatzAnalytic.BackwardTreeKirchhoffAndOddCore

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore

/-! ## 1. Odd-Target Dyadic Invariance & Even-Target Falsifier -/

/-- The shortcut orbit of `1` alternates strictly inside `{1, 2}`. -/
theorem iterShortcut_one_mem (t : ℕ) : iterShortcut t 1 = 1 ∨ iterShortcut t 1 = 2 := by
  induction t with
  | zero => left; rfl
  | succ k ih =>
    rw [iterShortcut_succ_right]
    rcases ih with hk | hk <;> rw [hk]
    · right; decide
    · left; decide

private lemma reachesSeed_two_mul_iff_of_odd {a : ℕ} (ha : a % 2 = 1) (n : ℕ) :
    ReachesSeed a (2 * n) ↔ ReachesSeed a n := by
  have hstep : shortcutStep (2 * n) = n := by
    unfold shortcutStep
    have hev : (2 * n) % 2 = 0 := by omega
    simp [hev]
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero =>
      simp [iterShortcut] at ht
      omega
    | succ t' =>
      refine ⟨t', ?_⟩
      simpa [iterShortcut, hstep] using ht
  · rintro ⟨t, ht⟩
    exact ⟨t + 1, by simpa [iterShortcut, hstep] using ht⟩

/-- **Odd-Target Dyadic Invariance (with Even-Target Counterexample):**
For every odd target `a` and every `k n : ℕ`, `ReachesSeed a (2 ^ k * n) ↔ ReachesSeed a n`, whereas
at the even target `a = 16`, `2 ^ 4 * 1` reaches `16` while `1` does not. -/
theorem odd_target_reachesSeed_two_pow_iff :
    (∀ {a : ℕ}, a % 2 = 1 → ∀ k n : ℕ, ReachesSeed a (2 ^ k * n) ↔ ReachesSeed a n) ∧
    (ReachesSeed 16 (2 ^ 4 * 1) ∧ ¬ ReachesSeed 16 1) := by
  refine ⟨?_, ⟨⟨0, by decide⟩, ?_⟩⟩
  · intro a ha k n
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
      exact (reachesSeed_two_mul_iff_of_odd ha (2 ^ k * n)).trans ih
  · rintro ⟨t, ht⟩
    rcases iterShortcut_one_mem t with h1 | h2 <;> omega

/-! ## 2. Four-Step Odd Coprime-to-3 Ancestor & Backward-Tree Density Equivalence -/

private lemma coprime3_mod3_two_odd_ancestor {b : ℕ} (hb : 1 ≤ b) (hb3 : b % 3 = 2) :
    ∃ u d : ℕ, 1 ≤ u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ d ≤ 3 ∧ iterShortcut d u = b ∧
      ∀ S : ℕ → Prop, IsBackwardCollatzClosed S → S b → S u := by
  let u₁ := (2 * b - 1) / 3
  have hu1_eq : 3 * u₁ + 1 = 2 * b := by dsimp [u₁]; omega
  have hu1_pos : 1 ≤ u₁ := by omega
  have hu1_odd : u₁ % 2 = 1 := by omega
  have hstep1 : shortcutStep u₁ = b := by
    unfold shortcutStep
    have hne : u₁ % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega
  by_cases hu1_3 : u₁ % 3 ≠ 0
  · refine ⟨u₁, 1, hu1_pos, hu1_odd, hu1_3, by omega, ?_, fun S hS hSb => ?_⟩
    · simpa [iterShortcut] using hstep1
    · exact hS.2 b hb hSb hb3
  · have hu1_div3 : u₁ % 3 = 0 := by omega
    have hb9 : b % 9 = 5 := by omega
    let u₃ := (8 * b - 1) / 3
    have hu3_eq : 3 * u₃ + 1 = 8 * b := by dsimp [u₃]; omega
    have hu3_pos : 1 ≤ u₃ := by omega
    have hu3_odd : u₃ % 2 = 1 := by omega
    have hu3_3 : u₃ % 3 ≠ 0 := by omega
    have hs3 : shortcutStep u₃ = 4 * b := by
      unfold shortcutStep
      have hne : u₃ % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      omega
    have hs4 : shortcutStep (4 * b) = 2 * b := by
      unfold shortcutStep
      have hev : (4 * b) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      omega
    have hs2 : shortcutStep (2 * b) = b := by
      unfold shortcutStep
      have hev : (2 * b) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      omega
    refine ⟨u₃, 3, hu3_pos, hu3_odd, hu3_3, le_rfl, ?_, fun S hS hSb => ?_⟩
    · simp only [iterShortcut, hs3, hs4, hs2]
    · have hS2b : S (2 * b) := hS.1 b hb hSb
      have hS4b : S (4 * b) := by
        simpa [show 2 * (2 * b) = 4 * b by omega] using hS.1 (2 * b) (by omega) hS2b
      have h4b3 : (4 * b) % 3 = 2 := by omega
      simpa [u₃, show 2 * (4 * b) - 1 = 8 * b - 1 by omega] using hS.2 (4 * b) (by omega) hS4b h4b3

/-- **Four-Step Odd Coprime-to-3 Ancestor:**
Every seed `a ≥ 1` with `3 ∤ a` has an odd coprime-to-`3` ancestor `u` reaching `a` in `d ≤ 4`
shortcut steps inside every backward Collatz-closed predicate `S` containing `a`. -/
theorem coprime3_seed_has_odd_coprime3_ancestor_within_four (a : ℕ) (ha : 1 ≤ a) (ha3 : a % 3 ≠ 0) :
    ∃ u d : ℕ, 1 ≤ u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ d ≤ 4 ∧ iterShortcut d u = a ∧
      ∀ S : ℕ → Prop, IsBackwardCollatzClosed S → S a → S u := by
  by_cases haodd : a % 2 = 1
  · exact ⟨a, 0, ha, haodd, ha3, by omega, rfl, fun _ _ hSa => hSa⟩
  · by_cases ha2 : a % 3 = 2
    · rcases coprime3_mod3_two_odd_ancestor ha ha2 with ⟨u, d, hu1, huodd, hu3, hd3, hiter, hSmem⟩
      exact ⟨u, d, hu1, huodd, hu3, by omega, hiter, hSmem⟩
    · have hb3 : (2 * a) % 3 = 2 := by omega
      rcases coprime3_mod3_two_odd_ancestor (by omega : 1 ≤ 2 * a) hb3 with
        ⟨u, d, hu1, huodd, hu3, hd3, hiter, hSmem⟩
      have hs2a : shortcutStep (2 * a) = a := by
        unfold shortcutStep
        have hev : (2 * a) % 2 = 0 := by omega
        simp [hev]
      refine ⟨u, d + 1, hu1, huodd, hu3, by omega, ?_, fun S hS hSa => ?_⟩
      · rw [iterShortcut_succ_right, hiter, hs2a]
      · exact hSmem S hS (hS.1 a ha hSa)

/-- Positive backward-tree lower natural density specialised to explicit `ReachesSeed u` trees at
odd coprime-to-`3` roots `u`. -/
def HasOddCoprime3SeedDensity : Prop :=
  ∀ u : ℕ, 1 ≤ u → u % 2 = 1 → u % 3 ≠ 0 →
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ≤ (seedReachCount (ReachesSeed u) X : ℝ)

private lemma backwardClosed_of_reachesSeed {S : ℕ → Prop} (hS : IsBackwardCollatzClosed S)
    {u : ℕ} (hSu : S u) : ∀ {t n : ℕ}, 1 ≤ n → iterShortcut t n = u → S n
  | 0, n, _, ht => by
    simp [iterShortcut] at ht
    rwa [ht]
  | t + 1, n, hn, ht => by
    have hs1 : 1 ≤ shortcutStep n := iterShortcut_pos hn 1
    have hS_next : S (shortcutStep n) := backwardClosed_of_reachesSeed hS hSu hs1 ht
    by_cases hnev : n % 2 = 0
    · have hs_eq : shortcutStep n = n / 2 := by unfold shortcutStep; simp [hnev]
      have hn_eq : 2 * (n / 2) = n := by omega
      rw [hs_eq] at hS_next
      rw [← hn_eq]
      exact hS.1 (n / 2) (by omega) hS_next
    · have hs_eq : shortcutStep n = (3 * n + 1) / 2 := by
        unfold shortcutStep; simp [hnev]
      have hm1 : 1 ≤ (3 * n + 1) / 2 := by omega
      have hm3 : ((3 * n + 1) / 2) % 3 = 2 := by omega
      have hback : (2 * ((3 * n + 1) / 2) - 1) / 3 = n := by omega
      rw [hs_eq] at hS_next
      rw [← hback]
      exact hS.2 ((3 * n + 1) / 2) hm1 hS_next hm3

/-- **`H-B1` Reduction to Odd Coprime-to-`3` Roots:**
`HasPositiveBackwardTreeDensity` holds for all backward Collatz-closed sets if and only if
every single odd coprime-to-`3` seed tree `ReachesSeed u` has positive lower natural density. -/
theorem hasPositiveBackwardTreeDensity_iff_odd_coprime3_seeds :
    HasPositiveBackwardTreeDensity ↔ HasOddCoprime3SeedDensity := by
  constructor
  · intro hpos u hu huodd hu3
    exact hpos (ReachesSeed u) (reachesSeed_isBackwardClosed u) ⟨u, hu, hu3, reachesSeed_self u⟩
  · intro hodd S hS ⟨x₀, hx0, hx03, hSx0⟩
    rcases coprime3_seed_has_odd_coprime3_ancestor_within_four x₀ hx0 hx03 with
      ⟨u, _, hu1, huodd, hu3, _, _, hSmem⟩
    have hSu : S u := hSmem S hS hSx0
    obtain ⟨c, hc, X₀, hX₀⟩ := hodd u hu1 huodd hu3
    refine ⟨c, hc, X₀, fun X hX => ?_⟩
    have hcard : seedReachCount (ReachesSeed u) X ≤ seedReachCount S X := by
      unfold seedReachCount
      apply Finset.card_le_card
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, backwardClosed_of_reachesSeed hS hSu hn.1.1 hn.2.choose_spec⟩
    exact le_trans (hX₀ X hX) (Nat.cast_le.mpr hcard)

/-! ## 3. Exact Non-Periodic Kirchhoff Preimage Conservation -/

private lemma reachesSeed_split_of_nonperiodic {m : ℕ} (hm : 1 ≤ m)
    (hnp : ∀ t : ℕ, 1 ≤ t → iterShortcut t m ≠ m) (n : ℕ) (hn : 1 ≤ n) :
    ReachesSeed m n ↔
      n = m ∨ ReachesSeed (2 * m) n ∨ (m % 3 = 2 ∧ ReachesSeed ((2 * m - 1) / 3) n) := by
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero =>
      left
      simpa [iterShortcut] using ht
    | succ t =>
      let y := iterShortcut t n
      have hy_pos : 1 ≤ y := iterShortcut_pos hn t
      have hsy : shortcutStep y = m := by rwa [iterShortcut_succ_right] at ht
      by_cases hyev : y % 2 = 0
      · have hy_eq : y = 2 * m := by
          unfold shortcutStep at hsy
          simp [hyev] at hsy
          omega
        right; left
        exact ⟨t, hy_eq⟩
      · have hy_eq : 2 * m = 3 * y + 1 := by
          unfold shortcutStep at hsy
          simp [hyev] at hsy
          omega
        have hm3 : m % 3 = 2 := by omega
        have hy_val : y = (2 * m - 1) / 3 := by omega
        right; right
        exact ⟨hm3, t, by dsimp [y] at hy_val; exact hy_val⟩
  · rintro (rfl | ⟨t, ht⟩ | ⟨hm3, t, ht⟩)
    · exact reachesSeed_self _
    · have hs : shortcutStep (2 * m) = m := by unfold shortcutStep; simp
      exact ⟨t + 1, by rw [iterShortcut_succ_right, ht, hs]⟩
    · have hs : shortcutStep ((2 * m - 1) / 3) = m := by
        unfold shortcutStep
        have hodd : ((2 * m - 1) / 3) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte]
        omega
      exact ⟨t + 1, by rw [iterShortcut_succ_right, ht, hs]⟩

private lemma nonperiodic_self_disjoint {m u : ℕ} (hstep : shortcutStep u = m)
    (hnp : ∀ t : ℕ, 1 ≤ t → iterShortcut t m ≠ m) : ¬ ReachesSeed u m := by
  rintro ⟨t, ht⟩
  have hbad : iterShortcut (t + 1) m = m := by rw [iterShortcut_succ_right, ht, hstep]
  exact hnp (t + 1) (by omega) hbad

private lemma nonperiodic_two_branches_disjoint {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 2)
    (hnp : ∀ t : ℕ, 1 ≤ t → iterShortcut t m ≠ m) :
    ∀ n : ℕ, ¬ (ReachesSeed (2 * m) n ∧ ReachesSeed ((2 * m - 1) / 3) n) := by
  intro n ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
  have hs1 : shortcutStep (2 * m) = m := by unfold shortcutStep; simp
  have hs2 : shortcutStep ((2 * m - 1) / 3) = m := by
    unfold shortcutStep
    have hodd : ((2 * m - 1) / 3) % 2 ≠ 0 := by omega
    simp only [hodd, ↓reduceIte]
    omega
  have h1 : iterShortcut (t₁ + 1) n = m := by rw [iterShortcut_succ_right, ht₁, hs1]
  have h2 : iterShortcut (t₂ + 1) n = m := by rw [iterShortcut_succ_right, ht₂, hs2]
  have hne : t₁ ≠ t₂ := by
    intro heq
    rw [heq, ht₂] at ht₁
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hadd : (t₁ + 1) + (t₂ - t₁) = t₂ + 1 := by omega
    rw [← hadd, iterShortcut_add, h1] at h2
    exact hnp (t₂ - t₁) (by omega) h2
  · have hadd : (t₂ + 1) + (t₁ - t₂) = t₁ + 1 := by omega
    rw [← hadd, iterShortcut_add, h2] at h1
    exact hnp (t₁ - t₂) (by omega) h1

/-- **Kirchhoff Preimage Conservation at Every Non-Periodic Node `m ≥ 1`:**
Whenever `∀ t ≥ 1, iterShortcut t m ≠ m`, the backward tree `ReachesSeed m` partitions cleanly
into `{m}`, `ReachesSeed (2 * m)`, and (iff `m % 3 = 2`) `ReachesSeed ((2 * m - 1) / 3)`, yielding
exact equality of `seedReachCount` on `[1, X]` for all `X`. -/
theorem nonperiodic_reachesSeed_kirchhoff_split {m : ℕ} (hm : 1 ≤ m)
    (hnp : ∀ t : ℕ, 1 ≤ t → iterShortcut t m ≠ m) :
    (m % 3 ≠ 2 →
      (∀ n : ℕ, 1 ≤ n → (ReachesSeed m n ↔ n = m ∨ ReachesSeed (2 * m) n)) ∧
      (∀ X : ℕ, seedReachCount (ReachesSeed m) X =
        seedReachCount (ReachesSeed (2 * m)) X + (if m ≤ X then 1 else 0))) ∧
    (m % 3 = 2 →
      (∀ n : ℕ, ¬ (ReachesSeed (2 * m) n ∧ ReachesSeed ((2 * m - 1) / 3) n)) ∧
      (∀ n : ℕ, 1 ≤ n →
        (ReachesSeed m n ↔ n = m ∨ ReachesSeed (2 * m) n ∨ ReachesSeed ((2 * m - 1) / 3) n)) ∧
      (∀ X : ℕ, seedReachCount (ReachesSeed m) X =
        seedReachCount (ReachesSeed (2 * m)) X +
          seedReachCount (ReachesSeed ((2 * m - 1) / 3)) X + (if m ≤ X then 1 else 0))) := by
  have hs_even : shortcutStep (2 * m) = m := by unfold shortcutStep; simp
  have hdisj_self_e : ¬ ReachesSeed (2 * m) m := nonperiodic_self_disjoint hs_even hnp
  constructor
  · intro hm_ne3
    have hiff : ∀ n : ℕ, 1 ≤ n → (ReachesSeed m n ↔ n = m ∨ ReachesSeed (2 * m) n) := by
      intro n hn
      have h := reachesSeed_split_of_nonperiodic hm hnp n hn
      constructor
      · intro hrm
        rcases h.mp hrm with rfl | h2m | ⟨h32, _⟩
        · exact Or.inl rfl
        · exact Or.inr h2m
        · exact absurd h32 hm_ne3
      · intro hr
        rcases hr with rfl | h2m
        · exact reachesSeed_self _
        · exact h.mpr (Or.inr (Or.inl h2m))
    refine ⟨hiff, fun X => ?_⟩
    unfold seedReachCount
    let A := (Finset.Icc 1 X).filter (ReachesSeed m)
    let B := (Finset.Icc 1 X).filter (ReachesSeed (2 * m))
    let S := (Finset.Icc 1 X).filter (fun n => n = m)
    have hAB : Disjoint B S := by
      rw [Finset.disjoint_left]
      intro n hnB hnS
      have hn2m := (Finset.mem_filter.mp hnB).2
      have hnm := (Finset.mem_filter.mp hnS).2
      rw [hnm] at hn2m
      exact hdisj_self_e hn2m
    have hEq : A = B ∪ S := by
      ext n
      simp only [A, B, S, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ⟨hnIcc, hrm⟩
        rcases (hiff n hnIcc.1).mp hrm with rfl | h2m
        · right; exact ⟨hnIcc, rfl⟩
        · left; exact ⟨hnIcc, h2m⟩
      · rintro (⟨hnIcc, h2m⟩ | ⟨hnIcc, rfl⟩)
        · exact ⟨hnIcc, (hiff n hnIcc.1).mpr (Or.inr h2m)⟩
        · exact ⟨hnIcc, reachesSeed_self _⟩
    have hScard : S.card = if m ≤ X then 1 else 0 := by
      by_cases hmX : m ≤ X
      · have hSe : S = {m} := by
          ext n; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor <;> [rintro ⟨_, rfl⟩; rintro rfl] <;> [rfl; exact ⟨⟨hm, hmX⟩, rfl⟩]
        simp [hmX, hSe]
      · have hSe : S = ∅ := by
          ext n; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hnX⟩, rfl⟩; exact hmX hnX
        simp [hmX, hSe]
    show A.card = B.card + (if m ≤ X then 1 else 0)
    rw [hEq, Finset.card_union_of_disjoint hAB, hScard]
  · intro hm3
    have hdisj := nonperiodic_two_branches_disjoint hm hm3 hnp
    have hs_odd : shortcutStep ((2 * m - 1) / 3) = m := by
      unfold shortcutStep
      have hodd : ((2 * m - 1) / 3) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]
      omega
    have hdisj_self_o : ¬ ReachesSeed ((2 * m - 1) / 3) m := nonperiodic_self_disjoint hs_odd hnp
    have hiff : ∀ n : ℕ, 1 ≤ n →
        (ReachesSeed m n ↔ n = m ∨ ReachesSeed (2 * m) n ∨ ReachesSeed ((2 * m - 1) / 3) n) := by
      intro n hn
      have h := reachesSeed_split_of_nonperiodic hm hnp n hn
      constructor
      · intro hrm
        rcases h.mp hrm with rfl | h2m | ⟨_, ho⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h2m)
        · exact Or.inr (Or.inr ho)
      · intro hr
        rcases hr with rfl | h2m | ho
        · exact reachesSeed_self _
        · exact h.mpr (Or.inr (Or.inl h2m))
        · exact h.mpr (Or.inr (Or.inr ⟨hm3, ho⟩))
    refine ⟨hdisj, hiff, fun X => ?_⟩
    unfold seedReachCount
    let A := (Finset.Icc 1 X).filter (ReachesSeed m)
    let B := (Finset.Icc 1 X).filter (ReachesSeed (2 * m))
    let C := (Finset.Icc 1 X).filter (ReachesSeed ((2 * m - 1) / 3))
    let S := (Finset.Icc 1 X).filter (fun n => n = m)
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro n hnB hnC
      exact hdisj n ⟨(Finset.mem_filter.mp hnB).2, (Finset.mem_filter.mp hnC).2⟩
    have hBCS : Disjoint (B ∪ C) S := by
      rw [Finset.disjoint_left]
      intro n hnBC hnS
      have hnm := (Finset.mem_filter.mp hnS).2
      rw [hnm] at hnBC
      rcases Finset.mem_union.mp hnBC with hB | hC
      · exact hdisj_self_e (Finset.mem_filter.mp hB).2
      · exact hdisj_self_o (Finset.mem_filter.mp hC).2
    have hEq : A = (B ∪ C) ∪ S := by
      ext n
      simp only [A, B, C, S, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ⟨hnIcc, hrm⟩
        rcases (hiff n hnIcc.1).mp hrm with rfl | h2m | ho
        · right; exact ⟨hnIcc, rfl⟩
        · left; left; exact ⟨hnIcc, h2m⟩
        · left; right; exact ⟨hnIcc, ho⟩
      · rintro ((⟨hnIcc, h2m⟩ | ⟨hnIcc, ho⟩) | ⟨hnIcc, rfl⟩)
        · exact ⟨hnIcc, (hiff n hnIcc.1).mpr (Or.inr (Or.inl h2m))⟩
        · exact ⟨hnIcc, (hiff n hnIcc.1).mpr (Or.inr (Or.inr ho))⟩
        · exact ⟨hnIcc, reachesSeed_self _⟩
    have hScard : S.card = if m ≤ X then 1 else 0 := by
      by_cases hmX : m ≤ X
      · have hSe : S = {m} := by
          ext n; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor <;> [rintro ⟨_, rfl⟩; rintro rfl] <;> [rfl; exact ⟨⟨hm, hmX⟩, rfl⟩]
        simp [hmX, hSe]
      · have hSe : S = ∅ := by
          ext n; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hnX⟩, rfl⟩; exact hmX hnX
        simp [hmX, hSe]
    show A.card = B.card + C.card + (if m ≤ X then 1 else 0)
    rw [hEq, Finset.card_union_of_disjoint hBCS, Finset.card_union_of_disjoint hBC, hScard]

end CollatzAnalytic.BackwardTreeKirchhoffAndOddCore

-- APAF Bioinformatics | BackwardTreeKirchhoffAndOddCore.lean | Approved | 2026-12-11
