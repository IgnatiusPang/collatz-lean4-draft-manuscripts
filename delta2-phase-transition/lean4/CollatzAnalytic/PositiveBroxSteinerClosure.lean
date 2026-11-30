/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BroxFewDescentsCycles
import CollatzAnalytic.UnconditionalCycles
import CollatzAnalytic.UnconditionalTwoSwapCycles

/-!
# Phase 82 (Track B): Positive Brox–Steiner Cycle Bridge & Logarithmic-Descent Exclusion

Upgrades T. Brox's qualitative few-descents cycle finiteness (`CollatzAnalytic.BroxFewDescentsCycles`,
`[brox2000]`, `[merle-ootf2026]`) on positive `ℤ`-cycles (`∀ x ∈ C, 0 < x`) by bridging
`BroxFewDescentsCycles.descentPart C` to Steiner circuit chains (`CollatzLean.ValidCircuits`):

1. **`positive_cycle_descents_eq_circuits`:** On every positive `IsIntShortcutCycle C`, the number of
   Brox descending elements `(descentPart C).card` equals the exact Steiner circuit count `cs.length`.
2. **`no_nontrivial_positive_cycle_descents_le_34`:** Upgrading Brox Corollary 1.2 on `ℤ_{>0}` from
   "finitely many cycles" to **zero nontrivial positive cycles** whenever `(descentPart C).card ≤ 34`
   (plus conditional `2^68 → ≤ 92` and `2^71 → ≤ 95` companions).
3. **`no_nontrivial_positive_cycle_descents_le_six_fifths_log` (All-`m` Unconditional Exclusion):**
   Every positive `IsIntShortcutCycle C` satisfying
   `(descentPart C).card ≤ (6 / 5) * Real.log (oddPart C).card` is `{1, 2}` (in fact no positive
   `ℤ`-cycle has so few descents, since `{1, 2}` already has `δ = 1 > 0 = (6/5) log 1`;
   proved cleanly via `35 ≤ δ ≤ (6/5) log K → 2^40 ≤ K` + `κ = 14`).
4. **`negative_cycle_17_satisfies_six_fifths_log` (`3n - 1` Foil #1) & Non-Vacuity Witnesses:**
   Exhibits `{1, 2}` (`δ = 1 ≤ 34`, `cs = [(1, 1)]`) for `no_nontrivial_positive_cycle_descents_le_34`,
   and the negative cycle of `-17` (`|oddPart| = 7`, `|descentPart| = 2 ≤ (6/5) log 7`) for `3n - 1`.
-/

namespace CollatzAnalytic.PositiveBroxSteinerClosure

open scoped BigOperators
open Real
open CollatzAnalytic.BroxFewDescentsCycles

/-! ## 1. Natural-Number Orbit Bridges & `C = {1, 2}` Classification -/

/-- Exact iterate bridge from `CollatzLean.iterShortcut` to `intShortcut`. -/
theorem intShortcut_iter_natCast (k n : ℕ) :
    intShortcut^[k] (n : ℤ) = (CollatzLean.iterShortcut k n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, intShortcut_natCast, ih]
    rfl

/-- An odd natural number `n` is a Brox descent (`4 ∣ 3n + 1`) iff `shortcutStep n` is even. -/
theorem odd_shortcutStep_even_iff_four_dvd {n : ℕ} (hodd : n % 2 = 1) :
    (CollatzLean.shortcutStep n) % 2 = 0 ↔ (4 : ℤ) ∣ 3 * (n : ℤ) + 1 := by
  unfold CollatzLean.shortcutStep
  have hne : n % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  constructor
  · intro hev
    refine ⟨((3 * n + 1) / 2 / 2 : ℕ), ?_⟩
    omega
  · rintro ⟨t, ht⟩
    omega

private lemma iter_intShortcut_one_mem (k : ℕ) :
    intShortcut^[k] (1 : ℤ) = 1 ∨ intShortcut^[k] (1 : ℤ) = 2 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h1 | h2
    · right; rw [h1]; decide
    · left; rw [h2]; decide

/-- Any `IsIntShortcutCycle C` containing `1` equals `{1, 2}`. -/
theorem positive_cycle_mem_one_eq_one_two {C : Finset ℤ} (hC : IsIntShortcutCycle C)
    (h1 : (1 : ℤ) ∈ C) : C = ({1, 2} : Finset ℤ) := by
  have hsub : C ⊆ ({1, 2} : Finset ℤ) := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := hC.transitive 1 h1 y hy
    rcases iter_intShortcut_one_mem k with h | h <;> simp [h]
  have h2 : (2 : ℤ) ∈ C := by
    have hcl := hC.closed 1 h1
    simpa [show intShortcut 1 = 2 by decide] using hcl
  refine Finset.Subset.antisymm hsub ?_
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl <;> assumption

private lemma totalStepsCircuits_eq_sum_map (cs : List (ℕ × ℕ)) :
    CollatzLean.totalStepsCircuits cs = (cs.map (fun p => p.1 + p.2)).sum := by
  induction cs with
  | nil => rfl
  | cons hd tl ih =>
    simp [CollatzLean.totalStepsCircuits, ih]

private lemma totalOddCircuits_eq_sum_map (cs : List (ℕ × ℕ)) :
    CollatzLean.totalOddCircuits cs = (cs.map Prod.fst).sum := by
  induction cs with
  | nil => rfl
  | cons hd tl ih =>
    simp [CollatzLean.totalOddCircuits, ih]

/-! ## 2. Exact Circuit Decomposition on Positive Cycles (`cs.length = (descentPart C).card`) -/

/-- On any positive `ℤ`-cycle (`∀ x ∈ C, 0 < x`), there exist `n₀ ≥ 1` (`(n₀ : ℤ) ∈ oddPart C`)
and a nonempty valid circuit chain `cs : List (ℕ × ℕ)` closing on `n₀` with exact period
`C.card`, odd steps `(oddPart C).card`, and circuit count `cs.length = (descentPart C).card`. -/
theorem positive_cycle_descents_eq_circuits {C : Finset ℤ} (hC : IsIntShortcutCycle C)
    (hpos : ∀ x ∈ C, 0 < x) :
    ∃ (n₀ : ℕ) (cs : List (ℕ × ℕ)),
      (n₀ : ℤ) ∈ oddPart C ∧
      1 ≤ n₀ ∧
      (∀ x ∈ C, n₀ ≤ x.natAbs) ∧
      cs ≠ [] ∧
      CollatzLean.ValidCircuits cs n₀ ∧
      CollatzLean.totalStepsCircuits cs = C.card ∧
      CollatzLean.totalOddCircuits cs = (oddPart C).card ∧
      cs.length = (descentPart C).card ∧
      CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n₀ = n₀ := by
  classical
  obtain ⟨x₀, hx₀odd, hmin⟩ := exists_min_abs_mem_oddPart hC
  have hx₀ : x₀ ∈ C := oddPart_subset C hx₀odd
  have hne : C ≠ {-1} := by
    intro heq
    have hneg : (-1 : ℤ) ∈ C := by rw [heq]; decide
    have := hpos (-1) hneg
    omega
  have hx₀_pos : 0 < x₀ := hpos x₀ hx₀
  let n₀ : ℕ := x₀.natAbs
  have hn₀_cast : (n₀ : ℤ) = x₀ := Int.natAbs_of_nonneg hx₀_pos.le
  have hn₀_pos : 1 ≤ n₀ := by omega
  let S : ℕ := C.card
  have hS1 : 1 ≤ S := Finset.card_pos.mpr hC.nonempty
  let x : ℕ → ℕ := fun k => CollatzLean.iterShortcut k n₀
  let w : ℕ → Bool := fun k => decide (x k % 2 = 1)
  have hx_cast : ∀ k, (x k : ℤ) = intShortcut^[k] x₀ := fun k => by
    dsimp [x]
    rw [← hn₀_cast, intShortcut_iter_natCast]
  have hx_step : ∀ k, x (k + 1) = CollatzLean.shortcutStep (x k) := fun k => by
    dsimp [x]
    rw [CollatzLean.iterShortcut_add k 1 n₀]
    rfl
  have hx_per : ∀ k, x (k + S) = x k := fun k => by
    have hz : (x (k + S) : ℤ) = (x k : ℤ) := by
      rw [hx_cast (k + S), hx_cast k, Nat.add_comm k S, Function.iterate_add_apply]
      exact cycle_iter_card hC (intShortcut_iter_mem hC.closed hx₀ k)
    exact Int.ofNat.inj hz
  have hx₀_odd : x₀ % 2 ≠ 0 := (Finset.mem_filter.mp hx₀odd).2
  have hw0 : w 0 = true := by
    dsimp [w, x, CollatzLean.iterShortcut]
    exact decide_eq_true (by omega)
  have hpred_ev := min_abs_pred_even_of_ne_neg_one hC hne hx₀ hmin
  have hw_last : w (S - 1) = false := by
    dsimp [w]
    have hz : (x (S - 1) : ℤ) = intShortcut^[C.card - 1] x₀ := hx_cast (S - 1)
    have h0 : x (S - 1) % 2 = 0 := by omega
    exact decide_eq_false (by omega)
  have h_parse : ∀ (fuel pos : ℕ), pos ≤ S → (pos < S → w pos = true) → S - pos ≤ fuel →
      ∃ L : List (ℕ × ℕ × ℕ),
        (pos < S → L ≠ []) ∧
        (∀ p ∈ L, 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧
          CollatzLean.AllOddSteps p.2.1 (x p.1) ∧
          CollatzLean.AllEvenSteps p.2.2 (CollatzLean.iterShortcut p.2.1 (x p.1)) ∧
          CollatzLean.iterShortcut (p.2.1 + p.2.2) (x p.1) = x (p.1 + p.2.1 + p.2.2)) ∧
        (List.map (fun p => p.2.1 + p.2.2) L).sum = S - pos ∧
        (List.map (fun p => p.2.1) L).sum =
          ((Finset.Ico pos S).filter (fun k => w k = true)).card ∧
        L.length =
          ((Finset.Ico pos S).filter (fun k => w k = true ∧ w (k + 1) = false)).card ∧
        (∀ i : ℕ, (hi : i < L.length) →
          L[i].1 + L[i].2.1 + L[i].2.2 = if hnext : i + 1 < L.length then L[i + 1].1 else S) ∧
        (∀ h_ne : L ≠ [], (L.head h_ne).1 = pos) := by
    intro fuel
    induction fuel with
    | zero =>
      intro pos hpos_le _ h_rem
      have h_eq : pos = S := by omega
      subst h_eq
      exact ⟨[], by omega, by simp, by simp, by simp, by simp, by simp, fun h => (h rfl).elim⟩
    | succ fuel ih =>
      intro pos hpos_le hw_pos h_rem
      rcases eq_or_lt_of_le hpos_le with rfl | hpos_lt
      · exact ⟨[], by omega, by simp, by simp, by simp, by simp, by simp, fun h => (h rfl).elim⟩
      · have hw_t : w pos = true := hw_pos hpos_lt
        have h_ex_f : ∃ a, pos + a < S ∧ w (pos + a) = false :=
          ⟨S - 1 - pos, by omega, by rw [show pos + (S - 1 - pos) = S - 1 by omega]; exact hw_last⟩
        let a := Nat.find h_ex_f
        obtain ⟨hpa_lt, hw_pa_false⟩ := Nat.find_spec h_ex_f
        have ha_pos : 1 ≤ a := by
          rcases Nat.eq_zero_or_pos a with ha0 | hp
          · change w (pos + a) = false at hw_pa_false
            rw [ha0, add_zero] at hw_pa_false
            simp [hw_t] at hw_pa_false
          · exact hp
        have hw_odd_run : ∀ j < a, w (pos + j) = true := by
          intro j hj
          have h_not := Nat.find_min h_ex_f hj
          cases h : w (pos + j)
          · exact (h_not ⟨by omega, h⟩).elim
          · rfl
        have h_ex_t : ∃ b, 1 ≤ b ∧ pos + a + b ≤ S ∧ (pos + a + b < S → w (pos + a + b) = true) := by
          by_cases h_any : ∃ b, 1 ≤ b ∧ pos + a + b < S ∧ w (pos + a + b) = true
          · let b := Nat.find h_any
            obtain ⟨hb1, h_lt, h_tr⟩ := Nat.find_spec h_any
            exact ⟨b, hb1, le_of_lt h_lt, fun _ => h_tr⟩
          · exact ⟨S - (pos + a), by omega, by omega, by omega⟩
        let b := Nat.find h_ex_t
        obtain ⟨hb_pos, hpab_le, hw_next_true⟩ := Nat.find_spec h_ex_t
        have hw_even_run : ∀ j < b, w (pos + a + j) = false := by
          intro j hj
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · simpa using hw_pa_false
          · have h_not := Nat.find_min h_ex_t hj
            have h_lt_S : pos + a + j < S := by omega
            cases h : w (pos + a + j)
            · rfl
            · exact (h_not ⟨hj_pos, le_of_lt h_lt_S, fun _ => h⟩).elim
        have hall_odd : CollatzLean.AllOddSteps a (x pos) := by
          have hgen : ∀ k j, j + k = a → CollatzLean.AllOddSteps k (x (pos + j)) := by
            intro k
            induction k with
            | zero => intro _ _; trivial
            | succ k ihk =>
              intro j hjk
              have hj_lt : j < a := by omega
              have hwk : w (pos + j) = true := hw_odd_run j hj_lt
              have hx_odd : x (pos + j) % 2 = 1 := by
                simpa [w] using hwk
              refine ⟨hx_odd, ?_⟩
              rw [← hx_step, show pos + j + 1 = pos + (j + 1) by omega]
              exact ihk (j + 1) (by omega)
          simpa using hgen a 0 (by omega)
        have hall_even : CollatzLean.AllEvenSteps b (CollatzLean.iterShortcut a (x pos)) := by
          have hx_pa : CollatzLean.iterShortcut a (x pos) = x (pos + a) := by
            dsimp [x]
            rw [← CollatzLean.iterShortcut_add, show pos + a = a + pos by omega]
          rw [hx_pa]
          have hgen : ∀ k j, j + k = b → CollatzLean.AllEvenSteps k (x (pos + a + j)) := by
            intro k
            induction k with
            | zero => intro _ _; trivial
            | succ k ihk =>
              intro j hjk
              have hj_lt : j < b := by omega
              have hwk : w (pos + a + j) = false := hw_even_run j hj_lt
              have hx_ev : x (pos + a + j) % 2 = 0 := by
                have hne1 : ¬ (x (pos + a + j) % 2 = 1) := by
                  simpa [w] using hwk
                omega
              refine ⟨hx_ev, ?_⟩
              rw [← hx_step, show pos + a + j + 1 = pos + a + (j + 1) by omega]
              exact ihk (j + 1) (by omega)
          simpa using hgen b 0 (by omega)
        have h_cyc_eq : CollatzLean.iterShortcut (a + b) (x pos) = x (pos + a + b) := by
          dsimp [x]
          rw [← CollatzLean.iterShortcut_add, show pos + (a + b) = pos + a + b by omega]
        obtain ⟨L_tail, h_tail_ne, h_tail_props, h_tail_sum, h_tail_odd, h_tail_desc, h_tail_adj,
          h_tail_head⟩ := ih (pos + a + b) hpab_le hw_next_true (by omega)
        have hIco_split : Finset.Ico pos S = Finset.Ico pos (pos + a + b) ∪ Finset.Ico (pos + a + b) S := by
          ext k; simp only [Finset.mem_union, Finset.mem_Ico]; omega
        have hIco_disj : Disjoint (Finset.Ico pos (pos + a + b)) (Finset.Ico (pos + a + b) S) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [Finset.mem_Ico] at hk1 hk2
          omega
        have h_blk_odd : ((Finset.Ico pos (pos + a + b)).filter (fun k => w k = true)).card = a := by
          have hset : (Finset.Ico pos (pos + a + b)).filter (fun k => w k = true) =
              Finset.Ico pos (pos + a) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_Ico]
            constructor
            · rintro ⟨⟨hk1, hk2⟩, hwk⟩
              refine ⟨hk1, ?_⟩
              by_contra hge
              have hj : k - (pos + a) < b := by omega
              have hwf := hw_even_run (k - (pos + a)) hj
              rw [show pos + a + (k - (pos + a)) = k by omega] at hwf
              simp [hwk] at hwf
            · rintro ⟨hk1, hk2⟩
              refine ⟨⟨hk1, by omega⟩, ?_⟩
              have hj : k - pos < a := by omega
              have hwt := hw_odd_run (k - pos) hj
              rwa [show pos + (k - pos) = k by omega] at hwt
          rw [hset, Nat.card_Ico]; omega
        have h_blk_desc : ((Finset.Ico pos (pos + a + b)).filter
            (fun k => w k = true ∧ w (k + 1) = false)).card = 1 := by
          have hset : (Finset.Ico pos (pos + a + b)).filter (fun k => w k = true ∧ w (k + 1) = false) =
              {pos + a - 1} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hk1, hk2⟩, hwk, hwk1⟩
              by_contra hne_k
              by_cases hk_lt : k < pos + a - 1
              · have hwt := hw_odd_run (k + 1 - pos) (by omega)
                rw [show pos + (k + 1 - pos) = k + 1 by omega] at hwt
                simp [hwt] at hwk1
              · have hj : k - (pos + a) < b := by omega
                have hwf := hw_even_run (k - (pos + a)) hj
                rw [show pos + a + (k - (pos + a)) = k by omega] at hwf
                simp [hwk] at hwf
            · intro hkeq
              subst hkeq
              refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
              · have hwt := hw_odd_run (a - 1) (by omega)
                rwa [show pos + (a - 1) = pos + a - 1 by omega] at hwt
              · have hwf := hw_even_run 0 hb_pos
                simpa [show pos + a - 1 + 1 = pos + a + 0 by omega] using hwf
          rw [hset, Finset.card_singleton]
        refine ⟨(pos, a, b) :: L_tail, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact ⟨ha_pos, hb_pos, hall_odd, hall_even, h_cyc_eq⟩
          · exact h_tail_props q hq
        · simp only [List.map_cons, List.sum_cons, h_tail_sum]
          omega
        · rw [hIco_split, Finset.filter_union, Finset.card_union_of_disjoint
            (hIco_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
            h_blk_odd, ← h_tail_odd]
          simp [List.map_cons, List.sum_cons]
        · rw [hIco_split, Finset.filter_union, Finset.card_union_of_disjoint
            (hIco_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
            h_blk_desc, ← h_tail_desc]
          simp [Nat.add_comm]
        · intro i hi
          cases i with
          | zero =>
            simp only [List.length_cons, List.getElem_cons_zero] at hi ⊢
            split_ifs with hnext
            · have h_lne : L_tail ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
              have hh := h_tail_head h_lne
              have h0_eq : L_tail[0]'(by omega) = L_tail.head h_lne := List.getElem_zero _
              simp [h0_eq, hh]
            · have h_len0 : L_tail.length = 0 := by omega
              have h_nil : L_tail = [] := List.eq_nil_of_length_eq_zero h_len0
              have : pos + a + b = S := by
                by_contra h_lt_S
                exact h_tail_ne (by omega) h_nil
              exact this
          | succ i' =>
            simp only [List.length_cons, List.getElem_cons_succ, Nat.add_lt_add_iff_right] at hi ⊢
            exact h_tail_adj i' (by omega)
        · intro _; rfl
  obtain ⟨L, hL_ne_imp, hL_props, hL_sum, hL_odd, hL_desc, hL_adj, hL_head⟩ :=
    h_parse S 0 (by omega) (fun _ => hw0) (by omega)
  have hL_ne : L ≠ [] := hL_ne_imp hS1
  let cs : List (ℕ × ℕ) := L.map (fun p => (p.2.1, p.2.2))
  have hcs_ne : cs ≠ [] := by simp [cs, hL_ne]
  have hcs_len : cs.length = L.length := by simp [cs]
  have hcs_steps : CollatzLean.totalStepsCircuits cs = S := by
    have hmap : cs.map (fun p => p.1 + p.2) = L.map (fun p => p.2.1 + p.2.2) := by
      simp [cs]
    rw [totalStepsCircuits_eq_sum_map, hmap, hL_sum, Nat.sub_zero]
  have hcs_odd_sum : CollatzLean.totalOddCircuits cs =
      ((Finset.Ico 0 S).filter (fun k => w k = true)).card := by
    have hmap : cs.map Prod.fst = L.map (fun p => p.2.1) := by simp [cs]
    rw [totalOddCircuits_eq_sum_map, hmap, hL_odd]
  have h_bij := iter_bijective_on_cycle hC hx₀
  have h_odd_card : ((Finset.Ico 0 S).filter (fun k => w k = true)).card = (oddPart C).card := by
    rw [Nat.Ico_zero_eq_range]
    refine Finset.card_bij (fun k _ => intShortcut^[k] x₀) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hmemC : intShortcut^[k] x₀ ∈ C := intShortcut_iter_mem hC.closed hx₀ k
      have hodd_k : (intShortcut^[k] x₀) % 2 ≠ 0 := by
        have hwk : x k % 2 = 1 := by simpa [w] using hk.2
        have hz := hx_cast k
        omega
      exact Finset.mem_filter.mpr ⟨hmemC, hodd_k⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      have hinj := h_bij.injective (a₁ := (⟨k₁, hk₁.1⟩ : Fin S)) (a₂ := (⟨k₂, hk₂.1⟩ : Fin S))
        (Subtype.ext heq)
      exact Fin.val_eq_of_eq hinj
    · intro y hy
      obtain ⟨hyC, hyodd⟩ := Finset.mem_filter.mp hy
      obtain ⟨⟨k, hkS⟩, hkeq⟩ := h_bij.surjective ⟨y, hyC⟩
      have hkeq' : intShortcut^[k] x₀ = y := congrArg Subtype.val hkeq
      have hwk : w k = true := by
        dsimp [w]
        have hz := hx_cast k
        exact decide_eq_true (by omega)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkS, hwk⟩, hkeq'⟩
  have h_desc_card : L.length = (descentPart C).card := by
    rw [hL_desc, Nat.Ico_zero_eq_range]
    refine Finset.card_bij (fun k _ => intShortcut^[k] x₀) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hmemC : intShortcut^[k] x₀ ∈ C := intShortcut_iter_mem hC.closed hx₀ k
      have hodd_k : (intShortcut^[k] x₀) % 2 ≠ 0 := by
        have hwk : x k % 2 = 1 := by simpa [w] using hk.2.1
        have hz := hx_cast k
        omega
      have hev_k : (intShortcut (intShortcut^[k] x₀)) % 2 = 0 := by
        have hw_next : w (k + 1) = false := hk.2.2
        have hx_ev : x (k + 1) % 2 = 0 := by
          have hne1 : ¬ (x (k + 1) % 2 = 1) := by simpa [w] using hw_next
          omega
        have hz := hx_cast (k + 1)
        rw [Function.iterate_succ_apply'] at hz
        omega
      exact mem_descentPart_iff.mpr ⟨Finset.mem_filter.mpr ⟨hmemC, hodd_k⟩, hev_k⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      have hinj := h_bij.injective (a₁ := (⟨k₁, hk₁.1⟩ : Fin S)) (a₂ := (⟨k₂, hk₂.1⟩ : Fin S))
        (Subtype.ext heq)
      exact Fin.val_eq_of_eq hinj
    · intro y hy
      obtain ⟨hyodd, hyev⟩ := mem_descentPart_iff.mp hy
      obtain ⟨hyC, hy_odd_mod⟩ := Finset.mem_filter.mp hyodd
      obtain ⟨⟨k, hkS⟩, hkeq⟩ := h_bij.surjective ⟨y, hyC⟩
      have hkeq' : intShortcut^[k] x₀ = y := congrArg Subtype.val hkeq
      have hwk1 : w k = true := by
        dsimp [w]
        have hz := hx_cast k
        exact decide_eq_true (by omega)
      have hwk2 : w (k + 1) = false := by
        dsimp [w]
        have hz := hx_cast (k + 1)
        rw [Function.iterate_succ_apply', hkeq'] at hz
        exact decide_eq_false (by omega)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkS, hwk1, hwk2⟩, hkeq'⟩
  have h_valid_sub : ∀ d : ℕ, d ≤ L.length →
      let sub := (L.drop (L.length - d)).map (fun p => (p.2.1, p.2.2))
      CollatzLean.ValidCircuits sub (x (if hlt : L.length - d < L.length then (L[L.length - d]).1 else S)) ∧
      CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits sub)
        (x (if hlt : L.length - d < L.length then (L[L.length - d]).1 else S)) = x S := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero, List.drop_length, List.map_nil, lt_self_iff_false, ↓reduceDIte]
      exact ⟨trivial, rfl⟩
    | succ d ihd =>
      have hd_le : d ≤ L.length := by omega
      obtain ⟨hv_tail, hcyc_tail⟩ := ihd hd_le
      set i := L.length - (d + 1)
      have hi_lt : i < L.length := by omega
      have hdrop_eq : L.drop i = L[i] :: L.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hi_lt]
      have hi1_eq : L.length - d = i + 1 := by omega
      obtain ⟨ha, hb, hall_o, hall_e, hstep_ab⟩ := hL_props L[i] (List.getElem_mem hi_lt)
      have hadj := hL_adj i hi_lt
      change L[i].1 + L[i].2.1 + L[i].2.2 =
        if hnext : i + 1 < L.length then L[i + 1].1 else S at hadj
      dsimp only
      simp only [hi_lt, ↓reduceDIte]
      rw [hdrop_eq, List.map_cons]
      have h_next_idx :
          x (L[i].1 + L[i].2.1 + L[i].2.2) =
            x (if hlt : L.length - d < L.length then L[L.length - d].1 else S) := by
        rw [hadj]
        simp only [hi1_eq]
      refine ⟨?_, ?_⟩
      · refine ⟨ha, hb, hall_o, hall_e, ?_⟩
        rw [hstep_ab, h_next_idx]
        simpa [hi1_eq] using hv_tail
      · change CollatzLean.iterShortcut (L[i].2.1 + L[i].2.2 +
            CollatzLean.totalStepsCircuits ((L.drop (i + 1)).map (fun p => (p.2.1, p.2.2))))
            (x L[i].1) = x S
        rw [CollatzLean.iterShortcut_add, hstep_ab, h_next_idx]
        simpa [hi1_eq] using hcyc_tail
  have hv_all := h_valid_sub L.length (le_refl _)
  simp only [Nat.sub_self, List.drop_zero] at hv_all
  have hL_pos : 0 < L.length := List.length_pos_iff_ne_nil.mpr hL_ne
  simp only [hL_pos, ↓reduceDIte] at hv_all
  have h0_eq : L[0]'hL_pos = L.head hL_ne := List.getElem_zero _
  have hstart0 : (L[0]'hL_pos).1 = 0 := by
    rw [h0_eq]; exact hL_head hL_ne
  rw [hstart0] at hv_all
  have hx0_n0 : x 0 = n₀ := rfl
  rw [hx0_n0] at hv_all
  have hxS_n0 : x S = n₀ := by
    rw [← hx0_n0]
    simpa [Nat.zero_add] using hx_per 0
  rw [hxS_n0] at hv_all
  refine ⟨n₀, cs, by rwa [hn₀_cast], hn₀_pos, fun y hy => ?_, hcs_ne, hv_all.1, hcs_steps,
    hcs_odd_sum.trans h_odd_card, hcs_len.trans h_desc_card, hv_all.2⟩
  simpa [n₀] using hmin y hy

/-! ## 3. Positive Cycle Exclusions (`δ(C) ≤ 34` & Unconditional All-`m` `δ(C) ≤ (6/5) log |Γ|`) -/

/-- **Unconditional Positive Brox–Steiner Bound (`δ(C) ≤ 34`):**
every positive `ℤ`-cycle with at most `34` descending elements is `{1, 2}`. -/
theorem no_nontrivial_positive_cycle_descents_le_34 {C : Finset ℤ} (hC : IsIntShortcutCycle C)
    (hpos : ∀ x ∈ C, 0 < x) (hdesc : (descentPart C).card ≤ 34) :
    C = ({1, 2} : Finset ℤ) := by
  obtain ⟨n₀, cs, hn₀_odd, hn₀_pos, _, hcs_ne, hv, _, _, hlen, hcyc⟩ :=
    positive_cycle_descents_eq_circuits hC hpos
  have hclen : cs.length ≤ 34 := by omega
  have h124 := no_nontrivial_cycles_le_thirty_four_circuits cs n₀ hcs_ne hclen hn₀_pos hv hcyc
  have hn₀_1 : (n₀ : ℤ) % 2 ≠ 0 := (Finset.mem_filter.mp hn₀_odd).2
  have hn₀_eq1 : n₀ = 1 := by omega
  have h1mem : (1 : ℤ) ∈ C := by
    have hz : (n₀ : ℤ) ∈ oddPart C := hn₀_odd
    rw [hn₀_eq1] at hz
    exact oddPart_subset C hz
  exact positive_cycle_mem_one_eq_one_two hC h1mem

/-- **Conditional `2^68` companion (`δ(C) ≤ 92`):** -/
theorem sieve2_68_no_nontrivial_positive_cycle_descents_le_92
    (hfloor : CollatzLean.SieveFloor (2 ^ 68))
    {C : Finset ℤ} (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (hdesc : (descentPart C).card ≤ 92) :
    C = ({1, 2} : Finset ℤ) := by
  obtain ⟨n₀, cs, hn₀_odd, hn₀_pos, _, hcs_ne, hv, _, _, hlen, hcyc⟩ :=
    positive_cycle_descents_eq_circuits hC hpos
  have hclen : cs.length ≤ 92 := by omega
  have h124 := sieve2_68_no_nontrivial_cycles_le_92 hfloor cs n₀ hcs_ne hclen hn₀_pos hv hcyc
  have hn₀_1 : (n₀ : ℤ) % 2 ≠ 0 := (Finset.mem_filter.mp hn₀_odd).2
  have hn₀_eq1 : n₀ = 1 := by omega
  have hz : (n₀ : ℤ) ∈ oddPart C := hn₀_odd
  rw [hn₀_eq1] at hz
  exact positive_cycle_mem_one_eq_one_two hC (oddPart_subset C hz)

/-- **Conditional `2^71` companion (`δ(C) ≤ 95`):** -/
theorem sieve2_71_no_nontrivial_positive_cycle_descents_le_95
    (hfloor : CollatzLean.SieveFloor (2 ^ 71))
    {C : Finset ℤ} (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (hdesc : (descentPart C).card ≤ 95) :
    C = ({1, 2} : Finset ℤ) := by
  obtain ⟨n₀, cs, hn₀_odd, hn₀_pos, _, hcs_ne, hv, _, _, hlen, hcyc⟩ :=
    positive_cycle_descents_eq_circuits hC hpos
  have hclen : cs.length ≤ 95 := by omega
  have h124 := sieve2_71_no_nontrivial_cycles_le_95 hfloor cs n₀ hcs_ne hclen hn₀_pos hv hcyc
  have hn₀_1 : (n₀ : ℤ) % 2 ≠ 0 := (Finset.mem_filter.mp hn₀_odd).2
  have hn₀_eq1 : n₀ = 1 := by omega
  have hz : (n₀ : ℤ) ∈ oddPart C := hn₀_odd
  rw [hn₀_eq1] at hz
  exact positive_cycle_mem_one_eq_one_two hC (oddPart_subset C hz)

private lemma log_theta_lt_half :
    Real.log (Real.log 3 / Real.log 2) < (1 / 2 : ℝ) := by
  have h3_5 : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8 := by norm_num
  have hlog : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) := Real.log_lt_log (by positivity) h3_5
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hθ_lt : Real.log 3 / Real.log 2 < (8 / 5 : ℝ) := by
    rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
    linarith
  have hexp1_gt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h85_sq : ((8 / 5 : ℝ) ^ 2) < Real.exp 1 := by linarith
  have h1 : Real.log (Real.log 3 / Real.log 2) < Real.log (8 / 5 : ℝ) :=
    Real.log_lt_log (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))) hθ_lt
  have h2 : (2 : ℝ) * Real.log (8 / 5 : ℝ) < 1 := by
    rw [show (2 : ℝ) * Real.log (8 / 5 : ℝ) = Real.log ((8 / 5 : ℝ) ^ 2) by
      rw [Real.log_pow]; norm_num]
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    exact h85_sq
  linarith

set_option exponentiation.threshold 500 in
/-- **All-`m` Unconditional Positive Logarithmic-Descent Exclusion:**
Every positive `ℤ`-cycle `C` satisfying
`(descentPart C).card ≤ (6 / 5) * Real.log (oddPart C).card` is `{1, 2}`
(unconditional via `m ≤ 34` + `κ = 14` two-logarithm measure). -/
theorem no_nontrivial_positive_cycle_descents_le_six_fifths_log {C : Finset ℤ}
    (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (hdesc : ((descentPart C).card : ℝ) ≤ (6 / 5 : ℝ) * Real.log ((oddPart C).card : ℝ)) :
    C = ({1, 2} : Finset ℤ) := by
  by_contra hne12
  have h35 : 35 ≤ (descentPart C).card := by
    by_contra hle34
    exact hne12 (no_nontrivial_positive_cycle_descents_le_34 hC hpos (by omega))
  set δ : ℕ := (descentPart C).card
  set K : ℕ := (oddPart C).card
  have hK1 : 1 ≤ K := Finset.card_pos.mpr (oddPart_nonempty hC)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hlogK_gt28 : (28 : ℝ) < Real.log (K : ℝ) := by
    have hδ35 : (35 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast h35
    linarith
  have hlog2_40 : Real.log ((2 ^ 40 : ℕ) : ℝ) < (28 : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    have hlog2 := Real.log_two_lt_d9
    linarith
  have hK40_real : ((2 ^ 40 : ℕ) : ℝ) < (K : ℝ) := by
    by_contra hle
    have hle' : (K : ℝ) ≤ ((2 ^ 40 : ℕ) : ℝ) := le_of_not_gt hle
    have hlog_le := Real.log_le_log hK_pos hle'
    linarith
  have hK40 : 2 ^ 40 ≤ K := by
    have hlt := (Nat.cast_lt (α := ℝ)).mp hK40_real
    omega
  have hne_neg1 : C ≠ {-1} := by
    intro heq
    have hneg : (-1 : ℤ) ∈ C := by rw [heq]; decide
    have := hpos (-1) hneg
    omega
  obtain ⟨x₀, hx₀odd, hmin⟩ := exists_min_abs_mem_oddPart hC
  have hx₀ : x₀ ∈ C := oddPart_subset C hx₀odd
  have hkappa := min_abs_add_one_le_kappa14 hC hne_neg1 hx₀ hmin
  obtain ⟨hd1, hcirc⟩ := descent_circuit_bound hC hne_neg1 hx₀ hmin
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_gt1 : 1 < θ := by
    dsimp [θ]
    rw [one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hθ_pow : θ ^ (δ - 1) ≤ (K : ℝ) ^ (3 / 5 : ℝ) := by
    have hle1 : θ ^ (δ - 1) ≤ θ ^ δ := pow_le_pow_right₀ hθ_gt1.le (Nat.sub_le δ 1)
    rw [← Real.rpow_natCast θ δ] at hle1
    have h2 : θ ^ (δ : ℝ) ≤ θ ^ ((6 / 5 : ℝ) * Real.log (K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hθ_gt1.le hdesc
    have h3 : θ ^ ((6 / 5 : ℝ) * Real.log (K : ℝ)) = (K : ℝ) ^ ((6 / 5 : ℝ) * Real.log θ) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hK_pos]
      congr 1; ring
    have h4 : (K : ℝ) ^ ((6 / 5 : ℝ) * Real.log θ) ≤ (K : ℝ) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith [log_theta_lt_half])
    exact le_trans hle1 (le_trans h2 (le_trans (le_of_eq h3) h4))
  set u : ℝ := (K : ℝ) ^ (1 / 10 : ℝ)
  have hu_ge16 : (16 : ℝ) ≤ u := by
    have h1 : (16 : ℝ) ^ (10 : ℕ) ≤ (K : ℝ) := by
      have hnat : (16 : ℕ) ^ 10 ≤ K := by
        simpa [show (16 : ℕ) ^ 10 = 2 ^ 40 by decide] using hK40
      exact_mod_cast hnat
    have h2 := Real.rpow_le_rpow (pow_pos (by norm_num) 10).le h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast (16 : ℝ) 10, ← Real.rpow_mul (by norm_num)] at h2
    have hexp : ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h2
    exact h2
  have hu_pos : 0 < u := by linarith
  have hlogK_le_u : Real.log (K : ℝ) ≤ 10 * u / 16 + 18 := by
    have hlog16 : Real.log ((2 ^ 40 : ℕ) : ℝ) = 10 * Real.log (16 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
        show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have hlog_u : Real.log u = (1 / 10 : ℝ) * Real.log (K : ℝ) := by
      dsimp [u]
      rw [Real.log_rpow hK_pos]
    have hdiv_log : Real.log (u / 16) ≤ u / 16 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hu_pos.ne' (by norm_num)] at hdiv_log
    have h10_16 : Real.log (16 : ℝ) < (28 / 10 : ℝ) := by linarith [hlog2_40, hlog16]
    linarith
  have hlogK_le_2u : Real.log (K : ℝ) ≤ (2 : ℝ) * u := by linarith
  have hδ_le_u : (δ : ℝ) ≤ (24 / 10 : ℝ) * u := by linarith
  have hlogM_le_u : Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤ (40 : ℝ) * u := by
    have hpos1 : (0 : ℝ) < ((x₀.natAbs + 1 : ℕ) : ℝ) := by positivity
    have hle1 : ((x₀.natAbs + 1 : ℕ) : ℝ) ≤ ((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15 := by
      exact_mod_cast hkappa
    have h1 : Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤
        Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
      calc Real.log ((x₀.natAbs + 1 : ℕ) : ℝ)
          ≤ Real.log (((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15) := Real.log_le_log hpos1 hle1
        _ = Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
    have hlog10 : Real.log (10 : ℝ) < (24 / 10 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp1 : (163 / 60 : ℝ) < Real.exp 1 := by
        have h := Real.exp_one_gt_d9; linarith
      have hpow := pow_lt_pow_left₀ hexp1 (by positivity) (by decide : 12 ≠ 0)
      rw [← Real.exp_nat_mul] at hpow
      have h10 : ((10 : ℝ) ^ 5) < (163 / 60 : ℝ) ^ 12 := by norm_num
      have h12 : (10 : ℝ) ^ 5 < (Real.exp (24 / 10 : ℝ)) ^ 5 := by
        rw [← Real.exp_nat_mul]
        simpa [show (5 : ℝ) * (24 / 10) = 12 by norm_num] using lt_trans h10 hpow
      exact lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le h12
    have h10_61 : Real.log ((10 ^ 61 : ℕ) : ℝ) ≤ 147 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      push_cast; linarith
    linarith
  have h_log2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hLHS : (K : ℝ) * (69 / 100 : ℝ) < (K : ℝ) * Real.log 2 :=
    mul_lt_mul_of_pos_left h_log2_gt hK_pos
  have hRHS : (δ : ℝ) * θ ^ (δ - 1) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤
      ((24 / 10 : ℝ) * u) * (K : ℝ) ^ (3 / 5 : ℝ) * ((40 : ℝ) * u) := by
    have hθ_nn : 0 ≤ θ ^ (δ - 1) := pow_nonneg (by linarith) _
    have h35_nn : 0 ≤ (K : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_nonneg hK_pos.le _
    have hu_fac1 : 0 ≤ (24 / 10 : ℝ) * u := by linarith
    refine mul_le_mul (mul_le_mul hδ_le_u hθ_pow hθ_nn hu_fac1) hlogM_le_u
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x₀.natAbs + 1)))
      (mul_nonneg hu_fac1 h35_nn)
  have hRHS_eq : ((24 / 10 : ℝ) * u) * (K : ℝ) ^ (3 / 5 : ℝ) * ((40 : ℝ) * u) =
      (96 : ℝ) * ((K : ℝ) ^ (3 / 5 : ℝ) * u ^ 2) := by ring
  have hKu2 : (K : ℝ) ^ (3 / 5 : ℝ) * u ^ 2 = (K : ℝ) ^ (4 / 5 : ℝ) := by
    have hu2 : u ^ 2 = (K : ℝ) ^ (1 / 5 : ℝ) := by
      dsimp [u]
      rw [← Real.rpow_natCast ((K : ℝ) ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hK_pos.le]
      norm_num
    rw [hu2, ← Real.rpow_add hK_pos]
    norm_num
  have hK45_le : (256 : ℝ) * (K : ℝ) ^ (4 / 5 : ℝ) ≤ (K : ℝ) := by
    have h256 : (256 : ℝ) ≤ u ^ 2 := by nlinarith [hu_ge16]
    have hu4 : (K : ℝ) = (K : ℝ) ^ (4 / 5 : ℝ) * u ^ 2 := by
      have hu2 : u ^ 2 = (K : ℝ) ^ (1 / 5 : ℝ) := by
        dsimp [u]
        rw [← Real.rpow_natCast ((K : ℝ) ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hK_pos.le]
        norm_num
      rw [hu2, ← Real.rpow_add hK_pos]
      norm_num
    calc (256 : ℝ) * (K : ℝ) ^ (4 / 5 : ℝ)
        ≤ u ^ 2 * (K : ℝ) ^ (4 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right h256 (Real.rpow_nonneg hK_pos.le _)
      _ = (K : ℝ) ^ (4 / 5 : ℝ) * u ^ 2 := mul_comm _ _
      _ = (K : ℝ) := hu4.symm
  have h96_lt : (96 : ℝ) * (K : ℝ) ^ (4 / 5 : ℝ) ≤ (69 / 100 : ℝ) * (K : ℝ) := by
    have h1 : (96 : ℝ) * (K : ℝ) ^ (4 / 5 : ℝ) ≤
        (69 / 100 : ℝ) * ((256 : ℝ) * (K : ℝ) ^ (4 / 5 : ℝ)) := by
      have hnn := Real.rpow_nonneg hK_pos.le (4 / 5 : ℝ)
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hK45_le (by norm_num : (0 : ℝ) ≤ 69 / 100)]
  rw [hRHS_eq, hKu2] at hRHS
  linarith [hcirc]

/-! ## 4. Foil #1 Contrast (`-17` Negative Cycle) & Non-Vacuity Witnesses -/

/-- Exact negative integer cycle generated by `-17` under `intShortcut` (`3y - 1` at `17`). -/
def negativeCycle17 : Finset ℤ :=
  {-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34}

theorem negative_cycle_17 : IsIntShortcutCycle negativeCycle17 where
  nonempty := ⟨-17, by decide⟩
  zero_not_mem := by decide
  closed := by
    intro x hx
    simp only [negativeCycle17, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  transitive := by
    intro x hx y hy
    have hk : ∀ z ∈ negativeCycle17, ∃ a < negativeCycle17.card, intShortcut^[a] (-17) = z := by
      intro z hz
      simp only [negativeCycle17, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
      · exact ⟨4, by decide, by decide⟩
      · exact ⟨5, by decide, by decide⟩
      · exact ⟨6, by decide, by decide⟩
      · exact ⟨7, by decide, by decide⟩
      · exact ⟨8, by decide, by decide⟩
      · exact ⟨9, by decide, by decide⟩
      · exact ⟨10, by decide, by decide⟩
    have hfix11 : intShortcut^[11] x = x := by
      simp only [negativeCycle17, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hx_loop : ∃ a < 11, intShortcut^[a] x = (-17 : ℤ) := by
      simp only [negativeCycle17, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨10, by decide, by decide⟩
      · exact ⟨9, by decide, by decide⟩
      · exact ⟨8, by decide, by decide⟩
      · exact ⟨7, by decide, by decide⟩
      · exact ⟨6, by decide, by decide⟩
      · exact ⟨5, by decide, by decide⟩
      · exact ⟨4, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
    obtain ⟨a, ha, ha_eq⟩ := hx_loop
    obtain ⟨b, hb, hb_eq⟩ := hk y hy
    by_cases hlt : a + b < 11
    · refine ⟨a + b, by simpa [show negativeCycle17.card = 11 by decide] using hlt, ?_⟩
      rw [Nat.add_comm a b, Function.iterate_add_apply, ha_eq, hb_eq]
    · refine ⟨a + b - 11, by
          have hc11 : negativeCycle17.card = 11 := by decide
          omega, ?_⟩
      have h_id : intShortcut^[a + b - 11] x = intShortcut^[11 + (a + b - 11)] x := by
        rw [Nat.add_comm 11 (a + b - 11), Function.iterate_add_apply, hfix11]
      rw [h_id, show 11 + (a + b - 11) = b + a by omega, Function.iterate_add_apply, ha_eq, hb_eq]

/-- **Foil #1 (`3n - 1`) Separation for `no_nontrivial_positive_cycle_descents_le_six_fifths_log`:**
`negativeCycle17` has `7` odd elements and only `2 ≤ (6 / 5) * log 7` descents, yet `negativeCycle17 ≠ {1, 2}`! -/
theorem negative_cycle_17_satisfies_six_fifths_log :
    (oddPart negativeCycle17).card = 7 ∧
    (descentPart negativeCycle17).card = 2 ∧
    ((descentPart negativeCycle17).card : ℝ) ≤
      (6 / 5 : ℝ) * Real.log ((oddPart negativeCycle17).card : ℝ) ∧
    negativeCycle17 ≠ ({1, 2} : Finset ℤ) := by
  have ho : (oddPart negativeCycle17).card = 7 := by decide
  have hd : (descentPart negativeCycle17).card = 2 := by decide
  have hne : negativeCycle17 ≠ ({1, 2} : Finset ℤ) := by decide
  refine ⟨ho, hd, ?_, hne⟩
  rw [ho, hd]
  push_cast
  have hexp5 : Real.exp 5 < (7 : ℝ) ^ 3 := by
    have hexp1 : Real.exp 1 < (11 / 4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide : 5 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    have hnum : (11 / 4 : ℝ) ^ 5 < (7 : ℝ) ^ 3 := by norm_num
    simpa using lt_trans hpow hnum
  have h5 : (5 : ℝ) < 3 * Real.log 7 := by
    rw [show (3 : ℝ) * Real.log 7 = ((3 : ℕ) : ℝ) * Real.log 7 by norm_num, ← Real.log_pow]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp5
  linarith

/-- Non-vacuity above `2 ^ 27`: `positive_cycle_1_2` satisfies every hypothesis of
`no_nontrivial_positive_cycle_descents_le_34` (`δ = 1 ≤ 34`), while `negative_cycle_17` breaks
`no_nontrivial_positive_cycle_descents_le_six_fifths_log` on `3n - 1`. -/
example : 134217728 = 2 ^ 27 ∧ 2 ^ 27 < 2 ^ 28 ∧
    (∀ x ∈ ({1, 2} : Finset ℤ), 0 < x) ∧
    (descentPart ({1, 2} : Finset ℤ)).card ≤ 34 ∧
    ((descentPart negativeCycle17).card : ℝ) ≤
      (6 / 5 : ℝ) * Real.log ((oddPart negativeCycle17).card : ℝ) := by
  refine ⟨rfl, by decide, fun x hx => by
    rcases (by simpa using hx : x = 1 ∨ x = 2) with rfl | rfl <;> omega, by decide,
    negative_cycle_17_satisfies_six_fifths_log.2.2.1⟩

end CollatzAnalytic.PositiveBroxSteinerClosure
