/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TightConstantCompanions

/-!
# Clean-Room Brox (2000) Few-Descents Cycle Finiteness with `κ = 14` (`BroxFewDescentsCycles`)

Formalizes T. Brox, *"Collatz cycles with few descents"* (`[brox2000]`), across all nonzero
integer cycles of the compressed shortcut map `intShortcut : ℤ → ℤ` (covering both positive
`3x + 1` cycles and negative `3x + 1 ↔ 3y - 1` cycles), strengthened with our unconditional
`κ = 14` Padé two-logarithm linear form (`linear_form_kappa14_tight_small` from
`TwoLogMeasureSharp.lean`).

Clean-room Apache-2.0 Lean 4 (`v4.36.0`) formalization written independently against
`CollatzLean`. Dual attribution (`references.md`): primary mathematical theorem due to T. Brox
(`[brox2000]`), with prior Lean 4 mechanization of Brox's theorem documented by É. Merle
(`[merle-ootf2026]`).

## Main Results
1. **`intShortcut_cycle_card_le_two_mul_odd` (Brox Lemma 2.2(a)):**
   `C.card ≤ 2 * (oddPart C).card` for every `IsIntShortcutCycle C`.
2. **`finite_intShortcut_cycles_odd_le` (Brox Lemma 2.2(b)):**
   For every `N : ℕ`, `{C : Finset ℤ | IsIntShortcutCycle C ∧ (oddPart C).card ≤ N}.Finite`,
   via the height bound `x₀.natAbs ≤ (oddPart C).card * 4 ^ ((oddPart C).card - 1)`.
3. **`brox_odd_card_lt_of_descents_lt_two_log` & `brox_finite_cycles_descents_lt_two_log`
   (Brox Theorem 1.1, sharpened to `< 2 ^ 300` via `κ = 14`):**
   Every `ℤ`-cycle satisfying `(descentPart C).card < 2 * Real.log (oddPart C).card` has
   `(oddPart C).card < 2 ^ 300`; hence only finitely many such `ℤ`-cycles exist.
4. **`brox_finite_cycles_descents_le` (Brox Corollary 1.2):**
   For every `ν : ℕ`, only finitely many `ℤ`-cycles have at most `ν` descents.
5. **Adversarial Contrast Foils:**
   Concrete `ℤ`-cycles `{1, 2}`, `{-1}`, `{-5, -7, -10}`, the infinite rational `ℚ`
   1-descent family (`halbeisen-hungerbuhler1997` / `ℤ[1/6]` foil), and the `5n + 1` slope break
   (`2 * log(log 5 / log 2) > 1`).
-/

namespace CollatzAnalytic.BroxFewDescentsCycles

open scoped BigOperators
open Real

/-! ## 1. The Integer Compressed Shortcut Map `intShortcut` -/

/-- Compressed `3x + 1` shortcut map on `ℤ`. -/
def intShortcut (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

@[simp]
lemma intShortcut_zero : intShortcut 0 = 0 := by
  simp [intShortcut]

@[simp]
lemma intShortcut_neg_one : intShortcut (-1) = -1 := by
  decide

lemma intShortcut_even {x : ℤ} (hx : x % 2 = 0) : intShortcut x = x / 2 := by
  simp [intShortcut, hx]

lemma intShortcut_odd {x : ℤ} (hx : x % 2 ≠ 0) : intShortcut x = (3 * x + 1) / 2 := by
  simp [intShortcut, hx]

lemma two_mul_intShortcut_even {x : ℤ} (hx : x % 2 = 0) : 2 * intShortcut x = x := by
  rw [intShortcut_even hx]
  omega

lemma two_mul_intShortcut_odd {x : ℤ} (hx : x % 2 ≠ 0) : 2 * intShortcut x = 3 * x + 1 := by
  rw [intShortcut_odd hx]
  omega

/-- Bridge from `CollatzLean.shortcutStep : ℕ → ℕ` to `intShortcut : ℤ → ℤ`. -/
theorem intShortcut_natCast (n : ℕ) :
    intShortcut (n : ℤ) = (CollatzLean.shortcutStep n : ℤ) := by
  unfold intShortcut CollatzLean.shortcutStep
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    simp only [hz, ↓reduceIte, h]
    omega
  · have hz : (n : ℤ) % 2 ≠ 0 := by omega
    simp only [hz, ↓reduceIte, h]
    omega

/-- Negative odd conjugation: `3(-y) + 1 = -(3y - 1)`. -/
theorem intShortcut_neg_nat {y : ℕ} (hy : y % 2 = 1) :
    intShortcut (-(y : ℤ)) = -(((3 * y - 1) / 2 : ℕ) : ℤ) := by
  have hz : (-(y : ℤ)) % 2 ≠ 0 := by omega
  rw [intShortcut_odd hz]
  have h1 : 1 ≤ 3 * y := by omega
  omega

theorem intShortcut_pos {x : ℤ} (hx : 0 < x) : 0 < intShortcut x := by
  unfold intShortcut
  split_ifs with h <;> omega

theorem intShortcut_neg {x : ℤ} (hx : x < 0) : intShortcut x < 0 := by
  unfold intShortcut
  split_ifs with h <;> omega

lemma intShortcut_iter_pos {x : ℤ} (hx : 0 < x) (k : ℕ) : 0 < intShortcut^[k] x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (intShortcut_pos hx)

lemma intShortcut_iter_neg {x : ℤ} (hx : x < 0) (k : ℕ) : intShortcut^[k] x < 0 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (intShortcut_neg hx)

lemma intShortcut_iter_mem {C : Finset ℤ} (hclosed : ∀ x ∈ C, intShortcut x ∈ C)
    {x : ℤ} (hx : x ∈ C) (k : ℕ) : intShortcut^[k] x ∈ C := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hclosed x hx)

/-! ## 2. Cycles, Odd Elements, Descents, and Permutation Structure -/

/-- A nonempty finite set `C ⊆ ℤ \ {0}` forming a single transitive orbit under `intShortcut`. -/
structure IsIntShortcutCycle (C : Finset ℤ) : Prop where
  nonempty : C.Nonempty
  zero_not_mem : (0 : ℤ) ∉ C
  closed : ∀ x ∈ C, intShortcut x ∈ C
  transitive : ∀ x ∈ C, ∀ y ∈ C, ∃ k < C.card, intShortcut^[k] x = y

/-- Odd elements `Γ(C)` of a `ℤ`-cycle `C`. -/
def oddPart (C : Finset ℤ) : Finset ℤ :=
  C.filter (fun x => x % 2 ≠ 0)

/-- Descending odd elements `x ∈ Γ(C)` (`4 ∣ 3x + 1`, equivalently `intShortcut x` is even). -/
def descentPart (C : Finset ℤ) : Finset ℤ :=
  (oddPart C).filter (fun x => (4 : ℤ) ∣ (3 * x + 1))

lemma descentPart_subset_oddPart (C : Finset ℤ) : descentPart C ⊆ oddPart C :=
  Finset.filter_subset _ _

lemma oddPart_subset (C : Finset ℤ) : oddPart C ⊆ C :=
  Finset.filter_subset _ _

lemma mem_descentPart_iff {C : Finset ℤ} {x : ℤ} :
    x ∈ descentPart C ↔ x ∈ oddPart C ∧ intShortcut x % 2 = 0 := by
  simp only [descentPart, Finset.mem_filter, oddPart]
  constructor
  · rintro ⟨⟨hxC, hxodd⟩, hdvd⟩
    refine ⟨⟨hxC, hxodd⟩, ?_⟩
    rw [intShortcut_odd hxodd]
    rcases hdvd with ⟨t, ht⟩
    omega
  · rintro ⟨⟨hxC, hxodd⟩, hev⟩
    refine ⟨⟨hxC, hxodd⟩, ?_⟩
    have h2 : 2 * intShortcut x = 3 * x + 1 := two_mul_intShortcut_odd hxodd
    refine ⟨intShortcut x / 2, ?_⟩
    omega

/-- Every `IsIntShortcutCycle C` is uniformly positive or uniformly negative. -/
theorem cycle_uniform_sign {C : Finset ℤ} (hC : IsIntShortcutCycle C) :
    (∀ x ∈ C, 0 < x) ∨ (∀ x ∈ C, x < 0) := by
  obtain ⟨x₀, hx₀⟩ := hC.nonempty
  rcases lt_trichotomy x₀ 0 with hxneg | rfl | hxpos
  · right
    intro y hy
    obtain ⟨k, _, rfl⟩ := hC.transitive x₀ hx₀ y hy
    exact intShortcut_iter_neg hxneg k
  · exact absurd hx₀ hC.zero_not_mem
  · left
    intro y hy
    obtain ⟨k, _, rfl⟩ := hC.transitive x₀ hx₀ y hy
    exact intShortcut_iter_pos hxpos k

/-- Iteration from any `x ∈ C` maps `Fin C.card` bijectively onto `C`. -/
lemma iter_bijective_on_cycle {C : Finset ℤ} (hC : IsIntShortcutCycle C) {x : ℤ} (hx : x ∈ C) :
    Function.Bijective (fun k : Fin C.card =>
      (⟨intShortcut^[k.val] x, intShortcut_iter_mem hC.closed hx k.val⟩ : C)) := by
  have hsurj : Function.Surjective (fun k : Fin C.card =>
      (⟨intShortcut^[k.val] x, intShortcut_iter_mem hC.closed hx k.val⟩ : C)) := by
    rintro ⟨y, hy⟩
    obtain ⟨k, hk, rfl⟩ := hC.transitive x hx y hy
    exact ⟨⟨k, hk⟩, rfl⟩
  have hcard : Fintype.card (Fin C.card) = Fintype.card C := by simp
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩

/-- Injectivity along `Fin C.card` yields exact period `C.card` from every `x ∈ C`. -/
theorem cycle_iter_card {C : Finset ℤ} (hC : IsIntShortcutCycle C) {x : ℤ} (hx : x ∈ C) :
    intShortcut^[C.card] x = x := by
  have hbij := iter_bijective_on_cycle hC hx
  have hcard : 1 ≤ C.card := Finset.card_pos.mpr hC.nonempty
  -- First show `intShortcut` is surjective (hence bijective) on `C`:
  have hstep_bij : Function.Bijective (fun u : C => (⟨intShortcut u.1, hC.closed u.1 u.2⟩ : C)) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, rfl⟩
    rintro ⟨y, hy⟩
    obtain ⟨k, _, hky⟩ := hC.transitive (intShortcut x) (hC.closed x hx) y hy
    cases k with
    | zero => exact ⟨⟨x, hx⟩, by simpa using hky⟩
    | succ k' =>
      refine ⟨⟨intShortcut^[k'] (intShortcut x),
        intShortcut_iter_mem hC.closed (hC.closed x hx) k'⟩, ?_⟩
      ext
      simpa [Function.iterate_succ_apply'] using hky
  -- Now `intShortcut^[C.card] x` cannot equal `intShortcut^[j] x` for `0 < j < C.card`
  -- by injectivity of `intShortcut` on `C`:
  have hmem : intShortcut^[C.card] x ∈ C := intShortcut_iter_mem hC.closed hx C.card
  obtain ⟨⟨j, hj⟩, hj_eq⟩ := hbij.surjective ⟨intShortcut^[C.card] x, hmem⟩
  have hjval : intShortcut^[j] x = intShortcut^[C.card] x := congrArg Subtype.val hj_eq
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact hjval.symm
  · exfalso
    have hinj : Function.Injective (fun u : C => (⟨intShortcut u.1, hC.closed u.1 u.2⟩ : C)) :=
      hstep_bij.injective
    have hm1 : intShortcut^[j - 1] x ∈ C := intShortcut_iter_mem hC.closed hx (j - 1)
    have hm2 : intShortcut^[C.card - 1] x ∈ C := intShortcut_iter_mem hC.closed hx (C.card - 1)
    let u₁ : C := ⟨intShortcut^[j - 1] x, hm1⟩
    let u₂ : C := ⟨intShortcut^[C.card - 1] x, hm2⟩
    have hnext : (⟨intShortcut u₁.1, hC.closed u₁.1 u₁.2⟩ : C) =
        ⟨intShortcut u₂.1, hC.closed u₂.1 u₂.2⟩ := by
      ext
      dsimp [u₁, u₂]
      calc intShortcut (intShortcut^[j - 1] x)
          = intShortcut^[j - 1 + 1] x := (Function.iterate_succ_apply' intShortcut (j - 1) x).symm
        _ = intShortcut^[j] x := by congr 1; omega
        _ = intShortcut^[C.card] x := hjval
        _ = intShortcut^[C.card - 1 + 1] x := by congr 1; omega
        _ = intShortcut (intShortcut^[C.card - 1] x) :=
            Function.iterate_succ_apply' intShortcut (C.card - 1) x
    have hprev : intShortcut^[j - 1] x = intShortcut^[C.card - 1] x :=
      congrArg Subtype.val (@hinj u₁ u₂ hnext)
    have hfin : (⟨j - 1, by omega⟩ : Fin C.card) = ⟨C.card - 1, by omega⟩ :=
      hbij.injective (Subtype.ext hprev)
    have : j - 1 = C.card - 1 := congrArg Fin.val hfin
    omega

theorem cycle_step_bijective {C : Finset ℤ} (hC : IsIntShortcutCycle C) :
    Function.Bijective (fun u : C => (⟨intShortcut u.1, hC.closed u.1 u.2⟩ : C)) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, rfl⟩
  rintro ⟨y, hy⟩
  have hm := cycle_iter_card hC hy
  have h1 : 1 ≤ C.card := Finset.card_pos.mpr hC.nonempty
  refine ⟨⟨intShortcut^[C.card - 1] y, intShortcut_iter_mem hC.closed hy (C.card - 1)⟩, ?_⟩
  ext
  calc intShortcut (intShortcut^[C.card - 1] y)
      = intShortcut^[C.card - 1 + 1] y :=
        (Function.iterate_succ_apply' intShortcut (C.card - 1) y).symm
    _ = intShortcut^[C.card] y := by congr 1; omega
    _ = y := hm

lemma cycle_iter_injective {C : Finset ℤ} (hC : IsIntShortcutCycle C) {x : ℤ} (hx : x ∈ C)
    {i j : ℕ} (hi : i < C.card) (hj : j < C.card)
    (heq : intShortcut^[i] x = intShortcut^[j] x) : i = j := by
  have hbij := iter_bijective_on_cycle hC hx
  have hfi : (⟨i, hi⟩ : Fin C.card) = ⟨j, hj⟩ := hbij.injective (Subtype.ext heq)
  exact congrArg Fin.val hfi

lemma cycle_iter_mod {C : Finset ℤ} (hC : IsIntShortcutCycle C) {x : ℤ} (hx : x ∈ C) (k : ℕ) :
    intShortcut^[k] x = intShortcut^[k % C.card] x := by
  have hc : 0 < C.card := Finset.card_pos.mpr hC.nonempty
  have hdiv : k = C.card * (k / C.card) + k % C.card := (Nat.div_add_mod k C.card).symm
  conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
  have hmul : ∀ m : ℕ, intShortcut^[C.card * m] x = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, cycle_iter_card hC hx]
      exact ih
  rw [hmul]

/-- Cycle product conservation: `2 ^ C.card * ∏ x ∈ oddPart C, x = ∏ x ∈ oddPart C, (3 * x + 1)`. -/
theorem cycle_prod_identity {C : Finset ℤ} (hC : IsIntShortcutCycle C) :
    (2 : ℤ) ^ C.card * ∏ x ∈ oddPart C, x = ∏ x ∈ oddPart C, (3 * x + 1) := by
  have hstep := cycle_step_bijective hC
  have hperm : ∏ x ∈ C, intShortcut x = ∏ x ∈ C, x := by
    refine Finset.prod_bij (fun x _ => intShortcut x)
      (fun x hx => hC.closed x hx)
      (fun x₁ hx₁ x₂ hx₂ heq =>
        congrArg Subtype.val (hstep.injective (a₁ := ⟨x₁, hx₁⟩) (a₂ := ⟨x₂, hx₂⟩) (Subtype.ext heq)))
      (fun y hy => by
        obtain ⟨⟨x, hx⟩, hxy⟩ := hstep.surjective ⟨y, hy⟩
        exact ⟨x, hx, congrArg Subtype.val hxy⟩)
      (fun _ _ => rfl)
  have hL : ∏ x ∈ C, (2 * intShortcut x) = (2 : ℤ) ^ C.card * ∏ x ∈ C, intShortcut x := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hperm]
  have hR : ∏ x ∈ C, (2 * intShortcut x) =
      (∏ x ∈ C \ oddPart C, x) * ∏ x ∈ oddPart C, (3 * x + 1) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not C (fun x : ℤ => x % 2 ≠ 0)
      (fun x => 2 * intShortcut x)
    have hodd : ∏ x ∈ C.filter (fun x : ℤ => x % 2 ≠ 0), (2 * intShortcut x) =
        ∏ x ∈ oddPart C, (3 * x + 1) := by
      refine Finset.prod_congr rfl ?_
      intro x hx
      rw [oddPart, Finset.mem_filter] at hx
      exact two_mul_intShortcut_odd hx.2
    have heven : ∏ x ∈ C.filter (fun x : ℤ => ¬ x % 2 ≠ 0), (2 * intShortcut x) =
        ∏ x ∈ C \ oddPart C, x := by
      have hs : C.filter (fun x : ℤ => ¬ x % 2 ≠ 0) = C \ oddPart C := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff, oddPart, not_not, not_and]
        tauto
      rw [hs]
      refine Finset.prod_congr rfl ?_
      intro x hx
      rw [Finset.mem_sdiff, oddPart, Finset.mem_filter] at hx
      have hev : x % 2 = 0 := by
        have := mt (And.intro hx.1) hx.2
        omega
      exact two_mul_intShortcut_even hev
    rw [hodd, heven, mul_comm] at hsplit
    exact hsplit.symm
  have hsplitC : ∏ x ∈ C, x = (∏ x ∈ C \ oddPart C, x) * ∏ x ∈ oddPart C, x := by
    have h := Finset.prod_sdiff (oddPart_subset C) (f := fun x : ℤ => x)
    exact h.symm
  rw [hL, hperm, hsplitC] at hR
  have hne : ∏ x ∈ C \ oddPart C, x ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro x hx
    exact fun h0 => hC.zero_not_mem (h0 ▸ (Finset.mem_sdiff.mp hx).1)
  have hfinal : (∏ x ∈ C \ oddPart C, x) * ((2 : ℤ) ^ C.card * ∏ x ∈ oddPart C, x) =
      (∏ x ∈ C \ oddPart C, x) * ∏ x ∈ oddPart C, (3 * x + 1) := by
    linarith [hR]
  exact mul_left_cancel₀ hne hfinal

/-- Positive-value product form `2 ^ C.card * ∏ x.natAbs = ∏ |3*x + 1|`. -/
theorem cycle_natAbs_prod_identity {C : Finset ℤ} (hC : IsIntShortcutCycle C) :
    2 ^ C.card * ∏ x ∈ oddPart C, x.natAbs =
      ∏ x ∈ oddPart C, (3 * x + 1).natAbs := by
  have hid := congrArg Int.natAbs (cycle_prod_identity hC)
  have hL : ((2 : ℤ) ^ C.card * ∏ x ∈ oddPart C, x).natAbs =
      2 ^ C.card * ∏ x ∈ oddPart C, x.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl, Int.natAbs_prod]
  rw [hL, Int.natAbs_prod] at hid
  exact hid

/-! ## 3. Brox (2000) Lemma 2.2(a) & Lemma 2.2(b) -/

theorem oddPart_nonempty {C : Finset ℤ} (hC : IsIntShortcutCycle C) :
    (oddPart C).Nonempty := by
  by_contra h0
  rw [Finset.not_nonempty_iff_eq_empty] at h0
  have hid := cycle_natAbs_prod_identity hC
  rw [h0, Finset.prod_empty, Finset.prod_empty, mul_one] at hid
  have hc : 1 ≤ C.card := Finset.card_pos.mpr hC.nonempty
  have h2 : 2 ≤ 2 ^ C.card := Nat.le_self_pow (by omega) 2
  omega

/-- **Brox Lemma 2.2(a):** For every `ℤ`-cycle `C ≠ {0}`, `C.card ≤ 2 * (oddPart C).card`. -/
theorem intShortcut_cycle_card_le_two_mul_odd {C : Finset ℤ} (hC : IsIntShortcutCycle C) :
    C.card ≤ 2 * (oddPart C).card := by
  have hid := cycle_natAbs_prod_identity hC
  have hprod_pos : 0 < ∏ x ∈ oddPart C, x.natAbs := by
    refine Finset.prod_pos ?_
    intro x hx
    exact Int.natAbs_pos.mpr (fun h0 => hC.zero_not_mem (h0 ▸ oddPart_subset C hx))
  have hterm : ∀ x ∈ oddPart C, (3 * x + 1).natAbs ≤ 4 * x.natAbs := by
    intro x hx
    have hxne : x ≠ 0 := fun h0 => hC.zero_not_mem (h0 ▸ oddPart_subset C hx)
    omega
  have hprod_le : ∏ x ∈ oddPart C, (3 * x + 1).natAbs ≤ ∏ x ∈ oddPart C, (4 * x.natAbs) :=
    Finset.prod_le_prod (fun x hx => hterm x hx)
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hprod_le
  rw [← hid] at hprod_le
  have hpow : 2 ^ C.card ≤ 4 ^ (oddPart C).card := Nat.le_of_mul_le_mul_right hprod_le hprod_pos
  have h4 : 4 ^ (oddPart C).card = 2 ^ (2 * (oddPart C).card) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  rw [h4] at hpow
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

/-- Existence of a minimum-`|x|` element in `C`, which is necessarily odd (`∈ oddPart C`). -/
theorem exists_min_abs_mem_oddPart {C : Finset ℤ} (hC : IsIntShortcutCycle C) :
    ∃ x₀ ∈ oddPart C, ∀ x ∈ C, x₀.natAbs ≤ x.natAbs := by
  obtain ⟨x₀, hx₀, hmin⟩ := C.exists_min_image Int.natAbs hC.nonempty
  refine ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, ?_⟩, hmin⟩
  intro hev
  have hsucc : intShortcut x₀ ∈ C := hC.closed x₀ hx₀
  have hle := hmin (intShortcut x₀) hsucc
  rw [intShortcut_even hev] at hle
  have hxne : x₀ ≠ 0 := fun h0 => hC.zero_not_mem (h0 ▸ hx₀)
  omega

/-- Predecessor of `x₀` in `C` is even unless `C = {-1}`. -/
lemma min_abs_pred_even_of_ne_neg_one {C : Finset ℤ} (hC : IsIntShortcutCycle C)
    (hne : C ≠ {-1}) {x₀ : ℤ} (hx₀ : x₀ ∈ C) (hmin : ∀ x ∈ C, x₀.natAbs ≤ x.natAbs) :
    intShortcut^[C.card - 1] x₀ % 2 = 0 := by
  have h1 : 1 ≤ C.card := Finset.card_pos.mpr hC.nonempty
  set p₀ := intShortcut^[C.card - 1] x₀
  have hp₀ : p₀ ∈ C := intShortcut_iter_mem hC.closed hx₀ (C.card - 1)
  have hstep : intShortcut p₀ = x₀ := by
    calc intShortcut (intShortcut^[C.card - 1] x₀)
        = intShortcut^[C.card - 1 + 1] x₀ :=
          (Function.iterate_succ_apply' intShortcut (C.card - 1) x₀).symm
      _ = intShortcut^[C.card] x₀ := by congr 1; omega
      _ = x₀ := cycle_iter_card hC hx₀
  by_contra hodd
  have h2 : 2 * x₀ = 3 * p₀ + 1 := by
    rw [← hstep]
    exact two_mul_intShortcut_odd hodd
  have hle := hmin p₀ hp₀
  have hpne : p₀ ≠ 0 := fun h0 => hC.zero_not_mem (h0 ▸ hp₀)
  have hneg1 : p₀ = -1 := by omega
  have hx_eq : x₀ = -1 := by rw [← hstep, hneg1]; decide
  apply hne
  ext y
  constructor
  · intro hy
    obtain ⟨k, _, rfl⟩ := hC.transitive x₀ hx₀ y hy
    have hfix : ∀ m : ℕ, intShortcut^[m] x₀ = -1 := by
      intro m
      induction m with
      | zero => exact hx_eq
      | succ m ih => rw [Function.iterate_succ_apply', ih]; decide
    simp [hfix k]
  · intro hy
    rw [Finset.mem_singleton] at hy
    subst hy
    exact hx_eq ▸ hx₀

/-- Product inequality for positive or negative `C`: `|x₀| ≤ K * 4 ^ (K - 1)` where `K = |oddPart C|`. -/
theorem min_abs_le_odd_mul_four_pow {C : Finset ℤ} (hC : IsIntShortcutCycle C)
    {x₀ : ℤ} (hx₀ : x₀ ∈ C) (hmin : ∀ x ∈ C, x₀.natAbs ≤ x.natAbs) :
    x₀.natAbs ≤ (oddPart C).card * 4 ^ ((oddPart C).card - 1) := by
  set K := (oddPart C).card
  have hK1 : 1 ≤ K := Finset.card_pos.mpr (oddPart_nonempty hC)
  set m := x₀.natAbs
  have hm1 : 1 ≤ m := Int.natAbs_pos.mpr (fun h0 => hC.zero_not_mem (h0 ▸ hx₀))
  have hid := cycle_natAbs_prod_identity hC
  have hsign := cycle_uniform_sign hC
  have h3K_prod : ∀ (s : Finset ℤ) (f g : ℤ → ℕ),
      (∀ x ∈ s, 1 ≤ f x) → (∀ x ∈ s, f x ≤ g x) → (∃ x ∈ s, f x < g x) →
      ∏ x ∈ s, f x < ∏ x ∈ s, g x := by
    intro s f g hf1 hle hlt
    classical
    induction s using Finset.induction_on with
    | empty => obtain ⟨x, hx, _⟩ := hlt; simp at hx
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      rcases hlt with ⟨w, hw, hltw⟩
      rw [Finset.mem_insert] at hw
      have hs_le : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x :=
        Finset.prod_le_prod (fun x hx => hle x (Finset.mem_insert_of_mem hx))
      have hs_pos : 0 < ∏ x ∈ s, g x :=
        Finset.prod_pos (fun x hx => lt_of_lt_of_le (hf1 x (Finset.mem_insert_of_mem hx))
          (hle x (Finset.mem_insert_of_mem hx)))
      rcases hw with rfl | hws
      · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hltw (Finset.prod_pos fun x hx =>
          hf1 x (Finset.mem_insert_of_mem hx))) (Nat.mul_le_mul_left _ hs_le)
      · have ih' := ih (fun x hx => hf1 x (Finset.mem_insert_of_mem hx))
          (fun x hx => hle x (Finset.mem_insert_of_mem hx)) ⟨w, hws, hltw⟩
        exact Nat.mul_lt_mul_of_le_of_lt (hle a (Finset.mem_insert_self a s)) ih'
          (lt_of_lt_of_le (hf1 a (Finset.mem_insert_self a s)) (hle a (Finset.mem_insert_self a s)))
  rcases hsign with hpos | hneg
  · -- Positive cycles: `(3*m + 1)^K / m^K ≥ 2^S > 3^K`, so `2^S ≥ 3^K + 1`:
    have h3K : 3 ^ K < 2 ^ C.card := by
      have hlt : ∏ x ∈ oddPart C, 3 * x.natAbs < ∏ x ∈ oddPart C, (3 * x + 1).natAbs := by
        refine h3K_prod (oddPart C) _ _ ?_ ?_ ?_
        · intro x hx
          have hxp := hpos x (oddPart_subset C hx)
          omega
        · intro x hx
          have hxp := hpos x (oddPart_subset C hx)
          omega
        · refine ⟨x₀, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨hx₀, ?_⟩
            intro hev
            have hle := hmin (intShortcut x₀) (hC.closed x₀ hx₀)
            rw [intShortcut_even hev] at hle
            have hxp := hpos x₀ hx₀
            omega
          · have hxp := hpos x₀ hx₀
            omega
      rw [← hid, Finset.prod_mul_distrib, Finset.prod_const] at hlt
      exact (Nat.mul_lt_mul_right (Finset.prod_pos fun x hx =>
        Int.natAbs_pos.mpr (ne_of_gt (hpos x (oddPart_subset C hx))))).mp hlt
    have hpow_le : 2 ^ C.card * m ^ K ≤ (3 * m + 1) ^ K := by
      -- For every `x ∈ oddPart C`, `(3*x+1)/x ≤ (3*m+1)/m`:
      have hcross : ∀ x ∈ oddPart C, (3 * x + 1).natAbs * m ≤ (3 * m + 1) * x.natAbs := by
        intro x hx
        have hxp := hpos x (oddPart_subset C hx)
        have hxm := hmin x (oddPart_subset C hx)
        have hx_abs : x.natAbs = x.toNat := by omega
        have h3x_abs : (3 * x + 1).natAbs = 3 * x.natAbs + 1 := by omega
        rw [h3x_abs]
        nlinarith
      have hprod := Finset.prod_le_prod (fun x hx => hcross x hx)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const]
        at hprod
      rw [← hid] at hprod
      have hmul : (2 ^ C.card * m ^ K) * (∏ x ∈ oddPart C, x.natAbs) ≤
          (3 * m + 1) ^ K * (∏ x ∈ oddPart C, x.natAbs) := by
        calc (2 ^ C.card * m ^ K) * (∏ x ∈ oddPart C, x.natAbs)
            = (2 ^ C.card * ∏ x ∈ oddPart C, x.natAbs) * m ^ K := by ring
          _ ≤ (3 * m + 1) ^ K * ∏ x ∈ oddPart C, x.natAbs := hprod
      exact Nat.le_of_mul_le_mul_right hmul (Finset.prod_pos fun x hx =>
        Int.natAbs_pos.mpr (ne_of_gt (hpos x (oddPart_subset C hx))))
    have hgap : (3 ^ K + 1) * m ^ K ≤ 2 ^ C.card * m ^ K :=
      Nat.mul_le_mul_right (m ^ K) h3K
    have hdiff : m ^ K ≤ (3 * m + 1) ^ K - (3 * m) ^ K := by
      have h1 : (3 * m) ^ K + m ^ K ≤ (3 * m + 1) ^ K := by
        calc (3 * m) ^ K + m ^ K = 3 ^ K * m ^ K + m ^ K := by rw [mul_pow]
          _ = (3 ^ K + 1) * m ^ K := by ring
          _ ≤ 2 ^ C.card * m ^ K := hgap
          _ ≤ (3 * m + 1) ^ K := hpow_le
      omega
    -- Telescoping bound: `(a + 1)^K - a^K ≤ K * (a + 1)^(K - 1) ≤ K * (4 * m)^(K - 1)`
    have htele : ∀ n : ℕ, (3 * m + 1) ^ n - (3 * m) ^ n ≤ n * (4 * m) ^ (n - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : (3 * m + 1) ^ (n + 1) - (3 * m) ^ (n + 1) =
            3 * m * ((3 * m + 1) ^ n - (3 * m) ^ n) + (3 * m + 1) ^ n := by
          have hle_n : (3 * m) ^ n ≤ (3 * m + 1) ^ n := Nat.pow_le_pow_left (by omega) n
          zify [hle_n, Nat.pow_le_pow_left (by omega : 3 * m ≤ 3 * m + 1) (n + 1)]
          ring
        rw [hstep]
        have h3m1 : (3 * m + 1) ^ n ≤ (4 * m) ^ n := Nat.pow_le_pow_left (by omega) n
        cases n with
        | zero => simp
        | succ n' =>
          have hn' : (3 * m) * ((n' + 1) * (4 * m) ^ n') ≤ (n' + 1) * (4 * m) ^ (n' + 1) := by
            calc 3 * m * ((n' + 1) * (4 * m) ^ n')
                = (n' + 1) * ((3 * m) * (4 * m) ^ n') := by ring
              _ ≤ (n' + 1) * ((4 * m) * (4 * m) ^ n') :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
              _ = (n' + 1) * (4 * m) ^ (n' + 1) := by rw [pow_succ']
          have h1n : (3 * m + 1) ^ (n' + 1) ≤ (4 * m) ^ (n' + 1) :=
            Nat.pow_le_pow_left (by omega) _
          have hmul3 : 3 * m * ((3 * m + 1) ^ (n' + 1) - (3 * m) ^ (n' + 1)) ≤
              3 * m * ((n' + 1) * (4 * m) ^ n') := Nat.mul_le_mul_left _ ih
          calc 3 * m * ((3 * m + 1) ^ (n' + 1) - (3 * m) ^ (n' + 1)) + (3 * m + 1) ^ (n' + 1)
              ≤ (n' + 1) * (4 * m) ^ (n' + 1) + (4 * m) ^ (n' + 1) := by omega
            _ = (n' + 2) * (4 * m) ^ (n' + 1) := by ring
    have hm_pow : m ^ K ≤ K * 4 ^ (K - 1) * m ^ (K - 1) := by
      calc m ^ K ≤ K * (4 * m) ^ (K - 1) := le_trans hdiff (htele K)
        _ = K * 4 ^ (K - 1) * m ^ (K - 1) := by rw [mul_pow]; ring
    have hK_eq : m ^ K = m * m ^ (K - 1) := by
      calc m ^ K = m ^ ((K - 1) + 1) := by congr 1; omega
        _ = m * m ^ (K - 1) := pow_succ' m (K - 1)
    rw [hK_eq] at hm_pow
    exact Nat.le_of_mul_le_mul_right hm_pow (pow_pos hm1 (K - 1))
  · -- Negative cycles: `2^S < 3^K` so `2^S ≤ 3^K - 1`, and `(3*m - 1)^K ≤ (3^K - 1) * m^K`
    have h2S : 2 ^ C.card < 3 ^ K := by
      have hlt : ∏ x ∈ oddPart C, (3 * x + 1).natAbs < ∏ x ∈ oddPart C, 3 * x.natAbs := by
        refine h3K_prod (oddPart C) _ _ ?_ ?_ ?_
        · intro x hx
          have hxn := hneg x (oddPart_subset C hx)
          omega
        · intro x hx
          have hxn := hneg x (oddPart_subset C hx)
          omega
        · obtain ⟨x₁, hx₁⟩ := oddPart_nonempty hC
          have hxn := hneg x₁ (oddPart_subset C hx₁)
          exact ⟨x₁, hx₁, by omega⟩
      rw [← hid, Finset.prod_mul_distrib, Finset.prod_const] at hlt
      exact (Nat.mul_lt_mul_right (Finset.prod_pos fun x hx =>
        Int.natAbs_pos.mpr (ne_of_lt (hneg x (oddPart_subset C hx))))).mp hlt
    have hpow_le : (3 * m - 1) ^ K ≤ 2 ^ C.card * m ^ K := by
      have hcross : ∀ x ∈ oddPart C, (3 * m - 1) * x.natAbs ≤ (3 * x + 1).natAbs * m := by
        intro x hx
        have hxn := hneg x (oddPart_subset C hx)
        have hxm := hmin x (oddPart_subset C hx)
        have h2 : (3 * x + 1).natAbs = 3 * x.natAbs - 1 := by omega
        rw [h2]
        zify [hm1, show 1 ≤ x.natAbs by omega, show 1 ≤ 3 * m by omega,
          show 1 ≤ 3 * x.natAbs by omega]
        nlinarith
      have hprod := Finset.prod_le_prod (fun x hx => hcross x hx)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const]
        at hprod
      rw [← hid] at hprod
      have hmul : (3 * m - 1) ^ K * (∏ x ∈ oddPart C, x.natAbs) ≤
          (2 ^ C.card * m ^ K) * (∏ x ∈ oddPart C, x.natAbs) := by
        calc (3 * m - 1) ^ K * (∏ x ∈ oddPart C, x.natAbs)
            ≤ (2 ^ C.card * ∏ x ∈ oddPart C, x.natAbs) * m ^ K := hprod
          _ = (2 ^ C.card * m ^ K) * (∏ x ∈ oddPart C, x.natAbs) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Finset.prod_pos fun x hx =>
        Int.natAbs_pos.mpr (ne_of_lt (hneg x (oddPart_subset C hx))))
    have hgap : 2 ^ C.card * m ^ K ≤ (3 ^ K - 1) * m ^ K :=
      Nat.mul_le_mul_right (m ^ K) (by omega)
    have hdiff : m ^ K ≤ (3 * m) ^ K - (3 * m - 1) ^ K := by
      have h1 : (3 * m - 1) ^ K + m ^ K ≤ (3 * m) ^ K := by
        calc (3 * m - 1) ^ K + m ^ K
            ≤ (3 ^ K - 1) * m ^ K + m ^ K := Nat.add_le_add_right (le_trans hpow_le hgap) _
          _ = (3 ^ K - 1 + 1) * m ^ K := by ring
          _ = 3 ^ K * m ^ K := by congr 1; exact Nat.sub_add_cancel (Nat.one_le_pow K 3 (by decide))
          _ = (3 * m) ^ K := (mul_pow 3 m K).symm
      omega
    have htele : ∀ n : ℕ, (3 * m) ^ n - (3 * m - 1) ^ n ≤ n * (3 * m) ^ (n - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : (3 * m) ^ (n + 1) - (3 * m - 1) ^ (n + 1) =
            (3 * m - 1) * ((3 * m) ^ n - (3 * m - 1) ^ n) + (3 * m) ^ n := by
          have hle_n : (3 * m - 1) ^ n ≤ (3 * m) ^ n := Nat.pow_le_pow_left (by omega) n
          zify [hle_n, Nat.pow_le_pow_left (by omega : 3 * m - 1 ≤ 3 * m) (n + 1),
            show 1 ≤ 3 * m by omega]
          ring
        rw [hstep]
        cases n with
        | zero => simp
        | succ n' =>
          have hmul : (3 * m - 1) * ((3 * m) ^ (n' + 1) - (3 * m - 1) ^ (n' + 1)) ≤
              (3 * m) * ((n' + 1) * (3 * m) ^ n') :=
            Nat.mul_le_mul (by omega) ih
          calc (3 * m - 1) * ((3 * m) ^ (n' + 1) - (3 * m - 1) ^ (n' + 1)) + (3 * m) ^ (n' + 1)
              ≤ 3 * m * ((n' + 1) * (3 * m) ^ n') + (3 * m) ^ (n' + 1) := by omega
            _ = (n' + 2) * (3 * m) ^ (n' + 1) := by rw [pow_succ']; ring
    have hm_pow : m ^ K ≤ K * 4 ^ (K - 1) * m ^ (K - 1) := by
      calc m ^ K ≤ K * (3 * m) ^ (K - 1) := le_trans hdiff (htele K)
        _ = K * 3 ^ (K - 1) * m ^ (K - 1) := by rw [mul_pow]; ring
        _ ≤ K * 4 ^ (K - 1) * m ^ (K - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    have hK_eq : m ^ K = m * m ^ (K - 1) := by
      calc m ^ K = m ^ ((K - 1) + 1) := by congr 1; omega
        _ = m * m ^ (K - 1) := pow_succ' m (K - 1)
    rw [hK_eq] at hm_pow
    exact Nat.le_of_mul_le_mul_right hm_pow (pow_pos hm1 (K - 1))

/-- Every `IsIntShortcutCycle C` is recovered as `(Finset.range C.card).image (intShortcut^[·] x₀)`. -/
lemma cycle_eq_image_range {C : Finset ℤ} (hC : IsIntShortcutCycle C) {x₀ : ℤ} (hx₀ : x₀ ∈ C) :
    C = (Finset.range C.card).image (fun k => intShortcut^[k] x₀) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · intro hy
    exact hC.transitive x₀ hx₀ y hy
  · rintro ⟨k, _, rfl⟩
    exact intShortcut_iter_mem hC.closed hx₀ k

/-- **Brox Lemma 2.2(b):** For every `N : ℕ`, there are only finitely many `ℤ`-cycles `C`
with `(oddPart C).card ≤ N`. -/
theorem finite_intShortcut_cycles_odd_le (N : ℕ) :
    {C : Finset ℤ | IsIntShortcutCycle C ∧ (oddPart C).card ≤ N}.Finite := by
  let B : ℕ := N * 4 ^ N
  let candidates : Finset (Finset ℤ) :=
    ((Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Finset.range (2 * N + 1))).image
      (fun p => (Finset.range p.2).image (fun k => intShortcut^[k] p.1))
  refine (candidates.finite_toSet).subset ?_
  rintro C ⟨hC, hKN⟩
  obtain ⟨x₀, hx₀odd, hmin⟩ := exists_min_abs_mem_oddPart hC
  have hx₀ : x₀ ∈ C := oddPart_subset C hx₀odd
  have hS : C.card ≤ 2 * N := le_trans (intShortcut_cycle_card_le_two_mul_odd hC) (by omega)
  have hm : x₀.natAbs ≤ B := by
    calc x₀.natAbs ≤ (oddPart C).card * 4 ^ ((oddPart C).card - 1) :=
          min_abs_le_odd_mul_four_pow hC hx₀ hmin
      _ ≤ N * 4 ^ N :=
          Nat.mul_le_mul hKN (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(x₀, C.card), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_range.mpr (by omega)⟩, (cycle_eq_image_range hC hx₀).symm⟩

/-! ## 4. `κ = 14` Cycle-Minimum Bound & Descent-Circuit Growth -/

/-- For every `ℤ`-cycle `C ≠ {-1}`, `linear_form_kappa14_tight_small` implies
`x₀.natAbs + 1 ≤ 10 ^ 61 * (oddPart C).card ^ 15`. -/
theorem min_abs_add_one_le_kappa14 {C : Finset ℤ} (hC : IsIntShortcutCycle C)
    (hne : C ≠ {-1}) {x₀ : ℤ} (hx₀ : x₀ ∈ C) (hmin : ∀ x ∈ C, x₀.natAbs ≤ x.natAbs) :
    x₀.natAbs + 1 ≤ 10 ^ 61 * (oddPart C).card ^ 15 := by
  set S := C.card
  set K := (oddPart C).card
  set m := x₀.natAbs
  have hK1 : 1 ≤ K := Finset.card_pos.mpr (oddPart_nonempty hC)
  have hSK : K ≤ S := Finset.card_le_card (oddPart_subset C)
  have hS2K : S ≤ 2 * K := intShortcut_cycle_card_le_two_mul_odd hC
  have hS1 : 1 ≤ S := le_trans hK1 hSK
  have hm1 : 1 ≤ m := Int.natAbs_pos.mpr (fun h0 => hC.zero_not_mem (h0 ▸ hx₀))
  have hlin := CollatzAnalytic.linear_form_kappa14_tight_small S K hS1 hSK
  have hid := cycle_natAbs_prod_identity hC
  -- Real product log identity: `S * log 2 - K * log 3 = ∑ x ∈ oddPart C, log (|(3*x+1)| / (3*|x|))`
  have hmRpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hsign := cycle_uniform_sign hC
  have hlin_upper : |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤ (K : ℝ) / (2 * (m : ℝ)) := by
    have hlog_eq : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 =
        ∑ x ∈ oddPart C, (Real.log ((3 * x + 1).natAbs : ℝ) - Real.log ((3 : ℝ) * (x.natAbs : ℝ))) := by
      have hprod_ne : ∀ x ∈ oddPart C, ((3 * x + 1).natAbs : ℝ) ≠ 0 := by
        intro x hx
        have hxne : x ≠ 0 := fun h0 => hC.zero_not_mem (h0 ▸ oddPart_subset C hx)
        have hxodd : x % 2 ≠ 0 := (Finset.mem_filter.mp hx).2
        have hnz : 0 < (3 * x + 1).natAbs := Int.natAbs_pos.mpr (by omega)
        positivity
      have hx_ne : ∀ x ∈ oddPart C, (3 : ℝ) * (x.natAbs : ℝ) ≠ 0 := by
        intro x hx
        have hxne : x ≠ 0 := fun h0 => hC.zero_not_mem (h0 ▸ oddPart_subset C hx)
        have : 0 < x.natAbs := Int.natAbs_pos.mpr hxne
        positivity
      rw [Finset.sum_sub_distrib,
        ← Real.log_prod hprod_ne,
        ← Real.log_prod hx_ne]
      have hhidR : ((2 ^ S * ∏ x ∈ oddPart C, x.natAbs : ℕ) : ℝ) =
          ((∏ x ∈ oddPart C, (3 * x + 1).natAbs : ℕ) : ℝ) := by exact_mod_cast hid
      push_cast at hhidR
      rw [← hhidR, Finset.prod_mul_distrib, Finset.prod_const]
      have h2S : (2 : ℝ) ^ S ≠ 0 := by positivity
      have h3K : (3 : ℝ) ^ K ≠ 0 := by positivity
      have hPx : (∏ x ∈ oddPart C, (x.natAbs : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun x hx => by
          have := Int.natAbs_pos.mpr (fun h0 => hC.zero_not_mem (h0 ▸ oddPart_subset C hx))
          positivity
      rw [Real.log_mul h2S hPx, Real.log_mul h3K hPx, Real.log_pow, Real.log_pow]
      ring
    rw [hlog_eq]
    rcases hsign with hpos | hneg
    · -- Positive cycles: each term `0 ≤ log((3|x|+1)/(3|x|)) ≤ 1/(3|x|) ≤ 1/(2m)`
      have hterm_nonneg : ∀ x ∈ oddPart C,
          0 ≤ Real.log ((3 * x + 1).natAbs : ℝ) - Real.log ((3 : ℝ) * (x.natAbs : ℝ)) := by
        intro x hx
        have hxp := hpos x (oddPart_subset C hx)
        have hle : (3 : ℝ) * (x.natAbs : ℝ) ≤ ((3 * x + 1).natAbs : ℝ) := by
          have : 3 * x.natAbs ≤ (3 * x + 1).natAbs := by omega
          exact_mod_cast this
        exact sub_nonneg.mpr (Real.log_le_log (by
          have : 0 < x.natAbs := Int.natAbs_pos.mpr (ne_of_gt hxp); positivity) hle)
      have hterm_le : ∀ x ∈ oddPart C,
          Real.log ((3 * x + 1).natAbs : ℝ) - Real.log ((3 : ℝ) * (x.natAbs : ℝ)) ≤
            1 / (2 * (m : ℝ)) := by
        intro x hx
        have hxp := hpos x (oddPart_subset C hx)
        have hxm := hmin x (oddPart_subset C hx)
        have h3xpos : (0 : ℝ) < (3 : ℝ) * (x.natAbs : ℝ) := by
          have : 0 < x.natAbs := Int.natAbs_pos.mpr (ne_of_gt hxp); positivity
        have hexp : ((3 * x + 1).natAbs : ℝ) = (3 : ℝ) * (x.natAbs : ℝ) + 1 := by
          have : (3 * x + 1).natAbs = 3 * x.natAbs + 1 := by omega
          exact_mod_cast this
        rw [← Real.log_div (by positivity) h3xpos.ne', hexp]
        have h1 : Real.log (((3 : ℝ) * (x.natAbs : ℝ) + 1) / ((3 : ℝ) * (x.natAbs : ℝ))) ≤
            ((3 : ℝ) * (x.natAbs : ℝ) + 1) / ((3 : ℝ) * (x.natAbs : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : ((3 : ℝ) * (x.natAbs : ℝ) + 1) / ((3 : ℝ) * (x.natAbs : ℝ)) - 1 =
            1 / ((3 : ℝ) * (x.natAbs : ℝ)) := by field_simp; ring
        rw [h2] at h1
        have h3 : 1 / ((3 : ℝ) * (x.natAbs : ℝ)) ≤ 1 / (2 * (m : ℝ)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hmR : (m : ℝ) ≤ (x.natAbs : ℝ) := by exact_mod_cast hxm
          linarith
        exact le_trans h1 h3
      rw [abs_of_nonneg (Finset.sum_nonneg hterm_nonneg)]
      calc ∑ x ∈ oddPart C, (Real.log ((3 * x + 1).natAbs : ℝ) - Real.log ((3 : ℝ) * (x.natAbs : ℝ)))
          ≤ ∑ _x ∈ oddPart C, (1 / (2 * (m : ℝ))) := Finset.sum_le_sum hterm_le
        _ = (K : ℝ) / (2 * (m : ℝ)) := by simp [K, div_eq_mul_inv]
    · -- Negative cycles (`C ≠ {-1}`): every element has `|x| ≥ m ≥ 2` and `3|x| - 1 ≥ 2|x| ≥ 2m`:
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm_eq : m = 1 := by omega
        have hx_neg1 : x₀ = -1 := by
          have hxn := hneg x₀ hx₀
          omega
        apply hne
        ext y
        constructor
        · intro hy
          obtain ⟨k, _, rfl⟩ := hC.transitive x₀ hx₀ y hy
          have hfix : ∀ t : ℕ, intShortcut^[t] x₀ = -1 := by
            intro t
            induction t with
            | zero => exact hx_neg1
            | succ t ih => rw [Function.iterate_succ_apply', ih]; decide
          simp [hfix k]
        · intro hy
          rw [Finset.mem_singleton] at hy
          subst hy
          exact hx_neg1 ▸ hx₀
      have hterm_nonpos : ∀ x ∈ oddPart C,
          Real.log ((3 * x + 1).natAbs : ℝ) - Real.log ((3 : ℝ) * (x.natAbs : ℝ)) ≤ 0 := by
        intro x hx
        have hxn := hneg x (oddPart_subset C hx)
        have hle : ((3 * x + 1).natAbs : ℝ) ≤ (3 : ℝ) * (x.natAbs : ℝ) := by
          have : (3 * x + 1).natAbs ≤ 3 * x.natAbs := by omega
          exact_mod_cast this
        have hpos1 : (0 : ℝ) < ((3 * x + 1).natAbs : ℝ) := by
          have : 0 < (3 * x + 1).natAbs := by omega
          exact_mod_cast this
        exact sub_nonpos.mpr (Real.log_le_log hpos1 hle)
      have hterm_neg_le : ∀ x ∈ oddPart C,
          Real.log ((3 : ℝ) * (x.natAbs : ℝ)) - Real.log ((3 * x + 1).natAbs : ℝ) ≤
            1 / (2 * (m : ℝ)) := by
        intro x hx
        have hxn := hneg x (oddPart_subset C hx)
        have hxm := hmin x (oddPart_subset C hx)
        have hexp : ((3 * x + 1).natAbs : ℝ) = (3 : ℝ) * (x.natAbs : ℝ) - 1 := by
          have : (3 * x + 1).natAbs = 3 * x.natAbs - 1 := by omega
          have h1x : 1 ≤ 3 * x.natAbs := by omega
          rw [this, Nat.cast_sub h1x]
          push_cast; ring
        have hpos1 : (0 : ℝ) < ((3 * x + 1).natAbs : ℝ) := by
          have : 0 < (3 * x + 1).natAbs := by omega
          exact_mod_cast this
        have h3x_pos : (0 : ℝ) < 3 * (x.natAbs : ℝ) := by
          have : 0 < x.natAbs := by omega
          positivity
        rw [← Real.log_div h3x_pos.ne' hpos1.ne']
        have h1 : Real.log ((3 * (x.natAbs : ℝ)) / ((3 * x + 1).natAbs : ℝ)) ≤
            (3 * (x.natAbs : ℝ)) / ((3 * x + 1).natAbs : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos h3x_pos hpos1)
        have h2 : (3 * (x.natAbs : ℝ)) / ((3 * x + 1).natAbs : ℝ) - 1 =
            1 / ((3 * x + 1).natAbs : ℝ) := by
          have hnz : (3 : ℝ) * (x.natAbs : ℝ) - 1 ≠ 0 := by linarith
          rw [hexp]
          field_simp [hnz]
          ring
        rw [h2] at h1
        have h3 : 1 / ((3 * x + 1).natAbs : ℝ) ≤ 1 / (2 * (m : ℝ)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hleN : 2 * m ≤ (3 * x + 1).natAbs := by omega
          exact_mod_cast hleN
        exact le_trans h1 h3
      rw [abs_of_nonpos (Finset.sum_nonpos hterm_nonpos), ← Finset.sum_neg_distrib]
      calc ∑ x ∈ oddPart C, -(Real.log ((3 * x + 1).natAbs : ℝ) - Real.log ((3 : ℝ) * (x.natAbs : ℝ)))
          = ∑ x ∈ oddPart C, (Real.log ((3 : ℝ) * (x.natAbs : ℝ)) - Real.log ((3 * x + 1).natAbs : ℝ)) := by
              refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ _x ∈ oddPart C, (1 / (2 * (m : ℝ))) := Finset.sum_le_sum hterm_neg_le
        _ = (K : ℝ) / (2 * (m : ℝ)) := by simp [K, div_eq_mul_inv]
  -- Combine `1 ≤ ((K : ℝ) / (2 * m)) * (15 * 10^55 * (2*K)^14)` into `m + 1 ≤ 10^61 * K^15`
  have hS_real : (S : ℝ) ^ 14 ≤ ((2 : ℝ) * (K : ℝ)) ^ 14 :=
    pow_le_pow_left₀ (Nat.cast_nonneg S) (by exact_mod_cast hS2K) 14
  have hcombined : (1 : ℝ) ≤ ((K : ℝ) / (2 * (m : ℝ))) * ((15 * 10 ^ 55 : ℝ) * ((2 : ℝ) * (K : ℝ)) ^ 14) := by
    calc (1 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| *
          ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) := hlin
      _ ≤ ((K : ℝ) / (2 * (m : ℝ))) * ((15 * 10 ^ 55 : ℝ) * ((2 : ℝ) * (K : ℝ)) ^ 14) := by
          refine mul_le_mul hlin_upper (mul_le_mul_of_nonneg_left hS_real (by positivity))
            (by positivity) (by positivity)
  have hm_boundR : (2 : ℝ) * (m : ℝ) ≤ (K : ℝ) * ((15 * 10 ^ 55 : ℝ) * ((2 : ℝ) * (K : ℝ)) ^ 14) := by
    have h := mul_le_mul_of_nonneg_right hcombined (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
    have h2m_ne : (2 : ℝ) * (m : ℝ) ≠ 0 := by positivity
    calc (2 : ℝ) * (m : ℝ) = 1 * (2 * (m : ℝ)) := (one_mul _).symm
      _ ≤ ((K : ℝ) / (2 * (m : ℝ))) * ((15 * 10 ^ 55 : ℝ) * ((2 : ℝ) * (K : ℝ)) ^ 14) *
            (2 * (m : ℝ)) := h
      _ = (K : ℝ) * ((15 * 10 ^ 55 : ℝ) * ((2 : ℝ) * (K : ℝ)) ^ 14) := by
          field_simp [h2m_ne]
  have hm_nat : 2 * m ≤ 15 * 2 ^ 14 * 10 ^ 55 * K ^ 15 := by
    have hcast : ((2 * m : ℕ) : ℝ) ≤ ((15 * 2 ^ 14 * 10 ^ 55 * K ^ 15 : ℕ) : ℝ) := by
      push_cast
      linarith [show (K : ℝ) * ((15 * 10 ^ 55 : ℝ) * ((2 : ℝ) * (K : ℝ)) ^ 14) =
          (15 * 2 ^ 14 * 10 ^ 55 : ℝ) * (K : ℝ) ^ 15 by ring]
    exact_mod_cast hcast
  have hm_plus : m + 1 ≤ 2 * m := by omega
  have h10' : 2 * m ≤ (10 ^ 61 - 1) * K ^ 15 := by
    have h15 : 15 * 2 ^ 14 * 10 ^ 55 ≤ 10 ^ 61 - 1 := by decide
    exact le_trans hm_nat (Nat.mul_le_mul_right _ h15)
  calc m + 1 ≤ 2 * m := hm_plus
    _ ≤ (10 ^ 61 - 1) * K ^ 15 := h10'
    _ ≤ 10 ^ 61 * K ^ 15 := Nat.mul_le_mul_right _ (by omega)

/-! ## 5. Descent-Circuit Decomposition & Brox Theorem 1.1 (`< 2 ^ 300`) + Corollary 1.2 -/

lemma real_log_three_div_two_gt_one : (1 : ℝ) < Real.log 3 / Real.log 2 := by
  rw [one_lt_div (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Across `a` consecutive odd `intShortcut` steps followed by `b ≥ 1` even steps starting at `z ∈ C`
(`C ≠ {-1}`): `2^a ≤ z.natAbs + 1` and `z_next.natAbs + 1 ≤ (z.natAbs + 1) ^ (log 3 / log 2)`. -/
private lemma block_circuit_bounds {x : ℤ} (hx_nz : x ≠ 0) (hne_neg1 : x ≠ -1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : ∀ i < a, (intShortcut^[i] x) % 2 ≠ 0)
    (heven : ∀ j < b, (intShortcut^[a + j] x) % 2 = 0) :
    2 ^ a ≤ x.natAbs + 1 ∧
      ((intShortcut^[a + b] x).natAbs + 1 : ℝ) ≤
        ((x.natAbs + 1 : ℕ) : ℝ) ^ (Real.log 3 / Real.log 2) := by
  -- Induction across the `a` odd steps for both signs:
  have hsign : ∀ t : ℕ, 0 < x → 0 < intShortcut^[t] x := fun t hp => intShortcut_iter_pos hp t
  -- Prove exact relation for `2 ^ i * (intShortcut^[i] x + s) = 3 ^ i * (x + s)` with `s = 1` (if `x > 0`) or `-1` (if `x < 0`)
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · -- Negative case (`x < 0`, `x ≠ -1` ⇒ `x ≤ -2`):
    have hy_all : ∀ t ≤ a, 2 ^ t * (-(intShortcut^[t] x) - 1) = 3 ^ t * (-x - 1) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have ht_lt : t < a := by omega
        have hstep := two_mul_intShortcut_odd (hodd t ht_lt)
        rw [Function.iterate_succ_apply']
        have ih' := ih (by omega)
        calc 2 ^ (t + 1) * (-intShortcut (intShortcut^[t] x) - 1)
            = 2 ^ t * (- (2 * intShortcut (intShortcut^[t] x)) - 2) := by ring
          _ = 2 ^ t * (-(3 * intShortcut^[t] x + 1) - 2) := by rw [hstep]
          _ = 3 * (2 ^ t * (-intShortcut^[t] x - 1)) := by ring
          _ = 3 * (3 ^ t * (-x - 1)) := by rw [ih']
          _ = 3 ^ (t + 1) * (-x - 1) := by ring
    have ha_eq := hy_all a le_rfl
    have hwa_neg : intShortcut^[a] x < 0 := intShortcut_iter_neg hxneg a
    have hwa_le : intShortcut^[a] x ≤ -2 := by
      by_contra hgt
      have h_eq1 : intShortcut^[a] x = -1 := by omega
      -- Backtrack through odd steps: `3 * z + 1 = -2` ⇒ `z = -1`, contradiction!
      have hback : ∀ t ≤ a, intShortcut^[t] x = -1 → x = -1 := by
        intro t ht hzt
        induction t with
        | zero => simpa using hzt
        | succ t ih2 =>
          rw [Function.iterate_succ_apply'] at hzt
          have hs := two_mul_intShortcut_odd (hodd t (by omega))
          have hzt' : intShortcut^[t] x = -1 := by omega
          exact ih2 (by omega) hzt'
      exact hne_neg1 (hback a le_rfl h_eq1)
    have h2a_dvd : (2 : ℤ) ^ a ∣ (-x - 1) :=
      ((show IsCoprime (2 : ℤ) 3 by decide).pow).dvd_of_dvd_mul_left
        ⟨-(intShortcut^[a] x) - 1, ha_eq.symm⟩
    have h2a_le : 2 ^ a ≤ x.natAbs := by
      have hpos_m : 0 < -x - 1 := by omega
      have hleZ : (2 : ℤ) ^ a ≤ -x - 1 := Int.le_of_dvd hpos_m h2a_dvd
      have hnatZ : ((2 ^ a : ℕ) : ℤ) ≤ (x.natAbs : ℤ) := by
        rw [Int.ofNat_natAbs_of_nonpos hxneg.le]; push_cast; omega
      exact_mod_cast hnatZ
    -- After `b ≥ 1` even steps: `2^b * x_{a+b} = x_a`, so `|x_{a+b}| ≤ |x_a| / 2`
    have hev_all : ∀ j ≤ b, 2 ^ j * intShortcut^[a + j] x = intShortcut^[a] x := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_lt : j < b := by omega
        have hs := two_mul_intShortcut_even (heven j hj_lt)
        rw [show a + (j + 1) = (a + j) + 1 by omega, Function.iterate_succ_apply']
        calc 2 ^ (j + 1) * intShortcut (intShortcut^[a + j] x)
            = 2 ^ j * (2 * intShortcut (intShortcut^[a + j] x)) := by ring
          _ = 2 ^ j * intShortcut^[a + j] x := by rw [hs]
          _ = intShortcut^[a] x := ih (by omega)
    have hb_eq := hev_all b le_rfl
    have h2b_ge2 : (2 : ℤ) ≤ 2 ^ b := by
      have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
      exact_mod_cast this
    have h_ab_neg : intShortcut^[a + b] x < 0 := intShortcut_iter_neg hxneg (a + b)
    have h_ab_abs : 2 * (intShortcut^[a + b] x).natAbs ≤ (intShortcut^[a] x).natAbs := by
      have hnat := congrArg Int.natAbs hb_eq
      rw [Int.natAbs_mul, Int.natAbs_pow] at hnat
      have h2b : 2 ≤ 2 ^ b := Nat.le_self_pow (by omega) 2
      have h2b' : (2 : ℤ).natAbs ^ b = 2 ^ b := rfl
      rw [h2b'] at hnat
      calc 2 * (intShortcut^[a + b] x).natAbs
          ≤ 2 ^ b * (intShortcut^[a + b] x).natAbs := Nat.mul_le_mul_right _ h2b
        _ = (intShortcut^[a] x).natAbs := hnat
    have hwa_R : (2 : ℝ) ^ a * ((intShortcut^[a] x).natAbs : ℝ) ≤ (3 : ℝ) ^ a * (x.natAbs : ℝ) := by
      have hZ : (2 : ℤ) ^ a * (-(intShortcut^[a] x)) ≤ (3 : ℤ) ^ a * (-x) := by
        have h1 : (2 : ℤ) ^ a ≤ (3 : ℤ) ^ a := pow_le_pow_left₀ (by decide) (by decide) a
        linarith [ha_eq]
      have hZ_nat : 2 ^ a * (intShortcut^[a] x).natAbs ≤ 3 ^ a * x.natAbs := by
        have hZ' : ((2 ^ a * (intShortcut^[a] x).natAbs : ℕ) : ℤ) ≤ ((3 ^ a * x.natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
            Int.ofNat_natAbs_of_nonpos hwa_neg.le, Int.ofNat_natAbs_of_nonpos hxneg.le]
          exact hZ
        exact_mod_cast hZ'
      have hZ' : ((2 ^ a * (intShortcut^[a] x).natAbs : ℕ) : ℝ) ≤ ((3 ^ a * x.natAbs : ℕ) : ℝ) := by
        exact_mod_cast hZ_nat
      push_cast at hZ'
      exact hZ'
    have hx1_gt : (1 : ℝ) ≤ (x.natAbs + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ x.natAbs + 1)
    have h2aR : (2 : ℝ) ^ a ≤ ((x.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast le_trans h2a_le (by omega)
    have ha_log : (a : ℝ) ≤ Real.log ((x.natAbs + 1 : ℕ) : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]
      calc (a : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ a) := (Real.log_pow 2 a).symm
        _ ≤ Real.log ((x.natAbs + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) h2aR
    have h32_bound : (3 / 2 : ℝ) ^ a * ((x.natAbs + 1 : ℕ) : ℝ) ≤
        ((x.natAbs + 1 : ℕ) : ℝ) ^ (Real.log 3 / Real.log 2) := by
      have hx1_pos : (0 : ℝ) < ((x.natAbs + 1 : ℕ) : ℝ) := by positivity
      calc (3 / 2 : ℝ) ^ a * ((x.natAbs + 1 : ℕ) : ℝ)
          = Real.exp ((a : ℝ) * (Real.log 3 - Real.log 2)) * ((x.natAbs + 1 : ℕ) : ℝ) := by
            rw [Real.exp_nat_mul, ← Real.log_div (by norm_num) (by norm_num),
              Real.exp_log (by norm_num)]
        _ ≤ Real.exp ((Real.log ((x.natAbs + 1 : ℕ) : ℝ) / Real.log 2) *
              (Real.log 3 - Real.log 2)) * ((x.natAbs + 1 : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hx1_pos.le
            exact mul_le_mul_of_nonneg_right ha_log (sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num)))
        _ = Real.exp (Real.log ((x.natAbs + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2 - 1)) *
              Real.exp (Real.log ((x.natAbs + 1 : ℕ) : ℝ)) := by
            rw [Real.exp_log hx1_pos]; congr 1; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
        _ = Real.exp (Real.log ((x.natAbs + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = ((x.natAbs + 1 : ℕ) : ℝ) ^ (Real.log 3 / Real.log 2) :=
            (Real.rpow_def_of_pos hx1_pos _).symm
    refine ⟨le_trans h2a_le (by omega), ?_⟩
    have h_abR : ((intShortcut^[a + b] x).natAbs + 1 : ℝ) ≤ (3 / 2 : ℝ) ^ a * ((x.natAbs + 1 : ℕ) : ℝ) := by
      have h_ab2 : (intShortcut^[a + b] x).natAbs ≤ (intShortcut^[a] x).natAbs / 2 := by omega
      have h_ab_real : ((intShortcut^[a + b] x).natAbs : ℝ) ≤ ((intShortcut^[a] x).natAbs : ℝ) / 2 := by
        have : 2 * (intShortcut^[a + b] x).natAbs ≤ (intShortcut^[a] x).natAbs := h_ab_abs
        have : (2 : ℝ) * ((intShortcut^[a + b] x).natAbs : ℝ) ≤ ((intShortcut^[a] x).natAbs : ℝ) := by
          exact_mod_cast this
        linarith
      have h32_ge : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ a := by
        have h1 : (3 / 2 : ℝ) ^ 1 ≤ (3 / 2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
        simpa using h1
      have hm_ge2 : (2 : ℝ) ≤ (x.natAbs : ℝ) := by exact_mod_cast (by omega : 2 ≤ x.natAbs)
      have hwa_bound : ((intShortcut^[a] x).natAbs : ℝ) ≤ (3 / 2 : ℝ) ^ a * (x.natAbs : ℝ) := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      push_cast
      nlinarith
    exact le_trans h_abR h32_bound
  · exact absurd rfl hx_nz
  · -- Positive case (`x > 0`): `2^i * (intShortcut^[i] x + 1) = 3^i * (x + 1)`
    have hy_all : ∀ t ≤ a, 2 ^ t * (intShortcut^[t] x + 1) = 3 ^ t * (x + 1) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have ht_lt : t < a := by omega
        have hstep := two_mul_intShortcut_odd (hodd t ht_lt)
        rw [Function.iterate_succ_apply']
        have ih' := ih (by omega)
        calc 2 ^ (t + 1) * (intShortcut (intShortcut^[t] x) + 1)
            = 2 ^ t * (2 * intShortcut (intShortcut^[t] x) + 2) := by ring
          _ = 2 ^ t * (3 * intShortcut^[t] x + 1 + 2) := by rw [hstep]
          _ = 3 * (2 ^ t * (intShortcut^[t] x + 1)) := by ring
          _ = 3 * (3 ^ t * (x + 1)) := by rw [ih']
          _ = 3 ^ (t + 1) * (x + 1) := by ring
    have ha_eq := hy_all a le_rfl
    have hwa_pos : 0 < intShortcut^[a] x := intShortcut_iter_pos hxpos a
    have h2a_dvd : (2 : ℤ) ^ a ∣ (x + 1) :=
      ((show IsCoprime (2 : ℤ) 3 by decide).pow).dvd_of_dvd_mul_left
        ⟨intShortcut^[a] x + 1, ha_eq.symm⟩
    have h2a_le : 2 ^ a ≤ x.natAbs + 1 := by
      have hleZ : (2 : ℤ) ^ a ≤ x + 1 := Int.le_of_dvd (by omega) h2a_dvd
      have hnatZ : ((2 ^ a : ℕ) : ℤ) ≤ ((x.natAbs + 1 : ℕ) : ℤ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Int.ofNat_natAbs_of_nonneg hxpos.le]
        exact hleZ
      exact_mod_cast hnatZ
    have hev_all : ∀ j ≤ b, 2 ^ j * intShortcut^[a + j] x = intShortcut^[a] x := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_lt : j < b := by omega
        have hs := two_mul_intShortcut_even (heven j hj_lt)
        rw [show a + (j + 1) = (a + j) + 1 by omega, Function.iterate_succ_apply']
        calc 2 ^ (j + 1) * intShortcut (intShortcut^[a + j] x)
            = 2 ^ j * (2 * intShortcut (intShortcut^[a + j] x)) := by ring
          _ = 2 ^ j * intShortcut^[a + j] x := by rw [hs]
          _ = intShortcut^[a] x := ih (by omega)
    have hb_eq := hev_all b le_rfl
    have h_ab_pos : 0 < intShortcut^[a + b] x := intShortcut_iter_pos hxpos (a + b)
    have h_ab_abs : 2 * (intShortcut^[a + b] x).natAbs ≤ (intShortcut^[a] x).natAbs := by
      have hnat := congrArg Int.natAbs hb_eq
      rw [Int.natAbs_mul, Int.natAbs_pow] at hnat
      have h2b : 2 ≤ 2 ^ b := Nat.le_self_pow (by omega) 2
      have h2b' : (2 : ℤ).natAbs ^ b = 2 ^ b := rfl
      rw [h2b'] at hnat
      calc 2 * (intShortcut^[a + b] x).natAbs
          ≤ 2 ^ b * (intShortcut^[a + b] x).natAbs := Nat.mul_le_mul_right _ h2b
        _ = (intShortcut^[a] x).natAbs := hnat
    have hx1_pos : (0 : ℝ) < ((x.natAbs + 1 : ℕ) : ℝ) := by positivity
    have h2aR : (2 : ℝ) ^ a ≤ ((x.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast h2a_le
    have ha_log : (a : ℝ) ≤ Real.log ((x.natAbs + 1 : ℕ) : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]
      calc (a : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ a) := (Real.log_pow 2 a).symm
        _ ≤ Real.log ((x.natAbs + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) h2aR
    have h32_bound : (3 / 2 : ℝ) ^ a * ((x.natAbs + 1 : ℕ) : ℝ) ≤
        ((x.natAbs + 1 : ℕ) : ℝ) ^ (Real.log 3 / Real.log 2) := by
      calc (3 / 2 : ℝ) ^ a * ((x.natAbs + 1 : ℕ) : ℝ)
          = Real.exp ((a : ℝ) * (Real.log 3 - Real.log 2)) * ((x.natAbs + 1 : ℕ) : ℝ) := by
            rw [Real.exp_nat_mul, ← Real.log_div (by norm_num) (by norm_num),
              Real.exp_log (by norm_num)]
        _ ≤ Real.exp ((Real.log ((x.natAbs + 1 : ℕ) : ℝ) / Real.log 2) *
              (Real.log 3 - Real.log 2)) * ((x.natAbs + 1 : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hx1_pos.le
            exact mul_le_mul_of_nonneg_right ha_log (sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num)))
        _ = Real.exp (Real.log ((x.natAbs + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2 - 1)) *
              Real.exp (Real.log ((x.natAbs + 1 : ℕ) : ℝ)) := by
            rw [Real.exp_log hx1_pos]; congr 1; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
        _ = Real.exp (Real.log ((x.natAbs + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = ((x.natAbs + 1 : ℕ) : ℝ) ^ (Real.log 3 / Real.log 2) :=
            (Real.rpow_def_of_pos hx1_pos _).symm
    refine ⟨h2a_le, ?_⟩
    have hwa_exact : ((intShortcut^[a] x).natAbs + 1 : ℝ) = (3 / 2 : ℝ) ^ a * ((x.natAbs + 1 : ℕ) : ℝ) := by
      have hnat : 2 ^ a * ((intShortcut^[a] x).natAbs + 1) = 3 ^ a * (x.natAbs + 1) := by
        have hnatZ : ((2 ^ a * ((intShortcut^[a] x).natAbs + 1) : ℕ) : ℤ) =
            ((3 ^ a * (x.natAbs + 1) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
            Nat.cast_add, Nat.cast_add, Nat.cast_one,
            Int.ofNat_natAbs_of_nonneg hwa_pos.le, Int.ofNat_natAbs_of_nonneg hxpos.le]
          exact ha_eq
        exact_mod_cast hnatZ
      have hreal : (2 : ℝ) ^ a * ((intShortcut^[a] x).natAbs + 1 : ℝ) =
          (3 : ℝ) ^ a * ((x.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity)]
      linarith
    have h_ab_R : ((intShortcut^[a + b] x).natAbs + 1 : ℝ) ≤ ((intShortcut^[a] x).natAbs + 1 : ℝ) := by
      have h_ab2 : (intShortcut^[a + b] x).natAbs ≤ (intShortcut^[a] x).natAbs / 2 := by omega
      have : (2 : ℝ) * ((intShortcut^[a + b] x).natAbs : ℝ) ≤ ((intShortcut^[a] x).natAbs : ℝ) := by
        exact_mod_cast h_ab_abs
      have h1 : (0 : ℝ) ≤ ((intShortcut^[a] x).natAbs : ℝ) := Nat.cast_nonneg _
      linarith
    exact le_trans h_ab_R (by rw [hwa_exact]; exact h32_bound)

/-- Decompose a cycle `C ≠ {-1}` from its minimum-`|x|` element `x₀` into `(descentPart C).card`
circuits and prove Brox's circuit bound:
`1 ≤ (descentPart C).card` and
`|oddPart C| * log 2 ≤ |descentPart C| * (log 3 / log 2) ^ (|descentPart C| - 1) * log (|x₀| + 1)`. -/
theorem descent_circuit_bound {C : Finset ℤ} (hC : IsIntShortcutCycle C) (hne : C ≠ {-1})
    {x₀ : ℤ} (hx₀ : x₀ ∈ C) (hmin : ∀ x ∈ C, x₀.natAbs ≤ x.natAbs) :
    1 ≤ (descentPart C).card ∧
      ((oddPart C).card : ℝ) * Real.log 2 ≤
        ((descentPart C).card : ℝ) *
          (Real.log 3 / Real.log 2) ^ ((descentPart C).card - 1) *
            Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) := by
  set S := C.card
  have hS1 : 1 ≤ S := Finset.card_pos.mpr hC.nonempty
  have hodd₀ : x₀ % 2 ≠ 0 := by
    intro hev
    have hle := hmin (intShortcut x₀) (hC.closed x₀ hx₀)
    rw [intShortcut_even hev] at hle
    have hnz : x₀ ≠ 0 := fun h0 => hC.zero_not_mem (h0 ▸ hx₀)
    omega
  have hpred_even : intShortcut^[S - 1] x₀ % 2 = 0 :=
    min_abs_pred_even_of_ne_neg_one hC hne hx₀ hmin
  -- Helper: given remaining budget `len ≤ S` starting at index `start` where `intShortcut^[start] x₀`
  -- is odd and `intShortcut^[start + len] x₀` is odd (with `intShortcut^[start + len - 1] x₀` even),
  -- count odd steps and descents recursively by peeling maximal odd+even blocks!
  -- First compute odd count and descent count over `[start, start + len)` directly in `ℕ`:
  have hbij := iter_bijective_on_cycle hC hx₀
  have hodd_count : ∀ F : Finset ℕ, F ⊆ Finset.range S →
      (F.filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0)).card =
        ((oddPart C).filter (fun y => y ∈ F.image (fun i => intShortcut^[i] x₀))).card := by
    intro F hF
    refine Finset.card_bij (fun i _ => intShortcut^[i] x₀) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_image, oddPart] at hi ⊢
      exact ⟨⟨intShortcut_iter_mem hC.closed hx₀ i, hi.2⟩, ⟨i, hi.1, rfl⟩⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_filter] at hi₁ hi₂
      exact cycle_iter_injective hC hx₀ (Finset.mem_range.mp (hF hi₁.1))
        (Finset.mem_range.mp (hF hi₂.1)) heq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_image, oddPart] at hy
      obtain ⟨⟨_, hyodd⟩, ⟨i, hiF, rfl⟩⟩ := hy
      exact ⟨i, Finset.mem_filter.mpr ⟨hiF, hyodd⟩, rfl⟩
  have hdesc_count : ∀ F : Finset ℕ, F ⊆ Finset.range S →
      (F.filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0 ∧ (intShortcut^[i + 1] x₀) % 2 = 0)).card =
        ((descentPart C).filter (fun y => y ∈ F.image (fun i => intShortcut^[i] x₀))).card := by
    intro F hF
    refine Finset.card_bij (fun i _ => intShortcut^[i] x₀) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_image] at hi ⊢
      have hmem : intShortcut^[i] x₀ ∈ oddPart C :=
        Finset.mem_filter.mpr ⟨intShortcut_iter_mem hC.closed hx₀ i, hi.2.1⟩
      have hsucc : intShortcut (intShortcut^[i] x₀) % 2 = 0 := by
        simpa [Function.iterate_succ_apply'] using hi.2.2
      exact ⟨mem_descentPart_iff.mpr ⟨hmem, hsucc⟩, ⟨i, hi.1, rfl⟩⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_filter] at hi₁ hi₂
      exact cycle_iter_injective hC hx₀ (Finset.mem_range.mp (hF hi₁.1))
        (Finset.mem_range.mp (hF hi₂.1)) heq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_image] at hy
      obtain ⟨hy_desc, ⟨i, hiF, rfl⟩⟩ := hy
      rw [mem_descentPart_iff] at hy_desc
      have hsucc : (intShortcut^[i + 1] x₀) % 2 = 0 := by
        simpa [Function.iterate_succ_apply'] using hy_desc.2
      exact ⟨i, Finset.mem_filter.mpr ⟨hiF, (Finset.mem_filter.mp hy_desc.1).2, hsucc⟩, rfl⟩
  -- Strong induction on segment length `len` for any `[start, start + len)` with `start + len ≤ S`:
  have hseg : ∀ (len start : ℕ), start + len ≤ S → 1 ≤ len →
      (intShortcut^[start] x₀) % 2 ≠ 0 →
      (intShortcut^[start + len - 1] x₀) % 2 = 0 →
      let seg := Finset.Ico start (start + len)
      let oddSeg := (seg.filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0)).card
      let descSeg := (seg.filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0 ∧ (intShortcut^[i + 1] x₀) % 2 = 0)).card
      1 ≤ descSeg ∧
        (oddSeg : ℝ) * Real.log 2 ≤
          (descSeg : ℝ) * (Real.log 3 / Real.log 2) ^ (descSeg - 1) *
            Real.log (((intShortcut^[start] x₀).natAbs + 1 : ℕ) : ℝ) := by
    intro len
    refine Nat.strong_induction_on len ?_
    intro len ih start hle hlen1 hst_odd hend_even
    dsimp only
    -- Find first index `k ≥ start` in `[start, start + len)` whose successor is even, i.e., first even index `e > start`:
    have hev_exists : ∃ j ∈ Finset.Ico (start + 1) (start + len), (intShortcut^[j] x₀) % 2 = 0 := by
      refine ⟨start + len - 1, Finset.mem_Ico.mpr ⟨?_, by omega⟩, hend_even⟩
      have : len ≠ 1 := by
        intro h1
        rw [h1] at hend_even
        simp only [Nat.add_sub_cancel] at hend_even
        exact hst_odd hend_even
      omega
    classical
    let e := Nat.find hev_exists
    have he_spec : e ∈ Finset.Ico (start + 1) (start + len) ∧ (intShortcut^[e] x₀) % 2 = 0 :=
      Nat.find_spec hev_exists
    have he_range : start + 1 ≤ e ∧ e < start + len := Finset.mem_Ico.mp he_spec.1
    have he_min : ∀ j, j < e → start + 1 ≤ j → (intShortcut^[j] x₀) % 2 ≠ 0 := by
      intro j hj hjl hev
      exact Nat.find_min hev_exists hj ⟨Finset.mem_Ico.mpr ⟨hjl, by omega⟩, hev⟩
    set a := e - start
    have ha1 : 1 ≤ a := by omega
    have hodd_block : ∀ i < a, (intShortcut^[i] (intShortcut^[start] x₀)) % 2 ≠ 0 := by
      intro i hi
      rw [← Function.iterate_add_apply, Nat.add_comm]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact hst_odd
      · exact he_min (start + i) (by omega) (by omega)
    -- Case split: is there ANY odd index after `e` in `[e, start + len)`?
    by_cases hrem_odd : ∃ m ∈ Finset.Ico e (start + len), (intShortcut^[m] x₀) % 2 ≠ 0
    · -- There is a next odd index: let `f` be the first odd index in `[e, start + len)`.
      let f := Nat.find hrem_odd
      have hf_spec : f ∈ Finset.Ico e (start + len) ∧ (intShortcut^[f] x₀) % 2 ≠ 0 :=
        Nat.find_spec hrem_odd
      have hf_range : e ≤ f ∧ f < start + len := Finset.mem_Ico.mp hf_spec.1
      have hf_gt_e : e < f := by
        rcases eq_or_lt_of_le hf_range.1 with h_ef | hlt
        · rw [← h_ef] at hf_spec
          exact absurd he_spec.2 hf_spec.2
        · exact hlt
      set b := f - e
      have hb1 : 1 ≤ b := by omega
      have heven_block : ∀ j < b, (intShortcut^[a + j] (intShortcut^[start] x₀)) % 2 = 0 := by
        intro j hj
        rw [← Function.iterate_add_apply, show a + j + start = e + j by omega]
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact he_spec.2
        · by_contra hno
          exact Nat.find_min hrem_odd (by omega : e + j < f)
            ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hno⟩
      have hcb := block_circuit_bounds
        (fun h0 => hC.zero_not_mem (h0 ▸ intShortcut_iter_mem hC.closed hx₀ start))
        (by
          intro hneg1
          apply hne
          have hiter := cycle_eq_image_range hC hx₀
          -- If `intShortcut^[start] x₀ = -1`, then its orbit collapses to `{-1}`
          have hmem_neg1 : (-1 : ℤ) ∈ C := hneg1 ▸ intShortcut_iter_mem hC.closed hx₀ start
          ext y
          constructor
          · intro hy
            obtain ⟨k, _, rfl⟩ := hC.transitive (-1) hmem_neg1 y hy
            have hfix : ∀ t : ℕ, intShortcut^[t] (-1) = -1 := by
              intro t
              induction t with
              | zero => rfl
              | succ t iht => rw [Function.iterate_succ_apply', iht]; decide
            simp [hfix k]
          · intro hy; rw [Finset.mem_singleton] at hy; subst hy; exact hmem_neg1)
        ha1 hb1 hodd_block heven_block
      -- Partition `Ico start (start + len)` into `Ico start f` and `Ico f (start + len)`:
      have hlen_rem : 1 ≤ start + len - f := by omega
      have ih_rem := ih (start + len - f) (by omega) f (by omega) hlen_rem hf_spec.2
        (by simpa [show f + (start + len - f) - 1 = start + len - 1 by omega] using hend_even)
      dsimp only at ih_rem
      -- Count odd steps in `[start, f)`: exactly `a` (since `[start, e)` all odd, `[e, f)` all even)
      have hIco_split : Finset.Ico start (start + len) = Finset.Ico start f ∪ Finset.Ico f (start + len) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico start f) (Finset.Ico f (start + len)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_Ico] at hi1 hi2; omega
      have hodd_head : ((Finset.Ico start f).filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0)).card = a := by
        have hs : (Finset.Ico start f).filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0) =
            Finset.Ico start e := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨hi1, hi2⟩, hio⟩
            refine ⟨hi1, ?_⟩
            by_contra hge
            have hlt_f : i < f := hi2
            by_cases hie : i = e
            · rw [hie] at hio; exact hio he_spec.2
            · exact Nat.find_min hrem_odd hlt_f ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hio⟩
          · rintro ⟨hi1, hi2⟩
            refine ⟨⟨hi1, by omega⟩, ?_⟩
            rcases eq_or_lt_of_le hi1 with rfl | hgt
            · exact hst_odd
            · exact he_min i hi2 hgt
        rw [hs, Nat.card_Ico]
      have hdesc_head : ((Finset.Ico start f).filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0 ∧
          (intShortcut^[i + 1] x₀) % 2 = 0)).card = 1 := by
        have hs : (Finset.Ico start f).filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0 ∧
            (intShortcut^[i + 1] x₀) % 2 = 0) = {e - 1} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hi1, hi2⟩, hio, hino⟩
            by_contra hne_e
            have hi_lt : i < e - 1 ∨ e ≤ i := by omega
            rcases hi_lt with hlt | hge
            · exact he_min (i + 1) (by omega) (by omega) hino
            · rcases eq_or_lt_of_le hge with rfl | hgt
              · exact hio he_spec.2
              · exact Nat.find_min hrem_odd hi2 ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hio⟩
          · intro h_eq
            subst h_eq
            refine ⟨⟨by omega, by omega⟩, ?_, by simpa [show e - 1 + 1 = e by omega] using he_spec.2⟩
            rcases eq_or_lt_of_le (show start ≤ e - 1 by omega) with heq | hgt
            · rw [← heq]; exact hst_odd
            · exact he_min (e - 1) (by omega) hgt
        rw [hs, Finset.card_singleton]
      have hodd_sum : (Finset.Ico start (start + len) |>.filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0)).card =
          a + ((Finset.Ico f (start + len)).filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0)).card := by
        rw [hIco_split, Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          hodd_head]
      have hdesc_sum : (Finset.Ico start (start + len) |>.filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0 ∧
          (intShortcut^[i + 1] x₀) % 2 = 0)).card =
          1 + ((Finset.Ico f (start + len)).filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0 ∧
          (intShortcut^[i + 1] x₀) % 2 = 0)).card := by
        rw [hIco_split, Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          hdesc_head]
      have hrem_f : f + (start + len - f) = start + len := by omega
      rw [hrem_f] at ih_rem
      set oddRem := ((Finset.Ico f (start + len)).filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0)).card
      set descRem := ((Finset.Ico f (start + len)).filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0 ∧
        (intShortcut^[i + 1] x₀) % 2 = 0)).card
      set M_st : ℝ := (((intShortcut^[start] x₀).natAbs + 1 : ℕ) : ℝ)
      set θ : ℝ := Real.log 3 / Real.log 2
      have hθ : 1 < θ := real_log_three_div_two_gt_one
      have hM_ge2 : 2 ≤ M_st := by
        have hpos_st : 1 ≤ (intShortcut^[start] x₀).natAbs :=
          Int.natAbs_pos.mpr (fun h0 => hC.zero_not_mem (h0 ▸ intShortcut_iter_mem hC.closed hx₀ start))
        dsimp [M_st]
        exact_mod_cast (by omega : 2 ≤ (intShortcut^[start] x₀).natAbs + 1)
      have hlogM : 0 < Real.log M_st := Real.log_pos (by linarith)
      have h2a_log : (a : ℝ) * Real.log 2 ≤ Real.log M_st := by
        have h2aR : (2 : ℝ) ^ a ≤ M_st := by
          dsimp [M_st]
          exact_mod_cast hcb.1
        calc (a : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ a) := (Real.log_pow 2 a).symm
          _ ≤ Real.log M_st := Real.log_le_log (by positivity) h2aR
      have hf_eq : intShortcut^[f] x₀ = intShortcut^[a + b] (intShortcut^[start] x₀) := by
        rw [← Function.iterate_add_apply, show a + b + start = f by omega]
      have hMf_log : Real.log (((intShortcut^[f] x₀).natAbs + 1 : ℕ) : ℝ) ≤ θ * Real.log M_st := by
        rw [hf_eq]
        have hposf : (0 : ℝ) < (((intShortcut^[a + b] (intShortcut^[start] x₀)).natAbs + 1 : ℕ) : ℝ) := by
          positivity
        have hcb2 : (((intShortcut^[a + b] (intShortcut^[start] x₀)).natAbs + 1 : ℕ) : ℝ) ≤ M_st ^ θ := by
          push_cast; exact hcb.2
        calc Real.log (((intShortcut^[a + b] (intShortcut^[start] x₀)).natAbs + 1 : ℕ) : ℝ)
            ≤ Real.log (M_st ^ θ) := Real.log_le_log hposf hcb2
          _ = θ * Real.log M_st := Real.log_rpow (by linarith) _
      have hpow_le_desc : θ ^ (descRem - 1 + 1) = θ ^ descRem := by
        congr 1; omega
      have ha_bound : (a : ℝ) * Real.log 2 ≤ θ ^ descRem * Real.log M_st := by
        calc (a : ℝ) * Real.log 2 ≤ 1 * Real.log M_st := by linarith
          _ ≤ θ ^ descRem * Real.log M_st :=
              mul_le_mul_of_nonneg_right (one_le_pow₀ hθ.le) hlogM.le
      have hrem_bound : (oddRem : ℝ) * Real.log 2 ≤
          (descRem : ℝ) * θ ^ descRem * Real.log M_st := by
        calc (oddRem : ℝ) * Real.log 2
            ≤ (descRem : ℝ) * θ ^ (descRem - 1) *
                Real.log (((intShortcut^[f] x₀).natAbs + 1 : ℕ) : ℝ) := ih_rem.2
          _ ≤ (descRem : ℝ) * θ ^ (descRem - 1) * (θ * Real.log M_st) := by
              refine mul_le_mul_of_nonneg_left hMf_log (by positivity)
          _ = (descRem : ℝ) * (θ ^ (descRem - 1) * θ) * Real.log M_st := by ring
          _ = (descRem : ℝ) * θ ^ descRem * Real.log M_st := by
              rw [← pow_succ, show descRem - 1 + 1 = descRem by omega]
      rw [hodd_sum, hdesc_sum]
      refine ⟨by omega, ?_⟩
      push_cast
      rw [show (1 + descRem - 1 : ℕ) = descRem by omega]
      linarith
    · -- No odd index in `[e, start + len)`: this is the FINAL block `[start, start + len)`!
      push Not at hrem_odd
      set b := start + len - e
      have hb1 : 1 ≤ b := by omega
      have heven_block : ∀ j < b, (intShortcut^[a + j] (intShortcut^[start] x₀)) % 2 = 0 := by
        intro j hj
        rw [← Function.iterate_add_apply, show a + j + start = e + j by omega]
        exact hrem_odd (e + j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hcb := block_circuit_bounds
        (fun h0 => hC.zero_not_mem (h0 ▸ intShortcut_iter_mem hC.closed hx₀ start))
        (by
          intro hneg1
          apply hne
          have hmem_neg1 : (-1 : ℤ) ∈ C := hneg1 ▸ intShortcut_iter_mem hC.closed hx₀ start
          ext y
          constructor
          · intro hy
            obtain ⟨k, _, rfl⟩ := hC.transitive (-1) hmem_neg1 y hy
            have hfix : ∀ t : ℕ, intShortcut^[t] (-1) = -1 := by
              intro t
              induction t with
              | zero => rfl
              | succ t iht => rw [Function.iterate_succ_apply', iht]; decide
            simp [hfix k]
          · intro hy; rw [Finset.mem_singleton] at hy; subst hy; exact hmem_neg1)
        ha1 hb1 hodd_block heven_block
      have hodd_all : ((Finset.Ico start (start + len)).filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0)).card = a := by
        have hs : (Finset.Ico start (start + len)).filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0) =
            Finset.Ico start e := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨hi1, hi2⟩, hio⟩
            refine ⟨hi1, ?_⟩
            by_contra hge
            exact hio (hrem_odd i (Finset.mem_Ico.mpr ⟨by omega, hi2⟩))
          · rintro ⟨hi1, hi2⟩
            refine ⟨⟨hi1, by omega⟩, ?_⟩
            rcases eq_or_lt_of_le hi1 with rfl | hgt
            · exact hst_odd
            · exact he_min i hi2 hgt
        rw [hs, Nat.card_Ico]
      have hdesc_all : ((Finset.Ico start (start + len)).filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0 ∧
          (intShortcut^[i + 1] x₀) % 2 = 0)).card = 1 := by
        have hs : (Finset.Ico start (start + len)).filter (fun i => (intShortcut^[i] x₀) % 2 ≠ 0 ∧
            (intShortcut^[i + 1] x₀) % 2 = 0) = {e - 1} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hi1, hi2⟩, hio, hino⟩
            by_contra hne_e
            have hi_lt : i < e - 1 ∨ e ≤ i := by omega
            rcases hi_lt with hlt | hge
            · exact he_min (i + 1) (by omega) (by omega) hino
            · exact hio (hrem_odd i (Finset.mem_Ico.mpr ⟨hge, hi2⟩))
          · intro h_eq
            subst h_eq
            refine ⟨⟨by omega, by omega⟩, ?_, by simpa [show e - 1 + 1 = e by omega] using he_spec.2⟩
            rcases eq_or_lt_of_le (show start ≤ e - 1 by omega) with heq | hgt
            · rw [← heq]; exact hst_odd
            · exact he_min (e - 1) (by omega) hgt
        rw [hs, Finset.card_singleton]
      rw [hodd_all, hdesc_all]
      refine ⟨le_rfl, ?_⟩
      simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
      have h2aR : (2 : ℝ) ^ a ≤ ((intShortcut^[start] x₀).natAbs + 1 : ℕ) := by
        exact_mod_cast hcb.1
      calc (a : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ a) := (Real.log_pow 2 a).symm
        _ ≤ Real.log (((intShortcut^[start] x₀).natAbs + 1 : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) h2aR
  -- Apply `hseg` to `[0, S)`:
  have hfull := hseg S 0 (by omega) hS1 hodd₀ (by simpa using hpred_even)
  dsimp only at hfull
  rw [zero_add, Nat.Ico_zero_eq_range] at hfull
  have himg : (Finset.range S).image (fun i => intShortcut^[i] x₀) = C :=
    (cycle_eq_image_range hC hx₀).symm
  have hodd_eq := hodd_count (Finset.range S) le_rfl
  have hdesc_eq := hdesc_count (Finset.range S) le_rfl
  rw [himg] at hodd_eq hdesc_eq
  have hodd_flt : (oddPart C).filter (fun y => y ∈ C) = oddPart C :=
    Finset.filter_true_of_mem (fun y hy => oddPart_subset C hy)
  have hdesc_flt : (descentPart C).filter (fun y => y ∈ C) = descentPart C :=
    Finset.filter_true_of_mem (fun y hy => oddPart_subset C (descentPart_subset_oddPart C hy))
  rw [hodd_flt] at hodd_eq
  rw [hdesc_flt] at hdesc_eq
  rw [hodd_eq, hdesc_eq] at hfull
  simpa using hfull

/-! ### Elementary Rational Bounds for `θ = log 3 / log 2` and `exp(1)` -/

private lemma exp_one_gt_163_div_60 : (163 / 60 : ℝ) < Real.exp 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 7
  have hrat : (163 / 60 : ℝ) < ∑ i ∈ Finset.range 7, (1 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hrat hsum

private lemma nat_3_41_lt_2_65 : (3 : ℕ) ^ 41 < 2 ^ 65 := by norm_num

private lemma theta_lt_65_div_41 : Real.log 3 / Real.log 2 < (65 / 41 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog2]
  have hcast : ((3 ^ 41 : ℕ) : ℝ) < ((2 ^ 65 : ℕ) : ℝ) := Nat.cast_lt.mpr nat_3_41_lt_2_65
  have hpos : (0 : ℝ) < ((3 ^ 41 : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hlog := Real.log_lt_log hpos hcast
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

set_option exponentiation.threshold 500 in
private lemma two_mul_log_theta_lt_13_div_14 :
    2 * Real.log (Real.log 3 / Real.log 2) < (13 / 14 : ℝ) := by
  have hθ_pos : 0 < Real.log 3 / Real.log 2 :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hlt1 : Real.log (Real.log 3 / Real.log 2) < Real.log (65 / 41 : ℝ) :=
    Real.log_lt_log hθ_pos theta_lt_65_div_41
  have hpow28 : ((65 / 41 : ℝ) ^ 28) < ((163 / 60 : ℝ) ^ 13) := by norm_num
  have hexp13 : ((163 / 60 : ℝ) ^ 13) < Real.exp 13 := by
    have h := pow_lt_pow_left₀ exp_one_gt_163_div_60 (by positivity) (by decide : 13 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    simpa using h
  have hlog28 : Real.log (((65 / 41 : ℝ) ^ 28)) < 13 := by
    rw [Real.log_lt_iff_lt_exp (pow_pos (by norm_num) 28)]
    exact lt_trans hpow28 hexp13
  rw [Real.log_pow] at hlog28
  push_cast at hlog28
  linarith [hlt1]

set_option exponentiation.threshold 500 in
private lemma nat_1664_pow28_le_two300 : (1664 : ℕ) ^ 28 ≤ 2 ^ 300 := by
  have h7 : (1664 : ℕ) ^ 7 ≤ 2 ^ 75 := by norm_num
  have h7_4 := Nat.pow_le_pow_left h7 4
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h7_4
  exact h7_4

set_option exponentiation.threshold 500 in
private lemma log_div_rpow_28_le {x : ℝ} (hx : ((2 ^ 300 : ℕ) : ℝ) ≤ x) :
    Real.log x ≤ (1 / 6 : ℝ) * x ^ (1 / 28 : ℝ) := by
  have h2_300_pos : (0 : ℝ) < ((2 ^ 300 : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  set t : ℝ := x / ((2 ^ 300 : ℕ) : ℝ)
  have ht1 : 1 ≤ t := (le_div_iff₀ h2_300_pos).mpr (by linarith)
  have h2pow : (1664 : ℝ) ≤ (((2 ^ 300 : ℕ) : ℝ)) ^ (1 / 28 : ℝ) := by
    have h1 : (1664 : ℝ) ^ (28 : ℕ) ≤ ((2 ^ 300 : ℕ) : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr nat_1664_pow28_le_two300
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    have h2 := Real.rpow_le_rpow (pow_pos (by norm_num) 28).le h1 (by norm_num : (0 : ℝ) ≤ 1 / 28)
    rw [← Real.rpow_natCast (1664 : ℝ) 28, ← Real.rpow_mul (by norm_num)] at h2
    have hexp : ((28 : ℕ) : ℝ) * (1 / 28 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h2
    exact h2
  have hx_eq : x = ((2 ^ 300 : ℕ) : ℝ) * t :=
    (mul_div_cancel₀ x h2_300_pos.ne').symm
  have hlogt : Real.log t ≤ 28 * t ^ (1 / 28 : ℝ) := by
    have ht_pos : 0 < t := by linarith
    have h1 : Real.log (t ^ (1 / 28 : ℝ)) ≤ t ^ (1 / 28 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos _)
    rw [Real.log_rpow ht_pos] at h1
    linarith
  have hlog2 : Real.log 2 < (7 / 10 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp7 : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 7 := by
      have hrat : (2 : ℝ) ^ 10 < (163 / 60 : ℝ) ^ 7 := by norm_num
      exact lt_trans hrat (pow_lt_pow_left₀ exp_one_gt_163_div_60 (by positivity) (by decide))
    rw [← Real.exp_nat_mul] at hexp7
    have h7 : (2 : ℝ) ^ 10 < (Real.exp (7 / 10 : ℝ)) ^ 10 := by
      rw [← Real.exp_nat_mul]
      simpa [show (10 : ℝ) * (7 / 10) = 7 by norm_num] using hexp7
    exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le h7
  have hlog_x : Real.log x = 300 * Real.log 2 + Real.log t := by
    rw [hx_eq, Real.log_mul h2_300_pos.ne' (by linarith), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    ring
  have ht_rpow1 : 1 ≤ t ^ (1 / 28 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
  have hrpow_x : x ^ (1 / 28 : ℝ) = (((2 ^ 300 : ℕ) : ℝ)) ^ (1 / 28 : ℝ) * t ^ (1 / 28 : ℝ) := by
    rw [hx_eq, Real.mul_rpow h2_300_pos.le (by linarith)]
  have h1664t : 1664 * t ^ (1 / 28 : ℝ) ≤ x ^ (1 / 28 : ℝ) := by
    rw [hrpow_x]
    exact mul_le_mul_of_nonneg_right h2pow (by positivity)
  linarith [show 300 * Real.log 2 + Real.log t ≤ 210 * t ^ (1 / 28 : ℝ) + 28 * t ^ (1 / 28 : ℝ) by
    nlinarith]

set_option exponentiation.threshold 500 in
/-- **Brox Theorem 1.1 (Explicit `κ = 14` Cutoff):** Any `ℤ`-cycle `C` satisfying
`(descentPart C).card < 2 * Real.log (oddPart C).card` has `(oddPart C).card < 2 ^ 300`. -/
theorem brox_odd_card_lt_of_descents_lt_two_log {C : Finset ℤ} (hC : IsIntShortcutCycle C)
    (hdesc : ((descentPart C).card : ℝ) < 2 * Real.log ((oddPart C).card : ℝ)) :
    (oddPart C).card < 2 ^ 300 := by
  by_contra hge
  have hK300 : 2 ^ 300 ≤ (oddPart C).card := by omega
  have hne : C ≠ {-1} := by
    intro h_eq
    subst h_eq
    have : (oddPart ({-1} : Finset ℤ)).card = 1 := by decide
    omega
  obtain ⟨x₀, hx₀odd, hmin⟩ := exists_min_abs_mem_oddPart hC
  have hx₀ : x₀ ∈ C := oddPart_subset C hx₀odd
  have hkappa := min_abs_add_one_le_kappa14 hC hne hx₀ hmin
  obtain ⟨hd1, hcirc⟩ := descent_circuit_bound hC hne hx₀ hmin
  set K : ℕ := (oddPart C).card
  set δ : ℕ := (descentPart C).card
  set θ : ℝ := Real.log 3 / Real.log 2
  have hK1 : 1 ≤ K := Finset.card_pos.mpr (oddPart_nonempty hC)
  have hK_real : ((2 ^ 300 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK300
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hθ_gt1 : 1 < θ := real_log_three_div_two_gt_one
  have hlogM_le : Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤
      Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
    have hpos1 : (0 : ℝ) < ((x₀.natAbs + 1 : ℕ) : ℝ) := by positivity
    have hle1 : ((x₀.natAbs + 1 : ℕ) : ℝ) ≤ ((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15 := by
      exact_mod_cast hkappa
    calc Real.log ((x₀.natAbs + 1 : ℕ) : ℝ)
        ≤ Real.log (((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15) := Real.log_le_log hpos1 hle1
      _ = Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          push_cast; ring
  have hθ_pow : θ ^ (δ - 1) * θ ≤ (K : ℝ) ^ (13 / 14 : ℝ) := by
    have hpow_eq : θ ^ (δ - 1) * θ = θ ^ δ := by
      rw [← pow_succ, show δ - 1 + 1 = δ by omega]
    rw [hpow_eq, ← Real.rpow_natCast θ δ]
    have h1 : θ ^ (δ : ℝ) ≤ θ ^ (2 * Real.log (K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hθ_gt1.le hdesc.le
    have h2 : θ ^ (2 * Real.log (K : ℝ)) = (K : ℝ) ^ (2 * Real.log θ) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hK_pos]
      congr 1; ring
    have h3 : (K : ℝ) ^ (2 * Real.log θ) ≤ (K : ℝ) ^ (13 / 14 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge1 two_mul_log_theta_lt_13_div_14.le
    exact le_trans h1 (le_trans (le_of_eq h2) h3)
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp_lt : Real.exp 1 < (11 / 4 : ℝ) := by
      have h := Real.exp_one_lt_d9
      linarith
    linarith
  have hK_split : (K : ℝ) = (K : ℝ) ^ (13 / 14 : ℝ) * (K : ℝ) ^ (1 / 14 : ℝ) := by
    rw [← Real.rpow_add hK_pos]
    norm_num
  have hK_14_eq : (K : ℝ) ^ (1 / 14 : ℝ) = ((K : ℝ) ^ (1 / 28 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast ((K : ℝ) ^ (1 / 28 : ℝ)) 2, ← Real.rpow_mul hK_pos.le]
    norm_num
  have hlogK_28 := log_div_rpow_28_le hK_real
  have hlog10_le : Real.log ((10 ^ 61 : ℕ) : ℝ) ≤ 147 := by
    have hlog10 : Real.log (10 : ℝ) < (24 / 10 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := pow_lt_pow_left₀ exp_one_gt_163_div_60 (by positivity) (by decide : 12 ≠ 0)
      rw [← Real.exp_nat_mul] at h
      have h10 : ((10 : ℝ) ^ 5) < (163 / 60 : ℝ) ^ 12 := by norm_num
      have h12 : (10 : ℝ) ^ 5 < (Real.exp (24 / 10 : ℝ)) ^ 5 := by
        rw [← Real.exp_nat_mul]
        simpa [show (5 : ℝ) * (24 / 10) = 12 by norm_num] using lt_trans h10 h
      exact lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le h12
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    linarith [hlog10]
  have h28_ge : (1664 : ℝ) ≤ (K : ℝ) ^ (1 / 28 : ℝ) := by
    have h1 : (1664 : ℝ) ^ (28 : ℕ) ≤ (K : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr (le_trans nat_1664_pow28_le_two300 hK300)
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    have h2 := Real.rpow_le_rpow (pow_pos (by norm_num) 28).le h1 (by norm_num : (0 : ℝ) ≤ 1 / 28)
    rw [← Real.rpow_natCast (1664 : ℝ) 28, ← Real.rpow_mul (by norm_num)] at h2
    have hexp : ((28 : ℕ) : ℝ) * (1 / 28 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h2
    exact h2
  have hM_total : Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤ (26 / 10 : ℝ) * (K : ℝ) ^ (1 / 28 : ℝ) := by
    linarith
  have hstep1 : (K : ℝ) * Real.log 3 ≤
      (δ : ℝ) * (θ ^ (δ - 1) * θ) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hcirc (by positivity : 0 ≤ θ)
    have hLHS : (K : ℝ) * Real.log 2 * θ = (K : ℝ) * Real.log 3 := by
      dsimp [θ]
      field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [hLHS] at hmul
    linarith [show (δ : ℝ) * θ ^ (δ - 1) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) * θ =
        (δ : ℝ) * (θ ^ (δ - 1) * θ) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) by ring]
  have hstep2 : (K : ℝ) * 1 < (K : ℝ) * Real.log 3 :=
    mul_lt_mul_of_pos_left hlog3_gt1 hK_pos
  have hstep3 : (δ : ℝ) * (θ ^ (δ - 1) * θ) * Real.log ((x₀.natAbs + 1 : ℕ) : ℝ) ≤
      (2 * ((1 / 6 : ℝ) * (K : ℝ) ^ (1 / 28 : ℝ))) * (K : ℝ) ^ (13 / 14 : ℝ) *
        ((26 / 10 : ℝ) * (K : ℝ) ^ (1 / 28 : ℝ)) := by
    have hθ_pow_nn : 0 ≤ θ ^ (δ - 1) * θ := mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
    have h28_nn : 0 ≤ (K : ℝ) ^ (1 / 28 : ℝ) := Real.rpow_nonneg hK_pos.le _
    have h13_nn : 0 ≤ (K : ℝ) ^ (13 / 14 : ℝ) := Real.rpow_nonneg hK_pos.le _
    have hfac1 : 0 ≤ 2 * ((1 / 6 : ℝ) * (K : ℝ) ^ (1 / 28 : ℝ)) := by linarith
    refine mul_le_mul (mul_le_mul (le_trans hdesc.le (by linarith)) hθ_pow hθ_pow_nn hfac1)
      hM_total (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x₀.natAbs + 1)))
      (mul_nonneg hfac1 h13_nn)
  have hRHS_lt : (2 * ((1 / 6 : ℝ) * (K : ℝ) ^ (1 / 28 : ℝ))) * (K : ℝ) ^ (13 / 14 : ℝ) *
      ((26 / 10 : ℝ) * (K : ℝ) ^ (1 / 28 : ℝ)) =
      (13 / 15 : ℝ) * ((K : ℝ) ^ (13 / 14 : ℝ) * ((K : ℝ) ^ (1 / 28 : ℝ)) ^ 2) := by
    ring
  rw [hRHS_lt, ← hK_14_eq, ← hK_split] at hstep3
  have hK_lt : (K : ℝ) * 1 < (13 / 15 : ℝ) * (K : ℝ) := lt_of_lt_of_le hstep2 (le_trans hstep1 hstep3)
  linarith [hK_pos]

/-- **Brox Theorem 1.1:** Only finitely many `ℤ`-cycles satisfy `δ(Γ) < 2 * log |Γ|`. -/
theorem brox_finite_cycles_descents_lt_two_log :
    {C : Finset ℤ | IsIntShortcutCycle C ∧
      ((descentPart C).card : ℝ) < 2 * Real.log ((oddPart C).card : ℝ)}.Finite := by
  refine (finite_intShortcut_cycles_odd_le (2 ^ 300)).subset ?_
  rintro C ⟨hC, hdesc⟩
  exact ⟨hC, le_of_lt (brox_odd_card_lt_of_descents_lt_two_log hC hdesc)⟩

/-- **Brox Corollary 1.2:** For every `ν : ℕ`, only finitely many `ℤ`-cycles have at most `ν` descents. -/
theorem brox_finite_cycles_descents_le (ν : ℕ) :
    {C : Finset ℤ | IsIntShortcutCycle C ∧ (descentPart C).card ≤ ν}.Finite := by
  refine ((brox_finite_cycles_descents_lt_two_log).union
    (finite_intShortcut_cycles_odd_le (2 ^ (ν + 1)))).subset ?_
  rintro C ⟨hC, hle⟩
  by_cases hK : (oddPart C).card ≤ 2 ^ (ν + 1)
  · right; exact ⟨hC, hK⟩
  · left
    refine ⟨hC, ?_⟩
    have hgt : 2 ^ (ν + 1) < (oddPart C).card := by omega
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h21 : 1 < 2 * Real.log 2 := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (Real.exp_pos 1) (by norm_num [he4])
          _ = 2 * Real.log 2 := by rw [Real.log_pow]; ring
      linarith
    have h2 : ((2 ^ (ν + 1) : ℕ) : ℝ) < ((oddPart C).card : ℝ) := by exact_mod_cast hgt
    have hlogK : ((ν : ℝ) + 1) * (1 / 2 : ℝ) < Real.log ((oddPart C).card : ℝ) := by
      calc ((ν : ℝ) + 1) * (1 / 2 : ℝ) < ((ν + 1 : ℕ) : ℝ) * Real.log 2 := by
            push_cast; nlinarith
        _ = Real.log ((2 : ℝ) ^ (ν + 1)) := (Real.log_pow 2 (ν + 1)).symm
        _ < Real.log ((oddPart C).card : ℝ) := Real.log_lt_log (by positivity) (by push_cast at h2; exact h2)
    have hnuR : ((descentPart C).card : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hle
    linarith

/-! ## 6. Concrete Cycles, 4-Foil Contrasts, and Non-Vacuity Witnesses -/

theorem positive_cycle_1_2 : IsIntShortcutCycle ({1, 2} : Finset ℤ) where
  nonempty := ⟨1, by decide⟩
  zero_not_mem := by decide
  closed := by
    intro x hx
    rcases (by simpa using hx : x = 1 ∨ x = 2) with rfl | rfl <;> decide
  transitive := by
    intro x hx y hy
    rcases (by simpa using hx : x = 1 ∨ x = 2) with rfl | rfl <;>
      rcases (by simpa using hy : y = 1 ∨ y = 2) with rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, rfl⟩

theorem negative_cycle_neg1 : IsIntShortcutCycle ({-1} : Finset ℤ) where
  nonempty := ⟨-1, by decide⟩
  zero_not_mem := by decide
  closed := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    decide
  transitive := by
    intro x hx y hy
    rw [Finset.mem_singleton] at hx hy
    subst hx; subst hy
    exact ⟨0, by decide, rfl⟩

theorem negative_cycle_5_7_10 : IsIntShortcutCycle ({-5, -7, -10} : Finset ℤ) where
  nonempty := ⟨-5, by decide⟩
  zero_not_mem := by decide
  closed := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  transitive := by
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, rfl⟩

/-- Foil 2 (`ℚ` / `ℤ[1/6]` contrast): infinitely many distinct 1-descent rational cycles exist on `ℚ`,
parameterized by `x₀(a) = (3^a - 2^a) / (2^(2a) - 3^a)` (`a ≥ 2`, denominator `> 1` prime to `6`). -/
theorem rational_one_descent_cycle_infinite (a : ℕ) (ha : 2 ≤ a) :
    let d : ℤ := (2 : ℤ) ^ (2 * a) - (3 : ℤ) ^ a
    0 < d ∧ 0 < (3 : ℤ) ^ a - (2 : ℤ) ^ a ∧
      ((2 : ℤ) ^ (2 * a) * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) =
        (3 : ℤ) ^ a * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) + d * ((3 : ℤ) ^ a - (2 : ℤ) ^ a)) := by
  dsimp only
  have h23 : (3 : ℤ) ^ a < (2 : ℤ) ^ (2 * a) := by
    have : (2 : ℤ) ^ (2 * a) = (4 : ℤ) ^ a := by rw [pow_mul]; ring
    rw [this]
    exact pow_lt_pow_left₀ (by decide) (by decide) (by omega)
  have h32 : (2 : ℤ) ^ a < (3 : ℤ) ^ a :=
    pow_lt_pow_left₀ (by decide) (by decide) (by omega)
  refine ⟨by omega, by omega, by ring⟩

/-- Foil 3 (`5n + 1` slope break): replacing multiplier `3` by `5` breaks `2 * log(log q / log 2) < 1`,
since `2 * log(log 5 / log 2) > 1` (`(log 5 / log 2)^2 > e`). -/
theorem five_n_plus_one_brox_exponent_gt_one :
    1 < 2 * Real.log (Real.log 5 / Real.log 2) := by
  have h5_gt : (2 : ℝ) ^ 9 < (5 : ℝ) ^ 4 := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ 9) < Real.log ((5 : ℝ) ^ 4) := Real.log_lt_log (by positivity) h5_gt
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hθ5 : (9 / 4 : ℝ) < Real.log 5 / Real.log 2 := by
    rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
    linarith
  have hpow : Real.exp 1 < (9 / 4 : ℝ) ^ 2 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hlogpow : 1 < Real.log ((9 / 4 : ℝ) ^ 2) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact hpow
  rw [Real.log_pow] at hlogpow
  push_cast at hlogpow
  have hlt := Real.log_lt_log (by positivity) hθ5
  linarith

/-- Non-vacuity above `2 ^ 27`: `2 ^ 28 > 2 ^ 27` (`2 ^ 27 = 134217728`), and `{1, 2}` witnesses
`IsIntShortcutCycle` and `brox_odd_card_lt_of_descents_lt_two_log`'s `{-5, -7, -10}` hypothesis
(`1 < 2 * log 2`) cleanly holds alongside the `2 ^ 300` cutoff! -/
example : 134217728 = 2 ^ 27 ∧ 2 ^ 27 < 2 ^ 28 ∧
    ((descentPart ({-5, -7, -10} : Finset ℤ)).card : ℝ) <
      2 * Real.log ((oddPart ({-5, -7, -10} : Finset ℤ)).card : ℝ) ∧
    (oddPart ({-5, -7, -10} : Finset ℤ)).card < 2 ^ 300 := by
  refine ⟨rfl, by decide, ?_, brox_odd_card_lt_of_descents_lt_two_log negative_cycle_5_7_10 ?_⟩
  all_goals
    have hd : (descentPart ({-5, -7, -10} : Finset ℤ)).card = 1 := by decide
    have ho : (oddPart ({-5, -7, -10} : Finset ℤ)).card = 2 := by decide
    rw [hd, ho]
    push_cast
    have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (Real.exp_pos 1) (by norm_num [he4])
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; ring

end CollatzAnalytic.BroxFewDescentsCycles
