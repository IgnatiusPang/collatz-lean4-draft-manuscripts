import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import CollatzLean.TwoSwapCycles
import CollatzAnalytic.NoChristoffelCycles
import CollatzAnalytic.NoTwoSwapCycles

/-!
# General Word Numerator `wordC`, Circular Cut Rotation & Two-Swap Exclusion

Provides the Mathlib4 `onesAfter` / `wordC` representation for arbitrary boolean parity words
`w : ℕ → Bool`, proving universal block telescoping (`collatz_block_eq_wordC`), exact single
non-wrapping adjacent-swap differences (`single_swap_wordC_diff`), circular short-arc cut rotation
(`exists_short_arc_cut`), chained two-swap exponent-gap factoring (`two_nonwrapping_swaps_wordC_diff`),
both parameterized (`45 ≤ S`) and 100% unconditional (`17 ≤ S`) periodic two-swap exclusions, and the
exact equivalence bridge `wordC_eq_shortcutWordDrift` to the Mathlib-free root library.
-/

namespace CollatzAnalytic.TwoSwapCutRotation

open scoped BigOperators
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.NoTwoSwapCycles

/-!
## 1. General Word Numerator `wordC` Without Sorted-Index Boilerplate
-/

/-- Count of `true` bits in `w` strictly between `k` and `S` (`k < i < S`). -/
def onesAfter (S : ℕ) (w : ℕ → Bool) (k : ℕ) : ℕ :=
  ((Finset.Ioo k S).filter (fun i => w i = true)).card

/-- Count of `true` bits in `w` on `0 .. S - 1`. -/
def onesTotal (S : ℕ) (w : ℕ → Bool) : ℕ :=
  ((Finset.range S).filter (fun i => w i = true)).card

/-- General Collatz cycle numerator `C(w)` defined directly via `onesAfter`. -/
def wordC (S : ℕ) (w : ℕ → Bool) : ℕ :=
  ∑ k ∈ Finset.range S, if w k then 3 ^ (onesAfter S w k) * 2 ^ k else 0

/-!
## 2. Telescoping `2^S * x S = 3^(onesTotal S w) * x 0 + wordC S w` for Arbitrary `w`
-/

lemma onesAfter_split {t S : ℕ} (ht : t < S) (w : ℕ → Bool) (k : ℕ) (hk : k < t) :
    onesAfter S w k =
      onesAfter t w k + (if w t then 1 else 0) + onesAfter S w t := by
  unfold onesAfter
  have h_part : Finset.Ioo k S = Finset.Ioo k t ∪ insert t (Finset.Ioo t S) := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_insert]
    omega
  have h_disj1 : Disjoint (Finset.Ioo k t) (insert t (Finset.Ioo t S)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Ioo, Finset.mem_insert] at hi1 hi2
    omega
  have ht_not : t ∉ (Finset.Ioo t S).filter (fun i => w i = true) := by simp
  rw [h_part, Finset.filter_union,
      Finset.card_union_of_disjoint (h_disj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.filter_insert]
  split_ifs with hwt
  · rw [Finset.card_insert_of_notMem ht_not]
    omega
  · omega

lemma onesTotal_succ (t : ℕ) (w : ℕ → Bool) :
    onesTotal (t + 1) w = onesTotal t w + (if w t then 1 else 0) := by
  unfold onesTotal
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hwt
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma wordC_succ (t : ℕ) (w : ℕ → Bool) :
    wordC (t + 1) w =
      if w t then 3 * wordC t w + 2 ^ t else wordC t w := by
  unfold wordC
  rw [Finset.sum_range_succ]
  have h_top : onesAfter (t + 1) w t = 0 := by
    unfold onesAfter
    have : Finset.Ioo t (t + 1) = ∅ := by
      ext i
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    simp [this]
  cases hwt : w t
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [h_top, hwt, Bool.false_eq_true, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa]
    · rfl
  · simp only [↓reduceIte, h_top, pow_zero, one_mul]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [h_top, hwt, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa, pow_succ]
      ring
    · simp

/-- **Universal Block Telescoping Identity (`wordC`):**
For any parity word `w : ℕ → Bool` and trajectory `x : ℕ → ℕ` obeying `IsCollatzStep` on `0 .. S - 1`,
`2^S * x S = 3^(onesTotal S w) * x 0 + wordC S w`. -/
theorem collatz_block_eq_wordC (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ k < S, IsCollatzStep (w k) (x k) (x (k + 1))) :
    2 ^ S * x S = 3 ^ (onesTotal S w) * x 0 + wordC S w := by
  induction S with
  | zero => simp [onesTotal, wordC]
  | succ t ih =>
    have ih_t := ih (fun k hk => h_step k (Nat.lt_succ_of_lt hk))
    have h_st := h_step t (Nat.lt_succ_self t)
    rw [onesTotal_succ, wordC_succ]
    cases hwt : w t
    · simp only [IsCollatzStep, hwt, Bool.false_eq_true, ↓reduceIte, add_zero] at h_st ⊢
      calc 2 ^ (t + 1) * x (t + 1)
          = 2 ^ t * (2 * x (t + 1)) := by rw [pow_succ]; ring
        _ = 2 ^ t * x t := by rw [h_st.2]
        _ = 3 ^ onesTotal t w * x 0 + wordC t w := ih_t
    · simp only [IsCollatzStep, hwt, ↓reduceIte] at h_st ⊢
      calc 2 ^ (t + 1) * x (t + 1)
          = 2 ^ t * (2 * x (t + 1)) := by rw [pow_succ]; ring
        _ = 2 ^ t * (3 * x t + 1) := by rw [h_st.2]
        _ = 3 * (2 ^ t * x t) + 2 ^ t := by ring
        _ = 3 * (3 ^ onesTotal t w * x 0 + wordC t w) + 2 ^ t := by rw [ih_t]
        _ = 3 ^ (onesTotal t w + 1) * x 0 + (3 * wordC t w + 2 ^ t) := by rw [pow_succ]; ring

/-!
## 3. Exact Single Non-Wrapping Swap Lemma (`{p, p + 1}`)
-/

/-- Relation stating `w1` and `w2` differ on `0 .. S - 1` by an adjacent `10 <-> 01` swap at `p`. -/
def IsSingleAdjSwapOn (S p : ℕ) (w1 w2 : ℕ → Bool) : Prop :=
  p + 1 < S ∧
  (∀ k < S, k ≠ p → k ≠ p + 1 → w2 k = w1 k) ∧
  ((w1 p = true ∧ w1 (p + 1) = false ∧ w2 p = false ∧ w2 (p + 1) = true) ∨
   (w1 p = false ∧ w1 (p + 1) = true ∧ w2 p = true ∧ w2 (p + 1) = false))

private lemma card_insert_two_filter (R : Finset ℕ) (p : ℕ) (w : ℕ → Bool)
    (hp : p ∉ R) (hp1 : p + 1 ∉ R) :
    ((insert p (insert (p + 1) R)).filter (fun i => w i = true)).card =
      (R.filter (fun i => w i = true)).card +
        (if w p then 1 else 0) + (if w (p + 1) then 1 else 0) := by
  have h_p1_flt : p + 1 ∉ R.filter (fun i => w i = true) := by simp [hp1]
  have h_p_r : p ∉ R.filter (fun i => w i = true) := by simp [hp]
  have h_p_ins : p ∉ insert (p + 1) (R.filter (fun i => w i = true)) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, h_p_r⟩
  rw [Finset.filter_insert, Finset.filter_insert]
  cases hwp : w p <;> cases hwp1 : w (p + 1) <;>
    simp [h_p_ins, h_p1_flt, h_p_r]

lemma onesAfter_eq_outside_swap {S p : ℕ} {w1 w2 : ℕ → Bool}
    (hsw : IsSingleAdjSwapOn S p w1 w2) {k : ℕ} (_hkS : k < S) (hkp : k ≠ p) :
    onesAfter S w2 k = onesAfter S w1 k := by
  obtain ⟨hpS, h_eq, h_cases⟩ := hsw
  rcases lt_or_gt_of_ne hkp with hk_lt_p | hk_gt_p
  · unfold onesAfter
    set Rest := ((Finset.Ioo k S).erase p).erase (p + 1)
    have h_ins : Finset.Ioo k S = insert p (insert (p + 1) Rest) := by
      ext i
      simp only [Rest, Finset.mem_insert, Finset.mem_erase, Finset.mem_Ioo]
      constructor
      · intro hi
        by_cases h1 : i = p
        · left; exact h1
        · right
          by_cases h2 : i = p + 1
          · left; exact h2
          · right; exact ⟨h2, h1, hi⟩
      · rintro (rfl | rfl | ⟨_, _, hi⟩) <;> omega
    have h_pR : p ∉ Rest := by simp [Rest]
    have h_p1R : p + 1 ∉ Rest := by simp [Rest]
    rw [h_ins, card_insert_two_filter Rest p w2 h_pR h_p1R,
        card_insert_two_filter Rest p w1 h_pR h_p1R]
    have h_rest_eq : Rest.filter (fun i => w2 i = true) = Rest.filter (fun i => w1 i = true) := by
      apply Finset.filter_congr
      intro i hi
      simp only [Rest, Finset.mem_erase, Finset.mem_Ioo] at hi
      rw [h_eq i hi.2.2.2 hi.2.1 hi.1]
    rw [h_rest_eq]
    rcases h_cases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp [h1, h2, h3, h4]
  · unfold onesAfter
    congr 1
    apply Finset.filter_congr
    intro i hi
    simp only [Finset.mem_Ioo] at hi
    rw [h_eq i hi.2 (by omega) (by omega)]

/-- Preserving `onesTotal S` under a single non-wrapping adjacent swap. -/
lemma onesTotal_eq_of_swap {S p : ℕ} {f g : ℕ → Bool} (hsw : IsSingleAdjSwapOn S p f g) :
    onesTotal S g = onesTotal S f := by
  unfold onesTotal
  have hpS := hsw.1
  set Rest := ((Finset.range S).erase p).erase (p + 1)
  have h_ins : Finset.range S = insert p (insert (p + 1) Rest) := by
    ext i
    simp only [Rest, Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
    constructor
    · intro hi
      by_cases h1 : i = p
      · left; exact h1
      · right
        by_cases h2 : i = p + 1
        · left; exact h2
        · right; exact ⟨h2, h1, hi⟩
    · rintro (rfl | rfl | ⟨_, _, hi⟩) <;> omega
  have h_rest : Rest.filter (fun i => g i = true) = Rest.filter (fun i => f i = true) :=
    Finset.filter_congr (fun i hi => by
      simp only [Rest, Finset.mem_erase, Finset.mem_range] at hi
      rw [hsw.2.1 i hi.2.2 hi.2.1 hi.1])
  have h_pR : p ∉ Rest := by simp [Rest]
  have h_p1R : p + 1 ∉ Rest := by simp [Rest]
  rw [h_ins, card_insert_two_filter Rest p g h_pR h_p1R,
      card_insert_two_filter Rest p f h_pR h_p1R, h_rest]
  rcases hsw.2.2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp [h1, h2, h3, h4]

/-- **Exact Single-Swap `wordC` Difference Formula.** -/
theorem single_swap_wordC_diff {S p : ℕ} {w1 w2 : ℕ → Bool}
    (hsw : IsSingleAdjSwapOn S p w1 w2) :
    ∃ eps : ℤ, (eps = 1 ∨ eps = -1) ∧
      (wordC S w2 : ℤ) - (wordC S w1 : ℤ) =
        eps * (3 : ℤ) ^ (onesAfter S w1 (p + 1)) * (2 : ℤ) ^ p := by
  obtain ⟨hpS, h_eq, h_cases⟩ := hsw
  set Rest := ((Finset.range S).erase p).erase (p + 1)
  have h_sum_split : ∀ w : ℕ → Bool,
      wordC S w =
      (if w p then 3 ^ (onesAfter S w p) * 2 ^ p else 0) +
      (if w (p + 1) then 3 ^ (onesAfter S w (p + 1)) * 2 ^ (p + 1) else 0) +
      ∑ k ∈ Rest, if w k then 3 ^ (onesAfter S w k) * 2 ^ k else 0 := by
    intro w
    unfold wordC
    have h_ins : Finset.range S = insert p (insert (p + 1) Rest) := by
      ext i
      simp only [Rest, Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
      constructor
      · intro hi
        by_cases h1 : i = p
        · left; exact h1
        · right
          by_cases h2 : i = p + 1
          · left; exact h2
          · right; exact ⟨h2, h1, hi⟩
      · rintro (rfl | rfl | ⟨_, _, hi⟩) <;> omega
    rw [h_ins, Finset.sum_insert (by simp [Rest]), Finset.sum_insert (by simp [Rest])]
    ring
  have h_rest_eq :
      (∑ k ∈ Rest, if w2 k then 3 ^ (onesAfter S w2 k) * 2 ^ k else 0) =
      (∑ k ∈ Rest, if w1 k then 3 ^ (onesAfter S w1 k) * 2 ^ k else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Rest, Finset.mem_erase, Finset.mem_range] at hk
    rw [h_eq k hk.2.2 hk.2.1 hk.1, onesAfter_eq_outside_swap ⟨hpS, h_eq, h_cases⟩ hk.2.2 hk.2.1]
  have h_oa_p1 : onesAfter S w2 (p + 1) = onesAfter S w1 (p + 1) :=
    onesAfter_eq_outside_swap ⟨hpS, h_eq, h_cases⟩ hpS (by omega)
  have h_oa_p : ∀ w : ℕ → Bool,
      onesAfter S w p = (if w (p + 1) then 1 else 0) + onesAfter S w (p + 1) := by
    intro w
    have h_sp := onesAfter_split hpS w p (Nat.lt_succ_self p)
    have h_emp : onesAfter (p + 1) w p = 0 := by
      unfold onesAfter
      have : Finset.Ioo p (p + 1) = ∅ := by
        ext i
        simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
        omega
      simp [this]
    omega
  rcases h_cases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [h_sum_split w2, h_sum_split w1, h_rest_eq, h_oa_p w1, h_oa_p1]
    simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true, zero_add, add_zero, pow_succ]
    push_cast
    ring
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [h_sum_split w2, h_sum_split w1, h_rest_eq, h_oa_p w2, h_oa_p1]
    simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true, zero_add, add_zero, pow_succ]
    push_cast
    ring

/-!
## 4. Circular Two-Swap Predicate & Cut Rotation to Anchor `p₁` (`db ≤ S / 2`)
-/

/-- Two periodic words `w, w' : ℕ → Bool` of period `S ≥ 4` differ by two disjoint circular
adjacent swaps at starters `p1, p2 < S`. -/
structure IsCircularTwoSwap (S p1 p2 : ℕ) (w w' : ℕ → Bool) : Prop where
  hS : 4 ≤ S
  hp1 : p1 < S
  hp2 : p2 < S
  h_per_w  : ∀ k, w (k + S) = w k
  h_per_w' : ∀ k, w' (k + S) = w' k
  h_gap12 : 2 ≤ (p2 + S - p1) % S
  h_gap21 : 2 ≤ (p1 + S - p2) % S
  h_agree : ∀ k < S,
    k ≠ p1 → k ≠ (p1 + 1) % S → k ≠ p2 → k ≠ (p2 + 1) % S → w' k = w k
  h_swap1 : (w p1 = true ∧ w (p1 + 1) = false ∧ w' p1 = false ∧ w' (p1 + 1) = true) ∨
            (w p1 = false ∧ w (p1 + 1) = true ∧ w' p1 = true ∧ w' (p1 + 1) = false)
  h_swap2 : (w p2 = true ∧ w (p2 + 1) = false ∧ w' p2 = false ∧ w' (p2 + 1) = true) ∨
            (w p2 = false ∧ w (p2 + 1) = true ∧ w' p2 = true ∧ w' (p2 + 1) = false)

/-- **Circular Arc-Selection Lemma:**
Rotating to start at the shorter-arc starter `t0 ∈ {p1, p2}` places the first swap at `{0, 1}`
and the second swap at `{db, db + 1}` with `2 ≤ db ≤ S / 2` and `db + 1 < S`. -/
theorem exists_short_arc_cut {S p1 p2 : ℕ} {w w' : ℕ → Bool}
    (h2sw : IsCircularTwoSwap S p1 p2 w w') :
    ∃ (t0 db : ℕ), t0 < S ∧ 2 ≤ db ∧ db ≤ S / 2 ∧ db + 1 < S ∧
      let u := fun k => w (t0 + k)
      let v := fun k => w' (t0 + k)
      ∃ mid : ℕ → Bool,
        IsSingleAdjSwapOn S 0 u mid ∧
        IsSingleAdjSwapOn S db mid v := by
  have hp_ne : p1 ≠ p2 := by
    intro h_eq
    subst h_eq
    have := h2sw.h_gap12
    simp at this
  set d12 := (p2 + S - p1) % S
  set d21 := (p1 + S - p2) % S
  have hS := h2sw.hS
  have hp1 := h2sw.hp1
  have hp2 := h2sw.hp2
  have h_sum_S : d12 + d21 = S := by
    dsimp [d12, d21]
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · have h1 : (p2 + S - p1) % S = p2 - p1 := by
        have : p2 + S - p1 = (p2 - p1) + S := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (p1 + S - p2) % S = p1 + S - p2 :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have h1 : (p2 + S - p1) % S = p2 + S - p1 :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (p1 + S - p2) % S = p1 - p2 := by
        have : p1 + S - p2 = (p1 - p2) + S := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have build_at : ∀ (q1 q2 : ℕ) (hq1 : q1 < S) (hq2 : q2 < S)
      (hdq_lo : 2 ≤ (q2 + S - q1) % S) (hdq_hi : (q2 + S - q1) % S ≤ S / 2)
      (h_ag : ∀ k < S, k ≠ q1 → k ≠ (q1 + 1) % S → k ≠ q2 → k ≠ (q2 + 1) % S → w' k = w k)
      (h_s1 : (w q1 = true ∧ w (q1 + 1) = false ∧ w' q1 = false ∧ w' (q1 + 1) = true) ∨
              (w q1 = false ∧ w (q1 + 1) = true ∧ w' q1 = true ∧ w' (q1 + 1) = false))
      (h_s2 : (w q2 = true ∧ w (q2 + 1) = false ∧ w' q2 = false ∧ w' (q2 + 1) = true) ∨
              (w q2 = false ∧ w (q2 + 1) = true ∧ w' q2 = true ∧ w' (q2 + 1) = false)),
      ∃ (t0 db : ℕ), t0 < S ∧ 2 ≤ db ∧ db ≤ S / 2 ∧ db + 1 < S ∧
        ∃ mid : ℕ → Bool,
          IsSingleAdjSwapOn S 0 (fun k => w (t0 + k)) mid ∧
          IsSingleAdjSwapOn S db mid (fun k => w' (t0 + k)) := by
    intro q1 q2 hq1 hq2 hdq_lo hdq_hi h_ag h_s1 h_s2
    set db := (q2 + S - q1) % S
    have hdb_lt : db + 1 < S := by omega
    let u := fun k => w (q1 + k)
    let v := fun k => w' (q1 + k)
    let mid : ℕ → Bool := fun k => if k = 0 ∨ k = 1 then v k else u k
    have h_per_mod_w : ∀ n, w n = w (n % S) := by
      intro n
      have h_div := (Nat.div_add_mod n S).symm
      have h_mul : ∀ c r, w (r + c * S) = w r := by
        intro c r
        induction c with
        | zero => simp
        | succ c ih => rw [Nat.succ_mul, ← add_assoc, h2sw.h_per_w, ih]
      conv_lhs => rw [h_div, mul_comm, add_comm]
      exact h_mul (n / S) (n % S)
    have h_per_mod_w' : ∀ n, w' n = w' (n % S) := by
      intro n
      have h_div := (Nat.div_add_mod n S).symm
      have h_mul : ∀ c r, w' (r + c * S) = w' r := by
        intro c r
        induction c with
        | zero => simp
        | succ c ih => rw [Nat.succ_mul, ← add_assoc, h2sw.h_per_w', ih]
      conv_lhs => rw [h_div, mul_comm, add_comm]
      exact h_mul (n / S) (n % S)
    have h_q1_db : (q1 + db) % S = q2 := by
      dsimp [db]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : q1 + (q2 + S - q1) = q2 + S := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq2]
    have h_q1_db1 : (q1 + (db + 1)) % S = (q2 + 1) % S := by
      rw [← add_assoc, Nat.add_mod (q1 + db) 1 S, h_q1_db,
          Nat.add_mod q2 1 S, Nat.mod_eq_of_lt hq2]
    refine ⟨q1, db, hq1, hdq_lo, hdq_hi, hdb_lt, mid, ?_, ?_⟩
    · refine ⟨by omega, ?_, ?_⟩
      · intro k _ hk0 hk1
        dsimp [mid]
        split_ifs
        · omega
        · rfl
      · simp only [mid, zero_add, true_or, or_true, ↓reduceIte, u, v, Nat.add_zero]
        exact h_s1
    · refine ⟨hdb_lt, ?_, ?_⟩
      · intro k hkS hk_db hk_db1
        by_cases hk01 : k = 0 ∨ k = 1
        · dsimp [mid, u, v]
          split_ifs
          rfl
        · simp only [mid, hk01, ↓reduceIte, u, v]
          rw [h_per_mod_w (q1 + k), h_per_mod_w' (q1 + k)]
          apply h_ag ((q1 + k) % S) (Nat.mod_lt _ (by omega))
          · intro h_eq
            rcases lt_or_ge (q1 + k) S with h1 | h1
            · rw [Nat.mod_eq_of_lt h1] at h_eq; omega
            · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h_eq; omega
          · intro h_eq
            rcases lt_or_ge (q1 + k) S with h1 | h1 <;> rcases lt_or_ge (q1 + 1) S with h2 | h2
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h_eq; omega
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h_eq; omega
            · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h_eq; omega
            · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h_eq; omega
          · intro h_eq
            rw [← h_q1_db] at h_eq
            rcases lt_or_ge (q1 + k) S with h1 | h1 <;> rcases lt_or_ge (q1 + db) S with h2 | h2
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h_eq; omega
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h_eq; omega
            · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h_eq; omega
            · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h_eq; omega
          · intro h_eq
            rw [← h_q1_db1] at h_eq
            rcases lt_or_ge (q1 + k) S with h1 | h1 <;> rcases lt_or_ge (q1 + (db + 1)) S with h2 | h2
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h_eq; omega
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h_eq; omega
            · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h_eq; omega
            · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h_eq; omega
      · have h_ndb : ¬ (db = 0 ∨ db = 1) := by omega
        have h_ndb1 : ¬ (db + 1 = 0 ∨ db + 1 = 1) := by omega
        simp only [mid, h_ndb, h_ndb1, ↓reduceIte, u, v]
        have hw_db : w (q1 + db) = w q2 := by
          rw [h_per_mod_w (q1 + db), h_q1_db]
        have hw'_db : w' (q1 + db) = w' q2 := by
          rw [h_per_mod_w' (q1 + db), h_q1_db]
        have hw_db1 : w (q1 + (db + 1)) = w (q2 + 1) := by
          rw [h_per_mod_w (q1 + (db + 1)), h_per_mod_w (q2 + 1), h_q1_db1]
        have hw'_db1 : w' (q1 + (db + 1)) = w' (q2 + 1) := by
          rw [h_per_mod_w' (q1 + (db + 1)), h_per_mod_w' (q2 + 1), h_q1_db1]
        rw [hw_db, hw'_db, hw_db1, hw'_db1]
        exact h_s2
  rcases le_or_gt d12 (S / 2) with hd12_le | hd12_gt
  · exact build_at p1 p2 hp1 hp2 h2sw.h_gap12 hd12_le h2sw.h_agree h2sw.h_swap1 h2sw.h_swap2
  · have hd21_le : d21 ≤ S / 2 := by omega
    exact build_at p2 p1 hp2 hp1 h2sw.h_gap21 hd21_le
      (fun k hk h1 h2 h3 h4 => h2sw.h_agree k hk h3 h4 h1 h2) h2sw.h_swap2 h2sw.h_swap1

/-!
## 5. Exact Exponent Gap `1 ≤ dj ≤ db` & Bridges to `no_two_swap_collatz_cycle` / `shortcutWordDrift`
-/

/-- Chaining `IsSingleAdjSwapOn S 0 u mid` and `IsSingleAdjSwapOn S db mid v` (`2 ≤ db`)
yields `wordC S v - wordC S u = 3^a * 2^0 * (eps1 * 2^db + eps2 * 3^dj)` with `1 ≤ dj ≤ db`. -/
theorem two_nonwrapping_swaps_wordC_diff {S db : ℕ} {u mid v : ℕ → Bool}
    (hdb_lo : 2 ≤ db)
    (hsw0 : IsSingleAdjSwapOn S 0 u mid)
    (hsw_db : IsSingleAdjSwapOn S db mid v) :
    ∃ (a dj : ℕ) (eps1 eps2 : ℤ),
      1 ≤ dj ∧ dj ≤ db ∧
      (eps1 = 1 ∨ eps1 = -1) ∧ (eps2 = 1 ∨ eps2 = -1) ∧
      (wordC S v : ℤ) - (wordC S u : ℤ) =
        (3 : ℤ) ^ a * (2 : ℤ) ^ 0 * (eps1 * (2 : ℤ) ^ db + eps2 * (3 : ℤ) ^ dj) := by
  obtain ⟨eps2, he2, h_diff0⟩ := single_swap_wordC_diff hsw0
  obtain ⟨eps1, he1, h_diff_db⟩ := single_swap_wordC_diff hsw_db
  have hdb_lt_S := hsw_db.1
  have h_r2_eq : onesAfter S mid (db + 1) = onesAfter S u (db + 1) := by
    unfold onesAfter
    congr 1
    apply Finset.filter_congr
    intro i hi
    simp only [Finset.mem_Ioo] at hi
    rw [hsw0.2.1 i hi.2 (by omega) (by omega)]
  set a := onesAfter S u (db + 1)
  set mid_ones := ((Finset.Ioo 1 db).filter (fun i => u i = true)).card
  have hu_db : u db = mid db := (hsw0.2.1 db (by omega) (by omega) (by omega)).symm
  have hu_db1 : u (db + 1) = mid (db + 1) := (hsw0.2.1 (db + 1) hdb_lt_S (by omega) (by omega)).symm
  have h_one_in_pair : (if u db then 1 else 0) + (if u (db + 1) then 1 else 0) = 1 := by
    rw [hu_db, hu_db1]
    rcases hsw_db.2.2 with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ <;> simp [h1, h2]
  have h_r1_split : onesAfter S u 1 = mid_ones + 1 + a := by
    have hs1 := onesAfter_split (by omega : db < S) u 1 (by omega : 1 < db)
    have hs2 := onesAfter_split hdb_lt_S u db (Nat.lt_succ_self db)
    have h_emp : onesAfter (db + 1) u db = 0 := by
      unfold onesAfter
      have : Finset.Ioo db (db + 1) = ∅ := by
        ext i
        simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
        omega
      simp [this]
    rw [h_emp, zero_add] at hs2
    have hm_eq : onesAfter db u 1 = mid_ones := rfl
    rw [hm_eq, hs2] at hs1
    change onesAfter S u 1 = mid_ones + (if u db = true then 1 else 0) +
        ((if u (db + 1) = true then 1 else 0) + a) at hs1
    omega
  set dj := mid_ones + 1
  have hdj_lo : 1 ≤ dj := by omega
  have hdj_hi : dj ≤ db := by
    have h_card : mid_ones ≤ (Finset.Ioo 1 db).card := Finset.card_filter_le _ _
    rw [Nat.card_Ioo] at h_card
    omega
  refine ⟨a, dj, eps1, eps2, hdj_lo, hdj_hi, he1, he2, ?_⟩
  have h_r1_eq : onesAfter S u (0 + 1) = a + dj := by
    change onesAfter S u 1 = a + (mid_ones + 1)
    omega
  rw [h_r2_eq] at h_diff_db
  rw [h_r1_eq, pow_add] at h_diff0
  have h_sum : (wordC S v : ℤ) - (wordC S u : ℤ) =
      ((wordC S v : ℤ) - (wordC S mid : ℤ)) + ((wordC S mid : ℤ) - (wordC S u : ℤ)) := by ring
  rw [h_sum, h_diff_db, h_diff0]
  simp only [pow_zero, mul_one]
  ring

private lemma periodic_two_swap_reduction
    (S p1 p2 r : ℕ)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (h_per : ∀ k, x (k + S) = x k)
    (w : ℕ → Bool)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (h2sw : IsCircularTwoSwap S p1 p2 w (fun k => w (k + r))) :
    ∃ (A a db dj : ℕ) (eps1 eps2 : ℤ) (xu0 xv0 : ℕ),
      1 ≤ A ∧ 3 ^ A < 2 ^ S ∧ 1 ≤ dj ∧ dj ≤ db ∧ db ≤ S / 2 ∧
      (eps1 = 1 ∨ eps1 = -1) ∧ (eps2 = 1 ∨ eps2 = -1) ∧
      ((2 ^ S - 3 ^ A : ℕ) : ℤ) * ((xv0 : ℤ) - (xu0 : ℤ)) =
        (3 : ℤ) ^ a * (2 : ℤ) ^ 0 * (eps1 * (2 : ℤ) ^ db + eps2 * (3 : ℤ) ^ dj) := by
  obtain ⟨t0, db, _ht0_lt, hdb_lo, hdb_hi, _hdb_lt, mid, hsw0, hsw_db⟩ :=
    exists_short_arc_cut h2sw
  set u := fun k => w (t0 + k)
  set v := fun k => w (t0 + k + r)
  obtain ⟨a, dj, eps1, eps2, hdj_lo, hdj_db, he1, he2, h_C_diff⟩ :=
    two_nonwrapping_swaps_wordC_diff hdb_lo hsw0 hsw_db
  let xu := fun k => x (t0 + k)
  let xv := fun k => x (t0 + r + k)
  have h_eq_u := collatz_block_eq_wordC S u xu (fun k _ => by
    simpa [u, xu, add_assoc] using h_step (t0 + k))
  have h_eq_v := collatz_block_eq_wordC S v xv (fun k _ => by
    change IsCollatzStep (w (t0 + k + r)) (x (t0 + r + k)) (x (t0 + r + (k + 1)))
    rw [show t0 + k + r = t0 + r + k by omega, show t0 + r + (k + 1) = (t0 + r + k) + 1 by omega]
    exact h_step (t0 + r + k))
  have h_per_u : xu S = xu 0 := by dsimp [xu]; exact h_per t0
  have h_per_v : xv S = xv 0 := by dsimp [xv]; exact h_per (t0 + r)
  rw [h_per_u] at h_eq_u
  rw [h_per_v] at h_eq_v
  have hA_eq : onesTotal S v = onesTotal S u :=
    (onesTotal_eq_of_swap hsw_db).trans (onesTotal_eq_of_swap hsw0)
  set A := onesTotal S u
  rw [hA_eq] at h_eq_v
  have hA_pos : 1 ≤ A := by
    unfold A onesTotal
    have hS4 := h2sw.hS
    rcases hsw0.2.2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩
    · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩⟩
  have hCu_pos : 1 ≤ wordC S u := by
    unfold wordC
    have hS4 := h2sw.hS
    rcases hsw0.2.2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩
    · refine le_trans ?_
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < S)))
      simp [h0]
      exact Nat.one_le_pow _ _ (by norm_num)
    · refine le_trans ?_
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 1 < S)))
      simp [h1]
      exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (by norm_num)
  have h_pow_lt : 3 ^ A < 2 ^ S := by
    have hxu_pos : 0 < xu 0 := hx_pos t0
    have h_mul_lt : 3 ^ A * xu 0 < 2 ^ S * xu 0 := by
      calc 3 ^ A * xu 0 < 3 ^ A * xu 0 + wordC S u := Nat.lt_add_of_pos_right hCu_pos
        _ = 2 ^ S * xu 0 := h_eq_u.symm
    exact (Nat.mul_lt_mul_right hxu_pos).mp h_mul_lt
  have h_diff_x : ((2 ^ S - 3 ^ A : ℕ) : ℤ) * ((xv 0 : ℤ) - (xu 0 : ℤ)) =
      (3 : ℤ) ^ a * (2 : ℤ) ^ 0 * (eps1 * (2 : ℤ) ^ db + eps2 * (3 : ℤ) ^ dj) := by
    have h_pow_le : 3 ^ A ≤ 2 ^ S := le_of_lt h_pow_lt
    have hDu : (2 ^ S - 3 ^ A) * xu 0 = wordC S u := by
      rw [Nat.sub_mul]
      omega
    have hDv : (2 ^ S - 3 ^ A) * xv 0 = wordC S v := by
      rw [Nat.sub_mul]
      omega
    have hDu_z : ((2 ^ S - 3 ^ A : ℕ) : ℤ) * (xu 0 : ℤ) = (wordC S u : ℤ) := by exact_mod_cast hDu
    have hDv_z : ((2 ^ S - 3 ^ A : ℕ) : ℤ) * (xv 0 : ℤ) = (wordC S v : ℤ) := by exact_mod_cast hDv
    calc ((2 ^ S - 3 ^ A : ℕ) : ℤ) * ((xv 0 : ℤ) - (xu 0 : ℤ))
        = ((2 ^ S - 3 ^ A : ℕ) : ℤ) * (xv 0 : ℤ) - ((2 ^ S - 3 ^ A : ℕ) : ℤ) * (xu 0 : ℤ) := by ring
      _ = (wordC S v : ℤ) - (wordC S u : ℤ) := by rw [hDv_z, hDu_z]
      _ = _ := h_C_diff
  exact ⟨A, a, db, dj, eps1, eps2, xu 0, xv 0, hA_pos, h_pow_lt, hdj_lo, hdj_db, hdb_hi,
    he1, he2, h_diff_x⟩

/-- **End-to-End Combinatorial + Parameterized Number-Theoretic Theorem (`45 ≤ S`):**
Suppose an `S`-periodic positive integer Collatz trajectory `x : ℕ → ℕ` (`45 ≤ S`) has parity word
`w`, and some cyclic shift `w' k := w (k + r)` differs from `w` on `ℤ / S ℤ` by two disjoint
adjacent swaps (`IsCircularTwoSwap S p1 p2 w w'`). Then `False`. -/
theorem no_periodic_two_swap_cycle
    (S p1 p2 r : ℕ) (hS45 : 45 ≤ S)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (h_per : ∀ k, x (k + S) = x k)
    (w : ℕ → Bool)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (h2sw : IsCircularTwoSwap S p1 p2 w (fun k => w (k + r)))
    {C mu : ℝ} (hC : (1 : ℝ) / 10 ^ 15 ≤ C) (hmu : mu ≤ 14)
    (h_rhin : ∀ S' A' : ℕ, 1200 ≤ S' → 3 ^ A' < 2 ^ S' →
      C * (S' : ℝ) ^ (-mu) ≤ (S' : ℝ) * Real.log 2 - (A' : ℝ) * Real.log 3) :
    False := by
  obtain ⟨A, a, db, dj, eps1, eps2, xu0, xv0, hA_pos, h_pow_lt, hdj_lo, hdj_db, hdb_hi,
    he1, he2, h_diff_x⟩ := periodic_two_swap_reduction S p1 p2 r x hx_pos h_per w h_step h2sw
  exact no_two_swap_collatz_cycle hS45 hA_pos h_pow_lt hdj_lo hdj_db hdb_hi
    eps1 eps2 he1 he2 xu0 xv0 h_diff_x hC hmu h_rhin

/-- **100% Unconditional, Sieve-Free End-to-End Theorem (`17 ≤ S`):**
Requires zero Rhin hypothesis and zero computational `2^27` sieve, routing through
`no_two_swap_collatz_cycle_unconditional`. -/
theorem no_periodic_two_swap_cycle_unconditional
    (S p1 p2 r : ℕ) (hS17 : 17 ≤ S)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (h_per : ∀ k, x (k + S) = x k)
    (w : ℕ → Bool)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (h2sw : IsCircularTwoSwap S p1 p2 w (fun k => w (k + r))) :
    False := by
  obtain ⟨A, a, db, dj, eps1, eps2, xu0, xv0, hA_pos, h_pow_lt, hdj_lo, hdj_db, hdb_hi,
    he1, he2, h_diff_x⟩ := periodic_two_swap_reduction S p1 p2 r x hx_pos h_per w h_step h2sw
  exact no_two_swap_collatz_cycle_unconditional hS17 hA_pos h_pow_lt hdj_lo hdj_db hdb_hi
    eps1 eps2 he1 he2 xu0 xv0 h_diff_x

private lemma onesAfter_wordAt_cons_zero (b : Bool) (bs : List Bool) :
    onesAfter (bs.length + 1) (CollatzLean.wordAt (b :: bs)) 0 =
      onesTotal bs.length (CollatzLean.wordAt bs) := by
  unfold onesAfter onesTotal
  have h_img : Finset.Ioo 0 (bs.length + 1) = (Finset.range bs.length).image Nat.succ := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hi
      exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [h_img, Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
  rfl

private lemma onesAfter_wordAt_cons_succ (b : Bool) (bs : List Bool) (k : ℕ) :
    onesAfter (bs.length + 1) (CollatzLean.wordAt (b :: bs)) (k + 1) =
      onesAfter bs.length (CollatzLean.wordAt bs) k := by
  unfold onesAfter
  have h_img : Finset.Ioo (k + 1) (bs.length + 1) = (Finset.Ioo k bs.length).image Nat.succ := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [h_img, Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
  rfl

/-- Exact equivalence between `onesTotal l.length (wordAt l)` and `CollatzLean.shortcutOnes l`. -/
theorem onesTotal_eq_shortcutOnes :
    ∀ l : List Bool,
      onesTotal l.length (CollatzLean.wordAt l) = CollatzLean.shortcutOnes l
  | [] => by simp [onesTotal, CollatzLean.shortcutOnes]
  | b :: bs => by
    have ih := onesTotal_eq_shortcutOnes bs
    rw [List.length_cons, CollatzLean.shortcutOnes, ← ih]
    unfold onesTotal
    have h_img : Finset.range (bs.length + 1) =
        insert 0 ((Finset.range bs.length).image Nat.succ) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hi
        cases i with
        | zero => left; rfl
        | succ j => right; exact ⟨j, by omega, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega
    rw [h_img, Finset.filter_insert, Finset.filter_image]
    have h_fcong : ((Finset.range bs.length).filter (fun x => CollatzLean.wordAt (b :: bs) (Nat.succ x) = true)).image Nat.succ =
        ((Finset.range bs.length).filter (fun x => CollatzLean.wordAt bs x = true)).image Nat.succ := rfl
    rw [h_fcong]
    have h_not0_f : (0 : ℕ) ∉ ((Finset.range bs.length).filter (fun x => CollatzLean.wordAt bs x = true)).image Nat.succ := by
      simp only [Finset.mem_image]
      rintro ⟨j, _, hj⟩
      omega
    cases b
    · simp only [CollatzLean.wordAt, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Finset.card_image_of_injective _ Nat.succ_injective
    · simp only [CollatzLean.wordAt, ↓reduceIte]
      rw [Finset.card_insert_of_notMem h_not0_f,
          Finset.card_image_of_injective _ Nat.succ_injective]
      omega

/-- Exact equivalence between `wordC l.length (wordAt l)` and `CollatzLean.shortcutWordDrift l`. -/
theorem wordC_eq_shortcutWordDrift :
    ∀ l : List Bool,
      wordC l.length (CollatzLean.wordAt l) = CollatzLean.shortcutWordDrift l
  | [] => by simp [wordC, CollatzLean.shortcutWordDrift]
  | b :: bs => by
    have ih := wordC_eq_shortcutWordDrift bs
    unfold wordC
    rw [List.length_cons, Finset.sum_range_succ']
    have h_tail :
        (∑ k ∈ Finset.range bs.length,
          if CollatzLean.wordAt (b :: bs) (k + 1) then
            3 ^ onesAfter (bs.length + 1) (CollatzLean.wordAt (b :: bs)) (k + 1) * 2 ^ (k + 1)
          else 0) = 2 * wordC bs.length (CollatzLean.wordAt bs) := by
      unfold wordC
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [CollatzLean.wordAt, onesAfter_wordAt_cons_succ]
      split_ifs with hk
      · rw [pow_succ]; ring
      · ring
    rw [h_tail, ih, onesAfter_wordAt_cons_zero, onesTotal_eq_shortcutOnes]
    cases b
    · simp only [CollatzLean.wordAt, Bool.false_eq_true, ↓reduceIte, add_zero,
        CollatzLean.shortcutWordDrift]
    · simp only [CollatzLean.wordAt, ↓reduceIte, pow_zero, mul_one,
        CollatzLean.shortcutWordDrift]
      omega

end CollatzAnalytic.TwoSwapCutRotation
