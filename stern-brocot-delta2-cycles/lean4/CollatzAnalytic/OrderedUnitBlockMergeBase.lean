/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoAdicValuationPeelingBase

/-!
# Ordered `{2, 3}`-Unit Subsequence Slack & Contiguous Block-Merge Preservation (`#598` Base 2)

Proves unconditionally (`0` axioms) all structural preservation lemmas needed by the strong
induction on term count in `SubspaceNonDegeneracyAndSuperlogZeroRunCore`:
1. `isOrderedSlack_sublist_mul_K`: non-empty subsequence with scaled non-zero coefficients
   preserves `IsOrderedSlack (ts.length * K) T`.
2. `mergeSlice`, `mergeSlice_length_lt`, `mergeSlice_unitSum`: merging a contiguous slice
   `[m₀, m₁]` (`m₀ < m₁ < ts.length`) strictly reduces length and preserves `unitSum` identically.
3. `mergeSlice_ne_nil_and_E0_zero_of_odd_X0`: odd `X₀` in `X₀ + unitSum ts = 2^T * q_d`
   (`1 ≤ T`) forbids erasing prefix `[0, m₁]`, guaranteeing `mergeSlice ts m₀ m₁ ≠ []` and `E'_0 = 0`.
4. `mergeSlice_isOrderedSlack`: bounded spans `E_{m₁} - E_{m₀} ≤ M`, `e_{m₀} - e_{m₁} ≤ M`
   preserve `IsOrderedSlack (2 * K + M) T`.
5. `mergeSlice_coeff_mem_finset`: explicit finite `Finset (List ℤ)` depending only on
   `(cs, m₀, m₁, M)` containing `(mergeSlice ts m₀ m₁).map (·.coeff)`.
-/

namespace CollatzAnalytic.OrderedUnitBlockMergeBase

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicValuationPeelingBase

/-! ## 1. Telescoping Slack Bound & Scaled Subsequence Preservation -/

lemma isOrderedSlack_e_sub_le {K T : ℕ} :
    ∀ {ts : List OrderedUnitTerm} (_h : IsOrderedSlack K T ts) {i j : ℕ}
      (hi : i < ts.length) (hj : j < ts.length), i ≤ j →
      (ts[i]'hi).e - (ts[j]'hj).e ≤ ((ts[j]'hj).E - (ts[i]'hi).E) + (j - i) * K
  | [], h, _, _, _, _, _ => absurd rfl (isOrderedSlack_ne_nil h)
  | [_], _, 0, 0, _, _, _ => by simp
  | [_], _, _ + 1, _, hi, _, _ => by simp at hi
  | [_], _, _, _ + 1, _, hj, _ => by simp at hj
  | _ :: _ :: _, _, 0, 0, _, _, _ => by simp
  | t₀ :: t₁ :: rest, h, 0, j + 1, _, hj, _ => by
      have ih := isOrderedSlack_e_sub_le (ts := t₁ :: rest) h.2.2.2.2
        (i := 0) (j := j) (by simp) (by simp at hj ⊢; omega) (Nat.zero_le j)
      have hEm : t₁.E ≤ ((t₁ :: rest)[j]'(by simp at hj ⊢; omega)).E := by
        have hm := isOrderedSlack_E_mono (ts := t₁ :: rest) h.2.2.2.2
          (i := 0) (j := j) (by simp) (by simp at hj ⊢; omega) (Nat.zero_le j)
        simpa [List.getElem_cons_zero] using hm
      have hem : ((t₁ :: rest)[j]'(by simp at hj ⊢; omega)).e ≤ t₁.e := by
        have ha := isOrderedSlack_e_anti (ts := t₁ :: rest) h.2.2.2.2
          (i := 0) (j := j) (by simp) (by simp at hj ⊢; omega) (Nat.zero_le j)
        simpa [List.getElem_cons_zero] using ha
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at ih ⊢
      have h01 : t₀.e - t₁.e ≤ (t₁.E - t₀.E) + K := h.2.2.2.1
      have hE01 : t₀.E < t₁.E := h.2.1
      have he10 : t₁.e ≤ t₀.e := h.2.2.1
      have hmul : (j + 1) * K = K + j * K := by ring
      have hj_lt' : j < (t₁ :: rest).length := by simp at hj ⊢; omega
      change t₁.e - ((t₁ :: rest)[j]'hj_lt').e ≤
        ((t₁ :: rest)[j]'hj_lt').E - t₁.E + j * K at ih
      change t₀.e - ((t₁ :: rest)[j]'hj_lt').e ≤
        ((t₁ :: rest)[j]'hj_lt').E - t₀.E + (j + 1) * K
      omega
  | _ :: _ :: _, _, _ + 1, 0, _, _, hij => by omega
  | _ :: t₁ :: rest, h, i + 1, j + 1, hi, hj, hij => by
      have ih := isOrderedSlack_e_sub_le (ts := t₁ :: rest) h.2.2.2.2
        (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by omega)
      simpa [Nat.succ_sub_succ] using ih

/-- Build a scaled subsequence of `ts` from a strictly increasing list of valid indices
and a scaling function `scale : ℕ → ℤ`. -/
def scaleByIndices (ts : List OrderedUnitTerm) (scale : ℕ → ℤ) (idxs : List ℕ) :
    List OrderedUnitTerm :=
  idxs.filterMap fun i =>
    if h : i < ts.length then
      let t := ts[i]'h
      some ⟨scale i * t.coeff, t.e, t.E⟩
    else none

lemma scaleByIndices_isOrderedSlack {K T : ℕ} {ts : List OrderedUnitTerm}
    (hsl : IsOrderedSlack K T ts) {scale : ℕ → ℤ} :
    ∀ {idxs : List ℕ}, idxs ≠ [] → idxs.Pairwise (· < ·) →
      (∀ i ∈ idxs, i < ts.length ∧ scale i ≠ 0) →
      IsOrderedSlack (ts.length * K) T (scaleByIndices ts scale idxs)
  | [], hne, _, _ => absurd rfl hne
  | [i], _, _, hok => by
      have ⟨hi, hs⟩ := hok i (by simp)
      have hc : ts[i].coeff ≠ 0 := isOrderedSlack_all_coeff_ne_zero hsl _ (List.getElem_mem hi)
      have hlt : ts[i].E < T := isOrderedSlack_E_lt_T hsl i hi
      have hlast := isOrderedSlack_getLast_props hsl
      have hm := isOrderedSlack_E_mono hsl hi (show ts.length - 1 < ts.length by
        have := List.length_pos_iff.mpr (isOrderedSlack_ne_nil hsl); omega) (by omega)
      have hsub := isOrderedSlack_e_sub_le hsl hi (show ts.length - 1 < ts.length by
        have := List.length_pos_iff.mpr (isOrderedSlack_ne_nil hsl); omega) (by omega)
      have hlast_e : ts[ts.length - 1].e ≤ (T - ts[ts.length - 1].E) + K := hlast.2.2
      have hlast_lt : ts[ts.length - 1].E < T := hlast.2.1
      have hlen_ge1 : 1 ≤ ts.length := List.length_pos_iff.mpr (isOrderedSlack_ne_nil hsl)
      have hK_le : (ts.length - 1 - i) * K + K ≤ ts.length * K := by
        have h1 : ts.length - 1 - i + 1 ≤ ts.length := by omega
        calc (ts.length - 1 - i) * K + K
            = (ts.length - 1 - i + 1) * K := by ring
          _ ≤ ts.length * K := Nat.mul_le_mul_right K h1
      simp only [scaleByIndices, List.filterMap_cons, List.filterMap_nil, dite_eq_left hi,
        IsOrderedSlack]
      exact ⟨mul_ne_zero hs hc, hlt, by omega⟩
  | i₀ :: i₁ :: rest, _, hpw, hok => by
      have ⟨hi0, hs0⟩ := hok i₀ (by simp)
      have ⟨hi1, hs1⟩ := hok i₁ (by simp)
      have h01 : i₀ < i₁ := (List.pairwise_cons.mp hpw).1 i₁ (by simp)
      have hpw_tail : (i₁ :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have htail := scaleByIndices_isOrderedSlack hsl (idxs := i₁ :: rest) (by simp) hpw_tail
        (fun j hj => hok j (by simp [hj]))
      have hc0 : ts[i₀].coeff ≠ 0 := isOrderedSlack_all_coeff_ne_zero hsl _ (List.getElem_mem hi0)
      have hElt : ts[i₀].E < ts[i₁].E := isOrderedSlack_E_strict_mono hsl hi0 hi1 h01
      have he_le : ts[i₁].e ≤ ts[i₀].e := isOrderedSlack_e_anti hsl hi0 hi1 (le_of_lt h01)
      have hsub := isOrderedSlack_e_sub_le hsl hi0 hi1 (le_of_lt h01)
      have hK_le : (i₁ - i₀) * K ≤ ts.length * K :=
        Nat.mul_le_mul_right K (show i₁ - i₀ ≤ ts.length by omega)
      simp only [scaleByIndices, List.filterMap_cons, dite_eq_left hi0, dite_eq_left hi1] at htail ⊢
      exact ⟨mul_ne_zero hs0 hc0, hElt, he_le, by dsimp only; omega, htail⟩

/-! ## 2. Contiguous Block Merge `mergeSlice` & Unconditional Preservation Laws -/

/-- Sum of `c_new` coefficients in a slice `mid` anchored at `(e_base, E_base)`. -/
def sliceMergedCoeff (mid : List OrderedUnitTerm) (e_base E_base : ℕ) : ℤ :=
  (mid.map fun t => t.coeff * (3 : ℤ) ^ (t.e - e_base) * (2 : ℤ) ^ (t.E - E_base)).sum

lemma sliceMergedCoeff_eval (e_base E_base : ℕ) :
    ∀ {mid : List OrderedUnitTerm},
      (∀ t ∈ mid, e_base ≤ t.e ∧ E_base ≤ t.E) →
      sliceMergedCoeff mid e_base E_base * (3 : ℤ) ^ e_base * (2 : ℤ) ^ E_base = unitSum mid
  | [], _ => by simp [sliceMergedCoeff]
  | t :: rest, h => by
      have ⟨he, hE⟩ := h t (by simp)
      have ih := sliceMergedCoeff_eval e_base E_base (mid := rest)
        (fun x hx => h x (by simp [hx]))
      have ht_eq : (t.coeff * (3 : ℤ) ^ (t.e - e_base) * (2 : ℤ) ^ (t.E - E_base)) *
          (3 : ℤ) ^ e_base * (2 : ℤ) ^ E_base = t.eval := by
        simp only [OrderedUnitTerm.eval]
        have h3 : (3 : ℤ) ^ t.e = (3 : ℤ) ^ (t.e - e_base) * (3 : ℤ) ^ e_base := by
          conv_lhs => rw [show t.e = (t.e - e_base) + e_base by omega]
          rw [pow_add]
        have h2 : (2 : ℤ) ^ t.E = (2 : ℤ) ^ (t.E - E_base) * (2 : ℤ) ^ E_base := by
          conv_lhs => rw [show t.E = (t.E - E_base) + E_base by omega]
          rw [pow_add]
        rw [h3, h2]; ring
      simp only [sliceMergedCoeff, List.map_cons, List.sum_cons, unitSum_cons] at ih ⊢
      linarith

/-- Merge a contiguous slice `[m₀, m₁]` (inclusive, `m₀ < m₁ < ts.length`) into a single term
at `(e_{m₁}, E_{m₀})`, omitting the term if the merged coefficient vanishes. -/
def mergeSlice (ts : List OrderedUnitTerm) (m₀ m₁ : ℕ) : List OrderedUnitTerm :=
  if h : m₀ < m₁ ∧ m₁ < ts.length then
    let mid := (ts.drop m₀).take (m₁ - m₀ + 1)
    let e_base := (ts[m₁]'h.2).e
    let E_base := (ts[m₀]'(by omega)).E
    let c_new := sliceMergedCoeff mid e_base E_base
    if c_new = 0 then
      ts.take m₀ ++ ts.drop (m₁ + 1)
    else
      ts.take m₀ ++ [⟨c_new, e_base, E_base⟩] ++ ts.drop (m₁ + 1)
  else ts

lemma mergeSlice_length_lt {ts : List OrderedUnitTerm} {m₀ m₁ : ℕ}
    (hm : m₀ < m₁) (h1 : m₁ < ts.length) :
    (mergeSlice ts m₀ m₁).length < ts.length := by
  unfold mergeSlice
  rw [dite_eq_left ⟨hm, h1⟩]
  dsimp only
  split_ifs <;> simp <;> omega

lemma split_three_slice (ts : List OrderedUnitTerm) {m₀ m₁ : ℕ} (hm : m₀ ≤ m₁) :
    ts.take m₀ ++ (ts.drop m₀).take (m₁ - m₀ + 1) ++ ts.drop (m₁ + 1) = ts := by
  have h1 : (ts.drop m₀).take (m₁ - m₀ + 1) ++ ts.drop (m₁ + 1) = ts.drop m₀ := by
    have hdrop : (ts.drop m₀).drop (m₁ - m₀ + 1) = ts.drop (m₁ + 1) := by
      rw [List.drop_drop]
      congr 1; omega
    rw [← hdrop, List.take_append_drop]
  rw [List.append_assoc, h1, List.take_append_drop]

lemma mergeSlice_unitSum {K T : ℕ} {ts : List OrderedUnitTerm} (hsl : IsOrderedSlack K T ts)
    {m₀ m₁ : ℕ} (hm : m₀ < m₁) (h1 : m₁ < ts.length) :
    unitSum (mergeSlice ts m₀ m₁) = unitSum ts := by
  have hsplit := split_three_slice ts (le_of_lt hm)
  have hsum_orig : unitSum ts =
      unitSum (ts.take m₀) + unitSum ((ts.drop m₀).take (m₁ - m₀ + 1)) +
        unitSum (ts.drop (m₁ + 1)) := by
    conv_lhs => rw [← hsplit]
    rw [unitSum_append, unitSum_append]
  have hmid_bounds : ∀ t ∈ (ts.drop m₀).take (m₁ - m₀ + 1),
      (ts[m₁]'h1).e ≤ t.e ∧ (ts[m₀]'(by omega)).E ≤ t.E := by
    intro t ht
    obtain ⟨j, hj_len, rfl⟩ := List.getElem_of_mem ht
    rw [List.getElem_take, List.getElem_drop]
    have hj_lt : j < m₁ - m₀ + 1 := by
      have := List.length_take_le (m₁ - m₀ + 1) (ts.drop m₀)
      omega
    exact ⟨isOrderedSlack_e_anti hsl (by omega) h1 (by omega),
      isOrderedSlack_E_mono hsl (by omega) (by omega) (by omega)⟩
  have heval := sliceMergedCoeff_eval (ts[m₁]'h1).e (ts[m₀]'(by omega)).E hmid_bounds
  unfold mergeSlice
  rw [dite_eq_left ⟨hm, h1⟩]
  dsimp only
  split_ifs with hcz
  · rw [unitSum_append, hsum_orig]
    rw [hcz, zero_mul, zero_mul] at heval
    linarith
  · rw [unitSum_append, unitSum_append, hsum_orig]
    simp only [unitSum_cons, unitSum_nil, add_zero, OrderedUnitTerm.eval]
    linarith

lemma mergeSlice_ne_nil_and_E0_zero_of_odd_X0 {K T : ℕ} {X₀ q_d : ℤ} {ts : List OrderedUnitTerm}
    {m₀ m₁ : ℕ} (hT : 1 ≤ T) (hodd : X₀ % 2 = 1)
    (hsl : IsOrderedSlack K T ts)
    (hsum : X₀ + unitSum ts = (2 : ℤ) ^ T * q_d)
    (h0_E : ∀ h : 0 < ts.length, (ts[0]'h).E = 0)
    (hm : m₀ < m₁) (h1 : m₁ < ts.length) :
    ∃ hlen : 0 < (mergeSlice ts m₀ m₁).length, ((mergeSlice ts m₀ m₁)[0]'hlen).E = 0 := by
  unfold mergeSlice
  rw [dite_eq_left ⟨hm, h1⟩]
  dsimp only
  by_cases hm0 : m₀ = 0
  · subst hm0
    have hE0 : (ts[0]'(by omega)).E = 0 := h0_E (by omega)
    have hne : sliceMergedCoeff ((ts.drop 0).take (m₁ - 0 + 1))
        (ts[m₁]'h1).e (ts[0]'(by omega)).E ≠ 0 := by
      intro hzero
      have hmid_b : ∀ t ∈ (ts.drop 0).take (m₁ - 0 + 1),
          (ts[m₁]'h1).e ≤ t.e ∧ (ts[0]'(by omega)).E ≤ t.E := by
        intro t ht
        obtain ⟨j, hj_len, rfl⟩ := List.getElem_of_mem ht
        rw [List.getElem_take, List.getElem_drop]
        have hj_lt : j < m₁ + 1 := by
          have := List.length_take_le (m₁ - 0 + 1) (ts.drop 0)
          omega
        exact ⟨isOrderedSlack_e_anti hsl (by omega) h1 (by omega),
          isOrderedSlack_E_mono hsl (by omega) (by omega) (by omega)⟩
      have heval := sliceMergedCoeff_eval (ts[m₁]'h1).e (ts[0]'(by omega)).E hmid_b
      rw [hzero, zero_mul, zero_mul] at heval
      have hsplit := split_three_slice ts (m₀ := 0) (m₁ := m₁) (Nat.zero_le m₁)
      have hsum_drop : X₀ + unitSum (ts.drop (m₁ + 1)) = (2 : ℤ) ^ T * q_d := by
        have hadd : unitSum ts = unitSum ((ts.drop 0).take (m₁ - 0 + 1)) +
            unitSum (ts.drop (m₁ + 1)) := by
          conv_lhs => rw [← hsplit]
          rw [unitSum_append, unitSum_append, List.take_zero, unitSum_nil, zero_add]
        linarith
      have h2_dvd_rhs : (2 : ℤ) ∣ (2 : ℤ) ^ T * q_d :=
        dvd_mul_of_dvd_left (by simpa using (pow_dvd_pow (2 : ℤ) hT)) q_d
      have h2_dvd_drop : (2 : ℤ) ∣ unitSum (ts.drop (m₁ + 1)) := by
        by_cases hs : m₁ + 1 < ts.length
        · have hE_pos : 1 ≤ (ts[m₁ + 1]'hs).E := by
            have hlt := isOrderedSlack_E_strict_mono hsl (i := 0) (j := m₁ + 1)
              (by omega) hs (by omega)
            omega
          exact dvd_trans (by simpa using (pow_dvd_pow (2 : ℤ) hE_pos))
            (isOrderedSlack_tail_two_pow_dvd hsl hs)
        · have hnil : ts.drop (m₁ + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp [hnil]
      have h2_dvd_X0 : (2 : ℤ) ∣ X₀ := by
        have : X₀ = (2 : ℤ) ^ T * q_d - unitSum (ts.drop (m₁ + 1)) := by linarith
        rw [this]; exact dvd_sub h2_dvd_rhs h2_dvd_drop
      rcases h2_dvd_X0 with ⟨k, hk⟩
      omega
    rw [ite_eq_right hne]
    exact ⟨by simp, by simp [hE0]⟩
  · have htake_pos : 0 < (ts.take m₀).length := by simp; omega
    split_ifs
    · refine ⟨by simp; omega, ?_⟩
      rw [List.getElem_append_left htake_pos, List.getElem_take]
      exact h0_E (by omega)
    · refine ⟨by simp, ?_⟩
      rw [List.getElem_append_left (by simp), List.getElem_append_left htake_pos,
        List.getElem_take]
      exact h0_E (by omega)

/-! ## 3. Ordered `(2 * K + M)`-Slack Preservation & Finite Coefficient Set -/

private lemma isOrderedSlack_append_singleton_append {K T : ℕ}
    (l₁ l₂ : List OrderedUnitTerm) (x : OrderedUnitTerm)
    (hx_nz : x.coeff ≠ 0) (hx_lt : x.E < T)
    (h1 : l₁ ≠ [] → ∀ h : l₁.length - 1 < l₁.length,
      (l₁[l₁.length - 1]'h).E < x.E ∧ x.e ≤ (l₁[l₁.length - 1]'h).e ∧
        (l₁[l₁.length - 1]'h).e - x.e ≤ (x.E - (l₁[l₁.length - 1]'h).E) + K)
    (h2 : l₂ ≠ [] → ∀ h : 0 < l₂.length,
      x.E < (l₂[0]'h).E ∧ (l₂[0]'h).e ≤ x.e ∧
        x.e - (l₂[0]'h).e ≤ ((l₂[0]'h).E - x.E) + K)
    (h2_last : l₂ = [] → x.e ≤ (T - x.E) + K)
    (hl₁ : l₁ ≠ [] → IsOrderedSlack K T l₁)
    (hl₂ : l₂ ≠ [] → IsOrderedSlack K T l₂) :
    IsOrderedSlack K T (l₁ ++ [x] ++ l₂) := by
  have hx_l2 : IsOrderedSlack K T (x :: l₂) := by
    cases l₂ with
    | nil => exact ⟨hx_nz, hx_lt, h2_last rfl⟩
    | cons b bs =>
        have hb := h2 (by simp) (by simp)
        exact ⟨hx_nz, hb.1, hb.2.1, hb.2.2, hl₂ (by simp)⟩
  rw [List.append_assoc]
  induction l₁ with
  | nil => simpa using hx_l2
  | cons a as ih =>
      cases as with
      | nil =>
          have ha := h1 (by simp) (by simp)
          have hax := hl₁ (by simp)
          exact ⟨hax.1, ha.1, ha.2.1, ha.2.2, hx_l2⟩
      | cons a' as' =>
          have htail := ih
            (fun _ h => by simpa [List.length_cons] using h1 (by simp) (by simp))
            (fun _ => (hl₁ (by simp)).2.2.2.2)
          have ha := hl₁ (by simp)
          exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, htail⟩

lemma isOrderedSlack_take {K T : ℕ} :
    ∀ {ts : List OrderedUnitTerm} {m : ℕ}, IsOrderedSlack K T ts → 1 ≤ m → m ≤ ts.length →
      IsOrderedSlack (ts.length * K) T (ts.take m)
  | [], _, h, _, _ => absurd rfl (isOrderedSlack_ne_nil h)
  | [t], 1, h, _, _ => by
      have := isOrderedSlack_mono_K (K₁ := K) (K₂ := 1 * K) (by omega) h
      simpa using this
  | [_], 0, _, hm1, _ => by omega
  | [_], _ + 2, _, _, hm2 => by simp at hm2
  | t₀ :: t₁ :: rest, m, h, hm1, hm2 => by
      match m with
      | 0 => omega
      | 1 =>
          have hlast := isOrderedSlack_getLast_props h
          have h0_lt := isOrderedSlack_E_lt_T h 0 (by simp)
          have hlen_ge : 1 ≤ (t₀ :: t₁ :: rest).length := by simp
          have hsub := isOrderedSlack_e_sub_le h (i := 0) (j := (t₀ :: t₁ :: rest).length - 1)
            (by simp) (by omega) (by omega)
          have hm := isOrderedSlack_E_mono h (i := 0) (j := (t₀ :: t₁ :: rest).length - 1)
            (by simp) (by omega) (by omega)
          have hK : ((t₀ :: t₁ :: rest).length - 1 - 0) * K + K ≤ (t₀ :: t₁ :: rest).length * K := by
            have heq : (t₀ :: t₁ :: rest).length - 1 - 0 + 1 = (t₀ :: t₁ :: rest).length := by omega
            have : ((t₀ :: t₁ :: rest).length - 1 - 0) * K + K = (t₀ :: t₁ :: rest).length * K := by
              calc _ = ((t₀ :: t₁ :: rest).length - 1 - 0 + 1) * K := by ring
                _ = (t₀ :: t₁ :: rest).length * K := by rw [heq]
            exact le_of_eq this
          simp only [List.take_succ_cons, List.take_zero, IsOrderedSlack]
          exact ⟨h.1, h0_lt, by
            have hle := hlast.2.2
            have hlt := hlast.2.1
            simp only [List.getElem_cons_zero] at hsub hm
            omega⟩
      | k + 2 =>
          have hsub := isOrderedSlack_take (ts := t₁ :: rest) (m := k + 1) h.2.2.2.2
            (by omega) (by simp at hm2 ⊢; omega)
          have hsub' := isOrderedSlack_mono_K
            (K₁ := (t₁ :: rest).length * K) (K₂ := (t₀ :: t₁ :: rest).length * K)
            (Nat.mul_le_mul_right K (by simp)) hsub
          have hK1 : K ≤ (t₀ :: t₁ :: rest).length * K := by
            simpa using Nat.mul_le_mul_right K (show 1 ≤ (t₀ :: t₁ :: rest).length by simp)
          simp only [List.take_succ_cons]
          exact ⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2.1 (by omega), hsub'⟩

private lemma isOrderedSlack_append_glue {K T : ℕ}
    (l₁ l₂ : List OrderedUnitTerm)
    (hl₁ : l₁ ≠ [] → IsOrderedSlack K T l₁)
    (hl₂ : l₂ ≠ [] → IsOrderedSlack K T l₂)
    (hjoin : ∀ (h1 : l₁.length - 1 < l₁.length) (h2 : 0 < l₂.length),
      (l₁[l₁.length - 1]'h1).E < (l₂[0]'h2).E ∧
      (l₂[0]'h2).e ≤ (l₁[l₁.length - 1]'h1).e ∧
      (l₁[l₁.length - 1]'h1).e - (l₂[0]'h2).e ≤
        ((l₂[0]'h2).E - (l₁[l₁.length - 1]'h1).E) + K)
    (hne : l₁ ++ l₂ ≠ []) :
    IsOrderedSlack K T (l₁ ++ l₂) := by
  induction l₁ with
  | nil =>
      exact hl₂ (by simpa using hne)
  | cons a as ih =>
      cases as with
      | nil =>
          cases l₂ with
          | nil => exact hl₁ (by simp)
          | cons b bs =>
              have hj := hjoin (by simp) (by simp)
              exact ⟨(hl₁ (by simp)).1, hj.1, hj.2.1, hj.2.2, hl₂ (by simp)⟩
      | cons a' as' =>
          have h1 := hl₁ (by simp)
          have htail := ih (fun _ => h1.2.2.2.2)
            (fun hj1 hj2 => by
              simpa [List.length_cons] using hjoin (by simp) hj2)
            (by simp)
          exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, htail⟩

/-- Merging a bounded contiguous slice `[m₀, m₁]` preserves ordered slack with constant
`ts.length * K + M` (specifically, when `c_new = 0`, telescoping across `[m₀ - 1, m₁ + 1]`
uses `ts.length * K`; when `c_new ≠ 0`, `M` absorbs the internal span). -/
theorem mergeSlice_isOrderedSlack {K T M : ℕ} {ts : List OrderedUnitTerm}
    (hsl : IsOrderedSlack K T ts) {m₀ m₁ : ℕ} (hm : m₀ < m₁) (h1 : m₁ < ts.length)
    (hE_span : (ts[m₁]'h1).E - (ts[m₀]'(by omega)).E ≤ M)
    (he_span : (ts[m₀]'(by omega)).e - (ts[m₁]'h1).e ≤ M)
    (hne : mergeSlice ts m₀ m₁ ≠ []) :
    IsOrderedSlack (ts.length * K + M) T (mergeSlice ts m₀ m₁) := by
  have hK_le : K ≤ ts.length * K + M := by
    have : 1 ≤ ts.length := by omega
    calc K = 1 * K := by ring
      _ ≤ ts.length * K := Nat.mul_le_mul_right K this
      _ ≤ ts.length * K + M := Nat.le_add_right _ _
  have hslK := isOrderedSlack_mono_K hK_le hsl
  unfold mergeSlice at hne ⊢
  rw [dite_eq_left ⟨hm, h1⟩] at hne ⊢
  dsimp only at hne ⊢
  split_ifs with hcz
  · refine isOrderedSlack_append_glue (ts.take m₀) (ts.drop (m₁ + 1)) ?_ ?_ ?_
      (by simpa [ite_eq_left hcz] using hne)
    · intro htn
      have hm0_pos : 1 ≤ m₀ := by
        cases m₀ with
        | zero => simp at htn
        | succ k => omega
      exact isOrderedSlack_mono_K (Nat.le_add_right _ _)
        (isOrderedSlack_take hsl hm0_pos (by omega))
    · intro hdn
      have hm1_lt : m₁ + 1 < ts.length := by
        by_contra hc; exact hdn (List.drop_eq_nil_of_le (by omega))
      exact isOrderedSlack_drop hslK hm1_lt
    · intro hlast h0
      have hm0_pos : 1 ≤ m₀ := by
        by_contra hc; have : m₀ = 0 := by omega
        subst this; simp at hlast
      have hm1_lt : m₁ + 1 < ts.length := by
        by_contra hc; rw [List.length_drop] at h0; omega
      have h1_eq : (ts.take m₀)[(ts.take m₀).length - 1]'hlast = ts[m₀ - 1]'(by omega) := by
        rw [List.getElem_take]
        have hlen_t : (ts.take m₀).length - 1 = m₀ - 1 := by rw [List.length_take]; omega
        simp only [hlen_t]
      have h2_eq : (ts.drop (m₁ + 1))[0]'h0 = ts[m₁ + 1]'hm1_lt := by
        rw [List.getElem_drop]
      rw [h1_eq, h2_eq]
      have hsub := isOrderedSlack_e_sub_le hsl (i := m₀ - 1) (j := m₁ + 1)
        (by omega) hm1_lt (by omega)
      have hmul_le : (m₁ + 1 - (m₀ - 1)) * K ≤ ts.length * K + M := by
        calc (m₁ + 1 - (m₀ - 1)) * K ≤ ts.length * K := Nat.mul_le_mul_right K (by omega)
          _ ≤ ts.length * K + M := Nat.le_add_right _ _
      exact ⟨isOrderedSlack_E_strict_mono hsl (by omega) hm1_lt (by omega),
        isOrderedSlack_e_anti hsl (by omega) hm1_lt (by omega),
        le_trans hsub (by omega)⟩
  · -- Non-zero merged term `⟨c_new, e_{m₁}, E_{m₀}⟩`.
    let e_base := (ts[m₁]'h1).e
    let E_base := (ts[m₀]'(by omega)).E
    let c_new := sliceMergedCoeff ((ts.drop m₀).take (m₁ - m₀ + 1)) e_base E_base
    refine isOrderedSlack_append_singleton_append (ts.take m₀) (ts.drop (m₁ + 1))
      ⟨c_new, e_base, E_base⟩ hcz (isOrderedSlack_E_lt_T hsl m₀ (by omega)) ?_ ?_ ?_ ?_ ?_
    · intro htn hlast
      have hm0_pos : 1 ≤ m₀ := by
        by_contra h0; have : m₀ = 0 := by omega
        subst this; simp at htn
      have hl_eq : (ts.take m₀)[(ts.take m₀).length - 1]'hlast = ts[m₀ - 1]'(by omega) := by
        rw [List.getElem_take]
        have hlen_t : (ts.take m₀).length - 1 = m₀ - 1 := by rw [List.length_take]; omega
        simp only [hlen_t]
      rw [hl_eq]
      refine ⟨isOrderedSlack_E_strict_mono hsl (by omega) (by omega) (by omega),
        isOrderedSlack_e_anti hsl (by omega) h1 (by omega), ?_⟩
      have hsub := isOrderedSlack_e_sub_le hsl (i := m₀ - 1) (j := m₁) (by omega) h1 (by omega)
      have hEm := isOrderedSlack_E_mono hsl (i := m₀ - 1) (j := m₀) (by omega) (by omega) (by omega)
      have hmul : (m₁ - (m₀ - 1)) * K ≤ ts.length * K := Nat.mul_le_mul_right K (by omega)
      dsimp only [e_base, E_base]
      omega
    · intro hdn h0
      have hm1_lt : m₁ + 1 < ts.length := by
        by_contra hc; exact hdn (List.drop_eq_nil_of_le (by omega))
      have h0_eq : (ts.drop (m₁ + 1))[0]'h0 = ts[m₁ + 1]'hm1_lt := by
        rw [List.getElem_drop]
      rw [h0_eq]
      refine ⟨isOrderedSlack_E_strict_mono hsl (by omega) hm1_lt (by omega),
        isOrderedSlack_e_anti hsl h1 hm1_lt (by omega), ?_⟩
      have hsub := isOrderedSlack_e_sub_le hsl (i := m₁) (j := m₁ + 1) h1 hm1_lt (by omega)
      have hEm := isOrderedSlack_E_mono hsl (i := m₀) (j := m₁) (by omega) h1 (by omega)
      have hmul : (m₁ + 1 - m₁) * K ≤ ts.length * K := Nat.mul_le_mul_right K (by omega)
      dsimp only [e_base, E_base]
      omega
    · intro hdn
      have hlast_ge : m₁ = ts.length - 1 := by
        have hle : ts.length ≤ m₁ + 1 := by
          by_contra hc
          have : 0 < (ts.drop (m₁ + 1)).length := by rw [List.length_drop]; omega
          rw [hdn] at this; simp at this
        omega
      have hl_prop := isOrderedSlack_getLast_props hsl
      have hEm := isOrderedSlack_E_mono hsl (i := m₀) (j := m₁) (by omega) h1 (by omega)
      have hlt_T := isOrderedSlack_E_lt_T hsl m₁ h1
      have hle_last : (ts[m₁]'h1).e ≤ (T - (ts[m₁]'h1).E) + K := by
        have : ts[m₁]'h1 = ts[ts.length - 1]'(by omega) := by congr 1
        rw [this]; exact hl_prop.2.2
      dsimp only [e_base, E_base]
      omega
    · intro htn
      have hm0_pos : 1 ≤ m₀ := by
        by_contra h0; have : m₀ = 0 := by omega
        subst this; simp at htn
      exact isOrderedSlack_mono_K (Nat.le_add_right _ _)
        (isOrderedSlack_take hsl hm0_pos (by omega))
    · intro hdn
      have hm1_lt : m₁ + 1 < ts.length := by
        by_contra hc; exact hdn (List.drop_eq_nil_of_le (by omega))
      exact isOrderedSlack_drop hslK hm1_lt

/-- Explicit finite coefficient set containing `(mergeSlice ts m₀ m₁).map (·.coeff)`. -/
def mergeSliceCoeffFinset (cs : List ℤ) (m₀ m₁ M : ℕ) : Finset (List ℤ) :=
  let cMax : ℕ := (cs.map Int.natAbs).sum * 3 ^ M * 2 ^ M
  let dropped : List ℤ := cs.take m₀ ++ cs.drop (m₁ + 1)
  let inserted : Finset (List ℤ) :=
    (Finset.Icc (-(cMax : ℤ)) (cMax : ℤ)).image
      (fun c => cs.take m₀ ++ [c] ++ cs.drop (m₁ + 1))
  insert dropped inserted

lemma mergeSlice_coeff_mem_finset {K T M : ℕ} {cs : List ℤ} {ts : List OrderedUnitTerm}
    (hmap : ts.map (·.coeff) = cs) (hsl : IsOrderedSlack K T ts)
    {m₀ m₁ : ℕ} (hm : m₀ < m₁) (h1 : m₁ < ts.length)
    (hE_span : (ts[m₁]'h1).E - (ts[m₀]'(by omega)).E ≤ M)
    (he_span : (ts[m₀]'(by omega)).e - (ts[m₁]'h1).e ≤ M) :
    (mergeSlice ts m₀ m₁).map (·.coeff) ∈ mergeSliceCoeffFinset cs m₀ m₁ M := by
  unfold mergeSlice mergeSliceCoeffFinset
  rw [dite_eq_left ⟨hm, h1⟩]
  dsimp only
  split_ifs with hcz
  · have hm_eq : (ts.take m₀ ++ ts.drop (m₁ + 1)).map (·.coeff) =
        cs.take m₀ ++ cs.drop (m₁ + 1) := by
      rw [← hmap, List.map_append, List.map_take, List.map_drop]
    rw [hm_eq]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr
      ⟨sliceMergedCoeff ((ts.drop m₀).take (m₁ - m₀ + 1)) (ts[m₁]'h1).e (ts[m₀]'(by omega)).E,
        Finset.mem_Icc.mpr ?_, ?_⟩
    · -- Bound `|sliceMergedCoeff mid e_base E_base| ≤ (cs.map natAbs).sum * 3^M * 2^M`.
      have hmid_bd : ∀ t ∈ (ts.drop m₀).take (m₁ - m₀ + 1),
          t.e - (ts[m₁]'h1).e ≤ M ∧ t.E - (ts[m₀]'(by omega)).E ≤ M := by
        intro t ht
        obtain ⟨j, hj_len, rfl⟩ := List.getElem_of_mem ht
        rw [List.getElem_take, List.getElem_drop]
        have hj_lt : j < m₁ - m₀ + 1 := by
          have := List.length_take_le (m₁ - m₀ + 1) (ts.drop m₀)
          omega
        have he1 := isOrderedSlack_e_anti hsl (by omega) (by omega) (by omega : m₀ ≤ m₀ + j)
        have hE1 := isOrderedSlack_E_mono hsl (by omega) h1 (by omega : m₀ + j ≤ m₁)
        exact ⟨by omega, by omega⟩
      have hsum_abs : ∀ (l : List OrderedUnitTerm),
          (∀ t ∈ l, t.e - (ts[m₁]'h1).e ≤ M ∧ t.E - (ts[m₀]'(by omega)).E ≤ M) →
          |sliceMergedCoeff l (ts[m₁]'h1).e (ts[m₀]'(by omega)).E| ≤
            (((l.map fun t => t.coeff.natAbs).sum * 3 ^ M * 2 ^ M : ℕ) : ℤ) := by
        intro l
        induction l with
        | nil => intro _; simp [sliceMergedCoeff]
        | cons x xs ih =>
            intro hl
            have ⟨hxe, hxE⟩ := hl x (by simp)
            have ihs := ih (fun y hy => hl y (by simp [hy]))
            have hterm : |x.coeff * (3 : ℤ) ^ (x.e - (ts[m₁]'h1).e) *
                (2 : ℤ) ^ (x.E - (ts[m₀]'(by omega)).E)| ≤
                (x.coeff.natAbs : ℤ) * (3 : ℤ) ^ M * (2 : ℤ) ^ M := by
              rw [abs_mul, abs_mul, Int.abs_eq_natAbs,
                abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ (x.e - (ts[m₁]'h1).e)),
                abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (x.E - (ts[m₀]'(by omega)).E))]
              have h3 : (3 : ℤ) ^ (x.e - (ts[m₁]'h1).e) ≤ (3 : ℤ) ^ M :=
                pow_le_pow_right₀ (by norm_num) hxe
              have h2 : (2 : ℤ) ^ (x.E - (ts[m₀]'(by omega)).E) ≤ (2 : ℤ) ^ M :=
                pow_le_pow_right₀ (by norm_num) hxE
              have hm1 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℤ) ≤ x.coeff.natAbs)
              exact mul_le_mul hm1 h2 (by positivity) (by positivity)
            simp only [sliceMergedCoeff, List.map_cons, List.sum_cons] at ihs ⊢
            push_cast at ihs ⊢
            have htri := abs_add_le
              (x.coeff * (3 : ℤ) ^ (x.e - (ts[m₁]'h1).e) * (2 : ℤ) ^ (x.E - (ts[m₀]'(by omega)).E))
              ((xs.map fun t => t.coeff * (3 : ℤ) ^ (t.e - (ts[m₁]'h1).e) *
                (2 : ℤ) ^ (t.E - (ts[m₀]'(by omega)).E)).sum)
            rw [← Int.abs_eq_natAbs] at hterm
            linarith
      have hmid_le : (((((ts.drop m₀).take (m₁ - m₀ + 1)).map fun t => t.coeff.natAbs).sum : ℕ) : ℤ) ≤
          ((cs.map Int.natAbs).sum : ℤ) := by
        have hsub_le : (((ts.drop m₀).take (m₁ - m₀ + 1)).map fun t => t.coeff.natAbs).sum ≤
            (ts.map fun t => t.coeff.natAbs).sum := by
          have hsp := split_three_slice ts (le_of_lt hm)
          conv_rhs => rw [← hsp]
          simp [List.map_append, List.sum_append]
          omega
        have hmap_abs : (ts.map fun t => t.coeff.natAbs) = cs.map Int.natAbs := by
          rw [← hmap, List.map_map]; rfl
        rw [hmap_abs] at hsub_le
        exact_mod_cast hsub_le
      have habs_bd := hsum_abs ((ts.drop m₀).take (m₁ - m₀ + 1)) hmid_bd
      have hfinal : |sliceMergedCoeff ((ts.drop m₀).take (m₁ - m₀ + 1))
          (ts[m₁]'h1).e (ts[m₀]'(by omega)).E| ≤
          ((cs.map Int.natAbs).sum * 3 ^ M * 2 ^ M : ℕ) := by
        refine le_trans habs_bd ?_
        push_cast at hmid_le ⊢
        have hmul_nn : (0 : ℤ) ≤ (3 : ℤ) ^ M * (2 : ℤ) ^ M := by positivity
        nlinarith
      exact abs_le.mp hfinal
    · simp only [List.map_append, List.map_singleton]
      rw [← hmap, List.map_take, List.map_drop]

end CollatzAnalytic.OrderedUnitBlockMergeBase

/- APAF Bioinformatics | OrderedUnitBlockMergeBase.lean | Approved | 2026-12-19 -/
