/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OrderedUnitBlockMergeBase

/-!
# Textbook Schlickewei (1977) Interface & Strong-Induction Non-Degeneracy (`#598` Base 3)

Proves with **zero** Collatz-specific non-degeneracy hypotheses that textbook Schlickewei (1977)
over `S = {∞, 2, 3}` (`SchlickeweiSAdicSubspaceProp`) discharges every ordered `K`-slack system
into either terminal altitude collapse `2^(T - E_last) * |q_d| ≤ C` or
`2^T ≤ C * |q₀| * (2^T * |q_d|)^ε`, by strong induction on `cs.length` using Theorems A & B
(`TwoAdicValuationPeelingBase`) and block-merge preservation (`OrderedUnitBlockMergeBase`).
-/

namespace CollatzAnalytic.SchlickeweiOrderedSlackBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.TwoAdicValuationPeelingBase
open CollatzAnalytic.OrderedUnitBlockMergeBase

/-- Textbook Schlickewei (1977) `S`-adic Subspace Theorem interface over `S = {∞, 2, 3}`:
for fixed dimension `n ≥ 1`, coefficient list `cs`, height multiplier `B_ht ≥ 1`, product constant
`C_prod > 0`, and exponent `ε > 0`, all ordered solutions with `X₀ = 3^{e₀} * q₀` (essential for
non-vacuity: enforces `|X₀|_∞ * |X₀|_3 ≤ |q₀|`, ruling out `X₀ = 2^T - 1, q₀ = 1`) lie in finitely
many proper rational hyperplanes `α₀ X₀ + ∑ β_j ts[j].eval = 0`. -/
def SchlickeweiSAdicSubspaceProp : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (cs : List ℤ), cs.length = n → (∀ c ∈ cs, c ≠ 0) →
  ∀ (B_ht C_prod ε : ℝ), 1 ≤ B_ht → 0 < C_prod → 0 < ε →
    ∃ H : Finset (ℤ × List ℤ),
      (∀ p ∈ H, p.2.length = n ∧ (p.1 ≠ 0 ∨ ∃ b ∈ p.2, b ≠ 0)) ∧
      ∀ (T : ℕ) (X₀ q_d q₀ : ℤ) (ts : List OrderedUnitTerm),
        1 ≤ T → X₀ % 2 = 1 → 1 ≤ |q₀| → 1 ≤ |q_d| →
        (∃ e₀ : ℕ, X₀ = (3 : ℤ) ^ e₀ * q₀) →
        ts.map (·.coeff) = cs →
        X₀ + unitSum ts = (2 : ℤ) ^ T * q_d →
        (∀ t ∈ ts, |(t.eval : ℝ)| ≤ B_ht * (2 : ℝ) ^ T * |(q_d : ℝ)|) →
        |(q₀ : ℝ)| * C_prod < (2 : ℝ) ^ T * (B_ht * (2 : ℝ) ^ T * |(q_d : ℝ)|) ^ (-ε) →
        ∃ p ∈ H, p.1 * X₀ + (List.zipWith (fun b t => b * t.eval) p.2 ts).sum = 0

private lemma scaleByIndices_length (ts : List OrderedUnitTerm) (scale : ℕ → ℤ) :
    ∀ {idxs : List ℕ}, (∀ i ∈ idxs, i < ts.length) →
      (scaleByIndices ts scale idxs).length = idxs.length
  | [], _ => rfl
  | a :: as, hall => by
      have ha : a < ts.length := hall a (by simp)
      have ih := scaleByIndices_length ts scale (idxs := as) (fun x hx => hall x (by simp [hx]))
      simp only [scaleByIndices, List.filterMap_cons, dite_eq_left ha, List.length_cons] at ih ⊢
      omega

private lemma scaleByIndices_getElem_Ee (ts : List OrderedUnitTerm) (scale : ℕ → ℤ) :
    ∀ {idxs : List ℕ} (hall : ∀ i ∈ idxs, i < ts.length) (k : ℕ) (hk : k < idxs.length),
      ∃ hks : k < (scaleByIndices ts scale idxs).length,
        ((scaleByIndices ts scale idxs)[k]'hks).E = (ts[idxs[k]'hk]'(hall _ (List.getElem_mem hk))).E ∧
        ((scaleByIndices ts scale idxs)[k]'hks).e = (ts[idxs[k]'hk]'(hall _ (List.getElem_mem hk))).e
  | [], _, _, hk => by simp at hk
  | a :: as, hall, 0, _ => by
      have ha : a < ts.length := hall a (by simp)
      exact ⟨by simp [scaleByIndices, dite_eq_left ha],
        by simp [scaleByIndices, dite_eq_left ha],
        by simp [scaleByIndices, dite_eq_left ha]⟩
  | a :: as, hall, k + 1, hk => by
      have ha : a < ts.length := hall a (by simp)
      obtain ⟨hks, hE, he⟩ := scaleByIndices_getElem_Ee ts scale (idxs := as)
        (fun x hx => hall x (by simp [hx])) k (by simp at hk ⊢; omega)
      exact ⟨by simp only [scaleByIndices, List.filterMap_cons, dite_eq_left ha, List.length_cons] at hks ⊢; omega,
        by simpa [scaleByIndices, dite_eq_left ha] using hE,
        by simpa [scaleByIndices, dite_eq_left ha] using he⟩

private lemma zipWith_eval_eq_unitSum_scaleByIndices
    (ts : List OrderedUnitTerm) (β : List ℤ) (hblen : β.length = ts.length) :
    let idxs : List ℕ := (List.range ts.length).filter (fun i =>
      if h : i < β.length then β[i]'h ≠ 0 else false)
    let scale : ℕ → ℤ := fun i => if h : i < β.length then β[i]'h else 0
    unitSum (scaleByIndices ts scale idxs) =
      (List.zipWith (fun b t => b * t.eval) β ts).sum := by
  intro idxs scale
  have hgen : ∀ (l : List ℕ), (∀ i ∈ l, i < ts.length) →
      unitSum (scaleByIndices ts scale (l.filter (fun i =>
        if h : i < β.length then β[i]'h ≠ 0 else false))) =
      (l.map fun i =>
        if h : i < ts.length then (if hb : i < β.length then β[i]'hb else 0) * (ts[i]'h).eval
        else 0).sum := by
    intro l
    induction l with
    | nil => intro _; simp [scaleByIndices]
    | cons i rest ih =>
        intro hl
        have hi : i < ts.length := hl i (by simp)
        have hib : i < β.length := by omega
        have ihr := ih (fun j hj => hl j (by simp [hj]))
        by_cases hbz : β[i]'hib ≠ 0
        · have hdec : decide (β[i]'hib ≠ 0) = true := decide_eq_true hbz
          rw [List.filter_cons]
          simp only [dite_eq_left hib, hdec, ↓reduceIte, List.map_cons, List.sum_cons,
            dite_eq_left hi]
          have hsc : scaleByIndices ts scale
              (i :: rest.filter (fun i => if h : i < β.length then decide (β[i]'h ≠ 0) else false)) =
              ⟨β[i]'hib * (ts[i]'hi).coeff, (ts[i]'hi).e, (ts[i]'hi).E⟩ ::
                scaleByIndices ts scale
                  (rest.filter (fun i => if h : i < β.length then decide (β[i]'h ≠ 0) else false)) := by
            simp [scaleByIndices, scale, dite_eq_left hi, dite_eq_left hib]
          rw [hsc, unitSum_cons, ihr]
          simp only [OrderedUnitTerm.eval]; ring
        · push Not at hbz
          have hdec : decide (β[i]'hib ≠ 0) = false := decide_eq_false (by omega)
          rw [List.filter_cons]
          simp only [dite_eq_left hib, List.map_cons, List.sum_cons,
            dite_eq_left hi, hbz, zero_mul, zero_add]
          exact ihr
  have h1 := hgen (List.range ts.length) (fun i hi => List.mem_range.mp hi)
  have hmap_eq : (List.range ts.length).map (fun i =>
      if h : i < ts.length then (if hb : i < β.length then β[i]'hb else 0) * (ts[i]'h).eval
      else 0) = List.zipWith (fun b t => b * t.eval) β ts := by
    refine List.ext_getElem (by simp [hblen]) fun i hi1 _ => ?_
    have hit : i < ts.length := by simp at hi1; exact hi1
    have hib : i < β.length := by omega
    simp [List.getElem_map, List.getElem_range, List.getElem_zipWith,
      dite_eq_left hit, dite_eq_left hib]
  rw [← hmap_eq]; exact h1

private lemma mergeSlice_eval_height_bound {K T : ℕ} {B_ht : ℝ} {q_d : ℤ}
    {ts : List OrderedUnitTerm} (hsl : IsOrderedSlack K T ts)
    {m₀ m₁ : ℕ} (hm : m₀ < m₁) (h1 : m₁ < ts.length)
    (hht : ∀ t ∈ ts, |(t.eval : ℝ)| ≤ B_ht * (2 : ℝ) ^ T * |(q_d : ℝ)|)
    (hB_nn : 0 ≤ B_ht * (2 : ℝ) ^ T * |(q_d : ℝ)|) :
    ∀ t' ∈ mergeSlice ts m₀ m₁,
      |(t'.eval : ℝ)| ≤ (ts.length : ℝ) * B_ht * (2 : ℝ) ^ T * |(q_d : ℝ)| := by
  intro t' ht'
  have h1len : (1 : ℝ) ≤ (ts.length : ℝ) := by exact_mod_cast (show 1 ≤ ts.length by omega)
  have hmul1 : B_ht * (2 : ℝ) ^ T * |(q_d : ℝ)| ≤
      (ts.length : ℝ) * B_ht * (2 : ℝ) ^ T * |(q_d : ℝ)| := by nlinarith
  unfold mergeSlice at ht'
  rw [dite_eq_left ⟨hm, h1⟩] at ht'
  dsimp only at ht'
  split_ifs at ht' with hcz
  · rcases List.mem_append.mp ht' with hpre | hpost
    · exact le_trans (hht t' (List.mem_of_mem_take hpre)) hmul1
    · exact le_trans (hht t' (List.mem_of_mem_drop hpost)) hmul1
  · rcases List.mem_append.mp ht' with hpre_mid | hpost
    · rcases List.mem_append.mp hpre_mid with hpre | hmid
      · exact le_trans (hht t' (List.mem_of_mem_take hpre)) hmul1
      · simp only [List.mem_singleton] at hmid
        subst hmid
        have hmid_b : ∀ t ∈ (ts.drop m₀).take (m₁ - m₀ + 1),
            (ts[m₁]'h1).e ≤ t.e ∧ (ts[m₀]'(by omega)).E ≤ t.E := by
          intro t ht
          obtain ⟨j, hj_len, rfl⟩ := List.getElem_of_mem ht
          rw [List.getElem_take, List.getElem_drop]
          have hj_lt : j < m₁ - m₀ + 1 := by
            have := List.length_take_le (m₁ - m₀ + 1) (ts.drop m₀); omega
          exact ⟨isOrderedSlack_e_anti hsl (by omega) h1 (by omega),
            isOrderedSlack_E_mono hsl (by omega) (by omega) (by omega)⟩
        have hev := sliceMergedCoeff_eval (ts[m₁]'h1).e (ts[m₀]'(by omega)).E hmid_b
        have hcast : ((sliceMergedCoeff ((ts.drop m₀).take (m₁ - m₀ + 1))
            (ts[m₁]'h1).e (ts[m₀]'(by omega)).E * (3 : ℤ) ^ (ts[m₁]'h1).e *
            (2 : ℤ) ^ (ts[m₀]'(by omega)).E : ℤ) : ℝ) =
            (unitSum ((ts.drop m₀).take (m₁ - m₀ + 1)) : ℝ) := by exact_mod_cast hev
        have hsum_bd : ∀ l : List OrderedUnitTerm, (∀ t ∈ l, t ∈ ts) →
            |(unitSum l : ℝ)| ≤ (l.length : ℝ) * (B_ht * (2 : ℝ) ^ T * |(q_d : ℝ)|) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a as ih =>
              intro hm_sub
              have ha := hht a (hm_sub a (by simp))
              have iha := ih (fun x hx => hm_sub x (by simp [hx]))
              simp only [unitSum_cons, Int.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one]
              exact le_trans (abs_add_le _ _) (by nlinarith)
        have hlen_sub : (((ts.drop m₀).take (m₁ - m₀ + 1)).length : ℝ) ≤ (ts.length : ℝ) := by
          have : ((ts.drop m₀).take (m₁ - m₀ + 1)).length ≤ ts.length := by
            rw [List.length_take, List.length_drop]; omega
          exact_mod_cast this
        have hsb := hsum_bd ((ts.drop m₀).take (m₁ - m₀ + 1))
          (fun t ht => List.mem_of_mem_drop (List.mem_of_mem_take ht))
        simp only [OrderedUnitTerm.eval]
        rw [hcast]; nlinarith
    · exact le_trans (hht t' (List.mem_of_mem_drop hpost)) hmul1

private lemma mergeSlice_mem_E_le {K T : ℕ} {ts : List OrderedUnitTerm}
    (hsl : IsOrderedSlack K T ts) {m₀ m₁ : ℕ} (hm : m₀ < m₁) (h1 : m₁ < ts.length) :
    ∀ t' ∈ mergeSlice ts m₀ m₁, t'.E ≤ (ts[ts.length - 1]'(by omega)).E := by
  intro t' hmem
  unfold mergeSlice at hmem
  rw [dite_eq_left ⟨hm, h1⟩] at hmem
  dsimp only at hmem
  split_ifs at hmem with hcz
  · rcases List.mem_append.mp hmem with hpre | hpost
    · obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hpre
      have hE := congrArg OrderedUnitTerm.E hj_eq
      rw [← hE, List.getElem_take]
      have hj_lt : j < m₀ := by have := List.length_take_le m₀ ts; omega
      exact isOrderedSlack_E_mono hsl (by omega) (by omega) (by omega)
    · obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hpost
      have hE := congrArg OrderedUnitTerm.E hj_eq
      rw [← hE, List.getElem_drop]
      exact isOrderedSlack_E_mono hsl (by rw [List.length_drop] at hj; omega) (by omega) (by
        rw [List.length_drop] at hj; omega)
  · rcases List.mem_append.mp hmem with hpre_mid | hpost
    · rcases List.mem_append.mp hpre_mid with hpre | hmid
      · obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hpre
        have hE := congrArg OrderedUnitTerm.E hj_eq
        rw [← hE, List.getElem_take]
        have hj_lt : j < m₀ := by have := List.length_take_le m₀ ts; omega
        exact isOrderedSlack_E_mono hsl (by omega) (by omega) (by omega)
      · simp only [List.mem_singleton] at hmid
        rw [hmid]
        exact isOrderedSlack_E_mono hsl (by omega) (by omega) (by omega)
    · obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hpost
      have hE := congrArg OrderedUnitTerm.E hj_eq
      rw [← hE, List.getElem_drop]
      exact isOrderedSlack_E_mono hsl (by rw [List.length_drop] at hj; omega) (by omega) (by
        rw [List.length_drop] at hj; omega)

/-- **Pillar 2 (Unconditional Strong-Induction Discharge of Ordered `K`-Slack Systems):**
Assuming only textbook Schlickewei (1977) `SchlickeweiSAdicSubspaceProp`, with **zero**
Collatz-specific non-degeneracy hypotheses, every ordered `K`-slack system obeys either terminal
altitude collapse `2^(T - E_last) * |q_d| ≤ C` or `2^T ≤ C * |q₀| * (2^T * |q_d|)^ε`. -/
theorem schlickewei_discharges_ordered_slack_system
    (hS : SchlickeweiSAdicSubspaceProp) :
    ∀ (cs : List ℤ) (K : ℕ) (B_ht ε : ℝ),
      cs ≠ [] → (∀ c ∈ cs, c ≠ 0) → 1 ≤ B_ht → 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (T : ℕ) (X₀ q_d q₀ : ℤ) (ts : List OrderedUnitTerm),
          1 ≤ T → X₀ % 2 = 1 → 1 ≤ |q₀| → 1 ≤ |q_d| →
          (∃ e₀ : ℕ, X₀ = (3 : ℤ) ^ e₀ * q₀) →
          ts.map (·.coeff) = cs →
          IsOrderedSlack K T ts →
          (∀ h : 0 < ts.length, (ts[0]'h).E = 0) →
          X₀ + unitSum ts = (2 : ℤ) ^ T * q_d →
          (∀ t ∈ ts, |(t.eval : ℝ)| ≤ B_ht * (2 : ℝ) ^ T * |(q_d : ℝ)|) →
          (∃ hl : ts.length - 1 < ts.length,
            ((2 : ℝ) ^ (T - (ts[ts.length - 1]'hl).E)) * |(q_d : ℝ)| ≤ C) ∨
          (2 : ℝ) ^ T ≤ C * |(q₀ : ℝ)| * ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ ε := by
  intro cs
  induction hlen : cs.length using Nat.strong_induction_on generalizing cs with
  | ind n ih =>
      intro K B_ht ε hne hnz hB_ht hε
      have hn_pos : 1 ≤ n := by rw [← hlen]; exact List.length_pos_iff.mpr hne
      have hB_pos : 0 < B_ht := by linarith
      have hBe_pos : 0 < B_ht ^ (-ε) := Real.rpow_pos_of_pos hB_pos (-ε)
      obtain ⟨H, hH_spec, hH_cover⟩ := hS n hn_pos cs hlen hnz B_ht (B_ht ^ (-ε)) ε hB_ht hBe_pos hε
      let suppOf : List ℤ → List ℤ × List ℕ × List ℤ := fun β =>
        let γ := List.zipWith (fun b c => b * c) β cs
        let idxs := (List.range n).filter (fun i =>
          if hi : i < γ.length then γ[i]'hi ≠ 0 else false)
        (γ, idxs, idxs.filterMap fun i => if hi : i < γ.length then some (γ[i]'hi) else none)
      have hsupp_nz : ∀ (β : List ℤ), β.length = n → ∀ c ∈ (suppOf β).2.2, c ≠ 0 := by
        intro β _ c hc
        dsimp only [suppOf] at hc
        obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hc
        by_cases h1 : i < (List.zipWith (fun b c => b * c) β cs).length
        · simp only [dite_eq_left h1, Option.some.injEq] at hi_eq
          subst hi_eq
          have hf := (List.mem_filter.mp hi_mem).2
          have hnz_g : (List.zipWith (fun b c => b * c) β cs)[i]'h1 ≠ 0 := by
            simpa only [dite_eq_left h1, decide_eq_true_eq] using hf
          exact hnz_g
        · simp only [dite_eq_right h1, reduceCtorEq] at hi_eq
      let C_of_case2 : List ℤ → ℕ := fun β =>
        if hβ : β.length = n then
          let s := suppOf β
          if hs : s.2.2 ≠ [] then
            let M_b := Classical.choose (alpha0_eq_zero_bounded_vanishing_prefix s.2.2 (n * K)
              hs (hsupp_nz β hβ))
            (Finset.range n ×ˢ Finset.range n).sup fun mm =>
              if hm : mm.1 < mm.2 ∧ mm.2 < n then
                (mergeSliceCoeffFinset cs mm.1 mm.2 M_b).sup fun cs' =>
                  if hcs' : cs' ≠ [] ∧ cs'.length < n ∧ (∀ c ∈ cs', c ≠ 0) then
                    Nat.ceil (Classical.choose (ih cs'.length hcs'.2.1 cs' rfl
                      (n * K + M_b) ((n : ℝ) * B_ht) ε hcs'.1 hcs'.2.2
                      (by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_pos]) hε))
                  else 0
              else 0
          else 1
        else 1
      let C_of_hyp : (ℤ × List ℤ) → ℕ := fun p =>
        if p.1 ≠ 0 then
          let β' := p.2.map fun b => b - p.1
          if hβ' : β'.length = n then
            let s := suppOf β'
            if hs : s.2.2 ≠ [] then
              Classical.choose (alpha0_ne_zero_altitude_collapse s.2.2 (n * K) hs
                (hsupp_nz β' hβ'))
            else 1
          else 1
        else C_of_case2 p.2
      let C_nat : ℕ := max 1 (H.sup C_of_hyp)
      refine ⟨(C_nat : ℝ), by exact_mod_cast (show 0 < C_nat by omega), ?_⟩
      intro T X₀ q_d q₀ ts hT hX0_odd hq0_ge1 hqd_ge1 hX0_form hmap hsl hE0 hsum hht
      have hts_len : ts.length = n := by
        have := congrArg List.length hmap; simp only [List.length_map] at this; omega
      by_cases hsmall : |(q₀ : ℝ)| * B_ht ^ (-ε) <
          (2 : ℝ) ^ T * (B_ht * (2 : ℝ) ^ T * |(q_d : ℝ)|) ^ (-ε)
      · obtain ⟨p, hp_mem, hp_eq⟩ := hH_cover T X₀ q_d q₀ ts hT hX0_odd hq0_ge1 hqd_ge1 hX0_form
          hmap hsum hht hsmall
        have hp_spec := hH_spec p hp_mem
        have hC_le_nat : C_of_hyp p ≤ C_nat :=
          le_trans (Finset.le_sup (f := C_of_hyp) hp_mem) (le_max_right 1 _)
        have hprep_supp : ∀ (β : List ℤ), β.length = n →
            let s := suppOf β
            s.2.1 = (List.range ts.length).filter (fun i =>
              if h : i < β.length then β[i]'h ≠ 0 else false) ∧
            s.2.1.Pairwise (· < ·) ∧
            (scaleByIndices ts (fun i => if h : i < β.length then β[i]'h else 0) s.2.1).map
              (·.coeff) = s.2.2 ∧
            unitSum (scaleByIndices ts (fun i => if h : i < β.length then β[i]'h else 0) s.2.1) =
              (List.zipWith (fun b t => b * t.eval) β ts).sum := by
          intro β hblen
          dsimp only [suppOf]
          have hγ_len : (List.zipWith (fun b c => b * c) β cs).length = n := by
            simp [List.length_zipWith, hblen, hlen]
          have hidxs_eq : (List.range n).filter (fun i =>
              if hi : i < (List.zipWith (fun b c => b * c) β cs).length then
                (List.zipWith (fun b c => b * c) β cs)[i]'hi ≠ 0
              else false) = (List.range ts.length).filter (fun i =>
                if h : i < β.length then β[i]'h ≠ 0 else false) := by
            rw [hts_len]; refine List.filter_congr fun i hi => ?_
            have hin := List.mem_range.mp hi
            have hiγ : i < (List.zipWith (fun b c => b * c) β cs).length := by omega
            have hib : i < β.length := by omega
            have hics : i < cs.length := by omega
            simp only [dite_eq_left hiγ, dite_eq_left hib, List.getElem_zipWith]
            have hcsi : cs[i]'hics ≠ 0 := hnz _ (List.getElem_mem hics)
            simp [hcsi]
          refine ⟨hidxs_eq, List.Pairwise.filter _ List.pairwise_lt_range, ?_, ?_⟩
          · rw [scaleByIndices, List.map_filterMap]
            refine List.filterMap_congr fun i hi => ?_
            have hin := List.mem_range.mp (List.mem_filter.mp hi).1
            have hit : i < ts.length := by omega
            have hib : i < β.length := by omega
            have hiγ : i < (List.zipWith (fun b c => b * c) β cs).length := by omega
            simp only [Option.map_some, dite_eq_left hit, dite_eq_left hib, dite_eq_left hiγ]
            congr 1
            have htc : (ts[i]'hit).coeff = cs[i]'(by omega) := by
              have := congrArg (fun l : List ℤ => l[i]?) hmap
              simp [hit, show i < cs.length by omega] at this; exact this
            simp [List.getElem_zipWith, htc]
          · rw [hidxs_eq]; exact zipWith_eval_eq_unitSum_scaleByIndices ts β (by omega)
        by_cases hα0 : p.1 ≠ 0
        · left
          let β' : List ℤ := p.2.map fun b => b - p.1
          have hβ'_len : β'.length = n := by simp [β', hp_spec.1]
          have hps := hprep_supp β' hβ'_len
          let s := suppOf β'
          let scale' : ℕ → ℤ := fun i => if h : i < β'.length then β'[i]'h else 0
          let ts_supp := scaleByIndices ts scale' s.2.1
          have hzip_elim : (List.zipWith (fun b t => b * t.eval) β' ts).sum =
              (2 : ℤ) ^ T * (-p.1 * q_d) := by
            have hdiff : ∀ (l₁ : List ℤ) (l₂ : List OrderedUnitTerm), l₁.length = l₂.length →
                (List.zipWith (fun b t => (b - p.1) * t.eval) l₁ l₂).sum =
                (List.zipWith (fun b t => b * t.eval) l₁ l₂).sum - p.1 * unitSum l₂ := by
              intro l₁ l₂
              induction l₁ generalizing l₂ with
              | nil => intro hl; cases l₂ <;> simp at hl ⊢
              | cons b bs ihb =>
                  intro hl; cases l₂ with
                  | nil => simp at hl
                  | cons t trest =>
                      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
                      simp only [List.zipWith_cons_cons, List.sum_cons, unitSum_cons]
                      linarith [ihb trest hl]
            have hz := hdiff p.2 ts (by rw [hp_spec.1, hts_len])
            have hm : List.zipWith (fun b t => b * t.eval) β' ts =
                List.zipWith (fun b t => (b - p.1) * t.eval) p.2 ts := by
              simp [β', List.zipWith_map_left]
            have hmul := congrArg (p.1 * ·) hsum
            rw [hm, hz]; linarith [hp_eq, hmul]
          have hsum_supp : unitSum ts_supp = (2 : ℤ) ^ T * (-p.1 * q_d) := by
            rw [hps.2.2.2, hzip_elim]
          have hall_lt : ∀ i ∈ s.2.1, i < ts.length := fun i hi => by
            rw [hps.1] at hi; exact List.mem_range.mp (List.mem_filter.mp hi).1
          have hidxs_ne : s.2.1 ≠ [] := by
            intro hnil
            have h0 : unitSum ts_supp = 0 := by
              change unitSum (scaleByIndices ts scale' s.2.1) = 0
              rw [hnil]; simp [scaleByIndices]
            have hqd_nz : q_d ≠ 0 := by
              intro hz; simp [hz] at hqd_ge1
            have hne_rhs : (2 : ℤ) ^ T * (-p.1 * q_d) ≠ 0 :=
              mul_ne_zero (by positivity) (mul_ne_zero (neg_ne_zero.mpr hα0) hqd_nz)
            exact hne_rhs (hsum_supp.symm.trans h0)
          have hsupp_ne : s.2.2 ≠ [] := by
            intro hnil
            have h0 : ts_supp.length = 0 := by
              have := congrArg List.length hps.2.2.1; rw [hnil] at this; simpa using this
            rw [scaleByIndices_length ts scale' hall_lt] at h0
            exact hidxs_ne (List.eq_nil_of_length_eq_zero h0)
          have hsl_supp : IsOrderedSlack (n * K) T ts_supp := by
            rw [← hts_len]
            exact scaleByIndices_isOrderedSlack hsl hidxs_ne hps.2.1 (fun i hi => by
              have hit := hall_lt i hi
              rw [hps.1] at hi
              have hf := (List.mem_filter.mp hi).2
              have hib : i < β'.length := by omega
              exact ⟨hit, by simpa [scale', dite_eq_left hib] using hf⟩)
          have hqd_nz : q_d ≠ 0 := by intro hz; simp [hz] at hqd_ge1
          obtain ⟨hl_s, hbd_s⟩ := (Classical.choose_spec
            (alpha0_ne_zero_altitude_collapse s.2.2 (n * K) hsupp_ne (hsupp_nz β' hβ'_len)))
            T (-p.1 * q_d) ts_supp hps.2.2.1 hsl_supp
            (mul_ne_zero (neg_ne_zero.mpr hα0) hqd_nz) hsum_supp
          have hE_last_le : (ts_supp[ts_supp.length - 1]'hl_s).E ≤ (ts[ts.length - 1]'(by omega)).E := by
            have hlen_s : ts_supp.length - 1 < s.2.1.length := by
              have hlen_eq : ts_supp.length = s.2.1.length := scaleByIndices_length ts scale' hall_lt
              have hpos : 0 < ts_supp.length := by
                exact List.length_pos_iff.mpr (by
                  intro he; rw [he] at hl_s; simp at hl_s)
              omega
            obtain ⟨hks, hE_eq, _⟩ := scaleByIndices_getElem_Ee ts scale' hall_lt _ hlen_s
            rw [hE_eq]
            have hlt_ts : s.2.1[ts_supp.length - 1]'hlen_s < ts.length :=
              hall_lt _ (List.getElem_mem hlen_s)
            exact isOrderedSlack_E_mono hsl hlt_ts (by omega) (by omega)
          have hC_eq : C_of_hyp p = Classical.choose
              (alpha0_ne_zero_altitude_collapse s.2.2 (n * K) hsupp_ne (hsupp_nz β' hβ'_len)) := by
            dsimp only [C_of_hyp]
            rw [ite_eq_left hα0, dite_eq_left hβ'_len, dite_eq_left hsupp_ne]
          refine ⟨by omega, ?_⟩
          have hpow_le : (2 : ℤ) ^ (T - (ts[ts.length - 1]'(by omega)).E) ≤
              (2 : ℤ) ^ (T - (ts_supp[ts_supp.length - 1]'hl_s).E) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hqd_le : |q_d| ≤ |-p.1 * q_d| := by
            rw [abs_mul, abs_neg]; nlinarith [Int.one_le_abs hα0, abs_nonneg q_d]
          exact_mod_cast le_trans (mul_le_mul hpow_le hqd_le (abs_nonneg _) (by positivity))
            (le_trans hbd_s (by exact_mod_cast (show _ ≤ C_nat by rw [← hC_eq]; exact hC_le_nat)))
        · push Not at hα0
          rw [hα0, zero_mul, zero_add] at hp_eq
          have hβ_nz : ∃ b ∈ p.2, b ≠ 0 := by
            rcases hp_spec.2 with h1 | h2
            · exact absurd hα0 h1
            · exact h2
          have hps := hprep_supp p.2 hp_spec.1
          let s := suppOf p.2
          let scale : ℕ → ℤ := fun i => if h : i < p.2.length then p.2[i]'h else 0
          let ts_supp := scaleByIndices ts scale s.2.1
          have hall_lt : ∀ i ∈ s.2.1, i < ts.length := fun i hi => by
            rw [hps.1] at hi; exact List.mem_range.mp (List.mem_filter.mp hi).1
          have hidxs_ne : s.2.1 ≠ [] := by
            obtain ⟨b, hb_mem, hb_ne⟩ := hβ_nz
            obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem hb_mem
            intro hnil
            have hin : i ∈ s.2.1 := by
              rw [hps.1]
              exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by
                simp only [dite_eq_left hi_len, decide_eq_true_eq]; exact hb_ne⟩
            rw [hnil] at hin; simp at hin
          have hsupp_ne : s.2.2 ≠ [] := by
            intro hnil
            have h0 : ts_supp.length = 0 := by
              have := congrArg List.length hps.2.2.1; rw [hnil] at this; simpa using this
            rw [scaleByIndices_length ts scale hall_lt] at h0
            exact hidxs_ne (List.eq_nil_of_length_eq_zero h0)
          have hsl_supp : IsOrderedSlack (n * K) T ts_supp := by
            rw [← hts_len]
            exact scaleByIndices_isOrderedSlack hsl hidxs_ne hps.2.1 (fun i hi => by
              have hit := hall_lt i hi
              rw [hps.1] at hi
              have hf := (List.mem_filter.mp hi).2
              have hib : i < p.2.length := by omega
              exact ⟨hit, by simpa [scale, dite_eq_left hib] using hf⟩)
          have hsum_supp : unitSum ts_supp = 0 := by rw [hps.2.2.2]; exact hp_eq
          let M_b := Classical.choose (alpha0_eq_zero_bounded_vanishing_prefix s.2.2 (n * K)
            hsupp_ne (hsupp_nz p.2 hp_spec.1))
          obtain ⟨m, hm2, hm_le, _, h0s, hms, hE_s, he_s⟩ :=
            (Classical.choose_spec (alpha0_eq_zero_bounded_vanishing_prefix s.2.2 (n * K)
              hsupp_ne (hsupp_nz p.2 hp_spec.1))) T ts_supp hps.2.2.1 hsl_supp hsum_supp
          have hlen_eq : ts_supp.length = s.2.1.length := scaleByIndices_length ts scale hall_lt
          have h0_i : 0 < s.2.1.length := by omega
          have hm_i : m - 1 < s.2.1.length := by omega
          let m₀ := s.2.1[0]'h0_i
          let m₁ := s.2.1[m - 1]'hm_i
          have hm0_lt_m1 : m₀ < m₁ := (List.pairwise_iff_getElem.mp hps.2.1) 0 (m - 1) h0_i hm_i (by omega)
          have hm1_lt_ts : m₁ < ts.length := hall_lt _ (List.getElem_mem hm_i)
          have hm1_lt_n : m₁ < n := by omega
          obtain ⟨h0s', h0E_eq, h0e_eq⟩ := scaleByIndices_getElem_Ee ts scale hall_lt 0 h0_i
          obtain ⟨hms', hmE_eq, hme_eq⟩ := scaleByIndices_getElem_Ee ts scale hall_lt (m - 1) hm_i
          have hE_span : (ts[m₁]'hm1_lt_ts).E - (ts[m₀]'(by omega)).E ≤ M_b := by
            rw [← hmE_eq, ← h0E_eq]; exact hE_s
          have he_span : (ts[m₀]'(by omega)).e - (ts[m₁]'hm1_lt_ts).e ≤ M_b := by
            rw [← h0e_eq, ← hme_eq]; exact he_s
          let ts' := mergeSlice ts m₀ m₁
          have hts'_len_lt : ts'.length < n := by rw [← hts_len]; exact mergeSlice_length_lt hm0_lt_m1 hm1_lt_ts
          have hts'_sum : X₀ + unitSum ts' = (2 : ℤ) ^ T * q_d := by
            rw [mergeSlice_unitSum hsl hm0_lt_m1 hm1_lt_ts]; exact hsum
          obtain ⟨hts'_pos, hts'_E0⟩ :=
            mergeSlice_ne_nil_and_E0_zero_of_odd_X0 hT hX0_odd hsl hsum hE0 hm0_lt_m1 hm1_lt_ts
          have hts'_ne : ts' ≠ [] := List.ne_nil_of_length_pos hts'_pos
          have hsl' : IsOrderedSlack (n * K + M_b) T ts' := by
            rw [← hts_len]; exact mergeSlice_isOrderedSlack hsl hm0_lt_m1 hm1_lt_ts hE_span he_span hts'_ne
          have hht' : ∀ t' ∈ ts', |(t'.eval : ℝ)| ≤ (n : ℝ) * B_ht * (2 : ℝ) ^ T * |(q_d : ℝ)| := by
            rw [← hts_len]; exact mergeSlice_eval_height_bound hsl hm0_lt_m1 hm1_lt_ts hht (by positivity)
          let cs' := ts'.map (·.coeff)
          have hcs'_mem := mergeSlice_coeff_mem_finset hmap hsl hm0_lt_m1 hm1_lt_ts hE_span he_span
          have hcs'_ne : cs' ≠ [] := by simp [cs', hts'_ne]
          have hcs'_len : cs'.length < n := by simp [cs', hts'_len_lt]
          have hcs'_nz : ∀ c ∈ cs', c ≠ 0 := fun c hc => by
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
            exact isOrderedSlack_all_coeff_ne_zero hsl' t ht
          have hB_new : 1 ≤ (n : ℝ) * B_ht := by
            nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_pos]
          have hih_spec := Classical.choose_spec (ih cs'.length hcs'_len cs' rfl
            (n * K + M_b) ((n : ℝ) * B_ht) ε hcs'_ne hcs'_nz hB_new hε)
          have hih_le_C : Classical.choose (ih cs'.length hcs'_len cs' rfl
              (n * K + M_b) ((n : ℝ) * B_ht) ε hcs'_ne hcs'_nz hB_new hε) ≤ (C_nat : ℝ) := by
            have hC_eq : C_of_hyp p = C_of_case2 p.2 := by
              dsimp only [C_of_hyp]; rw [ite_eq_right (not_not.mpr hα0)]
            have hc2_eq : C_of_case2 p.2 = (Finset.range n ×ˢ Finset.range n).sup (fun mm =>
                if hm : mm.1 < mm.2 ∧ mm.2 < n then
                  (mergeSliceCoeffFinset cs mm.1 mm.2 M_b).sup fun cs'' =>
                    if hcs'' : cs'' ≠ [] ∧ cs''.length < n ∧ (∀ c ∈ cs'', c ≠ 0) then
                      Nat.ceil (Classical.choose (ih cs''.length hcs''.2.1 cs'' rfl
                        (n * K + M_b) ((n : ℝ) * B_ht) ε hcs''.1 hcs''.2.2
                        (by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_pos]) hε))
                    else 0
                else 0) := by
              dsimp only [C_of_case2]
              rw [dite_eq_left hp_spec.1, dite_eq_left hsupp_ne]
            have hceil_le : Nat.ceil (Classical.choose (ih cs'.length hcs'_len cs' rfl
                (n * K + M_b) ((n : ℝ) * B_ht) ε hcs'_ne hcs'_nz hB_new hε)) ≤ C_of_hyp p := by
              rw [hC_eq, hc2_eq]
              refine le_trans ?_ (Finset.le_sup (b := (m₀, m₁)) (Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hm1_lt_n⟩))
              dsimp only; rw [dite_eq_left ⟨hm0_lt_m1, hm1_lt_n⟩]
              refine le_trans ?_ (Finset.le_sup (b := cs') hcs'_mem)
              rw [dite_eq_left ⟨hcs'_ne, hcs'_len, hcs'_nz⟩]
            exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hceil_le hC_le_nat)
          rcases hih_spec.2 T X₀ q_d q₀ ts' hT hX0_odd hq0_ge1 hqd_ge1 hX0_form rfl hsl'
              (fun _ => hts'_E0) hts'_sum hht' with ⟨hl', hbd'⟩ | hrh
          · left
            refine ⟨by omega, ?_⟩
            have hE_le : (ts'[ts'.length - 1]'hl').E ≤ (ts[ts.length - 1]'(by omega)).E :=
              mergeSlice_mem_E_le hsl hm0_lt_m1 hm1_lt_ts _ (List.getElem_mem hl')
            have hpow_le : (2 : ℝ) ^ (T - (ts[ts.length - 1]'(by omega)).E) ≤
                (2 : ℝ) ^ (T - (ts'[ts'.length - 1]'hl').E) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact le_trans (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _))
              (le_trans hbd' hih_le_C)
          · right
            have hr_nn : 0 ≤ |(q₀ : ℝ)| * ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ ε :=
              mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
            rw [mul_assoc] at hrh ⊢
            exact le_trans hrh (mul_le_mul_of_nonneg_right hih_le_C hr_nn)
      · right
        push Not at hsmall
        have hqd_pos : (0 : ℝ) < |(q_d : ℝ)| := by exact_mod_cast (show 0 < |q_d| by omega)
        have hpos_prod : 0 < (2 : ℝ) ^ T * |(q_d : ℝ)| := mul_pos (by positivity) hqd_pos
        rw [mul_assoc, Real.mul_rpow (le_of_lt hB_pos) (le_of_lt hpos_prod)] at hsmall
        have hmul_cancel : (2 : ℝ) ^ T * ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ (-ε) ≤ |(q₀ : ℝ)| := by
          nlinarith [hBe_pos]
        have hp_pos : 0 < ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ ε := Real.rpow_pos_of_pos hpos_prod ε
        have hinv : ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ (-ε) * ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ ε = 1 := by
          rw [← Real.rpow_add hpos_prod, neg_add_cancel, Real.rpow_zero]
        have h1 : (2 : ℝ) ^ T ≤ |(q₀ : ℝ)| * ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ ε := by
          calc (2 : ℝ) ^ T
              = (2 : ℝ) ^ T * (((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ (-ε) *
                  ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ ε) := by rw [hinv, mul_one]
            _ = ((2 : ℝ) ^ T * ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ (-ε)) *
                  ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ ε := by ring
            _ ≤ |(q₀ : ℝ)| * ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ ε :=
                  mul_le_mul_of_nonneg_right hmul_cancel (le_of_lt hp_pos)
        have hC_ge1 : (1 : ℝ) ≤ (C_nat : ℝ) := by exact_mod_cast le_max_left 1 (H.sup C_of_hyp)
        nlinarith [h1, mul_nonneg (abs_nonneg (q₀ : ℝ)) (Real.rpow_nonneg (le_of_lt hpos_prod) ε)]

end

end CollatzAnalytic.SchlickeweiOrderedSlackBase

/- APAF Bioinformatics | SchlickeweiOrderedSlackBase.lean | Approved | 2026-12-19 -/
