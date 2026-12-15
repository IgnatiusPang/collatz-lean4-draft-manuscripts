/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzSynthesis.FirstPassageCylinderChernoff

/-!
# `CollatzSynthesis.FirstPassageStabParams`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic
noncomputable section

theorem geomRealTupleExpect_dev_two_mul_le (m Δ : ℕ) (hm : 1 ≤ m) :
    geomRealTupleExpect m
        (fun l => if 2 * m + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * m then 1 else 0) ≤
      2 * Real.exp (-(min ((Δ : ℝ) ^ 2 / (32 * (m : ℝ))) ((Δ : ℝ) / 8))) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let ε : ℝ := min ((Δ : ℝ) / (8 * (m : ℝ))) (1 / 2)
  have hε_nn : 0 ≤ ε := le_min (by positivity) (by norm_num)
  have hε_le : ε ≤ 1 / 2 := min_le_right _ _
  have hε_le_ratio : ε ≤ (Δ : ℝ) / (8 * (m : ℝ)) := min_le_left _ _
  let eff : ℝ := min ((Δ : ℝ) ^ 2 / (32 * (m : ℝ))) ((Δ : ℝ) / 8)
  have heff_bd : 2 * (m : ℝ) * ε ^ 2 - (ε / 2) * (Δ : ℝ) ≤ -eff := by
    by_cases hcase : (Δ : ℝ) / (8 * (m : ℝ)) ≤ 1 / 2
    · have hε_eq : ε = (Δ : ℝ) / (8 * (m : ℝ)) := min_eq_left hcase
      have heff_le : eff ≤ (Δ : ℝ) ^ 2 / (32 * (m : ℝ)) := min_le_left _ _
      rw [hε_eq]
      have hcalc : 2 * (m : ℝ) * ((Δ : ℝ) / (8 * (m : ℝ))) ^ 2 - (((Δ : ℝ) / (8 * (m : ℝ))) / 2) * (Δ : ℝ) =
          -((Δ : ℝ) ^ 2 / (32 * (m : ℝ))) := by
        field_simp [hm_pos.ne']; ring
      linarith
    · have hgt : 1 / 2 < (Δ : ℝ) / (8 * (m : ℝ)) := lt_of_not_ge hcase
      have hε_eq : ε = 1 / 2 := min_eq_right (le_of_lt hgt)
      have hm_lt : 4 * (m : ℝ) < (Δ : ℝ) := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ))).mp hgt
        linarith
      have heff_le : eff ≤ (Δ : ℝ) / 8 := min_le_right _ _
      rw [hε_eq]
      linarith
  have hexp_inv_base : (1 - ε ^ 2)⁻¹ ≤ Real.exp (2 * ε ^ 2) := by
    have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
    have hpos1 : 0 < 1 - ε ^ 2 := by nlinarith
    have hpoly : (1 - ε ^ 2)⁻¹ ≤ 1 + 2 * ε ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos1]
      nlinarith
    exact le_trans hpoly (by have := Real.add_one_le_exp (2 * ε ^ 2); linarith)
  have hpow_base_le : (1 / ((1 - ε) * (1 + ε))) ^ m ≤ Real.exp (2 * (m : ℝ) * ε ^ 2) := by
    have hmul_eq : 1 / ((1 - ε) * (1 + ε)) = (1 - ε ^ 2)⁻¹ := by
      rw [one_div]; ring_nf
    rw [hmul_eq]
    have hpos1 : 0 < 1 - ε ^ 2 := by nlinarith
    calc
      ((1 - ε ^ 2)⁻¹) ^ m ≤ (Real.exp (2 * ε ^ 2)) ^ m :=
        pow_le_pow_left₀ (inv_nonneg.mpr hpos1.le) hexp_inv_base m
      _ = Real.exp ((m : ℝ) * (2 * ε ^ 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * (m : ℝ) * ε ^ 2) := by ring_nf
  -- Upper tail: `2 * m + Δ ≤ l.sum`
  have hup :
      geomRealTupleExpect m (fun l => if 2 * m + Δ ≤ l.sum then 1 else 0) ≤
        Real.exp (-eff) := by
    let r : ℝ := 1 + ε
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt2 : r < 2 := by dsimp [r]; linarith
    have hr_ge1 : 1 ≤ r := by dsimp [r]; linarith
    let f : ℕ → ℝ := fun a => r ^ a
    have hf_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * f (k + 1)) := by
      have : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * r ^ (k + 1)) =
          fun k => (r / 2) * (r / 2) ^ k := by
        funext k; rw [pow_succ', pow_succ']; ring
      rw [this]
      exact (summable_geometric_of_lt_one (by positivity) (by dsimp [r]; linarith)).mul_left _
    have hE_f : geomRealExpect f = r / (2 - r) := by
      unfold geomRealExpect
      dsimp [f]
      simpa [geomRealExpect] using geomRealExpect_pow_ratio (by linarith) hr_lt2
    let C : ℝ := r⁻¹ ^ (2 * m + Δ)
    have hmaj : ∀ (l : List ℕ), l.length = m → (∀ a ∈ l, 1 ≤ a) → 2 * m + Δ ≤ l.sum →
        1 ≤ C * (l.map f).prod := by
      have hprod_eq : ∀ (xs : List ℕ), (xs.map f).prod = r ^ xs.sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons a t iht => simp only [f, List.map_cons, List.prod_cons, List.sum_cons]; rw [iht, pow_add]
      intro l _ _ hsum
      rw [hprod_eq l]
      have hpow_le : r ^ (2 * m + Δ) ≤ r ^ l.sum := pow_le_pow_right₀ hr_ge1 hsum
      calc
        1 = C * r ^ (2 * m + Δ) := by
            dsimp [C]; rw [← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow]
        _ ≤ C * r ^ l.sum := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hgi := geomRealTupleExpect_indicator_le_prod (m := m) (P := fun l => 2 * m + Δ ≤ l.sum)
      (f := f) (C := C) (by positivity) (fun a => by dsimp [f]; positivity) hf_sum hmaj
    have hC_eq : C * (r / (2 - r)) ^ m = r⁻¹ ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m := by
      dsimp [C, r]
      have h2r : 2 - (1 + ε) = 1 - ε := by ring
      rw [h2r, pow_add (1 + ε)⁻¹ (2 * m) Δ]
      have hinv1 : ((1 + ε)⁻¹) ^ 2 * ((1 + ε) / (1 - ε)) = 1 / ((1 - ε) * (1 + ε)) := by
        field_simp [hr_pos.ne', (by linarith : 1 - ε ≠ 0)]
      calc
        (1 + ε)⁻¹ ^ (2 * m) * (1 + ε)⁻¹ ^ Δ * ((1 + ε) / (1 - ε)) ^ m
            = (1 + ε)⁻¹ ^ Δ * ((((1 + ε)⁻¹) ^ 2) ^ m * ((1 + ε) / (1 - ε)) ^ m) := by
              rw [pow_mul]; ring
        _ = (1 + ε)⁻¹ ^ Δ * ((((1 + ε)⁻¹) ^ 2 * ((1 + ε) / (1 - ε))) ^ m) := by rw [← mul_pow]
        _ = (1 + ε)⁻¹ ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m := by rw [hinv1]
    have hr_exp : r⁻¹ ^ Δ ≤ Real.exp (-(ε / 2) * (Δ : ℝ)) := by
      have hb := one_add_inv_le_exp_neg_half hε_nn (by linarith)
      calc
        r⁻¹ ^ Δ ≤ (Real.exp (-(ε / 2))) ^ Δ := pow_le_pow_left₀ (by positivity) hb Δ
        _ = Real.exp ((Δ : ℝ) * (-(ε / 2))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(ε / 2) * (Δ : ℝ)) := by ring_nf
    refine le_trans hgi ?_
    rw [hE_f, hC_eq]
    have hbase_nn : 0 ≤ (1 / ((1 - ε) * (1 + ε))) ^ m := by
      have : 0 < 1 - ε := by linarith
      positivity
    calc
      r⁻¹ ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m
          ≤ Real.exp (-(ε / 2) * (Δ : ℝ)) * Real.exp (2 * (m : ℝ) * ε ^ 2) :=
            mul_le_mul hr_exp hpow_base_le hbase_nn (Real.exp_pos _).le
      _ = Real.exp (2 * (m : ℝ) * ε ^ 2 - (ε / 2) * (Δ : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-eff) := Real.exp_le_exp.mpr heff_bd
  -- Lower tail: `l.sum + Δ ≤ 2 * m`
  have hlo :
      geomRealTupleExpect m (fun l => if l.sum + Δ ≤ 2 * m then 1 else 0) ≤
        Real.exp (-eff) := by
    by_cases hΔ : Δ ≤ 2 * m
    · let r : ℝ := 1 - ε
      have hr_pos : 0 < r := by dsimp [r]; linarith
      have hr_le1 : r ≤ 1 := by dsimp [r]; linarith
      have hr_lt2 : r < 2 := by dsimp [r]; linarith
      let f : ℕ → ℝ := fun a => r ^ a
      have hf_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * f (k + 1)) := by
        have : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * r ^ (k + 1)) =
            fun k => (r / 2) * (r / 2) ^ k := by
          funext k; rw [pow_succ', pow_succ']; ring
        rw [this]
        exact (summable_geometric_of_lt_one (by positivity) (by dsimp [r]; linarith)).mul_left _
      have hE_f : geomRealExpect f = r / (2 - r) := by
        unfold geomRealExpect
        dsimp [f]
        simpa [geomRealExpect] using geomRealExpect_pow_ratio (by linarith) hr_lt2
      let C : ℝ := r⁻¹ ^ (2 * m - Δ)
      have hmaj : ∀ (l : List ℕ), l.length = m → (∀ a ∈ l, 1 ≤ a) → l.sum + Δ ≤ 2 * m →
          1 ≤ C * (l.map f).prod := by
        have hprod_eq : ∀ (xs : List ℕ), (xs.map f).prod = r ^ xs.sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons a t iht => simp only [f, List.map_cons, List.prod_cons, List.sum_cons]; rw [iht, pow_add]
        intro l _ _ hsum
        rw [hprod_eq l]
        have hpow_le : r ^ (2 * m - Δ) ≤ r ^ l.sum :=
          pow_le_pow_of_le_one hr_pos.le hr_le1 (by omega)
        calc
          1 = C * r ^ (2 * m - Δ) := by
              dsimp [C]; rw [← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow]
          _ ≤ C * r ^ l.sum := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hgi := geomRealTupleExpect_indicator_le_prod (m := m) (P := fun l => l.sum + Δ ≤ 2 * m)
        (f := f) (C := C) (by positivity) (fun a => by dsimp [f]; positivity) hf_sum hmaj
      have hC_eq : C * (r / (2 - r)) ^ m = r ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m := by
        dsimp [C, r]
        have h2r : 2 - (1 - ε) = 1 + ε := by ring
        rw [h2r]
        have hinv1 : ((1 - ε)⁻¹) ^ 2 * ((1 - ε) / (1 + ε)) = 1 / ((1 - ε) * (1 + ε)) := by
          field_simp [hr_pos.ne', (by linarith : 1 + ε ≠ 0)]
        have heq_r : (1 - ε)⁻¹ ^ (2 * m - Δ) = (1 - ε) ^ Δ * (1 - ε)⁻¹ ^ (2 * m) := by
          calc
            (1 - ε)⁻¹ ^ (2 * m - Δ) = (1 - ε) ^ Δ * ((1 - ε)⁻¹ ^ Δ * (1 - ε)⁻¹ ^ (2 * m - Δ)) := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul]
            _ = (1 - ε) ^ Δ * (1 - ε)⁻¹ ^ (2 * m) := by
              rw [← pow_add, show Δ + (2 * m - Δ) = 2 * m by omega]
        rw [heq_r]
        calc
          (1 - ε) ^ Δ * (1 - ε)⁻¹ ^ (2 * m) * ((1 - ε) / (1 + ε)) ^ m
              = (1 - ε) ^ Δ * ((((1 - ε)⁻¹) ^ 2) ^ m * ((1 - ε) / (1 + ε)) ^ m) := by
                rw [pow_mul]; ring
          _ = (1 - ε) ^ Δ * ((((1 - ε)⁻¹) ^ 2 * ((1 - ε) / (1 + ε))) ^ m) := by rw [← mul_pow]
          _ = (1 - ε) ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m := by rw [hinv1]
      have hr_exp : r ^ Δ ≤ Real.exp (-(ε / 2) * (Δ : ℝ)) := by
        have hb : 1 - ε ≤ Real.exp (-(ε / 2)) := by
          have := Real.add_one_le_exp (-(ε / 2))
          linarith
        calc
          r ^ Δ ≤ (Real.exp (-(ε / 2))) ^ Δ := pow_le_pow_left₀ hr_pos.le hb Δ
          _ = Real.exp ((Δ : ℝ) * (-(ε / 2))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-(ε / 2) * (Δ : ℝ)) := by ring_nf
      refine le_trans hgi ?_
      rw [hE_f, hC_eq]
      have hbase_nn : 0 ≤ (1 / ((1 - ε) * (1 + ε))) ^ m := by
        have : 0 < 1 - ε := by linarith
        positivity
      calc
        r ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m
            ≤ Real.exp (-(ε / 2) * (Δ : ℝ)) * Real.exp (2 * (m : ℝ) * ε ^ 2) :=
              mul_le_mul hr_exp hpow_base_le hbase_nn (Real.exp_pos _).le
        _ = Real.exp (2 * (m : ℝ) * ε ^ 2 - (ε / 2) * (Δ : ℝ)) := by
              rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-eff) := Real.exp_le_exp.mpr heff_bd
    · have hzero : geomRealTupleExpect m (fun l => if l.sum + Δ ≤ 2 * m then 1 else 0) ≤ 0 := by
        refine geomRealTupleExpect_le_const m 0 le_rfl _ fun l _ _ => ?_
        have hfalse : ¬ (l.sum + Δ ≤ 2 * m) := by omega
        simp [hfalse]
      exact le_trans hzero (Real.exp_pos _).le
  have hcombine :
      geomRealTupleExpect m (fun l => if 2 * m + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * m then 1 else 0) ≤
        geomRealTupleExpect m (fun l => if 2 * m + Δ ≤ l.sum then 1 else 0) +
          geomRealTupleExpect m (fun l => if l.sum + Δ ≤ 2 * m then 1 else 0) := by
    have hsplit : ∀ k : ℕ, ∀ P Q : List ℕ → Prop, [DecidablePred P] → [DecidablePred Q] →
        geomRealTupleExpect k (fun l => if P l ∨ Q l then 1 else 0) ≤
          geomRealTupleExpect k (fun l => if P l then 1 else 0) +
            geomRealTupleExpect k (fun l => if Q l then 1 else 0) := by
      intro k
      induction k with
      | zero =>
        intro P Q _ _
        by_cases hP : P [] <;> by_cases hQ : Q [] <;> simp [geomRealTupleExpect, hP, hQ]
      | succ k ihk =>
        intro P Q _ _
        simp only [geomRealTupleExpect]
        let gP : ℕ → ℝ := fun a => geomRealTupleExpect k (fun l => if P (a :: l) then 1 else 0)
        let gQ : ℕ → ℝ := fun a => geomRealTupleExpect k (fun l => if Q (a :: l) then 1 else 0)
        let gPQ : ℕ → ℝ := fun a => geomRealTupleExpect k (fun l => if P (a :: l) ∨ Q (a :: l) then 1 else 0)
        have hgP_sum : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * gP (j + 1)) := by
          refine summable_geomRealExpect_of_bounded 1 fun a _ => ?_
          rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun l _ _ => by by_cases h : P (a :: l) <;> simp [h])]
          exact geomRealTupleExpect_le_const k 1 (by norm_num) _ fun l _ _ => by by_cases h : P (a :: l) <;> simp [h]
        have hgQ_sum : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * gQ (j + 1)) := by
          refine summable_geomRealExpect_of_bounded 1 fun a _ => ?_
          rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun l _ _ => by by_cases h : Q (a :: l) <;> simp [h])]
          exact geomRealTupleExpect_le_const k 1 (by norm_num) _ fun l _ _ => by by_cases h : Q (a :: l) <;> simp [h]
        have hgPQ_sum : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * gPQ (j + 1)) := by
          refine summable_geomRealExpect_of_bounded 1 fun a _ => ?_
          rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun l _ _ => by by_cases h : P (a :: l) ∨ Q (a :: l) <;> simp [h])]
          exact geomRealTupleExpect_le_const k 1 (by norm_num) _ fun l _ _ => by by_cases h : P (a :: l) ∨ Q (a :: l) <;> simp [h]
        unfold geomRealExpect
        have hts : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * gPQ (j + 1) ≤
            ∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + 1) * gP (j + 1) + (1 / 2 : ℝ) ^ (j + 1) * gQ (j + 1)) := by
          refine hgPQ_sum.tsum_le_tsum (fun j => ?_) (hgP_sum.add hgQ_sum)
          have ihj := ihk (fun l => P ((j + 1) :: l)) (fun l => Q ((j + 1) :: l))
          have hw : 0 ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
          nlinarith
        exact hts.trans_eq (hgP_sum.tsum_add hgQ_sum)
    exact hsplit m (fun l => 2 * m + Δ ≤ l.sum) (fun l => l.sum + Δ ≤ 2 * m)
  linarith [hcombine, hup, hlo]

theorem syracuseValTuple_add (a b n : ℕ) :
    syracuseValTuple (a + b) n = syracuseValTuple a n ++ syracuseValTuple b (iterSyracuse a n) := by
  induction a generalizing n with
  | zero => simp [syracuseValTuple, iterSyracuse]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [syracuseValTuple, iterSyracuse, List.cons_append]
    congr 1
    exact ih (syracuseStep n)

def boundedLists : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | m + 1, K => (Finset.Icc 1 K).biUnion fun a => (boundedLists m K).image (fun t => a :: t)

theorem boundedLists_mem_iff (m K : ℕ) (l : List ℕ) :
    l ∈ boundedLists m K ↔ l.length = m ∧ ∀ a ∈ l, 1 ≤ a ∧ a ≤ K := by
  induction m generalizing l with
  | zero =>
    simp only [boundedLists, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by simp at h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ m ih =>
    simp only [boundedLists, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨hlen, hmem⟩ := (ih t).mp ht
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact ha
      · exact hmem x hxt
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        have ha : 1 ≤ a ∧ a ≤ K := hmem a (by simp)
        have ht : t.length = m ∧ ∀ x ∈ t, 1 ≤ x ∧ x ≤ K :=
          ⟨by simpa using hlen, fun x hx => hmem x (by simp [hx])⟩
        exact ⟨a, ha, t, (ih t).mpr ht, rfl⟩

private theorem boundedLists_sum_eq (m K : ℕ) (G : List ℕ → ℝ) :
    ∑ l ∈ boundedLists (m + 1) K, (1 / 2 : ℝ) ^ l.sum * G l =
      ∑ a ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ a *
        ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G (a :: l) := by
  let g : ℕ → Finset (List ℕ) := fun a => (boundedLists m K).image (fun t => a :: t)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) g := by
    intro a _ b _ hab
    change Disjoint (g a) (g b)
    rw [Finset.disjoint_left]
    intro l hla hlb
    rcases Finset.mem_image.mp hla with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hlb with ⟨t₂, _, hcons⟩
    exact hab (List.cons.inj hcons).1.symm
  rw [boundedLists, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_image (fun t₁ _ t₂ _ h => (List.cons.inj h).2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [List.sum_cons, pow_add]
  ring

theorem sum_boundedLists_le_geomRealTupleExpect (m K : ℕ) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ 1) :
    ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l ≤ geomRealTupleExpect m G := by
  induction m generalizing G with
  | zero =>
    simp [boundedLists, geomRealTupleExpect]
  | succ m ih =>
    rw [boundedLists_sum_eq]
    have hstep : ∀ a ∈ Finset.Icc 1 K,
        (1 / 2 : ℝ) ^ a * ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G (a :: l) ≤
          (1 / 2 : ℝ) ^ a * geomRealTupleExpect m (fun l => G (a :: l)) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      refine mul_le_mul_of_nonneg_left (ih _ fun l hl hpos => ?_) (by positivity)
      exact hG (a :: l) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]
    refine le_trans (Finset.sum_le_sum hstep) ?_
    have hrange :
        ∑ a ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ a * geomRealTupleExpect m (fun l => G (a :: l)) =
          ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G ((k + 1) :: l)) := by
      refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
      · intro a ha; have := Finset.mem_Icc.mp ha; exact Finset.mem_range.mpr (by omega)
      · intro a₁ ha₁ a₂ ha₂ h; have h1 := Finset.mem_Icc.mp ha₁; have h2 := Finset.mem_Icc.mp ha₂; omega
      · intro k hk; have := Finset.mem_range.mp hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha; have h1 := (Finset.mem_Icc.mp ha).1; simp [Nat.sub_add_cancel h1]
    rw [hrange]
    let g₁ : ℕ → ℝ := fun a => geomRealTupleExpect m (fun l => G (a :: l))
    let seq : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (k + 1) * g₁ (k + 1)
    have hsum_seq : Summable seq := by
      refine summable_geomRealExpect_of_bounded (g := g₁) 1 fun a ha => ?_
      have h0 := geomRealTupleExpect_nonneg (m := m) fun l hl hpos =>
        (hG (a :: l) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]).1
      have h1 := geomRealTupleExpect_le_const m 1 (by norm_num) (fun l => G (a :: l)) fun l hl hpos =>
        hG (a :: l) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]
      rw [abs_of_nonneg h0]
      exact h1
    have hnn_seq : ∀ k : ℕ, 0 ≤ seq k := fun k => by
      dsimp [seq, g₁]
      refine mul_nonneg (by positivity) (geomRealTupleExpect_nonneg fun l hl hpos => ?_)
      exact (hG ((k + 1) :: l) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]).1
    exact hsum_seq.sum_le_tsum (Finset.range K) (fun k _ => hnn_seq k)

theorem abs_geomRealTupleExpect_sub_boundedLists (m K : ℕ) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ 1) :
    |geomRealTupleExpect m G - ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l| ≤
      (m : ℝ) * (1 / 2 : ℝ) ^ K := by
  have hge : 0 ≤ geomRealTupleExpect m G - ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l :=
    sub_nonneg.mpr (sum_boundedLists_le_geomRealTupleExpect m K G hG)
  rw [abs_of_nonneg hge]
  induction m generalizing G with
  | zero => simp [boundedLists, geomRealTupleExpect]
  | succ m ih =>
    rw [boundedLists_sum_eq]
    let g₁ : ℕ → ℝ := fun a => geomRealTupleExpect m (fun l => G (a :: l))
    let seq : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (k + 1) * g₁ (k + 1)
    have hsum_seq : Summable seq := by
      refine summable_geomRealExpect_of_bounded (g := g₁) 1 fun a ha => ?_
      have h0 := geomRealTupleExpect_nonneg (m := m) fun l hl hpos =>
        (hG (a :: l) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]).1
      have h1 := geomRealTupleExpect_le_const m 1 (by norm_num) (fun l => G (a :: l)) fun l hl hpos =>
        hG (a :: l) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]
      rw [abs_of_nonneg h0]
      exact h1
    have hE_eq : geomRealTupleExpect (m + 1) G =
        (∑ k ∈ Finset.range K, seq k) + ∑' k : ℕ, seq (k + K) :=
      (hsum_seq.sum_add_tsum_nat_add K).symm
    have hrange :
        ∑ a ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ a *
            ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G (a :: l) =
          ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) *
            ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l) := by
      refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
      · intro a ha; have := Finset.mem_Icc.mp ha; exact Finset.mem_range.mpr (by omega)
      · intro a₁ ha₁ a₂ ha₂ h; have h1 := Finset.mem_Icc.mp ha₁; have h2 := Finset.mem_Icc.mp ha₂; omega
      · intro k hk; have := Finset.mem_range.mp hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha; have h1 := (Finset.mem_Icc.mp ha).1; simp [Nat.sub_add_cancel h1]
    rw [hE_eq, hrange]
    have hhead :
        (∑ k ∈ Finset.range K, seq k) -
          ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) *
            ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l) ≤
          (m : ℝ) * (1 / 2 : ℝ) ^ K := by
      rw [← Finset.sum_sub_distrib]
      have hrewrite :
          ∑ k ∈ Finset.range K, (seq k - (1 / 2 : ℝ) ^ (k + 1) *
              ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l)) =
            ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) *
              (geomRealTupleExpect m (fun l => G ((k + 1) :: l)) -
                ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [seq, g₁]; ring
      rw [hrewrite]
      calc
        ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) *
            (geomRealTupleExpect m (fun l => G ((k + 1) :: l)) -
              ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l))
            ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) * ((m : ℝ) * (1 / 2 : ℝ) ^ K) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have ihk := ih (fun l => G ((k + 1) :: l)) fun l hl hpos =>
                hG ((k + 1) :: l) (by simp [hl]) fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]
              have hge_k := sub_nonneg.mpr (sum_boundedLists_le_geomRealTupleExpect m K
                (fun l => G ((k + 1) :: l)) fun l hl hpos =>
                hG ((k + 1) :: l) (by simp [hl]) fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl])
              exact mul_le_mul_of_nonneg_left (ihk hge_k) (by positivity)
        _ = (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1)) * ((m : ℝ) * (1 / 2 : ℝ) ^ K) := by
              rw [Finset.sum_mul]
        _ ≤ 1 * ((m : ℝ) * (1 / 2 : ℝ) ^ K) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hgeom := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num)).mul_left (1 / 2 : ℝ)
              have hts : (∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) = 1 := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                norm_num
              have hle := hgeom.sum_le_tsum (Finset.range K) (fun k _ => by positivity)
              rw [hts] at hle
              simpa [pow_succ', mul_comm] using hle
        _ = (m : ℝ) * (1 / 2 : ℝ) ^ K := one_mul _
    have htail : ∑' k : ℕ, seq (k + K) ≤ (1 / 2 : ℝ) ^ K := by
      have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hbound : ∀ k : ℕ, seq (k + K) ≤ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k := by
        intro k
        dsimp [seq, g₁]
        have h1 : geomRealTupleExpect m (fun l => G ((k + K + 1) :: l)) ≤ 1 :=
          geomRealTupleExpect_le_const m 1 (by norm_num) _ fun l hl hpos =>
            hG ((k + K + 1) :: l) (by simp [hl]) fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]
        have heq : (1 / 2 : ℝ) ^ (k + K + 1) = (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k := by
          rw [show k + K + 1 = (K + 1) + k by omega, pow_add]
        rw [heq]
        calc
          (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k * geomRealTupleExpect m (fun l => G ((k + K + 1) :: l))
              ≤ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k * 1 :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k := mul_one _
      have hts := (hsum_seq.comp_injective (add_left_injective K)).tsum_le_tsum hbound hgeom
      have hsum_geom : (∑' k : ℕ, (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k) = (1 / 2 : ℝ) ^ K := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ']
        ring
      exact hts.trans_eq hsum_geom
    push_cast
    linarith

theorem finset_sum_geomRealWeight_le_expect (m K : ℕ) (P : List ℕ → Prop) [DecidablePred P]
    (S : Finset (List ℕ))
    (hS : ∀ l ∈ S, l.length = m ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum ≤ K ∧ P l) :
    ∑ l ∈ S, (1 / 2 : ℝ) ^ l.sum ≤ geomRealTupleExpect m (fun l => if P l then 1 else 0) := by
  classical
  have hsub : S ⊆ (boundedLists m K).filter P := by
    intro l hl
    obtain ⟨hlen, hpos, hsum, hP⟩ := hS l hl
    refine Finset.mem_filter.mpr ⟨(boundedLists_mem_iff m K l).mpr ⟨hlen, fun x hx => ?_⟩, hP⟩
    exact ⟨hpos x hx, le_trans (List.le_sum_of_mem hx) hsum⟩
  calc
    ∑ l ∈ S, (1 / 2 : ℝ) ^ l.sum
        ≤ ∑ l ∈ (boundedLists m K).filter P, (1 / 2 : ℝ) ^ l.sum :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * (if P l then 1 else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
    _ ≤ geomRealTupleExpect m (fun l => if P l then 1 else 0) :=
          sum_boundedLists_le_geomRealTupleExpect m K _ fun _ _ _ => by split_ifs <;> norm_num

theorem lists_sum_le_card_le_two_pow (K : ℕ) (S : Finset (List ℕ))
    (hS : ∀ l ∈ S, (∀ x ∈ l, 1 ≤ x) ∧ l.sum ≤ K) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ K := by
  have himg : Set.MapsTo (prefixSumSet 0) (S : Set (List ℕ)) ((Finset.range K).powerset : Set (Finset ℕ)) := by
    intro l hl
    obtain ⟨hl_pos, hl_sum⟩ := hS l (Finset.mem_coe.mp hl)
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro y hy
    have hy_mem := (prefixSumSet_spec 0 l hl_pos).2 y hy
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (prefixSumSet 0) (S : Set (List ℕ)) := by
    intro l₁ hl₁ l₂ hl₂ heq
    exact prefixSumSet_injOn 0 l₁ l₂ (hS l₁ (Finset.mem_coe.mp hl₁)).1
      (hS l₂ (Finset.mem_coe.mp hl₂)).1 heq
  have hcard : S.card ≤ (Finset.range K).powerset.card :=
    Finset.card_le_card_of_injOn (prefixSumSet 0) himg hinj
  rw [Finset.card_powerset, Finset.card_range] at hcard
  exact_mod_cast hcard

def α_stab : ℝ := 51 / 50

def c_stab : ℝ := 1 / 8

def X₀_stab : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ 33)

def tM_max (L : ℕ) : ℕ := 10 * (L / 33)

def tK_sum (L : ℕ) : ℕ := 3 * tM_max L

def tk_coarse (L : ℕ) : ℕ := L / 200

def tt_log (L : ℕ) : ℕ := Nat.log 2 (L + 2) + 2

def tD_jump (L : ℕ) : ℕ := 20 * tt_log L

def tD0 (L : ℕ) : ℕ := 96 * tt_log L

def tq_sqrt (L : ℕ) : ℕ := Nat.sqrt L

def tDelta_S (L : ℕ) : ℕ := 8 * tt_log L * tq_sqrt L

def tDelta_1 (L : ℕ) : ℕ := tt_log L * tq_sqrt L

private theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hexp := Real.exp_le_exp.mpr (by linarith : Real.log 2 ≤ 1)
  rwa [Real.exp_log (by norm_num)] at hexp

theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

theorem exp_neg_nat_le_half_pow (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
  have hinv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) two_le_exp_one
  calc
    Real.exp (-(k : ℝ)) = Real.exp ((k : ℝ) * (-1 : ℝ)) := by ring_nf
    _ = (Real.exp (-1 : ℝ)) ^ k := by rw [Real.exp_nat_mul]
    _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hinv k

theorem half_pow_tt_log_le (L : ℕ) :
    (1 / 2 : ℝ) ^ tt_log L ≤ 1 / (2 * ((L : ℝ) + 2)) := by
  have hlt : L + 2 < 2 ^ (Nat.log 2 (L + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (L + 2)
  have hpow : 2 * (L + 2) ≤ 2 ^ tt_log L := by
    dsimp [tt_log]
    rw [show Nat.log 2 (L + 2) + 2 = (Nat.log 2 (L + 2) + 1) + 1 by omega, pow_succ']
    omega
  have hpos : (0 : ℝ) < 2 * ((L : ℝ) + 2) := by positivity
  have hcast : (2 * ((L : ℝ) + 2)) ≤ (2 : ℝ) ^ tt_log L := by exact_mod_cast hpow
  rw [one_div, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le hpos hcast

theorem rpow_poly_decay_two_step (r : ℕ) (hr : 32 ≤ r) :
    800 * (r + 3) ≤ 2 ^ (r - (r / 2 + 1)) := by
  have hbase : ∀ k : ℕ,
      800 * (k + 32 + 3) ≤ 2 ^ ((k + 32) - ((k + 32) / 2 + 1)) ∧
        800 * (k + 33 + 3) ≤ 2 ^ ((k + 33) - ((k + 33) / 2 + 1)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · constructor <;> decide
      · constructor <;> decide
      · have h0 := (ih k (by omega)).1
        have h1 := (ih k (by omega)).2
        have he1 : (k + 2 + 32) - ((k + 2 + 32) / 2 + 1) =
            ((k + 32) - ((k + 32) / 2 + 1)) + 1 := by omega
        have he2 : (k + 2 + 33) - ((k + 2 + 33) / 2 + 1) =
            ((k + 33) - ((k + 33) / 2 + 1)) + 1 := by omega
        rw [he1, he2, pow_succ', pow_succ']
        constructor <;> omega
  have hk := (hbase (r - 32)).1
  rwa [Nat.sub_add_cancel hr] at hk

theorem tDelta_S_le_div_50 {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    tDelta_S L ≤ L / 50 := by
  set r : ℕ := Nat.log 2 L
  have hr_ge : 32 ≤ r := by
    have hlog := Nat.log_mono_right (b := 2) hL
    have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
    omega
  have hr_pow_le : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hlog2_le : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2_lt : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
      omega
    have hlt_log := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2_lt
    omega
  have hsqrt_lt : tq_sqrt L < 2 ^ (r / 2 + 1) := by
    dsimp [tq_sqrt]
    rw [Nat.sqrt_lt']
    have he : r + 1 ≤ 2 * (r / 2 + 1) := by omega
    calc L < 2 ^ (r + 1) := hL_lt
      _ ≤ 2 ^ (2 * (r / 2 + 1)) := Nat.pow_le_pow_right (by decide) he
      _ = (2 ^ (r / 2 + 1)) ^ 2 := by rw [Nat.pow_mul']
  have hstep := rpow_poly_decay_two_step r hr_ge
  have hmul_pow : 800 * (r + 3) * 2 ^ (r / 2 + 1) ≤ 2 ^ r := by
    calc 800 * (r + 3) * 2 ^ (r / 2 + 1)
        ≤ 2 ^ (r - (r / 2 + 1)) * 2 ^ (r / 2 + 1) :=
          Nat.mul_le_mul_right _ hstep
      _ = 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h50 : 50 * tDelta_S L ≤ L := by
    dsimp [tDelta_S]
    calc 50 * (8 * tt_log L * tq_sqrt L)
        = (400 * tt_log L) * tq_sqrt L := by ring
      _ ≤ (400 * (r + 3)) * 2 ^ (r / 2 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 400 hlog2_le) (Nat.le_of_lt hsqrt_lt)
      _ ≤ (800 * (r + 3)) * 2 ^ (r / 2 + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ r := hmul_pow
      _ ≤ L := hr_pow_le
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 50)).mpr (by omega)

end
end CollatzSynthesis

/- APAF Bioinformatics | FirstPassageStabParams.lean | Approved | 2026-12-07 -/
