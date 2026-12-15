/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# `CollatzAnalytic.Section6PrefixInjectivity`
-/

namespace CollatzAnalytic

noncomputable section

/-- Explicit expansion of `syracIterScaledNat B l` as a finite sum over tuple indices. -/
theorem syracIterScaledNat_eq_sum (B : ℕ) (l : List ℕ) :
    syracIterScaledNat B l =
      ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ (B - (l.take (r + 1)).sum) := by
  induction l generalizing B with
  | nil => simp [syracIterScaledNat]
  | cons a l ih =>
    simp only [syracIterScaledNat, List.length_cons, Finset.sum_range_succ', pow_zero,
      one_mul, List.take_succ_cons, List.take_zero, List.sum_nil, List.sum_cons, add_zero]
    rw [ih (B - a), Finset.mul_sum]
    have htail :
        (∑ r ∈ Finset.range l.length,
          3 ^ (r + 1) * 2 ^ (B - (a + (l.take (r + 1)).sum))) =
          ∑ r ∈ Finset.range l.length,
            3 * (3 ^ r * 2 ^ ((B - a) - (l.take (r + 1)).sum)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.sub_add_eq, pow_succ']
      ring
    rw [htail, add_comm]

/-- Prefix-good condition ensuring every prefix of `l` stays above drift slope `7 / 4` up to slack `D₀`. -/
def PrefixGood (D₀ : ℕ) (l : List ℕ) : Prop :=
  ∀ r : ℕ, r < l.length → 7 * (r + 1) ≤ 4 * (l.take (r + 1)).sum + 4 * D₀

theorem syracIterScaledNat_le_of_prefixGood {D₀ : ℕ} {l : List ℕ} (hpg : PrefixGood D₀ l) :
    syracIterScaledNat l.sum l ≤ l.length * 2 ^ D₀ * 2 ^ l.sum := by
  rw [syracIterScaledNat_eq_sum]
  calc ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ (l.sum - (l.take (r + 1)).sum)
      ≤ ∑ _r ∈ Finset.range l.length, 2 ^ D₀ * 2 ^ l.sum := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_lt : r < l.length := Finset.mem_range.mp hr
        have hpg_r : 7 * (r + 1) ≤ 4 * (l.take (r + 1)).sum + 4 * D₀ := hpg r hr_lt
        have h3_pow4 : (3 ^ r) ^ 4 ≤ (2 ^ ((l.take (r + 1)).sum + D₀)) ^ 4 := by
          have h81 : 3 ^ 4 ≤ 2 ^ 7 := by decide
          calc (3 ^ r) ^ 4 = (3 ^ 4) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm r 4]
            _ ≤ (2 ^ 7) ^ r := Nat.pow_le_pow_left h81 r
            _ = 2 ^ (7 * r) := by rw [← pow_mul]
            _ ≤ 2 ^ (4 * ((l.take (r + 1)).sum + D₀)) :=
                Nat.pow_le_pow_right (by decide) (by omega)
            _ = (2 ^ ((l.take (r + 1)).sum + D₀)) ^ 4 := by rw [← pow_mul, mul_comm]
        have h3_le : 3 ^ r ≤ 2 ^ ((l.take (r + 1)).sum + D₀) :=
          (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp h3_pow4
        have hsum_le : (l.take (r + 1)).sum ≤ l.sum := by
          conv_rhs => rw [← List.take_append_drop (r + 1) l]
          rw [List.sum_append]
          exact Nat.le_add_right _ _
        calc 3 ^ r * 2 ^ (l.sum - (l.take (r + 1)).sum)
            ≤ 2 ^ ((l.take (r + 1)).sum + D₀) * 2 ^ (l.sum - (l.take (r + 1)).sum) :=
              Nat.mul_le_mul_right _ h3_le
          _ = 2 ^ D₀ * (2 ^ (l.take (r + 1)).sum * 2 ^ (l.sum - (l.take (r + 1)).sum)) := by
              rw [pow_add]; ring
          _ = 2 ^ D₀ * 2 ^ l.sum := by
              rw [← pow_add, Nat.add_sub_cancel' hsum_le]
    _ = l.length * 2 ^ D₀ * 2 ^ l.sum := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- Tilted `3 / 4` Chernoff bound for prefix downward deviations `4 * l.sum + 4 * D₀ < 7 * k`. -/
theorem geomRealTupleExpect_tilted_lower_chernoff (k D₀ : ℕ) :
    geomRealTupleExpect k (fun l => if 4 * l.sum + 4 * D₀ < 7 * k then (1 : ℝ) else 0) ≤
      (3 / 4 : ℝ) ^ D₀ := by
  classical
  by_cases h4D : 7 * k ≤ 4 * D₀
  · have hzero0 : geomRealTupleExpect k (fun _ => (0 : ℝ)) = 0 := by
      rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
        geomRealTupleExpect_mul_left, zero_mul]
    have hzero :
        geomRealTupleExpect k (fun l => if 4 * l.sum + 4 * D₀ < 7 * k then (1 : ℝ) else 0) = 0 := by
      calc geomRealTupleExpect k (fun l => if 4 * l.sum + 4 * D₀ < 7 * k then (1 : ℝ) else 0)
          = geomRealTupleExpect k (fun _ => (0 : ℝ)) := by
            refine geomRealTupleExpect_congr_len _ _ _ fun l _ _ => ?_
            have hnot : ¬ 4 * l.sum + 4 * D₀ < 7 * k := by omega
            simp [hnot]
        _ = 0 := hzero0
    rw [hzero]; positivity
  · have hlt : 4 * D₀ < 7 * k := Nat.lt_of_not_ge h4D
    let E : ℕ := (7 * k - 4 * D₀ - 1) / 4
    have hind := geomRealTupleExpect_indicator_le_prod (m := k)
      (P := fun l => 4 * l.sum + 4 * D₀ < 7 * k)
      (f := fun a => (3 / 4 : ℝ) ^ a) (C := (4 / 3 : ℝ) ^ E)
      (by positivity) (fun _ => by positivity)
      (summable_geomRealExpect_pow_ratio (by norm_num) (by norm_num))
      (fun l _ _ hP => by
        have hsum_le : l.sum ≤ E := by dsimp [E]; omega
        rw [list_map_pow_prod]
        have hpow : (3 / 4 : ℝ) ^ E ≤ (3 / 4 : ℝ) ^ l.sum :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum_le
        calc (1 : ℝ) = (4 / 3 : ℝ) ^ E * (3 / 4 : ℝ) ^ E := by rw [← mul_pow]; norm_num
          _ ≤ (4 / 3 : ℝ) ^ E * (3 / 4 : ℝ) ^ l.sum :=
              mul_le_mul_of_nonneg_left hpow (by positivity))
    rw [geomRealExpect_pow_ratio (by norm_num) (by norm_num)] at hind
    rw [show ((3 / 4 : ℝ) / (2 - 3 / 4) : ℝ) = 3 / 5 by norm_num] at hind
    have h4pow : ((4 / 3 : ℝ) ^ E * (3 / 5 : ℝ) ^ k) ^ 4 ≤ ((3 / 4 : ℝ) ^ D₀) ^ 4 := by
      have h4E : 4 * E ≤ 7 * k - 4 * D₀ := by dsimp [E]; omega
      have hE_le : ((4 / 3 : ℝ) ^ E) ^ 4 ≤ (4 / 3 : ℝ) ^ (7 * k - 4 * D₀) := by
        rw [← pow_mul, mul_comm E 4]
        exact pow_le_pow_right₀ (by norm_num) h4E
      have hsub : 7 * k - 4 * D₀ + 4 * D₀ = 7 * k := Nat.sub_add_cancel hlt.le
      have hsplit : (4 / 3 : ℝ) ^ (7 * k - 4 * D₀) =
          (4 / 3 : ℝ) ^ (7 * k) * (3 / 4 : ℝ) ^ (4 * D₀) := by
        calc (4 / 3 : ℝ) ^ (7 * k - 4 * D₀)
            = (4 / 3 : ℝ) ^ (7 * k - 4 * D₀) * ((4 / 3 : ℝ) ^ (4 * D₀) * (3 / 4 : ℝ) ^ (4 * D₀)) := by
              rw [← mul_pow]; norm_num
          _ = ((4 / 3 : ℝ) ^ (7 * k - 4 * D₀) * (4 / 3 : ℝ) ^ (4 * D₀)) * (3 / 4 : ℝ) ^ (4 * D₀) := by
              ring
          _ = (4 / 3 : ℝ) ^ (7 * k) * (3 / 4 : ℝ) ^ (4 * D₀) := by
              rw [← pow_add, hsub]
      have hratio : (4 / 3 : ℝ) ^ (7 * k) * (3 / 5 : ℝ) ^ (4 * k) ≤ 1 := by
        calc (4 / 3 : ℝ) ^ (7 * k) * (3 / 5 : ℝ) ^ (4 * k)
            = ((4 / 3 : ℝ) ^ 7) ^ k * ((3 / 5 : ℝ) ^ 4) ^ k := by rw [← pow_mul, ← pow_mul]
          _ = ((4 / 3 : ℝ) ^ 7 * (3 / 5 : ℝ) ^ 4) ^ k := (mul_pow _ _ k).symm
          _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      calc ((4 / 3 : ℝ) ^ E * (3 / 5 : ℝ) ^ k) ^ 4
          = ((4 / 3 : ℝ) ^ E) ^ 4 * ((3 / 5 : ℝ) ^ k) ^ 4 := mul_pow _ _ 4
        _ = ((4 / 3 : ℝ) ^ E) ^ 4 * (3 / 5 : ℝ) ^ (4 * k) := by rw [← pow_mul (3 / 5 : ℝ) k 4, mul_comm k 4]
        _ ≤ (4 / 3 : ℝ) ^ (7 * k - 4 * D₀) * (3 / 5 : ℝ) ^ (4 * k) :=
            mul_le_mul_of_nonneg_right hE_le (by positivity)
        _ = ((4 / 3 : ℝ) ^ (7 * k) * (3 / 5 : ℝ) ^ (4 * k)) * (3 / 4 : ℝ) ^ (4 * D₀) := by
            rw [hsplit]; ring
        _ ≤ 1 * (3 / 4 : ℝ) ^ (4 * D₀) := mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = ((3 / 4 : ℝ) ^ D₀) ^ 4 := by rw [one_mul, ← pow_mul, mul_comm D₀ 4]
    have h4root : (4 / 3 : ℝ) ^ E * (3 / 5 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ D₀ :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp h4pow
    exact le_trans hind h4root

theorem geomRealTupleExpect_prefixBad_union (m D₀ : ℕ) :
    letI : DecidablePred (PrefixGood D₀) := Classical.decPred _
    geomRealTupleExpect m (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) ≤
      (m : ℝ) * (3 / 4 : ℝ) ^ D₀ := by
  classical
  have himp : ∀ l : List ℕ, l.length = m → (∀ c ∈ l, 1 ≤ c) →
      (if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) ≤
        ∑ r ∈ Finset.range m, if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0 := by
    intro l hlen _
    by_cases hp : PrefixGood D₀ l
    · simp only [hp, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · simp only [hp, not_false_eq_true, ↓reduceIte]
      dsimp [PrefixGood] at hp
      push Not at hp
      obtain ⟨r, hr, hbad⟩ := hp
      have hrm : r ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (s := Finset.range m)
        (f := fun i => if 4 * (l.take (i + 1)).sum + 4 * D₀ < 7 * (i + 1) then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) hrm
      simpa [hbad] using hle
  have hmono := geomRealTupleExpect_mono_of_bd m (max 1 (m : ℝ)) (by positivity)
    (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0)
    (fun l => ∑ r ∈ Finset.range m,
      if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
    (fun l _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
      calc ∑ _r ∈ Finset.range m, _ ≤ ∑ _r ∈ Finset.range m, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (m : ℝ) := by simp
        _ ≤ max 1 (m : ℝ) := le_max_right _ _⟩)
    himp
  rw [geomRealTupleExpect_finset_sum_of_bd (Finset.range m) m 1 (by norm_num)
    (fun r l => if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0)
    (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)] at hmono
  have hterm : ∀ r ∈ Finset.range m,
      geomRealTupleExpect m
        (fun l => if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) ≤
      (3 / 4 : ℝ) ^ D₀ := by
    intro r hr
    have hr1 : r + 1 ≤ m := by exact Nat.succ_le_of_lt (Finset.mem_range.mp hr)
    have hm : m = (r + 1) + (m - (r + 1)) := by omega
    rw [hm]
    have hcon : geomRealTupleExpect ((r + 1) + (m - (r + 1)))
        (fun l => if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) =
        geomRealTupleExpect ((r + 1) + (m - (r + 1)))
          (fun l => if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) := rfl
    rw [geomRealTupleExpect_append_split (r + 1) (m - (r + 1))
      (fun l₁ _ => if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0)]
    have hconst1 : (fun l₁ : List ℕ => geomRealTupleExpect (m - (r + 1))
        (fun _ => if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0)) =
        fun l₁ => if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0 := by
      funext l₁
      rw [show (fun _ : List ℕ => if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) =
          fun _ => (if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) * 1 by funext _; ring,
        geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
    simp_rw [hconst1]
    exact geomRealTupleExpect_tilted_lower_chernoff (r + 1) D₀
  calc geomRealTupleExpect m (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0)
      ≤ ∑ _r ∈ Finset.range m, (3 / 4 : ℝ) ^ D₀ := le_trans hmono (Finset.sum_le_sum hterm)
    _ = (m : ℝ) * (3 / 4 : ℝ) ^ D₀ := by simp

/-- Finite set of `m`-tuples with entries in `Finset.Icc 1 B`. -/
def boundedTuples (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (Finset.Icc 1 B).biUnion fun a => (boundedTuples B m).image (fun l => a :: l)

theorem mem_boundedTuples_iff {B m : ℕ} {l : List ℕ} :
    l ∈ boundedTuples B m ↔ l.length = m ∧ ∀ a ∈ l, 1 ≤ a ∧ a ≤ B := by
  induction m generalizing l with
  | zero =>
    simp only [boundedTuples, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by simp at h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ m ih =>
    simp only [boundedTuples, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨ha1, haB⟩, l', hl', rfl⟩
      rw [ih] at hl'
      refine ⟨by simp [hl'.1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨ha1, haB⟩
      · exact hl'.2 x hm
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons a l' =>
        have ha := hmem a (by simp)
        refine ⟨a, ha, l', (ih).mpr ⟨by simp at hlen; exact hlen,
          fun x hx => hmem x (by simp [hx])⟩, rfl⟩

theorem geomRealTupleExpect_eq_finset_sum_of_sum_eq (m S B : ℕ) (hSB : S ≤ B)
    (P : List ℕ → Prop) [DecidablePred P] :
    geomRealTupleExpect m (fun l => if l.sum = S ∧ P l then (1 : ℝ) else 0) =
      (((boundedTuples B m).filter (fun l => l.sum = S ∧ P l)).card : ℝ) * (1 / 2 : ℝ) ^ S := by
  induction m generalizing S P with
  | zero =>
    cases S with
    | zero =>
      by_cases hP : P []
      · have hf : (boundedTuples B 0).filter (fun l => l.sum = 0 ∧ P l) = {[]} := by
          ext l
          simp only [boundedTuples, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · rintro rfl; exact ⟨rfl, by simp, hP⟩
        rw [hf]; simp [geomRealTupleExpect, hP]
      · have hf : (boundedTuples B 0).filter (fun l => l.sum = 0 ∧ P l) = ∅ := by
          ext l
          simp only [boundedTuples, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false]
          rintro ⟨rfl, _, hp⟩
          exact hP hp
        rw [hf]; simp [geomRealTupleExpect, hP]
    | succ S =>
      have hf : (boundedTuples B 0).filter (fun l => l.sum = S + 1 ∧ P l) = ∅ := by
        ext l
        simp only [boundedTuples, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
          iff_false]
        rintro ⟨rfl, hsum, _⟩
        simp at hsum
      rw [hf]; simp [geomRealTupleExpect]
  | succ m ih =>
    simp only [geomRealTupleExpect]
    have hcut : ∀ k : ℕ, S ≤ k →
        geomRealTupleExpect m
          (fun l => if ((k + 1) :: l).sum = S ∧ P ((k + 1) :: l) then (1 : ℝ) else 0) = 0 := by
      intro k hk
      have hz0 : geomRealTupleExpect m (fun _ => (0 : ℝ)) = 0 := by
        rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
          geomRealTupleExpect_mul_left, zero_mul]
      calc geomRealTupleExpect m
            (fun l => if ((k + 1) :: l).sum = S ∧ P ((k + 1) :: l) then (1 : ℝ) else 0)
          = geomRealTupleExpect m (fun _ => (0 : ℝ)) := by
            refine geomRealTupleExpect_congr_len _ _ _ fun l _ _ => ?_
            simp [List.sum_cons, show ¬ k + 1 + l.sum = S by omega]
        _ = 0 := hz0
    let gStep : ℕ → ℝ := fun a =>
      geomRealTupleExpect m (fun l => if (a :: l).sum = S ∧ P (a :: l) then (1 : ℝ) else 0)
    have hgStep_bd : ∀ a, 1 ≤ a → |gStep a| ≤ 1 := fun a _ => by
      have h0 : 0 ≤ gStep a := geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      have h1 : gStep a ≤ 1 := geomRealTupleExpect_le_const m 1 (by norm_num) _
        fun _ _ _ => by split_ifs <;> constructor <;> norm_num
      rw [abs_of_nonneg h0]; exact h1
    have hsum_finite :
        geomRealExpect gStep =
        ∑ k ∈ Finset.range B, (1 / 2 : ℝ) ^ (k + 1) *
          geomRealTupleExpect m (fun l => if (k + 1) + l.sum = S ∧ P ((k + 1) :: l) then (1 : ℝ) else 0) := by
      unfold geomRealExpect
      have hsumm : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * gStep (k + 1)) :=
        summable_geomRealExpect_of_bounded 1 hgStep_bd
      rw [← hsumm.sum_add_tsum_nat_add B]
      have htail0 : ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + B + 1) * gStep (r + B + 1) = 0 := by
        have hzero : (fun r : ℕ => (1 / 2 : ℝ) ^ (r + B + 1) * gStep (r + B + 1)) = fun _ => 0 := by
          funext r
          have hc := hcut (r + B) (by omega)
          change (1 / 2 : ℝ) ^ (r + B + 1) * geomRealTupleExpect m _ = 0
          rw [hc, mul_zero]
        rw [hzero, tsum_zero]
      rw [htail0, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rfl
    change geomRealExpect gStep = _
    rw [hsum_finite]
    have hterm_eq : ∀ k ∈ Finset.range B,
        (1 / 2 : ℝ) ^ (k + 1) *
          geomRealTupleExpect m (fun l => if (k + 1) + l.sum = S ∧ P ((k + 1) :: l) then (1 : ℝ) else 0) =
        (((boundedTuples B m).filter (fun l => l.sum = S - (k + 1) ∧ (k + 1 ≤ S ∧ P ((k + 1) :: l)))).card : ℝ) *
          (1 / 2 : ℝ) ^ S := by
      intro k hk
      by_cases hks : k + 1 ≤ S
      · have heq : (fun l : List ℕ => if (k + 1) + l.sum = S ∧ P ((k + 1) :: l) then (1 : ℝ) else 0) =
            fun l => if l.sum = S - (k + 1) ∧ (k + 1 ≤ S ∧ P ((k + 1) :: l)) then 1 else 0 := by
          funext l
          have hs_eq : (k + 1) + l.sum = S ↔ l.sum = S - (k + 1) := by omega
          simp only [hs_eq, hks, true_and]
        rw [heq, ih (S - (k + 1)) (by omega) (fun l => k + 1 ≤ S ∧ P ((k + 1) :: l))]
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hks]
      · have hzero_fn : (fun l : List ℕ => if (k + 1) + l.sum = S ∧ P ((k + 1) :: l) then (1 : ℝ) else 0) =
            fun _ => 0 := by
          funext l; simp [show ¬ (k + 1) + l.sum = S by omega]
        rw [hzero_fn, show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
          geomRealTupleExpect_mul_left, zero_mul, mul_zero]
        have hflt : (boundedTuples B m).filter (fun l => l.sum = S - (k + 1) ∧ (k + 1 ≤ S ∧ P ((k + 1) :: l))) = ∅ := by
          ext l; simp [hks]
        rw [hflt, Finset.card_empty, Nat.cast_zero, zero_mul]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul]
    congr 1
    have hcard_eq :
        ((boundedTuples B (m + 1)).filter (fun l => l.sum = S ∧ P l)) =
        (Finset.range B).biUnion fun k =>
          ((boundedTuples B m).filter (fun l => l.sum = S - (k + 1) ∧ (k + 1 ≤ S ∧ P ((k + 1) :: l)))).image
            (fun l => (k + 1) :: l) := by
      ext l
      simp only [Finset.mem_filter, mem_boundedTuples_iff, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hlen, hmem⟩, hsum, hP⟩
        cases l with
        | nil => simp at hlen
        | cons a l' =>
          have ha := hmem a (by simp)
          refine ⟨a - 1, by omega, l', ⟨⟨by simp at hlen; exact hlen,
            fun x hx => hmem x (by simp [hx])⟩, ?_, ?_⟩, ?_⟩
          · simp only [List.sum_cons] at hsum; omega
          · refine ⟨by simp only [List.sum_cons] at hsum; omega, ?_⟩
            rwa [show a - 1 + 1 = a by omega]
          · simp [show a - 1 + 1 = a by omega]
      · rintro ⟨k, hk, l', ⟨⟨hlen, hmem⟩, hsum, hks, hP⟩, rfl⟩
        refine ⟨⟨by simp [hlen], fun x hx => ?_⟩, ?_, hP⟩
        · rcases List.mem_cons.mp hx with rfl | hm
          · omega
          · exact hmem x hm
        · simp only [List.sum_cons]; omega
    rw [hcard_eq, Finset.card_biUnion]
    · norm_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Finset.card_image_of_injective _ (fun _ _ h => List.cons_injective h)).symm
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun l h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨l₂, _, hcons⟩
      injection hcons with hhd _
      omega

theorem rescaled_fiber_card_le {k j₀ S_B D₀ : ℕ} (_hj₀ : 1 ≤ j₀)
    [DecidablePred (PrefixGood D₀)] (u : ZMod (3 ^ k)) :
    (((boundedTuples S_B j₀).filter (fun l =>
      PrefixGood D₀ l ∧ l.sum = S_B ∧ syracIterOffset (halfMod3Pow k) l = u)).card : ℝ) ≤
      (j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ k + 1 := by
  have : NeZero (3 ^ k) := neZero_three_pow k
  let S_fin := (boundedTuples S_B j₀).filter (fun l =>
    PrefixGood D₀ l ∧ l.sum = S_B ∧ syracIterOffset (halfMod3Pow k) l = u)
  let Q : ℕ := 3 ^ k
  let M : ℕ := j₀ * 2 ^ D₀ * 2 ^ S_B
  let target : ZMod Q := (2 : ZMod Q) ^ S_B * u
  let qmap : List ℕ → ℕ := fun l => (syracIterScaledNat S_B l) / Q
  have hmap : ∀ l ∈ S_fin, qmap l ∈ Finset.range (M / Q + 1) := by
    intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hbd, hpg, hsum, _⟩
    have hle : syracIterScaledNat S_B l ≤ M := by
      have hlen : l.length = j₀ := (mem_boundedTuples_iff.mp hbd).1
      rw [← hsum]
      calc syracIterScaledNat l.sum l ≤ l.length * 2 ^ D₀ * 2 ^ l.sum :=
            syracIterScaledNat_le_of_prefixGood hpg
        _ = M := by rw [hlen, hsum]
    have hdiv : syracIterScaledNat S_B l / Q ≤ M / Q := Nat.div_le_div_right hle
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv)
  have hinj : Set.InjOn qmap S_fin := by
    intro l₁ hl₁ l₂ hl₂ heq
    rcases Finset.mem_filter.mp hl₁ with ⟨hbd1, _, hsum1, hoff1⟩
    rcases Finset.mem_filter.mp hl₂ with ⟨hbd2, _, hsum2, hoff2⟩
    have hlen1 := (mem_boundedTuples_iff.mp hbd1).1
    have hlen2 := (mem_boundedTuples_iff.mp hbd2).1
    have hpos1 : ∀ a ∈ l₁, 1 ≤ a := fun a ha => ((mem_boundedTuples_iff.mp hbd1).2 a ha).1
    have hpos2 : ∀ a ∈ l₂, 1 ≤ a := fun a ha => ((mem_boundedTuples_iff.mp hbd2).2 a ha).1
    have hz1 : ((syracIterScaledNat S_B l₁ : ℕ) : ZMod Q) = target := by
      have hs1 : syracIterScaledNat S_B l₁ = syracIterScaledNat l₁.sum l₁ := by rw [hsum1]
      rw [hs1, syracIterScaledNat_zmod_eq k l₁, hsum1, hoff1]
    have hz2 : ((syracIterScaledNat S_B l₂ : ℕ) : ZMod Q) = target := by
      have hs2 : syracIterScaledNat S_B l₂ = syracIterScaledNat l₂.sum l₂ := by rw [hsum2]
      rw [hs2, syracIterScaledNat_zmod_eq k l₂, hsum2, hoff2]
    have hmod1 : syracIterScaledNat S_B l₁ % Q = target.val := by
      rw [← ZMod.val_natCast, hz1]
    have hmod2 : syracIterScaledNat S_B l₂ % Q = target.val := by
      rw [← ZMod.val_natCast, hz2]
    have hnat_eq : syracIterScaledNat l₁.sum l₁ = syracIterScaledNat l₂.sum l₂ := by
      rw [hsum1, hsum2]
      calc syracIterScaledNat S_B l₁
          = Q * qmap l₁ + syracIterScaledNat S_B l₁ % Q := (Nat.div_add_mod _ Q).symm
        _ = Q * qmap l₂ + syracIterScaledNat S_B l₂ % Q := by rw [heq, hmod1, hmod2]
        _ = syracIterScaledNat S_B l₂ := Nat.div_add_mod _ Q
    exact syracIterScaledNat_injective (hlen1.trans hlen2.symm) (hsum1.trans hsum2.symm)
      hpos1 hpos2 hnat_eq
  have hcard : S_fin.card ≤ M / Q + 1 :=
    (Finset.card_le_card_of_injOn qmap hmap hinj).trans_eq (Finset.card_range _)
  have hcard_r : (S_fin.card : ℝ) ≤ ((M / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by dsimp [Q]; positivity
  have hdiv_r : ((M / Q : ℕ) : ℝ) ≤ (M : ℝ) / (Q : ℝ) := by
    refine (le_div_iff₀ hQ_pos).mpr ?_
    exact_mod_cast Nat.div_mul_le_self M Q
  calc (S_fin.card : ℝ) ≤ ((M / Q : ℕ) : ℝ) + 1 := hcard_r
    _ ≤ (M : ℝ) / (Q : ℝ) + 1 := by linarith
    _ = (j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ k + 1 := by
        dsimp [M, Q]; push_cast; ring

/-- Pointwise norm bound on complex `geomTupleExpect`. -/
theorem norm_geomTupleExpect_le (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (G : List ℕ → ℂ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ B) :
    ‖geomTupleExpect m G‖ ≤ B := by
  induction m generalizing G with
  | zero => exact hG [] rfl fun _ h => by simp at h
  | succ m ih =>
    simp only [geomTupleExpect, geomExpect]
    have hstep : ∀ k : ℕ, ‖geomTupleExpect m (fun l => G ((k + 1) :: l))‖ ≤ B := fun k =>
      ih (fun l => G ((k + 1) :: l)) fun l hl hm => hG ((k + 1) :: l) (by simp [hl])
        fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem]
    have hs_norm : Summable (fun k : ℕ => ‖(1 / 2 : ℂ) ^ (k + 1) *
        geomTupleExpect m (fun l => G ((k + 1) :: l))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2))
      have hnh : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [norm_mul, norm_pow, hnh, pow_succ]
      calc (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * ‖geomTupleExpect m (fun l => G ((k + 1) :: l))‖
          ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * B := mul_le_mul_of_nonneg_left (hstep k) (by positivity)
        _ = (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    have hs_bd : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * B) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2) |>.congr fun k => by
        rw [pow_succ']; ring
    have htsum_half : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
      simpa [geomRealExpect, mul_one] using geomRealExpect_const_one
    calc ‖∑' k : ℕ, (1 / 2 : ℂ) ^ (k + 1) * geomTupleExpect m (fun l => G ((k + 1) :: l))‖
        ≤ ∑' k : ℕ, ‖(1 / 2 : ℂ) ^ (k + 1) * geomTupleExpect m (fun l => G ((k + 1) :: l))‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * B := by
          refine hs_norm.tsum_le_tsum (fun k => ?_) hs_bd
          have hnh : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
          rw [norm_mul, norm_pow, hnh]
          exact mul_le_mul_of_nonneg_left (hstep k) (by positivity)
      _ = B := by
          rw [tsum_mul_right, htsum_half, one_mul]

/-- Complex `geomTupleExpect` equals `(𝔼[re + B] - B) + I * (𝔼[im + B] - B)` for bounded integrands. -/
theorem geomTupleExpect_eq_re_im (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (G : List ℕ → ℂ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ B) :
    geomTupleExpect m G =
      ((geomRealTupleExpect m (fun l => (G l).re + B) - B : ℝ) : ℂ) +
        Complex.I * ((geomRealTupleExpect m (fun l => (G l).im + B) - B : ℝ) : ℂ) := by
  induction m generalizing G with
  | zero =>
    apply Complex.ext <;> simp [geomTupleExpect, geomRealTupleExpect]
  | succ m ih =>
    have hstep_bd : ∀ a, 1 ≤ a → ∀ l, l.length = m → (∀ x ∈ l, 1 ≤ x) → ‖G (a :: l)‖ ≤ B :=
      fun a ha l hl hm => hG (a :: l) (by simp [hl])
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [exact ha; exact hm x hmem])
    have hih_norm : ∀ a, 1 ≤ a → ‖geomTupleExpect m (fun l => G (a :: l))‖ ≤ B := fun a ha =>
      norm_geomTupleExpect_le m B hB _ (hstep_bd a ha)
    have hsumm_c : Summable (fun k : ℕ => (1 / 2 : ℂ) ^ (k + 1) *
        geomTupleExpect m (fun l => G ((k + 1) :: l))) := by
      refine Summable.of_norm_bounded_eventually_nat
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2)) (Filter.Eventually.of_forall fun k => ?_)
      have hnh : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [norm_mul, norm_pow, hnh, pow_succ]
      calc (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * ‖geomTupleExpect m (fun l => G ((k + 1) :: l))‖
          ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * B :=
            mul_le_mul_of_nonneg_left (hih_norm (k + 1) (by omega)) (by positivity)
        _ = (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    have hbd_re : ∀ a, 1 ≤ a → 0 ≤ geomRealTupleExpect m (fun l => (G (a :: l)).re + B) ∧
        geomRealTupleExpect m (fun l => (G (a :: l)).re + B) ≤ 2 * B := fun a ha =>
      ⟨geomRealTupleExpect_nonneg fun l hl hm => by
        linarith [neg_le_of_abs_le (le_trans (Complex.abs_re_le_norm _) (hstep_bd a ha l hl hm))],
       geomRealTupleExpect_le_const m (2 * B) (by linarith) _ fun l hl hm => by
        have habs := le_trans (Complex.abs_re_le_norm _) (hstep_bd a ha l hl hm)
        rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩⟩
    have hbd_im : ∀ a, 1 ≤ a → 0 ≤ geomRealTupleExpect m (fun l => (G (a :: l)).im + B) ∧
        geomRealTupleExpect m (fun l => (G (a :: l)).im + B) ≤ 2 * B := fun a ha =>
      ⟨geomRealTupleExpect_nonneg fun l hl hm => by
        linarith [neg_le_of_abs_le (le_trans (Complex.abs_im_le_norm _) (hstep_bd a ha l hl hm))],
       geomRealTupleExpect_le_const m (2 * B) (by linarith) _ fun l hl hm => by
        have habs := le_trans (Complex.abs_im_le_norm _) (hstep_bd a ha l hl hm)
        rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩⟩
    have hs_re : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) *
        geomRealTupleExpect m (fun l => (G ((k + 1) :: l)).re + B)) :=
      summable_geomRealExpect_of_bounded
        (g := fun a => geomRealTupleExpect m (fun l => (G (a :: l)).re + B)) (2 * B) fun a ha => by
        rw [abs_of_nonneg (hbd_re a ha).1]; exact (hbd_re a ha).2
    have hs_im : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) *
        geomRealTupleExpect m (fun l => (G ((k + 1) :: l)).im + B)) :=
      summable_geomRealExpect_of_bounded
        (g := fun a => geomRealTupleExpect m (fun l => (G (a :: l)).im + B)) (2 * B) fun a ha => by
        rw [abs_of_nonneg (hbd_im a ha).1]; exact (hbd_im a ha).2
    have hs_B : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * B) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2) |>.congr fun k => by
        rw [pow_succ']; ring
    have htsum_half : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
      simpa [geomRealExpect, mul_one] using geomRealExpect_const_one
    have hterm_re : ∀ k : ℕ, ((1 / 2 : ℂ) ^ (k + 1) *
        geomTupleExpect m (fun l => G ((k + 1) :: l))).re =
        (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => (G ((k + 1) :: l)).re + B) -
          (1 / 2 : ℝ) ^ (k + 1) * B := by
      intro k
      have hr : ((1 / 2 : ℂ) ^ (k + 1) * geomTupleExpect m (fun l => G ((k + 1) :: l))).re =
          (1 / 2 : ℝ) ^ (k + 1) * (geomTupleExpect m (fun l => G ((k + 1) :: l))).re := by
        have hhalf : (1 / 2 : ℂ) ^ (k + 1) = (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hhalf, Complex.re_ofReal_mul]
      rw [hr, ih (fun l => G ((k + 1) :: l)) (hstep_bd (k + 1) (by omega))]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
      ring
    have hterm_im : ∀ k : ℕ, ((1 / 2 : ℂ) ^ (k + 1) *
        geomTupleExpect m (fun l => G ((k + 1) :: l))).im =
        (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => (G ((k + 1) :: l)).im + B) -
          (1 / 2 : ℝ) ^ (k + 1) * B := by
      intro k
      have hi : ((1 / 2 : ℂ) ^ (k + 1) * geomTupleExpect m (fun l => G ((k + 1) :: l))).im =
          (1 / 2 : ℝ) ^ (k + 1) * (geomTupleExpect m (fun l => G ((k + 1) :: l))).im := by
        have hhalf : (1 / 2 : ℂ) ^ (k + 1) = (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hhalf, Complex.im_ofReal_mul]
      rw [hi, ih (fun l => G ((k + 1) :: l)) (hstep_bd (k + 1) (by omega))]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      ring
    apply Complex.ext
    · simp only [geomTupleExpect, geomExpect, geomRealTupleExpect, geomRealExpect,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul]
      rw [Complex.re_tsum hsumm_c]
      simp_rw [hterm_re]
      rw [hs_re.tsum_sub hs_B, tsum_mul_right, htsum_half, one_mul]
      ring
    · simp only [geomTupleExpect, geomExpect, geomRealTupleExpect, geomRealExpect,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul]
      rw [Complex.im_tsum hsumm_c]
      simp_rw [hterm_im]
      rw [hs_im.tsum_sub hs_B, tsum_mul_right, htsum_half, one_mul]
      ring

/-- Complex `geomTupleExpect` invariance under equal-length congruences. -/
theorem geomTupleExpect_congr_len_c (m : ℕ) (G₁ G₂ : List ℕ → ℂ)
    (h : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → G₁ l = G₂ l) :
    geomTupleExpect m G₁ = geomTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h [] rfl fun _ hm => by simp at hm
  | succ m ih =>
    simp only [geomTupleExpect, geomExpect]
    congr 1; funext k; congr 1
    exact ih _ _ fun l hl hm => h ((k + 1) :: l) (by simp [hl])
      fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem]

end
end CollatzAnalytic

/- APAF Bioinformatics | Section6PrefixInjectivity.lean | Approved | 2026-12-07 -/
