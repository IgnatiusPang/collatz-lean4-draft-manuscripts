/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.TwoAdicValuationPeelingBase
import CollatzAnalytic.PositiveOffsetCycleExitAndFoil1dBase

/-!
# Atomic `r_i ∈ {1, 2}` Unit Compression (`K = 0`) & Universal Bi-Radix Krasikov-Lagarias Barrier (`#599` Base 2)

Two concise, zero-axiom foundational pillars:

1. **Atomic `r_i ∈ {1, 2}` `{2, 3}`-Unit Compression (`Side A`):**
   Using `2^1 - 1 = 1` and `2^2 - 1 = 3`, `compressRunPairTerms` replaces every `r_i ∈ {1, 2}`
   pair by a **single** `{2, 3}`-unit term, compressing arity from `2d` to
   `d + #{i < d : 3 ≤ r i} ≤ 2 * d` while preserving exact `unitSum` and `IsOrderedSlack 0 T_d`
   with **zero slack loss (`K = 0`)**.
2. **Universal Bi-Radix Krasikov-Lagarias Supercritical-Word & Fugacity Barrier (`Side B`):**
   Unifies `DE-0248`--`DE-0250`: every supercritical word `v` (`2^S < 3^m`) satisfies
   `gcd(3^m - 2^S, 2^J) = gcd(3^m - 2^S, 3^K) = 1`, closes modulo **both** `2^J` and `3^K`
   simultaneously, and carries exact real-Mellin geometric cycle mean
   `(3^m / 2^S)^(α / S) > 1` for every `α > 0`. Includes explicit `u_max = 2` witnesses
   (`110`, `11011011010`) and `1^{S-1} 0` fugacity blow-up for every `λ ∈ (0, 1]`.
-/

namespace CollatzAnalytic.UnitCompressedSUnitAndKrasikovBarrierBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicValuationPeelingBase

/-! ## 1. Atomic `r_i ∈ {1, 2}` `{2, 3}`-Unit Compression (`K = 0`) -/

/-- Atomic term emitter for one run-pair index `i`: `1` term for `r_i ∈ {1, 2}`, `2` for `r_i ≥ 3`. -/
def compressPairEmit (c : ℤ) (U T r : ℕ → ℕ) (d i : ℕ) : List OrderedUnitTerm :=
  if r i = 1 then
    [⟨c, U d - U (i + 1), T i⟩]
  else if r i = 2 then
    [⟨c, U d - U (i + 1) + 1, T i⟩]
  else
    [⟨-c, U d - U (i + 1), T i⟩, ⟨c, U d - U (i + 1), T i + r i⟩]

/-- Compressed `{2, 3}`-unit list for `d` consecutive run-pairs. -/
def compressRunPairTerms (c : ℤ) (u r : ℕ → ℕ) (d : ℕ) : List OrderedUnitTerm :=
  let U : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, u i
  let T : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, (r i + u (i + 1))
  (List.range d).flatMap (compressPairEmit c U T r d)

private lemma compressPairEmit_length (c : ℤ) (U T r : ℕ → ℕ) (d i : ℕ) (hr : 1 ≤ r i) :
    (compressPairEmit c U T r d i).length = 1 + if 3 ≤ r i then 1 else 0 := by
  unfold compressPairEmit
  split_ifs <;> simp <;> omega

private lemma compressPairEmit_unitSum (c : ℤ) (U T r : ℕ → ℕ) (d i : ℕ) :
    unitSum (compressPairEmit c U T r d i) =
      c * ((3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1)) := by
  unfold compressPairEmit
  split_ifs with h1 h2
  · rw [h1]; simp [OrderedUnitTerm.eval]; ring
  · rw [h2]; simp [OrderedUnitTerm.eval, pow_add]; ring
  · simp [OrderedUnitTerm.eval, pow_add]; ring

/-- **Theorem 1a (`compressRunPairTerms_length_eq`):** Exact arity
`d + #{i < d : 3 ≤ r i} ≤ 2 * d`. -/
theorem compressRunPairTerms_length_eq (c : ℤ) (u r : ℕ → ℕ) (d : ℕ)
    (hr : ∀ i < d, 1 ≤ r i) :
    (compressRunPairTerms c u r d).length =
      d + ((Finset.range d).filter (fun i => 3 ≤ r i)).card ∧
    (compressRunPairTerms c u r d).length ≤ 2 * d := by
  set U : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, u i
  set T : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, (r i + u (i + 1))
  have hlen : ∀ (l : List ℕ), (∀ i ∈ l, 1 ≤ r i) →
      (l.flatMap (compressPairEmit c U T r d)).length =
        l.length + (l.filter (fun i => decide (3 ≤ r i))).length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
        intro ha
        have ha1 := ha a (by simp)
        have ihr := ih (fun x hx => ha x (by simp [hx]))
        rw [List.flatMap_cons, List.length_append, compressPairEmit_length c U T r d a ha1, ihr,
          List.length_cons, List.filter_cons]
        split_ifs <;> simp_all <;> omega
  have h1 := hlen (List.range d) (fun i hi => hr i (List.mem_range.mp hi))
  have hfilt : ((List.range d).filter (fun i => decide (3 ≤ r i))).length =
      ((Finset.range d).filter (fun i => 3 ≤ r i)).card := by
    have hgen : ∀ n : ℕ, ((List.range n).filter (fun i => decide (3 ≤ r i))).length =
        ((Finset.range n).filter (fun i => 3 ≤ r i)).card := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.filter_append, List.length_append, ih,
            Finset.range_add_one, Finset.filter_insert]
          by_cases hk : 3 ≤ r k
          · have hmem : k ∉ (Finset.range k).filter (fun i => 3 ≤ r i) := by simp
            simp [hk, Finset.card_insert_of_notMem hmem]
          · simp [hk]
    exact hgen d
  have hle : ((Finset.range d).filter (fun i => 3 ≤ r i)).card ≤ d := by
    calc ((Finset.range d).filter (fun i => 3 ≤ r i)).card
        ≤ (Finset.range d).card := Finset.card_filter_le _ _
      _ = d := Finset.card_range d
  refine ⟨by rw [compressRunPairTerms]; simpa [hfilt] using h1, ?_⟩
  have hEq : (compressRunPairTerms c u r d).length =
      d + ((Finset.range d).filter (fun i => 3 ≤ r i)).card := by
    rw [compressRunPairTerms]; simpa [hfilt] using h1
  omega

/-- **Theorem 1b (`compressRunPairTerms_unitSum_eq`):** Exact integer sum invariance. -/
theorem compressRunPairTerms_unitSum_eq (c : ℤ) (u r : ℕ → ℕ) (d : ℕ) :
    let U : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, u i
    let T : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, (r i + u (i + 1))
    unitSum (compressRunPairTerms c u r d) =
      c * ∑ i ∈ Finset.range d,
        (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1) := by
  intro U T
  have hsum : ∀ (l : List ℕ),
      unitSum (l.flatMap (compressPairEmit c U T r d)) =
        (l.map fun i => c * ((3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
        rw [List.flatMap_cons, unitSum_append, compressPairEmit_unitSum, ih,
          List.map_cons, List.sum_cons]
  rw [compressRunPairTerms, hsum (List.range d), Finset.mul_sum]
  have hms : ∀ n : ℕ,
      ((List.range n).map fun i => c * ((3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1))).sum =
      ∑ i ∈ Finset.range n, c * ((3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp
  exact hms d

private lemma isOrderedSlack_prepend_pair_zero {T : ℕ} {a : OrderedUnitTerm}
    {rest : List OrderedUnitTerm} (hrest : IsOrderedSlack 0 T rest)
    (ha_c : a.coeff ≠ 0)
    (hlink : ∀ b, rest.head? = some b → a.E < b.E ∧ b.e ≤ a.e ∧ a.e - b.e ≤ b.E - a.E) :
    IsOrderedSlack 0 T (a :: rest) := by
  cases rest with
  | nil => exact absurd rfl (isOrderedSlack_ne_nil hrest)
  | cons b bs =>
      have hl := hlink b rfl
      exact ⟨ha_c, hl.1, hl.2.1, by omega, hrest⟩

/-- **Theorem 1c (`compressRunPairTerms_isOrderedSlack_zero`):** Atomic `r_i ∈ {1, 2}` compression
preserves `IsOrderedSlack 0 T_d` with **zero slack loss (`K = 0`)**. -/
theorem compressRunPairTerms_isOrderedSlack_zero {c : ℤ} {u r : ℕ → ℕ} {d : ℕ}
    (hc : c ≠ 0) (hd : 1 ≤ d)
    (hr : ∀ i < d, 1 ≤ r i) (hu : ∀ i ≤ d, 1 ≤ u i) :
    let T : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, (r i + u (i + 1))
    IsOrderedSlack 0 (T d) (compressRunPairTerms c u r d) := by
  intro T
  set U : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, u i
  have hT_succ : ∀ i : ℕ, T (i + 1) = T i + (r i + u (i + 1)) := fun i => Finset.sum_range_succ _ i
  have hU_succ : ∀ i : ℕ, U (i + 1) = U i + u i := fun i => Finset.sum_range_succ _ i
  have hU_mono : ∀ i j : ℕ, i ≤ j → U i ≤ U j := fun i j hij =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hij)
  have hhead_props : ∀ (i : ℕ) (hi : i < d) (rest : List OrderedUnitTerm) (b : OrderedUnitTerm),
      (compressPairEmit c U T r d i ++ rest).head? = some b →
      b.E = T i ∧ U d - U (i + 1) ≤ b.e ∧ b.e ≤ U d - U (i + 1) + (if r i = 2 then 1 else 0) := by
    intro i _hi rest b hb
    unfold compressPairEmit at hb
    split_ifs at hb with h1 h2
    · simp only [List.singleton_append, List.head?_cons, Option.some.injEq] at hb
      subst hb; simp [h1]
    · simp only [List.singleton_append, List.head?_cons, Option.some.injEq] at hb
      subst hb; simp [h2]
    · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb; simp [h2]
  have hlink_emit : ∀ (i : ℕ) (hi : i + 1 < d) (rest : List OrderedUnitTerm)
      (hrest : IsOrderedSlack 0 (T d) rest)
      (hrest_hd : ∀ b, rest.head? = some b →
        b.E = T (i + 1) ∧ U d - U (i + 2) ≤ b.e ∧
          b.e ≤ U d - U (i + 2) + (if r (i + 1) = 2 then 1 else 0)),
      IsOrderedSlack 0 (T d) (compressPairEmit c U T r d i ++ rest) := by
    intro i hi rest hrest hrest_hd
    cases rest with
    | nil => exact absurd rfl (isOrderedSlack_ne_nil hrest)
    | cons b bs =>
        obtain ⟨hbE, hbe_lo, hbe_hi⟩ := hrest_hd b rfl
        have hTstep : T (i + 1) = T i + r i + u (i + 1) := by rw [hT_succ]; omega
        have hUstep : U (i + 2) = U (i + 1) + u (i + 1) := hU_succ (i + 1)
        have hUle : U (i + 2) ≤ U d := hU_mono _ _ (by omega)
        have hri : 1 ≤ r i := hr i (by omega)
        have hui1 : 1 ≤ u (i + 1) := hu (i + 1) (by omega)
        unfold compressPairEmit
        split_ifs with h1 h2
        · simp only [List.singleton_append]
          refine isOrderedSlack_prepend_pair_zero hrest hc fun b' hb' => ?_
          simp only [List.head?_cons, Option.some.injEq] at hb'; subst hb'
          change T i < b.E ∧ b.e ≤ U d - U (i + 1) ∧ U d - U (i + 1) - b.e ≤ b.E - T i
          split_ifs at hbe_hi <;> omega
        · simp only [List.singleton_append]
          refine isOrderedSlack_prepend_pair_zero hrest hc fun b' hb' => ?_
          simp only [List.head?_cons, Option.some.injEq] at hb'; subst hb'
          change T i < b.E ∧ b.e ≤ U d - U (i + 1) + 1 ∧ U d - U (i + 1) + 1 - b.e ≤ b.E - T i
          split_ifs at hbe_hi <;> omega
        · simp only [List.cons_append]
          have hsec : IsOrderedSlack 0 (T d)
              ({ coeff := c, e := U d - U (i + 1), E := T i + r i } :: b :: bs) :=
            isOrderedSlack_prepend_pair_zero hrest hc fun b' hb' => by
              simp only [List.head?_cons, Option.some.injEq] at hb'; subst hb'
              change T i + r i < b.E ∧ b.e ≤ U d - U (i + 1) ∧
                U d - U (i + 1) - b.e ≤ b.E - (T i + r i)
              split_ifs at hbe_hi <;> omega
          refine isOrderedSlack_prepend_pair_zero hsec (neg_ne_zero.mpr hc) fun b' hb' => ?_
          simp only [List.head?_cons, Option.some.injEq] at hb'; subst hb'
          change T i < T i + r i ∧ U d - U (i + 1) ≤ U d - U (i + 1) ∧
            U d - U (i + 1) - (U d - U (i + 1)) ≤ (T i + r i) - T i
          exact ⟨by omega, le_rfl, by omega⟩
  have hdec : ∀ (len start : ℕ), start + len = d → 1 ≤ len →
      IsOrderedSlack 0 (T d) ((List.range' start len).flatMap (compressPairEmit c U T r d)) := by
    intro len
    induction len with
    | zero => intro _ _ hl; omega
    | succ len ih =>
        intro start hsum _
        cases len with
        | zero =>
            have hsd : start + 1 = d := by omega
            have hTstep : T d = T start + r start + u d := by rw [← hsd, hT_succ]; omega
            have hrs : 1 ≤ r start := hr start (by omega)
            have hud : 1 ≤ u d := hu d le_rfl
            simp only [List.range'_succ, List.range'_zero, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, compressPairEmit, hsd]
            split_ifs with h1 h2
            · refine ⟨hc, ?_, ?_⟩ <;> dsimp only <;> omega
            · refine ⟨hc, ?_, ?_⟩ <;> dsimp only <;> omega
            · refine ⟨neg_ne_zero.mpr hc, ?_, le_rfl, ?_, hc, ?_, ?_⟩ <;> dsimp only <;> omega
        | succ len' =>
            have hrest := ih (start + 1) (by omega) (by omega)
            rw [List.range'_succ, List.flatMap_cons]
            refine hlink_emit start (by omega) _ hrest fun b hb => ?_
            rw [List.range'_succ, List.flatMap_cons] at hb
            exact hhead_props (start + 1) (by omega) _ b hb
  simpa [compressRunPairTerms, List.range_eq_range'] using hdec d 0 (by omega) hd

/-! ## 2. Universal Bi-Radix Krasikov-Lagarias Supercritical-Word & Fugacity Barrier (`Side B`) -/

/-- **Theorem 2a (`supercritical_word_bi_radix_cycle_and_mellin_mean_gt_one`):**
Every supercritical word `v` (`S ≥ 1`, `2^S < 3^m`) satisfies `gcd(3^m - 2^S, 2^J) = 1` and
`gcd(3^m - 2^S, 3^K) = 1`, yields an explicit closed cycle residue in **both** `ZMod (2^J)` and
`ZMod (3^K)`, and achieves exact real-Mellin geometric cycle mean `(3^m / 2^S)^(α / S) > 1`
for every `α > 0`. -/
theorem supercritical_word_bi_radix_cycle_and_mellin_mean_gt_one
    (S : ℕ) (w : ℕ → Bool) (hS : 1 ≤ S) (hsup : 2 ^ S < 3 ^ onesTotal S w)
    (J K : ℕ) (α : ℝ) (hα : 0 < α) :
    let m := onesTotal S w
    let D := 3 ^ m - 2 ^ S
    Nat.Coprime D (2 ^ J) ∧
    Nat.Coprime D (3 ^ K) ∧
    (∃ x₂ : ZMod (2 ^ J), (D : ZMod (2 ^ J)) * x₂ + (wordC S w : ZMod (2 ^ J)) = 0) ∧
    (∃ x₃ : ZMod (3 ^ K), (D : ZMod (3 ^ K)) * x₃ + (wordC S w : ZMod (3 ^ K)) = 0) ∧
    (((2 : ℝ) ^ (-α)) ^ (S - m) * ((3 / 2 : ℝ) ^ α) ^ m) ^ ((1 : ℝ) / (S : ℝ)) =
      ((3 : ℝ) ^ m / (2 : ℝ) ^ S) ^ (α / (S : ℝ)) ∧
    1 < ((3 : ℝ) ^ m / (2 : ℝ) ^ S) ^ (α / (S : ℝ)) := by
  intro m D
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have h2S : 1 ≤ 2 ^ S := Nat.one_le_pow _ _ (by decide)
    rw [show onesTotal S w = 0 from hm0, pow_zero] at hsup
    omega
  have hm_le : m ≤ S := by
    unfold m onesTotal
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hle_sup : 2 ^ S ≤ 3 ^ m := le_of_lt hsup
  have hD_odd : D % 2 = 1 := by
    have h3 : (3 ^ m) % 2 = 1 := by
      induction m with
      | zero => rfl
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have h2 : (2 ^ S) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    dsimp only [D]; omega
  have hD_mod3 : ¬ (3 ∣ D) := by
    intro h3D
    have h3m : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have h3_2S : 3 ∣ 2 ^ S := by
      have heq : 2 ^ S = 3 ^ m - D := (Nat.sub_sub_self hle_sup).symm
      rw [heq]; exact Nat.dvd_sub h3m h3D
    have h32 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3_2S
    norm_num at h32
  have hD_not_2 : ¬ (2 ∣ D) := fun h2D => by
    have := Nat.dvd_iff_mod_eq_zero.mp h2D; omega
  have hcop2 : Nat.Coprime D (2 ^ J) :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hD_not_2).symm.pow_right J
  have hcop3 : Nat.Coprime D (3 ^ K) :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hD_mod3).symm.pow_right K
  have hsol2 : ∃ x₂ : ZMod (2 ^ J), (D : ZMod (2 ^ J)) * x₂ + (wordC S w : ZMod (2 ^ J)) = 0 := by
    let u : (ZMod (2 ^ J))ˣ := ZMod.unitOfCoprime D hcop2
    refine ⟨-((u⁻¹ : (ZMod (2 ^ J))ˣ) : ZMod (2 ^ J)) * (wordC S w : ZMod (2 ^ J)), ?_⟩
    have hu_mul : (D : ZMod (2 ^ J)) * ((u⁻¹ : (ZMod (2 ^ J))ˣ) : ZMod (2 ^ J)) = 1 := by
      change (u : ZMod (2 ^ J)) * ((u⁻¹ : (ZMod (2 ^ J))ˣ) : ZMod (2 ^ J)) = 1
      exact_mod_cast u.mul_inv
    rw [← mul_assoc, mul_neg, hu_mul]; ring
  have hsol3 : ∃ x₃ : ZMod (3 ^ K), (D : ZMod (3 ^ K)) * x₃ + (wordC S w : ZMod (3 ^ K)) = 0 := by
    let u : (ZMod (3 ^ K))ˣ := ZMod.unitOfCoprime D hcop3
    refine ⟨-((u⁻¹ : (ZMod (3 ^ K))ˣ) : ZMod (3 ^ K)) * (wordC S w : ZMod (3 ^ K)), ?_⟩
    have hu_mul : (D : ZMod (3 ^ K)) * ((u⁻¹ : (ZMod (3 ^ K))ˣ) : ZMod (3 ^ K)) = 1 := by
      change (u : ZMod (3 ^ K)) * ((u⁻¹ : (ZMod (3 ^ K))ˣ) : ZMod (3 ^ K)) = 1
      exact_mod_cast u.mul_inv
    rw [← mul_assoc, mul_neg, hu_mul]; ring
  have hbase_eq : ((2 : ℝ) ^ (-α)) ^ (S - m) * ((3 / 2 : ℝ) ^ α) ^ m =
      ((3 : ℝ) ^ m / (2 : ℝ) ^ S) ^ α := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((3 / 2 : ℝ) ^ α), ← Real.rpow_mul (by norm_num)]
    have h2eq : (2 : ℝ) ^ (-α * ((S - m : ℕ) : ℝ)) = ((2 : ℝ) ^ (S - m)) ^ (-α) := by
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h32eq : (3 / 2 : ℝ) ^ (α * (m : ℝ)) = ((3 / 2 : ℝ) ^ m) ^ α := by
      rw [← Real.rpow_natCast (3 / 2 : ℝ), ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [h2eq, h32eq, Real.rpow_neg (by positivity), ← inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [div_pow, show (2 : ℝ) ^ S = (2 : ℝ) ^ (S - m) * (2 : ℝ) ^ m by
      rw [← pow_add, Nat.sub_add_cancel hm_le]]
    field_simp
  have hmean_eq : (((2 : ℝ) ^ (-α)) ^ (S - m) * ((3 / 2 : ℝ) ^ α) ^ m) ^ ((1 : ℝ) / (S : ℝ)) =
      ((3 : ℝ) ^ m / (2 : ℝ) ^ S) ^ (α / (S : ℝ)) := by
    rw [hbase_eq, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hratio_gt1 : (1 : ℝ) < (3 : ℝ) ^ m / (2 : ℝ) ^ S := by
    rw [one_lt_div (by positivity)]
    exact_mod_cast hsup
  have hexp_pos : 0 < α / (S : ℝ) := div_pos hα (by exact_mod_cast hS)
  exact ⟨hcop2, hcop3, hsol2, hsol3, hmean_eq, Real.one_lt_rpow hratio_gt1 hexp_pos⟩

/-- **Theorem 2b (`bounded_u2_supercritical_witnesses`):** Explicit `u_max = 2` supercritical
words `110` (`S = 3, m = 2, 2^3 < 3^2`) and `11011011010` (`S = 11, m = 7, 2^11 < 3^7`). -/
theorem bounded_u2_supercritical_witnesses :
    (onesTotal 3 (fun i => decide (i % 3 ≠ 2)) = 2 ∧
      2 ^ 3 < 3 ^ onesTotal 3 (fun i => decide (i % 3 ≠ 2))) ∧
    (onesTotal 11 (fun i => decide (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 9)) = 7 ∧
      2 ^ 11 < 3 ^ onesTotal 11 (fun i => decide (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 9))) := by
  constructor <;> constructor <;> decide

/-- **Theorem 2c (`single_zero_run_fugacity_blowup`):** For every `α > 0` and every fixed
zero-run fugacity `λ ∈ (0, 1]`, the `1^{S-1} 0` rational phantom exceeds `1` for all large `S`. -/
theorem single_zero_run_fugacity_blowup (α lam : ℝ) (hα : 0 < α) (hlam : 0 < lam) :
    ∃ S₀ : ℕ, 2 ≤ S₀ ∧ ∀ S : ℕ, S₀ ≤ S →
      1 < (2 : ℝ) ^ (-α) * ((3 / 2 : ℝ) ^ α) ^ (S - 1) * lam := by
  have hw1_gt1 : (1 : ℝ) < (3 / 2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hw0_pos : 0 < (2 : ℝ) ^ (-α) * lam := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hlam
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hw0_pos (inv_lt_one_of_one_lt₀ hw1_gt1)
  refine ⟨N + 2, by omega, fun S hS => ?_⟩
  have hpow_le : (((3 / 2 : ℝ) ^ α)⁻¹) ^ (S - 1) ≤ (((3 / 2 : ℝ) ^ α)⁻¹) ^ N :=
    pow_le_pow_of_le_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hw1_gt1).le (by omega)
  have hlt : (((3 / 2 : ℝ) ^ α)⁻¹) ^ (S - 1) < (2 : ℝ) ^ (-α) * lam := lt_of_le_of_lt hpow_le hN
  rw [inv_pow] at hlt
  have hp_pos : 0 < ((3 / 2 : ℝ) ^ α) ^ (S - 1) := pow_pos (by linarith) _
  have hmul : 1 < (2 : ℝ) ^ (-α) * lam * ((3 / 2 : ℝ) ^ α) ^ (S - 1) := by
    have := mul_lt_mul_of_pos_right hlt hp_pos
    rwa [inv_mul_cancel₀ (ne_of_gt hp_pos)] at this
  linarith

end

end CollatzAnalytic.UnitCompressedSUnitAndKrasikovBarrierBase

/- APAF Bioinformatics | UnitCompressedSUnitAndKrasikovBarrierBase.lean | Approved | 2026-12-19 -/
