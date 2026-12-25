/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Martingale.Convergence
import CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore

/-!
# `3`-Adic Haar Probability Space `(Ω3, μ3)`, Filtration `ℱ3`, & `×2`-Ergodicity (`#650` Base 3a)

Constructs the Haar probability measure `μ3` on `ℤ_3^×` using Mathlib's `Measure.infinitePiNat`:

1. `digitProj r : Ω3 → ℕ` mapping `ω` to `coprimeClasses r` with exact pushforward formula
   `μ3 {digitProj r ω = u} = |coprimeClasses r|⁻¹` and
   `∫ ω, f (digitProj r ω) ∂μ3 = coprimeMean r f`.
2. `ℱ3 n = σ(digitProj (n + 1))` with `⨆ n, ℱ3 n = MeasurableSpace.pi`.
3. Carry-based `mul2Omega3 : Ω3 → Ω3` satisfying `digitProj r (mul2Omega3 ω) = (2 * digitProj r ω) % 3^r`,
   `MeasurePreserving mul2Omega3 μ3 μ3`, and `ergodic_mul2Omega3` via Hensel full-order transitivity
   and Lévy's upward theorem (`tendsto_ae_condExp`).

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides
(`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovThreeAdicHaarSpaceBase

noncomputable section

open scoped BigOperators Classical ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Real Topology
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase

/-! ## 1. Digit Space, Haar Measure `μ3`, & Integer Projections -/

def digitType : ℕ → Type
  | 0 => Fin 2
  | _ + 1 => Fin 3

instance instFintypeDigitType (n : ℕ) : Fintype (digitType n) := by
  cases n <;> dsimp [digitType] <;> infer_instance

instance instMeasurableSpaceDigitType (n : ℕ) : MeasurableSpace (digitType n) := ⊤

instance instDiscreteMeasurableSpaceDigitType (n : ℕ) : DiscreteMeasurableSpace (digitType n) :=
  ⟨fun _ => trivial⟩

instance instNonemptyDigitType (n : ℕ) : Nonempty (digitType n) := by
  cases n <;> dsimp [digitType] <;> infer_instance

def digitUnif (n : ℕ) : Measure (digitType n) :=
  ((Fintype.card (digitType n) : ℝ≥0∞)⁻¹) • Measure.count

lemma digitUnif_singleton (n : ℕ) (a : digitType n) :
    digitUnif n {a} = (Fintype.card (digitType n) : ℝ≥0∞)⁻¹ := by
  unfold digitUnif; simp

instance instIsProbabilityMeasureDigitUnif (n : ℕ) : IsProbabilityMeasure (digitUnif n) := by
  refine ⟨?_⟩
  unfold digitUnif
  rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  have hpos : (Fintype.card (digitType n) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := digitType n)).ne'
  exact ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)

abbrev Ω3 : Type := ∀ n : ℕ, digitType n

def μ3 : Measure Ω3 := Measure.infinitePiNat digitUnif

instance instIsProbabilityMeasureMu3 : IsProbabilityMeasure μ3 := by
  unfold μ3; infer_instance

def digitProj : ℕ → Ω3 → ℕ
  | 0, _ => 0
  | 1, ω => (ω 0).val + 1
  | n + 2, ω => digitProj (n + 1) ω + (ω (n + 1)).val * 3 ^ (n + 1)

lemma digitProj_mem_coprimeClasses {r : ℕ} (hr : 1 ≤ r) (ω : Ω3) :
    digitProj r ω ∈ coprimeClasses r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m with
  | zero =>
      simp only [digitProj, mem_coprimeClasses_iff]
      have h := (ω 0).isLt; omega
  | succ m ih =>
      obtain ⟨hlt, hnz⟩ := mem_coprimeClasses_iff.mp ih
      have hd : (ω (m + 1)).val ≤ 2 := by have := (ω (m + 1)).isLt; omega
      simp only [digitProj, mem_coprimeClasses_iff]
      refine ⟨by rw [show 3 ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) by rw [pow_succ']]; nlinarith, ?_⟩
      have h3d : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
      rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right h3d _), add_zero, Nat.mod_mod]
      exact hnz

lemma digitProj_mod_eq {r : ℕ} (hr : 1 ≤ r) (ω : Ω3) :
    digitProj (r + 1) ω % 3 ^ r = digitProj r ω := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hlt := (mem_coprimeClasses_iff.mp (digitProj_mem_coprimeClasses (by omega : 1 ≤ m + 1) ω)).1
  simp only [digitProj]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

lemma digitProj_measurable (r : ℕ) : Measurable (digitProj r) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
      cases r with
      | zero =>
          exact (measurable_of_countable (fun a : digitType 0 => a.val + 1)).comp (measurable_pi_apply 0)
      | succ n =>
          have hd : Measurable (fun ω : Ω3 => (ω (n + 1)).val * 3 ^ (n + 1)) :=
            (measurable_of_countable (fun a : digitType (n + 1) => a.val * 3 ^ (n + 1))).comp
              (measurable_pi_apply (n + 1))
          exact ih.add hd

def natToDigits (r u : ℕ) : ∀ i : Finset.range r, digitType i.val := fun ⟨i, _⟩ =>
  match i with
  | 0 => ⟨(u % 3 - 1) % 2, Nat.mod_lt _ (by decide)⟩
  | n + 1 => ⟨(u / 3 ^ (n + 1)) % 3, Nat.mod_lt _ (by decide)⟩

def digitsToNat : (r : ℕ) → (∀ i : Finset.range r, digitType i.val) → ℕ
  | 0, _ => 0
  | 1, a => (a ⟨0, Finset.mem_range.mpr (by decide)⟩).val + 1
  | n + 2, a =>
      digitsToNat (n + 1) (fun ⟨i, hi⟩ => a ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))⟩) +
        (a ⟨n + 1, Finset.mem_range.mpr (by omega)⟩).val * 3 ^ (n + 1)

lemma digitsToNat_restrict (r : ℕ) (ω : Ω3) :
    digitsToNat r ((Finset.range r).restrict ω) = digitProj r ω := by
  induction r with
  | zero => rfl
  | succ r ih =>
      cases r with
      | zero => rfl
      | succ n => simp only [digitsToNat, digitProj]; rw [← ih]; rfl

lemma digitsToNat_lt {r : ℕ} (hr : 1 ≤ r) (a : ∀ i : Finset.range r, digitType i.val) :
    digitsToNat r a < 3 ^ r := by
  let ω : Ω3 := fun i => if h : i ∈ Finset.range r then a ⟨i, h⟩ else Classical.arbitrary _
  have hres : (Finset.range r).restrict ω = a := funext fun ⟨i, hi⟩ => dite_eq_left hi
  rw [← hres, digitsToNat_restrict]
  exact (mem_coprimeClasses_iff.mp (digitProj_mem_coprimeClasses hr ω)).1

lemma digitsToNat_injective {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (digitsToNat r) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m with
  | zero =>
      intro b c hbc; funext ⟨j, hj⟩
      have hj0 : j = 0 := by have := Finset.mem_range.mp hj; omega
      subst hj0; simp only [digitsToNat] at hbc; exact Fin.ext (by omega)
  | succ m ih =>
      intro b c hbc; funext ⟨j, hj⟩
      let b' : ∀ i : Finset.range (m + 1), digitType i.val :=
        fun ⟨i, hi⟩ => b ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))⟩
      let c' : ∀ i : Finset.range (m + 1), digitType i.val :=
        fun ⟨i, hi⟩ => c ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))⟩
      have hb_lt : digitsToNat (m + 1) b' < 3 ^ (m + 1) := digitsToNat_lt (by omega) b'
      have hc_lt : digitsToNat (m + 1) c' < 3 ^ (m + 1) := digitsToNat_lt (by omega) c'
      change digitsToNat (m + 1) b' + (b ⟨m + 1, _⟩).val * 3 ^ (m + 1) =
             digitsToNat (m + 1) c' + (c ⟨m + 1, _⟩).val * 3 ^ (m + 1) at hbc
      by_cases hjm : j = m + 1
      · subst hjm
        have hq := congrArg (· / 3 ^ (m + 1)) hbc
        rw [Nat.add_mul_div_right _ _ (pow_pos (by decide) _), Nat.div_eq_of_lt hb_lt, zero_add,
            Nat.add_mul_div_right _ _ (pow_pos (by decide) _), Nat.div_eq_of_lt hc_lt, zero_add] at hq
        exact Fin.ext hq
      · have hj_lt : j < m + 1 := by have := Finset.mem_range.mp hj; omega
        have hrm := congrArg (· % 3 ^ (m + 1)) hbc
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lt,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc_lt] at hrm
        exact congrFun (ih hrm) ⟨j, Finset.mem_range.mpr hj_lt⟩

lemma digitsToNat_natToDigits {r u : ℕ} (hr : 1 ≤ r) (hu : u ∈ coprimeClasses r) :
    digitsToNat r (natToDigits r u) = u := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m generalizing u with
  | zero =>
      obtain ⟨hlt, hnz⟩ := mem_coprimeClasses_iff.mp hu
      simp only [digitsToNat, natToDigits] at *
      omega
  | succ m ih =>
      obtain ⟨hlt, hnz⟩ := mem_coprimeClasses_iff.mp hu
      have hu_mod : u % 3 ^ (m + 1) ∈ coprimeClasses (m + 1) :=
        mem_coprimeClasses_iff.mpr ⟨Nat.mod_lt _ (pow_pos (by decide) _),
          by rw [mod_three_of_mod_three_pow _ _ (by omega)]; exact hnz⟩
      have hsame : (fun ⟨i, hi⟩ => natToDigits (m + 2) u
          ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))⟩) =
          natToDigits (m + 1) (u % 3 ^ (m + 1)) := by
        funext ⟨i, hi⟩
        cases i with
        | zero =>
            simp only [natToDigits]
            have hm3 : (u % 3 ^ (m + 1)) % 3 = u % 3 := mod_three_of_mod_three_pow _ _ (by omega)
            exact Fin.ext (by dsimp only; rw [hm3])
        | succ n =>
            have hn_lt : n + 1 < m + 1 := Finset.mem_range.mp hi
            simp only [natToDigits]
            have hdiv : 3 ^ (m + 1) = 3 ^ (n + 1) * (3 * 3 ^ (m - n - 1)) := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            have hq : (u % 3 ^ (m + 1)) / 3 ^ (n + 1) % 3 = u / 3 ^ (n + 1) % 3 := by
              rw [hdiv, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ ⟨3 ^ (m - n - 1), rfl⟩]
            exact Fin.ext hq.symm
      simp only [digitsToNat]; rw [hsame, ih hu_mod]
      change u % 3 ^ (m + 1) + u / 3 ^ (m + 1) % 3 * 3 ^ (m + 1) = u
      have hdiv_lt : u / 3 ^ (m + 1) < 3 := by
        rw [pow_succ'] at hlt; exact (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr (by linarith)
      rw [Nat.mod_eq_of_lt hdiv_lt, mul_comm]
      exact Nat.mod_add_div u (3 ^ (m + 1))

lemma card_range_digits {r : ℕ} (hr : 1 ≤ r) :
    ∏ i : Finset.range r, Fintype.card (digitType i.val) = (coprimeClasses r).card := by
  rw [coprimeClasses_card hr]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m with
  | zero => decide
  | succ m ih =>
      rw [Finset.prod_coe_sort (Finset.range (m + 2)) (fun i => Fintype.card (digitType i)),
          Finset.prod_range_succ,
          ← Finset.prod_coe_sort (Finset.range (m + 1)) (fun i => Fintype.card (digitType i)),
          ih]
      have hc : Fintype.card (digitType (m + 1)) = 3 := by dsimp [digitType]; simp
      rw [hc, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ']; ring

lemma digitProj_eq_iff_restrict_eq {r u : ℕ} (hr : 1 ≤ r) (hu : u ∈ coprimeClasses r) (ω : Ω3) :
    digitProj r ω = u ↔ (Finset.range r).restrict ω = natToDigits r u := by
  constructor
  · intro h; exact digitsToNat_injective hr (by rw [digitsToNat_restrict, h, digitsToNat_natToDigits hr hu])
  · intro h; rw [← digitsToNat_restrict r ω, h, digitsToNat_natToDigits hr hu]

private lemma prod_digitUnif_singleton {r : ℕ} (hr : 1 ≤ r)
    (a : ∀ i : Finset.range r, digitType i.val) :
    (Measure.pi fun i : Finset.range r => digitUnif i.val) {a} = ((coprimeClasses r).card : ℝ≥0∞)⁻¹ := by
  rw [Measure.pi_singleton]
  simp_rw [digitUnif_singleton]
  rw [← ENNReal.prod_inv_distrib (s := Finset.univ)
    (f := fun i : Finset.range r => (Fintype.card (digitType i.val) : ℝ≥0∞))
    (fun i _ _ _ _ => Or.inl (by exact_mod_cast (Fintype.card_pos (α := digitType i.val)).ne'))]
  rw [← Nat.cast_prod, card_range_digits hr]

lemma mu3_digitProj_singleton {r u : ℕ} (hr : 1 ≤ r) (hu : u ∈ coprimeClasses r) :
    μ3 {ω : Ω3 | digitProj r ω = u} = ((coprimeClasses r).card : ℝ≥0∞)⁻¹ := by
  have hset : {ω : Ω3 | digitProj r ω = u} = (Finset.range r).restrict ⁻¹' {natToDigits r u} := by
    ext ω; exact digitProj_eq_iff_restrict_eq hr hu ω
  rw [hset, ← Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _),
      μ3, Measure.infinitePiNat_map_restrict]
  exact prod_digitUnif_singleton hr (natToDigits r u)

lemma mu3_digitProj_preimage {r : ℕ} (hr : 1 ≤ r) (A : Set ℕ) :
    μ3 {ω : Ω3 | digitProj r ω ∈ A} =
      (((coprimeClasses r).filter (fun u => u ∈ A)).card : ℝ≥0∞) / ((coprimeClasses r).card : ℝ≥0∞) := by
  have hun : {ω : Ω3 | digitProj r ω ∈ A} =
      ⋃ u ∈ (coprimeClasses r).filter (fun u => u ∈ A), {ω : Ω3 | digitProj r ω = u} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    exact ⟨fun h => ⟨digitProj r ω, ⟨digitProj_mem_coprimeClasses hr ω, h⟩, rfl⟩,
      fun ⟨_, ⟨_, hu⟩, heq⟩ => heq ▸ hu⟩
  rw [hun, measure_biUnion_finset]
  · calc ∑ u ∈ (coprimeClasses r).filter (fun u => u ∈ A), μ3 {ω | digitProj r ω = u}
        = ∑ _u ∈ (coprimeClasses r).filter (fun u => u ∈ A), ((coprimeClasses r).card : ℝ≥0∞)⁻¹ :=
            Finset.sum_congr rfl fun u hu => mu3_digitProj_singleton hr (Finset.mem_filter.mp hu).1
      _ = (((coprimeClasses r).filter (fun u => u ∈ A)).card : ℝ≥0∞) / ((coprimeClasses r).card : ℝ≥0∞) := by
            rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · intro u₁ _ u₂ _ hne; exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
  · intro u _; exact digitProj_measurable r (measurableSet_singleton u)

lemma integrable_finset_sum_loc {ι : Type*} (s : Finset ι) {f : ι → Ω3 → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ3) : Integrable (fun ω => ∑ i ∈ s, f i ω) μ3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      have heq : (fun ω => ∑ i ∈ insert a t, f i ω) = fun ω => f a ω + ∑ i ∈ t, f i ω :=
        funext fun ω => Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_loc {ι : Type*} (s : Finset ι) {f : ι → Ω3 → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ3) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ3 = ∑ i ∈ s, ∫ ω, f i ω ∂μ3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      have heq : (fun ω => ∑ i ∈ insert a t, f i ω) = fun ω => f a ω + ∑ i ∈ t, f i ω :=
        funext fun ω => Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha,
          integral_add (hf a (Finset.mem_insert_self a t))
            (integrable_finset_sum_loc t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
          ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma integrable_comp_digitProj {r : ℕ} (f : ℕ → ℝ) :
    Integrable (fun ω : Ω3 => f (digitProj r ω)) μ3 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact integrable_const (f 0)
  · have hfn : (fun ω : Ω3 => f (digitProj r ω)) =
        fun ω => ∑ u ∈ coprimeClasses r, ({ω' : Ω3 | digitProj r ω' = u}).indicator (fun _ => f u) ω := by
      funext ω; rw [Finset.sum_eq_single (digitProj r ω)]
      · simp [Set.indicator_of_mem]
      · intro u _ hne; simp [Set.indicator_of_notMem, hne.symm]
      · intro h; exact absurd (digitProj_mem_coprimeClasses hr ω) h
    rw [hfn]
    exact integrable_finset_sum_loc _ fun u _ =>
      (integrable_const (f u)).indicator (digitProj_measurable r (measurableSet_singleton u))

lemma integral_digitProj_eq_coprimeMean {r : ℕ} (hr : 1 ≤ r) (f : ℕ → ℝ) :
    ∫ ω : Ω3, f (digitProj r ω) ∂μ3 = coprimeMean r f := by
  have hfn : (fun ω : Ω3 => f (digitProj r ω)) =
      fun ω => ∑ u ∈ coprimeClasses r, ({ω' : Ω3 | digitProj r ω' = u}).indicator (fun _ => f u) ω := by
    funext ω; rw [Finset.sum_eq_single (digitProj r ω)]
    · simp [Set.indicator_of_mem]
    · intro u _ hne; simp [Set.indicator_of_notMem, hne.symm]
    · intro h; exact absurd (digitProj_mem_coprimeClasses hr ω) h
  rw [hfn, integral_finset_sum_loc (f := fun u ω => ({ω' : Ω3 | digitProj r ω' = u}).indicator (fun _ => f u) ω)
    _ fun u _ => (integrable_const (f u)).indicator (digitProj_measurable r (measurableSet_singleton u))]
  unfold coprimeMean; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [show ({ω' : Ω3 | digitProj r ω' = u}) = digitProj r ⁻¹' {u} from rfl,
      integral_indicator_const _ (digitProj_measurable r (measurableSet_singleton u)),
      smul_eq_mul, Measure.real,
      show digitProj r ⁻¹' {u} = {ω' : Ω3 | digitProj r ω' = u} from rfl,
      mu3_digitProj_singleton hr hu, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_inv_mul]

/-! ## 2. Filtration `ℱ3`, Carry-Based `×2`, & `×2`-Ergodicity -/

def ℱ3 : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace Ω3) where
  seq n := MeasurableSpace.comap (digitProj (n + 1)) ⊤
  mono' m n hmn := by
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih =>
        refine ih.trans ?_
        have hcomp : digitProj (k + 1) = (fun u => u % 3 ^ (k + 1)) ∘ digitProj (k + 2) :=
          funext fun ω => (digitProj_mod_eq (by omega) ω).symm
        change MeasurableSpace.comap (digitProj (k + 1)) ⊤ ≤ MeasurableSpace.comap (digitProj (k + 2)) ⊤
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (fun _ _ => trivial)
  le' n := by
    rw [MeasurableSpace.comap_le_iff_le_map]
    exact fun s _ => (digitProj_measurable (n + 1)) trivial

lemma iSup_ℱ3_eq_pi : (⨆ n : ℕ, ℱ3 n) = (MeasurableSpace.pi : MeasurableSpace Ω3) := by
  refine le_antisymm (iSup_le fun n => ℱ3.le n) ?_
  refine iSup_le fun k => MeasurableSpace.comap_le_iff_le_map.mpr fun s _ => ?_
  have hmeas_k : Measurable[ℱ3 k] (fun ω : Ω3 => ω k) := by
    cases k with
    | zero =>
        have hfn : (fun ω : Ω3 => ω 0) =
            (fun u : ℕ => (⟨(u - 1) % 2, Nat.mod_lt _ (by decide)⟩ : digitType 0)) ∘ digitProj 1 := by
          funext ω; simp only [Function.comp_apply, digitProj]
          exact Fin.ext (by change (ω 0).val = ((ω 0).val + 1 - 1) % 2; have := (ω 0).isLt; omega)
        rw [hfn]
        exact Measurable.comp (fun _ _ => trivial : Measurable[⊤, ⊤] _) (comap_measurable (digitProj 1))
    | succ n =>
        have hfn : (fun ω : Ω3 => ω (n + 1)) =
            (fun u : ℕ => (⟨(u / 3 ^ (n + 1)) % 3, Nat.mod_lt _ (by decide)⟩ : digitType (n + 1))) ∘
              digitProj (n + 2) := by
          funext ω; simp only [Function.comp_apply, digitProj]
          have hlt := (mem_coprimeClasses_iff.mp (digitProj_mem_coprimeClasses (by omega : 1 ≤ n + 1) ω)).1
          exact Fin.ext (by
            change (ω (n + 1)).val = (digitProj (n + 1) ω + (ω (n + 1)).val * 3 ^ (n + 1)) / 3 ^ (n + 1) % 3
            rw [Nat.add_mul_div_right _ _ (pow_pos (by decide) _), Nat.div_eq_of_lt hlt, zero_add,
                Nat.mod_eq_of_lt (ω (n + 1)).isLt])
        rw [hfn]
        exact Measurable.comp (fun _ _ => trivial : Measurable[⊤, ⊤] _) (comap_measurable (digitProj (n + 2)))
  exact (le_iSup ℱ3 k) _ (hmeas_k trivial)

def mul2Carry (ω : Ω3) : ℕ → ℕ
  | 0 => 0
  | 1 => (2 * ((ω 0).val + 1)) / 3
  | n + 2 => (2 * (ω (n + 1)).val + mul2Carry ω (n + 1)) / 3

def mul2Omega3 (ω : Ω3) : Ω3
  | 0 => ⟨(2 * ((ω 0).val + 1)) % 3 - 1, by have := (ω 0).isLt; omega⟩
  | n + 1 => ⟨(2 * (ω (n + 1)).val + mul2Carry ω (n + 1)) % 3, Nat.mod_lt _ (by decide)⟩

lemma digitProj_mul2Omega3 {r : ℕ} (hr : 1 ≤ r) (ω : Ω3) :
    digitProj r (mul2Omega3 ω) + mul2Carry ω r * 3 ^ r = 2 * digitProj r ω := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m with
  | zero =>
      simp only [digitProj, mul2Omega3, mul2Carry]
      have := (ω 0).isLt; omega
  | succ m ih =>
      simp only [digitProj, mul2Omega3, mul2Carry]
      have hv := Nat.div_add_mod (2 * (ω (m + 1)).val + mul2Carry ω (m + 1)) 3
      rw [show 3 ^ (m + 2) = 3 * 3 ^ (m + 1) by rw [pow_succ']]
      linear_combination ih + hv * 3 ^ (m + 1)

lemma digitProj_mul2Omega3_mod {r : ℕ} (hr : 1 ≤ r) (ω : Ω3) :
    digitProj r (mul2Omega3 ω) = (2 * digitProj r ω) % 3 ^ r := by
  have h := digitProj_mul2Omega3 hr ω
  have hlt := (mem_coprimeClasses_iff.mp (digitProj_mem_coprimeClasses hr (mul2Omega3 ω))).1
  rw [← h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

lemma mul2_mod_eq_iff {r u v : ℕ} (hr : 1 ≤ r) (hu : u < 3 ^ r) (hv : v < 3 ^ r) :
    (2 * v) % 3 ^ r = (2 * u) % 3 ^ r ↔ v = u := by
  have hodd3 : 3 ^ r % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3) (n := r))
  have h2inv : (2 * ((3 ^ r + 1) / 2)) % 3 ^ r = 1 := by
    rw [show 2 * ((3 ^ r + 1) / 2) = 3 ^ r + 1 by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))
  constructor
  · intro h
    have := congrArg (fun x => (x * ((3 ^ r + 1) / 2)) % 3 ^ r) h
    rw [Nat.mod_mul_mod, Nat.mod_mul_mod,
        show 2 * v * ((3 ^ r + 1) / 2) = v * (2 * ((3 ^ r + 1) / 2)) by ring,
        show 2 * u * ((3 ^ r + 1) / 2) = u * (2 * ((3 ^ r + 1) / 2)) by ring,
        Nat.mul_mod, Nat.mul_mod u, h2inv, mul_one, mul_one, Nat.mod_mod, Nat.mod_mod,
        Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hu] at this
    exact this
  · intro h; rw [h]

lemma measurable_mul2Omega3 : Measurable mul2Omega3 := by
  have hcarry : ∀ k : ℕ, Measurable (fun ω : Ω3 => mul2Carry ω k) := fun k => by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
        cases k with
        | zero =>
            exact (measurable_of_countable (fun a : digitType 0 => (2 * (a.val + 1)) / 3)).comp
              (measurable_pi_apply 0)
        | succ m =>
            exact (measurable_of_countable (fun p : digitType (m + 1) × ℕ => (2 * p.1.val + p.2) / 3)).comp
              ((measurable_pi_apply (m + 1)).prodMk ih)
  refine measurable_pi_iff.mpr fun n => ?_
  cases n with
  | zero =>
      exact (measurable_of_countable (fun a : digitType 0 =>
        (⟨(2 * (a.val + 1)) % 3 - 1, by have := a.isLt; omega⟩ : digitType 0))).comp (measurable_pi_apply 0)
  | succ m =>
      exact (measurable_of_countable (fun p : digitType (m + 1) × ℕ =>
        (⟨(2 * p.1.val + p.2) % 3, Nat.mod_lt _ (by decide)⟩ : digitType (m + 1)))).comp
        ((measurable_pi_apply (m + 1)).prodMk (hcarry (m + 1)))

lemma measurePreserving_mul2Omega3 : MeasurePreserving mul2Omega3 μ3 μ3 := by
  refine ⟨measurable_mul2Omega3, ?_⟩
  symm
  refine (Measure.isProjectiveLimit_infinitePiNat digitUnif).unique fun I => ?_
  let r : ℕ := I.sup id + 1
  have hr : 1 ≤ r := Nat.succ_pos _
  have hsub : I ⊆ Finset.range r := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hrange_eq : (μ3.map mul2Omega3).map (Finset.range r).restrict =
      Measure.pi (fun i : Finset.range r => digitUnif i.val) := by
    refine Measure.ext_of_singleton fun a => ?_
    let u := digitsToNat r a
    have hu_mem : u ∈ coprimeClasses r := by
      let ω₀ : Ω3 := fun i => if h : i ∈ Finset.range r then a ⟨i, h⟩ else Classical.arbitrary _
      have hω₀ : (Finset.range r).restrict ω₀ = a := funext fun ⟨i, hi⟩ => dite_eq_left hi
      rw [show u = digitProj r ω₀ by dsimp [u]; rw [← hω₀, digitsToNat_restrict]]
      exact digitProj_mem_coprimeClasses hr ω₀
    have hodd3 : 3 ^ r % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3) (n := r))
    have h2inv : (2 * ((3 ^ r + 1) / 2)) % 3 ^ r = 1 := by
      rw [show 2 * ((3 ^ r + 1) / 2) = 3 ^ r + 1 by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))
    let u_inv := (u * ((3 ^ r + 1) / 2)) % 3 ^ r
    have hmem_inv : u_inv ∈ coprimeClasses r := by
      refine mem_coprimeClasses_iff.mpr ⟨Nat.mod_lt _ (pow_pos (by decide) _), ?_⟩
      rw [mod_three_of_mod_three_pow _ _ hr, Nat.mul_mod]
      have hinv3 : ((3 ^ r + 1) / 2) % 3 = 2 := by
        have hd3 : 3 ∣ 3 ^ r := dvd_pow_self 3 (by omega)
        have h2 : 2 * ((3 ^ r + 1) / 2) = 3 ^ r + 1 := by omega
        have := congrArg (· % 3) h2; omega
      have hu3 := (mem_coprimeClasses_iff.mp hu_mem).2
      rw [hinv3]; omega
    have hpre_u : mul2Omega3 ⁻¹' ((Finset.range r).restrict ⁻¹' {a}) =
        {ω : Ω3 | digitProj r ω = u_inv} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      have hset : (Finset.range r).restrict (mul2Omega3 ω) = a ↔ digitProj r (mul2Omega3 ω) = u :=
        ⟨fun h => by rw [← digitsToNat_restrict r (mul2Omega3 ω), h],
         fun h => digitsToNat_injective hr (by rw [digitsToNat_restrict, h])⟩
      rw [hset, digitProj_mul2Omega3_mod hr]
      have hv_lt := (mem_coprimeClasses_iff.mp (digitProj_mem_coprimeClasses hr ω)).1
      have h2ui : (2 * u_inv) % 3 ^ r = u := by
        dsimp [u_inv]
        rw [Nat.mul_mod_mod, show 2 * (u * ((3 ^ r + 1) / 2)) = u * (2 * ((3 ^ r + 1) / 2)) by ring,
            Nat.mul_mod, h2inv, mul_one, Nat.mod_mod,
            Nat.mod_eq_of_lt (mem_coprimeClasses_iff.mp hu_mem).1]
      rw [← h2ui]
      exact mul2_mod_eq_iff hr (mem_coprimeClasses_iff.mp hmem_inv).1 hv_lt
    rw [Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _),
        Measure.map_apply measurable_mul2Omega3 ((Finset.measurable_restrict _) (measurableSet_singleton _)),
        hpre_u, mu3_digitProj_singleton hr hmem_inv]
    exact (prod_digitUnif_singleton hr a).symm
  rw [← Finset.restrict₂_comp_restrict hsub,
      ← Measure.map_map (Finset.measurable_restrict₂ hsub) (Finset.measurable_restrict _),
      hrange_eq, ← Measure.infinitePiNat_map_restrict digitUnif (Finset.range r),
      Measure.map_map (Finset.measurable_restrict₂ hsub) (Finset.measurable_restrict _),
      Finset.restrict₂_comp_restrict hsub, Measure.infinitePiNat_map_restrict digitUnif I]

theorem ergodic_mul2Omega3 {A : Set Ω3} (hA : MeasurableSet A)
    (hinv : mul2Omega3 ⁻¹' A =ᵐ[μ3] A) :
    μ3 A = 0 ∨ μ3 A = 1 := by
  let g : Ω3 → ℝ := A.indicator (fun _ => 1)
  have hg_int : Integrable g μ3 := (integrable_const 1).indicator hA
  have hce_eq : ∀ n : ℕ, μ3[g | ℱ3 n] =ᵐ[μ3] fun _ => (μ3 A).toReal := fun n => by
    let r := n + 1
    have hr : 1 ≤ r := Nat.succ_pos n
    let cylProb : ℕ → ℝ := fun u =>
      ((coprimeClasses r).card : ℝ) * (μ3 (A ∩ {ω | digitProj r ω = u})).toReal
    have hcyl_mul2 : ∀ u ∈ coprimeClasses r, cylProb ((2 * u) % 3 ^ r) = cylProb u := fun u hu => by
      dsimp [cylProb]; congr 2
      have hset : mul2Omega3 ⁻¹' (A ∩ {ω | digitProj r ω = (2 * u) % 3 ^ r}) =ᵐ[μ3]
          (A ∩ {ω | digitProj r ω = u}) := by
        filter_upwards [hinv] with ω hω
        have hiff_u : digitProj r (mul2Omega3 ω) = (2 * u) % 3 ^ r ↔ digitProj r ω = u := by
          rw [digitProj_mul2Omega3_mod hr]
          exact mul2_mod_eq_iff hr (mem_coprimeClasses_iff.mp hu).1
            (mem_coprimeClasses_iff.mp (digitProj_mem_coprimeClasses hr ω)).1
        exact ⟨fun ⟨ha, hd⟩ => ⟨hω.mp ha, hiff_u.mp hd⟩, fun ⟨ha, hd⟩ => ⟨hω.mpr ha, hiff_u.mpr hd⟩⟩
      calc μ3 (A ∩ {ω | digitProj r ω = (2 * u) % 3 ^ r})
          = μ3 (mul2Omega3 ⁻¹' (A ∩ {ω | digitProj r ω = (2 * u) % 3 ^ r})) :=
              (measurePreserving_mul2Omega3.measure_preimage
                (hA.inter (digitProj_measurable r (measurableSet_singleton _))).nullMeasurableSet).symm
        _ = μ3 (A ∩ {ω | digitProj r ω = u}) := measure_congr hset
    have hord2 : orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) := by
      have h6 : orderOf (2 : ZMod (3 ^ 2)) = 6 := by
        rw [orderOf_eq_iff (by decide : 0 < 6)]
        refine ⟨by decide, fun m hm6 hm0 => ?_⟩
        interval_cases m <;> decide
      omega
    have hord_r : orderOf (2 : ZMod (3 ^ r)) = Nat.totient (3 ^ r) :=
      orderOf_two_mod_p_pow_eq_totient_of_sq (by decide : Nat.Prime 3) (by decide) hord2 r hr
    have hconst_u : ∀ u ∈ coprimeClasses r, cylProb u = cylProb 1 := fun u hu => by
      have hpow_inv : ∀ j : ℕ, cylProb (2 ^ j % 3 ^ r) = cylProb 1 := fun j => by
        induction j with
        | zero => simp [Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide) : 1 < 3 ^ r)]
        | succ j ih =>
            have hmj : 2 ^ j % 3 ^ r ∈ coprimeClasses r := by
              refine mem_coprimeClasses_iff.mpr ⟨Nat.mod_lt _ (pow_pos (by decide) _), ?_⟩
              rw [mod_three_of_mod_three_pow _ _ hr]
              intro h0
              have hd : 3 ∣ 2 ^ j := Nat.dvd_of_mod_eq_zero h0
              have hcop : Nat.Coprime (2 ^ j) 3 := (by decide : Nat.Coprime 2 3).pow_left j
              exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hcop.symm hd
            rw [show 2 ^ (j + 1) % 3 ^ r = (2 * (2 ^ j % 3 ^ r)) % 3 ^ r by
                  rw [pow_succ', Nat.mul_mod_mod],
                hcyl_mul2 _ hmj, ih]
      have hcop_u : Nat.Coprime u (3 ^ r) :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr fun hd =>
          (mem_coprimeClasses_iff.mp hu).2 (Nat.mod_eq_zero_of_dvd hd)).symm.pow_right r
      have hcop2 : Nat.Coprime 2 (3 ^ r) := (by decide : Nat.Coprime 2 3).pow_right r
      let g2 : (ZMod (3 ^ r))ˣ := ZMod.unitOfCoprime 2 hcop2
      have hord_g : orderOf g2 = Fintype.card (ZMod (3 ^ r))ˣ := by
        rw [ZMod.card_units_eq_totient, ← hord_r]
        exact (orderOf_injective (Units.coeHom (ZMod (3 ^ r))) (fun _ _ h => Units.ext h) g2).symm
      have hinj : Function.Injective (fun j : Fin (Fintype.card (ZMod (3 ^ r))ˣ) => g2 ^ j.val) := by
        intro i j heq; apply Fin.ext; dsimp only at heq
        have hsub : orderOf g2 ∣ (max i.val j.val - min i.val j.val) := by
          by_cases hij : i.val ≤ j.val
          · rw [max_eq_right hij, min_eq_left hij]
            refine orderOf_dvd_of_pow_eq_one (mul_left_cancel (a := g2 ^ i.val) ?_)
            rw [← pow_add, show i.val + (j.val - i.val) = j.val by omega, mul_one, heq.symm]
          · push Not at hij; rw [max_eq_left hij.le, min_eq_right hij.le]
            refine orderOf_dvd_of_pow_eq_one (mul_left_cancel (a := g2 ^ j.val) ?_)
            rw [← pow_add, show j.val + (i.val - j.val) = i.val by omega, mul_one, heq]
        rw [hord_g] at hsub
        have := Nat.eq_zero_of_dvd_of_lt hsub (by omega : max i.val j.val - min i.val j.val < Fintype.card (ZMod (3 ^ r))ˣ)
        omega
      obtain ⟨j, hj⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, Fintype.card_fin _⟩).2
        (ZMod.unitOfCoprime u hcop_u)
      have hmod : 2 ^ j.val % 3 ^ r = u := by
        have hcast : ((2 ^ j.val : ℕ) : ZMod (3 ^ r)) = (u : ZMod (3 ^ r)) := by
          simpa [g2] using congrArg Units.val hj
        have hm : 2 ^ j.val % 3 ^ r = u % 3 ^ r := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
        rwa [Nat.mod_eq_of_lt (mem_coprimeClasses_iff.mp hu).1] at hm
      rw [← hmod, hpow_inv j.val]
    have hsum_cyl : ∑ u ∈ coprimeClasses r, (μ3 (A ∩ {ω | digitProj r ω = u})).toReal = (μ3 A).toReal := by
      have hun : A = ⋃ u ∈ coprimeClasses r, (A ∩ {ω | digitProj r ω = u}) := by
        ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
        exact ⟨fun h => ⟨digitProj r ω, digitProj_mem_coprimeClasses hr ω, h, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
      have hdisj : Set.PairwiseDisjoint (coprimeClasses r : Set ℕ) (fun u => A ∩ {ω | digitProj r ω = u}) :=
        fun u₁ _ u₂ _ hne => Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.2.symm.trans h2.2)
      conv_rhs => rw [hun]
      rw [measure_biUnion_finset hdisj
          (fun u _ => hA.inter (digitProj_measurable r (measurableSet_singleton u))),
          ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    have hc_val : cylProb 1 = (μ3 A).toReal := by
      have hcard_pos : (0 : ℝ) < ((coprimeClasses r).card : ℝ) := by
        exact_mod_cast (coprimeClasses_nonempty hr).card_pos
      have hs := Finset.sum_congr rfl hconst_u
      rw [Finset.sum_const, nsmul_eq_mul] at hs
      have hL : ∑ u ∈ coprimeClasses r, cylProb u = ((coprimeClasses r).card : ℝ) * (μ3 A).toReal := by
        dsimp [cylProb]; rw [← Finset.mul_sum, hsum_cyl]
      exact mul_left_cancel₀ hcard_pos.ne' (hs.symm.trans hL)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ3.le n) hg_int
      (fun _ _ _ => integrableOn_const) ?_ aestronglyMeasurable_const).symm
    intro s hs _
    rcases hs with ⟨B, _, rfl⟩
    let S := (coprimeClasses r).filter (fun u => u ∈ B)
    have hpre : digitProj r ⁻¹' B = ⋃ u ∈ S, {ω | digitProj r ω = u} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq, S, exists_prop]
      exact ⟨fun h => ⟨digitProj r ω, ⟨digitProj_mem_coprimeClasses hr ω, h⟩, rfl⟩,
        fun ⟨_, ⟨_, hu⟩, heq⟩ => heq ▸ hu⟩
    have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun u => {ω | digitProj r ω = u}) :=
      fun u₁ _ u₂ _ hne => Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
    have hmeas : ∀ u ∈ S, MeasurableSet {ω | digitProj r ω = u} :=
      fun u _ => digitProj_measurable r (measurableSet_singleton u)
    rw [hpre, integral_biUnion_finset S hmeas hdisj (fun _ _ => hg_int.integrableOn),
        integral_biUnion_finset S hmeas hdisj (fun _ _ => integrableOn_const)]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_mem := (Finset.mem_filter.mp hu).1
    have hcard_pos : (0 : ℝ) < ((coprimeClasses r).card : ℝ) := by
      exact_mod_cast (coprimeClasses_nonempty hr).card_pos
    rw [setIntegral_const, smul_eq_mul, Measure.real, mu3_digitProj_singleton hr hu_mem,
        ENNReal.toReal_inv, ENNReal.toReal_natCast,
        show ∫ ω in {ω | digitProj r ω = u}, g ω ∂μ3 = (μ3 (A ∩ {ω | digitProj r ω = u})).toReal by
          dsimp [g]; rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real, Set.inter_comm]]
    have hcu := (hconst_u u hu_mem).trans hc_val
    dsimp [cylProb] at hcu
    rw [← hcu]; field_simp [hcard_pos.ne']
  have hlevy := MeasureTheory.tendsto_ae_condExp (μ := μ3) (ℱ := ℱ3) g
  rw [iSup_ℱ3_eq_pi, condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_const.indicator hA) hg_int] at hlevy
  have hconst_ae : ∀ᵐ ω ∂μ3, g ω = (μ3 A).toReal := by
    filter_upwards [hlevy, ae_all_iff.mpr hce_eq] with ω hlim heqn
    exact tendsto_nhds_unique (hlim.congr heqn) tendsto_const_nhds
  by_cases h0 : (μ3 A).toReal = 0
  · left; exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  · right
    have hpos : 0 < μ3 A := pos_iff_ne_zero.mpr fun hz => h0 (by simp [hz])
    have heq_m : μ3 (A ∩ {ω | g ω = (μ3 A).toReal}) = μ3 A := by
      refine measure_congr ?_
      filter_upwards [hconst_ae] with ω hω
      exact ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
    obtain ⟨ω, hωA, hωeq⟩ := MeasureTheory.nonempty_of_measure_ne_zero (heq_m.symm ▸ hpos.ne')
    have h1 : (μ3 A).toReal = 1 := by simp [g, Set.indicator_of_mem hωA] at hωeq; exact hωeq.symm
    have h := ENNReal.ofReal_toReal (measure_ne_top μ3 A)
    rw [h1, ENNReal.ofReal_one] at h
    exact h.symm

end

end CollatzAnalytic.KrasikovThreeAdicHaarSpaceBase

/- APAF Bioinformatics | KrasikovThreeAdicHaarSpaceBase.lean | Approved | 2026-12-24 -/
