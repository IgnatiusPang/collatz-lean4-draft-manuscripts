/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.CondEntropyCarryFlattening

/-!
# Odd-`c` Arithmetic-Progression, Short-Interval, & Gap Counting Base (`PT #304` Base)

Exact finite counting definitions, closed-form cardinality bounds, divisor-transfer inequalities,
short-interval bridges, and pigeonhole maximal-exception-gap lemmas for
`OddCQuantShortIntervalAndArithProgCore` (`PT #304`). Zero `sorryAx`, zero `Lean.ofReduceBool`,
zero legacy hub imports, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCQuantShortIntervalAndArithProgBase

open scoped BigOperators Classical
open PostTaoBridge.DyadicShellNaturalDensity

/-! ## 1. Finite Arithmetic-Progression & Short-Interval Definitions -/

/-- Elements of `{1, ..., N}` congruent to `a` modulo `q`. -/
def apFinset (q a N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (N + 1)).filter (fun n => n % q = a % q)

/-- Cardinality of `apFinset q a N`. -/
def apSize (q a N : ℕ) : ℕ :=
  (apFinset q a N).card

/-- Count of `E ∩ apFinset q a N`. -/
noncomputable def apCount (E : Set ℕ) (q a N : ℕ) : ℕ :=
  ((apFinset q a N).filter (· ∈ E)).card

/-- Finite density of `E` along the residue class `a mod q` up to `N`. -/
noncomputable def apDensity (E : Set ℕ) (q a N : ℕ) : ℝ :=
  (apCount E q a N : ℝ) / (apSize q a N : ℝ)

/-- Half-open short interval `(N, N + H]`. -/
def shortIntFinset (N H : ℕ) : Finset ℕ :=
  Finset.Ioc N (N + H)

/-- Count of `E ∩ (N, N + H]`. -/
noncomputable def shortIntCount (E : Set ℕ) (N H : ℕ) : ℕ :=
  ((shortIntFinset N H).filter (· ∈ E)).card

/-- Finite density of `E` on the short interval `(N, N + H]`. -/
noncomputable def shortIntDensity (E : Set ℕ) (N H : ℕ) : ℝ :=
  (shortIntCount E N H : ℝ) / (H : ℝ)

/-- Elements of `(N, N + H]` congruent to `a` modulo `q`. -/
def apShortIntFinset (q a N H : ℕ) : Finset ℕ :=
  (shortIntFinset N H).filter (fun n => n % q = a % q)

/-- Cardinality of `apShortIntFinset q a N H`. -/
def apShortIntSize (q a N H : ℕ) : ℕ :=
  (apShortIntFinset q a N H).card

/-- Count of `E ∩ apShortIntFinset q a N H`. -/
noncomputable def apShortIntCount (E : Set ℕ) (q a N H : ℕ) : ℕ :=
  ((apShortIntFinset q a N H).filter (· ∈ E)).card

/-- Finite density of `E` on `(N, N + H]` restricted to `a mod q`. -/
noncomputable def apShortIntDensity (E : Set ℕ) (q a N H : ℕ) : ℝ :=
  (apShortIntCount E q a N H : ℝ) / (apShortIntSize q a N H : ℝ)

lemma shortIntFinset_card (N H : ℕ) : (shortIntFinset N H).card = H := by
  simp [shortIntFinset, Nat.card_Ioc]

lemma shortIntFinset_subset_Ico (N H : ℕ) :
    shortIntFinset N H ⊆ Finset.Ico 1 (N + H + 1) := by
  intro n hn
  rw [shortIntFinset, Finset.mem_Ioc] at hn
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

lemma apFinset_subset_Ico (q a N : ℕ) :
    apFinset q a N ⊆ Finset.Ico 1 (N + 1) :=
  Finset.filter_subset _ _

lemma apCount_le_natCount (E : Set ℕ) (q a N : ℕ) :
    apCount E q a N ≤ natCount E N := by
  unfold apCount natCount
  refine Finset.card_le_card fun n hn => ?_
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨apFinset_subset_Ico q a N hn.1, hn.2⟩

lemma apCount_le_apSize (E : Set ℕ) (q a N : ℕ) :
    apCount E q a N ≤ apSize q a N :=
  Finset.card_filter_le _ _

lemma shortIntCount_le_H (E : Set ℕ) (N H : ℕ) :
    shortIntCount E N H ≤ H :=
  (Finset.card_filter_le _ _).trans_eq (shortIntFinset_card N H)

lemma shortIntCount_le_natCount (E : Set ℕ) (N H : ℕ) :
    shortIntCount E N H ≤ natCount E (N + H) := by
  unfold shortIntCount natCount
  refine Finset.card_le_card fun n hn => ?_
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨shortIntFinset_subset_Ico N H hn.1, hn.2⟩

lemma apShortIntCount_le_apShortIntSize (E : Set ℕ) (q a N H : ℕ) :
    apShortIntCount E q a N H ≤ apShortIntSize q a N H :=
  Finset.card_filter_le _ _

lemma apShortIntCount_le_natCount (E : Set ℕ) (q a N H : ℕ) :
    apShortIntCount E q a N H ≤ natCount E (N + H) := by
  unfold apShortIntCount natCount
  refine Finset.card_le_card fun n hn => ?_
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨shortIntFinset_subset_Ico N H (Finset.mem_filter.mp hn.1).1, hn.2⟩

/-! ## 2. Exact Arithmetic-Progression Cardinality, Partition, & Complement -/

/-- Exact closed form for `apSize q a N` (`1 ≤ q`). -/
theorem apSize_eq_closed_form {q : ℕ} (hq : 1 ≤ q) (a N : ℕ) :
    apSize q a N =
      if a % q = 0 then N / q
      else if N < a % q then 0
      else (N - a % q) / q + 1 := by
  set r := a % q
  have hr_lt : r < q := Nat.mod_lt a hq
  unfold apSize
  by_cases hr0 : r = 0
  · rw [ite_eq_left hr0]
    have hbij : apFinset q a N = (Finset.range (N / q)).image (fun k => q * (k + 1)) := by
      ext n
      simp only [apFinset, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, hmod⟩
        have hmod0 : n % q = 0 := by simpa [r, hr0] using hmod
        have hqpos : 1 ≤ n / q := by
          have hdm := Nat.div_add_mod n q
          by_contra hlt
          have hz : n / q = 0 := Nat.eq_zero_of_not_pos (fun hpos => hlt hpos)
          rw [hz, mul_zero, zero_add, hmod0] at hdm
          omega
        refine ⟨n / q - 1, ?_, ?_⟩
        · have hle : n / q ≤ N / q := Nat.div_le_div_right (by omega)
          omega
        · have hdm := Nat.div_add_mod n q
          rw [show n / q - 1 + 1 = n / q by omega]
          omega
      · rintro ⟨k, hk, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact Nat.mul_pos hq (Nat.succ_pos k)
        · have h1 : q * (k + 1) ≤ q * (N / q) := Nat.mul_le_mul_left q (by omega)
          have h2 := Nat.mul_div_le N q
          omega
        · have ha0 : a % q = 0 := hr0
          rw [ha0, Nat.mul_mod_right]
    rw [hbij, Finset.card_image_of_injective _ (fun k₁ k₂ h => by
      have := Nat.eq_of_mul_eq_mul_left hq h; omega), Finset.card_range]
  · rw [ite_eq_right hr0]
    by_cases hNr : N < r
    · rw [ite_eq_left hNr]
      have hempty : apFinset q a N = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        simp only [apFinset, Finset.mem_filter, Finset.mem_Ico] at hn
        have := Nat.div_add_mod n q
        have hmod : n % q = r := hn.2
        have : r ≤ n := by omega
        omega
      simp [hempty]
    · rw [ite_eq_right hNr]
      have hbij : apFinset q a N =
          (Finset.range ((N - r) / q + 1)).image (fun k => q * k + r) := by
        ext n
        simp only [apFinset, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨hn1, hnN⟩, hmod⟩
          have hmodr : n % q = r := hmod
          refine ⟨n / q, ?_, by rw [← hmodr, Nat.div_add_mod]⟩
          have hle : q * (n / q) ≤ N - r := by have := Nat.div_add_mod n q; omega
          have hdiv : n / q ≤ (N - r) / q :=
            (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hle)
          omega
        · rintro ⟨k, hk, rfl⟩
          refine ⟨⟨by omega, ?_⟩, ?_⟩
          · have hmul : q * k ≤ q * ((N - r) / q) := Nat.mul_le_mul_left q (by omega)
            have := Nat.mul_div_le (N - r) q
            omega
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      rw [hbij, Finset.card_image_of_injective _ (fun k₁ k₂ h => by
        have : q * k₁ = q * k₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left hq this), Finset.card_range]

/-- Uniform two-sided cardinality bounds `N / q ≤ apSize q a N ≤ N / q + 1` and
the real lower bound `N / (2 * q) ≤ apSize q a N` for `1 ≤ q ≤ N`. -/
theorem apSize_bounds {q : ℕ} (hq : 1 ≤ q) (a N : ℕ) :
    (N / q ≤ apSize q a N ∧ apSize q a N ≤ N / q + 1) ∧
    (q ≤ N → 1 ≤ apSize q a N ∧ (N : ℝ) / (2 * (q : ℝ)) ≤ (apSize q a N : ℝ)) := by
  have htwo : N / q ≤ apSize q a N ∧ apSize q a N ≤ N / q + 1 := by
    rw [apSize_eq_closed_form hq a N]
    set r := a % q
    have hr_lt : r < q := Nat.mod_lt a hq
    split_ifs with hr0 hNr
    · exact ⟨le_rfl, Nat.le_succ _⟩
    · have : N / q = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · constructor
      · have hle : N ≤ (N - r) + q := by omega
        calc N / q ≤ ((N - r) + q) / q := Nat.div_le_div_right hle
          _ = (N - r) / q + 1 := Nat.add_div_right (N - r) hq
      · exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le N r)) 1
  refine ⟨htwo, fun hqN => ?_⟩
  have hdiv1 : 1 ≤ N / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have hsz1 : 1 ≤ apSize q a N := hdiv1.trans htwo.1
  refine ⟨hsz1, ?_⟩
  have hN_lt : N < q * (N / q + 1) := by
    have hdm := Nat.div_add_mod N q
    have hml := Nat.mod_lt N hq
    rw [mul_add, mul_one]; omega
  have hN_le : N ≤ 2 * q * apSize q a N := by
    have h1 : N / q + 1 ≤ 2 * (N / q) := by omega
    have h2 : 2 * (N / q) ≤ 2 * apSize q a N := Nat.mul_le_mul_left 2 htwo.1
    calc N ≤ q * (N / q + 1) := hN_lt.le
      _ ≤ q * (2 * apSize q a N) := Nat.mul_le_mul_left q (h1.trans h2)
      _ = 2 * q * apSize q a N := by ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))]
  have hr : (N : ℝ) ≤ 2 * (q : ℝ) * (apSize q a N : ℝ) := by exact_mod_cast hN_le
  linarith

/-- Partition sum over residue classes modulo `q`: sizes sum to `N` and counts sum to
`natCount E N`. -/
theorem apFinset_partition_sum (E : Set ℕ) {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    (∑ a ∈ Finset.range q, apSize q a N = N) ∧
    (∑ a ∈ Finset.range q, apCount E q a N = natCount E N) := by
  have hpart : ∀ (S : Finset ℕ),
      ∑ a ∈ Finset.range q, (S.filter (fun n => n % q = a % q)).card = S.card := by
    intro S
    have hcongr : ∑ a ∈ Finset.range q, (S.filter (fun n => n % q = a % q)).card =
        ∑ a ∈ Finset.range q, (S.filter (fun n => n % q = a)).card :=
      Finset.sum_congr rfl fun a ha => by
        congr 1; ext n; simp [Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
    rw [hcongr]
    have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.range q)
      (f := fun n => n % q) (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hq))
    exact hfib.symm
  constructor
  · simpa [apSize, apFinset] using hpart (Finset.Ico 1 (N + 1))
  · have hswap : ∀ a : ℕ, apCount E q a N =
        (((Finset.Ico 1 (N + 1)).filter (· ∈ E)).filter (fun n => n % q = a % q)).card := by
      intro a; unfold apCount apFinset; congr 1; ext n
      simp only [Finset.mem_filter]; tauto
    simpa [hswap, natCount] using hpart ((Finset.Ico 1 (N + 1)).filter (· ∈ E))

/-- Exact complement identity `apDensity Eᶜ q a N = 1 - apDensity E q a N`. -/
theorem apDensity_complement (E : Set ℕ) {q a N : ℕ} (hsz : 1 ≤ apSize q a N) :
    apDensity Eᶜ q a N = 1 - apDensity E q a N := by
  unfold apDensity apCount apSize at *
  have hsz_pos : (0 : ℝ) < ((apFinset q a N).card : ℝ) := by exact_mod_cast hsz
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hsz_pos.ne']
  simp_rw [← Finset.sum_boole (R := ℝ)]
  rw [← Finset.sum_add_distrib]
  trans ∑ _n ∈ apFinset q a N, (1 : ℝ)
  · exact Finset.sum_congr rfl fun n _ => by by_cases h : n ∈ E <;> simp [h]
  · simp

/-! ## 3. Exact Sharp Divisor-Transfer Bounds & Short-Interval Bridges -/

/-- Sharp divisor-transfer inequality along arithmetic progressions (`1 ≤ q ≤ N`):
`apDensity E q a N ≤ (N / apSize q a N) * natDensity E N ≤ 2 * q * natDensity E N`,
plus exact equality attainment at `E = (apFinset q a N : Set ℕ)`. -/
theorem apDensity_le_natDensity_transfer (E : Set ℕ) {q a N : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N) :
    apDensity E q a N ≤ ((N : ℝ) / (apSize q a N : ℝ)) * natDensity E N ∧
    apDensity E q a N ≤ 2 * (q : ℝ) * natDensity E N := by
  have ⟨hsz1, hsz_lb⟩ := (apSize_bounds hq a N).2 hqN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsz_pos : (0 : ℝ) < (apSize q a N : ℝ) := by exact_mod_cast hsz1
  have hcnt : (apCount E q a N : ℝ) ≤ (natCount E N : ℝ) := by
    exact_mod_cast apCount_le_natCount E q a N
  have hsharp : apDensity E q a N ≤ ((N : ℝ) / (apSize q a N : ℝ)) * natDensity E N := by
    unfold apDensity natDensity
    calc (apCount E q a N : ℝ) / (apSize q a N : ℝ)
        ≤ (natCount E N : ℝ) / (apSize q a N : ℝ) := div_le_div_of_nonneg_right hcnt hsz_pos.le
      _ = ((N : ℝ) / (apSize q a N : ℝ)) * ((natCount E N : ℝ) / (N : ℝ)) := by
          field_simp [hN_pos.ne', hsz_pos.ne']
  have hfac : (N : ℝ) / (apSize q a N : ℝ) ≤ 2 * (q : ℝ) := by
    rw [div_le_iff₀ hsz_pos]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp hsz_lb
    linarith
  have hnd_nn : 0 ≤ natDensity E N := by unfold natDensity; positivity
  exact ⟨hsharp, hsharp.trans (mul_le_mul_of_nonneg_right hfac hnd_nn)⟩

/-- Sharpness witness: equality holds in `apDensity_le_natDensity_transfer` at `E = apFinset q a N`. -/
theorem apDensity_transfer_sharp_attainment {q a N : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N) :
    let E : Set ℕ := (apFinset q a N : Set ℕ)
    apDensity E q a N = ((N : ℝ) / (apSize q a N : ℝ)) * natDensity E N := by
  intro E
  have hsz1 : 1 ≤ apSize q a N := ((apSize_bounds hq a N).2 hqN).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsz_pos : (0 : ℝ) < (apSize q a N : ℝ) := by exact_mod_cast hsz1
  have hapc : apCount E q a N = apSize q a N := by
    unfold apCount apSize; congr 1; ext n
    simp only [Finset.mem_filter, E, Finset.mem_coe, and_self]
  have hnc : natCount E N = apSize q a N := by
    unfold natCount apSize; congr 1; ext n
    simp only [Finset.mem_filter, E, Finset.mem_coe]
    exact ⟨fun h => h.2, fun hn => ⟨apFinset_subset_Ico q a N hn, hn⟩⟩
  unfold apDensity natDensity
  rw [hapc, hnc]
  field_simp [hN_pos.ne', hsz_pos.ne']

/-- Exact difference formula `shortIntCount E N H = natCount E (N + H) - natCount E N`. -/
theorem shortIntCount_eq_sub (E : Set ℕ) (N H : ℕ) :
    shortIntCount E N H = natCount E (N + H) - natCount E N := by
  unfold shortIntCount natCount shortIntFinset
  have hunion : Finset.Ico 1 (N + H + 1) = Finset.Ico 1 (N + 1) ∪ Finset.Ioc N (N + H) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Ico 1 (N + 1)) (Finset.Ioc N (N + H)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2; simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega
  have hadd : ((Finset.Ico 1 (N + H + 1)).filter (· ∈ E)).card =
      ((Finset.Ico 1 (N + 1)).filter (· ∈ E)).card +
        ((Finset.Ioc N (N + H)).filter (· ∈ E)).card := by
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) hdisj)]
  omega

/-- Closed-interval bridge: `[N, N + H]` adds at most one element (`n = N`) beyond `(N, N + H]`. -/
theorem shortInt_closed_interval_bridge (E : Set ℕ) (N H : ℕ) :
    ((Finset.Icc N (N + H)).filter (· ∈ E)).card ≤ shortIntCount E N H + 1 := by
  unfold shortIntCount shortIntFinset
  have hsub : Finset.Icc N (N + H) ⊆ insert N (Finset.Ioc N (N + H)) := by
    intro n hn; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc] at hn ⊢; omega
  have h1 : ((Finset.Icc N (N + H)).filter (· ∈ E)).card ≤
      ((insert N (Finset.Ioc N (N + H))).filter (· ∈ E)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have h2 : ((insert N (Finset.Ioc N (N + H))).filter (· ∈ E)).card ≤
      ((Finset.Ioc N (N + H)).filter (· ∈ E)).card + 1 := by
    rw [Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_le _ _
    · exact Nat.le_succ _
  exact h1.trans h2

/-- Short-interval transfer inequality:
`shortIntDensity E N H ≤ ((N + H) / H) * natDensity E (N + H)`, and when `H ≤ N`,
`≤ (2 * N / H) * natDensity E (N + H)`. -/
theorem shortIntDensity_le_natDensity_transfer (E : Set ℕ) {N H : ℕ} (hH : 1 ≤ H) :
    shortIntDensity E N H ≤ (((N + H : ℕ) : ℝ) / (H : ℝ)) * natDensity E (N + H) ∧
    (H ≤ N → shortIntDensity E N H ≤ (2 * (N : ℝ) / (H : ℝ)) * natDensity E (N + H)) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hNH_pos : (0 : ℝ) < ((N + H : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + H by omega)
  have hcnt : (shortIntCount E N H : ℝ) ≤ (natCount E (N + H) : ℝ) := by
    exact_mod_cast shortIntCount_le_natCount E N H
  have hmain : shortIntDensity E N H ≤ (((N + H : ℕ) : ℝ) / (H : ℝ)) * natDensity E (N + H) := by
    unfold shortIntDensity natDensity
    calc (shortIntCount E N H : ℝ) / (H : ℝ)
        ≤ (natCount E (N + H) : ℝ) / (H : ℝ) := div_le_div_of_nonneg_right hcnt hH_pos.le
      _ = (((N + H : ℕ) : ℝ) / (H : ℝ)) * ((natCount E (N + H) : ℝ) / ((N + H : ℕ) : ℝ)) := by
          field_simp [hH_pos.ne', hNH_pos.ne']
  refine ⟨hmain, fun hHN => hmain.trans ?_⟩
  have hfac : ((N + H : ℕ) : ℝ) / (H : ℝ) ≤ 2 * (N : ℝ) / (H : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show N + H ≤ 2 * N by omega)) hH_pos.le
  exact mul_le_mul_of_nonneg_right hfac (by unfold natDensity; positivity)

/-- Cardinality bounds and natural-density transfer for `apShortIntFinset q a N H` (`1 ≤ q`). -/
theorem apShortInt_bounds_and_transfer (E : Set ℕ) {q a N H : ℕ} (hq : 1 ≤ q) :
    (H / q ≤ apShortIntSize q a N H ∧ apShortIntSize q a N H ≤ H / q + 1) ∧
    (q ≤ H →
      1 ≤ apShortIntSize q a N H ∧
      (H : ℝ) / (2 * (q : ℝ)) ≤ (apShortIntSize q a N H : ℝ) ∧
      apShortIntDensity E q a N H ≤
        (2 * (q : ℝ) * ((N + H : ℕ) : ℝ) / (H : ℝ)) * natDensity E (N + H)) := by
  have hlb : H / q ≤ apShortIntSize q a N H := by
    set s : ℕ := (a % q + q - (N + 1) % q) % q
    have hs_lt : s < q := Nat.mod_lt _ hq
    have hs_mod : (N + 1 + s) % q = a % q := by
      have hm1 : (N + 1) % q < q := Nat.mod_lt _ hq
      have hm2 : a % q < q := Nat.mod_lt _ hq
      have hsum_eq : N + 1 + (a % q + q - (N + 1) % q) =
          q * ((N + 1) / q + 1) + a % q := by
        have hdm := Nat.div_add_mod (N + 1) q
        rw [mul_add, mul_one]; omega
      have h1 : (N + 1 + (a % q + q - (N + 1) % q)) % q = a % q := by
        rw [hsum_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hm2]
      calc (N + 1 + s) % q = ((N + 1) % q + s % q) % q := Nat.add_mod _ _ _
        _ = ((N + 1) % q + (a % q + q - (N + 1) % q) % q) % q := by
            dsimp only [s]; rw [Nat.mod_mod]
        _ = (N + 1 + (a % q + q - (N + 1) % q)) % q := (Nat.add_mod _ _ _).symm
        _ = a % q := h1
    let img := (Finset.range (H / q)).image (fun k => N + 1 + q * k + s)
    have hsub : img ⊆ apShortIntFinset q a N H := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      have hk_lt : k < H / q := Finset.mem_range.mp hk
      have hmul : q * (k + 1) ≤ H :=
        (Nat.mul_le_mul_left q hk_lt).trans (Nat.mul_div_le H q)
      rw [apShortIntFinset, Finset.mem_filter, shortIntFinset, Finset.mem_Ioc]
      refine ⟨⟨by omega, by rw [mul_add, mul_one] at hmul; omega⟩, ?_⟩
      rw [show N + 1 + q * k + s = q * k + (N + 1 + s) by ring, Nat.mul_add_mod, hs_mod]
    have hcard : img.card = H / q := by
      rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => by
        have : q * k₁ = q * k₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left hq this), Finset.card_range]
    exact hcard ▸ Finset.card_le_card hsub
  have hub : apShortIntSize q a N H ≤ H / q + 1 := by
    have hinj : Set.InjOn (fun n : ℕ => (n - (N + 1)) / q) (apShortIntFinset q a N H : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_coe, apShortIntFinset, Finset.mem_filter, shortIntFinset, Finset.mem_Ioc] at hn₁ hn₂
      have hm1 := Nat.div_add_mod (n₁ - (N + 1)) q
      have hm2 := Nat.div_add_mod (n₂ - (N + 1)) q
      have hrm : (n₁ - (N + 1)) % q = (n₂ - (N + 1)) % q := by
        have hmeq : (n₁ - (N + 1)) + (N + 1) ≡ (n₂ - (N + 1)) + (N + 1) [MOD q] := by
          rw [Nat.ModEq, Nat.sub_add_cancel (by omega : N + 1 ≤ n₁),
            Nat.sub_add_cancel (by omega : N + 1 ≤ n₂), hn₁.2, hn₂.2]
        exact Nat.ModEq.add_right_cancel' (N + 1) hmeq
      dsimp only at heq
      have hsub_eq : n₁ - (N + 1) = n₂ - (N + 1) := by rw [← hm1, ← hm2, heq, hrm]
      omega
    have hmaps : ∀ n ∈ apShortIntFinset q a N H, (n - (N + 1)) / q ∈ Finset.range (H / q + 1) := by
      intro n hn
      rw [apShortIntFinset, Finset.mem_filter, shortIntFinset, Finset.mem_Ioc] at hn
      rw [Finset.mem_range]
      have : (n - (N + 1)) / q ≤ H / q := Nat.div_le_div_right (by omega)
      omega
    have hle := Finset.card_le_card_of_injOn (fun n => (n - (N + 1)) / q) hmaps hinj
    simpa [apShortIntSize] using hle
  refine ⟨⟨hlb, hub⟩, fun hqH => ?_⟩
  have hdiv1 : 1 ≤ H / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have hsz1 : 1 ≤ apShortIntSize q a N H := hdiv1.trans hlb
  have hsz_lb : (H : ℝ) / (2 * (q : ℝ)) ≤ (apShortIntSize q a N H : ℝ) := by
    have hH_lt : H < q * (H / q + 1) := by
      have hdm := Nat.div_add_mod H q
      have hml := Nat.mod_lt H hq
      rw [mul_add, mul_one]; omega
    have hH_le : H ≤ 2 * q * apShortIntSize q a N H := by
      calc H ≤ q * (H / q + 1) := hH_lt.le
        _ ≤ q * (2 * apShortIntSize q a N H) := Nat.mul_le_mul_left q (by omega)
        _ = 2 * q * apShortIntSize q a N H := by ring
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))]
    have hr : (H : ℝ) ≤ 2 * (q : ℝ) * (apShortIntSize q a N H : ℝ) := by exact_mod_cast hH_le
    linarith
  have htrans : apShortIntDensity E q a N H ≤
      (2 * (q : ℝ) * ((N + H : ℕ) : ℝ) / (H : ℝ)) * natDensity E (N + H) := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hNH_pos : (0 : ℝ) < ((N + H : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + H by omega)
    have hsz_pos : (0 : ℝ) < (apShortIntSize q a N H : ℝ) := by exact_mod_cast hsz1
    have hcnt : (apShortIntCount E q a N H : ℝ) ≤ (natCount E (N + H) : ℝ) := by
      exact_mod_cast apShortIntCount_le_natCount E q a N H
    have hfac : ((N + H : ℕ) : ℝ) / (apShortIntSize q a N H : ℝ) ≤
        2 * (q : ℝ) * ((N + H : ℕ) : ℝ) / (H : ℝ) := by
      rw [div_le_div_iff₀ hsz_pos hH_pos]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp hsz_lb
      nlinarith
    unfold apShortIntDensity natDensity
    calc (apShortIntCount E q a N H : ℝ) / (apShortIntSize q a N H : ℝ)
        ≤ (natCount E (N + H) : ℝ) / (apShortIntSize q a N H : ℝ) :=
          div_le_div_of_nonneg_right hcnt hsz_pos.le
      _ = (((N + H : ℕ) : ℝ) / (apShortIntSize q a N H : ℝ)) *
            ((natCount E (N + H) : ℝ) / ((N + H : ℕ) : ℝ)) := by
          field_simp [hNH_pos.ne', hsz_pos.ne']
      _ ≤ (2 * (q : ℝ) * ((N + H : ℕ) : ℝ) / (H : ℝ)) *
            ((natCount E (N + H) : ℝ) / ((N + H : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
  exact ⟨hsz1, hsz_lb, htrans⟩

/-! ## 4. Exact Pigeonhole Maximal-Exception-Gap Lemmas -/

/-- General finite pigeonhole lemma: if fewer elements of `s` belong to `E` than `s.card`,
some element of `s` lies outside `E`. -/
lemma exists_not_mem_shortInt_of_lt_card (E : Set ℕ) (s : Finset ℕ)
    (hlt : (s.filter (· ∈ E)).card < s.card) :
    ∃ n ∈ s, n ∉ E := by
  by_contra hall
  push Not at hall
  have heq : s.filter (· ∈ E) = s := Finset.filter_eq_self.mpr hall
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- If `shortIntCount E N H < H`, there exists `n ∈ (N, N + H]` with `n ∉ E`. -/
theorem exists_good_in_short_interval (E : Set ℕ) (N H : ℕ)
    (hlt : shortIntCount E N H < H) :
    ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ n ∉ E := by
  obtain ⟨n, hn, hnot⟩ := exists_not_mem_shortInt_of_lt_card E (shortIntFinset N H)
    (by simpa [shortIntCount, shortIntFinset_card] using hlt)
  exact ⟨n, (Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2, hnot⟩

/-- If `1 ≤ H` and `shortIntDensity E N H < 1`, there exists `n ∈ (N, N + H]` with `n ∉ E`. -/
theorem exists_good_of_shortIntDensity_lt_one (E : Set ℕ) {N H : ℕ}
    (hH : 1 ≤ H) (hlt : shortIntDensity E N H < 1) :
    ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ n ∉ E := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hlt_r : (shortIntCount E N H : ℝ) < (H : ℝ) := by
    unfold shortIntDensity at hlt
    rwa [div_lt_one hH_pos] at hlt
  exact exists_good_in_short_interval E N H (by exact_mod_cast hlt_r)

/-- If `natCount E (N + H) < H`, there exists `n ∈ (N, N + H]` with `n ∉ E`. -/
theorem exists_good_of_natCount_lt (E : Set ℕ) (N H : ℕ)
    (hlt : natCount E (N + H) < H) :
    ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ n ∉ E :=
  exists_good_in_short_interval E N H (lt_of_le_of_lt (shortIntCount_le_natCount E N H) hlt)

/-- If `(N + H) * natDensity E (N + H) < H`, there exists `n ∈ (N, N + H]` with `n ∉ E`. -/
theorem exists_good_of_natDensity_mul_lt (E : Set ℕ) (N H : ℕ)
    (hlt : ((N + H : ℕ) : ℝ) * natDensity E (N + H) < (H : ℝ)) :
    ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ n ∉ E := by
  by_cases hNH : N + H = 0
  · have hN0 : N = 0 := by omega
    have hH0 : H = 0 := by omega
    subst hN0; subst hH0; simp [natDensity] at hlt
  · have hNH_pos : (0 : ℝ) < ((N + H : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hNH
    have hmul : ((N + H : ℕ) : ℝ) * natDensity E (N + H) = (natCount E (N + H) : ℝ) := by
      unfold natDensity; field_simp [hNH_pos.ne']
    rw [hmul] at hlt
    exact exists_good_of_natCount_lt E N H (by exact_mod_cast hlt)

/-- Contrapositive gap statement: a contiguous run of `H` exceptions in `(N, N + H]` forces
`H ≤ shortIntCount E N H` and `H ≤ natCount E (N + H)`. -/
theorem no_exception_run_of_length (E : Set ℕ) (N H : ℕ)
    (hrun : ∀ n ∈ Finset.Ioc N (N + H), n ∈ E) :
    H ≤ shortIntCount E N H ∧ H ≤ natCount E (N + H) := by
  have heq : shortIntCount E N H = H := by
    unfold shortIntCount shortIntFinset
    rw [Finset.filter_eq_self.mpr hrun, Nat.card_Ioc]; omega
  exact ⟨heq.ge, le_trans heq.symm.le (shortIntCount_le_natCount E N H)⟩

/-- If `apShortIntCount E q a N H < apShortIntSize q a N H`, there exists `n ∈ (N, N + H]`
with `n % q = a % q` and `n ∉ E`. -/
theorem exists_good_in_ap_short_interval (E : Set ℕ) (q a N H : ℕ)
    (hlt : apShortIntCount E q a N H < apShortIntSize q a N H) :
    ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ n % q = a % q ∧ n ∉ E := by
  obtain ⟨n, hn, hnot⟩ := exists_not_mem_shortInt_of_lt_card E (apShortIntFinset q a N H)
    (by simpa [apShortIntCount, apShortIntSize] using hlt)
  rw [apShortIntFinset, Finset.mem_filter, shortIntFinset, Finset.mem_Ioc] at hn
  exact ⟨n, hn.1.1, hn.1.2, hn.2, hnot⟩

/-- If `1 ≤ q ≤ H` and `natCount E (N + H) < H / q`, there exists `n ∈ (N, N + H]`
with `n % q = a % q` and `n ∉ E`. -/
theorem exists_good_in_ap_of_natCount_lt (E : Set ℕ) {q a N H : ℕ}
    (hq : 1 ≤ q) (hlt : natCount E (N + H) < H / q) :
    ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ n % q = a % q ∧ n ∉ E :=
  exists_good_in_ap_short_interval E q a N H
    (lt_of_le_of_lt (apShortIntCount_le_natCount E q a N H)
      (lt_of_lt_of_le hlt (apShortInt_bounds_and_transfer E hq).1.1))

end PostTaoBridge.OddCQuantShortIntervalAndArithProgBase

/- APAF Bioinformatics | OddCQuantShortIntervalAndArithProgBase.lean | Approved | 2026-12-27 -/
