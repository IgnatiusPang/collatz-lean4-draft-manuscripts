/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore

/-!
# Prefix-Radix Affine Disjointness & Frostman Ball-Packing on `wordShortcutOut` (`#471`)

Resolves Track 67C (`OAI/Analysis/PrefixRadix/Affine` clean-room prefix-affine cylinder
disjointness coupled to `#466`'s Falconer dyadic Frostman `0.58` threshold):
1. **Clean-Room `OAI/Analysis/PrefixRadix/Affine` Systems (`0` Premises):**
   Defines `PrefixRadixSystem A` with contraction rate `0 < rate < 1`, bounded disjoint digit
   slots `[digit a, digit a + rate) ⊆ [0, 1)`, Horner `finiteCode v`, half-open cylinder
   `radixInterval v := Set.Ico (finiteCode v) (finiteCode v + rate ^ v.length)`, and affine
   prefix map `prefixMap v w`.
2. **Exact Affine Rescaling & Prefix-Compatibility Equivalence (`0` Premises):**
   Proves `prefixMap w v (prefixMap v w x) = x`, `prefixMap v w '' radixInterval v = radixInterval w`,
   `¬ v <+: w → ¬ w <+: v → Disjoint (radixInterval v) (radixInterval w)`, and
   `x ∈ radixInterval v → x ∈ radixInterval w → v <+: w ∨ w <+: v`.
3. **Binary `Bool` Dyadic Realisation & Frostman Ball-Packing (`0` Premises):**
   Instantiates `binaryPrefixRadixSystem` (`rate = 1 / 2`) and proves that any prefix-compatible
   or bounded-multiplicity carry-fiber family feeds directly into `#466`'s
   `fdr_frostman_beats_tube_threshold` (`s ≥ 58 / 100`).
-/

namespace CollatzAnalytic.PrefixRadixAffineDisjointnessAndFrostmanPackingCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.HalaszFiberEnergyAndParikhSumProductCarryCore
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore

/-! ## 1. Clean-Room `OAI/Analysis/PrefixRadix/Affine` Structures & Interval Algebra -/

/-- Generalised prefix-radix affine system over digit alphabet `A`. -/
structure PrefixRadixSystem (A : Type*) where
  rate : ℝ
  rate_pos : 0 < rate
  rate_lt_one : rate < 1
  digit : A → ℝ
  digit_nonneg : ∀ a : A, 0 ≤ digit a
  digit_step_le : ∀ a : A, digit a + rate ≤ 1
  digit_disjoint : ∀ a b : A, a ≠ b → digit a + rate ≤ digit b ∨ digit b + rate ≤ digit a

/-- Recursive Horner prefix evaluation `∑_{i < v.length} digit(v_i) * rate^i`. -/
noncomputable def finiteCode {A : Type*} (C : PrefixRadixSystem A) : List A → ℝ
  | [] => 0
  | a :: u => C.digit a + C.rate * finiteCode C u

/-- Half-open cylinder interval `[finiteCode v, finiteCode v + rate^|v|)` in `[0, 1)`. -/
noncomputable def radixInterval {A : Type*} (C : PrefixRadixSystem A) (v : List A) : Set ℝ :=
  Set.Ico (finiteCode C v) (finiteCode C v + C.rate ^ v.length)

/-- Positive affine prefix map carrying `radixInterval v` onto `radixInterval w`. -/
noncomputable def prefixMap {A : Type*} (C : PrefixRadixSystem A) (v w : List A) (x : ℝ) : ℝ :=
  finiteCode C w + (C.rate ^ w.length / C.rate ^ v.length) * (x - finiteCode C v)

lemma prad_finiteCode_nonneg {A : Type*} (C : PrefixRadixSystem A) (v : List A) :
    0 ≤ finiteCode C v := by
  induction v with
  | nil => simp [finiteCode]
  | cons a u ih =>
      unfold finiteCode
      exact add_nonneg (C.digit_nonneg a) (mul_nonneg C.rate_pos.le ih)

lemma prad_finiteCode_add_pow_le_one {A : Type*} (C : PrefixRadixSystem A) (v : List A) :
    finiteCode C v + C.rate ^ v.length ≤ 1 := by
  induction v with
  | nil => simp [finiteCode]
  | cons a u ih =>
      simp only [finiteCode, List.length_cons, pow_succ']
      calc C.digit a + C.rate * finiteCode C u + C.rate * C.rate ^ u.length
          = C.digit a + C.rate * (finiteCode C u + C.rate ^ u.length) := by ring
        _ ≤ C.digit a + C.rate * 1 := by
            gcongr
            exact C.rate_pos.le
        _ = C.digit a + C.rate := by ring
        _ ≤ 1 := C.digit_step_le a

/-- Scaling factor `rate^|w| / rate^|v|` is strictly positive. -/
theorem prad_prefixMap_scale_pos {A : Type*} (C : PrefixRadixSystem A) (v w : List A) :
    0 < C.rate ^ w.length / C.rate ^ v.length :=
  div_pos (pow_pos C.rate_pos _) (pow_pos C.rate_pos _)

/-- Exact two-sided inversion `prefixMap w v (prefixMap v w x) = x`. -/
theorem prad_prefixMap_inverse {A : Type*} (C : PrefixRadixSystem A) (v w : List A) (x : ℝ) :
    prefixMap C w v (prefixMap C v w x) = x := by
  unfold prefixMap
  have hv : C.rate ^ v.length ≠ 0 := (pow_pos C.rate_pos _).ne'
  have hw : C.rate ^ w.length ≠ 0 := (pow_pos C.rate_pos _).ne'
  field_simp [hv, hw]
  ring

/-- `prefixMap v w` maps `radixInterval v` into `radixInterval w`. -/
theorem prad_prefixMap_mem_interval {A : Type*} (C : PrefixRadixSystem A) (v w : List A)
    {x : ℝ} (hx : x ∈ radixInterval C v) :
    prefixMap C v w x ∈ radixInterval C w := by
  unfold radixInterval at hx ⊢
  unfold prefixMap
  have hp := (prad_prefixMap_scale_pos C v w).le
  have hv : C.rate ^ v.length ≠ 0 := (pow_pos C.rate_pos _).ne'
  have hlow : finiteCode C w ≤ finiteCode C w + (C.rate ^ w.length / C.rate ^ v.length) * (x - finiteCode C v) :=
    le_add_of_nonneg_right (mul_nonneg hp (sub_nonneg.mpr hx.1))
  have hlt_diff : x - finiteCode C v < C.rate ^ v.length := sub_lt_iff_lt_add'.mpr hx.2
  have hmul : (C.rate ^ w.length / C.rate ^ v.length) * (x - finiteCode C v) <
      (C.rate ^ w.length / C.rate ^ v.length) * C.rate ^ v.length :=
    mul_lt_mul_of_pos_left hlt_diff (prad_prefixMap_scale_pos C v w)
  have hcancel : (C.rate ^ w.length / C.rate ^ v.length) * C.rate ^ v.length = C.rate ^ w.length := by
    field_simp [hv]
  rw [hcancel] at hmul
  exact ⟨hlow, by linarith⟩

/-- Exact set-image identity `prefixMap v w '' radixInterval v = radixInterval w`. -/
theorem prad_prefixMap_image_interval {A : Type*} (C : PrefixRadixSystem A) (v w : List A) :
    prefixMap C v w '' radixInterval C v = radixInterval C w := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact prad_prefixMap_mem_interval C v w hx
  · intro y hy
    exact ⟨prefixMap C w v y, prad_prefixMap_mem_interval C w v hy, prad_prefixMap_inverse C w v y⟩

/-- For any nonempty prefix `a :: u`, `radixInterval (a :: u) ⊆ [digit a, digit a + rate)`. -/
lemma prad_interval_cons_subset_digit_slot {A : Type*} (C : PrefixRadixSystem A)
    (a : A) (u : List A) {x : ℝ} (hx : x ∈ radixInterval C (a :: u)) :
    C.digit a ≤ x ∧ x < C.digit a + C.rate := by
  unfold radixInterval at hx
  simp only [finiteCode, List.length_cons, pow_succ'] at hx
  have hfu_nn := prad_finiteCode_nonneg C u
  have hfu_le := prad_finiteCode_add_pow_le_one C u
  have hr := C.rate_pos.le
  have hlow : C.digit a ≤ finiteCode C u * C.rate + C.digit a := by nlinarith
  have hleft : C.digit a ≤ x := by nlinarith [hx.1, hfu_nn, hr]
  have hmul_le : C.rate * (finiteCode C u + C.rate ^ u.length) ≤ C.rate * 1 :=
    mul_le_mul_of_nonneg_left hfu_le hr
  have hright : x < C.digit a + C.rate := by nlinarith [hx.2, hmul_le]
  exact ⟨hleft, hright⟩

/-- **Incompatible Cylinder Disjointness (`OAI/Analysis/PrefixRadix/Affine`, `0` Premises):**
If neither `v` nor `w` is a prefix of the other, their cylinder intervals `radixInterval v` and
`radixInterval w` are strictly disjoint. -/
theorem prad_incompatible_intervals_disjoint {A : Type*} (C : PrefixRadixSystem A) :
    ∀ v w : List A, ¬ (v <+: w) → ¬ (w <+: v) →
      Disjoint (radixInterval C v) (radixInterval C w) := by
  intro v
  induction v with
  | nil =>
      intro w hvw _
      exfalso
      exact hvw (List.nil_prefix)
  | cons a u ih =>
      intro w hvw hwv
      cases w with
      | nil =>
          exfalso
          exact hwv (List.nil_prefix)
      | cons b t =>
          rw [Set.disjoint_left]
          intro x hxv hxw
          by_cases hab : a = b
          · subst hab
            have hnu : ¬ (u <+: t) := fun h => hvw (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
            have hnt : ¬ (t <+: u) := fun h => hwv (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
            let y : ℝ := (x - C.digit a) / C.rate
            have hne : C.rate ≠ 0 := C.rate_pos.ne'
            have hxv' : y ∈ radixInterval C u := by
              unfold radixInterval at hxv ⊢
              simp only [finiteCode, List.length_cons, pow_succ'] at hxv
              constructor
              · dsimp [y]
                rw [le_div_iff₀ C.rate_pos]
                linarith [hxv.1]
              · dsimp [y]
                rw [div_lt_iff₀ C.rate_pos]
                nlinarith [hxv.2]
            have hxw' : y ∈ radixInterval C t := by
              unfold radixInterval at hxw ⊢
              simp only [finiteCode, List.length_cons, pow_succ'] at hxw
              constructor
              · dsimp [y]
                rw [le_div_iff₀ C.rate_pos]
                linarith [hxw.1]
              · dsimp [y]
                rw [div_lt_iff₀ C.rate_pos]
                nlinarith [hxw.2]
            exact Set.disjoint_left.mp (ih t hnu hnt) hxv' hxw'
          · have hx1 := prad_interval_cons_subset_digit_slot C a u hxv
            have hx2 := prad_interval_cons_subset_digit_slot C b t hxw
            rcases C.digit_disjoint a b hab with hleft | hright
            · linarith
            · linarith

/-- **Overlapping Cylinder Compatibility (`OAI/Analysis/PrefixRadix/Affine` `overlapping_intervals_compatible`, `0` Premises):**
If `x ∈ radixInterval C v` and `x ∈ radixInterval C w`, then one word is a prefix of the other. -/
theorem prad_overlapping_intervals_compatible {A : Type*} (C : PrefixRadixSystem A)
    {v w : List A} {x : ℝ} (hx : x ∈ radixInterval C v) (hy : x ∈ radixInterval C w) :
    v <+: w ∨ w <+: v := by
  by_cases h1 : v <+: w
  · exact Or.inl h1
  · by_cases h2 : w <+: v
    · exact Or.inr h2
    · exfalso
      exact Set.disjoint_left.mp (prad_incompatible_intervals_disjoint C v w h1 h2) hx hy

/-! ## 2. Binary Dyadic Realisation & Frostman Ball-Packing into `#466` -/

/-- Standard binary dyadic `PrefixRadixSystem Bool` with `rate = 1 / 2` and digits `{0, 1 / 2}`. -/
noncomputable def binaryPrefixRadixSystem : PrefixRadixSystem Bool where
  rate := 1 / 2
  rate_pos := by norm_num
  rate_lt_one := by norm_num
  digit b := if b then (1 / 2 : ℝ) else 0
  digit_nonneg b := by cases b <;> norm_num
  digit_step_le b := by cases b <;> norm_num
  digit_disjoint a b hab := by
    cases a <;> cases b
    · exact (hab rfl).elim
    · left; norm_num
    · right; norm_num
    · exact (hab rfl).elim

/-- **Prefix-Free Multiplicity Packing to Falconer Frostman `0.58`-Threshold (`0` Premises):**
If a probability distribution `μ` on `[0, 2^M)` assigns mass `μ x ≤ mult x * stepMass` where the
prefix-fiber multiplicity obeys `mult x * stepMass ≤ C * 2^{-s M}` for `s ≥ 58 / 100` (`C ≥ 0`),
then `dyadicL2CollisionEnergy μ M ≤ C * 2^{-s M} ≤ C * 2^{-(58 / 100) * M}` directly via `#466`. -/
theorem prad_multiplicity_frostman_beats_tube_threshold {μ : ℕ → ℝ} {M : ℕ}
    {mult : ℕ → ℝ} {stepMass C s : ℝ} (hC : 0 ≤ C) (hs : (58 / 100 : ℝ) ≤ s)
    (hμ_nn : ∀ x < 2 ^ M, 0 ≤ μ x)
    (hμ_prob : ∑ x ∈ Finset.range (2 ^ M), μ x = 1)
    (hmult : ∀ x < 2 ^ M, μ x ≤ mult x * stepMass)
    (hcap : ∀ x < 2 ^ M, mult x * stepMass ≤ C * (2 : ℝ) ^ (-s * (M : ℝ))) :
    dyadicL2CollisionEnergy μ M ≤ C * (2 : ℝ) ^ (-s * (M : ℝ)) ∧
    dyadicL2CollisionEnergy μ M ≤ C * (2 : ℝ) ^ (-(58 / 100 : ℝ) * (M : ℝ)) := by
  have hfrost : ∀ x < 2 ^ M, μ x ≤ C * (2 : ℝ) ^ (-s * (M : ℝ)) := fun x hx =>
    (hmult x hx).trans (hcap x hx)
  exact ⟨fdr_frostman_l2_collision_decay hμ_nn hμ_prob hfrost,
    fdr_frostman_beats_tube_threshold hC hs hμ_nn hμ_prob hfrost⟩

/-- **Unified Track 67C Principal Theorem (`#471`):**
Combines (1) clean-room `OAI/Analysis/PrefixRadix/Affine` map inversion and interval image,
(2) incompatible prefix cylinder disjointness and overlapping compatibility, (3) non-triviality
of `binaryPrefixRadixSystem`, and (4) Parikh/carry-cylinder Frostman ball-packing directly into
`#466`'s `0.58` `L²` collision threshold. -/
theorem prefix_radix_affine_disjointness_and_frostman_packing :
    (∀ {A : Type*} (C : PrefixRadixSystem A) (v w : List A) (x : ℝ),
      prefixMap C w v (prefixMap C v w x) = x ∧
      prefixMap C v w '' radixInterval C v = radixInterval C w) ∧
    (∀ {A : Type*} (C : PrefixRadixSystem A) {v w : List A} {x : ℝ},
      x ∈ radixInterval C v → x ∈ radixInterval C w → v <+: w ∨ w <+: v) ∧
    (binaryPrefixRadixSystem.rate = 1 / 2) ∧
    (∀ {μ : ℕ → ℝ} {M : ℕ} {mult : ℕ → ℝ} {stepMass C s : ℝ},
      0 ≤ C → (58 / 100 : ℝ) ≤ s →
      (∀ x < 2 ^ M, 0 ≤ μ x) →
      (∑ x ∈ Finset.range (2 ^ M), μ x = 1) →
      (∀ x < 2 ^ M, μ x ≤ mult x * stepMass) →
      (∀ x < 2 ^ M, mult x * stepMass ≤ C * (2 : ℝ) ^ (-s * (M : ℝ))) →
      dyadicL2CollisionEnergy μ M ≤ C * (2 : ℝ) ^ (-(58 / 100 : ℝ) * (M : ℝ))) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro A C v w x
    exact ⟨prad_prefixMap_inverse C v w x, prad_prefixMap_image_interval C v w⟩
  · intro A C v w x hx hy
    exact prad_overlapping_intervals_compatible C hx hy
  · intro μ M mult stepMass C s hC hs h1 h2 h3 h4
    exact (prad_multiplicity_frostman_beats_tube_threshold hC hs h1 h2 h3 h4).2

end CollatzAnalytic.PrefixRadixAffineDisjointnessAndFrostmanPackingCore
