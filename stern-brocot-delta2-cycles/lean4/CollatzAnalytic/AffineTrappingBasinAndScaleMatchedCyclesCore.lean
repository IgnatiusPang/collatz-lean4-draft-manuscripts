/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
import CollatzAnalytic.AutonomousShortcutCycleSyracuseCore
import CollatzAnalytic.Kappa9CycleAndValleyUpgrades
import CollatzAnalytic.Tier3AFrontierProblem
import CollatzAnalytic.AboveValleyFiberAmplificationCore

/-!
# Affine `3x + c` Trapping-Basin vs Scale-Matched Cycle Dichotomy (`Track 34C` / `H-C1*`, `DE-0101`)

Formalises the structural `T1` / `DE-0101` dichotomy splitting primitive cycles of the odd
affine Syracuse map `x ↦ (3x + c) / 2^(v₂(3x + c))` (`c` odd, `3 ∤ c`) into the sub-`c`
trapping basin (`∃ t, x_t ≤ c`) and the scale-matched regime (`∀ t, c < x_t`):

1. **`affine_syracuse_trapping_basin_and_product_drift_dichotomy`:**
   - Trapping-basin step bound `x ≤ c → 2^a * y = 3 * x + c → y ≤ 2 * c`.
   - Exact cycle product identity `2^P * ∏ x_t = ∏ (3 * x_t + c)`.
   - Scale-matched drift clamp (`∀ t, c < x_t → m < P ∧ P < 2 * m ∧ 2^P * x_min^m ≤ (3 * x_min + c)^m`)
     and its contrapositive forcing `2 * m ≤ P → ∃ t, x_t ≤ c`.
2. **`foil_trapping_basin_high_halving_witness_and_c_one_scale_matched`:**
   - Certified multi-step primitive trapping-basin witness for `c = 19` (`[5, 17, 35, 31, 7]`,
     `m = 5`, `P = 11 ≥ 2 * m`, `x_min = 5 ≤ 19`).
   - Exact contrast at `c = 1`: every non-trivial periodic `iterShortcut` orbit avoids `1` and
     reduces to a minimal Syracuse cycle satisfying `∀ t, 1 < x_t`, `m < P`, `P < 2 * m`, and
     `2 ^ P * 7 ^ m ≤ 22 ^ m`.
3. **`scale_matched_cycle_length_law_reduces_tier3a_to_explicit_cutoff`:**
   Defines `IsPrimitiveAffineSyracuseCycle` and `ScaleMatchedCycleLengthLaw A B`, and proves
   using unconditional `κ = 9` (`shortcut_cycle_kappa9_unconditional_min_cap`) that
   `ScaleMatchedCycleLengthLaw A B` reduces `Tier3A_NoNontrivialPositiveCycles` to a finite
   `(P, x_min)` box (and unconditionally when `A + B < 2`).
-/

namespace CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AutonomousShortcutCycleSyracuseCore
open CollatzAnalytic.Kappa9CycleAndValleyUpgrades
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
open CollatzAnalytic.AboveValleyFiberAmplificationCore

/-! ## 1. Trapping-Basin Cap, Cycle Product Identity, & Scale-Matched Drift Dichotomy -/

private lemma nextFin_bijective {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (fun t : Fin m => (⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m)) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro t₁ t₂ heq
  have hv := congrArg Fin.val heq
  dsimp only at hv
  apply Fin.ext
  have h1 := t₁.2
  have h2 := t₂.2
  by_cases hm1 : t₁.1 + 1 = m <;> by_cases hm2 : t₂.1 + 1 = m
  · omega
  · have ha : (t₁.1 + 1) % m = 0 := by rw [hm1, Nat.mod_self]
    have hb : (t₂.1 + 1) % m = t₂.1 + 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · have ha : (t₁.1 + 1) % m = t₁.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hb : (t₂.1 + 1) % m = 0 := by rw [hm2, Nat.mod_self]
    omega
  · have ha : (t₁.1 + 1) % m = t₁.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hb : (t₂.1 + 1) % m = t₂.1 + 1 := Nat.mod_eq_of_lt (by omega)
    omega

private lemma finset_prod_lt_prod_nat {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f g : α → ℕ) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_lt := hlt a (Finset.mem_insert_self a s)
    by_cases hse : s.Nonempty
    · have hs_lt := ih hse (fun i hi => hlt i (Finset.mem_insert_of_mem hi))
      calc f a * ∏ i ∈ s, f i ≤ g a * ∏ i ∈ s, f i := Nat.mul_le_mul_right _ ha_lt.le
        _ < g a * ∏ i ∈ s, g i :=
          Nat.mul_lt_mul_of_pos_left hs_lt (lt_of_le_of_lt (Nat.zero_le _) ha_lt)
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      simpa using ha_lt

/-- **Affine `3x + c` Trapping-Basin vs Scale-Matched Drift Dichotomy:**
Formalises the sub-`c` `y ≤ 2 * c` trapping-basin step cap, exact cycle product identity,
scale-matched bounds `m < P < 2 * m` and `2^P * x_min^m ≤ (3 * x_min + c)^m`, and the
contrapositive `2 * m ≤ P → ∃ t, x_t ≤ c`. -/
theorem affine_syracuse_trapping_basin_and_product_drift_dichotomy :
    (∀ {c x y a : ℕ}, 1 ≤ c → x ≤ c → 1 ≤ a → 2 ^ a * y = 3 * x + c → y ≤ 2 * c) ∧
    (∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ),
      1 ≤ c → (∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t) →
      (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
      let P := ∑ t : Fin m, a t
      (2 ^ P * ∏ t : Fin m, x t = ∏ t : Fin m, (3 * x t + c)) ∧
      ((∀ t : Fin m, c < x t) →
        3 ^ m < 2 ^ P ∧ 2 ^ P < 4 ^ m ∧ m < P ∧ P < 2 * m ∧
        ∀ x_min : ℕ, (∀ t : Fin m, x_min ≤ x t) → 2 ^ P * x_min ^ m ≤ (3 * x_min + c) ^ m) ∧
      (2 * m ≤ P → ∃ t : Fin m, x t ≤ c)) := by
  refine ⟨?_, ?_⟩
  · intro c x y a hc hxc ha hstep
    have h2a : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
    have h2y : 2 * y ≤ 2 ^ a * y := Nat.mul_le_mul_right y h2a
    omega
  · intro c m hm x a hc hpos hstep
    let P := ∑ t : Fin m, a t
    have hbij := nextFin_bijective hm
    have hprod_x :
        ∏ t : Fin m, x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = ∏ t : Fin m, x t :=
      Fintype.prod_bijective _ hbij _ _ (fun _ => rfl)
    have hprod_eq : 2 ^ P * ∏ t : Fin m, x t = ∏ t : Fin m, (3 * x t + c) := by
      calc 2 ^ P * ∏ t : Fin m, x t
          = (∏ t : Fin m, 2 ^ a t) * ∏ t : Fin m, x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
              rw [hprod_x, Finset.prod_pow_eq_pow_sum]
        _ = ∏ t : Fin m, (2 ^ a t * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
              rw [Finset.prod_mul_distrib]
        _ = ∏ t : Fin m, (3 * x t + c) := Finset.prod_congr rfl fun t _ => hstep t
    have hprod_pos : 0 < ∏ t : Fin m, x t :=
      Finset.prod_pos fun t _ => (hpos t).1
    have hscale : (∀ t : Fin m, c < x t) →
        3 ^ m < 2 ^ P ∧ 2 ^ P < 4 ^ m ∧ m < P ∧ P < 2 * m ∧
        ∀ x_min : ℕ, (∀ t : Fin m, x_min ≤ x t) → 2 ^ P * x_min ^ m ≤ (3 * x_min + c) ^ m := by
      intro hgt
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      have h3 : 3 ^ m * ∏ t : Fin m, x t < ∏ t : Fin m, (3 * x t + c) := by
        calc 3 ^ m * ∏ t : Fin m, x t
            = (∏ _t : Fin m, 3) * ∏ t : Fin m, x t := by simp
          _ = ∏ t : Fin m, (3 * x t) := by rw [Finset.prod_mul_distrib]
          _ < ∏ t : Fin m, (3 * x t + c) :=
              finset_prod_lt_prod_nat Finset.univ hne _ _ (fun t _ => by omega)
      have h4 : ∏ t : Fin m, (3 * x t + c) < 4 ^ m * ∏ t : Fin m, x t := by
        calc ∏ t : Fin m, (3 * x t + c)
            < ∏ t : Fin m, (4 * x t) :=
              finset_prod_lt_prod_nat Finset.univ hne _ _ (fun t _ => by have := hgt t; omega)
          _ = (∏ _t : Fin m, 4) * ∏ t : Fin m, x t := by rw [Finset.prod_mul_distrib]
          _ = 4 ^ m * ∏ t : Fin m, x t := by simp
      rw [← hprod_eq] at h3 h4
      have h3m : 3 ^ m < 2 ^ P := Nat.lt_of_mul_lt_mul_right h3
      have h4m : 2 ^ P < 4 ^ m := Nat.lt_of_mul_lt_mul_right h4
      have hm_lt_P : m < P := by
        have h23 : 2 ^ m < 3 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_trans h23 h3m)
      have hP_lt_2m : P < 2 * m := by
        have h4eq : 4 ^ m = 2 ^ (2 * m) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        rw [h4eq] at h4m
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4m
      refine ⟨h3m, h4m, hm_lt_P, hP_lt_2m, fun x_min hxmin => ?_⟩
      have hterm : ∀ t : Fin m, x_min * (3 * x t + c) ≤ x t * (3 * x_min + c) := fun t => by
        have h1 := hxmin t
        nlinarith
      have hprod_le :
          ∏ t : Fin m, (x_min * (3 * x t + c)) ≤ ∏ t : Fin m, (x t * (3 * x_min + c)) :=
        Finset.prod_le_prod fun t _ => hterm t
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_fin, ← hprod_eq] at hprod_le
      have hre : x_min ^ m * (2 ^ P * ∏ t : Fin m, x t) = (2 ^ P * x_min ^ m) * ∏ t : Fin m, x t := by
        ring
      have hre2 : (∏ t : Fin m, x t) * (3 * x_min + c) ^ m = (3 * x_min + c) ^ m * ∏ t : Fin m, x t := by
        ring
      rw [hre, hre2] at hprod_le
      exact Nat.le_of_mul_le_mul_right hprod_le hprod_pos
    have htrap : 2 * m ≤ P → ∃ t : Fin m, x t ≤ c := by
      intro h2m
      by_contra hnone
      push Not at hnone
      have hlt := (hscale hnone).2.2.2.1
      omega
    exact ⟨hprod_eq, hscale, htrap⟩

/-! ## 2. Multi-Step Trapping-Basin Witness (`c = 19`) vs `c = 1` Scale-Matched Contrast -/

private lemma periodic_avoids_one_of_ne_one_two {x₀ S : ℕ} (hS : 1 ≤ S)
    (hcyc : iterShortcut S x₀ = x₀) (hne1 : x₀ ≠ 1) (hne2 : x₀ ≠ 2) :
    ∀ t : ℕ, iterShortcut t x₀ ≠ 1 := by
  intro t ht
  let q := t / S + 1
  have hle : t ≤ q * S := by
    have := Nat.div_add_mod t S
    have := Nat.mod_lt t (by omega : 0 < S)
    dsimp [q]
    nlinarith
  have hq : iterShortcut (q * S) x₀ = x₀ := by
    have hmul : ∀ k : ℕ, iterShortcut (k * S) x₀ = x₀ := by
      intro k
      induction k with
      | zero => simp [iterShortcut]
      | succ k ih => rw [Nat.succ_mul, iterShortcut_add, ih, hcyc]
    exact hmul q
  have hx0_1 : iterShortcut (q * S - t) 1 = x₀ := by
    rw [← ht, ← iterShortcut_add, show t + (q * S - t) = q * S by omega, hq]
  rcases iterShortcut_one_mem (q * S - t) with h1 | h2
  · exact hne1 (hx0_1.symm.trans h1)
  · exact hne2 (hx0_1.symm.trans h2)

/-- **Trapping-Basin High-Halving Witness (`c = 19`) vs `c = 1` Scale-Matched Contrast:**
`c = 19` admits a primitive `5`-step trapping-basin cycle (`[5, 17, 35, 31, 7]`) with `P = 11 ≥ 2 * m`,
whereas every non-trivial periodic `iterShortcut` orbit of `3x + 1` avoids `1` and extracts a
minimal Syracuse cycle satisfying `∀ t, 1 < x t`, `m < P < 2 * m`, and `2 ^ P * 7 ^ m ≤ 22 ^ m`. -/
theorem foil_trapping_basin_high_halving_witness_and_c_one_scale_matched :
    (let x : Fin 5 → ℕ := ![5, 17, 35, 31, 7]
     let a : Fin 5 → ℕ := ![1, 1, 2, 4, 3]
     2 * 5 ≤ (∑ t : Fin 5, a t) ∧ x ⟨0, by decide⟩ ≤ 19 ∧
       (∀ t : Fin 5, Nat.Coprime (x t) 19 ∧ x t % 2 = 1 ∧ x t % 3 ≠ 0 ∧
         2 ^ (a t) * x ⟨(t.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ = 3 * x t + 19)) ∧
    (∀ {x₀ S : ℕ}, 1 ≤ x₀ → 1 ≤ S → iterShortcut S x₀ = x₀ → x₀ ≠ 1 → x₀ ≠ 2 →
      ∃ (x_min P m : ℕ) (_hm : 2 ≤ m) (x a : Fin m → ℕ),
        7 ≤ x_min ∧ m < P ∧ P < 2 * m ∧ P ≤ S ∧
        Function.Injective x ∧ (∑ t : Fin m, a t) = P ∧
        (∀ t : Fin m, 1 < x t ∧ x_min ≤ x t ∧ x t % 2 = 1 ∧ x t % 3 ≠ 0) ∧
        (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) ∧
        2 ^ P * 7 ^ m ≤ 22 ^ m) := by
  constructor
  · dsimp only
    refine ⟨by decide, by decide, fun t => ?_⟩
    fin_cases t <;> decide
  · intro x₀ S hx0 hS hcyc hne1 hne2
    have hno1 := periodic_avoids_one_of_ne_one_two hS hcyc hne1 hne2
    rcases minimal_shortcut_cycle_syracuse_extraction hx0 hS hcyc hno1 with
      ⟨x_min, P, m, hm2, x, a, hx7, hmP, hPS, hInj, ha_sum, hx_props, hstep⟩
    have hgt1 : ∀ t : Fin m, 1 < x t := fun t => by
      have := (hx_props t).2.2
      omega
    have hpos : ∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t := fun t => by
      have hxt := (hx_props t).2.2
      have hst := hstep t
      have ha_pos : 1 ≤ a t := by
        by_contra ha0
        have haz : a t = 0 := by omega
        rw [haz, pow_zero, one_mul] at hst
        have hxnext_ge : x_min ≤ x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
          (hx_props ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).2.2
        have hxodd := (hx_props t).1
        have hnxodd := (hx_props ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).1
        omega
      exact ⟨by omega, ha_pos⟩
    have hdic := (affine_syracuse_trapping_basin_and_product_drift_dichotomy.2 (by omega : 1 ≤ m)
      x a le_rfl hpos hstep).2.1 hgt1
    rw [ha_sum] at hdic
    have h7_le : ∀ t : Fin m, 7 ≤ x t := fun t => le_trans hx7 (hx_props t).2.2
    have h7_bound : 2 ^ P * 7 ^ m ≤ 22 ^ m := by
      have h := hdic.2.2.2.2 7 h7_le
      simpa using h
    refine ⟨x_min, P, m, hm2, x, a, hx7, hmP, hdic.2.2.2.1, hPS, hInj, ha_sum,
      fun t => ⟨hgt1 t, (hx_props t).2.2, (hx_props t).1, (hx_props t).2.1⟩, hstep, h7_bound⟩

/-! ## 3. Scale-Matched Cycle-Length Law (`H-C1*`) & Reduction of `Tier3A` -/

/-- Primitive cycle of the odd affine Syracuse map `x ↦ (3x + c) / 2^(v₂(3x + c))`. -/
def IsPrimitiveAffineSyracuseCycle (c m : ℕ) (x a : Fin m → ℕ) : Prop :=
  1 ≤ c ∧ c % 2 = 1 ∧ c % 3 ≠ 0 ∧ 1 ≤ m ∧ Function.Injective x ∧
  (∀ t : Fin m, 1 ≤ a t ∧ x t % 2 = 1 ∧ x t % 3 ≠ 0 ∧ Nat.Coprime (x t) c) ∧
  (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ t.pos⟩ = 3 * x t + c)

/-- Uniform scale-matched cycle-length hypothesis (`H-C1*`, restricted strictly outside `x ≤ c`). -/
def ScaleMatchedCycleLengthLaw (A B : ℝ) : Prop :=
  ∀ (c m : ℕ) (x a : Fin m → ℕ),
    IsPrimitiveAffineSyracuseCycle c m x a →
    (∀ t : Fin m, c < x t) →
    (m : ℝ) ≤ A * Real.logb 2 ((c : ℝ) + 1) + B

private lemma iterShortcut_syracuse_step {y z a : ℕ} (hy : y % 2 = 1) (ha : 1 ≤ a)
    (hstep : 2 ^ a * z = 3 * y + 1) : iterShortcut a y = z := by
  have ha_eq : 1 + (a - 1) = a := by omega
  have h1 : shortcutStep y = 2 ^ (a - 1) * z := by
    unfold shortcutStep
    have hne : y % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hpow : 2 ^ a * z = 2 * (2 ^ (a - 1) * z) := by
      rw [← mul_assoc, ← pow_succ', show a - 1 + 1 = a by omega]
    omega
  rw [← ha_eq, iterShortcut_add, show iterShortcut 1 y = shortcutStep y from rfl, h1]
  simpa using iterShortcut_two_pow_mul (a - 1) (a - 1) le_rfl

private lemma iterShortcut_syracuse_intermediate_ge {y z a min_x : ℕ}
    (hy : y % 2 = 1) (ha : 1 ≤ a) (hstep : 2 ^ a * z = 3 * y + 1)
    (hy_min : min_x ≤ y) (hz_min : min_x ≤ z) :
    ∀ r < a, min_x ≤ iterShortcut r y
  | 0, _ => by simpa [iterShortcut] using hy_min
  | r + 1, hr => by
    have h1 : shortcutStep y = 2 ^ (a - 1) * z := by
      unfold shortcutStep
      have hne : y % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have hpow : 2 ^ a * z = 2 * (2 ^ (a - 1) * z) := by
        rw [← mul_assoc, ← pow_succ', show a - 1 + 1 = a by omega]
      omega
    rw [iterShortcut, h1, iterShortcut_two_pow_mul (a - 1) r (by omega)]
    have hpow_pos : 1 ≤ 2 ^ (a - 1 - r) := Nat.one_le_pow _ 2 (by decide)
    exact le_trans hz_min (Nat.le_mul_of_pos_left z hpow_pos)

private lemma rotFin_bijective {m : ℕ} (hm : 1 ≤ m) (t₀ : Fin m) :
    Function.Bijective (fun j : Fin m => (⟨(t₀.1 + j.1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m)) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro j₁ j₂ heq
  have hv := congrArg Fin.val heq
  dsimp only at hv
  apply Fin.ext
  have ht0 := t₀.2
  have h1 := j₁.2
  have h2 := j₂.2
  by_cases c1 : t₀.1 + j₁.1 < m <;> by_cases c2 : t₀.1 + j₂.1 < m
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
  · have hm1 : (t₀.1 + j₁.1) % m = t₀.1 + j₁.1 := Nat.mod_eq_of_lt c1
    have heq2 : t₀.1 + j₂.1 = (t₀.1 + j₂.1 - m) + m := by omega
    have hm2 : (t₀.1 + j₂.1) % m = t₀.1 + j₂.1 - m := calc
      (t₀.1 + j₂.1) % m = ((t₀.1 + j₂.1 - m) + m) % m := congrArg (· % m) heq2
      _ = (t₀.1 + j₂.1 - m) % m := Nat.add_mod_right _ m
      _ = t₀.1 + j₂.1 - m := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at hv; omega
  · have heq1 : t₀.1 + j₁.1 = (t₀.1 + j₁.1 - m) + m := by omega
    have hm1 : (t₀.1 + j₁.1) % m = t₀.1 + j₁.1 - m := calc
      (t₀.1 + j₁.1) % m = ((t₀.1 + j₁.1 - m) + m) % m := congrArg (· % m) heq1
      _ = (t₀.1 + j₁.1 - m) % m := Nat.add_mod_right _ m
      _ = t₀.1 + j₁.1 - m := Nat.mod_eq_of_lt (by omega)
    have hm2 : (t₀.1 + j₂.1) % m = t₀.1 + j₂.1 := Nat.mod_eq_of_lt c2
    rw [hm1, hm2] at hv; omega
  · have heq1 : t₀.1 + j₁.1 = (t₀.1 + j₁.1 - m) + m := by omega
    have hm1 : (t₀.1 + j₁.1) % m = t₀.1 + j₁.1 - m := calc
      (t₀.1 + j₁.1) % m = ((t₀.1 + j₁.1 - m) + m) % m := congrArg (· % m) heq1
      _ = (t₀.1 + j₁.1 - m) % m := Nat.add_mod_right _ m
      _ = t₀.1 + j₁.1 - m := Nat.mod_eq_of_lt (by omega)
    have heq2 : t₀.1 + j₂.1 = (t₀.1 + j₂.1 - m) + m := by omega
    have hm2 : (t₀.1 + j₂.1) % m = t₀.1 + j₂.1 - m := calc
      (t₀.1 + j₂.1) % m = ((t₀.1 + j₂.1 - m) + m) % m := congrArg (· % m) heq2
      _ = (t₀.1 + j₂.1 - m) % m := Nat.add_mod_right _ m
      _ = t₀.1 + j₂.1 - m := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at hv; omega

private lemma syracuse_cycle_gives_periodic_min {m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (ha1 : ∀ t : Fin m, 1 ≤ a t) (hx_odd : ∀ t : Fin m, x t % 2 = 1)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) :
    ∃ t₀ : Fin m,
      iterShortcut (∑ t : Fin m, a t) (x t₀) = x t₀ ∧
      (∀ t : Fin m, x t₀ ≤ x t) ∧
      ∀ s : ℕ, x t₀ ≤ iterShortcut s (x t₀) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let Img := (Finset.univ : Finset (Fin m)).image x
  have hImg_ne : Img.Nonempty := hne.image x
  let minVal := Img.min' hImg_ne
  rcases Finset.mem_image.mp (Finset.min'_mem Img hImg_ne) with ⟨t₀, _, ht0⟩
  have hmin_le : ∀ t : Fin m, x t₀ ≤ x t := fun t => by
    rw [ht0]
    exact Finset.min'_le Img _ (Finset.mem_image_of_mem x (Finset.mem_univ t))
  let sumRot : ℕ → ℕ := fun k =>
    ∑ j ∈ Finset.range k, a ⟨(t₀.1 + j) % m, Nat.mod_lt _ (by omega)⟩
  have hsumRot_m : sumRot m = ∑ t : Fin m, a t := by
    dsimp [sumRot]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_bijective _ (rotFin_bijective hm t₀) _ _ (fun _ => rfl)
  have hwalk : ∀ k : ℕ,
      iterShortcut (sumRot k) (x t₀) = x ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩ ∧
      ∀ r ≤ sumRot k, x t₀ ≤ iterShortcut r (x t₀) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, fun r hr => ?_⟩
      · simp [sumRot, iterShortcut, Nat.mod_eq_of_lt t₀.2]
      · have : sumRot 0 = 0 := by simp [sumRot]
        have hr0 : r = 0 := by omega
        subst hr0; simp [iterShortcut]
    | succ k ih =>
      let u : Fin m := ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩
      let u_next : Fin m := ⟨(u.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hu_next_eq : u_next = ⟨(t₀.1 + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp [u_next, u, Nat.mod_add_mod, add_assoc]
      have hstep_u : 2 ^ a u * x u_next = 3 * x u + 1 := hstep u
      rw [hu_next_eq] at hstep_u
      have hiter_u : iterShortcut (a u) (x u) = x ⟨(t₀.1 + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩ :=
        iterShortcut_syracuse_step (hx_odd u) (ha1 u) hstep_u
      have hsum_succ : sumRot (k + 1) = sumRot k + a u := by
        dsimp [sumRot, u]; rw [Finset.sum_range_succ]
      refine ⟨?_, fun r hr => ?_⟩
      · rw [hsum_succ, iterShortcut_add, ih.1, hiter_u]
      · by_cases hr_le : r ≤ sumRot k
        · exact ih.2 r hr_le
        · have hsub : sumRot k + (r - sumRot k) = r := by omega
          rw [← hsub, iterShortcut_add, ih.1]
          have hd_le : r - sumRot k ≤ a u := by omega
          rcases eq_or_lt_of_le hd_le with hdeq | hdlt
          · rw [hdeq, hiter_u]; exact hmin_le _
          · exact iterShortcut_syracuse_intermediate_ge (hx_odd u) (ha1 u) hstep_u
              (hmin_le u) (hmin_le _) (r - sumRot k) hdlt
  rcases hwalk m with ⟨hm_eq, hm_min⟩
  have hP_pos : 1 ≤ ∑ t : Fin m, a t := by
    have h0le : a ⟨0, hm⟩ ≤ ∑ t : Fin m, a t :=
      Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact le_trans (ha1 ⟨0, hm⟩) h0le
  have hcyc_eq : iterShortcut (∑ t : Fin m, a t) (x t₀) = x t₀ := by
    rw [← hsumRot_m, hm_eq]
    have hmod : (t₀.1 + m) % m = t₀.1 := by rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt t₀.2
    simp [hmod]
  refine ⟨t₀, hcyc_eq, hmin_le, fun s => ?_⟩
  rw [iterShortcut_periodic_mod hcyc_eq s]
  have hs_lt : s % sumRot m < sumRot m := by rw [hsumRot_m]; exact Nat.mod_lt s hP_pos
  have heq_mod : s % ∑ t : Fin m, a t = s % sumRot m := by rw [hsumRot_m]
  rw [heq_mod]
  exact hm_min _ hs_lt.le

/-- **Scale-Matched Cycle-Length Law (`H-C1*`) Reduction of `Tier3A`:**
Under `ScaleMatchedCycleLengthLaw A B`, unconditional `κ = 9` (`shortcut_cycle_kappa9_unconditional_min_cap`)
provides an explicit ceiling `B_min ≥ 7` reducing `Tier3A_NoNontrivialPositiveCycles` to a finite
box `(3 ≤ P < 2 * (⌊max (A + B) 0⌋ + 1), 7 ≤ x_min ≤ B_min)`, and closes `Tier3A` outright
whenever `A + B < 2`. -/
theorem scale_matched_cycle_length_law_reduces_tier3a_to_explicit_cutoff (A B : ℝ)
    (hlaw : ScaleMatchedCycleLengthLaw A B) :
    let mMax := Nat.floor (max (A + B) 0)
    (∃ B_min : ℕ, 7 ≤ B_min ∧
      (∀ x₀ S : ℕ, 1 ≤ x₀ → 1 ≤ S → iterShortcut S x₀ = x₀ → x₀ ≠ 1 → x₀ ≠ 2 →
        ∃ x_min P : ℕ, 7 ≤ x_min ∧ x_min ≤ B_min ∧ 3 ≤ P ∧ P < 2 * (mMax + 1) ∧
          iterShortcut P x_min = x_min ∧ (∀ t : ℕ, x_min ≤ iterShortcut t x_min) ∧
          (∀ t : ℕ, iterShortcut t x_min ≠ 1)) ∧
      ((∀ P x_min : ℕ, 3 ≤ P → P < 2 * (mMax + 1) → 7 ≤ x_min → x_min ≤ B_min →
          (∀ t : ℕ, iterShortcut t x_min ≠ 1) → iterShortcut P x_min ≠ x_min) →
        Tier3A_NoNontrivialPositiveCycles)) ∧
    (A + B < 2 → Tier3A_NoNontrivialPositiveCycles) := by
  dsimp only
  let mMax := Nat.floor (max (A + B) 0)
  let P_lim : ℕ := 2 * (mMax + 1)
  obtain ⟨C₉, hC9_pos, hcap⟩ := shortcut_cycle_kappa9_unconditional_min_cap.1
  let B_min : ℕ := max 7 (Nat.ceil ((C₉ / 3) * (P_lim : ℝ) ^ (10 : ℝ)))
  have hB7 : 7 ≤ B_min := le_max_left _ _
  have hred : ∀ x₀ S : ℕ, 1 ≤ x₀ → 1 ≤ S → iterShortcut S x₀ = x₀ → x₀ ≠ 1 → x₀ ≠ 2 →
      ∃ x_min P : ℕ, 7 ≤ x_min ∧ x_min ≤ B_min ∧ 3 ≤ P ∧ P < 2 * (mMax + 1) ∧
        iterShortcut P x_min = x_min ∧ (∀ t : ℕ, x_min ≤ iterShortcut t x_min) ∧
        (∀ t : ℕ, iterShortcut t x_min ≠ 1) := by
    intro x₀ S hx0 hS hcyc hne1 hne2
    rcases foil_trapping_basin_high_halving_witness_and_c_one_scale_matched.2 hx0 hS hcyc hne1 hne2 with
      ⟨x_min_raw, P, m, hm2, x, a, hx7, hmP, hP2m, _hPS, hInj, ha_sum, hx_props, hstep, _⟩
    have ha1 : ∀ t : Fin m, 1 ≤ a t := fun t => by
      have hst := hstep t
      by_contra ha0
      have haz : a t = 0 := by omega
      rw [haz, pow_zero, one_mul] at hst
      have h1 := (hx_props t).2.1
      have h2 := (hx_props ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).2.1
      have ho1 := (hx_props t).2.2.1
      have ho2 := (hx_props ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).2.2.1
      omega
    have hprim : IsPrimitiveAffineSyracuseCycle 1 m x a :=
      ⟨le_rfl, by decide, by decide, by omega, hInj,
       fun t => ⟨ha1 t, (hx_props t).2.2.1, (hx_props t).2.2.2, Nat.coprime_one_right _⟩, hstep⟩
    have hm_real : (m : ℝ) ≤ A + B := by
      have h := hlaw 1 m x a hprim (fun t => (hx_props t).1)
      have hlogb : Real.logb 2 ((1 : ℝ) + 1) = 1 := by unfold Real.logb; norm_num
      rw [Nat.cast_one, hlogb, mul_one] at h
      exact h
    have hm_le_max : m ≤ mMax := Nat.le_floor (le_trans hm_real (le_max_left _ _))
    have hP_lt_lim : P < 2 * (mMax + 1) := by omega
    have hP_ge3 : 3 ≤ P := by omega
    rcases syracuse_cycle_gives_periodic_min (by omega : 1 ≤ m) x a ha1
      (fun t => (hx_props t).2.2.1) hstep with ⟨t₀, hPcyc, hmin_fin, hmin_all⟩
    rw [ha_sum] at hPcyc
    have hx_t0_7 : 7 ≤ x t₀ := le_trans hx7 (hx_props t₀).2.1
    have hno1_t0 : ∀ t : ℕ, iterShortcut t (x t₀) ≠ 1 :=
      periodic_avoids_one_of_ne_one_two (by omega) hPcyc (by omega) (by omega)
    have hkappa := hcap P (x t₀) (by omega) (by omega) hPcyc hmin_all
    have hx_t0_le_B : x t₀ ≤ B_min := by
      have hP_le_r : (P : ℝ) ≤ (P_lim : ℝ) := by exact_mod_cast (by omega : P ≤ P_lim)
      have hpow : (P : ℝ) ^ (10 : ℝ) ≤ (P_lim : ℝ) ^ (10 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hP_le_r (by norm_num)
      have hxr : ((x t₀ : ℕ) : ℝ) ≤ (C₉ / 3) * (P_lim : ℝ) ^ (10 : ℝ) :=
        le_trans hkappa (mul_le_mul_of_nonneg_left hpow (by positivity))
      have hceil : x t₀ ≤ Nat.ceil ((C₉ / 3) * (P_lim : ℝ) ^ (10 : ℝ)) := by
        exact_mod_cast le_trans hxr (Nat.le_ceil _)
      exact le_trans hceil (le_max_right _ _)
    exact ⟨x t₀, P, hx_t0_7, hx_t0_le_B, hP_ge3, hP_lt_lim, hPcyc, hmin_all, hno1_t0⟩
  refine ⟨⟨B_min, hB7, hred, fun hbox S x₀ hS hx0 hcyc => ?_⟩, fun hABlt S x₀ hS hx0 hcyc => ?_⟩
  · by_contra hnot
    have hne1 : x₀ ≠ 1 := fun h1 => hnot (Or.inl h1)
    have hne2 : x₀ ≠ 2 := fun h2 => hnot (Or.inr h2)
    rcases hred x₀ S hx0 hS hcyc hne1 hne2 with ⟨x_min, P, hx7, hxB, hP3, hPlim, hPcyc, _, hno1⟩
    exact hbox P x_min hP3 hPlim hx7 hxB hno1 hPcyc
  · by_contra hnot
    have hne1 : x₀ ≠ 1 := fun h1 => hnot (Or.inl h1)
    have hne2 : x₀ ≠ 2 := fun h2 => hnot (Or.inr h2)
    rcases foil_trapping_basin_high_halving_witness_and_c_one_scale_matched.2 hx0 hS hcyc hne1 hne2 with
      ⟨_, _, m, hm2, x, a, _, _, _, _, hInj, _, hx_props, hstep, _⟩
    have ha1 : ∀ t : Fin m, 1 ≤ a t := fun t => by
      have hst := hstep t
      by_contra ha0
      have haz : a t = 0 := by omega
      rw [haz, pow_zero, one_mul] at hst
      have h1 := (hx_props t).2.1
      have h2 := (hx_props ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).2.1
      have ho1 := (hx_props t).2.2.1
      have ho2 := (hx_props ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).2.2.1
      omega
    have hprim : IsPrimitiveAffineSyracuseCycle 1 m x a :=
      ⟨le_rfl, by decide, by decide, by omega, hInj,
       fun t => ⟨ha1 t, (hx_props t).2.2.1, (hx_props t).2.2.2, Nat.coprime_one_right _⟩, hstep⟩
    have hm_real : (m : ℝ) ≤ A + B := by
      have h := hlaw 1 m x a hprim (fun t => (hx_props t).1)
      have hlogb : Real.logb 2 ((1 : ℝ) + 1) = 1 := by unfold Real.logb; norm_num
      rw [Nat.cast_one, hlogb, mul_one] at h
      exact h
    have hm_ge2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith

end CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore

-- APAF Bioinformatics | AffineTrappingBasinAndScaleMatchedCyclesCore.lean | Approved | 2026-12-11
