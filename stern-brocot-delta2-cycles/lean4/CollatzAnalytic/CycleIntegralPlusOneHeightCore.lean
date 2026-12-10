/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AutonomousShortcutCycleSyracuseCore

/-!
# Integral `+1` Dynamical Cycle Height (`mod 18` / `mod 54`), `F1` Refutation, & Excursion (`Track 30C`)

Formalises the non-scale-invariant `+1`-specific Syracuse cycle constraints (`c = 1`):
1. **`cycle_mod6_one_eq_even_halving_card`:** exact bijection between `{t : x t % 6 = 1}` and
   `{t : a t % 2 = 0}`.
2. **`incoming_halving_ge_mod18ExcessFloor` & `cycle_integral_plus_one_mod18_height_nonneg`:**
   integral `+1` dynamical cycle height `H_{+1} ≥ 0`:
   `P - m ≥ |{x ≡ 1, 13 mod 18}| + 2 * |{x ≡ 5 mod 18}| + 3 * |{x ≡ 7 mod 18}|`,
   plus the 2-step `mod 54` jump `x_{t+1} % 54 = 25 → 7 ≤ a_{t-1} + a t`.
3. **`f1_three_cycles_violate_mod18_height`:** explicit refutation of all three positive odd
   `F1` (`3x - 1`) cycles (`min = 1, 5, 17`).
4. **`bottom_band_mod4_one_extinction` & `backward_xmin_peak_excursion_bounds`:** extinction of
   `1 mod 4` iterates in `[x_min, (4 * x_min - 1) / 3]` (strict `<` always, closed `≤` whenever
   `x_min % 18 ∈ {5, 7, 11, 17}`), backward peak excursion `16 * x_min - 1 ≤ 3 * x_max` for
   `x_min % 18 = 7` (`8 * x_min - 1 ≤ 3 * x_max` for `x_min % 18 = 5`), and autonomous wrapper
   `autonomous_cycle_integral_plus_one_height_and_excursion` from raw periodic `iterShortcut`.
-/

namespace CollatzAnalytic.CycleIntegralPlusOneHeightCore

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AutonomousShortcutCycleSyracuseCore

/-! ## 1. Local Mod-6 & Mod-18 / Mod-54 `+1` Integrality Arithmetic -/

/-- Integral `+1` excess halving floor determined by `z % 18` when the predecessor `x` satisfies `3 ∤ x`. -/
def mod18ExcessFloor (z : ℕ) : ℕ :=
  if z % 18 = 1 ∨ z % 18 = 13 then 1
  else if z % 18 = 5 then 2
  else if z % 18 = 7 then 3
  else 0

private lemma two_pow_mod_three_ne_zero (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod]; omega

private lemma two_pow_mod_three_eq_one_iff_even (k : ℕ) :
    2 ^ k % 3 = 1 ↔ k % 2 = 0 := by
  induction k with
  | zero => decide
  | succ n ih =>
    have hnz := two_pow_mod_three_ne_zero n
    rw [pow_succ, Nat.mul_mod]
    omega

private lemma parity_to_mod6_step {a x z : ℕ} (_ha : 1 ≤ a) (hzodd : z % 2 = 1) (_hz3 : z % 3 ≠ 0)
    (hstep : 2 ^ a * z = 3 * x + 1) :
    z % 6 = 1 ↔ a % 2 = 0 := by
  have hpow_ne0 := two_pow_mod_three_ne_zero a
  have hmod3 : (2 ^ a * z) % 3 = 1 := by rw [hstep]; omega
  rw [Nat.mul_mod] at hmod3
  constructor
  · intro hz6
    have hz1 : z % 3 = 1 := by omega
    rw [hz1, mul_one, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3)] at hmod3
    exact (two_pow_mod_three_eq_one_iff_even a).mp hmod3
  · intro haev
    have hp1 : 2 ^ a % 3 = 1 := (two_pow_mod_three_eq_one_iff_even a).mpr haev
    rw [hp1, one_mul, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3)] at hmod3
    omega

/-- **Parity-to-Mod-6 Cycle Bijection:** on any `c = 1` Syracuse cycle, iterates in `1 mod 6`
correspond bijectively to even halving exponents `2 ∣ a_t`. -/
theorem cycle_mod6_one_eq_even_halving_card {m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (ha1 : ∀ t : Fin m, 1 ≤ a t)
    (hx_props : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) :
    (Finset.univ.filter (fun t : Fin m => x t % 6 = 1)).card =
      (Finset.univ.filter (fun t : Fin m => a t % 2 = 0)).card := by
  refine Finset.card_bij (fun t _ => ⟨(t.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    let u : Fin m := ⟨(t.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hu_succ : (⟨(u.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = t := by
      apply Fin.ext
      dsimp [u]
      rw [Nat.mod_add_mod]
      by_cases ht0 : t.1 = 0
      · rw [ht0, zero_add]
        have hmeq : m - 1 + 1 = m := by omega
        rw [hmeq, Nat.mod_self]
      · have heq : t.1 + m - 1 + 1 = m + t.1 := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt t.2]
    have hsu := hstep u
    rw [hu_succ] at hsu
    exact (parity_to_mod6_step (ha1 u) (hx_props t).1 (hx_props t).2 hsu).mp ht
  · intro t₁ _ t₂ _ heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    apply Fin.ext
    have ht1_lt : t₁.1 < m := t₁.2
    have ht2_lt : t₂.1 < m := t₂.2
    by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
    · omega
    · have h_1 : (t₁.1 + m - 1) % m = m - 1 := by rw [h1, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have h_2 : (t₂.1 + m - 1) % m = t₂.1 - 1 := by
        rw [show t₂.1 + m - 1 = (t₂.1 - 1) + m by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      omega
    · have h_1 : (t₁.1 + m - 1) % m = t₁.1 - 1 := by
        rw [show t₁.1 + m - 1 = (t₁.1 - 1) + m by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      have h_2 : (t₂.1 + m - 1) % m = m - 1 := by rw [h2, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      omega
    · have h_1 : (t₁.1 + m - 1) % m = t₁.1 - 1 := by
        rw [show t₁.1 + m - 1 = (t₁.1 - 1) + m by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      have h_2 : (t₂.1 + m - 1) % m = t₂.1 - 1 := by
        rw [show t₂.1 + m - 1 = (t₂.1 - 1) + m by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      omega
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    let t : Fin m := ⟨(u.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    refine ⟨t, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩), ?_⟩
    · exact (parity_to_mod6_step (ha1 u) (hx_props t).1 (hx_props t).2 (hstep u)).mpr hu
    · apply Fin.ext; dsimp [t]
      rw [show (u.1 + 1) % m + m - 1 = (u.1 + 1) % m + (m - 1) by omega, Nat.mod_add_mod,
        show u.1 + 1 + (m - 1) = u.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt u.2]

private lemma mod18_floor_le_three (z : ℕ) : mod18ExcessFloor z ≤ 3 := by
  unfold mod18ExcessFloor; split_ifs <;> omega

/-- **Non-Scale-Invariant `+1` Carry Integrality (`mod 18`):**
since `3 ∤ x` implies `(3 * x + 1) % 9 ≠ 1`, every `+1` Syracuse step `2^a * z = 3*x + 1`
enforces `mod18ExcessFloor z + 1 ≤ a`. -/
theorem incoming_halving_ge_mod18ExcessFloor {a x z : ℕ} (ha : 1 ≤ a) (hx3 : x % 3 ≠ 0)
    (hzodd : z % 2 = 1) (hz3 : z % 3 ≠ 0) (hstep : 2 ^ a * z = 3 * x + 1) :
    mod18ExcessFloor z + 1 ≤ a := by
  have hmod9_ne1 : (2 ^ a * z) % 9 ≠ 1 := by rw [hstep]; omega
  unfold mod18ExcessFloor
  have hq : ∃ q : ℕ, z = 18 * q + z % 18 := ⟨z / 18, (Nat.div_add_mod z 18).symm⟩
  have hz_lt : z % 18 < 18 := Nat.mod_lt z (by decide)
  by_cases ha1 : a = 1
  · subst ha1; rw [pow_one] at hstep hmod9_ne1
    have hr18 : z % 18 = 11 ∨ z % 18 = 17 := by omega
    split_ifs <;> omega
  · by_cases ha2 : a = 2
    · subst ha2; norm_num at hstep hmod9_ne1
      have hr18 : z % 18 = 1 ∨ z % 18 = 13 := by omega
      rcases hr18 with h | h <;> simp [h]
    · by_cases ha3 : a = 3
      · subst ha3; norm_num at hstep hmod9_ne1
        have hr18 : z % 18 = 5 ∨ z % 18 = 11 ∨ z % 18 = 17 := by omega
        split_ifs <;> omega
      · have hle3 := mod18_floor_le_three z
        unfold mod18ExcessFloor at hle3
        omega

/-- **2-Step `mod 54` Peak Jump:** `x_{t+1} % 54 = 25` enforces `7 ≤ a_{t-1} + a_t`. -/
theorem incoming_two_step_mod54_25_ge_seven {a0 a1 x0 x1 z : ℕ}
    (ha0 : 1 ≤ a0) (ha1 : 1 ≤ a1) (hx03 : x0 % 3 ≠ 0)
    (hx1odd : x1 % 2 = 1) (hx13 : x1 % 3 ≠ 0)
    (hz54 : z % 54 = 25)
    (hstep0 : 2 ^ a0 * x1 = 3 * x0 + 1) (hstep1 : 2 ^ a1 * z = 3 * x1 + 1) :
    7 ≤ a0 + a1 := by
  have hzodd : z % 2 = 1 := by omega
  have hz3 : z % 3 ≠ 0 := by omega
  have ha1_ge4 : 4 ≤ a1 := by
    have hf := incoming_halving_ge_mod18ExcessFloor ha1 hx13 hzodd hz3 hstep1
    have hmod18 : z % 18 = 7 := by omega
    have hfl : mod18ExcessFloor z = 3 := by unfold mod18ExcessFloor; split_ifs <;> omega
    omega
  by_cases ha1_4 : a1 = 4
  · subst ha1_4
    rw [show (2 : ℕ) ^ 4 = 16 by decide] at hstep1
    have hx1_mod18 : x1 % 18 = 7 := by omega
    have ha0_ge4 : 4 ≤ a0 := by
      have hf := incoming_halving_ge_mod18ExcessFloor ha0 hx03 hx1odd hx13 hstep0
      have hfl : mod18ExcessFloor x1 = 3 := by unfold mod18ExcessFloor; split_ifs <;> omega
      omega
    omega
  · by_cases ha1_5 : a1 = 5
    · subst ha1_5; rw [show (2 : ℕ) ^ 5 = 32 by decide] at hstep1; omega
    · omega

/-! ## 2. Global Integral `+1` Cycle Height & Exact `F1` (`3x - 1`) Refutations -/

/-- **Integral `+1` Dynamical Cycle Height (`H_{+1} ≥ 0`):** on any `c = 1` Syracuse cycle,
`P - m ≥ |{x ≡ 1, 13 mod 18}| + 2 * |{x ≡ 5 mod 18}| + 3 * |{x ≡ 7 mod 18}|`. -/
theorem cycle_integral_plus_one_mod18_height_nonneg {m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (ha1 : ∀ t : Fin m, 1 ≤ a t)
    (hx_props : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) :
    let c1_13 := (Finset.univ.filter (fun t : Fin m => x t % 18 = 1 ∨ x t % 18 = 13)).card
    let c5 := (Finset.univ.filter (fun t : Fin m => x t % 18 = 5)).card
    let c7 := (Finset.univ.filter (fun t : Fin m => x t % 18 = 7)).card
    (∑ t : Fin m, mod18ExcessFloor (x t)) = c1_13 + 2 * c5 + 3 * c7 ∧
      m + c1_13 + 2 * c5 + 3 * c7 ≤ ∑ t : Fin m, a t := by
  intro c1_13 c5 c7
  have hsum_eq : (∑ t : Fin m, mod18ExcessFloor (x t)) = c1_13 + 2 * c5 + 3 * c7 := by
    have hsplit : ∀ t : Fin m, mod18ExcessFloor (x t) =
        (if x t % 18 = 1 ∨ x t % 18 = 13 then 1 else 0) +
        2 * (if x t % 18 = 5 then 1 else 0) +
        3 * (if x t % 18 = 7 then 1 else 0) := by
      intro t; unfold mod18ExcessFloor; split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [c1_13, c5, c7, Finset.sum_boole]
  have hperm : (∑ t : Fin m, mod18ExcessFloor (x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) =
      ∑ t : Fin m, mod18ExcessFloor (x t) := by
    refine Finset.sum_bij (fun t _ => ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro t₁ _ t₂ _ heq
      have hv := congrArg Fin.val heq; dsimp only at hv
      apply Fin.ext
      have ht1 := t₁.2; have ht2 := t₂.2
      by_cases h1 : t₁.1 + 1 = m <;> by_cases h2 : t₂.1 + 1 = m
      · omega
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · intro s _
      refine ⟨⟨(s.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]
      by_cases hs0 : s.1 = 0
      · rw [hs0, zero_add, show m - 1 + 1 = m by omega, Nat.mod_self]
      · have hs := s.2; rw [show s.1 + m - 1 + 1 = m + s.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hs]
  have hle : ∑ t : Fin m, (mod18ExcessFloor (x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) + 1) ≤
      ∑ t : Fin m, a t := by
    refine Finset.sum_le_sum fun t _ => ?_
    let z := x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    exact incoming_halving_ge_mod18ExcessFloor (ha1 t) (hx_props t).2
      (hx_props ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).1
      (hx_props ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).2 (hstep t)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, hperm, hsum_eq] at hle
  exact ⟨hsum_eq, by omega⟩

/-- **Refutation of All Three Positive Odd `F1` (`3x - 1`) Cycles:**
every positive `3x - 1` cycle (`min = 1`, `min = 5`, `min = 17`) strictly violates
`cycle_integral_plus_one_mod18_height_nonneg`, and `min = 17` also violates `mod 54` `z = 25`. -/
theorem f1_three_cycles_violate_mod18_height :
    (let x₁ : Fin 1 → ℕ := ![1]
     let a₁ : Fin 1 → ℕ := ![1]
     (∀ t : Fin 1, 2 ^ (a₁ t) * x₁ ⟨(t.1 + 1) % 1, Nat.mod_lt _ (by decide)⟩ = 3 * x₁ t - 1) ∧
       (∑ t : Fin 1, a₁ t) < 1 + ∑ t : Fin 1, mod18ExcessFloor (x₁ t)) ∧
    (let x₂ : Fin 2 → ℕ := ![5, 7]
     let a₂ : Fin 2 → ℕ := ![1, 2]
     (∀ t : Fin 2, 2 ^ (a₂ t) * x₂ ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ = 3 * x₂ t - 1) ∧
       (∑ t : Fin 2, a₂ t) < 2 + ∑ t : Fin 2, mod18ExcessFloor (x₂ t)) ∧
    (let x₃ : Fin 7 → ℕ := ![17, 25, 37, 55, 41, 61, 91]
     let a₃ : Fin 7 → ℕ := ![1, 1, 1, 2, 1, 1, 4]
     (∀ t : Fin 7, 2 ^ (a₃ t) * x₃ ⟨(t.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ = 3 * x₃ t - 1) ∧
       (∑ t : Fin 7, a₃ t) < 7 + ∑ t : Fin 7, mod18ExcessFloor (x₃ t) ∧
       x₃ ⟨1, by decide⟩ % 54 = 25 ∧ a₃ ⟨6, by decide⟩ + a₃ ⟨0, by decide⟩ < 7) := by
  decide

/-! ## 3. Bottom-Band `1 mod 4` Extinction & Backward Peak Excursion Bounds -/

/-- **Bottom-Band `1 mod 4` Extinction:** no `1 mod 4` cycle iterate can lie in `3 * x + 1 < 4 * x_min`,
and whenever `x_min % 18 ∈ {5, 7, 11, 17}` extinction holds across the closed band `3 * x ≤ 4 * x_min - 1`. -/
theorem bottom_band_mod4_one_extinction {m : ℕ} (hm : 1 ≤ m) (x_min : ℕ) (x a : Fin m → ℕ)
    (ha1 : ∀ t : Fin m, 1 ≤ a t)
    (hx_props : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0 ∧ x_min ≤ x t)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) :
    (∀ t : Fin m, 3 * x t + 1 < 4 * x_min → x t % 4 = 3) ∧
    (x_min % 18 = 5 ∨ x_min % 18 = 7 ∨ x_min % 18 = 11 ∨ x_min % 18 = 17 →
      ∀ t : Fin m, 3 * x t ≤ 4 * x_min - 1 → x t % 4 = 3) := by
  have hge4 : ∀ t : Fin m, x t % 4 = 1 → 4 * x_min ≤ 3 * x t + 1 := by
    intro t hm4
    have ha_ge2 : 2 ≤ a t := by
      by_contra hlt
      have ha_eq1 : a t = 1 := by have := ha1 t; omega
      have hst := hstep t
      rw [ha_eq1, pow_one] at hst
      have hnext_odd : x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ % 2 = 1 := (hx_props _).1
      omega
    have hpow4 : 4 ≤ 2 ^ (a t) :=
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (a t) := Nat.pow_le_pow_right (by decide) ha_ge2
    have hnext_min : x_min ≤ x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := (hx_props _).2.2
    have hmul : 4 * x_min ≤ 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
      Nat.mul_le_mul hpow4 hnext_min
    have hst := hstep t
    omega
  refine ⟨fun t hlt => ?_, fun h18 t hle => ?_⟩
  · have hodd := (hx_props t).1
    by_contra hne3
    have hm1 : x t % 4 = 1 := by omega
    linarith [hge4 t hm1]
  · have hodd := (hx_props t).1
    have hx3 := (hx_props t).2.1
    by_contra hne3
    have hm1 : x t % 4 = 1 := by omega
    have h4m := hge4 t hm1
    omega

/-- **Backward Peak Excursion From `x_min`:** if `x_min` is attained on the cycle and
`x_min % 18 = 7` (respectively `5`), then the predecessor `x_prev` satisfies `16 * x_min - 1 ≤ 3 * x_prev`
(respectively `8 * x_min - 1 ≤ 3 * x_prev`). -/
theorem backward_xmin_peak_excursion_bounds {m : ℕ} (hm : 1 ≤ m) (x_min : ℕ) (x a : Fin m → ℕ)
    (ha1 : ∀ t : Fin m, 1 ≤ a t)
    (hx_props : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0 ∧ x_min ≤ x t)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1)
    (hatt : ∃ t₀ : Fin m, x t₀ = x_min) :
    (x_min % 18 = 7 → ∃ t : Fin m, 16 * x_min - 1 ≤ 3 * x t) ∧
    (x_min % 18 = 5 → ∃ t : Fin m, 8 * x_min - 1 ≤ 3 * x t) := by
  rcases hatt with ⟨t₀, ht0⟩
  let u : Fin m := ⟨(t₀.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hu_succ : (⟨(u.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = t₀ := by
    apply Fin.ext; dsimp [u]; rw [Nat.mod_add_mod]
    by_cases ht00 : t₀.1 = 0
    · rw [ht00, zero_add, show m - 1 + 1 = m by omega, Nat.mod_self]
    · have ht0_lt := t₀.2
      rw [show t₀.1 + m - 1 + 1 = m + t₀.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ht0_lt]
  have hsu := hstep u
  rw [hu_succ, ht0] at hsu
  have hf := incoming_halving_ge_mod18ExcessFloor (ha1 u) (hx_props u).2.1
    (ht0 ▸ (hx_props t₀).1) (ht0 ▸ (hx_props t₀).2.1) hsu
  refine ⟨fun h7 => ⟨u, ?_⟩, fun h5 => ⟨u, ?_⟩⟩
  · have hfl : mod18ExcessFloor x_min = 3 := by unfold mod18ExcessFloor; split_ifs <;> omega
    have ha4 : 4 ≤ a u := by omega
    have hpow : 16 ≤ 2 ^ (a u) :=
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ (a u) := Nat.pow_le_pow_right (by decide) ha4
    have hmul : 16 * x_min ≤ 2 ^ (a u) * x_min := Nat.mul_le_mul_right x_min hpow
    omega
  · have hfl : mod18ExcessFloor x_min = 2 := by unfold mod18ExcessFloor; split_ifs <;> omega
    have ha3 : 3 ≤ a u := by omega
    have hpow : 8 ≤ 2 ^ (a u) :=
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (a u) := Nat.pow_le_pow_right (by decide) ha3
    have hmul : 8 * x_min ≤ 2 ^ (a u) * x_min := Nat.mul_le_mul_right x_min hpow
    omega

/-- **Autonomous Shortcut-Cycle `+1` Height, Mod-`6` Bijection, & Excursion Package (`Track 30C`):**
extracted directly from raw periodic `iterShortcut` hypotheses `(1 ≤ x₀, 1 ≤ S, iterShortcut S x₀ = x₀, ∀ t, iterShortcut t x₀ ≠ 1)`. -/
theorem autonomous_cycle_integral_plus_one_height_and_excursion {x₀ S : ℕ}
    (hx₀ : 1 ≤ x₀) (hS : 1 ≤ S) (hcyc : iterShortcut S x₀ = x₀)
    (hno1 : ∀ t : ℕ, iterShortcut t x₀ ≠ 1) :
    ∃ (x_min P m : ℕ) (_hm : 2 ≤ m) (x a : Fin m → ℕ),
      7 ≤ x_min ∧ m < P ∧ P ≤ S ∧ (∑ t : Fin m, a t) = P ∧
      (∀ t : Fin m, x_min ≤ x t ∧ 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) ∧
      ((Finset.univ.filter (fun t : Fin m => x t % 6 = 1)).card =
        (Finset.univ.filter (fun t : Fin m => a t % 2 = 0)).card) ∧
      (m + (Finset.univ.filter (fun t : Fin m => x t % 18 = 1 ∨ x t % 18 = 13)).card +
          2 * (Finset.univ.filter (fun t : Fin m => x t % 18 = 5)).card +
          3 * (Finset.univ.filter (fun t : Fin m => x t % 18 = 7)).card ≤ P) ∧
      (∀ t : Fin m, x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ % 54 = 25 →
        7 ≤ a ⟨(t.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ + a t) ∧
      (∀ t : Fin m, 3 * x t + 1 < 4 * x_min → x t % 4 = 3) ∧
      (x_min % 18 = 7 → ∃ t : Fin m, 16 * x_min - 1 ≤ 3 * x t) := by
  rcases minimal_shortcut_cycle_syracuse_extraction hx₀ hS hcyc hno1 with
    ⟨x_min, P, m, hm, x, a, hx7, hmP, hPS, _hx_inj, ha_sum, hx_props, hstep⟩
  have hm1 : 1 ≤ m := by omega
  have ha1 : ∀ t : Fin m, 1 ≤ a t := by
    intro t
    by_contra h0
    have ha0 : a t = 0 := by omega
    have hst := hstep t
    rw [ha0, pow_zero, one_mul] at hst
    have h1 := (hx_props ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).1
    have h2 := (hx_props t).1
    omega
  have hx23 : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0 := fun t => ⟨(hx_props t).1, (hx_props t).2.1⟩
  have hmod6 := cycle_mod6_one_eq_even_halving_card hm1 x a ha1 hx23 hstep
  have hmod18 := (cycle_integral_plus_one_mod18_height_nonneg hm1 x a ha1 hx23 hstep).2
  rw [ha_sum] at hmod18
  have hmod54 : ∀ t : Fin m, x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ % 54 = 25 →
      7 ≤ a ⟨(t.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ + a t := by
    intro t hz54
    let u : Fin m := ⟨(t.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hu_succ : (⟨(u.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = t := by
      apply Fin.ext; dsimp [u]; rw [Nat.mod_add_mod]
      by_cases ht0 : t.1 = 0
      · rw [ht0, zero_add, show m - 1 + 1 = m by omega, Nat.mod_self]
      · rw [show t.1 + m - 1 + 1 = m + t.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt t.2]
    have hsu := hstep u
    rw [hu_succ] at hsu
    exact incoming_two_step_mod54_25_ge_seven (ha1 u) (ha1 t) (hx_props u).2.1
      (hx_props t).1 (hx_props t).2.1 hz54 hsu (hstep t)
  let S_x : Finset ℕ := Finset.univ.image x
  have hS_ne : S_x.Nonempty := ⟨x ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  let x_cyc_min : ℕ := S_x.min' hS_ne
  rcases Finset.mem_image.mp (Finset.min'_mem S_x hS_ne) with ⟨t₀, _, ht0⟩
  have hcyc_props : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0 ∧ x_cyc_min ≤ x t := fun t =>
    ⟨(hx_props t).1, (hx_props t).2.1, Finset.min'_le S_x (x t) (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)⟩
  have hx_cyc_ge7 : 7 ≤ x_cyc_min :=
    calc 7 ≤ x_min := hx7
      _ ≤ x t₀ := (hx_props t₀).2.2
      _ = x_cyc_min := ht0
  have hbot := (bottom_band_mod4_one_extinction hm1 x_cyc_min x a ha1 hcyc_props hstep).1
  have hatt : ∃ t : Fin m, x t = x_cyc_min := ⟨t₀, ht0⟩
  have hback := (backward_xmin_peak_excursion_bounds hm1 x_cyc_min x a ha1 hcyc_props hstep hatt).1
  exact ⟨x_cyc_min, P, m, hm, x, a, hx_cyc_ge7, hmP, hPS, ha_sum,
    fun t => ⟨(hcyc_props t).2.2, hstep t⟩, hmod6, hmod18, hmod54, hbot, hback⟩

end CollatzAnalytic.CycleIntegralPlusOneHeightCore

-- APAF Bioinformatics | CycleIntegralPlusOneHeightCore.lean | Approved | 2026-12-11
