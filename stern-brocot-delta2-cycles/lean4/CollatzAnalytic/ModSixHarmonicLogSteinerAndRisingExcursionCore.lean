/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ExcursionSplitAndQuadraticSteinerCore

/-!
# Mod-`6` Coprime-to-`3` Harmonic-Logarithmic Steiner & Rising-Run Excursion Bounds (`Track 37C`)

Formalises Track 37C on top of `ExcursionSplitAndQuadraticSteinerCore`:

1. **`strictMono_odd_coprime3_mod6_spacing`:**
   Any strictly increasing sequence `y : Fin m → ℕ` of odd integers coprime to `3` satisfies
   `y k ≥ y 0 + 3 * k - 1` for every `k ≥ 1` (and `y k ≥ y 0 + 2 * k` for all `k`).
2. **`primitive_scale_matched_harmonic_log_steiner_and_kappa9`:**
   Replaces Campaign 35's linear-in-`m` Steiner bound `O(m * c / x_min)` on primitive
   scale-matched cycles (`IsPrimitiveAffineSyracuseCycle`, `c < x_t`) with a
   **logarithmic-in-`m`** ceiling via mod-`6` harmonic telescoping:
   `δ = P * log 2 - m * log 3 ≤ c / (3 * x_min) + (c / 9) * log ((x_min + 3 * m - 4) / (x_min - 1))`,
   and pairs it with `TwoLogWuPadeKappa9`.
3. **`scale_matched_rising_step_count_and_run_excursion_bound`:**
   Proves `#{t | a t = 1} ≥ 2 * m - P ≥ 1` (`P < 2 * m`) and exact rising-run excursion
   `2^k * x_{(t₀ + k) % m} = 3^k * x_{t₀} + c * (3^k - 2^k)` forcing
   `3^k * x_min + c * (3^k - 2^k) ≤ 2^k * x_max`.
-/

namespace CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ExcursionSplitAndQuadraticSteinerCore

/-! ## 1. Mod-`6` Distinct-Odd Coprime-to-`3` Spacing & Telescoping Inequality -/

private lemma m6st_three_odd_coprime3_gap {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (ha2 : a % 2 = 1) (hb2 : b % 2 = 1) (hc2 : c % 2 = 1)
    (ha3 : a % 3 ≠ 0) (hb3 : b % 3 ≠ 0) (hc3 : c % 3 ≠ 0) :
    a + 6 ≤ c := by
  rcases (by omega : a % 6 = 1 ∨ a % 6 = 5) with ha6 | ha6 <;>
    rcases (by omega : b % 6 = 1 ∨ b % 6 = 5) with hb6 | hb6 <;>
    rcases (by omega : c % 6 = 1 ∨ c % 6 = 5) with hc6 | hc6 <;> omega

private lemma m6st_spacing_nat {m : ℕ} (y : Fin m → ℕ) (hstrict : StrictMono y)
    (hodd3 : ∀ k : Fin m, y k % 2 = 1 ∧ y k % 3 ≠ 0) :
    ∀ j : ℕ, (hj : j < m) →
      (y ⟨0, lt_of_le_of_lt (Nat.zero_le _) hj⟩ + 2 * j ≤ y ⟨j, hj⟩) ∧
      (1 ≤ j → y ⟨0, lt_of_le_of_lt (Nat.zero_le _) hj⟩ + 3 * j - 1 ≤ y ⟨j, hj⟩) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    match j with
    | 0 => refine ⟨by simp, fun h1 => by omega⟩
    | 1 =>
        have hlt : y ⟨0, lt_of_le_of_lt (Nat.zero_le _) hj⟩ < y ⟨1, hj⟩ :=
          hstrict (Fin.mk_lt_mk.mpr (by decide))
        have ho0 := (hodd3 ⟨0, lt_of_le_of_lt (Nat.zero_le _) hj⟩).1
        have ho1 := (hodd3 ⟨1, hj⟩).1
        refine ⟨by omega, fun _ => by omega⟩
    | k + 2 =>
        have hk_lt : k < m := by omega
        have hk1_lt : k + 1 < m := by omega
        have ihk := ih k (by omega) hk_lt
        have hlt1 : y ⟨k, hk_lt⟩ < y ⟨k + 1, hk1_lt⟩ :=
          hstrict (Fin.mk_lt_mk.mpr (by omega))
        have hlt2 : y ⟨k + 1, hk1_lt⟩ < y ⟨k + 2, hj⟩ :=
          hstrict (Fin.mk_lt_mk.mpr (by omega))
        have ho0 := hodd3 ⟨k, hk_lt⟩
        have ho1 := hodd3 ⟨k + 1, hk1_lt⟩
        have ho2 := hodd3 ⟨k + 2, hj⟩
        have hgap6 := m6st_three_odd_coprime3_gap hlt1 hlt2 ho0.1 ho1.1 ho2.1 ho0.2 ho1.2 ho2.2
        have h2k := ihk.1
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · have h01 : y ⟨0, lt_of_le_of_lt (Nat.zero_le _) hj⟩ < y ⟨1, hk1_lt⟩ := by
            simpa using hlt1
          have hy0_odd := (hodd3 ⟨0, lt_of_le_of_lt (Nat.zero_le _) hj⟩).1
          have hy1_odd := (hodd3 ⟨1, hk1_lt⟩).1
          omega
        · have h3 := ihk.2 hk_pos
          omega

/-- **Sorted Mod-`6` Coprime-to-`3` Spacing:**
Every strictly increasing sequence `y : Fin m → ℕ` of odd integers not divisible by `3` satisfies
`y k ≥ y 0 + 2 * k` everywhere and `y k ≥ y 0 + 3 * k - 1` for all `k ≥ 1`. -/
theorem strictMono_odd_coprime3_mod6_spacing {m : ℕ} (y : Fin m → ℕ) (hstrict : StrictMono y)
    (hodd3 : ∀ k : Fin m, y k % 2 = 1 ∧ y k % 3 ≠ 0) :
    (∀ k : Fin m, y ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.2⟩ + 2 * k.1 ≤ y k) ∧
    (∀ k : Fin m, 1 ≤ k.1 → y ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.2⟩ + 3 * k.1 - 1 ≤ y k) := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · have h := (m6st_spacing_nat y hstrict hodd3 k.1 k.2).1
    simpa using h
  · have h := (m6st_spacing_nat y hstrict hodd3 k.1 k.2).2 hk
    simpa using h

private lemma m6st_three_div_le_log_sub_log {y : ℝ} (hy : 3 < y) :
    3 / y ≤ Real.log y - Real.log (y - 3) := by
  have hy_pos : 0 < y := by linarith
  have hy3_pos : 0 < y - 3 := by linarith
  have hlog_le := Real.log_le_sub_one_of_pos (div_pos hy3_pos hy_pos)
  rw [Real.log_div hy3_pos.ne' hy_pos.ne'] at hlog_le
  have hid : (y - 3) / y - 1 = -(3 / y) := by field_simp [hy_pos.ne']; ring
  linarith

/-! ## 2. Logarithmic-in-`m` Mod-`6` Harmonic Steiner & `κ = 9` Cycle Ceiling -/

private lemma m6st_harmonic_log_steiner_aux {c m : ℕ} (x a : Fin m → ℕ) (x_min : ℕ)
    (hprim : IsPrimitiveAffineSyracuseCycle c m x a)
    (hgt : ∀ t : Fin m, c < x t)
    (ht0 : ∃ t₀ : Fin m, x t₀ = x_min) (hmin : ∀ t : Fin m, x_min ≤ x t) :
    5 ≤ x_min ∧
    let P := ∑ t : Fin m, a t
    let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
    δ ≤ (c : ℝ) / (3 * (x_min : ℝ)) +
      ((c : ℝ) / 9) * Real.log (((x_min : ℝ) + 3 * (m : ℝ) - 4) / ((x_min : ℝ) - 1)) := by
  rcases hprim with ⟨hc, _, _, hm1, hInj, hprops, hstep⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm1⟩
  rcases ht0 with ⟨t₀, ht0_eq⟩
  have hx_odd3 : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0 := fun t =>
    ⟨(hprops t).2.1, (hprops t).2.2.1⟩
  have hxmin5 : 5 ≤ x_min := by
    have hgt0 := hgt t₀
    have hod := hx_odd3 t₀
    omega
  refine ⟨hxmin5, ?_⟩
  intro P δ
  have hcard : (Finset.univ.image x).card = m := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_fin]
  let e := (Finset.univ.image x).orderIsoOfFin hcard
  let y : Fin m → ℕ := fun k => (e k).1
  have hy_strict : StrictMono y := fun i j hij => e.strictMono hij
  have hy_mem : ∀ k : Fin m, y k ∈ Finset.univ.image x := fun k => (e k).2
  have hy_odd3 : ∀ k : Fin m, y k % 2 = 1 ∧ y k % 3 ≠ 0 := fun k => by
    rcases Finset.mem_image.mp (hy_mem k) with ⟨t, _, ht⟩
    rw [← ht]
    exact hx_odd3 t
  have hy0_eq : y ⟨0, hm1⟩ = x_min := by
    have hge : x_min ≤ y ⟨0, hm1⟩ := by
      rcases Finset.mem_image.mp (hy_mem ⟨0, hm1⟩) with ⟨t, _, ht⟩
      rw [← ht]; exact hmin t
    have hmin_mem : x_min ∈ Finset.univ.image x :=
      Finset.mem_image.mpr ⟨t₀, Finset.mem_univ t₀, ht0_eq⟩
    let k0 := e.symm ⟨x_min, hmin_mem⟩
    have hle : y ⟨0, hm1⟩ ≤ x_min := by
      have hk0_ge : (⟨0, hm1⟩ : Fin m) ≤ k0 := Fin.zero_le k0
      have hmono := hy_strict.monotone hk0_ge
      have hek : y k0 = x_min := by
        dsimp [y, k0]; rw [OrderIso.apply_symm_apply]
      rwa [hek] at hmono
    omega
  have hspacing := strictMono_odd_coprime3_mod6_spacing y hy_strict hy_odd3
  have hid := steiner_log_sum_identity hm1 x a hc hgt hstep
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hterm_le : ∀ t : Fin m,
      Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) ≤ (c : ℝ) / (3 * (x t : ℝ)) := fun t => by
    have hxt_pos : (0 : ℝ) < (x t : ℝ) := by have := hgt t; exact_mod_cast (by omega : 1 ≤ x t)
    have hu : 0 ≤ (c : ℝ) / (3 * (x t : ℝ)) := by positivity
    have hq := (quadratic_taylor_log_one_add_bounds hu).2
    have hqnn : 0 ≤ ((c : ℝ) / (3 * (x t : ℝ))) ^ 2 / (2 * (1 + (c : ℝ) / (3 * (x t : ℝ)))) := by
      positivity
    linarith
  have hsum_eq : ∑ t : Fin m, (c : ℝ) / (3 * (x t : ℝ)) = ∑ k : Fin m, (c : ℝ) / (3 * (y k : ℝ)) := by
    have h1 : ∑ t : Fin m, (c : ℝ) / (3 * (x t : ℝ)) =
        ∑ z ∈ Finset.univ.image x, (c : ℝ) / (3 * (z : ℝ)) := by
      rw [Finset.sum_image (fun a _ b _ hab => hInj hab)]
    have himg_eq : Finset.univ.image y = Finset.univ.image x := by
      ext z
      rw [Finset.mem_image]
      constructor
      · rintro ⟨k, _, rfl⟩; exact hy_mem k
      · intro hz; exact ⟨e.symm ⟨z, hz⟩, Finset.mem_univ _, by dsimp [y]; simp⟩
    have h2 : ∑ k : Fin m, (c : ℝ) / (3 * (y k : ℝ)) =
        ∑ z ∈ Finset.univ.image x, (c : ℝ) / (3 * (z : ℝ)) := by
      rw [← himg_eq, Finset.sum_image (fun a _ b _ hab => hy_strict.injective hab)]
    exact h1.trans h2.symm
  have hδ_sum : δ ≤ ∑ k : Fin m, (c : ℝ) / (3 * (y k : ℝ)) := by
    calc δ = ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) := hid
      _ ≤ ∑ t : Fin m, (c : ℝ) / (3 * (x t : ℝ)) := Finset.sum_le_sum fun t _ => hterm_le t
      _ = ∑ k : Fin m, (c : ℝ) / (3 * (y k : ℝ)) := hsum_eq
  let yf : ℕ → ℕ := fun k => if hk : k < m then y ⟨k, hk⟩ else x_min
  let z : ℕ → ℝ := fun j => (x_min : ℝ) - 1 + 3 * (j : ℝ)
  have hsum_yf : ∑ k : Fin m, (c : ℝ) / (3 * (y k : ℝ)) =
      ∑ k ∈ Finset.range m, (c : ℝ) / (3 * (yf k : ℝ)) := by
    have hpt : ∀ k : Fin m, (c : ℝ) / (3 * (y k : ℝ)) = (c : ℝ) / (3 * (yf k.1 : ℝ)) := fun k => by
      dsimp [yf]; simp [k.2]
    calc ∑ k : Fin m, (c : ℝ) / (3 * (y k : ℝ))
        = ∑ k : Fin m, (c : ℝ) / (3 * (yf k.1 : ℝ)) := Finset.sum_congr rfl fun k _ => hpt k
      _ = ∑ k ∈ Finset.range m, (c : ℝ) / (3 * (yf k : ℝ)) :=
          Fin.sum_univ_eq_sum_range (fun k : ℕ => (c : ℝ) / (3 * (yf k : ℝ))) m
  have hsum_fin : ∑ k : Fin m, (c : ℝ) / (3 * (y k : ℝ)) =
      (c : ℝ) / (3 * (x_min : ℝ)) +
        ∑ j ∈ Finset.range (m - 1), (c : ℝ) / (3 * (yf (j + 1) : ℝ)) := by
    rw [hsum_yf]
    have hm_succ : 1 + (m - 1) = m := by omega
    conv_lhs => rw [← hm_succ, Finset.sum_range_add]
    have hm0 : 0 < m := hm1
    have hyf0 : yf 0 = x_min := by
      dsimp [yf]; simp only [hm0]; exact hy0_eq
    simp only [Finset.sum_range_one, hyf0, add_comm 1 _]
  have htail_le : ∑ j ∈ Finset.range (m - 1), (c : ℝ) / (3 * (yf (j + 1) : ℝ)) ≤
      ((c : ℝ) / 9) * ∑ j ∈ Finset.range (m - 1), (Real.log (z (j + 1)) - Real.log (z j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < m - 1 := Finset.mem_range.mp hj
    have hjm : j + 1 < m := by omega
    have hyf_eq : yf (j + 1) = y ⟨j + 1, hjm⟩ := by dsimp [yf]; simp [hjm]
    have hsp := hspacing.2 ⟨j + 1, hjm⟩ (Nat.succ_pos j)
    have hhy0 : y ⟨0, lt_of_le_of_lt (Nat.zero_le _) hjm⟩ = x_min := by simpa using hy0_eq
    rw [hhy0] at hsp
    have hz_nat : z (j + 1) ≤ (yf (j + 1) : ℝ) := by
      rw [hyf_eq]
      have hcast : ((x_min + 3 * (j + 1) - 1 : ℕ) : ℝ) = z (j + 1) := by
        dsimp [z]
        rw [Nat.cast_sub (by omega : 1 ≤ x_min + 3 * (j + 1))]; push_cast; ring
      rw [← hcast]
      exact_mod_cast hsp
    have hz_gt3 : 3 < z (j + 1) := by
      dsimp [z]
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
      have hx5 : (5 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin5
      linarith
    have hz_sub3 : z (j + 1) - 3 = z j := by dsimp [z]; push_cast; ring
    have hinv_le : (c : ℝ) / (3 * (yf (j + 1) : ℝ)) ≤ (c : ℝ) / (3 * z (j + 1)) :=
      div_le_div_of_nonneg_left hc_pos.le (by linarith) (by linarith)
    have h9_eq : (c : ℝ) / (3 * z (j + 1)) = ((c : ℝ) / 9) * (3 / z (j + 1)) := by
      have hzpos : 0 < z (j + 1) := by linarith
      field_simp [hzpos.ne']; ring
    have hlog := m6st_three_div_le_log_sub_log hz_gt3
    rw [hz_sub3] at hlog
    calc (c : ℝ) / (3 * (yf (j + 1) : ℝ)) ≤ (c : ℝ) / (3 * z (j + 1)) := hinv_le
      _ = ((c : ℝ) / 9) * (3 / z (j + 1)) := h9_eq
      _ ≤ ((c : ℝ) / 9) * (Real.log (z (j + 1)) - Real.log (z j)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
  have htel : ∑ j ∈ Finset.range (m - 1), (Real.log (z (j + 1)) - Real.log (z j)) =
      Real.log (((x_min : ℝ) + 3 * (m : ℝ) - 4) / ((x_min : ℝ) - 1)) := by
    rw [Finset.sum_range_sub (fun j => Real.log (z j)) (m - 1)]
    have hz0 : z 0 = (x_min : ℝ) - 1 := by dsimp [z]; simp
    have hzm : z (m - 1) = (x_min : ℝ) + 3 * (m : ℝ) - 4 := by
      dsimp [z]; rw [Nat.cast_sub hm1, Nat.cast_one]; ring
    have hx5 : (5 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin5
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hz0_pos : 0 < z 0 := by rw [hz0]; linarith
    have hzm_pos : 0 < z (m - 1) := by rw [hzm]; linarith
    rw [← Real.log_div hzm_pos.ne' hz0_pos.ne', hzm, hz0]
  rw [htel] at htail_le
  linarith only [hδ_sum, hsum_fin, htail_le]

/-- **Mod-`6` Logarithmic-in-`m` Steiner & `κ = 9` Scale-Matched Cycle Ceiling (`Track 37C`):**
Upgrades the linear-in-`m` `O(m * c / x_min)` bound to `O(c * log(1 + 3*m / x_min))` on every
primitive scale-matched `3x + c` cycle, and couples it with `TwoLogWuPadeKappa9`. -/
theorem primitive_scale_matched_harmonic_log_steiner_and_kappa9 :
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (x_min : ℕ),
      IsPrimitiveAffineSyracuseCycle c m x a → (∀ t : Fin m, c < x t) →
      (∃ t₀ : Fin m, x t₀ = x_min) → (∀ t : Fin m, x_min ≤ x t) →
      5 ≤ x_min ∧
      let P := ∑ t : Fin m, a t
      let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
      δ ≤ (c : ℝ) / (3 * (x_min : ℝ)) +
        ((c : ℝ) / 9) * Real.log (((x_min : ℝ) + 3 * (m : ℝ) - 4) / ((x_min : ℝ) - 1))) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ {c m : ℕ} (x a : Fin m → ℕ) (x_min : ℕ),
        IsPrimitiveAffineSyracuseCycle c m x a → (∀ t : Fin m, c < x t) →
        (∃ t₀ : Fin m, x t₀ = x_min) → (∀ t : Fin m, x_min ≤ x t) →
        1 ≤ C₉ * (((∑ t : Fin m, a t : ℕ) : ℝ) ^ 9) *
          ((c : ℝ) / (3 * (x_min : ℝ)) +
            ((c : ℝ) / 9) * Real.log (((x_min : ℝ) + 3 * (m : ℝ) - 4) / ((x_min : ℝ) - 1)))) := by
  refine ⟨fun x a x_min hp hgt ht0 hmin => m6st_harmonic_log_steiner_aux x a x_min hp hgt ht0 hmin, ?_⟩
  obtain ⟨C₉, _, hC9_pos, hmeasure⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨C₉, hC9_pos, fun {c m} x a x_min hp hgt ht0 hmin => ?_⟩
  have hlog := m6st_harmonic_log_steiner_aux x a x_min hp hgt ht0 hmin
  rcases hp with ⟨hc, _, _, hm1, _, hprops, hstep⟩
  have hxa : ∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t := fun t => ⟨by have := hgt t; omega, (hprops t).1⟩
  have hdich := affine_syracuse_trapping_basin_and_product_drift_dichotomy.2 hm1 x a hc hxa hstep
  have hm_lt_P : m < ∑ t : Fin m, a t := (hdich.2.1 hgt).2.2.1
  let P := ∑ t : Fin m, a t
  have hP1 : 1 ≤ P := by dsimp [P]; omega
  have hmP : m ≤ P := by dsimp [P]; omega
  have hid := steiner_log_sum_identity hm1 x a hc hgt hstep
  let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
  have hδ_pos : 0 < δ := by
    rw [show δ = ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) from hid]
    refine Finset.sum_pos (fun t _ => ?_) ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
    have hxt_pos : (0 : ℝ) < (x t : ℝ) := by have := hgt t; exact_mod_cast (by omega : 1 ≤ x t)
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    exact Real.log_pos (by linarith [div_pos hc_pos (by linarith : 0 < 3 * (x t : ℝ))])
  have hm9 := hmeasure P m hP1 hmP
  have hpow9 : ((P : ℝ) ^ (9 : ℝ)) = (P : ℝ) ^ 9 := Real.rpow_natCast (P : ℝ) 9
  rw [hpow9, abs_of_pos hδ_pos] at hm9
  have hδ_le := hlog.2
  have hCP_nn : 0 ≤ C₉ * (P : ℝ) ^ 9 := by positivity
  calc (1 : ℝ) ≤ δ * (C₉ * (P : ℝ) ^ 9) := hm9
    _ = (C₉ * (P : ℝ) ^ 9) * δ := by ring
    _ ≤ (C₉ * (P : ℝ) ^ 9) * ((c : ℝ) / (3 * (x_min : ℝ)) +
          ((c : ℝ) / 9) * Real.log (((x_min : ℝ) + 3 * (m : ℝ) - 4) / ((x_min : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hδ_le hCP_nn

/-! ## 3. Rising-Step (`a_t = 1`) Count & Exact Rising-Run Excursion Amplification -/

private lemma m6st_rising_run_identity {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c)
    (t₀ : Fin m) :
    ∀ k : ℕ, (∀ j < k, a ⟨(t₀.1 + j) % m, Nat.mod_lt _ (by omega)⟩ = 1) →
      2 ^ k * x ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩ = 3 ^ k * x t₀ + c * (3 ^ k - 2 ^ k)
  | 0, _ => by
      have hmod : t₀.1 % m = t₀.1 := Nat.mod_eq_of_lt t₀.2
      simp [hmod]
  | k + 1, hones => by
      have ih := m6st_rising_run_identity hm x a hstep t₀ k (fun j hj => hones j (by omega))
      let u : Fin m := ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩
      have hu_next_eq : (⟨(u.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(t₀.1 + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp [u, Nat.mod_add_mod, add_assoc]
      have ha_k : a u = 1 := hones k (by omega)
      have hst := hstep u
      rw [ha_k, pow_one, hu_next_eq] at hst
      have h2le3 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
      have h2le3_s : 2 ^ (k + 1) ≤ 3 ^ (k + 1) := Nat.pow_le_pow_left (by decide) (k + 1)
      have hsub_id : 3 * (3 ^ k - 2 ^ k) + 2 ^ k = 3 ^ (k + 1) - 2 ^ (k + 1) := by
        have h3 : 3 * 3 ^ k = 3 ^ (k + 1) := (pow_succ' 3 k).symm
        have h2 : 2 * 2 ^ k = 2 ^ (k + 1) := (pow_succ' 2 k).symm
        zify [h2le3, h2le3_s]
        linarith
      calc 2 ^ (k + 1) * x ⟨(t₀.1 + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩
          = 2 ^ k * (2 * x ⟨(t₀.1 + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩) := by
              rw [pow_succ]; ring
        _ = 2 ^ k * (3 * x u + c) := by rw [hst]
        _ = 3 * (2 ^ k * x u) + c * 2 ^ k := by ring
        _ = 3 * (3 ^ k * x t₀ + c * (3 ^ k - 2 ^ k)) + c * 2 ^ k := by rw [ih]
        _ = (3 * 3 ^ k) * x t₀ + c * (3 * (3 ^ k - 2 ^ k) + 2 ^ k) := by ring
        _ = 3 ^ (k + 1) * x t₀ + c * (3 ^ (k + 1) - 2 ^ (k + 1)) := by rw [← pow_succ', hsub_id]

/-- **Rising-Step Count & Rising-Run Excursion Bound (`Track 37C`):**
Every scale-matched cycle satisfies `P < 2 * m` and `2 * m - P ≤ #{t | a t = 1}` (`≥ 1`), and any
run of `k` consecutive `a = 1` steps forces `2^k * x_{(t₀ + k) % m} = 3^k * x_{t₀} + c * (3^k - 2^k)`
and `3^k * x_min + c * (3^k - 2^k) ≤ 2^k * x_max`. -/
theorem scale_matched_rising_step_count_and_run_excursion_bound {c m : ℕ} (hm : 1 ≤ m)
    (x a : Fin m → ℕ) (x_min x_max : ℕ) (hc : 1 ≤ c) (hxa : ∀ t : Fin m, c < x t ∧ 1 ≤ a t)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c)
    (hbnds : ∀ t : Fin m, x_min ≤ x t ∧ x t ≤ x_max) :
    let P := ∑ t : Fin m, a t
    let R_ones := (Finset.univ.filter (fun t : Fin m => a t = 1)).card
    P < 2 * m ∧ 2 * m - P ≤ R_ones ∧ 1 ≤ R_ones ∧
    (∀ (t₀ : Fin m) (k : ℕ),
      (∀ j < k, a ⟨(t₀.1 + j) % m, Nat.mod_lt _ (by omega)⟩ = 1) →
      2 ^ k * x ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩ = 3 ^ k * x t₀ + c * (3 ^ k - 2 ^ k) ∧
      3 ^ k * x_min + c * (3 ^ k - 2 ^ k) ≤ 2 ^ k * x_max) := by
  intro P R_ones
  have hx' : ∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t := fun t => ⟨by have := (hxa t).1; omega, (hxa t).2⟩
  have hdich := affine_syracuse_trapping_basin_and_product_drift_dichotomy.2 hm x a hc hx' hstep
  have hP2m : P < 2 * m := (hdich.2.1 (fun t => (hxa t).1)).2.2.2.1
  let S_ge2 := Finset.univ.filter (fun t : Fin m => 2 ≤ a t)
  let S_eq1 := Finset.univ.filter (fun t : Fin m => a t = 1)
  have hdisj : Disjoint S_eq1 S_ge2 := Finset.disjoint_filter.mpr fun t _ h1 h2 => by omega
  have hunion : S_eq1 ∪ S_ge2 = Finset.univ := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_eq1, S_ge2]
    have ha1 := (hxa t).2
    constructor
    · intro _; trivial
    · intro _; omega
  have hcard_sum : R_ones + S_ge2.card = m := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin] at hu
    dsimp [R_ones, S_eq1]; exact hu.symm
  have hP_ge : R_ones + 2 * S_ge2.card ≤ P := by
    have hsplit : P = ∑ t ∈ S_eq1, a t + ∑ t ∈ S_ge2, a t := by
      dsimp [P]; rw [← Finset.sum_union hdisj, hunion]
    have h1 : ∑ t ∈ S_eq1, a t = R_ones := by
      calc ∑ t ∈ S_eq1, a t = ∑ _t ∈ S_eq1, 1 := Finset.sum_congr rfl fun t ht => (Finset.mem_filter.mp ht).2
        _ = R_ones := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : 2 * S_ge2.card ≤ ∑ t ∈ S_ge2, a t := by
      calc 2 * S_ge2.card = ∑ _t ∈ S_ge2, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ S_ge2, a t := Finset.sum_le_sum fun t ht => (Finset.mem_filter.mp ht).2
    omega
  refine ⟨hP2m, by omega, by omega, fun t₀ k hones => ?_⟩
  have heq := m6st_rising_run_identity hm x a hstep t₀ k hones
  have hmin0 : x_min ≤ x t₀ := (hbnds t₀).1
  have hmaxk : x ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩ ≤ x_max := (hbnds _).2
  have hle_lhs : 3 ^ k * x_min + c * (3 ^ k - 2 ^ k) ≤ 3 ^ k * x t₀ + c * (3 ^ k - 2 ^ k) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left (3 ^ k) hmin0) _
  have hle_rhs : 2 ^ k * x ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩ ≤ 2 ^ k * x_max :=
    Nat.mul_le_mul_left (2 ^ k) hmaxk
  exact ⟨heq, le_trans hle_lhs (heq ▸ hle_rhs)⟩

end CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore

-- APAF Bioinformatics | ModSixHarmonicLogSteinerAndRisingExcursionCore.lean | Approved | 2026-12-12
