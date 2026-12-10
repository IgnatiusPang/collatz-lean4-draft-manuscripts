/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CycleWordFoundations
import CollatzAnalytic.TwoLogWuPadeKappa9
import CollatzAnalytic.CycleDistinctnessPackingCore

/-!
# Autonomous Shortcut-Cycle Syracuse Extraction & Harmonic-Cluster Vise (`Track 29C` & `Novel N19`)

Eliminates all external Syracuse assumptions from Campaign 28's distinctness packing ceiling
and `κ = 9` harmonic-cluster vise, establishing them directly from raw periodic `iterShortcut`
hypotheses `(1 ≤ x₀, 1 ≤ S, iterShortcut S x₀ = x₀, ∀ t, iterShortcut t x₀ ≠ 1)`:

1. **`nontrivial_shortcut_cycle_xmin_ge_seven`:** Unconditional `7 ≤ x_min`, `x_min % 4 = 3`,
   `x_min % 3 ≠ 0`, and global minimality `∀ t, x_min ≤ iterShortcut t x_min`.
2. **`minimal_shortcut_cycle_syracuse_extraction`:** Extracts minimal period `3 ≤ P ≤ S`,
   odd-visit count `2 ≤ m < P`, injective odd iterates `x : Fin m → ℕ`, and exponents
   `a : Fin m → ℕ` summing to `P` with exact Syracuse step relation `2^(a t) * x_{t+1} = 3 * x_t + 1`.
3. **`autonomous_shortcut_cycle_packing_and_harmonic_cluster_vise` (`Novel N19`):** Bundles
   the `x_min`-free `c = 1` packing ceiling `2^P ≤ 3^m (1 + 3m/4)^(1/9)`, the `κ = 9` total
   harmonic lower bound `3 / (C₉ * P^9) ≤ ∑ 1 / x_t`, the minimum cap `(x_min - 3) ≤ (C₉/3) m P^9`,
   and the small-iterate harmonic-cluster floor `≤ (2 C₉ / 3) m P^9`.
-/

namespace CollatzAnalytic.AutonomousShortcutCycleSyracuseCore

open scoped BigOperators
open Real
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.CycleDistinctnessPackingCore

/-! ## 1. Unconditional `x_min ≥ 7` & Coprime-to-`3` Discharge -/

/-- Any positive periodic `iterShortcut` orbit avoiding `1` attains a cycle minimum `x_min ≥ 7`
satisfying `x_min % 4 = 3` and `x_min % 3 ≠ 0`. -/
theorem nontrivial_shortcut_cycle_xmin_ge_seven {x₀ S : ℕ}
    (hx₀ : 1 ≤ x₀) (hS : 1 ≤ S) (hcyc : iterShortcut S x₀ = x₀)
    (hno1 : ∀ t : ℕ, iterShortcut t x₀ ≠ 1) :
    ∃ x_min : ℕ, 7 ≤ x_min ∧ x_min % 4 = 3 ∧ x_min % 3 ≠ 0 ∧
      iterShortcut S x_min = x_min ∧
      (∀ t : ℕ, x_min ≤ iterShortcut t x_min) ∧
      (∀ t : ℕ, iterShortcut t x_min ≠ 1) := by
  let S_img : Finset ℕ := (Finset.range S).image (fun t => iterShortcut t x₀)
  have hS_ne : S_img.Nonempty :=
    ⟨x₀, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  let x_min : ℕ := S_img.min' hS_ne
  rcases Finset.mem_image.mp (Finset.min'_mem S_img hS_ne) with ⟨t₀, _ht₀, ht_eq⟩
  have hxmin_cyc : iterShortcut S x_min = x_min := by
    dsimp [x_min]; rw [← ht_eq, ← iterShortcut_add, Nat.add_comm t₀ S, iterShortcut_add, hcyc]
  have hxmin_le : ∀ t : ℕ, x_min ≤ iterShortcut t x_min := by
    intro t
    have hmod := iterShortcut_periodic_mod hcyc (t₀ + t)
    have hmem : iterShortcut ((t₀ + t) % S) x₀ ∈ S_img :=
      Finset.mem_image.mpr ⟨(t₀ + t) % S, Finset.mem_range.mpr (Nat.mod_lt _ hS), rfl⟩
    have hle := Finset.min'_le S_img _ hmem
    dsimp [x_min] at hle ⊢
    rw [← ht_eq] at hle ⊢
    rw [← iterShortcut_add, hmod]
    exact hle
  have hxmin_no1 : ∀ t : ℕ, iterShortcut t x_min ≠ 1 := by
    intro t; dsimp [x_min]; rw [← ht_eq, ← iterShortcut_add]; exact hno1 (t₀ + t)
  have hxmin_pos : 1 ≤ x_min := by dsimp [x_min]; rw [← ht_eq]; exact iterShortcut_pos hx₀ t₀
  have hmod2 : x_min % 2 = 1 := by
    by_contra he
    have hev : x_min % 2 = 0 := by omega
    have h1 : iterShortcut 1 x_min = x_min / 2 := by simp [iterShortcut, shortcutStep, hev]
    have hle := hxmin_le 1
    rw [h1] at hle
    omega
  have hmod4 : x_min % 4 = 3 := by
    by_contra hm4
    have hm41 : x_min % 4 = 1 := by omega
    have hne1 : x_min ≠ 1 := hxmin_no1 0
    have hge5 : 5 ≤ x_min := by omega
    have h1 : iterShortcut 1 x_min = (3 * x_min + 1) / 2 := by
      simp [iterShortcut, shortcutStep, show x_min % 2 ≠ 0 by omega]
    have h1ev : iterShortcut 1 x_min % 2 = 0 := by rw [h1]; omega
    have h2 : iterShortcut 2 x_min = (3 * x_min + 1) / 4 := by
      rw [iterShortcut_succ_right, h1]; unfold shortcutStep
      have hev2 : (3 * x_min + 1) / 2 % 2 = 0 := by omega
      simp only [hev2, ↓reduceIte]; omega
    have hle := hxmin_le 2
    rw [h2] at hle
    omega
  have hmod3 : x_min % 3 ≠ 0 := by
    have hstep1 : iterShortcut 1 x_min % 3 ≠ 0 := by
      simp only [iterShortcut, shortcutStep, show x_min % 2 ≠ 0 by omega, ↓reduceIte]; omega
    have hpres : ∀ k : ℕ, iterShortcut (k + 1) x_min % 3 ≠ 0 := by
      intro k; induction k with
      | zero => exact hstep1
      | succ k ih =>
        rw [Nat.add_assoc, iterShortcut_succ_right]; unfold shortcutStep
        split_ifs <;> omega
    have hS_mod := hpres (S - 1)
    rw [show S - 1 + 1 = S by omega, hxmin_cyc] at hS_mod
    exact hS_mod
  exact ⟨x_min, by omega, hmod4, hmod3, hxmin_cyc, hxmin_le, hxmin_no1⟩

/-! ## 2. Autonomous Minimal-Period Syracuse Cycle Extraction -/

/-- Extracts the minimal period `3 ≤ P ≤ S`, odd-visit count `2 ≤ m < P`, injective odd iterates
`x : Fin m → ℕ` coprime to `3` with `7 ≤ x_min ≤ x t`, and `2`-adic exponents `a : Fin m → ℕ`
directly from raw `iterShortcut` periodicity avoiding `1`. -/
theorem minimal_shortcut_cycle_syracuse_extraction {x₀ S : ℕ}
    (hx₀ : 1 ≤ x₀) (hS : 1 ≤ S) (hcyc : iterShortcut S x₀ = x₀)
    (hno1 : ∀ t : ℕ, iterShortcut t x₀ ≠ 1) :
    ∃ (x_min P m : ℕ) (hm : 2 ≤ m) (x a : Fin m → ℕ),
      7 ≤ x_min ∧ m < P ∧ P ≤ S ∧
      Function.Injective x ∧ (∑ t : Fin m, a t) = P ∧
      (∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0 ∧ x_min ≤ x t) ∧
      (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) := by
  rcases nontrivial_shortcut_cycle_xmin_ge_seven hx₀ hS hcyc hno1 with
    ⟨x_min, hx7, hmod4, hmod3, hxmin_cyc, hxmin_le, _⟩
  let Pers : Finset ℕ := (Finset.Icc 1 S).filter (fun p => iterShortcut p x_min = x_min)
  have hPers_ne : Pers.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hS, le_rfl⟩, hxmin_cyc⟩⟩
  let P : ℕ := Pers.min' hPers_ne
  have hP_mem := Finset.mem_filter.mp (Pers.min'_mem hPers_ne)
  have hP_ge1 : 1 ≤ P := (Finset.mem_Icc.mp hP_mem.1).1
  have hP_leS : P ≤ S := (Finset.mem_Icc.mp hP_mem.1).2
  have hP_cyc : iterShortcut P x_min = x_min := hP_mem.2
  have hP_min : ∀ p : ℕ, 1 ≤ p → p < P → iterShortcut p x_min ≠ x_min := by
    intro p hp1 hpP heq
    have hmem : p ∈ Pers := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, le_trans hpP.le hP_leS⟩, heq⟩
    have hle := Pers.min'_le p hmem
    omega
  have hP_ge3 : 3 ≤ P := by
    have hs1 : iterShortcut 1 x_min = (3 * x_min + 1) / 2 := by
      simp [iterShortcut, shortcutStep, show x_min % 2 ≠ 0 by omega]
    have hne1 : iterShortcut 1 x_min ≠ x_min := by omega
    have hs1_odd : iterShortcut 1 x_min % 2 = 1 := by rw [hs1]; omega
    have hs2 : iterShortcut 2 x_min = (3 * iterShortcut 1 x_min + 1) / 2 := by
      rw [iterShortcut_succ_right]; unfold shortcutStep; simp [show iterShortcut 1 x_min % 2 ≠ 0 by omega]
    have hne2 : iterShortcut 2 x_min ≠ x_min := by omega
    by_contra hlt3
    rcases (by omega : P = 1 ∨ P = 2) with hP1eq | hP2eq
    · rw [hP1eq] at hP_cyc; exact hne1 hP_cyc
    · rw [hP2eq] at hP_cyc; exact hne2 hP_cyc
  have hInj_range : Set.InjOn (fun t => iterShortcut t x_min) (Finset.range P) := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
    · exfalso
      have hbad : iterShortcut (t₂ - t₁) x_min = x_min := by
        calc iterShortcut (t₂ - t₁) x_min
            = iterShortcut (t₂ - t₁) (iterShortcut P x_min) := by rw [hP_cyc]
          _ = iterShortcut (P + (t₂ - t₁)) x_min := (iterShortcut_add P (t₂ - t₁) x_min).symm
          _ = iterShortcut ((P - t₁) + t₂) x_min := by congr 1; omega
          _ = iterShortcut (P - t₁) (iterShortcut t₂ x_min) := by rw [Nat.add_comm, iterShortcut_add]
          _ = iterShortcut (P - t₁) (iterShortcut t₁ x_min) := by rw [heq]
          _ = iterShortcut P x_min := by rw [← iterShortcut_add, show t₁ + (P - t₁) = P by omega]
          _ = x_min := hP_cyc
      exact hP_min (t₂ - t₁) (by omega) (by omega) hbad
    · rfl
    · exfalso
      have hbad : iterShortcut (t₁ - t₂) x_min = x_min := by
        calc iterShortcut (t₁ - t₂) x_min
            = iterShortcut (t₁ - t₂) (iterShortcut P x_min) := by rw [hP_cyc]
          _ = iterShortcut (P + (t₁ - t₂)) x_min := (iterShortcut_add P (t₁ - t₂) x_min).symm
          _ = iterShortcut ((P - t₂) + t₁) x_min := by congr 1; omega
          _ = iterShortcut (P - t₂) (iterShortcut t₁ x_min) := by rw [Nat.add_comm, iterShortcut_add]
          _ = iterShortcut (P - t₂) (iterShortcut t₂ x_min) := by rw [heq]
          _ = iterShortcut P x_min := by rw [← iterShortcut_add, show t₂ + (P - t₂) = P by omega]
          _ = x_min := hP_cyc
      exact hP_min (t₁ - t₂) (by omega) (by omega) hbad
  let OddIdx : Finset ℕ := (Finset.range P).filter (fun t => iterShortcut t x_min % 2 = 1)
  let m : ℕ := OddIdx.card
  have h0_mem : 0 ∈ OddIdx :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [iterShortcut]; omega⟩
  have h1_mem : 1 ∈ OddIdx := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    simp only [iterShortcut, shortcutStep, show x_min % 2 ≠ 0 by omega, ↓reduceIte]
    omega
  have hm_ge2 : 2 ≤ m := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ OddIdx := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    simpa [m] using Finset.card_le_card hsub
  have hex_even : ∃ tₑ ∈ Finset.range P, iterShortcut tₑ x_min % 2 = 0 := by
    by_contra hall_odd
    push Not at hall_odd
    have hinc : ∀ k ≤ P, x_min + k ≤ iterShortcut k x_min := by
      intro k hk; induction k with
      | zero => simp [iterShortcut]
      | succ k ih =>
        have hkP : k < P := by omega
        have hkodd : iterShortcut k x_min % 2 = 1 := by
          have := hall_odd k (Finset.mem_range.mpr hkP); omega
        have hkmin : x_min ≤ iterShortcut k x_min := hxmin_le k
        have hstep_eq : iterShortcut (k + 1) x_min = (3 * iterShortcut k x_min + 1) / 2 := by
          rw [iterShortcut_succ_right]; unfold shortcutStep; simp [show iterShortcut k x_min % 2 ≠ 0 by omega]
        have ihk := ih (by omega)
        rw [hstep_eq]; omega
    have hP_lt := hinc P le_rfl
    rw [hP_cyc] at hP_lt
    omega
  have hm_lt_P : m < P := by
    rcases hex_even with ⟨tₑ, htₑ, hte_ev⟩
    have hsub : OddIdx ⊂ Finset.range P :=
      (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
        ⟨tₑ, htₑ, fun hm => by have := (Finset.mem_filter.mp hm).2; omega⟩
    simpa [m] using Finset.card_lt_card hsub
  let idx : Fin m ↪o ℕ := OddIdx.orderEmbOfFin rfl
  have hidx_mem : ∀ j : Fin m, idx j ∈ OddIdx := fun j => Finset.orderEmbOfFin_mem OddIdx rfl j
  have hidx_lt_P : ∀ j : Fin m, idx j < P := fun j =>
    Finset.mem_range.mp (Finset.mem_filter.mp (hidx_mem j)).1
  have hidx_zero : idx ⟨0, by omega⟩ = 0 := by
    have hle0 : idx ⟨0, by omega⟩ ≤ 0 := by
      have hm_eq := Finset.orderEmbOfFin_zero (s := OddIdx) rfl (by omega)
      have h0le := Finset.min'_le OddIdx 0 h0_mem
      rw [← hm_eq] at h0le
      exact h0le
    omega
  let nextIdx : Fin m → ℕ := fun j => if h : j.1 + 1 < m then idx ⟨j.1 + 1, h⟩ else P
  let x : Fin m → ℕ := fun j => iterShortcut (idx j) x_min
  let a : Fin m → ℕ := fun j => nextIdx j - idx j
  have hidx_lt_next : ∀ j : Fin m, idx j < nextIdx j := by
    intro j; dsimp [nextIdx]; split_ifs with h
    · exact idx.strictMono (Fin.mk_lt_mk.mpr (by omega))
    · exact hidx_lt_P j
  have ha_ge1 : ∀ j : Fin m, 1 ≤ a j := fun j => by dsimp [a]; have := hidx_lt_next j; omega
  have ha_sum : ∑ j : Fin m, a j = P := by
    let fZ : ℕ → ℤ := fun j => if h : j < m then (idx ⟨j, h⟩ : ℤ) else (P : ℤ)
    have hfZ0 : fZ 0 = 0 := by
      dsimp [fZ]; split_ifs <;> [exact_mod_cast hidx_zero; omega]
    have hfZm : fZ m = P := by dsimp [fZ]; simp
    have hterm : ∀ j : Fin m, (a j : ℤ) = fZ (j.1 + 1) - fZ j.1 := by
      intro j
      have hlt := hidx_lt_next j
      have hj2 : j.1 < m := j.2
      dsimp [a, nextIdx, fZ] at hlt ⊢
      simp only [hj2, ↓reduceIte]
      by_cases h1 : j.1 + 1 < m
      · simp only [h1, ↓reduceDIte] at hlt ⊢; omega
      · simp only [h1, ↓reduceDIte] at hlt ⊢; omega
    have hsumZ : (∑ j : Fin m, (a j : ℤ)) = (P : ℤ) := by
      calc ∑ j : Fin m, (a j : ℤ)
          = ∑ j : Fin m, (fZ (j.1 + 1) - fZ j.1) := Finset.sum_congr rfl fun j _ => hterm j
        _ = ∑ j ∈ Finset.range m, (fZ (j + 1) - fZ j) :=
            Fin.sum_univ_eq_sum_range (fun j => fZ (j + 1) - fZ j) m
        _ = fZ m - fZ 0 := Finset.sum_range_sub fZ m
        _ = P := by rw [hfZm, hfZ0, sub_zero]
    exact_mod_cast hsumZ
  have hx_inj : Function.Injective x := by
    intro j₁ j₂ heq
    have h1 : idx j₁ ∈ (Finset.range P : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_range.mpr (hidx_lt_P j₁))
    have h2 : idx j₂ ∈ (Finset.range P : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_range.mpr (hidx_lt_P j₂))
    exact idx.injective (hInj_range h1 h2 heq)
  have hall_mod3 : ∀ t : ℕ, iterShortcut t x_min % 3 ≠ 0 := by
    intro t; induction t with
    | zero => simpa [iterShortcut] using hmod3
    | succ k ih => rw [iterShortcut_succ_right]; unfold shortcutStep; split_ifs <;> omega
  have hx_props : ∀ j : Fin m, x j % 2 = 1 ∧ x j % 3 ≠ 0 ∧ x_min ≤ x j := fun j =>
    ⟨(Finset.mem_filter.mp (hidx_mem j)).2, hall_mod3 (idx j), hxmin_le (idx j)⟩
  have hmid_even : ∀ j : Fin m, ∀ s : ℕ, idx j < s → s < nextIdx j → iterShortcut s x_min % 2 = 0 := by
    intro j s hgt hlt
    have hsP : s < P := by
      dsimp [nextIdx] at hlt; split_ifs at hlt with h
      · exact lt_trans hlt (hidx_lt_P ⟨j.1 + 1, h⟩)
      · exact hlt
    by_contra hne
    have hs_mem : s ∈ OddIdx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsP, by omega⟩
    have himg : Finset.univ.image idx = OddIdx :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun k _ => hidx_mem k)
        (by rw [Finset.card_image_of_injective _ idx.injective, Finset.card_fin])
    rw [← himg] at hs_mem
    rcases Finset.mem_image.mp hs_mem with ⟨k, _, hkeq⟩
    have hjk : j.1 < k.1 :=
      Fin.lt_def.mp ((idx.strictMono.lt_iff_lt).mp (by rw [hkeq]; exact hgt))
    dsimp [nextIdx] at hlt
    split_ifs at hlt with hj1
    · have hk_ge : j.1 + 1 ≤ k.1 := by omega
      have hle_idx : idx ⟨j.1 + 1, hj1⟩ ≤ idx k := idx.monotone (Fin.mk_le_mk.mpr hk_ge)
      omega
    · omega
  have hstep_syr : ∀ j : Fin m,
      2 ^ (a j) * x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x j + 1 := by
    intro j
    have h1_eq : 2 * iterShortcut (idx j + 1) x_min = 3 * x j + 1 := by
      have hj_odd : x j % 2 = 1 := (hx_props j).1
      have hs : iterShortcut (idx j + 1) x_min = (3 * x j + 1) / 2 := by
        rw [iterShortcut_succ_right]; change shortcutStep (x j) = (3 * x j + 1) / 2
        unfold shortcutStep; simp [show x j % 2 ≠ 0 by omega]
      rw [hs]; omega
    have heven_tail : ∀ u s : ℕ, (∀ r < u, iterShortcut (s + r) x_min % 2 = 0) →
        2 ^ u * iterShortcut (s + u) x_min = iterShortcut s x_min := by
      intro u; induction u with
      | zero => intro s _; simp
      | succ u ih =>
        intro s hev
        have hs0 : iterShortcut s x_min % 2 = 0 := hev 0 (by omega)
        have hs1 : iterShortcut (s + 1) x_min = iterShortcut s x_min / 2 := by
          rw [iterShortcut_succ_right]; unfold shortcutStep; simp [hs0]
        have iht := ih (s + 1) (fun r hr => by rw [Nat.add_assoc]; exact hev (1 + r) (by omega))
        rw [show s + (u + 1) = (s + 1) + u by omega, pow_succ', mul_assoc, iht, hs1]
        omega
    have htail := heven_tail (a j - 1) (idx j + 1) (fun r hr => by
      have hlt_n : idx j + 1 + r < nextIdx j := by dsimp [a] at hr ⊢; omega
      exact hmid_even j (idx j + 1 + r) (by omega) hlt_n)
    have htnext_eq : idx j + 1 + (a j - 1) = nextIdx j := by
      have ha1 := ha_ge1 j; dsimp [a] at ha1 ⊢; have := hidx_lt_next j; omega
    have hxnext_eq : iterShortcut (nextIdx j) x_min = x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      dsimp [nextIdx, x]; split_ifs with h
      · exact congrArg (fun k => iterShortcut (idx k) x_min) (Fin.ext (Nat.mod_eq_of_lt h).symm)
      · have hmod0 : (j.1 + 1) % m = 0 := by
          rw [show j.1 + 1 = m by omega, Nat.mod_self]
        rw [show (⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ from Fin.ext hmod0,
          hidx_zero, iterShortcut, hP_cyc]
    calc 2 ^ (a j) * x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
        = 2 * (2 ^ (a j - 1) * iterShortcut (nextIdx j) x_min) := by
            rw [hxnext_eq, ← mul_assoc, ← pow_succ', show a j - 1 + 1 = a j by have := ha_ge1 j; omega]
      _ = 2 * iterShortcut (idx j + 1) x_min := by
            rw [← htnext_eq, htail]
      _ = 3 * x j + 1 := h1_eq
  exact ⟨x_min, P, m, hm_ge2, x, a, hx7, hm_lt_P, hP_leS, hx_inj, ha_sum, hx_props, hstep_syr⟩

/-! ## 3. Autonomous `c = 1` Packing & Coupled `κ = 9` Harmonic-Cluster Vise (`Novel N19`) -/

/-- **Autonomous Shortcut-Cycle Packing & Harmonic-Cluster Vise (`Track 29C` + `Novel N19`):**
from raw `iterShortcut` periodicity avoiding `1`, discharges `7 ≤ x_min`, extracts `(m, x, a)`,
and couples the `x_min`-free `c = 1` packing ceiling `2^P ≤ 3^m (1 + 3m/4)^(1/9)` with the `κ = 9`
total harmonic lower bound `3 / (C₉ * P^9) ≤ ∑ 1 / x_t`, the minimum cap `x_min - 3 ≤ (C₉/3) m P^9`,
and the small-iterate harmonic-cluster floor on `x_t ≤ (2 C₉ / 3) m P^9`. -/
theorem autonomous_shortcut_cycle_packing_and_harmonic_cluster_vise :
    ∃ C₉ : ℝ, 0 < C₉ ∧ ∀ {x₀ S : ℕ}, 1 ≤ x₀ → 1 ≤ S →
      iterShortcut S x₀ = x₀ → (∀ t : ℕ, iterShortcut t x₀ ≠ 1) →
      ∃ (x_min P m : ℕ) (_hm : 2 ≤ m) (x a : Fin m → ℕ),
        7 ≤ x_min ∧ m < P ∧ P ≤ S ∧
        Function.Injective x ∧ (∑ t : Fin m, a t) = P ∧
        (∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0 ∧ x_min ≤ x t) ∧
        (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) ∧
        ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤
          (1 / 9 : ℝ) * Real.log (1 + 3 * (m : ℝ) / ((x_min : ℝ) - 3))) ∧
        ((2 : ℝ) ^ P ≤ (3 : ℝ) ^ m * (1 + 3 * (m : ℝ) / 4) ^ ((1 : ℝ) / 9)) ∧
        (3 / (C₉ * (P : ℝ) ^ (9 : ℕ)) ≤ ∑ t : Fin m, (1 / (x t : ℝ))) ∧
        ((x_min : ℝ) - 3 ≤ (C₉ / 3) * (m : ℝ) * (P : ℝ) ^ (9 : ℕ)) ∧
        (3 / (2 * C₉ * (P : ℝ) ^ (9 : ℕ)) ≤
          ∑ t ∈ Finset.univ.filter (fun t : Fin m =>
            (x t : ℝ) ≤ (2 * C₉ / 3) * (m : ℝ) * (P : ℝ) ^ (9 : ℕ)), (1 / (x t : ℝ))) := by
  rcases linear_form_two_log_kappa9_unconditional with ⟨C₉, hκ, hC9_pos, hmeas⟩
  refine ⟨C₉, hC9_pos, fun {x₀ S} hx₀ hS hcyc hno1 => ?_⟩
  rcases minimal_shortcut_cycle_syracuse_extraction hx₀ hS hcyc hno1 with
    ⟨x_min, P, m, hm, x, a, hx7, hmP, hPS, hx_inj, ha_sum, hx_props, hstep⟩
  have hm1 : 1 ≤ m := by omega
  have hx5 : 5 ≤ x_min := by omega
  have hP1 : 1 ≤ P := by omega
  have hx1 : ∀ t : Fin m, 1 ≤ x t := fun t => by have := (hx_props t).2.2; omega
  have hodd : ∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0 := fun t =>
    ⟨(hx_props t).1, (hx_props t).2.1⟩
  have hmin : ∀ t : Fin m, x_min ≤ x t := fun t => (hx_props t).2.2
  have hlog_id := syracuse_c1_log_identity hm1 x a hx1 hstep
  rw [ha_sum] at hlog_id
  have hpack := distinct_odd_coprime3_inj_log_packing hm1 hx5 x hx_inj hodd hmin
  have hlog_pack : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤
      (1 / 9 : ℝ) * Real.log (1 + 3 * (m : ℝ) / ((x_min : ℝ) - 3)) :=
    hlog_id ▸ hpack
  have hxminR4 : (4 : ℝ) ≤ (x_min : ℝ) - 3 := by
    have : (7 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hx7
    linarith
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_4 : (1 / 9 : ℝ) * Real.log (1 + 3 * (m : ℝ) / ((x_min : ℝ) - 3)) ≤
      (1 / 9 : ℝ) * Real.log (1 + 3 * (m : ℝ) / 4) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
    gcongr
  have hceil_4 : (2 : ℝ) ^ P ≤ (3 : ℝ) ^ m * (1 + 3 * (m : ℝ) / 4) ^ ((1 : ℝ) / 9) := by
    have hlog_bd : Real.log ((2 : ℝ) ^ P / (3 : ℝ) ^ m) ≤
        Real.log ((1 + 3 * (m : ℝ) / 4) ^ ((1 : ℝ) / 9)) := by
      rw [Real.log_div (pow_pos (by norm_num) P).ne' (pow_pos (by norm_num) m).ne',
        Real.log_pow, Real.log_pow, Real.log_rpow (by positivity)]
      linarith
    have hdiv_le : (2 : ℝ) ^ P / (3 : ℝ) ^ m ≤ (1 + 3 * (m : ℝ) / 4) ^ ((1 : ℝ) / 9) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_bd
    simpa only [mul_comm ((3 : ℝ) ^ m) _] using (div_le_iff₀ (pow_pos (by norm_num) m)).mp hdiv_le
  have hdiff_pos : 0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    have hterms : ∀ t : Fin m, 0 < Real.log (1 + 1 / (3 * (x t : ℝ))) := fun t => by
      have hxpos : (0 : ℝ) < (x t : ℝ) := by exact_mod_cast hx1 t
      exact Real.log_pos (lt_add_of_pos_right 1 (by positivity))
    rw [hlog_id]
    exact Finset.sum_pos (fun t _ => hterms t) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmeas_P := hmeas P m hP1 hmP.le
  rw [abs_of_pos hdiff_pos] at hmeas_P
  have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hdiff_lb : 1 / (C₉ * (P : ℝ) ^ (9 : ℕ)) ≤ (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    have hden_pos : 0 < C₉ * (P : ℝ) ^ (9 : ℝ) := by positivity
    rw [show (P : ℝ) ^ (9 : ℕ) = (P : ℝ) ^ (9 : ℝ) by norm_cast]
    exact (div_le_iff₀ hden_pos).mpr (by linarith)
  have hlog_sum_le : ∑ t : Fin m, Real.log (1 + 1 / (3 * (x t : ℝ))) ≤
      (1 / 3 : ℝ) * ∑ t : Fin m, (1 / (x t : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hxpos : (0 : ℝ) < (x t : ℝ) := by exact_mod_cast hx1 t
    have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (x t : ℝ)))
    have heq : (1 / 3 : ℝ) * (1 / (x t : ℝ)) = 1 / (3 * (x t : ℝ)) := by ring
    linarith
  have hharm_lb : 3 / (C₉ * (P : ℝ) ^ (9 : ℕ)) ≤ ∑ t : Fin m, (1 / (x t : ℝ)) := by
    have h3eq : 3 / (C₉ * (P : ℝ) ^ (9 : ℕ)) = 3 * (1 / (C₉ * (P : ℝ) ^ (9 : ℕ))) := by ring
    linarith [h3eq, hlog_id, hdiff_lb, hlog_sum_le]
  have hxmin_cap : (x_min : ℝ) - 3 ≤ (C₉ / 3) * (m : ℝ) * (P : ℝ) ^ (9 : ℕ) := by
    have hxmin_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast (by omega : 0 < x_min)
    have hsum_ub : ∑ t : Fin m, (1 / (x t : ℝ)) ≤ (m : ℝ) / (x_min : ℝ) := by
      calc ∑ t : Fin m, (1 / (x t : ℝ))
          ≤ ∑ _t : Fin m, (1 / (x_min : ℝ)) := by
            refine Finset.sum_le_sum fun t _ => one_div_le_one_div_of_le hxmin_pos ?_
            exact_mod_cast hmin t
        _ = (m : ℝ) / (x_min : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    have hrec : 3 / (C₉ * (P : ℝ) ^ (9 : ℕ)) ≤ (m : ℝ) / (x_min : ℝ) := hharm_lb.trans hsum_ub
    have hx_le : (x_min : ℝ) ≤ (C₉ / 3) * (m : ℝ) * (P : ℝ) ^ (9 : ℕ) := by
      have hmul := (div_le_div_iff₀ (by positivity : 0 < C₉ * (P : ℝ) ^ (9 : ℕ)) hxmin_pos).mp hrec
      nlinarith
    linarith
  have hcluster_lb : 3 / (2 * C₉ * (P : ℝ) ^ (9 : ℕ)) ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin m =>
        (x t : ℝ) ≤ (2 * C₉ / 3) * (m : ℝ) * (P : ℝ) ^ (9 : ℕ)), (1 / (x t : ℝ)) := by
    let Small := Finset.univ.filter (fun t : Fin m =>
      (x t : ℝ) ≤ (2 * C₉ / 3) * (m : ℝ) * (P : ℝ) ^ (9 : ℕ))
    let Big := Finset.univ.filter (fun t : Fin m =>
      ¬ ((x t : ℝ) ≤ (2 * C₉ / 3) * (m : ℝ) * (P : ℝ) ^ (9 : ℕ)))
    have hsplit : ∑ t : Fin m, (1 / (x t : ℝ)) =
        (∑ t ∈ Small, (1 / (x t : ℝ))) + (∑ t ∈ Big, (1 / (x t : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ (fun t : Fin m => (1 / (x t : ℝ)))).symm
    have hbig_ub : ∑ t ∈ Big, (1 / (x t : ℝ)) ≤ 3 / (2 * C₉ * (P : ℝ) ^ (9 : ℕ)) := by
      have hterm : ∀ t ∈ Big, (1 / (x t : ℝ)) ≤ 3 / (2 * C₉ * (m : ℝ) * (P : ℝ) ^ (9 : ℕ)) := by
        intro t ht
        have hgt : (2 * C₉ / 3) * (m : ℝ) * (P : ℝ) ^ (9 : ℕ) < (x t : ℝ) := by
          have := (Finset.mem_filter.mp ht).2; linarith
        have heq : 3 / (2 * C₉ * (m : ℝ) * (P : ℝ) ^ (9 : ℕ)) =
            1 / ((2 * C₉ / 3) * (m : ℝ) * (P : ℝ) ^ (9 : ℕ)) := by
          field_simp [hC9_pos.ne', hmR_pos.ne', hPposR.ne']
        rw [heq]
        exact one_div_le_one_div_of_le (by positivity) hgt.le
      calc ∑ t ∈ Big, (1 / (x t : ℝ))
          ≤ ∑ _t ∈ Big, (3 / (2 * C₉ * (m : ℝ) * (P : ℝ) ^ (9 : ℕ))) := Finset.sum_le_sum hterm
        _ = (Big.card : ℝ) * (3 / (2 * C₉ * (m : ℝ) * (P : ℝ) ^ (9 : ℕ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (3 / (2 * C₉ * (m : ℝ) * (P : ℝ) ^ (9 : ℕ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast le_trans (Finset.card_filter_le Finset.univ _) (by simp)
        _ = 3 / (2 * C₉ * (P : ℝ) ^ (9 : ℕ)) := by
            field_simp [hC9_pos.ne', hmR_pos.ne', hPposR.ne']
    have heq2 : 3 / (C₉ * (P : ℝ) ^ (9 : ℕ)) =
        3 / (2 * C₉ * (P : ℝ) ^ (9 : ℕ)) + 3 / (2 * C₉ * (P : ℝ) ^ (9 : ℕ)) := by ring
    linarith
  exact ⟨x_min, P, m, hm, x, a, hx7, hmP, hPS, hx_inj, ha_sum, hx_props, hstep,
    hlog_pack, hceil_4, hharm_lb, hxmin_cap, hcluster_lb⟩

end CollatzAnalytic.AutonomousShortcutCycleSyracuseCore

-- APAF Bioinformatics | AutonomousShortcutCycleSyracuseCore.lean | Approved | 2026-12-10
