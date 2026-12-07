/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.Tier3ASharpenedFrontierAndSyracuseLock
import CollatzAnalytic.BidirectionalCrtViseCore
import CollatzAnalytic.BidirectionalEntropyHeight
import CollatzAnalytic.DiscrepancyRepetitionPinchAndMultiDefectCycles

/-!
# Campaign 17 Stage 1 (Module 1): Polynomial-Box Forward-Syracuse Discrepancy Lock

Bridges the forward Syracuse `ZMod (3 ^ m)` operator `forwardSyrZMod` to the integer shortcut
cycle discrepancy and distinctness-ceiling machinery without circularity:

1. **`forwardSyrZMod_rotate_step_congr`:**
   For any halving tuple `ks : List ℕ` (`m = ks.length ≥ 1`), the cyclic-rotation residues
   `z_t = forwardSyrZMod m (ks.rotate t) 0` satisfy
   `(2 : ZMod (3 ^ m)) ^ (ks.getD (t % m) 0) * z_{t + 1} = 3 * z_t + 1`.
2. **`poly_box_divisibility_forces_integer_cycle`:**
   If every rotated residue `R_t = (forwardSyrZMod m (ks.rotate t) 0).val` lies in `[3, B]`
   with `2 ^ k_t ∣ (3 * R_t + 1)` and `B * (3 * B + 1) < 3 ^ m`, then the residues collapse
   to an exact integer Syracuse cycle `2 ^ k_t * R_{(t + 1) % m} = 3 * R_t + 1`, yielding a
   periodic shortcut orbit `iterShortcut ks.sum (R 0) = R 0` bounded strictly below `2 * B`,
   preserving primitivity when `ks` is rotation-primitive, and capping `k_t ≤ Nat.log 2 (3 * B + 1)`.
3. **`poly_box_two_sided_log_discrepancy_and_no_repeat`:**
   For any primitive positive periodic shortcut cycle `(S, x₀)` bounded strictly below `2 * B`
   (`B ≥ 2`), proves:
   - Two-sided logarithmic prefix discrepancy
     `prefixWordDiscrepancy (parityVec S x₀) (2 * (Nat.log 3 (2 * B + 2) + 1))`.
   - Tight `7 * Δ`-free distinctness ceiling: for `n₀ = Nat.log 2 (2 * B) + 1`,
     `cyclicFactorComplexity (parityVec S x₀) n₀ = S` (every length-`n₀` cyclic factor is unique).
-/

namespace CollatzAnalytic.SyracusePolyBoxDiscrepancyLock

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.DiscrepancyRepetitionPinch
open CollatzAnalytic.Tier3ASharpenedFrontierAndSyracuseLock

/-! ## 1. Modular Rotation Congruence for `forwardSyrZMod` -/

private lemma polyBox_forwardSyrZMod_append (N : ℕ) (l₁ l₂ : List ℕ) (u : ZMod (3 ^ N)) :
    forwardSyrZMod N (l₁ ++ l₂) u = forwardSyrZMod N l₂ (forwardSyrZMod N l₁ u) := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.cons_append, forwardSyrZMod]
    exact ih _

private lemma polyBox_two_pow_isUnit (K N : ℕ) : IsUnit ((2 : ZMod (3 ^ N)) ^ K) := by
  have hcop : Nat.Coprime (2 ^ K) (3 ^ N) := Nat.Coprime.pow K N (by decide)
  have heq : ((2 : ZMod (3 ^ N)) ^ K) = ((2 ^ K : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
  rw [heq]
  exact (ZMod.isUnit_iff_coprime (2 ^ K) (3 ^ N)).mpr hcop

private lemma polyBox_rotate_one_cons (b : ℕ) (rest : List ℕ) :
    (b :: rest).rotate 1 = rest ++ [b] := by
  cases rest with
  | nil => simp [List.rotate]
  | cons c cs =>
    simp [List.rotate, Nat.mod_eq_of_lt (by omega : 1 < cs.length + 2)]

private lemma polyBox_rotate_head_getD (ks : List ℕ) (t : ℕ) (hm : 1 ≤ ks.length) :
    ∃ rest : List ℕ,
      ks.rotate t = ks.getD (t % ks.length) 0 :: rest ∧
      ks.rotate (t + 1) = rest ++ [ks.getD (t % ks.length) 0] ∧
      rest.length + 1 = ks.length := by
  have hlen : (ks.rotate t).length = ks.length := List.length_rotate ks t
  cases hrot : ks.rotate t with
  | nil =>
    rw [hrot] at hlen
    simp at hlen
    omega
  | cons b rest =>
    have hb : b = ks.getD (t % ks.length) 0 := by
      have hpos : 0 < ks.length := by omega
      have hmod_lt : t % ks.length < ks.length := Nat.mod_lt _ hpos
      have h0 : (ks.rotate t)[0]'(by rw [hrot]; simp) = b := by simp [hrot]
      have hget : (ks.rotate t)[0]'(by rw [hlen]; omega) =
          ks[(0 + t) % ks.length]'(Nat.mod_lt _ hpos) :=
        List.getElem_rotate ks t 0 (by rw [hlen]; omega)
      have hgetD : ks.getD (t % ks.length) 0 = ks[t % ks.length]'hmod_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod_lt]; rfl
      calc b = (ks.rotate t)[0]'(by rw [hlen]; omega) := h0.symm
        _ = ks[(0 + t) % ks.length]'(Nat.mod_lt _ hpos) := hget
        _ = ks[t % ks.length]'hmod_lt := by simp
        _ = ks.getD (t % ks.length) 0 := hgetD.symm
    subst hb
    refine ⟨rest, rfl, ?_, ?_⟩
    · rw [← List.rotate_rotate, hrot, polyBox_rotate_one_cons]
    · rw [hrot, List.length_cons] at hlen
      exact hlen

/-- **Principal Declaration 1 (`forwardSyrZMod_rotate_step_congr`):**
For any non-empty halving tuple `ks : List ℕ` (`m = ks.length ≥ 1`) and any `t : ℕ`,
the rotated forward-Syracuse residues `z_t = forwardSyrZMod m (ks.rotate t) 0` satisfy
`(2 : ZMod (3 ^ m)) ^ (ks.getD (t % m) 0) * z_{t + 1} = 3 * z_t + 1`. -/
theorem forwardSyrZMod_rotate_step_congr (ks : List ℕ) (hm : 1 ≤ ks.length) (t : ℕ) :
    let m := ks.length
    let k_t := ks.getD (t % m) 0
    (2 : ZMod (3 ^ m)) ^ k_t * forwardSyrZMod m (ks.rotate (t + 1)) 0 =
      3 * forwardSyrZMod m (ks.rotate t) 0 + 1 := by
  dsimp only
  set m := ks.length
  set k_t := ks.getD (t % m) 0
  rcases polyBox_rotate_head_getD ks t hm with ⟨rest, hrot_t, hrot_succ, hrest_len⟩
  have hlen_app : m ≤ (rest ++ [k_t]).length := by
    simp [hrest_len, m]
  set step0 : ZMod (3 ^ m) := ((2 : ZMod (3 ^ m)) ^ k_t)⁻¹ * (3 * (0 : ZMod (3 ^ m)) + 1)
  have herase : forwardSyrZMod m (rest ++ [k_t]) 0 = forwardSyrZMod m (rest ++ [k_t]) step0 :=
    (forward_syracuse_foil_separation_f1_f2.1 m (rest ++ [k_t]) hlen_app step0).symm
  have hstep_eq : forwardSyrZMod m (ks.rotate (t + 1)) 0 =
      ((2 : ZMod (3 ^ m)) ^ k_t)⁻¹ * (3 * forwardSyrZMod m (ks.rotate t) 0 + 1) := by
    rw [hrot_succ, herase, polyBox_forwardSyrZMod_append]
    simp only [forwardSyrZMod, hrot_t, step0, k_t, m]
  rw [hstep_eq, ← mul_assoc]
  have hu : IsUnit ((2 : ZMod (3 ^ m)) ^ k_t) := polyBox_two_pow_isUnit k_t m
  rw [ZMod.mul_inv_of_unit _ hu, one_mul]

/-! ## 2. Polynomial-Box Divisibility Collapse to Exact Integer Cycles -/

private lemma polyBox_even_pow_shortcut :
    ∀ (k y : ℕ), iterShortcut k (2 ^ k * y) = y ∧
      (∀ j ≤ k, iterShortcut j (2 ^ k * y) = 2 ^ (k - j) * y)
  | 0, y => by
    refine ⟨by simp [iterShortcut], fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp [iterShortcut]
  | k + 1, y => by
    have h2 : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by rw [pow_succ']; ring
    have hev : (2 ^ (k + 1) * y) % 2 = 0 := by rw [h2]; omega
    have hst : shortcutStep (2 ^ (k + 1) * y) = 2 ^ k * y := by
      unfold shortcutStep
      simp only [hev, ↓reduceIte]
      rw [h2]
      omega
    rcases polyBox_even_pow_shortcut k y with ⟨hi, hstep⟩
    refine ⟨by rw [iterShortcut, hst, hi], fun j hj => ?_⟩
    cases j with
    | zero => simp [iterShortcut]
    | succ j' =>
      rw [iterShortcut, hst]
      have hj' : j' ≤ k := by omega
      simpa [show k + 1 - (j' + 1) = k - j' by omega] using hstep j' hj'

private lemma polyBox_one_syracuse_block {x y k : ℕ}
    (hk : 1 ≤ k) (hodd : x % 2 = 1) (heq : 2 ^ k * y = 3 * x + 1) :
    iterShortcut k x = y ∧
    (∀ j, 1 ≤ j → j < k → iterShortcut j x = 2 ^ (k - j) * y) ∧
    (∀ j < k, iterShortcut j x ≤ max x ((3 * x + 1) / 2)) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have h2mul : 3 * x + 1 = 2 * (2 ^ (k - 1) * y) := by
    calc 3 * x + 1 = 2 ^ k * y := heq.symm
      _ = 2 ^ ((k - 1) + 1) * y := by rw [← hk_eq]
      _ = 2 * (2 ^ (k - 1) * y) := by rw [pow_succ']; ring
  have hst : shortcutStep x = 2 ^ (k - 1) * y := by
    unfold shortcutStep
    have hne : x % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega
  rcases polyBox_even_pow_shortcut (k - 1) y with ⟨hi, hstep⟩
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hk_eq]
    rw [iterShortcut, hst, hi]
  · intro j hj1 hjk
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [iterShortcut, hst]
    have hj' : j' ≤ k - 1 := by omega
    simpa [show k - 1 - j' = k - (j' + 1) by omega] using hstep j' hj'
  · intro j hjk
    cases j with
    | zero =>
      simp only [iterShortcut]
      exact le_max_left _ _
    | succ j' =>
      rw [iterShortcut, hst]
      have hj' : j' ≤ k - 1 := by omega
      rw [hstep j' hj']
      have hle_pow : 2 ^ (k - 1 - j') * y ≤ 2 ^ (k - 1) * y :=
        Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) (by omega))
      have hhalf : 2 ^ (k - 1) * y = (3 * x + 1) / 2 := by omega
      rw [hhalf] at hle_pow
      exact le_trans hle_pow (le_max_right _ _)

private lemma polyBox_rotate_mod (ks : List ℕ) (t : ℕ) :
    ks.rotate (t % ks.length) = ks.rotate t :=
  List.rotate_mod ks t

private lemma polyBox_list_rotate_eq_of_getD {ks : List ℕ} {r : ℕ}
    (h : ∀ j < ks.length, ks.getD ((r + j) % ks.length) 0 = ks.getD j 0) :
    ks.rotate r = ks := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hpos : 0 < ks.length := by omega
    have hmod_lt : (j + r) % ks.length < ks.length := Nat.mod_lt _ hpos
    have hrot : (ks.rotate r)[j]'hj1 = ks[(j + r) % ks.length]'hmod_lt :=
      List.getElem_rotate ks r j hj1
    rw [hrot]
    have h1 := h j hj2
    have hidx : (r + j) % ks.length = (j + r) % ks.length := by rw [add_comm]
    rw [hidx] at h1
    have hL : ks.getD ((j + r) % ks.length) 0 = ks[(j + r) % ks.length]'hmod_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod_lt]
    have hR : ks.getD j 0 = ks[j]'hj2 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
    rw [← hL, ← hR]
    exact h1

private lemma polyBox_exact_step_determines_k {x y₁ y₂ k₁ k₂ : ℕ}
    (hy1 : y₁ % 2 = 1) (hy2 : y₂ % 2 = 1)
    (heq1 : 2 ^ k₁ * y₁ = 3 * x + 1) (heq2 : 2 ^ k₂ * y₂ = 3 * x + 1) :
    k₁ = k₂ ∧ y₁ = y₂ := by
  have heq : 2 ^ k₁ * y₁ = 2 ^ k₂ * y₂ := heq1.trans heq2.symm
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | heqk | hgt
    · exfalso
      have hdiv : 2 ^ (k₂ - k₁) * y₂ = y₁ := by
        have h1 : 2 ^ k₁ * (2 ^ (k₂ - k₁) * y₂) = 2 ^ k₁ * y₁ := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1
      have h2 : 2 ∣ 2 ^ (k₂ - k₁) := dvd_pow_self 2 (by omega)
      rcases h2 with ⟨q, hq⟩
      rw [hq, mul_assoc] at hdiv
      omega
    · exact heqk
    · exfalso
      have hdiv : 2 ^ (k₁ - k₂) * y₁ = y₂ := by
        have h1 : 2 ^ k₂ * (2 ^ (k₁ - k₂) * y₁) = 2 ^ k₂ * y₂ := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le, heq.symm]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1
      have h2 : 2 ∣ 2 ^ (k₁ - k₂) := dvd_pow_self 2 (by omega)
      rcases h2 with ⟨q, hq⟩
      rw [hq, mul_assoc] at hdiv
      omega
  subst hk
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) heq⟩

private lemma polyBox_take_sum_succ {ks : List ℕ} {r : ℕ} (hr : r < ks.length) :
    (ks.take (r + 1)).sum = (ks.take r).sum + ks.getD r 0 := by
  have htake : ks.take (r + 1) = ks.take r ++ [ks.getD r 0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hr]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
  rw [htake, List.sum_append, List.sum_singleton]

private lemma polyBox_take_sum_lt_all {ks : List ℕ} (hk_pos : ∀ k ∈ ks, 1 ≤ k) :
    ∀ r ≤ ks.length,
      (∀ t < r, (ks.take t).sum < (ks.take r).sum) := by
  intro r hr t ht
  induction r with
  | zero => omega
  | succ r' ih =>
    have hkr : 1 ≤ ks.getD r' 0 := by
      have hmem : ks[r']'(by omega) ∈ ks := List.getElem_mem (by omega)
      have hget : ks.getD r' 0 = ks[r']'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r' < ks.length)]
      rw [hget]
      exact hk_pos _ hmem
    rw [polyBox_take_sum_succ (by omega)]
    by_cases htr : t = r'
    · subst htr; omega
    · have hlt := ih (by omega) (by omega)
      omega

/-- **Principal Declaration 2 (`poly_box_divisibility_forces_integer_cycle`):**
If `ks : List ℕ` (`m = ks.length ≥ 1`, all `k ∈ ks` satisfy `1 ≤ k`) has every rotated forward
residue `R t = (forwardSyrZMod m (ks.rotate t) 0).val` lying in `[3, B]` with
`2 ^ (ks.getD t 0) ∣ (3 * R t + 1)` and `B * (3 * B + 1) < 3 ^ m`, then:
1. Exact integer Syracuse step: `2 ^ (ks.getD t 0) * R ((t + 1) % m) = 3 * R t + 1` for all `t < m`.
2. Periodic shortcut orbit: `iterShortcut ks.sum (R 0) = R 0`.
3. Strict polynomial-box ceiling: `∀ s < ks.sum, iterShortcut s (R 0) < 2 * B`.
4. Halving exponent ceiling: `∀ t < m, ks.getD t 0 ≤ Nat.log 2 (3 * B + 1)`.
5. Primitivity transfer: if `∀ r, 1 ≤ r → r < m → ks.rotate r ≠ ks`, then
   `∀ p, 1 ≤ p → p < ks.sum → iterShortcut p (R 0) ≠ R 0`. -/
theorem poly_box_divisibility_forces_integer_cycle
    (ks : List ℕ) (B : ℕ) (hm : 1 ≤ ks.length)
    (hk_pos : ∀ k ∈ ks, 1 ≤ k)
    (hR_box : ∀ t < ks.length,
      let R := (forwardSyrZMod ks.length (ks.rotate t) 0).val
      3 ≤ R ∧ R ≤ B ∧ 2 ^ (ks.getD t 0) ∣ (3 * R + 1))
    (hB_lt : B * (3 * B + 1) < 3 ^ ks.length) :
    let m := ks.length
    let R : ℕ → ℕ := fun t => (forwardSyrZMod m (ks.rotate t) 0).val
    (∀ t < m, 2 ^ (ks.getD t 0) * R ((t + 1) % m) = 3 * R t + 1) ∧
    iterShortcut ks.sum (R 0) = R 0 ∧
    (∀ s < ks.sum, iterShortcut s (R 0) < 2 * B) ∧
    (∀ t < m, ks.getD t 0 ≤ Nat.log 2 (3 * B + 1)) ∧
    ((∀ r, 1 ≤ r → r < m → ks.rotate r ≠ ks) →
      ∀ p, 1 ≤ p → p < ks.sum → iterShortcut p (R 0) ≠ R 0) := by
  dsimp only
  set m := ks.length
  set R : ℕ → ℕ := fun t => (forwardSyrZMod m (ks.rotate t) 0).val
  have hB3 : 3 ≤ B := by
    have h0 := hR_box 0 (by omega)
    omega
  have hR_per : ∀ t, R (t % m) = R t := by
    intro t
    dsimp only [R]
    rw [polyBox_rotate_mod]
  have hkt_pos : ∀ t < m, 1 ≤ ks.getD t 0 := by
    intro t ht
    have hget : ks.getD t 0 = ks[t]'ht := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    rw [hget]
    exact hk_pos _ (List.getElem_mem ht)
  -- Step 1: Exact integer Syracuse step and halving ceiling
  have hexact : ∀ t < m, 2 ^ (ks.getD t 0) * R ((t + 1) % m) = 3 * R t + 1 := by
    intro t ht
    have hbox_t : 3 ≤ R t ∧ R t ≤ B ∧ 2 ^ (ks.getD t 0) ∣ (3 * R t + 1) := hR_box t ht
    have hbox_next : 3 ≤ R ((t + 1) % m) ∧ R ((t + 1) % m) ≤ B ∧
        2 ^ (ks.getD ((t + 1) % m) 0) ∣ (3 * R ((t + 1) % m) + 1) :=
      hR_box ((t + 1) % m) (Nat.mod_lt _ (by omega))
    rcases hbox_t with ⟨hRt_lo, hRt_hi, hdvd⟩
    rcases hbox_next with ⟨_, hRnext_hi, _⟩
    have hpow_le : 2 ^ (ks.getD t 0) ≤ 3 * R t + 1 := Nat.le_of_dvd (by omega) hdvd
    have hlhs_lt : 2 ^ (ks.getD t 0) * R ((t + 1) % m) < 3 ^ m := by
      have hmul : 2 ^ (ks.getD t 0) * R ((t + 1) % m) ≤ (3 * B + 1) * B :=
        Nat.mul_le_mul (by omega) hRnext_hi
      linarith
    have hrhs_lt : 3 * R t + 1 < 3 ^ m := by
      have h1 : 3 * R t + 1 ≤ B * (3 * B + 1) := by nlinarith
      omega
    have hcongr := forwardSyrZMod_rotate_step_congr ks hm t
    dsimp only at hcongr
    rw [Nat.mod_eq_of_lt ht] at hcongr
    have : NeZero (3 ^ m) := ⟨by positivity⟩
    have hval := congrArg ZMod.val hcongr
    have hRnext_eq : (forwardSyrZMod m (ks.rotate (t + 1)) 0).val = R ((t + 1) % m) := by
      simpa [R] using (hR_per (t + 1)).symm
    have hlhs_cast : ((2 ^ (ks.getD t 0) * R ((t + 1) % m) : ℕ) : ZMod (3 ^ m)) =
        (2 : ZMod (3 ^ m)) ^ (ks.getD t 0) * forwardSyrZMod m (ks.rotate (t + 1)) 0 := by
      push_cast
      rw [← hRnext_eq, ZMod.natCast_zmod_val]
    have hrhs_cast : ((3 * R t + 1 : ℕ) : ZMod (3 ^ m)) =
        3 * forwardSyrZMod m (ks.rotate t) 0 + 1 := by
      push_cast
      simp only [R, ZMod.natCast_zmod_val]
    rw [← hlhs_cast, ← hrhs_cast, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlhs_lt, Nat.mod_eq_of_lt hrhs_lt] at hval
    exact hval
  have hk_log : ∀ t < m, ks.getD t 0 ≤ Nat.log 2 (3 * B + 1) := by
    intro t ht
    rcases hR_box t ht with ⟨_, hRt_hi, hdvd⟩
    have hpow_le : 2 ^ (ks.getD t 0) ≤ 3 * B + 1 :=
      le_trans (Nat.le_of_dvd (by omega) hdvd) (by omega)
    exact Nat.le_log_of_pow_le (by decide) hpow_le
  have hR_odd : ∀ t < m, R t % 2 = 1 := by
    intro t ht
    rcases hR_box t ht with ⟨_, _, hdvd⟩
    have h2dvd : 2 ∣ 3 * R t + 1 :=
      dvd_trans (dvd_pow_self 2 (by have := hkt_pos t ht; omega)) hdvd
    omega
  -- Step 2: Block-by-block shortcut orbit induction
  have hprefix : ∀ r ≤ m,
      iterShortcut (ks.take r).sum (R 0) = R (r % m) ∧
      (∀ s < (ks.take r).sum, iterShortcut s (R 0) < 2 * B) ∧
      (∀ s < (ks.take r).sum, iterShortcut s (R 0) % 2 = 1 →
        ∃ q < r, s = (ks.take q).sum) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨by simp [iterShortcut], fun s hs => by simp at hs, fun s hs => by simp at hs⟩
    | succ r' ih =>
      rcases ih (by omega) with ⟨hiter_r, hbound_r, hodd_r⟩
      have hr'_lt : r' < m := by omega
      rw [polyBox_take_sum_succ hr'_lt]
      rw [Nat.mod_eq_of_lt hr'_lt] at hiter_r
      have hblk := polyBox_one_syracuse_block (hkt_pos r' hr'_lt) (hR_odd r' hr'_lt)
        (hexact r' hr'_lt)
      rcases hblk with ⟨hblk_end, hblk_mid, hblk_bound⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [iterShortcut_add, hiter_r, hblk_end]
      · intro s hs
        by_cases hs_old : s < (ks.take r').sum
        · exact hbound_r s hs_old
        · set j := s - (ks.take r').sum
          have hs_eq : s = (ks.take r').sum + j := by omega
          have hj_lt : j < ks.getD r' 0 := by omega
          rw [hs_eq, iterShortcut_add, hiter_r]
          have hle := hblk_bound j hj_lt
          have hR_le : R r' ≤ B := (hR_box r' hr'_lt).2.1
          have hmax_lt : max (R r') ((3 * R r' + 1) / 2) < 2 * B := by omega
          exact lt_of_le_of_lt hle hmax_lt
      · intro s hs hs_odd
        by_cases hs_old : s < (ks.take r').sum
        · rcases hodd_r s hs_old hs_odd with ⟨q, hq, hsq⟩
          exact ⟨q, by omega, hsq⟩
        · set j := s - (ks.take r').sum
          have hs_eq : s = (ks.take r').sum + j := by omega
          have hj_lt : j < ks.getD r' 0 := by omega
          by_cases hj0 : j = 0
          · exact ⟨r', by omega, by omega⟩
          · exfalso
            rw [hs_eq, iterShortcut_add, hiter_r, hblk_mid j (by omega) hj_lt] at hs_odd
            have h2 : 2 ∣ 2 ^ (ks.getD r' 0 - j) := dvd_pow_self 2 (by omega)
            rcases h2 with ⟨q, hq⟩
            rw [hq, mul_assoc] at hs_odd
            omega
  rcases hprefix m (le_refl m) with ⟨hcyc_m, hbound_m, hodd_m⟩
  rw [List.take_length, Nat.mod_self] at hcyc_m
  rw [List.take_length] at hbound_m hodd_m
  -- Step 3: Primitivity transfer
  have hprim : (∀ r, 1 ≤ r → r < m → ks.rotate r ≠ ks) →
      ∀ p, 1 ≤ p → p < ks.sum → iterShortcut p (R 0) ≠ R 0 := by
    intro hks_prim p hp1 hplt hpeq
    have hp_odd : iterShortcut p (R 0) % 2 = 1 := by
      rw [hpeq]
      exact hR_odd 0 (by omega)
    rcases hodd_m p hplt hp_odd with ⟨r, hrm, hpr⟩
    have hr1 : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      simp at hpr
      omega
    have hRr_eq : R r = R 0 := by
      have h1 := (hprefix r (by omega)).1
      rw [Nat.mod_eq_of_lt hrm, ← hpr, hpeq] at h1
      exact h1.symm
    -- Show ks.rotate r = ks by induction on step index j
    have hstep_eq : ∀ j : ℕ, R ((r + j) % m) = R (j % m) ∧
        ks.getD ((r + j) % m) 0 = ks.getD (j % m) 0 := by
      intro j
      induction j with
      | zero =>
        have hR0 : R (r % m) = R 0 := by rwa [Nat.mod_eq_of_lt hrm]
        have hk0 : ks.getD (r % m) 0 = ks.getD 0 0 := by
          rw [Nat.mod_eq_of_lt hrm]
          have h1 := hexact r hrm
          have h2 := hexact 0 (by omega)
          rw [hRr_eq] at h1
          exact (polyBox_exact_step_determines_k
            (hR_odd ((r + 1) % m) (Nat.mod_lt _ (by omega)))
            (hR_odd ((0 + 1) % m) (Nat.mod_lt _ (by omega))) h1 h2).1
        exact ⟨by simpa using hR0, by simpa using hk0⟩
      | succ j ih =>
        rcases ih with ⟨hRj, _⟩
        set a := (r + j) % m
        set b := j % m
        have ha : a < m := Nat.mod_lt _ (by omega)
        have hb : b < m := Nat.mod_lt _ (by omega)
        have h1 := hexact a ha
        have h2 := hexact b hb
        rw [hRj] at h1
        have hdet := polyBox_exact_step_determines_k
          (hR_odd ((a + 1) % m) (Nat.mod_lt _ (by omega)))
          (hR_odd ((b + 1) % m) (Nat.mod_lt _ (by omega))) h1 h2
        have ha1 : (a + 1) % m = (r + (j + 1)) % m := by
          dsimp only [a]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        have hb1 : (b + 1) % m = (j + 1) % m := by
          dsimp only [b]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hRnext : R ((r + (j + 1)) % m) = R ((j + 1) % m) := by
          rw [← ha1, ← hb1]
          exact hdet.2
        have hknext : ks.getD ((r + (j + 1)) % m) 0 = ks.getD ((j + 1) % m) 0 := by
          have ha' := Nat.mod_lt (r + (j + 1)) (by omega : 0 < m)
          have hb' := Nat.mod_lt (j + 1) (by omega : 0 < m)
          have h1' := hexact ((r + (j + 1)) % m) ha'
          have h2' := hexact ((j + 1) % m) hb'
          rw [hRnext] at h1'
          exact (polyBox_exact_step_determines_k
            (hR_odd (((r + (j + 1)) % m + 1) % m) (Nat.mod_lt _ (by omega)))
            (hR_odd (((j + 1) % m + 1) % m) (Nat.mod_lt _ (by omega))) h1' h2').1
        exact ⟨hRnext, hknext⟩
    have hrot_eq : ks.rotate r = ks := by
      refine polyBox_list_rotate_eq_of_getD fun j hj => ?_
      have h := (hstep_eq j).2
      rwa [Nat.mod_eq_of_lt hj] at h
    exact hks_prim r hr1 hrm hrot_eq
  exact ⟨hexact, hcyc_m, hbound_m, hk_log, hprim⟩

/-! ## 3. Two-Sided Logarithmic Prefix Discrepancy & Tight `7 * Δ`-Free Distinctness Ceiling -/

private lemma polyBox_parityVec_take :
    ∀ (r S x : ℕ), r ≤ S → (parityVec S x).take r = parityVec r x
  | 0, _, _, _ => by simp [parityVec]
  | r + 1, 0, _, hr => by omega
  | r + 1, S + 1, x, hr => by
    simp [parityVec, polyBox_parityVec_take r S (shortcutStep x) (by omega)]

private lemma polyBox_three_pow_le_of_prefix (r x₀ B : ℕ)
    (hx : 1 ≤ x₀) (hxr : iterShortcut r x₀ ≤ 2 * B) :
    3 ^ shortcutOnes (parityVec r x₀) ≤ 2 ^ r * (2 * B) := by
  have hdioph := parityVec_shortcut_diophantine r x₀
  have h1 : 3 ^ shortcutOnes (parityVec r x₀) ≤ 3 ^ shortcutOnes (parityVec r x₀) * x₀ :=
    Nat.le_mul_of_pos_right _ hx
  have h2 : 3 ^ shortcutOnes (parityVec r x₀) * x₀ ≤ 2 ^ r * iterShortcut r x₀ := by omega
  exact le_trans (le_trans h1 h2) (Nat.mul_le_mul_left _ hxr)

private lemma polyBox_mul_le_of_pow_three {S A r Ar B Δ : ℕ}
    (hr : r ≤ S)
    (h2S : 2 ^ S ≤ 3 ^ A * (2 * B + 2))
    (h3Ar : 3 ^ Ar ≤ 2 ^ r * (2 * B))
    (hB_log : (2 * B + 2) ^ 2 ≤ 3 ^ Δ) :
    S * Ar ≤ r * A + Δ * S := by
  have hpow : 3 ^ (S * Ar) ≤ 3 ^ (r * A + Δ * S) := by
    calc 3 ^ (S * Ar)
        = (3 ^ Ar) ^ S := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ r * (2 * B)) ^ S := Nat.pow_le_pow_left h3Ar S
      _ = (2 ^ S) ^ r * (2 * B) ^ S := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r S]
      _ ≤ (3 ^ A * (2 * B + 2)) ^ r * (2 * B + 2) ^ S :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h2S r)
            (Nat.pow_le_pow_left (by omega) S)
      _ = 3 ^ (r * A) * ((2 * B + 2) ^ r * (2 * B + 2) ^ S) := by
          rw [mul_pow, ← pow_mul, mul_comm A r, mul_assoc]
      _ ≤ 3 ^ (r * A) * ((2 * B + 2) ^ S * (2 * B + 2) ^ S) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by omega) hr))
      _ = 3 ^ (r * A) * ((2 * B + 2) ^ 2) ^ S := by
          congr 1; rw [← pow_add, ← two_mul, pow_mul]
      _ ≤ 3 ^ (r * A) * (3 ^ Δ) ^ S :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB_log S)
      _ = 3 ^ (r * A + Δ * S) := by rw [← pow_mul, pow_add]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hpow

/-- **Principal Declaration 3 (`poly_box_two_sided_log_discrepancy_and_no_repeat`):**
For any primitive positive periodic shortcut cycle `(S, x₀)` (`1 ≤ S`, `3 ≤ x₀`) whose states
all satisfy `iterShortcut s x₀ < 2 * B` (`2 ≤ B`):
1. Two-sided logarithmic prefix discrepancy:
   `prefixWordDiscrepancy (parityVec S x₀) (2 * (Nat.log 3 (2 * B + 2) + 1))`.
2. Tight `7 * Δ`-free distinctness ceiling: for `n₀ = Nat.log 2 (2 * B) + 1`,
   `cyclicFactorComplexity (parityVec S x₀) n₀ = S`. -/
theorem poly_box_two_sided_log_discrepancy_and_no_repeat
    (S x₀ B : ℕ) (hS : 1 ≤ S) (hx : 3 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀)
    (hbox : ∀ s < S, iterShortcut s x₀ < 2 * B) :
    prefixWordDiscrepancy (parityVec S x₀) (2 * (Nat.log 3 (2 * B + 2) + 1)) ∧
    cyclicFactorComplexity (parityVec S x₀) (Nat.log 2 (2 * B) + 1) = S := by
  set w := parityVec S x₀
  set A := shortcutOnes w
  set Δ := 2 * (Nat.log 3 (2 * B + 2) + 1)
  have hbox_le : ∀ s < S, iterShortcut s x₀ ≤ 2 * B := fun s hs => (hbox s hs).le
  have h2S : 2 ^ S ≤ 3 ^ A * (2 * B + 2) :=
    two_pow_le_three_pow_mul_max_add_two S x₀ (2 * B) hS (by omega) hcyc hprim hbox_le
  have hB_log : (2 * B + 2) ^ 2 ≤ 3 ^ Δ := by
    have hlt : 2 * B + 2 < 3 ^ (Nat.log 3 (2 * B + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (2 * B + 2)
    have hsq : (2 * B + 2) ^ 2 ≤ (3 ^ (Nat.log 3 (2 * B + 2) + 1)) ^ 2 :=
      Nat.pow_le_pow_left hlt.le 2
    simpa [Δ, pow_mul, mul_comm 2] using hsq
  refine ⟨?_, ?_⟩
  · -- Part 1: Two-sided logarithmic prefix discrepancy
    intro r hr
    rw [parityVec_length] at hr ⊢
    set Ar := shortcutOnes (w.take r)
    have htake : w.take r = parityVec r x₀ := polyBox_parityVec_take r S x₀ hr
    have hAr_eq : Ar = shortcutOnes (parityVec r x₀) := by rw [← htake]
    have hxr_le : iterShortcut r x₀ ≤ 2 * B := by
      by_cases hlt : r < S
      · exact hbox_le r hlt
      · have heq : r = S := by omega
        subst heq
        rw [hcyc]
        exact hbox_le 0 (by omega)
    have h3Ar : 3 ^ Ar ≤ 2 ^ r * (2 * B) := by
      rw [hAr_eq]
      exact polyBox_three_pow_le_of_prefix r x₀ B (by omega) hxr_le
    have hhi : S * Ar ≤ r * A + Δ * S :=
      polyBox_mul_le_of_pow_three hr h2S h3Ar hB_log
    -- Complementary suffix from x_r to x_S = x₀
    have hsplit : parityVec S x₀ = parityVec r x₀ ++ parityVec (S - r) (iterShortcut r x₀) := by
      conv_lhs => rw [show S = r + (S - r) by omega, parityVec_add]
    have hA_split : A = Ar + shortcutOnes (parityVec (S - r) (iterShortcut r x₀)) := by
      dsimp only [A, w]
      rw [hsplit, shortcutOnes_append, hAr_eq]
    have hAr_le_A : Ar ≤ A := by omega
    have hxr_pos : 1 ≤ iterShortcut r x₀ := iterShortcut_pos (by omega) r
    have hxS_le : iterShortcut (S - r) (iterShortcut r x₀) ≤ 2 * B := by
      rw [← iterShortcut_add, show r + (S - r) = S by omega, hcyc]
      exact hbox_le 0 (by omega)
    have h3_suf : 3 ^ (A - Ar) ≤ 2 ^ (S - r) * (2 * B) := by
      have hsuf_eq : A - Ar = shortcutOnes (parityVec (S - r) (iterShortcut r x₀)) := by omega
      rw [hsuf_eq]
      exact polyBox_three_pow_le_of_prefix (S - r) (iterShortcut r x₀) B hxr_pos hxS_le
    have hsuf_ub : S * (A - Ar) ≤ (S - r) * A + Δ * S :=
      polyBox_mul_le_of_pow_three (Nat.sub_le S r) h2S h3_suf hB_log
    have hlo : r * A ≤ S * Ar + Δ * S := by
      have h1 : S * (A - Ar) = S * A - S * Ar := Nat.mul_sub_left_distrib S A Ar
      have h2 : (S - r) * A = S * A - r * A := Nat.sub_mul S r A
      have hle1 : S * Ar ≤ S * A := Nat.mul_le_mul_left S hAr_le_A
      have hle2 : r * A ≤ S * A := Nat.mul_le_mul_right A hr
      omega
    have hhi_z : (S : ℤ) * (Ar : ℤ) ≤ (r : ℤ) * (A : ℤ) + (Δ : ℤ) * (S : ℤ) := by
      exact_mod_cast hhi
    have hlo_z : (r : ℤ) * (A : ℤ) ≤ (S : ℤ) * (Ar : ℤ) + (Δ : ℤ) * (S : ℤ) := by
      exact_mod_cast hlo
    dsimp only [A, Ar, w] at hhi_z hlo_z ⊢
    rw [abs_le]
    constructor <;> omega
  · -- Part 2: Tight 7*Δ-free distinctness ceiling
    set n₀ := Nat.log 2 (2 * B) + 1
    have h2n0 : 2 * B < 2 ^ n₀ := Nat.lt_pow_succ_log_self (by decide) (2 * B)
    unfold cyclicFactorComplexity
    rw [parityVec_length]
    have hinj : Set.InjOn (fun t => cyclicSubword (parityVec S x₀) t n₀)
        (Finset.range S : Set ℕ) := by
      intro t₁ ht1 t₂ ht2 heq
      have ht1' : t₁ < S := Finset.mem_range.mp ht1
      have ht2' : t₂ < S := Finset.mem_range.mp ht2
      by_contra hne
      have hcol := distinct_cycle_states_bidirectional_collision_floor
        S x₀ 0 n₀ t₁ t₂ (2 * B) hS (by omega) hcyc hprim ht1' ht2' hne hbox_le
        [] (cyclicSubword (parityVec S x₀) t₁ n₀) rfl (cyclicSubword_length _ _ _)
        (by simp [cyclicSubword]) (by simp [cyclicSubword]) rfl heq.symm
      simp only [shortcutOnes, pow_zero, mul_one] at hcol
      omega
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]

end CollatzAnalytic.SyracusePolyBoxDiscrepancyLock
