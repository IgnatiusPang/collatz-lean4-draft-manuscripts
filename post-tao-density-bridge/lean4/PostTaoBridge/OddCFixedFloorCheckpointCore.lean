/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.FixedFloorCheckpointHierarchy
import PostTaoBridge.OddCWindowedSuffixCheckpointCore

/-!
# Odd-`c` Fixed-Floor Checkpoint Hierarchy & Dyadic Shell Lift (`N02-C` / `#236`)

Extends `FixedFloorCheckpointHierarchy.lean` unconditionally to every odd `c ≥ 1` with `3 ∤ c`:
1. Shared odd-`c` shortcut definitions (`collatzShortcutC`, `collatzOrbitMinC`,
   `collatzExceptionalSetC`, `oddCMinShell`) and exact Syracuse embedding lemmas promoted here so
   `#237`–`#239` never duplicate them.
2. **`checkpoint_drop_and_window_odd_c`:** exact 3-shell drop confinement for every odd `c ≥ 1`
   under `4096 ≤ m` and `16 * c ≤ 2 ^ (m / 32)` (with `32 * S_val + m ≤ 32 * m`).
3. **`odd_fixed_floor_checkpoint_hierarchy_odd_c`:** `induction r` bound using `#233`'s `c`-free
   `syracuse_pointwise_fiber_bound_odd_c_sharp` and `#235`'s
   `checkpoint_window_telescoping_and_tail_bound_odd_c`, preserving the exact `3x + 1` prefactor
   `(2 ^ 15 * (K + 1) ^ 2) ^ (r + 1) * 2 ^ m * 2 ^ (-(m₀ : ℝ) / 2 ^ 16)`.
4. **`even_to_odd_fixed_floor_dyadic_lift_odd_c`:** `v₂`-coset lift with zero `θ`-loss.
5. **Principal Declaration `#236`:** `odd_c_fixed_floor_checkpoint_hierarchy_and_dyadic_lift_core`
   (`0` axioms; `collatz_conjecture_closed = false`).
-/

namespace PostTaoBridge.OddCFixedFloorCheckpointCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.FixedFloorCheckpointHierarchy
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCMultiLegCoalescenceCore
open PostTaoBridge.OddCWindowedSuffixCheckpointCore

/-! ## 1. Shared Odd-`c` Shortcut Definitions & Syracuse Embedding Lemmas -/

/-- Odd-`c` shortcut map `n ↦ n / 2` (even) or `(3 * n + c) / 2` (odd). -/
def collatzShortcutC (c n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + c) / 2

/-- Global minimum of the forward odd-`c` shortcut orbit of `n`. -/
noncomputable def collatzOrbitMinC (c n : ℕ) : ℕ :=
  sInf (Set.range (fun t : ℕ => Nat.iterate (collatzShortcutC c) t n))

/-- Exceptional set `{n ≥ 1 | f n < collatzOrbitMinC c n}`. -/
def collatzExceptionalSetC (c : ℕ) (f : ℕ → ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ)}

/-- Minimum dyadic shell `K ≥ oddCMinShell c` ensuring `16 * c ≤ 2 ^ (m₀(K) / 32)`. -/
def oddCMinShell (c : ℕ) : ℕ :=
  if Nat.log 2 c + 5 ≤ 2 ^ 19 * 9 then 4 else max 4 (2 ^ (Nat.log 2 c + 5))

lemma collatzShortcutC_one : collatzShortcutC 1 = collatzShortcut := by
  funext n; rfl

lemma collatzShortcutC_pos {c n : ℕ} (hn : 1 ≤ n) : 1 ≤ collatzShortcutC c n := by
  unfold collatzShortcutC
  split_ifs with h
  · omega
  · have hdm := Nat.div_add_mod (3 * n + c) 2
    have hmod := Nat.mod_lt (3 * n + c) (by decide : 0 < 2)
    omega

lemma collatzShortcutC_iterate_pos (c n : ℕ) {x₀ : ℕ} (hx : 1 ≤ x₀) :
    1 ≤ Nat.iterate (collatzShortcutC c) n x₀ := by
  induction n with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact collatzShortcutC_pos ih

lemma iterate_collatzShortcutC_pow2_mul (c a u : ℕ) :
    Nat.iterate (collatzShortcutC c) a (2 ^ a * u) = u := by
  induction a with
  | zero => simp
  | succ k ih =>
    have hstep : collatzShortcutC c (2 ^ (k + 1) * u) = 2 ^ k * u := by
      unfold collatzShortcutC
      have hev : (2 ^ (k + 1) * u) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [Function.iterate_succ_apply, hstep, ih]

lemma iterate_collatzShortcutC_v2_eq_syrOddStepC {c u : ℕ}
    (hc_odd : c % 2 = 1) (hu : 1 ≤ u) (hu_odd : u % 2 = 1) :
    Nat.iterate (collatzShortcutC c) (v2 (3 * u + c)) u = syrOddStepC c u := by
  set k := v2 (3 * u + c)
  have hk_pos : 1 ≤ k := v2_three_mul_add_odd_pos hc_odd hu_odd
  have h1 : collatzShortcutC c u = 2 ^ (k - 1) * syrOddStepC c u := by
    unfold collatzShortcutC
    simp only [show u % 2 ≠ 0 by omega, ↓reduceIte]
    have haff := two_pow_v2_mul_syrOddStepC (c := c) hu
    change 2 ^ k * syrOddStepC c u = 3 * u + c at haff
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk_pos]
    rw [← haff, hpow, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply, h1]
  exact iterate_collatzShortcutC_pow2_mul c (k - 1) (syrOddStepC c u)

lemma iterate_collatzShortcutC_halvingTupleC_sum {c : ℕ} (hc_odd : c % 2 = 1) :
    ∀ (s u : ℕ), 1 ≤ u → u % 2 = 1 →
      Nat.iterate (collatzShortcutC c) (syrHalvingTupleC c s u).sum u =
        Nat.iterate (syrOddStepC c) s u
  | 0, _, _, _ => rfl
  | s + 1, u, hu, hu_odd => by
    rw [syrHalvingTupleC, List.sum_cons, add_comm, Function.iterate_add_apply,
      iterate_collatzShortcutC_v2_eq_syrOddStepC hc_odd hu hu_odd,
      Function.iterate_succ_apply]
    exact iterate_collatzShortcutC_halvingTupleC_sum hc_odd s (syrOddStepC c u)
      (syrOddStepC_pos hu) (syrOddStepC_odd hu)

lemma collatzOrbitMinC_le_iterate (c n t : ℕ) :
    collatzOrbitMinC c n ≤ Nat.iterate (collatzShortcutC c) t n :=
  Nat.sInf_le ⟨t, rfl⟩

lemma collatzOrbitMinC_le_of_iterate_eq (c n m t : ℕ)
    (h : Nat.iterate (collatzShortcutC c) t n = m) :
    collatzOrbitMinC c n ≤ collatzOrbitMinC c m := by
  apply le_csInf
  · exact ⟨m, 0, rfl⟩
  · rintro _ ⟨r, rfl⟩
    have hstep : Nat.iterate (collatzShortcutC c) (r + t) n =
        Nat.iterate (collatzShortcutC c) r m := by
      rw [Function.iterate_add_apply, h]
    exact (collatzOrbitMinC_le_iterate c n (r + t)).trans_eq hstep

lemma collatzOrbitMinC_pow2_mul_le (c a u : ℕ) :
    collatzOrbitMinC c (2 ^ a * u) ≤ collatzOrbitMinC c u :=
  collatzOrbitMinC_le_of_iterate_eq c (2 ^ a * u) u a (iterate_collatzShortcutC_pow2_mul c a u)

lemma collatzOrbitMinC_le_syrOddStepC_iter {c : ℕ} (hc_odd : c % 2 = 1) (s u : ℕ)
    (hu : 1 ≤ u) (hu_odd : u % 2 = 1) :
    collatzOrbitMinC c u ≤ collatzOrbitMinC c (Nat.iterate (syrOddStepC c) s u) :=
  collatzOrbitMinC_le_of_iterate_eq c u _ (syrHalvingTupleC c s u).sum
    (iterate_collatzShortcutC_halvingTupleC_sum hc_odd s u hu hu_odd)

lemma oddCMinShell_ge_four (c : ℕ) : 4 ≤ oddCMinShell c := by
  unfold oddCMinShell
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

lemma oddCMinShell_eq_four_of_le (c : ℕ) (hc : Nat.log 2 c + 5 ≤ 2 ^ 19 * 9) :
    oddCMinShell c = 4 := by
  unfold oddCMinShell
  exact ite_eq_left hc

lemma oddCMinShell_sixteen_mul_le (c K : ℕ) (hK : oddCMinShell c ≤ K) :
    16 * c ≤ 2 ^ ((2 ^ 24 * (Nat.log 2 K + 1) ^ 2) / 32) := by
  have hdiv32 : (2 ^ 24 * (Nat.log 2 K + 1) ^ 2) / 32 = 2 ^ 19 * (Nat.log 2 K + 1) ^ 2 := by
    rw [show (2 ^ 24 : ℕ) = 32 * 2 ^ 19 by decide, mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 32)]
  rw [hdiv32]
  have h16c_le : 16 * c ≤ 2 ^ (Nat.log 2 c + 5) := by
    have hc_lt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
    calc 16 * c ≤ 2 ^ 4 * 2 ^ (Nat.log 2 c + 1) := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide]; exact Nat.mul_le_mul_left _ hc_lt.le
      _ = 2 ^ (Nat.log 2 c + 5) := by rw [← pow_add]; congr 1; omega
  have hexp_le : Nat.log 2 c + 5 ≤ 2 ^ 19 * (Nat.log 2 K + 1) ^ 2 := by
    unfold oddCMinShell at hK
    split_ifs at hK with hsmall
    · have hlogK : 2 ≤ Nat.log 2 K :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hK
      have hsq : 9 ≤ (Nat.log 2 K + 1) ^ 2 := by nlinarith
      exact hsmall.trans (Nat.mul_le_mul_left _ hsq)
    · have hK_pow : 2 ^ (Nat.log 2 c + 5) ≤ K := le_trans (le_max_right _ _) hK
      have hlogK : Nat.log 2 c + 5 ≤ Nat.log 2 K :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hK_pow
      have hsq : Nat.log 2 K ≤ (Nat.log 2 K + 1) ^ 2 := by nlinarith
      exact hlogK.trans (hsq.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2 ^ 19)))
  exact h16c_le.trans (Nat.pow_le_pow_right (by decide) hexp_le)

/-! ## 2. Odd-`c` Checkpoint Drop & `3`-Shell Confinement -/

lemma checkpoint_drop_and_window_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (m s S_val : ℕ)
    (hm : 4096 ≤ m) (hc_m : 16 * c ≤ 2 ^ (m / 32))
    (hs_lo : 10 * (m / 22) - 8 * (m / 512) ≤ s) (hs_hi : s ≤ 10 * (m / 22))
    (hS_lo : 2 * s - (s / 16 + 1) ≤ S_val) (hS_hi : S_val ≤ 2 * s + (s / 16 + 1)) :
    let k_tgt := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val)
    16 * c * 2 ^ S_val ≤ 3 ^ s * 2 ^ m ∧
    3 ^ s ≤ 2 ^ S_val ∧
    10 * (k_tgt + 3) ≤ 9 * m ∧
    2 ^ k_tgt * 2 ^ S_val ≤ 3 ^ s * 2 ^ m ∧
    (∀ u ∈ oddDyadicShell (m + 1),
      (syrHalvingTupleC c s u).sum = S_val →
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val →
      Nat.iterate (syrOddStepC c) s u ∈
        oddDyadicShell (k_tgt + 1) ∪ oddDyadicShell (k_tgt + 2) ∪ oddDyadicShell (k_tgt + 3)) := by
  intro k_tgt
  have hS_m32 : S_val + m / 32 ≤ m := by omega
  have h16cS_le : 16 * c * 2 ^ S_val ≤ 3 ^ s * 2 ^ m := by
    calc 16 * c * 2 ^ S_val ≤ 2 ^ (m / 32) * 2 ^ S_val := Nat.mul_le_mul_right _ hc_m
      _ = 2 ^ (S_val + m / 32) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hS_m32
      _ ≤ 3 ^ s * 2 ^ m := Nat.le_mul_of_pos_left _ (by positivity)
  have hbase := checkpoint_drop_and_window m s S_val hm hs_lo hs_hi hS_lo hS_hi
  dsimp only at hbase
  rcases hbase with ⟨_, h3s_le_2S, hk10, hk2S_le, _⟩
  refine ⟨h16cS_le, h3s_le_2S, hk10, hk2S_le, ?_⟩
  intro u hu hsum hC_lt
  rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel] at hu
  have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu.1.1
  have hy_odd : (Nat.iterate (syrOddStepC c) s u) % 2 = 1 :=
    match s with
    | 0 => hu.2
    | _ + 1 => by
      rw [Function.iterate_succ_apply']
      exact syrOddStepC_odd (syrOddStepC_iter_pos hu_pos)
  have haff := syracuse_tuple_affine_eq_c c s u hu_pos
  rw [hsum] at haff
  have hy_lo : 2 ^ k_tgt ≤ Nat.iterate (syrOddStepC c) s u := by
    have hmul : 2 ^ S_val * 2 ^ k_tgt ≤ 2 ^ S_val * Nat.iterate (syrOddStepC c) s u := by
      calc 2 ^ S_val * 2 ^ k_tgt = 2 ^ k_tgt * 2 ^ S_val := by ring
        _ ≤ 3 ^ s * 2 ^ m := hk2S_le
        _ ≤ 3 ^ s * u := Nat.mul_le_mul_left _ hu.1.1
        _ ≤ 3 ^ s * u + syracuseTupleCC c (syrHalvingTupleC c s u) := Nat.le_add_right _ _
        _ = 2 ^ S_val * Nat.iterate (syrOddStepC c) s u := haff.symm
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hy_hi : Nat.iterate (syrOddStepC c) s u < 2 ^ (k_tgt + 3) := by
    have hlt_q : (3 ^ s * 2 ^ m) / 2 ^ S_val < 2 ^ (k_tgt + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hlt_num : 3 ^ s * 2 ^ m < 2 ^ S_val * 2 ^ (k_tgt + 1) := by
      have hdm := Nat.div_add_mod (3 ^ s * 2 ^ m) (2 ^ S_val)
      have hmod := Nat.mod_lt (3 ^ s * 2 ^ m) (by positivity : 0 < 2 ^ S_val)
      nlinarith
    have hCC_lt : syracuseTupleCC c (syrHalvingTupleC c s u) < 16 * c * 2 ^ S_val := by
      unfold syracuseTupleCC
      have hc_pos : 0 < c := by omega
      have h := Nat.mul_lt_mul_of_pos_left hC_lt hc_pos
      linarith
    have h2Sy_lt : 2 ^ S_val * Nat.iterate (syrOddStepC c) s u < 3 * (3 ^ s * 2 ^ m) := by
      have h3u_lt : 3 ^ s * u < 2 * (3 ^ s * 2 ^ m) := by
        have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        have := Nat.mul_lt_mul_of_pos_left hu.1.2 (by positivity : 0 < 3 ^ s)
        rw [h2m1] at this; linarith
      linarith [haff, h3u_lt, hCC_lt, h16cS_le]
    have hmul : 2 ^ S_val * Nat.iterate (syrOddStepC c) s u < 2 ^ S_val * 2 ^ (k_tgt + 3) := by
      calc 2 ^ S_val * Nat.iterate (syrOddStepC c) s u
          < 3 * (3 ^ s * 2 ^ m) := h2Sy_lt
        _ < 4 * (2 ^ S_val * 2 ^ (k_tgt + 1)) := by nlinarith
        _ = 2 ^ S_val * 2 ^ (k_tgt + 3) := by
            rw [show k_tgt + 3 = (k_tgt + 1) + 2 by omega, pow_add]; norm_num; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  rw [Finset.mem_union, Finset.mem_union]
  by_cases h1 : Nat.iterate (syrOddStepC c) s u < 2 ^ (k_tgt + 1)
  · left; left
    rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
    simp only [Nat.add_sub_cancel]
    exact ⟨⟨hy_lo, h1⟩, hy_odd⟩
  · by_cases h2 : Nat.iterate (syrOddStepC c) s u < 2 ^ (k_tgt + 2)
    · left; right
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by rw [show k_tgt + 2 - 1 = k_tgt + 1 by omega]; exact Nat.not_lt.mp h1, h2⟩, hy_odd⟩
    · right
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by rw [show k_tgt + 3 - 1 = k_tgt + 2 by omega]; exact Nat.not_lt.mp h2, hy_hi⟩, hy_odd⟩

/-! ## 3. Odd-`c` Fixed-Floor `r`-Induction (`3 ∤ c`, Zero `c`-Inflation) -/

private lemma odd_floor_empty_below_odd_c (c m₀ k : ℕ) (hkm : k < m₀) :
    (oddDyadicShell (k + 1)).filter (fun u : ℕ => 2 ^ m₀ < collatzOrbitMinC c u) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico,
    Nat.add_sub_cancel] at hu
  have hmin_le : collatzOrbitMinC c u ≤ u := collatzOrbitMinC_le_iterate c u 0
  have hu_lt : u < 2 ^ m₀ := lt_of_lt_of_le hu.1.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
  omega

private lemma slice_fixed_floor_card_bound_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (m₀ m s S_val k_tgt : ℕ) (P : ℝ) (hP_ge1 : 1 ≤ P) (hm : 4096 ≤ m)
    (hc_m : 16 * c ≤ 2 ^ (m / 32))
    (hs_lo : 10 * (m / 22) - 8 * (m / 512) ≤ s) (hs_hi : s ≤ 10 * (m / 22))
    (hS_lo : 2 * s - (s / 16 + 1) ≤ S_val) (hS_hi : S_val ≤ 2 * s + (s / 16 + 1))
    (hk_eq : k_tgt = Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val))
    (hy_bd : ∀ d : ℕ, d ≤ 2 →
      (((oddDyadicShell (k_tgt + d + 1)).filter (fun y : ℕ =>
          2 ^ m₀ < collatzOrbitMinC c y)).card : ℝ) ≤
        P * (2 : ℝ) ^ (k_tgt + d) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) :
    (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        (syrHalvingTupleC c s u).sum = S_val ∧
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val ∧
        2 ^ m₀ < collatzOrbitMinC c u)).card : ℝ) ≤
      119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
  have _hP := hP_ge1
  have hdrop := checkpoint_drop_and_window_odd_c hc_odd m s S_val hm hc_m hs_lo hs_hi hS_lo hS_hi
  dsimp only at hdrop
  rw [← hk_eq] at hdrop
  rcases hdrop with ⟨_, _, _, hk2S_le, hwin⟩
  let S_slice := (oddDyadicShell (m + 1)).filter (fun u =>
    (syrHalvingTupleC c s u).sum = S_val ∧ syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val)
  let M_cap := (16 * 2 ^ S_val) / 3 ^ s + 1
  let E_y : ℕ → Finset ℕ := fun k => (oddDyadicShell (k + 1)).filter (fun y => 2 ^ m₀ < collatzOrbitMinC c y)
  let Y_bad := E_y k_tgt ∪ E_y (k_tgt + 1) ∪ E_y (k_tgt + 2)
  have hS_pos : ∀ u ∈ S_slice, 1 ≤ u := by
    intro u hu
    rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu
    exact le_trans (Nat.one_le_pow _ _ (by decide)) hu.1.1.1
  have hS_lt : ∀ u ∈ S_slice, syracuseTupleC (syrHalvingTupleC c s u) < M_cap * 3 ^ s := by
    intro u hu
    have h1 := (Finset.mem_filter.mp hu).2.2
    have hdm : (16 * 2 ^ S_val) / 3 ^ s * 3 ^ s + (16 * 2 ^ S_val) % 3 ^ s = 16 * 2 ^ S_val :=
      Nat.div_add_mod' _ _
    have hmod := Nat.mod_lt (16 * 2 ^ S_val) (by positivity : 0 < 3 ^ s)
    dsimp only [M_cap]; rw [Nat.add_mul, one_mul]; omega
  have hfib := (syracuse_pointwise_fiber_bound_odd_c_sharp hc3 S_slice Y_bad s S_val M_cap
    (Nat.succ_le_succ (Nat.zero_le _)) hS_pos (fun u hu => (Finset.mem_filter.mp hu).2.1) hS_lt).2
  have hsub : (oddDyadicShell (m + 1)).filter (fun u =>
      (syrHalvingTupleC c s u).sum = S_val ∧
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val ∧
      2 ^ m₀ < collatzOrbitMinC c u) ⊆
      S_slice.filter (fun u => Nat.iterate (syrOddStepC c) s u ∈ Y_bad) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases hu with ⟨hu_odd, hu_sum, hu_C, hu_exc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu_odd, hu_sum, hu_C⟩, ?_⟩
    have hu_mem := hu_odd
    rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
    have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1
    have hy_exc : 2 ^ m₀ < collatzOrbitMinC c (Nat.iterate (syrOddStepC c) s u) :=
      lt_of_lt_of_le hu_exc (collatzOrbitMinC_le_syrOddStepC_iter hc_odd s u hu_pos hu_mem.2)
    have hy_sh := hwin u hu_odd hu_sum hu_C
    rw [Finset.mem_union, Finset.mem_union] at hy_sh ⊢
    rcases hy_sh with (h1 | h2) | h3
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨h1, hy_exc⟩))
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨h2, hy_exc⟩))
    · exact Or.inr (Finset.mem_filter.mpr ⟨h3, hy_exc⟩)
  have hM_3s : M_cap * 3 ^ s ≤ 17 * 2 ^ S_val := by
    have hdiv_le : (16 * 2 ^ S_val) / 3 ^ s * 3 ^ s ≤ 16 * 2 ^ S_val := Nat.div_mul_le_self _ _
    dsimp only [M_cap]; rw [Nat.add_mul, one_mul]; omega
  have hM_2k : M_cap * 2 ^ k_tgt ≤ 17 * 2 ^ m := by
    have hstep : (3 ^ s * 2 ^ S_val) * (M_cap * 2 ^ k_tgt) ≤
        (3 ^ s * 2 ^ S_val) * (17 * 2 ^ m) := by
      calc (3 ^ s * 2 ^ S_val) * (M_cap * 2 ^ k_tgt)
          = (M_cap * 3 ^ s) * (2 ^ k_tgt * 2 ^ S_val) := by ring
        _ ≤ (17 * 2 ^ S_val) * (3 ^ s * 2 ^ m) := Nat.mul_le_mul hM_3s hk2S_le
        _ = (3 ^ s * 2 ^ S_val) * (17 * 2 ^ m) := by ring
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)
  have hY_bd : (Y_bad.card : ℝ) ≤
      7 * P * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
    have hR : (Y_bad.card : ℝ) ≤
        ((E_y k_tgt).card : ℝ) + ((E_y (k_tgt + 1)).card : ℝ) + ((E_y (k_tgt + 2)).card : ℝ) := by
      exact_mod_cast (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h0 := hy_bd 0 (by decide)
    have h1 := hy_bd 1 (by decide)
    have h2 := hy_bd 2 (by decide)
    norm_num [pow_add] at h0 h1 h2 ⊢
    linarith
  have hcard_R : (((oddDyadicShell (m + 1)).filter (fun u =>
      (syrHalvingTupleC c s u).sum = S_val ∧
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val ∧
      2 ^ m₀ < collatzOrbitMinC c u)).card : ℝ) ≤ (M_cap : ℝ) * (Y_bad.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans hfib
  have hM2k_R : (M_cap : ℝ) * (2 : ℝ) ^ k_tgt ≤ 17 * (2 : ℝ) ^ m := by exact_mod_cast hM_2k
  calc (((oddDyadicShell (m + 1)).filter (fun u =>
          (syrHalvingTupleC c s u).sum = S_val ∧
          syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val ∧
          2 ^ m₀ < collatzOrbitMinC c u)).card : ℝ)
      ≤ (M_cap : ℝ) * (Y_bad.card : ℝ) := hcard_R
    _ ≤ (M_cap : ℝ) * (7 * P * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hY_bd (Nat.cast_nonneg _)
    _ = 7 * P * ((M_cap : ℝ) * (2 : ℝ) ^ k_tgt) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by ring
    _ ≤ 7 * P * (17 * (2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2k_R (by positivity)) (by positivity)
    _ = 119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by ring

/-- **Odd-`c` Fixed-Floor `r`-Induction (`c % 2 = 1`, `c % 3 ≠ 0`, `16 * c ≤ 2 ^ (m₀ / 32)`).** -/
theorem odd_fixed_floor_checkpoint_hierarchy_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∀ (r K m₀ m : ℕ), 4096 ≤ m₀ → 16 * c ≤ 2 ^ (m₀ / 32) → m ≤ K →
      9 ^ (r + 1) * m ≤ 10 ^ (r + 1) * m₀ →
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          2 ^ m₀ < collatzOrbitMinC c u)).card : ℝ) ≤
        ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
          (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
  intro r
  induction r with
  | zero =>
    intro K m₀ m hm₀ hc_m0 hmK hguard
    by_cases hm_lt : m < m₀
    · rw [odd_floor_empty_below_odd_c c m₀ m hm_lt, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hm_ge : 4096 ≤ m := le_trans hm₀ (Nat.not_lt.mp hm_lt)
      have hc_m : 16 * c ≤ 2 ^ (m / 32) :=
        hc_m0.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.not_lt.mp hm_lt)))
      have h9m : 9 * m ≤ 10 * m₀ := by simpa using hguard
      let q := m / 22; let t := 10 * q; let w := m / 512; let W := 8 * w; let t₀ := t - W
      have hpart : (oddDyadicShell (m + 1)).filter (fun u => 2 ^ m₀ < collatzOrbitMinC c u) ⊆
          (oddDyadicShell (m + 1)).filter (fun u => ¬ (
            (∀ s ∈ Finset.Icc t₀ t,
              2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
              (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
            (∃ s ∈ Finset.Icc t₀ t,
              syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum))) := by
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨hu.1, fun ⟨hsum_all, s, hs, hC_lt⟩ => ?_⟩
        rw [Finset.mem_Icc] at hs
        have hdrop := checkpoint_drop_and_window_odd_c hc_odd m s (syrHalvingTupleC c s u).sum hm_ge hc_m
          hs.1 hs.2 (hsum_all s (Finset.mem_Icc.mpr hs)).1 (hsum_all s (Finset.mem_Icc.mpr hs)).2
        dsimp only at hdrop
        set k_tgt := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ (syrHalvingTupleC c s u).sum)
        have hk_lt_m0 : k_tgt + 2 < m₀ := by omega
        have hy_sh := hdrop.2.2.2.2 u hu.1 rfl hC_lt
        have hu_mem := hu.1
        rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
        have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1
        have hmin_le := collatzOrbitMinC_le_syrOddStepC_iter hc_odd s u hu_pos hu_mem.2
        have hmin_y : collatzOrbitMinC c (Nat.iterate (syrOddStepC c) s u) ≤
            Nat.iterate (syrOddStepC c) s u :=
          collatzOrbitMinC_le_iterate c (Nat.iterate (syrOddStepC c) s u) 0
        have hy_lt : Nat.iterate (syrOddStepC c) s u < 2 ^ m₀ := by
          rw [Finset.mem_union, Finset.mem_union] at hy_sh
          rcases hy_sh with (h1 | h2) | h3
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h1
            exact lt_of_lt_of_le h1.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h2
            exact lt_of_lt_of_le h2.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h3
            exact lt_of_lt_of_le h3.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hwin := checkpoint_window_telescoping_and_tail_bound_odd_c hc_odd m hm_ge
      have hcard_R : (((oddDyadicShell (m + 1)).filter (fun u =>
          2 ^ m₀ < collatzOrbitMinC c u)).card : ℝ) ≤
          ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) :=
        (Nat.cast_le.mpr (Finset.card_le_card hpart)).trans hwin
      have h2m40 : ((2 * m + 40 : ℕ) : ℝ) ≤ ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ 1 := by
        have hnat : 2 * m + 40 ≤ 2 ^ 15 * (K + 1) ^ 2 := by
          calc 2 * m + 40 ≤ 2 * K + 40 := by omega
            _ ≤ 42 * (K + 1) := by omega
            _ ≤ 42 * (K + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
            _ ≤ 2 ^ 15 * (K + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        exact (Nat.cast_le.mpr hnat).trans_eq
          (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_one])
      have hexp_le : (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hm0_le_m : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.not_lt.mp hm_lt
        have h216 : ((2 ^ 16 : ℕ) : ℝ) = 2 * ((2 ^ 15 : ℕ) : ℝ) := by
          rw [show 16 = 15 + 1 by decide, pow_succ']; push_cast; ring
        rw [h216]
        linarith [div_le_div_of_nonneg_right hm0_le_m (by positivity : (0 : ℝ) ≤ 2 * ((2 ^ 15 : ℕ) : ℝ))]
      calc (((oddDyadicShell (m + 1)).filter (fun u =>
              2 ^ m₀ < collatzOrbitMinC c u)).card : ℝ)
          ≤ ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := hcard_R
        _ ≤ ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ 1 * (2 : ℝ) ^ m *
              (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2m40 (by positivity)) hexp_le
              (by positivity) (by positivity)
  | succ r ih =>
    intro K m₀ m hm₀ hc_m0 hmK hguard
    by_cases hm_lt : m < m₀
    · rw [odd_floor_empty_below_odd_c c m₀ m hm_lt, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hm_ge : 4096 ≤ m := le_trans hm₀ (Nat.not_lt.mp hm_lt)
      have hc_m : 16 * c ≤ 2 ^ (m / 32) :=
        hc_m0.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.not_lt.mp hm_lt)))
      let P : ℝ := ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1)
      have hP_ge1 : 1 ≤ P := one_le_pow₀ (by
        have : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
        nlinarith [show (1 : ℝ) ≤ (2 ^ 15 : ℝ) by norm_num])
      let q := m / 22; let t := 10 * q; let w := m / 512; let W := 8 * w; let t₀ := t - W
      let S_shell := oddDyadicShell (m + 1)
      let E_bad := S_shell.filter (fun u => 2 ^ m₀ < collatzOrbitMinC c u)
      let E_win := S_shell.filter (fun u => ¬ (
        (∀ s ∈ Finset.Icc t₀ t,
          2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
          (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
        (∃ s ∈ Finset.Icc t₀ t,
          syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)))
      let E_pair : ℕ × ℕ → Finset ℕ := fun p => S_shell.filter (fun u =>
        (syrHalvingTupleC c p.1 u).sum = p.2 ∧
        syracuseTupleC (syrHalvingTupleC c p.1 u) < 16 * 2 ^ p.2 ∧
        2 ^ m₀ < collatzOrbitMinC c u)
      let B_box := (Finset.Icc t₀ t).biUnion fun s =>
        (Finset.Icc (2 * s - (s / 16 + 1)) (2 * s + (s / 16 + 1))).image (fun S_val => (s, S_val))
      have hpart : E_bad ⊆ E_win ∪ B_box.biUnion E_pair := by
        intro u hu; dsimp only [E_bad] at hu; rw [Finset.mem_filter] at hu
        rw [Finset.mem_union]
        by_cases hgood : (∀ s ∈ Finset.Icc t₀ t,
            2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
            (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
            (∃ s ∈ Finset.Icc t₀ t,
              syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)
        · right; rcases hgood with ⟨hsum_all, s, hs, hC_lt⟩; rw [Finset.mem_biUnion]
          exact ⟨(s, (syrHalvingTupleC c s u).sum),
            Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨_, Finset.mem_Icc.mpr (hsum_all s hs), rfl⟩⟩,
            Finset.mem_filter.mpr ⟨hu.1, rfl, hC_lt, hu.2⟩⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨hu.1, hgood⟩)
      have hpair_bd : ∀ p ∈ B_box, ((E_pair p).card : ℝ) ≤
          119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        rintro ⟨s, S_val⟩ hp; dsimp only [B_box] at hp; rw [Finset.mem_biUnion] at hp
        rcases hp with ⟨s', hs', hp_img⟩; rw [Finset.mem_image] at hp_img
        rcases hp_img with ⟨S', hS', heq⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq.symm
        rw [Finset.mem_Icc] at hs' hS'
        let k_tgt := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val)
        refine slice_fixed_floor_card_bound_odd_c hc_odd hc3 m₀ m s S_val k_tgt P hP_ge1 hm_ge hc_m
          hs'.1 hs'.2 hS'.1 hS'.2 rfl (fun d hd => ?_)
        by_cases hk_lt : k_tgt + d < m₀
        · rw [odd_floor_empty_below_odd_c c m₀ (k_tgt + d) hk_lt, Finset.card_empty, Nat.cast_zero]
          positivity
        · have hdrop := (checkpoint_drop_and_window_odd_c hc_odd m s S_val hm_ge hc_m hs'.1 hs'.2 hS'.1 hS'.2).2.2.1
          have hk10 : 10 * (k_tgt + d) ≤ 9 * m := by dsimp only [k_tgt] at hdrop ⊢; omega
          have hguard_k : 9 ^ (r + 1) * (k_tgt + d) ≤ 10 ^ (r + 1) * m₀ := by
            have hstep : 10 * (9 ^ (r + 1) * (k_tgt + d)) ≤ 10 * (10 ^ (r + 1) * m₀) := by
              calc 10 * (9 ^ (r + 1) * (k_tgt + d)) = 9 ^ (r + 1) * (10 * (k_tgt + d)) := by ring
                _ ≤ 9 ^ (r + 1) * (9 * m) := Nat.mul_le_mul_left _ hk10
                _ = 9 ^ (r + 2) * m := by rw [pow_succ]; ring
                _ ≤ 10 ^ (r + 2) * m₀ := hguard
                _ = 10 * (10 ^ (r + 1) * m₀) := by rw [pow_succ]; ring
            omega
          exact ih K m₀ (k_tgt + d) hm₀ hc_m0 (by omega) hguard_k
      have hB_card : (B_box.card : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 := by
        have hlen_s : (Finset.Icc t₀ t).card ≤ K + 1 := by
          rw [Nat.card_Icc]; dsimp [t₀, t, W, w, q]; omega
        have h_each : ∀ s ∈ Finset.Icc t₀ t,
            ((Finset.Icc (2 * s - (s / 16 + 1)) (2 * s + (s / 16 + 1))).image
              (fun S_val => (s, S_val))).card ≤ 2 * (K + 1) := by
          intro s hs; rw [Finset.mem_Icc] at hs
          refine (Finset.card_image_le).trans ?_
          rw [Nat.card_Icc]; dsimp [t₀, t, W, w, q] at hs; omega
        have htot : B_box.card ≤ (K + 1) * (2 * (K + 1)) :=
          le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum h_each)
            (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hlen_s))
        exact_mod_cast (by linarith [show (K + 1) * (2 * (K + 1)) = 2 * (K + 1) ^ 2 by ring] :
          B_box.card ≤ 2 * (K + 1) ^ 2)
      have hwin_bd : (E_win.card : ℝ) ≤
          ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        have h1 := checkpoint_window_telescoping_and_tail_bound_odd_c hc_odd m hm_ge
        have hexp_le : (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hm0_le_m : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.not_lt.mp hm_lt
          have h216 : ((2 ^ 16 : ℕ) : ℝ) = 2 * ((2 ^ 15 : ℕ) : ℝ) := by
            rw [show 16 = 15 + 1 by decide, pow_succ']; push_cast; ring
          rw [h216]
          linarith [div_le_div_of_nonneg_right hm0_le_m (by positivity : (0 : ℝ) ≤ 2 * ((2 ^ 15 : ℕ) : ℝ))]
        exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      have htot_R : (E_bad.card : ℝ) ≤ (E_win.card : ℝ) + ∑ p ∈ B_box, ((E_pair p).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hsum_pair : ∑ p ∈ B_box, ((E_pair p).card : ℝ) ≤
          238 * ((K + 1 : ℕ) : ℝ) ^ 2 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
        calc ∑ p ∈ B_box, ((E_pair p).card : ℝ)
            ≤ ∑ _p ∈ B_box, 119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hpair_bd
          _ = (B_box.card : ℝ) * (119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * ((K + 1 : ℕ) : ℝ) ^ 2) *
                (119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hB_card (by positivity)
          _ = 238 * ((K + 1 : ℕ) : ℝ) ^ 2 * P * (2 : ℝ) ^ m *
                (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by ring
      have hwin_absorb : ((2 * m + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P := by
        have hnat : 2 * m + 40 ≤ 42 * (K + 1) ^ 2 := by
          have : 1 ≤ K + 1 := by omega
          calc 2 * m + 40 ≤ 2 * K + 40 := by omega
            _ ≤ 42 * (K + 1) := by omega
            _ ≤ 42 * (K + 1) ^ 2 := by nlinarith
        have hR : ((2 * m + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
        calc ((2 * m + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * 1 := by linarith
          _ ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P := mul_le_mul_of_nonneg_left hP_ge1 (by positivity)
      have hwin_step : ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤
          (42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwin_absorb (by positivity))
          (by positivity)
      have hfin_mul : (280 * ((K + 1 : ℕ) : ℝ) ^ 2 * P) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1 + 1) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        rw [pow_succ' _ (r + 1)]
        have hcoeff : (280 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 * P ≤
            ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) * P := by
          linarith [mul_le_mul_of_nonneg_right (by norm_num : (280 : ℝ) ≤ 2 ^ 15)
            (by positivity : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * P)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity))
          (by positivity)
      linarith [htot_R, hwin_bd, hsum_pair, hwin_step, hfin_mul]

/-! ## 4. `v₂`-Coset Even-to-Odd Fixed-Floor Dyadic Shell Lift (Zero `θ`-Loss) -/

/-- Lifts any odd-shell fixed-floor bound for `collatzExceptionalSetC c` across `v₂`-cosets. -/
theorem even_to_odd_fixed_floor_dyadic_lift_odd_c (c m₀ K : ℕ) (C ρ : ℝ)
    (hC_nn : 0 ≤ C) (hρ_nn : 0 ≤ ρ)
    (hodd_bd : ∀ m : ℕ, m ≤ K →
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          2 ^ m₀ < collatzOrbitMinC c u)).card : ℝ) ≤
        C * (2 : ℝ) ^ m * ρ) :
    dyadicShellDensity (collatzExceptionalSetC c (fun _ : ℕ => ((2 ^ m₀ : ℕ) : ℝ))) K ≤
      4 * C * ρ := by
  let E := collatzExceptionalSetC c (fun _ : ℕ => ((2 ^ m₀ : ℕ) : ℝ))
  let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E K).filter (fun n => v2 n = a)
  have hpart : dyadicShell E K = (Finset.range (K + 1)).biUnion fiber := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
    refine ⟨fun hn => ?_, fun ⟨_, _, hn, _⟩ => hn⟩
    have hn_mem := hn; rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn_mem
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_mem.1.1
    have hpow_lt : 2 ^ v2 n < 2 ^ (K + 1) :=
      lt_of_le_of_lt (Nat.le_of_dvd hn_pos (two_pow_v2_dvd hn_pos)) hn_mem.1.2
    exact ⟨v2 n, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt, hn, rfl⟩
  have hfiber_bd : ∀ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) ≤ C * (2 : ℝ) ^ (K - a) * ρ := by
    intro a ha; rw [Finset.mem_range] at ha
    have ha_le : a ≤ K := Nat.lt_succ_iff.mp ha
    have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha_le]
    have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
    have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈
        (oddDyadicShell (K - a + 1)).filter (fun u : ℕ => 2 ^ m₀ < collatzOrbitMinC c u) := by
      intro n hn
      rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_pos, hn_exc⟩, hvn⟩
      have hdvd_n : 2 ^ a ∣ n := by rw [← hvn]; exact two_pow_v2_dvd hn_pos
      have hu_odd : (n / 2 ^ a) % 2 = 1 := by rw [← hvn]; exact div_two_pow_v2_odd hn_pos
      have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd_n
      have hmin_le : collatzOrbitMinC c n ≤ collatzOrbitMinC c (n / 2 ^ a) := by
        conv_lhs => rw [← hn_eq]
        exact collatzOrbitMinC_pow2_mul_le c a (n / 2 ^ a)
      have hu_exc_nat : 2 ^ m₀ < collatzOrbitMinC c n := by
        dsimp only at hn_exc; exact_mod_cast hn_exc
      rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
      simp only [Nat.add_sub_cancel]
      exact ⟨⟨⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
        Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩, hu_odd⟩,
        lt_of_lt_of_le hu_exc_nat hmin_le⟩
    have hinj : Set.InjOn (fun n => n / 2 ^ a) (fiber a : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp only [fiber] at hn₁ hn₂
      rw [Finset.mem_coe, Finset.mem_filter, dyadicShell, Finset.mem_filter] at hn₁ hn₂
      have hd₁ : 2 ^ a ∣ n₁ := by rw [← hn₁.2]; exact two_pow_v2_dvd hn₁.1.2.1
      have hd₂ : 2 ^ a ∣ n₂ := by rw [← hn₂.2]; exact two_pow_v2_dvd hn₂.1.2.1
      change n₁ / 2 ^ a = n₂ / 2 ^ a at heq
      calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd₁).symm
        _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hd₂
    have hcard_le : ((fiber a).card : ℝ) ≤
        (((oddDyadicShell (K - a + 1)).filter (fun u : ℕ =>
          2 ^ m₀ < collatzOrbitMinC c u)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps hinj
    exact hcard_le.trans (hodd_bd (K - a) (Nat.sub_le K a))
  have hsum_pow : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
    have hnat : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), 2 ^ (n - a) ≤ 2 * 2 ^ n := fun n => by
      induction n with
      | zero => decide
      | succ k ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ']; omega
    exact_mod_cast hnat K
  have htot_card : ((dyadicShell E K).card : ℝ) ≤ 2 * C * (2 : ℝ) ^ K * ρ := by
    have hR_card : ((dyadicShell E K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by
      exact_mod_cast (by rw [hpart]; exact Finset.card_biUnion_le : (dyadicShell E K).card ≤ _)
    calc ((dyadicShell E K).card : ℝ)
        ≤ ∑ a ∈ Finset.range (K + 1), C * (2 : ℝ) ^ (K - a) * ρ := hR_card.trans (Finset.sum_le_sum hfiber_bd)
      _ = (C * ρ) * ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (C * ρ) * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hsum_pow (mul_nonneg hC_nn hρ_nn)
      _ = 2 * C * (2 : ℝ) ^ K * ρ := by ring
  unfold dyadicShellDensity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
  nlinarith [htot_card, show 0 ≤ C * (2 : ℝ) ^ K * ρ by positivity]

/-! ## 5. Principal Declaration `#236` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#236` (`0` Axioms):**
Unconditional odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) fixed-floor checkpoint drop confinement,
`r`-level odd-shell hierarchy with zero `c`-inflation in the prefactor, `v₂`-coset dyadic lift,
`oddCMinShell` witnesses for `c = 5, 17`, and `collatz_conjecture_closed = false`. -/
theorem odd_c_fixed_floor_checkpoint_hierarchy_and_dyadic_lift_core :
    (∀ (c m s S_val : ℕ), c % 2 = 1 → 4096 ≤ m → 16 * c ≤ 2 ^ (m / 32) →
      10 * (m / 22) - 8 * (m / 512) ≤ s → s ≤ 10 * (m / 22) →
      2 * s - (s / 16 + 1) ≤ S_val → S_val ≤ 2 * s + (s / 16 + 1) →
      let k_tgt := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val)
      16 * c * 2 ^ S_val ≤ 3 ^ s * 2 ^ m ∧
      3 ^ s ≤ 2 ^ S_val ∧
      10 * (k_tgt + 3) ≤ 9 * m ∧
      2 ^ k_tgt * 2 ^ S_val ≤ 3 ^ s * 2 ^ m ∧
      (∀ u ∈ oddDyadicShell (m + 1),
        (syrHalvingTupleC c s u).sum = S_val →
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val →
        Nat.iterate (syrOddStepC c) s u ∈
          oddDyadicShell (k_tgt + 1) ∪ oddDyadicShell (k_tgt + 2) ∪ oddDyadicShell (k_tgt + 3))) ∧
    (∀ (c r K m₀ m : ℕ), c % 2 = 1 → c % 3 ≠ 0 → 4096 ≤ m₀ → 16 * c ≤ 2 ^ (m₀ / 32) →
      m ≤ K → 9 ^ (r + 1) * m ≤ 10 ^ (r + 1) * m₀ →
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          2 ^ m₀ < collatzOrbitMinC c u)).card : ℝ) ≤
        ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
          (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) ∧
    (∀ (c m₀ K : ℕ) (C ρ : ℝ), 0 ≤ C → 0 ≤ ρ →
      (∀ m : ℕ, m ≤ K →
        (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
            2 ^ m₀ < collatzOrbitMinC c u)).card : ℝ) ≤
          C * (2 : ℝ) ^ m * ρ) →
      dyadicShellDensity (collatzExceptionalSetC c (fun _ : ℕ => ((2 ^ m₀ : ℕ) : ℝ))) K ≤
        4 * C * ρ) ∧
    (oddCMinShell 5 = 4 ∧ oddCMinShell 17 = 4) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ m s S_val hc hm hcm hsl hsh hSl hSh =>
     checkpoint_drop_and_window_odd_c hc m s S_val hm hcm hsl hsh hSl hSh,
   fun _ r K m₀ m hc hc3 hm₀ hcm0 hmK hg =>
     odd_fixed_floor_checkpoint_hierarchy_odd_c hc hc3 r K m₀ m hm₀ hcm0 hmK hg,
   even_to_odd_fixed_floor_dyadic_lift_odd_c,
   ⟨oddCMinShell_eq_four_of_le 5 (by decide), oddCMinShell_eq_four_of_le 17 (by decide)⟩,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCFixedFloorCheckpointCore

-- APAF Bioinformatics | OddCFixedFloorCheckpointCore.lean | Approved | 2026-12-24
