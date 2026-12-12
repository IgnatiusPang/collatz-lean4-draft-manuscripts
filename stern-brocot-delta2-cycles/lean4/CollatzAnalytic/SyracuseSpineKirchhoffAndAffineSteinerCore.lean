/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
import CollatzAnalytic.AboveValleyFiberAmplificationCore
import CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# Syracuse Spine Kirchhoff Identities & Two-Sided Affine Steiner-`κ = 9` Cycle Brackets

Implements Campaign 35 Tracks 35B and 35C:

1. **Multiple-of-`3` Pure-Dyadic Collapse (`Track 35B-1`):**
   Every multiple of `3` (`m ≥ 1`, `m % 3 = 0`) has no odd `shortcutStep` parent `(3*y+1)/2 = m`,
   so unconditionally (without non-periodicity) `ReachesSeed m n ↔ ∃ k, n = 2 ^ k * m`, capping
   `seedReachCount (ReachesSeed m) X ≤ Nat.log 2 X + 1` and proving zero natural density
   (establishing necessity of `a % 3 ≠ 0` in `H-B1`).
2. **`D`-Branch Syracuse Spine Kirchhoff Law (`Track 35B-2`):**
   For any non-periodic odd `u` with `3 ∤ u`, `2 * D` spine steps split `ReachesSeed u` and
   `seedReachCount (ReachesSeed u) X` identically into tail `ReachesSeed (2 ^ (2 * D) * u)`, `D`
   pairwise-disjoint odd Syracuse parent subtrees `syracuseSpineBranch u j`, and spine nodes
   `{2 ^ k * u : k < 2 * D}`.
3. **Two-Sided Scale-Matched Affine Steiner-`κ = 9` Bracket (`Track 35C`):**
   Pairs exact cycle log-drift `δ = ∑ log(1 + c / (3 * x_t))` with rational brackets
   `c ≤ (3 * x_min + c) * δ`, `3 * x_min * δ ≤ m * c ≤ (3 * x_max + c) * δ`, and uniform-in-`c`
   `TwoLogWuPadeKappa9` ceiling `x_min ≤ (C₉ / 3) * c * m * P ^ 9`.
-/

namespace CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AboveValleyFiberAmplificationCore
open CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore

/-! ## 1. Track 35B-1: Multiple-of-`3` Pure-Dyadic Collapse -/

private lemma syr_iterShortcut_zero_eq_zero : ∀ t : ℕ, iterShortcut t 0 = 0
  | 0 => rfl
  | t + 1 => by
      have h0 : shortcutStep 0 = 0 := by unfold shortcutStep; simp
      rw [iterShortcut, h0]
      exact syr_iterShortcut_zero_eq_zero t

private lemma syr_shortcutStep_eq_div3 {y m : ℕ} (hm3 : m % 3 = 0)
    (hstep : shortcutStep y = m) : y = 2 * m := by
  unfold shortcutStep at hstep
  by_cases he : y % 2 = 0
  · simp only [he, ↓reduceIte] at hstep; omega
  · simp only [he, ↓reduceIte] at hstep
    have hodd : y % 2 = 1 := by omega
    have h3y : (3 * y + 1) % 2 = 0 := by omega
    have hm2 : 3 * y + 1 = 2 * m := by omega
    omega

private lemma syr_iterShortcut_eq_div3_imp {t m n : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 0)
    (ht : iterShortcut t n = m) : ∃ k : ℕ, n = 2 ^ k * m := by
  induction t generalizing m with
  | zero =>
      rw [iterShortcut] at ht
      exact ⟨0, by simp [ht]⟩
  | succ t ih =>
      have hstep : shortcutStep (iterShortcut t n) = m := by
        have hadd := iterShortcut_add t 1 n
        rw [iterShortcut, iterShortcut] at hadd
        exact hadd.symm.trans ht
      have hy : iterShortcut t n = 2 * m := syr_shortcutStep_eq_div3 hm3 hstep
      have h2m3 : (2 * m) % 3 = 0 := by omega
      obtain ⟨k, hk⟩ := ih (by omega : 1 ≤ 2 * m) h2m3 hy
      exact ⟨k + 1, by rw [hk, pow_succ']; ring⟩

private lemma syr_add_one_le_two_pow : ∀ j : ℕ, j + 1 ≤ 2 ^ j
  | 0 => by decide
  | j + 1 => by
      have ih := syr_add_one_le_two_pow j
      have hp : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]
      omega

private lemma syr_nat_log_add_one_mul_le (r X : ℕ) (hr : 1 ≤ r)
    (hX : 2 ^ (2 * r) ≤ X) : (Nat.log 2 X + 1) * 2 ^ (r - 1) ≤ 2 * X := by
  let k := Nat.log 2 X
  have hk_ge : 2 * r ≤ k := by
    change 2 * r ≤ Nat.log 2 X
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2)
      (lt_of_lt_of_le (pow_pos (by decide) _) hX).ne').mpr hX
  have h1 : k + 1 ≤ 2 * (k - r + 1) := by omega
  have h2 : k - r + 1 ≤ 2 ^ (k - r) := syr_add_one_le_two_pow (k - r)
  have hk_eq : k - r + (r - 1) = k - 1 := by omega
  have hpow_le : 2 ^ (k - r) * 2 ^ (r - 1) ≤ X := by
    rw [← pow_add, hk_eq]
    have hpow_k : 2 ^ k ≤ X := Nat.pow_log_le_self 2 (by
      have hp : 0 < 2 ^ (2 * r) := pow_pos (by decide) _; omega)
    exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1)) hpow_k
  calc (k + 1) * 2 ^ (r - 1) ≤ (2 * 2 ^ (k - r)) * 2 ^ (r - 1) :=
        Nat.mul_le_mul_right _ (le_trans h1 (Nat.mul_le_mul_left 2 h2))
    _ = 2 * (2 ^ (k - r) * 2 ^ (r - 1)) := by ring
    _ ≤ 2 * X := Nat.mul_le_mul_left 2 hpow_le

/-- **Track 35B-1 (`div3_nonperiodic_reachesSeed_pure_dyadic`):**
Unconditionally for every `m ≥ 1` with `3 ∣ m`, `ReachesSeed m n ↔ ∃ k, n = 2^k * m`,
capping `seedReachCount (ReachesSeed m) X ≤ Nat.log 2 X + 1` and yielding zero natural density. -/
theorem div3_nonperiodic_reachesSeed_pure_dyadic {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 0) :
    (∀ n : ℕ, 1 ≤ n → (ReachesSeed m n ↔ ∃ k : ℕ, n = 2 ^ k * m)) ∧
    (∀ X : ℕ, seedReachCount (ReachesSeed m) X ≤ Nat.log 2 X + 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (seedReachCount (ReachesSeed m) X : ℝ) ≤ ε * (X : ℝ)) := by
  have hchar : ∀ n : ℕ, 1 ≤ n → (ReachesSeed m n ↔ ∃ k : ℕ, n = 2 ^ k * m) := by
    intro n _
    constructor
    · rintro ⟨t, ht⟩
      exact syr_iterShortcut_eq_div3_imp hm hm3 ht
    · rintro ⟨k, rfl⟩
      exact ⟨k, by simpa using iterShortcut_two_pow_mul (y := m) k k le_rfl⟩
  have hcard : ∀ X : ℕ, seedReachCount (ReachesSeed m) X ≤ Nat.log 2 X + 1 := by
    intro X
    classical
    unfold seedReachCount
    by_cases hX0 : X = 0
    · subst hX0; simp
    · have hsub : (Finset.Icc 1 X).filter (ReachesSeed m) ⊆
          (Finset.range (Nat.log 2 X + 1)).image (fun k => 2 ^ k * m) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        rcases (hchar n hn.1.1).mp hn.2 with ⟨k, rfl⟩
        have h2k_le : 2 ^ k ≤ X := by
          calc 2 ^ k = 2 ^ k * 1 := (mul_one _).symm
            _ ≤ 2 ^ k * m := Nat.mul_le_mul_left _ hm
            _ ≤ X := hn.1.2
        have hk_log : k ≤ Nat.log 2 X :=
          (Nat.le_log_iff_pow_le (by decide : 1 < 2) hX0).mpr h2k_le
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_range]))
  refine ⟨hchar, hcard, fun ε hε => ?_⟩
  let r : ℕ := Nat.ceil (2 / ε) + 2
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  refine ⟨2 ^ (2 * r), fun X hX => ?_⟩
  have hr_ge : (2 / ε) ≤ ((r - 1 : ℕ) : ℝ) := by
    have hreq : r - 1 = Nat.ceil (2 / ε) + 1 := by omega
    rw [hreq, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (2 / ε)]
  have hr_pow : (r - 1 : ℕ) ≤ 2 ^ (r - 1) := by
    have := syr_add_one_le_two_pow (r - 1); omega
  have h2pow_ge : (2 / ε) ≤ ((2 ^ (r - 1) : ℕ) : ℝ) :=
    hr_ge.trans (by exact_mod_cast hr_pow)
  have hnat : seedReachCount (ReachesSeed m) X * 2 ^ (r - 1) ≤ 2 * X :=
    le_trans (Nat.mul_le_mul_right _ (hcard X)) (syr_nat_log_add_one_mul_le r X hr1 hX)
  have hreal : (seedReachCount (ReachesSeed m) X : ℝ) * ((2 ^ (r - 1) : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    exact_mod_cast hnat
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
  have hcnt_nn : (0 : ℝ) ≤ (seedReachCount (ReachesSeed m) X : ℝ) := Nat.cast_nonneg _
  have hmul_eps : (seedReachCount (ReachesSeed m) X : ℝ) * (2 / ε) ≤
      (seedReachCount (ReachesSeed m) X : ℝ) * ((2 ^ (r - 1) : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left h2pow_ge hcnt_nn
  have h2div : (seedReachCount (ReachesSeed m) X : ℝ) * (2 / ε) ≤ 2 * (X : ℝ) :=
    hmul_eps.trans hreal
  have h2eps : 0 < 2 / ε := div_pos two_pos hε
  calc (seedReachCount (ReachesSeed m) X : ℝ) =
      ((seedReachCount (ReachesSeed m) X : ℝ) * (2 / ε)) * (ε / 2) := by
        field_simp [hε.ne']
    _ ≤ (2 * (X : ℝ)) * (ε / 2) := mul_le_mul_of_nonneg_right h2div (by positivity)
    _ = ε * (X : ℝ) := by ring

/-! ## 2. Track 35B-2: `D`-Branch Syracuse Spine Kirchhoff Identity -/

/-- The `j`-th odd Syracuse parent branching off the dyadic spine `2^k * u` (`3 ∤ u`). -/
def syracuseSpineBranch (u j : ℕ) : ℕ :=
  if u % 3 = 1 then (2 ^ (2 * j + 2) * u - 1) / 3 else (2 ^ (2 * j + 1) * u - 1) / 3

private lemma syr_two_pow_even_mod3 : ∀ j : ℕ, (2 ^ (2 * j)) % 3 = 1
  | 0 => by decide
  | j + 1 => by
      have ih := syr_two_pow_even_mod3 j
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
      omega

private lemma syr_two_pow_mul_mod3 (u k : ℕ) :
    (2 ^ (2 * k) * u) % 3 = u % 3 ∧ (2 ^ (2 * k + 1) * u) % 3 = (2 * u) % 3 := by
  have hmod := syr_two_pow_even_mod3 k
  constructor
  · rw [Nat.mul_mod, hmod, Nat.one_mul, Nat.mod_mod]
  · rw [pow_succ', mul_assoc, Nat.mul_mod 2 _, Nat.mul_mod (2 ^ (2 * k)) u,
      hmod, Nat.one_mul, Nat.mod_mod, ← Nat.mul_mod]

private lemma syr_nonperiodic_two_pow_mul {u : ℕ} (hu : 1 ≤ u)
    (hnp : ∀ t : ℕ, 1 ≤ t → iterShortcut t u ≠ u) (k : ℕ) :
    ∀ t : ℕ, 1 ≤ t → iterShortcut t (2 ^ k * u) ≠ 2 ^ k * u := by
  intro t ht heq
  by_cases htk : t ≤ k
  · have hpow := iterShortcut_two_pow_mul (y := u) k t htk
    rw [heq] at hpow
    have hlt : 2 ^ (k - t) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    have hmul := Nat.mul_lt_mul_of_pos_right hlt hu
    omega
  · have hgt : k < t := by omega
    have hadd1 := iterShortcut_add k (t - k) (2 ^ k * u)
    rw [show k + (t - k) = t by omega, iterShortcut_two_pow_mul (y := u) k k le_rfl,
      Nat.sub_self, pow_zero, one_mul] at hadd1
    have htk_eq : iterShortcut (t - k) u = 2 ^ k * u := hadd1.symm.trans heq
    have hadd2 := iterShortcut_add (t - k) k u
    rw [show t - k + k = t by omega, htk_eq, iterShortcut_two_pow_mul (y := u) k k le_rfl,
      Nat.sub_self, pow_zero, one_mul] at hadd2
    exact hnp t ht hadd2

private lemma syr_spineBranch_props {u : ℕ} (hu : 1 ≤ u) (_hodd : u % 2 = 1) (hu3 : u % 3 ≠ 0)
    (j : ℕ) :
    let w := syracuseSpineBranch u j
    1 ≤ w ∧ w % 2 = 1 ∧
      shortcutStep w = (if u % 3 = 1 then 2 ^ (2 * j + 1) * u else 2 ^ (2 * j) * u) := by
  let q := 2 ^ (2 * j) * u
  have hq_ge : 1 ≤ q := Nat.mul_pos (pow_pos (by decide) _) hu
  have hq_mod3 : q % 3 = u % 3 := (syr_two_pow_mul_mod3 u j).1
  by_cases hu1 : u % 3 = 1
  · have hw_def : syracuseSpineBranch u j = (4 * q - 1) / 3 := by
      unfold syracuseSpineBranch
      simp only [hu1, ↓reduceIte]
      dsimp [q]; rw [show 2 * j + 2 = 2 * j + 2 by rfl, pow_add]; ring_nf
    have h4q_mod3 : (4 * q) % 3 = 1 := by omega
    have h4q_mod2 : (4 * q - 1) % 2 = 1 := by omega
    have hdiv3 : 3 * ((4 * q - 1) / 3) = 4 * q - 1 := by omega
    have hmod2 : ((4 * q - 1) / 3) % 2 = 1 := by omega
    have hstep : shortcutStep ((4 * q - 1) / 3) = 2 * q := by
      unfold shortcutStep
      simp only [show ((4 * q - 1) / 3) % 2 ≠ 0 by omega, ↓reduceIte]
      omega
    have h2q_eq : 2 * q = 2 ^ (2 * j + 1) * u := by dsimp [q]; rw [pow_succ']; ring
    rw [hw_def]
    exact ⟨by omega, hmod2, by simp [hu1, hstep, h2q_eq]⟩
  · have hu2 : u % 3 = 2 := by omega
    have hw_def : syracuseSpineBranch u j = (2 * q - 1) / 3 := by
      unfold syracuseSpineBranch
      simp only [hu1, ↓reduceIte]
      dsimp [q]; rw [pow_succ']; ring_nf
    have h2q_mod3 : (2 * q) % 3 = 1 := by omega
    have h2q_mod2 : (2 * q - 1) % 2 = 1 := by omega
    have hdiv3 : 3 * ((2 * q - 1) / 3) = 2 * q - 1 := by omega
    have hmod2 : ((2 * q - 1) / 3) % 2 = 1 := by omega
    have hstep : shortcutStep ((2 * q - 1) / 3) = q := by
      unfold shortcutStep
      simp only [show ((2 * q - 1) / 3) % 2 ≠ 0 by omega, ↓reduceIte]
      omega
    rw [hw_def]
    exact ⟨by omega, hmod2, by simp [hu1, hstep, q]⟩

private lemma syr_two_step_kirchhoff {u : ℕ} (hu : 1 ≤ u) (hu3 : u % 3 ≠ 0)
    (hnp : ∀ t : ℕ, 1 ≤ t → iterShortcut t u ≠ u) (j X : ℕ) :
    let m := 2 ^ (2 * j) * u
    (∀ n : ℕ, 1 ≤ n →
      (ReachesSeed m n ↔
        n = m ∨ n = 2 * m ∨ ReachesSeed (syracuseSpineBranch u j) n ∨ ReachesSeed (4 * m) n)) ∧
    (∀ n : ℕ, ¬ (ReachesSeed (syracuseSpineBranch u j) n ∧ ReachesSeed (4 * m) n)) ∧
    (seedReachCount (ReachesSeed m) X =
      seedReachCount (ReachesSeed (4 * m)) X +
        seedReachCount (ReachesSeed (syracuseSpineBranch u j)) X +
        (if m ≤ X then 1 else 0) + (if 2 * m ≤ X then 1 else 0)) := by
  intro m
  have hm1 : 1 ≤ m := Nat.mul_pos (pow_pos (by decide) _) hu
  have h2m1 : 1 ≤ 2 * m := by omega
  have hm_np := syr_nonperiodic_two_pow_mul hu hnp (2 * j)
  have h2m_np := syr_nonperiodic_two_pow_mul hu hnp (2 * j + 1)
  have hsplit_m := nonperiodic_reachesSeed_kirchhoff_split hm1 hm_np
  have hsplit_2m := nonperiodic_reachesSeed_kirchhoff_split h2m1 (by
    simpa [show 2 ^ (2 * j + 1) * u = 2 * m by dsimp [m]; rw [pow_succ']; ring] using h2m_np)
  have hm_mod := (syr_two_pow_mul_mod3 u j).1
  by_cases hu1 : u % 3 = 1
  · have hm3 : m % 3 ≠ 2 := by dsimp [m]; omega
    have h2m3 : (2 * m) % 3 = 2 := by dsimp [m]; omega
    have hw_eq : (2 * (2 * m) - 1) / 3 = syracuseSpineBranch u j := by
      unfold syracuseSpineBranch
      simp only [hu1, ↓reduceIte]
      dsimp [m]; rw [show 2 * j + 2 = 2 * j + 1 + 1 by omega, pow_add, pow_add]; ring_nf
    have hA := hsplit_m.1 hm3
    have hB := hsplit_2m.2 h2m3
    rw [hw_eq, show 2 * (2 * m) = 4 * m by ring] at hB
    refine ⟨fun n hn => ?_, fun n ⟨hw, h4⟩ => hB.1 n ⟨h4, hw⟩, ?_⟩
    · rw [hA.1 n hn, hB.2.1 n (by omega)]
      tauto
    · rw [hA.2 X, hB.2.2 X]
      omega
  · have hm3 : m % 3 = 2 := by dsimp [m]; omega
    have h2m3 : (2 * m) % 3 ≠ 2 := by dsimp [m]; omega
    have hw_eq : (2 * m - 1) / 3 = syracuseSpineBranch u j := by
      unfold syracuseSpineBranch
      simp only [hu1, ↓reduceIte]
      dsimp [m]; rw [pow_succ']; ring_nf
    have hA := hsplit_m.2 hm3
    have hB := hsplit_2m.1 h2m3
    rw [hw_eq] at hA
    rw [show 2 * (2 * m) = 4 * m by ring] at hB
    have hdisj : ∀ n : ℕ, ¬ (ReachesSeed (syracuseSpineBranch u j) n ∧ ReachesSeed (4 * m) n) := by
      intro n ⟨hw, h4⟩
      have h4_reaches_2m : ReachesSeed (2 * m) n :=
        reachesSeed_trans h4 ⟨1, by
          rw [iterShortcut]
          unfold shortcutStep
          simp [iterShortcut, show (4 * m) % 2 = 0 by omega, show 4 * m / 2 = 2 * m by omega]⟩
      exact hA.1 n ⟨h4_reaches_2m, hw⟩
    refine ⟨fun n hn => ?_, hdisj, ?_⟩
    · rw [hA.2.1 n hn, hB.1 n (by omega)]
      tauto
    · rw [hA.2.2 X, hB.2 X]
      omega

/-- **Track 35B-2 (`odd_coprime3_syracuse_spine_kirchhoff_split`):**
For any non-periodic odd `u ≥ 1` (`3 ∤ u`) and `D : ℕ`, `2 * D` spine steps partition
`ReachesSeed u` and `seedReachCount (ReachesSeed u) X` identically into tail `2^(2*D)*u`,
`D` pairwise-disjoint odd Syracuse parent trees `syracuseSpineBranch u j`, and spine nodes. -/
theorem odd_coprime3_syracuse_spine_kirchhoff_split {u : ℕ} (hu : 1 ≤ u) (hodd : u % 2 = 1)
    (hu3 : u % 3 ≠ 0) (hnp : ∀ t : ℕ, 1 ≤ t → iterShortcut t u ≠ u) (D : ℕ) :
    (∀ j : ℕ, 1 ≤ syracuseSpineBranch u j ∧ syracuseSpineBranch u j % 2 = 1 ∧
      shortcutStep (syracuseSpineBranch u j) =
        (if u % 3 = 1 then 2 ^ (2 * j + 1) * u else 2 ^ (2 * j) * u)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (ReachesSeed u n ↔
        (∃ k < 2 * D, n = 2 ^ k * u) ∨
        (∃ j < D, ReachesSeed (syracuseSpineBranch u j) n) ∨
        ReachesSeed (2 ^ (2 * D) * u) n)) ∧
    (∀ j₁ < D, ∀ j₂ < D, j₁ ≠ j₂ → ∀ n : ℕ,
      ¬ (ReachesSeed (syracuseSpineBranch u j₁) n ∧ ReachesSeed (syracuseSpineBranch u j₂) n)) ∧
    (∀ j < D, ∀ n : ℕ,
      ¬ (ReachesSeed (syracuseSpineBranch u j) n ∧ ReachesSeed (2 ^ (2 * D) * u) n)) ∧
    (∀ X : ℕ,
      seedReachCount (ReachesSeed u) X =
        seedReachCount (ReachesSeed (2 ^ (2 * D) * u)) X +
        (∑ j ∈ Finset.range D, seedReachCount (ReachesSeed (syracuseSpineBranch u j)) X) +
        (∑ k ∈ Finset.range (2 * D), (if 2 ^ k * u ≤ X then 1 else 0))) := by
  refine ⟨fun j => syr_spineBranch_props hu hodd hu3 j, ?_⟩
  induction D with
  | zero =>
      refine ⟨fun n _ => ?_, fun j₁ hj₁ => by omega, fun j hj => by omega, fun X => by simp⟩
      simp
  | succ D ih =>
      rcases ih with ⟨ih_char, ih_disj_bb, ih_disj_bt, ih_cnt⟩
      have hstep := fun X => syr_two_step_kirchhoff hu hu3 hnp D X
      have h4_eq : 4 * (2 ^ (2 * D) * u) = 2 ^ (2 * (D + 1)) * u := by
        rw [show 2 * (D + 1) = 2 * D + 2 by omega, pow_add]; ring
      have h2_eq : 2 * (2 ^ (2 * D) * u) = 2 ^ (2 * D + 1) * u := by rw [pow_succ']; ring
      have hchar_succ : ∀ n : ℕ, 1 ≤ n →
          (ReachesSeed u n ↔
            (∃ k < 2 * (D + 1), n = 2 ^ k * u) ∨
            (∃ j < D + 1, ReachesSeed (syracuseSpineBranch u j) n) ∨
            ReachesSeed (2 ^ (2 * (D + 1)) * u) n) := by
        intro n hn
        rw [ih_char n hn, (hstep 0).1 n hn]
        rw [h4_eq, h2_eq]
        constructor
        · rintro (⟨k, hk, rfl⟩ | ⟨j, hj, hbr⟩ | htail)
          · exact Or.inl ⟨k, by omega, rfl⟩
          · exact Or.inr (Or.inl ⟨j, by omega, hbr⟩)
          · rcases htail with rfl | rfl | hbr | htail'
            · exact Or.inl ⟨2 * D, by omega, rfl⟩
            · exact Or.inl ⟨2 * D + 1, by omega, rfl⟩
            · exact Or.inr (Or.inl ⟨D, by omega, hbr⟩)
            · exact Or.inr (Or.inr htail')
        · rintro (⟨k, hk, rfl⟩ | ⟨j, hj, hbr⟩ | htail')
          · by_cases hkD : k < 2 * D
            · exact Or.inl ⟨k, hkD, rfl⟩
            · have hk_cases : k = 2 * D ∨ k = 2 * D + 1 := by omega
              rcases hk_cases with rfl | rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · by_cases hjD : j < D
            · exact Or.inr (Or.inl ⟨j, hjD, hbr⟩)
            · have : j = D := by omega
              subst this; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbr))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htail'))))
      have h4_to_2D : ∀ n : ℕ, ReachesSeed (2 ^ (2 * (D + 1)) * u) n → ReachesSeed (2 ^ (2 * D) * u) n := by
        intro n hn
        refine reachesSeed_trans hn ⟨2, ?_⟩
        rw [← h4_eq]
        have hstep1 : shortcutStep (4 * (2 ^ (2 * D) * u)) = 2 * (2 ^ (2 * D) * u) := by
          unfold shortcutStep
          simp [show (4 * (2 ^ (2 * D) * u)) % 2 = 0 by omega, show 4 * (2 ^ (2 * D) * u) / 2 = 2 * (2 ^ (2 * D) * u) by omega]
        have hstep2 : shortcutStep (2 * (2 ^ (2 * D) * u)) = 2 ^ (2 * D) * u := by
          unfold shortcutStep
          simp [show (2 * (2 ^ (2 * D) * u)) % 2 = 0 by omega, show 2 * (2 ^ (2 * D) * u) / 2 = 2 ^ (2 * D) * u by omega]
        rw [iterShortcut, hstep1, iterShortcut, hstep2, iterShortcut]
      have hD_to_2D : ∀ n : ℕ, ReachesSeed (syracuseSpineBranch u D) n → ReachesSeed (2 ^ (2 * D) * u) n := by
        intro n hn
        have hpr := syr_spineBranch_props hu hodd hu3 D
        by_cases hu1 : u % 3 = 1
        · have hsc : shortcutStep (syracuseSpineBranch u D) = 2 * (2 ^ (2 * D) * u) := by
            simpa [hu1, h2_eq] using hpr.2.2
          have hstep2 : shortcutStep (2 * (2 ^ (2 * D) * u)) = 2 ^ (2 * D) * u := by
            unfold shortcutStep
            simp [show (2 * (2 ^ (2 * D) * u)) % 2 = 0 by omega, show 2 * (2 ^ (2 * D) * u) / 2 = 2 ^ (2 * D) * u by omega]
          exact reachesSeed_trans hn ⟨2, by rw [iterShortcut, hsc, iterShortcut, hstep2, iterShortcut]⟩
        · have hsc : shortcutStep (syracuseSpineBranch u D) = 2 ^ (2 * D) * u := by
            simpa [hu1] using hpr.2.2
          exact reachesSeed_trans hn ⟨1, by rw [iterShortcut, hsc, iterShortcut]⟩
      have hdisj_bb_succ : ∀ j₁ < D + 1, ∀ j₂ < D + 1, j₁ ≠ j₂ → ∀ n : ℕ,
          ¬ (ReachesSeed (syracuseSpineBranch u j₁) n ∧ ReachesSeed (syracuseSpineBranch u j₂) n) := by
        intro j₁ hj₁ j₂ hj₂ hne n ⟨h1, h2⟩
        by_cases h1D : j₁ < D
        · by_cases h2D : j₂ < D
          · exact ih_disj_bb j₁ h1D j₂ h2D hne n ⟨h1, h2⟩
          · have hj2 : j₂ = D := by omega
            rw [hj2] at h2
            exact ih_disj_bt j₁ h1D n ⟨h1, hD_to_2D n h2⟩
        · have hj1 : j₁ = D := by omega
          rw [hj1] at h1
          have h2D : j₂ < D := by omega
          exact ih_disj_bt j₂ h2D n ⟨h2, hD_to_2D n h1⟩
      have hdisj_bt_succ : ∀ j < D + 1, ∀ n : ℕ,
          ¬ (ReachesSeed (syracuseSpineBranch u j) n ∧ ReachesSeed (2 ^ (2 * (D + 1)) * u) n) := by
        intro j hj n ⟨h1, h2⟩
        by_cases hjD : j < D
        · exact ih_disj_bt j hjD n ⟨h1, h4_to_2D n h2⟩
        · have hjD_eq : j = D := by omega
          rw [hjD_eq] at h1
          have hdt := (hstep 0).2.1 n
          rw [h4_eq] at hdt
          exact hdt ⟨h1, h2⟩
      have hcnt_succ : ∀ X : ℕ,
          seedReachCount (ReachesSeed u) X =
            seedReachCount (ReachesSeed (2 ^ (2 * (D + 1)) * u)) X +
            (∑ j ∈ Finset.range (D + 1), seedReachCount (ReachesSeed (syracuseSpineBranch u j)) X) +
            (∑ k ∈ Finset.range (2 * (D + 1)), (if 2 ^ k * u ≤ X then 1 else 0)) := by
        intro X
        have hs := (hstep X).2.2
        rw [h4_eq, h2_eq] at hs
        have hsum_j : ∑ j ∈ Finset.range (D + 1), seedReachCount (ReachesSeed (syracuseSpineBranch u j)) X =
            (∑ j ∈ Finset.range D, seedReachCount (ReachesSeed (syracuseSpineBranch u j)) X) +
              seedReachCount (ReachesSeed (syracuseSpineBranch u D)) X := Finset.sum_range_succ _ D
        have hsum_k : ∑ k ∈ Finset.range (2 * (D + 1)), (if 2 ^ k * u ≤ X then 1 else 0) =
            (∑ k ∈ Finset.range (2 * D), (if 2 ^ k * u ≤ X then 1 else 0)) +
              (if 2 ^ (2 * D) * u ≤ X then 1 else 0) + (if 2 ^ (2 * D + 1) * u ≤ X then 1 else 0) := by
          rw [show 2 * (D + 1) = (2 * D + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        rw [ih_cnt X, hs, hsum_j, hsum_k]
        omega
      exact ⟨hchar_succ, hdisj_bb_succ, hdisj_bt_succ, hcnt_succ⟩

/-! ## 3. Track 35C: Two-Sided Scale-Matched Affine Steiner-`κ = 9` Bracket -/

private lemma steiner_div_one_add_le_log {u : ℝ} (hu : 0 < u) :
    u / (1 + u) ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hexp : 1 + (-(u / (1 + u))) ≤ Real.exp (-(u / (1 + u))) := by linarith [Real.add_one_le_exp (-(u / (1 + u)))]
  have hid : 1 - u / (1 + u) = (1 + u)⁻¹ := by field_simp [h1u.ne']; ring
  have hle_exp : (1 + u)⁻¹ ≤ Real.exp (-(u / (1 + u))) := by
    calc (1 + u)⁻¹ = 1 + (-(u / (1 + u))) := by linarith [hid]
      _ ≤ Real.exp (-(u / (1 + u))) := hexp
  have hlog := Real.log_le_log (inv_pos.mpr h1u) hle_exp
  rw [Real.log_inv, Real.log_exp] at hlog
  linarith

private lemma steiner_log_one_add_le {u : ℝ} (hu : 0 < u) :
    Real.log (1 + u) ≤ u := by
  have h1u : 0 < 1 + u := by linarith
  have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  simpa [Real.log_exp] using Real.log_le_log h1u hexp

private lemma steiner_log_sum_identity {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (hc : 1 ≤ c) (hx : ∀ t : Fin m, c < x t)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) :
    ((∑ t : Fin m, a t : ℕ) : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 =
      ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hx_pos : ∀ t : Fin m, (0 : ℝ) < (x t : ℝ) := fun t => by
    have : 1 ≤ x t := by have := hx t; omega
    exact_mod_cast this
  have hstepR : ∀ t : Fin m,
      (2 : ℝ) ^ (a t) * (x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : ℝ) =
        3 * (x t : ℝ) * (1 + (c : ℝ) / (3 * (x t : ℝ))) := by
    intro t
    have hx_ne : (x t : ℝ) ≠ 0 := (hx_pos t).ne'
    have hs : (2 : ℝ) ^ (a t) * (x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : ℝ) = 3 * (x t : ℝ) + (c : ℝ) := by
      exact_mod_cast hstep t
    rw [hs]
    field_simp [hx_ne]
  have hprod_eq : (2 : ℝ) ^ (∑ t : Fin m, a t) * ∏ t : Fin m, (x t : ℝ) =
      (3 : ℝ) ^ m * (∏ t : Fin m, (x t : ℝ)) * ∏ t : Fin m, (1 + (c : ℝ) / (3 * (x t : ℝ))) := by
    have hrot : ∏ t : Fin m, (x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : ℝ) =
        ∏ t : Fin m, (x t : ℝ) := by
      let σ : Fin m ≃ Fin m :=
        { toFun := fun t => ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
          invFun := fun t => ⟨(t.1 + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
          left_inv := fun t => by
            ext; simp only [Nat.mod_add_mod]
            rw [show t.1 + 1 + (m - 1) = t.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
          right_inv := fun t => by
            ext; simp only [Nat.mod_add_mod]
            rw [show t.1 + (m - 1) + 1 = t.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt] }
      exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
    calc (2 : ℝ) ^ (∑ t : Fin m, a t) * ∏ t : Fin m, (x t : ℝ)
        = (∏ t : Fin m, (2 : ℝ) ^ (a t)) *
            ∏ t : Fin m, (x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : ℝ) := by
              rw [hrot, Finset.prod_pow_eq_pow_sum]
      _ = ∏ t : Fin m, ((2 : ℝ) ^ (a t) * (x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : ℝ)) := by
            rw [← Finset.prod_mul_distrib]
      _ = ∏ t : Fin m, (3 * (x t : ℝ) * (1 + (c : ℝ) / (3 * (x t : ℝ)))) :=
            Finset.prod_congr rfl fun t _ => hstepR t
      _ = (∏ _t : Fin m, (3 : ℝ)) * (∏ t : Fin m, (x t : ℝ)) *
            ∏ t : Fin m, (1 + (c : ℝ) / (3 * (x t : ℝ))) := by
            simp only [Finset.prod_mul_distrib]
      _ = (3 : ℝ) ^ m * (∏ t : Fin m, (x t : ℝ)) *
            ∏ t : Fin m, (1 + (c : ℝ) / (3 * (x t : ℝ))) := by
            simp [Finset.prod_const, Finset.card_univ]
  have hprodx_pos : 0 < ∏ t : Fin m, (x t : ℝ) := Finset.prod_pos fun t _ => hx_pos t
  have hfactor_pos : ∀ t : Fin m, 0 < 1 + (c : ℝ) / (3 * (x t : ℝ)) := fun t => by
    positivity [hx_pos t]
  have hpow_eq : (2 : ℝ) ^ (∑ t : Fin m, a t) =
      (3 : ℝ) ^ m * ∏ t : Fin m, (1 + (c : ℝ) / (3 * (x t : ℝ))) := by
    have hmul := mul_right_cancel₀ hprodx_pos.ne' (by
      calc (2 : ℝ) ^ (∑ t : Fin m, a t) * ∏ t : Fin m, (x t : ℝ)
          = ((3 : ℝ) ^ m * ∏ t : Fin m, (1 + (c : ℝ) / (3 * (x t : ℝ)))) *
              ∏ t : Fin m, (x t : ℝ) := by rw [hprod_eq]; ring)
    exact hmul
  have hlog := congrArg Real.log hpow_eq
  rw [Real.log_pow, Real.log_mul (pow_pos (by norm_num) _).ne'
    (Finset.prod_pos fun t _ => hfactor_pos t).ne', Real.log_pow,
    Real.log_prod (fun t _ => (hfactor_pos t).ne')] at hlog
  linarith

/-- **Track 35C (`scale_matched_affine_cycle_two_sided_steiner_and_kappa9_bracket`):**
For any scale-matched primitive `3x + c` cycle (`c < x_t` everywhere), proves the exact log-drift
sum identity, two-sided rational Steiner brackets `(3*x_min + c)*δ ≥ c`, `3*x_min*δ ≤ m*c ≤
(3*x_max + c)*δ`, and uniform-in-`c` `κ = 9` Archimedean cap `x_min ≤ (C₉ / 3) * c * m * P^9`. -/
theorem scale_matched_affine_cycle_two_sided_steiner_and_kappa9_bracket :
    (∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ) (x_min x_max : ℕ),
      1 ≤ c → (∀ t : Fin m, c < x t ∧ 1 ≤ a t) →
      (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
      (∃ t₀ : Fin m, x t₀ = x_min) → (∃ t₁ : Fin m, x t₁ = x_max) →
      (∀ t : Fin m, x_min ≤ x t ∧ x t ≤ x_max) →
      let P := ∑ t : Fin m, a t
      let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
      0 < δ ∧
      δ = ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) ∧
      (c : ℝ) ≤ (3 * (x_min : ℝ) + (c : ℝ)) * δ ∧
      (m : ℝ) * (c : ℝ) ≤ (3 * (x_max : ℝ) + (c : ℝ)) * δ ∧
      3 * (x_min : ℝ) * δ ≤ (m : ℝ) * (c : ℝ)) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ) (x_min : ℕ),
        1 ≤ c → (∀ t : Fin m, c < x t ∧ 1 ≤ a t) →
        (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
        (∀ t : Fin m, x_min ≤ x t) →
        (x_min : ℝ) ≤ (C₉ / 3) * (c : ℝ) * (m : ℝ) * (((∑ t : Fin m, a t : ℕ) : ℝ) ^ 9)) := by
  have hpart1 : ∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ) (x_min x_max : ℕ),
      1 ≤ c → (∀ t : Fin m, c < x t ∧ 1 ≤ a t) →
      (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
      (∃ t₀ : Fin m, x t₀ = x_min) → (∃ t₁ : Fin m, x t₁ = x_max) →
      (∀ t : Fin m, x_min ≤ x t ∧ x t ≤ x_max) →
      let P := ∑ t : Fin m, a t
      let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
      0 < δ ∧
      δ = ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) ∧
      (c : ℝ) ≤ (3 * (x_min : ℝ) + (c : ℝ)) * δ ∧
      (m : ℝ) * (c : ℝ) ≤ (3 * (x_max : ℝ) + (c : ℝ)) * δ ∧
      3 * (x_min : ℝ) * δ ≤ (m : ℝ) * (c : ℝ) := by
    intro c m hm x a x_min x_max hc hxa hstep ht0 ht1 hbnds P δ
    have hx : ∀ t : Fin m, c < x t := fun t => (hxa t).1
    have hid : δ = ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) :=
      steiner_log_sum_identity hm x a hc hx hstep
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hterm_pos : ∀ t : Fin m, 0 < Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) := fun t => by
      have hx_pos : (0 : ℝ) < (x t : ℝ) := by have := hx t; exact_mod_cast (by omega : 1 ≤ x t)
      exact Real.log_pos (by linarith [div_pos hc_pos (by linarith : 0 < 3 * (x t : ℝ))])
    have hδ_pos : 0 < δ := by
      rw [hid]
      rcases ht0 with ⟨t₀, _⟩
      exact Finset.sum_pos (fun t _ => hterm_pos t) ⟨t₀, Finset.mem_univ t₀⟩
    have hterm_lb : ∀ t : Fin m,
        (c : ℝ) / (3 * (x t : ℝ) + (c : ℝ)) ≤ Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) := by
      intro t
      have hx_pos : (0 : ℝ) < (x t : ℝ) := by have := hx t; exact_mod_cast (by omega : 1 ≤ x t)
      have hu_pos : 0 < (c : ℝ) / (3 * (x t : ℝ)) := by positivity
      have hid_u : (c : ℝ) / (3 * (x t : ℝ)) / (1 + (c : ℝ) / (3 * (x t : ℝ))) =
          (c : ℝ) / (3 * (x t : ℝ) + (c : ℝ)) := by
        field_simp [hx_pos.ne']
      linarith [steiner_div_one_add_le_log hu_pos]
    have hsingle_lb : (c : ℝ) ≤ (3 * (x_min : ℝ) + (c : ℝ)) * δ := by
      rcases ht0 with ⟨t₀, ht0_eq⟩
      have h3c_pos : 0 < 3 * (x_min : ℝ) + (c : ℝ) := by positivity
      have hterm0 : (c : ℝ) / (3 * (x_min : ℝ) + (c : ℝ)) ≤ δ := by
        rw [hid, ← ht0_eq]
        exact (hterm_lb t₀).trans (Finset.single_le_sum (fun t _ => (hterm_pos t).le) (Finset.mem_univ t₀))
      have h1 := (div_le_iff₀ h3c_pos).mp hterm0
      linarith
    have hsum_lb : (m : ℝ) * (c : ℝ) ≤ (3 * (x_max : ℝ) + (c : ℝ)) * δ := by
      have h3max_pos : 0 < 3 * (x_max : ℝ) + (c : ℝ) := by positivity
      have hpt : ∀ t : Fin m, (c : ℝ) / (3 * (x_max : ℝ) + (c : ℝ)) ≤
          Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) := fun t => by
        have hle_max : (x t : ℝ) ≤ (x_max : ℝ) := by exact_mod_cast (hbnds t).2
        have hpos_xt : 0 < 3 * (x t : ℝ) + (c : ℝ) := by positivity
        have h1 : (c : ℝ) / (3 * (x_max : ℝ) + (c : ℝ)) ≤ (c : ℝ) / (3 * (x t : ℝ) + (c : ℝ)) :=
          div_le_div_of_nonneg_left hc_pos.le hpos_xt (by linarith)
        exact h1.trans (hterm_lb t)
      have hsum : (m : ℝ) * ((c : ℝ) / (3 * (x_max : ℝ) + (c : ℝ))) ≤ δ := by
        calc (m : ℝ) * ((c : ℝ) / (3 * (x_max : ℝ) + (c : ℝ)))
            = ∑ _t : Fin m, (c : ℝ) / (3 * (x_max : ℝ) + (c : ℝ)) := by
                simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) :=
                Finset.sum_le_sum fun t _ => hpt t
          _ = δ := hid.symm
      rw [mul_div_assoc', div_le_iff₀ h3max_pos] at hsum
      linarith
    have hsum_ub : 3 * (x_min : ℝ) * δ ≤ (m : ℝ) * (c : ℝ) := by
      rcases ht0 with ⟨t₀, ht0_eq⟩
      have hmin_ge : 1 ≤ x_min := by
        have := hx t₀; omega
      have hxmin_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hmin_ge
      have hpt : ∀ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) ≤ (c : ℝ) / (3 * (x_min : ℝ)) := by
        intro t
        have hx_pos : (0 : ℝ) < (x t : ℝ) := by have := hx t; exact_mod_cast (by omega : 1 ≤ x t)
        have hle_min : (x_min : ℝ) ≤ (x t : ℝ) := by exact_mod_cast (hbnds t).1
        have hlog_u := steiner_log_one_add_le (u := (c : ℝ) / (3 * (x t : ℝ))) (by positivity)
        have hdiv : (c : ℝ) / (3 * (x t : ℝ)) ≤ (c : ℝ) / (3 * (x_min : ℝ)) :=
          div_le_div_of_nonneg_left hc_pos.le (by positivity) (by linarith)
        exact hlog_u.trans hdiv
      have hsum : δ ≤ (m : ℝ) * ((c : ℝ) / (3 * (x_min : ℝ))) := by
        calc δ = ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) := hid
          _ ≤ ∑ _t : Fin m, (c : ℝ) / (3 * (x_min : ℝ)) :=
                Finset.sum_le_sum fun t _ => hpt t
          _ = (m : ℝ) * ((c : ℝ) / (3 * (x_min : ℝ))) := by
                simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_div_assoc', le_div_iff₀ (by positivity : 0 < 3 * (x_min : ℝ))] at hsum
      linarith
    exact ⟨hδ_pos, hid, hsingle_lb, hsum_lb, hsum_ub⟩
  refine ⟨hpart1, ?_⟩
  obtain ⟨C₉, _, hC9_pos, hmeasure⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨C₉, hC9_pos, fun {c m} hm x a x_min hc hxa hstep hmin => ?_⟩
  let x_max := Finset.sup' Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
  let x_true_min := Finset.inf' Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
  have hmax_mem : ∃ t₁ : Fin m, x t₁ = x_max := by
    obtain ⟨t₁, _, ht₁⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
    exact ⟨t₁, ht₁.symm⟩
  have hmin_mem : ∃ t₀ : Fin m, x t₀ = x_true_min := by
    obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
    exact ⟨t₀, ht₀.symm⟩
  have hbnds : ∀ t : Fin m, x_true_min ≤ x t ∧ x t ≤ x_max := fun t =>
    ⟨Finset.inf'_le x (Finset.mem_univ t), Finset.le_sup' x (Finset.mem_univ t)⟩
  have hxmin_le : (x_min : ℝ) ≤ (x_true_min : ℝ) := by
    rcases hmin_mem with ⟨t₀, ht₀⟩
    exact_mod_cast ht₀ ▸ hmin t₀
  have hst := hpart1 hm x a x_true_min x_max hc hxa hstep hmin_mem hmax_mem hbnds
  rcases hst with ⟨hδ_pos, _, _, _, h3_ub⟩
  have hxa' : ∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t := fun t =>
    ⟨by have := (hxa t).1; omega, (hxa t).2⟩
  have hdich := affine_syracuse_trapping_basin_and_product_drift_dichotomy.2 hm x a hc hxa' hstep
  have hm_lt_P : m < ∑ t : Fin m, a t := (hdich.2.1 (fun t => (hxa t).1)).2.2.1
  let P := ∑ t : Fin m, a t
  have hP1 : 1 ≤ P := by dsimp [P]; omega
  have hmP : m ≤ P := by dsimp [P]; omega
  have hm9 := hmeasure P m hP1 hmP
  have hpow9 : ((P : ℝ) ^ (9 : ℝ)) = (P : ℝ) ^ 9 := Real.rpow_natCast (P : ℝ) 9
  rw [hpow9, abs_of_pos hδ_pos] at hm9
  have hδ_lb : (1 : ℝ) ≤ ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) * (C₉ * (P : ℝ) ^ 9) := hm9
  have h3true : 3 * (x_true_min : ℝ) ≤ (m : ℝ) * (c : ℝ) * (C₉ * (P : ℝ) ^ 9) := by
    have hCP_pos : 0 ≤ C₉ * (P : ℝ) ^ 9 := by positivity
    have h1 := mul_le_mul_of_nonneg_right h3_ub hCP_pos
    have hxt_nn : 0 ≤ 3 * (x_true_min : ℝ) := by positivity
    calc 3 * (x_true_min : ℝ)
        = (3 * (x_true_min : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (3 * (x_true_min : ℝ)) * (((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) * (C₉ * (P : ℝ) ^ 9)) :=
            mul_le_mul_of_nonneg_left hδ_lb hxt_nn
      _ = (3 * (x_true_min : ℝ) * ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)) * (C₉ * (P : ℝ) ^ 9) := by ring
      _ ≤ ((m : ℝ) * (c : ℝ)) * (C₉ * (P : ℝ) ^ 9) := h1
  calc (x_min : ℝ) ≤ (x_true_min : ℝ) := hxmin_le
    _ ≤ ((m : ℝ) * (c : ℝ) * (C₉ * (P : ℝ) ^ 9)) / 3 := by linarith
    _ = (C₉ / 3) * (c : ℝ) * (m : ℝ) * ((P : ℝ) ^ 9) := by ring

end CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore

-- APAF Bioinformatics | SyracuseSpineKirchhoffAndAffineSteinerCore.lean | Approved | 2026-12-12
