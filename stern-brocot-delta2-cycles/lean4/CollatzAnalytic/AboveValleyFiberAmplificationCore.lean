/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.Tier3CNoSkippingValleyLadder
import CollatzAnalytic.SeedInvariantKrasikovCert

/-!
# `Novel N20` Disjoint Above-Valley Fiber Amplification (`Track 29B` / Tier 3C)

Builds cleanly on `Tier3CNoSkippingValleyLadder` (`IsUnboundedStrictValley`, `Tier3C_NoUnboundedOrbits`)
and Campaign 28's `SeedInvariantKrasikovCert` (`α = 81/100`) without duplicating Campaign 17 or
restricting backward trees (`DE-0088`):
1. `AboveValleyReach y n`: `n` reaches `y` without dropping strictly below `y`.
2. `aboveValleyReach_disjoint_of_ne`: distinct strict forever-valley seeds have strictly disjoint
   above-valley fibers.
3. `unboundedOrbit_mem_unique_aboveValleyReach`: every unbounded orbit belongs to a unique
   `IsUnboundedStrictValley y ≤ n` fiber (bounded above by any reached seed `x₁`).
4. `aboveValleyReach_div3_iff_two_pow_mul` & `card_aboveValleyReach_div3_le_log`: whenever `3 ∣ y`,
   `AboveValleyReach y` collapses to `{2^k * y}`, capping its `[1, X]` count at `Nat.log 2 X + 1`.
5. `unboundedOrbit_forces_coprime3_strict_valley_and_pow81_fiber` &
   `tier3c_of_aboveValleyReach_o_pow81`: any unbounded orbit forces a genuine coprime-to-`3`
   `IsUnboundedStrictValley y_*` (`7 ≤ y_*`, `y_* % 12 ∈ {7, 11}`) whose single non-dropping fiber
   exceeds `c_* · X^(81/100)` across arbitrarily large `X`, reducing `Tier3C_NoUnboundedOrbits` to
   `o(X^(81/100))` single-fiber sparsity.
-/

namespace CollatzAnalytic.AboveValleyFiberAmplificationCore

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.SeedInvariantBackwardTree

section ClassicalAboveValley
open Classical

/-- `n` reaches `y` in finite `iterShortcut` steps without dropping strictly below `y`. -/
def AboveValleyReach (y n : ℕ) : Prop :=
  ∃ t : ℕ, iterShortcut t n = y ∧ ∀ s ≤ t, y ≤ iterShortcut s n

/-- If `IsStrictForeverValley y` and `AboveValleyReach y n`, then `y` is the global minimum of the
entire forward shortcut trajectory of `n`. -/
lemma aboveValleyReach_global_min {y n : ℕ} (hval : IsStrictForeverValley y)
    (habv : AboveValleyReach y n) :
    (∀ s : ℕ, y ≤ iterShortcut s n) ∧ ∃ t : ℕ, iterShortcut t n = y := by
  rcases habv with ⟨t, ht, hpre⟩
  refine ⟨fun s => ?_, ⟨t, ht⟩⟩
  rcases le_or_gt s t with hle | hgt
  · exact hpre s hle
  · have hpos : 1 ≤ s - t := by omega
    have hstep := hval (s - t) hpos
    have heq : iterShortcut s n = iterShortcut (s - t) y := by
      calc iterShortcut s n = iterShortcut (t + (s - t)) n := by rw [Nat.add_sub_of_le (le_of_lt hgt)]
        _ = iterShortcut (s - t) (iterShortcut t n) := iterShortcut_add _ _ _
        _ = iterShortcut (s - t) y := by rw [ht]
    rw [heq]; exact hstep.le

/-- Any two distinct strict forever-valley seeds `y₁ ≠ y₂` have strictly disjoint
`AboveValleyReach` fibers. -/
theorem aboveValleyReach_disjoint_of_ne {y₁ y₂ : ℕ}
    (hv₁ : IsStrictForeverValley y₁) (hv₂ : IsStrictForeverValley y₂) (hne : y₁ ≠ y₂) :
    ∀ n : ℕ, ¬ (AboveValleyReach y₁ n ∧ AboveValleyReach y₂ n) := by
  intro n ⟨h1, h2⟩
  rcases aboveValleyReach_global_min hv₁ h1 with ⟨hmin1, t1, ht1⟩
  rcases aboveValleyReach_global_min hv₂ h2 with ⟨hmin2, t2, ht2⟩
  have h12 : y₁ ≤ y₂ := by have h := hmin1 t2; rw [ht2] at h; exact h
  have h21 : y₂ ≤ y₁ := by have h := hmin2 t1; rw [ht1] at h; exact h
  exact hne (Nat.le_antisymm h12 h21)

/-- If `IsStrictForeverValley y`, `AboveValleyReach y n`, and `n` reaches `x₁`, then `y ≤ x₁`. -/
lemma aboveValleyReach_le_of_reachesSeed {y n x₁ : ℕ} (hval : IsStrictForeverValley y)
    (habv : AboveValleyReach y n) (hreach : ReachesSeed x₁ n) : y ≤ x₁ := by
  rcases hreach with ⟨t₀, rfl⟩
  exact (aboveValleyReach_global_min hval habv).1 t₀

/-- Every unbounded positive orbit `n ≥ 1` belongs to `AboveValleyReach y` for a unique
`IsUnboundedStrictValley y` (satisfying `y ≤ n`). -/
theorem unboundedOrbit_mem_unique_aboveValleyReach {n : ℕ} (hn : 1 ≤ n) (hunb : UnboundedOrbit n) :
    ∃! y : ℕ, IsUnboundedStrictValley y ∧ AboveValleyReach y n := by
  rcases unbounded_orbit_tends_to_atTop_and_valley_mod4.1 n hunb n with ⟨T, hT⟩
  let T' : ℕ := max T 1
  let S_img : Finset ℕ := (Finset.range T').image (fun t => iterShortcut t n)
  have hS_ne : S_img.Nonempty := ⟨iterShortcut 0 n, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  let y : ℕ := S_img.min' hS_ne
  let A : Finset ℕ := (Finset.range T').filter (fun t => iterShortcut t n = y)
  have hm_mem : y ∈ S_img := Finset.min'_mem S_img hS_ne
  have hA_ne : A.Nonempty := by
    rcases Finset.mem_image.mp hm_mem with ⟨t₀, ht₀, htn⟩
    exact ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, htn⟩⟩
  let t_star : ℕ := A.max' hA_ne
  have ht_mem := Finset.mem_filter.mp (A.max'_mem hA_ne)
  have ht_lt : t_star < T' := Finset.mem_range.mp ht_mem.1
  have ht_eq : iterShortcut t_star n = y := ht_mem.2
  have hm_le_n : y ≤ n :=
    Finset.min'_le S_img n (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
  have hy_pos : 1 ≤ y := ht_eq ▸ iterShortcut_pos hn t_star
  have hstrict : IsStrictForeverValley y := by
    intro u hu
    rw [← ht_eq, ← iterShortcut_add]
    by_cases hsum : t_star + u < T'
    · have hm_le := Finset.min'_le S_img _ (Finset.mem_image.mpr ⟨t_star + u, Finset.mem_range.mpr hsum, rfl⟩)
      have hne : iterShortcut (t_star + u) n ≠ y := by
        intro heq
        have hle := Finset.le_max' A _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsum, heq⟩)
        omega
      rw [ht_eq]; exact lt_of_le_of_ne hm_le hne.symm
    · rw [ht_eq]; exact lt_of_le_of_lt hm_le_n (hT (t_star + u) (by omega))
  have hodd : Odd y := by
    rw [Nat.odd_iff]; by_contra he
    have hs1 : iterShortcut 1 y = y / 2 := by simp [iterShortcut, shortcutStep, show y % 2 = 0 by omega]
    have hlt := hstrict 1 le_rfl; omega
  have hunb_y : ∀ B : ℕ, ∃ u : ℕ, B < iterShortcut u y := by
    intro B
    rcases unbounded_orbit_tends_to_atTop_and_valley_mod4.1 n hunb B with ⟨TB, hTB⟩
    refine ⟨TB, ?_⟩
    rw [← ht_eq, ← iterShortcut_add]
    exact hTB (t_star + TB) (by omega)
  have habv : AboveValleyReach y n := by
    refine ⟨t_star, ht_eq, fun s hs => ?_⟩
    exact Finset.min'_le S_img _ (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), rfl⟩)
  refine ⟨y, ⟨⟨hy_pos, hodd, hstrict, hunb_y⟩, habv⟩, ?_⟩
  rintro y' ⟨⟨_, _, hstrict', _⟩, habv'⟩
  by_contra hne
  exact aboveValleyReach_disjoint_of_ne hstrict' hstrict hne n ⟨habv', habv⟩

private lemma shortcutStep_mod3_ne_zero {z : ℕ} (hz3 : z % 3 ≠ 0) :
    shortcutStep z % 3 ≠ 0 := by
  unfold shortcutStep
  split_ifs with hev
  · omega
  · omega

private lemma shortcutStep_odd_mod3_ne_zero {z : ℕ} (hzodd : z % 2 ≠ 0) :
    shortcutStep z % 3 ≠ 0 := by
  unfold shortcutStep
  simp only [hzodd, ↓reduceIte]
  omega

private lemma iterShortcut_mod3_ne_zero {z : ℕ} (hz3 : z % 3 ≠ 0) :
    ∀ k : ℕ, iterShortcut k z % 3 ≠ 0
  | 0 => hz3
  | k + 1 => by
    rw [iterShortcut_succ_right]
    exact shortcutStep_mod3_ne_zero (iterShortcut_mod3_ne_zero hz3 k)

private lemma even_prefix_pow_mul {n : ℕ} :
    ∀ t : ℕ, (∀ s < t, iterShortcut s n % 2 = 0) → n = 2 ^ t * iterShortcut t n
  | 0, _ => by simp [iterShortcut]
  | t + 1, hev => by
    have h0 : n % 2 = 0 := hev 0 (by omega)
    have hstep : shortcutStep n = n / 2 := by unfold shortcutStep; simp [h0]
    have ih := even_prefix_pow_mul (n := shortcutStep n) t (fun s hs => hev (s + 1) (by omega))
    rw [iterShortcut, pow_succ, mul_comm (2 ^ t) 2, mul_assoc, ← ih, hstep]
    omega

/-- Exact `iterShortcut` evaluation along powers of `2`. -/
theorem iterShortcut_two_pow_mul {y : ℕ} :
    ∀ k s : ℕ, s ≤ k → iterShortcut s (2 ^ k * y) = 2 ^ (k - s) * y := by
  intro k s
  induction k generalizing s with
  | zero => intro hs; rw [show s = 0 by omega]; simp [iterShortcut]
  | succ k ih =>
    intro hs
    cases s with
    | zero => simp [iterShortcut]
    | succ s =>
      have h0 : (2 ^ (k + 1) * y) % 2 = 0 := by
        rw [pow_succ, mul_assoc, mul_comm 2 _, ← mul_assoc]; omega
      have hstep : shortcutStep (2 ^ (k + 1) * y) = 2 ^ k * y := by
        unfold shortcutStep; simp only [h0, ↓reduceIte]
        rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc, Nat.mul_div_right _ (by decide)]
      rw [iterShortcut, hstep, show k + 1 - (s + 1) = k - s by omega]
      exact ih s (by omega)

/-- **Dichotomy for `3 ∣ y`:** any multiple of `3` can only be reached without dropping below `y`
along pure powers of `2` (`n = 2^k * y`). -/
theorem aboveValleyReach_div3_iff_two_pow_mul {y n : ℕ} (_hy : 1 ≤ y) (hdiv3 : y % 3 = 0) :
    AboveValleyReach y n ↔ ∃ k : ℕ, n = 2 ^ k * y := by
  constructor
  · rintro ⟨t, ht, _⟩
    have hall_even : ∀ s < t, iterShortcut s n % 2 = 0 := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨s, hst, hsodd⟩
      have hmod1 : iterShortcut (s + 1) n % 3 ≠ 0 := by
        rw [iterShortcut_succ_right]; exact shortcutStep_odd_mod3_ne_zero hsodd
      have hmodt := iterShortcut_mod3_ne_zero hmod1 (t - (s + 1))
      have heqt : iterShortcut (t - (s + 1)) (iterShortcut (s + 1) n) = y := by
        rw [← iterShortcut_add, show (s + 1) + (t - (s + 1)) = t by omega, ht]
      rw [heqt] at hmodt
      exact hmodt hdiv3
    exact ⟨t, ht ▸ even_prefix_pow_mul t hall_even⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, by simpa using iterShortcut_two_pow_mul k k le_rfl, fun s hs => ?_⟩
    rw [iterShortcut_two_pow_mul k s hs]
    exact Nat.le_mul_of_pos_left y (pow_pos (by decide : 0 < 2) _)

/-- Exact `O(log X)` collapse of every `3 ∣ y` above-valley fiber in `[1, X]`. -/
theorem card_aboveValleyReach_div3_le_log {y X : ℕ} (hy : 1 ≤ y) (hdiv3 : y % 3 = 0) :
    ((Finset.Icc 1 X).filter (AboveValleyReach y)).card ≤ Nat.log 2 X + 1 := by
  calc ((Finset.Icc 1 X).filter (AboveValleyReach y)).card
      ≤ (Finset.range (Nat.log 2 X + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun n => Nat.log 2 (n / y)) ?_ ?_
        · intro n hn
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
          rcases (aboveValleyReach_div3_iff_two_pow_mul hy hdiv3).mp hn.2 with ⟨k, rfl⟩
          rw [Finset.mem_coe, Finset.mem_range]; dsimp only
          rw [Nat.mul_div_cancel _ (by omega : 0 < y), Nat.log_pow (by decide : 1 < 2)]
          have hk_le : 2 ^ k ≤ X := le_trans (Nat.le_mul_of_pos_right _ hy) hn.1.2
          have hlog := @Nat.log_mono_right 2 _ _ hk_le
          rw [Nat.log_pow (by decide : 1 < 2)] at hlog
          omega
        · intro n₁ hn₁ n₂ hn₂ hlog
          rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
          rcases (aboveValleyReach_div3_iff_two_pow_mul hy hdiv3).mp hn₁.2 with ⟨k₁, rfl⟩
          rcases (aboveValleyReach_div3_iff_two_pow_mul hy hdiv3).mp hn₂.2 with ⟨k₂, rfl⟩
          dsimp only at hlog
          rw [Nat.mul_div_cancel _ (by omega : 0 < y), Nat.mul_div_cancel _ (by omega : 0 < y),
            Nat.log_pow (by decide : 1 < 2), Nat.log_pow (by decide : 1 < 2)] at hlog
          rw [hlog]
    _ = Nat.log 2 X + 1 := Finset.card_range _

/-- Any single rogue `UnboundedOrbit x₀` (`x₀ ≥ 1`) deterministically forces at least one
genuine coprime-to-`3` `IsUnboundedStrictValley y_*` (`7 ≤ y_*`, `y_* % 12 ∈ {7, 11}`) whose single
disjoint fiber `AboveValleyReach y_* ∩ [1, X]` exceeds `c_* · X^(81/100)` across arbitrarily large `X`. -/
theorem unboundedOrbit_forces_coprime3_strict_valley_and_pow81_fiber {x₀ : ℕ}
    (hx₀ : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∃ ystar : ℕ, 7 ≤ ystar ∧ (ystar % 12 = 7 ∨ ystar % 12 = 11) ∧ IsUnboundedStrictValley ystar ∧
      ∃ cstar : ℝ, 0 < cstar ∧ ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
        cstar * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ)) ≤
          (((Finset.Icc 1 X).filter (AboveValleyReach ystar)).card : ℝ) := by
  rcases unbounded_orbit_exists_coprime3_seed hx₀ hunb with ⟨x₁, hx1, hx13, hunb1, hsub1⟩
  let V : Finset ℕ := (Finset.Icc 1 x₁).filter IsUnboundedStrictValley
  let V_cop3 : Finset ℕ := V.filter (fun y => y % 3 ≠ 0)
  let V_div3 : Finset ℕ := V.filter (fun y => y % 3 = 0)
  have hcover : ∀ X : ℕ, (Finset.Icc 1 X).filter (ReachesSeed x₁) ⊆
      V.biUnion (fun y => (Finset.Icc 1 X).filter (AboveValleyReach y)) := by
    intro X n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨y, ⟨hy_val, hy_abv⟩, _⟩ := unboundedOrbit_mem_unique_aboveValleyReach hn.1.1 (hsub1 n hn.2)
    have hy1 : 1 ≤ y := hy_val.1
    have hyx1 : y ≤ x₁ := aboveValleyReach_le_of_reachesSeed hy_val.2.2.1 hy_abv hn.2
    exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, hyx1⟩, hy_val⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, hy_abv⟩⟩
  have hcard_split : ∀ X : ℕ, seedReachCount (ReachesSeed x₁) X ≤
      (∑ y ∈ V_cop3, ((Finset.Icc 1 X).filter (AboveValleyReach y)).card) +
      V_div3.card * (Nat.log 2 X + 1) := by
    intro X
    calc seedReachCount (ReachesSeed x₁) X
        ≤ (V.biUnion (fun y => (Finset.Icc 1 X).filter (AboveValleyReach y))).card :=
            Finset.card_le_card (hcover X)
      _ ≤ ∑ y ∈ V, ((Finset.Icc 1 X).filter (AboveValleyReach y)).card := Finset.card_biUnion_le
      _ = (∑ y ∈ V_cop3, ((Finset.Icc 1 X).filter (AboveValleyReach y)).card) +
          (∑ y ∈ V_div3, ((Finset.Icc 1 X).filter (AboveValleyReach y)).card) := by
            have h := Finset.sum_filter_add_sum_filter_not V (fun y => y % 3 ≠ 0)
              (fun y => ((Finset.Icc 1 X).filter (AboveValleyReach y)).card)
            simp only [ne_eq, not_not] at h; exact h.symm
      _ ≤ (∑ y ∈ V_cop3, ((Finset.Icc 1 X).filter (AboveValleyReach y)).card) +
          V_div3.card * (Nat.log 2 X + 1) := by
            refine Nat.add_le_add_left ?_ _
            calc ∑ y ∈ V_div3, ((Finset.Icc 1 X).filter (AboveValleyReach y)).card
                ≤ ∑ _y ∈ V_div3, (Nat.log 2 X + 1) := Finset.sum_le_sum fun y hy => by
                  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hy
                  exact card_aboveValleyReach_div3_le_log hy.1.1.1 hy.2
              _ = V_div3.card * (Nat.log 2 X + 1) := by rw [Finset.sum_const, smul_eq_mul]
  let c₁ : ℝ := (1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (x₁ : ℝ) ^ ((81 : ℝ) / (100 : ℝ)))
  have hc1_pos : 0 < c₁ := by
    have _hx1R : (0 : ℝ) < (x₁ : ℝ) := by exact_mod_cast (by omega : 0 < x₁)
    dsimp [c₁]
    positivity
  let cstar : ℝ := c₁ / (2 * ((V_cop3.card : ℝ) + 1))
  have hc_pos : 0 < cstar := by positivity
  have hex_large : ∀ X₀ : ℕ, ∃ y ∈ V_cop3, ∃ X : ℕ, X₀ ≤ X ∧
      cstar * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ)) ≤
        (((Finset.Icc 1 X).filter (AboveValleyReach y)).card : ℝ) := by
    intro X₀
    let B_cut : ℝ := ((2 : ℝ) * ((V_div3.card : ℝ) + 1) * 101 / c₁)
    obtain ⟨m, hm1, hm_gt⟩ : ∃ m : ℕ, 1 ≤ m ∧ X₀ + x₁ ≤ 2 ^ (100 * m) ∧ B_cut < (2 : ℝ) ^ (80 * m) := by
      have hexK : ∃ K_need : ℕ, 1 ≤ K_need ∧ X₀ + x₁ ≤ K_need ∧ B_cut < (K_need : ℝ) := by
        refine ⟨Nat.ceil B_cut + X₀ + x₁ + 1, by omega, by omega, ?_⟩
        have h1 : B_cut ≤ (Nat.ceil B_cut : ℝ) := Nat.le_ceil B_cut
        have h2 : (Nat.ceil B_cut : ℝ) < ((Nat.ceil B_cut + X₀ + x₁ + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        linarith
      rcases hexK with ⟨K_need, hK1, hK_ge, hK_lt⟩
      refine ⟨K_need, hK1, ?_, ?_⟩
      · have hle : K_need ≤ 100 * K_need := by omega
        exact le_trans hK_ge (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
      · have hle : K_need ≤ 80 * K_need := by omega
        have hce : K_need < 2 ^ (80 * K_need) :=
          lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        have hR : (K_need : ℝ) < (2 : ℝ) ^ (80 * K_need) := by exact_mod_cast hce
        exact lt_trans hK_lt hR
    let X : ℕ := 2 ^ (100 * m)
    have hxX : x₁ ≤ X := le_trans (Nat.le_add_left x₁ X₀) hm_gt.1
    have hX0X : X₀ ≤ X := le_trans (Nat.le_add_right X₀ x₁) hm_gt.1
    have hlb := seed_invariant_count_k9_lower_bound (reachesSeed_isBackwardClosed x₁) hx1 hx13
      (reachesSeed_self x₁) hxX
    have hsplitR : (seedReachCount (ReachesSeed x₁) X : ℝ) ≤
        (∑ y ∈ V_cop3, (((Finset.Icc 1 X).filter (AboveValleyReach y)).card : ℝ)) +
        (V_div3.card : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_split X
    have hXrpow : (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ)) = (2 : ℝ) ^ (81 * m) := by
      dsimp [X]; push_cast
      rw [← Real.rpow_natCast (2 : ℝ) (100 * m), ← Real.rpow_mul (by norm_num),
        show ((100 * m : ℕ) : ℝ) * ((81 : ℝ) / (100 : ℝ)) = ((81 * m : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hlogX : Nat.log 2 X = 100 * m := by
      dsimp [X]; exact Nat.log_pow (by decide : 1 < 2) _
    have hm_lt_2m : (100 * m + 1 : ℝ) ≤ 101 * (2 : ℝ) ^ m := by
      have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
      have h1_2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.one_le_pow m 2 (by decide)
      nlinarith
    have hdiv3_small : (V_div3.card : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
        (c₁ / 2) * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ)) := by
      rw [hlogX, hXrpow]
      have h281 : (2 : ℝ) ^ (81 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ (80 * m) := by
        rw [← pow_add, show m + 80 * m = 81 * m by ring]
      rw [h281]
      have hdiv_lt : ((V_div3.card : ℝ) + 1) * 101 < (c₁ / 2) * (2 : ℝ) ^ (80 * m) := by
        have hB := mul_lt_mul_of_pos_left hm_gt.2 (by positivity : 0 < c₁ / 2)
        dsimp [B_cut] at hB
        have hB_eq : (c₁ / 2) * ((2 : ℝ) * ((V_div3.card : ℝ) + 1) * 101 / c₁) =
            ((V_div3.card : ℝ) + 1) * 101 := by field_simp [hc1_pos.ne']
        linarith
      have hVle : (V_div3.card : ℝ) ≤ (V_div3.card : ℝ) + 1 := by linarith
      have hlogR : ((100 * m + 1 : ℕ) : ℝ) = 100 * (m : ℝ) + 1 := by push_cast; ring
      rw [hlogR]
      calc (V_div3.card : ℝ) * (100 * (m : ℝ) + 1)
          ≤ ((V_div3.card : ℝ) + 1) * (101 * (2 : ℝ) ^ m) :=
            mul_le_mul hVle hm_lt_2m (by positivity) (by positivity)
        _ = (((V_div3.card : ℝ) + 1) * 101) * (2 : ℝ) ^ m := by ring
        _ ≤ ((c₁ / 2) * (2 : ℝ) ^ (80 * m)) * (2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hdiv_lt.le (by positivity)
        _ = (c₁ / 2) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (80 * m)) := by ring
    have hcop_sum : (c₁ / 2) * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ)) ≤
        ∑ y ∈ V_cop3, (((Finset.Icc 1 X).filter (AboveValleyReach y)).card : ℝ) := by
      change c₁ * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ)) ≤ (seedReachCount (ReachesSeed x₁) X : ℝ) at hlb
      linarith
    have hVcop_pos : 0 < V_cop3.card := by
      by_contra h0
      have hV0 : V_cop3 = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hV0, Finset.sum_empty] at hcop_sum
      have hpos_lhs : 0 < (c₁ / 2) * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ)) := by
        rw [hXrpow]; positivity
      linarith
    have hex_y : ∃ y ∈ V_cop3,
        (c₁ / 2) * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ)) / (V_cop3.card : ℝ) ≤
          (((Finset.Icc 1 X).filter (AboveValleyReach y)).card : ℝ) := by
      by_contra hnone
      push Not at hnone
      have hsum_lt : ∑ y ∈ V_cop3, (((Finset.Icc 1 X).filter (AboveValleyReach y)).card : ℝ) <
          ∑ _y ∈ V_cop3, (c₁ / 2) * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ)) / (V_cop3.card : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hVcop_pos) hnone
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
      have hVne : (V_cop3.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hVcop_pos.ne'
      rw [mul_div_cancel₀ _ hVne] at hsum_lt
      linarith
    rcases hex_y with ⟨y, hy, hy_ge⟩
    have hc_le : cstar ≤ (c₁ / 2) / (V_cop3.card : ℝ) := by
      have hc_eq : cstar = (c₁ / 2) / ((V_cop3.card : ℝ) + 1) := by dsimp [cstar]; field_simp
      have hle_den : (V_cop3.card : ℝ) ≤ (V_cop3.card : ℝ) + 1 := by linarith
      have hVposR : (0 : ℝ) < (V_cop3.card : ℝ) := Nat.cast_pos.mpr hVcop_pos
      rw [hc_eq]
      exact div_le_div_of_nonneg_left (by positivity) hVposR hle_den
    refine ⟨y, hy, X, hX0X, le_trans (mul_le_mul_of_nonneg_right hc_le (by positivity)) ?_⟩
    simpa [mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using hy_ge
  have hex_y_inf : ∃ ystar ∈ V_cop3, ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      cstar * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ)) ≤
        (((Finset.Icc 1 X).filter (AboveValleyReach ystar)).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    let B_fn : ℕ → ℕ := fun y => if hy : y ∈ V_cop3 then Classical.choose (hnone y hy) else 0
    let X₀ : ℕ := V_cop3.sup B_fn + 1
    rcases hex_large X₀ with ⟨y, hy, X, hXX0, hge⟩
    have hcut : B_fn y ≤ V_cop3.sup B_fn := Finset.le_sup hy
    have hB_eq : B_fn y = Classical.choose (hnone y hy) := by dsimp [B_fn]; split_ifs; rfl
    rw [hB_eq] at hcut
    have hlt_X := Classical.choose_spec (hnone y hy) X (le_trans (le_trans hcut (Nat.le_succ _)) hXX0)
    linarith
  rcases hex_y_inf with ⟨ystar, hy_mem, hy_inf⟩
  have hy_mem' := Finset.mem_filter.mp hy_mem
  have hy_val : IsUnboundedStrictValley ystar := (Finset.mem_filter.mp hy_mem'.1).2
  have hy_mod3 : ystar % 3 ≠ 0 := hy_mem'.2
  have hy_mod4 := (unbounded_orbit_tends_to_atTop_and_valley_mod4.2 ystar hy_val.1 hy_val.2.2.1)
  have hy_ge7 : 7 ≤ ystar := by have := hy_mod4.1; have := hy_mod4.2.1; omega
  have hy_mod12 : ystar % 12 = 7 ∨ ystar % 12 = 11 := by have := hy_mod4.2.1; omega
  exact ⟨ystar, hy_ge7, hy_mod12, hy_val, cstar, hc_pos, hy_inf⟩

/-- **Reduction to Single Coprime-to-`3` Fiber Sparsity:** proving `|AboveValleyReach y ∩ [1, X]| = o(X^(81/100))`
for every `IsUnboundedStrictValley y` (`7 ≤ y`, `3 ∤ y`) yields full `Tier3C_NoUnboundedOrbits`. -/
theorem tier3c_of_aboveValleyReach_o_pow81
    (hfib : ∀ y : ℕ, 7 ≤ y → y % 3 ≠ 0 → IsUnboundedStrictValley y →
      ∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (((Finset.Icc 1 X).filter (AboveValleyReach y)).card : ℝ) <
          c * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ))) :
    Tier3C_NoUnboundedOrbits := by
  intro x₀ hx₀
  by_contra hnot
  have hunb : UnboundedOrbit x₀ := by
    intro B; by_contra hle
    exact hnot ⟨B, fun t => Nat.le_of_not_lt (fun hgt => hle ⟨t, hgt⟩)⟩
  rcases unboundedOrbit_forces_coprime3_strict_valley_and_pow81_fiber hx₀ hunb with
    ⟨ystar, hy7, hym12, hy_val, cstar, hc_pos, hinf⟩
  have hy3 : ystar % 3 ≠ 0 := by omega
  rcases hfib ystar hy7 hy3 hy_val cstar hc_pos with ⟨X₀, hX0⟩
  rcases hinf X₀ with ⟨X, hXX0, hge⟩
  have hlt := hX0 X hXX0
  linarith

end ClassicalAboveValley

end CollatzAnalytic.AboveValleyFiberAmplificationCore

-- APAF Bioinformatics | AboveValleyFiberAmplificationCore.lean | Approved | 2026-12-10