/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LinearHorizonSubShellExtinctionCore
import CollatzAnalytic.PuncturedShellLagariasUnificationCore

/-!
# Frequent-Shell Top-Sixth Upward-Exit Divergence Split (`#579`)

Splits the divergence half of Wall 1 (`#562`) cleanly from the cycle half by weakening the
universal shell quantifier `∀ B ≥ B₀` to `∃ᶠ B in Filter.atTop` (`Filter.Frequently`) on the
top-sixth upward-exit slice of `[2^B, 2^(B+1))`:

1. **Deterministic Pigeonhole Dichotomy:** Every `iterShortcut` trajectory either tends to `atTop`
   (`Filter.Tendsto (fun t => iterShortcut t n) Filter.atTop Filter.atTop`) or repeats a state
   (`∃ t₁ < t₂, iterShortcut t₁ n = iterShortcut t₂ n`), making it eventually periodic and bounded.
2. **Top-Sixth & Opposite-Sign Mod-`4` Phase Lock (`2 ≤ L`):** Without any Diophantine or Wu input,
   every `L`-step upward-exit point (`x < 2^(B+1)` with `2^(B+1) ≤ iterShortcut t x` for `1 ≤ t ≤ L`)
   satisfies `2^(B+2) ≤ 3 * x + 1` and `x % 4 = 3` (`6 * card ≤ 2^B + 5`), whereas `3x - 1`
   upward-exit points satisfy `2^(B+2) + 1 ≤ 3 * x`, `2^B < x`, and `x % 4 = 1`.
3. **Horizon-`B` Mersenne Lower Barrier:** For all `B, L : ℕ` with `1 ≤ L ≤ B + 1`, the Mersenne
   seed `2^(B+1) - 1` satisfies `iterShortcut t (2^(B+1) - 1) = 3^t * 2^(B + 1 - t) - 1 ≥ 2^(B+1)`,
   proving `¬ NoUpwardExit B L` whenever `1 ≤ L ≤ B + 1`.
4. **Bounded-Cycle Exclusion:** No periodic point of period `1 ≤ S ≤ L` can be an upward-exit point,
   and neither nontrivial `3x - 1` cycle (`5` or `17`) produces an upward exit for `7 ≤ B` or `11 ≤ L`.
5. **Frequent-Shell Divergence Elimination:** If `∃ᶠ B in Filter.atTop, NoUpwardExit B (L B)` holds
   for any horizon function `L : ℕ → ℕ`, then no `iterShortcut` trajectory diverges and every
   `n : ℕ` enters a finite cycle.
6. **Wu `κ = 9` Wall-1 Inclusion & `< 2^((19/20)*B)` Power Saving:** Above the Wu linear-horizon
   threshold `B_up`, `upwardExitFinset B (21 * B) ⊆ ballotWitnessFinset (2^B) (2^(B+1)) (21 * B)`,
   giving `< 2^((19/20)*B)` upward-exit points unconditionally and proving `#562` strictly implies
   `∃ᶠ B in Filter.atTop, NoUpwardExit B (21 * B)`.

Scope limit: Frequent `NoUpwardExit` rules out divergent orbits (`Tendsto ... atTop atTop`) and
forces eventual periodicity; excluding nontrivial cycles remains the separate cycle half of Wall 1.
-/

namespace CollatzAnalytic.DivergenceUpwardExitFrequentShellCore

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.UnifiedBallotConeCollatzReductionCore
open CollatzAnalytic.CarryActiveDensityBallotBridge
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.PuncturedShellLagariasUnificationCore

/-! ## 1. Upward-Exit Predicates and Finsets -/

/-- An integer `x` is an `L`-step upward-exit point of `[0, 2^(B+1))` under `iterShortcut` if
`x < 2^(B+1)` and its first `L` shortcut iterates all stay at or above `2^(B+1)`. -/
def IsUpwardExit (B L x : ℕ) : Prop :=
  x < 2 ^ (B + 1) ∧ ∀ t : ℕ, 1 ≤ t → t ≤ L → 2 ^ (B + 1) ≤ iterShortcut t x

/-- Shell `B` has no `L`-step `iterShortcut` upward-exit points. -/
def NoUpwardExit (B L : ℕ) : Prop :=
  ∀ x : ℕ, ¬ IsUpwardExit B L x

/-- Finset of all `L`-step `iterShortcut` upward-exit points below `2^(B+1)`. -/
noncomputable def upwardExitFinset (B L : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.range (2 ^ (B + 1))).filter (fun x => IsUpwardExit B L x)

lemma mem_upwardExitFinset_iff (B L x : ℕ) :
    x ∈ upwardExitFinset B L ↔ IsUpwardExit B L x := by
  classical
  simp only [upwardExitFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma noUpwardExit_iff_upwardExitFinset_empty (B L : ℕ) :
    NoUpwardExit B L ↔ upwardExitFinset B L = ∅ := by
  simp only [NoUpwardExit, Finset.eq_empty_iff_forall_notMem, mem_upwardExitFinset_iff]

/-- Foil `3x - 1` `L`-step upward-exit predicate on `[1, 2^(B+1))`. -/
def IsMinusUpwardExit (B L x : ℕ) : Prop :=
  1 ≤ x ∧ x < 2 ^ (B + 1) ∧ ∀ t : ℕ, 1 ≤ t → t ≤ L → 2 ^ (B + 1) ≤ iterMinusShortcut t x

/-- Shell `B` has no `L`-step `3x - 1` upward-exit points. -/
def NoMinusUpwardExit (B L : ℕ) : Prop :=
  ∀ x : ℕ, ¬ IsMinusUpwardExit B L x

/-! ## 2. Deterministic Pigeonhole Dichotomy (`Tendsto atTop` vs. Eventual Periodicity) -/

/-- Any repeating `iterShortcut` trajectory `iterShortcut t₁ n = iterShortcut t₂ n` (`t₁ < t₂`) is
uniformly bounded above across all `t : ℕ`. -/
theorem bounded_of_iterShortcut_repeat {n t₁ t₂ : ℕ} (hlt : t₁ < t₂)
    (hrep : iterShortcut t₁ n = iterShortcut t₂ n) :
    ∃ M : ℕ, ∀ t : ℕ, iterShortcut t n ≤ M := by
  let S : Finset ℕ := (Finset.range t₂).image (fun k => iterShortcut k n)
  have hS_ne : S.Nonempty := ⟨iterShortcut 0 n, Finset.mem_image.mpr ⟨0, by simp; omega, rfl⟩⟩
  refine ⟨S.max' hS_ne, ?_⟩
  let d : ℕ := t₂ - t₁
  have hd_pos : 0 < d := by omega
  have hper_step : ∀ k : ℕ, iterShortcut (t₁ + (k + d)) n = iterShortcut (t₁ + k) n := by
    intro k
    have h1 : t₁ + (k + d) = t₂ + k := by omega
    rw [h1, iterShortcut_add, ← hrep, ← iterShortcut_add]
  have hper_mul : ∀ q r : ℕ, iterShortcut (t₁ + (d * q + r)) n = iterShortcut (t₁ + r) n := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
        have hrew : t₁ + (d * (q + 1) + r) = t₁ + ((d * q + r) + d) := by ring
        rw [hrew, hper_step, ih]
  have hper_mod : ∀ m : ℕ, iterShortcut (t₁ + m) n = iterShortcut (t₁ + m % d) n := by
    intro m
    conv_lhs => rw [(Nat.div_add_mod m d).symm]
    exact hper_mul (m / d) (m % d)
  intro t
  by_cases ht : t < t₂
  · exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩)
  · have hge : t₁ ≤ t := by omega
    have hrew : t = t₁ + (t - t₁) := by omega
    rw [hrew, hper_mod (t - t₁)]
    have hmod_lt : t₁ + (t - t₁) % d < t₂ := by
      have hlt_d : (t - t₁) % d < d := Nat.mod_lt _ hd_pos
      omega
    exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hmod_lt, rfl⟩)

/-- An `iterShortcut` trajectory fails to diverge to `atTop` if and only if it repeats a state. -/
theorem not_tendsto_iterShortcut_iff_repeats (n : ℕ) :
    ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop ↔
      ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ iterShortcut t₁ n = iterShortcut t₂ n := by
  constructor
  · intro hnot
    rw [Filter.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨M, hfreq⟩ := hnot
    have hinf : {t : ℕ | iterShortcut t n < M}.Infinite := by
      intro hfin
      let B_max : ℕ := hfin.toFinset.sup id
      obtain ⟨t, ht_ge, ht_lt⟩ := Filter.frequently_atTop.mp hfreq (B_max + 1)
      have ht_mem : t ∈ hfin.toFinset := hfin.mem_toFinset.mpr ht_lt
      have ht_le : t ≤ B_max := Finset.le_sup (f := id) ht_mem
      omega
    have hmaps : Set.MapsTo (fun t : ℕ => iterShortcut t n)
        {t : ℕ | iterShortcut t n < M} ↑(Finset.range M) := by
      intro t ht
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr ht)
    obtain ⟨a, _ha, b, _hb, hne, heq⟩ := hinf.exists_ne_map_eq_of_mapsTo hmaps (Finset.finite_toSet _)
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact ⟨a, b, hab, heq⟩
    · exact ⟨b, a, hba, heq.symm⟩
  · rintro ⟨t₁, t₂, hlt, hrep⟩ hdiv
    obtain ⟨M, hM⟩ := bounded_of_iterShortcut_repeat hlt hrep
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hdiv (M + 1))
    exact absurd (hM N) (not_le_of_gt (hN N le_rfl))

/-! ## 3. Top-Sixth Localisation and Opposite-Sign Mod-`4` Phase Lock -/

/-- Every `1`-step upward-exit point is odd and lies in the top third `2^(B+2) ≤ 3 * x + 1`
(strictly above `2^B` whenever `1 ≤ B`). -/
theorem isUpwardExit_odd_and_top_third {B L x : ℕ} (hL : 1 ≤ L) (h : IsUpwardExit B L x) :
    x % 2 = 1 ∧ 2 ^ (B + 2) ≤ 3 * x + 1 ∧ 2 ^ B ≤ x ∧ (1 ≤ B → 2 ^ B < x) := by
  have hx_lt : x < 2 ^ (B + 1) := h.1
  have h1 : 2 ^ (B + 1) ≤ shortcutStep x := by
    simpa [iterShortcut] using h.2 1 le_rfl hL
  have hodd : x % 2 = 1 := by
    by_contra hnot
    have hev : x % 2 = 0 := by omega
    have hst : shortcutStep x = x / 2 := by simp [shortcutStep, hev]
    omega
  have hst_odd : shortcutStep x = (3 * x + 1) / 2 := by
    unfold shortcutStep
    have hne : ¬ (x % 2 = 0) := by omega
    simp only [hne, ↓reduceIte]
  have htop : 2 ^ (B + 2) ≤ 3 * x + 1 := by
    have hpow : 2 ^ (B + 2) = 2 * 2 ^ (B + 1) := by ring
    omega
  have hge_pow : 2 ^ B ≤ x := by
    have hpow4 : 2 ^ (B + 2) = 4 * 2 ^ B := by ring
    omega
  refine ⟨hodd, htop, hge_pow, fun hB1 => ?_⟩
  have hpow4 : 2 ^ (B + 2) = 4 * 2 ^ B := by ring
  have h2B_ge2 : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB1
  omega

/-- Without any Diophantine or Wu input, `2 ≤ L` forces every upward-exit point to satisfy
`x % 4 = 3` and `shortcutStep x % 2 = 1` (top sixth of the shell). -/
theorem isUpwardExit_mod_four_eq_three {B L x : ℕ} (hL : 2 ≤ L) (h : IsUpwardExit B L x) :
    x % 4 = 3 ∧ shortcutStep x % 2 = 1 := by
  have hodd := (isUpwardExit_odd_and_top_third (by omega) h).1
  have hx_lt : x < 2 ^ (B + 1) := h.1
  have h2 : 2 ^ (B + 1) ≤ shortcutStep (shortcutStep x) := by
    simpa [iterShortcut] using h.2 2 (by omega) hL
  have hst1 : shortcutStep x = (3 * x + 1) / 2 := by
    unfold shortcutStep
    have hne : ¬ (x % 2 = 0) := by omega
    simp only [hne, ↓reduceIte]
  have hst1_odd : shortcutStep x % 2 = 1 := by
    by_contra hnot
    have hev : shortcutStep x % 2 = 0 := by omega
    have hst2 : shortcutStep (shortcutStep x) = ((3 * x + 1) / 2) / 2 := by
      have hy : ∀ y : ℕ, y % 2 = 0 → shortcutStep y = y / 2 := by
        intro y hy0
        unfold shortcutStep
        simp only [hy0, ↓reduceIte]
      rw [hy (shortcutStep x) hev, hst1]
    omega
  refine ⟨?_, hst1_odd⟩
  rw [hst1] at hst1_odd
  omega

/-- Universal top-sixth cardinality bound: for all `B : ℕ` and `2 ≤ L`,
`6 * (upwardExitFinset B L).card ≤ 2 ^ B + 5`. -/
theorem six_mul_upwardExitFinset_card_le {B L : ℕ} (hL : 2 ≤ L) :
    6 * (upwardExitFinset B L).card ≤ 2 ^ B + 5 := by
  let lo : ℕ := (2 ^ (B + 2) + 1) / 12
  let hi : ℕ := 2 ^ (B + 1) / 4
  have hmaps : Set.MapsTo (fun x : ℕ => x / 4)
      (upwardExitFinset B L : Set ℕ) (Finset.Ico lo hi : Set ℕ) := by
    intro x hx
    have hup : IsUpwardExit B L x := (mem_upwardExitFinset_iff B L x).mp hx
    have htop := (isUpwardExit_odd_and_top_third (by omega) hup).2.1
    have hmod := (isUpwardExit_mod_four_eq_three hL hup).1
    have hx_lt := hup.1
    simp only [Finset.coe_Ico, Set.mem_Ico, lo, hi]
    omega
  have hinj : Set.InjOn (fun x : ℕ => x / 4) (upwardExitFinset B L : Set ℕ) := by
    intro x hx y hy hdiv
    dsimp only at hdiv
    have hx4 := (isUpwardExit_mod_four_eq_three hL ((mem_upwardExitFinset_iff B L x).mp hx)).1
    have hy4 := (isUpwardExit_mod_four_eq_three hL ((mem_upwardExitFinset_iff B L y).mp hy)).1
    omega
  have hcard : (upwardExitFinset B L).card ≤ (Finset.Ico lo hi).card :=
    Finset.card_le_card_of_injOn (fun x : ℕ => x / 4) hmaps hinj
  rw [Nat.card_Ico] at hcard
  have hpow1 : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
  have hpow2 : 2 ^ (B + 2) = 4 * 2 ^ B := by ring
  dsimp only [lo, hi] at hcard
  omega

/-- Opposite-sign `3x - 1` upward-exit phase lock (`2 ≤ L`): forces `2^(B+2) + 1 ≤ 3 * x`,
`2^B < x`, and `x % 4 = 1`. -/
theorem isMinusUpwardExit_top_sixth_mod_four {B L x : ℕ} (hL : 2 ≤ L)
    (h : IsMinusUpwardExit B L x) :
    x % 2 = 1 ∧ 2 ^ (B + 2) + 1 ≤ 3 * x ∧ 2 ^ B < x ∧
      x % 4 = 1 ∧ shortcutMinusStep x % 2 = 1 := by
  have hx1 : 1 ≤ x := h.1
  have hx_lt : x < 2 ^ (B + 1) := h.2.1
  have h1 : 2 ^ (B + 1) ≤ shortcutMinusStep x := by
    simpa [iterMinusShortcut] using h.2.2 1 le_rfl (by omega)
  have h2 : 2 ^ (B + 1) ≤ shortcutMinusStep (shortcutMinusStep x) := by
    simpa [iterMinusShortcut] using h.2.2 2 (by omega) hL
  have hodd : x % 2 = 1 := by
    by_contra hnot
    have hev : ¬ (x % 2 = 1) := hnot
    have hst : shortcutMinusStep x = x / 2 := by simp [shortcutMinusStep, hev]
    omega
  have hst1 : shortcutMinusStep x = (3 * x - 1) / 2 := by simp [shortcutMinusStep, hodd]
  have hpow1 : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
  have hpow2 : 2 ^ (B + 2) = 4 * 2 ^ B := by ring
  have htop : 2 ^ (B + 2) + 1 ≤ 3 * x := by omega
  have hgt_pow : 2 ^ B < x := by omega
  have hst1_odd : shortcutMinusStep x % 2 = 1 := by
    by_contra hnot
    have hst2 : shortcutMinusStep (shortcutMinusStep x) = ((3 * x - 1) / 2) / 2 := by
      have hy : ∀ y : ℕ, ¬ (y % 2 = 1) → shortcutMinusStep y = y / 2 := by
        intro y hy0
        unfold shortcutMinusStep
        simp only [hy0, ↓reduceIte]
      rw [hy (shortcutMinusStep x) hnot, hst1]
    omega
  refine ⟨hodd, htop, hgt_pow, ?_, hst1_odd⟩
  rw [hst1] at hst1_odd
  omega

/-! ## 4. Horizon-`B` Mersenne Lower Barrier and Periodic-Orbit Exclusion -/

/-- Closed-form shortcut trajectory along the initial `k` odd steps of Mersenne seed `2^k - 1`. -/
theorem iterShortcut_mersenne_le {k t : ℕ} (ht : t ≤ k) :
    iterShortcut t (2 ^ k - 1) = 3 ^ t * 2 ^ (k - t) - 1 := by
  induction t with
  | zero => simp [iterShortcut]
  | succ t ih =>
      rw [iterShortcut_succ_right, ih (by omega)]
      have hrem : 1 ≤ k - t := by omega
      have hsplit : 2 ^ (k - t) = 2 * 2 ^ (k - (t + 1)) := by
        have hk : k - t = (k - (t + 1)) + 1 := by omega
        rw [hk, pow_succ]
        ring
      set q := 3 ^ t * 2 ^ (k - (t + 1))
      have h3pos : 0 < q := by positivity
      have hy_odd : (2 * q - 1) % 2 = 1 := by omega
      have hstep : shortcutStep (2 * q - 1) = (3 * (2 * q - 1) + 1) / 2 := by
        unfold shortcutStep
        have hne : ¬ ((2 * q - 1) % 2 = 0) := by omega
        simp only [hne, ↓reduceIte]
      have hrew1 : 3 ^ t * 2 ^ (k - t) - 1 = 2 * q - 1 := by
        rw [hsplit]
        dsimp only [q]
        have hmul : 3 ^ t * (2 * 2 ^ (k - (t + 1))) = 2 * (3 ^ t * 2 ^ (k - (t + 1))) := by ring
        rw [hmul]
      have hrew2 : 3 ^ (t + 1) * 2 ^ (k - (t + 1)) - 1 = 3 * q - 1 := by
        rw [pow_succ]
        dsimp only [q]
        have hmul : 3 ^ t * 3 * 2 ^ (k - (t + 1)) = 3 * (3 ^ t * 2 ^ (k - (t + 1))) := by ring
        rw [hmul]
      rw [hrew1, hstep, hrew2]
      omega

/-- Horizon-`B` Mersenne lower barrier: for every `B, L : ℕ` with `L ≤ B + 1`,
`2^(B+1) - 1` is an `L`-step upward-exit point, so `NoUpwardExit B L` is false. -/
theorem mersenne_isUpwardExit_le_succ (B L : ℕ) (hLB : L ≤ B + 1) :
    IsUpwardExit B L (2 ^ (B + 1) - 1) ∧ ¬ NoUpwardExit B L := by
  have hup : IsUpwardExit B L (2 ^ (B + 1) - 1) := by
    refine ⟨?_, fun t ht1 htL => ?_⟩
    · have hpos : 1 ≤ 2 ^ (B + 1) := Nat.one_le_two_pow
      omega
    · have htB : t ≤ B + 1 := le_trans htL hLB
      rw [iterShortcut_mersenne_le htB]
      have hpow_le : 2 ^ (t - 1) ≤ 3 ^ (t - 1) := Nat.pow_le_pow_left (by omega) (t - 1)
      have h3t : 3 ^ t = 3 * 3 ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
        ring
      have h2B : 2 ^ (B + 1) = 2 * (2 ^ (t - 1) * 2 ^ (B + 1 - t)) := by
        have hexp : B + 1 = 1 + ((t - 1) + (B + 1 - t)) := by omega
        conv_lhs => rw [hexp, pow_add, pow_add]
        ring
      have hmul : 2 ^ (t - 1) * 2 ^ (B + 1 - t) ≤ 3 ^ (t - 1) * 2 ^ (B + 1 - t) :=
        Nat.mul_le_mul_right _ hpow_le
      have hpos : 0 < 2 ^ (t - 1) * 2 ^ (B + 1 - t) := by positivity
      have hprod : 3 ^ t * 2 ^ (B + 1 - t) = 3 * (3 ^ (t - 1) * 2 ^ (B + 1 - t)) := by
        rw [h3t]; ring
      omega
  exact ⟨hup, fun hno => hno _ hup⟩

/-- No periodic `iterShortcut` point of period `1 ≤ S ≤ L` is an `L`-step upward-exit point. -/
theorem not_isUpwardExit_of_periodic {B L S x : ℕ} (hS1 : 1 ≤ S) (hSL : S ≤ L)
    (hper : iterShortcut S x = x) : ¬ IsUpwardExit B L x := by
  intro h
  have hge : 2 ^ (B + 1) ≤ iterShortcut S x := h.2 S hS1 hSL
  rw [hper] at hge
  exact not_lt_of_ge hge h.1

/-- No periodic `3x - 1` point of period `1 ≤ S ≤ L` is an `L`-step `IsMinusUpwardExit` witness,
and all iterates of `5` (`< 16`) and `17` (`< 256`) produce zero upward exits for `7 ≤ B` or `11 ≤ L`. -/
theorem minus_cycles_five_and_seventeen_no_upwardExit :
    (∀ {B L S x : ℕ}, 1 ≤ S → S ≤ L → iterMinusShortcut S x = x → ¬ IsMinusUpwardExit B L x) ∧
    (∀ t : ℕ, iterMinusShortcut t 5 < 16 ∧ iterMinusShortcut t 17 < 256) ∧
    (∀ B L : ℕ, (7 ≤ B ∧ 1 ≤ L) ∨ 11 ≤ L →
      ∀ t : ℕ, ¬ IsMinusUpwardExit B L (iterMinusShortcut t 5) ∧
        ¬ IsMinusUpwardExit B L (iterMinusShortcut t 17)) := by
  have hper_no : ∀ {B L S x : ℕ}, 1 ≤ S → S ≤ L → iterMinusShortcut S x = x →
      ¬ IsMinusUpwardExit B L x := by
    intro B L S x hS1 hSL hper h
    have hge := h.2.2 S hS1 hSL
    rw [hper] at hge
    exact not_lt_of_ge hge h.2.1
  have h5_per3 : ∀ k : ℕ, iterMinusShortcut (3 * k) 5 = 5 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Nat.mul_succ, iterMinusShortcut_add, ih]
        rfl
  have h5_lt : ∀ t : ℕ, iterMinusShortcut t 5 < 16 := by
    intro t
    have ht : t = 3 * (t / 3) + t % 3 := (Nat.div_add_mod t 3).symm
    have hrem : ∀ r ∈ Finset.range 3, iterMinusShortcut r 5 < 16 := by decide
    rw [ht, iterMinusShortcut_add, h5_per3]
    exact hrem (t % 3) (Finset.mem_range.mpr (Nat.mod_lt t (by decide)))
  have h17_lt : ∀ t : ℕ, iterMinusShortcut t 17 < 256 := by
    intro t
    have ht : t = 11 * (t / 11) + t % 11 := (Nat.div_add_mod t 11).symm
    have hrem : ∀ r ∈ Finset.range 11, iterMinusShortcut r 17 < 256 := by decide
    rw [ht, iterMinusShortcut_add, iterMinusShortcut_eleven_seventeen]
    exact hrem (t % 11) (Finset.mem_range.mpr (Nat.mod_lt t (by decide)))
  refine ⟨hper_no, fun t => ⟨h5_lt t, h17_lt t⟩, fun B L hBL t => ?_⟩
  rcases hBL with ⟨hB7, hL1⟩ | hL11
  · have h256 : 256 ≤ 2 ^ (B + 1) := by
      calc 256 = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    constructor
    · intro h
      have h1 := h.2.2 1 le_rfl hL1
      rw [← iterMinusShortcut_add] at h1
      have hlt := h5_lt (t + 1)
      omega
    · intro h
      have h1 := h.2.2 1 le_rfl hL1
      rw [← iterMinusShortcut_add] at h1
      have hlt := h17_lt (t + 1)
      omega
  · constructor
    · apply hper_no (S := 3) (by omega) (by omega)
      rw [← iterMinusShortcut_add, show t + 3 = 3 + t by omega, iterMinusShortcut_add]
      have h3 : iterMinusShortcut 3 5 = 5 := by decide
      rw [h3]
    · apply hper_no (S := 11) (by omega) hL11
      rw [← iterMinusShortcut_add, show t + 11 = 11 + t by omega, iterMinusShortcut_add]
      have h11 : iterMinusShortcut 11 17 = 17 := by decide
      rw [h11]

/-! ## 5. Last-Visit Extraction and Frequent-Shell Divergence Elimination -/

/-- Any divergent `iterShortcut` trajectory (`Tendsto ... atTop atTop`) produces an infinite-horizon
upward-exit point in every shell `B` with `n < 2^(B+1)`. -/
theorem exists_infinite_upwardExit_of_tendsto_atTop {n B : ℕ}
    (hdiv : Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop)
    (hn : n < 2 ^ (B + 1)) :
    ∃ x : ℕ, x < 2 ^ (B + 1) ∧ ∀ t : ℕ, 1 ≤ t → 2 ^ (B + 1) ≤ iterShortcut t x := by
  obtain ⟨T_hi, hT_hi⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hdiv (2 ^ (B + 1)))
  let S : Finset ℕ := (Finset.range (T_hi + 1)).filter (fun t => iterShortcut t n < 2 ^ (B + 1))
  have h0_mem : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hn⟩
  let t_star : ℕ := S.max' ⟨0, h0_mem⟩
  have ht_star_mem : t_star ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have hx_lt : iterShortcut t_star n < 2 ^ (B + 1) := (Finset.mem_filter.mp ht_star_mem).2
  refine ⟨iterShortcut t_star n, hx_lt, fun t ht1 => ?_⟩
  rw [← iterShortcut_add]
  by_cases hge : T_hi ≤ t_star + t
  · exact hT_hi (t_star + t) hge
  · by_contra hnot
    have hmem : t_star + t ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, lt_of_not_ge hnot⟩
    have hle_max : t_star + t ≤ t_star := Finset.le_max' S (t_star + t) hmem
    omega

/-- Frequent `NoUpwardExit B (L B)` along any horizon function `L : ℕ → ℕ` eliminates all divergent
`iterShortcut` orbits and forces every `n : ℕ` to be bounded and eventually periodic. -/
theorem frequent_noUpwardExit_eliminates_divergence_and_forces_cycles {L : ℕ → ℕ}
    (hfreq : ∃ᶠ B in Filter.atTop, NoUpwardExit B (L B)) (n : ℕ) :
    ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop ∧
      (∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ iterShortcut t₁ n = iterShortcut t₂ n) ∧
      (∃ M : ℕ, ∀ t : ℕ, iterShortcut t n ≤ M) := by
  have hnot_div : ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop := by
    intro hdiv
    have hev : ∀ᶠ B in Filter.atTop, ¬ NoUpwardExit B (L B) := by
      rw [Filter.eventually_atTop]
      refine ⟨n, fun B hB => ?_⟩
      have hn_lt : n < 2 ^ (B + 1) := by
        have hlt_pow : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
        omega
      obtain ⟨x, hx_lt, hx_ge⟩ := exists_infinite_upwardExit_of_tendsto_atTop hdiv hn_lt
      exact fun hno => hno x ⟨hx_lt, fun t ht1 _htL => hx_ge t ht1⟩
    obtain ⟨B, hno, hnot_no⟩ := (hfreq.and_eventually hev).exists
    exact hnot_no hno
  have hrep := (not_tendsto_iterShortcut_iff_repeats n).mp hnot_div
  obtain ⟨t₁, t₂, hlt, heq⟩ := hrep
  exact ⟨hnot_div, ⟨t₁, t₂, hlt, heq⟩, bounded_of_iterShortcut_repeat hlt heq⟩

/-! ## 6. Wu `κ = 9` Inclusion into `ballotWitnessFinset` and Strict Weakening of `#562` -/

/-- Finite-prefix Wu `κ = 9` strict-ballot lemma: if `3 ≤ x₀`, `∀ t ≤ L, x₀ ≤ iterShortcut t x₀`,
and `C₉ * L^10 < 3 * x₀` (for Wu's constant `C₉`), then the `L`-step parity word of `x₀` is a
strict ballot word (`IsBallotCongruenceWitness L x₀`). -/
theorem upwardExit_subset_ballotWitnessFinset_eventually :
    ∃ B_up : ℕ, 1 ≤ B_up ∧
      ∀ B : ℕ, B_up ≤ B →
        upwardExitFinset B (21 * B) ⊆ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) ∧
        ((upwardExitFinset B (21 * B)).card : ℝ) < (2 : ℝ) ^ ((19 / 20 : ℝ) * (B : ℝ)) := by
  obtain ⟨C₉, hmeas9⟩ := linear_form_two_log_kappa9_unconditional
  have hC9_pos : 0 < C₉ := hmeas9.2.1
  obtain ⟨B_lin, hB_lin⟩ := exists_linear_horizon_below_wu_threshold hC9_pos
  refine ⟨max 1 B_lin, le_max_left 1 B_lin, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := le_trans (le_max_left 1 B_lin) hB
  have hB_wu : B_lin ≤ B := le_trans (le_max_right 1 B_lin) hB
  have h21_wu : C₉ * ((21 * B : ℕ) : ℝ) ^ (10 : ℕ) < 3 * (2 ^ B : ℝ) := (hB_lin B hB_wu).2
  have hsub : upwardExitFinset B (21 * B) ⊆ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) := by
    intro x hx
    have hup : IsUpwardExit B (21 * B) x := (mem_upwardExitFinset_iff B (21 * B) x).mp hx
    have htop := isUpwardExit_odd_and_top_third (by omega) hup
    have hx_gt_2B : 2 ^ B < x := htop.2.2.2 hB1
    have hx3 : 3 ≤ x := by
      have h2B_ge2 : 2 ≤ 2 ^ B := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB1
      omega
    simp only [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨le_of_lt hx_gt_2B, hup.1⟩, ?_⟩
    rw [isBallotCongruenceWitness_iff_isStrictBallotWord]
    intro t ht1 htL
    have hmin_t : ∀ s : ℕ, s ≤ t → x ≤ iterShortcut s x := by
      intro s hs
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · simp [iterShortcut]
      · exact le_trans (le_of_lt hup.1) (hup.2 s hs_pos (le_trans hs htL))
    set m := onesTotal t (fun k => (iterShortcut k x % 2 == 1))
    have hm_le : m ≤ t := onesTotal_parity_le x t
    have hlf := hmeas9.2.2 t m ht1 hm_le
    have hgap := finite_prefix_min_log_cap hx3 hmin_t
    have ht_pow_le : ((t : ℝ) ^ (10 : ℕ)) ≤ ((21 * B : ℕ) : ℝ) ^ (10 : ℕ) := by
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast htL) 10
    have hx_real_ge : (2 ^ B : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_of_lt hx_gt_2B)
    have ht_wu : C₉ * (t : ℝ) ^ (10 : ℕ) < 3 * (x : ℝ) := by
      calc C₉ * (t : ℝ) ^ (10 : ℕ)
          ≤ C₉ * ((21 * B : ℕ) : ℝ) ^ (10 : ℕ) :=
            mul_le_mul_of_nonneg_left ht_pow_le (le_of_lt hC9_pos)
        _ < 3 * (2 ^ B : ℝ) := h21_wu
        _ ≤ 3 * (x : ℝ) := by linarith
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
    · have hev : (2 ^ t) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      have hodd : (3 ^ m) % 2 = 1 := three_pow_mod_two m
      omega
    · have h3_lt_2 : (3 : ℝ) ^ m < (2 : ℝ) ^ t := by exact_mod_cast hlt
      have hlin_pos : 0 < (t : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
        have hl := Real.log_lt_log (by positivity) h3_lt_2
        rw [Real.log_pow, Real.log_pow] at hl
        linarith
      rw [abs_of_pos hlin_pos] at hlf
      have hmul : 1 ≤ ((t : ℝ) / (3 * (x : ℝ))) * (C₉ * (t : ℝ) ^ (9 : ℝ)) :=
        hlf.trans (mul_le_mul_of_nonneg_right hgap (by positivity))
      have hLp : (t : ℝ) * (t : ℝ) ^ (9 : ℝ) = (t : ℝ) ^ (10 : ℕ) := by
        rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      have hrew : ((t : ℝ) / (3 * (x : ℝ))) * (C₉ * (t : ℝ) ^ (9 : ℝ)) =
          (C₉ * (t : ℝ) ^ (10 : ℕ)) / (3 * (x : ℝ)) := by
        calc ((t : ℝ) / (3 * (x : ℝ))) * (C₉ * (t : ℝ) ^ (9 : ℝ))
            = C₉ * ((t : ℝ) * (t : ℝ) ^ (9 : ℝ)) / (3 * (x : ℝ)) := by ring
          _ = (C₉ * (t : ℝ) ^ (10 : ℕ)) / (3 * (x : ℝ)) := by rw [hLp]
      have hx_pos : (0 : ℝ) < 3 * (x : ℝ) := by positivity
      rw [hrew, one_le_div hx_pos] at hmul
      linarith
  refine ⟨hsub, ?_⟩
  have hle_card : ((upwardExitFinset B (21 * B)).card : ℝ) ≤
      ((ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact lt_of_le_of_lt hle_card (actual_shell_linear_horizon_power_saving hB1)

/-- Wall 1 (`LinearHorizonBallotDisjoint (fun B => 21 * B) B₀`) strictly implies eventual and
frequent `NoUpwardExit B (21 * B)`. -/
theorem linearHorizonBallotDisjoint_implies_frequent_noUpwardExit {B₀ : ℕ}
    (hdisj : LinearHorizonBallotDisjoint (fun B => 21 * B) B₀) :
    (∀ᶠ B in Filter.atTop, NoUpwardExit B (21 * B)) ∧
      (∃ᶠ B in Filter.atTop, NoUpwardExit B (21 * B)) := by
  obtain ⟨B_up, _hB1, hsub⟩ := upwardExit_subset_ballotWitnessFinset_eventually
  have hempty_all := (linearHorizonBallotDisjoint_iff_ballotWitnessFinset_empty
    (fun B => 21 * B) B₀).mp hdisj
  have hev : ∀ᶠ B in Filter.atTop, NoUpwardExit B (21 * B) := by
    rw [Filter.eventually_atTop]
    refine ⟨max B₀ B_up, fun B hB => ?_⟩
    rw [noUpwardExit_iff_upwardExitFinset_empty]
    have hbw_empty : ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) = ∅ :=
      hempty_all B (le_trans (le_max_left B₀ B_up) hB)
    have hinc := (hsub B (le_trans (le_max_right B₀ B_up) hB)).1
    exact Finset.subset_empty.mp (hbw_empty ▸ hinc)
  exact ⟨hev, hev.frequently⟩

/-! ## 7. Packaged Principal Theorem (`#579`) -/

/-- **Frequent-Shell Top-Sixth Upward-Exit Divergence Split (`#579`):**
Unifies (1) the deterministic trajectory pigeonhole dichotomy (`¬ Tendsto ... atTop ↔` state
repetition and boundedness), (2) the Wu-free top-sixth and opposite-sign mod-`4` phase lock
(`x % 4 = 3` and `6 * card ≤ 2^B + 5` vs. `x % 4 = 1` for `3x - 1`), (3) the universal horizon-`B`
Mersenne lower barrier (`1 ≤ L ≤ B + 1 → ¬ NoUpwardExit B L`), (4) bounded-cycle and `{5, 17}`
exclusion from upward exits, (5) frequent-shell divergence elimination (`∃ᶠ B, NoUpwardExit B (L B)`
forces every `n : ℕ` into a finite cycle), and (6) Wu `κ = 9` Wall-1 inclusion with unconditional
`< 2 ^ ((19 / 20) * B)` upward-exit power saving. -/
theorem divergence_upward_exit_top_sixth_and_frequent_shell_reduction :
    (∀ n : ℕ,
      (¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop ↔
        ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ iterShortcut t₁ n = iterShortcut t₂ n) ∧
      ((∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ iterShortcut t₁ n = iterShortcut t₂ n) →
        ∃ M : ℕ, ∀ t : ℕ, iterShortcut t n ≤ M)) ∧
    (∀ B L : ℕ, 2 ≤ L →
      (∀ x : ℕ, IsUpwardExit B L x →
        2 ^ (B + 2) ≤ 3 * x + 1 ∧ x % 4 = 3 ∧ shortcutStep x % 2 = 1) ∧
      6 * (upwardExitFinset B L).card ≤ 2 ^ B + 5 ∧
      (∀ x : ℕ, IsMinusUpwardExit B L x →
        2 ^ (B + 2) + 1 ≤ 3 * x ∧ 2 ^ B < x ∧ x % 4 = 1 ∧ shortcutMinusStep x % 2 = 1)) ∧
    (∀ B L : ℕ, L ≤ B + 1 →
      IsUpwardExit B L (2 ^ (B + 1) - 1) ∧ ¬ NoUpwardExit B L) ∧
    ((∀ {B L S x : ℕ}, 1 ≤ S → S ≤ L → iterShortcut S x = x → ¬ IsUpwardExit B L x) ∧
      (∀ B L : ℕ, (7 ≤ B ∧ 1 ≤ L) ∨ 11 ≤ L →
        ∀ t : ℕ, ¬ IsMinusUpwardExit B L (iterMinusShortcut t 5) ∧
          ¬ IsMinusUpwardExit B L (iterMinusShortcut t 17))) ∧
    (∀ L : ℕ → ℕ, (∃ᶠ B in Filter.atTop, NoUpwardExit B (L B)) →
      ∀ n : ℕ,
        ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop ∧
        (∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ iterShortcut t₁ n = iterShortcut t₂ n) ∧
        (∃ M : ℕ, ∀ t : ℕ, iterShortcut t n ≤ M)) ∧
    ((∃ B_up : ℕ, 1 ≤ B_up ∧ ∀ B : ℕ, B_up ≤ B →
        upwardExitFinset B (21 * B) ⊆ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) ∧
        ((upwardExitFinset B (21 * B)).card : ℝ) < (2 : ℝ) ^ ((19 / 20 : ℝ) * (B : ℝ))) ∧
      (∀ B₀ : ℕ, LinearHorizonBallotDisjoint (fun B => 21 * B) B₀ →
        (∀ᶠ B in Filter.atTop, NoUpwardExit B (21 * B)) ∧
        (∃ᶠ B in Filter.atTop, NoUpwardExit B (21 * B)))) := by
  refine ⟨?_, ?_, mersenne_isUpwardExit_le_succ, ?_, ?_, ?_⟩
  · intro n
    refine ⟨not_tendsto_iterShortcut_iff_repeats n, ?_⟩
    rintro ⟨t₁, t₂, hlt, hrep⟩
    exact bounded_of_iterShortcut_repeat hlt hrep
  · intro B L hL2
    refine ⟨fun x hx => ?_, six_mul_upwardExitFinset_card_le hL2, fun x hx => ?_⟩
    · have htop := (isUpwardExit_odd_and_top_third (by omega) hx).2.1
      have hmod := isUpwardExit_mod_four_eq_three hL2 hx
      exact ⟨htop, hmod.1, hmod.2⟩
    · have hm := isMinusUpwardExit_top_sixth_mod_four hL2 hx
      exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
  · exact ⟨fun hS1 hSL hper => not_isUpwardExit_of_periodic hS1 hSL hper,
      minus_cycles_five_and_seventeen_no_upwardExit.2.2⟩
  · intro L hfreq n
    exact frequent_noUpwardExit_eliminates_divergence_and_forces_cycles hfreq n
  · exact ⟨upwardExit_subset_ballotWitnessFinset_eventually,
      fun B₀ hdisj => linearHorizonBallotDisjoint_implies_frequent_noUpwardExit hdisj⟩

end CollatzAnalytic.DivergenceUpwardExitFrequentShellCore

-- APAF Bioinformatics | DivergenceUpwardExitFrequentShellCore.lean | Approved | 2026-12-18
