/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.IterShortcutRunPairExtractionBase
import CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore
import CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase

/-!
# Unconditional `0`-Axiom Block-Count Subclass Upgrade of `#598` (`#622`)

Eliminates every strict-ballot `3x + 1` word inside the Wu record floor
`3 * x₀ ≤ C₉ * (L + 1)^10` with **zero `SchlickeweiSAdicSubspaceProp` axiom** and without `#599`'s
lower annulus `C₉ * L^10 < 3 * x₀`, across:
1. Bounded alternating `1`/`0`-run block count `R(w) ≤ K` (`∀ K : ℕ`).
2. Sub-logarithmic `R(w) ≤ c₀ * log L / (log log L)^2` (`∀ c₀ > 0`).
3. Logarithmic `R(w) ≤ c * log L` (`∀ c < 2 / log gammaBi`, strictly beating `2 / log (log₂ 3)`).

Also bundles the `Side B` constant-`η` pairwise two-logarithm steady-state adversary floor,
`Foil 1a` (`R(1^L) = 1`), `Foil 3` (`3x + 9` breaking primitive `3`-adic LTE), and an explicit
non-closure declaration (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.UnconditionalBlockCountWuFloorCore

noncomputable section

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.IterShortcutRunPairExtractionBase
open CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.UnconditionalSubLog23RunPairAltitudeBase
open CollatzAnalytic.ThreeAdicLteAndAllRBackwardCapBase
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase

/-! ## 1. Alternating Run-Block Counter & Exact `2k ≤ R(w) ≤ 2k + 2` Sandwich -/

/-- Parity word emitted by `iterShortcut` (`true` iff odd). -/
def shortcutParityWord (x₀ : ℕ) : ℕ → Bool :=
  fun k => (iterShortcut k x₀ % 2 == 1)

/-- Exact alternating `1`/`0`-run block count `R(w)` on `[0, L)`. -/
def altRunCount (L : ℕ) (w : ℕ → Bool) : ℕ :=
  if L = 0 then 0 else 1 + ((Finset.range (L - 1)).filter (fun t => w (t + 1) ≠ w t)).card

private lemma iterShortcut_ones_parity {u q : ℕ} (hq : 1 ≤ q) :
    ∀ i < u, iterShortcut i (2 ^ u * q - 1) % 2 = 1 := by
  induction u generalizing q with
  | zero => intro _ h; omega
  | succ u ih =>
      intro i hi
      have h2 : 2 ^ (u + 1) * q = 2 * (2 ^ u * q) := by rw [pow_succ']; ring
      have hp : 1 ≤ 2 ^ u * q := Nat.mul_pos (Nat.one_le_two_pow) hq
      cases i with
      | zero => change (2 ^ (u + 1) * q - 1) % 2 = 1; omega
      | succ j =>
          rw [show j + 1 = 1 + j by omega, iterShortcut_add]
          have hst : iterShortcut 1 (2 ^ (u + 1) * q - 1) = 2 ^ u * (3 * q) - 1 := by
            change shortcutStep (2 ^ (u + 1) * q - 1) = 2 ^ u * (3 * q) - 1
            have hne : (2 * (2 ^ u * q) - 1) % 2 ≠ 0 := by omega
            simp only [shortcutStep, h2, hne, ↓reduceIte]
            rw [show 2 ^ u * (3 * q) = 3 * (2 ^ u * q) by ring]; omega
          rw [hst]; exact ih (by omega) j (by omega)

private lemma iterShortcut_zeros_parity {r y : ℕ} (hy : 1 ≤ y) :
    ∀ j < r, iterShortcut j (2 ^ r * y) % 2 = 0 := by
  induction r generalizing y with
  | zero => intro _ h; omega
  | succ r ih =>
      intro j hj
      have h2 : 2 ^ (r + 1) * y = 2 * (2 ^ r * y) := by rw [pow_succ']; ring
      cases j with
      | zero => change (2 ^ (r + 1) * y) % 2 = 0; omega
      | succ i =>
          rw [show i + 1 = 1 + i by omega, iterShortcut_add]
          have hst : iterShortcut 1 (2 ^ (r + 1) * y) = 2 ^ r * y := by
            change shortcutStep (2 ^ (r + 1) * y) = 2 ^ r * y
            have hev : (2 * (2 ^ r * y)) % 2 = 0 := by omega
            simp only [shortcutStep, h2, hev, ↓reduceIte]; omega
          rw [hst]; exact ih hy i (by omega)

private lemma iterShortcut_ones_end {u q : ℕ} (hq : 1 ≤ q) :
    iterShortcut u (2 ^ u * q - 1) = 3 ^ u * q - 1 := by
  induction u generalizing q with
  | zero => simp [iterShortcut]
  | succ u ih =>
      have hp : 1 ≤ 2 ^ u * q := Nat.mul_pos (Nat.one_le_two_pow) hq
      have h2 : 2 ^ (u + 1) * q = 2 * (2 ^ u * q) := by rw [pow_succ']; ring
      have hst : shortcutStep (2 ^ (u + 1) * q - 1) = 2 ^ u * (3 * q) - 1 := by
        have hne : (2 * (2 ^ u * q) - 1) % 2 ≠ 0 := by omega
        simp only [shortcutStep, h2, hne, ↓reduceIte]
        rw [show 2 ^ u * (3 * q) = 3 * (2 ^ u * q) by ring]; omega
      rw [show iterShortcut (u + 1) (2 ^ (u + 1) * q - 1) =
            iterShortcut (1 + u) (2 ^ (u + 1) * q - 1) by rw [add_comm], iterShortcut_add]
      change iterShortcut u (shortcutStep (2 ^ (u + 1) * q - 1)) = _
      rw [hst, ih (by omega), pow_succ]; ring

lemma valley_interval_parity {x₀ : ℕ} (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (n : ℕ) :
    (∀ i < orbitRunU x₀ n, shortcutParityWord x₀ (valleyTime x₀ n + i) = true) ∧
    (∀ j < orbitRunR x₀ n, shortcutParityWord x₀ (valleyTime x₀ n + orbitRunU x₀ n + j) = false) := by
  have hsp := valleyState_spec hx₀_pos hx₀_odd n
  have hst := runPair_step_spec hsp.1 hsp.2.1
  dsimp only at hst
  have hx_eq : valleyState x₀ n = 2 ^ orbitRunU x₀ n * orbitRunQ x₀ n - 1 := by
    have := hsp.2.2.2.2.2.2.2.2.1; omega
  constructor
  · intro i hi
    unfold shortcutParityWord
    rw [iterShortcut_add, hsp.2.2.1, hx_eq]
    have hp := iterShortcut_ones_parity hsp.2.2.2.2.2.2.1 i hi
    simp [hp]
  · intro j hj
    unfold shortcutParityWord
    rw [add_assoc, iterShortcut_add, hsp.2.2.1, iterShortcut_add, hx_eq,
      iterShortcut_ones_end hsp.2.2.2.2.2.2.1]
    change (iterShortcut j (3 ^ runPairU (valleyState x₀ n) * runPairQ (valleyState x₀ n) - 1) % 2 == 1) = false
    rw [hst.2.2.2.2.2.2.2.1]
    have hp := iterShortcut_zeros_parity hst.2.2.2.2.2.1 j hj
    change iterShortcut j (2 ^ runPairR (valleyState x₀ n) * runPairNext (valleyState x₀ n)) % 2 = 0 at hp
    simp only [beq_eq_false_iff_ne, ne_eq, hp]; decide

lemma switch_iff_in_run_pair {x₀ : ℕ} (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (n t : ℕ)
    (hlo : valleyTime x₀ n ≤ t) (hhi : t < valleyTime x₀ (n + 1)) :
    (shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t) ↔
      (t = valleyTime x₀ n + orbitRunU x₀ n - 1 ∨ t = valleyTime x₀ (n + 1) - 1) := by
  have hsp := valleyState_spec hx₀_pos hx₀_odd n
  have hsp1 := valleyState_spec hx₀_pos hx₀_odd (n + 1)
  have hu := hsp.2.2.2.2.1
  have hr := hsp.2.2.2.2.2.1
  have hvt : valleyTime x₀ (n + 1) = valleyTime x₀ n + orbitRunU x₀ n + orbitRunR x₀ n := rfl
  have ⟨h1, h0⟩ := valley_interval_parity hx₀_pos hx₀_odd n
  have ⟨h1_n, _⟩ := valley_interval_parity hx₀_pos hx₀_odd (n + 1)
  by_cases hlt_u : t + 1 < valleyTime x₀ n + orbitRunU x₀ n
  · have ha : shortcutParityWord x₀ t = true := by
      simpa [show valleyTime x₀ n + (t - valleyTime x₀ n) = t by omega] using h1 (t - valleyTime x₀ n) (by omega)
    have hb : shortcutParityWord x₀ (t + 1) = true := by
      simpa [show valleyTime x₀ n + (t + 1 - valleyTime x₀ n) = t + 1 by omega] using h1 (t + 1 - valleyTime x₀ n) (by omega)
    rw [ha, hb]; exact ⟨fun h => absurd rfl h, fun h => by rcases h with rfl | rfl <;> omega⟩
  · by_cases heq_u : t = valleyTime x₀ n + orbitRunU x₀ n - 1
    · have ha : shortcutParityWord x₀ t = true := by
        simpa [show valleyTime x₀ n + (orbitRunU x₀ n - 1) = t by omega] using h1 (orbitRunU x₀ n - 1) (by omega)
      have hb : shortcutParityWord x₀ (t + 1) = false := by
        simpa [show valleyTime x₀ n + orbitRunU x₀ n + 0 = t + 1 by omega] using h0 0 (by omega)
      rw [ha, hb]; exact ⟨fun _ => Or.inl heq_u, fun _ => by decide⟩
    · by_cases hlt_r : t + 1 < valleyTime x₀ (n + 1)
      · have ha : shortcutParityWord x₀ t = false := by
          simpa [show valleyTime x₀ n + orbitRunU x₀ n + (t - (valleyTime x₀ n + orbitRunU x₀ n)) = t by omega]
            using h0 (t - (valleyTime x₀ n + orbitRunU x₀ n)) (by omega)
        have hb : shortcutParityWord x₀ (t + 1) = false := by
          simpa [show valleyTime x₀ n + orbitRunU x₀ n + (t + 1 - (valleyTime x₀ n + orbitRunU x₀ n)) = t + 1 by omega]
            using h0 (t + 1 - (valleyTime x₀ n + orbitRunU x₀ n)) (by omega)
        rw [ha, hb]; exact ⟨fun h => absurd rfl h, fun h => by rcases h with rfl | rfl <;> omega⟩
      · have heq_r : t = valleyTime x₀ (n + 1) - 1 := by omega
        have ha : shortcutParityWord x₀ t = false := by
          simpa [show valleyTime x₀ n + orbitRunU x₀ n + (orbitRunR x₀ n - 1) = t by omega]
            using h0 (orbitRunR x₀ n - 1) (by omega)
        have hb : shortcutParityWord x₀ (t + 1) = true := by
          simpa [show valleyTime x₀ (n + 1) + 0 = t + 1 by omega] using h1_n 0 (by omega)
        rw [ha, hb]; exact ⟨fun _ => Or.inr heq_r, fun _ => by decide⟩

private lemma switches_count_at_valley {x₀ : ℕ} (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (k : ℕ) :
    ((Finset.range (valleyTime x₀ k)).filter
      (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t)).card = 2 * k := by
  induction k with
  | zero => simp [valleyTime]
  | succ k ih =>
      have hsp := valleyState_spec hx₀_pos hx₀_odd k
      have hu := hsp.2.2.2.2.1
      have hr := hsp.2.2.2.2.2.1
      have hvt : valleyTime x₀ (k + 1) = valleyTime x₀ k + orbitRunU x₀ k + orbitRunR x₀ k := rfl
      have hsplit : Finset.range (valleyTime x₀ (k + 1)) =
          Finset.range (valleyTime x₀ k) ∪ Finset.Ico (valleyTime x₀ k) (valleyTime x₀ (k + 1)) := by
        ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (valleyTime x₀ k))
          (Finset.Ico (valleyTime x₀ k) (valleyTime x₀ (k + 1))) :=
        Finset.disjoint_left.mpr fun t h1 h2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih]
      have hico : (Finset.Ico (valleyTime x₀ k) (valleyTime x₀ (k + 1))).filter
          (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t) =
          {valleyTime x₀ k + orbitRunU x₀ k - 1, valleyTime x₀ (k + 1) - 1} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hlo, hhi⟩, hsw⟩
          exact (switch_iff_in_run_pair hx₀_pos hx₀_odd k t hlo hhi).mp hsw
        · intro hor
          have hlo : valleyTime x₀ k ≤ t := by rcases hor with rfl | rfl <;> omega
          have hhi : t < valleyTime x₀ (k + 1) := by rcases hor with rfl | rfl <;> omega
          exact ⟨⟨hlo, hhi⟩, (switch_iff_in_run_pair hx₀_pos hx₀_odd k t hlo hhi).mpr hor⟩
      rw [hico, Finset.card_pair (by omega)]; omega

/-- **Exact Run-Pair / Block-Count Sandwich (`0` Axioms):** For every odd `x₀ ≥ 1` and `L ≥ 1`,
there exists `k` with `valleyTime x₀ k ≤ L < valleyTime x₀ (k + 1)` and `2k ≤ R(w) ≤ 2k + 2`. -/
theorem run_pair_count_sandwich_altRunCount {x₀ L : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (hL : 1 ≤ L) :
    ∃ k : ℕ, valleyTime x₀ k ≤ L ∧ L < valleyTime x₀ (k + 1) ∧
      2 * k ≤ altRunCount L (shortcutParityWord x₀) ∧
      altRunCount L (shortcutParityWord x₀) ≤ 2 * k + 2 := by
  have hex : ∃ n : ℕ, L < valleyTime x₀ (n + 1) := ⟨L, by
    have := (valleyState_spec hx₀_pos hx₀_odd (L + 1)).2.2.2.1; omega⟩
  set k := Nat.find hex
  have hk_hi : L < valleyTime x₀ (k + 1) := Nat.find_spec hex
  have hk_lo : valleyTime x₀ k ≤ L := by
    by_cases hk0 : k = 0
    · rw [hk0]; simp [valleyTime]
    · have hnot := Nat.find_min hex (show k - 1 < k by omega)
      rw [show k - 1 + 1 = k by omega] at hnot
      omega
  refine ⟨k, hk_lo, hk_hi, ?_, ?_⟩
  · unfold altRunCount; rw [ite_eq_right (by omega : L ≠ 0)]
    by_cases hkeq : L = valleyTime x₀ k
    · have hk1 : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0] at hkeq; simp [valleyTime] at hkeq; omega
      have hsub : (Finset.range (valleyTime x₀ k)).filter
          (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t) ⊆
          insert (valleyTime x₀ k - 1) ((Finset.range (L - 1)).filter
            (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t)) := fun t ht => by
        rcases Finset.mem_filter.mp ht with ⟨htr, hsw⟩
        have hlt : t < valleyTime x₀ k := Finset.mem_range.mp htr
        by_cases heq : t = valleyTime x₀ k - 1
        · subst heq; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsw⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [switches_count_at_valley hx₀_pos hx₀_odd k] at hc; omega
    · have hsub : (Finset.range (valleyTime x₀ k)).filter
          (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t) ⊆
          (Finset.range (L - 1)).filter (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t) :=
        Finset.filter_subset_filter _ (Finset.range_mono (by omega))
      have hc := Finset.card_le_card hsub
      rw [switches_count_at_valley hx₀_pos hx₀_odd k] at hc; omega
  · unfold altRunCount; rw [ite_eq_right (by omega : L ≠ 0)]
    have hsub : (Finset.range (L - 1)).filter (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t) ⊆
        (Finset.range (valleyTime x₀ (k + 1) - 1)).filter (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t) :=
      Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    have hle_last : ((Finset.range (valleyTime x₀ (k + 1) - 1)).filter
        (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t)).card + 1 ≤
        ((Finset.range (valleyTime x₀ (k + 1))).filter
          (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t)).card := by
      have hvt_pos : 1 ≤ valleyTime x₀ (k + 1) := by omega
      have hmem : valleyTime x₀ (k + 1) - 1 ∈ (Finset.range (valleyTime x₀ (k + 1))).filter
          (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        exact (switch_iff_in_run_pair hx₀_pos hx₀_odd k (valleyTime x₀ (k + 1) - 1)
          (by have := (valleyState_spec hx₀_pos hx₀_odd k).2.2.2.2.1
              have := (valleyState_spec hx₀_pos hx₀_odd k).2.2.2.2.2.1
              change valleyTime x₀ k ≤ valleyTime x₀ k + orbitRunU x₀ k + orbitRunR x₀ k - 1; omega)
          (by omega)).mpr (Or.inr rfl)
      have hnm : valleyTime x₀ (k + 1) - 1 ∉ (Finset.range (valleyTime x₀ (k + 1) - 1)).filter
          (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t) := by simp
      have hsub' : insert (valleyTime x₀ (k + 1) - 1) ((Finset.range (valleyTime x₀ (k + 1) - 1)).filter
          (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t)) ⊆
          (Finset.range (valleyTime x₀ (k + 1))).filter
            (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t) := by
        intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hmem
        · exact Finset.filter_subset_filter _ (Finset.range_mono (by omega)) ht'
      have := Finset.card_le_card hsub'
      rwa [Finset.card_insert_of_notMem hnm] at this
    rw [switches_count_at_valley hx₀_pos hx₀_odd (k + 1)] at hle_last
    have h1 := Finset.card_le_card hsub
    omega

lemma valleyTime_telescope_eq (x₀ n : ℕ) :
    valleyTime x₀ n + orbitRunU x₀ n =
      orbitRunU x₀ 0 + ∑ j ∈ Finset.range n, (orbitRunR x₀ j + orbitRunU x₀ (j + 1)) := by
  induction n with
  | zero => simp [valleyTime]
  | succ n ih =>
      rw [Finset.sum_range_succ,
        show valleyTime x₀ (n + 1) = valleyTime x₀ n + orbitRunU x₀ n + orbitRunR x₀ n from rfl]
      omega

/-! ## 2. Unconditional `0`-Axiom Wu Record-Floor Elimination Theorems -/

private lemma odd_pos_of_strict_ballot {x₀ L : ℕ} (hL : 1 ≤ L)
    (hbal : IsStrictBallotWord L (shortcutParityWord x₀)) : 1 ≤ x₀ ∧ x₀ % 2 = 1 := by
  have h1 := hbal 1 le_rfl hL
  simp only [onesTotal_succ, show onesTotal 0 (shortcutParityWord x₀) = 0 from rfl,
    zero_add, shortcutParityWord, iterShortcut] at h1
  by_cases hodd : x₀ % 2 = 1
  · exact ⟨by omega, hodd⟩
  · simp [hodd] at h1

/-- **Theorem 2A (`0` Axioms, Unconditional Wu-Floor `R(w)` Lower Bound):**
No `SchlickeweiSAdicSubspaceProp`, no `#599` lower annulus `C₉ * L^10 < 3 * x₀`. -/
theorem unconditional_wu_floor_alt_run_lower_bound (C₉ : ℝ) (_hC9 : 0 < C₉) :
    ∃ L_wu : ℕ, 2 ≤ L_wu ∧ ∀ L : ℕ, L_wu ≤ L → ∀ x₀ : ℕ,
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      IsStrictBallotWord L (shortcutParityWord x₀) →
      (2 / Real.log gammaBi) *
          (Real.log (L : ℝ) -
            Real.log (13 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12))) - 4 ≤
        (altRunCount L (shortcutParityWord x₀) : ℝ) := by
  set L_wu : ℕ := max 2 (Nat.ceil (C₉ / 3 + 2))
  refine ⟨L_wu, le_max_left _ _, fun L hL x₀ hwu hbal => ?_⟩
  have ⟨hx₀_pos, hx₀_odd⟩ := odd_pos_of_strict_ballot (by omega : 1 ≤ L) hbal
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hg_32, _, _, _, _⟩ := gammaBi_lt_gammaBL_lt_log2_3
  have hlog_g : 0 < Real.log gammaBi := Real.log_pos (by linarith)
  have hA0_le : Real.log ((2 ^ orbitRunU x₀ 0 * orbitRunQ x₀ 0 : ℕ) : ℝ) / Real.log 2 ≤
      11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) := by
    have hsp0 := valleyState_spec hx₀_pos hx₀_odd 0
    have hxp1 : 2 ^ orbitRunU x₀ 0 * orbitRunQ x₀ 0 = x₀ + 1 := by
      have := hsp0.2.2.2.2.2.2.2.2.1; change x₀ + 1 = _ at this; exact this.symm
    have hL_c : C₉ / 3 + 2 ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (C₉ / 3 + 2) ≤ L))
    have hL2_ge : (L + 1 : ℝ) ≤ (L + 2 : ℝ) := by linarith
    have hx_bd : ((x₀ + 1 : ℕ) : ℝ) ≤ ((L + 2 : ℕ) : ℝ) ^ (11 : ℕ) := by
      have h1 : ((x₀ + 1 : ℕ) : ℝ) ≤ (C₉ / 3 + 1) * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
        have h10 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L + 1))
        push_cast at hwu h10 ⊢; rw [add_mul, one_mul]; linarith
      have h2 : (C₉ / 3 + 1) ≤ ((L + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h3 : ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) ≤ ((L + 2 : ℕ) : ℝ) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 10
      rw [show (11 : ℕ) = 1 + 10 by rfl, pow_add, pow_one]
      exact h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
    rw [hxp1]
    have hlg := Real.log_le_log (by positivity) hx_bd
    rw [Real.log_pow, show ((11 : ℕ) : ℝ) = 11 by norm_num] at hlg
    rw [show 11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) =
        (11 * Real.log ((L + 2 : ℕ) : ℝ)) / Real.log 2 by ring]
    exact div_le_div_of_nonneg_right hlg hlog2_pos.le
  obtain ⟨k, _, hk_hi, h2k_le, hR_le⟩ := run_pair_count_sandwich_altRunCount hx₀_pos hx₀_odd (by omega : 1 ≤ L)
  set M : ℕ := (k + 2) / 2
  have hM_ge : k + 1 ≤ 2 * M := by omega
  have h2M_le : 2 * M ≤ k + 2 := by omega
  have hchain := (unconditional_bidir_run_pair_chain_bounds
    (u := orbitRunU x₀) (r := orbitRunR x₀) (q := orbitRunQ x₀)
    (fun j => (valleyState_spec hx₀_pos hx₀_odd j).2.2.2.2.1)
    (fun j => (valleyState_spec hx₀_pos hx₀_odd j).2.2.2.2.2.1)
    (fun j => by have := (valleyState_spec hx₀_pos hx₀_odd j).2.2.2.2.2.2.2.1; exact ⟨orbitRunQ x₀ j / 2, by omega⟩)
    (fun j => by
      have hz := (valleyState_spec hx₀_pos hx₀_odd j).2.2.2.2.2.2.2.2.2
      have h2r : 1 ≤ 2 ^ orbitRunR x₀ j := Nat.one_le_two_pow
      zify [h2r]; linarith)).2 M
  have hu0_le : (orbitRunU x₀ 0 : ℝ) ≤
      Real.log ((2 ^ orbitRunU x₀ 0 * orbitRunQ x₀ 0 : ℕ) : ℝ) / Real.log 2 := by
    have hq0 := (valleyState_spec hx₀_pos hx₀_odd 0).2.2.2.2.2.2.1
    have hm : (2 : ℝ) ^ orbitRunU x₀ 0 ≤ ((2 ^ orbitRunU x₀ 0 * orbitRunQ x₀ 0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ hq0
    have hl := Real.log_le_log (by positivity) hm; rw [Real.log_pow] at hl
    exact (le_div_iff₀ hlog2_pos).mpr hl
  set A0_bd : ℝ := 11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12
  have hA0_bd_pos : 0 < A0_bd := by
    have : 0 ≤ Real.log ((L + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L + 2))
    dsimp only [A0_bd]; positivity
  have hL_le : (L : ℝ) ≤ 13 * A0_bd * gammaBi ^ (2 * M) := by
    have ht1 : (L : ℝ) ≤ (valleyTime x₀ (k + 1) : ℝ) := by exact_mod_cast hk_hi.le
    have htel : (valleyTime x₀ (k + 1) : ℝ) ≤
        (orbitRunU x₀ 0 : ℝ) + ∑ j ∈ Finset.range (k + 1), ((orbitRunR x₀ j + orbitRunU x₀ (j + 1) : ℕ) : ℝ) := by
      have ht := valleyTime_telescope_eq x₀ (k + 1)
      have : valleyTime x₀ (k + 1) ≤ orbitRunU x₀ 0 +
          ∑ j ∈ Finset.range (k + 1), (orbitRunR x₀ j + orbitRunU x₀ (j + 1)) := by omega
      exact_mod_cast this
    have hmono_s : (∑ j ∈ Finset.range (k + 1), ((orbitRunR x₀ j + orbitRunU x₀ (j + 1) : ℕ) : ℝ)) ≤
        ∑ j ∈ Finset.range (2 * M), ((orbitRunR x₀ j + orbitRunU x₀ (j + 1) : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM_ge) (fun _ _ _ => by positivity)
    have hgp1 : (1 : ℝ) ≤ gammaBi ^ (2 * M) := one_le_pow₀ (by linarith)
    nlinarith [ht1, htel, hmono_s, hchain, hu0_le, hA0_le, hgp1, hA0_bd_pos]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlg := Real.log_le_log hL_pos hL_le
  rw [Real.log_mul (by positivity) (pow_ne_zero _ (by linarith)), Real.log_pow] at hlg
  have h2M_r : ((2 * M : ℕ) : ℝ) ≤ (altRunCount L (shortcutParityWord x₀) : ℝ) + 2 := by
    exact_mod_cast (by omega : 2 * M ≤ altRunCount L (shortcutParityWord x₀) + 2)
  have hlog_div : (Real.log (L : ℝ) - Real.log (13 * A0_bd)) / Real.log gammaBi ≤ ((2 * M : ℕ) : ℝ) := by
    rw [div_le_iff₀ hlog_g]; linarith
  -- Actually the factor in the theorem is (2 / log gammaBi)! Since 2M ≤ k + 2 ≤ R/2 + 2:
  have h2M_half : ((2 * M : ℕ) : ℝ) ≤ (altRunCount L (shortcutParityWord x₀) : ℝ) / 2 + 2 := by
    have : 2 * (2 * M) ≤ altRunCount L (shortcutParityWord x₀) + 4 := by omega
    have hr : (2 : ℝ) * ((2 * M : ℕ) : ℝ) ≤ (altRunCount L (shortcutParityWord x₀) : ℝ) + 4 := by
      exact_mod_cast this
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left (hlog_div.trans h2M_half) (by norm_num : (0 : ℝ) ≤ 2)
  rw [show 2 * ((Real.log (L : ℝ) - Real.log (13 * A0_bd)) / Real.log gammaBi) =
      (2 / Real.log gammaBi) * (Real.log (L : ℝ) - Real.log (13 * A0_bd)) by ring] at hmul2
  linarith

private lemma log_wu_overhead_le_delta_log {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      Real.log (13 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) + 2 * Real.log gammaBi ≤
        δ * Real.log (L : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_g_nn : 0 ≤ Real.log gammaBi := Real.log_nonneg (by linarith [gammaBi_lt_gammaBL_lt_log2_3.1])
  have hlog_g_le1 : Real.log gammaBi ≤ 1 := by
    have : gammaBi ≤ 2 := by
      have := gammaBi_lt_gammaBL_lt_log2_3.2.1.trans gammaBi_lt_gammaBL_lt_log2_3.2.2.1
      linarith [log2_3_tight_bounds_bi.2]
    exact (Real.log_le_log (by linarith [gammaBi_lt_gammaBL_lt_log2_3.1]) this).trans
      (by linarith [Real.log_two_lt_d9])
  set T : ℝ := max 4 ((60 / δ) ^ 2)
  set L₀ : ℕ := max 4 (Nat.ceil (Real.exp T))
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL_ge : Real.exp T ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp T) ≤ L))
  have ht_ge : T ≤ Real.log (L : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hL_ge; rwa [Real.log_exp] at this
  set t := Real.log (L : ℝ)
  have ht4 : 4 ≤ t := (le_max_left _ _).trans ht_ge
  have harg_le : 13 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12) ≤ 800 * t := by
    have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 4 ≤ L)
    have hlogL2 : Real.log ((L + 2 : ℕ) : ℝ) ≤ 2 * t := by
      have := Real.log_le_log (by positivity) (by push_cast; nlinarith : ((L + 2 : ℕ) : ℝ) ≤ (L : ℝ) ^ 2)
      rwa [Real.log_pow] at this
    have := Real.log_two_gt_d9
    have : Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2 ≤ 4 * t := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    nlinarith
  have hlog_bd : Real.log (13 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) ≤ 58 * Real.sqrt t := by
    have hp : 0 < 13 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12) := by
      have : 0 ≤ Real.log ((L + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L + 2))
      positivity
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    have h2 : Real.log (13 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) =
        2 * Real.log (Real.sqrt (13 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12))) := by
      have hp' : 0 ≤ 13 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12) := hp.le
      have hsq : Real.sqrt (13 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) ^ 2 =
          13 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12) := Real.sq_sqrt hp'
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
      congr 1; push_cast at hsq ⊢; exact hsq.symm
    have h3 : Real.sqrt (13 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) ≤ 29 * Real.sqrt t := by
      rw [show 29 * Real.sqrt t = Real.sqrt (841 * t) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 841 = 29 by
          rw [show (841 : ℝ) = 29 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hst_ge1 : 1 ≤ Real.sqrt t := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have h60 : 60 / δ ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    exact (le_max_right _ _).trans ht_ge
  have hmul : 60 * Real.sqrt t ≤ δ * t := by
    have := mul_le_mul_of_nonneg_right h60 (Real.sqrt_nonneg t)
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
    rw [hsq] at this
    have := (div_le_iff₀' hδ).mp (show 60 / δ ≤ Real.sqrt t from h60)
    nlinarith [Real.sqrt_nonneg t, hsq]
  linarith

/-- **Elimination Corollary 1 (`0` Axioms):** Every strict-ballot `3x + 1` word inside Wu's
record floor with `R(w) ≤ c * log L` (`c < 2 / log gammaBi`) is eliminated for all `L ≥ L₀`. -/
theorem unconditional_log_alt_run_elimination_below_2_over_log_gammaBi
    (C₉ : ℝ) (hC9 : 0 < C₉) (c : ℝ) (hc : c < 2 / Real.log gammaBi) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      IsStrictBallotWord L (shortcutParityWord x₀) →
      ¬ ((altRunCount L (shortcutParityWord x₀) : ℝ) ≤ c * Real.log (L : ℝ)) := by
  have hlog_g : 0 < Real.log gammaBi := Real.log_pos (by linarith [gammaBi_lt_gammaBL_lt_log2_3.1])
  set δ : ℝ := (2 / Real.log gammaBi - c) * Real.log gammaBi / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨L_wu, _, hwu_bd⟩ := unconditional_wu_floor_alt_run_lower_bound C₉ hC9
  obtain ⟨L_ov, _, hov_bd⟩ := log_wu_overhead_le_delta_log hδ
  refine ⟨max L_wu L_ov, by omega, fun L hL x₀ hwu hbal hle => ?_⟩
  have h1 := hwu_bd L (le_trans (le_max_left _ _) hL) x₀ hwu hbal
  have h2 := hov_bd L (le_trans (le_max_right _ _) hL)
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog_g.le)
  have h4 : (2 / Real.log gammaBi) * (δ * Real.log (L : ℝ)) =
      (2 / Real.log gammaBi - c) * Real.log (L : ℝ) / 2 := by
    dsimp only [δ]; field_simp [hlog_g.ne']; ring
  have h5 : (2 / Real.log gammaBi) * (2 * Real.log gammaBi) = 4 := by
    field_simp [hlog_g.ne']; norm_num
  have hpos_logL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hstrict : 0 < (2 / Real.log gammaBi - c) * Real.log (L : ℝ) :=
    mul_pos (sub_pos.mpr hc) hpos_logL
  rw [mul_sub] at h1
  rw [mul_add, h5] at h3
  rw [sub_mul] at h4 hstrict
  linarith [h1, h3, h4, hle, hstrict]

/-- **Elimination Corollary 2 (`0` Axioms):** Eliminates `R(w) ≤ c₀ * log L / (log log L)^2`
for every `c₀ > 0` without `SchlickeweiSAdicSubspaceProp`. -/
theorem unconditional_sublog_alt_run_elimination_c0
    (C₉ : ℝ) (hC9 : 0 < C₉) (c₀ : ℝ) (hc0 : 0 < c₀) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      IsStrictBallotWord L (shortcutParityWord x₀) →
      ¬ ((altRunCount L (shortcutParityWord x₀) : ℝ) ≤
          c₀ * Real.log (L : ℝ) / (Real.log (Real.log (L : ℝ))) ^ 2) := by
  obtain ⟨L_log, hL_log, hlog_el⟩ :=
    unconditional_log_alt_run_elimination_below_2_over_log_gammaBi C₉ hC9 1 (by
      have hlg_lt : Real.log gammaBi < 1 := by
        have : gammaBi ≤ 2 := by
          have := gammaBi_lt_gammaBL_lt_log2_3.2.1.trans gammaBi_lt_gammaBL_lt_log2_3.2.2.1
          linarith [log2_3_tight_bounds_bi.2]
        exact lt_of_le_of_lt (Real.log_le_log (by linarith [gammaBi_lt_gammaBL_lt_log2_3.1]) this)
          (by linarith [Real.log_two_lt_d9])
      have hlg_pos : 0 < Real.log gammaBi := Real.log_pos (by linarith [gammaBi_lt_gammaBL_lt_log2_3.1])
      rw [lt_div_iff₀ hlg_pos]; linarith)
  set L₀ : ℕ := max L_log (Nat.ceil (Real.exp (Real.exp (Real.sqrt c₀ + 1))))
  refine ⟨L₀, by omega, fun L hL x₀ hwu hbal hle => ?_⟩
  have hL_ge : Real.exp (Real.exp (Real.sqrt c₀ + 1)) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ L))
  have hll : Real.sqrt c₀ + 1 ≤ Real.log (Real.log (L : ℝ)) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hL_ge; rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hc0_le : c₀ ≤ (Real.log (Real.log (L : ℝ))) ^ 2 := by
    have : Real.sqrt c₀ ≤ Real.log (Real.log (L : ℝ)) := by linarith
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
    rwa [Real.sq_sqrt hc0.le] at this
  have hlog_pos : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hfrac : c₀ * Real.log (L : ℝ) / (Real.log (Real.log (L : ℝ))) ^ 2 ≤ 1 * Real.log (L : ℝ) := by
    rw [div_le_iff₀ (by nlinarith [Real.sqrt_nonneg c₀])]; nlinarith
  exact hlog_el L (le_trans (le_max_left _ _) hL) x₀ hwu hbal (hle.trans hfrac)

/-- **Elimination Corollary 3 (`0` Axioms):** Eliminates every bounded alternating block count
`R(w) ≤ K` (`∀ K : ℕ`) inside Wu's record floor. -/
theorem unconditional_bounded_alt_run_elimination
    (C₉ : ℝ) (hC9 : 0 < C₉) (K : ℕ) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      IsStrictBallotWord L (shortcutParityWord x₀) →
      ¬ (altRunCount L (shortcutParityWord x₀) ≤ K) := by
  obtain ⟨L_log, _, hlog_el⟩ :=
    unconditional_log_alt_run_elimination_below_2_over_log_gammaBi C₉ hC9 1 (by
      have hlg_lt : Real.log gammaBi < 1 := by
        have : gammaBi ≤ 2 := by
          have := gammaBi_lt_gammaBL_lt_log2_3.2.1.trans gammaBi_lt_gammaBL_lt_log2_3.2.2.1
          linarith [log2_3_tight_bounds_bi.2]
        exact lt_of_le_of_lt (Real.log_le_log (by linarith [gammaBi_lt_gammaBL_lt_log2_3.1]) this)
          (by linarith [Real.log_two_lt_d9])
      have hlg_pos : 0 < Real.log gammaBi := Real.log_pos (by linarith [gammaBi_lt_gammaBL_lt_log2_3.1])
      rw [lt_div_iff₀ hlg_pos]; linarith)
  set L₀ : ℕ := max L_log (Nat.ceil (Real.exp (K : ℝ)))
  refine ⟨L₀, by omega, fun L hL x₀ hwu hbal hle => ?_⟩
  have hK_le : (K : ℝ) ≤ 1 * Real.log (L : ℝ) := by
    have h1 : Real.exp (K : ℝ) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ L))
    have := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at this; linarith
  exact hlog_el L (le_trans (le_max_left _ _) hL) x₀ hwu hbal
    ((by exact_mod_cast hle : (altRunCount L (shortcutParityWord x₀) : ℝ) ≤ (K : ℝ)).trans hK_le)

/-- `Foil 1a` (`3x - 1@1`) stays permanently at alternating block count `R(1^L) = 1`. -/
theorem foil1a_all_ones_altRunCount_eq_one {L : ℕ} (hL : 1 ≤ L) :
    altRunCount L (fun _ => true) = 1 := by
  unfold altRunCount; rw [ite_eq_right (by omega : L ≠ 0)]; simp

/-! ## 3. Principal `#622` Bundle (`0` Axioms, Honest Non-Closure) -/

/-- **Principal `#622` Bundle (`0` Axioms, `Side A` / `Side B`):**
Unconditional `0`-axiom block-count subclass upgrade of `#598` inside `#596`'s Wu record floor
(`R ≤ K`, `R ≤ c₀ log L / (log log L)^2`, `R ≤ c log L` for `c < 2 / log gammaBi`), paired with
the `∀ r ≥ 1` `3`-adic LTE backward cap, `Side B` pairwise two-log steady-state adversary floor,
`Foil 1a` / `Foil 3` witnesses, and explicit `collatz_conjecture_closed = false`. -/
theorem unconditional_blockcount_wu_floor_and_sublog_598_upgrade_core :
    (∀ r : ℕ, 2 ≤ r → 2 ∣ r → padicValNat 3 (2 ^ r - 1) = 1 + padicValNat 3 r) ∧
    ((3 / 2 : ℝ) < gammaBi ∧ gammaBi < gammaBL ∧ gammaBL < Real.log 3 / Real.log 2 ∧
      2 / Real.log (Real.log 3 / Real.log 2) < 2 / Real.log gammaBi) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      (∀ c : ℝ, c < 2 / Real.log gammaBi → ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        IsStrictBallotWord L (shortcutParityWord x₀) →
        ¬ ((altRunCount L (shortcutParityWord x₀) : ℝ) ≤ c * Real.log (L : ℝ))) ∧
      (∀ c₀ : ℝ, 0 < c₀ → ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        IsStrictBallotWord L (shortcutParityWord x₀) →
        ¬ ((altRunCount L (shortcutParityWord x₀) : ℝ) ≤
            c₀ * Real.log (L : ℝ) / (Real.log (Real.log (L : ℝ))) ^ 2)) ∧
      (∀ K : ℕ, ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        IsStrictBallotWord L (shortcutParityWord x₀) →
        ¬ (altRunCount L (shortcutParityWord x₀) ≤ K))) ∧
    (let α : ℝ := Real.log 3 / Real.log 2
     let η_ss : ℝ := 16 / 1000000000
     let γ_ss : ℝ := α - (α - 1) * η_ss
     (3 / 2 : ℝ) < γ_ss ∧ γ_ss < α ∧
     ∀ A₀ : ℝ, 0 < A₀ → ∀ j : ℕ,
       let A_j : ℝ := γ_ss ^ j * A₀
       let A_n : ℝ := γ_ss ^ (j + 1) * A₀
       let u_j : ℝ := (1 - η_ss) * A_j
       let u_n : ℝ := (1 - η_ss) * A_n
       let H₂ : ℝ := η_ss * A_j
       let H₃ : ℝ := (η_ss / α) * A_n
       u_n ≤ (CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase.C_BL : ℝ) * H₂ *
         (Real.log (max (u_j / H₂) 4)) ^ 2 ∧
       u_j ≤ H₃ + (CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase.C_BL3 : ℝ) * H₃ *
         (Real.log (max (u_n / H₃) 4)) ^ 2) ∧
    (∀ L : ℕ, 1 ≤ L → altRunCount L (fun _ => true) = 1) ∧
    (∃ u r u' q q' : ℕ,
      1 ≤ u ∧ 1 ≤ r ∧ Odd q ∧ Odd q' ∧ Odd r ∧ 9 ∣ q' ∧
      2 ^ (r + u') * q' = 3 ^ u * q + 9 * (2 ^ r - 1)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  obtain ⟨C₉, hC9, _⟩ := wu_horizon_aperiodic_strict_ballot_collatz_reduction
  have ⟨h1, h2, h3, _, h5⟩ := gammaBi_lt_gammaBL_lt_log2_3
  exact ⟨fun _ hr he => three_adic_lte_two_pow_sub_one_even hr he,
    ⟨h1, h2, h3, h5⟩,
    ⟨C₉, hC9,
      unconditional_log_alt_run_elimination_below_2_over_log_gammaBi C₉ hC9,
      unconditional_sublog_alt_run_elimination_c0 C₉ hC9,
      unconditional_bounded_alt_run_elimination C₉ hC9⟩,
    side_b_pairwise_two_log_steady_state_adversary_floor,
    fun _ hL => foil1a_all_ones_altRunCount_eq_one hL,
    foil3_c9_breaks_three_adic_lte_witness,
    ⟨false, rfl⟩⟩

end

end CollatzAnalytic.UnconditionalBlockCountWuFloorCore

/- APAF Bioinformatics | UnconditionalBlockCountWuFloorCore.lean | Approved | 2026-12-23 -/
