/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CarryActiveDensityBallotBridge
import CollatzAnalytic.PuncturedShellLagariasUnificationCore
import CollatzAnalytic.LinearHorizonSubShellExtinctionCore

/-!
# Sign-Asymmetric Transcendental Carry-Active Floor (`#567`)

Upgrades `#560`'s `1 / 3` carry-active density floor (which `#563` proved was tied with `3x - 1`) to
the sign-asymmetric transcendental floor `1 - log 2 / log 3 ≈ 0.3690702 > 4 / 11 > 1 / 3`:

1. **Strict-Ballot Witness Floor (Finite-Horizon `IsBallotCongruenceWitness`):**
   Every finite-horizon strict-ballot congruence witness `x₀ ≥ 2` obeys `evenCard ≤ carryActiveCard`
   and `3 ^ L < 2 ^ (L + 1) * 3 ^ carryActiveCard`, without assuming an infinite forward minimum.
2. **Forward-Minimum & Periodic-Cycle Transcendental Floor (`0` Wu/Padé Premises):**
   Every `3x + 1` forward minimum `x₀ ≥ 2` satisfies
   `(1 - Real.log 2 / Real.log 3) * L - Real.log 2 / Real.log 3 < carryActiveCard` for all `L`,
   and every periodic forward minimum (`S ≥ 1`) satisfies `3 ^ S < 2 ^ S * 3 ^ carryActiveCard`,
   `4 * S < 11 * carryActiveCard`, and `(1 - Real.log 2 / Real.log 3) * S < carryActiveCard`.
3. **Strict `3x - 1` Foil Separation (`x₀ = 5` & `x₀ = 17`):**
   Both positive `3x - 1` cycles (`x₀ = 5` at density `1 / 3` for `k ≥ 6`, `L = 3 * k`; and
   `x₀ = 17` at density `4 / 11` for `k ≥ 11`, `L = 11 * k`) violate
   `3 ^ L < 2 ^ (L + 1) * 3 ^ carryActiveMinus x₀ L`.
4. **Weakened Wall-1 Extinction Reduction:**
   Dropping at some `L` to `2 ^ (L + 1) * 3 ^ carryActiveCard x₀ L ≤ 3 ^ L` for every `x₀ ≥ X₀`
   closes divergent orbits (`Tier 3C`), nontrivial cycles (`Tier 3A`), and convergence to `1`.
-/

namespace CollatzAnalytic.TranscendentalCarryActiveFloorCore

open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CarryFuelDissipationCore
open CollatzAnalytic.UnifiedBallotConeCollatzReductionCore
open CollatzAnalytic.CarryActiveDensityBallotBridge
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.PuncturedShellLagariasUnificationCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore

/-! ## 1. Parity Partition & Strict-Ballot Trajectory Positivity -/

/-- Along any horizon `L`, even steps plus odd steps (`onesTotal`) equals `L`. -/
theorem even_card_add_onesTotal_eq (x₀ L : ℕ) :
    ((Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0)).card +
      onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) = L := by
  induction L with
  | zero => simp [onesTotal]
  | succ L ih =>
    rw [onesTotal_succ, Finset.range_add_one, Finset.filter_insert]
    by_cases hev : iterShortcut L x₀ % 2 = 0
    · have hwb : (iterShortcut L x₀ % 2 == 1) = false := by simp [hev]
      have hnm : L ∉ (Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0) := by simp
      rw [hwb]
      simp only [hev, Bool.false_eq_true, ↓reduceIte, add_zero,
        Finset.card_insert_of_notMem hnm]
      omega
    · have hodd : iterShortcut L x₀ % 2 = 1 := by omega
      have hwb : (iterShortcut L x₀ % 2 == 1) = true := by simp [hodd]
      rw [hwb]
      simp only [hev, ↓reduceIte]
      omega

/-- Every finite-horizon strict-ballot orbit (`1 ≤ x₀`) stays strictly above `x₀` across `1 ≤ t ≤ L`. -/
theorem strict_ballot_iterShortcut_gt {L x₀ : ℕ} (hx₀ : 1 ≤ x₀)
    (hstrict : IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1))) :
    ∀ t : ℕ, 1 ≤ t → t ≤ L → x₀ < iterShortcut t x₀ := by
  intro t ht1 htL
  let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
  have h2t : 2 ^ t < 3 ^ onesTotal t w := hstrict t ht1 htL
  have htel : 2 ^ t * iterShortcut t x₀ = 3 ^ onesTotal t w * x₀ + wordC t w :=
    collatz_block_eq_wordC t w (fun k => iterShortcut k x₀)
      fun k _ => by simpa [w, iterShortcut_succ_right] using isCollatzStep_shortcutStep (iterShortcut k x₀)
  have hmul : 2 ^ t * x₀ < 2 ^ t * iterShortcut t x₀ := by
    have h1 : 2 ^ t * x₀ < 3 ^ onesTotal t w * x₀ := Nat.mul_lt_mul_of_pos_right h2t hx₀
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Any nontrivial strict-ballot witness (`1 ≤ L`, `1 ≤ x₀`) starts at an odd integer. -/
theorem strict_ballot_x0_odd {L x₀ : ℕ} (hL : 1 ≤ L) (hx₀ : 1 ≤ x₀)
    (hstrict : IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1))) :
    x₀ % 2 = 1 := by
  by_contra hne
  have hev : x₀ % 2 = 0 := by omega
  have hgt := strict_ballot_iterShortcut_gt hx₀ hstrict 1 le_rfl hL
  have hstep : iterShortcut 1 x₀ = x₀ / 2 := by
    simp [iterShortcut, shortcutStep, hev]
  omega

/-! ## 2. Power-of-Two Dichotomy Along Finite-Horizon Strict-Ballot Orbits -/

private lemma two_pow_even_step_eq {y : ℕ} (heven : y % 2 = 0)
    (hno : ∀ k : ℕ, y ≠ 2 ^ k) : ∀ k : ℕ, y / 2 ≠ 2 ^ k := by
  intro k heq
  apply hno (k + 1)
  rw [pow_succ']
  omega

/-- Along any strict-ballot trajectory `2 ≤ x₀`, bit-length plus even-step count stays bounded by
`Nat.log 2 x₀ + carryActiveCard`, shifting by at most `+1` only after entering powers of `2`. -/
theorem strict_ballot_bitLength_even_carryActive_dichotomy {L x₀ : ℕ} (hL : 1 ≤ L) (hx₀ : 2 ≤ x₀)
    (hstrict : IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1))) :
    ∀ s : ℕ, s ≤ L →
      ((∀ k : ℕ, iterShortcut s x₀ ≠ 2 ^ k) ∧
        Nat.log 2 (iterShortcut s x₀) +
            ((Finset.range s).filter (fun t => iterShortcut t x₀ % 2 = 0)).card ≤
          Nat.log 2 x₀ +
            ((Finset.range s).filter (fun t => IsCarryActive (iterShortcut t x₀))).card) ∨
      ((∃ k : ℕ, iterShortcut s x₀ = 2 ^ k) ∧
        Nat.log 2 (iterShortcut s x₀) +
            ((Finset.range s).filter (fun t => iterShortcut t x₀ % 2 = 0)).card ≤
          Nat.log 2 x₀ +
            ((Finset.range s).filter (fun t => IsCarryActive (iterShortcut t x₀))).card + 1) := by
  intro s hsL
  induction s with
  | zero =>
    left
    have hodd : x₀ % 2 = 1 := strict_ballot_x0_odd hL (by omega) hstrict
    refine ⟨fun k heq => ?_, by simp [iterShortcut]⟩
    dsimp [iterShortcut] at heq
    cases k with
    | zero => omega
    | succ k' =>
      rw [pow_succ'] at heq
      omega
  | succ s ih =>
    have hs_lt : s ≤ L := Nat.le_of_succ_le hsL
    have ih_s := ih hs_lt
    set y := iterShortcut s x₀
    set y' := iterShortcut (s + 1) x₀
    have hy_gt : x₀ ≤ y := by
      rcases Nat.eq_zero_or_pos s with rfl | hspos
      · simp [y, iterShortcut]
      · exact (strict_ballot_iterShortcut_gt (by omega) hstrict s hspos hs_lt).le
    have hy2 : 2 ≤ y := by omega
    have hy'_gt : x₀ < y' := strict_ballot_iterShortcut_gt (by omega) hstrict (s + 1) (by omega) hsL
    have hy'2 : 2 ≤ y' := by omega
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    rcases ih_s with ⟨hno, hle⟩ | ⟨⟨k, hyk⟩, hle⟩
    · by_cases heven : y % 2 = 0
      · have hnot_act : ¬ IsCarryActive y := fun h => by have := h.1; omega
        have hstep_div : y' = y / 2 := by
          change iterShortcut (s + 1) x₀ = y / 2
          rw [iterShortcut_succ_right]
          unfold shortcutStep
          simp [y, heven]
        have hlog : Nat.log 2 y' + 1 = Nat.log 2 y := by
          rw [hstep_div]
          exact nat_log2_div_two_add_one hy2
        have hno' : ∀ m : ℕ, y' ≠ 2 ^ m := by
          rw [hstep_div]
          exact two_pow_even_step_eq heven hno
        have hnm_ev : s ∉ (Finset.range s).filter (fun t => iterShortcut t x₀ % 2 = 0) := by simp
        left
        refine ⟨hno', ?_⟩
        simp only [y, heven, hnot_act, ↓reduceIte, Finset.card_insert_of_notMem hnm_ev]
        omega
      · have hodd : y % 2 = 1 := by omega
        by_cases hact : IsCarryActive y
        · have hstep_le : Nat.log 2 y' ≤ Nat.log 2 y + 1 := by
            change Nat.log 2 (iterShortcut (s + 1) x₀) ≤ Nat.log 2 y + 1
            rw [iterShortcut_succ_right]
            exact shortcutStep_bitLength_le_succ hy2
          have hnm_act : s ∉ (Finset.range s).filter (fun t => IsCarryActive (iterShortcut t x₀)) := by simp
          by_cases hpow : ∃ m : ℕ, y' = 2 ^ m
          · right
            refine ⟨hpow, ?_⟩
            simp only [y, heven, hact, ↓reduceIte, Finset.card_insert_of_notMem hnm_act]
            omega
          · left
            refine ⟨by push Not at hpow; exact hpow, ?_⟩
            simp only [y, heven, hact, ↓reduceIte, Finset.card_insert_of_notMem hnm_act]
            omega
        · have hfib : (y &&& (y / 2)) = 0 := by
            by_contra hne
            exact hact ⟨hodd, hne⟩
          have hlt_pow : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by decide) y
          have hy'_le : y' ≤ 2 ^ (Nat.log 2 y + 1) := by
            change iterShortcut (s + 1) x₀ ≤ 2 ^ (Nat.log 2 y + 1)
            rw [iterShortcut_succ_right]
            exact fibbinary_odd_shortcutStep_le_two_pow hlt_pow hodd hfib
          rcases eq_or_lt_of_le hy'_le with heq_pow | hlt_strict
          · right
            have hlog_eq : Nat.log 2 y' = Nat.log 2 y + 1 := by
              rw [heq_pow]
              exact Nat.log_pow (by decide) _
            refine ⟨⟨Nat.log 2 y + 1, heq_pow⟩, ?_⟩
            simp only [y, heven, hact, ↓reduceIte]
            omega
          · have hy'_ne : y' ≠ 0 := by omega
            have hlog_le : Nat.log 2 y' ≤ Nat.log 2 y := by
              have := Nat.log_lt_of_lt_pow hy'_ne hlt_strict
              omega
            by_cases hpow : ∃ m : ℕ, y' = 2 ^ m
            · right
              refine ⟨hpow, ?_⟩
              simp only [y, heven, hact, ↓reduceIte]
              omega
            · left
              refine ⟨by push Not at hpow; exact hpow, ?_⟩
              simp only [y, heven, hact, ↓reduceIte]
              omega
    · have hk2 : 2 ≤ k := by
        by_contra hlt2
        have hk1 : k ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
        · omega
        · have hy2' : y = 2 := by simpa using hyk
          have heven : y % 2 = 0 := by omega
          have hy'1 : y' = 1 := by
            change iterShortcut (s + 1) x₀ = 1
            rw [iterShortcut_succ_right, show iterShortcut s x₀ = 2 from hy2']
            rfl
          omega
      have heven : y % 2 = 0 := by
        have hk1 : 1 ≤ k := by omega
        have h2dvd : 2 ∣ y := by
          rw [hyk]
          exact dvd_pow_self 2 (by omega)
        exact Nat.dvd_iff_mod_eq_zero.mp h2dvd
      have hnot_act : ¬ IsCarryActive y := fun h => by have := h.1; omega
      have hstep_div : y' = y / 2 := by
        change iterShortcut (s + 1) x₀ = y / 2
        rw [iterShortcut_succ_right]
        unfold shortcutStep
        simp [y, heven]
      have hy'_pow : y' = 2 ^ (k - 1) := by
        rw [hstep_div, hyk]
        have hk_sub : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk_sub, pow_succ']
        simp
      have hlog : Nat.log 2 y' + 1 = Nat.log 2 y := by
        rw [hstep_div]
        exact nat_log2_div_two_add_one hy2
      have hnm_ev : s ∉ (Finset.range s).filter (fun t => iterShortcut t x₀ % 2 = 0) := by simp
      right
      refine ⟨⟨k - 1, hy'_pow⟩, ?_⟩
      simp only [y, heven, hnot_act, ↓reduceIte, Finset.card_insert_of_notMem hnm_ev]
      omega

/-! ## 3. Exponential Carry-Active Floor for Strict-Ballot Witnesses & Forward Minima -/

/-- Zero-premise exponential carry-active floor for every strict-ballot congruence witness `x₀ ≥ 2`:
`evenCard ≤ carryActiveCard` and `3 ^ L < 2 ^ (L + 1) * 3 ^ carryActiveCard`. -/
theorem isBallotCongruenceWitness_exponential_carryActive_floor (L x₀ : ℕ) (hx₀ : 2 ≤ x₀)
    (hwit : IsBallotCongruenceWitness L x₀) :
    ((Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0)).card ≤
        ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card ∧
      3 ^ L <
        2 ^ (L + 1) * 3 ^ ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card := by
  set ev := ((Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0)).card
  set act := ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [ev, act]
  · have hstrict : IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1)) :=
      (isBallotCongruenceWitness_iff_isStrictBallotWord L x₀).mp hwit
    set w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
    set m := onesTotal L w
    set yL := iterShortcut L x₀
    have hgt : x₀ < yL := strict_ballot_iterShortcut_gt (by omega) hstrict L hL le_rfl
    have hodd : x₀ % 2 = 1 := strict_ballot_x0_odd hL (by omega) hstrict
    have hw0 : w 0 = true := by simp [w, iterShortcut, hodd]
    have hC1 : 1 ≤ wordC L w := wordC_ge_one_of_w_zero hw0 L hL
    have htel : 2 ^ L * yL = 3 ^ m * x₀ + wordC L w :=
      collatz_block_eq_wordC L w (fun k => iterShortcut k x₀)
        fun k _ => by simpa [w, iterShortcut_succ_right] using isCollatzStep_shortcutStep (iterShortcut k x₀)
    have hpart : ev + m = L := even_card_add_onesTotal_eq x₀ L
    have hx0_lo : 2 ^ Nat.log 2 x₀ ≤ x₀ := Nat.pow_log_le_self 2 (by omega)
    have h3m_lt_tel : 3 ^ m * 2 ^ Nat.log 2 x₀ < 2 ^ L * yL := by
      have h1 : 3 ^ m * 2 ^ Nat.log 2 x₀ ≤ 3 ^ m * x₀ := Nat.mul_le_mul_left _ hx0_lo
      omega
    have hdich := strict_ballot_bitLength_even_carryActive_dichotomy hL hx₀ hstrict L le_rfl
    dsimp only [yL, ev, act] at hdich ⊢
    have hev_le_act : ev ≤ act := by
      rcases hdich with ⟨_, hle⟩ | ⟨⟨k, hyk⟩, hle⟩
      · have hlog_le : Nat.log 2 x₀ ≤ Nat.log 2 (iterShortcut L x₀) := Nat.log_mono_right hgt.le
        change Nat.log 2 (iterShortcut L x₀) + ev ≤ Nat.log 2 x₀ + act at hle
        omega
      · have hlog_lt : Nat.log 2 x₀ < k := by
          have hgt_pow : x₀ < 2 ^ k := by
            change x₀ < iterShortcut L x₀ at hgt
            rwa [hyk] at hgt
          have hk_lt : 2 ^ Nat.log 2 x₀ < 2 ^ k := lt_of_le_of_lt hx0_lo hgt_pow
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hk_lt
        have hy_log : Nat.log 2 (iterShortcut L x₀) = k := by
          rw [hyk]
          exact Nat.log_pow (by decide) k
        change Nat.log 2 (iterShortcut L x₀) + ev ≤ Nat.log 2 x₀ + act + 1 at hle
        omega
    have h3m_lt_2 : 3 ^ m < 2 ^ (L + (act - ev) + 1) := by
      rcases hdich with ⟨_, hle⟩ | ⟨⟨k, hyk⟩, hle⟩
      · have hyL_hi : iterShortcut L x₀ < 2 ^ (Nat.log 2 (iterShortcut L x₀) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (iterShortcut L x₀)
        have hmul_lt : 3 ^ m * 2 ^ Nat.log 2 x₀ < 2 ^ (L + Nat.log 2 (iterShortcut L x₀) + 1) := by
          calc
            3 ^ m * 2 ^ Nat.log 2 x₀ < 2 ^ L * yL := h3m_lt_tel
            _ < 2 ^ L * 2 ^ (Nat.log 2 (iterShortcut L x₀) + 1) :=
                Nat.mul_lt_mul_of_pos_left hyL_hi (by positivity)
            _ = 2 ^ (L + Nat.log 2 (iterShortcut L x₀) + 1) := by
                rw [← pow_add, add_assoc]
        change Nat.log 2 (iterShortcut L x₀) + ev ≤ Nat.log 2 x₀ + act at hle
        have hexp_le : L + Nat.log 2 (iterShortcut L x₀) + 1 ≤ Nat.log 2 x₀ + (L + (act - ev) + 1) := by
          omega
        have hpow_le :
            2 ^ (L + Nat.log 2 (iterShortcut L x₀) + 1) ≤
              2 ^ (Nat.log 2 x₀ + (L + (act - ev) + 1)) :=
          Nat.pow_le_pow_right (by decide) hexp_le
        have hfin : 3 ^ m * 2 ^ Nat.log 2 x₀ < 2 ^ (L + (act - ev) + 1) * 2 ^ Nat.log 2 x₀ := by
          have h1 := lt_of_lt_of_le hmul_lt hpow_le
          rwa [pow_add, mul_comm (2 ^ Nat.log 2 x₀) _] at h1
        exact Nat.lt_of_mul_lt_mul_right hfin
      · have hy_log : Nat.log 2 (iterShortcut L x₀) = k := by
          rw [hyk]
          exact Nat.log_pow (by decide) k
        have hmul_lt : 3 ^ m * 2 ^ Nat.log 2 x₀ < 2 ^ (L + k) := by
          calc
            3 ^ m * 2 ^ Nat.log 2 x₀ < 2 ^ L * yL := h3m_lt_tel
            _ = 2 ^ (L + k) := by
                change 2 ^ L * iterShortcut L x₀ = 2 ^ (L + k)
                rw [hyk, ← pow_add]
        change Nat.log 2 (iterShortcut L x₀) + ev ≤ Nat.log 2 x₀ + act + 1 at hle
        have hexp_le : L + k ≤ Nat.log 2 x₀ + (L + (act - ev) + 1) := by omega
        have hpow_le : 2 ^ (L + k) ≤ 2 ^ (Nat.log 2 x₀ + (L + (act - ev) + 1)) :=
          Nat.pow_le_pow_right (by decide) hexp_le
        have hfin : 3 ^ m * 2 ^ Nat.log 2 x₀ < 2 ^ (L + (act - ev) + 1) * 2 ^ Nat.log 2 x₀ := by
          have h1 := lt_of_lt_of_le hmul_lt hpow_le
          rwa [pow_add, mul_comm (2 ^ Nat.log 2 x₀) _] at h1
        exact Nat.lt_of_mul_lt_mul_right hfin
    refine ⟨hev_le_act, ?_⟩
    have h2_le_3 : 2 ^ (act - ev) ≤ 3 ^ (act - ev) := Nat.pow_le_pow_left (by decide) _
    have hstep1 : 3 ^ m < 2 ^ (L + 1) * 3 ^ (act - ev) := by
      calc
        3 ^ m < 2 ^ (L + (act - ev) + 1) := h3m_lt_2
        _ = 2 ^ (L + 1) * 2 ^ (act - ev) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (L + 1) * 3 ^ (act - ev) := Nat.mul_le_mul_left _ h2_le_3
    have hstep2 : 3 ^ ev * 3 ^ m < 3 ^ ev * (2 ^ (L + 1) * 3 ^ (act - ev)) :=
      Nat.mul_lt_mul_of_pos_left hstep1 (by positivity)
    have hL_eq : ev + m = L := hpart
    have hact_eq : ev + (act - ev) = act := by omega
    calc
      3 ^ L = 3 ^ (ev + m) := by rw [hL_eq]
      _ = 3 ^ ev * 3 ^ m := pow_add 3 ev m
      _ < 3 ^ ev * (2 ^ (L + 1) * 3 ^ (act - ev)) := hstep2
      _ = 2 ^ (L + 1) * (3 ^ ev * 3 ^ (act - ev)) := by ring
      _ = 2 ^ (L + 1) * 3 ^ act := by rw [← pow_add, hact_eq]

/-- Every `3x + 1` forward minimum `x₀ ≥ 2` obeys the transcendental carry-active density floor
`(1 - log 2 / log 3) * L - log 2 / log 3 < carryActiveCard x₀ L` at every horizon `L : ℕ`. -/
theorem forward_min_exponential_and_real_carryActive_floor {x₀ : ℕ} (hx₀ : 2 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀) (L : ℕ) :
    3 ^ L < 2 ^ (L + 1) * 3 ^ ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card ∧
      (1 - Real.log 2 / Real.log 3) * (L : ℝ) - Real.log 2 / Real.log 3 <
        (((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card : ℝ) := by
  set ev := ((Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0)).card
  set act := ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card
  have hexp : 3 ^ L < 2 ^ (L + 1) * 3 ^ act := by
    let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
    set m := onesTotal L w
    have hpart : ev + m = L := even_card_add_onesTotal_eq x₀ L
    have hev_le : ev ≤ act := forward_min_even_card_le_carryActive_card hx₀ hmin L
    have hbit := forward_min_bitLength_even_carryActive_bound hx₀ hmin L
    have htel : 2 ^ L * iterShortcut L x₀ = 3 ^ m * x₀ + wordC L w :=
      collatz_block_eq_wordC L w (fun k => iterShortcut k x₀)
        fun k _ => by simpa [w, iterShortcut_succ_right] using isCollatzStep_shortcutStep (iterShortcut k x₀)
    have hx0_lo : 2 ^ Nat.log 2 x₀ ≤ x₀ := Nat.pow_log_le_self 2 (by omega)
    have hyL_hi : iterShortcut L x₀ < 2 ^ (Nat.log 2 (iterShortcut L x₀) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (iterShortcut L x₀)
    have hmul_lt : 3 ^ m * 2 ^ Nat.log 2 x₀ < 2 ^ (L + Nat.log 2 (iterShortcut L x₀) + 1) := by
      calc
        3 ^ m * 2 ^ Nat.log 2 x₀ ≤ 3 ^ m * x₀ := Nat.mul_le_mul_left _ hx0_lo
        _ ≤ 3 ^ m * x₀ + wordC L w := Nat.le_add_right _ _
        _ = 2 ^ L * iterShortcut L x₀ := htel.symm
        _ < 2 ^ L * 2 ^ (Nat.log 2 (iterShortcut L x₀) + 1) :=
            Nat.mul_lt_mul_of_pos_left hyL_hi (by positivity)
        _ = 2 ^ (L + Nat.log 2 (iterShortcut L x₀) + 1) := by rw [← pow_add, add_assoc]
    have hexp_le :
        L + Nat.log 2 (iterShortcut L x₀) + 1 ≤ Nat.log 2 x₀ + (L + (act - ev) + 1) := by
      change Nat.log 2 (iterShortcut L x₀) + ev ≤ Nat.log 2 x₀ + act at hbit
      omega
    have hpow_le :
        2 ^ (L + Nat.log 2 (iterShortcut L x₀) + 1) ≤
          2 ^ (Nat.log 2 x₀ + (L + (act - ev) + 1)) :=
      Nat.pow_le_pow_right (by decide) hexp_le
    have h3m_lt_2 : 3 ^ m < 2 ^ (L + (act - ev) + 1) := by
      have hfin : 3 ^ m * 2 ^ Nat.log 2 x₀ < 2 ^ (L + (act - ev) + 1) * 2 ^ Nat.log 2 x₀ := by
        have h1 := lt_of_lt_of_le hmul_lt hpow_le
        rwa [pow_add, mul_comm (2 ^ Nat.log 2 x₀) _] at h1
      exact Nat.lt_of_mul_lt_mul_right hfin
    have h2_le_3 : 2 ^ (act - ev) ≤ 3 ^ (act - ev) := Nat.pow_le_pow_left (by decide) _
    have hstep1 : 3 ^ m < 2 ^ (L + 1) * 3 ^ (act - ev) := by
      calc
        3 ^ m < 2 ^ (L + (act - ev) + 1) := h3m_lt_2
        _ = 2 ^ (L + 1) * 2 ^ (act - ev) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (L + 1) * 3 ^ (act - ev) := Nat.mul_le_mul_left _ h2_le_3
    have hstep2 : 3 ^ ev * 3 ^ m < 3 ^ ev * (2 ^ (L + 1) * 3 ^ (act - ev)) :=
      Nat.mul_lt_mul_of_pos_left hstep1 (by positivity)
    have hact_eq : ev + (act - ev) = act := by omega
    calc
      3 ^ L = 3 ^ (ev + m) := by rw [hpart]
      _ = 3 ^ ev * 3 ^ m := pow_add 3 ev m
      _ < 3 ^ ev * (2 ^ (L + 1) * 3 ^ (act - ev)) := hstep2
      _ = 2 ^ (L + 1) * (3 ^ ev * 3 ^ (act - ev)) := by ring
      _ = 2 ^ (L + 1) * 3 ^ act := by rw [← pow_add, hact_eq]
  refine ⟨hexp, ?_⟩
  have hreal : (3 : ℝ) ^ L < (2 : ℝ) ^ (L + 1) * (3 : ℝ) ^ act := by exact_mod_cast hexp
  have hlog := Real.log_lt_log (by positivity) hreal
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul_lt : (L : ℝ) * Real.log 3 < (((L : ℝ) + 1) * (Real.log 2 / Real.log 3) + (act : ℝ)) * Real.log 3 := by
    have hrew : (((L : ℝ) + 1) * (Real.log 2 / Real.log 3) + (act : ℝ)) * Real.log 3 =
        ((L + 1 : ℕ) : ℝ) * Real.log 2 + (act : ℝ) * Real.log 3 := by
      push_cast
      field_simp [hl3.ne']
    linarith
  have hdiv : (L : ℝ) < ((L : ℝ) + 1) * (Real.log 2 / Real.log 3) + (act : ℝ) :=
    lt_of_mul_lt_mul_right hmul_lt hl3.le
  linarith

/-! ## 4. Periodic Cycle Sharpening (`4 * S < 11 * act`) & `3x - 1` Foil Separation -/

/-- Along any periodic forward minimum `iterShortcut S x_min = x_min` (`S ≥ 1, x_min ≥ 2`),
`3 ^ S < 2 ^ S * 3 ^ act`, `4 * S < 11 * act`, and `(1 - log 2 / log 3) * S < act`. -/
theorem periodic_cycle_sharp_carryActive_floor {S x_min : ℕ} (hS : 1 ≤ S) (hx : 2 ≤ x_min)
    (hcyc : iterShortcut S x_min = x_min) (hmin : ∀ t : ℕ, x_min ≤ iterShortcut t x_min) :
    3 ^ S < 2 ^ S * 3 ^ ((Finset.range S).filter (fun t => IsCarryActive (iterShortcut t x_min))).card ∧
      4 * S < 11 * ((Finset.range S).filter (fun t => IsCarryActive (iterShortcut t x_min))).card ∧
      (1 - Real.log 2 / Real.log 3) * (S : ℝ) <
        (((Finset.range S).filter (fun t => IsCarryActive (iterShortcut t x_min))).card : ℝ) := by
  set ev := ((Finset.range S).filter (fun t => iterShortcut t x_min % 2 = 0)).card
  set act := ((Finset.range S).filter (fun t => IsCarryActive (iterShortcut t x_min))).card
  let w : ℕ → Bool := fun k => (iterShortcut k x_min % 2 == 1)
  set m := onesTotal S w
  have hx_odd : x_min % 2 = 1 := forward_min_is_odd hx hmin
  have hw0 : w 0 = true := by simp [w, iterShortcut, hx_odd]
  have hC1 : 1 ≤ wordC S w := wordC_ge_one_of_w_zero hw0 S hS
  have htel : 2 ^ S * x_min = 3 ^ m * x_min + wordC S w := by
    have h1 := collatz_block_eq_wordC S w (fun k => iterShortcut k x_min)
      fun k _ => by simpa [w, iterShortcut_succ_right] using isCollatzStep_shortcutStep (iterShortcut k x_min)
    rwa [hcyc] at h1
  have h3m_lt : 3 ^ m < 2 ^ S := by
    have hmul : 3 ^ m * x_min < 2 ^ S * x_min := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hev_le : ev ≤ act := forward_min_even_card_le_carryActive_card hx hmin S
  have hpart : ev + m = S := even_card_add_onesTotal_eq x_min S
  have hexp : 3 ^ S < 2 ^ S * 3 ^ act := by
    calc
      3 ^ S = 3 ^ (m + ev) := by rw [Nat.add_comm, hpart]
      _ = 3 ^ m * 3 ^ ev := pow_add 3 m ev
      _ < 2 ^ S * 3 ^ ev := Nat.mul_lt_mul_of_pos_right h3m_lt (by positivity)
      _ ≤ 2 ^ S * 3 ^ act := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hev_le)
  have h411 : 4 * S < 11 * act := by
    by_contra hnot
    have hle : 11 * act ≤ 4 * S := by omega
    have h11_pow : (3 ^ S) ^ 11 < (2 ^ S * 3 ^ act) ^ 11 := Nat.pow_lt_pow_left hexp (by decide)
    have hlhs : (3 ^ S) ^ 11 = (3 ^ 11) ^ S := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hbase : 2 ^ 11 * 3 ^ 4 < 3 ^ 11 := by decide
    have hS_pow : (2 ^ 11 * 3 ^ 4) ^ S < (3 ^ 11) ^ S := Nat.pow_lt_pow_left hbase (by omega)
    have hrhs : (2 ^ S * 3 ^ act) ^ 11 ≤ (2 ^ 11 * 3 ^ 4) ^ S := by
      calc
        (2 ^ S * 3 ^ act) ^ 11 = 2 ^ (11 * S) * 3 ^ (11 * act) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm S 11, mul_comm act 11]
        _ ≤ 2 ^ (11 * S) * 3 ^ (4 * S) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)
        _ = (2 ^ 11 * 3 ^ 4) ^ S := by rw [mul_pow, ← pow_mul, ← pow_mul]
    omega
  refine ⟨hexp, h411, ?_⟩
  have hreal : (3 : ℝ) ^ S < (2 : ℝ) ^ S * (3 : ℝ) ^ act := by exact_mod_cast hexp
  have hlog := Real.log_lt_log (by positivity) hreal
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul_lt : (S : ℝ) * Real.log 3 < ((S : ℝ) * (Real.log 2 / Real.log 3) + (act : ℝ)) * Real.log 3 := by
    have hrew : ((S : ℝ) * (Real.log 2 / Real.log 3) + (act : ℝ)) * Real.log 3 =
        (S : ℝ) * Real.log 2 + (act : ℝ) * Real.log 3 := by
      field_simp [hl3.ne']
    linarith
  have hdiv : (S : ℝ) < (S : ℝ) * (Real.log 2 / Real.log 3) + (act : ℝ) :=
    lt_of_mul_lt_mul_right hmul_lt hl3.le
  linarith

private lemma two_mul_twentyfour_pow_lt_twentyseven_pow :
    ∀ k : ℕ, 6 ≤ k → 2 * 24 ^ k < 27 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc
      2 * 24 ^ (k + 1) = (2 * 24 ^ k) * 24 := by rw [pow_succ]; ring
      _ < 27 ^ k * 24 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ < 27 ^ k * 27 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
      _ = 27 ^ (k + 1) := (pow_succ 27 k).symm

private lemma filter_range_shift_card {P : ℕ → Prop} [DecidablePred P] (a b : ℕ) :
    ((Finset.range (a + b)).filter P).card =
      ((Finset.range a).filter P).card +
        ((Finset.range b).filter (fun t => P (a + t))).card := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Finset.range_add_one, Finset.filter_insert,
      Finset.range_add_one, Finset.filter_insert]
    by_cases h : P (a + b)
    · have hnm1 : a + b ∉ (Finset.range (a + b)).filter P := by simp
      have hnm2 : b ∉ (Finset.range b).filter (fun t => P (a + t)) := by simp
      simp only [h, ↓reduceIte, Finset.card_insert_of_notMem hnm1,
        Finset.card_insert_of_notMem hnm2, ih]
      omega
    · simp only [h, ↓reduceIte, ih]

private lemma carryActive_card_eleven_mul_seventeen (k : ℕ) :
    ((Finset.range (11 * k)).filter (fun t => IsCarryActive (iterMinusShortcut t 17))).card = 4 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, filter_range_shift_card, ih]
    have hperiod :
        ((Finset.range 11).filter (fun t => IsCarryActive (iterMinusShortcut (11 * k + t) 17))).card = 4 := by
      have hcongr :
          ((Finset.range 11).filter (fun t => IsCarryActive (iterMinusShortcut (11 * k + t) 17))) =
            (Finset.range 11).filter (fun t => IsCarryActive (iterMinusShortcut t 17)) := by
        ext t
        simp [iterMinusShortcut_add, iterMinusShortcut_eleven_seventeen]
      rw [hcongr]
      decide
    omega

private lemma two_mul_base_pow_lt_three11_pow :
    ∀ k : ℕ, 11 ≤ k → 2 * (2 ^ 11 * 3 ^ 4) ^ k < (3 ^ 11) ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h1516 : 2 ^ 11 * 3 ^ 4 * 16 < 3 ^ 11 * 15 := by decide
    have hpow1516 : 2 * 15 ^ 11 < 16 ^ 11 := by decide
    have hmul1 : (2 ^ 11 * 3 ^ 4) ^ 11 * 16 ^ 11 < (3 ^ 11) ^ 11 * 15 ^ 11 := by
      have h := Nat.pow_lt_pow_left h1516 (by decide : 11 ≠ 0)
      rwa [mul_pow, mul_pow] at h
    have hmul2 : (2 * (2 ^ 11 * 3 ^ 4) ^ 11) * 15 ^ 11 < (2 ^ 11 * 3 ^ 4) ^ 11 * 16 ^ 11 := by
      have h := Nat.mul_lt_mul_of_pos_left hpow1516 (by positivity : 0 < (2 ^ 11 * 3 ^ 4) ^ 11)
      linarith
    have hmul3 : (2 * (2 ^ 11 * 3 ^ 4) ^ 11) * 15 ^ 11 < (3 ^ 11) ^ 11 * 15 ^ 11 :=
      lt_trans hmul2 hmul1
    exact Nat.lt_of_mul_lt_mul_right hmul3
  | succ k hk ih =>
    have hstep : 2 ^ 11 * 3 ^ 4 < 3 ^ 11 := by decide
    calc
      2 * (2 ^ 11 * 3 ^ 4) ^ (k + 1)
          = (2 * (2 ^ 11 * 3 ^ 4) ^ k) * (2 ^ 11 * 3 ^ 4) := by rw [pow_succ]; ring
      _ < (3 ^ 11) ^ k * (2 ^ 11 * 3 ^ 4) := Nat.mul_lt_mul_of_pos_right ih (by positivity)
      _ < (3 ^ 11) ^ k * 3 ^ 11 := Nat.mul_lt_mul_of_pos_left hstep (by positivity)
      _ = (3 ^ 11) ^ (k + 1) := (pow_succ (3 ^ 11) k).symm

/-- Both nontrivial positive `3x - 1` cycles (`x₀ = 5` and `x₀ = 17`) violate the transcendental
exponential carry-active floor (`2 ^ (L + 1) * 3 ^ act < 3 ^ L`). -/
theorem foil_minus_five_and_seventeen_violate_exponential_carryActive_floor :
    (∀ k : ℕ, 6 ≤ k →
      2 ^ (3 * k + 1) *
          3 ^ ((Finset.range (3 * k)).filter (fun t => IsCarryActive (iterMinusShortcut t 5))).card <
        3 ^ (3 * k)) ∧
    ((∀ k : ℕ,
        ((Finset.range (11 * k)).filter (fun t => IsCarryActive (iterMinusShortcut t 17))).card = 4 * k) ∧
      (∀ k : ℕ, 11 ≤ k →
        2 ^ (11 * k + 1) *
            3 ^ ((Finset.range (11 * k)).filter (fun t => IsCarryActive (iterMinusShortcut t 17))).card <
          3 ^ (11 * k))) := by
  refine ⟨fun k hk => ?_, carryActive_card_eleven_mul_seventeen, fun k hk => ?_⟩
  · rw [carryActive_card_three_mul_five k]
    have hlt := two_mul_twentyfour_pow_lt_twentyseven_pow k hk
    have h24 : 2 ^ (3 * k + 1) * 3 ^ k = 2 * 24 ^ k := by
      calc
        2 ^ (3 * k + 1) * 3 ^ k = 2 * ((2 ^ 3) ^ k * 3 ^ k) := by
          rw [pow_succ', ← pow_mul, mul_assoc]
        _ = 2 * (2 ^ 3 * 3) ^ k := by rw [← mul_pow]
        _ = 2 * 24 ^ k := by norm_num
    have h27 : 3 ^ (3 * k) = 27 ^ k := by
      calc
        3 ^ (3 * k) = (3 ^ 3) ^ k := by rw [← pow_mul]
        _ = 27 ^ k := by norm_num
    rwa [h24, h27]
  · rw [carryActive_card_eleven_mul_seventeen k]
    have hlt := two_mul_base_pow_lt_three11_pow k hk
    have hpowL : 2 ^ (11 * k + 1) * 3 ^ (4 * k) = 2 * (2 ^ 11 * 3 ^ 4) ^ k := by
      calc
        2 ^ (11 * k + 1) * 3 ^ (4 * k) = 2 * ((2 ^ 11) ^ k * (3 ^ 4) ^ k) := by
          rw [pow_succ', ← pow_mul, ← pow_mul, mul_assoc]
        _ = 2 * (2 ^ 11 * 3 ^ 4) ^ k := by rw [← mul_pow]
    have hpowR : 3 ^ (11 * k) = (3 ^ 11) ^ k := by rw [pow_mul]
    rwa [hpowL, hpowR]

/-! ## 5. Weakened Carry-Active Drop Collatz Reduction & Principal Declaration `#567` -/

private theorem exponential_carryActive_drop_implies_finite_stopping_time_above {X₀ : ℕ}
    (hext : ∀ x₀ : ℕ, X₀ ≤ x₀ →
      ∃ L : ℕ,
        2 ^ (L + 1) * 3 ^ ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card ≤
          3 ^ L)
    {x₀ : ℕ} (hx : max 2 X₀ ≤ x₀) :
    ∃ t : ℕ, iterShortcut t x₀ < x₀ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨L, hL⟩ := hext x₀ (le_trans (le_max_right 2 X₀) hx)
  have hfloor := (forward_min_exponential_and_real_carryActive_floor (le_trans (le_max_left 2 X₀) hx) hnot L).1
  omega

/-- Weakens `#561`'s carry-active extinction hypothesis from `< 1 / 3` up to
`2 ^ (L + 1) * 3 ^ carryActiveCard x₀ L ≤ 3 ^ L` (`≤ 1 - log 2 / log 3`). -/
theorem exponential_carryActive_drop_collatz_reduction (X₀ : ℕ)
    (hext : ∀ x₀ : ℕ, X₀ ≤ x₀ →
      ∃ L : ℕ,
        2 ^ (L + 1) * 3 ^ ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card ≤
          3 ^ L) :
    (∀ n : ℕ, 1 ≤ n → ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop) ∧
    (∀ S x_min : ℕ, 1 ≤ S → max 2 X₀ ≤ x_min →
      iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) → False) ∧
    ((∀ x : ℕ, 2 ≤ x → x < X₀ → ∃ t : ℕ, iterShortcut t x < x) →
      ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, iterShortcut t n = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _hn hdiv
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hdiv (max 2 X₀))
    classical
    let P : ℕ → Prop := fun y => ∃ t : ℕ, N ≤ t ∧ iterShortcut t n = y
    have hne : ∃ y : ℕ, P y := ⟨iterShortcut N n, N, le_rfl, rfl⟩
    let x₀ := Nat.find hne
    obtain ⟨t₀, ht₀, hx₀_eq⟩ := Nat.find_spec hne
    have hx₀_ge : max 2 X₀ ≤ x₀ := by
      dsimp only [x₀]
      rw [← hx₀_eq]
      exact hN t₀ ht₀
    have hx₀_min : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀ := by
      intro t
      apply Nat.find_min' hne
      refine ⟨t₀ + t, by omega, ?_⟩
      dsimp only [x₀]
      rw [iterShortcut_add, hx₀_eq]
    obtain ⟨t₁, ht₁⟩ := exponential_carryActive_drop_implies_finite_stopping_time_above hext hx₀_ge
    exact absurd (hx₀_min t₁) (not_le_of_gt ht₁)
  · intro S x_min _hS hx _hcyc hmin
    obtain ⟨t, ht⟩ := exponential_carryActive_drop_implies_finite_stopping_time_above hext hx
    exact absurd (hmin t) (not_le_of_gt ht)
  · intro hbox n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le hn with rfl | hn_gt1
      · exact ⟨0, rfl⟩
      · have hdrop : ∃ t₁ : ℕ, iterShortcut t₁ n < n := by
          by_cases hlt : n < X₀
          · exact hbox n hn_gt1 hlt
          · exact exponential_carryActive_drop_implies_finite_stopping_time_above hext (by omega)
        obtain ⟨t₁, ht₁⟩ := hdrop
        have hm1 : 1 ≤ iterShortcut t₁ n := iterShortcut_pos hn t₁
        obtain ⟨t₂, ht₂⟩ := ih (iterShortcut t₁ n) ht₁ hm1
        refine ⟨t₁ + t₂, ?_⟩
        rw [iterShortcut_add, ht₂]

/-- **Principal Declaration `#567` (Sign-Asymmetric Transcendental Carry-Active Floor & Foil Separation):**
Zero-premise (`0` Wu/Padé/ABC assumptions) theorem breaking `#563`'s `1 / 3` parity tie with `3x - 1`:
1. Every finite-horizon strict-ballot congruence witness `x₀ ≥ 2` obeys `ev ≤ act` and
   `3 ^ L < 2 ^ (L + 1) * 3 ^ act`, and every infinite forward minimum `x₀ ≥ 2` obeys
   `(1 - Real.log 2 / Real.log 3) * L - Real.log 2 / Real.log 3 < act` for all `L`.
2. Every periodic forward minimum (`S ≥ 1`, `x_min ≥ 2`) obeys `3 ^ S < 2 ^ S * 3 ^ act`,
   `4 * S < 11 * act`, and `(1 - Real.log 2 / Real.log 3) * S < act`.
3. Both positive `3x - 1` cycles (`x₀ = 5` for `k ≥ 6`, `L = 3 * k`; and `x₀ = 17` at density `4 / 11`
   for `k ≥ 11`, `L = 11 * k`) violate `3 ^ L < 2 ^ (L + 1) * 3 ^ act`.
4. Weakening `#561` from `< 1 / 3` up to `2 ^ (L + 1) * 3 ^ act ≤ 3 ^ L` closes `Tier 3C`, `Tier 3A`,
   and full convergence to `1`. -/
theorem sign_asymmetric_transcendental_carryActive_floor_and_foil_cycle_separation :
    (∀ L x₀ : ℕ, 2 ≤ x₀ → IsBallotCongruenceWitness L x₀ →
      ((Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0)).card ≤
          ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card ∧
        3 ^ L <
          2 ^ (L + 1) *
            3 ^ ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card) ∧
    (∀ x₀ : ℕ, 2 ≤ x₀ → (∀ t : ℕ, x₀ ≤ iterShortcut t x₀) → ∀ L : ℕ,
      3 ^ L <
          2 ^ (L + 1) *
            3 ^ ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card ∧
        (1 - Real.log 2 / Real.log 3) * (L : ℝ) - Real.log 2 / Real.log 3 <
          (((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card : ℝ)) ∧
    (∀ S x_min : ℕ, 1 ≤ S → 2 ≤ x_min →
      iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        3 ^ S <
            2 ^ S *
              3 ^ ((Finset.range S).filter (fun t => IsCarryActive (iterShortcut t x_min))).card ∧
          4 * S <
            11 * ((Finset.range S).filter (fun t => IsCarryActive (iterShortcut t x_min))).card ∧
          (1 - Real.log 2 / Real.log 3) * (S : ℝ) <
            (((Finset.range S).filter (fun t => IsCarryActive (iterShortcut t x_min))).card : ℝ)) ∧
    ((∀ k : ℕ, 6 ≤ k →
        2 ^ (3 * k + 1) *
            3 ^ ((Finset.range (3 * k)).filter (fun t => IsCarryActive (iterMinusShortcut t 5))).card <
          3 ^ (3 * k)) ∧
      ((∀ k : ℕ,
          ((Finset.range (11 * k)).filter (fun t => IsCarryActive (iterMinusShortcut t 17))).card = 4 * k) ∧
        (∀ k : ℕ, 11 ≤ k →
          2 ^ (11 * k + 1) *
              3 ^ ((Finset.range (11 * k)).filter (fun t => IsCarryActive (iterMinusShortcut t 17))).card <
            3 ^ (11 * k)))) ∧
    (∀ X₀ : ℕ,
      (∀ x₀ : ℕ, X₀ ≤ x₀ →
        ∃ L : ℕ,
          2 ^ (L + 1) *
              3 ^ ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card ≤
            3 ^ L) →
      (∀ n : ℕ, 1 ≤ n → ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop) ∧
      (∀ S x_min : ℕ, 1 ≤ S → max 2 X₀ ≤ x_min →
        iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) → False) ∧
      ((∀ x : ℕ, 2 ≤ x → x < X₀ → ∃ t : ℕ, iterShortcut t x < x) →
        ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, iterShortcut t n = 1)) :=
  ⟨isBallotCongruenceWitness_exponential_carryActive_floor,
   fun _x₀ hx₀ hmin L => forward_min_exponential_and_real_carryActive_floor hx₀ hmin L,
   fun _S _x_min hS hx hcyc hmin => periodic_cycle_sharp_carryActive_floor hS hx hcyc hmin,
   foil_minus_five_and_seventeen_violate_exponential_carryActive_floor,
   exponential_carryActive_drop_collatz_reduction⟩

end CollatzAnalytic.TranscendentalCarryActiveFloorCore

-- APAF Bioinformatics | TranscendentalCarryActiveFloorCore.lean | Approved | 2026-12-18
