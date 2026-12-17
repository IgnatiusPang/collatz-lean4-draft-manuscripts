/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DiophantineBallotExitDropAndPolylogTotalStoppingCore

/-!
# Glide Peak-Excursion Pinch & Global Polynomial Orbit Cap (`#575`)

Establishes an unconditional (`0`-premise) two-sided quantitative bound on intermediate shortcut
orbit peak excursions during coefficient stopping glides, together with the global polynomial
maximum-excursion reduction of Wall 1 (`#562`):

1. **All-Time Glide Carry-Sandwich Envelope vs. `3x - 1` Carry-Free Envelope:**
   At any coefficient stopping time `HasCoeffStoppingTimeAt t₀ x₀` (`m = onesTotal t₀ w`),
   every intermediate step `t ≤ t₀` obeys `3 * 2 ^ m * iterShortcut t x₀ ≤ 3 ^ m * (3 * x₀ + m)`,
   whereas `3x - 1` (`1 ≤ x₀`, `HasMinusCoeffStoppingTimeAt t₀ x₀`) obeys the carry-free envelope
   `2 ^ m * iterMinusShortcut t x₀ ≤ 3 ^ m * x₀`.
2. **Super-Linear Stopping-Glide Peak Lower Pinch (`2 - log 2 / log 3 ≈ 1.36907 > 4 / 3`):**
   Across all `u ≥ 2`, choosing `t₀ = Nat.log 2 (3 ^ u) + 1` and the `singleZeroRunWord u (t₀ - u)`
   witness `x₀ ∈ [2 ^ t₀, 2 ^ (t₀ + 1))` yields simultaneous true and coefficient stopping time
   (`HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀`) with intermediate peak satisfying
   `(1 / 4 : ℝ) * (x₀ : ℝ) ^ (2 - Real.log 2 / Real.log 3) < (iterShortcut u x₀ : ℝ)`.
3. **Convergent `53 / 84` (`2 ^ 84 < 3 ^ 53 < 2 ^ 85`) Power-Saving Single-Glide Peak Cap:**
   For every shell `B ≥ 5` and non-witness `x₀ ∈ [2 ^ B, 2 ^ (B + 1))`, the stopping glide up to
   some `t₀ ≤ 21 * B` satisfies `iterShortcut t x₀ < 2 * x₀ ^ 9` for all `t ≤ t₀`. Global
   exceptions `glidePeakLinearExceptions N ⊆ [2, N)` obey `O(N ^ (19 / 20))` and natural density `0`.
4. **Global `O(n ^ 9)` Maximum-Excursion Upgrade of Wall 1 (`#562`):**
   Under `LinearHorizonBallotDisjoint (fun B => 21 * B) B₀` and finite stopping checks below
   `2 ^ max B₀ 5`, every positive integer orbit satisfies `iterShortcut t n ≤ C_peak * n ^ 9`
   for all `t : ℕ`.
-/

namespace CollatzAnalytic.GlidePeakExcursionPinchAndPolynomialOrbitCapCore

open scoped BigOperators Classical
open Filter Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.CarryActiveDensityBallotBridge
open CollatzAnalytic.GarnerTerrasStoppingTimeCore
open CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore
open CollatzAnalytic.RationalGhostTopologicalDensityCore
open CollatzAnalytic.DiophantineBallotExitDropAndPolylogTotalStoppingCore

/-! ## 1. All-Time Glide Carry-Sandwich Envelope vs. `3x - 1` Carry-Free Envelope -/

private lemma glide_onesTotal_le (L : ℕ) (w : ℕ → Bool) : onesTotal L w ≤ L := by
  induction L with
  | zero => simp [onesTotal]
  | succ L ih => rw [onesTotal_succ]; split_ifs <;> omega

private lemma glide_onesTotal_mono {a b : ℕ} (hab : a ≤ b) (w : ℕ → Bool) :
    onesTotal a w ≤ onesTotal b w := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [onesTotal_succ]; split_ifs <;> omega

private lemma three_pow_mul_two_pow_le_of_le {s t m : ℕ} (hst : s ≤ t) (hsm : s ≤ m) :
    3 ^ s * 2 ^ m ≤ 3 ^ m * 2 ^ t := by
  have hpow23 : 2 ^ (m - s) ≤ 3 ^ (m - s) := Nat.pow_le_pow_left (by decide) (m - s)
  have hpos2t : 1 ≤ 2 ^ (t - s) := Nat.one_le_pow (t - s) 2 (by decide)
  have hcore : 2 ^ (m - s) ≤ 3 ^ (m - s) * 2 ^ (t - s) := by
    calc
      2 ^ (m - s) = 2 ^ (m - s) * 1 := (mul_one _).symm
      _ ≤ 3 ^ (m - s) * 2 ^ (t - s) := Nat.mul_le_mul hpow23 hpos2t
  have hmul := Nat.mul_le_mul_left (3 ^ s * 2 ^ s) hcore
  have hlhs : 3 ^ s * 2 ^ s * 2 ^ (m - s) = 3 ^ s * 2 ^ m := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hsm]
  have hrhs : 3 ^ s * 2 ^ s * (3 ^ (m - s) * 2 ^ (t - s)) = 3 ^ m * 2 ^ t := by
    calc
      3 ^ s * 2 ^ s * (3 ^ (m - s) * 2 ^ (t - s))
          = (3 ^ s * 3 ^ (m - s)) * (2 ^ s * 2 ^ (t - s)) := by ring
      _ = 3 ^ (s + (m - s)) * 2 ^ (s + (t - s)) := by rw [pow_add, pow_add]
      _ = 3 ^ m * 2 ^ t := by rw [Nat.add_sub_cancel' hsm, Nat.add_sub_cancel' hst]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- All-time glide carry-sandwich envelope for `3x + 1`: at any coefficient stopping time
`HasCoeffStoppingTimeAt t₀ x₀` (`m = onesTotal t₀ w`), every intermediate step `t ≤ t₀` obeys
`3 * 2 ^ m * iterShortcut t x₀ ≤ 3 ^ m * (3 * x₀ + m)`. -/
theorem coeffStoppingTime_all_time_carry_envelope {t₀ x₀ t : ℕ}
    (hcoeff : HasCoeffStoppingTimeAt t₀ x₀) (ht : t ≤ t₀) :
    let m := onesTotal t₀ (fun k => (iterShortcut k x₀ % 2 == 1))
    3 * 2 ^ m * iterShortcut t x₀ ≤ 3 ^ m * (3 * x₀ + m) := by
  intro m
  let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
  have hm_le_t0 : m ≤ t₀ := glide_onesTotal_le t₀ w
  rcases eq_or_lt_of_le ht with ht_eq | ht_lt
  · subst ht_eq
    have hexit : 3 * 2 ^ t * iterShortcut t x₀ ≤ 3 * 3 ^ m * x₀ + m * 3 ^ m :=
      (coeffStoppingTime_discrepancy_carry_sandwich hcoeff).1
    have hpow2 : 2 ^ m ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hm_le_t0
    have hlhs : 3 * 2 ^ m * iterShortcut t x₀ ≤ 3 * 2 ^ t * iterShortcut t x₀ := by
      calc
        3 * 2 ^ m * iterShortcut t x₀ = 3 * iterShortcut t x₀ * 2 ^ m := by ring
        _ ≤ 3 * iterShortcut t x₀ * 2 ^ t := Nat.mul_le_mul_left _ hpow2
        _ = 3 * 2 ^ t * iterShortcut t x₀ := by ring
    have hrhs : 3 * 3 ^ m * x₀ + m * 3 ^ m = 3 ^ m * (3 * x₀ + m) := by ring
    exact hlhs.trans (hrhs ▸ hexit)
  · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hpow23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
      calc
        3 * 2 ^ m * iterShortcut 0 x₀ = 3 * x₀ * 2 ^ m := by simp [iterShortcut]; ring
        _ ≤ 3 * x₀ * 3 ^ m := Nat.mul_le_mul_left _ hpow23
        _ = 3 ^ m * (3 * x₀) := by ring
        _ ≤ 3 ^ m * (3 * x₀ + m) := Nat.mul_le_mul_left _ (by omega)
    · let s := onesTotal t w
      have hs_le_t : s ≤ t := glide_onesTotal_le t w
      have hs_le_m : s ≤ m := glide_onesTotal_mono (le_of_lt ht_lt) w
      have hstrict : IsStrictBallotWord t w := fun k hk1 hkt =>
        hcoeff.2.2 k hk1 (lt_of_le_of_lt hkt ht_lt)
      have h3C : 3 * wordC t w ≤ s * 3 ^ s := strictBallotWord_three_mul_wordC_le hstrict
      have hblk := iterShortcut_block_eq t x₀
      have hprefix : 3 * 2 ^ t * iterShortcut t x₀ ≤ 3 ^ s * (3 * x₀ + s) := by
        calc
          3 * 2 ^ t * iterShortcut t x₀ = 3 * (2 ^ t * iterShortcut t x₀) := by ring
          _ = 3 * (3 ^ s * x₀ + wordC t w) := by rw [hblk]
          _ = 3 * 3 ^ s * x₀ + 3 * wordC t w := by ring
          _ ≤ 3 * 3 ^ s * x₀ + s * 3 ^ s := Nat.add_le_add_left h3C _
          _ = 3 ^ s * (3 * x₀ + s) := by ring
      have hcross := three_pow_mul_two_pow_le_of_le hs_le_t hs_le_m
      have hmul2t : 2 ^ t * (3 * 2 ^ m * iterShortcut t x₀) ≤ 2 ^ t * (3 ^ m * (3 * x₀ + m)) := by
        calc
          2 ^ t * (3 * 2 ^ m * iterShortcut t x₀)
              = 2 ^ m * (3 * 2 ^ t * iterShortcut t x₀) := by ring
          _ ≤ 2 ^ m * (3 ^ s * (3 * x₀ + s)) := Nat.mul_le_mul_left _ hprefix
          _ = (3 ^ s * 2 ^ m) * (3 * x₀ + s) := by ring
          _ ≤ (3 ^ m * 2 ^ t) * (3 * x₀ + m) :=
                Nat.mul_le_mul hcross (Nat.add_le_add_left hs_le_m _)
          _ = 2 ^ t * (3 ^ m * (3 * x₀ + m)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul2t (Nat.pow_pos (by decide))

/-- All-time carry-free glide envelope for `3x - 1` (`1 ≤ x₀`, `t ≤ t₀`):
`2 ^ m * iterMinusShortcut t x₀ ≤ 3 ^ m * x₀`. -/
theorem minusCoeffStoppingTime_all_time_carry_free_envelope {t₀ x₀ t : ℕ}
    (hx : 1 ≤ x₀) (_hcoeff : HasMinusCoeffStoppingTimeAt t₀ x₀) (ht : t ≤ t₀) :
    let m := onesTotal t₀ (fun k => (iterMinusShortcut k x₀ % 2 == 1))
    2 ^ m * iterMinusShortcut t x₀ ≤ 3 ^ m * x₀ := by
  intro m
  let w : ℕ → Bool := fun k => (iterMinusShortcut k x₀ % 2 == 1)
  let s := onesTotal t w
  have hs_le_t : s ≤ t := glide_onesTotal_le t w
  have hs_le_m : s ≤ m := glide_onesTotal_mono ht w
  have hblk := foil_minus_carry_free_upper_bound hx t
  have hcross := three_pow_mul_two_pow_le_of_le hs_le_t hs_le_m
  have hmul2t : 2 ^ t * (2 ^ m * iterMinusShortcut t x₀) ≤ 2 ^ t * (3 ^ m * x₀) := by
    calc
      2 ^ t * (2 ^ m * iterMinusShortcut t x₀) = 2 ^ m * (2 ^ t * iterMinusShortcut t x₀) := by ring
      _ ≤ 2 ^ m * (3 ^ s * x₀) := Nat.mul_le_mul_left _ hblk
      _ = (3 ^ s * 2 ^ m) * x₀ := by ring
      _ ≤ (3 ^ m * 2 ^ t) * x₀ := Nat.mul_le_mul_right _ hcross
      _ = 2 ^ t * (3 ^ m * x₀) := by ring
  exact Nat.le_of_mul_le_mul_left hmul2t (Nat.pow_pos (by decide))

/-! ## 2. Unconditional Super-Linear Stopping-Glide Peak Lower Pinch (`2 - log 2 / log 3`) -/

private lemma singleZeroRun_wordC_prefix_eq (u r : ℕ) :
    wordC (u + r) (singleZeroRunWord u r) + 2 ^ u = 3 ^ u := by
  have hbal := wordC_add_two_pow_eq_three_pow_add_zeroWordC (u + r) (singleZeroRunWord u r)
  have heval := singleZeroRunWord_eval_and_strictBallot u r 0
  have hz : zeroWordC (u + r) (singleZeroRunWord u r) + 2 ^ u = 2 ^ (u + r) := by
    simpa using heval.2.1
  have ho : onesTotal (u + r) (singleZeroRunWord u r) = u := by
    simpa using heval.1
  rw [ho] at hbal
  omega

/-- Constructive unconditional super-linear stopping-glide peak lower pinch: for every `u ≥ 2`,
some `x₀ ∈ (3 ^ u, 4 * 3 ^ u)` realises simultaneous true and coefficient stopping time
`t₀ = Nat.log 2 (3 ^ u) + 1` while spiking at step `u < t₀` strictly above
`(1 / 4 : ℝ) * x₀ ^ (2 - Real.log 2 / Real.log 3)`. -/
theorem stopping_glide_superlinear_peak_lower_pinch {u : ℕ} (hu : 2 ≤ u) :
    let t₀ := Nat.log 2 (3 ^ u) + 1
    ∃ x₀ : ℕ, 3 ^ u < x₀ ∧ x₀ < 4 * 3 ^ u ∧
      HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
      u < t₀ ∧
      (1 / 4 : ℝ) * (x₀ : ℝ) ^ ((2 : ℝ) - Real.log 2 / Real.log 3) < (iterShortcut u x₀ : ℝ) := by
  intro t₀
  have h3_gt_2u : 2 ^ u < 3 ^ u := Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
  have hu_le_log : u ≤ Nat.log 2 (3 ^ u) := Nat.le_log_of_pow_le (by decide) h3_gt_2u.le
  have ht₀_gt_u : u < t₀ := by dsimp [t₀]; omega
  let r : ℕ := t₀ - u
  have hr1 : 1 ≤ r := by omega
  have hur : u + r = t₀ := by omega
  have h3u_ne0 : 3 ^ u ≠ 0 := (Nat.pow_pos (by decide : 0 < 3)).ne'
  have h2_log_le : 2 ^ Nat.log 2 (3 ^ u) ≤ 3 ^ u := Nat.pow_log_le_self 2 h3u_ne0
  have h2_log_lt : 2 ^ (t₀ - 1) < 3 ^ u := by
    have ht1_eq : t₀ - 1 = Nat.log 2 (3 ^ u) := Nat.add_sub_cancel _ 1
    rw [ht1_eq]
    rcases eq_or_lt_of_le h2_log_le with _heq | hlt
    · exfalso
      have hlog1 : 1 ≤ Nat.log 2 (3 ^ u) := by omega
      have h2ev : 2 ^ Nat.log 2 (3 ^ u) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      have h3odd : 3 ^ u % 2 = 1 := three_pow_mod_two u
      omega
    · exact hlt
  have h3_lt_2t0 : 3 ^ u < 2 ^ t₀ := by
    simpa [t₀] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 ^ u)
  let w := singleZeroRunWord u r
  obtain ⟨x₀, hx₀_mem, _⟩ :=
    shell_parity_word_exists_unique (2 ^ t₀) t₀ (fun i : Fin t₀ => w i.1)
  rcases hx₀_mem with ⟨hx₀_ico, hpar⟩
  rw [Finset.mem_Ico] at hx₀_ico
  have hx_lo : 2 ^ t₀ ≤ x₀ := hx₀_ico.1
  have hx_hi : x₀ < 2 ^ t₀ + 2 ^ t₀ := hx₀_ico.2
  have hx_gt_3u : 3 ^ u < x₀ := lt_of_lt_of_le h3_lt_2t0 hx_lo
  have hx_lt_4_3u : x₀ < 4 * 3 ^ u := by
    have h2t0_eq : 2 ^ t₀ = 2 * 2 ^ (t₀ - 1) := by
      have ht1 : 1 ≤ t₀ := by omega
      conv_lhs => rw [show t₀ = (t₀ - 1) + 1 by omega, pow_succ']
    omega
  have hm_exit : onesTotal t₀ (fun k => (iterShortcut k x₀ % 2 == 1)) = u := by
    have hcg : onesTotal t₀ (fun k => (iterShortcut k x₀ % 2 == 1)) = onesTotal t₀ w :=
      onesTotal_congr fun k hk => hpar ⟨k, hk⟩
    rw [hcg, ← hur]
    simpa using (singleZeroRunWord_eval_and_strictBallot u r 0).1
  have hcoeff : HasCoeffStoppingTimeAt t₀ x₀ := by
    refine ⟨by omega, ?_, fun t ht1 htt => ?_⟩
    · rw [hm_exit]; exact h3_lt_2t0
    · have hcg : onesTotal t (fun k => (iterShortcut k x₀ % 2 == 1)) = onesTotal t w :=
        onesTotal_congr fun k hk => hpar ⟨k, lt_trans hk htt⟩
      rw [hcg]
      by_cases htu : t ≤ u
      · have hones_u : onesTotal t w = t := by
          have hall : ∀ j < t, w j = singleZeroRunWord t r j := by
            intro j hj
            dsimp [w, singleZeroRunWord]
            have hj1 : j < u := by omega
            have hj2 : j < t := by omega
            simp [hj1, hj2]
          rw [onesTotal_congr hall]
          have hev_t : onesTotal t (singleZeroRunWord t r) = t := by
            have hz : ∀ n : ℕ, n ≤ t → onesTotal n (singleZeroRunWord t r) = n := by
              intro n hn
              induction n with
              | zero => simp [onesTotal]
              | succ n ih =>
                  have hwn : singleZeroRunWord t r n = true := by
                    simp [singleZeroRunWord]; omega
                  rw [onesTotal_succ, hwn]; simp [ih (by omega)]
            exact hz t le_rfl
          exact hev_t
        rw [hones_u]
        exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
      · have hgt : u < t := by omega
        have hr_sub : 1 ≤ t - u := by omega
        have hcon : ∀ j < t, w j = singleZeroRunWord u (t - u) j := by
          intro j hj
          dsimp [w, singleZeroRunWord]
          by_cases hju : j < u
          · simp [hju]
          · have h1 : ¬ (j < u ∨ u + r ≤ j) := by omega
            have h2 : ¬ (j < u ∨ u + (t - u) ≤ j) := by omega
            simp [h1, h2]
        rw [onesTotal_congr hcon]
        have hts : u + (t - u) + 0 = t := by omega
        have hon := (singleZeroRunWord_eval_and_strictBallot u (t - u) 0).1
        rw [hts] at hon
        rw [hon]
        have h2t_le : 2 ^ t ≤ 2 ^ (t₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_le_of_lt h2t_le h2_log_lt
  have hx1 : 1 ≤ x₀ := by
    have hpos3 : 1 ≤ 3 ^ u := Nat.one_le_pow u 3 (by decide)
    omega
  have hprem := (coeffStoppingTime_no_premature_drop hx1 hcoeff).1
  have hwc_eq : wordC t₀ (fun k => (iterShortcut k x₀ % 2 == 1)) = wordC t₀ w :=
    wordC_congr fun k hk => hpar ⟨k, hk⟩
  have hwc_lt_3u : wordC t₀ w < 3 ^ u := by
    have hsum := singleZeroRun_wordC_prefix_eq u r
    rw [hur] at hsum
    have hpos2u : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by decide)
    dsimp [w]
    omega
  have hwc_lt_x0 : wordC t₀ w < x₀ := lt_trans hwc_lt_3u hx_gt_3u
  have hdrop : iterShortcut t₀ x₀ < x₀ := by
    have hblk := iterShortcut_block_eq t₀ x₀
    rw [hm_exit, hwc_eq] at hblk
    have hmul : 2 ^ t₀ * iterShortcut t₀ x₀ < 2 ^ t₀ * x₀ := by
      calc
        2 ^ t₀ * iterShortcut t₀ x₀ = 3 ^ u * x₀ + wordC t₀ w := hblk
        _ < 3 ^ u * x₀ + x₀ := Nat.add_lt_add_left hwc_lt_x0 _
        _ = (3 ^ u + 1) * x₀ := by ring
        _ ≤ 2 ^ t₀ * x₀ := Nat.mul_le_mul_right x₀ (by omega : 3 ^ u + 1 ≤ 2 ^ t₀)
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hstop : HasStoppingTimeAt t₀ x₀ := ⟨by omega, hdrop, fun k hk1 hkt => (hprem k hk1 hkt).le⟩
  have hones_u : onesTotal u (fun k => (iterShortcut k x₀ % 2 == 1)) = u := by
    have hcg : ∀ j < u, (iterShortcut j x₀ % 2 == 1) = true := fun j hj => by
      have hp := hpar ⟨j, lt_trans hj ht₀_gt_u⟩
      have hwj : w j = true := by simp [w, singleZeroRunWord, hj]
      exact hp.trans hwj
    have hgen : ∀ n : ℕ, n ≤ u →
        onesTotal n (fun k => (iterShortcut k x₀ % 2 == 1)) = n := fun n hn => by
      induction n with
      | zero => simp [onesTotal]
      | succ n ih =>
          rw [onesTotal_succ, hcg n (by omega)]
          simp [ih (by omega)]
    exact hgen u le_rfl
  have hblk_u := iterShortcut_block_eq u x₀
  rw [hones_u] at hblk_u
  have h3x_le_2y : (3 : ℝ) ^ u * (x₀ : ℝ) ≤ (2 : ℝ) ^ u * (iterShortcut u x₀ : ℝ) := by
    have hnat : 3 ^ u * x₀ ≤ 2 ^ u * iterShortcut u x₀ := by omega
    exact_mod_cast hnat
  have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx1
  have h3u_pos : (0 : ℝ) < (3 : ℝ) ^ u := by positivity
  have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  have h2u_lt_rpow : (2 : ℝ) ^ u < (x₀ : ℝ) ^ (Real.log 2 / Real.log 3) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hexp_pos : 0 < Real.log 2 / Real.log 3 := div_pos hl2 hl3
    have h2u_eq : (2 : ℝ) ^ u = ((3 : ℝ) ^ u) ^ (Real.log 2 / Real.log 3) := by
      have h3_rpow : (3 : ℝ) ^ u = Real.exp ((u : ℝ) * Real.log 3) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      have h2_rpow : (2 : ℝ) ^ u = Real.exp ((u : ℝ) * Real.log 2) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      rw [h2_rpow, Real.rpow_def_of_pos h3u_pos, Real.log_pow]
      congr 1
      field_simp [hl3.ne']
    rw [h2u_eq]
    exact Real.rpow_lt_rpow h3u_pos.le (by exact_mod_cast hx_gt_3u) hexp_pos
  have h4_3u_r : (x₀ : ℝ) < 4 * (3 : ℝ) ^ u := by exact_mod_cast hx_lt_4_3u
  have hx2_lt : (1 / 4 : ℝ) * (x₀ : ℝ) ^ (2 : ℝ) < (2 : ℝ) ^ u * (iterShortcut u x₀ : ℝ) := by
    have hx_div4 : (1 / 4 : ℝ) * (x₀ : ℝ) < (3 : ℝ) ^ u := by linarith
    have hsq : (1 / 4 : ℝ) * (x₀ : ℝ) ^ (2 : ℝ) < (3 : ℝ) ^ u * (x₀ : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    exact lt_of_lt_of_le hsq h3x_le_2y
  have hrpow_pos : (0 : ℝ) < (x₀ : ℝ) ^ (Real.log 2 / Real.log 3) :=
    Real.rpow_pos_of_pos hx0_pos _
  have hdiv_lt : (1 / 4 : ℝ) * (x₀ : ℝ) ^ (2 : ℝ) / (x₀ : ℝ) ^ (Real.log 2 / Real.log 3) <
      (iterShortcut u x₀ : ℝ) := by
    have hmul_rhs :
        (2 : ℝ) ^ u * (iterShortcut u x₀ : ℝ) ≤
          (x₀ : ℝ) ^ (Real.log 2 / Real.log 3) * (iterShortcut u x₀ : ℝ) :=
      mul_le_mul_of_nonneg_right h2u_lt_rpow.le (Nat.cast_nonneg _)
    have hcomb := lt_of_lt_of_le hx2_lt hmul_rhs
    exact (div_lt_iff₀ hrpow_pos).mpr (by linarith)
  have hrpow_sub :
      (1 / 4 : ℝ) * (x₀ : ℝ) ^ ((2 : ℝ) - Real.log 2 / Real.log 3) =
        (1 / 4 : ℝ) * (x₀ : ℝ) ^ (2 : ℝ) / (x₀ : ℝ) ^ (Real.log 2 / Real.log 3) := by
    rw [Real.rpow_sub hx0_pos]
    ring
  have hfinal :
      (1 / 4 : ℝ) * (x₀ : ℝ) ^ ((2 : ℝ) - Real.log 2 / Real.log 3) < (iterShortcut u x₀ : ℝ) := by
    rw [hrpow_sub]
    exact hdiv_lt
  exact ⟨x₀, hx_gt_3u, hx_lt_4_3u, hstop, hcoeff, ht₀_gt_u, hfinal⟩

/-! ## 3. Convergent `53 / 84` Power-Saving Single-Glide Peak Cap & `O(N^(19/20))` Exceptions -/

private lemma convergent_53_84_three_pow_lt_two_pow {B m : ℕ} (hB1 : 1 ≤ B)
    (hlt : 3 ^ m < 2 ^ (21 * B)) :
    4 * m < 53 * B ∧ 3 ^ m < 2 ^ m * 2 ^ (8 * B) := by
  have h53_lo : 2 ^ 84 < 3 ^ 53 := by decide
  have h53_hi : 3 ^ 53 < 2 ^ 85 := by decide
  have hm_lt : 4 * m < 53 * B := by
    by_contra hnot
    have h53_le : 53 * B ≤ 4 * m := not_lt.mp hnot
    have hpow_le : (3 ^ 53) ^ B ≤ (3 ^ m) ^ 4 := by
      calc
        (3 ^ 53) ^ B = 3 ^ (53 * B) := (pow_mul 3 53 B).symm
        _ ≤ 3 ^ (4 * m) := Nat.pow_le_pow_right (by decide) h53_le
        _ = (3 ^ m) ^ 4 := by rw [← pow_mul, Nat.mul_comm m 4]
    have h2_84_lt : 2 ^ (84 * B) < (3 ^ 53) ^ B := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left h53_lo (by omega)
    have h3_4_lt : (3 ^ m) ^ 4 < 2 ^ (84 * B) := by
      have h1 : (3 ^ m) ^ 4 < (2 ^ (21 * B)) ^ 4 := Nat.pow_lt_pow_left hlt (by decide)
      simpa [← pow_mul, show 21 * B * 4 = 84 * B by ring] using h1
    omega
  have hcross : 3 ^ (4 * m) * 2 ^ (53 * B) ≤ 3 ^ (53 * B) * 2 ^ (4 * m) :=
    three_pow_mul_two_pow_le_of_le le_rfl (le_of_lt hm_lt)
  have h3_53_lt : 3 ^ (53 * B) < 2 ^ (53 * B) * 2 ^ (32 * B) := by
    have h1 : (3 ^ 53) ^ B < (2 ^ 85) ^ B := Nat.pow_lt_pow_left h53_hi (by omega)
    rw [← pow_mul, ← pow_mul] at h1
    calc
      3 ^ (53 * B) < 2 ^ (85 * B) := h1
      _ = 2 ^ (53 * B + 32 * B) := by congr 1; ring
      _ = 2 ^ (53 * B) * 2 ^ (32 * B) := pow_add 2 (53 * B) (32 * B)
  have hpow4_lt : (3 ^ m) ^ 4 * 2 ^ (53 * B) < (2 ^ m * 2 ^ (8 * B)) ^ 4 * 2 ^ (53 * B) := by
    have hpos4 : 0 < 2 ^ (4 * m) := pow_pos (by decide) _
    have hm4_lt : 3 ^ (53 * B) * 2 ^ (4 * m) < (2 ^ (53 * B) * 2 ^ (32 * B)) * 2 ^ (4 * m) :=
      Nat.mul_lt_mul_of_pos_right h3_53_lt hpos4
    have hcomb := lt_of_le_of_lt hcross hm4_lt
    have hlhs : 3 ^ (4 * m) * 2 ^ (53 * B) = (3 ^ m) ^ 4 * 2 ^ (53 * B) := by
      rw [← pow_mul, Nat.mul_comm 4 m]
    have hrhs : (2 ^ (53 * B) * 2 ^ (32 * B)) * 2 ^ (4 * m) = (2 ^ m * 2 ^ (8 * B)) ^ 4 * 2 ^ (53 * B) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m 4, Nat.mul_comm (8 * B) 4,
        show 4 * (8 * B) = 32 * B by ring]
      ring
    rw [hlhs, hrhs] at hcomb
    exact hcomb
  have hpow4_clean : (3 ^ m) ^ 4 < (2 ^ m * 2 ^ (8 * B)) ^ 4 :=
    Nat.lt_of_mul_lt_mul_right hpow4_lt
  have hlt_main : 3 ^ m < 2 ^ m * 2 ^ (8 * B) := by
    by_contra hnot
    have hle := not_lt.mp hnot
    have h4 := Nat.pow_le_pow_left hle 4
    exact absurd h4 (not_le.mpr hpow4_clean)
  exact ⟨hm_lt, hlt_main⟩

private lemma fourteen_mul_le_three_mul_two_pow {B : ℕ} (hB : 5 ≤ B) :
    14 * B ≤ 3 * 2 ^ B := by
  induction B, hB using Nat.le_induction with
  | base => decide
  | succ B hB ih =>
      rw [pow_succ']
      omega

/-- Global single-glide peak-excursion exception set `[2, N)` failing simultaneous linear-horizon
stopping time `t₀ ≤ 21 * Nat.log 2 x₀` with `< 2 * x₀ ^ 9` all-time intermediate peak cap. -/
noncomputable def glidePeakLinearExceptions (N : ℕ) : Finset ℕ :=
  (Finset.Ico 2 N).filter fun x₀ =>
    ¬ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ 21 * Nat.log 2 x₀ ∧
      HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
      ∀ t : ℕ, t ≤ t₀ → iterShortcut t x₀ < 2 * x₀ ^ 9

/-- For every shell `B ≥ 5`, every non-witness `x₀ ∈ [2 ^ B, 2 ^ (B + 1))` hits a simultaneous true
and coefficient stopping time `t₀ ≤ 21 * B` with all intermediate excursions `< 2 * x₀ ^ 9`, and
global exceptions across `[2, N)` satisfy `O(N ^ (19 / 20))` and natural density `0`. -/
theorem unconditional_power_saving_single_glide_peak_cap :
    ∃ B_pk : ℕ, 5 ≤ B_pk ∧
      (∀ B : ℕ, B_pk ≤ B → ∀ x₀ : ℕ, 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
        x₀ ∉ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) →
        ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ 21 * B ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
          ∀ t : ℕ, t ≤ t₀ → iterShortcut t x₀ < 2 * x₀ ^ 9) ∧
      (∃ C_pk : ℝ, 0 < C_pk ∧
        (∀ N : ℕ, 2 ≤ N → ((glidePeakLinearExceptions N).card : ℝ) ≤ C_pk * (N : ℝ) ^ (19 / 20 : ℝ)) ∧
        Filter.Tendsto (fun N : ℕ => ((glidePeakLinearExceptions N).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds 0)) := by
  obtain ⟨_c_drop, _hc_pos, _hc_lt1, B_drop, hB1, hdrop_shell, _⟩ := unconditional_power_saving_quant_drop
  let B_pk : ℕ := max 5 B_drop
  have hB5 : 5 ≤ B_pk := le_max_left 5 B_drop
  have hB_drop_le : B_drop ≤ B_pk := le_max_right 5 B_drop
  have hshell_pk : ∀ B : ℕ, B_pk ≤ B → ∀ x₀ : ℕ, 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
      x₀ ∉ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) →
      ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ 21 * B ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
        ∀ t : ℕ, t ≤ t₀ → iterShortcut t x₀ < 2 * x₀ ^ 9 := by
    intro B hB x₀ hx_lo hx_hi hnot
    obtain ⟨t₀, ht1, ht_le, hstop, hcoeff, _⟩ :=
      hdrop_shell B (le_trans hB_drop_le hB) x₀ hx_lo hx_hi hnot
    refine ⟨t₀, ht1, ht_le, hstop, hcoeff, fun t ht => ?_⟩
    let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
    let m : ℕ := onesTotal t₀ w
    have hB_ge5 : 5 ≤ B := le_trans hB5 hB
    have hB_ge1 : 1 ≤ B := by omega
    have h3m_lt : 3 ^ m < 2 ^ (21 * B) :=
      lt_of_lt_of_le hcoeff.2.1 (Nat.pow_le_pow_right (by decide) ht_le)
    obtain ⟨hm4_lt, h3m_cap⟩ := convergent_53_84_three_pow_lt_two_pow hB_ge1 h3m_lt
    have hm_le_14B : m ≤ 14 * B := by omega
    have hm_le_3x0 : m ≤ 3 * x₀ :=
      hm_le_14B.trans ((fourteen_mul_le_three_mul_two_pow hB_ge5).trans (Nat.mul_le_mul_left 3 hx_lo))
    have henv := coeffStoppingTime_all_time_carry_envelope hcoeff ht
    have hx_pos : 0 < x₀ := lt_of_lt_of_le (Nat.pow_pos (by decide)) hx_lo
    have hpos32m : 0 < 3 * 2 ^ m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have hlt_rhs : 3 * 2 ^ m * iterShortcut t x₀ < 3 * 2 ^ m * (2 * 2 ^ (8 * B) * x₀) := by
      calc
        3 * 2 ^ m * iterShortcut t x₀ ≤ 3 ^ m * (3 * x₀ + m) := henv
        _ ≤ 3 ^ m * (6 * x₀) := Nat.mul_le_mul_left _ (by omega)
        _ < (2 ^ m * 2 ^ (8 * B)) * (6 * x₀) := Nat.mul_lt_mul_of_pos_right h3m_cap (by omega)
        _ = 3 * 2 ^ m * (2 * 2 ^ (8 * B) * x₀) := by ring
    have hlt_2B : iterShortcut t x₀ < 2 * 2 ^ (8 * B) * x₀ :=
      Nat.lt_of_mul_lt_mul_left hlt_rhs
    have h2_8B_le : 2 ^ (8 * B) ≤ x₀ ^ 8 := by
      calc
        2 ^ (8 * B) = (2 ^ B) ^ 8 := by rw [← pow_mul, Nat.mul_comm B 8]
        _ ≤ x₀ ^ 8 := Nat.pow_le_pow_left hx_lo 8
    calc
      iterShortcut t x₀ < 2 * 2 ^ (8 * B) * x₀ := hlt_2B
      _ ≤ 2 * x₀ ^ 8 * x₀ := Nat.mul_le_mul_right x₀ (Nat.mul_le_mul_left 2 h2_8B_le)
      _ = 2 * x₀ ^ 9 := by rw [show x₀ ^ 9 = x₀ ^ 8 * x₀ by rw [pow_succ]]; ring
  obtain ⟨hpow_w1, htend_w1⟩ := wall1_linear_horizon_power_saving_and_density_zero
  let q : ℝ := (2 : ℝ) ^ (19 / 20 : ℝ)
  let C_w1 : ℝ := q / (q - 1)
  have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hC_w1_pos : 0 < C_w1 := div_pos (by positivity) (by linarith)
  let C_pk : ℝ := C_w1 + (2 : ℝ) ^ B_pk
  have hC_pk_pos : 0 < C_pk := by positivity
  have hsub_pk : ∀ N : ℕ, glidePeakLinearExceptions N ⊆
      Finset.Ico 2 (2 ^ B_pk) ∪ wall1LinearHorizonSurvivors N := by
    intro N x₀ hx₀
    rw [glidePeakLinearExceptions, Finset.mem_filter, Finset.mem_Ico] at hx₀
    rcases hx₀ with ⟨⟨hx2, hxN⟩, hnot_ex⟩
    by_cases hlt : x₀ < 2 ^ B_pk
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hx2, hlt⟩)
    · refine Finset.mem_union_right _ ?_
      have hx_ge : 2 ^ B_pk ≤ x₀ := not_lt.mp hlt
      let b := Nat.log 2 x₀
      have hb_ge : B_pk ≤ b := Nat.le_log_of_pow_le (by decide) hx_ge
      have hx_lo : 2 ^ b ≤ x₀ := Nat.pow_log_le_self 2 (by omega)
      have hx_hi : x₀ < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) x₀
      rw [wall1LinearHorizonSurvivors, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hx2, hxN⟩, ?_⟩
      by_contra hnot_w
      have hnot_fin : x₀ ∉ ballotWitnessFinset (2 ^ b) (2 ^ (b + 1)) (21 * b) := by
        intro hm; rw [ballotWitnessFinset, Finset.mem_filter] at hm; exact hnot_w hm.2
      obtain ⟨t₀, ht1, ht_le, hstop, hcoeff, hcap⟩ := hshell_pk b hb_ge x₀ hx_lo hx_hi hnot_fin
      exact hnot_ex ⟨t₀, ht1, ht_le, hstop, hcoeff, hcap⟩
  have hbound : ∀ N : ℕ, 2 ≤ N →
      ((glidePeakLinearExceptions N).card : ℝ) ≤ C_pk * (N : ℝ) ^ (19 / 20 : ℝ) := by
    intro N hN
    have hcard_le : (glidePeakLinearExceptions N).card ≤
        (Finset.Ico 2 (2 ^ B_pk)).card + (wall1LinearHorizonSurvivors N).card :=
      (Finset.card_le_card (hsub_pk N)).trans (Finset.card_union_le _ _)
    have hico_le : ((Finset.Ico 2 (2 ^ B_pk)).card : ℝ) ≤ (2 : ℝ) ^ B_pk := by
      exact_mod_cast (by simp : (Finset.Ico 2 (2 ^ B_pk)).card ≤ 2 ^ B_pk)
    have hN19_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (19 / 20 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have h2_le_mul : (2 : ℝ) ^ B_pk ≤ (2 : ℝ) ^ B_pk * (N : ℝ) ^ (19 / 20 : ℝ) := by
      nlinarith [(by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ B_pk)]
    have hw1_bd := hpow_w1 N hN
    have hcast : ((glidePeakLinearExceptions N).card : ℝ) ≤
        ((Finset.Ico 2 (2 ^ B_pk)).card : ℝ) + ((wall1LinearHorizonSurvivors N).card : ℝ) := by
      exact_mod_cast hcard_le
    calc ((glidePeakLinearExceptions N).card : ℝ) ≤
          (2 : ℝ) ^ B_pk * (N : ℝ) ^ (19 / 20 : ℝ) + C_w1 * (N : ℝ) ^ (19 / 20 : ℝ) := by linarith
      _ = C_pk * (N : ℝ) ^ (19 / 20 : ℝ) := by dsimp [C_pk]; ring
  have htend : Filter.Tendsto (fun N : ℕ => ((glidePeakLinearExceptions N).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have hsum_tend : Filter.Tendsto (fun N : ℕ =>
        (2 : ℝ) ^ B_pk / (N : ℝ) + ((wall1LinearHorizonSurvivors N).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (0 + 0)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add htend_w1
    rw [add_zero] at hsum_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (Filter.eventually_atTop.mpr ⟨2, fun _ _ => by positivity⟩)
      (Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hcard_le : ((glidePeakLinearExceptions N).card : ℝ) ≤
        (2 : ℝ) ^ B_pk + ((wall1LinearHorizonSurvivors N).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card (hsub_pk N)).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (by simp) _))
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcard_le hN_pos.le
  exact ⟨B_pk, hB5, hshell_pk, C_pk, hC_pk_pos, hbound, htend⟩

/-! ## 4. Global `O(n ^ 9)` Maximum-Excursion Upgrade of Wall 1 (`#562`) -/

private lemma iterShortcut_one_le_two : ∀ t : ℕ, iterShortcut t 1 ≤ 2
  | 0 => by decide
  | 1 => by decide
  | t + 2 => by
      have h2 : iterShortcut 2 1 = 1 := by decide
      have hrw : iterShortcut (t + 2) 1 = iterShortcut t (iterShortcut 2 1) := by
        rw [Nat.add_comm t 2, iterShortcut_add]
      rw [hrw, h2]
      exact iterShortcut_one_le_two t

/-- **Global `O(n ^ 9)` Maximum-Excursion Upgrade of Wall 1 (`#562`, Lagarias Maximum-Excursion):**
Under linear-horizon ballot disjointness `LinearHorizonBallotDisjoint (fun B => 21 * B) B₀` and
finite stopping-time verification below `2 ^ max B₀ B_pk`, every positive integer orbit stays
bounded by `iterShortcut t n ≤ C_peak * n ^ 9` for all `t : ℕ`. -/
theorem linear_horizon_disjointness_implies_global_poly_peak_cap :
    ∃ B_pk : ℕ, 5 ≤ B_pk ∧
      ∀ B₀ : ℕ, LinearHorizonBallotDisjoint (fun B => 21 * B) B₀ →
        (∀ x : ℕ, 2 ≤ x → x < 2 ^ max B₀ B_pk → ∃ t : ℕ, iterShortcut t x < x) →
        ∃ C_peak : ℕ, 1 ≤ C_peak ∧ ∀ n t : ℕ, 1 ≤ n → iterShortcut t n ≤ C_peak * n ^ 9 := by
  obtain ⟨B_pk, hB5, hshell_pk, _⟩ := unconditional_power_saving_single_glide_peak_cap
  refine ⟨B_pk, hB5, fun B₀ hdisj hbox => ?_⟩
  let B_cut := max B₀ B_pk
  let X₀ := 2 ^ B_cut
  have hB5_cut : 5 ≤ B_cut := le_trans hB5 (le_max_right B₀ B_pk)
  have h2X : 2 ≤ X₀ := le_trans (by decide : 2 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hB5_cut)
  obtain ⟨C_box, hC_box1, hbox_cap⟩ := polylog_finite_box_step_cap h2X hbox
  let C_peak : ℕ := max 2 (2 ^ C_box * X₀)
  have hC_peak_ge2 : 2 ≤ C_peak := le_max_left 2 _
  have hC_peak_ge1 : 1 ≤ C_peak := by omega
  have hmain : ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, iterShortcut t n ≤ C_peak * n ^ 9 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hn1 t
        by_cases hn_lt : n < X₀
        · obtain ⟨t_hit, ht_hit_le, ht_hit_eq⟩ := hbox_cap n hn1 hn_lt
          have hbound_C : iterShortcut t n ≤ C_peak := by
            by_cases ht_le : t ≤ t_hit
            · have h2t : 2 ^ t ≤ 2 ^ C_box :=
                Nat.pow_le_pow_right (by decide) (ht_le.trans ht_hit_le)
              calc
                iterShortcut t n ≤ 2 ^ t * n := CycleWordFoundations.iterShortcut_le_two_pow_mul t n
                _ ≤ 2 ^ C_box * X₀ := Nat.mul_le_mul h2t hn_lt.le
                _ ≤ C_peak := le_max_right 2 _
            · have ht_gt : t_hit < t := not_le.mp ht_le
              have hsplit : iterShortcut t n = iterShortcut (t - t_hit) (iterShortcut t_hit n) := by
                rw [← iterShortcut_add, Nat.add_sub_cancel' ht_gt.le]
              rw [hsplit, ht_hit_eq]
              exact (iterShortcut_one_le_two (t - t_hit)).trans hC_peak_ge2
          have h1_le_n9 : 1 ≤ n ^ 9 := Nat.one_le_pow 9 n hn1
          calc
            iterShortcut t n ≤ C_peak := hbound_C
            _ = C_peak * 1 := (mul_one _).symm
            _ ≤ C_peak * n ^ 9 := Nat.mul_le_mul_left C_peak h1_le_n9
        · have hn_ge : X₀ ≤ n := not_lt.mp hn_lt
          let b := Nat.log 2 n
          have hb_ge_cut : B_cut ≤ b := Nat.le_log_of_pow_le (by decide) hn_ge
          have hb_ge_B0 : B₀ ≤ b := le_trans (le_max_left B₀ B_pk) hb_ge_cut
          have hb_ge_Bpk : B_pk ≤ b := le_trans (le_max_right B₀ B_pk) hb_ge_cut
          have hn_lo : 2 ^ b ≤ n := Nat.pow_log_le_self 2 (by omega)
          have hn_hi : n < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) n
          have hnot_mem : n ∉ ballotWitnessFinset (2 ^ b) (2 ^ (b + 1)) (21 * b) := by
            have hemp := (linearHorizonBallotDisjoint_iff_ballotWitnessFinset_empty _ B₀).mp hdisj b hb_ge_B0
            rw [hemp]
            simp
          obtain ⟨t₀, ht₀1, _ht₀_le, hstop, _hcoeff, hcap⟩ :=
            hshell_pk b hb_ge_Bpk n hn_lo hn_hi hnot_mem
          by_cases ht_le : t ≤ t₀
          · have h2n9 := hcap t ht_le
            calc
              iterShortcut t n ≤ 2 * n ^ 9 := h2n9.le
              _ ≤ C_peak * n ^ 9 := Nat.mul_le_mul_right _ hC_peak_ge2
          · have ht_gt : t₀ < t := not_le.mp ht_le
            let y := iterShortcut t₀ n
            have hy_lt : y < n := hstop.2.1
            have hy1 : 1 ≤ y := iterShortcut_pos hn1 t₀
            have hrec := ih y hy_lt hy1 (t - t₀)
            have hsplit : iterShortcut t n = iterShortcut (t - t₀) y := by
              rw [← iterShortcut_add, Nat.add_sub_cancel' ht_gt.le]
            rw [hsplit]
            calc
              iterShortcut (t - t₀) y ≤ C_peak * y ^ 9 := hrec
              _ ≤ C_peak * n ^ 9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy_lt.le 9)
  exact ⟨C_peak, hC_peak_ge1, fun n t hn1 => hmain n hn1 t⟩

/-- **Principal Declaration `#575` (`GlidePeakExcursionPinchAndPolynomialOrbitCapCore`):**
Zero-premise unconditional theorem unifying:
1. All-time glide carry-sandwich envelope (`3 * 2^m * T^t(x₀) ≤ 3^m * (3 * x₀ + m)`) vs.
   `3x - 1` carry-free envelope (`2^m * T_-^t(x₀) ≤ 3^m * x₀`).
2. Constructive super-linear stopping-glide peak lower pinch (`> 1/4 * x₀ ^ (2 - log 2 / log 3)`).
3. Convergent `53 / 84` power-saving single-glide peak cap (`< 2 * x₀ ^ 9`, `O(N ^ (19 / 20))`
   exceptions, natural density `0`).
4. Global `O(n ^ 9)` maximum-excursion upgrade of Wall 1 (`#562`). -/
theorem glide_peak_excursion_pinch_and_polynomial_orbit_cap :
    ((∀ {t₀ x₀ t : ℕ}, HasCoeffStoppingTimeAt t₀ x₀ → t ≤ t₀ →
        3 * 2 ^ onesTotal t₀ (fun k => (iterShortcut k x₀ % 2 == 1)) * iterShortcut t x₀ ≤
          3 ^ onesTotal t₀ (fun k => (iterShortcut k x₀ % 2 == 1)) *
            (3 * x₀ + onesTotal t₀ (fun k => (iterShortcut k x₀ % 2 == 1)))) ∧
      (∀ {t₀ x₀ t : ℕ}, 1 ≤ x₀ → HasMinusCoeffStoppingTimeAt t₀ x₀ → t ≤ t₀ →
        2 ^ onesTotal t₀ (fun k => (iterMinusShortcut k x₀ % 2 == 1)) * iterMinusShortcut t x₀ ≤
          3 ^ onesTotal t₀ (fun k => (iterMinusShortcut k x₀ % 2 == 1)) * x₀)) ∧
    (∀ u : ℕ, 2 ≤ u →
      let t₀ := Nat.log 2 (3 ^ u) + 1
      ∃ x₀ : ℕ, 3 ^ u < x₀ ∧ x₀ < 4 * 3 ^ u ∧
        HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧ u < t₀ ∧
        (1 / 4 : ℝ) * (x₀ : ℝ) ^ ((2 : ℝ) - Real.log 2 / Real.log 3) < (iterShortcut u x₀ : ℝ)) ∧
    (∃ B_pk : ℕ, 5 ≤ B_pk ∧
      (∀ B : ℕ, B_pk ≤ B → ∀ x₀ : ℕ, 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
        x₀ ∉ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) →
        ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ 21 * B ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
          ∀ t : ℕ, t ≤ t₀ → iterShortcut t x₀ < 2 * x₀ ^ 9) ∧
      (∃ C_pk : ℝ, 0 < C_pk ∧
        (∀ N : ℕ, 2 ≤ N → ((glidePeakLinearExceptions N).card : ℝ) ≤ C_pk * (N : ℝ) ^ (19 / 20 : ℝ)) ∧
        Filter.Tendsto (fun N : ℕ => ((glidePeakLinearExceptions N).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds 0))) ∧
    (∃ B_pk : ℕ, 5 ≤ B_pk ∧
      ∀ B₀ : ℕ, LinearHorizonBallotDisjoint (fun B => 21 * B) B₀ →
        (∀ x : ℕ, 2 ≤ x → x < 2 ^ max B₀ B_pk → ∃ t : ℕ, iterShortcut t x < x) →
        ∃ C_peak : ℕ, 1 ≤ C_peak ∧ ∀ n t : ℕ, 1 ≤ n → iterShortcut t n ≤ C_peak * n ^ 9) :=
  ⟨⟨fun hc ht => coeffStoppingTime_all_time_carry_envelope hc ht,
    fun hx hc ht => minusCoeffStoppingTime_all_time_carry_free_envelope hx hc ht⟩,
   fun _ hu => stopping_glide_superlinear_peak_lower_pinch hu,
   unconditional_power_saving_single_glide_peak_cap,
   linear_horizon_disjointness_implies_global_poly_peak_cap⟩

end CollatzAnalytic.GlidePeakExcursionPinchAndPolynomialOrbitCapCore

-- APAF Bioinformatics | GlidePeakExcursionPinchAndPolynomialOrbitCapCore.lean | Approved | 2026-12-18
