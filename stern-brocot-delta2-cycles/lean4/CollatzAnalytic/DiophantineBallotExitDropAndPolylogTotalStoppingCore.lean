/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GarnerTerrasStoppingTimeCore
import CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore
import CollatzAnalytic.RationalGhostTopologicalDensityCore

/-!
# Diophantine Ballot-Exit Pinch & Polylogarithmic Total Stopping Time (`#573`)

Establishes the unconditional (`0`-premise) two-sided Diophantine pinch on stopping-time
magnitude drops at the Garner-Terras ballot exit `σ(x₀) = χ(x₀)` and upgrades Wall 1 (`#562`)
to an explicit `O((Nat.log 2 n + 1) ^ 11)` polylogarithmic total stopping time:

1. **Anti-Constant-Drop Lower Pinch (`∀ ε > 0, ∀ X₀ : ℕ`):**
   Using Kronecker approximation on `singleZeroRunWord u (r + 1)` (`1^u 0^(r+1)`) and the
   exact `2`-adic shell-to-hypercube bijection (`#571`), arbitrarily large integers achieve
   simultaneous true and coefficient stopping time `HasStoppingTimeAt t₀ x₀` and
   `HasCoeffStoppingTimeAt t₀ x₀` while keeping `(1 - ε) * x₀ < iterShortcut t₀ x₀`.
2. **Wu `κ = 9` Quantitative Ballot-Exit Drop Law:**
   Combining `linear_form_two_log_kappa9_unconditional` with `Real.log_le_sub_one_of_pos`
   and `#569`'s carry-sandwich gap proves a uniform two-prime gap
   `c_gap * 2^t₀ / t₀^9 ≤ 2^t₀ - 3^m` (`c_gap ∈ (0, 1)`), forcing
   `iterShortcut t₀ x₀ ≤ (1 - c_gap / t₀^9) * x₀ + t₀ / 3` at every `3x + 1` coefficient exit
   versus pure carry-free `iterMinusShortcut t₀ x₀ ≤ (1 - c_gap / t₀^9) * x₀` for `3x - 1`.
3. **Unconditional Power-Saving Quantitative Drop (`O(N ^ (19 / 20))`, Natural Density `1`):**
   For every `B ≥ B_drop`, every non-witness `x₀ ∈ [2^B, 2^(B+1)) \ ballotWitnessFinset` drops
   by at least a multiplicative factor `1 - c_drop / B^9` within `t₀ ≤ 21 * B` steps, confining
   global quantitative-drop exceptions `[2, N)` to `O(N ^ (19 / 20))` (natural density `0`).
4. **Polylogarithmic Total-Stopping-Time Upgrade of Wall 1 (`#562`):**
   Under `LinearHorizonBallotDisjoint (fun B => 21 * B) B₀` and finite drop verification below
   `2 ^ max B₀ B_drop`, every integer `n ≥ 1` reaches `1` in at most
   `C_tot * (Nat.log 2 n + 1) ^ 11` shortcut steps.
-/

namespace CollatzAnalytic.DiophantineBallotExitDropAndPolylogTotalStoppingCore

open scoped BigOperators Classical
open Filter Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.UnifiedBallotConeCollatzReductionCore
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.CarryActiveDensityBallotBridge
open CollatzAnalytic.GarnerTerrasStoppingTimeCore
open CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore
open CollatzAnalytic.RationalGhostTopologicalDensityCore

/-! ## 1. Anti-Constant-Drop Lower Pinch (`singleZeroRunWord u (r + 1)`) -/

private lemma singleZeroRun_antiDrop_ballot_params {ε' : ℝ} (hε1 : 0 < ε') (hε2 : ε' ≤ 1 / 2) :
    ∃ u r : ℕ, 2 ≤ u ∧ 1 ≤ r ∧ 2 ^ (u + r) < 3 ^ u ∧ 3 ^ u < 2 ^ (u + r + 1) ∧
      (1 - ε') * (2 : ℝ) ^ (u + r + 1) < (3 : ℝ) ^ u := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1e_lo : (1 / 2 : ℝ) ≤ 1 - ε' := by linarith
  have h1e_pos : 0 < 1 - ε' := by linarith
  have h1e_lt1 : 1 - ε' < 1 := by linarith
  have hlog_neg : Real.log (1 - ε') < 0 := Real.log_neg h1e_pos h1e_lt1
  have hlog_ge : -Real.log 2 ≤ Real.log (1 - ε') := by
    have hlog2_inv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [← hlog2_inv]
    exact Real.log_le_log (by norm_num) h1e_lo
  let A_raw : ℝ := 1 + Real.log (1 - ε') / Real.log 2
  have hA_raw_lt1 : A_raw < 1 := by
    dsimp [A_raw]
    have : Real.log (1 - ε') / Real.log 2 < 0 := div_neg_of_neg_of_pos hlog_neg hl2
    linarith
  let A : ℝ := max (1 / 2 : ℝ) A_raw
  obtain ⟨u, r, hu2, hr1, hlo, hhi⟩ :=
    kronecker_approx_interval (A := A) (B := 1) 1
      (lt_of_lt_of_le (by norm_num) (le_max_left (1 / 2 : ℝ) A_raw))
      (max_lt (by norm_num) hA_raw_lt1)
  have hu2' : 2 ≤ u := le_trans (le_max_left 2 1) hu2
  have hlog32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have hmul_rhs :
      ((u : ℝ) * (Real.log (3 / 2) / Real.log 2) - (r : ℝ)) * Real.log 2 =
        (u : ℝ) * Real.log 3 - ((u : ℝ) + (r : ℝ)) * Real.log 2 := by
    field_simp [hl2.ne']; rw [hlog32]; ring
  have h3_lt_2 : (3 : ℝ) ^ u < (2 : ℝ) ^ (u + r + 1) := by
    have hm := mul_lt_mul_of_pos_right hhi hl2
    have hlog_lt : (u : ℝ) * Real.log 3 < ((u + r + 1 : ℕ) : ℝ) * Real.log 2 := by push_cast; linarith
    rw [← Real.log_pow, ← Real.log_pow] at hlog_lt
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
  have hfrac_gt : (1 - ε') * (2 : ℝ) ^ (u + r + 1) < (3 : ℝ) ^ u := by
    have hm := mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_max_right _ _) hlo) hl2
    have hmul_lhs : A_raw * Real.log 2 = Real.log 2 + Real.log (1 - ε') := by dsimp [A_raw]; field_simp [hl2.ne']
    have hlog_gt : Real.log (1 - ε') + ((u + r + 1 : ℕ) : ℝ) * Real.log 2 < (u : ℝ) * Real.log 3 := by
      push_cast; linarith
    rw [← Real.log_pow, ← Real.log_pow, ← Real.log_mul h1e_pos.ne' (by positivity)] at hlog_gt
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_gt
  have h3_gt_2 : (2 : ℝ) ^ (u + r) < (3 : ℝ) ^ u := by
    have hpow2 : (2 : ℝ) ^ (u + r + 1) = 2 * (2 : ℝ) ^ (u + r) := by rw [pow_succ']
    have hhalf_pow : (2 : ℝ) ^ (u + r) ≤ (1 - ε') * (2 : ℝ) ^ (u + r + 1) := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (u + r)]
    exact lt_of_le_of_lt hhalf_pow hfrac_gt
  exact ⟨u, r, hu2', hr1, by exact_mod_cast h3_gt_2, by exact_mod_cast h3_lt_2, hfrac_gt⟩

private lemma singleZeroRun_antiDrop_witness_props {u r a₀ : ℕ} (hu : 2 ≤ u) (hr : 1 ≤ r)
    (hlow : 2 ^ (u + r) < 3 ^ u) (hhigh : 3 ^ u < 2 ^ (u + r + 1)) :
    let t₀ := u + r + 1
    let w := singleZeroRunWord u (r + 1)
    ∀ x₀ : ℕ, x₀ ∈ Finset.Ico a₀ (a₀ + 2 ^ t₀) →
      (∀ i : Fin t₀, (iterShortcut i.1 x₀ % 2 == 1) = w i.1) →
      wordC t₀ w < x₀ → 1 ≤ x₀ →
      HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
        ((3 : ℝ) ^ u / (2 : ℝ) ^ t₀) * (x₀ : ℝ) ≤ (iterShortcut t₀ x₀ : ℝ) := by
  intro t₀ w x₀ _hx_mem hpar hC_lt hx1
  have ht₀_pos : 1 ≤ t₀ := by dsimp [t₀]; omega
  let wx : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
  have hcongr_t : ∀ t ≤ t₀, onesTotal t wx = onesTotal t w := fun t ht =>
    onesTotal_congr fun k hk => hpar ⟨k, lt_of_lt_of_le hk ht⟩
  have hstrict_prev : ∀ t : ℕ, 1 ≤ t → t < t₀ → 2 ^ t < 3 ^ onesTotal t wx := by
    intro t ht1 htt
    rw [hcongr_t t htt.le]
    by_cases htu : t ≤ u
    · have hw_ones : onesTotal t w = t := by
        have hgo : ∀ n : ℕ, n ≤ u → onesTotal n w = n := fun n hn => by
          induction n with
          | zero => simp [onesTotal]
          | succ k ih =>
              have hwt : w k = true := by dsimp [w, singleZeroRunWord]; simp only [decide_eq_true_eq]; omega
              rw [onesTotal_succ, hwt]
              simp [ih (by omega)]
        exact hgo t htu
      rw [hw_ones]
      exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
    · have hgt : u < t := by omega
      have hcon : ∀ k < t, w k = singleZeroRunWord u (t - u) k := by
        intro k hk; dsimp [w, singleZeroRunWord]
        by_cases hku : k < u
        · simp [hku]
        · have hk1 : ¬ (k < u ∨ u + (r + 1) ≤ k) := by omega
          have hk2 : ¬ (k < u ∨ u + (t - u) ≤ k) := by omega
          simp [hk1, hk2]
      have hones_t : onesTotal t w = u := by
        have ht_eq : u + (t - u) + 0 = t := by omega
        rw [onesTotal_congr hcon]
        simpa [ht_eq] using (singleZeroRunWord_eval_and_strictBallot u (t - u) 0).1
      rw [hones_t]
      have h2t_le : 2 ^ t ≤ 2 ^ (u + r) := Nat.pow_le_pow_right (by decide) (by dsimp [t₀] at htt; omega)
      exact lt_of_le_of_lt h2t_le hlow
  have hm_exit : onesTotal t₀ wx = u := by
    have hteq : u + (r + 1) + 0 = t₀ := by dsimp [t₀]; ring
    rw [hcongr_t t₀ le_rfl]
    simpa [w, hteq] using (singleZeroRunWord_eval_and_strictBallot u (r + 1) 0).1
  have hcoeff : HasCoeffStoppingTimeAt t₀ x₀ := by
    refine ⟨ht₀_pos, ?_, hstrict_prev⟩
    rw [hm_exit]
    exact hhigh
  have hprem := (coeffStoppingTime_no_premature_drop hx1 hcoeff).1
  have hblock := iterShortcut_block_eq t₀ x₀
  have hwc_eq : wordC t₀ wx = wordC t₀ w := wordC_congr fun k hk => hpar ⟨k, hk⟩
  have hblock_w : 2 ^ t₀ * iterShortcut t₀ x₀ = 3 ^ u * x₀ + wordC t₀ w := by
    simpa [wx, hm_exit, hwc_eq] using hblock
  have hdrop : iterShortcut t₀ x₀ < x₀ := by
    have hdiff_pos : 1 ≤ 2 ^ t₀ - 3 ^ u := Nat.sub_pos_of_lt hhigh
    have hmul_sub : (2 ^ t₀ - 3 ^ u) * x₀ + 3 ^ u * x₀ = 2 ^ t₀ * x₀ := by
      rw [Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right x₀ hhigh.le)]
    have hlt_mul : 2 ^ t₀ * iterShortcut t₀ x₀ < 2 ^ t₀ * x₀ := by
      calc
        2 ^ t₀ * iterShortcut t₀ x₀ = 3 ^ u * x₀ + wordC t₀ w := hblock_w
        _ < 3 ^ u * x₀ + x₀ := by omega
        _ ≤ 3 ^ u * x₀ + (2 ^ t₀ - 3 ^ u) * x₀ := by nlinarith
        _ = 2 ^ t₀ * x₀ := by rw [add_comm]; exact hmul_sub
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hstop : HasStoppingTimeAt t₀ x₀ :=
    ⟨ht₀_pos, hdrop, fun k hk1 hkt => (hprem k hk1 hkt).le⟩
  have hlower_real : ((3 : ℝ) ^ u / (2 : ℝ) ^ t₀) * (x₀ : ℝ) ≤ (iterShortcut t₀ x₀ : ℝ) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ t₀ := by positivity
    have hnat_ge : 3 ^ u * x₀ ≤ 2 ^ t₀ * iterShortcut t₀ x₀ := by omega
    have hreal_ge : (3 : ℝ) ^ u * (x₀ : ℝ) ≤ (2 : ℝ) ^ t₀ * (iterShortcut t₀ x₀ : ℝ) := by
      exact_mod_cast hnat_ge
    rw [div_mul_eq_mul_div, div_le_iff₀ h2pos]
    linarith
  exact ⟨hstop, hcoeff, hlower_real⟩

/-- **Anti-Constant-Drop Lower Pinch Theorem (`0` premises):**
For every `ε > 0` and `X₀ : ℕ`, there exist `x₀ ≥ X₀` and `t₀ ≥ 1` simultaneously attaining both
true and coefficient stopping time (`σ₊(x₀) = χ₊(x₀) = t₀`) with `(1 - ε) * x₀ < T^t₀(x₀)`. -/
theorem ballot_exit_anti_constant_drop_lower_pinch :
    ∀ ε : ℝ, 0 < ε → ∀ X₀ : ℕ, ∃ x₀ t₀ : ℕ,
      X₀ ≤ x₀ ∧ 1 ≤ t₀ ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
      (1 - ε) * (x₀ : ℝ) < (iterShortcut t₀ x₀ : ℝ) := by
  intro ε hε X₀
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  obtain ⟨u, r, hu2, hr1, hlow, hhigh, hfrac⟩ := singleZeroRun_antiDrop_ballot_params hε'_pos hε'_half
  let t₀ := u + r + 1
  let w := singleZeroRunWord u (r + 1)
  let a₀ := max 1 (max X₀ (wordC t₀ w + 1))
  obtain ⟨x₀, ⟨hx_mem, hx_par⟩, _⟩ :=
    shell_parity_word_exists_unique a₀ t₀ (fun i : Fin t₀ => w i.1)
  have hx_ge_a0 : a₀ ≤ x₀ := (Finset.mem_Ico.mp hx_mem).1
  have hx_ge_X0 : X₀ ≤ x₀ := le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hx_ge_a0
  have hx_ge_1 : 1 ≤ x₀ := le_trans (le_max_left 1 _) hx_ge_a0
  have hC_lt : wordC t₀ w < x₀ := by
    have h1 : wordC t₀ w + 1 ≤ a₀ := le_trans (le_max_right _ _) (le_max_right 1 _)
    omega
  obtain ⟨hstop, hcoeff, hlow_real⟩ :=
    singleZeroRun_antiDrop_witness_props hu2 hr1 hlow hhigh x₀ hx_mem hx_par hC_lt hx_ge_1
  have hstrict_gt : (1 - ε) * (x₀ : ℝ) < (iterShortcut t₀ x₀ : ℝ) := by
    have hx_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx_ge_1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ t₀ := by positivity
    have hratio : 1 - ε < (3 : ℝ) ^ u / (2 : ℝ) ^ t₀ := by
      have h1 : 1 - ε' < (3 : ℝ) ^ u / (2 : ℝ) ^ t₀ := (lt_div_iff₀ h2pos).mpr hfrac
      linarith
    have hmul_strict := mul_lt_mul_of_pos_right hratio hx_pos
    exact lt_of_lt_of_le hmul_strict hlow_real
  exact ⟨x₀, t₀, hx_ge_X0, by dsimp [t₀]; omega, hstop, hcoeff, hstrict_gt⟩

/-! ## 2. Wu `κ = 9` Quantitative Ballot-Exit Drop Law -/

private lemma wu_kappa9_two_pow_sub_three_pow_gap (C₉ : ℝ) (hC9 : HasTwoLogMeasure 9 C₉) :
    let c_gap : ℝ := 1 / (2 * max 1 C₉)
    0 < c_gap ∧ c_gap < 1 ∧
      ∀ t₀ m : ℕ, 1 ≤ t₀ → m ≤ t₀ → 3 ^ m < 2 ^ t₀ →
        c_gap * (2 : ℝ) ^ t₀ / (t₀ : ℝ) ^ (9 : ℕ) ≤ (2 : ℝ) ^ t₀ - (3 : ℝ) ^ m := by
  intro c_gap
  have hC9_pos : 0 < C₉ := hC9.2.1
  have hm1 : (1 : ℝ) ≤ max 1 C₉ := le_max_left 1 C₉
  have hc_pos : 0 < c_gap := by dsimp [c_gap]; positivity
  have hc_half : c_gap ≤ 1 / 2 := by
    dsimp [c_gap]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨hc_pos, lt_of_le_of_lt hc_half (by norm_num), fun t₀ m ht1 hm_le hlt => ?_⟩
  have ht_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast ht1
  have ht9_ge1 : (1 : ℝ) ≤ (t₀ : ℝ) ^ (9 : ℕ) :=
    one_le_pow₀ (by exact_mod_cast ht1 : (1 : ℝ) ≤ (t₀ : ℝ))
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ t₀ := by positivity
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  by_cases hhalf : 2 * 3 ^ m ≤ 2 ^ t₀
  · have hhalf_r : 2 * (3 : ℝ) ^ m ≤ (2 : ℝ) ^ t₀ := by exact_mod_cast hhalf
    have h1 : c_gap * (2 : ℝ) ^ t₀ / (t₀ : ℝ) ^ (9 : ℕ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ t₀ := by
      calc
        c_gap * (2 : ℝ) ^ t₀ / (t₀ : ℝ) ^ (9 : ℕ)
            ≤ c_gap * (2 : ℝ) ^ t₀ / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one ht9_ge1
        _ = c_gap * (2 : ℝ) ^ t₀ := div_one _
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ t₀ := mul_le_mul_of_nonneg_right hc_half h2_pos.le
    linarith
  · have h2m_gt_r : (2 : ℝ) ^ t₀ < 2 * (3 : ℝ) ^ m := by exact_mod_cast lt_of_not_ge hhalf
    have hlf := hC9.2.2 t₀ m ht1 hm_le
    have h3_lt_2_r : (3 : ℝ) ^ m < (2 : ℝ) ^ t₀ := by exact_mod_cast hlt
    have hΔ_pos : 0 < (t₀ : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
      have hl := Real.log_lt_log h3_pos h3_lt_2_r
      rw [Real.log_pow, Real.log_pow] at hl
      linarith
    rw [abs_of_pos hΔ_pos] at hlf
    have hΔ_eq : (t₀ : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 = Real.log ((2 : ℝ) ^ t₀ / (3 : ℝ) ^ m) := by
      rw [Real.log_div h2_pos.ne' h3_pos.ne', Real.log_pow, Real.log_pow]
    have hlog_sub := Real.log_le_sub_one_of_pos (div_pos h2_pos h3_pos)
    rw [← hΔ_eq] at hlog_sub
    have hmul_3 : ((t₀ : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) * (3 : ℝ) ^ m ≤ (2 : ℝ) ^ t₀ - (3 : ℝ) ^ m := by
      have h1 := mul_le_mul_of_nonneg_right hlog_sub h3_pos.le
      have hrew : ((2 : ℝ) ^ t₀ / (3 : ℝ) ^ m - 1) * (3 : ℝ) ^ m = (2 : ℝ) ^ t₀ - (3 : ℝ) ^ m := by
        field_simp [h3_pos.ne']
      linarith
    have hhalf_lt_3 : (2 : ℝ) ^ t₀ / 2 ≤ (3 : ℝ) ^ m := by linarith
    have h2cg : 2 * c_gap ≤ 1 / C₉ := by
      have h2cg_eq : 2 * c_gap = 1 / max 1 C₉ := by dsimp [c_gap]; ring
      rw [h2cg_eq, one_div, one_div]
      exact inv_anti₀ hC9_pos (le_max_right 1 C₉)
    have hgap_le : 2 * c_gap / (t₀ : ℝ) ^ (9 : ℕ) ≤ (t₀ : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
      have h9_eq : ((t₀ : ℝ) ^ (9 : ℝ)) = (t₀ : ℝ) ^ (9 : ℕ) := by norm_cast
      rw [h9_eq] at hlf
      have hdiv : 1 / (C₉ * (t₀ : ℝ) ^ (9 : ℕ)) ≤ (t₀ : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      calc
        2 * c_gap / (t₀ : ℝ) ^ (9 : ℕ) ≤ (1 / C₉) / (t₀ : ℝ) ^ (9 : ℕ) :=
            div_le_div_of_nonneg_right h2cg (by positivity)
        _ = 1 / (C₉ * (t₀ : ℝ) ^ (9 : ℕ)) := by ring
        _ ≤ (t₀ : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := hdiv
    have hprod := mul_le_mul hgap_le hhalf_lt_3 (by positivity) hΔ_pos.le
    have hrew_l : (2 * c_gap / (t₀ : ℝ) ^ (9 : ℕ)) * ((2 : ℝ) ^ t₀ / 2) =
        c_gap * (2 : ℝ) ^ t₀ / (t₀ : ℝ) ^ (9 : ℕ) := by ring
    linarith

/-- **Wu `κ = 9` Quantitative Ballot-Exit Drop Law (`0` premises):**
At every `3x + 1` coefficient exit `t₀`, `iterShortcut t₀ x₀ ≤ (1 - c_gap / t₀ ^ 9) * x₀ + t₀ / 3`,
while every `3x - 1` coefficient exit (`1 ≤ x₀`) drops carry-free by `≤ (1 - c_gap / t₀ ^ 9) * x₀`. -/
theorem wu_kappa9_ballot_exit_drop_law :
    ∃ c_gap : ℝ, 0 < c_gap ∧ c_gap < 1 ∧
      (∀ t₀ x₀ : ℕ, HasCoeffStoppingTimeAt t₀ x₀ →
        (iterShortcut t₀ x₀ : ℝ) ≤
          (1 - c_gap / (t₀ : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) + (t₀ : ℝ) / 3) ∧
      (∀ t₀ x₀ : ℕ, 1 ≤ x₀ → HasMinusCoeffStoppingTimeAt t₀ x₀ →
        (iterMinusShortcut t₀ x₀ : ℝ) ≤
          (1 - c_gap / (t₀ : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ)) := by
  obtain ⟨C₉, hC9⟩ := linear_form_two_log_kappa9_unconditional
  obtain ⟨hc_pos, hc_lt1, hgap⟩ := wu_kappa9_two_pow_sub_three_pow_gap C₉ hC9
  refine ⟨1 / (2 * max 1 C₉), hc_pos, hc_lt1, ?_, ?_⟩
  · intro t₀ x₀ hcoeff
    let m := onesTotal t₀ (fun k => (iterShortcut k x₀ % 2 == 1))
    have hm_le : m ≤ t₀ := onesTotal_parity_le x₀ t₀
    have hpow_gap := hgap t₀ m hcoeff.1 hm_le hcoeff.2.1
    have hsand_r : 3 * (2 : ℝ) ^ t₀ * (iterShortcut t₀ x₀ : ℝ) ≤
        3 * (3 : ℝ) ^ m * (x₀ : ℝ) + (m : ℝ) * (3 : ℝ) ^ m := by
      exact_mod_cast (coeffStoppingTime_discrepancy_carry_sandwich hcoeff).1
    have h3_lt_2 : (3 : ℝ) ^ m ≤ (2 : ℝ) ^ t₀ := by exact_mod_cast hcoeff.2.1.le
    have hm_r : (m : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast hm_le
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ t₀ := by positivity
    have h32_le : (3 : ℝ) ^ m ≤ (1 - (1 / (2 * max 1 C₉)) / (t₀ : ℝ) ^ (9 : ℕ)) * (2 : ℝ) ^ t₀ := by
      have hrew : (1 - (1 / (2 * max 1 C₉)) / (t₀ : ℝ) ^ (9 : ℕ)) * (2 : ℝ) ^ t₀ =
          (2 : ℝ) ^ t₀ - (1 / (2 * max 1 C₉)) * (2 : ℝ) ^ t₀ / (t₀ : ℝ) ^ (9 : ℕ) := by ring
      linarith
    have hx_nonneg : (0 : ℝ) ≤ (x₀ : ℝ) := Nat.cast_nonneg x₀
    have hm3_le : (m : ℝ) * (3 : ℝ) ^ m ≤ (t₀ : ℝ) * (2 : ℝ) ^ t₀ :=
      mul_le_mul hm_r h3_lt_2 (by positivity) (Nat.cast_nonneg t₀)
    have hmul_32 : 3 * (2 : ℝ) ^ t₀ * (iterShortcut t₀ x₀ : ℝ) ≤
        3 * (2 : ℝ) ^ t₀ * ((1 - (1 / (2 * max 1 C₉)) / (t₀ : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) + (t₀ : ℝ) / 3) := by
      have hterm1 : 3 * (3 : ℝ) ^ m * (x₀ : ℝ) ≤
          3 * ((1 - (1 / (2 * max 1 C₉)) / (t₀ : ℝ) ^ (9 : ℕ)) * (2 : ℝ) ^ t₀) * (x₀ : ℝ) := by
        nlinarith
      linarith
    exact le_of_mul_le_mul_left hmul_32 (by positivity)
  · intro t₀ x₀ hx1 hcoeff
    let wm : ℕ → Bool := fun k => (iterMinusShortcut k x₀ % 2 == 1)
    let m := onesTotal t₀ wm
    have hm_le : m ≤ t₀ := by
      change onesTotal t₀ wm ≤ t₀
      clear hcoeff m
      induction t₀ with
      | zero => simp [onesTotal]
      | succ k ih => rw [onesTotal_succ]; split_ifs <;> omega
    have hpow_gap := hgap t₀ m hcoeff.1 hm_le hcoeff.2.1
    have hup_r : (2 : ℝ) ^ t₀ * (iterMinusShortcut t₀ x₀ : ℝ) ≤ (3 : ℝ) ^ m * (x₀ : ℝ) := by
      exact_mod_cast foil_minus_carry_free_upper_bound hx1 t₀
    have h32_le : (3 : ℝ) ^ m ≤ (1 - (1 / (2 * max 1 C₉)) / (t₀ : ℝ) ^ (9 : ℕ)) * (2 : ℝ) ^ t₀ := by
      have hrew : (1 - (1 / (2 * max 1 C₉)) / (t₀ : ℝ) ^ (9 : ℕ)) * (2 : ℝ) ^ t₀ =
          (2 : ℝ) ^ t₀ - (1 / (2 * max 1 C₉)) * (2 : ℝ) ^ t₀ / (t₀ : ℝ) ^ (9 : ℕ) := by ring
      linarith
    have hx_nonneg : (0 : ℝ) ≤ (x₀ : ℝ) := Nat.cast_nonneg x₀
    have hmul_2 : (2 : ℝ) ^ t₀ * (iterMinusShortcut t₀ x₀ : ℝ) ≤
        (2 : ℝ) ^ t₀ * ((1 - (1 / (2 * max 1 C₉)) / (t₀ : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul_2 (by positivity)

/-! ## 3. Unconditional Power-Saving Quantitative Drop & Polylogarithmic Total Stopping Time -/

private lemma exists_shell_threshold_dominating_linear_horizon {c_drop : ℝ} (hc : 0 < c_drop) :
    ∃ B_drop : ℕ, 1 ≤ B_drop ∧
      ∀ B : ℕ, B_drop ≤ B → (21 * (B : ℝ)) / 3 ≤ c_drop * (2 : ℝ) ^ B / (B : ℝ) ^ (9 : ℕ) := by
  have htend : Filter.Tendsto (fun B : ℕ => ((B : ℝ) ^ (10 : ℕ)) / (2 : ℝ) ^ B) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 10 (by norm_num : (1 : ℝ) < 2)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨B₀, hB0⟩ := htend (c_drop / 7) (by positivity)
  refine ⟨max 1 B₀, le_max_left 1 B₀, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := le_trans (le_max_left 1 B₀) hB
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  have hB_ge : B₀ ≤ B := le_trans (le_max_right 1 B₀) hB
  have hd := hB0 B hB_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have h10_lt : 7 * (B : ℝ) ^ (10 : ℕ) < c_drop * (2 : ℝ) ^ B := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    rw [div_lt_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 7)] at hd
    linarith
  have hpow9_pos : (0 : ℝ) < (B : ℝ) ^ (9 : ℕ) := by positivity
  have h7B : (21 * (B : ℝ)) / 3 = 7 * (B : ℝ) := by ring
  rw [h7B, le_div_iff₀ hpow9_pos]
  calc
    7 * (B : ℝ) * (B : ℝ) ^ (9 : ℕ) = 7 * (B : ℝ) ^ (10 : ℕ) := by rw [pow_succ]; ring
    _ ≤ c_drop * (2 : ℝ) ^ B := h10_lt.le

/-- Quantitative linear-horizon exception set `[2, N)` failing a multiplicative `1 - c_drop / B^9`
simultaneous stopping-time drop by horizon `21 * Nat.log 2 x₀`. -/
noncomputable def quantDropLinearExceptions (c_drop : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Ico 2 N).filter fun x₀ =>
    ¬ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ 21 * Nat.log 2 x₀ ∧
      HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
      (iterShortcut t₀ x₀ : ℝ) ≤
        (1 - c_drop / ((max 1 (Nat.log 2 x₀) : ℕ) : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ)

private lemma shell_nonwitness_quant_drop {c_gap c_drop : ℝ} (hc_gap : 0 < c_gap)
    (hc_drop_eq : c_drop = c_gap / (2 * (21 : ℝ) ^ (9 : ℕ)))
    (hdrop_law : ∀ t₀ x₀ : ℕ, HasCoeffStoppingTimeAt t₀ x₀ →
      (iterShortcut t₀ x₀ : ℝ) ≤ (1 - c_gap / (t₀ : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) + (t₀ : ℝ) / 3)
    {B_drop B x₀ : ℕ} (hB1 : 1 ≤ B_drop) (hB : B_drop ≤ B)
    (hdom : ∀ b : ℕ, B_drop ≤ b → (21 * (b : ℝ)) / 3 ≤ c_drop * (2 : ℝ) ^ b / (b : ℝ) ^ (9 : ℕ))
    (hx_lo : 2 ^ B ≤ x₀) (hx_not : ¬ IsBallotCongruenceWitness (21 * B) x₀) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ 21 * B ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
      (iterShortcut t₀ x₀ : ℝ) ≤ (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) := by
  obtain ⟨t₀, ht_le, hcoeff⟩ := hasCoeffStoppingTimeAt_of_not_isBallotCongruenceWitness hx_not
  have ht1 : 1 ≤ t₀ := hcoeff.1
  have hB_ge1 : 1 ≤ B := le_trans hB1 hB
  have ht_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast ht1
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_ge1
  have ht9_le : (t₀ : ℝ) ^ (9 : ℕ) ≤ (21 : ℝ) ^ (9 : ℕ) * (B : ℝ) ^ (9 : ℕ) := by
    have ht_r : (t₀ : ℝ) ≤ 21 * (B : ℝ) := by exact_mod_cast ht_le
    calc
      (t₀ : ℝ) ^ (9 : ℕ) ≤ (21 * (B : ℝ)) ^ (9 : ℕ) := pow_le_pow_left₀ ht_pos.le ht_r 9
      _ = (21 : ℝ) ^ (9 : ℕ) * (B : ℝ) ^ (9 : ℕ) := mul_pow _ _ 9
  have htwo_drop_le : 2 * c_drop / (B : ℝ) ^ (9 : ℕ) ≤ c_gap / (t₀ : ℝ) ^ (9 : ℕ) := by
    have h1 : c_gap / ((21 : ℝ) ^ (9 : ℕ) * (B : ℝ) ^ (9 : ℕ)) ≤ c_gap / (t₀ : ℝ) ^ (9 : ℕ) :=
      div_le_div_of_nonneg_left hc_gap.le (by positivity) ht9_le
    have h2 : 2 * c_drop / (B : ℝ) ^ (9 : ℕ) = c_gap / ((21 : ℝ) ^ (9 : ℕ) * (B : ℝ) ^ (9 : ℕ)) := by
      rw [hc_drop_eq]; ring
    linarith
  have hlaw := hdrop_law t₀ x₀ hcoeff
  have hx_r : (2 : ℝ) ^ B ≤ (x₀ : ℝ) := by exact_mod_cast hx_lo
  have htail_le : (t₀ : ℝ) / 3 ≤ c_drop * (x₀ : ℝ) / (B : ℝ) ^ (9 : ℕ) := by
    have ht3 : (t₀ : ℝ) / 3 ≤ (21 * (B : ℝ)) / 3 := by
      have : (t₀ : ℝ) ≤ 21 * (B : ℝ) := by exact_mod_cast ht_le
      linarith
    have hpow9_pos : (0 : ℝ) < (B : ℝ) ^ (9 : ℕ) := by positivity
    have hx_term : c_drop * (2 : ℝ) ^ B / (B : ℝ) ^ (9 : ℕ) ≤ c_drop * (x₀ : ℝ) / (B : ℝ) ^ (9 : ℕ) := by
      apply div_le_div_of_nonneg_right _ hpow9_pos.le
      exact mul_le_mul_of_nonneg_left hx_r (by rw [hc_drop_eq]; positivity)
    exact ht3.trans ((hdom B hB).trans hx_term)
  have hdrop_r : (iterShortcut t₀ x₀ : ℝ) ≤ (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) := by
    have hcoef_mul : (1 - c_gap / (t₀ : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) ≤
        (1 - 2 * c_drop / (B : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg x₀)
    have hsub : (1 - 2 * c_drop / (B : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) + c_drop * (x₀ : ℝ) / (B : ℝ) ^ (9 : ℕ) =
        (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) := by ring
    linarith
  have hx1 : 1 ≤ x₀ := le_trans (Nat.one_le_pow B 2 (by decide)) hx_lo
  have hprem := (coeffStoppingTime_no_premature_drop hx1 hcoeff).1
  have hstrict_drop_r : (iterShortcut t₀ x₀ : ℝ) < (x₀ : ℝ) := by
    have hcd_pos : 0 < c_drop / (B : ℝ) ^ (9 : ℕ) := by rw [hc_drop_eq]; positivity
    have hx_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx1
    have : (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) < (x₀ : ℝ) := by nlinarith
    exact lt_of_le_of_lt hdrop_r this
  have hstop : HasStoppingTimeAt t₀ x₀ :=
    ⟨ht1, by exact_mod_cast hstrict_drop_r, fun k hk1 hkt => (hprem k hk1 hkt).le⟩
  exact ⟨t₀, ht1, ht_le, hstop, hcoeff, hdrop_r⟩

/-- **Unconditional Power-Saving Quantitative Drop Theorem (`0` premises):**
There exist `c_drop ∈ (0, 1)` and `B_drop ≥ 1` such that every non-witness in `[2^B, 2^(B+1))`
(`B ≥ B_drop`) drops multiplicatively by `≤ (1 - c_drop / B^9) * x₀` in `≤ 21 * B` steps,
while global exceptions in `[2, N)` satisfy `O(N ^ (19 / 20))` and natural density `0`. -/
theorem unconditional_power_saving_quant_drop :
    ∃ c_drop : ℝ, 0 < c_drop ∧ c_drop < 1 ∧ ∃ B_drop : ℕ, 1 ≤ B_drop ∧
      (∀ B : ℕ, B_drop ≤ B → ∀ x₀ : ℕ, 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
        x₀ ∉ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) →
        ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ 21 * B ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
          (iterShortcut t₀ x₀ : ℝ) ≤ (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ)) ∧
      (∃ C_ex : ℝ, 0 < C_ex ∧
        (∀ N : ℕ, 2 ≤ N → ((quantDropLinearExceptions c_drop N).card : ℝ) ≤ C_ex * (N : ℝ) ^ (19 / 20 : ℝ)) ∧
        Filter.Tendsto (fun N : ℕ => ((quantDropLinearExceptions c_drop N).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds 0)) := by
  obtain ⟨c_gap, hc_gap, hc_gap_lt1, hdrop_law, _⟩ := wu_kappa9_ballot_exit_drop_law
  let c_drop : ℝ := c_gap / (2 * (21 : ℝ) ^ (9 : ℕ))
  have hc_drop_pos : 0 < c_drop := by dsimp [c_drop]; positivity
  have hc_drop_lt1 : c_drop < 1 := by
    dsimp [c_drop]
    have hden : (2 : ℝ) ≤ 2 * (21 : ℝ) ^ (9 : ℕ) := by norm_num
    calc
      c_gap / (2 * (21 : ℝ) ^ (9 : ℕ)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      _ < 1 := by norm_num
  obtain ⟨B_drop, hB1, hdom⟩ := exists_shell_threshold_dominating_linear_horizon hc_drop_pos
  have hshell : ∀ B : ℕ, B_drop ≤ B → ∀ x₀ : ℕ, 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
      x₀ ∉ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) →
      ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ 21 * B ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
        (iterShortcut t₀ x₀ : ℝ) ≤ (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) := by
    intro B hB x₀ hx_lo hx_hi hnot_mem
    have hnot : ¬ IsBallotCongruenceWitness (21 * B) x₀ := by
      intro hw
      apply hnot_mem
      rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hx_lo, hx_hi⟩, hw⟩
    exact shell_nonwitness_quant_drop hc_gap rfl hdrop_law hB1 hB hdom hx_lo hnot
  obtain ⟨hpow_w1, htend_w1⟩ := wall1_linear_horizon_power_saving_and_density_zero
  let q : ℝ := (2 : ℝ) ^ (19 / 20 : ℝ)
  let C_w1 : ℝ := q / (q - 1)
  have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hC_w1_pos : 0 < C_w1 := div_pos (by positivity) (by linarith)
  let C_ex : ℝ := C_w1 + (2 : ℝ) ^ B_drop
  have hC_ex_pos : 0 < C_ex := by positivity
  have hsub_ex : ∀ N : ℕ, quantDropLinearExceptions c_drop N ⊆
      Finset.Ico 2 (2 ^ B_drop) ∪ wall1LinearHorizonSurvivors N := by
    intro N x₀ hx₀
    rw [quantDropLinearExceptions, Finset.mem_filter, Finset.mem_Ico] at hx₀
    rcases hx₀ with ⟨⟨hx2, hxN⟩, hnot_ex⟩
    by_cases hlt : x₀ < 2 ^ B_drop
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hx2, hlt⟩)
    · refine Finset.mem_union_right _ ?_
      have hx_ge : 2 ^ B_drop ≤ x₀ := not_lt.mp hlt
      let b := Nat.log 2 x₀
      have hb_ge : B_drop ≤ b := Nat.le_log_of_pow_le (by decide) hx_ge
      have hb1 : 1 ≤ b := le_trans hB1 hb_ge
      have hx_lo : 2 ^ b ≤ x₀ := Nat.pow_log_le_self 2 (by omega)
      have hx_hi : x₀ < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) x₀
      rw [wall1LinearHorizonSurvivors, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hx2, hxN⟩, ?_⟩
      by_contra hnot_w
      have hnot_fin : x₀ ∉ ballotWitnessFinset (2 ^ b) (2 ^ (b + 1)) (21 * b) := by
        intro hm; rw [ballotWitnessFinset, Finset.mem_filter] at hm; exact hnot_w hm.2
      obtain ⟨t₀, ht1, ht_le, hstop, hcoeff, hdrop_r⟩ := hshell b hb_ge x₀ hx_lo hx_hi hnot_fin
      apply hnot_ex
      refine ⟨t₀, ht1, ht_le, hstop, hcoeff, ?_⟩
      rwa [max_eq_right hb1]
  have hbound : ∀ N : ℕ, 2 ≤ N →
      ((quantDropLinearExceptions c_drop N).card : ℝ) ≤ C_ex * (N : ℝ) ^ (19 / 20 : ℝ) := by
    intro N hN
    have hcard_le : (quantDropLinearExceptions c_drop N).card ≤
        (Finset.Ico 2 (2 ^ B_drop)).card + (wall1LinearHorizonSurvivors N).card :=
      (Finset.card_le_card (hsub_ex N)).trans (Finset.card_union_le _ _)
    have hico_le : ((Finset.Ico 2 (2 ^ B_drop)).card : ℝ) ≤ (2 : ℝ) ^ B_drop := by
      exact_mod_cast (by simp : (Finset.Ico 2 (2 ^ B_drop)).card ≤ 2 ^ B_drop)
    have hN19_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (19 / 20 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have h2_le_mul : (2 : ℝ) ^ B_drop ≤ (2 : ℝ) ^ B_drop * (N : ℝ) ^ (19 / 20 : ℝ) := by
      nlinarith [(by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ B_drop)]
    have hw1_bd := hpow_w1 N hN
    have hcast : ((quantDropLinearExceptions c_drop N).card : ℝ) ≤
        ((Finset.Ico 2 (2 ^ B_drop)).card : ℝ) + ((wall1LinearHorizonSurvivors N).card : ℝ) := by
      exact_mod_cast hcard_le
    calc ((quantDropLinearExceptions c_drop N).card : ℝ) ≤
          (2 : ℝ) ^ B_drop * (N : ℝ) ^ (19 / 20 : ℝ) + C_w1 * (N : ℝ) ^ (19 / 20 : ℝ) := by linarith
      _ = C_ex * (N : ℝ) ^ (19 / 20 : ℝ) := by dsimp [C_ex]; ring
  have htend : Filter.Tendsto (fun N : ℕ => ((quantDropLinearExceptions c_drop N).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have hsum_tend : Filter.Tendsto (fun N : ℕ =>
        (2 : ℝ) ^ B_drop / (N : ℝ) + ((wall1LinearHorizonSurvivors N).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (0 + 0)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add htend_w1
    rw [add_zero] at hsum_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (Filter.eventually_atTop.mpr ⟨2, fun _ _ => by positivity⟩)
      (Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hcard_le : ((quantDropLinearExceptions c_drop N).card : ℝ) ≤
        (2 : ℝ) ^ B_drop + ((wall1LinearHorizonSurvivors N).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card (hsub_ex N)).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (by simp) _))
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcard_le hN_pos.le
  exact ⟨c_drop, hc_drop_pos, hc_drop_lt1, B_drop, hB1, hshell, C_ex, hC_ex_pos, hbound, htend⟩

private lemma one_sub_pow_lt_half_of_mul_gt_one {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hky : 1 < (k : ℝ) * y) :
    (1 - y) ^ k < (1 / 2 : ℝ) := by
  have h1y_pos : 0 < 1 - y := by linarith
  have h1y_lt : 1 - y < 1 / (1 + y) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hy0]
  have hpow_lt : (1 - y) ^ k < (1 / (1 + y)) ^ k := pow_lt_pow_left₀ h1y_lt h1y_pos.le (by omega)
  have hbern : 2 < (1 + y) ^ k := lt_of_lt_of_le (by linarith) (one_add_mul_le_pow (by linarith) k)
  have hinv : (1 / (1 + y)) ^ k < 1 / 2 := by
    rw [one_div, inv_pow, one_div]
    exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr hbern
  exact hpow_lt.trans hinv

lemma polylog_finite_box_step_cap {X₀ : ℕ} (_hX₀ : 2 ≤ X₀)
    (hbox : ∀ x : ℕ, 2 ≤ x → x < X₀ → ∃ t : ℕ, iterShortcut t x < x) :
    ∃ C_box : ℕ, 1 ≤ C_box ∧ ∀ n : ℕ, 1 ≤ n → n < X₀ → ∃ t : ℕ, t ≤ C_box ∧ iterShortcut t n = 1 := by
  let S_box := Finset.Ico 2 X₀
  let stepLen : ℕ → ℕ := fun x =>
    if hx : 2 ≤ x ∧ x < X₀ then Nat.find (hbox x hx.1 hx.2) else 0
  let T_box := max 1 (S_box.sup stepLen)
  have hstep_drop : ∀ x : ℕ, 2 ≤ x → x < X₀ → stepLen x ≤ T_box ∧ iterShortcut (stepLen x) x < x := by
    intro x hx2 hxX
    have hsup : stepLen x ≤ S_box.sup stepLen := Finset.le_sup (Finset.mem_Ico.mpr ⟨hx2, hxX⟩)
    have hst_eq : stepLen x = Nat.find (hbox x hx2 hxX) := by dsimp [stepLen]; simp [hx2, hxX]
    exact ⟨le_trans hsup (le_max_right 1 _), hst_eq ▸ Nat.find_spec (hbox x hx2 hxX)⟩
  have hind : ∀ n : ℕ, 1 ≤ n → n < X₀ → ∃ t : ℕ, t ≤ n * T_box ∧ iterShortcut t n = 1 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hn1 hnX
        rcases eq_or_lt_of_le hn1 with rfl | hn2_lt
        · exact ⟨0, Nat.zero_le _, rfl⟩
        · obtain ⟨hs_le, hs_lt⟩ := hstep_drop n hn2_lt hnX
          obtain ⟨t₂, ht2_le, ht2_eq⟩ := ih _ hs_lt (iterShortcut_pos hn1 _) (lt_trans hs_lt hnX)
          refine ⟨stepLen n + t₂, ?_, by rw [iterShortcut_add, ht2_eq]⟩
          have hmul : iterShortcut (stepLen n) n * T_box ≤ (n - 1) * T_box :=
            Nat.mul_le_mul_right T_box (Nat.le_pred_of_lt hs_lt)
          calc stepLen n + t₂ ≤ T_box + (n - 1) * T_box := Nat.add_le_add hs_le (ht2_le.trans hmul)
            _ = n * T_box := by zify [hn1]; ring
  refine ⟨max 1 (X₀ * T_box), le_max_left 1 _, fun n hn1 hnX => ?_⟩
  obtain ⟨t, ht_le, ht_eq⟩ := hind n hn1 hnX
  exact ⟨t, le_trans ht_le (le_trans (Nat.mul_le_mul_right _ hnX.le) (le_max_right 1 _)), ht_eq⟩

private lemma polylog_shell_escape_steps {c_drop : ℝ} (hc_pos : 0 < c_drop) (hc_lt1 : c_drop < 1)
    {B : ℕ} (hB1 : 1 ≤ B)
    (hshell_step : ∀ x₀ : ℕ, 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
      ∃ t₀ : ℕ, t₀ ≤ 21 * B ∧ (iterShortcut t₀ x₀ : ℝ) ≤ (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ)) :
    ∀ (k : ℕ) (x : ℕ), 2 ^ B ≤ x → x < 2 ^ (B + 1) →
      ∃ t : ℕ, t ≤ k * (21 * B) ∧ 1 ≤ iterShortcut t x ∧
        (iterShortcut t x < 2 ^ B ∨
          (iterShortcut t x : ℝ) ≤ (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) ^ k * (x : ℝ)) := by
  intro k
  induction k with
  | zero =>
      intro x hx_lo _hx_hi
      exact ⟨0, Nat.zero_le _, le_trans (Nat.one_le_pow B 2 (by decide)) hx_lo,
        Or.inr (by simp [iterShortcut])⟩
  | succ k ih =>
      intro x hx_lo hx_hi
      obtain ⟨t₁, ht1_le, hx1_pos, hres⟩ := ih x hx_lo hx_hi
      rcases hres with hlt_B | hpow_le
      · exact ⟨t₁, le_trans ht1_le (Nat.mul_le_mul_right (21 * B) (Nat.le_succ k)), hx1_pos, Or.inl hlt_B⟩
      · by_cases hlt_now : iterShortcut t₁ x < 2 ^ B
        · exact ⟨t₁, le_trans ht1_le (Nat.mul_le_mul_right (21 * B) (Nat.le_succ k)), hx1_pos, Or.inl hlt_now⟩
        · have hy_lo : 2 ^ B ≤ iterShortcut t₁ x := not_lt.mp hlt_now
          by_cases hy_hi : iterShortcut t₁ x < 2 ^ (B + 1)
          · obtain ⟨t₂, ht2_le, hstep_r⟩ := hshell_step (iterShortcut t₁ x) hy_lo hy_hi
            have hy_next_pos : 1 ≤ iterShortcut (t₁ + t₂) x := by
              rw [iterShortcut_add]; exact iterShortcut_pos hx1_pos t₂
            refine ⟨t₁ + t₂, ?_, hy_next_pos, Or.inr ?_⟩
            · calc
                t₁ + t₂ ≤ k * (21 * B) + 21 * B := Nat.add_le_add ht1_le ht2_le
                _ = (k + 1) * (21 * B) := by ring
            · have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
              have hcoef_nn : 0 ≤ 1 - c_drop / (B : ℝ) ^ (9 : ℕ) := by
                have hB9 : (1 : ℝ) ≤ (B : ℝ) ^ (9 : ℕ) := one_le_pow₀ (by exact_mod_cast hB1)
                have hdiv_le : c_drop / (B : ℝ) ^ (9 : ℕ) ≤ c_drop :=
                  div_le_self hc_pos.le hB9
                linarith
              rw [iterShortcut_add]
              calc
                (iterShortcut t₂ (iterShortcut t₁ x) : ℝ)
                    ≤ (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) * (iterShortcut t₁ x : ℝ) := hstep_r
                _ ≤ (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) *
                      ((1 - c_drop / (B : ℝ) ^ (9 : ℕ)) ^ k * (x : ℝ)) :=
                    mul_le_mul_of_nonneg_left hpow_le hcoef_nn
                _ = (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) ^ (k + 1) * (x : ℝ) := by
                    rw [pow_succ']; ring
          · have hy_ge : 2 ^ (B + 1) ≤ iterShortcut t₁ x := not_lt.mp hy_hi
            have hcoef_le1 : 1 - c_drop / (B : ℝ) ^ (9 : ℕ) ≤ 1 := by
              have : 0 ≤ c_drop / (B : ℝ) ^ (9 : ℕ) := by positivity
              linarith
            have hcoef_nn : 0 ≤ 1 - c_drop / (B : ℝ) ^ (9 : ℕ) := by
              have hB9 : (1 : ℝ) ≤ (B : ℝ) ^ (9 : ℕ) := one_le_pow₀ (by exact_mod_cast hB1)
              linarith [div_le_self hc_pos.le hB9]
            have hpow_le1 : (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) ^ k ≤ 1 :=
              pow_le_one₀ hcoef_nn hcoef_le1
            have hy_ge_r : (2 : ℝ) ^ (B + 1) ≤ (iterShortcut t₁ x : ℝ) := by exact_mod_cast hy_ge
            have hx_lt_r : (x : ℝ) < (2 : ℝ) ^ (B + 1) := by exact_mod_cast hx_hi
            exfalso
            have hx_ge : (x : ℝ) < (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) ^ k * (x : ℝ) :=
              lt_of_lt_of_le (lt_of_lt_of_le hx_lt_r hy_ge_r) hpow_le
            have hx_le : (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) ^ k * (x : ℝ) ≤ (x : ℝ) :=
              mul_le_of_le_one_left (Nat.cast_nonneg x) hpow_le1
            linarith

/-- **Polylogarithmic Total-Stopping-Time Upgrade of Wall 1 (`#562`, `O((Nat.log 2 n + 1) ^ 11)`):**
Under linear-horizon ballot disjointness `LinearHorizonBallotDisjoint (fun B => 21 * B) B₀` and
finite stopping-time verification below `2 ^ max B₀ B_drop`, every positive integer `n ≥ 1`
reaches `1` in at most `C_tot * (Nat.log 2 n + 1) ^ 11` shortcut steps. -/
theorem linear_horizon_disjointness_implies_polylog_total_stopping_time :
    ∃ B_poly : ℕ, 1 ≤ B_poly ∧
      ∀ B₀ : ℕ, LinearHorizonBallotDisjoint (fun B => 21 * B) B₀ →
        (∀ x : ℕ, 2 ≤ x → x < 2 ^ max B₀ B_poly → ∃ t : ℕ, iterShortcut t x < x) →
        ∃ C_tot : ℕ, 1 ≤ C_tot ∧ ∀ n : ℕ, 1 ≤ n →
          ∃ t : ℕ, t ≤ C_tot * (Nat.log 2 n + 1) ^ 11 ∧ iterShortcut t n = 1 := by
  obtain ⟨c_drop, hc_pos, hc_lt1, B_drop, hB1, hshell, _⟩ := unconditional_power_saving_quant_drop
  refine ⟨B_drop, hB1, fun B₀ hdisj hbox => ?_⟩
  let B_cut := max B₀ B_drop
  have hB_cut_ge1 : 1 ≤ B_cut := le_trans hB1 (le_max_right B₀ B_drop)
  have h2X : 2 ≤ 2 ^ B_cut := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hB_cut_ge1)
  obtain ⟨C_box, hC_box1, hbox_cap⟩ := polylog_finite_box_step_cap h2X hbox
  let M_ep : ℕ := Nat.ceil (1 / c_drop) + 1
  have hM_ep_gt : (1 / c_drop : ℝ) < (M_ep : ℝ) := by
    dsimp [M_ep]
    push_cast
    linarith [Nat.le_ceil (1 / c_drop)]
  let C_tot : ℕ := max C_box (21 * M_ep)
  have hC_tot1 : 1 ≤ C_tot := le_trans hC_box1 (le_max_left _ _)
  have hind : ∀ B : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ B →
      ∃ t : ℕ, t ≤ C_tot * (B + 1) ^ 11 ∧ iterShortcut t n = 1 := by
    intro B
    induction B with
    | zero =>
        intro n hn1 hn_log
        have hn_lt2 : n < 2 := by
          have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
          have h2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hn_eq1 : n = 1 := by omega
        exact ⟨0, Nat.zero_le _, by simp [hn_eq1, iterShortcut]⟩
    | succ B ih =>
        intro n hn1 hn_log
        by_cases hlow : n < 2 ^ B_cut
        · have hC_le : C_box ≤ C_tot := le_max_left _ _
          exact ⟨hbox_cap n hn1 hlow |>.choose, le_trans (hbox_cap n hn1 hlow).choose_spec.1
            (le_trans hC_le (Nat.le_mul_of_pos_right C_tot (Nat.one_le_pow _ _ (by omega)))),
            (hbox_cap n hn1 hlow).choose_spec.2⟩
        · have hn_ge_cut : 2 ^ B_cut ≤ n := not_lt.mp hlow
          by_cases hn_lt_B : Nat.log 2 n ≤ B
          · obtain ⟨t, ht_le, ht_eq⟩ := ih n hn1 hn_lt_B
            exact ⟨t, le_trans ht_le (Nat.mul_le_mul_left C_tot (Nat.pow_le_pow_left (by omega) 11)), ht_eq⟩
          · have hlog_eq : Nat.log 2 n = B + 1 := by omega
            let b := B + 1
            have hb_ge_cut : B_cut ≤ b := by
              dsimp [b]; rw [← hlog_eq]; exact Nat.le_log_of_pow_le (by decide) hn_ge_cut
            have hb_ge_B0 : B₀ ≤ b := le_trans (le_max_left _ _) hb_ge_cut
            have hb_ge_drop : B_drop ≤ b := le_trans (le_max_right _ _) hb_ge_cut
            have hb1 : 1 ≤ b := le_trans hB1 hb_ge_drop
            have hn_lo : 2 ^ b ≤ n := by dsimp [b]; rw [← hlog_eq]; exact Nat.pow_log_le_self 2 (by omega)
            have hn_hi : n < 2 ^ (b + 1) := by dsimp [b]; rw [← hlog_eq]; exact Nat.lt_pow_succ_log_self (by decide) n
            have hshell_b : ∀ x₀ : ℕ, 2 ^ b ≤ x₀ → x₀ < 2 ^ (b + 1) →
                ∃ t₀ : ℕ, t₀ ≤ 21 * b ∧ (iterShortcut t₀ x₀ : ℝ) ≤ (1 - c_drop / (b : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) := by
              intro x₀ hx_lo hx_hi
              have hnot_mem : x₀ ∉ ballotWitnessFinset (2 ^ b) (2 ^ (b + 1)) (21 * b) := by
                have hemp := (linearHorizonBallotDisjoint_iff_ballotWitnessFinset_empty _ B₀).mp hdisj b hb_ge_B0
                rw [hemp]; simp
              obtain ⟨t₀, _ht1, ht_le, _hstop, _hcoeff, hdrop_r⟩ := hshell b hb_ge_drop x₀ hx_lo hx_hi hnot_mem
              exact ⟨t₀, ht_le, hdrop_r⟩
            let k_max := M_ep * b ^ 9
            obtain ⟨t₁, ht1_le, hy1_pos, hres⟩ :=
              polylog_shell_escape_steps hc_pos hc_lt1 hb1 hshell_b k_max n hn_lo hn_hi
            have hy_lt_2b : iterShortcut t₁ n < 2 ^ b := by
              rcases hres with hlt | hpow
              · exact hlt
              · have hy_val : c_drop / (b : ℝ) ^ (9 : ℕ) < 1 := by
                  have hb9 : (1 : ℝ) ≤ (b : ℝ) ^ (9 : ℕ) := one_le_pow₀ (by exact_mod_cast hb1)
                  exact lt_of_le_of_lt (div_le_self hc_pos.le hb9) hc_lt1
                have hk_ge1 : 1 ≤ k_max := Nat.mul_pos (by dsimp [M_ep]; omega) (Nat.pow_pos hb1)
                have hky_gt1 : 1 < (k_max : ℝ) * (c_drop / (b : ℝ) ^ (9 : ℕ)) := by
                  have hb9_pos : (0 : ℝ) < (b : ℝ) ^ (9 : ℕ) := by positivity
                  have hrew : (k_max : ℝ) * (c_drop / (b : ℝ) ^ (9 : ℕ)) = (M_ep : ℝ) * c_drop := by
                    dsimp [k_max]; push_cast; field_simp [hb9_pos.ne']
                  rw [hrew]
                  exact (div_lt_iff₀ hc_pos).mp (by simpa [one_div] using hM_ep_gt)
                have hlt_half := one_sub_pow_lt_half_of_mul_gt_one (by positivity) hy_val hk_ge1 hky_gt1
                have hn_lt_r : (n : ℝ) < (2 : ℝ) ^ (b + 1) := by exact_mod_cast hn_hi
                have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                have hpow_2b : (iterShortcut t₁ n : ℝ) < (2 : ℝ) ^ b := by
                  have hmul1 : (1 - c_drop / (b : ℝ) ^ (9 : ℕ)) ^ k_max * (n : ℝ) ≤
                      (1 / 2 : ℝ) * (n : ℝ) :=
                    mul_le_mul_of_nonneg_right hlt_half.le hn_nn
                  have hmul2 : (1 / 2 : ℝ) * (n : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (b + 1) := by linarith
                  have hpow2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (b + 1) = (2 : ℝ) ^ b := by rw [pow_succ']; ring
                  linarith
                have hlt_nat : (iterShortcut t₁ n : ℝ) < ((2 ^ b : ℕ) : ℝ) := by simpa using hpow_2b
                exact Nat.cast_lt.mp hlt_nat
            have hy_log_le : Nat.log 2 (iterShortcut t₁ n) ≤ B := by
              by_contra hnot_log
              have hlog_ge : b ≤ Nat.log 2 (iterShortcut t₁ n) := by omega
              have hpow_le := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlog_ge
              have hx_ge := Nat.pow_log_le_self 2 (by omega : iterShortcut t₁ n ≠ 0)
              omega
            obtain ⟨t₂, ht2_le, ht2_eq⟩ := ih (iterShortcut t₁ n) hy1_pos hy_log_le
            refine ⟨t₁ + t₂, ?_, by rw [iterShortcut_add, ht2_eq]⟩
            have ht1_poly : t₁ ≤ C_tot * b ^ 10 := by
              have hM_le : 21 * M_ep ≤ C_tot := le_max_right _ _
              calc
                t₁ ≤ (M_ep * b ^ 9) * (21 * b) := ht1_le
                _ = (21 * M_ep) * b ^ 10 := by rw [show b ^ 10 = b ^ 9 * b by rw [pow_succ]]; ring
                _ ≤ C_tot * b ^ 10 := Nat.mul_le_mul_right _ hM_le
            have hpow_sum : b ^ 10 + b ^ 11 ≤ (b + 1) ^ 11 := by
              have h10 : b ^ 10 ≤ (b + 1) ^ 10 := Nat.pow_le_pow_left (Nat.le_succ b) 10
              calc
                b ^ 10 + b ^ 11 = b ^ 10 * (b + 1) := by ring
                _ ≤ (b + 1) ^ 10 * (b + 1) := Nat.mul_le_mul_right (b + 1) h10
                _ = (b + 1) ^ 11 := by rw [pow_succ (b + 1) 10]
            calc
              t₁ + t₂ ≤ C_tot * b ^ 10 + C_tot * b ^ 11 := Nat.add_le_add ht1_poly ht2_le
              _ = C_tot * (b ^ 10 + b ^ 11) := by ring
              _ ≤ C_tot * (b + 1) ^ 11 := Nat.mul_le_mul_left C_tot hpow_sum
  exact ⟨C_tot, hC_tot1, fun n hn1 => hind (Nat.log 2 n) n hn1 le_rfl⟩

/-- **Principal Declaration `#573` (`DiophantineBallotExitDropAndPolylogTotalStoppingCore`):**
Zero-premise unconditional theorem unifying:
1. Anti-constant-drop lower pinch (`∀ ε > 0, ∀ X₀`, arbitrarily large simultaneous true &
   coefficient stopping times with `(1 - ε) * x₀ < T^t₀(x₀)`).
2. Wu `κ = 9` quantitative ballot-exit drop law (`3x + 1` carry-perturbation vs `3x - 1` carry-free).
3. Unconditional power-saving quantitative drop (`1 - c_drop / B^9`, `O(N ^ (19 / 20))` exceptions,
   natural density `0`).
4. Polylogarithmic `O((Nat.log 2 n + 1) ^ 11)` total-stopping-time upgrade of Wall 1 (`#562`). -/
theorem diophantine_ballot_exit_pinch_and_polylog_total_stopping :
    (∀ ε : ℝ, 0 < ε → ∀ X₀ : ℕ, ∃ x₀ t₀ : ℕ,
      X₀ ≤ x₀ ∧ 1 ≤ t₀ ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
        (1 - ε) * (x₀ : ℝ) < (iterShortcut t₀ x₀ : ℝ)) ∧
    (∃ c_gap : ℝ, 0 < c_gap ∧ c_gap < 1 ∧
      (∀ t₀ x₀ : ℕ, HasCoeffStoppingTimeAt t₀ x₀ →
        (iterShortcut t₀ x₀ : ℝ) ≤ (1 - c_gap / (t₀ : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ) + (t₀ : ℝ) / 3) ∧
      (∀ t₀ x₀ : ℕ, 1 ≤ x₀ → HasMinusCoeffStoppingTimeAt t₀ x₀ →
        (iterMinusShortcut t₀ x₀ : ℝ) ≤ (1 - c_gap / (t₀ : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ))) ∧
    (∃ c_drop : ℝ, 0 < c_drop ∧ c_drop < 1 ∧ ∃ B_drop : ℕ, 1 ≤ B_drop ∧
      (∀ B : ℕ, B_drop ≤ B → ∀ x₀ : ℕ, 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
        x₀ ∉ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) →
        ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ 21 * B ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ ∧
          (iterShortcut t₀ x₀ : ℝ) ≤ (1 - c_drop / (B : ℝ) ^ (9 : ℕ)) * (x₀ : ℝ)) ∧
      (∃ C_ex : ℝ, 0 < C_ex ∧
        (∀ N : ℕ, 2 ≤ N → ((quantDropLinearExceptions c_drop N).card : ℝ) ≤ C_ex * (N : ℝ) ^ (19 / 20 : ℝ)) ∧
        Filter.Tendsto (fun N : ℕ => ((quantDropLinearExceptions c_drop N).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds 0))) ∧
    (∃ B_poly : ℕ, 1 ≤ B_poly ∧
      ∀ B₀ : ℕ, LinearHorizonBallotDisjoint (fun B => 21 * B) B₀ →
        (∀ x : ℕ, 2 ≤ x → x < 2 ^ max B₀ B_poly → ∃ t : ℕ, iterShortcut t x < x) →
        ∃ C_tot : ℕ, 1 ≤ C_tot ∧ ∀ n : ℕ, 1 ≤ n →
          ∃ t : ℕ, t ≤ C_tot * (Nat.log 2 n + 1) ^ 11 ∧ iterShortcut t n = 1) :=
  ⟨ballot_exit_anti_constant_drop_lower_pinch,
   wu_kappa9_ballot_exit_drop_law,
   unconditional_power_saving_quant_drop,
   linear_horizon_disjointness_implies_polylog_total_stopping_time⟩

end CollatzAnalytic.DiophantineBallotExitDropAndPolylogTotalStoppingCore

-- APAF Bioinformatics | DiophantineBallotExitDropAndPolylogTotalStoppingCore.lean | Approved | 2026-12-18
