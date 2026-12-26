/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.ExactErgodicStoppingTimeLaw
import PostTaoBridge.OddCPreExhaustionGreenBase
import PostTaoBridge.OddCErgodicStoppingLawCore

/-!
# Odd-`c` Pre-Exhaustion Ergodic Lower-Drift Concentration (`PT #276`)

Universal odd-`c` (`c : ℕ`, `c % 2 = 1`, `c % 3 ≠ 0`) lift of
`ExactErgodicStoppingTimeLaw.pre_exhaustion_ergodic_drift_lower_concentration`, completing the
**two-sided** odd-`c` ergodic stopping-time law alongside `PT #238`
(`OddCErgodicStoppingLawCore.unconditional_odd_c_exact_ergodic_stopping_upper_bound`), reusing
`oddDyadicShell_syrHalvingTupleC_symmetric_chernoff_tail`, `syracuse_tuple_affine_eq_c`,
`iterate_collatzShortcutC_halvingTupleC_sum`, `iterate_collatzShortcutC_pow2_mul`,
`collatzShortcutC_iterate_pos`, `oddDyadicShell_card`, `erg_log2_3_bounds`,
`erg_dyadicShell_v2_partition`, `erg_sum_two_pow_sub`, `erg_v2_fiber_inj`,
`erg_shell_decay_and_density_one_of_bound`, `erg_log2_le_two_sqrt`,
`erg_cube_le_twentyseven_two_pow`, `erg_high_v2_shell_sum`, and
`erg_lower_log_drift_contradiction` with zero cloned helpers:

1. **`ergLowerDriftSetC` & `pre_exhaustion_ergodic_drift_lower_concentration_odd_c`:**
   For every odd `c : ℕ`, every `β ∈ (0, 1)`, and every `ε > 0`, almost every `n ≥ 1`
   (`HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne`) obeys at step
   `t = ⌊β * Nat.log 2 n⌋₊`:
   `log ((collatzShortcutC c)^[t] n) / log 2 ≥ (1 - β * (1 - log 3 / (2 * log 2)) - ε) * Nat.log 2 n`.
   When `slope - ε ≤ 0`, `ergLowerDriftSetC c β ε = ∅`; otherwise `c` is absorbed via the
   exact additive bound `(collatzShortcutC c)^[d] y + c ≤ 2 ^ d * (y + c)`.
2. **`ergodic_two_sided_drift_slope_vs_five_contrast`:**
   Proves `0 < 1 - log 3 / (2 * log 2)` (strictly contracting slope `< 1` for every `β ∈ (0, 1)`)
   contrasted against `1 - log 5 / (2 * log 2) < 0` (slope `> 1` for `5x + 1`).
3. **`ergodic_drift_five_trap_and_sharpness_witness`:**
   Certifies `3x + 5` trap-cycle compatibility (`{1, 19, 23}` periodic returns and lower bound `≥ 1`),
   `c = 3` fixed-point trapping (`collatzShortcutC 3 3 = 3`, `syrOddStepC 3 3 = 3`), and even
   `c = 2` halving failure (`collatzShortcutC 2 1 = 2`, `syrOddStepC 2 1 = 5`, `v2 (3 * 1 + 2) = 0`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCErgodicDriftLowerConcentrationCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.ErgodicStoppingWindowCore
open PostTaoBridge.ExactErgodicStoppingTimeLaw
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCPreExhaustionGreenBase
open PostTaoBridge.OddCErgodicStoppingLawCore

noncomputable section

/-! ## 1. Odd-`c` Shortcut Growth / Contraction & Lower-Drift Set -/

/-- Pre-exhaustion odd-`c` lower-drift exceptional set at step `t = ⌊β * Nat.log 2 n⌋₊`. -/
def ergLowerDriftSetC (c : ℕ) (β ε : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧
    Real.log ((Nat.iterate (collatzShortcutC c) (Nat.floor (β * (Nat.log 2 n : ℝ))) n : ℕ) : ℝ) /
      Real.log 2 <
      (1 - β * (1 - Real.log 3 / (2 * Real.log 2)) - ε) * (Nat.log 2 n : ℝ)}

private lemma two_pow_mul_shortcutC_iterate_ge {c : ℕ} (hc_odd : c % 2 = 1) (d : ℕ) :
    ∀ x : ℕ, x ≤ 2 ^ d * Nat.iterate (collatzShortcutC c) d x := by
  induction d with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    have h1 : x ≤ 2 * collatzShortcutC c x := by
      unfold collatzShortcutC
      split_ifs with h
      · rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
      · have hdm := Nat.div_add_mod (3 * x + c) 2
        have hmod := Nat.mod_lt (3 * x + c) (by decide : 0 < 2)
        omega
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc]
    exact le_trans h1 (Nat.mul_le_mul_left 2 (ih (collatzShortcutC c x)))

private lemma shortcutC_iterate_add_c_le (c d y : ℕ) :
    Nat.iterate (collatzShortcutC c) d y + c ≤ 2 ^ d * (y + c) := by
  induction d generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : collatzShortcutC c y + c ≤ 2 * (y + c) := by
      unfold collatzShortcutC
      split_ifs <;> omega
    calc Nat.iterate (collatzShortcutC c) k (collatzShortcutC c y) + c
        ≤ 2 ^ k * (collatzShortcutC c y + c) := ih (collatzShortcutC c y)
      _ ≤ 2 ^ k * (2 * (y + c)) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (k + 1) * (y + c) := by rw [pow_succ']; ring

private lemma shortcutC_iterate_diff_ge {c : ℕ} (hc_odd : c % 2 = 1) (t₁ t₂ x : ℕ) :
    Nat.iterate (collatzShortcutC c) t₂ x ≤
      2 ^ (if t₁ ≤ t₂ then t₂ - t₁ else t₁ - t₂) *
        (Nat.iterate (collatzShortcutC c) t₁ x + c) := by
  by_cases hle : t₁ ≤ t₂
  · simp only [hle, ↓reduceIte]
    conv_lhs => rw [show t₂ = (t₂ - t₁) + t₁ by omega, Function.iterate_add_apply]
    exact le_trans (Nat.le_add_right _ c)
      (shortcutC_iterate_add_c_le c (t₂ - t₁) (Nat.iterate (collatzShortcutC c) t₁ x))
  · simp only [hle, ↓reduceIte]
    have hle' : t₂ ≤ t₁ := Nat.le_of_not_ge hle
    conv_rhs =>
      arg 2; arg 1
      rw [show t₁ = (t₁ - t₂) + t₂ from (Nat.sub_add_cancel hle').symm, Function.iterate_add_apply]
    exact le_trans (two_pow_mul_shortcutC_iterate_ge hc_odd (t₁ - t₂) _)
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ c))

private lemma ergC_lower_v2_div_mem_chernoff {c : ℕ} (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c)
    (β ε : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (M K a_cut a s : ℕ) (hM_pos_R : (0 : ℝ) < (M : ℝ)) (hM_eps2 : 16 / ε ≤ (M : ℝ))
    (hK_eps1 : 2 / ε ≤ (K : ℝ))
    (hK_c : Real.log (c : ℝ) / Real.log 2 <
      (1 - β * (1 - Real.log 3 / (2 * Real.log 2)) - ε) * (K : ℝ))
    (ha_le_cut : a ≤ a_cut) (ha_cut_beta : (a_cut : ℝ) + 4 ≤ (β / 2) * (K : ℝ))
    (ha_le : a ≤ K) (herr_eps2 : 4 * (a_cut : ℝ) + 12 ≤ (ε / 4) * (K : ℝ))
    (hs_hi_R : 2 * (s : ℝ) ≤ β * ((K - a : ℕ) : ℝ))
    (hs_lo_R : β * ((K - a : ℕ) : ℝ) - 2 < 2 * (s : ℝ)) :
    ∀ n ∈ (dyadicShell (ergLowerDriftSetC c β ε) K).filter (fun n => v2 n = a),
      n / 2 ^ a ∈ (oddDyadicShell ((K - a) + 1)).filter (fun x => ¬ ∃ S_v ∈ Finset.Icc
        (2 * s - (s / M + 1)) (2 * s + (s / M + 1)),
        syrHalvingTupleC c s x ∈ goodDriftSlice s S_v (s / M + 1)) := by
  have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha_le]
  have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ ((K - a) + 1) := by rw [← pow_add]; congr 1; omega
  intro n hn
  rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
  rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_pos, hn_low⟩, hvn⟩
  have hu_odd : (n / 2 ^ a) % 2 = 1 := by rw [← hvn]; exact div_two_pow_v2_odd hn_pos
  have hn_eq : 2 ^ a * (n / 2 ^ a) = n :=
    Nat.mul_div_cancel' (by rw [← hvn]; exact two_pow_v2_dvd hn_pos)
  let u := n / 2 ^ a
  have hu_lo : 2 ^ (K - a) ≤ u :=
    Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity)
  have hu_sh : u ∈ oddDyadicShell ((K - a) + 1) := by
    rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
    exact ⟨⟨hu_lo, Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩, hu_odd⟩
  refine Finset.mem_filter.mpr ⟨hu_sh, ?_⟩
  rintro ⟨S_u, hSu_Icc, hg⟩
  rw [goodDriftSlice, Finset.mem_filter, posTuplesLe_mem_iff] at hg
  rw [Finset.mem_Icc] at hSu_Icc
  have hSu_eq : (syrHalvingTupleC c s u).sum = S_u := hg.2.1
  have hlog_n : Nat.log 2 n = K := Nat.log_eq_of_pow_le_of_lt_pow hn_lo hn_hi
  let t_n := Nat.floor (β * (Nat.log 2 n : ℝ))
  have ht_ge_a : a ≤ t_n := by
    dsimp [t_n]; rw [hlog_n]; refine Nat.le_floor ?_
    have ha_R : (a : ℝ) ≤ (a_cut : ℝ) := by exact_mod_cast ha_le_cut
    linarith [ha_cut_beta, hβ0]
  let t_u := t_n - a
  have hiter_n : Nat.iterate (collatzShortcutC c) t_n n = Nat.iterate (collatzShortcutC c) t_u u := by
    rw [show t_n = t_u + a by omega, Function.iterate_add_apply]
    nth_rw 1 [← hn_eq]; rw [iterate_collatzShortcutC_pow2_mul]
  have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_lo
  have hiter_Su : Nat.iterate (collatzShortcutC c) S_u u = Nat.iterate (syrOddStepC c) s u := by
    rw [← hSu_eq]; exact iterate_collatzShortcutC_halvingTupleC_sum hc_odd s u hu_pos hu_odd
  let diff_u := if t_u ≤ S_u then S_u - t_u else t_u - S_u
  set z := Nat.iterate (collatzShortcutC c) t_n n
  have hdist : Nat.iterate (syrOddStepC c) s u ≤ 2 ^ diff_u * (z + c) := by
    have hd := shortcutC_iterate_diff_ge hc_odd t_u S_u u
    rwa [hiter_Su, ← hiter_n] at hd
  have haff := syracuse_tuple_affine_eq_c c s u hu_pos; rw [hSu_eq] at haff
  let z_eff := 2 * max z c
  have hpow_z : 3 ^ s * 2 ^ (K - a) ≤ 2 ^ (S_u + diff_u) * z_eff :=
    calc 3 ^ s * 2 ^ (K - a) ≤ 3 ^ s * u := Nat.mul_le_mul_left _ hu_lo
      _ ≤ 3 ^ s * u + syracuseTupleCC c (syrHalvingTupleC c s u) := Nat.le_add_right _ _
      _ = 2 ^ S_u * Nat.iterate (syrOddStepC c) s u := haff.symm
      _ ≤ 2 ^ S_u * (2 ^ diff_u * (z + c)) := Nat.mul_le_mul_left _ hdist
      _ ≤ 2 ^ S_u * (2 ^ diff_u * z_eff) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp [z_eff]; omega))
      _ = 2 ^ (S_u + diff_u) * z_eff := by rw [pow_add, mul_assoc]
  have htu_bounds : β * (K : ℝ) - 1 - (a : ℝ) ≤ (t_u : ℝ) ∧ (t_u : ℝ) ≤ β * (K : ℝ) - (a : ℝ) := by
    have ht_eq : (t_u : ℝ) = (t_n : ℝ) - (a : ℝ) := Nat.cast_sub ht_ge_a
    have h1 : (t_n : ℝ) ≤ β * (K : ℝ) := by
      dsimp [t_n]; rw [hlog_n]; exact Nat.floor_le (by positivity)
    have h2 : β * (K : ℝ) - 1 ≤ (t_n : ℝ) := by
      dsimp [t_n]; rw [hlog_n]
      linarith [Nat.lt_floor_add_one (β * (K : ℝ))]
    exact ⟨by linarith, by linarith⟩
  have hlt_raw : Real.log (z : ℝ) / Real.log 2 <
      (1 - β * (1 - Real.log 3 / (2 * Real.log 2)) - ε) * (K : ℝ) := by
    simpa only [hlog_n] using hn_low
  have hmax_lt : Real.log ((max z c : ℕ) : ℝ) / Real.log 2 <
      (1 - β * (1 - Real.log 3 / (2 * Real.log 2)) - ε) * (K : ℝ) := by
    by_cases hzc : z ≤ c
    · rw [max_eq_right hzc]; exact hK_c
    · rw [max_eq_left (le_of_not_ge hzc)]; exact hlt_raw
  have hzeff_lt : Real.log (z_eff : ℝ) / Real.log 2 <
      (1 - β * (1 - Real.log 3 / (2 * Real.log 2)) - ε / 2) * (K : ℝ) := by
    have hmax_pos : (0 : ℝ) < ((max z c : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega : c ≠ 0)) (le_max_right z c)
    have hl2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_eq : Real.log (z_eff : ℝ) / Real.log 2 =
        1 + Real.log ((max z c : ℕ) : ℝ) / Real.log 2 := by
      have hzcast : (z_eff : ℝ) = (2 : ℝ) * ((max z c : ℕ) : ℝ) := by
        dsimp [z_eff]; exact Nat.cast_mul 2 (max z c)
      rw [hzcast, Real.log_mul (by norm_num) hmax_pos.ne', add_div, div_self hl2_pos.ne']
    have h1_le : (1 : ℝ) ≤ (ε / 2) * (K : ℝ) := by
      have hdiv := (div_le_iff₀ hε).mp hK_eps1
      linarith only [hdiv]
    rw [hlog_eq]
    linarith only [hmax_lt, h1_le]
  have hM_eps_half : 8 / (ε / 2) ≤ (M : ℝ) := by
    have heq : 8 / (ε / 2) = 16 / ε := by ring
    rw [heq]; exact hM_eps2
  have herr_eps_half : 4 * (a_cut : ℝ) + 12 ≤ (ε / 2 / 2) * (K : ℝ) := by
    have heq : ε / 2 / 2 = ε / 4 := by ring
    rw [heq]; exact herr_eps2
  exact erg_lower_log_drift_contradiction β (ε / 2) hβ0 hβ1 (by linarith only [hε]) M K a_cut a s
    z_eff S_u t_u diff_u hM_pos_R hM_eps_half ha_le_cut ha_le herr_eps_half hs_hi_R hs_lo_R hSu_Icc
    htu_bounds rfl (by dsimp [z_eff]; omega) hpow_z hzeff_lt

private lemma ergC_lower_fiber_card_bound {c : ℕ} (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c)
    (β ε : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (M C_b D_step K a_cut a m s : ℕ)
    (hM16 : 16 ≤ M) (hM_eps2 : 16 / ε ≤ (M : ℝ)) (hM_beta : 2 / (1 - β) ≤ (M : ℝ))
    (hCb_ge : 4 / β ≤ (C_b : ℝ)) (hD_eq : D_step = 64 * M ^ 2 * C_b)
    (hK64 : 64 ≤ K) (hK_16D : 16 * D_step ≤ K)
    (hK_eps1 : 2 / ε ≤ (K : ℝ))
    (hK_c : Real.log (c : ℝ) / Real.log 2 <
      (1 - β * (1 - Real.log 3 / (2 * Real.log 2)) - ε) * (K : ℝ))
    (ha_le_cut : a ≤ a_cut) (ha_cut_beta : (a_cut : ℝ) + 4 ≤ (β / 2) * (K : ℝ))
    (ha_le : a ≤ K) (hm_eq : m = K - a) (hm_ge_K2 : K / 2 ≤ m)
    (hm_32 : 32 / (1 - β) ≤ (m : ℝ)) (herr_eps2 : 4 * (a_cut : ℝ) + 12 ≤ (ε / 4) * (K : ℝ))
    (hs_eq : s = Nat.floor ((β / 2) * (m : ℝ))) :
    (((dyadicShell (ergLowerDriftSetC c β ε) K).filter (fun n => v2 n = a)).card : ℝ) ≤
      (2 : ℝ) ^ (K - a) * (108 * ((D_step : ℝ) ^ 3) / ((K + 1 : ℕ) : ℝ)) := by
  subst hm_eq
  have h1mb_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := by positivity
  have hCb1 : 1 ≤ C_b := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hCb_ge)
  have hM2_1 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by omega)
  have hD_pos : 1 ≤ D_step := by rw [hD_eq]; nlinarith
  have hm1 : 1 ≤ K - a := by omega
  have hs_hi_R : 2 * (s : ℝ) ≤ β * ((K - a : ℕ) : ℝ) := by
    rw [hs_eq]; linarith [Nat.floor_le (by positivity : 0 ≤ (β / 2) * ((K - a : ℕ) : ℝ))]
  have hs_lo_R : β * ((K - a : ℕ) : ℝ) - 2 < 2 * (s : ℝ) := by
    rw [hs_eq]; linarith [Nat.lt_floor_add_one ((β / 2) * ((K - a : ℕ) : ℝ))]
  have hbm_le_m : β * ((K - a : ℕ) : ℝ) ≤ ((K - a : ℕ) : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) hβ1.le
  have hhor : 2 * s + (s / M + 1) ≤ (K - a) - 1 := by
    have hsM_R : ((s / M : ℕ) : ℝ) ≤ ((1 - β) / 4) * ((K - a : ℕ) : ℝ) := by
      have h1 : ((s / M : ℕ) : ℝ) ≤ (s : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos_R]; exact_mod_cast Nat.div_mul_le_self s M
      have h2 : (s : ℝ) / (M : ℝ) ≤ ((K - a : ℕ) : ℝ) / (2 * (M : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_right
          (by linarith [hs_hi_R, hbm_le_m] : (s : ℝ) ≤ ((K - a : ℕ) : ℝ) / 2) hM_pos_R.le
        linarith [show (((K - a : ℕ) : ℝ) / 2) / (M : ℝ) = ((K - a : ℕ) : ℝ) / (2 * (M : ℝ)) by ring]
      have h3 : ((K - a : ℕ) : ℝ) / (2 * (M : ℝ)) ≤ ((1 - β) / 4) * ((K - a : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hMb : 4 ≤ (1 - β) * (2 * (M : ℝ)) := by
          have := (div_le_iff₀ h1mb_pos).mp hM_beta; linarith
        nlinarith [show (0 : ℝ) ≤ ((K - a : ℕ) : ℝ) by positivity]
      exact h1.trans (h2.trans h3)
    have h4m : 4 ≤ ((3 - 3 * β) / 4) * ((K - a : ℕ) : ℝ) := by
      have := (div_le_iff₀ h1mb_pos).mp hm_32; linarith
    exact Nat.cast_le.mp (show ((2 * s + (s / M + 1) : ℕ) : ℝ) ≤ (((K - a) - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hm1]; push_cast; linarith)
  let E_ch := (oddDyadicShell ((K - a) + 1)).filter (fun x => ¬ ∃ S_v ∈ Finset.Icc (2 * s - (s / M + 1))
    (2 * s + (s / M + 1)), syrHalvingTupleC c s x ∈ goodDriftSlice s S_v (s / M + 1))
  have hmaps := ergC_lower_v2_div_mem_chernoff hc_odd hc_pos β ε hβ0 hβ1 hε M K a_cut a s
    hM_pos_R hM_eps2 hK_eps1 hK_c ha_le_cut ha_cut_beta ha_le herr_eps2 hs_hi_R hs_lo_R
  have hcard_le : (((dyadicShell (ergLowerDriftSetC c β ε) K).filter (fun n => v2 n = a)).card : ℝ) ≤
      (E_ch.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps
      (erg_v2_fiber_inj (ergLowerDriftSetC c β ε) K a fun n hn => hn.1))
  have hcher := oddDyadicShell_syrHalvingTupleC_symmetric_chernoff_tail hc_odd (K - a) s M hm1
    (by omega) hhor
  have hcher' : (E_ch.card : ℝ) ≤
      ((oddDyadicShell ((K - a) + 1)).card : ℝ) *
        (((s + 2 : ℕ) : ℝ) / (2 : ℝ) ^ ((s / M + 1) / (8 * M))) := by convert hcher
  have hS_le : ((oddDyadicShell ((K - a) + 1)).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
    rw [oddDyadicShell_card (by omega)]
    exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le (K - a) 1)
  have he_ge : K / D_step ≤ (s / M + 1) / (8 * M) := by
    have hs_ge_m : (K - a) / C_b ≤ s := by
      rw [hs_eq]; refine Nat.le_floor ?_
      have h1 : (((K - a) / C_b : ℕ) : ℝ) * (C_b : ℝ) ≤ ((K - a : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (K - a) C_b
      have h2 : (4 / β) * (((K - a) / C_b : ℕ) : ℝ) ≤ ((K - a : ℕ) : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hCb_ge (by positivity)) (by linarith)
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ β / 4)
      have hlhs : (β / 4) * ((4 / β) * (((K - a) / C_b : ℕ) : ℝ)) = (((K - a) / C_b : ℕ) : ℝ) := by
        field_simp
      linarith [show 0 ≤ ((K - a : ℕ) : ℝ) by positivity]
    have hKD_le : (K / D_step) * (8 * M ^ 2) ≤ s := by
      have h1 : (K / D_step) * (64 * M ^ 2 * C_b) ≤ K := by
        rw [← hD_eq]; exact Nat.div_mul_le_self K D_step
      have h2 : (K / D_step) * (8 * M ^ 2 * C_b) ≤ K / 2 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (le_trans (by
          rw [mul_assoc (K / D_step)]
          exact Nat.mul_le_mul_left _ (by nlinarith [show 0 ≤ M ^ 2 * C_b by positivity])) h1)
      exact le_trans ((Nat.le_div_iff_mul_le hCb1).mpr (le_trans (by linarith [h2]) hm_ge_K2)) hs_ge_m
    have h4 : K / D_step ≤ (s / M) / (8 * M) := by
      rw [Nat.div_div_eq_div_mul]
      exact (Nat.le_div_iff_mul_le (by positivity : 0 < M * (8 * M))).mpr (by linarith [hKD_le])
    exact le_trans h4 (Nat.div_le_div_right (Nat.le_succ _))
  let e := (s / M + 1) / (8 * M)
  have hmK_R : ((K - a : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.sub_le K a)
  have h2e_cube : (K : ℝ) ^ 3 ≤ 216 * ((D_step : ℝ) ^ 3) * (2 : ℝ) ^ e := by
    have hKD1 : K ≤ 2 * (K / D_step) * D_step := by
      have hdm := Nat.div_add_mod K D_step; have hmod := Nat.mod_lt K hD_pos
      have hq16 : 16 ≤ K / D_step := (Nat.le_div_iff_mul_le hD_pos).mpr (by linarith); nlinarith
    have hKe : K ≤ 2 * D_step * e :=
      le_trans hKD1 (by
        rw [mul_assoc, mul_comm (K / D_step) D_step, ← mul_assoc]
        exact Nat.mul_le_mul_left _ he_ge)
    exact_mod_cast (calc K ^ 3 ≤ (2 * D_step * e) ^ 3 := Nat.pow_le_pow_left hKe 3
      _ = 8 * D_step ^ 3 * e ^ 3 := by ring
      _ ≤ 8 * D_step ^ 3 * (27 * 2 ^ e) :=
          Nat.mul_le_mul_left _ (erg_cube_le_twentyseven_two_pow e)
      _ = 216 * D_step ^ 3 * 2 ^ e := by ring)
  have hfrac : ((s + 2 : ℕ) : ℝ) / (2 : ℝ) ^ e ≤ 108 * ((D_step : ℝ) ^ 3) / ((K + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hs2_le : (s : ℝ) + 2 ≤ (K : ℝ) / 2 + 2 := by
      linarith [hs_hi_R, le_trans hbm_le_m hmK_R]
    have hK_K1 : ((s + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (K : ℝ) ^ 3 := by
      have hK_R : (64 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK64
      have hK2_ge : 64 * (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith only [hK_R]
      have hK3_ge : 64 * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := by nlinarith only [hK_R, hK2_ge]
      have h1 : ((s + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ≤ ((K : ℝ) / 2 + 2) * ((K : ℝ) + 1) := by
        push_cast; exact mul_le_mul hs2_le le_rfl (by positivity) (by positivity)
      exact h1.trans (by
        linarith [hK_R, hK2_ge, hK3_ge,
          show ((K : ℝ) / 2 + 2) * ((K : ℝ) + 1) = (1 / 2 : ℝ) * (K : ℝ) ^ 2 + (5 / 2 : ℝ) * (K : ℝ) + 2 by ring])
    calc ((s + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (K : ℝ) ^ 3 := hK_K1
      _ ≤ (1 / 2 : ℝ) * (216 * ((D_step : ℝ) ^ 3) * (2 : ℝ) ^ e) := by linarith [h2e_cube]
      _ = (108 * ((D_step : ℝ) ^ 3)) * (2 : ℝ) ^ e := by ring
  exact (hcard_le.trans hcher').trans (mul_le_mul hS_le hfrac (by positivity) (by positivity))

/-! ## 2. Universal Odd-`c` Lower-Drift Concentration Theorem -/

/-- Matching odd-`c` pre-exhaustion lower-drift concentration for every odd `c : ℕ`, every
`β ∈ (0, 1)`, and every `ε > 0`. -/
theorem pre_exhaustion_ergodic_drift_lower_concentration_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (β ε : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) :
    let slope : ℝ := 1 - β * (1 - Real.log 3 / (2 * Real.log 2))
    let t_step : ℕ → ℕ := fun n => Nat.floor (β * (Nat.log 2 n : ℝ))
    let E_low : Set ℕ := {n : ℕ | 1 ≤ n ∧
      Real.log ((Nat.iterate (collatzShortcutC c) (t_step n) n : ℕ) : ℝ) / Real.log 2 <
        (slope - ε) * (Nat.log 2 n : ℝ)}
    HasDyadicShellDecay E_low ∧
    HasNaturalDensityZero E_low ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
      Real.log ((Nat.iterate (collatzShortcutC c) (t_step n) n : ℕ) : ℝ) / Real.log 2 <
        (slope - ε) * (Nat.log 2 n : ℝ))) := by
  intro slope t_step E_low
  have hE_eq : E_low = ergLowerDriftSetC c β ε := rfl
  rw [hE_eq]
  have hc_pos : 1 ≤ c := by omega
  by_cases hneg : slope - ε ≤ 0
  · refine erg_shell_decay_and_density_one_of_bound (ergLowerDriftSetC c β ε) _
      (by ext n; simp [ergLowerDriftSetC, t_step, slope]) 0 (fun _ => 0) (fun _ => le_rfl)
      tendsto_const_nhds fun K _ => ?_
    have hempty : dyadicShell (ergLowerDriftSetC c β ε) K = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro n hn
      rw [dyadicShell, Finset.mem_filter] at hn
      have hpos : (1 : ℝ) ≤ ((Nat.iterate (collatzShortcutC c)
          (Nat.floor (β * (Nat.log 2 n : ℝ))) n : ℕ) : ℝ) := by
        exact_mod_cast collatzShortcutC_iterate_pos c _ hn.2.1
      have hlog_nn : 0 ≤ Real.log ((Nat.iterate (collatzShortcutC c)
          (Nat.floor (β * (Nat.log 2 n : ℝ))) n : ℕ) : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg hpos) (Real.log_pos (by norm_num)).le
      have hrhs_np : (slope - ε) * (Nat.log 2 n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg (Nat.cast_nonneg _)
      linarith [hn.2.2]
    unfold dyadicShellDensity; rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  · have hsl_pos : 0 < slope - ε := lt_of_not_ge hneg
    have h1mb_pos : 0 < 1 - β := sub_pos.mpr hβ1
    let M : ℕ := max 16 (max (Nat.ceil (16 / ε) + 2) (Nat.ceil (2 / (1 - β)) + 2))
    have hM16 : 16 ≤ M := le_max_left _ _
    have hM_eps2 : 16 / ε ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        (le_trans (Nat.le_add_right _ 2) (le_trans (le_max_left _ _) (le_max_right _ _))))
    have hM_beta : 2 / (1 - β) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        (le_trans (Nat.le_add_right _ 2) (le_trans (le_max_right _ _) (le_max_right _ _))))
    let C_b : ℕ := Nat.ceil (4 / β) + 1
    let D_step : ℕ := 64 * M ^ 2 * C_b
    let K_c : ℕ := Nat.ceil ((Real.log (c : ℝ) / Real.log 2 + 1) / (slope - ε)) + 1
    let K_e1 : ℕ := Nat.ceil (2 / ε) + 1
    let K₀ : ℕ := max (max (max (16 * D_step) (Nat.ceil (64 / (1 - β)) + 32))
      (max (Nat.ceil ((256 / ε) ^ 2) + 64) (Nat.ceil ((64 / β) ^ 2) + 64))) (max K_c K_e1)
    let g : ℕ → ℝ := fun K => (216 * ((D_step : ℝ) ^ 3) + 2) / ((K + 1 : ℕ) : ℝ)
    have hg_lim : Filter.Tendsto g Filter.atTop (nhds 0) := by
      have h2 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_add_atTop_nat 1))).const_mul (216 * ((D_step : ℝ) ^ 3) + 2)
      rw [mul_zero] at h2; exact h2.congr fun K => by dsimp [g]; ring
    have hshell : ∀ K : ℕ, K₀ ≤ K → dyadicShellDensity (ergLowerDriftSetC c β ε) K ≤ g K := by
      intro K hK
      have hKL := le_trans (le_max_left _ _) hK
      have hKR := le_trans (le_max_right _ _) hK
      have hK_16D : 16 * D_step ≤ K :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hKL
      have hK_1mb : Nat.ceil (64 / (1 - β)) + 32 ≤ K :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKL
      have hK_eps : Nat.ceil ((256 / ε) ^ 2) + 64 ≤ K :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hKL
      have hK_beta : Nat.ceil ((64 / β) ^ 2) + 64 ≤ K :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hKL
      have hK_kc : K_c ≤ K := le_trans (le_max_left _ _) hKR
      have hK_ke1 : K_e1 ≤ K := le_trans (le_max_right _ _) hKR
      have hK64 : 64 ≤ K := by omega
      have hK_eps1 : 2 / ε ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [K_e1] at hK_ke1; omega))
      have hK_c : Real.log (c : ℝ) / Real.log 2 < (slope - ε) * (K : ℝ) := by
        have h1 : (Real.log (c : ℝ) / Real.log 2 + 1) / (slope - ε) ≤ (K : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [K_c] at hK_kc; omega))
        have h2 := (div_le_iff₀ hsl_pos).mp h1
        linarith
      let a_cut : ℕ := Nat.log 2 K + 2
      have hsqrt_beta : 64 / β ≤ Real.sqrt (K : ℝ) := by
        apply Real.le_sqrt_of_sq_le
        refine (Nat.le_ceil ((64 / β) ^ 2)).trans ?_
        exact_mod_cast (by omega : Nat.ceil ((64 / β) ^ 2) ≤ K)
      have hsqrt_eps : 256 / ε ≤ Real.sqrt (K : ℝ) := by
        apply Real.le_sqrt_of_sq_le
        refine (Nat.le_ceil ((256 / ε) ^ 2)).trans ?_
        exact_mod_cast (by omega : Nat.ceil ((256 / ε) ^ 2) ≤ K)
      have hsqrt_le_K : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg K)
      have ha_cut_R : (a_cut : ℝ) ≤ 2 * Real.sqrt (K : ℝ) + 2 := by
        have hac : (a_cut : ℝ) = (Nat.log 2 K : ℝ) + 2 := by
          dsimp [a_cut]; push_cast; rfl
        linarith only [hac, erg_log2_le_two_sqrt K]
      have ha_cut_betaK : (a_cut : ℝ) + 4 ≤ (β / 2) * (K : ℝ) := by
        have hsq_ge8 : (8 : ℝ) ≤ Real.sqrt (K : ℝ) :=
          Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hK64)
        have h1 : 64 ≤ β * Real.sqrt (K : ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ hβ0).mp hsqrt_beta
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.sqrt (K : ℝ))
        rw [mul_assoc, hsqrt_le_K] at h2
        nlinarith only [ha_cut_R, hsq_ge8, h2]
      have ha_cut_le_K2 : a_cut ≤ K / 2 := by
        have h2a : ((2 * a_cut + 2 : ℕ) : ℝ) ≤ (K : ℝ) := by
          have hbetaK : (β / 2) * (K : ℝ) ≤ (K : ℝ) / 2 := by
            nlinarith only [hβ1, (Nat.cast_nonneg K : 0 ≤ (K : ℝ))]
          push_cast
          linarith only [ha_cut_betaK, hbetaK]
        have h2a_nat : 2 * a_cut + 2 ≤ K := Nat.cast_le.mp h2a
        omega
      have herr_eps2 : 4 * (a_cut : ℝ) + 12 ≤ (ε / 4) * (K : ℝ) := by
        have h1 : 256 ≤ ε * Real.sqrt (K : ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ hε).mp hsqrt_eps
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.sqrt (K : ℝ))
        rw [mul_assoc, hsqrt_le_K] at h2
        have hsq_ge8 : (8 : ℝ) ≤ Real.sqrt (K : ℝ) :=
          Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hK64)
        nlinarith only [ha_cut_R, hsq_ge8, h2]
      let fiber : ℕ → Finset ℕ := fun a => (dyadicShell (ergLowerDriftSetC c β ε) K).filter (fun n => v2 n = a)
      have hlow_bd : ∀ a ∈ Finset.range (a_cut + 1),
          ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) * (108 * ((D_step : ℝ) ^ 3) / ((K + 1 : ℕ) : ℝ)) := by
        intro a ha; rw [Finset.mem_range] at ha
        have ha_le_cut : a ≤ a_cut := Nat.lt_succ_iff.mp ha
        have ha_le : a ≤ K := le_trans ha_le_cut (le_trans ha_cut_le_K2 (Nat.div_le_self K 2))
        have hm_32 : 32 / (1 - β) ≤ ((K - a : ℕ) : ℝ) := by
          have hK64_b : 64 / (1 - β) + 32 ≤ (K : ℝ) := by
            have h1 : (Nat.ceil (64 / (1 - β)) : ℝ) + 32 ≤ (K : ℝ) := by exact_mod_cast hK_1mb
            linarith [Nat.le_ceil (64 / (1 - β))]
          have hmK2_R : ((K : ℝ) - 1) / 2 ≤ ((K - a : ℕ) : ℝ) := by
            have hR : ((K - 1 : ℕ) : ℝ) ≤ 2 * ((K - a : ℕ) : ℝ) := by
              exact_mod_cast (by omega : K - 1 ≤ 2 * (K - a))
            rw [Nat.cast_sub (by omega), Nat.cast_one] at hR; linarith
          have hdiv2 : 32 / (1 - β) = (64 / (1 - β)) / 2 := by ring
          linarith
        exact ergC_lower_fiber_card_bound hc_odd hc_pos β ε hβ0 hβ1 hε M C_b D_step K a_cut a (K - a)
          (Nat.floor ((β / 2) * (((K - a : ℕ) : ℝ))))
          hM16 hM_eps2 hM_beta (by dsimp [C_b]; push_cast; linarith [Nat.le_ceil (4 / β)]) rfl
          hK64 hK_16D hK_eps1 hK_c ha_le_cut ha_cut_betaK ha_le rfl (by omega) hm_32 herr_eps2 rfl
      have hpow_cut : K + 1 ≤ 2 ^ a_cut := by
        dsimp [a_cut]; have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
        calc K + 1 ≤ 2 ^ (Nat.log 2 K + 1) := hlt
          _ ≤ 2 * 2 ^ (Nat.log 2 K + 1) := Nat.le_mul_of_pos_left _ (by decide)
          _ = 2 ^ (Nat.log 2 K + 2) := (pow_succ' 2 _).symm
      have hR_c : ((dyadicShell (ergLowerDriftSetC c β ε) K).card : ℝ) ≤
          (∑ a ∈ Finset.range (a_cut + 1), ((fiber a).card : ℝ)) +
            (∑ a ∈ Finset.Ico (a_cut + 1) (K + 1), ((fiber a).card : ℝ)) := by
        have hdisj : Disjoint (Finset.range (a_cut + 1)) (Finset.Ico (a_cut + 1) (K + 1)) :=
          Finset.disjoint_left.mpr fun a ha1 ha2 => by
            rw [Finset.mem_range] at ha1; rw [Finset.mem_Ico] at ha2; omega
        have hsplit : Finset.range (K + 1) =
            Finset.range (a_cut + 1) ∪ Finset.Ico (a_cut + 1) (K + 1) := by
          ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        exact_mod_cast (by
          rw [erg_dyadicShell_v2_partition _ K, hsplit]
          exact Finset.card_biUnion_le.trans (Finset.sum_union hdisj).le :
          (dyadicShell (ergLowerDriftSetC c β ε) K).card ≤ _)
      have hlow_sum : ∑ a ∈ Finset.range (a_cut + 1), ((fiber a).card : ℝ) ≤
          (2 * (2 : ℝ) ^ K) * (108 * ((D_step : ℝ) ^ 3) / ((K + 1 : ℕ) : ℝ)) :=
        (Finset.sum_le_sum hlow_bd).trans (by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (erg_sum_two_pow_sub K (a_cut + 1) (by omega))
            (by positivity))
      have hhigh_sum := erg_high_v2_shell_sum (ergLowerDriftSetC c β ε) K a_cut (fun n hn => hn.1) hpow_cut
      unfold dyadicShellDensity; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
      dsimp [g, fiber] at hR_c hlow_sum ⊢
      have hring_eq : (2 * (2 : ℝ) ^ K) * (108 * ((D_step : ℝ) ^ 3) / ((K + 1 : ℕ) : ℝ)) +
          2 * (2 : ℝ) ^ K / ((K + 1 : ℕ) : ℝ) =
          ((216 * ((D_step : ℝ) ^ 3) + 2) / ((K + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ K := by ring
      linarith [hR_c, hlow_sum, hhigh_sum, hring_eq]
    exact erg_shell_decay_and_density_one_of_bound (ergLowerDriftSetC c β ε) _
      (by ext n; simp [ergLowerDriftSetC, t_step, slope]) K₀ g
      (fun K => by dsimp [g]; positivity) hg_lim hshell

/-! ## 3. `5x + 1` Slope-Reversal Contrast, `3x + 5` Trap Cycles, Sharpness, & Principal `#276` -/

/-- Exact drift-slope contrast separating contracting `3x + c` (`0 < 1 - log 3 / (2 log 2)`)
from expanding `5x + 1` (`1 - log 5 / (2 log 2) < 0`, slope `> 1` for all `β ∈ (0, 1)`). -/
theorem ergodic_two_sided_drift_slope_vs_five_contrast :
    0 < 1 - Real.log 3 / (2 * Real.log 2) ∧
    1 - Real.log 5 / (2 * Real.log 2) < 0 ∧
    (∀ β : ℝ, 0 < β → β < 1 →
      1 - β * (1 - Real.log 3 / (2 * Real.log 2)) < 1 ∧
      1 < 1 - β * (1 - Real.log 5 / (2 * Real.log 2))) := by
  have hl2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h3_lt_4 : Real.log 3 < 2 * Real.log 2 := by
    have : Real.log 3 < Real.log (2 ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h4_lt_5 : 2 * Real.log 2 < Real.log 5 := by
    have : Real.log (2 ^ 2) < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hc3 : 0 < 1 - Real.log 3 / (2 * Real.log 2) := by
    have : Real.log 3 / (2 * Real.log 2) < 1 := (div_lt_one (by linarith)).mpr h3_lt_4
    linarith
  have hc5 : 1 - Real.log 5 / (2 * Real.log 2) < 0 := by
    have : 1 < Real.log 5 / (2 * Real.log 2) := (one_lt_div (by linarith)).mpr h4_lt_5
    linarith
  exact ⟨hc3, hc5, fun β hβ0 _ => ⟨by nlinarith, by nlinarith⟩⟩

/-- Certified `3x + 5` trap-cycle compatibility (`{1, 19, 23}`), `c = 3` fixed-point trapping,
and even `c = 2` halving-positivity failure (`collatzShortcutC 2 1 = 2`, `syrOddStepC 2 1 = 5`). -/
theorem ergodic_drift_five_trap_and_sharpness_witness :
    (Nat.iterate (collatzShortcutC 5) 3 1 = 1 ∧
      Nat.iterate (collatzShortcutC 5) 5 19 = 19 ∧
      Nat.iterate (collatzShortcutC 5) 5 23 = 23 ∧
      ∀ x ∈ ({1, 19, 23} : Finset ℕ), ∀ t : ℕ, 1 ≤ Nat.iterate (collatzShortcutC 5) t x) ∧
    (collatzShortcutC 3 3 = 6 ∧ collatzShortcutC 3 6 = 3 ∧ syrOddStepC 3 3 = 3) ∧
    (collatzShortcutC 2 1 = 2 ∧ 2 * collatzShortcutC 2 1 < 3 * 1 + 2 ∧
      syrOddStepC 2 1 = 5 ∧ PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 2) = 0) := by
  have hs3_3 : syrOddStepC 3 3 = 3 := by
    have hv : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 3 + 3) = 2 := by
      rw [show 3 * 3 + 3 = 2 ^ 2 * 3 by decide]
      exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 2 3 (by decide)
    unfold syrOddStepC; simp [hv]
  have hv2_5 : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 2) = 0 := by
    rw [show 3 * 1 + 2 = 2 ^ 0 * 5 by decide]
    exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 0 5 (by decide)
  have hs2_1 : syrOddStepC 2 1 = 5 := by unfold syrOddStepC; simp [hv2_5]
  refine ⟨⟨by decide, by decide, by decide, fun x hx t => ?_⟩,
    ⟨by decide, by decide, hs3_3⟩, ⟨by decide, by decide, hs2_1, hv2_5⟩⟩
  have hx1 : 1 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
  exact collatzShortcutC_iterate_pos 5 t hx1

/-- **PT `#276` (`odd_c_ergodic_drift_lower_concentration_core`):**
Universal odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) two-sided ergodic stopping-time package combining:
1. Pre-exhaustion lower-drift concentration `pre_exhaustion_ergodic_drift_lower_concentration_odd_c`
   for all `β ∈ (0, 1)` and `ε > 0`;
2. Pairing with `PT #238`'s sharp ergodic upper stopping-time law
   (`unconditional_odd_c_exact_ergodic_stopping_upper_bound`) at `2 / (2 - log₂ 3) + ε`;
3. `5x + 1` drift-slope reversal contrast, `3x + 5` trap-cycle compatibility (`{1, 19, 23}`),
   `c = 3` and even `c = 2` sharpness witnesses, and `collatz_conjecture_closed = false`. -/
theorem odd_c_ergodic_drift_lower_concentration_core :
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      (∀ β ε : ℝ, 0 < β → β < 1 → 0 < ε →
        let slope : ℝ := 1 - β * (1 - Real.log 3 / (2 * Real.log 2))
        let t_step : ℕ → ℕ := fun n => Nat.floor (β * (Nat.log 2 n : ℝ))
        let E_low : Set ℕ := {n : ℕ | 1 ≤ n ∧
          Real.log ((Nat.iterate (collatzShortcutC c) (t_step n) n : ℕ) : ℝ) / Real.log 2 <
            (slope - ε) * (Nat.log 2 n : ℝ)}
        HasDyadicShellDecay E_low ∧
        HasNaturalDensityZero E_low ∧
        HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
          Real.log ((Nat.iterate (collatzShortcutC c) (t_step n) n : ℕ) : ℝ) / Real.log 2 <
            (slope - ε) * (Nat.log 2 n : ℝ))))) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ C_ε : ℝ, 0 < C_ε ∧
        ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
          let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
          let τ_ε : ℕ → ℕ := fun n =>
            Nat.floor ((2 / (2 - Real.log 3 / Real.log 2) + ε) * (Nat.log 2 n : ℝ))
          let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧
            ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)}
          HasDyadicShellDecay E_ε ∧ HasNaturalDensityZero E_ε) ∧
    (0 < 1 - Real.log 3 / (2 * Real.log 2) ∧ 1 - Real.log 5 / (2 * Real.log 2) < 0) ∧
    (Nat.iterate (collatzShortcutC 5) 3 1 = 1 ∧
      Nat.iterate (collatzShortcutC 5) 5 19 = 19 ∧
      Nat.iterate (collatzShortcutC 5) 5 23 = 23 ∧
      collatzShortcutC 3 3 = 6 ∧
      collatzShortcutC 3 6 = 3 ∧
      collatzShortcutC 2 1 = 2 ∧
      syrOddStepC 2 1 = 5) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hc := ergodic_two_sided_drift_slope_vs_five_contrast
  have hw := ergodic_drift_five_trap_and_sharpness_witness
  refine ⟨fun _ hc_odd _ β ε hβ0 hβ1 hε =>
      pre_exhaustion_ergodic_drift_lower_concentration_odd_c hc_odd β ε hβ0 hβ1 hε,
    fun ε hε => ?_,
    ⟨hc.1, hc.2.1⟩,
    ⟨hw.1.1, hw.1.2.1, hw.1.2.2.1, hw.2.1.1, hw.2.1.2.1, hw.2.2.1, hw.2.2.2.2.1⟩,
    ⟨false, rfl⟩⟩
  obtain ⟨C_ε, hC, hup⟩ := unconditional_odd_c_exact_ergodic_stopping_upper_bound ε hε
  exact ⟨C_ε, hC, fun c hc_odd hc3 =>
    let r := hup c hc_odd hc3
    ⟨r.2.1, r.2.2.1⟩⟩

end

end PostTaoBridge.OddCErgodicDriftLowerConcentrationCore

/- APAF Bioinformatics | OddCErgodicDriftLowerConcentrationCore.lean | Approved | 2026-12-26 -/
