/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PostTaoBridge.OddCShaikFixedBarrierCore
import PostTaoBridge.OddCBasinDensityAndLundbergTwoPincerCore

/-!
# Odd-`c` Shaik and Mazur Two-Piece Stitching Bridge (`PT-326` Stage 2A)

Standalone, `< 650`-line, zero-`PT #298`, zero-`MeasureTheory`, zero-`maxHeartbeats` conditional
two-piece bridge combining unconditional `PT #325` (`fixedBarrier_failure_count_rate_odd_c`,
universal rate `fbFixedRate`) with named odd-`c` Mazur contracts (`OddCMazurOneStepContract`,
`OddCNDM2BoundsContract`), linked to `eC` via `OddCWindowDyadicDominance`, yielding
`UniformFixedBarrierUpperBound c K c_prime_full_e2` (`cB_odd_c / (160 * Real.log 2)`), `limsup`
upper-density corollaries, an exact logarithmic startup guard, and pairing with `PT #323`.

Category: **`conditional_reduction`** (`is_unconditional = false`; not novel mathematics where
covered by Nashida `22986677`, Shaik `7290240`, Mazur `aiXiv:2609.01706`, and GGM `2111.06170`).
Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `doi:10.5281/zenodo.22986677`,
tag `r8`), Idris Ali Shaik (`SSRN 7290240`, `doi:10.2139/ssrn.7290240`, `aiXiv:2610.02411`,
`FirstPassageLinearTransport`, commit `7239f88`), Lech Mazur (`aiXiv:2609.01706`, ProofAtlas /
`Erdos1135`), Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `doi:10.5281/zenodo.24143728`),
Felipe Gonçalves, Rachel Greenfeld, & José Madrid (`arXiv:2111.06170`), Jaan Allikvere
(`doi:10.5281/zenodo.21499244`), Hexagon (`2612.09277`), and `rStation` (`collatz_10`).
Scope: conditional (`is_unconditional = false`); Stage 2B remains separate,
`c_prime_full_e2 < 1` lies below `PT #323`'s Lundberg threshold `c' > 1`, and
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCShaikMazurTwoPieceStitchCore

open Filter Real
open scoped BigOperators Classical
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCCeilingAndEscapeBridgeBase
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikFixedBarrierCore
open PostTaoBridge.OddCBasinDensityAndLundbergTwoPincerCore

/-! ## 1. Universal Constants, Exact Exponent, and Logarithmic Startup Guard -/

/-- Nashida expansion factor `alpha = 1001 / 1000`. -/
noncomputable def taoAlphaC : ℝ := 1001 / 1000
lemma taoAlphaC_pos : 0 < taoAlphaC := by unfold taoAlphaC; norm_num
lemma taoAlphaC_gt_one : 1 < taoAlphaC := by unfold taoAlphaC; norm_num
/-- Universal fixed-barrier rate inherited verbatim from `PT #325`. -/
noncomputable def cB_odd_c : ℝ := fbFixedRate
lemma cB_odd_c_pos : 0 < cB_odd_c := fbFixedRate_pos
lemma cB_odd_c_le_half_log_two : cB_odd_c ≤ Real.log 2 / 2 := min_le_right _ _
/-- Exact `c`-independent two-piece exponent `cB_odd_c / (160 * log 2) ≈ 3.506139767e-6`. -/
noncomputable def c_prime_full_e2 : ℝ :=
  cB_odd_c * min (1 / 80 : ℝ) ((1 / 40 : ℝ) / 2) / (2 * Real.log 2)
theorem c_prime_full_e2_eq : c_prime_full_e2 = cB_odd_c / (160 * Real.log 2) := by
  unfold c_prime_full_e2; have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show min (1 / 80 : ℝ) ((1 / 40 : ℝ) / 2) = 1 / 80 by norm_num]; field_simp; ring
theorem c_prime_full_e2_pos : 0 < c_prime_full_e2 := by
  rw [c_prime_full_e2_eq]; exact div_pos cB_odd_c_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
theorem c_prime_full_e2_lt_one : c_prime_full_e2 < 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : c_prime_full_e2 ≤ 1 / 320 := by
    rw [c_prime_full_e2_eq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [cB_odd_c_le_half_log_two]
  linarith
/-- Exact logarithmic startup guard improving Nashida's linear `ceil(2 * Mth / rate)`. -/
noncomputable def logStartupGuard (Mth rate : ℝ) : ℕ := Nat.ceil (2 * Real.log (max 1 Mth) / rate)
theorem exp_half_rate_ge_of_logStartupGuard {Mth rate : ℝ} {L : ℕ}
    (hrate : 0 < rate) (hL : logStartupGuard Mth rate ≤ L) : Mth ≤ Real.exp (rate * (L : ℝ) / 2) := by
  have h1 : 2 * Real.log (max 1 Mth) / rate ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hL)
  have h2 : Real.log (max 1 Mth) ≤ rate * (L : ℝ) / 2 := by rw [div_le_iff₀ hrate] at h1; linarith
  exact (le_max_right 1 Mth).trans (by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_left 1 Mth))]; exact Real.exp_le_exp.mpr h2)
theorem logStartupGuard_le_linear (Mth rate : ℝ) (hrate : 0 < rate) :
    logStartupGuard Mth rate ≤ Nat.ceil (2 * max 1 Mth / rate) :=
  Nat.ceil_mono <| div_le_div_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left 1 Mth))]) hrate.le

/-! ## 2. Odd-`c` Bad Sets, Contracts, and `PT #325` Discharge -/

/-- Nashida's odd-`c` fixed-barrier failure-count inequality shape (`PT #325`). -/
abbrev FixedBarrierBoundC (c : ℕ) (C rate : ℝ) (L0 : ℕ) : Prop :=
  ∀ L M : ℕ, L0 ≤ L → L ≤ M →
    (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
        (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
      ≤ C * 2 ^ M * ((M : ℝ) + 1) * ((L : ℝ) + 1) * Real.exp (-(rate * L))
def oddSyracuseBadSetC (c N0 : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ n % 2 = 1 ∧ ∀ k : ℕ, N0 < Nat.iterate (syrOddStepC c) k n}
noncomputable def oddSyracuseBadCountC (c N0 X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun n => n ∈ oddSyracuseBadSetC c N0)).card
noncomputable def oddSyracuseBadRatioC (c N0 : ℕ) (X : ℝ) : ℝ := (oddSyracuseBadCountC c N0 ⌊X⌋₊ : ℝ) / X
def ExcShortcutC (c N0 n : ℕ) : Prop := ∀ k : ℕ, N0 < (collatzShortcutC c)^[k] n
noncomputable def EC (c N0 X : ℕ) : ℕ := ((Finset.range X).filter (ExcShortcutC c N0)).card
noncomputable def eC (c N0 M : ℕ) : ℝ := (EC c N0 (2 ^ M) : ℝ) / (2 : ℝ) ^ M
noncomputable def AC (c N0 X : ℕ) : ℕ := ((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card
/-- Dyadic-block dominance linking ambient-window `pWin` to `eC` (`Power.lean:window_blocks`). -/
def OddCWindowDyadicDominance (c : ℕ) (pWin : ℕ → ℝ → ℝ) : Prop :=
  ∀ (N0 : ℕ) (y : ℝ), (2 : ℝ) ^ (10000 : ℕ) ≤ y → ∀ (B : ℝ),
    (∀ ℓ ∈ Finset.Icc (Nat.log 2 ⌈y⌉₊) (Nat.log 2 ⌊y ^ taoAlphaC⌋₊), eC c N0 (ℓ + 1) ≤ B) → pWin N0 y ≤ 16 * B
/-- Named odd-`c` Mazur one-step contract linked to `eC` via `OddCWindowDyadicDominance`. -/
def OddCMazurOneStepContract (c : ℕ) (pWin : ℕ → ℝ → ℝ) (Cs cs Xs : ℝ) : Prop :=
  0 ≤ Cs ∧ 0 < cs ∧ OddCWindowDyadicDominance c pWin ∧
  ∀ x : ℝ, Xs ≤ x → ∀ N0 : ℕ, 1 ≤ N0 → (N0 : ℝ) ≤ x →
    pWin N0 (x ^ (taoAlphaC ^ 2)) ≤ pWin N0 (x ^ taoAlphaC) + Cs * (Real.log x) ^ (-cs)
/-- Named odd-`c` two-block top bound matching Nashida's `NDM2Bounds (1/32000) (1/40)`. -/
def OddCNDM2BoundsContract (c : ℕ) (pWin : ℕ → ℝ → ℝ) (Kt x0 : ℝ) : Prop :=
  0 ≤ Kt ∧ 2 ≤ x0 ∧
  ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℝ, 1 ≤ X → x0 ≤ X ^ (taoAlphaC ^ 2)⁻¹ →
    oddSyracuseBadRatioC c N0 X ≤
      Kt * (X ^ (-(1 / 32000 : ℝ)) + (X ^ (taoAlphaC ^ 2)⁻¹) ^ (-(1 / 32000 : ℝ)) +
            (Real.log (X ^ (taoAlphaC ^ 2)⁻¹)) ^ (-(1 / 40 : ℝ))) + 2 * pWin N0 (X ^ taoAlphaC⁻¹)
lemma eC_nonneg (c N0 M : ℕ) : 0 ≤ eC c N0 M := by unfold eC; positivity
lemma EC_mono (c N0 : ℕ) {a b : ℕ} (hab : a ≤ b) : EC c N0 a ≤ EC c N0 b :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
lemma oddSyracuseBadRatioC_le_one (c N0 : ℕ) {X : ℝ} (hX : 1 ≤ X) : oddSyracuseBadRatioC c N0 X ≤ 1 := by
  unfold oddSyracuseBadRatioC oddSyracuseBadCountC; rw [div_le_one (by linarith)]
  have hc : ((Finset.Icc 1 ⌊X⌋₊).filter (fun n => n ∈ oddSyracuseBadSetC c N0)).card ≤ ⌊X⌋₊ :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact (by exact_mod_cast hc : _ ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
lemma oddSyracuseBadCountC_small (c N0 Y : ℕ) (hN0 : 1 ≤ N0) (hY : Y ≤ 1) : oddSyracuseBadCountC c N0 Y = 0 := by
  unfold oddSyracuseBadCountC; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn hb; have := Finset.mem_Icc.mp hn; have h0 := hb.2.2 0; simp at h0; omega
private def syrTimeC (c n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => syrTimeC c n k + v2 (3 * Nat.iterate (syrOddStepC c) k n + c)
private lemma syr_to_shortcut_step_ge {c x N0 t : ℕ} (hc : c % 2 = 1) (hxo : x % 2 = 1)
    (hx : 1 ≤ x) (hxN : N0 < x) (hyN : N0 < syrOddStepC c x) (ht : t ≤ v2 (3 * x + c)) :
    N0 < (collatzShortcutC c)^[t] x := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simpa using hxN
  · have hv1 := v2_three_mul_add_odd_pos hc hxo
    rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply, collatzShortcutC_odd_eq_pow2_mul_syr hc hxo hx,
      show 2 ^ (v2 (3 * x + c) - 1) = 2 ^ (t - 1) * 2 ^ (v2 (3 * x + c) - t) by rw [← pow_add]; congr 1; omega,
      mul_assoc, iterate_collatzShortcutC_pow2_mul]
    nlinarith [Nat.one_le_two_pow (n := v2 (3 * x + c) - t)]

lemma excShortcutC_of_oddSyracuseBadSetC {c N0 n : ℕ} (hc : c % 2 = 1)
    (hbad : n ∈ oddSyracuseBadSetC c N0) : ExcShortcutC c N0 n := by
  obtain ⟨hn1, hno, hall⟩ := hbad
  have hval : ∀ k, (collatzShortcutC c)^[syrTimeC c n k] n = Nat.iterate (syrOddStepC c) k n := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [syrTimeC, add_comm, Function.iterate_add_apply, ih, Function.iterate_succ_apply']
      exact syrOddStepC_eq_shortcut_iter hc (syrOddStepC_iterate_odd hno hn1 k) (syrOddStepC_iterate_pos hn1 k)
  have hgrow : ∀ k, k ≤ syrTimeC c n k := fun k => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have hv := v2_three_mul_add_odd_pos hc (syrOddStepC_iterate_odd (c := c) hno hn1 k); rw [syrTimeC]; omega
  intro t; have hex : ∃ k, t < syrTimeC c n k := ⟨t + 1, lt_of_lt_of_le (Nat.lt_succ_self t) (hgrow (t + 1))⟩
  let k := Nat.find hex; have htk := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra hk0
    have hz : k = 0 := by omega
    rw [show Nat.find hex = 0 from hz, syrTimeC] at htk; omega
  have hprev : syrTimeC c n (k - 1) ≤ t := not_lt.mp (Nat.find_min hex (by omega))
  have hk_eq : (k - 1) + 1 = k := by omega
  have hdiff : t - syrTimeC c n (k - 1) ≤ v2 (3 * Nat.iterate (syrOddStepC c) (k - 1) n + c) := by
    have htk' : t < syrTimeC c n ((k - 1) + 1) := by simpa only [hk_eq] using htk
    rw [syrTimeC] at htk'; omega
  have hnext : N0 < syrOddStepC c (Nat.iterate (syrOddStepC c) (k - 1) n) := by
    have h := hall k; rwa [← hk_eq, Function.iterate_succ_apply'] at h
  rw [show (collatzShortcutC c)^[t] n = (collatzShortcutC c)^[t - syrTimeC c n (k - 1)]
      (Nat.iterate (syrOddStepC c) (k - 1) n) by rw [← hval (k - 1), ← Function.iterate_add_apply, Nat.sub_add_cancel hprev]]
  exact syr_to_shortcut_step_ge hc (syrOddStepC_iterate_odd hno hn1 (k - 1))
    (syrOddStepC_iterate_pos hn1 (k - 1)) (hall (k - 1)) hnext hdiff
lemma oddSyracuseBadCountC_le_EC {c N0 Y : ℕ} (hc : c % 2 = 1) : oddSyracuseBadCountC c N0 Y ≤ EC c N0 (Y + 1) :=
  Finset.card_le_card fun n hn => by
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), excShortcutC_of_oddSyracuseBadSetC hc hn.2⟩
lemma shell_exc_le_c {c : ℕ} (C rate : ℝ) (hC : 0 < C) (L0 : ℕ) (hB : FixedBarrierBoundC c C rate L0)
    (N0 : ℕ) (hN0 : 1 ≤ N0) (hL : L0 ≤ Nat.log 2 N0) (M : ℕ) :
    (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter (ExcShortcutC c N0)).card : ℝ) ≤
      C * 2 ^ M * ((M : ℝ) + 1) * ((Nat.log 2 N0 : ℝ) + 1) * Real.exp (-(rate * Nat.log 2 N0)) := by
  set L := Nat.log 2 N0; have hpowL : 2 ^ L ≤ N0 := Nat.pow_log_le_self 2 (by omega)
  by_cases hML : L ≤ M
  · exact (Nat.cast_le.mpr <| Finset.card_le_card (s := (Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter (ExcShortcutC c N0))
      (t := (Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n))
      fun n hn => by rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, fun k => hpowL.trans (hn.2 k).le⟩).trans (hB L M hL hML)
  · push Not at hML; rw [Finset.filter_eq_empty_iff.mpr fun n hn hx => by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hML; have h0 := hx 0; simp at h0
      have := (Finset.mem_Ico.mp hn).2; omega]; simp; positivity
lemma e_fixed_c {c : ℕ} (C rate : ℝ) (hC : 0 < C) (L0 : ℕ) (hB : FixedBarrierBoundC c C rate L0)
    (N0 : ℕ) (hN0 : 1 ≤ N0) (hL : L0 ≤ Nat.log 2 N0) (M : ℕ) :
    eC c N0 M ≤ C * (M : ℝ) * ((Nat.log 2 N0 : ℝ) + 1) * Real.exp (-(rate * Nat.log 2 N0)) := by
  set L := Nat.log 2 N0; set D : ℝ := C * ((L : ℝ) + 1) * Real.exp (-(rate * L))
  have hD0 : 0 ≤ D := by positivity
  have key : ∀ m : ℕ, (EC c N0 (2 ^ m) : ℝ) ≤ D * m * 2 ^ m := fun m => by
    induction m with
    | zero =>
      rw [show EC c N0 (2 ^ 0) = 0 from Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun n hn hx => by
        have := Finset.mem_range.mp hn; have h0 := hx 0; simp at h0; omega)]; simp
    | succ m ih =>
      have hsplit : EC c N0 (2 ^ (m + 1)) ≤ EC c N0 (2 ^ m) +
          ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (ExcShortcutC c N0)).card := by
        unfold EC; rw [show Finset.range (2 ^ (m + 1)) = Finset.range (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
            Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.pow_le_pow_right (by norm_num) (by omega))],
          Finset.filter_union]; exact Finset.card_union_le _ _
      have hs' : (EC c N0 (2 ^ (m + 1)) : ℝ) ≤ (EC c N0 (2 ^ m) : ℝ) +
          (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (ExcShortcutC c N0)).card : ℝ) := by exact_mod_cast hsplit
      have hsh := (shell_exc_le_c C rate hC L0 hB N0 hN0 hL m).trans_eq (by dsimp only [D]; ring : _ = D * ((m : ℝ) + 1) * 2 ^ m)
      push_cast; rw [show (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m by ring]; nlinarith [show (0 : ℝ) ≤ D * 2 ^ m by positivity]
  unfold eC; rw [div_le_iff₀ (by positivity)]; exact (key M).trans_eq (by dsimp only [D]; ring)

/-! ## 3. Two-Piece Real-Algebraic Stitch (Nashida `Power.lean` + `Uniform.lean`) -/

private lemma exp_neg_le_inv (t : ℝ) (ht : 0 < t) : Real.exp (-t) ≤ t⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ ht (by linarith [Real.add_one_le_exp t])

private lemma dyadic_log_floor_le_c {y : ℝ} (hy0 : 0 < y) (hfl : ⌊y ^ taoAlphaC⌋₊ ≠ 0) :
    (Nat.log 2 ⌊y ^ taoAlphaC⌋₊ : ℝ) ≤ taoAlphaC * Real.logb 2 y := by
  have h1 : (2 : ℝ) ^ Nat.log 2 ⌊y ^ taoAlphaC⌋₊ ≤ (⌊y ^ taoAlphaC⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hfl
  have h3 := Real.log_le_log (by positivity) (h1.trans (Nat.floor_le (Real.rpow_nonneg hy0.le _)))
  rw [Real.log_pow, Real.log_rpow hy0] at h3
  rw [Real.logb, ← mul_div_assoc, le_div_iff₀ (Real.log_pos (by norm_num))]; linarith

private lemma dyadic_log_gap_c {y : ℝ} (hy : (2 : ℝ) ^ (10000 : ℕ) ≤ y) :
    Nat.log 2 ⌈y⌉₊ + 3 ≤ Nat.log 2 ⌊y ^ taoAlphaC⌋₊ := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy; have hy1 : 1 ≤ y := le_trans (one_le_pow₀ (by norm_num)) hy
  set a0 := Nat.log 2 ⌈y⌉₊
  have ha0_r : (2 : ℝ) ^ a0 ≤ (⌈y⌉₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ceil_pos.mpr hy0).ne'
  have ha0_le : (2 : ℝ) ^ a0 < 2 * y := lt_of_le_of_lt ha0_r (lt_of_lt_of_le (Nat.ceil_lt_add_one hy0.le) (by rw [two_mul]; exact add_le_add_right hy1 y))
  have h10 : (1024 : ℝ) ≤ y ^ ((1 : ℝ) / 1000) := by
    have h := Real.rpow_le_rpow (by positivity) hy (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h; norm_num at h; exact h
  have hmul : 1024 * y ≤ y ^ taoAlphaC := by
    rw [show taoAlphaC = 1 + 1 / 1000 by unfold taoAlphaC; norm_num, Real.rpow_add hy0, Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_left h10 hy0.le]
  have h1008 : (1 : ℝ) ≤ 1008 * y := (by norm_num : (1 : ℝ) ≤ 1008 * 1).trans (mul_le_mul_of_nonneg_left hy1 (by norm_num))
  have h2 : (2 : ℝ) ^ (a0 + 3) < 16 * y := by
    rw [pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num]
    calc (2 : ℝ) ^ a0 * 8 < (2 * y) * 8 := mul_lt_mul_of_pos_right ha0_le (by norm_num)
      _ = 16 * y := by ring
  have h3 : 16 * y ≤ 1024 * y - 1 := le_sub_iff_add_le.mpr (by rw [show 1024 * y = 16 * y + 1008 * y by ring]; exact add_le_add_right h1008 (16 * y))
  exact Nat.le_log_of_pow_le (by norm_num) (by exact_mod_cast (h2.trans_le (h3.trans (sub_le_sub_right hmul 1))).le.trans (Nat.sub_one_lt_floor _).le)
private lemma represent_alpha (X1 y : ℝ) (hX1 : 1 < X1) (hy : X1 ^ taoAlphaC ≤ y) :
    ∃ (J : ℕ) (x1 : ℝ), X1 ≤ x1 ∧ x1 < X1 ^ taoAlphaC ∧ y = x1 ^ (taoAlphaC ^ (J + 1)) := by
  have hX1pos : 0 < X1 := by linarith
  have hlogX1 : 0 < Real.log X1 := Real.log_pos hX1
  have ha := taoAlphaC_pos; have ha1 := taoAlphaC_gt_one; have hypos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hX1pos _) hy
  have hlogX1y : taoAlphaC ≤ Real.log y / Real.log X1 := by
    rw [le_div_iff₀ hlogX1]; have := Real.log_le_log (Real.rpow_pos_of_pos hX1pos _) hy; rwa [Real.log_rpow hX1pos] at this
  have hqpos : 0 < Real.log y / Real.log X1 + 1 := by linarith
  have hex : ∃ n : ℕ, Real.log y / Real.log X1 < taoAlphaC ^ (n + 1) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hqpos) (inv_lt_one_of_one_lt₀ ha1); rw [inv_pow] at hn
    exact ⟨n, by rw [pow_succ]; nlinarith [(inv_lt_inv₀ (pow_pos ha n) hqpos).mp hn, pow_nonneg ha.le n]⟩
  let n0 := Nat.find hex; have hn0 := Nat.find_spec hex
  have hn0_pos : 1 ≤ n0 := by
    by_contra h0; have hz : n0 = 0 := by omega
    have hs : Real.log y / Real.log X1 < taoAlphaC ^ (0 + 1) := by rwa [show Nat.find hex = 0 from hz] at hn0
    rw [zero_add, pow_one] at hs; linarith
  let J := n0 - 1; have hJ_succ : J + 1 = n0 := by omega
  have hlo : taoAlphaC ^ (J + 1) ≤ Real.log y / Real.log X1 := by
    have h := not_lt.mp (Nat.find_min hex (show n0 - 1 < n0 by omega)); rwa [show n0 - 1 + 1 = J + 1 by omega] at h
  have hhi : Real.log y / Real.log X1 < taoAlphaC ^ (J + 2) := by rwa [show J + 2 = n0 + 1 by omega]
  set x1 : ℝ := y ^ (taoAlphaC ^ (J + 1))⁻¹; have hpow : 0 < taoAlphaC ^ (J + 1) := pow_pos ha _
  refine ⟨J, x1, ?_, ?_, by dsimp only [x1]; rw [← Real.rpow_mul hypos.le, inv_mul_cancel₀ hpow.ne', Real.rpow_one]⟩
  · rw [← Real.exp_log hX1pos]; dsimp only [x1]; rw [Real.rpow_def_of_pos hypos]; apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ hlogX1] at hlo
    exact (by field_simp : Real.log X1 = (taoAlphaC ^ (J + 1) * Real.log X1) * (taoAlphaC ^ (J + 1))⁻¹).trans_le
      (mul_le_mul_of_nonneg_right hlo (by positivity))
  · rw [Real.rpow_def_of_pos hX1pos]; dsimp only [x1]; rw [Real.rpow_def_of_pos hypos]; apply Real.exp_lt_exp.mpr
    rw [div_lt_iff₀ hlogX1] at hhi
    exact (mul_lt_mul_of_pos_right (hhi.trans_eq (by rw [pow_succ]; ring) : Real.log y < taoAlphaC ^ (J + 1) * (Real.log X1 * taoAlphaC))
      (inv_pos.mpr hpow)).trans_eq (by field_simp)

private lemma p_iter_step_c {c : ℕ} {pWin : ℕ → ℝ → ℝ} {Cs cs Xs : ℝ}
    (hStep : OddCMazurOneStepContract c pWin Cs cs Xs) (N0 : ℕ) (hN0 : 1 ≤ N0)
    (x1 : ℝ) (hx1 : 1 ≤ x1) (hXs : Xs ≤ x1) (hN0x : (N0 : ℝ) ≤ x1) :
    ∀ J : ℕ, pWin N0 (x1 ^ (taoAlphaC ^ (J + 1))) ≤
      pWin N0 (x1 ^ taoAlphaC) + ∑ j ∈ Finset.range J, Cs * (Real.log (x1 ^ (taoAlphaC ^ j))) ^ (-cs) := fun J => by
  induction J with
  | zero => simp
  | succ J ih =>
    set xj := x1 ^ (taoAlphaC ^ J); have hxj : x1 ≤ xj := by simpa using Real.rpow_le_rpow_of_exponent_le hx1 (one_le_pow₀ taoAlphaC_gt_one.le (n := J))
    have hst := hStep.2.2.2 xj (hXs.trans hxj) N0 hN0 (hN0x.trans hxj)
    rw [show xj ^ taoAlphaC = x1 ^ (taoAlphaC ^ (J + 1)) by dsimp only [xj]; rw [← Real.rpow_mul (by linarith), pow_succ],
      show xj ^ (taoAlphaC ^ 2) = x1 ^ (taoAlphaC ^ (J + 2)) by dsimp only [xj]; rw [← Real.rpow_mul (by linarith), pow_add]] at hst
    rw [Finset.sum_range_succ]; linarith
private lemma err_sum_step (Cs cs x1 : ℝ) (hCs : 0 ≤ Cs) (hcs : 0 < cs) (hx1 : 1 < x1) (J : ℕ) :
    ∑ j ∈ Finset.range J, Cs * (Real.log (x1 ^ (taoAlphaC ^ j))) ^ (-cs) ≤
      2 * Cs / (1 - taoAlphaC ^ (-cs)) * (Real.log x1) ^ (-cs) := by
  have ha := taoAlphaC_pos; have hlx : 0 < Real.log x1 := Real.log_pos hx1
  set r : ℝ := taoAlphaC ^ (-cs); have hr0 : 0 < r := Real.rpow_pos_of_pos ha _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg taoAlphaC_gt_one (by linarith)
  have hterm : ∀ j : ℕ, (Real.log (x1 ^ (taoAlphaC ^ j))) ^ (-cs) = (Real.log x1) ^ (-cs) * r ^ j := fun j => by
    rw [Real.log_rpow (by linarith), Real.mul_rpow (pow_nonneg ha.le j) hlx.le, mul_comm]; congr 1
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, mul_comm (j : ℝ), Real.rpow_mul ha.le, Real.rpow_natCast]
  have hgeom : ∑ j ∈ Finset.range J, r ^ j ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne, show (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) by rw [← neg_div_neg_eq]; ring_nf]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le J]) (by linarith)
  have hbase : 0 ≤ Cs * (Real.log x1) ^ (-cs) / (1 - r) := div_nonneg (mul_nonneg hCs (Real.rpow_nonneg hlx.le _)) (by linarith)
  calc ∑ j ∈ Finset.range J, Cs * (Real.log (x1 ^ (taoAlphaC ^ j))) ^ (-cs)
      = Cs * (Real.log x1) ^ (-cs) * ∑ j ∈ Finset.range J, r ^ j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hterm j]; ring
    _ ≤ Cs * (Real.log x1) ^ (-cs) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hCs (Real.rpow_nonneg hlx.le _))
    _ ≤ 2 * Cs / (1 - r) * (Real.log x1) ^ (-cs) := by
        linarith [show Cs * (Real.log x1) ^ (-cs) * (1 / (1 - r)) = Cs * (Real.log x1) ^ (-cs) / (1 - r) by ring,
          show 2 * Cs / (1 - r) * (Real.log x1) ^ (-cs) = 2 * (Cs * (Real.log x1) ^ (-cs) / (1 - r)) by ring]
private lemma window_fixed_c {c : ℕ} {pWin : ℕ → ℝ → ℝ} (hdom : OddCWindowDyadicDominance c pWin)
    (C rate : ℝ) (hC : 0 < C) (L0 : ℕ) (hB : FixedBarrierBoundC c C rate L0)
    (N0 : ℕ) (hN0 : 1 ≤ N0) (hL : L0 ≤ Nat.log 2 N0) (y : ℝ) (hy : (2 : ℝ) ^ (10000 : ℕ) ≤ y) :
    pWin N0 y ≤ 16 * (C * (taoAlphaC * Real.logb 2 y + 2) * ((Nat.log 2 N0 : ℝ) + 1) * Real.exp (-(rate * Nat.log 2 N0))) := by
  apply hdom N0 y hy; intro ℓ hℓ
  have hfl : ⌊y ^ taoAlphaC⌋₊ ≠ 0 := by have hg := dyadic_log_gap_c hy; intro h0; rw [h0, Nat.log_zero_right] at hg; omega
  have hℓ1 := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hℓ).2 : (ℓ : ℝ) ≤ _) (dyadic_log_floor_le_c (lt_of_lt_of_le (by positivity) hy) hfl)
  have hℓ2 : (ℓ : ℝ) + 1 ≤ taoAlphaC * Real.logb 2 y + 2 := by linarith
  have hC' : 0 ≤ C := hC.le; have hK : 0 ≤ C * (((Nat.log 2 N0 : ℕ) : ℝ) + 1) * Real.exp (-(rate * Nat.log 2 N0)) := by positivity
  exact (e_fixed_c C rate hC L0 hB N0 hN0 hL (ℓ + 1)).trans (by push_cast; gcongr)
private lemma window_uniform_c {c : ℕ} {pWin : ℕ → ℝ → ℝ} (C rate : ℝ) (hC : 0 < C) (L0 : ℕ)
    (hB : FixedBarrierBoundC c C rate L0) {Cs cs Xs : ℝ} (hStep : OddCMazurOneStepContract c pWin Cs cs Xs)
    (N0 : ℕ) (hN0 : 1 ≤ N0) (hL : L0 ≤ Nat.log 2 N0) (v : ℝ) (hv : 0 < v)
    (hbig : (2 : ℝ) ^ (10000 : ℕ) ≤ Real.exp v) (hXs : Xs ≤ Real.exp v) (hN0v : (N0 : ℝ) ≤ Real.exp v) :
    ∀ y : ℝ, (Real.exp v) ^ taoAlphaC ≤ y →
      pWin N0 y ≤ 16 * (C * (taoAlphaC ^ 3 * v / Real.log 2 + 2) * ((Nat.log 2 N0 : ℝ) + 1) *
        Real.exp (-(rate * Nat.log 2 N0))) + 2 * Cs / (1 - taoAlphaC ^ (-cs)) * v ^ (-cs) := by
  intro y hy; have hCs := hStep.1; have hcs := hStep.2.1; have ha1 := taoAlphaC_gt_one; have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨J, x1, hx1lo, hx1hi, hyx⟩ := represent_alpha (Real.exp v) y (Real.one_lt_exp_iff.mpr hv) hy
  have hx1 : 1 < x1 := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hv) hx1lo; have hx1pos : 0 < x1 := lt_trans zero_lt_one hx1
  have hlx1 : v ≤ Real.log x1 := by rw [← Real.log_exp v]; exact Real.log_le_log (Real.exp_pos v) hx1lo
  have hlx1' : Real.log x1 < taoAlphaC * v := by have := Real.log_lt_log hx1pos hx1hi; rwa [Real.log_rpow (Real.exp_pos v), Real.log_exp] at this
  have hvpow := Real.rpow_le_rpow_of_nonpos hv hlx1 (by linarith : -cs ≤ 0)
  have hbase := window_fixed_c hStep.2.2.1 C rate hC L0 hB N0 hN0 hL (x1 ^ taoAlphaC)
    (hbig.trans (hx1lo.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx1.le ha1.le)))
  have hlog2y : taoAlphaC * Real.logb 2 (x1 ^ taoAlphaC) + 2 ≤ taoAlphaC ^ 3 * v / Real.log 2 + 2 := by
    rw [Real.logb, Real.log_rpow hx1pos]; linarith [(show taoAlphaC * (taoAlphaC * Real.log x1 / Real.log 2) ≤ taoAlphaC ^ 3 * v / Real.log 2 by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hl2]; linarith [mul_le_mul_of_nonneg_left hlx1'.le (sq_nonneg taoAlphaC)])]
  have hC' : 0 ≤ C := hC.le; have hK : 0 ≤ C * (((Nat.log 2 N0 : ℕ) : ℝ) + 1) * Real.exp (-(rate * Nat.log 2 N0)) := by positivity
  have hK1 : 0 ≤ 2 * Cs / (1 - taoAlphaC ^ (-cs)) := div_nonneg (by linarith) (by linarith [Real.rpow_lt_one_of_one_lt_of_neg ha1 (by linarith : -cs < 0)])
  rw [hyx]; exact ((p_iter_step_c hStep N0 hN0 x1 hx1.le (hXs.trans hx1lo) (hN0v.trans hx1lo) J).trans
    (add_le_add hbase (err_sum_step Cs cs x1 hCs hcs hx1 J))).trans (by gcongr)

private lemma top_generic_c {c : ℕ} {pWin : ℕ → ℝ → ℝ} {Kt x0 : ℝ} (P v : ℝ) (N0 : ℕ)
    (hN0 : 1 ≤ N0) (hTop : OddCNDM2BoundsContract c pWin Kt x0) (hv1 : 1 ≤ v) (hx0e : x0 ≤ Real.exp v)
    (hwin : ∀ y : ℝ, (Real.exp v) ^ taoAlphaC ≤ y → pWin N0 y ≤ P) (X : ℝ) (hX : (Real.exp v) ^ (taoAlphaC ^ 2) ≤ X) :
    oddSyracuseBadRatioC c N0 X ≤ Kt * (64000 * v⁻¹ + v ^ (-(1 / 40 : ℝ))) + 2 * P := by
  have ha := taoAlphaC_pos; have ha1 := taoAlphaC_gt_one
  have hv0 : 0 < v := by linarith
  have hev0 := Real.exp_pos v
  have hX1 : 1 ≤ X := (Real.one_le_rpow (Real.one_le_exp hv0.le) (by positivity)).trans hX; set q := X ^ (taoAlphaC ^ 2)⁻¹
  have hqge : Real.exp v ≤ q := (by rw [← Real.rpow_mul hev0.le, mul_inv_cancel₀ (by positivity), Real.rpow_one] :
    Real.exp v = ((Real.exp v) ^ (taoAlphaC ^ 2)) ^ (taoAlphaC ^ 2)⁻¹).trans_le (Real.rpow_le_rpow (by positivity) hX (by positivity))
  have hyge : (Real.exp v) ^ taoAlphaC ≤ X ^ taoAlphaC⁻¹ := (by rw [← Real.rpow_mul hev0.le]; congr 1; field_simp :
    (Real.exp v) ^ taoAlphaC = ((Real.exp v) ^ (taoAlphaC ^ 2)) ^ taoAlphaC⁻¹).trans_le (Real.rpow_le_rpow (by positivity) hX (by positivity))
  have hXge : Real.exp v ≤ X := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp hv0.le) (by nlinarith : (1 : ℝ) ≤ taoAlphaC ^ 2)
    rw [Real.rpow_one] at h1; exact h1.trans hX
  have he : (Real.exp v) ^ (-(1 / 32000 : ℝ)) ≤ 32000 * v⁻¹ := by
    rw [← Real.exp_mul, show v * -(1 / 32000 : ℝ) = -(v / 32000) by ring]
    exact (exp_neg_le_inv (v / 32000) (by positivity)).trans_eq (by field_simp)
  have hXa := (Real.rpow_le_rpow_of_nonpos hev0 hXge (by norm_num)).trans he
  have hqa := (Real.rpow_le_rpow_of_nonpos hev0 hqge (by norm_num)).trans he
  have hlq : v ≤ Real.log q := by rw [← Real.log_exp v]; exact Real.log_le_log hev0 hqge
  have hla : (Real.log q) ^ (-(1 / 40 : ℝ)) ≤ v ^ (-(1 / 40 : ℝ)) := Real.rpow_le_rpow_of_nonpos hv0 hlq (by norm_num)
  have htop' : oddSyracuseBadRatioC c N0 X ≤ Kt * (X ^ (-(1 / 32000 : ℝ)) + q ^ (-(1 / 32000 : ℝ)) +
      (Real.log q) ^ (-(1 / 40 : ℝ))) + 2 * pWin N0 (X ^ taoAlphaC⁻¹) := hTop.2.2 N0 hN0 X hX1 (hx0e.trans hqge)
  linarith [hwin _ hyge, mul_le_mul_of_nonneg_left (by linarith : X ^ (-(1 / 32000 : ℝ)) +
    q ^ (-(1 / 32000 : ℝ)) + (Real.log q) ^ (-(1 / 40 : ℝ)) ≤ 64000 * v⁻¹ + v ^ (-(1 / 40 : ℝ))) hTop.1]
private lemma small_uniform_c {c : ℕ} (hc : c % 2 = 1) (C rate : ℝ) (hC : 0 < C) (L0 : ℕ)
    (hB : FixedBarrierBoundC c C rate L0) (N0 : ℕ) (hN0 : 1 ≤ N0) (hL : L0 ≤ Nat.log 2 N0)
    (v X : ℝ) (hX2 : 2 ≤ X) (hX : X < (Real.exp v) ^ (taoAlphaC ^ 2)) :
    oddSyracuseBadRatioC c N0 X ≤ 2 * (C * (taoAlphaC ^ 2 * v / Real.log 2 + 1) *
      ((Nat.log 2 N0 : ℝ) + 1) * Real.exp (-(rate * Nat.log 2 N0))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num); set F := ⌊X⌋₊; have hX0 : 0 < X := by linarith
  have hF2 : 2 ≤ F := Nat.le_floor (by exact_mod_cast hX2); set t := Nat.log 2 F + 1
  have hFt : F < 2 ^ t := Nat.lt_pow_succ_log_self (by norm_num) F
  have htF : 2 ^ t ≤ 2 * F := by rw [show t = Nat.log 2 F + 1 from rfl, pow_succ]; have := Nat.pow_log_le_self 2 (by omega : F ≠ 0); omega
  have htv : (t : ℝ) ≤ taoAlphaC ^ 2 * v / Real.log 2 + 1 := by
    have h1 : (2 : ℝ) ^ Nat.log 2 F ≤ F := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : F ≠ 0)
    have h2 : (Nat.log 2 F : ℝ) * Real.log 2 ≤ Real.log X := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (h1.trans (Nat.floor_le hX0.le))
    have h3 : Real.log X < taoAlphaC ^ 2 * v := by have := Real.log_lt_log hX0 hX; rwa [Real.log_rpow (Real.exp_pos v), Real.log_exp] at this
    have h4 : (Nat.log 2 F : ℝ) ≤ taoAlphaC ^ 2 * v / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    have htcast : (t : ℝ) = (Nat.log 2 F : ℝ) + 1 := by dsimp only [t]; push_cast; rfl
    linarith
  have he := e_fixed_c C rate hC L0 hB N0 hN0 hL t; unfold eC at he; rw [div_le_iff₀ (by positivity)] at he
  have hcount : (oddSyracuseBadCountC c N0 F : ℝ) ≤ (EC c N0 (2 ^ t) : ℝ) := by exact_mod_cast (oddSyracuseBadCountC_le_EC hc).trans (EC_mono c N0 (by omega))
  have h2t : (2 : ℝ) ^ t ≤ 2 * X := by
    have h2F : ((2 ^ t : ℕ) : ℝ) ≤ 2 * (F : ℝ) := by exact_mod_cast htF
    push_cast at h2F; linarith [Nat.floor_le hX0.le]
  have hC' : 0 ≤ C := hC.le; have hQ : 0 ≤ C * (t : ℝ) * ((Nat.log 2 N0 : ℝ) + 1) * Real.exp (-(rate * Nat.log 2 N0)) := by positivity
  have hK : 0 ≤ C * (((Nat.log 2 N0 : ℕ) : ℝ) + 1) * Real.exp (-(rate * Nat.log 2 N0)) := by positivity
  unfold oddSyracuseBadRatioC; rw [div_le_iff₀ hX0]
  calc (oddSyracuseBadCountC c N0 F : ℝ)
      ≤ (C * (t : ℝ) * ((Nat.log 2 N0 : ℝ) + 1) * Real.exp (-(rate * Nat.log 2 N0))) * 2 ^ t := hcount.trans he
    _ ≤ (C * (t : ℝ) * ((Nat.log 2 N0 : ℝ) + 1) * Real.exp (-(rate * Nat.log 2 N0))) * (2 * X) := by gcongr
    _ ≤ (C * (taoAlphaC ^ 2 * v / Real.log 2 + 1) * ((Nat.log 2 N0 : ℝ) + 1) * Real.exp (-(rate * Nat.log 2 N0))) * (2 * X) := by gcongr
    _ = _ := by ring

private lemma rate_to_N0 (c1 : ℝ) (hc1 : 0 < c1) (N0 : ℕ) (hN0 : 1 ≤ N0) :
    ((Nat.log 2 N0 : ℝ) + 1) * Real.exp (-(c1 * Nat.log 2 N0)) ≤
      (1 + 2 / c1) * Real.exp (c1 / 2) * (N0 : ℝ) ^ (-(c1 / (2 * Real.log 2))) := by
  set L := Nat.log 2 N0; have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN0pos : (0 : ℝ) < N0 := by exact_mod_cast (by omega : 0 < N0)
  have h1 : (L : ℝ) * Real.exp (-(c1 * L / 2)) ≤ 2 / c1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ hc1]
    nlinarith [Real.add_one_le_exp (c1 * L / 2), Nat.cast_nonneg (α := ℝ) L]
  have h2 : Real.exp (-(c1 * L / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) L])
  have hlogN0 : Real.log N0 < ((L : ℝ) + 1) * Real.log 2 := by
    have := Real.log_lt_log hN0pos (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N0 : (N0 : ℝ) < 2 ^ (L + 1))
    rw [Real.log_pow] at this; push_cast at this; linarith
  have h3 : Real.exp (-(c1 * L / 2)) ≤ Real.exp (c1 / 2) * (N0 : ℝ) ^ (-(c1 / (2 * Real.log 2))) := by
    rw [Real.rpow_def_of_pos hN0pos, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hlogN0.le (by positivity : 0 ≤ c1 / (2 * Real.log 2))
    nlinarith [show ((L : ℝ) + 1) * Real.log 2 * (c1 / (2 * Real.log 2)) = c1 * (L + 1) / 2 by field_simp]
  have hA : 0 ≤ Real.exp (-(c1 * L / 2)) := (Real.exp_pos _).le
  calc ((L : ℝ) + 1) * Real.exp (-(c1 * L))
      = ((L : ℝ) * Real.exp (-(c1 * L / 2)) + Real.exp (-(c1 * L / 2))) * Real.exp (-(c1 * L / 2)) := by
        rw [show Real.exp (-(c1 * L)) = Real.exp (-(c1 * L / 2)) * Real.exp (-(c1 * L / 2)) by rw [← Real.exp_add]; ring_nf]; ring
    _ ≤ (2 / c1 + 1) * Real.exp (-(c1 * L / 2)) := mul_le_mul_of_nonneg_right (by linarith) hA
    _ ≤ (2 / c1 + 1) * (Real.exp (c1 / 2) * (N0 : ℝ) ^ (-(c1 / (2 * Real.log 2)))) := by gcongr
    _ = _ := by ring
private lemma n0_le_exp_v_of_sq_guard {N0 L : ℕ} {rate : ℝ} (hL : 1 ≤ L)
    (hLc : 16 / rate ^ 2 ≤ (L : ℝ)) (hlog2 : Real.log 2 < 1) (hrate : 0 < rate)
    (hlog : Nat.log 2 N0 = L) : (N0 : ℝ) ≤ Real.exp (Real.exp (rate * (L : ℝ) / 2)) := by
  have hN0lt : (N0 : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast (hlog ▸ Nat.lt_pow_succ_log_self (by norm_num) N0)
  have hq : (rate * (L : ℝ) / 2) ^ 2 / 2 ≤ Real.exp (rate * (L : ℝ) / 2) := by
    simpa using Real.pow_div_factorial_le_exp (x := rate * (L : ℝ) / 2) (by positivity) 2
  have h1 : 16 ≤ rate ^ 2 * (L : ℝ) := by rw [div_le_iff₀ (by positivity)] at hLc; linarith
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rw [show (2 : ℝ) ^ (L + 1) = Real.exp (((L : ℝ) + 1) * Real.log 2) by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf] at hN0lt
  exact hN0lt.le.trans (Real.exp_le_exp.mpr ((by nlinarith : ((L : ℝ) + 1) * Real.log 2 ≤ (rate * (L : ℝ) / 2) ^ 2 / 2).trans hq))
private lemma v_facts_c (rate cs L v c1 : ℝ) (hr : 0 < rate) (hcs : 0 < cs) (hL : 0 ≤ L)
    (hv : v = Real.exp (rate * L / 2)) (hc1 : c1 = rate * min (1 / 80) (cs / 2)) :
    v * Real.exp (-(rate * L)) ≤ Real.exp (-(c1 * L)) ∧ Real.exp (-(rate * L)) ≤ Real.exp (-(c1 * L)) ∧
    v⁻¹ ≤ Real.exp (-(c1 * L)) ∧ v ^ (-(1 / 40 : ℝ)) ≤ Real.exp (-(c1 * L)) ∧ v ^ (-cs) ≤ Real.exp (-(c1 * L)) := by
  have hc1a : c1 * L ≤ rate * L / 80 := by nlinarith [show c1 ≤ rate / 80 by rw [hc1]; linarith [mul_le_mul_of_nonneg_left (min_le_left (1 / 80 : ℝ) (cs / 2)) hr.le]]
  have hc1b : c1 * L ≤ cs * (rate * L / 2) := by nlinarith [show c1 ≤ rate * (cs / 2) by rw [hc1]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le]
  have hc1pos : 0 ≤ c1 * L := by rw [hc1]; exact mul_nonneg (mul_pos hr (lt_min (by norm_num) (by linarith))).le hL
  have hlogv : Real.log v = rate * L / 2 := by rw [hv]; exact Real.log_exp _
  have hvpos : 0 < v := by rw [hv]; exact Real.exp_pos _
  exact ⟨by rw [hv, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_exp.mpr (by nlinarith),
    by rw [hv, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by nlinarith),
    by rw [Real.rpow_def_of_pos hvpos, hlogv]; exact Real.exp_le_exp.mpr (by nlinarith),
    by rw [Real.rpow_def_of_pos hvpos, hlogv]; exact Real.exp_le_exp.mpr (by nlinarith)⟩
private lemma arith_small_c (R C a v eL eL1 L : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) (hL : 0 ≤ L + 1)
    (h : R ≤ 2 * (C * (a * v + 1) * (L + 1) * eL)) (fa : v * eL ≤ eL1) (fb : eL ≤ eL1) :
    R ≤ 2 * C * (a + 1) * ((L + 1) * eL1) := by
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (a * v + 1) * eL ≤ (a + 1) * eL1) (mul_nonneg hC hL)]
private lemma arith_large_c (R Kt C a K1 v vinv v40 vcs eL eL1 L : ℝ) (hKt : 0 ≤ Kt)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hK1 : 0 ≤ K1) (hL : 1 ≤ L + 1) (heL1 : 0 ≤ eL1)
    (h : R ≤ Kt * (64000 * vinv + v40) + 2 * (16 * (C * (a * v + 2) * (L + 1) * eL) + K1 * vcs))
    (fa : v * eL ≤ eL1) (fb : eL ≤ eL1) (fc : vinv ≤ eL1) (fd : v40 ≤ eL1) (fe : vcs ≤ eL1) :
    R ≤ (Kt * 64001 + 2 * (16 * C * (a + 2) + K1)) * ((L + 1) * eL1) := by
  have hLe : eL1 ≤ (L + 1) * eL1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (a * v + 2) * eL ≤ (a + 2) * eL1) (mul_nonneg hC (by linarith : 0 ≤ L + 1)),
    mul_le_mul_of_nonneg_left (fe.trans hLe) hK1,
    mul_le_mul_of_nonneg_left (by nlinarith : 64000 * vinv + v40 ≤ 64001 * ((L + 1) * eL1)) hKt]

/-! ## 4. Assembly, `LandsBelowC` Bridge, Corollaries, & `PT #323` Pairing -/

theorem odd_c_syracuse_uniform_of_contracts {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (pWin : ℕ → ℝ → ℝ) {Cs cs Xs Kt x0 : ℝ}
    (hStep : OddCMazurOneStepContract c pWin Cs cs Xs)
    (hTop : OddCNDM2BoundsContract c pWin Kt x0) (hcs_eq : cs = 1 / 40) :
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℝ, 2 ≤ X →
      oddSyracuseBadRatioC c N0 X ≤ K * (N0 : ℝ) ^ (-c_prime_full_e2) := by
  obtain ⟨C, hC, L0, hB⟩ := fixedBarrier_failure_count_rate_odd_c hc hc3
  have hCs := hStep.1; have hcs := hStep.2.1; have hKt := hTop.1; have hr := cB_odd_c_pos; have ha := taoAlphaC_pos; have ha1 := taoAlphaC_gt_one
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  set K1 : ℝ := 2 * Cs / (1 - taoAlphaC ^ (-cs)); have hK1 : 0 ≤ K1 := div_nonneg (by linarith) (by linarith [Real.rpow_lt_one_of_one_lt_of_neg ha1 (by linarith : -cs < 0)])
  set c1 : ℝ := cB_odd_c * min (1 / 80) (cs / 2); have hc1 : 0 < c1 := mul_pos hr (lt_min (by norm_num) (by linarith))
  have hc'_eq : c1 / (2 * Real.log 2) = c_prime_full_e2 := by dsimp only [c1]; rw [hcs_eq]; rfl
  set Mth : ℝ := max (max ((2 : ℝ) ^ (10000 : ℕ)) Xs) (max x0 1)
  set Lstar : ℕ := max L0 (max ⌈16 / cB_odd_c ^ 2⌉₊ (logStartupGuard Mth cB_odd_c)) + 1
  set K3 : ℝ := Kt * 64001 + 2 * (16 * C * (taoAlphaC ^ 3 / Real.log 2 + 2) + K1) + 2 * C * (taoAlphaC ^ 2 / Real.log 2 + 1)
  set Kbig : ℝ := K3 * ((1 + 2 / c1) * Real.exp (c1 / 2)); set K : ℝ := max Kbig (2 * ((2 : ℝ) ^ Lstar) ^ c_prime_full_e2)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun N0 hN0 X hX => ?_⟩
  have hN0pos : (0 : ℝ) < N0 := by exact_mod_cast (by omega : 0 < N0)
  set L := Nat.log 2 N0
  by_cases hsmall : L < Lstar
  · have hN0lt : (N0 : ℝ) ≤ (2 : ℝ) ^ Lstar := by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) N0).le.trans (Nat.pow_le_pow_right (by norm_num) hsmall)
    have hpow := Real.rpow_le_rpow hN0pos.le hN0lt c_prime_full_e2_pos.le
    have hcancel : (N0 : ℝ) ^ c_prime_full_e2 * (N0 : ℝ) ^ (-c_prime_full_e2) = 1 := by rw [← Real.rpow_add hN0pos]; simp
    have hp := Real.rpow_pos_of_pos hN0pos (-c_prime_full_e2)
    calc oddSyracuseBadRatioC c N0 X ≤ 1 := oddSyracuseBadRatioC_le_one c N0 (by linarith)
      _ ≤ (2 * ((2 : ℝ) ^ Lstar) ^ c_prime_full_e2) * (N0 : ℝ) ^ (-c_prime_full_e2) := by nlinarith
      _ ≤ K * (N0 : ℝ) ^ (-c_prime_full_e2) := by gcongr; exact le_max_right _ _
  · push Not at hsmall
    have hL0 : L0 ≤ L := le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) hsmall
    have hL1N : 1 ≤ L := (Nat.succ_pos _).trans_le hsmall; have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1N
    have hLc : 16 / cB_odd_c ^ 2 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_succ _)).trans hsmall)
    have hLlog : logStartupGuard Mth cB_odd_c ≤ L := (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_succ _)).trans hsmall
    set v : ℝ := Real.exp (cB_odd_c * (L : ℝ) / 2); have hv1 : 1 ≤ v := Real.one_le_exp (by positivity)
    have hevM : Mth ≤ Real.exp v := (exp_half_rate_ge_of_logStartupGuard hr hLlog).trans (by linarith [Real.add_one_le_exp v])
    have hwin := window_uniform_c C cB_odd_c hC L0 hB hStep N0 hN0 hL0 v (by linarith)
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hevM) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hevM) (n0_le_exp_v_of_sq_guard hL1N hLc hl2' hr rfl)
    obtain ⟨fa, fb, fc, fd, fe⟩ := v_facts_c cB_odd_c cs L v c1 hr hcs (Nat.cast_nonneg L) rfl rfl
    have hgoal : oddSyracuseBadRatioC c N0 X ≤ K3 * (((L : ℝ) + 1) * Real.exp (-(c1 * L))) := by
      by_cases hXs : X < (Real.exp v) ^ (taoAlphaC ^ 2)
      · have hs := small_uniform_c hc C cB_odd_c hC L0 hB N0 hN0 hL0 v X hX hXs
        rw [show taoAlphaC ^ 2 * v / Real.log 2 = taoAlphaC ^ 2 / Real.log 2 * v by ring] at hs
        have h' := arith_small_c _ C (taoAlphaC ^ 2 / Real.log 2) v _ _ (L : ℝ) hC.le (by positivity) (by linarith) hs fa fb
        exact h'.trans (mul_le_mul_of_nonneg_right (by dsimp only [K3]; linarith [show 0 ≤ Kt * 64001 + 2 * (16 * C * (taoAlphaC ^ 3 / Real.log 2 + 2) + K1) by positivity]) (by positivity))
      · push Not at hXs
        have ht := top_generic_c _ v N0 hN0 hTop hv1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hevM) hwin X hXs
        rw [show taoAlphaC ^ 3 * v / Real.log 2 = taoAlphaC ^ 3 / Real.log 2 * v by ring] at ht
        have h' := arith_large_c _ Kt C (taoAlphaC ^ 3 / Real.log 2) K1 v v⁻¹ _ _ _ _ (L : ℝ) hKt hC.le (by positivity) hK1 (by linarith) (Real.exp_pos _).le ht fa fb fc fd fe
        exact h'.trans (mul_le_mul_of_nonneg_right (by dsimp only [K3]; linarith [show 0 ≤ 2 * C * (taoAlphaC ^ 2 / Real.log 2 + 1) by positivity]) (by positivity))
    have hrate := rate_to_N0 c1 hc1 N0 hN0; rw [hc'_eq] at hrate
    exact (hgoal.trans (mul_le_mul_of_nonneg_left hrate (by positivity))).trans <| by
      have hp := Real.rpow_pos_of_pos hN0pos (-c_prime_full_e2)
      calc K3 * ((1 + 2 / c1) * Real.exp (c1 / 2) * (N0 : ℝ) ^ (-c_prime_full_e2)) = Kbig * (N0 : ℝ) ^ (-c_prime_full_e2) := by dsimp only [Kbig]; ring
        _ ≤ K * (N0 : ℝ) ^ (-c_prime_full_e2) := by gcongr; exact le_max_left _ _
private lemma AC_bound_c {c : ℕ} (hc : c % 2 = 1) (N0 : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hO : ∀ Y : ℕ, (oddSyracuseBadCountC c N0 Y : ℝ) ≤ ε * Y) : ∀ X : ℕ, (AC c N0 X : ℝ) ≤ 2 * ε * X := fun X => by
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    rcases Nat.eq_zero_or_pos X with rfl | hpos
    · simp [AC]
    · set S := (Finset.Icc 1 X).filter (ExcShortcutC c N0)
      have hsplit : S.card = (S.filter (fun n => n % 2 = 1)).card + (S.filter (fun n => ¬ n % 2 = 1)).card := (Finset.card_filter_add_card_filter_not _).symm
      have hodd : (S.filter (fun n => n % 2 = 1)).card ≤ oddSyracuseBadCountC c N0 X :=
        Finset.card_le_card fun n hn => by
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          exact ⟨hn.1.1, hn.1.1.1, hn.2, fun k => by obtain ⟨t, ht⟩ := syr_iterate_in_shortcut_orbit hc hn.2 hn.1.1.1 k; rw [← ht]; exact hn.1.2 t⟩
      have heven : (S.filter (fun n => ¬ n % 2 = 1)).card ≤ AC c N0 (X / 2) :=
        Finset.card_le_card_of_injOn (fun n => n / 2)
          (fun n hn => by
            simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn ⊢
            exact ⟨⟨by omega, Nat.div_le_div_right hn.1.1.2⟩, fun k => by have hk := hn.1.2 (k + 1); rwa [Function.iterate_succ_apply, collatzShortcutC_of_even (by omega)] at hk⟩)
          (fun a ha b hb hab => by simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at ha hb; dsimp only at hab; omega)
      have hrec : (AC c N0 X : ℝ) ≤ (oddSyracuseBadCountC c N0 X : ℝ) + (AC c N0 (X / 2) : ℝ) := by
        change (S.card : ℝ) ≤ _; exact_mod_cast (hsplit.symm ▸ Nat.add_le_add hodd heven)
      nlinarith [ih (X / 2) (Nat.div_lt_self hpos (by norm_num)), (Nat.cast_div_le : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2), hO X]

theorem odd_c_uniform_fixed_barrier_of_mazur_contracts
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) (pWin : ℕ → ℝ → ℝ) {Cs cs Xs Kt x0 : ℝ}
    (hStep : OddCMazurOneStepContract c pWin Cs cs Xs)
    (hTop : OddCNDM2BoundsContract c pWin Kt x0) (hcs_eq : cs = 1 / 40) :
    ∃ K : ℝ, UniformFixedBarrierUpperBound c K c_prime_full_e2 := by
  obtain ⟨Ks, hKs, hSyr⟩ := odd_c_syracuse_uniform_of_contracts hc hc3 pWin hStep hTop hcs_eq
  set Kfull : ℝ := max 1 (2 * Ks * (2 : ℝ) ^ c_prime_full_e2)
  refine ⟨Kfull, lt_of_lt_of_le one_pos (le_max_left _ _), c_prime_full_e2_pos, fun M hM N hMN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hM1 : M = 1
  · subst hM1; rw [Nat.cast_one, Real.one_rpow, mul_one]; exact (natDensity_bounds {y : ℕ | ¬ LandsBelowC c 1 y} N).2.trans (le_max_left _ _)
  · set N0 := M - 1; have hN0 : 1 ≤ N0 := by omega
    set ε : ℝ := Ks * (N0 : ℝ) ^ (-c_prime_full_e2)
    have hO : ∀ Y : ℕ, (oddSyracuseBadCountC c N0 Y : ℝ) ≤ ε * Y := fun Y => by
      rcases Nat.lt_or_ge Y 2 with hY | hY
      · rw [oddSyracuseBadCountC_small c N0 Y hN0 (by omega)]; simp; positivity
      · have hr := hSyr N0 hN0 Y (by exact_mod_cast hY); unfold oddSyracuseBadRatioC at hr
        rwa [Nat.floor_natCast, div_le_iff₀ (by exact_mod_cast (by omega : 0 < Y))] at hr
    have hdens : natDensity {y : ℕ | ¬ LandsBelowC c M y} N ≤ 2 * ε := by
      unfold natDensity natCount; rw [div_le_iff₀ hNpos]
      have hcard : ((Finset.Ico 1 (N + 1)).filter (· ∈ {y : ℕ | ¬ LandsBelowC c M y})).card ≤ AC c N0 N :=
        Finset.card_le_card fun y hy => by
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Set.mem_ofPred_eq, LandsBelowC, ExcShortcutC, not_exists, not_lt] at hy ⊢
          exact ⟨⟨hy.1.1, by omega⟩, fun k => by have := hy.2 k; omega⟩
      refine le_trans ?_ (AC_bound_c hc N0 ε (by positivity) hO N)
      convert (by exact_mod_cast hcard : (((Finset.Ico 1 (N + 1)).filter (· ∈ {y : ℕ | ¬ LandsBelowC c M y})).card : ℝ) ≤ (AC c N0 N : ℝ)) using 2
      congr! 1; ext x; simp only [Finset.mem_filter]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM2 : (M : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast (show M ≤ 2 * (M - 1) by omega)
    have hhalf : (M : ℝ) / 2 ≤ (N0 : ℝ) := by linarith
    have hpow : (N0 : ℝ) ^ (-c_prime_full_e2) ≤ (2 : ℝ) ^ c_prime_full_e2 * (M : ℝ) ^ (-c_prime_full_e2) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith [c_prime_full_e2_pos])).trans_eq
        (by rw [Real.div_rpow hMpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm])
    calc natDensity {y : ℕ | ¬ LandsBelowC c M y} N ≤ 2 * Ks * (N0 : ℝ) ^ (-c_prime_full_e2) := by linarith
      _ ≤ (2 * Ks * (2 : ℝ) ^ c_prime_full_e2) * (M : ℝ) ^ (-c_prime_full_e2) := by linarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 * Ks)]
      _ ≤ Kfull * (M : ℝ) ^ (-c_prime_full_e2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hMpos.le _)

theorem odd_c_upper_density_limsup_of_mazur_contracts
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) (pWin : ℕ → ℝ → ℝ) {Cs cs Xs Kt x0 : ℝ}
    (hStep : OddCMazurOneStepContract c pWin Cs cs Xs)
    (hTop : OddCNDM2BoundsContract c pWin Kt x0) (hcs_eq : cs = 1 / 40) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 1 ≤ M →
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (natDensity {y : ℕ | ¬ LandsBelowC c M y}) ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (natDensity {y : ℕ | ¬ LandsBelowC c M y}) ∧
      Filter.limsup (natDensity {y : ℕ | ¬ LandsBelowC c M y}) Filter.atTop ≤ K * (M : ℝ) ^ (-c_prime_full_e2) := by
  obtain ⟨K, hK, _, hbd⟩ := odd_c_uniform_fixed_barrier_of_mazur_contracts hc hc3 pWin hStep hTop hcs_eq
  exact ⟨K, hK, fun M hM => ⟨natDensity_isBoundedUnder_le _, natDensity_isCoboundedUnder_le _,
    Filter.limsup_le_of_le (natDensity_isCoboundedUnder_le _) <| by
      filter_upwards [Filter.eventually_ge_atTop M] with N hN; exact hbd M hM N hN⟩⟩

theorem odd_c_lundberg_two_pincer_paired_with_pt325
    {c N₀ : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) (pWin : ℕ → ℝ → ℝ) {c₀ Cs cs Xs Kt x0 : ℝ}
    (hfloor : UniformPositivePredecessorFloor c c₀) (hStep : OddCMazurOneStepContract c pWin Cs cs Xs)
    (hTop : OddCNDM2BoundsContract c pWin Kt x0) (hcs_eq : cs = 1 / 40)
    (hcyc : IsOddSyrCycleC c N₀) (hN₀ : 2 ≤ N₀) :
    ∃ K : ℝ, 0 < K ∧ c₀ / (2 * (N₀ : ℝ)) ≤ K * ((N₀ - 1 : ℕ) : ℝ) ^ (-c_prime_full_e2) ∧
      (1 < c_prime_full_e2 → (N₀ : ℝ) ≤ 1 + (2 * K / c₀) ^ (1 / (c_prime_full_e2 - 1))) := by
  obtain ⟨K, hU⟩ := odd_c_uniform_fixed_barrier_of_mazur_contracts hc hc3 pWin hStep hTop hcs_eq
  exact ⟨K, hU.1, two_pincer_lundberg_ineq_and_ceiling hc hc3 hfloor hU hcyc hN₀⟩

/-! ## 5. Non-Vacuity Witnesses & Principal Declaration (`PT-326` Stage 2A) -/

theorem exists_nonvacuous_window_dyadic_dominance (c : ℕ) :
    ∃ pWin : ℕ → ℝ → ℝ, OddCWindowDyadicDominance c pWin := by
  refine ⟨fun N0 y =>
    let I := Finset.Icc (Nat.log 2 ⌈y⌉₊) (Nat.log 2 ⌊y ^ taoAlphaC⌋₊)
    if h : I.Nonempty then I.sup' h (fun ℓ => eC c N0 (ℓ + 1)) else 0, fun N0 y hy B hB => ?_⟩
  set I := Finset.Icc (Nat.log 2 ⌈y⌉₊) (Nat.log 2 ⌊y ^ taoAlphaC⌋₊); have hg := dyadic_log_gap_c hy
  have hne : I.Nonempty := ⟨Nat.log 2 ⌈y⌉₊, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  dsimp only; rw [dite_eq_left hne]; linarith [Finset.sup'_le hne _ hB, (eC_nonneg c N0 _).trans (hB _ hne.choose_spec)]
theorem pt326_stage2a_nonvacuity_witness :
    IsOddSyrCycleC 5 19 ∧ IsOddSyrCycleC 5 23 ∧ (collatzShortcutC 5)^[5] 19 = 19 ∧
    (collatzShortcutC 5)^[5] 23 = 23 ∧ 0 < c_prime_full_e2 ∧ c_prime_full_e2 < 1 ∧
    (∃ pWin : ℕ → ℝ → ℝ, OddCWindowDyadicDominance 5 pWin) := by
  have hs := three_x_plus_5_shaik_nonvacuity_witness
  exact ⟨three_x_plus_5_cycle_19, three_x_plus_5_cycle_23, hs.1, hs.2.1,
    c_prime_full_e2_pos, c_prime_full_e2_lt_one, exists_nonvacuous_window_dyadic_dominance 5⟩
/-- **Principal Declaration (`PT-326` Stage 2A):** conditional odd-`c` Shaik and Mazur
    two-piece stitching bridge (`is_unconditional = false`, `collatz_conjecture_closed = false`). -/
theorem odd_c_shaik_mazur_two_piece_stitch_core :
    c_prime_full_e2 = cB_odd_c / (160 * Real.log 2) ∧ 0 < c_prime_full_e2 ∧ c_prime_full_e2 < 1 ∧
    (∀ Mth rate : ℝ, 0 < rate → logStartupGuard Mth rate ≤ Nat.ceil (2 * max 1 Mth / rate)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ (pWin : ℕ → ℝ → ℝ) {Cs cs Xs Kt x0 : ℝ},
      OddCMazurOneStepContract c pWin Cs cs Xs → OddCNDM2BoundsContract c pWin Kt x0 → cs = 1 / 40 →
      ∃ K : ℝ, UniformFixedBarrierUpperBound c K c_prime_full_e2) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ (pWin : ℕ → ℝ → ℝ) {Cs cs Xs Kt x0 : ℝ},
      OddCMazurOneStepContract c pWin Cs cs Xs → OddCNDM2BoundsContract c pWin Kt x0 → cs = 1 / 40 →
      ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 1 ≤ M →
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (natDensity {y : ℕ | ¬ LandsBelowC c M y}) ∧
        Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (natDensity {y : ℕ | ¬ LandsBelowC c M y}) ∧
        Filter.limsup (natDensity {y : ℕ | ¬ LandsBelowC c M y}) Filter.atTop ≤ K * (M : ℝ) ^ (-c_prime_full_e2)) ∧
    (∀ {c N₀ : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ (pWin : ℕ → ℝ → ℝ) {c₀ Cs cs Xs Kt x0 : ℝ},
      UniformPositivePredecessorFloor c c₀ → OddCMazurOneStepContract c pWin Cs cs Xs →
      OddCNDM2BoundsContract c pWin Kt x0 → cs = 1 / 40 → IsOddSyrCycleC c N₀ → 2 ≤ N₀ →
      ∃ K : ℝ, 0 < K ∧ c₀ / (2 * (N₀ : ℝ)) ≤ K * ((N₀ - 1 : ℕ) : ℝ) ^ (-c_prime_full_e2) ∧
        (1 < c_prime_full_e2 → (N₀ : ℝ) ≤ 1 + (2 * K / c₀) ^ (1 / (c_prime_full_e2 - 1)))) ∧
    (IsOddSyrCycleC 5 19 ∧ IsOddSyrCycleC 5 23 ∧ (collatzShortcutC 5)^[5] 19 = 19 ∧
      (collatzShortcutC 5)^[5] 23 = 23 ∧ 0 < c_prime_full_e2 ∧ c_prime_full_e2 < 1 ∧
      (∃ pWin : ℕ → ℝ → ℝ, OddCWindowDyadicDominance 5 pWin)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨c_prime_full_e2_eq, c_prime_full_e2_pos, c_prime_full_e2_lt_one, logStartupGuard_le_linear,
    fun hc hc3 pWin _ _ _ _ _ hS hT hcs => odd_c_uniform_fixed_barrier_of_mazur_contracts hc hc3 pWin hS hT hcs,
    fun hc hc3 pWin _ _ _ _ _ hS hT hcs => odd_c_upper_density_limsup_of_mazur_contracts hc hc3 pWin hS hT hcs,
    fun hc hc3 pWin _ _ _ _ _ _ hf hS hT hcs hcyc hN0 => odd_c_lundberg_two_pincer_paired_with_pt325 hc hc3 pWin hf hS hT hcs hcyc hN0,
    pt326_stage2a_nonvacuity_witness, ⟨false, rfl⟩⟩

end PostTaoBridge.OddCShaikMazurTwoPieceStitchCore

/- APAF Bioinformatics | OddCShaikMazurTwoPieceStitchCore.lean | Approved | 2026-12-29 -/
