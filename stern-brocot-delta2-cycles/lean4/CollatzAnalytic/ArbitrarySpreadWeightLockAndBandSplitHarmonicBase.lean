/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AllSliceWuSpreadAndKappaOneZigZagCollapseCore
import CollatzAnalytic.ZeroCarryHighWordPointConvolutionCore
import CollatzAnalytic.SyracusePolyBoxDiscrepancyLock
import CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
import CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore

/-!
# Arbitrary-Spread Weight Lock `c₁(M_sp) S^{1/H₂}` & Band-Split Valley Harmonic (`Track 52B` Part 1)

Bypasses `DE-0120` (`M_* ≈ 5.70834` spectral transition on single-scale tube matrices) for **every**
spread `M_sp ≥ 2` across all convergent and non-convergent shortcut slices:

1. **`bounded_spread_subword_weight_lock`:** Every length-`k` subword (`k ≤ 3 * x_low`) inside
   `x_low ≤ x_t ≤ M_sp * x_low` has weight locked in `[p₀ k - Δ, p₀ k + Δ]` (`p₀ = log 2 / log 3`,
   `Δ = log M_sp / log 3 + 1`).
2. **`tangent_line_binomial_strip_card_bound`:** Direct binomial tangent bound caps length-`k` binary
   words in the strip by `(2 * Δ + 2) * 2 ^ (Δ * |H₂'(p₀)|) * 2 ^ (H₂(p₀) * k)`.
3. **`all_slice_arbitrary_spread_superlinear_weight_lock`:** Unconditionally for every `M_sp ≥ 2`,
   `c₁(M_sp) * S ^ (1 / H₂(log₃ 2)) ≤ x_low` (and `S ^ (10526 / 10000)` via `binEntropy_p0_bounds`).
4. **`band_split_valley_harmonic_xmin_bound` & `kappa_one_plus_eps_arbitrary_spread_forces_power_valleys`:**
   Under `HasTwoLogMeasure (1 + ε) C_κ` (`0 < ε < 1 / H₂(log₃ 2) - 1`), arbitrary bounded-spread
   cycles force `|V| ≥ c₂ * P ^ (1 / H₂(log₃ 2) - 1 - ε)` for large `P`.
-/

namespace CollatzAnalytic.ArbitrarySpreadWeightLockAndBandSplitHarmonicBase

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.DiscrepancyRepetitionPinch
open CollatzAnalytic.SharpEntropyValleyAndCarryModes
open CollatzAnalytic.SyracusePolyBoxDiscrepancyLock
open CollatzAnalytic
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore

/-! ## 1. Subword Weight Lock & Binomial Tangent-Line Strip Bound -/

private lemma pow_two_iterShortcut_le_prod (x_low : ℕ) (hx_low : 1 ≤ x_low) :
    ∀ k x₀ : ℕ, (∀ j < k, x_low ≤ iterShortcut j x₀) →
      (2 : ℝ) ^ k * (iterShortcut k x₀ : ℝ) ≤
        (3 : ℝ) ^ shortcutOnes (parityVec k x₀) *
          (1 + 1 / (3 * (x_low : ℝ))) ^ shortcutOnes (parityVec k x₀) * (x₀ : ℝ) := by
  intro k
  induction k with
  | zero => intro x₀ _; simp [iterShortcut, parityVec, shortcutOnes]
  | succ k ih =>
      intro x₀ hbd
      have hge : x_low ≤ x₀ := hbd 0 (Nat.succ_pos k)
      have ihk := ih (shortcutStep x₀) fun j hj => hbd (j + 1) (by omega)
      change (2 : ℝ) ^ (k + 1) * (iterShortcut k (shortcutStep x₀) : ℝ) ≤ _
      by_cases hodd : x₀ % 2 = 1
      · have hstep : (2 : ℝ) * (shortcutStep x₀ : ℝ) = 3 * (x₀ : ℝ) + 1 := by
          unfold shortcutStep; simp [show x₀ % 2 ≠ 0 by omega]; exact_mod_cast (by omega : 2 * ((3 * x₀ + 1) / 2) = 3 * x₀ + 1)
        have hone : shortcutOnes (parityVec (k + 1) x₀) = shortcutOnes (parityVec k (shortcutStep x₀)) + 1 := by
          simp [parityVec, hodd, shortcutOnes, add_comm]
        have hx₀_ge : (x_low : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hge
        have hstep_le : (2 : ℝ) * (shortcutStep x₀ : ℝ) ≤ (3 : ℝ) * (1 + 1 / (3 * (x_low : ℝ))) * (x₀ : ℝ) := by
          have h1x : (1 : ℝ) ≤ (x₀ : ℝ) / (x_low : ℝ) := (one_le_div (by positivity)).mpr hx₀_ge
          calc (2 : ℝ) * (shortcutStep x₀ : ℝ) = 3 * (x₀ : ℝ) + 1 := hstep
            _ ≤ 3 * (x₀ : ℝ) + (x₀ : ℝ) / (x_low : ℝ) := by linarith
            _ = (3 : ℝ) * (1 + 1 / (3 * (x_low : ℝ))) * (x₀ : ℝ) := by field_simp [(by positivity : (x_low : ℝ) ≠ 0)]
        calc (2 : ℝ) ^ (k + 1) * (iterShortcut k (shortcutStep x₀) : ℝ)
            = 2 * ((2 : ℝ) ^ k * (iterShortcut k (shortcutStep x₀) : ℝ)) := by rw [pow_succ']; ring
          _ ≤ 2 * ((3 : ℝ) ^ shortcutOnes (parityVec k (shortcutStep x₀)) *
                (1 + 1 / (3 * (x_low : ℝ))) ^ shortcutOnes (parityVec k (shortcutStep x₀)) * (shortcutStep x₀ : ℝ)) := by linarith
          _ = (3 : ℝ) ^ shortcutOnes (parityVec k (shortcutStep x₀)) *
                (1 + 1 / (3 * (x_low : ℝ))) ^ shortcutOnes (parityVec k (shortcutStep x₀)) * (2 * (shortcutStep x₀ : ℝ)) := by ring
          _ ≤ (3 : ℝ) ^ shortcutOnes (parityVec k (shortcutStep x₀)) *
                (1 + 1 / (3 * (x_low : ℝ))) ^ shortcutOnes (parityVec k (shortcutStep x₀)) *
                ((3 : ℝ) * (1 + 1 / (3 * (x_low : ℝ))) * (x₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep_le (by positivity)
          _ = _ := by rw [hone, pow_succ, pow_succ]; ring
      · have hstep : (2 : ℝ) * (shortcutStep x₀ : ℝ) = (x₀ : ℝ) := by
          unfold shortcutStep; simp [show x₀ % 2 = 0 by omega]; exact_mod_cast (by omega : 2 * (x₀ / 2) = x₀)
        have hzero : shortcutOnes (parityVec (k + 1) x₀) = shortcutOnes (parityVec k (shortcutStep x₀)) := by
          simp [parityVec, show (x₀ % 2 == 1) = false by simp [hodd], shortcutOnes]
        calc (2 : ℝ) ^ (k + 1) * (iterShortcut k (shortcutStep x₀) : ℝ)
            = 2 * ((2 : ℝ) ^ k * (iterShortcut k (shortcutStep x₀) : ℝ)) := by rw [pow_succ']; ring
          _ ≤ 2 * ((3 : ℝ) ^ shortcutOnes (parityVec k (shortcutStep x₀)) *
                (1 + 1 / (3 * (x_low : ℝ))) ^ shortcutOnes (parityVec k (shortcutStep x₀)) * (shortcutStep x₀ : ℝ)) := by linarith
          _ = (3 : ℝ) ^ shortcutOnes (parityVec k (shortcutStep x₀)) *
                (1 + 1 / (3 * (x_low : ℝ))) ^ shortcutOnes (parityVec k (shortcutStep x₀)) * (2 * (shortcutStep x₀ : ℝ)) := by ring
          _ = _ := by rw [hzero, hstep]

private lemma shortcutOnes_le_length (w : List Bool) : shortcutOnes w ≤ w.length := by
  induction w with
  | nil => simp [shortcutOnes]
  | cons b ws ih => cases b <;> simp [shortcutOnes] <;> omega

theorem bounded_spread_subword_weight_lock {M_sp k x₀ x_low x_max : ℕ}
    (hM : 2 ≤ M_sp) (hx : 3 ≤ x_low) (hk : k ≤ 3 * x_low)
    (hbd : ∀ j ≤ k, x_low ≤ iterShortcut j x₀ ∧ iterShortcut j x₀ ≤ x_max)
    (hsp : x_max ≤ M_sp * x_low) :
    let A := shortcutOnes (parityVec k x₀)
    |(A : ℝ) - (Real.log 2 / Real.log 3) * (k : ℝ)| ≤ Real.log (M_sp : ℝ) / Real.log 3 + 1 := by
  intro A
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx0_lo : x_low ≤ x₀ := (hbd 0 (Nat.zero_le k)).1
  have hxk_hi := (hbd k le_rfl).2
  have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
  have hM_pos : (0 : ℝ) < (M_sp : ℝ) := by exact_mod_cast (by omega : 0 < M_sp)
  have hupper : (A : ℝ) ≤ (Real.log 2 / Real.log 3) * (k : ℝ) + Real.log (M_sp : ℝ) / Real.log 3 := by
    have hdioph := parityVec_shortcut_diophantine k x₀
    have hnat : 3 ^ A * x₀ ≤ 2 ^ k * (M_sp * x_low) :=
      (hdioph ▸ Nat.le_add_right (3 ^ A * x₀) (shortcutWordDrift (parityVec k x₀))).trans
        (Nat.mul_le_mul_left _ (hxk_hi.trans hsp))
    have hnat2 : 3 ^ A * x₀ ≤ (2 ^ k * M_sp) * x₀ :=
      hnat.trans (by calc 2 ^ k * (M_sp * x_low) = (2 ^ k * M_sp) * x_low := by ring
        _ ≤ (2 ^ k * M_sp) * x₀ := Nat.mul_le_mul_left _ hx0_lo)
    have h3A : (3 : ℝ) ^ A ≤ (2 : ℝ) ^ k * (M_sp : ℝ) := by
      exact_mod_cast Nat.le_of_mul_le_mul_right hnat2 (by omega : 0 < x₀)
    have hl := Real.log_le_log (by positivity) h3A
    rw [Real.log_mul (by positivity) hM_pos.ne', Real.log_pow, Real.log_pow] at hl
    exact ((le_div_iff₀ hlog3_pos).mpr hl).trans_eq (by ring)
  have hlower : (Real.log 2 / Real.log 3) * (k : ℝ) - (Real.log (M_sp : ℝ) / Real.log 3 + 1) ≤ (A : ℝ) := by
    have hprod := pow_two_iterShortcut_le_prod x_low (by omega) k x₀ fun j hj => (hbd j hj.le).1
    have hA_le_k : A ≤ k := by simpa [A, parityVec_length] using shortcutOnes_le_length (parityVec k x₀)
    have hA_le_3x : (A : ℝ) ≤ 3 * (x_low : ℝ) := by exact_mod_cast hA_le_k.trans hk
    have hexp_bd : (1 + 1 / (3 * (x_low : ℝ))) ^ A ≤ (3 : ℝ) := by
      have h1 : 1 + 1 / (3 * (x_low : ℝ)) ≤ Real.exp (1 / (3 * (x_low : ℝ))) := by
        linarith [Real.add_one_le_exp (1 / (3 * (x_low : ℝ)))]
      calc (1 + 1 / (3 * (x_low : ℝ))) ^ A ≤ (Real.exp (1 / (3 * (x_low : ℝ)))) ^ A :=
            pow_le_pow_left₀ (by positivity) h1 A
        _ = Real.exp ((A : ℝ) * (1 / (3 * (x_low : ℝ)))) := (Real.exp_nat_mul _ A).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by rw [mul_one_div]; exact (div_le_one (by positivity)).mpr hA_le_3x)
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2k_x0 : (2 : ℝ) ^ k * (x_low : ℝ) ≤ (3 : ℝ) ^ (A + 1) * (x₀ : ℝ) := by
      have hxk_lo : (x_low : ℝ) ≤ (iterShortcut k x₀ : ℝ) := by exact_mod_cast (hbd k le_rfl).1
      calc (2 : ℝ) ^ k * (x_low : ℝ) ≤ (2 : ℝ) ^ k * (iterShortcut k x₀ : ℝ) :=
            mul_le_mul_of_nonneg_left hxk_lo (by positivity)
        _ ≤ (3 : ℝ) ^ A * 3 * (x₀ : ℝ) := hprod.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_bd (by positivity)) hx0_pos.le)
        _ = (3 : ℝ) ^ (A + 1) * (x₀ : ℝ) := by rw [pow_succ]
    have h2k_le : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ (A + 1) * (M_sp : ℝ) := by
      have hx₀_ub : (x₀ : ℝ) ≤ (M_sp : ℝ) * (x_low : ℝ) := by exact_mod_cast (hbd 0 (Nat.zero_le k)).2.trans hsp
      have h1 : (2 : ℝ) ^ k * (x_low : ℝ) ≤ ((3 : ℝ) ^ (A + 1) * (M_sp : ℝ)) * (x_low : ℝ) :=
        h2k_x0.trans (mul_le_mul_of_nonneg_left hx₀_ub (by positivity) |>.trans_eq (by ring))
      exact le_of_mul_le_mul_right h1 (by exact_mod_cast (by omega : 0 < x_low))
    have hl := Real.log_le_log (by positivity) h2k_le
    rw [Real.log_mul (by positivity) hM_pos.ne', Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    have hdiv : ((k : ℝ) * Real.log 2 - Real.log (M_sp : ℝ)) / Real.log 3 ≤ (A : ℝ) + 1 :=
      (div_le_iff₀ hlog3_pos).mpr (by linarith)
    linarith [show ((k : ℝ) * Real.log 2 - Real.log (M_sp : ℝ)) / Real.log 3 =
      (Real.log 2 / Real.log 3) * (k : ℝ) - Real.log (M_sp : ℝ) / Real.log 3 by ring]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma tangent_line_choose_le {p₀ Δ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) (_hΔ : 0 ≤ Δ)
    {k w : ℕ} (hwk : w ≤ k) (hstrip : |(w : ℝ) - p₀ * (k : ℝ)| ≤ Δ) :
    (Nat.choose k w : ℝ) ≤ (2 : ℝ) ^ (Δ * |binEntropyDeriv p₀|) * (2 : ℝ) ^ (binEntropy p₀ * (k : ℝ)) := by
  have h1p : 0 < 1 - p₀ := sub_pos.mpr hp1
  have hsum1 : ∑ i ∈ Finset.range (k + 1), p₀ ^ i * (1 - p₀) ^ (k - i) * (Nat.choose k i : ℝ) = 1 := by
    have hbin := add_pow p₀ (1 - p₀) k; simpa [add_sub_cancel, one_pow] using hbin.symm
  have hterm_le : (Nat.choose k w : ℝ) * (p₀ ^ w * (1 - p₀) ^ (k - w)) ≤ 1 := by
    have h1 := Finset.single_le_sum (f := fun i => p₀ ^ i * (1 - p₀) ^ (k - i) * (Nat.choose k i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hwk))
    rw [hsum1] at h1; linarith
  have hprod_pos : 0 < p₀ ^ w * (1 - p₀) ^ (k - w) := mul_pos (pow_pos hp0 w) (pow_pos h1p (k - w))
  have hcho_le : (Nat.choose k w : ℝ) ≤ 1 / (p₀ ^ w * (1 - p₀) ^ (k - w)) := (le_div_iff₀ hprod_pos).mpr hterm_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : Real.log (1 / (p₀ ^ w * (1 - p₀) ^ (k - w))) =
      Real.log 2 * (binEntropy p₀ * (k : ℝ) + ((w : ℝ) - p₀ * (k : ℝ)) * binEntropyDeriv p₀) := by
    rw [one_div, Real.log_inv, Real.log_mul (pow_pos hp0 w).ne' (pow_pos h1p (k - w)).ne',
      Real.log_pow, Real.log_pow, Nat.cast_sub hwk]
    unfold binEntropy binEntropyDeriv; field_simp [hlog2_pos.ne']; ring
  have hlin_bd : ((w : ℝ) - p₀ * (k : ℝ)) * binEntropyDeriv p₀ ≤ Δ * |binEntropyDeriv p₀| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hstrip (abs_nonneg _))
  have hexp_le : 1 / (p₀ ^ w * (1 - p₀) ^ (k - w)) ≤
      (2 : ℝ) ^ (Δ * |binEntropyDeriv p₀|) * (2 : ℝ) ^ (binEntropy p₀ * (k : ℝ)) := by
    rw [← Real.exp_log (one_div_pos.mpr hprod_pos), hlog_eq,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact hcho_le.trans hexp_le

theorem tangent_line_binomial_strip_card_bound {p₀ Δ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hΔ : 0 ≤ Δ)
    (k : ℕ) :
    (((Finset.univ : Finset (Fin k → Bool)).filter (fun v =>
        |((Finset.univ.filter (fun i => v i = true)).card : ℝ) - p₀ * (k : ℝ)| ≤ Δ)).card : ℝ) ≤
      (2 * Δ + 2) * (2 : ℝ) ^ (Δ * |binEntropyDeriv p₀|) * (2 : ℝ) ^ (binEntropy p₀ * (k : ℝ)) := by
  let W_fin : Finset ℕ := (Finset.range (k + 1)).filter (fun w => |(w : ℝ) - p₀ * (k : ℝ)| ≤ Δ)
  let S_v := (Finset.univ : Finset (Fin k → Bool)).filter (fun v =>
    |((Finset.univ.filter (fun i => v i = true)).card : ℝ) - p₀ * (k : ℝ)| ≤ Δ)
  let wt : (Fin k → Bool) → ℕ := fun v => (Finset.univ.filter (fun i => v i = true)).card
  have hfib_sum : (S_v.card : ℝ) = ∑ w ∈ W_fin, ((S_v.filter (fun v => wt v = w)).card : ℝ) := by
    have hbi : S_v = W_fin.biUnion fun w => S_v.filter (fun v => wt v = w) := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, S_v, W_fin, wt]
      constructor
      · intro hv; exact ⟨_, ⟨Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)), hv.2⟩, hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    have hdisj : (W_fin : Set ℕ).PairwiseDisjoint fun w => S_v.filter (fun v => wt v = w) := by
      intro w₁ _ w₂ _ hne
      exact Finset.disjoint_left.mpr fun v hv1 hv2 => hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
  have hfiber_card : ∀ w ∈ W_fin,
      (S_v.filter (fun v => wt v = w)).card ≤ Nat.choose k w := fun w _ => by
    let toSet : (Fin k → Bool) → Finset (Fin k) := fun v => Finset.univ.filter (fun i => v i = true)
    have hinj : Set.InjOn toSet (S_v.filter (fun v => wt v = w) : Set (Fin k → Bool)) := by
      intro v₁ _ v₂ _ heq; ext i
      have hi : (i ∈ toSet v₁) ↔ (i ∈ toSet v₂) := by rw [heq]
      simpa [toSet] using hi
    have hsub : (S_v.filter (fun v => wt v = w)).image toSet ⊆ (Finset.univ : Finset (Fin k)).powersetCard w := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨v, hv, rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩
    calc (S_v.filter (fun v => wt v = w)).card
        = ((S_v.filter (fun v => wt v = w)).image toSet).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ : Finset (Fin k)).powersetCard w).card := Finset.card_le_card hsub
      _ = Nat.choose k w := by simp
  have hW_card : (W_fin.card : ℝ) ≤ 2 * Δ + 2 := by
    have hsub : W_fin ⊆ Finset.Icc (Nat.ceil (p₀ * (k : ℝ) - Δ)) (Nat.floor (p₀ * (k : ℝ) + Δ)) := by
      intro w hw; have hm := Finset.mem_filter.mp hw; have hbd := abs_le.mp hm.2
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩
    have hnat_c : W_fin.card ≤ Nat.floor (p₀ * (k : ℝ) + Δ) + 1 - Nat.ceil (p₀ * (k : ℝ) - Δ) := by
      have hle := Finset.card_le_card hsub; rw [Nat.card_Icc] at hle; exact hle
    by_cases hnonempty : (Nat.ceil (p₀ * (k : ℝ) - Δ) ≤ Nat.floor (p₀ * (k : ℝ) + Δ))
    · have hfl : (Nat.floor (p₀ * (k : ℝ) + Δ) : ℝ) ≤ p₀ * (k : ℝ) + Δ := Nat.floor_le (by positivity)
      have hce : p₀ * (k : ℝ) - Δ ≤ (Nat.ceil (p₀ * (k : ℝ) - Δ) : ℝ) := Nat.le_ceil _
      have hle_r : (W_fin.card : ℝ) ≤ (Nat.floor (p₀ * (k : ℝ) + Δ) : ℝ) + 1 - (Nat.ceil (p₀ * (k : ℝ) - Δ) : ℝ) := by
        have hle_nat : W_fin.card + Nat.ceil (p₀ * (k : ℝ) - Δ) ≤ Nat.floor (p₀ * (k : ℝ) + Δ) + 1 := by omega
        have hcast : ((W_fin.card + Nat.ceil (p₀ * (k : ℝ) - Δ) : ℕ) : ℝ) ≤ ((Nat.floor (p₀ * (k : ℝ) + Δ) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hle_nat
        push_cast at hcast; linarith
      linarith
    · have h0 : W_fin.card = 0 := by
        have hIcc : (Finset.Icc (Nat.ceil (p₀ * (k : ℝ) - Δ)) (Nat.floor (p₀ * (k : ℝ) + Δ))).card = 0 := by
          rw [Nat.card_Icc]; omega
        exact Nat.eq_zero_of_le_zero ((Finset.card_le_card hsub).trans_eq hIcc)
      rw [h0, Nat.cast_zero]; linarith
  calc (S_v.card : ℝ) = ∑ w ∈ W_fin, ((S_v.filter (fun v => wt v = w)).card : ℝ) := hfib_sum
    _ ≤ ∑ w ∈ W_fin, (2 : ℝ) ^ (Δ * |binEntropyDeriv p₀|) * (2 : ℝ) ^ (binEntropy p₀ * (k : ℝ)) :=
        Finset.sum_le_sum fun w hw =>
          (Nat.cast_le.mpr (hfiber_card w hw)).trans (tangent_line_choose_le hp0 hp1 hΔ
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hw).1)) (Finset.mem_filter.mp hw).2)
    _ = (W_fin.card : ℝ) * ((2 : ℝ) ^ (Δ * |binEntropyDeriv p₀|) * (2 : ℝ) ^ (binEntropy p₀ * (k : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Δ + 2) * ((2 : ℝ) ^ (Δ * |binEntropyDeriv p₀|) * (2 : ℝ) ^ (binEntropy p₀ * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hW_card (by positivity)
    _ = (2 * Δ + 2) * (2 : ℝ) ^ (Δ * |binEntropyDeriv p₀|) * (2 : ℝ) ^ (binEntropy p₀ * (k : ℝ)) := by ring

/-! ## 2. All-Slice Arbitrary-Spread Weight Lock (`c₁(M_sp) S^{1 / H₂}`) -/

private lemma two_mul_le_four_pow (n : ℕ) : 2 * n ≤ 4 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => cases k with
    | zero => decide
    | succ m => rw [pow_succ'] at ih ⊢; omega

private lemma wordAt_eq_getElem_asw {l : List Bool} {j : ℕ} (hj : j < l.length) :
    wordAt l j = l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons b l ih => cases j with
    | zero => rfl
    | succ j => exact ih (by simpa using hj)

private lemma wordAt_cyclicSubword_asw (w : List Bool) (t L j : ℕ) (hj : j < L) :
    wordAt (cyclicSubword w t L) j = wordAt w ((t + j) % w.length) := by
  rw [wordAt_eq_getElem_asw (by rw [cyclicSubword_length]; exact hj)]
  simp [cyclicSubword]

private lemma shortcutOnes_eq_sum_fin {n x : ℕ} :
    shortcutOnes (parityVec n x) =
      (Finset.univ.filter (fun i : Fin n => wordAt (parityVec n x) i.1 = true)).card := by
  induction n generalizing x with
  | zero => simp [parityVec, shortcutOnes]
  | succ n ih =>
      rw [Finset.card_filter, Fin.sum_univ_succ]
      have htail : (∑ i : Fin n, if wordAt (parityVec (n + 1) x) i.succ.1 = true then 1 else 0) =
          shortcutOnes (parityVec n (shortcutStep x)) := by
        rw [ih (x := shortcutStep x), Finset.card_filter]
        exact Finset.sum_congr rfl fun i _ => rfl
      rw [htail]
      cases hx2 : (x % 2 == 1) <;> simp [parityVec, shortcutOnes, wordAt, hx2]

private lemma cyclicSubword_fin_injOn {S x₀ n₀ : ℕ}
    (hcomp : cyclicFactorComplexity (parityVec S x₀) n₀ = S) :
    Set.InjOn (fun (t : ℕ) (i : Fin n₀) => wordAt (cyclicSubword (parityVec S x₀) t n₀) i.1)
      (Finset.range S : Set ℕ) := by
  have hlen_w : (parityVec S x₀).length = S := parityVec_length S x₀
  intro t₁ ht1 t₂ ht2 heq
  have hcomp_inj := Finset.card_image_iff.mp (by simpa [cyclicFactorComplexity, hlen_w] using hcomp :
    ((Finset.range S).image (fun t => cyclicSubword (parityVec S x₀) t n₀)).card = (Finset.range S).card)
  refine hcomp_inj ht1 ht2 ?_
  apply List.ext_getElem (by simp [cyclicSubword_length]) fun j hj1 hj2 => ?_
  have hj' : j < n₀ := by simpa [cyclicSubword_length] using hj1
  rw [← wordAt_eq_getElem_asw hj1, ← wordAt_eq_getElem_asw hj2]
  exact congrFun heq ⟨j, hj'⟩

theorem all_slice_arbitrary_spread_superlinear_weight_lock {M_sp : ℕ} (hM : 2 ≤ M_sp) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (S x₀ x_low x_max : ℕ),
      1 ≤ S → 3 ≤ x_low → iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
      x_max ≤ M_sp * x_low →
      c₁ * (S : ℝ) ^ (1 / binEntropy (Real.log 2 / Real.log 3)) ≤ (x_low : ℝ) ∧
      c₁ * (S : ℝ) ^ (10526 / 10000 : ℝ) ≤ (x_low : ℝ) := by
  set p₀ : ℝ := Real.log 2 / Real.log 3
  set h : ℝ := binEntropy p₀
  have hp0_pos : 0 < p₀ := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hp0_lt1 : p₀ < 1 := (div_lt_one (Real.log_pos (by norm_num))).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hh_pos : 0 < h := binEntropy_p0_bounds.1
  have hinv_gt : (10526 / 10000 : ℝ) < 1 / h := binEntropy_p0_bounds.2
  set Δ : ℝ := Real.log (M_sp : ℝ) / Real.log 3 + 1
  have hΔ_nn : 0 ≤ Δ := by positivity
  set C_strip : ℝ := (2 * Δ + 2) * (2 : ℝ) ^ (Δ * |binEntropyDeriv p₀|)
  have hCstrip_pos : 0 < C_strip := by positivity
  set S_small : ℝ := (4 * (M_sp : ℝ) ^ 2) ^ (1 / h)
  have hSsmall_pos : 0 < S_small := by positivity
  set c_main : ℝ := 1 / (4 * (M_sp : ℝ) * C_strip ^ (1 / h))
  set c_small : ℝ := 3 / S_small
  set c₁ : ℝ := min c_main c_small
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  refine ⟨c₁, hc₁_pos, fun S x₀ x_low x_max hS hx_low hcyc hprim hbox hsp => ?_⟩
  have hS_ge1_r : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hmain_bound : c₁ * (S : ℝ) ^ (1 / h) ≤ (x_low : ℝ) := by
    let B := M_sp * x_low
    have hx_max_le_B : x_max ≤ B := hsp
    have hB_ge6 : 6 ≤ B := by dsimp [B]; nlinarith
    have hx0_ge3 : 3 ≤ x₀ := by have hx0 := (hbox 0 hS).1; change x_low ≤ x₀ at hx0; omega
    have hbox_lt : ∀ s < S, iterShortcut s x₀ < 2 * B := fun s hs => by have := (hbox s hs).2; omega
    have hcomp := (poly_box_two_sided_log_discrepancy_and_no_repeat S x₀ B hS hx0_ge3 hcyc hprim hbox_lt).2
    let n₀ := Nat.log 2 (2 * B) + 1
    have h2n0_le : 2 ^ n₀ ≤ 4 * B := by
      have h1 : 2 ^ Nat.log 2 (2 * B) ≤ 2 * B := Nat.pow_log_le_self 2 (by omega)
      dsimp [n₀]; rw [pow_succ']; omega
    have hlen_w : (parityVec S x₀).length = S := parityVec_length S x₀
    have hinj := cyclicSubword_fin_injOn hcomp
    by_cases hn_le : n₀ ≤ 3 * x_low
    · let S_strip := (Finset.univ : Finset (Fin n₀ → Bool)).filter (fun v =>
        |((Finset.univ.filter (fun i => v i = true)).card : ℝ) - p₀ * (n₀ : ℝ)| ≤ Δ)
      let f_w : ℕ → (Fin n₀ → Bool) := fun t i => wordAt (cyclicSubword (parityVec S x₀) t n₀) i.1
      let img := (Finset.range S).image f_w
      have hsub : img ⊆ S_strip := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
        have hlt_S : t < S := Finset.mem_range.mp ht
        have hxt_bd : ∀ j ≤ n₀, x_low ≤ iterShortcut j (iterShortcut t x₀) ∧
            iterShortcut j (iterShortcut t x₀) ≤ x_max := fun j _ => by
          rw [← iterShortcut_add, iterShortcut_periodic_mod hcyc (t + j)]
          exact hbox _ (Nat.mod_lt _ hS)
        have hlock := bounded_spread_subword_weight_lock hM hx_low hn_le hxt_bd hsp
        have hwt_eq : (Finset.univ.filter (fun i : Fin n₀ => f_w t i = true)).card =
            shortcutOnes (parityVec n₀ (iterShortcut t x₀)) := by
          have h1 : ∀ i : Fin n₀, f_w t i = wordAt (parityVec n₀ (iterShortcut t x₀)) i.1 := fun i => by
            dsimp [f_w]
            rw [wordAt_cyclicSubword_asw _ t n₀ i.1 i.2, hlen_w,
              wordAt_parityVec S x₀ ((t + i.1) % S) (Nat.mod_lt _ hS),
              ← iterShortcut_periodic_mod hcyc (t + i.1), iterShortcut_add,
              wordAt_parityVec n₀ (iterShortcut t x₀) i.1 i.2]
          simp_rw [h1]; exact shortcutOnes_eq_sum_fin.symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hwt_eq]; exact hlock
      have hS_le_strip : (S : ℝ) ≤ C_strip * (2 : ℝ) ^ (h * (n₀ : ℝ)) := calc
        (S : ℝ) = ((Finset.range S).card : ℝ) := by simp
          _ = (img.card : ℝ) := by exact_mod_cast (Finset.card_image_of_injOn hinj).symm
          _ ≤ (S_strip.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ ≤ C_strip * (2 : ℝ) ^ (h * (n₀ : ℝ)) := tangent_line_binomial_strip_card_bound hp0_pos hp0_lt1 hΔ_nn n₀
      have hpow_n0 : (2 : ℝ) ^ (h * (n₀ : ℝ)) ≤ (4 * (M_sp : ℝ) * (x_low : ℝ)) ^ h := by
        have h2n0_r : (2 : ℝ) ^ (n₀ : ℝ) ≤ 4 * (M_sp : ℝ) * (x_low : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast (h2n0_le.trans_eq (by dsimp [B]; ring))
        calc (2 : ℝ) ^ (h * (n₀ : ℝ)) = ((2 : ℝ) ^ (n₀ : ℝ)) ^ h := by
              rw [mul_comm h, ← Real.rpow_mul (by norm_num)]
          _ ≤ (4 * (M_sp : ℝ) * (x_low : ℝ)) ^ h := Real.rpow_le_rpow (by positivity) h2n0_r hh_pos.le
      have hS_bd : (S : ℝ) ≤ C_strip * (4 * (M_sp : ℝ) * (x_low : ℝ)) ^ h :=
        hS_le_strip.trans (mul_le_mul_of_nonneg_left hpow_n0 hCstrip_pos.le)
      have hrpow := Real.rpow_le_rpow (by positivity) hS_bd (one_div_pos.mpr hh_pos).le
      rw [Real.mul_rpow hCstrip_pos.le (by positivity), ← Real.rpow_mul (by positivity), mul_one_div_cancel hh_pos.ne', Real.rpow_one] at hrpow
      calc c₁ * (S : ℝ) ^ (1 / h) ≤ c_main * (S : ℝ) ^ (1 / h) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ c_main * (C_strip ^ (1 / h) * (4 * (M_sp : ℝ) * (x_low : ℝ))) := mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ = (x_low : ℝ) := by dsimp [c_main]; field_simp [hCstrip_pos.ne', (by positivity : (M_sp : ℝ) ≠ 0)]
    · have hn_gt : 3 * x_low ≤ Nat.log 2 (2 * B) := by omega
      have h2_3x : 2 ^ (3 * x_low) ≤ 2 * (M_sp * x_low) :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hn_gt).trans (Nat.pow_log_le_self 2 (by omega))
      have hx_le_M : x_low ≤ M_sp := by
        have hmul : 2 ^ x_low * (2 * x_low) ≤ (M_sp) * (2 * x_low) := calc
          2 ^ x_low * (2 * x_low) ≤ 2 ^ x_low * 4 ^ x_low := Nat.mul_le_mul_left _ (two_mul_le_four_pow x_low)
          _ = 2 ^ (3 * x_low) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add, show x_low + 2 * x_low = 3 * x_low by omega]
          _ ≤ 2 * (M_sp * x_low) := h2_3x
          _ = M_sp * (2 * x_low) := by ring
        exact le_trans (Nat.lt_two_pow_self.le) (Nat.le_of_mul_le_mul_right hmul (by omega))
      have hS_le_small : S ≤ 4 * M_sp ^ 2 := by
        have hS_2n0 : S ≤ 2 ^ n₀ := by
          calc S = (Finset.range S).card := (Finset.card_range S).symm
            _ = ((Finset.range S).image (fun (t : ℕ) (i : Fin n₀) => wordAt (cyclicSubword (parityVec S x₀) t n₀) i.1)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ : Finset (Fin n₀ → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = 2 ^ n₀ := by simp
        exact hS_2n0.trans (h2n0_le.trans (by dsimp [B]; calc 4 * (M_sp * x_low) ≤ 4 * (M_sp * M_sp) := by nlinarith
          _ = 4 * M_sp ^ 2 := by ring))
      have hS_rpow_le : (S : ℝ) ^ (1 / h) ≤ S_small :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hS_le_small) (one_div_pos.mpr hh_pos).le
      calc c₁ * (S : ℝ) ^ (1 / h) ≤ c_small * (S : ℝ) ^ (1 / h) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ c_small * S_small := mul_le_mul_of_nonneg_left hS_rpow_le (by positivity)
        _ = 3 := by dsimp [c_small]; field_simp [hSsmall_pos.ne']
        _ ≤ (x_low : ℝ) := by exact_mod_cast hx_low
  refine ⟨hmain_bound, ?_⟩
  have hpow_mono : (S : ℝ) ^ (10526 / 10000 : ℝ) ≤ (S : ℝ) ^ (1 / h) :=
    Real.rpow_le_rpow_of_exponent_le hS_ge1_r hinv_gt.le
  exact (mul_le_mul_of_nonneg_left hpow_mono hc₁_pos.le).trans hmain_bound

/-! ## 3. Band-Split Valley-Harmonic Compression & `κ = 1 + ε` Power-Many Valleys -/

theorem band_split_valley_harmonic_xmin_bound {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {κ C_κ : ℝ} (hmeas : HasTwoLogMeasure κ C_κ) (B : ℕ) (hB : 1 ≤ B) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    ∀ v_min ∈ V, (∀ v ∈ V, x v_min ≤ x v) →
      let V_low := V.filter (fun v => x v ≤ B * x v_min)
      (x v_min : ℝ) ≤ (c : ℝ) * C_κ * ((V_low.card : ℝ) + (P : ℝ) / (B : ℝ)) * (P : ℝ) ^ κ := by
  intro hm V P v_min hv_min hv_min_le V_low
  obtain ⟨h, d, nextV, hbij, _, hv_spec, hsum_h, hsum_hd, hprod_eq, _⟩ :=
    valley_carry_product_and_dual_arc_return_inequality x a hp hgt
  have hm1 : 1 ≤ m := hm
  have hP1 : 1 ≤ P := calc
    1 ≤ m := hm1
    _ = ∑ _t : Fin m, 1 := by simp
    _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
  have hm_le_P : m ≤ P := calc
    m = ∑ _t : Fin m, 1 := by simp
    _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
  have hfac_ge : ∀ v ∈ V, (1 : ℝ) ≤ 1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) := fun v _ => by
    have : 0 ≤ (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_pow (d v) 2 (by decide))))
        (by have := hgt (nextV v); positivity)
    linarith
  have h2P_gt_3m : 3 ^ m < 2 ^ P := by
    have hV_ne : V.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      change ∑ v ∈ V, h v = m at hsum_h; rw [hempty, Finset.sum_empty] at hsum_h; omega
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ P / (3 : ℝ) ^ m := by
      rw [hprod_eq]; exact Finset.prod_induction _ (fun y => 1 ≤ y) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun v hv => hfac_ge v hv
    have h3m_le : 3 ^ m ≤ 2 ^ P := by exact_mod_cast (one_le_div (by positivity : (0 : ℝ) < (3 : ℝ) ^ m)).mp hge1
    have hne : 3 ^ m ≠ 2 ^ P := by
      intro heq; have hd1 : 3 ∣ 1 := (Nat.Coprime.pow_right P (by decide : Nat.Coprime 3 2)).gcd_eq_one ▸
        Nat.dvd_gcd (dvd_refl 3) (by rw [← heq]; exact dvd_pow_self 3 (by omega))
      omega
    omega
  have hdiff_pos : 0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    have hl := Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ m) (by exact_mod_cast h2P_gt_3m : (3 : ℝ) ^ m < (2 : ℝ) ^ P)
    rw [Real.log_pow, Real.log_pow] at hl; linarith
  have hmeas_bd : 1 ≤ ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) * (C_κ * (P : ℝ) ^ κ) := by
    have hm := hmeas.2.2 P m hP1 hm_le_P; rwa [abs_of_pos hdiff_pos] at hm
  have hlog_ub : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (c : ℝ) * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) := by
    have hterm_le : ∀ v ∈ V, 1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) ≤
        Real.exp ((c : ℝ) / (x (nextV v) : ℝ)) := fun v _ => by
      have hx_pos : (0 : ℝ) < (x (nextV v) : ℝ) := by exact_mod_cast (by have := hgt (nextV v); omega : 0 < x (nextV v))
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
      have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d v := by positivity
      have hfrac : (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) ≤ (c : ℝ) / (x (nextV v) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hx_pos]; nlinarith [mul_nonneg hc_nn hx_pos.le, mul_nonneg h2d_pos.le hx_pos.le]
      exact (add_le_add_right hfrac 1).trans (by linarith [Real.add_one_le_exp ((c : ℝ) / (x (nextV v) : ℝ))])
    have hprod_le : (2 : ℝ) ^ P / (3 : ℝ) ^ m ≤ Real.exp ((c : ℝ) * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ)) := by
      have hsum_bij : ∑ v ∈ V, (c : ℝ) / (x (nextV v) : ℝ) = ∑ v ∈ V, (c : ℝ) / (x v : ℝ) :=
        Finset.sum_bij (fun v _ => nextV v) (fun _ hv => hbij.mapsTo hv) (fun _ h1 _ h2 h => hbij.injOn h1 h2 h)
          (fun _ hw => by rcases hbij.surjOn hw with ⟨v, hv, hvw⟩; exact ⟨v, hv, hvw⟩) (fun _ _ => rfl)
      have hsp_prod : ∀ s : Finset (Fin m), s ⊆ V →
          ∏ v ∈ s, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ))) ≤
            ∏ v ∈ s, Real.exp ((c : ℝ) / (x (nextV v) : ℝ)) := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert v s hvs ih =>
            intro hsub; rw [Finset.prod_insert hvs, Finset.prod_insert hvs]
            exact mul_le_mul (hterm_le v (hsub (Finset.mem_insert_self v s))) (ih fun w hw => hsub (Finset.mem_insert_of_mem hw))
              (Finset.prod_nonneg fun w hw => le_trans zero_le_one (hfac_ge w (hsub (Finset.mem_insert_of_mem hw)))) (Real.exp_pos _).le
      calc (2 : ℝ) ^ P / (3 : ℝ) ^ m = _ := hprod_eq
        _ ≤ ∏ v ∈ V, Real.exp ((c : ℝ) / (x (nextV v) : ℝ)) := hsp_prod V Finset.Subset.rfl
        _ = Real.exp (∑ v ∈ V, (c : ℝ) / (x (nextV v) : ℝ)) := (Real.exp_sum V _).symm
        _ = Real.exp ((c : ℝ) * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ)) := by rw [hsum_bij, Finset.mul_sum]; exact congrArg Real.exp (Finset.sum_congr rfl fun v _ => by ring)
    have hl := Real.log_le_log (by positivity) hprod_le
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp] at hl; exact hl
  have hV_card_le_P : V.card ≤ P := (calc V.card = ∑ _v ∈ V, 1 := by simp
    _ ≤ ∑ v ∈ V, h v := Finset.sum_le_sum fun v hv => (hv_spec v hv).1
    _ = m := hsum_h).trans hm_le_P
  have hxmin_pos : (0 : ℝ) < (x v_min : ℝ) := by exact_mod_cast (by have := hgt v_min; omega : 0 < x v_min)
  have hV_hi_sum : ∑ v ∈ V.filter (fun v => ¬ x v ≤ B * x v_min), (1 : ℝ) / (x v : ℝ) ≤
      ((V.filter (fun v => ¬ x v ≤ B * x v_min)).card : ℝ) / ((B : ℝ) * (x v_min : ℝ)) := by
    have hB_pos_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    exact (Finset.sum_le_sum fun v hv => one_div_le_one_div_of_le (mul_pos hB_pos_r hxmin_pos)
      (by exact_mod_cast (by have := (Finset.mem_filter.mp hv).2; omega : B * x v_min ≤ x v))).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div])
  have hV_low_sum : ∑ v ∈ V_low, (1 : ℝ) / (x v : ℝ) ≤ (V_low.card : ℝ) / (x v_min : ℝ) :=
    (Finset.sum_le_sum fun v hv => one_div_le_one_div_of_le hxmin_pos (by exact_mod_cast hv_min_le v (Finset.mem_filter.mp hv).1)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div])
  have hsum_V : ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) ≤ ((V_low.card : ℝ) + (P : ℝ) / (B : ℝ)) / (x v_min : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not V (fun v => x v ≤ B * x v_min)]
    have hhi_le : ((V.filter (fun v => ¬ x v ≤ B * x v_min)).card : ℝ) / ((B : ℝ) * (x v_min : ℝ)) ≤ ((P : ℝ) / (B : ℝ)) / (x v_min : ℝ) := by
      rw [div_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le _ _).trans hV_card_le_P)
        (mul_pos (by exact_mod_cast (by omega : 0 < B)) hxmin_pos).le
    calc _ ≤ (V_low.card : ℝ) / (x v_min : ℝ) + ((V.filter (fun v => ¬ x v ≤ B * x v_min)).card : ℝ) / ((B : ℝ) * (x v_min : ℝ)) := add_le_add hV_low_sum hV_hi_sum
      _ ≤ (V_low.card : ℝ) / (x v_min : ℝ) + ((P : ℝ) / (B : ℝ)) / (x v_min : ℝ) := by linarith [hhi_le]
      _ = _ := (add_div _ _ _).symm
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  have hPκ_pos : 0 < (P : ℝ) ^ κ := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < P)) κ
  have hprod_ge1 : (1 : ℝ) ≤ ((c : ℝ) * (((V_low.card : ℝ) + (P : ℝ) / (B : ℝ)) / (x v_min : ℝ))) * (C_κ * (P : ℝ) ^ κ) :=
    hmeas_bd.trans (mul_le_mul_of_nonneg_right (hlog_ub.trans (mul_le_mul_of_nonneg_left hsum_V (Nat.cast_nonneg _))) (by positivity))
  have hres := mul_le_mul_of_nonneg_right hprod_ge1 hxmin_pos.le
  rw [one_mul] at hres
  calc (x v_min : ℝ) ≤ ((c : ℝ) * (((V_low.card : ℝ) + (P : ℝ) / (B : ℝ)) / (x v_min : ℝ))) * (C_κ * (P : ℝ) ^ κ) * (x v_min : ℝ) := hres
    _ = (c : ℝ) * C_κ * ((V_low.card : ℝ) + (P : ℝ) / (B : ℝ)) * (P : ℝ) ^ κ := by
        field_simp [hxmin_pos.ne']

lemma iterShortcut_affine_block (a x y : ℕ) (_ha : 1 ≤ a) (_hx_odd : x % 2 = 1) (heq : 2 ^ a * y = 3 * x + 1) :
    (∀ j : ℕ, 1 ≤ j → j ≤ a → iterShortcut j x = 2 ^ (a - j) * y) ∧
    (∀ j : ℕ, 1 ≤ j → j < a → iterShortcut j x % 2 = 0) := by
  have h1 : iterShortcut 1 x = 2 ^ (a - 1) * y := by
    change shortcutStep x = 2 ^ (a - 1) * y; unfold shortcutStep; simp [show x % 2 ≠ 0 by omega]
    have h2pow : 2 ^ a = 2 * 2 ^ (a - 1) := by conv_lhs => rw [← Nat.sub_add_cancel _ha, pow_add, pow_one, mul_comm]
    rw [h2pow, mul_assoc] at heq; omega
  have hstep : ∀ j : ℕ, 1 ≤ j → j ≤ a → iterShortcut j x = 2 ^ (a - j) * y := fun j hj => by
    induction j with
    | zero => omega
    | succ k ih =>
        intro hk
        by_cases hk0 : k = 0
        · subst hk0; exact h1
        · have ihk := ih (by omega) (by omega)
          rw [iterShortcut_succ_right, ihk]
          have hak1 : 1 ≤ a - k := by omega
          have h2k : 2 ^ (a - k) = 2 * 2 ^ (a - (k + 1)) := by
            conv_lhs => rw [← Nat.sub_add_cancel hak1, show a - k - 1 = a - (k + 1) by omega, pow_add, pow_one, mul_comm]
          have heven : (2 ^ (a - k) * y) % 2 = 0 := by rw [h2k, mul_assoc, Nat.mul_mod_right]
          unfold shortcutStep; simp only [heven, ↓reduceIte]; rw [h2k, mul_assoc]; omega
  refine ⟨hstep, fun j hj hja => ?_⟩
  rw [hstep j hj hja.le]
  have h2j : 2 ^ (a - j) = 2 * 2 ^ (a - j - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a - j), pow_add, pow_one, mul_comm]
  rw [h2j, mul_assoc, Nat.mul_mod_right]

lemma exists_interval_lt_sum (a : ℕ → ℕ) (_ha : ∀ i, 1 ≤ a i) :
    ∀ m p : ℕ, p < ∑ i ∈ Finset.range m, a i →
      ∃ k < m, (∑ i ∈ Finset.range k, a i) ≤ p ∧ p < ∑ i ∈ Finset.range (k + 1), a i := by
  intro m; induction m with
  | zero => intro p hp; simp at hp
  | succ m ih =>
      intro p hp
      by_cases hlt : p < ∑ i ∈ Finset.range m, a i
      · rcases ih p hlt with ⟨k, hkm, hlo, hhi⟩; exact ⟨k, Nat.lt_succ_of_lt hkm, hlo, hhi⟩
      · refine ⟨m, Nat.lt_succ_self m, not_lt.mp hlt, hp⟩

theorem kappa_one_plus_eps_arbitrary_spread_forces_power_valleys
    {M_sp : ℕ} (hM : 2 ≤ M_sp) (ε C_κ : ℝ) (_hε0 : 0 < ε)
    (hε_lt : ε < 1 / binEntropy (Real.log 2 / Real.log 3) - 1) (hmeas : HasTwoLogMeasure (1 + ε) C_κ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ P₀ : ℕ, 1 ≤ P₀ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (_hgt : ∀ t : Fin m, 1 < x t),
        let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
        ∀ v_min : Fin m, (∀ t : Fin m, x v_min ≤ x t) → (∀ t : Fin m, x t ≤ M_sp * x v_min) → P₀ ≤ P →
          c₂ * (P : ℝ) ^ (1 / binEntropy (Real.log 2 / Real.log 3) - 1 - ε) ≤ (V.card : ℝ) := by
  set h : ℝ := binEntropy (Real.log 2 / Real.log 3); set η : ℝ := 1 / h - 1 - ε; have hη_pos : 0 < η := sub_pos.mpr hε_lt
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  obtain ⟨c₁, hc₁_pos, hlock⟩ := all_slice_arbitrary_spread_superlinear_weight_lock (M_sp := 2 * M_sp) (by omega)
  set c₂ : ℝ := c₁ / (2 * C_κ); set P₀ : ℕ := Nat.ceil ((2 * C_κ / c₁) ^ (1 / η)) + 1
  refine ⟨c₂, by positivity, P₀, by omega, fun {m} x a hp _hgt => ?_⟩
  dsimp only; intro v_min hmin_all hsp hPP0
  let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
  have hvinV : v_min ∈ V := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    set prev : Fin m := ⟨(v_min.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hstep := hp.2.2.2.2.2.2 prev
    have hnext : (⟨(prev.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = v_min := by
      ext; dsimp [prev]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : v_min.1 + m - 1 + 1 = v_min.1 + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v_min.isLt]
    rw [hnext] at hstep
    have hge := hmin_all prev
    by_contra hlt2
    have ha1 : a prev = 1 := by have := (hp.2.2.2.2.2.1 prev).1; omega
    rw [ha1, pow_one] at hstep; omega
  have hband := band_split_valley_harmonic_xmin_bound x a hp _hgt hmeas P
    (by calc 1 ≤ m := hm
      _ = ∑ _t : Fin m, 1 := by simp
      _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1)
    v_min hvinV (fun v _ => hmin_all v)
  have hVlow_le : (V.filter (fun v => x v ≤ P * x v_min)).card ≤ V.card := Finset.card_filter_le _ _
  have hP_pos : (0 : ℝ) < (P : ℝ) := by
    have hP1 : 1 ≤ P := calc 1 ≤ m := hm
      _ = ∑ _t : Fin m, 1 := by simp
      _ ≤ P := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
    exact_mod_cast hP1
  have hxmin_ub : (x v_min : ℝ) ≤ C_κ * ((V.card : ℝ) + 1) * (P : ℝ) ^ (1 + ε) := by
    have hPdiv : (P : ℝ) / (P : ℝ) = 1 := div_self hP_pos.ne'
    have hV_r : ((V.filter (fun v => x v ≤ P * x v_min)).card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hVlow_le
    calc (x v_min : ℝ) ≤ (1 : ℕ) * C_κ * (((V.filter _).card : ℝ) + (P : ℝ) / (P : ℝ)) * (P : ℝ) ^ (1 + ε) := hband
      _ ≤ C_κ * ((V.card : ℝ) + 1) * (P : ℝ) ^ (1 + ε) := by
          rw [Nat.cast_one, one_mul, hPdiv]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCκ_pos.le) (by positivity)
  let seq_a : ℕ → ℕ := fun i => a ⟨i % m, Nat.mod_lt _ hm⟩
  let seq_x : ℕ → ℕ := fun i => x ⟨i % m, Nat.mod_lt _ hm⟩
  let pref : ℕ → ℕ := fun k => ∑ i ∈ Finset.range k, seq_a i
  have hpref_m : pref m = P := by
    dsimp [pref, P, seq_a]; rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_; simp [Nat.mod_eq_of_lt t.isLt]
  have hiter_pref : ∀ k : ℕ, iterShortcut (pref k) (x ⟨0, hm⟩) = seq_x k := by
    intro k; induction k with
    | zero => simp [pref, iterShortcut, seq_x]
    | succ k ih =>
        dsimp [pref] at ih ⊢; rw [Finset.sum_range_succ, iterShortcut_add, ih]
        set idx : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
        have hstep := hp.2.2.2.2.2.2 idx
        have hnext : (⟨(idx.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by
          ext; dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hnext] at hstep
        simpa using (iterShortcut_affine_block (seq_a k) (seq_x k) (seq_x (k + 1)) (hp.2.2.2.2.2.1 idx).1
          (hp.2.2.2.2.2.1 idx).2.1 hstep).1 (seq_a k) (hp.2.2.2.2.2.1 idx).1 le_rfl
  have hcyc_P : iterShortcut P (x ⟨0, hm⟩) = x ⟨0, hm⟩ := by
    rw [← hpref_m, hiter_pref]; dsimp [seq_x]; simp [Nat.mod_self]
  have hprim_P : ∀ p, 1 ≤ p → p < P → iterShortcut p (x ⟨0, hm⟩) ≠ x ⟨0, hm⟩ := by
    intro p hp1 hpP; rw [← hpref_m] at hpP
    rcases exists_interval_lt_sum seq_a (fun i => (hp.2.2.2.2.2.1 _).1) m p hpP with ⟨k, hkm, hlo, hhi⟩
    have hj_lt : p - pref k < seq_a k := by dsimp [pref] at hlo hhi ⊢; rw [Finset.sum_range_succ] at hhi; omega
    rw [(Nat.add_sub_cancel' hlo).symm, iterShortcut_add, hiter_pref]
    set idx0 : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
    by_cases hj0 : p - pref k = 0
    · rw [hj0]; change seq_x k ≠ x ⟨0, hm⟩; intro heq
      have hk0 : idx0 = ⟨0, hm⟩ := hp.2.2.2.2.1 heq
      have hk_val : k = 0 := by have := congrArg Fin.val hk0; simpa [idx0, Nat.mod_eq_of_lt hkm] using this
      subst hk_val; have hp0 : pref 0 = 0 := by simp [pref]
      rw [hp0] at hj0; omega
    · have hstep := hp.2.2.2.2.2.2 idx0
      have hnext : (⟨(idx0.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by
        ext; dsimp [idx0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnext] at hstep
      have heven := (iterShortcut_affine_block (seq_a k) (seq_x k) (seq_x (k + 1)) (hp.2.2.2.2.2.1 idx0).1
        (hp.2.2.2.2.2.1 idx0).2.1 hstep).2 (p - pref k) (by omega) hj_lt
      intro heq; have hodd0 := (hp.2.2.2.2.2.1 ⟨0, hm⟩).2.1; rw [heq] at heven; omega
  have hbox_P : ∀ p < P, x v_min ≤ iterShortcut p (x ⟨0, hm⟩) ∧ iterShortcut p (x ⟨0, hm⟩) ≤ 2 * (M_sp * x v_min) := by
    intro p hpP; rw [← hpref_m] at hpP
    rcases exists_interval_lt_sum seq_a (fun i => (hp.2.2.2.2.2.1 _).1) m p hpP with ⟨k, hkm, hlo, hhi⟩
    have hj_lt : p - pref k < seq_a k := by dsimp [pref] at hlo hhi ⊢; rw [Finset.sum_range_succ] at hhi; omega
    rw [(Nat.add_sub_cancel' hlo).symm, iterShortcut_add, hiter_pref]
    set idx0 : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
    by_cases hj0 : p - pref k = 0
    · rw [hj0]; change x v_min ≤ seq_x k ∧ seq_x k ≤ 2 * (M_sp * x v_min)
      exact ⟨hmin_all _, (hsp _).trans (by omega)⟩
    · have hstep := hp.2.2.2.2.2.2 idx0
      have hnext : (⟨(idx0.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by
        ext; dsimp [idx0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnext] at hstep
      have hval := (iterShortcut_affine_block (seq_a k) (seq_x k) (seq_x (k + 1)) (hp.2.2.2.2.2.1 idx0).1
        (hp.2.2.2.2.2.1 idx0).2.1 hstep).1 (p - pref k) (by omega) hj_lt.le
      rw [hval]
      refine ⟨le_trans (hmin_all _) (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) _)), ?_⟩
      have hpow_le : 2 ^ (seq_a k - (p - pref k)) * seq_x (k + 1) ≤ 2 ^ (seq_a k - 1) * seq_x (k + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      have h2_mul : 2 * (2 ^ (seq_a k - 1) * seq_x (k + 1)) = 3 * seq_x k + 1 := by
        have h2a : 2 ^ seq_a k = 2 * 2 ^ (seq_a k - 1) := by
          have ha1 := (hp.2.2.2.2.2.1 idx0).1; change 1 ≤ seq_a k at ha1
          conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_add, pow_one, mul_comm]
        calc 2 * (2 ^ (seq_a k - 1) * seq_x (k + 1)) = 2 ^ seq_a k * seq_x (k + 1) := by rw [← mul_assoc, ← h2a]
          _ = 3 * seq_x k + 1 := hstep
      have hsp_k : seq_x k ≤ M_sp * x v_min := hsp idx0; omega
  have hv_odd := (hp.2.2.2.2.2.1 v_min).2.1
  have hv_gt1 := _hgt v_min
  have hxmin_ge3 : 3 ≤ x v_min := by omega
  have hP1_nat : 1 ≤ P := by exact_mod_cast hP_pos
  have hlock_P := (hlock P (x ⟨0, hm⟩) (x v_min) (2 * (M_sp * x v_min))
    hP1_nat hxmin_ge3 hcyc_P hprim_P hbox_P (by ring_nf; exact le_rfl)).1
  have hV_ge_raw : (c₁ / C_κ) * (P : ℝ) ^ η ≤ (V.card : ℝ) + 1 := by
    have hsplit : (P : ℝ) ^ (1 / h) = (P : ℝ) ^ η * (P : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hP_pos]; congr 1; dsimp [η]; ring
    have hdiv := div_le_div_of_nonneg_right (hlock_P.trans hxmin_ub) (by positivity : 0 ≤ C_κ * (P : ℝ) ^ (1 + ε))
    calc (c₁ / C_κ) * (P : ℝ) ^ η = (c₁ * (P : ℝ) ^ (1 / h)) / (C_κ * (P : ℝ) ^ (1 + ε)) := by
          rw [hsplit]; field_simp [hCκ_pos.ne', (Real.rpow_pos_of_pos hP_pos (1 + ε)).ne']
      _ ≤ (C_κ * ((V.card : ℝ) + 1) * (P : ℝ) ^ (1 + ε)) / (C_κ * (P : ℝ) ^ (1 + ε)) := hdiv
      _ = (V.card : ℝ) + 1 := by field_simp [hCκ_pos.ne', (Real.rpow_pos_of_pos hP_pos (1 + ε)).ne']
  have h2_le : (2 : ℝ) ≤ (c₁ / C_κ) * (P : ℝ) ^ η := by
    have hceil : (2 * C_κ / c₁) ^ (1 / η) ≤ (P : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [P₀] at hPP0; omega))
    have hrp := Real.rpow_le_rpow (by positivity) hceil hη_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη_pos.ne', Real.rpow_one] at hrp
    simpa [div_mul_div_cancel₀, hc₁_pos.ne', hCκ_pos.ne'] using mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ c₁ / C_κ)
  change c₂ * (P : ℝ) ^ η ≤ (V.card : ℝ)
  have hc2_eq : c₂ * (P : ℝ) ^ η = ((c₁ / C_κ) * (P : ℝ) ^ η) / 2 := by dsimp [c₂]; ring
  linarith

end CollatzAnalytic.ArbitrarySpreadWeightLockAndBandSplitHarmonicBase

-- APAF Bioinformatics | ArbitrarySpreadWeightLockAndBandSplitHarmonicBase.lean | Approved | 2026-12-14

