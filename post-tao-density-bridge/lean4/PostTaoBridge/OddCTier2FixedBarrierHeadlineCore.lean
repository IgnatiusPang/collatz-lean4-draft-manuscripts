/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import PostTaoBridge.OddCSharpCramerFixedBarrierCore
import PostTaoBridge.OddCTightHalfExponentRecursionBase
import PostTaoBridge.OddCUnconditionalTopTransferCore
import PostTaoBridge.OddCTier1FixedBarrierHeadlineCore

/-!
# Odd-`c` Unconditional Tier 2 Fixed-Barrier Headline Core (`PT #332`, Wave 104)

Upgrades the unconditional `0`-axiom fixed-barrier power-saving record on literal standard
`collatzStep` (`if n % 2 = 0 then n / 2 else 3 * n + 1`) and every odd `c ≥ 1` with `3 ∤ c` from
Tier 1 (`PT #331`, `c_s = 1 / 8`, `> 1,508x` Nashida) to **Tier 2** (`c_s = 4 / 9` and general
`c_s = 1 / 2 - η`, smashing `c' ≥ 10⁻²` and `> 4,178x` Nashida), reusing `PT #327`, `PT #330`'s
exact `[X^(1/α_stab), X]` top transfer (`2 * X^(-1/51)`), and `PT #331`'s `TopTransferBoundC`
and `e_fixed_linear_c` verbatim.

## Main Constants
- `cPrimeTier2Rational := (7 / 500 : ℝ)` (`= 0.014 > 1 / 100`, `> 3,990x` Nashida).
- `cPrimeTier2Concrete := (4 / 13 : ℝ) * (cBSharpConcrete / Real.log 2)` (`≈ 0.01464890`, `4,178.07x`).
- `cPrimeTier2LimitFourNinths := (4 / 13 : ℝ) * cramerPowerSavingCeiling` (`≈ 0.01539830`, `4,391.81x`).
- `cPrimeTier2Supremum := (1 / 3 : ℝ) * cramerPowerSavingCeiling` (`≈ 0.01668149`, `4,757.79x`).

External attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`),
Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`),
Lech Mazur (`aiXiv:2609.01706`, ProofAtlas / `Erdos1135`),
Jaan Allikvere (`doi:10.5281/zenodo.21499244`),
Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `doi:10.5281/zenodo.24143728`),
and Terence Tao (`arXiv:1909.03562`).

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCTier2FixedBarrierHeadlineCore

open Filter Real
open scoped BigOperators Classical
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCCeilingAndEscapeBridgeBase
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCShaikEntropyBarrierBase
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCShaikFixedBarrierCore
open PostTaoBridge.OddCShaikMazurTwoPieceStitchCore
open PostTaoBridge.OddCSharpCramerFixedBarrierCore
open PostTaoBridge.OddCUnconditionalOneStepRecursionCore
open PostTaoBridge.OddCTightHalfExponentRecursionBase
open PostTaoBridge.OddCTier1FixedBarrierHeadlineCore

noncomputable section

/-! ## 1. Tier 2 Constants & Pure-Kernel Nashida / `1 / 51` Comparisons -/

/-- Explicit rational Tier 2 exponent `7 / 500 = 0.014 > 1 / 100` (`> 3,990x` Nashida). -/
def cPrimeTier2Rational : ℝ := 7 / 500

/-- Concrete Tier 2 exponent `(4 / 13) * (33 / 1000 / ln 2)` (`≈ 0.01464890`, `4,178x` Nashida). -/
def cPrimeTier2Concrete : ℝ := (4 / 13 : ℝ) * (cBSharpConcrete / Real.log 2)

/-- Asymptotic Tier 2 limit at `c_s = 4 / 9`: `(4 / 13) * cramerPowerSavingCeiling` (`≈ 0.01539830`). -/
def cPrimeTier2LimitFourNinths : ℝ := (4 / 13 : ℝ) * cramerPowerSavingCeiling

/-- Supremum Tier 2 exponent as `η → 0⁺` (`c_s = 1 / 2 - η`): `(1 / 3) * cramerPowerSavingCeiling` (`≈ 0.01668149`). -/
def cPrimeTier2Supremum : ℝ := (1 / 3 : ℝ) * cramerPowerSavingCeiling

theorem cPrimeTier2Concrete_eq : cPrimeTier2Concrete = 132 / (13000 * Real.log 2) := by
  unfold cPrimeTier2Concrete cBSharpConcrete; ring

theorem cPrimeTier2Rational_pos : 0 < cPrimeTier2Rational := by unfold cPrimeTier2Rational; norm_num
theorem cPrimeTier2Concrete_pos : 0 < cPrimeTier2Concrete := by
  rw [cPrimeTier2Concrete_eq]; exact div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
theorem cPrimeTier2LimitFourNinths_pos : 0 < cPrimeTier2LimitFourNinths :=
  mul_pos (by norm_num) cramerPowerSavingCeiling_pos
theorem cPrimeTier2Supremum_pos : 0 < cPrimeTier2Supremum :=
  mul_pos (by norm_num) cramerPowerSavingCeiling_pos

/-- Elementary quartic upper bound `binaryBarrierRate d ≤ 2 * d ^ 2 + 3 * d ^ 4` on `[0, 1 / 4]`,
via two derivatives of `g(u) = u^2 + (3/8) u^4 - ((1+u) ln(1+u) + (1-u) ln(1-u))` on `[0, 1 / 2]`. -/
private lemma binaryBarrierRate_le_two_sq_add_three_fourth {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 4) :
    binaryBarrierRate d ≤ 2 * d ^ 2 + 3 * d ^ 4 := by
  let g : ℝ → ℝ := fun u => u ^ 2 + (3 / 8 : ℝ) * u ^ 4 - ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u))
  let g' : ℝ → ℝ := fun u => 2 * u + (3 / 2 : ℝ) * u ^ 3 - Real.log (1 + u) + Real.log (1 - u)
  let g'' : ℝ → ℝ := fun u => u ^ 2 * ((5 / 2 : ℝ) - (9 / 2 : ℝ) * u ^ 2) / (1 - u ^ 2)
  have hdg : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' u) u := fun u hu => by
    have h1p : (1 + u : ℝ) ≠ 0 := by linarith [hu.1]
    have h1m : (1 - u : ℝ) ≠ 0 := by linarith [hu.2]
    have hp1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
    have hm1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
    have hpl := hp1.mul (hp1.log h1p); have hml := hm1.mul (hm1.log h1m)
    have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 + (3 / 8 : ℝ) * t ^ 4) (2 * u + (3 / 2 : ℝ) * u ^ 3) u := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using (hasDerivAt_pow 2 u)
      have hb : HasDerivAt (fun t : ℝ => (3 / 8 : ℝ) * t ^ 4) ((3 / 2 : ℝ) * u ^ 3) u := by
        convert (hasDerivAt_pow 4 u).const_mul (3 / 8 : ℝ) using 1; ring
      exact ha.add hb
    convert hpoly.sub (hpl.add hml) using 1
    dsimp only [g']; field_simp [h1p, h1m]; ring
  have hdg' : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g' (g'' u) u := fun u hu => by
    have h1p : (1 + u : ℝ) ≠ 0 := by linarith [hu.1]
    have h1m : (1 - u : ℝ) ≠ 0 := by linarith [hu.2]
    have hp1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
    have hm1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
    have hpoly : HasDerivAt (fun t : ℝ => 2 * t + (3 / 2 : ℝ) * t ^ 3) (2 + (9 / 2 : ℝ) * u ^ 2) u := by
      have ha : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      have hb : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * t ^ 3) ((9 / 2 : ℝ) * u ^ 2) u := by
        convert (hasDerivAt_pow 3 u).const_mul (3 / 2 : ℝ) using 1; ring
      exact ha.add hb
    convert (hpoly.sub (hp1.log h1p)).add (hm1.log h1m) using 1
    dsimp only [g'']; have h1s : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith [hu.1, hu.2]
    field_simp [h1p, h1m, h1s]; ring
  have hmono_g' : MonotoneOn g' (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun u hu => (hdg' u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hdg' u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hmem := interior_subset hu
        rw [(hdg' u hmem).deriv]; dsimp only [g'']
        exact div_nonneg (mul_nonneg (sq_nonneg u) (by nlinarith [hmem.1, hmem.2])) (by nlinarith [hmem.1, hmem.2]))
  have hg'_nn : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g' u := fun u hu => by
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]; exact hmono_g' ⟨le_rfl, by norm_num⟩ hu hu.1
  have hmono_g : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun u hu => (hdg u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hdg u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hdg u (interior_subset hu)).deriv]; exact hg'_nn u (interior_subset hu))
  have hg_u : 0 ≤ g (2 * d) := by
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]; exact hmono_g ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hrate_eq : binaryBarrierRate d = ((1 + 2 * d) * Real.log (1 + 2 * d) + (1 - 2 * d) * Real.log (1 - 2 * d)) / 2 := by
    unfold binaryBarrierRate Real.binEntropy
    have hp_pos : (0 : ℝ) < 1 / 2 + d := by linarith
    have hm_pos : (0 : ℝ) < 1 / 2 - d := by linarith
    rw [show 1 - (1 / 2 + d) = 1 / 2 - d by ring, Real.log_inv, Real.log_inv,
      show Real.log (1 / 2 + d) = Real.log (1 + 2 * d) - Real.log 2 by
        rw [show (1 / 2 + d : ℝ) = (1 + 2 * d) / 2 by ring, Real.log_div (by linarith) (by norm_num)],
      show Real.log (1 / 2 - d) = Real.log (1 - 2 * d) - Real.log 2 by
        rw [show (1 / 2 - d : ℝ) = (1 - 2 * d) / 2 by ring, Real.log_div (by linarith) (by norm_num)]]; ring
  dsimp only [g] at hg_u; linarith

/-- Sharp rational lower bound `84 / 53 < logTwoThree` from `2 ^ 84 < 3 ^ 53`. -/
private lemma logTwoThree_gt_84_div_53 : (84 / 53 : ℝ) < logTwoThree := by
  unfold logTwoThree; rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have hlog : Real.log ((2 : ℝ) ^ (84 : ℕ)) < Real.log ((3 : ℝ) ^ (53 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith

/-- Pure-kernel Tier 2 exponent ladder, Nashida `r8` comparisons, and `< 1 / 51` top-transfer compatibility:
`(1 / 100) < 7 / 500 < cPrimeTier2Concrete < cPrimeTier2LimitFourNinths < cPrimeTier2Supremum < 1 / 51`,
`3990 * cPrimeNashida < 7 / 500`, `4150 * cPrimeNashida < cPrimeTier2Concrete`. -/
theorem nashida_tier2_exponent_comparisons :
    (1 / 100 : ℝ) < cPrimeTier2Rational ∧
    3990 * cPrimeNashida < cPrimeTier2Rational ∧
    cPrimeTier2Rational < cPrimeTier2Concrete ∧
    4000 * cPrimeNashida < cPrimeTier2Concrete ∧
    4150 * cPrimeNashida < cPrimeTier2Concrete ∧
    cPrimeTier2Concrete < cPrimeTier2LimitFourNinths ∧
    cPrimeTier2LimitFourNinths < cPrimeTier2Supremum ∧
    cPrimeTier2Supremum < 1 / 51 ∧ (1 / 51 : ℝ) < 1 := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2_lo : (693147180 / 1000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (693147181 / 1000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have ht_lo := logTwoThree_gt_84_div_53
  have ht_pos := logTwoThree_pos
  -- Sharp upper bound on `fbFixedRate` using `2^84 < 3^53` and `2 d^2 + 3 d^4`.
  have hfb_le : fbFixedRate ≤ 778 / 2000000 := by
    have hd_pos : 0 ≤ adjustableBarrierDisplacement (1 / 2) fbEta := by
      unfold adjustableBarrierDisplacement fbEta; positivity
    have hd_fb : adjustableBarrierDisplacement (1 / 2) fbEta ≤ 53 / 2688 := by
      unfold adjustableBarrierDisplacement fbEta
      rw [show (1 / 2 : ℝ) * (1 / 16) / logTwoThree = 1 / (32 * logTwoThree) by ring]
      exact (div_le_div_iff₀ (mul_pos (by norm_num) ht_pos) (by norm_num)).mpr (by linarith)
    have hrate := binaryBarrierRate_le_two_sq_add_three_fourth hd_pos (hd_fb.trans (by norm_num))
    have hmono : 2 * (adjustableBarrierDisplacement (1 / 2) fbEta) ^ 2 + 3 * (adjustableBarrierDisplacement (1 / 2) fbEta) ^ 4 ≤
        2 * (53 / 2688 : ℝ) ^ 2 + 3 * (53 / 2688 : ℝ) ^ 4 := by
      have hsq : (adjustableBarrierDisplacement (1 / 2) fbEta) ^ 2 ≤ (53 / 2688 : ℝ) ^ 2 := pow_le_pow_left₀ hd_pos hd_fb 2
      have h4 : (adjustableBarrierDisplacement (1 / 2) fbEta) ^ 4 ≤ (53 / 2688 : ℝ) ^ 4 := pow_le_pow_left₀ hd_pos hd_fb 4
      linarith
    have hmin : fbFixedRate ≤ fbRate / 2 := min_le_left _ _
    have hfb : fbRate ≤ 778 / 1000000 := by
      unfold fbRate; exact hrate.trans (hmono.trans (by norm_num))
    linarith
  have h3990 : 3990 * cPrimeNashida < cPrimeTier2Rational := by
    unfold cPrimeNashida cPrimeTier2Rational
    rw [mul_div_assoc', div_lt_div_iff₀ (mul_pos (by norm_num) hl2_pos) (by norm_num)]
    nlinarith [hfb_le, hl2_lo]
  have hrat_conc : cPrimeTier2Rational < cPrimeTier2Concrete := by
    rw [cPrimeTier2Concrete_eq]; unfold cPrimeTier2Rational
    rw [div_lt_div_iff₀ (by norm_num) (mul_pos (by norm_num) hl2_pos)]
    linarith [hl2_hi]
  have h4150 : 4150 * cPrimeNashida < cPrimeTier2Concrete := by
    unfold cPrimeNashida; rw [cPrimeTier2Concrete_eq]
    rw [mul_div_assoc', div_lt_div_iff₀ (mul_pos (by norm_num) hl2_pos) (mul_pos (by norm_num) hl2_pos)]
    nlinarith [hfb_le, hl2_pos]
  have h4000 : 4000 * cPrimeNashida < cPrimeTier2Concrete :=
    lt_trans (by linarith [cPrimeNashida_pos]) h4150
  have hconc_lim : cPrimeTier2Concrete < cPrimeTier2LimitFourNinths := by
    unfold cPrimeTier2Concrete cPrimeTier2LimitFourNinths cramerPowerSavingCeiling
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right cBSharpConcrete_lt_cramerFixedBarrierCeiling hl2_pos) (by norm_num)
  have hlim_sup : cPrimeTier2LimitFourNinths < cPrimeTier2Supremum := by
    unfold cPrimeTier2LimitFourNinths cPrimeTier2Supremum
    exact mul_lt_mul_of_pos_right (by norm_num) cramerPowerSavingCeiling_pos
  have hsup_51 : cPrimeTier2Supremum < 1 / 51 := by
    have hd_c : 1 / logTwoThree - 1 / 2 ≤ 5 / 38 := by
      have h1 : 1 / logTwoThree ≤ 12 / 19 :=
        (div_le_div_iff₀ ht_pos (by norm_num)).mpr (by linarith [logTwoThree_gt_nineteen_twelfths])
      linarith
    have hrate := binaryBarrierRate_le_two_sq_add_three_fourth cramerDisplacement_pos.le (hd_c.trans (by norm_num))
    have hmono : 2 * (1 / logTwoThree - 1 / 2) ^ 2 + 3 * (1 / logTwoThree - 1 / 2) ^ 4 ≤
        2 * (5 / 38 : ℝ) ^ 2 + 3 * (5 / 38 : ℝ) ^ 4 := by
      have hd0 := cramerDisplacement_pos.le
      have hsq : (1 / logTwoThree - 1 / 2) ^ 2 ≤ (5 / 38 : ℝ) ^ 2 := pow_le_pow_left₀ hd0 hd_c 2
      have h4 : (1 / logTwoThree - 1 / 2) ^ 4 ≤ (5 / 38 : ℝ) ^ 4 := pow_le_pow_left₀ hd0 hd_c 4
      linarith
    have hc_le : cramerFixedBarrierCeiling ≤ 36 / 1000 := by
      unfold cramerFixedBarrierCeiling; exact hrate.trans (hmono.trans (by norm_num))
    unfold cPrimeTier2Supremum cramerPowerSavingCeiling
    rw [mul_div_assoc', div_lt_div_iff₀ hl2_pos (by norm_num)]
    nlinarith [hc_le, hl2_lo]
  exact ⟨by unfold cPrimeTier2Rational; norm_num, h3990, hrat_conc, h4000, h4150, hconc_lim, hlim_sup, hsup_51, by norm_num⟩

/-! ## 2. General `c_s ∈ (0, 1/2]` Zero-`delta` Stitching Engine (`c' ≤ 1 / 51`) -/

private lemma large_uniform_cs_c {c : ℕ} {C rate c_s : ℝ} (hC : 0 < C) (hc_s0 : 0 < c_s) (hc_s1 : c_s ≤ 1)
    {L0 : ℕ} (hB : FixedBarrierLinearC c C rate L0)
    {X_t C_t C_m : ℝ} (hTop : TopTransferBoundC c X_t C_t C_m)
    {Cs Xs : ℝ}
    (hIter : let K1 : ℝ := 2 * Cs / (1 - α_stab ^ (-c_s))
      ∀ (N0 : ℕ), 1 ≤ N0 → ∀ (v : ℝ), 0 < v → max Y_dom_stab Xs ≤ Real.exp v →
        (N0 : ℝ) ≤ Real.exp v → ∀ (y : ℝ), (Real.exp v) ^ α_stab ≤ y →
          ∃ x1 : ℝ, Real.exp v ≤ x1 ∧ x1 < (Real.exp v) ^ α_stab ∧
            pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * (Real.log x1) ^ (-c_s) ∧
            pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * v ^ (-c_s) ∧
            ∀ B : ℝ, (∀ ℓ ∈ Finset.Icc (Nat.log 2 ⌈x1 ^ α_stab⌉₊) (Nat.log 2 ⌈(x1 ^ α_stab) ^ α_stab⌉₊),
              eC c N0 (ℓ + 1) ≤ B) → pWinC c N0 y ≤ C_dom_stab * B + K1 * v ^ (-c_s))
    (N0 : ℕ) (hN0 : 1 ≤ N0) (hL : L0 ≤ Nat.log 2 N0)
    (v : ℝ) (hv1 : 1 ≤ v) (hmax : max Y_dom_stab Xs ≤ Real.exp v)
    (hXt : X_t ≤ Real.exp v) (hN0v : (N0 : ℝ) ≤ Real.exp v)
    (Y : ℕ) (hY : (Real.exp v) ^ (α_stab ^ 2) ≤ (Y : ℝ))
    (hc_s_cap : c_s / (1 + c_s) * (rate / Real.log 2) ≤ 1 / 51) :
    let K1 : ℝ := 2 * Cs / (1 - α_stab ^ (-c_s))
    oddSyracuseBadRatioC c N0 (Y : ℝ) ≤
      (102 + C_t) * v ^ (-c_s) +
      C_m * (C_dom_stab * C * (α_stab ^ 3 / Real.log 2 * v + 2) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) + K1 * v ^ (-c_s)) := by
  have _ := hc_s_cap
  intro K1
  have hv0 : 0 < v := by linarith
  have hev0 : 0 < Real.exp v := Real.exp_pos v
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY_ge_ev : Real.exp v ≤ (Y : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp hv0.le) (by norm_num [α_stab] : (1 : ℝ) ≤ α_stab ^ 2)
    rw [Real.rpow_one] at h1; exact h1.trans hY
  have hY_top : (Real.exp v) ^ α_stab ≤ (Y : ℝ) ^ (1 / α_stab) := by
    rw [show (Real.exp v) ^ α_stab = ((Real.exp v) ^ (α_stab ^ 2)) ^ (1 / α_stab) by rw [← Real.rpow_mul hev0.le]; congr 1; norm_num [α_stab]]
    exact Real.rpow_le_rpow (by positivity) hY (by norm_num [α_stab])
  have htop := hTop.2.2.2 N0 hN0 Y (hXt.trans hY_ge_ev)
  have h51 : (Y : ℝ) ^ (-(1 / 51 : ℝ)) ≤ 51 * v ^ (-c_s) := by
    have h1 : (Y : ℝ) ^ (-(1 / 51 : ℝ)) ≤ (Real.exp v) ^ (-(1 / 51 : ℝ)) := Real.rpow_le_rpow_of_nonpos hev0 hY_ge_ev (by norm_num)
    have h2 : (Real.exp v) ^ (-(1 / 51 : ℝ)) ≤ 51 * v⁻¹ := by
      rw [← Real.exp_mul, show v * -(1 / 51 : ℝ) = -(v / 51) by ring, Real.exp_neg]
      exact (inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (v / 51)] : v / 51 ≤ Real.exp (v / 51))).trans_eq (by field_simp)
    have h4 : v⁻¹ ≤ v ^ (-c_s) := by rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
    linarith
  have hlogY : (Real.log (Y : ℝ)) ^ (-(1 : ℝ)) ≤ v ^ (-c_s) :=
    (Real.rpow_le_rpow_of_nonpos hv0 (by rw [← Real.log_exp v]; exact Real.log_le_log hev0 hY_ge_ev) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hv1 (by linarith))
  obtain ⟨x1, hx1lo, hx1hi, _, _, hwin_B⟩ := hIter N0 hN0 v hv0 hmax hN0v _ hY_top
  have hx1_gt1 : 1 < x1 := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hv0) hx1lo; have hx1_pos : 0 < x1 := by linarith
  have hy1_ge2 : 2 ≤ x1 ^ α_stab := by
    have hYdom : (2 : ℝ) ≤ Y_dom_stab := by
      unfold Y_dom_stab; exact (by norm_num : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    have h1 : Y_dom_stab ≤ x1 := (le_max_left _ _).trans (hmax.trans hx1lo)
    have h2 : x1 ≤ x1 ^ α_stab := by simpa using Real.rpow_le_rpow_of_exponent_le hx1_gt1.le (by norm_num [α_stab] : (1 : ℝ) ≤ α_stab)
    linarith
  set Bval : ℝ := C * (α_stab ^ 3 / Real.log 2 * v + 2) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))
  have hpwin_bd : pWinC c N0 ((Y : ℝ) ^ (1 / α_stab)) ≤ C_dom_stab * Bval + K1 * v ^ (-c_s) := by
    refine hwin_B Bval fun ℓ hℓ => ?_
    have hℓ_r : (ℓ : ℝ) ≤ α_stab * Real.logb 2 (x1 ^ α_stab) + 1 :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hℓ).2) (OddCTier1FixedBarrierHeadlineCore.log_ceil_rpow_le hy1_ge2)
    have hlx1 : Real.log x1 < α_stab * v := by have := Real.log_lt_log hx1_pos hx1hi; rwa [Real.log_rpow hev0, Real.log_exp] at this
    have hℓ1 : (ℓ : ℝ) + 1 ≤ α_stab ^ 3 / Real.log 2 * v + 2 := by
      rw [Real.logb, Real.log_rpow hx1_pos] at hℓ_r
      have hmul : α_stab * (α_stab * Real.log x1 / Real.log 2) ≤ α_stab ^ 3 / Real.log 2 * v := by
        rw [show α_stab * (α_stab * Real.log x1 / Real.log 2) = α_stab ^ 2 * Real.log x1 / Real.log 2 by ring, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl2]
        nlinarith [sq_nonneg α_stab, hlx1]
      linarith
    have hD : 0 ≤ C * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := by positivity
    exact (e_fixed_linear_c hC hB N0 hN0 hL (ℓ + 1)).trans (by push_cast; dsimp only [Bval]; nlinarith)
  have hCt_pos := hTop.2.1; have hCm_pos := hTop.2.2.1
  calc oddSyracuseBadRatioC c N0 (Y : ℝ)
      ≤ 2 * (Y : ℝ) ^ (-(1 / 51 : ℝ)) + C_t * (Real.log (Y : ℝ)) ^ (-(1 : ℝ)) + C_m * pWinC c N0 ((Y : ℝ) ^ (1 / α_stab)) := htop
    _ ≤ 2 * (51 * v ^ (-c_s)) + C_t * v ^ (-c_s) + C_m * (C_dom_stab * Bval + K1 * v ^ (-c_s)) :=
        add_le_add (add_le_add (by linarith) (mul_le_mul_of_nonneg_left hlogY hCt_pos.le)) (mul_le_mul_of_nonneg_left hpwin_bd hCm_pos.le)
    _ = _ := by dsimp only [Bval]; ring

/-- Parameterised zero-`delta` stitching theorem for any window exponent `c_s ∈ (0, 1]` with
`c' = (c_s / (1 + c_s)) * (rate / Real.log 2) ≤ 1 / 51`. -/
theorem odd_c_shortcut_of_cs_and_top_transfer {c : ℕ} (hc : c % 2 = 1) {C rate c_s : ℝ}
    (hC : 0 < C) (hrate : 0 < rate) (hc_s0 : 0 < c_s) (hc_s1 : c_s ≤ 1)
    (hc_s_cap : c_s / (1 + c_s) * (rate / Real.log 2) ≤ 1 / 51)
    {L0 : ℕ} (hB : FixedBarrierLinearC c C rate L0)
    {X_t C_t C_m : ℝ} (hTop : TopTransferBoundC c X_t C_t C_m)
    {Cs Xs : ℝ}
    (hIter : let K1 : ℝ := 2 * Cs / (1 - α_stab ^ (-c_s))
      ∀ (N0 : ℕ), 1 ≤ N0 → ∀ (v : ℝ), 0 < v → max Y_dom_stab Xs ≤ Real.exp v →
        (N0 : ℝ) ≤ Real.exp v → ∀ (y : ℝ), (Real.exp v) ^ α_stab ≤ y →
          ∃ x1 : ℝ, Real.exp v ≤ x1 ∧ x1 < (Real.exp v) ^ α_stab ∧
            pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * (Real.log x1) ^ (-c_s) ∧
            pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * v ^ (-c_s) ∧
            ∀ B : ℝ, (∀ ℓ ∈ Finset.Icc (Nat.log 2 ⌈x1 ^ α_stab⌉₊) (Nat.log 2 ⌈(x1 ^ α_stab) ^ α_stab⌉₊),
              eC c N0 (ℓ + 1) ≤ B) → pWinC c N0 y ≤ C_dom_stab * B + K1 * v ^ (-c_s)) :
    let c' : ℝ := (c_s / (1 + c_s)) * (rate / Real.log 2)
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤ K * (N0 : ℝ) ^ (-c') * (X : ℝ) := by
  intro c'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2_lt1 : Real.log 2 < 1 := by linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  set w : ℝ := c_s / (1 + c_s)
  have hw0 : 0 < w := div_pos hc_s0 (by linarith)
  have h1mw : 1 - w = 1 / (1 + c_s) := by dsimp only [w]; field_simp [show (1 + c_s : ℝ) ≠ 0 by linarith]; ring
  have h1mw_pos : 0 < 1 - w := by rw [h1mw]; positivity
  have hc'_pos : 0 < c' := mul_pos hw0 (div_pos hrate hl2)
  set K1 : ℝ := 2 * Cs / (1 - α_stab ^ (-c_s))
  have hCt_pos := hTop.2.1; have hCm_pos := hTop.2.2.1
  set Mth : ℝ := max (max Y_dom_stab Xs) (max X_t 1)
  set Lstar : ℕ := max L0 (max ⌈4 / ((1 - w) ^ 2 * rate ^ 2)⌉₊ (logStartupGuard Mth (2 * (1 - w) * rate))) + 1
  set Ksmall_lin : ℝ := 2 * C * (α_stab ^ 2 / Real.log 2 + 1)
  set Klarge_lin : ℝ := (102 + C_t) + C_m * (C_dom_stab * C * (α_stab ^ 3 / Real.log 2 + 2) + K1)
  set Ks : ℝ := max (max Ksmall_lin Klarge_lin) (((2 : ℝ) ^ Lstar) ^ c') * Real.exp (w * rate)
  have hKs_pos : 0 < Ks := mul_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) c') (le_max_right _ _)) (Real.exp_pos _)
  refine ⟨2 * Ks, by linarith, fun N0 hN0 X hX => ?_⟩
  have hN0pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (by omega : 0 < N0)
  have hO : ∀ Y : ℕ, (oddSyracuseBadCountC c N0 Y : ℝ) ≤ (Ks * (N0 : ℝ) ^ (-c')) * (Y : ℝ) := by
    intro Y; rcases Nat.lt_or_ge Y 2 with hYlt | hY2
    · rw [oddSyracuseBadCountC_small c N0 Y hN0 (by omega)]; simp; positivity
    · have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      rw [show (oddSyracuseBadCountC c N0 Y : ℝ) ≤ (Ks * (N0 : ℝ) ^ (-c')) * (Y : ℝ) ↔
        oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ Ks * (N0 : ℝ) ^ (-c') by unfold oddSyracuseBadRatioC; rw [Nat.floor_natCast, div_le_iff₀ hYpos]]
      set L := Nat.log 2 N0
      by_cases hsmall : L < Lstar
      · have hN0le : (N0 : ℝ) ≤ (2 : ℝ) ^ Lstar := by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) N0).le.trans (Nat.pow_le_pow_right (by norm_num) hsmall)
        have hpow := Real.rpow_le_rpow hN0pos.le hN0le hc'_pos.le
        have hcancel : (N0 : ℝ) ^ c' * (N0 : ℝ) ^ (-c') = 1 := by rw [← Real.rpow_add hN0pos]; simp
        have he1 : 1 ≤ Real.exp (w * rate) := Real.one_le_exp (by positivity)
        have hp := Real.rpow_pos_of_pos hN0pos (-c')
        calc oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ 1 := oddSyracuseBadRatioC_le_one c N0 (by exact_mod_cast (by omega : 1 ≤ Y))
          _ ≤ ((2 : ℝ) ^ Lstar) ^ c' * (N0 : ℝ) ^ (-c') := by nlinarith
          _ ≤ Ks * (N0 : ℝ) ^ (-c') := mul_le_mul_of_nonneg_right (by dsimp only [Ks]; nlinarith [le_max_right (max Ksmall_lin Klarge_lin) (((2 : ℝ) ^ Lstar) ^ c'), Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Lstar) c']) hp.le
      · push Not at hsmall
        have hL0 : L0 ≤ L := le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) hsmall
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.succ_pos _).trans_le hsmall
        have hLc : 4 / ((1 - w) ^ 2 * rate ^ 2) ≤ (L : ℝ) := (Nat.le_ceil _).trans (by
          exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_succ _)).trans hsmall)
        have hLlog : logStartupGuard Mth (2 * (1 - w) * rate) ≤ L := (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_succ _)).trans hsmall
        set v : ℝ := Real.exp ((1 - w) * rate * (L : ℝ))
        have hv1 : 1 ≤ v := Real.one_le_exp (by positivity)
        have hevM : Mth ≤ Real.exp v := (show Mth ≤ v by
          simpa [v, show 2 * (1 - w) * rate * (L : ℝ) / 2 = (1 - w) * rate * (L : ℝ) by ring]
            using exp_half_rate_ge_of_logStartupGuard (by positivity : 0 < 2 * (1 - w) * rate) hLlog).trans (by linarith [Real.add_one_le_exp v])
        have hN0v : (N0 : ℝ) ≤ Real.exp v := by
          have hN0lt : (N0 : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N0
          have hq : ((1 - w) * rate * (L : ℝ)) ^ 2 / 2 ≤ v := by simpa [v] using Real.pow_div_factorial_le_exp (x := (1 - w) * rate * (L : ℝ)) (by positivity) 2
          have h1 : 4 ≤ (1 - w) ^ 2 * rate ^ 2 * (L : ℝ) := by rw [div_le_iff₀ (by positivity)] at hLc; linarith
          rw [show (2 : ℝ) ^ (L + 1) = Real.exp (((L : ℝ) + 1) * Real.log 2) by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf] at hN0lt
          exact hN0lt.le.trans (Real.exp_le_exp.mpr ((by nlinarith : ((L : ℝ) + 1) * Real.log 2 ≤ ((1 - w) * rate * (L : ℝ)) ^ 2 / 2).trans hq))
        have hbal1 : v * Real.exp (-(rate * (L : ℝ))) = Real.exp (-(w * rate * (L : ℝ))) := by dsimp only [v]; rw [← Real.exp_add]; congr 1; ring
        have hbal2 : Real.exp (-(rate * (L : ℝ))) ≤ Real.exp (-(w * rate * (L : ℝ))) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_pos (mul_pos h1mw_pos hrate) (show (0 : ℝ) < (L : ℝ) by linarith)])
        have hbal3 : v ^ (-c_s) = Real.exp (-(w * rate * (L : ℝ))) := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < v), Real.log_exp]; congr 1
          rw [h1mw]; dsimp only [w]; field_simp [show (1 + c_s : ℝ) ≠ 0 by linarith]
        set E1 : ℝ := Real.exp (-(w * rate * (L : ℝ))); have hE1_pos : 0 < E1 := Real.exp_pos _
        have hE1_to_N0 : E1 ≤ Real.exp (w * rate) * (N0 : ℝ) ^ (-c') := by
          have hlogN0 : Real.log (N0 : ℝ) < ((L : ℝ) + 1) * Real.log 2 := by
            have hlt := Real.log_lt_log hN0pos (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N0 : (N0 : ℝ) < 2 ^ (L + 1))
            rw [Real.log_pow] at hlt; push_cast at hlt; linarith
          rw [Real.rpow_def_of_pos hN0pos, ← Real.exp_add]; apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_right hlogN0.le hc'_pos.le
          have heq : ((L : ℝ) + 1) * Real.log 2 * c' = w * rate * ((L : ℝ) + 1) := by dsimp only [c', w]; field_simp [hl2.ne']
          linarith
        have hratio_E1 : oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ max Ksmall_lin Klarge_lin * E1 := by
          by_cases hYlt' : (Y : ℝ) < (Real.exp v) ^ (α_stab ^ 2)
          · have hs := OddCTier1FixedBarrierHeadlineCore.small_uniform_linear_c hc hC hB N0 hN0 hL0 v Y hY2 hYlt'
            have h1 : (α_stab ^ 2 / Real.log 2 * v + 1) * Real.exp (-(rate * (L : ℝ))) ≤ (α_stab ^ 2 / Real.log 2 + 1) * E1 := by
              rw [add_mul, mul_assoc, hbal1, one_mul]; nlinarith [hbal2]
            have h2 : oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ Ksmall_lin * E1 := by dsimp only [Ksmall_lin]; nlinarith [hC, h1, hs]
            exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE1_pos.le)
          · push Not at hYlt'
            have hl := large_uniform_cs_c hC hc_s0 hc_s1 hB hTop hIter N0 hN0 hL0 v hv1
              ((le_max_left _ _).trans hevM) ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hevM) hN0v Y hYlt' hc_s_cap
            have h1 : (α_stab ^ 3 / Real.log 2 * v + 2) * Real.exp (-(rate * (L : ℝ))) ≤ (α_stab ^ 3 / Real.log 2 + 2) * E1 := by
              rw [add_mul, mul_assoc, hbal1]; nlinarith [hbal2]
            have h2 : oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ Klarge_lin * E1 := by
              rw [hbal3] at hl
              have hl' : oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ (102 + C_t) * E1 + C_m * (C_dom_stab * C * ((α_stab ^ 3 / Real.log 2 * v + 2) * Real.exp (-(rate * (L : ℝ)))) + K1 * E1) := by simpa only [mul_assoc] using hl
              have hstep : C_dom_stab * C * ((α_stab ^ 3 / Real.log 2 * v + 2) * Real.exp (-(rate * (L : ℝ)))) ≤ C_dom_stab * C * ((α_stab ^ 3 / Real.log 2 + 2) * E1) :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg C_dom_stab_pos.le hC.le)
              have hstep2 := mul_le_mul_of_nonneg_left (add_le_add hstep (le_rfl : K1 * E1 ≤ K1 * E1)) hCm_pos.le
              have heq : (102 + C_t) * E1 + C_m * (C_dom_stab * C * ((α_stab ^ 3 / Real.log 2 + 2) * E1) + K1 * E1) = Klarge_lin * E1 := by dsimp only [Klarge_lin]; ring
              linarith [hl', hstep2, heq]
            exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE1_pos.le)
        calc oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ max Ksmall_lin Klarge_lin * E1 := hratio_E1
          _ ≤ max Ksmall_lin Klarge_lin * (Real.exp (w * rate) * (N0 : ℝ) ^ (-c')) := mul_le_mul_of_nonneg_left hE1_to_N0 (le_trans (by positivity) (le_max_left _ _))
          _ = (max Ksmall_lin Klarge_lin * Real.exp (w * rate)) * (N0 : ℝ) ^ (-c') := by ring
          _ ≤ Ks * (N0 : ℝ) ^ (-c') := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (Real.rpow_nonneg hN0pos.le _)
  have hAC := OddCTier1FixedBarrierHeadlineCore.even_to_odd_Icc_shortcut_bound hc N0 (by positivity) hO X
  change (AC c N0 X : ℝ) ≤ 2 * Ks * (N0 : ℝ) ^ (-c') * (X : ℝ); linarith

/-! ## 3. Unconditional `0`-Axiom Tier 2 Headline Theorems (`PT #332`) -/

private lemma collatzStep_of_shortcut_bound {c' : ℝ}
    (h : ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (ExcShortcutC 1 N0)).card : ℝ) ≤ K * (N0 : ℝ) ^ (-c') * (X : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-c') * (X : ℝ) := by
  obtain ⟨K, hK, hbd⟩ := h
  refine ⟨K, hK, fun N0 hN0 X hX => ?_⟩
  have hsub : (Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N) ⊆
      (Finset.Icc 1 X).filter (ExcShortcutC 1 N0) := fun N hN => by
    rw [Finset.mem_filter] at hN ⊢; refine ⟨hN.1, fun k => ?_⟩
    obtain ⟨m, hm⟩ := col_orbit_subset_shortcut N k; rw [← hm]; exact hN.2 m
  exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hbd N0 hN0 X hX)

/-- Unconditional concrete Tier 2 bound on `collatzShortcutC c` for all odd `c ≥ 1`, `3 ∤ c`. -/
theorem odd_c_shortcut_tier2_unconditional_concrete {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤ K * (N0 : ℝ) ^ (-cPrimeTier2Concrete) * (X : ℝ) := by
  obtain ⟨Xt, Ct, Cm, hTop⟩ := topTransferBoundC_uncond hc hc3
  obtain ⟨Cc, hCc, Lc, hBc⟩ := fixedBarrier_failure_count_sharp_concrete_odd_c hc hc3
  obtain ⟨Cs, Xs, _, _, _, hIter⟩ := odd_c_unconditional_iterated_window_bound_four_ninths hc hc3
  have hcap : (4 / 9 : ℝ) / (1 + 4 / 9) * (cBSharpConcrete / Real.log 2) ≤ 1 / 51 := by
    have heq : (4 / 9 : ℝ) / (1 + 4 / 9) * (cBSharpConcrete / Real.log 2) = cPrimeTier2Concrete := by
      unfold cPrimeTier2Concrete; norm_num
    rw [heq]; linarith [nashida_tier2_exponent_comparisons.2.2.2.2.2.1, nashida_tier2_exponent_comparisons.2.2.2.2.2.2.1, nashida_tier2_exponent_comparisons.2.2.2.2.2.2.2.1]
  have hres := odd_c_shortcut_of_cs_and_top_transfer hc hCc cBSharpConcrete_pos (by norm_num) (by norm_num) hcap hBc hTop hIter
  simpa only [show ((4 / 9 : ℝ) / (1 + 4 / 9)) * (cBSharpConcrete / Real.log 2) = cPrimeTier2Concrete by unfold cPrimeTier2Concrete; norm_num] using hres

/-- Unconditional concrete Tier 2 bound on literal standard `collatzStep` (`≈ 0.01464890`, `4,178x` Nashida). -/
theorem collatzStep_tier2_unconditional_concrete :
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier2Concrete) * (X : ℝ) :=
  collatzStep_of_shortcut_bound (odd_c_shortcut_tier2_unconditional_concrete (c := 1) (by decide) (by decide))

/-- Unconditional rational Tier 2 bound on literal standard `collatzStep` (`7 / 500 = 0.014 > 1 / 100`, `> 3,990x` Nashida). -/
theorem collatzStep_tier2_unconditional_rational :
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier2Rational) * (X : ℝ) := by
  obtain ⟨K, hK, hbd⟩ := collatzStep_tier2_unconditional_concrete
  refine ⟨K, hK, fun N0 hN0 X hX => (hbd N0 hN0 X hX).trans ?_⟩
  have hpow : (N0 : ℝ) ^ (-cPrimeTier2Concrete) ≤ (N0 : ℝ) ^ (-cPrimeTier2Rational) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) (by linarith [nashida_tier2_exponent_comparisons.2.2.1])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK.le) (Nat.cast_nonneg X)

/-- Unconditional Tier 2 supremum bound on literal standard `collatzStep`:
for every `ε > 0`, `c' = (1 / 3) * cramerPowerSavingCeiling - ε ≈ 0.01668149 - ε` (`4,757.8x` Nashida). -/
theorem collatzStep_tier2_unconditional_supremum_eps :
    ∀ eps : ℝ, 0 < eps →
      ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
          K * (N0 : ℝ) ^ (-(cPrimeTier2Supremum - eps)) * (X : ℝ) := fun eps heps => by
  by_cases hbig : cPrimeTier2Supremum ≤ eps
  · refine ⟨1, one_pos, fun N0 hN0 X _ => ?_⟩
    have hcard : (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp : (Finset.Icc 1 X).card ≤ X)
    have hpow : (1 : ℝ) ≤ (N0 : ℝ) ^ (-(cPrimeTier2Supremum - eps)) := Real.one_le_rpow (by exact_mod_cast hN0) (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) X]
  · push Not at hbig
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set η : ℝ := min (1 / 4) (3 * eps / 4)
    have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
    have hη_half : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set c_s : ℝ := 1 / 2 - η
    have hc_s0 : 0 < c_s := by dsimp only [c_s]; linarith
    have hc_s1 : c_s ≤ 1 := by dsimp only [c_s]; linarith
    set w : ℝ := c_s / (1 + c_s)
    have hw_lo : 1 / 3 - 2 * η / 3 ≤ w := by
      dsimp only [w, c_s]; rw [le_div_iff₀ (by linarith)]; nlinarith [hη0, hη_half]
    have hw_lt : w < 1 / 3 := by dsimp only [w, c_s]; rw [div_lt_iff₀ (by linarith)]; linarith
    have hw_eps : cPrimeTier2Supremum - eps / 2 ≤ w * cramerPowerSavingCeiling := by
      have hceil_lt1 := cramerPowerSavingCeiling_lt_one; have hceil_pos := cramerPowerSavingCeiling_pos
      have hη_le : η ≤ 3 * eps / 4 := min_le_right _ _
      unfold cPrimeTier2Supremum; nlinarith [hw_lo]
    set epsB : ℝ := min (cramerFixedBarrierCeiling / 2) (Real.log 2 * (eps / 2) / w)
    have hw_pos : 0 < w := div_pos hc_s0 (by linarith)
    have hepsB_pos : 0 < epsB := lt_min (by linarith [cramerFixedBarrierCeiling_pos]) (div_pos (mul_pos hl2 (by linarith)) hw_pos)
    have hepsB_lt : epsB < cramerFixedBarrierCeiling := lt_of_le_of_lt (min_le_left _ _) (by linarith [cramerFixedBarrierCeiling_pos])
    have hepsB_le : w * (epsB / Real.log 2) ≤ eps / 2 := by
      have h1 : epsB ≤ Real.log 2 * (eps / 2) / w := min_le_right _ _
      rw [le_div_iff₀ hw_pos] at h1; rw [mul_div_assoc', div_le_iff₀ hl2]; nlinarith
    have hce_ge : cPrimeTier2Supremum - eps ≤ w * ((cramerFixedBarrierCeiling - epsB) / Real.log 2) := by
      have hrew : w * ((cramerFixedBarrierCeiling - epsB) / Real.log 2) = w * cramerPowerSavingCeiling - w * (epsB / Real.log 2) := by
        unfold cramerPowerSavingCeiling; ring
      linarith [hw_eps, hepsB_le]
    have hcap : w * ((cramerFixedBarrierCeiling - epsB) / Real.log 2) ≤ 1 / 51 := by
      have hlt : w * ((cramerFixedBarrierCeiling - epsB) / Real.log 2) < cPrimeTier2Supremum := by
        unfold cPrimeTier2Supremum cramerPowerSavingCeiling
        have h1 : (cramerFixedBarrierCeiling - epsB) / Real.log 2 < cramerFixedBarrierCeiling / Real.log 2 :=
          div_lt_div_of_pos_right (by linarith) hl2
        nlinarith [hw_lt, div_pos (sub_pos.mpr hepsB_lt) hl2, cramerPowerSavingCeiling_pos]
      exact hlt.le.trans nashida_tier2_exponent_comparisons.2.2.2.2.2.2.2.1.le
    obtain ⟨Xt, Ct, Cm, hTop⟩ := topTransferBoundC_uncond (c := 1) (by decide) (by decide)
    obtain ⟨Ce, hCe, Le, hBe⟩ := fixedBarrier_failure_count_cramer_eps_odd_c (c := 1) (by decide) (by decide) hepsB_pos hepsB_lt
    obtain ⟨Cs, Xs, _, _, _, hIter⟩ := odd_c_unconditional_iterated_window_bound_half_minus_eta (c := 1) (by decide) (by decide) hη0 hη_half
    obtain ⟨K, hK, hbd⟩ := collatzStep_of_shortcut_bound
      (odd_c_shortcut_of_cs_and_top_transfer (by decide) hCe (sub_pos.mpr hepsB_lt) hc_s0 hc_s1 hcap hBe hTop hIter)
    refine ⟨K, hK, fun N0 hN0 X hX => (hbd N0 hN0 X hX).trans ?_⟩
    have hpow : (N0 : ℝ) ^ (-(w * ((cramerFixedBarrierCeiling - epsB) / Real.log 2))) ≤ (N0 : ℝ) ^ (-(cPrimeTier2Supremum - eps)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK.le) (Nat.cast_nonneg X)

/-- Unconditional Tier 2 limit at `c_s = 4 / 9`: `∀ ε > 0, c' = (4 / 13) * cramerPowerSavingCeiling - ε`. -/
theorem collatzStep_tier2_unconditional_limit_four_ninths_eps :
    ∀ eps : ℝ, 0 < eps →
      ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
          K * (N0 : ℝ) ^ (-(cPrimeTier2LimitFourNinths - eps)) * (X : ℝ) := fun eps heps => by
  obtain ⟨K, hK, hbd⟩ := collatzStep_tier2_unconditional_supremum_eps eps heps
  refine ⟨K, hK, fun N0 hN0 X hX => (hbd N0 hN0 X hX).trans ?_⟩
  have hpow : (N0 : ℝ) ^ (-(cPrimeTier2Supremum - eps)) ≤ (N0 : ℝ) ^ (-(cPrimeTier2LimitFourNinths - eps)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) (by linarith [nashida_tier2_exponent_comparisons.2.2.2.2.2.2.1])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK.le) (Nat.cast_nonneg X)

/-! ## 4. Non-Vacuity, Foil Witnesses, & Principal Declaration (`PT #332`) -/

/-- Literal `collatzStep` identity, Tier 2 Nashida comparisons (`> 10⁻²`, `> 3,990x`, `> 4,150x`),
`< 1 / 51` transfer compatibility, multi-foil witnesses, and `collatz_conjecture_closed = false`. -/
theorem pt332_nonvacuity_and_foil_witnesses :
    (∀ n : ℕ, PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep n = if n % 2 = 0 then n / 2 else 3 * n + 1) ∧
    ((1 / 100 : ℝ) < cPrimeTier2Rational ∧ 3990 * cPrimeNashida < cPrimeTier2Rational ∧
      cPrimeTier2Rational < cPrimeTier2Concrete ∧ 4150 * cPrimeNashida < cPrimeTier2Concrete ∧
      cPrimeTier2Concrete < cPrimeTier2LimitFourNinths ∧ cPrimeTier2LimitFourNinths < cPrimeTier2Supremum ∧
      cPrimeTier2Supremum < 1 / 51 ∧ (1 / 51 : ℝ) < 1) ∧
    (PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep 1 = 4 ∧
      (collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23 ∧
      (∀ n : ℕ, collatzShortcutC 3 (3 * n) = 3 * collatzShortcutC 1 n) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[7] 13 = 13)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hc := nashida_tier2_exponent_comparisons; have hw := pt331_nonvacuity_and_foil_witnesses
  have hf := hw.2.2.1
  exact ⟨hw.1, ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2⟩,
    ⟨hf.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2⟩, ⟨false, rfl⟩⟩

/-- **Principal Declaration (`PT #332`, Unconditional Tier 2 Headline Record):**
`0`-axiom unconditional Tier 2 bounds smashing `c' ≥ 10⁻²` and `> 4,178x` Nashida on literal
`collatzStep` and all odd `c ≥ 1` (`3 ∤ c`), with supremum `(1 / 3) * cramerPowerSavingCeiling - ε`. -/
theorem odd_c_tier2_fixed_barrier_headline_core :
    (∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X → (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤ K * (N0 : ℝ) ^ (-cPrimeTier2Concrete) * (X : ℝ)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X → (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤ K * (N0 : ℝ) ^ (-cPrimeTier2Rational) * (X : ℝ)) ∧
    (∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X → (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤ K * (N0 : ℝ) ^ (-(cPrimeTier2LimitFourNinths - eps)) * (X : ℝ)) ∧
    (∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X → (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤ K * (N0 : ℝ) ^ (-(cPrimeTier2Supremum - eps)) * (X : ℝ)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X → (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤ K * (N0 : ℝ) ^ (-cPrimeTier2Concrete) * (X : ℝ)) ∧
    ((∀ n : ℕ, PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep n = if n % 2 = 0 then n / 2 else 3 * n + 1) ∧
      ((1 / 100 : ℝ) < cPrimeTier2Rational ∧ 3990 * cPrimeNashida < cPrimeTier2Rational ∧ cPrimeTier2Rational < cPrimeTier2Concrete ∧ 4150 * cPrimeNashida < cPrimeTier2Concrete ∧ cPrimeTier2Concrete < cPrimeTier2LimitFourNinths ∧ cPrimeTier2LimitFourNinths < cPrimeTier2Supremum ∧ cPrimeTier2Supremum < 1 / 51) ∧
      (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false)) := by
  have hw := pt332_nonvacuity_and_foil_witnesses
  exact ⟨collatzStep_tier2_unconditional_concrete, collatzStep_tier2_unconditional_rational,
    collatzStep_tier2_unconditional_limit_four_ninths_eps, collatzStep_tier2_unconditional_supremum_eps,
    fun hc hc3 => odd_c_shortcut_tier2_unconditional_concrete hc hc3,
    ⟨hw.1, ⟨hw.2.1.1, hw.2.1.2.1, hw.2.1.2.2.1, hw.2.1.2.2.2.1, hw.2.1.2.2.2.2.1, hw.2.1.2.2.2.2.2.1, hw.2.1.2.2.2.2.2.2.1⟩, hw.2.2.2⟩⟩

end
end PostTaoBridge.OddCTier2FixedBarrierHeadlineCore

/- APAF Bioinformatics | OddCTier2FixedBarrierHeadlineCore.lean | Approved | 2026-12-30 -/
