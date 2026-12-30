/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Calculus.MeanValue
import PostTaoBridge.OddCSharpCramerFixedBarrierCore
import PostTaoBridge.OddCTier2FixedBarrierHeadlineCore

/-!
# Odd-`c` Tier 3 Sharp Cramér Rational Bounds & Parametric Arbitrary-`A` Stitch (`PT #336`, Wave 105)

Standalone, `MeasureTheory`-free, `native_decide`-free, `sorryAx`-free module providing:
1. Elementary derivative-based rational Taylor/artanh enclosures of `Real.log 2` (`2e-10`),
   `Real.log 3` (`5e-10`), `logTwoThree` (`2e-9`), `cramerFixedBarrierCeiling` (`5e-9`), and
   `cramerPowerSavingCeiling` (`8e-9`).
2. Pure-kernel certification of the full Flagship 1 exponent ladder with
   `cPrimeTier3Rational := 1 / 20`, plus `14260 * cPrimeNashida < 1 / 20` and
   `14273 * cPrimeNashida < cramerPowerSavingCeiling`.
3. Foundational parametric arbitrary-`A` + widened-top-transfer Tier 3 Master Stitch theorems
   (`odd_c_shortcut_tier3_of_widened_top_and_arbitrary_A`,
   `collatzStep_tier3_of_widened_top_and_arbitrary_A`, rational `1 / 20` corollaries, and a
   `PT #332a`-style dyadic-block convenience adapter). Zero unproved axioms.

## External Attribution
- Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `doi:10.5281/zenodo.22986677`, tag `r8`).
- Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`).
- Lech Mazur (`aiXiv:2609.01706`, ProofAtlas / `Erdos1135`).
- Jaan Allikvere (`doi:10.5281/zenodo.21499244`).
- Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `doi:10.5281/zenodo.24143728`).
- Terence Tao (`arXiv:1909.03562`).

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCTier3CramerRationalBoundsBase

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
open PostTaoBridge.OddCTier1FixedBarrierHeadlineCore
open PostTaoBridge.OddCTier2FixedBarrierHeadlineCore

noncomputable section

/-! ## 1. Pure-Kernel Rational Artanh & Binary-Barrier Enclosures -/

/-- Partial sum `2 * ∑_{j < n} x^(2j + 1) / (2j + 1)` approximating `Real.log ((1 + x) / (1 - x))`. -/
def artanhSum (n : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range n, x ^ (2 * j + 1) / (2 * (j : ℝ) + 1)

private lemma hasDerivAt_artanhSum (n : ℕ) (x : ℝ) :
    HasDerivAt (artanhSum n) (2 * ∑ j ∈ Finset.range n, x ^ (2 * j)) x := by
  refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul 2
  convert (hasDerivAt_pow (2 * j + 1) x).div_const (2 * (j : ℝ) + 1) using 1
  push_cast; field_simp [show (2 * (j : ℝ) + 1) ≠ 0 by positivity]

private lemma geom_sum_even_eq (n : ℕ) {x : ℝ} (hx : x ^ 2 ≠ 1) :
    ∑ j ∈ Finset.range n, x ^ (2 * j) = (1 - x ^ (2 * n)) / (1 - x ^ 2) := by
  have h2 : ∑ j ∈ Finset.range n, x ^ (2 * j) = ∑ j ∈ Finset.range n, (x ^ 2) ^ j :=
    Finset.sum_congr rfl fun j _ => by rw [pow_mul]
  rw [h2, geom_sum_eq hx n, ← pow_mul]
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx.symm]; ring

private lemma hasDerivAt_half_log_ratio {t : ℝ} (h1p : 0 < 1 + t) (h1m : 0 < 1 - t) :
    HasDerivAt (fun s : ℝ => ((1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s)) / 2)
      (Real.log ((1 + t) / (1 - t)) / 2) t := by
  have dp : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have dm : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
  have d1 : HasDerivAt (fun s : ℝ => (1 + s) * Real.log (1 + s)) (Real.log (1 + t) + 1) t :=
    (dp.mul (dp.log h1p.ne')).congr_deriv (by field_simp [h1p.ne'])
  have d2 : HasDerivAt (fun s : ℝ => (1 - s) * Real.log (1 - s)) (-(Real.log (1 - t) + 1)) t :=
    (dm.mul (dm.log h1m.ne')).congr_deriv (by field_simp [h1m.ne']; ring)
  exact ((d1.add d2).div_const 2).congr_deriv (by rw [Real.log_div h1p.ne' h1m.ne']; ring)

/-- Elementary derivative-based enclosure for `Real.log ((1 + x) / (1 - x))` on `[0, 1)`. -/
theorem artanh_log_bounds (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    artanhSum n x ≤ Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      artanhSum n x + 2 * x ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - x ^ 2)) := by
  have hden : 0 < 1 - x ^ 2 := by nlinarith
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t)
  have hf_eq : f x = Real.log ((1 + x) / (1 - x)) := by
    dsimp only [f]; rw [Real.log_div (by linarith) (by linarith)]
  have hdf : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (2 / (1 - t ^ 2)) t := fun t ht => by
    have h1p : (1 + t) ≠ 0 := by linarith [ht.1]
    have h1m : (1 - t) ≠ 0 := by linarith [ht.2, hx1]
    have hp : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hm : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    convert (hp.log h1p).sub (hm.log h1m) using 1
    field_simp [h1p, h1m, show (1 - t ^ 2) ≠ 0 by nlinarith [ht.1, ht.2, hx1]]; ring
  let gLo : ℝ → ℝ := fun t => f t - artanhSum n t
  have hdgLo : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt gLo (2 * t ^ (2 * n) / (1 - t ^ 2)) t := fun t ht => by
    have hne : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht.2, hx1]
    convert (hdf t ht).sub (hasDerivAt_artanhSum n t) using 1
    rw [geom_sum_even_eq n hne]; field_simp [sub_ne_zero.mpr hne.symm]; ring
  have hmonoLo : MonotoneOn gLo (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t ht => (hdgLo t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdgLo t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have hm := interior_subset ht; rw [(hdgLo t hm).deriv]
      exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hm.1 _)) (by nlinarith [hm.1, hm.2, hx1]))
  let rem : ℝ → ℝ := fun t => 2 * t ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - x ^ 2))
  have hdrem : ∀ t : ℝ, HasDerivAt rem (2 * t ^ (2 * n) / (1 - x ^ 2)) t := fun t => by
    convert ((hasDerivAt_pow (2 * n + 1) t).const_mul 2).div_const ((2 * (n : ℝ) + 1) * (1 - x ^ 2)) using 1
    push_cast; field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity, hden.ne']
  let gHi : ℝ → ℝ := fun t => artanhSum n t + rem t - f t
  have hdgHi : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt gHi (2 * t ^ (2 * n) * (1 / (1 - x ^ 2) - 1 / (1 - t ^ 2))) t := fun t ht => by
    have hne : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht.2, hx1]
    convert ((hasDerivAt_artanhSum n t).add (hdrem t)).sub (hdf t ht) using 1
    rw [geom_sum_even_eq n hne]; field_simp [sub_ne_zero.mpr hne.symm, hden.ne']; ring
  have hmonoHi : MonotoneOn gHi (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t ht => (hdgHi t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdgHi t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have hm := interior_subset ht; rw [(hdgHi t hm).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hm.1 _))
        (sub_nonneg.mpr (one_div_le_one_div_of_le hden (by nlinarith [hm.1, hm.2]))))
  have hlo := hmonoLo ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hhi := hmonoHi ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  rw [show gLo 0 = 0 by simp [gLo, f, artanhSum]] at hlo
  rw [show gHi 0 = 0 by simp [gHi, f, artanhSum, rem]] at hhi
  rw [← hf_eq]; exact ⟨by dsimp only [gLo] at hlo; linarith, by dsimp only [gHi] at hhi; linarith⟩

/-- Pure-kernel `< 2e-10` rational enclosure of `Real.log 2` via 9-term `artanh (1 / 3)`. -/
theorem log_two_artanh_bounds :
    (6931471804 / 10000000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (6931471806 / 10000000000 : ℝ) := by
  have h := artanh_log_bounds 9 (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 by norm_num] at h
  exact ⟨(by unfold artanhSum; simp [Finset.sum_range_succ]; norm_num : _ ≤ _).trans h.1,
    h.2.trans (by unfold artanhSum; simp [Finset.sum_range_succ]; norm_num)⟩

/-- Pure-kernel `< 5e-10` rational enclosure of `Real.log 3` via `log 2 + 2 artanh (1 / 5)`. -/
theorem log_three_artanh_bounds :
    (10986122883 / 10000000000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (10986122888 / 10000000000 : ℝ) := by
  have h2 := log_two_artanh_bounds
  have h32 := artanh_log_bounds 6 (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = (3 : ℝ) / 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num)] at h32
  have hlo : (4054651079 / 10000000000 : ℝ) ≤ artanhSum 6 (1 / 5) := by unfold artanhSum; simp [Finset.sum_range_succ]; norm_num
  have hhi : artanhSum 6 (1 / 5) + 2 * (1 / 5 : ℝ) ^ (2 * 6 + 1) / ((2 * (6 : ℝ) + 1) * (1 - (1 / 5 : ℝ) ^ 2)) ≤
      (4054651082 / 10000000000 : ℝ) := by unfold artanhSum; simp [Finset.sum_range_succ]; norm_num
  exact ⟨by linarith [h2.1, h32.1, hlo], by linarith [h2.2, h32.2, hhi]⟩

/-- Pure-kernel `2e-9` rational enclosure of `logTwoThree = Real.log 3 / Real.log 2`. -/
theorem logTwoThree_artanh_bounds :
    (1584962500 / 1000000000 : ℝ) ≤ logTwoThree ∧ logTwoThree ≤ (1584962502 / 1000000000 : ℝ) := by
  have h2 := log_two_artanh_bounds; have h3 := log_three_artanh_bounds
  have hl2_pos : 0 < Real.log 2 := by linarith [h2.1]
  unfold logTwoThree
  exact ⟨(le_div_iff₀ hl2_pos).mpr (by linarith [h2.2, h3.1]),
    (div_le_iff₀ hl2_pos).mpr (by linarith [h2.1, h3.2])⟩

/-- Partial sum `∑_{j < n} u^(2j + 2) / ((2j + 2)(2j + 1))` for `binaryBarrierRate (u / 2)`. -/
def barrierRateSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, u ^ (2 * j + 2) / ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1))

private lemma hasDerivAt_barrierRateSum (n : ℕ) (u : ℝ) :
    HasDerivAt (barrierRateSum n) (artanhSum n u / 2) u := by
  unfold artanhSum
  rw [show 2 * (∑ j ∈ Finset.range n, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) / 2 =
      ∑ j ∈ Finset.range n, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) by ring]
  refine HasDerivAt.fun_sum fun j _ => ?_
  convert (hasDerivAt_pow (2 * j + 2) u).div_const ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)) using 1
  push_cast; field_simp [show (2 * (j : ℝ) + 1) ≠ 0 by positivity,
    show (2 * (j : ℝ) + 2) ≠ 0 by positivity]

/-- Elementary Taylor enclosure for `binaryBarrierRate (u / 2)` on `[0, 1)`. -/
theorem binaryBarrierRate_taylor_bounds (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    barrierRateSum n u ≤ binaryBarrierRate (u / 2) ∧
    binaryBarrierRate (u / 2) ≤
      barrierRateSum n u + u ^ (2 * n + 2) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * (1 - u ^ 2)) := by
  have hden : 0 < 1 - u ^ 2 := by nlinarith
  let g : ℝ → ℝ := fun t => ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / 2
  have hdg : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (Real.log ((1 + t) / (1 - t)) / 2) t :=
    fun t ht => hasDerivAt_half_log_ratio (by linarith [ht.1]) (by linarith [ht.2, hu1])
  let hLo : ℝ → ℝ := fun t => g t - barrierRateSum n t
  have hdLo : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt hLo (Real.log ((1 + t) / (1 - t)) / 2 - artanhSum n t / 2) t :=
    fun t ht => (hdg t ht).sub (hasDerivAt_barrierRateSum n t)
  have hmonoLo : MonotoneOn hLo (Set.Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun t ht => (hdLo t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdLo t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have hm := interior_subset ht; rw [(hdLo t hm).deriv]
      linarith [(artanh_log_bounds n hm.1 (lt_of_le_of_lt hm.2 hu1)).1])
  let rem : ℝ → ℝ := fun t => t ^ (2 * n + 2) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * (1 - u ^ 2))
  have hdrem : ∀ t : ℝ, HasDerivAt rem (t ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - u ^ 2))) t := fun t => by
    convert (hasDerivAt_pow (2 * n + 2) t).div_const
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * (1 - u ^ 2)) using 1
    push_cast; field_simp [show (2 * (n : ℝ) + 2) ≠ 0 by positivity, hden.ne']
  let hHi : ℝ → ℝ := fun t => barrierRateSum n t + rem t - g t
  have hdHi : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt hHi (artanhSum n t / 2 + t ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - u ^ 2)) -
        Real.log ((1 + t) / (1 - t)) / 2) t :=
    fun t ht => ((hasDerivAt_barrierRateSum n t).add (hdrem t)).sub (hdg t ht)
  have hmonoHi : MonotoneOn hHi (Set.Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun t ht => (hdHi t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdHi t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have hm := interior_subset ht; rw [(hdHi t hm).deriv]
      have hhi := (artanh_log_bounds n hm.1 (lt_of_le_of_lt hm.2 hu1)).2
      have hrem_le : t ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - t ^ 2)) ≤
          t ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - u ^ 2)) :=
        div_le_div_of_nonneg_left (pow_nonneg hm.1 _) (by positivity)
          (mul_le_mul_of_nonneg_left (by nlinarith [hm.1, hm.2]) (by positivity))
      have hhalf : (2 * t ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - t ^ 2))) / 2 =
          t ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - t ^ 2)) := by ring
      linarith [hhi, hrem_le, hhalf])
  rw [binaryBarrierRate_half_eq hu0 hu1]
  have hlo := hmonoLo ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hhi := hmonoHi ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  rw [show hLo 0 = 0 by simp [hLo, g, barrierRateSum]] at hlo
  rw [show hHi 0 = 0 by simp [hHi, g, barrierRateSum, rem]] at hhi
  exact ⟨by dsimp only [hLo, g] at hlo; linarith, by dsimp only [hHi, g] at hhi; linarith⟩

/-- Monotonicity of `binaryBarrierRate` on `[0, 1 / 2)`. -/
theorem binaryBarrierRate_mono {d1 d2 : ℝ} (h0 : 0 ≤ d1) (h12 : d1 ≤ d2) (h2 : d2 < 1 / 2) :
    binaryBarrierRate d1 ≤ binaryBarrierRate d2 := by
  let g : ℝ → ℝ := fun u => ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2
  have hdg : ∀ u ∈ Set.Icc (0 : ℝ) (2 * d2), HasDerivAt g (Real.log ((1 + u) / (1 - u)) / 2) u :=
    fun u hu => hasDerivAt_half_log_ratio (by linarith [hu.1]) (by linarith [hu.2, h2])
  have hmono : MonotoneOn g (Set.Icc 0 (2 * d2)) := monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 * d2))
    (fun u hu => (hdg u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hdg u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hm := interior_subset hu; rw [(hdg u hm).deriv]
      have : 0 ≤ Real.log ((1 + u) / (1 - u)) :=
        Real.log_nonneg ((one_le_div (by linarith [hm.2, h2])).mpr (by linarith [hm.1]))
      linarith)
  have h1 := binaryBarrierRate_half_eq (u := 2 * d1) (by linarith) (by linarith)
  have h2' := binaryBarrierRate_half_eq (u := 2 * d2) (by linarith) (by linarith)
  rw [show (2 * d1) / 2 = d1 by ring] at h1; rw [show (2 * d2) / 2 = d2 by ring] at h2'
  rw [h1, h2']; exact hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)

/-- Pure-kernel `< 5e-9` rational enclosure of `cramerFixedBarrierCeiling` (`0.0346881856...`). -/
theorem cramerFixedBarrierCeiling_rational_bounds :
    (34688182 / 1000000000 : ℝ) ≤ cramerFixedBarrierCeiling ∧
    cramerFixedBarrierCeiling ≤ (34688187 / 1000000000 : ℝ) := by
  have ht := logTwoThree_artanh_bounds; have ht_pos : 0 < logTwoThree := by linarith [ht.1]
  have hhalf_eq : 1 / logTwoThree - 1 / 2 = (2 / logTwoThree - 1) / 2 := by ring
  have hd_lo : (523719 / 2000000 : ℝ) / 2 ≤ 1 / logTwoThree - 1 / 2 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) ht_pos ht.2
    have h2 : (523719 / 2000000 : ℝ) ≤ 2 / (1584962502 / 1000000000 : ℝ) - 1 := by norm_num
    linarith [hhalf_eq, h1, h2]
  have hd_hi : 1 / logTwoThree - 1 / 2 ≤ (26185951 / 100000000 : ℝ) / 2 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) ht.1
    have h2 : 2 / (1584962500 / 1000000000 : ℝ) - 1 ≤ (26185951 / 100000000 : ℝ) := by norm_num
    linarith [hhalf_eq, h1, h2]
  have hmlo := binaryBarrierRate_mono (by norm_num) hd_lo (by linarith [cramerDisplacement_lt_half])
  have hmhi := binaryBarrierRate_mono cramerDisplacement_pos.le hd_hi (by norm_num)
  have htlo := (binaryBarrierRate_taylor_bounds 5 (u := (523719 / 2000000 : ℝ)) (by norm_num) (by norm_num)).1
  have hthi := (binaryBarrierRate_taylor_bounds 5 (u := (26185951 / 100000000 : ℝ)) (by norm_num) (by norm_num)).2
  exact ⟨(by unfold barrierRateSum; simp [Finset.sum_range_succ]; norm_num : _ ≤ _).trans (htlo.trans hmlo),
    (hmhi.trans hthi).trans (by unfold barrierRateSum; simp [Finset.sum_range_succ]; norm_num)⟩

/-- Pure-kernel `< 8e-9` rational enclosure of `cramerPowerSavingCeiling` (`0.0500444728...`). -/
theorem cramerPowerSavingCeiling_rational_bounds :
    (50044468 / 1000000000 : ℝ) ≤ cramerPowerSavingCeiling ∧
    cramerPowerSavingCeiling ≤ (50044476 / 1000000000 : ℝ) := by
  have hb := cramerFixedBarrierCeiling_rational_bounds; have hl2 := log_two_artanh_bounds
  have hl2_pos : 0 < Real.log 2 := by linarith [hl2.1]
  unfold cramerPowerSavingCeiling
  exact ⟨(le_div_iff₀ hl2_pos).mpr (by linarith [hb.1, hl2.2]),
    (div_le_iff₀ hl2_pos).mpr (by linarith [hb.2, hl2.1])⟩

/-! ## 2. Tier 3 Rational Constant `1 / 20` & Complete Flagship 1 Exponent Ladder -/

/-- Explicit rational Tier 3 power-saving exponent `1 / 20 = 0.05` (`> 14,260x` Nashida `r8`). -/
def cPrimeTier3Rational : ℝ := 1 / 20

theorem cPrimeTier3Rational_pos : 0 < cPrimeTier3Rational := by unfold cPrimeTier3Rational; norm_num

/-- Sharp upper bound on `fbFixedRate` via `logTwoThree_artanh_bounds` and 2-term barrier Taylor bound. -/
theorem fbFixedRate_le_sharp : fbFixedRate ≤ (777691 / 2000000000 : ℝ) := by
  have ht := logTwoThree_artanh_bounds; have ht_pos : 0 < logTwoThree := by linarith [ht.1]
  have hd0 : 0 ≤ adjustableBarrierDisplacement (1 / 2) fbEta := by
    unfold adjustableBarrierDisplacement fbEta; positivity
  have hd_hi : adjustableBarrierDisplacement (1 / 2) fbEta ≤ (394332 / 10000000 : ℝ) / 2 := by
    unfold adjustableBarrierDisplacement fbEta
    rw [show (1 / 2 : ℝ) * (1 / 16) / logTwoThree = 1 / (32 * logTwoThree) by ring]
    exact (div_le_div_iff₀ (mul_pos (by norm_num) ht_pos) (by norm_num)).mpr (by linarith [ht.1])
  have hfb : fbRate ≤ (777691 / 1000000000 : ℝ) :=
    ((binaryBarrierRate_mono hd0 hd_hi (by norm_num)).trans
      (binaryBarrierRate_taylor_bounds 2 (u := (394332 / 10000000 : ℝ)) (by norm_num) (by norm_num)).2).trans
      (by unfold barrierRateSum; simp [Finset.sum_range_succ]; norm_num)
  linarith [show fbFixedRate ≤ fbRate / 2 from min_le_left _ _, hfb]

/-- Key Tier 3 rational and Nashida `r8` comparisons. -/
theorem tier3_cramer_nashida_comparisons :
    cPrimeTier3Rational < cramerPowerSavingCeiling ∧ cramerPowerSavingCeiling < (501 / 10000 : ℝ) ∧
    cramerPowerSavingCeiling < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1 ∧
    14260 * cPrimeNashida < cPrimeTier3Rational ∧ 14273 * cPrimeNashida < cramerPowerSavingCeiling := by
  have hc := cramerPowerSavingCeiling_rational_bounds; have hl2 := log_two_artanh_bounds
  have hl2_pos : 0 < Real.log 2 := by linarith [hl2.1]
  have hfb := fbFixedRate_le_sharp
  have h14260 : 14260 * cPrimeNashida < cPrimeTier3Rational := by
    unfold cPrimeNashida cPrimeTier3Rational
    rw [mul_div_assoc', div_lt_div_iff₀ (mul_pos (by norm_num) hl2_pos) (by norm_num)]
    nlinarith [hfb, hl2.1]
  have h14273 : 14273 * cPrimeNashida < cramerPowerSavingCeiling :=
    lt_of_lt_of_le (by
      unfold cPrimeNashida
      rw [mul_div_assoc', div_lt_div_iff₀ (mul_pos (by norm_num) hl2_pos) (by norm_num)]
      nlinarith [hfb, hl2.1]) hc.1
  exact ⟨by unfold cPrimeTier3Rational; linarith [hc.1], by linarith [hc.2],
    by linarith [hc.2], by norm_num, h14260, h14273⟩

/-- Complete Flagship 1 exponent ladder. -/
theorem flagship1_full_exponent_ladder :
    cPrimeNashida < cPrimeTier1Concrete ∧ cPrimeTier1Concrete < cPrimeTier2Concrete ∧
    cPrimeTier2Concrete < cPrimeTier2Supremum ∧ cPrimeTier2Supremum < cPrimeTier3Rational ∧
    cPrimeTier3Rational < cramerPowerSavingCeiling ∧ cramerPowerSavingCeiling < (1 / 10 : ℝ) ∧
    (1 / 10 : ℝ) < 1 := by
  have ht1 := nashida_tier1_exponent_comparisons
  obtain ⟨_, _, _, _, _, hcl, hls, hs51, _⟩ := nashida_tier2_exponent_comparisons
  have ht3 := tier3_cramer_nashida_comparisons
  have h12 : cPrimeTier1Concrete < cPrimeTier2Concrete := by
    unfold cPrimeTier1Concrete cPrimeTier2Concrete
    exact mul_lt_mul_of_pos_right (by norm_num) (div_pos cBSharpConcrete_pos (Real.log_pos (by norm_num)))
  exact ⟨by linarith [cPrimeNashida_pos, ht1.2.2], h12, hcl.trans hls,
    by unfold cPrimeTier3Rational; linarith [hs51],
    ht3.1, ht3.2.2.1, ht3.2.2.2.1⟩

/-! ## 3. Parametric Arbitrary-`A` & Widened-Top-Transfer Tier 3 Master Stitch Engine -/

/-- Widened top-transfer hypothesis matched verbatim to `PT #335`. -/
abbrev WidenedTopTransferHyp (c : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ X_w C_w C_mw : ℝ, 2 ≤ X_w ∧ 0 < C_w ∧ 0 < C_mw ∧
    ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, X_w ≤ (X : ℝ) →
      ∃ ys : Finset ℝ, ys.card ≤ 6 ∧ (∀ y ∈ ys, (X : ℝ) ^ (4 / 5 : ℝ) ≤ y ∧ y ≤ (X : ℝ)) ∧
        oddSyracuseBadRatioC c N0 (X : ℝ) ≤ 2 * (X : ℝ) ^ (-(1 / 10 : ℝ)) +
          C_w * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + C_mw * ∑ y ∈ ys, pWinC c N0 y

/-- Arbitrary-`A` smoothed window recursion hypothesis matched to `PT #337`. -/
abbrev ArbitraryARecursionHyp (c : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ K1 X_s C_dom : ℝ, 0 < K1 ∧ 4 ≤ X_s ∧ 0 < C_dom ∧
    ∀ N0 : ℕ, 1 ≤ N0 → ∀ v : ℝ, 0 < v → X_s ≤ Real.exp v → (N0 : ℝ) ≤ Real.exp v →
      ∀ y : ℝ, (Real.exp v) ^ α_stab ≤ y →
        (∀ B : ℝ, (∀ ℓ : ℕ, Nat.log 2 ⌊Real.exp v⌋₊ ≤ ℓ →
            ℓ ≤ Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊ + 8 → eC c N0 (ℓ + 1) ≤ B) →
          pWinC c N0 y ≤ C_dom * B + K1 * v ^ (-(A : ℝ)))

/-- Convenience adapter: a `PT #332a`-style `∃ x1 ∈ [exp v, (exp v)^α_stab]` dyadic-block hypothesis
implies `ArbitraryARecursionHyp c`, since `α_stab ^ 3 = (51 / 50) ^ 3 < 2`. -/
theorem arbitraryARecursionHyp_of_dyadicBlock {c : ℕ}
    (h : ∀ A : ℕ, 1 ≤ A → ∃ K1 X_s C_dom : ℝ, 0 < K1 ∧ 4 ≤ X_s ∧ 0 < C_dom ∧
      ∀ N0 : ℕ, 1 ≤ N0 → ∀ v : ℝ, 0 < v → X_s ≤ Real.exp v → (N0 : ℝ) ≤ Real.exp v →
        ∀ y : ℝ, (Real.exp v) ^ α_stab ≤ y →
          ∃ x1 : ℝ, Real.exp v ≤ x1 ∧ x1 < (Real.exp v) ^ α_stab ∧
            ∀ B : ℝ, (∀ ℓ ∈ Finset.Icc (Nat.log 2 ⌈x1 ^ α_stab⌉₊)
                (Nat.log 2 ⌈(x1 ^ α_stab) ^ α_stab⌉₊), eC c N0 (ℓ + 1) ≤ B) →
              pWinC c N0 y ≤ C_dom * B + K1 * v ^ (-(A : ℝ))) :
    ArbitraryARecursionHyp c := fun A hA => by
  obtain ⟨K1, X_s, C_dom, hK1, hXs, hCd, hbd⟩ := h A hA
  refine ⟨K1, X_s, C_dom, hK1, hXs, hCd, fun N0 hN0 v hv hXs_v hN0_v y hy B hB => ?_⟩
  obtain ⟨x1, hx1_lo, hx1_hi, hx1_B⟩ := hbd N0 hN0 v hv hXs_v hN0_v y hy
  have hev1 : 1 ≤ Real.exp v := Real.one_le_exp hv.le
  refine hx1_B B fun ℓ hℓ => hB ℓ ?_ ?_
  · have h1 : Real.exp v ≤ x1 ^ α_stab := hx1_lo.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le (hev1.trans hx1_lo) (by norm_num [α_stab] : (1 : ℝ) ≤ α_stab))
    exact (Nat.log_mono_right ((Nat.floor_le_ceil _).trans (Nat.ceil_mono h1))).trans (Finset.mem_Icc.mp hℓ).1
  · have h1 : (x1 ^ α_stab) ^ α_stab ≤ (Real.exp v) ^ (2 : ℝ) := by
      have hp1 : (x1 ^ α_stab) ^ α_stab = x1 ^ (α_stab * α_stab) := by rw [← Real.rpow_mul (by linarith)]
      have hp2 : x1 ^ (α_stab * α_stab) ≤ ((Real.exp v) ^ α_stab) ^ (α_stab * α_stab) :=
        Real.rpow_le_rpow (by linarith) hx1_hi.le (by norm_num [α_stab])
      rw [← Real.rpow_mul (Real.exp_pos v).le] at hp2
      exact (hp1 ▸ hp2).trans (Real.rpow_le_rpow_of_exponent_le hev1 (by norm_num [α_stab]))
    exact (Finset.mem_Icc.mp hℓ).2.trans ((Nat.log_mono_right (Nat.ceil_mono h1)).trans (Nat.le_add_right _ 8))

private lemma log_ceil_exp_sq_le {v : ℝ} (hv0 : 0 < v) :
    (Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊ : ℝ) ≤ 2 / Real.log 2 * v + 1 := by
  have hev : 0 < (Real.exp v) ^ (2 : ℝ) := Real.rpow_pos_of_pos (Real.exp_pos v) 2
  have hge1 : 1 ≤ (Real.exp v) ^ (2 : ℝ) := Real.one_le_rpow (Real.one_le_exp hv0.le) (by norm_num)
  have h1a : (2 : ℝ) ^ Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊ ≤ (⌈(Real.exp v) ^ (2 : ℝ)⌉₊ : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ceil_pos.mpr hev).ne'
  have h1 : (2 : ℝ) ^ Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊ ≤ 2 * (Real.exp v) ^ (2 : ℝ) :=
    h1a.trans (by linarith [Nat.ceil_lt_add_one hev.le])
  have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊) h1
  rw [Real.log_pow, Real.log_mul (by norm_num) hev.ne', Real.log_rpow (Real.exp_pos v), Real.log_exp] at h2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, show 2 * v / Real.log 2 + 1 = (2 * v + Real.log 2) / Real.log 2 by field_simp [hl2.ne'],
    le_div_iff₀ hl2]; linarith

/-- Opaque-parameter small-`Y` bound (`Y < (exp v)^2`) keeping elaborator heat minimal. -/
private lemma small_uniform_sq_c {c : ℕ} (hc : c % 2 = 1) {C rate v E1 : ℝ} (hC : 0 < C)
    {L0 N0 Y : ℕ} (hB : FixedBarrierLinearC c C rate L0) (hN0 : 1 ≤ N0) (hL0 : L0 ≤ Nat.log 2 N0)
    (hY2 : 2 ≤ Y) (hYlt : (Y : ℝ) < (Real.exp v) ^ (2 : ℝ))
    (hbal1 : v * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) = E1)
    (hbal2 : Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) ≤ E1) :
    oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ (2 * C * (2 / Real.log 2 + 1)) * E1 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set t := Nat.log 2 Y + 1
  have hYt : Y < 2 ^ t := Nat.lt_pow_succ_log_self (by norm_num) Y
  have htY : (2 : ℝ) ^ t ≤ 2 * (Y : ℝ) := by
    exact_mod_cast (show 2 ^ t ≤ 2 * Y by rw [show t = Nat.log 2 Y + 1 from rfl, pow_succ]; have := Nat.pow_log_le_self 2 (by omega : Y ≠ 0); omega)
  have htv : (t : ℝ) ≤ 2 / Real.log 2 * v + 1 := by
    have h1 : (2 : ℝ) ^ Nat.log 2 Y ≤ (Y : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : Y ≠ 0)
    have h2 : (Nat.log 2 Y : ℝ) * Real.log 2 ≤ Real.log (Y : ℝ) := by rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
    have h3 : Real.log (Y : ℝ) < 2 * v := by
      have := Real.log_lt_log hYpos hYlt; rwa [Real.log_rpow (Real.exp_pos v), Real.log_exp] at this
    have h4 : (Nat.log 2 Y : ℝ) ≤ 2 / Real.log 2 * v := by rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; linarith
    have htcast : (t : ℝ) = (Nat.log 2 Y : ℝ) + 1 := by dsimp only [t]; push_cast; rfl
    linarith
  have he := e_fixed_linear_c hC hB N0 hN0 hL0 t; unfold eC at he; rw [div_le_iff₀ (by positivity)] at he
  have hcount : (oddSyracuseBadCountC c N0 Y : ℝ) ≤ (EC c N0 (2 ^ t) : ℝ) := by
    exact_mod_cast (oddSyracuseBadCountC_le_EC hc).trans (EC_mono c N0 (by omega))
  have hs : oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ 2 * C * (2 / Real.log 2 * v + 1) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := by
    unfold oddSyracuseBadRatioC; rw [Nat.floor_natCast, div_le_iff₀ hYpos]
    calc (oddSyracuseBadCountC c N0 Y : ℝ)
        ≤ (C * (t : ℝ) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))) * (2 : ℝ) ^ t := hcount.trans he
      _ ≤ (C * (t : ℝ) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))) * (2 * (Y : ℝ)) := by gcongr
      _ ≤ (C * (2 / Real.log 2 * v + 1) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))) * (2 * (Y : ℝ)) := by gcongr
      _ = _ := by ring
  have h1 : (2 / Real.log 2 * v + 1) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) ≤ (2 / Real.log 2 + 1) * E1 := by
    rw [add_mul, mul_assoc, hbal1, one_mul]; nlinarith [hbal2]
  nlinarith [hC, h1, hs]

/-- Opaque-parameter large-`Y` bound (`(exp v)^2 ≤ Y`) for Tier 3 Master Stitch. -/
private lemma large_uniform_tier3_c {c A L0 N0 Y : ℕ}
    {C rate c' X_w C_w C_mw K1 X_s C_dom v E1 : ℝ}
    (hC : 0 < C) (hCw : 0 < C_w) (hCmw : 0 < C_mw) (hK1 : 0 < K1) (hCd : 0 < C_dom) (hv0 : 0 < v)
    (hB : FixedBarrierLinearC c C rate L0) (hN0 : 1 ≤ N0) (hL0 : L0 ≤ Nat.log 2 N0)
    (hc'_lt : c' < (1 / 10 : ℝ)) (hN0v : (N0 : ℝ) ≤ Real.exp v)
    (hXw : X_w ≤ Real.exp v) (_hXs : X_s ≤ Real.exp v) (hYge : (Real.exp v) ^ (2 : ℝ) ≤ (Y : ℝ))
    (hbal1 : v * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) = E1)
    (hbal2 : Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) ≤ E1)
    (hbal3 : v ^ (-(A : ℝ)) = E1)
    (htop : ∀ X : ℕ, X_w ≤ (X : ℝ) → ∃ ys : Finset ℝ, ys.card ≤ 6 ∧
      (∀ y ∈ ys, (X : ℝ) ^ (4 / 5 : ℝ) ≤ y ∧ y ≤ (X : ℝ)) ∧
      oddSyracuseBadRatioC c N0 (X : ℝ) ≤ 2 * (X : ℝ) ^ (-(1 / 10 : ℝ)) +
        C_w * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + C_mw * ∑ y ∈ ys, pWinC c N0 y)
    (hrec : ∀ y : ℝ, (Real.exp v) ^ α_stab ≤ y →
      ∀ B : ℝ, (∀ ℓ : ℕ, Nat.log 2 ⌊Real.exp v⌋₊ ≤ ℓ →
        ℓ ≤ Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊ + 8 → eC c N0 (ℓ + 1) ≤ B) →
      pWinC c N0 y ≤ C_dom * B + K1 * v ^ (-(A : ℝ))) :
    oddSyracuseBadRatioC c N0 (Y : ℝ) ≤
      (C_w + 6 * C_mw * (C_dom * C * (2 / Real.log 2 + 10) + K1)) * E1 + 2 * (N0 : ℝ) ^ (-c') := by
  have hN0pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (by omega : 0 < N0)
  have hev1 : 1 ≤ Real.exp v := Real.one_le_exp hv0.le
  have hY_ge_ev : Real.exp v ≤ (Y : ℝ) := by
    have h1 : Real.exp v ≤ (Real.exp v) ^ (2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hev1 (by norm_num : (1 : ℝ) ≤ 2)
    exact h1.trans hYge
  obtain ⟨ys, hys_card, hys_mem, htop_Y⟩ := htop Y (hXw.trans hY_ge_ev)
  have htail_1 : (Y : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (N0 : ℝ) ^ (-c') :=
    (Real.rpow_le_rpow_of_nonpos hN0pos (hN0v.trans hY_ge_ev) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) (by linarith))
  have htail_2 : (Real.log (Y : ℝ)) ^ (-(A : ℝ)) ≤ E1 :=
    (Real.rpow_le_rpow_of_nonpos hv0 (by rw [← Real.log_exp v]; exact Real.log_le_log (Real.exp_pos v) hY_ge_ev) (by linarith)).trans hbal3.le
  set Bval : ℝ := C * (2 / Real.log 2 * v + 10) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))
  have hBval_le : Bval ≤ C * (2 / Real.log 2 + 10) * E1 := by
    have h1 : (2 / Real.log 2 * v + 10) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) ≤ (2 / Real.log 2 + 10) * E1 := by
      rw [add_mul, mul_assoc, hbal1]; nlinarith [hbal2]
    dsimp only [Bval]; rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hC.le
  have hpwin_each : ∀ y ∈ ys, pWinC c N0 y ≤ (C_dom * C * (2 / Real.log 2 + 10) + K1) * E1 := fun y hy => by
    have hy_ge : (Real.exp v) ^ α_stab ≤ y := by
      have h1 : (Real.exp v) ^ α_stab ≤ ((Real.exp v) ^ (2 : ℝ)) ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_mul (Real.exp_pos v).le]; exact Real.rpow_le_rpow_of_exponent_le hev1 (by norm_num [α_stab])
      exact h1.trans ((Real.rpow_le_rpow (by positivity) hYge (by norm_num)).trans (hys_mem y hy).1)
    have hrb := hrec y hy_ge Bval fun ℓ _ hℓ_hi => by
      have hℓr : (ℓ : ℝ) ≤ (Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊ : ℝ) + 8 := by exact_mod_cast hℓ_hi
      have hℓ1 : (ℓ : ℝ) + 1 ≤ 2 / Real.log 2 * v + 10 := by linarith [log_ceil_exp_sq_le hv0]
      have hD : 0 ≤ C * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := by positivity
      exact (e_fixed_linear_c hC hB N0 hN0 hL0 (ℓ + 1)).trans (by push_cast; dsimp only [Bval]; nlinarith)
    calc pWinC c N0 y ≤ C_dom * Bval + K1 * v ^ (-(A : ℝ)) := hrb
      _ ≤ C_dom * (C * (2 / Real.log 2 + 10) * E1) + K1 * E1 := by
          rw [hbal3]; exact add_le_add (mul_le_mul_of_nonneg_left hBval_le hCd.le) le_rfl
      _ = _ := by ring
  have hsum_bd : ∑ y ∈ ys, pWinC c N0 y ≤ 6 * ((C_dom * C * (2 / Real.log 2 + 10) + K1) * E1) :=
    (Finset.sum_le_card_nsmul ys _ _ hpwin_each).trans (by
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hys_card) (by
        have hE : 0 ≤ E1 := by rw [← hbal3]; exact Real.rpow_nonneg hv0.le _
        have : 0 ≤ C_dom * C * (2 / Real.log 2 + 10) + K1 := by
          have : 0 < Real.log 2 := Real.log_pos (by norm_num)
          positivity
        exact mul_nonneg this hE))
  linarith [htop_Y, htail_1, mul_le_mul_of_nonneg_left htail_2 hCw.le, mul_le_mul_of_nonneg_left hsum_bd hCmw.le]

/-- **Tier 3 Master Stitch Theorem (`PT #336`, odd-`c` shortcut form):**
combines `PT #327` (`fixedBarrier_failure_count_cramer_eps_odd_c`), `WidenedTopTransferHyp c`, and
`ArbitraryARecursionHyp c` into a uniform-in-`(N0, X)` power-saving bound at exponent
`cramerPowerSavingCeiling - eps` for every `eps > 0`. Zero unproved axioms. -/
theorem odd_c_shortcut_tier3_of_widened_top_and_arbitrary_A
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hTop : WidenedTopTransferHyp c) (hRec : ArbitraryARecursionHyp c) :
    ∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-(cramerPowerSavingCeiling - eps)) * (X : ℝ) := fun eps heps0 => by
  by_cases hbig : cramerPowerSavingCeiling ≤ eps
  · refine ⟨1, one_pos, fun N0 hN0 X _ => ?_⟩
    have hcard : (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp : (Finset.Icc 1 X).card ≤ X)
    nlinarith [Real.one_le_rpow (by exact_mod_cast hN0 : (1 : ℝ) ≤ N0) (by linarith : 0 ≤ -(cramerPowerSavingCeiling - eps)),
      Nat.cast_nonneg (α := ℝ) X]
  · push Not at hbig
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2_lt1 : Real.log 2 < 1 := by linarith [log_two_artanh_bounds.2]
    set cTarget : ℝ := cramerPowerSavingCeiling - eps
    set epsB : ℝ := Real.log 2 * (eps / 2)
    have hepsB_pos : 0 < epsB := by positivity
    have hepsB_lt : epsB < cramerFixedBarrierCeiling := by
      have heq : cramerFixedBarrierCeiling = Real.log 2 * cramerPowerSavingCeiling := by
        unfold cramerPowerSavingCeiling; field_simp [hl2.ne']
      rw [heq]; dsimp only [epsB]; nlinarith [hl2, hbig, heps0]
    set rate : ℝ := cramerFixedBarrierCeiling - epsB
    have hrate_pos : 0 < rate := sub_pos.mpr hepsB_lt
    set A : ℕ := max 1 ⌈2 * cramerPowerSavingCeiling / eps⌉₊
    have hA1 : 1 ≤ A := le_max_left _ _
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    set w : ℝ := (A : ℝ) / ((A : ℝ) + 1)
    have hw_pos : 0 < w := div_pos hA_pos (by linarith)
    have h1mw : 1 - w = 1 / ((A : ℝ) + 1) := by dsimp only [w]; field_simp [show (A : ℝ) + 1 ≠ 0 by linarith]; ring
    have h1mw_pos : 0 < 1 - w := by rw [h1mw]; positivity
    set c' : ℝ := w * (rate / Real.log 2)
    have hc'_pos : 0 < c' := mul_pos hw_pos (div_pos hrate_pos hl2)
    have hc'_ge : cTarget ≤ c' := by
      have hrate_div : rate / Real.log 2 = cramerPowerSavingCeiling - eps / 2 := by
        dsimp only [rate, epsB]; unfold cramerPowerSavingCeiling; field_simp [hl2.ne']
      have hA_ge : 2 * cramerPowerSavingCeiling / eps ≤ (A : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hr_le : rate / Real.log 2 ≤ cramerPowerSavingCeiling := by linarith [hrate_div, heps0]
      have hloss : (1 / ((A : ℝ) + 1)) * (rate / Real.log 2) ≤ eps / 2 :=
        (mul_le_mul (one_div_le_one_div_of_le hA_pos (by linarith)) hr_le
          (div_pos hrate_pos hl2).le (by positivity)).trans
          (by rw [one_div_mul_eq_div, div_le_iff₀ hA_pos]; rw [div_le_iff₀ heps0] at hA_ge; linarith)
      have heq_c' : c' = rate / Real.log 2 - (1 / ((A : ℝ) + 1)) * (rate / Real.log 2) := by
        dsimp only [c']; rw [← h1mw]; ring
      linarith
    have hc'_lt_tenth : c' < (1 / 10 : ℝ) :=
      (by
        have hw_lt1 : w < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hr_lt : rate / Real.log 2 < cramerPowerSavingCeiling := div_lt_div_of_pos_right (by dsimp only [rate]; linarith) hl2
        dsimp only [c']; nlinarith [div_pos hrate_pos hl2] : c' < cramerPowerSavingCeiling).trans
        tier3_cramer_nashida_comparisons.2.2.1
    obtain ⟨C, hC, L0, hB⟩ := fixedBarrier_failure_count_cramer_eps_odd_c hc_odd hc3 hepsB_pos hepsB_lt
    obtain ⟨X_w, C_w, C_mw, _hXw2, hCw_pos, hCmw_pos, htop_bd⟩ := hTop A hA1
    obtain ⟨K1, X_s, C_dom, hK1_pos, _hXs4, hCdom_pos, hrec_bd⟩ := hRec A hA1
    set Mth : ℝ := max (max X_s X_w) 4
    set Lstar : ℕ := max L0 (max ⌈4 / ((1 - w) ^ 2 * rate ^ 2)⌉₊ (logStartupGuard Mth (2 * (1 - w) * rate))) + 1
    set Ksmall_lin : ℝ := 2 * C * (2 / Real.log 2 + 1)
    set Klarge_lin : ℝ := C_w + 6 * C_mw * (C_dom * C * (2 / Real.log 2 + 10) + K1)
    set Ks : ℝ := max (max Ksmall_lin Klarge_lin + 2) (((2 : ℝ) ^ Lstar) ^ c') * Real.exp (w * rate)
    have hKs_pos : 0 < Ks := mul_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) c') (le_max_right _ _)) (Real.exp_pos _)
    refine ⟨2 * Ks, by linarith, fun N0 hN0 X hX => ?_⟩
    have hN0pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (by omega : 0 < N0)
    have hXs_v_top : ∀ L : ℕ, logStartupGuard Mth (2 * (1 - w) * rate) ≤ L →
        Mth ≤ Real.exp (Real.exp ((1 - w) * rate * (L : ℝ))) := fun L hLlog =>
      (show Mth ≤ Real.exp ((1 - w) * rate * (L : ℝ)) by
        simpa [show 2 * (1 - w) * rate * (L : ℝ) / 2 = (1 - w) * rate * (L : ℝ) by ring]
          using exp_half_rate_ge_of_logStartupGuard (by positivity : 0 < 2 * (1 - w) * rate) hLlog).trans
        (by linarith [Real.add_one_le_exp (Real.exp ((1 - w) * rate * (L : ℝ)))])
    have hO : ∀ Y : ℕ, (oddSyracuseBadCountC c N0 Y : ℝ) ≤ (Ks * (N0 : ℝ) ^ (-c')) * (Y : ℝ) := fun Y => by
      rcases Nat.lt_or_ge Y 2 with hYlt | hY2
      · rw [oddSyracuseBadCountC_small c N0 Y hN0 (by omega)]; simp; positivity
      · have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
        rw [show (oddSyracuseBadCountC c N0 Y : ℝ) ≤ (Ks * (N0 : ℝ) ^ (-c')) * (Y : ℝ) ↔
          oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ Ks * (N0 : ℝ) ^ (-c') by
            unfold oddSyracuseBadRatioC; rw [Nat.floor_natCast, div_le_iff₀ hYpos]]
        by_cases hsmall : Nat.log 2 N0 < Lstar
        · have hN0le : (N0 : ℝ) ≤ (2 : ℝ) ^ Lstar := by
            exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) N0).le.trans (Nat.pow_le_pow_right (by norm_num) hsmall)
          have hpow := Real.rpow_le_rpow hN0pos.le hN0le hc'_pos.le
          have hcancel : (N0 : ℝ) ^ c' * (N0 : ℝ) ^ (-c') = 1 := by rw [← Real.rpow_add hN0pos]; simp
          have he1 : 1 ≤ Real.exp (w * rate) := Real.one_le_exp (by positivity)
          have hp := Real.rpow_pos_of_pos hN0pos (-c')
          exact (oddSyracuseBadRatioC_le_one c N0 (by exact_mod_cast (by omega : 1 ≤ Y))).trans
            ((by nlinarith : (1 : ℝ) ≤ ((2 : ℝ) ^ Lstar) ^ c' * (N0 : ℝ) ^ (-c')).trans
              (mul_le_mul_of_nonneg_right (by
                dsimp only [Ks]; nlinarith [le_max_right (max Ksmall_lin Klarge_lin + 2) (((2 : ℝ) ^ Lstar) ^ c'),
                  Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Lstar) c']) hp.le))
        · push Not at hsmall
          have hL0 : L0 ≤ Nat.log 2 N0 := le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) hsmall
          have hL1 : (1 : ℝ) ≤ (Nat.log 2 N0 : ℝ) := by exact_mod_cast (Nat.succ_pos _).trans_le hsmall
          have hLc : 4 / ((1 - w) ^ 2 * rate ^ 2) ≤ (Nat.log 2 N0 : ℝ) := (Nat.le_ceil _).trans (by
            exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_succ _)).trans hsmall)
          have hLlog : logStartupGuard Mth (2 * (1 - w) * rate) ≤ Nat.log 2 N0 :=
            (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_succ _)).trans hsmall
          have hevM := hXs_v_top (Nat.log 2 N0) hLlog
          let v : ℝ := Real.exp ((1 - w) * rate * (Nat.log 2 N0 : ℝ))
          let E1 : ℝ := Real.exp (-(w * rate * (Nat.log 2 N0 : ℝ)))
          have hv0 : 0 < v := Real.exp_pos _; have hE1_pos : 0 < E1 := Real.exp_pos _
          have hN0v : (N0 : ℝ) ≤ Real.exp v := by
            have hN0lt : (N0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 N0 + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N0
            have hq : ((1 - w) * rate * (Nat.log 2 N0 : ℝ)) ^ 2 / 2 ≤ v := by
              simpa [v] using Real.pow_div_factorial_le_exp (x := (1 - w) * rate * (Nat.log 2 N0 : ℝ)) (by positivity) 2
            have h1 : 4 ≤ (1 - w) ^ 2 * rate ^ 2 * (Nat.log 2 N0 : ℝ) := by rw [div_le_iff₀ (by positivity)] at hLc; linarith
            rw [show (2 : ℝ) ^ (Nat.log 2 N0 + 1) = Real.exp (((Nat.log 2 N0 : ℝ) + 1) * Real.log 2) by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf] at hN0lt
            exact hN0lt.le.trans (Real.exp_le_exp.mpr ((by nlinarith : ((Nat.log 2 N0 : ℝ) + 1) * Real.log 2 ≤ ((1 - w) * rate * (Nat.log 2 N0 : ℝ)) ^ 2 / 2).trans hq))
          have hbal1 : v * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) = E1 := by
            show Real.exp _ * Real.exp _ = Real.exp _; rw [← Real.exp_add]; congr 1; ring
          have hbal2 : Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) ≤ E1 :=
            Real.exp_le_exp.mpr (by nlinarith [mul_pos (mul_pos h1mw_pos hrate_pos) (show (0 : ℝ) < (Nat.log 2 N0 : ℝ) by linarith)])
          have hbal3 : v ^ (-(A : ℝ)) = E1 := by
            show (Real.exp _) ^ (-(A : ℝ)) = Real.exp _; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1
            rw [h1mw]; dsimp only [w]; field_simp [show (A : ℝ) + 1 ≠ 0 by linarith]
          have hE1_to_N0 : E1 ≤ Real.exp (w * rate) * (N0 : ℝ) ^ (-c') := by
            have hlogN0 : Real.log (N0 : ℝ) < ((Nat.log 2 N0 : ℝ) + 1) * Real.log 2 := by
              have hlt := Real.log_lt_log hN0pos (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N0 : (N0 : ℝ) < 2 ^ (Nat.log 2 N0 + 1))
              rw [Real.log_pow] at hlt; push_cast at hlt; linarith
            rw [Real.rpow_def_of_pos hN0pos, ← Real.exp_add]; apply Real.exp_le_exp.mpr
            have hm := mul_le_mul_of_nonneg_right hlogN0.le hc'_pos.le
            have heq : ((Nat.log 2 N0 : ℝ) + 1) * Real.log 2 * c' = w * rate * ((Nat.log 2 N0 : ℝ) + 1) := by dsimp only [c']; field_simp [hl2.ne']
            linarith
          have hratio_bd : oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ max Ksmall_lin Klarge_lin * E1 + 2 * (N0 : ℝ) ^ (-c') := by
            by_cases hYlt' : (Y : ℝ) < (Real.exp v) ^ (2 : ℝ)
            · have hs := small_uniform_sq_c hc_odd hC hB hN0 hL0 hY2 hYlt' hbal1 hbal2
              have hnn : (0 : ℝ) ≤ 2 * (N0 : ℝ) ^ (-c') := by positivity
              calc oddSyracuseBadRatioC c N0 (Y : ℝ)
                  ≤ Ksmall_lin * E1 := hs
                _ = Ksmall_lin * E1 + 0 := (add_zero _).symm
                _ ≤ max Ksmall_lin Klarge_lin * E1 + 2 * (N0 : ℝ) ^ (-c') :=
                    add_le_add (mul_le_mul_of_nonneg_right (le_max_left Ksmall_lin Klarge_lin) hE1_pos.le) hnn
            · push Not at hYlt'
              have hl := large_uniform_tier3_c hC hCw_pos hCmw_pos hK1_pos hCdom_pos hv0 hB hN0 hL0 hc'_lt_tenth hN0v
                ((le_trans (le_max_right X_s X_w) (le_max_left _ _)).trans hevM)
                ((le_trans (le_max_left X_s X_w) (le_max_left _ _)).trans hevM)
                hYlt' hbal1 hbal2 hbal3 (htop_bd N0 hN0) (hrec_bd N0 hN0 v hv0
                  ((le_trans (le_max_left X_s X_w) (le_max_left _ _)).trans hevM) hN0v)
              exact hl.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right Ksmall_lin Klarge_lin) hE1_pos.le) le_rfl)
          have hKs_ge : max Ksmall_lin Klarge_lin * Real.exp (w * rate) + 2 ≤ Ks := by
            have h1 := Real.one_le_exp (mul_nonneg hw_pos.le hrate_pos.le)
            have h5 : max Ksmall_lin Klarge_lin * Real.exp (w * rate) + 2 ≤
                (max Ksmall_lin Klarge_lin + 2) * Real.exp (w * rate) := by
              rw [add_mul]; exact add_le_add le_rfl (by linarith)
            exact h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
          have hmax_nn : 0 ≤ max Ksmall_lin Klarge_lin := le_trans (by positivity : (0 : ℝ) ≤ Ksmall_lin) (le_max_left _ _)
          calc oddSyracuseBadRatioC c N0 (Y : ℝ)
              ≤ max Ksmall_lin Klarge_lin * E1 + 2 * (N0 : ℝ) ^ (-c') := hratio_bd
            _ ≤ max Ksmall_lin Klarge_lin * (Real.exp (w * rate) * (N0 : ℝ) ^ (-c')) + 2 * (N0 : ℝ) ^ (-c') :=
                add_le_add (mul_le_mul_of_nonneg_left hE1_to_N0 hmax_nn) le_rfl
            _ = (max Ksmall_lin Klarge_lin * Real.exp (w * rate) + 2) * (N0 : ℝ) ^ (-c') := by ring
            _ ≤ Ks * (N0 : ℝ) ^ (-c') := mul_le_mul_of_nonneg_right hKs_ge (Real.rpow_nonneg hN0pos.le _)
    have hAC := even_to_odd_Icc_shortcut_bound hc_odd N0 (by positivity) hO X
    have hmono : (N0 : ℝ) ^ (-c') ≤ (N0 : ℝ) ^ (-cTarget) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) (by linarith)
    change (AC c N0 X : ℝ) ≤ 2 * Ks * (N0 : ℝ) ^ (-cTarget) * (X : ℝ)
    calc (AC c N0 X : ℝ) ≤ 2 * (Ks * (N0 : ℝ) ^ (-c')) * (X : ℝ) := hAC
      _ ≤ 2 * (Ks * (N0 : ℝ) ^ (-cTarget)) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hKs_pos.le) (by norm_num)) (Nat.cast_nonneg X)
      _ = 2 * Ks * (N0 : ℝ) ^ (-cTarget) * (X : ℝ) := by ring

/-- Concrete rational `c' = cPrimeTier3Rational = 1 / 20` odd-`c` Tier 3 stitch corollary. -/
theorem odd_c_shortcut_tier3_rational_of_widened_top_and_arbitrary_A
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hTop : WidenedTopTransferHyp c) (hRec : ArbitraryARecursionHyp c) :
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier3Rational) * (X : ℝ) := by
  set eps := (cramerPowerSavingCeiling - cPrimeTier3Rational) / 2
  obtain ⟨K, hK, hbd⟩ := odd_c_shortcut_tier3_of_widened_top_and_arbitrary_A hc_odd hc3 hTop hRec eps
    (by dsimp only [eps]; linarith [tier3_cramer_nashida_comparisons.1])
  refine ⟨K, hK, fun N0 hN0 X hX => (hbd N0 hN0 X hX).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0)
      (by dsimp only [eps]; linarith [tier3_cramer_nashida_comparisons.1])) hK.le) (Nat.cast_nonneg X)

private lemma collatzStep_of_shortcut_tier3 {c' : ℝ}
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

/-- **Tier 3 Master Stitch Theorem (`PT #336`, literal `collatzStep`, `∀ eps > 0`).** -/
theorem collatzStep_tier3_of_widened_top_and_arbitrary_A
    (hTop : WidenedTopTransferHyp 1) (hRec : ArbitraryARecursionHyp 1) :
    ∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-(cramerPowerSavingCeiling - eps)) * (X : ℝ) := fun eps heps =>
  collatzStep_of_shortcut_tier3 (odd_c_shortcut_tier3_of_widened_top_and_arbitrary_A (by decide) (by decide) hTop hRec eps heps)

/-- **Tier 3 Master Stitch Theorem (`PT #336`, literal `collatzStep`, rational `c' = 1 / 20`).** -/
theorem collatzStep_tier3_rational_of_widened_top_and_arbitrary_A
    (hTop : WidenedTopTransferHyp 1) (hRec : ArbitraryARecursionHyp 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier3Rational) * (X : ℝ) :=
  collatzStep_of_shortcut_tier3 (odd_c_shortcut_tier3_rational_of_widened_top_and_arbitrary_A (by decide) (by decide) hTop hRec)

/-! ## 4. Non-Vacuity, Foil Witnesses, & Bundled Principal Declaration (`PT #336`) -/

/-- **Principal Declaration (`PT #336`, Pure-Kernel Rational Bounds & Tier 3 Stitch Engine):**
bundles `2e-10` / `5e-10` enclosures of `Real.log 2` and `Real.log 3`, `8e-9` enclosure of
`cramerPowerSavingCeiling`, full Flagship 1 exponent ladder, `14260 * cPrimeNashida < 1 / 20`,
`14273 * cPrimeNashida < cramerPowerSavingCeiling`, parametric arbitrary-`A` + widened-top-transfer
Tier 3 stitch theorems (zero unproved axioms), literal `collatzStep` identity, multi-foil witnesses,
and `collatz_conjecture_closed = false`. -/
theorem odd_c_tier3_cramer_rational_bounds_base :
    ((6931471804 / 10000000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (6931471806 / 10000000000 : ℝ)) ∧
    ((10986122883 / 10000000000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (10986122888 / 10000000000 : ℝ)) ∧
    ((50044468 / 1000000000 : ℝ) ≤ cramerPowerSavingCeiling ∧ cramerPowerSavingCeiling ≤ (50044476 / 1000000000 : ℝ)) ∧
    (cPrimeTier3Rational < cramerPowerSavingCeiling ∧ cramerPowerSavingCeiling < (501 / 10000 : ℝ) ∧
      cramerPowerSavingCeiling < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1 ∧
      14260 * cPrimeNashida < cPrimeTier3Rational ∧ 14273 * cPrimeNashida < cramerPowerSavingCeiling) ∧
    (cPrimeNashida < cPrimeTier1Concrete ∧ cPrimeTier1Concrete < cPrimeTier2Concrete ∧
      cPrimeTier2Concrete < cPrimeTier2Supremum ∧ cPrimeTier2Supremum < cPrimeTier3Rational ∧
      cPrimeTier3Rational < cramerPowerSavingCeiling ∧ cramerPowerSavingCeiling < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → WidenedTopTransferHyp c → ArbitraryARecursionHyp c →
      ∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
          K * (N0 : ℝ) ^ (-(cramerPowerSavingCeiling - eps)) * (X : ℝ)) ∧
    (WidenedTopTransferHyp 1 → ArbitraryARecursionHyp 1 →
      ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
          K * (N0 : ℝ) ^ (-cPrimeTier3Rational) * (X : ℝ)) ∧
    ((∀ n : ℕ, PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep n = if n % 2 = 0 then n / 2 else 3 * n + 1) ∧
      PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep 1 = 4 ∧
      (collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23 ∧
      (∀ n : ℕ, collatzShortcutC 3 (3 * n) = 3 * collatzShortcutC 1 n) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[7] 13 = 13) ∧
      (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false)) := by
  have hf := pt332_nonvacuity_and_foil_witnesses
  exact ⟨log_two_artanh_bounds, log_three_artanh_bounds, cramerPowerSavingCeiling_rational_bounds,
    tier3_cramer_nashida_comparisons, flagship1_full_exponent_ladder,
    fun hc hc3 hT hR eps heps => odd_c_shortcut_tier3_of_widened_top_and_arbitrary_A hc hc3 hT hR eps heps,
    fun hT hR => collatzStep_tier3_rational_of_widened_top_and_arbitrary_A hT hR,
    ⟨hf.1, hf.2.2.1.1, hf.2.2.1.2.1, hf.2.2.1.2.2.1, hf.2.2.1.2.2.2.1,
      hf.2.2.1.2.2.2.2.1, hf.2.2.1.2.2.2.2.2, ⟨false, rfl⟩⟩⟩

end

end PostTaoBridge.OddCTier3CramerRationalBoundsBase

/- APAF Bioinformatics | OddCTier3CramerRationalBoundsBase.lean | Approved | 2026-12-30 -/
