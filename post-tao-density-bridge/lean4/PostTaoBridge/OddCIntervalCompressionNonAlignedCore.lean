/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCIntervalCompressionNonAlignedBase

/-!
# Odd-`c` Non-Aligned Interval Labelled-Image Compression Core (`PT #342`, File 2/2)

Standalone, `MeasureTheory`-free (in theorem statements), `native_decide`-free, `sorryAx`-free
formalisation coupling `PostTaoBridge.OddCIntervalCompressionNonAlignedBase` into `PT #340`'s
`conditional_superCramer_step_from_tv` and `PT #341`'s super-Cramér interval compression:
1. Unconditional non-aligned interval labelled-image remainder compression for every odd `c`,
   `n s x0 m : ℕ` (`0 < m`), chaining `exactExtremeTVBound`, `smoothConcaveTVBound`, and the
   `4x` quadratic envelope `2 ^ (n + s) / (4 * m)`, plus the aligned zero-remainder corollary.
2. Exact `4.0x` super-Cramér `M / L` threshold reduction:
   `pt341IntervalThreshold n s = 4 * pt342IntervalThreshold n s`, strict contraction for all
   `m > pt342IntervalThreshold n s`, and explicit pure-kernel rational threshold brackets for
   `s = 1, 2, 3, 4` matching `w142b` (`pt342_theoretical_thresholds`).
3. Pure-kernel non-vacuity and sharpness witnesses for `c = 1, 5, 7` (`3 ∤ c`, zero
   `native_decide`): exact `ratio = 1` attainment at `R = 1` (`m = 17`) and `R = L - 1` (`m = 31`),
   plus a non-aligned `4x` threshold separation witness (`n = 2, s = 2, m = 100`) where
   `PT #342`'s `superCramerFactor` is strictly `< 1` while `PT #341`'s is strictly `> 1`.
4. Principal exported bundle `pt342_odd_c_nonaligned_interval_remainder_core`.

## External Attribution
- `hailstone_trio` / `rStation collatz_518`: uniform interval labelled-image compression framing.
- Reuses `OddCIntervalCompressionBase`, `OddCIntervalCompressionCore`,
  `OddCIntervalCompressionCarryBase`, `OddCIntervalCompressionSuperCramerCore`, and
  `OddCIntervalCompressionNonAlignedBase` (zero duplicated definitions).

## Scope & Closure Posture
`collatz_conjecture_closed = false`, `unconditional_c_prime_gt_cramer_achieved = false`.
-/

namespace PostTaoBridge.OddCIntervalCompressionNonAlignedCore

open scoped BigOperators Classical
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCSharpCramerFixedBarrierCore
open PostTaoBridge.OddCTier3CramerRationalBoundsBase
open PostTaoBridge.OddCIntervalCompressionBase
open PostTaoBridge.OddCIntervalCompressionCore
open PostTaoBridge.OddCIntervalCompressionNonAlignedBase

/-! ## 1. Non-Aligned Interval Labelled-Image Remainder Compression -/

/-- **Unconditional Non-Aligned Interval Labelled-Image Compression (`PT #342`)**:
for every odd `c` (`c % 2 = 1`), all `n s x0 m : ℕ` (`0 < m`), the labelled-image count of the
`s`-step barrier-surviving subset of `[x0, x0 + m)` satisfies the exact monotone chain through
`exactExtremeTVBound`, `smoothConcaveTVBound`, and `2 ^ (n + s) / (4 * m)`. -/
theorem nonaligned_interval_labelledImage_compression {c : ℕ} (hc : c % 2 = 1)
    (n s x0 m : ℕ) (hm : 0 < m) :
    let I := Finset.Ico x0 (x0 + m)
    (labelledImageCountOnC c (n + s)
      (I.filter (fun x => (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c n x) s : ℝ))) : ℝ) ≤
      superCramerFactor s (exactExtremeTVBound n s m) * (m : ℝ) ∧
    superCramerFactor s (exactExtremeTVBound n s m) * (m : ℝ) ≤
      superCramerFactor s (smoothConcaveTVBound n s m) * (m : ℝ) ∧
    superCramerFactor s (smoothConcaveTVBound n s m) * (m : ℝ) ≤
      superCramerFactor s ((2 : ℝ) ^ (n + s) / (4 * (m : ℝ))) * (m : ℝ) := by
  intro I
  have hstep := conditional_superCramer_step_from_tv (c := c) (h := n) (s := s) (S := I)
    (delta := exactExtremeTVBound n s m) (exactExtremeTVBound_nonneg n s m)
    (fun _ => tvDistUnif_interval_nextParityBitsC_le_exactExtreme hc n s x0 m hm)
  have hI_card : (I.card : ℝ) = (m : ℝ) := by simp [I]
  rw [hI_card] at hstep
  have hcard : (labelledImageCountOnC c (n + s)
      (I.filter (fun x => (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c n x) s : ℝ))) : ℝ) ≤
      ((I.filter (fun x => (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c n x) s : ℝ))).card : ℝ) := by
    exact_mod_cast labelledImageCountOnC_le_card c (n + s) _
  have hmono1 : superCramerFactor s (exactExtremeTVBound n s m) ≤
      superCramerFactor s (smoothConcaveTVBound n s m) := by
    unfold superCramerFactor; linarith [exactExtremeTVBound_le_smoothConcave n s m]
  have hmono2 : superCramerFactor s (smoothConcaveTVBound n s m) ≤
      superCramerFactor s ((2 : ℝ) ^ (n + s) / (4 * (m : ℝ))) := by
    unfold superCramerFactor; linarith [smoothConcaveTVBound_le_quarter_L_div_m n s m]
  exact ⟨hcard.trans hstep,
    mul_le_mul_of_nonneg_right hmono1 (by positivity),
    mul_le_mul_of_nonneg_right hmono2 (by positivity)⟩

/-- **Aligned Zero-Remainder Corollary**: whenever `2 ^ (n + s) ∣ m` (`0 < m`), the interval TV
distance and exact extreme-point bound both vanish identically, recovering pure
`2 ^ (-(cramerPowerSavingCeiling * s))` compression on `[x0, x0 + m)`. -/
theorem aligned_interval_zero_remainder_compression {c : ℕ} (hc : c % 2 = 1)
    (n s x0 m : ℕ) (hm : 0 < m) (hdvd : 2 ^ (n + s) ∣ m) :
    let I := Finset.Ico x0 (x0 + m)
    exactExtremeTVBound n s m = 0 ∧
    tvDistUnif (empiricalLaw I (nextParityBitsC c n s)) = 0 ∧
    (labelledImageCountOnC c (n + s)
      (I.filter (fun x => (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c n x) s : ℝ))) : ℝ) ≤
      (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) * (m : ℝ) := by
  intro I
  have hext0 : exactExtremeTVBound n s m = 0 := exactExtremeTVBound_of_dvd n s m hdvd
  have htv_le : tvDistUnif (empiricalLaw I (nextParityBitsC c n s)) ≤ 0 :=
    (tvDistUnif_interval_nextParityBitsC_le_exactExtreme hc n s x0 m hm).trans_eq hext0
  have htv_nn : 0 ≤ tvDistUnif (empiricalLaw I (nextParityBitsC c n s)) := by
    unfold tvDistUnif
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hcomp := (nonaligned_interval_labelledImage_compression hc n s x0 m hm).1
  rw [hext0, show superCramerFactor s 0 = (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) by
    unfold superCramerFactor; ring] at hcomp
  exact ⟨hext0, le_antisymm htv_le htv_nn, hcomp⟩

/-! ## 2. Exact `4.0x` Super-Cramér `M / L` Threshold Reduction & Rational Brackets -/

/-- `PT #341` interval-length threshold `2 ^ (n + s) / (1 - 2 ^ (-c * s))`. -/
noncomputable def pt341IntervalThreshold (n s : ℕ) : ℝ :=
  (2 : ℝ) ^ (n + s) / (1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))))

/-- `PT #342` sharpened interval-length threshold, exactly `4x` smaller than `PT #341`. -/
noncomputable def pt342IntervalThreshold (n s : ℕ) : ℝ :=
  pt341IntervalThreshold n s / 4

/-- Exact `4.0x` algebraic ratio between `PT #341` and `PT #342` interval thresholds. -/
theorem pt341IntervalThreshold_eq_four_mul_pt342 (n s : ℕ) :
    pt341IntervalThreshold n s = 4 * pt342IntervalThreshold n s := by
  unfold pt342IntervalThreshold; ring

theorem one_sub_two_rpow_neg_cramer_pos {s : ℕ} (hs : 1 ≤ s) :
    0 < 1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) := by
  have hc_pos : 0 < cramerPowerSavingCeiling :=
    lt_of_lt_of_le (by norm_num) cramerPowerSavingCeiling_rational_bounds.1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith))

theorem pt342IntervalThreshold_pos (n s : ℕ) (hs : 1 ≤ s) :
    0 < pt342IntervalThreshold n s := by
  unfold pt342IntervalThreshold pt341IntervalThreshold
  exact div_pos (div_pos (by positivity) (one_sub_two_rpow_neg_cramer_pos hs)) (by norm_num)

/-- Above `pt342IntervalThreshold n s` (`4x` below `PT #341`), all three `PT #342` bounds yield
strict super-Cramér contraction `superCramerFactor < 1`. -/
theorem superCramerFactor_lt_one_of_pt342_threshold {n s m : ℕ} (hs : 1 ≤ s)
    (hm : pt342IntervalThreshold n s < (m : ℝ)) :
    superCramerFactor s ((2 : ℝ) ^ (n + s) / (4 * (m : ℝ))) < 1 ∧
    superCramerFactor s (smoothConcaveTVBound n s m) < 1 ∧
    superCramerFactor s (exactExtremeTVBound n s m) < 1 := by
  have hden := one_sub_two_rpow_neg_cramer_pos hs
  have hthr_pos := pt342IntervalThreshold_pos n s hs
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans hthr_pos hm
  have h4 : (2 : ℝ) ^ (n + s) / (4 * (m : ℝ)) <
      1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) := by
    rw [div_lt_iff₀ (mul_pos (by norm_num) hm_pos)]
    unfold pt342IntervalThreshold pt341IntervalThreshold at hm
    rw [div_div, div_lt_iff₀ (mul_pos hden (by norm_num))] at hm
    linarith
  have hq : superCramerFactor s ((2 : ℝ) ^ (n + s) / (4 * (m : ℝ))) < 1 :=
    superCramerFactor_lt_one h4
  have hsc : superCramerFactor s (smoothConcaveTVBound n s m) ≤
      superCramerFactor s ((2 : ℝ) ^ (n + s) / (4 * (m : ℝ))) := by
    unfold superCramerFactor; linarith [smoothConcaveTVBound_le_quarter_L_div_m n s m]
  have hex : superCramerFactor s (exactExtremeTVBound n s m) ≤
      superCramerFactor s (smoothConcaveTVBound n s m) := by
    unfold superCramerFactor; linarith [exactExtremeTVBound_le_smoothConcave n s m]
  exact ⟨hq, lt_of_le_of_lt hsc hq, lt_of_le_of_lt hex (lt_of_le_of_lt hsc hq)⟩

/-- Elementary global Taylor bracket for `1 - exp(-x)` on `x ≥ 0`. -/
theorem one_sub_exp_neg_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) ∧
    1 - Real.exp (-x) ≤ x - x ^ 2 / 2 + x ^ 3 / 6 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hdf : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (-1 + t) t := by
      have ha : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) t := by
        simpa [Pi.sub_def] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1; ring
      exact ha.add hb
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    convert h1.sub h2 using 1; ring
  have hf_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := fun t ht => by
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hdf u).continuousAt.continuousWithinAt)
        (fun u _ => (hdf u).differentiableAt.differentiableWithinAt)
        (fun u _ => by rw [(hdf u).deriv]; linarith [Real.add_one_le_exp (-u)])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simpa [f] using h0
  let g : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hdg : ∀ t : ℝ, HasDerivAt g (f t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6)
        (-1 + t - t ^ 2 / 2) t := by
      have ha : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) t := by
        simpa [Pi.sub_def] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1; ring
      have hc : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (t ^ 2 / 2) t := by
        convert ((hasDerivAt_pow 3 t).div_const (6 : ℝ)) using 1; ring
      exact (ha.add hb).sub hc
    convert h1.sub h2 using 1; dsimp [f]; ring
  have hg_nn : 0 ≤ g x := by
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hdg u).continuousAt.continuousWithinAt)
        (fun u _ => (hdg u).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(hdg u).deriv]; exact hf_nn u (interior_subset hu))
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    simpa [g] using h0
  exact ⟨by dsimp [f] at hf_nn; linarith [hf_nn x hx], by dsimp [g] at hg_nn; linarith⟩

/-- Helper: `1 - exp(-x)` is monotone non-decreasing on `ℝ`. -/
private lemma one_sub_exp_neg_le {a b : ℝ} (hab : a ≤ b) :
    1 - Real.exp (-a) ≤ 1 - Real.exp (-b) := by
  linarith [Real.exp_le_exp.mpr (show -b ≤ -a by linarith)]

/-- Explicit `s = 1, 2, 3, 4` pure-kernel gap enclosures matching `w142b`
`pt342_theoretical_thresholds`. -/
theorem pt342_gap_rational_bounds_s1_to_s4 :
    ((3408 / 100000 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * 1)) ∧
      1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * 1)) ≤ (3410 / 100000 : ℝ)) ∧
    ((669 / 10000 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * 2)) ∧
      1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * 2)) ≤ (671 / 10000 : ℝ)) ∧
    ((986 / 10000 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * 3)) ∧
      1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * 3)) ≤ (989 / 10000 : ℝ)) ∧
    ((1291 / 10000 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * 4)) ∧
      1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * 4)) ≤ (1296 / 10000 : ℝ)) := by
  have hmk : ∀ (s : ℕ) (lo hi : ℝ),
      lo ≤ (50044468 / 1000000000 : ℝ) * (s : ℝ) * (6931471804 / 10000000000 : ℝ) -
        ((50044468 / 1000000000 : ℝ) * (s : ℝ) * (6931471804 / 10000000000 : ℝ)) ^ 2 / 2 →
      (50044476 / 1000000000 : ℝ) * (s : ℝ) * (6931471806 / 10000000000 : ℝ) -
        ((50044476 / 1000000000 : ℝ) * (s : ℝ) * (6931471806 / 10000000000 : ℝ)) ^ 2 / 2 +
        ((50044476 / 1000000000 : ℝ) * (s : ℝ) * (6931471806 / 10000000000 : ℝ)) ^ 3 / 6 ≤ hi →
      lo ≤ 1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) ∧
      1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) ≤ hi := by
    intro s lo hi hlo hhi
    have hc := cramerPowerSavingCeiling_rational_bounds
    have hl := log_two_artanh_bounds
    set x : ℝ := cramerPowerSavingCeiling * (s : ℝ) * Real.log 2
    set y_lo : ℝ := (50044468 / 1000000000 : ℝ) * (s : ℝ) * (6931471804 / 10000000000 : ℝ)
    set y_hi : ℝ := (50044476 / 1000000000 : ℝ) * (s : ℝ) * (6931471806 / 10000000000 : ℝ)
    have hpow : (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) = Real.exp (-x) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp [x]; ring
    rw [hpow]
    have h1 : y_lo ≤ x := mul_le_mul
      (mul_le_mul_of_nonneg_right hc.1 (by positivity)) hl.1
      (by norm_num) (mul_nonneg (by linarith [hc.1]) (by positivity))
    have h2 : x ≤ y_hi := mul_le_mul
      (mul_le_mul_of_nonneg_right hc.2 (by positivity)) hl.2
      (by linarith [hl.1]) (by positivity)
    exact ⟨hlo.trans ((one_sub_exp_neg_taylor_bounds (by positivity : 0 ≤ y_lo)).1.trans
        (one_sub_exp_neg_le h1)),
      ((one_sub_exp_neg_le h2).trans
        (one_sub_exp_neg_taylor_bounds (by positivity : 0 ≤ y_hi)).2).trans hhi⟩
  exact ⟨by simpa using hmk 1 (3408 / 100000) (3410 / 100000) (by norm_num) (by norm_num),
    by simpa using hmk 2 (669 / 10000) (671 / 10000) (by norm_num) (by norm_num),
    by simpa using hmk 3 (986 / 10000) (989 / 10000) (by norm_num) (by norm_num),
    by simpa using hmk 4 (1291 / 10000) (1296 / 10000) (by norm_num) (by norm_num)⟩

/-- Explicit `s = 1, 2, 3, 4` `M / L` threshold comparison table (`PT #341` vs `PT #342`, exact
`4x` reduction, matching `w142b`: `29.33 / 7.33`, `14.92 / 3.73`, `10.12 / 2.53`, `7.72 / 1.93`). -/
theorem pt342_theoretical_thresholds_s1_to_s4 (n : ℕ) :
    ((293 / 10 : ℝ) ≤ pt341IntervalThreshold n 1 / (2 : ℝ) ^ (n + 1) ∧
      pt341IntervalThreshold n 1 / (2 : ℝ) ^ (n + 1) ≤ (294 / 10 : ℝ) ∧
      (73 / 10 : ℝ) ≤ pt342IntervalThreshold n 1 / (2 : ℝ) ^ (n + 1) ∧
      pt342IntervalThreshold n 1 / (2 : ℝ) ^ (n + 1) ≤ (74 / 10 : ℝ)) ∧
    ((149 / 10 : ℝ) ≤ pt341IntervalThreshold n 2 / (2 : ℝ) ^ (n + 2) ∧
      pt341IntervalThreshold n 2 / (2 : ℝ) ^ (n + 2) ≤ (150 / 10 : ℝ) ∧
      (37 / 10 : ℝ) ≤ pt342IntervalThreshold n 2 / (2 : ℝ) ^ (n + 2) ∧
      pt342IntervalThreshold n 2 / (2 : ℝ) ^ (n + 2) ≤ (38 / 10 : ℝ)) ∧
    ((101 / 10 : ℝ) ≤ pt341IntervalThreshold n 3 / (2 : ℝ) ^ (n + 3) ∧
      pt341IntervalThreshold n 3 / (2 : ℝ) ^ (n + 3) ≤ (102 / 10 : ℝ) ∧
      (25 / 10 : ℝ) ≤ pt342IntervalThreshold n 3 / (2 : ℝ) ^ (n + 3) ∧
      pt342IntervalThreshold n 3 / (2 : ℝ) ^ (n + 3) ≤ (26 / 10 : ℝ)) ∧
    ((77 / 10 : ℝ) ≤ pt341IntervalThreshold n 4 / (2 : ℝ) ^ (n + 4) ∧
      pt341IntervalThreshold n 4 / (2 : ℝ) ^ (n + 4) ≤ (78 / 10 : ℝ) ∧
      (19 / 10 : ℝ) ≤ pt342IntervalThreshold n 4 / (2 : ℝ) ^ (n + 4) ∧
      pt342IntervalThreshold n 4 / (2 : ℝ) ^ (n + 4) ≤ (20 / 10 : ℝ)) := by
  have hg := pt342_gap_rational_bounds_s1_to_s4
  have hmk : ∀ (s : ℕ) (lo hi p1lo p1hi p2lo p2hi : ℝ),
      0 < lo → lo ≤ 1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) →
      1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) ≤ hi →
      0 ≤ p1lo → p1lo * hi ≤ 1 → 1 ≤ p1hi * lo →
      4 * p2lo ≤ p1lo → p1hi ≤ 4 * p2hi →
      p1lo ≤ pt341IntervalThreshold n s / (2 : ℝ) ^ (n + s) ∧
      pt341IntervalThreshold n s / (2 : ℝ) ^ (n + s) ≤ p1hi ∧
      p2lo ≤ pt342IntervalThreshold n s / (2 : ℝ) ^ (n + s) ∧
      pt342IntervalThreshold n s / (2 : ℝ) ^ (n + s) ≤ p2hi := by
    intro s lo hi p1lo p1hi p2lo p2hi hlo_pos hlo hhi hp1_nn hp1lo hp1hi hp2lo hp2hi
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + s) := by positivity
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) :=
      lt_of_lt_of_le hlo_pos hlo
    have hr1 : pt341IntervalThreshold n s / (2 : ℝ) ^ (n + s) =
        1 / (1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ)))) := by
      unfold pt341IntervalThreshold; field_simp [h2pos.ne']
    have hr2 : pt342IntervalThreshold n s / (2 : ℝ) ^ (n + s) =
        (pt341IntervalThreshold n s / (2 : ℝ) ^ (n + s)) / 4 := by
      unfold pt342IntervalThreshold; ring
    have h1 : p1lo ≤ pt341IntervalThreshold n s / (2 : ℝ) ^ (n + s) := by
      rw [hr1, le_div_iff₀ hden_pos]
      exact (mul_le_mul_of_nonneg_left hhi hp1_nn).trans hp1lo
    have h2 : pt341IntervalThreshold n s / (2 : ℝ) ^ (n + s) ≤ p1hi := by
      rw [hr1, div_le_iff₀ hden_pos]
      exact hp1hi.trans (mul_le_mul_of_nonneg_left hlo (by nlinarith))
    exact ⟨h1, h2, by rw [hr2]; linarith, by rw [hr2]; linarith⟩
  exact ⟨hmk 1 (3408 / 100000) (3410 / 100000) (293 / 10) (294 / 10) (73 / 10) (74 / 10)
      (by norm_num) (by simpa using hg.1.1) (by simpa using hg.1.2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hmk 2 (669 / 10000) (671 / 10000) (149 / 10) (150 / 10) (37 / 10) (38 / 10)
      (by norm_num) (by simpa using hg.2.1.1) (by simpa using hg.2.1.2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hmk 3 (986 / 10000) (989 / 10000) (101 / 10) (102 / 10) (25 / 10) (26 / 10)
      (by norm_num) (by simpa using hg.2.2.1.1) (by simpa using hg.2.2.1.2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hmk 4 (1291 / 10000) (1296 / 10000) (77 / 10) (78 / 10) (19 / 10) (20 / 10)
      (by norm_num) (by simpa using hg.2.2.2.1) (by simpa using hg.2.2.2.2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ## 3. Pure-Kernel Non-Vacuity & Sharpness Witnesses (`c = 1, 5, 7`, Kernel-Checked) -/

/-- Pure-kernel sharpness and non-vacuity witnesses for `c = 1`, `c = 5`, and `c = 7` (`3 ∤ c`,
zero `native_decide`):
- Exact `ratio = 1` tightness at `R = 1` (`n = 2, s = 2, m = 17, x0 = 1`) and `R = L - 1`
  (`n = 2, s = 2, m = 31, x0 = 1`) for `c = 1, 5, 7`.
- Exact non-aligned `4x` threshold separation witness (`n = 2, s = 2, m = 100`, `100 % 16 = 4`):
  `pt342IntervalThreshold 2 2 < 100 < pt341IntervalThreshold 2 2`, with
  `superCramerFactor 2 (smoothConcaveTVBound 2 2 100) < 1` while `PT #341`'s
  `superCramerFactor 2 (2 ^ 4 / 100) > 1`. -/
theorem pt342_nonvacuity_and_sharpness_witnesses :
    (((1 : ℕ) % 2 = 1 ∧ (1 : ℕ) % 3 ≠ 0) ∧
      ((5 : ℕ) % 2 = 1 ∧ (5 : ℕ) % 3 ≠ 0) ∧
      ((7 : ℕ) % 2 = 1 ∧ (7 : ℕ) % 3 ≠ 0)) ∧
    (∀ c ∈ ({1, 5, 7} : Finset ℕ),
      (tvDistUnif (empiricalLaw (Finset.Ico 1 (1 + 17)) (nextParityBitsC c 2 2)) =
        exactExtremeTVBound 2 2 17 ∧
        exactExtremeTVBound 2 2 17 = (1 - 1 / (2 : ℝ) ^ 2) / 17) ∧
      (tvDistUnif (empiricalLaw (Finset.Ico 1 (1 + 31)) (nextParityBitsC c 2 2)) =
        exactExtremeTVBound 2 2 31 ∧
        exactExtremeTVBound 2 2 31 = (1 - 1 / (2 : ℝ) ^ 2) / 31)) ∧
    (pt342IntervalThreshold 2 2 < (100 : ℝ) ∧
      (100 : ℝ) < pt341IntervalThreshold 2 2 ∧
      superCramerFactor 2 (smoothConcaveTVBound 2 2 100) < 1 ∧
      1 < superCramerFactor 2 ((2 : ℝ) ^ (2 + 2) / (100 : ℝ))) := by
  have hodd : ∀ c ∈ ({1, 5, 7} : Finset ℕ), c % 2 = 1 := by decide
  have hsharp : ∀ c ∈ ({1, 5, 7} : Finset ℕ),
      (tvDistUnif (empiricalLaw (Finset.Ico 1 (1 + 17)) (nextParityBitsC c 2 2)) =
        exactExtremeTVBound 2 2 17 ∧
        exactExtremeTVBound 2 2 17 = (1 - 1 / (2 : ℝ) ^ 2) / 17) ∧
      (tvDistUnif (empiricalLaw (Finset.Ico 1 (1 + 31)) (nextParityBitsC c 2 2)) =
        exactExtremeTVBound 2 2 31 ∧
        exactExtremeTVBound 2 2 31 = (1 - 1 / (2 : ℝ) ^ 2) / 31) := fun c hc =>
    ⟨by simpa using tvDistUnif_interval_sharp_rem_one (hodd c hc) 2 2 1 17 (by omega) (by decide),
      by simpa using tvDistUnif_interval_sharp_rem_max (hodd c hc) 2 2 1 31 (by omega) (by decide)⟩
  have hthr := (pt342_theoretical_thresholds_s1_to_s4 2).2.1
  have h24 : (2 : ℝ) ^ (2 + 2) = 16 := by norm_num
  have hlt100 : pt342IntervalThreshold 2 2 < (100 : ℝ) := by
    have := hthr.2.2.2; rw [h24] at this; linarith
  have hgt100 : (100 : ℝ) < pt341IntervalThreshold 2 2 := by
    have := hthr.1; rw [h24] at this; linarith
  have hsc_lt1 : superCramerFactor 2 (smoothConcaveTVBound 2 2 100) < 1 :=
    (superCramerFactor_lt_one_of_pt342_threshold (by omega : 1 ≤ 2) hlt100).2.1
  have hpt341_gt1 : 1 < superCramerFactor 2 ((2 : ℝ) ^ (2 + 2) / (100 : ℝ)) := by
    have hgap := (pt342_gap_rational_bounds_s1_to_s4).2.1.2
    unfold superCramerFactor
    norm_num at hgap ⊢
    linarith
  exact ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
    hsharp, ⟨hlt100, hgt100, hsc_lt1, hpt341_gt1⟩⟩

/-! ## 4. Principal Exported Bundle (`PT #342`) -/

/-- **Principal Declaration (`PT #342`)**: bundles all four unconditional pillars extending
`PT #340` and `PT #341` from aligned blocks to arbitrary non-aligned intervals `[x0, x0 + m)`:
1. Block-remainder decomposition, unconditional box constraint `N_rem(v) ≤ 2 ^ n`, and exact
   discrete extreme-point TV bound `exactExtremeTVBound n s m` (matching `w142b` `max_ratio = 1.0`).
2. Universal exact sharpness (`ratio = 1`) at `R = 1` and `R = 2 ^ (n + s) - 1`, plus smooth
   concave envelope `smoothConcaveTVBound n s m = R * (L - R) / (m * L) ≤ L / (4 * m)`.
3. Non-aligned interval labelled-image remainder compression coupled directly into `PT #340`'s
   `conditional_superCramer_step_from_tv`, plus exact aligned zero-remainder corollary.
4. Exact `4.0x` super-Cramér `M / L` threshold reduction (`pt341IntervalThreshold = 4 *
   pt342IntervalThreshold`), `s = 1..4` rational threshold brackets, and pure-kernel `c = 1, 5, 7`
   sharpness and non-vacuity witnesses.
Closure posture: `collatz_conjecture_closed = false`,
`unconditional_c_prime_gt_cramer_achieved = false`. -/
theorem pt342_odd_c_nonaligned_interval_remainder_core :
    (∀ {c : ℕ}, c % 2 = 1 → ∀ n s x0 m : ℕ, 0 < m →
      (∀ v : Fin s → Bool, remCountC c n s x0 m v ≤ 2 ^ n) ∧
      ∑ v : Fin s → Bool, remCountC c n s x0 m v = remLen n s m ∧
      tvDistUnif (empiricalLaw (Finset.Ico x0 (x0 + m)) (nextParityBitsC c n s)) ≤
        exactExtremeTVBound n s m ∧
      exactExtremeTVBound n s m ≤ smoothConcaveTVBound n s m ∧
      smoothConcaveTVBound n s m ≤ (2 : ℝ) ^ (n + s) / (4 * (m : ℝ)) ∧
      smoothConcaveTVBound n s m ≤ ((m % 2 ^ (n + s) : ℕ) : ℝ) / (m : ℝ)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → ∀ n s x0 m : ℕ, 0 < m →
      (m % 2 ^ (n + s) = 1 ∨ m % 2 ^ (n + s) = 2 ^ (n + s) - 1) →
      tvDistUnif (empiricalLaw (Finset.Ico x0 (x0 + m)) (nextParityBitsC c n s)) =
        exactExtremeTVBound n s m ∧
      exactExtremeTVBound n s m = (1 - 1 / (2 : ℝ) ^ s) / (m : ℝ)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → ∀ n s x0 m : ℕ, 0 < m →
      let I := Finset.Ico x0 (x0 + m)
      (labelledImageCountOnC c (n + s)
        (I.filter (fun x => (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c n x) s : ℝ))) : ℝ) ≤
        superCramerFactor s (exactExtremeTVBound n s m) * (m : ℝ) ∧
      superCramerFactor s (exactExtremeTVBound n s m) * (m : ℝ) ≤
        superCramerFactor s (smoothConcaveTVBound n s m) * (m : ℝ) ∧
      superCramerFactor s (smoothConcaveTVBound n s m) * (m : ℝ) ≤
        superCramerFactor s ((2 : ℝ) ^ (n + s) / (4 * (m : ℝ))) * (m : ℝ)) ∧
    ((∀ n s : ℕ, pt341IntervalThreshold n s = 4 * pt342IntervalThreshold n s) ∧
      (∀ n s m : ℕ, 1 ≤ s → pt342IntervalThreshold n s < (m : ℝ) →
        superCramerFactor s ((2 : ℝ) ^ (n + s) / (4 * (m : ℝ))) < 1 ∧
        superCramerFactor s (smoothConcaveTVBound n s m) < 1 ∧
        superCramerFactor s (exactExtremeTVBound n s m) < 1)) ∧
    ((((1 : ℕ) % 2 = 1 ∧ (1 : ℕ) % 3 ≠ 0) ∧
        ((5 : ℕ) % 2 = 1 ∧ (5 : ℕ) % 3 ≠ 0) ∧
        ((7 : ℕ) % 2 = 1 ∧ (7 : ℕ) % 3 ≠ 0)) ∧
      (∀ c ∈ ({1, 5, 7} : Finset ℕ),
        (tvDistUnif (empiricalLaw (Finset.Ico 1 (1 + 17)) (nextParityBitsC c 2 2)) =
          exactExtremeTVBound 2 2 17 ∧
          exactExtremeTVBound 2 2 17 = (1 - 1 / (2 : ℝ) ^ 2) / 17) ∧
        (tvDistUnif (empiricalLaw (Finset.Ico 1 (1 + 31)) (nextParityBitsC c 2 2)) =
          exactExtremeTVBound 2 2 31 ∧
          exactExtremeTVBound 2 2 31 = (1 - 1 / (2 : ℝ) ^ 2) / 31)) ∧
      (pt342IntervalThreshold 2 2 < (100 : ℝ) ∧
        (100 : ℝ) < pt341IntervalThreshold 2 2 ∧
        superCramerFactor 2 (smoothConcaveTVBound 2 2 100) < 1 ∧
        1 < superCramerFactor 2 ((2 : ℝ) ^ (2 + 2) / (100 : ℝ)))) :=
  ⟨fun hc n s x0 m hm =>
     ⟨fun v => remCountC_le_two_pow hc n s x0 m v,
      sum_remCountC_eq _ n s x0 m,
      tvDistUnif_interval_nextParityBitsC_le_exactExtreme hc n s x0 m hm,
      exactExtremeTVBound_le_smoothConcave n s m,
      smoothConcaveTVBound_le_quarter_L_div_m n s m,
      smoothConcaveTVBound_le_rem_div_m n s m⟩,
   fun hc n s x0 m hm hR =>
     hR.elim (tvDistUnif_interval_sharp_rem_one hc n s x0 m hm)
       (tvDistUnif_interval_sharp_rem_max hc n s x0 m hm),
   fun hc n s x0 m hm => nonaligned_interval_labelledImage_compression hc n s x0 m hm,
   ⟨pt341IntervalThreshold_eq_four_mul_pt342,
    fun _n _s _m hs hm => superCramerFactor_lt_one_of_pt342_threshold hs hm⟩,
   pt342_nonvacuity_and_sharpness_witnesses⟩

end PostTaoBridge.OddCIntervalCompressionNonAlignedCore

-- <!-- APAF Bioinformatics | OddCIntervalCompressionNonAlignedCore.lean | Approved | 2027-01-01 -->
