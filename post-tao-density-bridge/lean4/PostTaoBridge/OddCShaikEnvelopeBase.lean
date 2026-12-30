/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PostTaoBridge.OddCShaikEntropyBarrierBase

/-!
# Odd-`c` Shaik Normalised Affine Envelope & Adjustable Entropy Density (`PT-325` Stage 1A, File 3/6)

Standalone, `MeasureTheory`-free, `PT #298`-free formalisation of the central orbit scale,
exact linear-in-`c` normalised affine-correction bound `c * (2 + Real.sqrt 3) * 3 ^ h`,
adjustable maximal-barrier orbit envelope, and eventual entropy-sharp initial-window bad-count
bound for every odd `c ≥ 1`.

## External Attribution
- Idris Ali Shaik (`FirstPassageLinearTransport`, commit `7239f88`): `Envelope.lean`,
  `BarrierDensity.lean`, `AdjustableEnvelope.lean`, and `AdjustableBarrierDensity.lean`.
- Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `collatz-fixed-barrier-power-saving`, tag `r8`).

## Scope & Closure Posture
Stage 1A (File 3 of 6) for `PT-325`. The unused quadratic `maximalBarrierHeight` and
`PowerDense` sections from the vendor library are omitted. Closure posture:
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCShaikEnvelopeBase

open Filter
open scoped Real BigOperators Topology
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikEntropyBarrierBase

noncomputable section

/-! ## 1. `c`-Independent Central Orbit Scale and Logarithmic Constants -/

/-- Base-two logarithm of three. -/
def logTwoThree : ℝ := Real.log 3 / Real.log 2
/-- Central exponent `a0 = log₂(3) / 2`. -/
def a0 : ℝ := logTwoThree / 2
/-- Central multiplicative ratio `rho = sqrt(3) / 2`. -/
def rho : ℝ := Real.sqrt 3 / 2
/-- Strict logarithmic contraction gap `1 - a0`. -/
def driftGap : ℝ := 1 - a0
/-- Deterministic central scale `3 ^ (k / 2) / 2 ^ k`. -/
def centralOrbitScale (k : ℕ) : ℝ := (3 : ℝ) ^ ((k : ℝ) / 2) / (2 : ℝ) ^ k

theorem logTwoThree_pos : 0 < logTwoThree :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem logTwoThree_one_lt : 1 < logTwoThree := by
  unfold logTwoThree
  rw [one_lt_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  exact Real.strictMonoOn_log (Set.mem_Ioi.mpr (by norm_num))
    (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)

theorem a0_pos : 0 < a0 := div_pos logTwoThree_pos (by norm_num)

theorem a0_lt_one : a0 < 1 := by
  unfold a0 logTwoThree
  rw [div_div, div_lt_one (by positivity)]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlt : Real.log 3 < Real.log 4 :=
    Real.strictMonoOn_log (Set.mem_Ioi.mpr (by norm_num))
      (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)
  linarith

theorem driftGap_pos : 0 < driftGap := by unfold driftGap; linarith [a0_lt_one]
theorem rho_pos : 0 < rho := by unfold rho; positivity

theorem rho_lt_one : rho < 1 := by
  unfold rho
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2 : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith

theorem centralOrbitScale_pos (k : ℕ) : 0 < centralOrbitScale k := by
  unfold centralOrbitScale; positivity

theorem centralOrbitScale_eq_rho_pow (k : ℕ) : centralOrbitScale k = rho ^ k := by
  unfold centralOrbitScale rho
  rw [Real.rpow_div_two_eq_sqrt (k : ℝ) (by norm_num), Real.rpow_natCast, div_pow]

theorem three_rpow_eq_two_rpow_logTwoThree (x : ℝ) :
    (3 : ℝ) ^ x = (2 : ℝ) ^ (logTwoThree * x) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  unfold logTwoThree
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

theorem centralOrbitScale_eq_two_rpow_neg_gap (k : ℕ) :
    centralOrbitScale k = (2 : ℝ) ^ (-driftGap * k) := by
  unfold centralOrbitScale
  rw [three_rpow_eq_two_rpow_logTwoThree, ← Real.rpow_natCast,
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1; unfold driftGap a0; ring

theorem centralOrbitScale_ge_n_rpow_neg_gap
    {n k M : ℕ} (hkM : k ≤ M) (hnShell : n ∈ dyadicShell M) :
    (n : ℝ) ^ (-driftGap) ≤ centralOrbitScale k := by
  have hb := driftGap_pos
  have hkMR : (k : ℝ) ≤ M := by exact_mod_cast hkM
  have hScaleM : (2 : ℝ) ^ (-driftGap * M) ≤ centralOrbitScale k := by
    rw [centralOrbitScale_eq_two_rpow_neg_gap]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hnLower : (2 : ℝ) ^ M ≤ n := by exact_mod_cast (mem_dyadicShell.mp hnShell).1
  have hBase : (n : ℝ) ^ (-driftGap) ≤ ((2 : ℝ) ^ M) ^ (-driftGap) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hnLower (by linarith)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm] at hBase
  exact hBase.trans hScaleM

/-! ## 2. Odd-`c` Normalised Affine Correction with Exact Factor `c * (2 + Real.sqrt 3)` -/

/-- Real-valued `0/1` odd-`c` parity digit. -/
def parityDigitRC (c n i : ℕ) : ℝ := (parityBitC c n i : ℕ)

theorem parityDigitRC_nonneg (c n i : ℕ) : 0 ≤ parityDigitRC c n i := by
  unfold parityDigitRC; positivity

theorem parityDigitRC_le_one (c n i : ℕ) : parityDigitRC c n i ≤ 1 := by
  unfold parityDigitRC; exact_mod_cast parityBitC_le_one c n i

/-- One summand of the odd-`c` normalised affine correction. -/
def normalizedCorrectionTermC (c k n i : ℕ) : ℝ :=
  (c : ℝ) * parityDigitRC c n i / ((3 : ℝ) ^ oddCountC c n (i + 1) * (2 : ℝ) ^ (k - i))

/-- Total odd-`c` normalised affine correction `r_{c, k}(n)`. -/
def normalizedCorrectionC (c k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, normalizedCorrectionTermC c k n i

theorem normalizedCorrectionTermC_nonneg (c k n i : ℕ) :
    0 ≤ normalizedCorrectionTermC c k n i :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg c) (parityDigitRC_nonneg c n i)) (by positivity)

theorem normalizedCorrectionC_nonneg (c k n : ℕ) : 0 ≤ normalizedCorrectionC c k n :=
  Finset.sum_nonneg fun i _ => normalizedCorrectionTermC_nonneg c k n i

theorem normalizedCorrectionTermC_mul_pow {c k n i : ℕ} (hi : i < k) :
    normalizedCorrectionTermC c k n i * (3 : ℝ) ^ oddCountC c n k =
      (c : ℝ) * (parityDigitRC c n i *
        (3 : ℝ) ^ (oddCountC c n k - oddCountC c n (i + 1)) / (2 : ℝ) ^ (k - i)) := by
  have hmono : oddCountC c n (i + 1) ≤ oddCountC c n k := oddCountC_mono (by omega)
  have hsplit : oddCountC c n k =
      oddCountC c n (i + 1) + (oddCountC c n k - oddCountC c n (i + 1)) := by omega
  unfold normalizedCorrectionTermC
  rw [hsplit, pow_add, Nat.add_sub_cancel_left]
  field_simp

/-- Exact odd-`c` affine iteration expressed in the normalised correction coordinate. -/
theorem orbitC_eq_normalizedCorrectionC {c : ℕ} (hc : c % 2 = 1) (k n : ℕ) :
    (orbitC c k n : ℝ) =
      ((n : ℝ) / (2 : ℝ) ^ k + normalizedCorrectionC c k n) * (3 : ℝ) ^ oddCountC c n k := by
  rw [exact_affine_iterate_real_c hc]
  unfold normalizedCorrectionC
  have hsum :
      (c : ℝ) * ∑ i ∈ Finset.range k,
          parityDigitRC c n i *
            (3 : ℝ) ^ (oddCountC c n k - oddCountC c n (i + 1)) / (2 : ℝ) ^ (k - i) =
        ∑ i ∈ Finset.range k, normalizedCorrectionTermC c k n i * (3 : ℝ) ^ oddCountC c n k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi =>
      (normalizedCorrectionTermC_mul_pow (Finset.mem_range.mp hi)).symm
  rw [show (∑ i ∈ Finset.range k, ((parityBitC c n i : ℕ) : ℝ) *
      (3 : ℝ) ^ (oddCountC c n k - oddCountC c n (i + 1)) / (2 : ℝ) ^ (k - i)) =
      ∑ i ∈ Finset.range k, parityDigitRC c n i *
        (3 : ℝ) ^ (oddCountC c n k - oddCountC c n (i + 1)) / (2 : ℝ) ^ (k - i) from rfl,
    hsum, add_mul, Finset.sum_mul]
  ring

theorem oddCountC_lower_of_maximalRegular {c n M H : ℕ} {h : ℝ}
    (hreg : MaximalParityRegularC c n M h) (hHM : H ≤ M) :
    (H : ℝ) / 2 - h ≤ oddCountC c n H := by
  linarith [(abs_le.mp (hreg H hHM)).1]

/-- Single-term geometric bound with exact factor `c`. -/
theorem normalizedCorrectionTermC_scaled_le_maximal {c n M k i : ℕ} {h : ℝ}
    (hik : i < k) (hkM : k ≤ M) (hreg : MaximalParityRegularC c n M h) :
    normalizedCorrectionTermC c k n i * (3 : ℝ) ^ ((k : ℝ) / 2) ≤
      (c : ℝ) * ((3 : ℝ) ^ h / 2 * rho ^ (k - 1 - i)) := by
  have hS := oddCountC_lower_of_maximalRegular hreg (by omega : i + 1 ≤ M)
  have hkiR : (k : ℝ) = (i + 1 : ℕ) + (k - 1 - i : ℕ) := by
    exact_mod_cast (by omega : k = (i + 1) + (k - 1 - i))
  have hExp : (k : ℝ) / 2 ≤ oddCountC c n (i + 1) + h + ((k - 1 - i : ℕ) : ℝ) / 2 := by
    push_cast at hS hkiR; nlinarith
  have hbase : (3 : ℝ) ^ ((k : ℝ) / 2) ≤
      (3 : ℝ) ^ oddCountC c n (i + 1) * (3 : ℝ) ^ h *
        (3 : ℝ) ^ (((k - 1 - i : ℕ) : ℝ) / 2) := by
    calc
      (3 : ℝ) ^ ((k : ℝ) / 2) ≤
          (3 : ℝ) ^ ((oddCountC c n (i + 1) : ℝ) + h + ((k - 1 - i : ℕ) : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
      _ = _ := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast]
  have hden : 0 < (3 : ℝ) ^ oddCountC c n (i + 1) * (2 : ℝ) ^ (k - i) := by positivity
  have hraw : normalizedCorrectionTermC c k n i * (3 : ℝ) ^ ((k : ℝ) / 2) ≤
      (c : ℝ) * ((3 : ℝ) ^ h * (3 : ℝ) ^ (((k - 1 - i : ℕ) : ℝ) / 2) / (2 : ℝ) ^ (k - i)) := by
    unfold normalizedCorrectionTermC
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).2
    calc
      (c : ℝ) * parityDigitRC c n i * (3 : ℝ) ^ ((k : ℝ) / 2)
          ≤ (c : ℝ) * 1 * (3 : ℝ) ^ ((k : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (parityDigitRC_le_one c n i) (Nat.cast_nonneg c))
              (Real.rpow_nonneg (by norm_num) _)
      _ ≤ (c : ℝ) * ((3 : ℝ) ^ oddCountC c n (i + 1) * (3 : ℝ) ^ h *
            (3 : ℝ) ^ (((k - 1 - i : ℕ) : ℝ) / 2)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg c)
      _ = _ := by field_simp
  refine hraw.trans_eq ?_
  rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ,
    Real.rpow_div_two_eq_sqrt _ (by norm_num), Real.rpow_natCast]
  unfold rho; rw [div_pow]; field_simp

/-- Exact linear-in-`c` normalised affine-correction bound with factor `c * (2 + Real.sqrt 3)`. -/
theorem normalizedCorrectionC_scaled_le_maximal {c n M k : ℕ} {h : ℝ}
    (hkM : k ≤ M) (hreg : MaximalParityRegularC c n M h) :
    normalizedCorrectionC c k n * (3 : ℝ) ^ ((k : ℝ) / 2) ≤
      (c : ℝ) * (2 + Real.sqrt 3) * (3 : ℝ) ^ h := by
  have hsum : normalizedCorrectionC c k n * (3 : ℝ) ^ ((k : ℝ) / 2) ≤
      (c : ℝ) * ((3 : ℝ) ^ h / 2 * ∑ j ∈ Finset.range k, rho ^ j) := by
    calc
      _ = ∑ i ∈ Finset.range k,
            normalizedCorrectionTermC c k n i * (3 : ℝ) ^ ((k : ℝ) / 2) := by
        simp only [normalizedCorrectionC, Finset.sum_mul]
      _ ≤ ∑ i ∈ Finset.range k, (c : ℝ) * ((3 : ℝ) ^ h / 2 * rho ^ (k - 1 - i)) :=
        Finset.sum_le_sum fun i hi =>
          normalizedCorrectionTermC_scaled_le_maximal (Finset.mem_range.mp hi) hkM hreg
      _ = (c : ℝ) * ((3 : ℝ) ^ h / 2 * ∑ j ∈ Finset.range k, rho ^ (k - 1 - j)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [Finset.sum_range_reflect]
  have hgeom : ∑ j ∈ Finset.range k, rho ^ j < (1 - rho)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ (sub_pos.mpr rho_lt_one), geom_sum_mul_neg]
    linarith [pow_pos rho_pos k]
  have hconstant : ((1 - rho)⁻¹ : ℝ) = 2 * (2 + Real.sqrt 3) := by
    unfold rho
    have hs2 : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hden : 2 - Real.sqrt 3 ≠ 0 := by nlinarith [rho_lt_one]
    field_simp; nlinarith
  calc
    _ ≤ (c : ℝ) * ((3 : ℝ) ^ h / 2 * ∑ j ∈ Finset.range k, rho ^ j) := hsum
    _ ≤ (c : ℝ) * ((3 : ℝ) ^ h / 2 * (1 - rho)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom.le (by positivity))
        (Nat.cast_nonneg c)
    _ = (c : ℝ) * (2 + Real.sqrt 3) * (3 : ℝ) ^ h := by rw [hconstant]; ring

/-! ## 3. Deterministic Orbit Envelope and Adjustable Maximal Barrier -/

theorem orbitC_lower_of_fixed_barrier {c n k : ℕ} {h t : ℝ}
    (hc : c % 2 = 1) (hn : 0 < n) (hS : (k : ℝ) / 2 - h ≤ (oddCountC c n k : ℝ))
    (hphase : (3 : ℝ) ^ h ≤ (n : ℝ) ^ t) :
    centralOrbitScale k * (n : ℝ) ^ (1 - t) ≤ (orbitC c k n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hThree : (3 : ℝ) ^ ((k : ℝ) / 2 - h) ≤ (3 : ℝ) ^ oddCountC c n k := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hS
  rw [orbitC_eq_normalizedCorrectionC hc]
  calc
    centralOrbitScale k * (n : ℝ) ^ (1 - t) =
        centralOrbitScale k * ((n : ℝ) / (n : ℝ) ^ t) := by rw [Real.rpow_sub hnR, Real.rpow_one]
    _ ≤ centralOrbitScale k * ((n : ℝ) / (3 : ℝ) ^ h) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnR.le (by positivity) hphase)
        (centralOrbitScale_pos k).le
    _ = (n : ℝ) / (2 : ℝ) ^ k * (3 : ℝ) ^ ((k : ℝ) / 2 - h) := by
      unfold centralOrbitScale; rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3)]; ring
    _ ≤ (n : ℝ) / (2 : ℝ) ^ k * (3 : ℝ) ^ oddCountC c n k :=
      mul_le_mul_of_nonneg_left hThree (by positivity)
    _ ≤ ((n : ℝ) / (2 : ℝ) ^ k + normalizedCorrectionC c k n) * (3 : ℝ) ^ oddCountC c n k :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (normalizedCorrectionC_nonneg c k n))
        (by positivity)

theorem orbitC_upper_of_fixed_barrier {c n k : ℕ} {h t C : ℝ}
    (hc : c % 2 = 1) (hn : 0 < n) (hS : (oddCountC c n k : ℝ) ≤ (k : ℝ) / 2 + h)
    (hphase : 2 * (3 : ℝ) ^ h ≤ (n : ℝ) ^ t)
    (hcorr : normalizedCorrectionC c k n * (3 : ℝ) ^ ((k : ℝ) / 2) ≤ C * (3 : ℝ) ^ h)
    (hcorrAbsorb : 2 * (C * (3 : ℝ) ^ h * (3 : ℝ) ^ h) ≤
      centralOrbitScale k * (n : ℝ) ^ (1 + t)) :
    (orbitC c k n : ℝ) ≤ centralOrbitScale k * (n : ℝ) ^ (1 + t) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hThree : (3 : ℝ) ^ oddCountC c n k ≤ (3 : ℝ) ^ ((k : ℝ) / 2 + h) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hS
  have hMain : (n : ℝ) / (2 : ℝ) ^ k * (3 : ℝ) ^ oddCountC c n k ≤
      (centralOrbitScale k * (n : ℝ) ^ (1 + t)) / 2 := by
    calc
      _ ≤ (n : ℝ) / (2 : ℝ) ^ k * (3 : ℝ) ^ ((k : ℝ) / 2 + h) :=
        mul_le_mul_of_nonneg_left hThree (by positivity)
      _ = centralOrbitScale k * ((n : ℝ) * (3 : ℝ) ^ h) := by
        unfold centralOrbitScale; rw [Real.rpow_add (by norm_num)]; ring
      _ ≤ centralOrbitScale k * ((n : ℝ) * ((n : ℝ) ^ t / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hnR.le)
          (centralOrbitScale_pos k).le
      _ = _ := by rw [Real.rpow_add hnR, Real.rpow_one]; ring
  have hCorr : normalizedCorrectionC c k n * (3 : ℝ) ^ oddCountC c n k ≤
      (centralOrbitScale k * (n : ℝ) ^ (1 + t)) / 2 := by
    calc
      _ ≤ normalizedCorrectionC c k n * (3 : ℝ) ^ ((k : ℝ) / 2 + h) :=
        mul_le_mul_of_nonneg_left hThree (normalizedCorrectionC_nonneg c k n)
      _ = (normalizedCorrectionC c k n * (3 : ℝ) ^ ((k : ℝ) / 2)) * (3 : ℝ) ^ h := by
        rw [Real.rpow_add (by norm_num)]; ring
      _ ≤ (C * (3 : ℝ) ^ h) * (3 : ℝ) ^ h := mul_le_mul_of_nonneg_right hcorr (by positivity)
      _ ≤ _ := by linarith
  rw [orbitC_eq_normalizedCorrectionC hc]
  linarith

/-- Adjustable maximal-barrier height using fraction `lambda` of tolerance `t`. -/
def adjustableBarrierHeight (lambda t : ℝ) (M : ℕ) : ℝ := lambda * t * M / logTwoThree
/-- Boolean-walk displacement corresponding to `adjustableBarrierHeight`. -/
def adjustableBarrierDisplacement (lambda t : ℝ) : ℝ := lambda * t / logTwoThree

theorem adjustableBarrierHeight_eq_displacement_mul (lambda t : ℝ) (M : ℕ) :
    adjustableBarrierHeight lambda t M = adjustableBarrierDisplacement lambda t * (M : ℝ) := by
  unfold adjustableBarrierHeight adjustableBarrierDisplacement; ring

theorem adjustableBarrierDisplacement_nonneg {lambda t : ℝ}
    (hlambda : 0 ≤ lambda) (ht : 0 ≤ t) : 0 ≤ adjustableBarrierDisplacement lambda t :=
  div_nonneg (mul_nonneg hlambda ht) logTwoThree_pos.le

theorem adjustableBarrierDisplacement_lt_half {lambda t : ℝ}
    (hlambda : lambda ≤ 1) (ht0 : 0 ≤ t) (htA : t < a0) :
    adjustableBarrierDisplacement lambda t < 1 / 2 := by
  have hlt : lambda * t < a0 :=
    (mul_le_mul_of_nonneg_right hlambda ht0).trans_lt (by simpa using htA)
  rw [show (1 / 2 : ℝ) = a0 / logTwoThree by
    unfold a0; field_simp [ne_of_gt logTwoThree_pos]]
  exact (div_lt_div_iff_of_pos_right logTwoThree_pos).2 hlt

theorem three_rpow_adjustableBarrierHeight (lambda t : ℝ) (M : ℕ) :
    (3 : ℝ) ^ adjustableBarrierHeight lambda t M = (2 : ℝ) ^ (lambda * t * (M : ℝ)) := by
  rw [three_rpow_eq_two_rpow_logTwoThree]; congr 1
  unfold adjustableBarrierHeight; field_simp [ne_of_gt logTwoThree_pos]

theorem three_rpow_adjustableBarrierHeight_sq (lambda t : ℝ) (M : ℕ) :
    (3 : ℝ) ^ adjustableBarrierHeight lambda t M *
        (3 : ℝ) ^ adjustableBarrierHeight lambda t M =
      (2 : ℝ) ^ (2 * lambda * t * (M : ℝ)) := by
  rw [three_rpow_adjustableBarrierHeight, ← Real.rpow_add (by norm_num)]; congr 1; ring

theorem adjustableBarrier_phase {lambda t : ℝ} {M n : ℕ}
    (hlambda1 : lambda ≤ 1) (ht : 0 ≤ t) (hnShell : n ∈ dyadicShell M) :
    (3 : ℝ) ^ adjustableBarrierHeight lambda t M ≤ (n : ℝ) ^ t := by
  have hnLower : (2 : ℝ) ^ M ≤ n := by exact_mod_cast (mem_dyadicShell.mp hnShell).1
  rw [three_rpow_adjustableBarrierHeight]
  calc
    (2 : ℝ) ^ (lambda * t * (M : ℝ)) ≤ (2 : ℝ) ^ (t * (M : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_right hlambda1 ht) (Nat.cast_nonneg M))
    _ = ((2 : ℝ) ^ M) ^ t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    _ ≤ (n : ℝ) ^ t := Real.rpow_le_rpow (by positivity) hnLower ht

theorem adjustableBarrier_phase_two {lambda t : ℝ} {M n : ℕ}
    (ht : 0 ≤ t) (hstartup : 1 ≤ (1 - lambda) * t * (M : ℝ)) (hnShell : n ∈ dyadicShell M) :
    2 * (3 : ℝ) ^ adjustableBarrierHeight lambda t M ≤ (n : ℝ) ^ t := by
  have hnLower : (2 : ℝ) ^ M ≤ n := by exact_mod_cast (mem_dyadicShell.mp hnShell).1
  rw [three_rpow_adjustableBarrierHeight]
  calc
    2 * (2 : ℝ) ^ (lambda * t * (M : ℝ)) = (2 : ℝ) ^ (1 + lambda * t * (M : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ ≤ (2 : ℝ) ^ (t * (M : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = ((2 : ℝ) ^ M) ^ t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    _ ≤ (n : ℝ) ^ t := Real.rpow_le_rpow (by positivity) hnLower ht

/-- Odd-`c` affine-correction absorption under the exact linear-in-`c` startup inequality. -/
theorem adjustableBarrier_correction_absorb_c {c : ℕ} {lambda t : ℝ} {M n k : ℕ}
    (ht : 0 ≤ t) (hkM : k ≤ M) (hnShell : n ∈ dyadicShell M)
    (hstartup : 2 * (c : ℝ) * (2 + Real.sqrt 3) ≤
      (2 : ℝ) ^ ((a0 + t - 2 * lambda * t) * (M : ℝ))) :
    2 * ((c : ℝ) * (2 + Real.sqrt 3) * (3 : ℝ) ^ adjustableBarrierHeight lambda t M *
        (3 : ℝ) ^ adjustableBarrierHeight lambda t M) ≤
      centralOrbitScale k * (n : ℝ) ^ (1 + t) := by
  have hnLowerNat : 2 ^ M ≤ n := (mem_dyadicShell.mp hnShell).1
  have hnLower : (2 : ℝ) ^ M ≤ n := by exact_mod_cast hnLowerNat
  have hnPos : (0 : ℝ) < n := by
    exact_mod_cast lt_of_lt_of_le (pow_pos (by omega) M) hnLowerNat
  have hleft :
      2 * ((c : ℝ) * (2 + Real.sqrt 3) * (3 : ℝ) ^ adjustableBarrierHeight lambda t M *
          (3 : ℝ) ^ adjustableBarrierHeight lambda t M) ≤
        (2 : ℝ) ^ ((a0 + t) * (M : ℝ)) := by
    calc
      _ = (2 * (c : ℝ) * (2 + Real.sqrt 3)) * (2 : ℝ) ^ (2 * lambda * t * (M : ℝ)) := by
        rw [← three_rpow_adjustableBarrierHeight_sq lambda t M]; ring
      _ ≤ (2 : ℝ) ^ ((a0 + t - 2 * lambda * t) * (M : ℝ)) *
          (2 : ℝ) ^ (2 * lambda * t * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hstartup (by positivity)
      _ = (2 : ℝ) ^ ((a0 + t) * (M : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hbase : (2 : ℝ) ^ ((a0 + t) * (M : ℝ)) ≤ (n : ℝ) ^ (a0 + t) := by
    rw [show (2 : ℝ) ^ ((a0 + t) * (M : ℝ)) = ((2 : ℝ) ^ M) ^ (a0 + t) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring]
    exact Real.rpow_le_rpow (by positivity) hnLower (add_nonneg a0_pos.le ht)
  have hscale : (n : ℝ) ^ (a0 + t) ≤ centralOrbitScale k * (n : ℝ) ^ (1 + t) := by
    rw [show a0 + t = -driftGap + (1 + t) by unfold driftGap; ring, Real.rpow_add hnPos]
    exact mul_le_mul_of_nonneg_right (centralOrbitScale_ge_n_rpow_neg_gap hkM hnShell)
      (by positivity)
  exact hleft.trans (hbase.trans hscale)

/-- Complete odd-`c` deterministic two-sided orbit envelope from the adjustable barrier. -/
theorem orbitC_envelope_of_adjustableBarrier {c : ℕ} (hc : c % 2 = 1)
    {lambda t : ℝ} {M n k : ℕ} (hlambda1 : lambda ≤ 1) (ht : 0 ≤ t)
    (hmainStartup : 1 ≤ (1 - lambda) * t * (M : ℝ))
    (hcorrectionStartup : 2 * (c : ℝ) * (2 + Real.sqrt 3) ≤
      (2 : ℝ) ^ ((a0 + t - 2 * lambda * t) * (M : ℝ)))
    (hkM : k ≤ M) (hnShell : n ∈ dyadicShell M)
    (hreg : MaximalParityRegularC c n M (adjustableBarrierHeight lambda t M)) :
    centralOrbitScale k * (n : ℝ) ^ (1 - t) ≤ (orbitC c k n : ℝ) ∧
      (orbitC c k n : ℝ) ≤ centralOrbitScale k * (n : ℝ) ^ (1 + t) := by
  have hnPos : 0 < n := lt_of_lt_of_le (pow_pos (by omega) M) (mem_dyadicShell.mp hnShell).1
  have hb := abs_le.mp (hreg k hkM)
  exact ⟨orbitC_lower_of_fixed_barrier hc hnPos (by linarith [hb.1])
      (adjustableBarrier_phase hlambda1 ht hnShell),
    orbitC_upper_of_fixed_barrier hc hnPos (by linarith [hb.2])
      (adjustableBarrier_phase_two ht hmainStartup hnShell)
      (normalizedCorrectionC_scaled_le_maximal hkM hreg)
      (adjustableBarrier_correction_absorb_c ht hkM hnShell hcorrectionStartup)⟩

/-! ## 4. Odd-`c` Initial-Window Good Set and Eventual Entropy-Sharp Bad Count -/

/-- Odd-`c` initial-window good set `W_{c, t}` across times `k ≤ Nat.log 2 n`. -/
def initialWindowGoodC (c : ℕ) (t : ℝ) : Set ℕ :=
  {n | ∀ k : ℕ, k ≤ Nat.log 2 n →
    centralOrbitScale k * (n : ℝ) ^ (1 - t) ≤ (orbitC c k n : ℝ) ∧
      (orbitC c k n : ℝ) ≤ centralOrbitScale k * (n : ℝ) ^ (1 + t)}

/-- Shell elements failing the two-sided odd-`c` central orbit envelope somewhere in `[0, M]`. -/
def shellInitialWindowBadC (c M : ℕ) (t : ℝ) : Finset ℕ := by
  classical
  exact (dyadicShell M).filter (fun n =>
    ∃ k : ℕ, k ≤ M ∧
      ((orbitC c k n : ℝ) < centralOrbitScale k * (n : ℝ) ^ (1 - t) ∨
        centralOrbitScale k * (n : ℝ) ^ (1 + t) < (orbitC c k n : ℝ)))

theorem eventually_adjustableBarrier_startups_c (c : ℕ)
    {lambda t : ℝ} (hlambda1 : lambda < 1) (ht0 : 0 < t) (htA : t < a0) :
    ∀ᶠ M : ℕ in atTop,
      1 ≤ (1 - lambda) * t * (M : ℝ) ∧
        2 * (c : ℝ) * (2 + Real.sqrt 3) ≤
          (2 : ℝ) ^ ((a0 + t - 2 * lambda * t) * (M : ℝ)) := by
  have hmainGap : 0 < (1 - lambda) * t := mul_pos (sub_pos.mpr hlambda1) ht0
  have hlambdaMul : lambda * t ≤ t := by
    simpa using mul_le_mul_of_nonneg_right hlambda1.le ht0.le
  have hcorrGap : 0 < a0 + t - 2 * lambda * t := by nlinarith
  have hmainTendsto : Tendsto (fun M : ℕ => (1 - lambda) * t * (M : ℝ)) atTop atTop := by
    simpa [mul_assoc] using tendsto_natCast_atTop_atTop.const_mul_atTop hmainGap
  have hcorrTendsto : Tendsto (fun M : ℕ =>
      (2 : ℝ) ^ ((a0 + t - 2 * lambda * t) * (M : ℝ))) atTop atTop := by
    have hlogTendsto := (tendsto_natCast_atTop_atTop.const_mul_atTop hcorrGap).const_mul_atTop
      (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    exact (Real.tendsto_exp_atTop.comp hlogTendsto).congr' (Eventually.of_forall fun M => by
      simp [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)])
  obtain ⟨Mmain, hMmain⟩ := tendsto_atTop_atTop.mp hmainTendsto 1
  obtain ⟨Mcorr, hMcorr⟩ := tendsto_atTop_atTop.mp hcorrTendsto (2 * (c : ℝ) * (2 + Real.sqrt 3))
  filter_upwards [eventually_ge_atTop (max Mmain Mcorr)] with M hM
  exact ⟨hMmain M (le_trans (Nat.le_max_left _ _) hM),
    hMcorr M (le_trans (Nat.le_max_right _ _) hM)⟩

theorem shellInitialWindowBadC_subset_adjustable {c : ℕ} (hc : c % 2 = 1)
    {lambda t : ℝ} {M : ℕ} (hlambda1 : lambda ≤ 1) (ht : 0 ≤ t)
    (hmainStartup : 1 ≤ (1 - lambda) * t * (M : ℝ))
    (hcorrectionStartup : 2 * (c : ℝ) * (2 + Real.sqrt 3) ≤
      (2 : ℝ) ^ ((a0 + t - 2 * lambda * t) * (M : ℝ))) :
    shellInitialWindowBadC c M t ⊆
      shellMaximalParityBadC c M (adjustableBarrierHeight lambda t M) := by
  classical
  intro n hn
  rw [shellInitialWindowBadC, Finset.mem_filter] at hn
  rw [shellMaximalParityBadC, Finset.mem_filter]
  refine ⟨hn.1, fun hreg => ?_⟩
  rcases hn.2 with ⟨k, hkM, hfail⟩
  have henv := orbitC_envelope_of_adjustableBarrier hc hlambda1 ht
    hmainStartup hcorrectionStartup hkM hn.1 hreg
  rcases hfail with hlower | hupper
  · exact (not_lt_of_ge henv.1) hlower
  · exact (not_lt_of_ge henv.2) hupper

theorem card_shellMaximalParityBadC_adjustable_le {c : ℕ} (hc : c % 2 = 1)
    {lambda t : ℝ} (M : ℕ) (hlambda0 : 0 ≤ lambda) (hlambda1 : lambda ≤ 1)
    (ht0 : 0 ≤ t) (htA : t < a0) :
    ((shellMaximalParityBadC c M (adjustableBarrierHeight lambda t M)).card : ℝ) ≤
      (2 : ℝ) ^ (M + 1) *
        Real.exp (-((M : ℝ) * binaryBarrierRate (adjustableBarrierDisplacement lambda t))) := by
  have hraw := card_shellMaximalParityBad_le_binaryEntropy_c hc
    (adjustableBarrierDisplacement lambda t) M
    (adjustableBarrierDisplacement_nonneg hlambda0 ht0)
    (adjustableBarrierDisplacement_lt_half hlambda1 ht0 htA)
  simpa [adjustableBarrierHeight_eq_displacement_mul] using hraw

/-- Entropy-sharp odd-`c` shell bad count whenever both explicit startup inequalities hold. -/
theorem card_shellInitialWindowBad_adjustable_le_c {c : ℕ} (hc : c % 2 = 1)
    {lambda t : ℝ} {M : ℕ} (hlambda0 : 0 ≤ lambda) (hlambda1 : lambda ≤ 1)
    (ht0 : 0 ≤ t) (htA : t < a0)
    (hmainStartup : 1 ≤ (1 - lambda) * t * (M : ℝ))
    (hcorrectionStartup : 2 * (c : ℝ) * (2 + Real.sqrt 3) ≤
      (2 : ℝ) ^ ((a0 + t - 2 * lambda * t) * (M : ℝ))) :
    ((shellInitialWindowBadC c M t).card : ℝ) ≤
      (2 : ℝ) ^ (M + 1) *
        Real.exp (-((M : ℝ) * binaryBarrierRate (adjustableBarrierDisplacement lambda t))) := by
  have hcard : ((shellInitialWindowBadC c M t).card : ℝ) ≤
      ((shellMaximalParityBadC c M (adjustableBarrierHeight lambda t M)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (shellInitialWindowBadC_subset_adjustable hc hlambda1 ht0 hmainStartup hcorrectionStartup)
  exact hcard.trans (card_shellMaximalParityBadC_adjustable_le hc M hlambda0 hlambda1 ht0 htA)

/-- Eventual entropy-sharp odd-`c` shell bad count with universal (`c`-independent) rate. -/
theorem eventually_card_shellInitialWindowBad_adjustable_le_c {c : ℕ} (hc : c % 2 = 1)
    {lambda t : ℝ} (hlambda0 : 0 ≤ lambda) (hlambda1 : lambda < 1)
    (ht0 : 0 < t) (htA : t < a0) :
    ∀ᶠ M : ℕ in atTop,
      ((shellInitialWindowBadC c M t).card : ℝ) ≤
        (2 : ℝ) ^ (M + 1) *
          Real.exp (-((M : ℝ) * binaryBarrierRate (adjustableBarrierDisplacement lambda t))) := by
  filter_upwards [eventually_adjustableBarrier_startups_c c hlambda1 ht0 htA] with M hst
  exact card_shellInitialWindowBad_adjustable_le_c hc hlambda0 hlambda1.le
    ht0.le htA hst.1 hst.2

end

end PostTaoBridge.OddCShaikEnvelopeBase
