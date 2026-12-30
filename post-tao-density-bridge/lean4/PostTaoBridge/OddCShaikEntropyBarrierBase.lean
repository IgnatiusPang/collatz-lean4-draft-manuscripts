/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PostTaoBridge.OddCShaikParityAndAffineBase

/-!
# Odd-`c` Shaik Pruned-Tree Cosh Maximal Barrier & Binary Entropy Tail (`PT-325` Stage 1A, File 2/6)

Standalone, `MeasureTheory`-free, `PT #298`-free formalisation of the `c`-independent pruned-tree
cosh maximal barrier and exact binary relative-entropy rate, connected to every odd-`c` dyadic
shell via `PostTaoBridge.OddCShaikParityAndAffineBase.boolParityEquivC`.

## External Attribution
- Idris Ali Shaik (`FirstPassageLinearTransport`, commit `7239f88`): `Barrier.lean` and
  `EntropyBarrier.lean`.
- Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `collatz-fixed-barrier-power-saving`, tag `r8`).

## Scope & Closure Posture
Stage 1A (File 2 of 6) for `PT-325`. The pruned-tree cosh bound and `binaryBarrierRate` are
completely independent of `c`. Closure posture: `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCShaikEntropyBarrierBase

open scoped BigOperators Real
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCShaikParityAndAffineBase

noncomputable section

/-! ## 1. Pruned-Tree Cosh Maximal Barrier (`c`-Independent) -/

/-- A Boolean parity digit as a centred walk increment in `{-1, 1}`. -/
def boolWalkStep (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp] theorem boolWalkStep_false : boolWalkStep false = -1 := by decide
@[simp] theorem boolWalkStep_true : boolWalkStep true = 1 := by decide

theorem boolWalkStep_finTwo (b : Fin 2) :
    boolWalkStep (finTwoEquiv b) = 2 * (b : ℤ) - 1 := by
  fin_cases b <;> norm_num [boolWalkStep, finTwoEquiv]

/-- Whether an `r`-bit continuation hits the open absolute barrier `a`, including `y`. -/
def hitsBarrierFrom (a : ℝ) : (r : ℕ) → ℤ → (Fin r → Bool) → Prop
  | 0, y, _ => a < |(y : ℝ)|
  | r + 1, y, v =>
      a < |(y : ℝ)| ∨
        hitsBarrierFrom a r (y + boolWalkStep (v 0)) (fun i => v i.succ)

/-- Exact count of `r`-bit continuations from `y` that hit the open barrier `a`. -/
def barrierHitCount (a : ℝ) (r : ℕ) (y : ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (hitsBarrierFrom a r y)).card

theorem hitsBarrierFrom_of_bad {a : ℝ} {r : ℕ} {y : ℤ}
    (hy : a < |(y : ℝ)|) (v : Fin r → Bool) :
    hitsBarrierFrom a r y v := by
  cases r <;> simp [hitsBarrierFrom, hy]

theorem barrierHitCount_of_bad {a : ℝ} {r : ℕ} {y : ℤ}
    (hy : a < |(y : ℝ)|) :
    barrierHitCount a r y = 2 ^ r := by
  classical
  rw [barrierHitCount]
  have hfilter : Finset.univ.filter (hitsBarrierFrom a r y) = Finset.univ :=
    Finset.filter_eq_self.mpr (fun v _ => hitsBarrierFrom_of_bad hy v)
  rw [hfilter]
  simp

/-- On a safe state, expose the first bit of a barrier-hitting continuation. -/
def safeHitSuccEquiv {a : ℝ} {r : ℕ} {y : ℤ} (hy : ¬a < |(y : ℝ)|) :
    {v : Fin (r + 1) → Bool // hitsBarrierFrom a (r + 1) y v} ≃
      Σ b : Bool,
        {w : Fin r → Bool // hitsBarrierFrom a r (y + boolWalkStep b) w} :=
  ((Fin.consEquiv (fun _ : Fin (r + 1) => Bool)).symm.subtypeEquiv (fun v => by
      change
        hitsBarrierFrom a (r + 1) y v ↔
          hitsBarrierFrom a r (y + boolWalkStep (v 0)) (fun i => v i.succ)
      simp [hitsBarrierFrom, hy])).trans
    (Equiv.subtypeProdEquivSigmaSubtype
      (fun b w => hitsBarrierFrom a r (y + boolWalkStep b) w))

theorem barrierHitCount_succ_of_safe {a : ℝ} {r : ℕ} {y : ℤ}
    (hy : ¬a < |(y : ℝ)|) :
    barrierHitCount a (r + 1) y =
      barrierHitCount a r (y - 1) + barrierHitCount a r (y + 1) := by
  classical
  have hc :
      Fintype.card {v : Fin (r + 1) → Bool // hitsBarrierFrom a (r + 1) y v} =
        Fintype.card
          (Σ b : Bool,
            {w : Fin r → Bool // hitsBarrierFrom a r (y + boolWalkStep b) w}) :=
    Fintype.card_congr (safeHitSuccEquiv (r := r) hy)
  simpa [barrierHitCount, Fintype.card_subtype, Fintype.card_sigma,
    Fintype.sum_bool, sub_eq_add_neg, add_comm] using hc

theorem cosh_int_children (θ : ℝ) (y : ℤ) :
    Real.cosh (θ * ((y - 1 : ℤ) : ℝ)) + Real.cosh (θ * ((y + 1 : ℤ) : ℝ)) =
      2 * Real.cosh (θ * (y : ℝ)) * Real.cosh θ := by
  rw [show θ * ((y - 1 : ℤ) : ℝ) = θ * (y : ℝ) - θ by push_cast; ring]
  rw [show θ * ((y + 1 : ℤ) : ℝ) = θ * (y : ℝ) + θ by push_cast; ring]
  rw [Real.cosh_sub, Real.cosh_add]
  ring

private theorem cosh_barrier_le_position {a θ : ℝ} {y : ℤ}
    (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hy : a < |(y : ℝ)|) :
    Real.cosh (θ * a) ≤ Real.cosh (θ * (y : ℝ)) := by
  rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg hθ, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (le_of_lt hy) hθ

/-- Finite pruned-tree cosh maximal potential (`c`-independent). -/
theorem barrierHitCount_mul_cosh_le
    (a θ : ℝ) (r : ℕ) (y : ℤ) (ha : 0 ≤ a) (hθ : 0 ≤ θ) :
    (barrierHitCount a r y : ℝ) * Real.cosh (θ * a) ≤
      (2 : ℝ) ^ r * Real.cosh (θ * (y : ℝ)) * Real.cosh θ ^ r := by
  induction r generalizing y with
  | zero =>
    by_cases hy : a < |(y : ℝ)|
    · rw [barrierHitCount_of_bad hy]
      simp only [pow_zero, Nat.cast_one, one_mul, mul_one]
      exact cosh_barrier_le_position ha hθ hy
    · simp [barrierHitCount, hitsBarrierFrom, hy, (Real.cosh_pos _).le]
  | succ r ihr =>
    by_cases hy : a < |(y : ℝ)|
    · rw [barrierHitCount_of_bad hy]
      have hcosh := cosh_barrier_le_position ha hθ hy
      have hpow : (1 : ℝ) ≤ Real.cosh θ ^ (r + 1) :=
        one_le_pow₀ (Real.one_le_cosh θ)
      have hcast : ((2 ^ (r + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (r + 1) := by norm_num
      calc
        ((2 ^ (r + 1) : ℕ) : ℝ) * Real.cosh (θ * a)
            ≤ (2 : ℝ) ^ (r + 1) * Real.cosh (θ * (y : ℝ)) := by
              rw [hcast]
              exact mul_le_mul_of_nonneg_left hcosh (by positivity)
        _ ≤ (2 : ℝ) ^ (r + 1) * Real.cosh (θ * (y : ℝ)) *
              Real.cosh θ ^ (r + 1) := by
            have hnn : 0 ≤ (2 : ℝ) ^ (r + 1) * Real.cosh (θ * (y : ℝ)) := by
              positivity
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hnn
    · rw [barrierHitCount_succ_of_safe hy]
      push_cast
      have hminus := ihr (y := y - 1)
      have hplus := ihr (y := y + 1)
      calc
        ((barrierHitCount a r (y - 1) : ℝ) +
              (barrierHitCount a r (y + 1) : ℝ)) * Real.cosh (θ * a) =
            (barrierHitCount a r (y - 1) : ℝ) * Real.cosh (θ * a) +
              (barrierHitCount a r (y + 1) : ℝ) * Real.cosh (θ * a) := by ring
        _ ≤ (2 : ℝ) ^ r * Real.cosh (θ * ((y - 1 : ℤ) : ℝ)) * Real.cosh θ ^ r +
              (2 : ℝ) ^ r * Real.cosh (θ * ((y + 1 : ℤ) : ℝ)) * Real.cosh θ ^ r :=
            add_le_add hminus hplus
        _ = (2 : ℝ) ^ r *
              (Real.cosh (θ * ((y - 1 : ℤ) : ℝ)) +
                Real.cosh (θ * ((y + 1 : ℤ) : ℝ))) * Real.cosh θ ^ r := by ring
        _ = (2 : ℝ) ^ r *
              (2 * Real.cosh (θ * (y : ℝ)) * Real.cosh θ) * Real.cosh θ ^ r := by
            rw [cosh_int_children]
        _ = (2 : ℝ) ^ (r + 1) * Real.cosh (θ * (y : ℝ)) *
              Real.cosh θ ^ (r + 1) := by
            rw [pow_succ, pow_succ]
            ring

/-! ## 2. Quadratic Chernoff Bound and Exact Binary Relative-Entropy Rate -/

theorem barrierHitCount_le_chernoff
    (a θ : ℝ) (r : ℕ) (ha : 0 ≤ a) (hθ : 0 ≤ θ) :
    (barrierHitCount a r 0 : ℝ) ≤
      (2 : ℝ) ^ (r + 1) * Real.exp (((r : ℝ) * θ ^ 2 / 2) - θ * a) := by
  have hpot := barrierHitCount_mul_cosh_le a θ r 0 ha hθ
  have hlower : Real.exp (θ * a) / 2 ≤ Real.cosh (θ * a) := by
    rw [Real.cosh_eq]
    nlinarith [Real.exp_pos (-(θ * a))]
  have hleft :
      (barrierHitCount a r 0 : ℝ) * (Real.exp (θ * a) / 2) ≤
        (barrierHitCount a r 0 : ℝ) * Real.cosh (θ * a) :=
    mul_le_mul_of_nonneg_left hlower (by positivity)
  have hcoshpow : Real.cosh θ ^ r ≤ Real.exp ((r : ℝ) * (θ ^ 2 / 2)) := by
    calc
      Real.cosh θ ^ r ≤ Real.exp (θ ^ 2 / 2) ^ r :=
        pow_le_pow_left₀ (Real.cosh_pos θ).le (Real.cosh_le_exp_half_sq θ) r
      _ = Real.exp ((r : ℝ) * (θ ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
  have hmain :
      (barrierHitCount a r 0 : ℝ) * (Real.exp (θ * a) / 2) ≤
        (2 : ℝ) ^ r * Real.exp ((r : ℝ) * (θ ^ 2 / 2)) := by
    calc
      _ ≤ (barrierHitCount a r 0 : ℝ) * Real.cosh (θ * a) := hleft
      _ ≤ (2 : ℝ) ^ r * Real.cosh (θ * (0 : ℝ)) * Real.cosh θ ^ r := by
        simpa only [Int.cast_zero] using hpot
      _ = (2 : ℝ) ^ r * Real.cosh θ ^ r := by norm_num
      _ ≤ (2 : ℝ) ^ r * Real.exp ((r : ℝ) * (θ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hcoshpow (by positivity)
  have hmul :
      (barrierHitCount a r 0 : ℝ) * Real.exp (θ * a) ≤
        2 * ((2 : ℝ) ^ r * Real.exp ((r : ℝ) * (θ ^ 2 / 2))) := by
    nlinarith
  have hdiv :
      (barrierHitCount a r 0 : ℝ) ≤
        (2 * ((2 : ℝ) ^ r * Real.exp ((r : ℝ) * (θ ^ 2 / 2)))) /
          Real.exp (θ * a) :=
    (le_div_iff₀ (Real.exp_pos (θ * a))).2 (by simpa [mul_comm] using hmul)
  calc
    (barrierHitCount a r 0 : ℝ) ≤
        (2 * ((2 : ℝ) ^ r * Real.exp ((r : ℝ) * (θ ^ 2 / 2)))) /
          Real.exp (θ * a) := hdiv
    _ = (2 : ℝ) ^ (r + 1) * Real.exp (((r : ℝ) * θ ^ 2 / 2) - θ * a) := by
      rw [show (r : ℝ) * (θ ^ 2 / 2) = (r : ℝ) * θ ^ 2 / 2 by ring, Real.exp_sub, pow_succ]
      ring

theorem barrierHitCount_le_exp (h : ℝ) (M : ℕ) (hh : 0 ≤ h) (hM : 0 < M) :
    (barrierHitCount (2 * h) M 0 : ℝ) ≤
      (2 : ℝ) ^ (M + 1) * Real.exp (-(2 * h ^ 2 / (M : ℝ))) := by
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
  have hchernoff :=
    barrierHitCount_le_chernoff (2 * h) (2 * h / (M : ℝ)) M
      (by positivity) (by positivity)
  convert hchernoff using 1
  congr 2
  field_simp
  ring

/-- Exact Legendre rate before optimising the cosh parameter. -/
def booleanLegendreRate (t θ : ℝ) : ℝ :=
  2 * t * θ - Real.log (Real.cosh θ)

/-- Binary relative-entropy rate at displacement `t` from `1 / 2` (`c`-independent). -/
def binaryBarrierRate (t : ℝ) : ℝ :=
  Real.log 2 - Real.binEntropy (1 / 2 + t)

/-- Optimising cosh parameter for displacement `t`. -/
def booleanOptimizer (t : ℝ) : ℝ :=
  (Real.log (1 / 2 + t) - Real.log (1 / 2 - t)) / 2

theorem barrierHitCount_le_exact_cosh
    (a θ : ℝ) (M : ℕ) (ha : 0 ≤ a) (hθ : 0 ≤ θ) :
    (barrierHitCount a M 0 : ℝ) ≤
      (2 : ℝ) ^ (M + 1) *
        Real.exp ((M : ℝ) * Real.log (Real.cosh θ) - θ * a) := by
  have hpot := barrierHitCount_mul_cosh_le a θ M 0 ha hθ
  have hlower : Real.exp (θ * a) / 2 ≤ Real.cosh (θ * a) := by
    rw [Real.cosh_eq]
    nlinarith [Real.exp_pos (-(θ * a))]
  have hleft :
      (barrierHitCount a M 0 : ℝ) * (Real.exp (θ * a) / 2) ≤
        (barrierHitCount a M 0 : ℝ) * Real.cosh (θ * a) :=
    mul_le_mul_of_nonneg_left hlower (by positivity)
  have hcoshpow :
      Real.cosh θ ^ M = Real.exp ((M : ℝ) * Real.log (Real.cosh θ)) := by
    calc
      Real.cosh θ ^ M = Real.exp (Real.log (Real.cosh θ)) ^ M := by
        rw [Real.exp_log (Real.cosh_pos θ)]
      _ = Real.exp ((M : ℝ) * Real.log (Real.cosh θ)) := by
        rw [← Real.exp_nat_mul]
  have hmain :
      (barrierHitCount a M 0 : ℝ) * Real.exp (θ * a) ≤
        2 * ((2 : ℝ) ^ M * Real.exp ((M : ℝ) * Real.log (Real.cosh θ))) := by
    have hhalf :
        (barrierHitCount a M 0 : ℝ) * (Real.exp (θ * a) / 2) ≤
          (2 : ℝ) ^ M * Real.cosh θ ^ M := by
      calc
        _ ≤ (barrierHitCount a M 0 : ℝ) * Real.cosh (θ * a) := hleft
        _ ≤ (2 : ℝ) ^ M * Real.cosh (θ * (0 : ℝ)) * Real.cosh θ ^ M := by
          simpa only [Int.cast_zero] using hpot
        _ = (2 : ℝ) ^ M * Real.cosh θ ^ M := by norm_num
    rw [hcoshpow] at hhalf
    nlinarith
  have hdiv :
      (barrierHitCount a M 0 : ℝ) ≤
        (2 * ((2 : ℝ) ^ M * Real.exp ((M : ℝ) * Real.log (Real.cosh θ)))) /
          Real.exp (θ * a) :=
    (le_div_iff₀ (Real.exp_pos (θ * a))).2 (by simpa [mul_comm] using hmain)
  calc
    (barrierHitCount a M 0 : ℝ) ≤
        (2 * ((2 : ℝ) ^ M * Real.exp ((M : ℝ) * Real.log (Real.cosh θ)))) /
          Real.exp (θ * a) := hdiv
    _ = (2 : ℝ) ^ (M + 1) *
        Real.exp ((M : ℝ) * Real.log (Real.cosh θ) - θ * a) := by
      rw [Real.exp_sub, pow_succ]
      ring

theorem barrierHitCount_le_legendre
    (t θ : ℝ) (M : ℕ) (ht : 0 ≤ t) (hθ : 0 ≤ θ) :
    (barrierHitCount (2 * t * M) M 0 : ℝ) ≤
      (2 : ℝ) ^ (M + 1) * Real.exp (-((M : ℝ) * booleanLegendreRate t θ)) := by
  have hraw := barrierHitCount_le_exact_cosh (2 * t * M) θ M (by positivity) hθ
  convert hraw using 1
  unfold booleanLegendreRate
  congr 2
  ring

theorem booleanOptimizer_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    0 ≤ booleanOptimizer t := by
  have hq : 0 < (1 / 2 : ℝ) - t := by linarith
  have hlog := Real.log_le_log hq (by linarith : (1 / 2 : ℝ) - t ≤ 1 / 2 + t)
  unfold booleanOptimizer
  linarith

theorem exp_booleanOptimizer {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    Real.exp (booleanOptimizer t) =
      Real.sqrt ((1 / 2 + t) / (1 / 2 - t)) := by
  have hq : 0 < (1 / 2 : ℝ) - t := by linarith
  have hp : 0 < (1 / 2 : ℝ) + t := by linarith
  unfold booleanOptimizer
  rw [Real.exp_half, Real.exp_sub, Real.exp_log hp, Real.exp_log hq]

theorem exp_neg_booleanOptimizer {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    Real.exp (-booleanOptimizer t) =
      Real.sqrt ((1 / 2 - t) / (1 / 2 + t)) := by
  have hq : 0 < (1 / 2 : ℝ) - t := by linarith
  have hp : 0 < (1 / 2 : ℝ) + t := by linarith
  rw [show -booleanOptimizer t =
      (Real.log (1 / 2 - t) - Real.log (1 / 2 + t)) / 2 by
        unfold booleanOptimizer; ring]
  rw [Real.exp_half, Real.exp_sub, Real.exp_log hq, Real.exp_log hp]

private theorem sqrt_ratio_average {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    (Real.sqrt (p / q) + Real.sqrt (q / p)) / 2 =
      1 / (2 * Real.sqrt (p * q)) := by
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  rw [Real.sqrt_div hp.le, Real.sqrt_div hq.le, Real.sqrt_mul hp.le]
  field_simp [ne_of_gt hsp, ne_of_gt hsq]
  rw [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le, hpq]

theorem cosh_booleanOptimizer {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    Real.cosh (booleanOptimizer t) =
      1 / (2 * Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) := by
  have hq : 0 < (1 / 2 : ℝ) - t := by linarith
  have hp : 0 < (1 / 2 : ℝ) + t := by linarith
  rw [Real.cosh_eq, exp_booleanOptimizer ht0 ht1, exp_neg_booleanOptimizer ht0 ht1]
  exact sqrt_ratio_average hp hq (by ring)

theorem log_cosh_booleanOptimizer {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    Real.log (Real.cosh (booleanOptimizer t)) =
      -Real.log 2 - (Real.log (1 / 2 + t) + Real.log (1 / 2 - t)) / 2 := by
  have hq : 0 < (1 / 2 : ℝ) - t := by linarith
  have hp : 0 < (1 / 2 : ℝ) + t := by linarith
  have hpq : 0 ≤ ((1 / 2 : ℝ) + t) * (1 / 2 - t) := mul_nonneg hp.le hq.le
  have hsqrt : Real.sqrt (((1 / 2 : ℝ) + t) * (1 / 2 - t)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (mul_pos hp hq))
  rw [cosh_booleanOptimizer ht0 ht1, one_div, Real.log_inv,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hsqrt,
    Real.log_sqrt hpq, Real.log_mul (ne_of_gt hp) (ne_of_gt hq)]
  ring

/-- The optimised Legendre rate equals the binary relative-entropy rate from `1 / 2`. -/
theorem booleanLegendreRate_optimizer {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    booleanLegendreRate t (booleanOptimizer t) = binaryBarrierRate t := by
  rw [booleanLegendreRate, binaryBarrierRate, log_cosh_booleanOptimizer ht0 ht1]
  unfold booleanOptimizer Real.binEntropy
  rw [show 1 - (1 / 2 + t) = 1 / 2 - t by ring, Real.log_inv, Real.log_inv]
  ring

/-- Entropy-sharp two-sided maximal Boolean-walk estimate (`c`-independent). -/
theorem barrierHitCount_le_binaryEntropy
    (t : ℝ) (M : ℕ) (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    (barrierHitCount (2 * t * M) M 0 : ℝ) ≤
      (2 : ℝ) ^ (M + 1) * Real.exp (-((M : ℝ) * binaryBarrierRate t)) := by
  have hraw := barrierHitCount_le_legendre
    t (booleanOptimizer t) M ht0 (booleanOptimizer_nonneg ht0 ht1)
  simpa [booleanLegendreRate_optimizer ht0 ht1] using hraw

/-! ## 3. Odd-`c` Dyadic Shell Transfer via `boolParityEquivC` -/

/-- A predicate on one complete residue block has the same cardinality on `dyadicShell M`. -/
theorem card_dyadicShell_filter_mod_mem
    (M : ℕ) (S : Finset (Fin (2 ^ M))) :
    ((dyadicShell M).filter
      (fun n =>
        (⟨n % (2 ^ M), Nat.mod_lt _ (pow_pos (by omega) _)⟩ : Fin (2 ^ M)) ∈ S)).card =
      S.card := by
  classical
  let q := 2 ^ M
  apply Finset.card_bij
      (fun n hn =>
        (⟨n - q, by
          have hnBounds := mem_dyadicShell.mp (Finset.mem_filter.mp hn).1
          have hupper : n < q + q := by
            dsimp [q]
            simpa [pow_succ, Nat.mul_comm, Nat.two_mul] using hnBounds.2
          omega⟩ : Fin q))
  · intro n hn
    have hnS := (Finset.mem_filter.mp hn).2
    have hnBounds := mem_dyadicShell.mp (Finset.mem_filter.mp hn).1
    have hnEq : q + (n - q) = n := Nat.add_sub_of_le hnBounds.1
    have hupper : n < q + q := by
      dsimp [q]
      simpa [pow_succ, Nat.mul_comm, Nat.two_mul] using hnBounds.2
    have hmod : n % q = n - q := by
      calc
        n % q = (q + (n - q)) % q := by rw [hnEq]
        _ = (n - q) % q := by simp
        _ = n - q := Nat.mod_eq_of_lt (by omega)
    simpa [q, hmod] using hnS
  · intro n hn m hm hnm
    have hnLower := (mem_dyadicShell.mp (Finset.mem_filter.mp hn).1).1
    have hmLower := (mem_dyadicShell.mp (Finset.mem_filter.mp hm).1).1
    have hval : n - q = m - q := congrArg Fin.val hnm
    omega
  · intro x hx
    refine ⟨q + (x : ℕ), ?_, ?_⟩
    · simp only [Finset.mem_filter]
      constructor
      · rw [mem_dyadicShell]
        have hxlt := x.isLt
        dsimp [q] at hxlt ⊢
        rw [pow_succ]
        omega
      · have hmod : (q + (x : ℕ)) % q = (x : ℕ) := by
          simp [Nat.mod_eq_of_lt x.isLt]
        simpa [q, hmod] using hx
    · apply Fin.ext
      simp

/-- Barrier-hitting residues in one complete odd-`c` parity block. -/
def barrierResiduesC (c M : ℕ) (h : ℝ) : Finset (Fin (2 ^ M)) := by
  classical
  exact Finset.univ.filter
    (fun x => hitsBarrierFrom (2 * h) M 0 (boolParityCodeC c M x))

/-- The odd-`c` parity bijection restricted to barrier-hitting residues. -/
def barrierResidueEquivC (c : ℕ) (hc : c % 2 = 1) (M : ℕ) (h : ℝ) :
    {x : Fin (2 ^ M) // hitsBarrierFrom (2 * h) M 0 (boolParityCodeC c M x)} ≃
      {v : Fin M → Bool // hitsBarrierFrom (2 * h) M 0 v} :=
  (boolParityEquivC c hc M).subtypeEquiv (fun x => by
    rw [boolParityEquivC_apply])

theorem card_barrierResiduesC {c : ℕ} (hc : c % 2 = 1) (M : ℕ) (h : ℝ) :
    (barrierResiduesC c M h).card = barrierHitCount (2 * h) M 0 := by
  classical
  have hcEq := Fintype.card_congr (barrierResidueEquivC c hc M h)
  simpa [barrierResiduesC, barrierHitCount, Fintype.card_subtype] using hcEq

/-- Shell points whose odd-`c` shortcut parity word hits the open barrier `2 * h`. -/
def shellBarrierHitC (c M : ℕ) (h : ℝ) : Finset ℕ := by
  classical
  exact (dyadicShell M).filter
    (fun n => hitsBarrierFrom (2 * h) M 0 (boolParityWordC c M n))

theorem card_shellBarrierHitC {c : ℕ} (hc : c % 2 = 1) (M : ℕ) (h : ℝ) :
    (shellBarrierHitC c M h).card = barrierHitCount (2 * h) M 0 := by
  classical
  have heq :
      shellBarrierHitC c M h =
        (dyadicShell M).filter
          (fun n =>
            (⟨n % (2 ^ M), Nat.mod_lt _ (pow_pos (by omega) _)⟩ : Fin (2 ^ M)) ∈
              barrierResiduesC c M h) := by
    ext n
    simp only [shellBarrierHitC, barrierResiduesC, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact and_congr_right (fun _ => by
      rw [boolParityCodeC_eq_word, boolParityWordC_mod hc])
  rw [heq, card_dyadicShell_filter_mod_mem, card_barrierResiduesC hc]

/-- Avoiding the recursive barrier keeps every prefix position inside `[-a, a]`. -/
theorem prefix_position_le_of_not_hitsBarrier_c :
    ∀ {c r n : ℕ} {a : ℝ} {y : ℤ},
      ¬hitsBarrierFrom a r y (boolParityWordC c r n) →
      ∀ H : ℕ, H ≤ r →
        |(y : ℝ) + 2 * oddCountC c n H - H| ≤ a := by
  intro c r
  induction r with
  | zero =>
    intro n a y hsafe H hHr
    have hy : ¬a < |(y : ℝ)| := by simpa [hitsBarrierFrom] using hsafe
    have hH : H = 0 := by omega
    subst H
    simpa using le_of_not_gt hy
  | succ r ihr =>
    intro n a y hsafe H hHr
    have hdecomp :
        ¬a < |(y : ℝ)| ∧
          ¬hitsBarrierFrom a r
            (y + boolWalkStep (boolParityWordC c (r + 1) n 0))
            (boolParityWordC c r (collatzShortcutC c n)) := by
      have hraw :
          ¬a < |(y : ℝ)| ∧
            ¬hitsBarrierFrom a r
              (y + boolWalkStep (boolParityWordC c (r + 1) n 0))
              (fun i => boolParityWordC c (r + 1) n i.succ) := by
        simpa [hitsBarrierFrom] using hsafe
      simpa [boolParityWordC_tail] using hraw
    rcases hdecomp with ⟨hy, htail⟩
    cases H with
    | zero => simpa using le_of_not_gt hy
    | succ H =>
      have hchild := ihr htail H (by omega)
      rw [oddCountC_succ_shift]
      have hstep := boolWalkStep_finTwo (parityBitC c n 0)
      change
        boolWalkStep (boolParityWordC c (r + 1) n 0) =
          2 * ((parityBitC c n 0 : ℕ) : ℤ) - 1 at hstep
      have hstepR :
          (boolWalkStep (boolParityWordC c (r + 1) n 0) : ℝ) =
            2 * ((parityBitC c n 0 : ℕ) : ℝ) - 1 := by
        exact_mod_cast hstep
      convert hchild using 1
      congr 1
      push_cast
      rw [hstepR]
      ring

/-- Two-sided odd-`c` parity regularity at every prefix through `M`. -/
def MaximalParityRegularC (c n M : ℕ) (h : ℝ) : Prop :=
  ∀ H : ℕ, H ≤ M →
    |(oddCountC c n H : ℝ) - (H : ℝ) / 2| ≤ h

theorem maximalParityRegularC_of_not_hitsBarrier {c M n : ℕ} {h : ℝ}
    (hgood : ¬hitsBarrierFrom (2 * h) M 0 (boolParityWordC c M n)) :
    MaximalParityRegularC c n M h := by
  intro H hHM
  have hp := prefix_position_le_of_not_hitsBarrier_c hgood H hHM
  have habs :
      |(2 : ℝ) * ((oddCountC c n H : ℝ) - (H : ℝ) / 2)| ≤ 2 * h := by
    convert hp using 1
    congr 1
    ring
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
  nlinarith

/-- Shell members failing two-sided odd-`c` maximal parity regularity. -/
def shellMaximalParityBadC (c M : ℕ) (h : ℝ) : Finset ℕ := by
  classical
  exact (dyadicShell M).filter (fun n => ¬MaximalParityRegularC c n M h)

theorem shellMaximalParityBadC_subset_hit (c M : ℕ) (h : ℝ) :
    shellMaximalParityBadC c M h ⊆ shellBarrierHitC c M h := by
  classical
  intro n hn
  rw [shellMaximalParityBadC, Finset.mem_filter] at hn
  rw [shellBarrierHitC, Finset.mem_filter]
  refine ⟨hn.1, ?_⟩
  by_contra hnot
  exact hn.2 (maximalParityRegularC_of_not_hitsBarrier hnot)

/-- Quadratic Chernoff shellwise odd-`c` maximal-parity exceptional count. -/
theorem card_shellMaximalParityBad_le_c {c M : ℕ} {h : ℝ}
    (hc : c % 2 = 1) (hh : 0 ≤ h) (hM : 0 < M) :
    ((shellMaximalParityBadC c M h).card : ℝ) ≤
      (2 : ℝ) ^ (M + 1) * Real.exp (-(2 * h ^ 2 / (M : ℝ))) := by
  have hcard :
      ((shellMaximalParityBadC c M h).card : ℝ) ≤
        ((shellBarrierHitC c M h).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (shellMaximalParityBadC_subset_hit c M h)
  rw [card_shellBarrierHitC hc] at hcard
  exact hcard.trans (barrierHitCount_le_exp h M hh hM)

/-- Entropy-sharp shellwise odd-`c` maximal-parity exceptional count (`c`-independent rate). -/
theorem card_shellMaximalParityBad_le_binaryEntropy_c {c : ℕ} (hc : c % 2 = 1)
    (t : ℝ) (M : ℕ) (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    ((shellMaximalParityBadC c M (t * M)).card : ℝ) ≤
      (2 : ℝ) ^ (M + 1) * Real.exp (-((M : ℝ) * binaryBarrierRate t)) := by
  have hcard :
      ((shellMaximalParityBadC c M (t * M)).card : ℝ) ≤
        ((shellBarrierHitC c M (t * M)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (shellMaximalParityBadC_subset_hit c M (t * M))
  rw [card_shellBarrierHitC hc] at hcard
  exact hcard.trans (by
    simpa [mul_assoc] using barrierHitCount_le_binaryEntropy t M ht0 ht1)

end

end PostTaoBridge.OddCShaikEntropyBarrierBase
