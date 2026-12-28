/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import PostTaoBridge.OddCTwoBarrierOvershootBase

/-!
# Finite-Horizon `Geom(1/2)` Two-Barrier Operator & Wald Invariants (`PT #318` Iter Base)

Shared operator and invariant module for `OddCTwoBarrierRuinAndWald` and
`OddCTwoBarrierRuinWaldAndOccupationCore`:

1. **Reusable geometric tail-splitting and summability helpers**:
   `sum_range_add_tail_tsum`, `pow_half_add_split`, `summable_up_char_term`,
   `summable_down_char_term`, and `geom_half_char_and_mean_tsums`.
2. **Exact recursive finite-horizon `Geom(1/2)` two-barrier operator**
   `twoBarrierIter p θ A B K r` over `TwoBarrierStats` (pure `Nat` recursion, zero
   `MeasureTheory`, zero finite `decide` tables).
3. **Exact probability conservation, nonnegativity, discrete log-overshoot brackets, and
   Wald log conservation** `twoBarrierIter_prob_and_wald_invariants` for all `p ≥ 3`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCTwoBarrierIterBase

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCTwoBarrierOvershootBase

/-! ## 1. Reusable Geometric Tail-Splitting and Summability Helpers -/

/-- Exact splitting of `∑' w : ℕ, f (w + 1)` into `1 ≤ v < k` plus tail `v ≥ k`. -/
lemma sum_range_add_tail_tsum {f : ℕ → ℝ} (hf : Summable f) {k : ℕ} (hk : 1 ≤ k) :
    (∑ v ∈ Finset.Ico 1 k, f v) + (∑' w : ℕ, f (k + w)) = ∑' w : ℕ, f (w + 1) := by
  have hshift : Summable (fun w : ℕ => f (w + 1)) := (summable_nat_add_iff 1).mpr hf
  have hsplit := hshift.sum_add_tsum_nat_add (k - 1)
  have hfin : ∑ i ∈ Finset.range (k - 1), f (i + 1) = ∑ v ∈ Finset.Ico 1 k, f v :=
    Finset.sum_bij (fun i _ => i + 1)
      (fun i hi => by simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega)
      (fun _ _ _ _ h => by omega)
      (fun v hv => ⟨v - 1, by simp only [Finset.mem_Ico, Finset.mem_range] at hv ⊢; omega,
        by simp only [Finset.mem_Ico] at hv; omega⟩)
      (fun _ _ => rfl)
  have htail : (fun w : ℕ => f (w + (k - 1) + 1)) = fun w : ℕ => f (k + w) :=
    funext fun w => congrArg f (by omega)
  rw [hfin, htail] at hsplit
  exact hsplit

/-- Clean split of `(1 / 2) ^ (kL + w)` for `1 ≤ kL`. -/
lemma pow_half_add_split {kL w : ℕ} (hk : 1 ≤ kL) :
    (1 / 2 : ℝ) ^ (kL + w) = (1 / 2 : ℝ) ^ (kL - 1) * ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) := by
  rw [one_div_pow, one_div_pow, one_div_mul_one_div, ← pow_add]; congr 2; omega

/-- Summability and closed-form factorization of the upward characteristic series. -/
lemma summable_up_char_term {p : ℕ} (hp3 : 3 ≤ p) {α : ℝ} (hα : 0 < α) :
    Summable (fun w : ℕ => (1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ α) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  set q : ℝ := (2 : ℝ) ^ (-(α + 1))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := by
    dsimp [q]
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : -(α + 1) < 0)
  have heq : (fun w : ℕ => (1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ α) =
      fun w : ℕ => (p : ℝ) ^ α * q * q ^ w := funext fun w => by
    dsimp [q]
    have hqpow : (2 : ℝ) ^ (-(α + 1)) * ((2 : ℝ) ^ (-(α + 1))) ^ w =
        (2 : ℝ) ^ (-(α + 1) * ((w + 1 : ℕ) : ℝ)) := by
      rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [mul_assoc, hqpow, Real.div_rpow hp_pos.le (by positivity) α,
      one_div_pow, one_div, ← Real.rpow_natCast (2 : ℝ) (w + 1), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    calc (2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ α * (2 : ℝ) ^ (-(((w + 1 : ℕ) : ℝ) * α)))
        = (p : ℝ) ^ α * ((2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(((w + 1 : ℕ) : ℝ) * α))) := by ring
      _ = (p : ℝ) ^ α * (2 : ℝ) ^ (-(α + 1) * ((w + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 2; ring
  rw [heq]
  exact (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _

/-- Summability of the downward characteristic series for `α < 1`. -/
lemma summable_down_char_term {p : ℕ} (hp3 : 3 ≤ p) {α : ℝ} (hα1 : α < 1) :
    Summable (fun w : ℕ => (1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ (-α)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  set q : ℝ := (2 : ℝ) ^ (-(1 - α))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := by
    dsimp [q]
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : -(1 - α) < 0)
  have heq : (fun w : ℕ => (1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ (-α)) =
      fun w : ℕ => (p : ℝ) ^ (-α) * q * q ^ w := funext fun w => by
    dsimp [q]
    have hqpow : (2 : ℝ) ^ (-(1 - α)) * ((2 : ℝ) ^ (-(1 - α))) ^ w =
        (2 : ℝ) ^ (-(1 - α) * ((w + 1 : ℕ) : ℝ)) := by
      rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [mul_assoc, hqpow, Real.div_rpow hp_pos.le (by positivity) (-α),
      one_div_pow, one_div, ← Real.rpow_natCast (2 : ℝ) (w + 1), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    calc (2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ (-α) * (2 : ℝ) ^ (-(((w + 1 : ℕ) : ℝ) * -α)))
        = (p : ℝ) ^ (-α) * ((2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(((w + 1 : ℕ) : ℝ) * -α))) := by ring
      _ = (p : ℝ) ^ (-α) * (2 : ℝ) ^ (-(1 - α) * ((w + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 2; ring
  rw [heq]
  exact (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _

/-- Exact `Geom(1/2)` `tsum` identities: mass `1`, `E[v] = 2`, `phiUp p α`, and `phiDown p α`. -/
lemma geom_half_char_and_mean_tsums {p : ℕ} (hp3 : 3 ≤ p) :
    (∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1)) = 1 ∧
    (∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1) * ((w + 1 : ℕ) : ℝ)) = 2 ∧
    (∀ α : ℝ, 0 < α →
      (∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ α) = phiUp p α) ∧
    (∀ α : ℝ, α < 1 →
      (∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ (-α)) = phiDown p α) ∧
    Summable (fun w : ℕ => (1 / 2 : ℝ) ^ w) ∧
    Summable (fun w : ℕ => (1 / 2 : ℝ) ^ w * (w : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsum1 : Summable (fun w : ℕ => (1 / 2 : ℝ) ^ w) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_log : Summable (fun w : ℕ => (1 / 2 : ℝ) ^ w * (w : ℝ)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable.congr
      fun _ => by ring
  have hm1 : (∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1)) = 1 := by
    simpa [one_div_pow] using geom0_mass_value_and_log_tsum.1
  have hmean : (∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1) * ((w + 1 : ℕ) : ℝ)) = 2 := by
    have hs_b : Summable (fun w : ℕ => (1 : ℝ) / (2 : ℝ) ^ (w + 1)) := by
      simpa [one_div_pow] using (summable_nat_add_iff 1).mpr hsum1
    have hs_tot : Summable (fun w : ℕ => (1 / 2 : ℝ) ^ (w + 1) * ((w + 1 : ℕ) : ℝ)) :=
      (summable_nat_add_iff 1).mpr hsum_log
    have hs_a : Summable (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ)) :=
      (hs_tot.sub hs_b).congr fun w => by rw [one_div_pow]; push_cast; ring
    have hsplit : (fun w : ℕ => (1 / 2 : ℝ) ^ (w + 1) * ((w + 1 : ℕ) : ℝ)) =
        fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ) + (1 : ℝ) / (2 : ℝ) ^ (w + 1) :=
      funext fun w => by rw [one_div_pow]; push_cast; ring
    rw [hsplit, hs_a.tsum_add hs_b, geom0_mass_value_and_log_tsum.2.2,
      geom0_mass_value_and_log_tsum.1]
    norm_num
  have hup : ∀ α : ℝ, 0 < α →
      (∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ α) = phiUp p α := by
    intro α hα
    set q : ℝ := (2 : ℝ) ^ (-(α + 1))
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt1 : q < 1 := by
      dsimp [q]
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : -(α + 1) < 0)
    have hterm : ∀ w : ℕ, (1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ α =
        (p : ℝ) ^ α * q * q ^ w := fun w => by
      dsimp [q]
      have hqpow : (2 : ℝ) ^ (-(α + 1)) * ((2 : ℝ) ^ (-(α + 1))) ^ w =
          (2 : ℝ) ^ (-(α + 1) * ((w + 1 : ℕ) : ℝ)) := by
        rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [mul_assoc, hqpow, Real.div_rpow hp_pos.le (by positivity) α,
        one_div_pow, one_div, ← Real.rpow_natCast (2 : ℝ) (w + 1), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_neg (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
      calc (2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ α * (2 : ℝ) ^ (-(((w + 1 : ℕ) : ℝ) * α)))
          = (p : ℝ) ^ α * ((2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(((w + 1 : ℕ) : ℝ) * α))) := by ring
        _ = (p : ℝ) ^ α * (2 : ℝ) ^ (-(α + 1) * ((w + 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 2; ring
    rw [funext hterm, tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
    unfold phiUp
    have hmul : q * (2 : ℝ) ^ (α + 1) = 1 := by
      dsimp [q]; rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    have hden_ne : (2 : ℝ) ^ (α + 1) - 1 ≠ 0 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (α + 1) := by
        simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (by linarith : (0 : ℝ) < α + 1)
      linarith
    have hq_inv : q * (1 - q)⁻¹ = 1 / ((2 : ℝ) ^ (α + 1) - 1) := by
      field_simp [show 1 - q ≠ 0 by linarith, hden_ne]; linarith
    rw [mul_assoc, hq_inv, mul_one_div]
  have hdn : ∀ α : ℝ, α < 1 →
      (∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ (-α)) = phiDown p α := by
    intro α hα1
    set q : ℝ := (2 : ℝ) ^ (-(1 - α))
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt1 : q < 1 := by
      dsimp [q]
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : -(1 - α) < 0)
    have hterm : ∀ w : ℕ, (1 / 2 : ℝ) ^ (w + 1) * ((p : ℝ) / (2 : ℝ) ^ (w + 1)) ^ (-α) =
        (p : ℝ) ^ (-α) * q * q ^ w := fun w => by
      dsimp [q]
      have hqpow : (2 : ℝ) ^ (-(1 - α)) * ((2 : ℝ) ^ (-(1 - α))) ^ w =
          (2 : ℝ) ^ (-(1 - α) * ((w + 1 : ℕ) : ℝ)) := by
        rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [mul_assoc, hqpow, Real.div_rpow hp_pos.le (by positivity) (-α),
        one_div_pow, one_div, ← Real.rpow_natCast (2 : ℝ) (w + 1), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_neg (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
      calc (2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ (-α) * (2 : ℝ) ^ (-(((w + 1 : ℕ) : ℝ) * -α)))
          = (p : ℝ) ^ (-α) * ((2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(((w + 1 : ℕ) : ℝ) * -α))) := by ring
        _ = (p : ℝ) ^ (-α) * (2 : ℝ) ^ (-(1 - α) * ((w + 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 2; ring
    rw [funext hterm, tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
    unfold phiDown
    have hmul : q * (2 : ℝ) ^ (1 - α) = 1 := by
      dsimp [q]; rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    have hden_ne : (2 : ℝ) ^ (1 - α) - 1 ≠ 0 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (1 - α) := by
        simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (by linarith : (0 : ℝ) < 1 - α)
      linarith
    have hq_inv : q * (1 - q)⁻¹ = 1 / ((2 : ℝ) ^ (1 - α) - 1) := by
      field_simp [show 1 - q ≠ 0 by linarith, hden_ne]; linarith
    rw [mul_assoc, hq_inv, mul_one_div]
  exact ⟨hm1, hmean, hup, hdn, hsum1, hsum_log⟩

/-- Split `Icc 1 kH ∪ Ico (kH + 1) kL = Ico 1 kL` for `kH < kL`. -/
lemma Icc_union_Ico_eq_Ico {kH kL : ℕ} (h : kH < kL) (f : ℕ → ℝ) :
    (∑ v ∈ Finset.Icc 1 kH, f v) + (∑ v ∈ Finset.Ico (kH + 1) kL, f v) =
      ∑ v ∈ Finset.Ico 1 kL, f v := by
  have hdisj : Disjoint (Finset.Icc 1 kH) (Finset.Ico (kH + 1) kL) :=
    Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
  rw [← Finset.sum_union hdisj]
  congr 1; ext v; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega

/-- Exact tail weight sum `∑' w : ℕ, (1 / 2) ^ (kL + w) = (1 / 2) ^ (kL - 1)` for `1 ≤ kL`. -/
lemma tail_weight_sum {kL : ℕ} (hk : 1 ≤ kL) :
    (∑' w : ℕ, (1 / 2 : ℝ) ^ (kL + w)) = (1 / 2 : ℝ) ^ (kL - 1) := by
  have heq : (fun w : ℕ => (1 / 2 : ℝ) ^ (kL + w)) =
      fun w : ℕ => (1 / 2 : ℝ) ^ (kL - 1) * (1 / 2 : ℝ) ^ (w + 1) := funext fun w => by
    rw [← pow_add]; congr 1; omega
  rw [heq, tsum_mul_left, (geom_half_char_and_mean_tsums (p := 3) (by decide)).1, mul_one]

/-! ## 2. Exact Finite-Horizon `Geom(1/2)` Two-Barrier Exit Operator -/

/-- Exact stopped two-barrier exit statistics over horizon `K`. -/
structure TwoBarrierStats where
  pA : ℝ
  pB : ℝ
  q : ℝ
  sumRA : ℝ
  sumRB : ℝ
  sumRRem : ℝ
  sumMA : ℝ
  sumMB : ℝ
  sumMRem : ℝ
  sumLogA : ℝ
  sumLogB : ℝ
  sumLogRem : ℝ
  eTau : ℝ

/-- Exact recursive finite-horizon `Geom(1/2)` two-barrier operator on `(A, B)` starting at `r`. -/
noncomputable def twoBarrierIter (p : ℕ) (θ A B : ℝ) : ℕ → ℝ → TwoBarrierStats
  | 0, r =>
      { pA := 0, pB := 0, q := 1
        sumRA := 0, sumRB := 0, sumRRem := r
        sumMA := 0, sumMB := 0, sumMRem := r ^ (-θ)
        sumLogA := 0, sumLogB := 0, sumLogRem := Real.logb 2 r
        eTau := 0 }
  | K + 1, r =>
      let kL := kLo p r A
      let kH := kHiNat p r B
      let wA := (1 / 2 : ℝ) ^ (kL - 1)
      let r0 := r * (p : ℝ) / (2 : ℝ) ^ kL
      let up := Finset.Icc 1 kH
      let act := Finset.Ico (kH + 1) kL
      let step := fun v : ℕ => twoBarrierIter p θ A B K (r * (p : ℝ) / (2 : ℝ) ^ v)
      { pA := wA + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pA
        pB := (∑ v ∈ up, (1 / 2 : ℝ) ^ v) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pB
        q := ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q
        sumRA := wA * ((2 / 3 : ℝ) * r0) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRA
        sumRB := (∑ v ∈ up, (1 / 2 : ℝ) ^ v * (r * (p : ℝ) / (2 : ℝ) ^ v)) +
          ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRB
        sumRRem := ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumRRem
        sumMA := wA * (r0 ^ (-θ) * ((p : ℝ) / 2) ^ θ) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMA
        sumMB := (∑ v ∈ up, (1 / 2 : ℝ) ^ v * (r * (p : ℝ) / (2 : ℝ) ^ v) ^ (-θ)) +
          ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMB
        sumMRem := ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumMRem
        sumLogA := wA * (Real.logb 2 r0 - 1) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogA
        sumLogB := (∑ v ∈ up, (1 / 2 : ℝ) ^ v * Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ v)) +
          ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogB
        sumLogRem := ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogRem
        eTau := 1 + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).eTau }

/-! ## 3. Probability Conservation & Exact Wald Log Conservation -/

/-- Exact probability conservation, nonnegativity, and Wald log conservation for all `p ≥ 3`. -/
theorem twoBarrierIter_prob_and_wald_invariants {p : ℕ} (hp3 : 3 ≤ p) (θ : ℝ)
    {A B : ℝ} (hA : 0 < A) (_hAB : A < B) :
    ∀ (K : ℕ) (r : ℝ), A < r → r < B →
      let st := twoBarrierIter p θ A B K r
      0 ≤ st.pA ∧ 0 ≤ st.pB ∧ 0 ≤ st.q ∧ 0 ≤ st.eTau ∧
      st.pA + st.pB + st.q = 1 ∧
      (-Real.logb 2 (1 / A) - 2) * st.pA ≤ st.sumLogA ∧
      st.sumLogA ≤ (-Real.logb 2 (1 / A) - 1) * st.pA ∧
      Real.logb 2 B * st.pB ≤ st.sumLogB ∧
      st.sumLogB ≤ (Real.logb 2 B + Real.logb 2 ((p : ℝ) / 2)) * st.pB ∧
      Real.logb 2 A * st.q ≤ st.sumLogRem ∧
      st.sumLogRem ≤ Real.logb 2 B * st.q ∧
      st.sumLogA + st.sumLogB + st.sumLogRem = Real.logb 2 r + (Real.logb 2 (p : ℝ) - 2) * st.eTau := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogA_eq : -Real.logb 2 (1 / A) = Real.logb 2 A := by
    rw [one_div, Real.logb_inv, neg_neg]
  have hg := geom_half_char_and_mean_tsums hp3
  intro K
  induction K with
  | zero =>
      intro r hAr hrB
      simp only [twoBarrierIter]
      refine ⟨le_rfl, le_rfl, zero_le_one, le_rfl, by ring,
        by simp, by simp, by simp, by simp, ?_, ?_, by ring⟩
      · simpa using Real.logb_le_logb_of_le (by norm_num) hA hAr.le
      · simpa using Real.logb_le_logb_of_le (by norm_num) (by linarith) hrB.le
  | succ K ih =>
      intro r hAr hrB
      have hr_pos : 0 < r := lt_trans hA hAr
      have hB_pos : 0 < B := lt_trans hr_pos hrB
      set kL := kLo p r A
      set kH := kHiNat p r B
      set wA := (1 / 2 : ℝ) ^ (kL - 1)
      set r0 := r * (p : ℝ) / (2 : ℝ) ^ kL
      set up := Finset.Icc 1 kH
      set act := Finset.Ico (kH + 1) kL
      set step := fun v : ℕ => twoBarrierIter p θ A B K (r * (p : ℝ) / (2 : ℝ) ^ v)
      have hkL_spec := kLo_spec hp3 hA hAr
      have hkH_lt : kH < kL := kHiNat_lt_kLo hp3 hA hAr hrB
      have hact_mem : ∀ v ∈ act, A < r * (p : ℝ) / (2 : ℝ) ^ v ∧ r * (p : ℝ) / (2 : ℝ) ^ v < B := by
        intro v hv
        obtain ⟨hv1, hv2⟩ := Finset.mem_Ico.mp hv
        refine ⟨hkL_spec.2.2.2.1 v (by omega) hv2, ?_⟩
        by_contra hge; push Not at hge
        have hle := (kHiNat_spec hr_pos hB_pos hp3 v (by omega)).mp hge
        omega
      have hup_mem : ∀ v ∈ up, B ≤ r * (p : ℝ) / (2 : ℝ) ^ v ∧
          r * (p : ℝ) / (2 : ℝ) ^ v < ((p : ℝ) / 2) * B := fun v hv => by
        obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
        have hbd := upward_overshoot_bounds hp3 hv1 hB_pos hrB
          ((kHiNat_spec hr_pos hB_pos hp3 v hv1).mpr hv2)
        exact ⟨hbd.1, hbd.2.1⟩
      have hih_v := fun v (hv : v ∈ act) => ih _ (hact_mem v hv).1 (hact_mem v hv).2
      have hmass_tot : wA + (∑ v ∈ up, (1 / 2 : ℝ) ^ v) + (∑ v ∈ act, (1 / 2 : ℝ) ^ v) = 1 := by
        have h1 := Icc_union_Ico_eq_Ico hkH_lt (fun v => (1 / 2 : ℝ) ^ v)
        have h2 := sum_range_add_tail_tsum (f := fun v => (1 / 2 : ℝ) ^ v)
          hg.2.2.2.2.1 (k := kL) (by omega)
        rw [tail_weight_sum (by omega), hg.1] at h2
        linarith
      have hprob_sum : (twoBarrierIter p θ A B (K + 1) r).pA +
          (twoBarrierIter p θ A B (K + 1) r).pB + (twoBarrierIter p θ A B (K + 1) r).q = 1 := by
        change (wA + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pA) +
          ((∑ v ∈ up, (1 / 2 : ℝ) ^ v) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pB) +
          (∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q) = 1
        have hact_s : ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pA +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pB +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q = ∑ v ∈ act, (1 / 2 : ℝ) ^ v := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v hv => ?_
          have h := (hih_v v hv).2.2.2.2.1
          calc _ = (1 / 2 : ℝ) ^ v * ((step v).pA + (step v).pB + (step v).q) := by ring
            _ = (1 / 2 : ℝ) ^ v * 1 := by rw [h]
            _ = _ := mul_one _
        linarith
      have hr0_log : Real.logb 2 A - 2 ≤ Real.logb 2 r0 - 1 ∧ Real.logb 2 r0 - 1 ≤ Real.logb 2 A - 1 := by
        have hlog_bd := (downward_overshoot_brackets hA hAr).2.2 p hp3
        have hr0_pos : 0 < r0 := by dsimp [r0]; linarith [hkL_spec.2.2.1]
        have h1 : Real.logb 2 (1 / (r0 / A)) = Real.logb 2 A - Real.logb 2 r0 := by
          rw [one_div_div, Real.logb_div hA.ne' hr0_pos.ne']
        have h2 := hlog_bd.1; have h3 := hlog_bd.2
        change 1 ≤ Real.logb 2 (1 / (r0 / A)) + 1 at h2
        change Real.logb 2 (1 / (r0 / A)) + 1 < 2 at h3
        rw [h1] at h2 h3; exact ⟨by linarith, by linarith⟩
      have hlog_id : (twoBarrierIter p θ A B (K + 1) r).sumLogA +
          (twoBarrierIter p θ A B (K + 1) r).sumLogB +
          (twoBarrierIter p θ A B (K + 1) r).sumLogRem =
          Real.logb 2 r + (Real.logb 2 (p : ℝ) - 2) * (twoBarrierIter p θ A B (K + 1) r).eTau := by
        change (wA * (Real.logb 2 r0 - 1) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogA) +
          ((∑ v ∈ up, (1 / 2 : ℝ) ^ v * Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ v)) +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogB) +
          (∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogRem) =
          Real.logb 2 r + (Real.logb 2 (p : ℝ) - 2) *
            (1 + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).eTau)
        have hact_l : ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogA +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogB +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogRem =
            (∑ v ∈ act, (1 / 2 : ℝ) ^ v * Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ v)) +
            (Real.logb 2 (p : ℝ) - 2) * (∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).eTau) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v hv => ?_
          have h := (hih_v v hv).2.2.2.2.2.2.2.2.2.2.2
          calc _ = (1 / 2 : ℝ) ^ v * ((step v).sumLogA + (step v).sumLogB + (step v).sumLogRem) := by ring
            _ = (1 / 2 : ℝ) ^ v * (Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ v) +
                  (Real.logb 2 (p : ℝ) - 2) * (step v).eTau) := by rw [h]
            _ = _ := by ring
        have htail_l : (∑' w : ℕ, (1 / 2 : ℝ) ^ (kL + w) *
            Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ (kL + w))) = wA * (Real.logb 2 r0 - 1) := by
          have heq_t : (fun w : ℕ => (1 / 2 : ℝ) ^ (kL + w) *
                Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ (kL + w))) =
              fun w : ℕ => wA * ((1 : ℝ) / (2 : ℝ) ^ (w + 1) * Real.logb 2 r0 -
                (1 : ℝ) / (2 : ℝ) ^ (w + 1) * (w : ℝ)) := funext fun w => by
            have hlog_w : Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ (kL + w)) = Real.logb 2 r0 - (w : ℝ) := by
              rw [pow_add, ← div_div, Real.logb_div (by positivity) (by positivity),
                Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
            rw [hlog_w, pow_half_add_split (by omega)]; ring
          have hs1 : Summable (fun w : ℕ => (1 : ℝ) / (2 : ℝ) ^ (w + 1) * Real.logb 2 r0) :=
            (((summable_nat_add_iff 1).mpr hg.2.2.2.2.1).mul_right (Real.logb 2 r0)).congr
              fun _ => by rw [one_div_pow]
          have hs2 : Summable (fun w : ℕ => (1 : ℝ) / (2 : ℝ) ^ (w + 1) * (w : ℝ)) :=
            (((summable_nat_add_iff 1).mpr hg.2.2.2.2.2).sub
              ((summable_nat_add_iff 1).mpr hg.2.2.2.2.1)).congr
              fun _ => by rw [one_div_pow]; push_cast; ring
          rw [heq_t, tsum_mul_left, hs1.tsum_sub hs2, tsum_mul_right,
            geom0_mass_value_and_log_tsum.1, geom0_mass_value_and_log_tsum.2.2]
          ring
        have hstep_full : (∑' w : ℕ, (1 / 2 : ℝ) ^ (w + 1) *
            Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ (w + 1))) =
            Real.logb 2 r + (Real.logb 2 (p : ℝ) - 2) := by
          have heq_f : (fun w : ℕ => (1 / 2 : ℝ) ^ (w + 1) *
                Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ (w + 1))) =
              fun w : ℕ => (1 / 2 : ℝ) ^ (w + 1) * Real.logb 2 (r * (p : ℝ)) -
                (1 / 2 : ℝ) ^ (w + 1) * ((w + 1 : ℕ) : ℝ) := funext fun w => by
            rw [Real.logb_div (mul_pos hr_pos hp_pos).ne' (by positivity),
              Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; ring
          have hs1 : Summable (fun w : ℕ => (1 / 2 : ℝ) ^ (w + 1) * Real.logb 2 (r * (p : ℝ))) :=
            ((summable_nat_add_iff 1).mpr hg.2.2.2.2.1).mul_right _
          have hs2 : Summable (fun w : ℕ => (1 / 2 : ℝ) ^ (w + 1) * ((w + 1 : ℕ) : ℝ)) :=
            (summable_nat_add_iff 1).mpr hg.2.2.2.2.2
          rw [heq_f, hs1.tsum_sub hs2, tsum_mul_right, hg.1, hg.2.1,
            one_mul, Real.logb_mul hr_pos.ne' hp_pos.ne']
          ring
        have hs_full : Summable (fun v : ℕ => (1 / 2 : ℝ) ^ v * Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ v)) := by
          have heq_s : (fun v : ℕ => (1 / 2 : ℝ) ^ v * Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ v)) =
              fun v : ℕ => (1 / 2 : ℝ) ^ v * Real.logb 2 (r * (p : ℝ)) - (1 / 2 : ℝ) ^ v * (v : ℝ) :=
            funext fun v => by
              rw [Real.logb_div (mul_pos hr_pos hp_pos).ne' (by positivity),
                Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; ring
          rw [heq_s]
          exact (hg.2.2.2.2.1.mul_right _).sub hg.2.2.2.2.2
        have hsplit := sum_range_add_tail_tsum hs_full (k := kL) (by omega)
        have hunion := Icc_union_Ico_eq_Ico hkH_lt
          (fun v => (1 / 2 : ℝ) ^ v * Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ v))
        linarith
      refine ⟨?_, ?_, ?_, ?_, hprob_sum, ?_, ?_, ?_, ?_, ?_, ?_, hlog_id⟩
      · exact add_nonneg (by positivity) (Finset.sum_nonneg fun v hv =>
          mul_nonneg (by positivity) (hih_v v hv).1)
      · exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
          (Finset.sum_nonneg fun v hv => mul_nonneg (by positivity) (hih_v v hv).2.1)
      · exact Finset.sum_nonneg fun v hv => mul_nonneg (by positivity) (hih_v v hv).2.2.1
      · exact add_nonneg zero_le_one (Finset.sum_nonneg fun v hv =>
          mul_nonneg (by positivity) (hih_v v hv).2.2.2.1)
      · rw [hlogA_eq]
        change (Real.logb 2 A - 2) * (wA + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pA) ≤
          wA * (Real.logb 2 r0 - 1) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogA
        rw [mul_add, Finset.mul_sum]
        refine add_le_add (by nlinarith [show (0 : ℝ) ≤ wA by positivity, hr0_log.1])
          (Finset.sum_le_sum fun v hv => by
            have h := (hih_v v hv).2.2.2.2.2.1; rw [hlogA_eq] at h
            calc (Real.logb 2 A - 2) * ((1 / 2 : ℝ) ^ v * (step v).pA)
                = (1 / 2 : ℝ) ^ v * ((Real.logb 2 A - 2) * (step v).pA) := by ring
              _ ≤ (1 / 2 : ℝ) ^ v * (step v).sumLogA := mul_le_mul_of_nonneg_left h (by positivity))
      · rw [hlogA_eq]
        change wA * (Real.logb 2 r0 - 1) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogA ≤
          (Real.logb 2 A - 1) * (wA + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pA)
        rw [mul_add, Finset.mul_sum]
        refine add_le_add (by nlinarith [show (0 : ℝ) ≤ wA by positivity, hr0_log.2])
          (Finset.sum_le_sum fun v hv => by
            have h := (hih_v v hv).2.2.2.2.2.2.1; rw [hlogA_eq] at h
            calc (1 / 2 : ℝ) ^ v * (step v).sumLogA
                ≤ (1 / 2 : ℝ) ^ v * ((Real.logb 2 A - 1) * (step v).pA) :=
                  mul_le_mul_of_nonneg_left h (by positivity)
              _ = (Real.logb 2 A - 1) * ((1 / 2 : ℝ) ^ v * (step v).pA) := by ring)
      · change Real.logb 2 B * ((∑ v ∈ up, (1 / 2 : ℝ) ^ v) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pB) ≤
          (∑ v ∈ up, (1 / 2 : ℝ) ^ v * Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ v)) +
          ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogB
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv => ?_)
        · have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hB_pos (hup_mem v hv).1
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hl (by positivity)
        · have h := (hih_v v hv).2.2.2.2.2.2.2.1
          calc Real.logb 2 B * ((1 / 2 : ℝ) ^ v * (step v).pB)
              = (1 / 2 : ℝ) ^ v * (Real.logb 2 B * (step v).pB) := by ring
            _ ≤ (1 / 2 : ℝ) ^ v * (step v).sumLogB := mul_le_mul_of_nonneg_left h (by positivity)
      · change (∑ v ∈ up, (1 / 2 : ℝ) ^ v * Real.logb 2 (r * (p : ℝ) / (2 : ℝ) ^ v)) +
            ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogB ≤
          (Real.logb 2 B + Real.logb 2 ((p : ℝ) / 2)) *
            ((∑ v ∈ up, (1 / 2 : ℝ) ^ v) + ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).pB)
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv => ?_)
        · have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
            (lt_of_lt_of_le hB_pos (hup_mem v hv).1) (hup_mem v hv).2.le
          rw [Real.logb_mul (div_pos hp_pos (by norm_num)).ne' hB_pos.ne', add_comm] at hl
          rw [mul_comm ((Real.logb 2 B + _))]; exact mul_le_mul_of_nonneg_left hl (by positivity)
        · have h := (hih_v v hv).2.2.2.2.2.2.2.2.1
          calc (1 / 2 : ℝ) ^ v * (step v).sumLogB
              ≤ (1 / 2 : ℝ) ^ v * ((Real.logb 2 B + Real.logb 2 ((p : ℝ) / 2)) * (step v).pB) :=
                mul_le_mul_of_nonneg_left h (by positivity)
            _ = (Real.logb 2 B + Real.logb 2 ((p : ℝ) / 2)) * ((1 / 2 : ℝ) ^ v * (step v).pB) := by ring
      · change Real.logb 2 A * (∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q) ≤
          ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogRem
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v hv => ?_
        have h := (hih_v v hv).2.2.2.2.2.2.2.2.2.1
        have hw : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v := by positivity
        calc Real.logb 2 A * ((1 / 2 : ℝ) ^ v * (step v).q)
            = (1 / 2 : ℝ) ^ v * (Real.logb 2 A * (step v).q) := by ring
          _ ≤ (1 / 2 : ℝ) ^ v * (step v).sumLogRem := mul_le_mul_of_nonneg_left h hw
      · change ∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).sumLogRem ≤
          Real.logb 2 B * (∑ v ∈ act, (1 / 2 : ℝ) ^ v * (step v).q)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v hv => ?_
        have h := (hih_v v hv).2.2.2.2.2.2.2.2.2.2.1
        have hw : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v := by positivity
        calc (1 / 2 : ℝ) ^ v * (step v).sumLogRem
            ≤ (1 / 2 : ℝ) ^ v * (Real.logb 2 B * (step v).q) := mul_le_mul_of_nonneg_left h hw
          _ = Real.logb 2 B * ((1 / 2 : ℝ) ^ v * (step v).q) := by ring

end PostTaoBridge.OddCTwoBarrierIterBase

/- APAF Bioinformatics | OddCTwoBarrierIterBase.lean | Approved | 2026-12-28 -/
