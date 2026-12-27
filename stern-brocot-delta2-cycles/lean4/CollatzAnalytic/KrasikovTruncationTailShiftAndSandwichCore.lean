/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichBase
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Truncation-Tail Shift Identity, `ord_{p^2}(2)` Periodicity, & Bellman Sandwich (`SB #693` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib + `SB #693` Base, zero legacy
`#613`/`#614`/`#689` hub imports) operator algebra atop
`KrasikovTruncationTailShiftAndSandwichBase`:

1. **Exact truncation-tail shift identity (`truncTailOp_mul_shift_eq`):**
   `Δ_B^{(d M)} v u = q ^ (d M) * (L_∞ v) (2 ^ (d M) * u)` for all `M : ℕ`, `v`, and `u`.
2. **Exact `ord_{p^2}(2)` row-sum invariance & periodicity:**
   `fullEntryOp_ones_congr_mod_p2`, `truncTailOp_add_ord_p2_ones_eq`,
   `truncTailOp_ones_ord_p2_eq`, and `raw_tail_weight_periodic` (holding for all odd primes
   `p ≥ 3` with `orderOf (2 : ZMod p) = p - 1`, without needing non-Wieferich assumptions).
3. **Two-sided non-perturbative Bellman truncation sandwich:**
   `bellman_trunc_diff_sandwich` and `bellman_trunc_upper_ratio_bound`
   (`ρ_B^{(K)} ≤ ρ_B^{(∞)} / (1 - q^K)`).
4. **First-order Hellmann-Feynman derivative under strict policy margin:**
   `bellman_policy_lock_of_strict_margin`, `bellman_hellmann_feynman_deriv`, and
   `bellman_hellmann_feynman_mhf_eq`.
5. **Certified witnesses & non-closure bundle:**
   `orderOf_two_mod_9 = 6`, `orderOf_two_mod_25 = 20`, exact `p = 3` (`K = 2, 6, 12`) and
   `p = 5` (`K = 4, 20`) instantiations, `q = 2 ^ (-α)` specialisation, and the `SB #677`
   zero-truncation-tax witness (`p_bad = 1 / 100`, `w_hi = 101 / 100`, `m_HF / q^K = 1`),
   bundled in `krasikov_truncation_tail_shift_and_sandwich_core`.

Scope note: Exact Side-A operator algebra explaining why finite-`K` truncation taxes obey
exact `ord_{p^2}(2)` shift periodicity and non-perturbative duality bounds. This module does
not prove `Q1` or close Collatz (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichCore

noncomputable section

open scoped BigOperators Classical Topology
open Real Filter
open CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichBase

/-! ## 1. T2: Exact `ord_{p^2}(2)` Row-Sum Invariance & Periodicity -/

/-- `orderOf (2 : ZMod p)` divides `orderOf (2 : ZMod (p ^ 2))`. -/
lemma orderOf_two_p_dvd_p2 {p : ℕ} :
    orderOf (2 : ZMod p) ∣ orderOf (2 : ZMod (p ^ 2)) := by
  have hcast : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
      (2 : ZMod (p ^ 2)) = (2 : ZMod p) := map_ofNat _ 2
  have hpow : (2 : ZMod p) ^ orderOf (2 : ZMod (p ^ 2)) = 1 := by
    rw [← hcast, ← map_pow, pow_orderOf_eq_one, map_one]
  exact orderOf_dvd_of_pow_eq_one hpow

lemma mulPow2Lift_ord_p2_redP2 {p B : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hB : 2 ≤ B)
    (hprim : orderOf (2 : ZMod p) = p - 1) (m : ℕ) (u : LiftState p B) :
    redP2 p B (mulPow2Lift p B (m * orderOf (2 : ZMod (p ^ 2))) u).1 = redP2 p B u.1 := by
  have hdvd : (p - 1) ∣ orderOf (2 : ZMod (p ^ 2)) := hprim ▸ orderOf_two_p_dvd_p2
  have hk_one : (2 : ZMod p) ^ (m * orderOf (2 : ZMod (p ^ 2))) = 1 := by
    rcases hdvd with ⟨r, hr⟩
    rw [hr, show m * ((p - 1) * r) = (p - 1) * (m * r) by ring, pow_mul,
        two_pow_pred_eq_one_zmod hp hp3, one_pow]
  rw [mulPow2Lift_val_eq (by omega) hk_one, redP2_mul p B hB, redP2_pow p B hB,
      show redP2 p B (2 : ZMod (p ^ B)) = (2 : ZMod (p ^ 2)) by simpa using redP2_natCast p B hB 2,
      mul_comm m, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]

/-- At `v ≡ 1`, `fullEntryOp` depends on `u` only modulo `p ^ 2`. -/
theorem fullEntryOp_ones_congr_mod_p2 {p B : ℕ} {q : ℝ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hB : 2 ≤ B) {u₁ u₂ : LiftState p B} (h12 : redP2 p B u₁.1 = redP2 p B u₂.1) :
    fullEntryOp p B q (fun _ => 1) u₁ = fullEntryOp p B q (fun _ => 1) u₂ := by
  have hd_one : (2 : ZMod p) ^ (p - 1) = 1 := two_pow_pred_eq_one_zmod hp hp3
  unfold fullEntryOp
  congr 1
  refine tsum_congr fun t => ?_
  have ht_one : (2 : ZMod p) ^ ((p - 1) * (t + 1)) = 1 := by rw [pow_mul, hd_one, one_pow]
  have hr : redP2 p B (mulPow2Lift p B ((p - 1) * (t + 1)) u₁).1 =
      redP2 p B (mulPow2Lift p B ((p - 1) * (t + 1)) u₂).1 := by
    rw [mulPow2Lift_val_eq (by omega) ht_one, mulPow2Lift_val_eq (by omega) ht_one,
        redP2_mul p B hB, redP2_mul p B hB, h12]
  rw [stepBaseTerm_ones_congr_mod_p2 hp hB hr]

/-- Exact `ord_{p^2}(2)` shift invariance at `v ≡ 1` for every `K : ℕ`. -/
theorem truncTailOp_add_ord_p2_ones_eq {p B : ℕ} {q : ℝ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hB : 2 ≤ B) (hq0 : 0 < q) (hq1 : q < 1)
    (K : ℕ) (u : LiftState p B) :
    truncTailOp p B q (K + orderOf (2 : ZMod (p ^ 2))) (fun _ => 1) u =
      q ^ (orderOf (2 : ZMod (p ^ 2))) * truncTailOp p B q K (fun _ => 1) u := by
  set d := p - 1
  set o₂ := orderOf (2 : ZMod (p ^ 2))
  have hdvd : d ∣ o₂ := by
    rw [show d = orderOf (2 : ZMod p) from hprim.symm]
    exact orderOf_two_p_dvd_p2
  rcases hdvd with ⟨M, hM⟩
  have hd_one : (2 : ZMod p) ^ d = 1 := two_pow_pred_eq_one_zmod hp hp3
  let g : ℕ → ℝ := fun t =>
    if K + o₂ < d * (t + 1) - stepJOfLift p B (mulPow2Lift p B (d * (t + 1)) u)
    then q ^ (d * t) * stepBaseTerm p B q (fun _ => 1) (mulPow2Lift p B (d * (t + 1)) u)
    else 0
  have hsum_g : Summable g := by
    refine Summable.of_norm_bounded (summable_fullEntry_norm hp hp3 hq0 hq1 (fun _ => 1) u) fun t => ?_
    dsimp only [g]; split_ifs
    · exact le_rfl
    · simp; positivity
  have hprefix : ∑ i ∈ Finset.range M, g i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < M := Finset.mem_range.mp hi
    have hmul : d * (i + 1) ≤ d * M := Nat.mul_le_mul_left d (by omega)
    have hfalse : ¬ (K + o₂ < d * (i + 1) -
        stepJOfLift p B (mulPow2Lift p B (d * (i + 1)) u)) := by omega
    dsimp only [g]; rw [ite_eq_right hfalse]
  have htail : ∑' t : ℕ, g t = ∑' s : ℕ, g (s + M) := by
    linarith [hsum_g.sum_add_tsum_nat_add M, hprefix]
  have hred_u : redP2 p B (mulPow2Lift p B o₂ u).1 = redP2 p B u.1 := by
    simpa [o₂] using mulPow2Lift_ord_p2_redP2 hp hp3 hB hprim 1 u
  have hshift : ∀ s : ℕ, g (s + M) = q ^ o₂ *
      (if K < d * (s + 1) - stepJOfLift p B (mulPow2Lift p B (d * (s + 1)) u)
       then q ^ (d * s) * stepBaseTerm p B q (fun _ => 1) (mulPow2Lift p B (d * (s + 1)) u)
       else 0) := by
    intro s
    have harg : d * (s + M + 1) = d * (s + 1) + o₂ := by rw [hM]; ring
    have hs_one : (2 : ZMod p) ^ (d * (s + 1)) = 1 := by rw [pow_mul, hd_one, one_pow]
    have ho_one : (2 : ZMod p) ^ o₂ = 1 := by rw [hM, pow_mul, hd_one, one_pow]
    have hl : mulPow2Lift p B (d * (s + M + 1)) u =
        mulPow2Lift p B (d * (s + 1)) (mulPow2Lift p B o₂ u) := by
      rw [harg, mulPow2Lift_add (by omega) hs_one ho_one]
    have hred_s : redP2 p B (mulPow2Lift p B (d * (s + M + 1)) u).1 =
        redP2 p B (mulPow2Lift p B (d * (s + 1)) u).1 := by
      rw [hl, mulPow2Lift_val_eq (by omega) hs_one, mulPow2Lift_val_eq (by omega) hs_one,
          redP2_mul p B hB, redP2_mul p B hB, hred_u]
    have hj_eq := stepJOfLift_congr_mod_p2 hp hB hred_s
    have hbt_eq := stepBaseTerm_ones_congr_mod_p2 hp hB hred_s (q := q)
    have hcond_eq : (K + o₂ < d * (s + M + 1) -
        stepJOfLift p B (mulPow2Lift p B (d * (s + M + 1)) u)) ↔
        (K < d * (s + 1) - stepJOfLift p B (mulPow2Lift p B (d * (s + 1)) u)) := by
      have hj_lt : stepJOfLift p B (mulPow2Lift p B (d * (s + 1)) u) < d := stepJ_lt hp3
      have hds : d * (s + 1) ≥ d := Nat.le_mul_of_pos_right d (by omega)
      rw [hj_eq, harg]; omega
    dsimp only [g]
    simp only [hcond_eq, hbt_eq]
    split_ifs
    · have hexp : d * (s + M) = o₂ + d * s := by rw [hM]; ring
      rw [hexp, pow_add, mul_assoc]
    · rw [mul_zero]
  unfold truncTailOp
  change (p : ℝ) * (1 - q) * ∑' t : ℕ, g t = _
  rw [htail]
  simp_rw [hshift]
  rw [tsum_mul_left]
  ring

/-- Exact `ord_{p^2}(2)` row-sum invariance at `K = m * ord_{p^2}(2)` and `v ≡ 1`. -/
theorem truncTailOp_ones_ord_p2_eq {p B : ℕ} {q : ℝ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hB : 2 ≤ B) (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) (u : LiftState p B) :
    truncTailOp p B q (m * orderOf (2 : ZMod (p ^ 2))) (fun _ => 1) u =
      q ^ (m * orderOf (2 : ZMod (p ^ 2))) * fullEntryOp p B q (fun _ => 1) u := by
  have hdvd : (p - 1) ∣ orderOf (2 : ZMod (p ^ 2)) := hprim ▸ orderOf_two_p_dvd_p2
  rcases hdvd with ⟨r, hr⟩
  have hmul : m * orderOf (2 : ZMod (p ^ 2)) = (p - 1) * (m * r) := by rw [hr]; ring
  rw [hmul, truncTailOp_mul_shift_eq hp hp3 hB hq0 hq1 (m * r) (fun _ => 1) u, ← hmul]
  congr 1
  exact fullEntryOp_ones_congr_mod_p2 hp hp3 hB (mulPow2Lift_ord_p2_redP2 hp hp3 hB hprim m u)

/-- Normalised unweighted tail ratio is strictly `ord_{p^2}(2)`-periodic and equals `1` at every
multiple of `ord_{p^2}(2)`. -/
theorem raw_tail_weight_periodic {ι : Type*} {p B : ℕ} {q : ℝ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hprim : orderOf (2 : ZMod p) = p - 1)
    (hB : 2 ≤ B) (hq0 : 0 < q) (hq1 : q < 1)
    [Fintype ι] (liftOf : ι × Fin p → LiftState p B) (σ : ι → Fin p) (ν : ι → ℝ)
    (hdenom : ∑ i : ι, ν i * fullEntryOp p B q (fun _ => 1) (liftOf (i, σ i)) ≠ 0) :
    let ratio (K : ℕ) : ℝ :=
      (∑ i : ι, ν i * truncTailOp p B q K (fun _ => 1) (liftOf (i, σ i))) /
      (q ^ K * ∑ i : ι, ν i * fullEntryOp p B q (fun _ => 1) (liftOf (i, σ i)))
    (∀ K : ℕ, ratio (K + orderOf (2 : ZMod (p ^ 2))) = ratio K) ∧
    (∀ m : ℕ, ratio (m * orderOf (2 : ZMod (p ^ 2))) = 1) := by
  intro ratio
  have hqne : ∀ n : ℕ, q ^ n ≠ 0 := fun n => pow_ne_zero n hq0.ne'
  constructor
  · intro K
    dsimp only [ratio]
    have hnum : (∑ i : ι, ν i * truncTailOp p B q (K + orderOf (2 : ZMod (p ^ 2)))
        (fun _ => 1) (liftOf (i, σ i))) =
        q ^ orderOf (2 : ZMod (p ^ 2)) *
        ∑ i : ι, ν i * truncTailOp p B q K (fun _ => 1) (liftOf (i, σ i)) := by
      simp_rw [truncTailOp_add_ord_p2_ones_eq hp hp3 hprim hB hq0 hq1 K,
               ← mul_assoc, mul_comm (ν _) (q ^ _), mul_assoc, ← Finset.mul_sum]
    rw [hnum, pow_add, mul_comm (q ^ K) (q ^ _), mul_assoc]
    exact mul_div_mul_left _ _ (hqne _)
  · intro m
    dsimp only [ratio]
    have hnum : (∑ i : ι, ν i * truncTailOp p B q (m * orderOf (2 : ZMod (p ^ 2)))
        (fun _ => 1) (liftOf (i, σ i))) =
        q ^ (m * orderOf (2 : ZMod (p ^ 2))) *
        ∑ i : ι, ν i * fullEntryOp p B q (fun _ => 1) (liftOf (i, σ i)) := by
      simp_rw [truncTailOp_ones_ord_p2_eq hp hp3 hprim hB hq0 hq1 m,
               ← mul_assoc, mul_comm (ν _) (q ^ _), mul_assoc, ← Finset.mul_sum]
    rw [hnum, div_self (mul_ne_zero (hqne _) hdenom)]

/-! ## 3. T3: Exact Non-Perturbative Two-Sided Bellman Truncation Sandwich -/

/-- Exact two-sided non-perturbative Bellman truncation sandwich via policy-dual eigenmeasures. -/
theorem bellman_trunc_diff_sandwich
    {ι : Type*} [Fintype ι] {p : ℕ}
    {qK ρ_inf ρ_K : ℝ} (hqK_lt : qK < 1)
    (L_inf Δ_K : (ι → ℝ) → (ι × Fin p → ℝ))
    (σ_inf σ_K : ι → Fin p)
    (v_inf v_K ν_inf ν_K : ι → ℝ)
    (hν_inf : ∀ i, 0 ≤ ν_inf i) (hν_K : ∀ i, 0 ≤ ν_K i)
    (hpos_inf : 0 < ∑ i, ν_inf i * v_K i) (hpos_K : 0 < ∑ i, ν_K i * v_inf i)
    (hbell_inf : ∀ i, ρ_inf * v_inf i ≤ policyApply σ_K (L_inf v_inf) i)
    (hbell_K : ∀ i, ρ_K * v_K i ≤
      (1 - qK)⁻¹ * (policyApply σ_inf (L_inf v_K) i - policyApply σ_inf (Δ_K v_K) i))
    (hdual_inf : ∀ f, ∑ i, ν_inf i * policyApply σ_inf (L_inf f) i =
      ρ_inf * ∑ i, ν_inf i * f i)
    (hdual_K : ∀ f, ∑ i, ν_K i * ((1 - qK)⁻¹ *
      (policyApply σ_K (L_inf f) i - policyApply σ_K (Δ_K f) i)) =
      ρ_K * ∑ i, ν_K i * f i) :
    (∑ i, ν_inf i * policyApply σ_inf (Δ_K v_K) i) / (∑ i, ν_inf i * v_K i) - qK * ρ_K ≤
      ρ_inf - ρ_K ∧
    ρ_inf - ρ_K ≤
      (∑ i, ν_K i * policyApply σ_K (Δ_K v_inf) i) / (∑ i, ν_K i * v_inf i) - qK * ρ_K := by
  have h1q : 0 < 1 - qK := sub_pos.mpr hqK_lt
  constructor
  · have hstep : ∀ i, (1 - qK) * ρ_K * v_K i + policyApply σ_inf (Δ_K v_K) i ≤
        policyApply σ_inf (L_inf v_K) i := fun i => by
      have hm := mul_le_mul_of_nonneg_left (hbell_K i) (le_of_lt h1q)
      have hc : (1 - qK) * ((1 - qK)⁻¹ *
          (policyApply σ_inf (L_inf v_K) i - policyApply σ_inf (Δ_K v_K) i)) =
          policyApply σ_inf (L_inf v_K) i - policyApply σ_inf (Δ_K v_K) i := by
        rw [← mul_assoc, mul_inv_cancel₀ h1q.ne', one_mul]
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hstep i) (hν_inf i)
    have hlhs : ∑ i : ι, ν_inf i * ((1 - qK) * ρ_K * v_K i + policyApply σ_inf (Δ_K v_K) i) =
        (1 - qK) * ρ_K * (∑ i, ν_inf i * v_K i) +
        ∑ i, ν_inf i * policyApply σ_inf (Δ_K v_K) i := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs, hdual_inf v_K] at hsum
    rw [sub_le_iff_le_add, div_le_iff₀ hpos_inf]
    nlinarith
  · have hsum_inf := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hbell_inf i) (hν_K i)
    have hlhs : ∑ i : ι, ν_K i * (ρ_inf * v_inf i) = ρ_inf * ∑ i, ν_K i * v_inf i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs] at hsum_inf
    have hdk := congrArg ((1 - qK) * ·) (hdual_K v_inf)
    have hdk_l : (1 - qK) * ∑ i : ι, ν_K i * ((1 - qK)⁻¹ *
        (policyApply σ_K (L_inf v_inf) i - policyApply σ_K (Δ_K v_inf) i)) =
        (∑ i, ν_K i * policyApply σ_K (L_inf v_inf) i) -
        ∑ i, ν_K i * policyApply σ_K (Δ_K v_inf) i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : (1 - qK) * (1 - qK)⁻¹ = 1 := mul_inv_cancel₀ h1q.ne'
      calc (1 - qK) * (ν_K i * ((1 - qK)⁻¹ *
              (policyApply σ_K (L_inf v_inf) i - policyApply σ_K (Δ_K v_inf) i)))
          = ((1 - qK) * (1 - qK)⁻¹) * (ν_K i *
              (policyApply σ_K (L_inf v_inf) i - policyApply σ_K (Δ_K v_inf) i)) := by ring
        _ = ν_K i * (policyApply σ_K (L_inf v_inf) i - policyApply σ_K (Δ_K v_inf) i) := by
              rw [hc, one_mul]
        _ = ν_K i * policyApply σ_K (L_inf v_inf) i -
              ν_K i * policyApply σ_K (Δ_K v_inf) i := by ring
    rw [hdk_l] at hdk
    rw [le_sub_iff_add_le, le_div_iff₀ hpos_K]
    nlinarith

/-- Non-negative tail corollary: `ρ_B^{(K)} ≤ ρ_B^{(∞)} / (1 - q^K)`. -/
theorem bellman_trunc_upper_ratio_bound
    {ι : Type*} [Fintype ι] {p : ℕ}
    {qK ρ_inf ρ_K : ℝ} (hqK_lt : qK < 1)
    (L_inf Δ_K : (ι → ℝ) → (ι × Fin p → ℝ))
    (σ_inf σ_K : ι → Fin p)
    (v_inf v_K ν_inf ν_K : ι → ℝ)
    (hν_inf : ∀ i, 0 ≤ ν_inf i) (hν_K : ∀ i, 0 ≤ ν_K i)
    (hΔ_nonneg : ∀ i, 0 ≤ policyApply σ_inf (Δ_K v_K) i)
    (hpos_inf : 0 < ∑ i, ν_inf i * v_K i) (hpos_K : 0 < ∑ i, ν_K i * v_inf i)
    (hbell_inf : ∀ i, ρ_inf * v_inf i ≤ policyApply σ_K (L_inf v_inf) i)
    (hbell_K : ∀ i, ρ_K * v_K i ≤
      (1 - qK)⁻¹ * (policyApply σ_inf (L_inf v_K) i - policyApply σ_inf (Δ_K v_K) i))
    (hdual_inf : ∀ f, ∑ i, ν_inf i * policyApply σ_inf (L_inf f) i =
      ρ_inf * ∑ i, ν_inf i * f i)
    (hdual_K : ∀ f, ∑ i, ν_K i * ((1 - qK)⁻¹ *
      (policyApply σ_K (L_inf f) i - policyApply σ_K (Δ_K f) i)) =
      ρ_K * ∑ i, ν_K i * f i) :
    ρ_K ≤ ρ_inf / (1 - qK) := by
  have hlb := (bellman_trunc_diff_sandwich hqK_lt L_inf Δ_K σ_inf σ_K v_inf v_K
    ν_inf ν_K hν_inf hν_K hpos_inf hpos_K hbell_inf hbell_K hdual_inf hdual_K).1
  have hnum_nn : 0 ≤ ∑ i, ν_inf i * policyApply σ_inf (Δ_K v_K) i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hν_inf i) (hΔ_nonneg i)
  have hfrac_nn : 0 ≤ (∑ i, ν_inf i * policyApply σ_inf (Δ_K v_K) i) /
      (∑ i, ν_inf i * v_K i) := div_nonneg hnum_nn (le_of_lt hpos_inf)
  have h1q : 0 < 1 - qK := sub_pos.mpr hqK_lt
  rw [le_div_iff₀ h1q]
  linarith

/-! ## 4. T4: Exact Hellmann-Feynman Derivative Under Strict Policy Margin -/

/-- Strict policy margin `δ > 0` locks the nonlinear Bellman minimum to `σ_inf` under any
perturbation strictly smaller than `δ / 2`. -/
lemma bellman_policy_lock_of_strict_margin
    {ι : Type*} [Fintype ι] {p : ℕ} {δ : ℝ}
    (σ_inf : ι → Fin p) (w₀ w : ι × Fin p → ℝ)
    (hmargin : ∀ i t, t ≠ σ_inf i → w₀ (i, σ_inf i) + δ ≤ w₀ (i, t))
    (hpert : ∀ i t, |w (i, t) - w₀ (i, t)| < δ / 2)
    (i : ι) (t : Fin p) (ht : t ≠ σ_inf i) :
    w (i, σ_inf i) < w (i, t) := by
  have h1 := (abs_lt.mp (hpert i (σ_inf i))).2
  have h2 := (abs_lt.mp (hpert i t)).1
  have hm := hmargin i t ht
  linarith

/-- First-order Hellmann-Feynman derivative of the truncated Bellman eigenvalue at `ε = 0` under
strict unique policy margin `δ > 0`. -/
theorem bellman_hellmann_feynman_deriv
    {ι : Type*} [Fintype ι] {p : ℕ}
    {qK δ ρ_inf ρ' : ℝ} (hδ : 0 < δ)
    (L_inf Δ_K : (ι → ℝ) →ₗ[ℝ] (ι × Fin p → ℝ))
    (σ_inf : ι → Fin p)
    (v_inf v' ν_inf : ι → ℝ)
    (ρ_fn : ℝ → ℝ) (v_fn : ℝ → ι → ℝ)
    (hpos : 0 < ∑ i, ν_inf i * v_inf i)
    (hρ0 : ρ_fn 0 = ρ_inf) (hv0 : v_fn 0 = v_inf)
    (hmargin : ∀ i t, t ≠ σ_inf i →
      L_inf v_inf (i, σ_inf i) + δ ≤ L_inf v_inf (i, t))
    (hρ_deriv : HasDerivAt ρ_fn ρ' 0)
    (hv_deriv : ∀ i, HasDerivAt (fun ε => v_fn ε i) (v' i) 0)
    (hbell_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i,
      ρ_fn ε * v_fn ε i =
        (1 - ε * qK)⁻¹ * (L_inf (v_fn ε) (i, σ_inf i) - ε * Δ_K (v_fn ε) (i, σ_inf i)) ∧
      (∀ t, t ≠ σ_inf i →
        |(1 - ε * qK)⁻¹ * (L_inf (v_fn ε) (i, t) - ε * Δ_K (v_fn ε) (i, t)) -
          L_inf v_inf (i, t)| < δ / 2))
    (hdual_inf : ∀ f, ∑ i, ν_inf i * policyApply σ_inf (L_inf f) i =
      ρ_inf * ∑ i, ν_inf i * f i) :
    ρ' = qK * ρ_inf -
      (∑ i, ν_inf i * policyApply σ_inf (Δ_K v_inf) i) / (∑ i, ν_inf i * v_inf i) := by
  have _hlock : ∀ i t, t ≠ σ_inf i →
      (1 - (0 : ℝ) * qK)⁻¹ * (L_inf (v_fn 0) (i, σ_inf i) - 0 * Δ_K (v_fn 0) (i, σ_inf i)) <
      (1 - (0 : ℝ) * qK)⁻¹ * (L_inf (v_fn 0) (i, t) - 0 * Δ_K (v_fn 0) (i, t)) := fun i t ht =>
    bellman_policy_lock_of_strict_margin σ_inf (L_inf v_inf)
      (fun x => (1 - (0 : ℝ) * qK)⁻¹ * (L_inf (v_fn 0) x - 0 * Δ_K (v_fn 0) x))
      hmargin (fun j s => by simp [hv0]; linarith) i t ht
  have hlin_deriv : ∀ (T : (ι → ℝ) →ₗ[ℝ] (ι × Fin p → ℝ)) (x : ι × Fin p),
      HasDerivAt (fun ε => T (v_fn ε) x) (T v' x) 0 := by
    intro T x
    have hexpand : ∀ f : ι → ℝ, T f x = ∑ j : ι, f j * T (Pi.single j 1) x := fun f => by
      have hf : f = ∑ j : ι, f j • (Pi.single j 1 : ι → ℝ) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hf]
      rw [map_sum]; simp [Finset.sum_apply, map_smul, smul_eq_mul]
    have hd : HasDerivAt (fun ε => ∑ j : ι, v_fn ε j * T (Pi.single j 1) x)
        (∑ j : ι, v' j * T (Pi.single j 1) x) 0 :=
      HasDerivAt.fun_sum fun j _ => (hv_deriv j).mul_const _
    rw [← hexpand v'] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun ε => hexpand (v_fn ε))
  have hinv_deriv : HasDerivAt (fun ε : ℝ => (1 - ε * qK)⁻¹) qK 0 := by
    have hsub : HasDerivAt (fun ε : ℝ => 1 - ε * qK) (0 - 1 * qK) 0 :=
      HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (1 : ℝ)) ((hasDerivAt_id (0 : ℝ)).mul_const qK)
    have h := hsub.inv (by norm_num : (1 : ℝ) - 0 * qK ≠ 0)
    have heq : -(0 - 1 * qK) / ((1 : ℝ) - 0 * qK) ^ 2 = qK := by ring
    rwa [heq] at h
  have hpointwise : ∀ i : ι,
      ρ' * v_inf i + ρ_inf * v' i =
        qK * policyApply σ_inf (L_inf v_inf) i +
        policyApply σ_inf (L_inf v') i - policyApply σ_inf (Δ_K v_inf) i := by
    intro i
    have hlhs : HasDerivAt (fun ε => ρ_fn ε * v_fn ε i) (ρ' * v_inf i + ρ_inf * v' i) 0 := by
      have := hρ_deriv.mul (hv_deriv i)
      rwa [hρ0, hv0] at this
    have h1 := hlin_deriv L_inf (i, σ_inf i)
    have h2 : HasDerivAt (fun ε : ℝ => ε * Δ_K (v_fn ε) (i, σ_inf i))
        (1 * Δ_K (v_fn 0) (i, σ_inf i) + 0 * Δ_K v' (i, σ_inf i)) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul (hlin_deriv Δ_K (i, σ_inf i))
    have hinner : HasDerivAt (fun ε =>
        L_inf (v_fn ε) (i, σ_inf i) - ε * Δ_K (v_fn ε) (i, σ_inf i))
        (L_inf v' (i, σ_inf i) - Δ_K v_inf (i, σ_inf i)) 0 := by
      have hsub := HasDerivAt.sub h1 h2
      have heq : L_inf v' (i, σ_inf i) -
          (1 * Δ_K (v_fn 0) (i, σ_inf i) + 0 * Δ_K v' (i, σ_inf i)) =
          L_inf v' (i, σ_inf i) - Δ_K v_inf (i, σ_inf i) := by
        rw [hv0]; ring
      rwa [heq] at hsub
    have hrhs : HasDerivAt (fun ε =>
        (1 - ε * qK)⁻¹ * (L_inf (v_fn ε) (i, σ_inf i) - ε * Δ_K (v_fn ε) (i, σ_inf i)))
        (qK * L_inf v_inf (i, σ_inf i) + L_inf v' (i, σ_inf i) - Δ_K v_inf (i, σ_inf i)) 0 := by
      have hm := HasDerivAt.mul hinv_deriv hinner
      have heq : qK * (L_inf (v_fn 0) (i, σ_inf i) - 0 * Δ_K (v_fn 0) (i, σ_inf i)) +
          ((1 : ℝ) - 0 * qK)⁻¹ * (L_inf v' (i, σ_inf i) - Δ_K v_inf (i, σ_inf i)) =
          qK * L_inf v_inf (i, σ_inf i) + L_inf v' (i, σ_inf i) - Δ_K v_inf (i, σ_inf i) := by
        rw [hv0]; ring
      rwa [heq] at hm
    have hev : (fun ε => ρ_fn ε * v_fn ε i) =ᶠ[𝓝 0] (fun ε =>
        (1 - ε * qK)⁻¹ * (L_inf (v_fn ε) (i, σ_inf i) - ε * Δ_K (v_fn ε) (i, σ_inf i))) :=
      hbell_ev.mono fun ε hε => (hε i).1
    exact (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  have htot : ∑ i : ι, ν_inf i * (ρ' * v_inf i + ρ_inf * v' i) =
      ∑ i : ι, ν_inf i * (qK * policyApply σ_inf (L_inf v_inf) i +
        policyApply σ_inf (L_inf v') i - policyApply σ_inf (Δ_K v_inf) i) :=
    Finset.sum_congr rfl fun i _ => congrArg (ν_inf i * ·) (hpointwise i)
  have hlhs_s : ∑ i : ι, ν_inf i * (ρ' * v_inf i + ρ_inf * v' i) =
      ρ' * (∑ i, ν_inf i * v_inf i) + ρ_inf * ∑ i, ν_inf i * v' i := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  have hrhs_s : ∑ i : ι, ν_inf i * (qK * policyApply σ_inf (L_inf v_inf) i +
      policyApply σ_inf (L_inf v') i - policyApply σ_inf (Δ_K v_inf) i) =
      qK * (∑ i, ν_inf i * policyApply σ_inf (L_inf v_inf) i) +
      (∑ i, ν_inf i * policyApply σ_inf (L_inf v') i) -
      ∑ i, ν_inf i * policyApply σ_inf (Δ_K v_inf) i := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlhs_s, hrhs_s, hdual_inf v_inf, hdual_inf v'] at htot
  rw [eq_sub_iff_add_eq]
  field_simp [hpos.ne']
  linarith

/-- Normalised `m_HF` rewrite of the Hellmann-Feynman derivative. -/
theorem bellman_hellmann_feynman_mhf_eq
    {ι : Type*} [Fintype ι] {p : ℕ}
    {qK ρ_inf ρ' : ℝ} (hqK : qK ≠ 0) (hρ : ρ_inf ≠ 0)
    (Δ_K : (ι → ℝ) →ₗ[ℝ] (ι × Fin p → ℝ))
    (σ_inf : ι → Fin p) (v_inf ν_inf : ι → ℝ)
    (hpos : ∑ i, ν_inf i * v_inf i ≠ 0)
    (hhf : ρ' = qK * ρ_inf -
      (∑ i, ν_inf i * policyApply σ_inf (Δ_K v_inf) i) / (∑ i, ν_inf i * v_inf i)) :
    let m_HF : ℝ := (∑ i, ν_inf i * policyApply σ_inf (Δ_K v_inf) i) /
      (ρ_inf * ∑ i, ν_inf i * v_inf i)
    ρ' = -qK * ρ_inf * (m_HF / qK - 1) := by
  intro m_HF; dsimp only [m_HF]; rw [hhf]; field_simp [hqK, hρ, hpos]; ring

/-! ## 5. Certified Witnesses & Principal Bundle (`SB #693`) -/

theorem orderOf_two_mod_3 : orderOf (2 : ZMod 3) = 2 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 2)]
  exact ⟨by decide, fun m hm hpos => by interval_cases m; decide⟩

theorem orderOf_two_mod_9 : orderOf (2 : ZMod 9) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  exact ⟨by decide, fun m hm hpos => by interval_cases m <;> decide⟩

theorem orderOf_two_mod_5 : orderOf (2 : ZMod 5) = 4 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 4)]
  exact ⟨by decide, fun m hm hpos => by interval_cases m <;> decide⟩

theorem orderOf_two_mod_25 : orderOf (2 : ZMod 25) = 20 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 20)]
  exact ⟨by decide, fun m hm hpos => by interval_cases m <;> decide⟩

/-- Certified `p = 3` (`K = 6, 12`) and `p = 5` (`K = 20`) exact row-sum invariance witnesses. -/
theorem certified_ord_p2_witnesses_p3_p5 :
    (∀ B : ℕ, 2 ≤ B → ∀ q : ℝ, 0 < q → q < 1 → ∀ u : LiftState 3 B,
      truncTailOp 3 B q 6 (fun _ => 1) u = q ^ 6 * fullEntryOp 3 B q (fun _ => 1) u ∧
      truncTailOp 3 B q 12 (fun _ => 1) u = q ^ 12 * fullEntryOp 3 B q (fun _ => 1) u) ∧
    (∀ B : ℕ, 2 ≤ B → ∀ q : ℝ, 0 < q → q < 1 → ∀ u : LiftState 5 B,
      truncTailOp 5 B q 20 (fun _ => 1) u = q ^ 20 * fullEntryOp 5 B q (fun _ => 1) u) := by
  constructor
  · intro B hB q hq0 hq1 u
    constructor
    · simpa [orderOf_two_mod_9] using
        truncTailOp_ones_ord_p2_eq (p := 3) (by norm_num) (by norm_num)
          orderOf_two_mod_3 hB hq0 hq1 1 u
    · simpa [orderOf_two_mod_9] using
        truncTailOp_ones_ord_p2_eq (p := 3) (by norm_num) (by norm_num)
          orderOf_two_mod_3 hB hq0 hq1 2 u
  · intro B hB q hq0 hq1 u
    simpa [orderOf_two_mod_25] using
      truncTailOp_ones_ord_p2_eq (p := 5) (by norm_num) (by norm_num)
        orderOf_two_mod_5 hB hq0 hq1 1 u

/-- Certified `p = 3, B = 3, K = 2, α = 1` and `p = 5, B = 3, K = 4, α = 1` shift identities. -/
theorem certified_shift_witnesses_p3_p5 :
    (∀ v : EntryState 3 3 → ℝ, ∀ u : LiftState 3 3,
      truncTailOp 3 3 (1 / 2 : ℝ) 2 v u =
        (1 / 2 : ℝ) ^ 2 * fullEntryOp 3 3 (1 / 2 : ℝ) v (mulPow2Lift 3 3 2 u)) ∧
    (∀ v : EntryState 5 3 → ℝ, ∀ u : LiftState 5 3,
      truncTailOp 5 3 (1 / 2 : ℝ) 4 v u =
        (1 / 2 : ℝ) ^ 4 * fullEntryOp 5 3 (1 / 2 : ℝ) v (mulPow2Lift 5 3 4 u)) := by
  constructor
  · intro v u
    simpa using truncTailOp_mul_shift_eq (p := 3) (B := 3) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 v u
  · intro v u
    simpa using truncTailOp_mul_shift_eq (p := 5) (B := 3) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 v u

/-- Specialisation of `truncTailOp_mul_shift_eq` and `truncTailOp_ones_ord_p2_eq` to
`q = 2 ^ (-α)` for any `α > 0`. -/
theorem truncTailOp_rpow_shift_and_ord_p2 {p B : ℕ} {α : ℝ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hB : 2 ≤ B) (hα : 0 < α) :
    let q : ℝ := (2 : ℝ) ^ (-α)
    (∀ (M : ℕ) (v : EntryState p B → ℝ) (u : LiftState p B),
      truncTailOp p B q ((p - 1) * M) v u =
        q ^ ((p - 1) * M) * fullEntryOp p B q v (mulPow2Lift p B ((p - 1) * M) u)) ∧
    (∀ (m : ℕ) (u : LiftState p B),
      truncTailOp p B q (m * orderOf (2 : ZMod (p ^ 2))) (fun _ => 1) u =
        q ^ (m * orderOf (2 : ZMod (p ^ 2))) * fullEntryOp p B q (fun _ => 1) u) := by
  intro q
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  exact ⟨fun M v u => truncTailOp_mul_shift_eq hp hp3 hB hq0 hq1 M v u,
         fun m u => truncTailOp_ones_ord_p2_eq hp hp3 hprim hB hq0 hq1 m u⟩

/-- `SB #677` zero-truncation-tax witness (`p_bad = 1 / 100`, `w_hi = 101 / 100`,
`m_HF / q^K = 1`, `ρ_inf - ρ_K = 0`, `ρ'(0) = 0`) failing `Q1` (`ρ_inf < 1`). -/
theorem sb677_zero_truncation_tax_witness {qK : ℝ} (hqK0 : 0 < qK) (hqK1 : qK < 1) :
    let p_bad : ℝ := 1 / 100
    let w_hi : ℝ := 101 / 100
    let L_ind : (Unit → ℝ) →ₗ[ℝ] (Unit × Fin 1 → ℝ) := {
      toFun := fun f x => p_bad * f x.1
      map_add' := fun f g => by ext x; dsimp; ring
      map_smul' := fun r f => by ext x; dsimp; ring
    }
    let Δ_ind : (Unit → ℝ) →ₗ[ℝ] (Unit × Fin 1 → ℝ) := qK • L_ind
    let σ₀ : Unit → Fin 1 := fun _ => 0
    let v₀ : Unit → ℝ := fun _ => 1
    let m_HF : ℝ := (∑ i : Unit, v₀ i * policyApply σ₀ (Δ_ind v₀) i) /
      (p_bad * ∑ i : Unit, v₀ i * v₀ i)
    p_bad * w_hi = 101 / 10000 ∧
    p_bad < 1 ∧
    m_HF / qK = 1 ∧
    (0 : ℝ) ≤ p_bad - p_bad ∧ p_bad - p_bad ≤ 0 ∧
    (-qK * p_bad * (m_HF / qK - 1)) = 0 := by
  intro p_bad w_hi L_ind Δ_ind σ₀ v₀ m_HF
  have hsand := bellman_trunc_diff_sandwich (ι := Unit) (p := 1) (qK := qK)
    (ρ_inf := p_bad) (ρ_K := p_bad) hqK1 L_ind Δ_ind σ₀ σ₀ v₀ v₀ v₀ v₀
    (fun _ => by dsimp [v₀]; norm_num) (fun _ => by dsimp [v₀]; norm_num)
    (by dsimp [v₀]; simp) (by dsimp [v₀]; simp)
    (fun _ => by dsimp [policyApply, L_ind, v₀]; exact le_rfl)
    (fun _ => by
      dsimp [policyApply, L_ind, Δ_ind, v₀]
      have h1 : 1 - qK ≠ 0 := (sub_pos.mpr hqK1).ne'
      field_simp [h1]; linarith)
    (fun f => by simp [policyApply, L_ind, v₀])
    (fun f => by
      simp [policyApply, L_ind, Δ_ind, v₀]
      have h1 : 1 - qK ≠ 0 := (sub_pos.mpr hqK1).ne'
      field_simp [h1])
  have hm : m_HF = qK := by
    dsimp only [m_HF, Δ_ind, L_ind, policyApply, v₀, σ₀, p_bad]
    simp
  have hlb : (∑ i : Unit, v₀ i * policyApply σ₀ (Δ_ind v₀) i) /
      (∑ i : Unit, v₀ i * v₀ i) - qK * p_bad = 0 := by
    dsimp [policyApply, Δ_ind, L_ind, v₀]; simp
  refine ⟨by dsimp [p_bad, w_hi]; norm_num, by dsimp [p_bad]; norm_num, ?_,
          by linarith [hsand.1, hlb], by linarith [hsand.2, hlb], ?_⟩
  · rw [hm, div_self hqK0.ne']
  · rw [hm, div_self hqK0.ne']; ring

/-- Principal `SB #693` bundle: exact truncation-tail shift identity, `ord_{p^2}(2)` invariance,
two-sided non-perturbative Bellman truncation sandwich, upper ratio bound, Hellmann-Feynman
derivative formula under strict policy margin, certified `p = 3, 5` witnesses, and `SB #677`
zero-truncation-tax contrast.
Non-closing for `Q1` and Collatz (`collatz_conjecture_closed = false`). -/
theorem krasikov_truncation_tail_shift_and_sandwich_core :
    (∀ {p B : ℕ} {q : ℝ}, p.Prime → 3 ≤ p → 2 ≤ B → 0 < q → q < 1 →
      ∀ (M : ℕ) (v : EntryState p B → ℝ) (u : LiftState p B),
        truncTailOp p B q ((p - 1) * M) v u =
          q ^ ((p - 1) * M) * fullEntryOp p B q v (mulPow2Lift p B ((p - 1) * M) u)) ∧
    (∀ {p B : ℕ} {q : ℝ}, p.Prime → 3 ≤ p → orderOf (2 : ZMod p) = p - 1 →
      2 ≤ B → 0 < q → q < 1 → ∀ (m : ℕ) (u : LiftState p B),
        truncTailOp p B q (m * orderOf (2 : ZMod (p ^ 2))) (fun _ => 1) u =
          q ^ (m * orderOf (2 : ZMod (p ^ 2))) * fullEntryOp p B q (fun _ => 1) u) ∧
    (orderOf (2 : ZMod 9) = 6 ∧ orderOf (2 : ZMod 25) = 20) ∧
    (∀ {B : ℕ} {q : ℝ}, 2 ≤ B → 0 < q → q < 1 → ∀ u : LiftState 3 B,
      truncTailOp 3 B q 6 (fun _ => 1) u = q ^ 6 * fullEntryOp 3 B q (fun _ => 1) u ∧
      truncTailOp 3 B q 12 (fun _ => 1) u = q ^ 12 * fullEntryOp 3 B q (fun _ => 1) u) ∧
    (∀ {B : ℕ} {q : ℝ}, 2 ≤ B → 0 < q → q < 1 → ∀ u : LiftState 5 B,
      truncTailOp 5 B q 20 (fun _ => 1) u = q ^ 20 * fullEntryOp 5 B q (fun _ => 1) u) ∧
    (∀ {ι : Type} [Fintype ι] {p : ℕ} {qK ρ_inf ρ_K : ℝ}, qK < 1 →
      ∀ (L_inf Δ_K : (ι → ℝ) → (ι × Fin p → ℝ)) (σ_inf σ_K : ι → Fin p)
        (v_inf v_K ν_inf ν_K : ι → ℝ),
        (∀ i, 0 ≤ ν_inf i) → (∀ i, 0 ≤ ν_K i) →
        (∀ i, 0 ≤ policyApply σ_inf (Δ_K v_K) i) →
        0 < ∑ i, ν_inf i * v_K i → 0 < ∑ i, ν_K i * v_inf i →
        (∀ i, ρ_inf * v_inf i ≤ policyApply σ_K (L_inf v_inf) i) →
        (∀ i, ρ_K * v_K i ≤
          (1 - qK)⁻¹ * (policyApply σ_inf (L_inf v_K) i - policyApply σ_inf (Δ_K v_K) i)) →
        (∀ f, ∑ i, ν_inf i * policyApply σ_inf (L_inf f) i = ρ_inf * ∑ i, ν_inf i * f i) →
        (∀ f, ∑ i, ν_K i * ((1 - qK)⁻¹ *
          (policyApply σ_K (L_inf f) i - policyApply σ_K (Δ_K f) i)) =
          ρ_K * ∑ i, ν_K i * f i) →
        (∑ i, ν_inf i * policyApply σ_inf (Δ_K v_K) i) / (∑ i, ν_inf i * v_K i) - qK * ρ_K ≤
          ρ_inf - ρ_K ∧
        ρ_inf - ρ_K ≤
          (∑ i, ν_K i * policyApply σ_K (Δ_K v_inf) i) / (∑ i, ν_K i * v_inf i) - qK * ρ_K ∧
        ρ_K ≤ ρ_inf / (1 - qK)) ∧
    (∀ {ι : Type} [Fintype ι] {p : ℕ} {qK δ ρ_inf ρ' : ℝ}, 0 < δ →
      ∀ (L_inf Δ_K : (ι → ℝ) →ₗ[ℝ] (ι × Fin p → ℝ)) (σ_inf : ι → Fin p)
        (v_inf v' ν_inf : ι → ℝ) (ρ_fn : ℝ → ℝ) (v_fn : ℝ → ι → ℝ),
        0 < ∑ i, ν_inf i * v_inf i → ρ_fn 0 = ρ_inf → v_fn 0 = v_inf →
        (∀ i t, t ≠ σ_inf i → L_inf v_inf (i, σ_inf i) + δ ≤ L_inf v_inf (i, t)) →
        HasDerivAt ρ_fn ρ' 0 →
        (∀ i, HasDerivAt (fun ε => v_fn ε i) (v' i) 0) →
        (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i,
          ρ_fn ε * v_fn ε i =
            (1 - ε * qK)⁻¹ * (L_inf (v_fn ε) (i, σ_inf i) - ε * Δ_K (v_fn ε) (i, σ_inf i)) ∧
          (∀ t, t ≠ σ_inf i →
            |(1 - ε * qK)⁻¹ * (L_inf (v_fn ε) (i, t) - ε * Δ_K (v_fn ε) (i, t)) -
              L_inf v_inf (i, t)| < δ / 2)) →
        (∀ f, ∑ i, ν_inf i * policyApply σ_inf (L_inf f) i = ρ_inf * ∑ i, ν_inf i * f i) →
        ρ' = qK * ρ_inf -
          (∑ i, ν_inf i * policyApply σ_inf (Δ_K v_inf) i) / (∑ i, ν_inf i * v_inf i)) ∧
    (∀ {qK : ℝ}, 0 < qK → qK < 1 →
      let p_bad : ℝ := 1 / 100
      let w_hi : ℝ := 101 / 100
      p_bad * w_hi = 101 / 10000 ∧ p_bad < 1) :=
  ⟨fun hp hp3 hB hq0 hq1 M v u => truncTailOp_mul_shift_eq hp hp3 hB hq0 hq1 M v u,
   fun hp hp3 hprim hB hq0 hq1 m u => truncTailOp_ones_ord_p2_eq hp hp3 hprim hB hq0 hq1 m u,
   ⟨orderOf_two_mod_9, orderOf_two_mod_25⟩,
   fun hB hq0 hq1 u => certified_ord_p2_witnesses_p3_p5.1 _ hB _ hq0 hq1 u,
   fun hB hq0 hq1 u => certified_ord_p2_witnesses_p3_p5.2 _ hB _ hq0 hq1 u,
   fun hqK_lt L_inf Δ_K σ_inf σ_K v_inf v_K ν_inf ν_K hνi hνk hΔ hpi hpk hbi hbk hdi hdk =>
     let hs := bellman_trunc_diff_sandwich hqK_lt L_inf Δ_K σ_inf σ_K v_inf v_K
       ν_inf ν_K hνi hνk hpi hpk hbi hbk hdi hdk
     ⟨hs.1, hs.2, bellman_trunc_upper_ratio_bound hqK_lt L_inf Δ_K σ_inf σ_K v_inf v_K
       ν_inf ν_K hνi hνk hΔ hpi hpk hbi hbk hdi hdk⟩,
   fun hδ L_inf Δ_K σ_inf v_inf v' ν_inf ρ_fn v_fn hpos hρ0 hv0 hmarg hρd hvd hbev hdi =>
     bellman_hellmann_feynman_deriv hδ L_inf Δ_K σ_inf v_inf v' ν_inf ρ_fn v_fn
       hpos hρ0 hv0 hmarg hρd hvd hbev hdi,
   fun hqK0 hqK1 => ⟨(sb677_zero_truncation_tax_witness hqK0 hqK1).1,
                     (sb677_zero_truncation_tax_witness hqK0 hqK1).2.1⟩⟩

end

end CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichCore
