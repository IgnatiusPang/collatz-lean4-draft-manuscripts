/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovTruncatedBellmanZeroClosureAndFixedPointCapBase
import Mathlib.Tactic

/-!
# Truncated-Bellman Zero-Closure & Fixed-Point Spectral Cap (`SB #695` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib + `SB #693` Base + `SB #695`
Base, zero legacy `#613`/`#614`/`#689` hub imports) formalisation of Wave L9 (`DE-0524`):

1. Universal all-`B ≥ 2` 1-branch rational fixed-point lift `one_branch_fp_lifts_all_B` and
   global Collatz-Wielandt spectral-radius cap `bellman_one_branch_fp_caps_global_rho`
   (`ρ_B^{(K)} ≤ truncWeight p K (2^{-α}) k_*`).
2. Certified `p = 3, K = 4` (`u_* = 13⁻¹`: `w_4 = 1/5` at `α = 1`, `3/85` at `α = 2`) and
   `p = 5, K ∈ {8, 10}` (`u_* = 216⁻¹`: `8/51`, `160/1023`) all-`B ≥ 2` caps.
3. Exact `SB #682` `K = 5` return-step folding (`9/31`) vs. `DE-0523` pre-halving (`6/31`)
   dichotomy on `7 : ZMod 9` (plus `K = 6`: `2/7` vs. `5/21`; `5 : ZMod 9`: `15/31`;
   and `p = 5, K = 12` on `11 : ZMod 25`: `43/273`).
4. Sound pure-`ℕ` elimination-depth certificates proving `aliveSet = ∅` for
   `p = 3, K = 4, B = 3..6` (in `2, 5, 7, 11` steps) and `p = 5, K = 8, B = 3` (in `2` steps).
5. Principal declaration `krasikov_truncated_bellman_zero_closure_and_fixed_point_cap_core`.

Scope note: Exact Side-A operator algebra explaining why truncated Bellman solves hit
1-branch fixed-point caps and `α`-independent zero-closure extinction. Does not close
Collatz (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovTruncatedBellmanZeroClosureAndFixedPointCapCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichBase
open CollatzAnalytic.KrasikovTruncatedBellmanZeroClosureAndFixedPointCapBase

/-! ## 1. Universal All-`B ≥ 2` 1-Branch Fixed-Point Lift & Spectral-Radius Cap -/

/-- Truncated Collatz-Wielandt spectral radius `ρ_B^{(K)}`. -/
def collatzWielandtRho (p B K : ℕ) [NeZero p] (q : ℝ) : ℝ :=
  sSup { ρ : ℝ | ∃ v : EntryState p B → ℝ,
    (∀ i, 0 < v i) ∧ ∀ i, ρ * v i ≤ bellmanTruncOp p B K q v i }

/-- Universal all-`B ≥ 2` 1-branch rational fixed-point lift. -/
theorem one_branch_fp_lifts_all_B {p B K jstar tstar : ℕ} [NeZero p]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hprim : orderOf (2 : ZMod p) = p - 1)
    (hB : 2 ≤ B) (hK : 1 ≤ K)
    (_hjt : (jstar, tstar) ∈ validStepPairs p K)
    (hp_lt : p * 2 ^ jstar < 2 ^ ((p - 1) * (tstar + 1)))
    (hcop : Nat.Coprime (2 ^ ((p - 1) * (tstar + 1)) - p * 2 ^ jstar) p)
    (hD1 : ((2 ^ ((p - 1) * (tstar + 1)) - p * 2 ^ jstar : ℕ) : ZMod p) = 1)
    (huniq : activeBranchesModP2 p K
      ((2 ^ ((p - 1) * (tstar + 1)) - p * 2 ^ jstar : ℕ) : ZMod (p ^ 2))⁻¹ =
      {(jstar, tstar)}) :
    let D : ℕ := 2 ^ ((p - 1) * (tstar + 1)) - p * 2 ^ jstar
    let ustar : LiftState p B := ⟨(D : ZMod (p ^ B))⁻¹, inv_redP_eq_one hp hB hcop hD1⟩
    let istar : EntryState p B := redEntry p B ustar
    ∀ (q : ℝ), 0 < q → q < 1 → ∀ (v : EntryState p B → ℝ),
      truncEntryOp p B K q v ustar =
        truncWeight p K q ((p - 1) * (tstar + 1) - jstar) * v istar := by
  have : NeZero (p ^ B) := ⟨pow_ne_zero B hp.ne_zero⟩
  have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero (B - 1) hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  intro D ustar istar q hq0 hq1 v
  have hDu : (D : ZMod (p ^ B)) * ustar.1 = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime D (p ^ B)).mpr (hcop.pow_right B))
  have hred2 : redP2 p B ustar.1 = (D : ZMod (p ^ 2))⁻¹ := by
    have hmul : (D : ZMod (p ^ 2)) * redP2 p B ustar.1 = 1 := by
      have hr := congrArg (redP2 p B) hDu
      rwa [redP2_mul p B hB, redP2_natCast p B hB,
           show redP2 p B (1 : ZMod (p ^ B)) = 1 by simpa using redP2_natCast p B hB 1] at hr
    have hinv : (D : ZMod (p ^ 2))⁻¹ * (D : ZMod (p ^ 2)) = 1 := by
      rw [mul_comm]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime D (p ^ 2)).mpr (hcop.pow_right 2))
    calc redP2 p B ustar.1 = ((D : ZMod (p ^ 2))⁻¹ * (D : ZMod (p ^ 2))) * redP2 p B ustar.1 := by
          rw [hinv, one_mul]
      _ = (D : ZMod (p ^ 2))⁻¹ * ((D : ZMod (p ^ 2)) * redP2 p B ustar.1) := mul_assoc _ _ _
      _ = (D : ZMod (p ^ 2))⁻¹ := by rw [hmul, mul_one]
  rw [truncEntryOp_eq_finite_pair_sum hp hp3 hprim hB hK hq0 hq1, hred2, huniq,
      Finset.sum_singleton]
  dsimp only
  congr 2
  set w := mulPow2Lift p B ((p - 1) * (tstar + 1)) ustar
  set y := (w.1.val - 1) / p
  have hd_one : (2 : ZMod p) ^ ((p - 1) * (tstar + 1)) = 1 := by
    rw [pow_mul, two_pow_pred_eq_one_zmod hp hp3, one_pow]
  have hw_val_zmod : w.1 = 1 + (p : ZMod (p ^ B)) * (2 : ZMod (p ^ B)) ^ jstar * ustar.1 := by
    rw [mulPow2Lift_val_eq (by omega) hd_one]
    have hc : ((2 : ZMod (p ^ B)) ^ ((p - 1) * (tstar + 1))) =
        (D : ZMod (p ^ B)) + (p : ZMod (p ^ B)) * (2 : ZMod (p ^ B)) ^ jstar := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ B)) (Nat.sub_add_cancel hp_lt.le)
      push_cast at this; exact this.symm
    rw [hc, add_mul, hDu]
  have h_y_zmod : (y : ZMod (p ^ (B - 1))) = (2 : ZMod (p ^ (B - 1))) ^ jstar * istar.1 := by
    set lhs_in : ZMod (p ^ B) := (2 : ZMod (p ^ B)) ^ jstar * ustar.1
    set r : ℕ := ((2 : ZMod (p ^ (B - 1))) ^ jstar * istar.1).val
    have heq_pow : p ^ B = p * p ^ (B - 1) := by rw [← pow_succ']; congr 1; omega
    have hpr_lt : 1 + p * r < p ^ B := by
      have h1 : p * (r + 1) ≤ p * p ^ (B - 1) := Nat.mul_le_mul_left p (ZMod.val_lt _)
      rw [heq_pow]; nlinarith
    have hcast_eq : (lhs_in.val : ZMod (p ^ (B - 1))) =
        (2 : ZMod (p ^ (B - 1))) ^ jstar * istar.1 := by
      dsimp only [lhs_in, istar, redEntry]; simp only [dite_eq_left hB]
      rw [show (2 : ZMod (p ^ B)) ^ jstar * ustar.1 =
          ((2 ^ jstar * ustar.1.val : ℕ) : ZMod (p ^ B)) by
            push_cast; rw [ZMod.natCast_zmod_val],
          ZMod.val_natCast, natCast_mod_dvd_zmod _ (pow_dvd_pow p (Nat.sub_le B 1))]
      push_cast; rfl
    have hmod_r : lhs_in.val % p ^ (B - 1) = r := by
      have := congrArg ZMod.val hcast_eq; rwa [ZMod.val_natCast] at this
    have hdiv_r : p ^ B ∣ p * lhs_in.val - p * r := by
      refine ⟨lhs_in.val / p ^ (B - 1), ?_⟩
      have hsub : lhs_in.val - r = p ^ (B - 1) * (lhs_in.val / p ^ (B - 1)) := by
        have hd := Nat.div_add_mod lhs_in.val (p ^ (B - 1)); rw [hmod_r] at hd; omega
      calc p * lhs_in.val - p * r = p * (lhs_in.val - r) := (Nat.mul_sub_left_distrib _ _ _).symm
        _ = p * (p ^ (B - 1) * (lhs_in.val / p ^ (B - 1))) := by rw [hsub]
        _ = p ^ B * (lhs_in.val / p ^ (B - 1)) := by rw [← mul_assoc, ← heq_pow]
    have heq_z : ((p * lhs_in.val : ℕ) : ZMod (p ^ B)) = ((p * r : ℕ) : ZMod (p ^ B)) := by
      have h0 : ((p * lhs_in.val - p * r : ℕ) : ZMod (p ^ B)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdiv_r
      have := congrArg (· + ((p * r : ℕ) : ZMod (p ^ B))) h0
      have hle_r : r ≤ lhs_in.val := hmod_r ▸ Nat.mod_le _ _
      rwa [zero_add, ← Nat.cast_add, Nat.sub_add_cancel (Nat.mul_le_mul_left p hle_r)] at this
    have hw_nat : w.1 = ((1 + p * r : ℕ) : ZMod (p ^ B)) := by
      rw [hw_val_zmod, mul_assoc, show (p : ZMod (p ^ B)) * lhs_in =
          ((p * lhs_in.val : ℕ) : ZMod (p ^ B)) by push_cast; rw [ZMod.natCast_zmod_val], heq_z]
      push_cast; rfl
    have hy_eq : y = r := by
      dsimp only [y]; rw [hw_nat, ZMod.val_natCast, Nat.mod_eq_of_lt hpr_lt]
      simp [Nat.mul_div_right _ hp.pos]
    rw [hy_eq, ZMod.natCast_zmod_val]
  have hy_p : (y : ZMod p) = (2 : ZMod p) ^ jstar := by
    rw [← redP_natCast p (B - 1) (by omega) y, h_y_zmod, redP_mul, redP_pow, istar.2, mul_one,
        show redP p (B - 1) (2 : ZMod (p ^ (B - 1))) = (2 : ZMod p) by
          simpa using redP_natCast p (B - 1) (by omega) 2]
  apply Subtype.ext
  unfold stepEntry; rw [dite_eq_left ⟨hy_p, hB, hp, hp3⟩]; dsimp only
  rw [h_y_zmod]
  have hcancel : (((twoUnitMod p (B - 1) hp hp3)⁻¹ ^ jstar : (ZMod (p ^ (B - 1)))ˣ) :
      ZMod (p ^ (B - 1))) * (2 : ZMod (p ^ (B - 1))) ^ jstar = 1 := by
    rw [show (2 : ZMod (p ^ (B - 1))) ^ jstar =
        ((twoUnitMod p (B - 1) hp hp3 ^ jstar : (ZMod (p ^ (B - 1)))ˣ) : ZMod (p ^ (B - 1))) by
          simp [twoUnitMod, Units.val_pow_eq_pow_val],
        ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
  rw [← mul_assoc, hcancel, one_mul]

/-- Universal all-`B ≥ 2` 1-branch fixed-point cap on `B_B^{(K)}`, iterates, Collatz-Wielandt
ratios, global `collatzWielandtRho`, and any nonnegative eigenpair with `v i_* > 0`. -/
theorem bellman_one_branch_fp_caps_global_rho {p B K jstar tstar : ℕ} [NeZero p] {α : ℝ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hprim : orderOf (2 : ZMod p) = p - 1)
    (hB : 2 ≤ B) (hK : 1 ≤ K) (hα : 0 < α)
    (hjt : (jstar, tstar) ∈ validStepPairs p K)
    (hp_lt : p * 2 ^ jstar < 2 ^ ((p - 1) * (tstar + 1)))
    (hcop : Nat.Coprime (2 ^ ((p - 1) * (tstar + 1)) - p * 2 ^ jstar) p)
    (hD1 : ((2 ^ ((p - 1) * (tstar + 1)) - p * 2 ^ jstar : ℕ) : ZMod p) = 1)
    (huniq : activeBranchesModP2 p K
      ((2 ^ ((p - 1) * (tstar + 1)) - p * 2 ^ jstar : ℕ) : ZMod (p ^ 2))⁻¹ =
      {(jstar, tstar)}) :
    let q : ℝ := (2 : ℝ) ^ (-α)
    let wcap : ℝ := truncWeight p K q ((p - 1) * (tstar + 1) - jstar)
    let D : ℕ := 2 ^ ((p - 1) * (tstar + 1)) - p * 2 ^ jstar
    let istar : EntryState p B := redEntry p B ⟨(D : ZMod (p ^ B))⁻¹, inv_redP_eq_one hp hB hcop hD1⟩
    (∀ v : EntryState p B → ℝ, bellmanTruncOp p B K q v istar ≤ wcap * v istar) ∧
    (∀ (n : ℕ) (v : EntryState p B → ℝ),
      (bellmanTruncOp p B K q)^[n] v istar ≤ wcap ^ n * v istar) ∧
    (∀ v : EntryState p B → ℝ, (∀ i, 0 < v i) →
      (Finset.univ : Finset (EntryState p B)).inf'
        ⟨istar, Finset.mem_univ istar⟩ (fun i => bellmanTruncOp p B K q v i / v i) ≤ wcap) ∧
    collatzWielandtRho p B K q ≤ wcap ∧
    (∀ (ρ : ℝ) (v : EntryState p B → ℝ), 0 < v istar →
      (∀ i, ρ * v i ≤ bellmanTruncOp p B K q v i) → ρ ≤ wcap) := by
  have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero (B - 1) hp.ne_zero⟩
  intro q wcap D istar
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  have hw_nn : 0 ≤ wcap := truncWeight_nonneg hq0 hq1 hK _
  let ustar : LiftState p B := ⟨(D : ZMod (p ^ B))⁻¹, inv_redP_eq_one hp hB hcop hD1⟩
  have hpt : ∀ v : EntryState p B → ℝ, bellmanTruncOp p B K q v istar ≤ wcap * v istar := fun v =>
    le_trans (bellmanTruncOp_le_truncEntryOp (mem_liftFibre_self ustar))
      (le_of_eq (one_branch_fp_lifts_all_B hp hp3 hprim hB hK hjt hp_lt hcop hD1 huniq q hq0 hq1 v))
  have hiter : ∀ (n : ℕ) (v : EntryState p B → ℝ),
      (bellmanTruncOp p B K q)^[n] v istar ≤ wcap ^ n * v istar := fun n v => by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact le_trans (hpt _) (mul_le_mul_of_nonneg_left ih hw_nn)
  have hpos_cap : ∀ (ρ : ℝ) (v : EntryState p B → ℝ), 0 < v istar →
      (∀ i, ρ * v i ≤ bellmanTruncOp p B K q v i) → ρ ≤ wcap := fun ρ v hpos hsub =>
    le_of_mul_le_mul_right (le_trans (hsub istar) (hpt v)) hpos
  have hrho : collatzWielandtRho p B K q ≤ wcap := csSup_le
    ⟨0, fun _ => 1, fun _ => by norm_num, fun i => by
      rw [zero_mul]
      exact bellmanTruncOp_nonneg hp hp3 hprim hB hK hq0 hq1 (fun _ => by norm_num) i⟩
    (fun ρ ⟨v, hvpos, hsub⟩ => hpos_cap ρ v (hvpos istar) hsub)
  have hcw : ∀ v : EntryState p B → ℝ, (∀ i, 0 < v i) →
      (Finset.univ : Finset (EntryState p B)).inf'
        ⟨istar, Finset.mem_univ istar⟩ (fun i => bellmanTruncOp p B K q v i / v i) ≤ wcap :=
    fun v hvpos => le_trans (Finset.inf'_le _ (Finset.mem_univ istar))
      ((div_le_iff₀ (hvpos istar)).mpr (hpt v))
  exact ⟨hpt, hiter, hcw, hrho, hpos_cap⟩

/-! ## 2. `DE-0523` Pre-Halving Row Sum & Certified `p = 3, 5` Witnesses -/

/-- Exact `DE-0523` pre-halving `H_M^{(K)}` single-step `mod p^2` row sum at `u₂ : ZMod (p^2)`. -/
def prehalvingModP2RowSum (p K : ℕ) (q : ℝ) (u₂ : ZMod (p ^ 2)) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    let w₂ : ZMod (p ^ 2) := (2 : ZMod (p ^ 2)) ^ k * u₂
    if w₂.val % p = 1 ∧ ((w₂.val - 1) / p) % p ≠ 0 then truncWeight p K q k else 0

/-- Exact `SB #682` `mod p^2` row sum (constant vector `v ≡ 1`). -/
def sb682ModP2RowSum (p K : ℕ) (q : ℝ) (u₂ : ZMod (p ^ 2)) : ℝ :=
  ∑ jt ∈ activeBranchesModP2 p K u₂, truncWeight p K q ((p - 1) * (jt.2 + 1) - jt.1)

lemma orderOf_two_mod_3_local : orderOf (2 : ZMod 3) = 2 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 2)]
  exact ⟨by decide, fun m hm hpos => by interval_cases m; decide⟩

lemma orderOf_two_mod_5_local : orderOf (2 : ZMod 5) = 4 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 4)]
  exact ⟨by decide, fun m hm hpos => by interval_cases m <;> decide⟩

lemma inv_13_mod_9 : (13 : ZMod 9)⁻¹ = 7 := by
  have h13 : IsUnit (13 : ZMod 9) := (ZMod.isUnit_iff_coprime 13 9).mpr (by decide)
  have hmul : (13 : ZMod 9) * 7 = 1 := by decide
  calc (13 : ZMod 9)⁻¹ = (13 : ZMod 9)⁻¹ * ((13 : ZMod 9) * 7) := by rw [hmul, mul_one]
    _ = ((13 : ZMod 9)⁻¹ * (13 : ZMod 9)) * 7 := (mul_assoc _ _ _).symm
    _ = 7 := by rw [mul_comm (13 : ZMod 9)⁻¹, ZMod.mul_inv_of_unit _ h13, one_mul]

lemma inv_216_mod_25 : (216 : ZMod 25)⁻¹ = 11 := by
  have h216 : IsUnit (216 : ZMod 25) := (ZMod.isUnit_iff_coprime 216 25).mpr (by decide)
  have hmul : (216 : ZMod 25) * 11 = 1 := by decide
  calc (216 : ZMod 25)⁻¹ = (216 : ZMod 25)⁻¹ * ((216 : ZMod 25) * 11) := by rw [hmul, mul_one]
    _ = ((216 : ZMod 25)⁻¹ * (216 : ZMod 25)) * 11 := (mul_assoc _ _ _).symm
    _ = 11 := by rw [mul_comm (216 : ZMod 25)⁻¹, ZMod.mul_inv_of_unit _ h216, one_mul]

/-- Certified `p = 3, K = 4` all-`B ≥ 2` 1-branch fixed-point cap (`u_* = 13⁻¹`, `w_4 = 1/5` at
`α = 1`, `3/85` at `α = 2`). -/
theorem cert_p3_k4_fp_cap_all_B :
    (∀ B : ℕ, 2 ≤ B → ∀ α : ℝ, 0 < α →
      collatzWielandtRho 3 B 4 ((2 : ℝ) ^ (-α)) ≤ truncWeight 3 4 ((2 : ℝ) ^ (-α)) 4) ∧
    truncWeight 3 4 ((2 : ℝ) ^ (-(1 : ℝ))) 4 = 1 / 5 ∧
    truncWeight 3 4 ((2 : ℝ) ^ (-(2 : ℝ))) 4 = 3 / 85 := by
  refine ⟨fun B hB α hα => ?_, ?_, ?_⟩
  · have huniq : activeBranchesModP2 3 4 ((2 ^ ((3 - 1) * (1 + 1)) - 3 * 2 ^ 0 : ℕ) : ZMod (3 ^ 2))⁻¹ =
        {(0, 1)} := by
      have h13 : ((2 ^ ((3 - 1) * (1 + 1)) - 3 * 2 ^ 0 : ℕ) : ZMod (3 ^ 2))⁻¹ = (7 : ZMod 9) := by
        simpa using inv_13_mod_9
      rw [h13]; decide
    exact (bellman_one_branch_fp_caps_global_rho (p := 3) (B := B) (K := 4)
      (jstar := 0) (tstar := 1) (α := α)
      (by norm_num) (by norm_num) orderOf_two_mod_3_local hB (by norm_num) hα
      (by decide) (by norm_num) (by decide) (by decide) huniq).2.2.2.1
  · unfold truncWeight
    rw [show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num]
    norm_num
  · unfold truncWeight
    rw [show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by norm_num]
    norm_num

/-- Certified `p = 5, K ∈ {8, 10}` all-`B ≥ 2` 1-branch fixed-point caps (`u_* = 216⁻¹`,
`w_5(K = 8) = 8/51`, `w_5(K = 10) = 160/1023` at `α = 1`). -/
theorem cert_p5_k8_k10_fp_cap_all_B :
    (∀ B : ℕ, 2 ≤ B → ∀ α : ℝ, 0 < α →
      collatzWielandtRho 5 B 8 ((2 : ℝ) ^ (-α)) ≤ truncWeight 5 8 ((2 : ℝ) ^ (-α)) 5 ∧
      collatzWielandtRho 5 B 10 ((2 : ℝ) ^ (-α)) ≤ truncWeight 5 10 ((2 : ℝ) ^ (-α)) 5) ∧
    truncWeight 5 8 ((2 : ℝ) ^ (-(1 : ℝ))) 5 = 8 / 51 ∧
    truncWeight 5 10 ((2 : ℝ) ^ (-(1 : ℝ))) 5 = 160 / 1023 := by
  refine ⟨fun B hB α hα => ⟨?_, ?_⟩, ?_, ?_⟩
  · have huniq : activeBranchesModP2 5 8
        ((2 ^ ((5 - 1) * (1 + 1)) - 5 * 2 ^ 3 : ℕ) : ZMod (5 ^ 2))⁻¹ = {(3, 1)} := by
      have h216 : ((2 ^ ((5 - 1) * (1 + 1)) - 5 * 2 ^ 3 : ℕ) : ZMod (5 ^ 2))⁻¹ =
          (11 : ZMod 25) := by simpa using inv_216_mod_25
      rw [h216]; decide
    exact (bellman_one_branch_fp_caps_global_rho (p := 5) (B := B) (K := 8)
      (jstar := 3) (tstar := 1) (α := α)
      (by norm_num) (by norm_num) orderOf_two_mod_5_local hB (by norm_num) hα
      (by decide) (by norm_num) (by decide) (by decide) huniq).2.2.2.1
  · have huniq : activeBranchesModP2 5 10
        ((2 ^ ((5 - 1) * (1 + 1)) - 5 * 2 ^ 3 : ℕ) : ZMod (5 ^ 2))⁻¹ = {(3, 1)} := by
      have h216 : ((2 ^ ((5 - 1) * (1 + 1)) - 5 * 2 ^ 3 : ℕ) : ZMod (5 ^ 2))⁻¹ =
          (11 : ZMod 25) := by simpa using inv_216_mod_25
      rw [h216]; decide
    exact (bellman_one_branch_fp_caps_global_rho (p := 5) (B := B) (K := 10)
      (jstar := 3) (tstar := 1) (α := α)
      (by norm_num) (by norm_num) orderOf_two_mod_5_local hB (by norm_num) hα
      (by decide) (by norm_num) (by decide) (by decide) huniq).2.2.2.1
  · unfold truncWeight; rw [show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num]; norm_num
  · unfold truncWeight; rw [show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num]; norm_num

/-- Exact `SB #682` `K = 5` return-step folding (`9/31`) vs. `DE-0523` pre-halving (`6/31`)
dichotomy on `7 : ZMod 9` (plus `K = 6`: `2/7` vs. `5/21`; `5 : ZMod 9`: `15/31`; and
`p = 5, K = 12` on `11 : ZMod 25`: `43/273`). -/
theorem sb682_k5_folding_vs_prehalving_dichotomy :
    let q : ℝ := 1 / 2
    activeBranchesModP2 3 5 7 = {(0, 1), (1, 2)} ∧
    sb682ModP2RowSum 3 5 q 7 = 9 / 31 ∧
    prehalvingModP2RowSum 3 5 q 7 = 6 / 31 ∧
    sb682ModP2RowSum 3 6 q 7 = 2 / 7 ∧
    prehalvingModP2RowSum 3 6 q 7 = 5 / 21 ∧
    prehalvingModP2RowSum 3 5 q 5 = 15 / 31 ∧
    activeBranchesModP2 5 12 11 = {(0, 2), (3, 1)} ∧
    sb682ModP2RowSum 5 12 q 11 = 43 / 273 := by
  intro q
  have h1 : activeBranchesModP2 3 5 7 = {(0, 1), (1, 2)} := by decide
  have h2 : activeBranchesModP2 3 6 7 = {(0, 1), (1, 2)} := by decide
  have h3 : activeBranchesModP2 5 12 11 = {(0, 2), (3, 1)} := by decide
  have hpre_rw : ∀ (p K n : ℕ) (q : ℝ),
      prehalvingModP2RowSum p K q (n : ZMod (p ^ 2)) =
      ∑ k ∈ Finset.Icc 1 K,
        let w := (2 ^ k * n) % p ^ 2
        if w % p = 1 ∧ (w - 1) / p % p ≠ 0 then truncWeight p K q k else 0 := by
    intro p K n q; unfold prehalvingModP2RowSum
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [show (2 : ZMod (p ^ 2)) ^ k * (n : ZMod (p ^ 2)) =
          ((2 ^ k * n : ℕ) : ZMod (p ^ 2)) by push_cast; rfl, ZMod.val_natCast]
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, h3, ?_⟩
  · unfold sb682ModP2RowSum truncWeight; rw [h1]
    simp only [Finset.sum_pair (by decide : ((0, 1) : ℕ × ℕ) ≠ (1, 2))]; norm_num [q]
  · rw [show (7 : ZMod (3 ^ 2)) = ((7 : ℕ) : ZMod (3 ^ 2)) from rfl, hpre_rw]
    rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
    unfold truncWeight; simp [q]; norm_num
  · unfold sb682ModP2RowSum truncWeight; rw [h2]
    simp only [Finset.sum_pair (by decide : ((0, 1) : ℕ × ℕ) ≠ (1, 2))]; norm_num [q]
  · rw [show (7 : ZMod (3 ^ 2)) = ((7 : ℕ) : ZMod (3 ^ 2)) from rfl, hpre_rw]
    rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
    unfold truncWeight; simp [q]; norm_num
  · rw [show (5 : ZMod (3 ^ 2)) = ((5 : ℕ) : ZMod (3 ^ 2)) from rfl, hpre_rw]
    rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
    unfold truncWeight; simp [q]; norm_num
  · unfold sb682ModP2RowSum truncWeight; rw [h3]
    simp only [Finset.sum_pair (by decide : ((0, 2) : ℕ × ℕ) ≠ (3, 1))]; norm_num [q]

/-! ## 3. Pure-`ℕ` Elimination-Depth Certificates (`alive = 0` for `p = 3, B = 3..6` & `p = 5, B = 3`) -/

/-- Pure-`ℕ` certificate checker for `zeroClosure p B K i₀ = Finset.univ`. -/
def checkElimCertBool (p B K i0 : ℕ) (depths wits : List ℕ) : Bool :=
  let n := p ^ (B - 2)
  let modB := p ^ B
  let modBm1 := p ^ (B - 1)
  let d := p - 1
  let inv2 := (modBm1 + 1) / 2
  (depths.length == n) && (wits.length == n) &&
  (List.range n).all fun idx =>
    let i := idx * p + 1
    let di := depths.getD idx 0
    if i == i0 then di == 0
    else
      let r := wits.getD idx 0
      (r < p) && (di > 0) &&
      (List.range d).all fun j =>
        (List.range ((K + d - 1) / d + 1)).all fun t =>
          let k := d * (t + 1) - j
          if 1 ≤ k && k ≤ K then
            let u := i + r * modBm1
            let w := (2 ^ (d * (t + 1)) * u) % modB
            let y := (w - 1) / p
            if y % p != 0 && (2 ^ j) % p == y % p then
              let pred := (inv2 ^ j * y) % modBm1
              depths.getD (pred / p) di < di
            else true
          else true

/-- Soundness of `checkElimCertBool`: if the certificate holds with max depth `≤ steps`, then
`(zeroPropStep p B K)^[steps] {i₀} = Finset.univ` (hence `aliveSet p B K i₀ = ∅`). -/
theorem elimCert_sound {p B K steps : ℕ} [NeZero p]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hprim : orderOf (2 : ZMod p) = p - 1)
    (hB : 2 ≤ B) (hsteps_le : steps ≤ p ^ (B - 2))
    (i₀ : EntryState p B) (depths wits : List ℕ)
    (hcert : checkElimCertBool p B K i₀.1.val depths wits = true)
    (hmax : ∀ idx < p ^ (B - 2), depths.getD idx 0 ≤ steps) :
    have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero (B - 1) hp.ne_zero⟩
    (zeroPropStep p B K)^[steps] {i₀} = Finset.univ ∧ aliveSet p B K i₀ = ∅ := by
  have : NeZero (p ^ B) := ⟨pow_ne_zero B hp.ne_zero⟩
  have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero (B - 1) hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hodd_m : p ^ (B - 1) % 2 = 1 := by
    have : Odd p := hp.odd_of_ne_two (by omega)
    exact Nat.odd_iff.mp (this.pow)
  have h2inv : (2 : ZMod (p ^ (B - 1))) * (((p ^ (B - 1) + 1) / 2 : ℕ) : ZMod (p ^ (B - 1))) = 1 := by
    have hmul : 2 * ((p ^ (B - 1) + 1) / 2) = p ^ (B - 1) + 1 := by omega
    rw [show (2 : ZMod (p ^ (B - 1))) * (((p ^ (B - 1) + 1) / 2 : ℕ) : ZMod (p ^ (B - 1))) =
        ((2 * ((p ^ (B - 1) + 1) / 2) : ℕ) : ZMod (p ^ (B - 1))) by push_cast; rfl,
        hmul]; simp
  have hall_row : ∀ idx < p ^ (B - 2),
      let i := idx * p + 1
      let di := depths.getD idx 0
      (i = i₀.1.val ∧ di = 0) ∨
      (wits.getD idx 0 < p ∧ 0 < di ∧ ∀ j < p - 1, ∀ t < (K + p - 2) / (p - 1) + 1,
        1 ≤ (p - 1) * (t + 1) - j → (p - 1) * (t + 1) - j ≤ K →
        let u := i + wits.getD idx 0 * p ^ (B - 1)
        let w := (2 ^ ((p - 1) * (t + 1)) * u) % p ^ B
        let y := (w - 1) / p
        y % p ≠ 0 → (2 ^ j) % p = y % p →
        depths.getD ((((p ^ (B - 1) + 1) / 2) ^ j * y) % p ^ (B - 1) / p) di < di) := by
    intro idx hidx
    unfold checkElimCertBool at hcert
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hcert
    have hrow := hcert.2 idx hidx
    dsimp only at hrow ⊢
    by_cases heq : idx * p + 1 = i₀.1.val
    · left; refine ⟨heq, ?_⟩; simpa [heq] using hrow
    · right
      simp only [heq, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range,
                 decide_eq_true_eq] at hrow
      refine ⟨hrow.1.1, hrow.1.2, fun j hj t ht hk1 hk2 hyn h2y => ?_⟩
      have hjt := hrow.2 j hj t (by rwa [show K + (p - 1) - 1 = K + p - 2 by omega])
      have hcond : (1 ≤ (p - 1) * (t + 1) - j ∧ (p - 1) * (t + 1) - j ≤ K) := ⟨hk1, hk2⟩
      simp only [hcond, and_self, ↓reduceIte, hyn, bne_iff_ne, ne_eq, not_false_eq_true,
                 h2y, decide_eq_true_eq] at hjt
      exact hjt
  have hmod1 : ∀ i : EntryState p B, i.1.val % p = 1 := fun i => by
    have hz : (i.1.val : ZMod p) = 1 := by
      have := redP_natCast p (B - 1) (by omega) i.1.val
      rw [ZMod.natCast_zmod_val, i.2] at this; exact this.symm
    have := congrArg ZMod.val hz; rwa [ZMod.val_natCast, ZMod.val_one] at this
  have hidx_lt : ∀ i : EntryState p B, i.1.val / p < p ^ (B - 2) := fun i => by
    have heq : p ^ (B - 1) = p ^ (B - 2) * p := by rw [← pow_succ]; congr 1; omega
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (heq ▸ i.1.val_lt)
  have hidx_eq : ∀ i : EntryState p B, i.1.val / p * p + 1 = i.1.val := fun i => by
    have h1 := Nat.div_add_mod i.1.val p; have h2 := hmod1 i; rw [mul_comm] at h1; omega
  have hmem_depth : ∀ n : ℕ, ∀ i : EntryState p B,
      depths.getD (i.1.val / p) 0 ≤ n → i ∈ (zeroPropStep p B K)^[n] {i₀} := by
    intro n; induction n with
    | zero =>
        intro i hi
        have hdi : depths.getD (i.1.val / p) 0 = 0 := Nat.le_zero.mp hi
        rcases hall_row (i.1.val / p) (hidx_lt i) with ⟨heq, _⟩ | ⟨_, hpos, _⟩
        · have : i = i₀ := Subtype.ext (ZMod.val_injective _ (by rw [← hidx_eq i, heq]))
          simp [this]
        · omega
    | succ n ih =>
        intro i hi
        by_cases hle : depths.getD (i.1.val / p) 0 ≤ n
        · rw [Function.iterate_succ_apply']; exact subset_zeroPropStep _ (ih i hle)
        · have hdeq : depths.getD (i.1.val / p) 0 = n + 1 := by omega
          rcases hall_row (i.1.val / p) (hidx_lt i) with ⟨_, hd0⟩ | ⟨hr, _, hbr⟩
          · omega
          · rw [Function.iterate_succ_apply']
            set r := wits.getD (i.1.val / p) 0
            set u_nat := i.1.val + r * p ^ (B - 1)
            have heq_pow : p ^ B = p * p ^ (B - 1) := by rw [← pow_succ']; congr 1; omega
            have hu_lt : u_nat < p ^ B := by
              have h1 : i.1.val < p ^ (B - 1) := i.1.val_lt
              have h2 : (r + 1) * p ^ (B - 1) ≤ p * p ^ (B - 1) :=
                Nat.mul_le_mul_right _ hr
              rw [add_mul, one_mul] at h2; rw [heq_pow]; dsimp only [u_nat]; omega
            let u : LiftState p B := ⟨(u_nat : ZMod (p ^ B)), by
              rw [redP_natCast p B (by omega), show u_nat = i.1.val + r * p ^ (B - 1) from rfl,
                  Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self,
                  zero_pow (by omega), mul_zero, add_zero, ← redP_natCast p (B - 1) (by omega),
                  ZMod.natCast_zmod_val, i.2]⟩
            have hu_fib : u ∈ liftFibre p B i := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, Subtype.ext ?_⟩
              unfold redEntry; simp only [dite_eq_left hB]
              change ((u_nat : ZMod (p ^ B)).val : ZMod (p ^ (B - 1))) = i.1
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt,
                  show u_nat = i.1.val + r * p ^ (B - 1) from rfl]
              rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_self,
                  mul_zero, add_zero]
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, u, hu_fib, ?_⟩)
            intro pred hpred
            rcases Finset.mem_image.mp hpred with ⟨⟨j, t⟩, hjt, rfl⟩
            have hvp := Finset.mem_filter.mp hjt
            have hprod := Finset.mem_product.mp (Finset.mem_filter.mp hvp.1).1
            have hj := Finset.mem_range.mp hprod.1
            have ht := Finset.mem_range.mp hprod.2
            have hk := (Finset.mem_filter.mp hvp.1).2
            have hact := (mem_activeBranchesModP2_iff_lift_active hp hp3 hprim hB u hvp.1).mp hjt
            set w := mulPow2Lift p B ((p - 1) * (t + 1)) u
            set y := (w.1.val - 1) / p
            have hw_val : w.1.val = (2 ^ ((p - 1) * (t + 1)) * u_nat) % p ^ B := by
              have hd1 : (2 : ZMod p) ^ ((p - 1) * (t + 1)) = 1 := by
                rw [pow_mul, two_pow_pred_eq_one_zmod hp hp3, one_pow]
              rw [mulPow2Lift_val_eq (by omega) hd1,
                  show (2 : ZMod (p ^ B)) ^ ((p - 1) * (t + 1)) * u.1 =
                      ((2 ^ ((p - 1) * (t + 1)) * u_nat : ℕ) : ZMod (p ^ B)) by push_cast; rfl,
                  ZMod.val_natCast]
            have h2y_nat : (2 ^ j) % p = y % p := by
              have hz : (2 : ZMod p) ^ j = (y : ZMod p) := by
                rw [← hact.2]; exact two_pow_stepJ_eq hp hp3 hprim hact.1
              have := congrArg ZMod.val hz
              rw [show (2 : ZMod p) ^ j = ((2 ^ j : ℕ) : ZMod p) by push_cast; rfl,
                  ZMod.val_natCast, ZMod.val_natCast] at this
              exact this
            have hpred_val : (stepEntry p B y j).1.val =
                (((p ^ (B - 1) + 1) / 2) ^ j * y) % p ^ (B - 1) := by
              have hz : (y : ZMod p) = (2 : ZMod p) ^ j := by
                rw [← hact.2]; exact (two_pow_stepJ_eq hp hp3 hprim hact.1).symm
              have hinv_eq : (((twoUnitMod p (B - 1) hp hp3)⁻¹ : (ZMod (p ^ (B - 1)))ˣ) :
                  ZMod (p ^ (B - 1))) = (((p ^ (B - 1) + 1) / 2 : ℕ) : ZMod (p ^ (B - 1))) := by
                set inv_u : ZMod (p ^ (B - 1)) :=
                  (((twoUnitMod p (B - 1) hp hp3)⁻¹ : (ZMod (p ^ (B - 1)))ˣ) : ZMod (p ^ (B - 1)))
                set inv_n : ZMod (p ^ (B - 1)) := (((p ^ (B - 1) + 1) / 2 : ℕ) : ZMod (p ^ (B - 1)))
                have hu2 : (2 : ZMod (p ^ (B - 1))) * inv_u = 1 := by
                  have := Units.mul_inv (twoUnitMod p (B - 1) hp hp3)
                  simp [twoUnitMod, inv_u] at this ⊢
                calc inv_u = (inv_n * (2 : ZMod (p ^ (B - 1)))) * inv_u := by
                        rw [mul_comm inv_n, h2inv, one_mul]
                  _ = inv_n * ((2 : ZMod (p ^ (B - 1))) * inv_u) := mul_assoc _ _ _
                  _ = inv_n := by rw [hu2, mul_one]
              unfold stepEntry; rw [dite_eq_left ⟨hz, hB, hp, hp3⟩]; dsimp only
              rw [Units.val_pow_eq_pow_val, hinv_eq,
                  show (((p ^ (B - 1) + 1) / 2 : ℕ) : ZMod (p ^ (B - 1))) ^ j *
                      (y : ZMod (p ^ (B - 1))) =
                      ((((p ^ (B - 1) + 1) / 2) ^ j * y : ℕ) : ZMod (p ^ (B - 1))) by
                        push_cast; rfl,
                  ZMod.val_natCast]
            have hlt_d := hbr j hj t ht hk.1 hk.2
            dsimp only at hlt_d
            rw [show i.1.val / p * p + 1 + wits.getD (i.1.val / p) 0 * p ^ (B - 1) = u_nat by
                  rw [hidx_eq i]] at hlt_d
            rw [← hw_val] at hlt_d
            have hlt_pred := hlt_d hact.1 h2y_nat
            rw [← hpred_val] at hlt_pred
            have hget_eq : depths.getD ((stepEntry p B y j).1.val / p) 0 =
                depths.getD ((stepEntry p B y j).1.val / p) (depths.getD (i.1.val / p) 0) := by
              have hlen : depths.length = p ^ (B - 2) := by
                unfold checkElimCertBool at hcert
                simp only [Bool.and_eq_true, beq_iff_eq] at hcert; exact hcert.1.1
              have hlt' : (stepEntry p B y j).1.val / p < depths.length :=
                hlen.symm ▸ hidx_lt (stepEntry p B y j)
              simp [List.getD, List.getElem?_eq_getElem hlt']
            refine ih _ ?_
            rw [hget_eq]; omega
  have huniv : (zeroPropStep p B K)^[steps] {i₀} = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun i => hmem_depth steps i (hmax _ (hidx_lt i))
  refine ⟨huniv, ?_⟩
  have hzc : zeroClosure p B K i₀ = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun i => ?_
    have hsub : (zeroPropStep p B K)^[steps] {i₀} ⊆ zeroClosure p B K i₀ := by
      have hm : ∀ a b, a ≤ b → (zeroPropStep p B K)^[a] {i₀} ⊆ (zeroPropStep p B K)^[b] {i₀} :=
        fun a b hab => by
          induction hab with
          | refl => exact Finset.Subset.rfl
          | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (subset_zeroPropStep _)
      exact hm steps (p ^ (B - 2)) hsteps_le
    exact hsub (huniv.symm ▸ Finset.mem_univ i)
  unfold aliveSet; rw [hzc, Finset.sdiff_self]

private def entryOfVal (p B v : ℕ) [NeZero p] (hv : v % p = 1) (hB : 2 ≤ B) : EntryState p B :=
  ⟨(v : ZMod (p ^ (B - 1))), by
    rw [redP_natCast p (B - 1) (by omega), ← ZMod.natCast_mod v p, hv]; simp⟩

/-- Certified `alive = 0` witnesses for `p = 3, K = 4, B = 3..6` (`2, 5, 7, 11` steps) and
`p = 5, K = 8, B = 3` (`2` steps). -/
theorem certified_zero_closure_alive_empty :
    (zeroPropStep 3 3 4)^[2] {entryOfVal 3 3 7 (by decide) (by norm_num)} = Finset.univ ∧
    aliveSet 3 3 4 (entryOfVal 3 3 7 (by decide) (by norm_num)) = ∅ ∧
    (zeroPropStep 3 4 4)^[5] {entryOfVal 3 4 25 (by decide) (by norm_num)} = Finset.univ ∧
    aliveSet 3 4 4 (entryOfVal 3 4 25 (by decide) (by norm_num)) = ∅ ∧
    (zeroPropStep 3 5 4)^[7] {entryOfVal 3 5 25 (by decide) (by norm_num)} = Finset.univ ∧
    aliveSet 3 5 4 (entryOfVal 3 5 25 (by decide) (by norm_num)) = ∅ ∧
    (zeroPropStep 3 6 4)^[11] {entryOfVal 3 6 187 (by decide) (by norm_num)} = Finset.univ ∧
    aliveSet 3 6 4 (entryOfVal 3 6 187 (by decide) (by norm_num)) = ∅ ∧
    (zeroPropStep 5 3 8)^[2] {entryOfVal 5 3 11 (by decide) (by norm_num)} = Finset.univ ∧
    aliveSet 5 3 8 (entryOfVal 5 3 11 (by decide) (by norm_num)) = ∅ := by
  have h33 := elimCert_sound (p := 3) (B := 3) (K := 4) (steps := 2)
    (by norm_num) (by norm_num) orderOf_two_mod_3_local (by norm_num) (by norm_num)
    (entryOfVal 3 3 7 (by decide) (by norm_num)) [2, 1, 0] [1, 0, 0]
    (by decide) (by decide)
  have h34 := elimCert_sound (p := 3) (B := 4) (K := 4) (steps := 5)
    (by norm_num) (by norm_num) orderOf_two_mod_3_local (by norm_num) (by norm_num)
    (entryOfVal 3 4 25 (by decide) (by norm_num))
    [5, 1, 4, 3, 2, 2, 4, 4, 0] [1, 2, 0, 0, 2, 0, 0, 2, 0]
    (by decide) (by decide)
  have h35 := elimCert_sound (p := 3) (B := 5) (K := 4) (steps := 7)
    (by norm_num) (by norm_num) orderOf_two_mod_3_local (by norm_num) (by norm_num)
    (entryOfVal 3 5 25 (by decide) (by norm_num))
    [7, 3, 5, 4, 6, 2, 5, 7, 0, 7, 6, 6, 7, 3, 3, 7, 6, 6, 6, 1, 7, 6, 2, 6, 7, 5, 3]
    [2, 1, 2, 1, 2, 2, 0, 0, 0, 1, 2, 0, 0, 0, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 0, 0]
    (by decide) (by decide)
  have h36 := elimCert_sound (p := 3) (B := 6) (K := 4) (steps := 11)
    (by norm_num) (by norm_num) orderOf_two_mod_3_local (by norm_num) (by norm_num)
    (entryOfVal 3 6 187 (by decide) (by norm_num))
    [9, 4, 9, 9, 8, 4, 6, 8, 8, 10, 9, 7, 8, 3, 3, 10, 10, 8, 10, 4, 9, 9, 4, 8, 10, 6, 3,
     10, 3, 8, 5, 9, 8, 9, 10, 4, 9, 8, 11, 9, 4, 8, 10, 11, 9, 7, 8, 10, 9, 2, 7, 11, 8, 4,
     8, 8, 6, 8, 7, 2, 9, 9, 0, 9, 7, 10, 9, 8, 4, 10, 7, 7, 11, 1, 8, 7, 8, 9, 9, 9, 8]
    [2, 1, 0, 0, 2, 0, 1, 0, 1, 2, 2, 1, 2, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 0,
     0, 0, 0, 0, 2, 2, 2, 0, 0, 1, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2,
     2, 1, 2, 2, 2, 0, 1, 1, 0, 2, 1, 2, 0, 1, 2, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 1]
    (by decide) (by decide)
  have h53 := elimCert_sound (p := 5) (B := 3) (K := 8) (steps := 2)
    (by norm_num) (by norm_num) orderOf_two_mod_5_local (by norm_num) (by norm_num)
    (entryOfVal 5 3 11 (by decide) (by norm_num))
    [1, 2, 0, 2, 1] [2, 2, 0, 0, 1]
    (by decide) (by decide)
  exact ⟨h33.1, h33.2, h34.1, h34.2, h35.1, h35.2, h36.1, h36.2, h53.1, h53.2⟩

/-! ## 4. Principal `SB #695` Bundle -/

/-- Principal `SB #695` bundle: finite-`K` truncated Bellman operator identity, `α`-independent
Knaster-Tarski zero-closure and survival fixed-point soundness, universal all-`B ≥ 2` 1-branch
rational fixed-point spectral-radius cap, certified `p = 3, K = 4` (`1/5`, `3/85`) and
`p = 5, K ∈ {8, 10}` (`8/51`, `160/1023`) caps, exact `SB #682` `K = 5` return-step folding
(`9/31`) vs. `DE-0523` pre-halving (`6/31`) dichotomy (plus `K = 6` and `p = 5, K = 12`), and
certified `alive = 0` extinction witnesses (`p = 3, B = 3..6`; `p = 5, B = 3`).
Non-closing for `Q1` and Collatz (`collatz_conjecture_closed = false`). -/
theorem krasikov_truncated_bellman_zero_closure_and_fixed_point_cap_core :
    (∀ {p K : ℕ} {q : ℝ}, 0 < q → q < 1 → 1 ≤ K →
      ∑ k ∈ Finset.Icc 1 K, truncWeight p K q k = (p : ℝ)) ∧
    (∀ {p B K : ℕ} {q : ℝ}, p.Prime → 3 ≤ p → orderOf (2 : ZMod p) = p - 1 →
      2 ≤ B → 1 ≤ K → 0 < q → q < 1 → ∀ (v : EntryState p B → ℝ) (u : LiftState p B),
        truncEntryOp p B K q v u =
          ∑ jt ∈ activeBranchesModP2 p K (redP2 p B u.1),
            let w := mulPow2Lift p B ((p - 1) * (jt.2 + 1)) u
            truncWeight p K q ((p - 1) * (jt.2 + 1) - jt.1) *
              v (stepEntry p B ((w.1.val - 1) / p) jt.1)) ∧
    (∀ {p B K : ℕ} [NeZero p] {q ρ : ℝ}, p.Prime → 3 ≤ p → orderOf (2 : ZMod p) = p - 1 →
      2 ≤ B → 1 ≤ K → 0 < q → q < 1 → 0 < ρ →
      ∀ (v : EntryState p B → ℝ), (∀ i, 0 ≤ v i) →
        (∀ i, ρ * v i ≤ bellmanTruncOp p B K q v i) →
        ∀ i₀ : EntryState p B, v i₀ = 0 →
          (∀ i ∈ zeroClosure p B K i₀, v i = 0) ∧
          (aliveSet p B K i₀ = ∅ → ∀ i, v i = 0)) ∧
    ((∀ B : ℕ, 2 ≤ B → ∀ α : ℝ, 0 < α →
      collatzWielandtRho 3 B 4 ((2 : ℝ) ^ (-α)) ≤ truncWeight 3 4 ((2 : ℝ) ^ (-α)) 4) ∧
      truncWeight 3 4 ((2 : ℝ) ^ (-(1 : ℝ))) 4 = 1 / 5 ∧
      truncWeight 3 4 ((2 : ℝ) ^ (-(2 : ℝ))) 4 = 3 / 85) ∧
    ((∀ B : ℕ, 2 ≤ B → ∀ α : ℝ, 0 < α →
      collatzWielandtRho 5 B 8 ((2 : ℝ) ^ (-α)) ≤ truncWeight 5 8 ((2 : ℝ) ^ (-α)) 5 ∧
      collatzWielandtRho 5 B 10 ((2 : ℝ) ^ (-α)) ≤ truncWeight 5 10 ((2 : ℝ) ^ (-α)) 5) ∧
      truncWeight 5 8 ((2 : ℝ) ^ (-(1 : ℝ))) 5 = 8 / 51 ∧
      truncWeight 5 10 ((2 : ℝ) ^ (-(1 : ℝ))) 5 = 160 / 1023) ∧
    (let q : ℝ := 1 / 2
     activeBranchesModP2 3 5 7 = {(0, 1), (1, 2)} ∧
     sb682ModP2RowSum 3 5 q 7 = 9 / 31 ∧
     prehalvingModP2RowSum 3 5 q 7 = 6 / 31 ∧
     sb682ModP2RowSum 3 6 q 7 = 2 / 7 ∧
     prehalvingModP2RowSum 3 6 q 7 = 5 / 21 ∧
     prehalvingModP2RowSum 3 5 q 5 = 15 / 31 ∧
     activeBranchesModP2 5 12 11 = {(0, 2), (3, 1)} ∧
     sb682ModP2RowSum 5 12 q 11 = 43 / 273) ∧
    (aliveSet 3 3 4 ⟨(7 : ZMod (3 ^ 2)), (entryOfVal 3 3 7 (by decide) (by norm_num)).2⟩ = ∅ ∧
     aliveSet 3 4 4 ⟨(25 : ZMod (3 ^ 3)), (entryOfVal 3 4 25 (by decide) (by norm_num)).2⟩ = ∅ ∧
     aliveSet 3 5 4 ⟨(25 : ZMod (3 ^ 4)), (entryOfVal 3 5 25 (by decide) (by norm_num)).2⟩ = ∅ ∧
     aliveSet 3 6 4 ⟨(187 : ZMod (3 ^ 5)), (entryOfVal 3 6 187 (by decide) (by norm_num)).2⟩ = ∅ ∧
     aliveSet 5 3 8 ⟨(11 : ZMod (5 ^ 2)), (entryOfVal 5 3 11 (by decide) (by norm_num)).2⟩ = ∅) :=
  ⟨fun hq0 hq1 hK => truncWeight_sum_eq_p hq0 hq1 hK,
   fun hp hp3 hprim hB hK hq0 hq1 v u =>
     truncEntryOp_eq_finite_pair_sum hp hp3 hprim hB hK hq0 hq1 v u,
   fun hp hp3 hprim hB hK hq0 hq1 hρ v hv hsub i₀ hi0 =>
     bellman_zero_closure_sound hp hp3 hprim hB hK hq0 hq1 hρ v hv hsub i₀ hi0,
   cert_p3_k4_fp_cap_all_B,
   cert_p5_k8_k10_fp_cap_all_B,
   sb682_k5_folding_vs_prehalving_dichotomy,
   ⟨certified_zero_closure_alive_empty.2.1,
    certified_zero_closure_alive_empty.2.2.2.1,
    certified_zero_closure_alive_empty.2.2.2.2.2.1,
    certified_zero_closure_alive_empty.2.2.2.2.2.2.2.1,
    certified_zero_closure_alive_empty.2.2.2.2.2.2.2.2.2⟩⟩

end

end CollatzAnalytic.KrasikovTruncatedBellmanZeroClosureAndFixedPointCapCore
