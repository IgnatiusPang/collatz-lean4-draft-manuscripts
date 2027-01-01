/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedTotalShellCoarseFibreBase
import CollatzAnalytic.FixedTotalShellCoarseFibreLiftHitsBase
import Mathlib.Tactic

/-!
# Coarse-Fibre Telescoping Atom Floor and `SB #765` Core (`SB #765`, File 3)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) establishing:

1. **All-depth finite telescoping product floor theorem (`shell_coarse_fibre_telescoping_floor`):**
   for every prime `p`, every `1 ≤ m0 ≤ m`, every coarse floor `c0 ≥ 0` on `unitModPPow p m0`, and
   every per-step defect profile `δ : ℕ → ℝ` with `0 ≤ δ k ≤ 1` bounding
   `√(p * E_fibre(k → k + 1, v)) ≤ δ k` on all positive-mass coarse fibres `v ∈ unitModPPow p k`,
   `c0 * ∏ k ∈ Finset.Ico m0 m, (1 - δ k) ≤ φ(p ^ m) * P_m(r)` for every `r ∈ unitModPPow p m`.
2. **Mixture coupling (`shell_coarse_fibre_telescoping_implies_mixture_floor`):**
   connects directly to `SB #764`'s `shell_proj_window_floor_implies_mixture_floor` for
   `tiltedProjectedSyracuseLawP`.
3. **Pure-kernel concrete witnesses (zero `native_decide`):**
   - `p = 3, s = 5, 7`: exact values `-(1 / 3)` and `-(16 / 75)` (reusing `SB #764` at `s = 5`).
   - `p = 5, s = 7, 8, 9`: exact values `0`, `-(40 / 441)`, and `5 / 98 > 0` (positive flip).
   - `p = 3, n = 3, m0 = 1, m = 2, s = 7`: exact non-zero within-fibre excesses `1/6` and `2/27`
     yielding strictly positive `L² → L^∞` lower bounds on every `v ∈ unitModPPow 3 1` and a
     strictly positive telescoping atom floor on every `r ∈ unitModPPow 3 2`.
4. **Principal `SB #765` exported bundle
   (`sb765_fixed_total_shell_coarse_fibre_telescoping_core`).**

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset
open scoped BigOperators

/-! ## Section 1: All-Depth Finite Telescoping Product Floor and Mixture Coupling -/

/-- **All-Depth Finite Telescoping Product Floor Theorem:**
iterating the one-step coarse-fibre `L² → L^∞` bound across `k ∈ Finset.Ico m0 m` transfers a
coarse uniform floor `c0` at level `m0` to the multiplicative product floor
`c0 * ∏ k ∈ Finset.Ico m0 m, (1 - δ k)` at level `m`. -/
theorem shell_coarse_fibre_telescoping_floor {p : ℕ} (hp : p.Prime) (c : ℤ)
    {n m0 m s : ℕ} {c0 : ℝ} (δ : ℕ → ℝ)
    (hm0 : 1 ≤ m0) (hm0m : m0 ≤ m) (hc0 : 0 ≤ c0)
    (hbase : ∀ v ∈ unitModPPow p m0,
      c0 ≤ (phiPPow p m0 : ℝ) * shellModProjProbP p c n m0 s v)
    (hδ_bounds : ∀ k ∈ Finset.Ico m0 m, 0 ≤ δ k ∧ δ k ≤ 1)
    (hδ_step : ∀ k ∈ Finset.Ico m0 m, ∀ v ∈ unitModPPow p k,
      0 < shellModProjProbP p c n k s v →
        Real.sqrt ((p : ℝ) * shellCoarseFibreL2Excess p c n k (k + 1) s v) ≤ δ k) :
    ∀ r ∈ unitModPPow p m,
      c0 * (∏ k ∈ Finset.Ico m0 m, (1 - δ k)) ≤
        (phiPPow p m : ℝ) * shellModProjProbP p c n m s r := by
  induction m, hm0m using Nat.le_induction with
  | base =>
    intro r hr
    simpa only [Finset.Ico_self, Finset.prod_empty, mul_one] using hbase r hr
  | succ m hm ih =>
    intro r hr
    have hsplit : Finset.Ico m0 (m + 1) = insert m (Finset.Ico m0 m) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hm_not : m ∉ Finset.Ico m0 m := by simp
    have hm_mem : m ∈ Finset.Ico m0 (m + 1) := Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_self m⟩
    have hsub : ∀ k ∈ Finset.Ico m0 m, k ∈ Finset.Ico m0 (m + 1) := fun k hk =>
      Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2⟩
    have hprod_nn : 0 ≤ ∏ k ∈ Finset.Ico m0 m, (1 - δ k) :=
      Finset.prod_nonneg fun k hk => by linarith [(hδ_bounds k (hsub k hk)).2]
    set cm : ℝ := c0 * (∏ k ∈ Finset.Ico m0 m, (1 - δ k))
    have hprev : ∀ v ∈ unitModPPow p m,
        cm ≤ (phiPPow p m : ℝ) * shellModProjProbP p c n m s v :=
      ih (fun k hk => hδ_bounds k (hsub k hk)) (fun k hk => hδ_step k (hsub k hk))
    have hv : r % p ^ m ∈ unitModPPow p m :=
      (univP_mem_unitModPPow_iff hp).mpr
        ⟨Nat.mod_lt _ (pow_pos hp.pos _),
         univP_ndvd_mod (by omega) ((univP_mem_unitModPPow_iff hp).mp hr).2⟩
    have hδm := hδ_bounds m hm_mem
    have hr_fib : r ∈ coarseFibreUnits p m (m + 1) (r % p ^ m) :=
      Finset.mem_filter.mpr ⟨hr, rfl⟩
    rw [hsplit, Finset.prod_insert hm_not,
      show c0 * ((1 - δ m) * ∏ k ∈ Finset.Ico m0 m, (1 - δ k)) = cm * (1 - δ m) by
        dsimp only [cm]; ring]
    by_cases hpm0 : shellModProjProbP p c n m s (r % p ^ m) = 0
    · have hcm0 : cm = 0 := by
        have hle := hprev _ hv; rw [hpm0, mul_zero] at hle
        exact le_antisymm hle (mul_nonneg hc0 hprod_nn)
      rw [hcm0, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (shellModProjProbP_nonneg p c n (m + 1) s r)
    · have hpm_pos : 0 < shellModProjProbP p c n m s (r % p ^ m) :=
        lt_of_le_of_ne (shellModProjProbP_nonneg p c n m s _) (Ne.symm hpm0)
      have hlinf := shellCoarseFibreCondProb_linf_lower_bound hp c (n := n) (s := s) hr_fib
      rw [show m + 1 - m = 1 by omega, pow_one] at hlinf
      have hdef := hδ_step m hm_mem (r % p ^ m) hv hpm_pos
      have hcond : 1 - δ m ≤ (p : ℝ) * shellCoarseFibreCondProb p c n m (m + 1) s (r % p ^ m) r := by
        linarith
      have hphi_pos : (0 : ℝ) < (phiPPow p m : ℝ) := by
        unfold phiPPow
        have : 0 < (p - 1) * p ^ (m - 1) :=
          Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
        exact_mod_cast this
      have hphi_eq : (phiPPow p (m + 1) : ℝ) = (phiPPow p m : ℝ) * (p : ℝ) := by
        have hnat := phiPPow_eq_mul_pow (p := p) (m0 := m) (m := m + 1) (by omega) (Nat.le_succ m)
        simpa [show m + 1 - m = 1 by omega] using (congrArg (fun t : ℕ => (t : ℝ)) hnat)
      have hmul_id : (phiPPow p m : ℝ) * shellModProjProbP p c n m s (r % p ^ m) *
          ((p : ℝ) * shellCoarseFibreCondProb p c n m (m + 1) s (r % p ^ m) r) =
          (phiPPow p (m + 1) : ℝ) * shellModProjProbP p c n (m + 1) s r := by
        rw [hphi_eq]; unfold shellCoarseFibreCondProb; field_simp [hpm0]
      calc cm * (1 - δ m)
          ≤ (phiPPow p m : ℝ) * shellModProjProbP p c n m s (r % p ^ m) * (1 - δ m) :=
            mul_le_mul_of_nonneg_right (hprev _ hv) (by linarith)
        _ ≤ (phiPPow p m : ℝ) * shellModProjProbP p c n m s (r % p ^ m) *
              ((p : ℝ) * shellCoarseFibreCondProb p c n m (m + 1) s (r % p ^ m) r) :=
            mul_le_mul_of_nonneg_left hcond (mul_nonneg hphi_pos.le hpm_pos.le)
        _ = (phiPPow p (m + 1) : ℝ) * shellModProjProbP p c n (m + 1) s r := hmul_id

/-- **Telescoping-to-Tilted-Mixture Coupling (`SB #765 × SB #764`):**
a uniform coarse-fibre telescoping defect profile across a negative-binomial shell window `W`
forces a strictly positive multiplicative floor on `tiltedProjectedSyracuseLawP p c α n m r`. -/
theorem shell_coarse_fibre_telescoping_implies_mixture_floor {p : ℕ} (hp : p.Prime)
    {c : ℤ} {α η c0 : ℝ} {n m0 m : ℕ} (δ : ℕ → ℝ) (W : Finset ℕ)
    (hα : 0 < α) (hm0 : 1 ≤ m0) (hm0m : m0 ≤ m) (hmn : m ≤ n) (hc0 : 0 ≤ c0)
    (hδ_bounds : ∀ k ∈ Finset.Ico m0 m, 0 ≤ δ k ∧ δ k ≤ 1)
    (hW_mass : η ≤ ∑ j ∈ W, negBinomShellWeight α n (n + j))
    (hW_base : ∀ j ∈ W, ∀ v ∈ unitModPPow p m0,
      c0 ≤ (phiPPow p m0 : ℝ) * shellModProjProbP p c n m0 (n + j) v)
    (hW_step : ∀ j ∈ W, ∀ k ∈ Finset.Ico m0 m, ∀ v ∈ unitModPPow p k,
      0 < shellModProjProbP p c n k (n + j) v →
        Real.sqrt ((p : ℝ) * shellCoarseFibreL2Excess p c n k (k + 1) (n + j) v) ≤ δ k) :
    ∀ r ∈ unitModPPow p m,
      η * (c0 * ∏ k ∈ Finset.Ico m0 m, (1 - δ k)) ≤
        (phiPPow p m : ℝ) * tiltedProjectedSyracuseLawP p c α n m r := by
  intro r hr
  have hℓ_nn : 0 ≤ c0 * ∏ k ∈ Finset.Ico m0 m, (1 - δ k) :=
    mul_nonneg hc0 (Finset.prod_nonneg fun k hk => by linarith [(hδ_bounds k hk).2])
  exact shell_proj_window_floor_implies_mixture_floor hα hℓ_nn (by omega) r W hW_mass
    fun j hj => shell_coarse_fibre_telescoping_floor hp c δ hm0 hm0m hc0
      (hW_base j hj) hδ_bounds (hW_step j hj) r hr

/-! ## Section 2: Pure-Kernel Concrete Witnesses -/

theorem shellPrimL2SqSameCosetCross_p3_n2_s7 (c : ℤ) :
    n3CrossPosHits 3 7 = 2 ∧ n3CrossNegOnlyHits 3 7 = 12 ∧
    shellPrimL2SqSameCosetCross 3 c 2 7 = -(16 / 75 : ℝ) := by
  have hpos : n3CrossPosHits 3 7 = 2 := by
    unfold n3CrossPosHits sameCosetCrossPairs n2LiftResNat; decide
  have hneg : n3CrossNegOnlyHits 3 7 = 12 := by
    unfold n3CrossNegOnlyHits sameCosetCrossPairs n2LiftResNat; decide
  refine ⟨hpos, hneg, ?_⟩
  rw [shellPrimL2Sq_n3_cross_eq_lift_hits (by decide) (by decide) orderOf_two_zmod_nine c
    (by decide), hpos, hneg]
  norm_num [show Nat.choose 6 2 = 15 by decide]

theorem shellPrimL2SqSameCosetCross_p5_n2_s8_s9 (c : ℤ) :
    n3CrossPosHits 5 8 = 0 ∧ n3CrossNegOnlyHits 5 8 = 2 ∧
    shellPrimL2SqSameCosetCross 5 c 2 8 = -(40 / 441 : ℝ) ∧
    n3CrossPosHits 5 9 = 2 ∧ n3CrossNegOnlyHits 5 9 = 6 ∧
    shellPrimL2SqSameCosetCross 5 c 2 9 = (5 / 98 : ℝ) ∧
    0 < shellPrimL2SqSameCosetCross 5 c 2 9 := by
  have hp5 : Nat.Prime 5 := by decide
  have hpos8 : n3CrossPosHits 5 8 = 0 := by
    unfold n3CrossPosHits sameCosetCrossPairs n2LiftResNat; decide
  have hneg8 : n3CrossNegOnlyHits 5 8 = 2 := by
    unfold n3CrossNegOnlyHits sameCosetCrossPairs n2LiftResNat; decide
  have hpos9 : n3CrossPosHits 5 9 = 2 := by
    have hpairs : sameCosetCrossPairs 5 2 9 = {(1, 5), (2, 6), (3, 7), (5, 1), (6, 2), (7, 3)} := by
      unfold sameCosetCrossPairs; decide
    have h15 : (∑ j₁ ∈ Finset.Icc 1 7, ∑ j₂ ∈ Finset.Icc 1 3,
        if 2 ^ 5 * n2LiftResNat 5 8 j₁ ≡ 2 ^ 1 * n2LiftResNat 5 4 j₂ [MOD 125] then 1 else 0) = 1 := by
      unfold n2LiftResNat; decide
    have h26 : (∑ j₁ ∈ Finset.Icc 1 6, ∑ j₂ ∈ Finset.Icc 1 2,
        if 2 ^ 6 * n2LiftResNat 5 7 j₁ ≡ 2 ^ 2 * n2LiftResNat 5 3 j₂ [MOD 125] then 1 else 0) = 0 := by
      unfold n2LiftResNat; decide
    have h37 : (∑ j₁ ∈ Finset.Icc 1 5, ∑ j₂ ∈ Finset.Icc 1 1,
        if 2 ^ 7 * n2LiftResNat 5 6 j₁ ≡ 2 ^ 3 * n2LiftResNat 5 2 j₂ [MOD 125] then 1 else 0) = 0 := by
      unfold n2LiftResNat; decide
    have h51 : (∑ j₁ ∈ Finset.Icc 1 3, ∑ j₂ ∈ Finset.Icc 1 7,
        if 2 ^ 1 * n2LiftResNat 5 4 j₁ ≡ 2 ^ 5 * n2LiftResNat 5 8 j₂ [MOD 125] then 1 else 0) = 1 := by
      unfold n2LiftResNat; decide
    have h62 : (∑ j₁ ∈ Finset.Icc 1 2, ∑ j₂ ∈ Finset.Icc 1 6,
        if 2 ^ 2 * n2LiftResNat 5 3 j₁ ≡ 2 ^ 6 * n2LiftResNat 5 7 j₂ [MOD 125] then 1 else 0) = 0 := by
      unfold n2LiftResNat; decide
    have h73 : (∑ j₁ ∈ Finset.Icc 1 1, ∑ j₂ ∈ Finset.Icc 1 5,
        if 2 ^ 3 * n2LiftResNat 5 2 j₁ ≡ 2 ^ 7 * n2LiftResNat 5 6 j₂ [MOD 125] then 1 else 0) = 0 := by
      unfold n2LiftResNat; decide
    unfold n3CrossPosHits
    rw [hpairs, show (5 : ℕ) ^ 3 = 125 by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only
    rw [h15, h26, h37, h51, h62, h73]; rfl
  have hneg9 : n3CrossNegOnlyHits 5 9 = 6 := by
    have hpairs : sameCosetCrossPairs 5 2 9 = {(1, 5), (2, 6), (3, 7), (5, 1), (6, 2), (7, 3)} := by
      unfold sameCosetCrossPairs; decide
    have h15 : (∑ j₁ ∈ Finset.Icc 1 7, ∑ j₂ ∈ Finset.Icc 1 3,
        if ¬ (2 ^ 5 * n2LiftResNat 5 8 j₁ ≡ 2 ^ 1 * n2LiftResNat 5 4 j₂ [MOD 125]) ∧
           (2 ^ 5 * n2LiftResNat 5 8 j₁ ≡ 2 ^ 1 * n2LiftResNat 5 4 j₂ [MOD 25]) then 1 else 0) = 2 := by
      unfold n2LiftResNat; decide
    have h26 : (∑ j₁ ∈ Finset.Icc 1 6, ∑ j₂ ∈ Finset.Icc 1 2,
        if ¬ (2 ^ 6 * n2LiftResNat 5 7 j₁ ≡ 2 ^ 2 * n2LiftResNat 5 3 j₂ [MOD 125]) ∧
           (2 ^ 6 * n2LiftResNat 5 7 j₁ ≡ 2 ^ 2 * n2LiftResNat 5 3 j₂ [MOD 25]) then 1 else 0) = 1 := by
      unfold n2LiftResNat; decide
    have h37 : (∑ j₁ ∈ Finset.Icc 1 5, ∑ j₂ ∈ Finset.Icc 1 1,
        if ¬ (2 ^ 7 * n2LiftResNat 5 6 j₁ ≡ 2 ^ 3 * n2LiftResNat 5 2 j₂ [MOD 125]) ∧
           (2 ^ 7 * n2LiftResNat 5 6 j₁ ≡ 2 ^ 3 * n2LiftResNat 5 2 j₂ [MOD 25]) then 1 else 0) = 0 := by
      unfold n2LiftResNat; decide
    have h51 : (∑ j₁ ∈ Finset.Icc 1 3, ∑ j₂ ∈ Finset.Icc 1 7,
        if ¬ (2 ^ 1 * n2LiftResNat 5 4 j₁ ≡ 2 ^ 5 * n2LiftResNat 5 8 j₂ [MOD 125]) ∧
           (2 ^ 1 * n2LiftResNat 5 4 j₁ ≡ 2 ^ 5 * n2LiftResNat 5 8 j₂ [MOD 25]) then 1 else 0) = 2 := by
      unfold n2LiftResNat; decide
    have h62 : (∑ j₁ ∈ Finset.Icc 1 2, ∑ j₂ ∈ Finset.Icc 1 6,
        if ¬ (2 ^ 2 * n2LiftResNat 5 3 j₁ ≡ 2 ^ 6 * n2LiftResNat 5 7 j₂ [MOD 125]) ∧
           (2 ^ 2 * n2LiftResNat 5 3 j₁ ≡ 2 ^ 6 * n2LiftResNat 5 7 j₂ [MOD 25]) then 1 else 0) = 1 := by
      unfold n2LiftResNat; decide
    have h73 : (∑ j₁ ∈ Finset.Icc 1 1, ∑ j₂ ∈ Finset.Icc 1 5,
        if ¬ (2 ^ 3 * n2LiftResNat 5 2 j₁ ≡ 2 ^ 7 * n2LiftResNat 5 6 j₂ [MOD 125]) ∧
           (2 ^ 3 * n2LiftResNat 5 2 j₁ ≡ 2 ^ 7 * n2LiftResNat 5 6 j₂ [MOD 25]) then 1 else 0) = 0 := by
      unfold n2LiftResNat; decide
    unfold n3CrossNegOnlyHits
    rw [hpairs, show (5 : ℕ) ^ 3 = 125 by decide, show (5 : ℕ) ^ 2 = 25 by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only
    rw [h15, h26, h37, h51, h62, h73]; rfl
  have hv8 : shellPrimL2SqSameCosetCross 5 c 2 8 = -(40 / 441 : ℝ) := by
    rw [shellPrimL2Sq_n3_cross_eq_lift_hits hp5 (by decide) orderOf_two_zmod_twentyfive c
      (by decide), hpos8, hneg8]
    norm_num [show Nat.choose 7 2 = 21 by decide]
  have hv9 : shellPrimL2SqSameCosetCross 5 c 2 9 = (5 / 98 : ℝ) := by
    rw [shellPrimL2Sq_n3_cross_eq_lift_hits hp5 (by decide) orderOf_two_zmod_twentyfive c
      (by decide), hpos9, hneg9]
    norm_num [show Nat.choose 8 2 = 28 by decide]
  refine And.intro hpos8 (And.intro hneg8 (And.intro hv8 (And.intro hpos9 (And.intro hneg9
    (And.intro hv9 ?_)))))
  rw [hv9]; norm_num

/-- Exact mod-`p^2` shortcut for a 3-step `p = 3, c = 1` Syracuse word residue. -/
private lemma shellWordResNat_3_1_three_mod9 (a b d : ℕ) :
    shellWordResNat 3 1 [a, b, d] % 9 = ((3 * 5 ^ b + 1) * 5 ^ a) % 9 := by
  have h2 : shellWordResNat 3 1 [b, d] % 3 = 5 ^ b % 3 := by
    have hmod := (univP_emod_toNat_modEq (p := 3) (by decide) 2
      (((3 : ℤ) * (shellWordResNat 3 1 [d] : ℤ) + 1) * ((inv2ModPPow 3 2 : ℕ) : ℤ) ^ b)).of_dvd
      (by decide : (3 : ℤ) ∣ 3 ^ 2)
    have hinv2 : ((inv2ModPPow 3 2 : ℕ) : ℤ) = 5 := by decide
    rw [hinv2] at hmod
    have hr : ((3 : ℤ) * (shellWordResNat 3 1 [d] : ℤ) + 1) * (5 : ℤ) ^ b ≡ (5 : ℤ) ^ b [ZMOD 3] :=
      Int.modEq_iff_dvd.mpr ⟨-(shellWordResNat 3 1 [d] : ℤ) * (5 : ℤ) ^ b, by ring⟩
    have hfin := hmod.trans hr
    have hnat : shellWordResNat 3 1 [b, d] ≡ 5 ^ b [MOD 3] := by
      refine Int.natCast_modEq_iff.mp ?_
      simpa [shellWordResNat, shellAffineStepNat, hinv2] using hfin
    exact hnat
  have h3 := (univP_emod_toNat_modEq (p := 3) (by decide) 3
    (((3 : ℤ) * (shellWordResNat 3 1 [b, d] : ℤ) + 1) *
      ((inv2ModPPow 3 3 : ℕ) : ℤ) ^ a)).of_dvd (by decide : (3 : ℤ) ^ 2 ∣ 3 ^ 3)
  have hbd : (3 : ℤ) * (shellWordResNat 3 1 [b, d] : ℤ) ≡ (3 : ℤ) * (5 : ℤ) ^ b [ZMOD 9] := by
    have hz : (shellWordResNat 3 1 [b, d] : ℤ) ≡ (5 : ℤ) ^ b [ZMOD 3] :=
      Int.natCast_modEq_iff.mpr (by simpa [Nat.ModEq] using h2)
    rcases Int.modEq_iff_dvd.mp hz with ⟨k, hk⟩
    exact Int.modEq_iff_dvd.mpr ⟨k, by linarith⟩
  have hinv : ((inv2ModPPow 3 3 : ℕ) : ℤ) ^ a ≡ (5 : ℤ) ^ a [ZMOD 9] :=
    (by decide : ((inv2ModPPow 3 3 : ℕ) : ℤ) ≡ 5 [ZMOD 9]).pow a
  have hfin : (shellWordResNat 3 1 [a, b, d] : ℤ) ≡ ((3 * 5 ^ b + 1) * 5 ^ a : ℕ) [ZMOD 9] := by
    unfold shellWordResNat shellAffineStepNat
    calc _ ≡ ((3 : ℤ) * (shellWordResNat 3 1 [b, d] : ℤ) + 1) *
            ((inv2ModPPow 3 3 : ℕ) : ℤ) ^ a [ZMOD 9] := h3
      _ ≡ ((3 : ℤ) * (5 : ℤ) ^ b + 1) * (5 : ℤ) ^ a [ZMOD 9] := (hbd.add_right 1).mul hinv
      _ = ((3 * 5 ^ b + 1) * 5 ^ a : ℕ) := by push_cast; rfl
  exact Int.natCast_modEq_iff.mp hfin

private lemma shellModProjCountP_eq_filter_posComps {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s v : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    shellModProjCountP p c n m s v =
      ((posComps n s).filter (fun w => shellWordResNat p c w % p ^ m = v)).card := by
  unfold shellModProjCountP shellCountP
  have hmaps : ∀ w ∈ (posComps n s).filter (fun w => shellWordResNat p c w % p ^ m = v),
      shellWordResNat p c w ∈ (unitModPPow p n).filter (fun r => r % p ^ m = v) := fun w hw => by
    rcases Finset.mem_filter.mp hw with ⟨hw_p, hw_mod⟩
    obtain ⟨hlen, _, _⟩ := (mem_posComps_iff n s w).mp hw_p
    have hne : w ≠ [] := fun h => by subst h; simp at hlen; omega
    exact Finset.mem_filter.mpr
      ⟨hlen ▸ shellWordResNat_mem_unitModPPow hp hp_odd hc hne, hw_mod⟩
  symm
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.card_eq_sum_ones]; congr 1; ext w
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hw_p, _⟩, hwr⟩ => ⟨hw_p, hwr⟩,
         fun ⟨hw_p, hwr⟩ => ⟨⟨hw_p, by rw [hwr, (Finset.mem_filter.mp hr).2]⟩, hwr⟩⟩

/-- Computable mod-`9` residue shortcut on 3-step `p = 3, c = 1` compositions. -/
private def n3Mod9Val : List ℕ → ℕ
  | [a, b, _] => ((3 * 5 ^ b + 1) * 5 ^ a) % 9
  | _ => 0

/-- **Non-Vacuous Strictly Positive Within-Coarse-Fibre `L² → L^∞` & Telescoping Witness (`p = 3`):**
on `(p, c, n, m0, m, s) = (3, 1, 3, 1, 2, 7)`, both fibres have strictly non-zero excess
(`E_fibre(1) = 1/6`, `E_fibre(2) = 2/27`) yet strictly positive `L² → L^∞` lower bounds
(`0 < 1 - √(3 * E_fibre(v))`), producing a strictly positive uniform atom floor at `m = 2`. -/
theorem sb765_witness_p3_positive_coarse_fibre_floor :
    shellCoarseFibreL2Excess 3 1 3 1 2 7 1 = (1 / 6 : ℝ) ∧
    shellCoarseFibreL2Excess 3 1 3 1 2 7 2 = (2 / 27 : ℝ) ∧
    (∀ v ∈ unitModPPow 3 1,
      0 < 1 - Real.sqrt (3 * shellCoarseFibreL2Excess 3 1 3 1 2 7 v)) ∧
    (∀ r ∈ unitModPPow 3 2,
      (4 / 5 : ℝ) * (1 - Real.sqrt (1 / 2)) ≤
        (phiPPow 3 2 : ℝ) * shellModProjProbP 3 1 3 2 7 r ∧
      0 < (4 / 5 : ℝ) * (1 - Real.sqrt (1 / 2))) := by
  have hp3 : Nat.Prime 3 := by decide
  have hc1 : ¬ ((3 : ℤ) ∣ 1) := by decide
  have hcnt2 : ∀ r, shellModProjCountP 3 1 3 2 7 r =
        ((posComps 3 7).filter (fun w => n3Mod9Val w = r)).card := fun r => by
    rw [shellModProjCountP_eq_filter_posComps hp3 (by decide) hc1 (by decide) (by decide)]
    refine congrArg Finset.card (Finset.filter_congr fun w hw => ?_)
    obtain ⟨hlen, _, _⟩ := (mem_posComps_iff 3 7 w).mp hw
    cases w with | nil => simp at hlen | cons a r1 =>
    cases r1 with | nil => simp at hlen | cons b r2 =>
    cases r2 with | nil => simp at hlen | cons d r3 =>
    cases r3 with | cons _ _ => simp at hlen | nil =>
    simp only [n3Mod9Val]
    rw [show (3 : ℕ) ^ 2 = 9 by decide, shellWordResNat_3_1_three_mod9]
  have hcnt1 : ∀ v, shellModProjCountP 3 1 3 1 7 v =
        ((posComps 3 7).filter (fun w => n3Mod9Val w % 3 = v)).card := fun v => by
    rw [shellModProjCountP_eq_filter_posComps hp3 (by decide) hc1 le_rfl (by decide)]
    refine congrArg Finset.card (Finset.filter_congr fun w hw => ?_)
    obtain ⟨hlen, _, _⟩ := (mem_posComps_iff 3 7 w).mp hw
    cases w with | nil => simp at hlen | cons a r1 =>
    cases r1 with | nil => simp at hlen | cons b r2 =>
    cases r2 with | nil => simp at hlen | cons d r3 =>
    cases r3 with | cons _ _ => simp at hlen | nil =>
    have h9 := shellWordResNat_3_1_three_mod9 a b d
    simp only [n3Mod9Val]
    rw [pow_one, show shellWordResNat 3 1 [a, b, d] % 3 = shellWordResNat 3 1 [a, b, d] % 9 % 3 by
      rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)], h9]
  have hc9_1 : shellModProjCountP 3 1 3 2 7 1 = 3 := by rw [hcnt2 1]; decide
  have hc9_4 : shellModProjCountP 3 1 3 2 7 4 = 2 := by rw [hcnt2 4]; decide
  have hc9_7 : shellModProjCountP 3 1 3 2 7 7 = 1 := by rw [hcnt2 7]; decide
  have hc9_2 : shellModProjCountP 3 1 3 2 7 2 = 4 := by rw [hcnt2 2]; decide
  have hc9_5 : shellModProjCountP 3 1 3 2 7 5 = 2 := by rw [hcnt2 5]; decide
  have hc9_8 : shellModProjCountP 3 1 3 2 7 8 = 3 := by rw [hcnt2 8]; decide
  have hc3_1 : shellModProjCountP 3 1 3 1 7 1 = 6 := by rw [hcnt1 1]; decide
  have hc3_2 : shellModProjCountP 3 1 3 1 7 2 = 9 := by rw [hcnt1 2]; decide
  have hcard : (posComps 3 7).card = 15 := by decide
  have hE1 : shellCoarseFibreL2Excess 3 1 3 1 2 7 1 = (1 / 6 : ℝ) := by
    unfold shellCoarseFibreL2Excess shellCoarseFibreCondProb shellModProjProbP
    rw [show coarseFibreUnits 3 1 2 1 = {1, 4, 7} by decide, hcard, hc3_1,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hc9_1, hc9_4, hc9_7]
    norm_num
  have hE2 : shellCoarseFibreL2Excess 3 1 3 1 2 7 2 = (2 / 27 : ℝ) := by
    unfold shellCoarseFibreL2Excess shellCoarseFibreCondProb shellModProjProbP
    rw [show coarseFibreUnits 3 1 2 2 = {2, 5, 8} by decide, hcard, hc3_2,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hc9_2, hc9_5, hc9_8]
    norm_num
  have hsq1 : Real.sqrt (1 / 2 : ℝ) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]; norm_num
  have hsq2 : Real.sqrt (2 / 9 : ℝ) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]; norm_num
  have hpos_all : ∀ v ∈ unitModPPow 3 1,
      0 < 1 - Real.sqrt (3 * shellCoarseFibreL2Excess 3 1 3 1 2 7 v) := by
    intro v hv
    rw [show unitModPPow 3 1 = {1, 2} by decide, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [hE1, show (3 : ℝ) * (1 / 6 : ℝ) = 1 / 2 by norm_num]; linarith
    · rw [hE2, show (3 : ℝ) * (2 / 27 : ℝ) = 2 / 9 by norm_num]; linarith
  have hfloor : ∀ r ∈ unitModPPow 3 2,
      (4 / 5 : ℝ) * (1 - Real.sqrt (1 / 2)) ≤
        (phiPPow 3 2 : ℝ) * shellModProjProbP 3 1 3 2 7 r ∧
      0 < (4 / 5 : ℝ) * (1 - Real.sqrt (1 / 2)) := by
    intro r hr
    have htf := shell_coarse_fibre_telescoping_floor hp3 1 (n := 3) (m0 := 1) (m := 2) (s := 7)
      (c0 := 4 / 5) (fun _ => Real.sqrt (1 / 2)) le_rfl (by decide) (by norm_num)
      (by intro v hv
          rw [show unitModPPow 3 1 = {1, 2} by decide, Finset.mem_insert, Finset.mem_singleton] at hv
          unfold shellModProjProbP; rw [hcard, show phiPPow 3 1 = 2 by decide]
          rcases hv with rfl | rfl <;> [rw [hc3_1]; rw [hc3_2]] <;> norm_num)
      (by intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨Real.sqrt_nonneg _, hsq1.le⟩)
      (by intro k hk v hv _
          have hk1 : k = 1 := by simp only [Finset.mem_Ico] at hk; omega
          subst hk1
          rw [show unitModPPow 3 1 = {1, 2} by decide, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · rw [hE1]; norm_num
          · rw [hE2]; exact Real.sqrt_le_sqrt (by norm_num))
      r hr
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.prod_singleton] at htf
    exact ⟨htf, by linarith⟩
  exact ⟨hE1, hE2, hpos_all, hfloor⟩

/-! ## Section 3: Principal `SB #765` Exported Bundle -/

/-- **Principal `SB #765` Core Theorem (Coarse-Fibre Weighted Parseval, Telescoping Atom Floor,
and All-`s` `n = 3` Ramanujan Lift-Hit Sign Dichotomy):** unconditionally packages zero-`sorry`,
zero-`native_decide`, zero-`maxHeartbeats` proofs of the exact coarse-fibre weighted
high-conductor Parseval identity, within-fibre `L² → L^∞` and `L² → L¹` bounds, all-depth
telescoping product floor coupled to `SB #764` tilted projected mixtures, exact all-`s` `n = 3`
Ramanujan lift-hit sign dichotomy, and pure-kernel `p = 3` and `p = 5` witnesses.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`. -/
theorem sb765_fixed_total_shell_coarse_fibre_telescoping_core :
    (∀ (p : ℕ) (_hp : p.Prime) (_hp_odd : p % 2 = 1)
        (_hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
        (c : ℤ) (_hc : ¬ ((p : ℤ) ∣ c)) (n m0 m s : ℕ)
        (_hm0 : 1 ≤ m0) (_hm0m : m0 ≤ m) (_hmn : m ≤ n) (_hns : n ≤ s),
      ∑ v ∈ unitModPPow p m0,
          (phiPPow p m0 : ℝ) * (shellModProjProbP p c n m0 s v) ^ 2 *
            shellCoarseFibreL2Excess p c n m0 m s v =
        ∑ j ∈ Finset.Ioc m0 m, shellProjPrimL2SqAtLevel p c n j s ∧
      ∀ v ∈ unitModPPow p m0,
        shellCoarseFibreL1Dist p c n m0 m s v ≤
          Real.sqrt (shellCoarseFibreL2Excess p c n m0 m s v)) ∧
    (∀ (p : ℕ) (_hp : p.Prime) (c : ℤ) (n m0 m s : ℕ) (c0 : ℝ) (δ : ℕ → ℝ)
        (_hm0 : 1 ≤ m0) (_hm0m : m0 ≤ m) (_hc0 : 0 ≤ c0),
      (∀ v ∈ unitModPPow p m0, c0 ≤ (phiPPow p m0 : ℝ) * shellModProjProbP p c n m0 s v) →
      (∀ k ∈ Finset.Ico m0 m, 0 ≤ δ k ∧ δ k ≤ 1) →
      (∀ k ∈ Finset.Ico m0 m, ∀ v ∈ unitModPPow p k,
        0 < shellModProjProbP p c n k s v →
          Real.sqrt ((p : ℝ) * shellCoarseFibreL2Excess p c n k (k + 1) s v) ≤ δ k) →
      ∀ r ∈ unitModPPow p m,
        c0 * (∏ k ∈ Finset.Ico m0 m, (1 - δ k)) ≤
          (phiPPow p m : ℝ) * shellModProjProbP p c n m s r) ∧
    (∀ (p : ℕ) (_hp : p.Prime) (_hp_odd : p % 2 = 1)
        (_hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (c : ℤ) (s : ℕ) (_hs : 3 ≤ s),
      shellPrimL2SqSameCosetCross p c 2 s =
        ((p * (p - 1) : ℕ) : ℝ) / ((Nat.choose (s - 1) 2 : ℝ) ^ 2) *
          (((p - 1 : ℕ) : ℝ) * (n3CrossPosHits p s : ℝ) - (n3CrossNegOnlyHits p s : ℝ)) ∧
      (0 < shellPrimL2SqSameCosetCross p c 2 s ↔
        n3CrossNegOnlyHits p s < (p - 1) * n3CrossPosHits p s)) ∧
    (shellPrimL2SqSameCosetCross 3 1 2 5 = -(1 / 3 : ℝ) ∧
     shellPrimL2SqSameCosetCross 3 1 2 7 = -(16 / 75 : ℝ) ∧
     shellPrimL2SqSameCosetCross 5 1 2 7 = 0 ∧
     shellPrimL2SqSameCosetCross 5 1 2 8 = -(40 / 441 : ℝ) ∧
     0 < shellPrimL2SqSameCosetCross 5 1 2 9 ∧
     (∀ v ∈ unitModPPow 3 1,
       0 < 1 - Real.sqrt (3 * shellCoarseFibreL2Excess 3 1 3 1 2 7 v))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hp_odd hord c hc n m0 m s hm0 hm0m hmn hns
    exact ⟨shellCoarseFibre_weighted_parseval_eq_sum_levels hp hp_odd hord hc hm0 hm0m hmn hns,
      fun v hv => shellCoarseFibreL1Dist_le_sqrt_excess hp c hm0 hm0m hv⟩
  · intro p hp c n m0 m s c0 δ hm0 hm0m hc0 hbase hδb hδs
    exact shell_coarse_fibre_telescoping_floor hp c δ hm0 hm0m hc0 hbase hδb hδs
  · intro p hp hp_odd hord c s hs
    exact ⟨shellPrimL2Sq_n3_cross_eq_lift_hits hp hp_odd hord c hs,
      (shellPrimL2Sq_n3_cross_sign_iff hp hp_odd hord c hs).1⟩
  · rcases shellPrimL2SqSameCosetCross_p5_n2_s8_s9 1 with ⟨_, _, hv8, _, _, hv9, _⟩
    refine And.intro (shellPrimL2SqSameCosetCross_p3_n2_s5 1)
      (And.intro (shellPrimL2SqSameCosetCross_p3_n2_s7 1).2.2
        (And.intro (shellPrimL2SqSameCosetCross_p5_n2_s7 1)
          (And.intro hv8 (And.intro ?_ sb765_witness_p3_positive_coarse_fibre_floor.2.2.1))))
    rw [hv9]; norm_num

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellCoarseFibreTelescopingCore.lean | Approved | 2027-01-01 -/
