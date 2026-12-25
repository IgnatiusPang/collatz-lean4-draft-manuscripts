/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import CollatzAnalytic.KrasikovSubUnitCollapseBase
import CollatzAnalytic.KrasikovExactEigenmeasureBase
import CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore
import CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore
import CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore

/-!
# Odd-Prime Sub-Unit Dichotomy, Exact Zero-Slack Eigenmeasure, & `p = 3` Haar Separation (`#649`)

Unconditional `0`-axiom principal module (`collatz_conjecture_closed = false`) unifying:
1. Universal sub-unit `L^q` collapse ceiling (`∀ p ≥ 3, ∀ α > 0, ∀ q ∈ (0, 1]`), giving
   `feketeKrasikovFloor p 1 < 39 / 40` and `≤ 6 / p` (plus exponential Haar tail decay) for every
   prime `p ≥ 5`, contrasted with `1 < (kirchhoffLamP 3 q) ^ (1 / q)` for all `q ∈ (0, 1)`.
2. Odd-prime Hensel order lift and exact zero-slack profinite two-map eigenmeasure existence (`=`,
   level-`2` cylinder cap saturation, and zero cyclic log-product) whenever `ord_{p^2}(2) = φ(p^2)`.
3. Exact `p = 3, α = 1` bridge `klLiftIter 3 c 1 1 (p3StatSeed c 1) M y = kirchhoffWeight c (1+M) y`,
   `[3/4, 3/2]` sandwich against `normalizedSyracuseDensity`, uniform Haar half-mass lower bound
   `c₀ > 0` via `#624`'s uniform `L^{3/2}` bound and Young's inequality, and total-variation
   separation (`c₀ - 2 μ^M ≤ finsetTV` and `TV ≤ c₀ - δ → ρ_*(3, 1) = 1`).
-/

namespace CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.ParametricKirchhoffOperatorBase
open CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovSubUnitCollapseBase
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovExactEigenmeasureBase

/-! ## 1. Unconditional Sub-Unit `L^q` Collapse & `p ≥ 5` Dichotomy -/

private lemma minSyracuseDensity_pos_all_of_orderOf {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M := by
  have hc1 : ¬ ((p : ℤ) ∣ 1) := fun hd =>
    absurd (Int.le_of_dvd one_pos hd) (by have := hp.two_le; omega)
  have hord_all := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2
  have hkl_pos : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M),
      0 < klLiftIter p 1 α 1 (fun _ => 1) M r := by
    intro M; induction M with
    | zero => intro _ _; norm_num [klLiftIter]
    | succ M ih =>
        intro r hr
        change 0 < klCycleSum p 1 (1 + M + 1) α (klLiftIter p 1 α 1 (fun _ => 1) M) r
        rw [klCycleSum_eq_sum_klMatrixCoeff, show 1 + M + 1 - 1 = 1 + M by omega]
        exact Finset.sum_pos (fun u hu =>
          mul_pos (klMatrixCoeff_pos_of_orderOf_eq_totient hp hp_odd hc1
            (by omega : 2 ≤ 1 + M + 1) hα (hord_all (1 + M + 1) (by omega))
            (by simpa [show 1 + (M + 1) = 1 + M + 1 by omega] using hr)
            (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu)) (ih u hu))
          (coprimeModP_nonempty hp (by omega))
  intro M _
  have hne := coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)
  unfold minSyracuseDensity; rw [dite_eq_left hne]
  rw [Finset.lt_inf'_iff hne]
  intro r hr; unfold normalizedSyracuseDensity
  exact div_pos (hkl_pos M r hr) (pow_pos (kirchhoffLamP_pos hp hα) M)

/-- **Unconditional Sub-Unit `L^q` Collapse Ceiling (`∀ p ≥ 3, ∀ α > 0, ∀ q ∈ (0, 1]`).** -/
theorem feketeKrasikovFloor_le_subunit_rpow_lam {p : ℕ} {α q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    feketeKrasikovFloor p α ≤ (kirchhoffLamP p (α * q)) ^ (1 / q) / kirchhoffLamP p α := by
  by_cases hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)
  · exact feketeKrasikovFloor_le_subunit_rpow_lam_of_pos hp hp_odd hα hq0 hq1
      (minSyracuseDensity_pos_all_of_orderOf hp hp_odd hα hord2)
  · have hnp : ¬ (0 < feketeKrasikovFloor p α) :=
      fun hpos => hord2 ((feketeKrasikovFloor_pos_iff_orderOf_two_mod_p_sq hp hp_odd hα).mp hpos)
    have hnn : 0 ≤ feketeKrasikovFloor p α := by
      unfold feketeKrasikovFloor
      refine Real.iSup_nonneg fun M => Real.rpow_nonneg ?_ _
      unfold minSyracuseDensity
      rw [dite_eq_left (coprimeModP_nonempty hp (by omega))]
      refine Finset.le_inf' _ _ fun r _ => ?_
      unfold normalizedSyracuseDensity
      have hnn_i : ∀ m s : ℕ, 0 ≤ klLiftIter p 1 α 1 (fun _ => 1) m s := by
        intro m; induction m with
        | zero => intro _; norm_num [klLiftIter]
        | succ m ih => intro s; exact klCycleSum_nonneg hp hα (fun _ _ => ih _) s
      exact div_nonneg (hnn_i M.1 r) (pow_nonneg (kirchhoffLamP_pos hp hα).le _)
    have hz : feketeKrasikovFloor p α = 0 := le_antisymm (not_lt.mp hnp) hnn
    rw [hz]
    exact div_nonneg (Real.rpow_nonneg (kirchhoffLamP_pos hp (mul_pos hα hq0)).le _)
      (kirchhoffLamP_pos hp hα).le

/-- **Universal `p ≥ 5` Sub-Unit Collapse at `α = 1` (`< 39/40` and `≤ 6/p`).** -/
theorem feketeKrasikovFloor_one_bounds_of_five_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    feketeKrasikovFloor p 1 < 39 / 40 ∧ feketeKrasikovFloor p 1 ≤ 6 / (p : ℝ) := by
  have hp_odd : p % 2 = 1 :=
    (hp.eq_two_or_odd).resolve_left (by omega)
  have hlam1 : kirchhoffLamP p 1 = 1 := by unfold kirchhoffLamP; norm_num
  obtain ⟨h39, h6p⟩ := kirchhoffLamP_one_bounds_of_five_le hp hp5
  have hb34 := feketeKrasikovFloor_le_subunit_rpow_lam (q := 3 / 4) hp hp_odd one_pos
    (by norm_num) (by norm_num)
  have hb12 := feketeKrasikovFloor_le_subunit_rpow_lam (q := 1 / 2) hp hp_odd one_pos
    (by norm_num) (by norm_num)
  rw [one_mul, hlam1, div_one, show (1 : ℝ) / (3 / 4 : ℝ) = 4 / 3 by norm_num] at hb34
  rw [one_mul, hlam1, div_one, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] at hb12
  exact ⟨hb34.trans_lt h39, hb12.trans h6p⟩

/-! ## 2. Exact `p = 3, α = 1` Bridge to `#623`/`#624` `kirchhoffWeight` -/

private lemma totient_three_pow_eq {k : ℕ} (hk : 1 ≤ k) :
    Nat.totient (3 ^ k) = 2 * 3 ^ (k - 1) := by
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < k)]; ring

private lemma klCycleSum_three_one_eq_kirchhoffOp_of_periodic {c : ℤ} {k : ℕ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hk : 2 ≤ k) {g : ℕ → ℝ}
    (hg_per : ∀ x : ℕ, g (x % 3 ^ (k - 1)) = g x)
    {y : ℕ} (hy : y ∈ coprimeModP 3 k) :
    klCycleSum 3 c k 1 g y = kirchhoffOp c k g y := by
  set D : ℕ := 2 * 3 ^ (k - 1)
  have hD_eq : Nat.totient (3 ^ k) = D := totient_three_pow_eq (by omega)
  have hy_lt : y < 3 ^ k := (coprimeModP_mem_iff.mp hy).1
  rw [← kirchhoffOpParam_at_one, kirchhoffOpParam_collapsed_to_prev (by norm_num) hk g y]
  have hfavg_eq : ∀ x : ℕ, fibreAvg k g x = g x := fun x => by
    unfold fibreAvg
    have h0 := hg_per x
    have h1 : g (x % 3 ^ (k - 1) + 3 ^ (k - 1)) = g x := by
      rw [← hg_per, Nat.add_mod_right, Nat.mod_mod, h0]
    have h2 : g (x % 3 ^ (k - 1) + 2 * 3 ^ (k - 1)) = g x := by
      rw [← hg_per, Nat.add_mul_mod_self_right, Nat.mod_mod, h0]
    rw [h0, h1, h2]; ring
  simp_rw [hfavg_eq, show (y % 3 ^ k) = y from Nat.mod_eq_of_lt hy_lt]
  unfold klCycleSum
  rw [hD_eq]
  have h2D_gt1 : (1 : ℝ) < (2 : ℝ) ^ D := one_lt_pow₀ (by norm_num) (by positivity)
  have h2D_pos : (0 : ℝ) < (2 : ℝ) ^ D := by linarith
  have hrew_sum : ∑ j ∈ Finset.range D,
        (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * 1))⁻¹ *
          ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * 1) * ((3 : ℝ) / 2) ^ (1 : ℝ) *
            dualCP 3 c k g (mul2PowP 3 k j y)) =
      ∑ b ∈ Finset.Icc 1 D,
        let num₀ : ℤ := (2 : ℤ) ^ b * (y : ℤ) - c
        if num₀ % 3 = 0 ∧ (intModThreePow (k - 1) (num₀ / 3)) % 3 ≠ 0 then
          kirchhoffStepWeight 1 D b * g (intModThreePow (k - 1) (num₀ / 3))
        else 0 := by
    refine Finset.sum_nbij (fun j => j + 1)
      (fun j hj => by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; exact ⟨Nat.succ_pos j, Nat.succ_le_of_lt hj⟩)
      (fun _ _ _ _ h => by exact Nat.succ.inj h)
      (fun b hb => by
        rw [Finset.mem_coe, Finset.mem_Icc] at hb
        exact ⟨b - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.sub_lt hb.1 Nat.one_pos) hb.2)), Nat.sub_add_cancel hb.1⟩)
      (fun j hj => ?_)
    have hj_lt : j < D := Finset.mem_range.mp hj
    have hwt : (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * 1))⁻¹ *
        ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * 1) * ((3 : ℝ) / 2) ^ (1 : ℝ)) =
        kirchhoffStepWeight 1 D (j + 1) := by
      rw [kirchhoffStepWeight_at_one, mul_one, mul_one,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Real.rpow_one]
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hpow_split : (2 : ℝ) ^ D = (2 : ℝ) ^ (D - (j + 1)) * ((2 : ℝ) ^ j * 2) := by
        rw [← pow_succ, ← pow_add, show D - (j + 1) + (j + 1) = D by omega]
      rw [hpow_split]; field_simp [h2j_pos.ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ (D - (j + 1))).ne']
    -- Match `dualCP 3 c k g (mul2PowP 3 k j y)` with `num₀ = 2^(j+1) * y - c`
    have hinv2 : (2 : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) = (3 : ℤ) ^ k + 1 := by
      exact_mod_cast two_mul_inv2_pow_p (p := 3) (k := k) (by decide)
    have hchar : ∀ r₀ ∈ coprimeModP 3 (k - 1),
        oddChildModP 3 c k r₀ = mul2PowP 3 k j y ↔
          ((2 : ℤ) ^ (j + 1) * (y : ℤ) - c) % (3 : ℤ) ^ k = 3 * (r₀ : ℤ) := fun r₀ hr₀ => by
      have hr0_lt : r₀ < 3 ^ (k - 1) := (coprimeModP_mem_iff.mp hr₀).1
      have h3r0_lt : (3 : ℤ) * (r₀ : ℤ) < (3 : ℤ) ^ k := by
        have : 3 * r₀ < 3 ^ k := by
          calc 3 * r₀ < 3 * 3 ^ (k - 1) := Nat.mul_lt_mul_of_pos_left hr0_lt (by decide)
            _ = 3 ^ k := by rw [← pow_succ', show k - 1 + 1 = k by omega]
        exact_mod_cast this
      have h3r0_nn : (0 : ℤ) ≤ 3 * (r₀ : ℤ) := by positivity
      have hmul_eq : (((3 : ℤ) * (r₀ : ℤ) + c) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) % (3 : ℤ) ^ k =
          ((2 ^ j * y : ℕ) : ℤ) % (3 : ℤ) ^ k ↔
          ((2 : ℤ) ^ (j + 1) * (y : ℤ) - c) % (3 : ℤ) ^ k = 3 * (r₀ : ℤ) := by
        constructor
        · intro heq
          have h2m : (2 * (((3 : ℤ) * (r₀ : ℤ) + c) * (((3 ^ k + 1) / 2 : ℕ) : ℤ))) % (3 : ℤ) ^ k =
              (2 * ((2 : ℤ) ^ j * (y : ℤ))) % (3 : ℤ) ^ k := by
            have := congrArg (fun z : ℤ => (2 * z) % (3 : ℤ) ^ k) heq
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
                Int.mul_emod (2 : ℤ) ((↑(2 ^ j * y)) % (3 : ℤ) ^ k), Int.emod_emod, ← Int.mul_emod] at this
            simpa [Int.natCast_pow, Int.natCast_mul] using this
          have hL : (2 * (((3 : ℤ) * (r₀ : ℤ) + c) * (((3 ^ k + 1) / 2 : ℕ) : ℤ))) % (3 : ℤ) ^ k =
              ((3 : ℤ) * (r₀ : ℤ) + c) % (3 : ℤ) ^ k := by
            rw [show 2 * (((3 : ℤ) * (r₀ : ℤ) + c) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) =
                  ((3 : ℤ) * (r₀ : ℤ) + c) + ((3 : ℤ) * (r₀ : ℤ) + c) * (3 : ℤ) ^ k by
                linear_combination ((3 : ℤ) * (r₀ : ℤ) + c) * hinv2]
            exact Int.add_mul_emod_self_right _ _ _
          have hR : (2 * ((2 : ℤ) ^ j * (y : ℤ))) = (2 : ℤ) ^ (j + 1) * (y : ℤ) := by
            rw [pow_succ']; ring
          rw [hL, hR] at h2m
          have hsub : ((2 : ℤ) ^ (j + 1) * (y : ℤ) - c) % (3 : ℤ) ^ k = (3 * (r₀ : ℤ)) % (3 : ℤ) ^ k := by
            have hd := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2m.symm
            exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
              rwa [show (2 : ℤ) ^ (j + 1) * (y : ℤ) - c - 3 * (r₀ : ℤ) =
                    (2 : ℤ) ^ (j + 1) * (y : ℤ) - ((3 : ℤ) * (r₀ : ℤ) + c) by ring])
          rwa [Int.emod_eq_of_lt h3r0_nn h3r0_lt] at hsub
        · intro hsub
          have hsub' : ((2 : ℤ) ^ (j + 1) * (y : ℤ) - ((3 : ℤ) * (r₀ : ℤ) + c)) % (3 : ℤ) ^ k = 0 := by
            rw [show (2 : ℤ) ^ (j + 1) * (y : ℤ) - ((3 : ℤ) * (r₀ : ℤ) + c) =
                  ((2 : ℤ) ^ (j + 1) * (y : ℤ) - c) - 3 * (r₀ : ℤ) by ring,
                Int.sub_emod, hsub, Int.emod_eq_of_lt h3r0_nn h3r0_lt, sub_self, Int.zero_emod]
          have h2m : ((3 : ℤ) * (r₀ : ℤ) + c) % (3 : ℤ) ^ k = ((2 : ℤ) ^ (j + 1) * (y : ℤ)) % (3 : ℤ) ^ k :=
            (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub').symm
          have := congrArg (fun z : ℤ => (z * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) % (3 : ℤ) ^ k) h2m
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
              Int.mul_emod (((2 : ℤ) ^ (j + 1) * (y : ℤ)) % (3 : ℤ) ^ k), Int.emod_emod, ← Int.mul_emod] at this
          rw [this, show ((2 : ℤ) ^ (j + 1) * (y : ℤ)) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) =
                (2 : ℤ) ^ j * (y : ℤ) + ((2 : ℤ) ^ j * (y : ℤ)) * (3 : ℤ) ^ k by
              rw [pow_succ']; linear_combination ((2 : ℤ) ^ j * (y : ℤ)) * hinv2,
              Int.add_mul_emod_self_right]
          push_cast; rfl
      unfold oddChildModP mul2PowP
      have hQ_pos : (0 : ℤ) < ((3 ^ k : ℕ) : ℤ) := by positivity
      have hL_nn : 0 ≤ (((3 : ℤ) * (r₀ : ℤ) + c) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) % ((3 ^ k : ℕ) : ℤ) :=
        Int.emod_nonneg _ hQ_pos.ne'
      constructor
      · intro h
        have hZ := congrArg (fun n : ℕ => (n : ℤ)) h
        push_cast at hZ
        rw [Int.toNat_of_nonneg (by push_cast at hL_nn; exact hL_nn)] at hZ
        exact hmul_eq.mp (by push_cast at hZ ⊢; exact hZ)
      · intro h
        have hZ := hmul_eq.mpr h
        have : ((((3 : ℤ) * (r₀ : ℤ) + c) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) % ((3 ^ k : ℕ) : ℤ)).toNat =
            (((2 ^ j * y : ℕ) : ℤ) % ((3 ^ k : ℕ) : ℤ)).toNat := congrArg Int.toNat (by push_cast at hZ ⊢; exact hZ)
        push_cast at this ⊢
        have heq_cast : ((2 : ℤ) ^ j * (y : ℤ)) % (3 : ℤ) ^ k = ((2 ^ j * y % 3 ^ k : ℕ) : ℤ) := by
          push_cast; rfl
        rw [this, heq_cast, Int.toNat_natCast]
    have hdual_eq : dualCP 3 c k g (mul2PowP 3 k j y) =
        let num₀ : ℤ := (2 : ℤ) ^ (j + 1) * (y : ℤ) - c
        if num₀ % 3 = 0 ∧ (intModThreePow (k - 1) (num₀ / 3)) % 3 ≠ 0 then
          g (intModThreePow (k - 1) (num₀ / 3))
        else 0 := by
      dsimp only
      set num₀ : ℤ := (2 : ℤ) ^ (j + 1) * (y : ℤ) - c
      unfold dualCP
      have h3Q : (3 : ℤ) ^ k = 3 * (3 : ℤ) ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
      have hmul_emod_mul : ∀ x m : ℤ, 0 < m → (3 * x) % (3 * m) = 3 * (x % m) := fun x m hm => by
        have hdm := Int.mul_ediv_add_emod x m
        have hnn_r := Int.emod_nonneg x hm.ne'
        have hlt_r := Int.emod_lt_of_pos x hm
        have hq : (3 * x) % (3 * m) = (3 * (x % m) + (x / m) * (3 * m)) % (3 * m) := by
          congr 1; linarith
        rw [hq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by linarith) (by linarith)]
      split_ifs with hcond
      · set rstar : ℕ := intModThreePow (k - 1) (num₀ / 3)
        have hrs_mem : rstar ∈ coprimeModP 3 (k - 1) :=
          coprimeModP_mem_iff.mpr ⟨intModThreePow_lt (k - 1) _, hcond.2⟩
        have hhit_star : num₀ % (3 : ℤ) ^ k = 3 * (rstar : ℤ) := by
          have hr_c : (rstar : ℤ) = (num₀ / 3) % (3 : ℤ) ^ (k - 1) := intModThreePow_coe (k - 1) _
          have hdm : num₀ = 3 * (num₀ / 3) := by omega
          rw [hr_c, h3Q]
          conv_lhs => rw [hdm]
          exact hmul_emod_mul (num₀ / 3) ((3 : ℤ) ^ (k - 1)) (by positivity)
        rw [Finset.sum_eq_single rstar]
        · split_ifs with h
          · rfl
          · exact absurd ((hchar rstar hrs_mem).mpr hhit_star) h
        · intro r₀ hr₀ hne
          split_ifs with heq
          · exact absurd (by
              have h1 := (hchar r₀ hr₀).mp heq
              exact_mod_cast (by linarith [hhit_star] : (r₀ : ℤ) = (rstar : ℤ))) hne
          · rfl
        · intro hn; exact absurd hrs_mem hn
      · refine Finset.sum_eq_zero fun r₀ hr₀ => ?_
        split_ifs with heq
        · exfalso; exact hcond (by
            have h1 := (hchar r₀ hr₀).mp heq
            have h3d : num₀ % 3 = 0 := by
              have := congrArg (fun z : ℤ => z % 3) h1
              rw [Int.emod_emod_of_dvd _ (dvd_pow_self 3 (by omega : k ≠ 0))] at this
              rw [this]; omega
            have hrs_eq : intModThreePow (k - 1) (num₀ / 3) = r₀ := by
              have hdm : num₀ = 3 * (num₀ / 3) := by omega
              have hr0_lt : (r₀ : ℤ) < (3 : ℤ) ^ (k - 1) := by exact_mod_cast (coprimeModP_mem_iff.mp hr₀).1
              rw [hdm, h3Q, hmul_emod_mul (num₀ / 3) ((3 : ℤ) ^ (k - 1)) (by positivity)] at h1
              have hmod_eq : (num₀ / 3) % (3 : ℤ) ^ (k - 1) = (r₀ : ℤ) := by linarith
              unfold intModThreePow; rw [hmod_eq]; exact Int.toNat_natCast r₀
            exact ⟨h3d, by rw [hrs_eq]; exact (coprimeModP_mem_iff.mp hr₀).2⟩)
        · rfl
    dsimp only
    rw [show (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * 1))⁻¹ *
          ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * 1) * ((3 : ℝ) / 2) ^ (1 : ℝ) *
            dualCP 3 c k g (mul2PowP 3 k j y)) =
        ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * 1))⁻¹ *
          ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * 1) * ((3 : ℝ) / 2) ^ (1 : ℝ))) *
          dualCP 3 c k g (mul2PowP 3 k j y) by ring, hwt, hdual_eq]
    dsimp only
    split_ifs <;> ring
  rw [Finset.mul_sum]; exact hrew_sum

private lemma p3StatSeed_one_eq_kirchhoffWeight {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {y : ℕ} (hy : y ∈ coprimeModP 3 1) :
    p3StatSeed c 1 y = kirchhoffWeight c 1 y := by
  have hc_mod : c % 3 = 1 ∨ c % 3 = 2 := by omega
  have hy_12 : y = 1 ∨ y = 2 := by
    have : y ∈ ({1, 2} : Finset ℕ) := by simpa [show coprimeModP 3 1 = {1, 2} by decide] using hy
    simpa using this
  rcases hc_mod with hc1 | hc2
  · have hmul : mulModThreePow c 1 y = y := by
      unfold mulModThreePow intModThreePow; rcases hy_12 with rfl | rfl <;> omega
    have hconj := kirchhoffWeight_odd_c_conjugacy (c := c) (r := 1) le_rfl (by omega) y
    rw [hmul] at hconj
    rw [hconj, kirchhoffWeight_one_pos_one]; unfold p3StatSeed
    rcases hy_12 with rfl | rfl <;> norm_num [hc1]
  · have hsrc : mulModThreePow c 1 (if y = 1 then 2 else 1) = y := by
      unfold mulModThreePow intModThreePow; rcases hy_12 with rfl | rfl <;> norm_num <;> omega
    have hconj := kirchhoffWeight_odd_c_conjugacy (c := c) (r := 1) le_rfl (by omega) (if y = 1 then 2 else 1)
    rw [hsrc] at hconj
    rw [hconj, kirchhoffWeight_one_pos_one]; unfold p3StatSeed
    rcases hy_12 with rfl | rfl <;> norm_num [hc2]

/-- **Exact `p = 3, α = 1` Iteration Identity (`klLiftIter 3 c 1 1 (p3StatSeed c 1) M = h_{1+M}^{(c)}`).** -/
theorem klLiftIter_three_one_p3StatSeed_eq_kirchhoffWeight {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) :
    ∀ M : ℕ, ∀ y ∈ coprimeModP 3 (1 + M),
      klLiftIter 3 c 1 1 (p3StatSeed c 1) M y = kirchhoffWeight c (1 + M) y := by
  intro M; induction M with
  | zero => intro y hy; simpa [klLiftIter] using p3StatSeed_one_eq_kirchhoffWeight hc hy
  | succ M ih =>
      intro y hy
      change klCycleSum 3 c (1 + M + 1) 1 (klLiftIter 3 c 1 1 (p3StatSeed c 1) M) y =
        kirchhoffWeight c (1 + M + 1) y
      have hcongr : klCycleSum 3 c (1 + M + 1) 1 (klLiftIter 3 c 1 1 (p3StatSeed c 1) M) y =
          klCycleSum 3 c (1 + M + 1) 1 (kirchhoffWeight c (1 + M)) y := by
        simp_rw [klCycleSum_eq_sum_klMatrixCoeff, show 1 + M + 1 - 1 = 1 + M by omega]
        exact Finset.sum_congr rfl fun u hu => by rw [ih u hu]
      rw [hcongr]
      have hper : ∀ x : ℕ, kirchhoffWeight c (1 + M) (x % 3 ^ (1 + M)) = kirchhoffWeight c (1 + M) x :=
        fun x => by
          unfold kirchhoffWeight
          rw [show (kirchhoffOp c (1 + M))^[1 + M] (fun _ => 1) (x % 3 ^ (1 + M)) =
              (kirchhoffOp c (1 + M))^[1 + M] (fun _ => 1) x by
            rw [show 1 + M = M + 1 by omega, Function.iterate_succ_apply']
            exact kirchhoffOp_mod_eq c (M + 1) _ x]
      rw [klCycleSum_three_one_eq_kirchhoffOp_of_periodic hc (by omega : 2 ≤ 1 + M + 1)
            (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hper)
            (by simpa [show 1 + (M + 1) = 1 + M + 1 by omega] using hy),
          ← kirchhoffWeight_succ_eq (by omega : 1 ≤ 1 + M) y]

/-- **Exact Pointwise `[3/4, 3/2]` Sandwich (`normalizedSyracuseDensity 3 c 1 M` vs `kirchhoffWeight`).** -/
theorem p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) :
    ∀ M : ℕ, ∀ y ∈ coprimeModP 3 (1 + M),
      (3 / 4 : ℝ) * kirchhoffWeight c (1 + M) y ≤ normalizedSyracuseDensity 3 c 1 M y ∧
      normalizedSyracuseDensity 3 c 1 M y ≤ (3 / 2 : ℝ) * kirchhoffWeight c (1 + M) y := by
  have hlin : ∀ M : ℕ, ∀ a : ℝ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      klLiftIter 3 c 1 1 (fun u => a * f u) M y = a * klLiftIter 3 c 1 1 f M y := by
    intro M; induction M with
    | zero => intro _ _ _; rfl
    | succ M ih =>
        intro a f y
        change klCycleSum 3 c (1 + M + 1) 1 (klLiftIter 3 c 1 1 (fun u => a * f u) M) y =
          a * klCycleSum 3 c (1 + M + 1) 1 (klLiftIter 3 c 1 1 f M) y
        have hfn : klLiftIter 3 c 1 1 (fun u => a * f u) M = fun u => a * klLiftIter 3 c 1 1 f M u :=
          funext (ih a f)
        rw [hfn, klCycleSum_const_mul]
  have hbase_lo : ∀ u ∈ coprimeModP 3 1, (3 / 4 : ℝ) * p3StatSeed c 1 u ≤ 1 := fun u hu => by
    unfold p3StatSeed; split_ifs <;> norm_num
  have hbase_hi : ∀ u ∈ coprimeModP 3 1, (1 : ℝ) ≤ (3 / 2 : ℝ) * p3StatSeed c 1 u := fun u hu => by
    unfold p3StatSeed; split_ifs <;> norm_num
  have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  intro M y hy
  unfold normalizedSyracuseDensity; rw [hlam1, one_pow, div_one]
  rw [← klLiftIter_three_one_p3StatSeed_eq_kirchhoffWeight hc M y hy]
  constructor
  · rw [← hlin M (3 / 4) (p3StatSeed c 1) y]
    have hmono' : ∀ m : ℕ, ∀ f g : ℕ → ℝ,
        (∀ u ∈ coprimeModP 3 1, f u ≤ g u) →
        ∀ r ∈ coprimeModP 3 (1 + m), klLiftIter 3 c 1 1 f m r ≤ klLiftIter 3 c 1 1 g m r := by
      intro m; induction m with
      | zero => intro f g hfg r hr; simpa [klLiftIter] using hfg r hr
      | succ m ihm =>
          intro f g hfg r _
          change klCycleSum 3 c (1 + m + 1) 1 (klLiftIter 3 c 1 1 f m) r ≤
            klCycleSum 3 c (1 + m + 1) 1 (klLiftIter 3 c 1 1 g m) r
          simp_rw [klCycleSum_eq_sum_klMatrixCoeff, show 1 + m + 1 - 1 = 1 + m by omega]
          exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
            (ihm f g hfg u hu) (klMatrixCoeff_nonneg (by decide : Nat.Prime 3) one_pos r u)
    exact hmono' M (fun u => (3 / 4) * p3StatSeed c 1 u) (fun _ => 1) hbase_lo y hy
  · rw [← hlin M (3 / 2) (p3StatSeed c 1) y]
    have hmono' : ∀ m : ℕ, ∀ f g : ℕ → ℝ,
        (∀ u ∈ coprimeModP 3 1, f u ≤ g u) →
        ∀ r ∈ coprimeModP 3 (1 + m), klLiftIter 3 c 1 1 f m r ≤ klLiftIter 3 c 1 1 g m r := by
      intro m; induction m with
      | zero => intro f g hfg r hr; simpa [klLiftIter] using hfg r hr
      | succ m ihm =>
          intro f g hfg r _
          change klCycleSum 3 c (1 + m + 1) 1 (klLiftIter 3 c 1 1 f m) r ≤
            klCycleSum 3 c (1 + m + 1) 1 (klLiftIter 3 c 1 1 g m) r
          simp_rw [klCycleSum_eq_sum_klMatrixCoeff, show 1 + m + 1 - 1 = 1 + m by omega]
          exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
            (ihm f g hfg u hu) (klMatrixCoeff_nonneg (by decide : Nat.Prime 3) one_pos r u)
    exact hmono' M (fun _ => 1) (fun u => (3 / 2) * p3StatSeed c 1 u) hbase_hi y hy

/-! ## 3. Uniform `p = 3` Haar Half-Mass Lower Bound & TV Separation -/

/-- Uniform Haar half-mass lower bound for `normalizedSyracuseDensity 3 c 1 M` (`0` Axioms). -/
theorem p3_haar_half_mass_uniform_lower_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ M : ℕ,
      c₀ ≤ (((coprimeModP 3 (1 + M)).filter
        (fun r => (1 / 2 : ℝ) ≤ normalizedSyracuseDensity 3 c 1 M r)).card : ℝ) /
        ((coprimeModP 3 (1 + M)).card : ℝ) := by
  obtain ⟨C32, hC32_pos, hlp⟩ :=
    kirchhoffWeight_all_c_lp_uniform_bound (p := 3 / 2) (by norm_num) (by norm_num)
  set K : ℝ := (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * C32
  have hK_pos : 0 < K := by positivity
  set t : ℝ := (1 : ℝ) / (4 * K)
  have ht_pos : 0 < t := by positivity
  refine ⟨t ^ (3 : ℕ) / 4, by positivity, fun {c} hc M => ?_⟩
  set S := coprimeModP 3 (1 + M)
  set E := S.filter (fun r => (1 / 2 : ℝ) ≤ normalizedSyracuseDensity 3 c 1 M r)
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + M)).card_pos
  have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  have hmean1 : (∑ r ∈ S, normalizedSyracuseDensity 3 c 1 M r) / (S.card : ℝ) = 1 := by
    have hiter : ∀ m : ℕ, (∑ r ∈ coprimeModP 3 (1 + m), klLiftIter 3 c 1 1 (fun _ => 1) m r) /
        ((coprimeModP 3 (1 + m)).card : ℝ) = 1 := by
      intro m; induction m with
      | zero =>
          have hpos : (0 : ℝ) < ((coprimeModP 3 1).card : ℝ) := by
            exact_mod_cast (coprimeModP_nonempty (by decide : Nat.Prime 3) le_rfl).card_pos
          simp [klLiftIter, hpos.ne']
      | succ m ih =>
          have havg := klCycleSum_avg_eq_kirchhoff_lam (p := 3) (c := c) (k := 1 + m + 1) (α := 1)
            (by decide) (by decide) hc (by omega) one_pos (klLiftIter 3 c 1 1 (fun _ => 1) m)
          have hcr : ((coprimeModP 3 (1 + m + 1)).card : ℝ) = 3 * ((coprimeModP 3 (1 + m)).card : ℝ) := by
            rw [card_coprimeModP_eq_totient (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + m + 1),
                card_coprimeModP_eq_totient (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + m),
                totient_three_pow_eq (by omega), totient_three_pow_eq (by omega),
                show 1 + m + 1 - 1 = (1 + m - 1) + 1 by omega, pow_succ']; push_cast; ring
          rw [show 1 + (m + 1) = 1 + m + 1 by omega]
          change (∑ r ∈ coprimeModP 3 (1 + m + 1), klCycleSum 3 c (1 + m + 1) 1 (klLiftIter 3 c 1 1 (fun _ => 1) m) r) /
            ((coprimeModP 3 (1 + m + 1)).card : ℝ) = 1
          rw [havg, hlam1, show 1 + m + 1 - 1 = 1 + m by omega, hcr]; push_cast
          have hpos' : ((coprimeModP 3 (1 + m)).card : ℝ) ≠ 0 := by
            exact_mod_cast (coprimeModP_nonempty (by decide : Nat.Prime 3) (by omega)).card_pos.ne'
          field_simp [hpos']; linarith [(div_eq_iff hpos').mp ih]
    simpa [S, normalizedSyracuseDensity, hlam1] using hiter M
  have hnn : ∀ r ∈ S, 0 ≤ normalizedSyracuseDensity 3 c 1 M r := fun r _ => by
    unfold normalizedSyracuseDensity; rw [hlam1, one_pow, div_one]
    have hnn_i : ∀ m s : ℕ, 0 ≤ klLiftIter 3 c 1 1 (fun _ => 1) m s := by
      intro m; induction m with
      | zero => intro _; norm_num [klLiftIter]
      | succ m ih => intro s; exact klCycleSum_nonneg (by decide) one_pos (fun _ _ => ih _) s
    exact hnn_i M r
  have h32_bd : (∑ r ∈ S, (normalizedSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ)) / (S.card : ℝ) ≤ K := by
    have h1 : ∑ r ∈ S, (normalizedSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ) ≤
        (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * ∑ r ∈ S, (kirchhoffWeight c (1 + M) r) ^ (3 / 2 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
      have hhi := (p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight hc M r hr).2
      have hkw_nn : 0 ≤ kirchhoffWeight c (1 + M) r := by
        linarith [(p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight hc M r hr).2, hnn r hr]
      calc (normalizedSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ)
          ≤ ((3 / 2 : ℝ) * kirchhoffWeight c (1 + M) r) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (hnn r hr) hhi (by norm_num)
        _ = (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * (kirchhoffWeight c (1 + M) r) ^ (3 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) hkw_nn
    have h2 := div_le_div_of_nonneg_right h1 hcard_pos.le
    rw [mul_div_assoc] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hlp (c := c) (r := 1 + M) (by omega) (by omega)) (by positivity))
  -- Split mean into complement (< 1/2) and E (>= 1/2); apply Young's inequality on E.
  have htail : (1 / 2 : ℝ) ≤ (∑ r ∈ E, normalizedSyracuseDensity 3 c 1 M r) / (S.card : ℝ) := by
    have hcomp_le : (∑ r ∈ S \ E, normalizedSyracuseDensity 3 c 1 M r) ≤ (1 / 2 : ℝ) * (S.card : ℝ) := by
      calc _ ≤ ∑ _r ∈ S \ E, (1 / 2 : ℝ) := Finset.sum_le_sum fun r hr =>
                (not_le.mp fun hle => (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, hle⟩)).le
        _ = ((S \ E).card : ℝ) * (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (by norm_num)
        _ = (1 / 2 : ℝ) * (S.card : ℝ) := by ring
    have hsplit : ∑ r ∈ E, normalizedSyracuseDensity 3 c 1 M r +
        ∑ r ∈ S \ E, normalizedSyracuseDensity 3 c 1 M r = ∑ r ∈ S, normalizedSyracuseDensity 3 c 1 M r := by
      rw [add_comm]; exact Finset.sum_sdiff (Finset.filter_subset _ _)
    have hS_eq : ∑ r ∈ S, normalizedSyracuseDensity 3 c 1 M r = (S.card : ℝ) := by
      have := (div_eq_iff hcard_pos.ne').mp hmean1; linarith
    rw [le_div_iff₀ hcard_pos]; linarith
  have hyoung : ∀ a : ℝ, 0 ≤ a →
      a ≤ (2 / 3 : ℝ) * t * a ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * (1 / t ^ (2 : ℕ)) := fun a ha => by
    have h := Real.geom_mean_le_arith_mean2_weighted
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (mul_nonneg ht_pos.le (Real.rpow_nonneg ha (3 / 2 : ℝ)))
      (by positivity : (0 : ℝ) ≤ 1 / t ^ (2 : ℕ)) (by norm_num : (2 / 3 : ℝ) + 1 / 3 = 1)
    have hlhs : (t * a ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * (1 / t ^ (2 : ℕ)) ^ (1 / 3 : ℝ) = a := by
      rw [Real.mul_rpow ht_pos.le (Real.rpow_nonneg ha _), ← Real.rpow_mul ha,
          show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
          one_div, Real.inv_rpow (pow_nonneg ht_pos.le 2),
          ← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
      norm_num; field_simp [(Real.rpow_pos_of_pos ht_pos (2 / 3 : ℝ)).ne']
    linarith [h, hlhs]
  have hE_sum : ∑ r ∈ E, normalizedSyracuseDensity 3 c 1 M r ≤
      (2 / 3 : ℝ) * t * ∑ r ∈ S, (normalizedSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ) +
        (1 / 3 : ℝ) * (1 / t ^ (2 : ℕ)) * (E.card : ℝ) := by
    calc _ ≤ ∑ r ∈ E, ((2 / 3 : ℝ) * t * (normalizedSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ) +
              (1 / 3 : ℝ) * (1 / t ^ (2 : ℕ))) :=
              Finset.sum_le_sum fun r hr => hyoung _ (hnn r (Finset.mem_filter.mp hr).1)
      _ = (2 / 3 : ℝ) * t * ∑ r ∈ E, (normalizedSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ) +
            (1 / 3 : ℝ) * (1 / t ^ (2 : ℕ)) * (E.card : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by
              have hsub : ∑ r ∈ E, (normalizedSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ) ≤
                  ∑ r ∈ S, (normalizedSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
                  (fun r hr _ => Real.rpow_nonneg (hnn r hr) (3 / 2 : ℝ))
              have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 2 / 3 * t)
              linarith
  have hdiv := div_le_div_of_nonneg_right hE_sum hcard_pos.le
  rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
  have hfirst : (2 / 3 : ℝ) * t * ((∑ r ∈ S, (normalizedSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ)) / (S.card : ℝ)) ≤
      1 / 6 := by
    calc _ ≤ (2 / 3 : ℝ) * t * K := mul_le_mul_of_nonneg_left h32_bd (by positivity)
      _ = 1 / 6 := by dsimp [t]; field_simp [hK_pos.ne']; ring
  have hgoal : (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) * (1 / t ^ (2 : ℕ)) * ((E.card : ℝ) / (S.card : ℝ)) := by
    linarith [htail, hdiv, hfirst]
  have hprob_ge : t ^ (2 : ℕ) ≤ (E.card : ℝ) / (S.card : ℝ) := by
    have ht2_pos : 0 < t ^ (2 : ℕ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hgoal (by positivity : (0 : ℝ) ≤ 3 * t ^ (2 : ℕ))
    have hl : 3 * t ^ (2 : ℕ) * (1 / 3 : ℝ) = t ^ (2 : ℕ) := by ring
    have hr : 3 * t ^ (2 : ℕ) * ((1 / 3 : ℝ) * (1 / t ^ (2 : ℕ)) * ((E.card : ℝ) / (S.card : ℝ))) =
        (E.card : ℝ) / (S.card : ℝ) := by field_simp [ht2_pos.ne']
    linarith
  have hle_t3 : t ^ (3 : ℕ) / 4 ≤ t ^ (2 : ℕ) := by
    by_cases ht1 : t ≤ 1
    · nlinarith [pow_nonneg ht_pos.le 2]
    · have : (E.card : ℝ) / (S.card : ℝ) ≤ 1 := by
        rw [div_le_one hcard_pos]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      linarith [hprob_ge, show (1 : ℝ) < t ^ (2 : ℕ) by nlinarith]
  exact hle_t3.trans hprob_ge

/-- Total variation distance from Haar uniform on `(ℤ / p^k ℤ)^×`. -/
def finsetTV (p k : ℕ) (ν : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r ∈ coprimeModP p k, |ν r - 1 / ((coprimeModP p k).card : ℝ)|

lemma haar_sub_measure_le_finsetTV {p k : ℕ} {ν : ℕ → ℝ} {E : Finset ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hE : E ⊆ coprimeModP p k)
    (hsum : ∑ r ∈ coprimeModP p k, ν r = 1) :
    (E.card : ℝ) / ((coprimeModP p k).card : ℝ) - ∑ r ∈ E, ν r ≤ finsetTV p k ν := by
  set S := coprimeModP p k
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (coprimeModP_nonempty hp hk).card_pos
  have hdiff0 : ∑ r ∈ S, (1 / (S.card : ℝ) - ν r) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ hcard_pos.ne', hsum, sub_self]
  have hsplit : ∑ r ∈ E, (1 / (S.card : ℝ) - ν r) + ∑ r ∈ S \ E, (1 / (S.card : ℝ) - ν r) = 0 := by
    rw [add_comm, Finset.sum_sdiff hE]; exact hdiff0
  have h1 : ∑ r ∈ E, (1 / (S.card : ℝ) - ν r) ≤ ∑ r ∈ E, |ν r - 1 / (S.card : ℝ)| :=
    Finset.sum_le_sum fun r _ => by rw [abs_sub_comm]; exact le_abs_self _
  have h2 : ∑ r ∈ S \ E, (ν r - 1 / (S.card : ℝ)) ≤ ∑ r ∈ S \ E, |ν r - 1 / (S.card : ℝ)| :=
    Finset.sum_le_sum fun r _ => le_abs_self _
  have hneg : ∑ r ∈ S \ E, (ν r - 1 / (S.card : ℝ)) = ∑ r ∈ E, (1 / (S.card : ℝ) - ν r) := by
    have : ∑ r ∈ S \ E, (ν r - 1 / (S.card : ℝ)) = -(∑ r ∈ S \ E, (1 / (S.card : ℝ) - ν r)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [hsplit]
  have htot : ∑ r ∈ E, |ν r - 1 / (S.card : ℝ)| + ∑ r ∈ S \ E, |ν r - 1 / (S.card : ℝ)| =
      ∑ r ∈ S, |ν r - 1 / (S.card : ℝ)| := by rw [add_comm]; exact Finset.sum_sdiff hE
  have heq_lhs : (E.card : ℝ) / (S.card : ℝ) - ∑ r ∈ E, ν r = ∑ r ∈ E, (1 / (S.card : ℝ) - ν r) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  unfold finsetTV; linarith

/-- **TV Separation Theorem for Any Exact `p = 3, α = 1` Eigenmeasure (`0` Axioms).** -/
theorem p3_sub_unit_tv_lower_and_eq_one_criterion :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) →
      ∀ {σ : ℕ → ℕ → ℝ} {μ : ℝ},
        0 < μ → IsProjectiveProbSystem 3 σ →
        (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
          ∑ r ∈ coprimeModP 3 (k + 1), σ (k + 1) r * klMatrixCoeff 3 c (k + 1) 1 r u = μ * σ k u) →
        (∀ M : ℕ, c₀ - 2 * μ ^ M ≤ finsetTV 3 (1 + M) (σ (1 + M))) ∧
        ((∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, 1 ≤ M → finsetTV 3 (1 + M) (σ (1 + M)) ≤ c₀ - δ) →
          1 ≤ μ) := by
  obtain ⟨c₀, hc₀_pos, hhaar⟩ := p3_haar_half_mass_uniform_lower_bound
  refine ⟨c₀, hc₀_pos, fun {c} hc {σ μ} hμ hproj h1step => ?_⟩
  have htv_ge : ∀ M : ℕ, c₀ - 2 * μ ^ M ≤ finsetTV 3 (1 + M) (σ (1 + M)) := fun M => by
    have hiter : ∑ r ∈ coprimeModP 3 (1 + M), σ (1 + M) r * normalizedSyracuseDensity 3 c 1 M r = μ ^ M := by
      have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
      unfold normalizedSyracuseDensity; rw [hlam1, one_pow]; simp_rw [div_one]
      induction M with
      | zero => simpa [klLiftIter] using hproj.sum_one 1 le_rfl
      | succ M ih =>
          rw [show 1 + (M + 1) = 1 + M + 1 by omega]
          change ∑ r ∈ coprimeModP 3 (1 + M + 1),
            σ (1 + M + 1) r * klCycleSum 3 c (1 + M + 1) 1 (klLiftIter 3 c 1 1 (fun _ => 1) M) r = μ ^ (M + 1)
          simp_rw [klCycleSum_eq_sum_klMatrixCoeff, show 1 + M + 1 - 1 = 1 + M by omega, Finset.mul_sum]
          rw [Finset.sum_comm]
          have : ∀ u ∈ coprimeModP 3 (1 + M),
              ∑ r ∈ coprimeModP 3 (1 + M + 1),
                σ (1 + M + 1) r * (klMatrixCoeff 3 c (1 + M + 1) 1 r u * klLiftIter 3 c 1 1 (fun _ => 1) M u) =
              μ * (σ (1 + M) u * klLiftIter 3 c 1 1 (fun _ => 1) M u) := fun u hu => by
            calc _ = (∑ r ∈ coprimeModP 3 (1 + M + 1), σ (1 + M + 1) r * klMatrixCoeff 3 c (1 + M + 1) 1 r u) *
                    klLiftIter 3 c 1 1 (fun _ => 1) M u := by
                      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [h1step (1 + M) (by omega) u hu]; ring
          rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ih, pow_succ']
    set E := (coprimeModP 3 (1 + M)).filter (fun r => (1 / 2 : ℝ) ≤ normalizedSyracuseDensity 3 c 1 M r)
    have hE_le : ∑ r ∈ E, σ (1 + M) r ≤ 2 * μ ^ M := by
      have h1 : (1 / 2 : ℝ) * ∑ r ∈ E, σ (1 + M) r ≤
          ∑ r ∈ E, σ (1 + M) r * normalizedSyracuseDensity 3 c 1 M r := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
        have hnn_r := hproj.nonneg (1 + M) (by omega) r (Finset.mem_filter.mp hr).1
        nlinarith [(Finset.mem_filter.mp hr).2]
      have h2 : ∑ r ∈ E, σ (1 + M) r * normalizedSyracuseDensity 3 c 1 M r ≤ μ ^ M := by
        rw [← hiter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r hr _ => ?_
        have hnn_r := hproj.nonneg (1 + M) (by omega) r hr
        have hnn_h : 0 ≤ normalizedSyracuseDensity 3 c 1 M r := by
          have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
          unfold normalizedSyracuseDensity; rw [hlam1, one_pow]; simp_rw [div_one]
          have hnn_i : ∀ m s : ℕ, 0 ≤ klLiftIter 3 c 1 1 (fun _ => 1) m s := by
            intro m; induction m with
            | zero => intro _; norm_num [klLiftIter]
            | succ m ih => intro s; exact klCycleSum_nonneg (by decide) one_pos (fun _ _ => ih _) s
          exact hnn_i M r
        exact mul_nonneg hnn_r hnn_h
      linarith
    have htv := haar_sub_measure_le_finsetTV (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + M)
      (E := E) (Finset.filter_subset _ (coprimeModP 3 (1 + M))) (hproj.sum_one (1 + M) (by omega))
    linarith [hhaar hc M, hE_le, htv]
  refine ⟨htv_ge, fun ⟨δ, hδ, htv_le⟩ => ?_⟩
  by_contra hlt; push Not at hlt
  have hpow0 : Tendsto (fun M : ℕ => 2 * μ ^ M) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ.le hlt).const_mul 2
  obtain ⟨M, hM1, hM_lt⟩ : ∃ M : ℕ, 1 ≤ M ∧ 2 * μ ^ M < δ := by
    have hev := hpow0.eventually (gt_mem_nhds hδ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    exact ⟨max N 1, le_max_right _ _, hN _ (le_max_left _ _)⟩
  linarith [htv_ge M, htv_le M hM1]

/-! ## 4. Principal Declaration `#649` -/

/-- **Principal Declaration `#649` (`krasikov_prime_dichotomy_exact_eigenmeasure_and_haar_separation_core`):**
Bundles unconditional (`0` axioms; `collatz_conjecture_closed = false`) sub-unit `L^q` prime
dichotomy (`p ≥ 5` collapse `< 39/40`, `≤ 6/p`, exponential Haar tail decay vs `p = 3`
`1 < lam_3(q)^{1/q}`), odd-prime Hensel order lift and exact zero-slack profinite eigenmeasure
existence (`=`), exact `p = 3, α = 1` `[3/4, 3/2]` Kirchhoff sandwich, and uniform Haar half-mass
TV separation. -/
theorem krasikov_prime_dichotomy_exact_eigenmeasure_and_haar_separation_core :
    (∀ {p : ℕ} {α q : ℝ}, p.Prime → p % 2 = 1 → 0 < α → 0 < q → q ≤ 1 →
      feketeKrasikovFloor p α ≤ (kirchhoffLamP p (α * q)) ^ (1 / q) / kirchhoffLamP p α) ∧
    (∀ {p : ℕ}, p.Prime → 5 ≤ p →
      feketeKrasikovFloor p 1 < 39 / 40 ∧ feketeKrasikovFloor p 1 ≤ 6 / (p : ℝ)) ∧
    (∀ {q : ℝ}, 0 < q → q < 1 → 1 < (kirchhoffLamP 3 q) ^ (1 / q)) ∧
    (∀ {p : ℕ} {c : ℤ} {α : ℝ}, p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      (∀ k : ℕ, 1 ≤ k → orderOf (2 : ZMod (p ^ k)) = Nat.totient (p ^ k)) ∧
      ∃ (σ : ℕ → ℕ → ℝ) (μ : ℝ),
        μ = feketeKrasikovFloor p α * kirchhoffLamP p α ∧ 0 < μ ∧
        IsProjectiveProbSystem p σ ∧
        (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
          ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
            (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u) ∧
        (σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2) = μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α) ∧
        (∀ k : ℕ, 1 ≤ k →
          ∑ u ∈ sigmaSupport p k σ,
            Real.log ((2 : ℝ) ^ (-α) +
              ((p : ℝ) / 2) ^ α / μ *
                (σ (k + 1) (oddChildModP p c (k + 1) u) / σ k (div2ModP p k u))) = 0)) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ M : ℕ, ∀ y ∈ coprimeModP 3 (1 + M),
      klLiftIter 3 c 1 1 (p3StatSeed c 1) M y = kirchhoffWeight c (1 + M) y ∧
      (3 / 4 : ℝ) * kirchhoffWeight c (1 + M) y ≤ normalizedSyracuseDensity 3 c 1 M y ∧
      normalizedSyracuseDensity 3 c 1 M y ≤ (3 / 2 : ℝ) * kirchhoffWeight c (1 + M) y) ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧
      (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ M : ℕ,
        c₀ ≤ (((coprimeModP 3 (1 + M)).filter
          (fun r => (1 / 2 : ℝ) ≤ normalizedSyracuseDensity 3 c 1 M r)).card : ℝ) /
          ((coprimeModP 3 (1 + M)).card : ℝ)) ∧
      (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) →
        ∀ {σ : ℕ → ℕ → ℝ} {μ : ℝ}, 0 < μ → IsProjectiveProbSystem 3 σ →
          (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
            ∑ r ∈ coprimeModP 3 (k + 1), σ (k + 1) r * klMatrixCoeff 3 c (k + 1) 1 r u = μ * σ k u) →
          (∀ M : ℕ, c₀ - 2 * μ ^ M ≤ finsetTV 3 (1 + M) (σ (1 + M))) ∧
          ((∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, 1 ≤ M → finsetTV 3 (1 + M) (σ (1 + M)) ≤ c₀ - δ) →
            1 ≤ μ))) :=
  ⟨fun hp hp_odd hα hq0 hq1 => feketeKrasikovFloor_le_subunit_rpow_lam hp hp_odd hα hq0 hq1,
   fun hp hp5 => feketeKrasikovFloor_one_bounds_of_five_le hp hp5,
   fun hq0 hq1 => kirchhoffLamP_three_subunit_rpow_gt_one hq0 hq1,
   fun hp hp_odd hc hα hord2 =>
     ⟨orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2,
      exists_exact_optimal_two_map_eigenmeasure hp hp_odd hc hα hord2⟩,
   fun hc M y hy =>
     ⟨klLiftIter_three_one_p3StatSeed_eq_kirchhoffWeight hc M y hy,
      p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight hc M y hy⟩,
   by
     obtain ⟨c₀, hc₀, h1⟩ := p3_haar_half_mass_uniform_lower_bound
     obtain ⟨c₁, hc₁, h2⟩ := p3_sub_unit_tv_lower_and_eq_one_criterion
     refine ⟨min c₀ c₁, lt_min hc₀ hc₁, fun hc M => (min_le_left _ _).trans (h1 hc M),
       fun {c} hc {σ μ} hμ hproj hstep => ?_⟩
     obtain ⟨hl, he⟩ := h2 hc hμ hproj hstep
     exact ⟨fun M => (sub_le_sub_right (min_le_right _ _) _).trans (hl M),
       fun ⟨δ, hδ, hle⟩ => he ⟨δ, hδ, fun M hM => (hle M hM).trans (sub_le_sub_right (min_le_right _ _) _)⟩⟩⟩

end

end CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore

/- APAF Bioinformatics | KrasikovPrimeDichotomyAndHaarSeparationCore.lean | Approved | 2026-12-24 -/
