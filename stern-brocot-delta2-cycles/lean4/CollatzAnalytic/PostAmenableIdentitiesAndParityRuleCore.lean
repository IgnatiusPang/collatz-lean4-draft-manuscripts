/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PostAmenableFullSpaceAndLagEnergyBase
import CollatzAnalytic.FiniteLevelChiSqSurrogateBarrierBase
import CollatzAnalytic.ShiftedPrefixNonMatchAndA1ParityRuleBase

/-!
# Post-Amenable Identities, Chi-Squared Barrier, and Mod-`p` `a₁` Parity Rule Core (`SB-736` Module 4/4)
Thin packaging core uniting Modules 1 to 3 (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero legacy `#613`/`#614`/`#689`
hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).
-/

namespace CollatzAnalytic.PostAmenableIdentitiesAndParityRuleCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.TwinRootElementaryBoundsBase
open CollatzAnalytic.PostAmenableFullSpaceAndLagEnergyBase
open CollatzAnalytic.FiniteLevelChiSqSurrogateBarrierBase
open CollatzAnalytic.ShiftedPrefixNonMatchAndA1ParityRuleBase

/-! ## 1. Concrete `p = 3` Full-Space `L²` Evaluation (`10/9` and `10/7`) -/

private lemma sb736_p3_alpha1_rec_unique {k : ℕ} (f v : ℕ → ℝ)
    (hv : ∀ r ∈ coprimeModP 3 k, v r = (1 / 2 : ℝ) * v (mul2ModP 3 k r) + (3 / 2 : ℝ) * dualCP 3 1 k f r)
    (r : ℕ) (hr : r ∈ coprimeModP 3 k) :
    klCycleSum 3 1 k 1 f r / kirchhoffLamP 3 1 = v r := by
  have hlam : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  have hrec : ∀ s ∈ coprimeModP 3 k,
      klCycleSum 3 1 k 1 f s / kirchhoffLamP 3 1 =
        (1 / 2 : ℝ) * (klCycleSum 3 1 k 1 f (mul2ModP 3 k s) / kirchhoffLamP 3 1) +
          (3 / 2 : ℝ) * dualCP 3 1 k f s := fun s hs => by
    rw [hlam, div_one, div_one, klCycleSum_exact_recurrence (by decide) (by decide) one_pos f hs]
    norm_num
  let d : ℕ → ℝ := fun s => |klCycleSum 3 1 k 1 f s / kirchhoffLamP 3 1 - v s|
  obtain ⟨rm, hrm, hmax⟩ := Finset.exists_max_image (coprimeModP 3 k) d ⟨r, hr⟩
  have h0 : d rm = 0 := by
    have hstep : d rm = (1 / 2 : ℝ) * d (mul2ModP 3 k rm) := by
      dsimp [d]
      rw [show klCycleSum 3 1 k 1 f rm / kirchhoffLamP 3 1 - v rm =
        (1 / 2 : ℝ) * (klCycleSum 3 1 k 1 f (mul2ModP 3 k rm) / kirchhoffLamP 3 1 - v (mul2ModP 3 k rm))
        by linarith [hrec rm hrm, hv rm hrm], abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hnn : 0 ≤ d rm := abs_nonneg _
    linarith [hmax (mul2ModP 3 k rm) (mul2ModP_mem (by decide) (by decide) hrm)]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((hmax r hr).trans h0.le) (abs_nonneg _)))

private lemma sb736_p3_fullspace_l2_values :
    (let _ : NeZero (3 ^ 1) := ⟨by decide⟩;
      haarNormSq (kpFullIter 3 1 (by decide) (by decide) (by decide) ((2 : ℝ) ^ (-(1 : ℝ))) 0) = 10 / 9) ∧
    (let _ : NeZero (3 ^ 2) := ⟨by decide⟩;
      haarNormSq (kpFullIter 3 1 (by decide) (by decide) (by decide) ((2 : ℝ) ^ (-(1 : ℝ))) 1) = 10 / 7) := by
  have hcop1 : coprimeModP 3 1 = {1, 2} := by decide
  have hcop2 : coprimeModP 3 2 = {1, 2, 4, 5, 7, 8} := by decide
  let vn : ℕ → ℝ := fun r => match r with
    | 1 => 20 / 21 | 2 => 40 / 21 | 4 => 17 / 21 | 5 => 10 / 21 | 7 => 5 / 21 | 8 => 34 / 21 | _ => 0
  have hnorm_eq : ∀ r ∈ coprimeModP 3 2, normalizedSyracuseDensity 3 1 1 1 r = vn r := fun r hr => by
    unfold normalizedSyracuseDensity klLiftIter; rw [pow_one, show (1 : ℕ) + 0 + 1 = 2 by rfl]
    refine sb736_p3_alpha1_rec_unique (fun _ => 1) vn (fun s hs => ?_) r hr
    unfold dualCP; rw [show 2 - 1 = 1 by rfl, hcop1, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      show oddChildModP 3 1 2 1 = 2 by decide, show oddChildModP 3 1 2 2 = 8 by decide]
    rw [hcop2] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [vn, mul2ModP]
  have hs1 : statSyracuseDensity 3 1 1 0 1 = 2 / 3 := by
    rw [statSyracuseDensity_zero]; unfold statSeedModP
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [hnorm_eq 1 (by decide), hnorm_eq 4 (by decide), hnorm_eq 7 (by decide)]; norm_num [vn]
  have hs2 : statSyracuseDensity 3 1 1 0 2 = 4 / 3 := by
    rw [statSyracuseDensity_zero]; unfold statSeedModP
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [hnorm_eq 2 (by decide), hnorm_eq 5 (by decide), hnorm_eq 8 (by decide)]; norm_num [vn]
  let v2 : ℕ → ℝ := fun r => match r with
    | 1 => 16 / 21 | 2 => 32 / 21 | 4 => 22 / 21 | 5 => 8 / 21 | 7 => 4 / 21 | 8 => 44 / 21 | _ => 0
  have h2_eq : ∀ r ∈ coprimeModP 3 2, statSyracuseDensity 3 1 1 1 r = v2 r := fun r hr => by
    rw [statSyracuseDensity_succ, show 1 + 0 + 1 = 2 by rfl]
    refine sb736_p3_alpha1_rec_unique (statSyracuseDensity 3 1 1 0) v2 (fun s hs => ?_) r hr
    unfold dualCP; rw [show 2 - 1 = 1 by rfl, hcop1, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      show oddChildModP 3 1 2 1 = 2 by decide, show oddChildModP 3 1 2 2 = 8 by decide, hs1, hs2]
    rw [hcop2] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [v2, mul2ModP]
  refine ⟨?_, ?_⟩
  · dsimp only
    have hl2 := kpFullIter_haarNormSq_eq_statSyracuseDensity_l2
      (p := 3) (c := 1) (α := 1) (by decide) (by decide) (by decide) one_pos 0
    dsimp only at hl2; rw [hl2, show 1 + 0 = 1 by rfl, hcop1]; norm_num [hs1, hs2]
  · dsimp only
    have hl2 := kpFullIter_haarNormSq_eq_statSyracuseDensity_l2
      (p := 3) (c := 1) (α := 1) (by decide) (by decide) (by decide) one_pos 1
    dsimp only at hl2
    have hcongr : ∑ r ∈ coprimeModP 3 2, (statSyracuseDensity 3 1 1 1 r) ^ 2 =
        ∑ r ∈ coprimeModP 3 2, (v2 r) ^ 2 := Finset.sum_congr rfl fun r hr => by rw [h2_eq r hr]
    rw [hl2, show 1 + 1 = 2 by rfl, hcongr, hcop2]; norm_num [v2]

/-! ## 2. Explicit Non-Vacuity Witnesses for `p ∈ {3, 5, 7, 11, 13}` -/

/-- Non-vacuity witness at `p = 3`: exact full-space norms `10/9` and `10/7`, exact `V₁ → V₂`
ratio `5/7` at `w = 1/2`, exact chi-squared ratios `9/7` and `128897/106799`, and even-`a₁`
vanishing identically for all `k ≥ 2`. -/
theorem sb736_nonvacuity_witness_p3 :
    (let _ : NeZero (3 ^ 1) := ⟨by decide⟩;
      haarNormSq (kpFullIter 3 1 (by decide) (by decide) (by decide) ((2 : ℝ) ^ (-(1 : ℝ))) 0) = 10 / 9) ∧
    (let _ : NeZero (3 ^ 2) := ⟨by decide⟩;
      haarNormSq (kpFullIter 3 1 (by decide) (by decide) (by decide) ((2 : ℝ) ^ (-(1 : ℝ))) 1) = 10 / 7) ∧
    (let _ : NeZero (3 ^ 1) := ⟨by decide⟩;
      ∃ f : (ZMod (3 ^ 1))ˣ → ℂ, inVM 3 1 f ∧ 0 < haarNormSq f ∧
        haarNormSq (kpOp 3 1 1 (by decide) (by decide) (by decide) (1 / 2) f) / haarNormSq f = 5 / 7) ∧
    (∑ r ∈ coprimeModP 3 2,
        (statSyracuseDensity 3 1 1 1 r) ^ 2 / statSyracuseDensity 3 1 1 0 (r % 3 ^ 1)) /
      ((coprimeModP 3 2).card : ℝ) = 9 / 7 ∧
    (∑ r ∈ coprimeModP 3 3,
        (statSyracuseDensity 3 1 1 2 r) ^ 2 / statSyracuseDensity 3 1 1 1 (r % 3 ^ 2)) /
      ((coprimeModP 3 3).card : ℝ) = 128897 / 106799 ∧
    (∀ a₁ : ℕ, (¬ hasMatchingA' 3 (by decide) 1 1 a₁) ↔ a₁ % 2 = 0) := by
  have ⟨hh1, hh2⟩ := sb736_p3_fullspace_l2_values
  have ⟨hchi1, hchi2⟩ := statSyracuseDensity_chi_sq_witness_p3_exact
  have hzero : ∃ f : (ZMod (3 ^ 1))ˣ → ℂ, inVM 3 1 f ∧ 0 < haarNormSq f ∧
      haarNormSq (kpOp 3 1 1 (by decide) (by decide) (by decide) (1 / 2) f) / haarNormSq f = 5 / 7 := by
    let u1 : (ZMod (3 ^ 1))ˣ := ZMod.unitOfCoprime 1 (by decide)
    let u2 : (ZMod (3 ^ 1))ˣ := ZMod.unitOfCoprime 2 (by decide)
    have h1 : u1.val.val = 1 := by decide
    have h2 : u2.val.val = 2 := by decide
    have hne : u1 ≠ u2 := fun h => by have := congrArg (fun u : (ZMod (3 ^ 1))ˣ => u.val.val) h; omega
    have huniv : (Finset.univ : Finset (ZMod (3 ^ 1))ˣ) = {u1, u2} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have : Nontrivial (ZMod (3 ^ 1)) := ⟨⟨0, 1, by decide⟩⟩
      have hvne0 : u.val.val ≠ 0 := fun h0 =>
        absurd (ZMod.val_injective (3 ^ 1) (h0.trans (ZMod.val_zero (n := 3 ^ 1)).symm) ▸ u.isUnit) not_isUnit_zero
      by_cases hv1 : u.val.val = 1
      · exact Or.inl (Units.ext (ZMod.val_injective (3 ^ 1) (hv1.trans h1.symm)))
      · have hlt := ZMod.val_lt u.val
        exact Or.inr (Units.ext (ZMod.val_injective (3 ^ 1) ((by omega : u.val.val = 2).trans h2.symm)))
    let f : (ZMod (3 ^ 1))ˣ → ℂ := fun u => if u.val.val = 1 then 1 else -1
    have hf_vm : inVM 3 1 f := by
      unfold inVM; rw [huniv, Finset.sum_pair hne]; simp [f, h1, h2]
    have hfn_pos : 0 < haarNormSq f := by
      unfold haarNormSq; rw [huniv, Finset.sum_pair hne]; simp [f, h1, h2]
    exact ⟨f, hf_vm, hfn_pos, (kpOp_three_v1_to_v2_at_half_eq_five_sevenths (by decide) hf_vm hfn_pos).1⟩
  exact ⟨hh1, hh2, hzero, hchi1, hchi2, p3_a1_even_vanishes_identically.1⟩

/-- Non-vacuity witness at `p = 5`: strict `χ² > 1` at `twinRootS 5`, `a₁ ≡ 3 (mod 4)` vanishing
at `Δ = 4, c = 3`, and `a₁ ≡ 0 (mod 4)` vanishing at `Δ = 1, c = 3`. -/
theorem sb736_nonvacuity_witness_p5 :
    1 < (∑ r ∈ coprimeModP 5 2,
          (statSyracuseDensity 5 1 (twinRootS 5) 1 r) ^ 2 /
            statSyracuseDensity 5 1 (twinRootS 5) 0 (r % 5 ^ 1)) /
        ((coprimeModP 5 2).card : ℝ) ∧
    (∀ a₁ : ℕ, (¬ hasMatchingA' 5 (by decide) 3 4 a₁) ↔ a₁ % 4 = 3) ∧
    (∀ a₁ : ℕ, (¬ hasMatchingA' 5 (by decide) 3 1 a₁) ↔ a₁ % 4 = 0) :=
  ⟨statSyracuseDensity_chi_sq_witnesses_p5_p11_p13 5 (by decide),
    p5_twin_a1_three_mod_four_vanishes_identically.1,
    p5_delta1_c3_a1_zero_mod_four_vanishes_identically.1⟩

/-- Non-vacuity witness at `p = 7`: full-space Haar-norm bridge at `α = 1, M = 0` and exact
non-matching primitive-frequency zero sum at `k = 2, c = 1, Δ = 1, a = 0, a' = 0`. -/
theorem sb736_nonvacuity_witness_p7 :
    (let _ : NeZero (7 ^ 1) := ⟨by norm_num⟩;
      haarNormSq (kpFullIter 7 1 (by norm_num) (by norm_num) (by norm_num) ((2 : ℝ) ^ (-(1 : ℝ))) 0) =
        (∑ r ∈ coprimeModP 7 1, (statSyracuseDensity 7 1 1 0 r) ^ 2) /
          ((coprimeModP 7 1).card : ℝ)) ∧
    ∑ ξ ∈ primFreqs 7 2,
      ePrimePow 7 2 ((ξ.val : ℤ) * ((shiftedPairDiff 7 2 (by norm_num) 1 1 0 0).val : ℤ)) = 0 :=
  ⟨kpFullIter_haarNormSq_eq_statSyracuseDensity_l2 (by norm_num) (by norm_num) (by norm_num) one_pos 0,
    nonmatch_pair_primitive_sum_eq_zero (by norm_num) (by norm_num) (by norm_num) 1 1 0 0 (by
      unfold isNonMatchModP shiftedPairDiffModP
      simp only [Int.cast_one, Nat.cast_one, Nat.cast_zero, sub_zero, zpow_one, neg_zero, zpow_zero,
        Units.val_one]
      change ((1 : ZMod 7) + 2 - 1) ≠ 0
      decide)⟩

/-- Non-vacuity witness at `p = 11`: strict `χ² > 1` at `twinRootS 11` and primitive-frequency
Ramanujan cancellation at `k = 2, u = 1`. Stated under `∀ p, p = 11 →` to avoid kernel
`isDefEq` unfolding of `coprimeModP 11 2`. -/
theorem sb736_nonvacuity_witness_p11 :
    (∀ p : ℕ, p = 11 →
      1 < (∑ r ∈ coprimeModP p 2,
            (statSyracuseDensity p 1 (twinRootS p) 1 r) ^ 2 /
              statSyracuseDensity p 1 (twinRootS p) 0 (r % p ^ 1)) /
          ((coprimeModP p 2).card : ℝ)) ∧
    ∑ ξ ∈ primFreqs 11 2, ePrimePow 11 2 ((ξ.val : ℤ) * 1) = 0 :=
  ⟨fun p hp => statSyracuseDensity_chi_sq_witnesses_p5_p11_p13 p (by simp [hp]),
    ramanujan_sum_prime_pow_eq_zero_of_not_dvd (p := 11) (k := 2) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness at `p = 13`: strict `χ² > 1` at `twinRootS 13` and primitive-frequency
Ramanujan cancellation at `k = 2, u = 1`. Stated under `∀ p, p = 13 →` to avoid kernel
`isDefEq` unfolding of `coprimeModP 13 2`. -/
theorem sb736_nonvacuity_witness_p13 :
    (∀ p : ℕ, p = 13 →
      1 < (∑ r ∈ coprimeModP p 2,
            (statSyracuseDensity p 1 (twinRootS p) 1 r) ^ 2 /
              statSyracuseDensity p 1 (twinRootS p) 0 (r % p ^ 1)) /
          ((coprimeModP p 2).card : ℝ)) ∧
    ∑ ξ ∈ primFreqs 13 2, ePrimePow 13 2 ((ξ.val : ℤ) * 1) = 0 :=
  ⟨fun p hp => statSyracuseDensity_chi_sq_witnesses_p5_p11_p13 p (by simp [hp]),
    ramanujan_sum_prime_pow_eq_zero_of_not_dvd (p := 13) (k := 2) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ## 3. Principal `SB-736` Bundle -/

/-- **Principal `SB-736` bundle** (`unconditional_structural_and_sharpness`;
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`):
unites the pointwise `kpOp = klCycleSum / kirchhoffLamP` bridge, full-space `r = 0` constant
identity, universal all-`w` `p = 3` level-`1` formula, Cauchy-Schwarz lag-energy bounds,
finite-level chi-squared martingale barrier (`DE-0637` Part 1), Ramanujan non-matching
cancellation, universal mod-`p` `a₁` vanishing residue-class rule, and concrete witnesses for
`p ∈ {3, 5, 7, 11, 13}`. -/
theorem post_amenable_identities_chi2_barrier_and_modp_a1_parity_rule_core :
    (∀ {p m : ℕ} {c : ℤ} {α : ℝ}
      (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)), 1 ≤ m → 0 < α →
      ∀ [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (f : ℕ → ℝ) (r : (ZMod (p ^ (m + 1)))ˣ),
      kpOp p c m hp hp_odd hc ((2 : ℝ) ^ (-α)) (fun y => (f y.val.val : ℂ)) r =
        ((klCycleSum p c (m + 1) α f r.val.val / kirchhoffLamP p α : ℝ) : ℂ)) ∧
    (∀ {p : ℕ} {c : ℤ} {α : ℝ}
      (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)), 0 < α → ∀ (M : ℕ)
      (r : (ZMod (p ^ (1 + M)))ˣ),
      kpFullIter p c hp hp_odd hc ((2 : ℝ) ^ (-α)) M r =
        (statSyracuseDensity p c α M r.val.val : ℂ)) ∧
    (∀ {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) {w : ℝ}, 0 < w → w < 1 →
      ∀ {f : (ZMod (3 ^ 1))ˣ → ℂ}, inVM 3 1 f → 0 < haarNormSq f →
      haarNormSq (kpOp 3 c 1 (by decide) (by decide) hc w f) =
        3 * (1 - w) ^ 2 * (1 + w ^ 2) / (1 + w ^ 2 + w ^ 4) * haarNormSq f ∧
      (1 - w ^ 4) / (1 + w ^ 2 + w ^ 4) < 1) ∧
    (∀ {p m : ℕ} {c : ℤ}
      (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)), 1 ≤ m →
      ∀ {w : ℝ}, 0 < w → w < 1 → ∀ [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
      {f : (ZMod (p ^ m))ˣ → ℂ}, inVM p m f → 0 < haarNormSq f →
      let d₁ := ordTwoModPow p 1 hp_odd
      let dCod := ordTwoModPow p (m + 1) hp_odd
      let qCod := dCod / d₁
      |haarNormSq (kpOp p c m hp hp_odd hc w f) -
          cTwoConst p w * ((1 + w ^ dCod) / (1 - w ^ dCod)) * haarNormSq f| ≤
        2 * cTwoConst p w * haarNormSq f / (1 - w ^ dCod) *
          Real.sqrt (w ^ (2 * d₁) * (1 - w ^ (2 * (qCod - 1) * d₁)) / (1 - w ^ (2 * d₁))) *
          Real.sqrt (∑ r ∈ Finset.Ico 1 qCod, ‖shiftAutocorrRho p c m (r * d₁) f‖ ^ 2)) ∧
    (∀ {p M : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      (∀ u ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M u) →
      let N := ((coprimeModP p (1 + M + 1)).card : ℝ)
      (∑ r ∈ coprimeModP p (1 + M + 1),
          (statSyracuseDensity p c α (M + 1) r) ^ 2 /
            statSyracuseDensity p c α M (r % p ^ (1 + M))) / N =
        1 + (∑ r ∈ coprimeModP p (1 + M + 1),
          (statSyracuseDensity p c α (M + 1) r -
            statSyracuseDensity p c α M (r % p ^ (1 + M))) ^ 2 /
            statSyracuseDensity p c α M (r % p ^ (1 + M))) / N ∧
      ((∃ r ∈ coprimeModP p (1 + M + 1),
          statSyracuseDensity p c α (M + 1) r ≠ statSyracuseDensity p c α M (r % p ^ (1 + M))) →
        1 < (∑ r ∈ coprimeModP p (1 + M + 1),
          (statSyracuseDensity p c α (M + 1) r) ^ 2 /
            statSyracuseDensity p c α M (r % p ^ (1 + M))) / N)) ∧
    (∀ {p k : ℕ}, p.Prime → ∀ (hp_odd : p % 2 = 1), 2 ≤ k →
      ∀ (c : ℤ) (Δ : ℕ) (S : Finset (ℕ × ℕ)) (wt : ℕ × ℕ → ℂ),
      (∀ pair ∈ S, isNonMatchModP p hp_odd c Δ pair.1 pair.2) →
      ∑ ξ ∈ primFreqs p k,
        ∑ pair ∈ S,
          wt pair * ePrimePow p k
            ((ξ.val : ℤ) * ((shiftedPairDiff p k hp_odd c Δ pair.1 pair.2).val : ℤ)) = 0) ∧
    (∀ {p : ℕ}, p.Prime → ∀ (hp_odd : p % 2 = 1),
      orderOf (twoUnitModP p hp_odd) = p - 1 →
      ∀ (c : ℤ), (c : ZMod p) ≠ 0 → ∀ (Δ : ℕ),
      ∃! r₀ : ℕ, r₀ < p - 1 ∧
        ∀ a₁ : ℕ, (¬ hasMatchingA' p hp_odd c Δ a₁) ↔ a₁ % (p - 1) = r₀) ∧
    (∀ p ∈ ({5, 11, 13} : Finset ℕ),
      1 < (∑ r ∈ coprimeModP p 2,
            (statSyracuseDensity p 1 (twinRootS p) 1 r) ^ 2 /
              statSyracuseDensity p 1 (twinRootS p) 0 (r % p ^ 1)) /
          ((coprimeModP p 2).card : ℝ)) :=
  ⟨fun {_ _ _ _} hp hp_odd hc hm hα {_ _} f r =>
      kpOp_eq_klCycleSum_div_kirchhoffLamP hp hp_odd hc hm hα f r,
    fun {_ _ _} hp hp_odd hc hα M r =>
      kpFullIter_eq_statSyracuseDensity hp hp_odd hc hα M r,
    fun {_} hc {_} hw0 hw1 {_} hf hfn =>
      ⟨kpOp_three_v1_to_v2_norm_sq_exact hc hw0 hw1 hf hfn,
        (kpOp_three_v1_to_v2_ratio_c2_eq hc hw0 hw1 hf hfn).2⟩,
    fun {_ _ _} hp hp_odd hc hm {_} hw0 hw1 {_ _ _} {_} hf hfn =>
      kpOp_lag_energy_cauchy_schwarz_exact_bound hp hp_odd hc hm hw0 hw1 hf hfn,
    fun {_ _ _ _} hp hp_odd hc hα hpos =>
      statSyracuseDensity_chi_sq_identity_and_gt_one hp hp_odd hc hα hpos,
    fun {_ _} hp hp_odd hk c Δ S wt hnm =>
      nonmatch_total_primitive_sum_eq_zero hp hp_odd hk c Δ S wt hnm,
    fun {_} hp hp_odd hprim c hc Δ =>
      modp_one_step_a1_unique_vanishing_class hp hp_odd hprim c hc Δ,
    statSyracuseDensity_chi_sq_witnesses_p5_p11_p13⟩

end

end CollatzAnalytic.PostAmenableIdentitiesAndParityRuleCore

/- APAF Bioinformatics | PostAmenableIdentitiesAndParityRuleCore.lean | Approved | 2026-12-29 -/
