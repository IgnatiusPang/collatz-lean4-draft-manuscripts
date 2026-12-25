/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SeedInvariantBackwardTreeCore
import CollatzAnalytic.KrasikovMdpLiftDualityCore
import CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore

/-!
# Real Krasikov-Lagarias Dual Feasibility -> `ReachesSeed` `X^α` Bridge (`#636` Base)

Generalises `SeedInvariantBackwardTreeCore.seed_dual_lp_lower_bound_of_all_bounded` from
integer `BitTrie` certificates to **abstract real** `KrasikovDualFeasible 3 1 k α` and
`TMinSubinvariant 3 1 k α` (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovRealDualReachBridgeBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation

/-! ## 1. Parity Between `SeedInvariantBackwardTree` and `KrasikovMdpLiftDualityCore` -/

lemma coprimeClasses_eq_coprimeModP (k : ℕ) :
    coprimeClasses k = coprimeModP 3 k := rfl

lemma mul2Mod_eq_mul2ModP (k r : ℕ) :
    mul2Mod k r = mul2ModP 3 k r := rfl

lemma oddChildMod_eq_oddChildModP {k r₀ : ℕ} (hk : 2 ≤ k) :
    oddChildMod k r₀ = oddChildModP 3 1 k r₀ := by
  have _hk := hk
  unfold oddChildMod oddChildModP inv2Mod3Pow
  have hZ : ((((3 : ℤ) * (r₀ : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) % ((3 ^ k : ℕ) : ℤ)) =
      ((((3 * r₀ + 1) * ((3 ^ k + 1) / 2)) % 3 ^ k : ℕ) : ℤ) := by
    norm_cast
  have hL : ((3 : ℤ) * (r₀ : ℤ) + (1 : ℤ)) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) % ((3 ^ k : ℕ) : ℤ) =
      (((3 * r₀ + 1) * ((3 ^ k + 1) / 2) % 3 ^ k : ℕ) : ℤ) := by exact hZ
  have : ((3 * r₀ + 1) * ((3 ^ k + 1) / 2)) % 3 ^ k =
      (((((3 : ℤ) * (r₀ : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) % ((3 ^ k : ℕ) : ℤ)).toNat) := by
    rw [hL, Int.toNat_natCast]
  exact this

lemma coprimeClasses_nonempty {k : ℕ} (hk : 1 ≤ k) : (coprimeClasses k).Nonempty := by
  refine ⟨1, ?_⟩
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, by decide⟩
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by ring
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

private lemma sum_seedReachSet_card_le_coprime3_real (S : ℕ → Prop) (k X : ℕ) (hk : 1 ≤ k) :
    (∑ r ∈ coprimeClasses k, (seedReachSet S k r X).card) ≤ seedReachCountCoprime3 S X := by
  have hdisj : (coprimeClasses k : Set ℕ).PairwiseDisjoint (fun r => seedReachSet S k r X) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro n hn₁ hn₂
    dsimp only at hn₁ hn₂
    rw [seedReachSet, Finset.mem_filter] at hn₁ hn₂
    exact hne (hn₁.2.1.symm.trans hn₂.2.1)
  have hsub : (coprimeClasses k).biUnion (fun r => seedReachSet S k r X) ⊆
      (Finset.Icc 1 X).filter (fun n => n % 3 ≠ 0 ∧ S n) := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    rcases hn with ⟨r, hr, hnr⟩
    rw [seedReachSet, Finset.mem_filter] at hnr
    rw [coprimeClasses, Finset.mem_filter] at hr
    have hmod3 : n % 3 ≠ 0 := by rw [← mod_three_of_mod_three_pow n k hk, hnr.2.1]; exact hr.2
    exact Finset.mem_filter.mpr ⟨hnr.1, hmod3, hnr.2.2⟩
  unfold seedReachCountCoprime3
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

private lemma dualCP_of_oddChildMod {k r₀ : ℕ} (hk : 2 ≤ k)
    (hr₀ : r₀ ∈ coprimeClasses (k - 1)) (lam : ℕ → ℝ) :
    dualCP 3 1 k lam (oddChildMod k r₀) = lam r₀ := by
  unfold dualCP
  rw [Finset.sum_eq_single r₀]
  · simp [oddChildMod_eq_oddChildModP hk]
  · intro u hu hne
    split_ifs with h
    · exfalso
      rw [← oddChildMod_eq_oddChildModP hk] at h
      exact hne (oddChildMod_injOn hk hu hr₀ h)
    · rfl
  · intro hnot; exact absurd hr₀ hnot

private lemma dualCP_zero_of_not_oddChild {k r : ℕ} (hk : 2 ≤ k)
    (hr : r ∈ coprimeClasses k) (hnot : isOddChildClass r ≠ true) (lam : ℕ → ℝ) :
    dualCP 3 1 k lam r = 0 := by
  refine Finset.sum_eq_zero fun u hu => ?_
  split_ifs with h
  · exfalso
    rw [← oddChildMod_eq_oddChildModP hk] at h
    have hex : ∃ r₀ ∈ coprimeClasses (k - 1), oddChildMod k r₀ = r := ⟨u, hu, h⟩
    exact hnot ((oddChildClass_iff_exists_preimage hk).mpr hex).2
  · rfl

/-! ## 2. Real Dual Feasibility -> `X^α` Backward-Tree Lower Bound -/

/-- **Real `KrasikovDualFeasible` Lower Bound (Bounded Version):**
Given any real `KrasikovDualFeasible 3 1 k α` (`k ≥ 2, α > 0`), there exists a uniform
positive constant `c_k > 0` such that for every bounded backward-closed `S` and every
coprime-to-`3` seed `x₀ ∈ [1, X]` with `S x₀`,
`(c_k / x₀ ^ α) * X ^ α ≤ seedReachCountCoprime3 S X`. -/
theorem krasikov_dual_feasible_implies_seed_reach_pow_bound_bounded
    {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : 0 < α)
    (hfeas : KrasikovDualFeasible 3 1 k α) :
    ∃ c_k : ℝ, 0 < c_k ∧
      ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBoundedBackwardClosed X S →
        1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
        (c_k / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCountCoprime3 S X : ℝ) := by
  rcases hfeas with ⟨lam, mu, δ, hδ_pos, hlam_pos, hmu_nn, hrow_all⟩
  let A : ℕ → ℝ := fun r => lam (r % 3 ^ (k - 1)) + mu r
  have hne : (coprimeClasses k).Nonempty := coprimeClasses_nonempty (by omega)
  let maxA : ℝ := (coprimeClasses k).sup' hne A
  have hA_le_max : ∀ r ∈ coprimeClasses k, A r ≤ maxA := fun r hr =>
    Finset.le_sup' A hr
  have hA_pos : ∀ r ∈ coprimeClasses k, 0 < A r := fun r hr => by
    have hrm : r % 3 ^ (k - 1) ∈ coprimeModP 3 (k - 1) :=
      mod_pred_mem_coprimeModP (by decide : Nat.Prime 3) hk hr
    exact add_pos_of_pos_of_nonneg (hlam_pos _ hrm) (hmu_nn r hr)
  have hmaxA_pos : 0 < maxA := by
    rcases hne with ⟨r₁, hr₁⟩
    exact lt_of_lt_of_le (hA_pos r₁ hr₁) (hA_le_max r₁ hr₁)
  refine ⟨δ / maxA, div_pos hδ_pos hmaxA_pos, ?_⟩
  intro S x₀ X hS hx0 hx03 hSx0 hX
  have hX1 : 1 ≤ X := hx0.trans hX
  have hrow_r : ∀ r ∈ coprimeClasses k,
      A r + δ ≤ (2 : ℝ) ^ (-α) * A (mul2Mod k r) +
        ((3 : ℝ) / 2) ^ α * dualCP 3 1 k lam r := fun r hr => by
    have h := hrow_all r hr
    dsimp only [A]
    simpa only [mul2Mod_eq_mul2ModP, Nat.cast_ofNat] using h
  have hsum_rows :
      (∑ r ∈ coprimeClasses k, A r * seedDirichletSum S k r X α) +
        δ * (∑ r ∈ coprimeClasses k, seedDirichletSum S k r X α) ≤
      (∑ r ∈ coprimeClasses k,
          A (mul2Mod k r) * ((2 : ℝ) ^ (-α) * seedDirichletSum S k r X α)) +
        (∑ r ∈ coprimeClasses k,
          dualCP 3 1 k lam r * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α)) := by
    have h1 : ∀ r ∈ coprimeClasses k,
        A r * seedDirichletSum S k r X α + δ * seedDirichletSum S k r X α ≤
          A (mul2Mod k r) * ((2 : ℝ) ^ (-α) * seedDirichletSum S k r X α) +
            dualCP 3 1 k lam r * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α) := by
      intro r hr
      have hm := mul_le_mul_of_nonneg_right (hrow_r r hr) (seedDirichletSum_nonneg S k r X α)
      linarith
    have hs := Finset.sum_le_sum h1
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hs
  have hmul2_bij : Finset.image (mul2Mod k) (coprimeClasses k) = coprimeClasses k := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨r, hr, rfl⟩
      exact mul2Mod_mem_coprimeClasses (by omega) hr
    · rw [Finset.card_image_of_injOn (mul2Mod_injOn k)]
  have heven_total :
      (∑ r ∈ coprimeClasses k,
          A (mul2Mod k r) * ((2 : ℝ) ^ (-α) * seedDirichletSum S k r X α)) ≤
        (∑ r ∈ coprimeClasses k,
          A r * (∑ n ∈ (seedReachSet S k r X).filter Even, (n : ℝ) ^ (-α))) +
        maxA * (seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α) := by
    have hterm : ∀ r ∈ coprimeClasses k,
        A (mul2Mod k r) * ((2 : ℝ) ^ (-α) * seedDirichletSum S k r X α) ≤
          A (mul2Mod k r) *
            (∑ n ∈ (seedReachSet S k (mul2Mod k r) X).filter Even, (n : ℝ) ^ (-α)) +
          maxA * (((seedReachSet S k r X).card : ℝ) * (X : ℝ) ^ (-α)) := by
      intro r hr
      have hm_r : mul2Mod k r ∈ coprimeClasses k := mul2Mod_mem_coprimeClasses (by omega) hr
      have hsub := mul_le_mul_of_nonneg_left
        (seedDirichletSum_even_tail_bound_bounded hS k r hX1 hα.le) (hA_pos _ hm_r).le
      have htail := mul_le_mul_of_nonneg_right (hA_le_max _ hm_r)
        (mul_nonneg (Nat.cast_nonneg (seedReachSet S k r X).card)
          (Real.rpow_nonneg (Nat.cast_nonneg X) (-α)))
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum1
    have hreidx : ∑ r ∈ coprimeClasses k,
          A (mul2Mod k r) *
            (∑ n ∈ (seedReachSet S k (mul2Mod k r) X).filter Even, (n : ℝ) ^ (-α)) =
        ∑ r ∈ coprimeClasses k,
          A r * (∑ n ∈ (seedReachSet S k r X).filter Even, (n : ℝ) ^ (-α)) := by
      conv_rhs => rw [← hmul2_bij]
      exact (Finset.sum_image (f := fun r : ℕ =>
        A r * ∑ n ∈ (seedReachSet S k r X).filter Even, (n : ℝ) ^ (-α))
        (fun a ha b hb hab => mul2Mod_injOn k ha hb hab)).symm
    have htail_sum : ∑ r ∈ coprimeClasses k,
          maxA * (((seedReachSet S k r X).card : ℝ) * (X : ℝ) ^ (-α)) ≤
        maxA * (seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hcards : (∑ r ∈ coprimeClasses k, ((seedReachSet S k r X).card : ℝ)) ≤
          (seedReachCountCoprime3 S X : ℝ) := by
        exact_mod_cast sum_seedReachSet_card_le_coprime3_real S k X (by omega)
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcards (Real.rpow_nonneg (Nat.cast_nonneg X) (-α)))
        hmaxA_pos.le
      linarith
    exact hsum1.trans (by rw [hreidx]; exact add_le_add le_rfl htail_sum)
  have hodd_total :
      (∑ r ∈ coprimeClasses k,
          dualCP 3 1 k lam r * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α)) ≤
        ∑ r ∈ coprimeClasses k,
          A r * (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) := by
    let oddTargets := (coprimeClasses k).filter (fun r => isOddChildClass r = true)
    have hsum_filt : ∑ r ∈ coprimeClasses k,
          dualCP 3 1 k lam r * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α) =
        ∑ r ∈ oddTargets,
          dualCP 3 1 k lam r * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α) := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot => by
        rw [Finset.mem_filter] at hnot
        rw [dualCP_zero_of_not_oddChild hk hr (fun ht => hnot ⟨hr, ht⟩) lam, zero_mul]
    have himg_targets : (coprimeClasses (k - 1)).image (oddChildMod k) = oddTargets := by
      ext r; rw [Finset.mem_image]; dsimp [oddTargets]; rw [Finset.mem_filter]
      exact (oddChildClass_iff_exists_preimage (k := k) (r := r) hk).symm
    have hreidx_odd : ∑ r ∈ oddTargets,
          dualCP 3 1 k lam r * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α) =
        ∑ r₀ ∈ coprimeClasses (k - 1),
          lam r₀ * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k (oddChildMod k r₀) X α) := by
      rw [← himg_targets, Finset.sum_image (fun a ha b hb hab => oddChildMod_injOn hk ha hb hab)]
      refine Finset.sum_congr rfl fun r₀ hr₀ => by rw [dualCP_of_oddChildMod hk hr₀ lam]
    have hfiber_sum : ∀ r₀ ∈ coprimeClasses (k - 1),
        lam r₀ * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k (oddChildMod k r₀) X α) ≤
          ∑ r ∈ coprimeLifts k r₀,
            A r * (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) := by
      intro r₀ hr₀
      have h1 := mul_le_mul_of_nonneg_left
        (seedDirichletSum_odd_bound_bounded hS hk hr₀ hα.le) (hlam_pos r₀ hr₀).le
      have h2 : lam r₀ *
            (∑ r ∈ coprimeLifts k r₀, ∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) ≤
          ∑ r ∈ coprimeLifts k r₀,
            A r * (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        rw [lifts_mem_iff] at hr
        have hle : lam r₀ ≤ A r := by dsimp only [A]; rw [hr.2]; linarith [hmu_nn r hr.1]
        exact mul_le_mul_of_nonneg_right hle
          (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      exact h1.trans h2
    have hbi_all : (coprimeClasses (k - 1)).biUnion (coprimeLifts k) = coprimeClasses k := by
      ext r; rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨r₀, _, hr⟩; exact (Finset.mem_filter.mp hr).1
      · intro hr
        refine ⟨r % 3 ^ (k - 1),
          mod_pred_mem_coprimeModP (by decide : Nat.Prime 3) hk hr,
          Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
    have hpairwise : (coprimeClasses (k - 1) : Set ℕ).PairwiseDisjoint (coprimeLifts k) := by
      intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr ?_
      intro r hr₁ hr₂; rw [coprimeLifts, Finset.mem_filter] at hr₁ hr₂
      exact hne (hr₁.2.symm.trans hr₂.2)
    calc ∑ r ∈ coprimeClasses k,
          dualCP 3 1 k lam r * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α)
        = ∑ r₀ ∈ coprimeClasses (k - 1),
            lam r₀ * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k (oddChildMod k r₀) X α) :=
          hsum_filt.trans hreidx_odd
      _ ≤ ∑ r₀ ∈ coprimeClasses (k - 1), ∑ r ∈ coprimeLifts k r₀,
            A r * (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) :=
          Finset.sum_le_sum hfiber_sum
      _ = ∑ r ∈ coprimeClasses k,
            A r * (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) := by
          rw [← Finset.sum_biUnion hpairwise, hbi_all]
  have heven_odd_merge :
      (∑ r ∈ coprimeClasses k,
          A r * (∑ n ∈ (seedReachSet S k r X).filter Even, (n : ℝ) ^ (-α))) +
        (∑ r ∈ coprimeClasses k,
          A r * (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α))) =
      ∑ r ∈ coprimeClasses k, A r * seedDirichletSum S k r X α := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by rw [← mul_add, ← seedDirichletSum_split_even_odd]
  have hcomb : δ * (∑ r ∈ coprimeClasses k, seedDirichletSum S k r X α) ≤
      maxA * (seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α) := by
    have htotal := hsum_rows.trans (add_le_add heven_total hodd_total)
    linarith [heven_odd_merge]
  have hx0_mem : x₀ % 3 ^ k ∈ coprimeClasses k := by
    rw [coprimeClasses, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    rw [mod_three_of_mod_three_pow x₀ k (by omega)]; exact hx03
  have hsum_ge_seed : (x₀ : ℝ) ^ (-α) ≤ ∑ r ∈ coprimeClasses k, seedDirichletSum S k r X α :=
    (seedDirichletSum_seed_ge hx0 hX hSx0 α).trans
      (Finset.single_le_sum (f := fun r => seedDirichletSum S k r X α)
        (fun r _ => seedDirichletSum_nonneg S k r X α) hx0_mem)
  have hlower : δ * (x₀ : ℝ) ^ (-α) ≤
      maxA * (seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α) :=
    (mul_le_mul_of_nonneg_left hsum_ge_seed hδ_pos.le).trans hcomb
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hx0pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx0
  have hmul_pos := mul_le_mul_of_nonneg_right hlower (Real.rpow_nonneg hXpos.le α)
  have hX_inv : (X : ℝ) ^ (-α) * (X : ℝ) ^ α = 1 := by
    rw [← Real.rpow_add hXpos, neg_add_cancel, Real.rpow_zero]
  have hrhs_eq : maxA * (seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α) * (X : ℝ) ^ α =
      maxA * (seedReachCountCoprime3 S X : ℝ) := by
    calc maxA * (seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α) * (X : ℝ) ^ α
        = maxA * (seedReachCountCoprime3 S X : ℝ) * ((X : ℝ) ^ (-α) * (X : ℝ) ^ α) := by ring
      _ = maxA * (seedReachCountCoprime3 S X : ℝ) := by rw [hX_inv, mul_one]
  rw [hrhs_eq] at hmul_pos
  have hlhs_eq : (δ / maxA / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α =
      (δ * (x₀ : ℝ) ^ (-α) * (X : ℝ) ^ α) / maxA := by
    rw [Real.rpow_neg hx0pos.le]
    field_simp [hmaxA_pos.ne', (Real.rpow_pos_of_pos hx0pos α).ne']
  rw [hlhs_eq]
  exact (div_le_iff₀ hmaxA_pos).mpr (by linarith)

/-- **Unbounded Real `KrasikovDualFeasible` -> `ReachesSeed` `X^α` Bound.** -/
theorem krasikov_dual_feasible_implies_seed_reach_pow_bound
    {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : 0 < α)
    (hfeas : KrasikovDualFeasible 3 1 k α) :
    ∃ c_k : ℝ, 0 < c_k ∧
      ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardCollatzClosed S →
        1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
        (c_k / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCount S X : ℝ) := by
  obtain ⟨c_k, hc_pos, hbd⟩ :=
    krasikov_dual_feasible_implies_seed_reach_pow_bound_bounded hk hα hfeas
  exact ⟨c_k, hc_pos, fun {S x₀ X} hS hx0 hx03 hSx0 hX =>
    (hbd (hS.toBounded X) hx0 hx03 hSx0 hX).trans
      (by exact_mod_cast seedReachCountCoprime3_le_seedReachCount S X)⟩

private lemma strip_twos_odd_local {n : ℕ} (hn : 1 ≤ n) :
    ∃ k u : ℕ, 1 ≤ u ∧ u % 2 = 1 ∧ n = 2 ^ k * u ∧ iterShortcut k n = u := by
  have hiter : ∀ k u : ℕ, iterShortcut k (2 ^ k * u) = u := fun k u => by
    induction k generalizing u with
    | zero => simp [iterShortcut]
    | succ k ih =>
        have hev : (2 ^ (k + 1) * u) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
        rw [show k + 1 = 1 + k by omega, iterShortcut_add]
        have hstep : iterShortcut 1 (2 ^ (1 + k) * u) = 2 ^ k * u := by
          rw [show 1 + k = k + 1 by omega]
          change shortcutStep (2 ^ (k + 1) * u) = 2 ^ k * u
          unfold shortcutStep; simp only [hev, ↓reduceIte]
          have hpow : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by rw [pow_succ', mul_assoc]
          rw [hpow, Nat.mul_div_cancel_left _ (by decide)]
        rw [hstep]
        exact ih u
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      by_cases hodd : n % 2 = 1
      · exact ⟨0, n, hn, hodd, by simp, rfl⟩
      · have hhalf : 1 ≤ n / 2 := by omega
        obtain ⟨k, u, hu1, huo, heq, hit⟩ := ih (n / 2) (by omega) hhalf
        have hn_eq : n = 2 ^ (k + 1) * u := by rw [pow_succ', mul_assoc, ← heq]; omega
        exact ⟨k + 1, u, hu1, huo, hn_eq, by rw [hn_eq]; exact hiter (k + 1) u⟩

private lemma reachesOne_step_reduction_local {n : ℕ} (hn : 1 ≤ n) (hn1 : ¬ ReachesSeed 1 n) :
    ∃ u : ℕ, 1 ≤ u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ ¬ ReachesSeed 1 u := by
  obtain ⟨k₁, m, hm1, hmo, _, hhit₁⟩ := strip_twos_odd_local hn
  have hm_no1 : ¬ ReachesSeed 1 m := fun ⟨t, ht⟩ =>
    hn1 ⟨k₁ + t, by rw [iterShortcut_add, hhit₁, ht]⟩
  by_cases hm3 : m % 3 ≠ 0
  · exact ⟨m, hm1, hmo, hm3, hm_no1⟩
  · push Not at hm3
    have hsc : shortcutStep m = (3 * m + 1) / 2 := by
      unfold shortcutStep; simp only [show m % 2 ≠ 0 by omega, ↓reduceIte]
    have hx_pos : 1 ≤ (3 * m + 1) / 2 := by omega
    obtain ⟨k₂, u, hu1, huo, hx_eq, hhit₂⟩ := strip_twos_odd_local hx_pos
    have hu3 : u % 3 ≠ 0 := by
      intro hu0
      have h3dvd : 3 ∣ (3 * m + 1) / 2 := by
        rw [hx_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hu0) _
      have h3dvd2 : 3 ∣ 2 * ((3 * m + 1) / 2) := dvd_mul_of_dvd_right h3dvd 2
      have h2eq : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
      rw [h2eq] at h3dvd2; omega
    have hu_no1 : ¬ ReachesSeed 1 u := fun ⟨t, ht⟩ =>
      hm_no1 ⟨1 + k₂ + t, by
        rw [iterShortcut_add, iterShortcut_add]
        change iterShortcut t (iterShortcut k₂ (shortcutStep m)) = 1
        rw [hsc, hhit₂, ht]⟩
    exact ⟨u, hu1, huo, hu3, hu_no1⟩

/-- **Direct `TMinSubinvariant 3 1 k α` -> `|ReachesSeed(w) ∩ [1, X]| ≥ c * X^α` Bridge.** -/
theorem tmin_subinvariant_implies_reachesSeed_pow_bound
    {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : 0 < α)
    (htmin : TMinSubinvariant 3 1 k α) :
    ∃ c_k : ℝ, 0 < c_k ∧
      (∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardCollatzClosed S →
        1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
        (c_k / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCount S X : ℝ)) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          (exceptionalNonOneCount X : ℝ) ≤ ε * (X : ℝ) ^ α) →
        ∀ n : ℕ, 1 ≤ n → ReachesSeed 1 n) := by
  have hfeas : KrasikovDualFeasible 3 1 k α :=
    (krasikov_dual_lp_iff_tmin_subinvariant (by decide : Nat.Prime 3)
      (by decide : 3 % 2 = 1) hk hα).mpr htmin
  obtain ⟨c_k, hc_pos, hbd⟩ :=
    krasikov_dual_feasible_implies_seed_reach_pow_bound hk hα hfeas
  refine ⟨c_k, hc_pos, hbd, ?_⟩
  intro ho n hn
  by_contra hn1
  rcases reachesOne_step_reduction_local hn hn1 with ⟨u, hu1, _, hu3, hu_no1⟩
  let c_u : ℝ := c_k / (u : ℝ) ^ α
  have hcu_pos : 0 < c_u := div_pos hc_pos (Real.rpow_pos_of_pos (by exact_mod_cast hu1) α)
  rcases ho (c_u / 2) (by positivity) with ⟨X₀, hX0⟩
  let X := max X₀ u
  have hX_pos : 0 < (X : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 1 ≤ X)) α
  have hlb : c_u * (X : ℝ) ^ α ≤ (seedReachCount (ReachesSeed u) X : ℝ) :=
    hbd (reachesSeed_isBackwardClosed u) hu1 hu3 (reachesSeed_self u) (le_max_right X₀ u)
  have hsub : (Finset.Icc 1 X).filter (ReachesSeed u) ⊆
      (Finset.Icc 1 X).filter (fun m => ¬ ReachesSeed 1 m) := by
    intro m hm; rw [Finset.mem_filter] at hm ⊢
    refine ⟨hm.1, fun hm1 => ?_⟩
    rcases hm.2 with ⟨t₁, ht1⟩; rcases hm1 with ⟨t₂, ht2⟩
    by_cases hle : t₁ ≤ t₂
    · exact hu_no1 ⟨t₂ - t₁, by rw [← ht1, ← iterShortcut_add, Nat.add_sub_cancel' hle, ht2]⟩
    · have h12 : ∀ t : ℕ, iterShortcut t 1 = 1 ∨ iterShortcut t 1 = 2 := fun t => by
        induction t with
        | zero => left; rfl
        | succ t ih =>
            rw [iterShortcut_succ_right]
            rcases ih with h | h <;> rw [h]
            · right; decide
            · left; decide
      have hum := h12 (t₁ - t₂)
      rw [show iterShortcut (t₁ - t₂) 1 = u by
        rw [← ht2, ← iterShortcut_add, Nat.add_sub_cancel' (by omega), ht1]] at hum
      rcases hum with h1 | h2 <;> [exact hu_no1 ⟨0, by simp [iterShortcut, h1]⟩; omega]
  have hle_ex : (seedReachCount (ReachesSeed u) X : ℝ) ≤ (exceptionalNonOneCount X : ℝ) := by
    unfold seedReachCount exceptionalNonOneCount; exact_mod_cast Finset.card_le_card hsub
  have hup : (exceptionalNonOneCount X : ℝ) ≤ (c_u / 2) * (X : ℝ) ^ α := hX0 X (le_max_left X₀ u)
  have hstrict : (c_u / 2) * (X : ℝ) ^ α < c_u * (X : ℝ) ^ α :=
    mul_lt_mul_of_pos_right (by linarith) hX_pos
  linarith

end

end CollatzAnalytic.KrasikovRealDualReachBridgeBase

/- APAF Bioinformatics | KrasikovRealDualReachBridgeBase.lean | Approved | 2026-12-24 -/
