/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic
import CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
import CollatzAnalytic.KrasikovHaarMutualSingularityCore

/-!
# Helper Bridges 2 for `Solution.lean` (`CollatzAnalytic.SolutionBridgeHelpers2`)

Proves definitional bridge lemmas for Theorems 19 (`#649`/`#650` sub-unit collapse and
all-`α > s_*(p)` Krasikov cutoffs) and 20 (`#649`/`#650` `p = 3` Kirchhoff sandwich and complete
Haar mutual singularity criterion) so `Solution.lean` stays strictly `< 1,000` lines.
-/

namespace CollatzAnalytic.SolutionBridgeHelpers2

noncomputable section

open scoped BigOperators Classical
open Filter Topology
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovKahanePeyriereFreezingBase
open CollatzAnalytic.KrasikovHaarMutualSingularityCore

private lemma sol_klLiftIter_eq (p : ℕ) (c : ℤ) (α : ℝ) (k₀ : ℕ) (g₀ : ℕ → ℝ) (m : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℝ) g₀
      (fun j acc => klCycleSum p c (k₀ + j + 1) α acc) m =
    klLiftIter p c α k₀ g₀ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change klCycleSum p c (k₀ + m + 1) α _ = klCycleSum p c (k₀ + m + 1) α _
      rw [ih]

/-- Bridge theorem for Comparator Theorem 19. -/
theorem sol_krasikov_subunit_and_above_sStar_bridge :
    let coprimeModP' : ℕ → ℕ → Finset ℕ :=
      fun p k => (Finset.range (p ^ k)).filter (fun r => r % p ≠ 0)
    let mul2PowP' : ℕ → ℕ → ℕ → ℕ → ℕ :=
      fun p k j r => (2 ^ j * r) % p ^ k
    let oddChildModP' : ℕ → ℤ → ℕ → ℕ → ℕ :=
      fun p c k r₀ =>
        ((((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat
    let dualCP' : ℕ → ℤ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c k lam s =>
        ∑ r₀ ∈ coprimeModP' p (k - 1), if oddChildModP' p c k r₀ = s then lam r₀ else 0
    let klCycleSum' : ℕ → ℤ → ℕ → ℝ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c k α lam r =>
        let D := Nat.totient (p ^ k)
        (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
          ∑ j ∈ Finset.range D,
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
              dualCP' p c k lam (mul2PowP' p k j r)
    let kirchhoffLamP' : ℕ → ℝ → ℝ :=
      fun p α => (p : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)
    let klLiftIter' : ℕ → ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℕ → ℝ :=
      fun p c α k₀ g₀ m =>
        Nat.rec (motive := fun _ => ℕ → ℝ) g₀
          (fun j acc => klCycleSum' p c (k₀ + j + 1) α acc) m
    let normSyrDens' : ℕ → ℤ → ℝ → ℕ → ℕ → ℝ :=
      fun p c α M r => klLiftIter' p c α 1 (fun _ => 1) M r / (kirchhoffLamP' p α) ^ M
    let minSyrDens' : ℕ → ℤ → ℝ → ℕ → ℝ :=
      fun p c α M =>
        if h : (coprimeModP' p (1 + M)).Nonempty then
          (coprimeModP' p (1 + M)).inf' h (normSyrDens' p c α M)
        else 0
    let feketeFloor' : ℕ → ℝ → ℝ :=
      fun p α => ⨆ M : {M : ℕ // 1 ≤ M}, (minSyrDens' p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))
    (∀ (p : ℕ) (α q : ℝ), p.Prime → p % 2 = 1 → 0 < α → 0 < q → q ≤ 1 →
      feketeFloor' p α ≤ (kirchhoffLamP' p (α * q)) ^ (1 / q) / kirchhoffLamP' p α) ∧
    (∀ (p : ℕ), p.Prime → 5 ≤ p →
      feketeFloor' p 1 < 39 / 40 ∧ feketeFloor' p 1 ≤ 6 / (p : ℝ)) ∧
    (∀ (q : ℝ), 0 < q → q < 1 → 1 < (kirchhoffLamP' 3 q) ^ (1 / q)) ∧
    (∀ (α : ℝ), 1 < α → feketeFloor' 3 α * kirchhoffLamP' 3 α < 1) ∧
    (∀ (α : ℝ), 3 / 2 ≤ α →
      feketeFloor' 3 α * kirchhoffLamP' 3 α ≤ (kirchhoffLamP' 3 (3 / 2)) ^ ((2 / 3 : ℝ) * α)) ∧
    (∀ (p : ℕ) (α s_star : ℝ), p.Prime → 5 ≤ p → 0 < s_star → s_star < 1 →
      kirchhoffLamP' p s_star = 1 → s_star < α →
      feketeFloor' p α * kirchhoffLamP' p α < 1) := by
  intro coprimeModP' mul2PowP' oddChildModP' dualCP' klCycleSum' kirchhoffLamP' klLiftIter' normSyrDens' minSyrDens' feketeFloor'
  have hfek : ∀ p α, feketeFloor' p α = feketeKrasikovFloor p α := fun p α => by
    have hnorm : ∀ M r, normSyrDens' p 1 α M r = normalizedSyracuseDensity p 1 α M r := fun M r => by
      dsimp only [normSyrDens', klLiftIter', klCycleSum', dualCP', oddChildModP', mul2PowP', coprimeModP', kirchhoffLamP']
      unfold normalizedSyracuseDensity kirchhoffLamP
      congr 1; exact congrFun (sol_klLiftIter_eq p 1 α 1 (fun _ => 1) M) r
    have hmin : ∀ M, minSyrDens' p 1 α M = minSyracuseDensity p 1 α M := fun M => by
      have hc_eq : coprimeModP' p (1 + M) = coprimeModP p (1 + M) := rfl
      dsimp only [minSyrDens']
      unfold minSyracuseDensity
      rw [hc_eq]
      by_cases h : (coprimeModP p (1 + M)).Nonempty
      · rw [dif_pos h, dif_pos h]
        exact Finset.inf'_congr h rfl (fun r _ => hnorm M r)
      · rw [dif_neg h, dif_neg h]
    dsimp only [feketeFloor']
    unfold feketeKrasikovFloor
    congr 1; ext M; rw [hmin M.1]
  have hlam : ∀ p α, kirchhoffLamP' p α = kirchhoffLamP p α := fun _ _ => rfl
  refine ⟨fun p α q hp ho hα hq0 hq1 => ?_, fun p hp hp5 => ?_, fun q hq0 hq1 => ?_,
          fun α hα => ?_, fun α hα => ?_, fun p α s_star hp hp5 hs0 hs1 hr hα => ?_⟩
  · rw [hfek, hlam, hlam]; exact feketeKrasikovFloor_le_subunit_rpow_lam hp ho hα hq0 hq1
  · rw [hfek]; exact feketeKrasikovFloor_one_bounds_of_five_le hp hp5
  · rw [hlam]; exact CollatzAnalytic.KrasikovSubUnitCollapseBase.kirchhoffLamP_three_subunit_rpow_gt_one hq0 hq1
  · rw [hfek, hlam]; exact feketeKrasikovFloor_mul_lam_lt_one_of_gt_one_p3 hα
  · rw [hfek, hlam, hlam]; exact feketeKrasikovFloor_p3_freezing_ge_three_halves hα
  · rw [hfek, hlam]; exact feketeKrasikovFloor_mul_lam_lt_one_of_gt_sStar hp hp5 hs0 hs1 (by rwa [← hlam]) hα

/-- Bridge theorem for Comparator Theorem 20. -/
theorem sol_p3_kirchhoff_sandwich_and_mutual_singularity_bridge :
    let coprimeModP' : ℕ → ℕ → Finset ℕ :=
      fun p k => (Finset.range (p ^ k)).filter (fun r => r % p ≠ 0)
    let mul2PowP' : ℕ → ℕ → ℕ → ℕ → ℕ :=
      fun p k j r => (2 ^ j * r) % p ^ k
    let oddChildModP' : ℕ → ℤ → ℕ → ℕ → ℕ :=
      fun p c k r₀ =>
        ((((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat
    let dualCP' : ℕ → ℤ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c k lam s =>
        ∑ r₀ ∈ coprimeModP' p (k - 1), if oddChildModP' p c k r₀ = s then lam r₀ else 0
    let klCycleSum' : ℕ → ℤ → ℕ → ℝ → (ℕ → ℝ) → ℕ → ℝ :=
      fun p c k α lam r =>
        let D := Nat.totient (p ^ k)
        (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
          ∑ j ∈ Finset.range D,
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
              dualCP' p c k lam (mul2PowP' p k j r)
    let klMatrixCoeff' : ℕ → ℤ → ℕ → ℝ → ℕ → ℕ → ℝ :=
      fun p c k α r u =>
        let D := Nat.totient (p ^ k)
        (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
          ∑ j ∈ Finset.range D,
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
              (if oddChildModP' p c k u = mul2PowP' p k j r then 1 else 0)
    let normSyrDens1' : ℤ → ℕ → ℕ → ℝ :=
      fun c M r =>
        Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 1)
          (fun j acc => klCycleSum' 3 c (1 + j + 1) 1 acc) M r /
        (((3 : ℝ) ^ ((1 : ℝ) - 1) / ((2 : ℝ) ^ (1 : ℝ) - 1)) ^ M)
    let finsetTV' : ℕ → ℕ → (ℕ → ℝ) → ℝ :=
      fun p k ν => (1 / 2 : ℝ) * ∑ r ∈ coprimeModP' p k, |ν r - 1 / ((coprimeModP' p k).card : ℝ)|
    let intMod3' : ℕ → ℤ → ℕ := fun r n => (n % ((3 : ℤ) ^ r)).toNat
    let kirchhoffOp' : ℤ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun c r f y =>
        let Q : ℤ := (3 : ℤ) ^ r
        let P : ℕ := 2 * 3 ^ r
        let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
        (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
          ∑ a ∈ Finset.Icc 1 P,
            let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
            if num % 3 = 0 ∧ (intMod3' r (num / 3)) % 3 ≠ 0 then
              ((3 : ℝ) * (2 : ℝ) ^ (P - a) / ((2 : ℝ) ^ P - 1)) * f (intMod3' r (num / 3))
            else 0
    let kirchhoffW3' : ℤ → ℕ → ℕ → ℝ := fun c r => (kirchhoffOp' c r)^[r] (fun _ => 1)
    let isProj3 : (ℕ → ℕ → ℝ) → Prop := fun σ =>
      (∀ k : ℕ, 1 ≤ k → ∀ r ∈ coprimeModP' 3 k, 0 ≤ σ k r) ∧
      (∀ k : ℕ, 1 ≤ k → ∑ r ∈ coprimeModP' 3 k, σ k r = 1) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP' 3 k,
        ∑ r ∈ (coprimeModP' 3 (k + 1)).filter (fun r => r % 3 ^ k = u), σ (k + 1) r = σ k u)
    let is1Step3 : ℤ → (ℕ → ℕ → ℝ) → ℝ → Prop := fun c σ μ =>
      ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP' 3 k,
        ∑ r ∈ coprimeModP' 3 (k + 1), σ (k + 1) r * klMatrixCoeff' 3 c (k + 1) 1 r u = μ * σ k u
    (∀ (c : ℤ), ¬ ((3 : ℤ) ∣ c) → ∀ (M : ℕ), ∀ y ∈ coprimeModP' 3 (1 + M),
      (3 / 4 : ℝ) * kirchhoffW3' c (1 + M) y ≤ normSyrDens1' c M y ∧
      normSyrDens1' c M y ≤ (3 / 2 : ℝ) * kirchhoffW3' c (1 + M) y) ∧
    (∀ (c : ℤ), ¬ ((3 : ℤ) ∣ c) → ∀ (σ : ℕ → ℕ → ℝ) (μ : ℝ),
      0 < μ → μ < 1 → isProj3 σ → is1Step3 c σ μ →
      Filter.Tendsto (fun M : ℕ => finsetTV' 3 (1 + M) (σ (1 + M))) Filter.atTop (nhds 1)) ∧
    (∀ (c : ℤ), ¬ ((3 : ℤ) ∣ c) → ∀ (σ : ℕ → ℕ → ℝ) (μ : ℝ),
      0 < μ → μ ≤ 1 → isProj3 σ → is1Step3 c σ μ →
      (∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, finsetTV' 3 (1 + M) (σ (1 + M)) ≤ 1 - δ) → μ = 1) := by
  intro coprimeModP' mul2PowP' oddChildModP' dualCP' klCycleSum' klMatrixCoeff' normSyrDens1' finsetTV' intMod3' kirchhoffOp' kirchhoffW3' isProj3 is1Step3
  have hw_eq : ∀ c r y, kirchhoffW3' c r y = kirchhoffWeight c r y := fun c r y => by
    change (kirchhoffOp c r)^[r] (fun _ => 1) y = (kirchhoffOp c r)^[r] (fun _ => 1) y; rfl
  have hnd_eq : ∀ c M y, normSyrDens1' c M y = normalizedSyracuseDensity 3 c 1 M y := fun c M y => by
    dsimp only [normSyrDens1', klCycleSum', dualCP', oddChildModP', mul2PowP', coprimeModP']
    unfold normalizedSyracuseDensity kirchhoffLamP
    congr 1; exact congrFun (sol_klLiftIter_eq 3 c 1 1 (fun _ => 1) M) y
  refine ⟨fun c hc M y hy => ?_, fun c hc σ μ hμ0 hμ1 hproj hstep => ?_,
          fun c hc σ μ hμ0 hμle hproj hstep hbd => ?_⟩
  · rw [hw_eq, hnd_eq]
    exact p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight hc M y hy
  · exact p3_exact_eigenmeasure_tv_tendsto_one_of_lt_one hc hμ0 hμ1
      ⟨hproj.1, hproj.2.1, hproj.2.2⟩ hstep
  · exact p3_non_singular_eigenmeasure_iff_mu_eq_one hc hμ0 hμle
      ⟨hproj.1, hproj.2.1, hproj.2.2⟩ hstep hbd

end

end CollatzAnalytic.SolutionBridgeHelpers2

/- APAF Bioinformatics | SolutionBridgeHelpers2.lean | Approved | 2026-12-24 -/
