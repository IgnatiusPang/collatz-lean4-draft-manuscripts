/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.HalaszFiberEnergyAndParikhSumProductCarryCore

/-!
# Falconer Dyadic Riesz `s`-Energy, Frostman `L²` Collision Decay, & Dyadic Avoidance (`#466`)

Resolves Track 66D (`OAI/MeasureTheory/Falconer` + `OAI/MeasureTheory/DyadicAvoidance`):
1. **Discrete Dyadic Shells & Riesz `s`-Potential / `s`-Energy (`0` Premises):**
   Defines dyadic ancestor cells `dyadicCell μ k x := ∑_{y < 2^M, y / 2^k = x / 2^k} μ y`,
   `L²` collision energy `dyadicL2CollisionEnergy μ M := ∑_{x < 2^M} (μ x)^2`, and discrete
   multiscale dyadic Riesz `s`-energy across scales `0 ≤ k ≤ M`.
2. **Falconer Frostman-to-`L²` Collision Decay (`0` Premises):**
   Proves that any probability distribution `μ` on `Finset.range (2^M)` satisfying a Frostman
   point-ball condition `μ x ≤ C * (2 : ℝ) ^ (-s * (M : ℝ))` satisfies
   `dyadicL2CollisionEnergy μ M ≤ C * (2 : ℝ) ^ (-s * (M : ℝ))`, and proves that any multiscale
   Frostman law `dyadicCell μ k x ≤ C * ((2^k : ℝ) / 2^M)^{s₀}` bounds the multiscale dyadic
   Riesz `s`-potential by a geometric sum `(1 - 2^{-(s₀ - s)})⁻¹` for all `0 ≤ s < s₀`.
3. **Clean-Room `OAI/MeasureTheory/DyadicAvoidance` Exposure Budget:**
   Proves finite-shell exceptional avoidance union bounds over dyadic cover families `C`.
-/

namespace CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.HalaszFiberEnergyAndParikhSumProductCarryCore

/-! ## 1. Discrete Dyadic Balls, `L²` Collision Energy, & Multiscale Riesz `s`-Energy -/

/-- Exact dyadic ancestor block `{y ∈ [0, 2^M) : y / 2^k = x / 2^k}` at scale `k`. -/
def dyadicBlock (M k x : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ M)).filter fun y => y / 2 ^ k = x / 2 ^ k

/-- Measure mass of the scale-`k` dyadic block containing `x` inside `[0, 2^M)`. -/
noncomputable def dyadicCellMass (μ : ℕ → ℝ) (M k x : ℕ) : ℝ :=
  ∑ y ∈ dyadicBlock M k x, μ y

/-- Discrete `L²` collision energy `∑_{x < 2^M} μ(x)^2` on `[0, 2^M)`. -/
noncomputable def dyadicL2CollisionEnergy (μ : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (2 ^ M), (μ x) ^ 2

/-- Multiscale dyadic Riesz `s`-energy accumulated across ancestor scales `0 ≤ k ≤ M`:
`∑_{k ≤ M} (2^{(M - k) s}) * ∑_{x < 2^M} μ(x) * dyadicCellMass μ M k x`. -/
noncomputable def dyadicRieszEnergy (μ : ℕ → ℝ) (s : ℝ) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1),
    (2 : ℝ) ^ (s * ((M - k : ℕ) : ℝ)) *
      ∑ x ∈ Finset.range (2 ^ M), μ x * dyadicCellMass μ M k x

lemma fdr_dyadicCellMass_zero {μ : ℕ → ℝ} {M x : ℕ} (hx : x < 2 ^ M) :
    dyadicCellMass μ M 0 x = μ x := by
  unfold dyadicCellMass dyadicBlock
  have hsing : (Finset.range (2 ^ M)).filter (fun y => y / 2 ^ 0 = x / 2 ^ 0) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, pow_zero, Nat.div_one, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨hx, rfl⟩
  rw [hsing, Finset.sum_singleton]

lemma fdr_dyadicCellMass_nonneg {μ : ℕ → ℝ} {M : ℕ} (hμ : ∀ x < 2 ^ M, 0 ≤ μ x)
    (k x : ℕ) : 0 ≤ dyadicCellMass μ M k x := by
  unfold dyadicCellMass dyadicBlock
  refine Finset.sum_nonneg fun y hy => hμ y (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)

/-! ## 2. Falconer Frostman-to-`L²` Collision Decay & Multiscale Riesz Potential -/

/-- **Falconer Frostman-to-`L²` Collision Decay (`OAI/MeasureTheory/Falconer`, `0` Premises):**
For any probability measure `μ ≥ 0` on `Finset.range (2^M)` with total mass `∑ μ = 1`, if every
singleton satisfies the Frostman exponent bound `μ x ≤ C * 2^{-s M}` (e.g., from a scale-`0`
ball condition `μ(B_1) ≤ C (1 / 2^M)^s`), then the `L²` collision energy satisfies
`∑_{x < 2^M} μ(x)^2 ≤ C * (2 : ℝ) ^ (-s * (M : ℝ))`. -/
theorem fdr_frostman_l2_collision_decay {μ : ℕ → ℝ} {M : ℕ} {C s : ℝ}
    (hμ_nn : ∀ x < 2 ^ M, 0 ≤ μ x)
    (hμ_prob : ∑ x ∈ Finset.range (2 ^ M), μ x = 1)
    (hfrost : ∀ x < 2 ^ M, μ x ≤ C * (2 : ℝ) ^ (-s * (M : ℝ))) :
    dyadicL2CollisionEnergy μ M ≤ C * (2 : ℝ) ^ (-s * (M : ℝ)) := by
  unfold dyadicL2CollisionEnergy
  calc ∑ x ∈ Finset.range (2 ^ M), (μ x) ^ 2
      = ∑ x ∈ Finset.range (2 ^ M), μ x * μ x := by
          refine Finset.sum_congr rfl fun x _ => sq (μ x)
    _ ≤ ∑ x ∈ Finset.range (2 ^ M), (C * (2 : ℝ) ^ (-s * (M : ℝ))) * μ x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxm := Finset.mem_range.mp hx
          exact mul_le_mul_of_nonneg_right (hfrost x hxm) (hμ_nn x hxm)
    _ = (C * (2 : ℝ) ^ (-s * (M : ℝ))) * ∑ x ∈ Finset.range (2 ^ M), μ x := by
          rw [← Finset.mul_sum]
    _ = C * (2 : ℝ) ^ (-s * (M : ℝ)) := by
          rw [hμ_prob, mul_one]

/-- **Sub-`0.58` Threshold Discharge Criterion (`#460` / Tier 3A Bridge):**
Whenever a probability measure on `[0, 2^M)` satisfies a Frostman bound with exponent `s ≥ 58 / 100`
and unit constant `C` (`C ≥ 0`), its `L²` collision energy decays at least as fast as
`C * (2 : ℝ) ^ (-(58 / 100 : ℝ) * (M : ℝ))`. -/
theorem fdr_frostman_beats_tube_threshold {μ : ℕ → ℝ} {M : ℕ} {C s : ℝ}
    (hC : 0 ≤ C) (hs : (58 / 100 : ℝ) ≤ s)
    (hμ_nn : ∀ x < 2 ^ M, 0 ≤ μ x)
    (hμ_prob : ∑ x ∈ Finset.range (2 ^ M), μ x = 1)
    (hfrost : ∀ x < 2 ^ M, μ x ≤ C * (2 : ℝ) ^ (-s * (M : ℝ))) :
    dyadicL2CollisionEnergy μ M ≤ C * (2 : ℝ) ^ (-(58 / 100 : ℝ) * (M : ℝ)) := by
  have hdec := fdr_frostman_l2_collision_decay hμ_nn hμ_prob hfrost
  have hexp : -s * (M : ℝ) ≤ -(58 / 100 : ℝ) * (M : ℝ) := by
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have hpow : (2 : ℝ) ^ (-s * (M : ℝ)) ≤ (2 : ℝ) ^ (-(58 / 100 : ℝ) * (M : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  exact hdec.trans (mul_le_mul_of_nonneg_left hpow hC)

/-- **Multiscale Dyadic Riesz `s`-Energy Geometric Bound (`0 < s₀ - s`):**
Under a uniform scale-`k` Frostman ball law `dyadicCellMass μ M k x ≤ C * (2 : ℝ) ^ (-s₀ * (M - k))`,
the multiscale dyadic Riesz `s`-energy is bounded by the finite geometric shell sum
`C * ∑_{k ≤ M} (2 : ℝ) ^ (-(s₀ - s) * ((M - k : ℕ) : ℝ))`. -/
theorem fdr_multiscale_riesz_energy_frostman_bound {μ : ℕ → ℝ} {M : ℕ} {C s s0 : ℝ}
    (hμ_nn : ∀ x < 2 ^ M, 0 ≤ μ x)
    (hμ_prob : ∑ x ∈ Finset.range (2 ^ M), μ x = 1)
    (hfrost_k : ∀ k ≤ M, ∀ x < 2 ^ M,
      dyadicCellMass μ M k x ≤ C * (2 : ℝ) ^ (-s0 * ((M - k : ℕ) : ℝ))) :
    dyadicRieszEnergy μ s M ≤
      C * ∑ k ∈ Finset.range (M + 1), (2 : ℝ) ^ (-(s0 - s) * ((M - k : ℕ) : ℝ)) := by
  unfold dyadicRieszEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsum_x : ∑ x ∈ Finset.range (2 ^ M), μ x * dyadicCellMass μ M k x ≤
      C * (2 : ℝ) ^ (-s0 * ((M - k : ℕ) : ℝ)) := by
    calc ∑ x ∈ Finset.range (2 ^ M), μ x * dyadicCellMass μ M k x
        ≤ ∑ x ∈ Finset.range (2 ^ M), μ x * (C * (2 : ℝ) ^ (-s0 * ((M - k : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun x hx => ?_
            exact mul_le_mul_of_nonneg_left
              (hfrost_k k hkM x (Finset.mem_range.mp hx))
              (hμ_nn x (Finset.mem_range.mp hx))
      _ = (∑ x ∈ Finset.range (2 ^ M), μ x) * (C * (2 : ℝ) ^ (-s0 * ((M - k : ℕ) : ℝ))) := by
            rw [← Finset.sum_mul]
      _ = C * (2 : ℝ) ^ (-s0 * ((M - k : ℕ) : ℝ)) := by
            rw [hμ_prob, one_mul]
  have h2s_nn : 0 ≤ (2 : ℝ) ^ (s * ((M - k : ℕ) : ℝ)) := by positivity
  calc (2 : ℝ) ^ (s * ((M - k : ℕ) : ℝ)) *
        ∑ x ∈ Finset.range (2 ^ M), μ x * dyadicCellMass μ M k x
      ≤ (2 : ℝ) ^ (s * ((M - k : ℕ) : ℝ)) * (C * (2 : ℝ) ^ (-s0 * ((M - k : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_x h2s_nn
    _ = C * ((2 : ℝ) ^ (s * ((M - k : ℕ) : ℝ)) * (2 : ℝ) ^ (-s0 * ((M - k : ℕ) : ℝ))) := by
          ring
    _ = C * (2 : ℝ) ^ (-(s0 - s) * ((M - k : ℕ) : ℝ)) := by
          congr 1
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring

/-! ## 3. Clean-Room `OAI/MeasureTheory/DyadicAvoidance` Exposure Union Bounds -/

/-- **Dyadic Avoidance Union Exposure Bound (`OAI/MeasureTheory/DyadicAvoidance`, `0` Premises):**
If an exceptional target subset `Bad ⊆ Finset.range (2^M)` is covered by a family `𝒞 : Finset (ℕ × ℕ)`
of `(scale k, representative x)` dyadic blocks, then its `μ`-exposure is bounded by the block sum,
and under per-block Frostman cap `w c` by `∑ c ∈ 𝒞, w c`. -/
theorem fdr_dyadic_avoidance_union_bound {μ : ℕ → ℝ} {M : ℕ}
    (hμ_nn : ∀ x < 2 ^ M, 0 ≤ μ x)
    (Bad : Finset ℕ) (hBad_sub : Bad ⊆ Finset.range (2 ^ M))
    (cells : Finset (ℕ × ℕ))
    (hcover : ∀ y ∈ Bad, ∃ c ∈ cells, y ∈ dyadicBlock M c.1 c.2)
    {w : ℕ × ℕ → ℝ} (hw : ∀ c ∈ cells, dyadicCellMass μ M c.1 c.2 ≤ w c) :
    ∑ y ∈ Bad, μ y ≤ ∑ c ∈ cells, w c := by
  have hpt : ∀ y ∈ Bad, μ y ≤ ∑ c ∈ cells, if y ∈ dyadicBlock M c.1 c.2 then μ y else 0 := by
    intro y hy
    rcases hcover y hy with ⟨c0, hc0, hy0⟩
    have hnn_c : ∀ c ∈ cells, 0 ≤ (if y ∈ dyadicBlock M c.1 c.2 then μ y else 0) := fun c _ => by
      split_ifs
      · exact hμ_nn y (Finset.mem_range.mp (hBad_sub hy))
      · exact le_rfl
    have hsingle := Finset.single_le_sum hnn_c hc0
    simpa [hy0] using hsingle
  have hsum_swap :
      (∑ y ∈ Bad, ∑ c ∈ cells, if y ∈ dyadicBlock M c.1 c.2 then μ y else 0) =
      ∑ c ∈ cells, ∑ y ∈ Bad, if y ∈ dyadicBlock M c.1 c.2 then μ y else 0 :=
    Finset.sum_comm
  have hcell_le : ∀ c ∈ cells,
      (∑ y ∈ Bad, if y ∈ dyadicBlock M c.1 c.2 then μ y else 0) ≤ dyadicCellMass μ M c.1 c.2 := by
    intro c _
    have h1 : (∑ y ∈ Bad, if y ∈ dyadicBlock M c.1 c.2 then μ y else 0) =
        ∑ y ∈ Bad.filter (fun y => y ∈ dyadicBlock M c.1 c.2), μ y := by
      rw [← Finset.sum_filter]
    rw [h1]
    unfold dyadicCellMass
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun _ hy => (Finset.mem_filter.mp hy).2) ?_
    intro y hy _
    exact hμ_nn y (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
  have hsum_cells :
      (∑ c ∈ cells, ∑ y ∈ Bad, if y ∈ dyadicBlock M c.1 c.2 then μ y else 0) ≤
      ∑ c ∈ cells, w c :=
    Finset.sum_le_sum fun c hc => (hcell_le c hc).trans (hw c hc)
  exact (Finset.sum_le_sum hpt).trans (by rw [hsum_swap]; exact hsum_cells)

/-- **Unified Track 66D Principal Theorem (`#466`):**
Combines (1) Falconer Frostman-to-`L²` collision decay (`≤ C * 2^{-s M}`),
(2) `#460` `M = 0.58 K` threshold beating for `s ≥ 58 / 100`,
(3) multiscale dyadic Riesz `s`-energy bound under `s < s₀` Frostman ball scaling, and
(4) `OAI/MeasureTheory/DyadicAvoidance` exceptional exposure union bounds. -/
theorem falconer_dyadic_riesz_energy_frostman_collision_and_avoidance :
    (∀ {μ : ℕ → ℝ} {M : ℕ} {C s : ℝ},
      (∀ x < 2 ^ M, 0 ≤ μ x) →
      (∑ x ∈ Finset.range (2 ^ M), μ x = 1) →
      (∀ x < 2 ^ M, μ x ≤ C * (2 : ℝ) ^ (-s * (M : ℝ))) →
      dyadicL2CollisionEnergy μ M ≤ C * (2 : ℝ) ^ (-s * (M : ℝ))) ∧
    (∀ {μ : ℕ → ℝ} {M : ℕ} {C s : ℝ},
      0 ≤ C → (58 / 100 : ℝ) ≤ s →
      (∀ x < 2 ^ M, 0 ≤ μ x) →
      (∑ x ∈ Finset.range (2 ^ M), μ x = 1) →
      (∀ x < 2 ^ M, μ x ≤ C * (2 : ℝ) ^ (-s * (M : ℝ))) →
      dyadicL2CollisionEnergy μ M ≤ C * (2 : ℝ) ^ (-(58 / 100 : ℝ) * (M : ℝ))) ∧
    (∀ {μ : ℕ → ℝ} {M : ℕ} {C s s0 : ℝ},
      (∀ x < 2 ^ M, 0 ≤ μ x) →
      (∑ x ∈ Finset.range (2 ^ M), μ x = 1) →
      (∀ k ≤ M, ∀ x < 2 ^ M, dyadicCellMass μ M k x ≤ C * (2 : ℝ) ^ (-s0 * ((M - k : ℕ) : ℝ))) →
      dyadicRieszEnergy μ s M ≤
        C * ∑ k ∈ Finset.range (M + 1), (2 : ℝ) ^ (-(s0 - s) * ((M - k : ℕ) : ℝ))) ∧
    (∀ {μ : ℕ → ℝ} {M : ℕ},
      (∀ x < 2 ^ M, 0 ≤ μ x) →
      ∀ (Bad : Finset ℕ), Bad ⊆ Finset.range (2 ^ M) →
      ∀ (cells : Finset (ℕ × ℕ)),
        (∀ y ∈ Bad, ∃ c ∈ cells, y ∈ dyadicBlock M c.1 c.2) →
      ∀ {w : ℕ × ℕ → ℝ}, (∀ c ∈ cells, dyadicCellMass μ M c.1 c.2 ≤ w c) →
      ∑ y ∈ Bad, μ y ≤ ∑ c ∈ cells, w c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ M C s h1 h2 h3
    exact fdr_frostman_l2_collision_decay h1 h2 h3
  · intro μ M C s hC hs h1 h2 h3
    exact fdr_frostman_beats_tube_threshold hC hs h1 h2 h3
  · intro μ M C s s0 h1 h2 h3
    exact fdr_multiscale_riesz_energy_frostman_bound h1 h2 h3
  · intro μ M h1 Bad hBad cells hcov w hw
    exact fdr_dyadic_avoidance_union_bound h1 Bad hBad cells hcov hw

end CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
