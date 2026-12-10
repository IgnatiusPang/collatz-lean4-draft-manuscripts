import CollatzAnalytic.SwapGridExitJumpAndBulkLTECore
import CollatzAnalytic.FejerCellLowPassCore
import CollatzAnalytic.ThreeBlockSwapHypercubeCore
import CollatzAnalytic.SeedInvariantKrasikovCert
import CollatzAnalytic.CycleDistinctnessPackingCore

/-!
# Campaign 28 Principal Structural Bridges (`CollatzAnalytic.Campaign28StructuralBridges`)

Exports the `3` headline principal theorems of Campaign 28:
1. `swap_grid_exit_jump_bulk_lte_and_low_pass_fejer_cell_tv` (`Track 28A` + `Novel N16`):
   Swap-grid exit-jump cosine gain (`≤ cos(4π/15) ≤ 68/100`) at `3 ∤ srem`, `k = 1` bulk `2`-adic
   LTE exclusion (`m_C ≥ 2`), zero-Parseval low-pass Fejér `cellTV` bridge via `swapCosineAvg`,
   and `3`-block ballot-preserving swaps (`100 <-> 010 <-> 001` and `110 <-> 101 <-> 011`).
2. `seed_invariant_backward_amplification_and_zero_outlier_extinction` (`Track 28B`):
   Seed-invariant Krasikov-Lagarias backward-tree amplification (`α = 73/100` at `k = 5`,
   sharded pure-kernel `rfl` `α = 81/100` at `k = 9`) for every backward Collatz-closed set `S`
   and seed `x₀ ≥ 1` with `3 ∤ x₀`, `o(X^(81/100))` extinction corollaries for unbounded orbits
   and nontrivial cycles, and the `5x + 1` Mellin-Perron-Frobenius `< 1` foil contrast.
3. `cycle_distinctness_packing_stratified_ceiling_and_kappa_lock` (`Track 28C` + `Novel N17`):
   Non-scale-invariant `c = 1` distinct-odd coprime-to-`3` logarithmic packing ceiling (`O(m^{1/9})`),
   `x_min`-free `2^S ≤ 3^m (1 + 3m/2)^{1/9}`, `Novel N17` `2`-adic valuation-stratified exponential
   tightening, primitive `c ∣ D` law, concrete `F2` (`c = 7`, `x = {5, 11}`) violation witness,
   and Campaign 22 `κ = 9` coupled packing lock.
-/

namespace CollatzAnalytic.Campaign28StructuralBridges

open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.SwapHypercubeFourierCore
open CollatzAnalytic.SwapGridExitJumpAndBulkLTECore
open CollatzAnalytic.FejerCellLowPassCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.CycleDistinctnessPackingCore

/-- **Principal Bridge 1 (`Track 28A` + `Novel N16`):**
Combines the deterministic `3 ∤ srem` swap-grid exit-jump cosine gain (`≤ cos(4π/15) ≤ 68/100`),
`2`-adic LTE bulk `m_C ≥ 2` exclusion for `k = 1`, zero-Parseval low-pass Fejér `cellTV`
smoothing bound against `swapCosineAvg`, and exact `3`-block ballot-preserving fiber partition
with `cellTV` convex-combination transport. -/
theorem swap_grid_exit_jump_bulk_lte_and_low_pass_fejer_cell_tv :
    (∀ {L k r a : ℕ}, IsBadGridPoint L k r a → 4 ≤ L - 2 * r →
      ¬ ((3 : ℤ) ∣ srem (L - 2 * r) (gridResidue L k r a)) →
      let M' := L - 2 * (r + 1)
      let u' : ℤ := srem M' (gridResidue L k (r + 1) (a + 1))
      |Real.cos (Real.pi * (u' : ℝ) / (2 ^ M' : ℝ))| ≤ Real.cos (4 * Real.pi / 15) ∧
        |Real.cos (Real.pi * (u' : ℝ) / (2 ^ M' : ℝ))| ≤ (68 : ℝ) / 100) ∧
    (∀ {L r a : ℕ}, IsBadGridPoint L 1 r a → a ≤ 2 * r →
      zGrid L 1 r a ≠ -1 → 4 * L < 2 ^ (L - 2 * r) →
      ∀ v : ℕ, |zGrid L 1 r a| ≠ (3 : ℤ) ^ v) ∧
    (∀ {a L H R : ℕ}, 1 ≤ a → 1 ≤ H → 2 ≤ R → R ≤ 2 ^ L →
      H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L →
      0 < ∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y →
      ∀ ε : ℝ, 0 ≤ ε →
      (∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R → swapCosineAvg L ξ ≤ ε) →
      cellTV a L (ballotProbH 1 1 L) ≤
        ((3 ^ a : ℝ) / 2) *
          (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) +
        (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε) ∧
    (∀ L : ℕ, ballotWords L = (canonBallotWords3 L).biUnion (fiberFinset3 L)) ∧
    (∀ L a r : ℕ,
      let inv3 := CollatzAnalytic.BilinearCarryConvolutionEnergy.inv3ZMod L
      let Δ₁ := ((2 : ZMod (2 ^ L)) ^ (3 * r)) * inv3 ^ (a + 1)
      let Δ₂ := ((2 : ZMod (2 ^ L)) ^ (3 * r)) * inv3 ^ (a + 2)
      ((-(2 ^ (3 * r + 1) * inv3 ^ (a + 1)) - -(2 ^ (3 * r) * inv3 ^ (a + 1)) = -Δ₁ ∧
          -(2 ^ (3 * r + 2) * inv3 ^ (a + 1)) - -(2 ^ (3 * r) * inv3 ^ (a + 1)) = -3 * Δ₁) ∧
        (-(2 ^ (3 * r) * inv3 ^ (a + 1) + 2 ^ (3 * r + 2) * inv3 ^ (a + 2)) -
              -(2 ^ (3 * r) * inv3 ^ (a + 1) + 2 ^ (3 * r + 1) * inv3 ^ (a + 2)) =
            -2 * Δ₂ ∧
          -(2 ^ (3 * r + 1) * inv3 ^ (a + 1) + 2 ^ (3 * r + 2) * inv3 ^ (a + 2)) -
              -(2 ^ (3 * r) * inv3 ^ (a + 1) + 2 ^ (3 * r + 1) * inv3 ^ (a + 2)) =
            -5 * Δ₂))) ∧
    (∀ (ι : Type) (I : Finset ι) (a L : ℕ) (p : ι → ℝ)
      (μ : ι → ZMod (2 ^ L) → ℝ) (w : ZMod (2 ^ L) → ℝ),
      (∀ i ∈ I, 0 ≤ p i) → ∑ i ∈ I, p i = 1 →
      (∀ x, w x = ∑ i ∈ I, p i * μ i x) →
      cellTV a L w ≤ ∑ i ∈ I, p i * cellTV a L (μ i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L k r a hbad hM4 hndvd3
    exact abs_cos_exit_jump_le hbad hM4 hndvd3
  · intro L r a hbad ha hne hbulk
    exact bulk_interior_k1_mC_ge_two hbad ha hne hbulk
  · intro a L H R ha hH1 hR hRL hHL hpos ε hε hcos
    exact ballot_cellTV_le_swapCosineAvg ha hH1 hR hRL hHL hpos ε hε hcos
  · intro L
    exact ballotWords_eq_biUnion_canon3 L
  · intro L a r
    exact three_block_lift_shifts_mod_two_pow L a r
  · intro ι I a L p μ w hp_nn hp_sum hw_eq
    exact cellTV_convex_combo I a L p μ w hp_nn hp_sum hw_eq

/-- **Principal Bridge 2 (`Track 28B`):**
Certifies seed-invariant Krasikov-Lagarias backward-tree amplification (`α = 73/100` at `k = 5`
and sharded pure-kernel `rfl` `α = 81/100` at `k = 9`) for every backward Collatz-closed set `S`
containing any seed `x₀ ≥ 1` with `3 ∤ x₀`, derives `o(X^(81/100))` extinction corollaries for
unbounded orbits and nontrivial cycles, and contrasts with the `5x + 1` Mellin-PF `< 1` ceiling. -/
theorem seed_invariant_backward_amplification_and_zero_outlier_extinction :
    (∀ {S : ℕ → Prop}, IsBackwardCollatzClosed S →
      ∀ {x₀ X : ℕ}, 1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
        ((1 : ℝ) / ((1000000 : ℝ) * (30256 : ℝ) * (x₀ : ℝ) ^ ((73 : ℝ) / (100 : ℝ)))) *
            (X : ℝ) ^ ((73 : ℝ) / (100 : ℝ)) ≤
          (seedReachCount S X : ℝ)) ∧
    (∀ {S : ℕ → Prop}, IsBackwardCollatzClosed S →
      ∀ {x₀ X : ℕ}, 1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
        ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (x₀ : ℝ) ^ ((81 : ℝ) / (100 : ℝ)))) *
            (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ)) ≤
          (seedReachCount S X : ℝ)) ∧
    ((∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (seedReachCount UnboundedOrbit X : ℝ) < c * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ))) →
      ∀ x : ℕ, 1 ≤ x → ¬ UnboundedOrbit x) ∧
    ((∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (seedReachCount (fun n => ∀ t : ℕ, iterShortcut t n ≠ 1) X : ℝ) <
        c * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ))) →
      ∀ x S : ℕ, 1 ≤ x → 1 ≤ S → iterShortcut S x = x → ∃ t : ℕ, iterShortcut t x = 1) ∧
    ((2 : ℝ) ^ (-(73 : ℝ) / 100) + (1 / 5 : ℝ) * ((5 : ℝ) / 2) ^ ((73 : ℝ) / 100) < 1) :=
  ⟨fun {_} hS {_ _} hx0 hx03 hSx0 hX => seed_invariant_count_k5_lower_bound hS hx0 hx03 hSx0 hX,
   fun {_} hS {_ _} hx0 hx03 hSx0 hX => seed_invariant_count_k9_lower_bound hS hx0 hx03 hSx0 hX,
   unbounded_orbit_o_pow81_extinction,
   nontrivial_cycle_o_pow81_extinction,
   foil_f_div5_mellin_pf_strictly_below_one⟩

/-- **Principal Bridge 3 (`Track 28C` + `Novel N17`):**
Establishes the non-scale-invariant `c = 1` distinct-odd coprime-to-`3` logarithmic packing
ceiling (`O(m^{1/9})`), the `x_min`-free `2^S ≤ 3^m (1 + 3m/2)^{1/9}` ceiling, `Novel N17`
`2`-adic valuation-stratified tightening, primitive `c ∣ D` divisibility with concrete `F2`
`c = 7` violation witness, and the Campaign 22 `κ = 9` coupled packing lock. -/
theorem cycle_distinctness_packing_stratified_ceiling_and_kappa_lock :
    (∀ {m x_min : ℕ}, 1 ≤ m → 5 ≤ x_min →
      ∀ x : Fin m → ℕ, Function.Injective x →
      (∀ j : Fin m, x j % 2 = 1 ∧ x j % 3 ≠ 0) →
      (∀ j : Fin m, x_min ≤ x j) →
      ∑ t : Fin m, Real.log (1 + 1 / (3 * (x t : ℝ))) ≤
        (1 / 9 : ℝ) * Real.log (1 + 3 * (m : ℝ) / ((x_min : ℝ) - 3))) ∧
    (∀ {k m_k x_min : ℕ}, 1 ≤ k → 1 ≤ m_k → 1 ≤ x_min →
      ∀ y : Fin m_k → ℕ, StrictMono y →
      (∀ j : Fin m_k, y j % 3 ≠ 0) →
      (∀ j : Fin m_k, (3 * y j + 1) % 2 ^ (k + 1) = 2 ^ k) →
      (∀ j : Fin m_k, x_min ≤ y j) →
      ∑ j : Fin m_k, Real.log (1 + 1 / (3 * (y j : ℝ))) ≤
        Real.log (1 + 1 / (3 * (x_min : ℝ))) +
          (1 / (9 * (2 : ℝ) ^ k)) *
            Real.log (1 + 3 * (2 : ℝ) ^ k * ((m_k - 1 : ℕ) : ℝ) / ((x_min : ℝ) + (2 : ℝ) ^ (k - 1)))) ∧
    (∀ {x₀ c C D : ℕ}, D * x₀ = c * C → Nat.Coprime c x₀ → c ∣ D) ∧
    (let x : Fin 2 → ℕ := ![5, 11]
     let a : Fin 2 → ℕ := ![1, 3]
     (∀ t : Fin 2, 2 ^ (a t) * x ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ = 3 * x t + 7) ∧
       (7 ∣ (2 ^ (∑ t : Fin 2, a t) - 3 ^ 2)) ∧
       ((3 : ℝ) ^ 2 * (1 + 3 * (2 : ℝ) / 2) ^ ((1 : ℝ) / 9) < (2 : ℝ) ^ (∑ t : Fin 2, a t))) ∧
    ((∃ C₉ : ℝ, 0 < C₉ ∧ ∀ (S x_min : ℕ), 1 ≤ S → 1 ≤ x_min →
      iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        (x_min : ℝ) ≤ (C₉ / 3) * (S : ℝ) ^ (10 : ℝ)) ∧
    (∀ {m x_min : ℕ} (hm : 1 ≤ m), 5 ≤ x_min →
      ∀ (x a : Fin m → ℕ), Function.Injective x →
        (∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0) →
        (∀ t : Fin m, x_min ≤ x t) →
        (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩ = 3 * x t + 1) →
        (2 : ℝ) ^ (∑ t : Fin m, a t) ≤
          (3 : ℝ) ^ m * (1 + 3 * (m : ℝ) / 2) ^ ((1 : ℝ) / 9))) :=
  ⟨fun hm hxmin x hinj hodd hmin =>
     distinct_odd_coprime3_inj_log_packing hm hxmin x hinj hodd hmin,
   fun hk hm hxmin y hmono hy3 hval hmin =>
     valuation_stratified_log_packing hk hm hxmin y hmono hy3 hval hmin,
   fun hcyc hcop => primitive_affine_cycle_c_dvd_D hcyc hcop,
   foil_f2_c7_violates_c1_packing,
   shortcut_cycle_kappa9_and_packing_lock⟩

end CollatzAnalytic.Campaign28StructuralBridges

-- APAF Bioinformatics | Campaign28StructuralBridges.lean | Approved | 2026-12-10
