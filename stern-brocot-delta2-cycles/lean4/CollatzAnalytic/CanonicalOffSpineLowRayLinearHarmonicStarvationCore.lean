/-
Canonical mod 9 Off-Spine Low-Ray Selector, Linear-Harmonic Unnormalised
Tower Starvation, Positive-Proportion Convergence Trigger, and Kakutani-Well
Concentration (#446)
-/

import CollatzAnalytic.UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore
import CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
import CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore

namespace CollatzAnalytic.CanonicalOffSpineLowRayLinearHarmonicStarvationCore

open CollatzAnalytic
open CollatzAnalytic.UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore
open CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore

/-- Explicit `mod 9` pair of distinct `3`-coprime preimage exponents in `[1, 6]`
for any `r` coprime to `3`. -/
def lowValidExpPair (r : ℕ) : ℕ × ℕ :=
  if r % 9 = 1 then (2, 4)
  else if r % 9 = 2 then (1, 3)
  else if r % 9 = 4 then (2, 6)
  else if r % 9 = 5 then (3, 5)
  else if r % 9 = 7 then (4, 6)
  else (1, 5)

/-- Canonical off-spine exponent `a_off(t) ≤ 6` along a non-periodic Syracuse orbit `u`:
picks the first component of `lowValidExpPair (u t)` unless it collides with the
incoming spine exponent `syrExp u hu (t - 1)`, in which case it picks the second. -/
noncomputable def canonicalOffSpineExp (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) : ℕ :=
  let p := lowValidExpPair (u t)
  if p.1 = syrExp u hu (t - 1) then p.2 else p.1

/-- Canonical off-spine backward preimage child `w_t^* = (2^{a_off(t)} u(t) - 1) / 3`. -/
noncomputable def canonicalOffSpineChild (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) : ℕ :=
  syrPreimageChild (u t) (canonicalOffSpineExp u hu t)

/-- Unnormalised Cesàro tower eigenvector mean `M_D(r) = (1 / D) ∑_{k=1}^D v^{(k)}(r)`. -/
noncomputable def unnormTowerCesaroMean (r D : ℕ) : ℝ :=
  (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc 1 D, towerEigVec k r

private lemma unnormTowerCesaroMean_nonneg (r D : ℕ) : 0 ≤ unnormTowerCesaroMean r D := by
  unfold unnormTowerCesaroMean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => towerEigVec_nonneg_all k r))

private lemma lowValidExpPair_valid {r : ℕ} (hr3 : r % 3 ≠ 0) :
    let p := lowValidExpPair r
    1 ≤ p.1 ∧ p.1 ≤ 6 ∧ 1 ≤ p.2 ∧ p.2 ≤ 6 ∧ p.1 ≠ p.2 ∧
      isValidSyrPreimageExp r p.1 ∧ isValidSyrPreimageExp r p.2 := by
  have hmod9 : r % 9 = 1 ∨ r % 9 = 2 ∨ r % 9 = 4 ∨ r % 9 = 5 ∨ r % 9 = 7 ∨ r % 9 = 8 := by
    omega
  have hcheck : ∀ a : ℕ, 1 ≤ a → a ≤ 6 → 2 ^ a * r % 9 = 4 ∨ 2 ^ a * r % 9 = 7 →
      isValidSyrPreimageExp r a := by
    intro a ha1 ha6 h47
    refine ⟨ha1, ?_, ?_⟩
    · rcases h47 with h4 | h7 <;> omega
    · rcases h47 with h4 | h7 <;> omega
  rcases hmod9 with h | h | h | h | h | h <;> simp only [lowValidExpPair, h, ↓reduceIte]
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · apply hcheck 2 (by decide) (by decide)
      have hm : 2 ^ 2 * r % 9 = (4 * (r % 9)) % 9 := by norm_num [Nat.mul_mod]
      rw [h] at hm; exact Or.inl hm
    · apply hcheck 4 (by decide) (by decide)
      have hm : 2 ^ 4 * r % 9 = (16 * (r % 9)) % 9 := by norm_num [Nat.mul_mod]
      rw [h] at hm; exact Or.inr hm
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · apply hcheck 1 (by decide) (by decide)
      have hm : 2 ^ 1 * r % 9 = (2 * (r % 9)) % 9 := by norm_num [Nat.mul_mod]
      rw [h] at hm; exact Or.inl hm
    · apply hcheck 3 (by decide) (by decide)
      have hm : 2 ^ 3 * r % 9 = (8 * (r % 9)) % 9 := by norm_num [Nat.mul_mod]
      rw [h] at hm; exact Or.inr hm
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · apply hcheck 2 (by decide) (by decide)
      have hm : 2 ^ 2 * r % 9 = (4 * (r % 9)) % 9 := by norm_num [Nat.mul_mod]
      rw [h] at hm; exact Or.inr hm
    · apply hcheck 6 (by decide) (by decide)
      have hm : 2 ^ 6 * r % 9 = (64 * (r % 9)) % 9 := by norm_num [Nat.mul_mod]
      rw [h] at hm; exact Or.inl hm
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · apply hcheck 3 (by decide) (by decide)
      have hm : 2 ^ 3 * r % 9 = (8 * (r % 9)) % 9 := by norm_num [Nat.mul_mod]
      rw [h] at hm; exact Or.inl hm
    · apply hcheck 5 (by decide) (by decide)
      have hm : 2 ^ 5 * r % 9 = (32 * (r % 9)) % 9 := by norm_num [Nat.mul_mod]
      rw [h] at hm; exact Or.inr hm
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · apply hcheck 4 (by decide) (by decide)
      have hm : 2 ^ 4 * r % 9 = (16 * (r % 9)) % 9 := by norm_num [Nat.mul_mod]
      rw [h] at hm; exact Or.inl hm
    · apply hcheck 6 (by decide) (by decide)
      have hm : 2 ^ 6 * r % 9 = (64 * (r % 9)) % 9 := by norm_num [Nat.mul_mod]
      rw [h] at hm; exact Or.inr hm
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · apply hcheck 1 (by decide) (by decide)
      have hm : 2 ^ 1 * r % 9 = (2 * (r % 9)) % 9 := by norm_num [Nat.mul_mod]
      rw [h] at hm; exact Or.inr hm
    · apply hcheck 5 (by decide) (by decide)
      have hm : 2 ^ 5 * r % 9 = (32 * (r % 9)) % 9 := by norm_num [Nat.mul_mod]
      rw [h] at hm; exact Or.inl hm

/-- Canonical off-spine low ray specification: for every `1 ≤ t`, `1 ≤ a_off(t) ≤ 6`,
`isValidSideRay u hu t a_off(t)` holds, `3 * w_t^* + 1 = 2^{a_off(t)} u(t)`, and
`w_t^* < 22 * u(t)`. -/
theorem canonicalOffSpineExp_spec {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t : ℕ} (ht : 1 ≤ t) :
    1 ≤ canonicalOffSpineExp u hu t ∧
      canonicalOffSpineExp u hu t ≤ 6 ∧
      isValidSideRay u hu t (canonicalOffSpineExp u hu t) ∧
      3 * canonicalOffSpineChild u hu t + 1 = 2 ^ canonicalOffSpineExp u hu t * u t ∧
      canonicalOffSpineChild u hu t < 22 * u t := by
  have hu3 : u t % 3 ≠ 0 := ssb_orbit_coprime_three hu ht
  have hu1 : 1 ≤ u t := (hu.1 t).1
  obtain ⟨h1, h2, h3, h4, hne, hv1, hv2⟩ := lowValidExpPair_valid hu3
  dsimp only [canonicalOffSpineExp, canonicalOffSpineChild, syrPreimageChild, isValidSideRay]
  by_cases heq : (lowValidExpPair (u t)).1 = syrExp u hu (t - 1)
  · simp only [heq, ↓reduceIte]
    have hpow : 2 ^ (lowValidExpPair (u t)).2 ≤ 64 := by
      calc 2 ^ (lowValidExpPair (u t)).2 ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h4
        _ = 64 := by norm_num
    have hmod3 : 2 ^ (lowValidExpPair (u t)).2 * u t % 3 = 1 := hv2.2.1
    have hmul : 2 ^ (lowValidExpPair (u t)).2 * u t ≤ 64 * u t :=
      Nat.mul_le_mul_right (u t) hpow
    refine ⟨h3, h4, ⟨hv2, fun hbad => hne (heq.trans hbad.symm)⟩, ?_, ?_⟩
    · omega
    · omega
  · simp only [heq, ↓reduceIte]
    have hpow : 2 ^ (lowValidExpPair (u t)).1 ≤ 64 := by
      calc 2 ^ (lowValidExpPair (u t)).1 ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2
        _ = 64 := by norm_num
    have hmod3 : 2 ^ (lowValidExpPair (u t)).1 * u t % 3 = 1 := hv1.2.1
    have hmul : 2 ^ (lowValidExpPair (u t)).1 * u t ≤ 64 * u t :=
      Nat.mul_le_mul_right (u t) hpow
    refine ⟨h1, h2, ⟨hv1, heq⟩, ?_, ?_⟩
    · omega
    · omega

private lemma single_canonical_ray_le_tsum {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {k t : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t) :
    (3 / (64 * (u t : ℝ))) * towerEigVec k (canonicalOffSpineChild u hu t) ≤
      ∑' a : ℕ, sideRayFluxTerm u hu k t a := by
  have hspec := canonicalOffSpineExp_spec hu (by omega : 1 ≤ t)
  have hu1 : 1 ≤ u t := (hu.1 t).1
  let a := canonicalOffSpineExp u hu t
  let X := max (u (t - 1)) (64 * u t)
  have huX : u (t - 1) ≤ X := le_max_left _ _
  have hsplit := sideRayFlux_tsum_split_at_minExitExp hu hk ht huX
  have ha_lt : a < minExitExp X (u t) := by
    have hX64 : 64 * u t ≤ X := le_max_right _ _
    have hdiv64 : 64 ≤ (3 * X + 1) / u t := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < u t)]
      omega
    have hlog6 : 6 ≤ Nat.log 2 ((3 * X + 1) / u t) := by
      rw [Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)]
      omega
    have ha6 : a ≤ 6 := hspec.2.1
    unfold minExitExp
    omega
  have ha_mem : a ∈ Finset.range (minExitExp X (u t)) := Finset.mem_range.mpr ha_lt
  have hsingle_le_fin :
      sideRayFluxTerm u hu k t a ≤
        ∑ j ∈ Finset.range (minExitExp X (u t)), sideRayFluxTerm u hu k t j :=
    Finset.single_le_sum (fun j _ => sideRayFluxTerm_nonneg hu hk) ha_mem
  have htail_nn :
      0 ≤ towerEigVec (k + 1) (topShellTarget X (u t)) / (topShellTarget X (u t) : ℝ) :=
    div_nonneg (towerEigVec_nonneg_all _ _) (by positivity)
  have hstep_le :
      (3 / (64 * (u t : ℝ))) * towerEigVec k (canonicalOffSpineChild u hu t) ≤
        sideRayFluxTerm u hu k t a := by
    unfold sideRayFluxTerm
    dsimp only [a]
    simp only [hspec.2.2.1, ↓reduceIte]
    change (3 / (64 * (u t : ℝ))) * towerEigVec k (canonicalOffSpineChild u hu t) ≤
      3 / (3 * (canonicalOffSpineChild u hu t : ℝ) + 1) *
        towerEigVec k (canonicalOffSpineChild u hu t)
    apply mul_le_mul_of_nonneg_right _ (towerEigVec_nonneg_all _ _)
    have hden_eq : (3 * (canonicalOffSpineChild u hu t : ℝ) + 1) =
        ((2 ^ a : ℕ) : ℝ) * (u t : ℝ) := by
      exact_mod_cast hspec.2.2.2.1
    have hpow64 : ((2 ^ a : ℕ) : ℝ) ≤ 64 := by
      have : 2 ^ a ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hspec.2.1
      exact_mod_cast (by omega : 2 ^ a ≤ 64)
    have hden_pos : 0 < 3 * (canonicalOffSpineChild u hu t : ℝ) + 1 := by positivity
    have hden_le : 3 * (canonicalOffSpineChild u hu t : ℝ) + 1 ≤ 64 * (u t : ℝ) := by
      rw [hden_eq]
      exact mul_le_mul_of_nonneg_right hpow64 (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
  linarith [hsplit]

/-- **`0`-Premise Linear-Harmonic Unnormalised Off-Spine Tower Starvation:**
Across any tail window `[N₁ + 1, N₂]` (`N_ε ≤ N₁ < N₂`) and sufficiently large `D`,
`∑_{t = N₁ + 1}^{N₂} M_D(w_t^*) / u(t) ≤ (64 / 3) * ε`. -/
theorem unconditional_off_spine_linear_harmonic_cesaro_vanishing
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ {ε : ℝ}, 0 < ε → ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
      ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D / (u t : ℝ) ≤ (64 / 3 : ℝ) * ε := by
  intro ε hε
  obtain ⟨N_ε, hN1, hvan⟩ := unconditional_untruncated_tsum_side_ray_cesaro_vanishing hu hε
  refine ⟨N_ε, hN1, fun N₁ N₂ hN₁ hlt => ?_⟩
  obtain ⟨D₀, hD₀2, hD₀⟩ := hvan N₁ N₂ hN₁ hlt
  refine ⟨D₀, hD₀2, fun D hD => ?_⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hterm_le :
      (3 / 64 : ℝ) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D / (u t : ℝ) ≤
        1 / (D : ℝ) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          ∑ k ∈ Finset.Icc 1 D, ∑' a : ℕ, sideRayFluxTerm u hu k t a := by
    have hre :
        (3 / 64 : ℝ) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
            unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D / (u t : ℝ) =
          1 / (D : ℝ) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
            (3 / (64 * (u t : ℝ))) * towerEigVec k (canonicalOffSpineChild u hu t) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      unfold unnormTowerCesaroMean
      calc (3 / 64 : ℝ) * ((1 / (D : ℝ) * ∑ k ∈ Finset.Icc 1 D,
              towerEigVec k (canonicalOffSpineChild u hu t)) / (u t : ℝ))
          = (1 / (D : ℝ)) * ((3 / (64 * (u t : ℝ))) * ∑ k ∈ Finset.Icc 1 D,
              towerEigVec k (canonicalOffSpineChild u hu t)) := by ring
        _ = (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc 1 D,
              (3 / (64 * (u t : ℝ))) * towerEigVec k (canonicalOffSpineChild u hu t) := by
            rw [Finset.mul_sum]
    rw [hre]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro t ht
    have ht2 : 2 ≤ t := by
      have ht_mem := (Finset.mem_Icc.mp ht).1
      omega
    apply Finset.sum_le_sum
    intro k hk
    exact single_canonical_ray_le_tsum hu (Finset.mem_Icc.mp hk).1 ht2
  have hflux_le := hD₀ D hD
  linarith

/-- **Positive-Harmonic-Proportion Trigger:**
If a positive `1 / u(t)` harmonic fraction `θ₀ > 0` of canonical off-spine children along
arbitrarily long tail blocks stays above a fixed floor `c₀ > 0`, then `∑ 1 / u(t) ≤ C`. -/
theorem positive_harmonic_proportion_off_spine_floor_forces_convergence
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {c₀ θ₀ : ℝ} (hc₀ : 0 < c₀) (hθ₀ : 0 < θ₀) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hprop : ∀ N₁ N₂ D₀ : ℕ, N₀ ≤ N₁ → N₁ < N₂ → ∃ D : ℕ, D₀ ≤ D ∧
      θ₀ * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, 1 / (u t : ℝ) ≤
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          if c₀ ≤ unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D then 1 / (u t : ℝ) else 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ C := by
  obtain ⟨N_ε, _, hvan⟩ := unconditional_off_spine_linear_harmonic_cesaro_vanishing hu one_pos
  let N₁ : ℕ := max N_ε N₀
  have hN₁_ge : N_ε ≤ N₁ := le_max_left _ _
  have hN₁_N₀ : N₀ ≤ N₁ := le_max_right _ _
  let head : ℝ := ∑ t ∈ Finset.Icc 1 N₁, 1 / (u t : ℝ)
  have hhead_nn : 0 ≤ head := Finset.sum_nonneg (fun _ _ => by positivity)
  let tailCap : ℝ := (64 / 3 : ℝ) / (c₀ * θ₀)
  refine ⟨head + tailCap + 1, by positivity, fun N => ?_⟩
  by_cases hN : N ≤ N₁
  · have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 N₁ := by
      intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    have hle : ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ head :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hcap_nn : 0 ≤ tailCap := by positivity
    linarith
  · have hlt : N₁ < N := by omega
    obtain ⟨D₀, _, hD₀⟩ := hvan N₁ N hN₁_ge hlt
    obtain ⟨D, hD, hpr⟩ := hprop N₁ N D₀ hN₁_N₀ hlt
    have hstep_le :
        c₀ * ∑ t ∈ Finset.Icc (N₁ + 1) N,
            (if c₀ ≤ unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D then 1 / (u t : ℝ) else 0) ≤
          ∑ t ∈ Finset.Icc (N₁ + 1) N,
            unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D / (u t : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t _
      by_cases hc : c₀ ≤ unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D
      · simp only [hc, ↓reduceIte]
        calc c₀ * (1 / (u t : ℝ)) = c₀ / (u t : ℝ) := by ring
          _ ≤ unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D / (u t : ℝ) :=
              div_le_div_of_nonneg_right hc (by positivity)
      · simp only [hc, ↓reduceIte, mul_zero]
        exact div_nonneg (unnormTowerCesaroMean_nonneg _ _) (by positivity)
    have hces := hD₀ D hD
    have hcomb : (c₀ * θ₀) * ∑ t ∈ Finset.Icc (N₁ + 1) N, 1 / (u t : ℝ) ≤ (64 / 3 : ℝ) * 1 := by
      have hm := mul_le_mul_of_nonneg_left hpr hc₀.le
      have : (c₀ * θ₀) * ∑ t ∈ Finset.Icc (N₁ + 1) N, 1 / (u t : ℝ) =
          c₀ * (θ₀ * ∑ t ∈ Finset.Icc (N₁ + 1) N, 1 / (u t : ℝ)) := by ring
      linarith
    have htail_bd : ∑ t ∈ Finset.Icc (N₁ + 1) N, 1 / (u t : ℝ) ≤ tailCap := by
      have hcθ : 0 < c₀ * θ₀ := mul_pos hc₀ hθ₀
      calc ∑ t ∈ Finset.Icc (N₁ + 1) N, 1 / (u t : ℝ)
          = ((c₀ * θ₀) * ∑ t ∈ Finset.Icc (N₁ + 1) N, 1 / (u t : ℝ)) / (c₀ * θ₀) := by
            field_simp
        _ ≤ (64 / 3 : ℝ) / (c₀ * θ₀) := div_le_div_of_nonneg_right (by linarith) hcθ.le
    have hIcc_split : Finset.Icc 1 N = Finset.Icc 1 N₁ ∪ Finset.Icc (N₁ + 1) N := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 N₁) (Finset.Icc (N₁ + 1) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hIcc_split, Finset.sum_union hdisj]
    linarith

/-- **`0`-Premise Kakutani-Well Concentration (`M_D ≥ c₀` Harmonic Weight Vanishing):**
For every `c₀ > 0` and `ε > 0`, on any sufficiently late tail window `[N₁ + 1, N₂]` and
large `D`, the harmonic sum `∑_{t ∈ [N₁+1, N₂], M_D(w_t^*) ≥ c₀} 1 / u(t)` is `≤ ε`
(forcing almost all harmonic weight into the near-zero Kakutani well `M_D < c₀` whenever
`∑ 1 / u(t)` diverges). -/
theorem off_spine_above_threshold_harmonic_tail_vanishes
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ {ε : ℝ}, 0 < ε → ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
      ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          (if c₀ ≤ unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D then 1 / (u t : ℝ) else 0) ≤ ε := by
  intro ε hε
  have hε' : 0 < (3 / 64 : ℝ) * c₀ * ε := by positivity
  obtain ⟨N_ε, hN1, hvan⟩ := unconditional_off_spine_linear_harmonic_cesaro_vanishing hu hε'
  refine ⟨N_ε, hN1, fun N₁ N₂ hN₁ hlt => ?_⟩
  obtain ⟨D₀, hD₀2, hD₀⟩ := hvan N₁ N₂ hN₁ hlt
  refine ⟨D₀, hD₀2, fun D hD => ?_⟩
  have hstep_le :
      c₀ * ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          (if c₀ ≤ unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D then 1 / (u t : ℝ) else 0) ≤
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D / (u t : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    by_cases hc : c₀ ≤ unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D
    · simp only [hc, ↓reduceIte]
      calc c₀ * (1 / (u t : ℝ)) = c₀ / (u t : ℝ) := by ring
        _ ≤ unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D / (u t : ℝ) :=
            div_le_div_of_nonneg_right hc (by positivity)
    · simp only [hc, ↓reduceIte, mul_zero]
      exact div_nonneg (unnormTowerCesaroMean_nonneg _ _) (by positivity)
  have hbd := hD₀ D hD
  have hprod_eq : (64 / 3 : ℝ) * ((3 / 64 : ℝ) * c₀ * ε) = c₀ * ε := by ring
  rw [hprod_eq] at hbd
  exact le_of_mul_le_mul_left (le_trans hstep_le hbd) hc₀

/-- **Principal Declaration `#446`:**
Unified canonical `mod 9` off-spine low-ray specification (`a_off(t) ≤ 6`), `0`-premise
linear-harmonic `1 / u(t)` unnormalised Cesàro tower starvation, positive-harmonic-proportion
convergence trigger, and Kakutani-well concentration. -/
theorem canonical_off_spine_low_ray_linear_harmonic_starvation_and_trigger
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    (∀ t : ℕ, 1 ≤ t → 1 ≤ canonicalOffSpineExp u hu t ∧
      canonicalOffSpineExp u hu t ≤ 6 ∧
      isValidSideRay u hu t (canonicalOffSpineExp u hu t) ∧
      canonicalOffSpineChild u hu t < 22 * u t) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
      ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D / (u t : ℝ) ≤ (64 / 3 : ℝ) * ε) ∧
    (∀ {c₀ θ₀ : ℝ}, 0 < c₀ → 0 < θ₀ → ∀ {N₀ : ℕ}, 1 ≤ N₀ →
      (∀ N₁ N₂ D₀ : ℕ, N₀ ≤ N₁ → N₁ < N₂ → ∃ D : ℕ, D₀ ≤ D ∧
        θ₀ * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, 1 / (u t : ℝ) ≤
          ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
            if c₀ ≤ unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D then 1 / (u t : ℝ) else 0) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ C) ∧
    (∀ {c₀ ε : ℝ}, 0 < c₀ → 0 < ε → ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
      ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          (if c₀ ≤ unnormTowerCesaroMean (canonicalOffSpineChild u hu t) D then 1 / (u t : ℝ) else 0) ≤ ε) :=
  ⟨fun _ ht => let s := canonicalOffSpineExp_spec hu ht; ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.2⟩,
   unconditional_off_spine_linear_harmonic_cesaro_vanishing hu,
   fun {_ _} hc₀ hθ₀ {_} hN₀ hprop =>
     positive_harmonic_proportion_off_spine_floor_forces_convergence hu hc₀ hθ₀ hN₀ hprop,
   fun {_ _} hc₀ hε => off_spine_above_threshold_harmonic_tail_vanishes hu hc₀ hε⟩

end CollatzAnalytic.CanonicalOffSpineLowRayLinearHarmonicStarvationCore

-- APAF Bioinformatics | CanonicalOffSpineLowRayLinearHarmonicStarvationCore.lean | Approved | 2026-12-16
