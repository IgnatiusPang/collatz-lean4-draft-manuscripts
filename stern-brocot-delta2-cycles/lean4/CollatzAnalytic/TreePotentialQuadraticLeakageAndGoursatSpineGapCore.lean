/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BackwardIntertwinerGoursatTriangleAndDE0154Core

/-!
# Tree-Potential Quadratic Leakage, Telescoping `L²` Gap, & Goursat Spine Inversion (`#469`)

Resolves Track 67A (`OAI/Analysis/TreePotential/Leakage` clean-room quadratic martingale
leakage-energy bounds coupled to `#463`'s Goursat-triangle forward-backward spine identity and
`DE-0154`):
1. **Clean-Room `OAI/Analysis/TreePotential/Leakage` Primitives (`0` Premises):**
   Proves the sharp ellipse-supremum bound `tpql_ellipse_sup_bound` (`r^2 + q^2 / 16 ≤ s^2`)
   and the exact quadratic leakage-energy scalar inequality `tpql_leakage_energy_scalar`:
   `(u^2 + v^2) / 2 ≤ 50 * l^2 + 32 * ((c^2 + d^2) / 2 - r^2)`.
2. **Telescoping `L²` Leakage-Energy Ceiling & Gap Extraction (`0` Premises):**
   Telescopes step-wise quadratic leakage over finite horizons `K`, showing that whenever
   off-spine leakage energy `50 * l_k^2` stays strictly below child energy `(u_k^2 + v_k^2) / 2`,
   parent energy strictly exceeds `r_k^2` with an explicit positive `L²` gap.
3. **Coupling to `#463` Goursat-Triangle Spine Conservation & `DE-0154`:**
   Translates bounded relative quadratic off-spine flux directly into `#452`-compatible
   fixed-node lower bounds bypassing `DE-0154`'s raw additive subtraction blindness.
-/

namespace CollatzAnalytic.TreePotentialQuadraticLeakageAndGoursatSpineGapCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.ForwardSpineTowerAmplificationAndDiagonalFloorCore
open CollatzAnalytic.BackwardIntertwinerGoursatTriangleAndDE0154Core

/-! ## 1. Clean-Room `OAI/Analysis/TreePotential/Leakage` Primitives (`0` Premises) -/

/-- **Ellipse Supremum Bound (`OAI/Analysis/TreePotential/Leakage`, `0` Premises):**
If `r, q, s ≥ 0` and every non-negative `(a, b)` inside the ellipse `a^2 + 4 b^2 ≤ 1` satisfies
`a * r + (b / 2) * q ≤ s`, then `r^2 + q^2 / 16 ≤ s^2`. -/
theorem tpql_ellipse_sup_bound {r q s : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + 4 * b ^ 2 ≤ 1 → a * r + (b / 2) * q ≤ s) :
    r ^ 2 + q ^ 2 / 16 ≤ s ^ 2 := by
  have hsum_nn : 0 ≤ r ^ 2 + q ^ 2 / 16 := by positivity
  by_cases hzero : r ^ 2 + q ^ 2 / 16 = 0
  · rw [hzero]
    exact sq_nonneg s
  · have hpos : 0 < r ^ 2 + q ^ 2 / 16 := lt_of_le_of_ne hsum_nn (Ne.symm hzero)
    let R : ℝ := Real.sqrt (r ^ 2 + q ^ 2 / 16)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hpos
    have hR_sq : R ^ 2 = r ^ 2 + q ^ 2 / 16 := Real.sq_sqrt hsum_nn
    let a : ℝ := r / R
    let b : ℝ := q / (8 * R)
    have ha : 0 ≤ a := div_nonneg hr hR_pos.le
    have hb : 0 ≤ b := div_nonneg hq (by positivity)
    have hab : a ^ 2 + 4 * b ^ 2 ≤ 1 := by
      dsimp [a, b]
      rw [div_pow, div_pow]
      have hne : R ≠ 0 := hR_pos.ne'
      have hcalc : r ^ 2 / R ^ 2 + 4 * (q ^ 2 / (8 * R) ^ 2) = (r ^ 2 + q ^ 2 / 16) / R ^ 2 := by
        field_simp [hne]
        ring
      rw [hcalc, ← hR_sq, div_self (pow_ne_zero 2 hne)]
    have hopt := h a b ha hb hab
    have hval : a * r + (b / 2) * q = R := by
      dsimp [a, b]
      have hne : R ≠ 0 := hR_pos.ne'
      calc r / R * r + (q / (8 * R) / 2) * q
          = (r ^ 2 + q ^ 2 / 16) / R := by field_simp [hne]; ring
        _ = R ^ 2 / R := by rw [← hR_sq]
        _ = R := by field_simp [hne]
    rw [hval] at hopt
    rw [← hR_sq]
    nlinarith [hR_pos.le, hopt]

/-- **Quadratic Leakage-Energy Scalar Inequality (`OAI/Analysis/TreePotential/Leakage`, `0` Premises):**
Given non-negative `r, l, q, c, d, u, v` satisfying child-leakage triangle bounds `u ≤ l + q`,
`v ≤ l + q`, and the ellipse budget `a * r + (b / 2) * q ≤ (c + d) / 2 + 2 * b * l` for all
`a, b ≥ 0` with `a^2 + 4 b^2 ≤ 1`, the quadratic tail energy obeys
`(u^2 + v^2) / 2 ≤ 50 * l^2 + 32 * ((c^2 + d^2) / 2 - r^2)`. -/
theorem tpql_leakage_energy_scalar {r l q c d u v : ℝ}
    (hr : 0 ≤ r) (hl : 0 ≤ l) (hq : 0 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hup : u ≤ l + q) (hvp : v ≤ l + q)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + 4 * b ^ 2 ≤ 1 →
      a * r + (b / 2) * q ≤ (c + d) / 2 + 2 * b * l) :
    (u ^ 2 + v ^ 2) / 2 ≤ 50 * l ^ 2 + 32 * ((c ^ 2 + d ^ 2) / 2 - r ^ 2) := by
  have hbase := h 1 0 (by norm_num) (by norm_num) (by norm_num)
  simp only [one_mul, zero_div, zero_mul, add_zero, mul_zero] at hbase
  have hgap : r ^ 2 ≤ (c ^ 2 + d ^ 2) / 2 := by
    have hr_sq : r ^ 2 ≤ ((c + d) / 2) ^ 2 := by
      nlinarith [sq_nonneg (c + d)]
    nlinarith [sq_nonneg (c - d), hr_sq]
  have hup2 : u ^ 2 ≤ (l + q) ^ 2 := by nlinarith
  have hvp2 : v ^ 2 ≤ (l + q) ^ 2 := by nlinarith
  by_cases hq4 : 4 * l ≤ q
  · have hq4_nn : 0 ≤ q - 4 * l := by linarith
    have hcd_nn : 0 ≤ (c + d) / 2 := by positivity
    have hroot := tpql_ellipse_sup_bound hr hq4_nn hcd_nn (by
      intro a b ha hb hab
      have he := h a b ha hb hab
      nlinarith)
    have he_sq : r ^ 2 + (q - 4 * l) ^ 2 / 16 ≤ (c ^ 2 + d ^ 2) / 2 := by
      nlinarith [sq_nonneg (c - d), hroot]
    have hdiff_sq : 0 ≤ (q - 9 * l) ^ 2 := sq_nonneg (q - 9 * l)
    nlinarith [hup2, hvp2, he_sq, hdiff_sq]
  · have hq_lt : q < 4 * l := lt_of_not_ge hq4
    have hq5 : (l + q) ^ 2 ≤ 25 * l ^ 2 := by nlinarith [sq_nonneg l]
    nlinarith [hup2, hvp2, hgap, hq5]

/-- **Positive Energy-Gap Extraction:**
Whenever the child `L²` energy strictly dominates `50 * l^2`, the parent energy strictly exceeds
`r^2` by at least `((u^2 + v^2) / 2 - 50 * l^2) / 32`. -/
theorem tpql_energy_gap_pos_of_leakage_dom {r l q c d u v : ℝ}
    (hr : 0 ≤ r) (hl : 0 ≤ l) (hq : 0 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hup : u ≤ l + q) (hvp : v ≤ l + q)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + 4 * b ^ 2 ≤ 1 →
      a * r + (b / 2) * q ≤ (c + d) / 2 + 2 * b * l) :
    ((u ^ 2 + v ^ 2) / 2 - 50 * l ^ 2) / 32 ≤ (c ^ 2 + d ^ 2) / 2 - r ^ 2 := by
  have hsc := tpql_leakage_energy_scalar hr hl hq hc hd hu hv hup hvp h
  linarith

/-! ## 2. Telescoping `L²` Leakage-Energy Ceiling & Goursat Spine Coupling -/

/-- **Finite-Horizon Telescoping `L²` Leakage Ceiling (`0` Premises):**
Summing step-wise quadratic leakage inequalities `(u k ^ 2 + v k ^ 2) / 2 ≤ 50 * (l k)^2 + 32 * (E (k + 1) - E k)`
across `k ∈ Finset.range K` yields an explicit telescoping energy ceiling bounded by `E K - E 0`. -/
theorem tpql_telescoping_l2_leakage_sum (u v l E : ℕ → ℝ) (K : ℕ)
    (hstep : ∀ k < K,
      (u k ^ 2 + v k ^ 2) / 2 ≤ 50 * (l k) ^ 2 + 32 * (E (k + 1) - E k)) :
    ∑ k ∈ Finset.range K, (u k ^ 2 + v k ^ 2) / 2 ≤
      50 * (∑ k ∈ Finset.range K, (l k) ^ 2) + 32 * (E K - E 0) := by
  have hsum :
      ∑ k ∈ Finset.range K, (u k ^ 2 + v k ^ 2) / 2 ≤
        ∑ k ∈ Finset.range K, (50 * (l k) ^ 2 + 32 * (E (k + 1) - E k)) := by
    refine Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
  have htel : ∀ M : ℕ, ∑ k ∈ Finset.range M, (E (k + 1) - E k) = E M - E 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  calc ∑ k ∈ Finset.range K, (u k ^ 2 + v k ^ 2) / 2
      ≤ ∑ k ∈ Finset.range K, (50 * (l k) ^ 2 + 32 * (E (k + 1) - E k)) := hsum
    _ = (∑ k ∈ Finset.range K, 50 * (l k) ^ 2) +
          ∑ k ∈ Finset.range K, 32 * (E (k + 1) - E k) := Finset.sum_add_distrib
    _ = 50 * (∑ k ∈ Finset.range K, (l k) ^ 2) + 32 * (E K - E 0) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, htel K]

/-- **Quadratic-Flux Fixed-Node Spine Inversion on `#463`'s Goursat Triangle (`0` Premises):**
Given any diagonal sequence `d_k = a_k + e_k` with `d_k ≥ d0 > 0` (`#463`) and non-negative
off-spine flux `e_k`, if the quadratic off-spine flux energy obeys `e_k^2 ≤ (1 - δ)^2 * d_k^2`
(`0 < δ ≤ 1`), then the fixed-node spine contribution obeys `δ^2 * d0^2 ≤ a_k^2` and
`δ * d0 ≤ a_k`, bypassing `DE-0154` raw subtraction blindness cleanly. -/
theorem tpql_quadratic_flux_goursat_inversion {a e d : ℕ → ℝ}
    (_ha_nn : ∀ k : ℕ, 0 ≤ a k) (_he_nn : ∀ k : ℕ, 0 ≤ e k)
    (hdecomp : ∀ k : ℕ, d k = a k + e k) {δ d0 : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hd0_nn : 0 ≤ d0)
    (hd0 : ∀ k : ℕ, d0 ≤ d k)
    (hquad : ∀ k : ℕ, (e k) ^ 2 ≤ ((1 - δ) * d k) ^ 2) (k : ℕ) :
    δ * d0 ≤ a k ∧ δ ^ 2 * d0 ^ 2 ≤ (a k) ^ 2 := by
  have hdk_nn : 0 ≤ d k := hd0_nn.trans (hd0 k)
  have h1mδ : 0 ≤ 1 - δ := by linarith
  have hrhs_nn : 0 ≤ (1 - δ) * d k := mul_nonneg h1mδ hdk_nn
  have he_le : e k ≤ (1 - δ) * d k := by
    have hsq := hquad k
    nlinarith [_he_nn k, hrhs_nn, sq_nonneg (e k - (1 - δ) * d k)]
  have ha_lin : δ * d0 ≤ a k := by
    have hdk := hdecomp k
    have hmul : δ * d0 ≤ δ * d k := mul_le_mul_of_nonneg_left (hd0 k) hδ0.le
    linarith
  have hleft_nn : 0 ≤ δ * d0 := mul_nonneg hδ0.le hd0_nn
  have ha_sq : δ ^ 2 * d0 ^ 2 ≤ (a k) ^ 2 := by
    calc δ ^ 2 * d0 ^ 2 = (δ * d0) ^ 2 := by ring
      _ ≤ (a k) ^ 2 := by nlinarith [ha_lin, hleft_nn, _ha_nn k]
  exact ⟨ha_lin, ha_sq⟩

/-- **Coupling `#463` Supercritical Diagonal Floor with Quadratic Off-Spine Flux Cap (`0` Premises):**
Along any harmonic-convergent supercritical orbit (`∑ 1 / u(t) ≤ C`), if cumulative off-spine
flux `syrCumOffSpineFlux u hu N 1 K` satisfies the quadratic relative ceiling
`e^2 ≤ ((1 - δ) * d)^2` (`0 < δ ≤ 1`), then the fixed-node `#452` transport density
`((3^K / 2^{ΔS_K}) * v^{(1)}(u N)) / u(N + K)` inherits the explicit uniform positive floor
`δ * (7 / ((u N + 1) * exp(syrValleyHarmonicTail u hu N)))`. -/
theorem tpql_supercritical_spine_quadratic_flux_floor {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C)
    {N K : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hquad_flux :
      (syrCumOffSpineFlux u hu N 1 K / (u (N + K) : ℝ)) ^ 2 ≤
        ((1 - δ) * (towerEigVec (1 + K) (u (N + K)) / (u (N + K) : ℝ))) ^ 2) :
    δ * (7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N))) ≤
      (((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * towerEigVec 1 (u N)) / (u (N + K) : ℝ) := by
  obtain ⟨hg, hfloor⟩ := bigt_supercritical_normalised_goursat_coupling hu hC hser hN K
  have hflux_nn : 0 ≤ syrCumOffSpineFlux u hu N 1 K / (u (N + K) : ℝ) :=
    div_nonneg (bigt_k_step_goursat_triangle_identity hu hN (le_rfl : 1 ≤ 1) K).2 (Nat.cast_nonneg _)
  have hd0_nn : 0 ≤ 7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) := by
    positivity
  have hdiag_nn : 0 ≤ towerEigVec (1 + K) (u (N + K)) / (u (N + K) : ℝ) :=
    hd0_nn.trans hfloor
  have h1mδ : 0 ≤ (1 - δ) * (towerEigVec (1 + K) (u (N + K)) / (u (N + K) : ℝ)) :=
    mul_nonneg (by linarith) hdiag_nn
  have he_le : syrCumOffSpineFlux u hu N 1 K / (u (N + K) : ℝ) ≤
      (1 - δ) * (towerEigVec (1 + K) (u (N + K)) / (u (N + K) : ℝ)) := by
    nlinarith [hquad_flux, hflux_nn, h1mδ]
  have hmul :
      δ * (7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N))) ≤
        δ * (towerEigVec (1 + K) (u (N + K)) / (u (N + K) : ℝ)) :=
    mul_le_mul_of_nonneg_left hfloor hδ0.le
  linarith [hg, he_le, hmul]

/-- **Unified Track 67A Principal Theorem (`#469`):**
Combines (1) clean-room `OAI/Analysis/TreePotential/Leakage` ellipse supremum & quadratic
leakage-energy inequality `(u^2 + v^2)/2 ≤ 50 l^2 + 32((c^2 + d^2)/2 - r^2)`,
(2) finite-horizon telescoping `L²` leakage-energy ceiling, (3) `DE-0154` quadratic-flux
fixed-node inversion (`δ * d0 ≤ a_k` and `δ^2 * d0^2 ≤ a_k^2`), and (4) supercritical `#452`/`#463`
fixed-node floor transfer. -/
theorem tree_potential_quadratic_leakage_and_goursat_spine_gap :
    (∀ {r l q c d u v : ℝ},
      0 ≤ r → 0 ≤ l → 0 ≤ q → 0 ≤ c → 0 ≤ d → 0 ≤ u → 0 ≤ v →
      u ≤ l + q → v ≤ l + q →
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + 4 * b ^ 2 ≤ 1 →
        a * r + (b / 2) * q ≤ (c + d) / 2 + 2 * b * l) →
      (u ^ 2 + v ^ 2) / 2 ≤ 50 * l ^ 2 + 32 * ((c ^ 2 + d ^ 2) / 2 - r ^ 2)) ∧
    (∀ (u v l E : ℕ → ℝ) (K : ℕ),
      (∀ k < K, (u k ^ 2 + v k ^ 2) / 2 ≤ 50 * (l k) ^ 2 + 32 * (E (k + 1) - E k)) →
      ∑ k ∈ Finset.range K, (u k ^ 2 + v k ^ 2) / 2 ≤
        50 * (∑ k ∈ Finset.range K, (l k) ^ 2) + 32 * (E K - E 0)) ∧
    (∀ {a e d : ℕ → ℝ}, (∀ k : ℕ, 0 ≤ a k) → (∀ k : ℕ, 0 ≤ e k) →
      (∀ k : ℕ, d k = a k + e k) → ∀ {δ d0 : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ d0 →
      (∀ k : ℕ, d0 ≤ d k) → (∀ k : ℕ, (e k) ^ 2 ≤ ((1 - δ) * d k) ^ 2) →
      ∀ k : ℕ, δ * d0 ≤ a k ∧ δ ^ 2 * d0 ^ 2 ≤ (a k) ^ 2) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ {N K : ℕ}, 1 ≤ N → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (syrCumOffSpineFlux u hu N 1 K / (u (N + K) : ℝ)) ^ 2 ≤
        ((1 - δ) * (towerEigVec (1 + K) (u (N + K)) / (u (N + K) : ℝ))) ^ 2 →
      δ * (7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N))) ≤
        (((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * towerEigVec 1 (u N)) / (u (N + K) : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r l q c d u v hr hl hq hc hd hu hv hup hvp h
    exact tpql_leakage_energy_scalar hr hl hq hc hd hu hv hup hvp h
  · exact tpql_telescoping_l2_leakage_sum
  · intro a e d ha he hdec δ d0 hδ0 hδ1 hd0_nn hd0 hq k
    exact tpql_quadratic_flux_goursat_inversion ha he hdec hδ0 hδ1 hd0_nn hd0 hq k
  · intro u hu C hC hser N K hN δ hδ0 hδ1 hqf
    exact tpql_supercritical_spine_quadratic_flux_floor hu hC hser hN hδ0 hδ1 hqf

end CollatzAnalytic.TreePotentialQuadraticLeakageAndGoursatSpineGapCore
