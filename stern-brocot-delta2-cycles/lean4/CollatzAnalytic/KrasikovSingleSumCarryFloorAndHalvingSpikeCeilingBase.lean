/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Single-Sum Carry-Energy Floor & Geometric-Halving Renyi Spike Ceiling (`SB #718` Base)

Unconditional, non-closing Side-A foundations for Wave 8 (`collatz_conjecture_closed = false`;
pure `Finset`/`Nat`/`Int`/`Real`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689`
hub imports, zero private helper clones):

1. **Single-sum slice scaling & geometric-weight `α`-invariance, Parseval carry-energy floor
   (`-1 ≤ carryCovRatio`), and exact `d = 1` uniform quotient-probability identity** (bridged
   via `SB #717` `syrPrefixRes_sameSum_eq_iff_dvd`).
2. **Exact `K`-atom support Renyi-`q` ceiling, exponential support-size necessity, general
   `K`-atom geometric-halving closed-form `q`-norm, and exact 3-atom `(4/7, 2/7, 1/7)` spike law**
   (certifying `DE-0549`: `q = 2` sum `3/7 > 1/3` and `q = 3/2` bound
   `1 - 0.82 / d < renyiExcessExp 3 d (3/2) halvingThreePMF` for all `d ≥ 1`).
-/

namespace CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingBase

open scoped BigOperators Classical
open Filter Topology
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionCore
open CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase
open CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionBase
open CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionCore

/-! ## 1. Single-Sum Slice `α`-Invariance, Parseval Carry-Energy Floor & Quotient Identity -/

/-- Normalised off-diagonal carry-covariance ratio
`offDiagCarryCov / ((1 - p^(-d)) * diagEnergy)`. -/
noncomputable def carryCovRatio {W G H : Type*} (p d : ℕ) (W_I : Finset W) (w : W → ℝ)
    (τ : W → G) (π : G → H) : ℝ :=
  offDiagCarryCov p d W_I w τ π / ((1 - 1 / (p : ℝ) ^ d) * diagEnergy W_I w)

/-- Scaling identity for `diagEnergy`. -/
lemma diagEnergy_const_mul {W : Type*} (W_I : Finset W) (w : W → ℝ) (c : ℝ) :
    diagEnergy W_I (fun u => c * w u) = c ^ 2 * diagEnergy W_I w := by
  unfold diagEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by ring

/-- Scaling identity for `offDiagCarryCov`. -/
lemma offDiagCarryCov_const_mul {W G H : Type*} (p d : ℕ) (W_I : Finset W) (w : W → ℝ)
    (τ : W → G) (π : G → H) (c : ℝ) :
    offDiagCarryCov p d W_I (fun u => c * w u) τ π = c ^ 2 * offDiagCarryCov p d W_I w τ π := by
  unfold offDiagCarryCov
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- Exact non-zero constant-scaling invariance of `carryCovRatio`. -/
theorem carryCovRatio_const_mul {W G H : Type*} (p d : ℕ) (W_I : Finset W) (w : W → ℝ)
    (τ : W → G) (π : G → H) {c : ℝ} (hc : c ≠ 0) :
    carryCovRatio p d W_I (fun u => c * w u) τ π = carryCovRatio p d W_I w τ π := by
  unfold carryCovRatio
  rw [offDiagCarryCov_const_mul, diagEnergy_const_mul]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [show (1 - 1 / (p : ℝ) ^ d) * (c ^ 2 * diagEnergy W_I w) =
      c ^ 2 * ((1 - 1 / (p : ℝ) ^ d) * diagEnergy W_I w) by ring]
  exact mul_div_mul_left _ _ hc2

/-- Geometric-weight `α`-invariance on any fixed-sum slice `W_S`:
for `w_α(u) = c * q₀ ^ (∑ j, u j)` (`c ≠ 0`, `q₀ ≠ 0`) on `W_S` with constant sum `S`,
`carryCovRatio` equals the uniform-weight ratio (independent of `α`, `q₀`, and `c`). -/
theorem carryCovRatio_geom_sameSum_eq_uniform {b p d S : ℕ} {G H : Type*}
    (W_S : Finset (Fin b → ℕ)) (hsum : ∀ u ∈ W_S, ∑ j : Fin b, u j = S)
    {c q0 : ℝ} (hc : c ≠ 0) (hq0 : q0 ≠ 0)
    (τ : (Fin b → ℕ) → G) (π : G → H) :
    carryCovRatio p d W_S (fun u => c * q0 ^ (∑ j : Fin b, u j)) τ π =
      carryCovRatio p d W_S (fun _ => (1 : ℝ)) τ π := by
  have hrew_off : offDiagCarryCov p d W_S (fun u => c * q0 ^ (∑ j : Fin b, u j)) τ π =
      offDiagCarryCov p d W_S (fun _ => (c * q0 ^ S) * 1) τ π := by
    unfold offDiagCarryCov
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have hv' : v ∈ W_S := by
      have := Finset.mem_erase.mp (by simpa only [Finset.mem_erase] using hv)
      exact this.2
    dsimp only
    rw [hsum u hu, hsum v hv', mul_one]
  have hrew_diag : diagEnergy W_S (fun u => c * q0 ^ (∑ j : Fin b, u j)) =
      diagEnergy W_S (fun _ => (c * q0 ^ S) * 1) := by
    unfold diagEnergy
    refine Finset.sum_congr rfl fun u hu => by dsimp only; rw [hsum u hu, mul_one]
  unfold carryCovRatio
  rw [hrew_off, hrew_diag]
  exact carryCovRatio_const_mul p d W_S (fun _ => (1 : ℝ)) τ π
    (mul_ne_zero hc (pow_ne_zero S hq0))

/-- Exact two-parameter geometric-weight `α`-invariance on any fixed-sum slice `W_S`. -/
theorem carryCovRatio_geom_alpha_invariant {b p d S : ℕ} {G H : Type*}
    (W_S : Finset (Fin b → ℕ)) (hsum : ∀ u ∈ W_S, ∑ j : Fin b, u j = S)
    {c₁ c₂ α₁ α₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (τ : (Fin b → ℕ) → G) (π : G → H) :
    carryCovRatio p d W_S (fun u => c₁ * ((2 : ℝ) ^ (-α₁)) ^ (∑ j : Fin b, u j)) τ π =
      carryCovRatio p d W_S (fun u => c₂ * ((2 : ℝ) ^ (-α₂)) ^ (∑ j : Fin b, u j)) τ π := by
  have hq₁ : (2 : ℝ) ^ (-α₁) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) (-α₁)).ne'
  have hq₂ : (2 : ℝ) ^ (-α₂) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) (-α₂)).ne'
  rw [carryCovRatio_geom_sameSum_eq_uniform W_S hsum hc₁ hq₁ τ π,
    carryCovRatio_geom_sameSum_eq_uniform W_S hsum hc₂ hq₂ τ π]

/-- **Unconditional fibre Cauchy-Schwarz carry-excess non-negativity:**
whenever every fibre of `π : G → H` has cardinality `≤ p ^ d` (`p ≥ 1`),
`0 ≤ ∑ y : G, P(y)^2 - (1 / p^d) * ∑ x₀ : H, Q(x₀)^2`. -/
theorem fibre_cauchy_schwarz_carry_excess_nonneg {W G H : Type*} [Fintype G] [Fintype H]
    {p d : ℕ} (hp : 1 ≤ p) (W_I : Finset W) (w : W → ℝ) (τ : W → G) (π : G → H)
    (hfib : ∀ x₀ : H, (Finset.univ.filter (fun y : G => π y = x₀)).card ≤ p ^ d) :
    let P : G → ℝ := fun y => ∑ u ∈ W_I.filter (fun u => τ u = y), w u
    let Q : H → ℝ := fun x₀ => ∑ u ∈ W_I.filter (fun u => π (τ u) = x₀), w u
    0 ≤ ∑ y : G, (P y) ^ 2 - (1 / (p : ℝ) ^ d) * ∑ x₀ : H, (Q x₀) ^ 2 := by
  intro P Q
  have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hsplit : ∑ y : G, (P y) ^ 2 =
      ∑ x₀ : H, ∑ y ∈ Finset.univ.filter (fun y : G => π y = x₀), (P y) ^ 2 :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
      (fun _ _ => Finset.mem_univ _) (fun y => (P y) ^ 2)).symm
  have hQ_eq : ∀ x₀ : H,
      Q x₀ = ∑ y ∈ Finset.univ.filter (fun y : G => π y = x₀), P y := fun x₀ => by
    dsimp only [Q, P]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hu, hπ⟩ => ⟨τ u, hπ, hu, rfl⟩, fun ⟨_, hy, hu, hτ⟩ => ⟨hu, hτ.symm ▸ hy⟩⟩
    · intro y₁ _ y₂ _ hne
      exact Finset.disjoint_left.mpr fun u h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcs_sum : ∑ x₀ : H, (Q x₀) ^ 2 ≤ (p : ℝ) ^ d * ∑ y : G, (P y) ^ 2 := by
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun x₀ _ => ?_
    rw [hQ_eq x₀]
    set F := Finset.univ.filter (fun y : G => π y = x₀)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) P
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard_le : (F.card : ℝ) ≤ (p : ℝ) ^ d := by exact_mod_cast hfib x₀
    have hsq_nn : 0 ≤ ∑ y ∈ F, (P y) ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg (P y)
    exact hcs.trans (mul_le_mul_of_nonneg_right hcard_le hsq_nn)
  have hdiv : (1 / (p : ℝ) ^ d) * ∑ x₀ : H, (Q x₀) ^ 2 ≤ ∑ y : G, (P y) ^ 2 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hpd_pos).mpr (by linarith)
  linarith

/-- Unconditional carry-excess non-negativity for `addProj p b d` (reusing `SB #714`
`addProj_fiber_card`). -/
theorem addProj_carry_excess_nonneg {W : Type*} {p b d : ℕ} (hp : 1 ≤ p)
    [NeZero (p ^ (b + d))] [NeZero (p ^ b)]
    (W_I : Finset W) (w : W → ℝ) (τ : W → ZMod (p ^ (b + d))) :
    let P : ZMod (p ^ (b + d)) → ℝ := fun y => ∑ u ∈ W_I.filter (fun u => τ u = y), w u
    let Q : ZMod (p ^ b) → ℝ := fun x₀ => ∑ u ∈ W_I.filter (fun u => addProj p b d (τ u) = x₀), w u
    0 ≤ ∑ y : ZMod (p ^ (b + d)), (P y) ^ 2 -
      (1 / (p : ℝ) ^ d) * ∑ x₀ : ZMod (p ^ b), (Q x₀) ^ 2 := by
  have h := fibre_cauchy_schwarz_carry_excess_nonneg (d := d) hp W_I w τ (addProj p b d)
    fun x₀ => by convert (addProj_fiber_card (p := p) (b := b) (d := d) hp x₀).le
  dsimp only at h ⊢
  convert h using 4
  · exact Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)
  · congr 1; exact Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)

/-- **Parseval off-diagonal carry-covariance floor:**
whenever every fibre of `π` has cardinality `≤ p ^ d` (`p ≥ 1`),
`-(1 - 1 / p^d) * diagEnergy W_I w ≤ offDiagCarryCov p d W_I w τ π`. -/
theorem offDiagCarryCov_ge_neg_diagEnergy {W G H : Type*} [Fintype G] [Fintype H]
    {p d : ℕ} (hp : 1 ≤ p) (W_I : Finset W) (w : W → ℝ) (τ : W → G) (π : G → H)
    (hfib : ∀ x₀ : H, (Finset.univ.filter (fun y : G => π y = x₀)).card ≤ p ^ d) :
    -(1 - 1 / (p : ℝ) ^ d) * diagEnergy W_I w ≤ offDiagCarryCov p d W_I w τ π := by
  have hnn := fibre_cauchy_schwarz_carry_excess_nonneg hp W_I w τ π hfib
  have hsplit := carry_excess_diag_offdiag_split p d W_I w τ π
  linarith

/-- **Unconditional Parseval ratio floor (`-1 ≤ carryCovRatio`):**
for `p ≥ 2`, `d ≥ 1`, bounded fibres `≤ p ^ d`, and `0 < diagEnergy W_I w`,
`-1 ≤ carryCovRatio p d W_I w τ π`. -/
theorem neg_one_le_carryCovRatio {W G H : Type*} [Fintype G] [Fintype H]
    {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (W_I : Finset W) (w : W → ℝ) (τ : W → G) (π : G → H)
    (hfib : ∀ x₀ : H, (Finset.univ.filter (fun y : G => π y = x₀)).card ≤ p ^ d)
    (hdiag : 0 < diagEnergy W_I w) :
    -1 ≤ carryCovRatio p d W_I w τ π := by
  have hpd_gt1 : (1 : ℝ) < (p : ℝ) ^ d := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact one_lt_pow₀ this (by omega)
  have hfac_pos : 0 < 1 - 1 / (p : ℝ) ^ d := by
    have : 1 / (p : ℝ) ^ d < 1 := (div_lt_one (by linarith)).mpr hpd_gt1
    linarith
  have hden_pos : 0 < (1 - 1 / (p : ℝ) ^ d) * diagEnergy W_I w := mul_pos hfac_pos hdiag
  unfold carryCovRatio
  rw [le_div_iff₀ hden_pos]
  linarith [offDiagCarryCov_ge_neg_diagEnergy (by omega : 1 ≤ p) W_I w τ π hfib]

/-- Specialisation of `-1 ≤ carryCovRatio` to `addProj p b d : ZMod (p^(b+d)) → ZMod (p^b)`. -/
theorem addProj_neg_one_le_carryCovRatio {W : Type*} {p b d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    [NeZero (p ^ (b + d))] [NeZero (p ^ b)]
    (W_I : Finset W) (w : W → ℝ) (τ : W → ZMod (p ^ (b + d)))
    (hdiag : 0 < diagEnergy W_I w) :
    -1 ≤ carryCovRatio p d W_I w τ (addProj p b d) :=
  neg_one_le_carryCovRatio (d := d) hp hd W_I w τ (addProj p b d)
    (fun x₀ => by convert (addProj_fiber_card (p := p) (b := b) (d := d) (by omega : 1 ≤ p) x₀).le) hdiag

/-- Ordered distinct colliding pair count `|{(u, v) ∈ W_I × W_I : u ≠ v ∧ f u = f v}|`. -/
noncomputable def offDiagPairCount {W α : Type*} (W_I : Finset W) (f : W → α) : ℕ :=
  ∑ u ∈ W_I, (W_I.erase u |>.filter fun v => f u = f v).card

/-- **Exact uniform-weight `d = 1` quotient-probability identity:**
`carryCovRatio p 1 W_S (fun _ => c) τ π = (p / (p - 1)) * (N_fine / N_coarse - 1 / p) * (N_coarse / |W_S|)`. -/
theorem carryCovRatio_uniform_d1_eq {W G H : Type*} {p : ℕ} (hp : 2 ≤ p)
    (W_S : Finset W) {c : ℝ} (hc : c ≠ 0) (τ : W → G) (π : G → H)
    (hNcoarse : 0 < offDiagPairCount W_S (fun u => π (τ u)))
    (hWS : 0 < W_S.card) :
    let Nf : ℝ := (offDiagPairCount W_S τ : ℝ)
    let Nc : ℝ := (offDiagPairCount W_S (fun u => π (τ u)) : ℝ)
    carryCovRatio p 1 W_S (fun _ => c) τ π =
      ((p : ℝ) / ((p : ℝ) - 1)) * (Nf / Nc - 1 / (p : ℝ)) * (Nc / (W_S.card : ℝ)) := by
  intro Nf Nc
  rw [show (fun _ : W => c) = (fun u => c * (1 : ℝ)) by funext _; ring,
    carryCovRatio_const_mul p 1 W_S (fun _ => (1 : ℝ)) τ π hc]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    linarith
  have hNc_pos : 0 < Nc := Nat.cast_pos.mpr hNcoarse
  have hWS_pos : (0 : ℝ) < (W_S.card : ℝ) := Nat.cast_pos.mpr hWS
  have hdiag : diagEnergy W_S (fun _ => (1 : ℝ)) = (W_S.card : ℝ) := by
    unfold diagEnergy; simp
  have hoff : offDiagCarryCov p 1 W_S (fun _ => (1 : ℝ)) τ π = Nf - (1 / (p : ℝ)) * Nc := by
    unfold offDiagCarryCov
    have hsplit : ∑ u ∈ W_S, ∑ v ∈ W_S.erase u,
          (1 : ℝ) * 1 * ((if τ u = τ v then (1 : ℝ) else 0) -
            1 / (p : ℝ) ^ 1 * (if π (τ u) = π (τ v) then (1 : ℝ) else 0)) =
        (∑ u ∈ W_S, ∑ v ∈ W_S.erase u, if τ u = τ v then (1 : ℝ) else 0) -
          (1 / (p : ℝ)) * (∑ u ∈ W_S, ∑ v ∈ W_S.erase u, if π (τ u) = π (τ v) then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by rw [pow_one]; ring
    have hcount_f :
        ∑ u ∈ W_S, ∑ v ∈ W_S.erase u, (if τ u = τ v then (1 : ℝ) else 0) =
          (offDiagPairCount W_S τ : ℝ) := by
      unfold offDiagPairCount
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_filter]; simp
    have hcount_c :
        ∑ u ∈ W_S, ∑ v ∈ W_S.erase u, (if π (τ u) = π (τ v) then (1 : ℝ) else 0) =
          (offDiagPairCount W_S (fun u => π (τ u)) : ℝ) := by
      unfold offDiagPairCount
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_filter]; simp
    rw [hsplit, hcount_f, hcount_c]
  unfold carryCovRatio
  rw [hdiag, hoff, pow_one]
  field_simp [hp_pos.ne', hpm1_pos.ne', hNc_pos.ne', hWS_pos.ne']

/-- Exact `SB #717` bridge at `d = 1`: for same-sum words `u, v`, fine collision mod `p^(b+1)`
is equivalent to coarse collision mod `p^b` together with `p ∣ (M(u) - M(v)) / p^b`. -/
theorem syrPrefixRes_sameSum_d1_eq_iff_quot_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (b : ℕ) {u v : Fin b → ℕ} (hsum : ∑ i : Fin b, u i = ∑ i : Fin b, v i) :
    syrPrefixRes p hp2 b (b + 1) u = syrPrefixRes p hp2 b (b + 1) v ↔
      syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v ∧
        (p : ℤ) ∣ (((syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)) / (p ^ b : ℤ)) := by
  rw [syrPrefixRes_sameSum_eq_iff_dvd hp2 b (b + 1) hsum,
    syrPrefixRes_sameSum_eq_iff_dvd hp2 b b hsum]
  set Δ : ℤ := (syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)
  have hpb_ne : (p ^ b : ℤ) ≠ 0 := pow_ne_zero b (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  constructor
  · intro ⟨q, hq⟩
    have hdvd_b : (p ^ b : ℤ) ∣ Δ := ⟨(p : ℤ) * q, by rw [hq, pow_succ]; ring⟩
    refine ⟨hdvd_b, ?_⟩
    have hdiv : Δ / (p ^ b : ℤ) = (p : ℤ) * q := by
      rw [show Δ = (p ^ b : ℤ) * ((p : ℤ) * q) by rw [hq, pow_succ]; ring]
      exact Int.mul_ediv_cancel_left _ hpb_ne
    rw [hdiv]
    exact dvd_mul_right _ _
  · intro ⟨⟨k, hk⟩, hdvd_q⟩
    have hdiv : Δ / (p ^ b : ℤ) = k := by
      rw [hk]; exact Int.mul_ediv_cancel_left k hpb_ne
    rw [hdiv] at hdvd_q
    obtain ⟨q, hq⟩ := hdvd_q
    exact ⟨q, by rw [hk, hq, pow_succ]; ring⟩

/-- Exact uniform-weight `d = 1` quotient-probability identity instantiated directly on
`syrPrefixRes` over a fixed-sum slice `W_S`, rewriting fine collisions via `p ∣ Δ / p^b`. -/
theorem carryCovRatio_syrPrefixRes_sameSum_d1_eq {p b S : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    (W_S : Finset (Fin b → ℕ)) (hsum : ∀ u ∈ W_S, ∑ j : Fin b, u j = S)
    {c : ℝ} (hc : c ≠ 0)
    (hNcoarse : 0 < offDiagPairCount W_S (syrPrefixRes p hp2 b b))
    (hWS : 0 < W_S.card) :
    let Nf : ℝ := ((∑ u ∈ W_S, (W_S.erase u |>.filter fun v =>
      syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v ∧
        (p : ℤ) ∣ (((syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)) / (p ^ b : ℤ))).card : ℕ) : ℝ)
    let Nc : ℝ := (offDiagPairCount W_S (syrPrefixRes p hp2 b b) : ℝ)
    carryCovRatio p 1 W_S (fun _ => c) (syrPrefixRes p hp2 b (b + 1)) (addProj p b 1) =
      ((p : ℝ) / ((p : ℝ) - 1)) * (Nf / Nc - 1 / (p : ℝ)) * (Nc / (W_S.card : ℝ)) := by
  intro Nf Nc
  have hNc_eq : offDiagPairCount W_S (fun u => addProj p b 1 (syrPrefixRes p hp2 b (b + 1) u)) =
      offDiagPairCount W_S (syrPrefixRes p hp2 b b) := by
    unfold offDiagPairCount
    refine Finset.sum_congr rfl fun u _ => by
      congr 1; ext v; simp [addProj_syrPrefixRes]
  have hNf_eq : offDiagPairCount W_S (syrPrefixRes p hp2 b (b + 1)) =
      ∑ u ∈ W_S, (W_S.erase u |>.filter fun v =>
        syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v ∧
          (p : ℤ) ∣ (((syrWordInt p u : ℤ) - (syrWordInt p v : ℤ)) / (p ^ b : ℤ))).card := by
    unfold offDiagPairCount
    refine Finset.sum_congr rfl fun u hu => by
      refine Finset.card_bij (fun v _ => v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_erase] at hv ⊢
        exact ⟨hv.1, (syrPrefixRes_sameSum_d1_eq_iff_quot_dvd hp2 b
          ((hsum u hu).trans (hsum v hv.1.2).symm)).mp hv.2⟩
      · intro _ _ _ _ h; exact h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_erase] at hv ⊢
        exact ⟨v, ⟨hv.1, (syrPrefixRes_sameSum_d1_eq_iff_quot_dvd hp2 b
          ((hsum u hu).trans (hsum v hv.1.2).symm)).mpr hv.2⟩, rfl⟩
  have hbase := carryCovRatio_uniform_d1_eq hp_fact.out.two_le W_S hc
    (syrPrefixRes p hp2 b (b + 1)) (addProj p b 1) (by rwa [hNc_eq]) hWS
  simpa only [hNc_eq, hNf_eq] using hbase

/-! ## 2. Exact `K`-Atom Support Renyi-`q` Ceiling & `(4/7, 2/7, 1/7)` Geometric-Halving Law -/

/-- Renyi-`q` excess exponent `1 + log (∑ μ^q) / ((q - 1) * d * log p)`. -/
noncomputable def renyiExcessExp {ι : Type*} [Fintype ι] (p d : ℕ) (q : ℝ) (μ : ι → ℝ) : ℝ :=
  1 + Real.log (∑ i : ι, (μ i) ^ q) / ((q - 1) * (d : ℝ) * Real.log p)

/-- **Exact `K`-atom Renyi-`q` moment floor (via Hölder / `discrete_holder_indicator`):**
for any PMF `μ` supported on `S` (`1 ≤ S.card`) and `1 < q`, `(S.card : ℝ) ^ (1 - q) ≤ ∑ i, (μ i)^q`. -/
theorem k_atom_renyi_sum_lower {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1 < q)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hsum : ∑ i : ι, μ i = 1)
    (S : Finset ι) (hsupp : ∀ i, i ∉ S → μ i = 0) (hK : 1 ≤ S.card) :
    (S.card : ℝ) ^ (1 - q) ≤ ∑ i : ι, (μ i) ^ q := by
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  set q' : ℝ := q / (q - 1)
  have hq'_pos : 0 < q' := div_pos hq_pos hq1_pos
  have hsum_S : ∑ i ∈ S, μ i = 1 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hsupp i hi
  have hhold := discrete_holder_indicator hq rfl hμ S
  rw [hsum_S] at hhold
  have hK_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_nn : 0 ≤ ∑ i : ι, (μ i) ^ q := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hμ i) q
  have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hhold hq_pos.le
  rw [Real.one_rpow,
    Real.mul_rpow (Real.rpow_nonneg hR_nn _) (Real.rpow_nonneg hK_pos.le _),
    ← Real.rpow_mul hR_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hK_pos.le] at hpow
  have hexp_mul : (1 / q') * q = q - 1 := by
    dsimp only [q']; field_simp [hq_pos.ne', hq1_pos.ne']
  rw [hexp_mul] at hpow
  have hpos_Kq : 0 < (S.card : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos hK_pos (q - 1)
  calc (S.card : ℝ) ^ (1 - q)
      = ((S.card : ℝ) ^ (q - 1))⁻¹ := by rw [← Real.rpow_neg hK_pos.le]; congr 1; ring
    _ = 1 / (S.card : ℝ) ^ (q - 1) := by rw [one_div]
    _ ≤ ∑ i : ι, (μ i) ^ q := (div_le_iff₀ hpos_Kq).mpr hpow

/-- **Exact `K`-atom support Renyi-`q` excess-exponent ceiling:**
`1 - log |S| / (d * log p) ≤ renyiExcessExp p d q μ` for `p ≥ 2`, `d ≥ 1`, `q > 1`. -/
theorem k_atom_renyiExcessExp_lower {ι : Type*} [Fintype ι] {p d : ℕ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) {q : ℝ} (hq : 1 < q)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hsum : ∑ i : ι, μ i = 1)
    (S : Finset ι) (hsupp : ∀ i, i ∉ S → μ i = 0) (hK : 1 ≤ S.card) :
    1 - Real.log (S.card : ℝ) / ((d : ℝ) * Real.log p) ≤ renyiExcessExp p d q μ := by
  have hK_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1_pos : 0 < q - 1 := by linarith
  have hden_pos : 0 < (q - 1) * (d : ℝ) * Real.log p := mul_pos (mul_pos hq1_pos hd_pos) hlogp_pos
  have hlow := k_atom_renyi_sum_lower hq hμ hsum S hsupp hK
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hK_pos (1 - q)) hlow
  rw [Real.log_rpow hK_pos] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hden_pos.le
  have hlhs : (1 - q) * Real.log (S.card : ℝ) / ((q - 1) * (d : ℝ) * Real.log p) =
      -(Real.log (S.card : ℝ) / ((d : ℝ) * Real.log p)) := by
    field_simp [hq1_pos.ne', hd_pos.ne', hlogp_pos.ne']; ring
  unfold renyiExcessExp
  linarith

/-- For any fixed support size `K` and prime `p ≥ 2`, the `K`-atom ceiling converges to `1`
as `d → ∞`. -/
theorem renyiExcessExp_fixed_support_tendsto_one {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    Tendsto (fun d : ℕ => 1 - Real.log (K : ℝ) / ((d : ℝ) * Real.log p)) atTop (nhds 1) := by
  have hlogp_ne : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
  have hdiv : Tendsto (fun d : ℕ => (Real.log (K : ℝ) / Real.log p) / (d : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hdiv
  rw [sub_zero] at hsub
  refine hsub.congr fun d => ?_
  rw [div_div, mul_comm (Real.log p) (d : ℝ)]

/-- **Exponential support-size necessity corollary:**
if a PMF `μ` supported on `S` (`1 ≤ S.card`) satisfies `(R)` with exponent `γ`,
then `(p : ℝ) ^ ((1 - γ) * d) ≤ (S.card : ℝ)`. -/
theorem exp_support_size_necessity {ι : Type*} [Fintype ι] {p : ℕ} (hp : 2 ≤ p)
    {q γ d : ℝ} (hq : 1 < q)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hsum : ∑ i : ι, μ i = 1)
    (S : Finset ι) (hsupp : ∀ i, i ∉ S → μ i = 0) (hK : 1 ≤ S.card)
    (hR : ∑ i : ι, (μ i) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * d)) :
    (p : ℝ) ^ ((1 - γ) * d) ≤ (S.card : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1_pos : 0 < q - 1 := by linarith
  have hcomb : (S.card : ℝ) ^ (1 - q) ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * d) :=
    (k_atom_renyi_sum_lower hq hμ hsum S hsupp hK).trans hR
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hK_pos.le _) hcomb
    (show (0 : ℝ) ≤ (q - 1)⁻¹ by positivity)
  rw [← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hp_pos.le] at hpow
  have hL : (1 - q) * (q - 1)⁻¹ = -1 := by field_simp [hq1_pos.ne']; ring
  have hR_exp : -(q - 1) * (1 - γ) * d * (q - 1)⁻¹ = -((1 - γ) * d) := by
    field_simp [hq1_pos.ne']
  rw [hL, hR_exp, Real.rpow_neg_one, Real.rpow_neg hp_pos.le] at hpow
  exact (inv_le_inv₀ hK_pos (Real.rpow_pos_of_pos hp_pos _)).mp hpow

/-- General `K`-atom truncated geometric PMF `μ_k = r (1 - r)^k / (1 - (1 - r)^K)`. -/
noncomputable def geomTruncPMF (r : ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  r * (1 - r) ^ k.val / (1 - (1 - r) ^ K)

lemma geomTruncPMF_nonneg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {K : ℕ} (hK : 1 ≤ K) (k : Fin K) :
    0 ≤ geomTruncPMF r K k := by
  unfold geomTruncPMF
  have hpow_lt : (1 - r) ^ K < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  exact div_nonneg (mul_nonneg hr0.le (pow_nonneg (by linarith) _)) (by linarith)

/-- Exact normalisation of `geomTruncPMF`: `∑ k : Fin K, geomTruncPMF r K k = 1`. -/
theorem geomTruncPMF_sum_eq_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k : Fin K, geomTruncPMF r K k = 1 := by
  unfold geomTruncPMF
  rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (1 - r) ^ k)]
  have hgeom := geom_sum_eq (show 1 - r ≠ 1 by linarith) K
  have hden_ne : 1 - (1 - r) ^ K ≠ 0 := by
    have : (1 - r) ^ K < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  rw [hgeom, show 1 - r - 1 = -r by ring]
  field_simp [hr0.ne', hden_ne]; ring

/-- **Closed-form `q`-norm of the general `K`-atom truncated geometric PMF (`q > 0`).** -/
theorem geomTruncPMF_rpow_sum_eq {r q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hq : 0 < q)
    {K : ℕ} (hK : 1 ≤ K) :
    ∑ k : Fin K, (geomTruncPMF r K k) ^ q =
      (r / (1 - (1 - r) ^ K)) ^ q *
        ((1 - (1 - r) ^ (q * (K : ℝ))) / (1 - (1 - r) ^ q)) := by
  have h1mr_pos : 0 < 1 - r := by linarith
  have hden_pos : 0 < 1 - (1 - r) ^ K := by
    have : (1 - r) ^ K < 1 := pow_lt_one₀ h1mr_pos.le (by linarith) (by omega); linarith
  have hterm : ∀ k : Fin K, (geomTruncPMF r K k) ^ q =
      (r / (1 - (1 - r) ^ K)) ^ q * ((1 - r) ^ q) ^ k.val := fun k => by
    unfold geomTruncPMF
    rw [show r * (1 - r) ^ k.val / (1 - (1 - r) ^ K) =
        (r / (1 - (1 - r) ^ K)) * (1 - r) ^ k.val by ring,
      Real.mul_rpow (div_nonneg hr0.le hden_pos.le) (pow_nonneg h1mr_pos.le _),
      ← Real.rpow_natCast (1 - r) k.val, ← Real.rpow_mul h1mr_pos.le,
      mul_comm (k.val : ℝ) q, Real.rpow_mul h1mr_pos.le, Real.rpow_natCast]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k => ((1 - r) ^ q) ^ k)]
  have hlt1 : (1 - r) ^ q < 1 := Real.rpow_lt_one h1mr_pos.le (by linarith) hq
  rw [geom_sum_eq hlt1.ne K, ← Real.rpow_natCast ((1 - r) ^ q) K,
    ← Real.rpow_mul h1mr_pos.le]
  have hne : 1 - (1 - r) ^ q ≠ 0 := by linarith
  have hne' : (1 - r) ^ q - 1 ≠ 0 := by linarith
  field_simp [hne, hne']; ring

/-- Exact 3-atom geometric-halving spike PMF `(4/7, 2/7, 1/7)`. -/
noncomputable def halvingThreePMF : Fin 3 → ℝ := ![4 / 7, 2 / 7, 1 / 7]

lemma halvingThreePMF_eq_geomTruncPMF (k : Fin 3) :
    halvingThreePMF k = geomTruncPMF (1 / 2) 3 k := by
  fin_cases k <;> simp [halvingThreePMF, geomTruncPMF] <;> norm_num

lemma halvingThreePMF_nonneg (k : Fin 3) : 0 ≤ halvingThreePMF k := by
  fin_cases k <;> simp [halvingThreePMF] <;> norm_num

lemma halvingThreePMF_sum_eq_one : ∑ k : Fin 3, halvingThreePMF k = 1 := by
  rw [Fin.sum_univ_three]; simp [halvingThreePMF]; norm_num

/-- Exact `q = 2` collision sum of `(4/7, 2/7, 1/7)`: `3 / 7 > 1 / 3`. -/
theorem halvingThreePMF_renyi2_sum_eq :
    ∑ k : Fin 3, (halvingThreePMF k) ^ (2 : ℝ) = 3 / 7 ∧ (1 / 3 : ℝ) < 3 / 7 := by
  refine ⟨?_, by norm_num⟩
  rw [Fin.sum_univ_three]
  simp only [halvingThreePMF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.rpow_two]
  norm_num

/-- Exact `q = 2` Renyi excess exponent for `(4/7, 2/7, 1/7)`:
`renyiExcessExp p d 2 halvingThreePMF = 1 - log (7 / 3) / (d * log p)`. -/
theorem halvingThreePMF_renyiExcessExp_two (p d : ℕ) :
    renyiExcessExp p d 2 halvingThreePMF = 1 - Real.log (7 / 3) / ((d : ℝ) * Real.log p) := by
  unfold renyiExcessExp
  rw [halvingThreePMF_renyi2_sum_eq.1,
    show (3 / 7 : ℝ) = (7 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv,
    show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
  ring

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- Exact `q = 3/2` collision sum of `(4/7, 2/7, 1/7)`: `(9 + 2 √2) / (7 √7)`. -/
theorem halvingThreePMF_renyi32_sum_eq :
    ∑ k : Fin 3, (halvingThreePMF k) ^ (3 / 2 : ℝ) =
      (9 + 2 * Real.sqrt 2) / (7 * Real.sqrt 7) := by
  rw [Fin.sum_univ_three]
  simp only [halvingThreePMF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [rpow_three_halves_eq_mul_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 7),
    rpow_three_halves_eq_mul_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 7),
    rpow_three_halves_eq_mul_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 7),
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4) 7,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 7,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 7,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num),
    Real.sqrt_one]
  ring

/-- Strict `DE-0549` lower bound: `3 ^ (-0.82 / 2) < (9 + 2 √2) / (7 √7)`. -/
theorem halvingThreePMF_renyi32_gt :
    (3 : ℝ) ^ (-(0.82 : ℝ) / 2) < ∑ k : Fin 3, (halvingThreePMF k) ^ (3 / 2 : ℝ) := by
  rw [halvingThreePMF_renyi32_sum_eq]
  have hsqrt2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt7 : Real.sqrt 7 < (2646 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hfrac : (30 / 47 : ℝ) < (9 + 2 * Real.sqrt 2) / (7 * Real.sqrt 7) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h47_lt : (47 / 30 : ℝ) < (3 : ℝ) ^ ((0.82 : ℝ) / 2) := by
    have hlog1 : 5 * Real.log (47 / 30 : ℝ) < Real.log (19 / 2 : ℝ) := by
      have h := Real.log_lt_log (pow_pos (by norm_num) 5) (by norm_num : (47 / 30 : ℝ) ^ 5 < 19 / 2)
      rw [Real.log_pow] at h; push_cast at h; exact h
    have hlog2 : 4 * Real.log (19 / 2 : ℝ) < Real.log (8146 : ℝ) := by
      have h := Real.log_lt_log (pow_pos (by norm_num) 4) (by norm_num : (19 / 2 : ℝ) ^ 4 < 8146)
      rw [Real.log_pow] at h; push_cast at h; exact h
    have hlog3 : 5 * Real.log (8146 : ℝ) < 41 * Real.log (3 : ℝ) := by
      have h := Real.log_lt_log (pow_pos (by norm_num) 5) (by norm_num : (8146 : ℝ) ^ 5 < 3 ^ 41)
      rw [Real.log_pow, Real.log_pow] at h; push_cast at h; exact h
    have hlog' : Real.log (47 / 30 : ℝ) < ((0.82 : ℝ) / 2) * Real.log 3 := by linarith
    have hexp := Real.exp_lt_exp.mpr hlog'
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 47 / 30),
      mul_comm ((0.82 : ℝ) / 2) (Real.log 3),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)] at hexp
  have hinv : (3 : ℝ) ^ (-(0.82 : ℝ) / 2) < (30 / 47 : ℝ) := by
    rw [show -(0.82 : ℝ) / 2 = -((0.82 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    have hpos : 0 < (3 : ℝ) ^ ((0.82 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h := (inv_lt_inv₀ hpos (by norm_num : (0 : ℝ) < 47 / 30)).mpr h47_lt
    simpa [inv_div] using h
  exact hinv.trans hfrac

/-- **Exact `DE-0549` curve certificate:** for all `d ≥ 1`,
`1 - 0.82 / d < renyiExcessExp 3 d (3 / 2) halvingThreePMF`. -/
theorem halvingThreePMF_renyiExcessExp_32_gt {d : ℕ} (hd : 1 ≤ d) :
    1 - (0.82 : ℝ) / (d : ℝ) < renyiExcessExp 3 d (3 / 2) halvingThreePMF := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hden_pos : 0 < ((3 / 2 : ℝ) - 1) * (d : ℝ) * Real.log 3 := by positivity
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) halvingThreePMF_renyi32_gt
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at hlog
  have hdiv := div_lt_div_of_pos_right hlog hden_pos
  have hlhs : -(0.82 : ℝ) / 2 * Real.log 3 / (((3 / 2 : ℝ) - 1) * (d : ℝ) * Real.log 3) =
      -((0.82 : ℝ) / (d : ℝ)) := by
    field_simp [hd_pos.ne', hlog3_pos.ne']; ring
  unfold renyiExcessExp
  linarith

end CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingBase

/- APAF Bioinformatics | KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingBase.lean | Approved | 2026-12-28 -/
