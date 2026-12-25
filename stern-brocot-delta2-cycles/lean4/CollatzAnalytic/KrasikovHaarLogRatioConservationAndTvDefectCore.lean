/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovHaarLogRatioConservationBase
import CollatzAnalytic.KrasikovFeketeSpectralCollapseCore
import CollatzAnalytic.SeedInvariantKrasikovCert

/-!
# TV-to-Bellman Gap Bridge, `log(4/p)` Sign Flip, & `α = 81/100` Prime Cutoff (`#656` Core)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems building on `#656` Base:

1. `finite_level_tv_non_singular_implies_strict_bellman_gap`: plugs
   `tv_non_singular_implies_rpowDefectPhi_floor` into `#655`'s
   `finite_level_subeigen_policy_defect_le` to derive an explicit `B`- and `v`-independent
   strict Bellman gap for every TV-non-singular eigenmeasure (`TV(σ, μ_Haar) ≤ 1 - δ`).
2. `hasDerivAt_log_kirchhoffLamP` and `neg_deriv_log_kirchhoffLamP_at_one_sign_dichotomy`:
   exact derivative `-(log λ_p)'(1) = log(4 / p)`, strictly positive iff `p = 3` among odd primes.
3. `p3_unconditional_gt_one_at_81_100_vs_prime_ge5_cutoff`: unconditional separation at
   `α = 81 / 100`: `1 < F_3(81 / 100)` via `#646` (`cert_k9_row_all_and_lam_pos`) contrasted
   with `λ_p(81 / 100) < 1` and `F_p(81 / 100) < 1` for **all** odd primes `p ≥ 5` via exact
   integer brackets `50 ^ 10 < 21 * 37 ^ 10`, `21 ^ 10 < 5 ^ 19`, and `87 ^ 5 < 2 ^ 4 * 50 ^ 5`.
4. Principal declaration `#656`: `krasikov_haar_log_ratio_conservation_and_tv_defect_core`.
-/

namespace CollatzAnalytic.KrasikovHaarLogRatioConservationAndTvDefectCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovFiniteLevelStrictGapBase
open CollatzAnalytic.KrasikovHaarLogRatioConservationBase
open CollatzAnalytic.KrasikovFeketeSpectralCollapseCore
open CollatzAnalytic.SeedInvariantBackwardTree

/-! ## 1. TV-Non-Singular Sub-Eigenmeasure → Strict `#655` Bellman Gap -/

/-- **Explicit TV-to-Bellman Gap Bridge (`0` Axioms, Independent of `B` and `v`):**
If `σ(u) = ν B u * v u ^ (α₁ / α₂) / Z_B` satisfies `TV(σ, μ_Haar) ≤ 1 - δ` (`0 < δ ≤ 1`),
`finiteLevelPolicyGap ≥ 0`, and `(ν, μ₁)` is a Farkas sub-eigenmeasure (`#645`), then
`μ₂ ^ (α₁ / α₂) ≤ μ₁ * (1 - (δ / 2) * ψ_t(1 / (2^(2 p α₂ / δ) - 1)))`. -/
theorem finite_level_tv_non_singular_implies_strict_bellman_gap
    {p B : ℕ} {c : ℤ} {α₁ α₂ μ₁ μ₂ δ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα₁ : 0 < α₁) (h12 : α₁ < α₂) (hμ₁ : 0 ≤ μ₁)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u)
    (hν_nn : ∀ u ∈ coprimeModP p B, 0 ≤ ν B u)
    (hZ_pos : 0 < finiteLevelWeightSum p B (α₁ / α₂) ν v)
    (hproj : ∀ u ∈ coprimeModP p B,
      ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), ν (B + 1) r = ν B u)
    (hsub : ∀ u ∈ coprimeModP p B,
      ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u ≤ μ₁ * ν B u)
    (hpol_nn : 0 ≤ finiteLevelPolicyGap p c B α₂ (α₁ / α₂) μ₂ ν v)
    (hTV : finsetTVHaar (coprimeModP p B)
      (fun u => ν B u * (v u) ^ (α₁ / α₂) / finiteLevelWeightSum p B (α₁ / α₂) ν v) ≤ 1 - δ) :
    μ₂ ^ (α₁ / α₂) ≤
      μ₁ * (1 - (δ / 2) * rpowDefectPhi (α₁ / α₂) (((2 : ℝ) ^ (2 * (p : ℝ) * α₂ / δ) - 1)⁻¹)) := by
  have hα₂ : 0 < α₂ := hα₁.trans h12
  set t : ℝ := α₁ / α₂
  set Z : ℝ := finiteLevelWeightSum p B t ν v
  set σ : ℕ → ℝ := fun u => ν B u * (v u) ^ t / Z
  have hσ_nn : ∀ u ∈ coprimeModP p B, 0 ≤ σ u := fun u hu =>
    div_nonneg (mul_nonneg (hν_nn u hu) (Real.rpow_nonneg (hv_pos u hu).le _)) hZ_pos.le
  have hσ_sum : ∑ u ∈ coprimeModP p B, σ u = 1 := by
    dsimp [σ]; rw [← Finset.sum_div]; exact div_self hZ_pos.ne'
  have hfloor := tv_non_singular_implies_rpowDefectPhi_floor (c := c) (v := v)
    hp hp_odd hc hB hα₂ (div_pos hα₁ hα₂) ((div_lt_one hα₂).mpr h12) hδ0 hδ1 hv_pos hσ_nn hσ_sum hTV
  have hdef_lb : (δ / 2) * rpowDefectPhi t (((2 : ℝ) ^ (2 * (p : ℝ) * α₂ / δ) - 1)⁻¹) * Z ≤
      finiteLevelDefectGap p c B α₂ t ν v := by
    have hmul := mul_le_mul_of_nonneg_right hfloor hZ_pos.le
    refine hmul.trans_eq ?_
    rw [Finset.sum_mul]; unfold finiteLevelDefectGap
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp [σ, klChildRatio, t]; field_simp [hZ_pos.ne']
  have hmaster := finite_level_subeigen_policy_defect_le (ν := ν) (v := v) (μ₁ := μ₁) (μ₂ := μ₂)
    hp hp_odd hc hB hα₁ h12 hv_pos hproj hsub
  have hgap_z : μ₁ * ((δ / 2) * rpowDefectPhi t (((2 : ℝ) ^ (2 * (p : ℝ) * α₂ / δ) - 1)⁻¹) * Z) ≤
      (μ₁ - μ₂ ^ t) * Z := by
    have := mul_le_mul_of_nonneg_left hdef_lb hμ₁
    linarith [hmaster, hpol_nn, this]
  have hdiv := (mul_le_mul_iff_left₀ hZ_pos).mp (by linarith [hgap_z] :
    μ₂ ^ t * Z ≤ μ₁ * (1 - (δ / 2) * rpowDefectPhi t (((2 : ℝ) ^ (2 * (p : ℝ) * α₂ / δ) - 1)⁻¹)) * Z)
  exact hdiv

/-! ## 2. Exact Derivative Sign Flip `-(log λ_p)'(1) = log(4 / p)` -/

/-- Exact derivative of `s ↦ log (kirchhoffLamP p s)` for every prime `p` and `s > 0`. -/
theorem hasDerivAt_log_kirchhoffLamP {p : ℕ} {s : ℝ} (hp : p.Prime) (hs : 0 < s) :
    HasDerivAt (fun x : ℝ => Real.log (kirchhoffLamP p x))
      (Real.log (p : ℝ) - (2 : ℝ) ^ s * Real.log 2 / ((2 : ℝ) ^ s - 1)) s := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2s_gt1 : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
  have hden_pos : 0 < (2 : ℝ) ^ s - 1 := sub_pos.mpr h2s_gt1
  have hnum : HasDerivAt (fun x : ℝ => (p : ℝ) ^ (x - 1)) ((p : ℝ) ^ (s - 1) * Real.log (p : ℝ)) s := by
    have h1 := ((hasDerivAt_id s).sub_const 1).const_rpow hp_pos
    simpa [one_mul, mul_comm] using h1
  have hden : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x - 1) ((2 : ℝ) ^ s * Real.log 2) s := by
    have h1 := (hasDerivAt_id s).const_rpow (by norm_num : (0 : ℝ) < 2)
    simpa [one_mul, mul_comm] using h1.sub_const 1
  have hlam : HasDerivAt (kirchhoffLamP p)
      (((p : ℝ) ^ (s - 1) * Real.log (p : ℝ) * ((2 : ℝ) ^ s - 1) -
        (p : ℝ) ^ (s - 1) * ((2 : ℝ) ^ s * Real.log 2)) / ((2 : ℝ) ^ s - 1) ^ 2) s :=
    hnum.div hden hden_pos.ne'
  have hlam_pos : 0 < kirchhoffLamP p s := kirchhoffLamP_pos hp hs
  exact (hlam.log hlam_pos.ne').congr_deriv (by
    unfold kirchhoffLamP
    have hpp : (p : ℝ) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
    field_simp [hpp, hden_pos.ne'])

/-- Exact sign flip at `s = 1`: `-(log λ_p)'(1) = log(4 / p)`, strictly positive iff `p = 3`. -/
theorem neg_deriv_log_kirchhoffLamP_at_one_sign_dichotomy {p : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    -(deriv (fun x : ℝ => Real.log (kirchhoffLamP p x)) 1) = Real.log (4 / (p : ℝ)) ∧
    (0 < -(deriv (fun x : ℝ => Real.log (kirchhoffLamP p x)) 1) ↔ p = 3) ∧
    (5 ≤ p → -(deriv (fun x : ℝ => Real.log (kirchhoffLamP p x)) 1) < 0) := by
  have hd := (hasDerivAt_log_kirchhoffLamP hp (by norm_num : (0 : ℝ) < 1)).deriv
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have heq : -(deriv (fun x : ℝ => Real.log (kirchhoffLamP p x)) 1) = Real.log (4 / (p : ℝ)) := by
    rw [hd, Real.rpow_one, Real.log_div (by norm_num) hp_pos.ne']
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [h4]; norm_num
  have hiff : 0 < -(deriv (fun x : ℝ => Real.log (kirchhoffLamP p x)) 1) ↔ p = 3 := by
    rw [heq]
    constructor
    · intro hpos
      have hgt : (1 : ℝ) < 4 / (p : ℝ) := (Real.log_pos_iff (div_nonneg (by norm_num) hp_pos.le)).mp hpos
      have hlt4 : (p : ℝ) < 4 := by rwa [one_lt_div hp_pos] at hgt
      have hlt4n : p < 4 := by exact_mod_cast hlt4
      have := hp.two_le; omega
    · rintro rfl; exact Real.log_pos (by norm_num)
  have hge5 : 5 ≤ p → -(deriv (fun x : ℝ => Real.log (kirchhoffLamP p x)) 1) < 0 := fun hp5 => by
    rw [heq]
    have hlt1 : (4 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one hp_pos]; exact_mod_cast (by omega : 4 < p)
    exact Real.log_neg (div_pos (by norm_num) hp_pos) hlt1
  exact ⟨heq, hiff, hge5⟩

/-! ## 3. Unconditional `α = 81 / 100` Prime Cutoff (`p = 3` vs. `p ≥ 5`) -/

/-- **Unconditional `α = 81 / 100` Separation (`0` Axioms):**
`1 < F_3(81 / 100)` via `#646`, contrasted with `λ_p(81 / 100) < 1` and `F_p(81 / 100) < 1`
for **every** odd prime `p ≥ 5` via exact integer brackets. -/
theorem p3_unconditional_gt_one_at_81_100_vs_prime_ge5_cutoff :
    1 < feketeKrasikovFloor 3 ((81 : ℝ) / 100) * kirchhoffLamP 3 ((81 : ℝ) / 100) ∧
    (∀ {p : ℕ}, p.Prime → 5 ≤ p →
      kirchhoffLamP p ((81 : ℝ) / 100) < 1 ∧
      feketeKrasikovFloor p ((81 : ℝ) / 100) * kirchhoffLamP p ((81 : ℝ) / 100) < 1) := by
  have hp3 : 1 < feketeKrasikovFloor 3 ((81 : ℝ) / 100) * kirchhoffLamP 3 ((81 : ℝ) / 100) := by
    have hfeas : KrasikovDualFeasible 3 1 9 ((81 : ℝ) / 100) := by
      obtain ⟨lamTree, muTree, hrow, hlam_pos⟩ := cert_k9_row_all_and_lam_pos
      exact (seed_dual_lp_row_all_implies_tmin_subinvariant
        9 1000000 570381 1388781 81 100 lamTree muTree
        (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num)
        (fun r hr => (hrow r hr).2) hlam_pos).1
    have h4way := krasikov_exists_level_iff_zero_lp_and_fekete (p := 3) (c := 1) (α := (81 : ℝ) / 100)
      (by decide) (by decide) (by decide) (by norm_num)
    exact h4way.2.2.mp (h4way.2.1.mp (h4way.1.mp ⟨9, by decide, hfeas⟩))
  -- Compact exact integer brackets (zero `maxRecDepth`):
  -- (1) `50^10 < 21 * 37^10` & `21^10 < 5^19` => `5^(-19/100) < 37/50`.
  -- (2) `87^5 < 16 * 50^5` => `87/50 < 2^(4/5) < 2^(81/100)` => `37/50 < 2^(81/100) - 1`.
  have h5_lt : (5 : ℝ) ^ (-(19 : ℝ) / 100) < (37 : ℝ) / 50 := by
    have ha : ((50 : ℝ) / 37) ^ (10 : ℕ) < (21 : ℝ) := by
      rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (37 : ℝ) ^ (10 : ℕ))]
      exact_mod_cast (by norm_num : (50 : ℕ) ^ 10 < 21 * 37 ^ 10)
    have hb : (21 : ℝ) ^ (10 : ℕ) < (5 : ℝ) ^ (19 : ℕ) := by
      exact_mod_cast (by norm_num : (21 : ℕ) ^ 10 < 5 ^ 19)
    have h1a : (50 : ℝ) / 37 < (21 : ℝ) ^ ((1 : ℝ) / 10) := by
      have hr : (((50 : ℝ) / 37) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) < (21 : ℝ) ^ ((1 : ℝ) / 10) :=
        Real.rpow_lt_rpow (by positivity) ha (by norm_num)
      rwa [← Real.rpow_natCast ((50 : ℝ) / 37) 10, ← Real.rpow_mul (by norm_num),
           show ((10 : ℕ) : ℝ) * ((1 : ℝ) / 10) = 1 by norm_num, Real.rpow_one] at hr
    have h1b : (21 : ℝ) ^ ((1 : ℝ) / 10) < (5 : ℝ) ^ ((19 : ℝ) / 100) := by
      have hr : ((21 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 100) < ((5 : ℝ) ^ (19 : ℕ)) ^ ((1 : ℝ) / 100) :=
        Real.rpow_lt_rpow (by positivity) hb (by norm_num)
      rwa [← Real.rpow_natCast (21 : ℝ) 10, ← Real.rpow_natCast (5 : ℝ) 19,
           ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
           show ((10 : ℕ) : ℝ) * ((1 : ℝ) / 100) = (1 : ℝ) / 10 by norm_num,
           show ((19 : ℕ) : ℝ) * ((1 : ℝ) / 100) = (19 : ℝ) / 100 by norm_num] at hr
    have h2 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (50 : ℝ) / 37) (h1a.trans h1b)
    rw [← Real.rpow_neg (by norm_num)] at h2
    have h3 : -((19 : ℝ) / 100) = -(19 : ℝ) / 100 := by ring
    rw [h3] at h2; norm_num at h2 ⊢; exact h2
  have h2_gt : (37 : ℝ) / 50 < (2 : ℝ) ^ ((81 : ℝ) / 100) - 1 := by
    have ha : ((87 : ℝ) / 50) ^ (5 : ℕ) < (2 : ℝ) ^ (4 : ℕ) := by
      rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (50 : ℝ) ^ (5 : ℕ))]
      exact_mod_cast (by norm_num : (87 : ℕ) ^ 5 < 2 ^ 4 * 50 ^ 5)
    have h80 : (87 : ℝ) / 50 < (2 : ℝ) ^ ((4 : ℝ) / 5) := by
      have hr : (((87 : ℝ) / 50) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) < ((2 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 5) :=
        Real.rpow_lt_rpow (by positivity) ha (by norm_num)
      rwa [← Real.rpow_natCast ((87 : ℝ) / 50) 5, ← Real.rpow_natCast (2 : ℝ) 4,
           ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
           show ((5 : ℕ) : ℝ) * ((1 : ℝ) / 5) = 1 by norm_num, Real.rpow_one,
           show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 5) = (4 : ℝ) / 5 by norm_num] at hr
    have h81 : (2 : ℝ) ^ ((4 : ℝ) / 5) < (2 : ℝ) ^ ((81 : ℝ) / 100) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    linarith [h80, h81]
  refine ⟨hp3, fun {p} hp hp5 => ?_⟩
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp_ge5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hlam_lt : kirchhoffLamP p ((81 : ℝ) / 100) < 1 := by
    unfold kirchhoffLamP
    have hden_pos : 0 < (2 : ℝ) ^ ((81 : ℝ) / 100) - 1 := by linarith
    rw [div_lt_one hden_pos]
    have hexp : (81 : ℝ) / 100 - 1 = -(19 : ℝ) / 100 := by norm_num
    rw [hexp]
    have hanti : (p : ℝ) ^ (-(19 : ℝ) / 100) ≤ (5 : ℝ) ^ (-(19 : ℝ) / 100) := by
      rw [show -(19 : ℝ) / 100 = -((19 : ℝ) / 100) by ring,
          Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) hp_ge5 (by norm_num))
    linarith [hanti, h5_lt, h2_gt]
  have hfk_le1 : feketeKrasikovFloor p ((81 : ℝ) / 100) ≤ 1 :=
    ciSup_le fun M => Real.rpow_le_one
      (minSyracuseDensity_nonneg hp (by norm_num))
      (minSyracuseDensity_le_one hp hp_odd (by
        intro h; have hp2 := hp.two_le; have := Int.le_of_dvd (by norm_num) h; omega) (by norm_num))
      (by positivity)
  have hprod_lt : feketeKrasikovFloor p ((81 : ℝ) / 100) * kirchhoffLamP p ((81 : ℝ) / 100) < 1 := by
    have hlam_pos := kirchhoffLamP_pos hp (by norm_num : (0 : ℝ) < 81 / 100)
    calc feketeKrasikovFloor p ((81 : ℝ) / 100) * kirchhoffLamP p ((81 : ℝ) / 100)
        ≤ 1 * kirchhoffLamP p ((81 : ℝ) / 100) := mul_le_mul_of_nonneg_right hfk_le1 hlam_pos.le
      _ < 1 := by linarith
  exact ⟨hlam_lt, hprod_lt⟩

/-! ## 4. Principal Declaration `#656` -/

/-- **Principal Declaration `#656` (`krasikov_haar_log_ratio_conservation_and_tv_defect_core`):**
Unconditional (`0` axioms; zero `maxHeartbeats`; `collatz_conjecture_closed = false`) bundle:
(1) exact `v`- and `B`-independent Haar log-ratio conservation `= p * α * log 2` (and universal
    `≤ p * α * log 2` for all odd primes including dead-coset primes),
(2) universal Jensen mean lower bound `1 / (2^(p α) - 1) ≤ mean_u R(u)`,
(3) explicit TV-to-defect floor bridging TV-non-singular eigenmeasures to `#655` strict Bellman gaps,
(4) exact derivative sign flip `-(log λ_p)'(1) = log(4 / p)` (positive iff `p = 3`), and
(5) unconditional `α = 81 / 100` cutoff separating `p = 3` from all odd primes `p ≥ 5`. -/
theorem krasikov_haar_log_ratio_conservation_and_tv_defect_core :
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) → 1 ≤ B → 0 < α →
      (∀ u ∈ coprimeModP p B, 0 < v u) →
      ((coprimeModP p B).card : ℝ)⁻¹ *
        ∑ u ∈ coprimeModP p B, Real.log (1 + (klChildRatio p c B α v u)⁻¹) =
        (p : ℝ) * α * Real.log 2) ∧
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      (∀ u ∈ coprimeModP p B, 0 < v u) →
      ((2 : ℝ) ^ ((p : ℝ) * α) - 1)⁻¹ ≤
        ((coprimeModP p B).card : ℝ)⁻¹ * ∑ u ∈ coprimeModP p B, klChildRatio p c B α v u) ∧
    (∀ {p B : ℕ} {c : ℤ} {α₁ α₂ μ₁ μ₂ δ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α₁ → α₁ < α₂ →
      0 ≤ μ₁ → 0 < δ → δ ≤ 1 →
      (∀ u ∈ coprimeModP p B, 0 < v u) →
      (∀ u ∈ coprimeModP p B, 0 ≤ ν B u) →
      0 < finiteLevelWeightSum p B (α₁ / α₂) ν v →
      (∀ u ∈ coprimeModP p B,
        ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), ν (B + 1) r = ν B u) →
      (∀ u ∈ coprimeModP p B,
        ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u ≤ μ₁ * ν B u) →
      0 ≤ finiteLevelPolicyGap p c B α₂ (α₁ / α₂) μ₂ ν v →
      finsetTVHaar (coprimeModP p B)
        (fun u => ν B u * (v u) ^ (α₁ / α₂) / finiteLevelWeightSum p B (α₁ / α₂) ν v) ≤ 1 - δ →
      μ₂ ^ (α₁ / α₂) ≤
        μ₁ * (1 - (δ / 2) * rpowDefectPhi (α₁ / α₂) (((2 : ℝ) ^ (2 * (p : ℝ) * α₂ / δ) - 1)⁻¹))) ∧
    (∀ {p : ℕ}, p.Prime → p % 2 = 1 →
      -(deriv (fun x : ℝ => Real.log (kirchhoffLamP p x)) 1) = Real.log (4 / (p : ℝ)) ∧
      (0 < -(deriv (fun x : ℝ => Real.log (kirchhoffLamP p x)) 1) ↔ p = 3) ∧
      (5 ≤ p → -(deriv (fun x : ℝ => Real.log (kirchhoffLamP p x)) 1) < 0)) ∧
    (1 < feketeKrasikovFloor 3 ((81 : ℝ) / 100) * kirchhoffLamP 3 ((81 : ℝ) / 100) ∧
      (∀ {p : ℕ}, p.Prime → 5 ≤ p →
        kirchhoffLamP p ((81 : ℝ) / 100) < 1 ∧
        feketeKrasikovFloor p ((81 : ℝ) / 100) * kirchhoffLamP p ((81 : ℝ) / 100) < 1)) :=
  ⟨fun hp ho hc hord hB hα hv =>
     klCycleSum_haar_log_one_add_inv_ratio_eq hp ho hc hord hB hα hv,
   fun hp ho hc hB hα hv =>
     klCycleSum_haar_ratio_jensen_mean_lower hp ho hc hB hα hv,
   fun hp ho hc hB hα₁ h12 hμ₁ hδ0 hδ1 hv hν hZ hpr hsub hpol hTV =>
     finite_level_tv_non_singular_implies_strict_bellman_gap
       hp ho hc hB hα₁ h12 hμ₁ hδ0 hδ1 hv hν hZ hpr hsub hpol hTV,
   fun hp ho => neg_deriv_log_kirchhoffLamP_at_one_sign_dichotomy hp ho,
   p3_unconditional_gt_one_at_81_100_vs_prime_ge5_cutoff⟩

end

end CollatzAnalytic.KrasikovHaarLogRatioConservationAndTvDefectCore

/- APAF Bioinformatics | KrasikovHaarLogRatioConservationAndTvDefectCore.lean | Approved | 2026-12-25 -/
