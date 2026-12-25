/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanPowerScalingBase

/-!
# Krasikov-Bellman-Fekete Power Scaling Core (`#653`)

Unconditional (`0`-axiom, zero `maxHeartbeats`) exponent power-scaling inequalities for
`feketeKrasikovFloor p α * kirchhoffLamP p α` across all odd primes `p ≥ 3` and `0 < α₁ ≤ α₂`.

**Honest scope:** The endpoint consequence `rho_star_three_one_eq_one_implies_endpoint_stage_one`
is **non-strict** (`1 ≤ feketeKrasikovFloor 3 α * kirchhoffLamP 3 α` for `0 < α ≤ 1`); deriving
strict Stage-1 growth (`1 < F(α)`) for `α < 1` still requires strictness, and `ρ_*(3, 1) = 1`
itself remains open. The Collatz conjecture is not closed (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovBellmanPowerScalingCore

open Filter Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovBellmanPowerScalingBase

/-! ## 1. Fekete-Krasikov Limit Power Scaling (`0 < α₁ ≤ α₂`) -/

private lemma feketeKrasikovFloor_nonneg_loc {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) :
    0 ≤ feketeKrasikovFloor p α := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
    have hd : p ∣ 1 := by exact_mod_cast h
    exact absurd (Nat.le_of_dvd (by decide : 0 < 1) hd) (not_le.mpr hp.one_lt)
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ (1 / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one (M := M.1) hp hp_odd hc1 hα) (by positivity)
  exact (Real.rpow_nonneg (minSyracuseDensity_nonneg hp hα) _).trans (le_ciSup hbdd ⟨1, le_rfl⟩)

theorem fekete_mul_lam_rpow_lower_scaling {p : ℕ} {α₁ α₂ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα₁ : 0 < α₁) (h12 : α₁ ≤ α₂) :
    (feketeKrasikovFloor p α₂ * kirchhoffLamP p α₂) ^ (α₁ / α₂) ≤
      feketeKrasikovFloor p α₁ * kirchhoffLamP p α₁ := by
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ h12
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
    have hd : p ∣ 1 := by exact_mod_cast h
    exact absurd (Nat.le_of_dvd (by decide : 0 < 1) hd) (not_le.mpr hp.one_lt)
  have htend1 := (klBellmanRadius_iSup_and_tendsto_fekete hp hp_odd hc1 hα₁).2
  have htend2 := (klBellmanRadius_iSup_and_tendsto_fekete hp hp_odd hc1 hα₂).2
  have htend2_pow := htend2.rpow_const (p := α₁ / α₂) (Or.inr (div_pos hα₁ hα₂).le)
  exact le_of_tendsto_of_tendsto htend2_pow htend1
    (Filter.eventually_atTop.mpr ⟨1, fun B hB => klBellmanRadius_rpow_le hp hp_odd hc1 hB hα₁ h12⟩)

theorem fekete_mul_lam_rpow_inv_antitoneOn {p : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    AntitoneOn (fun α : ℝ => (feketeKrasikovFloor p α * kirchhoffLamP p α) ^ (1 / α))
      (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ h12
  have hα₁' : 0 < α₁ := hα₁
  have hα₂' : 0 < α₂ := hα₂
  have hbase := fekete_mul_lam_rpow_lower_scaling hp hp_odd hα₁' h12
  have hnn2 : 0 ≤ feketeKrasikovFloor p α₂ * kirchhoffLamP p α₂ :=
    mul_nonneg (feketeKrasikovFloor_nonneg_loc hp hp_odd hα₂') (kirchhoffLamP_pos hp hα₂').le
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hnn2 _) hbase (by positivity : (0 : ℝ) ≤ 1 / α₁)
  have hexp : (α₁ / α₂) * (1 / α₁) = 1 / α₂ := by field_simp [hα₁'.ne', hα₂'.ne']
  rwa [← Real.rpow_mul hnn2, hexp] at hraise

/-! ## 2. Non-Strict Endpoint Transfer (`p = 3`) & Principal `#653` Bundle -/

private lemma kirchhoffLamP_three_one : kirchhoffLamP 3 1 = 1 := by
  unfold kirchhoffLamP; norm_num

theorem rho_star_three_one_eq_one_implies_endpoint_stage_one
    (hrho : feketeKrasikovFloor 3 1 = 1) :
    ∀ α : ℝ, 0 < α → α ≤ 1 → 1 ≤ feketeKrasikovFloor 3 α * kirchhoffLamP 3 α := by
  intro α hα hα1
  have hsc := fekete_mul_lam_rpow_lower_scaling (p := 3) (by decide : Nat.Prime 3) (by decide)
    hα hα1
  rw [hrho, kirchhoffLamP_three_one, one_mul, Real.one_rpow] at hsc
  exact hsc

/-- **Principal `#653` Bundle (`0` Axioms, Zero `maxHeartbeats`, Honest Scope).**
Bundles unconditional power-scaling inequalities for `klCycleSum`, `klBellmanRadius`,
and `feketeKrasikovFloor p α * kirchhoffLamP p α` across all odd primes `p ≥ 3`.
**Non-strict caveat:** At `p = 3`, `ρ_*(3, 1) = 1` implies only the non-strict bound
`1 ≤ ρ_*(3, α) * λ_3(α)` for `0 < α ≤ 1`; strict Stage-1 growth (`1 < F(α)`) and
`ρ_*(3, 1) = 1` itself remain open, and `collatz_conjecture_closed = false`. -/
theorem krasikov_bellman_power_scaling_core :
    (∀ {p : ℕ} {c : ℤ} {k : ℕ} {α₁ α₂ : ℝ} {f : ℕ → ℝ},
      p.Prime → p % 2 = 1 → 2 ≤ k → 0 < α₁ → α₁ ≤ α₂ →
      (∀ u ∈ coprimeModP p (k - 1), 0 ≤ f u) → ∀ r : ℕ,
      (klCycleSum p c k α₂ f r) ^ (α₁ / α₂) ≤
        klCycleSum p c k α₁ (fun u => (f u) ^ (α₁ / α₂)) r) ∧
    (∀ {p : ℕ} {c : ℤ} {B : ℕ} {α₁ α₂ : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α₁ → α₁ ≤ α₂ →
      (klBellmanRadius p c B α₂) ^ (α₁ / α₂) ≤ klBellmanRadius p c B α₁) ∧
    (∀ {p : ℕ} {α₁ α₂ : ℝ},
      p.Prime → p % 2 = 1 → 0 < α₁ → α₁ ≤ α₂ →
      (feketeKrasikovFloor p α₂ * kirchhoffLamP p α₂) ^ (α₁ / α₂) ≤
        feketeKrasikovFloor p α₁ * kirchhoffLamP p α₁) ∧
    (∀ {p : ℕ}, p.Prime → p % 2 = 1 →
      AntitoneOn (fun α : ℝ => (feketeKrasikovFloor p α * kirchhoffLamP p α) ^ (1 / α))
        (Set.Ioi 0)) ∧
    (feketeKrasikovFloor 3 1 = 1 →
      ∀ α : ℝ, 0 < α → α ≤ 1 → 1 ≤ feketeKrasikovFloor 3 α * kirchhoffLamP 3 α) :=
  ⟨fun hp hp_odd hk hα₁ h12 hf r => klCycleSum_rpow_le hp hp_odd hk hα₁ h12 hf r,
   fun hp hp_odd hc hB hα₁ h12 => klBellmanRadius_rpow_le hp hp_odd hc hB hα₁ h12,
   fun hp hp_odd hα₁ h12 => fekete_mul_lam_rpow_lower_scaling hp hp_odd hα₁ h12,
   fun hp hp_odd => fekete_mul_lam_rpow_inv_antitoneOn hp hp_odd,
   fun hrho => rho_star_three_one_eq_one_implies_endpoint_stage_one hrho⟩

end CollatzAnalytic.KrasikovBellmanPowerScalingCore

/- APAF Bioinformatics | KrasikovBellmanPowerScalingCore.lean | Approved | 2026-12-25 -/
