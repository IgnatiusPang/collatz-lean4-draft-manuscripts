/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore
import CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase

/-!
# Subexponential and Polynomial Minimum to `Q1` Bridge (`SB #676`)

Unconditional Side-A bridge (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hubs;
pure `Finset`) formalising the `ApprovedForLean` specification
`PolyMinImpliesFeketeFloorOneBridge` from Wave 4 Round 21 directly on `#668`--`#671` primitives:

1. **Seed sandwich (`statSeedModP_le_card`, `statSyracuseDensity_le_card_mul_norm`):**
   Every odd prime `p`, `p ∤ c`, `α > 0` satisfies
   `statSyracuseDensity p c α M r ≤ (coprimeModP p 1).card * normalizedSyracuseDensity p c α M r`
   (tightened to `[2/3, 4/3]` on `p = 3, α = 1` via `#669` `statSyracuseDensity_three_one_seed_bounds`).
2. **Subexponential minimum `⇒ Q1` (`eventually_subexp_min_norm_implies_fekete_floor_one`,
   `eventually_subexp_min_stat_implies_fekete_floor_one`, `subexp_exp_min_stat_implies_fekete_floor_one`,
   and `#668` negative-moment cross-check `poly_min_stat_implies_negMoment_bound`).**
3. **Polynomial and stretched-exponential specialisations (`poly_rpow_one_div_tendsto_one`,
   `poly_min_norm_implies_fekete_floor_one`, `poly_min_stat_implies_fekete_floor_one`,
   `stretched_exp_min_stat_implies_fekete_floor_one`).**
4. **Sharpness, converse, and falsifiers (`fekete_floor_one_iff_eventually_subexp_min_norm`,
   `fekete_floor_one_iff_eventually_subexp_min_stat`, `p7_no_eventually_subexp_min_stat`,
   and `p3_one_seed_sandwich_and_pos_nonvacuous`).**

Scope note: this module proves the implication `SubexpMin ⇒ Q1` (and `PolyMin ⇒ Q1`); it does
**not** prove the `SubexpMin` or `PolyMin` hypothesis for any `(p, α)`, and `collatz_conjecture_closed = false`.
-/

namespace CollatzAnalytic.KrasikovSubexpMinToQ1Bridge

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase

/-! ## 1. Elementary Helpers & Uniform Seed Upper Bound -/

private lemma feketeFloor_le_one_of_odd_prime {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) :
    feketeKrasikovFloor p α ≤ 1 := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  unfold feketeKrasikovFloor
  exact ciSup_le fun M =>
    Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd hc1 hα)
      (div_nonneg zero_le_one (Nat.cast_nonneg _))

private lemma bddAbove_minSyracuse_root {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) :
    BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  refine ⟨1, ?_⟩
  rintro _ ⟨M, rfl⟩
  exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
    (minSyracuseDensity_le_one hp hp_odd hc1 hα)
    (div_nonneg zero_le_one (Nat.cast_nonneg _))

/-- Universal seed upper bound `statSeedModP p c α u ≤ (coprimeModP p 1).card`. -/
lemma statSeedModP_le_card {p u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hu : u ∈ coprimeModP p 1) :
    statSeedModP p c α u ≤ ((coprimeModP p 1).card : ℝ) := by
  calc statSeedModP p c α u
      ≤ ∑ v ∈ coprimeModP p 1, statSeedModP p c α v :=
        Finset.single_le_sum (fun v hv => statSeedModP_nonneg hp hα hv) hu
    _ = ((coprimeModP p 1).card : ℝ) := statSeedModP_sum_eq hp hp_odd hc hα

/-- Universal uniform upper comparison `statSyracuseDensity ≤ (p - 1) * normalizedSyracuseDensity`. -/
theorem statSyracuseDensity_le_card_mul_norm {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M)) :
    statSyracuseDensity p c α M r ≤
      ((coprimeModP p 1).card : ℝ) * normalizedSyracuseDensity p c α M r :=
  (statSyracuseDensity_uniform_equiv (c := c) (c_lo := 0)
    (c_hi := ((coprimeModP p 1).card : ℝ)) hp hα
    (fun u hu => ⟨statSeedModP_nonneg hp hα hu, statSeedModP_le_card hp hp_odd hc hα hu⟩)
    M r hr).2

lemma const_rpow_one_div_tendsto_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun M : ℕ => c ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
  have h := (Real.continuousAt_const_rpow hc.ne').tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  simpa only [Function.comp_def, Real.rpow_zero] using h

lemma exp_neg_sublinear_one_div_tendsto_one {g : ℕ → ℝ}
    (hg : Tendsto (fun M : ℕ => g M / (M : ℝ)) atTop (nhds 0)) :
    Tendsto (fun M : ℕ => (Real.exp (-g M)) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
  have heq : (fun M : ℕ => (Real.exp (-g M)) ^ ((1 : ℝ) / (M : ℝ))) =
      fun M : ℕ => Real.exp (-(g M / (M : ℝ))) := funext fun M => by
    rw [← Real.exp_mul]; congr 1; ring
  rw [heq]
  simpa only [Function.comp_def, neg_zero, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hg.neg

/-- Exact `1/M`-th root limit for every positive polynomial floor `c * M^{-β}`. -/
lemma poly_rpow_one_div_tendsto_one {c β : ℝ} (hc : 0 < c) :
    Tendsto (fun M : ℕ => (c * (M : ℝ) ^ (-β)) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
  have hlogM : Tendsto (fun M : ℕ => Real.log (M : ℝ) / (M : ℝ)) atTop (nhds 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop).congr fun M => by simp
  have h1 : Tendsto (fun M : ℕ => Real.log c / (M : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have harg : Tendsto (fun M : ℕ => Real.log c / (M : ℝ) - β * (Real.log (M : ℝ) / (M : ℝ))) atTop (nhds 0) := by
    simpa using h1.sub (hlogM.const_mul β)
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp harg
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hb_pos : 0 < c * (M : ℝ) ^ (-β) := mul_pos hc (Real.rpow_pos_of_pos hM_pos _)
  dsimp only [Function.comp_def]
  rw [Real.rpow_def_of_pos hb_pos, Real.log_mul hc.ne' (Real.rpow_pos_of_pos hM_pos _).ne',
      Real.log_rpow hM_pos]
  congr 1; ring

/-- Exact `1/M`-th root limit for every stretched-exponential floor `c * exp(-κ * M^γ)` (`γ < 1`). -/
lemma stretched_exp_one_div_tendsto_one {c κ γ : ℝ} (hc : 0 < c) (hγ : γ < 1) :
    Tendsto (fun M : ℕ => (c * Real.exp (-κ * (M : ℝ) ^ γ)) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
  have hpow : Tendsto (fun M : ℕ => (M : ℝ) ^ (γ - 1)) atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop).congr fun M => by
      dsimp only [Function.comp_def]; congr 1; ring
  have hlog : Tendsto (fun M : ℕ => (κ * (M : ℝ) ^ γ) / (M : ℝ)) atTop (nhds 0) := by
    have hmul := hpow.const_mul κ
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [mul_div_assoc, show (M : ℝ) ^ γ / (M : ℝ) = (M : ℝ) ^ (γ - 1) by
      rw [Real.rpow_sub hM_pos, Real.rpow_one]]
  have h2 := (const_rpow_one_div_tendsto_one hc).mul (exp_neg_sublinear_one_div_tendsto_one hlog)
  rw [mul_one] at h2
  refine h2.congr fun M => ?_
  rw [Real.mul_rpow hc.le (Real.exp_pos _).le, neg_mul]

/-! ## 2. Subexponential Minimum `⇒ Q1` Bridges -/

/-- **Eventual `SubexpMin ⇒ Q1` (`normalizedSyracuseDensity`):**
If `f M > 0` eventually, `(f M)^{1/M} → 1`, and `f M ≤ h_M(r)` eventually on `coprimeModP p (1 + M)`,
then `feketeKrasikovFloor p α = 1`. -/
theorem eventually_subexp_min_norm_implies_fekete_floor_one {p : ℕ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1))
    (hf_le : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
      f M ≤ normalizedSyracuseDensity p 1 α M r) :
    feketeKrasikovFloor p α = 1 := by
  have hle1 := feketeFloor_le_one_of_odd_prime hp hp_odd hα
  have hbdd := bddAbove_minSyracuse_root hp hp_odd hα
  have hge1 : 1 ≤ feketeKrasikovFloor p α := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hgt_ev : ∀ᶠ M : ℕ in atTop, 1 - ε < (f M) ^ ((1 : ℝ) / (M : ℝ)) :=
      hf_lim.eventually (lt_mem_nhds (by linarith))
    obtain ⟨M, hM1, hposM, hgtM, hleM⟩ :=
      ((eventually_ge_atTop 1).and (hf_pos.and (hgt_ev.and hf_le))).exists
    have hmin_ge : f M ≤ minSyracuseDensity p 1 α M := by
      rw [minSyracuseDensity_eq_inf' hp]
      exact Finset.le_inf' _ _ hleM
    have hroot_le : (f M) ^ ((1 : ℝ) / (M : ℝ)) ≤ feketeKrasikovFloor p α :=
      (Real.rpow_le_rpow hposM.le hmin_ge (div_nonneg zero_le_one (Nat.cast_nonneg M))).trans
        (le_ciSup hbdd ⟨M, hM1⟩)
    linarith
  exact le_antisymm hle1 hge1

/-- **Eventual `SubexpMin ⇒ Q1` (`statSyracuseDensity`):**
If `f M > 0` eventually, `(f M)^{1/M} → 1`, and `f M ≤ H_M(r)` eventually on `coprimeModP p (1 + M)`,
then `feketeKrasikovFloor p α = 1`. -/
theorem eventually_subexp_min_stat_implies_fekete_floor_one {p : ℕ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1))
    (hf_le : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
      f M ≤ statSyracuseDensity p 1 α M r) :
    feketeKrasikovFloor p α = 1 := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  set c_hi : ℝ := ((coprimeModP p 1).card : ℝ)
  have hchi_pos : 0 < c_hi := Nat.cast_pos.mpr (coprimeModP_nonempty hp le_rfl).card_pos
  have hf'_pos : ∀ᶠ M : ℕ in atTop, 0 < f M / c_hi :=
    hf_pos.mono fun M hM => div_pos hM hchi_pos
  have hf'_lim : Tendsto (fun M : ℕ => (f M / c_hi) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
    have hdiv := hf_lim.div (const_rpow_one_div_tendsto_one hchi_pos) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' (hf_pos.mono fun M hM => ?_)
    exact (Real.div_rpow hM.le hchi_pos.le _).symm
  have hf'_le : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
      f M / c_hi ≤ normalizedSyracuseDensity p 1 α M r :=
    hf_le.mono fun M hM r hr => by
      have hup := statSyracuseDensity_le_card_mul_norm hp hp_odd hc1 hα hr
      exact (div_le_iff₀' hchi_pos).mpr ((hM r hr).trans hup)
  exact eventually_subexp_min_norm_implies_fekete_floor_one hp hp_odd hα hf'_pos hf'_lim hf'_le

/-- Universal `∀ M ≥ 1` `SubexpMin ⇒ Q1` bridge on `normalizedSyracuseDensity`. -/
theorem subexp_min_norm_implies_fekete_floor_one {p : ℕ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hf_pos : ∀ M : ℕ, 1 ≤ M → 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1))
    (hf_le : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M),
      f M ≤ normalizedSyracuseDensity p 1 α M r) :
    feketeKrasikovFloor p α = 1 :=
  eventually_subexp_min_norm_implies_fekete_floor_one hp hp_odd hα
    ((eventually_ge_atTop 1).mono hf_pos) hf_lim ((eventually_ge_atTop 1).mono hf_le)

/-- Universal `∀ M ≥ 1` `SubexpMin ⇒ Q1` bridge on `statSyracuseDensity`. -/
theorem subexp_min_stat_implies_fekete_floor_one {p : ℕ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hf_pos : ∀ M : ℕ, 1 ≤ M → 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1))
    (hf_le : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M),
      f M ≤ statSyracuseDensity p 1 α M r) :
    feketeKrasikovFloor p α = 1 :=
  eventually_subexp_min_stat_implies_fekete_floor_one hp hp_odd hα
    ((eventually_ge_atTop 1).mono hf_pos) hf_lim ((eventually_ge_atTop 1).mono hf_le)

/-- Exponential-form `SubexpMin ⇒ Q1`: `exp(-g M) ≤ H_M` with `g M / M → 0` implies `Q1`. -/
theorem subexp_exp_min_stat_implies_fekete_floor_one {p : ℕ} {α : ℝ} {g : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hg_lim : Tendsto (fun M : ℕ => g M / (M : ℝ)) atTop (nhds 0))
    (hg_le : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M),
      Real.exp (-g M) ≤ statSyracuseDensity p 1 α M r) :
    feketeKrasikovFloor p α = 1 :=
  subexp_min_stat_implies_fekete_floor_one hp hp_odd hα
    (fun _ _ => Real.exp_pos _) (exp_neg_sublinear_one_div_tendsto_one hg_lim) hg_le

/-! ## 3. Polynomial & Stretched-Exponential Specialisations + `#668` Cross-Check -/

/-- Universal `PolyMin ⇒ Q1` bridge on `normalizedSyracuseDensity`. -/
theorem poly_min_norm_implies_fekete_floor_one {p : ℕ} {α c β : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hc : 0 < c)
    (hle : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M),
      c * (M : ℝ) ^ (-β) ≤ normalizedSyracuseDensity p 1 α M r) :
    feketeKrasikovFloor p α = 1 :=
  subexp_min_norm_implies_fekete_floor_one hp hp_odd hα
    (fun _ hM => mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) _))
    (poly_rpow_one_div_tendsto_one hc) hle

/-- **Formalisation of `PolyMinImpliesFeketeFloorOneBridge` (`r21_bridge_treadmill_spec.json`):**
For all odd primes `p`, `α > 0`, `c > 0`, `β : ℝ` (including all `β ≥ 0`),
`(∀ M ≥ 1, ∀ r ∈ coprimeModP p (1 + M), c * M^{-β} ≤ statSyracuseDensity p 1 α M r)` implies
`feketeKrasikovFloor p α = 1`. -/
theorem poly_min_stat_implies_fekete_floor_one {p : ℕ} {α c β : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hc : 0 < c)
    (hle : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M),
      c * (M : ℝ) ^ (-β) ≤ statSyracuseDensity p 1 α M r) :
    feketeKrasikovFloor p α = 1 :=
  subexp_min_stat_implies_fekete_floor_one hp hp_odd hα
    (fun _ hM => mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) _))
    (poly_rpow_one_div_tendsto_one hc) hle

/-- Universal stretched-exponential minimum `⇒ Q1` bridge (`0 ≤ γ < 1`). -/
theorem stretched_exp_min_stat_implies_fekete_floor_one {p : ℕ} {α c κ γ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hc : 0 < c) (hγ : γ < 1)
    (hle : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M),
      c * Real.exp (-κ * (M : ℝ) ^ γ) ≤ statSyracuseDensity p 1 α M r) :
    feketeKrasikovFloor p α = 1 :=
  subexp_min_stat_implies_fekete_floor_one hp hp_odd hα
    (fun _ _ => mul_pos hc (Real.exp_pos _))
    (stretched_exp_one_div_tendsto_one hc hγ) hle

/-- Direct bridge into `#668` (`negMomentSyracuse`): a positive floor `f M ≤ statSyracuseDensity`
bounds every negative `q`-moment (`q > 0`) by `((coprimeModP p 1).card / f M)^q`, allowing
`negative_moment_markov_fekete_floor_ge` to recover `Q1` equivalently. -/
theorem subexp_min_stat_implies_negMoment_bound {p M : ℕ} {α q : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hq : 0 < q)
    (hf_pos : 0 < f M)
    (hf_le : ∀ r ∈ coprimeModP p (1 + M), f M ≤ statSyracuseDensity p 1 α M r) :
    negMomentSyracuse p 1 α M q ≤ (((coprimeModP p 1).card : ℝ) / f M) ^ q := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  set c_hi : ℝ := ((coprimeModP p 1).card : ℝ)
  have hchi_pos : 0 < c_hi := Nat.cast_pos.mpr (coprimeModP_nonempty hp le_rfl).card_pos
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) :=
    Nat.cast_pos.mpr (coprimeModP_nonempty hp (by omega)).card_pos
  have hpt : ∀ r ∈ coprimeModP p (1 + M),
      (normalizedSyracuseDensity p 1 α M r) ^ (-q) ≤ (c_hi / f M) ^ q := fun r hr => by
    have hlb : f M / c_hi ≤ normalizedSyracuseDensity p 1 α M r :=
      (div_le_iff₀' hchi_pos).mpr
        ((hf_le r hr).trans (statSyracuseDensity_le_card_mul_norm hp hp_odd hc1 hα hr))
    calc (normalizedSyracuseDensity p 1 α M r) ^ (-q)
        ≤ (f M / c_hi) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hf_pos hchi_pos) hlb (by linarith)
      _ = (c_hi / f M) ^ q := by
          rw [Real.rpow_neg (div_pos hf_pos hchi_pos).le, ← Real.inv_rpow (div_pos hf_pos hchi_pos).le,
              inv_div]
  unfold negMomentSyracuse
  calc (1 / ((coprimeModP p (1 + M)).card : ℝ)) *
          ∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p 1 α M r) ^ (-q)
      ≤ (1 / ((coprimeModP p (1 + M)).card : ℝ)) *
          ∑ _r ∈ coprimeModP p (1 + M), (c_hi / f M) ^ q :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = (c_hi / f M) ^ q := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']

/-- `#668` Theorem 4a cross-check: `PolyMin` yields subexponential `negMomentSyracuse` bounds
and hence `feketeKrasikovFloor p α = 1` via `negative_moment_markov_fekete_floor_ge`. -/
theorem poly_min_stat_implies_negMoment_bound {p : ℕ} {α c β q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hc : 0 < c) (hq : 0 < q) (hβ : 0 ≤ β)
    (hle : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M),
      c * (M : ℝ) ^ (-β) ≤ statSyracuseDensity p 1 α M r) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      negMomentSyracuse p 1 α M q ≤ C * (p : ℝ) ^ (ε * (M : ℝ)) := by
  intro ε hε
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hchi_pos : (0 : ℝ) < ((coprimeModP p 1).card : ℝ) :=
    Nat.cast_pos.mpr (coprimeModP_nonempty hp le_rfl).card_pos
  have hdiv_tend : Tendsto (fun M : ℕ => β * q * (Real.log (M : ℝ) / (M : ℝ))) atTop (nhds 0) := by
    have hlogM : Tendsto (fun M : ℕ => Real.log (M : ℝ) / (M : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop).congr fun M => by simp
    simpa using hlogM.const_mul (β * q)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiv_tend.eventually (gt_mem_nhds (mul_pos hε hlogp_pos)))
  set K₀ : ℝ := (((coprimeModP p 1).card : ℝ) / c) ^ q
  have hK₀_pos : 0 < K₀ := Real.rpow_pos_of_pos (div_pos hchi_pos hc) q
  set C : ℝ := K₀ * max 1 (((max N 1 : ℕ) : ℝ) ^ (β * q))
  refine ⟨C, mul_pos hK₀_pos (lt_of_lt_of_le one_pos (le_max_left _ _)), fun M hM => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hf_pos : 0 < c * (M : ℝ) ^ (-β) := mul_pos hc (Real.rpow_pos_of_pos hM_pos _)
  have hnm := subexp_min_stat_implies_negMoment_bound (f := fun m => c * (m : ℝ) ^ (-β))
    hp hp_odd hα hq hf_pos (hle M hM)
  have hrew : (((coprimeModP p 1).card : ℝ) / (c * (M : ℝ) ^ (-β))) ^ q = K₀ * (M : ℝ) ^ (β * q) := by
    rw [div_mul_eq_div_div, Real.div_rpow (div_nonneg hchi_pos.le hc.le) (Real.rpow_pos_of_pos hM_pos _).le,
        ← Real.rpow_mul hM_pos.le, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le]; congr 2; ring
  rw [hrew] at hnm
  by_cases hMN : N ≤ M
  · have hlt := hN M hMN
    have hpow_le : (M : ℝ) ^ (β * q) ≤ (p : ℝ) ^ (ε * (M : ℝ)) := by
      refine (Real.log_le_log_iff (Real.rpow_pos_of_pos hM_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _)).mp ?_
      rw [Real.log_rpow hM_pos, Real.log_rpow (Nat.cast_pos.mpr hp.pos)]
      have hm := mul_le_mul_of_nonneg_right hlt.le hM_pos.le; rw [mul_assoc, div_mul_cancel₀ _ hM_pos.ne'] at hm; linarith
    have hK_le : K₀ ≤ C := le_mul_of_one_le_right hK₀_pos.le (le_max_left _ _)
    exact hnm.trans (mul_le_mul hK_le hpow_le (Real.rpow_nonneg hM_pos.le _)
      (mul_nonneg hK₀_pos.le (lt_of_lt_of_le one_pos (le_max_left _ _)).le))
  · push Not at hMN
    have hM_le_max : (M : ℝ) ≤ ((max N 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ max N 1)
    have hpow_le : (M : ℝ) ^ (β * q) ≤ max 1 (((max N 1 : ℕ) : ℝ) ^ (β * q)) :=
      (Real.rpow_le_rpow hM_pos.le hM_le_max (mul_nonneg hβ hq.le)).trans (le_max_right _ _)
    have hp_ge1 : 1 ≤ (p : ℝ) ^ (ε * (M : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hp.one_le) (mul_nonneg hε.le hM_pos.le)
    calc negMomentSyracuse p 1 α M q ≤ K₀ * (M : ℝ) ^ (β * q) := hnm
      _ ≤ C := mul_le_mul_of_nonneg_left hpow_le hK₀_pos.le
      _ ≤ C * (p : ℝ) ^ (ε * (M : ℝ)) :=
        le_mul_of_one_le_right (mul_nonneg hK₀_pos.le (lt_of_lt_of_le one_pos (le_max_left _ _)).le) hp_ge1

/-! ## 4. Exact Converse (`iff`), Dead-Coset Falsifier & `p = 3` Non-Vacuity -/

/-- Exact `iff` characterisation of `Q1` on `normalizedSyracuseDensity` (under positive
finite-level minima): `feketeKrasikovFloor p α = 1` iff an eventual subexponential floor exists. -/
theorem fekete_floor_one_iff_eventually_subexp_min_norm {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hpos : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M) :
    feketeKrasikovFloor p α = 1 ↔
      ∃ f : ℕ → ℝ, (∀ᶠ M : ℕ in atTop, 0 < f M) ∧
        Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) ∧
        (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
          f M ≤ normalizedSyracuseDensity p 1 α M r) := by
  constructor
  · intro hQ1
    have htend := (fekete_supermult_tendsto_iSup hp hp_odd hα hpos).2.2
    rw [hQ1] at htend
    exact ⟨minSyracuseDensity p 1 α, (eventually_ge_atTop 1).mono hpos, htend,
      Filter.Eventually.of_forall fun _ _ hr => minSyracuseDensity_le hp hr⟩
  · rintro ⟨f, hfp, hfl, hfle⟩
    exact eventually_subexp_min_norm_implies_fekete_floor_one hp hp_odd hα hfp hfl hfle

/-- Exact `iff` characterisation of `Q1` on `statSyracuseDensity` (under positive finite-level minima). -/
theorem fekete_floor_one_iff_eventually_subexp_min_stat {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hpos : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M) :
    feketeKrasikovFloor p α = 1 ↔
      ∃ f : ℕ → ℝ, (∀ᶠ M : ℕ in atTop, 0 < f M) ∧
        Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) ∧
        (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
          f M ≤ statSyracuseDensity p 1 α M r) := by
  constructor
  · intro hQ1
    have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
    have hseed_pos : ∀ u ∈ coprimeModP p 1, 0 < statSeedModP p 1 α u := fun u hu => by
      unfold statSeedModP
      refine mul_pos (div_pos one_pos (Nat.cast_pos.mpr hp.pos))
        (Finset.sum_pos (fun j hj => ?_) (Finset.nonempty_range_iff.mpr hp.ne_zero))
      have hmem : u + j * p ∈ coprimeModP p 2 := coprimeModP_mem_iff.mpr ⟨by
        have h1 := (coprimeModP_mem_iff.mp hu).1; have h2 := Finset.mem_range.mp hj
        rw [pow_one] at h1; rw [pow_two]; nlinarith, by
        rw [Nat.add_mul_mod_self_right]; exact (coprimeModP_mem_iff.mp hu).2⟩
      exact lt_of_lt_of_le (hpos 1 le_rfl) (minSyracuseDensity_le hp hmem)
    have hne1 := coprimeModP_nonempty hp le_rfl
    set c_lo : ℝ := (coprimeModP p 1).inf' hne1 (statSeedModP p 1 α)
    have hclo_pos : 0 < c_lo := (Finset.lt_inf'_iff hne1).mpr hseed_pos
    have hle_stat : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M),
        c_lo * minSyracuseDensity p 1 α M ≤ statSyracuseDensity p 1 α M r := fun M r hr => by
      have heq := (statSyracuseDensity_uniform_equiv (c := 1) (c_lo := c_lo)
        (c_hi := ((coprimeModP p 1).card : ℝ)) hp hα
        (fun u hu => ⟨Finset.inf'_le _ hu, statSeedModP_le_card hp hp_odd hc1 hα hu⟩)
        M r hr).1
      exact (mul_le_mul_of_nonneg_left (minSyracuseDensity_le hp hr) hclo_pos.le).trans heq
    have htend := (fekete_supermult_tendsto_iSup hp hp_odd hα hpos).2.2
    rw [hQ1] at htend
    have hmul := (const_rpow_one_div_tendsto_one hclo_pos).mul htend
    rw [mul_one] at hmul
    refine ⟨fun M => c_lo * minSyracuseDensity p 1 α M,
      (eventually_ge_atTop 1).mono fun M hM => mul_pos hclo_pos (hpos M hM),
      hmul.congr fun M => (Real.mul_rpow hclo_pos.le (minSyracuseDensity_nonneg hp hα)).symm,
      Filter.Eventually.of_forall hle_stat⟩
  · rintro ⟨f, hfp, hfl, hfle⟩
    exact eventually_subexp_min_stat_implies_fekete_floor_one hp hp_odd hα hfp hfl hfle

/-- **Dead-coset falsifier (`p = 7`):** no eventual subexponential floor exists on
`statSyracuseDensity 7 1 α` for any `α > 0`. -/
theorem p7_no_eventually_subexp_min_stat {α : ℝ} (hα : 0 < α) (f : ℕ → ℝ)
    (hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M) (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1)) :
    ¬ (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP 7 (1 + M), f M ≤ statSyracuseDensity 7 1 α M r) := fun hle => by
  have h1 := eventually_subexp_min_stat_implies_fekete_floor_one (by decide) (by decide) hα hf_pos hf_lim hle
  linarith [(p7_dead_coset_fekete_zero hα).2]

/-- **Explicit `#669` `p = 3, α = 1` seed sandwich & positivity non-vacuity check.** -/
theorem p3_one_seed_sandwich_and_pos_nonvacuous :
    (∀ M : ℕ, ∀ r ∈ coprimeModP 3 (1 + M),
      (2 / 3 : ℝ) * normalizedSyracuseDensity 3 1 1 M r ≤ statSyracuseDensity 3 1 1 M r ∧
      statSyracuseDensity 3 1 1 M r ≤ (4 / 3 : ℝ) * normalizedSyracuseDensity 3 1 1 M r) ∧
    (∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity 3 1 1 M) := by
  have hp : Nat.Prime 3 := by decide
  have hc1 : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have hsand := statSyracuseDensity_uniform_equiv (p := 3) (c := 1) (α := 1)
    (c_lo := 2 / 3) (c_hi := 4 / 3) hp one_pos
    (fun u hu => by
      simpa [statSyracuseDensity_zero] using statSyracuseDensity_three_one_seed_bounds hc1 hu)
  refine ⟨hsand, fun M _ => ?_⟩
  rw [minSyracuseDensity_eq_inf' hp, Finset.lt_inf'_iff]
  intro r hr
  have hst := statSyracuseDensity_three_one_pos hc1 hr
  have hup := (hsand M r hr).2
  linarith

/-! ## 5. Principal Declaration (`SB #676`) -/

/-- **Principal Declaration (`SB #676`: `krasikov_subexp_min_to_q1_bridge_core`):**
Unconditional universal `SubexpMin ⇒ Q1` and `PolyMin ⇒ Q1` bridge bundle atop `#668`--`#671`
primitives (`collatz_conjecture_closed = false`; does not prove `SubexpMin` or `PolyMin`). -/
theorem krasikov_subexp_min_to_q1_bridge_core :
    (∀ {p M r : ℕ} {c : ℤ} {α : ℝ}, p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      r ∈ coprimeModP p (1 + M) →
      statSyracuseDensity p c α M r ≤
        ((coprimeModP p 1).card : ℝ) * normalizedSyracuseDensity p c α M r) ∧
    (∀ {p : ℕ} {α : ℝ} {f : ℕ → ℝ}, p.Prime → p % 2 = 1 → 0 < α →
      (∀ᶠ M : ℕ in atTop, 0 < f M) →
      Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) →
      (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
        f M ≤ statSyracuseDensity p 1 α M r) →
      feketeKrasikovFloor p α = 1) ∧
    (∀ {p : ℕ} {α c β : ℝ}, p.Prime → p % 2 = 1 → 0 < α → 0 < c →
      (∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M),
        c * (M : ℝ) ^ (-β) ≤ statSyracuseDensity p 1 α M r) →
      feketeKrasikovFloor p α = 1) ∧
    (∀ {p : ℕ} {α c κ γ : ℝ}, p.Prime → p % 2 = 1 → 0 < α → 0 < c → γ < 1 →
      (∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M),
        c * Real.exp (-κ * (M : ℝ) ^ γ) ≤ statSyracuseDensity p 1 α M r) →
      feketeKrasikovFloor p α = 1) ∧
    (∀ {p : ℕ} {α : ℝ}, p.Prime → p % 2 = 1 → 0 < α →
      (∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M) →
      (feketeKrasikovFloor p α = 1 ↔
        ∃ f : ℕ → ℝ, (∀ᶠ M : ℕ in atTop, 0 < f M) ∧
          Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) ∧
          (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
            f M ≤ statSyracuseDensity p 1 α M r))) ∧
    (∀ {α : ℝ}, 0 < α → ∀ f : ℕ → ℝ, (∀ᶠ M : ℕ in atTop, 0 < f M) →
      Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) →
      ¬ (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP 7 (1 + M),
          f M ≤ statSyracuseDensity 7 1 α M r)) ∧
    (∀ M : ℕ, ∀ r ∈ coprimeModP 3 (1 + M),
      (2 / 3 : ℝ) * normalizedSyracuseDensity 3 1 1 M r ≤ statSyracuseDensity 3 1 1 M r ∧
      statSyracuseDensity 3 1 1 M r ≤ (4 / 3 : ℝ) * normalizedSyracuseDensity 3 1 1 M r) :=
  ⟨fun hp ho hc hα hr => statSyracuseDensity_le_card_mul_norm hp ho hc hα hr,
   fun hp ho hα hfp hfl hfle => eventually_subexp_min_stat_implies_fekete_floor_one hp ho hα hfp hfl hfle,
   fun hp ho hα hc hle => poly_min_stat_implies_fekete_floor_one hp ho hα hc hle,
   fun hp ho hα hc hγ hle => stretched_exp_min_stat_implies_fekete_floor_one hp ho hα hc hγ hle,
   fun hp ho hα hpos => fekete_floor_one_iff_eventually_subexp_min_stat hp ho hα hpos,
   fun hα f hfp hfl => p7_no_eventually_subexp_min_stat hα f hfp hfl,
   p3_one_seed_sandwich_and_pos_nonvacuous.1⟩

end

end CollatzAnalytic.KrasikovSubexpMinToQ1Bridge

-- APAF Bioinformatics | KrasikovSubexpMinToQ1Bridge.lean | Approved | 2026-12-26
