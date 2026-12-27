/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovRelFibreMonotonicityAndModP2PrefixTaxBase

/-!
# Relative-Fibre Ratio Telescoping Floor & Exact Witnesses (`SB #690` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
core module completing `SB #690` atop `KrasikovRelFibreMonotonicityAndModP2PrefixTaxBase`:
1. Unconditional telescoping lower bound `relFibreMin(d, m₀)^{1/d} ≤ feketeKrasikovFloor p α`
   and `dMaxDensity p hp α ≤ 1 - log(relFibreMin(d, m₀)) / (d * log p)` (Theorem 1.3).
2. Contraction uniqueness helpers for exact rational two-map tables (`two_map_unique`,
   `dualCP_eq_of_hit`, `dualCP_eq_zero_of_not_hit`).
3. Certified exact rational witnesses from `l8_exact_frac_receipt.json` (Theorem 1.4):
   - `p = 3, α = 1` (`q = 1/2`): `r_1(1) = 2/7`, `R_1(1) = 11/7`, `r_1(2) = 5240/15257`,
     `R_1(2) = 2158/1387`, `2/7 < 5240/15257 ≤ feketeKrasikovFloor 3 1`.
   - `p = 3, α = 2` (`q = 1/4`): `r_1(1) = 4/91`, `R_1(1) = 205/91`, `r_1(2) = 53493568/1146723055`,
     `R_1(2) = 12598516/5593771`, `4/91 < 53493568/1146723055 ≤ feketeKrasikovFloor 3 2`.
   - `p = 5, α = 1` (`q = 1/2`): `r_1(1) = 2206/13981`, `R_1(1) = 35296/13981`,
     `2206/13981 ≤ feketeKrasikovFloor 5 1`.
4. Principal `SB #690` theorem `syracuseRelFibreMonoAndModP2Tax_core`.
-/

namespace CollatzAnalytic.KrasikovRelFibreMonotonicityAndModP2PrefixTaxCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapCore
open CollatzAnalytic.KrasikovRelFibreMonotonicityAndModP2PrefixTaxBase

/-! ## 1. Unconditional Telescoping Lower Bound on `feketeKrasikovFloor` & `dMaxDensity` -/

lemma orderOf_two_mod_p_of_sq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    orderOf (2 : ZMod p) = p - 1 := by
  have h1 : (2 : ZMod p) ^ (p - 1) = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hne : (2 : ZMod p) ≠ 0 := fun h => by
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega
    exact ZMod.pow_card_sub_one_eq_one hne
  have hdvd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one h1
  have h2_pow : (2 : ZMod (p ^ 2)) ^ (p * orderOf (2 : ZMod p)) = 1 := by
    have hp_mod : (2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD (p : ℤ)] := two_pow_orderOf_modEq_one
    rcases Int.modEq_iff_dvd.mp hp_mod.symm with ⟨t, ht⟩
    have hpowZ : ((2 : ℤ) ^ orderOf (2 : ZMod p)) ^ p ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      have heq : (2 : ℤ) ^ orderOf (2 : ZMod p) = 1 + (p : ℤ) * t := by linarith
      rw [heq]
      have hbin : ∀ n : ℕ, ∃ q : ℤ, (1 + (p : ℤ) * t) ^ n = 1 + (n : ℤ) * (p : ℤ) * t + ((p ^ 2 : ℕ) : ℤ) * q := by
        intro n; induction n with
        | zero => exact ⟨0, by simp⟩
        | succ n ih =>
            rcases ih with ⟨q, hq⟩
            refine ⟨q + (p : ℤ) * t * q + (n : ℤ) * t ^ 2, ?_⟩
            rw [pow_succ, hq]; push_cast; ring
      rcases hbin p with ⟨q, hq⟩
      exact Int.modEq_iff_dvd.mpr ⟨-(t + q), by rw [hq]; push_cast; ring⟩
    rw [← pow_mul] at hpowZ
    have h0 : (((2 : ℤ) ^ (orderOf (2 : ZMod p) * p) - 1 : ℤ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr (Int.modEq_iff_dvd.mp hpowZ.symm)
    push_cast at h0
    rw [mul_comm]; exact sub_eq_zero.mp h0
  have hdvd2 : p * (p - 1) ∣ p * orderOf (2 : ZMod p) := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one h2_pow
  exact Nat.dvd_antisymm hdvd ((Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd2)

lemma relFibreMin_nonneg {p d m : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) :
    0 ≤ relFibreMin p α d m := by
  rw [relFibreMin_eq_inf' hp hp_odd]
  refine Finset.le_inf' _ _ fun u hu => ?_
  have huc := (Finset.mem_filter.mp hu).1
  have hu0 : u % p ^ (1 + (m - d)) ∈ coprimeModP p (1 + (m - d)) := coprimeModP_mem_iff.mpr
    ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
      rw [Nat.mod_mod_of_dvd u (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp huc).2⟩
  exact div_nonneg (statSyracuseDensity_nonneg_on hp hα huc)
    (statSyracuseDensity_nonneg_on hp hα hu0)

lemma relFibreMin_pos_of_orderOf_eq {p d m : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    0 < relFibreMin p α d m := by
  rw [relFibreMin_eq_inf' hp hp_odd]
  refine (Finset.lt_inf'_iff _).mpr fun u hu => ?_
  have huc := (Finset.mem_filter.mp hu).1
  have hu0 : u % p ^ (1 + (m - d)) ∈ coprimeModP p (1 + (m - d)) := coprimeModP_mem_iff.mpr
    ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
      rw [Nat.mod_mod_of_dvd u (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp huc).2⟩
  exact div_pos (statSyracuseDensity_pos_of_orderOf_eq hp hp_odd hα hord m u huc)
    (statSyracuseDensity_pos_of_orderOf_eq hp hp_odd hα hord (m - d) _ hu0)

lemma relFibreMin_mono_add {p d m₀ : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hd : 1 ≤ d) (hdm : d ≤ m₀) :
    ∀ t : ℕ, relFibreMin p α d m₀ ≤ relFibreMin p α d (m₀ + t) := by
  intro t; induction t with
  | zero => simp
  | succ t ih =>
      have hpos : ∀ m v, v ∈ activeTwoCoset p 1 (1 + m) → 0 < statSyracuseDensity p 1 α m v :=
        fun m v hv => statSyracuseDensity_pos_of_orderOf_eq hp hp_odd hα hord m v (Finset.mem_filter.mp hv).1
      have hstep := (relFibreMin_mono_and_max_anti (p := p) (d := d) (m := m₀ + t) (α := α)
        hp hp_odd hα hd (by omega) (hpos _) (hpos _)).1
      rw [show m₀ + (t + 1) = (m₀ + t) + 1 by omega]
      exact ih.trans hstep

/-- Telescoping lower bound on `statSyracuseDensity` over `k` steps of length `d`. -/
lemma statSyracuseDensity_iter_ge_relFibreMin {p d m₀ : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hd : 1 ≤ d) (hdm : d ≤ m₀) :
    ∀ k u, u ∈ coprimeModP p (1 + (m₀ + k * d)) →
      (relFibreMin p α d m₀) ^ k * statSyracuseDensity p 1 α m₀ (u % p ^ (1 + m₀)) ≤
        statSyracuseDensity p 1 α (m₀ + k * d) u := by
  have hprim := orderOf_two_mod_p_of_sq hp hp_odd hord
  intro k; induction k with
  | zero =>
      intro u hu; simp only [Nat.zero_mul, Nat.add_zero, pow_zero, one_mul] at hu ⊢
      rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]
  | succ k ih =>
      intro u hu
      have hact : u ∈ activeTwoCoset p 1 (1 + (m₀ + (k + 1) * d)) := by
        rwa [activeTwoCoset_eq_coprimeModP_of_prim hp hp_odd (by omega) hprim]
      have hmono := relFibreMin_mono_add hp hp_odd hα hord hd hdm ((k + 1) * d)
      have hle := hmono.trans (relFibreMin_le_ratio hp hp_odd hact)
      unfold relFibreRatio at hle
      have hsub : m₀ + (k + 1) * d - d = m₀ + k * d := by ring_nf; omega
      rw [hsub] at hle
      have hu_prev : u % p ^ (1 + (m₀ + k * d)) ∈ coprimeModP p (1 + (m₀ + k * d)) :=
        coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
          rw [Nat.mod_mod_of_dvd u (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hu).2⟩
      have hden_pos := statSyracuseDensity_pos_of_orderOf_eq hp hp_odd hα hord (m₀ + k * d) _ hu_prev
      have hstep := (le_div_iff₀ hden_pos).mp hle
      have hmod : u % p ^ (1 + (m₀ + k * d)) % p ^ (1 + m₀) = u % p ^ (1 + m₀) :=
        Nat.mod_mod_of_dvd u (Nat.pow_dvd_pow p (by omega))
      have hih := ih (u % p ^ (1 + (m₀ + k * d))) hu_prev
      rw [hmod] at hih
      have hr_nn := (relFibreMin_pos_of_orderOf_eq (d := d) (m := m₀) hp hp_odd hα hord).le
      calc (relFibreMin p α d m₀) ^ (k + 1) * statSyracuseDensity p 1 α m₀ (u % p ^ (1 + m₀))
          = relFibreMin p α d m₀ *
              ((relFibreMin p α d m₀) ^ k * statSyracuseDensity p 1 α m₀ (u % p ^ (1 + m₀))) := by
                rw [pow_succ']; ring
        _ ≤ relFibreMin p α d m₀ * statSyracuseDensity p 1 α (m₀ + k * d) (u % p ^ (1 + (m₀ + k * d))) :=
            mul_le_mul_of_nonneg_left hih hr_nn
        _ ≤ statSyracuseDensity p 1 α (m₀ + (k + 1) * d) u := hstep

/-- **Theorem 1.3 (`relFibreMin_rpow_le_feketeKrasikovFloor_and_dMax`):**
Unconditional telescoping lower bound `ρ_*(p, α) ≥ r_d(m₀)^{1/d}` and upper local-dimension
bound `d_max(p, α) ≤ 1 - log r_d(m₀) / (d log p)` for every `p` with
`orderOf (2 : ZMod (p^2)) = p * (p - 1)`, `α > 0`, `1 ≤ d`, `d ≤ m₀`. -/
theorem relFibreMin_rpow_le_feketeKrasikovFloor_and_dMax {p d m₀ : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hd : 1 ≤ d) (hdm : d ≤ m₀) :
    (relFibreMin p α d m₀) ^ ((1 : ℝ) / (d : ℝ)) ≤ feketeKrasikovFloor p α ∧
    dMaxDensity p hp α ≤
      1 - Real.log (relFibreMin p α d m₀) / ((d : ℝ) * Real.log (p : ℝ)) := by
  have hc1 := not_dvd_one_of_prime hp
  have hr_pos := relFibreMin_pos_of_orderOf_eq (d := d) (m := m₀) hp hp_odd hα hord
  have hne1 := coprimeModP_nonempty hp (k := 1) le_rfl
  have hne_m0 := coprimeModP_nonempty hp (k := 1 + m₀) (by omega)
  set c_lo := (coprimeModP p 1).inf' hne1 (statSeedModP p 1 α)
  set c_hi := (coprimeModP p 1).sup' hne1 (statSeedModP p 1 α)
  set h_lo := (coprimeModP p (1 + m₀)).inf' hne_m0 (statSyracuseDensity p 1 α m₀)
  have hc_hi_pos : 0 < c_hi := by
    rcases hne1 with ⟨u, hu⟩
    exact (statSeedModP_pos_of_orderOf_eq hp hp_odd hα hord hu).trans_le (Finset.le_sup' _ hu)
  have hh_lo_pos : 0 < h_lo :=
    (Finset.lt_inf'_iff _).mpr fun u hu => statSyracuseDensity_pos_of_orderOf_eq hp hp_odd hα hord m₀ u hu
  have hbd : ∀ u ∈ coprimeModP p 1, c_lo ≤ statSeedModP p 1 α u ∧ statSeedModP p 1 α u ≤ c_hi :=
    fun u hu => ⟨Finset.inf'_le _ hu, Finset.le_sup' _ hu⟩
  set C : ℝ := h_lo / c_hi
  have hC_pos : 0 < C := div_pos hh_lo_pos hc_hi_pos
  have hle_ρ : ∀ k : ℕ, 1 ≤ k →
      (C * (relFibreMin p α d m₀) ^ k) ^ ((1 : ℝ) / ((m₀ + k * d : ℕ) : ℝ)) ≤
        feketeKrasikovFloor p α := by
    intro k hk
    set M := m₀ + k * d
    have hM_pos : 1 ≤ M := by omega
    have hmin_ge : C * (relFibreMin p α d m₀) ^ k ≤ minSyracuseDensity p 1 α M := by
      rw [minSyracuseDensity_eq_inf' hp]
      refine Finset.le_inf' _ _ fun u hu => ?_
      have heq := (statSyracuseDensity_uniform_equiv hp hα hbd M u hu).2
      have hit := statSyracuseDensity_iter_ge_relFibreMin hp hp_odd hα hord hd hdm k u hu
      have hu0 : u % p ^ (1 + m₀) ∈ coprimeModP p (1 + m₀) := coprimeModP_mem_iff.mpr
        ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
          rw [Nat.mod_mod_of_dvd u (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hu).2⟩
      have h1 : (relFibreMin p α d m₀) ^ k * h_lo ≤ c_hi * normalizedSyracuseDensity p 1 α M u :=
        (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hu0) (pow_nonneg hr_pos.le k)).trans
          (hit.trans heq)
      change h_lo / c_hi * (relFibreMin p α d m₀) ^ k ≤ normalizedSyracuseDensity p 1 α M u
      rw [div_mul_eq_mul_div, div_le_iff₀ hc_hi_pos]; linarith
    have hbdd : BddAbove (Set.range fun N : {N : ℕ // 1 ≤ N} =>
        (minSyracuseDensity p 1 α N.1) ^ ((1 : ℝ) / (N.1 : ℝ))) :=
      ⟨1, fun _ hy => by
        rcases hy with ⟨N, rfl⟩
        exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
          (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)⟩
    have h1 := Real.rpow_le_rpow (mul_nonneg hC_pos.le (pow_nonneg hr_pos.le k)) hmin_ge
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ))
    exact h1.trans (le_ciSup hbdd ⟨M, hM_pos⟩)
  have hρ_lb : (relFibreMin p α d m₀) ^ ((1 : ℝ) / (d : ℝ)) ≤ feketeKrasikovFloor p α := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hinv_tend : Tendsto (fun k : ℕ => (1 : ℝ) / ((m₀ + k * d : ℕ) : ℝ)) atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
        (tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_right k hd).trans (Nat.le_add_left _ _)) tendsto_id)
    have hfrac_tend : Tendsto (fun k : ℕ => (k : ℝ) / ((m₀ + k * d : ℕ) : ℝ)) atTop
        (nhds ((1 : ℝ) / (d : ℝ))) := by
      have hev : (fun k : ℕ => (k : ℝ) / ((m₀ + k * d : ℕ) : ℝ)) =ᶠ[atTop]
          (fun k : ℕ => (1 : ℝ) / ((m₀ : ℝ) / (k : ℝ) + (d : ℝ))) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        push_cast; field_simp
      refine Filter.Tendsto.congr' hev.symm ?_
      have h0 : Tendsto (fun k : ℕ => (m₀ : ℝ) / (k : ℝ) + (d : ℝ)) atTop (nhds (0 + (d : ℝ))) :=
        (tendsto_const_div_atTop_nhds_zero_nat (m₀ : ℝ)).add tendsto_const_nhds
      rw [zero_add] at h0
      exact tendsto_const_nhds.div h0 hd_pos.ne'
    have htend : Tendsto (fun k : ℕ => (C * (relFibreMin p α d m₀) ^ k) ^ ((1 : ℝ) / ((m₀ + k * d : ℕ) : ℝ)))
        atTop (nhds ((relFibreMin p α d m₀) ^ ((1 : ℝ) / (d : ℝ)))) := by
      have hrew : ∀ k : ℕ, (C * (relFibreMin p α d m₀) ^ k) ^ ((1 : ℝ) / ((m₀ + k * d : ℕ) : ℝ)) =
          C ^ ((1 : ℝ) / ((m₀ + k * d : ℕ) : ℝ)) *
            (relFibreMin p α d m₀) ^ ((k : ℝ) / ((m₀ + k * d : ℕ) : ℝ)) := fun k => by
        rw [Real.mul_rpow hC_pos.le (pow_nonneg hr_pos.le k), ← Real.rpow_natCast _ k,
            ← Real.rpow_mul hr_pos.le, mul_one_div]
      simp_rw [hrew]
      have h1 : Tendsto (fun k : ℕ => C ^ ((1 : ℝ) / ((m₀ + k * d : ℕ) : ℝ))) atTop (nhds (C ^ (0 : ℝ))) :=
        ((Real.continuousAt_const_rpow hC_pos.ne').tendsto).comp hinv_tend
      have h2 : Tendsto (fun k : ℕ => (relFibreMin p α d m₀) ^ ((k : ℝ) / ((m₀ + k * d : ℕ) : ℝ))) atTop
          (nhds ((relFibreMin p α d m₀) ^ ((1 : ℝ) / (d : ℝ)))) :=
        ((Real.continuousAt_const_rpow hr_pos.ne').tendsto).comp hfrac_tend
      simpa using h1.mul h2
    exact le_of_tendsto htend (eventually_ge_atTop 1 |>.mono hle_ρ)
  refine ⟨hρ_lb, ?_⟩
  have hdmax := (dMaxDensity_eq_and_one_iff hp hp_odd hα hord).2.1
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hrpow_pos : 0 < (relFibreMin p α d m₀) ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hr_pos _
  have hlog_le : Real.log ((relFibreMin p α d m₀) ^ ((1 : ℝ) / (d : ℝ))) ≤
      Real.log (feketeKrasikovFloor p α) := Real.log_le_log hrpow_pos hρ_lb
  rw [Real.log_rpow hr_pos] at hlog_le
  rw [hdmax]
  have hdiv := div_le_div_of_nonneg_right hlog_le hlogp_pos.le
  rw [show (1 : ℝ) / (d : ℝ) * Real.log (relFibreMin p α d m₀) / Real.log (p : ℝ) =
      Real.log (relFibreMin p α d m₀) / ((d : ℝ) * Real.log (p : ℝ)) by field_simp] at hdiv
  linarith

/-! ## 2. Exact Two-Map Table Uniqueness & `dualCP` Evaluation Helpers -/

lemma two_map_unique {p K : ℕ} {q : ℝ} {b g h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hg : ∀ r ∈ coprimeModP p K, g r = b r + q * g (mul2PowP p K 1 r))
    (hh : ∀ r ∈ coprimeModP p K, h r = b r + q * h (mul2PowP p K 1 r)) :
    ∀ r ∈ coprimeModP p K, g r = h r := by
  have hδ : ∀ r ∈ coprimeModP p K, g r - h r = q * (g (mul2PowP p K 1 r) - h (mul2PowP p K 1 r)) :=
    fun r hr => by linarith [hg r hr, hh r hr]
  have hiter : ∀ t r, r ∈ coprimeModP p K → g r - h r = q ^ t * (g (mul2PowP p K t r) - h (mul2PowP p K t r)) := by
    intro t; induction t with
    | zero => intro r hr; simp [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1]
    | succ t ih =>
        intro r hr
        rw [ih r hr, hδ _ (mul2PowP_mem hp hp_odd hr), ← mul2PowP_succ_step, pow_succ]; ring
  intro r hr
  have hcyc := hiter (Nat.totient (p ^ K)) r hr
  rw [mul2PowP_totient hp hp_odd (coprimeModP_mem_iff.mp hr).1] at hcyc
  have hqt_lt : q ^ Nat.totient (p ^ K) < 1 :=
    pow_lt_one₀ hq0 hq1 (Nat.totient_pos.mpr (pow_pos hp.pos K)).ne'
  nlinarith

lemma dualCP_eq_of_hit {p k r₀ s : ℕ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (hr₀ : r₀ ∈ coprimeModP p (k - 1)) (heq : oddChildModP p 1 k r₀ = s) :
    dualCP p 1 k f s = f r₀ := by
  unfold dualCP
  rw [Finset.sum_eq_single r₀ (fun r hr hne => by
    split_ifs with h
    · exact absurd (oddChildModP_inj_on_range hp hp_odd hk (coprimeModP_mem_iff.mp hr).1
        (coprimeModP_mem_iff.mp hr₀).1 (h.trans heq.symm)) hne
    · rfl) (fun hn => absurd hr₀ hn), ite_eq_left heq]

lemma dualCP_eq_zero_of_miss {p k s : ℕ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) (hs : s ∈ coprimeModP p k)
    (hmiss : ¬ ((2 : ℤ) * (s : ℤ) ≡ 1 [ZMOD (p : ℤ)]) ∨
              (2 : ℤ) * (s : ℤ) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]) :
    dualCP p 1 k f s = 0 := by
  have hc1 := not_dvd_one_of_prime hp
  unfold dualCP; refine Finset.sum_eq_zero fun r hr => ?_
  split_ifs with h
  · exfalso
    have hsh : s ∈ oddChildLevel2Shell p 1 (k - 1) := by
      rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc1 (by omega : 1 ≤ k - 1)).1]
      exact Finset.mem_image.mpr ⟨r, hr, by simpa [show k - 1 + 1 = k by omega] using h⟩
    have hiff := (two_mul_modEq_p_sq_iff_not_mem_shell (p := p) (k := k - 1) (r := s) (c := 1)
      hp hp_odd (by rwa [show k - 1 + 1 = k by omega])).mp hsh
    exact hmiss.elim (fun h1 => h1 hiff.1) (fun h2 => hiff.2 h2)
  · rfl

lemma stat_eq_of_two_map_table {p m : ℕ} {α : ℝ} (tbl : ℕ → ℝ)
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (htbl : ∀ r ∈ coprimeModP p (1 + m + 1),
      tbl r = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * dualCP p 1 (1 + m + 1) (statSyracuseDensity p 1 α m) r +
        (2 : ℝ) ^ (-α) * tbl (mul2PowP p (1 + m + 1) 1 r)) :
    ∀ r ∈ coprimeModP p (1 + m + 1), statSyracuseDensity p 1 α (m + 1) r = tbl r :=
  two_map_unique hp hp_odd (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    (fun _ hr => statSyracuseDensity_two_map_pullback hp hp_odd hα hr) htbl

lemma norm1_eq_of_two_map_table {p : ℕ} {α : ℝ} (tbl : ℕ → ℝ)
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (htbl : ∀ r ∈ coprimeModP p 2,
      tbl r = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * dualCP p 1 2 (fun _ => 1) r +
        (2 : ℝ) ^ (-α) * tbl (mul2PowP p 2 1 r)) :
    ∀ r ∈ coprimeModP p 2, normalizedSyracuseDensity p 1 α 1 r = tbl r :=
  two_map_unique hp hp_odd (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    (fun _ hr => by
      have h := normalizedSyracuseDensity_two_map_pullback (p := p) (M := 0) (c := 1) hp hp_odd hα hr
      have h0 : normalizedSyracuseDensity p 1 α 0 = fun _ => 1 := by
        funext u; unfold normalizedSyracuseDensity; simp [klLiftIter]
      rwa [h0] at h)
    htbl

/-! ## 3. Certified Exact Rational Witnesses (`Theorem 1.4`, `l8_exact_frac_receipt.json`) -/

private def tblP3A1M1 : ℕ → ℝ
  | 1 => 16 / 21 | 2 => 32 / 21 | 4 => 22 / 21 | 5 => 8 / 21 | 7 => 4 / 21 | 8 => 44 / 21 | _ => 0

private def tblP3A1M2 : ℕ → ℝ
  | 1 => 2752 / 4161 | 2 => 5504 / 4161 | 4 => 10480 / 29127 | 5 => 17264 / 29127
  | 7 => 688 / 4161 | 8 => 20960 / 29127 | 10 => 34528 / 29127 | 11 => 25568 / 29127
  | 13 => 46570 / 29127 | 14 => 1376 / 4161 | 16 => 8632 / 29127 | 17 => 68984 / 29127
  | 19 => 12784 / 29127 | 20 => 69056 / 29127 | 22 => 34492 / 29127 | 23 => 6392 / 29127
  | 25 => 3196 / 29127 | 26 => 93140 / 29127 | _ => 0

private def tblP3A2M1 : ℕ → ℝ
  | 1 => 128 / 455 | 2 => 512 / 455 | 4 => 82 / 91 | 5 => 32 / 455 | 7 => 8 / 455 | 8 => 328 / 91 | _ => 0

private def tblP3A2M2 : ℕ → ℝ
  | 1 => 409438208 / 2545165805 | 2 => 1637752832 / 2545165805 | 4 => 106987136 / 2545165805
  | 5 => 57593216 / 363595115 | 7 => 25589888 / 2545165805 | 8 => 427948544 / 2545165805
  | 10 => 230372864 / 363595115 | 11 => 38756864 / 195781985 | 13 => 5160745778 / 2545165805
  | 14 => 102359552 / 2545165805 | 16 => 14398304 / 363595115 | 17 => 6450421664 / 2545165805
  | 19 => 9689216 / 195781985 | 20 => 921491456 / 363595115 | 22 => 1612605416 / 2545165805
  | 23 => 2422304 / 195781985 | 25 => 605576 / 195781985 | 26 => 20642983112 / 2545165805 | _ => 0

private def tblP5A1M1 : ℕ → ℝ
  | 1 => 141184 / 209715 | 2 => 282368 / 209715 | 3 => 58624 / 69905 | 4 => 564736 / 209715
  | 6 => 72124 / 209715 | 7 => 14656 / 69905 | 8 => 1129472 / 209715 | 9 => 142016 / 209715
  | 11 => 8824 / 209715 | 12 => 144248 / 209715 | 13 => 70592 / 209715 | 14 => 29312 / 69905
  | 16 => 7328 / 69905 | 17 => 71008 / 209715 | 18 => 284032 / 209715 | 19 => 35296 / 209715
  | 21 => 35504 / 209715 | 22 => 17648 / 209715 | 23 => 576992 / 209715 | 24 => 288496 / 209715 | _ => 0

private lemma coprime3_1_cases {r : ℕ} (hr : r ∈ coprimeModP 3 1) : r = 1 ∨ r = 2 := by
  have := (coprimeModP_mem_iff.mp hr).1; have := (coprimeModP_mem_iff.mp hr).2; norm_num at *; omega

private lemma coprime3_2_cases {r : ℕ} (hr : r ∈ coprimeModP 3 2) :
    r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 8 := by
  have := (coprimeModP_mem_iff.mp hr).1; have := (coprimeModP_mem_iff.mp hr).2; norm_num at *; omega

private lemma coprime3_3_cases {r : ℕ} (hr : r ∈ coprimeModP 3 3) :
    r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 8 ∨ r = 10 ∨ r = 11 ∨ r = 13 ∨
    r = 14 ∨ r = 16 ∨ r = 17 ∨ r = 19 ∨ r = 20 ∨ r = 22 ∨ r = 23 ∨ r = 25 ∨ r = 26 := by
  have := (coprimeModP_mem_iff.mp hr).1; have := (coprimeModP_mem_iff.mp hr).2; norm_num at *; omega

private lemma coprime5_1_cases {r : ℕ} (hr : r ∈ coprimeModP 5 1) :
    r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  have := (coprimeModP_mem_iff.mp hr).1; have := (coprimeModP_mem_iff.mp hr).2; norm_num at *; omega

private lemma coprime5_2_cases {r : ℕ} (hr : r ∈ coprimeModP 5 2) :
    r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 11 ∨ r = 12 ∨
    r = 13 ∨ r = 14 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 := by
  have := (coprimeModP_mem_iff.mp hr).1; have := (coprimeModP_mem_iff.mp hr).2; norm_num at *; omega

private lemma orderOf_two_mod_3 : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)

private lemma orderOf_two_mod_9 : orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) := by
  have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod (3 ^ 2)) ^ 6 = 1))
  have hpos : 0 < orderOf (2 : ZMod (3 ^ 2)) := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, by decide⟩)
  interval_cases h : orderOf (2 : ZMod (3 ^ 2)) <;> first | rfl |
    (exfalso; have hp := pow_orderOf_eq_one (2 : ZMod (3 ^ 2)); rw [h] at hp; exact absurd hp (by decide))

private lemma orderOf_two_mod_5 : orderOf (2 : ZMod 5) = 4 := by
  have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 5) ^ 4 = 1))
  have hpos := orderOf_two_mod_p_pos (by decide : Nat.Prime 5) (by decide)
  interval_cases h : orderOf (2 : ZMod 5) <;> first | rfl |
    (exfalso; have hp := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at hp; exact absurd hp (by decide))

private lemma orderOf_two_mod_25 : orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1) := by
  have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod (5 ^ 2)) ^ 20 = 1))
  have hpos : 0 < orderOf (2 : ZMod (5 ^ 2)) := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨20, by decide, by decide⟩)
  interval_cases h : orderOf (2 : ZMod (5 ^ 2)) <;> first | rfl |
    (exfalso; have hp := pow_orderOf_eq_one (2 : ZMod (5 ^ 2)); rw [h] at hp; exact absurd hp (by decide))

/-- **Certified `p = 3, α = 1` (`q = 1/2`) witness (`r_1(1) = 2/7`, `r_1(2) = 5240/15257`).** -/
theorem p3_a1_relFibre_witness :
    relFibreMin 3 1 1 1 = 2 / 7 ∧ relFibreMax 3 1 1 1 = 11 / 7 ∧
    relFibreMin 3 1 1 2 = 5240 / 15257 ∧ relFibreMax 3 1 1 2 = 2158 / 1387 ∧
    (2 / 7 : ℝ) < 5240 / 15257 ∧ (5240 / 15257 : ℝ) ≤ feketeKrasikovFloor 3 1 := by
  have hp : Nat.Prime 3 := by decide
  have ho : 3 % 2 = 1 := by decide
  have h2m1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
  have hseed : ∀ u ∈ coprimeModP 3 1, statSeedModP 3 1 1 u = (if u = 1 then 2 / 3 else 4 / 3) := by
    let n1 : ℕ → ℝ := fun | 1 => 20/21 | 2 => 40/21 | 4 => 17/21 | 5 => 10/21 | 7 => 5/21 | 8 => 34/21 | _ => 0
    have hn1 := norm1_eq_of_two_map_table n1 hp ho one_pos fun r hr => by
      rcases coprime3_2_cases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 1) (by decide) (by decide), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inr (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 2) (by decide) (by decide), h2m1]; dsimp [n1, mul2PowP]; norm_num
    intro u hu; unfold statSeedModP; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rcases coprime3_1_cases hu with rfl | rfl
    · rw [hn1 1 (by decide), hn1 4 (by decide), hn1 7 (by decide)]; dsimp [n1]; norm_num
    · rw [hn1 2 (by decide), hn1 5 (by decide), hn1 8 (by decide)]; dsimp [n1]; norm_num
  have h1 := stat_eq_of_two_map_table (m := 0) tblP3A1M1 hp ho one_pos fun r hr => by
    rcases coprime3_2_cases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP3A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 1) (by decide) (by decide), statSyracuseDensity_zero, hseed 1 (by decide), h2m1]; dsimp [tblP3A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP3A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inr (by decide)), h2m1]; dsimp [tblP3A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP3A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 2) (by decide) (by decide), statSyracuseDensity_zero, hseed 2 (by decide), h2m1]; dsimp [tblP3A1M1, mul2PowP]; norm_num
  have h2 := stat_eq_of_two_map_table (m := 1) tblP3A1M2 hp ho one_pos fun r hr => by
    rcases coprime3_3_cases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP3A1M2, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 1) (by decide) (by decide), h1 1 (by decide), h2m1]; dsimp [tblP3A1M2, tblP3A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP3A1M2, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inr (by decide)), h2m1]; dsimp [tblP3A1M2, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP3A1M2, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 5) (by decide) (by decide), h1 5 (by decide), h2m1]; dsimp [tblP3A1M2, tblP3A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP3A1M2, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 7) (by decide) (by decide), h1 7 (by decide), h2m1]; dsimp [tblP3A1M2, tblP3A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP3A1M2, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inr (by decide)), h2m1]; dsimp [tblP3A1M2, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP3A1M2, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 2) (by decide) (by decide), h1 2 (by decide), h2m1]; dsimp [tblP3A1M2, tblP3A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP3A1M2, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 4) (by decide) (by decide), h1 4 (by decide), h2m1]; dsimp [tblP3A1M2, tblP3A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP3A1M2, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inr (by decide)), h2m1]; dsimp [tblP3A1M2, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP3A1M2, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 8) (by decide) (by decide), h1 8 (by decide), h2m1]; dsimp [tblP3A1M2, tblP3A1M1, mul2PowP]; norm_num
  have ha2 : activeTwoCoset 3 1 2 = coprimeModP 3 2 := activeTwoCoset_eq_coprimeModP_of_prim hp ho (by decide) orderOf_two_mod_3
  have ha3 : activeTwoCoset 3 1 3 = coprimeModP 3 3 := activeTwoCoset_eq_coprimeModP_of_prim hp ho (by decide) orderOf_two_mod_3
  have hr1_eval : ∀ r ∈ coprimeModP 3 2, relFibreRatio 3 1 1 1 r = tblP3A1M1 r / (if r % 3 = 1 then 2 / 3 else 4 / 3) :=
    fun r hr => by
      unfold relFibreRatio; rw [h1 r hr, show 1 - 1 = 0 by rfl, show 1 + 0 = 1 by rfl, pow_one,
        statSyracuseDensity_zero, hseed (r % 3) (coprimeModP_mem_iff.mpr
        ⟨Nat.mod_lt _ (by decide), by rw [Nat.mod_mod]; exact (coprimeModP_mem_iff.mp hr).2⟩)]
  have hr2_eval : ∀ r ∈ coprimeModP 3 3, relFibreRatio 3 1 1 2 r = tblP3A1M2 r / tblP3A1M1 (r % 9) :=
    fun r hr => by
      have h1' : ∀ x ∈ coprimeModP 3 2, statSyracuseDensity 3 1 1 1 x = tblP3A1M1 x := h1
      unfold relFibreRatio; rw [h2 r hr, show 2 - 1 = 1 by rfl, show 1 + 1 = 2 by rfl,
        show (3 : ℕ) ^ 2 = 9 by norm_num, h1' (r % 9) (coprimeModP_mem_iff.mpr
        ⟨Nat.mod_lt _ (by decide), by rw [Nat.mod_mod_of_dvd _ (by decide)]; exact (coprimeModP_mem_iff.mp hr).2⟩)]
  have hmin1 : relFibreMin 3 1 1 1 = 2 / 7 := by
    rw [relFibreMin_eq_inf' hp ho]
    refine le_antisymm ((Finset.inf'_le _ (by rw [ha2]; decide : 7 ∈ activeTwoCoset 3 1 2)).trans_eq
      (by rw [hr1_eval 7 (by decide)]; dsimp [tblP3A1M1]; norm_num)) (Finset.le_inf' _ _ fun r hr => ?_)
    rw [ha2] at hr; rw [hr1_eval r hr]
    rcases coprime3_2_cases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp [tblP3A1M1]; norm_num)
  have hmax1 : relFibreMax 3 1 1 1 = 11 / 7 := by
    rw [relFibreMax_eq_sup' hp ho]
    refine le_antisymm (Finset.sup'_le _ _ fun r hr => ?_)
      ((by rw [hr1_eval 4 (by decide)]; dsimp [tblP3A1M1]; norm_num : (11 / 7 : ℝ) = _).trans_le
        (Finset.le_sup' _ (by rw [ha2]; decide : 4 ∈ activeTwoCoset 3 1 2)))
    rw [ha2] at hr; rw [hr1_eval r hr]
    rcases coprime3_2_cases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp [tblP3A1M1]; norm_num)
  have hmin2 : relFibreMin 3 1 1 2 = 5240 / 15257 := by
    rw [relFibreMin_eq_inf' hp ho]
    refine le_antisymm ((Finset.inf'_le _ (by rw [ha3]; decide : 4 ∈ activeTwoCoset 3 1 3)).trans_eq
      (by rw [hr2_eval 4 (by decide)]; dsimp [tblP3A1M2, tblP3A1M1]; norm_num)) (Finset.le_inf' _ _ fun r hr => ?_)
    rw [ha3] at hr; rw [hr2_eval r hr]
    rcases coprime3_3_cases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (dsimp [tblP3A1M2, tblP3A1M1]; norm_num)
  have hmax2 : relFibreMax 3 1 1 2 = 2158 / 1387 := by
    rw [relFibreMax_eq_sup' hp ho]
    refine le_antisymm (Finset.sup'_le _ _ fun r hr => ?_)
      ((by rw [hr2_eval 16 (by decide)]; dsimp [tblP3A1M2, tblP3A1M1]; norm_num : (2158 / 1387 : ℝ) = _).trans_le
        (Finset.le_sup' _ (by rw [ha3]; decide : 16 ∈ activeTwoCoset 3 1 3)))
    rw [ha3] at hr; rw [hr2_eval r hr]
    rcases coprime3_3_cases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (dsimp [tblP3A1M2, tblP3A1M1]; norm_num)
  have hlb := (relFibreMin_rpow_le_feketeKrasikovFloor_and_dMax (d := 1) (m₀ := 2) hp ho one_pos
    orderOf_two_mod_9 le_rfl (by decide)).1
  simp only [Nat.cast_one, div_one, Real.rpow_one, hmin2] at hlb
  exact ⟨hmin1, hmax1, hmin2, hmax2, by norm_num, hlb⟩

/-- **Certified `p = 3, α = 2` (`q = 1/4`) witness (`r_1(1) = 4/91`, `r_1(2) = 53493568/1146723055`).** -/
theorem p3_a2_relFibre_witness :
    relFibreMin 3 2 1 1 = 4 / 91 ∧ relFibreMax 3 2 1 1 = 205 / 91 ∧
    relFibreMin 3 2 1 2 = 53493568 / 1146723055 ∧ relFibreMax 3 2 1 2 = 12598516 / 5593771 ∧
    (4 / 91 : ℝ) < 53493568 / 1146723055 ∧ (53493568 / 1146723055 : ℝ) ≤ feketeKrasikovFloor 3 2 := by
  have hp : Nat.Prime 3 := by decide
  have ho : 3 % 2 = 1 := by decide
  have hα : (0 : ℝ) < 2 := by norm_num
  have h2m2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by norm_num
  have hseed : ∀ u ∈ coprimeModP 3 1, statSeedModP 3 1 2 u = (if u = 1 then 2 / 5 else 8 / 5) := by
    let n1 : ℕ → ℝ := fun | 1 => 272/455 | 2 => 1088/455 | 4 => 257/455 | 5 => 68/455 | 7 => 17/455 | 8 => 1028/455 | _ => 0
    have hn1 := norm1_eq_of_two_map_table n1 hp ho hα fun r hr => by
      rcases coprime3_2_cases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 1) (by decide) (by decide), h2m2]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inr (by decide)), h2m2]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 2) (by decide) (by decide), h2m2]; dsimp [n1, mul2PowP]; norm_num
    intro u hu; unfold statSeedModP; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rcases coprime3_1_cases hu with rfl | rfl
    · rw [hn1 1 (by decide), hn1 4 (by decide), hn1 7 (by decide)]; dsimp [n1]; norm_num
    · rw [hn1 2 (by decide), hn1 5 (by decide), hn1 8 (by decide)]; dsimp [n1]; norm_num
  have h1 := stat_eq_of_two_map_table (m := 0) tblP3A2M1 hp ho hα fun r hr => by
    rcases coprime3_2_cases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [tblP3A2M1, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 1) (by decide) (by decide), statSyracuseDensity_zero, hseed 1 (by decide), h2m2]; dsimp [tblP3A2M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [tblP3A2M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inr (by decide)), h2m2]; dsimp [tblP3A2M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [tblP3A2M1, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 2) (by decide) (by decide), statSyracuseDensity_zero, hseed 2 (by decide), h2m2]; dsimp [tblP3A2M1, mul2PowP]; norm_num
  have h2 := stat_eq_of_two_map_table (m := 1) tblP3A2M2 hp ho hα fun r hr => by
    rcases coprime3_3_cases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [tblP3A2M2, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 1) (by decide) (by decide), h1 1 (by decide), h2m2]; dsimp [tblP3A2M2, tblP3A2M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [tblP3A2M2, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inr (by decide)), h2m2]; dsimp [tblP3A2M2, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [tblP3A2M2, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 5) (by decide) (by decide), h1 5 (by decide), h2m2]; dsimp [tblP3A2M2, tblP3A2M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [tblP3A2M2, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 7) (by decide) (by decide), h1 7 (by decide), h2m2]; dsimp [tblP3A2M2, tblP3A2M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [tblP3A2M2, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inr (by decide)), h2m2]; dsimp [tblP3A2M2, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [tblP3A2M2, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 2) (by decide) (by decide), h1 2 (by decide), h2m2]; dsimp [tblP3A2M2, tblP3A2M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [tblP3A2M2, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 4) (by decide) (by decide), h1 4 (by decide), h2m2]; dsimp [tblP3A2M2, tblP3A2M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [tblP3A2M2, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inr (by decide)), h2m2]; dsimp [tblP3A2M2, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m2]; dsimp [tblP3A2M2, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 8) (by decide) (by decide), h1 8 (by decide), h2m2]; dsimp [tblP3A2M2, tblP3A2M1, mul2PowP]; norm_num
  have ha2 : activeTwoCoset 3 1 2 = coprimeModP 3 2 := activeTwoCoset_eq_coprimeModP_of_prim hp ho (by decide) orderOf_two_mod_3
  have ha3 : activeTwoCoset 3 1 3 = coprimeModP 3 3 := activeTwoCoset_eq_coprimeModP_of_prim hp ho (by decide) orderOf_two_mod_3
  have hr1_eval : ∀ r ∈ coprimeModP 3 2, relFibreRatio 3 2 1 1 r = tblP3A2M1 r / (if r % 3 = 1 then 2 / 5 else 8 / 5) :=
    fun r hr => by
      unfold relFibreRatio; rw [h1 r hr, show 1 - 1 = 0 by rfl, show 1 + 0 = 1 by rfl, pow_one,
        statSyracuseDensity_zero, hseed (r % 3) (coprimeModP_mem_iff.mpr
        ⟨Nat.mod_lt _ (by decide), by rw [Nat.mod_mod]; exact (coprimeModP_mem_iff.mp hr).2⟩)]
  have hr2_eval : ∀ r ∈ coprimeModP 3 3, relFibreRatio 3 2 1 2 r = tblP3A2M2 r / tblP3A2M1 (r % 9) :=
    fun r hr => by
      have h1' : ∀ x ∈ coprimeModP 3 2, statSyracuseDensity 3 1 2 1 x = tblP3A2M1 x := h1
      unfold relFibreRatio; rw [h2 r hr, show 2 - 1 = 1 by rfl, show 1 + 1 = 2 by rfl,
        show (3 : ℕ) ^ 2 = 9 by norm_num, h1' (r % 9) (coprimeModP_mem_iff.mpr
        ⟨Nat.mod_lt _ (by decide), by rw [Nat.mod_mod_of_dvd _ (by decide)]; exact (coprimeModP_mem_iff.mp hr).2⟩)]
  have hmin1 : relFibreMin 3 2 1 1 = 4 / 91 := by
    rw [relFibreMin_eq_inf' hp ho]
    refine le_antisymm ((Finset.inf'_le _ (by rw [ha2]; decide : 7 ∈ activeTwoCoset 3 1 2)).trans_eq
      (by rw [hr1_eval 7 (by decide)]; dsimp [tblP3A2M1]; norm_num)) (Finset.le_inf' _ _ fun r hr => ?_)
    rw [ha2] at hr; rw [hr1_eval r hr]
    rcases coprime3_2_cases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp [tblP3A2M1]; norm_num)
  have hmax1 : relFibreMax 3 2 1 1 = 205 / 91 := by
    rw [relFibreMax_eq_sup' hp ho]
    refine le_antisymm (Finset.sup'_le _ _ fun r hr => ?_)
      ((by rw [hr1_eval 4 (by decide)]; dsimp [tblP3A2M1]; norm_num : (205 / 91 : ℝ) = _).trans_le
        (Finset.le_sup' _ (by rw [ha2]; decide : 4 ∈ activeTwoCoset 3 1 2)))
    rw [ha2] at hr; rw [hr1_eval r hr]
    rcases coprime3_2_cases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp [tblP3A2M1]; norm_num)
  have hmin2 : relFibreMin 3 2 1 2 = 53493568 / 1146723055 := by
    rw [relFibreMin_eq_inf' hp ho]
    refine le_antisymm ((Finset.inf'_le _ (by rw [ha3]; decide : 4 ∈ activeTwoCoset 3 1 3)).trans_eq
      (by rw [hr2_eval 4 (by decide)]; dsimp [tblP3A2M2, tblP3A2M1]; norm_num)) (Finset.le_inf' _ _ fun r hr => ?_)
    rw [ha3] at hr; rw [hr2_eval r hr]
    rcases coprime3_3_cases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (dsimp [tblP3A2M2, tblP3A2M1]; norm_num)
  have hmax2 : relFibreMax 3 2 1 2 = 12598516 / 5593771 := by
    rw [relFibreMax_eq_sup' hp ho]
    refine le_antisymm (Finset.sup'_le _ _ fun r hr => ?_)
      ((by rw [hr2_eval 16 (by decide)]; dsimp [tblP3A2M2, tblP3A2M1]; norm_num : (12598516 / 5593771 : ℝ) = _).trans_le
        (Finset.le_sup' _ (by rw [ha3]; decide : 16 ∈ activeTwoCoset 3 1 3)))
    rw [ha3] at hr; rw [hr2_eval r hr]
    rcases coprime3_3_cases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (dsimp [tblP3A2M2, tblP3A2M1]; norm_num)
  have hlb := (relFibreMin_rpow_le_feketeKrasikovFloor_and_dMax (d := 1) (m₀ := 2) hp ho hα
    orderOf_two_mod_9 le_rfl (by decide)).1
  simp only [Nat.cast_one, div_one, Real.rpow_one, hmin2] at hlb
  exact ⟨hmin1, hmax1, hmin2, hmax2, by norm_num, hlb⟩

/-- **Certified `p = 5, α = 1` (`q = 1/2`) witness (`r_1(1) = 2206/13981`).** -/
theorem p5_a1_relFibre_witness :
    relFibreMin 5 1 1 1 = 2206 / 13981 ∧ relFibreMax 5 1 1 1 = 35296 / 13981 ∧
    (2206 / 13981 : ℝ) ≤ feketeKrasikovFloor 5 1 := by
  have hp : Nat.Prime 5 := by decide
  have ho : 5 % 2 = 1 := by decide
  have h2m1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
  let sd : ℕ → ℝ := fun | 1 => 4/15 | 2 => 8/15 | 3 => 32/15 | 4 => 16/15 | _ => 0
  have hseed : ∀ u ∈ coprimeModP 5 1, statSeedModP 5 1 1 u = sd u := by
    let n1 : ℕ → ℝ := fun
      | 1 => 69904/209715 | 2 => 139808/209715 | 3 => 559112/209715 | 4 => 279616/209715
      | 6 => 69649/209715 | 7 => 139778/209715 | 8 => 559232/209715 | 9 => 263236/209715
      | 11 => 4369/209715 | 12 => 139298/209715 | 13 => 34952/209715 | 14 => 279556/209715
      | 16 => 69889/209715 | 17 => 131618/209715 | 18 => 526472/209715 | 19 => 17476/209715
      | 21 => 65809/209715 | 22 => 8738/209715 | 23 => 557192/209715 | 24 => 278596/209715 | _ => 0
    have hn1 := norm1_eq_of_two_map_table n1 hp ho one_pos fun r hr => by
      rcases coprime5_2_cases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 1) (by decide) (by decide), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 3) (by decide) (by decide), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inr (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 2) (by decide) (by decide), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 4) (by decide) (by decide), h2m1]; dsimp [n1, mul2PowP]; norm_num
      · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [n1, mul2PowP]; norm_num
    intro u hu; unfold statSeedModP
    rw [show Finset.range 5 = {0, 1, 2, 3, 4} by decide]
    rcases coprime5_1_cases hu with rfl|rfl|rfl|rfl
    · repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton, hn1 1 (by decide), hn1 6 (by decide), hn1 11 (by decide), hn1 16 (by decide), hn1 21 (by decide)]; dsimp [n1, sd]; norm_num
    · repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton, hn1 2 (by decide), hn1 7 (by decide), hn1 12 (by decide), hn1 17 (by decide), hn1 22 (by decide)]; dsimp [n1, sd]; norm_num
    · repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton, hn1 3 (by decide), hn1 8 (by decide), hn1 13 (by decide), hn1 18 (by decide), hn1 23 (by decide)]; dsimp [n1, sd]; norm_num
    · repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton, hn1 4 (by decide), hn1 9 (by decide), hn1 14 (by decide), hn1 19 (by decide), hn1 24 (by decide)]; dsimp [n1, sd]; norm_num
  have h1 := stat_eq_of_two_map_table (m := 0) tblP5A1M1 hp ho one_pos fun r hr => by
    rcases coprime5_2_cases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 1) (by decide) (by decide), statSyracuseDensity_zero, hseed 1 (by decide), h2m1]; dsimp [tblP5A1M1, sd, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 3) (by decide) (by decide), statSyracuseDensity_zero, hseed 3 (by decide), h2m1]; dsimp [tblP5A1M1, sd, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inr (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 2) (by decide) (by decide), statSyracuseDensity_zero, hseed 2 (by decide), h2m1]; dsimp [tblP5A1M1, sd, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
    · rw [dualCP_eq_of_hit hp ho (by decide) (r₀ := 4) (by decide) (by decide), statSyracuseDensity_zero, hseed 4 (by decide), h2m1]; dsimp [tblP5A1M1, sd, mul2PowP]; norm_num
    · rw [dualCP_eq_zero_of_miss hp ho (by decide) hr (Or.inl (by decide)), h2m1]; dsimp [tblP5A1M1, mul2PowP]; norm_num
  have ha2 : activeTwoCoset 5 1 2 = coprimeModP 5 2 := activeTwoCoset_eq_coprimeModP_of_prim hp ho (by decide) orderOf_two_mod_5
  have hr1_eval : ∀ r ∈ coprimeModP 5 2, relFibreRatio 5 1 1 1 r = tblP5A1M1 r / sd (r % 5) :=
    fun r hr => by
      unfold relFibreRatio; rw [h1 r hr, show 1 - 1 = 0 by rfl, show 1 + 0 = 1 by rfl, pow_one,
        statSyracuseDensity_zero, hseed (r % 5) (coprimeModP_mem_iff.mpr
        ⟨Nat.mod_lt _ (by decide), by rw [Nat.mod_mod]; exact (coprimeModP_mem_iff.mp hr).2⟩)]
  have hmin1 : relFibreMin 5 1 1 1 = 2206 / 13981 := by
    rw [relFibreMin_eq_inf' hp ho]
    refine le_antisymm ((Finset.inf'_le _ (by rw [ha2]; decide : 11 ∈ activeTwoCoset 5 1 2)).trans_eq
      (by rw [hr1_eval 11 (by decide)]; dsimp [tblP5A1M1, sd]; norm_num)) (Finset.le_inf' _ _ fun r hr => ?_)
    rw [ha2] at hr; rw [hr1_eval r hr]
    rcases coprime5_2_cases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (dsimp [tblP5A1M1, sd]; norm_num)
  have hmax1 : relFibreMax 5 1 1 1 = 35296 / 13981 := by
    rw [relFibreMax_eq_sup' hp ho]
    refine le_antisymm (Finset.sup'_le _ _ fun r hr => ?_)
      ((by rw [hr1_eval 1 (by decide)]; dsimp [tblP5A1M1, sd]; norm_num : (35296 / 13981 : ℝ) = _).trans_le
        (Finset.le_sup' _ (by rw [ha2]; decide : 1 ∈ activeTwoCoset 5 1 2)))
    rw [ha2] at hr; rw [hr1_eval r hr]
    rcases coprime5_2_cases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (dsimp [tblP5A1M1, sd]; norm_num)
  have hlb := (relFibreMin_rpow_le_feketeKrasikovFloor_and_dMax (d := 1) (m₀ := 1) hp ho one_pos
    orderOf_two_mod_25 le_rfl le_rfl).1
  simp only [Nat.cast_one, div_one, Real.rpow_one, hmin1] at hlb
  exact ⟨hmin1, hmax1, hlb⟩

/-! ## 4. Principal `SB #690` Conjunction (`collatz_conjecture_closed = false`) -/

/-- **Principal `SB #690` theorem (`syracuseRelFibreMonoAndModP2Tax_core`):**
Bundles relative-fibre ratio monotonicity/antitonicity, unconditional `feketeKrasikovFloor` and
`dMaxDensity` bounds, certified `p = 3, 5` exact rational witnesses, general-`p` `mod p^2`
prefix-tax (`p = 3, 5` instantiations, `mod 27` double tax, dead-class hole reduction), and
`REQ-06` `mod 9` consecutive-level disjointness (`collatz_conjecture_closed = false`). -/
theorem syracuseRelFibreMonoAndModP2Tax_core :
    (∀ (p d m : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → 0 < α → 1 ≤ d → d ≤ m →
      (∀ v ∈ activeTwoCoset p 1 (1 + (m - d)), 0 < statSyracuseDensity p 1 α (m - d) v) →
      (∀ v ∈ activeTwoCoset p 1 (1 + (m + 1 - d)), 0 < statSyracuseDensity p 1 α (m + 1 - d) v) →
      relFibreMin p α d m ≤ relFibreMin p α d (m + 1) ∧
      relFibreMax p α d (m + 1) ≤ relFibreMax p α d m) ∧
    (∀ (p d m₀ : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → 0 < α →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) → 1 ≤ d → d ≤ m₀ →
      (relFibreMin p α d m₀) ^ ((1 : ℝ) / (d : ℝ)) ≤ feketeKrasikovFloor p α) ∧
    (relFibreMin 3 1 1 1 = 2 / 7 ∧ relFibreMin 3 1 1 2 = 5240 / 15257 ∧
      relFibreMin 3 2 1 1 = 4 / 91 ∧ relFibreMin 3 2 1 2 = 53493568 / 1146723055 ∧
      relFibreMin 5 1 1 1 = 2206 / 13981) ∧
    (∀ (p M S k₁ w w' : ℕ), p.Prime → p % 2 = 1 → 2 ≤ M → 1 ≤ k₁ → k₁ ≤ S →
      orderOf (2 : ZMod p) ≤ S →
      (w : ℤ) ≡ (2 : ℤ) ^ (S - orderOf (2 : ZMod p)) [ZMOD ((p ^ 2 : ℕ) : ℤ)] →
      (w : ℤ) ≡ (2 : ℤ) ^ (S - k₁) + (p : ℤ) * (w' : ℤ) [ZMOD ((p ^ M : ℕ) : ℤ)] →
      w' ∈ bCoverSet p (M - 1) (S - k₁) → 2 * orderOf (2 : ZMod p) ≤ k₁) ∧
    (∀ (M δ w : ℕ), 2 ≤ M →
      ¬ ((w : ℤ) ≡ (2 : ℤ) ^ (2 * M + δ - 2) [ZMOD 9] ∧
         (w : ℤ) ≡ (2 : ℤ) ^ (2 * (M - 1) + δ - 2) [ZMOD 9])) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ _ hp ho hα hd hdm h0 h1 => relFibreMin_mono_and_max_anti hp ho hα hd hdm h0 h1,
   fun _ _ _ _ hp ho hα hord hd hdm =>
     (relFibreMin_rpow_le_feketeKrasikovFloor_and_dMax hp ho hα hord hd hdm).1,
   ⟨p3_a1_relFibre_witness.1, p3_a1_relFibre_witness.2.2.1,
    p3_a2_relFibre_witness.1, p3_a2_relFibre_witness.2.2.1, p5_a1_relFibre_witness.1⟩,
   fun _ _ _ _ _ _ hp ho hM hk₁ hkS hdS hw hr hw' =>
     modP2_prefix_tax_ge_two_mul_ord hp ho hM hk₁ hkS hdS hw hr hw',
   fun _ _ _ hM => req06_mod9_consecutive_levels_disjoint hM,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.KrasikovRelFibreMonotonicityAndModP2PrefixTaxCore

/- APAF Bioinformatics | KrasikovRelFibreMonotonicityAndModP2PrefixTaxCore.lean | Approved | 2026-12-27 -/
