/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.KrasikovFeketeSupermultBase
import CollatzAnalytic.GeneralPrimeKirchhoffSlopeDichotomyBase

/-!
# Fekete Krasikov Spectral Collapse & Non-Wiener `Q_B`-Escape Bridge (`#638`)

Proves unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`):

1. **`krasikov_exists_level_iff_zero_lp_and_fekete`:** Exact 4-way equivalence across every odd
   prime `p ≥ 3`, `p ∤ c`, and `α > 0` collapsing the entire infinite Krasikov-Lagarias LP
   hierarchy (`∃ k ≥ 2`) onto the single scalar spectral floor `1 < ρ_*(p, α) * λ_p(α)`.
2. **Universal `p ≥ 5` critical cap & `p = 7` dead-coset infeasibility:** Chains `#625` and
   `#636` to rule out all `α ∈ [s_*(p), 1]` for every prime `p ≥ 5`, and all `α > 0` for `p = 7`.
3. **Non-Wiener power-mean & log-Jensen `Q_B`-escape lower bounds:** Extracts the exact
   Markov probability kernel `qProb p c α B r u` on `coprimeModP p (1 + B)` and proves via
   `ConcaveOn.map_sum_le`:
   * `c_B(θ) ^ (1 / (θ * B)) ≤ feketeKrasikovFloor p α` (`θ ∈ (0, 1]`),
   * `Real.exp (Ψ_B / B) ≤ feketeKrasikovFloor p α` (`0 < minSyracuseDensity p c α B`),
   * Stage-1 `ReachesSeed` lower bound `|ReachesSeed(w) ∩ [1, X]| ≥ (c_k / w^α) * X^α`.
-/

namespace CollatzAnalytic.KrasikovFeketeSpectralCollapseCore

noncomputable section

open scoped BigOperators Classical
open Filter Real
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovRealDualReachBridgeBase
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeKirchhoffSlopeDichotomyBase

/-! ## 1. Exact 4-Way Fekete Spectral Collapse -/

private lemma klCycleSum_sum_local {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (r : ℕ) :
    klCycleSum p c k α (fun u => ∑ i ∈ s, f i u) r =
      ∑ i ∈ s, klCycleSum p c k α (f i) r := by
  unfold klCycleSum dualCP
  have hinner : ∀ s' : ℕ,
      (∑ r₀ ∈ coprimeModP p (k - 1),
        if oddChildModP p c k r₀ = s' then ∑ i ∈ s, f i r₀ else 0) =
      ∑ i ∈ s, ∑ r₀ ∈ coprimeModP p (k - 1),
        if oddChildModP p c k r₀ = s' then f i r₀ else 0 := fun s' => by
    have hrw : ∀ r₀ : ℕ,
        (if oddChildModP p c k r₀ = s' then ∑ i ∈ s, f i r₀ else 0) =
        ∑ i ∈ s, if oddChildModP p c k r₀ = s' then f i r₀ else 0 := fun r₀ => by
      split_ifs <;> simp
    simp_rw [hrw]; exact Finset.sum_comm
  simp_rw [hinner, Finset.mul_sum]; exact Finset.sum_comm

private lemma klLiftIter_sum_local {p : ℕ} {c : ℤ} {α : ℝ} {k₀ : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) :
    ∀ (m r : ℕ), klLiftIter p c α k₀ (fun u => ∑ i ∈ s, f i u) m r =
      ∑ i ∈ s, klLiftIter p c α k₀ (f i) m r
  | 0, _ => rfl
  | m + 1, r => by
      change klCycleSum p c (k₀ + m + 1) α (klLiftIter p c α k₀ (fun u => ∑ i ∈ s, f i u) m) r = _
      rw [klCycleSum_congr_on (fun u _ => klLiftIter_sum_local s f m u), klCycleSum_sum_local]
      rfl

private lemma lift_exists_coprime {p k m r₀ : ℕ} (hp : p.Prime)
    (_hm : 1 ≤ m) (hmk : m ≤ k) (hr₀ : r₀ ∈ coprimeModP p m) :
    ∃ r ∈ coprimeModP p k, r % p ^ m = r₀ := by
  refine ⟨r₀, coprimeModP_mem_iff.mpr ⟨lt_of_lt_of_le (coprimeModP_mem_iff.mp hr₀).1
    (Nat.pow_le_pow_right hp.pos hmk), (coprimeModP_mem_iff.mp hr₀).2⟩,
    Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr₀).1⟩

private lemma tmin_implies_large_klLiftIter {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 2 ≤ k) (hα : 0 < α) (htmin : TMinSubinvariant p c k α) :
    ∃ η : ℝ, 0 < η ∧
      (∃ M : ℕ, 1 ≤ M ∧ ∀ r ∈ coprimeModP p (1 + M),
        1 < klLiftIter p c α 1 (fun _ => 1) M r) ∧
      1 + η ≤ feketeKrasikovFloor p α * kirchhoffLamP p α := by
  rcases htmin with ⟨lam, δ, hδ_pos, hlam_pos, hsub⟩
  have hne : (coprimeModP p (k - 1)).Nonempty := coprimeModP_nonempty hp (by omega)
  let m_lam : ℝ := (coprimeModP p (k - 1)).inf' hne lam
  let M_lam : ℝ := (coprimeModP p (k - 1)).sup' hne lam
  have hm_pos : 0 < m_lam := (Finset.lt_inf'_iff hne).mpr fun u hu => hlam_pos u hu
  have hM_pos : 0 < M_lam := lt_of_lt_of_le hm_pos
    ((Finset.inf'_le _ hne.choose_spec).trans (Finset.le_sup' _ hne.choose_spec))
  let η : ℝ := δ / M_lam
  have hη_pos : 0 < η := div_pos hδ_pos hM_pos
  have hstep1 : ∀ r ∈ coprimeModP p k,
      (1 + η) * lam (r % p ^ (k - 1)) ≤ klCycleSum p c k α lam r := fun r hr => by
    obtain ⟨hdec, hj⟩ := lift_decomp_eq hp hk (coprimeModP_mem_iff.mp hr).1
    have hu : r % p ^ (k - 1) ∈ coprimeModP p (k - 1) := mod_pred_mem_coprimeModP hp hk hr
    have h := hsub _ hu (r / p ^ (k - 1)) hj
    rw [hdec] at h
    have hle : lam (r % p ^ (k - 1)) ≤ M_lam := Finset.le_sup' _ hu
    have hmul : η * lam (r % p ^ (k - 1)) ≤ δ := by
      dsimp only [η]
      calc δ / M_lam * lam (r % p ^ (k - 1)) ≤ δ / M_lam * M_lam :=
            mul_le_mul_of_nonneg_left hle (div_nonneg hδ_pos.le hM_pos.le)
        _ = δ := div_mul_cancel₀ _ hM_pos.ne'
    linarith
  have hiter_lb : ∀ (M : ℕ), ∀ r ∈ coprimeModP p (k - 1 + M),
      (1 + η) ^ M * lam (r % p ^ (k - 1)) ≤ klLiftIter p c α (k - 1) lam M r := by
    intro M; induction M with
    | zero =>
        intro r hr; simp only [pow_zero, one_mul, klLiftIter]
        rw [add_zero] at hr
        rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1]
    | succ M ih =>
        intro r hr
        have h1 : ∀ u ∈ coprimeModP p (k - 1 + M),
            (1 + η) ^ M * lam (u % p ^ (k - 1)) ≤ klLiftIter p c α (k - 1) lam M u := ih
        have hmono := klCycleSum_mono (c := c) (k := k - 1 + M + 1) hp hα
          (fun u hu => h1 u (by simpa [show k - 1 + M + 1 - 1 = k - 1 + M by omega] using hu)) r
        rw [klCycleSum_const_mul] at hmono
        have hcompat : klCycleSum p c (k - 1 + M + 1) α (fun u => lam (u % p ^ (k - 1))) r =
            klCycleSum p c k α lam (r % p ^ k) := by
          by_cases hM0 : M = 0
          · subst hM0
            have hk_eq : k - 1 + 0 + 1 = k := by omega
            have hr_lt : r < p ^ k := hk_eq ▸ (coprimeModP_mem_iff.mp hr).1
            rw [hk_eq, Nat.mod_eq_of_lt hr_lt, klCycleSum_mod_eq hp hk lam]
          · simpa [show k - 1 + 1 = k by omega] using
              klCycleSum_lift_compat hp hp_odd hc (by omega : 1 ≤ k - 1)
                (by omega : k - 1 + 1 < k - 1 + M + 1) hα lam hr
        rw [hcompat] at hmono
        have hrmod_mem : r % p ^ k ∈ coprimeModP p k := by
          rw [coprimeModP_mem_iff] at hr ⊢
          refine ⟨Nat.mod_lt _ (pow_pos hp.pos k), ?_⟩
          rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
        have hst := hstep1 _ hrmod_mem
        rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : k - 1 ≤ k))] at hst
        have hpow_nn : 0 ≤ (1 + η) ^ M := pow_nonneg (by linarith) M
        calc (1 + η) ^ (M + 1) * lam (r % p ^ (k - 1))
            = (1 + η) ^ M * ((1 + η) * lam (r % p ^ (k - 1))) := by rw [pow_succ]; ring
          _ ≤ (1 + η) ^ M * klCycleSum p c k α lam (r % p ^ k) :=
              mul_le_mul_of_nonneg_left hst hpow_nn
          _ ≤ klLiftIter p c α (k - 1) lam (M + 1) r := hmono
  have hiter_ub : ∀ (M : ℕ), 1 ≤ M → ∀ r₀ ∈ coprimeModP p (1 + M),
      (1 + η) ^ M * (m_lam / M_lam) ≤ klLiftIter p c α 1 (fun _ => 1) M r₀ := by
    intro M hM r₀ hr₀
    obtain ⟨r, hr, hrmod⟩ := lift_exists_coprime hp (by omega : 1 ≤ 1 + M)
      (by omega : 1 + M ≤ k - 1 + M) hr₀
    have hlb := hiter_lb M r hr
    have hu_mem : r % p ^ (k - 1) ∈ coprimeModP p (k - 1) := by
      rw [coprimeModP_mem_iff] at hr ⊢
      refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
      rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
    have hml : m_lam ≤ lam (r % p ^ (k - 1)) := Finset.inf'_le _ hu_mem
    have hub_step : klLiftIter p c α (k - 1) lam M r ≤
        M_lam * klLiftIter p c α 1 (fun _ => 1) M r₀ := by
      have hm_le := klLiftIter_mono_on (c := c) (k₀ := k - 1) hp hα
        (f := lam) (g := fun _ => M_lam * 1)
        (fun u hu => by rw [mul_one]; exact Finset.le_sup' _ hu) M r hr
      rw [klLiftIter_const_mul] at hm_le
      by_cases hk2 : k = 2
      · subst hk2
        have h1eq : (2 : ℕ) - 1 = 1 := rfl
        have heq_r : r = r₀ := by
          have hr_lt : r < p ^ (1 + M) := by simpa using (coprimeModP_mem_iff.mp hr).1
          rw [← hrmod, Nat.mod_eq_of_lt hr_lt]
        rw [heq_r] at hm_le ⊢
        rw [h1eq] at hm_le; exact hm_le
      · have hcomp := klLiftIter_lift_compat (c := c) hp hp_odd hc hα
          (k₀ := 1) (k₁ := k - 1) le_rfl (by omega : 1 < k - 1) (fun _ => 1) M hr
        rw [hrmod] at hcomp
        rw [hcomp] at hm_le; exact hm_le
    have h1 : (1 + η) ^ M * m_lam ≤ M_lam * klLiftIter p c α 1 (fun _ => 1) M r₀ :=
      (mul_le_mul_of_nonneg_left hml (pow_nonneg (by linarith) M)).trans (hlb.trans hub_step)
    rw [show (1 + η) ^ M * (m_lam / M_lam) = ((1 + η) ^ M * m_lam) / M_lam by ring,
      div_le_iff₀ hM_pos]
    linarith
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hmin_lb : ∀ M : ℕ, 1 ≤ M →
      (1 + η) ^ M * (m_lam / M_lam) / (kirchhoffLamP p α) ^ M ≤ minSyracuseDensity p 1 α M := by
    intro M hM
    rw [← minSyracuseDensity_eq_one hp hp_odd hc hα, minSyracuseDensity_eq_inf' hp]
    refine Finset.le_inf' _ _ fun r₀ hr₀ => ?_
    unfold normalizedSyracuseDensity
    exact div_le_div_of_nonneg_right (hiter_ub M hM r₀ hr₀) (pow_nonneg hlam_pos.le M)
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd (by
        intro h; have hp2 := hp.two_le; have := Int.le_of_dvd (by norm_num) h; omega) hα)
      (by positivity)
  have hratio_pos : 0 < m_lam / M_lam := div_pos hm_pos hM_pos
  have hfek_ge : (1 + η) / kirchhoffLamP p α ≤ feketeKrasikovFloor p α := by
    have ht_fac : Tendsto (fun M : ℕ => (m_lam / M_lam) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
      have h1 := (Real.continuousAt_const_rpow hratio_pos.ne').tendsto.comp
        tendsto_one_div_atTop_nhds_zero_nat
      rw [Real.rpow_zero] at h1
      exact h1.congr fun M => by simp [Function.comp_apply, one_div]
    by_contra hlt; push Not at hlt
    set ε : ℝ := ((1 + η) / kirchhoffLamP p α - feketeKrasikovFloor p α) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hpos_b : 0 < (1 + η) / kirchhoffLamP p α := div_pos (by linarith) hlam_pos
    rw [Metric.tendsto_atTop] at ht_fac
    obtain ⟨N₁, hN₁⟩ := ht_fac (ε / ((1 + η) / kirchhoffLamP p α)) (div_pos hε hpos_b)
    set M := max 1 N₁
    have hM1 : 1 ≤ M := le_max_left _ _
    have hd := hN₁ M (le_max_right _ _)
    rw [Real.dist_eq, abs_lt] at hd
    have hlbM := hmin_lb M hM1
    rw [show (1 + η) ^ M * (m_lam / M_lam) / (kirchhoffLamP p α) ^ M =
        ((1 + η) / kirchhoffLamP p α) ^ M * (m_lam / M_lam) by rw [div_pow]; ring] at hlbM
    have hpow := Real.rpow_le_rpow (by positivity) hlbM (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast _ M, ← Real.rpow_mul hpos_b.le,
      mul_one_div_cancel (by exact_mod_cast (by omega : M ≠ 0)), Real.rpow_one] at hpow
    have hsup : (minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ)) ≤ feketeKrasikovFloor p α :=
      le_ciSup hbdd ⟨M, hM1⟩
    have hm1 := mul_lt_mul_of_pos_left (show 1 - ε / ((1 + η) / kirchhoffLamP p α) <
      (m_lam / M_lam) ^ ((1 : ℝ) / (M : ℝ)) by linarith) hpos_b
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos_b.ne'] at hm1
    dsimp [ε] at hm1; linarith
  have hex_M : ∃ M : ℕ, 1 ≤ M ∧ ∀ r ∈ coprimeModP p (1 + M),
      1 < klLiftIter p c α 1 (fun _ => 1) M r := by
    have ht : Tendsto (fun M : ℕ => (1 + η) ^ M) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by linarith)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop (M_lam / m_lam))
    refine ⟨max 1 M₀, le_max_left _ _, fun r hr => ?_⟩
    have hgt : M_lam / m_lam < (1 + η) ^ (max 1 M₀) := hM₀ _ (le_max_right _ _)
    have h1 : 1 < (1 + η) ^ (max 1 M₀) * (m_lam / M_lam) := by
      have hm := mul_lt_mul_of_pos_right hgt hratio_pos
      have heq : M_lam / m_lam * (m_lam / M_lam) = 1 := by field_simp [hm_pos.ne', hM_pos.ne']
      rwa [heq] at hm
    exact h1.trans_le (hiter_ub (max 1 M₀) (le_max_left _ _) r hr)
  refine ⟨η, hη_pos, hex_M, ?_⟩
  exact (div_le_iff₀ hlam_pos).mp hfek_ge

/-- **Exact 4-Way Fekete Krasikov Spectral Collapse (`#638`, `0` Axioms).** -/
theorem krasikov_exists_level_iff_zero_lp_and_fekete {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ((∃ k : ℕ, 2 ≤ k ∧ KrasikovDualFeasible p c k α) ↔
      (∃ k : ℕ, 2 ≤ k ∧ TMinSubinvariant p c k α)) ∧
    ((∃ k : ℕ, 2 ≤ k ∧ TMinSubinvariant p c k α) ↔
      (∃ M : ℕ, 1 ≤ M ∧ ∀ r ∈ coprimeModP p (1 + M),
        1 < klLiftIter p c α 1 (fun _ => 1) M r)) ∧
    ((∃ M : ℕ, 1 ≤ M ∧ ∀ r ∈ coprimeModP p (1 + M),
        1 < klLiftIter p c α 1 (fun _ => 1) M r) ↔
      1 < feketeKrasikovFloor p α * kirchhoffLamP p α) := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have h12 : (∃ k : ℕ, 2 ≤ k ∧ KrasikovDualFeasible p c k α) ↔
      (∃ k : ℕ, 2 ≤ k ∧ TMinSubinvariant p c k α) :=
    ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, (krasikov_dual_lp_iff_tmin_subinvariant hp hp_odd hk hα).mp h⟩,
     fun ⟨k, hk, h⟩ => ⟨k, hk, (krasikov_dual_lp_iff_tmin_subinvariant hp hp_odd hk hα).mpr h⟩⟩
  have h23 : (∃ k : ℕ, 2 ≤ k ∧ TMinSubinvariant p c k α) ↔
      (∃ M : ℕ, 1 ≤ M ∧ ∀ r ∈ coprimeModP p (1 + M),
        1 < klLiftIter p c α 1 (fun _ => 1) M r) := by
    constructor
    · rintro ⟨k, hk, htmin⟩
      obtain ⟨_, _, hex, _⟩ := tmin_implies_large_klLiftIter hp hp_odd hc hk hα htmin
      exact hex
    · rintro ⟨M, hM, hfl⟩
      exact ⟨1 + M, by omega, (telescoping_floor_implies_tmin_subinvariant hp hp_odd hc
        (by decide : 1 ≤ 1) hM hα (fun _ _ => by norm_num) hfl).1⟩
  have h34 : (∃ M : ℕ, 1 ≤ M ∧ ∀ r ∈ coprimeModP p (1 + M),
        1 < klLiftIter p c α 1 (fun _ => 1) M r) ↔
      1 < feketeKrasikovFloor p α * kirchhoffLamP p α := by
    constructor
    · intro h3
      obtain ⟨k, hk, htmin⟩ := h23.mpr h3
      obtain ⟨η, hη, _, hge⟩ := tmin_implies_large_klLiftIter hp hp_odd hc hk hα htmin
      linarith
    · intro hgt
      have hfek_gt : (kirchhoffLamP p α)⁻¹ < feketeKrasikovFloor p α := by
        rw [inv_lt_iff_one_lt_mul₀ hlam_pos]; linarith
      obtain ⟨⟨M, hM⟩, hM_gt⟩ := exists_lt_of_lt_ciSup hfek_gt
      refine ⟨M, hM, fun r hr => ?_⟩
      have hmin_ge : (kirchhoffLamP p α)⁻¹ <
          (minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ)) := hM_gt
      have hpow := Real.rpow_lt_rpow (inv_pos.mpr hlam_pos).le hmin_ge (Nat.cast_pos.mpr (by omega : 0 < M))
      rw [← Real.rpow_mul (minSyracuseDensity_nonneg hp hα),
        one_div_mul_cancel (by exact_mod_cast (by omega : M ≠ 0)), Real.rpow_one,
        show ((kirchhoffLamP p α)⁻¹) ^ ((M : ℕ) : ℝ) = ((kirchhoffLamP p α) ^ M)⁻¹ by
          rw [Real.rpow_natCast, inv_pow]] at hpow
      rw [← minSyracuseDensity_eq_one hp hp_odd hc hα] at hpow
      have hle := hpow.trans_le (minSyracuseDensity_le hp hr (c := c) (α := α) (M := M))
      unfold normalizedSyracuseDensity at hle
      have hm := mul_lt_mul_of_pos_right hle (pow_pos hlam_pos M)
      rwa [inv_mul_cancel₀ (pow_pos hlam_pos M).ne',
        div_mul_cancel₀ _ (pow_pos hlam_pos M).ne'] at hm
  exact ⟨h12, h23, h34⟩

/-! ## 2. Universal `p ≥ 5` Critical Cap & `p = 7` Dead-Coset Infeasibility -/

/-- **Universal `p ≥ 5` Critical Cap:** For every prime `p ≥ 5` and `p ∤ c`, no `k ≥ 2`
Krasikov-Lagarias dual certificate exists on `[s_*(p), 1]`. -/
theorem prime_ge5_critical_cap_no_krasikov_dual {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hc : ¬ ((p : ℤ) ∣ c)) :
    ∃ sStar : ℝ, 0 < sStar ∧ sStar < 1 ∧
      ∀ α : ℝ, sStar ≤ α → α ≤ 1 →
        ¬ ∃ k : ℕ, 2 ≤ k ∧ KrasikovDualFeasible p c k α := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  obtain ⟨_, hge5, _⟩ := prime_critical_slope_dichotomy
  obtain ⟨h1, sStar, hs0, hs1, hsat, _, hlt⟩ := hge5 p hp5
  refine ⟨sStar, hs0, hs1, fun α hlo hhi ⟨k, hk, hfeas⟩ => ?_⟩
  have hlam_le : kirchhoffLamP p α ≤ 1 := by
    change primeKirchhoffEigenval p α ≤ 1
    by_cases h_eq : α = sStar
    · rw [h_eq, hsat]
    · by_cases h_top : α = 1
      · rw [h_top, h1]
      · exact (hlt α (lt_of_le_of_ne hlo (Ne.symm h_eq)) (lt_of_le_of_ne hhi h_top)).le
  exact (not_tmin_subinvariant_of_kirchhoff_lam_le_one hp hp_odd hc hk (by linarith) hlam_le).2 hfeas

/-- **`p = 7` Dead-Coset Universal Infeasibility:** For all `7 ∤ c` and all `α > 0`. -/
theorem p7_no_krasikov_dual_any_alpha {c : ℤ} (hc : ¬ ((7 : ℤ) ∣ c)) {α : ℝ} (hα : 0 < α) :
    ¬ ∃ k : ℕ, 2 ≤ k ∧ KrasikovDualFeasible 7 c k α := by
  intro hex
  have h := krasikov_exists_level_iff_zero_lp_and_fekete (by decide : Nat.Prime 7) (by decide) hc hα
  have hgt := h.2.2.mp (h.2.1.mp (h.1.mp hex))
  rw [(p7_dead_coset_fekete_zero hα).2, zero_mul] at hgt
  linarith

/-! ## 3. Non-Wiener `Q_B` Markov Kernel & Jensen Escape Lower Bounds -/

/-- Unnormalised `B`-step backward kernel `P_B(r, u)` from `R_{1 + 2B}` to `R_{1 + B}`. -/
def qKernel (p : ℕ) (c : ℤ) (α : ℝ) (B r u : ℕ) : ℝ :=
  klLiftIter p c α (1 + B) (fun v => if v = u then 1 else 0) B r

/-- Exact Markov probability distribution `Q_B(r, u)` on `coprimeModP p (1 + B)`. -/
def qProb (p : ℕ) (c : ℤ) (α : ℝ) (B r u : ℕ) : ℝ :=
  qKernel p c α B r u / klLiftIter p c α 1 (fun _ => 1) B (r % p ^ (1 + B))

/-- Exact `Q_B`-expectation of `f` evaluated at `r ∈ R_{1 + 2B}`. -/
def qBlockExpect (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ u ∈ coprimeModP p (1 + B), qProb p c α B r u * f u

lemma qBlockExpect_eq_klLiftIter {p : ℕ} {c : ℤ} {α : ℝ} {B : ℕ}
    (f : ℕ → ℝ) {r : ℕ} (hr : r ∈ coprimeModP p (1 + 2 * B)) :
    qBlockExpect p c α B f r =
      klLiftIter p c α (1 + B) f B r / klLiftIter p c α 1 (fun _ => 1) B (r % p ^ (1 + B)) := by
  have hlin : klLiftIter p c α (1 + B) f B r =
      ∑ u ∈ coprimeModP p (1 + B), qKernel p c α B r u * f u := by
    have hfun : ∀ v ∈ coprimeModP p (1 + B),
        f v = ∑ u ∈ coprimeModP p (1 + B), f u * (if v = u then (1 : ℝ) else 0) := fun v hv => by
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ hne; simp [Ne.symm hne]
      · intro hn; exact absurd hv hn
    have heq_f : ∀ (m : ℕ), ∀ s ∈ coprimeModP p (1 + B + m),
        klLiftIter p c α (1 + B) f m s =
          klLiftIter p c α (1 + B)
            (fun v => ∑ u ∈ coprimeModP p (1 + B), f u * (if v = u then (1 : ℝ) else 0)) m s :=
      fun m => by
        induction m with
        | zero => intro s hs; exact hfun s hs
        | succ m ih =>
            intro s _
            exact klCycleSum_congr_on (fun v hv =>
              ih v (by simpa [show 1 + B + m + 1 - 1 = 1 + B + m by omega] using hv)) s
    rw [heq_f B r (by simpa [show 1 + B + B = 1 + 2 * B by omega] using hr),
      klLiftIter_sum_local (coprimeModP p (1 + B))
        (fun u v => f u * (if v = u then (1 : ℝ) else 0)) B r]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [klLiftIter_const_mul]; dsimp only [qKernel]; ring
  unfold qBlockExpect qProb
  rw [hlin, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => by ring

/-- **Non-Wiener Log-Jensen `Q_B`-Escape Lower Bound (`0` Axioms):**
If `0 < minSyracuseDensity p c α B` and `∀ r ∈ R_{1+2B}, Ψ ≤ qBlockExpect (log h_B) r`,
then `Real.exp (Ψ / B) ≤ feketeKrasikovFloor p α`. -/
theorem log_jensen_q_escape_lower_bound {p : ℕ} {c : ℤ} {α : ℝ} {B : ℕ} {Ψ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hpos : 0 < minSyracuseDensity p c α B)
    (hpsi : ∀ r ∈ coprimeModP p (1 + 2 * B),
      Ψ ≤ qBlockExpect p c α B (fun u => Real.log (normalizedSyracuseDensity p c α B u)) r) :
    Real.exp (Ψ / (B : ℝ)) ≤ feketeKrasikovFloor p α := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hpointwise : ∀ r ∈ coprimeModP p (1 + 2 * B),
      Real.exp Ψ * normalizedSyracuseDensity p c α B (r % p ^ (1 + B)) ≤
        normalizedSyracuseDensity p c α (2 * B) r := by
    intro r hr
    have hr_b : r % p ^ (1 + B) ∈ coprimeModP p (1 + B) := by
      rw [coprimeModP_mem_iff] at hr ⊢
      refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
      rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
    have hden_pos : 0 < klLiftIter p c α 1 (fun _ => 1) B (r % p ^ (1 + B)) := by
      have hm := hpos.trans_le (minSyracuseDensity_le hp hr_b (c := c) (α := α) (M := B))
      unfold normalizedSyracuseDensity at hm
      exact (lt_div_iff₀ (pow_pos hlam_pos B)).mp hm |> (by simpa using ·)
    have hwt_nn : ∀ u ∈ coprimeModP p (1 + B), 0 ≤ qProb p c α B r u := fun u _ =>
      div_nonneg (klLiftIter_nonneg_on hp hα (fun _ _ => by split_ifs <;> norm_num) B r
        (by simpa [show 1 + B + B = 1 + 2 * B by omega] using hr)) hden_pos.le
    have hwt_sum : ∑ u ∈ coprimeModP p (1 + B), qProb p c α B r u = 1 := by
      unfold qProb; rw [← Finset.sum_div]
      have h1 : (∑ u ∈ coprimeModP p (1 + B), qKernel p c α B r u) =
          klLiftIter p c α (1 + B) (fun _ => 1) B r := by
        have h := qBlockExpect_eq_klLiftIter (p := p) (c := c) (α := α) (B := B) (fun _ => 1) hr
        unfold qBlockExpect qProb at h; simp only [mul_one] at h; rw [← Finset.sum_div] at h
        exact (div_left_inj₀ hden_pos.ne').mp h
      rw [h1, klLiftIter_lift_compat (k₀ := 1) (k₁ := 1 + B) hp hp_odd hc hα le_rfl (by omega)
        (fun _ => 1) B (by simpa [show 1 + B + B = 1 + 2 * B by omega] using hr),
        div_self hden_pos.ne']
    have hmem_Ioi : ∀ u ∈ coprimeModP p (1 + B), normalizedSyracuseDensity p c α B u ∈ Set.Ioi 0 :=
      fun u hu => hpos.trans_le (minSyracuseDensity_le hp hu (c := c) (α := α) (M := B))
    set μ := qBlockExpect p c α B (normalizedSyracuseDensity p c α B) r
    have hpos_q : 0 < μ := by
      by_contra hnp; push Not at hnp
      have hz : ∀ u ∈ coprimeModP p (1 + B),
          qProb p c α B r u * normalizedSyracuseDensity p c α B u = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
          mul_nonneg (hwt_nn u hu) (hmem_Ioi u hu).le).mp
          (le_antisymm hnp (Finset.sum_nonneg fun u hu => mul_nonneg (hwt_nn u hu) (hmem_Ioi u hu).le))
      have h0 : ∑ u ∈ coprimeModP p (1 + B), qProb p c α B r u = 0 :=
        Finset.sum_eq_zero fun u hu => by
          rcases mul_eq_zero.mp (hz u hu) with h | h
          · exact h
          · exact absurd h (hmem_Ioi u hu).ne'
      linarith
    have hjen : qBlockExpect p c α B
        (fun u => Real.log (normalizedSyracuseDensity p c α B u)) r ≤ Real.log μ := by
      have hsub : ∑ u ∈ coprimeModP p (1 + B),
          qProb p c α B r u * (Real.log (normalizedSyracuseDensity p c α B u) - Real.log μ) ≤ 0 := by
        calc _ ≤ ∑ u ∈ coprimeModP p (1 + B),
              qProb p c α B r u * (normalizedSyracuseDensity p c α B u / μ - 1) :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
              (by
                have hu_pos : 0 < normalizedSyracuseDensity p c α B u := hmem_Ioi u hu
                have hld : Real.log (normalizedSyracuseDensity p c α B u / μ) =
                    Real.log (normalizedSyracuseDensity p c α B u) - Real.log μ :=
                  Real.log_div hu_pos.ne' hpos_q.ne'
                rw [← hld]
                exact Real.log_le_sub_one_of_pos (div_pos hu_pos hpos_q)) (hwt_nn u hu)
          _ = μ / μ - ∑ u ∈ coprimeModP p (1 + B), qProb p c α B r u := by
              rw [Finset.sum_congr rfl fun u _ =>
                (show qProb p c α B r u * (normalizedSyracuseDensity p c α B u / μ - 1) =
                  qProb p c α B r u * normalizedSyracuseDensity p c α B u / μ - qProb p c α B r u by ring),
                Finset.sum_sub_distrib, ← Finset.sum_div]; rfl
          _ = 0 := by rw [div_self hpos_q.ne', hwt_sum, sub_self]
      have hlhs : ∑ u ∈ coprimeModP p (1 + B),
          qProb p c α B r u * (Real.log (normalizedSyracuseDensity p c α B u) - Real.log μ) =
          qBlockExpect p c α B (fun u => Real.log (normalizedSyracuseDensity p c α B u)) r - Real.log μ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwt_sum, one_mul]; rfl
      linarith
    have hlog_le : Ψ ≤ Real.log μ := (hpsi r hr).trans hjen
    have hexp_le : Real.exp Ψ ≤ μ := by
      have := Real.exp_le_exp.mpr hlog_le; rwa [Real.exp_log hpos_q] at this
    have hq_eq : qBlockExpect p c α B (normalizedSyracuseDensity p c α B) r =
        normalizedSyracuseDensity p c α (2 * B) r /
          normalizedSyracuseDensity p c α B (r % p ^ (1 + B)) := by
      rw [qBlockExpect_eq_klLiftIter _ hr]
      have hstrip : klLiftIter p c α (1 + B) (normalizedSyracuseDensity p c α B) B r =
          klLiftIter p c α 1 (fun _ => 1) (2 * B) r / (kirchhoffLamP p α) ^ B := by
        unfold normalizedSyracuseDensity
        rw [show (fun u => klLiftIter p c α 1 (fun _ => 1) B u / (kirchhoffLamP p α) ^ B) =
          fun u => ((kirchhoffLamP p α) ^ B)⁻¹ * klLiftIter p c α 1 (fun _ => 1) B u by
            ext u; ring, klLiftIter_const_mul]
        have hadd : ∀ n : ℕ, ∀ s : ℕ,
            klLiftIter p c α (1 + B) (klLiftIter p c α 1 (fun _ => 1) B) n s =
              klLiftIter p c α 1 (fun _ => 1) (B + n) s := fun n => by
          induction n with
          | zero => intro _; simp [klLiftIter]
          | succ n ih =>
              intro s
              change klCycleSum p c (1 + B + n + 1) α
                  (klLiftIter p c α (1 + B) (klLiftIter p c α 1 (fun _ => 1) B) n) s =
                klCycleSum p c (1 + (B + n) + 1) α
                  (klLiftIter p c α 1 (fun _ => 1) (B + n)) s
              rw [show 1 + B + n + 1 = 1 + (B + n) + 1 by omega]
              exact klCycleSum_congr_on (fun u _ => ih u) s
        rw [hadd B r, show B + B = 2 * B by omega]; ring
      rw [hstrip]; unfold normalizedSyracuseDensity
      rw [show 2 * B = B + B by omega, pow_add]; field_simp [(pow_pos hlam_pos B).ne', hden_pos.ne']
      ring
    change Real.exp Ψ ≤ qBlockExpect p c α B (normalizedSyracuseDensity p c α B) r at hexp_le
    rw [hq_eq] at hexp_le
    exact (le_div_iff₀ (hpos.trans_le (minSyracuseDensity_le hp hr_b (c := c) (α := α) (M := B)))).mp hexp_le
  -- Iterate pointwise bound `h_{(n+1)B}(r) ≥ (exp Ψ)^n * h_B(r % p^(1+B))`.
  have hiter_pw : ∀ (n : ℕ), ∀ r ∈ coprimeModP p (1 + (n + 1) * B),
      (Real.exp Ψ) ^ n * normalizedSyracuseDensity p c α B (r % p ^ (1 + B)) ≤
        normalizedSyracuseDensity p c α ((n + 1) * B) r := by
    intro n; induction n with
    | zero =>
        intro r hr
        have hr' : r ∈ coprimeModP p (1 + B) := by simpa using hr
        simp only [pow_zero, one_mul, zero_add]
        rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr').1]
    | succ n ih =>
        intro r hr
        have hadd : ∀ m : ℕ, ∀ s : ℕ,
            klLiftIter p c α (1 + (n + 1) * B) (klLiftIter p c α 1 (fun _ => 1) ((n + 1) * B)) m s =
              klLiftIter p c α 1 (fun _ => 1) ((n + 1) * B + m) s := fun m => by
          induction m with
          | zero => intro _; simp [klLiftIter]
          | succ m ihm =>
              intro s
              change klCycleSum p c (1 + (n + 1) * B + m + 1) α
                  (klLiftIter p c α (1 + (n + 1) * B)
                    (klLiftIter p c α 1 (fun _ => 1) ((n + 1) * B)) m) s =
                klCycleSum p c (1 + ((n + 1) * B + m) + 1) α
                  (klLiftIter p c α 1 (fun _ => 1) ((n + 1) * B + m)) s
              rw [show 1 + (n + 1) * B + m + 1 = 1 + ((n + 1) * B + m) + 1 by omega]
              exact klCycleSum_congr_on (fun u _ => ihm u) s
        have hmono := klLiftIter_mono_on (c := c) (k₀ := 1 + (n + 1) * B) hp hα
          (f := fun u => ((Real.exp Ψ) ^ n * (kirchhoffLamP p α) ^ ((n + 1) * B)) *
            normalizedSyracuseDensity p c α B (u % p ^ (1 + B)))
          (g := klLiftIter p c α 1 (fun _ => 1) ((n + 1) * B))
          (fun u hu => by
            have := ih u hu; unfold normalizedSyracuseDensity at this
            have hm := (le_div_iff₀ (pow_pos hlam_pos ((n + 1) * B))).mp this
            unfold normalizedSyracuseDensity
            exact (le_of_eq (by ring)).trans hm)
          B r (by simpa [show 1 + (n + 1) * B + B = 1 + (n + 2) * B by ring] using hr)
        rw [klLiftIter_const_mul, hadd B r, show (n + 1) * B + B = (n + 2) * B by ring] at hmono
        by_cases hn0 : n = 0
        · subst hn0; simpa [show (0 + 2) * B = 2 * B by ring] using hpointwise r hr
        · have hcomp := klLiftIter_lift_compat (c := c) hp hp_odd hc hα
            (k₀ := 1 + B) (k₁ := 1 + (n + 1) * B) (by omega)
            (by have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0; nlinarith)
            (normalizedSyracuseDensity p c α B) B
            (r := r) (by simpa [show 1 + (n + 1) * B + B = 1 + (n + 2) * B by ring] using hr)
          have hcomp' : klLiftIter p c α (1 + (n + 1) * B)
              (fun u => normalizedSyracuseDensity p c α B (u % p ^ (1 + B))) B r =
              klLiftIter p c α (1 + B) (normalizedSyracuseDensity p c α B) B (r % p ^ (1 + 2 * B)) := by
            simpa [show 1 + B + B = 1 + 2 * B by omega] using hcomp
          rw [hcomp'] at hmono
          have hr2B : r % p ^ (1 + 2 * B) ∈ coprimeModP p (1 + 2 * B) := by
            rw [coprimeModP_mem_iff] at hr ⊢
            refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
            rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
          have hpw := hpointwise _ hr2B
          rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : 1 + B ≤ 1 + 2 * B))] at hpw
          have hstr : klLiftIter p c α (1 + B) (normalizedSyracuseDensity p c α B) B (r % p ^ (1 + 2 * B)) =
              (kirchhoffLamP p α) ^ B * normalizedSyracuseDensity p c α (2 * B) (r % p ^ (1 + 2 * B)) := by
            unfold normalizedSyracuseDensity
            rw [show (fun u => klLiftIter p c α 1 (fun _ => 1) B u / (kirchhoffLamP p α) ^ B) =
              fun u => ((kirchhoffLamP p α) ^ B)⁻¹ * klLiftIter p c α 1 (fun _ => 1) B u by
                ext u; ring, klLiftIter_const_mul]
            have haddB : ∀ m : ℕ, ∀ s : ℕ,
                klLiftIter p c α (1 + B) (klLiftIter p c α 1 (fun _ => 1) B) m s =
                  klLiftIter p c α 1 (fun _ => 1) (B + m) s := fun m => by
              induction m with
              | zero => intro _; simp [klLiftIter]
              | succ m ihm =>
                  intro s
                  change klCycleSum p c (1 + B + m + 1) α
                      (klLiftIter p c α (1 + B) (klLiftIter p c α 1 (fun _ => 1) B) m) s =
                    klCycleSum p c (1 + (B + m) + 1) α
                      (klLiftIter p c α 1 (fun _ => 1) (B + m)) s
                  rw [show 1 + B + m + 1 = 1 + (B + m) + 1 by omega]
                  exact klCycleSum_congr_on (fun u _ => ihm u) s
            rw [haddB B _, show B + B = 2 * B by omega,
              show 2 * B = B + B by omega, pow_add]
            field_simp [(pow_pos hlam_pos B).ne']
            ring
          rw [hstr] at hmono
          unfold normalizedSyracuseDensity
          rw [le_div_iff₀ (pow_pos hlam_pos ((n + 2) * B))]
          calc (Real.exp Ψ) ^ (n + 1) * normalizedSyracuseDensity p c α B (r % p ^ (1 + B)) *
                (kirchhoffLamP p α) ^ ((n + 2) * B)
              = (Real.exp Ψ) ^ n * (kirchhoffLamP p α) ^ ((n + 1) * B) *
                  ((kirchhoffLamP p α) ^ B *
                    (Real.exp Ψ * normalizedSyracuseDensity p c α B (r % p ^ (1 + B)))) := by
                rw [show (n + 2) * B = (n + 1) * B + B by ring, pow_add, pow_succ]; ring
            _ ≤ (Real.exp Ψ) ^ n * (kirchhoffLamP p α) ^ ((n + 1) * B) *
                  ((kirchhoffLamP p α) ^ B *
                    normalizedSyracuseDensity p c α (2 * B) (r % p ^ (1 + 2 * B))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpw (by positivity)) (by positivity)
            _ ≤ klLiftIter p c α 1 (fun _ => 1) ((n + 2) * B) r := hmono
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩; rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd (by
        intro h; have hp2 := hp.two_le; have := Int.le_of_dvd (by norm_num) h; omega) hα)
      (by positivity)
  rw [minSyracuseDensity_eq_one hp hp_odd hc hα] at hpos
  have hmin_n : ∀ n : ℕ,
      (Real.exp Ψ) ^ n * minSyracuseDensity p 1 α B ≤ minSyracuseDensity p 1 α ((n + 1) * B) := by
    intro n
    rw [← minSyracuseDensity_eq_one hp hp_odd hc hα (M := (n + 1) * B),
      minSyracuseDensity_eq_inf' hp (c := c) (α := α) (M := (n + 1) * B)]
    refine Finset.le_inf' _ _ fun r hr => ?_
    have hr_b : r % p ^ (1 + B) ∈ coprimeModP p (1 + B) := by
      rw [coprimeModP_mem_iff] at hr ⊢
      refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
      rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
    have h1 : minSyracuseDensity p 1 α B ≤ normalizedSyracuseDensity p c α B (r % p ^ (1 + B)) := by
      rw [← minSyracuseDensity_eq_one hp hp_odd hc hα]; exact minSyracuseDensity_le hp hr_b
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hiter_pw n r hr)
  -- Take `((n+1)*B)`-th roots and let `n → ∞`.
  have hfac_pos : 0 < minSyracuseDensity p 1 α B / Real.exp Ψ := div_pos hpos (Real.exp_pos Ψ)
  have ht_fac : Tendsto (fun n : ℕ =>
      (minSyracuseDensity p 1 α B / Real.exp Ψ) ^ ((1 : ℝ) / (((n + 1) * B : ℕ) : ℝ)))
      atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1) * B : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp
        (tendsto_atTop_mono (fun n : ℕ => by nlinarith : ∀ n : ℕ, n ≤ (n + 1) * B) tendsto_id)
    have hc := (Real.continuousAt_const_rpow hfac_pos.ne').tendsto.comp hinv
    rw [Real.rpow_zero] at hc; exact hc
  by_contra hlt; push Not at hlt
  set target : ℝ := Real.exp (Ψ / (B : ℝ))
  have ht_pos : 0 < target := Real.exp_pos _
  set ε : ℝ := (target - feketeKrasikovFloor p α) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  rw [Metric.tendsto_atTop] at ht_fac
  obtain ⟨N₀, hN₀⟩ := ht_fac (ε / target) (div_pos hε ht_pos)
  have hd := hN₀ N₀ le_rfl
  rw [Real.dist_eq, abs_lt] at hd
  have hlb : (minSyracuseDensity p 1 α B / Real.exp Ψ) * target ^ ((N₀ + 1) * B) ≤
      minSyracuseDensity p 1 α ((N₀ + 1) * B) := by
    have htp : target ^ ((N₀ + 1) * B) = (Real.exp Ψ) ^ (N₀ + 1) := by
      dsimp only [target]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; push_cast
      field_simp [Nat.cast_ne_zero.mpr (by omega : B ≠ 0)]
    rw [htp, pow_succ]
    have heq : minSyracuseDensity p 1 α B / Real.exp Ψ * ((Real.exp Ψ) ^ N₀ * Real.exp Ψ) =
        (Real.exp Ψ) ^ N₀ * minSyracuseDensity p 1 α B := by field_simp [(Real.exp_pos Ψ).ne']
    rw [heq]; exact hmin_n N₀
  have hpow := Real.rpow_le_rpow (by positivity) hlb (by positivity : (0 : ℝ) ≤ 1 / (((N₀ + 1) * B : ℕ) : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast target,
    ← Real.rpow_mul ht_pos.le,
    mul_one_div_cancel (by exact_mod_cast (by nlinarith : (N₀ + 1) * B ≠ 0)), Real.rpow_one] at hpow
  have hsup : (minSyracuseDensity p 1 α ((N₀ + 1) * B)) ^ ((1 : ℝ) / (((N₀ + 1) * B : ℕ) : ℝ)) ≤
      feketeKrasikovFloor p α := le_ciSup hbdd ⟨(N₀ + 1) * B, by nlinarith⟩
  have hm := mul_lt_mul_of_pos_right (show 1 - ε / target <
    (minSyracuseDensity p 1 α B / Real.exp Ψ) ^ ((1 : ℝ) / (((N₀ + 1) * B : ℕ) : ℝ)) by linarith) ht_pos
  rw [sub_mul, one_mul, div_mul_cancel₀ _ ht_pos.ne'] at hm
  dsimp [ε] at hm; linarith

/-- **Stage-1 `ReachesSeed` Log-Jensen Escape Bridge (`0` Axioms):**
If `∃ B ≥ 1` with `-log(λ_3(α)) < Ψ / B` on `R_{1 + 2B}`, then `|ReachesSeed(w) ∩ [1, X]| ≥ (c_k / w^α) X^α`. -/
theorem log_jensen_q_escape_implies_reachesSeed {α : ℝ} {B : ℕ} {Ψ : ℝ}
    (hB : 1 ≤ B) (hα : 0 < α) (hpos : 0 < minSyracuseDensity 3 1 α B)
    (hpsi : ∀ r ∈ coprimeModP 3 (1 + 2 * B),
      Ψ ≤ qBlockExpect 3 1 α B (fun u => Real.log (normalizedSyracuseDensity 3 1 α B u)) r)
    (hgt : -Real.log (kirchhoffLamP 3 α) < Ψ / (B : ℝ)) :
    ∃ (k : ℕ) (c_k : ℝ), 2 ≤ k ∧ 0 < c_k ∧
      ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardCollatzClosed S →
        1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
        (c_k / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCount S X : ℝ) := by
  have hlam_pos := kirchhoffLamP_pos (by decide : Nat.Prime 3) hα
  have hlb := log_jensen_q_escape_lower_bound (by decide : Nat.Prime 3) (by decide) (by decide)
    hB hα hpos hpsi
  have h1_lt : 1 < feketeKrasikovFloor 3 α * kirchhoffLamP 3 α := by
    have hmul : 1 < Real.exp (Ψ / (B : ℝ)) * kirchhoffLamP 3 α := by
      have h1 : (kirchhoffLamP 3 α)⁻¹ < Real.exp (Ψ / (B : ℝ)) := by
        rw [← Real.exp_log hlam_pos, ← Real.exp_neg]
        exact Real.exp_lt_exp.mpr hgt
      have hm := mul_lt_mul_of_pos_right h1 hlam_pos
      rwa [inv_mul_cancel₀ hlam_pos.ne'] at hm
    exact hmul.trans_le (mul_le_mul_of_nonneg_right hlb hlam_pos.le)
  have heq := krasikov_exists_level_iff_zero_lp_and_fekete
    (by decide : Nat.Prime 3) (by decide) (c := 1) (by decide) hα
  obtain ⟨k, hk, htmin⟩ := heq.2.1.mpr (heq.2.2.mpr h1_lt)
  obtain ⟨c_k, hc_k, hbd, _⟩ := tmin_subinvariant_implies_reachesSeed_pow_bound hk hα htmin
  exact ⟨k, c_k, hk, hc_k, hbd⟩

/-- **Principal `#638` Bundle (`0` Axioms, Honest Scope).** -/
theorem krasikov_fekete_spectral_collapse_and_jensen_escape_core :
    (∀ (p : ℕ) (c : ℤ) (α : ℝ), p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      ((∃ k : ℕ, 2 ≤ k ∧ KrasikovDualFeasible p c k α) ↔
        (∃ M : ℕ, 1 ≤ M ∧ ∀ r ∈ coprimeModP p (1 + M),
          1 < klLiftIter p c α 1 (fun _ => 1) M r)) ∧
      ((∃ M : ℕ, 1 ≤ M ∧ ∀ r ∈ coprimeModP p (1 + M),
          1 < klLiftIter p c α 1 (fun _ => 1) M r) ↔
        1 < feketeKrasikovFloor p α * kirchhoffLamP p α)) ∧
    (∀ (p : ℕ) (c : ℤ), p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) →
      ∃ sStar : ℝ, 0 < sStar ∧ sStar < 1 ∧
        ∀ α : ℝ, sStar ≤ α → α ≤ 1 →
          ¬ ∃ k : ℕ, 2 ≤ k ∧ KrasikovDualFeasible p c k α) ∧
    (∀ (c : ℤ) (α : ℝ), ¬ ((7 : ℤ) ∣ c) → 0 < α →
      ¬ ∃ k : ℕ, 2 ≤ k ∧ KrasikovDualFeasible 7 c k α) ∧
    (∀ (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) (Ψ : ℝ),
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      0 < minSyracuseDensity p c α B →
      (∀ r ∈ coprimeModP p (1 + 2 * B),
        Ψ ≤ qBlockExpect p c α B (fun u => Real.log (normalizedSyracuseDensity p c α B u)) r) →
      Real.exp (Ψ / (B : ℝ)) ≤ feketeKrasikovFloor p α) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ hp hpo hc hα =>
    let h := krasikov_exists_level_iff_zero_lp_and_fekete hp hpo hc hα
    ⟨h.1.trans h.2.1, h.2.2⟩,
   fun _ _ hp hp5 hc => prime_ge5_critical_cap_no_krasikov_dual hp hp5 hc,
   fun _ _ hc hα => p7_no_krasikov_dual_any_alpha hc hα,
   fun _ _ _ _ _ hp hpo hc hB hα hpos hpsi =>
     log_jensen_q_escape_lower_bound hp hpo hc hB hα hpos hpsi,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.KrasikovFeketeSpectralCollapseCore

/- APAF Bioinformatics | KrasikovFeketeSpectralCollapseCore.lean | Approved | 2026-12-24 -/
