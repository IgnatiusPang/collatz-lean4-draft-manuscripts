/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.KrasikovRealDualReachBridgeBase
import CollatzAnalytic.KrasikovTelescopingLiftBase

/-!
# Multi-Scale Telescoping `T_lift` Operator, Syracuse Density Floor, & Reach Bridge (`#636`)

Proves unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`) on top of
`KrasikovTelescopingLiftBase` and `KrasikovRealDualReachBridgeBase`:

1. **`klCycleSum_telescoping_sum_sub`:** Exact telescoping identity on the cumulative dual
   `Λ_M(u) = ∑_{m < M} g_m(u % p^(k₀ + m))`:
   `A_r(Λ_M) - Λ_M(r % p^(k₀ + M - 1)) = g_M(r) - g_0(r % p^k₀)`.
2. **`telescoping_floor_implies_tmin_subinvariant`:** Pointwise floor
   `∀ r ∈ R_{k₀ + M}, g₀ (r % p^k₀) < g_M r` implies `TMinSubinvariant p c (k₀ + M) α` and
   `KrasikovDualFeasible p c (k₀ + M) α` with zero LP solver.
3. **`klCycleSum_avg_eq_kirchhoff_lam` & `normalizedSyracuseDensity_avg_eq_one`:** Exact
   average conservation with Kirchhoff eigenvalue `λ_p(α) = p^(α - 1) / (2^α - 1)`.
4. **`not_tmin_subinvariant_of_kirchhoff_lam_le_one`:** Sharp Foil-2 / critical upper cap
   (`λ_p(α) ≤ 1 → ¬ TMinSubinvariant ∧ ¬ KrasikovDualFeasible`, specialised to `p = 3, α = 1`
   and `p = 5, α = 73/100`).
5. **`subexp_normalized_floor_implies_krasikov_limit_and_reachesSeed`:** Sub-exponential lower
   bound on normalized Syracuse density `h_M` implies `∀ α ∈ (0, 1), ∃ k ≥ 2, TMinSubinvariant 3 1 k α`
   and hence `|ReachesSeed(w) ∩ [1, X]| ≥ c_{w, α} * X^α` for every live odd `w`.
-/

namespace CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovRealDualReachBridgeBase
open CollatzAnalytic.KrasikovTelescopingLiftBase

/-! ## 1. Exact Telescoping Identity & Zero-LP `TMinSubinvariant` Corollary -/

private lemma klCycleSum_sum {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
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
  simp_rw [hinner, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Exact Telescoping Identity** across all `p ≥ 3` prime, `p ∤ c`, `k₀ ≥ 1`, `M ≥ 1`, `α > 0`. -/
theorem klCycleSum_telescoping_sum_sub {p : ℕ} {c : ℤ} {k₀ M : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk₀ : 1 ≤ k₀) (hM : 1 ≤ M) (hα : 0 < α) (g₀ : ℕ → ℝ)
    {r : ℕ} (hr : r ∈ coprimeModP p (k₀ + M)) :
    klCycleSum p c (k₀ + M) α (klTelescopingLam p c α k₀ g₀ M) r -
        klTelescopingLam p c α k₀ g₀ M (r % p ^ (k₀ + M - 1)) =
      klLiftIter p c α k₀ g₀ M r - g₀ (r % p ^ k₀) := by
  have hterm : ∀ m ∈ Finset.range M,
      klCycleSum p c (k₀ + M) α (fun u => klLiftIter p c α k₀ g₀ m (u % p ^ (k₀ + m))) r =
      klLiftIter p c α k₀ g₀ (m + 1) (r % p ^ (k₀ + m + 1)) := by
    intro m hm
    have hm_lt : m < M := Finset.mem_range.mp hm
    by_cases hlast : m + 1 = M
    · have heq_k : k₀ + M = k₀ + m + 1 := by omega
      have hr_lt : r < p ^ (k₀ + m + 1) := heq_k ▸ (coprimeModP_mem_iff.mp hr).1
      rw [heq_k, Nat.mod_eq_of_lt hr_lt]
      have harg : ∀ u ∈ coprimeModP p (k₀ + m),
          klLiftIter p c α k₀ g₀ m (u % p ^ (k₀ + m)) = klLiftIter p c α k₀ g₀ m u := fun u hu => by
        rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]
      change klCycleSum p c (k₀ + m + 1) α
          (fun u => klLiftIter p c α k₀ g₀ m (u % p ^ (k₀ + m))) r =
        klCycleSum p c (k₀ + m + 1) α (klLiftIter p c α k₀ g₀ m) r
      unfold klCycleSum dualCP
      dsimp only
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ =>
        congrArg (_ * ·) (Finset.sum_congr rfl fun u hu => ?_))
      have hu' : u ∈ coprimeModP p (k₀ + m) := by
        simpa [show k₀ + m + 1 - 1 = k₀ + m by omega] using hu
      split_ifs with hcond
      · exact harg u hu'
      · rfl
    · exact klCycleSum_lift_compat hp hp_odd hc (by omega : 1 ≤ k₀ + m)
        (by omega : k₀ + m + 1 < k₀ + M) hα (klLiftIter p c α k₀ g₀ m) hr
  have hlhs : klCycleSum p c (k₀ + M) α (klTelescopingLam p c α k₀ g₀ M) r =
      ∑ m ∈ Finset.range M, klLiftIter p c α k₀ g₀ (m + 1) (r % p ^ (k₀ + m + 1)) := by
    unfold klTelescopingLam; rw [klCycleSum_sum]; exact Finset.sum_congr rfl hterm
  have hlam_rw : klTelescopingLam p c α k₀ g₀ M (r % p ^ (k₀ + M - 1)) =
      ∑ m ∈ Finset.range M, klLiftIter p c α k₀ g₀ m (r % p ^ (k₀ + m)) := by
    unfold klTelescopingLam
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < M := Finset.mem_range.mp hm
    rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : k₀ + m ≤ k₀ + M - 1))]
  rw [hlhs, hlam_rw]
  have htop : r % p ^ (k₀ + M) = r := Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1
  have hshift1 : (∑ m ∈ Finset.range M, klLiftIter p c α k₀ g₀ (m + 1) (r % p ^ (k₀ + m + 1))) +
      g₀ (r % p ^ k₀) =
      ∑ m ∈ Finset.range (M + 1), klLiftIter p c α k₀ g₀ m (r % p ^ (k₀ + m)) := by
    rw [Finset.sum_range_succ', add_zero]
    simp only [klLiftIter, add_assoc]
  have hshift2 : ∑ m ∈ Finset.range (M + 1), klLiftIter p c α k₀ g₀ m (r % p ^ (k₀ + m)) =
      (∑ m ∈ Finset.range M, klLiftIter p c α k₀ g₀ m (r % p ^ (k₀ + m))) +
        klLiftIter p c α k₀ g₀ M r := by
    rw [Finset.sum_range_succ, htop]
  linarith

private lemma klLiftIter_nonneg {p : ℕ} {c : ℤ} {k₀ : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) {g₀ : ℕ → ℝ}
    (hg0_nn : ∀ u ∈ coprimeModP p k₀, 0 ≤ g₀ u) :
    ∀ m : ℕ, ∀ r ∈ coprimeModP p (k₀ + m), 0 ≤ klLiftIter p c α k₀ g₀ m r
  | 0, r, hr => by simpa [klLiftIter] using hg0_nn r hr
  | m + 1, r, hr => by
      have ih := klLiftIter_nonneg (c := c) hp hp_odd hα hg0_nn m
      dsimp only [klLiftIter, klCycleSum]
      have hinv_pos : 0 < 1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (k₀ + m + 1)) : ℕ) : ℝ) * α) := by
        have hD : (0 : ℝ) < (Nat.totient (p ^ (k₀ + m + 1)) : ℝ) :=
          by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos _)
        linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
          (by nlinarith : -((Nat.totient (p ^ (k₀ + m + 1)) : ℕ) : ℝ) * α < 0)]
      refine mul_nonneg (inv_nonneg.mpr hinv_pos.le) (Finset.sum_nonneg fun j _ => ?_)
      refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _)) ?_
      exact dualCP_nonneg (fun u hu => ih u (by simpa [show k₀ + m + 1 - 1 = k₀ + m by omega] using hu)) _

/-- **Zero-LP Pointwise Certification:** `∀ r ∈ R_{k₀ + M}, g₀ (r % p^k₀) < g_M r` implies
both `TMinSubinvariant p c (k₀ + M) α` and `KrasikovDualFeasible p c (k₀ + M) α`. -/
theorem telescoping_floor_implies_tmin_subinvariant {p : ℕ} {c : ℤ} {k₀ M : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk₀ : 1 ≤ k₀) (hM : 1 ≤ M) (hα : 0 < α) {g₀ : ℕ → ℝ}
    (hg0_pos : ∀ u ∈ coprimeModP p k₀, 0 < g₀ u)
    (hfloor : ∀ r ∈ coprimeModP p (k₀ + M), g₀ (r % p ^ k₀) < klLiftIter p c α k₀ g₀ M r) :
    TMinSubinvariant p c (k₀ + M) α ∧ KrasikovDualFeasible p c (k₀ + M) α := by
  have hne : (coprimeModP p (k₀ + M)).Nonempty :=
    ⟨1, coprimeModP_mem_iff.mpr ⟨by
      have hp2 := hp.two_le
      have hpow := Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ k₀ + M)
      rw [pow_one] at hpow; omega, by
      have hp2 := hp.two_le
      rw [Nat.mod_eq_of_lt (by omega : 1 < p)]; decide⟩⟩
  let gap : ℕ → ℝ := fun r => klLiftIter p c α k₀ g₀ M r - g₀ (r % p ^ k₀)
  let δ : ℝ := (coprimeModP p (k₀ + M)).inf' hne gap
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun r hr => sub_pos.mpr (hfloor r hr)
  let Λ : ℕ → ℝ := klTelescopingLam p c α k₀ g₀ M
  have hΛ_pos : ∀ u ∈ coprimeModP p (k₀ + M - 1), 0 < Λ u := by
    intro u hu
    have h0_mem : u % p ^ k₀ ∈ coprimeModP p k₀ := by
      rw [coprimeModP_mem_iff] at hu ⊢
      refine ⟨Nat.mod_lt _ (pow_pos hp.pos k₀), ?_⟩
      rw [Nat.mod_mod_of_dvd u (dvd_pow_self p (by omega))]; exact hu.2
    have hterm_nn : ∀ m ∈ Finset.range M,
        0 ≤ klLiftIter p c α k₀ g₀ m (u % p ^ (k₀ + m)) := fun m hm => by
      have hm_lt : m < M := Finset.mem_range.mp hm
      have hmem : u % p ^ (k₀ + m) ∈ coprimeModP p (k₀ + m) := by
        rw [coprimeModP_mem_iff] at hu ⊢
        refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
        rw [Nat.mod_mod_of_dvd u (dvd_pow_self p (by omega))]; exact hu.2
      exact klLiftIter_nonneg hp hp_odd hα (fun v hv => (hg0_pos v hv).le) m _ hmem
    have h0_pos : 0 < klLiftIter p c α k₀ g₀ 0 (u % p ^ (k₀ + 0)) := by
      simpa [klLiftIter] using hg0_pos _ h0_mem
    exact lt_of_lt_of_le h0_pos
      (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr hM))
  have htmin : TMinSubinvariant p c (k₀ + M) α := by
    refine ⟨Λ, δ, hδ_pos, hΛ_pos, fun u hu j hj => ?_⟩
    have hr_mem : u + j * p ^ (k₀ + M - 1) ∈ coprimeModP p (k₀ + M) :=
      lift_mem_coprimeModP hp (by omega) hu hj
    have hmod_u : (u + j * p ^ (k₀ + M - 1)) % p ^ (k₀ + M - 1) = u :=
      lift_mod_pred (coprimeModP_mem_iff.mp hu).1
    have htel := klCycleSum_telescoping_sum_sub hp hp_odd hc hk₀ hM hα g₀ hr_mem
    rw [hmod_u] at htel
    have hle_gap : δ ≤ gap (u + j * p ^ (k₀ + M - 1)) := Finset.inf'_le gap hr_mem
    dsimp only [gap] at hle_gap
    linarith
  exact ⟨htmin, (krasikov_dual_lp_iff_tmin_subinvariant hp hp_odd (by omega) hα).mpr htmin⟩

/-! ## 2. Exact Average Conservation, Foil-2 Cap, & Stage-1 Sub-Exponential Reduction -/

private lemma mul2PowP_injOn {p k j : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    Set.InjOn (mul2PowP p k j) (coprimeModP p k) := by
  intro a ha b hb hab
  have hphi : j ≤ Nat.totient (p ^ k) * (j + 1) := by
    have h1 : 1 ≤ Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
    nlinarith
  set rem := Nat.totient (p ^ k) * (j + 1) - j
  have hback : ∀ x ∈ coprimeModP p k, mul2PowP p k rem (mul2PowP p k j x) = x := fun x hx => by
    unfold mul2PowP
    rw [Nat.mul_mod_mod, ← mul_assoc, ← pow_add,
      show rem + j = (j + 1) * Nat.totient (p ^ k) by
        dsimp only [rem]; rw [Nat.sub_add_cancel hphi, mul_comm]]
    have hiter : ∀ t : ℕ, (2 ^ (t * Nat.totient (p ^ k)) * x) % p ^ k = x := fun t => by
      induction t with
      | zero => simp [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx).1]
      | succ t ih =>
          rw [show (t + 1) * Nat.totient (p ^ k) = Nat.totient (p ^ k) + t * Nat.totient (p ^ k) by ring,
            pow_add, mul_assoc,
            ← Nat.mul_mod_mod (2 ^ Nat.totient (p ^ k)) (2 ^ (t * Nat.totient (p ^ k)) * x) (p ^ k),
            ih]
          exact mul2PowP_totient hp hp_odd (coprimeModP_mem_iff.mp hx).1
    exact hiter (j + 1)
  have h1 := congrArg (mul2PowP p k rem) hab
  rwa [hback a ha, hback b hb] at h1

private lemma sum_dualCP_eq {p : ℕ} {c : ℤ} {k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (f : ℕ → ℝ) :
    (∑ s ∈ coprimeModP p k, dualCP p c k f s) = ∑ u ∈ coprimeModP p (k - 1), f u := by
  unfold dualCP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hmem : oddChildModP p c k u ∈ coprimeModP p k := oddChildModP_mem hp hp_odd hc hk
  rw [Finset.sum_eq_single (oddChildModP p c k u)]
  · simp
  · intro s _ hne; split_ifs with h
    · exact absurd h.symm hne
    · rfl
  · intro hnot; exact absurd hmem hnot

/-- **Exact Average Conservation** across `R_k` with Kirchhoff eigenvalue `λ_p(α)`. -/
theorem klCycleSum_avg_eq_kirchhoff_lam {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (hα : 0 < α)
    (f : ℕ → ℝ) :
    (∑ r ∈ coprimeModP p k, klCycleSum p c k α f r) =
      (p : ℝ) * kirchhoffLamP p α * (∑ u ∈ coprimeModP p (k - 1), f u) := by
  set D := Nat.totient (p ^ k)
  have hD_pos : 0 < D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have h2α_gt : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2neg_lt : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by nlinarith : -((D : ℕ) : ℝ) * α < 0)]
  unfold klCycleSum
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hbij : ∀ j : ℕ,
      (∑ r ∈ coprimeModP p k, dualCP p c k f (mul2PowP p k j r)) =
        ∑ u ∈ coprimeModP p (k - 1), f u := fun j => by
    have himg : (coprimeModP p k).image (mul2PowP p k j) = coprimeModP p k :=
      Finset.eq_of_subset_of_card_le
        (fun s hs => by
          rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩; exact mul2PowP_mem hp hp_odd hr)
        (by rw [Finset.card_image_of_injOn (mul2PowP_injOn hp hp_odd)])
    calc
      (∑ r ∈ coprimeModP p k, dualCP p c k f (mul2PowP p k j r))
          = ∑ s ∈ (coprimeModP p k).image (mul2PowP p k j), dualCP p c k f s :=
            (Finset.sum_image (fun a ha b hb hab => mul2PowP_injOn hp hp_odd ha hb hab)).symm
      _ = ∑ s ∈ coprimeModP p k, dualCP p c k f s := by rw [himg]
      _ = ∑ u ∈ coprimeModP p (k - 1), f u := sum_dualCP_eq hp hp_odd hc hk f
  have hstep : ∀ j ∈ Finset.range D,
      (∑ r ∈ coprimeModP p k,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c k f (mul2PowP p k j r)) =
      ((2 : ℝ) ^ (-α)) ^ j * (((p : ℝ) / 2) ^ α * ∑ u ∈ coprimeModP p (k - 1), f u) := fun j _ => by
    rw [← Finset.mul_sum, hbij j]
    have hpw : ((2 : ℝ) ^ (-α)) ^ j = (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) := by
      rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    rw [hpw]; ring
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]
  have hgeom : (∑ j ∈ Finset.range D, ((2 : ℝ) ^ (-α)) ^ j) =
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) / (1 - (2 : ℝ) ^ (-α)) := by
    have h := geom_sum_eq h2neg_lt.ne D
    have hpowD : ((2 : ℝ) ^ (-α)) ^ D = (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
      rw [← Real.rpow_natCast _ D, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    rw [h, hpowD]; field_simp [sub_ne_zero.mpr h2neg_lt.ne, sub_ne_zero.mpr h2neg_lt.ne.symm]; ring
  rw [hgeom]
  have hlam_eq : (p : ℝ) * kirchhoffLamP p α = ((p : ℝ) / 2) ^ α / (1 - (2 : ℝ) ^ (-α)) := by
    unfold kirchhoffLamP
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h1 : (p : ℝ) * (p : ℝ) ^ (α - 1) = (p : ℝ) ^ α := by
      conv_lhs => arg 1; rw [← Real.rpow_one (p : ℝ)]
      rw [← Real.rpow_add hp_pos]; ring_nf
    have h2 : (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-α)) = (2 : ℝ) ^ α - 1 := by
      rw [mul_sub, mul_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
    rw [← mul_div_assoc, h1, Real.div_rpow hp_pos.le (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [(by linarith : (2 : ℝ) ^ α - 1 ≠ 0), (by linarith : 1 - (2 : ℝ) ^ (-α) ≠ 0),
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne']
    linarith
  rw [hlam_eq]
  have hden_ne : 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) ≠ 0 := hden_pos.ne'
  have hmul : (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
      ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) / (1 - (2 : ℝ) ^ (-α))) = (1 - (2 : ℝ) ^ (-α))⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
  change (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
      (((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) / (1 - (2 : ℝ) ^ (-α))) *
        (((p : ℝ) / 2) ^ α * ∑ u ∈ coprimeModP p (k - 1), f u)) = _
  rw [← mul_assoc, hmul, div_eq_mul_inv]; ring

/-- Exact unit average conservation for the normalized Syracuse density `h_M`. -/
theorem normalizedSyracuseDensity_avg_eq_one {p : ℕ} {c : ℤ} {M : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    (∑ r ∈ coprimeModP p (1 + M), normalizedSyracuseDensity p c α M r) =
      ((coprimeModP p (1 + M)).card : ℝ) := by
  have hlam_pos : 0 < kirchhoffLamP p α := by
    unfold kirchhoffLamP
    exact div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _)
      (by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα])
  have hsum : ∀ m : ℕ,
      (∑ r ∈ coprimeModP p (1 + m), klLiftIter p c α 1 (fun _ => 1) m r) =
        (kirchhoffLamP p α) ^ m * ((coprimeModP p (1 + m)).card : ℝ) := by
    intro m; induction m with
    | zero => simp [klLiftIter]
    | succ m ih =>
        have hk2 : 2 ≤ 1 + (m + 1) := by omega
        have havg := klCycleSum_avg_eq_kirchhoff_lam hp hp_odd hc hk2 hα
          (klLiftIter p c α 1 (fun _ => 1) m)
        have hsub : 1 + (m + 1) - 1 = 1 + m := by omega
        rw [hsub] at havg
        change (∑ r ∈ coprimeModP p (1 + m + 1),
            klCycleSum p c (1 + m + 1) α (klLiftIter p c α 1 (fun _ => 1) m) r) = _
        have hcard := card_coprimeModP_step hp hk2
        rw [hsub] at hcard
        have hcardR : ((coprimeModP p (1 + (m + 1))).card : ℝ) =
            (p : ℝ) * ((coprimeModP p (1 + m)).card : ℝ) := by exact_mod_cast hcard
        rw [show 1 + m + 1 = 1 + (m + 1) by omega, havg, ih, pow_succ, hcardR]; ring
  unfold normalizedSyracuseDensity
  rw [← Finset.sum_div, hsum M]
  field_simp [(pow_pos hlam_pos M).ne']

/-- **Sharp Universal Upper Cap:** whenever `λ_p(α) ≤ 1`, neither `TMinSubinvariant` nor
`KrasikovDualFeasible` holds for any `k ≥ 2`. -/
theorem not_tmin_subinvariant_of_kirchhoff_lam_le_one {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 2 ≤ k) (hα : 0 < α) (hlam_le : kirchhoffLamP p α ≤ 1) :
    ¬ TMinSubinvariant p c k α ∧ ¬ KrasikovDualFeasible p c k α := by
  have hno_tmin : ¬ TMinSubinvariant p c k α := by
    rintro ⟨lam, δ, hδ_pos, hlam_pos, hsub⟩
    have hineq : ∀ r ∈ coprimeModP p k,
        lam (r % p ^ (k - 1)) + δ ≤ klCycleSum p c k α lam r := fun r hr => by
      obtain ⟨hdecomp, hj_lt⟩ := lift_decomp_eq hp hk (coprimeModP_mem_iff.mp hr).1
      have hu_mem : r % p ^ (k - 1) ∈ coprimeModP p (k - 1) := mod_pred_mem_coprimeModP hp hk hr
      have h := hsub _ hu_mem (r / p ^ (k - 1)) hj_lt
      rwa [hdecomp] at h
    have hsum_le := Finset.sum_le_sum hineq
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      klCycleSum_avg_eq_kirchhoff_lam hp hp_odd hc hk hα lam] at hsum_le
    have hbi : (coprimeModP p (k - 1)).biUnion
        (fun u => (coprimeModP p k).filter (fun r => r % p ^ (k - 1) = u)) = coprimeModP p k := by
      ext r; rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨_, _, hr⟩; exact (Finset.mem_filter.mp hr).1
      · intro hr
        exact ⟨r % p ^ (k - 1), mod_pred_mem_coprimeModP hp hk hr, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
    have hdisj : (coprimeModP p (k - 1) : Set ℕ).PairwiseDisjoint
        (fun u => (coprimeModP p k).filter (fun r => r % p ^ (k - 1) = u)) := by
      intro u₁ _ u₂ _ hne; refine Finset.disjoint_left.mpr ?_
      intro r h1 h2; rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    have hlhs_eq : (∑ r ∈ coprimeModP p k, lam (r % p ^ (k - 1))) =
        (p : ℝ) * ∑ u ∈ coprimeModP p (k - 1), lam u := by
      rw [← hbi, Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hcard_f : ((coprimeModP p k).filter (fun r => r % p ^ (k - 1) = u)).card = p := by
        have heq_f : (coprimeModP p k).filter (fun r => r % p ^ (k - 1) = u) =
            (Finset.range p).image (fun j => u + j * p ^ (k - 1)) := by
          ext r; rw [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨hr, hmod⟩
            obtain ⟨hdecomp, hj_lt⟩ := lift_decomp_eq hp hk (coprimeModP_mem_iff.mp hr).1
            exact ⟨r / p ^ (k - 1), Finset.mem_range.mpr hj_lt, by rw [← hmod]; exact hdecomp⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨lift_mem_coprimeModP hp hk hu (Finset.mem_range.mp hj),
              lift_mod_pred (coprimeModP_mem_iff.mp hu).1⟩
        rw [heq_f, Finset.card_image_of_injOn]
        · exact Finset.card_range p
        · intro j₁ _ j₂ _ h
          have hpos : 0 < p ^ (k - 1) := pow_pos hp.pos _
          nlinarith
      have hconst : (∑ r ∈ (coprimeModP p k).filter (fun r => r % p ^ (k - 1) = u),
          lam (r % p ^ (k - 1))) =
          ∑ _r ∈ (coprimeModP p k).filter (fun r => r % p ^ (k - 1) = u), lam u :=
        Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      rw [hconst, Finset.sum_const, hcard_f, nsmul_eq_mul]
    rw [hlhs_eq] at hsum_le
    have hlam_sum_nn : 0 ≤ ∑ u ∈ coprimeModP p (k - 1), lam u :=
      Finset.sum_nonneg fun u hu => (hlam_pos u hu).le
    have hcard_pos : (0 : ℝ) < ((coprimeModP p k).card : ℝ) := by
      exact_mod_cast (by
        rw [card_coprimeModP_eq_totient hp (by omega)]
        exact Nat.totient_pos.mpr (pow_pos hp.pos k))
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hcap : (p : ℝ) * kirchhoffLamP p α * (∑ u ∈ coprimeModP p (k - 1), lam u) ≤
        (p : ℝ) * (∑ u ∈ coprimeModP p (k - 1), lam u) := by
      simpa [mul_one] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_le hp_pos.le) hlam_sum_nn
    nlinarith
  exact ⟨hno_tmin, fun hkld => hno_tmin ((krasikov_dual_lp_iff_tmin_subinvariant hp hp_odd hk hα).mp hkld)⟩

/-- **Universal Stage-1 Sub-Exponential Reduction:** any sub-exponential lower bound on `h_M`
forces `∃ k ≥ 2, TMinSubinvariant p c k α ∧ KrasikovDualFeasible p c k α` whenever `λ_p(α) > 1`. -/
theorem subexp_normalized_floor_implies_krasikov_limit_and_reachesSeed
    {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    {α : ℝ} (hα : 0 < α) (hlam_gt1 : 1 < kirchhoffLamP p α)
    (hsubexp : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ M : ℕ, 1 ≤ M ∧ ∀ r ∈ coprimeModP p (1 + M),
        (1 - ε) ^ M < normalizedSyracuseDensity p c α M r) :
    ∃ k : ℕ, 2 ≤ k ∧ TMinSubinvariant p c k α ∧ KrasikovDualFeasible p c k α := by
  let ε : ℝ := 1 - (kirchhoffLamP p α)⁻¹
  have hlam_pos : 0 < kirchhoffLamP p α := by linarith
  have hε_pos : 0 < ε := by
    dsimp only [ε]; linarith [inv_lt_one_of_one_lt₀ hlam_gt1]
  have hε_lt1 : ε < 1 := by
    dsimp only [ε]; linarith [inv_pos.mpr hlam_pos]
  obtain ⟨M, hM, hlb⟩ := hsubexp ε hε_pos hε_lt1
  have hfloor : ∀ r ∈ coprimeModP p (1 + M), 1 < klLiftIter p c α 1 (fun _ => 1) M r := by
    intro r hr
    have h := hlb r hr
    unfold normalizedSyracuseDensity at h
    rw [show 1 - ε = (kirchhoffLamP p α)⁻¹ by dsimp only [ε]; ring, inv_pow] at h
    have hm := mul_lt_mul_of_pos_right h (pow_pos hlam_pos M)
    rw [inv_mul_cancel₀ (pow_pos hlam_pos M).ne', div_mul_cancel₀ _ (pow_pos hlam_pos M).ne'] at hm
    exact hm
  obtain ⟨htmin, hkld⟩ := telescoping_floor_implies_tmin_subinvariant hp hp_odd hc
    (by decide : 1 ≤ 1) hM hα (fun _ _ => by norm_num) hfloor
  exact ⟨1 + M, by omega, htmin, hkld⟩

/-! ## 3. Principal Declaration (`#636`) -/

/-- **Principal `#636` Bundle (`0` Axioms, Honest Scope).** -/
theorem krasikov_telescoping_syracuse_floor_and_reach_bridge_core :
    (∀ (p : ℕ) (c : ℤ) (m k : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      1 ≤ m → m + 1 < k → 0 < α → ∀ (f : ℕ → ℝ) (r : ℕ), r ∈ coprimeModP p k →
        klCycleSum p c k α (fun u => f (u % p ^ m)) r =
          klCycleSum p c (m + 1) α f (r % p ^ (m + 1))) ∧
    (∀ (p : ℕ) (c : ℤ) (k₀ M : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      1 ≤ k₀ → 1 ≤ M → 0 < α → ∀ (g₀ : ℕ → ℝ),
        (∀ u ∈ coprimeModP p k₀, 0 < g₀ u) →
        (∀ r ∈ coprimeModP p (k₀ + M), g₀ (r % p ^ k₀) < klLiftIter p c α k₀ g₀ M r) →
        TMinSubinvariant p c (k₀ + M) α ∧ KrasikovDualFeasible p c (k₀ + M) α) ∧
    (∀ (p : ℕ) (c : ℤ) (M : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      (∑ r ∈ coprimeModP p (1 + M), normalizedSyracuseDensity p c α M r) =
        ((coprimeModP p (1 + M)).card : ℝ)) ∧
    (∀ (c : ℤ) (k : ℕ), ¬ ((3 : ℤ) ∣ c) → 2 ≤ k →
      ¬ TMinSubinvariant 3 c k 1 ∧ ¬ KrasikovDualFeasible 3 c k 1) ∧
    (∀ (c : ℤ) (k : ℕ), ¬ ((5 : ℤ) ∣ c) → 2 ≤ k →
      ¬ TMinSubinvariant 5 c k ((73 : ℝ) / 100) ∧
        ¬ KrasikovDualFeasible 5 c k ((73 : ℝ) / 100)) ∧
    (∀ (k : ℕ) (α : ℝ), 2 ≤ k → 0 < α → TMinSubinvariant 3 1 k α →
      ∃ c_k : ℝ, 0 < c_k ∧
        ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardCollatzClosed S →
          1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
          (c_k / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCount S X : ℝ)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  refine ⟨fun _ _ _ _ _ hp hpo hc hm hmk hα f _ hr => klCycleSum_lift_compat hp hpo hc hm hmk hα f hr,
    fun _ _ _ _ _ hp hpo hc hk0 hM hα _ hg0 hf => telescoping_floor_implies_tmin_subinvariant hp hpo hc hk0 hM hα hg0 hf,
    fun _ _ _ _ hp hpo hc hα => normalizedSyracuseDensity_avg_eq_one hp hpo hc hα,
    fun _ _ hc hk => not_tmin_subinvariant_of_kirchhoff_lam_le_one (by decide) (by decide) hc hk
      (by norm_num) (by unfold kirchhoffLamP; norm_num),
    fun _ _ hc hk => not_tmin_subinvariant_of_kirchhoff_lam_le_one (by decide) (by decide) hc hk
      (by norm_num) ?_,
    fun _ _ hk hα htmin => let ⟨c_k, hc, hbd, _⟩ := tmin_subinvariant_implies_reachesSeed_pow_bound hk hα htmin
      ⟨c_k, hc, hbd⟩,
    ⟨false, rfl⟩⟩
  unfold kirchhoffLamP
  have hf := foil_f_div5_mellin_pf_strictly_below_one
  have h2α_gt : 1 < (2 : ℝ) ^ ((73 : ℝ) / 100) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hrew : (2 : ℝ) ^ (-(73 : ℝ) / 100) +
      (1 / 5 : ℝ) * ((5 : ℝ) / 2) ^ ((73 : ℝ) / 100) =
      (1 + (5 : ℝ) ^ ((73 : ℝ) / 100 - 1)) / (2 : ℝ) ^ ((73 : ℝ) / 100) := by
    have hneg : (2 : ℝ) ^ (-(73 : ℝ) / 100) = 1 / (2 : ℝ) ^ ((73 : ℝ) / 100) := by
      rw [show -(73 : ℝ) / 100 = -((73 : ℝ) / 100) by ring, Real.rpow_neg (by norm_num), one_div]
    have h52 : (1 / 5 : ℝ) * ((5 : ℝ) / 2) ^ ((73 : ℝ) / 100) =
        (5 : ℝ) ^ ((73 : ℝ) / 100 - 1) / (2 : ℝ) ^ ((73 : ℝ) / 100) := by
      rw [Real.div_rpow (by norm_num) (by norm_num),
        show (5 : ℝ) ^ ((73 : ℝ) / 100 - 1) = (5 : ℝ) ^ ((73 : ℝ) / 100) / 5 by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one]]
      ring
    rw [hneg, h52, add_div]
  rw [hrew, div_lt_one (by linarith)] at hf
  rw [div_le_one (by linarith)]
  linarith

end

end CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore

/- APAF Bioinformatics | KrasikovTelescopingAndSyracuseFloorBridgeCore.lean | Approved | 2026-12-24 -/
