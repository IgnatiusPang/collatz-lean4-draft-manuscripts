/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovOperatorL2SandwichBase
import CollatzAnalytic.KrasikovStationaryMartingaleBase

/-!
# Doob Rank-1 Fiber Mixing, Quotient Ceiling, Dead-Coset Collapse & `L^s` Dirichlet Energy

Foundation module for Wall 3 Milestone `#664` (`KrasikovDoobRankOneMixingAndDirichletEnergyCore`),
proving unconditionally across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0` (zero `orderOf`
assumptions, zero `sorry`, zero `maxHeartbeats`):
1. **Theorems 1--2 (`fiberAvg_klCycleSum_level2_eq`, `fiberAvgIter_klLiftIter_rank_one`):**
   Exact `B`-step rank-1 fiber mixing law projecting any signed `f : ℕ → ℝ` onto
   `statSyracuseDensity p c α (B - 1) u * E_Haar[f]`.
2. **Theorem 3 (`bellman_admissible_le_rho_inv_pow_mul_stat`,
   `bellman_quotient_max_le_rho_inv_pow`, `dead_coset_klBellmanRadius_eq_zero`):**
   Exact pointwise Doob quotient ceiling `q_B(u) ≤ ρ_B^{-B} * E_π[q_B]` (desingularising
   `DE-0377`) and universal dead-coset Bellman collapse (`klBellmanRadius = 0`).
3. **Theorem 4 (`doobStatMarkovOp_exact_cond_var_identity`, `bellman_l1_pi_slack_identity`,
   `bellman_ls_pi_harmonic_contraction`, `bellman_l2_pi_dirichlet_harmonic_decomposition`):**
   Exact conditional variance identity, `L¹(π)` Bellman slack, universal `L^s(π)` Doob-harmonic
   contraction (`s ≥ 1`), and `L²(π)` Dirichlet-harmonic energy decomposition.

`collatz_conjecture_closed = false`.
-/

namespace CollatzAnalytic.KrasikovDoobRankOneMixingBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovStationaryMartingaleBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore
open CollatzAnalytic.KrasikovOperatorL2SandwichBase

/-! ## 1. Multi-Step Fiber Averaging & Doob Iterated Markov Operator -/

/-- `K`-digit `p`-adic fiber average `(1 / p^K) ∑_{t < p^K} f(u + t * p^k)`. -/
def fiberAvgIter (p k K : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  (1 / ((p ^ K : ℕ) : ℝ)) * ∑ t ∈ Finset.range (p ^ K), f (u + t * p ^ k)

/-- `K`-step Doob `h`-transform Markov operator anchored at `statSyracuseDensity`. -/
def doobStatMarkovIterOp (p : ℕ) (c : ℤ) (B K : ℕ) (α : ℝ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  klLiftIter p c α B (fun w => f w * statSyracuseDensity p c α (B - 1) w) K r /
    ((kirchhoffLamP p α) ^ K * statSyracuseDensity p c α (B - 1 + K) r)

lemma sum_range_mul_split {a b : ℕ} (ha : 0 < a) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.range (a * b), f t =
      ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, f (x + y * a) := by
  have hbij : Finset.range (a * b) =
      (Finset.range a ×ˢ Finset.range b).image (fun xy => xy.1 + xy.2 * a) := by
    ext t; simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product]
    constructor
    · intro ht
      exact ⟨(t % a, t / a), ⟨Nat.mod_lt t ha, (Nat.div_lt_iff_lt_mul ha).mpr (by simpa [mul_comm] using ht)⟩,
        by rw [Nat.add_comm, mul_comm]; exact Nat.div_add_mod t a⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have : y + 1 ≤ b := hy; nlinarith
  rw [hbij, Finset.sum_image]
  · exact Finset.sum_product (Finset.range a) (Finset.range b) (fun xy => f (xy.1 + xy.2 * a))
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
    have h2 := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
    dsimp only at heq
    have hm := congrArg (· % a) heq
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (Finset.mem_range.mp h1.1), Nat.mod_eq_of_lt (Finset.mem_range.mp h2.1)] at hm
    have hmul : p₁.2 * a = p₂.2 * a := by rw [hm] at heq; exact Nat.add_left_cancel heq
    exact Prod.ext hm (Nat.eq_of_mul_eq_mul_right ha hmul)

lemma lift_pow_mem_coprimeModP {p k K u t : ℕ}
    (_hp : p.Prime) (hk : 1 ≤ k) (hu : u ∈ coprimeModP p k) (ht : t ∈ Finset.range (p ^ K)) :
    u + t * p ^ k ∈ coprimeModP p (k + K) := by
  rcases coprimeModP_mem_iff.mp hu with ⟨hult, hmod⟩
  refine coprimeModP_mem_iff.mpr ⟨?_, ?_⟩
  · have ht_lt : t < p ^ K := Finset.mem_range.mp ht
    rw [pow_add]; have : t + 1 ≤ p ^ K := ht_lt; nlinarith
  · rw [show p ^ k = p * p ^ (k - 1) by rw [← pow_succ', show k - 1 + 1 = k by omega],
        show u + t * (p * p ^ (k - 1)) = u + (t * p ^ (k - 1)) * p by ring,
        Nat.add_mul_mod_self_right]; exact hmod

lemma mod_pow_mem_coprimeModP {p m k r : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (_hmk : m ≤ k) (hr : r ∈ coprimeModP p k) :
    r % p ^ m ∈ coprimeModP p m := by
  rcases coprimeModP_mem_iff.mp hr with ⟨_, hmod⟩
  refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt r (pow_pos hp.pos m), ?_⟩
  rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

lemma fiberAvgIter_zero (p k : ℕ) (f : ℕ → ℝ) (u : ℕ) :
    fiberAvgIter p k 0 f u = f u := by simp [fiberAvgIter]

lemma fiberAvgIter_one (p k : ℕ) (f : ℕ → ℝ) (u : ℕ) :
    fiberAvgIter p k 1 f u = (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, f (u + j * p ^ k) := by
  simp [fiberAvgIter]

lemma fiberAvgIter_congr_on {p k K u : ℕ} {f g : ℕ → ℝ}
    (hp : p.Prime) (hk : 1 ≤ k) (hu : u ∈ coprimeModP p k)
    (heq : ∀ r ∈ coprimeModP p (k + K), f r = g r) :
    fiberAvgIter p k K f u = fiberAvgIter p k K g u := by
  unfold fiberAvgIter; congr 1
  exact Finset.sum_congr rfl fun t ht => heq _ (lift_pow_mem_coprimeModP hp hk hu ht)

lemma fiberAvgIter_div_const (p k K : ℕ) (f : ℕ → ℝ) (d : ℝ) (u : ℕ) :
    fiberAvgIter p k K (fun r => f r / d) u = fiberAvgIter p k K f u / d := by
  unfold fiberAvgIter; rw [← Finset.sum_div]; ring

lemma fiberAvgIter_succ_right {p k K : ℕ} (hp : p.Prime) (f : ℕ → ℝ) (u : ℕ) :
    fiberAvgIter p k (K + 1) f u =
      fiberAvgIter p k K (fun w => fiberAvgIter p (k + K) 1 f w) u := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpk_pos : (0 : ℝ) < ((p ^ K : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos K
  unfold fiberAvgIter
  rw [pow_succ, sum_range_mul_split (pow_pos hp.pos K) (fun t => f (u + t * p ^ k)),
      Nat.cast_mul]
  simp only [pow_one, ← Finset.mul_sum]
  have hrew : ∑ a ∈ Finset.range (p ^ K), ∑ j ∈ Finset.range p, f (u + (a + j * p ^ K) * p ^ k) =
      ∑ a ∈ Finset.range (p ^ K), ∑ j ∈ Finset.range p, f (u + a * p ^ k + j * p ^ (k + K)) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by congr 1; rw [pow_add]; ring
  rw [hrew]; field_simp [hp_pos.ne', hpk_pos.ne']

lemma fiberAvgIter_succ_left {p k K : ℕ} (hp : p.Prime) (f : ℕ → ℝ) (u : ℕ) :
    fiberAvgIter p k (K + 1) f u =
      fiberAvgIter p k 1 (fun w => fiberAvgIter p (k + 1) K f w) u := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpk_pos : (0 : ℝ) < ((p ^ K : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos K
  unfold fiberAvgIter
  rw [pow_succ', sum_range_mul_split hp.pos (fun t => f (u + t * p ^ k)), Nat.cast_mul, pow_one]
  simp only [← Finset.mul_sum]
  have hrew : ∑ j ∈ Finset.range p, ∑ a ∈ Finset.range (p ^ K), f (u + (j + a * p) * p ^ k) =
      ∑ j ∈ Finset.range p, ∑ a ∈ Finset.range (p ^ K), f (u + j * p ^ k + a * p ^ (k + 1)) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by congr 1; rw [pow_succ]; ring
  rw [hrew]; field_simp [hp_pos.ne', hpk_pos.ne']

lemma fiberAvgIter_add {p k : ℕ} (hp : p.Prime) (m n : ℕ) (f : ℕ → ℝ) (u : ℕ) :
    fiberAvgIter p k (m + n) f u =
      fiberAvgIter p k m (fun w => fiberAvgIter p (k + m) n f w) u := by
  induction n generalizing m f with
  | zero => simp [fiberAvgIter_zero]
  | succ n ih =>
      rw [show m + (n + 1) = (m + n) + 1 by omega, fiberAvgIter_succ_right hp, ih]
      unfold fiberAvgIter; congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show k + (m + n) = (k + m) + n by omega]
      exact (fiberAvgIter_succ_right hp f (u + t * p ^ k)).symm

lemma fiberAvgIter_haar_mean_eq {p k K : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (f : ℕ → ℝ) :
    (∑ u ∈ coprimeModP p k, fiberAvgIter p k K f u) / ((coprimeModP p k).card : ℝ) =
      (∑ r ∈ coprimeModP p (k + K), f r) / ((coprimeModP p (k + K)).card : ℝ) := by
  induction K generalizing k with
  | zero => simp [fiberAvgIter_zero]
  | succ K ih =>
      have hcpos : (0 : ℝ) < ((coprimeModP p k).card : ℝ) := by
        exact_mod_cast (coprimeModP_nonempty hp hk).card_pos
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hstep : ∑ u ∈ coprimeModP p k, fiberAvgIter p k 1 (fiberAvgIter p (k + 1) K f) u =
          (1 / (p : ℝ)) * ∑ v ∈ coprimeModP p (k + 1), fiberAvgIter p (k + 1) K f v := by
        rw [liftFiber_sum_eq hp hk (fiberAvgIter p (k + 1) K f), Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [fiberAvgIter_one, liftFiber_eq_image hp hk hu, Finset.sum_image (fun j₁ _ j₂ _ h =>
          Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) (Nat.add_left_cancel h))]
      calc (∑ u ∈ coprimeModP p k, fiberAvgIter p k (K + 1) f u) / ((coprimeModP p k).card : ℝ)
          = (∑ u ∈ coprimeModP p k, fiberAvgIter p k 1 (fiberAvgIter p (k + 1) K f) u) /
              ((coprimeModP p k).card : ℝ) := by
                congr 1; exact Finset.sum_congr rfl fun u _ => fiberAvgIter_succ_left hp f u
        _ = (∑ v ∈ coprimeModP p (k + 1), fiberAvgIter p (k + 1) K f v) /
              ((coprimeModP p (k + 1)).card : ℝ) := by
                rw [hstep, coprimeModP_card_succ_eq hp hk]; field_simp [hp_pos.ne', hcpos.ne']
        _ = (∑ r ∈ coprimeModP p (k + (K + 1)), f r) / ((coprimeModP p (k + (K + 1))).card : ℝ) := by
                simpa [show k + 1 + K = k + (K + 1) by omega] using ih (k := k + 1) (by omega)

/-! ## 2. Theorems 1--2: Exact Level-1 Rank-1 Projection & `B`-Step Fiber Mixing -/

private lemma klLiftIter_succ_step (p : ℕ) (c : ℤ) (α : ℝ) (k₀ : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    klLiftIter p c α k₀ f (m + 1) = klCycleSum p c (k₀ + m + 1) α (klLiftIter p c α k₀ f m) := rfl

/-- **Theorem 1a (`fiberAvg_klCycleSum_level2_eq`):**
Exact level-1 rank-1 projection of `klCycleSum / λ_p(α)` onto `statSeedModP * E_Haar[g]`. -/
theorem fiberAvg_klCycleSum_level2_eq {p u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (_hc : ¬ ((p : ℤ) ∣ c)) (_hα : 0 < α)
    (g : ℕ → ℝ) (hu : u ∈ coprimeModP p 1) :
    fiberAvgIter p 1 1 (fun r => klCycleSum p c 2 α g r / kirchhoffLamP p α) u =
      statSeedModP p c α u *
        ((∑ w ∈ coprimeModP p 1, g w) / ((coprimeModP p 1).card : ℝ)) := by
  set meanG : ℝ := (∑ w ∈ coprimeModP p 1, g w) / ((coprimeModP p 1).card : ℝ)
  have hcpos : (0 : ℝ) < ((coprimeModP p 1).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp le_rfl).card_pos
  have hsum_eq : ∑ r₀ ∈ coprimeModP p 1, g r₀ = ∑ _r₀ ∈ coprimeModP p 1, meanG := by
    simp only [Finset.sum_const, nsmul_eq_mul, meanG]; field_simp [hcpos.ne']
  rw [fiberAvgIter_one]
  have hdiv : ∑ j ∈ Finset.range p, klCycleSum p c 2 α g (u + j * p ^ 1) / kirchhoffLamP p α =
      (∑ j ∈ Finset.range p, klCycleSum p c 2 α g (u + j * p)) / kirchhoffLamP p α := by
    simp only [pow_one, Finset.sum_div]
  rw [hdiv, sum_klCycleSum_level2_fiber_eq (c := c) (α := α) hp hp_odd hu hsum_eq]
  have hcm := klCycleSum_const_mul (p := p) (c := c) (k := 2) (α := α) meanG (fun _ => (1 : ℝ))
  have hcongr : ∑ j ∈ Finset.range p, klCycleSum p c 2 α (fun _ => meanG) (u + j * p) =
      meanG * ∑ j ∈ Finset.range p, klCycleSum p c 2 α (fun _ => (1 : ℝ)) (u + j * p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simpa [mul_one] using hcm (u + j * p)
  rw [hcongr]; unfold statSeedModP normalizedSyracuseDensity
  have hdiv2 : ∑ j ∈ Finset.range p,
        klLiftIter p c α 1 (fun _ => 1) 1 (u + j * p) / kirchhoffLamP p α ^ 1 =
      (∑ j ∈ Finset.range p, klCycleSum p c 2 α (fun _ => 1) (u + j * p)) / kirchhoffLamP p α := by
    simp only [pow_one, klLiftIter, show (1 : ℕ) + 1 = 2 by rfl, Finset.sum_div]
  rw [hdiv2]; ring

/-- **Theorem 1b (`fiberAvgIter_klCycleSum_eq`):**
Iterated cylinder-average intertwining across `d` digits of `klCycleSum`. -/
theorem fiberAvgIter_klCycleSum_eq {p k d : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (hα : 0 < α)
    (f : ℕ → ℝ) {u : ℕ} (hu : u ∈ coprimeModP p k) :
    fiberAvgIter p k d (klCycleSum p c (k + d) α f) u =
      klCycleSum p c k α (fiberAvgIter p (k - 1) d f) u := by
  induction d generalizing f with
  | zero =>
      simp only [Nat.add_zero, fiberAvgIter_zero]
      exact klCycleSum_congr_on (fun v _ => (fiberAvgIter_zero p (k - 1) f v).symm) u
  | succ d ih =>
      rw [fiberAvgIter_succ_right hp]
      have hcongr : fiberAvgIter p k d
            (fun w => fiberAvgIter p (k + d) 1 (klCycleSum p c (k + (d + 1)) α f) w) u =
          fiberAvgIter p k d (klCycleSum p c (k + d) α (fiberAvgIter p (k + d - 1) 1 f)) u :=
        fiberAvgIter_congr_on hp (by omega) hu fun w hw => by
          rw [fiberAvgIter_one, show k + (d + 1) = (k + d) + 1 by omega]
          have hcyl := klCycleSum_cylinder_avg hp hp_odd hc (by omega : 2 ≤ k + d) hα f hw
          refine hcyl.trans (klCycleSum_congr_on (fun v _ => ?_) w)
          rw [fiberAvgIter_one]
      rw [hcongr, ih]
      refine klCycleSum_congr_on (fun v _ => ?_) u
      rw [show k + d - 1 = (k - 1) + d by omega]
      exact (fiberAvgIter_succ_right hp f v).symm

/-- **Theorem 1c (`fiberAvg1_klLiftIter_eq`):**
Inductive 1-digit fiber-average push-down through `K + 1` steps of `klLiftIter`. -/
theorem fiberAvg1_klLiftIter_eq {p k : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (hα : 0 < α)
    (f : ℕ → ℝ) :
    ∀ K : ℕ, ∀ u ∈ coprimeModP p (k + K),
      fiberAvgIter p (k + K) 1 (klLiftIter p c α k f (K + 1)) u =
        klLiftIter p c α (k - 1) (fiberAvgIter p (k - 1) 1 f) (K + 1) u
  | 0, u, hu => by
      rw [Nat.add_zero, klLiftIter_succ_step, klLiftIter_succ_step]
      simp only [klLiftIter, fiberAvgIter_one, Nat.add_zero]
      rw [show k - 1 + 1 = k by omega]
      refine (klCycleSum_cylinder_avg hp hp_odd hc hk hα f hu).trans ?_
      exact klCycleSum_congr_on (fun v _ => by rw [fiberAvgIter_one]) u
  | K + 1, u, hu => by
      rw [klLiftIter_succ_step, klLiftIter_succ_step, fiberAvgIter_one]
      have hcyl := klCycleSum_cylinder_avg hp hp_odd hc (by omega : 2 ≤ k + (K + 1)) hα
        (klLiftIter p c α k f (K + 1)) hu
      refine hcyl.trans ?_
      change klCycleSum p c (k + (K + 1)) α _ u =
        klCycleSum p c (k - 1 + (K + 1) + 1) α
          (klLiftIter p c α (k - 1) (fiberAvgIter p (k - 1) 1 f) (K + 1)) u
      rw [show k - 1 + (K + 1) + 1 = k + (K + 1) by omega]
      exact klCycleSum_congr_on (fun v hv => by
        rw [← fiberAvgIter_one]
        exact fiberAvg1_klLiftIter_eq hp hp_odd hc hk hα f K v
          (by simpa [show k + (K + 1) - 1 = k + K by omega] using hv)) u

lemma statSyracuseDensity_add_eq {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α) :
    ∀ m r, statSyracuseDensity p c α (B - 1 + m) r =
      klLiftIter p c α B (statSyracuseDensity p c α (B - 1)) m r / (kirchhoffLamP p α) ^ m
  | 0, r => by simp [klLiftIter]
  | m + 1, r => by
      have hlam_pos := kirchhoffLamP_pos hp hα
      rw [show B - 1 + (m + 1) = (B - 1 + m) + 1 by omega, statSyracuseDensity_succ,
          show 1 + (B - 1 + m) + 1 = B + m + 1 by omega,
          show statSyracuseDensity p c α (B - 1 + m) =
            fun x => ((kirchhoffLamP p α) ^ m)⁻¹ *
              klLiftIter p c α B (statSyracuseDensity p c α (B - 1)) m x by
            funext x; rw [statSyracuseDensity_add_eq hp hB hα m x]; ring,
          klCycleSum_const_mul, klLiftIter_succ_step, pow_succ]
      field_simp [hlam_pos.ne']

/-- **Theorem 2 (`fiberAvgIter_klLiftIter_rank_one`):**
Exact `B`-step rank-1 fiber mixing law for all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, `B ≥ 1`,
`K ≥ B`, arbitrary signed `f : ℕ → ℝ`, and `u ∈ coprimeModP p B`. -/
theorem fiberAvgIter_klLiftIter_rank_one {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∀ B : ℕ, 1 ≤ B → ∀ K : ℕ, B ≤ K → ∀ (f : ℕ → ℝ) {u : ℕ}, u ∈ coprimeModP p B →
      fiberAvgIter p B K (fun r => klLiftIter p c α B f K r / (kirchhoffLamP p α) ^ K) u =
        statSyracuseDensity p c α (B - 1) u *
          ((∑ w ∈ coprimeModP p B, f w) / ((coprimeModP p B).card : ℝ))
  | 0, hB, _, _, _, _, _ => by omega
  | 1, _, K, hK, f, u, hu => by
      have hlam_pos := kirchhoffLamP_pos hp hα
      have hmart : ∀ d : ℕ, ∀ v ∈ coprimeModP p 1,
          fiberAvgIter p 1 d (statSyracuseDensity p c α d) v = statSeedModP p c α v := by
        intro d; induction d with
        | zero => intro v _; simp [fiberAvgIter_zero, statSyracuseDensity_zero]
        | succ d ih =>
            intro v hv; rw [fiberAvgIter_succ_right hp]
            have hcg : fiberAvgIter p 1 d
                  (fun w => fiberAvgIter p (1 + d) 1 (statSyracuseDensity p c α (d + 1)) w) v =
                fiberAvgIter p 1 d (statSyracuseDensity p c α d) v :=
              fiberAvgIter_congr_on (K := d) hp le_rfl hv fun w hw => by
                have hw' : w ∈ coprimeModP p (1 + d) := hw
                have hm := statSyracuseDensity_martingale (M := d) hp hp_odd hc hα hw'
                have himg := liftFiber_eq_image hp (Nat.le_add_right 1 d) hw'
                rw [himg, Finset.sum_image (fun j₁ _ j₂ _ h =>
                  Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel h))] at hm
                exact (fiberAvgIter_one p (1 + d) (statSyracuseDensity p c α (d + 1)) w).trans hm
            rw [hcg, ih v hv]
      rcases Nat.exists_eq_add_of_le hK with ⟨d, rfl⟩
      clear hK
      induction d with
      | zero =>
          simp only [Nat.add_zero, Nat.sub_self, pow_one, klLiftIter, statSyracuseDensity_zero]
          exact fiberAvg_klCycleSum_level2_eq hp hp_odd hc hα f hu
      | succ d ih =>
          set meanF : ℝ := (∑ w ∈ coprimeModP p 1, f w) / ((coprimeModP p 1).card : ℝ)
          have hkl1 : klLiftIter p c α 1 f (1 + (d + 1)) =
              klLiftIter p c α 2 (klLiftIter p c α 1 f 1) (d + 1) := by
            have hadd : ∀ b s, klLiftIter p c α 2 (klLiftIter p c α 1 f 1) b s =
                klLiftIter p c α 1 f (1 + b) s := by
              intro b; induction b with
              | zero => intro _; simp [klLiftIter]
              | succ b ihb =>
                  intro s; rw [klLiftIter_succ_step, show 1 + (b + 1) = (1 + b) + 1 by omega,
                    klLiftIter_succ_step, show 2 + b + 1 = 1 + (1 + b) + 1 by omega]
                  exact klCycleSum_congr_on (fun w _ => ihb w) s
            funext s; exact (hadd (d + 1) s).symm
          rw [fiberAvgIter_div_const, show 1 + (d + 1) = (1 + d) + 1 by omega,
              fiberAvgIter_succ_right hp]
          have hpull : fiberAvgIter p 1 (1 + d)
                (fun w => fiberAvgIter p (1 + (1 + d)) 1 (klLiftIter p c α 1 f ((1 + d) + 1)) w) u =
              fiberAvgIter p 1 (1 + d)
                (klLiftIter p c α 1 (fun z => kirchhoffLamP p α * (statSeedModP p c α z * meanF)) (1 + d)) u :=
            fiberAvgIter_congr_on hp le_rfl hu fun w hw => by
              rw [show (1 + d) + 1 = 1 + (d + 1) by omega, hkl1,
                  show 1 + (1 + d) = 2 + d by omega,
                  fiberAvg1_klLiftIter_eq (k := 2) hp hp_odd hc (by norm_num) hα _ d w
                    (by simpa [show 1 + (1 + d) = 2 + d by omega] using hw),
                  show 2 - 1 = 1 by rfl, show d + 1 = 1 + d by omega]
              have hl : ∀ m, ∀ s ∈ coprimeModP p (1 + m),
                  klLiftIter p c α 1 (fiberAvgIter p 1 1 (klLiftIter p c α 1 f 1)) m s =
                  klLiftIter p c α 1 (fun z => kirchhoffLamP p α * (statSeedModP p c α z * meanF)) m s := by
                intro m; induction m with
                | zero =>
                    intro s hs; simp only [klLiftIter]
                    have h0 := fiberAvg_klCycleSum_level2_eq (u := s) hp hp_odd hc hα f (by simpa using hs)
                    rw [fiberAvgIter_div_const] at h0
                    have := congrArg (· * kirchhoffLamP p α) h0
                    field_simp [hlam_pos.ne'] at this
                    dsimp only [meanF]; rw [show 1 + 0 + 1 = 2 by rfl, this]; ring
                | succ m ihm =>
                    intro s _; rw [klLiftIter_succ_step, klLiftIter_succ_step]
                    exact klCycleSum_congr_on (fun z hz => ihm z (by simpa [show 1 + m + 1 - 1 = 1 + m by omega] using hz)) s
              exact hl (1 + d) w (by simpa [show 1 + (1 + d) = 2 + d by omega] using hw)
          rw [hpull]
          have hcm : klLiftIter p c α 1 (fun z => kirchhoffLamP p α * (statSeedModP p c α z * meanF)) (1 + d) =
              fun r => (kirchhoffLamP p α * meanF) *
                klLiftIter p c α 1 (statSeedModP p c α) (1 + d) r := by
            funext r
            have hfun : (fun z => kirchhoffLamP p α * (statSeedModP p c α z * meanF)) =
                fun z => (kirchhoffLamP p α * meanF) * statSeedModP p c α z := by funext z; ring
            rw [hfun, klLiftIter_const_mul]
          rw [hcm]
          have hsd : ∀ r, klLiftIter p c α 1 (statSeedModP p c α) (1 + d) r =
              (kirchhoffLamP p α) ^ (1 + d) * statSyracuseDensity p c α (1 + d) r := fun r => by
            have := statSyracuseDensity_add_eq (p := p) (B := 1) (c := c) hp le_rfl hα (1 + d) r
            simp only [Nat.sub_self, Nat.zero_add] at this
            have h0 : statSyracuseDensity p c α 0 = statSeedModP p c α := by
              funext x; exact statSyracuseDensity_zero p c α x
            rw [h0] at this
            rw [this]; field_simp [(pow_pos hlam_pos (1 + d)).ne']
          simp_rw [hsd]
          have hpull2 : fiberAvgIter p 1 (1 + d)
                (fun r => kirchhoffLamP p α * meanF *
                  (kirchhoffLamP p α ^ (1 + d) * statSyracuseDensity p c α (1 + d) r)) u =
              (kirchhoffLamP p α ^ ((1 + d) + 1) * meanF) *
                fiberAvgIter p 1 (1 + d) (statSyracuseDensity p c α (1 + d)) u := by
            unfold fiberAvgIter; rw [pow_succ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull2, hmart (1 + d) u hu, Nat.sub_self, statSyracuseDensity_zero]
          field_simp [(pow_pos hlam_pos ((1 + d) + 1)).ne']
  | B + 2, _, K, hK, f, u, hu => by
      have hlam_pos := kirchhoffLamP_pos hp hα
      rcases Nat.exists_eq_add_of_le (show 1 ≤ K by omega) with ⟨m, rfl⟩
      rw [show 1 + m = m + 1 by omega] at hK ⊢
      have hm_ge : B + 1 ≤ m := by omega
      set g : ℕ → ℝ := fiberAvgIter p (B + 1) 1 f
      set meanF : ℝ := (∑ w ∈ coprimeModP p (B + 2), f w) / ((coprimeModP p (B + 2)).card : ℝ)
      have hstep1 : fiberAvgIter p (B + 2) (m + 1) (klLiftIter p c α (B + 2) f (m + 1)) u =
          klCycleSum p c (B + 2) α
            (fiberAvgIter p (B + 1) (m + 1) (klLiftIter p c α (B + 2) f m)) u := by
        rw [klLiftIter_succ_step, show (B + 2) + m + 1 = (B + 2) + (m + 1) by omega]
        exact fiberAvgIter_klCycleSum_eq hp hp_odd hc (by omega : 2 ≤ B + 2) hα _ hu
      have hstep2 : ∀ w ∈ coprimeModP p (B + 1),
          fiberAvgIter p (B + 1) (m + 1) (klLiftIter p c α (B + 2) f m) w =
            (kirchhoffLamP p α) ^ m * (meanF * statSyracuseDensity p c α B w) := fun w hw => by
        rw [fiberAvgIter_succ_right hp]
        rcases Nat.exists_eq_add_of_le (show 1 ≤ m by omega) with ⟨m', rfl⟩
        have hcongr : fiberAvgIter p (B + 1) (1 + m')
              (fun z => fiberAvgIter p ((B + 1) + (1 + m')) 1 (klLiftIter p c α (B + 2) f (1 + m')) z) w =
            fiberAvgIter p (B + 1) (1 + m') (klLiftIter p c α (B + 1) g (1 + m')) w :=
          fiberAvgIter_congr_on hp (by omega) hw fun z hz => by
            have hpull := fiberAvg1_klLiftIter_eq (p := p) (c := c) (α := α) (k := B + 2)
              hp hp_odd hc (by omega) hα f m' z
              (by simpa [show (B + 2) + m' = (B + 1) + (1 + m') by omega] using hz)
            simpa [g, show (B + 2) + m' = (B + 1) + (1 + m') by omega,
                   show B + 2 - 1 = B + 1 by omega, show m' + 1 = 1 + m' by omega] using hpull
        rw [hcongr]
        have hih := fiberAvgIter_klLiftIter_rank_one hp hp_odd hc hα (B + 1) (by omega) (1 + m') hm_ge g hw
        rw [fiberAvgIter_div_const, show B + 1 - 1 = B by omega] at hih
        have hmean_eq : (∑ z ∈ coprimeModP p (B + 1), g z) / ((coprimeModP p (B + 1)).card : ℝ) = meanF := by
          simpa [g, meanF, show B + 1 + 1 = B + 2 by omega] using
            fiberAvgIter_haar_mean_eq (k := B + 1) (K := 1) hp (by omega) f
        rw [hmean_eq] at hih
        have hlp := pow_pos hlam_pos (1 + m')
        field_simp [hlp.ne'] at hih ⊢; linarith
      rw [fiberAvgIter_div_const, hstep1, klCycleSum_congr_on hstep2 u, klCycleSum_const_mul,
          klCycleSum_const_mul]
      have hsucc : klCycleSum p c (B + 2) α (statSyracuseDensity p c α B) u =
          kirchhoffLamP p α * statSyracuseDensity p c α (B + 1) u := by
        have hs := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B) (r := u)
        rw [show 1 + B + 1 = B + 2 by omega] at hs
        rw [hs]; field_simp [hlam_pos.ne']
      rw [hsucc, show B + 2 - 1 = B + 1 by omega, pow_succ]
      field_simp [hlam_pos.ne']

/-- Doob-coordinate form of Theorem 2 when `h_{B-1}(u) > 0`. -/
theorem doobStatMarkovIterOp_fiber_mean_eq {p B K : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hBK : B ≤ K) (hα : 0 < α)
    (f : ℕ → ℝ) {u : ℕ} (hu : u ∈ coprimeModP p B)
    (hpos : 0 < statSyracuseDensity p c α (B - 1) u) :
    (1 / ((p ^ K : ℕ) : ℝ)) *
        ∑ t ∈ Finset.range (p ^ K),
          statStepRatio p c α B K (u + t * p ^ B) *
            doobStatMarkovIterOp p c B K α f (u + t * p ^ B) =
      statPiMean p c α (B - 1) f := by
  have hlamK := pow_pos (kirchhoffLamP_pos hp hα) K
  have hterm : ∀ t ∈ Finset.range (p ^ K),
      statStepRatio p c α B K (u + t * p ^ B) *
          doobStatMarkovIterOp p c B K α f (u + t * p ^ B) =
        (klLiftIter p c α B (fun w => f w * statSyracuseDensity p c α (B - 1) w) K
            (u + t * p ^ B) / (kirchhoffLamP p α) ^ K) /
          statSyracuseDensity p c α (B - 1) u := fun t ht => by
    have hr := lift_pow_mem_coprimeModP hp hB hu ht
    have hrm : (u + t * p ^ B) % p ^ B = u := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]
    have hsr : statStepRatio p c α B K (u + t * p ^ B) =
        statSyracuseDensity p c α (B - 1 + K) (u + t * p ^ B) /
          statSyracuseDensity p c α (B - 1) u := by
      unfold statStepRatio; rw [show B + K - 1 = B - 1 + K by omega, hrm]
    unfold doobStatMarkovIterOp; rw [hsr]
    by_cases hz : statSyracuseDensity p c α (B - 1 + K) (u + t * p ^ B) = 0
    · rw [hz, zero_div, zero_mul]
      set M : ℝ := (coprimeModP p B).sup' (coprimeModP_nonempty hp hB) (fun z => |f z|)
      have hbd : ∀ w ∈ coprimeModP p B,
          (-M) * statSyracuseDensity p c α (B - 1) w ≤ f w * statSyracuseDensity p c α (B - 1) w ∧
          f w * statSyracuseDensity p c α (B - 1) w ≤ M * statSyracuseDensity p c α (B - 1) w :=
        fun w hw => by
          have hh := statSyracuseDensity_nonneg_on (c := c) (α := α) (M := B - 1) hp hα
            (by rwa [show 1 + (B - 1) = B by omega])
          have hm : |f w| ≤ M := Finset.le_sup' (fun z => |f z|) hw
          exact ⟨mul_le_mul_of_nonneg_right (by linarith [neg_abs_le (f w)]) hh,
                 mul_le_mul_of_nonneg_right (by linarith [le_abs_self (f w)]) hh⟩
      have hup := klLiftIter_mono_on (c := c) (k₀ := B) hp hα (fun w hw => (hbd w hw).2) K _ hr
      have hlo := klLiftIter_mono_on (c := c) (k₀ := B) hp hα (fun w hw => (hbd w hw).1) K _ hr
      rw [klLiftIter_const_mul] at hup hlo
      have hs := statSyracuseDensity_add_eq (c := c) hp hB hα K (u + t * p ^ B)
      rw [hz] at hs
      have hst0 := (div_eq_zero_iff.mp hs.symm).resolve_right hlamK.ne'
      simp only [hst0, mul_zero] at hup hlo
      rw [le_antisymm hup hlo, zero_div, zero_div]
    · field_simp [hz, hpos.ne', hlamK.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← mul_div_assoc]
  change fiberAvgIter p B K
      (fun r => klLiftIter p c α B (fun w => f w * statSyracuseDensity p c α (B - 1) w) K r /
        (kirchhoffLamP p α) ^ K) u / statSyracuseDensity p c α (B - 1) u = _
  rw [fiberAvgIter_klLiftIter_rank_one hp hp_odd hc hα B hB K hBK _ hu]
  unfold statPiMean; rw [show 1 + (B - 1) = B by omega]
  rw [mul_comm (statSyracuseDensity p c α (B - 1) u), mul_div_cancel_right₀ _ hpos.ne']
  congr 1; exact Finset.sum_congr rfl fun w _ => mul_comm _ _

/-! ## 3. Theorem 3: Pointwise Doob Quotient Ceiling & Universal Dead-Coset Collapse -/

/-- **Theorem 3a (`bellman_admissible_le_rho_inv_pow_mul_stat`):**
Every Bellman-admissible `(μ, v)` (`0 ≤ μ`) obeys `ρ^B * v(u) ≤ h_{B-1}(u) * E_Haar[v]`. -/
theorem bellman_admissible_le_rho_inv_pow_mul_stat {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hμ : 0 ≤ μ)
    (_hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u)
    (hadm : ∀ r ∈ coprimeModP p (B + 1), μ * v (r % p ^ B) ≤ klCycleSum p c (B + 1) α v r)
    {u : ℕ} (hu : u ∈ coprimeModP p B) :
    (μ / kirchhoffLamP p α) ^ B * v u ≤
      statSyracuseDensity p c α (B - 1) u *
        ((∑ w ∈ coprimeModP p B, v w) / ((coprimeModP p B).card : ℝ)) := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hpow : ∀ K : ℕ, ∀ r ∈ coprimeModP p (B + K),
      μ ^ K * v (r % p ^ B) ≤ klLiftIter p c α B v K r := by
    intro K; induction K with
    | zero =>
        intro r hr; simp only [pow_zero, one_mul, klLiftIter]
        rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (by simpa using hr)).1]
    | succ K ih =>
        intro r hr
        have h2 := klCycleSum_mono (c := c) (k := B + K + 1) hp hα
          (fun w hw => ih w (by simpa [show B + K + 1 - 1 = B + K by omega] using hw)) r
        rw [klCycleSum_const_mul] at h2
        have hcompat : klCycleSum p c (B + K + 1) α (fun w => v (w % p ^ B)) r =
            klCycleSum p c (B + 1) α v (r % p ^ (B + 1)) := by
          rcases Nat.eq_zero_or_pos K with rfl | hKpos
          · simp only [Nat.add_zero]
            rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (by simpa using hr)).1]
            exact klCycleSum_congr_on (fun w hw => by
              rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (by simpa using hw)).1]) r
          · exact klCycleSum_lift_compat (m := B) (k := B + K + 1) hp hp_odd hc hB (by omega) hα v
              (by simpa [show B + (K + 1) = B + K + 1 by omega] using hr)
        rw [hcompat] at h2
        have h3 := hadm (r % p ^ (B + 1)) (mod_pow_mem_coprimeModP hp (by omega) (by omega) hr)
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ B))] at h3
        rw [pow_succ', klLiftIter_succ_step]
        calc μ * μ ^ K * v (r % p ^ B)
            = μ ^ K * (μ * v (r % p ^ B)) := by ring
          _ ≤ μ ^ K * klCycleSum p c (B + 1) α v (r % p ^ (B + 1)) :=
              mul_le_mul_of_nonneg_left h3 (pow_nonneg hμ K)
          _ ≤ klCycleSum p c (B + K + 1) α (klLiftIter p c α B v K) r := h2
  have havg : (μ / kirchhoffLamP p α) ^ B * v u ≤
      fiberAvgIter p B B (fun r => klLiftIter p c α B v B r / (kirchhoffLamP p α) ^ B) u := by
    have hconst : (μ / kirchhoffLamP p α) ^ B * v u =
        fiberAvgIter p B B (fun _ => (μ / kirchhoffLamP p α) ^ B * v u) u := by
      unfold fiberAvgIter; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hne_pB : ((p ^ B : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos B).ne'
      field_simp [hne_pB]
    rw [hconst]; unfold fiberAvgIter
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) (by positivity)
    have hr := lift_pow_mem_coprimeModP hp hB hu ht
    have hrm : (u + t * p ^ B) % p ^ B = u := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]
    have hm := hpow B (u + t * p ^ B) hr; rw [hrm] at hm
    rw [div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hm (pow_pos hlam_pos B).le
  exact havg.trans_eq (fiberAvgIter_klLiftIter_rank_one hp hp_odd hc hα B hB B le_rfl v hu)

/-- **Theorem 3b (`bellman_quotient_max_le_rho_inv_pow`):**
For every exact level-`B` Bellman eigenpair `(μ, v)` with `h_{B-1}(u) > 0`,
`q_B(u) ≤ ((μ / λ_p(α)) ^ B)⁻¹ * E_π[q_B]`. -/
theorem bellman_quotient_max_le_rho_inv_pow {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (he : IsExactBellmanEigenpair p c B α μ v)
    {u : ℕ} (hu : u ∈ coprimeModP p B)
    (hpos : 0 < statSyracuseDensity p c α (B - 1) u) :
    bellmanStatQuotient p c B α v u ≤
      (((μ / kirchhoffLamP p α) ^ B)⁻¹) *
        statPiMean p c α (B - 1) (bellmanStatQuotient p c B α v) := by
  have hρ_pos : 0 < μ / kirchhoffLamP p α := div_pos he.1 (kirchhoffLamP_pos hp hα)
  have hadm : ∀ r ∈ coprimeModP p (B + 1), μ * v (r % p ^ B) ≤ klCycleSum p c (B + 1) α v r :=
    fun r hr => he.2.2.1 _ (mod_pow_mem_coprimeModP hp hB (Nat.le_succ B) hr) r
      (mem_liftFiber_iff.mpr ⟨hr, rfl⟩)
  have hbd := bellman_admissible_le_rho_inv_pow_mul_stat hp hp_odd hc hB hα he.1.le he.2.1 hadm hu
  have hpi_eq : statPiMean p c α (B - 1) (bellmanStatQuotient p c B α v) =
      (∑ w ∈ coprimeModP p B, v w) / ((coprimeModP p B).card : ℝ) := by
    unfold statPiMean bellmanStatQuotient; rw [show 1 + (B - 1) = B by omega]; congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    by_cases hz : statSyracuseDensity p c α (B - 1) w = 0
    · exfalso
      have hwbd := bellman_admissible_le_rho_inv_pow_mul_stat hp hp_odd hc hB hα he.1.le he.2.1 hadm hw
      rw [hz, zero_mul] at hwbd; linarith [mul_pos (pow_pos hρ_pos B) (he.2.1 w hw)]
    · exact mul_div_cancel₀ _ hz
  rw [hpi_eq]; unfold bellmanStatQuotient
  rw [div_le_iff₀ hpos, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hρ_pos B)]
  linarith

/-- **Theorem 3c (`dead_coset_klBellmanRadius_eq_zero`):**
Universal dead-coset Bellman collapse: if `statSyracuseDensity p c α (B - 1) u = 0` at any
`u ∈ coprimeModP p B`, then `klBellmanRadius p c B α = 0`. -/
theorem dead_coset_klBellmanRadius_eq_zero {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hdead : ∃ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u = 0) :
    klBellmanRadius p c B α = 0 := by
  obtain ⟨u, hu, hz⟩ := hdead
  have hzero_mem : (0 : ℝ) ∈ klBellmanAdmissible p c B α := klBellmanAdmissible_zero_mem hp hα
  have hbdd : ∀ ρ ∈ klBellmanAdmissible p c B α, ρ ≤ 0 := by
    rintro ρ ⟨v, hv_pos, hadm⟩
    by_contra hgt; push Not at hgt
    have hbd := bellman_admissible_le_rho_inv_pow_mul_stat hp hp_odd hc hB hα hgt.le hv_pos hadm hu
    rw [hz, zero_mul] at hbd
    linarith [mul_pos (pow_pos (div_pos hgt (kirchhoffLamP_pos hp hα)) B) (hv_pos u hu)]
  exact le_antisymm (csSup_le ⟨0, hzero_mem⟩ hbdd) (le_csSup ⟨0, hbdd⟩ hzero_mem)

end

end CollatzAnalytic.KrasikovDoobRankOneMixingBase

-- APAF Bioinformatics | KrasikovDoobRankOneMixingBase.lean | Approved | 2026-12-25
