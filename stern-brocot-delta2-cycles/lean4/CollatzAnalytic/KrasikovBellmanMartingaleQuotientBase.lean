/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanDoobQuotientAndStepRatioMonotonicityCore
import CollatzAnalytic.KrasikovStationaryMartingaleBase

/-!
# Universal Stationary `p`-Adic Martingale & Exact `L²` Two-Map Energy Identity (`#662` Base)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) laws across **all** odd primes `p ≥ 3`,
`p ∤ c`, `α > 0`, `B ≥ 1`, and `k ≥ 2` (zero `orderOf` hypothesis; covers `c = -1, 5` and
dead-coset `p = 7`):

1. `statSeedModP`, `statSyracuseDensity`, `statSeedModP_stationary_base`,
   `statSyracuseDensity_martingale`, and `statSyracuseDensity_avg_eq_one`: universal rank-1
   stationary projection and exact `p`-adic martingale conservation.
2. `statSyracuseDensity_uniform_equiv`, `statSyracuseDensity_step_ratio_markov_monotone`,
   `statStepRatio`, `minStatStepRatio`, `maxStatStepRatio`, `fiberMinStatStepRatio`,
   `statStepRatio_fiber_avg_eq_one`, `fiberMinStatStepRatio_le_one`, and
   `fiberMinStatStepRatio_lt_one_of_ne`: exact sub-unit martingale fiber-minimum bounds.
3. `klCycleSum_l2_two_map_energy_identity`, `l2_energy_coeff_eq_lam_ratio`, and
   `l2_energy_coeff_gt_one_iff`: exact universal `L²` two-map energy identity with moment ratio
   `p * (2^α - 1) / (2^α + 1) = λ_p(2α) / λ_p(α)²` and sharp threshold `log_2((p + 1) / (p - 1))`.
-/

namespace CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovStationaryMartingaleBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase

/-! ## 1. Universal Rank-1 Stationary Seed & Exact `p`-Adic Martingale -/

/-- Universal level-`1` rank-`1` stationary projection of `normalizedSyracuseDensity` at `M = 1`. -/
def statSeedModP (p : ℕ) (c : ℤ) (α : ℝ) (u : ℕ) : ℝ :=
  (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, normalizedSyracuseDensity p c α 1 (u + j * p)

/-- Exact stationary `p`-adic martingale density seeded by `statSeedModP`. -/
def statSyracuseDensity (p : ℕ) (c : ℤ) (α : ℝ) (M r : ℕ) : ℝ :=
  klLiftIter p c α 1 (statSeedModP p c α) M r / (kirchhoffLamP p α) ^ M

lemma statSyracuseDensity_zero (p : ℕ) (c : ℤ) (α : ℝ) (r : ℕ) :
    statSyracuseDensity p c α 0 r = statSeedModP p c α r := by
  simp [statSyracuseDensity, klLiftIter]

lemma statSyracuseDensity_succ {p M r : ℕ} {c : ℤ} {α : ℝ} :
    statSyracuseDensity p c α (M + 1) r =
      klCycleSum p c (1 + M + 1) α (statSyracuseDensity p c α M) r / kirchhoffLamP p α := by
  unfold statSyracuseDensity
  have hfun : (fun u => klLiftIter p c α 1 (statSeedModP p c α) M u / (kirchhoffLamP p α) ^ M) =
      fun u => ((kirchhoffLamP p α) ^ M)⁻¹ * klLiftIter p c α 1 (statSeedModP p c α) M u := by
    funext u; ring
  rw [hfun, klCycleSum_const_mul, pow_succ]
  change klCycleSum p c (1 + M + 1) α (klLiftIter p c α 1 (statSeedModP p c α) M) r /
      ((kirchhoffLamP p α) ^ M * kirchhoffLamP p α) = _
  field_simp

lemma statSeedModP_nonneg {p u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hα : 0 < α) (hu : u ∈ coprimeModP p 1) :
    0 ≤ statSeedModP p c α u := by
  unfold statSeedModP
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => ?_)
  have hmem := lift_mem_coprimeModP hp (k := 2) (by decide) (by simpa using hu) (Finset.mem_range.mp hj)
  exact normalizedSyracuseDensity_nonneg_on hp hα (by simpa using hmem)

lemma statSyracuseDensity_nonneg_on {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hα : 0 < α) (hr : r ∈ coprimeModP p (1 + M)) :
    0 ≤ statSyracuseDensity p c α M r := by
  unfold statSyracuseDensity
  exact div_nonneg (klLiftIter_nonneg_on hp hα (fun _ hu => statSeedModP_nonneg hp hα hu) M r hr)
    (pow_nonneg (kirchhoffLamP_pos hp hα).le M)

lemma coprimeModP_card_succ_eq {p B : ℕ} (hp : p.Prime) (hB : 1 ≤ B) :
    ((coprimeModP p (B + 1)).card : ℝ) = (p : ℝ) * ((coprimeModP p B).card : ℝ) := by
  have h1 := liftFiber_sum_eq hp hB (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  have h2 : ∑ u ∈ coprimeModP p B, ((liftFiber p B u).card : ℝ) =
      ∑ _u ∈ coprimeModP p B, (p : ℝ) :=
    Finset.sum_congr rfl fun u hu => by exact_mod_cast liftFiber_card_eq hp hB hu
  rw [h2, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma oddChildModP_level2_mod_p_const {p r₀ : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    oddChildModP p c 2 r₀ % p = oddChildModP p c 1 0 := by
  have h1 := (two_mul_oddChildModP_modEq_bm (p := p) (k := 2) (u := r₀) (c := c) hp hp_odd).of_dvd
    (show (p : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0))
  have h2 : (2 : ℤ) * (oddChildModP p c 1 0 : ℤ) ≡ c [ZMOD (p : ℤ)] := by
    simpa [pow_one] using two_mul_oddChildModP_modEq_bm (p := p) (k := 1) (u := 0) (c := c) hp hp_odd
  have hpr : (p : ℤ) * (r₀ : ℤ) + c ≡ c [ZMOD (p : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-(r₀ : ℤ), by ring⟩
  rcases Int.modEq_iff_dvd.mp ((h1.trans hpr).trans h2.symm) with ⟨q, hq⟩
  have hcop2 : IsCoprime (p : ℤ) (2 : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [pow_one] using (coprime_two_pow_p (k := 1) hp_odd).symm)
  have hdvd : (p : ℤ) ∣ ((oddChildModP p c 1 0 : ℤ) - (oddChildModP p c 2 r₀ : ℤ)) :=
    hcop2.dvd_of_dvd_mul_left ⟨q, by linarith⟩
  have hnat : oddChildModP p c 2 r₀ % p = oddChildModP p c 1 0 % p :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)
  have hlt : oddChildModP p c 1 0 < p := by
    have hpos : (0 : ℤ) < ((p ^ 1 : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos 1
    have h := Int.emod_lt_of_pos (((p : ℤ) * 0 + c) * (((p ^ 1 + 1) / 2 : ℕ) : ℤ)) hpos
    have hcast : (oddChildModP p c 1 0 : ℤ) =
        (((p : ℤ) * 0 + c) * (((p ^ 1 + 1) / 2 : ℕ) : ℤ)) % ((p ^ 1 : ℕ) : ℤ) := by
      unfold oddChildModP; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
    rw [pow_one] at h hcast; exact_mod_cast (hcast.symm ▸ h)
  rwa [Nat.mod_eq_of_lt hlt] at hnat

private lemma sum_dualCP_level2_fiber_eq {p s : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hs : s ∈ coprimeModP p 1)
    {f₁ f₂ : ℕ → ℝ} (hsum : ∑ r₀ ∈ coprimeModP p 1, f₁ r₀ = ∑ r₀ ∈ coprimeModP p 1, f₂ r₀) :
    ∑ j ∈ Finset.range p, dualCP p c 2 f₁ (s + j * p) =
      ∑ j ∈ Finset.range p, dualCP p c 2 f₂ (s + j * p) := by
  have heval : ∀ f : ℕ → ℝ,
      ∑ j ∈ Finset.range p, dualCP p c 2 f (s + j * p) =
        if oddChildModP p c 1 0 = s then ∑ r₀ ∈ coprimeModP p 1, f r₀ else 0 := by
    intro f
    unfold dualCP
    rw [Finset.sum_comm]
    simp only [show (2 : ℕ) - 1 = 1 by rfl]
    have hinner : ∀ r₀ ∈ coprimeModP p 1,
        (∑ j ∈ Finset.range p, if oddChildModP p c 2 r₀ = s + j * p then f r₀ else 0) =
          if oddChildModP p c 1 0 = s then f r₀ else 0 := by
      intro r₀ _
      have hmod := oddChildModP_level2_mod_p_const (c := c) (r₀ := r₀) hp hp_odd
      by_cases hcs : oddChildModP p c 1 0 = s
      · rw [ite_eq_left hcs]
        have hlt2 : oddChildModP p c 2 r₀ < p ^ 2 := by
          have hpos : (0 : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos 2
          have h := Int.emod_lt_of_pos (((p : ℤ) * r₀ + c) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ)) hpos
          have hcast : (oddChildModP p c 2 r₀ : ℤ) =
              (((p : ℤ) * r₀ + c) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ)) % ((p ^ 2 : ℕ) : ℤ) := by
            unfold oddChildModP; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
          exact_mod_cast (hcast.symm ▸ h)
        obtain ⟨hdec, hj_lt⟩ := lift_decomp_eq hp (k := 2) (by decide) hlt2
        simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hdec hj_lt
        rw [hmod, hcs] at hdec
        rw [Finset.sum_eq_single (oddChildModP p c 2 r₀ / p)]
        · rw [ite_eq_left hdec.symm]
        · intro j _ hne; split_ifs with heq
          · exact absurd (Nat.eq_of_mul_eq_mul_right hp.pos (Nat.add_left_cancel (hdec.trans heq)).symm) hne
          · rfl
        · intro hn; exact absurd (Finset.mem_range.mpr hj_lt) hn
      · rw [ite_eq_right hcs]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with heq
        · exfalso
          have hm := congrArg (· % p) heq
          rw [hmod] at hm
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by simpa [pow_one] using (coprimeModP_mem_iff.mp hs).1)] at hm
          exact hcs hm
        · rfl
    rw [Finset.sum_congr rfl hinner]
    split_ifs <;> simp
  rw [heval f₁, heval f₂, hsum]

lemma sum_klCycleSum_level2_fiber_eq {p u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hu : u ∈ coprimeModP p 1)
    {f₁ f₂ : ℕ → ℝ} (hsum : ∑ r₀ ∈ coprimeModP p 1, f₁ r₀ = ∑ r₀ ∈ coprimeModP p 1, f₂ r₀) :
    ∑ j ∈ Finset.range p, klCycleSum p c 2 α f₁ (u + j * p) =
      ∑ j ∈ Finset.range p, klCycleSum p c 2 α f₂ (u + j * p) := by
  have hfib_eq : ∀ f : ℕ → ℝ, ∀ s ∈ coprimeModP p 1,
      ∑ j ∈ Finset.range p, dualCP p c 2 f (s + j * p) =
        ∑ r ∈ liftFiber p 1 s, dualCP p c 2 f r := fun f s hs => by
    have himg := liftFiber_eq_image hp (B := 1) le_rfl hs
    rw [himg, Finset.sum_image (fun j₁ _ j₂ _ heq =>
      Nat.eq_of_mul_eq_mul_right hp.pos (by simpa [pow_one] using Nat.add_left_cancel heq))]
    simp [pow_one]
  have hmul_iter : ∀ i : ℕ, ∀ s ∈ coprimeModP p 1,
      ∑ r ∈ liftFiber p 1 s, dualCP p c 2 f₁ (mul2PowP p 2 i r) =
        ∑ r ∈ liftFiber p 1 s, dualCP p c 2 f₂ (mul2PowP p 2 i r) := by
    intro i; induction i with
    | zero =>
        intro s hs
        have h0 : ∀ f : ℕ → ℝ, ∑ r ∈ liftFiber p 1 s, dualCP p c 2 f (mul2PowP p 2 0 r) =
            ∑ j ∈ Finset.range p, dualCP p c 2 f (s + j * p) := fun f => by
          rw [hfib_eq f s hs]
          exact Finset.sum_congr rfl fun r hr => by
            rw [mul2PowP_zero (coprimeModP_mem_iff.mp (mem_liftFiber_iff.mp hr).1).1]
        rw [h0 f₁, h0 f₂]
        exact sum_dualCP_level2_fiber_eq hp hp_odd hs hsum
    | succ i ih =>
        intro s hs
        have hstep : ∀ f : ℕ → ℝ,
            ∑ r ∈ liftFiber p 1 s, dualCP p c 2 f (mul2PowP p 2 (i + 1) r) =
              ∑ r ∈ liftFiber p 1 (mul2PowP p 1 1 s), dualCP p c 2 f (mul2PowP p 2 i r) := fun f => by
          have himg := mul2PowP_bij_liftFiber (p := p) (B := 1) (u := s) hp hp_odd le_rfl hs
          rw [← himg, Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq => by
            have h1 := (mem_liftFiber_iff.mp hr₁).1
            have h2 := (mem_liftFiber_iff.mp hr₂).1
            have h := congrArg (div2PowP p 2 1) heq
            rwa [div2PowP_mul2PowP hp hp_odd h1, div2PowP_mul2PowP hp hp_odd h2] at h)]
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1; unfold mul2PowP
          rw [pow_succ, pow_one, mul_assoc, ← Nat.mul_mod_mod (2 ^ i) (2 * r) (p ^ 2)]
        rw [hstep f₁, hstep f₂]
        exact ih _ (mul2PowP_mem hp hp_odd le_rfl hs)
  unfold klCycleSum
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  calc ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range (Nat.totient (p ^ 2)),
          (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            dualCP p c 2 f₁ (mul2PowP p 2 i (u + j * p))
      = ∑ i ∈ Finset.range (Nat.totient (p ^ 2)), ∑ j ∈ Finset.range p,
          (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            dualCP p c 2 f₁ (mul2PowP p 2 i (u + j * p)) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range (Nat.totient (p ^ 2)), ∑ j ∈ Finset.range p,
          (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            dualCP p c 2 f₂ (mul2PowP p 2 i (u + j * p)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        congr 1
        have himg := liftFiber_eq_image hp (B := 1) le_rfl hu
        have hinj : Set.InjOn (fun j => u + j * p) (Finset.range p) := fun j₁ _ j₂ _ heq =>
          Nat.eq_of_mul_eq_mul_right hp.pos (Nat.add_left_cancel heq)
        simpa [himg, pow_one, Finset.sum_image hinj] using hmul_iter i u hu
    _ = ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range (Nat.totient (p ^ 2)),
          (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            dualCP p c 2 f₂ (mul2PowP p 2 i (u + j * p)) := Finset.sum_comm

lemma statSeedModP_sum_eq {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∑ u ∈ coprimeModP p 1, statSeedModP p c α u = ((coprimeModP p 1).card : ℝ) := by
  unfold statSeedModP
  rw [← Finset.mul_sum]
  have hfib : ∑ u ∈ coprimeModP p 1, ∑ j ∈ Finset.range p, normalizedSyracuseDensity p c α 1 (u + j * p) =
      ∑ r ∈ coprimeModP p 2, normalizedSyracuseDensity p c α 1 r := by
    rw [liftFiber_sum_eq hp (B := 1) le_rfl]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [liftFiber_eq_image hp (B := 1) le_rfl hu, Finset.sum_image (fun j₁ _ j₂ _ heq =>
      Nat.eq_of_mul_eq_mul_right hp.pos (by simpa [pow_one] using Nat.add_left_cancel heq))]
    simp [pow_one]
  rw [hfib, normalizedSyracuseDensity_avg_eq_one hp hp_odd hc hα (M := 1),
      show (1 : ℕ) + 1 = 2 by rfl, coprimeModP_card_succ_eq hp le_rfl]
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp [hp_ne]

/-- **Theorem 1a (`statSeedModP_stationary_base`):**
`statSeedModP p c α` is an exact level-`1` stationary seed for every odd prime `p ≥ 3`,
`p ∤ c`, and `α > 0`. -/
theorem statSeedModP_stationary_base {p u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hu : u ∈ coprimeModP p 1) :
    (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, klCycleSum p c 2 α (statSeedModP p c α) (u + j * p) =
      kirchhoffLamP p α * statSeedModP p c α u := by
  have hsum : ∑ r₀ ∈ coprimeModP p 1, statSeedModP p c α r₀ = ∑ _r₀ ∈ coprimeModP p 1, (1 : ℝ) := by
    rw [statSeedModP_sum_eq hp hp_odd hc hα, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [sum_klCycleSum_level2_fiber_eq hp hp_odd hu hsum]
  unfold statSeedModP
  rw [show kirchhoffLamP p α * ((1 / (p : ℝ)) *
      ∑ j ∈ Finset.range p, normalizedSyracuseDensity p c α 1 (u + j * p)) =
      (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
        kirchhoffLamP p α * normalizedSyracuseDensity p c α 1 (u + j * p) by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  have hlam_pos := kirchhoffLamP_pos hp hα
  unfold normalizedSyracuseDensity
  rw [pow_one, mul_div_cancel₀ _ hlam_pos.ne']
  rfl

/-- **Theorem 1b (`statSyracuseDensity_martingale`):**
Exact `p`-adic martingale fiber-average conservation across all `M : ℕ`, `p ≥ 3`, `p ∤ c`, `α > 0`. -/
theorem statSyracuseDensity_martingale {p M u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hu : u ∈ coprimeModP p (1 + M)) :
    (1 / (p : ℝ)) * ∑ r ∈ liftFiber p (1 + M) u, statSyracuseDensity p c α (M + 1) r =
      statSyracuseDensity p c α M u := by
  rw [liftFiber_eq_image hp (by omega : 1 ≤ 1 + M) hu, Finset.sum_image (fun j₁ _ j₂ _ heq =>
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel heq))]
  exact hStatIter_cylinder_avg_of_base hp hp_odd hc hα (statSeedModP p c α)
    (fun w hw => statSeedModP_stationary_base hp hp_odd hc hα hw) M u hu

lemma statSyracuseDensity_avg_eq_one {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∀ M : ℕ, ∑ r ∈ coprimeModP p (1 + M), statSyracuseDensity p c α M r =
      ((coprimeModP p (1 + M)).card : ℝ)
  | 0 => by simpa [statSyracuseDensity_zero] using statSeedModP_sum_eq hp hp_odd hc hα
  | M + 1 => by
      have ih := statSyracuseDensity_avg_eq_one hp hp_odd hc hα M
      rw [show 1 + (M + 1) = (1 + M) + 1 by omega, liftFiber_sum_eq hp (by omega)]
      have hinner : ∀ u ∈ coprimeModP p (1 + M),
          ∑ r ∈ liftFiber p (1 + M) u, statSyracuseDensity p c α (M + 1) r =
            (p : ℝ) * statSyracuseDensity p c α M u := fun u hu => by
        have hm := statSyracuseDensity_martingale hp hp_odd hc hα hu
        have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp [hp_ne] at hm ⊢; linarith
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ih, coprimeModP_card_succ_eq hp (by omega)]

/-! ## 2. Theorem 2: Uniform Equivalence, Step-Ratio Monotonicity & Sub-Unit Fiber Min -/

theorem statSyracuseDensity_uniform_equiv {p : ℕ} {c : ℤ} {α c_lo c_hi : ℝ}
    (hp : p.Prime) (hα : 0 < α)
    (hbd : ∀ u ∈ coprimeModP p 1, c_lo ≤ statSeedModP p c α u ∧ statSeedModP p c α u ≤ c_hi) :
    ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M),
      c_lo * normalizedSyracuseDensity p c α M r ≤ statSyracuseDensity p c α M r ∧
      statSyracuseDensity p c α M r ≤ c_hi * normalizedSyracuseDensity p c α M r := by
  intro M r hr
  have hlam_pow_pos : 0 < (kirchhoffLamP p α) ^ M := pow_pos (kirchhoffLamP_pos hp hα) M
  have h1 := klLiftIter_mono_on (c := c) (k₀ := 1) hp hα
    (f := fun u => c_lo * 1) (g := statSeedModP p c α)
    (fun u hu => by simpa only [mul_one] using (hbd u hu).1) M r hr
  have h2 := klLiftIter_mono_on (c := c) (k₀ := 1) hp hα
    (f := statSeedModP p c α) (g := fun u => c_hi * 1)
    (fun u hu => by simpa only [mul_one] using (hbd u hu).2) M r hr
  rw [klLiftIter_const_mul] at h1 h2
  unfold statSyracuseDensity normalizedSyracuseDensity
  exact ⟨by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h1 hlam_pow_pos.le,
         by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h2 hlam_pow_pos.le⟩

lemma statSyracuseDensity_step_ratio_lower_one_step {p B k : ℕ} {c : ℤ} {α c_lo : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hk : 1 ≤ k) (hα : 0 < α)
    (hlo : ∀ w ∈ coprimeModP p (B + k),
      c_lo * statSyracuseDensity p c α (B - 1) (w % p ^ B) ≤
        statSyracuseDensity p c α (B + k - 1) w) :
    ∀ r ∈ coprimeModP p (B + 1 + k),
      c_lo * statSyracuseDensity p c α B (r % p ^ (B + 1)) ≤
        statSyracuseDensity p c α (B + k) r := by
  intro r hr
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hr' : r ∈ coprimeModP p (B + k + 1) := by simpa [show B + 1 + k = B + k + 1 by omega] using hr
  have hmono := klCycleSum_mono (c := c) (k := B + k + 1) hp hα
    (fun w hw => hlo w (by simpa [show B + k + 1 - 1 = B + k by omega] using hw)) r
  rw [klCycleSum_const_mul, klCycleSum_lift_compat hp hp_odd hc hB (by omega : B + 1 < B + k + 1) hα
    (statSyracuseDensity p c α (B - 1)) hr'] at hmono
  have hL := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r % p ^ (B + 1))
  have hR := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B + k - 1) (r := r)
  rw [show B - 1 + 1 = B by omega, show 1 + (B - 1) + 1 = B + 1 by omega] at hL
  rw [show B + k - 1 + 1 = B + k by omega, show 1 + (B + k - 1) + 1 = B + k + 1 by omega] at hR
  have hL' : klCycleSum p c (B + 1) α (statSyracuseDensity p c α (B - 1)) (r % p ^ (B + 1)) =
      kirchhoffLamP p α * statSyracuseDensity p c α B (r % p ^ (B + 1)) := by
    field_simp [hlam_pos.ne'] at hL ⊢; linarith
  have hR' : klCycleSum p c (B + k + 1) α (statSyracuseDensity p c α (B + k - 1)) r =
      kirchhoffLamP p α * statSyracuseDensity p c α (B + k) r := by
    field_simp [hlam_pos.ne'] at hR ⊢; linarith
  rw [hL', hR'] at hmono
  exact le_of_mul_le_mul_left (by linarith [hmono]) hlam_pos

lemma stat_step_ratio_lower_le_one {p B k : ℕ} {c : ℤ} {α c_lo : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hlo : ∀ w ∈ coprimeModP p (B + k),
      c_lo * statSyracuseDensity p c α (B - 1) (w % p ^ B) ≤
        statSyracuseDensity p c α (B + k - 1) w) : c_lo ≤ 1 := by
  have hden : ∀ j : ℕ, ∑ w ∈ coprimeModP p (B + j), statSyracuseDensity p c α (B - 1) (w % p ^ B) =
      ((coprimeModP p (B + j)).card : ℝ) := fun j => by
    induction j with
    | zero =>
        rw [add_zero, Finset.sum_congr rfl fun w hw => by rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hw).1]]
        simpa [show 1 + (B - 1) = B by omega] using statSyracuseDensity_avg_eq_one hp hp_odd hc hα (B - 1)
    | succ j ih =>
        rw [show B + (j + 1) = (B + j) + 1 by omega, liftFiber_sum_eq hp (by omega)]
        have hi : ∀ u ∈ coprimeModP p (B + j),
            ∑ w ∈ liftFiber p (B + j) u, statSyracuseDensity p c α (B - 1) (w % p ^ B) =
              (p : ℝ) * statSyracuseDensity p c α (B - 1) (u % p ^ B) := fun u hu => by
          rw [Finset.sum_congr rfl fun w hw => by
                rw [← Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow p (by omega : B ≤ B + j)),
                    (mem_liftFiber_iff.mp hw).2],
              Finset.sum_const, nsmul_eq_mul, liftFiber_card_eq hp (by omega) hu]
        rw [Finset.sum_congr rfl hi, ← Finset.mul_sum, ih, coprimeModP_card_succ_eq hp (by omega)]
  have hsum := Finset.sum_le_sum hlo
  rw [← Finset.mul_sum, hden k] at hsum
  have havg := statSyracuseDensity_avg_eq_one hp hp_odd hc hα (B + k - 1)
  rw [show 1 + (B + k - 1) = B + k by omega] at havg; rw [havg] at hsum
  have hcp : (0 : ℝ) < ((coprimeModP p (B + k)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ B + k)).card_pos
  nlinarith

/-- Multi-scale stationary martingale step ratio `h_{B + k - 1}^{stat}(r) / h_{B - 1}^{stat}(r % p^B)`. -/
def statStepRatio (p : ℕ) (c : ℤ) (α : ℝ) (B k r : ℕ) : ℝ :=
  statSyracuseDensity p c α (B + k - 1) r / statSyracuseDensity p c α (B - 1) (r % p ^ B)

/-- Minimum of `statStepRatio p c α B k` on `coprimeModP p (B + k)`. -/
def minStatStepRatio (p : ℕ) (c : ℤ) (α : ℝ) (B k : ℕ) : ℝ :=
  if h : (coprimeModP p (B + k)).Nonempty then
    (coprimeModP p (B + k)).inf' h (statStepRatio p c α B k)
  else 0

/-- Minimum of the 1-step stationary martingale ratio on `liftFiber p B u`. -/
def fiberMinStatStepRatio (p : ℕ) (c : ℤ) (α : ℝ) (B u : ℕ) : ℝ :=
  if h : (liftFiber p B u).Nonempty then
    (liftFiber p B u).inf' h (statStepRatio p c α B 1)
  else 0

lemma minStatStepRatio_eq_inf' {p B k : ℕ} {c : ℤ} {α : ℝ} (hp : p.Prime) (hB : 1 ≤ B) :
    minStatStepRatio p c α B k =
      (coprimeModP p (B + k)).inf' (coprimeModP_nonempty hp (by omega)) (statStepRatio p c α B k) :=
  dite_eq_left (coprimeModP_nonempty hp (by omega))

lemma fiberMinStatStepRatio_eq_inf' {p B u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hu : u ∈ coprimeModP p B) :
    fiberMinStatStepRatio p c α B u =
      (liftFiber p B u).inf' (liftFiber_nonempty hp hB hu) (statStepRatio p c α B 1) :=
  dite_eq_left (liftFiber_nonempty hp hB hu)

lemma statStepRatio_fiber_avg_eq_one {p B u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ coprimeModP p B)
    (hpos : 0 < statSyracuseDensity p c α (B - 1) u) :
    (1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u, statStepRatio p c α B 1 r = 1 := by
  have hm := statSyracuseDensity_martingale (M := B - 1) hp hp_odd hc hα
    (by simpa [show 1 + (B - 1) = B by omega] using hu)
  rw [show 1 + (B - 1) = B by omega, show B - 1 + 1 = B by omega] at hm
  have hcongr : ∑ r ∈ liftFiber p B u, statStepRatio p c α B 1 r =
      (∑ r ∈ liftFiber p B u, statSyracuseDensity p c α B r) /
        statSyracuseDensity p c α (B - 1) u := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    unfold statStepRatio; rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp hr).2]
  rw [hcongr, ← mul_div_assoc, hm, div_self hpos.ne']

lemma fiberMinStatStepRatio_le_one {p B u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ coprimeModP p B)
    (hpos : 0 < statSyracuseDensity p c α (B - 1) u) :
    fiberMinStatStepRatio p c α B u ≤ 1 := by
  have havg := statStepRatio_fiber_avg_eq_one hp hp_odd hc hB hα hu hpos
  have hle : ∑ _r ∈ liftFiber p B u, fiberMinStatStepRatio p c α B u ≤
      ∑ r ∈ liftFiber p B u, statStepRatio p c α B 1 r :=
    Finset.sum_le_sum fun r hr => by
      rw [fiberMinStatStepRatio_eq_inf' hp hB hu]; exact Finset.inf'_le _ hr
  rw [Finset.sum_const, nsmul_eq_mul, liftFiber_card_eq hp hB hu] at hle
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
  rw [havg] at hmul; field_simp [hp_pos.ne'] at hmul; linarith

lemma fiberMinStatStepRatio_lt_one_of_ne {p B u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ coprimeModP p B)
    (hpos : 0 < statSyracuseDensity p c α (B - 1) u)
    (hne : ∃ r ∈ liftFiber p B u, statStepRatio p c α B 1 r ≠ 1) :
    fiberMinStatStepRatio p c α B u < 1 := by
  by_contra hge; push Not at hge
  have heq1 : fiberMinStatStepRatio p c α B u = 1 :=
    le_antisymm (fiberMinStatStepRatio_le_one hp hp_odd hc hB hα hu hpos) hge
  rcases hne with ⟨r₀, hr₀, hne1⟩
  have hge_all : ∀ r ∈ liftFiber p B u, (1 : ℝ) ≤ statStepRatio p c α B 1 r := fun r hr => by
    rw [← heq1, fiberMinStatStepRatio_eq_inf' hp hB hu]; exact Finset.inf'_le _ hr
  have hgt_r0 : (1 : ℝ) < statStepRatio p c α B 1 r₀ :=
    lt_of_le_of_ne (hge_all r₀ hr₀) (Ne.symm hne1)
  have hlt_sum : ∑ _r ∈ liftFiber p B u, (1 : ℝ) <
      ∑ r ∈ liftFiber p B u, statStepRatio p c α B 1 r :=
    Finset.sum_lt_sum hge_all ⟨r₀, hr₀, hgt_r0⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, liftFiber_card_eq hp hB hu] at hlt_sum
  have havg := statStepRatio_fiber_avg_eq_one hp hp_odd hc hB hα hu hpos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hmul := mul_lt_mul_of_pos_left hlt_sum (by positivity : (0 : ℝ) < 1 / (p : ℝ))
  rw [havg] at hmul; field_simp [hp_pos.ne'] at hmul; linarith

/-! ## 3. Theorem 3: Exact Universal `L²` Two-Map Energy Identity & Threshold -/

lemma l2_energy_coeff_eq_lam_ratio {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) :
    (p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1)) =
      kirchhoffLamP p (2 * α) / (kirchhoffLamP p α) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_sq : (2 : ℝ) ^ (2 * α) = ((2 : ℝ) ^ α) ^ 2 := by
    rw [show 2 * α = α * (2 : ℕ) by push_cast; ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hp_law : (p : ℝ) ^ (2 * α - 1) / ((p : ℝ) ^ (α - 1)) ^ 2 = (p : ℝ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (α - 1)) 2, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_sub hp_pos, show 2 * α - 1 - (α - 1) * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one]
  unfold kirchhoffLamP
  rw [h2a_sq]
  have hsub_ne : (2 : ℝ) ^ α - 1 ≠ 0 := by linarith
  have hadd_ne : (2 : ℝ) ^ α + 1 ≠ 0 := by linarith
  have hden_ne : ((2 : ℝ) ^ α) ^ 2 - 1 ≠ 0 := by nlinarith
  have hp_ne : ((p : ℝ) ^ (α - 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.rpow_pos_of_pos hp_pos _).ne'
  field_simp [hsub_ne, hadd_ne, hden_ne, hp_ne] at hp_law ⊢
  nlinarith [hp_law]

lemma l2_energy_coeff_gt_one_iff {p : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    1 < (p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1)) ↔
      Real.log (((p : ℝ) + 1) / ((p : ℝ) - 1)) / Real.log 2 < α := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc 1 < (p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1))
      ↔ ((p : ℝ) + 1) / ((p : ℝ) - 1) < (2 : ℝ) ^ α := by
          rw [mul_div_assoc', lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
          constructor <;> intro h <;> linarith
    _ ↔ Real.log (((p : ℝ) + 1) / ((p : ℝ) - 1)) < Real.log ((2 : ℝ) ^ α) :=
          (Real.log_lt_log_iff (div_pos (by linarith) (by linarith)) h2a_pos).symm
    _ ↔ Real.log (((p : ℝ) + 1) / ((p : ℝ) - 1)) < α * Real.log 2 := by
          rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    _ ↔ Real.log (((p : ℝ) + 1) / ((p : ℝ) - 1)) / Real.log 2 < α :=
          (div_lt_iff₀ hlog2_pos).symm

/-- **Theorem 3 (`klCycleSum_l2_two_map_energy_identity`):**
Exact universal `L²` two-map energy identity across all odd primes `p ≥ 3`, `p ∤ c`, `k ≥ 2`,
`α > 0`, and any `f : ℕ → ℝ`. -/
theorem klCycleSum_l2_two_map_energy_identity {p k : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 2 ≤ k) (hα : 0 < α) :
    let g := fun r => klCycleSum p c k α f r / kirchhoffLamP p α
    let cF := (p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1))
    let cX := 2 * (2 : ℝ) ^ (-α) / (1 + (2 : ℝ) ^ (-α))
    (∑ r ∈ coprimeModP p k, (g r) ^ 2) / ((coprimeModP p k).card : ℝ) =
      cF * ((∑ w ∈ coprimeModP p (k - 1), (f w) ^ 2) / ((coprimeModP p (k - 1)).card : ℝ)) +
        cX * ((∑ w ∈ coprimeModP p (k - 1),
          g (mul2PowP p k 1 (oddChildModP p c k w)) * f w) / ((coprimeModP p (k - 1)).card : ℝ)) := by
  intro g cF cX
  set we : ℝ := (2 : ℝ) ^ (-α)
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hwe_pos : 0 < we := Real.rpow_pos_of_pos (by norm_num) _
  have hwe_lt1 : we < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1we_pos : 0 < 1 - we := by linarith
  have h1pwe_pos : 0 < 1 + we := by linarith
  have hcoeff_eq : ((p : ℝ) / 2) ^ α / kirchhoffLamP p α = (p : ℝ) * (1 - we) := by
    have h := half_p_rpow_div_one_sub hp hα
    have h1w : 0 < 1 - (2 : ℝ) ^ (-α) := h1we_pos
    field_simp [h1w.ne', hlam_pos.ne'] at h ⊢
    dsimp only [we]; linarith
  have hg_rec : ∀ r ∈ coprimeModP p k,
      g r = we * g (mul2PowP p k 1 r) + (p : ℝ) * (1 - we) * dualCP p c k f r := fun r hr => by
    have h := klCycleSum_two_map_recurrence (c := c) (f := f) hp hp_odd (by omega) hα hr
    dsimp only [g]
    rw [h, add_div, mul_div_assoc, mul_div_right_comm, hcoeff_eq]
  have hdiff : ∀ r ∈ coprimeModP p k,
      (g r) ^ 2 - we ^ 2 * (g (mul2PowP p k 1 r)) ^ 2 =
        ((p : ℝ) * (1 - we)) ^ 2 * (dualCP p c k f r) ^ 2 +
          2 * we * (p : ℝ) * (1 - we) * (g (mul2PowP p k 1 r) * dualCP p c k f r) := fun r hr => by
    rw [hg_rec r hr]; ring
  have hL : ∑ r ∈ coprimeModP p k, ((g r) ^ 2 - we ^ 2 * (g (mul2PowP p k 1 r)) ^ 2) =
      (1 - we ^ 2) * ∑ r ∈ coprimeModP p k, (g r) ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_mul2PowP_coprimeModP_eq hp hp_odd (by omega) (fun r => (g r) ^ 2)]
    ring
  set S := oddChildLevel2Shell p c (k - 1)
  have hS_img : (coprimeModP p (k - 1)).image (oddChildModP p c k) = S := by
    have h := (oddChildModP_image_eq_level2_shell (p := p) (k := k - 1) (c := c)
      hp hp_odd hc (by omega)).1
    simpa [S, show k - 1 + 1 = k by omega] using h
  have hS_inj : Set.InjOn (oddChildModP p c k) (coprimeModP p (k - 1) : Set ℕ) := by
    have h := oddChildModP_injOn (p := p) (k := k - 1) (c := c) hp hp_odd (by omega)
    simpa [show k - 1 + 1 = k by omega] using h
  have hS_sub : S ⊆ coprimeModP p k := fun r hr => by
    rw [show S = oddChildLevel2Shell p c (k - 1) from rfl, oddChildLevel2Shell,
        Finset.mem_filter, show k - 1 + 1 = k by omega] at hr; exact hr.1
  have hR_red : ∑ r ∈ coprimeModP p k,
        (((p : ℝ) * (1 - we)) ^ 2 * (dualCP p c k f r) ^ 2 +
          2 * we * (p : ℝ) * (1 - we) * (g (mul2PowP p k 1 r) * dualCP p c k f r)) =
      ((p : ℝ) * (1 - we)) ^ 2 * ∑ w ∈ coprimeModP p (k - 1), (f w) ^ 2 +
        2 * we * (p : ℝ) * (1 - we) * ∑ w ∈ coprimeModP p (k - 1),
          g (mul2PowP p k 1 (oddChildModP p c k w)) * f w := by
    rw [← Finset.sum_subset hS_sub (fun r _ hroff => by
          have hd := dualCP_eq_zero_of_not_mem_shell (c := c) (v := f) hp hp_odd hc (B := k - 1) (by omega) hroff
          rw [show k - 1 + 1 = k by omega] at hd; rw [hd]; ring),
        ← hS_img, Finset.sum_image hS_inj, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun w hw => ?_
      have hd := dualCP_oddChildModP_eq (c := c) (v := f) hp hp_odd (B := k - 1) (by omega) hw
      rw [show k - 1 + 1 = k by omega] at hd; rw [hd]
    · congr 1; refine Finset.sum_congr rfl fun w hw => ?_
      have hd := dualCP_oddChildModP_eq (c := c) (v := f) hp hp_odd (B := k - 1) (by omega) hw
      rw [show k - 1 + 1 = k by omega] at hd; rw [hd]
  have heq : (1 - we ^ 2) * ∑ r ∈ coprimeModP p k, (g r) ^ 2 =
      ((p : ℝ) * (1 - we)) ^ 2 * ∑ w ∈ coprimeModP p (k - 1), (f w) ^ 2 +
        2 * we * (p : ℝ) * (1 - we) * ∑ w ∈ coprimeModP p (k - 1),
          g (mul2PowP p k 1 (oddChildModP p c k w)) * f w := by
    rw [← hL, Finset.sum_congr rfl hdiff, hR_red]
  have hcard_eq : ((coprimeModP p k).card : ℝ) = (p : ℝ) * ((coprimeModP p (k - 1)).card : ℝ) := by
    have h := coprimeModP_card_succ_eq hp (B := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at h
  have hcard_prev_pos : (0 : ℝ) < ((coprimeModP p (k - 1)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ k - 1)).card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcF_eq : cF = (p : ℝ) * (1 - we) / (1 + we) := by
    dsimp only [cF, we]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
    have h1 : (2 : ℝ) ^ α + 1 ≠ 0 := by linarith
    have h2 : 1 + ((2 : ℝ) ^ α)⁻¹ ≠ 0 := by positivity
    field_simp [h2a_pos.ne', h1, h2]
  rw [hcard_eq, hcF_eq]
  have h1we2_ne : 1 - we ^ 2 ≠ 0 := by nlinarith
  have hden_ne : (p : ℝ) * ((coprimeModP p (k - 1)).card : ℝ) ≠ 0 := by positivity
  dsimp only [cX]
  field_simp [h1we_pos.ne', h1pwe_pos.ne', h1we2_ne, hcard_prev_pos.ne', hp_pos.ne', hden_ne]
  nlinarith [heq]

end

end CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase

-- APAF Bioinformatics | KrasikovBellmanMartingaleQuotientBase.lean | Approved | 2026-12-25
