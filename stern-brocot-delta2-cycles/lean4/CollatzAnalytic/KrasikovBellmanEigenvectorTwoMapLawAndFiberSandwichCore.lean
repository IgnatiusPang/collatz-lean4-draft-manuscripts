/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
import CollatzAnalytic.KrasikovBellmanSpectralEquivBase

/-!
# Nonlinear Bellman Eigenvector Haar Log-Ratio, Shell Reduction & Fiber Sandwich (`#658` Core)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems for every exact positive level-`B`
(`B ≥ 2`) Bellman eigenpair `(μ, v)` across **all** odd primes `p ≥ 3`, `p ∤ c`, `α > 0`
(no `orderOf` primitive-root hypothesis required):

1. `bellman_eigenvector_haar_shell_log_ratio_conservation`:
   `(|C_{B-1}| : ℝ)⁻¹ * ∑ u ∈ S, log (2^α * v u / v (2u)) = p * α * log 2`.
2. `bellmanPotentialLogShift_eq_shell_reduction`: exact shell reduction of `#657`'s
   `bellmanPotentialLogShift`.
3. `bellman_eigenvalue_fiber_oscillation_sandwich`:
   `λ_p(α) * (p * fiberMinSum p B v) / ∑ v ≤ μ ≤ λ_p(α) * (p * fiberMaxSum p B v) / ∑ v`.
4. `bellman_eigenvalue_ge_lam_div_fiber_osc`, `fiber_min_ratio_le_fekete`, and the `Q1` limit
   criterion `fiber_oscillation_tendsto_one_implies_fekete_eq_one`.
5. Principal declaration `#658`:
   `krasikov_bellman_eigenvector_two_map_law_and_fiber_sandwich_core`.
-/

namespace CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapLawAndFiberSandwichCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase

/-! ## 1. Local Definitions & Helpers -/

/-- Sum of 1-digit fiber minima `∑_{w ∈ C_{B-1}} min_{w' ∈ F_w} v(w')`. -/
def fiberMinSum (p B : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ w ∈ coprimeModP p (B - 1),
    if h : (liftFiber p (B - 1) w).Nonempty then (liftFiber p (B - 1) w).inf' h v else 0

/-- Sum of 1-digit fiber maxima `∑_{w ∈ C_{B-1}} max_{w' ∈ F_w} v(w')`. -/
def fiberMaxSum (p B : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ w ∈ coprimeModP p (B - 1),
    if h : (liftFiber p (B - 1) w).Nonempty then (liftFiber p (B - 1) w).sup' h v else 0

private lemma coprimeModP_card_succ_bm {p B : ℕ} (hp : p.Prime) (hB : 2 ≤ B) :
    (coprimeModP p B).card = p * (coprimeModP p (B - 1)).card := by
  have hc : ∀ k, 1 ≤ k → (coprimeModP p k).card = Nat.totient (p ^ k) := fun k hk => by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext u; simp only [coprimeModP_mem_iff, Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun _ => ?_
    rw [Nat.coprime_pow_left_iff (by omega : 0 < k), hp.coprime_iff_not_dvd]
    exact ⟨fun hne hd => hne (Nat.mod_eq_zero_of_dvd hd),
           fun hnd hz => hnd (Nat.dvd_of_mod_eq_zero hz)⟩
  rw [hc B (by omega), hc (B - 1) (by omega), Nat.totient_prime_pow hp (by omega),
      Nat.totient_prime_pow hp (by omega)]
  have hpow : p ^ (B - 1) = p * p ^ (B - 1 - 1) := by
    conv_lhs => rw [show B - 1 = (B - 1 - 1) + 1 by omega, pow_succ']
  rw [hpow]; ring

private lemma shell_subset_coprime {p B : ℕ} {c : ℤ} (hB : 2 ≤ B) :
    oddChildLevel2Shell p c (B - 1) ⊆ coprimeModP p B := by
  intro u hu
  rw [oddChildLevel2Shell, Finset.mem_filter, show B - 1 + 1 = B by omega] at hu
  exact hu.1

private lemma log_two_rpow_ratio_off_shell {p B u : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hu : u ∈ coprimeModP p B) (hu_off : u ∉ oddChildLevel2Shell p c (B - 1)) :
    Real.log ((2 : ℝ) ^ α * v u / v (mul2PowP p B 1 u)) = 0 := by
  have hv_eq := bellman_eigenvector_off_shell_mul2_eq hp hp_odd hc hB hα heig hu hu_off
  have h2u_pos := heig.2.1 _ (mul2PowP_mem (j := 1) hp hp_odd (by omega) hu)
  have hcancel : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  rw [hv_eq, show (2 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * v (mul2PowP p B 1 u)) =
      ((2 : ℝ) ^ α * (2 : ℝ) ^ (-α)) * v (mul2PowP p B 1 u) by ring, hcancel, one_mul,
      div_self h2u_pos.ne', Real.log_one]

/-! ## 2. Theorem 4: Universal All-Odd-Prime Haar Shell Log-Ratio Conservation -/

/-- **Theorem 4 (`bellman_eigenvector_haar_shell_log_ratio_conservation`):**
For every odd prime `p ≥ 3`, `p ∤ c`, `B ≥ 2`, `α > 0`, and every exact positive level-`B`
Bellman eigenpair `(μ, v)` (no `orderOf` hypothesis required!),
`(|C_{B-1}| : ℝ)⁻¹ * ∑ u ∈ oddChildLevel2Shell p c (B - 1), log (2^α * v u / v (2u)) = p * α * log 2`. -/
theorem bellman_eigenvector_haar_shell_log_ratio_conservation
    {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    (((coprimeModP p (B - 1)).card : ℝ)⁻¹) *
      ∑ u ∈ oddChildLevel2Shell p c (B - 1),
        Real.log ((2 : ℝ) ^ α * v u / v (mul2PowP p B 1 u)) =
      (p : ℝ) * α * Real.log 2 := by
  have hsub := shell_subset_coprime (p := p) (B := B) (c := c) hB
  have hsum_full :
      ∑ u ∈ oddChildLevel2Shell p c (B - 1),
        Real.log ((2 : ℝ) ^ α * v u / v (mul2PowP p B 1 u)) =
      ∑ u ∈ coprimeModP p B,
        Real.log ((2 : ℝ) ^ α * v u / v (mul2PowP p B 1 u)) := by
    refine Finset.sum_subset hsub fun u hu hnot =>
      log_two_rpow_ratio_off_shell hp hp_odd hc hB hα heig hu hnot
  have hsum_val :
      ∑ u ∈ coprimeModP p B,
        Real.log ((2 : ℝ) ^ α * v u / v (mul2PowP p B 1 u)) =
      ((coprimeModP p B).card : ℝ) * (α * Real.log 2) := by
    have hsplit : ∀ u ∈ coprimeModP p B,
        Real.log ((2 : ℝ) ^ α * v u / v (mul2PowP p B 1 u)) =
        α * Real.log 2 + (Real.log (v u) - Real.log (v (mul2PowP p B 1 u))) := by
      intro u hu
      have hvu := heig.2.1 u hu
      have hv2 := heig.2.1 _ (mul2PowP_mem (j := 1) hp hp_odd (by omega) hu)
      have h2a : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
      rw [Real.log_div (mul_pos h2a hvu).ne' hv2.ne', Real.log_mul h2a.ne' hvu.ne',
          Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_mul2PowP_coprimeModP_eq hp hp_odd (by omega) (fun u => Real.log (v u)),
        sub_self, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (B - 1)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ B - 1)).card_pos
  have hcard_cast : ((coprimeModP p B).card : ℝ) = (p : ℝ) * ((coprimeModP p (B - 1)).card : ℝ) := by
    exact_mod_cast coprimeModP_card_succ_bm hp hB
  rw [hsum_full, hsum_val, hcard_cast]
  field_simp [hcard_pos.ne']

/-! ## 3. Theorem 5: Exact Shell Reduction of `#657`'s `bellmanPotentialLogShift` -/

/-- **Theorem 5 (`bellmanPotentialLogShift_eq_shell_reduction`):**
For every odd prime `p ≥ 3`, `p ∤ c`, `B ≥ 2`, `α₁ > 0`, `α₂ > 0`, arbitrary level-`(B+1)`
weight `ν`, and exact positive level-`B` Bellman eigenpair `(μ₂, v)`:
`(1 - 2^{-α₁}) * bellmanPotentialLogShift p B α₁ ν v` reduces strictly to the shell
`oddChildLevel2Shell p c (B - 1)`. -/
theorem bellmanPotentialLogShift_eq_shell_reduction
    {p B : ℕ} {c : ℤ} {α₁ α₂ μ₂ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (heig : IsExactBellmanEigenpair p c B α₂ μ₂ v) :
    (1 - (2 : ℝ) ^ (-α₁)) * bellmanPotentialLogShift p B α₁ ν v =
      (∑ u ∈ oddChildLevel2Shell p c (B - 1),
        (∑ r ∈ liftFiber p B u, profiniteNuToSigma p α₁ ν (B + 1) r) *
          Real.log ((2 : ℝ) ^ α₂ * v u / v (mul2PowP p B 1 u))) -
      (α₂ * Real.log 2) * (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r) := by
  set q₁ : ℝ := (2 : ℝ) ^ (-α₁)
  set σ : ℕ → ℝ := profiniteNuToSigma p α₁ ν (B + 1)
  have h1 : (1 - q₁) * ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * Real.log (v (r % p ^ B)) =
      (∑ r ∈ coprimeModP p (B + 1), σ r * Real.log (v (r % p ^ B))) -
      q₁ * ∑ r ∈ coprimeModP p (B + 1),
        σ r * Real.log (v (mul2PowP p (B + 1) 1 r % p ^ B)) := by
    calc (1 - q₁) * ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * Real.log (v (r % p ^ B))
        = ∑ r ∈ coprimeModP p (B + 1),
            ((1 - q₁) * ν (B + 1) r) * Real.log (v (r % p ^ B)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r ∈ coprimeModP p (B + 1),
            (σ r - q₁ * σ (div2ModP p (B + 1) r)) * Real.log (v (r % p ^ B)) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [profiniteNuToSigma_sub_div2 hp hp_odd hα₁ (by omega : 1 ≤ B + 1) hr]
      _ = (∑ r ∈ coprimeModP p (B + 1), σ r * Real.log (v (r % p ^ B))) -
            q₁ * ∑ r ∈ coprimeModP p (B + 1),
              σ (div2ModP p (B + 1) r) * Real.log (v (r % p ^ B)) := by
          rw [Finset.sum_congr rfl (fun r _ => by ring : ∀ r ∈ _, _ =
                σ r * Real.log (v (r % p ^ B)) -
                q₁ * (σ (div2ModP p (B + 1) r) * Real.log (v (r % p ^ B)))),
              Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ r ∈ coprimeModP p (B + 1), σ r * Real.log (v (r % p ^ B))) -
            q₁ * ∑ r ∈ coprimeModP p (B + 1),
              σ r * Real.log (v (mul2PowP p (B + 1) 1 r % p ^ B)) := by
          congr 2
          refine Finset.sum_bij (fun r _ => div2PowP p (B + 1) 1 r)
            (fun _ hr => div2PowP_mem hp hp_odd (by omega) hr)
            (fun r₁ hr₁ r₂ hr₂ heq => by
              have h := congrArg (mul2PowP p (B + 1) 1) heq
              rwa [mul2PowP_div2PowP hp hp_odd hr₁, mul2PowP_div2PowP hp hp_odd hr₂] at h)
            (fun s hs => ⟨mul2PowP p (B + 1) 1 s, mul2PowP_mem hp hp_odd (by omega) hs,
              div2PowP_mul2PowP hp hp_odd hs⟩)
            (fun r hr => by
              have h1d : div2ModP p (B + 1) r = div2PowP p (B + 1) 1 r := (div2PowP_one ..).symm
              rw [h1d, mul2PowP_div2PowP hp hp_odd hr])
  have hpot : (1 - q₁) * bellmanPotentialLogShift p B α₁ ν v =
      ∑ r ∈ coprimeModP p (B + 1),
        σ r * (Real.log (v (r % p ^ B)) - Real.log (v (mul2PowP p B 1 (r % p ^ B)))) := by
    unfold bellmanPotentialLogShift
    have hstep : (1 - q₁) * ((∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * Real.log (v (r % p ^ B))) -
          (∑ r ∈ coprimeModP p (B + 1), σ r * Real.log (v (mul2PowP p (B + 1) 1 r % p ^ B)))) =
        (∑ r ∈ coprimeModP p (B + 1), σ r * Real.log (v (r % p ^ B))) -
        (∑ r ∈ coprimeModP p (B + 1), σ r * Real.log (v (mul2PowP p (B + 1) 1 r % p ^ B))) := by
      rw [mul_sub, h1]; ring
    rw [hstep, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul2PowP_mod_pred hp]; ring
  have hsplit_u :
      ∑ r ∈ coprimeModP p (B + 1),
        σ r * (Real.log (v (r % p ^ B)) - Real.log (v (mul2PowP p B 1 (r % p ^ B)))) =
      (∑ r ∈ coprimeModP p (B + 1),
        σ r * Real.log ((2 : ℝ) ^ α₂ * v (r % p ^ B) / v (mul2PowP p B 1 (r % p ^ B)))) -
      (α₂ * Real.log 2) * (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r) := by
    have hlog_eq : ∀ r ∈ coprimeModP p (B + 1),
        σ r * (Real.log (v (r % p ^ B)) - Real.log (v (mul2PowP p B 1 (r % p ^ B)))) =
        σ r * Real.log ((2 : ℝ) ^ α₂ * v (r % p ^ B) / v (mul2PowP p B 1 (r % p ^ B))) -
        σ r * (α₂ * Real.log 2) := by
      intro r hr
      have hu : r % p ^ B ∈ coprimeModP p B := by
        simpa [show B + 1 - 1 = B by omega] using
          mod_pred_mem_coprimeModP hp (k := B + 1) (by omega) hr
      have hvu := heig.2.1 _ hu
      have hv2 := heig.2.1 _ (mul2PowP_mem (j := 1) hp hp_odd (by omega) hu)
      have h2a : 0 < (2 : ℝ) ^ α₂ := Real.rpow_pos_of_pos (by norm_num) _
      rw [Real.log_div (mul_pos h2a hvu).ne' hv2.ne', Real.log_mul h2a.ne' hvu.ne',
          Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [Finset.sum_congr rfl hlog_eq, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_profiniteNuToSigma_eq hp hp_odd hα₁ (by omega : 1 ≤ B + 1)]
    ring
  have hgroup :
      ∑ r ∈ coprimeModP p (B + 1),
        σ r * Real.log ((2 : ℝ) ^ α₂ * v (r % p ^ B) / v (mul2PowP p B 1 (r % p ^ B))) =
      ∑ u ∈ oddChildLevel2Shell p c (B - 1),
        (∑ r ∈ liftFiber p B u, σ r) *
          Real.log ((2 : ℝ) ^ α₂ * v u / v (mul2PowP p B 1 u)) := by
    rw [liftFiber_sum_eq hp (by omega)]
    have hpull : ∑ u ∈ coprimeModP p B, ∑ r ∈ liftFiber p B u,
          σ r * Real.log ((2 : ℝ) ^ α₂ * v (r % p ^ B) / v (mul2PowP p B 1 (r % p ^ B))) =
        ∑ u ∈ coprimeModP p B,
          (∑ r ∈ liftFiber p B u, σ r) *
            Real.log ((2 : ℝ) ^ α₂ * v u / v (mul2PowP p B 1 u)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r hr => by rw [(mem_liftFiber_iff.mp hr).2]
    rw [hpull]
    symm
    refine Finset.sum_subset (shell_subset_coprime hB) fun u hu hnot => ?_
    rw [log_two_rpow_ratio_off_shell hp hp_odd hc hB hα₂ heig hu hnot, mul_zero]
  rw [hpot, hsplit_u, hgroup]

/-! ## 4. Theorems 6 & 7: Global 1-Digit Fiber-Oscillation Sandwich & `Q1` Criterion -/

/-- **Theorem 6 (`bellman_eigenvalue_fiber_oscillation_sandwich`):**
Exact universal lower and upper bounds on any exact level-`B` Bellman eigenvalue `μ` in terms of
the 1-digit fiber minima and maxima of `v`. -/
theorem bellman_eigenvalue_fiber_oscillation_sandwich
    {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    kirchhoffLamP p α * ((p : ℝ) * fiberMinSum p B v) / (∑ u ∈ coprimeModP p B, v u) ≤ μ ∧
    μ ≤ kirchhoffLamP p α * ((p : ℝ) * fiberMaxSum p B v) / (∑ u ∈ coprimeModP p B, v u) := by
  set S : Finset ℕ := oddChildLevel2Shell p c (B - 1)
  have hsub : S ⊆ coprimeModP p B := shell_subset_coprime hB
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)]
  have hv_sum_pos : 0 < ∑ u ∈ coprimeModP p B, v u :=
    Finset.sum_pos (fun u hu => heig.2.1 u hu) (coprimeModP_nonempty hp (by omega))
  have hdiff_eq :
      (1 - (2 : ℝ) ^ (-α)) * μ * (∑ u ∈ coprimeModP p B, v u) =
      ∑ u ∈ S, (μ * v u - (2 : ℝ) ^ (-α) * μ * v (mul2PowP p B 1 u)) := by
    have hfull :
        (1 - (2 : ℝ) ^ (-α)) * μ * (∑ u ∈ coprimeModP p B, v u) =
        ∑ u ∈ coprimeModP p B, (μ * v u - (2 : ℝ) ^ (-α) * μ * v (mul2PowP p B 1 u)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_mul2PowP_coprimeModP_eq hp hp_odd (by omega) v]
      ring
    rw [hfull]
    symm
    refine Finset.sum_subset hsub fun u hu hnot => ?_
    have hv_eq := bellman_eigenvector_off_shell_mul2_eq hp hp_odd hc hB hα heig hu hnot
    rw [hv_eq]; ring
  have hS_img : (coprimeModP p (B - 1)).image (oddChildModP p c B) = S := by
    have h := (oddChildModP_image_eq_level2_shell (p := p) (k := B - 1) (c := c)
      hp hp_odd hc (by omega)).1
    simpa [S, show B - 1 + 1 = B by omega] using h
  have hS_inj : Set.InjOn (oddChildModP p c B) (coprimeModP p (B - 1) : Set ℕ) := by
    have h := oddChildModP_injOn (p := p) (k := B - 1) (c := c) hp hp_odd (by omega)
    simpa [show B - 1 + 1 = B by omega] using h
  have hrewrite : ∑ u ∈ S, (μ * v u - (2 : ℝ) ^ (-α) * μ * v (mul2PowP p B 1 u)) =
      ∑ w ∈ coprimeModP p (B - 1),
        (μ * v (oddChildModP p c B w) -
          (2 : ℝ) ^ (-α) * μ * v (mul2PowP p B 1 (oddChildModP p c B w))) := by
    rw [← hS_img, Finset.sum_image hS_inj]
  have hlam_id : ((p : ℝ) / 2) ^ α / (1 - (2 : ℝ) ^ (-α)) = (p : ℝ) * kirchhoffLamP p α :=
    half_p_rpow_div_one_sub hp hα
  have hlb_sum : ((p : ℝ) / 2) ^ α * fiberMinSum p B v ≤
      (1 - (2 : ℝ) ^ (-α)) * μ * (∑ u ∈ coprimeModP p B, v u) := by
    rw [hdiff_eq, hrewrite]
    unfold fiberMinSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have hne := liftFiber_nonempty hp (by omega) hw
    rw [dite_eq_left hne]
    linarith [(bellman_eigenvector_shell_two_map_sandwich hp hp_odd hc hB hα heig hw).1]
  have hub_sum : (1 - (2 : ℝ) ^ (-α)) * μ * (∑ u ∈ coprimeModP p B, v u) ≤
      ((p : ℝ) / 2) ^ α * fiberMaxSum p B v := by
    rw [hdiff_eq, hrewrite]
    unfold fiberMaxSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have hne := liftFiber_nonempty hp (by omega) hw
    rw [dite_eq_left hne]
    linarith [(bellman_eigenvector_shell_two_map_sandwich hp hp_odd hc hB hα heig hw).2]
  constructor
  · rw [div_le_iff₀ hv_sum_pos]
    have h := (div_le_iff₀ h1q_pos).mp (by
      calc ((p : ℝ) / 2) ^ α * fiberMinSum p B v / (1 - (2 : ℝ) ^ (-α))
          ≤ μ * (∑ u ∈ coprimeModP p B, v u) := by
            rw [div_le_iff₀ h1q_pos]; linarith [hlb_sum])
    have hlhs_eq : kirchhoffLamP p α * ((p : ℝ) * fiberMinSum p B v) =
        ((p : ℝ) / 2) ^ α * fiberMinSum p B v / (1 - (2 : ℝ) ^ (-α)) := by
      rw [show ((p : ℝ) / 2) ^ α * fiberMinSum p B v / (1 - (2 : ℝ) ^ (-α)) =
            (((p : ℝ) / 2) ^ α / (1 - (2 : ℝ) ^ (-α))) * fiberMinSum p B v by ring, hlam_id]
      ring
    rw [hlhs_eq]
    exact (div_le_iff₀ h1q_pos).mpr (by linarith [hlb_sum])
  · rw [le_div_iff₀ hv_sum_pos]
    have hrhs_eq : kirchhoffLamP p α * ((p : ℝ) * fiberMaxSum p B v) =
        ((p : ℝ) / 2) ^ α * fiberMaxSum p B v / (1 - (2 : ℝ) ^ (-α)) := by
      rw [show ((p : ℝ) / 2) ^ α * fiberMaxSum p B v / (1 - (2 : ℝ) ^ (-α)) =
            (((p : ℝ) / 2) ^ α / (1 - (2 : ℝ) ^ (-α))) * fiberMaxSum p B v by ring, hlam_id]
      ring
    rw [hrhs_eq]
    exact (le_div_iff₀ h1q_pos).mpr (by linarith [hub_sum])

/-- **Theorem 7a (`fiber_min_ratio_le_fekete`):**
For any exact level-`B` Bellman eigenpair `(μ, v)`, the `L¹(v)` fiber-min ratio lower-bounds
`feketeKrasikovFloor p α` unconditionally. -/
theorem fiber_min_ratio_le_fekete
    {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    ((p : ℝ) * fiberMinSum p B v) / (∑ u ∈ coprimeModP p B, v u) ≤
      feketeKrasikovFloor p α := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hmu_adm : μ ∈ klBellmanAdmissible p c B α := by
    refine ⟨v, heig.2.1, ?_⟩
    intro r hr
    have hu : r % p ^ B ∈ coprimeModP p B := by
      simpa [show B + 1 - 1 = B by omega] using
        mod_pred_mem_coprimeModP hp (k := B + 1) (by omega) hr
    exact heig.2.2.1 (r % p ^ B) hu r (mem_liftFiber_iff.mpr ⟨hr, rfl⟩)
  have hmu_le_fek : μ ≤ feketeKrasikovFloor p α * kirchhoffLamP p α :=
    (le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc (by omega : 1 ≤ B) hα) hmu_adm).trans
      (klBellmanRadius_le_fekete_mul_lam hp hp_odd hc (by omega : 1 ≤ B) hα)
  have hlb := (bellman_eigenvalue_fiber_oscillation_sandwich hp hp_odd hc hB hα heig).1
  have hmul : kirchhoffLamP p α *
      (((p : ℝ) * fiberMinSum p B v) / (∑ u ∈ coprimeModP p B, v u)) ≤
      kirchhoffLamP p α * feketeKrasikovFloor p α := by
    calc kirchhoffLamP p α *
          (((p : ℝ) * fiberMinSum p B v) / (∑ u ∈ coprimeModP p B, v u))
        = kirchhoffLamP p α * ((p : ℝ) * fiberMinSum p B v) / (∑ u ∈ coprimeModP p B, v u) := by
          ring
      _ ≤ μ := hlb
      _ ≤ feketeKrasikovFloor p α * kirchhoffLamP p α := hmu_le_fek
      _ = kirchhoffLamP p α * feketeKrasikovFloor p α := by ring
  exact le_of_mul_le_mul_left hmul hlam_pos

/-- **Theorem 7b (`bellman_eigenvalue_ge_lam_div_fiber_osc`):**
If `v w₁ ≤ Ω * v w₂` on every 1-digit fiber `F_w`, then `kirchhoffLamP p α / Ω ≤ μ` and
`1 / Ω ≤ feketeKrasikovFloor p α`. -/
theorem bellman_eigenvalue_ge_lam_div_fiber_osc
    {p B : ℕ} {c : ℤ} {α μ Ω : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (hΩ : 0 < Ω) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hosc : ∀ w ∈ coprimeModP p (B - 1),
      ∀ w₁ ∈ liftFiber p (B - 1) w, ∀ w₂ ∈ liftFiber p (B - 1) w, v w₁ ≤ Ω * v w₂) :
    kirchhoffLamP p α / Ω ≤ μ ∧ 1 / Ω ≤ feketeKrasikovFloor p α := by
  have hv_sum_pos : 0 < ∑ u ∈ coprimeModP p B, v u :=
    Finset.sum_pos (fun u hu => heig.2.1 u hu) (coprimeModP_nonempty hp (by omega))
  have hsum_le : ∑ u ∈ coprimeModP p B, v u ≤ Ω * ((p : ℝ) * fiberMinSum p B v) := by
    have hsplit : ∑ u ∈ coprimeModP p B, v u =
        ∑ w ∈ coprimeModP p (B - 1), ∑ w' ∈ liftFiber p (B - 1) w, v w' := by
      simpa [show B - 1 + 1 = B by omega] using liftFiber_sum_eq hp (by omega : 1 ≤ B - 1) v
    rw [hsplit]
    unfold fiberMinSum
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have hne := liftFiber_nonempty hp (by omega) hw
    rw [dite_eq_left hne]
    rcases Finset.exists_mem_eq_inf' hne v with ⟨w₂, hw₂, hmin_eq⟩
    calc ∑ w' ∈ liftFiber p (B - 1) w, v w'
        ≤ ∑ _w' ∈ liftFiber p (B - 1) w, Ω * v w₂ :=
          Finset.sum_le_sum fun w₁ hw₁ => hosc w hw w₁ hw₁ w₂ hw₂
      _ = ((liftFiber p (B - 1) w).card : ℝ) * (Ω * v w₂) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = Ω * ((p : ℝ) * (liftFiber p (B - 1) w).inf' hne v) := by
          rw [liftFiber_card_eq hp (by omega) hw, hmin_eq]; ring
  have hratio_ge : 1 / Ω ≤ ((p : ℝ) * fiberMinSum p B v) / (∑ u ∈ coprimeModP p B, v u) := by
    rw [div_le_div_iff₀ hΩ hv_sum_pos]; linarith
  have hlb := (bellman_eigenvalue_fiber_oscillation_sandwich hp hp_odd hc hB hα heig).1
  have hlam_pos := kirchhoffLamP_pos hp hα
  constructor
  · calc kirchhoffLamP p α / Ω
        = kirchhoffLamP p α * (1 / Ω) := by ring
      _ ≤ kirchhoffLamP p α * (((p : ℝ) * fiberMinSum p B v) / (∑ u ∈ coprimeModP p B, v u)) :=
          mul_le_mul_of_nonneg_left hratio_ge hlam_pos.le
      _ = kirchhoffLamP p α * ((p : ℝ) * fiberMinSum p B v) / (∑ u ∈ coprimeModP p B, v u) := by
          ring
      _ ≤ μ := hlb
  · exact hratio_ge.trans (fiber_min_ratio_le_fekete hp hp_odd hc hB hα heig)

/-- **Theorem 7c (`fiber_oscillation_tendsto_one_implies_fekete_eq_one`):**
Direct `Q1` criterion: any sequence of exact positive Bellman eigenpairs `(μ_n, v_n)` at levels
`B_n ≥ 2` whose `L¹(v)` fiber-min ratio converges to `1` proves `feketeKrasikovFloor p α = 1`. -/
theorem fiber_oscillation_tendsto_one_implies_fekete_eq_one
    {p : ℕ} {c : ℤ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (Bseq : ℕ → ℕ) (μseq : ℕ → ℝ) (vseq : ℕ → ℕ → ℝ)
    (hB : ∀ n, 2 ≤ Bseq n)
    (heig : ∀ n, IsExactBellmanEigenpair p c (Bseq n) α (μseq n) (vseq n))
    (htend : Tendsto (fun n => ((p : ℝ) * fiberMinSum p (Bseq n) (vseq n)) /
        (∑ u ∈ coprimeModP p (Bseq n), vseq n u)) atTop (nhds 1)) :
    feketeKrasikovFloor p α = 1 := by
  have hle_one : feketeKrasikovFloor p α ≤ 1 := by
    have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
      have := Int.le_of_dvd (by norm_num) h; have := hp.two_le; omega
    exact ciSup_le fun M =>
      Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
        (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)
  have hge_one : 1 ≤ feketeKrasikovFloor p α :=
    le_of_tendsto htend (Eventually.of_forall fun n =>
      fiber_min_ratio_le_fekete hp hp_odd hc (hB n) hα (heig n))
  exact le_antisymm hle_one hge_one

/-! ## 5. Principal Declaration `#658` -/

/-- **Principal Declaration `#658` (`krasikov_bellman_eigenvector_two_map_law_and_fiber_sandwich_core`):**
Bundles the exact unconditional all-odd-prime (`p ≥ 3, p ∤ c, B ≥ 2, α > 0`, no `orderOf`
hypothesis) nonlinear Bellman eigenvector two-map law, off-shell policy equivariance (`DE-0378`),
shell two-map min/max sandwich, universal Haar shell log-ratio conservation, exact shell reduction
of `#657`'s `bellmanPotentialLogShift`, global 1-digit fiber-oscillation eigenvalue sandwich, and
`Q1` limit criterion (`collatz_conjecture_closed = false`). -/
theorem krasikov_bellman_eigenvector_two_map_law_and_fiber_sandwich_core :
    (∀ {p B u : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      u ∈ coprimeModP p B → u ∉ oddChildLevel2Shell p c (B - 1) →
      v u = (2 : ℝ) ^ (-α) * v (mul2PowP p B 1 u)) ∧
    (∀ {p B u r : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      u ∈ coprimeModP p B → u ∉ oddChildLevel2Shell p c (B - 1) →
      r ∈ liftFiber p B u →
      (klCycleSum p c (B + 1) α v r = μ * v u ↔
        klCycleSum p c (B + 1) α v (mul2PowP p (B + 1) 1 r) = μ * v (mul2PowP p B 1 u))) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      (((coprimeModP p (B - 1)).card : ℝ)⁻¹) *
        ∑ u ∈ oddChildLevel2Shell p c (B - 1),
          Real.log ((2 : ℝ) ^ α * v u / v (mul2PowP p B 1 u)) =
        (p : ℝ) * α * Real.log 2) ∧
    (∀ {p B : ℕ} {c : ℤ} {α₁ α₂ μ₂ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α₁ → 0 < α₂ →
      IsExactBellmanEigenpair p c B α₂ μ₂ v →
      (1 - (2 : ℝ) ^ (-α₁)) * bellmanPotentialLogShift p B α₁ ν v =
        (∑ u ∈ oddChildLevel2Shell p c (B - 1),
          (∑ r ∈ liftFiber p B u, profiniteNuToSigma p α₁ ν (B + 1) r) *
            Real.log ((2 : ℝ) ^ α₂ * v u / v (mul2PowP p B 1 u))) -
        (α₂ * Real.log 2) * (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      kirchhoffLamP p α * ((p : ℝ) * fiberMinSum p B v) / (∑ u ∈ coprimeModP p B, v u) ≤ μ ∧
      μ ≤ kirchhoffLamP p α * ((p : ℝ) * fiberMaxSum p B v) / (∑ u ∈ coprimeModP p B, v u)) ∧
    (∀ {p : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      ∀ (Bseq : ℕ → ℕ) (μseq : ℕ → ℝ) (vseq : ℕ → ℕ → ℝ),
      (∀ n, 2 ≤ Bseq n) →
      (∀ n, IsExactBellmanEigenpair p c (Bseq n) α (μseq n) (vseq n)) →
      Tendsto (fun n => ((p : ℝ) * fiberMinSum p (Bseq n) (vseq n)) /
          (∑ u ∈ coprimeModP p (Bseq n), vseq n u)) atTop (nhds 1) →
      feketeKrasikovFloor p α = 1) :=
  ⟨fun hp ho hc hB hα he hu hoff =>
      bellman_eigenvector_off_shell_mul2_eq hp ho hc hB hα he hu hoff,
   fun hp ho hc hB hα he hu hoff hr =>
      bellman_optimal_policy_off_shell_mul2_equivariant hp ho hc hB hα he hu hoff hr,
   fun hp ho hc hB hα he =>
      bellman_eigenvector_haar_shell_log_ratio_conservation hp ho hc hB hα he,
   fun hp ho hc hB hα₁ hα₂ he =>
      bellmanPotentialLogShift_eq_shell_reduction hp ho hc hB hα₁ hα₂ he,
   fun hp ho hc hB hα he =>
      bellman_eigenvalue_fiber_oscillation_sandwich hp ho hc hB hα he,
   fun hp ho hc hα Bseq μseq vseq hB he ht =>
      fiber_oscillation_tendsto_one_implies_fekete_eq_one hp ho hc hα Bseq μseq vseq hB he ht⟩

end

end CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapLawAndFiberSandwichCore

-- APAF Bioinformatics | KrasikovBellmanEigenvectorTwoMapLawAndFiberSandwichCore.lean | Approved | 2026-12-25
