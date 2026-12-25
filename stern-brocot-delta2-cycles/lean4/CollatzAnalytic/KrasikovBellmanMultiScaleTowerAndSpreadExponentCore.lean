/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanMultiScaleTowerBase
import CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapLawAndFiberSandwichCore

/-!
# Multi-Scale `klLiftIter` Sandwich, `L¹` Span & Sub-Exponential Spread Criterion (`#659` Core)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems across **all** odd primes `p ≥ 3`,
`p ∤ c`, `B ≥ 2`, `α > 0` (zero `orderOf` hypothesis):

1. `cylMin_cylMax_klLiftIter_sandwich` and `normalizedSyracuseDensity_bellman_eigenvector_sandwich`:
   exact `K`-step iterated `klLiftIter` and `normalizedSyracuseDensity` pointwise sandwiches.
2. `cylMin_cylMax_l1_step_sandwich`, `cylSpan_l1_recurrence`, and
   `cylMin_cylMax_l1_telescoping_sandwich`: exact `L¹` cylinder and span inequalities.
3. `min_div_mean_root_le_fekete` and `fekete_lt_one_implies_exponential_spread`:
   exact global `(min v / mean v)^{1/(B-1)} ≤ μ / λ_p(α) ≤ feketeKrasikovFloor p α` quantifying
   `DE-0377`.
4. `subexponential_mean_div_min_implies_fekete_eq_one`: direct `Q1` criterion bypassing `DE-0377`.
5. Principal declaration `#659`:
   `krasikov_bellman_multiscale_tower_and_spread_exponent_core`.
-/

namespace CollatzAnalytic.KrasikovBellmanMultiScaleTowerAndSpreadExponentCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapLawAndFiberSandwichCore
open CollatzAnalytic.KrasikovBellmanMultiScaleTowerBase

/-! ## 1. Theorem 4: Exact `K`-Step `klLiftIter` & `normalizedSyracuseDensity` Sandwiches -/

/-- **Theorem 4a (`cylMin_cylMax_klLiftIter_sandwich`):**
Exact `m`-step iterated `klLiftIter` pointwise sandwich for all `1 ≤ K ≤ B - 1` and `m ≤ K`. -/
theorem cylMin_cylMax_klLiftIter_sandwich {p B K : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hK1 : 1 ≤ K) (hKB : K + 1 ≤ B) :
    ∀ m, m ≤ K → ∀ z ∈ coprimeModP p (B - K + m),
      klLiftIter p c α (B - K) (cylMin p B v K) m z ≤ μ ^ m * cylMin p B v (K - m) z ∧
      μ ^ m * cylMax p B v (K - m) z ≤ klLiftIter p c α (B - K) (cylMax p B v K) m z
  | 0, _, z, _ => by simp [klLiftIter]
  | m + 1, hm, z, hz => by
      have ih := cylMin_cylMax_klLiftIter_sandwich hp hp_odd hc hB hα heig hK1 hKB m (by omega)
      have hlvl : B - K + m + 1 = B - (K - (m + 1)) := by omega
      have hpred : B - K + m + 1 - 1 = B - K + m := by omega
      have hz' : z ∈ coprimeModP p (B - (K - (m + 1))) := by
        simpa [show B - K + (m + 1) = B - (K - (m + 1)) by omega] using hz
      have hgreen := cylMin_cylMax_greens_function_sandwich hp hp_odd hc hB hα heig
        (k := K - (m + 1)) (by omega) hz'
      have hsub_eq : K - (m + 1) + 1 = K - m := by omega
      rw [hsub_eq] at hgreen
      have hμ_nn : 0 ≤ μ ^ m := pow_nonneg heig.1.le m
      constructor
      · change klCycleSum p c (B - K + m + 1) α (klLiftIter p c α (B - K) (cylMin p B v K) m) z ≤
          μ ^ (m + 1) * cylMin p B v (K - (m + 1)) z
        calc klCycleSum p c (B - K + m + 1) α (klLiftIter p c α (B - K) (cylMin p B v K) m) z
            ≤ klCycleSum p c (B - K + m + 1) α (fun u => μ ^ m * cylMin p B v (K - m) u) z :=
              klCycleSum_mono hp hα (fun u hu => (ih u (by simpa [hpred] using hu)).1) z
          _ = μ ^ m * klCycleSum p c (B - (K - (m + 1))) α (cylMin p B v (K - m)) z := by
              rw [klCycleSum_const_mul, hlvl]
          _ ≤ μ ^ m * (μ * cylMin p B v (K - (m + 1)) z) :=
              mul_le_mul_of_nonneg_left hgreen.1 hμ_nn
          _ = μ ^ (m + 1) * cylMin p B v (K - (m + 1)) z := by rw [pow_succ]; ring
      · change μ ^ (m + 1) * cylMax p B v (K - (m + 1)) z ≤
          klCycleSum p c (B - K + m + 1) α (klLiftIter p c α (B - K) (cylMax p B v K) m) z
        calc μ ^ (m + 1) * cylMax p B v (K - (m + 1)) z
            = μ ^ m * (μ * cylMax p B v (K - (m + 1)) z) := by rw [pow_succ]; ring
          _ ≤ μ ^ m * klCycleSum p c (B - (K - (m + 1))) α (cylMax p B v (K - m)) z :=
              mul_le_mul_of_nonneg_left hgreen.2 hμ_nn
          _ = klCycleSum p c (B - K + m + 1) α (fun u => μ ^ m * cylMax p B v (K - m) u) z := by
              rw [klCycleSum_const_mul, hlvl]
          _ ≤ klCycleSum p c (B - K + m + 1) α (klLiftIter p c α (B - K) (cylMax p B v K) m) z :=
              klCycleSum_mono hp hα (fun u hu => (ih u (by simpa [hpred] using hu)).2) z

private lemma klLiftIter_mono_on {p k₀ : ℕ} {c : ℤ} {α : ℝ} (hp : p.Prime) (hα : 0 < α)
    {f g : ℕ → ℝ} (hfg : ∀ u ∈ coprimeModP p k₀, f u ≤ g u) :
    ∀ m, ∀ r ∈ coprimeModP p (k₀ + m),
      klLiftIter p c α k₀ f m r ≤ klLiftIter p c α k₀ g m r
  | 0, r, hr => by simpa [klLiftIter] using hfg r (by simpa using hr)
  | m + 1, r, _ =>
      klCycleSum_mono hp hα (fun u hu =>
        klLiftIter_mono_on hp hα hfg m u (by simpa [show k₀ + m + 1 - 1 = k₀ + m by omega] using hu)) r

private lemma klLiftIter_const_mul_eq {p k₀ : ℕ} {c : ℤ} {α : ℝ} (t : ℝ) (f : ℕ → ℝ) :
    ∀ m r, klLiftIter p c α k₀ (fun u => t * f u) m r = t * klLiftIter p c α k₀ f m r
  | 0, _ => rfl
  | m + 1, r => by
      change klCycleSum p c (k₀ + m + 1) α (klLiftIter p c α k₀ (fun u => t * f u) m) r =
        t * klCycleSum p c (k₀ + m + 1) α (klLiftIter p c α k₀ f m) r
      have heq : klCycleSum p c (k₀ + m + 1) α (klLiftIter p c α k₀ (fun u => t * f u) m) r =
          klCycleSum p c (k₀ + m + 1) α (fun u => t * klLiftIter p c α k₀ f m u) r := by
        have hfun : klLiftIter p c α k₀ (fun u => t * f u) m =
            fun u => t * klLiftIter p c α k₀ f m u := funext (klLiftIter_const_mul_eq t f m)
        rw [hfun]
      rw [heq, klCycleSum_const_mul]

/-- **Theorem 4b (`normalizedSyracuseDensity_bellman_eigenvector_sandwich`):**
Exact pointwise comparison between the linear iterated Syracuse density `normalizedSyracuseDensity`
and any exact positive level-`B` Bellman eigenvector `v`. -/
theorem normalizedSyracuseDensity_bellman_eigenvector_sandwich
    {p B u : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hu : u ∈ coprimeModP p B) :
    let hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
    (coprimeModP p B).inf' hneB v * normalizedSyracuseDensity p c α (B - 1) u ≤
      (μ / kirchhoffLamP p α) ^ (B - 1) * v u ∧
    (μ / kirchhoffLamP p α) ^ (B - 1) * v u ≤
      (coprimeModP p B).sup' hneB v * normalizedSyracuseDensity p c α (B - 1) u := by
  intro hneB
  set m_v : ℝ := (coprimeModP p B).inf' hneB v
  set M_v : ℝ := (coprimeModP p B).sup' hneB v
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hlam_pow_pos : 0 < (kirchhoffLamP p α) ^ (B - 1) := pow_pos hlam_pos (B - 1)
  have hB1 : B - (B - 1) = 1 := by omega
  have hB_add : B - (B - 1) + (B - 1) = B := by omega
  have hit := cylMin_cylMax_klLiftIter_sandwich hp hp_odd hc hB hα heig
    (K := B - 1) (by omega) (by omega) (B - 1) le_rfl u (by simpa [hB_add] using hu)
  have hlo : m_v * klLiftIter p c α 1 (fun _ => 1) (B - 1) u ≤
      klLiftIter p c α (B - (B - 1)) (cylMin p B v (B - 1)) (B - 1) u := by
    rw [hB1, ← klLiftIter_const_mul_eq m_v (fun _ => (1 : ℝ)) (B - 1) u]
    refine klLiftIter_mono_on hp hα ?_ (B - 1) u (by simpa [show 1 + (B - 1) = B by omega] using hu)
    intro w hw
    simpa only [mul_one] using
      global_min_le_cylMin hp (by omega) (B - 1) le_rfl w (by simpa [hB1] using hw)
  have hhi : klLiftIter p c α (B - (B - 1)) (cylMax p B v (B - 1)) (B - 1) u ≤
      M_v * klLiftIter p c α 1 (fun _ => 1) (B - 1) u := by
    rw [hB1, ← klLiftIter_const_mul_eq M_v (fun _ => (1 : ℝ)) (B - 1) u]
    refine klLiftIter_mono_on hp hα ?_ (B - 1) u (by simpa [show 1 + (B - 1) = B by omega] using hu)
    intro w hw
    simpa only [mul_one] using
      cylMax_le_global_max hp (by omega) (B - 1) le_rfl w (by simpa [hB1] using hw)
  have hm_eq : cylMin p B v (B - 1 - (B - 1)) u = v u := by simp [cylMin]
  have hM_eq : cylMax p B v (B - 1 - (B - 1)) u = v u := by simp [cylMax]
  have hdiv_lo : m_v * (klLiftIter p c α 1 (fun _ => 1) (B - 1) u / (kirchhoffLamP p α) ^ (B - 1)) ≤
      (μ ^ (B - 1) * v u) / (kirchhoffLamP p α) ^ (B - 1) := by
    rw [← mul_div_assoc]
    have h1 := hlo.trans hit.1
    rw [hm_eq] at h1
    exact div_le_div_of_nonneg_right h1 hlam_pow_pos.le
  have hdiv_hi : (μ ^ (B - 1) * v u) / (kirchhoffLamP p α) ^ (B - 1) ≤
      M_v * (klLiftIter p c α 1 (fun _ => 1) (B - 1) u / (kirchhoffLamP p α) ^ (B - 1)) := by
    rw [← mul_div_assoc]
    have h2 := hit.2.trans hhi
    rw [hM_eq] at h2
    exact div_le_div_of_nonneg_right h2 hlam_pow_pos.le
  unfold normalizedSyracuseDensity
  exact ⟨by simpa [div_pow, mul_div_right_comm] using hdiv_lo,
         by simpa [div_pow, mul_div_right_comm] using hdiv_hi⟩

/-! ## 2. Theorem 5: Multi-Scale `L¹` Cylinder, Span & Telescoping Power Sandwiches -/

/-- **Theorem 5a (`cylMin_cylMax_l1_step_sandwich` & `cylSpan_l1_recurrence`):**
Exact `L¹` step inequalities on `cylMin`, `cylMax`, and `cylSpan` at every depth `k + 2 ≤ B`. -/
theorem cylMin_cylMax_l1_step_sandwich
    {p B k : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hk : k + 2 ≤ B) :
    kirchhoffLamP p α * ((p : ℝ) * ∑ y ∈ coprimeModP p (B - k - 1), cylMin p B v (k + 1) y) ≤
      μ * (∑ z ∈ coprimeModP p (B - k), cylMin p B v k z) ∧
    μ * (∑ z ∈ coprimeModP p (B - k), cylMax p B v k z) ≤
      kirchhoffLamP p α * ((p : ℝ) * ∑ y ∈ coprimeModP p (B - k - 1), cylMax p B v (k + 1) y) := by
  rcases cylMin_cylMax_two_map_hierarchy hp hp_odd hc hB hα heig k hk with ⟨hoff, hon⟩
  set m : ℕ := B - k
  set S : Finset ℕ := oddChildLevel2Shell p c (m - 1)
  have hS_img : (coprimeModP p (m - 1)).image (oddChildModP p c m) = S := by
    have h := (oddChildModP_image_eq_level2_shell (p := p) (k := m - 1) (c := c)
      hp hp_odd hc (by omega)).1
    simpa [S, show m - 1 + 1 = m by omega] using h
  have hS_inj : Set.InjOn (oddChildModP p c m) (coprimeModP p (m - 1) : Set ℕ) := by
    have h := oddChildModP_injOn (p := p) (k := m - 1) (c := c) hp hp_odd (by omega)
    simpa [show m - 1 + 1 = m by omega] using h
  have hS_sub : S ⊆ coprimeModP p m := by
    intro z hz; rw [show S = oddChildLevel2Shell p c (m - 1) from rfl, oddChildLevel2Shell,
      Finset.mem_filter, show m - 1 + 1 = m by omega] at hz; exact hz.1
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)]
  have hlam_id : ((p : ℝ) / 2) ^ α / (1 - (2 : ℝ) ^ (-α)) = (p : ℝ) * kirchhoffLamP p α :=
    half_p_rpow_div_one_sub hp hα
  have hdiff : ∀ (f : ℕ → ℝ),
      (1 - (2 : ℝ) ^ (-α)) * μ * (∑ z ∈ coprimeModP p m, f z) =
      ∑ z ∈ coprimeModP p m, (μ * f z - (2 : ℝ) ^ (-α) * μ * f (mul2PowP p m 1 z)) := fun f => by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_mul2PowP_coprimeModP_eq hp hp_odd (by omega) f]
    ring
  constructor
  · have hsum : ((p : ℝ) / 2) ^ α * ∑ y ∈ coprimeModP p (m - 1), cylMin p B v (k + 1) y ≤
        (1 - (2 : ℝ) ^ (-α)) * μ * ∑ z ∈ coprimeModP p m, cylMin p B v k z := by
      rw [hdiff]
      have hred : ∑ z ∈ coprimeModP p m,
            (μ * cylMin p B v k z - (2 : ℝ) ^ (-α) * μ * cylMin p B v k (mul2PowP p m 1 z)) =
          ∑ y ∈ coprimeModP p (m - 1),
            (μ * cylMin p B v k (oddChildModP p c m y) -
              (2 : ℝ) ^ (-α) * μ * cylMin p B v k (mul2PowP p m 1 (oddChildModP p c m y))) := by
        rw [← Finset.sum_image (f := fun z => μ * cylMin p B v k z -
              (2 : ℝ) ^ (-α) * μ * cylMin p B v k (mul2PowP p m 1 z)) hS_inj, hS_img]
        symm
        exact Finset.sum_subset hS_sub fun z hz hz_off => by rw [(hoff z hz hz_off).1]; ring
      rw [hred, Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy => by linarith [(hon y hy).1]
    have hdiv : ((p : ℝ) / 2) ^ α / (1 - (2 : ℝ) ^ (-α)) *
          ∑ y ∈ coprimeModP p (m - 1), cylMin p B v (k + 1) y ≤
        μ * ∑ z ∈ coprimeModP p m, cylMin p B v k z := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h1q_pos]; linarith
    rw [hlam_id] at hdiv; linarith
  · have hsum : (1 - (2 : ℝ) ^ (-α)) * μ * ∑ z ∈ coprimeModP p m, cylMax p B v k z ≤
        ((p : ℝ) / 2) ^ α * ∑ y ∈ coprimeModP p (m - 1), cylMax p B v (k + 1) y := by
      rw [hdiff]
      have hred : ∑ z ∈ coprimeModP p m,
            (μ * cylMax p B v k z - (2 : ℝ) ^ (-α) * μ * cylMax p B v k (mul2PowP p m 1 z)) =
          ∑ y ∈ coprimeModP p (m - 1),
            (μ * cylMax p B v k (oddChildModP p c m y) -
              (2 : ℝ) ^ (-α) * μ * cylMax p B v k (mul2PowP p m 1 (oddChildModP p c m y))) := by
        rw [← Finset.sum_image (f := fun z => μ * cylMax p B v k z -
              (2 : ℝ) ^ (-α) * μ * cylMax p B v k (mul2PowP p m 1 z)) hS_inj, hS_img]
        symm
        exact Finset.sum_subset hS_sub fun z hz hz_off => by rw [(hoff z hz hz_off).2]; ring
      rw [hred, Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy => by linarith [(hon y hy).2]
    have hdiv : μ * ∑ z ∈ coprimeModP p m, cylMax p B v k z ≤
        ((p : ℝ) / 2) ^ α / (1 - (2 : ℝ) ^ (-α)) *
          ∑ y ∈ coprimeModP p (m - 1), cylMax p B v (k + 1) y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1q_pos]; linarith
    rw [hlam_id] at hdiv; linarith

/-- **Theorem 5b (`cylSpan_l1_recurrence`):**
Exact `L¹` oscillation-span recurrence across every scale `k + 2 ≤ B`. -/
theorem cylSpan_l1_recurrence
    {p B k : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hk : k + 2 ≤ B) :
    μ * (∑ z ∈ coprimeModP p (B - k), cylSpan p B v k z) ≤
      kirchhoffLamP p α * ((p : ℝ) * ∑ y ∈ coprimeModP p (B - k - 1), cylSpan p B v (k + 1) y) := by
  rcases cylMin_cylMax_l1_step_sandwich hp hp_odd hc hB hα heig hk with ⟨hmin, hmax⟩
  unfold cylSpan
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  linarith

/-- **Theorem 5c (`cylMin_cylMax_l1_telescoping_sandwich`):**
Exact `K`-step `L¹` cylinder power sandwich for all `1 ≤ K ≤ B - 1`. -/
theorem cylMin_cylMax_l1_telescoping_sandwich
    {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    ∀ K, K ≤ B - 1 →
      ((p : ℝ) ^ K * ∑ y ∈ coprimeModP p (B - K), cylMin p B v K y) /
          (∑ u ∈ coprimeModP p B, v u) ≤ (μ / kirchhoffLamP p α) ^ K ∧
      (μ / kirchhoffLamP p α) ^ K ≤
        ((p : ℝ) ^ K * ∑ y ∈ coprimeModP p (B - K), cylMax p B v K y) /
          (∑ u ∈ coprimeModP p B, v u)
  | 0, _ => by
      have hv_pos := Finset.sum_pos (fun u hu => heig.2.1 u hu) (coprimeModP_nonempty hp (by omega))
      simp [cylMin, cylMax, div_self hv_pos.ne']
  | K + 1, hK => by
      have ih := cylMin_cylMax_l1_telescoping_sandwich hp hp_odd hc hB hα heig K (by omega)
      have hstep := cylMin_cylMax_l1_step_sandwich hp hp_odd hc hB hα heig (k := K) (by omega)
      have hlam_pos := kirchhoffLamP_pos hp hα
      have hv_pos := Finset.sum_pos (fun u hu => heig.2.1 u hu) (coprimeModP_nonempty hp (by omega))
      have hp_nn : 0 ≤ (p : ℝ) ^ K := by positivity
      have hsub_eq : B - K - 1 = B - (K + 1) := by omega
      constructor
      · have h1 : (p : ℝ) * ∑ y ∈ coprimeModP p (B - (K + 1)), cylMin p B v (K + 1) y ≤
            (μ / kirchhoffLamP p α) * ∑ z ∈ coprimeModP p (B - K), cylMin p B v K z := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlam_pos]; rw [hsub_eq] at hstep; linarith [hstep.1]
        calc ((p : ℝ) ^ (K + 1) * ∑ y ∈ coprimeModP p (B - (K + 1)), cylMin p B v (K + 1) y) /
              (∑ u ∈ coprimeModP p B, v u)
            = (p : ℝ) ^ K * ((p : ℝ) * ∑ y ∈ coprimeModP p (B - (K + 1)), cylMin p B v (K + 1) y) /
                (∑ u ∈ coprimeModP p B, v u) := by rw [pow_succ]; ring
          _ ≤ (p : ℝ) ^ K * ((μ / kirchhoffLamP p α) * ∑ z ∈ coprimeModP p (B - K), cylMin p B v K z) /
                (∑ u ∈ coprimeModP p B, v u) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hp_nn) hv_pos.le
          _ = (μ / kirchhoffLamP p α) *
                (((p : ℝ) ^ K * ∑ z ∈ coprimeModP p (B - K), cylMin p B v K z) /
                  (∑ u ∈ coprimeModP p B, v u)) := by ring
          _ ≤ (μ / kirchhoffLamP p α) * (μ / kirchhoffLamP p α) ^ K :=
              mul_le_mul_of_nonneg_left ih.1 (div_nonneg heig.1.le hlam_pos.le)
          _ = (μ / kirchhoffLamP p α) ^ (K + 1) := by rw [pow_succ']
      · have h2 : (μ / kirchhoffLamP p α) * ∑ z ∈ coprimeModP p (B - K), cylMax p B v K z ≤
            (p : ℝ) * ∑ y ∈ coprimeModP p (B - (K + 1)), cylMax p B v (K + 1) y := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hlam_pos]; rw [hsub_eq] at hstep; linarith [hstep.2]
        calc (μ / kirchhoffLamP p α) ^ (K + 1)
            = (μ / kirchhoffLamP p α) * (μ / kirchhoffLamP p α) ^ K := by rw [pow_succ']
          _ ≤ (μ / kirchhoffLamP p α) *
                (((p : ℝ) ^ K * ∑ z ∈ coprimeModP p (B - K), cylMax p B v K z) /
                  (∑ u ∈ coprimeModP p B, v u)) :=
              mul_le_mul_of_nonneg_left ih.2 (div_nonneg heig.1.le hlam_pos.le)
          _ = (p : ℝ) ^ K * ((μ / kirchhoffLamP p α) * ∑ z ∈ coprimeModP p (B - K), cylMax p B v K z) /
                (∑ u ∈ coprimeModP p B, v u) := by ring
          _ ≤ (p : ℝ) ^ K * ((p : ℝ) * ∑ y ∈ coprimeModP p (B - (K + 1)), cylMax p B v (K + 1) y) /
                (∑ u ∈ coprimeModP p B, v u) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hp_nn) hv_pos.le
          _ = ((p : ℝ) ^ (K + 1) * ∑ y ∈ coprimeModP p (B - (K + 1)), cylMax p B v (K + 1) y) /
                (∑ u ∈ coprimeModP p B, v u) := by rw [pow_succ]; ring

/-! ## 3. Theorems 6–7: Global `min / mean` Root Bound, `DE-0377` Spread Law & `Q1` Criterion -/

/-- **Theorem 6a (`min_div_mean_root_le_fekete`):**
Exact global `(min v / mean v)^{1/(B-1)} ≤ μ / λ_p(α) ≤ feketeKrasikovFloor p α`. -/
theorem min_div_mean_root_le_fekete
    {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    let hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
    let meanV := (∑ u ∈ coprimeModP p B, v u) / ((coprimeModP p B).card : ℝ)
    let minV := (coprimeModP p B).inf' hneB v
    (minV / meanV) ^ (1 / ((B - 1 : ℕ) : ℝ)) ≤ μ / kirchhoffLamP p α ∧
    μ / kirchhoffLamP p α ≤ feketeKrasikovFloor p α := by
  intro hneB meanV minV
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hcardB_pos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by exact_mod_cast hneB.card_pos
  have hv_pos : 0 < ∑ u ∈ coprimeModP p B, v u :=
    Finset.sum_pos (fun u hu => heig.2.1 u hu) hneB
  have hmin_pos : 0 < minV := (Finset.lt_inf'_iff hneB).mpr fun u hu => heig.2.1 u hu
  have hmean_pos : 0 < meanV := div_pos hv_pos hcardB_pos
  have hcard_eq : ((coprimeModP p B).card : ℝ) =
      (p : ℝ) ^ (B - 1) * ((coprimeModP p 1).card : ℝ) := by
    exact_mod_cast (by
      rw [card_coprimeModP_eq_totient hp (by omega), card_coprimeModP_eq_totient hp le_rfl,
          totient_prime_pow_mul hp le_rfl (by omega)])
  have htel := (cylMin_cylMax_l1_telescoping_sandwich hp hp_odd hc hB hα heig (B - 1) le_rfl).1
  have hsum_ge : ((coprimeModP p 1).card : ℝ) * minV ≤
      ∑ y ∈ coprimeModP p (B - (B - 1)), cylMin p B v (B - 1) y := by
    rw [show B - (B - 1) = 1 by omega]
    calc ((coprimeModP p 1).card : ℝ) * minV
        = ∑ _y ∈ coprimeModP p 1, minV := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ coprimeModP p 1, cylMin p B v (B - 1) y :=
          Finset.sum_le_sum fun y hy =>
            global_min_le_cylMin hp (by omega) (B - 1) le_rfl y (by simpa [show B - (B - 1) = 1 by omega] using hy)
  have hpow_le : minV / meanV ≤ (μ / kirchhoffLamP p α) ^ (B - 1) := by
    have hlhs_eq : minV / meanV =
        ((p : ℝ) ^ (B - 1) * (((coprimeModP p 1).card : ℝ) * minV)) /
          (∑ u ∈ coprimeModP p B, v u) := by
      dsimp [meanV]
      rw [div_div_eq_mul_div, hcard_eq]; ring
    rw [hlhs_eq]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_ge (by positivity)) hv_pos.le).trans htel
  have hexp_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
  have hroot : (minV / meanV) ^ (1 / ((B - 1 : ℕ) : ℝ)) ≤ μ / kirchhoffLamP p α := by
    have hr := Real.rpow_le_rpow (div_nonneg hmin_pos.le hmean_pos.le) hpow_le
      (show (0 : ℝ) ≤ 1 / ((B - 1 : ℕ) : ℝ) by positivity)
    rw [← Real.rpow_natCast (μ / kirchhoffLamP p α) (B - 1),
        ← Real.rpow_mul (div_nonneg heig.1.le hlam_pos.le),
        show ((B - 1 : ℕ) : ℝ) * (1 / ((B - 1 : ℕ) : ℝ)) = 1 by field_simp [hexp_pos.ne'],
        Real.rpow_one] at hr
    exact hr
  have hmu_adm : μ ∈ klBellmanAdmissible p c B α :=
    ⟨v, heig.2.1, fun r hr =>
      heig.2.2.1 (r % p ^ B)
        (by simpa [show B + 1 - 1 = B by omega] using
          mod_pred_mem_coprimeModP hp (k := B + 1) (by omega) hr)
        r (mem_liftFiber_iff.mpr ⟨hr, rfl⟩)⟩
  have hmu_le_fek : μ / kirchhoffLamP p α ≤ feketeKrasikovFloor p α := by
    rw [div_le_iff₀ hlam_pos]
    exact (le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc (by omega : 1 ≤ B) hα) hmu_adm).trans
      (klBellmanRadius_le_fekete_mul_lam hp hp_odd hc (by omega : 1 ≤ B) hα)
  exact ⟨hroot, hmu_le_fek⟩

/-- **Theorem 6b (`fekete_lt_one_implies_exponential_spread`):**
Quantifies `DE-0377`: `1 / (feketeKrasikovFloor p α)^(B - 1) ≤ mean(v) / min(v) ≤ max(v) / min(v)`. -/
theorem fekete_lt_one_implies_exponential_spread
    {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    let hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
    let meanV := (∑ u ∈ coprimeModP p B, v u) / ((coprimeModP p B).card : ℝ)
    let minV := (coprimeModP p B).inf' hneB v
    let maxV := (coprimeModP p B).sup' hneB v
    1 / (feketeKrasikovFloor p α) ^ (B - 1) ≤ meanV / minV ∧
    meanV / minV ≤ maxV / minV := by
  intro hneB meanV minV maxV
  have hcardB_pos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by exact_mod_cast hneB.card_pos
  have hv_pos : 0 < ∑ u ∈ coprimeModP p B, v u :=
    Finset.sum_pos (fun u hu => heig.2.1 u hu) hneB
  have hmin_pos : 0 < minV := (Finset.lt_inf'_iff hneB).mpr fun u hu => heig.2.1 u hu
  have hmean_pos : 0 < meanV := div_pos hv_pos hcardB_pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  rcases min_div_mean_root_le_fekete hp hp_odd hc hB hα heig with ⟨hroot, hle_fek⟩
  have htot := hroot.trans hle_fek
  have hfek_pos : 0 < feketeKrasikovFloor p α :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hmin_pos hmean_pos) _) htot
  have hexp_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
  have hpow : minV / meanV ≤ (feketeKrasikovFloor p α) ^ (B - 1) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hmin_pos.le hmean_pos.le) _)
      htot hexp_pos.le
    rw [← Real.rpow_mul (div_nonneg hmin_pos.le hmean_pos.le),
        show (1 / ((B - 1 : ℕ) : ℝ)) * ((B - 1 : ℕ) : ℝ) = 1 by field_simp [hexp_pos.ne'],
        Real.rpow_one, Real.rpow_natCast] at hr
    exact hr
  constructor
  · have hfp : 0 < (feketeKrasikovFloor p α) ^ (B - 1) := pow_pos hfek_pos (B - 1)
    rw [div_le_div_iff₀ hfp hmin_pos]
    have hmul := (div_le_iff₀ hmean_pos).mp hpow
    linarith
  · refine div_le_div_of_nonneg_right ?_ hmin_pos.le
    dsimp [meanV]
    rw [div_le_iff₀ hcardB_pos]
    calc ∑ u ∈ coprimeModP p B, v u
        ≤ ∑ _u ∈ coprimeModP p B, maxV := Finset.sum_le_sum fun u hu => Finset.le_sup' v hu
      _ = maxV * ((coprimeModP p B).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Theorem 7 (`subexponential_mean_div_min_implies_fekete_eq_one`):**
Direct `Q1` criterion bypassing `DE-0377`: sub-exponential growth of `mean(v_n) / min(v_n)`
unconditionally forces `feketeKrasikovFloor p α = 1`. -/
theorem subexponential_mean_div_min_implies_fekete_eq_one
    {p : ℕ} {c : ℤ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (Bseq : ℕ → ℕ) (μseq : ℕ → ℝ) (vseq : ℕ → ℕ → ℝ)
    (hB : ∀ n, 2 ≤ Bseq n)
    (heig : ∀ n, IsExactBellmanEigenpair p c (Bseq n) α (μseq n) (vseq n))
    (htend : Tendsto (fun n =>
      let hne := coprimeModP_nonempty hp (by have := hB n; omega : 1 ≤ Bseq n)
      let meanV := (∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ)
      let minV := (coprimeModP p (Bseq n)).inf' hne (vseq n)
      Real.log (meanV / minV) / ((Bseq n - 1 : ℕ) : ℝ)) atTop (nhds 0)) :
    feketeKrasikovFloor p α = 1 := by
  have hle_one : feketeKrasikovFloor p α ≤ 1 := by
    have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
      have := Int.le_of_dvd (by norm_num) h; have := hp.two_le; omega
    exact ciSup_le fun M =>
      Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
        (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)
  have hexp_tend : Tendsto (fun n =>
      let hne := coprimeModP_nonempty hp (by have := hB n; omega : 1 ≤ Bseq n)
      let meanV := (∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ)
      let minV := (coprimeModP p (Bseq n)).inf' hne (vseq n)
      Real.exp (-(Real.log (meanV / minV) / ((Bseq n - 1 : ℕ) : ℝ)))) atTop (nhds 1) := by
    have hcomp := (Real.continuous_exp.tendsto 0).comp htend.neg
    rw [Real.exp_zero] at hcomp
    exact hcomp
  have hge_one : 1 ≤ feketeKrasikovFloor p α :=
    le_of_tendsto hexp_tend (Eventually.of_forall fun n => by
      dsimp only
      have hne := coprimeModP_nonempty hp (by have := hB n; omega : 1 ≤ Bseq n)
      have hv_pos : 0 < ∑ u ∈ coprimeModP p (Bseq n), vseq n u :=
        Finset.sum_pos (fun u hu => (heig n).2.1 u hu) hne
      have hcard_pos : (0 : ℝ) < ((coprimeModP p (Bseq n)).card : ℝ) := by exact_mod_cast hne.card_pos
      have hmin_pos : 0 < (coprimeModP p (Bseq n)).inf' hne (vseq n) :=
        (Finset.lt_inf'_iff hne).mpr fun u hu => (heig n).2.1 u hu
      have hmean_pos : 0 < (∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ) :=
        div_pos hv_pos hcard_pos
      have hrewrite : Real.exp (-(Real.log
            (((∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ)) /
              (coprimeModP p (Bseq n)).inf' hne (vseq n)) / ((Bseq n - 1 : ℕ) : ℝ))) =
          ((coprimeModP p (Bseq n)).inf' hne (vseq n) /
            ((∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ))) ^
            (1 / ((Bseq n - 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos (div_pos hmin_pos hmean_pos),
            show Real.log ((coprimeModP p (Bseq n)).inf' hne (vseq n) /
                ((∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ))) =
              -Real.log (((∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ)) /
                (coprimeModP p (Bseq n)).inf' hne (vseq n)) by
              rw [← Real.log_inv, inv_div]]
        congr 1; ring
      rw [hrewrite]
      rcases min_div_mean_root_le_fekete hp hp_odd hc (hB n) hα (heig n) with ⟨h1, h2⟩
      exact h1.trans h2)
  exact le_antisymm hle_one hge_one

/-! ## 4. Principal Declaration `#659` -/

/-- **Principal Declaration `#659` (`krasikov_bellman_multiscale_tower_and_spread_exponent_core`):**
Bundles the unconditional all-odd-prime (`p ≥ 3, p ∤ c, B ≥ 2, α > 0`, zero `orderOf` hypothesis)
multi-scale cylinder two-map hierarchy, pointwise Green's function sandwich, nonlinear
super/sub-eigenvector descent, `normalizedSyracuseDensity` eigenvector sandwich, `L¹` span
recurrence, global `min / mean` root lower bound, `DE-0377` exponential spread law, and
sub-exponential spread `Q1` criterion (`collatz_conjecture_closed = false`). -/
theorem krasikov_bellman_multiscale_tower_and_spread_exponent_core :
    (∀ {p B k z : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v → k + 2 ≤ B → z ∈ coprimeModP p (B - k) →
      klCycleSum p c (B - k) α (cylMin p B v (k + 1)) z ≤ μ * cylMin p B v k z ∧
      μ * cylMax p B v k z ≤ klCycleSum p c (B - k) α (cylMax p B v (k + 1)) z) ∧
    (∀ {p B u : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
      (hp : p.Prime), p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → (hB : 2 ≤ B) → 0 < α →
      IsExactBellmanEigenpair p c B α μ v → u ∈ coprimeModP p B →
      let hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
      (coprimeModP p B).inf' hneB v * normalizedSyracuseDensity p c α (B - 1) u ≤
        (μ / kirchhoffLamP p α) ^ (B - 1) * v u ∧
      (μ / kirchhoffLamP p α) ^ (B - 1) * v u ≤
        (coprimeModP p B).sup' hneB v * normalizedSyracuseDensity p c α (B - 1) u) ∧
    (∀ {p B k : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v → k + 2 ≤ B →
      μ * (∑ z ∈ coprimeModP p (B - k), cylSpan p B v k z) ≤
        kirchhoffLamP p α * ((p : ℝ) * ∑ y ∈ coprimeModP p (B - k - 1), cylSpan p B v (k + 1) y)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
      (hp : p.Prime), p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → (hB : 2 ≤ B) → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      let hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
      let meanV := (∑ u ∈ coprimeModP p B, v u) / ((coprimeModP p B).card : ℝ)
      let minV := (coprimeModP p B).inf' hneB v
      (minV / meanV) ^ (1 / ((B - 1 : ℕ) : ℝ)) ≤ μ / kirchhoffLamP p α ∧
      μ / kirchhoffLamP p α ≤ feketeKrasikovFloor p α) ∧
    (∀ {p : ℕ} {c : ℤ} {α : ℝ}
      (hp : p.Prime), p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      ∀ (Bseq : ℕ → ℕ) (μseq : ℕ → ℝ) (vseq : ℕ → ℕ → ℝ) (hB : ∀ n, 2 ≤ Bseq n),
      (∀ n, IsExactBellmanEigenpair p c (Bseq n) α (μseq n) (vseq n)) →
      Tendsto (fun n =>
        let hne := coprimeModP_nonempty hp (by have := hB n; omega : 1 ≤ Bseq n)
        let meanV := (∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ)
        let minV := (coprimeModP p (Bseq n)).inf' hne (vseq n)
        Real.log (meanV / minV) / ((Bseq n - 1 : ℕ) : ℝ)) atTop (nhds 0) →
      feketeKrasikovFloor p α = 1) :=
  ⟨fun hp ho hc hB hα he hk hz =>
      cylMin_cylMax_greens_function_sandwich hp ho hc hB hα he hk hz,
   fun hp ho hc hB hα he hu =>
      normalizedSyracuseDensity_bellman_eigenvector_sandwich hp ho hc hB hα he hu,
   fun hp ho hc hB hα he hk =>
      cylSpan_l1_recurrence hp ho hc hB hα he hk,
   fun hp ho hc hB hα he =>
      min_div_mean_root_le_fekete hp ho hc hB hα he,
   fun hp ho hc hα Bseq μseq vseq hB he ht =>
      subexponential_mean_div_min_implies_fekete_eq_one hp ho hc hα Bseq μseq vseq hB he ht⟩

end

end CollatzAnalytic.KrasikovBellmanMultiScaleTowerAndSpreadExponentCore

-- APAF Bioinformatics | KrasikovBellmanMultiScaleTowerAndSpreadExponentCore.lean | Approved | 2026-12-25
