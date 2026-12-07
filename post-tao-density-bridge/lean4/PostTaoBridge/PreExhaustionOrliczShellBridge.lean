/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.PreExhaustionCosetDriftWeight
import PostTaoBridge.OrliczGreenTauberianBridge

/-!
# Campaign 16 Phase 3 (Part 2): Pre-Exhaustion `L log L` Orlicz Shell Bridge

Combines `shell_preimage_card_le_jointLaw`, `drift_weight_sum_uniform_bound`, derivative-free
`u * log(1 + u)` sub-convexity, and the `mod 3^s` dyadic harmonic bound to upgrade
`modular_slice_orlicz_uniform_bound` (`AllLevelTwistedFourierDecay`) to uniform pre-exhaustion
Green `L log L` Orlicz boundedness on `oddDyadicShell (K + 1)`:

1. **`preExhaustion_goodSeeds_invariants` & `preExhaustion_shell_remainder_tendsto_zero`:**
   Verifies non-emptiness of `preExhaustionWindow K`, odd-shell inclusion, `s`-step contraction
   `T_Syr^s(x) ≤ x`, and Chernoff remainder decay `|(oddDyadicShell (K + 1)) \ A_K| / 2^K → 0`.
2. **`orliczPsi_subconvex_weighted_sum_le`:**
   Derivative-free sub-convex Jensen + `Ω`-scaling inequality for `Ψ(u) = u * log(1 + u)`.
3. **`uniform_slice_orlicz_implies_green_orlicz_bounded`:**
   Proves `∀ K ≥ 2000, syrGreenOrliczMoment K (2^(K + 1) - 1) (A_K) (W_K) ≤ 12 * (log 30000 + C_Orlicz)`.
-/

namespace PostTaoBridge.PreExhaustionOrliczShellBridge

open scoped BigOperators Classical
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SubcriticalLpGreenTauberianBridge
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.UnifiedSyracuseFrontierBridge

noncomputable section

/-- Good odd seeds in `oddDyadicShell (K + 1)` whose halving tuple stays inside `goodDriftSlice`
    with `m = 5` across every step `s ∈ preExhaustionWindow K` (`∅` for `K < 2000`). -/
def preExhaustionGoodSeeds (K : ℕ) : Finset ℕ :=
  if K < 2000 then ∅
  else (oddDyadicShell (K + 1)).filter fun x =>
    ∀ s ∈ preExhaustionWindow K,
      ∃ a ∈ Finset.Icc (2 * s - (s / 5 + 1)) (2 * s + (s / 5 + 1)),
        syrHalvingTuple s x ∈ goodDriftSlice s a (s / 5 + 1)

/-- De la Vallee-Poussin `L log L` Young function `Ψ(u) = u * log(1 + u)`. -/
def orliczPsi (u : ℝ) : ℝ :=
  u * Real.log (1 + u)

/-- Normalised modular slice Radon-Nikodym density `(3^s * p_s(a, w)) / q_s(a)`. -/
def modularSliceDensity (s a : ℕ) (w : ZMod (3 ^ s)) : ℝ :=
  let F := canonicalDriftSlice s
  let p := syrTupleJointLaw s (3 * s + 1)
  if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a

/-! ## 1. Good-Seed Structural Invariants & Chernoff Remainder Decay -/

private lemma preOrlicz_mem_canonical_of_goodSeeds {K x s : ℕ} (hK : 2000 ≤ K)
    (hx : x ∈ preExhaustionGoodSeeds K) (hs : s ∈ preExhaustionWindow K) :
    x ∈ oddDyadicShell (K + 1) ∧ (syrHalvingTuple s x).sum ∈ canonicalDriftSlice s := by
  have hK_not : ¬ K < 2000 := by omega
  simp only [preExhaustionGoodSeeds, hK_not, ↓reduceIte, Finset.mem_filter] at hx
  have hs_mem := hs
  simp only [preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
  obtain ⟨a, ha_icc, hgood⟩ := hx.2 s hs
  rw [Finset.mem_Icc] at ha_icc
  have hsum_eq : (syrHalvingTuple s x).sum = a := (Finset.mem_filter.mp hgood).2.1
  refine ⟨hx.1, ?_⟩
  rw [hsum_eq, canonicalDriftSlice, Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, by omega, by omega⟩

/-- Structural invariants required by `orlicz_ulogu_tail_and_arbitrary_threshold_tauberian_bridge`
    for `preExhaustionGoodSeeds` and `preExhaustionWindow`. -/
theorem preExhaustion_goodSeeds_invariants (K : ℕ) (_hK1 : 1 ≤ K) :
    (preExhaustionWindow K).Nonempty ∧
      preExhaustionGoodSeeds K ⊆ oddDyadicShell (K + 1) ∧
      ∀ x ∈ preExhaustionGoodSeeds K, ∀ s ∈ preExhaustionWindow K,
        Nat.iterate syrOddStep s x ≤ x := by
  by_cases hlt : K < 2000
  · simp [preExhaustionWindow, preExhaustionGoodSeeds, hlt]
  · have hK : 2000 ≤ K := by omega
    have hW_ne : (preExhaustionWindow K).Nonempty := by
      simp only [preExhaustionWindow, hlt, ↓reduceIte]
      exact ⟨K / 10, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hsub : preExhaustionGoodSeeds K ⊆ oddDyadicShell (K + 1) := by
      simp only [preExhaustionGoodSeeds, hlt, ↓reduceIte]
      exact Finset.filter_subset _ _
    refine ⟨hW_ne, hsub, fun x hx s hs => ?_⟩
    obtain ⟨hx_sh, ha_can⟩ := preOrlicz_mem_canonical_of_goodSeeds hK hx hs
    exact (preExhaustion_hit_bin_and_contraction hK hx_sh hs ha_can).2.2.1

private lemma preOrlicz_cube_lt_two_pow_add_ten (n : ℕ) :
    n ^ 3 < 2 ^ (n + 10) := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn4 : n < 4
    · interval_cases n <;> decide
    · have hle : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
        have hn_ge : 4 ≤ n := by omega
        have hsq : 4 * n ^ 2 ≤ n ^ 3 := by
          calc 4 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn_ge
            _ = n ^ 3 := by ring
        calc (n + 1) ^ 3 = n ^ 3 + (3 * n ^ 2 + 3 * n + 1) := by ring
          _ ≤ n ^ 3 + 4 * n ^ 2 := by
              have : 3 * n + 1 ≤ n ^ 2 := by nlinarith
              omega
          _ ≤ n ^ 3 + n ^ 3 := Nat.add_le_add_left hsq _
          _ = 2 * n ^ 3 := by omega
      calc (n + 1) ^ 3 ≤ 2 * n ^ 3 := hle
        _ < 2 * 2 ^ (n + 10) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (n + 1 + 10) := by rw [← pow_succ', show n + 10 + 1 = n + 1 + 10 by omega]

/-- Exponential-to-zero decay of the odd-shell remainder outside `preExhaustionGoodSeeds K`. -/
theorem preExhaustion_shell_remainder_tendsto_zero :
    Filter.Tendsto
      (fun K : ℕ => ((oddDyadicShell (K + 1) \ preExhaustionGoodSeeds K).card : ℝ) / (2 : ℝ) ^ K)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C_num : ℝ := (2 : ℝ) ^ 10 * 4000 ^ 3
  set K_cut : ℕ := max 4000 (Nat.ceil (C_num / ε) + 1)
  refine ⟨K_cut, fun K hK => ?_⟩
  have hK4000 : 4000 ≤ K := le_trans (le_max_left _ _) hK
  have hK_eps : Nat.ceil (C_num / ε) + 1 ≤ K := le_trans (le_max_right _ _) hK
  have hK_not : ¬ K < 2000 := by omega
  let S := oddDyadicShell (K + 1)
  let W := preExhaustionWindow K
  let badAt : ℕ → Finset ℕ := fun s => S.filter fun x =>
    ¬ ∃ a ∈ Finset.Icc (2 * s - (s / 5 + 1)) (2 * s + (s / 5 + 1)),
      syrHalvingTuple s x ∈ goodDriftSlice s a (s / 5 + 1)
  have hsdiff_sub : S \ preExhaustionGoodSeeds K ⊆ W.biUnion badAt := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    simp only [preExhaustionGoodSeeds, hK_not, ↓reduceIte, Finset.mem_filter] at hx
    by_contra hnone
    apply hx.2
    refine ⟨hx.1, fun s hs => ?_⟩
    by_contra hbad
    exact hnone (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hx.1, hbad⟩⟩)
  have hS_card_le : (S.card : ℝ) ≤ (2 : ℝ) ^ K := by
    have hc : S.card = 2 ^ (K - 1) := oddDyadicShell_card_local (k := K + 1) (by omega)
    have hle : 2 ^ (K - 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast (hc.trans_le hle)
  have hbad_term : ∀ s ∈ W, ((badAt s).card : ℝ) ≤
      (2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000)) := by
    intro s hs
    have hs_mem := hs
    simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
    have hch := oddDyadicShell_syrHalvingTuple_symmetric_chernoff_tail K s 5 (by omega) (by decide)
      (by omega)
    have hpow_ge : (2 : ℝ) ^ (K / 2000) ≤ (2 : ℝ) ^ ((s / 5 + 1) / (8 * 5)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hs2_le : ((s + 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show s + 2 ≤ K by omega)
    calc ((badAt s).card : ℝ)
        ≤ (S.card : ℝ) * (((s + 2 : ℕ) : ℝ) / (2 : ℝ) ^ ((s / 5 + 1) / (8 * 5))) := by
          simpa [S, badAt] using hch
      _ ≤ (2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000)) :=
          mul_le_mul hS_card_le
            (div_le_div₀ (by positivity) hs2_le (by positivity) hpow_ge)
            (by positivity) (by positivity)
  have hW_card_le : (W.card : ℝ) ≤ (K : ℝ) := by
    have hc : W.card ≤ K := by
      simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Nat.card_Icc]; omega
    exact_mod_cast hc
  have hrem_le : ((S \ preExhaustionGoodSeeds K).card : ℝ) / (2 : ℝ) ^ K ≤
      ((K : ℝ) ^ 2) / (2 : ℝ) ^ (K / 2000) := by
    have h1 : ((S \ preExhaustionGoodSeeds K).card : ℝ) ≤ ∑ s ∈ W, ((badAt s).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsdiff_sub).trans Finset.card_biUnion_le
    have h2 : ∑ s ∈ W, ((badAt s).card : ℝ) ≤
        (W.card : ℝ) * ((2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000))) := by
      calc ∑ s ∈ W, ((badAt s).card : ℝ)
          ≤ ∑ _s ∈ W, (2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000)) :=
            Finset.sum_le_sum hbad_term
        _ = (W.card : ℝ) * ((2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
    calc ((S \ preExhaustionGoodSeeds K).card : ℝ)
        ≤ (W.card : ℝ) * ((2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000))) := h1.trans h2
      _ ≤ (K : ℝ) * ((2 : ℝ) ^ K * ((K : ℝ) / (2 : ℝ) ^ (K / 2000))) :=
          mul_le_mul_of_nonneg_right hW_card_le (by positivity)
      _ = (((K : ℝ) ^ 2) / (2 : ℝ) ^ (K / 2000)) * (2 : ℝ) ^ K := by ring
  set n : ℕ := K / 2000
  have hn_pos : 2 ≤ n := by dsimp [n]; omega
  have hK_le_4000n : (K : ℝ) ≤ 4000 * (n : ℝ) := by
    exact_mod_cast (show K ≤ 4000 * n by dsimp [n]; omega)
  have hcube_r : (n : ℝ) ^ 3 < (2 : ℝ) ^ 10 * (2 : ℝ) ^ n := by
    have hc := preOrlicz_cube_lt_two_pow_add_ten n
    rw [Nat.add_comm n 10, pow_add] at hc
    exact_mod_cast hc
  have hbound_inv : ((K : ℝ) ^ 2) / (2 : ℝ) ^ n ≤ C_num / (K : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hK_pos]
    calc (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      _ ≤ (4000 * (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hK_le_4000n 3
      _ = (4000 : ℝ) ^ 3 * (n : ℝ) ^ 3 := by ring
      _ ≤ (4000 : ℝ) ^ 3 * ((2 : ℝ) ^ 10 * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hcube_r.le (by positivity)
      _ = C_num * (2 : ℝ) ^ n := by dsimp [C_num]; ring
  have hC_lt_eps : C_num / (K : ℝ) < ε := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    rw [div_lt_iff₀ hK_pos]
    have hceil : C_num / ε < (K : ℝ) := by
      have h1 : C_num / ε ≤ (Nat.ceil (C_num / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C_num / ε) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hK_eps
      linarith
    have hm := (div_lt_iff₀ hε).mp hceil
    linarith
  have hnn : 0 ≤ ((S \ preExhaustionGoodSeeds K).card : ℝ) / (2 : ℝ) ^ K := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact (hrem_le.trans hbound_inv).trans_lt hC_lt_eps

/-! ## 2. Derivative-Free `orliczPsi` Monotonicity, Sub-Convexity, & `Ω`-Scaling -/

private lemma preOrlicz_psi_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    orliczPsi u ≤ orliczPsi v := by
  unfold orliczPsi
  have hlog_u : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + u) ≤ Real.log (1 + v) := Real.log_le_log (by linarith) (by linarith)
  exact mul_le_mul huv hlog_le hlog_u (le_trans hu huv)

private lemma preOrlicz_psi_tangent_lower {w x : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) :
    orliczPsi w + (Real.log (1 + w) + w / (1 + w)) * (x - w) ≤ orliczPsi x := by
  unfold orliczPsi
  have hw1 : 0 < 1 + w := by linarith
  have hx1 : 0 < 1 + x := by linarith
  have hlog_div : Real.log ((1 + w) / (1 + x)) ≤ (1 + w) / (1 + x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hw1 hx1)
  rw [Real.log_div hw1.ne' hx1.ne'] at hlog_div
  have hlog_ge : Real.log (1 + w) - ((1 + w) / (1 + x) - 1) ≤ Real.log (1 + x) := by linarith
  have hmul_x : x * (Real.log (1 + w) - ((1 + w) / (1 + x) - 1)) ≤ x * Real.log (1 + x) :=
    mul_le_mul_of_nonneg_left hlog_ge hx
  have hdiff_nn : 0 ≤ x * (Real.log (1 + w) - ((1 + w) / (1 + x) - 1)) -
      (w * Real.log (1 + w) + (Real.log (1 + w) + w / (1 + w)) * (x - w)) := by
    have heq : x * (Real.log (1 + w) - ((1 + w) / (1 + x) - 1)) -
        (w * Real.log (1 + w) + (Real.log (1 + w) + w / (1 + w)) * (x - w)) =
        (x - w) ^ 2 / ((1 + x) * (1 + w)) := by
      field_simp [hw1.ne', hx1.ne']; ring
    rw [heq]; positivity
  linarith

/-- **Sub-Convexity & `Ω`-Scaling for `orliczPsi` (`orliczPsi_subconvex_weighted_sum_le`):**
    For `1 ≤ Ω`, `0 ≤ ω_i`, `∑ ω_i ≤ Ω`, and `0 ≤ f_i`,
    `Ψ(∑ ω_i f_i) ≤ ∑ ω_i * (log Ω * f_i + Ψ(f_i))`. -/
theorem orliczPsi_subconvex_weighted_sum_le {ι : Type*} (I : Finset ι)
    (ω f : ι → ℝ) (Ω : ℝ) (hΩ : 1 ≤ Ω)
    (hω_nn : ∀ i ∈ I, 0 ≤ ω i) (hω_sum : ∑ i ∈ I, ω i ≤ Ω)
    (hf_nn : ∀ i ∈ I, 0 ≤ f i) :
    orliczPsi (∑ i ∈ I, ω i * f i) ≤
      ∑ i ∈ I, ω i * (Real.log Ω * f i + orliczPsi (f i)) := by
  have hΩ_pos : 0 < Ω := by linarith
  set w : ℝ := ∑ i ∈ I, ω i * f i
  have hw_nn : 0 ≤ w := Finset.sum_nonneg fun i hi => mul_nonneg (hω_nn i hi) (hf_nn i hi)
  set α : ι → ℝ := fun i => ω i / Ω
  set α₀ : ℝ := (Ω - ∑ i ∈ I, ω i) / Ω
  have hα_nn : ∀ i ∈ I, 0 ≤ α i := fun i hi => div_nonneg (hω_nn i hi) hΩ_pos.le
  have hα₀_nn : 0 ≤ α₀ := div_nonneg (by linarith) hΩ_pos.le
  have hα_sum : (∑ i ∈ I, α i) + α₀ = 1 := by
    dsimp [α, α₀]; rw [← Finset.sum_div]; field_simp [hΩ_pos.ne']; ring
  have hw_eq : (∑ i ∈ I, α i * (Ω * f i)) = w := by
    dsimp [α, w]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp [hΩ_pos.ne']
  set m_slope : ℝ := Real.log (1 + w) + w / (1 + w)
  have hpt_i : ∀ i ∈ I,
      α i * (orliczPsi w + m_slope * (Ω * f i - w)) ≤ α i * orliczPsi (Ω * f i) := fun i hi =>
    mul_le_mul_of_nonneg_left
      (preOrlicz_psi_tangent_lower hw_nn (mul_nonneg hΩ_pos.le (hf_nn i hi))) (hα_nn i hi)
  have hpt_0 : α₀ * (orliczPsi w + m_slope * (0 - w)) ≤ 0 := by
    have ht0 := preOrlicz_psi_tangent_lower hw_nn le_rfl
    have hpsi0 : orliczPsi 0 = 0 := by simp [orliczPsi]
    rw [hpsi0] at ht0
    exact (mul_le_mul_of_nonneg_left ht0 hα₀_nn).trans_eq (mul_zero _)
  have hlhs_id : (∑ i ∈ I, α i * (orliczPsi w + m_slope * (Ω * f i - w))) +
      α₀ * (orliczPsi w + m_slope * (0 - w)) = orliczPsi w := by
    have hlin : ∑ i ∈ I, α i * (orliczPsi w + m_slope * (Ω * f i - w)) =
        (∑ i ∈ I, α i) * orliczPsi w + m_slope * ((∑ i ∈ I, α i * (Ω * f i)) - (∑ i ∈ I, α i) * w) := by
      trans ∑ i ∈ I, (α i * orliczPsi w + m_slope * (α i * (Ω * f i) - α i * w))
      · refine Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hlin, hw_eq]
    calc (∑ i ∈ I, α i) * orliczPsi w + m_slope * (w - (∑ i ∈ I, α i) * w) +
          α₀ * (orliczPsi w + m_slope * (0 - w))
        = ((∑ i ∈ I, α i) + α₀) * orliczPsi w +
            m_slope * (w - ((∑ i ∈ I, α i) + α₀) * w) := by ring
      _ = orliczPsi w := by rw [hα_sum]; ring
  have hjensen : orliczPsi w ≤ ∑ i ∈ I, α i * orliczPsi (Ω * f i) := by
    calc orliczPsi w = (∑ i ∈ I, α i * (orliczPsi w + m_slope * (Ω * f i - w))) +
          α₀ * (orliczPsi w + m_slope * (0 - w)) := hlhs_id.symm
      _ ≤ (∑ i ∈ I, α i * orliczPsi (Ω * f i)) + 0 := add_le_add (Finset.sum_le_sum hpt_i) hpt_0
      _ = ∑ i ∈ I, α i * orliczPsi (Ω * f i) := add_zero _
  refine hjensen.trans (Finset.sum_le_sum fun i hi => ?_)
  dsimp [α]; unfold orliczPsi
  have h1 : α i * ((Ω * f i) * Real.log (1 + Ω * f i)) =
      ω i * f i * Real.log (1 + Ω * f i) := by dsimp [α]; field_simp [hΩ_pos.ne']
  rw [show ω i / Ω * (Ω * f i * Real.log (1 + Ω * f i)) = ω i * f i * Real.log (1 + Ω * f i) by
    field_simp [hΩ_pos.ne']]
  have hlog_bd : Real.log (1 + Ω * f i) ≤ Real.log Ω + Real.log (1 + f i) := by
    rw [← Real.log_mul hΩ_pos.ne' (by linarith [hf_nn i hi])]
    exact Real.log_le_log (by nlinarith [hf_nn i hi]) (by nlinarith [hf_nn i hi, hΩ])
  calc ω i * f i * Real.log (1 + Ω * f i)
      ≤ ω i * f i * (Real.log Ω + Real.log (1 + f i)) :=
        mul_le_mul_of_nonneg_left hlog_bd (mul_nonneg (hω_nn i hi) (hf_nn i hi))
    _ = ω i * (Real.log Ω * f i + f i * Real.log (1 + f i)) := by ring

/-! ## 3. Mod-`3^s` Dyadic Harmonic Bound & Uniform Green Orlicz Closure -/

private lemma preOrlicz_mod_three_pow_harmonic_le (K s a N : ℕ) (w : ZMod (3 ^ s)) :
    (∑ y ∈ (Finset.Icc 1 N).filter (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w),
      (1 / (y : ℝ))) ≤ 3 / (3 : ℝ) ^ s := by
  let Y_set := (Finset.Icc 1 N).filter (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w)
  let Q_set := Finset.Ico (2 ^ (K - a)) (4 * 2 ^ (K - a))
  have h3_pos : 0 < 3 ^ s := by positivity
  have hmaps : Set.MapsTo (fun y => y / 3 ^ s) (Y_set : Set ℕ) (Q_set : Set ℕ) := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2.1 with ⟨hlo, hhi⟩
    refine Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le h3_pos).mpr (by linarith),
      (Nat.div_lt_iff_lt_mul h3_pos).mpr (by linarith)⟩
  have hinj : Set.InjOn (fun y => y / 3 ^ s) (Y_set : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ hdiv
    have hw₁ := (Finset.mem_filter.mp hy₁).2.2
    have hw₂ := (Finset.mem_filter.mp hy₂).2.2
    have hmod : y₁ % 3 ^ s = y₂ % 3 ^ s :=
      (ZMod.natCast_eq_natCast_iff' y₁ y₂ (3 ^ s)).mp (hw₁.trans hw₂.symm)
    have hd₁ := Nat.div_add_mod y₁ (3 ^ s)
    have hd₂ := Nat.div_add_mod y₂ (3 ^ s)
    dsimp at hdiv
    rw [hdiv, hmod] at hd₁
    exact hd₁.symm.trans hd₂
  have hcard : (Y_set.card : ℝ) ≤ 3 * (2 : ℝ) ^ (K - a) := by
    have hc1 : Y_set.card ≤ Q_set.card := Finset.card_le_card_of_injOn _ hmaps hinj
    have hc2 : Q_set.card = 3 * 2 ^ (K - a) := by
      dsimp [Q_set]; rw [Nat.card_Ico]; omega
    exact_mod_cast (hc1.trans_eq hc2)
  have hpt : ∀ y ∈ Y_set, (1 / (y : ℝ)) ≤ 1 / ((3 : ℝ) ^ s * (2 : ℝ) ^ (K - a)) := by
    intro y hy
    have hlo : ((3 ^ s * 2 ^ (K - a) : ℕ) : ℝ) ≤ (y : ℝ) :=
      by exact_mod_cast (Finset.mem_filter.mp hy).2.1.1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlo
    exact one_div_le_one_div_of_le (by positivity) hlo
  calc ∑ y ∈ Y_set, (1 / (y : ℝ))
      ≤ ∑ _y ∈ Y_set, (1 / ((3 : ℝ) ^ s * (2 : ℝ) ^ (K - a))) := Finset.sum_le_sum hpt
    _ = (Y_set.card : ℝ) * (1 / ((3 : ℝ) ^ s * (2 : ℝ) ^ (K - a))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (2 : ℝ) ^ (K - a)) * (1 / ((3 : ℝ) ^ s * (2 : ℝ) ^ (K - a))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 3 / (3 : ℝ) ^ s := by
        field_simp [show (3 : ℝ) ^ s ≠ 0 by positivity,
          show (2 : ℝ) ^ (K - a) ≠ 0 by positivity]

private lemma preOrlicz_syrGreenRN_le_drift_sum {K y : ℕ} (hK : 2000 ≤ K) (hy1 : 1 ≤ y) :
    let N := 2 ^ (K + 1) - 1
    let A := preExhaustionGoodSeeds K
    let W := preExhaustionWindow K
    syrGreenRN K N A W y ≤
      ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
        driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s)) := by
  intro N A W
  obtain ⟨hW_ne, _, _⟩ := preExhaustion_goodSeeds_invariants K (by omega)
  have hW_card_ne : W.card ≠ 0 := Finset.card_ne_zero.mpr hW_ne
  have hy_ne : y ≠ 0 := by omega
  have hnot : ¬ (y = 0 ∨ W.card = 0) := by push Not; exact ⟨hy_ne, hW_card_ne⟩
  unfold syrGreenRN
  simp only [hnot, ↓reduceIte]
  have hLN_nn : 0 ≤ logNorm N := by unfold logNorm; exact Finset.sum_nonneg fun _ _ => by positivity
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW_card_ne)
  have hK_not : ¬ K < 2000 := by omega
  have hrow : ∀ s ∈ W,
      (logNorm N * (y : ℝ) * ((A.filter (fun x => Nat.iterate syrOddStep s x = y)).card : ℝ)) /
        ((W.card : ℝ) * (2 : ℝ) ^ K) ≤
      ∑ a ∈ canonicalDriftSlice s,
        driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s)) := by
    intro s hs
    have hs_mem := hs
    simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
    have hs1 : 1 ≤ s := by omega
    let F := canonicalDriftSlice s
    let p := syrTupleJointLaw s (3 * s + 1)
    have hsub_bi : A.filter (fun x => Nat.iterate syrOddStep s x = y) ⊆
        F.biUnion (fun a => A.filter (fun x =>
          (syrHalvingTuple s x).sum = a ∧ Nat.iterate syrOddStep s x = y)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, hy_eq⟩
      obtain ⟨_, haF⟩ := preOrlicz_mem_canonical_of_goodSeeds hK hxA hs
      exact Finset.mem_biUnion.mpr ⟨_, haF, Finset.mem_filter.mpr ⟨hxA, rfl, hy_eq⟩⟩
    have hcard_split : ((A.filter (fun x => Nat.iterate syrOddStep s x = y)).card : ℝ) ≤
        ∑ a ∈ F, ((A.filter (fun x =>
          (syrHalvingTuple s x).sum = a ∧ Nat.iterate syrOddStep s x = y)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
    calc (logNorm N * (y : ℝ) * ((A.filter (fun x => Nat.iterate syrOddStep s x = y)).card : ℝ)) /
          ((W.card : ℝ) * (2 : ℝ) ^ K)
        ≤ (logNorm N * (y : ℝ) * ∑ a ∈ F, ((A.filter (fun x =>
            (syrHalvingTuple s x).sum = a ∧ Nat.iterate syrOddStep s x = y)).card : ℝ)) /
            ((W.card : ℝ) * (2 : ℝ) ^ K) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard_split (by positivity)) (by positivity)
      _ = ∑ a ∈ F, (logNorm N * (y : ℝ) * ((A.filter (fun x =>
            (syrHalvingTuple s x).sum = a ∧ Nat.iterate syrOddStep s x = y)).card : ℝ)) /
            ((W.card : ℝ) * (2 : ℝ) ^ K) := by
          rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ ∑ a ∈ F, driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s)) := by
          refine Finset.sum_le_sum fun a haF => ?_
          by_cases hbin : inHarmonicBin K s a y
          · have ha_flt := Finset.mem_filter.mp haF
            have haM : a ≤ 3 * s + 1 := (Finset.mem_range.mp ha_flt.1).le
            have haK : a ≤ K := by omega
            have hsub_sh : A.filter (fun x =>
                (syrHalvingTuple s x).sum = a ∧ Nat.iterate syrOddStep s x = y) ⊆
                (oddDyadicShell (K + 1)).filter (fun x =>
                  (syrHalvingTuple s x).sum = a ∧ Nat.iterate syrOddStep s x = y) := by
              intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxA, hrest⟩
              exact Finset.mem_filter.mpr
                ⟨(preOrlicz_mem_canonical_of_goodSeeds hK hxA hs).1, hrest⟩
            have hpre : ((A.filter (fun x =>
                (syrHalvingTuple s x).sum = a ∧ Nat.iterate syrOddStep s x = y)).card : ℝ) ≤
                (2 : ℝ) ^ a * p a (y : ZMod (3 ^ s)) :=
              le_trans (by exact_mod_cast Finset.card_le_card hsub_sh)
                (shell_preimage_card_le_jointLaw K s (3 * s + 1) a y hs1 haM)
            have hp_id : p a (y : ZMod (3 ^ s)) =
                (syrSliceQ s F p a / (3 : ℝ) ^ s) * modularSliceDensity s a (y : ZMod (3 ^ s)) := by
              unfold modularSliceDensity
              change p a (y : ZMod (3 ^ s)) =
                (syrSliceQ s F p a / (3 : ℝ) ^ s) *
                  (if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a (y : ZMod (3 ^ s)) / syrSliceQ s F p a)
              by_cases hq0 : syrSliceQ s F p a = 0
              · simp only [hq0, ↓reduceIte, mul_zero]
                have := neZero_three_pow s
                have hsum0 : ∑ w : ZMod (3 ^ s), p a w = 0 := hq0
                exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
                  Finset.sum_nonneg fun _ _ => by positivity).mp hsum0 _ (Finset.mem_univ _)
              · simp only [hq0, ↓reduceIte]
                field_simp [hq0, show (3 : ℝ) ^ s ≠ 0 by positivity]
            have hy_lt : (y : ℝ) ≤ 4 * (3 : ℝ) ^ s * (2 : ℝ) ^ (K - a) := by
              have hlt := hbin.2
              exact_mod_cast hlt.le
            have h2K : (2 : ℝ) ^ (K - a) * (2 : ℝ) ^ a = (2 : ℝ) ^ K := by
              rw [← pow_add, Nat.sub_add_cancel haK]
            unfold driftWeight
            simp only [hbin, ↓reduceIte]
            calc (logNorm N * (y : ℝ) * ((A.filter (fun x =>
                    (syrHalvingTuple s x).sum = a ∧ Nat.iterate syrOddStep s x = y)).card : ℝ)) /
                    ((W.card : ℝ) * (2 : ℝ) ^ K)
                ≤ (logNorm N * (4 * (3 : ℝ) ^ s * (2 : ℝ) ^ (K - a)) *
                    ((2 : ℝ) ^ a * p a (y : ZMod (3 ^ s)))) /
                    ((W.card : ℝ) * (2 : ℝ) ^ K) := by
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hy_lt hLN_nn) hpre
                    (by positivity) (by positivity)
              _ = ((4 * logNorm N / (W.card : ℝ)) * syrSliceQ s F p a) *
                    modularSliceDensity s a (y : ZMod (3 ^ s)) := by
                  rw [hp_id]
                  have h3ne : (3 : ℝ) ^ s ≠ 0 := by positivity
                  have h2ne : (2 : ℝ) ^ K ≠ 0 := by positivity
                  calc (logNorm N * (4 * (3 : ℝ) ^ s * (2 : ℝ) ^ (K - a)) *
                        ((2 : ℝ) ^ a * ((syrSliceQ s F p a / (3 : ℝ) ^ s) *
                          modularSliceDensity s a (y : ZMod (3 ^ s))))) /
                        ((W.card : ℝ) * (2 : ℝ) ^ K)
                      = (4 * logNorm N * syrSliceQ s F p a *
                          modularSliceDensity s a (y : ZMod (3 ^ s)) *
                          ((3 : ℝ) ^ s / (3 : ℝ) ^ s) *
                          (((2 : ℝ) ^ (K - a) * (2 : ℝ) ^ a) / (2 : ℝ) ^ K)) / (W.card : ℝ) := by ring
                    _ = ((4 * logNorm N / (W.card : ℝ)) * syrSliceQ s F p a) *
                          modularSliceDensity s a (y : ZMod (3 ^ s)) := by
                        rw [div_self h3ne, h2K, div_self h2ne]; ring
          · have hempty : A.filter (fun x =>
                (syrHalvingTuple s x).sum = a ∧ Nat.iterate syrOddStep s x = y) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxA, hsum, hy_eq⟩
              obtain ⟨hx_sh, ha_can⟩ := preOrlicz_mem_canonical_of_goodSeeds hK hxA hs
              have hhit := (preExhaustion_hit_bin_and_contraction hK hx_sh hs ha_can).2.2.2
              rw [hsum, hy_eq] at hhit
              exact hbin hhit
            rw [hempty, Finset.card_empty]
            unfold driftWeight
            simp [hbin]
  unfold syrGreenCount
  rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_le_sum hrow

/-- **Uniform Pre-Exhaustion Green `L log L` Orlicz Bound (`uniform_slice_orlicz_implies_green_orlicz_bounded`):**
    Under `AllLevelTwistedFourierDecay`, `syrGreenOrliczMoment K (2^(K + 1) - 1) (A_K) (W_K)` is
    uniformly bounded over all `K ≥ 2000` by `12 * (Real.log 30000 + C_Orlicz)`. -/
theorem uniform_slice_orlicz_implies_green_orlicz_bounded
    (hdec_all : AllLevelTwistedFourierDecay) :
    ∃ C_Green : ℝ, 0 ≤ C_Green ∧ ∀ K : ℕ, 2000 ≤ K →
      syrGreenOrliczMoment K (2 ^ (K + 1) - 1) (preExhaustionGoodSeeds K) (preExhaustionWindow K) ≤
        C_Green := by
  obtain ⟨C_Orlicz, hC_pos, hC_orl⟩ := modular_slice_orlicz_uniform_bound hdec_all
  let C_Green : ℝ := 12 * (Real.log 30000 + C_Orlicz)
  have hlog30k_nn : 0 ≤ Real.log 30000 := Real.log_nonneg (by norm_num)
  refine ⟨C_Green, by positivity, fun K hK => ?_⟩
  set N := 2 ^ (K + 1) - 1
  set A := preExhaustionGoodSeeds K
  set W := preExhaustionWindow K
  have hN1 : 1 ≤ N := by
    have : 2 ≤ 2 ^ (K + 1) := le_trans (by decide : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by omega))
    dsimp [N]; omega
  have hLN_pos : 0 < logNorm N := by
    unfold logNorm
    have h1 : 1 ∈ Finset.Ico 1 (N + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hle : (1 : ℝ) ≤ ∑ n ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (n : ℝ) := by
      simpa using Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
        (fun _ _ => by positivity) h1
    linarith
  obtain ⟨hW_ne, _, _⟩ := preExhaustion_goodSeeds_invariants K (by omega)
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW_ne)
  have hpt_y : ∀ y ∈ Finset.Icc 1 N,
      orliczPsi (syrGreenRN K N A W y) ≤
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y *
            (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
              orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s)))) := by
    intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    have hg_nn : 0 ≤ syrGreenRN K N A W y := by
      unfold syrGreenRN; split_ifs <;> positivity
    have hg_le := preOrlicz_syrGreenRN_le_drift_sum hK hy1
    let idxSet := W.sigma canonicalDriftSlice
    have hω_nn : ∀ p_sa ∈ idxSet, 0 ≤ driftWeight K p_sa.1 p_sa.2 y := by
      intro p_sa _
      unfold driftWeight
      split_ifs
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      · exact le_rfl
    have hω_sum : ∑ p_sa ∈ idxSet, driftWeight K p_sa.1 p_sa.2 y ≤ 30000 := by
      rw [Finset.sum_sigma]
      exact drift_weight_sum_uniform_bound K y hK
    have hf_nn : ∀ p_sa ∈ idxSet, 0 ≤ modularSliceDensity p_sa.1 p_sa.2 (y : ZMod (3 ^ p_sa.1)) := by
      intro p_sa _
      unfold modularSliceDensity; dsimp
      split_ifs with hq0
      · exact le_rfl
      · have hq_nn : 0 ≤ syrSliceQ p_sa.1 (canonicalDriftSlice p_sa.1)
            (syrTupleJointLaw p_sa.1 (3 * p_sa.1 + 1)) p_sa.2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        have hp_nn : 0 ≤ syrTupleJointLaw p_sa.1 (3 * p_sa.1 + 1) p_sa.2 (y : ZMod (3 ^ p_sa.1)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact div_nonneg (mul_nonneg (by positivity) hp_nn) hq_nn
    have hpsi1 : orliczPsi (syrGreenRN K N A W y) ≤
        orliczPsi (∑ p_sa ∈ idxSet,
          driftWeight K p_sa.1 p_sa.2 y * modularSliceDensity p_sa.1 p_sa.2 (y : ZMod (3 ^ p_sa.1))) := by
      rw [Finset.sum_sigma]; exact preOrlicz_psi_mono hg_nn hg_le
    exact hpsi1.trans ((orliczPsi_subconvex_weighted_sum_le idxSet
      (fun p_sa => driftWeight K p_sa.1 p_sa.2 y)
      (fun p_sa => modularSliceDensity p_sa.1 p_sa.2 (y : ZMod (3 ^ p_sa.1)))
      30000 (by norm_num) hω_nn hω_sum hf_nn).trans_eq (Finset.sum_sigma _ _ _))
  unfold syrGreenOrliczMoment
  change (∑ y ∈ Finset.Icc 1 N, orliczPsi (syrGreenRN K N A W y) / ((y : ℝ) * logNorm N)) ≤ C_Green
  have hswap1 :
      ∑ y ∈ Finset.Icc 1 N, orliczPsi (syrGreenRN K N A W y) / ((y : ℝ) * logNorm N) ≤
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          ∑ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y *
              (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
              ((y : ℝ) * logNorm N) := by
    calc ∑ y ∈ Finset.Icc 1 N, orliczPsi (syrGreenRN K N A W y) / ((y : ℝ) * logNorm N)
        ≤ ∑ y ∈ Finset.Icc 1 N,
            (∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              driftWeight K s a y *
                (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                  orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
              ((y : ℝ) * logNorm N) :=
          Finset.sum_le_sum fun y hy =>
            div_le_div_of_nonneg_right (hpt_y y hy)
              (mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hy).1) hLN_pos).le
      _ = ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
            ∑ y ∈ Finset.Icc 1 N,
              (driftWeight K s a y *
                (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                  orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
                ((y : ℝ) * logNorm N) := by
          simp_rw [Finset.sum_div]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
  refine hswap1.trans ?_
  have hK_not : ¬ K < 2000 := by omega
  have hs_bound : ∀ s ∈ W,
      (∑ a ∈ canonicalDriftSlice s,
        ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y *
            (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
              orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
            ((y : ℝ) * logNorm N)) ≤
      (12 / (W.card : ℝ)) * (Real.log 30000 + C_Orlicz) := by
    intro s hs
    have hs_mem := hs
    simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
    have hs1 : 1 ≤ s := by omega
    have := neZero_three_pow s
    let F := canonicalDriftSlice s
    let p := syrTupleJointLaw s (3 * s + 1)
    have ha_bound : ∀ a ∈ F,
        (∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y *
            (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
              orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
            ((y : ℝ) * logNorm N)) ≤
        (12 / (W.card : ℝ)) * syrSliceQ s F p a *
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            (Real.log 30000 * modularSliceDensity s a w +
              orliczPsi (modularSliceDensity s a w))) := by
      intro a _
      let g_val : ZMod (3 ^ s) → ℝ := fun w =>
        Real.log 30000 * modularSliceDensity s a w + orliczPsi (modularSliceDensity s a w)
      have hg_val_nn : ∀ w : ZMod (3 ^ s), 0 ≤ g_val w := by
        intro w; dsimp [g_val]
        have hf_w : 0 ≤ modularSliceDensity s a w := by
          unfold modularSliceDensity; dsimp
          split_ifs
          · exact le_rfl
          · exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        have hpsi_w : 0 ≤ orliczPsi (modularSliceDensity s a w) := by
          simpa [orliczPsi] using preOrlicz_psi_mono le_rfl hf_w
        exact add_nonneg (mul_nonneg hlog30k_nn hf_w) hpsi_w
      have hfilt_eq :
          ∑ y ∈ Finset.Icc 1 N, (driftWeight K s a y * g_val (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) =
            (4 / (W.card : ℝ)) * syrSliceQ s F p a *
              ∑ y ∈ (Finset.Icc 1 N).filter (inHarmonicBin K s a),
                g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ)) := by
        have hterm : ∀ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y * g_val (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) =
              if inHarmonicBin K s a y then
                (4 / (W.card : ℝ)) * syrSliceQ s F p a * (g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ)))
              else 0 := by
          intro y _
          unfold driftWeight
          split_ifs with hbin
          · rw [show 2 ^ (K + 1) - 1 = N from rfl, show preExhaustionWindow K = W from rfl]
            dsimp only [F, p]
            field_simp [hLN_pos.ne', hW_pos.ne']
          · simp
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
      rw [hfilt_eq]
      have hpart_w : (Finset.Icc 1 N).filter (inHarmonicBin K s a) =
          Finset.univ.biUnion fun w : ZMod (3 ^ s) =>
            (Finset.Icc 1 N).filter (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨_, h.1, h.2, rfl⟩, fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩
      have hdisj_w : ((Finset.univ : Finset (ZMod (3 ^ s))) : Set (ZMod (3 ^ s))).PairwiseDisjoint
          (fun w => (Finset.Icc 1 N).filter (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w)) := by
        intro u _ v _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro y hu hv; exact hne ((Finset.mem_filter.mp hu).2.2.symm.trans (Finset.mem_filter.mp hv).2.2)
      have hw_sum : ∑ y ∈ (Finset.Icc 1 N).filter (inHarmonicBin K s a),
            g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ)) ≤
          (3 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_val w := by
        rw [hpart_w, Finset.sum_biUnion hdisj_w, Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        have hconst : ∑ y ∈ (Finset.Icc 1 N).filter
              (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w),
              g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ)) =
            g_val w * ∑ y ∈ (Finset.Icc 1 N).filter
              (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w), (1 / (y : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [(Finset.mem_filter.mp hy).2.2]
        rw [hconst, mul_comm (3 / (3 : ℝ) ^ s) (g_val w)]
        exact mul_le_mul_of_nonneg_left (preOrlicz_mod_three_pow_harmonic_le K s a N w) (hg_val_nn w)
      have hq_nn : 0 ≤ syrSliceQ s F p a :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      calc (4 / (W.card : ℝ)) * syrSliceQ s F p a *
            ∑ y ∈ (Finset.Icc 1 N).filter (inHarmonicBin K s a),
              g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ))
          ≤ (4 / (W.card : ℝ)) * syrSliceQ s F p a *
              ((3 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_val w) :=
            mul_le_mul_of_nonneg_left hw_sum (by positivity)
        _ = (12 / (W.card : ℝ)) * syrSliceQ s F p a *
              ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_val w) := by ring
    calc ∑ a ∈ F, ∑ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y *
              (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
              ((y : ℝ) * logNorm N)
        ≤ ∑ a ∈ F, (12 / (W.card : ℝ)) * syrSliceQ s F p a *
            ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
              (Real.log 30000 * modularSliceDensity s a w +
                orliczPsi (modularSliceDensity s a w))) := Finset.sum_le_sum ha_bound
      _ = (12 / (W.card : ℝ)) *
            (Real.log 30000 * (∑ a ∈ F, syrSliceQ s F p a *
                ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), modularSliceDensity s a w)) +
              (∑ a ∈ F, syrSliceQ s F p a *
                ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), orliczPsi (modularSliceDensity s a w)))) := by
          trans (12 / (W.card : ℝ)) * ∑ a ∈ F,
            (Real.log 30000 * (syrSliceQ s F p a *
                ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), modularSliceDensity s a w)) +
              syrSliceQ s F p a *
                ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), orliczPsi (modularSliceDensity s a w)))
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (12 / (W.card : ℝ)) * (Real.log 30000 * 1 + C_Orlicz) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · refine mul_le_mul_of_nonneg_left ?_ hlog30k_nn
            have hmass_term : ∀ a ∈ F,
                syrSliceQ s F p a * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), modularSliceDensity s a w) ≤
                  syrSliceQ s F p a := by
              intro a _
              by_cases hq0 : syrSliceQ s F p a = 0
              · simp [hq0]
              · have h1 : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), modularSliceDensity s a w = 1 := by
                  have hw_eq : ∀ w : ZMod (3 ^ s), modularSliceDensity s a w =
                      (3 : ℝ) ^ s * p a w / syrSliceQ s F p a := by
                    intro w; unfold modularSliceDensity
                    change (if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a) = _
                    simp only [hq0, ↓reduceIte]
                  rw [Finset.sum_congr rfl fun w _ => hw_eq w, ← Finset.sum_div, ← Finset.mul_sum]
                  change (1 / (3 : ℝ) ^ s) * ((3 : ℝ) ^ s * syrSliceQ s F p a / syrSliceQ s F p a) = 1
                  field_simp [hq0, show (3 : ℝ) ^ s ≠ 0 by positivity]
                rw [h1, mul_one]
            exact (Finset.sum_le_sum hmass_term).trans
              (forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom.1 s (3 * s + 1) F).1
          · exact hC_orl s hs1
      _ = (12 / (W.card : ℝ)) * (Real.log 30000 + C_Orlicz) := by ring
  calc ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          ∑ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y *
              (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
              ((y : ℝ) * logNorm N)
      ≤ ∑ _s ∈ W, (12 / (W.card : ℝ)) * (Real.log 30000 + C_Orlicz) :=
        Finset.sum_le_sum hs_bound
    _ = (W.card : ℝ) * ((12 / (W.card : ℝ)) * (Real.log 30000 + C_Orlicz)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C_Green := by dsimp [C_Green]; field_simp [hW_pos.ne']

end
end PostTaoBridge.PreExhaustionOrliczShellBridge

/- APAF Bioinformatics | PreExhaustionOrliczShellBridge.lean | Approved | 2026-12-07 -/
