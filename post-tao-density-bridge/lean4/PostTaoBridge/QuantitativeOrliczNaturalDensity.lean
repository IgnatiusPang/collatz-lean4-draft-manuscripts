/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.Tier3BTwistedTaoClosure

/-!
# Track A Phase A1: Quantitative Orlicz-Tauberian Natural-Density Transfer

Extracts explicit, non-asymptotic dyadic-shell natural-density decay bounds directly from the
`L log L` Orlicz uniform-integrability bridge (`PreExhaustionOrliczShellBridge` and
`OrliczGreenTauberianBridge`) without introducing any new analytic assumptions:

1. **`preExhaustion_shell_remainder_exp_bound`:**
   For every `K ≥ 2000`, the odd-shell remainder outside `preExhaustionGoodSeeds K` obeys
   `((oddDyadicShell (K + 1) \ preExhaustionGoodSeeds K).card : ℝ) / 2^K ≤ K^2 / 2^(K / 2000)`.
2. **`quantitative_orlicz_odd_shell_transfer_bound`:**
   Optimising the truncation cutoff `M = (Real.sqrt δ)⁻¹` in `syrGreenUITail_le_orlicz_div_log`
   yields an explicit `O(1 / log(1 + δ^(-1/2)))` odd-shell transfer bound in terms of Tao's
   logarithmic exceptional density `δ`.
3. **`quantitative_orlicz_full_dyadic_shell_transfer_bound`:**
   Lifts via `2^a`-fibres (`a < v`, `2000 + v ≤ K`) to an explicit full dyadic-shell decay bound
   for any monotone `g : ℕ → ℝ` (and arbitrary `f : ℕ → ℝ` via `monoNatEnvelope f`).
-/

namespace PostTaoBridge.QuantitativeOrliczNaturalDensity

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SubcriticalLpGreenTauberianBridge
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.PreExhaustionOrliczShellBridge
open PostTaoBridge.Tier3BTwistedTaoClosure

noncomputable section

private lemma quantOrl_oddDyadicShell_card_le {k : ℕ} (hk : 2 ≤ k) :
    ((oddDyadicShell k).card : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
  have hc : (oddDyadicShell k).card ≤ 2 ^ (k - 1) := by
    have hsub : oddDyadicShell k ⊆ Finset.Ico (2 ^ (k - 1)) (2 ^ k) := by
      intro n hn
      rw [oddDyadicShell, Finset.mem_filter] at hn
      exact hn.1
    have hcard_ico : (Finset.Ico (2 ^ (k - 1)) (2 ^ k)).card = 2 ^ (k - 1) := by
      rw [Nat.card_Ico]
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      omega
    exact (Finset.card_le_card hsub).trans_eq hcard_ico
  exact_mod_cast hc

/-- **Principal Declaration 1 (`preExhaustion_shell_remainder_exp_bound`):**
Explicit exponential Chernoff remainder bound on `oddDyadicShell (K + 1) \ preExhaustionGoodSeeds K`
for every `K ≥ 2000`. -/
theorem preExhaustion_shell_remainder_exp_bound (K : ℕ) (hK : 2000 ≤ K) :
    ((oddDyadicShell (K + 1) \ preExhaustionGoodSeeds K).card : ℝ) / (2 : ℝ) ^ K ≤
      (K : ℝ) ^ 2 / (2 : ℝ) ^ (K / 2000) := by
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
    have hc : (S.card : ℝ) ≤ (2 : ℝ) ^ K := quantOrl_oddDyadicShell_card_le (k := K + 1) (by omega)
    simpa [S] using hc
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
      simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Nat.card_Icc]
      omega
    exact_mod_cast hc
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

/-- **Principal Declaration 2 (`quantitative_orlicz_odd_shell_transfer_bound`):**
Explicit `O(1 / log(1 + δ^(-1/2)))` Orlicz-Tauberian transfer on `oddDyadicShell (K + 1)`
whenever `logDensityAt (collatzExceptionalSet g) (2^(K + 1) - 1) ≤ δ`. -/
theorem quantitative_orlicz_odd_shell_transfer_bound
    (hdec_all : AllLevelTwistedFourierDecay) :
    ∃ C_Green : ℝ, 0 ≤ C_Green ∧
      ∀ (g : ℕ → ℝ), Monotone g → ∀ (K : ℕ), 2000 ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          logDensityAt (collatzExceptionalSet g) (2 ^ (K + 1) - 1) ≤ δ →
          (((oddDyadicShell (K + 1)).filter (· ∈ collatzExceptionalSet g)).card : ℝ) / (2 : ℝ) ^ K ≤
            (K : ℝ) ^ 2 / (2 : ℝ) ^ (K / 2000) +
              C_Green / Real.log (1 + (Real.sqrt δ)⁻¹) + Real.sqrt δ := by
  obtain ⟨C_Green, hC_nn, hOrl⟩ := uniform_slice_orlicz_implies_green_orlicz_bounded hdec_all
  refine ⟨C_Green, hC_nn, fun g hg K hK δ hδ hlog_le => ?_⟩
  obtain ⟨hW_ne, hA_sub, hA_noninc⟩ := preExhaustion_goodSeeds_invariants K (by omega)
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  let M : ℝ := (Real.sqrt δ)⁻¹
  have hM_pos : 0 < M := inv_pos.mpr hsqrt_pos
  have htaub := (green_uniform_integrability_upgrades_log_density_to_nat_density_one g hg).1
    K (preExhaustionGoodSeeds K) (preExhaustionWindow K) M (by omega) hW_ne hA_sub hA_noninc hM_pos
  have hM_log : M * logDensityAt (collatzExceptionalSet g) (2 ^ (K + 1) - 1) ≤ Real.sqrt δ := by
    have hmul : M * logDensityAt (collatzExceptionalSet g) (2 ^ (K + 1) - 1) ≤ M * δ :=
      mul_le_mul_of_nonneg_left hlog_le hM_pos.le
    have hid : M * δ = Real.sqrt δ := by
      have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
      dsimp [M]
      calc (Real.sqrt δ)⁻¹ * δ
          = (Real.sqrt δ)⁻¹ * (Real.sqrt δ * Real.sqrt δ) := by
            conv_lhs => rhs; rw [← hsq]
        _ = ((Real.sqrt δ)⁻¹ * Real.sqrt δ) * Real.sqrt δ := by ring
        _ = Real.sqrt δ := by rw [inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
    exact hmul.trans_eq hid
  have hlog1M_pos : 0 < Real.log (1 + M) := Real.log_pos (by linarith)
  have hui_le : syrGreenUITail K (2 ^ (K + 1) - 1)
      (preExhaustionGoodSeeds K) (preExhaustionWindow K) M ≤
      C_Green / Real.log (1 + M) := by
    have ht1 := orlicz_ulogu_tail_and_arbitrary_threshold_tauberian_bridge.1
      K (2 ^ (K + 1) - 1) (preExhaustionGoodSeeds K) (preExhaustionWindow K) M hM_pos
    exact ht1.trans (div_le_div_of_nonneg_right (hOrl K hK) hlog1M_pos.le)
  have hrem_le := preExhaustion_shell_remainder_exp_bound K hK
  linarith

private lemma quantOrl_sum_ico_two_pow (w K : ℕ) (hw : w ≤ K) :
    ∑ a ∈ Finset.Ico w (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - w) := by
  have hgeom : ∀ N : ℕ, ∑ b ∈ Finset.range (N + 1), 2 ^ b + 1 = 2 ^ (N + 1) := by
    intro N
    induction N with
    | zero => decide
    | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
  have hnat : ∑ a ∈ Finset.Ico w (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ (K - w) := by
    have hsum_eq : ∑ a ∈ Finset.Ico w (K + 1), 2 ^ (K - a) = ∑ b ∈ Finset.range (K - w + 1), 2 ^ b :=
      Finset.sum_nbij' (fun a => K - a) (fun b => K - b)
        (fun a ha => by rw [Finset.mem_Ico] at ha; exact Finset.mem_range.mpr (by omega))
        (fun b hb => by rw [Finset.mem_range] at hb; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun a ha => by rw [Finset.mem_Ico] at ha; omega)
        (fun b hb => by rw [Finset.mem_range] at hb; omega)
        (fun _ _ => rfl)
    rw [hsum_eq]
    have hg1 := hgeom (K - w)
    rw [pow_succ'] at hg1
    omega
  exact_mod_cast hnat

/-- **Principal Declaration 3 (`quantitative_orlicz_full_dyadic_shell_transfer_bound`):**
Explicit `2^a`-fibre lift giving full dyadic-shell exceptional density control for both monotone
envelopes `g` and arbitrary `f : ℕ → ℝ` (via `monoNatEnvelope f`). -/
theorem quantitative_orlicz_full_dyadic_shell_transfer_bound
    (hdec_all : AllLevelTwistedFourierDecay) :
    ∃ C_Green : ℝ, 0 ≤ C_Green ∧
      (∀ (g : ℕ → ℝ), Monotone g → ∀ (K v : ℕ), 1 ≤ v → 2000 + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v, logDensityAt (collatzExceptionalSet g) (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (collatzExceptionalSet g) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              C_Green / Real.log (1 + (Real.sqrt δ)⁻¹) + Real.sqrt δ) + 2 / (2 : ℝ) ^ v) ∧
      (∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → 2000 + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v, logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (collatzExceptionalSet f) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              C_Green / Real.log (1 + (Real.sqrt δ)⁻¹) + Real.sqrt δ) + 2 / (2 : ℝ) ^ v) := by
  obtain ⟨C_Green, hC_nn, hodd⟩ := quantitative_orlicz_odd_shell_transfer_bound hdec_all
  have hmono_bd : ∀ (g : ℕ → ℝ), Monotone g → ∀ (K v : ℕ), 1 ≤ v → 2000 + v ≤ K →
      ∀ (δ : ℝ), 0 < δ →
        (∀ a < v, logDensityAt (collatzExceptionalSet g) (2 ^ (K - a + 1) - 1) ≤ δ) →
        dyadicShellDensity (collatzExceptionalSet g) K ≤
          2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
            C_Green / Real.log (1 + (Real.sqrt δ)⁻¹) + Real.sqrt δ) + 2 / (2 : ℝ) ^ v := by
    intro g hg K v hv1 hKv δ hδ hlog_all
    let E := collatzExceptionalSet g
    let B : ℝ := (K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
      C_Green / Real.log (1 + (Real.sqrt δ)⁻¹) + Real.sqrt δ
    let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E K).filter (fun n => v2 n = a)
    have hpart : dyadicShell E K = (Finset.range (K + 1)).biUnion fiber := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
      constructor
      · intro hn
        have hm := hn
        rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hm
        have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hm.1.1
        have hv_lt : v2 n < K + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          (lt_of_le_of_lt (Nat.le_of_dvd hn_pos (two_pow_v2_dvd hn_pos)) hm.1.2)
        exact ⟨v2 n, hv_lt, hn, rfl⟩
      · rintro ⟨_, _, hn, _⟩; exact hn
    have hfib_inj : ∀ a : ℕ, Set.InjOn (fun n => n / 2 ^ a) (fiber a : Set ℕ) := by
      intro a n₁ hn₁ n₂ hn₂ heq
      dsimp only [fiber] at hn₁ hn₂
      rw [Finset.mem_coe, Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
      have hn1_pos : 0 < n₁ := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn₁.1.1.1
      have hn2_pos : 0 < n₂ := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn₂.1.1.1
      have hd₁ : 2 ^ a ∣ n₁ := by rw [← hn₁.2]; exact two_pow_v2_dvd hn1_pos
      have hd₂ : 2 ^ a ∣ n₂ := by rw [← hn₂.2]; exact two_pow_v2_dvd hn2_pos
      change n₁ / 2 ^ a = n₂ / 2 ^ a at heq
      calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd₁).symm
        _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hd₂
    have hfib_good : ∀ a < v, ((fiber a).card : ℝ) ≤ B * (2 : ℝ) ^ (K - a) := by
      intro a ha
      have hKa_2000 : 2000 ≤ K - a := by omega
      have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ (oddDyadicShell (K - a + 1)).filter (· ∈ E) := by
        intro n hn
        rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
        rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_gt⟩, hvn⟩
        have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_lo
        have hdvd : 2 ^ a ∣ n := by rw [← hvn]; exact two_pow_v2_dvd hn_pos
        have hu_odd : (n / 2 ^ a) % 2 = 1 := by rw [← hvn]; exact div_two_pow_v2_odd hn_pos
        have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd
        have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
        have hu_lo : 2 ^ (K - a) ≤ n / 2 ^ a :=
          Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity)
        have hu_hi : n / 2 ^ a < 2 ^ (K - a + 1) :=
          (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ a)).mp (by rw [hn_eq, ← h2Ka1]; exact hn_hi)
        have hu_pos : 1 ≤ n / 2 ^ a := le_trans (Nat.one_le_pow _ _ (by decide)) hu_lo
        have hu_E : n / 2 ^ a ∈ E := by
          refine ⟨hu_pos, ?_⟩
          have hfu : g (n / 2 ^ a) ≤ g n := hg (Nat.div_le_self n (2 ^ a))
          have hmin_le : collatzOrbitMin n ≤ collatzOrbitMin (n / 2 ^ a) := by
            have h := collatzOrbitMin_pow2_mul_le a (n / 2 ^ a)
            rwa [hn_eq] at h
          have hmin_R : (collatzOrbitMin n : ℝ) ≤ (collatzOrbitMin (n / 2 ^ a) : ℝ) := by
            exact_mod_cast hmin_le
          linarith [hn_gt.2]
        rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
        exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hu_E⟩
      have hcard_le : ((fiber a).card : ℝ) ≤ (((oddDyadicShell (K - a + 1)).filter (· ∈ E)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (hfib_inj a)
      have hodd_Ka := hodd g hg (K - a) hKa_2000 δ hδ (hlog_all a ha)
      have hKa_sq : ((K - a : ℕ) : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le K a) 2
      have hKa_pow : (2 : ℝ) ^ ((K - v) / 2000) ≤ (2 : ℝ) ^ ((K - a) / 2000) :=
        pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right (by omega))
      have hrem_mono : ((K - a : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ ((K - a) / 2000) ≤
          (K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) :=
        div_le_div₀ (by positivity) hKa_sq (by positivity) hKa_pow
      have hfrac_le : (((oddDyadicShell (K - a + 1)).filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ (K - a) ≤ B :=
        hodd_Ka.trans (by dsimp [B]; linarith)
      have h2Ka_pos : (0 : ℝ) < (2 : ℝ) ^ (K - a) := by positivity
      exact (div_le_iff₀ h2Ka_pos).mp ((div_le_div_of_nonneg_right hcard_le h2Ka_pos.le).trans hfrac_le)
    have hfib_tail : ∀ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
      intro a ha
      rw [Finset.mem_Ico] at ha
      have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) := by
        intro n hn
        rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
        rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, _⟩, hvn⟩
        have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_lo
        have hdvd : 2 ^ a ∣ n := by rw [← hvn]; exact two_pow_v2_dvd hn_pos
        have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd
        have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
        exact Finset.mem_Ico.mpr
          ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
            (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ a)).mp (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩
      have hcard_le : (fiber a).card ≤ (Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1))).card :=
        Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (hfib_inj a)
      have hico : (Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1))).card = 2 ^ (K - a) := by
        rw [Nat.card_Ico, pow_succ']; omega
      exact_mod_cast hcard_le.trans_eq hico
    have hB_nn : 0 ≤ B := by
      have hlog_pos : 0 < Real.log (1 + (Real.sqrt δ)⁻¹) := Real.log_pos (by linarith [inv_pos.mpr (Real.sqrt_pos.mpr hδ)])
      dsimp [B]; positivity
    have hsplit : Finset.range (K + 1) = Finset.range v ∪ Finset.Ico v (K + 1) := by
      ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range v) (Finset.Ico v (K + 1)) := by
      rw [Finset.disjoint_left]
      intro a h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hsum_all : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
      rw [show Finset.range (K + 1) = Finset.Ico 0 (K + 1) by ext a; simp]
      simpa using quantOrl_sum_ico_two_pow 0 K (Nat.zero_le K)
    have hsum_tail : ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
      have hR := quantOrl_sum_ico_two_pow v K (by omega)
      have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v := by
        conv_lhs => rw [show K = (K - v) + v by omega, pow_add]
      rw [hpow]
      calc ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - v) := hR
        _ = 2 * ((2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v) / (2 : ℝ) ^ v := by
            field_simp [show (2 : ℝ) ^ v ≠ 0 by positivity]
    have hcard_tot : ((dyadicShell E K).card : ℝ) ≤
        2 * B * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
      have hR : ((dyadicShell E K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by
        exact_mod_cast (by rw [hpart]; exact Finset.card_biUnion_le : (dyadicShell E K).card ≤ _)
      rw [hsplit, Finset.sum_union hdisj] at hR
      have h1 : ∑ a ∈ Finset.range v, ((fiber a).card : ℝ) ≤ 2 * B * (2 : ℝ) ^ K := by
        calc ∑ a ∈ Finset.range v, ((fiber a).card : ℝ)
            ≤ ∑ a ∈ Finset.range v, B * (2 : ℝ) ^ (K - a) :=
              Finset.sum_le_sum fun a ha => hfib_good a (Finset.mem_range.mp ha)
          _ = B * ∑ a ∈ Finset.range v, (2 : ℝ) ^ (K - a) := (Finset.mul_sum _ _ _).symm
          _ ≤ B * ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg
                  (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega))
                  (fun _ _ _ => by positivity)) hB_nn
          _ ≤ B * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hsum_all hB_nn
          _ = 2 * B * (2 : ℝ) ^ K := by ring
      have h2 : ∑ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v :=
        (Finset.sum_le_sum hfib_tail).trans hsum_tail
      linarith
    have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    unfold dyadicShellDensity
    calc ((dyadicShell E K).card : ℝ) / (2 : ℝ) ^ K
        ≤ (2 * B * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v) / (2 : ℝ) ^ K :=
          div_le_div_of_nonneg_right hcard_tot h2K_pos.le
      _ = 2 * B + 2 / (2 : ℝ) ^ v := by field_simp [h2K_pos.ne']
  refine ⟨C_Green, hC_nn, hmono_bd, fun f K v hv1 hKv δ hδ hlog_all => ?_⟩
  obtain ⟨hmono_env, hsub_env, _⟩ := monoNatEnvelope_monotone_and_exceptional_subset f
  have hsub_shell : dyadicShellDensity (collatzExceptionalSet f) K ≤
      dyadicShellDensity (collatzExceptionalSet (monoNatEnvelope f)) K := by
    unfold dyadicShellDensity dyadicShell
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hsub_env hx.2⟩
  exact hsub_shell.trans (hmono_bd (monoNatEnvelope f) hmono_env K v hv1 hKv δ hδ hlog_all)

end

end PostTaoBridge.QuantitativeOrliczNaturalDensity

/- APAF Bioinformatics | QuantitativeOrliczNaturalDensity.lean | Approved | 2026-12-08 -/
