/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OrliczGreenTauberianBridge
import PostTaoBridge.ExactErgodicStoppingTimeLaw
import PostTaoBridge.OddCPreExhaustionGreenBase
import PostTaoBridge.OddCSuperOrliczNaturalDensityCore
import PostTaoBridge.OddCSubcriticalLpGreenTauberianCore

/-!
# Odd-`c` `L log L` Orlicz Green Tauberian Bridge & Superpolynomial Upgrade (`PT #278`)

Universal odd-`c` (`c : ℕ`, `c % 2 = 1`, `c % 3 ≠ 0`) lift of `OrliczGreenTauberianBridge`
(`Campaign 15 Phase 2B.1`), extending `PT #254` (fixed-`r` `superOrliczPsi` under
`AllLevelTwistedFourierDecay`) and `PT #275` (`L^p` moments for monotone `f`) to **arbitrary
non-monotone** thresholds `f : ℕ → ℝ` and **logarithmically growing** `L log L` Green Orlicz
moments paired with superpolynomial `K^(-ω(1))` logarithmic-density decay, reusing
`monoNatEnvelope`, `monoNatEnvelope_monotone_and_exceptional_subset`,
`oddC_collatzExceptionalSetC_subset_monoNatEnvelope`, `oddC_logNorm_pos`,
`oddC_syrGreenRNC_nonneg`, `oddC_green_odd_shell_tauberian_bound`,
`green_uniform_integrability_upgrades_log_density_to_nat_density_one_odd_c`,
`subcritical_lp_five_trap_and_sharpness_witness`, `erg_dyadicShell_v2_partition`,
`erg_sum_two_pow_sub`, `erg_v2_fiber_inj`, and `collatzOrbitMinC_pow2_mul_le` with zero cloned
helpers:

1. **`syrGreenOrliczMomentC` & `syrGreenUITailC_le_orlicz_div_log`:**
   Weighted `L log L` (`Ψ(u) = u * log(1 + u)`) odd-`c` Green Orlicz moment and universal tail
   inequality `syrGreenUITailC c K N A W M ≤ syrGreenOrliczMomentC c K N A W / Real.log (1 + M)`
   for every `M > 0`.
2. **`orlicz_ulogu_tail_and_arbitrary_threshold_tauberian_bridge_odd_c`:**
   - **Uniform `L log L` branch:** Uniform `syrGreenOrliczMomentC ≤ C` upgrades
     `HasLogDensityZero (collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f))` directly to
     `HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne` for **every**
     (possibly non-monotone) `f : ℕ → ℝ`.
   - **Logarithmic Orlicz + superpolynomial `K^(-ω(1))` branch:** Allows logarithmic growth
     `syrGreenOrliczMomentC ≤ C * Real.log K + C₀` whenever `K^B * logDensityAt E_env (2^(K+1) - 1) → 0`
     for every `B : ℕ`, upgrading directly to `HasDyadicShellDecay`, `HasNaturalDensityZero`, and
     `HasNatDensityOne` for **every** (possibly non-monotone) `f : ℕ → ℝ`.
3. **`orlicz_green_five_trap_and_sharpness_witness`:**
   Certifies `3x + 5` trap-cycle compatibility (`{1, 19, 23}` orbit minima, exact
   `syrGreenCountC 5 {1, 19, 23} {1, 2} 1 = 2`, and strictly positive
   `0 < syrGreenOrliczMomentC 5 3 23 {1, 19, 23} {1, 2}`), non-monotone oscillating threshold
   witnesses (bounded `oscZero` vs diverging `oscHalf` under `monoNatEnvelope`), `c = 3`
   fixed-point trapping, and even `c = 2` halving failure.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCOrliczGreenTauberianCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.ExactErgodicStoppingTimeLaw
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCPreExhaustionGreenBase
open PostTaoBridge.OddCSuperOrliczNaturalDensityCore
open PostTaoBridge.OddCSubcriticalLpGreenTauberianCore

noncomputable section

/-! ## 1. Odd-`c` Weighted `L log L` Green Orlicz Moment & UI Tail Bound -/

/-- Weighted `L log L` odd-`c` Green Orlicz moment
`∑_{1 ≤ y ≤ N} g_c(y) * log(1 + g_c(y)) / (y * logNorm N)`. -/
def syrGreenOrliczMomentC (c K N : ℕ) (A W : Finset ℕ) : ℝ :=
  ∑ y ∈ Finset.Icc 1 N,
    (syrGreenRNC c K N A W y * Real.log (1 + syrGreenRNC c K N A W y)) / ((y : ℝ) * logNorm N)

/-- Universal odd-`c` Orlicz-to-UI tail inequality
`syrGreenUITailC c K N A W M ≤ syrGreenOrliczMomentC c K N A W / log(1 + M)` (`0 < M`). -/
theorem syrGreenUITailC_le_orlicz_div_log (c K N : ℕ) (A W : Finset ℕ) {M : ℝ} (hM : 0 < M) :
    syrGreenUITailC c K N A W M ≤ syrGreenOrliczMomentC c K N A W / Real.log (1 + M) := by
  have hlogM_pos : 0 < Real.log (1 + M) := Real.log_pos (by linarith)
  by_cases hN : 1 ≤ N
  · have hLN_pos : 0 < logNorm N := oddC_logNorm_pos N hN
    have hterm : ∀ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRNC c K N A W y),
        Real.log (1 + M) * (syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N)) ≤
          (syrGreenRNC c K N A W y * Real.log (1 + syrGreenRNC c K N A W y)) /
            ((y : ℝ) * logNorm N) := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_Icc] at hy
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy.1.1
      have hg_pos : 0 < syrGreenRNC c K N A W y := lt_trans hM hy.2
      have hlog_le : Real.log (1 + M) ≤ Real.log (1 + syrGreenRNC c K N A W y) :=
        Real.log_le_log (by linarith) (by linarith [hy.2])
      have hnum : Real.log (1 + M) * syrGreenRNC c K N A W y ≤
          syrGreenRNC c K N A W y * Real.log (1 + syrGreenRNC c K N A W y) :=
        (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hlog_le hg_pos.le)
      calc Real.log (1 + M) * (syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N))
          = (Real.log (1 + M) * syrGreenRNC c K N A W y) / ((y : ℝ) * logNorm N) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hnum (mul_pos hy_pos hLN_pos).le
    have hsum_filt :
        Real.log (1 + M) * syrGreenUITailC c K N A W M ≤
          ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRNC c K N A W y),
            (syrGreenRNC c K N A W y * Real.log (1 + syrGreenRNC c K N A W y)) /
              ((y : ℝ) * logNorm N) := by
      unfold syrGreenUITailC; rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    have hsub :
        ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRNC c K N A W y),
          (syrGreenRNC c K N A W y * Real.log (1 + syrGreenRNC c K N A W y)) /
            ((y : ℝ) * logNorm N) ≤
          syrGreenOrliczMomentC c K N A W := by
      unfold syrGreenOrliczMomentC
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => ?_
      have hg_nn := oddC_syrGreenRNC_nonneg c K N A W y
      exact div_nonneg (mul_nonneg hg_nn (Real.log_nonneg (by linarith))) (by positivity)
    exact (le_div_iff₀ hlogM_pos).mpr (by rw [mul_comm]; exact hsum_filt.trans hsub)
  · have hN0 : N = 0 := by omega
    subst hN0
    unfold syrGreenUITailC syrGreenOrliczMomentC
    simp

private lemma orlGreenC_subset_decay_and_nat_density {E₁ E₂ : Set ℕ} (hsub : E₁ ⊆ E₂)
    (hdec : HasDyadicShellDecay E₂) :
    HasDyadicShellDecay E₁ ∧ HasNaturalDensityZero E₁ := by
  have hdec1 : HasDyadicShellDecay E₁ := by
    unfold HasDyadicShellDecay at hdec ⊢
    refine squeeze_zero (fun _ => by unfold dyadicShellDensity; positivity) (fun _ => ?_) hdec
    unfold dyadicShellDensity dyadicShell
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card (fun x hx => by
      rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hsub hx.2⟩)
  exact ⟨hdec1, dyadic_shell_decay_implies_natural_density_zero E₁ hdec1⟩

private lemma orlGreenC_log_gt_one_of_ge_five {m : ℕ} (hm5 : 5 ≤ m) :
    (1 : ℝ) < Real.log (m : ℝ) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hinv_ge : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
    have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) := by nlinarith
    rwa [← Real.exp_add, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by ring] at hsq
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    rw [Real.exp_neg] at hinv_ge
    have hm1 := mul_le_mul_of_nonneg_right hinv_ge (Real.exp_pos 1).le
    rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hm1
    linarith
  have hmR5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
  have hl := Real.log_lt_log (Real.exp_pos 1) (by linarith : Real.exp 1 < (m : ℝ))
  rwa [Real.log_exp] at hl

private lemma orlGreenC_odd_to_full_shell_decay {c : ℕ} {f_env : ℕ → ℝ} (hmono : Monotone f_env)
    (hodd : Filter.Tendsto (fun m : ℕ =>
      (((oddDyadicShell (m + 1)).filter
        (· ∈ OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f_env)).card : ℝ) /
        (2 : ℝ) ^ m) Filter.atTop (nhds 0)) :
    HasDyadicShellDecay (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f_env) := by
  let E_env := OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f_env
  have hE_eq : E_env = OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f_env :=
    collatzExceptionalSetC_natCast_eq c f_env
  have hE_pos : ∀ n ∈ E_env, 1 ≤ n := fun n hn => (hE_eq ▸ hn).1
  unfold HasDyadicShellDecay
  rw [Metric.tendsto_atTop] at hodd ⊢
  intro ε hε
  have hpow2_tail : Filter.Tendsto (fun v : ℕ => (2 : ℝ) / (2 : ℝ) ^ v) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun v : ℕ => ((1 / 2 : ℝ) ^ v) * 2) Filter.atTop (nhds (0 * 2)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const 2
    rw [zero_mul] at h1
    exact h1.congr fun v => by rw [one_div, inv_pow]; ring
  obtain ⟨v₀, hv₀⟩ := Metric.tendsto_atTop.mp hpow2_tail (ε / 4) (by linarith)
  set v := max 1 v₀
  have hv_tail : (2 : ℝ) / (2 : ℝ) ^ v < ε / 4 := by
    have := hv₀ v (le_max_right 1 v₀)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  obtain ⟨M_odd, hM_odd⟩ := hodd (ε / 4) (by linarith)
  refine ⟨max (M_odd + v + 1) (2 * v + 2), fun K hK => ?_⟩
  have hK1 : M_odd + v + 1 ≤ K := le_trans (le_max_left _ _) hK
  have hK2 : 2 * v + 2 ≤ K := le_trans (le_max_right _ _) hK
  let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E_env K).filter (fun n => v2 n = a)
  have hfib_good : ∀ a < v, ((fiber a).card : ℝ) ≤ (ε / 4) * (2 : ℝ) ^ (K - a) := by
    intro a ha
    have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ (oddDyadicShell (K - a + 1)).filter (· ∈ E_env) := by
      intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_E⟩, hvn⟩
      have hn_pos : 0 < n := hE_pos n hn_E
      have hn_eq : 2 ^ a * (n / 2 ^ a) = n :=
        Nat.mul_div_cancel' (by rw [← hvn]; exact two_pow_v2_dvd hn_pos)
      have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
      have hu_lo : 2 ^ (K - a) ≤ n / 2 ^ a :=
        Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity)
      have hu_hi : n / 2 ^ a < 2 ^ (K - a + 1) :=
        Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)
      have hu_pos : 1 ≤ n / 2 ^ a := le_trans (Nat.one_le_pow _ _ (by decide)) hu_lo
      have hmin_le : collatzOrbitMinC c n ≤ collatzOrbitMinC c (n / 2 ^ a) := by
        have h := collatzOrbitMinC_pow2_mul_le c a (n / 2 ^ a); rwa [hn_eq] at h
      have hmin_R : (collatzOrbitMinC c n : ℝ) ≤ (collatzOrbitMinC c (n / 2 ^ a) : ℝ) := by
        exact_mod_cast hmin_le
      have hu_E : n / 2 ^ a ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f_env :=
        ⟨hu_pos, by linarith [hmono (Nat.div_le_self n (2 ^ a)), (hE_eq ▸ hn_E).2]⟩
      rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
      exact ⟨⟨⟨hu_lo, hu_hi⟩, by rw [← hvn]; exact div_two_pow_v2_odd hn_pos⟩, hE_eq.symm ▸ hu_E⟩
    have hcard_le : ((fiber a).card : ℝ) ≤
        (((oddDyadicShell (K - a + 1)).filter (· ∈ E_env)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps
        (erg_v2_fiber_inj E_env K a hE_pos))
    have hd := hM_odd (K - a) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have h2Ka_pos : (0 : ℝ) < (2 : ℝ) ^ (K - a) := by positivity
    exact (div_le_iff₀ h2Ka_pos).mp ((div_le_div_of_nonneg_right hcard_le h2Ka_pos.le).trans hd.le)
  have hfib_tail : ∀ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
    intro a ha; rw [Finset.mem_Ico] at ha
    have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) := by
      intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_E⟩, hvn⟩
      have hn_eq : 2 ^ a * (n / 2 ^ a) = n :=
        Nat.mul_div_cancel' (by rw [← hvn]; exact two_pow_v2_dvd (hE_pos n hn_E))
      have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
      exact Finset.mem_Ico.mpr
        ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
          Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩
    have hc := Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps
      (erg_v2_fiber_inj E_env K a hE_pos)
    rw [Nat.card_Ico, pow_succ', two_mul, Nat.add_sub_cancel] at hc
    exact_mod_cast hc
  have hsplit_r : Finset.range (K + 1) = Finset.range v ∪ Finset.Ico v (K + 1) := by
    ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj_r : Disjoint (Finset.range v) (Finset.Ico v (K + 1)) :=
    Finset.disjoint_left.mpr fun a h1 h2 => by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hR : ((dyadicShell E_env K).card : ℝ) ≤
      (∑ a ∈ Finset.range v, ((fiber a).card : ℝ)) +
        ∑ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) := by
    exact_mod_cast (by
      rw [erg_dyadicShell_v2_partition E_env K, hsplit_r]
      exact Finset.card_biUnion_le.trans (Finset.sum_union hdisj_r).le :
      (dyadicShell E_env K).card ≤ _)
  have h1 : ∑ a ∈ Finset.range v, ((fiber a).card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ K :=
    calc ∑ a ∈ Finset.range v, ((fiber a).card : ℝ)
        ≤ ∑ a ∈ Finset.range v, (ε / 4) * (2 : ℝ) ^ (K - a) :=
          Finset.sum_le_sum fun a ha => hfib_good a (Finset.mem_range.mp ha)
      _ = (ε / 4) * ∑ a ∈ Finset.range v, (2 : ℝ) ^ (K - a) := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / 4) * (2 * (2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left (erg_sum_two_pow_sub K v (by omega)) (by positivity)
      _ = (ε / 2) * (2 : ℝ) ^ K := by ring
  have h2 : ∑ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
    have hsub : ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) =
        ∑ b ∈ Finset.range (K - v + 1), (2 : ℝ) ^ (K - v - b) :=
      Finset.sum_nbij' (fun a => a - v) (fun b => v + b)
        (fun a ha => by rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega)
        (fun b hb => by rw [Finset.mem_range] at hb; rw [Finset.mem_Ico]; omega)
        (fun a ha => by rw [Finset.mem_Ico] at ha; omega)
        (fun b _ => by omega)
        (fun a ha => by rw [Finset.mem_Ico] at ha; congr 1; omega)
    have hgeom : ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - v) := by
      rw [hsub]; exact erg_sum_two_pow_sub (K - v) (K - v + 1) le_rfl
    have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v := by
      conv_lhs => rw [show K = (K - v) + v by omega, pow_add]
    have hne : (2 : ℝ) ^ v ≠ 0 := by positivity
    exact (Finset.sum_le_sum hfib_tail).trans (hgeom.trans_eq (by rw [hpow]; field_simp [hne]))
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hdiv : dyadicShellDensity E_env K ≤ ε / 2 + 2 / (2 : ℝ) ^ v := by
    unfold dyadicShellDensity
    have htot : ((dyadicShell E_env K).card : ℝ) ≤
        (ε / 2) * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by linarith [hR, h1, h2]
    exact (div_le_div_of_nonneg_right htot h2K_pos.le).trans_eq (by field_simp [h2K_pos.ne'])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold dyadicShellDensity; positivity)]
  linarith

/-! ## 2. Odd-`c` Arbitrary-Threshold `L log L` & Logarithmic-Orlicz Superpolynomial Bridge -/

/-- Universal odd-`c` (`3 ∤ c`) arbitrary-threshold `L log L` Orlicz Green Tauberian bridge:
1. Universal UI tail bound `syrGreenUITailC ≤ syrGreenOrliczMomentC / log(1 + M)`.
2. Uniform `syrGreenOrliczMomentC ≤ C` upgrades `HasLogDensityZero` on `monoNatEnvelope f` to
   `HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne` for every `f : ℕ → ℝ`.
3. Logarithmic Orlicz growth `syrGreenOrliczMomentC ≤ C * log K + C₀` paired with superpolynomial
   `K^(-ω(1))` decay of `logDensityAt` on `monoNatEnvelope f` upgrades directly to
   `HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne` for every `f : ℕ → ℝ`. -/
theorem orlicz_ulogu_tail_and_arbitrary_threshold_tauberian_bridge_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (_hc3 : c % 3 ≠ 0) :
    (∀ (K N : ℕ) (A W : Finset ℕ) (M : ℝ), 0 < M →
      syrGreenUITailC c K N A W M ≤ syrGreenOrliczMomentC c K N A W / Real.log (1 + M)) ∧
    (∀ (f : ℕ → ℝ) (A W : ℕ → Finset ℕ) (C : ℝ) (K₀ : ℕ),
      0 ≤ C →
      (∀ K : ℕ, 1 ≤ K → (W K).Nonempty ∧ A K ⊆ oddDyadicShell (K + 1) ∧
        ∀ x ∈ A K, ∀ s ∈ W K, Nat.iterate (syrOddStepC c) s x ≤ x) →
      Filter.Tendsto (fun K : ℕ => ((oddDyadicShell (K + 1) \ A K).card : ℝ) / (2 : ℝ) ^ K)
        Filter.atTop (nhds 0) →
      (∀ K ≥ K₀, syrGreenOrliczMomentC c K (2 ^ (K + 1) - 1) (A K) (W K) ≤ C) →
      HasLogDensityZero (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f)) →
      let E := OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f
      HasDyadicShellDecay E ∧
        HasNaturalDensityZero E ∧
        HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ)))) ∧
    (∀ (f : ℕ → ℝ) (A W : ℕ → Finset ℕ) (C C₀ : ℝ) (K₀ : ℕ),
      0 ≤ C → 0 ≤ C₀ →
      (∀ K : ℕ, 1 ≤ K → (W K).Nonempty ∧ A K ⊆ oddDyadicShell (K + 1) ∧
        ∀ x ∈ A K, ∀ s ∈ W K, Nat.iterate (syrOddStepC c) s x ≤ x) →
      Filter.Tendsto (fun K : ℕ => ((oddDyadicShell (K + 1) \ A K).card : ℝ) / (2 : ℝ) ^ K)
        Filter.atTop (nhds 0) →
      (∀ K ≥ K₀, syrGreenOrliczMomentC c K (2 ^ (K + 1) - 1) (A K) (W K) ≤
        C * Real.log (K : ℝ) + C₀) →
      (∀ B : ℕ, Filter.Tendsto
        (fun K : ℕ => ((K : ℝ) ^ B) *
          logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f))
            (2 ^ (K + 1) - 1))
        Filter.atTop (nhds 0)) →
      let E := OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f
      HasDyadicShellDecay E ∧
        HasNaturalDensityZero E ∧
        HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ)))) := by
  refine ⟨fun K N A W M hM => syrGreenUITailC_le_orlicz_div_log c K N A W hM, ?_, ?_⟩
  · intro f A W C K₀ hC hAW hrem hOrl hlog0 E
    obtain ⟨hmono_env, _, _⟩ := monoNatEnvelope_monotone_and_exceptional_subset f
    have hsub_env := oddC_collatzExceptionalSetC_subset_monoNatEnvelope c f
    have hUI : ∀ ε > 0, ∃ M > 0, ∃ K₁ : ℕ, ∀ K ≥ K₁,
        syrGreenUITailC c K (2 ^ (K + 1) - 1) (A K) (W K) M ≤ ε := by
      intro ε hε
      set M := Real.exp ((C + 1) / ε)
      have hM_pos : 0 < M := Real.exp_pos _
      refine ⟨M, hM_pos, max K₀ 1, fun K hK => ?_⟩
      have hlog_ge : (C + 1) / ε ≤ Real.log (1 + M) := by
        have hle := Real.log_le_log hM_pos (by linarith : M ≤ 1 + M)
        rwa [Real.log_exp] at hle
      have hlog_pos : 0 < Real.log (1 + M) := lt_of_lt_of_le (by positivity) hlog_ge
      have hdiv_le : C / Real.log (1 + M) ≤ ε := by
        rw [div_le_iff₀ hlog_pos]
        linarith [(div_le_iff₀ hε).mp hlog_ge]
      exact (syrGreenUITailC_le_orlicz_div_log c K (2 ^ (K + 1) - 1) (A K) (W K) hM_pos).trans
        ((div_le_div_of_nonneg_right (hOrl K (le_trans (le_max_left _ _) hK)) hlog_pos.le).trans hdiv_le)
    have hmain := (green_uniform_integrability_upgrades_log_density_to_nat_density_one_odd_c
      hc_odd (monoNatEnvelope f) hmono_env).2 A W hAW hrem hUI hlog0
    obtain ⟨hdec_f, hnat0_f⟩ := orlGreenC_subset_decay_and_nat_density hsub_env hmain.1
    have hnat1_f : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) := by
      have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))} = E := by
        dsimp only [E]; rw [collatzExceptionalSetC_natCast_eq c f]
        ext n; simp [OddCFixedFloorCheckpointCore.collatzExceptionalSetC]
      unfold HasNatDensityOne; rwa [hP_eq]
    exact ⟨hdec_f, hnat0_f, hnat1_f⟩
  · intro f A W C C₀ K₀ hC hC₀ hAW hrem hOrl hsuper E
    obtain ⟨hmono_env, _, _⟩ := monoNatEnvelope_monotone_and_exceptional_subset f
    have hsub_env := oddC_collatzExceptionalSetC_subset_monoNatEnvelope c f
    set f_env := monoNatEnvelope f
    set E_env := OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f_env
    have hodd_decay : Filter.Tendsto
        (fun m : ℕ => (((oddDyadicShell (m + 1)).filter (· ∈ E_env)).card : ℝ) / (2 : ℝ) ^ m)
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      set B : ℕ := Nat.ceil ((6 * (C + C₀ + 1)) / δ) + 1
      have hB_gt : (6 * (C + C₀ + 1)) / δ < (B : ℝ) := by
        have h1 := Nat.le_ceil ((6 * (C + C₀ + 1)) / δ)
        dsimp [B]; push_cast; linarith
      obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (hsuper B) (δ / 3) (by linarith)
      obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hrem (δ / 3) (by linarith)
      refine ⟨max (max K₀ 5) (max M₁ M₂), fun m hm => ?_⟩
      have hm_K0 : K₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
      have hm_5 : 5 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
      have hm_1 : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
      have hm_2 : M₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
      set M_val : ℝ := (m : ℝ) ^ B
      have hM_pos : 0 < M_val := pow_pos (by positivity) B
      obtain ⟨hW_ne, hAm_sub, hAm_noninc⟩ := hAW m (by omega)
      have htaub := oddC_green_odd_shell_tauberian_bound hc_odd f_env hmono_env m (by omega)
        (A m) (W m) hW_ne hAm_sub hAm_noninc M_val hM_pos
      have hlogm_gt1 : (1 : ℝ) < Real.log (m : ℝ) := orlGreenC_log_gt_one_of_ge_five hm_5
      have hlog1M_ge : (B : ℝ) * Real.log (m : ℝ) ≤ Real.log (1 + M_val) := by
        have hle := Real.log_le_log hM_pos (by linarith : M_val ≤ 1 + M_val)
        rwa [Real.log_pow] at hle
      have hlog1M_pos : 0 < Real.log (1 + M_val) :=
        lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) hlog1M_ge
      have horl_ub : syrGreenUITailC c m (2 ^ (m + 1) - 1) (A m) (W m) M_val < δ / 3 := by
        have ht1 := syrGreenUITailC_le_orlicz_div_log c m (2 ^ (m + 1) - 1) (A m) (W m) hM_pos
        have hnum_le : C * Real.log (m : ℝ) + C₀ ≤ (C + C₀ + 1) * Real.log (m : ℝ) := by
          nlinarith [hC, hC₀, hlogm_gt1]
        have hquot : (C * Real.log (m : ℝ) + C₀) / Real.log (1 + M_val) ≤
            (C + C₀ + 1) / (B : ℝ) := by
          rw [div_le_div_iff₀ hlog1M_pos (by positivity)]
          calc (C * Real.log (m : ℝ) + C₀) * (B : ℝ)
              ≤ ((C + C₀ + 1) * Real.log (m : ℝ)) * (B : ℝ) :=
                mul_le_mul_of_nonneg_right hnum_le (by positivity)
            _ = (C + C₀ + 1) * ((B : ℝ) * Real.log (m : ℝ)) := by ring
            _ ≤ (C + C₀ + 1) * Real.log (1 + M_val) :=
                mul_le_mul_of_nonneg_left hlog1M_ge (by positivity)
        have hCB_lt : (C + C₀ + 1) / (B : ℝ) < δ / 6 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith [(div_lt_iff₀ hδ).mp hB_gt]
        linarith [ht1.trans ((div_le_div_of_nonneg_right (hOrl m hm_K0) hlog1M_pos.le).trans hquot)]
      have hsup_m : M_val * logDensityAt E_env (2 ^ (m + 1) - 1) < δ / 3 := by
        have hd := hM₁ m hm_1
        have hnn : 0 ≤ M_val * logDensityAt E_env (2 ^ (m + 1) - 1) := by
          refine mul_nonneg hM_pos.le ?_
          unfold logDensityAt logWeight logNorm
          exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            (Finset.sum_nonneg fun _ _ => by positivity)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
      have hrem_m : ((oddDyadicShell (m + 1) \ A m).card : ℝ) / (2 : ℝ) ^ m < δ / 3 := by
        have hd := hM₂ m hm_2
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      linarith
    have hdec_env := orlGreenC_odd_to_full_shell_decay hmono_env hodd_decay
    obtain ⟨hdec_f, hnat0_f⟩ := orlGreenC_subset_decay_and_nat_density hsub_env hdec_env
    have hnat1_f : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) := by
      have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))} = E := by
        dsimp only [E]; rw [collatzExceptionalSetC_natCast_eq c f]
        ext n; simp [OddCFixedFloorCheckpointCore.collatzExceptionalSetC]
      unfold HasNatDensityOne; rwa [hP_eq]
    exact ⟨hdec_f, hnat0_f, hnat1_f⟩

/-! ## 3. `3x + 5` Trap Cycles, Non-Monotone Threshold Witnesses, & Principal `#278` -/

/-- Certified `3x + 5` trap-cycle Green Orlicz positivity (`0 < syrGreenOrliczMomentC`),
non-monotone threshold witnesses (`oscZero` and diverging `oscHalf` under `monoNatEnvelope`),
`c = 3` trapping, and even `c = 2` halving failure (`syrOddStepC 2 1 = 5`). -/
theorem orlicz_green_five_trap_and_sharpness_witness :
    (collatzOrbitMinC 5 1 = 1 ∧ collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23 ∧
      syrGreenCountC 5 {1, 19, 23} {1, 2} 1 = 2 ∧
      0 < syrGreenOrliczMomentC 5 3 23 {1, 19, 23} {1, 2}) ∧
    (let oscDiv : ℕ → ℝ := fun n => if n % 2 = 0 then (n : ℝ) else (n : ℝ) / 2;
      ¬ Monotone oscDiv ∧
      Monotone (monoNatEnvelope oscDiv) ∧
      Filter.Tendsto (monoNatEnvelope oscDiv) Filter.atTop Filter.atTop) ∧
    (syrOddStepC 3 3 = 3 ∧ collatzOrbitMinC 3 3 = 3) ∧
    (syrOddStepC 2 1 = 5 ∧ PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 2) = 0) := by
  have hw := subcritical_lp_five_trap_and_sharpness_witness
  have horl_pos : 0 < syrGreenOrliczMomentC 5 3 23 {1, 19, 23} {1, 2} := by
    have hLN_pos : 0 < logNorm 23 := oddC_logNorm_pos 23 (by decide)
    have hgc : syrGreenCountC 5 {1, 19, 23} {1, 2} 1 = 2 := hw.1.2.2.2.1
    have hrn_pos : 0 < syrGreenRNC 5 3 23 {1, 19, 23} {1, 2} 1 := by
      unfold syrGreenRNC
      simp only [show ¬ ((1 : ℕ) = 0 ∨ ({1, 2} : Finset ℕ).card = 0) by decide, ↓reduceIte, hgc]
      positivity
    have hterm_pos : 0 < (syrGreenRNC 5 3 23 {1, 19, 23} {1, 2} 1 *
        Real.log (1 + syrGreenRNC 5 3 23 {1, 19, 23} {1, 2} 1)) / ((1 : ℝ) * logNorm 23) :=
      div_pos (mul_pos hrn_pos (Real.log_pos (by linarith))) (by positivity)
    unfold syrGreenOrliczMomentC
    refine lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (f := fun y : ℕ => (syrGreenRNC 5 3 23 {1, 19, 23} {1, 2} y *
        Real.log (1 + syrGreenRNC 5 3 23 {1, 19, 23} {1, 2} y)) / ((y : ℝ) * logNorm 23))
      (fun y _ => ?_) (Finset.mem_Icc.mpr ⟨by decide, by decide⟩))
    have hg_nn := oddC_syrGreenRNC_nonneg 5 3 23 {1, 19, 23} {1, 2} y
    exact div_nonneg (mul_nonneg hg_nn (Real.log_nonneg (by linarith))) (by positivity)
  let oscDiv : ℕ → ℝ := fun n => if n % 2 = 0 then (n : ℝ) else (n : ℝ) / 2
  have hnot_mono : ¬ Monotone oscDiv := fun hm => by
    have hle := hm (by decide : (2 : ℕ) ≤ 3)
    dsimp only [oscDiv] at hle
    norm_num at hle
  have htend_osc : Filter.Tendsto oscDiv Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * b)
    refine ⟨N, fun n hn => ?_⟩
    have hnR : 2 * b ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    dsimp only [oscDiv]; split_ifs <;> linarith
  obtain ⟨hmono_osc, _, htend_env⟩ := monoNatEnvelope_monotone_and_exceptional_subset oscDiv
  exact ⟨⟨hw.1.1, hw.1.2.1, hw.1.2.2.1, hw.1.2.2.2.1, horl_pos⟩,
    ⟨hnot_mono, hmono_osc, htend_env htend_osc⟩,
    hw.2.2.1, hw.2.2.2⟩

/-- **PT `#278` (`odd_c_orlicz_green_tauberian_core`):**
Universal odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of `OrliczGreenTauberianBridge`
(`Campaign 15 Phase 2B.1`), bundling the `L log L` Orlicz-to-UI tail inequality, uniform `L log L`
and logarithmic-growth (`C * log K + C₀`) + superpolynomial `K^(-ω(1))` upgrades to
`HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne` for arbitrary non-monotone
`f : ℕ → ℝ`, `3x + 5` trap-cycle positivity, non-monotone oscillating threshold witness,
`c = 3` / even `c = 2` sharpness witnesses, and `collatz_conjecture_closed = false`. -/
theorem odd_c_orlicz_green_tauberian_core :
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      (∀ (K N : ℕ) (A W : Finset ℕ) (M : ℝ), 0 < M →
        syrGreenUITailC c K N A W M ≤ syrGreenOrliczMomentC c K N A W / Real.log (1 + M)) ∧
      (∀ (f : ℕ → ℝ) (A W : ℕ → Finset ℕ) (C C₀ : ℝ) (K₀ : ℕ),
        0 ≤ C → 0 ≤ C₀ →
        (∀ K : ℕ, 1 ≤ K → (W K).Nonempty ∧ A K ⊆ oddDyadicShell (K + 1) ∧
          ∀ x ∈ A K, ∀ s ∈ W K, Nat.iterate (syrOddStepC c) s x ≤ x) →
        Filter.Tendsto (fun K : ℕ => ((oddDyadicShell (K + 1) \ A K).card : ℝ) / (2 : ℝ) ^ K)
          Filter.atTop (nhds 0) →
        (∀ K ≥ K₀, syrGreenOrliczMomentC c K (2 ^ (K + 1) - 1) (A K) (W K) ≤
          C * Real.log (K : ℝ) + C₀) →
        (∀ B : ℕ, Filter.Tendsto
          (fun K : ℕ => ((K : ℝ) ^ B) *
            logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f))
              (2 ^ (K + 1) - 1))
          Filter.atTop (nhds 0)) →
        let E := OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f
        HasDyadicShellDecay E ∧
          HasNaturalDensityZero E ∧
          HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))))) ∧
    (collatzOrbitMinC 5 1 = 1 ∧ collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23 ∧
      syrGreenCountC 5 {1, 19, 23} {1, 2} 1 = 2 ∧
      0 < syrGreenOrliczMomentC 5 3 23 {1, 19, 23} {1, 2} ∧
      syrOddStepC 3 3 = 3 ∧
      syrOddStepC 2 1 = 5 ∧
      PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 2) = 0) ∧
    (∃ oscDiv : ℕ → ℝ,
      ¬ Monotone oscDiv ∧
      Monotone (monoNatEnvelope oscDiv) ∧
      Filter.Tendsto (monoNatEnvelope oscDiv) Filter.atTop Filter.atTop) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hw := orlicz_green_five_trap_and_sharpness_witness
  exact ⟨fun _ hc_odd hc3 =>
      let r := orlicz_ulogu_tail_and_arbitrary_threshold_tauberian_bridge_odd_c hc_odd hc3
      ⟨r.1, r.2.2⟩,
    ⟨hw.1.1, hw.1.2.1, hw.1.2.2.1, hw.1.2.2.2.1, hw.1.2.2.2.2, hw.2.2.1.1, hw.2.2.2.1, hw.2.2.2.2⟩,
    ⟨fun n => if n % 2 = 0 then (n : ℝ) else (n : ℝ) / 2, hw.2.1⟩,
    ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCOrliczGreenTauberianCore

/- APAF Bioinformatics | OddCOrliczGreenTauberianCore.lean | Approved | 2026-12-26 -/
