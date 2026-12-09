/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.SliceLpRatioCancellation

/-!
# Track A Phase 2 (Module 1B): Conditional Stationary `L^{q₁}` -> Green `L^p` Polynomial Bridge

Lifts `modular_slice_ratio_l43_uniform_bound` together with any uniform stationary `L^{q₁}`
bound (`q₁ > 1`) into a uniform pre-exhaustion Green `L^p` bound (`1 < p < 4/3`) and explicit
polynomial odd-shell and full dyadic-shell natural-density transfer decay `O(δ^(1 - 1/p))`:

1. **`stationary_lp_implies_green_lp_and_polynomial_transfer`:**
   For any `q₁ > 1` and uniform `C_stat` bounding `(1 / 3^s) ∑_w (3^s * π_s(w))^q₁ ≤ C_stat`,
   yields `p = 1 + ((q₁ - 1) / 3) / ((q₁ - 1) + 1 / 3) ∈ (1, 4/3)`, uniform `syrGreenLpMoment ≤ C_Green_p`,
   and explicit polynomial dyadic-shell transfer decay.
-/

namespace PostTaoBridge.GreenLpPolynomialBridge

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SubcriticalLpGreenTauberianBridge
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.PreExhaustionOrliczShellBridge
open PostTaoBridge.UnifiedSyracuseFrontierBridge
open PostTaoBridge.QuantitativeOrliczNaturalDensity
open PostTaoBridge.SliceLpRatioCancellation

noncomputable section

private lemma greenLp_quant_odd_shell_transfer_of_green_lp
    (p C_Green_p : ℝ) (hp : 1 < p) (_hC_nn : 0 ≤ C_Green_p)
    (hLp_bd : ∀ K : ℕ, 2000 ≤ K →
      syrGreenLpMoment K (2 ^ (K + 1) - 1) (preExhaustionGoodSeeds K) (preExhaustionWindow K) p ≤
        C_Green_p) :
    ∀ (g : ℕ → ℝ), Monotone g → ∀ (K : ℕ), 2000 ≤ K →
      ∀ (δ : ℝ), 0 < δ →
        logDensityAt (collatzExceptionalSet g) (2 ^ (K + 1) - 1) ≤ δ →
        (((oddDyadicShell (K + 1)).filter (· ∈ collatzExceptionalSet g)).card : ℝ) / (2 : ℝ) ^ K ≤
          (K : ℝ) ^ 2 / (2 : ℝ) ^ (K / 2000) +
            (C_Green_p + 1) * δ ^ (1 - 1 / p) := by
  intro g hg K hK δ hδ hlog_le
  obtain ⟨hW_ne, hA_sub, hA_noninc⟩ := preExhaustion_goodSeeds_invariants K (by omega)
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  let M : ℝ := δ ^ (-(1 / p))
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hδ _
  have htaub := (green_uniform_integrability_upgrades_log_density_to_nat_density_one g hg).1
    K (preExhaustionGoodSeeds K) (preExhaustionWindow K) M (by omega) hW_ne hA_sub hA_noninc hM_pos
  have hM_mul : M * δ = δ ^ (1 - 1 / p) := by
    dsimp [M]
    calc δ ^ (-(1 / p)) * δ = δ ^ (-(1 / p)) * δ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = δ ^ (-(1 / p) + 1) := (Real.rpow_add hδ _ _).symm
      _ = δ ^ (1 - 1 / p) := by ring_nf
  have hM_log : M * logDensityAt (collatzExceptionalSet g) (2 ^ (K + 1) - 1) ≤ δ ^ (1 - 1 / p) :=
    (mul_le_mul_of_nonneg_left hlog_le hM_pos.le).trans_eq hM_mul
  have hMp_eq : M ^ (p - 1) = δ ^ (-(1 - 1 / p)) := by
    dsimp [M]
    rw [← Real.rpow_mul hδ.le]
    congr 1; field_simp [hp_pos.ne']
  have hui_le : syrGreenUITail K (2 ^ (K + 1) - 1)
      (preExhaustionGoodSeeds K) (preExhaustionWindow K) M ≤ C_Green_p * δ ^ (1 - 1 / p) := by
    have ht := pre_exhaustion_green_lp_implies_uniform_integrability.2.1
      K (2 ^ (K + 1) - 1) (preExhaustionGoodSeeds K) (preExhaustionWindow K) p M hp hM_pos
    have ht2 := ht.trans (div_le_div_of_nonneg_right (hLp_bd K hK) (Real.rpow_pos_of_pos hM_pos _).le)
    rw [hMp_eq, div_eq_mul_inv, ← Real.rpow_neg hδ.le, neg_neg] at ht2
    exact ht2
  have hrem := preExhaustion_shell_remainder_exp_bound K hK
  linarith

/-- **Reusable Dyadic-Shell Fibre Lift (`odd_shell_transfer_to_full_dyadic_shell`):**
    Any quantitative odd-shell exceptional-set bound over the first `v` 2-adic valuation
    fibres `K - a` (`a < v`, `2000 + v ≤ K`) lifts directly to the full dyadic shell
    `[2^K, 2^(K+1))`. -/
theorem odd_shell_transfer_to_full_dyadic_shell
    (g : ℕ → ℝ) (hg : Monotone g) (K v : ℕ) (hv1 : 1 ≤ v) (hKv : 2000 + v ≤ K)
    (R : ℝ) (hR : 0 ≤ R)
    (hodd : ∀ a < v,
      (((oddDyadicShell (K - a + 1)).filter (· ∈ collatzExceptionalSet g)).card : ℝ) / (2 : ℝ) ^ (K - a) ≤
        ((K - a : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ ((K - a) / 2000) + R) :
    dyadicShellDensity (collatzExceptionalSet g) K ≤
      2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) + R) + 2 / (2 : ℝ) ^ v := by
  let E := collatzExceptionalSet g
  let B : ℝ := (K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) + R
  let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E K).filter (fun n => v2 n = a)
  have hpart : dyadicShell E K = (Finset.range (K + 1)).biUnion fiber := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
    constructor
    · intro hn; have hm := hn; rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hm
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hm.1.1
      have hv_lt : v2 n < K + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_le_of_lt (Nat.le_of_dvd hn_pos (two_pow_v2_dvd hn_pos)) hm.1.2)
      exact ⟨v2 n, hv_lt, hn, rfl⟩
    · rintro ⟨_, _, hn, _⟩; exact hn
  have hfib_inj : ∀ a : ℕ, Set.InjOn (fun n => n / 2 ^ a) (fiber a : Set ℕ) := by
    intro a n₁ hn₁ n₂ hn₂ heq; dsimp only [fiber] at hn₁ hn₂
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
      intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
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
        Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)
      have hu_pos : 1 ≤ n / 2 ^ a := le_trans (Nat.one_le_pow _ _ (by decide)) hu_lo
      have hu_E : n / 2 ^ a ∈ E := by
        refine ⟨hu_pos, ?_⟩
        have hfu : g (n / 2 ^ a) ≤ g n := hg (Nat.div_le_self n (2 ^ a))
        have hmin_le : collatzOrbitMin n ≤ collatzOrbitMin (n / 2 ^ a) := by
          have h := collatzOrbitMin_pow2_mul_le a (n / 2 ^ a); rwa [hn_eq] at h
        have hmin_R : (collatzOrbitMin n : ℝ) ≤ (collatzOrbitMin (n / 2 ^ a) : ℝ) := by exact_mod_cast hmin_le
        linarith [hn_gt.2]
      rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
      exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hu_E⟩
    have hcard_le : ((fiber a).card : ℝ) ≤ (((oddDyadicShell (K - a + 1)).filter (· ∈ E)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (hfib_inj a)
    have hodd_le := hodd a ha
    have hrem_mono : ((K - a : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ ((K - a) / 2000) ≤
        (K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) := by
      have hsq : ((K - a : ℕ) : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le K a) 2
      have hpow : (2 : ℝ) ^ ((K - v) / 2000) ≤ (2 : ℝ) ^ ((K - a) / 2000) :=
        pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right (by omega))
      exact div_le_div₀ (by positivity) hsq (by positivity) hpow
    have h2Ka_pos : (0 : ℝ) < (2 : ℝ) ^ (K - a) := by positivity
    have hfrac_B : (((oddDyadicShell (K - a + 1)).filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ (K - a) ≤ B :=
      hodd_le.trans (by dsimp [B]; linarith)
    exact (div_le_iff₀ h2Ka_pos).mp ((div_le_div_of_nonneg_right hcard_le h2Ka_pos.le).trans hfrac_B)
  have hfib_tail : ∀ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
    intro a ha; rw [Finset.mem_Ico] at ha
    have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) := by
      intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, _⟩, hvn⟩
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_lo
      have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' (by rw [← hvn]; exact two_pow_v2_dvd hn_pos)
      have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
      exact Finset.mem_Ico.mpr
        ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
          Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩
    exact_mod_cast (Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (hfib_inj a)).trans_eq
      (by rw [Nat.card_Ico, pow_succ']; omega :
        (Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1))).card = 2 ^ (K - a))
  have hsum_ico : ∀ w : ℕ, w ≤ K → ∑ a ∈ Finset.Ico w (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - w) := by
    intro w hw
    have hgeom : ∀ N : ℕ, ∑ b ∈ Finset.range (N + 1), 2 ^ b + 1 = 2 ^ (N + 1) := by
      intro N; induction N with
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
      rw [hsum_eq]; have hg1 := hgeom (K - w); rw [pow_succ'] at hg1; omega
    exact_mod_cast hnat
  have hsum_all_two : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
    rw [show Finset.range (K + 1) = Finset.Ico 0 (K + 1) by ext a; simp]
    simpa using hsum_ico 0 (Nat.zero_le K)
  have hsum_tail_two : ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
    have hR := hsum_ico v (by omega)
    have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v := by
      conv_lhs => rw [show K = (K - v) + v by omega, pow_add]
    have hne : (2 : ℝ) ^ v ≠ 0 := by positivity
    rw [hpow]; calc _ ≤ 2 * (2 : ℝ) ^ (K - v) := hR
      _ = 2 * ((2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v) / (2 : ℝ) ^ v := by field_simp
  have hsplit_range : Finset.range (K + 1) = Finset.range v ∪ Finset.Ico v (K + 1) := by
    ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj_range : Disjoint (Finset.range v) (Finset.Ico v (K + 1)) := by
    rw [Finset.disjoint_left]; intro a h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hB_nn : 0 ≤ B := by
    dsimp [B]; positivity
  have hcard_tot : ((dyadicShell E K).card : ℝ) ≤ 2 * B * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
    have hnat : (dyadicShell E K).card ≤ ∑ a ∈ Finset.range (K + 1), (fiber a).card := by
      rw [hpart]; exact Finset.card_biUnion_le
    have hR : ((dyadicShell E K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by exact_mod_cast hnat
    rw [hsplit_range, Finset.sum_union hdisj_range] at hR
    have h1 : ∑ a ∈ Finset.range v, ((fiber a).card : ℝ) ≤ 2 * B * (2 : ℝ) ^ K := by
      calc ∑ a ∈ Finset.range v, ((fiber a).card : ℝ)
          ≤ ∑ a ∈ Finset.range v, B * (2 : ℝ) ^ (K - a) :=
            Finset.sum_le_sum fun a ha => hfib_good a (Finset.mem_range.mp ha)
        _ = B * ∑ a ∈ Finset.range v, (2 : ℝ) ^ (K - a) := (Finset.mul_sum _ _ _).symm
        _ ≤ B * ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) hB_nn
            intro a ha; rw [Finset.mem_range] at ha ⊢; omega
        _ ≤ B * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hsum_all_two hB_nn
        _ = 2 * B * (2 : ℝ) ^ K := by ring
    have h2 : ∑ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v :=
      (Finset.sum_le_sum hfib_tail).trans hsum_tail_two
    linarith
  unfold dyadicShellDensity
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have h1 := div_le_div_of_nonneg_right hcard_tot h2K_pos.le
  have h2K_ne : (2 : ℝ) ^ K ≠ 0 := h2K_pos.ne'
  have hrhs_eq : (2 * B * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v) / (2 : ℝ) ^ K =
      2 * B + 2 / (2 : ℝ) ^ v := by field_simp
  rwa [hrhs_eq] at h1

/-- **Principal Declaration 3 (`stationary_lp_implies_green_lp_and_polynomial_transfer`):**
    Combines `AllLevelTwistedFourierDecay` (`modular_slice_ratio_l43_uniform_bound`) with any
    uniform stationary `L^{q₁}` bound (`q₁ > 1`) to yield uniform pre-exhaustion Green `L^p`
    boundedness (`1 < p < 4/3`) and explicit polynomial decay `O(δ^(1 - 1/p))`. -/
theorem stationary_lp_implies_green_lp_and_polynomial_transfer
    (hdec_all : AllLevelTwistedFourierDecay)
    (q₁ C_stat : ℝ) (hq₁ : 1 < q₁) (hC_stat : 0 < C_stat)
    (h_stat : ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ q₁ ≤ C_stat) :
    let p : ℝ := 1 + ((q₁ - 1) / 3) / ((q₁ - 1) + 1 / 3)
    1 < p ∧ p < 4 / 3 ∧
      ∃ C_Green_p : ℝ, 0 < C_Green_p ∧
        (∀ K : ℕ, 2000 ≤ K →
          syrGreenLpMoment K (2 ^ (K + 1) - 1) (preExhaustionGoodSeeds K) (preExhaustionWindow K) p ≤
            C_Green_p) ∧
        (∀ (g : ℕ → ℝ), Monotone g → ∀ (K v : ℕ), 1 ≤ v → 2000 + v ≤ K →
          ∀ (δ : ℝ), 0 < δ →
            (∀ a < v, logDensityAt (collatzExceptionalSet g) (2 ^ (K - a + 1) - 1) ≤ δ) →
            dyadicShellDensity (collatzExceptionalSet g) K ≤
              2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
                (C_Green_p + 1) * δ ^ (1 - 1 / p)) + 2 / (2 : ℝ) ^ v) := by
  intro p
  have hqm1 : 0 < q₁ - 1 := by linarith
  have hden : 0 < (q₁ - 1) + 1 / 3 := by linarith
  have hp_gt1 : 1 < p := by dsimp [p]; linarith [div_pos (by linarith : 0 < (q₁ - 1) / 3) hden]
  have hp_lt43 : p < 4 / 3 := by
    have hlt : ((q₁ - 1) / 3) / ((q₁ - 1) + 1 / 3) < 1 / 3 := by
      rw [div_lt_iff₀ hden]; linarith
    dsimp [p]; linarith
  obtain ⟨C_ratio, hC_ratio_pos, h_ratio⟩ := modular_slice_ratio_l43_uniform_bound hdec_all
  let α : ℝ := (1 / 3 : ℝ) / ((q₁ - 1) + 1 / 3)
  have hα0 : 0 < α := div_pos (by norm_num) hden
  have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
  have h1α_eq : 1 - α = (q₁ - 1) / ((q₁ - 1) + 1 / 3) := by dsimp [α]; field_simp; ring
  let C_slice : ℝ := C_stat + C_ratio
  have hC_slice_pos : 0 < C_slice := by positivity
  have hslice_lp : ∀ s : ℕ, 1 ≤ s →
      ∑ a ∈ canonicalDriftSlice s,
        syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a *
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            (modularSliceDensity s a w) ^ p) ≤ C_slice := by
    intro s hs
    have := neZero_three_pow s
    let F := canonicalDriftSlice s
    let M := 3 * s + 1
    let law := syrTupleJointLaw s M
    have hp_nn : ∀ a w, 0 ≤ law a w := fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hq_nn : ∀ a, 0 ≤ syrSliceQ s F law a := fun a => Finset.sum_nonneg fun _ _ => hp_nn a _
    have hpi_nn : ∀ w, 0 ≤ syrSlicePi s F law w := fun w => Finset.sum_nonneg fun a _ => hp_nn a w
    have h3s_pos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
    have hrow_eq : ∀ a ∈ F,
        syrSliceQ s F law a * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p) =
          ∑ w : ZMod (3 ^ s),
            if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
            else law a w * (modularSliceDensity s a w) ^ (p - 1) := by
      intro a haF
      by_cases hq0 : syrSliceQ s F law a = 0
      · have hf0 : ∀ w, modularSliceDensity s a w = 0 := fun w => by
          unfold modularSliceDensity; change (if syrSliceQ s F law a = 0 then 0 else _) = 0; simp [hq0]
        simp [hq0, hf0, Real.zero_rpow (lt_trans zero_lt_one hp_gt1).ne']
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hpi0 : syrSlicePi s F law w = 0
        · have hlaw0 : law a w = 0 := le_antisymm
            ((Finset.single_le_sum (fun b _ => hp_nn b w) haF).trans_eq hpi0) (hp_nn a w)
          have hf0 : modularSliceDensity s a w = 0 := by
            unfold modularSliceDensity
            change (if syrSliceQ s F law a = 0 then 0 else (3 : ℝ) ^ s * law a w / syrSliceQ s F law a) = 0
            simp [hlaw0]
          simp [hpi0, hf0, Real.zero_rpow (lt_trans zero_lt_one hp_gt1).ne']
        · have hnot0 : ¬ (syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0) :=
            fun h => h.elim hq0 hpi0
          simp only [hnot0, ↓reduceIte]
          have hf_eq : modularSliceDensity s a w = (3 : ℝ) ^ s * law a w / syrSliceQ s F law a := by
            unfold modularSliceDensity
            change (if syrSliceQ s F law a = 0 then 0 else (3 : ℝ) ^ s * law a w / syrSliceQ s F law a) = _
            simp [hq0]
          by_cases hlaw0 : law a w = 0
          · simp [hf_eq, hlaw0, Real.zero_rpow (lt_trans zero_lt_one hp_gt1).ne']
          · have hq_pos : 0 < syrSliceQ s F law a := lt_of_le_of_ne (hq_nn a) (Ne.symm hq0)
            have hlaw_pos : 0 < law a w := lt_of_le_of_ne (hp_nn a w) (Ne.symm hlaw0)
            have hf_pos : 0 < modularSliceDensity s a w := by rw [hf_eq]; positivity
            have hpow_add : (modularSliceDensity s a w) ^ p =
                modularSliceDensity s a w * (modularSliceDensity s a w) ^ (p - 1) := by
              conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hf_pos, Real.rpow_one]
            rw [hpow_add, hf_eq]
            field_simp [hq0, h3s_pos.ne']
    have hpt_split : ∀ a ∈ F, ∀ w : ZMod (3 ^ s),
        (if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
          else law a w * (modularSliceDensity s a w) ^ (p - 1)) ≤
          α * (law a w * ((3 : ℝ) ^ s * syrSlicePi s F law w) ^ (q₁ - 1)) +
            (1 - α) * (if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
              else law a w * (law a w / (syrSliceQ s F law a * syrSlicePi s F law w)) ^ ((1 / 3 : ℝ))) := by
      intro a _ w
      by_cases h0 : syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0
      · simp only [h0, ↓reduceIte]
        have h1 : 0 ≤ law a w * ((3 : ℝ) ^ s * syrSlicePi s F law w) ^ (q₁ - 1) :=
          mul_nonneg (hp_nn a w) (Real.rpow_nonneg (mul_nonneg h3s_pos.le (hpi_nn w)) _)
        positivity
      · simp only [h0, ↓reduceIte]
        have hq_pos : 0 < syrSliceQ s F law a := lt_of_le_of_ne (hq_nn a) (fun h => h0 (Or.inl h.symm))
        have hpi_pos : 0 < syrSlicePi s F law w := lt_of_le_of_ne (hpi_nn w) (fun h => h0 (Or.inr h.symm))
        by_cases hlaw0 : law a w = 0
        · simp [hlaw0]
        · have hlaw_pos : 0 < law a w := lt_of_le_of_ne (hp_nn a w) (Ne.symm hlaw0)
          let A_w : ℝ := (3 : ℝ) ^ s * syrSlicePi s F law w
          let B_aw : ℝ := law a w / (syrSliceQ s F law a * syrSlicePi s F law w)
          have hA_pos : 0 < A_w := mul_pos h3s_pos hpi_pos
          have hB_pos : 0 < B_aw := div_pos hlaw_pos (mul_pos hq_pos hpi_pos)
          have hf_eq : modularSliceDensity s a w = A_w * B_aw := by
            unfold modularSliceDensity
            change (if syrSliceQ s F law a = 0 then 0 else (3 : ℝ) ^ s * law a w / syrSliceQ s F law a) = A_w * B_aw
            dsimp [A_w, B_aw]
            simp [hq_pos.ne']
            field_simp [hq_pos.ne', hpi_pos.ne']
          let G : ℝ := law a w * A_w ^ (q₁ - 1)
          let H : ℝ := law a w * B_aw ^ ((1 / 3 : ℝ))
          have hy := sliceLp_rpow_weighted_young (u := G) (v := H) (α := α)
            (mul_nonneg hlaw_pos.le (Real.rpow_nonneg hA_pos.le _))
            (mul_nonneg hlaw_pos.le (Real.rpow_nonneg hB_pos.le _)) hα0 hα1
          have hG_pow : G ^ α = law a w ^ α * A_w ^ (p - 1) := by
            dsimp [G]
            rw [Real.mul_rpow hlaw_pos.le (Real.rpow_nonneg hA_pos.le _), ← Real.rpow_mul hA_pos.le]
            congr 2; dsimp [p, α]; field_simp [hden.ne']; ring
          have hH_pow : H ^ (1 - α) = law a w ^ (1 - α) * B_aw ^ (p - 1) := by
            dsimp [H]
            rw [Real.mul_rpow hlaw_pos.le (Real.rpow_nonneg hB_pos.le _), ← Real.rpow_mul hB_pos.le]
            congr 2; dsimp [p]; rw [h1α_eq]; field_simp [hden.ne']; ring
          have hlaw_add : law a w ^ α * law a w ^ (1 - α) = law a w := by
            rw [← Real.rpow_add hlaw_pos, show α + (1 - α) = 1 by ring, Real.rpow_one]
          exact le_trans (le_of_eq (by
            calc law a w * (modularSliceDensity s a w) ^ (p - 1)
                = (law a w ^ α * law a w ^ (1 - α)) * (A_w ^ (p - 1) * B_aw ^ (p - 1)) := by
                  rw [hlaw_add, hf_eq, Real.mul_rpow hA_pos.le hB_pos.le]
              _ = (law a w ^ α * A_w ^ (p - 1)) * (law a w ^ (1 - α) * B_aw ^ (p - 1)) := by ring
              _ = G ^ α * H ^ (1 - α) := by rw [← hG_pow, ← hH_pow])) hy
    have hstat_part :
        ∑ a ∈ F, ∑ w : ZMod (3 ^ s), law a w * ((3 : ℝ) ^ s * syrSlicePi s F law w) ^ (q₁ - 1) ≤
          C_stat := by
      have hcomm :
          ∑ a ∈ F, ∑ w : ZMod (3 ^ s), law a w * ((3 : ℝ) ^ s * syrSlicePi s F law w) ^ (q₁ - 1) =
            (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * syrSlicePi s F law w) ^ q₁ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.sum_mul]
        change syrSlicePi s F law w * ((3 : ℝ) ^ s * syrSlicePi s F law w) ^ (q₁ - 1) =
          (1 / (3 : ℝ) ^ s) * ((3 : ℝ) ^ s * syrSlicePi s F law w) ^ q₁
        by_cases hpi0 : syrSlicePi s F law w = 0
        · simp [hpi0, Real.zero_rpow (by linarith : q₁ ≠ 0)]
        · have hpi_pos : 0 < syrSlicePi s F law w := lt_of_le_of_ne (hpi_nn w) (Ne.symm hpi0)
          have hpow : ((3 : ℝ) ^ s * syrSlicePi s F law w) ^ q₁ =
              ((3 : ℝ) ^ s * syrSlicePi s F law w) * ((3 : ℝ) ^ s * syrSlicePi s F law w) ^ (q₁ - 1) := by
            conv_lhs => rw [show q₁ = 1 + (q₁ - 1) by ring, Real.rpow_add (mul_pos h3s_pos hpi_pos), Real.rpow_one]
          rw [hpow]; field_simp [h3s_pos.ne']
      rw [hcomm]
      have hle_stat : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * syrSlicePi s F law w) ^ q₁ ≤
          (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ q₁ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
        exact Real.rpow_le_rpow (mul_nonneg h3s_pos.le (hpi_nn w))
          (mul_le_mul_of_nonneg_left (sliceLp_syrSlicePi_le_stationary s hs w) h3s_pos.le) (by linarith)
      exact hle_stat.trans (h_stat s hs)
    have hratio_part := h_ratio s hs
    calc ∑ a ∈ F, syrSliceQ s F law a * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p)
        = ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
            if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
            else law a w * (modularSliceDensity s a w) ^ (p - 1) := Finset.sum_congr rfl hrow_eq
      _ ≤ ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
            (α * (law a w * ((3 : ℝ) ^ s * syrSlicePi s F law w) ^ (q₁ - 1)) +
              (1 - α) * (if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
                else law a w * (law a w / (syrSliceQ s F law a * syrSlicePi s F law w)) ^ ((1 / 3 : ℝ)))) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun w _ => hpt_split a ha w
      _ = α * (∑ a ∈ F, ∑ w : ZMod (3 ^ s), law a w * ((3 : ℝ) ^ s * syrSlicePi s F law w) ^ (q₁ - 1)) +
            (1 - α) * (∑ a ∈ F, ∑ w : ZMod (3 ^ s),
              if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
              else law a w * (law a w / (syrSliceQ s F law a * syrSlicePi s F law w)) ^ ((1 / 3 : ℝ))) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ α * C_stat + (1 - α) * C_ratio := by nlinarith
      _ ≤ C_stat + C_ratio := by nlinarith
  let C_Green_p : ℝ := 12 * (30000 : ℝ) ^ (p - 1) * C_slice
  have hGreen_lp : ∀ K : ℕ, 2000 ≤ K →
      syrGreenLpMoment K (2 ^ (K + 1) - 1) (preExhaustionGoodSeeds K) (preExhaustionWindow K) p ≤
        C_Green_p := by
    intro K hK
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
        (syrGreenRN K N A W y) ^ p ≤
          (30000 : ℝ) ^ (p - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
            driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p := by
      intro y hy
      have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
      have hg_nn : 0 ≤ syrGreenRN K N A W y := by unfold syrGreenRN; split_ifs <;> positivity
      have hg_le := preOrlicz_syrGreenRN_le_drift_sum hK hy1
      let idxSet := W.sigma canonicalDriftSlice
      have hω_nn : ∀ p_sa ∈ idxSet, 0 ≤ driftWeight K p_sa.1 p_sa.2 y := by
        intro p_sa _; unfold driftWeight; split_ifs
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        · exact le_rfl
      have hω_sum : ∑ p_sa ∈ idxSet, driftWeight K p_sa.1 p_sa.2 y ≤ 30000 := by
        rw [Finset.sum_sigma]; exact drift_weight_sum_uniform_bound K y hK
      have hf_nn : ∀ p_sa ∈ idxSet, 0 ≤ modularSliceDensity p_sa.1 p_sa.2 (y : ZMod (3 ^ p_sa.1)) := by
        intro p_sa _; unfold modularSliceDensity; dsimp; split_ifs
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      have hpow1 : (syrGreenRN K N A W y) ^ p ≤
          (∑ p_sa ∈ idxSet, driftWeight K p_sa.1 p_sa.2 y *
            modularSliceDensity p_sa.1 p_sa.2 (y : ZMod (3 ^ p_sa.1))) ^ p := by
        rw [Finset.sum_sigma]; exact Real.rpow_le_rpow hg_nn hg_le (by linarith)
      exact hpow1.trans ((sliceLp_rpow_omega_jensen idxSet (fun p_sa => driftWeight K p_sa.1 p_sa.2 y)
        (fun p_sa => modularSliceDensity p_sa.1 p_sa.2 (y : ZMod (3 ^ p_sa.1)))
        30000 p (by norm_num) hp_gt1.le hω_nn hω_sum hf_nn).trans_eq
        (by rw [Finset.sum_sigma]))
    unfold syrGreenLpMoment
    have hswap1 :
        ∑ y ∈ Finset.Icc 1 N, (syrGreenRN K N A W y) ^ p / ((y : ℝ) * logNorm N) ≤
          (30000 : ℝ) ^ (p - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
            ∑ y ∈ Finset.Icc 1 N,
              (driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
                ((y : ℝ) * logNorm N) := by
      have h1 : ∑ y ∈ Finset.Icc 1 N, (syrGreenRN K N A W y) ^ p / ((y : ℝ) * logNorm N) ≤
          ∑ y ∈ Finset.Icc 1 N,
            ((30000 : ℝ) ^ (p - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
              ((y : ℝ) * logNorm N) :=
        Finset.sum_le_sum fun y hy =>
          div_le_div_of_nonneg_right (hpt_y y hy)
            (mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hy).1) hLN_pos).le
      have h2 : ∑ y ∈ Finset.Icc 1 N,
            ((30000 : ℝ) ^ (p - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
              ((y : ℝ) * logNorm N) =
          (30000 : ℝ) ^ (p - 1) * ∑ y ∈ Finset.Icc 1 N,
            (∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
              ((y : ℝ) * logNorm N) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      have h3 : ∑ y ∈ Finset.Icc 1 N,
            (∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
              ((y : ℝ) * logNorm N) =
          ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
              ((y : ℝ) * logNorm N) := by
        have hdist : ∀ y : ℕ,
            (∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
              ((y : ℝ) * logNorm N) =
            ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              (driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
              ((y : ℝ) * logNorm N) := fun y => by simp_rw [Finset.sum_div]
        rw [Finset.sum_congr rfl fun y _ => hdist y, Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
      exact h1.trans_eq (h2.trans (congrArg _ h3))
    refine hswap1.trans ?_
    have hK_not : ¬ K < 2000 := by omega
    have hs_bound : ∀ s ∈ W,
        (∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
            ((y : ℝ) * logNorm N)) ≤ (12 / (W.card : ℝ)) * C_slice := by
      intro s hs
      have hs_mem := hs
      simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
      have hs1 : 1 ≤ s := by omega
      have := neZero_three_pow s
      let F := canonicalDriftSlice s
      let law := syrTupleJointLaw s (3 * s + 1)
      have ha_bound : ∀ a ∈ F,
          (∑ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
              ((y : ℝ) * logNorm N)) ≤
          (12 / (W.card : ℝ)) * syrSliceQ s F law a *
            ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p) := by
        intro a _
        let g_val : ZMod (3 ^ s) → ℝ := fun w => (modularSliceDensity s a w) ^ p
        have hg_nn : ∀ w, 0 ≤ g_val w := fun w => by
          dsimp [g_val]; unfold modularSliceDensity; dsimp; split_ifs
          · exact Real.rpow_nonneg le_rfl _
          · exact Real.rpow_nonneg (div_nonneg (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity))
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)) _
        have hfilt_eq :
            ∑ y ∈ Finset.Icc 1 N, (driftWeight K s a y * g_val (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) =
              (4 / (W.card : ℝ)) * syrSliceQ s F law a *
                ∑ y ∈ (Finset.Icc 1 N).filter (inHarmonicBin K s a),
                  g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ)) := by
          have hterm : ∀ y ∈ Finset.Icc 1 N,
              (driftWeight K s a y * g_val (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) =
                if inHarmonicBin K s a y then
                  (4 / (W.card : ℝ)) * syrSliceQ s F law a * (g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ)))
                else 0 := by
            intro y _; unfold driftWeight; split_ifs with hbin
            · rw [show 2 ^ (K + 1) - 1 = N from rfl, show preExhaustionWindow K = W from rfl]
              dsimp only [F, law]; field_simp [hLN_pos.ne', hW_pos.ne']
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
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => ?_
            rw [(Finset.mem_filter.mp hy).2.2]
          rw [hconst, mul_comm (3 / (3 : ℝ) ^ s) (g_val w)]
          exact mul_le_mul_of_nonneg_left (preOrlicz_mod_three_pow_harmonic_le K s a N w) (hg_nn w)
        have hq_nn : 0 ≤ syrSliceQ s F law a :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        calc (4 / (W.card : ℝ)) * syrSliceQ s F law a *
              ∑ y ∈ (Finset.Icc 1 N).filter (inHarmonicBin K s a),
                g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ))
            ≤ (4 / (W.card : ℝ)) * syrSliceQ s F law a *
                ((3 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_val w) :=
              mul_le_mul_of_nonneg_left hw_sum (by positivity)
          _ = (12 / (W.card : ℝ)) * syrSliceQ s F law a *
                ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_val w) := by ring
      calc ∑ a ∈ F, ∑ y ∈ Finset.Icc 1 N,
              (driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
                ((y : ℝ) * logNorm N)
          ≤ ∑ a ∈ F, (12 / (W.card : ℝ)) * syrSliceQ s F law a *
              ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p) :=
            Finset.sum_le_sum ha_bound
        _ = (12 / (W.card : ℝ)) * ∑ a ∈ F, syrSliceQ s F law a *
              ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (12 / (W.card : ℝ)) * C_slice :=
            mul_le_mul_of_nonneg_left (hslice_lp s hs1) (by positivity)
    calc (30000 : ℝ) ^ (p - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
            ∑ y ∈ Finset.Icc 1 N,
              (driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
                ((y : ℝ) * logNorm N)
        ≤ (30000 : ℝ) ^ (p - 1) * ∑ _s ∈ W, (12 / (W.card : ℝ)) * C_slice :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hs_bound) (by positivity)
      _ = (30000 : ℝ) ^ (p - 1) * ((W.card : ℝ) * ((12 / (W.card : ℝ)) * C_slice)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = C_Green_p := by dsimp [C_Green_p]; field_simp [hW_pos.ne']
  have hodd_poly := greenLp_quant_odd_shell_transfer_of_green_lp p C_Green_p hp_gt1 (by positivity) hGreen_lp
  refine ⟨hp_gt1, hp_lt43, C_Green_p, by positivity, hGreen_lp,
    fun g hg K v hv1 hKv δ hδ hlog_all => ?_⟩
  have hp_pos : 0 < p := lt_trans zero_lt_one hp_gt1
  have h1p : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_one hp_pos]; exact hp_gt1.le
  exact odd_shell_transfer_to_full_dyadic_shell g hg K v hv1 hKv
    ((C_Green_p + 1) * δ ^ (1 - 1 / p)) (by positivity)
    (fun a ha => hodd_poly g hg (K - a) (by omega) δ hδ (hlog_all a ha))

end
end PostTaoBridge.GreenLpPolynomialBridge

/- APAF Bioinformatics | GreenLpPolynomialBridge.lean | Approved | 2026-12-09 -/
