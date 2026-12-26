/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.OddCGreenSuperOrliczBoundBase
import PostTaoBridge.OddCFirstPassageStabilizationMainCore

/-!
# Odd-`c` Super-Orlicz Log-to-Shell Transfer & Natural-Density-`1` Closure (`PT #254`)

Closes Track `1A-iii` for every odd `c : ℕ` with `c % 2 = 1` and `c % 3 ≠ 0` under
`AllLevelTwistedFourierDecay` alone (zero extra hypotheses, `collatz_conjecture_closed = false`):
1. `odd_c_quantitative_super_orlicz_full_dyadic_shell_transfer_bound`: explicit
   `O_r((log(1 + (√δ)⁻¹))^(-r)) + √δ` full dyadic-shell transfer for every `r ≥ 1` and every
   arbitrary `f : ℕ → ℝ` above `oddCPreExhaustionFloor c + v ≤ K`.
2. `odd_c_log_density_zero_implies_dyadic_shell_decay`: discharges `hshell_transfer` in
   `odd_c_conditional_nat_density_one_closure_core` from `AllLevelTwistedFourierDecay` alone.
3. `odd_c_tao_nat_density_one_closure_core`: combines `PT #253`
   (`SyracuseFirstPassageStabilizationC c ∧ TaoTheorem13HarmonicC c`) with `HasDyadicShellDecay`,
   `HasNaturalDensityZero`, and `HasNatDensityOne` for every diverging `f : ℕ → ℝ`, plus explicit
   compatibility with the `3x + 5` trap witnesses `{1, 19, 23}`.
-/

namespace PostTaoBridge.OddCSuperOrliczNaturalDensityCore

open Real
open scoped BigOperators Classical
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.PreExhaustionOrliczShellBridge
open PostTaoBridge.UnifiedSyracuseFrontierBridge
open PostTaoBridge.SuperOrliczStationaryBound
open PostTaoBridge.SuperOrliczNaturalDensity
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCFirstPassageStabilizationMainCore
open PostTaoBridge.OddCPreExhaustionGreenBase
open PostTaoBridge.OddCGreenSuperOrliczBoundBase

noncomputable section

/-! ## 2. Quantitative Odd-`c` Super-Orlicz Full Dyadic-Shell Transfer -/

private lemma oddC_syrGreenUITailC_le_superOrlicz_div
    (c r K N : ℕ) (hN : 1 ≤ N) (A W : Finset ℕ) (M : ℝ) (hM : 0 < M) :
    syrGreenUITailC c K N A W M ≤
      syrGreenSuperOrliczMomentC c r K N A W / (Real.log (1 + M)) ^ r := by
  have hlogM_pos : 0 < Real.log (1 + M) := Real.log_pos (by linarith)
  have hlogM_r_pos : 0 < (Real.log (1 + M)) ^ r := pow_pos hlogM_pos r
  have hlogN_pos : 0 < logNorm N := oddC_logNorm_pos N hN
  rw [le_div_iff₀ hlogM_r_pos]
  unfold syrGreenUITailC syrGreenSuperOrliczMomentC
  rw [Finset.sum_mul]
  calc ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRNC c K N A W y),
          (syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N)) * (Real.log (1 + M)) ^ r
      ≤ ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRNC c K N A W y),
          superOrliczPsi r (syrGreenRNC c K N A W y) / ((y : ℝ) * logNorm N) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hy_mem := Finset.mem_filter.mp hy
        have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy_mem.1).1
        have hden_pos : 0 < (y : ℝ) * logNorm N := mul_pos (Nat.cast_pos.mpr hy1) hlogN_pos
        have hrn_gt : M < syrGreenRNC c K N A W y := hy_mem.2
        have hlog_le : Real.log (1 + M) ≤ Real.log (1 + syrGreenRNC c K N A W y) :=
          Real.log_le_log (by linarith) (by linarith)
        have hpow_le : (Real.log (1 + M)) ^ r ≤ (Real.log (1 + syrGreenRNC c K N A W y)) ^ r :=
          pow_le_pow_left₀ hlogM_pos.le hlog_le r
        have hnum : syrGreenRNC c K N A W y * (Real.log (1 + M)) ^ r ≤
            superOrliczPsi r (syrGreenRNC c K N A W y) := by
          unfold superOrliczPsi
          exact mul_le_mul_of_nonneg_left hpow_le (oddC_syrGreenRNC_nonneg c K N A W y)
        calc (syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N)) * (Real.log (1 + M)) ^ r
            = (syrGreenRNC c K N A W y * (Real.log (1 + M)) ^ r) / ((y : ℝ) * logNorm N) := by ring
          _ ≤ superOrliczPsi r (syrGreenRNC c K N A W y) / ((y : ℝ) * logNorm N) :=
              div_le_div_of_nonneg_right hnum hden_pos.le
    _ ≤ ∑ y ∈ Finset.Icc 1 N, superOrliczPsi r (syrGreenRNC c K N A W y) / ((y : ℝ) * logNorm N) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => ?_
        have hnn := oddC_syrGreenRNC_nonneg c K N A W y
        have hpsi_nn : 0 ≤ superOrliczPsi r (syrGreenRNC c K N A W y) := by
          unfold superOrliczPsi
          exact mul_nonneg hnn (pow_nonneg (Real.log_nonneg (by linarith)) r)
        exact div_nonneg hpsi_nn (by positivity)

private lemma oddC_sum_ico_two_pow (w K : ℕ) (hw : w ≤ K) :
    ∑ a ∈ Finset.Ico w (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - w) := by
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
    rw [hsum_eq]
    have hg1 := hgeom (K - w)
    rw [pow_succ'] at hg1
    omega
  exact_mod_cast hnat

private lemma oddC_collatzExceptionalSetC_subset_monoNatEnvelope (c : ℕ) (f : ℕ → ℝ) :
    OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f ⊆
      OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f) := by
  rw [collatzExceptionalSetC_natCast_eq c f, collatzExceptionalSetC_natCast_eq c (monoNatEnvelope f)]
  intro n hn
  rcases hn with ⟨hn1, hfn_lt⟩
  refine ⟨hn1, ?_⟩
  let S : Set ℕ := {b : ℕ | ∃ k ≥ n, Nat.floor (max 0 (f k)) = b}
  unfold monoNatEnvelope
  have hle_self : sInf S ≤ Nat.floor (max 0 (f n)) := Nat.sInf_le ⟨n, le_rfl, rfl⟩
  have hle_R : ((sInf S : ℕ) : ℝ) ≤ (Nat.floor (max 0 (f n)) : ℝ) := by exact_mod_cast hle_self
  have hfl_le : (Nat.floor (max 0 (f n)) : ℝ) ≤ max 0 (f n) :=
    Nat.floor_le (le_max_left 0 (f n))
  have hmin_ge1 : (1 : ℝ) ≤ (collatzOrbitMinC c n : ℝ) := by
    have hne_orb : (Set.range (fun t : ℕ => (collatzShortcutC c)^[t] n)).Nonempty := ⟨n, 0, rfl⟩
    obtain ⟨t₀, ht₀⟩ : collatzOrbitMinC c n ∈ Set.range (fun t : ℕ => (collatzShortcutC c)^[t] n) :=
      Nat.sInf_mem hne_orb
    have hpos : ∀ (t m : ℕ), 1 ≤ m → 1 ≤ (collatzShortcutC c)^[t] m := by
      intro t; induction t with
      | zero => intro m hm; simpa using hm
      | succ u ih =>
        intro m hm
        rw [Function.iterate_succ_apply]
        have hst : 1 ≤ collatzShortcutC c m := by unfold collatzShortcutC; split_ifs <;> omega
        exact ih (collatzShortcutC c m) hst
    have h1 : 1 ≤ collatzOrbitMinC c n := ht₀ ▸ hpos t₀ n hn1
    exact_mod_cast h1
  rcases le_or_gt (f n) 0 with hneg | hpos_f
  · have hm0 : max 0 (f n) = 0 := max_eq_left hneg
    linarith
  · have hm_f : max 0 (f n) = f n := max_eq_right hpos_f.le
    linarith

/-- Odd-`c` `v₂`-fibre lift from odd dyadic shells to the full dyadic shell `[2^K, 2^(K+1))`. -/
theorem oddC_shell_transfer_to_full_dyadic_shell (c : ℕ)
    (g : ℕ → ℝ) (hg : Monotone g) (K v : ℕ) (_hv1 : 1 ≤ v) (hKv : 2000 + v ≤ K)
    (R : ℝ) (hR : 0 ≤ R)
    (hodd : ∀ a < v,
      (((oddDyadicShell (K - a + 1)).filter
        (· ∈ OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g)).card : ℝ) /
        (2 : ℝ) ^ (K - a) ≤
        ((K - a : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ ((K - a) / 2000) + R) :
    dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g) K ≤
      2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) + R) + 2 / (2 : ℝ) ^ v := by
  let E := OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g
  have hE_eq : E = OddCFixedFloorCheckpointCore.collatzExceptionalSetC c g :=
    collatzExceptionalSetC_natCast_eq c g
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
      have hnE : n ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC c g := hE_eq ▸ hn_gt
      have hmin_le : collatzOrbitMinC c n ≤ collatzOrbitMinC c (n / 2 ^ a) := by
        have h := collatzOrbitMinC_pow2_mul_le c a (n / 2 ^ a); rwa [hn_eq] at h
      have hmin_R : (collatzOrbitMinC c n : ℝ) ≤ (collatzOrbitMinC c (n / 2 ^ a) : ℝ) := by
        exact_mod_cast hmin_le
      have huE : n / 2 ^ a ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC c g :=
        ⟨hu_pos, by linarith [hg (Nat.div_le_self n (2 ^ a)), hnE.2]⟩
      rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
      exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hE_eq.symm ▸ huE⟩
    have hcard_le : ((fiber a).card : ℝ) ≤ (((oddDyadicShell (K - a + 1)).filter (· ∈ E)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (hfib_inj a)
    have hrem_mono : ((K - a : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ ((K - a) / 2000) ≤
        (K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) := by
      have hsq : ((K - a : ℕ) : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show K - a ≤ K by omega)) 2
      have hden : (2 : ℝ) ^ ((K - v) / 2000) ≤ (2 : ℝ) ^ ((K - a) / 2000) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact div_le_div₀ (by positivity) hsq (by positivity) hden
    have hstep := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (K - a))).mp
      ((hodd a ha).trans (add_le_add hrem_mono le_rfl))
    exact hcard_le.trans hstep
  have hfib_bad : ∀ a ≤ K, ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
    intro a ha
    have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) := by
      intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn.1.1.1
      have hdvd : 2 ^ a ∣ n := by rw [← hn.2]; exact two_pow_v2_dvd hn_pos
      have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd
      have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha]
      have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
      exact Finset.mem_Ico.mpr
        ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn.1.1.1) (by positivity),
          Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn.1.1.2)⟩
    have hc := Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (hfib_inj a)
    have hIco : (Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1))).card = 2 ^ (K - a) := by
      rw [Nat.card_Ico, pow_succ']; omega
    exact_mod_cast (hc.trans_eq hIco)
  have hcard_tot : ((dyadicShell E K).card : ℝ) ≤
      (∑ a ∈ Finset.range v, B * (2 : ℝ) ^ (K - a)) +
        ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) := by
    have h1 : (dyadicShell E K).card ≤ ∑ a ∈ Finset.range (K + 1), (fiber a).card := by
      rw [hpart]; exact Finset.card_biUnion_le
    have h1R : ((dyadicShell E K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by
      exact_mod_cast h1
    have hspl : Finset.range (K + 1) = Finset.range v ∪ Finset.Ico v (K + 1) := by
      ext a; simp; omega
    have hdisj : Disjoint (Finset.range v) (Finset.Ico v (K + 1)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hspl, Finset.sum_union hdisj] at h1R
    refine h1R.trans (add_le_add ?_ ?_)
    · exact Finset.sum_le_sum fun a ha => hfib_good a (Finset.mem_range.mp ha)
    · exact Finset.sum_le_sum fun a ha => hfib_bad a (by rw [Finset.mem_Ico] at ha; omega)
  have hsum1 : ∑ a ∈ Finset.range v, B * (2 : ℝ) ^ (K - a) ≤ 2 * B * (2 : ℝ) ^ K := by
    rw [← Finset.mul_sum]
    have hsub : Finset.range v ⊆ Finset.Ico 0 (K + 1) := fun a ha => by
      rw [Finset.mem_range] at ha; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (oddC_sum_ico_two_pow 0 K (Nat.zero_le K))
    rw [Nat.sub_zero] at hle
    have hB_nn : 0 ≤ B := by positivity
    calc B * ∑ a ∈ Finset.range v, (2 : ℝ) ^ (K - a)
        ≤ B * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hle hB_nn
      _ = 2 * B * (2 : ℝ) ^ K := by ring
  have hsum2 : ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤ (2 / (2 : ℝ) ^ v) * (2 : ℝ) ^ K := by
    calc ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a)
        ≤ 2 * (2 : ℝ) ^ (K - v) := oddC_sum_ico_two_pow v K (by omega)
      _ = (2 / (2 : ℝ) ^ v) * (2 : ℝ) ^ K := by
          have hpow : (2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v = (2 : ℝ) ^ K := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          field_simp [show (2 : ℝ) ^ v ≠ 0 by positivity]
          linarith
  unfold dyadicShellDensity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
  calc ((dyadicShell E K).card : ℝ)
      ≤ 2 * B * (2 : ℝ) ^ K + (2 / (2 : ℝ) ^ v) * (2 : ℝ) ^ K := hcard_tot.trans (add_le_add hsum1 hsum2)
    _ = (2 * B + 2 / (2 : ℝ) ^ v) * (2 : ℝ) ^ K := by ring

/-- Quantitative odd-`c` Super-Orlicz full dyadic-shell transfer for every `r ≥ 1`, every odd
`c` with `3 ∤ c`, and every `f : ℕ → ℝ` (with `C_Green_r` independent of `c`). -/
theorem odd_c_quantitative_super_orlicz_full_dyadic_shell_transfer_bound
    (hdec_all : AllLevelTwistedFourierDecay) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_Green_r : ℝ, 0 < C_Green_r ∧
      ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        (∀ (g : ℕ → ℝ), Monotone g →
          ∀ (K v : ℕ), 1 ≤ v → oddCPreExhaustionFloor c + v ≤ K →
            ∀ (δ : ℝ), 0 < δ →
              (∀ a < v,
                logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g)
                  (2 ^ (K - a + 1) - 1) ≤ δ) →
              dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g) K ≤
                2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
                  C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ) +
                  2 / (2 : ℝ) ^ v) ∧
        (∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → oddCPreExhaustionFloor c + v ≤ K →
          ∀ (δ : ℝ), 0 < δ →
            (∀ a < v,
              logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f))
                (2 ^ (K - a + 1) - 1) ≤ δ) →
            dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
              2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
                C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ) +
                2 / (2 : ℝ) ^ v) := by
  obtain ⟨C_Green_r, hCg_pos, hCg⟩ := odd_c_green_super_orlicz_uniform_bound hdec_all r hr
  refine ⟨C_Green_r, hCg_pos, fun {c} hc_odd hc3 => ?_⟩
  have hodd_bd : ∀ (g : ℕ → ℝ), Monotone g →
      ∀ (K : ℕ), oddCPreExhaustionFloor c ≤ K → ∀ (δ : ℝ), 0 < δ →
        logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g)
          (2 ^ (K + 1) - 1) ≤ δ →
        (((oddDyadicShell (K + 1)).filter
          (· ∈ OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g)).card : ℝ) /
          (2 : ℝ) ^ K ≤
          (K : ℝ) ^ 2 / (2 : ℝ) ^ (K / 2000) +
            (C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ) := by
    intro g hg K hK δ hδ hlog_le
    have hK2000 : 2000 ≤ K := le_trans (le_max_left _ _) hK
    obtain ⟨hW_ne, hA_sub, hA_noninc⟩ := preExhaustionGoodSeedsC_invariants (c := c) hK
    let M : ℝ := (Real.sqrt δ)⁻¹
    have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hM_pos : 0 < M := inv_pos.mpr hsqrt_pos
    have htaub := oddC_green_odd_shell_tauberian_bound hc_odd g hg K (by omega)
      (preExhaustionGoodSeedsC c K) (preExhaustionWindow K) hW_ne hA_sub hA_noninc M hM_pos
    have hM_log : M * logDensityAt
        (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g) (2 ^ (K + 1) - 1) ≤
        Real.sqrt δ := by
      have hM_mul : M * δ = Real.sqrt δ := by
        dsimp [M]
        calc (Real.sqrt δ)⁻¹ * δ = (Real.sqrt δ)⁻¹ * (Real.sqrt δ * Real.sqrt δ) := by
              rw [Real.mul_self_sqrt hδ.le]
          _ = Real.sqrt δ := by field_simp [hsqrt_pos.ne']
      exact (mul_le_mul_of_nonneg_left hlog_le hM_pos.le).trans_eq hM_mul
    have hN1 : 1 ≤ 2 ^ (K + 1) - 1 := by
      have h2K : 2 ≤ 2 ^ (K + 1) := by
        simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ K + 1 by omega)
      omega
    have hlogM_pos : 0 < Real.log (1 + (Real.sqrt δ)⁻¹) := Real.log_pos (by linarith)
    have hui_le : syrGreenUITailC c K (2 ^ (K + 1) - 1)
        (preExhaustionGoodSeedsC c K) (preExhaustionWindow K) M ≤
        C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r := by
      have ht := oddC_syrGreenUITailC_le_superOrlicz_div c r K (2 ^ (K + 1) - 1) hN1
        (preExhaustionGoodSeedsC c K) (preExhaustionWindow K) M hM_pos
      exact ht.trans (div_le_div_of_nonneg_right (hCg hc_odd hc3 K hK) (pow_nonneg hlogM_pos.le r))
    have hrem := preExhaustion_shell_remainder_exp_bound_c hc_odd hK2000
    linarith
  have hmono_bd : ∀ (g : ℕ → ℝ), Monotone g →
      ∀ (K v : ℕ), 1 ≤ v → oddCPreExhaustionFloor c + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v,
            logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g)
              (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ) +
              2 / (2 : ℝ) ^ v := by
    intro g hg K v hv1 hKv δ hδ hlog_all
    have h2000v : 2000 + v ≤ K := by
      have := le_max_left 2000 (8 * c); unfold oddCPreExhaustionFloor at hKv; omega
    have hlogM_pos : 0 < Real.log (1 + (Real.sqrt δ)⁻¹) :=
      Real.log_pos (by linarith [inv_pos.mpr (Real.sqrt_pos.mpr hδ)])
    have hR_nn : 0 ≤ C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ := by positivity
    simpa [add_assoc] using oddC_shell_transfer_to_full_dyadic_shell c g hg K v hv1 h2000v
      (C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ) hR_nn
      (fun a ha => by
        simpa [add_assoc] using hodd_bd g hg (K - a) (by omega) δ hδ (hlog_all a ha))
  refine ⟨hmono_bd, fun f K v hv1 hKv δ hδ hlog_all => ?_⟩
  obtain ⟨hmono_env, _, _⟩ := monoNatEnvelope_monotone_and_exceptional_subset f
  have hsub_env := oddC_collatzExceptionalSetC_subset_monoNatEnvelope c f
  have hsub_shell : dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
      dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f)) K := by
    unfold dyadicShellDensity dyadicShell
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hsub_env hx.2⟩
  exact hsub_shell.trans (hmono_bd (monoNatEnvelope f) hmono_env K v hv1 hKv δ hδ hlog_all)

/-! ## 3. Full Odd-`c` Natural-Density-`1` Closure & `3x + 5` Trap Compatibility -/

private lemma oddC_sq_div_two_pow_tendsto_zero (v : ℕ) :
    Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000))
      Filter.atTop (nhds 0) := by
  have hcube : ∀ n : ℕ, n ^ 3 < 2 ^ (n + 10) := by
    intro n; induction n with
    | zero => decide
    | succ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> decide
      · have hle : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
          have : 3 * n + 1 ≤ n ^ 2 := by nlinarith
          have : 4 * n ^ 2 ≤ n ^ 3 := by nlinarith
          nlinarith
        calc (n + 1) ^ 3 ≤ 2 * n ^ 3 := hle
          _ < 2 * 2 ^ (n + 10) := Nat.mul_lt_mul_of_pos_left ih (by decide)
          _ = 2 ^ (n + 1 + 10) := by rw [← pow_succ', show n + 10 + 1 = n + 1 + 10 by omega]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C_num : ℝ := (2 : ℝ) ^ 10 * (4000 : ℝ) ^ 3
  set K_cut : ℕ := max (2 * v + 4000) (Nat.ceil (C_num / ε) + 1)
  refine ⟨K_cut, fun K hK => ?_⟩
  have hK_big : 2 * v + 4000 ≤ K := le_trans (le_max_left _ _) hK
  have hK_eps : Nat.ceil (C_num / ε) + 1 ≤ K := le_trans (le_max_right _ _) hK
  set n : ℕ := (K - v) / 2000
  have hn_pos : 2 ≤ n := by dsimp [n]; omega
  have hK_le : (K : ℝ) ≤ 4000 * (n : ℝ) := by
    have : K ≤ 4000 * n := by
      have : K ≤ 2 * (K - v) := by omega
      dsimp [n]; omega
    exact_mod_cast this
  have hcube_r : (n : ℝ) ^ 3 < (2 : ℝ) ^ 10 * (2 : ℝ) ^ n := by
    have hc := hcube n; rw [Nat.add_comm n 10, pow_add] at hc; exact_mod_cast hc
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hbound : (K : ℝ) ^ 2 / (2 : ℝ) ^ n ≤ C_num / (K : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hK_pos]
    calc (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 := by ring
      _ ≤ (4000 * (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hK_le 3
      _ = (4000 : ℝ) ^ 3 * (n : ℝ) ^ 3 := by ring
      _ ≤ (4000 : ℝ) ^ 3 * ((2 : ℝ) ^ 10 * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hcube_r.le (by positivity)
      _ = C_num * (2 : ℝ) ^ n := by dsimp [C_num]; ring
  have hlt_eps : C_num / (K : ℝ) < ε := by
    have hK_gt : C_num / ε < (K : ℝ) := by
      calc C_num / ε ≤ (Nat.ceil (C_num / ε) : ℝ) := Nat.le_ceil _
        _ < (K : ℝ) := by exact_mod_cast (show Nat.ceil (C_num / ε) < K by omega)
    rw [div_lt_iff₀ hK_pos]
    have := (div_lt_iff₀ hε).mp hK_gt
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hbound.trans_lt hlt_eps

/-- Discharges `hshell_transfer` in `odd_c_conditional_nat_density_one_closure_core` from
`AllLevelTwistedFourierDecay` alone for every odd `c : ℕ` with `c % 3 ≠ 0`. -/
theorem odd_c_log_density_zero_implies_dyadic_shell_decay
    (hdec_all : AllLevelTwistedFourierDecay)
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (htao_c : TaoTheorem13HarmonicC (c : ℤ))
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasDyadicShellDecay (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) := by
  obtain ⟨C_Green, hCg_pos, hbd⟩ :=
    odd_c_quantitative_super_orlicz_full_dyadic_shell_transfer_bound hdec_all 1 le_rfl
  have hf_env : Filter.Tendsto (monoNatEnvelope f) Filter.atTop Filter.atTop :=
    (monoNatEnvelope_monotone_and_exceptional_subset f).2.2 hf
  have hlog0 : HasLogDensityZero
      (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f)) :=
    htao_c (monoNatEnvelope f) hf_env
  unfold HasDyadicShellDecay
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v₀, hv0⟩ : ∃ v₀ : ℕ, 2 / (2 : ℝ) ^ v₀ < ε / 4 := by
    have hpow : Filter.Tendsto (fun v : ℕ => (2 : ℝ) / (2 : ℝ) ^ v) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun v : ℕ => ((1 / 2 : ℝ) ^ v) * 2) Filter.atTop (nhds (0 * 2)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const 2
      rw [zero_mul] at h1
      refine h1.congr fun v => by rw [one_div, inv_pow]; ring
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨v₀, hv₀⟩ := hpow (ε / 4) (by linarith)
    refine ⟨v₀, ?_⟩
    have := hv₀ v₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  set v : ℕ := max 1 v₀
  have hv1 : 1 ≤ v := le_max_left 1 v₀
  have hv_tail : 2 / (2 : ℝ) ^ v < ε / 4 := by
    have hle : (2 : ℝ) / (2 : ℝ) ^ v ≤ 2 / (2 : ℝ) ^ v₀ :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (le_max_right 1 v₀))
    exact hle.trans_lt hv0
  let s : ℝ := min (ε / 16) ((Real.exp (16 * C_Green / ε + 1))⁻¹)
  have hs_pos : 0 < s := lt_min (by linarith) (inv_pos.mpr (Real.exp_pos _))
  let δ : ℝ := s ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos hs_pos
  have hsqrt_δ : Real.sqrt δ = s := Real.sqrt_sq hs_pos.le
  have hsqrt_lt : Real.sqrt δ < ε / 8 := by
    rw [hsqrt_δ]
    have : s ≤ ε / 16 := min_le_left _ _
    linarith
  have horl_lt : C_Green / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ 1 < ε / 16 := by
    rw [pow_one, hsqrt_δ]
    have hinv_ge : Real.exp (16 * C_Green / ε + 1) ≤ s⁻¹ := by
      have hs_le : s ≤ (Real.exp (16 * C_Green / ε + 1))⁻¹ := min_le_right _ _
      exact (le_inv_comm₀ (Real.exp_pos _) hs_pos).mpr hs_le
    have hlog_gt : 16 * C_Green / ε < Real.log (1 + s⁻¹) := by
      have h1 : Real.exp (16 * C_Green / ε + 1) < 1 + s⁻¹ := by linarith
      have h2 := Real.log_lt_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      linarith
    have hlog_pos : 0 < Real.log (1 + s⁻¹) := by
      have : 0 < 16 * C_Green / ε := by positivity
      linarith
    rw [div_lt_iff₀ hlog_pos]
    have hmul : 16 * C_Green < ε * Real.log (1 + s⁻¹) := by
      have := (div_lt_iff₀ hε).mp hlog_gt
      linarith
    linarith
  have hrem_t := oddC_sq_div_two_pow_tendsto_zero v
  rw [Metric.tendsto_atTop] at hrem_t
  obtain ⟨K_rem, hK_rem⟩ := hrem_t (ε / 8) (by linarith)
  unfold HasLogDensityZero at hlog0
  rw [Metric.tendsto_atTop] at hlog0
  obtain ⟨N_log, hN_log⟩ := hlog0 δ hδ_pos
  set K₀ : ℕ := max (max (oddCPreExhaustionFloor c + v) K_rem) (N_log + v + 1)
  refine ⟨K₀, fun K hK => ?_⟩
  have hK_fl : oddCPreExhaustionFloor c + v ≤ K :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK_r : K_rem ≤ K :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK_l : N_log + v + 1 ≤ K := le_trans (le_max_right _ _) hK
  have hrem_lt : (K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) < ε / 8 := by
    have := hK_rem K hK_r
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have hlog_all : ∀ a < v,
      logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f))
        (2 ^ (K - a + 1) - 1) ≤ δ := by
    intro a ha
    have hN_ge : N_log ≤ 2 ^ (K - a + 1) - 1 := by
      have h1 : K - a + 1 < 2 ^ (K - a + 1) := Nat.lt_two_pow_self
      omega
    have := hN_log (2 ^ (K - a + 1) - 1) hN_ge
    have hnn : 0 ≤ logDensityAt
        (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f))
        (2 ^ (K - a + 1) - 1) := by
      unfold logDensityAt logWeight logNorm
      exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
    exact this.le
  have hsh := (hbd hc_odd hc3).2 f K v hv1 hK_fl δ hδ_pos hlog_all
  have hnn : 0 ≤ dyadicShellDensity
      (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K := by
    unfold dyadicShellDensity; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Explicit compatibility check for the `3x + 5` finite-cycle trap witnesses `{1, 19, 23}`. -/
theorem five_trap_witnesses_compatible_with_nat_density_one
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    collatzOrbitAbsMinC 5 1 ≤ 1 ∧
      collatzOrbitAbsMinC 5 19 ≤ 19 ∧
      collatzOrbitAbsMinC 5 23 ≤ 23 ∧
      ((collatzShortcutInt 5)^[3] 1 = 1 ∧
        (collatzShortcutInt 5)^[5] 19 = 19 ∧
        (collatzShortcutInt 5)^[5] 23 = 23) ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → collatzOrbitAbsMinC 5 n ≤ 23 →
        (collatzOrbitAbsMinC 5 n : ℝ) < f n := by
  have hmin_le : ∀ n : ℕ, collatzOrbitAbsMinC 5 n ≤ n := fun n =>
    Nat.sInf_le ⟨0, by simp⟩
  have hc1 : (collatzShortcutInt 5)^[3] 1 = 1 := by
    simp [Function.iterate_succ_apply, collatzShortcutInt]
  have hc19 : (collatzShortcutInt 5)^[5] 19 = 19 := by
    simp [Function.iterate_succ_apply, collatzShortcutInt]
  have hc23 : (collatzShortcutInt 5)^[5] 23 = 23 := by
    simp [Function.iterate_succ_apply, collatzShortcutInt]
  exact ⟨hmin_le 1, hmin_le 19, hmin_le 23, ⟨hc1, hc19, hc23⟩,
    finite_cycle_absMin_eventually_lt 5 f hf 23⟩

/-- **Principal Declaration (`PT #254`, Track `1A-iii` Closure):**
Assuming `AllLevelTwistedFourierDecay` alone, every odd `c : ℕ` with `c % 2 = 1` and
`c % 3 ≠ 0` satisfies:
1. Quantitative arbitrary-power Super-Orlicz (`O_r((log(1 + (√δ)⁻¹))^(-r)) + √δ`) full
   dyadic-shell transfer for every `r ≥ 1` and every `f : ℕ → ℝ` above `oddCPreExhaustionFloor c + v`.
2. `SyracuseFirstPassageStabilizationC c` and `TaoTheorem13HarmonicC (c : ℤ)` (from `PT #253`).
3. `HasDyadicShellDecay`, `HasNaturalDensityZero`, and
   `HasNatDensityOne (fun n => (collatzOrbitAbsMinC (c : ℤ) n : ℝ) < f n)` for every diverging `f`.
4. Explicit compatibility with bounded finite cycles (`absMin ≤ 23`, e.g., `3x + 5` witnesses
   `{1, 19, 23}`) and `collatz_conjecture_closed = false`. -/
theorem odd_c_tao_nat_density_one_closure_core
    (hdec_all : AllLevelTwistedFourierDecay)
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    (∀ r : ℕ, 1 ≤ r → ∃ C_Green_r : ℝ, 0 < C_Green_r ∧
      ∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → oddCPreExhaustionFloor c + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v,
            logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f))
              (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ) +
              2 / (2 : ℝ) ^ v) ∧
    SyracuseFirstPassageStabilizationC c ∧
    TaoTheorem13HarmonicC (c : ℤ) ∧
    (∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
      HasDyadicShellDecay (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) ∧
      HasNaturalDensityZero (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) ∧
      HasNatDensityOne (fun n => (collatzOrbitAbsMinC (c : ℤ) n : ℝ) < f n)) ∧
    (∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → collatzOrbitAbsMinC (c : ℤ) n ≤ 23 →
        (collatzOrbitAbsMinC (c : ℤ) n : ℝ) < f n) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  obtain ⟨hStab, hTao⟩ := odd_c_syracuse_first_passage_stabilization_core hdec_all hc_odd hc3
  have hc_oddZ : Odd (c : ℤ) := by
    rw [Int.odd_iff]; omega
  have hc3Z : (c : ℤ) % 3 ≠ 0 := by omega
  have htransfer : ∀ g : ℕ → ℝ, Filter.Tendsto g Filter.atTop Filter.atTop →
      HasLogDensityZero (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g) →
      HasDyadicShellDecay (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g) :=
    fun g hg _ => odd_c_log_density_zero_implies_dyadic_shell_decay hdec_all hc_odd hc3 hTao g hg
  refine ⟨fun r hr => ?_, hStab, hTao, fun f hf => ?_,
    fun f hf => finite_cycle_absMin_eventually_lt (c : ℤ) f hf 23, ⟨false, rfl⟩⟩
  · obtain ⟨C_Green_r, hCg_pos, hbd⟩ :=
      odd_c_quantitative_super_orlicz_full_dyadic_shell_transfer_bound hdec_all r hr
    exact ⟨C_Green_r, hCg_pos, (hbd hc_odd hc3).2⟩
  · obtain ⟨hdec_f, hnat0_f, hnat1_f, _⟩ :=
      odd_c_conditional_nat_density_one_closure_core (c : ℤ) hc_oddZ hc3Z hTao htransfer f hf
    exact ⟨hdec_f, hnat0_f, hnat1_f⟩

end
end PostTaoBridge.OddCSuperOrliczNaturalDensityCore

/- APAF Bioinformatics | OddCSuperOrliczNaturalDensityCore.lean | Approved | 2026-12-26 -/
