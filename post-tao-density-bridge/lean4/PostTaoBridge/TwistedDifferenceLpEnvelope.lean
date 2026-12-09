/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import PostTaoBridge.TwistedMultiscaleDiffL1

/-!
# Track A4: `L^p` Fourier Inversion Envelope Decay (`O(s^(-1/2 - η))` for all `p ∈ (1, 2)`)

Proves from `AllLevelTwistedFourierDecay` alone:
1. `dft_gaussian_rate_sum_le`: for every `μ > 0`,
   `(1 / (3 * s + 1)) * ∑_{r < 3*s+1} exp(-μ * s * θ_r^2) ≤ C_g / √s`.
2. **`twisted_slice_diff_lp_envelope_decay`**: for every `p ∈ (1, 2)` and `η = (2 - p) / (4 * p^2)`,
   `((1 / 3^s) ∑_{w : ZMod (3^s)} (3^s * syrSliceDiffEnvelope s w)^p)^(1/p) ≤ C_env * s^(-1/2 - η)`
   uniformly for all `s ≥ 16`.
-/

namespace PostTaoBridge.TwistedDifferenceLpEnvelope

open scoped BigOperators Classical
open Complex Real
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.SliceLpRatioCancellation
open PostTaoBridge.UnconditionalPolynomialNaturalDensity
open PostTaoBridge.UnifiedSyracuseFrontierBridge
open PostTaoBridge.TwistedMultiscaleDiffL1

noncomputable section

/-! ## 1. General Discrete Gaussian Sum & Elementary `rpow` Helpers -/

private lemma telescope_inv_sub_le (a d : ℕ) (ha : 2 ≤ a) :
    ∑ i ∈ Finset.range d, (1 / ((a + i - 1 : ℕ) : ℝ) - 1 / ((a + i : ℕ) : ℝ)) ≤
      1 / ((a - 1 : ℕ) : ℝ) := by
  have hid : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / ((a + i - 1 : ℕ) : ℝ) - 1 / ((a + i : ℕ) : ℝ)) =
      1 / ((a - 1 : ℕ) : ℝ) - 1 / ((a + n - 1 : ℕ) : ℝ) := fun n => by
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn, show a + (n + 1) - 1 = a + n by omega]
      ring
  rw [hid d]; linarith [show 0 ≤ 1 / ((a + d - 1 : ℕ) : ℝ) by positivity]

theorem dft_gaussian_rate_sum_explicit (μ : ℝ) (hμ : 0 < μ) (s : ℕ) (hs : 1 ≤ s) :
    (1 / ((3 * s + 1 : ℕ) : ℝ)) *
      ∑ r ∈ Finset.range (3 * s + 1),
        Real.exp (-(μ * (s : ℝ) * (centeredDFTAngle (3 * s + 1) r) ^ 2)) ≤
      ((4 / Real.sqrt (μ * Real.pi ^ 2 / 4) + 4) / 3) / Real.sqrt (s : ℝ) := by
  let α : ℝ := μ * Real.pi ^ 2 / 4
  have hα : 0 < α := by positivity
  let C_g : ℝ := (4 / Real.sqrt α + 4) / 3
  change _ ≤ C_g / Real.sqrt (s : ℝ)
  let M : ℕ := 3 * s + 1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
  have hM_le_4s : (M : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast (show 3 * s + 1 ≤ 4 * s by omega)
  have hmu_sq : ∀ k : ℕ,
      α * (k : ℝ) ^ 2 / (s : ℝ) ≤ μ * (s : ℝ) * (4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / (M : ℝ) ^ 2) := fun k => by
    have hM_sq : (M : ℝ) ^ 2 ≤ 16 * (s : ℝ) ^ 2 :=
      (pow_le_pow_left₀ hM_pos.le hM_le_4s 2).trans_eq (by ring)
    calc α * (k : ℝ) ^ 2 / (s : ℝ)
        = (μ * (s : ℝ) * (4 * Real.pi ^ 2 * (k : ℝ) ^ 2)) / (16 * (s : ℝ) ^ 2) := by
          dsimp [α]; field_simp [hs_pos.ne']; ring
      _ ≤ (μ * (s : ℝ) * (4 * Real.pi ^ 2 * (k : ℝ) ^ 2)) / ((M : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hM_sq
      _ = μ * (s : ℝ) * (4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / (M : ℝ) ^ 2) := by ring
  have hsum_k : ∑ k ∈ Finset.range M, Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ))) ≤
      (2 / Real.sqrt α + 2) * Real.sqrt (s : ℝ) := by
    set K₀ : ℕ := Nat.ceil (Real.sqrt ((s : ℝ) / α)) + 1
    have hsqrt_pos : 0 < Real.sqrt ((s : ℝ) / α) := Real.sqrt_pos.mpr (div_pos hs_pos hα)
    have hK₀_ge2 : 2 ≤ K₀ := by dsimp [K₀]; have := Nat.ceil_pos.mpr hsqrt_pos; omega
    have hK₀_lo : Real.sqrt ((s : ℝ) / α) ≤ ((K₀ - 1 : ℕ) : ℝ) := by
      have hK1 : K₀ - 1 = Nat.ceil (Real.sqrt ((s : ℝ) / α)) := rfl
      rw [hK1]; exact Nat.le_ceil _
    have hK₀_ub : (K₀ : ℝ) ≤ (1 / Real.sqrt α + 2) * Real.sqrt (s : ℝ) := by
      have h1 : 1 ≤ Real.sqrt (s : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hs)
      have hceil_lt : (Nat.ceil (Real.sqrt ((s : ℝ) / α)) : ℝ) < Real.sqrt ((s : ℝ) / α) + 1 :=
        Nat.ceil_lt_add_one hsqrt_pos.le
      have hsq_eq : Real.sqrt ((s : ℝ) / α) = (1 / Real.sqrt α) * Real.sqrt (s : ℝ) := by
        rw [Real.sqrt_div hs_pos.le, one_div_mul_eq_div]
      dsimp [K₀]; push_cast; linarith
    by_cases hMK : M ≤ K₀
    · calc ∑ k ∈ Finset.range M, Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ)))
          ≤ ∑ _k ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        _ = (M : ℝ) := by simp
        _ ≤ (K₀ : ℝ) := by exact_mod_cast hMK
        _ ≤ (1 / Real.sqrt α + 2) * Real.sqrt (s : ℝ) := hK₀_ub
        _ ≤ (2 / Real.sqrt α + 2) * Real.sqrt (s : ℝ) := by
            have := div_pos zero_lt_one (Real.sqrt_pos.mpr hα)
            gcongr; linarith
    · have hK_lt : K₀ < M := by omega
      have hsplit : Finset.range M = Finset.range K₀ ∪ Finset.Ico K₀ M := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdk : Disjoint (Finset.range K₀) (Finset.Ico K₀ M) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hdk]
      have hhead : ∑ k ∈ Finset.range K₀, Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ))) ≤ (K₀ : ℝ) := by
        calc _ ≤ ∑ _k ∈ Finset.range K₀, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          _ = (K₀ : ℝ) := by simp
      have htail : ∑ k ∈ Finset.Ico K₀ M, Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ))) ≤
          (1 / Real.sqrt α) * Real.sqrt (s : ℝ) := by
        have hpt : ∀ k ∈ Finset.Ico K₀ M, Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ))) ≤
            ((s : ℝ) / α) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := fun k hk => by
          have hk_ge2 : 2 ≤ k := le_trans hK₀_ge2 (Finset.mem_Ico.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
          have hexp : Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ))) ≤ (s : ℝ) / (α * (k : ℝ) ^ 2) := by
            have hadd := Real.add_one_le_exp (α * (k : ℝ) ^ 2 / (s : ℝ))
            rw [Real.exp_neg, inv_eq_one_div]
            calc 1 / Real.exp (α * (k : ℝ) ^ 2 / (s : ℝ))
                ≤ 1 / (α * (k : ℝ) ^ 2 / (s : ℝ)) :=
                  one_div_le_one_div_of_le (by positivity) (by linarith)
              _ = (s : ℝ) / (α * (k : ℝ) ^ 2) := by field_simp
          have hsub_eq : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
              1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
            field_simp [hkm1_pos.ne', hk_pos.ne']
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
          have hk_mul : ((k - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hk_pos.le
          calc Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ)))
              ≤ ((s : ℝ) / α) * (1 / (k : ℝ) ^ 2) := hexp.trans_eq (by field_simp)
            _ ≤ ((s : ℝ) / α) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (one_div_le_one_div_of_le (mul_pos hkm1_pos hk_pos) hk_mul) (by positivity)
            _ = ((s : ℝ) / α) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by rw [hsub_eq]
        have hsum_ico : ∑ k ∈ Finset.Ico K₀ M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤
            1 / ((K₀ - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_Ico_eq_sum_range]
          exact telescope_inv_sub_le K₀ (M - K₀) hK₀_ge2
        have hsqrt_id : ((s : ℝ) / α) * (1 / Real.sqrt ((s : ℝ) / α)) = Real.sqrt ((s : ℝ) / α) := by
          have hx := Real.mul_self_sqrt (div_pos hs_pos hα).le
          calc ((s : ℝ) / α) * (1 / Real.sqrt ((s : ℝ) / α))
              = (Real.sqrt ((s : ℝ) / α) * Real.sqrt ((s : ℝ) / α)) / Real.sqrt ((s : ℝ) / α) := by
                rw [hx]; ring
            _ = Real.sqrt ((s : ℝ) / α) := by field_simp [hsqrt_pos.ne']
        calc ∑ k ∈ Finset.Ico K₀ M, Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ)))
            ≤ ((s : ℝ) / α) * ∑ k ∈ Finset.Ico K₀ M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
              (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
          _ ≤ ((s : ℝ) / α) * (1 / ((K₀ - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_ico (by positivity)
          _ ≤ ((s : ℝ) / α) * (1 / Real.sqrt ((s : ℝ) / α)) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hsqrt_pos hK₀_lo) (by positivity)
          _ = Real.sqrt ((s : ℝ) / α) := hsqrt_id
          _ = (1 / Real.sqrt α) * Real.sqrt (s : ℝ) := by rw [Real.sqrt_div hs_pos.le, one_div_mul_eq_div]
      calc ∑ k ∈ Finset.range K₀, Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ))) +
              ∑ k ∈ Finset.Ico K₀ M, Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ)))
          ≤ (K₀ : ℝ) + (1 / Real.sqrt α) * Real.sqrt (s : ℝ) := add_le_add hhead htail
        _ ≤ (1 / Real.sqrt α + 2) * Real.sqrt (s : ℝ) + (1 / Real.sqrt α) * Real.sqrt (s : ℝ) :=
            add_le_add hK₀_ub le_rfl
        _ = (2 / Real.sqrt α + 2) * Real.sqrt (s : ℝ) := by ring
  let S₁ := (Finset.range M).filter fun r => 2 * r ≤ M
  let S₂ := (Finset.range M).filter fun r => ¬ 2 * r ≤ M
  have hS12 : Finset.range M = S₁ ∪ S₂ := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]; tauto
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro r h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hS1_le : ∑ r ∈ S₁, Real.exp (-(μ * (s : ℝ) * (centeredDFTAngle M r) ^ 2)) ≤
      (2 / Real.sqrt α + 2) * Real.sqrt (s : ℝ) := by
    have hpt : ∀ r ∈ S₁, Real.exp (-(μ * (s : ℝ) * (centeredDFTAngle M r) ^ 2)) ≤
        Real.exp (-(α * (r : ℝ) ^ 2 / (s : ℝ))) := fun r hr => by
      have h2r : 2 * r ≤ M := (Finset.mem_filter.mp hr).2
      have hsq : (centeredDFTAngle M r) ^ 2 = 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
        unfold centeredDFTAngle; simp only [h2r, ↓reduceIte]; ring
      rw [hsq]; exact Real.exp_le_exp.mpr (by linarith [hmu_sq r])
    refine (Finset.sum_le_sum hpt).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ => Real.exp_nonneg _).trans hsum_k)
  have hS2_le : ∑ r ∈ S₂, Real.exp (-(μ * (s : ℝ) * (centeredDFTAngle M r) ^ 2)) ≤
      (2 / Real.sqrt α + 2) * Real.sqrt (s : ℝ) := by
    have hpt : ∀ r ∈ S₂, Real.exp (-(μ * (s : ℝ) * (centeredDFTAngle M r) ^ 2)) ≤
        Real.exp (-(α * ((M - r : ℕ) : ℝ) ^ 2 / (s : ℝ))) := fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨hrM, hnot⟩
      have hr_le : r ≤ M := (Finset.mem_range.mp hrM).le
      have hsq : (centeredDFTAngle M r) ^ 2 =
          4 * Real.pi ^ 2 * ((M - r : ℕ) : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
        unfold centeredDFTAngle; simp only [hnot, ↓reduceIte]; rw [Nat.cast_sub hr_le]; ring
      rw [hsq]; exact Real.exp_le_exp.mpr (by linarith [hmu_sq (M - r)])
    have hinj : Set.InjOn (fun r => M - r) (S₂ : Set ℕ) := fun r₁ h1 r₂ h2 heq => by
      have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
      have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
      dsimp at heq; omega
    calc ∑ r ∈ S₂, Real.exp (-(μ * (s : ℝ) * (centeredDFTAngle M r) ^ 2))
        ≤ ∑ r ∈ S₂, Real.exp (-(α * ((M - r : ℕ) : ℝ) ^ 2 / (s : ℝ))) := Finset.sum_le_sum hpt
      _ = ∑ k ∈ S₂.image (fun r => M - r), Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ))) :=
          (Finset.sum_image (f := fun k : ℕ => Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ)))) hinj).symm
      _ ≤ ∑ k ∈ Finset.range M, Real.exp (-(α * (k : ℝ) ^ 2 / (s : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
            rcases Finset.mem_filter.mp hr with ⟨hrM, hnot⟩
            exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hrM; omega))
            fun _ _ _ => Real.exp_nonneg _
      _ ≤ (2 / Real.sqrt α + 2) * Real.sqrt (s : ℝ) := hsum_k
  have htot : ∑ r ∈ Finset.range M, Real.exp (-(μ * (s : ℝ) * (centeredDFTAngle M r) ^ 2)) ≤
      2 * ((2 / Real.sqrt α + 2) * Real.sqrt (s : ℝ)) := by
    rw [hS12, Finset.sum_union hdisj]; linarith
  have h3s_le : 3 * (s : ℝ) ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith
  have hsq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt hs_pos.le
  calc (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          Real.exp (-(μ * (s : ℝ) * (centeredDFTAngle M r) ^ 2))
      ≤ (1 / (3 * (s : ℝ))) * (2 * ((2 / Real.sqrt α + 2) * Real.sqrt (s : ℝ))) :=
        mul_le_mul (one_div_le_one_div_of_le (by positivity) h3s_le) htot
          (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (by positivity)
    _ = C_g / Real.sqrt (s : ℝ) := by
        have hsq_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
        dsimp [C_g]
        rw [show 1 / (3 * (s : ℝ)) * (2 * ((2 / Real.sqrt α + 2) * Real.sqrt (s : ℝ))) =
          (2 * ((2 / Real.sqrt α + 2) * Real.sqrt (s : ℝ))) / (3 * (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ))) by
          rw [hsq]; ring]
        field_simp [hsq_pos.ne', (Real.sqrt_pos.mpr hα).ne']; ring

theorem dft_gaussian_rate_sum_le (μ : ℝ) (hμ : 0 < μ) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ s : ℕ, 1 ≤ s →
      (1 / ((3 * s + 1 : ℕ) : ℝ)) *
        ∑ r ∈ Finset.range (3 * s + 1),
          Real.exp (-(μ * (s : ℝ) * (centeredDFTAngle (3 * s + 1) r) ^ 2)) ≤
        C_g / Real.sqrt (s : ℝ) :=
  ⟨(4 / Real.sqrt (μ * Real.pi ^ 2 / 4) + 4) / 3, by positivity,
    fun s hs => dft_gaussian_rate_sum_explicit μ hμ s hs⟩

private lemma rpow_add_le_of_le_one {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : (a + b) ^ γ ≤ a ^ γ + b ^ γ := by
  by_cases ha0 : a = 0
  · subst ha0; simp [Real.zero_rpow hγ0.ne']
  · by_cases hb0 : b = 0
    · subst hb0; simp [Real.zero_rpow hγ0.ne']
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
      have h1 : a / (a + b) ≤ (a / (a + b)) ^ γ := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab_pos)
          ((div_le_one hab_pos).mpr (by linarith)) hγ1
      have h2 : b / (a + b) ≤ (b / (a + b)) ^ γ := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab_pos)
          ((div_le_one hab_pos).mpr (by linarith)) hγ1
      have hsum : 1 ≤ (a / (a + b)) ^ γ + (b / (a + b)) ^ γ := by
        have hid : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
        linarith
      rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le] at hsum
      have hsub : 1 ≤ (a ^ γ + b ^ γ) / (a + b) ^ γ := by
        rw [add_div]; exact hsum
      exact ((le_div_iff₀ (Real.rpow_pos_of_pos hab_pos γ)).mp hsub).trans_eq' (one_mul _)

lemma exp_neg_decay_rpow_explicit (η : ℝ) (hη0 : 0 < η) (hη14 : η < 1 / 4) (s : ℕ) (hs : 16 ≤ s) :
    (6 * (18 / 19 : ℝ) ^ (s / 4)) ^ (4 * η) ≤
      (6 ^ (4 * η) * (5 * ((Nat.ceil (1 / (4 * η)) + 1 : ℕ) : ℝ) / Real.log (19 / 18))) *
        (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
  let α : ℝ := Real.log (19 / 18)
  have hα : 0 < α := Real.log_pos (by norm_num)
  let n : ℕ := Nat.ceil (1 / (4 * η)) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnγ : 1 ≤ (n : ℝ) * (4 * η) := by
    have hce : 1 / (4 * η) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ (by positivity)).mp hce
  let C_exp : ℝ := 6 ^ (4 * η) * (5 * (n : ℝ) / α)
  change _ ≤ C_exp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  let u : ℝ := (s : ℝ) * (α / 5)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have h5s4 : (s : ℝ) / 5 ≤ ((s / 4 : ℕ) : ℝ) := by
    have : s ≤ 5 * (s / 4) := by omega
    have hR : (s : ℝ) ≤ 5 * ((s / 4 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h1819 : (18 / 19 : ℝ) ^ (s / 4) ≤ Real.exp (-u) := by
    have h18 : (18 / 19 : ℝ) = Real.exp (-α) := by
      dsimp [α]; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have heq : (18 / 19 : ℝ) ^ (s / 4) = Real.exp (-(((s / 4 : ℕ) : ℝ) * α)) := by
      rw [h18, ← Real.exp_nat_mul]; congr 1; ring
    rw [heq]; apply Real.exp_le_exp.mpr
    dsimp [u]; nlinarith
  have hpow_le : ((18 / 19 : ℝ) ^ (s / 4)) ^ (4 * η) ≤ (n : ℝ) / u := by
    by_cases hun : (n : ℝ) ≤ u
    · have hexp_n : Real.exp (-u) ≤ ((n : ℝ) / u) ^ n := by
        have hadd := Real.add_one_le_exp (u / (n : ℝ))
        have h1 : Real.exp (-(u / (n : ℝ))) ≤ (n : ℝ) / u := by
          rw [Real.exp_neg, inv_eq_one_div]
          calc 1 / Real.exp (u / (n : ℝ)) ≤ 1 / (u / (n : ℝ)) :=
                one_div_le_one_div_of_le (div_pos hu_pos hn_pos) (by linarith)
            _ = (n : ℝ) / u := by field_simp
        rw [show -u = -((n : ℝ) * (u / (n : ℝ))) by field_simp,
          show -((n : ℝ) * (u / (n : ℝ))) = (n : ℝ) * (-(u / (n : ℝ))) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_nonneg _) h1 n
      calc ((18 / 19 : ℝ) ^ (s / 4)) ^ (4 * η)
          ≤ (((n : ℝ) / u) ^ n) ^ (4 * η) :=
            Real.rpow_le_rpow (by positivity) (h1819.trans hexp_n) (by positivity)
        _ = ((n : ℝ) / u) ^ ((n : ℝ) * (4 * η)) := by
            rw [← Real.rpow_natCast ((n : ℝ) / u) n, ← Real.rpow_mul (by positivity)]
        _ ≤ ((n : ℝ) / u) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (div_pos hn_pos hu_pos) ((div_le_one hu_pos).mpr hun) hnγ
        _ = (n : ℝ) / u := Real.rpow_one _
    · have hle1 : ((18 / 19 : ℝ) ^ (s / 4)) ^ (4 * η) ≤ 1 :=
        Real.rpow_le_one (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) (by positivity)
      have h1le : 1 ≤ (n : ℝ) / u := (one_le_div hu_pos).mpr (by linarith)
      exact hle1.trans h1le
  have hs_mono : (s : ℝ) ^ (-1 : ℝ) ≤ (s : ℝ) ^ (-(1 / 2 : ℝ) - η) :=
    Real.rpow_le_rpow_of_exponent_le hs_ge1 (by linarith)
  have hu_eq : (n : ℝ) / u = (5 * (n : ℝ) / α) * (s : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; dsimp [u]; field_simp [hα.ne', hs_pos.ne']
  calc (6 * (18 / 19 : ℝ) ^ (s / 4)) ^ (4 * η)
      = 6 ^ (4 * η) * ((18 / 19 : ℝ) ^ (s / 4)) ^ (4 * η) := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ 6 ^ (4 * η) * ((5 * (n : ℝ) / α) * (s : ℝ) ^ (-1 : ℝ)) := by
        rw [← hu_eq]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = C_exp * (s : ℝ) ^ (-1 : ℝ) := by dsimp [C_exp]; ring
    _ ≤ C_exp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := mul_le_mul_of_nonneg_left hs_mono (by positivity)

lemma exp_neg_decay_rpow_le (η : ℝ) (hη0 : 0 < η) (hη14 : η < 1 / 4) :
    ∃ C_exp : ℝ, 0 < C_exp ∧ ∀ s : ℕ, 16 ≤ s →
      (6 * (18 / 19 : ℝ) ^ (s / 4)) ^ (4 * η) ≤ C_exp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) :=
  ⟨6 ^ (4 * η) * (5 * ((Nat.ceil (1 / (4 * η)) + 1 : ℕ) : ℝ) / Real.log (19 / 18)),
    mul_pos (by positivity) (div_pos (by positivity) (Real.log_pos (by norm_num))),
    fun s hs => exp_neg_decay_rpow_explicit η hη0 hη14 s hs⟩

private lemma gauss_factor_rpow_le (c₀ γ : ℝ) (hc0 : 0 < c₀) (hγ0 : 0 < γ)
    (s : ℕ) (hs : 16 ≤ s) (θ : ℝ) :
    let j₀ : ℕ := max 1 (Nat.sqrt (Nat.sqrt s))
    (4 * (j₀ : ℝ) * |θ| * Real.exp (-(c₀ * (s : ℝ) * θ ^ 2))) ^ γ ≤
      (2 / Real.sqrt (c₀ / 2)) ^ γ * (s : ℝ) ^ (-(γ / 4)) *
        Real.exp (-(γ * c₀ / 2 * (s : ℝ) * θ ^ 2)) := by
  intro j₀
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hj0_pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ j₀)
  have hj0_le : (j₀ : ℝ) ≤ (s : ℝ) ^ (1 / 4 : ℝ) := by
    have hj4 : j₀ ^ 4 ≤ s := by
      have hsq1 : (Nat.sqrt (Nat.sqrt s)) ^ 2 ≤ Nat.sqrt s := by rw [sq]; exact Nat.sqrt_le _
      have hsq2 : (Nat.sqrt s) ^ 2 ≤ s := by rw [sq]; exact Nat.sqrt_le s
      have hge1 : 1 ≤ Nat.sqrt (Nat.sqrt s) := by
        have h16 : 4 ≤ Nat.sqrt s := Nat.le_sqrt.mpr (by omega)
        exact Nat.le_sqrt.mpr (by omega)
      have hj_eq : j₀ = Nat.sqrt (Nat.sqrt s) := max_eq_right hge1
      rw [hj_eq, show Nat.sqrt (Nat.sqrt s) ^ 4 = (Nat.sqrt (Nat.sqrt s) ^ 2) ^ 2 by ring]
      exact (Nat.pow_le_pow_left hsq1 2).trans hsq2
    have h4_eq : ((s : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (s : ℝ) := by
      rw [← Real.rpow_natCast ((s : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hs_pos.le]; norm_num
    refine (pow_le_pow_iff_left₀ hj0_pos.le (by positivity) (by decide : 4 ≠ 0)).mp ?_
    rw [h4_eq]; exact_mod_cast hj4
  have hj0_div : (j₀ : ℝ) / Real.sqrt (s : ℝ) ≤ (s : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hs4_pos : 0 < (s : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hs_pos _
    have hsqrt_eq : Real.sqrt (s : ℝ) = (s : ℝ) ^ (1 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos]; norm_num
    rw [hsqrt_eq, Real.rpow_neg hs_pos.le]
    calc (j₀ : ℝ) / ((s : ℝ) ^ (1 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ))
        ≤ (s : ℝ) ^ (1 / 4 : ℝ) / ((s : ℝ) ^ (1 / 4 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ)) :=
          div_le_div_of_nonneg_right hj0_le (by positivity)
      _ = ((s : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
          field_simp [hs4_pos.ne']
  have hxe : Real.sqrt (s : ℝ) * |θ| * Real.exp (-(c₀ / 2 * (s : ℝ) * θ ^ 2)) ≤
      1 / (2 * Real.sqrt (c₀ / 2)) := by
    let x : ℝ := Real.sqrt (s : ℝ) * |θ|
    have hx_sq : c₀ / 2 * (s : ℝ) * θ ^ 2 = (c₀ / 2) * x ^ 2 := by
      dsimp [x]; rw [mul_pow, Real.sq_sqrt hs_pos.le, sq_abs]; ring
    have hsq_ge : 2 * Real.sqrt (c₀ / 2) * x ≤ 1 + (c₀ / 2) * x ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (c₀ / 2) * x - 1) ^ 2 := sq_nonneg _
      have h2 : (Real.sqrt (c₀ / 2) * x) ^ 2 = (c₀ / 2) * x ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hexp := Real.add_one_le_exp ((c₀ / 2) * x ^ 2)
    rw [hx_sq, Real.exp_neg]
    by_cases hx0 : x = 0
    · have hmul0 : Real.sqrt (s : ℝ) * |θ| = 0 := hx0
      rw [hmul0, zero_mul]; positivity
    · have hx_pos : 0 < x := lt_of_le_of_ne (by dsimp [x]; positivity) (Ne.symm hx0)
      calc x * (Real.exp ((c₀ / 2) * x ^ 2))⁻¹
          ≤ x * (2 * Real.sqrt (c₀ / 2) * x)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) hx_pos.le
        _ = 1 / (2 * Real.sqrt (c₀ / 2)) := by field_simp [hx_pos.ne']
  have hprod_le : 4 * (j₀ : ℝ) * |θ| * Real.exp (-(c₀ * (s : ℝ) * θ ^ 2)) ≤
      (2 / Real.sqrt (c₀ / 2)) * (s : ℝ) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-(c₀ / 2 * (s : ℝ) * θ ^ 2)) := by
    have hsqrt_ne : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hexp_eq : Real.exp (-(c₀ * (s : ℝ) * θ ^ 2)) =
        Real.exp (-(c₀ / 2 * (s : ℝ) * θ ^ 2)) * Real.exp (-(c₀ / 2 * (s : ℝ) * θ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : 4 * (j₀ : ℝ) * |θ| * Real.exp (-(c₀ * (s : ℝ) * θ ^ 2)) =
        4 * ((j₀ : ℝ) / Real.sqrt (s : ℝ)) *
          (Real.sqrt (s : ℝ) * |θ| * Real.exp (-(c₀ / 2 * (s : ℝ) * θ ^ 2))) *
          Real.exp (-(c₀ / 2 * (s : ℝ) * θ ^ 2)) := by
      rw [hexp_eq]; field_simp [hsqrt_ne]
    rw [h4]
    calc 4 * ((j₀ : ℝ) / Real.sqrt (s : ℝ)) *
            (Real.sqrt (s : ℝ) * |θ| * Real.exp (-(c₀ / 2 * (s : ℝ) * θ ^ 2))) *
            Real.exp (-(c₀ / 2 * (s : ℝ) * θ ^ 2))
        ≤ 4 * (s : ℝ) ^ (-(1 / 4 : ℝ)) * (1 / (2 * Real.sqrt (c₀ / 2))) *
            Real.exp (-(c₀ / 2 * (s : ℝ) * θ ^ 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hj0_div (by norm_num))
            hxe (by positivity) (by positivity)) (Real.exp_nonneg _)
      _ = (2 / Real.sqrt (c₀ / 2)) * (s : ℝ) ^ (-(1 / 4 : ℝ)) *
            Real.exp (-(c₀ / 2 * (s : ℝ) * θ ^ 2)) := by ring
  calc (4 * (j₀ : ℝ) * |θ| * Real.exp (-(c₀ * (s : ℝ) * θ ^ 2))) ^ γ
      ≤ ((2 / Real.sqrt (c₀ / 2)) * (s : ℝ) ^ (-(1 / 4 : ℝ)) *
          Real.exp (-(c₀ / 2 * (s : ℝ) * θ ^ 2))) ^ γ :=
        Real.rpow_le_rpow (by positivity) hprod_le hγ0.le
    _ = ((2 / Real.sqrt (c₀ / 2)) * (s : ℝ) ^ (-(1 / 4 : ℝ))) ^ γ *
          (Real.exp (-(c₀ / 2 * (s : ℝ) * θ ^ 2))) ^ γ := Real.mul_rpow (by positivity) (Real.exp_nonneg _)
    _ = (2 / Real.sqrt (c₀ / 2)) ^ γ * ((s : ℝ) ^ (-(1 / 4 : ℝ))) ^ γ *
          Real.exp (-(γ * c₀ / 2 * (s : ℝ) * θ ^ 2)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
        congr 2; ring
    _ = (2 / Real.sqrt (c₀ / 2)) ^ γ * (s : ℝ) ^ (-(γ / 4)) *
          Real.exp (-(γ * c₀ / 2 * (s : ℝ) * θ ^ 2)) := by
        rw [← Real.rpow_mul hs_pos.le, show -(1 / 4 : ℝ) * γ = -(γ / 4) by ring]

lemma step_factor_rpow_explicit (C_A η : ℝ) (hCA : 0 < C_A) (hη0 : 0 < η) (hη14 : η < 1 / 4)
    (s : ℕ) (hs : 16 ≤ s) :
    let A : ℕ := Nat.ceil (1 / η) + 2
    (4 * C_A / ((max 1 (Nat.sqrt (Nat.sqrt s)) : ℕ) : ℝ) ^ (A - 2)) ^ (4 * η) ≤
      ((4 * C_A * (2 : ℝ) ^ (A - 2)) ^ (4 * η)) * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
  intro A
  let C_stp : ℝ := (4 * C_A * (2 : ℝ) ^ (A - 2)) ^ (4 * η)
  change _ ≤ C_stp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)
  let j₀ : ℕ := max 1 (Nat.sqrt (Nat.sqrt s))
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hj0_ge1 : 1 ≤ j₀ := le_max_left 1 _
  have hj0_pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast hj0_ge1
  have hlt4 : s < (2 * j₀) ^ 4 := by
    have h1 : Nat.sqrt s < (Nat.sqrt (Nat.sqrt s) + 1) ^ 2 := by
      rw [sq]; exact Nat.lt_succ_sqrt _
    have h2 : Nat.sqrt s + 1 ≤ (j₀ + 1) ^ 2 := by
      have : Nat.sqrt (Nat.sqrt s) + 1 ≤ j₀ + 1 := Nat.add_le_add_right (le_max_right _ _) 1
      calc Nat.sqrt s + 1 ≤ (Nat.sqrt (Nat.sqrt s) + 1) ^ 2 := h1
        _ ≤ (j₀ + 1) ^ 2 := Nat.pow_le_pow_left this 2
    have h3 : s < (Nat.sqrt s + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt s
    calc s < (Nat.sqrt s + 1) ^ 2 := h3
      _ ≤ ((j₀ + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = (j₀ + 1) ^ 4 := by ring
      _ ≤ (2 * j₀) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hinv_j0 : 1 / (j₀ : ℝ) ≤ 2 * (s : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hs4 : (s : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (j₀ : ℝ) := by
      have h4_eq : ((s : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (s : ℝ) := by
        rw [← Real.rpow_natCast ((s : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hs_pos.le]; norm_num
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp ?_
      rw [h4_eq]; exact_mod_cast hlt4.le
    rw [Real.rpow_neg hs_pos.le]
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2)
      (Real.rpow_pos_of_pos hs_pos (1 / 4 : ℝ)) hs4
    calc 1 / (j₀ : ℝ) = 2 / (2 * (j₀ : ℝ)) := by field_simp [hj0_pos.ne']
      _ ≤ 2 / (s : ℝ) ^ (1 / 4 : ℝ) := hdiv
      _ = 2 * ((s : ℝ) ^ (1 / 4 : ℝ))⁻¹ := div_eq_mul_inv 2 _
  have hAm2 : 1 ≤ ((A - 2 : ℕ) : ℝ) * η := by
    have hce : 1 / η ≤ ((A - 2 : ℕ) : ℝ) := by
      dsimp [A]; rw [Nat.add_sub_cancel]; exact Nat.le_ceil _
    exact (div_le_iff₀ hη0).mp hce
  have hpow_j0 : 4 * C_A / (j₀ : ℝ) ^ (A - 2) ≤
      (4 * C_A * (2 : ℝ) ^ (A - 2)) * (s : ℝ) ^ (-(((A - 2 : ℕ) : ℝ) / 4)) := by
    have hpow := pow_le_pow_left₀ (by positivity) hinv_j0 (A - 2)
    rw [mul_pow, ← Real.rpow_natCast ((s : ℝ) ^ (-(1 / 4 : ℝ))) (A - 2),
      ← Real.rpow_mul hs_pos.le] at hpow
    have hexp_eq : -(1 / 4 : ℝ) * ((A - 2 : ℕ) : ℝ) = -(((A - 2 : ℕ) : ℝ) / 4) := by ring
    rw [hexp_eq] at hpow
    have hrew : 4 * C_A / (j₀ : ℝ) ^ (A - 2) = 4 * C_A * (1 / (j₀ : ℝ)) ^ (A - 2) := by
      rw [div_pow, one_pow]; ring
    rw [hrew]
    calc 4 * C_A * (1 / (j₀ : ℝ)) ^ (A - 2)
        ≤ 4 * C_A * ((2 : ℝ) ^ (A - 2) * (s : ℝ) ^ (-(((A - 2 : ℕ) : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (4 * C_A * (2 : ℝ) ^ (A - 2)) * (s : ℝ) ^ (-(((A - 2 : ℕ) : ℝ) / 4)) := by ring
  have hs_mono : (s : ℝ) ^ (-(((A - 2 : ℕ) : ℝ) * η)) ≤ (s : ℝ) ^ (-(1 / 2 : ℝ) - η) :=
    Real.rpow_le_rpow_of_exponent_le hs_ge1 (by linarith)
  calc (4 * C_A / (j₀ : ℝ) ^ (A - 2)) ^ (4 * η)
      ≤ ((4 * C_A * (2 : ℝ) ^ (A - 2)) * (s : ℝ) ^ (-(((A - 2 : ℕ) : ℝ) / 4))) ^ (4 * η) :=
        Real.rpow_le_rpow (by positivity) hpow_j0 (by positivity)
    _ = C_stp * ((s : ℝ) ^ (-(((A - 2 : ℕ) : ℝ) / 4))) ^ (4 * η) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = C_stp * (s : ℝ) ^ (-(((A - 2 : ℕ) : ℝ) * η)) := by
        rw [← Real.rpow_mul hs_pos.le,
          show -(((A - 2 : ℕ) : ℝ) / 4) * (4 * η) = -(((A - 2 : ℕ) : ℝ) * η) by ring]
    _ ≤ C_stp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := mul_le_mul_of_nonneg_left hs_mono (by positivity)

lemma step_factor_rpow_le (C_A η : ℝ) (hCA : 0 < C_A) (hη0 : 0 < η) (hη14 : η < 1 / 4) :
    let A : ℕ := Nat.ceil (1 / η) + 2
    ∃ C_stp : ℝ, 0 < C_stp ∧ ∀ s : ℕ, 16 ≤ s →
      (4 * C_A / ((max 1 (Nat.sqrt (Nat.sqrt s)) : ℕ) : ℝ) ^ (A - 2)) ^ (4 * η) ≤
        C_stp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) :=
  ⟨(4 * C_A * (2 : ℝ) ^ ((Nat.ceil (1 / η) + 2) - 2)) ^ (4 * η), by positivity,
    fun s hs => step_factor_rpow_explicit C_A η hCA hη0 hη14 s hs⟩

/-! ## 2. Principal Declaration: `O(s^(-1/2 - η))` Envelope Decay on `p ∈ (1, 2)` -/

/-- **Principal Declaration 1 (`twisted_slice_diff_lp_envelope_decay`):**
    Under `AllLevelTwistedFourierDecay` alone (zero new hypotheses), for every `p ∈ (1, 2)`,
    writing `η = (2 - p) / (4 * p^2) > 0`, the rescaled DFT difference envelope
    `3^s * syrSliceDiffEnvelope s w` satisfies
    `((1 / 3^s) ∑_{w : ZMod (3^s)} (3^s * syrSliceDiffEnvelope s w)^p)^(1/p) ≤ C_env * s^(-1/2 - η)`
    uniformly across all levels `s ≥ 16`. -/
theorem twisted_slice_diff_lp_envelope_of_bounds
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (C_stat : ℝ) (hCs_pos : 0 < C_stat)
    (h_stat : ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ ((p + 2) / 2) ≤ C_stat)
    (C_A : ℝ) (hCA_pos : 0 < C_A)
    (h_l1_diff : let η : ℝ := (2 - p) / (4 * p ^ 2); let A : ℕ := Nat.ceil (1 / η) + 2;
      ∀ s : ℕ, 16 ≤ s → ∀ θ : ℝ, |θ| ≤ Real.pi →
        let j₀ : ℕ := max 1 (Nat.sqrt (Nat.sqrt s))
        ∑ w : ZMod (3 ^ s),
          ‖syrTwistedDist s θ w - (twistedStepChar θ) ^ s * (stationarySyracuseMeasure s w : ℂ)‖ ≤
          4 * (j₀ : ℝ) * |θ| * Real.exp (-(2 * (s : ℝ) / (9 * Real.pi ^ 2) * θ ^ 2)) +
            4 * C_A / ((j₀ : ℝ) ^ (A - 2)))
    (C_g : ℝ) (hCg_pos : 0 < C_g)
    (h_gauss_sum : let η : ℝ := (2 - p) / (4 * p ^ 2); let c₀ : ℝ := 2 / (9 * Real.pi ^ 2);
      ∀ s : ℕ, 1 ≤ s →
        (1 / ((3 * s + 1 : ℕ) : ℝ)) * ∑ r ∈ Finset.range (3 * s + 1),
          Real.exp (-(2 * η * c₀ * (s : ℝ) * (centeredDFTAngle (3 * s + 1) r) ^ 2)) ≤
            C_g / Real.sqrt (s : ℝ))
    (C_exp : ℝ) (hCe_pos : 0 < C_exp)
    (h_exp : let η : ℝ := (2 - p) / (4 * p ^ 2); ∀ s : ℕ, 16 ≤ s →
      (6 * (18 / 19 : ℝ) ^ (s / 4)) ^ (4 * η) ≤ C_exp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η))
    (C_stp : ℝ) (hCstp_pos : 0 < C_stp)
    (h_stp : let η : ℝ := (2 - p) / (4 * p ^ 2); let A : ℕ := Nat.ceil (1 / η) + 2;
      ∀ s : ℕ, 16 ≤ s →
        (4 * C_A / ((max 1 (Nat.sqrt (Nat.sqrt s)) : ℕ) : ℝ) ^ (A - 2)) ^ (4 * η) ≤
          C_stp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) :
    let η : ℝ := (2 - p) / (4 * p ^ 2)
    let q₂ : ℝ := (p + 2) / 2
    let M_p : ℝ := 2 * C_stat ^ (1 / q₂)
    let β : ℝ := q₂ * (p - 1) / (p * (q₂ - 1))
    let c₀ : ℝ := 2 / (9 * Real.pi ^ 2)
    let C_env : ℝ := M_p ^ β * (C_exp + (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * C_g + C_stp)
    ∀ s : ℕ, 16 ≤ s →
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) ^ p) ^ (1 / p) ≤
        C_env * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
  intro η q₂ M_p β c₀ C_env s hs
  have hη0 : 0 < η := div_pos (by linarith) (by positivity)
  have hη14 : η < 1 / 4 := by
    dsimp [η]; rw [div_lt_iff₀ (by positivity)]
    have hp2_gt1 : 1 < p ^ 2 := by nlinarith
    nlinarith
  have h4η1 : 4 * η < 1 := by linarith
  have hq2_gt_p : p < q₂ := by dsimp [q₂]; linarith
  have hq2_gt1 : 1 < q₂ := lt_trans hp1 hq2_gt_p
  have hq2_lt2 : q₂ < 2 := by dsimp [q₂]; linarith
  have hMp_pos : 0 < M_p := by positivity
  let A : ℕ := Nat.ceil (1 / η) + 2
  have hc0_pos : 0 < c₀ := by positivity
  have := neZero_three_pow s
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  let M : ℕ := 3 * s + 1
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let F := canonicalDriftSlice s
  let law := syrTupleJointLaw s M
  let diff : ℕ → ZMod (3 ^ s) → ℝ := fun r w =>
    ‖sliceDFT M (fun a => if a ∈ F then law a w else 0) r -
      sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r *
        (stationarySyracuseMeasure s w : ℂ)‖
  have hdiff_nn : ∀ r w, 0 ≤ diff r w := fun _ _ => norm_nonneg _
  have hp_ge1 : 1 ≤ p := hp1.le
  have hp_pos : 0 < p := by linarith
  have h3s_pos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
  have hJ_card : ((Finset.univ : Finset (ZMod (3 ^ s))).card : ℝ) = (3 : ℝ) ^ s := by
    rw [Finset.card_univ, ZMod.card]; push_cast; rfl
  have hγ_eq : (q₂ - p) / (p * (q₂ - 1)) = 4 * η := by
    dsimp [q₂, η]; field_simp [hp_pos.ne']; ring
  let j₀ : ℕ := max 1 (Nat.sqrt (Nat.sqrt s))
  have hMp_q2 : (2 : ℝ) ^ q₂ * C_stat = M_p ^ q₂ := by
    dsimp [M_p]; rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hCs_pos.le,
      one_div_mul_cancel (by linarith), Real.rpow_one]
  have hper_r : ∀ r ∈ Finset.range M,
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * diff r w) ^ p) ^ (1 / p) ≤
        M_p ^ β * (C_exp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) +
          (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * (s : ℝ) ^ (-η) *
            Real.exp (-(2 * η * c₀ * (s : ℝ) * (centeredDFTAngle M r) ^ 2)) +
          C_stp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) := fun r hr => by
    have hrM : r < M := Finset.mem_range.mp hr
    obtain ⟨hθ_le, _⟩ := centeredDFTAngle_abs_and_exp M r 0 hM hrM
    let θ := centeredDFTAngle M r
    let T_tail : ℝ := 6 * (18 / 19 : ℝ) ^ (s / 4)
    let T_gauss : ℝ := 4 * (j₀ : ℝ) * |θ| * Real.exp (-(c₀ * (s : ℝ) * θ ^ 2))
    let T_step : ℝ := 4 * C_A / ((j₀ : ℝ) ^ (A - 2))
    let M₁ : ℝ := T_tail + T_gauss + T_step
    have hM1_pos : 0 < M₁ := by
      have ht : 0 < T_tail := by dsimp [T_tail]; positivity
      have hg : 0 ≤ T_gauss := by dsimp [T_gauss]; positivity
      have hst : 0 ≤ T_step := by dsimp [T_step]; positivity
      linarith
    have hl1 : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * diff r w) ≤ M₁ := by
      have hcancel : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * diff r w) =
          ∑ w : ZMod (3 ^ s), diff r w := by
        rw [← Finset.mul_sum]; field_simp [h3s_pos.ne']
      rw [hcancel]
      have hpt : ∀ w : ZMod (3 ^ s), diff r w ≤
          ‖sliceDFT M (fun a => if a ∈ F then law a w else 0) r - syrTwistedDist s θ w‖ +
          ‖syrTwistedDist s θ w - (twistedStepChar θ) ^ s * (stationarySyracuseMeasure s w : ℂ)‖ +
          ‖(twistedStepChar θ) ^ s - sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r‖ *
            stationarySyracuseMeasure s w := fun w => by
        have hpi_nn : 0 ≤ stationarySyracuseMeasure s w := (stationarySyracuseMeasure_prob s).1 w
        have hid : sliceDFT M (fun a => if a ∈ F then law a w else 0) r -
            sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r *
              (stationarySyracuseMeasure s w : ℂ) =
            (sliceDFT M (fun a => if a ∈ F then law a w else 0) r - syrTwistedDist s θ w) +
              (syrTwistedDist s θ w - (twistedStepChar θ) ^ s * (stationarySyracuseMeasure s w : ℂ)) +
              ((twistedStepChar θ) ^ s - sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r) *
                (stationarySyracuseMeasure s w : ℂ) := by ring
        dsimp [diff]; rw [hid]
        calc _ ≤ ‖sliceDFT M (fun a => if a ∈ F then law a w else 0) r - syrTwistedDist s θ w‖ +
                ‖syrTwistedDist s θ w - (twistedStepChar θ) ^ s * (stationarySyracuseMeasure s w : ℂ)‖ +
                ‖((twistedStepChar θ) ^ s - sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r) *
                  (stationarySyracuseMeasure s w : ℂ)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpi_nn]
      have h1 := (trk31_sliceDFT_sub_syrTwistedDist_sum_norm_le s r hs1 hrM).trans (trk31_slice_tail_decay s)
      have h2 := h_l1_diff s hs θ hθ_le
      have h3_norm : ‖(twistedStepChar θ) ^ s -
          sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r‖ ≤
          3 * (18 / 19 : ℝ) ^ (s / 4) := by
        rw [norm_sub_rev]
        exact sliceDFT_q_sub_stepChar_pow_le s r hs1 hrM
      have h3_sum : ∑ w : ZMod (3 ^ s),
          ‖(twistedStepChar θ) ^ s - sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r‖ *
            stationarySyracuseMeasure s w ≤ 3 * (18 / 19 : ℝ) ^ (s / 4) := by
        rw [← Finset.mul_sum, (stationarySyracuseMeasure_prob s).2, mul_one]; exact h3_norm
      calc ∑ w : ZMod (3 ^ s), diff r w
          ≤ ∑ w : ZMod (3 ^ s),
              (‖sliceDFT M (fun a => if a ∈ F then law a w else 0) r - syrTwistedDist s θ w‖ +
                ‖syrTwistedDist s θ w - (twistedStepChar θ) ^ s * (stationarySyracuseMeasure s w : ℂ)‖ +
                ‖(twistedStepChar θ) ^ s - sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r‖ *
                  stationarySyracuseMeasure s w) := Finset.sum_le_sum fun w _ => hpt w
        _ = (∑ w : ZMod (3 ^ s),
                ‖sliceDFT M (fun a => if a ∈ F then law a w else 0) r - syrTwistedDist s θ w‖) +
              (∑ w : ZMod (3 ^ s),
                ‖syrTwistedDist s θ w - (twistedStepChar θ) ^ s * (stationarySyracuseMeasure s w : ℂ)‖) +
              (∑ w : ZMod (3 ^ s),
                ‖(twistedStepChar θ) ^ s - sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r‖ *
                  stationarySyracuseMeasure s w) := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ T_tail + T_gauss + T_step := by
            dsimp only [T_tail, T_gauss, T_step, c₀, M, F, law, θ, A, η, j₀] at *
            have h2_eq : 2 * (s : ℝ) / (9 * Real.pi ^ 2) * (centeredDFTAngle (3 * s + 1) r) ^ 2 =
                2 / (9 * Real.pi ^ 2) * (s : ℝ) * (centeredDFTAngle (3 * s + 1) r) ^ 2 := by ring
            rw [h2_eq] at h2
            linarith [h1, h2, h3_sum]
    have hlq2 : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * diff r w) ^ q₂ ≤ M_p ^ q₂ := by
      have hpt : ∀ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * diff r w) ^ q₂ ≤
          (2 : ℝ) ^ q₂ * ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ q₂ := fun w => by
        have hpi_nn : 0 ≤ stationarySyracuseMeasure s w := (stationarySyracuseMeasure_prob s).1 w
        have hle : (3 : ℝ) ^ s * diff r w ≤ 2 * ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) := by
          linarith [mul_le_mul_of_nonneg_left (sliceDFT_diff_pointwise_le s r hs1 w) h3s_pos.le]
        rw [← Real.mul_rpow (by norm_num) (mul_nonneg h3s_pos.le hpi_nn)]
        exact Real.rpow_le_rpow (mul_nonneg h3s_pos.le (hdiff_nn r w)) hle (by linarith)
      calc (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * diff r w) ^ q₂
          ≤ (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
              (2 : ℝ) ^ q₂ * ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ q₂ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hpt w) (by positivity)
        _ = (2 : ℝ) ^ q₂ * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
              ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ q₂) := by rw [← Finset.mul_sum]; ring
        _ ≤ (2 : ℝ) ^ q₂ * C_stat := mul_le_mul_of_nonneg_left (h_stat s hs1) (by positivity)
        _ = M_p ^ q₂ := hMp_q2
    have hinterp := finset_lp_holder_interp_l1_lp (Finset.univ : Finset (ZMod (3 ^ s)))
      Finset.univ_nonempty (fun w => (3 : ℝ) ^ s * diff r w)
      (fun w _ => mul_nonneg h3s_pos.le (hdiff_nn r w)) p q₂ M₁ M_p hp1 hq2_gt_p hM1_pos hMp_pos
      (by rw [hJ_card]; exact hl1) (by rw [hJ_card]; exact hlq2)
    rw [hJ_card, hγ_eq] at hinterp
    have hm1_rpow : M₁ ^ (4 * η) ≤ C_exp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) +
        (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * (s : ℝ) ^ (-η) *
          Real.exp (-(2 * η * c₀ * (s : ℝ) * θ ^ 2)) +
        C_stp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
      have hs1_r := rpow_add_le_of_le_one (by positivity : 0 ≤ T_tail + T_gauss)
        (by positivity : 0 ≤ T_step) (by positivity) h4η1.le
      have hs2_r := rpow_add_le_of_le_one (by positivity : 0 ≤ T_tail)
        (by positivity : 0 ≤ T_gauss) (by positivity) h4η1.le
      have h1 := h_exp s hs
      have h2 := gauss_factor_rpow_le c₀ (4 * η) hc0_pos (by positivity) s hs θ
      have h2_rew : -(4 * η / 4) = -η := by ring
      have h2_rew2 : 4 * η * c₀ / 2 = 2 * η * c₀ := by ring
      rw [h2_rew, h2_rew2] at h2
      have h3 := h_stp s hs
      have hlin : T_tail ^ (4 * η) + T_gauss ^ (4 * η) + T_step ^ (4 * η) ≤ _ :=
        add_le_add (add_le_add h1 h2) h3
      exact (hs1_r.trans (add_le_add hs2_r le_rfl)).trans hlin
    exact hinterp.trans (mul_le_mul_of_nonneg_left hm1_rpow (by positivity))
  have hmink := finset_lp_minkowski_sum (Finset.range M) (Finset.univ : Finset (ZMod (3 ^ s)))
    (fun r w => ((3 : ℝ) ^ s / (M : ℝ)) * diff r w) p hp_ge1
    (fun _ _ _ _ => mul_nonneg (by positivity) (hdiff_nn _ _))
  have havg_eq : ∀ w : ZMod (3 ^ s), (3 : ℝ) ^ s * syrSliceDiffEnvelope s w =
      ∑ r ∈ Finset.range M, ((3 : ℝ) ^ s / (M : ℝ)) * diff r w := fun w => by
    unfold syrSliceDiffEnvelope
    dsimp only [diff, M, F, law]
    rw [← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hsum_env : ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) ^ p) ^ (1 / p) ≤
      (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * diff r w) ^ p) ^ (1 / p) := by
    have hscale : ∀ (g : ZMod (3 ^ s) → ℝ), (∀ w, 0 ≤ g w) →
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g w) ^ p) ^ (1 / p) =
          (1 / (3 : ℝ) ^ s) ^ (1 / p) * (∑ w : ZMod (3 ^ s), (g w) ^ p) ^ (1 / p) := fun g hg =>
      Real.mul_rpow (by positivity) (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hg w) p)
    have hterm : ∀ r ∈ Finset.range M,
        (1 / (3 : ℝ) ^ s) ^ (1 / p) *
          (∑ w : ZMod (3 ^ s), (((3 : ℝ) ^ s / (M : ℝ)) * diff r w) ^ p) ^ (1 / p) =
          (1 / (M : ℝ)) * ((1 / (3 : ℝ) ^ s) *
            ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * diff r w) ^ p) ^ (1 / p) := fun r _ => by
      have hrew : ∑ w : ZMod (3 ^ s), (((3 : ℝ) ^ s / (M : ℝ)) * diff r w) ^ p =
          (1 / (M : ℝ)) ^ p * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * diff r w) ^ p := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Real.mul_rpow (by positivity) (mul_nonneg h3s_pos.le (hdiff_nn r w))]
        congr 1; ring
      rw [hrew, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun w _ =>
          Real.rpow_nonneg (mul_nonneg h3s_pos.le (hdiff_nn r w)) p),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        hscale _ (fun w => mul_nonneg h3s_pos.le (hdiff_nn r w))]
      ring
    simp_rw [havg_eq]
    rw [hscale _ (fun w => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (hdiff_nn _ _))]
    calc (1 / (3 : ℝ) ^ s) ^ (1 / p) *
          (∑ w : ZMod (3 ^ s), (∑ r ∈ Finset.range M, ((3 : ℝ) ^ s / (M : ℝ)) * diff r w) ^ p) ^ (1 / p)
        ≤ (1 / (3 : ℝ) ^ s) ^ (1 / p) *
            ∑ r ∈ Finset.range M, (∑ w : ZMod (3 ^ s),
              (((3 : ℝ) ^ s / (M : ℝ)) * diff r w) ^ p) ^ (1 / p) :=
          mul_le_mul_of_nonneg_left hmink (by positivity)
      _ = ∑ r ∈ Finset.range M, (1 / (3 : ℝ) ^ s) ^ (1 / p) *
            (∑ w : ZMod (3 ^ s), (((3 : ℝ) ^ s / (M : ℝ)) * diff r w) ^ p) ^ (1 / p) := Finset.mul_sum _ _ _
      _ = (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
            ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * diff r w) ^ p) ^ (1 / p) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
  have hgauss_s : (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
      Real.exp (-(2 * η * c₀ * (s : ℝ) * (centeredDFTAngle M r) ^ 2)) ≤ C_g / Real.sqrt (s : ℝ) :=
    h_gauss_sum s hs1
  have hs_half_eq : (s : ℝ) ^ (-η) * (C_g / Real.sqrt (s : ℝ)) = C_g * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le]
    calc (s : ℝ) ^ (-η) * (C_g * (s : ℝ) ^ (-(1 / 2 : ℝ)))
        = C_g * ((s : ℝ) ^ (-(1 / 2 : ℝ)) * (s : ℝ) ^ (-η)) := by ring
      _ = C_g * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := by rw [← Real.rpow_add hs_pos, sub_eq_add_neg]
  calc ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) ^ p) ^ (1 / p)
      ≤ (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * diff r w) ^ p) ^ (1 / p) := hsum_env
    _ ≤ (1 / (M : ℝ)) * ∑ r ∈ Finset.range M, M_p ^ β * (C_exp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) +
          (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * (s : ℝ) ^ (-η) *
            Real.exp (-(2 * η * c₀ * (s : ℝ) * (centeredDFTAngle M r) ^ 2)) +
          C_stp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_r) (by positivity)
    _ = M_p ^ β * (C_exp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) +
          (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * ((s : ℝ) ^ (-η) *
            ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
              Real.exp (-(2 * η * c₀ * (s : ℝ) * (centeredDFTAngle M r) ^ 2)))) +
          C_stp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hM_pos.ne']
    _ ≤ M_p ^ β * (C_exp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) +
          (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * ((s : ℝ) ^ (-η) * (C_g / Real.sqrt (s : ℝ))) +
          C_stp * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) := by gcongr
    _ = C_env * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
        rw [hs_half_eq]; dsimp [C_env]; ring

/-- **Principal Declaration 1 (`twisted_slice_diff_lp_envelope_decay`):**
    Under `AllLevelTwistedFourierDecay` alone (zero new hypotheses), for every `p ∈ (1, 2)`,
    writing `η = (2 - p) / (4 * p^2) > 0`, the rescaled DFT difference envelope
    `3^s * syrSliceDiffEnvelope s w` satisfies
    `((1 / 3^s) ∑_{w : ZMod (3^s)} (3^s * syrSliceDiffEnvelope s w)^p)^(1/p) ≤ C_env * s^(-1/2 - η)`
    uniformly across all levels `s ≥ 16`. -/
theorem twisted_slice_diff_lp_envelope_decay
    (hdec_all : AllLevelTwistedFourierDecay)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    let η : ℝ := (2 - p) / (4 * p ^ 2)
    ∃ C_env : ℝ, 0 < C_env ∧ ∀ s : ℕ, 16 ≤ s →
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) ^ p) ^ (1 / p) ≤
        C_env * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
  intro η
  have hη0 : 0 < η := div_pos (by linarith) (by positivity)
  have hη14 : η < 1 / 4 := by
    dsimp [η]; rw [div_lt_iff₀ (by positivity)]
    have hp2_gt1 : 1 < p ^ 2 := by nlinarith
    nlinarith
  let q₂ : ℝ := (p + 2) / 2
  have hq2_gt1 : 1 < q₂ := by dsimp [q₂]; linarith
  have hq2_lt2 : q₂ < 2 := by dsimp [q₂]; linarith
  obtain ⟨C_stat, hCs_pos, h_stat⟩ :=
    stationary_lp_uniform_bound_of_twisted_fourier hdec_all q₂ hq2_gt1 hq2_lt2
  let A : ℕ := Nat.ceil (1 / η) + 2
  obtain ⟨C_A, hCA_pos, h_l1_diff⟩ := twisted_diff_multiscale_l1_bound hdec_all A (by omega)
  let c₀ : ℝ := 2 / (9 * Real.pi ^ 2)
  obtain ⟨C_g, hCg_pos, h_gauss_sum⟩ := dft_gaussian_rate_sum_le (2 * η * c₀) (by positivity)
  obtain ⟨C_exp, hCe_pos, h_exp⟩ := exp_neg_decay_rpow_le η hη0 hη14
  obtain ⟨C_stp, hCstp_pos, h_stp⟩ := step_factor_rpow_le C_A η hCA_pos hη0 hη14
  exact ⟨_, by positivity, twisted_slice_diff_lp_envelope_of_bounds p hp1 hp2 C_stat hCs_pos h_stat
    C_A hCA_pos h_l1_diff C_g hCg_pos h_gauss_sum C_exp hCe_pos h_exp C_stp hCstp_pos h_stp⟩

end
end PostTaoBridge.TwistedDifferenceLpEnvelope

/- APAF Bioinformatics | TwistedDifferenceLpEnvelope.lean | Approved | 2026-12-09 -/

