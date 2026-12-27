/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCQuantPolyLogSubexpNatDensityRateCore
import PostTaoBridge.OddCSubcriticalLpGreenTauberianCore

/-!
# Unconditional Slow-Growth Quantitative Natural-Density Rates (`PT #301`)

Explicit finite-`N` natural-density-`1` rates strictly **below** `PT #237`'s
`exp(2^30 * (log (log n))^2)` wall, using `PT #298`, `PT #299`, and `PT #300`:
1. `odd_c_stretched_loglog_nat_density_rate`: `exp(a * (log (log n))^κ)` (`a > 0, κ ∈ (0, 2)`).
2. `odd_c_polylog_nat_density_rate` / `odd_c_polylog_three_halves_nat_density_rate`: `(log n)^a`.
3. `odd_c_loglog_pow_nat_density_rate`: `(log (log n))^a` (`a > 0`).
4. `odd_c_polylog_critical_l2_shell_rate_uncond` & `critical_l2_subpoly_dominates_every_lp_exponent`.
5. `odd_c_stretched_loglog_below_pt237` & `loglog_rate_dominates_iter_loglog_rate`.
6. `odd_c_slow_growth_quant_nat_density_rate_core` (`PT #301` zero-premise bundle).

Scope: `collatz_conjecture_closed = false`. Items 1--3 quantify `N₀, C_eff, η` inside `∀ {c}`
to reuse `PT #300` without modifying `OddCFirstPassageStabilizationMainCore.lean` (`40` transitive
dependents). Item 4 instantiates `PT #299`'s fixed-`δ`, `∀ᶠ K` endpoint directly.
-/

namespace PostTaoBridge.OddCSlowGrowthQuantNatDensityRateCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCSuperOrliczNaturalDensityCore
open PostTaoBridge.OddCPeriodicSeedFrontierCore
open PostTaoBridge.OddCSection7WallCoordinatesBase
open PostTaoBridge.OddCSection7Proposition117Core
open PostTaoBridge.OddCTwistedProposition117Core
open PostTaoBridge.OddCDoubleExpAndCriticalL2EndpointCore
open PostTaoBridge.OddCQuantPolyLogSubexpNatDensityRateCore
open PostTaoBridge.OddCSubcriticalLpGreenTauberianCore

noncomputable section

/-! ## 1. Elementary Iterated-Logarithm, Envelope, & Rate-Assembly Helpers -/

private lemma sg_log2_bounds : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 ≤ 1 :=
  ⟨by linarith [Real.log_two_gt_d9],
   by simpa [Real.log_exp] using Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)⟩

private lemma sg_log_16_gt_two : (2 : ℝ) < Real.log 16 := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith [sg_log2_bounds.1]

private lemma sg_log_256_gt_three : (3 : ℝ) < Real.log 256 := by
  rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith [sg_log2_bounds.1]

private lemma sg_log_K_ge_two {K : ℕ} (hK : 16 ≤ K) : (2 : ℝ) ≤ Real.log (K : ℝ) :=
  sg_log_16_gt_two.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hK))

private lemma sg_log_K_mul_log2_bounds {K : ℕ} (hK : 16 ≤ K) :
    (1 / 2 : ℝ) * Real.log (K : ℝ) ≤ Real.log ((K : ℝ) * Real.log 2) ∧
      Real.log ((K : ℝ) * Real.log 2) ≤ Real.log (K : ℝ) := by
  obtain ⟨hl2_lo, hl2_hi⟩ := sg_log2_bounds
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlogK_ge2 : (2 : ℝ) ≤ Real.log (K : ℝ) := sg_log_K_ge_two hK
  have hlog_l2_lo : -(1 : ℝ) ≤ Real.log (Real.log 2) := by
    calc -(1 : ℝ) ≤ -Real.log 2 := by linarith
      _ = Real.log (1 / 2 : ℝ) := by rw [one_div, Real.log_inv]
      _ ≤ Real.log (Real.log 2) := Real.log_le_log (by norm_num) hl2_lo.le
  exact ⟨by rw [Real.log_mul hK_pos.ne' (by linarith)]; linarith,
         Real.log_le_log (by positivity) (by nlinarith)⟩

private lemma sg_logN_le_3K {N : ℕ} (hN : 16 ≤ N) (hL4 : 4 ≤ Nat.log 2 N) :
    Real.log (N : ℝ) ≤ 3 * ((Nat.log 2 N / 2 : ℕ) : ℝ) := by
  have h1 := Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
    (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1))
  rw [Real.log_pow] at h1
  have hL1 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * ((Nat.log 2 N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show Nat.log 2 N + 1 ≤ 3 * (Nat.log 2 N / 2) by omega)
  nlinarith [sg_log2_bounds.2]

private lemma sg_loglog_N_le_two_log_K {N K : ℕ} (hN16 : 16 ≤ N) (hK16 : 16 ≤ K)
    (hlogN : Real.log (N : ℝ) ≤ 3 * (K : ℝ)) :
    Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (K : ℝ) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    linarith [sg_log_16_gt_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN16 : (16 : ℝ) ≤ N))]
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    have h3e : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3e
  calc Real.log (Real.log (N : ℝ)) ≤ Real.log (3 * (K : ℝ)) := Real.log_le_log hlogN_pos hlogN
    _ = Real.log 3 + Real.log (K : ℝ) := Real.log_mul (by norm_num) (by exact_mod_cast (show K ≠ 0 by omega))
    _ ≤ 2 * Real.log (K : ℝ) := by linarith [sg_log_K_ge_two hK16]

private lemma sg_loglog_pos {N : ℕ} (hN : 16 ≤ N) : 0 < Real.log (Real.log (N : ℝ)) :=
  Real.log_pos (by
    linarith [sg_log_16_gt_two.trans_le
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN : (16 : ℝ) ≤ (N : ℝ)))])

private lemma sg_logloglog_pos {N : ℕ} (hN : 256 ≤ N) :
    0 < Real.log (Real.log (Real.log (N : ℝ))) := by
  have hlog3 : (3 : ℝ) < Real.log (N : ℝ) :=
    sg_log_256_gt_three.trans_le
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN : (256 : ℝ) ≤ (N : ℝ)))
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact Real.log_pos (by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (lt_trans he3 hlog3))

private lemma sg_loglog_mono {m n : ℕ} (hm : 16 ≤ m) (hmn : m ≤ n) :
    Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (n : ℝ)) := by
  have hlogm_pos : 0 < Real.log (m : ℝ) := by
    linarith [sg_log_16_gt_two.trans_le
      (Real.log_le_log (by norm_num) (by exact_mod_cast hm : (16 : ℝ) ≤ (m : ℝ)))]
  exact Real.log_le_log hlogm_pos
    (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmn))

private lemma sg_monoNatEnvelope_ge_half_from16 {f : ℕ → ℝ}
    (hf_mono : ∀ {m n : ℕ}, 16 ≤ m → m ≤ n → f m ≤ f n)
    {K : ℕ} (hK : 4 ≤ K) (hge2 : 2 ≤ f (2 ^ K)) :
    (1 / 2 : ℝ) * f (2 ^ K) ≤ monoNatEnvelope f (2 ^ K) := by
  have h2K16 : 16 ≤ 2 ^ K := le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hK)
  obtain ⟨k, hk_ge, hk_eq⟩ := Nat.sInf_mem
    (⟨Nat.floor (max 0 (f (2 ^ K))), 2 ^ K, le_rfl, rfl⟩ :
      {b : ℕ | ∃ k ≥ 2 ^ K, Nat.floor (max 0 (f k)) = b}.Nonempty)
  have hfl_ge : Nat.floor (f (2 ^ K)) ≤ sInf {b : ℕ | ∃ k ≥ 2 ^ K, Nat.floor (max 0 (f k)) = b} := by
    rw [← hk_eq]; exact Nat.floor_mono ((hf_mono h2K16 hk_ge).trans (le_max_right 0 (f k)))
  have henv_ge : (Nat.floor (f (2 ^ K)) : ℝ) ≤ monoNatEnvelope f (2 ^ K) := by
    unfold monoNatEnvelope; exact_mod_cast hfl_ge
  linarith [Nat.lt_floor_add_one (f (2 ^ K))]

private lemma sg_rpow_neg_le_two_pow_div {u v η : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hη : 0 < η) (hvu : v ≤ 2 * u) :
    u ^ (-η) ≤ (2 : ℝ) ^ η / v ^ η := by
  have h1 := Real.rpow_le_rpow_of_nonpos hv hvu (by linarith : -η ≤ 0)
  rw [Real.mul_rpow (by norm_num) hu.le, Real.rpow_neg (by norm_num), Real.rpow_neg hv.le] at h1
  have h2p : (0 : ℝ) < (2 : ℝ) ^ η := by positivity
  calc u ^ (-η) = (2 : ℝ) ^ η * (((2 : ℝ) ^ η)⁻¹ * u ^ (-η)) := by field_simp [h2p.ne']
    _ ≤ (2 : ℝ) ^ η * (v ^ η)⁻¹ := mul_le_mul_of_nonneg_left h1 h2p.le
    _ = (2 : ℝ) ^ η / v ^ η := (div_eq_mul_inv _ _).symm

/-- Shared `δ → g → C_eff / v^η` assembly step for both slow-growth regimes. -/
private lemma sg_rpow_neg_half_mul {x s : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (-s) * x ^ s = ((1 / 2 : ℝ) * x) ^ s := by
  rw [Real.mul_rpow (by norm_num) hx.le, one_div, Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num)]

private lemma sg_two_rpow_cancel {a s : ℝ} (ha : a ≠ 0) :
    a * (2 : ℝ) ^ (-s) * (2 * (2 : ℝ) ^ s / a) = 2 := by
  have h2m : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ s = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  calc a * (2 : ℝ) ^ (-s) * (2 * (2 : ℝ) ^ s / a)
      = 2 * ((2 : ℝ) ^ (-s) * (2 : ℝ) ^ s) * (a / a) := by ring
    _ = 2 := by rw [h2m, div_self ha]; ring

private lemma sg_shell_bounds {N K₀ K₁ : ℕ} {X_cap L_lb : ℝ}
    (hK1 : K₁ = max (max K₀ (Nat.ceil X_cap + 16)) (Nat.ceil (Real.exp L_lb) + 16))
    (hN_pow : 2 ^ (2 * K₁) ≤ N) (hN16 : 16 ≤ N) (hK₀16 : 16000 ≤ K₀) :
    let K := Nat.log 2 N / 2
    2 ^ (2 * K₀) ≤ N ∧ 2 * K ≤ Nat.log 2 N ∧ K₀ ≤ K ∧ 16000 ≤ K ∧
      X_cap ≤ (K : ℝ) ∧ L_lb ≤ Real.log (K : ℝ) ∧ (2 : ℝ) ≤ Real.log (K : ℝ) ∧
      Real.log (K : ℝ) ≤ (K : ℝ) := by
  subst hK1
  set L := Nat.log 2 N; set K := L / 2
  have hL : 2 * max (max K₀ (Nat.ceil X_cap + 16)) (Nat.ceil (Real.exp L_lb) + 16) ≤ L :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hN_pow
  have hK0 : K₀ ≤ K := by omega
  have hK16 : 16000 ≤ K := le_trans hK₀16 hK0
  have hcap : X_cap ≤ (K : ℝ) :=
    (Nat.le_ceil X_cap).trans (by exact_mod_cast (show Nat.ceil X_cap ≤ K by omega))
  have hlb : L_lb ≤ Real.log (K : ℝ) := by
    have he : Real.exp L_lb ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (Real.exp L_lb) ≤ K by omega))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos L_lb) he
  refine ⟨(Nat.pow_le_pow_right (by decide) (by omega : 2 * K₀ ≤ 2 * max _ _)).trans hN_pow,
    by omega, hK0, hK16, hcap, hlb, sg_log_K_ge_two (by omega),
    (Real.log_le_sub_one_of_pos (by exact_mod_cast (show 0 < K by omega))).trans (by linarith)⟩

private lemma sg_assemble_final_rate {g_main C_p C_tail C₁ C₂ β c_f κ_exp p u v : ℝ}
    {K L : ℕ} {hK_val : ℝ}
    (hK16 : 16 ≤ K) (hKL : 2 * K ≤ L) (hp1 : 1 < p) (hp2 : p < 2)
    (hC_p : 0 < C_p) (hC_tail : 0 < C_tail) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hβ : 0 < β) (hcf : 0 < c_f) (hκ_pos : 0 < κ_exp)
    (hu_ge1 : 1 ≤ u) (hu_le_K : u ≤ (K : ℝ)) (hv_pos : 0 < v) (hv_le_2u : v ≤ 2 * u)
    (hlogh_lb : c_f * u ^ κ_exp ≤ Real.log hK_val)
    (hg_eq : let γ := (2 - p) / (128 * p ^ 2);
      let δK := C₁ * (Real.log hK_val) ^ (-β) + C₂ / Real.sqrt (K : ℝ);
      g_main = 2 * C_p * δK ^ (1 - 1 / p) + 2 * C_tail * (2 : ℝ) ^ γ * (K : ℝ) ^ (-γ) +
        (2 * (16000 : ℝ) ^ 3 + 16) / (K : ℝ)) :
    let γ := (2 - p) / (128 * p ^ 2)
    let γ_δ := min (β * κ_exp) (1 / 2)
    let η := min ((1 - 1 / p) * γ_δ) γ
    let C_δ := C₁ * c_f ^ (-β) + C₂
    let C_sh := 2 * (2 * C_p * C_δ ^ (1 - 1 / p) + 2 * C_tail * (2 : ℝ) ^ γ +
      (2 * (16000 : ℝ) ^ 3 + 16)) + 1
    2 * g_main + (1 / 2 : ℝ) ^ (L - K) ≤ C_sh * (2 : ℝ) ^ η / v ^ η := by
  intro γ γ_δ η C_δ C_sh
  have hu_pos : 0 < u := by linarith
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hγ_pos : 0 < γ := div_pos (by linarith) (by positivity)
  have hγ_le1 : γ ≤ 1 := by dsimp [γ]; rw [div_le_one (by positivity)]; nlinarith
  have h1mp_pos : 0 < 1 - 1 / p := by linarith [(div_lt_one (by linarith : 0 < p)).mpr hp1]
  have hη_pos : 0 < η := lt_min (mul_pos h1mp_pos (lt_min (mul_pos hβ hκ_pos) (by norm_num))) hγ_pos
  have hη_le1 : η ≤ 1 := (min_le_right _ _).trans hγ_le1
  have hlogh_pos : 0 < Real.log hK_val := lt_of_lt_of_le (by positivity) hlogh_lb
  have hK_neg_le_u : ∀ {s : ℝ}, η ≤ s → (K : ℝ) ^ (-s) ≤ u ^ (-η) := fun {s} hηs =>
    (Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos hu_pos hu_le_K (by linarith))
  set δK : ℝ := C₁ * (Real.log hK_val) ^ (-β) + C₂ / Real.sqrt (K : ℝ)
  have hδ_le : δK ≤ C_δ * u ^ (-γ_δ) := by
    have ht1 : C₁ * (Real.log hK_val) ^ (-β) ≤ C₁ * c_f ^ (-β) * u ^ (-γ_δ) :=
      (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_nonpos (by positivity) hlogh_lb (by linarith : -β ≤ 0)).trans
          ((by rw [Real.mul_rpow hcf.le (by positivity), ← Real.rpow_mul hu_pos.le]; ring_nf :
              (c_f * u ^ κ_exp) ^ (-β) = c_f ^ (-β) * u ^ (-(β * κ_exp))).le.trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu_ge1
              (by linarith [min_le_left (β * κ_exp) (1 / 2)] : -(β * κ_exp) ≤ -γ_δ)) (by positivity)))) hC₁.le).trans_eq (by ring)
    have ht2 : C₂ / Real.sqrt (K : ℝ) ≤ C₂ * u ^ (-γ_δ) := by
      rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hK_pos.le]
      exact mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith [min_le_right (β * κ_exp) (1 / 2)] : -(1 / 2 : ℝ) ≤ -γ_δ)).trans
          (Real.rpow_le_rpow_of_nonpos hu_pos hu_le_K (by linarith [lt_min (mul_pos hβ hκ_pos) (by norm_num : (0 : ℝ) < 1 / 2)] : -γ_δ ≤ 0))) hC₂.le
    dsimp [δK, C_δ]; linarith
  have hg1 : 2 * C_p * δK ^ (1 - 1 / p) ≤ 2 * C_p * C_δ ^ (1 - 1 / p) * u ^ (-η) :=
    (mul_le_mul_of_nonneg_left
      (((Real.rpow_le_rpow (by dsimp [δK]; positivity) hδ_le h1mp_pos.le).trans_eq
        (by rw [Real.mul_rpow (by positivity : 0 ≤ C_δ) (by positivity), ← Real.rpow_mul hu_pos.le])).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu_ge1
          (by linarith [min_le_left ((1 - 1 / p) * γ_δ) γ] : (-γ_δ) * (1 - 1 / p) ≤ -η)) (by positivity))) (by positivity)).trans_eq (by ring)
  have hg2 : 2 * C_tail * (2 : ℝ) ^ γ * (K : ℝ) ^ (-γ) ≤ 2 * C_tail * (2 : ℝ) ^ γ * u ^ (-η) :=
    mul_le_mul_of_nonneg_left (hK_neg_le_u (min_le_right _ _)) (by positivity)
  have hg3 : (2 * (16000 : ℝ) ^ 3 + 16) / (K : ℝ) ≤ (2 * (16000 : ℝ) ^ 3 + 16) * u ^ (-η) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (K : ℝ)]
    exact mul_le_mul_of_nonneg_left (hK_neg_le_u hη_le1) (by positivity)
  have htail : (1 / 2 : ℝ) ^ (L - K) ≤ u ^ (-η) := by
    have hhalf : (1 / 2 : ℝ) ^ K ≤ (K : ℝ) ^ (-η) := by
      rw [one_div, inv_pow, Real.rpow_neg hK_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hK_pos η)
        ((Real.rpow_le_rpow_of_exponent_le hK_ge1 hη_le1).trans
          ((Real.rpow_one _).le.trans (by exact_mod_cast Nat.lt_two_pow_self.le)))
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : K ≤ L - K)).trans
      (hhalf.trans (hK_neg_le_u le_rfl))
  have hsh : 2 * g_main + (1 / 2 : ℝ) ^ (L - K) ≤ C_sh * u ^ (-η) := by
    rw [hg_eq]; dsimp [C_sh]; linarith
  exact hsh.trans ((mul_le_mul_of_nonneg_left
    (sg_rpow_neg_le_two_pow_div hu_pos hv_pos hη_pos hv_le_2u) (by positivity : 0 ≤ C_sh)).trans_eq (by ring))

/-! ## 2. Stretched Log-Log Thresholds `f(n) = exp(a * (log (log n))^κ)` (`κ ∈ (0, 2)`) -/

/-- Unconditional finite-`N` rate for `f(n) = exp(a * (log (log n))^κ)` (`a > 0`, `κ ∈ (0, 2)`). -/
theorem odd_c_stretched_loglog_nat_density_rate
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ < 2)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    let f : ℕ → ℝ := fun n => Real.exp (a * (Real.log (Real.log (n : ℝ))) ^ κ)
    ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ N : ℕ, N₀ ≤ N →
        natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
          C_eff / (Real.log (Real.log (N : ℝ))) ^ η := by
  intro f
  have _ : κ < 2 := hκ2
  have hf_tend : Filter.Tendsto f Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop ha
      ((tendsto_rpow_atTop hκ0).comp
        (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))))
  have hf_mono : ∀ {m n : ℕ}, 16 ≤ m → m ≤ n → f m ≤ f n := fun hm hmn =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sg_loglog_pos hm).le (sg_loglog_mono hm hmn) hκ0.le) ha.le)
  obtain ⟨K₀, C_p, C_tail, C₁, C₂, β, hK₀16, hCp, hCtail, hC₁, hC₂, hβ, _, hnat⟩ :=
    odd_c_explicit_critical_lp_finite_N_nat_density_rate hc_odd hc3 p hp1 hp2 f hf_tend
  let γ : ℝ := (2 - p) / (128 * p ^ 2)
  let γ_δ : ℝ := min (β * κ) (1 / 2)
  let η : ℝ := min ((1 - 1 / p) * γ_δ) γ
  let c_f : ℝ := a * (2 : ℝ) ^ (-(κ + 1))
  let C_δ : ℝ := C₁ * c_f ^ (-β) + C₂
  let C_sh : ℝ := 2 * (2 * C_p * C_δ ^ (1 - 1 / p) + 2 * C_tail * (2 : ℝ) ^ γ +
    (2 * (16000 : ℝ) ^ 3 + 16)) + 1
  have h1mp_pos : 0 < 1 - 1 / p := by linarith [(div_lt_one (by linarith : 0 < p)).mpr hp1]
  have hη_pos : 0 < η := lt_min (mul_pos h1mp_pos (lt_min (mul_pos hβ hκ0) (by norm_num))) (div_pos (by linarith) (by positivity))
  have hη_le1 : η ≤ 1 := (min_le_right _ _).trans (by dsimp [γ]; rw [div_le_one (by positivity)]; nlinarith)
  have hcap_ev : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ κ / x ^ (1 / 2 : ℝ) < 1 / a :=
    (isLittleO_log_rpow_rpow_atTop κ (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.eventually
      (Iio_mem_nhds (by positivity))
  obtain ⟨X_cap, hX_cap⟩ := Filter.eventually_atTop.mp hcap_ev
  let L_lb : ℝ := (2 * (2 : ℝ) ^ κ / a) ^ (1 / κ)
  let K₁ : ℕ := max (max K₀ (Nat.ceil X_cap + 16)) (Nat.ceil (Real.exp L_lb) + 16)
  refine ⟨max 16 (2 ^ (2 * K₁)), C_sh * (2 : ℝ) ^ η, η, le_max_left _ _,
    by positivity, hη_pos, hη_le1, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pow : 2 ^ (2 * K₁) ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hN_K0, hKL, hK_K0, hK16, hK_cap, hlogK_lb, hlogK_ge2, hlogK_le_K⟩ :=
    sg_shell_bounds rfl hN_pow hN16 hK₀16
  set K := Nat.log 2 N / 2
  have hlogK_pos : 0 < Real.log (K : ℝ) := by linarith
  have hlog_2K : Real.log ((2 ^ K : ℕ) : ℝ) = (K : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  obtain ⟨hll_lo, hll_hi⟩ := sg_log_K_mul_log2_bounds (by omega : 16 ≤ K)
  have hlogh_lb : c_f * (Real.log (K : ℝ)) ^ κ ≤
      Real.log (min (monoNatEnvelope f (2 ^ K)) (Real.exp (Real.sqrt (K : ℝ)))) := by
    have hf_lo : a * (2 : ℝ) ^ (-κ) * (Real.log (K : ℝ)) ^ κ ≤
        a * (Real.log (Real.log ((2 ^ K : ℕ) : ℝ))) ^ κ := by
      rw [hlog_2K, mul_assoc, sg_rpow_neg_half_mul hlogK_pos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hll_lo hκ0.le) ha.le
    have hf_hi : a * (Real.log (Real.log ((2 ^ K : ℕ) : ℝ))) ^ κ ≤ Real.sqrt (K : ℝ) := by
      rw [hlog_2K, Real.sqrt_eq_rpow]
      have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hll_hi hκ0.le) ha.le
      have h2 := (div_le_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) ^ (1 / 2 : ℝ)) ha).mp
        (hX_cap (K : ℝ) hK_cap).le
      linarith
    have hf_ge2 : (2 : ℝ) ≤ a * (2 : ℝ) ^ (-κ) * (Real.log (K : ℝ)) ^ κ := by
      have hrpow : 2 * (2 : ℝ) ^ κ / a ≤ (Real.log (K : ℝ)) ^ κ :=
        (by dsimp [L_lb]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ0.ne', Real.rpow_one] :
          2 * (2 : ℝ) ^ κ / a = L_lb ^ κ).trans_le (Real.rpow_le_rpow (by positivity) hlogK_lb hκ0.le)
      linarith [mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ a * (2 : ℝ) ^ (-κ)),
        sg_two_rpow_cancel (s := κ) ha.ne']
    have hh_lb : (1 / 2 : ℝ) * f (2 ^ K) ≤
        min (monoNatEnvelope f (2 ^ K)) (Real.exp (Real.sqrt (K : ℝ))) :=
      le_min (sg_monoNatEnvelope_ge_half_from16 hf_mono (by omega)
          ((by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
            (Real.exp_le_exp.mpr (hf_ge2.trans hf_lo))))
        ((by linarith [Real.exp_pos (a * (Real.log (Real.log ((2 ^ K : ℕ) : ℝ))) ^ κ)] :
          (1 / 2 : ℝ) * f (2 ^ K) ≤ f (2 ^ K)).trans (Real.exp_le_exp.mpr hf_hi))
    have hst := Real.log_le_log (by positivity) hh_lb
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hst
    have hlog_half : -(1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]; linarith [sg_log2_bounds.2]
    have hcf_eq : c_f * (Real.log (K : ℝ)) ^ κ =
        (1 / 2 : ℝ) * (a * (2 : ℝ) ^ (-κ) * (Real.log (K : ℝ)) ^ κ) := by
      dsimp [c_f]; rw [show -(κ + 1) = (-κ) + (-1) by ring, Real.rpow_add (by norm_num),
        Real.rpow_neg_one]; ring
    linarith
  have hll_le := sg_loglog_N_le_two_log_K hN16 (by omega : 16 ≤ K) (sg_logN_le_3K hN16 (by omega))
  exact (hnat N hN_K0).trans (sg_assemble_final_rate (by omega : 16 ≤ K) hKL
    hp1 hp2 hCp hCtail hC₁ hC₂ hβ (by positivity : 0 < c_f) hκ0
    (by linarith) hlogK_le_K (sg_loglog_pos hN16) hll_le hlogh_lb rfl)

/-- Unconditional finite-`N` rate for `f_a(n) = (log n)^a` (`κ = 1`, accounting for `n ≤ 16`). -/
theorem odd_c_polylog_nat_density_rate
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (a : ℝ) (ha : 0 < a) (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    let f : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ a
    ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ N : ℕ, N₀ ≤ N →
        natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
          C_eff / (Real.log (Real.log (N : ℝ))) ^ η := by
  intro f
  let f₁ : ℕ → ℝ := fun n => Real.exp (a * (Real.log (Real.log (n : ℝ))) ^ (1 : ℝ))
  obtain ⟨N₁, C₁, η, hN1_16, hC1, hη, hη1, hbd⟩ :=
    odd_c_stretched_loglog_nat_density_rate hc_odd hc3 a ha 1 (by norm_num) (by norm_num) p hp1 hp2
  have h16_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log (Real.log (N : ℝ))) ^ η / (N : ℝ) ≤ 1 / 16 := by
    have h1 := (isLittleO_log_rpow_rpow_atTop η (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    filter_upwards [h1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)),
      Filter.eventually_atTop.mpr ⟨16, fun _ h => h⟩] with N hlt hN16
    dsimp only [Function.comp_apply] at hlt
    rw [Real.rpow_one] at hlt
    have hlogN_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) :=
      sg_log_16_gt_two.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN16 : (16 : ℝ) ≤ N))
    have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sg_loglog_pos hN16).le hll_le hη.le) (by positivity)).trans hlt.le
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h16_ev
  refine ⟨max N₁ N₂, C₁ + 1, η, le_trans hN1_16 (le_max_left _ _), by linarith, hη, hη1, fun N hN => ?_⟩
  have hN_1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hN16 : 16 ≤ N := le_trans hN1_16 hN_1
  have hdiff : natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
      natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f₁) N + 16 / (N : ℝ) := by
    unfold natDensity natCount
    have hico : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by ext x; simp [Finset.mem_Ico, Finset.mem_Icc]
    rw [hico]
    have hsub : (Finset.Icc 1 N).filter
          (fun n => n ∈ OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) ⊆
        (Finset.Icc 1 N).filter
          (fun n => n ∈ OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f₁) ∪
          Finset.Icc 1 16 := by
      intro n hn; rw [Finset.mem_filter, Finset.mem_Icc] at hn
      by_cases h16 : n ≤ 16
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hn.1.1, h16⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, ?_⟩)
        have hlogn_pos : 0 < Real.log (n : ℝ) := by
          linarith [sg_log_16_gt_two.trans_le
            (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ n) : (16 : ℝ) ≤ n))]
        have heq_f : f₁ n = f n := by
          dsimp [f₁, f]; rw [Real.rpow_one, mul_comm, ← Real.rpow_def_of_pos hlogn_pos]
        exact ⟨hn.2.1, heq_f.symm ▸ hn.2.2⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [show (Finset.Icc 1 16).card = 16 by simp] at hc
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)).trans_eq (add_div _ _ _)
  have h16_le : 16 / (N : ℝ) ≤ 1 / (Real.log (Real.log (N : ℝ))) ^ η := by
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := sg_loglog_pos hN16
    have hm := (div_le_div_iff₀ (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < N)
      (by norm_num : (0 : ℝ) < 16)).mp (hN₂ N hN_2)
    exact (div_le_div_iff₀ (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < N)
      (by positivity)).mpr (by linarith)
  exact hdiff.trans ((add_le_add (hbd N hN_1) h16_le).trans_eq (by ring))

/-- Specialisation of `odd_c_polylog_nat_density_rate` at `p = 3/2`. -/
theorem odd_c_polylog_three_halves_nat_density_rate
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (a : ℝ) (ha : 0 < a) :
    let f : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ a
    ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ N : ℕ, N₀ ≤ N →
        natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
          C_eff / (Real.log (Real.log (N : ℝ))) ^ η :=
  odd_c_polylog_nat_density_rate hc_odd hc3 a ha (3 / 2) (by norm_num) (by norm_num)

/-! ## 3. Iterated-Logarithm Thresholds `f(n) = (log (log n))^a` (`a > 0`) -/

/-- Unconditional finite-`N` rate for `f(n) = (log (log n))^a` (`a > 0`). -/
theorem odd_c_loglog_pow_nat_density_rate
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (a : ℝ) (ha : 0 < a) (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    let f : ℕ → ℝ := fun n => (Real.log (Real.log (n : ℝ))) ^ a
    ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ N : ℕ, N₀ ≤ N →
        natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
          C_eff / (Real.log (Real.log (Real.log (N : ℝ)))) ^ η := by
  intro f
  have hf_tend : Filter.Tendsto f Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hf_mono : ∀ {m n : ℕ}, 16 ≤ m → m ≤ n → f m ≤ f n := fun hm hmn =>
    Real.rpow_le_rpow (sg_loglog_pos hm).le (sg_loglog_mono hm hmn) ha.le
  obtain ⟨K₀, C_p, C_tail, C₁, C₂, β, hK₀16, hCp, hCtail, hC₁, hC₂, hβ, _, hnat⟩ :=
    odd_c_explicit_critical_lp_finite_N_nat_density_rate hc_odd hc3 p hp1 hp2 f hf_tend
  let γ : ℝ := (2 - p) / (128 * p ^ 2)
  let γ_δ : ℝ := min (β * 1) (1 / 2)
  let η : ℝ := min ((1 - 1 / p) * γ_δ) γ
  let C_δ : ℝ := C₁ * (a / 2) ^ (-β) + C₂
  let C_sh : ℝ := 2 * (2 * C_p * C_δ ^ (1 - 1 / p) + 2 * C_tail * (2 : ℝ) ^ γ +
    (2 * (16000 : ℝ) ^ 3 + 16)) + 1
  have h1mp_pos : 0 < 1 - 1 / p := by linarith [(div_lt_one (by linarith : 0 < p)).mpr hp1]
  have hη_pos : 0 < η := lt_min (mul_pos h1mp_pos (lt_min (mul_pos hβ one_pos) (by norm_num))) (div_pos (by linarith) (by positivity))
  have hη_le1 : η ≤ 1 := (min_le_right _ _).trans (by dsimp [γ]; rw [div_le_one (by positivity)]; nlinarith)
  have hcap_ev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x / x ^ (1 / 2 : ℝ) < 1 / a := by
    simpa [Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.eventually
        (Iio_mem_nhds (by positivity))
  obtain ⟨X_cap, hX_cap⟩ := Filter.eventually_atTop.mp hcap_ev
  let L_lb : ℝ := max ((2 * (2 : ℝ) ^ a) ^ (1 / a)) (Real.exp (2 * (a + 1) / a))
  let K₁ : ℕ := max (max K₀ (Nat.ceil X_cap + 16)) (Nat.ceil (Real.exp L_lb) + 16)
  refine ⟨max 256 (2 ^ (2 * K₁)), C_sh * (2 : ℝ) ^ η, η,
    le_trans (by norm_num : 16 ≤ 256) (le_max_left _ _), by positivity, hη_pos, hη_le1, fun N hN => ?_⟩
  have hN256 : 256 ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans (by norm_num) hN256
  have hN_pow : 2 ^ (2 * K₁) ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hN_K0, hKL, hK_K0, hK16, hK_cap, hlogK_lb, hlogK_ge2, hlogK_le_K⟩ :=
    sg_shell_bounds rfl hN_pow hN16 hK₀16
  set K := Nat.log 2 N / 2
  have hlogK_pos : 0 < Real.log (K : ℝ) := by linarith
  have hllK_ge : 2 * (a + 1) / a ≤ Real.log (Real.log (K : ℝ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hlogK_lb)
  have hllK_ge2 : 2 ≤ Real.log (Real.log (K : ℝ)) :=
    (by rw [le_div_iff₀ ha]; linarith : (2 : ℝ) ≤ 2 * (a + 1) / a).trans hllK_ge
  have hllK_le_K : Real.log (Real.log (K : ℝ)) ≤ (K : ℝ) :=
    ((Real.log_le_sub_one_of_pos hlogK_pos).trans (by linarith)).trans hlogK_le_K
  obtain ⟨hll_lo, hll_hi⟩ := sg_log_K_mul_log2_bounds (by omega : 16 ≤ K)
  have hlog_2K : Real.log ((2 ^ K : ℕ) : ℝ) = (K : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogh_lb : (a / 2) * (Real.log (Real.log (K : ℝ))) ^ (1 : ℝ) ≤
      Real.log (min (monoNatEnvelope f (2 ^ K)) (Real.exp (Real.sqrt (K : ℝ)))) := by
    rw [Real.rpow_one]
    have hf_lo : (2 : ℝ) ^ (-a) * (Real.log (K : ℝ)) ^ a ≤ f (2 ^ K) := by
      dsimp [f]; rw [hlog_2K, sg_rpow_neg_half_mul hlogK_pos]
      exact Real.rpow_le_rpow (by positivity) hll_lo ha.le
    have hf_hi : f (2 ^ K) ≤ Real.exp (Real.sqrt (K : ℝ)) := by
      dsimp [f]; rw [hlog_2K]
      have h3 : a * Real.log (K : ℝ) ≤ Real.sqrt (K : ℝ) := by
        have hm := (div_le_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) ^ (1 / 2 : ℝ)) ha).mp
          (hX_cap (K : ℝ) hK_cap).le
        rw [Real.sqrt_eq_rpow]; linarith
      exact (Real.rpow_le_rpow (by linarith) hll_hi ha.le).trans
        ((Real.rpow_le_rpow hlogK_pos.le hlogK_le_K ha.le).trans (by
          rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < K by omega)), mul_comm]
          exact Real.exp_le_exp.mpr h3))
    have hf_ge2 : 2 ≤ f (2 ^ K) := by
      have hrpow : 2 * (2 : ℝ) ^ a ≤ (Real.log (K : ℝ)) ^ a :=
        (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one] :
          2 * (2 : ℝ) ^ a = ((2 * (2 : ℝ) ^ a) ^ (1 / a)) ^ a).trans_le
          (Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans hlogK_lb) ha.le)
      linarith [mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ (2 : ℝ) ^ (-a)),
        sg_two_rpow_cancel (a := 1) (s := a) one_ne_zero]
    have hst := Real.log_le_log (by positivity) (le_min
      ((mul_le_mul_of_nonneg_left hf_lo (by norm_num)).trans
        (sg_monoNatEnvelope_ge_half_from16 hf_mono (by omega) hf_ge2))
      ((by linarith [Real.exp_pos (Real.sqrt (K : ℝ))] :
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (-a) * (Real.log (K : ℝ)) ^ a) ≤ f (2 ^ K)).trans hf_hi))
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by norm_num), Real.log_rpow hlogK_pos] at hst
    have hlog_half : -(1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]; linarith [sg_log2_bounds.2]
    have ha_ll : 2 * (a + 1) ≤ a * Real.log (Real.log (K : ℝ)) := by
      have := (div_le_iff₀ ha).mp hllK_ge; linarith
    nlinarith [sg_log2_bounds.2]
  have hll_le_sq : Real.log (Real.log (N : ℝ)) ≤ (Real.log (K : ℝ)) ^ 2 := by
    nlinarith [sg_loglog_N_le_two_log_K hN16 (by omega : 16 ≤ K) (sg_logN_le_3K hN16 (by omega))]
  have hlll_le : Real.log (Real.log (Real.log (N : ℝ))) ≤ 2 * Real.log (Real.log (K : ℝ)) :=
    (Real.log_le_log (sg_loglog_pos hN16) hll_le_sq).trans_eq (by rw [Real.log_pow]; norm_num)
  exact (hnat N hN_K0).trans (sg_assemble_final_rate (by omega : 16 ≤ K) hKL
    hp1 hp2 hCp hCtail hC₁ hC₂ hβ (by positivity : 0 < a / 2) one_pos
    (by linarith) hllK_le_K (sg_logloglog_pos hN256) hlll_le hlogh_lb rfl)

/-! ## 4. Track A5 Critical `L^2` Endpoint on Polylogarithmic Thresholds & Comparisons -/

/-- Unconditional Track A5 critical `p = 2` endpoint instantiated on `f_a(n) = (log n)^a`. -/
theorem odd_c_polylog_critical_l2_shell_rate_uncond :
    ∃ C_0 C_1 : ℝ, 0 < C_0 ∧ 0 < C_1 ∧
      ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        ∀ (a : ℝ), 0 < a →
          let f : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ a
          ∀ (δ ε : ℝ), 0 < δ → δ ≤ 1 → 0 < ε →
            ∀ᶠ K in Filter.atTop,
              dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
                C_0 * δ ^ (1 / 2 : ℝ) *
                  Real.exp (C_1 * Real.log (2 + δ⁻¹) / Real.log (2 + Real.log (2 + δ⁻¹))) + ε := by
  obtain ⟨C_0, C_1, hC0, hC1, hend⟩ := odd_c_critical_l2_subpoly_endpoint_uncond
  refine ⟨C_0, C_1, hC0, hC1, fun {c} hc_odd hc3 a ha δ ε hδ hδ1 hε => ?_⟩
  let f : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ a
  have hf_tend : Filter.Tendsto f Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_zero : HasLogDensityZero
      (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f)) :=
    (odd_c_tao_remark_1_16_unconditional hc_odd hc3).2.2.1 (monoNatEnvelope f)
      ((monoNatEnvelope_monotone_and_exceptional_subset f).2.2 hf_tend)
  exact hend hc_odd hc3 f δ ε hδ hδ1 hε
    ((hlog_zero.eventually (Iio_mem_nhds hδ)).mono fun _ h => h.le)

/-- The Track A5 critical `p = 2` sub-polynomial factor is bounded by `δ^(1/2 - ε)` for every
`ε > 0` once `δ > 0` is sufficiently small, surpassing every `p ∈ (1, 2)` ceiling `1 - 1/p < 1/2`. -/
theorem critical_l2_subpoly_dominates_every_lp_exponent
    {C_0 C_1 ε : ℝ} (hC0 : 0 < C_0) (hC1 : 0 < C_1) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        C_0 * δ ^ (1 / 2 : ℝ) *
          Real.exp (C_1 * Real.log (2 + δ⁻¹) / Real.log (2 + Real.log (2 + δ⁻¹))) ≤
          δ ^ (1 / 2 - ε) := by
  let U : ℝ := max (Real.exp (4 * C_1 / ε)) (4 * max 0 (Real.log C_0) / ε + 2)
  have hU_ge2 : 2 ≤ U := le_trans (by linarith [show 0 ≤ 4 * max 0 (Real.log C_0) / ε by positivity]) (le_max_right _ _)
  refine ⟨min (1 / 2) (Real.exp (-U)), lt_min (by norm_num) (Real.exp_pos _), min_le_left _ _, fun δ hδ hδ_le => ?_⟩
  have hδ_half : δ ≤ 1 / 2 := hδ_le.trans (min_le_left _ _)
  have hdinv_ge2 : (2 : ℝ) ≤ δ⁻¹ := by
    have := mul_le_mul_of_nonneg_right hδ_half (inv_pos.mpr hδ).le; rw [mul_inv_cancel₀ hδ.ne'] at this; linarith
  have hU_le_log : U ≤ Real.log (δ⁻¹) := by
    have hm := mul_le_mul_of_nonneg_left (hδ_le.trans (min_le_right _ _)) (Real.exp_pos U).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos U)
      ((by field_simp [hδ.ne'] : Real.exp U = (Real.exp U * δ) * δ⁻¹).trans_le
        ((mul_le_mul_of_nonneg_right hm (inv_pos.mpr hδ).le).trans_eq (one_mul _)))
  let L : ℝ := Real.log (2 + δ⁻¹)
  have hL_ge_U : U ≤ L := hU_le_log.trans (Real.log_le_log (by positivity) (by linarith))
  have hL_le_2log : L ≤ 2 * Real.log (δ⁻¹) :=
    (Real.log_le_log (by positivity) (by nlinarith : 2 + δ⁻¹ ≤ δ⁻¹ * δ⁻¹)).trans_eq
      (by rw [Real.log_mul (by positivity) (by positivity)]; ring)
  have hLL_ge : 4 * C_1 / ε ≤ Real.log (2 + L) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans (hL_ge_U.trans (by linarith : L ≤ 2 + L)))
  have hlogC0_le : Real.log C_0 ≤ (ε / 2) * Real.log (δ⁻¹) := by
    have h1 := (div_le_iff₀ hε).mp ((by linarith [le_max_right (Real.exp (4 * C_1 / ε)) (4 * max 0 (Real.log C_0) / ε + 2)] :
      4 * max 0 (Real.log C_0) / ε ≤ U).trans hU_le_log)
    linarith [le_max_right 0 (Real.log C_0), mul_nonneg (by positivity : 0 ≤ ε / 4) (by linarith : 0 ≤ Real.log (δ⁻¹))]
  have hterm2_le : C_1 * L / Real.log (2 + L) ≤ (ε / 2) * Real.log (δ⁻¹) := by
    have h1 : C_1 / Real.log (2 + L) ≤ ε / 4 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hLL_ge)]; linarith [(div_le_iff₀ hε).mp hLL_ge]
    exact ((by ring : C_1 * L / Real.log (2 + L) = (C_1 / Real.log (2 + L)) * L).trans_le
      (mul_le_mul h1 hL_le_2log (by linarith) (by positivity))).trans_eq (by ring)
  have hpow_le : C_0 * Real.exp (C_1 * L / Real.log (2 + L)) ≤ δ ^ (-ε) := by
    have he := Real.exp_le_exp.mpr (by linarith : Real.log C_0 + C_1 * L / Real.log (2 + L) ≤ ε * Real.log (δ⁻¹))
    rw [Real.exp_add, Real.exp_log hC0] at he
    exact he.trans_eq (by
      rw [mul_comm, ← Real.rpow_def_of_pos (inv_pos.mpr hδ), Real.inv_rpow hδ.le, Real.rpow_neg hδ.le])
  calc C_0 * δ ^ (1 / 2 : ℝ) * Real.exp (C_1 * L / Real.log (2 + L))
      = δ ^ (1 / 2 : ℝ) * (C_0 * Real.exp (C_1 * L / Real.log (2 + L))) := by ring
    _ ≤ δ ^ (1 / 2 : ℝ) * δ ^ (-ε) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = δ ^ (1 / 2 - ε) := by rw [← Real.rpow_add hδ]; rfl

/-- Every stretched log-log threshold `exp(a * (log (log n))^κ)` (`a > 0`, `κ ∈ (0, 2)`) stays
eventually below `PT #237`'s quasi-polylogarithmic threshold `exp(2^30 * (log (log n))^2)`. -/
theorem odd_c_stretched_loglog_below_pt237 {a κ : ℝ} (ha : 0 < a) (hκ2 : κ < 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (a * (Real.log (Real.log (n : ℝ))) ^ κ) ≤
        Real.exp ((2 : ℝ) ^ (30 : ℕ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℕ)) := by
  have hll_tend : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h2m : 0 < 2 - κ := sub_pos.mpr hκ2
  let M : ℝ := max 1 ((a / (2 : ℝ) ^ (30 : ℕ)) ^ (1 / (2 - κ)))
  filter_upwards [hll_tend.eventually (Filter.eventually_ge_atTop M)] with n hn
  set u := Real.log (Real.log (n : ℝ))
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hn
  have hpow_ge : a / (2 : ℝ) ^ (30 : ℕ) ≤ u ^ (2 - κ) :=
    (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2m.ne', Real.rpow_one] :
      a / (2 : ℝ) ^ (30 : ℕ) = ((a / (2 : ℝ) ^ (30 : ℕ)) ^ (1 / (2 - κ))) ^ (2 - κ)).trans_le
      (Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hn) h2m.le)
  have hmul : a ≤ (2 : ℝ) ^ (30 : ℕ) * u ^ (2 - κ) := by linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (30 : ℕ))).mp hpow_ge]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq
    (by rw [mul_assoc, ← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_two]))

/-- Every `C_eff / (log (log N))^η` rate (`η > 0`) eventually dominates every
`1 / (log (log (log N)))^r` rate (`r ≥ 1`). -/
theorem loglog_rate_dominates_iter_loglog_rate {C_eff η : ℝ} (hC : 0 < C_eff) (hη : 0 < η)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ N : ℕ in Filter.atTop,
      C_eff / (Real.log (Real.log (N : ℝ))) ^ η ≤ 1 / (Real.log (Real.log (Real.log (N : ℝ)))) ^ r := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (r : ℝ) hη).tendsto_div_nhds_zero.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [h1.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / C_eff)),
    Filter.eventually_atTop.mpr ⟨256, fun _ h => h⟩] with N hlt hN256
  dsimp only [Function.comp_apply] at hlt
  rw [Real.rpow_natCast] at hlt
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := sg_loglog_pos (by omega)
  have hlll_pos : 0 < Real.log (Real.log (Real.log (N : ℝ))) := sg_logloglog_pos hN256
  have hmul := (div_le_div_iff₀ (by positivity : (0 : ℝ) < (Real.log (Real.log (N : ℝ))) ^ η) hC).mp hlt.le
  have _ : 1 ≤ r := hr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ## 5. Principal Zero-Premise Verification Bundle (`PT #301`) -/

/-- Principal zero-premise verification bundle (`PT #301`) uniting slow-growth finite-`N` rates
below `PT #237`, Track A5 critical `p = 2` endpoint on `(log n)^a`, `3x + 5` witnesses, `c = 3`
degeneracy, `5x + 1` contrast (`mulLpPhi 5`), and `collatz_conjecture_closed = false`. -/
theorem odd_c_slow_growth_quant_nat_density_rate_core :
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∀ (a : ℝ), 0 < a → ∀ (κ : ℝ), 0 < κ → κ < 2 →
        ∀ (p : ℝ), 1 < p → p < 2 →
          let f : ℕ → ℝ := fun n => Real.exp (a * (Real.log (Real.log (n : ℝ))) ^ κ)
          ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
            ∀ N : ℕ, N₀ ≤ N →
              natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
                C_eff / (Real.log (Real.log (N : ℝ))) ^ η) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∀ (a : ℝ), 0 < a →
        let f : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ a
        ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
          (∀ N : ℕ, N₀ ≤ N →
            natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
              C_eff / (Real.log (Real.log (N : ℝ))) ^ η) ∧
          (∀ (r : ℕ), 1 ≤ r →
            ∀ᶠ N : ℕ in Filter.atTop,
              C_eff / (Real.log (Real.log (N : ℝ))) ^ η ≤
                1 / (Real.log (Real.log (Real.log (N : ℝ)))) ^ r)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∀ (a : ℝ), 0 < a → ∀ (p : ℝ), 1 < p → p < 2 →
        let f : ℕ → ℝ := fun n => (Real.log (Real.log (n : ℝ))) ^ a
        ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
          ∀ N : ℕ, N₀ ≤ N →
            natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
              C_eff / (Real.log (Real.log (Real.log (N : ℝ)))) ^ η) ∧
    (∃ C_0 C_1 : ℝ, 0 < C_0 ∧ 0 < C_1 ∧
      ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        ∀ (a : ℝ), 0 < a →
          let f : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ a
          ∀ (δ ε : ℝ), 0 < δ → δ ≤ 1 → 0 < ε →
            ∀ᶠ K in Filter.atTop,
              dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
                C_0 * δ ^ (1 / 2 : ℝ) *
                  Real.exp (C_1 * Real.log (2 + δ⁻¹) / Real.log (2 + Real.log (2 + δ⁻¹))) + ε) ∧
    (∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
      collatzOrbitAbsMinC 5 1 ≤ 1 ∧ collatzOrbitAbsMinC 5 19 ≤ 19 ∧
      collatzOrbitAbsMinC 5 23 ≤ 23 ∧
      ((collatzShortcutInt 5)^[3] 1 = 1 ∧ (collatzShortcutInt 5)^[5] 19 = 19 ∧
        (collatzShortcutInt 5)^[5] 23 = 23) ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → collatzOrbitAbsMinC 5 n ≤ 23 →
        (collatzOrbitAbsMinC 5 n : ℝ) < f n) ∧
    (1 ∈ periodicSeedSetC 5 ∧ 5 ∈ periodicSeedSetC 5 ∧
      19 ∈ periodicSeedSetAboveC 5 ∧ 23 ∈ periodicSeedSetAboveC 5) ∧
    (symRepAtC 5 13 13 0 1 ≠ 0 ∧ symRepAtC 3 13 13 0 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) = 0) ∧
    (mulLpPhi 5 2 = 5 / 3 ∧ ∀ p : ℝ, 1 < p → 1 < mulLpPhi 5 p) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hc_odd hc3 a ha κ hκ0 hκ2 p hp1 hp2 =>
     odd_c_stretched_loglog_nat_density_rate hc_odd hc3 a ha κ hκ0 hκ2 p hp1 hp2,
   fun hc_odd hc3 a ha =>
     let ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, hbd⟩ :=
       odd_c_polylog_three_halves_nat_density_rate hc_odd hc3 a ha
     ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, hbd,
       fun r hr => loglog_rate_dominates_iter_loglog_rate hC hη r hr⟩,
   fun hc_odd hc3 a ha p hp1 hp2 =>
     odd_c_loglog_pow_nat_density_rate hc_odd hc3 a ha p hp1 hp2,
   odd_c_polylog_critical_l2_shell_rate_uncond,
   five_trap_witnesses_compatible_with_nat_density_one,
   five_periodic_seed_witnesses_and_frontier_compatibility.1,
   ⟨proposition_117_five_trap_and_c3_witness.2.2.1.1,
    proposition_117_five_trap_and_c3_witness.2.2.1.2⟩,
   ⟨syracuse_ifs_lp_phase_transition_odd_c_vs_five_foil.2.2.2.2.2.2.1,
    syracuse_ifs_lp_phase_transition_odd_c_vs_five_foil.2.2.2.2.2.2.2⟩,
   ⟨false, rfl⟩⟩

end
end PostTaoBridge.OddCSlowGrowthQuantNatDensityRateCore

/- APAF Bioinformatics | OddCSlowGrowthQuantNatDensityRateCore.lean | Approved | 2026-12-27 -/
