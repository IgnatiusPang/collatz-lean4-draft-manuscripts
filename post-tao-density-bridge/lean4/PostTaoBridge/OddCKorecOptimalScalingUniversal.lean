/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCKorecOptimalScalingBase

/-!
# Optimal Single-Shot `2`-Adic Korec Universal Scaling (`PT #314` Universal)

Single-shot horizon definitions (`kEta`, `etaOfPEps`, `M0OfEta`, `X0Korec`, `SKorecSet`),
dyadic-shell union-bound helpers, and the universal all-odd `p ≥ 3`, all-odd `c ≥ 1`
optimal single-shot `2`-adic Korec two-sided scaling theorem (`log_4 p`) with convergent
reciprocal sum `≤ 384/η² + 4608/η⁴`, `O_ε(1 / log(N + 1))` Tao logarithmic density, and
all-`σ ∈ [0, 1)` Dirichlet density-`1`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCKorecOptimalScalingBase

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
open PostTaoBridge.OddCUniversalPAndLogDensityBase

/-! ## 1. Single-Shot Horizon & `N`-Independent Scaling Set Definitions -/

/-- Parametric single-shot `2`-adic horizon `k_η(x) = ⌊((1 - η) / 2) * Nat.log 2 x⌋`. -/
noncomputable def kEta (η : ℝ) (x : ℕ) : ℕ :=
  Nat.floor (((1 - η) / 2) * (Nat.log 2 x : ℝ))

/-- Optimal deviation parameter `η(p, ε) = min(1/4, ε / (2 * (log_4 p + 1)))`. -/
noncomputable def etaOfPEps (p : ℕ) (ε : ℝ) : ℝ :=
  min (1 / 4) (ε / (2 * (Real.log (p : ℝ) / Real.log 4 + 1)))

/-- Minimum dyadic shell index `M_0(η) = max(4, ⌈4 / η⌉)`. -/
noncomputable def M0OfEta (η : ℝ) : ℕ :=
  max 4 (Nat.ceil (4 / η))

/-- Explicit starting threshold `X_0(p, c, ε)`. -/
noncomputable def X0Korec (p c : ℕ) (ε : ℝ) : ℕ :=
  max (2 ^ M0OfEta (etaOfPEps p ε))
    (max (Nat.ceil ((8 * (c : ℝ)) ^ (2 / ε))) (Nat.ceil ((p : ℝ) ^ (3 / ε))))

/-- `N`-independent good set for the two-sided Korec critical-exponent scaling limit. -/
def SKorecSet (p c : ℕ) (ε : ℝ) : Set ℕ :=
  {x : ℕ | X0Korec p c ε ≤ x → x % 2 = 1 →
    (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 - ε) ≤
      ((syrOddStepP p c)^[kEta (etaOfPEps p ε) x] x : ℝ) ∧
    ((syrOddStepP p c)^[kEta (etaOfPEps p ε) x] x : ℝ) ≤
      (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε)}

lemma etaOfPEps_spec {p : ℕ} {ε : ℝ} (hp3 : 3 ≤ p) (hε : 0 < ε) :
    0 < etaOfPEps p ε ∧ etaOfPEps p ε ≤ 1 / 4 ∧
    etaOfPEps p ε * (Real.log (p : ℝ) / Real.log 4 + 1) ≤ ε / 2 := by
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hd : 0 < 2 * (Real.log (p : ℝ) / Real.log 4 + 1) := by positivity
  refine ⟨lt_min (by norm_num) (div_pos hε hd), min_le_left _ _, ?_⟩
  calc etaOfPEps p ε * (Real.log (p : ℝ) / Real.log 4 + 1)
      ≤ (ε / (2 * (Real.log (p : ℝ) / Real.log 4 + 1))) *
          (Real.log (p : ℝ) / Real.log 4 + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = ε / 2 := by field_simp [(by positivity : Real.log (p : ℝ) / Real.log 4 + 1 ≠ 0)]

lemma kEta_shell_bounds {M : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hM : M0OfEta η ≤ M) :
    let k := Nat.floor (((1 - η) / 2) * (M : ℝ))
    1 ≤ k ∧ 2 * k ≤ M ∧
    Nat.ceil ((2 - η) * (k : ℝ)) ≤ Nat.floor ((2 + η) * (k : ℝ)) ∧
    Nat.floor ((2 + η) * (k : ℝ)) ≤ M ∧
    η ^ 2 * (M : ℝ) / 24 - 1 ≤ η ^ 2 * (k : ℝ) / 6 ∧
    (∀ x ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)), kEta η x = k) := by
  intro k
  have hM4 : 4 ≤ M := le_trans (le_max_left _ _) hM
  have hMc : 4 / η ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hM)
  have hηM : 4 ≤ η * (M : ℝ) := by linarith [(div_le_iff₀ hη0).mp hMc]
  have hk_lb : ((1 - η) / 2) * (M : ℝ) - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (((1 - η) / 2) * (M : ℝ)); linarith
  have hk_ub : (k : ℝ) ≤ ((1 - η) / 2) * (M : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg M))
  have hM_r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
  have hk1 : 1 ≤ k := Nat.le_floor (by nlinarith)
  have h2k : 2 * k ≤ M := by
    have : (2 * k : ℝ) ≤ (M : ℝ) := by nlinarith
    exact_mod_cast this
  have hlo_hi : Nat.ceil ((2 - η) * (k : ℝ)) ≤ Nat.floor ((2 + η) * (k : ℝ)) := by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hgap : 1 ≤ 2 * η * (k : ℝ) := by nlinarith
    have hc_lt : (Nat.ceil ((2 - η) * (k : ℝ)) : ℝ) < (2 - η) * (k : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by nlinarith)
    have hf_gt : (2 + η) * (k : ℝ) - 1 < (Nat.floor ((2 + η) * (k : ℝ)) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((2 + η) * (k : ℝ))]
    have hlt_r : (Nat.ceil ((2 - η) * (k : ℝ)) : ℝ) < (Nat.floor ((2 + η) * (k : ℝ)) : ℝ) + 1 := by
      linarith
    have hlt_n : Nat.ceil ((2 - η) * (k : ℝ)) < Nat.floor ((2 + η) * (k : ℝ)) + 1 := by
      exact_mod_cast hlt_r
    omega
  have hhi_M : Nat.floor ((2 + η) * (k : ℝ)) ≤ M := Nat.floor_le_of_le (by nlinarith)
  have hrate : η ^ 2 * (M : ℝ) / 24 - 1 ≤ η ^ 2 * (k : ℝ) / 6 := by
    have h38 : (3 : ℝ) / 8 * (M : ℝ) - 1 ≤ (k : ℝ) := by nlinarith
    have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
    have hη2_le : η ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith
  have hconst : ∀ x ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)), kEta η x = k := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hx
    have hlog : Nat.log 2 x = M :=
      Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨h1, h2⟩
    simp [kEta, hlog, k]
  exact ⟨hk1, h2k, hlo_hi, hhi_M, hrate, hconst⟩

lemma dyadicShell_card_le_of_bad_count {E : Set ℕ} {bad : Finset ℕ} {M : ℕ} {r : ℝ}
    (hsub : dyadicShell E M ⊆ bad)
    (hbad : (bad.card : ℝ) ≤ ((2 ^ (M + 1) - 1 : ℕ) : ℝ) * r) :
    dyadicShellDensity E M ≤ 2 * r := by
  have hN_le : ((2 ^ (M + 1) - 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ M := by
    have : 2 ^ (M + 1) - 1 ≤ 2 * 2 ^ M := by rw [pow_succ']; omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hr0 : 0 ≤ r := by
    by_contra hlt; push Not at hlt
    have hNm_pos : (0 : ℝ) < ((2 ^ (M + 1) - 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ (M + 1) - 1 := by
        have := Nat.one_le_pow M 2 (by decide); rw [pow_succ']; omega
      exact_mod_cast this
    have : (bad.card : ℝ) < 0 := lt_of_le_of_lt hbad (mul_neg_of_pos_of_neg hNm_pos hlt)
    linarith [Nat.cast_nonneg (α := ℝ) bad.card]
  unfold dyadicShellDensity
  rw [div_le_iff₀ hpos]
  calc ((dyadicShell E M).card : ℝ)
      ≤ (bad.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((2 ^ (M + 1) - 1 : ℕ) : ℝ) * r := hbad
    _ ≤ (2 * (2 : ℝ) ^ M) * r := mul_le_mul_of_nonneg_right hN_le hr0
    _ = 2 * r * (2 : ℝ) ^ M := by ring

lemma geom_carry_sum_le_of_suffix {p c k x : ℕ} {δ β : ℝ} {NM : ℝ}
    (hp : 1 ≤ p) (hβ0 : 0 ≤ β) (hNM : 0 < NM) (hNM_le : NM ≤ 2 * (x : ℝ)) (hβ1 : β ≤ 1)
    (hsuf : ∀ r ∈ Finset.Icc 1 k,
      (2 - δ) * (r : ℝ) - β * (Real.log NM / Real.log 2) ≤
        ((syrValSumP p c x k - syrValSumP p c x (k - r) : ℕ) : ℝ)) :
    (syrTupleCP p c x k : ℝ) / (2 : ℝ) ^ syrValSumP p c x k ≤
      (2 * (c : ℝ) / (p : ℝ)) * (x : ℝ) ^ β *
        ∑ r ∈ Finset.Icc 1 k, ((p : ℝ) * (2 : ℝ) ^ δ / 4) ^ r := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hNM_rpow : (2 : ℝ) ^ (β * (Real.log NM / Real.log 2)) = NM ^ β := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log hNM]
  have hNM_ub : NM ^ β ≤ 2 * (x : ℝ) ^ β := by
    calc NM ^ β ≤ (2 * (x : ℝ)) ^ β := Real.rpow_le_rpow hNM.le hNM_le hβ0
      _ = (2 : ℝ) ^ β * (x : ℝ) ^ β := Real.mul_rpow (by norm_num) (Nat.cast_nonneg x)
      _ ≤ 2 * (x : ℝ) ^ β := by
          have : (2 : ℝ) ^ β ≤ 2 := by
            simpa [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1
          exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [syrTupleCP_eq_sum]; push_cast
  rw [mul_div_assoc, Finset.sum_div]
  have hshift : ∑ i ∈ Finset.range k,
        (p : ℝ) ^ i * (2 : ℝ) ^ syrValSumP p c x (k - 1 - i) / (2 : ℝ) ^ syrValSumP p c x k =
      (1 / (p : ℝ)) * ∑ r ∈ Finset.Icc 1 k,
        (p : ℝ) ^ r / (2 : ℝ) ^ (syrValSumP p c x k - syrValSumP p c x (k - r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => i + 1)
      (fun i hi => by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ h => by omega)
      (fun r hr => ⟨r - 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega, by
        simp only [Finset.mem_Icc] at hr; omega⟩) ?_
    intro i hi; simp only [Finset.mem_range] at hi
    have hsub_idx : k - 1 - i = k - (i + 1) := by omega
    have hmono := syrValSumP_mono (p := p) (c := c) (x := x) (Nat.sub_le k (i + 1))
    have h2eq : (2 : ℝ) ^ syrValSumP p c x k =
        (2 : ℝ) ^ syrValSumP p c x (k - (i + 1)) *
          (2 : ℝ) ^ (syrValSumP p c x k - syrValSumP p c x (k - (i + 1))) := by
      rw [← pow_add, Nat.add_sub_of_le hmono]
    rw [hsub_idx, h2eq, pow_succ']
    field_simp [hp_pos.ne', (show (2 : ℝ) ^ syrValSumP p c x (k - (i + 1)) ≠ 0 by positivity),
      (show (2 : ℝ) ^ (syrValSumP p c x k - syrValSumP p c x (k - (i + 1))) ≠ 0 by positivity)]
  rw [hshift]
  have hsum_le : ∑ r ∈ Finset.Icc 1 k,
        (p : ℝ) ^ r / (2 : ℝ) ^ (syrValSumP p c x k - syrValSumP p c x (k - r)) ≤
      NM ^ β * ∑ r ∈ Finset.Icc 1 k, ((p : ℝ) * (2 : ℝ) ^ δ / 4) ^ r := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
    have hden_lb : (2 : ℝ) ^ ((2 - δ) * (r : ℝ) - β * (Real.log NM / Real.log 2)) ≤
        (2 : ℝ) ^ (syrValSumP p c x k - syrValSumP p c x (k - r)) := by
      rw [← Real.rpow_natCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hsuf r hr)
    refine le_trans (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r)
      (by positivity) hden_lb) (le_of_eq ?_)
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hNM_rpow, div_mul_eq_div_div, div_inv_eq_mul,
      show (2 : ℝ) ^ ((2 - δ) * (r : ℝ)) = ((2 : ℝ) ^ (2 - δ)) ^ r by
        rw [← Real.rpow_natCast _ r, ← Real.rpow_mul (by norm_num)],
      show (p : ℝ) ^ r / ((2 : ℝ) ^ (2 - δ)) ^ r = ((p : ℝ) / (2 : ℝ) ^ (2 - δ)) ^ r by
        rw [← div_pow],
      show (p : ℝ) / (2 : ℝ) ^ (2 - δ) = (p : ℝ) * (2 : ℝ) ^ δ / 4 by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        field_simp [(by positivity : (2 : ℝ) ^ δ ≠ 0)]]
    ring
  calc (c : ℝ) * ((1 / (p : ℝ)) * ∑ r ∈ Finset.Icc 1 k,
          (p : ℝ) ^ r / (2 : ℝ) ^ (syrValSumP p c x k - syrValSumP p c x (k - r)))
      ≤ (c : ℝ) * ((1 / (p : ℝ)) * (NM ^ β *
          ∑ r ∈ Finset.Icc 1 k, ((p : ℝ) * (2 : ℝ) ^ δ / 4) ^ r)) := by gcongr
    _ ≤ (c : ℝ) * ((1 / (p : ℝ)) * ((2 * (x : ℝ) ^ β) *
          ∑ r ∈ Finset.Icc 1 k, ((p : ℝ) * (2 : ℝ) ^ δ / 4) ^ r)) := by gcongr
    _ = (2 * (c : ℝ) / (p : ℝ)) * (x : ℝ) ^ β *
          ∑ r ∈ Finset.Icc 1 k, ((p : ℝ) * (2 : ℝ) ^ δ / 4) ^ r := by ring

lemma p3_q_le_nine_tenths {δ : ℝ} (hδ1 : δ ≤ 1 / 4) :
    (3 : ℝ) * (2 : ℝ) ^ δ / 4 ≤ 9 / 10 := by
  have h1 : (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
  have h2 : ((3 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 ≤ ((36 : ℝ) / 10) ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : (3 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 36 / 10 := by
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by norm_num) (by decide : 4 ≠ 0); linarith
  linarith

lemma log2_p_div_two_eq_log4 (p : ℕ) :
    Real.log (p : ℝ) / Real.log 2 / 2 = Real.log (p : ℝ) / Real.log 4 := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hlog4]; ring

lemma p3_log2_bounds :
    (3 : ℝ) / 2 < Real.log 3 / Real.log 2 ∧
    Real.log 3 / Real.log 2 < 7 / 4 ∧
    (4 : ℝ) / 3 < Real.log 3 / Real.log 2 ∧
    (1 : ℝ) / 2 < Real.log 3 / Real.log 4 ∧
    Real.log 3 / Real.log 4 < 83 / 104 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog_pow_lt : ∀ {a b : ℝ} {m n : ℕ}, 0 < a → 0 < b → a ^ m < b ^ n →
      (m : ℝ) * Real.log a < (n : ℝ) * Real.log b := fun ha hb h => by
    have := Real.log_lt_log (pow_pos ha _) h
    rwa [Real.log_pow, Real.log_pow] at this
  have h1 : 3 / 2 < Real.log 3 / Real.log 2 := by
    have := hlog_pow_lt (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (2 : ℝ) ^ 3 < 3 ^ 2)
    rw [lt_div_iff₀ hl2]; norm_num at this; linarith
  have h2 : Real.log 3 / Real.log 2 < 7 / 4 := by
    have := hlog_pow_lt (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (3 : ℝ) ^ 4 < 2 ^ 7)
    rw [div_lt_iff₀ hl2]; norm_num at this; linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h4 : 1 / 2 < Real.log 3 / Real.log 4 := by
    rw [hlog4, lt_div_iff₀ (by linarith)]
    have := (lt_div_iff₀ hl2).mp h1; linarith
  have h5 : Real.log 3 / Real.log 4 < 83 / 104 := by
    have := hlog_pow_lt (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (3 : ℝ) ^ 52 < 2 ^ 83)
    rw [hlog4, div_lt_iff₀ (by linarith)]; norm_num at this; linarith
  exact ⟨h1, h2, by linarith, h4, h5⟩

lemma p5_log2_gt_nine_fourths {p : ℕ} (hp5 : 5 ≤ p) :
    (9 : ℝ) / 4 < Real.log (p : ℝ) / Real.log 2 ∧ 1 < Real.log (p : ℝ) / Real.log 4 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ 9 < (p : ℝ) ^ 4 := by
    calc (2 : ℝ) ^ 9 < (5 : ℝ) ^ 4 := by norm_num
      _ ≤ (p : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp5) 4
  have hl := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hl; norm_num at hl
  have h1 : 9 / 4 < Real.log (p : ℝ) / Real.log 2 := (lt_div_iff₀ hl2).mpr (by linarith)
  exact ⟨h1, by rw [← log2_p_div_two_eq_log4]; linarith⟩

lemma shell_bad_union_bound {p c M : ℕ} {δ β : ℝ}
    (hp_odd : p % 2 = 1) (hc_odd : c % 2 = 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hβ0 : 0 < β) (hM4 : 4 ≤ M)
    (k : ℕ) (hk1 : 1 ≤ k)
    (hlo_le : Nat.ceil ((2 - δ) * (k : ℝ)) ≤ M)
    (hhi_le : Nat.floor ((2 + δ) * (k : ℝ)) ≤ M) :
    let NM := 2 ^ (M + 1) - 1
    let Slo := Nat.ceil ((2 - δ) * (k : ℝ))
    let Shi := Nat.floor ((2 + δ) * (k : ℝ))
    let bad := ((Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ Shi ≤ syrValSumP p c x k)) ∪
      ((Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Slo)) ∪
      ((Finset.Icc 1 k).biUnion fun r =>
        (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Shi ∧
          ((syrValSumP p c x k - syrValSumP p c x (k - r) : ℕ) : ℝ) <
            (2 - δ) * (r : ℝ) - β * (Real.log (NM : ℝ) / Real.log 2)))
    (bad.card : ℝ) ≤ (NM : ℝ) * ((2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 6)) +
      (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 4)) + (k : ℝ) * (NM : ℝ) ^ (-(δ * β / 2))) := by
  intro NM Slo Shi bad
  have hNM16 : 16 ≤ NM := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 5 ≤ M + 1)
    dsimp [NM]; omega
  have hlogNM : Nat.log 2 NM = M := by
    have h1 : 2 ^ M ≤ NM := by
      have := Nat.one_le_pow M 2 (by decide); dsimp [NM]; rw [pow_succ']; omega
    have h2 : NM < 2 ^ (M + 1) := by
      have := Nat.one_le_pow (M + 1) 2 (by decide); dsimp [NM]; omega
    exact Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨h1, h2⟩
  have hch := all_odd_p_two_sided_valsum_chernoff hp_odd hc_odd hk1 hδ0 hδ1 hNM16
    (hlogNM.symm ▸ hlo_le) (hlogNM.symm ▸ hhi_le)
  let s1 := (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ Shi ≤ syrValSumP p c x k)
  let s2 := (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Slo)
  let f3 : ℕ → Finset ℕ := fun r =>
    (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Shi ∧
      ((syrValSumP p c x k - syrValSumP p c x (k - r) : ℕ) : ℝ) <
        (2 - δ) * (r : ℝ) - β * (Real.log (NM : ℝ) / Real.log 2))
  have hcu : (bad.card : ℝ) ≤ (s1.card : ℝ) + (s2.card : ℝ) + ∑ r ∈ Finset.Icc 1 k, ((f3 r).card : ℝ) := by
    have h1 : bad.card ≤ (s1 ∪ s2).card + ((Finset.Icc 1 k).biUnion f3).card := Finset.card_union_le _ _
    have h2 : (s1 ∪ s2).card ≤ s1.card + s2.card := Finset.card_union_le _ _
    have h3 : ((Finset.Icc 1 k).biUnion f3).card ≤ ∑ r ∈ Finset.Icc 1 k, (f3 r).card :=
      Finset.card_biUnion_le
    exact_mod_cast le_trans h1 (Nat.add_le_add h2 h3)
  have hbi : ∑ r ∈ Finset.Icc 1 k, ((f3 r).card : ℝ) ≤
      (k : ℝ) * ((NM : ℝ) * (NM : ℝ) ^ (-(δ * β / 2))) := by
    calc _ ≤ ∑ _r ∈ Finset.Icc 1 k, (NM : ℝ) * (NM : ℝ) ^ (-(δ * β / 2)) :=
            Finset.sum_le_sum fun r hr =>
              all_odd_p_suffix_lower_tail_param hp_odd hc_odd (Finset.mem_Icc.mp hr).2
                hδ0 hδ1 hβ0 hNM16 (hlogNM.symm ▸ hhi_le)
      _ = (k : ℝ) * ((NM : ℝ) * (NM : ℝ) ^ (-(δ * β / 2))) := by
            rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
  linarith [hcu, hch.1, hch.2, hbi]

private lemma p3_upper_exp_ineq {lp lx k η ε : ℝ}
    (hlp_gt : 4 / 3 < lp) (hlp_lt : lp < 7 / 4)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (_hε : 0 < ε)
    (hη_eps : η * (lp / 2 + 1) ≤ ε / 2)
    (hlx : 0 ≤ lx) (hk_lb : ((1 - η) / 2) * lx - 3 / 2 ≤ k) :
    lx + (lp - 2 + η) * k ≤ 1 + (lp / 2 + ε / 2) * lx := by
  have hneg : lp - 2 + η ≤ 0 := by linarith
  have h1 : (lp - 2 + η) * k ≤ (lp - 2 + η) * (((1 - η) / 2) * lx - 3 / 2) :=
    mul_le_mul_of_nonpos_left hk_lb hneg
  have h2 : (lp - 2 + η) * (((1 - η) / 2) * lx - 3 / 2) =
      (lp / 2 - 1 + η * (3 - lp) / 2 - η ^ 2 / 2) * lx + (3 / 2) * (2 - lp - η) := by ring
  have h3a : (3 - lp) / 2 ≤ lp / 2 + 1 := by linarith
  have h3 : η * (3 - lp) / 2 - η ^ 2 / 2 ≤ ε / 2 := by nlinarith [sq_nonneg η]
  have h4 : (3 / 2) * (2 - lp - η) ≤ 1 := by linarith
  nlinarith

private lemma geom_Icc_gt_one_le {k : ℕ} {q : ℝ} (hq : (5 : ℝ) / 4 < q) :
    ∑ r ∈ Finset.Icc 1 k, q ^ r ≤ 5 * q ^ k := by
  have hshift : ∑ r ∈ Finset.Icc 1 k, q ^ r = q * ∑ b ∈ Finset.range k, q ^ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => r - 1)
      (fun r hr => by simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega)
      (fun r1 h1 r2 h2 heq => by simp only [Finset.mem_Icc] at h1 h2; omega)
      (fun b hb => ⟨b + 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢; omega, by omega⟩)
      (fun r hr => by
        simp only [Finset.mem_Icc] at hr
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ'])
  rw [hshift, geom_sum_eq (by linarith : q ≠ 1)]
  have hsub : q * ((q ^ k - 1) / (q - 1)) ≤ (q / (q - 1)) * q ^ k := by
    have hq0 : 0 ≤ q := by linarith
    have hqm : 0 < q - 1 := by linarith
    calc q * ((q ^ k - 1) / (q - 1))
        ≤ q * (q ^ k / (q - 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hqm.le) hq0
      _ = (q / (q - 1)) * q ^ k := by ring
  have hqq : q / (q - 1) ≤ 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  exact le_trans hsub (mul_le_mul_of_nonneg_right hqq (by positivity))

private lemma p5_upper_step {p c k x : ℕ} {ε η lp lx : ℝ}
    (hp5 : 5 ≤ p) (hc_pos : 1 ≤ c) (hx1 : 1 ≤ x)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hε : 0 < ε) (_hl2 : 0 < Real.log 2)
    (hlp_def : lp = Real.log (p : ℝ) / Real.log 2)
    (hlx_def : lx = Real.log (x : ℝ) / Real.log 2)
    (hlp4 : lp / 2 = Real.log (p : ℝ) / Real.log 4)
    (hη_eps : η * (Real.log (p : ℝ) / Real.log 4 + 1) ≤ ε / 2)
    (hlx_pos : 0 ≤ lx) (hk_lx_ub : (k : ℝ) ≤ ((1 - η) / 2) * lx)
    (hmain_le : (x : ℝ) * ((p : ℝ) ^ k / (2 : ℝ) ^ syrValSumP p c x k) ≤
      (2 : ℝ) ^ (lx + (lp - 2 + η) * (k : ℝ)))
    (hcarry : (syrTupleCP p c x k : ℝ) / (2 : ℝ) ^ syrValSumP p c x k ≤
      (2 * (c : ℝ) / (p : ℝ)) * (x : ℝ) ^ (η / 2) *
        ∑ r ∈ Finset.Icc 1 k, ((p : ℝ) * (2 : ℝ) ^ η / 4) ^ r)
    (hx_rhs : 8 * (c : ℝ) * (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) ≤
      (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε)) :
    (x : ℝ) * ((p : ℝ) ^ k / (2 : ℝ) ^ syrValSumP p c x k) +
      (syrTupleCP p c x k : ℝ) / (2 : ℝ) ^ syrValSumP p c x k ≤
      (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hlp5 := p5_log2_gt_nine_fourths hp5
  have hlp_gt : 9 / 4 < lp := hlp_def ▸ hlp5.1
  let q : ℝ := (p : ℝ) * (2 : ℝ) ^ η / 4
  have hq_gt : (5 : ℝ) / 4 < q := by
    have h2η : (1 : ℝ) < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) hη0
    have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hmul : (5 : ℝ) < (p : ℝ) * (2 : ℝ) ^ η := by nlinarith only [h2η, hp_r]
    dsimp [q]; linarith
  have hqk_le : q ^ k ≤ (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 - 1 + η / 2) := by
    have hq_eq : q ^ k = (2 : ℝ) ^ ((lp - 2 + η) * (k : ℝ)) := by
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      dsimp [q]; rw [← Real.rpow_natCast _ k,
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (p : ℝ) * (2 : ℝ) ^ η / 4)]
      conv_rhs => rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2),
        show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num,
        hlp_def]; field_simp [hl2.ne']; ring
    have hexp : (lp - 2 + η) * (k : ℝ) ≤ (Real.log (p : ℝ) / Real.log 4 - 1 + η / 2) * lx := by
      have h1 := mul_le_mul_of_nonneg_left hk_lx_ub (by linarith only [hlp_gt, hη0] : 0 ≤ lp - 2 + η)
      have h2 : (lp - 2 + η) * (((1 - η) / 2) * lx) =
          (lp / 2 - 1 + η * (3 / 2 - lp / 2) - η ^ 2 / 2) * lx := by ring
      have h3 : η * (3 / 2 - lp / 2) - η ^ 2 / 2 ≤ η / 2 := by
        nlinarith only [hη0, hlp4, hlp5.2, sq_nonneg η]
      nlinarith only [h1, h2, h3, hlp4, hlx_pos]
    rw [hq_eq, show (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 - 1 + η / 2) =
        (2 : ℝ) ^ ((Real.log (p : ℝ) / Real.log 4 - 1 + η / 2) * lx) by
        rw [mul_comm, Real.rpow_mul (by norm_num), hlx_def, two_rpow_log2_eq hx1]]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hmt : (x : ℝ) * ((p : ℝ) ^ k / (2 : ℝ) ^ syrValSumP p c x k) ≤
      (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) := by
    have hexp : lx + (lp - 2 + η) * (k : ℝ) ≤ (Real.log (p : ℝ) / Real.log 4 + ε / 2) * lx := by
      have h1 := mul_le_mul_of_nonneg_left hk_lx_ub (by linarith only [hlp_gt, hη0] : 0 ≤ lp - 2 + η)
      have h2 : lx + (lp - 2 + η) * (((1 - η) / 2) * lx) =
          (lp / 2 + η * (3 / 2 - lp / 2) - η ^ 2 / 2) * lx := by ring
      have h3 : η * (3 / 2 - lp / 2) - η ^ 2 / 2 ≤ ε / 2 := by
        nlinarith only [hη0, hlp4, hlp5.2, hη_eps, sq_nonneg η]
      nlinarith only [h1, h2, h3, hlp4, hlx_pos]
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [show (2 : ℝ) ^ ((Real.log (p : ℝ) / Real.log 4 + ε / 2) * lx) =
        (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) by
        rw [mul_comm, Real.rpow_mul (by norm_num), hlx_def, two_rpow_log2_eq hx1]] at hr
    exact le_trans hmain_le hr
  have hct : (syrTupleCP p c x k : ℝ) / (2 : ℝ) ^ syrValSumP p c x k ≤
      2 * (c : ℝ) * (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) := by
    have h10p : 10 / (p : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < p))]
      have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      linarith
    have hx_comb : (x : ℝ) ^ (η / 2) * (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 - 1 + η / 2) ≤
        (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) := by
      rw [← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by linarith)
    calc _ ≤ (2 * (c : ℝ) / (p : ℝ)) * (x : ℝ) ^ (η / 2) * (5 * q ^ k) :=
            le_trans hcarry (mul_le_mul_of_nonneg_left (geom_Icc_gt_one_le hq_gt) (by positivity))
      _ = (10 / (p : ℝ)) * (c : ℝ) * ((x : ℝ) ^ (η / 2) * q ^ k) := by ring
      _ ≤ 2 * (c : ℝ) * ((x : ℝ) ^ (η / 2) *
            (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 - 1 + η / 2)) := by gcongr
      _ ≤ 2 * (c : ℝ) * (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) := by gcongr
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
  have hE_pos : 0 < (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) :=
    Real.rpow_pos_of_pos hx_pos _
  have hsum : (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) +
      2 * (c : ℝ) * (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) ≤
      8 * (c : ℝ) * (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) + 2 * (c : ℝ) ≤ 8 * (c : ℝ)) hE_pos.le
    linarith
  exact (add_le_add hmt hct).trans (hsum.trans hx_rhs)

private lemma p3_upper_step {c k x : ℕ} {ε η lp lx : ℝ}
    (hc_pos : 1 ≤ c) (hx1 : 1 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hε : 0 < ε)
    (hlp4 : lp / 2 = Real.log 3 / Real.log 4) (hlp_def : lp = Real.log 3 / Real.log 2)
    (hlx_def : lx = Real.log (x : ℝ) / Real.log 2)
    (hη_eps : η * (Real.log 3 / Real.log 4 + 1) ≤ ε / 2)
    (hlx_pos : 0 ≤ lx) (hk_lx_lb : ((1 - η) / 2) * lx - 3 / 2 ≤ (k : ℝ))
    (hmain_le : (x : ℝ) * (((3 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k) ≤
      (2 : ℝ) ^ (lx + (lp - 2 + η) * (k : ℝ)))
    (hcarry : (syrTupleCP 3 c x k : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x k ≤
      (2 * (c : ℝ) / ((3 : ℕ) : ℝ)) * (x : ℝ) ^ (η / 2) *
        ∑ r ∈ Finset.Icc 1 k, (((3 : ℕ) : ℝ) * (2 : ℝ) ^ η / 4) ^ r)
    (hx_rhs : 8 * (c : ℝ) * (x : ℝ) ^ (Real.log 3 / Real.log 4 + ε / 2) ≤
      (x : ℝ) ^ (Real.log 3 / Real.log 4 + ε)) :
    (x : ℝ) * (((3 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k) +
      (syrTupleCP 3 c x k : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x k ≤
      (x : ℝ) ^ (Real.log 3 / Real.log 4 + ε) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hlp_lt : lp < 7 / 4 := hlp_def ▸ p3_log2_bounds.2.1
  have hlp_gt : 4 / 3 < lp := hlp_def ▸ p3_log2_bounds.2.2.1
  have hmt : (x : ℝ) * (((3 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k) ≤
      2 * (x : ℝ) ^ (Real.log 3 / Real.log 4 + ε / 2) := by
    have hexp : lx + (lp - 2 + η) * (k : ℝ) ≤ 1 + (Real.log 3 / Real.log 4 + ε / 2) * lx := by
      rw [← hlp4]; exact p3_upper_exp_ineq hlp_gt hlp_lt hη0 hη1 hε (hlp4.symm ▸ hη_eps) hlx_pos hk_lx_lb
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have hrhs : (2 : ℝ) ^ (1 + (Real.log 3 / Real.log 4 + ε / 2) * lx) =
        2 * (x : ℝ) ^ (Real.log 3 / Real.log 4 + ε / 2) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (Real.log 3 / Real.log 4 + ε / 2),
        Real.rpow_mul (by norm_num), hlx_def, two_rpow_log2_eq hx1]
    exact hmain_le.trans (hrhs ▸ hr)
  have hq_le : (3 : ℝ) * (2 : ℝ) ^ η / 4 ≤ 9 / 10 := p3_q_le_nine_tenths hη1
  have hgs : ∑ r ∈ Finset.Icc 1 k, ((3 : ℝ) * (2 : ℝ) ^ η / 4) ^ r ≤ 9 := by
    calc _ ≤ ((3 : ℝ) * (2 : ℝ) ^ η / 4) / (1 - (3 : ℝ) * (2 : ℝ) ^ η / 4) :=
            geom_Icc_sum_le (by positivity) (by linarith)
      _ ≤ (9 / 10) / (1 - 9 / 10) := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      _ = 9 := by norm_num
  have hx_b : (x : ℝ) ^ (η / 2) ≤ (x : ℝ) ^ (Real.log 3 / Real.log 4 + ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by linarith [p3_log2_bounds.2.2.2.1])
  have hct : (syrTupleCP 3 c x k : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x k ≤
      6 * (c : ℝ) * (x : ℝ) ^ (Real.log 3 / Real.log 4 + ε / 2) := by
    have hcarry' : (syrTupleCP 3 c x k : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x k ≤
        (2 * (c : ℝ) / 3) * (x : ℝ) ^ (η / 2) * ∑ r ∈ Finset.Icc 1 k, ((3 : ℝ) * (2 : ℝ) ^ η / 4) ^ r := by
      simpa [Nat.cast_ofNat] using hcarry
    calc _ ≤ (2 * (c : ℝ) / 3) * (x : ℝ) ^ (η / 2) * 9 :=
            hcarry'.trans (mul_le_mul_of_nonneg_left hgs (by positivity))
      _ = 6 * (c : ℝ) * (x : ℝ) ^ (η / 2) := by ring
      _ ≤ 6 * (c : ℝ) * (x : ℝ) ^ (Real.log 3 / Real.log 4 + ε / 2) :=
            mul_le_mul_of_nonneg_left hx_b (by positivity)
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
  have hsum : 2 * (x : ℝ) ^ (Real.log 3 / Real.log 4 + ε / 2) +
      6 * (c : ℝ) * (x : ℝ) ^ (Real.log 3 / Real.log 4 + ε / 2) ≤
      8 * (c : ℝ) * (x : ℝ) ^ (Real.log 3 / Real.log 4 + ε / 2) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) + 6 * (c : ℝ) ≤ 8 * (c : ℝ))
      (Real.rpow_pos_of_pos hx_pos (Real.log 3 / Real.log 4 + ε / 2)).le
    linarith
  exact (add_le_add hmt hct).trans (hsum.trans hx_rhs)

private lemma pointwise_korec_bounds_on_good {p c M k x : ℕ} {ε η : ℝ}
    (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p) (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c)
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hη_eps : η * (Real.log (p : ℝ) / Real.log 4 + 1) ≤ ε / 2)
    (hx_lo : 2 ^ M ≤ x) (hx_hi : x < 2 ^ (M + 1)) (hx_odd : x % 2 = 1)
    (hx_8c : (8 * (c : ℝ)) ^ (2 / ε) ≤ (x : ℝ))
    (hx_p3 : (p : ℝ) ^ (3 / ε) ≤ (x : ℝ))
    (hk_lb : ((1 - η) / 2) * (M : ℝ) - 1 < (k : ℝ))
    (hk_ub : (k : ℝ) ≤ ((1 - η) / 2) * (M : ℝ))
    (hk1 : 1 ≤ k)
    (hS_hi : (syrValSumP p c x k : ℝ) ≤ (2 + η) * (k : ℝ))
    (hS_lo : (2 - η) * (k : ℝ) ≤ (syrValSumP p c x k : ℝ))
    (hsuf : ∀ r ∈ Finset.Icc 1 k,
      (2 - η) * (r : ℝ) - (η / 2) * (Real.log ((2 ^ (M + 1) - 1 : ℕ) : ℝ) / Real.log 2) ≤
        ((syrValSumP p c x k - syrValSumP p c x (k - r) : ℕ) : ℝ)) :
    (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 - ε) ≤ ((syrOddStepP p c)^[k] x : ℝ) ∧
    ((syrOddStepP p c)^[k] x : ℝ) ≤ (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε) := by
  have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow M 2 (by decide)) hx_lo
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_x : (M : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 ∧
      Real.log (x : ℝ) / Real.log 2 < (M : ℝ) + 1 := by
    have hlog_eq : Nat.log 2 x = M :=
      Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨hx_lo, hx_hi⟩
    simpa [hlog_eq] using log2_nat_bounds hx1
  set lx : ℝ := Real.log (x : ℝ) / Real.log 2
  set lp : ℝ := Real.log (p : ℝ) / Real.log 2
  have hlp4 : lp / 2 = Real.log (p : ℝ) / Real.log 4 := log2_p_div_two_eq_log4 p
  have hlx_pos : 0 ≤ lx := div_nonneg (Real.log_nonneg (by exact_mod_cast hx1)) hl2.le
  have hk_lx_ub : (k : ℝ) ≤ ((1 - η) / 2) * lx := by nlinarith [hlog_x.1]
  have hk_lx_lb : ((1 - η) / 2) * lx - 3 / 2 ≤ (k : ℝ) := by nlinarith [hlog_x.2]
  have haff : (2 : ℝ) ^ syrValSumP p c x k * ((syrOddStepP p c)^[k] x : ℝ) =
      (p : ℝ) ^ k * (x : ℝ) + (syrTupleCP p c x k : ℝ) := by
    exact_mod_cast syr_affine_identity_general_p p c k x hp_odd hc_odd hx_odd
  have hCpos : (0 : ℝ) < (syrTupleCP p c x k : ℝ) := by exact_mod_cast syrTupleCP_pos hc_pos hk1
  have hTk_eq : ((syrOddStepP p c)^[k] x : ℝ) =
      (x : ℝ) * ((p : ℝ) ^ k / (2 : ℝ) ^ syrValSumP p c x k) +
      (syrTupleCP p c x k : ℝ) / (2 : ℝ) ^ syrValSumP p c x k := by
    field_simp [(by positivity : (2 : ℝ) ^ syrValSumP p c x k ≠ 0)]; linarith
  have hp_rpow : (p : ℝ) ^ k = (2 : ℝ) ^ (lp * (k : ℝ)) := by
    rw [← Real.rpow_natCast (p : ℝ) k, Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < p)),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp [lp]; field_simp [hl2.ne']
  have hmain_lb : (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 - ε) ≤
      ((syrOddStepP p c)^[k] x : ℝ) := by
    have h1 : (2 : ℝ) ^ (lx + (lp - 2 - η) * (k : ℝ)) ≤
        (x : ℝ) * ((p : ℝ) ^ k / (2 : ℝ) ^ syrValSumP p c x k) := by
      have h2S : (2 : ℝ) ^ syrValSumP p c x k ≤ (2 : ℝ) ^ ((2 + η) * (k : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hS_hi
      rw [show (x : ℝ) = (2 : ℝ) ^ lx from (two_rpow_log2_eq hx1).symm, hp_rpow]
      calc (2 : ℝ) ^ (lx + (lp - 2 - η) * (k : ℝ))
          = (2 : ℝ) ^ lx * ((2 : ℝ) ^ (lp * (k : ℝ)) / (2 : ℝ) ^ ((2 + η) * (k : ℝ))) := by
              rw [Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num)]; congr 2; ring
        _ ≤ _ := by gcongr
    have hexp_lb : (Real.log (p : ℝ) / Real.log 4 - ε) * lx ≤ lx + (lp - 2 - η) * (k : ℝ) := by
      rcases eq_or_lt_of_le hp3 with rfl | hp4
      · have hlp_lt : lp < 2 := by
          have := p3_log2_bounds.2.1; dsimp [lp] at *; norm_num at *; linarith
        nlinarith [hlp4, hη_eps, sq_nonneg η]
      · have hp5 : 5 ≤ p := by omega
        have hlp_gt : 9 / 4 < lp := (p5_log2_gt_nine_fourths hp5).1
        have hp3_log : (3 / 2) * lp ≤ (ε / 2) * lx := by
          have h := Real.log_le_log (by positivity) hx_p3
          rw [Real.log_rpow (by exact_mod_cast (by omega : 0 < p))] at h
          have h3 : (3 / 2) * Real.log (p : ℝ) ≤ (ε / 2) * Real.log (x : ℝ) := by
            have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ ε / 2)
            have heq : (ε / 2) * (3 / ε * Real.log (p : ℝ)) = (3 / 2) * Real.log (p : ℝ) := by
              field_simp [hε.ne']
            linarith
          have hd := div_le_div_of_nonneg_right h3 hl2.le
          have hl : (3 / 2) * Real.log (p : ℝ) / Real.log 2 = (3 / 2) * lp := by dsimp [lp]; ring
          have hr : (ε / 2) * Real.log (x : ℝ) / Real.log 2 = (ε / 2) * lx := by dsimp [lx]; ring
          linarith
        nlinarith [hlp4, hη_eps, sq_nonneg η]
    have hlhs_eq : (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 - ε) =
        (2 : ℝ) ^ ((Real.log (p : ℝ) / Real.log 4 - ε) * lx) := by
      rw [← two_rpow_log2_eq hx1, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hc_nn : 0 ≤ (syrTupleCP p c x k : ℝ) / (2 : ℝ) ^ syrValSumP p c x k := by positivity
    rw [hTk_eq, hlhs_eq]
    linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_lb]
  have hmain_ub : ((syrOddStepP p c)^[k] x : ℝ) ≤
      (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε) := by
    let NM : ℝ := ((2 ^ (M + 1) - 1 : ℕ) : ℝ)
    have hNM_pos : 0 < NM := by
      have : 1 ≤ 2 ^ (M + 1) - 1 := by
        have := Nat.one_le_pow M 2 (by decide); rw [pow_succ']; omega
      dsimp [NM]; exact_mod_cast this
    have hNM_le : NM ≤ 2 * (x : ℝ) := by
      have : 2 ^ (M + 1) - 1 ≤ 2 * 2 ^ M := by rw [pow_succ']; omega
      dsimp [NM]; exact_mod_cast le_trans this (Nat.mul_le_mul_left 2 hx_lo)
    have hcarry := geom_carry_sum_le_of_suffix (p := p) (c := c) (k := k) (x := x)
      (δ := η) (β := η / 2) (NM := NM) (by omega) (by linarith) hNM_pos hNM_le (by linarith) hsuf
    have hx_8c_lin : 8 * (c : ℝ) ≤ (x : ℝ) ^ (ε / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hx_8c (by linarith : 0 ≤ ε / 2)
      rw [← Real.rpow_mul (by positivity),
        show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one] at h1
      exact h1
    have hmain_le : (x : ℝ) * ((p : ℝ) ^ k / (2 : ℝ) ^ syrValSumP p c x k) ≤
        (2 : ℝ) ^ (lx + (lp - 2 + η) * (k : ℝ)) := by
      rw [show (x : ℝ) = (2 : ℝ) ^ lx from (two_rpow_log2_eq hx1).symm, hp_rpow]
      have h2S : (2 : ℝ) ^ ((2 - η) * (k : ℝ)) ≤ (2 : ℝ) ^ syrValSumP p c x k := by
        rw [← Real.rpow_natCast (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hS_lo
      calc (2 : ℝ) ^ lx * ((2 : ℝ) ^ (lp * (k : ℝ)) / (2 : ℝ) ^ syrValSumP p c x k)
          ≤ (2 : ℝ) ^ lx * ((2 : ℝ) ^ (lp * (k : ℝ)) / (2 : ℝ) ^ ((2 - η) * (k : ℝ))) := by gcongr
        _ = (2 : ℝ) ^ (lx + (lp - 2 + η) * (k : ℝ)) := by
              rw [← Real.rpow_sub (by norm_num), ← Real.rpow_add (by norm_num)]; congr 2; ring
    have hx_rhs : 8 * (c : ℝ) * (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) ≤
        (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε) := by
      calc 8 * (c : ℝ) * (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2)
          ≤ (x : ℝ) ^ (ε / 2) * (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) := by gcongr
        _ = (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε) := by
              rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    have hE_pos : 0 < (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε / 2) :=
      Real.rpow_pos_of_pos hx_pos _
    rcases eq_or_lt_of_le hp3 with rfl | hp4
    · rw [hTk_eq]
      exact p3_upper_step hc_pos hx1 hη0 hη1 hε (by simpa [Nat.cast_ofNat] using hlp4)
        (by simp [lp, Nat.cast_ofNat]) rfl (by simpa [Nat.cast_ofNat] using hη_eps)
        hlx_pos hk_lx_lb hmain_le hcarry (by simpa [Nat.cast_ofNat] using hx_rhs)
    · rw [hTk_eq]
      exact p5_upper_step (by omega) hc_pos hx1 hη0 hη1 hε hl2 rfl rfl hlp4 hη_eps hlx_pos
        hk_lx_ub hmain_le hcarry hx_rhs
  exact ⟨hmain_lb, hmain_ub⟩

/-- Universal two-sided optimal single-shot Korec scaling at any valid `η ≤ etaOfPEps p ε`. -/
theorem all_odd_p_korec_optimal_two_sided_scaling_at_eta {p c : ℕ} {ε η : ℝ}
    (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p) (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c)
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hη_eps : η * (Real.log (p : ℝ) / Real.log 4 + 1) ≤ ε / 2) :
    let X0 := max (2 ^ M0OfEta η)
      (max (Nat.ceil ((8 * (c : ℝ)) ^ (2 / ε))) (Nat.ceil ((p : ℝ) ^ (3 / ε))))
    let S := {x : ℕ | X0 ≤ x → x % 2 = 1 →
      (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 - ε) ≤ ((syrOddStepP p c)^[kEta η x] x : ℝ) ∧
      ((syrOddStepP p c)^[kEta η x] x : ℝ) ≤ (x : ℝ) ^ (Real.log (p : ℝ) / Real.log 4 + ε)}
    (∀ M : ℕ, dyadicShellDensity Sᶜ M ≤ (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24))) ∧
    Summable (fun x : ℕ => if x ∈ Sᶜ then (x : ℝ)⁻¹ else 0) ∧
    (∑' x : ℕ, if x ∈ Sᶜ then (x : ℝ)⁻¹ else 0) ≤ 384 / η ^ 2 + 4608 / η ^ 4 ∧
    (∀ N : ℕ, 2 ≤ N →
      logDensityAt Sᶜ N ≤ (384 / η ^ 2 + 4608 / η ^ 4) / Real.log ((N + 1 : ℕ) : ℝ)) ∧
    (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
      Tendsto (fun N : ℕ => dirichletDensityAt S σ N) atTop (nhds 1)) := by
  intro X0 S
  have hshell : ∀ M : ℕ,
      dyadicShellDensity Sᶜ M ≤ (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) := by
    intro M
    by_cases hM : M0OfEta η ≤ M
    · obtain ⟨hk1, h2k, hlo_hi, hhi_M, hrate, hconst⟩ := kEta_shell_bounds hη0 hη1 hM
      set k := Nat.floor (((1 - η) / 2) * (M : ℝ))
      set NM := 2 ^ (M + 1) - 1
      set Slo := Nat.ceil ((2 - η) * (k : ℝ))
      set Shi := Nat.floor ((2 + η) * (k : ℝ))
      let bad := ((Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ Shi ≤ syrValSumP p c x k)) ∪
        ((Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Slo)) ∪
        ((Finset.Icc 1 k).biUnion fun r =>
          (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Shi ∧
            ((syrValSumP p c x k - syrValSumP p c x (k - r) : ℕ) : ℝ) <
              (2 - η) * (r : ℝ) - (η / 2) * (Real.log (NM : ℝ) / Real.log 2)))
      have hsub : dyadicShell Sᶜ M ⊆ bad := fun x hx => by
        obtain ⟨⟨hxlo, hxhi⟩, hxS⟩ := by simpa [dyadicShell] using hx
        have hxI : x ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)) := Finset.mem_Ico.mpr ⟨hxlo, hxhi⟩
        have hxNM : x ∈ Finset.Icc 1 NM :=
          Finset.mem_Icc.mpr ⟨le_trans (Nat.one_le_pow M 2 (by decide)) hxlo, by dsimp [NM]; omega⟩
        simp only [S, Set.mem_ofPred_eq, not_forall, not_and] at hxS
        obtain ⟨hxX0, hxodd, hfail⟩ := hxS
        have hkx : kEta η x = k := hconst x hxI
        by_contra hnb
        simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
          not_or, not_and, not_exists, not_lt] at hnb
        have hlt_Shi : syrValSumP p c x k < Shi := by
          by_contra h; have := hnb.1.1 hxNM hxodd; omega
        have hge_Slo : Slo ≤ syrValSumP p c x k := hnb.1.2 hxNM hxodd
        have hS_hi_r : (syrValSumP p c x k : ℝ) ≤ (2 + η) * (k : ℝ) :=
          le_trans (by exact_mod_cast le_of_lt hlt_Shi) (Nat.floor_le (by positivity))
        have hS_lo_r : (2 - η) * (k : ℝ) ≤ (syrValSumP p c x k : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast hge_Slo)
        have hsuf_ok : ∀ r ∈ Finset.Icc 1 k,
            (2 - η) * (r : ℝ) - (η / 2) * (Real.log (NM : ℝ) / Real.log 2) ≤
              ((syrValSumP p c x k - syrValSumP p c x (k - r) : ℕ) : ℝ) := fun r hr =>
          hnb.2 r hr hxNM hxodd hlt_Shi
        have hx8c : (8 * (c : ℝ)) ^ (2 / ε) ≤ (x : ℝ) :=
          le_trans (Nat.le_ceil _) (by
            exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxX0)
        have hxp3 : (p : ℝ) ^ (3 / ε) ≤ (x : ℝ) :=
          le_trans (Nat.le_ceil _) (by
            exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxX0)
        have hk_lb : ((1 - η) / 2) * (M : ℝ) - 1 < (k : ℝ) := by
          linarith [Nat.lt_floor_add_one (((1 - η) / 2) * (M : ℝ))]
        have hk_ub : (k : ℝ) ≤ ((1 - η) / 2) * (M : ℝ) :=
          Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg M))
        have hres := pointwise_korec_bounds_on_good hp_odd hp3 hc_odd hc_pos hε hη0 hη1 hη_eps
          hxlo hxhi hxodd hx8c hxp3 hk_lb hk_ub hk1 hS_hi_r hS_lo_r hsuf_ok
        rw [hkx] at hfail; exact hfail hres.1 hres.2
      have hbad := shell_bad_union_bound (p := p) (c := c) (M := M) (δ := η) (β := η / 2)
        hp_odd hc_odd hη0 hη1 (by linarith) (le_trans (le_max_left _ _) hM)
        k hk1 (le_trans hlo_hi hhi_M) hhi_M
      have hdens := dyadicShell_card_le_of_bad_count hsub hbad
      have h2_hi : (2 : ℝ) ^ (-(η ^ 2 * (k : ℝ) / 6)) ≤ 2 * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) =
          (2 : ℝ) ^ (1 - (M : ℝ) * (η ^ 2 / 24)) by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one,
              show -(M : ℝ) * (η ^ 2 / 24) = -((M : ℝ) * (η ^ 2 / 24)) by ring]]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2_lo : (2 : ℝ) ^ (-(η ^ 2 * (k : ℝ) / 4)) ≤ 2 * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) :=
        le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [sq_nonneg η])) h2_hi
      have hNM_ge : (2 : ℝ) ^ M ≤ (NM : ℝ) := by
        have := Nat.one_le_pow M 2 (by decide)
        exact_mod_cast (show 2 ^ M ≤ 2 ^ (M + 1) - 1 by rw [pow_succ']; omega)
      have hNM_pow : (NM : ℝ) ^ (-(η * (η / 2) / 2)) ≤ (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) := by
        calc (NM : ℝ) ^ (-(η * (η / 2) / 2))
            ≤ ((2 : ℝ) ^ M) ^ (-(η * (η / 2) / 2)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hNM_ge (by nlinarith [sq_nonneg η])
          _ = (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 4)) := by
              rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [sq_nonneg η])
      have hkM : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show k ≤ M by omega)
      have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(M : ℝ) * (η ^ 2 / 24))
      have hsum_le : 2 * ((2 : ℝ) ^ (-(η ^ 2 * (k : ℝ) / 6)) +
          (2 : ℝ) ^ (-(η ^ 2 * (k : ℝ) / 4)) + (k : ℝ) * (NM : ℝ) ^ (-(η * (η / 2) / 2))) ≤
          (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) := by nlinarith
      exact le_trans hdens hsum_le
    · have hemp : dyadicShell Sᶜ M = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        obtain ⟨⟨_, hxhi⟩, hxS⟩ := by simpa [dyadicShell] using hx
        have hlt : x < 2 ^ M0OfEta η :=
          lt_of_lt_of_le hxhi (Nat.pow_le_pow_right (by omega) (by omega))
        have hX0 : 2 ^ M0OfEta η ≤ X0 := le_max_left _ _
        simp only [S, Set.mem_ofPred_eq, not_forall] at hxS
        obtain ⟨hx_ge, _⟩ := hxS; omega
      simp only [dyadicShellDensity, hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  have htr := dirichlet_and_reciprocal_sum_of_dyadic_shell_decay
    (C0 := 8) (C1 := 2) (δ := η ^ 2 / 24) (by norm_num) (by norm_num)
    (by positivity) (by nlinarith) hshell
  have hCh : 8 * (2 / (η ^ 2 / 24)) + 2 * (2 / (η ^ 2 / 24)) ^ 2 = 384 / η ^ 2 + 4608 / η ^ 4 := by
    field_simp [hη0.ne']; ring
  rw [hCh] at htr
  exact ⟨hshell, by convert htr.1, by convert htr.2.1, htr.2.2.1, fun σ hσ0 hσ1 => by
    simpa [compl_compl] using htr.2.2.2 σ hσ0 hσ1⟩

/-- Unconditional universal all-odd `p ≥ 3`, all-odd `c ≥ 1` optimal single-shot `2`-adic
Korec two-sided scaling theorem (`x^{log_4 p - ε} ≤ T_{p,c}^{k_η(x)}(x) ≤ x^{log_4 p + ε}`). -/
theorem all_odd_p_korec_optimal_two_sided_scaling {p c : ℕ} {ε : ℝ}
    (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p) (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c) (hε : 0 < ε) :
    let η := etaOfPEps p ε
    (∀ M : ℕ, dyadicShellDensity (SKorecSet p c ε)ᶜ M ≤
      (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24))) ∧
    Summable (fun x : ℕ => if x ∈ (SKorecSet p c ε)ᶜ then (x : ℝ)⁻¹ else 0) ∧
    (∑' x : ℕ, if x ∈ (SKorecSet p c ε)ᶜ then (x : ℝ)⁻¹ else 0) ≤ 384 / η ^ 2 + 4608 / η ^ 4 ∧
    (∀ N : ℕ, 2 ≤ N → logDensityAt (SKorecSet p c ε)ᶜ N ≤
      (384 / η ^ 2 + 4608 / η ^ 4) / Real.log ((N + 1 : ℕ) : ℝ)) ∧
    (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
      Tendsto (fun N : ℕ => dirichletDensityAt (SKorecSet p c ε) σ N) atTop (nhds 1)) := by
  obtain ⟨h0, h1, he⟩ := etaOfPEps_spec hp3 hε
  have h := all_odd_p_korec_optimal_two_sided_scaling_at_eta hp_odd hp3 hc_odd hc_pos hε h0 h1 he
  exact ⟨h.1, by convert h.2.1; rfl, by convert h.2.2.1; rfl, h.2.2.2.1, h.2.2.2.2⟩

end PostTaoBridge.OddCKorecOptimalScalingBase

/- APAF Bioinformatics | OddCKorecOptimalScalingUniversal.lean | Approved | 2026-12-28 -/
