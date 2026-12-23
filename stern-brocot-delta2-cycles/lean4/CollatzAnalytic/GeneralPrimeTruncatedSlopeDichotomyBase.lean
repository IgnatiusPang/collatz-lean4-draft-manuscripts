/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities
import CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase
import CollatzAnalytic.GeneralPrimeKirchhoffSlopeDichotomyBase

/-!
# General Odd-Prime Truncated Subshift Critical-Exponent Dichotomy (`A ≤ p` vs. `A ≥ p + 1`)

Proves the universal prime-subshift critical-exponent dichotomy for
`λ_p^{(A)}(s) = p^(s - 1) * (1 - 2^(-s * A)) / (2^s - 1)`:

1. `primeTruncKirchhoffEigenval_subcritical_le_prime`: for every odd prime `p` and `1 ≤ A ≤ p`,
   `λ_p^{(A)}(s) < 1` on `(0, 1]`.
2. `primeTruncKirchhoffEigenval_unique_root_gt_prime`: for every odd prime `p` and `A ≥ p + 1`,
   there exists a unique `s_*(p, A) ∈ (0, 1)` with `λ > 1` on `(0, s_*)` and `λ < 1` on `(s_*, 1]`.
3. `primeTruncKirchhoffEigenval_asymptotic_limit_dichotomy`: `s_*(3, A) → 1`, while for every
   odd prime `p ≥ 5`, `s_*(p, A) < s_*(p) < 1` strictly and `s_*(p, A) ↑ s_*(p)`.
4. `primeTruncKirchhoffEigenval_five_six_bracket`: explicit `1 / 4 < s_*(5, 6) < 1 / 3`.
-/

namespace CollatzAnalytic.GeneralPrimeTruncatedSlopeDichotomyBase

open scoped BigOperators
open Filter
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeKirchhoffSlopeDichotomyBase
open CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase

private lemma geom_mean_lt_arith_mean2_p {w₁ w₂ x y : ℝ}
    (hw1 : 0 < w₁) (hw2 : 0 < w₂) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (hw : w₁ + w₂ = 1) :
    x ^ w₁ * y ^ w₂ < w₁ * x + w₂ * y := by
  have hlog : Real.log x ≠ Real.log y := fun h => hxy (Real.log_injOn_pos hx hy h)
  have hsc := strictConvexOn_exp.2 (Set.mem_univ (Real.log x)) (Set.mem_univ (Real.log y))
    hlog hw1 hw2 hw
  simp only [smul_eq_mul, Real.exp_log hx, Real.exp_log hy] at hsc
  calc x ^ w₁ * y ^ w₂ = Real.exp (w₁ * Real.log x + w₂ * Real.log y) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy,
            mul_comm (Real.log x) w₁, mul_comm (Real.log y) w₂]
    _ < w₁ * x + w₂ * y := hsc

private lemma prime_div_two_pow_ne_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (a : ℕ) :
    (p : ℝ) / (2 : ℝ) ^ a ≠ 1 := fun h1 => by
  have hpow : (2 : ℕ) ^ a = p := by
    have : (2 : ℝ) ^ a = (p : ℝ) := by field_simp [show (2 : ℝ) ^ a ≠ 0 by positivity] at h1; linarith
    exact_mod_cast this
  cases a with
  | zero => simp at hpow; exact hp.ne_one hpow.symm
  | succ n =>
      have h2d : 2 ∣ p := by rw [← hpow, pow_succ']; exact dvd_mul_right 2 _
      rcases hp.eq_one_or_self_of_dvd 2 h2d with h1' | h2'
      · norm_num at h1'
      · exact hp2 h2'.symm

private lemma primeTruncEigFn_strict_convex_step {p A : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hA : 1 ≤ A) {s₁ s₂ : ℝ} (h12 : s₁ < s₂) (hs2 : s₂ ≤ 1)
    (hle : primeTruncEigFn p A s₁ ≤ 1) : primeTruncEigFn p A s₂ < 1 := by
  have hA1 : primeTruncEigFn p A 1 < 1 := by
    rw [← primeTruncKirchhoffEigenval_eq_eigFn hp.pos A (by norm_num : (0 : ℝ) < 1),
      primeTruncKirchhoffEigenval_at_one]
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(A : ℝ))]
  rcases eq_or_lt_of_le hs2 with rfl | hs2_lt
  · exact hA1
  · set t : ℝ := (s₂ - s₁) / (1 - s₁)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : 0 < 1 - t := by
      have : t < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
    have hs_eq : s₂ = (1 - t) * s₁ + t * 1 := by
      dsimp [t]; field_simp [show 1 - s₁ ≠ 0 by linarith]; ring
    have hterm : ∀ a ∈ Finset.Icc 1 A,
        ((p : ℝ) / (2 : ℝ) ^ a) ^ s₂ <
          (1 - t) * ((p : ℝ) / (2 : ℝ) ^ a) ^ s₁ + t * ((p : ℝ) / (2 : ℝ) ^ a) ^ (1 : ℝ) := by
      intro a _
      set x : ℝ := (p : ℝ) / (2 : ℝ) ^ a
      have hx_pos : 0 < x := div_pos (by exact_mod_cast hp.pos) (by positivity)
      have hx_ne : x ^ s₁ ≠ x ^ (1 : ℝ) := fun heq => by
        have hlog : Real.log x ≠ 0 :=
          Real.log_ne_zero_of_pos_of_ne_one hx_pos (prime_div_two_pow_ne_one hp hp2 a)
        have h1 : s₁ = 1 := mul_right_cancel₀ hlog (by
          have := congr_arg Real.log heq
          rwa [Real.log_rpow hx_pos, Real.log_rpow hx_pos] at this)
        linarith
      have hgm := geom_mean_lt_arith_mean2_p ht1 ht0
        (Real.rpow_pos_of_pos hx_pos s₁) (Real.rpow_pos_of_pos hx_pos 1) hx_ne (by ring)
      calc x ^ s₂ = x ^ ((1 - t) * s₁ + t * 1) := by rw [hs_eq]
        _ = (x ^ s₁) ^ (1 - t) * (x ^ (1 : ℝ)) ^ t := by
            rw [Real.rpow_add hx_pos, mul_comm (1 - t) s₁, mul_comm t (1 : ℝ),
              Real.rpow_mul hx_pos.le, Real.rpow_mul hx_pos.le]
        _ < (1 - t) * x ^ s₁ + t * x ^ (1 : ℝ) := hgm
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hA⟩⟩ hterm
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    unfold primeTruncEigFn at hle hA1 ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hmul := mul_lt_mul_of_pos_left hsum (div_pos one_pos hp_pos)
    nlinarith

/-- **Subcritical Obstruction for Every Odd Prime `p` and `1 ≤ A ≤ p`.** -/
theorem primeTruncKirchhoffEigenval_subcritical_le_prime {p A : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hA1 : 1 ≤ A) (hAp : A ≤ p) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    primeTruncKirchhoffEigenval p A s < 1 := by
  have hg0 : primeTruncEigFn p A 0 ≤ 1 := by
    unfold primeTruncEigFn
    simp only [Real.rpow_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have : (A : ℝ) ≤ (p : ℝ) := by exact_mod_cast hAp
    rw [one_div_mul_eq_div]; exact (div_le_one hp_pos).mpr this
  rw [primeTruncKirchhoffEigenval_eq_eigFn hp.pos A hs0]
  exact primeTruncEigFn_strict_convex_step hp hp2 hA1 hs0 hs1 hg0

/-- **Unique Supercritical Root `s_*(p, A) ∈ (0, 1)` for Every Odd Prime `p` and `A ≥ p + 1`.** -/
theorem primeTruncKirchhoffEigenval_unique_root_gt_prime {p A : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hA : p + 1 ≤ A) :
    ∃! sStar : ℝ, sStar ∈ Set.Ioo (0 : ℝ) 1 ∧ primeTruncKirchhoffEigenval p A sStar = 1 ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) sStar, 1 < primeTruncKirchhoffEigenval p A s) ∧
      (∀ s ∈ Set.Ioc sStar 1, primeTruncKirchhoffEigenval p A s < 1) := by
  have hg0 : 1 < primeTruncEigFn p A 0 := by
    unfold primeTruncEigFn
    simp only [Real.rpow_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have : (p : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : p < A)
    rw [one_div_mul_eq_div]; exact (one_lt_div hp_pos).mpr this
  have hg1 : primeTruncEigFn p A 1 < 1 := by
    rw [← primeTruncKirchhoffEigenval_eq_eigFn hp.pos A (by norm_num : (0 : ℝ) < 1),
      primeTruncKirchhoffEigenval_at_one]
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(A : ℝ))]
  have hcont_sum : Continuous (fun s : ℝ => ∑ a ∈ Finset.Icc 1 A, ((p : ℝ) / (2 : ℝ) ^ a) ^ s) := by
    induction (Finset.Icc 1 A) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a S ha ih =>
        have hstep : (fun s : ℝ => ∑ b ∈ insert a S, ((p : ℝ) / (2 : ℝ) ^ b) ^ s) =
            fun s : ℝ => ((p : ℝ) / (2 : ℝ) ^ a) ^ s + ∑ b ∈ S, ((p : ℝ) / (2 : ℝ) ^ b) ^ s :=
          funext fun _ => Finset.sum_insert ha
        rw [hstep]
        exact (Real.continuous_const_rpow (div_pos (by exact_mod_cast hp.pos) (by positivity)).ne').add ih
  have hcont : ContinuousOn (primeTruncEigFn p A) (Set.Icc 0 1) :=
    (continuous_const.mul hcont_sum).continuousOn
  obtain ⟨s₀, hs0_mem, hs0_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont
    ⟨hg1.le, hg0.le⟩
  have hs0_pos : 0 < s₀ := lt_of_le_of_ne hs0_mem.1 (fun h => by subst h; linarith)
  have hs0_lt1 : s₀ < 1 := lt_of_le_of_ne hs0_mem.2 (fun h => by subst h; linarith)
  have hgt_left : ∀ s ∈ Set.Ioo (0 : ℝ) s₀, 1 < primeTruncEigFn p A s := fun s hs => by
    by_contra hle; push Not at hle
    linarith [primeTruncEigFn_strict_convex_step hp hp2 (by omega) hs.2 hs0_lt1.le hle]
  have hlt_right : ∀ s ∈ Set.Ioc s₀ 1, primeTruncEigFn p A s < 1 := fun s hs =>
    primeTruncEigFn_strict_convex_step hp hp2 (by omega) hs.1 hs.2 hs0_eq.le
  refine ⟨s₀, ⟨⟨hs0_pos, hs0_lt1⟩, (primeTruncKirchhoffEigenval_eq_eigFn hp.pos A hs0_pos).trans hs0_eq,
      fun s hs => (primeTruncKirchhoffEigenval_eq_eigFn hp.pos A hs.1).symm ▸ hgt_left s hs,
      fun s hs => (primeTruncKirchhoffEigenval_eq_eigFn hp.pos A (lt_trans hs0_pos hs.1)).symm ▸ hlt_right s hs⟩,
    fun s' ⟨hs'_mem, hs'_eq, _, _⟩ => ?_⟩
  have hg_s' : primeTruncEigFn p A s' = 1 :=
    (primeTruncKirchhoffEigenval_eq_eigFn hp.pos A hs'_mem.1).symm.trans hs'_eq
  rcases lt_trichotomy s' s₀ with hlt | rfl | hgt
  · linarith [hgt_left s' ⟨hs'_mem.1, hlt⟩]
  · rfl
  · linarith [hlt_right s' ⟨hgt, hs'_mem.2.le⟩]

/-- **Asymptotic Root-Limit Dichotomy (`p = 3`: `s_*(3, A) → 1` vs. `∀ p ≥ 5`: `s_*(p, A) ↑ s_*(p) < 1`).** -/
theorem primeTruncKirchhoffEigenval_asymptotic_limit_dichotomy :
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ A₀ : ℕ, 4 ≤ A₀ ∧ ∀ A : ℕ, A₀ ≤ A →
      ∀ sStar ∈ Set.Ioo (0 : ℝ) 1, primeTruncKirchhoffEigenval 3 A sStar = 1 → 1 - ε < sStar) ∧
    (∀ p : ℕ, Nat.Prime p → 5 ≤ p →
      ∃ sInf : ℝ, sInf ∈ Set.Ioo (0 : ℝ) 1 ∧ primeKirchhoffEigenval p sInf = 1 ∧
        (∀ A : ℕ, p + 1 ≤ A → ∀ sStar ∈ Set.Ioo (0 : ℝ) 1,
          primeTruncKirchhoffEigenval p A sStar = 1 → sStar < sInf) ∧
        (∀ ε : ℝ, 0 < ε → ε < sInf → ∃ A₀ : ℕ, p + 1 ≤ A₀ ∧ ∀ A : ℕ, A₀ ≤ A →
          ∀ sStar ∈ Set.Ioo (0 : ℝ) 1, primeTruncKirchhoffEigenval p A sStar = 1 →
            sInf - ε < sStar ∧ sStar < sInf)) := by
  constructor
  · intro ε hε0 hε1
    have hs0 : 0 < 1 - ε := by linarith
    have hs1 : 1 - ε < 1 := by linarith
    have hgt : 1 < primeKirchhoffEigenval 3 (1 - ε) :=
      prime_critical_slope_dichotomy.1.2.1 (1 - ε) hs0 hs1
    have hev : ∀ᶠ A : ℕ in atTop, 1 < primeTruncKirchhoffEigenval 3 A (1 - ε) :=
      (tendsto_primeTruncKirchhoffEigenval 3 hs0).eventually (Ioi_mem_nhds hgt)
    rw [Filter.eventually_atTop] at hev; obtain ⟨A₁, hA1⟩ := hev
    refine ⟨max 4 A₁, le_max_left _ _, fun A hA sStar hs_mem hs_eq => ?_⟩
    have h1_lt : 1 < primeTruncKirchhoffEigenval 3 A (1 - ε) := hA1 A (le_trans (le_max_right _ _) hA)
    obtain ⟨s₀, ⟨_, hs0_eq, hleft, hright⟩, _⟩ :=
      primeTruncKirchhoffEigenval_unique_root_gt_prime (p := 3) (by decide) (by decide)
        (le_trans (le_max_left _ _) hA)
    have hs_eq_s0 : sStar = s₀ := by
      rcases lt_trichotomy sStar s₀ with hlt | heq | hgt'
      · linarith [hleft sStar ⟨hs_mem.1, hlt⟩]
      · exact heq
      · linarith [hright sStar ⟨hgt', hs_mem.2.le⟩]
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · linarith [heq ▸ hs_eq]
    · linarith [hright (1 - ε) ⟨hs_eq_s0 ▸ hlt, hs1.le⟩]
  · intro p hp hp5
    have hp2 : p ≠ 2 := by omega
    obtain ⟨_, sInf, hsInf_pos, hsInf_lt1, hlam_inf, hinf_left, hinf_right⟩ :=
      prime_critical_slope_dichotomy.2.1 p hp5
    have hstrict_lt : ∀ A : ℕ, p + 1 ≤ A → ∀ sStar ∈ Set.Ioo (0 : ℝ) 1,
        primeTruncKirchhoffEigenval p A sStar = 1 → sStar < sInf := by
      intro A hA sStar hs_mem hs_eq
      have hdom := primeTruncKirchhoffEigenval_lt_full hp.pos A hs_mem.1
      have hfull_gt : 1 < primeKirchhoffEigenval p sStar := by linarith
      rcases lt_trichotomy sStar sInf with hlt | rfl | hgt
      · exact hlt
      · linarith [hlam_inf]
      · linarith [hinf_right sStar hgt hs_mem.2]
    refine ⟨sInf, ⟨hsInf_pos, hsInf_lt1⟩, hlam_inf, hstrict_lt, ?_⟩
    intro ε hε0 hε1
    have hs0 : 0 < sInf - ε := by linarith
    have hs1 : sInf - ε < sInf := by linarith
    have hgt : 1 < primeKirchhoffEigenval p (sInf - ε) := hinf_left (sInf - ε) hs0 hs1
    have hev : ∀ᶠ A : ℕ in atTop, 1 < primeTruncKirchhoffEigenval p A (sInf - ε) :=
      (tendsto_primeTruncKirchhoffEigenval p hs0).eventually (Ioi_mem_nhds hgt)
    rw [Filter.eventually_atTop] at hev; obtain ⟨A₁, hA1⟩ := hev
    refine ⟨max (p + 1) A₁, le_max_left _ _, fun A hA sStar hs_mem hs_eq => ?_⟩
    have h1_lt : 1 < primeTruncKirchhoffEigenval p A (sInf - ε) := hA1 A (le_trans (le_max_right _ _) hA)
    obtain ⟨s₀, ⟨_, _, hleft, hright⟩, _⟩ :=
      primeTruncKirchhoffEigenval_unique_root_gt_prime hp hp2 (le_trans (le_max_left _ _) hA)
    have hs_eq_s0 : sStar = s₀ := by
      rcases lt_trichotomy sStar s₀ with hlt | heq | hgt'
      · linarith [hleft sStar ⟨hs_mem.1, hlt⟩]
      · exact heq
      · linarith [hright sStar ⟨hgt', hs_mem.2.le⟩]
    refine ⟨?_, hstrict_lt A (le_trans (le_max_left _ _) hA) sStar hs_mem hs_eq⟩
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · linarith [heq ▸ hs_eq]
    · linarith [hright (sInf - ε) ⟨hs_eq_s0 ▸ hlt, (lt_trans hs1 hsInf_lt1).le⟩]

/-- **Explicit `5x + 1` Subshift Bracket `1 / 4 < s_*(5, 6) < 1 / 3` (numerical `0.298988`).** -/
theorem primeTruncKirchhoffEigenval_five_six_bracket :
    1 < primeTruncKirchhoffEigenval 5 6 (1 / 4) ∧ primeTruncKirchhoffEigenval 5 6 (1 / 3) < 1 := by
  have hrpow_gt : ∀ {a b : ℝ} {n : ℕ}, 0 < a → 0 ≤ b → n ≠ 0 → b ^ n < a → b < a ^ (1 / (n : ℝ)) :=
    fun {a b n} ha hb hn h => by
      by_contra hle; push Not at hle
      have hpw := pow_le_pow_left₀ (Real.rpow_nonneg ha.le _) hle n
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, one_div_mul_cancel (by exact_mod_cast hn), Real.rpow_one] at hpw
      linarith
  have hrpow_lt : ∀ {a b : ℝ} {n : ℕ}, 0 < a → 0 ≤ b → n ≠ 0 → a < b ^ n → a ^ (1 / (n : ℝ)) < b :=
    fun {a b n} ha hb hn h => by
      by_contra hle; push Not at hle
      have hpw := pow_le_pow_left₀ hb hle n
      rw [← Real.rpow_natCast (a ^ (1 / (n : ℝ))) n, ← Real.rpow_mul ha.le,
        one_div_mul_cancel (by exact_mod_cast hn), Real.rpow_one] at hpw
      linarith
  constructor
  · unfold primeTruncKirchhoffEigenval
    have hden : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
    rw [one_lt_div hden]
    have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) < 119 / 100 :=
      hrpow_lt (a := 2) (b := 119 / 100) (n := 4) (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h5 : (299 / 1000 : ℝ) < (5 : ℝ) ^ ((1 / 4 : ℝ) - 1) := by
      have h1 := hrpow_lt (a := 125) (b := 1000 / 299) (n := 4) (by norm_num) (by norm_num) (by decide) (by norm_num)
      have h5p : (5 : ℝ) ^ (3 / 4 : ℝ) = (125 : ℝ) ^ (1 / ((4 : ℕ) : ℝ)) := by
        rw [show (125 : ℝ) = (5 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
      rw [← h5p] at h1
      rw [show ((1 / 4 : ℝ) - 1) = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)]
      simpa [inv_div] using inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) (3 / 4 : ℝ)) h1
    have h6 : (2 : ℝ) ^ (-(1 / 4 * ((6 : ℕ) : ℝ))) < 354 / 1000 := by
      have h1 := hrpow_gt (a := 8) (b := 1000 / 354) (n := 2) (by norm_num) (by norm_num) (by decide) (by norm_num)
      have h2p : (2 : ℝ) ^ (3 / 2 : ℝ) = (8 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [← h2p] at h1
      rw [show (-(1 / 4 * ((6 : ℕ) : ℝ))) = -(3 / 2 : ℝ) by push_cast; norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      simpa [inv_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1000 / 354) h1
    have h5p : 0 ≤ (5 : ℝ) ^ ((1 / 4 : ℝ) - 1) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  · unfold primeTruncKirchhoffEigenval
    have hden : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
    rw [div_lt_one hden]
    have h2 : (1259 / 1000 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) :=
      hrpow_gt (a := 2) (b := 1259 / 1000) (n := 3) (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h5 : (5 : ℝ) ^ ((1 / 3 : ℝ) - 1) < 342 / 1000 := by
      have h1 := hrpow_gt (a := 25) (b := 1000 / 342) (n := 3) (by norm_num) (by norm_num) (by decide) (by norm_num)
      have h5p : (5 : ℝ) ^ (2 / 3 : ℝ) = (25 : ℝ) ^ (1 / ((3 : ℕ) : ℝ)) := by
        rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
      rw [← h5p] at h1
      rw [show ((1 / 3 : ℝ) - 1) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)]
      simpa [inv_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1000 / 342) h1
    have h6 : (2 : ℝ) ^ (-(1 / 3 * ((6 : ℕ) : ℝ))) = 1 / 4 := by
      push_cast; rw [show (-(1 / 3 * (6 : ℝ))) = (-2 : ℝ) by norm_num]; norm_num
    rw [h6]; nlinarith

end CollatzAnalytic.GeneralPrimeTruncatedSlopeDichotomyBase

-- APAF Bioinformatics | GeneralPrimeTruncatedSlopeDichotomyBase.lean | Approved | 2026-12-23
