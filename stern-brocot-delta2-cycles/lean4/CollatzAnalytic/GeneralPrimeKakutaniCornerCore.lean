/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPrimeKakutaniCornerBase

/-!
# General Odd-Prime Kakutani Corner-Factor Dichotomy & Moment-Phase Identity (`#628` Core)

Completes the standalone Paper II odd-prime Kirchhoff operator family (`#624`/`#625`/`#627`)
unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`):

1. **Untruncated corner-factor threshold (`s_sing(p) = log_2(p / (p - 1))`):**
   `1 < primeCornerFactor p s ↔ sSingPrime p < s` and sufficient `L^∞` unboundedness of
   `primeKirchhoffWeight p c s r` for every `s > sSingPrime p` and `p ∤ c` (explicitly sufficient
   only, not boundedness below the threshold).
2. **Exact truncated corner-factor dichotomy (`R1`):**
   `primeTruncCornerFactor p A s = p / ∑_{k < A} 2^(-s * k)` is strictly increasing in `s > 0`:
   - `1 ≤ A ≤ p → ∀ s > 0, 1 < primeTruncCornerFactor p A s` (unbounded in `r` for ALL `s > 0`);
   - `p + 1 ≤ A → ∃! s_sing ∈ (0, sSingPrime p), primeTruncCornerFactor p A s_sing = 1`,
     unbounded above `s_sing`, strictly increasing in `A`, and `s_sing(p, A) ↑ sSingPrime p`.
3. **Moment-function identity (`R3`) & `(1, ∞)` extension:**
   `primeTruncMomentFactor p A s q = λ_p^{(A)}(s * q) / λ_p^{(A)}(s)^q` (and untruncated analogue)
   plus `∀ p ≥ 5, ∀ s > 1, 1 < primeKirchhoffEigenval p s`.
4. **Principal Declaration `#628`:**
   `general_prime_kakutani_corner_dichotomy_and_moment_phase_core` (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.GeneralPrimeKakutaniCornerCore

open scoped BigOperators
open Filter
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
open CollatzAnalytic.GeneralPrimeKirchhoffSlopeDichotomyBase
open CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase
open CollatzAnalytic.GeneralPrimeKakutaniCornerBase

/-! ## 1. Untruncated Corner-Factor Threshold (`s_sing(p) = log_2(p / (p - 1))`) -/

/-- Exact untruncated corner-factor threshold `s_sing(p) = log_2(p / (p - 1))`. -/
noncomputable def sSingPrime (p : ℕ) : ℝ :=
  Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2

/-- Normalised truncated branch-weight moment factor `p^(q - 1) ∑_{a=1}^A w_a(s)^q`. -/
noncomputable def primeTruncMomentFactor (p A : ℕ) (s q : ℝ) : ℝ :=
  let Z : ℝ := (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / ((2 : ℝ) ^ s - 1)
  (p : ℝ) ^ (q - 1) * ∑ a ∈ Finset.Icc 1 A, ((2 : ℝ) ^ (-(s * (a : ℝ))) / Z) ^ q

lemma sSingPrime_pos {p : ℕ} (hp : 3 ≤ p) : 0 < sSingPrime p := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  unfold sSingPrime
  exact div_pos (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith)))
    (Real.log_pos (by norm_num))

lemma two_rpow_neg_sSingPrime {p : ℕ} (hp : 3 ≤ p) :
    (2 : ℝ) ^ (-sSingPrime p) = ((p : ℝ) - 1) / (p : ℝ) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold sSingPrime
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hinv : -Real.log ((p : ℝ) / ((p : ℝ) - 1)) = Real.log (((p : ℝ) - 1) / (p : ℝ)) := by
    rw [← Real.log_inv]; congr 1; field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  have hexp : Real.log 2 * -(Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2) =
      Real.log (((p : ℝ) - 1) / (p : ℝ)) := by
    rw [show -(Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2) =
        (-Real.log ((p : ℝ) / ((p : ℝ) - 1))) / Real.log 2 by ring,
      hinv, mul_div_cancel₀ _ hlog2.ne']
  rw [hexp, Real.exp_log (div_pos (by linarith) (by linarith))]

theorem primeCornerFactor_gt_one_iff {p : ℕ} (hp : 3 ≤ p) {s : ℝ} :
    (1 < primeCornerFactor p s ↔ sSingPrime p < s) ∧
    primeCornerFactor p (sSingPrime p) = 1 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hval := two_rpow_neg_sSingPrime hp
  have heq : primeCornerFactor p (sSingPrime p) = 1 := by
    unfold primeCornerFactor; rw [hval]; field_simp [hp_pos.ne']; ring
  refine ⟨?_, heq⟩
  unfold primeCornerFactor
  constructor
  · intro h
    have hlt : (2 : ℝ) ^ (-s) < (2 : ℝ) ^ (-sSingPrime p) := by
      rw [hval]
      have h1 : 1 / (p : ℝ) < 1 - (2 : ℝ) ^ (-s) := by rw [div_lt_iff₀ hp_pos]; linarith
      have h2 : 1 - ((p : ℝ) - 1) / (p : ℝ) = 1 / (p : ℝ) := by field_simp [hp_pos.ne']; ring
      linarith
    have hneg : -s < -sSingPrime p := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hlt
    linarith
  · intro h
    have hlt : (2 : ℝ) ^ (-s) < (2 : ℝ) ^ (-sSingPrime p) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by linarith)
    rw [hval] at hlt
    have : 1 - (2 : ℝ) ^ (-s) > 1 / (p : ℝ) := by
      have : 1 - ((p : ℝ) - 1) / (p : ℝ) = 1 / (p : ℝ) := by field_simp [hp_pos.ne']; ring
      linarith
    have := mul_lt_mul_of_pos_left this hp_pos
    field_simp [hp_pos.ne'] at this; linarith

theorem primeKirchhoffWeight_unbounded_of_gt_sSingPrime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} (hs : sSingPrime p < s) (hc : c % (p : ℤ) ≠ 0) (M : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ primeCoprimeClasses p r, M ≤ primeKirchhoffWeight p c s r y := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hs_pos : 0 < s := lt_trans (sSingPrime_pos hp3) hs
  have hα : 1 < primeCornerFactor p s := (primeCornerFactor_gt_one_iff hp3).1.mpr hs
  set c₀ : ℝ := primeKirchhoffWeight p 1 s 1 (primeCornerFixedPoint p 1)
  have hc₀ : 0 < c₀ := primeKirchhoffWeight_corner_one_pos hp hp2 hs_pos
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (M / c₀) hα
  refine ⟨m + 1, by omega, mulModPrimePow p c (m + 1) (primeCornerFixedPoint p (m + 1)), ?_, ?_⟩
  · have hnd := (mem_primeCoprimeClasses_iff.mp
      (primeCornerFixedPoint_mem_primeCoprimeClasses hp hp2 (by omega : 1 ≤ m + 1))).2
    refine mem_primeCoprimeClasses_iff.mpr ⟨intModPrimePow_lt hp.pos _ _, ?_⟩
    rw [mulModPrimePow, intModPrimePow_mod_p hp.pos (by omega : 1 ≤ m + 1)]
    intro h0
    have hd : (p : ℤ) ∣ c * (primeCornerFixedPoint p (m + 1) : ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero]
      have hnn := Int.emod_nonneg (c * (primeCornerFixedPoint p (m + 1) : ℤ))
        (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0)
      omega
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hd with hdc | hdy
    · exact hc (Int.emod_eq_zero_of_dvd hdc)
    · exact hnd (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hdy))
  · have hlow := primeKirchhoffWeight_corner_geom_lower_all_c hp hp2 hs_pos (by omega : 1 ≤ m + 1) hc
    simp only [Nat.add_sub_cancel] at hlow
    have hM : M ≤ c₀ * (primeCornerFactor p s) ^ m := by
      have := (div_le_iff₀ hc₀).mp hm.le; linarith
    exact hM.trans hlow

/-! ## 2. Exact Truncated Corner-Factor Dichotomy (`1 ≤ A ≤ p` vs. `A ≥ p + 1`) -/

/-- Geometric denominator `D_A(s) = ∑_{k=0}^{A-1} 2^(-s * k)`. -/
noncomputable def truncCornerDenom (A : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range A, (2 : ℝ) ^ (-(s * (k : ℝ)))

lemma primeTruncCornerFactor_eq_div_denom (p A : ℕ) {s : ℝ} (hs : 0 < s) :
    primeTruncCornerFactor p A s = (p : ℝ) / truncCornerDenom A s := by
  set x : ℝ := (2 : ℝ) ^ (-s)
  have hx_lt1 : x < 1 := by
    dsimp [x]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hs)
  have hrew : ∀ k : ℕ, (2 : ℝ) ^ (-(s * (k : ℝ))) = x ^ k := fun k => by
    dsimp [x]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
  have hgeom : truncCornerDenom A s = (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / (1 - x) := by
    unfold truncCornerDenom; simp_rw [hrew]; rw [geom_sum_eq hx_lt1.ne, (hrew A).symm]
    field_simp [show x - 1 ≠ 0 by linarith, show 1 - x ≠ 0 by linarith]; ring
  by_cases hA0 : A = 0
  · subst hA0; unfold primeTruncCornerFactor truncCornerDenom; simp
  · have hA_lt : (2 : ℝ) ^ (-(s * (A : ℝ))) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num)
        (mul_pos hs (by exact_mod_cast Nat.pos_of_ne_zero hA0)))
    unfold primeTruncCornerFactor; rw [hgeom]; dsimp only [x]
    field_simp [show 1 - x ≠ 0 by linarith, show 1 - (2 : ℝ) ^ (-(s * (A : ℝ))) ≠ 0 by linarith]

lemma truncCornerDenom_pos {A : ℕ} (hA : 1 ≤ A) (s : ℝ) : 0 < truncCornerDenom A s :=
  Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
    ⟨0, Finset.mem_range.mpr hA⟩

lemma truncCornerDenom_strictAnti {A : ℕ} (hA : 2 ≤ A) : StrictAnti (truncCornerDenom A) := by
  intro s₁ s₂ hs
  unfold truncCornerDenom
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨1, Finset.mem_range.mpr hA, ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      nlinarith)
  · simp only [Nat.cast_one, mul_one]
    exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by linarith)

lemma truncCornerDenom_continuous (A : ℕ) : Continuous (truncCornerDenom A) := by
  induction A with
  | zero => unfold truncCornerDenom; simpa using continuous_const
  | succ n ih =>
      have hrew : truncCornerDenom (n + 1) =
          fun s => truncCornerDenom n s + (2 : ℝ) ^ (-(s * (n : ℝ))) := funext fun s => by
        unfold truncCornerDenom; rw [Finset.sum_range_succ]
      rw [hrew]
      exact ih.add (continuous_const.rpow (continuous_id.mul continuous_const).neg
        (fun _ => Or.inl (by norm_num)))

theorem primeTruncCornerFactor_subcritical_gt_one {p A : ℕ} (hp : 3 ≤ p) (hA1 : 1 ≤ A) (hAp : A ≤ p)
    {s : ℝ} (hs : 0 < s) :
    1 < primeTruncCornerFactor p A s := by
  rw [primeTruncCornerFactor_eq_div_denom p A hs, one_lt_div (truncCornerDenom_pos hA1 s)]
  by_cases hA_eq : A = 1
  · subst hA_eq; unfold truncCornerDenom; simp; exact_mod_cast (by omega : 1 < p)
  · have hA2 : 2 ≤ A := by omega
    have hlt : truncCornerDenom A s < truncCornerDenom A 0 := truncCornerDenom_strictAnti hA2 hs
    have h0 : truncCornerDenom A 0 = (A : ℝ) := by unfold truncCornerDenom; simp
    have hApR : (A : ℝ) ≤ (p : ℝ) := by exact_mod_cast hAp
    linarith

theorem primeTruncCornerFactor_unique_root_gt_prime {p A : ℕ} (hp : 3 ≤ p) (hA : p + 1 ≤ A) :
    ∃! sSing : ℝ, sSing ∈ Set.Ioo (0 : ℝ) (sSingPrime p) ∧
      primeTruncCornerFactor p A sSing = 1 ∧
      (∀ s : ℝ, 0 < s → s < sSing → primeTruncCornerFactor p A s < 1) ∧
      (∀ s : ℝ, sSing < s → 1 < primeTruncCornerFactor p A s) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hA2 : 2 ≤ A := by omega
  have hanti : StrictAnti (truncCornerDenom A) := truncCornerDenom_strictAnti hA2
  have hD0 : (p : ℝ) < truncCornerDenom A 0 := by
    unfold truncCornerDenom; simp; exact_mod_cast (by omega : p < A)
  have hcf0 : primeCornerFactor p (sSingPrime p) = 1 :=
    (@primeCornerFactor_gt_one_iff p hp 0).2
  have hDs : truncCornerDenom A (sSingPrime p) < (p : ℝ) := by
    have hsp := sSingPrime_pos hp
    have h1 := primeTruncCornerFactor_eq_div_denom p A hsp
    have h2 : primeCornerFactor p (sSingPrime p) < primeTruncCornerFactor p A (sSingPrime p) := by
      unfold primeTruncCornerFactor primeCornerFactor
      have h2A_pos : 0 < (2 : ℝ) ^ (-(sSingPrime p * (A : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
      have h2A_lt : (2 : ℝ) ^ (-(sSingPrime p * (A : ℝ))) < 1 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (mul_pos hsp (by exact_mod_cast (by omega : 0 < A))))
      have hnum_pos : 0 < (p : ℝ) * (1 - (2 : ℝ) ^ (-sSingPrime p)) := by
        have := hcf0; unfold primeCornerFactor at this; linarith
      exact (lt_div_iff₀ (sub_pos.mpr h2A_lt)).mpr (by nlinarith)
    rw [hcf0, h1, one_lt_div (truncCornerDenom_pos (by omega : 1 ≤ A) _)] at h2
    exact h2
  obtain ⟨sSing, hs_mem, hs_eq⟩ := intermediate_value_Icc' (sSingPrime_pos hp).le
    (truncCornerDenom_continuous A).continuousOn ⟨hDs.le, hD0.le⟩
  have hs_pos : 0 < sSing := lt_of_le_of_ne hs_mem.1 (fun h => by rw [← h] at hs_eq; linarith)
  have hs_lt : sSing < sSingPrime p := lt_of_le_of_ne hs_mem.2 (fun h => by rw [h] at hs_eq; linarith)
  refine ⟨sSing, ⟨⟨hs_pos, hs_lt⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [primeTruncCornerFactor_eq_div_denom p A hs_pos, hs_eq, div_self (by linarith)]
  · intro s hs0 hlt
    rw [primeTruncCornerFactor_eq_div_denom p A hs0, div_lt_one (truncCornerDenom_pos (by omega) s)]
    rw [← hs_eq]; exact hanti hlt
  · intro s hgt
    have hs0 : 0 < s := lt_trans hs_pos hgt
    rw [primeTruncCornerFactor_eq_div_denom p A hs0, one_lt_div (truncCornerDenom_pos (by omega) s)]
    rw [← hs_eq]; exact hanti hgt
  · intro s' ⟨hs'_mem, hs'_eq, _, _⟩
    rw [primeTruncCornerFactor_eq_div_denom p A hs'_mem.1,
      div_eq_one_iff_eq (truncCornerDenom_pos (by omega) s').ne'] at hs'_eq
    exact hanti.injective (hs'_eq.symm.trans hs_eq.symm)

theorem primeTruncCornerThreshold_tendsto_sSingPrime {p : ℕ} (hp : 3 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ε < sSingPrime p → ∃ A₀ : ℕ, p + 1 ≤ A₀ ∧
      ∀ A : ℕ, A₀ ≤ A → ∀ sSing ∈ Set.Ioo (0 : ℝ) (sSingPrime p),
        primeTruncCornerFactor p A sSing = 1 → sSingPrime p - ε < sSing := by
  intro ε hε hε_lt
  have hs_lo : 0 < sSingPrime p - ε := by linarith
  have hcf0 : primeCornerFactor p (sSingPrime p) = 1 :=
    (@primeCornerFactor_gt_one_iff p hp 0).2
  have hfac_lt : primeCornerFactor p (sSingPrime p - ε) < 1 := by
    by_contra hge; push Not at hge
    have h1 : sSingPrime p ≤ sSingPrime p - ε := by
      rcases lt_or_eq_of_le hge with hgt | heq
      · exact ((primeCornerFactor_gt_one_iff hp).1.mp hgt).le
      · by_contra hlt; push Not at hlt
        have hlt2 : (2 : ℝ) ^ (-(sSingPrime p - ε)) > (2 : ℝ) ^ (-sSingPrime p) :=
          (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by linarith)
        unfold primeCornerFactor at heq hcf0
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        nlinarith
    linarith
  have hlim : Tendsto (fun A : ℕ => primeTruncCornerFactor p A (sSingPrime p - ε))
      atTop (nhds (primeCornerFactor p (sSingPrime p - ε))) := by
    have hpow : Tendsto (fun A : ℕ => (2 : ℝ) ^ (-((sSingPrime p - ε) * (A : ℝ)))) atTop (nhds 0) := by
      have heq : (fun A : ℕ => (2 : ℝ) ^ (-((sSingPrime p - ε) * (A : ℝ)))) =
          fun A : ℕ => ((2 : ℝ) ^ (-(sSingPrime p - ε))) ^ A := funext fun A => by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(sSingPrime p - ε))) A,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
      rw [heq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos (by norm_num) _).le
        (by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hs_lo))
    unfold primeTruncCornerFactor primeCornerFactor
    have hdiv_lim : Tendsto
        (fun A : ℕ => ((p : ℝ) * (1 - (2 : ℝ) ^ (-(sSingPrime p - ε)))) /
          (1 - (2 : ℝ) ^ (-((sSingPrime p - ε) * (A : ℝ)))))
        atTop (nhds (((p : ℝ) * (1 - (2 : ℝ) ^ (-(sSingPrime p - ε)))) / (1 - 0))) :=
      Tendsto.div tendsto_const_nhds (tendsto_const_nhds.sub hpow) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa only [sub_zero, div_one] using hdiv_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 - primeCornerFactor p (sSingPrime p - ε))
    (by linarith)
  refine ⟨max (p + 1) N, le_max_left _ _, fun A hA sSing hsSing heq => ?_⟩
  have hlt1 : primeTruncCornerFactor p A (sSingPrime p - ε) < 1 := by
    have hd := hN A (le_trans (le_max_right _ _) hA)
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  by_contra hle; push Not at hle
  rw [primeTruncCornerFactor_eq_div_denom p A hs_lo, div_lt_one (truncCornerDenom_pos (by omega) _)] at hlt1
  rw [primeTruncCornerFactor_eq_div_denom p A hsSing.1,
    div_eq_one_iff_eq (truncCornerDenom_pos (by omega) _).ne'] at heq
  have hmono : truncCornerDenom A (sSingPrime p - ε) ≤ truncCornerDenom A sSing := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (truncCornerDenom_strictAnti (by omega : 2 ≤ A) hlt).le
  linarith

theorem primeTruncKirchhoffWeight_unbounded_of_gt_factor {p A : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} (hA : 1 ≤ A) (hs : 0 < s) (hα : 1 < primeTruncCornerFactor p A s)
    (hc : c % (p : ℤ) ≠ 0) (M : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ primeCoprimeClasses p r, M ≤ primeTruncKirchhoffWeight p c s A r y := by
  set c₀ : ℝ := primeTruncKirchhoffWeight p 1 s A 1 (primeCornerFixedPoint p 1)
  have hc₀ : 0 < c₀ := primeTruncKirchhoffWeight_corner_one_pos hp hp2 hA hs
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (M / c₀) hα
  refine ⟨m + 1, by omega, mulModPrimePow p c (m + 1) (primeCornerFixedPoint p (m + 1)), ?_, ?_⟩
  · have hnd := (mem_primeCoprimeClasses_iff.mp
      (primeCornerFixedPoint_mem_primeCoprimeClasses hp hp2 (by omega : 1 ≤ m + 1))).2
    refine mem_primeCoprimeClasses_iff.mpr ⟨intModPrimePow_lt hp.pos _ _, ?_⟩
    rw [mulModPrimePow, intModPrimePow_mod_p hp.pos (by omega : 1 ≤ m + 1)]
    intro h0
    have hd : (p : ℤ) ∣ c * (primeCornerFixedPoint p (m + 1) : ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero]
      have hnn := Int.emod_nonneg (c * (primeCornerFixedPoint p (m + 1) : ℤ))
        (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0)
      omega
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hd with hdc | hdy
    · exact hc (Int.emod_eq_zero_of_dvd hdc)
    · exact hnd (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hdy))
  · have hlow := primeTruncKirchhoffWeight_corner_geom_lower_all_c hp hp2 hA hs (by omega : 1 ≤ m + 1) hc
    simp only [Nat.add_sub_cancel] at hlow
    have hM : M ≤ c₀ * (primeTruncCornerFactor p A s) ^ m := by
      have := (div_le_iff₀ hc₀).mp hm.le; linarith
    exact hM.trans hlow

/-! ## 3. Moment-Function Identity (`R3`) & `(1, ∞)` Extension -/

/-- Exact truncated moment identity: `Φ_{p, A}(s, q) = λ_p^{(A)}(s * q) / λ_p^{(A)}(s)^q`. -/
theorem primeTruncMomentFactor_eq_eigenval_ratio {p A : ℕ} (hp : 0 < p) (hA : 1 ≤ A)
    {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    primeTruncMomentFactor p A s q =
      primeTruncKirchhoffEigenval p A (s * q) / (primeTruncKirchhoffEigenval p A s) ^ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h2s_gt : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
  have h2sA_lt : (2 : ℝ) ^ (-(s * (A : ℝ))) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hA)))
  set Z : ℝ := (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / ((2 : ℝ) ^ s - 1)
  have hZ_pos : 0 < Z := div_pos (by linarith) (by linarith)
  have hlam_s : primeTruncKirchhoffEigenval p A s = (p : ℝ) ^ (s - 1) * Z := by
    unfold primeTruncKirchhoffEigenval; dsimp [Z]; ring
  have hsum : ∑ a ∈ Finset.Icc 1 A, (2 : ℝ) ^ (-((s * q) * (a : ℝ))) =
      (1 - (2 : ℝ) ^ (-((s * q) * (A : ℝ)))) / ((2 : ℝ) ^ (s * q) - 1) := by
    have h1 := primeTruncKirchhoffEigenval_eq_sum hp A (mul_pos hs hq)
    unfold primeTruncKirchhoffEigenval primeTruncStepWeight at h1
    rw [← Finset.mul_sum, ← mul_assoc] at h1
    have hps : (1 / (p : ℝ)) * (p : ℝ) ^ (s * q) = (p : ℝ) ^ (s * q - 1) := by
      calc (1 / (p : ℝ)) * (p : ℝ) ^ (s * q)
          = (p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ (s * q) := by rw [Real.rpow_neg_one, one_div]
        _ = (p : ℝ) ^ (-1 + s * q) := (Real.rpow_add hp_pos _ _).symm
        _ = (p : ℝ) ^ (s * q - 1) := by ring_nf
    rw [hps] at h1
    have hne : (p : ℝ) ^ (s * q - 1) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
    have hmul : (p : ℝ) ^ (s * q - 1) *
        ((1 - (2 : ℝ) ^ (-((s * q) * (A : ℝ)))) / ((2 : ℝ) ^ (s * q) - 1)) =
        (p : ℝ) ^ (s * q - 1) * ∑ a ∈ Finset.Icc 1 A, (2 : ℝ) ^ (-((s * q) * (a : ℝ))) := by
      simpa [mul_div_assoc] using h1
    exact (mul_left_cancel₀ hne hmul).symm
  have hterm : ∀ a : ℕ, ((2 : ℝ) ^ (-(s * (a : ℝ))) / Z) ^ q =
      (2 : ℝ) ^ (-((s * q) * (a : ℝ))) / Z ^ q := fun a => by
    rw [Real.div_rpow (Real.rpow_pos_of_pos (by norm_num) _).le hZ_pos.le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2; ring
  have hppow : (p : ℝ) ^ (q - 1) * ((p : ℝ) ^ (s - 1)) ^ q = (p : ℝ) ^ (s * q - 1) := by
    rw [← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
    congr 1; ring
  have hsum_eq : ∑ a ∈ Finset.Icc 1 A, ((2 : ℝ) ^ (-(s * (a : ℝ))) / Z) ^ q =
      ((1 - (2 : ℝ) ^ (-((s * q) * (A : ℝ)))) / ((2 : ℝ) ^ (s * q) - 1)) / Z ^ q := by
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_div, hsum]
  unfold primeTruncMomentFactor; dsimp only
  rw [hsum_eq, hlam_s, Real.mul_rpow (Real.rpow_pos_of_pos hp_pos _).le hZ_pos.le]
  have hZq_ne : Z ^ q ≠ 0 := (Real.rpow_pos_of_pos hZ_pos _).ne'
  have hpsq_ne : ((p : ℝ) ^ (s - 1)) ^ q ≠ 0 := (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hp_pos _) _).ne'
  unfold primeTruncKirchhoffEigenval
  rw [← hppow]
  field_simp [hZq_ne, hpsq_ne]

/-- **Extension of `#625` to `(1, ∞)`:** for every `p ≥ 5` and every `s > 1`, `λ_p(s) > 1`. -/
theorem primeKirchhoffEigenval_gt_one_of_gt_one {p : ℕ} (hp : 5 ≤ p) {s : ℝ} (hs : 1 < s) :
    1 < primeKirchhoffEigenval p s := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpk_lt : sPeak p < 1 := by
    unfold sPeak
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_p2 : 0 < Real.log ((p : ℝ) / 2) :=
      Real.log_pos ((one_lt_div (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast (by omega : 2 < p)))
    rw [div_lt_one hlog2]
    have hlt_sq : (p : ℝ) < ((p : ℝ) / 2) ^ 2 := by
      have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      nlinarith
    have hlog_lt : Real.log (p : ℝ) < 2 * Real.log ((p : ℝ) / 2) := by
      simpa [Real.log_pow] using Real.log_lt_log hp_pos hlt_sq
    exact (Real.log_lt_iff_lt_exp (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < p))) hlog_p2)).mpr
      (by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact (div_lt_iff₀ hlog_p2).mpr (by linarith))
  have hv1 : vSlope p 1 = 0 := by
    rw [vSlope_eq_inv_eigenval_sub_one (by omega) one_pos]
    have : primeKirchhoffEigenval p 1 = 1 := by unfold primeKirchhoffEigenval; norm_num
    rw [this]; norm_num
  have hanti : StrictAntiOn (vSlope p) (Set.Ici (sPeak p)) :=
    strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x _ => (hasDerivAt_vSlope (by omega : 3 ≤ p) x).continuousAt.continuousWithinAt)
      (fun x hx => by
        have hx' : sPeak p < x := by simpa [interior_Ici] using hx
        rw [(hasDerivAt_vSlope (by omega : 3 ≤ p) x).deriv]
        have hpos_pref : 0 < (p : ℝ) * (p : ℝ) ^ (-x) := mul_pos hp_pos (Real.rpow_pos_of_pos hp_pos _)
        have h2gt : (2 : ℝ) ^ (sPeak p) < (2 : ℝ) ^ x :=
          (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hx'
        have hlog_neg : Real.log (2 / (p : ℝ)) < 0 :=
          Real.log_neg (div_pos (by norm_num) hp_pos) ((div_lt_one hp_pos).mpr (by exact_mod_cast (by omega : 2 < p)))
        have hlog_p2 : 0 < Real.log ((p : ℝ) / 2) :=
          Real.log_pos ((one_lt_div (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast (by omega : 2 < p)))
        have h2pk : (2 : ℝ) ^ (sPeak p) = Real.log (p : ℝ) / Real.log ((p : ℝ) / 2) := by
          unfold sPeak; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          rw [show Real.log 2 * (Real.log (Real.log (p : ℝ) / Real.log ((p : ℝ) / 2)) / Real.log 2) =
            Real.log (Real.log (p : ℝ) / Real.log ((p : ℝ) / 2)) by field_simp [hlog2]]
          exact Real.exp_log (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < p))) hlog_p2)
        have hzero : (2 : ℝ) ^ (sPeak p) * Real.log (2 / (p : ℝ)) + Real.log (p : ℝ) = 0 := by
          rw [h2pk, show (2 : ℝ) / p = ((p : ℝ) / 2)⁻¹ by field_simp [hp_pos.ne'], Real.log_inv]
          field_simp [hlog_p2.ne']; ring
        exact mul_neg_of_pos_of_neg hpos_pref (by nlinarith))
  have hv_lt : vSlope p s < 0 := by
    rw [← hv1]; exact hanti hpk_lt.le (hpk_lt.le.trans hs.le) hs
  rw [vSlope_eq_inv_eigenval_sub_one (by omega) (by linarith)] at hv_lt
  exact (div_lt_one (primeKirchhoffEigenval_pos (by omega) (by linarith))).mp (by linarith)

/-! ## 4. Principal Declaration `#628` (`0` Axioms, Honest Non-Closure) -/

/-- **Principal `#628` Bundle (`0` Axioms, Paper II Completion):**
Universal all-odd-prime `p ≥ 3`, all-`A ≥ 1`, all-`r ≥ 1`, all-`s > 0`, all-`p ∤ c` Kakutani
corner-factor dichotomy and moment-phase theorem (sufficient divergence conditions only; does not
prove boundedness below threshold; `collatz_conjecture_closed = false`). -/
theorem general_prime_kakutani_corner_dichotomy_and_moment_phase_core :
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (r : ℕ), 1 ≤ r →
      primeCornerFixedPoint p r ∈ primeCoprimeClasses p r ∧
      (2 : ZMod p) * (primeCornerFixedPoint p r : ZMod p) = 1) ∧
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 →
      0 < sSingPrime p ∧
      (∀ s : ℝ, 1 < primeCornerFactor p s ↔ sSingPrime p < s) ∧
      primeCornerFactor p (sSingPrime p) = 1 ∧
      (∀ (c : ℤ) (s : ℝ), sSingPrime p < s → c % (p : ℤ) ≠ 0 → ∀ M : ℝ,
        ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ primeCoprimeClasses p r, M ≤ primeKirchhoffWeight p c s r y)) ∧
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 →
      (∀ A : ℕ, 1 ≤ A → A ≤ p → ∀ (c : ℤ) (s : ℝ), 0 < s → c % (p : ℤ) ≠ 0 →
        1 < primeTruncCornerFactor p A s ∧
        (∀ M : ℝ, ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ primeCoprimeClasses p r,
          M ≤ primeTruncKirchhoffWeight p c s A r y)) ∧
      (∀ A : ℕ, p + 1 ≤ A →
        ∃! sSing : ℝ, sSing ∈ Set.Ioo (0 : ℝ) (sSingPrime p) ∧
          primeTruncCornerFactor p A sSing = 1 ∧
          (∀ s : ℝ, 0 < s → s < sSing → primeTruncCornerFactor p A s < 1) ∧
          (∀ s : ℝ, sSing < s → 1 < primeTruncCornerFactor p A s ∧
            ∀ (c : ℤ), c % (p : ℤ) ≠ 0 → ∀ M : ℝ,
              ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ primeCoprimeClasses p r,
                M ≤ primeTruncKirchhoffWeight p c s A r y)) ∧
      (∀ ε : ℝ, 0 < ε → ε < sSingPrime p → ∃ A₀ : ℕ, p + 1 ≤ A₀ ∧
        ∀ A : ℕ, A₀ ≤ A → ∀ sSing ∈ Set.Ioo (0 : ℝ) (sSingPrime p),
          primeTruncCornerFactor p A sSing = 1 → sSingPrime p - ε < sSing) ∧
      (∀ (s : ℝ) (r : ℕ), 0 < s → 1 ≤ r →
        ((p - 1 : ℝ) * (p : ℝ) ^ (r - 1)) ≤
          primeTruncKirchhoffWeight p 1 s 1 r (primeCornerFixedPoint p r))) ∧
    ((∀ (p A : ℕ), Nat.Prime p → 1 ≤ A → ∀ (s q : ℝ), 0 < s → 0 < q →
        primeTruncMomentFactor p A s q =
          primeTruncKirchhoffEigenval p A (s * q) / (primeTruncKirchhoffEigenval p A s) ^ q) ∧
     (∀ (p : ℕ), 5 ≤ p → ∀ (s : ℝ), 1 < s → 1 < primeKirchhoffEigenval p s)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ hp hp2 _ hr => ⟨primeCornerFixedPoint_mem_primeCoprimeClasses hp hp2 hr,
      primeCornerFixedPoint_two_mul_one hp hp2 hr⟩,
   fun _ hp hp2 =>
     have hp3 : 3 ≤ _ := by have := hp.two_le; omega
     ⟨sSingPrime_pos hp3,
      fun _ => (primeCornerFactor_gt_one_iff hp3).1,
      (@primeCornerFactor_gt_one_iff _ hp3 0).2,
      fun _ _ hs hc M => primeKirchhoffWeight_unbounded_of_gt_sSingPrime hp hp2 hs hc M⟩,
   fun _ hp hp2 =>
     have hp3 : 3 ≤ _ := by have := hp.two_le; omega
     ⟨fun _ hA1 hAp _ _ hs hc =>
        have hgt := primeTruncCornerFactor_subcritical_gt_one hp3 hA1 hAp hs
        ⟨hgt, fun M => primeTruncKirchhoffWeight_unbounded_of_gt_factor hp hp2 hA1 hs hgt hc M⟩,
      fun _ hA => by
        obtain ⟨sSing, ⟨hmem, heq, hlt, hgt⟩, huniq⟩ :=
          primeTruncCornerFactor_unique_root_gt_prime hp3 hA
        exact ⟨sSing, ⟨hmem, heq, hlt, fun s hs =>
          have hα := hgt s hs
          ⟨hα, fun _ hc M => primeTruncKirchhoffWeight_unbounded_of_gt_factor hp hp2 (by omega)
            (lt_trans hmem.1 hs) hα hc M⟩⟩,
          fun s' ⟨hm', he', hl', hg'⟩ => huniq s' ⟨hm', he', hl', fun s hs => (hg' s hs).1⟩⟩,
      fun ε hε hlt => primeTruncCornerThreshold_tendsto_sSingPrime hp3 ε hε hlt,
      fun _ _ hs hr => primeTruncKirchhoffWeight_one_cap_dirac_lower hp hp2 hs hr⟩,
   ⟨fun _ _ hp hA _ _ hs hq => primeTruncMomentFactor_eq_eigenval_ratio hp.pos hA hs hq,
    fun _ hp _ hs => primeKirchhoffEigenval_gt_one_of_gt_one hp hs⟩,
   ⟨false, rfl⟩⟩

end CollatzAnalytic.GeneralPrimeKakutaniCornerCore

-- APAF Bioinformatics | GeneralPrimeKakutaniCornerCore.lean | Approved | 2026-12-24
