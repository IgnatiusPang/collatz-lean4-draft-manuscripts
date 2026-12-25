/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MacroChainResolventKirchhoffBase

/-!
# Chain-Collapsed Macro-Step Kirchhoff Operator, Sherman-Morrison Eigenvalue, & Endpoint Lock (`#629`)

Completes the universal odd-prime macro-chain resolvent theorem unconditionally (`0` extra axioms,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides):

1. **Exact Sherman-Morrison Eigenvalue (`primeMacroEigenval_eq_sherman_morrison`):**
   `μ_p(s) = (λ_p(s) - α_p(s)) / (1 - α_p(s)) = p^(s - 1) / ((2^s - p^(s - 1)) * (2^s - 1))`,
   with exact amplification identity `μ_p(s) - 1 = (λ_p(s) - 1) / (1 - α_p(s))` (so collapsing
   `a = 1` ascending chains amplifies every deviation from `1` by `(1 - α_p(s))⁻¹ > 1` on `0 < s ≤ 1`).
2. **Universal `r`-Step Rank-`1` Nilpotency & `p ∤ c` Conjugacy (`primeMacroKirchhoffOp_iterate_r_eq_rank_one`):**
   For every odd prime `p ≥ 3`, `r ≥ 1`, `s ∈ (0, 1]` (more generally `s > 0` with `α_p(s) ≠ 1`), and
   `c : ℤ` with `p ∤ c`, `(M_{p, r}^{(c)}(s))^[r]` collapses to rank `1` with eigenvalue `μ_p(s)^r`
   and exact `p ∤ c` conjugacy.
3. **Exact `s = 1` Stationary-Weight Invariance (`primeMacroKirchhoffOp_fixes_kirchhoffWeight_of_eig_one`):**
   At `s = 1`, `μ_p(1) = λ_p(1) = 1` and `M_{p, r}^{(c)}(1)` fixes `K_{p, r}^{(c)}(1)`'s exact
   stationary eigenweight `h_{p, r}^{(c, 1)}` identically.
4. **Universal First-to-Last Ascending Chain Endpoint Lock & `1`-Circuit Diophantine Law:**
   For every `a, L : ℕ`, `c : ℤ`, and sequence satisfying `a * x_k + c = 2 * x_{k + 1}`,
   `2^L * ((a - 2) * x_L + c) = a^L * ((a - 2) * x_0 + c)` (reducing at `a = 3` to
   `2^L * (x_L + c) = 3^L * (x_0 + c)`), yielding `q * (2^(L + a) - 3^(L + 1)) = c * (2^(a - 1) - 1)`
   with explicit `3x + 1`, `3x - 1`, and `3x + 5` witnesses.
5. **Principal Declaration `#629`:**
   `macro_chain_resolvent_kirchhoff_sherman_morrison_and_endpoint_lock_core`
   (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.MacroChainResolventKirchhoffCore

open scoped BigOperators
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
open CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase
open CollatzAnalytic.GeneralPrimeTruncatedNilpotencyBase
open CollatzAnalytic.MacroChainResolventKirchhoffBase

/-! ## 1. Macro-Step Operator & Sherman-Morrison Eigenvalue -/

/-- Chain-collapsed macro-step backward Kirchhoff operator `M_{p, r}^{(c)}(s) = R (K - A)`. -/
noncomputable def primeMacroKirchhoffOp (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  primeChainResolventOp p c s r (primeDropOp p c s r f) y

/-- Sherman-Morrison macro eigenvalue `μ_p(s) = (λ_p(s) - α_p(s)) / (1 - α_p(s))`. -/
noncomputable def primeMacroEigenval (p : ℕ) (s : ℝ) : ℝ :=
  (primeKirchhoffEigenval p s - primeChainEigenval p s) / (1 - primeChainEigenval p s)

/-- Normalised macro-step stationary eigenweight `h_{macro, p, r}^{(c, s)}`. -/
noncomputable def primeMacroWeight (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (y : ℕ) : ℝ :=
  (primeMacroEigenval p s)⁻¹ ^ r * ((primeMacroKirchhoffOp p c s r)^[r] (fun _ => 1) y)

/-- **Exact Closed-Form Sherman-Morrison Identity (`μ_p(s) = p^(s - 1) / ((2^s - p^(s - 1))(2^s - 1))`).** -/
theorem primeMacroEigenval_eq_sherman_morrison (p : ℕ) {s : ℝ} (hs : 0 < s)
    (hα : primeChainEigenval p s ≠ 1) :
    primeMacroEigenval p s =
      (p : ℝ) ^ (s - 1) / (((2 : ℝ) ^ s - (p : ℝ) ^ (s - 1)) * ((2 : ℝ) ^ s - 1)) := by
  have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h2m1 : (2 : ℝ) ^ s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)).ne'
  have hdiff : (2 : ℝ) ^ s - (p : ℝ) ^ (s - 1) ≠ 0 := by
    intro h0; apply hα; unfold primeChainEigenval
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [h2s]; linarith
  have h1α : 1 - primeChainEigenval p s ≠ 0 := sub_ne_zero.mpr hα.symm
  unfold primeMacroEigenval primeKirchhoffEigenval primeChainEigenval
  unfold primeChainEigenval at h1α
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h1α ⊢
  field_simp [h2s, h2m1, hdiff, h1α]; ring

/-- **Exact Amplification Law `μ_p(s) - 1 = (λ_p(s) - 1) / (1 - α_p(s))`.** -/
theorem primeMacroEigenval_sub_one_eq (p : ℕ) {s : ℝ} (hα : primeChainEigenval p s ≠ 1) :
    primeMacroEigenval p s - 1 =
      (primeKirchhoffEigenval p s - 1) / (1 - primeChainEigenval p s) := by
  have h1α : 1 - primeChainEigenval p s ≠ 0 := sub_ne_zero.mpr hα.symm
  unfold primeMacroEigenval; field_simp [h1α]; ring

lemma primeMacroEigenval_at_one (p : ℕ) :
    primeMacroEigenval p 1 = 1 := by
  have hsub := primeMacroEigenval_sub_one_eq p (by rw [primeChainEigenval_at_one]; norm_num)
  have hlam : primeKirchhoffEigenval p 1 = 1 := by unfold primeKirchhoffEigenval; norm_num
  rw [hlam, sub_self, zero_div] at hsub
  linarith

lemma primeMacroEigenval_pos {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 < s)
    (hα : primeChainEigenval p s < 1) :
    0 < primeMacroEigenval p s := by
  have h1 : 0 < 1 - primeChainEigenval p s := by linarith
  have h2 : 0 < (2 : ℝ) ^ s - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
  have hdiff : 0 < (2 : ℝ) ^ s - (p : ℝ) ^ (s - 1) := by
    unfold primeChainEigenval at hα
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hα
    have : (p : ℝ) ^ (s - 1) / (2 : ℝ) ^ s < 1 := by simpa [div_eq_mul_inv] using hα
    linarith [(div_lt_one h2s).mp this]
  rw [primeMacroEigenval_eq_sherman_morrison p hs hα.ne]
  exact div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp) _) (mul_pos hdiff h2)

/-- **Exact Amplification Dichotomy (`0 < α_p(s) < 1`): pushes `λ < 1` strictly lower, `λ > 1` strictly higher.** -/
theorem primeMacroEigenval_amplification_dichotomy {p : ℕ} (hp : 1 ≤ p) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (primeKirchhoffEigenval p s < 1 → primeMacroEigenval p s < primeKirchhoffEigenval p s) ∧
    (primeKirchhoffEigenval p s = 1 → primeMacroEigenval p s = 1) ∧
    (1 < primeKirchhoffEigenval p s → primeKirchhoffEigenval p s < primeMacroEigenval p s) := by
  have hα_pos : 0 < primeChainEigenval p s := primeChainEigenval_pos (by omega : 0 < p) s
  have hα_lt1 : primeChainEigenval p s < 1 := primeChainEigenval_lt_one_of_le_one hp hs0 hs1
  have hsub := primeMacroEigenval_sub_one_eq p hα_lt1.ne
  have hdiff : primeMacroEigenval p s - primeKirchhoffEigenval p s =
      primeChainEigenval p s * (primeKirchhoffEigenval p s - 1) / (1 - primeChainEigenval p s) := by
    have h1α : 1 - primeChainEigenval p s ≠ 0 := by linarith
    unfold primeMacroEigenval; field_simp [h1α]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have : primeMacroEigenval p s - primeKirchhoffEigenval p s < 0 := by
      rw [hdiff]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα_pos (by linarith)) (by linarith)
    linarith
  · intro heq; rw [heq, sub_self, zero_div] at hsub; linarith
  · intro hgt
    have : 0 < primeMacroEigenval p s - primeKirchhoffEigenval p s := by
      rw [hdiff]; exact div_pos (mul_pos hα_pos (by linarith)) (by linarith)
    linarith

/-! ## 2. Basic Properties, Fibre Factorisation, Mean Scaling, & `r`-Step Rank-`1` Nilpotency -/

lemma primeMacroKirchhoffOp_mod_eq (p : ℕ) (c : ℤ) (s : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (f : ℕ → ℝ) (y : ℕ) :
    primeMacroKirchhoffOp p c s r f (y % p ^ r) = primeMacroKirchhoffOp p c s r f y :=
  primeChainResolventOp_mod_eq_of_mod hr (fun x => primeDropOp_mod_eq p c s r f x) y

lemma primeMacroKirchhoffOp_smul (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (β : ℝ)
    (f : ℕ → ℝ) (y : ℕ) :
    primeMacroKirchhoffOp p c s r (fun x => β * f x) y =
      β * primeMacroKirchhoffOp p c s r f y := by
  unfold primeMacroKirchhoffOp
  have h : primeDropOp p c s r (fun x => β * f x) = fun x => β * primeDropOp p c s r f x :=
    funext (primeDropOp_smul p c s r β f)
  rw [h, primeChainResolventOp_smul]

lemma primeMacroKirchhoffOp_congr_mod {p : ℕ} (hp : 0 < p) {c : ℤ} {s : ℝ} {r : ℕ}
    {f g : ℕ → ℝ} (hfg : ∀ x, x < p ^ r → x % p ≠ 0 → f x = g x) (y : ℕ) :
    primeMacroKirchhoffOp p c s r f y = primeMacroKirchhoffOp p c s r g y := by
  have hd : primeDropOp p c s r f = primeDropOp p c s r g :=
    funext (primeDropOp_congr_mod hp hfg)
  unfold primeMacroKirchhoffOp; rw [hd]

lemma primeMacroKirchhoffOp_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (f : ℕ → ℝ) (y : ℕ) :
    primeMacroKirchhoffOp p c s r f (mulModPrimePow p c r y) =
      primeMacroKirchhoffOp p 1 s r (fun x => f (mulModPrimePow p c r x)) y := by
  unfold primeMacroKirchhoffOp
  rw [primeChainResolventOp_odd_c_conjugacy hp hr hc]
  congr 1; funext x
  exact primeDropOp_odd_c_conjugacy hp hr hc f x

lemma primeMacroKirchhoffOp_iterate_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ}
    {r : ℕ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((primeMacroKirchhoffOp p c s r)^[n] f) (mulModPrimePow p c r y) =
        ((primeMacroKirchhoffOp p 1 s r)^[n] (fun x => f (mulModPrimePow p c r x))) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        primeMacroKirchhoffOp_odd_c_conjugacy hp hr hc]
      exact primeMacroKirchhoffOp_congr_mod hp.pos
        (fun x _ _ => primeMacroKirchhoffOp_iterate_odd_c_conjugacy hp hr hc n f x) y

theorem primeMacroKirchhoffOp_eq_of_primeFibreAvg {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    primeMacroKirchhoffOp p c s r f y =
      primeMacroKirchhoffOp p c s r (primeFibreAvg p r f) y := by
  unfold primeMacroKirchhoffOp
  have hd : primeDropOp p c s r f = primeDropOp p c s r (primeFibreAvg p r f) :=
    funext (primeDropOp_eq_of_primeFibreAvg hp hp2 hr f)
  rw [hd]

theorem primeFibreAvg_primeMacroKirchhoffOp_eq {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 2 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (hα : primeChainEigenval p s ≠ 1) (f : ℕ → ℝ) (y : ℕ) :
    primeFibreAvg p r (primeMacroKirchhoffOp p c s r f) y =
      primeMacroKirchhoffOp p c s (r - 1) (primeFibreAvg p r f) y := by
  unfold primeMacroKirchhoffOp
  rw [primeFibreAvg_primeChainResolventOp_eq hp hp2 hs hr hc hα]
  congr 1; funext x
  exact primeFibreAvg_primeDropOp_eq hp hp2 hs hr f x

private lemma primeFibreAvg_iterate_macroOp {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 2 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (hα : primeChainEigenval p s ≠ 1) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      primeFibreAvg p r ((primeMacroKirchhoffOp p c s r)^[n] f) y =
        ((primeMacroKirchhoffOp p c s (r - 1))^[n] (primeFibreAvg p r f)) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        primeFibreAvg_primeMacroKirchhoffOp_eq hp hp2 hs hr hc hα,
        show primeFibreAvg p r ((primeMacroKirchhoffOp p c s r)^[n] f) =
          (primeMacroKirchhoffOp p c s (r - 1))^[n] (primeFibreAvg p r f) from
          funext (primeFibreAvg_iterate_macroOp hp hp2 hs hr hc hα n f)]

/-- **Universal Mean Scaling `mean(M_{p, r}^{(c)}(s) f) = μ_p(s) * mean(f)`.** -/
theorem primeMacroKirchhoffOp_preserves_mean_scaled {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (hα : primeChainEigenval p s ≠ 1) (f : ℕ → ℝ) :
    primeCoprimeMean p r (primeMacroKirchhoffOp p c s r f) =
      primeMacroEigenval p s * primeCoprimeMean p r f := by
  unfold primeMacroKirchhoffOp primeMacroEigenval
  rw [primeChainResolventOp_preserves_mean_scaled hp hp2 hs hr hc hα]
  have hmean_d : primeCoprimeMean p r (primeDropOp p c s r f) =
      (primeKirchhoffEigenval p s - primeChainEigenval p s) * primeCoprimeMean p r f := by
    unfold primeDropOp primeChainStepOp primeCoprimeMean
    rw [Finset.sum_sub_distrib, sub_div]
    change primeCoprimeMean p r (primeKirchhoffOp p c s r f) -
        primeCoprimeMean p r (primeTruncKirchhoffOp p c s 1 r f) = _
    rw [primeKirchhoffOp_preserves_mean_scaled hp hp2 hs hc hr,
      primeTruncKirchhoffOp_preserves_mean_scaled hp hp2 hs hc hr,
      ← primeChainEigenval_eq_trunc_one hs]
    unfold primeCoprimeMean; ring
  rw [hmean_d]; ring

lemma primeMacroKirchhoffOp_one_pos_one_eq_mul_mean {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {s : ℝ} (hs : 0 < s) (f : ℕ → ℝ) (y : ℕ) :
    primeMacroKirchhoffOp p 1 s 1 f y =
      primeMacroKirchhoffOp p 1 s 1 (fun _ => 1) y * primeCoprimeMean p 1 f := by
  have hmean1 : primeCoprimeMean p 1 (fun _ => (1 : ℝ)) = 1 := by
    unfold primeCoprimeMean
    have hne : ((primeCoprimeClasses p 1).card : ℝ) ≠ 0 := by
      rw [primeCoprimeClasses_card hp le_rfl]; simp only [Nat.sub_self, pow_zero, mul_one]
      exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
    simp [Finset.sum_const, nsmul_eq_mul, hne]
  have hdrop : primeDropOp p 1 s 1 f =
      fun x => primeCoprimeMean p 1 f * primeDropOp p 1 s 1 (fun _ => 1) x := by
    funext x; unfold primeDropOp primeChainStepOp
    rw [primeKirchhoffOp_one_pos_one_formula hp hp2 hs f x,
      primeKirchhoffOp_one_pos_one_formula hp hp2 hs (fun _ => 1) x,
      primeTruncKirchhoffOp_one_pos_one_formula hp hp2 1 hs f x,
      primeTruncKirchhoffOp_one_pos_one_formula hp hp2 1 hs (fun _ => 1) x,
      hmean1]; ring
  unfold primeMacroKirchhoffOp
  rw [hdrop, primeChainResolventOp_smul]; ring

/-- **Universal `r`-Step Rank-`1` Nilpotency for `M_{p, r}^{(c)}(s)`.** -/
theorem primeMacroKirchhoffOp_iterate_r_eq_rank_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} (hs : 0 < s) (hc : c % (p : ℤ) ≠ 0) (hα : primeChainEigenval p s < 1) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((primeMacroKirchhoffOp p c s r)^[r] f) y =
        (primeMacroEigenval p s) ^ r * primeMacroWeight p c s r y * primeCoprimeMean p r f
  | 0, hr, _, _ => by omega
  | 1, _, f, y => by
      have hmul : primeMacroKirchhoffOp p c s 1 f y =
          primeMacroKirchhoffOp p c s 1 (fun _ => 1) y * primeCoprimeMean p 1 f := by
        obtain ⟨u, v, huv⟩ := (isCoprime_prime_pow_of_not_dvd hp (r := 1) hc).symm
        let w : ℕ := intModPrimePow p 1 (u * (y : ℤ))
        have hcw : mulModPrimePow p c 1 w = y % p := by
          unfold mulModPrimePow
          have hZ : intModPrimePow p 1 (c * (w : ℤ)) = intModPrimePow p 1 (y : ℤ) := by
            rw [intModPrimePow_eq_iff hp.pos, Int.mul_emod, intModPrimePow_coe hp.pos,
              Int.emod_emod, ← Int.mul_emod]
            have : c * (u * (y : ℤ)) = (y : ℤ) + (-v * (y : ℤ)) * (p : ℤ) ^ 1 := by
              linear_combination (y : ℤ) * huv
            rw [this, Int.add_mul_emod_self_right]
          rw [hZ]; unfold intModPrimePow; simp only [pow_one]
          rw [← Int.natCast_emod, Int.toNat_natCast]
        rw [← primeMacroKirchhoffOp_mod_eq p c s le_rfl f y,
          ← primeMacroKirchhoffOp_mod_eq p c s le_rfl (fun _ => 1) y,
          show y % p ^ 1 = y % p by simp, ← hcw,
          primeMacroKirchhoffOp_odd_c_conjugacy hp le_rfl hc f w,
          primeMacroKirchhoffOp_odd_c_conjugacy hp le_rfl hc (fun _ => 1) w,
          primeMacroKirchhoffOp_one_pos_one_eq_mul_mean hp hp2 hs _ w,
          primeMacroKirchhoffOp_one_pos_one_eq_mul_mean hp hp2 hs _ w]
        have hmean1 : primeCoprimeMean p 1 (fun _ => (1 : ℝ)) = 1 := by
          unfold primeCoprimeMean
          have hne : ((primeCoprimeClasses p 1).card : ℝ) ≠ 0 := by
            rw [primeCoprimeClasses_card hp le_rfl]; simp only [Nat.sub_self, pow_zero, mul_one]
            exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
          simp [Finset.sum_const, nsmul_eq_mul, hne]
        rw [hmean1, mul_one, primeCoprimeMean_conj hp le_rfl hc f]
      have hne : primeMacroEigenval p s ≠ 0 := (primeMacroEigenval_pos hp.pos hs hα).ne'
      unfold primeMacroWeight; simp only [Function.iterate_one, pow_one]
      rw [hmul]; field_simp [hne]
  | m + 2, _, f, y => by
      have hstep : ∀ g : ℕ → ℝ,
          ((primeMacroKirchhoffOp p c s (m + 2))^[m + 2] g) y =
            primeMacroKirchhoffOp p c s (m + 2)
              ((primeMacroKirchhoffOp p c s (m + 1))^[m + 1] (primeFibreAvg p (m + 2) g)) y :=
        fun g => by
          rw [Function.iterate_succ_apply',
            primeMacroKirchhoffOp_eq_of_primeFibreAvg hp hp2 (by omega : 2 ≤ m + 2),
            show primeFibreAvg p (m + 2) ((primeMacroKirchhoffOp p c s (m + 2))^[m + 1] g) =
              (primeMacroKirchhoffOp p c s (m + 1))^[m + 1] (primeFibreAvg p (m + 2) g) from
              funext (primeFibreAvg_iterate_macroOp hp hp2 hs (by omega : 2 ≤ m + 2) hc hα.ne (m + 1) g)]
      have hfavg1 : primeFibreAvg p (m + 2) (fun _ => (1 : ℝ)) = fun _ => 1 := by
        funext x; unfold primeFibreAvg; simp [Finset.sum_const, nsmul_eq_mul]
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
        field_simp [this]
      have hmean1 : primeCoprimeMean p (m + 1) (fun _ => (1 : ℝ)) = 1 := by
        unfold primeCoprimeMean
        have hne : ((primeCoprimeClasses p (m + 1)).card : ℝ) ≠ 0 := by
          rw [primeCoprimeClasses_card hp (by omega : 1 ≤ m + 1)]
          exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)).ne'
        simp [Finset.sum_const, nsmul_eq_mul, hne]
      have hf_eq : ((primeMacroKirchhoffOp p c s (m + 2))^[m + 2] f) y =
          (primeMacroEigenval p s) ^ (m + 1) * primeCoprimeMean p (m + 2) f *
            primeMacroKirchhoffOp p c s (m + 2) (primeMacroWeight p c s (m + 1)) y := by
        rw [hstep f]
        have heq : (primeMacroKirchhoffOp p c s (m + 1))^[m + 1] (primeFibreAvg p (m + 2) f) =
            fun z => ((primeMacroEigenval p s) ^ (m + 1) * primeCoprimeMean p (m + 2) f) *
              primeMacroWeight p c s (m + 1) z := by
          funext z
          rw [primeMacroKirchhoffOp_iterate_r_eq_rank_one hp hp2 hs hc hα (by omega : 1 ≤ m + 1),
            primeCoprimeMean_primeFibreAvg hp (by omega : 1 ≤ m + 1) f]; ring
        rw [heq, primeMacroKirchhoffOp_smul]
      have h1_eq : ((primeMacroKirchhoffOp p c s (m + 2))^[m + 2] (fun _ => 1)) y =
          (primeMacroEigenval p s) ^ (m + 1) *
            primeMacroKirchhoffOp p c s (m + 2) (primeMacroWeight p c s (m + 1)) y := by
        rw [hstep (fun _ => 1), hfavg1]
        have heq : (primeMacroKirchhoffOp p c s (m + 1))^[m + 1] (fun _ => 1) =
            fun z => (primeMacroEigenval p s) ^ (m + 1) * primeMacroWeight p c s (m + 1) z := by
          funext z
          rw [primeMacroKirchhoffOp_iterate_r_eq_rank_one hp hp2 hs hc hα (by omega : 1 ≤ m + 1),
            hmean1, mul_one]
        rw [heq, primeMacroKirchhoffOp_smul]
      have hne : (primeMacroEigenval p s) ^ (m + 2) ≠ 0 :=
        pow_ne_zero _ (primeMacroEigenval_pos hp.pos hs hα).ne'
      unfold primeMacroWeight; rw [hf_eq, h1_eq, inv_pow]; field_simp [hne]

theorem primeMacroWeight_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ}
    {r : ℕ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (y : ℕ) :
    primeMacroWeight p c s r (mulModPrimePow p c r y) = primeMacroWeight p 1 s r y := by
  unfold primeMacroWeight
  rw [primeMacroKirchhoffOp_iterate_odd_c_conjugacy hp hr hc r (fun _ => 1) y]

/-- **Exact `s = 1` Stationary-Weight Invariance (`M_{p, r}^{(c)}(1) h = h`).** -/
theorem primeMacroKirchhoffOp_fixes_kirchhoffWeight_of_eig_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (y : ℕ) :
    primeMacroKirchhoffOp p c 1 r (primeKirchhoffWeight p c 1 r) y =
      primeKirchhoffWeight p c 1 r y := by
  have hlam1 : primeKirchhoffEigenval p 1 = 1 := by unfold primeKirchhoffEigenval; norm_num
  have hfix : ∀ z : ℕ, primeKirchhoffOp p c 1 r (primeKirchhoffWeight p c 1 r) z =
      primeKirchhoffWeight p c 1 r z := fun z => by
    have hcomm : ((primeKirchhoffOp p c 1 r)^[r] (primeKirchhoffOp p c 1 r (fun _ => 1))) z =
        primeKirchhoffOp p c 1 r ((primeKirchhoffOp p c 1 r)^[r] (fun _ => 1)) z := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    have hrk := primeKirchhoffOp_iterate_r_eq_rank_one hp hp2 one_pos hc hr
      (primeKirchhoffOp p c 1 r (fun _ => 1)) z
    have hm1 : primeCoprimeMean p r (primeKirchhoffOp p c 1 r (fun _ => 1)) = 1 := by
      rw [primeKirchhoffOp_preserves_mean_scaled hp hp2 one_pos hc hr, hlam1, one_mul]
      have hne : ((primeCoprimeClasses p r).card : ℝ) ≠ 0 := by
        rw [primeCoprimeClasses_card hp hr]
        exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)).ne'
      simp [primeCoprimeMean, Finset.sum_const, nsmul_eq_mul, hne]
    rw [hm1, hlam1, one_pow, one_mul, mul_one] at hrk
    unfold primeKirchhoffWeight at hrk ⊢; simp only [hlam1, inv_one, one_pow, one_mul] at hrk ⊢
    rw [← hcomm, hrk]
  unfold primeMacroKirchhoffOp
  have hd : primeDropOp p c 1 r (primeKirchhoffWeight p c 1 r) =
      fun z => primeKirchhoffWeight p c 1 r z -
        primeChainStepOp p c 1 r (primeKirchhoffWeight p c 1 r) z := by
    funext z; unfold primeDropOp; rw [hfix z]
  rw [hd]
  exact primeChainResolventOp_left_inv hp hp2 one_pos hr hc
    (by rw [primeChainEigenval_at_one]; norm_num) (primeKirchhoffWeight p c 1 r) y

/-! ## 3. Universal First-to-Last Ascending Chain Endpoint Lock & `1`-Circuit Law -/

/-- **General First-to-Last Endpoint Lock for Maximal Ascending `a = 1` Chains.** -/
theorem ascendingChainEndpoint_identity (a : ℤ) (c : ℤ) (x : ℕ → ℤ) (L : ℕ)
    (hstep : ∀ k, k < L → a * x k + c = 2 * x (k + 1)) :
    (2 : ℤ) ^ L * ((a - 2) * x L + c) = a ^ L * ((a - 2) * x 0 + c) := by
  induction L with
  | zero => simp
  | succ m ih =>
      have hm := ih (fun k hk => hstep k (by omega))
      have hlast := hstep m (by omega)
      calc (2 : ℤ) ^ (m + 1) * ((a - 2) * x (m + 1) + c)
          = (2 : ℤ) ^ m * ((a - 2) * (2 * x (m + 1)) + 2 * c) := by rw [pow_succ]; ring
        _ = (2 : ℤ) ^ m * ((a - 2) * (a * x m + c) + 2 * c) := by rw [← hlast]
        _ = a * ((2 : ℤ) ^ m * ((a - 2) * x m + c)) := by ring
        _ = a * (a ^ m * ((a - 2) * x 0 + c)) := by rw [hm]
        _ = a ^ (m + 1) * ((a - 2) * x 0 + c) := by rw [pow_succ]; ring

/-- **Specialisation to `3x + c` (`2^L * (x_L + c) = 3^L * (x_0 + c)`).** -/
theorem ascendingChainEndpoint_three_identity (c : ℤ) (x : ℕ → ℤ) (L : ℕ)
    (hstep : ∀ k, k < L → 3 * x k + c = 2 * x (k + 1)) :
    (2 : ℤ) ^ L * (x L + c) = (3 : ℤ) ^ L * (x 0 + c) := by
  simpa using ascendingChainEndpoint_identity 3 c x L hstep

/-- **Universal `1`-Circuit Diophantine Lock (`q * (2^(L + a) - 3^(L + 1)) = c * (2^(a - 1) - 1)`).** -/
theorem oneCircuit_diophantine_lock (c q x_first x_last : ℤ) (L a : ℕ) (ha : 1 ≤ a)
    (hfirst : x_first + c = (2 : ℤ) ^ (L + 1) * q)
    (hend : (2 : ℤ) ^ L * (x_last + c) = (3 : ℤ) ^ L * (x_first + c))
    (hclose : 3 * x_last + c = (2 : ℤ) ^ a * x_first) :
    q * ((2 : ℤ) ^ (L + a) - (3 : ℤ) ^ (L + 1)) = c * ((2 : ℤ) ^ (a - 1) - 1) := by
  have h1 : (2 : ℤ) ^ L * (x_last + c) = (2 : ℤ) ^ (L + 1) * ((3 : ℤ) ^ L * q) := by
    rw [hend, hfirst]; ring
  have h2 : x_last + c = 2 * (3 : ℤ) ^ L * q := by
    have hpow : (2 : ℤ) ^ (L + 1) * ((3 : ℤ) ^ L * q) = (2 : ℤ) ^ L * (2 * (3 : ℤ) ^ L * q) := by
      rw [pow_succ]; ring
    rw [hpow] at h1
    exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ L ≠ 0) h1
  have h2a : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
    have : (2 : ℤ) ^ a = (2 : ℤ) ^ ((a - 1) + 1) := by congr 1; omega
    rw [this, pow_succ']
  have h2L : (2 : ℤ) ^ (L + a) = 2 * (2 : ℤ) ^ L * (2 : ℤ) ^ (a - 1) := by
    rw [pow_add, h2a]; ring
  have h3L : (3 : ℤ) ^ (L + 1) = 3 * (3 : ℤ) ^ L := by rw [pow_succ']
  have hx1 : x_first = 2 * (2 : ℤ) ^ L * q - c := by
    rw [pow_succ] at hfirst; linarith
  have hxL : x_last = 2 * (3 : ℤ) ^ L * q - c := by linarith
  have hsub : 3 * (2 * (3 : ℤ) ^ L * q - c) + c =
      (2 * (2 : ℤ) ^ (a - 1)) * (2 * (2 : ℤ) ^ L * q - c) := by
    rw [← hxL, ← hx1, ← h2a]; exact hclose
  rw [h2L, h3L]; linarith

/-- Explicit `1`-circuit witnesses for `3x + 1`, `3x - 1`, and `3x + 5`. -/
theorem oneCircuit_explicit_witnesses :
    (1 : ℤ) * ((2 : ℤ) ^ (0 + 2) - (3 : ℤ) ^ (0 + 1)) = (1 : ℤ) * ((2 : ℤ) ^ (2 - 1) - 1) ∧
    (1 : ℤ) * ((2 : ℤ) ^ (1 + 2) - (3 : ℤ) ^ (1 + 1)) = (-1 : ℤ) * ((2 : ℤ) ^ (2 - 1) - 1) ∧
    (5 : ℤ) * ((2 : ℤ) ^ (0 + 2) - (3 : ℤ) ^ (0 + 1)) = (5 : ℤ) * ((2 : ℤ) ^ (2 - 1) - 1) ∧
    (3 : ℤ) * ((2 : ℤ) ^ (0 + 3) - (3 : ℤ) ^ (0 + 1)) = (5 : ℤ) * ((2 : ℤ) ^ (3 - 1) - 1) ∧
    (3 : ℤ) * ((2 : ℤ) ^ (2 + 3) - (3 : ℤ) ^ (2 + 1)) = (5 : ℤ) * ((2 : ℤ) ^ (3 - 1) - 1) := by
  norm_num

/-! ## 4. Principal Declaration `#629` -/

/-- **Principal Theorem `#629`:** Universal odd-prime macro-chain resolvent polynomial,
Sherman-Morrison eigenvalue and amplification dichotomy, `r`-step rank-`1` nilpotency,
`s = 1` stationary-weight invariance, maximal ascending `a = 1` chain endpoint lock,
and `1`-circuit Diophantine law (`collatz_conjecture_closed = false`). -/
theorem macro_chain_resolvent_kirchhoff_sherman_morrison_and_endpoint_lock_core :
    (∀ (p : ℕ) (_hp : Nat.Prime p) (_hp2 : p ≠ 2) (c : ℤ) (_hc : c % (p : ℤ) ≠ 0)
        (s : ℝ) (_hs0 : 0 < s) (_hs1 : s ≤ 1) (r : ℕ) (_hr : 1 ≤ r),
      (∀ f y,
        primeChainResolventOp p c s r f y -
          primeChainStepOp p c s r (primeChainResolventOp p c s r f) y = f y ∧
        primeChainResolventOp p c s r (fun x => f x - primeChainStepOp p c s r f x) y = f y) ∧
      primeMacroEigenval p s =
        (p : ℝ) ^ (s - 1) / (((2 : ℝ) ^ s - (p : ℝ) ^ (s - 1)) * ((2 : ℝ) ^ s - 1)) ∧
      primeMacroEigenval p s - 1 =
        (primeKirchhoffEigenval p s - 1) / (1 - primeChainEigenval p s) ∧
      (∀ f y,
        ((primeMacroKirchhoffOp p c s r)^[r] f) y =
          (primeMacroEigenval p s) ^ r * primeMacroWeight p c s r y * primeCoprimeMean p r f) ∧
      (∀ y,
        primeMacroWeight p c s r (mulModPrimePow p c r y) = primeMacroWeight p 1 s r y) ∧
      (∀ y,
        primeMacroKirchhoffOp p c 1 r (primeKirchhoffWeight p c 1 r) y =
          primeKirchhoffWeight p c 1 r y)) ∧
    (∀ (a c : ℤ) (x : ℕ → ℤ) (L : ℕ),
      (∀ k, k < L → a * x k + c = 2 * x (k + 1)) →
      (2 : ℤ) ^ L * ((a - 2) * x L + c) = a ^ L * ((a - 2) * x 0 + c)) ∧
    (∀ (c q x_first x_last : ℤ) (L a : ℕ), 1 ≤ a →
      x_first + c = (2 : ℤ) ^ (L + 1) * q →
      (2 : ℤ) ^ L * (x_last + c) = (3 : ℤ) ^ L * (x_first + c) →
      3 * x_last + c = (2 : ℤ) ^ a * x_first →
      q * ((2 : ℤ) ^ (L + a) - (3 : ℤ) ^ (L + 1)) = c * ((2 : ℤ) ^ (a - 1) - 1)) ∧
    ((1 : ℤ) * ((2 : ℤ) ^ (0 + 2) - (3 : ℤ) ^ (0 + 1)) = (1 : ℤ) * ((2 : ℤ) ^ (2 - 1) - 1) ∧
     (1 : ℤ) * ((2 : ℤ) ^ (1 + 2) - (3 : ℤ) ^ (1 + 1)) = (-1 : ℤ) * ((2 : ℤ) ^ (2 - 1) - 1) ∧
     (5 : ℤ) * ((2 : ℤ) ^ (0 + 2) - (3 : ℤ) ^ (0 + 1)) = (5 : ℤ) * ((2 : ℤ) ^ (2 - 1) - 1) ∧
     (3 : ℤ) * ((2 : ℤ) ^ (0 + 3) - (3 : ℤ) ^ (0 + 1)) = (5 : ℤ) * ((2 : ℤ) ^ (3 - 1) - 1) ∧
     (3 : ℤ) * ((2 : ℤ) ^ (2 + 3) - (3 : ℤ) ^ (2 + 1)) = (5 : ℤ) * ((2 : ℤ) ^ (3 - 1) - 1)) := by
  refine ⟨?_, ascendingChainEndpoint_identity, oneCircuit_diophantine_lock, oneCircuit_explicit_witnesses⟩
  intro p hp hp2 c hc s hs0 hs1 r hr
  have hα : primeChainEigenval p s < 1 := primeChainEigenval_lt_one_of_le_one hp.one_lt.le hs0 hs1
  exact ⟨fun f y => ⟨primeChainResolventOp_right_inv hp hp2 hs0 hr hc hα.ne f y,
      primeChainResolventOp_left_inv hp hp2 hs0 hr hc hα.ne f y⟩,
    primeMacroEigenval_eq_sherman_morrison p hs0 hα.ne,
    primeMacroEigenval_sub_one_eq p hα.ne,
    fun f y => primeMacroKirchhoffOp_iterate_r_eq_rank_one hp hp2 hs0 hc hα hr f y,
    fun y => primeMacroWeight_odd_c_conjugacy hp hr hc y,
    fun y => primeMacroKirchhoffOp_fixes_kirchhoffWeight_of_eig_one hp hp2 hr hc y⟩

end CollatzAnalytic.MacroChainResolventKirchhoffCore

-- APAF Bioinformatics | MacroChainResolventKirchhoffCore.lean | Approved | 2026-12-24
