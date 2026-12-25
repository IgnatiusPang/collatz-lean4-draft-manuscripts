/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SyracuseStepAlgebraBase

/-!
# Syracuse Step Algebra, `0^A`-Free Resolvent, & Alternating-Centre `00`-Free Chains (`#630`)

Completes Generalisations `#1 + #2 + #4` unconditionally (`0` extra axioms, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides):

1. **General `0^A`-Free Subshift Macro Eigenvalue & Rank-`1` Nilpotency:**
   - Closed-form `μ_{p, A}(s) = p^(s - 1) 2^(-s A) / ((2^s - 1) - p^(s - 1)(1 - 2^(-s A)))`,
   - Amplification law `μ_{p, A}(s) - 1 = (λ_p(s) - 1) / (1 - λ_p^{(A)}(s))`,
   - Universal `r`-step rank-`1` nilpotency, `p ∤ c` conjugacy, and `s = 1` invariance of `h_{p, r}^{(c, 1)}`
     for **every** `A ≥ 1`.
2. **Arbitrary Constant-Valuation (`v ≥ 0`) Chain Endpoint Lock:**
   `2^(v L) ((a - 2^v) x_L + c) = a^L ((a - 2^v) x_0 + c)`, specialising at `a = 3, v = 2` to the
   sign-flipped centre `4^M (x_M - c) = 3^M (x_0 - c)`.
3. **`00`-Free Alternating-Centre Block-Pair Dual Identities & `(1^1, 2^M)` Cycle Separation:**
   Chaining `L` steps at `v = 1` (`-c`) with `M` steps at `v = 2` (`+c`) gives exact `±2c` impulses,
   excluding every positive `3x + 1` `(1^1, 2^M)` `1`-pair cycle while admitting `3x - 1` at `(1, 1, 5)`.
4. **Principal Declaration `#630`:**
   `syracuse_step_algebra_subshift_resolvent_and_alt_centre_chain_core`
   (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.SyracuseStepAlgebraAndAltCentreChainCore

open scoped BigOperators
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
open CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase
open CollatzAnalytic.GeneralPrimeTruncatedNilpotencyBase
open CollatzAnalytic.MacroChainResolventKirchhoffBase
open CollatzAnalytic.SyracuseStepAlgebraBase

/-! ## 1. `0^A`-Free Subshift Macro Eigenvalue, Rank-`1` Nilpotency, & `s = 1` Invariance -/

/-- Sherman-Morrison macro eigenvalue `μ_{p, A}(s) = (λ_p(s) - λ_p^{(A)}(s)) / (1 - λ_p^{(A)}(s))`. -/
noncomputable def primeSubshiftMacroEigenval (p A : ℕ) (s : ℝ) : ℝ :=
  (primeKirchhoffEigenval p s - primeTruncKirchhoffEigenval p A s) /
    (1 - primeTruncKirchhoffEigenval p A s)

/-- Normalised `0^A`-free macro stationary eigenweight. -/
noncomputable def primeSubshiftMacroWeight (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ) (y : ℕ) : ℝ :=
  (primeSubshiftMacroEigenval p A s)⁻¹ ^ r * ((primeSubshiftMacroOp p c s A r)^[r] (fun _ => 1) y)

/-- **Exact Closed-Form `0^A`-Free Macro Eigenvalue.** -/
theorem primeSubshiftMacroEigenval_eq_closed_form (p A : ℕ) {s : ℝ} (hs : 0 < s)
    (hlam : primeTruncKirchhoffEigenval p A s ≠ 1) :
    primeSubshiftMacroEigenval p A s =
      (p : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-(s * (A : ℝ))) /
        (((2 : ℝ) ^ s - 1) - (p : ℝ) ^ (s - 1) * (1 - (2 : ℝ) ^ (-(s * (A : ℝ))))) := by
  have h2m1 : (2 : ℝ) ^ s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)).ne'
  have h1l : 1 - primeTruncKirchhoffEigenval p A s ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hden : ((2 : ℝ) ^ s - 1) - (p : ℝ) ^ (s - 1) * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) ≠ 0 := by
    intro h0; apply h1l; unfold primeTruncKirchhoffEigenval; field_simp [h2m1]; linarith
  unfold primeSubshiftMacroEigenval primeKirchhoffEigenval primeTruncKirchhoffEigenval
  unfold primeTruncKirchhoffEigenval at h1l
  field_simp [h2m1, h1l, hden]; ring

/-- **Exact Amplification Identity `μ_{p, A}(s) - 1 = (λ_p(s) - 1) / (1 - λ_p^{(A)}(s))`.** -/
theorem primeSubshiftMacroEigenval_sub_one_eq (p A : ℕ) {s : ℝ}
    (hlam : primeTruncKirchhoffEigenval p A s ≠ 1) :
    primeSubshiftMacroEigenval p A s - 1 =
      (primeKirchhoffEigenval p s - 1) / (1 - primeTruncKirchhoffEigenval p A s) := by
  have h1l : 1 - primeTruncKirchhoffEigenval p A s ≠ 0 := sub_ne_zero.mpr hlam.symm
  unfold primeSubshiftMacroEigenval; field_simp [h1l]; ring

lemma primeSubshiftMacroEigenval_pos {p A : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 < s)
    (hlam : primeTruncKirchhoffEigenval p A s < 1) :
    0 < primeSubshiftMacroEigenval p A s := by
  have hnum : 0 < primeKirchhoffEigenval p s - primeTruncKirchhoffEigenval p A s :=
    sub_pos.mpr (primeTruncKirchhoffEigenval_lt_full hp A hs)
  unfold primeSubshiftMacroEigenval; exact div_pos hnum (by linarith)

lemma primeSubshiftMacroOp_mod_eq (p : ℕ) (c : ℤ) (s : ℝ) (A : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (f : ℕ → ℝ) (y : ℕ) :
    primeSubshiftMacroOp p c s A r f (y % p ^ r) = primeSubshiftMacroOp p c s A r f y := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hdrop_mod : ∀ x : ℕ, primeSubshiftDropOp p c s A (m + 1) f (x % p ^ (m + 1)) =
      primeSubshiftDropOp p c s A (m + 1) f x := fun x => by
    unfold primeSubshiftDropOp; rw [primeKirchhoffOp_mod_eq, primeTruncKirchhoffOp_mod_eq]
  have hiter_mod : ∀ k : ℕ, 1 ≤ k →
      ((primeTruncKirchhoffOp p c s A (m + 1))^[k] (primeSubshiftDropOp p c s A (m + 1) f))
        (y % p ^ (m + 1)) =
      ((primeTruncKirchhoffOp p c s A (m + 1))^[k] (primeSubshiftDropOp p c s A (m + 1) f)) y :=
    fun k hk => by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply', primeTruncKirchhoffOp_mod_eq]
  unfold primeSubshiftMacroOp primeSubshiftResolventOp
  rw [Finset.sum_range_succ', Finset.sum_range_succ', hiter_mod (m + 1) (by omega)]
  have htail : ∑ k ∈ Finset.range m,
      ((primeTruncKirchhoffOp p c s A (m + 1))^[k + 1] (primeSubshiftDropOp p c s A (m + 1) f))
        (y % p ^ (m + 1)) =
      ∑ k ∈ Finset.range m,
        ((primeTruncKirchhoffOp p c s A (m + 1))^[k + 1] (primeSubshiftDropOp p c s A (m + 1) f)) y :=
    Finset.sum_congr rfl fun k _ => hiter_mod (k + 1) (by omega)
  rw [htail]; simp only [Function.iterate_zero_apply]; rw [hdrop_mod y]

lemma primeSubshiftMacroOp_smul (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ) (β : ℝ)
    (f : ℕ → ℝ) (y : ℕ) :
    primeSubshiftMacroOp p c s A r (fun x => β * f x) y =
      β * primeSubshiftMacroOp p c s A r f y := by
  have hd : primeSubshiftDropOp p c s A r (fun x => β * f x) =
      fun x => β * primeSubshiftDropOp p c s A r f x := by
    funext x; unfold primeSubshiftDropOp
    rw [primeKirchhoffOp_smul, primeTruncKirchhoffOp_smul]; ring
  unfold primeSubshiftMacroOp primeSubshiftResolventOp
  rw [hd]; simp_rw [primeTruncKirchhoffOp_iterate_smul, ← Finset.mul_sum]; ring

lemma primeSubshiftMacroOp_congr_mod {p : ℕ} (hp : 0 < p) {c : ℤ} {s : ℝ} {A r : ℕ}
    {f g : ℕ → ℝ} (hfg : ∀ x < p ^ r, x % p ≠ 0 → f x = g x) (y : ℕ) :
    primeSubshiftMacroOp p c s A r f y = primeSubshiftMacroOp p c s A r g y := by
  have hd : primeSubshiftDropOp p c s A r f = primeSubshiftDropOp p c s A r g := by
    funext x; unfold primeSubshiftDropOp
    rw [primeKirchhoffOp_congr_mod hp hfg x, primeTruncKirchhoffOp_congr_mod hp hfg x]
  unfold primeSubshiftMacroOp; rw [hd]

theorem primeSubshiftMacroOp_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {A r : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (f : ℕ → ℝ) (y : ℕ) :
    primeSubshiftMacroOp p c s A r f (mulModPrimePow p c r y) =
      primeSubshiftMacroOp p 1 s A r (fun x => f (mulModPrimePow p c r x)) y := by
  have hd : ∀ x : ℕ, primeSubshiftDropOp p c s A r f (mulModPrimePow p c r x) =
      primeSubshiftDropOp p 1 s A r (fun z => f (mulModPrimePow p c r z)) x := fun x => by
    unfold primeSubshiftDropOp
    rw [primeKirchhoffOp_odd_c_conjugacy hp hr hc f x,
      primeTruncKirchhoffOp_odd_c_conjugacy hp hr hc f x]
  unfold primeSubshiftMacroOp primeSubshiftResolventOp
  simp_rw [primeTruncKirchhoffOp_iterate_odd_c_conjugacy hp hr hc _ _ y]
  rw [show (fun x => primeSubshiftDropOp p c s A r f (mulModPrimePow p c r x)) =
      primeSubshiftDropOp p 1 s A r (fun z => f (mulModPrimePow p c r z)) from funext hd]

lemma primeSubshiftMacroOp_iterate_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ}
    {A r : ℕ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((primeSubshiftMacroOp p c s A r)^[n] f) (mulModPrimePow p c r y) =
        ((primeSubshiftMacroOp p 1 s A r)^[n] (fun x => f (mulModPrimePow p c r x))) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        primeSubshiftMacroOp_odd_c_conjugacy hp hr hc]
      exact primeSubshiftMacroOp_congr_mod hp.pos
        (fun x _ _ => primeSubshiftMacroOp_iterate_odd_c_conjugacy hp hr hc n f x) y

private lemma primeFibreAvg_primeTruncOp_iterate {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hr : 2 ≤ r) :
    ∀ k : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      primeFibreAvg p r ((primeTruncKirchhoffOp p c s A r)^[k] f) y =
        ((primeTruncKirchhoffOp p c s A (r - 1))^[k] (primeFibreAvg p r f)) y
  | 0, _, _ => rfl
  | k + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        primeFibreAvg_primeTruncKirchhoffOp_eq (c := c) (s := s) (A := A) hp hp2 hr,
        show primeFibreAvg p r ((primeTruncKirchhoffOp p c s A r)^[k] f) =
          (primeTruncKirchhoffOp p c s A (r - 1))^[k] (primeFibreAvg p r f) from
          funext (primeFibreAvg_primeTruncOp_iterate hp hp2 hr k f)]

private lemma primeFibreAvg_primeSubshiftMacroOp {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hr : 2 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (hlam : primeTruncKirchhoffEigenval p A s ≠ 1) (f : ℕ → ℝ) (y : ℕ) :
    primeFibreAvg p r (primeSubshiftMacroOp p c s A r f) y =
      primeSubshiftMacroOp p c s A (r - 1) (primeFibreAvg p r f) y := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have hne : 1 - primeTruncKirchhoffEigenval p A s ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hfa_add : ∀ g h : ℕ → ℝ, primeFibreAvg p (m + 2) (fun x => g x + h x) y =
      primeFibreAvg p (m + 2) g y + primeFibreAvg p (m + 2) h y := fun g h => by
    unfold primeFibreAvg; rw [← mul_add, ← Finset.sum_add_distrib]
  have hfa_sum : ∀ S : Finset ℕ, ∀ F : ℕ → ℕ → ℝ,
      primeFibreAvg p (m + 2) (fun x => ∑ k ∈ S, F k x) y =
        ∑ k ∈ S, primeFibreAvg p (m + 2) (F k) y := fun S F => by
    unfold primeFibreAvg; rw [Finset.sum_comm, Finset.mul_sum]
  have hfa_drop : primeFibreAvg p (m + 2) (primeSubshiftDropOp p c s A (m + 2) f) =
      primeSubshiftDropOp p c s A (m + 1) (primeFibreAvg p (m + 2) f) := by
    funext x; unfold primeFibreAvg primeSubshiftDropOp
    rw [Finset.sum_sub_distrib]
    have hk := primeFibreAvg_primeKirchhoffOp_eq (c := c) (s := s) hp hp2 hs hr f x
    have ha := primeFibreAvg_primeTruncKirchhoffOp_eq (c := c) (s := s) (A := A) hp hp2 hr f x
    unfold primeFibreAvg at hk ha
    simp only [show m + 2 - 1 = m + 1 by omega] at hk ha ⊢
    linarith [hk, ha]
  unfold primeSubshiftMacroOp primeSubshiftResolventOp
  rw [hfa_add, hfa_sum, primeFibreAvg_smul]
  simp_rw [primeFibreAvg_primeTruncOp_iterate hp hp2 hr _ _ y]
  simp only [show m + 2 - 1 = m + 1 by omega]
  rw [hfa_drop, Finset.sum_range_succ]
  have hsucc := primeTruncKirchhoffOp_iterate_succ_eq_smul hp hp2 hA hs (by omega : 1 ≤ m + 1) hc
    (primeSubshiftDropOp p c s A (m + 1) (primeFibreAvg p (m + 2) f)) y
  rw [hsucc]; field_simp [hne]; ring

private lemma primeFibreAvg_iterate_subshiftMacroOp {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hr : 2 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (hlam : primeTruncKirchhoffEigenval p A s ≠ 1) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      primeFibreAvg p r ((primeSubshiftMacroOp p c s A r)^[n] f) y =
        ((primeSubshiftMacroOp p c s A (r - 1))^[n] (primeFibreAvg p r f)) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        primeFibreAvg_primeSubshiftMacroOp hp hp2 hA hs hr hc hlam,
        show primeFibreAvg p r ((primeSubshiftMacroOp p c s A r)^[n] f) =
          (primeSubshiftMacroOp p c s A (r - 1))^[n] (primeFibreAvg p r f) from
          funext (primeFibreAvg_iterate_subshiftMacroOp hp hp2 hA hs hr hc hlam n f)]

private lemma primeSubshiftMacroOp_one_pos_one_eq_mul_mean {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {s : ℝ} {A : ℕ} (hs : 0 < s) (f : ℕ → ℝ) (y : ℕ) :
    primeSubshiftMacroOp p 1 s A 1 f y =
      primeSubshiftMacroOp p 1 s A 1 (fun _ => 1) y * primeCoprimeMean p 1 f := by
  have hmean1 : primeCoprimeMean p 1 (fun _ => (1 : ℝ)) = 1 := by
    unfold primeCoprimeMean
    have hne : ((primeCoprimeClasses p 1).card : ℝ) ≠ 0 := by
      rw [primeCoprimeClasses_card hp le_rfl]; simp only [Nat.sub_self, pow_zero, mul_one]
      exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
    simp [Finset.sum_const, nsmul_eq_mul, hne]
  have hd : primeSubshiftDropOp p 1 s A 1 f =
      fun x => primeCoprimeMean p 1 f * primeSubshiftDropOp p 1 s A 1 (fun _ => 1) x := by
    funext x; unfold primeSubshiftDropOp
    rw [primeKirchhoffOp_one_pos_one_formula hp hp2 hs f x,
      primeKirchhoffOp_one_pos_one_formula hp hp2 hs (fun _ => 1) x,
      primeTruncKirchhoffOp_one_pos_one_formula hp hp2 A hs f x,
      primeTruncKirchhoffOp_one_pos_one_formula hp hp2 A hs (fun _ => 1) x, hmean1]; ring
  unfold primeSubshiftMacroOp primeSubshiftResolventOp
  rw [hd]; simp_rw [primeTruncKirchhoffOp_iterate_smul, ← Finset.mul_sum]; ring

/-- **Universal `r`-Step Rank-`1` Nilpotency for `M_{p, r}^{(c, A)}(s)` (`∀ A ≥ 1`).** -/
theorem primeSubshiftMacroOp_iterate_r_eq_rank_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hc : c % (p : ℤ) ≠ 0)
    (hlam : primeTruncKirchhoffEigenval p A s < 1) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((primeSubshiftMacroOp p c s A r)^[r] f) y =
        (primeSubshiftMacroEigenval p A s) ^ r *
          primeSubshiftMacroWeight p c s A r y * primeCoprimeMean p r f
  | 0, hr, _, _ => by omega
  | 1, _, f, y => by
      have hmean1 : primeCoprimeMean p 1 (fun _ => (1 : ℝ)) = 1 := by
        unfold primeCoprimeMean
        have hne : ((primeCoprimeClasses p 1).card : ℝ) ≠ 0 := by
          rw [primeCoprimeClasses_card hp le_rfl]; simp only [Nat.sub_self, pow_zero, mul_one]
          exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
        simp [Finset.sum_const, nsmul_eq_mul, hne]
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
      have hmul : primeSubshiftMacroOp p c s A 1 f y =
          primeSubshiftMacroOp p c s A 1 (fun _ => 1) y * primeCoprimeMean p 1 f := by
        rw [← primeSubshiftMacroOp_mod_eq p c s A le_rfl f y,
          ← primeSubshiftMacroOp_mod_eq p c s A le_rfl (fun _ => 1) y,
          show y % p ^ 1 = y % p by simp, ← hcw,
          primeSubshiftMacroOp_odd_c_conjugacy hp le_rfl hc f w,
          primeSubshiftMacroOp_odd_c_conjugacy hp le_rfl hc (fun _ => 1) w,
          primeSubshiftMacroOp_one_pos_one_eq_mul_mean hp hp2 hs _ w,
          primeSubshiftMacroOp_one_pos_one_eq_mul_mean hp hp2 hs _ w,
          hmean1, mul_one, primeCoprimeMean_conj hp le_rfl hc f]
      have hne : primeSubshiftMacroEigenval p A s ≠ 0 :=
        (primeSubshiftMacroEigenval_pos hp.pos hs hlam).ne'
      unfold primeSubshiftMacroWeight; simp only [Function.iterate_one, pow_one]
      rw [hmul]; field_simp [hne]
  | m + 2, _, f, y => by
      have hstep : ∀ g : ℕ → ℝ,
          ((primeSubshiftMacroOp p c s A (m + 2))^[m + 2] g) y =
            primeSubshiftMacroOp p c s A (m + 2)
              ((primeSubshiftMacroOp p c s A (m + 1))^[m + 1] (primeFibreAvg p (m + 2) g)) y :=
        fun g => by
          have heq : ∀ h : ℕ → ℝ,
              primeSubshiftMacroOp p c s A (m + 2) h y =
                primeSubshiftMacroOp p c s A (m + 2) (primeFibreAvg p (m + 2) h) y := fun h => by
            unfold primeSubshiftMacroOp; congr 1; funext x
            unfold primeSubshiftDropOp
            rw [primeKirchhoffOp_eq_of_primeFibreAvg hp hp2 (by omega : 2 ≤ m + 2),
              primeTruncKirchhoffOp_eq_of_primeFibreAvg hp hp2 (by omega : 2 ≤ m + 2)]
          rw [Function.iterate_succ_apply', heq,
            show primeFibreAvg p (m + 2) ((primeSubshiftMacroOp p c s A (m + 2))^[m + 1] g) =
              (primeSubshiftMacroOp p c s A (m + 1))^[m + 1] (primeFibreAvg p (m + 2) g) from
              funext (primeFibreAvg_iterate_subshiftMacroOp hp hp2 hA hs (by omega : 2 ≤ m + 2) hc hlam.ne (m + 1) g)]
      have hfavg1 : primeFibreAvg p (m + 2) (fun _ => (1 : ℝ)) = fun _ => 1 := by
        funext x; unfold primeFibreAvg; simp [Finset.sum_const, nsmul_eq_mul]
        field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.pos.ne']
      have hmean1 : primeCoprimeMean p (m + 1) (fun _ => (1 : ℝ)) = 1 := by
        unfold primeCoprimeMean
        have hne : ((primeCoprimeClasses p (m + 1)).card : ℝ) ≠ 0 := by
          rw [primeCoprimeClasses_card hp (by omega : 1 ≤ m + 1)]
          exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)).ne'
        simp [Finset.sum_const, nsmul_eq_mul, hne]
      have hf_eq : ((primeSubshiftMacroOp p c s A (m + 2))^[m + 2] f) y =
          (primeSubshiftMacroEigenval p A s) ^ (m + 1) * primeCoprimeMean p (m + 2) f *
            primeSubshiftMacroOp p c s A (m + 2) (primeSubshiftMacroWeight p c s A (m + 1)) y := by
        rw [hstep f]
        have hi : (primeSubshiftMacroOp p c s A (m + 1))^[m + 1] (primeFibreAvg p (m + 2) f) =
            fun z => ((primeSubshiftMacroEigenval p A s) ^ (m + 1) * primeCoprimeMean p (m + 2) f) *
              primeSubshiftMacroWeight p c s A (m + 1) z := by
          funext z
          rw [primeSubshiftMacroOp_iterate_r_eq_rank_one hp hp2 hA hs hc hlam (by omega : 1 ≤ m + 1),
            primeCoprimeMean_primeFibreAvg hp (by omega : 1 ≤ m + 1) f]; ring
        rw [hi, primeSubshiftMacroOp_smul]
      have h1_eq : ((primeSubshiftMacroOp p c s A (m + 2))^[m + 2] (fun _ => 1)) y =
          (primeSubshiftMacroEigenval p A s) ^ (m + 1) *
            primeSubshiftMacroOp p c s A (m + 2) (primeSubshiftMacroWeight p c s A (m + 1)) y := by
        rw [hstep (fun _ => 1), hfavg1]
        have hi : (primeSubshiftMacroOp p c s A (m + 1))^[m + 1] (fun _ => 1) =
            fun z => (primeSubshiftMacroEigenval p A s) ^ (m + 1) *
              primeSubshiftMacroWeight p c s A (m + 1) z := by
          funext z
          rw [primeSubshiftMacroOp_iterate_r_eq_rank_one hp hp2 hA hs hc hlam (by omega : 1 ≤ m + 1),
            hmean1, mul_one]
        rw [hi, primeSubshiftMacroOp_smul]
      have hne : (primeSubshiftMacroEigenval p A s) ^ (m + 2) ≠ 0 :=
        pow_ne_zero _ (primeSubshiftMacroEigenval_pos hp.pos hs hlam).ne'
      unfold primeSubshiftMacroWeight; rw [hf_eq, h1_eq, inv_pow]; field_simp [hne]

/-- **Exact `s = 1` Stationary-Weight Invariance (`M_{p, r}^{(c, A)}(1) h = h`, `∀ A ≥ 1`).** -/
theorem primeSubshiftMacroOp_fixes_kirchhoffWeight_at_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {A r : ℕ} (hA : 1 ≤ A) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (y : ℕ) :
    primeSubshiftMacroOp p c 1 A r (primeKirchhoffWeight p c 1 r) y =
      primeKirchhoffWeight p c 1 r y := by
  have hlam1 : primeKirchhoffEigenval p 1 = 1 := by unfold primeKirchhoffEigenval; norm_num
  have hlamA : primeTruncKirchhoffEigenval p A 1 < 1 := by
    rw [primeTruncKirchhoffEigenval_at_one]
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(A : ℝ))]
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
  unfold primeSubshiftMacroOp
  have hd : primeSubshiftDropOp p c 1 A r (primeKirchhoffWeight p c 1 r) =
      fun z => primeKirchhoffWeight p c 1 r z -
        primeTruncKirchhoffOp p c 1 A r (primeKirchhoffWeight p c 1 r) z := by
    funext z; unfold primeSubshiftDropOp; rw [hfix z]
  rw [hd]
  exact primeSubshiftResolventOp_left_inv hp hp2 hA one_pos hr hc hlamA.ne
    (primeKirchhoffWeight p c 1 r) y

/-! ## 2. Constant-Valuation Chains & `00`-Free Alternating-Centre `±c` Block-Pair Identities -/

/-- **General Constant-Valuation `v ≥ 0` Endpoint Lock.** -/
theorem constantValChainEndpoint_identity (a c : ℤ) (v L : ℕ) (x : ℕ → ℤ)
    (hstep : ∀ k < L, a * x k + c = (2 : ℤ) ^ v * x (k + 1)) :
    (2 : ℤ) ^ (v * L) * ((a - (2 : ℤ) ^ v) * x L + c) =
      a ^ L * ((a - (2 : ℤ) ^ v) * x 0 + c) := by
  induction L with
  | zero => simp
  | succ m ih =>
      have hm := ih (fun k hk => hstep k (by omega))
      have hlast := hstep m (by omega)
      calc (2 : ℤ) ^ (v * (m + 1)) * ((a - (2 : ℤ) ^ v) * x (m + 1) + c)
          = (2 : ℤ) ^ (v * m) * ((a - (2 : ℤ) ^ v) * ((2 : ℤ) ^ v * x (m + 1)) + (2 : ℤ) ^ v * c) := by
            rw [show v * (m + 1) = v * m + v by ring, pow_add]; ring
        _ = (2 : ℤ) ^ (v * m) * ((a - (2 : ℤ) ^ v) * (a * x m + c) + (2 : ℤ) ^ v * c) := by
            rw [← hlast]
        _ = a * ((2 : ℤ) ^ (v * m) * ((a - (2 : ℤ) ^ v) * x m + c)) := by ring
        _ = a * (a ^ m * ((a - (2 : ℤ) ^ v) * x 0 + c)) := by rw [hm]
        _ = a ^ (m + 1) * ((a - (2 : ℤ) ^ v) * x 0 + c) := by rw [pow_succ]; ring

/-- **Descending `v = 2` Sign-Flipped Centre (`4^M (x_M - c) = 3^M (x_0 - c)`).** -/
theorem descendingValTwoEndpoint_three_identity (c : ℤ) (M : ℕ) (x : ℕ → ℤ)
    (hstep : ∀ k < M, 3 * x k + c = 4 * x (k + 1)) :
    (4 : ℤ) ^ M * (x M - c) = (3 : ℤ) ^ M * (x 0 - c) := by
  have h := constantValChainEndpoint_identity 3 c 2 M x (fun k hk => by norm_num; exact hstep k hk)
  have h4 : (2 : ℤ) ^ (2 * M) = (4 : ℤ) ^ M := by rw [pow_mul]; norm_num
  rw [h4] at h; norm_num at h; linarith

/-- **Exact `00`-Free Alternating-Centre Block-Pair Dual Identities (`±2c` Shift Impulses).** -/
theorem zeroZeroFreeBlockPair_dual_centre_identities (c x0 xMid x1 : ℤ) (L M : ℕ)
    (h1 : (2 : ℤ) ^ L * (xMid + c) = (3 : ℤ) ^ L * (x0 + c))
    (h2 : (4 : ℤ) ^ M * (x1 - c) = (3 : ℤ) ^ M * (xMid - c)) :
    (2 : ℤ) ^ (L + 2 * M) * (x1 + c) =
      (3 : ℤ) ^ (L + M) * (x0 + c) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) ∧
    (2 : ℤ) ^ (L + 2 * M) * (x1 - c) =
      (3 : ℤ) ^ (L + M) * (x0 - c) + 2 * c * (3 : ℤ) ^ M * ((3 : ℤ) ^ L - (2 : ℤ) ^ L) := by
  have h4 : (2 : ℤ) ^ (2 * M) = (4 : ℤ) ^ M := by rw [pow_mul]; norm_num
  have hp : (2 : ℤ) ^ (L + 2 * M) = (2 : ℤ) ^ L * (4 : ℤ) ^ M := by rw [pow_add, h4]
  have h3 : (3 : ℤ) ^ (L + M) = (3 : ℤ) ^ L * (3 : ℤ) ^ M := by rw [pow_add]
  have hmid : (2 : ℤ) ^ L * (xMid - c) = (3 : ℤ) ^ L * (x0 - c) + 2 * c * ((3 : ℤ) ^ L - (2 : ℤ) ^ L) := by
    linarith [h1]
  have h2s : (4 : ℤ) ^ M * (x1 + c) = (3 : ℤ) ^ M * (xMid + c) + 2 * c * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) := by
    linarith [h2]
  constructor
  · calc (2 : ℤ) ^ (L + 2 * M) * (x1 + c)
        = (2 : ℤ) ^ L * ((4 : ℤ) ^ M * (x1 + c)) := by rw [hp]; ring
      _ = (2 : ℤ) ^ L * ((3 : ℤ) ^ M * (xMid + c) + 2 * c * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) := by
          rw [h2s]
      _ = (3 : ℤ) ^ M * ((2 : ℤ) ^ L * (xMid + c)) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) := by
          ring
      _ = (3 : ℤ) ^ (L + M) * (x0 + c) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) := by
          rw [h1, h3]; ring
  · calc (2 : ℤ) ^ (L + 2 * M) * (x1 - c)
        = (2 : ℤ) ^ L * ((4 : ℤ) ^ M * (x1 - c)) := by rw [hp]; ring
      _ = (2 : ℤ) ^ L * ((3 : ℤ) ^ M * (xMid - c)) := by rw [h2]
      _ = (3 : ℤ) ^ M * ((2 : ℤ) ^ L * (xMid - c)) := by ring
      _ = (3 : ℤ) ^ M * ((3 : ℤ) ^ L * (x0 - c) + 2 * c * ((3 : ℤ) ^ L - (2 : ℤ) ^ L)) := by
          rw [hmid]
      _ = (3 : ℤ) ^ (L + M) * (x0 - c) + 2 * c * (3 : ℤ) ^ M * ((3 : ℤ) ^ L - (2 : ℤ) ^ L) := by
          rw [h3]; ring

/-- **Elementary `(1^1, 2^M)` `1`-Pair Cycle Separation (`3x + 1` Excluded vs. `3x - 1@5`).** -/
theorem one_step_ascending_v2_run_no_pos_3x1_cycle_vs_3xm1_five :
    (∀ (M : ℕ) (x0 : ℤ), 1 ≤ M → 1 ≤ x0 →
      (2 : ℤ) ^ (1 + 2 * M) * (x0 + 1) ≠
        (3 : ℤ) ^ (1 + M) * (x0 + 1) + 2 * (1 : ℤ) * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) ∧
    ((2 : ℤ) ^ (1 + 2 * 1) * (5 + (-1 : ℤ)) =
      (3 : ℤ) ^ (1 + 1) * (5 + (-1 : ℤ)) +
        2 * (-1 : ℤ) * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ 1 - (3 : ℤ) ^ 1)) := by
  constructor
  · intro M x0 hM hx0 heq
    have h4 : (2 : ℤ) ^ (2 * M) = (4 : ℤ) ^ M := by rw [pow_mul]; norm_num
    have h2 : (2 : ℤ) ^ (1 + 2 * M) = 2 * (4 : ℤ) ^ M := by rw [pow_add, pow_one, h4]
    have h3 : (3 : ℤ) ^ (1 + M) = 3 * (3 : ℤ) ^ M := by rw [pow_add, pow_one]
    rw [h2, h3] at heq
    have hfact : (x0 - 1) * (2 * (4 : ℤ) ^ M - 3 * (3 : ℤ) ^ M) = 2 * (3 : ℤ) ^ M := by linarith
    have hcases : M = 1 ∨ M = 2 ∨ M = 3 ∨ 4 ≤ M := by omega
    rcases hcases with rfl | rfl | rfl | hM4
    · norm_num at hfact; omega
    · norm_num at hfact; omega
    · norm_num at hfact; omega
    · have hgt : 5 * (3 : ℤ) ^ M < 2 * (4 : ℤ) ^ M := by
        clear hfact heq h4 h2 h3 hM hx0
        induction M, hM4 using Nat.le_induction with
        | base => norm_num
        | succ k _ ih =>
            calc 5 * (3 : ℤ) ^ (k + 1)
                = 3 * (5 * (3 : ℤ) ^ k) := by rw [pow_succ]; ring
              _ < 3 * (2 * (4 : ℤ) ^ k) := by linarith
              _ < 4 * (2 * (4 : ℤ) ^ k) := by
                  have h4p : (0 : ℤ) < (4 : ℤ) ^ k := by positivity
                  linarith
              _ = 2 * (4 : ℤ) ^ (k + 1) := by rw [pow_succ]; ring
      have h3p : (0 : ℤ) < (3 : ℤ) ^ M := by positivity
      by_cases hx1 : x0 = 1
      · subst hx1; linarith
      · have hx2 : 1 ≤ x0 - 1 := by omega
        nlinarith
  · norm_num

/-! ## 3. Principal Declaration `#630` -/

/-- **Principal Theorem `#630`:** Universal odd-prime non-commutative Syracuse step algebra
(inhomogeneous `r`-fold rank-`≤ 1` collapse, right-scalar absorption, `(r + 1)`-nilpotent
zero-mean ideal), arbitrary-threshold `0^A`-free subshift resolvent & Sherman-Morrison macro
operator, universal pointwise sub-eigenvector Bellman amplification, constant-valuation `v`
chain endpoint lock, and `00`-free alternating-centre block-pair identities (`collatz_conjecture_closed = false`). -/
theorem syracuse_step_algebra_subshift_resolvent_and_alt_centre_chain_core :
    (∀ (p : ℕ) (_hp : Nat.Prime p) (_hp2 : p ≠ 2) (c : ℤ) (_hc : c % (p : ℤ) ≠ 0)
        (r : ℕ) (_hr : 1 ≤ r) (As : ℕ → ℕ) (W : ℕ → ℕ → ℝ) (A₀ : ℕ) (w₀ f : ℕ → ℝ) (y : ℕ),
      primeWeightedChainComp p c r As W r f y =
        primeWeightedChainComp p c r As W r (fun _ => 1) y * primeCoprimeMean p r f ∧
      primeWeightedChainComp p c r As W r (primeWeightedStepOp p c A₀ r w₀ f) y =
        primeWeightMean p A₀ w₀ * primeWeightedChainComp p c r As W r f y ∧
      (primeWeightMean p A₀ w₀ = 0 → ((primeWeightedStepOp p c A₀ r w₀)^[r + 1] f) y = 0)) ∧
    (∀ (p : ℕ) (_hp : Nat.Prime p) (_hp2 : p ≠ 2) (c : ℤ) (_hc : c % (p : ℤ) ≠ 0)
        (A : ℕ) (_hA : 1 ≤ A) (r : ℕ) (_hr : 1 ≤ r) (s : ℝ) (_hs : 0 < s)
        (_hlam : primeTruncKirchhoffEigenval p A s < 1),
      (∀ f y,
        primeSubshiftResolventOp p c s A r f y -
          primeTruncKirchhoffOp p c s A r (primeSubshiftResolventOp p c s A r f) y = f y ∧
        primeSubshiftResolventOp p c s A r
          (fun x => f x - primeTruncKirchhoffOp p c s A r f x) y = f y) ∧
      primeSubshiftMacroEigenval p A s - 1 =
        (primeKirchhoffEigenval p s - 1) / (1 - primeTruncKirchhoffEigenval p A s) ∧
      (∀ f y,
        ((primeSubshiftMacroOp p c s A r)^[r] f) y =
          (primeSubshiftMacroEigenval p A s) ^ r *
            primeSubshiftMacroWeight p c s A r y * primeCoprimeMean p r f) ∧
      (∀ y,
        primeSubshiftMacroOp p c 1 A r (primeKirchhoffWeight p c 1 r) y =
          primeKirchhoffWeight p c 1 r y) ∧
      (∀ (ρ : ℝ) (v d : ℕ → ℝ), (∀ x, 0 ≤ v x) → ρ ≤ 1 →
        (∀ x, primeTruncKirchhoffOp p c s A r v x + d x ≤ ρ * v x) →
        ∀ y, primeSubshiftResolventOp p c s A r d y ≤ ρ * v y)) ∧
    (∀ (a c : ℤ) (v L : ℕ) (x : ℕ → ℤ),
      (∀ k < L, a * x k + c = (2 : ℤ) ^ v * x (k + 1)) →
      (2 : ℤ) ^ (v * L) * ((a - (2 : ℤ) ^ v) * x L + c) =
        a ^ L * ((a - (2 : ℤ) ^ v) * x 0 + c)) ∧
    (∀ (c x0 xMid x1 : ℤ) (L M : ℕ),
      (2 : ℤ) ^ L * (xMid + c) = (3 : ℤ) ^ L * (x0 + c) →
      (4 : ℤ) ^ M * (x1 - c) = (3 : ℤ) ^ M * (xMid - c) →
      (2 : ℤ) ^ (L + 2 * M) * (x1 + c) =
        (3 : ℤ) ^ (L + M) * (x0 + c) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) ∧
      (2 : ℤ) ^ (L + 2 * M) * (x1 - c) =
        (3 : ℤ) ^ (L + M) * (x0 - c) + 2 * c * (3 : ℤ) ^ M * ((3 : ℤ) ^ L - (2 : ℤ) ^ L)) ∧
    (∀ (M : ℕ) (x0 : ℤ), 1 ≤ M → 1 ≤ x0 →
      (2 : ℤ) ^ (1 + 2 * M) * (x0 + 1) ≠
        (3 : ℤ) ^ (1 + M) * (x0 + 1) + 2 * (1 : ℤ) * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) := by
  refine ⟨?_, ?_, constantValChainEndpoint_identity, zeroZeroFreeBlockPair_dual_centre_identities,
    one_step_ascending_v2_run_no_pos_3x1_cycle_vs_3xm1_five.1⟩
  · intro p hp hp2 c hc r hr As W A₀ w₀ f y
    exact ⟨primeWeightedChainComp_r_eq_rank_le_one hp hp2 hc As W hr f y,
      primeWeightedChainComp_r_comp_right hp hp2 hr hc As W A₀ w₀ f y,
      fun hz => primeWeightedStepOp_zero_mean_nilpotent hp hp2 hr hc hz f y⟩
  · intro p hp hp2 c hc A hA r hr s hs hlam
    exact ⟨fun f y => ⟨primeSubshiftResolventOp_right_inv hp hp2 hA hs hr hc hlam.ne f y,
        primeSubshiftResolventOp_left_inv hp hp2 hA hs hr hc hlam.ne f y⟩,
      primeSubshiftMacroEigenval_sub_one_eq p A hlam.ne,
      fun f y => primeSubshiftMacroOp_iterate_r_eq_rank_one hp hp2 hA hs hc hlam hr f y,
      fun y => primeSubshiftMacroOp_fixes_kirchhoffWeight_at_one hp hp2 hA hr hc y,
      fun ρ v d hv hρ hsub y =>
        primeSubshiftResolventOp_subeig_amplification hp hp2 hA hs hr hc hlam hv hρ hsub y⟩

end CollatzAnalytic.SyracuseStepAlgebraAndAltCentreChainCore

-- APAF Bioinformatics | SyracuseStepAlgebraAndAltCentreChainCore.lean | Approved | 2026-12-24
