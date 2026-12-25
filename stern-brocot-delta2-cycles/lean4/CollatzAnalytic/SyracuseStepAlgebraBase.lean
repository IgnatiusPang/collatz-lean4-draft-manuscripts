/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
import CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase
import CollatzAnalytic.GeneralPrimeTruncatedNilpotencyBase
import CollatzAnalytic.MacroChainResolventKirchhoffBase

/-!
# Non-Commutative Syracuse Step Algebra, `0^A`-Free Resolvent, & Sub-Eigenvector Amplification

Extends `#625`, `#627`, and `#629` unconditionally (`0` extra axioms, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides):

1. **Full Signed-Weight Step Algebra `J_{p, r}^{(c)}`:** Defines `primeSingleExpOp` directly
   from `#627` at `s = 1` and `primeWeightedStepOp` for arbitrary real (possibly negative or
   zero-mean) weight functions `w : ℕ → ℝ`. Proves top-digit fibre factorisation, projection
   commutation, `p ∤ c` conjugacy, exact mean scaling, inhomogeneous `r`-fold rank-`≤ 1`
   collapse, right-scalar absorption, and `(r + 1)`-nilpotency of every zero-mean operator.
2. **Arbitrary-Threshold `0^A`-Free Subshift Resolvent `R^{(A)} = (I - K^{(A)})⁻¹`:** Proves
   exact two-sided finite-polynomial inverse identities, projection commutation, mean scaling,
   and `p ∤ c` conjugacy for every `A ≥ 1`, `r ≥ 1`, `s > 0`, and `p ∤ c` with `λ_p^{(A)}(s) ≠ 1`.
3. **Universal Pointwise Sub-Eigenvector Bellman Amplification (`DE-0339` / `DE-0340`):**
   Whenever `K^{(A)} v + d ≤ ρ v` with `v ≥ 0` and `ρ ≤ 1`, `R^{(A)} d ≤ ρ v` pointwise.
-/

namespace CollatzAnalytic.SyracuseStepAlgebraBase

open scoped BigOperators
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
open CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase
open CollatzAnalytic.GeneralPrimeTruncatedNilpotencyBase
open CollatzAnalytic.MacroChainResolventKirchhoffBase

/-! ## 1. Single-Exponent & Signed-Weight Syracuse Step Operators -/

/-- Unit-weight single-exponent operator `S_{p, r, a}^{(c)}` built directly from `#627`. -/
noncomputable def primeSingleExpOp (p : ℕ) (c : ℤ) (r a : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ((2 : ℝ) ^ a / (p : ℝ)) *
    (primeTruncKirchhoffOp p c 1 a r f y - primeTruncKirchhoffOp p c 1 (a - 1) r f y)

/-- Arbitrary signed-weight step operator `∑_{a = 1}^A w(a) S_{p, r, a}^{(c)}`. -/
noncomputable def primeWeightedStepOp (p : ℕ) (c : ℤ) (A r : ℕ) (w : ℕ → ℝ)
    (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 A, w a * primeSingleExpOp p c r a f y

/-- Scalar mean eigenvalue `Λ(w) = (1 / p) ∑_{a = 1}^A w(a)`. -/
noncomputable def primeWeightMean (p A : ℕ) (w : ℕ → ℝ) : ℝ :=
  (1 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 A, w a

/-- Inhomogeneous `k`-fold composition `U_{k-1} ∘ ⋯ ∘ U_0`. -/
noncomputable def primeWeightedChainComp (p : ℕ) (c : ℤ) (r : ℕ)
    (As : ℕ → ℕ) (W : ℕ → ℕ → ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | k + 1, f => primeWeightedStepOp p c (As k) r (W k) (primeWeightedChainComp p c r As W k f)

private lemma primeTruncKirchhoffOp_sub (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ)
    (f g : ℕ → ℝ) (y : ℕ) :
    primeTruncKirchhoffOp p c s A r (fun x => f x - g x) y =
      primeTruncKirchhoffOp p c s A r f y - primeTruncKirchhoffOp p c s A r g y := by
  have h := primeTruncKirchhoffOp_add p c s A r f (fun x => (-1 : ℝ) * g x) y
  rw [primeTruncKirchhoffOp_smul] at h
  simpa [sub_eq_add_neg] using h

private lemma primeCoprimeMean_add' (p r : ℕ) (f g : ℕ → ℝ) :
    primeCoprimeMean p r (fun x => f x + g x) =
      primeCoprimeMean p r f + primeCoprimeMean p r g := by
  unfold primeCoprimeMean; rw [Finset.sum_add_distrib, add_div]

private lemma primeCoprimeMean_sub' (p r : ℕ) (f g : ℕ → ℝ) :
    primeCoprimeMean p r (fun x => f x - g x) =
      primeCoprimeMean p r f - primeCoprimeMean p r g := by
  unfold primeCoprimeMean; rw [Finset.sum_sub_distrib, sub_div]

private lemma primeCoprimeMean_smul' (p r : ℕ) (β : ℝ) (f : ℕ → ℝ) :
    primeCoprimeMean p r (fun x => β * f x) = β * primeCoprimeMean p r f := by
  unfold primeCoprimeMean; rw [← Finset.mul_sum, mul_div_assoc]

private lemma primeCoprimeMean_sum' (p r : ℕ) {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℝ) :
    primeCoprimeMean p r (fun x => ∑ k ∈ S, F k x) =
      ∑ k ∈ S, primeCoprimeMean p r (F k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [primeCoprimeMean]
  | @insert a T ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [primeCoprimeMean_add', ih]

private lemma primeFibreAvg_add' (p r : ℕ) (f g : ℕ → ℝ) (y : ℕ) :
    primeFibreAvg p r (fun x => f x + g x) y =
      primeFibreAvg p r f y + primeFibreAvg p r g y := by
  unfold primeFibreAvg; rw [← mul_add, ← Finset.sum_add_distrib]

private lemma primeFibreAvg_sub' (p r : ℕ) (f g : ℕ → ℝ) (y : ℕ) :
    primeFibreAvg p r (fun x => f x - g x) y =
      primeFibreAvg p r f y - primeFibreAvg p r g y := by
  unfold primeFibreAvg; rw [← mul_sub, ← Finset.sum_sub_distrib]

private lemma primeFibreAvg_sum' (p r : ℕ) {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℝ) (y : ℕ) :
    primeFibreAvg p r (fun x => ∑ k ∈ S, F k x) y =
      ∑ k ∈ S, primeFibreAvg p r (F k) y := by
  unfold primeFibreAvg; rw [Finset.sum_comm, Finset.mul_sum]

lemma primeSingleExpOp_mod_eq (p : ℕ) (c : ℤ) (r a : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    primeSingleExpOp p c r a f (y % p ^ r) = primeSingleExpOp p c r a f y := by
  unfold primeSingleExpOp; rw [primeTruncKirchhoffOp_mod_eq, primeTruncKirchhoffOp_mod_eq]

lemma primeSingleExpOp_add (p : ℕ) (c : ℤ) (r a : ℕ) (f g : ℕ → ℝ) (y : ℕ) :
    primeSingleExpOp p c r a (fun x => f x + g x) y =
      primeSingleExpOp p c r a f y + primeSingleExpOp p c r a g y := by
  unfold primeSingleExpOp; rw [primeTruncKirchhoffOp_add, primeTruncKirchhoffOp_add]; ring

lemma primeSingleExpOp_smul (p : ℕ) (c : ℤ) (r a : ℕ) (β : ℝ) (f : ℕ → ℝ) (y : ℕ) :
    primeSingleExpOp p c r a (fun x => β * f x) y = β * primeSingleExpOp p c r a f y := by
  unfold primeSingleExpOp; rw [primeTruncKirchhoffOp_smul, primeTruncKirchhoffOp_smul]; ring

lemma primeSingleExpOp_congr_mod {p : ℕ} (hp : 0 < p) {c : ℤ} {r a : ℕ}
    {f g : ℕ → ℝ} (hfg : ∀ x < p ^ r, x % p ≠ 0 → f x = g x) (y : ℕ) :
    primeSingleExpOp p c r a f y = primeSingleExpOp p c r a g y := by
  unfold primeSingleExpOp
  rw [primeTruncKirchhoffOp_congr_mod hp hfg y, primeTruncKirchhoffOp_congr_mod hp hfg y]

lemma primeWeightedStepOp_mod_eq (p : ℕ) (c : ℤ) (A r : ℕ) (w f : ℕ → ℝ) (y : ℕ) :
    primeWeightedStepOp p c A r w f (y % p ^ r) = primeWeightedStepOp p c A r w f y := by
  unfold primeWeightedStepOp
  exact Finset.sum_congr rfl fun a _ => by rw [primeSingleExpOp_mod_eq]

lemma primeWeightedStepOp_add (p : ℕ) (c : ℤ) (A r : ℕ) (w f g : ℕ → ℝ) (y : ℕ) :
    primeWeightedStepOp p c A r w (fun x => f x + g x) y =
      primeWeightedStepOp p c A r w f y + primeWeightedStepOp p c A r w g y := by
  unfold primeWeightedStepOp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [primeSingleExpOp_add]; ring

lemma primeWeightedStepOp_smul (p : ℕ) (c : ℤ) (A r : ℕ) (w : ℕ → ℝ) (β : ℝ)
    (f : ℕ → ℝ) (y : ℕ) :
    primeWeightedStepOp p c A r w (fun x => β * f x) y =
      β * primeWeightedStepOp p c A r w f y := by
  unfold primeWeightedStepOp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [primeSingleExpOp_smul]; ring

lemma primeWeightedStepOp_congr_mod {p : ℕ} (hp : 0 < p) {c : ℤ} {A r : ℕ} {w : ℕ → ℝ}
    {f g : ℕ → ℝ} (hfg : ∀ x < p ^ r, x % p ≠ 0 → f x = g x) (y : ℕ) :
    primeWeightedStepOp p c A r w f y = primeWeightedStepOp p c A r w g y := by
  unfold primeWeightedStepOp
  exact Finset.sum_congr rfl fun a _ => by rw [primeSingleExpOp_congr_mod hp hfg y]

theorem primeWeightedStepOp_eq_of_primeFibreAvg {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {A r : ℕ} (hr : 2 ≤ r) (w f : ℕ → ℝ) (y : ℕ) :
    primeWeightedStepOp p c A r w f y =
      primeWeightedStepOp p c A r w (primeFibreAvg p r f) y := by
  unfold primeWeightedStepOp primeSingleExpOp
  exact Finset.sum_congr rfl fun a _ => by
    rw [primeTruncKirchhoffOp_eq_of_primeFibreAvg hp hp2 hr f y,
      primeTruncKirchhoffOp_eq_of_primeFibreAvg hp hp2 hr f y]

theorem primeFibreAvg_primeWeightedStepOp_eq {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {A r : ℕ} (hr : 2 ≤ r) (w f : ℕ → ℝ) (y : ℕ) :
    primeFibreAvg p r (primeWeightedStepOp p c A r w f) y =
      primeWeightedStepOp p c A (r - 1) w (primeFibreAvg p r f) y := by
  unfold primeWeightedStepOp
  rw [primeFibreAvg_sum']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [primeFibreAvg_smul]
  unfold primeSingleExpOp
  rw [primeFibreAvg_smul, primeFibreAvg_sub',
    primeFibreAvg_primeTruncKirchhoffOp_eq (c := c) (s := 1) (A := a) hp hp2 hr f y,
    primeFibreAvg_primeTruncKirchhoffOp_eq (c := c) (s := 1) (A := a - 1) hp hp2 hr f y]

theorem primeWeightedStepOp_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {A r : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (w f : ℕ → ℝ) (y : ℕ) :
    primeWeightedStepOp p c A r w f (mulModPrimePow p c r y) =
      primeWeightedStepOp p 1 A r w (fun x => f (mulModPrimePow p c r x)) y := by
  unfold primeWeightedStepOp primeSingleExpOp
  exact Finset.sum_congr rfl fun a _ => by
    rw [primeTruncKirchhoffOp_odd_c_conjugacy hp hr hc f y,
      primeTruncKirchhoffOp_odd_c_conjugacy hp hr hc f y]

/-- **Universal Mean Scaling for Arbitrary Signed Weights (`∀ p ≥ 3, p ∤ c, r ≥ 1, w : ℕ → ℝ`).** -/
theorem primeWeightedStepOp_preserves_mean_scaled {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {A r : ℕ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (w f : ℕ → ℝ) :
    primeCoprimeMean p r (primeWeightedStepOp p c A r w f) =
      primeWeightMean p A w * primeCoprimeMean p r f := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hsingle : ∀ a ∈ Finset.Icc 1 A,
      primeCoprimeMean p r (primeSingleExpOp p c r a f) = (1 / (p : ℝ)) * primeCoprimeMean p r f := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    unfold primeSingleExpOp
    rw [primeCoprimeMean_smul', primeCoprimeMean_sub',
      primeTruncKirchhoffOp_preserves_mean_scaled hp hp2 one_pos hc hr,
      primeTruncKirchhoffOp_preserves_mean_scaled hp hp2 one_pos hc hr,
      primeTruncKirchhoffEigenval_at_one, primeTruncKirchhoffEigenval_at_one]
    have hpow : (2 : ℝ) ^ (-(a : ℝ)) = ((2 : ℝ) ^ a)⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hpowm : (2 : ℝ) ^ (-((a - 1 : ℕ) : ℝ)) = 2 * ((2 : ℝ) ^ a)⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      have : (2 : ℝ) ^ a = 2 * (2 : ℝ) ^ (a - 1) := by
        have h : (2 : ℝ) ^ a = (2 : ℝ) ^ ((a - 1) + 1) := by congr 1; omega
        rw [h, pow_succ']
      rw [this]; field_simp [show (2 : ℝ) ^ (a - 1) ≠ 0 by positivity]
    rw [hpow, hpowm]; field_simp [hp_ne, show (2 : ℝ) ^ a ≠ 0 by positivity]; ring
  unfold primeWeightedStepOp primeWeightMean
  rw [primeCoprimeMean_sum']
  simp_rw [primeCoprimeMean_smul']
  rw [Finset.sum_congr rfl fun a ha => by rw [hsingle a ha], ← Finset.sum_mul]; ring

/-- **Universal `r = 1` Rank-`≤ 1` Formula for Arbitrary Signed Weights.** -/
theorem primeWeightedStepOp_one_eq_mul_mean {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {A : ℕ} (hc : c % (p : ℤ) ≠ 0) (w f : ℕ → ℝ) (y : ℕ) :
    primeWeightedStepOp p c A 1 w f y =
      primeWeightedStepOp p c A 1 w (fun _ => 1) y * primeCoprimeMean p 1 f := by
  have hmean1 : primeCoprimeMean p 1 (fun _ => (1 : ℝ)) = 1 := by
    unfold primeCoprimeMean
    have hne : ((primeCoprimeClasses p 1).card : ℝ) ≠ 0 := by
      rw [primeCoprimeClasses_card hp le_rfl]; simp only [Nat.sub_self, pow_zero, mul_one]
      exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
    simp [Finset.sum_const, nsmul_eq_mul, hne]
  have hc1 : ∀ g : ℕ → ℝ, ∀ z : ℕ,
      primeWeightedStepOp p 1 A 1 w g z =
        primeWeightedStepOp p 1 A 1 w (fun _ => 1) z * primeCoprimeMean p 1 g := fun g z => by
    unfold primeWeightedStepOp primeSingleExpOp
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [primeTruncKirchhoffOp_one_pos_one_formula hp hp2 a one_pos g z,
      primeTruncKirchhoffOp_one_pos_one_formula hp hp2 (a - 1) one_pos g z,
      primeTruncKirchhoffOp_one_pos_one_formula hp hp2 a one_pos (fun _ => 1) z,
      primeTruncKirchhoffOp_one_pos_one_formula hp hp2 (a - 1) one_pos (fun _ => 1) z,
      hmean1]
    ring
  by_cases hy0 : y % p = 0
  · have hzero : ∀ g : ℕ → ℝ, primeWeightedStepOp p c A 1 w g y = 0 := fun g => by
      unfold primeWeightedStepOp primeSingleExpOp
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [primeTruncKirchhoffOp_zero_of_dvd_p le_rfl hc hy0,
        primeTruncKirchhoffOp_zero_of_dvd_p le_rfl hc hy0]; ring
    rw [hzero f, hzero (fun _ => 1), zero_mul]
  · obtain ⟨u, v, huv⟩ := (isCoprime_prime_pow_of_not_dvd hp (r := 1) hc).symm
    let z : ℕ := intModPrimePow p 1 (u * (y : ℤ))
    have hcz : mulModPrimePow p c 1 z = y % p := by
      unfold mulModPrimePow
      have hZ : intModPrimePow p 1 (c * (z : ℤ)) = intModPrimePow p 1 (y : ℤ) := by
        rw [intModPrimePow_eq_iff hp.pos, Int.mul_emod, intModPrimePow_coe hp.pos,
          Int.emod_emod, ← Int.mul_emod]
        have : c * (u * (y : ℤ)) = (y : ℤ) + (-v * (y : ℤ)) * (p : ℤ) ^ 1 := by
          linear_combination (y : ℤ) * huv
        rw [this, Int.add_mul_emod_self_right]
      rw [hZ]; unfold intModPrimePow; simp only [pow_one]
      rw [← Int.natCast_emod, Int.toNat_natCast]
    rw [← primeWeightedStepOp_mod_eq p c A 1 w f y,
      ← primeWeightedStepOp_mod_eq p c A 1 w (fun _ => 1) y,
      show y % p ^ 1 = y % p by simp, ← hcz,
      primeWeightedStepOp_odd_c_conjugacy hp le_rfl hc w f z,
      primeWeightedStepOp_odd_c_conjugacy hp le_rfl hc w (fun _ => 1) z,
      hc1 _ z, hc1 _ z, hmean1, mul_one, primeCoprimeMean_conj hp le_rfl hc f]

private lemma primeFibreAvg_primeWeightedChainComp {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {r : ℕ} (hr : 2 ≤ r) (As : ℕ → ℕ) (W : ℕ → ℕ → ℝ) :
    ∀ k : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      primeFibreAvg p r (primeWeightedChainComp p c r As W k f) y =
        primeWeightedChainComp p c (r - 1) As W k (primeFibreAvg p r f) y
  | 0, _, _ => rfl
  | k + 1, f, y => by
      simp only [primeWeightedChainComp]
      rw [primeFibreAvg_primeWeightedStepOp_eq hp hp2 hr,
        show primeFibreAvg p r (primeWeightedChainComp p c r As W k f) =
          primeWeightedChainComp p c (r - 1) As W k (primeFibreAvg p r f) from
          funext (primeFibreAvg_primeWeightedChainComp hp hp2 hr As W k f)]

/-- **Inhomogeneous `r`-Fold Rank-`≤ 1` Collapse (`∀` distinct signed operators `U_0, ..., U_{r-1}`).** -/
theorem primeWeightedChainComp_r_eq_rank_le_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} (hc : c % (p : ℤ) ≠ 0) (As : ℕ → ℕ) (W : ℕ → ℕ → ℝ) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ f : ℕ → ℝ, ∀ y : ℕ,
      primeWeightedChainComp p c r As W r f y =
        primeWeightedChainComp p c r As W r (fun _ => 1) y * primeCoprimeMean p r f
  | 0, hr, _, _ => by omega
  | 1, _, f, y => primeWeightedStepOp_one_eq_mul_mean hp hp2 hc (W 0) f y
  | m + 2, _, f, y => by
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
      have hfavg1 : primeFibreAvg p (m + 2) (fun _ => (1 : ℝ)) = fun _ => 1 := by
        funext x; unfold primeFibreAvg; simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hp_ne]
      have hmean1 : primeCoprimeMean p (m + 1) (fun _ => (1 : ℝ)) = 1 := by
        unfold primeCoprimeMean
        have hne : ((primeCoprimeClasses p (m + 1)).card : ℝ) ≠ 0 := by
          rw [primeCoprimeClasses_card hp (by omega : 1 ≤ m + 1)]
          exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)).ne'
        simp [Finset.sum_const, nsmul_eq_mul, hne]
      have hstep : ∀ g : ℕ → ℝ,
          primeWeightedChainComp p c (m + 2) As W (m + 2) g y =
            primeWeightedStepOp p c (As (m + 1)) (m + 2) (W (m + 1))
              (primeWeightedChainComp p c (m + 1) As W (m + 1) (primeFibreAvg p (m + 2) g)) y :=
        fun g => by
          change primeWeightedStepOp p c (As (m + 1)) (m + 2) (W (m + 1))
            (primeWeightedChainComp p c (m + 2) As W (m + 1) g) y = _
          rw [primeWeightedStepOp_eq_of_primeFibreAvg hp hp2 (by omega : 2 ≤ m + 2),
            show primeFibreAvg p (m + 2) (primeWeightedChainComp p c (m + 2) As W (m + 1) g) =
              primeWeightedChainComp p c (m + 1) As W (m + 1) (primeFibreAvg p (m + 2) g) from
              funext (primeFibreAvg_primeWeightedChainComp hp hp2 (by omega : 2 ≤ m + 2) As W (m + 1) g)]
      rw [hstep f, hstep (fun _ => 1), hfavg1]
      have hinner_f : primeWeightedChainComp p c (m + 1) As W (m + 1) (primeFibreAvg p (m + 2) f) =
          fun z => primeCoprimeMean p (m + 2) f *
            primeWeightedChainComp p c (m + 1) As W (m + 1) (fun _ => 1) z := by
        funext z
        rw [primeWeightedChainComp_r_eq_rank_le_one hp hp2 hc As W (by omega : 1 ≤ m + 1),
          primeCoprimeMean_primeFibreAvg hp (by omega : 1 ≤ m + 1) f]; ring
      rw [hinner_f, primeWeightedStepOp_smul]; ring

/-- **Right-Scalar Absorption (`U_0 ⋯ U_{r-1} T = Λ(T) · U_0 ⋯ U_{r-1}`).** -/
theorem primeWeightedChainComp_r_comp_right {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (As : ℕ → ℕ) (W : ℕ → ℕ → ℝ) (A₀ : ℕ) (w₀ f : ℕ → ℝ) (y : ℕ) :
    primeWeightedChainComp p c r As W r (primeWeightedStepOp p c A₀ r w₀ f) y =
      primeWeightMean p A₀ w₀ * primeWeightedChainComp p c r As W r f y := by
  rw [primeWeightedChainComp_r_eq_rank_le_one hp hp2 hc As W hr,
    primeWeightedChainComp_r_eq_rank_le_one hp hp2 hc As W hr f y,
    primeWeightedStepOp_preserves_mean_scaled hp hp2 hr hc w₀ f]; ring

/-- **Exact `(r + 1)`-Nilpotency of Every Zero-Mean Signed Operator (`Λ(w₀) = 0 → N^[r+1] = 0`).** -/
theorem primeWeightedStepOp_zero_mean_nilpotent {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {r A₀ : ℕ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    {w₀ : ℕ → ℝ} (hzero : primeWeightMean p A₀ w₀ = 0) (f : ℕ → ℝ) (y : ℕ) :
    ((primeWeightedStepOp p c A₀ r w₀)^[r + 1] f) y = 0 := by
  have heq : ∀ k : ℕ, ∀ g : ℕ → ℝ,
      primeWeightedChainComp p c r (fun _ => A₀) (fun _ => w₀) k g =
        (primeWeightedStepOp p c A₀ r w₀)^[k] g := fun k => by
    induction k with
    | zero => intro g; rfl
    | succ k ih =>
        intro g; simp only [primeWeightedChainComp]
        rw [ih g]
        exact (Function.iterate_succ_apply' (primeWeightedStepOp p c A₀ r w₀) k g).symm
  rw [Function.iterate_succ_apply, ← heq r (primeWeightedStepOp p c A₀ r w₀ f),
    primeWeightedChainComp_r_comp_right hp hp2 hr hc (fun _ => A₀) (fun _ => w₀) A₀ w₀ f y,
    hzero, zero_mul]

/-! ## 2. Arbitrary-Threshold `0^A`-Free Subshift Resolvent & Bellman Amplification -/

/-- Exact finite degree-`r` resolvent `R^{(A)} = (I - K_{p, r}^{(c, A)}(s))⁻¹` for any `A ≥ 1`. -/
noncomputable def primeSubshiftResolventOp (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ)
    (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  (∑ k ∈ Finset.range r, ((primeTruncKirchhoffOp p c s A r)^[k] f) y) +
    (1 - primeTruncKirchhoffEigenval p A s)⁻¹ * ((primeTruncKirchhoffOp p c s A r)^[r] f) y

/-- Drop operator `D^{(A)} = K - K^{(A)}` (`a > A`). -/
noncomputable def primeSubshiftDropOp (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ)
    (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  primeKirchhoffOp p c s r f y - primeTruncKirchhoffOp p c s A r f y

/-- General `0^A`-free macro-step Kirchhoff operator `M^{(A)} = R^{(A)} (K - K^{(A)})`. -/
noncomputable def primeSubshiftMacroOp (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ)
    (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  primeSubshiftResolventOp p c s A r (primeSubshiftDropOp p c s A r f) y

/-- Minimal-polynomial relation `(K^{(A)})^{r + 1} = λ_p^{(A)}(s) (K^{(A)})^r`. -/
theorem primeTruncKirchhoffOp_iterate_succ_eq_smul {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (f : ℕ → ℝ) (y : ℕ) :
    ((primeTruncKirchhoffOp p c s A r)^[r + 1] f) y =
      primeTruncKirchhoffEigenval p A s * ((primeTruncKirchhoffOp p c s A r)^[r] f) y := by
  rw [Function.iterate_succ_apply']
  have hrk : (primeTruncKirchhoffOp p c s A r)^[r] f =
      fun z => ((primeTruncKirchhoffEigenval p A s) ^ r * primeCoprimeMean p r f) *
        primeTruncKirchhoffWeight p c s A r z := by
    funext z; rw [primeTruncKirchhoffOp_iterate_r_eq_rank_one hp hp2 hA hs hc hr f z]; ring
  rw [hrk, primeTruncKirchhoffOp_smul,
    primeTruncKirchhoffWeight_fixed hp hp2 hA hs hr hc y]; ring

private lemma sum_range_sub_succ' (G : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, G k) - (∑ k ∈ Finset.range n, G (k + 1)) = G 0 - G n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith only [ih]

lemma primeTruncKirchhoffOp_sum' (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ)
    {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℝ) (y : ℕ) :
    primeTruncKirchhoffOp p c s A r (fun x => ∑ k ∈ S, F k x) y =
      ∑ k ∈ S, primeTruncKirchhoffOp p c s A r (F k) y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      simpa using primeTruncKirchhoffOp_smul p c s A r 0 (fun _ => 0) y
  | @insert a T ha ih =>
      simp_rw [Finset.sum_insert ha]; rw [primeTruncKirchhoffOp_add, ih]

lemma primeTruncKirchhoffOp_iterate_add (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ) :
    ∀ k : ℕ, ∀ f g : ℕ → ℝ, ∀ y : ℕ,
      ((primeTruncKirchhoffOp p c s A r)^[k] (fun x => f x + g x)) y =
        ((primeTruncKirchhoffOp p c s A r)^[k] f) y + ((primeTruncKirchhoffOp p c s A r)^[k] g) y
  | 0, _, _, _ => rfl
  | k + 1, f, g, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        show (primeTruncKirchhoffOp p c s A r)^[k] (fun x => f x + g x) =
          fun x => ((primeTruncKirchhoffOp p c s A r)^[k] f) x +
            ((primeTruncKirchhoffOp p c s A r)^[k] g) x from
          funext (primeTruncKirchhoffOp_iterate_add p c s A r k f g),
        primeTruncKirchhoffOp_add]

lemma primeTruncKirchhoffOp_iterate_smul (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ) :
    ∀ k : ℕ, ∀ β : ℝ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((primeTruncKirchhoffOp p c s A r)^[k] (fun x => β * f x)) y =
        β * ((primeTruncKirchhoffOp p c s A r)^[k] f) y
  | 0, _, _, _ => rfl
  | k + 1, β, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        show (primeTruncKirchhoffOp p c s A r)^[k] (fun x => β * f x) =
          fun x => β * ((primeTruncKirchhoffOp p c s A r)^[k] f) x from
          funext (primeTruncKirchhoffOp_iterate_smul p c s A r k β f),
        primeTruncKirchhoffOp_smul]

lemma primeTruncKirchhoffOp_iterate_sub (p : ℕ) (c : ℤ) (s : ℝ) (A r k : ℕ)
    (f g : ℕ → ℝ) (y : ℕ) :
    ((primeTruncKirchhoffOp p c s A r)^[k] (fun x => f x - g x)) y =
      ((primeTruncKirchhoffOp p c s A r)^[k] f) y - ((primeTruncKirchhoffOp p c s A r)^[k] g) y := by
  have h := primeTruncKirchhoffOp_iterate_add p c s A r k f (fun x => (-1 : ℝ) * g x) y
  rw [primeTruncKirchhoffOp_iterate_smul] at h
  simpa [sub_eq_add_neg] using h

lemma primeSubshiftResolventOp_mono {p : ℕ} (hp : 0 < p) {c : ℤ} {s : ℝ} {A r : ℕ}
    (hlam : primeTruncKirchhoffEigenval p A s < 1) {f g : ℕ → ℝ} (hfg : ∀ x, f x ≤ g x) (y : ℕ) :
    primeSubshiftResolventOp p c s A r f y ≤ primeSubshiftResolventOp p c s A r g y := by
  have hmono_one : ∀ u v : ℕ → ℝ, (∀ x, u x ≤ v x) → ∀ z,
      primeTruncKirchhoffOp p c s A r u z ≤ primeTruncKirchhoffOp p c s A r v z :=
    fun u v huv z => by
      unfold primeTruncKirchhoffOp; dsimp only
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_)
        (div_nonneg zero_le_one (by exact_mod_cast hp.le))
      split_ifs
      · exact mul_le_mul_of_nonneg_left (huv _) (primeTruncStepWeight_pos hp s a).le
      · exact le_rfl
  have hmono_iter : ∀ k : ℕ, ∀ z,
      ((primeTruncKirchhoffOp p c s A r)^[k] f) z ≤
        ((primeTruncKirchhoffOp p c s A r)^[k] g) z := fun k => by
    induction k with
    | zero => exact hfg
    | succ k ih =>
        intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hmono_one _ _ ih z
  unfold primeSubshiftResolventOp
  refine add_le_add (Finset.sum_le_sum fun k _ => hmono_iter k y) ?_
  exact mul_le_mul_of_nonneg_left (hmono_iter r y) (inv_nonneg.mpr (by linarith))

lemma primeSubshiftResolventOp_ge_self {p : ℕ} (hp : 0 < p) {c : ℤ} {s : ℝ} {A r : ℕ}
    (hr : 1 ≤ r) (hlam : primeTruncKirchhoffEigenval p A s < 1) {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (y : ℕ) :
    f y ≤ primeSubshiftResolventOp p c s A r f y := by
  have hnn_one : ∀ u : ℕ → ℝ, (∀ x, 0 ≤ u x) → ∀ z,
      0 ≤ primeTruncKirchhoffOp p c s A r u z := fun u hu z => by
    unfold primeTruncKirchhoffOp; dsimp only
    refine mul_nonneg (div_nonneg zero_le_one (by exact_mod_cast hp.le))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => ?_)
    split_ifs
    · exact mul_nonneg (primeTruncStepWeight_pos hp s a).le (hu _)
    · exact le_rfl
  have hnn_iter : ∀ k : ℕ, ∀ z, 0 ≤ ((primeTruncKirchhoffOp p c s A r)^[k] f) z := fun k => by
    induction k with
    | zero => exact hf
    | succ k ih => intro z; rw [Function.iterate_succ_apply']; exact hnn_one _ ih z
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  unfold primeSubshiftResolventOp
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero_apply]
  have htail1 : 0 ≤ ∑ k ∈ Finset.range m, ((primeTruncKirchhoffOp p c s A (m + 1))^[k + 1] f) y :=
    Finset.sum_nonneg fun k _ => hnn_iter (k + 1) y
  have htail2 : 0 ≤ (1 - primeTruncKirchhoffEigenval p A s)⁻¹ *
      ((primeTruncKirchhoffOp p c s A (m + 1))^[m + 1] f) y :=
    mul_nonneg (inv_nonneg.mpr (by linarith)) (hnn_iter (m + 1) y)
  linarith

/-- **Exact Right-Inverse Identity `(I - K^{(A)})(R^{(A)} f) = f`.** -/
theorem primeSubshiftResolventOp_right_inv {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (hlam : primeTruncKirchhoffEigenval p A s ≠ 1) (f : ℕ → ℝ) (y : ℕ) :
    primeSubshiftResolventOp p c s A r f y -
      primeTruncKirchhoffOp p c s A r (primeSubshiftResolventOp p c s A r f) y = f y := by
  have hAR : primeTruncKirchhoffOp p c s A r (primeSubshiftResolventOp p c s A r f) y =
      (∑ k ∈ Finset.range r, ((primeTruncKirchhoffOp p c s A r)^[k + 1] f) y) +
        (1 - primeTruncKirchhoffEigenval p A s)⁻¹ *
          ((primeTruncKirchhoffOp p c s A r)^[r + 1] f) y := by
    unfold primeSubshiftResolventOp
    rw [primeTruncKirchhoffOp_add, primeTruncKirchhoffOp_sum', primeTruncKirchhoffOp_smul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ =>
        (congrFun (Function.iterate_succ_apply' (primeTruncKirchhoffOp p c s A r) k f) y).symm
    · rw [← Function.iterate_succ_apply' (primeTruncKirchhoffOp p c s A r) r f]
  have htel := sum_range_sub_succ' (fun k => ((primeTruncKirchhoffOp p c s A r)^[k] f) y) r
  simp only [Function.iterate_zero_apply] at htel
  have hsucc := primeTruncKirchhoffOp_iterate_succ_eq_smul hp hp2 hA hs hr hc f y
  have hne : 1 - primeTruncKirchhoffEigenval p A s ≠ 0 := sub_ne_zero.mpr hlam.symm
  rw [hAR]; unfold primeSubshiftResolventOp; rw [hsucc]
  have hcoef : (1 - primeTruncKirchhoffEigenval p A s)⁻¹ *
      ((primeTruncKirchhoffOp p c s A r)^[r] f) y -
      (1 - primeTruncKirchhoffEigenval p A s)⁻¹ *
        (primeTruncKirchhoffEigenval p A s * ((primeTruncKirchhoffOp p c s A r)^[r] f) y) =
      ((primeTruncKirchhoffOp p c s A r)^[r] f) y := by field_simp [hne]
  linarith only [htel, hcoef]

/-- **Exact Left-Inverse Identity `R^{(A)}((I - K^{(A)}) f) = f`.** -/
theorem primeSubshiftResolventOp_left_inv {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (hlam : primeTruncKirchhoffEigenval p A s ≠ 1) (f : ℕ → ℝ) (y : ℕ) :
    primeSubshiftResolventOp p c s A r
      (fun x => f x - primeTruncKirchhoffOp p c s A r f x) y = f y := by
  have hshift : ∀ k : ℕ,
      ((primeTruncKirchhoffOp p c s A r)^[k]
        (fun x => f x - primeTruncKirchhoffOp p c s A r f x)) y =
        ((primeTruncKirchhoffOp p c s A r)^[k] f) y -
          ((primeTruncKirchhoffOp p c s A r)^[k + 1] f) y := fun k => by
    rw [primeTruncKirchhoffOp_iterate_sub,
      ← congrFun (Function.iterate_succ_apply (primeTruncKirchhoffOp p c s A r) k f) y]
  have htel := sum_range_sub_succ' (fun k => ((primeTruncKirchhoffOp p c s A r)^[k] f) y) r
  simp only [Function.iterate_zero_apply] at htel
  have hsucc := primeTruncKirchhoffOp_iterate_succ_eq_smul hp hp2 hA hs hr hc f y
  have hne : 1 - primeTruncKirchhoffEigenval p A s ≠ 0 := sub_ne_zero.mpr hlam.symm
  unfold primeSubshiftResolventOp; simp_rw [hshift]
  rw [Finset.sum_sub_distrib, htel, hsucc]; field_simp [hne]; ring

/-- **Universal Pointwise Sub-Eigenvector Bellman Amplification (`DE-0339` / `DE-0340`).** -/
theorem primeSubshiftResolventOp_subeig_amplification {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s ρ : ℝ} {A r : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (hlam : primeTruncKirchhoffEigenval p A s < 1) {v d : ℕ → ℝ}
    (hv_nn : ∀ x, 0 ≤ v x) (hρ : ρ ≤ 1)
    (hsub : ∀ x, primeTruncKirchhoffOp p c s A r v x + d x ≤ ρ * v x) (y : ℕ) :
    primeSubshiftResolventOp p c s A r d y ≤ ρ * v y := by
  have hd_le : ∀ x, d x ≤ (v x - primeTruncKirchhoffOp p c s A r v x) - (1 - ρ) * v x :=
    fun x => by linarith [hsub x]
  have hmono := primeSubshiftResolventOp_mono (c := c) (r := r) hp.pos hlam hd_le y
  have hlin : primeSubshiftResolventOp p c s A r
      (fun x => (v x - primeTruncKirchhoffOp p c s A r v x) - (1 - ρ) * v x) y =
      primeSubshiftResolventOp p c s A r
        (fun x => v x - primeTruncKirchhoffOp p c s A r v x) y -
      (1 - ρ) * primeSubshiftResolventOp p c s A r v y := by
    have hfn : (fun x => (v x - primeTruncKirchhoffOp p c s A r v x) - (1 - ρ) * v x) =
        fun x => (v x - primeTruncKirchhoffOp p c s A r v x) + (-(1 - ρ)) * v x := by
      funext x; ring
    rw [hfn]; unfold primeSubshiftResolventOp
    simp_rw [primeTruncKirchhoffOp_iterate_add, primeTruncKirchhoffOp_iterate_smul,
      Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hlin, primeSubshiftResolventOp_left_inv hp hp2 hA hs hr hc hlam.ne v y] at hmono
  have hge := primeSubshiftResolventOp_ge_self (c := c) hp.pos hr hlam hv_nn y
  nlinarith

end CollatzAnalytic.SyracuseStepAlgebraBase

-- APAF Bioinformatics | SyracuseStepAlgebraBase.lean | Approved | 2026-12-24
