/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
import CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase
import CollatzAnalytic.GeneralPrimeTruncatedNilpotencyBase

/-!
# Macro-Chain Resolvent Operator `R_{p, r}^{(c)}(s) = (I - A_{p, r}^{(c)}(s))⁻¹` (Base Theory)

Defines the `a = 1` ascending-chain operator `A_{p, r}^{(c)}(s) := primeTruncKirchhoffOp p c s 1 r`
and drop operator `D_{p, r}^{(c)}(s) := K_{p, r}^{(c)}(s) - A_{p, r}^{(c)}(s)` across every odd prime
`p ≥ 3`, every level `r ≥ 1`, every real `s > 0`, and every `c : ℤ` with `p ∤ c`.

1. Proves `α_p(s) = p^(s - 1) * 2^(-s)` and `A^(r + 1) = α_p(s) • A^r` directly from `#627`.
2. Constructs the exact finite degree-`r` resolvent polynomial
   `R_{p, r}^{(c)}(s) = ∑_{k=0}^{r-1} A^k + (1 - α_p(s))⁻¹ • A^r` and proves both two-sided inverse
   identities whenever `α_p(s) ≠ 1` (in particular for all `0 < s ≤ 1`).
3. Proves linearity, top-digit fibre factorisation (`R_r g = R_{r-1} g` for fibre-constant `g`),
   exact projection commutation, scaled mean conservation `(1 - α_p(s))⁻¹`, and `p ∤ c` conjugacy.
-/

namespace CollatzAnalytic.MacroChainResolventKirchhoffBase

open scoped BigOperators
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
open CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase
open CollatzAnalytic.GeneralPrimeTruncatedNilpotencyBase

/-! ## 1. Core Operators & Exact `a = 1` Eigenvalue -/

/-- The `a = 1` ascending-chain operator `A_{p, r}^{(c)}(s) = K_{p, r}^{(c, 1)}(s)`. -/
noncomputable abbrev primeChainStepOp (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) : (ℕ → ℝ) → ℕ → ℝ :=
  primeTruncKirchhoffOp p c s 1 r

/-- Exact `a = 1` eigenvalue `α_p(s) = p^(s - 1) * 2^(-s)`. -/
noncomputable def primeChainEigenval (p : ℕ) (s : ℝ) : ℝ :=
  (p : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-s)

/-- The drop operator `D_{p, r}^{(c)}(s) = K_{p, r}^{(c)}(s) - A_{p, r}^{(c)}(s)` (`a ≥ 2`). -/
noncomputable def primeDropOp (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  primeKirchhoffOp p c s r f y - primeChainStepOp p c s r f y

/-- Exact finite degree-`r` resolvent polynomial `R_{p, r}^{(c)}(s) = (I - A)⁻¹`. -/
noncomputable def primeChainResolventOp (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  (∑ k ∈ Finset.range r, ((primeChainStepOp p c s r)^[k] f) y) +
    (1 - primeChainEigenval p s)⁻¹ * ((primeChainStepOp p c s r)^[r] f) y

lemma primeChainEigenval_eq_trunc_one {p : ℕ} {s : ℝ} (hs : 0 < s) :
    primeChainEigenval p s = primeTruncKirchhoffEigenval p 1 s := by
  unfold primeChainEigenval primeTruncKirchhoffEigenval
  have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h2m1 : (2 : ℝ) ^ s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)).ne'
  rw [Nat.cast_one, mul_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [h2s, h2m1]

lemma primeChainEigenval_pos {p : ℕ} (hp : 0 < p) (s : ℝ) :
    0 < primeChainEigenval p s := by
  unfold primeChainEigenval
  exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp) _)
    (Real.rpow_pos_of_pos (by norm_num) _)

lemma primeChainEigenval_at_one (p : ℕ) :
    primeChainEigenval p 1 = (1 : ℝ) / 2 := by
  unfold primeChainEigenval; norm_num

lemma primeChainEigenval_lt_one_of_le_one {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    primeChainEigenval p s < 1 := by
  have hp1 : (p : ℝ) ^ (s - 1) ≤ 1 := by
    calc (p : ℝ) ^ (s - 1) ≤ (p : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by linarith)
      _ = 1 := Real.rpow_zero _
  have h2lt : (2 : ℝ) ^ (-s) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (inv_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
      (Real.one_lt_rpow (by norm_num) hs0)
  unfold primeChainEigenval
  nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-s)]

/-! ## 2. Linearity Helpers & Universal `A^(r+1) = α_p(s) A^r` -/

lemma primeKirchhoffOp_add (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f g : ℕ → ℝ) (y : ℕ) :
    primeKirchhoffOp p c s r (fun x => f x + g x) y =
      primeKirchhoffOp p c s r f y + primeKirchhoffOp p c s r g y := by
  unfold primeKirchhoffOp; dsimp only
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

lemma primeKirchhoffOp_sub (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f g : ℕ → ℝ) (y : ℕ) :
    primeKirchhoffOp p c s r (fun x => f x - g x) y =
      primeKirchhoffOp p c s r f y - primeKirchhoffOp p c s r g y := by
  have h := primeKirchhoffOp_add p c s r f (fun x => (-1 : ℝ) * g x) y
  rw [primeKirchhoffOp_smul] at h
  simpa [sub_eq_add_neg] using h

lemma primeTruncKirchhoffOp_add (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ) (f g : ℕ → ℝ) (y : ℕ) :
    primeTruncKirchhoffOp p c s A r (fun x => f x + g x) y =
      primeTruncKirchhoffOp p c s A r f y + primeTruncKirchhoffOp p c s A r g y := by
  unfold primeTruncKirchhoffOp; dsimp only
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

lemma primeChainStepOp_add (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f g : ℕ → ℝ) (y : ℕ) :
    primeChainStepOp p c s r (fun x => f x + g x) y =
      primeChainStepOp p c s r f y + primeChainStepOp p c s r g y :=
  primeTruncKirchhoffOp_add p c s 1 r f g y

lemma primeChainStepOp_smul (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (β : ℝ) (f : ℕ → ℝ) (y : ℕ) :
    primeChainStepOp p c s r (fun x => β * f x) y =
      β * primeChainStepOp p c s r f y :=
  primeTruncKirchhoffOp_smul p c s 1 r β f y

lemma primeChainStepOp_sub (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f g : ℕ → ℝ) (y : ℕ) :
    primeChainStepOp p c s r (fun x => f x - g x) y =
      primeChainStepOp p c s r f y - primeChainStepOp p c s r g y := by
  have h := primeChainStepOp_add p c s r f (fun x => (-1 : ℝ) * g x) y
  rw [primeChainStepOp_smul] at h
  simpa [sub_eq_add_neg] using h

lemma primeChainStepOp_iterate_add (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) :
    ∀ k : ℕ, ∀ f g : ℕ → ℝ, ∀ y : ℕ,
      ((primeChainStepOp p c s r)^[k] (fun x => f x + g x)) y =
        ((primeChainStepOp p c s r)^[k] f) y + ((primeChainStepOp p c s r)^[k] g) y
  | 0, _, _, _ => rfl
  | k + 1, f, g, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfun : (primeChainStepOp p c s r)^[k] (fun x => f x + g x) =
          fun x => ((primeChainStepOp p c s r)^[k] f) x + ((primeChainStepOp p c s r)^[k] g) x :=
        funext (primeChainStepOp_iterate_add p c s r k f g)
      rw [hfun, primeChainStepOp_add]

lemma primeChainStepOp_iterate_smul (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) :
    ∀ k : ℕ, ∀ β : ℝ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((primeChainStepOp p c s r)^[k] (fun x => β * f x)) y =
        β * ((primeChainStepOp p c s r)^[k] f) y
  | 0, _, _, _ => rfl
  | k + 1, β, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfun : (primeChainStepOp p c s r)^[k] (fun x => β * f x) =
          fun x => β * ((primeChainStepOp p c s r)^[k] f) x :=
        funext (primeChainStepOp_iterate_smul p c s r k β f)
      rw [hfun, primeChainStepOp_smul]

lemma primeChainStepOp_iterate_sub (p : ℕ) (c : ℤ) (s : ℝ) (r k : ℕ) (f g : ℕ → ℝ) (y : ℕ) :
    ((primeChainStepOp p c s r)^[k] (fun x => f x - g x)) y =
      ((primeChainStepOp p c s r)^[k] f) y - ((primeChainStepOp p c s r)^[k] g) y := by
  have h := primeChainStepOp_iterate_add p c s r k f (fun x => (-1 : ℝ) * g x) y
  rw [primeChainStepOp_iterate_smul] at h
  simpa [sub_eq_add_neg] using h

lemma primeChainStepOp_sum (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) {ι : Type*} (S : Finset ι)
    (F : ι → ℕ → ℝ) (y : ℕ) :
    primeChainStepOp p c s r (fun x => ∑ i ∈ S, F i x) y =
      ∑ i ∈ S, primeChainStepOp p c s r (F i) y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 := primeChainStepOp_smul p c s r 0 (fun _ => 0) y
      simpa using h0
  | @insert a T ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [primeChainStepOp_add, ih]

lemma primeChainStepOp_mod_eq (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    primeChainStepOp p c s r f (y % p ^ r) = primeChainStepOp p c s r f y :=
  primeTruncKirchhoffOp_mod_eq p c s 1 r f y

lemma primeChainStepOp_congr_mod {p : ℕ} (hp : 0 < p) {c : ℤ} {s : ℝ} {r : ℕ}
    {f g : ℕ → ℝ} (hfg : ∀ x, x < p ^ r → x % p ≠ 0 → f x = g x) (y : ℕ) :
    primeChainStepOp p c s r f y = primeChainStepOp p c s r g y :=
  primeTruncKirchhoffOp_congr_mod hp hfg y

lemma primeDropOp_mod_eq (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    primeDropOp p c s r f (y % p ^ r) = primeDropOp p c s r f y := by
  unfold primeDropOp; rw [primeKirchhoffOp_mod_eq, primeChainStepOp_mod_eq]

lemma primeDropOp_add (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f g : ℕ → ℝ) (y : ℕ) :
    primeDropOp p c s r (fun x => f x + g x) y =
      primeDropOp p c s r f y + primeDropOp p c s r g y := by
  unfold primeDropOp; rw [primeKirchhoffOp_add, primeChainStepOp_add]; ring

lemma primeDropOp_smul (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (β : ℝ) (f : ℕ → ℝ) (y : ℕ) :
    primeDropOp p c s r (fun x => β * f x) y = β * primeDropOp p c s r f y := by
  unfold primeDropOp; rw [primeKirchhoffOp_smul, primeChainStepOp_smul]; ring

lemma primeDropOp_congr_mod {p : ℕ} (hp : 0 < p) {c : ℤ} {s : ℝ} {r : ℕ}
    {f g : ℕ → ℝ} (hfg : ∀ x, x < p ^ r → x % p ≠ 0 → f x = g x) (y : ℕ) :
    primeDropOp p c s r f y = primeDropOp p c s r g y := by
  unfold primeDropOp
  rw [primeKirchhoffOp_congr_mod hp hfg y, primeChainStepOp_congr_mod hp hfg y]

/-- **Minimal-Polynomial Relation `A^{r + 1} = α_p(s) • A^r` (from `#627`).** -/
theorem primeChainStepOp_iterate_succ_eq_smul {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (f : ℕ → ℝ) (y : ℕ) :
    ((primeChainStepOp p c s r)^[r + 1] f) y =
      primeChainEigenval p s * ((primeChainStepOp p c s r)^[r] f) y := by
  rw [Function.iterate_succ_apply']
  have hrk : (primeTruncKirchhoffOp p c s 1 r)^[r] f =
      fun z => ((primeTruncKirchhoffEigenval p 1 s) ^ r * primeCoprimeMean p r f) *
        primeTruncKirchhoffWeight p c s 1 r z := by
    funext z
    rw [primeTruncKirchhoffOp_iterate_r_eq_rank_one hp hp2 le_rfl hs hc hr f z]; ring
  dsimp only [primeChainStepOp]
  rw [hrk, primeTruncKirchhoffOp_smul,
    primeTruncKirchhoffWeight_fixed hp hp2 le_rfl hs hr hc y,
    ← primeChainEigenval_eq_trunc_one hs]
  ring

/-! ## 3. Exact Two-Sided Finite-Polynomial Resolvent `(I - A)⁻¹` -/

private lemma sum_range_sub_succ (G : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, G k) - (∑ k ∈ Finset.range n, G (k + 1)) = G 0 - G n := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith only [ih]

private lemma sum_range_sub_term (G : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (G k - G (k + 1))) = G 0 - G n := by
  rw [Finset.sum_sub_distrib, sum_range_sub_succ]

lemma primeChainResolventOp_add (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f g : ℕ → ℝ) (y : ℕ) :
    primeChainResolventOp p c s r (fun x => f x + g x) y =
      primeChainResolventOp p c s r f y + primeChainResolventOp p c s r g y := by
  unfold primeChainResolventOp
  simp_rw [primeChainStepOp_iterate_add, Finset.sum_add_distrib]; ring

lemma primeChainResolventOp_smul (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (β : ℝ) (f : ℕ → ℝ) (y : ℕ) :
    primeChainResolventOp p c s r (fun x => β * f x) y =
      β * primeChainResolventOp p c s r f y := by
  unfold primeChainResolventOp
  simp_rw [primeChainStepOp_iterate_smul, ← Finset.mul_sum]; ring

lemma primeChainResolventOp_mod_eq (p : ℕ) (c : ℤ) (s : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (f : ℕ → ℝ) (y : ℕ) :
    primeChainResolventOp p c s r f (y % p ^ r) - f (y % p ^ r) =
      primeChainResolventOp p c s r f y - f y := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hiter_mod : ∀ k : ℕ, 1 ≤ k →
      ((primeChainStepOp p c s (m + 1))^[k] f) (y % p ^ (m + 1)) =
        ((primeChainStepOp p c s (m + 1))^[k] f) y := fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply', primeChainStepOp_mod_eq]
  unfold primeChainResolventOp
  rw [Finset.sum_range_succ', Finset.sum_range_succ', hiter_mod (m + 1) (by omega)]
  have htail : ∑ k ∈ Finset.range m, ((primeChainStepOp p c s (m + 1))^[k + 1] f) (y % p ^ (m + 1)) =
      ∑ k ∈ Finset.range m, ((primeChainStepOp p c s (m + 1))^[k + 1] f) y :=
    Finset.sum_congr rfl fun k _ => hiter_mod (k + 1) (by omega)
  rw [htail]; simp only [Function.iterate_zero_apply]; ring

lemma primeChainResolventOp_mod_eq_of_mod {p : ℕ} {c : ℤ} {s : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {f : ℕ → ℝ} (hf : ∀ x, f (x % p ^ r) = f x) (y : ℕ) :
    primeChainResolventOp p c s r f (y % p ^ r) = primeChainResolventOp p c s r f y := by
  have h := primeChainResolventOp_mod_eq p c s hr f y
  rw [hf y] at h; linarith

/-- **Exact Right-Inverse Identity `(I - A)(R f) = f`.** -/
theorem primeChainResolventOp_right_inv {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (hα : primeChainEigenval p s ≠ 1) (f : ℕ → ℝ) (y : ℕ) :
    primeChainResolventOp p c s r f y -
      primeChainStepOp p c s r (primeChainResolventOp p c s r f) y = f y := by
  have hAR : primeChainStepOp p c s r (primeChainResolventOp p c s r f) y =
      (∑ k ∈ Finset.range r, ((primeChainStepOp p c s r)^[k + 1] f) y) +
        (1 - primeChainEigenval p s)⁻¹ * ((primeChainStepOp p c s r)^[r + 1] f) y := by
    unfold primeChainResolventOp
    rw [primeChainStepOp_add, primeChainStepOp_sum, primeChainStepOp_smul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ =>
        (congrFun (Function.iterate_succ_apply' (primeChainStepOp p c s r) k f) y).symm
    · rw [← Function.iterate_succ_apply' (primeChainStepOp p c s r) r f]
  have htel :
      (∑ k ∈ Finset.range r, ((primeChainStepOp p c s r)^[k] f) y) -
        (∑ k ∈ Finset.range r, ((primeChainStepOp p c s r)^[k + 1] f) y) =
      f y - ((primeChainStepOp p c s r)^[r] f) y := by
    simpa only [Function.iterate_zero_apply] using
      sum_range_sub_succ (fun k => ((primeChainStepOp p c s r)^[k] f) y) r
  have hsucc := primeChainStepOp_iterate_succ_eq_smul hp hp2 hs hr hc f y
  have hne : 1 - primeChainEigenval p s ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [hAR]; unfold primeChainResolventOp
  rw [hsucc]
  have hcoef :
      (1 - primeChainEigenval p s)⁻¹ * ((primeChainStepOp p c s r)^[r] f) y -
        (1 - primeChainEigenval p s)⁻¹ *
          (primeChainEigenval p s * ((primeChainStepOp p c s r)^[r] f) y) =
      ((primeChainStepOp p c s r)^[r] f) y := by
    field_simp [hne]
  linarith only [htel, hcoef]

/-- **Exact Left-Inverse Identity `R((I - A) f) = f`.** -/
theorem primeChainResolventOp_left_inv {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (hα : primeChainEigenval p s ≠ 1) (f : ℕ → ℝ) (y : ℕ) :
    primeChainResolventOp p c s r (fun x => f x - primeChainStepOp p c s r f x) y = f y := by
  have hshift : ∀ k : ℕ,
      ((primeChainStepOp p c s r)^[k] (fun x => f x - primeChainStepOp p c s r f x)) y =
        ((primeChainStepOp p c s r)^[k] f) y - ((primeChainStepOp p c s r)^[k + 1] f) y :=
    fun k => by
      rw [primeChainStepOp_iterate_sub,
        ← congrFun (Function.iterate_succ_apply (primeChainStepOp p c s r) k f) y]
  have htel :
      (∑ k ∈ Finset.range r,
          (((primeChainStepOp p c s r)^[k] f) y - ((primeChainStepOp p c s r)^[k + 1] f) y)) =
      f y - ((primeChainStepOp p c s r)^[r] f) y := by
    simpa only [Function.iterate_zero_apply] using
      sum_range_sub_term (fun k => ((primeChainStepOp p c s r)^[k] f) y) r
  have hsucc := primeChainStepOp_iterate_succ_eq_smul hp hp2 hs hr hc f y
  have hne : 1 - primeChainEigenval p s ≠ 0 := sub_ne_zero.mpr hα.symm
  unfold primeChainResolventOp
  simp_rw [hshift]
  rw [htel, hsucc]
  field_simp [hne]; ring

/-! ## 4. Fibre Factorisation, Projection Commutation, Mean Scaling, & `p ∤ c` Conjugacy -/

theorem primeDropOp_eq_of_primeFibreAvg {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    primeDropOp p c s r f y = primeDropOp p c s r (primeFibreAvg p r f) y := by
  unfold primeDropOp primeChainStepOp
  rw [primeKirchhoffOp_eq_of_primeFibreAvg hp hp2 hr f y,
    primeTruncKirchhoffOp_eq_of_primeFibreAvg hp hp2 hr f y]

theorem primeFibreAvg_primeDropOp_eq {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    primeFibreAvg p r (primeDropOp p c s r f) y =
      primeDropOp p c s (r - 1) (primeFibreAvg p r f) y := by
  unfold primeFibreAvg primeDropOp primeChainStepOp
  rw [Finset.sum_sub_distrib]
  have hk := primeFibreAvg_primeKirchhoffOp_eq (c := c) hp hp2 hs hr f y
  have ha := primeFibreAvg_primeTruncKirchhoffOp_eq (c := c) (s := s) (A := 1) hp hp2 hr f y
  unfold primeFibreAvg at hk ha
  linarith [hk, ha]

lemma primeFibreAvg_primeChainStepOp_iterate {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hr : 2 ≤ r) :
    ∀ k : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      primeFibreAvg p r ((primeChainStepOp p c s r)^[k] f) y =
        ((primeChainStepOp p c s (r - 1))^[k] (primeFibreAvg p r f)) y
  | 0, _, _ => rfl
  | k + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [primeChainStepOp]
      rw [primeFibreAvg_primeTruncKirchhoffOp_eq hp hp2 hr,
        show primeFibreAvg p r ((primeTruncKirchhoffOp p c s 1 r)^[k] f) =
          (primeTruncKirchhoffOp p c s 1 (r - 1))^[k] (primeFibreAvg p r f) from
          funext (primeFibreAvg_primeChainStepOp_iterate hp hp2 hr k f)]

/-- **Exact Projection Commutation `primeFibreAvg p r (R_r f) = R_{r - 1} (primeFibreAvg p r f)`.** -/
theorem primeFibreAvg_primeChainResolventOp_eq {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 2 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (hα : primeChainEigenval p s ≠ 1) (f : ℕ → ℝ) (y : ℕ) :
    primeFibreAvg p r (primeChainResolventOp p c s r f) y =
      primeChainResolventOp p c s (r - 1) (primeFibreAvg p r f) y := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have hne : 1 - primeChainEigenval p s ≠ 0 := sub_ne_zero.mpr hα.symm
  have hfa_add : ∀ g h : ℕ → ℝ, primeFibreAvg p (m + 2) (fun x => g x + h x) y =
      primeFibreAvg p (m + 2) g y + primeFibreAvg p (m + 2) h y := fun g h => by
    unfold primeFibreAvg; rw [← mul_add, ← Finset.sum_add_distrib]
  have hfa_sum : ∀ S : Finset ℕ, ∀ F : ℕ → ℕ → ℝ,
      primeFibreAvg p (m + 2) (fun x => ∑ k ∈ S, F k x) y =
        ∑ k ∈ S, primeFibreAvg p (m + 2) (F k) y := fun S F => by
    unfold primeFibreAvg; rw [Finset.sum_comm, Finset.mul_sum]
  unfold primeChainResolventOp
  rw [hfa_add, hfa_sum, primeFibreAvg_smul]
  simp_rw [primeFibreAvg_primeChainStepOp_iterate hp hp2 hr _ f y]
  simp only [show m + 2 - 1 = m + 1 by omega]
  rw [Finset.sum_range_succ]
  have hsucc := primeChainStepOp_iterate_succ_eq_smul hp hp2 hs (by omega : 1 ≤ m + 1) hc
    (primeFibreAvg p (m + 2) f) y
  rw [hsucc]; field_simp [hne]; ring

private lemma primeCoprimeMean_add (p r : ℕ) (f g : ℕ → ℝ) :
    primeCoprimeMean p r (fun x => f x + g x) =
      primeCoprimeMean p r f + primeCoprimeMean p r g := by
  unfold primeCoprimeMean; rw [Finset.sum_add_distrib, add_div]

private lemma primeCoprimeMean_smul (p r : ℕ) (β : ℝ) (f : ℕ → ℝ) :
    primeCoprimeMean p r (fun x => β * f x) = β * primeCoprimeMean p r f := by
  unfold primeCoprimeMean; rw [← Finset.mul_sum, mul_div_assoc]

private lemma primeCoprimeMean_sum (p r : ℕ) {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℝ) :
    primeCoprimeMean p r (fun x => ∑ k ∈ S, F k x) =
      ∑ k ∈ S, primeCoprimeMean p r (F k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [primeCoprimeMean]
  | @insert a T ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [primeCoprimeMean_add, ih]

/-- **Universal Mean Scaling for `R_{p, r}^{(c)}(s)`.** -/
theorem primeChainResolventOp_preserves_mean_scaled {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (hα : primeChainEigenval p s ≠ 1) (f : ℕ → ℝ) :
    primeCoprimeMean p r (primeChainResolventOp p c s r f) =
      (1 - primeChainEigenval p s)⁻¹ * primeCoprimeMean p r f := by
  have hne : 1 - primeChainEigenval p s ≠ 0 := sub_ne_zero.mpr hα.symm
  have hiter : ∀ k : ℕ, primeCoprimeMean p r ((primeChainStepOp p c s r)^[k] f) =
      (primeChainEigenval p s) ^ k * primeCoprimeMean p r f := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        dsimp only [primeChainStepOp]
        rw [primeTruncKirchhoffOp_preserves_mean_scaled hp hp2 hs hc hr,
          ← primeChainEigenval_eq_trunc_one hs, ih, pow_succ']; ring
  unfold primeChainResolventOp
  rw [primeCoprimeMean_add, primeCoprimeMean_sum, primeCoprimeMean_smul]
  simp_rw [hiter]
  rw [← Finset.sum_mul]
  have hgeom : (∑ k ∈ Finset.range r, (primeChainEigenval p s) ^ k) *
      (1 - primeChainEigenval p s) = 1 - (primeChainEigenval p s) ^ r := by
    have := geom_sum_mul (primeChainEigenval p s) r; linarith only [this]
  have hfac :
      (∑ k ∈ Finset.range r, (primeChainEigenval p s) ^ k) +
        (1 - primeChainEigenval p s)⁻¹ * (primeChainEigenval p s) ^ r =
      (1 - primeChainEigenval p s)⁻¹ := by
    field_simp [hne]; linarith only [hgeom]
  calc (∑ k ∈ Finset.range r, (primeChainEigenval p s) ^ k) * primeCoprimeMean p r f +
        (1 - primeChainEigenval p s)⁻¹ *
          ((primeChainEigenval p s) ^ r * primeCoprimeMean p r f)
      = ((∑ k ∈ Finset.range r, (primeChainEigenval p s) ^ k) +
          (1 - primeChainEigenval p s)⁻¹ * (primeChainEigenval p s) ^ r) *
          primeCoprimeMean p r f := by ring
    _ = (1 - primeChainEigenval p s)⁻¹ * primeCoprimeMean p r f := by rw [hfac]

theorem primeDropOp_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (f : ℕ → ℝ) (y : ℕ) :
    primeDropOp p c s r f (mulModPrimePow p c r y) =
      primeDropOp p 1 s r (fun x => f (mulModPrimePow p c r x)) y := by
  unfold primeDropOp primeChainStepOp
  rw [primeKirchhoffOp_odd_c_conjugacy hp hr hc f y,
    primeTruncKirchhoffOp_odd_c_conjugacy hp hr hc f y]

theorem primeChainResolventOp_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (f : ℕ → ℝ) (y : ℕ) :
    primeChainResolventOp p c s r f (mulModPrimePow p c r y) =
      primeChainResolventOp p 1 s r (fun x => f (mulModPrimePow p c r x)) y := by
  unfold primeChainResolventOp primeChainStepOp
  simp_rw [primeTruncKirchhoffOp_iterate_odd_c_conjugacy hp hr hc _ f y]

end CollatzAnalytic.MacroChainResolventKirchhoffBase

-- APAF Bioinformatics | MacroChainResolventKirchhoffBase.lean | Approved | 2026-12-24
