/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CollatzAnalytic.SyracuseStepAlgebraBase

/-!
# Infinite-Horizon `d`-Periodic Multiplier Step Algebra & Halving-Mod-`d` Contraction

Extends `#625` and `#630` unconditionally (`0` extra axioms, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides):

1. **Direct Single-Exponent Formula (`primeSingleExpOp_eq_sum_lifts`):** Simplifies `#630`'s
   `primeSingleExpOp` for `1 ≤ a` to the explicit `p`-lift average over `(ℤ / p^r ℤ)^×`.
2. **Periodic-Multiplier Operator `primePeriodicStepOp`:** Unifies infinite-horizon
   congruence-class exponent subshifts (`E = {a ≥ 1 : a mod d ∈ S}`) and halving-time
   Fourier twists via arbitrary `d`-periodic weights `ψ (a + d) = ψ a` over period
   `d * ((p - 1) * p ^ r)`.
3. **Rank-`≤ 1` Collapse, Resolvent, & `#625` Consistency:** Proves exact consistency at
   `d = 1, ψ ≡ 1`, closed-form eigenvalue `primePeriodicEigenval`, `r`-step rank-`≤ 1`
   collapse, minimal-polynomial scaling at `r + 1`, odd-`c` conjugacy, and the exact
   two-sided degree-`r` resolvent `primePeriodicResolventOp` whenever `λ ≠ 1`.
4. **Halving-Time Root-of-Unity Contraction (`s = 1`):** Proves via complex geometric
   summation that `λ(cos(a θ))^2 + λ(sin(a θ))^2 = 1 / (5 - 4 cos θ) < 1` for every
   non-trivial `d`-th root of unity (`d ≥ 2`, `1 ≤ k < d`), with exact alternating-parity
   value `λ_{p, 2}(1, (-1)^a) = -1 / 3`.
-/

namespace CollatzAnalytic.PeriodicKirchhoffMultiplierBase

open scoped BigOperators
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase
open CollatzAnalytic.SyracuseStepAlgebraBase

/-! ## 1. Direct Single-Exponent Formula & Period Definitions -/

/-- Explicit `p`-lift formula for `primeSingleExpOp` when `1 ≤ a`. -/
lemma primeSingleExpOp_eq_sum_lifts (p : ℕ) (c : ℤ) (r a : ℕ) (ha : 1 ≤ a)
    (f : ℕ → ℝ) (y : ℕ) :
    primeSingleExpOp p c r a f y =
      (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
        let num : ℤ := (2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c
        if num % (p : ℤ) = 0 ∧ (intModPrimePow p r (num / (p : ℤ))) % p ≠ 0 then
          f (intModPrimePow p r (num / (p : ℤ)))
        else 0 := by
  by_cases hp0 : p = 0
  · subst hp0; simp [primeSingleExpOp]
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  have hIcc : Finset.Icc 1 a = insert a (Finset.Icc 1 (a - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : a ∉ Finset.Icc 1 (a - 1) := by simp only [Finset.mem_Icc]; omega
  unfold primeSingleExpOp primeTruncKirchhoffOp
  dsimp only
  have hdiff : ∀ j : ℕ,
      (∑ b ∈ Finset.Icc 1 a,
        let num : ℤ := (2 : ℤ) ^ b * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c
        if num % (p : ℤ) = 0 ∧ (intModPrimePow p r (num / (p : ℤ))) % p ≠ 0 then
          primeTruncStepWeight p 1 b * f (intModPrimePow p r (num / (p : ℤ)))
        else 0) -
      (∑ b ∈ Finset.Icc 1 (a - 1),
        let num : ℤ := (2 : ℤ) ^ b * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c
        if num % (p : ℤ) = 0 ∧ (intModPrimePow p r (num / (p : ℤ))) % p ≠ 0 then
          primeTruncStepWeight p 1 b * f (intModPrimePow p r (num / (p : ℤ)))
        else 0) =
      (let num : ℤ := (2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c
        if num % (p : ℤ) = 0 ∧ (intModPrimePow p r (num / (p : ℤ))) % p ≠ 0 then
          primeTruncStepWeight p 1 a * f (intModPrimePow p r (num / (p : ℤ)))
        else 0) := fun j => by
    rw [hIcc, Finset.sum_insert hnotmem]; ring
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => hdiff j]
  have hw : ((2 : ℝ) ^ a / (p : ℝ)) * primeTruncStepWeight p 1 a = 1 := by
    unfold primeTruncStepWeight
    have h1 : (p : ℝ) ^ (1 : ℝ) = (p : ℝ) := Real.rpow_one _
    have h2 : (2 : ℝ) ^ (-(1 * (a : ℝ))) = ((2 : ℝ) ^ a)⁻¹ := by
      rw [one_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [h1, h2]; field_simp [hp_ne, show (2 : ℝ) ^ a ≠ 0 by positivity]
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ a / (p : ℝ)) (1 / (p : ℝ)), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  split_ifs
  · rw [← mul_assoc, hw, one_mul]
  · simp

/-- Effective period `d * ((p - 1) * p ^ r)` for a `d`-periodic multiplier at level `r`. -/
def primePeriodicPeriod (p d r : ℕ) : ℕ :=
  d * ((p - 1) * p ^ r)

/-- Step weight `primeStepWeight p s (primePeriodicPeriod p d r) a * ψ a`. -/
noncomputable def primePeriodicWeightFn (p : ℕ) (s : ℝ) (d r : ℕ)
    (ψ : ℕ → ℝ) (a : ℕ) : ℝ :=
  primeStepWeight p s (primePeriodicPeriod p d r) a * ψ a

/-- Infinite-horizon `d`-periodic multiplier Kirchhoff operator on `(ℤ / p^r ℤ)^×`. -/
noncomputable def primePeriodicStepOp (p : ℕ) (c : ℤ) (s : ℝ) (d r : ℕ)
    (ψ : ℕ → ℝ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  primeWeightedStepOp p c (primePeriodicPeriod p d r) r (primePeriodicWeightFn p s d r ψ) f y

/-- Exact closed-form eigenvalue `λ_{p, d}(s, ψ)` of `primePeriodicStepOp`. -/
noncomputable def primePeriodicEigenval (p : ℕ) (s : ℝ) (d : ℕ) (ψ : ℕ → ℝ) : ℝ :=
  ((p : ℝ) ^ (s - 1) / ((2 : ℝ) ^ (s * (d : ℝ)) - 1)) *
    ∑ a ∈ Finset.Icc 1 d, ψ a * (2 : ℝ) ^ (s * ((d - a : ℕ) : ℝ))

/-- Exact finite degree-`r` resolvent `(I - primePeriodicStepOp)⁻¹` when `λ_{p, d}(s, ψ) ≠ 1`. -/
noncomputable def primePeriodicResolventOp (p : ℕ) (c : ℤ) (s : ℝ) (d r : ℕ)
    (ψ : ℕ → ℝ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  (∑ k ∈ Finset.range r, ((primePeriodicStepOp p c s d r ψ)^[k] f) y) +
    (1 - primePeriodicEigenval p s d ψ)⁻¹ * ((primePeriodicStepOp p c s d r ψ)^[r] f) y

/-! ## 2. Exact Consistency with `#625`, Closed-Form Eigenvalue, & Rank-`≤ 1` Collapse -/

/-- At `d = 1` and `ψ ≡ 1`, `primePeriodicStepOp` equals `#625`'s `primeKirchhoffOp` exactly. -/
theorem primePeriodicStepOp_one_const_eq_primeKirchhoffOp (p : ℕ) (c : ℤ) (s : ℝ)
    (r : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    primePeriodicStepOp p c s 1 r (fun _ => 1) f y = primeKirchhoffOp p c s r f y := by
  unfold primePeriodicStepOp primeWeightedStepOp primePeriodicWeightFn primePeriodicPeriod
  simp only [one_mul, mul_one]
  set P : ℕ := (p - 1) * p ^ r
  have hterm : ∀ a ∈ Finset.Icc 1 P,
      primeStepWeight p s P a * primeSingleExpOp p c r a f y =
        (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
          let num : ℤ := (2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c
          if num % (p : ℤ) = 0 ∧ (intModPrimePow p r (num / (p : ℤ))) % p ≠ 0 then
            primeStepWeight p s P a * f (intModPrimePow p r (num / (p : ℤ)))
          else 0 := fun a ha => by
    rw [primeSingleExpOp_eq_sum_lifts p c r a (Finset.mem_Icc.mp ha).1 f y]
    rw [mul_left_comm (primeStepWeight p s P a) (1 / (p : ℝ)), Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only; split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  rfl

/-- Geometric sum folding identity: for any `M ≥ 1`, `d ≥ 1`, `s > 0`, and `a₀ ∈ Icc 1 d`,
summing `primeStepWeight p s (M * d) (a₀ + k * d)` over `k ∈ range M` collapses to period `d`. -/
lemma sum_primeStepWeight_periodic_fold {p M d a₀ : ℕ} (hs : 0 < s)
    (hM : 1 ≤ M) (hd : 1 ≤ d) (ha₀ : a₀ ∈ Finset.Icc 1 d) :
    ∑ k ∈ Finset.range M, primeStepWeight p s (M * d) (a₀ + k * d) =
      (p : ℝ) ^ s * (2 : ℝ) ^ (s * ((d - a₀ : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (d : ℝ)) - 1) := by
  set X : ℝ := (2 : ℝ) ^ (s * (d : ℝ))
  set B : ℝ := (2 : ℝ) ^ (s * ((d - a₀ : ℕ) : ℝ))
  have hX_gt : (1 : ℝ) < X :=
    Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hd))
  have hden1 : X - 1 ≠ 0 := by linarith
  have hdenM : X ^ M - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hX_gt (by omega)))
  have hpowM : (2 : ℝ) ^ (s * ((M * d : ℕ) : ℝ)) = X ^ M := by
    rw [← Real.rpow_natCast X M]; dsimp [X]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; push_cast; ring
  have hterm : ∀ k ∈ Finset.range M,
      primeStepWeight p s (M * d) (a₀ + k * d) =
        ((p : ℝ) ^ s * B / (X ^ M - 1)) * X ^ (M - 1 - k) := fun k hk => by
    have hk_lt : k < M := Finset.mem_range.mp hk
    have ha_m := Finset.mem_Icc.mp ha₀
    have hnat : M * d - (a₀ + k * d) = (d - a₀) + (M - 1 - k) * d := by
      have hk1 : (k + 1) * d ≤ M * d := Nat.mul_le_mul_right d hk_lt
      have hsum : (M - 1 - k) * d + (k + 1) * d = M * d := by rw [← add_mul]; congr 1; omega
      have hkd : (k + 1) * d = d + k * d := by ring
      omega
    have hXk : (2 : ℝ) ^ (s * (((M - 1 - k) * d : ℕ) : ℝ)) = X ^ (M - 1 - k) := by
      rw [← Real.rpow_natCast X (M - 1 - k)]; dsimp [X]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; push_cast; ring
    unfold primeStepWeight
    rw [hpowM, hnat, Nat.cast_add, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2), hXk]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hrev : ∑ k ∈ Finset.range M, X ^ (M - 1 - k) = ∑ i ∈ Finset.range M, X ^ i :=
    Finset.sum_bij (fun k _ => M - 1 - k)
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k₁ h₁ k₂ h₂ heq => by
        have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
      (fun i hi => ⟨M - 1 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ => rfl)
  rw [hrev, (eq_div_iff hden1).mpr (geom_sum_mul X M)]
  field_simp [hden1, hdenM]

/-- Reindex a sum over `Finset.Icc 1 (M * d)` into `(a₀ ∈ Icc 1 d, k ∈ range M)`. -/
lemma sum_Icc_mul_eq_double_sum {α : Type*} [AddCommMonoid α] {M d : ℕ}
    (hd : 1 ≤ d) (F : ℕ → α) :
    ∑ a ∈ Finset.Icc 1 (M * d), F a =
      ∑ a₀ ∈ Finset.Icc 1 d, ∑ k ∈ Finset.range M, F (a₀ + k * d) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun ak _ => ak.1 + ak.2 * d) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a₀, k⟩ hak
    rcases Finset.mem_product.mp hak with ⟨ha₀, hk⟩
    rcases Finset.mem_Icc.mp ha₀ with ⟨h1, h2⟩
    have hk_lt : k < M := Finset.mem_range.mp hk
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    have : (k + 1) * d ≤ M * d := Nat.mul_le_mul_right d hk_lt
    nlinarith
  · rintro ⟨a₁, k₁⟩ h₁ ⟨a₂, k₂⟩ h₂ heq
    rcases (Finset.mem_product.mp h₁).1 |> Finset.mem_Icc.mp with ⟨ha1l, ha1r⟩
    rcases (Finset.mem_product.mp h₂).1 |> Finset.mem_Icc.mp with ⟨ha2l, ha2r⟩
    have hm1 : (a₁ - 1) < d := by omega
    have hm2 : (a₂ - 1) < d := by omega
    have heq' : (a₁ - 1) + k₁ * d = (a₂ - 1) + k₂ * d := by dsimp only at heq; omega
    have hk_eq : k₁ = k₂ := by
      have hq1 := congrArg (· / d) heq'
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hm1, Nat.div_eq_of_lt hm2] at hq1
      simpa using hq1
    subst hk_eq
    have ha_eq : a₁ = a₂ := by omega
    subst ha_eq; rfl
  · intro a ha
    rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
    refine ⟨((a - 1) % d + 1, (a - 1) / d), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have := Nat.mod_lt (a - 1) (by omega : 0 < d); omega
    · refine Finset.mem_range.mpr ?_
      have hlt : a - 1 < M * d := by omega
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr hlt
    · dsimp only
      have hdm := Nat.div_add_mod (a - 1) d
      have : (a - 1) / d * d = d * ((a - 1) / d) := Nat.mul_comm _ _
      omega

/-- Exact closed-form mean eigenvalue of any `d`-periodic weight function `ψ`. -/
theorem primeWeightMean_primePeriodicWeightFn_eq {p d r : ℕ} (hp : Nat.Prime p)
    {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) {ψ : ℕ → ℝ} (hψ : ∀ a, ψ (a + d) = ψ a) :
    primeWeightMean p (primePeriodicPeriod p d r) (primePeriodicWeightFn p s d r ψ) =
      primePeriodicEigenval p s d ψ := by
  have hψk : ∀ a₀ k : ℕ, ψ (a₀ + k * d) = ψ a₀ := fun a₀ k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hψ, ih]
  set M : ℕ := (p - 1) * p ^ r
  have hM : 1 ≤ M := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos r)
  have hper : primePeriodicPeriod p d r = M * d := by
    unfold primePeriodicPeriod; exact Nat.mul_comm d M
  have hps : (1 / (p : ℝ)) * (p : ℝ) ^ s = (p : ℝ) ^ (s - 1) := by
    rw [show (p : ℝ) ^ s = (p : ℝ) * (p : ℝ) ^ (s - 1) by
      calc (p : ℝ) ^ s = (p : ℝ) ^ ((s - 1) + 1) := by ring_nf
        _ = (p : ℝ) ^ (s - 1) * (p : ℝ) ^ (1 : ℝ) := Real.rpow_add (by exact_mod_cast hp.pos) _ _
        _ = (p : ℝ) * (p : ℝ) ^ (s - 1) := by rw [Real.rpow_one]; ring]
    field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.pos.ne']
  unfold primeWeightMean primePeriodicWeightFn primePeriodicEigenval
  rw [hper, sum_Icc_mul_eq_double_sum hd]
  have hinner : ∀ a₀ ∈ Finset.Icc 1 d,
      ∑ k ∈ Finset.range M, primeStepWeight p s (M * d) (a₀ + k * d) * ψ (a₀ + k * d) =
        ψ a₀ * ((p : ℝ) ^ s * (2 : ℝ) ^ (s * ((d - a₀ : ℕ) : ℝ)) /
          ((2 : ℝ) ^ (s * (d : ℝ)) - 1)) := fun a₀ ha₀ => by
    simp_rw [hψk a₀]
    rw [← Finset.sum_mul, sum_primeStepWeight_periodic_fold hs hM hd ha₀, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  rw [← hps]; ring

private lemma primePeriodicStepOp_iter_eq_chain (p : ℕ) (c : ℤ) (s : ℝ) (d r : ℕ)
    (ψ : ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) :
    (primePeriodicStepOp p c s d r ψ)^[k] f =
      primeWeightedChainComp p c r (fun _ => primePeriodicPeriod p d r)
        (fun _ => primePeriodicWeightFn p s d r ψ) k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]; rfl

theorem primePeriodicStepOp_preserves_mean_scaled {p d r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    {ψ : ℕ → ℝ} (hψ : ∀ a, ψ (a + d) = ψ a) (f : ℕ → ℝ) :
    primeCoprimeMean p r (primePeriodicStepOp p c s d r ψ f) =
      primePeriodicEigenval p s d ψ * primeCoprimeMean p r f := by
  unfold primePeriodicStepOp
  rw [primeWeightedStepOp_preserves_mean_scaled hp hp2 hr hc,
    primeWeightMean_primePeriodicWeightFn_eq hp hs hd hψ]

theorem primePeriodicStepOp_odd_c_conjugacy {p d r : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (ψ f : ℕ → ℝ) (y : ℕ) :
    primePeriodicStepOp p c s d r ψ f (mulModPrimePow p c r y) =
      primePeriodicStepOp p 1 s d r ψ (fun x => f (mulModPrimePow p c r x)) y :=
  primeWeightedStepOp_odd_c_conjugacy hp hr hc _ f y

theorem primePeriodicStepOp_iterate_r_eq_rank_le_one {p d r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (ψ f : ℕ → ℝ) (y : ℕ) :
    ((primePeriodicStepOp p c s d r ψ)^[r] f) y =
      ((primePeriodicStepOp p c s d r ψ)^[r] (fun _ => 1) y) * primeCoprimeMean p r f := by
  rw [primePeriodicStepOp_iter_eq_chain, primePeriodicStepOp_iter_eq_chain]
  exact primeWeightedChainComp_r_eq_rank_le_one hp hp2 hc _ _ hr f y

theorem primePeriodicStepOp_iterate_succ_eq_smul {p d r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    {ψ : ℕ → ℝ} (hψ : ∀ a, ψ (a + d) = ψ a) (f : ℕ → ℝ) (y : ℕ) :
    ((primePeriodicStepOp p c s d r ψ)^[r + 1] f) y =
      primePeriodicEigenval p s d ψ * ((primePeriodicStepOp p c s d r ψ)^[r] f) y := by
  rw [Function.iterate_succ_apply, primePeriodicStepOp_iter_eq_chain,
    primePeriodicStepOp_iter_eq_chain]
  unfold primePeriodicStepOp
  rw [primeWeightedChainComp_r_comp_right hp hp2 hr hc,
    primeWeightMean_primePeriodicWeightFn_eq hp hs hd hψ]

/-! ## 3. Exact Degree-`r` Resolvent for Any `d`-Periodic Multiplier (`λ ≠ 1`) -/

private lemma primePeriodicStepOp_sum_apply (p : ℕ) (c : ℤ) (s : ℝ) (d r : ℕ) (ψ : ℕ → ℝ)
    (S : Finset ℕ) (F : ℕ → ℕ → ℝ) (y : ℕ) :
    primePeriodicStepOp p c s d r ψ (fun x => ∑ k ∈ S, F k x) y =
      ∑ k ∈ S, primePeriodicStepOp p c s d r ψ (F k) y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 := primeWeightedStepOp_smul p c (primePeriodicPeriod p d r) r
        (primePeriodicWeightFn p s d r ψ) 0 (fun _ => 0) y
      simpa [primePeriodicStepOp] using h0
  | @insert a T ha ih =>
      simp_rw [Finset.sum_insert ha]
      unfold primePeriodicStepOp at ih ⊢
      rw [primeWeightedStepOp_add, ih]

/-- Right inverse: `(I - T) R f = f` for any `d`-periodic multiplier with `λ ≠ 1`. -/
theorem primePeriodicResolventOp_right_inv {p d r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    {ψ : ℕ → ℝ} (hψ : ∀ a, ψ (a + d) = ψ a)
    (hlam : primePeriodicEigenval p s d ψ ≠ 1) (f : ℕ → ℝ) (y : ℕ) :
    primePeriodicResolventOp p c s d r ψ f y -
      primePeriodicStepOp p c s d r ψ (primePeriodicResolventOp p c s d r ψ f) y = f y := by
  set T := primePeriodicStepOp p c s d r ψ
  set lam := primePeriodicEigenval p s d ψ
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hTR : T (primePeriodicResolventOp p c s d r ψ f) y =
      (∑ k ∈ Finset.range r, (T^[k + 1] f) y) + (1 - lam)⁻¹ * (lam * (T^[r] f) y) := by
    have hfun : primePeriodicResolventOp p c s d r ψ f =
        fun x => (∑ k ∈ Finset.range r, (T^[k] f) x) + (1 - lam)⁻¹ * (T^[r] f) x := rfl
    rw [hfun]
    change primePeriodicStepOp p c s d r ψ
      (fun x => (∑ k ∈ Finset.range r, (T^[k] f) x) + (1 - lam)⁻¹ * (T^[r] f) x) y = _
    rw [show primePeriodicStepOp p c s d r ψ
        (fun x => (∑ k ∈ Finset.range r, (T^[k] f) x) + (1 - lam)⁻¹ * (T^[r] f) x) y =
        primePeriodicStepOp p c s d r ψ (fun x => ∑ k ∈ Finset.range r, (T^[k] f) x) y +
        primePeriodicStepOp p c s d r ψ (fun x => (1 - lam)⁻¹ * (T^[r] f) x) y from
        primeWeightedStepOp_add _ _ _ _ _ _ _ y,
      primePeriodicStepOp_sum_apply,
      show primePeriodicStepOp p c s d r ψ (fun x => (1 - lam)⁻¹ * (T^[r] f) x) y =
        (1 - lam)⁻¹ * primePeriodicStepOp p c s d r ψ (T^[r] f) y from
        primeWeightedStepOp_smul _ _ _ _ _ _ _ y]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ((Function.iterate_succ_apply' T k f |> congrFun) y).symm
    · change (1 - lam)⁻¹ * T (T^[r] f) y = (1 - lam)⁻¹ * (lam * (T^[r] f) y)
      rw [← Function.iterate_succ_apply' T r f,
        primePeriodicStepOp_iterate_succ_eq_smul hp hp2 hs hd hr hc hψ f y]
  have htel : (∑ k ∈ Finset.range r, (T^[k] f) y) - (∑ k ∈ Finset.range r, (T^[k + 1] f) y) =
      f y - (T^[r] f) y := by
    have hsum1 : ∑ k ∈ Finset.range (r + 1), (T^[k] f) y =
        (∑ k ∈ Finset.range r, (T^[k] f) y) + (T^[r] f) y := Finset.sum_range_succ _ r
    have hsum2 : ∑ k ∈ Finset.range (r + 1), (T^[k] f) y =
        f y + ∑ k ∈ Finset.range r, (T^[k + 1] f) y := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    linarith
  rw [hTR]; unfold primePeriodicResolventOp
  change ((∑ k ∈ Finset.range r, (T^[k] f) y) + (1 - lam)⁻¹ * (T^[r] f) y) -
    ((∑ k ∈ Finset.range r, (T^[k + 1] f) y) + (1 - lam)⁻¹ * (lam * (T^[r] f) y)) = f y
  have hfac : (1 - lam)⁻¹ * (T^[r] f) y - (1 - lam)⁻¹ * (lam * (T^[r] f) y) = (T^[r] f) y := by
    field_simp [h1m]
  linarith

/-- Left inverse: `R (I - T) f = f` for any `d`-periodic multiplier with `λ ≠ 1`. -/
theorem primePeriodicResolventOp_left_inv {p d r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    {ψ : ℕ → ℝ} (hψ : ∀ a, ψ (a + d) = ψ a)
    (hlam : primePeriodicEigenval p s d ψ ≠ 1) (f : ℕ → ℝ) (y : ℕ) :
    primePeriodicResolventOp p c s d r ψ
      (fun x => f x - primePeriodicStepOp p c s d r ψ f x) y = f y := by
  set T := primePeriodicStepOp p c s d r ψ
  set lam := primePeriodicEigenval p s d ψ
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hiter_sub : ∀ k : ℕ, ∀ z : ℕ,
      (T^[k] (fun x => f x - T f x)) z = (T^[k] f) z - (T^[k + 1] f) z := fun k => by
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
        intro z
        rw [Function.iterate_succ_apply', show T^[k] (fun x => f x - T f x) =
            fun x => (T^[k] f) x + (-1 : ℝ) * (T^[k + 1] f) x from funext fun x => by
              rw [ih x]; ring]
        change primePeriodicStepOp p c s d r ψ
          (fun x => (T^[k] f) x + (-1 : ℝ) * (T^[k + 1] f) x) z = _
        rw [show primePeriodicStepOp p c s d r ψ
            (fun x => (T^[k] f) x + (-1 : ℝ) * (T^[k + 1] f) x) z =
            T (T^[k] f) z + (-1 : ℝ) * T (T^[k + 1] f) z from by
              change primeWeightedStepOp p c (primePeriodicPeriod p d r) r
                (primePeriodicWeightFn p s d r ψ)
                (fun x => (T^[k] f) x + (-1 : ℝ) * (T^[k + 1] f) x) z =
                primeWeightedStepOp p c (primePeriodicPeriod p d r) r
                  (primePeriodicWeightFn p s d r ψ) (T^[k] f) z +
                (-1 : ℝ) * primeWeightedStepOp p c (primePeriodicPeriod p d r) r
                  (primePeriodicWeightFn p s d r ψ) (T^[k + 1] f) z
              rw [primeWeightedStepOp_add, primeWeightedStepOp_smul],
          ← Function.iterate_succ_apply' T k f,
          ← Function.iterate_succ_apply' T (k + 1) f]
        ring
  unfold primePeriodicResolventOp
  change (∑ k ∈ Finset.range r, (T^[k] (fun x => f x - T f x)) y) +
    (1 - lam)⁻¹ * (T^[r] (fun x => f x - T f x)) y = f y
  rw [Finset.sum_congr rfl fun k _ => hiter_sub k y, Finset.sum_sub_distrib, hiter_sub r y,
    primePeriodicStepOp_iterate_succ_eq_smul hp hp2 hs hd hr hc hψ f y]
  have htel : (∑ k ∈ Finset.range r, (T^[k] f) y) - (∑ k ∈ Finset.range r, (T^[k + 1] f) y) =
      f y - (T^[r] f) y := by
    have hsum1 : ∑ k ∈ Finset.range (r + 1), (T^[k] f) y =
        (∑ k ∈ Finset.range r, (T^[k] f) y) + (T^[r] f) y := Finset.sum_range_succ _ r
    have hsum2 : ∑ k ∈ Finset.range (r + 1), (T^[k] f) y =
        f y + ∑ k ∈ Finset.range r, (T^[k + 1] f) y := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    linarith
  have hfac : (1 - lam)⁻¹ * ((T^[r] f) y - lam * (T^[r] f) y) = (T^[r] f) y := by
    field_simp [h1m]
  linarith

/-! ## 4. Halving-Time Root-of-Unity Contraction (`s = 1`) -/

private lemma complex_weighted_geom_sum (z : ℂ) :
    ∀ d : ℕ, 1 ≤ d →
      (2 - z) * ∑ a ∈ Finset.Icc 1 d, z ^ a * (2 : ℂ) ^ (d - a) =
        z * ((2 : ℂ) ^ d - z ^ d)
  | 0, hd => by omega
  | 1, _ => by rw [Finset.Icc_self, Finset.sum_singleton]; simp; ring
  | d + 2, _ => by
      have hsplit : Finset.Icc 1 (d + 2) = insert (d + 2) (Finset.Icc 1 (d + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : d + 2 ∉ Finset.Icc 1 (d + 1) := by simp
      rw [hsplit, Finset.sum_insert hnm, Nat.sub_self, pow_zero, mul_one]
      have hscale : ∑ a ∈ Finset.Icc 1 (d + 1), z ^ a * (2 : ℂ) ^ (d + 2 - a) =
          2 * ∑ a ∈ Finset.Icc 1 (d + 1), z ^ a * (2 : ℂ) ^ (d + 1 - a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ d + 1 := (Finset.mem_Icc.mp ha).2
        have hsub : d + 2 - a = (d + 1 - a) + 1 := by omega
        rw [hsub, pow_succ]; ring
      rw [hscale, mul_add]
      have ih := complex_weighted_geom_sum z (d + 1) (by omega)
      calc (2 - z) * z ^ (d + 2) + (2 - z) * (2 * ∑ a ∈ Finset.Icc 1 (d + 1), z ^ a * (2 : ℂ) ^ (d + 1 - a))
          = (2 - z) * z ^ (d + 2) + 2 * ((2 - z) * ∑ a ∈ Finset.Icc 1 (d + 1), z ^ a * (2 : ℂ) ^ (d + 1 - a)) := by
              ring
        _ = (2 - z) * z ^ (d + 2) + 2 * (z * ((2 : ℂ) ^ (d + 1) - z ^ (d + 1))) := by rw [ih]
        _ = z * ((2 : ℂ) ^ (d + 2) - z ^ (d + 2)) := by rw [pow_succ (2 : ℂ) (d + 1), pow_succ z (d + 1)]; ring

private lemma trig_unit_pow (θ : ℝ) :
    ∀ n : ℕ, ((⟨Real.cos θ, Real.sin θ⟩ : ℂ) ^ n) =
      ⟨Real.cos ((n : ℝ) * θ), Real.sin ((n : ℝ) * θ)⟩
  | 0 => by apply Complex.ext <;> simp
  | n + 1 => by
      rw [pow_succ, trig_unit_pow θ n]
      apply Complex.ext
      · simp [Complex.mul_re, Nat.cast_add, add_mul, Real.cos_add]
      · simp [Complex.mul_im, Nat.cast_add, add_mul, Real.sin_add]; ring

/-- **Universal Halving-Time Root-of-Unity Contraction (`s = 1`):**
For any `p ≥ 1`, `d ≥ 1`, and non-trivial `d`-th root of unity angle `θ` (`cos(d θ) = 1`,
`sin(d θ) = 0`, `cos θ < 1`),
`λ(cos(a θ))^2 + λ(sin(a θ))^2 = 1 / (5 - 4 cos θ) < 1`. -/
theorem primePeriodicEigenval_unit_circle_normSq {p d : ℕ} (hp : 0 < p) (hd : 1 ≤ d)
    {θ : ℝ} (hcosd : Real.cos ((d : ℝ) * θ) = 1) (hsind : Real.sin ((d : ℝ) * θ) = 0)
    (hlt1 : Real.cos θ < 1) :
    (primePeriodicEigenval p 1 d (fun a => Real.cos ((a : ℝ) * θ))) ^ 2 +
      (primePeriodicEigenval p 1 d (fun a => Real.sin ((a : ℝ) * θ))) ^ 2 =
        1 / (5 - 4 * Real.cos θ) ∧
      1 / (5 - 4 * Real.cos θ) < 1 := by
  set z : ℂ := ⟨Real.cos θ, Real.sin θ⟩
  have hzd : z ^ d = 1 := by
    rw [trig_unit_pow θ d]; apply Complex.ext <;> simp [hcosd, hsind]
  have hdenR_pos : (0 : ℝ) < (2 : ℝ) ^ d - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hdenC_ne : ((2 : ℂ) ^ d - 1) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    have hre2 : ((2 : ℂ) ^ d - 1).re = (2 : ℝ) ^ d - 1 := by
      rw [Complex.sub_re, show (2 : ℂ) ^ d = (((2 : ℝ) ^ d : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re, Complex.one_re]
    rw [hre2] at hr; simp at hr; linarith
  have h2mz_ne : (2 : ℂ) - z ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [z] at hr; linarith
  have hsum_eq : (∑ a ∈ Finset.Icc 1 d, z ^ a * (2 : ℂ) ^ (d - a)) =
      z * ((2 : ℂ) ^ d - 1) / (2 - z) := by
    have h := complex_weighted_geom_sum z d hd
    rw [hzd] at h
    exact (eq_div_iff h2mz_ne).mpr (by rw [mul_comm]; exact h)
  have hlam_eq :
      (⟨primePeriodicEigenval p 1 d (fun a => Real.cos ((a : ℝ) * θ)),
        primePeriodicEigenval p 1 d (fun a => Real.sin ((a : ℝ) * θ))⟩ : ℂ) =
      z / (2 - z) := by
    have hlamC :
        (⟨primePeriodicEigenval p 1 d (fun a => Real.cos ((a : ℝ) * θ)),
          primePeriodicEigenval p 1 d (fun a => Real.sin ((a : ℝ) * θ))⟩ : ℂ) =
        ((1 / ((2 : ℝ) ^ d - 1) : ℝ) : ℂ) *
          ∑ a ∈ Finset.Icc 1 d, z ^ a * (2 : ℂ) ^ (d - a) := by
      unfold primePeriodicEigenval
      have hp0 : (p : ℝ) ^ ((1 : ℝ) - 1) = 1 := by simp
      have h2d : (2 : ℝ) ^ ((1 : ℝ) * (d : ℝ)) = (2 : ℝ) ^ d := by simp
      have hre : (∑ a ∈ Finset.Icc 1 d, z ^ a * (2 : ℂ) ^ (d - a)).re =
          ∑ a ∈ Finset.Icc 1 d, Real.cos ((a : ℝ) * θ) * (2 : ℝ) ^ (d - a) := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [trig_unit_pow θ a, show (2 : ℂ) ^ (d - a) = (((2 : ℝ) ^ (d - a) : ℝ) : ℂ) by
          push_cast; rfl, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have him : (∑ a ∈ Finset.Icc 1 d, z ^ a * (2 : ℂ) ^ (d - a)).im =
          ∑ a ∈ Finset.Icc 1 d, Real.sin ((a : ℝ) * θ) * (2 : ℝ) ^ (d - a) := by
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [trig_unit_pow θ a, show (2 : ℂ) ^ (d - a) = (((2 : ℝ) ^ (d - a) : ℝ) : ℂ) by
          push_cast; rfl, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      apply Complex.ext
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre, hp0, h2d]
        dsimp only
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [one_mul, Real.rpow_natCast]
      · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him, hp0, h2d]
        dsimp only
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [one_mul, Real.rpow_natCast]
    rw [hlamC, hsum_eq]
    push_cast
    field_simp [hdenC_ne, h2mz_ne]
  have hnorm_z : Complex.normSq z = 1 := by
    simp [Complex.normSq_apply, z]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hnorm_2mz : Complex.normSq (2 - z) = 5 - 4 * Real.cos θ := by
    simp [Complex.normSq_apply, z]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have h54_gt : (1 : ℝ) < 5 - 4 * Real.cos θ := by linarith
  constructor
  · have hn := congrArg Complex.normSq hlam_eq
    rw [Complex.normSq_div, hnorm_z, hnorm_2mz] at hn
    simp only [Complex.normSq_apply] at hn
    rw [sq, sq]; exact hn
  · exact (div_lt_one (by linarith)).mpr h54_gt

/-- Specialisation to the `k`-th non-trivial `d`-th root of unity `θ = 2 π k / d`. -/
theorem primePeriodicEigenval_root_of_unity_lt_one {p d k : ℕ} (hp : 0 < p)
    (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hk2 : k < d) :
    let θ : ℝ := 2 * Real.pi * (k : ℝ) / (d : ℝ)
    (primePeriodicEigenval p 1 d (fun a => Real.cos ((a : ℝ) * θ))) ^ 2 +
      (primePeriodicEigenval p 1 d (fun a => Real.sin ((a : ℝ) * θ))) ^ 2 =
        1 / (5 - 4 * Real.cos θ) ∧
      1 / (5 - 4 * Real.cos θ) < 1 := by
  intro θ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_theta : (d : ℝ) * θ = (k : ℝ) * (2 * Real.pi) := by
    dsimp [θ]; field_simp [hd_pos.ne']
  have hcosd : Real.cos ((d : ℝ) * θ) = 1 := by rw [hd_theta, Real.cos_nat_mul_two_pi]
  have hsind : Real.sin ((d : ℝ) * θ) = 0 := by
    rw [hd_theta, show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hθ_pos : 0 < θ := by
    dsimp [θ]; exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hk1)) hd_pos
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp [θ]
    have hkd : (k : ℝ) < (d : ℝ) := by exact_mod_cast hk2
    rw [div_lt_iff₀ hd_pos]; nlinarith [Real.pi_pos]
  have hlt1 : Real.cos θ < 1 := by
    by_cases hpi : θ ≤ Real.pi
    · have := Real.strictAntiOn_cos (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
        ⟨hθ_pos.le, hpi⟩ hθ_pos
      simpa using this
    · have h2 : 0 < 2 * Real.pi - θ := by linarith
      have h2le : 2 * Real.pi - θ ≤ Real.pi := by linarith
      have := Real.strictAntiOn_cos (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
        ⟨h2.le, h2le⟩ h2
      rw [Real.cos_two_pi_sub, Real.cos_zero] at this
      exact this
  exact primePeriodicEigenval_unit_circle_normSq hp (by omega) hcosd hsind hlt1

/-- Exact alternating-parity eigenvalue `λ_{p, 2}(1, (-1)^a) = -1 / 3` (`|λ|^2 = 1 / 9`). -/
theorem primePeriodicEigenval_alt_d2_eq {p : ℕ} (_hp : 0 < p) :
    primePeriodicEigenval p 1 2 (fun a => (-1 : ℝ) ^ a) = -1 / 3 := by
  unfold primePeriodicEigenval
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc]; norm_num

end CollatzAnalytic.PeriodicKirchhoffMultiplierBase

-- APAF Bioinformatics | PeriodicKirchhoffMultiplierBase.lean | Approved | 2026-12-24
