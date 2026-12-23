/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
import CollatzAnalytic.GeneralPrimeKirchhoffSlopeDichotomyBase

/-!
# General Odd-Prime Kirchhoff Operator: Universal Rank-`1` Nilpotency, Dead Cosets, & Slope Dichotomy (`#625`)

Completes Track A2 unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides):

1. **`primeKirchhoffOp_one_pos_one_formula` & `primeKirchhoffOp_iterate_r_eq_rank_one`:**
   For **every** odd prime `p ≥ 3`, every `s > 0`, every `r ≥ 1`, and every `c : ℤ` with `p ∤ c`,
   `(K_{p, r}^{(c)}(s))^[r]` collapses to rank `1` with unique non-zero eigenvalue
   `λ_p(s) = p^(s - 1) / (2^s - 1)` and exact `p ∤ c` conjugacy.
2. **`primeKirchhoffWeight_positivity_vs_dead_cosets`:**
   At `r = 1`, `ord_p(2) = p - 1` governs strict positivity vs. dead cosets:
   for `p = 3` and `p = 5`, every reduced class is strictly positive; for `p = 7` (`ord_7(2) = 3`),
   the coset `{3, 5, 6}` vanishes identically while `{1, 2, 4}` is strictly positive.
3. **`prime_critical_slope_dichotomy` & `five_x_second_root_bracket`:**
   Explains algebraically via `v_p(s) = (2^s - 1) / p^(s - 1) - 1` (`v_p'(1) = log(4 / p)`) why
   `p = 3` satisfies `λ_3(s) > 1` on `(0, 1)`, `λ_3(s) < 1` on `(1, 2)`, and `λ_3(s) > 1` on `(2, ∞)`,
   whereas **every** odd prime `p ≥ 5` has a unique second root `s_*(p) ∈ (0, 1)` with `λ_p(s) < 1`
   on `(s_*(p), 1)` (with explicit `s_*(5) ∈ (1/2, 2/3)`).
4. **Principal Declaration `#625`:**
   `general_prime_kirchhoff_universal_nilpotency_dead_cosets_and_slope_dichotomy_core`.
-/

namespace CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore

open scoped BigOperators
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeKirchhoffSlopeDichotomyBase

/-! ## 1. Universal `r = 1` Rank-`1` Formula & Dead-Coset Theorem -/

lemma two_zmod_unit_order_pos_dvd {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2
      ((Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr hp2.symm)
    1 ≤ orderOf u2 ∧ orderOf u2 ∣ p - 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro u2
  have hpos : 0 < orderOf u2 := orderOf_pos u2
  have hdvd : orderOf u2 ∣ p - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by rw [ZMod.card_units]
    rw [← hcard]; exact pow_card_eq_one
  exact ⟨hpos, hdvd⟩

private lemma two_pow_period_sum_collapse {p d a₀ : ℕ} (hp : Nat.Prime p) (hs : 0 < s)
    (hd_pos : 1 ≤ d) (hd_dvd : d ∣ p - 1) (ha₀ : a₀ ∈ Finset.Icc 1 d) :
    ∑ k ∈ Finset.range ((p - 1) * p / d),
      primeStepWeight p s ((p - 1) * p) (a₀ + k * d) =
    (p : ℝ) ^ s * (2 : ℝ) ^ (s * ((d - a₀ : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (d : ℝ)) - 1) := by
  set M : ℕ := (p - 1) * p / d
  have hM_eq : M * d = (p - 1) * p := Nat.div_mul_cancel (dvd_mul_of_dvd_left hd_dvd p)
  set X : ℝ := (2 : ℝ) ^ (s * (d : ℝ))
  set B : ℝ := (2 : ℝ) ^ (s * ((d - a₀ : ℕ) : ℝ))
  have hX_gt : (1 : ℝ) < X :=
    Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hd_pos))
  have hden1 : X - 1 ≠ 0 := by linarith
  have hM_pos : 0 < M := by
    have : 0 < (p - 1) * p := Nat.mul_pos (by have := hp.two_le; omega) hp.pos
    exact Nat.pos_of_mul_pos_right (by rwa [hM_eq])
  have hdenM : X ^ M - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hX_gt hM_pos.ne'))
  have hpowM : (2 : ℝ) ^ (s * (((p - 1) * p : ℕ) : ℝ)) = X ^ M := by
    rw [← hM_eq, ← Real.rpow_natCast X M]; dsimp [X]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; push_cast; ring
  have hterm : ∀ k ∈ Finset.range M,
      primeStepWeight p s ((p - 1) * p) (a₀ + k * d) =
        ((p : ℝ) ^ s * B / (X ^ M - 1)) * X ^ (M - 1 - k) := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    have ha_m := Finset.mem_Icc.mp ha₀
    have hnat : (p - 1) * p - (a₀ + k * d) = (d - a₀) + (M - 1 - k) * d := by
      rw [← hM_eq]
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

/-- Multiplicative order of `2` in `(ZMod p)ˣ` for an odd prime `p`. -/
noncomputable def twoPowOrder (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) : ℕ :=
  orderOf (ZMod.unitOfCoprime 2
    ((Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr hp2.symm))

/-- Exact `r = 1` coset weight supported on the cyclic subgroup generated by `2` in `(ZMod p)ˣ`. -/
noncomputable def primeCosetWeight (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (s : ℝ) (y : ℕ) : ℝ :=
  @dite ℝ
    (y % p ≠ 0 ∧ ∃ a₀ ∈ Finset.Icc 1 (twoPowOrder p hp hp2), (2 : ZMod p) ^ a₀ * (y : ZMod p) = 1)
    (Classical.propDecidable _)
    (fun h =>
      (2 : ℝ) ^ (s * ((twoPowOrder p hp hp2 - Classical.choose h.2 : ℕ) : ℝ)) /
        ((2 : ℝ) ^ (s * (twoPowOrder p hp hp2 : ℝ)) - 1))
    (fun _ => 0)

/-- **Universal `r = 1` Rank-`1` Formula & Coset Support (`∀` odd prime `p`, `s > 0`).** -/
theorem primeKirchhoffOp_one_pos_one_formula {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {s : ℝ} (hs : 0 < s) (f : ℕ → ℝ) (y : ℕ) :
    primeKirchhoffOp p 1 s 1 f y =
      ((p : ℝ) ^ (s - 1) * (p - 1 : ℝ) * primeCosetWeight p hp hp2 s y) *
        primeCoprimeMean p 1 f := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2
    ((Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr hp2.symm)
  let d : ℕ := twoPowOrder p hp hp2
  have hord := two_zmod_unit_order_pos_dvd hp hp2
  have hd_pos : 1 ≤ d := hord.1
  have hpowd : u2 ^ d = 1 := pow_orderOf_eq_one u2
  have hd_dvd : d ∣ p - 1 := hord.2
  have h3p_sum : (p : ℝ) ^ s = (p : ℝ) * (p : ℝ) ^ (s - 1) := by
    calc (p : ℝ) ^ s = (p : ℝ) ^ ((s - 1) + 1) := by ring_nf
      _ = (p : ℝ) ^ (s - 1) * (p : ℝ) ^ (1 : ℝ) := Real.rpow_add (by exact_mod_cast hp.pos) _ _
      _ = (p : ℝ) * (p : ℝ) ^ (s - 1) := by rw [Real.rpow_one]; ring
  have hmean_eq : ∑ x ∈ primeCoprimeClasses p 1, f x = (p - 1 : ℝ) * primeCoprimeMean p 1 f := by
    unfold primeCoprimeMean
    have hcard : ((primeCoprimeClasses p 1).card : ℝ) = (p - 1 : ℝ) := by
      rw [primeCoprimeClasses_card hp le_rfl]; simp
      rw [Nat.cast_sub hp.pos]; push_cast; ring
    have hne : (p - 1 : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    rw [hcard]; field_simp [hne]
  have hinner_j : ∀ a : ℕ, ((2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1) % (p : ℤ) = 0 →
      ∑ j ∈ Finset.range p,
        (if intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)) % p ≠ 0
         then f (intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)))
         else 0) = (p - 1 : ℝ) * primeCoprimeMean p 1 f := by
    intro a hdiv0
    set num₀ : ℤ := (2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1
    have h2ne : ((2 : ℤ) ^ a) % (p : ℤ) ≠ 0 := by
      intro h0
      have h2d : p ∣ 2 := hp.dvd_of_dvd_pow (by exact_mod_cast Int.dvd_of_emod_eq_zero h0)
      rcases Nat.prime_two.eq_one_or_self_of_dvd p h2d with h1 | h2'
      · exact hp.ne_one h1
      · exact hp2 h2'
    have hstep : ∀ j : ℕ,
        (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)) =
          num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a := fun j => by
      have : (2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1 =
          num₀ + (p : ℤ) * ((j : ℤ) * (2 : ℤ) ^ a) := by dsimp [num₀]; ring
      rw [this, Int.add_mul_ediv_left _ _ (by exact_mod_cast hp.pos.ne')]
    have hmod_eq : ∀ j : ℕ,
        intModPrimePow p 1 (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a) =
          ((num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a) % (p : ℤ)).toNat := fun j => by
      unfold intModPrimePow; simp
    simp_rw [hstep, hmod_eq]
    have hsum_k := sum_range_prime_affine_bij hp h2ne (num₀ / (p : ℤ))
      (fun k => if k % p ≠ 0 then f k else 0)
    rw [hsum_k]
    have hf_eq : ∑ k ∈ Finset.range p, (if k % p ≠ 0 then f k else 0) =
        ∑ x ∈ primeCoprimeClasses p 1, f x := by
      rw [← Finset.sum_filter]; congr 1; unfold primeCoprimeClasses; rw [pow_one]
    rw [hf_eq, hmean_eq]
  have hcond_a : ∀ a : ℕ,
      ((2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1) % (p : ℤ) = 0 ↔
        (2 : ZMod p) ^ a * (y : ZMod p) = 1 := fun a => by
    have hiff := ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1) p
    rw [← Int.dvd_iff_emod_eq_zero, ← hiff]
    push_cast
    rw [sub_eq_zero]
  unfold primeKirchhoffOp; dsimp only; simp only [pow_one]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hrewrite : ∑ a ∈ Finset.Icc 1 ((p - 1) * p),
      (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
        (if ((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) % (p : ℤ) = 0 ∧
            intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)) % p ≠ 0
         then primeStepWeight p s ((p - 1) * p) a *
              f (intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)))
         else 0) =
      ((1 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 ((p - 1) * p),
        if (2 : ZMod p) ^ a * (y : ZMod p) = 1 then primeStepWeight p s ((p - 1) * p) a else 0) *
      ((p - 1 : ℝ) * primeCoprimeMean p 1 f) := by
    rw [← Finset.mul_sum, mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    have hmodj : ∀ j : ℕ, ((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) % (p : ℤ) =
        ((2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1) % (p : ℤ) := fun j => by
      have : (2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1 =
          ((2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1) + ((j : ℤ) * (2 : ℤ) ^ a) * (p : ℤ) := by ring
      rw [this, Int.add_mul_emod_self_right]
    simp_rw [hmodj]
    by_cases ha : (2 : ZMod p) ^ a * (y : ZMod p) = 1
    · have ha0 : ((2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1) % (p : ℤ) = 0 := (hcond_a a).mpr ha
      rw [ite_eq_left ha]
      have hterm : ∑ j ∈ Finset.range p,
          (if ((2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1) % (p : ℤ) = 0 ∧
              intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)) % p ≠ 0
           then primeStepWeight p s ((p - 1) * p) a *
                f (intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)))
           else 0) =
          primeStepWeight p s ((p - 1) * p) a *
            ∑ j ∈ Finset.range p,
              (if intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)) % p ≠ 0
               then f (intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)))
               else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha0]; simp only [true_and]
        by_cases hc' : intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)) % p ≠ 0
        · simp
        · simp
      rw [hterm, hinner_j a ha0]
    · have hna0 : ((2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1) % (p : ℤ) ≠ 0 := fun h => ha ((hcond_a a).mp h)
      rw [ite_eq_right ha, zero_mul]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => hna0 h.1)
  rw [hrewrite]
  unfold primeCosetWeight
  by_cases hy_live : y % p ≠ 0 ∧ ∃ a₀ ∈ Finset.Icc 1 d, (2 : ZMod p) ^ a₀ * (y : ZMod p) = 1
  · rw [dite_eq_left hy_live]
    set a₀ := Classical.choose hy_live.2
    have ha₀_m : a₀ ∈ Finset.Icc 1 d := (Classical.choose_spec hy_live.2).1
    have ha₀_eq : (2 : ZMod p) ^ a₀ * (y : ZMod p) = 1 := (Classical.choose_spec hy_live.2).2
    have huniq : ∀ a : ℕ, (2 : ZMod p) ^ a * (y : ZMod p) = 1 ↔ a % d = a₀ % d := fun a => by
      have hu : ∀ n : ℕ, (2 : ZMod p) ^ n = ((u2 ^ n : (ZMod p)ˣ) : ZMod p) := fun n => by
        simp [u2]
      have hy_ne : (y : ZMod p) ≠ 0 := fun h =>
        hy_live.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff y p).mp h))
      constructor
      · intro ha
        have hpow_eq : (u2 ^ a : (ZMod p)ˣ) = u2 ^ a₀ := Units.ext (by
          rw [← hu a, ← hu a₀]; exact mul_right_cancel₀ hy_ne (ha.trans ha₀_eq.symm))
        have hmod : a ≡ a₀ [MOD d] := by
          have : a ≡ a₀ [MOD orderOf u2] := pow_eq_pow_iff_modEq.mp hpow_eq
          exact this
        exact hmod
      · intro hmod
        have hpow_eq : (u2 ^ a : (ZMod p)ˣ) = u2 ^ a₀ := pow_eq_pow_iff_modEq.mpr hmod
        have : (2 : ZMod p) ^ a = (2 : ZMod p) ^ a₀ := by rw [hu a, hu a₀, hpow_eq]
        rw [this, ha₀_eq]
    set M : ℕ := (p - 1) * p / d
    have hM_eq : M * d = (p - 1) * p := Nat.div_mul_cancel (dvd_mul_of_dvd_left hd_dvd p)
    have hsum_filter : ∑ a ∈ Finset.Icc 1 ((p - 1) * p),
        (if (2 : ZMod p) ^ a * (y : ZMod p) = 1 then primeStepWeight p s ((p - 1) * p) a else 0) =
        ∑ k ∈ Finset.range M, primeStepWeight p s ((p - 1) * p) (a₀ + k * d) := by
      rw [← Finset.sum_filter]; symm
      refine Finset.sum_bij (fun k _ => a₀ + k * d) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk
        have ha_m := Finset.mem_Icc.mp ha₀_m
        have hk_lt : k < M := Finset.mem_range.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, (huniq _).mpr (Nat.add_mul_mod_self_right a₀ k d)⟩
        rw [← hM_eq]
        have : (k + 1) * d ≤ M * d := Nat.mul_le_mul_right d hk_lt
        nlinarith [ha_m.2]
      · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_right hd_pos (Nat.add_left_cancel heq)
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haI, haeq⟩
        have ha_m := Finset.mem_Icc.mp haI
        have ha0_m := Finset.mem_Icc.mp ha₀_m
        have hmd := (huniq a).mp haeq
        have hdiff : ∃ k : ℕ, a = a₀ + k * d := by
          by_cases hge : a₀ ≤ a
          · have hdv : d ∣ a - a₀ := (Nat.modEq_iff_dvd' hge).mp (by
              change a₀ % d = a % d; exact hmd.symm)
            obtain ⟨k, hk⟩ := hdv; exact ⟨k, by rw [Nat.mul_comm]; omega⟩
          · have hlt : a < a₀ := by omega
            have h1 : a % d = a := Nat.mod_eq_of_lt (by omega)
            by_cases hsd : a₀ = d
            · rw [hsd, Nat.mod_self] at hmd; omega
            · rw [h1, Nat.mod_eq_of_lt (by omega : a₀ < d)] at hmd; omega
        obtain ⟨k, hk⟩ := hdiff
        have hk_lt : k < M := by
          by_contra hge
          have : M * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
          omega
        exact ⟨k, Finset.mem_range.mpr hk_lt, hk.symm⟩
    rw [hsum_filter, two_pow_period_sum_collapse hp hs hd_pos hd_dvd ha₀_m, h3p_sum]
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    dsimp only [d]; field_simp [hp_ne]
  · rw [dite_eq_right hy_live]
    have hzero : ∀ a ∈ Finset.Icc 1 ((p - 1) * p),
        (if (2 : ZMod p) ^ a * (y : ZMod p) = 1 then primeStepWeight p s ((p - 1) * p) a else 0) = 0 := by
      intro a haI
      have ha_ge : 1 ≤ a := (Finset.mem_Icc.mp haI).1
      refine ite_eq_right fun ha => hy_live ?_
      have hy_nd : y % p ≠ 0 := fun h0 => by
        have : (y : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff y p).mpr (Nat.dvd_of_mod_eq_zero h0)
        rw [this, mul_zero] at ha; exact zero_ne_one ha
      refine ⟨hy_nd, ?_⟩
      let a₀ := (a - 1) % d + 1
      have ha₀_m : a₀ ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt (a - 1) hd_pos; omega⟩
      have hu : ∀ n : ℕ, (2 : ZMod p) ^ n = ((u2 ^ n : (ZMod p)ˣ) : ZMod p) := fun n => by simp [u2]
      have hpow : (u2 ^ a₀ : (ZMod p)ˣ) = u2 ^ a := pow_eq_pow_iff_modEq.mpr (by
        have hdm := Nat.div_add_mod (a - 1) d
        change a₀ % d = a % d; dsimp [a₀]
        have heq : a = ((a - 1) % d + 1) + ((a - 1) / d) * d := by rw [Nat.mul_comm]; omega
        conv_rhs => rw [heq]
        exact (Nat.add_mul_mod_self_right _ _ _).symm)
      refine ⟨a₀, ha₀_m, ?_⟩
      rw [hu a₀, hpow, ← hu a, ha]
    rw [Finset.sum_eq_zero hzero]; ring

lemma primeKirchhoffWeight_one_pos_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {s : ℝ} (hs : 0 < s) (y : ℕ) :
    primeKirchhoffWeight p 1 s 1 y =
      ((p - 1 : ℝ) * ((2 : ℝ) ^ s - 1)) * primeCosetWeight p hp hp2 s y := by
  have hmean1 : primeCoprimeMean p 1 (fun _ => (1 : ℝ)) = 1 := by
    unfold primeCoprimeMean
    have hne : ((primeCoprimeClasses p 1).card : ℝ) ≠ 0 := by
      rw [primeCoprimeClasses_card hp le_rfl]; simp only [Nat.sub_self, pow_zero, mul_one]
      exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
    simp [Finset.sum_const, nsmul_eq_mul, hne]
  have hp3 : (p : ℝ) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _).ne'
  have h2s : (2 : ℝ) ^ s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)).ne'
  unfold primeKirchhoffWeight primeKirchhoffEigenval
  simp only [Function.iterate_one, pow_one]
  rw [primeKirchhoffOp_one_pos_one_formula hp hp2 hs (fun _ => 1) y, hmean1, mul_one]
  field_simp [hp3, h2s]

/-! ## 2. Universal `r`-Step Rank-`1` Nilpotency & Spectrum -/

private lemma primeCoprimeMean_primeKirchhoffOp_one_pos {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {s : ℝ} (hs : 0 < s) (f : ℕ → ℝ) :
    primeCoprimeMean p 1 (primeKirchhoffOp p 1 s 1 f) =
      primeKirchhoffEigenval p s * primeCoprimeMean p 1 f := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2
    ((Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr hp2.symm)
  let d : ℕ := twoPowOrder p hp hp2
  have hord := two_zmod_unit_order_pos_dvd hp hp2
  have hd_pos : 1 ≤ d := hord.1
  have hpowd : u2 ^ d = 1 := pow_orderOf_eq_one u2
  let g : ℕ → ℝ := primeCosetWeight p hp hp2 s
  have hsum_g : ∑ y ∈ primeCoprimeClasses p 1, g y = 1 / ((2 : ℝ) ^ s - 1) := by
    have hfilt : ∑ y ∈ primeCoprimeClasses p 1, g y =
        ∑ a₀ ∈ Finset.Icc 1 d, (2 : ℝ) ^ (s * ((d - a₀ : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (d : ℝ)) - 1) := by
      rw [show ∑ y ∈ primeCoprimeClasses p 1, g y =
        ∑ y ∈ @Finset.filter ℕ (fun y =>
          y % p ≠ 0 ∧ ∃ a₀ ∈ Finset.Icc 1 d, (2 : ZMod p) ^ a₀ * (y : ZMod p) = 1)
          (Classical.decPred _) (primeCoprimeClasses p 1), g y by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => by
          dsimp [g]; unfold primeCosetWeight
          by_cases h : y % p ≠ 0 ∧ ∃ a₀ ∈ Finset.Icc 1 d, (2 : ZMod p) ^ a₀ * (y : ZMod p) = 1
          · rw [ite_eq_left h, dite_eq_left h]
          · rw [ite_eq_right h, dite_eq_right h]]
      symm
      refine Finset.sum_bij (fun a₀ _ => (((u2 ^ (d - a₀) : (ZMod p)ˣ) : ZMod p)).val) ?_ ?_ ?_ ?_
      · intro a₀ ha₀
        have ha_m := Finset.mem_Icc.mp ha₀
        set yz : ZMod p := ((u2 ^ (d - a₀) : (ZMod p)ˣ) : ZMod p)
        have hy_ne : yz ≠ 0 := Units.ne_zero _
        have hval_lt : yz.val < p := ZMod.val_lt yz
        have hval_nd : yz.val % p ≠ 0 := by
          rw [Nat.mod_eq_of_lt hval_lt]
          exact fun h0 => hy_ne (by rw [← ZMod.natCast_zmod_val yz, h0]; simp)
        have heq1 : (2 : ZMod p) ^ a₀ * (yz.val : ZMod p) = 1 := by
          rw [ZMod.natCast_zmod_val]
          have : (2 : ZMod p) ^ a₀ * ((u2 ^ (d - a₀) : (ZMod p)ˣ) : ZMod p) =
              ((u2 ^ a₀ * u2 ^ (d - a₀) : (ZMod p)ˣ) : ZMod p) := by simp [u2]
          rw [this, ← pow_add, show a₀ + (d - a₀) = d by omega, hpowd]; rfl
        exact @Finset.mem_filter _ _ (Classical.decPred _) |>.mpr
          ⟨mem_primeCoprimeClasses_iff.mpr ⟨by rwa [pow_one], hval_nd⟩, hval_nd, a₀, ha₀, heq1⟩
      · intro a₁ h₁ a₂ h₂ heq
        have h1m := Finset.mem_Icc.mp h₁; have h2m := Finset.mem_Icc.mp h₂
        have hz : ((u2 ^ (d - a₁) : (ZMod p)ˣ) : ZMod p) = ((u2 ^ (d - a₂) : (ZMod p)ˣ) : ZMod p) := by
          rw [← ZMod.natCast_zmod_val ((u2 ^ (d - a₁) : (ZMod p)ˣ) : ZMod p),
            ← ZMod.natCast_zmod_val ((u2 ^ (d - a₂) : (ZMod p)ˣ) : ZMod p), heq]
        have hmd : d - a₁ ≡ d - a₂ [MOD d] := pow_eq_pow_iff_modEq.mp (Units.ext hz)
        change (d - a₁) % d = (d - a₂) % d at hmd
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmd; omega
      · intro y hy
        rcases (@Finset.mem_filter _ _ (Classical.decPred _) |>.mp hy) with ⟨hyc, hylive⟩
        obtain ⟨a₀, ha₀, heq⟩ := hylive.2
        have ha_m := Finset.mem_Icc.mp ha₀
        refine ⟨a₀, ha₀, ?_⟩
        have hy_lt : y < p := by simpa [pow_one] using (mem_primeCoprimeClasses_iff.mp hyc).1
        have hz : ((u2 ^ (d - a₀) : (ZMod p)ˣ) : ZMod p) = (y : ZMod p) := by
          have : (2 : ZMod p) ^ a₀ * ((u2 ^ (d - a₀) : (ZMod p)ˣ) : ZMod p) = 1 := by
            have := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p))
              (show u2 ^ a₀ * u2 ^ (d - a₀) = 1 by rw [← pow_add, show a₀ + (d - a₀) = d by omega, hpowd])
            simpa [u2] using this
          have h2ne : (2 : ZMod p) ^ a₀ ≠ 0 := pow_ne_zero _ (by
            intro h0; exact hp2 (by
              have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
              rcases Nat.prime_two.eq_one_or_self_of_dvd p this with h1 | h2'
              · exact absurd h1 hp.ne_one
              · exact h2'))
          exact mul_left_cancel₀ h2ne (this.trans heq.symm)
        rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt hy_lt]
      · intro a₀ ha₀
        have ha_m := Finset.mem_Icc.mp ha₀
        set yz : ZMod p := ((u2 ^ (d - a₀) : (ZMod p)ˣ) : ZMod p)
        have hval_lt : yz.val < p := ZMod.val_lt yz
        have hval_nd : yz.val % p ≠ 0 := by
          rw [Nat.mod_eq_of_lt hval_lt]
          exact fun h0 => Units.ne_zero (u2 ^ (d - a₀)) (by
            have hcast : (yz.val : ZMod p) = 0 := by rw [h0]; simp
            rwa [ZMod.natCast_zmod_val] at hcast)
        have heq1 : (2 : ZMod p) ^ a₀ * (yz.val : ZMod p) = 1 := by
          rw [ZMod.natCast_zmod_val]
          have hmul : (2 : ZMod p) ^ a₀ * yz =
              ((u2 ^ a₀ * u2 ^ (d - a₀) : (ZMod p)ˣ) : ZMod p) := by simp [u2, yz]
          rw [hmul, ← pow_add, show a₀ + (d - a₀) = d by omega, hpowd]; rfl
        have hlive : yz.val % p ≠ 0 ∧ ∃ a ∈ Finset.Icc 1 d, (2 : ZMod p) ^ a * (yz.val : ZMod p) = 1 :=
          ⟨hval_nd, a₀, ha₀, heq1⟩
        dsimp [g]; unfold primeCosetWeight; rw [dite_eq_left hlive]
        set a₁ := Classical.choose hlive.2
        have h1m := Finset.mem_Icc.mp (Classical.choose_spec hlive.2).1
        have h1eq := (Classical.choose_spec hlive.2).2
        have ha_eq : a₁ = a₀ := by
          have hy_ne : (yz.val : ZMod p) ≠ 0 := by rw [ZMod.natCast_zmod_val]; exact Units.ne_zero _
          have hp_eq : (u2 ^ a₁ : (ZMod p)ˣ) = u2 ^ a₀ := Units.ext (by
            have : (2 : ZMod p) ^ a₁ = (2 : ZMod p) ^ a₀ := mul_right_cancel₀ hy_ne (h1eq.trans heq1.symm)
            simpa [u2] using this)
          have hmd : a₁ % d = a₀ % d := pow_eq_pow_iff_modEq.mp hp_eq
          by_cases h1d : a₁ = d
          · rw [h1d, Nat.mod_self] at hmd
            by_cases h0d : a₀ = d
            · rw [h1d, h0d]
            · rw [Nat.mod_eq_of_lt (by omega : a₀ < d)] at hmd; omega
          · by_cases h0d : a₀ = d
            · rw [h0d, Nat.mod_self, Nat.mod_eq_of_lt (by omega : a₁ < d)] at hmd; omega
            · rw [Nat.mod_eq_of_lt (by omega : a₁ < d), Nat.mod_eq_of_lt (by omega : a₀ < d)] at hmd
              exact hmd
        rw [ha_eq]
    rw [hfilt]
    set t : ℝ := (2 : ℝ) ^ s
    have ht_gt : (1 : ℝ) < t := Real.one_lt_rpow (by norm_num) hs
    have htm1 : t - 1 ≠ 0 := by linarith
    have htd : t ^ d - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ ht_gt (by omega)))
    have hpow : ∀ m : ℕ, (2 : ℝ) ^ (s * (m : ℝ)) = t ^ m := fun m => by
      dsimp [t]; rw [← Real.rpow_natCast ((2 : ℝ) ^ s) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [hpow, ← Finset.sum_div]
    have hrev : ∑ a₀ ∈ Finset.Icc 1 d, t ^ (d - a₀) = ∑ i ∈ Finset.range d, t ^ i :=
      Finset.sum_bij (fun a₀ _ => d - a₀)
        (fun a₀ ha₀ => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ha₀; omega))
        (fun a₁ h₁ a₂ h₂ heq => by
          have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
        (fun i hi => ⟨d - i, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega),
          by have := Finset.mem_range.mp hi; omega⟩)
        (fun _ _ => rfl)
    rw [hrev, (eq_div_iff htm1).mpr (geom_sum_mul t d)]
    field_simp [htm1, htd]
  have hcard : ((primeCoprimeClasses p 1).card : ℝ) = (p - 1 : ℝ) := by
    rw [primeCoprimeClasses_card hp le_rfl]; simp
    rw [Nat.cast_sub hp.pos]; push_cast; ring
  have hne : (p - 1 : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  conv_lhs => unfold primeCoprimeMean
  simp_rw [primeKirchhoffOp_one_pos_one_formula hp hp2 hs f, ← Finset.sum_mul, ← Finset.mul_sum]
  change ((p : ℝ) ^ (s - 1) * (p - 1 : ℝ) * ∑ y ∈ primeCoprimeClasses p 1, g y) *
      primeCoprimeMean p 1 f / ((primeCoprimeClasses p 1).card : ℝ) =
    primeKirchhoffEigenval p s * primeCoprimeMean p 1 f
  rw [hsum_g, hcard]; unfold primeKirchhoffEigenval; field_simp [hne]

/-- **Universal Scaled Mean Conservation (`∀` odd prime `p`, `r ≥ 1`, `s > 0`, `p ∤ c`).** -/
theorem primeKirchhoffOp_preserves_mean_scaled {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} (hs : 0 < s) (hc : c % (p : ℤ) ≠ 0) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ f : ℕ → ℝ,
      primeCoprimeMean p r (primeKirchhoffOp p c s r f) =
        primeKirchhoffEigenval p s * primeCoprimeMean p r f
  | 0, hr, _ => by omega
  | 1, _, f => by
      rw [← primeCoprimeMean_conj hp le_rfl hc (primeKirchhoffOp p c s 1 f)]
      have hcongr : primeCoprimeMean p 1 (fun x => primeKirchhoffOp p c s 1 f (mulModPrimePow p c 1 x)) =
          primeCoprimeMean p 1 (primeKirchhoffOp p 1 s 1 (fun x => f (mulModPrimePow p c 1 x))) := by
        unfold primeCoprimeMean; congr 1
        exact Finset.sum_congr rfl fun x _ => primeKirchhoffOp_odd_c_conjugacy hp le_rfl hc f x
      rw [hcongr, primeCoprimeMean_primeKirchhoffOp_one_pos hp hp2 hs,
        primeCoprimeMean_conj hp le_rfl hc f]
  | m + 2, _, f => by
      rw [← primeCoprimeMean_primeFibreAvg hp (by omega : 1 ≤ m + 1)]
      have hcomm : primeCoprimeMean p (m + 1) (primeFibreAvg p (m + 2) (primeKirchhoffOp p c s (m + 2) f)) =
          primeCoprimeMean p (m + 1) (primeKirchhoffOp p c s (m + 1) (primeFibreAvg p (m + 2) f)) := by
        unfold primeCoprimeMean; congr 1
        exact Finset.sum_congr rfl fun y _ =>
          primeFibreAvg_primeKirchhoffOp_eq hp hp2 hs (by omega : 2 ≤ m + 2) f y
      rw [hcomm, primeKirchhoffOp_preserves_mean_scaled hp hp2 hs hc (by omega : 1 ≤ m + 1),
        primeCoprimeMean_primeFibreAvg hp (by omega : 1 ≤ m + 1) f]

private lemma primeFibreAvg_iterate_op {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 2 ≤ r) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      primeFibreAvg p r ((primeKirchhoffOp p c s r)^[n] f) y =
        ((primeKirchhoffOp p c s (r - 1))^[n] (primeFibreAvg p r f)) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        primeFibreAvg_primeKirchhoffOp_eq hp hp2 hs hr,
        show primeFibreAvg p r ((primeKirchhoffOp p c s r)^[n] f) =
          (primeKirchhoffOp p c s (r - 1))^[n] (primeFibreAvg p r f) from
          funext (primeFibreAvg_iterate_op hp hp2 hs hr n f)]

private lemma primeKirchhoffOp_iterate_smul (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (hp : 0 < p) (α : ℝ) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((primeKirchhoffOp p c s r)^[n] (fun x => α * f x)) y =
        α * ((primeKirchhoffOp p c s r)^[n] f) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        primeKirchhoffOp_congr_mod hp (fun x _ _ => primeKirchhoffOp_iterate_smul p c s r hp α n f x) y,
        primeKirchhoffOp_smul]

/-- **Universal All-Odd-Prime `r`-Step Rank-`1` Nilpotency (`∀ p` odd prime, `r ≥ 1`, `s > 0`, `p ∤ c`).** -/
theorem primeKirchhoffOp_iterate_r_eq_rank_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} (hs : 0 < s) (hc : c % (p : ℤ) ≠ 0) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((primeKirchhoffOp p c s r)^[r] f) y =
        (primeKirchhoffEigenval p s) ^ r * primeKirchhoffWeight p c s r y * primeCoprimeMean p r f
  | 0, hr, _, _ => by omega
  | 1, _, f, y => by
      have hmean1 : primeCoprimeMean p 1 (fun _ => (1 : ℝ)) = 1 := by
        unfold primeCoprimeMean
        have hne : ((primeCoprimeClasses p 1).card : ℝ) ≠ 0 := by
          rw [primeCoprimeClasses_card hp le_rfl]; simp only [Nat.sub_self, pow_zero, mul_one]
          exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
        simp [Finset.sum_const, nsmul_eq_mul, hne]
      have hmul : primeKirchhoffOp p c s 1 f y =
          primeKirchhoffOp p c s 1 (fun _ => 1) y * primeCoprimeMean p 1 f := by
        by_cases hy0 : y % p = 0
        · rw [primeKirchhoffOp_zero_of_dvd_p hp le_rfl hc hy0,
            primeKirchhoffOp_zero_of_dvd_p hp le_rfl hc hy0, zero_mul]
        · obtain ⟨u, v, huv⟩ := (isCoprime_prime_pow_of_not_dvd hp (r := 1) hc).symm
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
          rw [← primeKirchhoffOp_mod_eq p c s 1 f y, ← primeKirchhoffOp_mod_eq p c s 1 (fun _ => 1) y,
            show y % p ^ 1 = y % p by simp, ← hcw,
            primeKirchhoffOp_odd_c_conjugacy hp le_rfl hc f w,
            primeKirchhoffOp_odd_c_conjugacy hp le_rfl hc (fun _ => 1) w,
            primeKirchhoffOp_one_pos_one_formula hp hp2 hs _ w,
            primeKirchhoffOp_one_pos_one_formula hp hp2 hs _ w,
            hmean1, mul_one, primeCoprimeMean_conj hp le_rfl hc f]
      have hne : primeKirchhoffEigenval p s ≠ 0 := (primeKirchhoffEigenval_pos hp.pos hs).ne'
      unfold primeKirchhoffWeight; simp only [Function.iterate_one, pow_one]
      rw [hmul]; field_simp [hne]
  | m + 2, _, f, y => by
      have hstep : ∀ g : ℕ → ℝ,
          ((primeKirchhoffOp p c s (m + 2))^[m + 2] g) y =
            primeKirchhoffOp p c s (m + 2)
              ((primeKirchhoffOp p c s (m + 1))^[m + 1] (primeFibreAvg p (m + 2) g)) y := fun g => by
        rw [Function.iterate_succ_apply', primeKirchhoffOp_eq_of_primeFibreAvg hp hp2 (by omega : 2 ≤ m + 2),
          show primeFibreAvg p (m + 2) ((primeKirchhoffOp p c s (m + 2))^[m + 1] g) =
            (primeKirchhoffOp p c s (m + 1))^[m + 1] (primeFibreAvg p (m + 2) g) from
            funext (primeFibreAvg_iterate_op hp hp2 hs (by omega : 2 ≤ m + 2) (m + 1) g)]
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
      have hf_eq : ((primeKirchhoffOp p c s (m + 2))^[m + 2] f) y =
          (primeKirchhoffEigenval p s) ^ (m + 1) * primeCoprimeMean p (m + 2) f *
            primeKirchhoffOp p c s (m + 2) (primeKirchhoffWeight p c s (m + 1)) y := by
        rw [hstep f]
        have heq : (primeKirchhoffOp p c s (m + 1))^[m + 1] (primeFibreAvg p (m + 2) f) =
            fun z => ((primeKirchhoffEigenval p s) ^ (m + 1) * primeCoprimeMean p (m + 2) f) *
              primeKirchhoffWeight p c s (m + 1) z := by
          funext z
          rw [primeKirchhoffOp_iterate_r_eq_rank_one hp hp2 hs hc (by omega : 1 ≤ m + 1),
            primeCoprimeMean_primeFibreAvg hp (by omega : 1 ≤ m + 1) f]; ring
        rw [heq, primeKirchhoffOp_smul]
      have h1_eq : ((primeKirchhoffOp p c s (m + 2))^[m + 2] (fun _ => 1)) y =
          (primeKirchhoffEigenval p s) ^ (m + 1) *
            primeKirchhoffOp p c s (m + 2) (primeKirchhoffWeight p c s (m + 1)) y := by
        rw [hstep (fun _ => 1), hfavg1]
        have heq : (primeKirchhoffOp p c s (m + 1))^[m + 1] (fun _ => 1) =
            fun z => (primeKirchhoffEigenval p s) ^ (m + 1) * primeKirchhoffWeight p c s (m + 1) z := by
          funext z
          rw [primeKirchhoffOp_iterate_r_eq_rank_one hp hp2 hs hc (by omega : 1 ≤ m + 1), hmean1, mul_one]
        rw [heq, primeKirchhoffOp_smul]
      have hne : (primeKirchhoffEigenval p s) ^ (m + 2) ≠ 0 :=
        pow_ne_zero _ (primeKirchhoffEigenval_pos hp.pos hs).ne'
      unfold primeKirchhoffWeight; rw [hf_eq, h1_eq, inv_pow]; field_simp [hne]

/-- **Universal `p ∤ c` Weight Conjugacy.** -/
theorem primeKirchhoffWeight_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (y : ℕ) :
    primeKirchhoffWeight p c s r (mulModPrimePow p c r y) = primeKirchhoffWeight p 1 s r y := by
  unfold primeKirchhoffWeight
  rw [primeKirchhoffOp_iterate_odd_c_conjugacy hp hr hc r (fun _ => 1) y]

/-! ## 3. Positivity vs. Dead-Coset Dichotomy (`p = 3, 5` vs. `p = 7`) -/

attribute [local irreducible] primeKirchhoffOp

private lemma weight_pos_of_hit {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {s : ℝ} (hs : 0 < s) {y : ℕ} (hy_nd : y % p ≠ 0) (a₀ : ℕ)
    (ha₀ : a₀ ∈ Finset.Icc 1 (twoPowOrder p hp hp2))
    (hhit : (2 : ZMod p) ^ a₀ * (y : ZMod p) = 1) :
    0 < primeKirchhoffWeight p 1 s 1 y := by
  rw [primeKirchhoffWeight_one_pos_one hp hp2 hs y]
  unfold primeCosetWeight
  have hlive : y % p ≠ 0 ∧ ∃ a ∈ Finset.Icc 1 (twoPowOrder p hp hp2),
      (2 : ZMod p) ^ a * (y : ZMod p) = 1 := ⟨hy_nd, a₀, ha₀, hhit⟩
  rw [dite_eq_left hlive]
  have hp1 : (0 : ℝ) < (p - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hd_pos : 0 < twoPowOrder p hp hp2 := (two_zmod_unit_order_pos_dvd hp hp2).1
  exact mul_pos
    (mul_pos hp1 (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)))
    (div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hd_pos)))))

/-- **Sharp Positivity (`p = 3, 5`) vs. Dead-Coset Dichotomy (`p = 7`, `{3, 5, 6}`).** -/
theorem primeKirchhoffWeight_positivity_vs_dead_cosets {s : ℝ} (hs : 0 < s) :
    (∀ y ∈ primeCoprimeClasses 3 1, 0 < primeKirchhoffWeight 3 1 s 1 y) ∧
    (∀ y ∈ primeCoprimeClasses 5 1, 0 < primeKirchhoffWeight 5 1 s 1 y) ∧
    (∀ y ∈ ({1, 2, 4} : Finset ℕ), 0 < primeKirchhoffWeight 7 1 s 1 y) ∧
    (∀ y ∈ ({3, 5, 6} : Finset ℕ), primeKirchhoffWeight 7 1 s 1 y = 0) := by
  have hord3 : twoPowOrder 3 (by decide) (by decide) = 2 := by
    unfold twoPowOrder
    generalize h : orderOf (ZMod.unitOfCoprime 2
      ((Nat.coprime_primes (by decide : Nat.Prime 2) (by decide : Nat.Prime 3)).mpr (by decide))) = k
    have hpos : 0 < k := h ▸ orderOf_pos _
    have hdvd : k ∣ 2 := h ▸ orderOf_dvd_of_pow_eq_one (by decide)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hne1 : k ≠ 1 := fun hk => by
      have he := pow_orderOf_eq_one (ZMod.unitOfCoprime 2
        ((Nat.coprime_primes (by decide : Nat.Prime 2) (by decide : Nat.Prime 3)).mpr (by decide)))
      rw [h, hk] at he; exact (by decide : (ZMod.unitOfCoprime 2
        ((Nat.coprime_primes (by decide : Nat.Prime 2) (by decide : Nat.Prime 3)).mpr (by decide))) ^ 1 ≠ 1) he
    omega
  have hord5 : twoPowOrder 5 (by decide) (by decide) = 4 := by
    unfold twoPowOrder
    generalize h : orderOf (ZMod.unitOfCoprime 2
      ((Nat.coprime_primes (by decide : Nat.Prime 2) (by decide : Nat.Prime 5)).mpr (by decide))) = k
    have hpos : 0 < k := h ▸ orderOf_pos _
    have hdvd : k ∣ 4 := h ▸ orderOf_dvd_of_pow_eq_one (by decide)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hne1 : k ≠ 1 := fun hk => by
      have he := pow_orderOf_eq_one (ZMod.unitOfCoprime 2
        ((Nat.coprime_primes (by decide : Nat.Prime 2) (by decide : Nat.Prime 5)).mpr (by decide)))
      rw [h, hk] at he; exact (by decide : (ZMod.unitOfCoprime 2
        ((Nat.coprime_primes (by decide : Nat.Prime 2) (by decide : Nat.Prime 5)).mpr (by decide))) ^ 1 ≠ 1) he
    have hne2 : k ≠ 2 := fun hk => by
      have he := pow_orderOf_eq_one (ZMod.unitOfCoprime 2
        ((Nat.coprime_primes (by decide : Nat.Prime 2) (by decide : Nat.Prime 5)).mpr (by decide)))
      rw [h, hk] at he; exact (by decide : (ZMod.unitOfCoprime 2
        ((Nat.coprime_primes (by decide : Nat.Prime 2) (by decide : Nat.Prime 5)).mpr (by decide))) ^ 2 ≠ 1) he
    have hne3 : k ≠ 3 := fun hk => by rw [hk] at hdvd; exact (by decide : ¬ (3 ∣ 4)) hdvd
    omega
  have hord7 : twoPowOrder 7 (by decide) (by decide) = 3 := by
    unfold twoPowOrder
    generalize h : orderOf (ZMod.unitOfCoprime 2
      ((Nat.coprime_primes (by decide : Nat.Prime 2) (by decide : Nat.Prime 7)).mpr (by decide))) = k
    have hpos : 0 < k := h ▸ orderOf_pos _
    have hdvd : k ∣ 3 := h ▸ orderOf_dvd_of_pow_eq_one (by decide)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hne1 : k ≠ 1 := fun hk => by
      have he := pow_orderOf_eq_one (ZMod.unitOfCoprime 2
        ((Nat.coprime_primes (by decide : Nat.Prime 2) (by decide : Nat.Prime 7)).mpr (by decide)))
      rw [h, hk] at he; exact (by decide : (ZMod.unitOfCoprime 2
        ((Nat.coprime_primes (by decide : Nat.Prime 2) (by decide : Nat.Prime 7)).mpr (by decide))) ^ 1 ≠ 1) he
    have hne2 : k ≠ 2 := fun hk => by rw [hk] at hdvd; exact (by decide : ¬ (2 ∣ 3)) hdvd
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    have ⟨hlt, hnd⟩ := mem_primeCoprimeClasses_iff.mp hy
    have hc : y = 1 ∨ y = 2 := by omega
    rcases hc with h1 | h2
    · rw [h1]; exact weight_pos_of_hit (by decide) (by decide) hs (by decide) 2 (by rw [hord3]; decide) (by decide)
    · rw [h2]; exact weight_pos_of_hit (by decide) (by decide) hs (by decide) 1 (by rw [hord3]; decide) (by decide)
  · intro y hy
    have ⟨hlt, hnd⟩ := mem_primeCoprimeClasses_iff.mp hy
    have hc : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    rcases hc with h1 | h2 | h3 | h4
    · rw [h1]; exact weight_pos_of_hit (by decide) (by decide) hs (by decide) 4 (by rw [hord5]; decide) (by decide)
    · rw [h2]; exact weight_pos_of_hit (by decide) (by decide) hs (by decide) 3 (by rw [hord5]; decide) (by decide)
    · rw [h3]; exact weight_pos_of_hit (by decide) (by decide) hs (by decide) 1 (by rw [hord5]; decide) (by decide)
    · rw [h4]; exact weight_pos_of_hit (by decide) (by decide) hs (by decide) 2 (by rw [hord5]; decide) (by decide)
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h1 | h2 | h4
    · rw [h1]; exact weight_pos_of_hit (by decide) (by decide) hs (by decide) 3 (by rw [hord7]; decide) (by decide)
    · rw [h2]; exact weight_pos_of_hit (by decide) (by decide) hs (by decide) 2 (by rw [hord7]; decide) (by decide)
    · rw [h4]; exact weight_pos_of_hit (by decide) (by decide) hs (by decide) 1 (by rw [hord7]; decide) (by decide)
  · intro y hy
    rw [primeKirchhoffWeight_one_pos_one (by decide : Nat.Prime 7) (by decide) hs y]
    unfold primeCosetWeight
    have hdead : ¬ (y % 7 ≠ 0 ∧ ∃ a₀ ∈ Finset.Icc 1 (twoPowOrder 7 (by decide) (by decide)),
        (2 : ZMod 7) ^ a₀ * (y : ZMod 7) = 1) := by
      rw [hord7]; rintro ⟨_, a₀, ha₀, heq⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      have ha : a₀ = 1 ∨ a₀ = 2 ∨ a₀ = 3 := by have := Finset.mem_Icc.mp ha₀; omega
      rcases hy with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> exact absurd heq (by decide)
    rw [dite_eq_right hdead, mul_zero]

/-! ## 4. Principal Declaration `#625` (`0` Axioms, Honest Non-Closure) -/

/-- **Principal `#625` Bundle (`0` Axioms, `Side A` / `Side B`):**
Universal all-odd-prime `p ≥ 3`, all-`r ≥ 1`, all-`s > 0`, all-`p ∤ c` Kirchhoff operator theory:
top-digit fibre factorisation, projection commutation, `p ∤ c` conjugacy, universal `r`-step
rank-`1` nilpotency with eigenvalue `λ_p(s) = p^(s - 1) / (2^s - 1)`, positivity vs. dead-coset
dichotomy (`p = 3, 5` vs. `p = 7`), universal critical-slope dichotomy (`p = 3` vs. `∀ p ≥ 5` with
explicit `s_*(5) ∈ (1/2, 2/3)`), and explicit `collatz_conjecture_closed = false`. -/
theorem general_prime_kirchhoff_universal_nilpotency_dead_cosets_and_slope_dichotomy_core :
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (c : ℤ) (s : ℝ) (r : ℕ), 0 < s → 2 ≤ r →
      ∀ (f : ℕ → ℝ) (y : ℕ),
        primeKirchhoffOp p c s r f y = primeKirchhoffOp p c s r (primeFibreAvg p r f) y ∧
        primeFibreAvg p r (primeKirchhoffOp p c s r f) y =
          primeKirchhoffOp p c s (r - 1) (primeFibreAvg p r f) y) ∧
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (c : ℤ) (s : ℝ) (r : ℕ),
      0 < s → 1 ≤ r → c % (p : ℤ) ≠ 0 → ∀ (f : ℕ → ℝ) (y : ℕ),
        ((primeKirchhoffOp p c s r)^[r] f) y =
          (primeKirchhoffEigenval p s) ^ r * primeKirchhoffWeight p c s r y * primeCoprimeMean p r f ∧
        primeKirchhoffWeight p c s r (mulModPrimePow p c r y) = primeKirchhoffWeight p 1 s r y) ∧
    (∀ (s : ℝ), 0 < s →
      (∀ y ∈ primeCoprimeClasses 3 1, 0 < primeKirchhoffWeight 3 1 s 1 y) ∧
      (∀ y ∈ primeCoprimeClasses 5 1, 0 < primeKirchhoffWeight 5 1 s 1 y) ∧
      (∀ y ∈ ({1, 2, 4} : Finset ℕ), 0 < primeKirchhoffWeight 7 1 s 1 y) ∧
      (∀ y ∈ ({3, 5, 6} : Finset ℕ), primeKirchhoffWeight 7 1 s 1 y = 0)) ∧
    ((primeKirchhoffEigenval 3 1 = 1 ∧
        (∀ s : ℝ, 0 < s → s < 1 → 1 < primeKirchhoffEigenval 3 s) ∧
        (∀ s : ℝ, 1 < s → s < 2 → primeKirchhoffEigenval 3 s < 1) ∧
        (∀ s : ℝ, 2 < s → 1 < primeKirchhoffEigenval 3 s)) ∧
     (∀ p : ℕ, 5 ≤ p →
        primeKirchhoffEigenval p 1 = 1 ∧
        ∃ sStar : ℝ, 0 < sStar ∧ sStar < 1 ∧ primeKirchhoffEigenval p sStar = 1 ∧
          (∀ s : ℝ, 0 < s → s < sStar → 1 < primeKirchhoffEigenval p s) ∧
          (∀ s : ℝ, sStar < s → s < 1 → primeKirchhoffEigenval p s < 1)) ∧
     (1 < primeKirchhoffEigenval 5 (1 / 2) ∧ primeKirchhoffEigenval 5 (2 / 3) < 1)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ hp hp2 _ _ _ hs hr f y => ⟨primeKirchhoffOp_eq_of_primeFibreAvg hp hp2 hr f y,
      primeFibreAvg_primeKirchhoffOp_eq hp hp2 hs hr f y⟩,
   fun _ hp hp2 _ _ _ hs hr hc f y => ⟨primeKirchhoffOp_iterate_r_eq_rank_one hp hp2 hs hc hr f y,
      primeKirchhoffWeight_odd_c_conjugacy hp hr hc y⟩,
   fun _ hs => primeKirchhoffWeight_positivity_vs_dead_cosets hs,
   prime_critical_slope_dichotomy,
   ⟨false, rfl⟩⟩

end CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore

-- APAF Bioinformatics | GeneralPrimeKirchhoffOperatorCore.lean | Approved | 2026-12-23
