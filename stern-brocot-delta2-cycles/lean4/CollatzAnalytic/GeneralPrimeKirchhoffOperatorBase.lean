/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorDefs

/-!
# General Odd-Prime Backward Kirchhoff Operator `K_{p, r}^{(c)}(s)` (Base Theory)

Re-exports core definitions from `GeneralPrimeKirchhoffOperatorDefs` under the same namespace
and proves affine top-digit fibre factorisation, period-`p` collapse, projection commutation,
and universal `p ∤ c` automorphism conjugacy.
-/

namespace CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase

open scoped BigOperators

/-! ## 3. Affine Bijection on `Finset.range p` & Top-Digit Fibre Factorisation -/

/-- For any odd prime `p` and `p ∤ a`, `j ↦ (b + j * a) mod p` permutes `Finset.range p`. -/
lemma sum_range_prime_affine_bij {p : ℕ} (hp : Nat.Prime p) {a : ℤ} (ha : a % (p : ℤ) ≠ 0)
    (b : ℤ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range p, g (((b + (j : ℤ) * a) % (p : ℤ)).toNat) = ∑ k ∈ Finset.range p, g k := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have ha_ne : (a : ZMod p) ≠ 0 := fun h => by
    have hd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h
    exact ha (Int.emod_eq_zero_of_dvd hd)
  let φ : ℕ → ℕ := fun j => ((b + (j : ℤ) * a) % (p : ℤ)).toNat
  have hφ_lt : ∀ j, φ j < p := fun j => by
    dsimp [φ]
    have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hnn := Int.emod_nonneg (b + (j : ℤ) * a) hpZ.ne'
    have hlt := Int.emod_lt_of_pos (b + (j : ℤ) * a) hpZ
    omega
  have hφ_zmod : ∀ j, ((φ j : ℕ) : ZMod p) = (b : ZMod p) + (j : ZMod p) * (a : ZMod p) := fun j => by
    dsimp [φ]
    have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hZ : ((((b + (j : ℤ) * a) % (p : ℤ)).toNat : ℕ) : ℤ) = (b + (j : ℤ) * a) % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have hcast := congrArg (fun x : ℤ => (x : ZMod p)) hZ
    rw [Int.cast_natCast] at hcast
    rw [hcast, ZMod.intCast_mod]; push_cast; rfl
  refine Finset.sum_bij (fun j _ => φ j) (fun j _ => Finset.mem_range.mpr (hφ_lt j)) ?_ ?_ (fun _ _ => rfl)
  · intro j₁ h₁ j₂ h₂ heq
    have hz : (b : ZMod p) + (j₁ : ZMod p) * (a : ZMod p) = (b : ZMod p) + (j₂ : ZMod p) * (a : ZMod p) := by
      rw [← hφ_zmod j₁, ← hφ_zmod j₂, heq]
    have hmul : (j₁ : ZMod p) * (a : ZMod p) = (j₂ : ZMod p) * (a : ZMod p) := add_left_cancel hz
    have hjz : (j₁ : ZMod p) = (j₂ : ZMod p) := mul_right_cancel₀ ha_ne hmul
    have hv := congrArg ZMod.val hjz
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Finset.mem_range.mp h₁), Nat.mod_eq_of_lt (Finset.mem_range.mp h₂)] at hv
  · intro k hk
    let jz : ZMod p := ((k : ZMod p) - (b : ZMod p)) * (a : ZMod p)⁻¹
    refine ⟨jz.val, Finset.mem_range.mpr (ZMod.val_lt jz), ?_⟩
    have hz : ((φ jz.val : ℕ) : ZMod p) = (k : ZMod p) := by
      rw [hφ_zmod, ZMod.natCast_zmod_val]; dsimp [jz]
      rw [mul_assoc, inv_mul_cancel₀ ha_ne, mul_one]; ring
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hφ_lt jz.val), Nat.mod_eq_of_lt (Finset.mem_range.mp hk)] at hv

lemma two_pow_not_dvd_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (a : ℕ) :
    ((2 : ℤ) ^ a) % (p : ℤ) ≠ 0 := by
  intro h0
  have hd : (p : ℤ) ∣ (2 : ℤ) ^ a := Int.dvd_of_emod_eq_zero h0
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (by exact_mod_cast hd)
  rcases (Nat.prime_two.eq_one_or_self_of_dvd p h2) with h1 | h2'
  · exact hp.ne_one h1
  · exact hp2 h2'

lemma sum_top_digit_shift_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (x₀ : ℤ) (a : ℕ) :
    (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
      f (intModPrimePow p r (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1))) =
    primeFibreAvg p r f (intModPrimePow p r x₀) := by
  let Q' : ℕ := p ^ (r - 1)
  have hQ'_pos : 0 < Q' := pow_pos hp.pos (r - 1)
  have hQ_eq : p ^ r = p * Q' := by
    dsimp [Q']; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hQ_Z : (p : ℤ) ^ r = (p : ℤ) * (Q' : ℤ) := by exact_mod_cast hQ_eq
  let x' : ℕ := intModPrimePow p (r - 1) x₀
  have hx'_mod : intModPrimePow p r x₀ % Q' = x' := intModPrimePow_mod_eq hp.pos (by omega) x₀
  have hx'_lt : x' < Q' := intModPrimePow_lt hp.pos (r - 1) x₀
  let q₀ : ℤ := (x₀ / (Q' : ℤ)) % (p : ℤ)
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hx0_decomp : x₀ % (p : ℤ) ^ r = (x' : ℤ) + q₀ * (Q' : ℤ) := by
    have hx'Z : (x' : ℤ) = x₀ % (Q' : ℤ) := intModPrimePow_coe hp.pos (r - 1) x₀
    have hdiv1 := Int.mul_ediv_add_emod x₀ (Q' : ℤ)
    have hdiv2 := Int.mul_ediv_add_emod (x₀ / (Q' : ℤ)) (p : ℤ)
    have hdecomp : x₀ = (x' : ℤ) + q₀ * (Q' : ℤ) + ((x₀ / (Q' : ℤ)) / (p : ℤ)) * (p : ℤ) ^ r := by
      rw [hQ_Z]; dsimp [q₀]
      have : (Q' : ℤ) * (x₀ / (Q' : ℤ)) + (x' : ℤ) = x₀ := by rw [hx'Z]; linarith only [hdiv1]
      nlinarith only [this, hdiv2]
    calc x₀ % (p : ℤ) ^ r
        = ((x' : ℤ) + q₀ * (Q' : ℤ) + ((x₀ / (Q' : ℤ)) / (p : ℤ)) * (p : ℤ) ^ r) % (p : ℤ) ^ r := by
          conv_lhs => rw [hdecomp]
      _ = ((x' : ℤ) + q₀ * (Q' : ℤ)) % (p : ℤ) ^ r := Int.add_mul_emod_self_right _ _ _
      _ = (x' : ℤ) + q₀ * (Q' : ℤ) := by
          have hnn : 0 ≤ (x' : ℤ) + q₀ * (Q' : ℤ) := by
            have := Int.emod_nonneg (x₀ / (Q' : ℤ)) hpZ_pos.ne'; nlinarith
          have hlt : (x' : ℤ) + q₀ * (Q' : ℤ) < (p : ℤ) ^ r := by
            have := Int.emod_lt_of_pos (x₀ / (Q' : ℤ)) hpZ_pos; rw [hQ_Z]; nlinarith
          exact Int.emod_eq_of_lt hnn hlt
  have hshift : ∀ j : ℕ,
      intModPrimePow p r (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)) =
        x' + (((q₀ + (j : ℤ) * (2 : ℤ) ^ a) % (p : ℤ)).toNat) * Q' := by
    intro j
    have hQZ : (p : ℤ) ^ (r - 1) = (Q' : ℤ) := by dsimp [Q']
    have h1 : (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (p : ℤ) ^ r =
        ((x' : ℤ) + (q₀ + (j : ℤ) * (2 : ℤ) ^ a) * (Q' : ℤ)) % (p : ℤ) ^ r := by
      calc (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (p : ℤ) ^ r
          = (x₀ % (p : ℤ) ^ r + ((j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (p : ℤ) ^ r) % (p : ℤ) ^ r :=
            Int.add_emod _ _ _
        _ = ((x' : ℤ) + q₀ * (Q' : ℤ) + ((j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (p : ℤ) ^ r) % (p : ℤ) ^ r := by
            rw [hx0_decomp]
        _ = (((x' : ℤ) + q₀ * (Q' : ℤ)) % (p : ℤ) ^ r +
              ((j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (p : ℤ) ^ r) % (p : ℤ) ^ r := by
            rw [Int.add_emod ((x' : ℤ) + q₀ * (Q' : ℤ)), Int.emod_emod, ← Int.add_emod,
              Int.add_emod ((x' : ℤ) + q₀ * (Q' : ℤ))]
        _ = ((x' : ℤ) + (q₀ + (j : ℤ) * (2 : ℤ) ^ a) * (Q' : ℤ)) % (p : ℤ) ^ r := by
            rw [← Int.add_emod]; ring_nf
    set t := q₀ + (j : ℤ) * (2 : ℤ) ^ a
    have ht := Int.mul_ediv_add_emod t (p : ℤ)
    have h2 : ((x' : ℤ) + t * (Q' : ℤ)) % (p : ℤ) ^ r = (x' : ℤ) + (t % (p : ℤ)) * (Q' : ℤ) := by
      have hsplit : (x' : ℤ) + t * (Q' : ℤ) =
          (x' : ℤ) + (t % (p : ℤ)) * (Q' : ℤ) + (t / (p : ℤ)) * (p : ℤ) ^ r := by
        rw [hQ_Z]; nlinarith only [ht]
      rw [hsplit, Int.add_mul_emod_self_right]
      have hnn : 0 ≤ (x' : ℤ) + (t % (p : ℤ)) * (Q' : ℤ) := by
        have := Int.emod_nonneg t hpZ_pos.ne'; nlinarith
      have hlt : (x' : ℤ) + (t % (p : ℤ)) * (Q' : ℤ) < (p : ℤ) ^ r := by
        have := Int.emod_lt_of_pos t hpZ_pos; rw [hQ_Z]; nlinarith
      exact Int.emod_eq_of_lt hnn hlt
    have hZ : (intModPrimePow p r (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)) : ℤ) =
        ((x' + ((t % (p : ℤ)).toNat) * Q' : ℕ) : ℤ) := by
      rw [intModPrimePow_coe hp.pos, hQZ, h1, h2]; push_cast
      rw [Int.toNat_of_nonneg (Int.emod_nonneg t hpZ_pos.ne')]
    exact_mod_cast hZ
  simp_rw [hshift]
  unfold primeFibreAvg; rw [hx'_mod]; congr 1
  exact sum_range_prime_affine_bij hp (two_pow_not_dvd_prime hp hp2 a) q₀ (fun k => f (x' + k * Q'))

private lemma primeKirchhoffOp_eq_sum_fibreAvg {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    primeKirchhoffOp p c s r f y =
      ∑ a ∈ Finset.Icc 1 ((p - 1) * p ^ r),
        let num₀ : ℤ := (2 : ℤ) ^ a * ((y % p ^ r : ℕ) : ℤ) - c
        if num₀ % (p : ℤ) = 0 ∧ (intModPrimePow p r (num₀ / (p : ℤ))) % p ≠ 0 then
          primeStepWeight p s ((p - 1) * p ^ r) a *
            primeFibreAvg p r f (intModPrimePow p r (num₀ / (p : ℤ)))
        else 0 := by
  unfold primeKirchhoffOp; dsimp only
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
  set num₀ : ℤ := (2 : ℤ) ^ a * ym - c
  have hQ_eq : (p : ℤ) ^ r = (p : ℤ) * (p : ℤ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hpZ_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hnum_eq : ∀ j : ℕ, (2 : ℤ) ^ a * (ym + (j : ℤ) * (p : ℤ) ^ r) - c =
      num₀ + (p : ℤ) * ((j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)) := fun j => by
    dsimp [num₀]; rw [hQ_eq]; ring
  have hdiv_eq : ∀ j : ℕ, ((2 : ℤ) ^ a * (ym + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ) =
      num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1) := fun j => by
    rw [hnum_eq j, Int.add_mul_ediv_left _ _ hpZ_ne]
  have hmodp_eq : ∀ j : ℕ, ((2 : ℤ) ^ a * (ym + (j : ℤ) * (p : ℤ) ^ r) - c) % (p : ℤ) =
      num₀ % (p : ℤ) := fun j => by rw [hnum_eq j, Int.add_mul_emod_self_left]
  have hp_dvd_Q' : (p : ℤ) ∣ (p : ℤ) ^ (r - 1) := dvd_pow_self (p : ℤ) (by omega)
  have hxp_eq : ∀ j : ℕ,
      intModPrimePow p r (((2 : ℤ) ^ a * (ym + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ)) % p =
        intModPrimePow p r (num₀ / (p : ℤ)) % p := fun j => by
    rw [hdiv_eq j, intModPrimePow_mod_p hp.pos (by omega : 1 ≤ r),
      intModPrimePow_mod_p hp.pos (by omega : 1 ≤ r)]
    congr 1; rw [Int.add_emod, Int.mul_emod, Int.emod_eq_zero_of_dvd hp_dvd_Q']; simp
  by_cases hcond : num₀ % (p : ℤ) = 0 ∧ intModPrimePow p r (num₀ / (p : ℤ)) % p ≠ 0
  · simp_rw [hmodp_eq, hxp_eq, hdiv_eq]
    rw [ite_eq_left hcond]
    have hcongr : ∑ j ∈ Finset.range p,
        (if num₀ % (p : ℤ) = 0 ∧ intModPrimePow p r (num₀ / (p : ℤ)) % p ≠ 0 then
          primeStepWeight p s ((p - 1) * p ^ r) a *
            f (intModPrimePow p r (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)))
         else 0) =
        primeStepWeight p s ((p - 1) * p ^ r) a *
          ∑ j ∈ Finset.range p,
            f (intModPrimePow p r (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ite_eq_left hcond
    rw [hcongr]
    have hswap : (1 / (p : ℝ)) * (primeStepWeight p s ((p - 1) * p ^ r) a *
        ∑ j ∈ Finset.range p,
          f (intModPrimePow p r (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)))) =
        primeStepWeight p s ((p - 1) * p ^ r) a *
        ((1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
          f (intModPrimePow p r (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)))) := by ring
    rw [hswap, sum_top_digit_shift_prime hp hp2 hr f (num₀ / (p : ℤ)) a]
  · simp_rw [hmodp_eq, hxp_eq]
    rw [ite_eq_right hcond, Finset.sum_eq_zero (fun j _ => ite_eq_right hcond), mul_zero]

/-- **Universal Top-Digit Fibre Factorisation (`∀` odd prime `p`, `r ≥ 2`, `s : ℝ`, `c : ℤ`).** -/
theorem primeKirchhoffOp_eq_of_primeFibreAvg {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    primeKirchhoffOp p c s r f y = primeKirchhoffOp p c s r (primeFibreAvg p r f) y := by
  rw [primeKirchhoffOp_eq_sum_fibreAvg hp hp2 hr f y,
    primeKirchhoffOp_eq_sum_fibreAvg hp hp2 hr (primeFibreAvg p r f) y]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [primeFibreAvg_idem hp.pos]

/-! ## 4. Exact Period-`p` Collapse & Projection Commutation -/

private lemma two_rpow_nat_mul_prime {s : ℝ} {x : ℕ} (n : ℕ) :
    (2 : ℝ) ^ (s * ((n * x : ℕ) : ℝ)) = ((2 : ℝ) ^ (s * (x : ℝ))) ^ n := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (s * (x : ℝ))) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; push_cast; ring

lemma geom_period_p_collapse_param {p : ℕ} (hp : Nat.Prime p) {s : ℝ} {P' b : ℕ}
    (hs : 0 < s) (hP'_pos : 1 ≤ P') (hbP : b ≤ P') :
    ∑ q ∈ Finset.range p, primeStepWeight p s (p * P') (b + q * P') =
      primeStepWeight p s P' b := by
  set X : ℝ := (2 : ℝ) ^ (s * (P' : ℝ))
  set B : ℝ := (2 : ℝ) ^ (s * ((P' - b : ℕ) : ℝ))
  have hX_gt : (1 : ℝ) < X :=
    Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast (by omega : 0 < P')))
  have hden1 : X - 1 ≠ 0 := by linarith
  have hdenp : X ^ p - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hX_gt hp.pos.ne'))
  have hpP' : (2 : ℝ) ^ (s * ((p * P' : ℕ) : ℝ)) = X ^ p := two_rpow_nat_mul_prime p
  have hterm : ∀ q ∈ Finset.range p,
      primeStepWeight p s (p * P') (b + q * P') =
        ((p : ℝ) ^ s * B / (X ^ p - 1)) * X ^ (p - 1 - q) := by
    intro q hq
    have hq_lt : q < p := Finset.mem_range.mp hq
    have hnat : p * P' - (b + q * P') = (P' - b) + (p - 1 - q) * P' := by
      have h1 : (p - 1 - q) * P' + (q + 1) * P' = p * P' := by
        rw [← add_mul]; congr 1; omega
      have h2 : (q + 1) * P' = P' + q * P' := by ring
      omega
    unfold primeStepWeight
    rw [hpP', hnat, Nat.cast_add, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      two_rpow_nat_mul_prime (p - 1 - q)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hrev : ∑ q ∈ Finset.range p, X ^ (p - 1 - q) = ∑ i ∈ Finset.range p, X ^ i := by
    refine Finset.sum_bij (fun q _ => p - 1 - q)
      (fun q hq => Finset.mem_range.mpr (by have := Finset.mem_range.mp hq; omega))
      (fun q₁ h₁ q₂ h₂ heq => by
        have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
      (fun i hi => ⟨p - 1 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ => rfl)
  rw [hrev]
  have hgeom : (∑ i ∈ Finset.range p, X ^ i) * (X - 1) = X ^ p - 1 := geom_sum_mul X p
  have hsum_eq : ∑ i ∈ Finset.range p, X ^ i = (X ^ p - 1) / (X - 1) :=
    (eq_div_iff hden1).mpr hgeom
  rw [hsum_eq]; unfold primeStepWeight; change (p : ℝ) ^ s * B / (X ^ p - 1) * ((X ^ p - 1) / (X - 1)) = (p : ℝ) ^ s * B / (X - 1)
  field_simp [hden1, hdenp]

/-- **Universal Exact Projection Commutation (`∀` odd prime `p`, `r ≥ 2`, `s > 0`, `c : ℤ`).** -/
theorem primeFibreAvg_primeKirchhoffOp_eq {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    primeFibreAvg p r (primeKirchhoffOp p c s r f) y =
      primeKirchhoffOp p c s (r - 1) (primeFibreAvg p r f) y := by
  let P' : ℕ := (p - 1) * p ^ (r - 1)
  have hP'_pos : 1 ≤ P' := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos (r - 1))
  have hP_eq : (p - 1) * p ^ r = p * P' := by
    dsimp [P']; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    ring
  have hpZ_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hcollapse : ∀ z : ℕ, primeKirchhoffOp p c s r f z =
      ∑ b ∈ Finset.Icc 1 P',
        let num₀ : ℤ := (2 : ℤ) ^ b * ((z % p ^ r : ℕ) : ℤ) - c
        if num₀ % (p : ℤ) = 0 ∧ (intModPrimePow p (r - 1) (num₀ / (p : ℤ))) % p ≠ 0 then
          primeStepWeight p s P' b * primeFibreAvg p r f (intModPrimePow p (r - 1) (num₀ / (p : ℤ)))
        else 0 := by
    intro z
    rw [primeKirchhoffOp_eq_sum_fibreAvg hp hp2 hr f z]
    have hsplit : ∑ a ∈ Finset.Icc 1 ((p - 1) * p ^ r),
          (let num₀ : ℤ := (2 : ℤ) ^ a * ((z % p ^ r : ℕ) : ℤ) - c
           if num₀ % (p : ℤ) = 0 ∧ intModPrimePow p r (num₀ / (p : ℤ)) % p ≠ 0 then
             primeStepWeight p s ((p - 1) * p ^ r) a *
               primeFibreAvg p r f (intModPrimePow p r (num₀ / (p : ℤ)))
           else 0) =
        ∑ pr ∈ Finset.Icc 1 P' ×ˢ Finset.range p,
          (let a := pr.1 + pr.2 * P'
           let num₀ : ℤ := (2 : ℤ) ^ a * ((z % p ^ r : ℕ) : ℤ) - c
           if num₀ % (p : ℤ) = 0 ∧ intModPrimePow p r (num₀ / (p : ℤ)) % p ≠ 0 then
             primeStepWeight p s (p * P') a *
               primeFibreAvg p r f (intModPrimePow p r (num₀ / (p : ℤ)))
           else 0) := by
      rw [hP_eq]; symm
      refine Finset.sum_bij (fun pr _ => pr.1 + pr.2 * P') ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨b, q⟩ hpr
        rcases Finset.mem_product.mp hpr with ⟨hb, hq⟩
        rw [Finset.mem_Icc] at hb ⊢; rw [Finset.mem_range] at hq
        dsimp only; exact ⟨by omega, by nlinarith⟩
      · rintro ⟨b₁, q₁⟩ h₁ ⟨b₂, q₂⟩ h₂ heq
        rcases Finset.mem_product.mp h₁ with ⟨hb₁, _⟩
        rcases Finset.mem_product.mp h₂ with ⟨hb₂, _⟩
        rw [Finset.mem_Icc] at hb₁ hb₂; dsimp only at heq
        have hq : q₁ = q₂ := by nlinarith
        subst hq; exact Prod.ext (by omega) rfl
      · intro a ha; rw [Finset.mem_Icc] at ha
        let b := (a - 1) % P' + 1; let q := (a - 1) / P'
        have hdm : P' * q + (a - 1) % P' = a - 1 := Nat.div_add_mod (a - 1) P'
        have hq_lt : q < p := by
          by_contra hge; have : p * P' ≤ P' * q := by nlinarith
          omega
        refine ⟨(b, q), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by
            have := Nat.mod_lt (a - 1) hP'_pos; omega⟩, Finset.mem_range.mpr hq_lt⟩, ?_⟩
        dsimp only [b, q] at hdm ⊢
        have hm : (a - 1) % P' + (a - 1) / P' * P' = a - 1 := by linarith only [hdm]
        omega
    rw [hsplit, Finset.sum_product]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_m := Finset.mem_Icc.mp hb
    set zm : ℤ := ((z % p ^ r : ℕ) : ℤ)
    set num_b : ℤ := (2 : ℤ) ^ b * zm - c
    have hQ_eq : (p : ℤ) ^ r = (p : ℤ) * (p : ℤ) ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have hq_rel : ∀ q : ℕ, ∃ k : ℤ,
        (2 : ℤ) ^ (b + q * P') * zm - c = num_b + k * (p : ℤ) ^ r := fun q => by
      have hpow_q : ((2 : ℤ) ^ P') ^ q % (p : ℤ) ^ r = 1 := by
        have hn : (2 ^ P') ^ q % p ^ r = 1 := by
          rw [Nat.pow_mod, two_pow_totient_mod_prime_pow hp hp2 (by omega : 1 ≤ r), one_pow]
          exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) hp.one_lt)
        exact_mod_cast hn
      have hdiv := Int.mul_ediv_add_emod (((2 : ℤ) ^ P') ^ q) ((p : ℤ) ^ r)
      rw [hpow_q] at hdiv
      set tq : ℤ := ((2 : ℤ) ^ P') ^ q / (p : ℤ) ^ r
      refine ⟨tq * (2 : ℤ) ^ b * zm, ?_⟩
      have h2 : (2 : ℤ) ^ (b + q * P') = (2 : ℤ) ^ b * ((2 : ℤ) ^ P') ^ q := by
        rw [pow_add, mul_comm q P', pow_mul]
      dsimp [num_b]; rw [h2, show ((2 : ℤ) ^ P') ^ q = 1 + tq * (p : ℤ) ^ r by dsimp [tq]; linarith only [hdiv]]
      ring
    have hcond_eq : ∀ q : ℕ,
        (((2 : ℤ) ^ (b + q * P') * zm - c) % (p : ℤ) = 0 ∧
          intModPrimePow p r (((2 : ℤ) ^ (b + q * P') * zm - c) / (p : ℤ)) % p ≠ 0) ↔
        (num_b % (p : ℤ) = 0 ∧ intModPrimePow p (r - 1) (num_b / (p : ℤ)) % p ≠ 0) := fun q => by
      obtain ⟨k, hk⟩ := hq_rel q
      rw [hk, show num_b + k * (p : ℤ) ^ r = num_b + (p : ℤ) * (k * (p : ℤ) ^ (r - 1)) by rw [hQ_eq]; ring,
        Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hpZ_ne]
      have hp_eq : intModPrimePow p r (num_b / (p : ℤ) + k * (p : ℤ) ^ (r - 1)) % p =
          intModPrimePow p (r - 1) (num_b / (p : ℤ)) % p := by
        rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : r - 1 ≠ 0)),
          intModPrimePow_mod_eq hp.pos (by omega : r - 1 ≤ r), intModPrimePow_add_mul]
      exact and_congr_right fun _ => by rw [hp_eq]
    have hf_eq : ∀ q : ℕ,
        primeFibreAvg p r f (intModPrimePow p r (((2 : ℤ) ^ (b + q * P') * zm - c) / (p : ℤ))) =
          primeFibreAvg p r f (intModPrimePow p (r - 1) (num_b / (p : ℤ))) := fun q => by
      obtain ⟨k, hk⟩ := hq_rel q
      rw [hk, show num_b + k * (p : ℤ) ^ r = num_b + (p : ℤ) * (k * (p : ℤ) ^ (r - 1)) by rw [hQ_eq]; ring,
        Int.add_mul_ediv_left _ _ hpZ_ne, ← primeFibreAvg_mod_eq p r f,
        intModPrimePow_mod_eq hp.pos (by omega : r - 1 ≤ r), intModPrimePow_add_mul]
    by_cases hcb : num_b % (p : ℤ) = 0 ∧ intModPrimePow p (r - 1) (num_b / (p : ℤ)) % p ≠ 0
    · have hterm : ∀ q ∈ Finset.range p,
          (if ((2 : ℤ) ^ (b + q * P') * zm - c) % (p : ℤ) = 0 ∧
              intModPrimePow p r (((2 : ℤ) ^ (b + q * P') * zm - c) / (p : ℤ)) % p ≠ 0 then
            primeStepWeight p s (p * P') (b + q * P') *
              primeFibreAvg p r f (intModPrimePow p r (((2 : ℤ) ^ (b + q * P') * zm - c) / (p : ℤ)))
           else 0) =
          primeStepWeight p s (p * P') (b + q * P') *
            primeFibreAvg p r f (intModPrimePow p (r - 1) (num_b / (p : ℤ))) := fun q _ => by
        rw [ite_eq_left ((hcond_eq q).mpr hcb), hf_eq q]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, geom_period_p_collapse_param hp hs hP'_pos hb_m.2]
      exact (ite_eq_left hcb).symm
    · have hterm : ∀ q ∈ Finset.range p,
          (if ((2 : ℤ) ^ (b + q * P') * zm - c) % (p : ℤ) = 0 ∧
              intModPrimePow p r (((2 : ℤ) ^ (b + q * P') * zm - c) / (p : ℤ)) % p ≠ 0 then
            primeStepWeight p s (p * P') (b + q * P') *
              primeFibreAvg p r f (intModPrimePow p r (((2 : ℤ) ^ (b + q * P') * zm - c) / (p : ℤ)))
           else 0) = 0 := fun q _ => ite_eq_right (fun h => hcb ((hcond_eq q).mp h))
      rw [Finset.sum_eq_zero hterm]
      exact (ite_eq_right hcb).symm
  let Q' : ℕ := p ^ (r - 1)
  have hQ'_pos : 0 < Q' := pow_pos hp.pos (r - 1)
  have hQ_eq : p ^ r = p * Q' := by dsimp [Q']; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hstep_eq : ∀ j ∈ Finset.range p,
      primeKirchhoffOp p c s r f (y % Q' + j * Q') =
      ∑ b ∈ Finset.Icc 1 P',
        let num₀ : ℤ := (2 : ℤ) ^ b * (((y % Q' : ℕ) : ℤ) + (j : ℤ) * (Q' : ℤ)) - c
        if num₀ % (p : ℤ) = 0 ∧ (intModPrimePow p (r - 1) (num₀ / (p : ℤ))) % p ≠ 0 then
          primeStepWeight p s P' b * primeFibreAvg p r f (intModPrimePow p (r - 1) (num₀ / (p : ℤ)))
        else 0 := fun j hj => by
    have hlt : y % Q' + j * Q' < p ^ r := by
      have := Nat.mod_lt y hQ'_pos; have := Finset.mem_range.mp hj; rw [hQ_eq]; nlinarith
    rw [hcollapse (y % Q' + j * Q'), Nat.mod_eq_of_lt hlt]; push_cast; rfl
  change (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, primeKirchhoffOp p c s r f (y % Q' + j * Q') =
    (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
      ∑ b ∈ Finset.Icc 1 P',
        let num₀ : ℤ := (2 : ℤ) ^ b * (((y % Q' : ℕ) : ℤ) + (j : ℤ) * (Q' : ℤ)) - c
        if num₀ % (p : ℤ) = 0 ∧ (intModPrimePow p (r - 1) (num₀ / (p : ℤ))) % p ≠ 0 then
          primeStepWeight p s P' b * primeFibreAvg p r f (intModPrimePow p (r - 1) (num₀ / (p : ℤ)))
        else 0
  congr 1; exact Finset.sum_congr rfl hstep_eq

/-! ## 5. Universal `p ∤ c` Automorphism Conjugacy -/

/-- **Universal `p ∤ c` Automorphism Conjugacy (`∀` odd prime `p`, `r ≥ 1`, `s : ℝ`, `p ∤ c`).** -/
theorem primeKirchhoffOp_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (f : ℕ → ℝ) (y : ℕ) :
    primeKirchhoffOp p c s r f (mulModPrimePow p c r y) =
      primeKirchhoffOp p 1 s r (fun x => f (mulModPrimePow p c r x)) y := by
  let Q : ℤ := (p : ℤ) ^ r
  let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
  have hpZ_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hz_mod : (((mulModPrimePow p c r y) % p ^ r : ℕ) : ℤ) = (c * ym) % Q := by
    have hlt : mulModPrimePow p c r y < p ^ r := intModPrimePow_lt hp.pos r _
    rw [Nat.mod_eq_of_lt hlt]
    unfold mulModPrimePow; rw [intModPrimePow_coe hp.pos]
    have hdm := Nat.div_add_mod y (p ^ r)
    have hy_Z : (y : ℤ) = ym + ((y / p ^ r : ℕ) : ℤ) * Q := by
      dsimp [ym, Q]; exact_mod_cast (by linarith : y = y % p ^ r + y / p ^ r * p ^ r)
    rw [hy_Z, show c * (ym + ((y / p ^ r : ℕ) : ℤ) * Q) = c * ym + (c * (y / p ^ r : ℕ)) * Q by ring,
      Int.add_mul_emod_self_right]
  let m : ℤ := (c * ym) / Q
  have hzm_eq : (c * ym) % Q = c * ym - m * Q := by
    have := Int.mul_ediv_add_emod (c * ym) Q; dsimp [m]; linarith
  have hz_mod' : (mulModPrimePow p c r y : ℤ) % (p : ℤ) ^ r = c * ym - m * Q := by
    have h1 : (mulModPrimePow p c r y : ℤ) % (p : ℤ) ^ r = ((mulModPrimePow p c r y % p ^ r : ℕ) : ℤ) := by
      rw [Int.natCast_emod]; push_cast; rfl
    exact h1.trans (hz_mod.trans hzm_eq)
  unfold primeKirchhoffOp; dsimp only; congr 1
  have hbij := sum_range_prime_affine_bij hp hc m (fun j =>
    ∑ a ∈ Finset.Icc 1 ((p - 1) * p ^ r),
      let num : ℤ := (2 : ℤ) ^ a * ((((mulModPrimePow p c r y % p ^ r : ℕ) : ℤ)) + (j : ℤ) * (p : ℤ) ^ r) - c
      if num % (p : ℤ) = 0 ∧ intModPrimePow p r (num / (p : ℤ)) % p ≠ 0 then
        primeStepWeight p s ((p - 1) * p ^ r) a * f (intModPrimePow p r (num / (p : ℤ)))
      else 0)
  rw [← hbij]
  refine Finset.sum_congr rfl fun j' _ => ?_
  let j : ℕ := ((m + (j' : ℤ) * c) % (p : ℤ)).toNat
  let t : ℤ := (m + (j' : ℤ) * c) / (p : ℤ)
  have hj_eq : (j : ℤ) = c * (j' : ℤ) + m - (p : ℤ) * t := by
    have hnn := Int.emod_nonneg (m + (j' : ℤ) * c) hpZ_ne
    have hdiv := Int.mul_ediv_add_emod (m + (j' : ℤ) * c) (p : ℤ)
    dsimp [j, t]; rw [Int.toNat_of_nonneg hnn]; linarith
  refine Finset.sum_congr rfl fun a _ => ?_
  set num₁ : ℤ := (2 : ℤ) ^ a * (ym + (j' : ℤ) * Q) - 1
  set num_c : ℤ := (2 : ℤ) ^ a * (((mulModPrimePow p c r y : ℤ) % (p : ℤ) ^ r) + (j : ℤ) * Q) - c
  have hnum_id : num_c = c * num₁ - (p : ℤ) * (t * (2 : ℤ) ^ a * Q) := by
    dsimp [num_c, num₁]; rw [hz_mod', hj_eq]; ring
  have hmodp_iff : num_c % (p : ℤ) = 0 ↔ num₁ % (p : ℤ) = 0 := by
    have hd_iff : (p : ℤ) ∣ num_c ↔ (p : ℤ) ∣ c * num₁ := by
      rw [hnum_id]; exact ⟨fun h => by
        have := dvd_add h (dvd_mul_right (p : ℤ) (t * (2 : ℤ) ^ a * Q))
        rwa [sub_add_cancel] at this,
        fun h => dvd_sub h (dvd_mul_right (p : ℤ) _)⟩
    constructor
    · intro h0
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (hd_iff.mp (Int.dvd_of_emod_eq_zero h0)) with h1 | h2
      · exact absurd (Int.emod_eq_zero_of_dvd h1) hc
      · exact Int.emod_eq_zero_of_dvd h2
    · intro h0; exact Int.emod_eq_zero_of_dvd (hd_iff.mpr (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h0) c))
  have hxc_eq : num₁ % (p : ℤ) = 0 →
      intModPrimePow p r (num_c / (p : ℤ)) = mulModPrimePow p c r (intModPrimePow p r (num₁ / (p : ℤ))) := by
    intro h1
    have hdiv_ok : num_c / (p : ℤ) = c * (num₁ / (p : ℤ)) - t * (2 : ℤ) ^ a * Q := by
      have hdm := Int.mul_ediv_add_emod num₁ (p : ℤ)
      rw [h1, add_zero] at hdm
      have hmul : num_c = (p : ℤ) * (c * (num₁ / (p : ℤ)) - t * (2 : ℤ) ^ a * Q) := by
        rw [hnum_id]
        calc c * num₁ - (p : ℤ) * (t * (2 : ℤ) ^ a * Q)
            = c * ((p : ℤ) * (num₁ / (p : ℤ))) - (p : ℤ) * (t * (2 : ℤ) ^ a * Q) := by rw [hdm]
          _ = (p : ℤ) * (c * (num₁ / (p : ℤ)) - t * (2 : ℤ) ^ a * Q) := by ring
      rw [hmul, Int.mul_ediv_cancel_left _ hpZ_ne]
    unfold mulModPrimePow
    rw [intModPrimePow_eq_iff hp.pos, hdiv_ok,
      show c * (num₁ / (p : ℤ)) - t * (2 : ℤ) ^ a * Q =
        c * (num₁ / (p : ℤ)) + (-(t * (2 : ℤ) ^ a)) * Q by ring,
      Int.add_mul_emod_self_right, Int.mul_emod c (intModPrimePow p r (num₁ / (p : ℤ)) : ℤ),
      intModPrimePow_coe hp.pos, Int.emod_emod, ← Int.mul_emod]
  change (if num_c % (p : ℤ) = 0 ∧ intModPrimePow p r (num_c / (p : ℤ)) % p ≠ 0 then
      primeStepWeight p s ((p - 1) * p ^ r) a * f (intModPrimePow p r (num_c / (p : ℤ)))
    else 0) =
    (if num₁ % (p : ℤ) = 0 ∧ intModPrimePow p r (num₁ / (p : ℤ)) % p ≠ 0 then
      primeStepWeight p s ((p - 1) * p ^ r) a *
        f (mulModPrimePow p c r (intModPrimePow p r (num₁ / (p : ℤ))))
    else 0)
  by_cases h1 : num₁ % (p : ℤ) = 0
  · have hxc := hxc_eq h1
    have hxp_iff : intModPrimePow p r (num_c / (p : ℤ)) % p ≠ 0 ↔
        intModPrimePow p r (num₁ / (p : ℤ)) % p ≠ 0 := by
      rw [hxc]; unfold mulModPrimePow; rw [intModPrimePow_mod_p hp.pos hr]
      constructor
      · intro hne h0; apply hne
        have hp_d : (p : ℤ) ∣ c * (intModPrimePow p r (num₁ / (p : ℤ)) : ℤ) :=
          dvd_mul_of_dvd_right (by exact_mod_cast Nat.dvd_of_mod_eq_zero h0) c
        rw [Int.emod_eq_zero_of_dvd hp_d]; rfl
      · intro hne h0; apply hne
        have hp_d : (p : ℤ) ∣ c * (intModPrimePow p r (num₁ / (p : ℤ)) : ℤ) :=
          Int.dvd_of_emod_eq_zero (by
            have := Int.emod_nonneg (c * (intModPrimePow p r (num₁ / (p : ℤ)) : ℤ)) hpZ_ne; omega)
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_d with hc_d | hx_d
        · exact absurd (Int.emod_eq_zero_of_dvd hc_d) hc
        · exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast hx_d)
    by_cases hx1 : intModPrimePow p r (num₁ / (p : ℤ)) % p ≠ 0
    · rw [ite_eq_left ⟨hmodp_iff.mpr h1, hxp_iff.mpr hx1⟩, ite_eq_left ⟨h1, hx1⟩, hxc]
    · rw [ite_eq_right (fun h => hx1 (hxp_iff.mp h.2)), ite_eq_right (fun h => hx1 h.2)]
  · rw [ite_eq_right (fun h => h1 (hmodp_iff.mp h.1)), ite_eq_right (fun h => h1 h.1)]

/-- Iterated `p ∤ c` conjugacy. -/
theorem primeKirchhoffOp_iterate_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((primeKirchhoffOp p c s r)^[n] f) (mulModPrimePow p c r y) =
        ((primeKirchhoffOp p 1 s r)^[n] (fun x => f (mulModPrimePow p c r x))) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        primeKirchhoffOp_odd_c_conjugacy hp hr hc]
      exact primeKirchhoffOp_congr_mod hp.pos
        (fun x _ _ => primeKirchhoffOp_iterate_odd_c_conjugacy hp hr hc n f x) y

end CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase

-- APAF Bioinformatics | GeneralPrimeKirchhoffOperatorBase.lean | Approved | 2026-12-26
