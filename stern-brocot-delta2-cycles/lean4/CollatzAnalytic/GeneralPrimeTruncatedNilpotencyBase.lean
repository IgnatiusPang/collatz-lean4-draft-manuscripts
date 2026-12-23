/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase

/-!
# General Odd-Prime Truncated Kirchhoff Operator: Nilpotency, Conjugacy, & `L^2` Pythagoras

Proves the universal `r`-step rank-`1` nilpotency, scaled mean conservation, odd-`c` (`p ∤ c`)
conjugacy, stationary eigenweight fixed-point identity, top-digit martingale consistency, and
`L^2` Pythagoras orthogonality for `primeTruncKirchhoffOp` across every odd prime `p ≥ 3`,
every step cap `A ≥ 1`, every level `r ≥ 1`, every `s > 0`, and every `c : ℤ` with `p ∤ c`.
-/

namespace CollatzAnalytic.GeneralPrimeTruncatedNilpotencyBase

open scoped BigOperators
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase

/-- **Universal `r = 1` Rank-`1` Formula (`∀` odd prime `p`, `A`, `s > 0`).** -/
theorem primeTruncKirchhoffOp_one_pos_one_formula {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (A : ℕ) {s : ℝ} (hs : 0 < s) (f : ℕ → ℝ) (y : ℕ) :
    primeTruncKirchhoffOp p 1 s A 1 f y =
      ((p : ℝ) ^ (s - 1) * (p - 1 : ℝ) * primeTruncCosetWeight p A s y) *
        primeCoprimeMean p 1 f := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hps : (p : ℝ) ^ s = (p : ℝ) * (p : ℝ) ^ (s - 1) := by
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
    intro a _
    set num₀ : ℤ := (2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1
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
    rw [sum_range_prime_affine_bij hp (two_pow_not_dvd_prime hp hp2 a) (num₀ / (p : ℤ))
      (fun k => if k % p ≠ 0 then f k else 0)]
    have hf_eq : ∑ k ∈ Finset.range p, (if k % p ≠ 0 then f k else 0) =
        ∑ x ∈ primeCoprimeClasses p 1, f x := by
      rw [← Finset.sum_filter]; congr 1; unfold primeCoprimeClasses; rw [pow_one]
    rw [hf_eq, hmean_eq]
  have hcond_a : ∀ a : ℕ,
      ((2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1) % (p : ℤ) = 0 ↔
        (2 : ZMod p) ^ a * (y : ZMod p) = 1 := fun a => by
    have hiff := ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1) p
    rw [← Int.dvd_iff_emod_eq_zero, ← hiff]; push_cast; rw [sub_eq_zero]
  unfold primeTruncKirchhoffOp; dsimp only; simp only [pow_one]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hrewrite : ∑ a ∈ Finset.Icc 1 A,
      (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
        (if ((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) % (p : ℤ) = 0 ∧
            intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)) % p ≠ 0
         then primeTruncStepWeight p s a *
              f (intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)))
         else 0) =
      ((1 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 A,
        if (2 : ZMod p) ^ a * (y : ZMod p) = 1 then primeTruncStepWeight p s a else 0) *
      ((p - 1 : ℝ) * primeCoprimeMean p 1 f) := by
    rw [← Finset.mul_sum, mul_assoc, Finset.sum_mul]
    refine congrArg ((1 / (p : ℝ)) * ·) (Finset.sum_congr rfl fun a _ => ?_)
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
           then primeTruncStepWeight p s a *
                f (intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)))
           else 0) =
          primeTruncStepWeight p s a *
            ∑ j ∈ Finset.range p,
              (if intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)) % p ≠ 0
               then f (intModPrimePow p 1 (((2 : ℤ) ^ a * (((y % p : ℕ) : ℤ) + (j : ℤ) * (p : ℤ)) - 1) / (p : ℤ)))
               else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha0]; simp only [true_and]; split_ifs <;> ring
      rw [hterm, hinner_j a ha0]
    · have hna0 : ((2 : ℤ) ^ a * ((y % p : ℕ) : ℤ) - 1) % (p : ℤ) ≠ 0 :=
        fun h => ha ((hcond_a a).mp h)
      rw [ite_eq_right ha, zero_mul]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => hna0 h.1)
  rw [hrewrite]; unfold primeTruncCosetWeight
  by_cases hy : y % p ≠ 0
  · rw [ite_eq_left hy]; unfold primeTruncStepWeight
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have hpull : ∑ a ∈ Finset.Icc 1 A,
        (if (2 : ZMod p) ^ a * (y : ZMod p) = 1 then (p : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a : ℝ))) else 0) =
        (p : ℝ) ^ s * ∑ a ∈ Finset.Icc 1 A,
          (if (2 : ZMod p) ^ a * (y : ZMod p) = 1 then (2 : ℝ) ^ (-(s * (a : ℝ))) else 0) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    have hcancel : (1 / (p : ℝ)) * ((p : ℝ) * (p : ℝ) ^ (s - 1)) = (p : ℝ) ^ (s - 1) := by
      field_simp [hp_ne]
    rw [hpull, hps, ← mul_assoc (1 / (p : ℝ)), hcancel]; ring
  · push Not at hy; rw [ite_eq_right (by simp [hy])]
    have hz : ∑ a ∈ Finset.Icc 1 A,
        (if (2 : ZMod p) ^ a * (y : ZMod p) = 1 then primeTruncStepWeight p s a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => ite_eq_right fun ha => by
        have hy0 : (y : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff y p).mpr (Nat.dvd_of_mod_eq_zero hy)
        rw [hy0, mul_zero] at ha; exact zero_ne_one ha
    rw [hz]; ring

lemma primeTruncKirchhoffWeight_one_pos_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (A : ℕ) {s : ℝ} (hs : 0 < s) (y : ℕ) :
    primeTruncKirchhoffWeight p 1 s A 1 y =
      ((p - 1 : ℝ) * ((2 : ℝ) ^ s - 1) / (1 - (2 : ℝ) ^ (-(s * (A : ℝ))))) *
        primeTruncCosetWeight p A s y := by
  have hmean1 : primeCoprimeMean p 1 (fun _ => (1 : ℝ)) = 1 := by
    unfold primeCoprimeMean
    have hne : ((primeCoprimeClasses p 1).card : ℝ) ≠ 0 := by
      rw [primeCoprimeClasses_card hp le_rfl]; simp only [Nat.sub_self, pow_zero, mul_one]
      exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
    simp [Finset.sum_const, nsmul_eq_mul, hne]
  have hps : (p : ℝ) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _).ne'
  have h2s : (2 : ℝ) ^ s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)).ne'
  unfold primeTruncKirchhoffWeight primeTruncKirchhoffEigenval
  simp only [Function.iterate_one, pow_one]
  rw [primeTruncKirchhoffOp_one_pos_one_formula hp hp2 A hs (fun _ => 1) y, hmean1, mul_one]
  field_simp [hps, h2s]

private lemma primeCoprimeMean_primeTruncKirchhoffOp_one_pos {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (A : ℕ) {s : ℝ} (hs : 0 < s) (f : ℕ → ℝ) :
    primeCoprimeMean p 1 (primeTruncKirchhoffOp p 1 s A 1 f) =
      primeTruncKirchhoffEigenval p A s * primeCoprimeMean p 1 f := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2
    ((Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr hp2.symm)
  have hu2_val : (2 : ZMod p) = (u2 : ZMod p) := by simp [u2]
  have hsum_coset : ∑ y ∈ primeCoprimeClasses p 1, primeTruncCosetWeight p A s y =
      ∑ a ∈ Finset.Icc 1 A, (2 : ℝ) ^ (-(s * (a : ℝ))) := by
    have hrew : ∑ y ∈ primeCoprimeClasses p 1, primeTruncCosetWeight p A s y =
        ∑ y ∈ primeCoprimeClasses p 1, ∑ a ∈ Finset.Icc 1 A,
          if (2 : ZMod p) ^ a * (y : ZMod p) = 1 then (2 : ℝ) ^ (-(s * (a : ℝ))) else 0 :=
      Finset.sum_congr rfl fun y hy => by
        unfold primeTruncCosetWeight; rw [ite_eq_left (mem_primeCoprimeClasses_iff.mp hy).2]
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    let y0 : ℕ := (((u2⁻¹ : (ZMod p)ˣ) ^ a : (ZMod p)ˣ) : ZMod p).val
    have hy0_lt : y0 < p := ZMod.val_lt _
    have hy0_nd : y0 % p ≠ 0 := by
      rw [Nat.mod_eq_of_lt hy0_lt]
      exact fun h0 => Units.ne_zero ((u2⁻¹ : (ZMod p)ˣ) ^ a) (by
        have hc : (y0 : ZMod p) = 0 := by rw [h0]; simp
        rwa [ZMod.natCast_zmod_val] at hc)
    have hy0_mem : y0 ∈ primeCoprimeClasses p 1 :=
      mem_primeCoprimeClasses_iff.mpr ⟨by rwa [pow_one], hy0_nd⟩
    have hy0_hit : (2 : ZMod p) ^ a * (y0 : ZMod p) = 1 := by
      dsimp only [y0]
      rw [ZMod.natCast_zmod_val, hu2_val, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
    rw [Finset.sum_eq_single y0]
    · exact ite_eq_left hy0_hit
    · intro y hy hne; refine ite_eq_right fun hh => hne ?_
      have h2ne : (2 : ZMod p) ^ a ≠ 0 := by
        rw [hu2_val, ← Units.val_pow_eq_pow_val]; exact Units.ne_zero _
      have hz : (y : ZMod p) = (y0 : ZMod p) := mul_left_cancel₀ h2ne (hh.trans hy0_hit.symm)
      have hv := congrArg ZMod.val hz
      have hylt : y < p := by simpa [pow_one] using (mem_primeCoprimeClasses_iff.mp hy).1
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hylt, Nat.mod_eq_of_lt hy0_lt] at hv
    · intro habs; exact absurd hy0_mem habs
  have hcard : ((primeCoprimeClasses p 1).card : ℝ) = (p - 1 : ℝ) := by
    rw [primeCoprimeClasses_card hp le_rfl]; simp
    rw [Nat.cast_sub hp.pos]; push_cast; ring
  have hne : (p - 1 : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  conv_lhs => unfold primeCoprimeMean
  simp_rw [primeTruncKirchhoffOp_one_pos_one_formula hp hp2 A hs f, ← Finset.sum_mul, ← Finset.mul_sum]
  change ((p : ℝ) ^ (s - 1) * (p - 1 : ℝ) *
      ∑ y ∈ primeCoprimeClasses p 1, primeTruncCosetWeight p A s y) *
      primeCoprimeMean p 1 f / ((primeCoprimeClasses p 1).card : ℝ) =
    primeTruncKirchhoffEigenval p A s * primeCoprimeMean p 1 f
  rw [hsum_coset, hcard, primeTruncKirchhoffEigenval_eq_sum hp.pos A hs]
  have hps : (p : ℝ) ^ (s - 1) = (1 / (p : ℝ)) * (p : ℝ) ^ s := by
    calc (p : ℝ) ^ (s - 1) = (p : ℝ) ^ (-1 + s) := by ring_nf
      _ = (p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ s := Real.rpow_add (by exact_mod_cast hp.pos) _ _
      _ = (1 / (p : ℝ)) * (p : ℝ) ^ s := by rw [Real.rpow_neg_one, one_div]
  have hpull : (1 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 A, primeTruncStepWeight p s a =
      (p : ℝ) ^ (s - 1) * ∑ a ∈ Finset.Icc 1 A, (2 : ℝ) ^ (-(s * (a : ℝ))) := by
    unfold primeTruncStepWeight; rw [← Finset.mul_sum, ← mul_assoc, hps]
  rw [hpull]; field_simp [hne, hp_ne]

/-- **Universal Scaled Mean Conservation (`∀` odd prime `p`, `A`, `r ≥ 1`, `s > 0`, `p ∤ c`).** -/
theorem primeTruncKirchhoffOp_preserves_mean_scaled {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A : ℕ} (hs : 0 < s) (hc : c % (p : ℤ) ≠ 0) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ f : ℕ → ℝ,
      primeCoprimeMean p r (primeTruncKirchhoffOp p c s A r f) =
        primeTruncKirchhoffEigenval p A s * primeCoprimeMean p r f
  | 0, hr, _ => by omega
  | 1, _, f => by
      rw [← primeCoprimeMean_conj hp le_rfl hc (primeTruncKirchhoffOp p c s A 1 f)]
      have hcongr : primeCoprimeMean p 1 (fun x => primeTruncKirchhoffOp p c s A 1 f (mulModPrimePow p c 1 x)) =
          primeCoprimeMean p 1 (primeTruncKirchhoffOp p 1 s A 1 (fun x => f (mulModPrimePow p c 1 x))) := by
        unfold primeCoprimeMean; congr 1
        exact Finset.sum_congr rfl fun x _ => primeTruncKirchhoffOp_odd_c_conjugacy hp le_rfl hc f x
      rw [hcongr, primeCoprimeMean_primeTruncKirchhoffOp_one_pos hp hp2 A hs,
        primeCoprimeMean_conj hp le_rfl hc f]
  | m + 2, _, f => by
      rw [← primeCoprimeMean_primeFibreAvg hp (by omega : 1 ≤ m + 1)]
      have hcomm : primeCoprimeMean p (m + 1)
          (primeFibreAvg p (m + 2) (primeTruncKirchhoffOp p c s A (m + 2) f)) =
          primeCoprimeMean p (m + 1)
            (primeTruncKirchhoffOp p c s A (m + 1) (primeFibreAvg p (m + 2) f)) := by
        unfold primeCoprimeMean; congr 1
        exact Finset.sum_congr rfl fun y _ =>
          primeFibreAvg_primeTruncKirchhoffOp_eq hp hp2 (by omega : 2 ≤ m + 2) f y
      rw [hcomm, primeTruncKirchhoffOp_preserves_mean_scaled hp hp2 hs hc (by omega : 1 ≤ m + 1),
        primeCoprimeMean_primeFibreAvg hp (by omega : 1 ≤ m + 1) f]

private lemma primeFibreAvg_iterate_truncOp {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hr : 2 ≤ r) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      primeFibreAvg p r ((primeTruncKirchhoffOp p c s A r)^[n] f) y =
        ((primeTruncKirchhoffOp p c s A (r - 1))^[n] (primeFibreAvg p r f)) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        primeFibreAvg_primeTruncKirchhoffOp_eq hp hp2 hr,
        show primeFibreAvg p r ((primeTruncKirchhoffOp p c s A r)^[n] f) =
          (primeTruncKirchhoffOp p c s A (r - 1))^[n] (primeFibreAvg p r f) from
          funext (primeFibreAvg_iterate_truncOp hp hp2 hr n f)]

/-- **Universal `r`-Step Rank-`1` Nilpotency (`∀` odd prime `p`, `A ≥ 1`, `r ≥ 1`, `s > 0`, `p ∤ c`).** -/
theorem primeTruncKirchhoffOp_iterate_r_eq_rank_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hc : c % (p : ℤ) ≠ 0) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((primeTruncKirchhoffOp p c s A r)^[r] f) y =
        (primeTruncKirchhoffEigenval p A s) ^ r *
          primeTruncKirchhoffWeight p c s A r y * primeCoprimeMean p r f
  | 0, hr, _, _ => by omega
  | 1, _, f, y => by
      have hmean1 : primeCoprimeMean p 1 (fun _ => (1 : ℝ)) = 1 := by
        unfold primeCoprimeMean
        have hne : ((primeCoprimeClasses p 1).card : ℝ) ≠ 0 := by
          rw [primeCoprimeClasses_card hp le_rfl]; simp only [Nat.sub_self, pow_zero, mul_one]
          exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
        simp [Finset.sum_const, nsmul_eq_mul, hne]
      have hmul : primeTruncKirchhoffOp p c s A 1 f y =
          primeTruncKirchhoffOp p c s A 1 (fun _ => 1) y * primeCoprimeMean p 1 f := by
        by_cases hy0 : y % p = 0
        · rw [primeTruncKirchhoffOp_zero_of_dvd_p le_rfl hc hy0,
            primeTruncKirchhoffOp_zero_of_dvd_p le_rfl hc hy0, zero_mul]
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
          rw [← primeTruncKirchhoffOp_mod_eq p c s A 1 f y,
            ← primeTruncKirchhoffOp_mod_eq p c s A 1 (fun _ => 1) y,
            show y % p ^ 1 = y % p by simp, ← hcw,
            primeTruncKirchhoffOp_odd_c_conjugacy hp le_rfl hc f w,
            primeTruncKirchhoffOp_odd_c_conjugacy hp le_rfl hc (fun _ => 1) w,
            primeTruncKirchhoffOp_one_pos_one_formula hp hp2 A hs _ w,
            primeTruncKirchhoffOp_one_pos_one_formula hp hp2 A hs _ w,
            hmean1, mul_one, primeCoprimeMean_conj hp le_rfl hc f]
      have hne : primeTruncKirchhoffEigenval p A s ≠ 0 :=
        (primeTruncKirchhoffEigenval_pos hp.pos hA hs).ne'
      unfold primeTruncKirchhoffWeight; simp only [Function.iterate_one, pow_one]
      rw [hmul]; field_simp [hne]
  | m + 2, _, f, y => by
      have hstep : ∀ g : ℕ → ℝ,
          ((primeTruncKirchhoffOp p c s A (m + 2))^[m + 2] g) y =
            primeTruncKirchhoffOp p c s A (m + 2)
              ((primeTruncKirchhoffOp p c s A (m + 1))^[m + 1] (primeFibreAvg p (m + 2) g)) y := fun g => by
        rw [Function.iterate_succ_apply',
          primeTruncKirchhoffOp_eq_of_primeFibreAvg hp hp2 (by omega : 2 ≤ m + 2),
          show primeFibreAvg p (m + 2) ((primeTruncKirchhoffOp p c s A (m + 2))^[m + 1] g) =
            (primeTruncKirchhoffOp p c s A (m + 1))^[m + 1] (primeFibreAvg p (m + 2) g) from
            funext (primeFibreAvg_iterate_truncOp hp hp2 (by omega : 2 ≤ m + 2) (m + 1) g)]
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
      have hf_eq : ((primeTruncKirchhoffOp p c s A (m + 2))^[m + 2] f) y =
          (primeTruncKirchhoffEigenval p A s) ^ (m + 1) * primeCoprimeMean p (m + 2) f *
            primeTruncKirchhoffOp p c s A (m + 2) (primeTruncKirchhoffWeight p c s A (m + 1)) y := by
        rw [hstep f]
        have heq : (primeTruncKirchhoffOp p c s A (m + 1))^[m + 1] (primeFibreAvg p (m + 2) f) =
            fun z => ((primeTruncKirchhoffEigenval p A s) ^ (m + 1) * primeCoprimeMean p (m + 2) f) *
              primeTruncKirchhoffWeight p c s A (m + 1) z := by
          funext z
          rw [primeTruncKirchhoffOp_iterate_r_eq_rank_one hp hp2 hA hs hc (by omega : 1 ≤ m + 1),
            primeCoprimeMean_primeFibreAvg hp (by omega : 1 ≤ m + 1) f]; ring
        rw [heq, primeTruncKirchhoffOp_smul]
      have h1_eq : ((primeTruncKirchhoffOp p c s A (m + 2))^[m + 2] (fun _ => 1)) y =
          (primeTruncKirchhoffEigenval p A s) ^ (m + 1) *
            primeTruncKirchhoffOp p c s A (m + 2) (primeTruncKirchhoffWeight p c s A (m + 1)) y := by
        rw [hstep (fun _ => 1), hfavg1]
        have heq : (primeTruncKirchhoffOp p c s A (m + 1))^[m + 1] (fun _ => 1) =
            fun z => (primeTruncKirchhoffEigenval p A s) ^ (m + 1) *
              primeTruncKirchhoffWeight p c s A (m + 1) z := by
          funext z
          rw [primeTruncKirchhoffOp_iterate_r_eq_rank_one hp hp2 hA hs hc (by omega : 1 ≤ m + 1),
            hmean1, mul_one]
        rw [heq, primeTruncKirchhoffOp_smul]
      have hne : (primeTruncKirchhoffEigenval p A s) ^ (m + 2) ≠ 0 :=
        pow_ne_zero _ (primeTruncKirchhoffEigenval_pos hp.pos hA hs).ne'
      unfold primeTruncKirchhoffWeight; rw [hf_eq, h1_eq, inv_pow]; field_simp [hne]

theorem primeTruncKirchhoffWeight_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ}
    {A r : ℕ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (y : ℕ) :
    primeTruncKirchhoffWeight p c s A r (mulModPrimePow p c r y) =
      primeTruncKirchhoffWeight p 1 s A r y := by
  unfold primeTruncKirchhoffWeight
  rw [primeTruncKirchhoffOp_iterate_odd_c_conjugacy hp hr hc r (fun _ => 1) y]

lemma primeTruncKirchhoffWeight_mod_eq (p : ℕ) (c : ℤ) (s : ℝ) (A : ℕ) {r : ℕ} (hr : 1 ≤ r) (y : ℕ) :
    primeTruncKirchhoffWeight p c s A r (y % p ^ r) = primeTruncKirchhoffWeight p c s A r y := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  unfold primeTruncKirchhoffWeight; rw [Function.iterate_succ_apply', primeTruncKirchhoffOp_mod_eq]

lemma primeCoprimeMean_primeTruncKirchhoffWeight {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) :
    primeCoprimeMean p r (primeTruncKirchhoffWeight p c s A r) = 1 := by
  have hiter : ∀ n : ℕ, ∀ f : ℕ → ℝ,
      primeCoprimeMean p r ((primeTruncKirchhoffOp p c s A r)^[n] f) =
        (primeTruncKirchhoffEigenval p A s) ^ n * primeCoprimeMean p r f := fun n => by
    induction n with
    | zero => intro f; simp
    | succ m ih =>
        intro f; rw [Function.iterate_succ_apply',
          primeTruncKirchhoffOp_preserves_mean_scaled hp hp2 hs hc hr, ih, pow_succ']; ring
  have h1 : primeCoprimeMean p r (fun _ => (1 : ℝ)) = 1 := by
    unfold primeCoprimeMean
    have hne : ((primeCoprimeClasses p r).card : ℝ) ≠ 0 := by
      rw [primeCoprimeClasses_card hp hr]
      exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)).ne'
    simp [Finset.sum_const, nsmul_eq_mul, hne]
  have hne : (primeTruncKirchhoffEigenval p A s) ^ r ≠ 0 :=
    pow_ne_zero _ (primeTruncKirchhoffEigenval_pos hp.pos hA hs).ne'
  unfold primeTruncKirchhoffWeight primeCoprimeMean
  rw [← Finset.mul_sum, mul_div_assoc]
  change (primeTruncKirchhoffEigenval p A s)⁻¹ ^ r *
      primeCoprimeMean p r ((primeTruncKirchhoffOp p c s A r)^[r] (fun _ => 1)) = 1
  rw [hiter, h1, mul_one, inv_pow, inv_mul_cancel₀ hne]

theorem primeTruncKirchhoffWeight_fixed {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (y : ℕ) :
    primeTruncKirchhoffOp p c s A r (primeTruncKirchhoffWeight p c s A r) y =
      primeTruncKirchhoffEigenval p A s * primeTruncKirchhoffWeight p c s A r y := by
  have hcomm : ((primeTruncKirchhoffOp p c s A r)^[r] (primeTruncKirchhoffOp p c s A r (fun _ => 1))) y =
      primeTruncKirchhoffOp p c s A r ((primeTruncKirchhoffOp p c s A r)^[r] (fun _ => 1)) y := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have hrk := primeTruncKirchhoffOp_iterate_r_eq_rank_one hp hp2 hA hs hc hr
    (primeTruncKirchhoffOp p c s A r (fun _ => 1)) y
  have hm1 : primeCoprimeMean p r (primeTruncKirchhoffOp p c s A r (fun _ => 1)) =
      primeTruncKirchhoffEigenval p A s := by
    rw [primeTruncKirchhoffOp_preserves_mean_scaled hp hp2 hs hc hr]
    have hne : ((primeCoprimeClasses p r).card : ℝ) ≠ 0 := by
      rw [primeCoprimeClasses_card hp hr]
      exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)).ne'
    simp [primeCoprimeMean, Finset.sum_const, nsmul_eq_mul, hne]
  rw [hm1] at hrk
  have hne : (primeTruncKirchhoffEigenval p A s) ^ r ≠ 0 :=
    pow_ne_zero _ (primeTruncKirchhoffEigenval_pos hp.pos hA hs).ne'
  have hw_def : primeTruncKirchhoffWeight p c s A r y =
      (primeTruncKirchhoffEigenval p A s ^ r)⁻¹ *
        ((primeTruncKirchhoffOp p c s A r)^[r] (fun _ => 1) y) := by
    unfold primeTruncKirchhoffWeight; rw [inv_pow]
  unfold primeTruncKirchhoffWeight; rw [primeTruncKirchhoffOp_smul, ← hcomm, hrk, inv_pow, hw_def]
  field_simp [hne]

theorem primeTruncKirchhoffWeight_primeFibreAvg {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (y : ℕ) :
    primeFibreAvg p (r + 1) (primeTruncKirchhoffWeight p c s A (r + 1)) y =
      primeTruncKirchhoffWeight p c s A r y := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have h1 : primeFibreAvg p (r + 1) (fun _ => (1 : ℝ)) = fun _ => 1 := by
    funext x; unfold primeFibreAvg; simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hp_ne]
  have hiter : ((primeTruncKirchhoffOp p c s A r)^[r + 1] (fun _ => 1)) y =
      primeTruncKirchhoffEigenval p A s * ((primeTruncKirchhoffOp p c s A r)^[r] (fun _ => 1)) y := by
    rw [Function.iterate_succ_apply']
    have hfix := primeTruncKirchhoffWeight_fixed hp hp2 hA hs hr hc y
    unfold primeTruncKirchhoffWeight at hfix; rw [primeTruncKirchhoffOp_smul] at hfix
    have hmul := congr_arg ((primeTruncKirchhoffEigenval p A s) ^ r * ·) hfix
    have hne : (primeTruncKirchhoffEigenval p A s) ^ r ≠ 0 :=
      pow_ne_zero _ (primeTruncKirchhoffEigenval_pos hp.pos hA hs).ne'
    simp only [inv_pow] at hmul; field_simp [hne] at hmul; linarith only [hmul]
  have hne : primeTruncKirchhoffEigenval p A s ≠ 0 :=
    (primeTruncKirchhoffEigenval_pos hp.pos hA hs).ne'
  unfold primeTruncKirchhoffWeight
  rw [primeFibreAvg_smul, primeFibreAvg_iterate_truncOp hp hp2 (by omega : 2 ≤ r + 1) (r + 1) (fun _ => 1) y,
    Nat.add_sub_cancel, h1, hiter, pow_succ']; field_simp [hne]

theorem primeTruncKirchhoffWeight_l2_pythagoras {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hc : c % (p : ℤ) ≠ 0) {r : ℕ} (hr : 1 ≤ r) :
    primeCoprimeMean p r (fun y => (primeTruncKirchhoffWeight p c s A r y) ^ 2) =
      primeCoprimeMean p 1 (fun y => (primeTruncKirchhoffWeight p c s A 1 y) ^ 2) +
        ∑ j ∈ Finset.Icc 2 r, primeCoprimeMean p j (fun y => (primeTruncTopDigitFluc p c s A j y) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩; clear hr
  induction m with
  | zero => simp
  | succ n ih =>
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
      have hmod_j : ∀ y₀ j : ℕ,
          primeTruncKirchhoffWeight p c s A (n + 1) (y₀ + j * p ^ (n + 1)) =
            primeTruncKirchhoffWeight p c s A (n + 1) y₀ := fun y₀ j => by
        rw [← primeTruncKirchhoffWeight_mod_eq p c s A (by omega), Nat.add_mul_mod_self_right,
          primeTruncKirchhoffWeight_mod_eq p c s A (by omega)]
      have hcross : ∑ y ∈ primeCoprimeClasses p (n + 2),
          primeTruncKirchhoffWeight p c s A (n + 1) y * primeTruncTopDigitFluc p c s A (n + 2) y = 0 := by
        rw [sum_primeCoprimeClasses_succ hp (by omega : 1 ≤ n + 1)]
        refine Finset.sum_eq_zero fun y₀ hy₀ => ?_
        have hfa := primeTruncKirchhoffWeight_primeFibreAvg hp hp2 hA hs (by omega : 1 ≤ n + 1) hc y₀
        unfold primeFibreAvg at hfa
        rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt (mem_primeCoprimeClasses_iff.mp hy₀).1] at hfa
        have hsum_w : ∑ j ∈ Finset.range p,
            primeTruncKirchhoffWeight p c s A (n + 2) (y₀ + j * p ^ (n + 1)) =
            (p : ℝ) * primeTruncKirchhoffWeight p c s A (n + 1) y₀ := by
          have := congrArg ((p : ℝ) * ·) hfa; field_simp [hp_ne] at this; linarith only [this]
        have hterm : ∀ j ∈ Finset.range p,
            primeTruncKirchhoffWeight p c s A (n + 1) (y₀ + j * p ^ (n + 1)) *
              primeTruncTopDigitFluc p c s A (n + 2) (y₀ + j * p ^ (n + 1)) =
            primeTruncKirchhoffWeight p c s A (n + 1) y₀ *
              (primeTruncKirchhoffWeight p c s A (n + 2) (y₀ + j * p ^ (n + 1)) -
                primeTruncKirchhoffWeight p c s A (n + 1) y₀) := fun j _ => by
          unfold primeTruncTopDigitFluc; simp only [show n + 2 - 1 = n + 1 by omega]; rw [hmod_j]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
          hsum_w, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_self, mul_zero]
      have hsq : ∀ y : ℕ, (primeTruncKirchhoffWeight p c s A (n + 2) y) ^ 2 =
          (primeTruncKirchhoffWeight p c s A (n + 1) y) ^ 2 +
          2 * (primeTruncKirchhoffWeight p c s A (n + 1) y * primeTruncTopDigitFluc p c s A (n + 2) y) +
          (primeTruncTopDigitFluc p c s A (n + 2) y) ^ 2 := fun y => by
        unfold primeTruncTopDigitFluc; simp only [show n + 2 - 1 = n + 1 by omega]; ring
      have hlift : ∑ y ∈ primeCoprimeClasses p (n + 2), (primeTruncKirchhoffWeight p c s A (n + 1) y) ^ 2 =
          (p : ℝ) * ∑ y₀ ∈ primeCoprimeClasses p (n + 1), (primeTruncKirchhoffWeight p c s A (n + 1) y₀) ^ 2 := by
        rw [sum_primeCoprimeClasses_succ hp (by omega : 1 ≤ n + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        have hconst : ∑ j ∈ Finset.range p, (primeTruncKirchhoffWeight p c s A (n + 1) (y₀ + j * p ^ (n + 1))) ^ 2 =
            ∑ _j ∈ Finset.range p, (primeTruncKirchhoffWeight p c s A (n + 1) y₀) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [hmod_j]
        rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcard : ((primeCoprimeClasses p (n + 2)).card : ℝ) =
          (p : ℝ) * ((primeCoprimeClasses p (n + 1)).card : ℝ) := by
        rw [primeCoprimeClasses_card hp (by omega : 1 ≤ n + 2),
          primeCoprimeClasses_card hp (by omega : 1 ≤ n + 1)]
        simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
        push_cast; rw [pow_succ']; ring
      have hne : ((primeCoprimeClasses p (n + 1)).card : ℝ) ≠ 0 := by
        rw [primeCoprimeClasses_card hp (by omega : 1 ≤ n + 1)]
        exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)).ne'
      have hstep : primeCoprimeMean p (n + 2) (fun y => (primeTruncKirchhoffWeight p c s A (n + 2) y) ^ 2) =
          primeCoprimeMean p (n + 1) (fun y => (primeTruncKirchhoffWeight p c s A (n + 1) y) ^ 2) +
            primeCoprimeMean p (n + 2) (fun y => (primeTruncTopDigitFluc p c s A (n + 2) y) ^ 2) := by
        unfold primeCoprimeMean
        simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero, hlift]
        rw [hcard]; field_simp [hne, hp_ne]
      rw [hstep, ih, show Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]; ring

end CollatzAnalytic.GeneralPrimeTruncatedNilpotencyBase

-- APAF Bioinformatics | GeneralPrimeTruncatedNilpotencyBase.lean | Approved | 2026-12-23
