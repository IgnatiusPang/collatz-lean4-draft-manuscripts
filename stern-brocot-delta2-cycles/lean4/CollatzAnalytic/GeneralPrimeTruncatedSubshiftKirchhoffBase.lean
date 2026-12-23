/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore

/-!
# General Odd-Prime Truncated `0^A`-Free Kirchhoff Operator `K_{p, r}^{(c, A)}(s)` (Base Theory)

Combines `GeneralPrimeKirchhoffOperatorBase` / `GeneralPrimeKirchhoffOperatorCore` (`#625`) with
the bounded-valuation (`1 ≤ a ≤ A`) truncation of `TruncatedSubshiftKirchhoffBase` (`#626`) for
every odd prime `p ≥ 3`, every step cap `A ≥ 1`, every level `r ≥ 1`, every real `s > 0`, and
every `c : ℤ` with `p ∤ c`:

1. Exact closed-form eigenvalue `λ_p^{(A)}(s) = p^(s - 1) * (1 - 2^(-s * A)) / (2^s - 1)`
   (`1 - 2^(-A)` at `s = 1`, independent of `p`), strict dominance `< λ_p(s)`, and limit as `A → ∞`.
2. Top-digit fibre factorisation (`primeTruncKirchhoffOp_eq_of_primeFibreAvg`) and exact
   term-by-term projection commutation (`primeFibreAvg_primeTruncKirchhoffOp_eq`).
3. Universal `p ∤ c` automorphism conjugacy (`primeTruncKirchhoffOp_odd_c_conjugacy`) and
   pointwise dominance by `#625` (`primeTruncKirchhoffOp_le_full`).
-/

namespace CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase

open scoped BigOperators
open Filter
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore

/-! ## 1. Core Definitions, Finite-Sum Eigenvalue, & Limit to `#625` -/

/-- Exact truncated step weight `p^s * 2^(-s * a)` for `0^A`-free odd-prime transitions. -/
noncomputable def primeTruncStepWeight (p : ℕ) (s : ℝ) (a : ℕ) : ℝ :=
  (p : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a : ℝ)))

/-- General odd-prime truncated backward Kirchhoff operator `K_{p, r}^{(c, A)}(s)`. -/
noncomputable def primeTruncKirchhoffOp (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  let Q : ℤ := (p : ℤ) ^ r
  let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
  (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
    ∑ a ∈ Finset.Icc 1 A,
      let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
      if num % (p : ℤ) = 0 ∧ (intModPrimePow p r (num / (p : ℤ))) % p ≠ 0 then
        primeTruncStepWeight p s a * f (intModPrimePow p r (num / (p : ℤ)))
      else 0

/-- Exact closed-form eigenvalue `λ_p^{(A)}(s) = p^(s - 1) * (1 - 2^(-s * A)) / (2^s - 1)`. -/
noncomputable def primeTruncKirchhoffEigenval (p A : ℕ) (s : ℝ) : ℝ :=
  (p : ℝ) ^ (s - 1) * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / ((2 : ℝ) ^ s - 1)

/-- Normalised stationary eigenweight `h_{p, r}^{(c, s, A)}`. -/
noncomputable def primeTruncKirchhoffWeight (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ) (y : ℕ) : ℝ :=
  (primeTruncKirchhoffEigenval p A s)⁻¹ ^ r * ((primeTruncKirchhoffOp p c s A r)^[r] (fun _ => 1) y)

/-- Level-`r` top-digit fluctuation `Δh_{p, r}^{(c, s, A)}`. -/
noncomputable def primeTruncTopDigitFluc (p : ℕ) (c : ℤ) (s : ℝ) (A r y : ℕ) : ℝ :=
  primeTruncKirchhoffWeight p c s A r y - primeTruncKirchhoffWeight p c s A (r - 1) y

/-- Smooth continuation `g_{p, A}(s) = (1 / p) ∑_{a=1}^A (p / 2^a)^s` defined at all `s : ℝ`. -/
noncomputable def primeTruncEigFn (p A : ℕ) (s : ℝ) : ℝ :=
  (1 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 A, ((p : ℝ) / (2 : ℝ) ^ a) ^ s

/-- Exact `r = 1` truncated coset weight on `(ZMod p)ˣ`. -/
noncomputable def primeTruncCosetWeight (p A : ℕ) (s : ℝ) (y : ℕ) : ℝ :=
  if y % p ≠ 0 then
    ∑ a ∈ Finset.Icc 1 A,
      if (2 : ZMod p) ^ a * (y : ZMod p) = 1 then (2 : ℝ) ^ (-(s * (a : ℝ))) else 0
  else 0

lemma primeTruncStepWeight_pos {p : ℕ} (hp : 0 < p) (s : ℝ) (a : ℕ) :
    0 < primeTruncStepWeight p s a := by
  unfold primeTruncStepWeight
  exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp) _)
    (Real.rpow_pos_of_pos (by norm_num) _)

lemma primeTruncStepWeight_eq_ratio {p : ℕ} (hp : 0 < p) (s : ℝ) (a : ℕ) :
    (1 / (p : ℝ)) * primeTruncStepWeight p s a = (1 / (p : ℝ)) * ((p : ℝ) / (2 : ℝ) ^ a) ^ s := by
  unfold primeTruncStepWeight
  rw [Real.div_rpow (by exact_mod_cast hp.le) (by positivity),
    ← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm (a : ℝ) s, ← div_eq_mul_inv]

lemma primeTruncKirchhoffEigenval_eq_sum {p : ℕ} (hp : 0 < p) (A : ℕ) {s : ℝ} (hs : 0 < s) :
    primeTruncKirchhoffEigenval p A s =
      (1 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 A, primeTruncStepWeight p s a := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  set q : ℝ := (2 : ℝ) ^ (-s)
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (inv_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
      (Real.one_lt_rpow (by norm_num) hs)
  have hsum_q : ∑ a ∈ Finset.Icc 1 A, q ^ a = q * (1 - q ^ A) / (1 - q) := by
    have h1 : ∑ a ∈ Finset.Icc 1 A, q ^ a = ∑ k ∈ Finset.range A, q * q ^ k := by
      rw [show Finset.Icc 1 A = (Finset.range A).image (· + 1) by
        ext a; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨a - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega]
      rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    rw [h1, ← Finset.mul_sum, geom_sum_eq hq_lt1.ne]
    field_simp [show q - 1 ≠ 0 by linarith, show 1 - q ≠ 0 by linarith]; ring
  have hrew : ∀ a : ℕ, (2 : ℝ) ^ (-(s * (a : ℝ))) = q ^ a := fun a => by
    dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) a,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
  have hq_frac : q / (1 - q) = 1 / ((2 : ℝ) ^ s - 1) := by
    have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2m1 : (2 : ℝ) ^ s - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)).ne'
    rw [show q = ((2 : ℝ) ^ s)⁻¹ from Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) s]
    field_simp [h2s, h2m1]
  have hps : (1 / (p : ℝ)) * (p : ℝ) ^ s = (p : ℝ) ^ (s - 1) := by
    calc (1 / (p : ℝ)) * (p : ℝ) ^ s
        = (p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ s := by rw [Real.rpow_neg_one, one_div]
      _ = (p : ℝ) ^ (-1 + s) := (Real.rpow_add hp_pos _ _).symm
      _ = (p : ℝ) ^ (s - 1) := by ring_nf
  unfold primeTruncStepWeight primeTruncKirchhoffEigenval
  simp_rw [hrew, ← Finset.mul_sum]
  rw [hsum_q, (hrew A).symm, ← mul_assoc, hps]
  have hmul : (p : ℝ) ^ (s - 1) * (q * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / (1 - q)) =
      (p : ℝ) ^ (s - 1) * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) * (q / (1 - q)) := by ring
  rw [hmul, hq_frac]; ring

lemma primeTruncKirchhoffEigenval_eq_eigFn {p : ℕ} (hp : 0 < p) (A : ℕ) {s : ℝ} (hs : 0 < s) :
    primeTruncKirchhoffEigenval p A s = primeTruncEigFn p A s := by
  rw [primeTruncKirchhoffEigenval_eq_sum hp A hs, Finset.mul_sum]
  unfold primeTruncEigFn; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => primeTruncStepWeight_eq_ratio hp s a

lemma primeTruncKirchhoffEigenval_pos {p A : ℕ} (hp : 0 < p) (hA : 1 ≤ A) {s : ℝ} (hs : 0 < s) :
    0 < primeTruncKirchhoffEigenval p A s := by
  rw [primeTruncKirchhoffEigenval_eq_sum hp A hs]
  exact mul_pos (div_pos one_pos (by exact_mod_cast hp))
    (Finset.sum_pos (fun a _ => primeTruncStepWeight_pos hp s a)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hA⟩⟩)

lemma primeTruncKirchhoffEigenval_at_one (p A : ℕ) :
    primeTruncKirchhoffEigenval p A 1 = 1 - (2 : ℝ) ^ (-(A : ℝ)) := by
  unfold primeTruncKirchhoffEigenval; norm_num

lemma primeTruncKirchhoffEigenval_lt_full {p : ℕ} (hp : 0 < p) (A : ℕ) {s : ℝ} (hs : 0 < s) :
    primeTruncKirchhoffEigenval p A s < primeKirchhoffEigenval p s := by
  unfold primeTruncKirchhoffEigenval primeKirchhoffEigenval
  have hden : 0 < (2 : ℝ) ^ s - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)
  have hpp : 0 < (p : ℝ) ^ (s - 1) := Real.rpow_pos_of_pos (by exact_mod_cast hp) _
  have h2p : 0 < (2 : ℝ) ^ (-(s * (A : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  exact div_lt_div_of_pos_right (by nlinarith) hden

lemma tendsto_primeTruncKirchhoffEigenval (p : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun A : ℕ => primeTruncKirchhoffEigenval p A s) atTop
      (nhds (primeKirchhoffEigenval p s)) := by
  have hq0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-s) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq1 : (2 : ℝ) ^ (-s) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (inv_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
      (Real.one_lt_rpow (by norm_num) hs)
  have hpow : Tendsto (fun A : ℕ => (2 : ℝ) ^ (-(s * (A : ℝ)))) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).congr fun A => by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) A,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
  have h1 : Tendsto (fun A : ℕ =>
      (p : ℝ) ^ (s - 1) * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / ((2 : ℝ) ^ s - 1))
      atTop (nhds ((p : ℝ) ^ (s - 1) * (1 - 0) / ((2 : ℝ) ^ s - 1))) :=
    ((hpow.const_sub 1).const_mul _).div_const _
  simpa [primeTruncKirchhoffEigenval, primeKirchhoffEigenval] using h1

/-! ## 2. Basic Properties, Fibre Factorisation, & Projection Commutation -/

lemma primeTruncKirchhoffOp_mod_eq (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    primeTruncKirchhoffOp p c s A r f (y % p ^ r) = primeTruncKirchhoffOp p c s A r f y := by
  simp only [primeTruncKirchhoffOp, Nat.mod_mod]

lemma primeTruncKirchhoffOp_zero_of_dvd_p {p : ℕ} {c : ℤ} {s : ℝ} {A r y : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (hy : y % p = 0) (f : ℕ → ℝ) :
    primeTruncKirchhoffOp p c s A r f y = 0 := by
  unfold primeTruncKirchhoffOp; dsimp only
  have hpQ : (p : ℤ) ∣ (p : ℤ) ^ r := dvd_pow_self (p : ℤ) (by omega)
  have hym : ((y % p ^ r : ℕ) : ℤ) % (p : ℤ) = 0 := by
    have : (y % p ^ r) % p = 0 := by rw [Nat.mod_mod_of_dvd y (dvd_pow_self p (by omega)), hy]
    exact_mod_cast this
  rw [Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_, mul_zero]
  have hnd : ((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) % (p : ℤ) ≠ 0 := by
    have ht : (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) % (p : ℤ) = 0 := by
      rw [Int.add_emod, hym, Int.mul_emod, Int.emod_eq_zero_of_dvd hpQ]; simp
    intro h0
    have hd : (p : ℤ) ∣ -c := by
      have h1 : (((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) -
          (2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r)) = -c := by ring
      have hd1 : (p : ℤ) ∣ (2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) :=
        dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero ht) _
      rw [← h1]
      exact dvd_sub (Int.dvd_of_emod_eq_zero h0) hd1
    exact hc (Int.emod_eq_zero_of_dvd (dvd_neg.mp hd))
  simp only [hnd, false_and, ↓reduceIte]

lemma primeTruncKirchhoffOp_smul (p : ℕ) (c : ℤ) (s : ℝ) (A r : ℕ) (α : ℝ) (f : ℕ → ℝ) (y : ℕ) :
    primeTruncKirchhoffOp p c s A r (fun x => α * f x) y =
      α * primeTruncKirchhoffOp p c s A r f y := by
  unfold primeTruncKirchhoffOp; dsimp only
  have hterm : ∀ j a : ℕ,
      (if ((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) % (p : ℤ) = 0 ∧
          intModPrimePow p r (((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ)) % p ≠ 0
       then primeTruncStepWeight p s a *
            (α * f (intModPrimePow p r (((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ))))
       else 0) =
      α * (if ((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) % (p : ℤ) = 0 ∧
          intModPrimePow p r (((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ)) % p ≠ 0
       then primeTruncStepWeight p s a *
            f (intModPrimePow p r (((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ)))
       else 0) := fun _ _ => by split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

lemma primeTruncKirchhoffOp_congr_mod {p : ℕ} (hp : 0 < p) {c : ℤ} {s : ℝ} {A r : ℕ}
    {f g : ℕ → ℝ} (hfg : ∀ x < p ^ r, x % p ≠ 0 → f x = g x) (y : ℕ) :
    primeTruncKirchhoffOp p c s A r f y = primeTruncKirchhoffOp p c s A r g y := by
  unfold primeTruncKirchhoffOp; dsimp only; congr 1
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs with h
  · rw [hfg _ (intModPrimePow_lt hp r _) h.2]
  · rfl

lemma primeTruncKirchhoffOp_eq_sum_fibreAvg {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    primeTruncKirchhoffOp p c s A r f y =
      ∑ a ∈ Finset.Icc 1 A,
        let num₀ : ℤ := (2 : ℤ) ^ a * ((y % p ^ r : ℕ) : ℤ) - c
        if num₀ % (p : ℤ) = 0 ∧ (intModPrimePow p r (num₀ / (p : ℤ))) % p ≠ 0 then
          primeTruncStepWeight p s a *
            primeFibreAvg p r f (intModPrimePow p r (num₀ / (p : ℤ)))
        else 0 := by
  unfold primeTruncKirchhoffOp; dsimp only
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
          primeTruncStepWeight p s a *
            f (intModPrimePow p r (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)))
         else 0) =
        primeTruncStepWeight p s a *
          ∑ j ∈ Finset.range p,
            f (intModPrimePow p r (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ite_eq_left hcond
    rw [hcongr]
    have hswap : (1 / (p : ℝ)) * (primeTruncStepWeight p s a *
        ∑ j ∈ Finset.range p,
          f (intModPrimePow p r (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)))) =
        primeTruncStepWeight p s a *
        ((1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
          f (intModPrimePow p r (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)))) := by
      ring
    rw [hswap, sum_top_digit_shift_prime hp hp2 hr f (num₀ / (p : ℤ)) a]
  · simp_rw [hmodp_eq, hxp_eq]
    rw [ite_eq_right hcond, Finset.sum_eq_zero (fun _ _ => ite_eq_right hcond), mul_zero]

/-- **Universal Top-Digit Fibre Factorisation (`∀` odd prime `p`, `r ≥ 2`, `A`, `s`, `c`).** -/
theorem primeTruncKirchhoffOp_eq_of_primeFibreAvg {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    primeTruncKirchhoffOp p c s A r f y =
      primeTruncKirchhoffOp p c s A r (primeFibreAvg p r f) y := by
  rw [primeTruncKirchhoffOp_eq_sum_fibreAvg hp hp2 hr f y,
    primeTruncKirchhoffOp_eq_sum_fibreAvg hp hp2 hr (primeFibreAvg p r f) y]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [primeFibreAvg_idem hp.pos]

/-- **Universal Exact Projection Commutation (`∀` odd prime `p`, `r ≥ 2`, `A`, `s`, `c`).** -/
theorem primeFibreAvg_primeTruncKirchhoffOp_eq {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    primeFibreAvg p r (primeTruncKirchhoffOp p c s A r f) y =
      primeTruncKirchhoffOp p c s A (r - 1) (primeFibreAvg p r f) y := by
  let Q' : ℕ := p ^ (r - 1)
  have hQ'_pos : 0 < Q' := pow_pos hp.pos (r - 1)
  have hQ_eq : p ^ r = p * Q' := by
    dsimp [Q']; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hstep : ∀ z : ℕ, primeTruncKirchhoffOp p c s A r f z =
      ∑ a ∈ Finset.Icc 1 A,
        let num₀ : ℤ := (2 : ℤ) ^ a * ((z % p ^ r : ℕ) : ℤ) - c
        if num₀ % (p : ℤ) = 0 ∧ (intModPrimePow p (r - 1) (num₀ / (p : ℤ))) % p ≠ 0 then
          primeTruncStepWeight p s a *
            primeFibreAvg p r f (intModPrimePow p (r - 1) (num₀ / (p : ℤ)))
        else 0 := fun z => by
    rw [primeTruncKirchhoffOp_eq_sum_fibreAvg hp hp2 hr f z]
    refine Finset.sum_congr rfl fun a _ => ?_
    set num₀ : ℤ := (2 : ℤ) ^ a * ((z % p ^ r : ℕ) : ℤ) - c
    have hmod_x : intModPrimePow p r (num₀ / (p : ℤ)) % p ^ (r - 1) =
        intModPrimePow p (r - 1) (num₀ / (p : ℤ)) :=
      intModPrimePow_mod_eq hp.pos (by omega) _
    have hp_eq : intModPrimePow p r (num₀ / (p : ℤ)) % p =
        intModPrimePow p (r - 1) (num₀ / (p : ℤ)) % p := by
      rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : r - 1 ≠ 0)), hmod_x]
    have hfa_eq : primeFibreAvg p r f (intModPrimePow p r (num₀ / (p : ℤ))) =
        primeFibreAvg p r f (intModPrimePow p (r - 1) (num₀ / (p : ℤ))) := by
      rw [← primeFibreAvg_mod_eq p r f, hmod_x]
    dsimp only; rw [hp_eq, hfa_eq]
  unfold primeFibreAvg; congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hlt : y % Q' + j * Q' < p ^ r := by
    have := Nat.mod_lt y hQ'_pos; have := Finset.mem_range.mp hj; rw [hQ_eq]; nlinarith
  rw [hstep (y % Q' + j * Q'), Nat.mod_eq_of_lt hlt]
  refine Finset.sum_congr rfl fun _ _ => ?_
  push_cast; rfl

/-! ## 3. Universal `p ∤ c` Automorphism Conjugacy -/

/-- **Universal `p ∤ c` Automorphism Conjugacy (`∀` odd prime `p`, `r ≥ 1`, `A`, `s`, `p ∤ c`).** -/
theorem primeTruncKirchhoffOp_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {A r : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (f : ℕ → ℝ) (y : ℕ) :
    primeTruncKirchhoffOp p c s A r f (mulModPrimePow p c r y) =
      primeTruncKirchhoffOp p 1 s A r (fun x => f (mulModPrimePow p c r x)) y := by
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
  unfold primeTruncKirchhoffOp; dsimp only; congr 1
  have hbij := sum_range_prime_affine_bij hp hc m (fun j =>
    ∑ a ∈ Finset.Icc 1 A,
      let num : ℤ := (2 : ℤ) ^ a * ((((mulModPrimePow p c r y % p ^ r : ℕ) : ℤ)) + (j : ℤ) * (p : ℤ) ^ r) - c
      if num % (p : ℤ) = 0 ∧ intModPrimePow p r (num / (p : ℤ)) % p ≠ 0 then
        primeTruncStepWeight p s a * f (intModPrimePow p r (num / (p : ℤ)))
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
      primeTruncStepWeight p s a * f (intModPrimePow p r (num_c / (p : ℤ)))
    else 0) =
    (if num₁ % (p : ℤ) = 0 ∧ intModPrimePow p r (num₁ / (p : ℤ)) % p ≠ 0 then
      primeTruncStepWeight p s a *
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

lemma primeTruncKirchhoffOp_iterate_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ}
    {A r : ℕ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((primeTruncKirchhoffOp p c s A r)^[n] f) (mulModPrimePow p c r y) =
        ((primeTruncKirchhoffOp p 1 s A r)^[n] (fun x => f (mulModPrimePow p c r x))) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        primeTruncKirchhoffOp_odd_c_conjugacy hp hr hc]
      exact primeTruncKirchhoffOp_congr_mod hp.pos
        (fun x _ _ => primeTruncKirchhoffOp_iterate_odd_c_conjugacy hp hr hc n f x) y

/-! ## 4. Universal Pointwise Dominance by `#625` (`primeTruncKirchhoffOp_le_full`) -/

/-- **Pointwise Dominance (`K_{p, r}^{(c, A)}(s) f ≤ K_{p, r}^{(c)}(s) f` for all `f ≥ 0`).** -/
theorem primeTruncKirchhoffOp_le_full {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hs : 0 < s) {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (y : ℕ) :
    primeTruncKirchhoffOp p c s A r f y ≤ primeKirchhoffOp p c s r f y := by
  let P : ℕ := (p - 1) * p ^ r
  have hP : 1 ≤ P := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos r)
  let Q : ℤ := (p : ℤ) ^ r
  let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
  have hpZ_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  unfold primeTruncKirchhoffOp primeKirchhoffOp; dsimp only
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
    (div_nonneg zero_le_one (by exact_mod_cast hp.pos.le))
  let g : ℕ → ℝ := fun a =>
    let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
    if num % (p : ℤ) = 0 ∧ intModPrimePow p r (num / (p : ℤ)) % p ≠ 0 then
      f (intModPrimePow p r (num / (p : ℤ)))
    else 0
  have hg_per : ∀ a : ℕ, g (a + P) = g a := fun a => by
    have h2P : ((2 : ℤ) ^ P) % ((p : ℤ) * Q) = 1 := by
      have h := two_pow_totient_mod_prime_pow hp hp2 (by omega : 1 ≤ r + 1)
      have hpe : P = (p - 1) * p ^ (r + 1 - 1) := by simp [P]
      have h3Q : (p : ℤ) * Q = (p : ℤ) ^ (r + 1) := by dsimp [Q]; rw [pow_succ']
      rw [h3Q]; exact_mod_cast (by rw [← hpe] at h; exact h : 2 ^ P % p ^ (r + 1) = 1)
    set k : ℤ := ((2 : ℤ) ^ P) / ((p : ℤ) * Q)
    have h2P_eq : (2 : ℤ) ^ P = 1 + k * ((p : ℤ) * Q) := by
      have hdm := Int.mul_ediv_add_emod ((2 : ℤ) ^ P) ((p : ℤ) * Q)
      rw [h2P] at hdm; dsimp [k]; linarith
    have hnum_eq : (2 : ℤ) ^ (a + P) * (ym + (j : ℤ) * Q) - c =
        ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) +
          (p : ℤ) * (k * (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) * Q) := by
      rw [pow_add, h2P_eq]; ring
    dsimp [g]; rw [hnum_eq, Int.add_mul_emod_self_left,
      Int.add_mul_ediv_left _ _ hpZ_ne, intModPrimePow_add_mul]
  have hwt_l : ∀ a : ℕ, (if ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) % (p : ℤ) = 0 ∧
      intModPrimePow p r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / (p : ℤ)) % p ≠ 0
      then primeTruncStepWeight p s a * f (intModPrimePow p r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / (p : ℤ)))
      else 0) = primeTruncStepWeight p s a * g a := fun _ => by dsimp [g]; split_ifs <;> ring
  have hwt_r : ∀ a : ℕ, (if ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) % (p : ℤ) = 0 ∧
      intModPrimePow p r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / (p : ℤ)) % p ≠ 0
      then primeStepWeight p s P a * f (intModPrimePow p r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / (p : ℤ)))
      else 0) = primeStepWeight p s P a * g a := fun _ => by dsimp [g]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun a _ => hwt_l a, Finset.sum_congr rfl fun a _ => hwt_r a]
  let K : ℕ := A / P + 1
  have hsub : Finset.Icc 1 A ⊆ Finset.Icc 1 (K * P) :=
    Finset.Icc_subset_Icc_right (by
      have hdm := Nat.div_add_mod A P; have hlt := Nat.mod_lt A hP; dsimp [K]; nlinarith)
  have hg_nn : ∀ a : ℕ, 0 ≤ g a := fun a => by dsimp [g]; split_ifs; exact hf _; exact le_rfl
  have hle1 : ∑ a ∈ Finset.Icc 1 A, primeTruncStepWeight p s a * g a ≤
      ∑ a ∈ Finset.Icc 1 (K * P), primeTruncStepWeight p s a * g a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      mul_nonneg (primeTruncStepWeight_pos hp.pos s a).le (hg_nn a)
  have hblock : ∑ a ∈ Finset.Icc 1 (K * P), primeTruncStepWeight p s a * g a =
      ∑ a₀ ∈ Finset.Icc 1 P,
        (∑ m ∈ Finset.range K, (2 : ℝ) ^ (-(s * (P : ℝ) * (m : ℝ)))) *
          ((p : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a₀ : ℝ))) * g a₀) := by
    have hbi : Finset.Icc 1 (K * P) =
        (Finset.Icc 1 P).biUnion (fun a₀ => (Finset.range K).image (fun m => a₀ + m * P)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨ha1, haK⟩
        refine ⟨(a - 1) % P + 1, ⟨by omega, by have := Nat.mod_lt (a - 1) hP; omega⟩,
          (a - 1) / P, (Nat.div_lt_iff_lt_mul hP).mpr (by omega), ?_⟩
        have hdm := Nat.div_add_mod (a - 1) P; rw [mul_comm] at hdm; omega
      · rintro ⟨a₀, ⟨h1, h2⟩, m, hm, rfl⟩; exact ⟨by omega, by nlinarith⟩
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a₀ _ => ?_
      rw [Finset.sum_image (fun m₁ _ m₂ _ h => Nat.eq_of_mul_eq_mul_right hP (by omega)),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hg_m : ∀ k : ℕ, g (a₀ + k * P) = g a₀ := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [show a₀ + (k + 1) * P = (a₀ + k * P) + P by ring, hg_per, ih]
      rw [hg_m m]; unfold primeTruncStepWeight
      have hpow : (2 : ℝ) ^ (-(s * ((a₀ + m * P : ℕ) : ℝ))) =
          (2 : ℝ) ^ (-(s * (P : ℝ) * (m : ℝ))) * (2 : ℝ) ^ (-(s * (a₀ : ℝ))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
      rw [hpow]; ring
    · intro a₁ ha₁ a₂ ha₂ hne
      rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [Finset.mem_image, Finset.mem_range] at hx₁ hx₂
      rcases hx₁ with ⟨m₁, _, rfl⟩; rcases hx₂ with ⟨m₂, _, heq⟩
      rw [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
      have hm : (a₁ - 1) % P = (a₂ - 1) % P := by
        have h1 : (a₁ + m₁ * P - 1) % P = (a₁ - 1) % P := by
          rw [show a₁ + m₁ * P - 1 = (a₁ - 1) + m₁ * P by omega, Nat.add_mul_mod_self_right]
        have h2 : (a₂ + m₂ * P - 1) % P = (a₂ - 1) % P := by
          rw [show a₂ + m₂ * P - 1 = (a₂ - 1) + m₂ * P by omega, Nat.add_mul_mod_self_right]
        rw [← h1, ← h2, heq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
      exact hne (by omega)
  have hgeom_le : ∑ m ∈ Finset.range K, (2 : ℝ) ^ (-(s * (P : ℝ) * (m : ℝ))) ≤
      (2 : ℝ) ^ (s * (P : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1) := by
    set q : ℝ := (2 : ℝ) ^ (-(s * (P : ℝ)))
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt1 : q < 1 := by
      dsimp [q]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (inv_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
        (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hP)))
    have hrew : ∀ m : ℕ, (2 : ℝ) ^ (-(s * (P : ℝ) * (m : ℝ))) = q ^ m := fun m => by
      dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(s * (P : ℝ)))) m,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    simp_rw [hrew]; rw [geom_sum_eq hq_lt1.ne]
    have h1 : (q ^ K - 1) / (q - 1) ≤ 1 / (1 - q) := by
      rw [show (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) by
        field_simp [show q - 1 ≠ 0 by linarith, show 1 - q ≠ 0 by linarith]; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le K]) (by linarith)
    have h2 : 1 / (1 - q) = (2 : ℝ) ^ (s * (P : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1) := by
      have h2p : (2 : ℝ) ^ (s * (P : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have h2m : (2 : ℝ) ^ (s * (P : ℝ)) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hP)))).ne'
      rw [show q = ((2 : ℝ) ^ (s * (P : ℝ)))⁻¹ from Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) _]
      field_simp [h2p, h2m]
    exact h1.trans_eq h2
  calc ∑ a ∈ Finset.Icc 1 A, primeTruncStepWeight p s a * g a
      ≤ ∑ a₀ ∈ Finset.Icc 1 P,
          (∑ m ∈ Finset.range K, (2 : ℝ) ^ (-(s * (P : ℝ) * (m : ℝ)))) *
            ((p : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a₀ : ℝ))) * g a₀) := hle1.trans_eq hblock
    _ ≤ ∑ a₀ ∈ Finset.Icc 1 P, primeStepWeight p s P a₀ * g a₀ := by
        refine Finset.sum_le_sum fun a₀ ha₀ => ?_
        have hle_a0 : a₀ ≤ P := (Finset.mem_Icc.mp ha₀).2
        have heq_w : (2 : ℝ) ^ (s * (P : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1) *
            ((p : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a₀ : ℝ)))) = primeStepWeight p s P a₀ := by
          unfold primeStepWeight
          have hsub_eq : (2 : ℝ) ^ (s * (P : ℝ)) * (2 : ℝ) ^ (-(s * (a₀ : ℝ))) =
              (2 : ℝ) ^ (s * ((P - a₀ : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_sub hle_a0]; ring_nf
          calc (2 : ℝ) ^ (s * (P : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1) *
                ((p : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a₀ : ℝ))))
              = (p : ℝ) ^ s * ((2 : ℝ) ^ (s * (P : ℝ)) * (2 : ℝ) ^ (-(s * (a₀ : ℝ)))) /
                  ((2 : ℝ) ^ (s * (P : ℝ)) - 1) := by ring
            _ = (p : ℝ) ^ s * (2 : ℝ) ^ (s * ((P - a₀ : ℕ) : ℝ)) /
                  ((2 : ℝ) ^ (s * (P : ℝ)) - 1) := by rw [hsub_eq]
        rw [← heq_w, mul_assoc ((2 : ℝ) ^ (s * (P : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1))]
        exact mul_le_mul_of_nonneg_right hgeom_le
          (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) s).le
            (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(s * (a₀ : ℝ)))).le) (hg_nn a₀))

end CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase

-- APAF Bioinformatics | GeneralPrimeTruncatedSubshiftKirchhoffBase.lean | Approved | 2026-12-23
