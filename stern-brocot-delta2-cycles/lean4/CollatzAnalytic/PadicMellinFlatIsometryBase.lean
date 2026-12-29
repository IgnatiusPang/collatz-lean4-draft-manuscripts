/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicMellinFlatIsometryAuxBase
import Mathlib.Tactic

/-!
# Odd-Prime `p`-Adic Mellin Flat Isometry (`SB-733` File 3 of 4)

Unconditional, non-closing finite-ring proof of exact flat isometry `|S(χ, ψ)|² = p^m`,
`|U_{χ, ψ}|² = φ_prim(m + 1)⁻¹`, and column orthonormality `U† U = I` for **all** odd primes
`p ≥ 3`, **all** `p ∤ c`, and **all** `M = m + 1 ≥ 2`:
- Re-exports `transferSum`, `transferEntry`, `domainChars`, and Cases 1-2 from
  `PadicMellinFlatIsometryAuxBase`.
- Case 3 (`m = k + (k - 1)`, `k ≥ 2`, even `M = 2k ≥ 4`): `transferSum_linear_elim` + polynomial
  exponential `E_k` + 5-line elementary `|G_p(κ)|² = p` (zero Quadratic Reciprocity).
- Combined all-`M ≥ 2` flat isometry, column orthonormality `U† U = I`, and `(p=3, c=1, M=2)`
  non-vacuity witness.

Zero `MeasureTheory`, zero `Padic`, zero legacy `#613`/`#614`/`#689` hub imports, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats`. `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`.
-/

namespace CollatzAnalytic.PadicMellinFlatIsometryBase

export CollatzAnalytic.PadicMellinFlatIsometryAuxBase
  (transferSum transferEntry transferEntry_eq_transferSum domainChars domainChar_mem_inVM
   exists_stdAddChar_mul extract_prim_addChar_unit dirichlet_prim_ne_one_top_gen
   quad_gauss_sum_norm_sq norm_transferSum_M2 transferSum_linear_elim norm_transferSum_odd_M)

noncomputable section

open scoped BigOperators Classical
open Real Complex
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinFlatIsometryAuxBase

/-- **Case 3 (`m = k + (k - 1)`, `k ≥ 2`, even `M = 2k ≥ 4`):** polynomial exponential `E_k` +
`transferSum_linear_elim` + 5-line elementary `|G_p(κ)|² = p` (zero Quadratic Reciprocity). -/
theorem norm_transferSum_even_M {p k : ℕ} [NeZero p] {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k)
    [NeZero (p ^ (k + (k - 1)))] [NeZero (p ^ (k + (k - 1) + 1))]
    {χ : DirichletCharacter ℂ (p ^ (k + (k - 1) + 1))} (hχ : χ.IsPrimitive)
    {ψ : DirichletCharacter ℂ (p ^ (k + (k - 1)))} (hψ : ψ.IsPrimitive) :
    ‖transferSum p c (k + (k - 1)) hp hc χ ψ‖ ^ 2 = (p : ℝ) ^ (k + (k - 1)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩; have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.pos.ne'⟩
  let m := k + (k - 1); let h := (p ^ m + 1) / 2
  have h2h : 2 * h = p ^ m + 1 := by
    have : p ^ m % 2 = 1 := by clear * - hp_odd; induction m with | zero => simp | succ _ ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
    omega
  have hsq_p : (p : ZMod (p ^ m)) ^ (k - 1) * (p : ZMod (p ^ m)) ^ (k - 1) = (p : ZMod (p ^ m)) ^ (2 * k - 2) := by rw [← pow_add]; congr 1; omega
  have hd1 : (p : ZMod (p ^ m)) ^ (k - 1) * (p : ZMod (p ^ m)) ^ (2 * k - 2) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (p ^ (k - 1) * p ^ (2 * k - 2)) (p ^ m)).mpr (by rw [← pow_add]; exact pow_dvd_pow p (by omega))
  have hd2 : (p : ZMod (p ^ m)) ^ (2 * k - 2) * (p : ZMod (p ^ m)) ^ (2 * k - 2) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (p ^ (2 * k - 2) * p ^ (2 * k - 2)) (p ^ m)).mpr (by rw [← pow_add]; exact pow_dvd_pow p (by omega))
  have hmid : (p : ZMod (p ^ m)) ^ (2 * k - 2) = 2 * (h : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (2 * k - 2) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using (show ((2 * h * p ^ (2 * k - 2) : ℕ) : ZMod (p ^ m)) = ((p ^ (2 * k - 2) : ℕ) : ZMod (p ^ m)) by
      rw [h2h, show (p ^ m + 1) * p ^ (2 * k - 2) = p ^ m * p ^ (2 * k - 2) + p ^ (2 * k - 2) by ring,
        Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]).symm
  let Ek : ℕ → ZMod (p ^ m) := fun z => 1 + (p : ZMod (p ^ m)) ^ (k - 1) * z + (h : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (2 * k - 2) * (z : ZMod (p ^ m)) ^ 2
  have hEk_mul : ∀ z₁ z₂ : ℕ, Ek z₁ * Ek z₂ = Ek (z₁ + z₂) := fun z₁ z₂ => by
    dsimp [Ek]; push_cast
    linear_combination ((z₁ : ZMod (p ^ m)) * z₂) * (hsq_p.trans hmid) +
      ((h : ZMod (p ^ m)) * (z₁ * z₂ ^ 2 + z₂ * z₁ ^ 2)) * hd1 + ((h : ZMod (p ^ m)) ^ 2 * z₁ ^ 2 * z₂ ^ 2) * hd2
  have hEk_mod : ∀ x y : ℕ, x ≡ y [MOD p ^ k] → Ek x = Ek y := fun x y hxy => by
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x : ℤ) - y) (p ^ k)).mp
      (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]; exact (ZMod.natCast_eq_natCast_iff x y (p ^ k)).mpr hxy)
    have hp1 : (p : ZMod (p ^ m)) ^ (k - 1) * ((x : ZMod (p ^ m)) - y) = 0 := by
      have hsp : ((p ^ m : ℕ) : ℤ) = (p : ℤ) ^ (k - 1) * ((p ^ k : ℕ) : ℤ) := by rw [show m = (k - 1) + k by omega, pow_add]; push_cast; rfl
      simpa [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast] using
        zmod_cast_eq_of_sub_eq_mul_pow (N := p ^ m) (x := (p : ℤ) ^ (k - 1) * ((x : ℤ) - y)) (y := 0) (q := q)
          (by rw [sub_zero, hsp]; linear_combination (p : ℤ) ^ (k - 1) * hq)
    dsimp [Ek]; linear_combination hp1 + (h : ZMod (p ^ m)) * ((x : ZMod (p ^ m)) + y) * (by rw [hsq_p.symm, mul_assoc, hp1, mul_zero] : (p : ZMod (p ^ m)) ^ (2 * k - 2) * ((x : ZMod (p ^ m)) - y) = 0)
  obtain ⟨aψ, haψ⟩ := extract_prim_addChar_unit (p := p) (r := k) hp (by omega) (fun z => ψ (Ek z.val)) (by simp [Ek])
    (fun x y => by rw [hEk_mod (x + y).val (x.val + y.val) (by rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]), ← hEk_mul, map_mul])
    (by
      rw [ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega : k - 1 < k)),
        show Ek (p ^ (k - 1)) = ((1 + p ^ (m - 1) : ℕ) : ZMod (p ^ m)) by
          dsimp [Ek]; push_cast; rw [hsq_p, mul_assoc (h : ZMod (p ^ m)), show (p : ZMod (p ^ m)) ^ (2 * k - 2) * ((p : ZMod (p ^ m)) ^ (k - 1)) ^ 2 = 0 by
            calc _ = ((p : ZMod (p ^ m)) ^ (k - 1) * (p : ZMod (p ^ m)) ^ (2 * k - 2)) * (p : ZMod (p ^ m)) ^ (k - 1) := by ring
              _ = 0 := by rw [hd1, zero_mul], mul_zero, add_zero, show 2 * k - 2 = m - 1 by omega]]
      exact dirichlet_prim_ne_one_top_gen hp (by omega : 2 ≤ m) hψ)
  obtain ⟨aχ, haχ⟩ := extract_lin_addChar (p := p) (a := k) (b := k) (n := m + 1) hp (by omega) (by omega) (by omega) hχ
  have hEk_p : ∀ r : ℕ, Ek (p ^ (k - 1) * r) = 1 + (p : ZMod (p ^ m)) ^ (2 * k - 2) * (r : ZMod (p ^ m)) := fun r => by
    dsimp [Ek]; push_cast; rw [← mul_assoc ((p : ZMod (p ^ m)) ^ (k - 1)), hsq_p, mul_assoc (h : ZMod (p ^ m)),
      show (p : ZMod (p ^ m)) ^ (2 * k - 2) * (((p : ZMod (p ^ m)) ^ (k - 1) * (r : ZMod (p ^ m))) ^ 2) = 0 by
        calc _ = ((p : ZMod (p ^ m)) ^ (k - 1) * (p : ZMod (p ^ m)) ^ (2 * k - 2)) * ((p : ZMod (p ^ m)) ^ (k - 1) * (r : ZMod (p ^ m)) ^ 2) := by ring
          _ = 0 := by rw [hd1, zero_mul], mul_zero, add_zero]
  have hψ_quad : ∀ z : ℕ, ψ ((1 + p ^ (k - 1) * z : ℕ) : ZMod (p ^ m)) =
      ZMod.stdAddChar (((aψ.val.val : ℤ) * z : ℤ) : ZMod (p ^ k)) *
      ZMod.stdAddChar (((-((h : ℤ) * aψ.val.val)) * (z : ℤ) ^ 2 : ℤ) : ZMod p) := fun z => by
    let t := (p - ((h * z ^ 2) % p)) % p
    have htz_mod : (t : ZMod p) = -((h : ZMod p) * (z : ZMod p) ^ 2) := by
      have hlt : h * z ^ 2 % p < p := Nat.mod_lt _ hp.pos
      dsimp [t]; rw [ZMod.natCast_mod, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((t : ℤ) + (h : ℤ) * (z : ℤ) ^ 2) p).mp
      (by rw [Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast, htz_mod]; ring)
    have h0' : (p : ZMod (p ^ m)) ^ (2 * k - 2) * ((t : ZMod (p ^ m)) + (h : ZMod (p ^ m)) * (z : ZMod (p ^ m)) ^ 2) = 0 := by
      have hsp : ((p ^ m : ℕ) : ℤ) = (p : ℤ) ^ (2 * k - 2) * p := by rw [show m = 2 * k - 2 + 1 by omega, pow_succ]; push_cast; rfl
      have h := zmod_cast_eq_of_sub_eq_mul_pow (N := p ^ m) (x := (p : ℤ) ^ (2 * k - 2) * ((t : ℤ) + (h : ℤ) * (z : ℤ) ^ 2)) (y := 0) (q := q)
        (by rw [sub_zero, hsp]; linear_combination (p : ℤ) ^ (2 * k - 2) * hq)
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_zero] using h
    have hmul_eq : ((1 + p ^ (k - 1) * z : ℕ) : ZMod (p ^ m)) = Ek z * Ek (p ^ (k - 1) * t) := by
      rw [hEk_p t]; dsimp [Ek]; push_cast
      linear_combination -(z : ZMod (p ^ m)) * (t : ZMod (p ^ m)) * hd1 - ((h : ZMod (p ^ m)) * (z : ZMod (p ^ m)) ^ 2 * (t : ZMod (p ^ m))) * hd2 - h0'
    have hψ_Ek : ∀ n : ℕ, ψ (Ek n) = ZMod.stdAddChar ((aψ : ZMod (p ^ k)) * (n : ZMod (p ^ k))) := fun n => by
      rw [← hEk_mod (n : ZMod (p ^ k)).val n (by rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val])]; exact haψ (n : ZMod (p ^ k))
    rw [hmul_eq, map_mul, hψ_Ek z, hψ_Ek (p ^ (k - 1) * t)]; congr 1
    · congr 1; push_cast; rw [ZMod.natCast_zmod_val]
    · have hsc := stdAddChar_mul_scale_eq (d := p ^ (k - 1)) (N := p) (M := p ^ k) (pow_pos hp.pos _)
        (by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]) ((aψ.val.val : ℤ) * t)
      have heq_arg : (aψ : ZMod (p ^ k)) * ((p ^ (k - 1) * t : ℕ) : ZMod (p ^ k)) =
          ((((p ^ (k - 1) : ℕ) : ℤ) * ((aψ.val.val : ℤ) * t) : ℤ) : ZMod (p ^ k)) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [heq_arg, hsc]; congr 1; rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, htz_mod]; push_cast; ring
  have hψ_lin : ∀ z : ZMod (p ^ (k - 1)), ψ ((1 + p ^ k * z.val : ℕ) : ZMod (p ^ m)) =
      ZMod.stdAddChar (((aψ.val.val : ℤ) * z.val : ℤ) : ZMod (p ^ (k - 1))) := fun z => by
    have hsc := stdAddChar_mul_scale_eq (d := p) (N := p ^ (k - 1)) (M := p ^ k) hp.pos (pow_split_succ (by omega : 1 ≤ k)).symm ((aψ.val.val : ℤ) * z.val)
    rw [show p ^ k * z.val = p ^ (k - 1) * (p * z.val) by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)], hψ_quad,
      show (((-((h : ℤ) * aψ.val.val)) * ((p * z.val : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) = 0 by push_cast; rw [ZMod.natCast_self]; ring,
      AddChar.map_zero_eq_one, mul_one,
      show (((aψ.val.val : ℤ) * (p * z.val : ℕ) : ℤ) : ZMod (p ^ k)) = (((p : ℤ) * ((aψ.val.val : ℤ) * z.val) : ℤ) : ZMod (p ^ k)) by push_cast; ring, hsc]
  have hχ_lin : ∀ z : ZMod (p ^ (k - 1)), χ ((1 + p ^ (k + 1) * z.val : ℕ) : ZMod (p ^ (m + 1))) =
      ZMod.stdAddChar (((aχ.val.val : ℤ) * z.val : ℤ) : ZMod (p ^ (k - 1))) := fun z => by
    have h1 := haχ ((p * z.val : ℕ) : ZMod (p ^ k))
    rw [ZMod.val_natCast_of_lt (by rw [pow_split_succ (by omega : 1 ≤ k)]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt z) hp.pos)] at h1
    have hsc := stdAddChar_mul_scale_eq (d := p) (N := p ^ (k - 1)) (M := p ^ k) hp.pos (pow_split_succ (by omega : 1 ≤ k)).symm ((aχ.val.val : ℤ) * z.val)
    rw [show p ^ (k + 1) * z.val = p ^ k * (p * z.val) by rw [pow_succ]; ring, h1,
      show (aχ : ZMod (p ^ k)) * ((p * z.val : ℕ) : ZMod (p ^ k)) = (((p : ℤ) * ((aχ.val.val : ℤ) * z.val) : ℤ) : ZMod (p ^ k)) by
        push_cast; rw [ZMod.natCast_zmod_val]; ring, hsc]
  have hred := transferSum_linear_elim hp hc (by omega : 1 ≤ k) (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ k) χ ψ aχ.val.val aψ.val.val hψ_lin hχ_lin
  have hcu := isUnit_intCast_prime_pow (p := p) (m := k) (c := c) hp hc
  have hcoeff := isUnit_sub_p_mul hp (by omega : 1 ≤ k) aχ aψ.val.val
  set cu := hcu.unit; set co := hcoeff.unit
  have hcu_s : (cu : ZMod (p ^ k)) = (c : ZMod (p ^ k)) := hcu.unit_spec
  have hco_s : (co : ZMod (p ^ k)) = (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val : ℤ) : ZMod (p ^ k)) := hcoeff.unit_spec
  let ytilde : (ZMod (p ^ k))ˣ := cu * aψ * co⁻¹
  have hyt_k : (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val) * ytilde.val.val - c * aψ.val.val : ZMod (p ^ k)) = 0 := by
    rw [show (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val) * ytilde.val.val - c * aψ.val.val : ZMod (p ^ k)) =
      (co : ZMod (p ^ k)) * (ytilde : ZMod (p ^ k)) - (cu : ZMod (p ^ k)) * (aψ : ZMod (p ^ k)) by rw [hco_s, hcu_s]; push_cast; simp only [ZMod.natCast_zmod_val]]
    change (co : ZMod (p ^ k)) * ((cu : ZMod (p ^ k)) * (aψ : ZMod (p ^ k)) * ((co⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) - _ = 0
    rw [show (co : ZMod (p ^ k)) * ((cu : ZMod (p ^ k)) * (aψ : ZMod (p ^ k)) * ((co⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) =
      ((co : ZMod (p ^ k)) * ((co⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) * ((cu : ZMod (p ^ k)) * (aψ : ZMod (p ^ k))) by ring,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_self]
  let y0_t := (isUnit_add_p_pow_mul hp (by omega : 1 ≤ k) (by omega : 1 ≤ m) ytilde 0).unit
  let cy_t := ecEmbed p c m hp hc y0_t
  have hy0t_val : y0_t.val.val = ytilde.val.val := by
    have hlt : ytilde.val.val < p ^ m := lt_of_lt_of_le (ZMod.val_lt ytilde.val) (Nat.pow_le_pow_right hp.pos (by omega))
    rw [show y0_t.val = ((ytilde.val.val + p ^ k * 0 : ℕ) : ZMod (p ^ m)) from IsUnit.unit_spec _, mul_zero, add_zero, ZMod.val_natCast_of_lt hlt]
  have hcoset : ∀ (y₁ y₂ : (ZMod (p ^ m))ˣ), (y₁.val.val : ZMod (p ^ k)) = (y₂.val.val : ZMod (p ^ k)) →
      (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val) * y₁.val.val - c * aψ.val.val : ZMod (p ^ (k - 1))) = 0 →
      ψ (y₁ : ZMod (p ^ m)) * star (χ (ecEmbed p c m hp hc y₁ : ZMod (p ^ (m + 1)))) =
      ψ (y₂ : ZMod (p ^ m)) * star (χ (ecEmbed p c m hp hc y₂ : ZMod (p ^ (m + 1)))) := by
    intro y₁ y₂ heq hsurv
    obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((y₂.val.val : ℤ) - y₁.val.val) (p ^ k)).mp
      (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, heq, sub_self])
    set r : ZMod (p ^ (k - 1)) := (d : ZMod (p ^ (k - 1)))
    have hy1_u : IsUnit (y₁.val.val : ZMod (p ^ (k - 1))) := isUnit_val_mod_pow hp (by omega) (by omega) y₁
    have hcy1_u : IsUnit ((c + (p : ℤ) * y₁.val.val : ℤ) : ZMod (p ^ (k - 1))) :=
      isUnit_intCast_prime_pow hp fun hd' => hc (by simpa using dvd_sub hd' (dvd_mul_right (p : ℤ) y₁.val.val))
    set v₁ := ((hy1_u.unit⁻¹ : (ZMod (p ^ (k - 1)))ˣ) : ZMod (p ^ (k - 1)))
    set w₁ := ((hcy1_u.unit⁻¹ : (ZMod (p ^ (k - 1)))ˣ) : ZMod (p ^ (k - 1)))
    have hv_spec := unit_mul_inv_val_eq_one hy1_u
    have hw_spec : ((ecEmbed p c m hp hc y₁).val.val : ZMod (p ^ (k - 1))) * w₁ = 1 := by
      rw [ecEmbed_val_cast_eq hp hc (by omega : k - 1 ≤ m + 1) y₁]; exact unit_mul_inv_val_eq_one hcy1_u
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((r.val : ℤ) - d) (p ^ (k - 1))).mp
      (by rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]; simp [r])
    have hy2_cast : (y₂ : ZMod (p ^ m)) = ((y₁.val.val + p ^ k * r.val : ℕ) : ZMod (p ^ m)) := by
      rw [← ZMod.natCast_zmod_val y₂.val]
      simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using zmod_cast_eq_of_sub_eq_mul_pow (N := p ^ m) (q := -q)
        (x := y₂.val.val) (y := y₁.val.val + (p : ℤ) ^ k * r.val)
        (by have hsp : ((p ^ m : ℕ) : ℤ) = (p : ℤ) ^ k * ((p ^ (k - 1) : ℕ) : ℤ) := by rw [show m = k + (k - 1) by omega, pow_add]; push_cast; rfl
            rw [hsp]; push_cast at hd; linear_combination hd - (p : ℤ) ^ k * hq)
    have hcy2_cast : (ecEmbed p c m hp hc y₂ : ZMod (p ^ (m + 1))) = (((ecEmbed p c m hp hc y₁).val.val + p ^ (k + 1) * r.val : ℕ) : ZMod (p ^ (m + 1))) := by
      rw [ecEmbed_val]
      have hc1 : ((ecEmbed p c m hp hc y₁).val.val : ZMod (p ^ (m + 1))) = ((c + (p : ℤ) * y₁.val.val : ℤ) : ZMod (p ^ (m + 1))) := by rw [ZMod.natCast_zmod_val, ecEmbed_val]
      have hdiff := zmod_cast_eq_of_sub_eq_mul_pow (N := p ^ (m + 1)) (q := -q)
        (x := c + (p : ℤ) * y₂.val.val) (y := (c + (p : ℤ) * y₁.val.val) + (p : ℤ) ^ (k + 1) * r.val)
        (by have hsp : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) ^ (k + 1) * ((p ^ (k - 1) : ℕ) : ℤ) := by rw [show m + 1 = (k + 1) + (k - 1) by omega, pow_add]; push_cast; rfl
            rw [hsp, pow_succ]; push_cast at hd; linear_combination (p : ℤ) * hd - (p : ℤ) ^ (k + 1) * hq)
      push_cast at hdiff hc1 ⊢; rw [hdiff, ← hc1]
    have hvan : (aψ.val.val : ZMod (p ^ (k - 1))) * v₁ - (aχ.val.val : ZMod (p ^ (k - 1))) * w₁ = 0 := by
      have h2 := unit_mul_inv_val_eq_one hcy1_u
      have hp0 : (y₁.val.val : ZMod (p ^ (k - 1))) * ((c + (p : ℤ) * y₁.val.val : ℤ) : ZMod (p ^ (k - 1))) *
          ((aψ.val.val : ZMod (p ^ (k - 1))) * v₁ - (aχ.val.val : ZMod (p ^ (k - 1))) * w₁) = 0 := by
        rw [show (y₁.val.val : ZMod (p ^ (k - 1))) * ((c + (p : ℤ) * y₁.val.val : ℤ) : ZMod (p ^ (k - 1))) *
            ((aψ.val.val : ZMod (p ^ (k - 1))) * v₁ - (aχ.val.val : ZMod (p ^ (k - 1))) * w₁) =
            -(((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val) * y₁.val.val - c * aψ.val.val : ZMod (p ^ (k - 1))) by
            change (y₁.val.val : ZMod (p ^ (k - 1))) * v₁ = 1 at hv_spec
            change ((c + (p : ℤ) * y₁.val.val : ℤ) : ZMod (p ^ (k - 1))) * w₁ = 1 at h2
            push_cast at h2 ⊢; linear_combination (aψ.val.val : ZMod (p ^ (k - 1))) * ((c : ZMod (p ^ (k - 1))) + (p : ZMod (p ^ (k - 1))) * y₁.val.val) * hv_spec -
              (aχ.val.val : ZMod (p ^ (k - 1))) * (y₁.val.val : ZMod (p ^ (k - 1))) * h2, hsurv, neg_zero]
      exact (hy1_u.mul hcy1_u).mul_left_cancel (hp0.trans (mul_zero _).symm)
    rw [hy2_cast, hcy2_cast, char_add_p_pow_mul rfl hψ_lin y₁ v₁ hv_spec r,
      char_add_p_pow_mul (by omega) hχ_lin (ecEmbed p c m hp hc y₁) w₁ hw_spec r, star_mul', star_stdAddChar]; symm
    calc _ = (ψ (y₁ : ZMod (p ^ m)) * star (χ (ecEmbed p c m hp hc y₁ : ZMod (p ^ (m + 1))))) *
          (ZMod.stdAddChar ((aψ.val.val : ZMod (p ^ (k - 1))) * v₁ * r) * ZMod.stdAddChar (-((aχ.val.val : ZMod (p ^ (k - 1))) * w₁ * r))) := by ring
      _ = _ := by rw [← AddChar.map_add_eq_mul, show (aψ.val.val : ZMod (p ^ (k - 1))) * v₁ * r + -((aχ.val.val : ZMod (p ^ (k - 1))) * w₁ * r) =
          ((aψ.val.val : ZMod (p ^ (k - 1))) * v₁ - (aχ.val.val : ZMod (p ^ (k - 1))) * w₁) * r by ring, hvan, zero_mul, AddChar.map_zero_eq_one, mul_one]
  have hsum_s : (∑ y₀ ∈ Finset.univ.filter (fun y₀ : (ZMod (p ^ k))ˣ =>
        (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val) * y₀.val.val - c * aψ.val.val : ZMod (p ^ (k - 1))) = 0),
        let y := (isUnit_add_p_pow_mul hp (by omega : 1 ≤ k) (by omega : 1 ≤ m) y₀ 0).unit
        ψ (y : ZMod (p ^ m)) * star (χ (ecEmbed p c m hp hc y : ZMod (p ^ (m + 1))))) =
      (ψ (y0_t : ZMod (p ^ m)) * star (χ (cy_t : ZMod (p ^ (m + 1))))) *
        ∑ s : ZMod p, ZMod.stdAddChar (((-((h : ℤ) * aψ.val.val) : ℤ) : ZMod p) * s ^ 2) := by
    rw [Finset.mul_sum]; symm
    have hmul_uk : ∀ s : ZMod p, IsUnit ((1 + p ^ (k - 1) * s.val : ℕ) : ZMod (p ^ k)) := fun s => by
      have : Fact (1 < p ^ (k - 1)) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
      have h1 := isUnit_add_p_pow_mul hp (by omega : 1 ≤ k - 1) (by omega : 1 ≤ k) (1 : (ZMod (p ^ (k - 1)))ˣ) s.val
      rwa [Units.val_one, ZMod.val_one] at h1
    have hmul_um : ∀ s : ZMod p, IsUnit ((1 + p ^ (k - 1) * s.val : ℕ) : ZMod (p ^ m)) := fun s => by
      have : Fact (1 < p ^ (k - 1)) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
      have h1 := isUnit_add_p_pow_mul hp (by omega : 1 ≤ k - 1) (by omega : 1 ≤ m) (1 : (ZMod (p ^ (k - 1)))ˣ) s.val
      rwa [Units.val_one, ZMod.val_one] at h1
    have hc_yt : (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val) * ytilde.val.val - c * aψ.val.val : ZMod (p ^ (k - 1))) = 0 := by
      have := congrArg (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))) hyt_k
      simpa [castHom_val_natCast, map_intCast, map_natCast, map_sub, map_mul, map_zero] using this
    have hyt_s : ∀ s : ZMod p, ((ytilde * (hmul_uk s).unit).val.val : ZMod (p ^ (k - 1))) = (ytilde.val.val : ZMod (p ^ (k - 1))) := fun s => by
      have h0 : ((ytilde * (hmul_uk s).unit : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = (ytilde : ZMod (p ^ k)) * ((1 + p ^ (k - 1) * s.val : ℕ) : ZMod (p ^ k)) := by
        rw [Units.val_mul, (hmul_uk s).unit_spec]
      have h1 := congrArg (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))) h0
      have hfac1 : (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))) ((1 + p ^ (k - 1) * s.val : ℕ) : ZMod (p ^ k)) = 1 := by
        rw [map_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      rw [map_mul, hfac1, mul_one] at h1
      simpa [castHom_val_natCast] using h1
    refine Finset.sum_nbij (fun s : ZMod p => ytilde * (hmul_uk s).unit)
      (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hys := hyt_s s
        calc (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val) * (ytilde * (hmul_uk s).unit).val.val - c * aψ.val.val : ZMod (p ^ (k - 1)))
            = (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val) * ((ytilde * (hmul_uk s).unit).val.val : ZMod (p ^ (k - 1))) - c * aψ.val.val) := by rfl
          _ = (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val) * ytilde.val.val - c * aψ.val.val : ZMod (p ^ (k - 1))) := by rw [hys]
          _ = 0 := hc_yt⟩)
      (fun s₁ _ s₂ _ heq => by
        have hv := congrArg (fun u : (ZMod (p ^ k))ˣ => (u : ZMod (p ^ k))) (mul_left_cancel heq)
        rw [IsUnit.unit_spec, IsUnit.unit_spec] at hv
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) ^ (k - 1) * ((s₁.val : ℤ) - s₂.val)) (p ^ k)).mp
          (by push_cast at hv ⊢; linear_combination hv)
        have hsp : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ (k - 1) * p := by
          rw [show p ^ k = p ^ (k - 1) * p by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]; push_cast; rfl
        have hd : (p : ℤ) ∣ ((s₁.val : ℤ) - s₂.val) := ⟨q, mul_left_cancel₀ (pow_ne_zero (k - 1) (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0)) (by rw [hsp] at hq; linarith)⟩
        exact ZMod.val_injective p (by
          have hmod : s₁.val ≡ s₂.val [MOD p] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd).symm
          unfold Nat.ModEq at hmod
          rwa [Nat.mod_eq_of_lt (ZMod.val_lt s₁), Nat.mod_eq_of_lt (ZMod.val_lt s₂)] at hmod))
      (fun y₀ hy₀ => by
        have hco : IsUnit (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val : ℤ) : ZMod (p ^ (k - 1))) := by
          let aχ' := Units.map (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))).toMonoidHom aχ
          have hv_eq : (aχ'.val.val : ZMod (p ^ (k - 1))) = (aχ.val.val : ZMod (p ^ (k - 1))) := by
            have : (aχ' : ZMod (p ^ (k - 1))) = (aχ.val.val : ZMod (p ^ (k - 1))) := castHom_val_natCast _ aχ.val
            rwa [ZMod.natCast_zmod_val]
          have h0 := isUnit_sub_p_mul hp (by omega : 1 ≤ k - 1) aχ' aψ.val.val
          rwa [show (((aχ'.val.val : ℤ) - (p : ℤ) * aψ.val.val : ℤ) : ZMod (p ^ (k - 1))) =
            (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val : ℤ) : ZMod (p ^ (k - 1))) by
              push_cast; rw [hv_eq]] at h0
        have heq_y : (y₀.val.val : ZMod (p ^ (k - 1))) = (ytilde.val.val : ZMod (p ^ (k - 1))) :=
          hco.mul_left_cancel (by
            have h1 := sub_eq_zero.mp (Finset.mem_filter.mp hy₀).2; have h2 := sub_eq_zero.mp hc_yt
            push_cast at h1 h2 ⊢; exact h1.trans h2.symm)
        have hdiff_c : ((ytilde⁻¹ * y₀).val.val : ZMod (p ^ (k - 1))) = 1 := by
          have h0 := congrArg (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))) (Units.val_mul ytilde⁻¹ y₀)
          have h1 := congrArg (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))) (show ((ytilde⁻¹ * ytilde : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 by simp)
          rw [map_mul, castHom_val_natCast, castHom_val_natCast, castHom_val_natCast, heq_y] at h0
          rw [Units.val_mul, map_mul, map_one, castHom_val_natCast, castHom_val_natCast] at h1; exact h0.trans h1
        have : Fact (1 < p ^ (k - 1)) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
        have hge1 : 1 ≤ (ytilde⁻¹ * y₀).val.val := Nat.pos_of_ne_zero fun h0 => by
          have := congrArg ZMod.val (by rwa [h0, Nat.cast_zero] at hdiff_c : (0 : ZMod (p ^ (k - 1))) = 1)
          rw [ZMod.val_zero, ZMod.val_one] at this; omega
        obtain ⟨s, hs⟩ := (ZMod.natCast_eq_zero_iff ((ytilde⁻¹ * y₀).val.val - 1) (p ^ (k - 1))).mp
          (by rw [Nat.cast_sub hge1, hdiff_c, Nat.cast_one, sub_self])
        refine ⟨(s : ZMod p), Finset.mem_univ _, Units.ext ?_⟩
        rw [Units.val_mul, (hmul_uk (s : ZMod p)).unit_spec, show ((1 + p ^ (k - 1) * (s : ZMod p).val : ℕ) : ZMod (p ^ k)) =
          ((ytilde⁻¹ * y₀ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) by
          rw [← ZMod.natCast_zmod_val (ytilde⁻¹ * y₀).val, show (ytilde⁻¹ * y₀).val.val = 1 + p ^ (k - 1) * s by omega, ZMod.val_natCast]
          push_cast; congr 1; conv_rhs => rw [← Nat.div_add_mod s p]
          push_cast; rw [mul_add, ← mul_assoc, show (p : ZMod (p ^ k)) ^ (k - 1) * p = ((p ^ k : ℕ) : ZMod (p ^ k)) by
            rw [show p ^ k = p ^ (k - 1) * p by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]; push_cast; rfl, ZMod.natCast_self]; ring,
          ← Units.val_mul, mul_inv_cancel_left])
      (fun s _ => by
        dsimp only
        let y_s := (isUnit_add_p_pow_mul hp (by omega : 1 ≤ k) (by omega : 1 ≤ m) (ytilde * (hmul_uk s).unit) 0).unit
        let y_r := y0_t * (hmul_um s).unit
        have hys_val : y_s.val.val = (ytilde * (hmul_uk s).unit).val.val := by
          have hlt : (ytilde * (hmul_uk s).unit).val.val < p ^ m := lt_of_lt_of_le (ZMod.val_lt _) (Nat.pow_le_pow_right hp.pos (by omega))
          rw [show y_s.val = (((ytilde * (hmul_uk s).unit).val.val + p ^ k * 0 : ℕ) : ZMod (p ^ m)) from IsUnit.unit_spec _, mul_zero, add_zero, ZMod.val_natCast_of_lt hlt]
        have hsame_k : (y_r.val.val : ZMod (p ^ k)) = (y_s.val.val : ZMod (p ^ k)) := by
          rw [← castHom_val_natCast (pow_dvd_pow p (by omega : k ≤ m)) y_r.val, hys_val, ZMod.natCast_zmod_val]
          change ZMod.castHom (pow_dvd_pow p (by omega : k ≤ m)) (ZMod (p ^ k)) ((y0_t * (hmul_um s).unit : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = _
          rw [Units.val_mul, map_mul, (hmul_um s).unit_spec, Units.val_mul, (hmul_uk s).unit_spec, map_natCast]
          congr 1; rw [castHom_val_natCast, hy0t_val, ZMod.natCast_zmod_val]
        have hsurv_r : (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val) * y_r.val.val - c * aψ.val.val : ZMod (p ^ (k - 1))) = 0 := by
          have hy_eq : (y_r.val.val : ZMod (p ^ (k - 1))) = (ytilde.val.val : ZMod (p ^ (k - 1))) := by
            have h1 := congrArg (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))) hsame_k
            rw [map_natCast, map_natCast] at h1
            rw [hys_val] at h1
            exact h1.trans (hyt_s s)
          simpa [hy_eq] using hc_yt
        rw [← hcoset y_r y_s hsame_k hsurv_r]
        have hcy_u : IsUnit ((c + (p : ℤ) * ytilde.val.val : ℤ) : ZMod (p ^ k)) :=
          isUnit_intCast_prime_pow hp fun hd => hc (by simpa using dvd_sub hd (dvd_mul_right (p : ℤ) ytilde.val.val))
        set w_t := ((hcy_u.unit⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
        have hw_spec : (cy_t.val.val : ZMod (p ^ k)) * w_t = 1 := by
          rw [ecEmbed_val_cast_eq hp hc (by omega : k ≤ m + 1) y0_t, hy0t_val]; exact unit_mul_inv_val_eq_one hcy_u
        have hcy_s : ((ecEmbed p c m hp hc y_r : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) =
            ((cy_t.val.val + p ^ k * (((ytilde.val.val * s.val : ℕ) : ZMod (p ^ k)).val) : ℕ) : ZMod (p ^ (m + 1))) := by
          rw [ecEmbed_val]
          have hzr : (y_r.val.val : ZMod (p ^ m)) = ((ytilde.val.val + p ^ (k - 1) * (ytilde.val.val * s.val) : ℕ) : ZMod (p ^ m)) := by
            rw [ZMod.natCast_zmod_val]; change (y0_t : ZMod (p ^ m)) * ((hmul_um s).unit : ZMod (p ^ m)) = _
            rw [(hmul_um s).unit_spec, show (y0_t : ZMod (p ^ m)) = (ytilde.val.val : ZMod (p ^ m)) by rw [← hy0t_val, ZMod.natCast_zmod_val]]; push_cast; ring
          obtain ⟨q₁, hq₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((y_r.val.val : ℤ) - (ytilde.val.val + (p : ℤ) ^ (k - 1) * (ytilde.val.val * s.val))) (p ^ m)).mp
            (by rw [Int.cast_sub, Int.cast_natCast, hzr]; push_cast; ring)
          obtain ⟨q₂, hq₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((((ytilde.val.val * s.val : ℕ) : ZMod (p ^ k)).val : ℤ) - ytilde.val.val * s.val) (p ^ k)).mp
            (by rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]; push_cast; ring)
          have hdiff := zmod_cast_eq_of_sub_eq_mul_pow (N := p ^ (m + 1)) (q := q₁ - q₂)
            (x := c + (p : ℤ) * y_r.val.val) (y := (c + (p : ℤ) * ytilde.val.val) + (p : ℤ) ^ k * (((ytilde.val.val * s.val : ℕ) : ZMod (p ^ k)).val))
            (by have hsp1 : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) := by rw [pow_succ]; push_cast; ring
                have hsp2 : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) ^ k * ((p ^ k : ℕ) : ℤ) := by rw [show m + 1 = k + k by omega, pow_add]; push_cast; rfl
                have hpk : (p : ℤ) * (p : ℤ) ^ (k - 1) = (p : ℤ) ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
                linear_combination (p : ℤ) * hq₁ - (p : ℤ) ^ k * hq₂ - q₁ * hsp1 + q₂ * hsp2 + ((ytilde.val.val : ℤ) * s.val) * hpk)
          have hc1 : (cy_t.val.val : ZMod (p ^ (m + 1))) = ((c + (p : ℤ) * ytilde.val.val : ℤ) : ZMod (p ^ (m + 1))) := by rw [ZMod.natCast_zmod_val, ecEmbed_val, hy0t_val]
          simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hc1] using hdiff
        have hlin_kill : (aψ.val.val : ZMod (p ^ k)) * (s.val : ZMod (p ^ k)) -
            (aχ.val.val : ZMod (p ^ k)) * w_t * ((ytilde.val.val * s.val : ℕ) : ZMod (p ^ k)) = 0 := by
          have h2 := unit_mul_inv_val_eq_one hcy_u
          change ((c + (p : ℤ) * ytilde.val.val : ℤ) : ZMod (p ^ k)) * w_t = 1 at h2
          have hyt_z : ((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val : ZMod (p ^ k)) * ytilde.val.val - (c : ZMod (p ^ k)) * aψ.val.val = 0 := by simpa using hyt_k
          have hprod : ((c + (p : ℤ) * ytilde.val.val : ℤ) : ZMod (p ^ k)) *
              ((aψ.val.val : ZMod (p ^ k)) - (aχ.val.val : ZMod (p ^ k)) * w_t * ytilde.val.val) = 0 := by
            push_cast at h2 hyt_z ⊢; linear_combination -hyt_z - (aχ.val.val : ZMod (p ^ k)) * ytilde.val.val * h2
          push_cast; linear_combination (s.val : ZMod (p ^ k)) * (hcy_u.mul_left_cancel (hprod.trans (mul_zero _).symm))
        have hχ_s := char_add_p_pow_mul (by omega : k + k = m + 1)
          (fun z => by rw [haχ]; congr 1; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]) cy_t w_t hw_spec ((ytilde.val.val * s.val : ℕ) : ZMod (p ^ k))
        have hyr_fac : (y_r : ZMod (p ^ m)) = (y0_t : ZMod (p ^ m)) * ((1 + p ^ (k - 1) * s.val : ℕ) : ZMod (p ^ m)) :=
          by change (y0_t : ZMod (p ^ m)) * ((hmul_um s).unit : ZMod (p ^ m)) = _; rw [(hmul_um s).unit_spec]
        rw [hyr_fac, map_mul ψ, hψ_quad s.val, hcy_s, hχ_s, star_mul', star_stdAddChar]; symm
        calc _ = (ψ (y0_t : ZMod (p ^ m)) * star (χ (cy_t : ZMod (p ^ (m + 1))))) *
              ((ZMod.stdAddChar (((aψ.val.val : ℤ) * s.val : ℤ) : ZMod (p ^ k)) *
                ZMod.stdAddChar (-((aχ.val.val : ZMod (p ^ k)) * w_t * ((ytilde.val.val * s.val : ℕ) : ZMod (p ^ k))))) *
              ZMod.stdAddChar (((-((h : ℤ) * aψ.val.val)) * (s.val : ℤ) ^ 2 : ℤ) : ZMod p)) := by ring
          _ = _ := by
              rw [← AddChar.map_add_eq_mul, show (((aψ.val.val : ℤ) * s.val : ℤ) : ZMod (p ^ k)) +
                -((aχ.val.val : ZMod (p ^ k)) * w_t * ((ytilde.val.val * s.val : ℕ) : ZMod (p ^ k))) = 0 by
                  push_cast at hlin_kill ⊢; linear_combination hlin_kill, AddChar.map_zero_eq_one, one_mul]
              congr 2; rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val])
  rw [hred, hsum_s, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_char_unit_eq_one,
    norm_star, norm_char_unit_eq_one, one_mul, one_mul, mul_pow]
  have hκ_ne : (((-((h : ℤ) * aψ.val.val) : ℤ) : ZMod p) ≠ 0) := fun h0 => by
    have h0' : (((h * aψ.val.val : ℕ) : ℤ) : ZMod p) = 0 := by
      rw [Nat.cast_mul]; rw [Int.cast_neg] at h0; exact neg_eq_zero.mp h0
    have hd : p ∣ h * aψ.val.val := by
      have hd_z : (p : ℤ) ∣ ((h * aψ.val.val : ℕ) : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0'
      exact_mod_cast hd_z
    rcases hp.dvd_mul.mp hd with ⟨q, hq⟩ | hd'
    · have : (p : ℤ) ∣ (1 : ℤ) := by
        obtain ⟨r, hr⟩ := dvd_pow_self p (by omega : m ≠ 0)
        have h2e : (2 : ℤ) * h = ((p ^ m : ℕ) : ℤ) + 1 := by exact_mod_cast h2h
        exact ⟨2 * q - r, by linarith [show ((p ^ m : ℕ) : ℤ) = (p : ℤ) * r by exact_mod_cast hr, show (h : ℤ) = (p : ℤ) * q by exact_mod_cast hq]⟩
      exact absurd (Int.le_of_dvd one_pos this) (by have := hp.two_le; omega)
    · have hcop := (Nat.coprime_pow_right_iff (by omega) _ _).mp ((ZMod.isUnit_iff_coprime aψ.val.val (p ^ k)).mp (by rw [ZMod.natCast_zmod_val]; exact aψ.isUnit))
      exact (hp.coprime_iff_not_dvd.mp hcop.symm) hd'
  rw [quad_gauss_sum_norm_sq hp hp_odd hκ_ne, Nat.cast_pow, ← pow_mul,
    show (p : ℝ) ^ ((k - 1) * 2) * (p : ℝ) = (p : ℝ) ^ ((k - 1) * 2 + 1) by rw [pow_succ]]
  congr 1; omega

/-! ## 4. Combined All-`M ≥ 2` Flat Isometry, Column Orthonormality, and Non-Vacuity Witness -/

/-- **All-`M ≥ 2` exact flat isometry `|S(χ, ψ)|² = p^m` and `|U_{χ, ψ}|² = φ_prim(m+1)⁻¹`.** -/
theorem mellin_transfer_flat_isometry_all_M_ge_2 {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {χ : DirichletCharacter ℂ (p ^ (m + 1))} (hχ : χ ∈ primChars p (m + 1))
    {ψ : DirichletCharacter ℂ (p ^ m)} (hψ : ψ ∈ domainChars p m) :
    ‖transferSum p c m hp hc χ ψ‖ ^ 2 = (p : ℝ) ^ m ∧
    ‖transferEntry p c m hp hc χ ψ‖ ^ 2 = ((primChars p (m + 1)).card : ℝ)⁻¹ := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hS : ‖transferSum p c m hp hc χ ψ‖ ^ 2 = (p : ℝ) ^ m := by
    have hχp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
    by_cases hm1 : m = 1
    · subst hm1; simpa [pow_one] using norm_transferSum_M2 hp hc hχp (by simpa [domainChars] using hψ)
    · have hψp : ψ.IsPrimitive := (Finset.mem_filter.mp (by simpa [domainChars, show 2 ≤ m by omega] using hψ : ψ ∈ primChars p m)).2
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk_eq : m = k + k := by omega
        subst hk_eq; exact norm_transferSum_odd_M hp hc (by omega) hχp hψp
      · have hk_eq : m = (k + 1) + ((k + 1) - 1) := by omega
        subst hk_eq; exact norm_transferSum_even_M hp hp_odd hc (by omega) hχp hψp
  refine ⟨hS, ?_⟩
  rw [transferEntry_eq_transferSum hp hc hm, norm_mul, mul_pow, hS, norm_inv, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_natCast,
    inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hcard : ((primChars p (m + 1)).card : ℝ) = ((p : ℝ) - 1) * ((p ^ m).totient : ℝ) := by
    rw [card_primChars_pow_succ hp hm, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have htot : ((p ^ m).totient : ℝ) = ((p : ℝ) - 1) * (p : ℝ) ^ (m - 1) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < m), Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]; ring
  have hpm : (p : ℝ) ^ m = (p : ℝ) * (p : ℝ) ^ (m - 1) := by exact_mod_cast pow_split_succ hm
  rw [hcard, htot, hpm]; field_simp [(by exact_mod_cast hp.pos.ne' : (p : ℝ) ≠ 0),
    (by linarith [show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt] : (p : ℝ) - 1 ≠ 0),
    pow_ne_zero (m - 1) (by exact_mod_cast hp.pos.ne' : (p : ℝ) ≠ 0)]

/-- **Exact column orthonormality `U† U = I` (3-line proof via `SB #714` Parseval + `E_c` isometry).** -/
theorem mellin_transfer_col_orthonormal {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {ψ₁ ψ₂ : DirichletCharacter ℂ (p ^ m)} (hψ₁ : ψ₁ ∈ domainChars p m) (_hψ₂ : ψ₂ ∈ domainChars p m) :
    ∑ χ ∈ primChars p (m + 1), star (transferEntry p c m hp hc χ ψ₁) * transferEntry p c m hp hc χ ψ₂ =
      if ψ₁ = ψ₂ then 1 else 0 := by
  have hnp1 : ∀ χ : DirichletCharacter ℂ (p ^ (m + 1)), ¬ χ.IsPrimitive → transferEntry p c m hp hc χ ψ₁ = 0 :=
    fun _ hnp => nonprim_ec_vanishing_on_v hp hc hm (domainChar_mem_inVM hp hψ₁) hnp
  calc _ = ∑ χ : DirichletCharacter ℂ (p ^ (m + 1)), transferEntry p c m hp hc χ ψ₂ * star (transferEntry p c m hp hc χ ψ₁) := by
          rw [← Finset.sum_subset (Finset.subset_univ (primChars p (m + 1))) fun χ _ hχ => by simp [hnp1 χ (by simpa [primChars] using hχ)]]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = haarInner (ecOp p c m hp hc (fun y => ψ₂ (y : ZMod (p ^ m)))) (ecOp p c m hp hc (fun y => ψ₁ (y : ZMod (p ^ m)))) := mellinFT_parseval_complex _ _
    _ = haarInner (fun y : (ZMod (p ^ m))ˣ => ψ₂ (y : ZMod (p ^ m))) (fun y : (ZMod (p ^ m))ˣ => ψ₁ (y : ZMod (p ^ m))) := ec_haar_inner_isometry hp hc hm _ _
    _ = if ψ₁ = ψ₂ then 1 else 0 := by rw [char_haarInner_orthonormal]; by_cases h : ψ₁ = ψ₂ <;> simp [h, eq_comm]

/-- Concrete `(p = 3, c = 1, m = 1)` (`M = 2`) non-vacuity witness. -/
theorem mellin_flat_isometry_witness_p3_c1_M2 :
    ∃ (χ : DirichletCharacter ℂ (3 ^ 2)) (ψ : DirichletCharacter ℂ (3 ^ 1)),
      χ ∈ primChars 3 2 ∧ ψ ∈ domainChars 3 1 ∧
      ‖transferSum 3 1 1 (by decide) (by decide) χ ψ‖ ^ 2 = (3 : ℝ) ∧
      ‖transferEntry 3 1 1 (by decide) (by decide) χ ψ‖ ^ 2 = ((primChars 3 2).card : ℝ)⁻¹ := by
  have hne_χ : (primChars 3 2).Nonempty := Finset.card_pos.mp <| by rw [card_primChars_pow_succ (by decide) le_rfl]; norm_num
  have hne_ψ : (domainChars 3 1).Nonempty := Finset.card_pos.mp <| by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (DirichletCharacter ℂ (3 ^ 1)))) (p := fun ψ => ψ ≠ 1)
    have h1 : (Finset.univ.filter (fun ψ : DirichletCharacter ℂ (3 ^ 1) => ¬ ψ ≠ 1)).card = 1 := by
      rw [show Finset.univ.filter (fun ψ : DirichletCharacter ℂ (3 ^ 1) => ¬ ψ ≠ 1) = {1} by ext ψ; simp]; simp
    rw [Finset.card_univ, card_dirichletCharacter_eq_totient, h1] at hsplit
    change 0 < (Finset.univ.filter (fun ψ : DirichletCharacter ℂ (3 ^ 1) => ψ ≠ 1)).card
    have htot3 : (3 ^ 1).totient = 2 := by decide
    omega
  obtain ⟨χ, hχ⟩ := hne_χ; obtain ⟨ψ, hψ⟩ := hne_ψ
  exact ⟨χ, ψ, hχ, hψ, by simpa using mellin_transfer_flat_isometry_all_M_ge_2 (by decide) (by decide) (by decide) le_rfl hχ hψ⟩

end

end CollatzAnalytic.PadicMellinFlatIsometryBase

/- APAF Bioinformatics | PadicMellinFlatIsometryBase.lean | Approved | 2026-12-29 -/
