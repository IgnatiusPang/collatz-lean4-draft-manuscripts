/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceCore
import Mathlib.Tactic

/-!
# Deflection Termination & Prime-General Valuation Cancellation (`SB #721` Base)

Unconditional, non-closing Side-A foundations for Wave 12 (`collatz_conjecture_closed = false`;
pure `Finset`/`Nat`/`Int`/`Real`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689`
hub imports, zero private helper clones):

1. **Pillar 1: Exact `4 mod 9` active `k = 2` hot-lift escape on `SB #712` `syrH`, `mod 27`/`mod 81`
   `f_4^{-1}` deflection classification, 2-step `1/40` termination, and `5/119` fixed point:**
   - Reusable public helper `exists_unique_syrNextLift_three_of_mod_nine` for `r3 ∈ {1, 2}`.
   - Exact `syrH` two-step halving-and-lift identity and lower bound at `y ≡ 4 mod 9` (plus zero
     `k = 1` and zero `k = 4` unit preimages).
   - Complete `mod 27` classification of `f_4^{-1}` on `y ≡ 7 mod 9`, and 2-step `f_4^{-1}`
     termination for every integer `y ≡ 79 mod 81` (covering both `1/40` and `565 mod 6561`).
   - Exact rational `1/40` chain, `∀ M ≥ 1` congruence termination theorem, and exact `5/119`
     `7 mod 9`-shielded `f_1^{-1} ∘ f_6^{-1}` fixed-point identity.
2. **Pillar 2: Prime-general valuation-stratified top-digit annihilation on `SB #719` collisions:**
   - For every odd prime `p` and `B ≤ A`, `p^2 ∣ (2^A - 2^B) ↔ orderOf (2 : ZMod (p^2)) ∣ (A - B)`,
     plus symmetric `Int.natAbs` corollary and concrete periods `6, 20, 21` at `p = 3, 5, 7`.
   - Whenever `p^2` divides the top `t = k - 2` term difference of `SB #719`'s `(k - 1)`-term
     collision sum (`3 ≤ k ≤ b`), that leading term vanishes identically modulo `p^k`, collapsing
     the coarse collision congruence to the strictly shorter `(k - 2)`-term sum (specialising at
     `k = 5, p = 3` to `6 ∣ |A_3 - B_3|`).
-/

namespace CollatzAnalytic.KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseBase

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase
open CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityCore
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase
open CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionBase
open CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdCore
open CollatzAnalytic.KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceBase

/-! ## 1. Pillar 1: `4 mod 9` Active `k = 2` Escape & 2-Step `1/40` Deflection Termination -/

/-- Whenever `z ∈ (ZMod (3^(l+2)))ˣ` satisfies `z.val.val % 9 = 3 * r3 + 1` with `r3 ∈ {1, 2}`,
`z` admits a unique `syrNextLift 3 l` preimage `v` with `v.val.val % 3 = r3`, yielding the
exact single-lift `syrH` halving identity. -/
theorem exists_unique_syrNextLift_three_of_mod_nine (l : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (z : (ZMod (3 ^ (l + 2)))ˣ) (r3 : ℕ) (hr3 : r3 = 1 ∨ r3 = 2)
    (hm9 : z.val.val % 9 = 3 * r3 + 1) :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ v : (ZMod (3 ^ (l + 1)))ˣ, z = syrNextLift 3 l v ∧ v.val.val % 3 = r3 ∧
      syrH 3 (by decide) q (l + 1) ((twoUnit 3 (l + 2) (by decide))⁻¹ * z) =
        q * syrH 3 (by decide) q (l + 1) z +
          3 * (1 - q) * syrH 3 (by decide) q l v := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set vNat := z.val.val / 3
  have hz_eq : z.val.val = 3 * vNat + 1 := by omega
  have hv_mod3 : vNat % 3 = r3 := by omega
  have hv_lt : vNat < 3 ^ (l + 1) := by
    have hz_lt : z.val.val < 3 ^ (l + 2) := z.val.val_lt
    have hpow : 3 ^ (l + 2) = 3 * 3 ^ (l + 1) := by ring
    omega
  have hv_cop : Nat.Coprime vNat (3 ^ (l + 1)) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by
      intro hd; rcases hd with ⟨t, ht⟩; rcases hr3 with rfl | rfl <;> omega)).symm.pow_right (l + 1)
  let v : (ZMod (3 ^ (l + 1)))ˣ := ((ZMod.isUnit_iff_coprime vNat (3 ^ (l + 1))).mpr hv_cop).unit
  have hv_val : v.val.val = vNat := by
    change ((vNat : ZMod (3 ^ (l + 1)))).val = vNat
    exact ZMod.val_natCast_of_lt hv_lt
  have hz_lift : z = syrNextLift 3 l v := by
    apply Units.ext
    change (z : ZMod (3 ^ (l + 2))) = ((3 * v.val.val + 1 : ℕ) : ZMod (3 ^ (l + 2)))
    rw [hv_val, ← hz_eq, ZMod.natCast_zmod_val]
  have huniq : ∀ v' : (ZMod (3 ^ (l + 1)))ˣ, z = syrNextLift 3 l v' ↔ v' = v := fun v' =>
    ⟨fun h' => syrNextLift_injective 3 l (h'.symm.trans hz_lift), fun h' => by rw [h', hz_lift]⟩
  have hhalv := syrH_halving_eq 3 (hp2 := by decide) hq0 hq1 l z
  have hsum_eq : ∑ v' : (ZMod (3 ^ (l + 1)))ˣ,
      (if z = syrNextLift 3 l v' then syrH 3 (by decide) q l v' else 0) =
      syrH 3 (by decide) q l v := by simp [huniq]
  rw [hsum_eq] at hhalv
  exact ⟨v, hz_lift, by rwa [hv_val], by simpa using hhalv⟩

/-- **Exact `4 mod 9` active `k = 2` hot-lift escape on `SB #712` `syrH`:**
for every `l : ℕ`, `0 < q < 1`, and `y ∈ (ZMod (3^(l+2)))ˣ` with `y.val.val % 9 = 4`:
1. `k = 1` (`2 * y ≡ 8 mod 9`) has zero unit preimage, so `syrH y = q * syrH (2 * y)`.
2. `k = 2` (`4 * y ≡ 7 mod 9`) carries a unique unit lift `v₂` with `v₂ % 3 = 2`, giving
   `syrH y = q^2 * syrH (4 * y) + 3 * q * (1 - q) * syrH v₂` and
   `3 * q * (1 - q) * syrH v₂ ≤ syrH y`.
3. `k = 4` (`16 * y ≡ 1 mod 9`) has zero unit preimage (`∀ v, 16 * y ≠ syrNextLift 3 l v`). -/
theorem syrH_four_mod_nine_active_k2_escape (l : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (y : (ZMod (3 ^ (l + 2)))ˣ) (hy : y.val.val % 9 = 4) :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let u2 := twoUnit 3 (l + 2) (by decide)
    (∀ v : (ZMod (3 ^ (l + 1)))ˣ, u2 * y ≠ syrNextLift 3 l v) ∧
    (syrH 3 (by decide) q (l + 1) y = q * syrH 3 (by decide) q (l + 1) (u2 * y)) ∧
    (∀ v : (ZMod (3 ^ (l + 1)))ˣ, u2 ^ 4 * y ≠ syrNextLift 3 l v) ∧
    (∃ v₂ : (ZMod (3 ^ (l + 1)))ˣ, u2 ^ 2 * y = syrNextLift 3 l v₂ ∧ v₂.val.val % 3 = 2 ∧
      syrH 3 (by decide) q (l + 1) y =
        q ^ 2 * syrH 3 (by decide) q (l + 1) (u2 ^ 2 * y) +
          3 * q * (1 - q) * syrH 3 (by decide) q l v₂ ∧
      3 * q * (1 - q) * syrH 3 (by decide) q l v₂ ≤ syrH 3 (by decide) q (l + 1) y) := by
  intro _ u2
  have hmod : ∀ k : ℕ, (u2 ^ k * y : (ZMod (3 ^ (l + 2)))ˣ).val.val % 9 = (2 ^ k * y.val.val) % 9 :=
    fun k => by simpa only [u2] using twoUnit_pow_mul_val_mod_nine l k y
  have hm1 : (u2 * y : (ZMod (3 ^ (l + 2)))ˣ).val.val % 9 = 8 := by
    have h := hmod 1; rw [pow_one] at h; omega
  have hm2 : (u2 ^ 2 * y : (ZMod (3 ^ (l + 2)))ˣ).val.val % 9 = 7 := by
    have h := hmod 2; omega
  have hm4 : (u2 ^ 4 * y : (ZMod (3 ^ (l + 2)))ˣ).val.val % 9 = 1 := by
    have h := hmod 4; omega
  have hno1 : ∀ v : (ZMod (3 ^ (l + 1)))ˣ, u2 * y ≠ syrNextLift 3 l v :=
    not_syrNextLift_three_of_mod_nine l (by omega) (by omega)
  have hno4 : ∀ v : (ZMod (3 ^ (l + 1)))ˣ, u2 ^ 4 * y ≠ syrNextLift 3 l v :=
    not_syrNextLift_three_of_mod_nine l (by omega) (by omega)
  have hstep1 : syrH 3 (by decide) q (l + 1) y = q * syrH 3 (by decide) q (l + 1) (u2 * y) := by
    have h := syrH_halving_eq 3 (hp2 := by decide) hq0 hq1 l (u2 * y)
    have hsum0 : ∑ v : (ZMod (3 ^ (l + 1)))ˣ,
        (if u2 * y = syrNextLift 3 l v then syrH 3 (by decide) q l v else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [hno1 v]
    rw [hsum0, mul_zero, add_zero] at h
    simpa [u2, inv_mul_cancel_left] using h
  obtain ⟨v₂, hv₂_eq, hv₂_mod, hv₂_H⟩ :=
    exists_unique_syrNextLift_three_of_mod_nine l hq0 hq1 (u2 ^ 2 * y) 2 (Or.inr rfl) (by omega)
  have hcancel : u2⁻¹ * (u2 ^ 2 * y) = u2 * y := by
    rw [sq, mul_assoc, inv_mul_cancel_left]
  rw [show ((twoUnit 3 (l + 2) (by decide))⁻¹ * (u2 ^ 2 * y)) = u2 * y from hcancel] at hv₂_H
  have hcomb : syrH 3 (by decide) q (l + 1) y =
      q ^ 2 * syrH 3 (by decide) q (l + 1) (u2 ^ 2 * y) +
        3 * q * (1 - q) * syrH 3 (by decide) q l v₂ := by
    rw [hstep1, hv₂_H]; ring
  have hlb : 3 * q * (1 - q) * syrH 3 (by decide) q l v₂ ≤ syrH 3 (by decide) q (l + 1) y := by
    rw [hcomb]
    have hnn : 0 ≤ q ^ 2 * syrH 3 (by decide) q (l + 1) (u2 ^ 2 * y) :=
      mul_nonneg (sq_nonneg q) (syrH_nonneg 3 hq0 hq1 (l + 1) _)
    linarith
  exact ⟨hno1, hstep1, hno4, ⟨v₂, hv₂_eq, hv₂_mod, hcomb, hlb⟩⟩

/-- Specialisation of `syrH_four_mod_nine_active_k2_escape` at `q = 1/2` (`α = 1`):
`(3 / 4 : ℝ) * syrH v₂ ≤ syrH y`. -/
theorem syrH_four_mod_nine_active_k2_escape_half (l : ℕ)
    (y : (ZMod (3 ^ (l + 2)))ˣ) (hy : y.val.val % 9 = 4) :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let u2 := twoUnit 3 (l + 2) (by decide)
    ∃ v₂ : (ZMod (3 ^ (l + 1)))ˣ, u2 ^ 2 * y = syrNextLift 3 l v₂ ∧ v₂.val.val % 3 = 2 ∧
      (3 / 4 : ℝ) * syrH 3 (by decide) (1 / 2) l v₂ ≤
        syrH 3 (by decide) (1 / 2) (l + 1) y := by
  intro _ u2
  obtain ⟨_, _, _, ⟨v₂, hv₂_eq, hv₂_mod, _, hlb⟩⟩ :=
    syrH_four_mod_nine_active_k2_escape l (q := 1 / 2) (by norm_num) (by norm_num) y hy
  exact ⟨v₂, hv₂_eq, hv₂_mod, by linarith⟩

/-- **Complete `mod 27` classification of `f_4^{-1}` on `y ≡ 7 mod 9`:**
for any `y, x₁ : ℤ` with `3 * x₁ + 1 = 16 * y`:
- `y % 27 = 25 → x₁ % 9 = 7` (stays on the annihilated `7 mod 9` spine),
- `y % 27 = 16 → x₁ % 9 = 4` (deflects directly into `4 mod 9`),
- `y % 27 = 7 → x₁ % 9 = 1` (terminates immediately: `9 ∣ 16 * x₁ - 1`). -/
theorem seven_mod_nine_f4inv_mod27_classification {y x₁ : ℤ}
    (_hy : y % 9 = 7) (hx₁ : 3 * x₁ + 1 = 16 * y) :
    (y % 27 = 25 → x₁ % 9 = 7) ∧
    (y % 27 = 16 → x₁ % 9 = 4) ∧
    (y % 27 = 7 → x₁ % 9 = 1) :=
  ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- **Two-step `f_4^{-1}` termination on every integer `y ≡ 79 mod 81`**
(covering both `1/40` and `argmin_18 = 565 mod 6561`):
for all `M ≥ 1`, if `3 * x₁ + 1 ≡ 16 * y [ZMOD 3^(M+3)]` and `3 * x₂ + 1 ≡ 16 * x₁ [ZMOD 3^(M+2)]`,
then `x₁ % 27 = 16`, `x₂ % 9 = 4`, `9 ∣ 16 * x₂ - 1` (terminating `f_4^{-1}` at step 2 with zero
unit preimage), and `4 * x₂ % 9 = 7` (opening the active `k = 2` unit lift `v₂ % 3 = 2`). -/
theorem seventy_nine_mod_81_two_step_f4inv_termination (M : ℕ) (hM : 1 ≤ M)
    {y x₁ x₂ : ℤ} (hy : y % 81 = 79)
    (hx₁ : 3 * x₁ + 1 ≡ 16 * y [ZMOD (3 : ℤ) ^ (M + 3)])
    (hx₂ : 3 * x₂ + 1 ≡ 16 * x₁ [ZMOD (3 : ℤ) ^ (M + 2)]) :
    x₁ % 27 = 16 ∧ x₂ % 9 = 4 ∧ (9 : ℤ) ∣ 16 * x₂ - 1 ∧ (4 * x₂) % 9 = 7 ∧
      (∃ v₂ : ℤ, 3 * v₂ + 1 = 4 * x₂ ∧ v₂ % 3 = 2) := by
  have h81_dvd : (81 : ℤ) ∣ (3 : ℤ) ^ (M + 3) := by
    rw [show (81 : ℤ) = (3 : ℤ) ^ 4 by norm_num]
    exact pow_dvd_pow (3 : ℤ) (by omega)
  have h27_dvd : (27 : ℤ) ∣ (3 : ℤ) ^ (M + 2) := by
    rw [show (27 : ℤ) = (3 : ℤ) ^ 3 by norm_num]
    exact pow_dvd_pow (3 : ℤ) (by omega)
  have h1 : (81 : ℤ) ∣ 16 * y - (3 * x₁ + 1) :=
    Int.dvd_trans h81_dvd (Int.modEq_iff_dvd.mp hx₁)
  have h2 : (27 : ℤ) ∣ 16 * x₁ - (3 * x₂ + 1) :=
    Int.dvd_trans h27_dvd (Int.modEq_iff_dvd.mp hx₂)
  rcases h1 with ⟨k₁, hk₁⟩
  rcases h2 with ⟨k₂, hk₂⟩
  have hx₁_m27 : x₁ % 27 = 16 := by omega
  have hx₂_m9 : x₂ % 9 = 4 := by omega
  have hdvd9 : (9 : ℤ) ∣ 16 * x₂ - 1 := by omega
  have h4x₂ : (4 * x₂) % 9 = 7 := by omega
  exact ⟨hx₁_m27, hx₂_m9, hdvd9, h4x₂, ⟨(4 * x₂ - 1) / 3, by omega, by omega⟩⟩

/-- **Exact rational `1/40` two-step deflection chain and `5/119` shielded fixed point:**
- `f_4^{-1}(1/40) = -1/5`, `f_4^{-1}(-1/5) = -7/5`, `f_4^{-1}(-7/5) = -39/5 = 3 * (-13/5)`
  (exiting `ℤ_3ˣ`), and `f_2^{-1}(-7/5) = -11/5` (unit in `ℤ_3ˣ`).
- `f_6^{-1}(5/119) = 67/119`, `f_1^{-1}(67/119) = 5/119` (`119 * 7 ≡ 5 [ZMOD 9]`), and
  `f_4^{-1}(5/119) = -13/119` (`119 * 16 ≡ -13 [ZMOD 27]`). -/
theorem one_fortieth_and_five_over_119_rational_identities :
    (3 * (-1 / 5 : ℚ) + 1 = 16 * (1 / 40) ∧
     3 * (-7 / 5 : ℚ) + 1 = 16 * (-1 / 5) ∧
     3 * (-39 / 5 : ℚ) + 1 = 16 * (-7 / 5) ∧
     (-39 / 5 : ℚ) = 3 * (-13 / 5) ∧
     3 * (-11 / 5 : ℚ) + 1 = 4 * (-7 / 5)) ∧
    (3 * (67 / 119 : ℚ) + 1 = 64 * (5 / 119) ∧
     3 * (5 / 119 : ℚ) + 1 = 2 * (67 / 119) ∧
     (119 : ℤ) * 7 ≡ 5 [ZMOD 9] ∧
     3 * (-13 / 119 : ℚ) + 1 = 16 * (5 / 119) ∧
     (119 : ℤ) * 16 ≡ -13 [ZMOD 27]) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by decide, by norm_num, by decide⟩⟩

/-- **Exact 2-step `1/40` deflection termination for all `M ≥ 1`:**
if `40 * y ≡ 1 [ZMOD 3^(M+3)]`, `3 * x₁ + 1 ≡ 16 * y [ZMOD 3^(M+3)]`,
`3 * x₂ + 1 ≡ 16 * x₁ [ZMOD 3^(M+2)]`, and `3 * x₂₂ + 1 ≡ 4 * x₂ [ZMOD 3^(M+1)]`,
then `5 * x₁ ≡ -1 [ZMOD 3^(M+2)]`, `5 * x₂ ≡ -7 [ZMOD 3^(M+1)]`, `x₂ % 9 = 4`,
`9 ∣ 16 * x₂ - 1`, and `5 * x₂₂ ≡ -11 [ZMOD 3^M]`. -/
theorem one_fortieth_two_step_deflection_termination_all_M (M : ℕ) (hM : 1 ≤ M)
    {y x₁ x₂ x₂₂ : ℤ}
    (hy : 40 * y ≡ 1 [ZMOD (3 : ℤ) ^ (M + 3)])
    (hx₁ : 3 * x₁ + 1 ≡ 16 * y [ZMOD (3 : ℤ) ^ (M + 3)])
    (hx₂ : 3 * x₂ + 1 ≡ 16 * x₁ [ZMOD (3 : ℤ) ^ (M + 2)])
    (hx₂₂ : 3 * x₂₂ + 1 ≡ 4 * x₂ [ZMOD (3 : ℤ) ^ (M + 1)]) :
    5 * x₁ ≡ -1 [ZMOD (3 : ℤ) ^ (M + 2)] ∧
    5 * x₂ ≡ -7 [ZMOD (3 : ℤ) ^ (M + 1)] ∧
    x₂ % 9 = 4 ∧ (9 : ℤ) ∣ 16 * x₂ - 1 ∧
    5 * x₂₂ ≡ -11 [ZMOD (3 : ℤ) ^ M] := by
  have hcancel3 : ∀ k : ℕ, ∀ a b : ℤ,
      3 * a ≡ 3 * b [ZMOD (3 : ℤ) ^ (k + 1)] → a ≡ b [ZMOD (3 : ℤ) ^ k] := fun k a b h => by
    rw [Int.modEq_iff_dvd] at h ⊢
    rw [show 3 * b - 3 * a = 3 * (b - a) by ring, pow_succ'] at h
    exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h
  have h5x₁_3 : 3 * (5 * x₁) ≡ 3 * (-1) [ZMOD (3 : ℤ) ^ (M + 3)] := by
    have hmul : 5 * (3 * x₁ + 1) ≡ 5 * (16 * y) [ZMOD (3 : ℤ) ^ (M + 3)] :=
      hx₁.mul_left 5
    have h2 : 2 * (40 * y) ≡ 2 * 1 [ZMOD (3 : ℤ) ^ (M + 3)] := hy.mul_left 2
    have hcomb : 5 * (3 * x₁ + 1) ≡ 2 [ZMOD (3 : ℤ) ^ (M + 3)] := by
      have heq : 5 * (16 * y) = 2 * (40 * y) := by ring
      rw [heq] at hmul; exact hmul.trans (by simpa using h2)
    rw [Int.modEq_iff_dvd] at hcomb ⊢
    rwa [show 3 * (-1) - 3 * (5 * x₁) = 2 - 5 * (3 * x₁ + 1) by ring]
  have h5x₁ : 5 * x₁ ≡ -1 [ZMOD (3 : ℤ) ^ (M + 2)] := hcancel3 (M + 2) (5 * x₁) (-1) h5x₁_3
  have h5x₂_3 : 3 * (5 * x₂) ≡ 3 * (-7) [ZMOD (3 : ℤ) ^ (M + 2)] := by
    have hmul : 5 * (3 * x₂ + 1) ≡ 16 * (5 * x₁) [ZMOD (3 : ℤ) ^ (M + 2)] := by
      have := hx₂.mul_left 5
      rwa [show 5 * (16 * x₁) = 16 * (5 * x₁) by ring] at this
    have hcomb : 5 * (3 * x₂ + 1) ≡ -16 [ZMOD (3 : ℤ) ^ (M + 2)] :=
      hmul.trans (by simpa using h5x₁.mul_left 16)
    rw [Int.modEq_iff_dvd] at hcomb ⊢
    rwa [show 3 * (-7) - 3 * (5 * x₂) = -16 - 5 * (3 * x₂ + 1) by ring]
  have h5x₂ : 5 * x₂ ≡ -7 [ZMOD (3 : ℤ) ^ (M + 1)] := hcancel3 (M + 1) (5 * x₂) (-7) h5x₂_3
  have h9_dvd : (9 : ℤ) ∣ (3 : ℤ) ^ (M + 1) := by
    rw [show (9 : ℤ) = (3 : ℤ) ^ 2 by norm_num]
    exact pow_dvd_pow (3 : ℤ) (by omega)
  have hx₂_m9 : x₂ % 9 = 4 := by
    have hd : (9 : ℤ) ∣ -7 - 5 * x₂ := Int.dvd_trans h9_dvd (Int.modEq_iff_dvd.mp h5x₂)
    rcases hd with ⟨k, hk⟩
    omega
  have hdvd9 : (9 : ℤ) ∣ 16 * x₂ - 1 := by omega
  have h5x₂₂_3 : 3 * (5 * x₂₂) ≡ 3 * (-11) [ZMOD (3 : ℤ) ^ (M + 1)] := by
    have hmul : 5 * (3 * x₂₂ + 1) ≡ 4 * (5 * x₂) [ZMOD (3 : ℤ) ^ (M + 1)] := by
      have := hx₂₂.mul_left 5
      rwa [show 5 * (4 * x₂) = 4 * (5 * x₂) by ring] at this
    have hcomb : 5 * (3 * x₂₂ + 1) ≡ -28 [ZMOD (3 : ℤ) ^ (M + 1)] :=
      hmul.trans (by simpa using h5x₂.mul_left 4)
    rw [Int.modEq_iff_dvd] at hcomb ⊢
    rwa [show 3 * (-11) - 3 * (5 * x₂₂) = -28 - 5 * (3 * x₂₂ + 1) by ring]
  have h5x₂₂ : 5 * x₂₂ ≡ -11 [ZMOD (3 : ℤ) ^ M] := hcancel3 M (5 * x₂₂) (-11) h5x₂₂_3
  exact ⟨h5x₁, h5x₂, hx₂_m9, hdvd9, h5x₂₂⟩

/-! ## 2. Pillar 2: Prime-General Valuation-Stratified Top-Digit Annihilation -/

/-- For every odd prime `p` and `B ≤ A`, `p^2 ∣ (2^A - 2^B) ↔ orderOf (2 : ZMod (p^2)) ∣ (A - B)`. -/
theorem pow_two_sub_dvd_prime_sq_iff_orderOf {p : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    {A B : ℕ} (hBA : B ≤ A) :
    (p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ A - (2 : ℤ) ^ B) ↔ orderOf (2 : ZMod (p ^ 2)) ∣ (A - B) := by
  have hcop_nat : Nat.Coprime (2 ^ B) (p ^ 2) :=
    (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun hd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_fact.out).mp hd).symm)).pow_left B).pow_right 2
  have hcop : IsCoprime ((2 : ℤ) ^ B) ((p : ℤ) ^ 2) := by
    simpa [Nat.cast_pow] using (Nat.isCoprime_iff_coprime.mpr hcop_nat)
  have hfac : (2 : ℤ) ^ A - (2 : ℤ) ^ B = (2 : ℤ) ^ B * ((2 : ℤ) ^ (A - B) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, show B + (A - B) = A by omega]
  rw [hfac, hcop.symm.dvd_mul_left_iff]
  have hzmod : ((p : ℤ) ^ 2 ∣ (2 : ℤ) ^ (A - B) - 1) ↔
      ((2 : ZMod (p ^ 2)) ^ (A - B) = 1) := by
    have hcast_eq : (((2 : ℤ) ^ (A - B) - 1 : ℤ) : ZMod (p ^ 2)) =
        (2 : ZMod (p ^ 2)) ^ (A - B) - 1 := by push_cast; rfl
    rw [show (p : ℤ) ^ 2 = ((p ^ 2 : ℕ) : ℤ) by norm_cast,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, hcast_eq, sub_eq_zero]
  exact hzmod.trans (orderOf_dvd_iff_pow_eq_one.symm)

/-- Symmetric `Int.natAbs` form of `pow_two_sub_dvd_prime_sq_iff_orderOf` for arbitrary `A, B : ℕ`. -/
theorem pow_two_sub_dvd_prime_sq_iff_orderOf_natAbs {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (A B : ℕ) :
    (p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ A - (2 : ℤ) ^ B) ↔
      orderOf (2 : ZMod (p ^ 2)) ∣ ((A : ℤ) - (B : ℤ)).natAbs := by
  by_cases hBA : B ≤ A
  · rw [show ((A : ℤ) - (B : ℤ)).natAbs = A - B by omega]
    exact pow_two_sub_dvd_prime_sq_iff_orderOf hp2 hBA
  · have hAB : A ≤ B := by omega
    rw [show ((A : ℤ) - (B : ℤ)).natAbs = B - A by omega,
      show (2 : ℤ) ^ A - (2 : ℤ) ^ B = -((2 : ℤ) ^ B - (2 : ℤ) ^ A) by ring, dvd_neg]
    exact pow_two_sub_dvd_prime_sq_iff_orderOf hp2 hAB

/-- Concrete prime-dependent periods `orderOf (2 : ZMod (p^2))` at `p = 3, 5, 7`. -/
theorem orderOf_two_zmod_sq_p3_p5_p7 :
    orderOf (2 : ZMod (3 ^ 2)) = 6 ∧
    orderOf (2 : ZMod (5 ^ 2)) = 20 ∧
    orderOf (2 : ZMod (7 ^ 2)) = 21 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [orderOf_eq_iff (by norm_num : 0 < 6)]
    exact ⟨by decide, fun m hm hpos => by interval_cases m <;> decide⟩
  · rw [orderOf_eq_iff (by norm_num : 0 < 20)]
    exact ⟨by decide, fun m hm hpos => by interval_cases m <;> decide⟩
  · rw [orderOf_eq_iff (by norm_num : 0 < 21)]
    exact ⟨by decide, fun m hm hpos => by interval_cases m <;> decide⟩

/-- Split the top term `t = k - 2` off `SB #719`'s `(k - 1)`-term collision sum (`3 ≤ k ≤ b`). -/
private lemma sum_split_top_term {k : ℕ} (hk3 : 3 ≤ k) (f : ℕ → ℤ) :
    (∑ t : Fin (k - 1), f t.val) =
      (∑ t : Fin (k - 2), f t.val) + f (k - 2) := by
  have heq : k - 1 = (k - 2) + 1 := by omega
  let e : Fin ((k - 2) + 1) ≃ Fin (k - 1) := finCongr heq.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  congr 1

/-- **Prime-general valuation-stratified top-digit annihilation on `SB #719` collisions:**
for every odd prime `p`, `3 ≤ k ≤ b`, same-sum words `u, v : Fin b → ℕ` agreeing on `< b - k`,
whenever `p^2 ∣ (2 ^ suffixSum u ⟨b - 2, _⟩ - 2 ^ suffixSum v ⟨b - 2, _⟩)`:
1. The leading `t = k - 2` term vanishes identically modulo `p^k`.
2. `syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v` collapses to the strictly shorter
   `(k - 2)`-term congruence modulo `p^k`. -/
theorem syrPrefixRes_valuation_top_term_annihilation {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {b k : ℕ} (hk3 : 3 ≤ k) (hkb : k ≤ b)
    {u v : Fin b → ℕ} (hsum : ∑ j : Fin b, u j = ∑ j : Fin b, v j)
    (hpre : ∀ i : Fin b, i.val < b - k → u i = v i)
    (htop : (p : ℤ) ^ 2 ∣
      ((2 : ℤ) ^ suffixSum u ⟨b - 2, by omega⟩ - (2 : ℤ) ^ suffixSum v ⟨b - 2, by omega⟩)) :
    let topTerm : ℤ := (p : ℤ) ^ (k - 2) *
      ((2 : ℤ) ^ suffixSum u ⟨b - 2, by omega⟩ - (2 : ℤ) ^ suffixSum v ⟨b - 2, by omega⟩)
    (p : ℤ) ^ k ∣ topTerm ∧
    (syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v ↔
      (p : ℤ) ^ k ∣ ∑ t : Fin (k - 2), (p : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by omega⟩)) := by
  intro topTerm
  have hpk : (p : ℤ) ^ k = (p : ℤ) ^ (k - 2) * (p : ℤ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have htop_dvd : (p : ℤ) ^ k ∣ topTerm := by
    rw [hpk]; exact mul_dvd_mul_left _ htop
  refine ⟨htop_dvd, ?_⟩
  have hbase := syrPrefixRes_sameSum_lcp_eq_iff_dvd (p := p) hp2 (b := b) (k := k) (e := 0)
    (by omega) hkb hsum hpre
  change syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v ↔
      (p : ℤ) ^ k ∣ ∑ t : Fin (k - 1), (p : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by omega⟩) at hbase
  rw [hbase]
  have hf_split :
      (∑ t : Fin (k - 1), (p : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by omega⟩)) =
      (∑ t : Fin (k - 2), (p : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by omega⟩)) + topTerm := by
    have h1 := sum_split_top_term hk3
      (fun t => if h : t < k - 1 then (p : ℤ) ^ t *
        ((2 : ℤ) ^ suffixSum u ⟨b - k + t, by omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨b - k + t, by omega⟩) else 0)
    have hlhs : (∑ t : Fin (k - 1), (p : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by omega⟩)) =
      ∑ t : Fin (k - 1), (if h : t.val < k - 1 then (p : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by omega⟩) else 0) :=
      Finset.sum_congr rfl fun t _ => by simp [t.isLt]
    have hsub : (∑ t : Fin (k - 2), (if h : t.val < k - 1 then (p : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by omega⟩) else 0)) =
      ∑ t : Fin (k - 2), (p : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by omega⟩) :=
      Finset.sum_congr rfl fun t _ => by simp [show t.val < k - 1 by omega]
    have hlast : (if h : k - 2 < k - 1 then (p : ℤ) ^ (k - 2) *
        ((2 : ℤ) ^ suffixSum u ⟨b - k + (k - 2), by omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨b - k + (k - 2), by omega⟩) else 0) = topTerm := by
      simp only [show k - 2 < k - 1 by omega, ↓reduceDIte, topTerm]
      congr 2 <;> congr 1 <;> congr 1 <;> (ext; dsimp only; omega)
    rw [hlhs, h1, hsub, hlast]
  rw [hf_split]
  exact ⟨fun h => (dvd_add_left htop_dvd).mp h, fun h => dvd_add h htop_dvd⟩

/-- `orderOf`-hypothesis corollary of `syrPrefixRes_valuation_top_term_annihilation`. -/
theorem syrPrefixRes_valuation_top_term_annihilation_orderOf {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {b k : ℕ} (hk3 : 3 ≤ k) (hkb : k ≤ b)
    {u v : Fin b → ℕ} (hsum : ∑ j : Fin b, u j = ∑ j : Fin b, v j)
    (hpre : ∀ i : Fin b, i.val < b - k → u i = v i)
    (hord : orderOf (2 : ZMod (p ^ 2)) ∣
      ((suffixSum u ⟨b - 2, by omega⟩ : ℤ) - (suffixSum v ⟨b - 2, by omega⟩ : ℤ)).natAbs) :
    syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v ↔
      (p : ℤ) ^ k ∣ ∑ t : Fin (k - 2), (p : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by omega⟩) :=
  (syrPrefixRes_valuation_top_term_annihilation hp2 hk3 hkb hsum hpre
    ((pow_two_sub_dvd_prime_sq_iff_orderOf_natAbs hp2 _ _).mpr hord)).2

/-- **`k = 5, p = 3` specialisation:** triggered exactly when `6 ∣ |A_3 - B_3|`
(`orderOf (2 : ZMod 9) = 6`), collapsing the 4-term collision congruence to 3 terms mod `3^5`. -/
theorem syrPrefixRes_k5_p3_top_term_annihilation {b : ℕ} (h5b : 5 ≤ b)
    {u v : Fin b → ℕ} (hsum : ∑ j : Fin b, u j = ∑ j : Fin b, v j)
    (hpre : ∀ i : Fin b, i.val < b - 5 → u i = v i)
    (h6 : 6 ∣ ((suffixSum u ⟨b - 2, by omega⟩ : ℤ) - (suffixSum v ⟨b - 2, by omega⟩ : ℤ)).natAbs) :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    syrPrefixRes 3 (by decide) b b u = syrPrefixRes 3 (by decide) b b v ↔
      (3 : ℤ) ^ 5 ∣ ∑ t : Fin 3, (3 : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum u ⟨b - 5 + t.val, by omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨b - 5 + t.val, by omega⟩) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf (2 : ZMod (3 ^ 2)) ∣
      ((suffixSum u ⟨b - 2, by omega⟩ : ℤ) - (suffixSum v ⟨b - 2, by omega⟩ : ℤ)).natAbs := by
    rw [orderOf_two_zmod_sq_p3_p5_p7.1]; exact h6
  exact syrPrefixRes_valuation_top_term_annihilation_orderOf (p := 3) (by decide) (by norm_num) h5b
    hsum hpre hord

end CollatzAnalytic.KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseBase

/- APAF Bioinformatics | KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseBase.lean | Approved | 2026-12-28 -/
