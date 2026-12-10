/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import CollatzAnalytic.CycleWordFoundations
import CollatzAnalytic.BilinearCarryConvolutionEnergy
import CollatzAnalytic.ValuationShellCore
import CollatzAnalytic.Tier3ASharpenedFrontierAndSyracuseLock

/-!
# Dual `3`-Adic Syracuse Swap Hypercube & Multi-Scale Triadic Reduction (`Track 30B`)

Formalises the dual `3`-adic Fourier flattening framework:
1. **`syrNumC` & Bi-Radix `2`-Adic / `3`-Adic Shift Duality (`DE-0091`):** exact integer swap
   difference for adjacent halving swaps `(k_{2r}, k_{2r+1})`, yielding both the suffix-only
   `ZMod (3 ^ s)` shift law on `forwardSyrZMod s` and the prefix-only `ZMod (2 ^ S)` lift jump.
2. **Dual `3`-Adic Halving-Swap Hypercube (`norm_dftZMod3_syrSlice_le_syrSwapCosAvg`):** exact
   `2^m` fiber partition on bounded fixed-sum compositions `syrCompSlice s S B` and cosine-product
   Fourier envelope.
3. **Multi-Scale Triadic Depth Reduction (`P1-1` adapted, `v₃(η) = d ↦ s - d`):** exact quotient
   projection `forwardSyrZMod_cast_eq_drop` and character collapse
   `eZMod3_mul_three_pow_forwardSyr_eq_drop` over `ks.drop d`.
-/

namespace CollatzAnalytic.DualSyracuseMultiScaleFlatteningCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.Tier3ASharpenedFrontierAndSyracuseLock

private instance instNeZeroThreePowDSMF (n : ℕ) : NeZero (3 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 3) n)⟩

private instance instNeZeroTwoPowDSMF (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Exact Integer `syrNumC` & Bi-Radix Adjacent-Swap Duality (`DE-0091`) -/

/-- Exact integer Syracuse numerator satisfying `2 ^ ks.sum * x_s = 3 ^ ks.length * x_0 + syrNumC ks`. -/
def syrNumC : List ℕ → ℕ
  | [] => 0
  | b :: rest => 3 ^ rest.length + 2 ^ b * syrNumC rest

lemma syrNumC_append (l₁ l₂ : List ℕ) :
    syrNumC (l₁ ++ l₂) = 3 ^ l₂.length * syrNumC l₁ + 2 ^ l₁.sum * syrNumC l₂ := by
  induction l₁ with
  | nil => simp [syrNumC]
  | cons b rest ih =>
    simp only [List.cons_append, syrNumC, List.length_append, List.sum_cons]
    rw [ih, pow_add, pow_add]
    ring

private lemma two_pow_isUnit_zmod3 (K N : ℕ) : IsUnit ((2 : ZMod (3 ^ N)) ^ K) := by
  have hcop : Nat.Coprime (2 ^ K) (3 ^ N) := Nat.Coprime.pow K N (by decide)
  have heq : ((2 : ZMod (3 ^ N)) ^ K) = ((2 ^ K : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
  rw [heq]
  exact (ZMod.isUnit_iff_coprime (2 ^ K) (3 ^ N)).mpr hcop

lemma two_pow_sum_mul_forwardSyrZMod_eq (N : ℕ) (ks : List ℕ) (r : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ N)) ^ ks.sum * forwardSyrZMod N ks r =
      (3 : ZMod (3 ^ N)) ^ ks.length * r + (syrNumC ks : ZMod (3 ^ N)) := by
  induction ks generalizing r with
  | nil => simp [forwardSyrZMod, syrNumC]
  | cons b rest ih =>
    simp only [forwardSyrZMod, List.sum_cons, List.length_cons, syrNumC]
    have hu : IsUnit ((2 : ZMod (3 ^ N)) ^ b) := two_pow_isUnit_zmod3 b N
    rw [pow_add, mul_assoc, ih (((2 : ZMod (3 ^ N)) ^ b)⁻¹ * (3 * r + 1))]
    have hm : (2 : ZMod (3 ^ N)) ^ b * (3 ^ rest.length * (((2 : ZMod (3 ^ N)) ^ b)⁻¹ * (3 * r + 1)) +
        (syrNumC rest : ZMod (3 ^ N))) =
        3 ^ rest.length * (((2 : ZMod (3 ^ N)) ^ b * ((2 : ZMod (3 ^ N)) ^ b)⁻¹) * (3 * r + 1)) +
          2 ^ b * (syrNumC rest : ZMod (3 ^ N)) := by ring
    rw [hm, ZMod.mul_inv_of_unit _ hu, one_mul]
    push_cast; ring

/-- Swaps adjacent halving pair `(2*r, 2*r + 1)` in `ks : Fin s → ℕ` when `2 * r + 1 < s`. -/
def swapHalvingPair (r : ℕ) {s : ℕ} (ks : Fin s → ℕ) : Fin s → ℕ :=
  fun i =>
    if hr : 2 * r + 1 < s then
      if i.1 = 2 * r then ks ⟨2 * r + 1, hr⟩
      else if i.1 = 2 * r + 1 then ks ⟨2 * r, by omega⟩
      else ks i
    else ks i

private lemma list_ofFn_split_pair {s : ℕ} (r : ℕ) (hr : 2 * r + 1 < s) (ks : Fin s → ℕ) :
    let pre := List.ofFn (fun j : Fin (2 * r) => ks ⟨j.1, by omega⟩)
    let suf := List.ofFn (fun j : Fin (s - 2 - 2 * r) => ks ⟨2 * r + 2 + j.1, by omega⟩)
    List.ofFn ks = pre ++ [ks ⟨2 * r, by omega⟩, ks ⟨2 * r + 1, hr⟩] ++ suf ∧
    List.ofFn (swapHalvingPair r ks) = pre ++ [ks ⟨2 * r + 1, hr⟩, ks ⟨2 * r, by omega⟩] ++ suf := by
  intro pre suf
  have hlen1 : (pre ++ [ks ⟨2 * r, by omega⟩, ks ⟨2 * r + 1, hr⟩] ++ suf).length = s := by simp [pre, suf]; omega
  have hlen2 : (pre ++ [ks ⟨2 * r + 1, hr⟩, ks ⟨2 * r, by omega⟩] ++ suf).length = s := by simp [pre, suf]; omega
  have hget : ∀ (a b : ℕ) (ha : a = ks ⟨2 * r, by omega⟩ ∧ b = ks ⟨2 * r + 1, hr⟩ ∨
        a = ks ⟨2 * r + 1, hr⟩ ∧ b = ks ⟨2 * r, by omega⟩)
      (f : Fin s → ℕ)
      (hf0 : ∀ i : Fin s, i.1 < 2 * r → f i = ks i)
      (hf2r : f ⟨2 * r, by omega⟩ = a) (hf2r1 : f ⟨2 * r + 1, hr⟩ = b)
      (hf_suf : ∀ i : Fin s, 2 * r + 2 ≤ i.1 → f i = ks i)
      (hl : (pre ++ [a, b] ++ suf).length = s),
      List.ofFn f = pre ++ [a, b] ++ suf := by
    intro a b _ f hf0 hf2r hf2r1 hf_suf hl
    apply List.ext_getElem (by rw [List.length_ofFn, ← hl])
    intro i hi1 _
    have his : i < s := by simpa using hi1
    simp only [List.getElem_ofFn, List.append_assoc, List.getElem_append, List.length_ofFn,
      List.length_cons, List.length_nil, pre, suf]
    by_cases h0 : i < 2 * r
    · simp only [h0, ↓reduceDIte]; exact hf0 ⟨i, his⟩ h0
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : i - 2 * r < 2
      · simp only [h1, ↓reduceDIte]
        rcases (by omega : i = 2 * r ∨ i = 2 * r + 1) with rfl | rfl
        · simpa using hf2r
        · simpa [show 2 * r + 1 - 2 * r = 1 by omega] using hf2r1
      · simp only [h1, ↓reduceDIte]
        rw [hf_suf ⟨i, his⟩ (by simp; omega)]
        exact congrArg ks (Fin.ext (by simp; omega))
  refine ⟨hget _ _ (Or.inl ⟨rfl, rfl⟩) ks (fun _ _ => rfl) rfl rfl (fun _ _ => rfl) hlen1,
    hget _ _ (Or.inr ⟨rfl, rfl⟩) (swapHalvingPair r ks)
      (fun i hi => by simp [swapHalvingPair, hr, show i.1 ≠ 2 * r by omega, show i.1 ≠ 2 * r + 1 by omega])
      (by simp [swapHalvingPair, hr])
      (by simp [swapHalvingPair, hr])
      (fun i hi => by simp [swapHalvingPair, hr, show i.1 ≠ 2 * r by omega, show i.1 ≠ 2 * r + 1 by omega])
      hlen2⟩

private lemma two_pow_inv_add_zmod3 (a b s : ℕ) :
    ((2 : ZMod (3 ^ s)) ^ (a + b))⁻¹ = ((2 : ZMod (3 ^ s)) ^ a)⁻¹ * ((2 : ZMod (3 ^ s)) ^ b)⁻¹ := by
  have ha := two_pow_isUnit_zmod3 a s
  have hb := two_pow_isUnit_zmod3 b s
  have hab := two_pow_isUnit_zmod3 (a + b) s
  have hmul : (2 : ZMod (3 ^ s)) ^ (a + b) * (((2 : ZMod (3 ^ s)) ^ a)⁻¹ * ((2 : ZMod (3 ^ s)) ^ b)⁻¹) = 1 := by
    rw [pow_add]
    calc ((2 : ZMod (3 ^ s)) ^ a * (2 : ZMod (3 ^ s)) ^ b) *
          (((2 : ZMod (3 ^ s)) ^ a)⁻¹ * ((2 : ZMod (3 ^ s)) ^ b)⁻¹)
        = ((2 : ZMod (3 ^ s)) ^ a * ((2 : ZMod (3 ^ s)) ^ a)⁻¹) *
            ((2 : ZMod (3 ^ s)) ^ b * ((2 : ZMod (3 ^ s)) ^ b)⁻¹) := by ring
      _ = 1 := by rw [ZMod.mul_inv_of_unit _ ha, ZMod.mul_inv_of_unit _ hb, mul_one]
  calc ((2 : ZMod (3 ^ s)) ^ (a + b))⁻¹
      = ((2 : ZMod (3 ^ s)) ^ (a + b))⁻¹ * ((2 : ZMod (3 ^ s)) ^ (a + b) *
          (((2 : ZMod (3 ^ s)) ^ a)⁻¹ * ((2 : ZMod (3 ^ s)) ^ b)⁻¹)) := by rw [hmul, mul_one]
    _ = (((2 : ZMod (3 ^ s)) ^ (a + b))⁻¹ * (2 : ZMod (3 ^ s)) ^ (a + b)) *
          (((2 : ZMod (3 ^ s)) ^ a)⁻¹ * ((2 : ZMod (3 ^ s)) ^ b)⁻¹) := by ring
    _ = _ := by rw [ZMod.inv_mul_of_unit _ hab, one_mul]

/-- **Bi-Radix Adjacent Halving-Swap Duality (`DE-0091` + `Track 30B`):**
adjacent swap `(k_{2r}, k_{2r+1})` produces the exact integer `syrNumC` shift, simultaneously
yielding the suffix-only `ZMod (3 ^ s)` shift and the `ZMod (2 ^ S)` `2`-adic shift. -/
theorem biradix_halving_swap_shift_duality {s : ℕ} (r : ℕ) (hr : 2 * r + 1 < s) (ks : Fin s → ℕ) :
    let preS := (List.ofFn (fun j : Fin (2 * r) => ks ⟨j.1, by omega⟩)).sum
    let sufS := (List.ofFn (fun j : Fin (s - 2 - 2 * r) => ks ⟨2 * r + 2 + j.1, by omega⟩)).sum
    let S := (List.ofFn ks).sum
    ((syrNumC (List.ofFn (swapHalvingPair r ks)) : ℤ) - (syrNumC (List.ofFn ks) : ℤ) =
        (3 : ℤ) ^ (s - 2 - 2 * r) * (2 : ℤ) ^ preS *
          ((2 : ℤ) ^ ks ⟨2 * r + 1, hr⟩ - (2 : ℤ) ^ ks ⟨2 * r, by omega⟩)) ∧
    (forwardSyrZMod s (List.ofFn (swapHalvingPair r ks)) 0 - forwardSyrZMod s (List.ofFn ks) 0 =
        (3 : ZMod (3 ^ s)) ^ (s - 2 - 2 * r) * ((2 : ZMod (3 ^ s)) ^ sufS)⁻¹ *
          (((2 : ZMod (3 ^ s)) ^ ks ⟨2 * r, by omega⟩)⁻¹ - ((2 : ZMod (3 ^ s)) ^ ks ⟨2 * r + 1, hr⟩)⁻¹)) ∧
    (-((inv3ZMod S) ^ s * (syrNumC (List.ofFn (swapHalvingPair r ks)) : ZMod (2 ^ S))) -
        (-((inv3ZMod S) ^ s * (syrNumC (List.ofFn ks) : ZMod (2 ^ S)))) =
        -((inv3ZMod S) ^ (2 + 2 * r) * (2 : ZMod (2 ^ S)) ^ preS *
          ((2 : ZMod (2 ^ S)) ^ ks ⟨2 * r + 1, hr⟩ - (2 : ZMod (2 ^ S)) ^ ks ⟨2 * r, by omega⟩))) := by
  intro preS sufS S
  let pre := List.ofFn (fun j : Fin (2 * r) => ks ⟨j.1, by omega⟩)
  let suf := List.ofFn (fun j : Fin (s - 2 - 2 * r) => ks ⟨2 * r + 2 + j.1, by omega⟩)
  let b₀ := ks ⟨2 * r, by omega⟩
  let b₁ := ks ⟨2 * r + 1, hr⟩
  have hsp := list_ofFn_split_pair r hr ks
  have hlen_suf : suf.length = s - 2 - 2 * r := by simp [suf]
  have hC1 : syrNumC (List.ofFn ks) =
      3 ^ (s - 2 - 2 * r) * (3 ^ 2 * syrNumC pre + 2 ^ preS * (3 + 2 ^ b₀)) + 2 ^ (preS + (b₀ + b₁)) * syrNumC suf := by
    rw [hsp.1, syrNumC_append, syrNumC_append, hlen_suf]
    simp only [List.length_cons, List.length_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, syrNumC]
    change 3 ^ (s - 2 - 2 * r) * (3 ^ 2 * syrNumC pre + 2 ^ preS * (3 ^ 1 + 2 ^ b₀ * (3 ^ 0 + 2 ^ b₁ * 0))) +
      2 ^ (preS + (b₀ + b₁)) * syrNumC suf = _
    ring
  have hC2 : syrNumC (List.ofFn (swapHalvingPair r ks)) =
      3 ^ (s - 2 - 2 * r) * (3 ^ 2 * syrNumC pre + 2 ^ preS * (3 + 2 ^ b₁)) + 2 ^ (preS + (b₀ + b₁)) * syrNumC suf := by
    rw [hsp.2, syrNumC_append, syrNumC_append, hlen_suf]
    simp only [List.length_cons, List.length_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, syrNumC]
    change 3 ^ (s - 2 - 2 * r) * (3 ^ 2 * syrNumC pre + 2 ^ preS * (3 ^ 1 + 2 ^ b₁ * (3 ^ 0 + 2 ^ b₀ * 0))) +
      2 ^ (preS + (b₁ + b₀)) * syrNumC suf = _
    rw [Nat.add_comm b₁ b₀]; ring
  have hdC : (syrNumC (List.ofFn (swapHalvingPair r ks)) : ℤ) - (syrNumC (List.ofFn ks) : ℤ) =
      (3 : ℤ) ^ (s - 2 - 2 * r) * (2 : ℤ) ^ preS * ((2 : ℤ) ^ b₁ - (2 : ℤ) ^ b₀) := by
    zify [hC1, hC2]
    ring
  have hsum_eq : (List.ofFn (swapHalvingPair r ks)).sum = S := by
    rw [hsp.2]; dsimp [S]; rw [hsp.1]
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]; ring
  have hS_split : S = preS + b₀ + b₁ + sufS := by
    dsimp [S]; rw [hsp.1]; simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]; ring
  refine ⟨hdC, ?_, ?_⟩
  · have hmul1 := two_pow_sum_mul_forwardSyrZMod_eq s (List.ofFn ks) 0
    have hmul2 := two_pow_sum_mul_forwardSyrZMod_eq s (List.ofFn (swapHalvingPair r ks)) 0
    rw [mul_zero, zero_add] at hmul1 hmul2; rw [hsum_eq] at hmul2
    have hdiff_C : (2 : ZMod (3 ^ s)) ^ S *
        (forwardSyrZMod s (List.ofFn (swapHalvingPair r ks)) 0 - forwardSyrZMod s (List.ofFn ks) 0) =
        (((syrNumC (List.ofFn (swapHalvingPair r ks)) : ℤ) - (syrNumC (List.ofFn ks) : ℤ) : ℤ) : ZMod (3 ^ s)) := by
      rw [mul_sub, hmul2, hmul1]; push_cast; rfl
    rw [hdC] at hdiff_C; push_cast at hdiff_C
    have huS := two_pow_isUnit_zmod3 S s
    have hinv_S : ((2 : ZMod (3 ^ s)) ^ S)⁻¹ =
        ((2 : ZMod (3 ^ s)) ^ preS)⁻¹ * ((2 : ZMod (3 ^ s)) ^ b₀)⁻¹ *
          ((2 : ZMod (3 ^ s)) ^ b₁)⁻¹ * ((2 : ZMod (3 ^ s)) ^ sufS)⁻¹ := by
      rw [hS_split, two_pow_inv_add_zmod3, two_pow_inv_add_zmod3, two_pow_inv_add_zmod3]
    have hcancel := congrArg (((2 : ZMod (3 ^ s)) ^ S)⁻¹ * ·) hdiff_C
    rw [← mul_assoc, ZMod.inv_mul_of_unit _ huS, one_mul] at hcancel
    rw [hcancel, hinv_S]
    have hu_pre : ((2 : ZMod (3 ^ s)) ^ preS)⁻¹ * (2 : ZMod (3 ^ s)) ^ preS = 1 :=
      ZMod.inv_mul_of_unit _ (two_pow_isUnit_zmod3 preS s)
    have hu_b0 : ((2 : ZMod (3 ^ s)) ^ b₀)⁻¹ * (2 : ZMod (3 ^ s)) ^ b₀ = 1 :=
      ZMod.inv_mul_of_unit _ (two_pow_isUnit_zmod3 b₀ s)
    have hu_b1 : ((2 : ZMod (3 ^ s)) ^ b₁)⁻¹ * (2 : ZMod (3 ^ s)) ^ b₁ = 1 :=
      ZMod.inv_mul_of_unit _ (two_pow_isUnit_zmod3 b₁ s)
    calc _ = (3 : ZMod (3 ^ s)) ^ (s - 2 - 2 * r) * ((2 : ZMod (3 ^ s)) ^ sufS)⁻¹ *
            (((2 : ZMod (3 ^ s)) ^ preS)⁻¹ * (2 : ZMod (3 ^ s)) ^ preS) *
            (((2 : ZMod (3 ^ s)) ^ b₀)⁻¹ * (((2 : ZMod (3 ^ s)) ^ b₁)⁻¹ * (2 : ZMod (3 ^ s)) ^ b₁) -
              ((2 : ZMod (3 ^ s)) ^ b₁)⁻¹ * (((2 : ZMod (3 ^ s)) ^ b₀)⁻¹ * (2 : ZMod (3 ^ s)) ^ b₀)) := by ring
      _ = _ := by rw [hu_pre, hu_b1, hu_b0]; ring
  · have hcast_Z : ((syrNumC (List.ofFn (swapHalvingPair r ks)) : ZMod (2 ^ S)) -
        (syrNumC (List.ofFn ks) : ZMod (2 ^ S))) =
        (3 : ZMod (2 ^ S)) ^ (s - 2 - 2 * r) * (2 : ZMod (2 ^ S)) ^ preS *
          ((2 : ZMod (2 ^ S)) ^ b₁ - (2 : ZMod (2 ^ S)) ^ b₀) := by
      have hz := congrArg (fun z : ℤ => (z : ZMod (2 ^ S))) hdC; push_cast at hz; exact hz
    have hsplit_s : s = (2 + 2 * r) + (s - 2 - 2 * r) := by omega
    have hcancel_3 : (inv3ZMod S) ^ s * (3 : ZMod (2 ^ S)) ^ (s - 2 - 2 * r) = (inv3ZMod S) ^ (2 + 2 * r) := by
      calc (inv3ZMod S) ^ s * (3 : ZMod (2 ^ S)) ^ (s - 2 - 2 * r)
          = (inv3ZMod S ^ (2 + 2 * r) * inv3ZMod S ^ (s - 2 - 2 * r)) * (3 : ZMod (2 ^ S)) ^ (s - 2 - 2 * r) := by
              rw [← pow_add, ← hsplit_s]
        _ = inv3ZMod S ^ (2 + 2 * r) * ((3 : ZMod (2 ^ S)) ^ (s - 2 - 2 * r) * inv3ZMod S ^ (s - 2 - 2 * r)) := by ring
        _ = inv3ZMod S ^ (2 + 2 * r) := by rw [inv3_pow_cancel, mul_one]
    calc -((inv3ZMod S) ^ s * (syrNumC (List.ofFn (swapHalvingPair r ks)) : ZMod (2 ^ S))) -
          -((inv3ZMod S) ^ s * (syrNumC (List.ofFn ks) : ZMod (2 ^ S)))
        = -((inv3ZMod S) ^ s * ((syrNumC (List.ofFn (swapHalvingPair r ks)) : ZMod (2 ^ S)) -
            (syrNumC (List.ofFn ks) : ZMod (2 ^ S)))) := by ring
      _ = _ := by rw [hcast_Z]; calc _ = -(((inv3ZMod S) ^ s * (3 : ZMod (2 ^ S)) ^ (s - 2 - 2 * r)) *
            (2 : ZMod (2 ^ S)) ^ preS * ((2 : ZMod (2 ^ S)) ^ b₁ - (2 : ZMod (2 ^ S)) ^ b₀)) := by ring
          _ = _ := by rw [hcancel_3]

/-! ## 2. Dual `3`-Adic Halving-Swap Hypercube & Multi-Scale Triadic Reduction -/

/-- Additive Fourier character on `ZMod (3 ^ s)`. -/
noncomputable def eZMod3 (s : ℕ) (z : ZMod (3 ^ s)) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * (z.val : ℂ) / ((3 ^ s : ℕ) : ℂ)))

private lemma three_pow_complex_ne_zero (s : ℕ) : ((3 ^ s : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast (pow_ne_zero s (by decide : 3 ≠ 0))

lemma eZMod3_zero (s : ℕ) : eZMod3 s 0 = 1 := by simp [eZMod3]

lemma eZMod3_natCast (s n : ℕ) :
    eZMod3 s (n : ZMod (3 ^ s)) =
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) / ((3 ^ s : ℕ) : ℂ))) := by
  unfold eZMod3; rw [ZMod.val_natCast]
  have hdiv : n = (n / 3 ^ s) * 3 ^ s + n % 3 ^ s := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n (3 ^ s)).symm
  have h3s : ((3 ^ s : ℕ) : ℂ) ≠ 0 := three_pow_complex_ne_zero s
  have hsub : -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((3 ^ s : ℕ) : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * ((n % 3 ^ s : ℕ) : ℂ) / ((3 ^ s : ℕ) : ℂ)) +
        ((-(n / 3 ^ s : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    conv_lhs => rw [hdiv]
    rw [Nat.cast_add, Nat.cast_mul, Int.cast_neg, Int.cast_natCast]
    field_simp [h3s]; ring
  rw [hsub, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma eZMod3_add (s : ℕ) (a b : ZMod (3 ^ s)) :
    eZMod3 s (a + b) = eZMod3 s a * eZMod3 s b := by
  have ha : (a.val : ZMod (3 ^ s)) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod (3 ^ s)) = b := ZMod.natCast_zmod_val b
  conv_lhs => rw [← ha, ← hb, ← Nat.cast_add, eZMod3_natCast]
  conv_rhs => rw [← ha, ← hb, eZMod3_natCast, eZMod3_natCast]
  rw [← Complex.exp_add]; congr 1; rw [Nat.cast_add]; ring

lemma norm_eZMod3 (s : ℕ) (a : ZMod (3 ^ s)) : ‖eZMod3 s a‖ = 1 := by
  unfold eZMod3
  have heq : -(2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / ((3 ^ s : ℕ) : ℂ)) =
      ((-(2 * Real.pi * (a.val : ℝ) / ((3 ^ s : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]; exact Complex.norm_exp_ofReal_mul_I _

/-- Discrete Fourier transform on `ZMod (3 ^ s)`. -/
noncomputable def dftZMod3 (s : ℕ) (f : ZMod (3 ^ s) → ℝ) (η : ZMod (3 ^ s)) : ℂ :=
  ∑ z : ZMod (3 ^ s), (f z : ℂ) * eZMod3 s (η * z)

/-- Multi-scale quotient identity: projecting `forwardSyrZMod s ks 0` mod `3 ^ (s - d)` drops
the first `d` coordinates cleanly (`ks.drop d`). -/
theorem forwardSyrZMod_cast_eq_drop {s d : ℕ} (_hd : d ≤ s) (ks : List ℕ) (hlen : ks.length = s) :
    ZMod.castHom (pow_dvd_pow 3 (Nat.sub_le s d)) (ZMod (3 ^ (s - d))) (forwardSyrZMod s ks 0) =
      forwardSyrZMod (s - d) (ks.drop d) 0 := by
  let f := ZMod.castHom (pow_dvd_pow 3 (Nat.sub_le s d)) (ZMod (3 ^ (s - d)))
  have hcast : ∀ (l : List ℕ) (u : ZMod (3 ^ s)), f (forwardSyrZMod s l u) = forwardSyrZMod (s - d) l (f u) := by
    intro l; induction l with
    | nil => intro u; rfl
    | cons b rest ih =>
      intro u; simp only [forwardSyrZMod]; rw [ih]; congr 1; rw [map_mul, map_add, map_mul, map_one]
      have h2_inv : f (((2 : ZMod (3 ^ s)) ^ b)⁻¹) = ((2 : ZMod (3 ^ (s - d))) ^ b)⁻¹ := by
        have hmul : (2 : ZMod (3 ^ (s - d))) ^ b * f (((2 : ZMod (3 ^ s)) ^ b)⁻¹) = 1 := by
          have h2eq : f ((2 : ZMod (3 ^ s)) ^ b) = (2 : ZMod (3 ^ (s - d))) ^ b := by
            rw [map_pow]; congr 1; change f ((2 : ℕ) : ZMod (3 ^ s)) = ((2 : ℕ) : ZMod (3 ^ (s - d))); exact map_natCast f 2
          rw [← h2eq, ← map_mul, ZMod.mul_inv_of_unit _ (two_pow_isUnit_zmod3 b s), map_one]
        have hu' := two_pow_isUnit_zmod3 b (s - d)
        calc f (((2 : ZMod (3 ^ s)) ^ b)⁻¹)
            = (((2 : ZMod (3 ^ (s - d))) ^ b)⁻¹ * (2 : ZMod (3 ^ (s - d))) ^ b) * f (((2 : ZMod (3 ^ s)) ^ b)⁻¹) := by
                rw [ZMod.inv_mul_of_unit _ hu', one_mul]
          _ = ((2 : ZMod (3 ^ (s - d))) ^ b)⁻¹ * ((2 : ZMod (3 ^ (s - d))) ^ b * f (((2 : ZMod (3 ^ s)) ^ b)⁻¹)) := by ring
          _ = ((2 : ZMod (3 ^ (s - d))) ^ b)⁻¹ := by rw [hmul, mul_one]
      have h3eq : f (3 : ZMod (3 ^ s)) = (3 : ZMod (3 ^ (s - d))) := by
        change f ((3 : ℕ) : ZMod (3 ^ s)) = ((3 : ℕ) : ZMod (3 ^ (s - d))); exact map_natCast f 3
      rw [h2_inv, h3eq]
  have happend : ∀ l₁ l₂ : List ℕ, ∀ u : ZMod (3 ^ s),
      forwardSyrZMod s (l₁ ++ l₂) u = forwardSyrZMod s l₂ (forwardSyrZMod s l₁ u) := by
    intro l₁; induction l₁ with | nil => intro l₂ u; rfl | cons b rest ih => intro l₂ u; simp only [List.cons_append, forwardSyrZMod]; exact ih l₂ _
  conv_lhs => rw [← List.take_append_drop d ks, happend, hcast]
  have hlen_drop : (ks.drop d).length = s - d := by simp [hlen]
  have hmul := two_pow_sum_mul_forwardSyrZMod_eq (s - d) (ks.drop d) (f (forwardSyrZMod s (ks.take d) 0))
  have hmul0 := two_pow_sum_mul_forwardSyrZMod_eq (s - d) (ks.drop d) 0
  have h3p : (3 : ZMod (3 ^ (s - d))) ^ (ks.drop d).length = 0 := by rw [hlen_drop]; exact_mod_cast (ZMod.natCast_self (3 ^ (s - d)))
  rw [h3p, zero_mul, zero_add] at hmul hmul0
  have hu := two_pow_isUnit_zmod3 (ks.drop d).sum (s - d)
  calc forwardSyrZMod (s - d) (ks.drop d) (f (forwardSyrZMod s (ks.take d) 0))
      = ((2 : ZMod (3 ^ (s - d))) ^ (ks.drop d).sum)⁻¹ * ((2 : ZMod (3 ^ (s - d))) ^ (ks.drop d).sum * forwardSyrZMod (s - d) (ks.drop d) _) := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
    _ = ((2 : ZMod (3 ^ (s - d))) ^ (ks.drop d).sum)⁻¹ * ((2 : ZMod (3 ^ (s - d))) ^ (ks.drop d).sum * forwardSyrZMod (s - d) (ks.drop d) 0) := by rw [hmul, hmul0]
    _ = forwardSyrZMod (s - d) (ks.drop d) 0 := by rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]

/-- **Multi-Scale Triadic Character Collapse (`P1-1` Adapted, `v₃(η) = d ↦ s - d`):**
any frequency `η = 3 ^ d * η₀` on `ZMod (3 ^ s)` reduces identically to a primitive frequency
character at scale `3 ^ (s - d)` over the suffix tuple `ks.drop d`. -/
theorem eZMod3_mul_three_pow_forwardSyr_eq_drop {s d : ℕ} (hd : d ≤ s) (η₀ : ℕ)
    (ks : List ℕ) (hlen : ks.length = s) :
    eZMod3 s (((3 ^ d * η₀ : ℕ) : ZMod (3 ^ s)) * forwardSyrZMod s ks 0) =
      eZMod3 (s - d) ((η₀ : ZMod (3 ^ (s - d))) * forwardSyrZMod (s - d) (ks.drop d) 0) := by
  let z : ZMod (3 ^ s) := (η₀ : ZMod (3 ^ s)) * forwardSyrZMod s ks 0
  let f := ZMod.castHom (pow_dvd_pow 3 (Nat.sub_le s d)) (ZMod (3 ^ (s - d)))
  have h3pow : ∀ y : ZMod (3 ^ s), eZMod3 s ((3 : ZMod (3 ^ s)) ^ d * y) = eZMod3 (s - d) (f y) := by
    intro y
    have hds : d + (s - d) = s := by omega
    have hy_eq : (y.val : ZMod (3 ^ s)) = y := ZMod.natCast_zmod_val y
    have hyM_val : (f y).val = y.val % 3 ^ (s - d) := by
      have hc : f y = ((y.val : ℕ) : ZMod (3 ^ (s - d))) := by
        conv_lhs => rw [← hy_eq]
        exact map_natCast f y.val
      rw [hc, ZMod.val_natCast]
    have hdiv : y.val = 3 ^ (s - d) * (y.val / 3 ^ (s - d)) + (f y).val := by
      rw [hyM_val]; exact (Nat.div_add_mod y.val (3 ^ (s - d))).symm
    have hmod_eq : ((3 : ZMod (3 ^ s)) ^ d * y) = ((3 ^ d * (f y).val : ℕ) : ZMod (3 ^ s)) := by
      conv_lhs => rw [← hy_eq, hdiv]
      push_cast
      have hpow_mul : (3 : ZMod (3 ^ s)) ^ d * (3 : ZMod (3 ^ s)) ^ (s - d) = 0 := by
        rw [← pow_add, hds]; exact_mod_cast (ZMod.natCast_self (3 ^ s))
      calc (3 : ZMod (3 ^ s)) ^ d * ((3 : ZMod (3 ^ s)) ^ (s - d) * ((y.val / 3 ^ (s - d) : ℕ) : ZMod (3 ^ s)) + ((f y).val : ZMod (3 ^ s)))
          = ((3 : ZMod (3 ^ s)) ^ d * (3 : ZMod (3 ^ s)) ^ (s - d)) * ((y.val / 3 ^ (s - d) : ℕ) : ZMod (3 ^ s)) +
              (3 : ZMod (3 ^ s)) ^ d * ((f y).val : ZMod (3 ^ s)) := by ring
        _ = (3 : ZMod (3 ^ s)) ^ d * ((f y).val : ZMod (3 ^ s)) := by rw [hpow_mul, zero_mul, zero_add]
    rw [hmod_eq, eZMod3_natCast]
    conv_rhs => rw [← ZMod.natCast_zmod_val (f y), eZMod3_natCast]
    congr 1
    have h3d_ne : ((3 ^ d : ℕ) : ℂ) ≠ 0 := three_pow_complex_ne_zero d
    have h3sd_ne : ((3 ^ (s - d) : ℕ) : ℂ) ≠ 0 := three_pow_complex_ne_zero (s - d)
    have h3s_eq : ((3 ^ s : ℕ) : ℂ) = ((3 ^ d : ℕ) : ℂ) * ((3 ^ (s - d) : ℕ) : ℂ) := by
      rw [← Nat.cast_mul, ← pow_add, hds]
    rw [h3s_eq]; push_cast; field_simp [h3d_ne, h3sd_ne]
  have hlhs_eq : (((3 ^ d * η₀ : ℕ) : ZMod (3 ^ s)) * forwardSyrZMod s ks 0) =
      (3 : ZMod (3 ^ s)) ^ d * z := by
    dsimp [z]; push_cast; ring
  have hf_eq : f z = (η₀ : ZMod (3 ^ (s - d))) * forwardSyrZMod (s - d) (ks.drop d) 0 := by
    dsimp [z]; rw [map_mul, map_natCast, forwardSyrZMod_cast_eq_drop hd ks hlen]
  rw [hlhs_eq, h3pow z, hf_eq]

private lemma syr_pair_bounds {s : ℕ} (r : Fin (s / 2)) : 2 * r.1 < s ∧ 2 * r.1 + 1 < s := by
  have := Nat.mul_div_le s 2; omega

private lemma fin_pair_cases {s : ℕ} (P : Fin s → Prop)
    (he : ∀ r : Fin (s / 2), P ⟨2 * r.1, (syr_pair_bounds r).1⟩)
    (ho : ∀ r : Fin (s / 2), P ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩)
    (ht : ∀ i : Fin s, s / 2 ≤ i.1 / 2 → P i) : ∀ i : Fin s, P i := by
  intro i
  by_cases hr : i.1 / 2 < s / 2
  · have hm : 2 * (i.1 / 2) + i.1 % 2 = i.1 := Nat.div_add_mod i.1 2
    rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
    · have hid : i = ⟨2 * (⟨i.1 / 2, hr⟩ : Fin (s / 2)).1, (syr_pair_bounds ⟨i.1 / 2, hr⟩).1⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hid]; exact he ⟨i.1 / 2, hr⟩
    · have hid : i = ⟨2 * (⟨i.1 / 2, hr⟩ : Fin (s / 2)).1 + 1, (syr_pair_bounds ⟨i.1 / 2, hr⟩).2⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hid]; exact ho ⟨i.1 / 2, hr⟩
  · exact ht i (by omega)

/-- Bounded fixed-sum composition slice `{ks : Fin s → ℕ | 1 ≤ ks i ≤ B, ∑ ks = S}`. -/
def syrCompSlice (s S B : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s => Finset.Icc 1 B).filter (fun ks => (∑ i : Fin s, ks i) = S)

private def swapIdx (s : ℕ) (c : Fin (s / 2) → Bool) (i : Fin s) : Fin s :=
  if hr : i.1 / 2 < s / 2 then
    if c ⟨i.1 / 2, hr⟩ then ⟨if i.1 % 2 = 0 then 2 * (i.1 / 2) + 1 else 2 * (i.1 / 2),
      by have := Nat.mul_div_le s 2; split_ifs <;> omega⟩
    else i
  else i

private lemma swapIdx_even {s : ℕ} (c : Fin (s / 2) → Bool) (r : Fin (s / 2)) :
    swapIdx s c ⟨2 * r.1, (syr_pair_bounds r).1⟩ =
      if c r then ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩ else ⟨2 * r.1, (syr_pair_bounds r).1⟩ := by
  unfold swapIdx
  simp only [show (2 * r.1) / 2 = r.1 by omega, r.2, ↓reduceDIte,
    show (2 * r.1) % 2 = 0 by omega, ↓reduceIte, Fin.eta]

private lemma swapIdx_odd {s : ℕ} (c : Fin (s / 2) → Bool) (r : Fin (s / 2)) :
    swapIdx s c ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩ =
      if c r then ⟨2 * r.1, (syr_pair_bounds r).1⟩ else ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩ := by
  unfold swapIdx
  simp only [show (2 * r.1 + 1) / 2 = r.1 by omega, r.2, ↓reduceDIte,
    show (2 * r.1 + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Fin.eta]

private lemma swapIdx_tail {s : ℕ} (c : Fin (s / 2) → Bool) {i : Fin s} (ht : s / 2 ≤ i.1 / 2) :
    swapIdx s c i = i := by
  unfold swapIdx; simp [show ¬ i.1 / 2 < s / 2 by omega]

/-- Applies independent pair-swap vector `c : Fin (s / 2) → Bool` to `ks : Fin s → ℕ`. -/
def applySyrPairSwaps (s : ℕ) (c : Fin (s / 2) → Bool) (ks : Fin s → ℕ) : Fin s → ℕ :=
  fun i => ks (swapIdx s c i)

/-- Canonical sorted representative putting `min(k_{2r}, k_{2r+1})` first in each pair. -/
def canonSyrComp (s : ℕ) (ks : Fin s → ℕ) : Fin s → ℕ :=
  fun i =>
    let r := i.1 / 2
    if _ : r < s / 2 then
      let a := ks ⟨2 * r, by omega⟩
      let b := ks ⟨2 * r + 1, by omega⟩
      if i.1 % 2 = 0 then min a b else max a b
    else ks i

/-- Active swappable pairs where `k_{2r} ≠ k_{2r+1}`. -/
def activeSyrPairs (s : ℕ) (ks : Fin s → ℕ) : Finset (Fin (s / 2)) :=
  Finset.univ.filter (fun r => ks ⟨2 * r.1, by omega⟩ ≠ ks ⟨2 * r.1 + 1, by omega⟩)

def canonSyrSlice (s S B : ℕ) : Finset (Fin s → ℕ) :=
  (syrCompSlice s S B).filter (fun ks₀ => canonSyrComp s ks₀ = ks₀)

def fiberSyrFinset (s S B : ℕ) (ks₀ : Fin s → ℕ) : Finset (Fin s → ℕ) :=
  (syrCompSlice s S B).filter (fun ks => canonSyrComp s ks = ks₀)

private def boolChoicesSupported {s : ℕ} (T : Finset (Fin (s / 2))) : Finset (Fin (s / 2) → Bool) :=
  Finset.univ.filter (fun c => ∀ r : Fin (s / 2), r ∉ T → c r = false)

private lemma canonSyrComp_even {s : ℕ} (ks : Fin s → ℕ) (r : Fin (s / 2)) :
    canonSyrComp s ks ⟨2 * r.1, (syr_pair_bounds r).1⟩ =
      min (ks ⟨2 * r.1, (syr_pair_bounds r).1⟩) (ks ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩) := by
  unfold canonSyrComp; simp [show (2 * r.1) / 2 = r.1 by omega, r.2, show (2 * r.1) % 2 = 0 by omega]

private lemma canonSyrComp_odd {s : ℕ} (ks : Fin s → ℕ) (r : Fin (s / 2)) :
    canonSyrComp s ks ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩ =
      max (ks ⟨2 * r.1, (syr_pair_bounds r).1⟩) (ks ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩) := by
  unfold canonSyrComp; simp [show (2 * r.1 + 1) / 2 = r.1 by omega, r.2, show (2 * r.1 + 1) % 2 = 1 by omega]

private lemma applySyrPairSwaps_injOn (s : ℕ) (ks₀ : Fin s → ℕ) :
    Set.InjOn (applySyrPairSwaps s · ks₀) (boolChoicesSupported (activeSyrPairs s ks₀)) := by
  intro c₁ hc₁ c₂ hc₂ heq; funext r
  by_cases hr : r ∈ activeSyrPairs s ks₀
  · have hne : ks₀ ⟨2 * r.1, (syr_pair_bounds r).1⟩ ≠ ks₀ ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩ :=
      (Finset.mem_filter.mp hr).2
    have h0 := congrFun heq ⟨2 * r.1, (syr_pair_bounds r).1⟩
    simp only [applySyrPairSwaps, swapIdx_even] at h0
    cases hc1v : c₁ r <;> cases hc2v : c₂ r <;> simp [hc1v, hc2v] at h0
    · rfl
    · exact absurd h0 hne
    · exact absurd h0.symm hne
    · rfl
  · exact ((Finset.mem_filter.mp hc₁).2 r hr).trans ((Finset.mem_filter.mp hc₂).2 r hr).symm

private lemma swapIdx_involutive (s : ℕ) (c : Fin (s / 2) → Bool) : Function.Involutive (swapIdx s c) :=
  fin_pair_cases (fun i => swapIdx s c (swapIdx s c i) = i)
    (fun r => by rw [swapIdx_even]; cases h : c r <;> simp [swapIdx_even, swapIdx_odd, h])
    (fun r => by rw [swapIdx_odd]; cases h : c r <;> simp [swapIdx_even, swapIdx_odd, h])
    (fun i ht => by rw [swapIdx_tail c ht, swapIdx_tail c ht])

private lemma applySyrPairSwaps_involutive (s : ℕ) (c : Fin (s / 2) → Bool) (ks : Fin s → ℕ) :
    applySyrPairSwaps s c (applySyrPairSwaps s c ks) = ks :=
  funext fun i => congrArg ks (swapIdx_involutive s c i)

private lemma applySyrPairSwaps_mem_slice {s S B : ℕ} (c : Fin (s / 2) → Bool) {ks : Fin s → ℕ}
    (hks : ks ∈ syrCompSlice s S B) : applySyrPairSwaps s c ks ∈ syrCompSlice s S B := by
  simp only [syrCompSlice, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hks ⊢
  exact ⟨fun i => hks.1 (swapIdx s c i), (Equiv.sum_comp (swapIdx_involutive s c).toPerm ks).trans hks.2⟩

private lemma canonSyrComp_eq_applySyrPairSwaps (s : ℕ) (ks : Fin s → ℕ) :
    canonSyrComp s ks =
      applySyrPairSwaps s (fun r => decide (ks ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩ <
        ks ⟨2 * r.1, (syr_pair_bounds r).1⟩)) ks :=
  funext (fin_pair_cases _
    (fun r => by
      rw [canonSyrComp_even]; dsimp [applySyrPairSwaps]; rw [swapIdx_even]
      simp only [decide_eq_true_eq, min_def]; split_ifs <;> omega)
    (fun r => by
      rw [canonSyrComp_odd]; dsimp [applySyrPairSwaps]; rw [swapIdx_odd]
      simp only [decide_eq_true_eq, max_def]; split_ifs <;> omega)
    (fun i ht => by unfold canonSyrComp applySyrPairSwaps; simp [show ¬ i.1 / 2 < s / 2 by omega, swapIdx_tail _ ht]))

private lemma canonSyrComp_idem (s : ℕ) (ks : Fin s → ℕ) :
    canonSyrComp s (canonSyrComp s ks) = canonSyrComp s ks :=
  funext (fin_pair_cases _
    (fun r => by simp [canonSyrComp_even, canonSyrComp_odd, min_def, max_def]; split_ifs <;> omega)
    (fun r => by simp [canonSyrComp_even, canonSyrComp_odd, min_def, max_def]; split_ifs <;> omega)
    (fun i ht => by unfold canonSyrComp; simp [show ¬ i.1 / 2 < s / 2 by omega]))

private lemma syrCompSlice_canon_closed {s S B : ℕ} {ks : Fin s → ℕ} (hks : ks ∈ syrCompSlice s S B) :
    canonSyrComp s ks ∈ syrCompSlice s S B := by
  rw [canonSyrComp_eq_applySyrPairSwaps]; exact applySyrPairSwaps_mem_slice _ hks

/-- Empirical probability distribution of `forwardSyrZMod s (List.ofFn ks) 0` on `syrCompSlice s S B`. -/
noncomputable def syrSliceProb (s S B : ℕ) (z : ZMod (3 ^ s)) : ℝ :=
  ((syrCompSlice s S B).filter (fun ks => forwardSyrZMod s (List.ofFn ks) 0 = z)).card /
    ((syrCompSlice s S B).card : ℝ)

/-- Non-Fourier `2`-pair halving-swap shift in `ZMod (3 ^ s)`. -/
noncomputable def syrPairShiftZMod (s : ℕ) (ks₀ : Fin s → ℕ) (r : Fin (s / 2)) : ZMod (3 ^ s) :=
  let sufS := (List.ofFn (fun j : Fin (s - 2 - 2 * r.1) => ks₀ ⟨2 * r.1 + 2 + j.1, by omega⟩)).sum
  (3 : ZMod (3 ^ s)) ^ (s - 2 - 2 * r.1) * ((2 : ZMod (3 ^ s)) ^ sufS)⁻¹ *
    (((2 : ZMod (3 ^ s)) ^ ks₀ ⟨2 * r.1, by omega⟩)⁻¹ - ((2 : ZMod (3 ^ s)) ^ ks₀ ⟨2 * r.1 + 1, by omega⟩)⁻¹)

/-- Non-Parseval `3`-adic swap-cosine envelope on `syrCompSlice s S B`. -/
noncomputable def syrSwapCosAvg (s S B : ℕ) (η : ZMod (3 ^ s)) : ℝ :=
  ∑ ks₀ ∈ canonSyrSlice s S B,
    (((fiberSyrFinset s S B ks₀).card : ℝ) / ((syrCompSlice s S B).card : ℝ)) *
      ∏ r ∈ activeSyrPairs s ks₀, ‖(1 + eZMod3 s (η * syrPairShiftZMod s ks₀ r)) / 2‖

private lemma boolChoicesSupported_insert {s : ℕ} (r₀ : Fin (s / 2))
    (T : Finset (Fin (s / 2))) (hr₀ : r₀ ∉ T) :
    let upd : (Fin (s / 2) → Bool) → (Fin (s / 2) → Bool) := fun c => Function.update c r₀ true
    boolChoicesSupported (insert r₀ T) = boolChoicesSupported T ∪ (boolChoicesSupported T).image upd ∧
      Disjoint (boolChoicesSupported T) ((boolChoicesSupported T).image upd) ∧
      Set.InjOn upd (boolChoicesSupported T) := by
  intro upd; refine ⟨?_, ?_, ?_⟩
  · ext c; simp only [Finset.mem_union, Finset.mem_image, boolChoicesSupported, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    constructor
    · intro hc
      by_cases hcr0 : c r₀ = false
      · exact Or.inl fun r hr => if hrr0 : r = r₀ then hrr0 ▸ hcr0 else hc r ⟨hrr0, hr⟩
      · refine Or.inr ⟨Function.update c r₀ false, fun r hr => by
          by_cases hrr0 : r = r₀
          · subst hrr0; simp
          · rw [Function.update_of_ne hrr0]; exact hc r ⟨hrr0, hr⟩, ?_⟩
        ext r; dsimp [upd]; by_cases hrr0 : r = r₀
        · subst hrr0; cases htv : c r <;> simp_all
        · simp [Function.update_of_ne hrr0]
    · rintro (hc | ⟨c₀, hc₀, rfl⟩)
      · exact fun r ⟨_, hr⟩ => hc r hr
      · intro r ⟨hrr0, hr⟩; dsimp [upd]; rw [Function.update_of_ne hrr0]; exact hc₀ r hr
  · rw [Finset.disjoint_left]; intro c hc1 hc2; rcases Finset.mem_image.mp hc2 with ⟨c₀, _, rfl⟩
    have h1 : upd c₀ r₀ = false := (Finset.mem_filter.mp hc1).2 r₀ hr₀; simp [upd] at h1
  · intro c₁ hc₁ c₂ hc₂ heq; ext r; by_cases hrr0 : r = r₀
    · subst hrr0; exact ((Finset.mem_filter.mp hc₁).2 r hr₀).trans ((Finset.mem_filter.mp hc₂).2 r hr₀).symm
    · have := congrFun heq r; dsimp [upd] at this; rwa [Function.update_of_ne hrr0, Function.update_of_ne hrr0] at this

private lemma card_and_sum_boolChoicesSupported {s : ℕ} (T : Finset (Fin (s / 2)))
    (f : Fin (s / 2) → Bool → ℂ) :
    (boolChoicesSupported T).card = 2 ^ T.card ∧
      (∑ c ∈ boolChoicesSupported T, ∏ r ∈ T, f r (c r)) =
        ∏ r ∈ T, (f r false + f r true) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have heq : boolChoicesSupported (∅ : Finset (Fin (s / 2))) = {fun _ => false} := by
      ext c; simp [boolChoicesSupported, funext_iff]
    simp [heq]
  | @insert r₀ T hr₀ ih =>
    rcases boolChoicesSupported_insert r₀ T hr₀ with ⟨hpart, hdisj, hinj⟩
    have hs1 : ∑ c ∈ boolChoicesSupported T, ∏ r ∈ insert r₀ T, f r (c r) =
        f r₀ false * ∑ c ∈ boolChoicesSupported T, ∏ r ∈ T, f r (c r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.prod_insert hr₀, (Finset.mem_filter.mp hc).2 r₀ hr₀]
    have hs2 : ∑ c ∈ (boolChoicesSupported T).image (fun c => Function.update c r₀ true),
          ∏ r ∈ insert r₀ T, f r (c r) =
        f r₀ true * ∑ c ∈ boolChoicesSupported T, ∏ r ∈ T, f r (c r) := by
      rw [Finset.sum_image (fun c₁ hc₁ c₂ hc₂ h => hinj hc₁ hc₂ h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.prod_insert hr₀, Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (by rintro rfl; exact hr₀ hr)]
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, ih.1,
      Finset.card_insert_of_notMem hr₀, pow_succ', two_mul, Finset.sum_union hdisj, hs1, hs2,
      ih.2, Finset.prod_insert hr₀]
    exact ⟨rfl, by ring⟩

private lemma applySyrPairSwaps_even {s : ℕ} (c : Fin (s / 2) → Bool) (ks : Fin s → ℕ) (r : Fin (s / 2)) :
    applySyrPairSwaps s c ks ⟨2 * r.1, (syr_pair_bounds r).1⟩ =
      if c r then ks ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩ else ks ⟨2 * r.1, (syr_pair_bounds r).1⟩ := by
  dsimp [applySyrPairSwaps]; rw [swapIdx_even]; cases c r <;> rfl

private lemma applySyrPairSwaps_odd {s : ℕ} (c : Fin (s / 2) → Bool) (ks : Fin s → ℕ) (r : Fin (s / 2)) :
    applySyrPairSwaps s c ks ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩ =
      if c r then ks ⟨2 * r.1, (syr_pair_bounds r).1⟩ else ks ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩ := by
  dsimp [applySyrPairSwaps]; rw [swapIdx_odd]; cases c r <;> rfl

private lemma fiberSyrFinset_eq_image_and_card {s S B : ℕ} {ks₀ : Fin s → ℕ} (hks₀ : ks₀ ∈ canonSyrSlice s S B) :
    fiberSyrFinset s S B ks₀ = (boolChoicesSupported (activeSyrPairs s ks₀)).image (applySyrPairSwaps s · ks₀) ∧
      (fiberSyrFinset s S B ks₀).card = 2 ^ (activeSyrPairs s ks₀).card := by
  have hmem_img : fiberSyrFinset s S B ks₀ =
      (boolChoicesSupported (activeSyrPairs s ks₀)).image (applySyrPairSwaps s · ks₀) := by
    ext ks; simp only [fiberSyrFinset, Finset.mem_filter, Finset.mem_image]
    rcases Finset.mem_filter.mp hks₀ with ⟨hks₀_mem, hks₀_can⟩
    constructor
    · rintro ⟨_, hcanon⟩
      let c : Fin (s / 2) → Bool := fun r =>
        decide (ks ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩ < ks ⟨2 * r.1, (syr_pair_bounds r).1⟩)
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr => ?_⟩, ?_⟩
      · have h0 := congrFun hcanon ⟨2 * r.1, (syr_pair_bounds r).1⟩
        have h1 := congrFun hcanon ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩
        rw [canonSyrComp_even] at h0; rw [canonSyrComp_odd] at h1
        have heq_r : ks₀ ⟨2 * r.1, (syr_pair_bounds r).1⟩ = ks₀ ⟨2 * r.1 + 1, (syr_pair_bounds r).2⟩ := by
          by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        dsimp [c]; rw [decide_eq_false_iff_not]; omega
      · rw [← hcanon, canonSyrComp_eq_applySyrPairSwaps]; exact applySyrPairSwaps_involutive s c ks
    · rintro ⟨c, _, rfl⟩
      refine ⟨applySyrPairSwaps_mem_slice c hks₀_mem, funext (fin_pair_cases _ (fun r => ?_) (fun r => ?_) (fun i ht => ?_))⟩
      · have h := congrFun hks₀_can ⟨2 * r.1, (syr_pair_bounds r).1⟩; rw [canonSyrComp_even] at h
        rw [canonSyrComp_even, applySyrPairSwaps_even, applySyrPairSwaps_odd]; cases c r <;> simp [min_def] <;> omega
      · have h := congrFun hks₀_can ⟨2 * r.1, (syr_pair_bounds r).1⟩; rw [canonSyrComp_even] at h
        rw [canonSyrComp_odd, applySyrPairSwaps_even, applySyrPairSwaps_odd]; cases c r <;> simp [max_def] <;> omega
      · unfold canonSyrComp applySyrPairSwaps; simp [show ¬ i.1 / 2 < s / 2 by omega, swapIdx_tail _ ht]
  refine ⟨hmem_img, ?_⟩
  rw [hmem_img, Finset.card_image_of_injOn (applySyrPairSwaps_injOn s ks₀),
    (card_and_sum_boolChoicesSupported (activeSyrPairs s ks₀) fun _ _ => 1).1]

private def applySyrPairSwapsOn (s : ℕ) (T : Finset (Fin (s / 2))) (c : Fin (s / 2) → Bool) (ks₀ : Fin s → ℕ) :
    Fin s → ℕ := applySyrPairSwaps s (fun r => if r ∈ T then c r else false) ks₀

private lemma swapIdx_tail_bound {s : ℕ} (c : Fin (s / 2) → Bool) (r : Fin (s / 2)) (i : Fin s)
    (hi : 2 * r.1 + 2 ≤ i.1) : 2 * r.1 + 2 ≤ (swapIdx s c i).1 := by
  unfold swapIdx
  by_cases hr : i.1 / 2 < s / 2
  · simp only [hr, ↓reduceDIte]
    by_cases hc : c ⟨i.1 / 2, hr⟩ = true
    · simp only [hc, ↓reduceIte, Fin.val_mk]; split_ifs <;> omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hi
  · simp only [hr, ↓reduceDIte]; exact hi

private def sufFin {s : ℕ} (r : Fin (s / 2)) (j : Fin (s - 2 - 2 * r.1)) : Fin s :=
  ⟨2 * r.1 + 2 + j.1, by have := j.2; omega⟩

private lemma syr_sufS_swap_inv {s : ℕ} (c : Fin (s / 2) → Bool) (ks : Fin s → ℕ) (r : Fin (s / 2)) :
    (List.ofFn (fun j : Fin (s - 2 - 2 * r.1) => applySyrPairSwaps s c ks ⟨2 * r.1 + 2 + j.1, by omega⟩)).sum =
      (List.ofFn (fun j : Fin (s - 2 - 2 * r.1) => ks ⟨2 * r.1 + 2 + j.1, by omega⟩)).sum := by
  rw [List.sum_ofFn, List.sum_ofFn]
  have hge : ∀ j : Fin (s - 2 - 2 * r.1), 2 * r.1 + 2 ≤ (swapIdx s c (sufFin r j)).1 :=
    fun j => swapIdx_tail_bound c r (sufFin r j) (by simp [sufFin])
  let g : Fin (s - 2 - 2 * r.1) → Fin (s - 2 - 2 * r.1) := fun j =>
    ⟨(swapIdx s c (sufFin r j)).1 - (2 * r.1 + 2), by
      have hj := j.2; have hlt := (swapIdx s c (sufFin r j)).2; omega⟩
  have hidx : ∀ j : Fin (s - 2 - 2 * r.1), sufFin r (g j) = swapIdx s c (sufFin r j) := fun j => by
    apply Fin.ext; have hgj := hge j
    have hv : (sufFin r (g j)).1 = 2 * r.1 + 2 + ((swapIdx s c (sufFin r j)).1 - (2 * r.1 + 2)) := rfl
    omega
  have hg_inv : Function.Involutive g := fun j => Fin.ext (by
    have hj_lhs : (sufFin r (g (g j))).1 = 2 * r.1 + 2 + (g (g j)).1 := rfl
    have hj_rhs : (sufFin r j).1 = 2 * r.1 + 2 + j.1 := rfl
    have hst : sufFin r (g (g j)) = sufFin r j := by rw [hidx (g j), hidx j, swapIdx_involutive s c]
    have hval := congrArg Fin.val hst; omega)
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (Equiv.sum_comp hg_inv.toPerm (fun j : Fin (s - 2 - 2 * r.1) => ks (sufFin r j)))
  exact congrArg ks (hidx j).symm

private lemma applySyrPairSwapsOn_forwardSyrZMod {s : ℕ} (T : Finset (Fin (s / 2)))
    (c : Fin (s / 2) → Bool) (ks₀ : Fin s → ℕ) :
    forwardSyrZMod s (List.ofFn (applySyrPairSwapsOn s T c ks₀)) 0 =
      forwardSyrZMod s (List.ofFn ks₀) 0 + ∑ r ∈ T, (if c r then syrPairShiftZMod s ks₀ r else 0) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h0 : applySyrPairSwapsOn s ∅ c ks₀ = ks₀ :=
      funext (fin_pair_cases _ (fun r => by simp [applySyrPairSwapsOn, applySyrPairSwaps_even])
        (fun r => by simp [applySyrPairSwapsOn, applySyrPairSwaps_odd])
        (fun i ht => by simp [applySyrPairSwapsOn, applySyrPairSwaps, swapIdx_tail _ ht]))
    simp [h0]
  | @insert r₀ T hr₀ ih =>
    by_cases hc : c r₀ = true
    · have hsw : applySyrPairSwapsOn s (insert r₀ T) c ks₀ =
          swapHalvingPair r₀.1 (applySyrPairSwapsOn s T c ks₀) :=
        funext (fin_pair_cases _
          (fun r => by
            dsimp [applySyrPairSwapsOn]; rw [applySyrPairSwaps_even]
            by_cases hrr : r = r₀
            · subst hrr; simp [hr₀, hc, swapHalvingPair, (syr_pair_bounds r).2, applySyrPairSwaps_odd]
            · have hne : r.1 ≠ r₀.1 := Fin.val_injective.ne hrr
              simp [swapHalvingPair, (syr_pair_bounds r₀).2, show 2 * r.1 ≠ 2 * r₀.1 by omega,
                show 2 * r.1 ≠ 2 * r₀.1 + 1 by omega]
              rw [applySyrPairSwaps_even]; simp [hrr])
          (fun r => by
            dsimp [applySyrPairSwapsOn]; rw [applySyrPairSwaps_odd]
            by_cases hrr : r = r₀
            · subst hrr; simp [hr₀, hc, swapHalvingPair, (syr_pair_bounds r).2, applySyrPairSwaps_even]
            · have hne : r.1 ≠ r₀.1 := Fin.val_injective.ne hrr
              simp [swapHalvingPair, (syr_pair_bounds r₀).2, show 2 * r.1 + 1 ≠ 2 * r₀.1 by omega, hne]
              rw [applySyrPairSwaps_odd]; simp [hrr])
          (fun i ht => by
            simp only [swapHalvingPair, (syr_pair_bounds r₀).2, ↓reduceDIte,
              show i.1 ≠ 2 * r₀.1 by omega, show i.1 ≠ 2 * r₀.1 + 1 by omega, ↓reduceIte]
            dsimp [applySyrPairSwapsOn, applySyrPairSwaps]; rw [swapIdx_tail _ ht, swapIdx_tail _ ht]))
      have hdual := (biradix_halving_swap_shift_duality r₀.1 (syr_pair_bounds r₀).2
        (applySyrPairSwapsOn s T c ks₀)).2.1
      have hsh_eq : syrPairShiftZMod s (applySyrPairSwapsOn s T c ks₀) r₀ = syrPairShiftZMod s ks₀ r₀ := by
        unfold syrPairShiftZMod applySyrPairSwapsOn
        rw [syr_sufS_swap_inv, applySyrPairSwaps_even, applySyrPairSwaps_odd]; simp [hr₀]
      rw [hsw, eq_add_of_sub_eq' hdual, ih, Finset.sum_insert hr₀, hc]
      simp only [↓reduceIte]; change _ + syrPairShiftZMod s (applySyrPairSwapsOn s T c ks₀) r₀ = _
      rw [hsh_eq]; ring
    · have hsame : applySyrPairSwapsOn s (insert r₀ T) c ks₀ = applySyrPairSwapsOn s T c ks₀ :=
        congrArg (fun fn => applySyrPairSwaps s fn ks₀) (funext fun r => by by_cases h : r = r₀ <;> simp [h, hc])
      rw [hsame, ih, Finset.sum_insert hr₀]; simp [hc]

private lemma eZMod3_sum {s : ℕ} {α : Type*} (T : Finset α) (g : α → ZMod (3 ^ s)) :
    eZMod3 s (∑ a ∈ T, g a) = ∏ a ∈ T, eZMod3 s (g a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [eZMod3_zero]
  | @insert a T ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eZMod3_add, ih]

private lemma fiberSyrFinset_eZMod3_sum (s S B : ℕ) (η : ZMod (3 ^ s)) {ks₀ : Fin s → ℕ}
    (hks₀ : ks₀ ∈ canonSyrSlice s S B) :
    ∑ ks ∈ fiberSyrFinset s S B ks₀, eZMod3 s (η * forwardSyrZMod s (List.ofFn ks) 0) =
      ((fiberSyrFinset s S B ks₀).card : ℂ) * eZMod3 s (η * forwardSyrZMod s (List.ofFn ks₀) 0) *
        ∏ r ∈ activeSyrPairs s ks₀, ((1 + eZMod3 s (η * syrPairShiftZMod s ks₀ r)) / 2) := by
  classical
  have hfib := fiberSyrFinset_eq_image_and_card hks₀
  have h2pow : ((fiberSyrFinset s S B ks₀).card : ℂ) = (2 : ℂ) ^ (activeSyrPairs s ks₀).card := by exact_mod_cast hfib.2
  rw [h2pow, hfib.1, Finset.sum_image (fun c₁ hc₁ c₂ hc₂ h => applySyrPairSwaps_injOn s ks₀ hc₁ hc₂ h)]
  have hsum_c : ∑ c ∈ boolChoicesSupported (activeSyrPairs s ks₀),
      eZMod3 s (η * forwardSyrZMod s (List.ofFn (applySyrPairSwaps s c ks₀)) 0) =
      eZMod3 s (η * forwardSyrZMod s (List.ofFn ks₀) 0) * ∑ c ∈ boolChoicesSupported (activeSyrPairs s ks₀),
        ∏ r ∈ activeSyrPairs s ks₀, (fun r b => if b then eZMod3 s (η * syrPairShiftZMod s ks₀ r) else 1) r (c r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc => ?_
    have hc_eq : c = (fun r => if r ∈ activeSyrPairs s ks₀ then c r else false) := funext fun r => by
      by_cases h : r ∈ activeSyrPairs s ks₀
      · simp [h]
      · simp [h, (Finset.mem_filter.mp hc).2 r h]
    have hsw_on : applySyrPairSwaps s c ks₀ = applySyrPairSwapsOn s (activeSyrPairs s ks₀) c ks₀ :=
      congrArg (fun fn => applySyrPairSwaps s fn ks₀) hc_eq
    rw [hsw_on, applySyrPairSwapsOn_forwardSyrZMod, mul_add, eZMod3_add, Finset.mul_sum, eZMod3_sum]
    congr 1; exact Finset.prod_congr rfl fun r _ => by cases c r <;> simp [eZMod3_zero]
  have hsum_prod := (card_and_sum_boolChoicesSupported (activeSyrPairs s ks₀)
    (fun r b => if b then eZMod3 s (η * syrPairShiftZMod s ks₀ r) else 1)).2
  have hprod_mul : (∏ r ∈ activeSyrPairs s ks₀, (1 + eZMod3 s (η * syrPairShiftZMod s ks₀ r))) =
      (2 : ℂ) ^ (activeSyrPairs s ks₀).card * ∏ r ∈ activeSyrPairs s ks₀, ((1 + eZMod3 s (η * syrPairShiftZMod s ks₀ r)) / 2) := by
    rw [← Finset.prod_const (2 : ℂ), ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun r _ => by ring
  have hprod_simp : (∏ r ∈ activeSyrPairs s ks₀, ((if (false : Bool) then eZMod3 s (η * syrPairShiftZMod s ks₀ r) else 1) +
       (if (true : Bool) then eZMod3 s (η * syrPairShiftZMod s ks₀ r) else 1))) =
      ∏ r ∈ activeSyrPairs s ks₀, (1 + eZMod3 s (η * syrPairShiftZMod s ks₀ r)) := Finset.prod_congr rfl fun r _ => by simp
  rw [hsum_c, hsum_prod, hprod_simp, hprod_mul]; ring

private lemma dftZMod3_syrSliceProb_eq (s S B : ℕ) (η : ZMod (3 ^ s)) :
    dftZMod3 s (syrSliceProb s S B) η =
      (1 / ((syrCompSlice s S B).card : ℂ)) * ∑ ks ∈ syrCompSlice s S B, eZMod3 s (η * forwardSyrZMod s (List.ofFn ks) 0) := by
  classical
  unfold dftZMod3 syrSliceProb
  have hfib : ∑ ks ∈ syrCompSlice s S B, eZMod3 s (η * forwardSyrZMod s (List.ofFn ks) 0) =
      ∑ z : ZMod (3 ^ s), (((syrCompSlice s S B).filter (fun ks => forwardSyrZMod s (List.ofFn ks) 0 = z)).card : ℂ) * eZMod3 s (η * z) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ks => forwardSyrZMod s (List.ofFn ks) 0) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hcon : ∑ ks ∈ (syrCompSlice s S B).filter (fun ks => forwardSyrZMod s (List.ofFn ks) 0 = z), eZMod3 s (η * forwardSyrZMod s (List.ofFn ks) 0) =
        ∑ _ks ∈ (syrCompSlice s S B).filter (fun ks => forwardSyrZMod s (List.ofFn ks) 0 = z), eZMod3 s (η * z) :=
      Finset.sum_congr rfl fun ks hks => by rw [(Finset.mem_filter.mp hks).2]
    rw [hcon, Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by push_cast; ring

/-- **Dual `3`-Adic Swap-Hypercube DFT Envelope (`Track 30B`):**
`‖dftZMod3 s (syrSliceProb s S B) η‖ ≤ syrSwapCosAvg s S B η` for every frequency `η`. -/
theorem norm_dftZMod3_syrSlice_le_syrSwapCosAvg (s S B : ℕ) (_hpos : 0 < (syrCompSlice s S B).card) (η : ZMod (3 ^ s)) :
    ‖dftZMod3 s (syrSliceProb s S B) η‖ ≤ syrSwapCosAvg s S B η := by
  classical
  let T := fun ks₀ => ∏ r ∈ activeSyrPairs s ks₀, ((1 + eZMod3 s (η * syrPairShiftZMod s ks₀ r)) / 2)
  have hpart : syrCompSlice s S B = (canonSyrSlice s S B).biUnion (fiberSyrFinset s S B) := by
    ext ks; simp only [canonSyrSlice, fiberSyrFinset, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun h => ⟨canonSyrComp s ks, ⟨syrCompSlice_canon_closed h, canonSyrComp_idem s ks⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  have hdisj : Set.PairwiseDisjoint (canonSyrSlice s S B : Set (Fin s → ℕ)) (fiberSyrFinset s S B) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hk1 hk2 => hne (((Finset.mem_filter.mp hk1).2).symm.trans (Finset.mem_filter.mp hk2).2)
  have hbi : ∑ ks ∈ syrCompSlice s S B, eZMod3 s (η * forwardSyrZMod s (List.ofFn ks) 0) =
      ∑ ks₀ ∈ canonSyrSlice s S B, ((fiberSyrFinset s S B ks₀).card : ℂ) * eZMod3 s (η * forwardSyrZMod s (List.ofFn ks₀) 0) * T ks₀ := by
    rw [hpart, Finset.sum_biUnion hdisj]; exact Finset.sum_congr rfl fun ks₀ hks₀ => fiberSyrFinset_eZMod3_sum s S B η hks₀
  rw [dftZMod3_syrSliceProb_eq, hbi, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / ((syrCompSlice s S B).card : ℝ)) *
        ‖∑ ks₀ ∈ canonSyrSlice s S B, ((fiberSyrFinset s S B ks₀).card : ℂ) * eZMod3 s (η * forwardSyrZMod s (List.ofFn ks₀) 0) * T ks₀‖
      ≤ (1 / ((syrCompSlice s S B).card : ℝ)) *
          ∑ ks₀ ∈ canonSyrSlice s S B, ‖((fiberSyrFinset s S B ks₀).card : ℂ) * eZMod3 s (η * forwardSyrZMod s (List.ofFn ks₀) 0) * T ks₀‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = syrSwapCosAvg s S B η := by
        unfold syrSwapCosAvg; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ks₀ _ => ?_
        have hT : ‖T ks₀‖ = ∏ r ∈ activeSyrPairs s ks₀, ‖(1 + eZMod3 s (η * syrPairShiftZMod s ks₀ r)) / 2‖ := by dsimp [T]; rw [norm_prod]
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_eZMod3, mul_one, hT]; ring

end CollatzAnalytic.DualSyracuseMultiScaleFlatteningCore

-- APAF Bioinformatics | DualSyracuseMultiScaleFlatteningCore.lean | Approved | 2026-12-11
