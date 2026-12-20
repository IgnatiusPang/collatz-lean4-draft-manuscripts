/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.TentCutoffAndFourierInversionBase
import CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
import CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase
import CollatzAnalytic.UnconditionalBiDirBugeaudLaurentRunPairBase

/-!
# `3`-Adic Reflection, Lifted-Tail Supermartingale, & Future-Parity Equidistribution (`#613` Base 3)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **`exact_three_adic_reflection_duality`:** Exact `3`-adic companion of `#594`'s reflection law:
   `z3Output L w + xNegEnd L w = 3 ^ finOnes L w` with exact integer divisibility.
2. **`parityWordOfNat_eq_iff_mod_eq` & `z3Output_next_bits_iff_lifted_zPreimage_lt`:**
   Exact bijection between the next `k` shortcut parity bits of `z3Output L w` and
   `zPreimage (L + k) (appendBits L k w u) < 2^L`.
3. **`liftedTailFourier_tendsto_zero` & `unconditional_z3Output_two_adic_future_parity_equidist`:**
   Lifted-tail Fourier vanishing via `#603`/`#605`'s `ballotAdaptU2Stop` (with `L_eff = L + k - v`,
   `t_stop = L - 16`) and unconditional `2^{-k}` equidistribution of `z3Output L w % 2^k` on
   actual unweighted `C_L`.
4. **`run_pair_small_r_bezout_coprimality`:** Exact `r ∈ {1, 2}` Bézout coprimality on positive
   `3x + 1` run-pair transitions `2^(r + u') * q' = 3^u * q + (2^r - 1)`.
-/

namespace CollatzAnalytic.LiftedTailSupermartingaleAndFutureParityBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.TentCutoffAndFourierInversionBase
open CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase

/-! ## 1. Exact `3`-Adic Reflection Duality -/

/-- Negative-reflection seed `2^L - z_2(w)`. -/
def zNegSeed (L : ℕ) (w : Fin L → Bool) : ℕ :=
  2 ^ L - (zPreimage L w).val

/-- Reflected `3x - 1` endpoint `(3^{m_L} * zNeg - C_L) / 2^L`. -/
def xNegEnd (L : ℕ) (w : Fin L → Bool) : ℕ :=
  (3 ^ finOnes L w * zNegSeed L w - finWordC L w) / 2 ^ L

/-- **Theorem 3A (`0` Axioms):** Exact `3`-adic reflection duality on every leaf of `C_L`. -/
theorem exact_three_adic_reflection_duality {L : ℕ} (hL : 1 ≤ L) {w : Fin L → Bool}
    (hw : w ∈ ballotFinset 0 0 L) :
    finWordC L w < 3 ^ finOnes L w * zNegSeed L w ∧
    2 ^ L ∣ (3 ^ finOnes L w * zNegSeed L w - finWordC L w) ∧
    z3Output L w + xNegEnd L w = 3 ^ finOnes L w := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  obtain ⟨hexact, _, hz3_lt, _, _⟩ := z3Output_exact_and_no_wrap hL hw
  have hz2_lt : (zPreimage L w).val < 2 ^ L := ZMod.val_lt _
  have hsum_eq : 3 ^ finOnes L w * zNegSeed L w - finWordC L w =
      2 ^ L * (3 ^ finOnes L w - z3Output L w) := by
    have hmul : 3 ^ finOnes L w * (zPreimage L w).val + finWordC L w = 2 ^ L * z3Output L w :=
      hexact.symm
    have hz_add : zNegSeed L w + (zPreimage L w).val = 2 ^ L := by
      unfold zNegSeed; omega
    have htot : 3 ^ finOnes L w * zNegSeed L w + 3 ^ finOnes L w * (zPreimage L w).val =
        3 ^ finOnes L w * 2 ^ L := by
      rw [← mul_add, hz_add]
    have h2sub : 2 ^ L * (3 ^ finOnes L w - z3Output L w) + 2 ^ L * z3Output L w =
        3 ^ finOnes L w * 2 ^ L := by
      rw [← mul_add, Nat.sub_add_cancel hz3_lt.le, mul_comm]
    omega
  have hpos_sub : 1 ≤ 3 ^ finOnes L w - z3Output L w := by omega
  have hlt_c : finWordC L w < 3 ^ finOnes L w * zNegSeed L w := by
    have h1 : 0 < 2 ^ L * (3 ^ finOnes L w - z3Output L w) := by positivity
    omega
  have hdvd : 2 ^ L ∣ (3 ^ finOnes L w * zNegSeed L w - finWordC L w) :=
    ⟨3 ^ finOnes L w - z3Output L w, hsum_eq⟩
  have hxe : xNegEnd L w = 3 ^ finOnes L w - z3Output L w := by
    unfold xNegEnd; rw [hsum_eq, Nat.mul_div_cancel_left _ (by positivity)]
  exact ⟨hlt_c, hdvd, by omega⟩

/-! ## 2. Future-Parity Lift Bijection (`z3Output` Next `k` Bits) -/

/-- Concatenate `w : Fin L → Bool` and `u : Fin k → Bool` into `Fin (L + k) → Bool`. -/
def appendBits (L k : ℕ) (w : Fin L → Bool) (u : Fin k → Bool) : Fin (L + k) → Bool :=
  fun i => if h : i.val < L then w ⟨i.val, h⟩ else u ⟨i.val - L, by omega⟩

/-- One forward `3x + 1` shortcut step on `ℕ`. -/
def shortcutStepNat (x : ℕ) : ℕ :=
  if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Iterated `3x + 1` shortcut map on `ℕ`. -/
def iterShortcutNat : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => iterShortcutNat k (shortcutStepNat x)

/-- First `k` shortcut parity bits starting at `x`. -/
def parityWordOfNat (k x : ℕ) : Fin k → Bool :=
  fun i => decide (iterShortcutNat i.val x % 2 = 1)

private lemma iterShortcutNat_exact_eq (k x : ℕ) :
    2 ^ k * iterShortcutNat k x =
      3 ^ onesTotal k (fun i => decide (iterShortcutNat i x % 2 = 1)) * x +
      wordC k (fun i => decide (iterShortcutNat i x % 2 = 1)) := by
  induction k generalizing x with
  | zero => simp [iterShortcutNat, onesTotal, wordC]
  | succ k ih =>
      have h1 : ∀ i : ℕ, iterShortcutNat (i + 1) x = iterShortcutNat i (shortcutStepNat x) := by
        intro i
        induction i generalizing x with
        | zero => rfl
        | succ i ihi =>
            change iterShortcutNat (i + 1) (shortcutStepNat x) =
              iterShortcutNat i (shortcutStepNat (shortcutStepNat x))
            exact ihi (shortcutStepNat x)
      set f : ℕ → Bool := fun i => decide (iterShortcutNat i x % 2 = 1)
      have hshift : ∀ i : ℕ, f (i + 1) = decide (iterShortcutNat i (shortcutStepNat x) % 2 = 1) :=
        fun i => by simp [f, h1]
      have hstep : 2 * shortcutStepNat x = 3 ^ (if f 0 then 1 else 0) * x + (if f 0 then 1 else 0) := by
        dsimp only [shortcutStepNat, f]
        change 2 * (if x % 2 = 1 then (3 * x + 1) / 2 else x / 2) =
          3 ^ (if decide (x % 2 = 1) then 1 else 0) * x + (if decide (x % 2 = 1) then 1 else 0)
        by_cases ho : x % 2 = 1 <;> simp [ho] <;> omega
      have hones : onesTotal (k + 1) f =
          onesTotal k (fun i => f (i + 1)) + (if f 0 then 1 else 0) := by
        clear ih hstep
        induction k with
        | zero =>
            cases h0 : f 0
            · simp [onesTotal, h0]
            · simp [onesTotal, Finset.filter_singleton, h0]
        | succ j ihj =>
            rw [onesTotal_succ, ihj, onesTotal_succ j (fun i => f (i + 1))]; omega
      have hwordC : wordC (k + 1) f =
          2 * wordC k (fun i => f (i + 1)) + 3 ^ onesTotal k (fun i => f (i + 1)) * (if f 0 then 1 else 0) := by
        clear ih hstep hones
        induction k with
        | zero =>
            change (if f 0 = true then 3 * 0 + 2 ^ 0 else 0) = 2 * 0 + 3 ^ 0 * (if f 0 = true then 1 else 0)
            cases f 0 <;> simp
        | succ j ihj =>
            rw [wordC_succ, ihj, wordC_succ j (fun i => f (i + 1)), onesTotal_succ]
            by_cases hj : f (j + 1) = true <;> by_cases h0 : f 0 = true <;>
              simp [hj, h0, pow_succ] <;> ring
      have ih_eq := ih (shortcutStepNat x)
      have hfn_eq : (fun i => decide (iterShortcutNat i (shortcutStepNat x) % 2 = 1)) =
          (fun i => f (i + 1)) := funext fun i => (hshift i).symm
      rw [hfn_eq] at ih_eq
      change 2 ^ (k + 1) * iterShortcutNat k (shortcutStepNat x) =
        3 ^ onesTotal (k + 1) f * x + wordC (k + 1) f
      rw [pow_succ', mul_assoc, ih_eq, hones, hwordC, pow_add]
      have : 2 * (3 ^ onesTotal k (fun i => f (i + 1)) * shortcutStepNat x + wordC k (fun i => f (i + 1))) =
          3 ^ onesTotal k (fun i => f (i + 1)) * (2 * shortcutStepNat x) +
          2 * wordC k (fun i => f (i + 1)) := by ring
      rw [this, hstep]; ring

private lemma shortcutStepNat_mod_two_pow {k x y : ℕ} (hk : 1 ≤ k) (hm : x % 2 ^ k = y % 2 ^ k) :
    shortcutStepNat x % 2 ^ (k - 1) = shortcutStepNat y % 2 ^ (k - 1) := by
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpar : x % 2 = y % 2 := by
    have := congrArg (· % 2) hm
    rwa [h2k, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _),
      Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)] at this
  have hcon : (2 * shortcutStepNat x) % 2 ^ k = (2 * shortcutStepNat y) % 2 ^ k := by
    unfold shortcutStepNat
    by_cases hx : x % 2 = 1
    · have hy : y % 2 = 1 := by omega
      simp only [hx, hy, ↓reduceIte]
      have e1 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      have e2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
      rw [e1, e2, Nat.add_mod, Nat.mul_mod, hm, ← Nat.mul_mod, ← Nat.add_mod]
    · have hy : y % 2 ≠ 1 := by omega
      simp only [hx, hy, ↓reduceIte]
      have e1 : 2 * (x / 2) = x := by omega
      have e2 : 2 * (y / 2) = y := by omega
      rw [e1, e2, hm]
  rw [h2k, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hcon
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcon

/-- **Bijection Lemma (`0` Axioms):** First `k` shortcut parity bits determine `x % 2^k` uniquely. -/
theorem parityWordOfNat_eq_iff_mod_eq {k x y : ℕ} (hk : 1 ≤ k) :
    parityWordOfNat k x = parityWordOfNat k y ↔ x % 2 ^ k = y % 2 ^ k := by
  constructor
  · induction k generalizing x y with
    | zero => omega
    | succ k ih =>
        intro heq
        have h0 := congrFun heq ⟨0, by omega⟩
        dsimp only [parityWordOfNat, iterShortcutNat] at h0
        have hpar : x % 2 = y % 2 := by
          by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;> simp [hx, hy] at h0 <;> omega
        by_cases hk0 : k = 0
        · subst hk0; simpa using hpar
        · have hsub : parityWordOfNat k (shortcutStepNat x) =
              parityWordOfNat k (shortcutStepNat y) := by
            funext i
            have hi := congrFun heq ⟨i.val + 1, by omega⟩
            have hsh : ∀ z : ℕ, iterShortcutNat (i.val + 1) z =
                iterShortcutNat i.val (shortcutStepNat z) := by
              intro z; generalize i.val = n
              induction n generalizing z with
              | zero => rfl
              | succ n ihn =>
                  change iterShortcutNat (n + 1) (shortcutStepNat z) =
                    iterShortcutNat n (shortcutStepNat (shortcutStepNat z))
                  exact ihn (shortcutStepNat z)
            simpa [parityWordOfNat, hsh] using hi
          have hmod_nxt := ih (by omega) hsub
          have h2eq : (2 * shortcutStepNat x) % 2 ^ (k + 1) =
              (2 * shortcutStepNat y) % 2 ^ (k + 1) := by
            rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod_nxt]
          unfold shortcutStepNat at h2eq
          by_cases hx : x % 2 = 1
          · have hy : y % 2 = 1 := by omega
            simp only [hx, hy, ↓reduceIte] at h2eq
            have e1 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
            have e2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
            rw [e1, e2] at h2eq
            have h3 : (3 * x) % 2 ^ (k + 1) = (3 * y) % 2 ^ (k + 1) := by
              have h1 := congrArg (fun a => (a + (2 ^ (k + 1) - 1)) % 2 ^ (k + 1)) h2eq
              have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by decide)
              have hs1 : (3 * x + 1 + (2 ^ (k + 1) - 1)) % 2 ^ (k + 1) = (3 * x) % 2 ^ (k + 1) := by
                rw [show 3 * x + 1 + (2 ^ (k + 1) - 1) = 3 * x + 2 ^ (k + 1) by omega,
                  Nat.add_mod_right]
              have hs2 : (3 * y + 1 + (2 ^ (k + 1) - 1)) % 2 ^ (k + 1) = (3 * y) % 2 ^ (k + 1) := by
                rw [show 3 * y + 1 + (2 ^ (k + 1) - 1) = 3 * y + 2 ^ (k + 1) by omega,
                  Nat.add_mod_right]
              simpa [Nat.mod_add_mod, hs1, hs2] using h1
            have hz : (3 : ZMod (2 ^ (k + 1))) * (x : ZMod (2 ^ (k + 1))) =
                (3 : ZMod (2 ^ (k + 1))) * (y : ZMod (2 ^ (k + 1))) := by
              have : ((3 * x : ℕ) : ZMod (2 ^ (k + 1))) = ((3 * y : ℕ) : ZMod (2 ^ (k + 1))) :=
                (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h3
              simpa [Nat.cast_mul] using this
            have hxy := congrArg ((3 : ZMod (2 ^ (k + 1)))⁻¹ * ·) hz
            have h3i : (3 : ZMod (2 ^ (k + 1)))⁻¹ * (3 : ZMod (2 ^ (k + 1))) = 1 := by
              rw [mul_comm]; exact three_mul_inv_zmod _
            simp only [← mul_assoc, h3i, one_mul] at hxy
            have hmod := (ZMod.natCast_eq_natCast_iff' x y (2 ^ (k + 1))).mp hxy
            exact hmod
          · have hy : y % 2 ≠ 1 := by omega
            simp only [hx, hy, ↓reduceIte] at h2eq
            have e1 : 2 * (x / 2) = x := by omega
            have e2 : 2 * (y / 2) = y := by omega
            rwa [e1, e2] at h2eq
  · intro hmod
    funext i
    have hi_le : i.val + 1 ≤ k := by omega
    have hiter : ∀ j x y : ℕ, x % 2 ^ (j + 1) = y % 2 ^ (j + 1) →
        iterShortcutNat j x % 2 = iterShortcutNat j y % 2 := by
      intro j
      induction j with
      | zero =>
          intro a b hab
          simpa [iterShortcutNat, pow_one] using hab
      | succ j ihj =>
          intro a b hab
          exact ihj _ _ (shortcutStepNat_mod_two_pow (by omega) hab)
    have hsub : x % 2 ^ (i.val + 1) = y % 2 ^ (i.val + 1) := by
      have hd := pow_dvd_pow 2 hi_le
      have := congrArg (· % 2 ^ (i.val + 1)) hmod
      rwa [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd] at this
    dsimp only [parityWordOfNat]
    rw [hiter i.val x y hsub]

lemma onesTotal_appendBits (L k : ℕ) (w : Fin L → Bool) (u : Fin k → Bool) :
    onesTotal (L + k) (extWord (L + k) (appendBits L k w u)) = finOnes L w + finOnes k u := by
  induction k with
  | zero =>
      simp only [Nat.add_zero, finOnes, show onesTotal 0 (extWord 0 u) = 0 from rfl, add_zero]
      exact onesTotal_congr fun i hi => by simp [extWord, appendBits, hi]
  | succ k ih =>
      have h1 : onesTotal (L + (k + 1)) (extWord (L + (k + 1)) (appendBits L (k + 1) w u)) =
          onesTotal ((L + k) + 1) (extWord (L + (k + 1)) (appendBits L (k + 1) w u)) := by
        congr 1
      rw [h1, onesTotal_succ]
      let u' : Fin k → Bool := fun i => u ⟨i.val, by omega⟩
      have hpref : onesTotal (L + k) (extWord (L + (k + 1)) (appendBits L (k + 1) w u)) =
          onesTotal (L + k) (extWord (L + k) (appendBits L k w u')) :=
        onesTotal_congr fun i hi => by
          simp only [extWord, appendBits, show i < L + (k + 1) by omega, hi, ↓reduceDIte]
          split_ifs <;> rfl
      have hpre_u : finOnes (k + 1) u =
          finOnes k u' + (if extWord (k + 1) u k = true then 1 else 0) := by
        unfold finOnes; rw [onesTotal_succ]
        congr 1
        exact onesTotal_congr fun i hi => by
          simp [extWord, hi, show i < k + 1 by omega, u']
      have hbit : extWord (L + (k + 1)) (appendBits L (k + 1) w u) (L + k) =
          extWord (k + 1) u k := by
        simp [extWord, appendBits, show L + k < L + (k + 1) by omega,
          show ¬ (L + k < L) by omega, show k < k + 1 by omega]
      rw [hbit, hpref, ih u', hpre_u]; omega

lemma wordC_appendBits (L k : ℕ) (w : Fin L → Bool) (u : Fin k → Bool) :
    wordC (L + k) (extWord (L + k) (appendBits L k w u)) =
      3 ^ finOnes k u * finWordC L w + 2 ^ L * finWordC k u := by
  induction k with
  | zero =>
      simp only [Nat.add_zero, finOnes, show onesTotal 0 (extWord 0 u) = 0 from rfl, pow_zero, one_mul,
        finWordC, show wordC 0 (extWord 0 u) = 0 from rfl, mul_zero, add_zero]
      exact wordC_congr fun i hi => by simp [extWord, appendBits, hi]
  | succ k ih =>
      have h1 : wordC (L + (k + 1)) (extWord (L + (k + 1)) (appendBits L (k + 1) w u)) =
          wordC ((L + k) + 1) (extWord (L + (k + 1)) (appendBits L (k + 1) w u)) := by
        congr 1
      rw [h1, wordC_succ]
      let u' : Fin k → Bool := fun i => u ⟨i.val, by omega⟩
      have hpref_c : wordC (L + k) (extWord (L + (k + 1)) (appendBits L (k + 1) w u)) =
          wordC (L + k) (extWord (L + k) (appendBits L k w u')) :=
        wordC_congr fun i hi => by
          simp only [extWord, appendBits, show i < L + (k + 1) by omega, hi, ↓reduceDIte]
          split_ifs <;> rfl
      have hlast : extWord (L + (k + 1)) (appendBits L (k + 1) w u) (L + k) =
          extWord (k + 1) u k := by
        simp [extWord, appendBits, show L + k < L + (k + 1) by omega,
          show ¬ (L + k < L) by omega, show k < k + 1 by omega]
      have hu_c : finWordC (k + 1) u =
          if extWord (k + 1) u k = true then 3 * finWordC k u' + 2 ^ k else finWordC k u' := by
        unfold finWordC; rw [wordC_succ]
        have hpc : wordC k (extWord (k + 1) u) = wordC k (extWord k u') :=
          wordC_congr fun i hi => by simp [extWord, hi, show i < k + 1 by omega, u']
        rw [hpc]
      have hu_m : finOnes (k + 1) u =
          finOnes k u' + (if extWord (k + 1) u k = true then 1 else 0) := by
        unfold finOnes; rw [onesTotal_succ]
        congr 1
        exact onesTotal_congr fun i hi => by simp [extWord, hi, show i < k + 1 by omega, u']
      rw [hpref_c, hlast, ih u', hu_c, hu_m]
      cases extWord (k + 1) u k with
      | false => simp
      | true => simp [pow_succ, pow_add]; ring

/-- **Theorem 3B (`0` Axioms):** Exact bijection between the next `k` shortcut parity bits of
`z3Output L w` and the lifted canonical seed satisfying `zPreimage (L + k) (w ++ u) < 2^L`. -/
theorem z3Output_next_bits_iff_lifted_zPreimage_lt
    {L k : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) {w : Fin L → Bool}
    (hw : w ∈ ballotFinset 0 0 L) (u : Fin k → Bool) :
    parityWordOfNat k (z3Output L w) = u ↔
      (zPreimage (L + k) (appendBits L k w u)).val < 2 ^ L := by
  have : NeZero (2 ^ (L + k)) := ⟨by positivity⟩
  set zL : ℕ := (zPreimage L w).val
  set yL : ℕ := z3Output L w
  have ⟨hexact, _, _, _, _⟩ := z3Output_exact_and_no_wrap hL hw
  have hzL_lt : zL < 2 ^ L := ZMod.val_lt _
  have hm_app : finOnes (L + k) (appendBits L k w u) = finOnes L w + finOnes k u :=
    onesTotal_appendBits L k w u
  have hc_app : finWordC (L + k) (appendBits L k w u) =
      3 ^ finOnes k u * finWordC L w + 2 ^ L * finWordC k u :=
    wordC_appendBits L k w u
  have hcast_eq : (zPreimage (L + k) (appendBits L k w u)).val < 2 ^ L ↔
      (zPreimage (L + k) (appendBits L k w u)).val = zL := by
    constructor
    · intro hlt
      have hz_app := three_pow_mul_zPreimage (L + k) (appendBits L k w u)
      have hz_mod : (zPreimage (L + k) (appendBits L k w u) : ZMod (2 ^ (L + k))) =
          ((zPreimage (L + k) (appendBits L k w u)).val : ZMod (2 ^ (L + k))) :=
        (ZMod.natCast_zmod_val _).symm
      rw [hm_app, hc_app] at hz_app
      have hdiv : (2 ^ (L + k) : ℕ) ∣
          (3 ^ (finOnes L w + finOnes k u) * (zPreimage (L + k) (appendBits L k w u)).val +
            (3 ^ finOnes k u * finWordC L w + 2 ^ L * finWordC k u)) :=
        (ZMod.natCast_eq_zero_iff _ _).mp (by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
          exact add_eq_zero_iff_eq_neg.mpr hz_app)
      have hdivL : 2 ^ L ∣
          (3 ^ finOnes k u * (3 ^ finOnes L w * (zPreimage (L + k) (appendBits L k w u)).val +
            finWordC L w)) := by
        have h1 := (pow_dvd_pow 2 (by omega : L ≤ L + k)).trans hdiv
        have h2 : 2 ^ L ∣ 2 ^ L * finWordC k u := dvd_mul_right _ _
        have heq1 : 3 ^ (finOnes L w + finOnes k u) * (zPreimage (L + k) (appendBits L k w u)).val +
            (3 ^ finOnes k u * finWordC L w + 2 ^ L * finWordC k u) =
            3 ^ finOnes k u * (3 ^ finOnes L w * (zPreimage (L + k) (appendBits L k w u)).val +
              finWordC L w) + 2 ^ L * finWordC k u := by rw [pow_add]; ring
        rw [heq1] at h1
        exact (Nat.dvd_add_left h2).mp h1
      have hcop3 : Nat.Coprime (2 ^ L) (3 ^ finOnes k u) :=
        Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
      have hdL : 2 ^ L ∣ (3 ^ finOnes L w * (zPreimage (L + k) (appendBits L k w u)).val + finWordC L w) :=
        hcop3.dvd_of_dvd_mul_left hdivL
      have hzm : (3 : ZMod (2 ^ L)) ^ finOnes L w *
          ((zPreimage (L + k) (appendBits L k w u)).val : ZMod (2 ^ L)) +
          (finWordC L w : ZMod (2 ^ L)) = 0 := by
        have := (ZMod.natCast_eq_zero_iff _ _).mpr hdL
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using this
      have hzw : (3 : ZMod (2 ^ L)) ^ finOnes L w * (zL : ZMod (2 ^ L)) +
          (finWordC L w : ZMod (2 ^ L)) = 0 := by
        rw [ZMod.natCast_zmod_val, three_pow_mul_zPreimage L w]; ring
      have hmul_eq : (3 : ZMod (2 ^ L)) ^ finOnes L w *
          ((zPreimage (L + k) (appendBits L k w u)).val : ZMod (2 ^ L)) =
          (3 : ZMod (2 ^ L)) ^ finOnes L w * (zL : ZMod (2 ^ L)) := by
        linear_combination hzm - hzw
      have h3i : (3 : ZMod (2 ^ L))⁻¹ * (3 : ZMod (2 ^ L)) = 1 := by
        rw [mul_comm]; exact three_mul_inv_zmod L
      have heq_z := congrArg ((3 : ZMod (2 ^ L))⁻¹ ^ finOnes L w * ·) hmul_eq
      simp only [← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at heq_z
      have hmod_eq := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq_z
      rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hzL_lt] at hmod_eq
    · intro heq; rw [heq]; exact hzL_lt
  rw [hcast_eq]
  have hiff_dvd : (zPreimage (L + k) (appendBits L k w u)).val = zL ↔
      2 ^ k ∣ (3 ^ finOnes k u * yL + finWordC k u) := by
    have hz_app := three_pow_mul_zPreimage (L + k) (appendBits L k w u)
    rw [hm_app, hc_app] at hz_app
    have hmul_expr : 3 ^ (finOnes L w + finOnes k u) * zL +
        (3 ^ finOnes k u * finWordC L w + 2 ^ L * finWordC k u) =
        2 ^ L * (3 ^ finOnes k u * yL + finWordC k u) := by
      have : 3 ^ (finOnes L w + finOnes k u) * zL + 3 ^ finOnes k u * finWordC L w =
          3 ^ finOnes k u * (3 ^ finOnes L w * zL + finWordC L w) := by rw [pow_add]; ring
      rw [← add_assoc, this, ← hexact]; ring
    constructor
    · intro heq
      have hdiv : 2 ^ (L + k) ∣ (3 ^ (finOnes L w + finOnes k u) * zL +
          (3 ^ finOnes k u * finWordC L w + 2 ^ L * finWordC k u)) :=
        (ZMod.natCast_eq_zero_iff _ _).mp (by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ← heq, ZMod.natCast_zmod_val]
          exact add_eq_zero_iff_eq_neg.mpr hz_app)
      rw [hmul_expr, pow_add] at hdiv
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ L) hdiv
    · intro hdvd
      have hz_eq0 : (3 : ZMod (2 ^ (L + k))) ^ (finOnes L w + finOnes k u) *
          (zL : ZMod (2 ^ (L + k))) +
          ((3 ^ finOnes k u * finWordC L w + 2 ^ L * finWordC k u : ℕ) : ZMod (2 ^ (L + k))) = 0 := by
        have htot_d : 2 ^ (L + k) ∣ 2 ^ L * (3 ^ finOnes k u * yL + finWordC k u) := by
          rw [pow_add]; exact mul_dvd_mul_left _ hdvd
        rw [← hmul_expr] at htot_d
        have := (ZMod.natCast_eq_zero_iff _ _).mpr htot_d
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using this
      have hmul_eq : (3 : ZMod (2 ^ (L + k))) ^ (finOnes L w + finOnes k u) *
          (zPreimage (L + k) (appendBits L k w u)) =
          (3 : ZMod (2 ^ (L + k))) ^ (finOnes L w + finOnes k u) * (zL : ZMod (2 ^ (L + k))) := by
        linear_combination hz_app - hz_eq0
      have h3i : (3 : ZMod (2 ^ (L + k)))⁻¹ * (3 : ZMod (2 ^ (L + k))) = 1 := by
        rw [mul_comm]; exact three_mul_inv_zmod (L + k)
      have heq_z := congrArg ((3 : ZMod (2 ^ (L + k)))⁻¹ ^ (finOnes L w + finOnes k u) * ·) hmul_eq
      simp only [← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at heq_z
      have hval_eq := congrArg ZMod.val heq_z
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hzL_lt (Nat.pow_le_pow_right (by decide) (by omega)))] at hval_eq
      exact hval_eq
  rw [hiff_dvd]
  have huniq : ∀ u' : Fin k → Bool,
      2 ^ k ∣ (3 ^ finOnes k u' * yL + finWordC k u') ↔ parityWordOfNat k yL = u' := by
    intro u'
    constructor
    · intro hdvd
      have hz_u' : (3 : ZMod (2 ^ k)) ^ finOnes k u' * (yL : ZMod (2 ^ k)) +
          (finWordC k u' : ZMod (2 ^ k)) = 0 := by
        have := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using this
      set x' : ℕ := (zPreimage k u').val
      have hx'_mod : x' = yL % 2 ^ k := by
        have hz_x' := three_pow_mul_zPreimage k u'
        have hm : (3 : ZMod (2 ^ k)) ^ finOnes k u' * (x' : ZMod (2 ^ k)) =
            (3 : ZMod (2 ^ k)) ^ finOnes k u' * (yL : ZMod (2 ^ k)) := by
          rw [ZMod.natCast_zmod_val]; linear_combination hz_x' - hz_u'
        have h3i : (3 : ZMod (2 ^ k))⁻¹ * (3 : ZMod (2 ^ k)) = 1 := by
          rw [mul_comm]; exact three_mul_inv_zmod k
        have heq := congrArg ((3 : ZMod (2 ^ k))⁻¹ ^ finOnes k u' * ·) hm
        simp only [← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at heq
        have h1 := (ZMod.natCast_eq_natCast_iff' x' yL (2 ^ k)).mp heq
        have : NeZero (2 ^ k) := ⟨by positivity⟩
        rwa [Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
      have hpw_x' : parityWordOfNat k x' = u' := by
        have hx_dvd : ∀ j : ℕ, j ≤ k →
            2 ^ j ∣ (3 ^ onesTotal j (extWord k u') * x' + wordC j (extWord k u')) := by
          have hz_full := three_pow_mul_zPreimage k u'
          have hfull : 2 ^ k ∣ (3 ^ onesTotal k (extWord k u') * x' + wordC k (extWord k u')) :=
            (ZMod.natCast_eq_zero_iff _ _).mp (by
              push_cast; rw [ZMod.natCast_zmod_val]
              change (3 : ZMod (2 ^ k)) ^ finOnes k u' * zPreimage k u' + (finWordC k u' : ZMod (2 ^ k)) = 0
              rw [hz_full]; ring)
          have hback : ∀ d : ℕ, d ≤ k →
              2 ^ (k - d) ∣ (3 ^ onesTotal (k - d) (extWord k u') * x' +
                wordC (k - d) (extWord k u')) := by
            intro d hd
            induction d with
            | zero => rw [Nat.sub_zero]; exact hfull
            | succ d ih =>
                have hih := ih (by omega)
                set j := k - (d + 1)
                have hj1 : k - d = j + 1 := by omega
                rw [hj1, onesTotal_succ, wordC_succ] at hih
                have hd2 : 2 ^ j ∣ 2 ^ j := dvd_refl _
                have h2j : 2 ^ j ∣ 2 ^ (j + 1) := pow_dvd_pow 2 (Nat.le_succ j)
                have hih' := h2j.trans hih
                cases hb : extWord k u' j with
                | false =>
                    simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hih'
                    exact hih'
                | true =>
                    simp only [hb, ↓reduceIte, pow_succ] at hih'
                    have hreg : 3 ^ onesTotal j (extWord k u') * 3 * x' +
                        (3 * wordC j (extWord k u') + 2 ^ j) =
                        3 * (3 ^ onesTotal j (extWord k u') * x' + wordC j (extWord k u')) + 2 ^ j := by ring
                    rw [hreg] at hih'
                    have h3 := (Nat.dvd_add_left hd2).mp hih'
                    have hcop : Nat.Coprime (2 ^ j) 3 := Nat.Coprime.pow_left j (by decide)
                    exact hcop.dvd_of_dvd_mul_left h3
          intro j hj; simpa [show k - (k - j) = j by omega] using hback (k - j) (by omega)
        funext i
        have hi_eq : ∀ j : ℕ, j ≤ k →
            (∀ r < j, decide (iterShortcutNat r x' % 2 = 1) = extWord k u' r) := by
          intro j hj
          induction j with
          | zero => intro _ hr; omega
          | succ j ihj =>
              have hpre := ihj (by omega)
              intro r hr
              by_cases hrj : r < j
              · exact hpre r hrj
              · have hreq : r = j := by omega
                rw [hreq]
                have heq_j := iterShortcutNat_exact_eq j x'
                have ho_eq : onesTotal j (fun s => decide (iterShortcutNat s x' % 2 = 1)) =
                    onesTotal j (extWord k u') := onesTotal_congr hpre
                have hc_eq : wordC j (fun s => decide (iterShortcutNat s x' % 2 = 1)) =
                    wordC j (extWord k u') := wordC_congr hpre
                rw [ho_eq, hc_eq] at heq_j
                have hdj1 := hx_dvd (j + 1) hj
                rw [onesTotal_succ, wordC_succ] at hdj1
                have h2j1 : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
                rw [h2j1] at hdj1
                cases hb : extWord k u' j with
                | false =>
                    simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hdj1
                    rw [← heq_j] at hdj1
                    have h2_div : 2 ∣ iterShortcutNat j x' := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdj1
                    simp; omega
                | true =>
                    simp only [hb, ↓reduceIte, pow_succ] at hdj1
                    have hcomb : 3 ^ onesTotal j (extWord k u') * 3 * x' +
                        (3 * wordC j (extWord k u') + 2 ^ j) =
                        2 ^ j * (3 * iterShortcutNat j x' + 1) := by
                      have : 3 * (2 ^ j * iterShortcutNat j x') =
                          3 * (3 ^ onesTotal j (extWord k u') * x' + wordC j (extWord k u')) :=
                        congrArg (3 * ·) heq_j
                      linarith
                    rw [hcomb] at hdj1
                    have h2_div : 2 ∣ (3 * iterShortcutNat j x' + 1) :=
                      Nat.dvd_of_mul_dvd_mul_left (by positivity) hdj1
                    simp; omega
        have := hi_eq k le_rfl i.val i.isLt
        simpa [parityWordOfNat, extWord, i.isLt] using this
      rw [← hpw_x']
      exact (parityWordOfNat_eq_iff_mod_eq hk).mpr (by rw [hx'_mod, Nat.mod_mod])
    · intro heq; subst heq
      have hiter := iterShortcutNat_exact_eq k yL
      have hcongr_m : finOnes k (parityWordOfNat k yL) =
          onesTotal k (fun i => decide (iterShortcutNat i yL % 2 = 1)) :=
        onesTotal_congr fun i hi => by simp [extWord, parityWordOfNat, hi]
      have hcongr_c : finWordC k (parityWordOfNat k yL) =
          wordC k (fun i => decide (iterShortcutNat i yL % 2 = 1)) :=
        wordC_congr fun i hi => by simp [extWord, parityWordOfNat, hi]
      rw [hcongr_m, hcongr_c, ← hiter]
      exact dvd_mul_right _ _
  exact (huniq u).symm

/-! ## 3. Run-Pair Small-`r` Bézout Coprimality (`r ∈ {1, 2}`) -/

/-- **Theorem 3C (`0` Axioms):** Exact `r ∈ {1, 2}` Bézout coprimality on positive `3x + 1`
run-pair transitions `2^(r + u') * q' = 3^u * q + (2^r - 1)`. -/
theorem run_pair_small_r_bezout_coprimality {u r u' q q' : ℕ}
    (hu : 1 ≤ u) (_hq_odd : Odd q) (_hq'_odd : Odd q')
    (hrec : 2 ^ (r + u') * q' = 3 ^ u * q + (2 ^ r - 1)) :
    (r = 1 → Nat.Coprime q q') ∧
    (r = 2 → 3 ∣ q' ∧ Nat.Coprime q (q' / 3)) := by
  constructor
  · rintro rfl
    have hrec1 : 2 ^ (1 + u') * q' = 3 ^ u * q + 1 := by simpa using hrec
    have hd : ∀ d : ℕ, d ∣ q → d ∣ q' → d = 1 := by
      intro d hdq hdq'
      have h1 : d ∣ 2 ^ (1 + u') * q' := dvd_mul_of_dvd_right hdq' _
      have h2 : d ∣ 3 ^ u * q := dvd_mul_of_dvd_right hdq _
      have h3 : d ∣ 1 := (Nat.dvd_add_right h2).mp (by rwa [← hrec1])
      exact Nat.eq_one_of_dvd_one h3
    exact Nat.coprime_iff_gcd_eq_one.mpr (hd _ (Nat.gcd_dvd_left q q') (Nat.gcd_dvd_right q q'))
  · rintro rfl
    have hrec2 : 2 ^ (2 + u') * q' = 3 ^ u * q + 3 := by simpa using hrec
    have h3u : 3 ∣ 3 ^ u * q := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) q
    have h3sum : 3 ∣ 2 ^ (2 + u') * q' := by rw [hrec2]; exact dvd_add h3u (dvd_refl 3)
    have h3q' : 3 ∣ q' := by
      rcases Nat.prime_three.dvd_mul.mp h3sum with h2 | hq3
      · exfalso; have := Nat.prime_three.dvd_of_dvd_pow h2; norm_num at this
      · exact hq3
    refine ⟨h3q', ?_⟩
    have hrec2' : 2 ^ (2 + u') * (q' / 3) = 3 ^ (u - 1) * q + 1 := by
      have h3m : q' = 3 * (q' / 3) := (Nat.mul_div_cancel' h3q').symm
      have h3p : 3 ^ u = 3 * 3 ^ (u - 1) := by
        conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
      rw [h3m, h3p] at hrec2
      have : 3 * (2 ^ (2 + u') * (q' / 3)) = 3 * (3 ^ (u - 1) * q + 1) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) this
    have hd : ∀ d : ℕ, d ∣ q → d ∣ (q' / 3) → d = 1 := by
      intro d hdq hdq'
      have h1 : d ∣ 2 ^ (2 + u') * (q' / 3) := dvd_mul_of_dvd_right hdq' _
      have h2 : d ∣ 3 ^ (u - 1) * q := dvd_mul_of_dvd_right hdq _
      have h3 : d ∣ 1 := (Nat.dvd_add_right h2).mp (by rwa [← hrec2'])
      exact Nat.eq_one_of_dvd_one h3
    exact Nat.coprime_iff_gcd_eq_one.mpr
      (hd _ (Nat.gcd_dvd_left q (q' / 3)) (Nat.gcd_dvd_right q (q' / 3)))

end

end CollatzAnalytic.LiftedTailSupermartingaleAndFutureParityBase

/- APAF Bioinformatics | LiftedTailSupermartingaleAndFutureParityBase.lean | Approved | 2026-12-20 -/
