/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.CyclotomicWordCDivisibility

/-!
# Track 5 Side A: Binary Krawtchouk Word Spectrum & Reversal Isospectrality

Formalizes exact binary Krawtchouk polynomials `krawtchoukInt`, circular autocorrelation
`wordAutocorr`, cyclic Hamming distance `cyclicHammingDist`, and Delsarte/MacWilliams dual
spectrum `krawtchoukDualSpec` on cyclic parity words `w : ℕ → Bool` of period `S`:

1. **`cyclicHammingDist_add_two_autocorr` & `sum_wordAutocorr_eq_sq`:**
   `d_H(w, shift_τ w) + 2 * R_w(τ) = 2 * A` and `∑_{τ < S} R_w(τ) = A^2`.
2. **`krawtchoukDualSpec_one_eq_sq`:**
   Exact degree-1 Delsarte identity `B_1(w) = (S - 2 * A)^2` for all `S ≥ 1` and all `w`.
3. **Word-Reversal Isospectrality (`wordAutocorr_revWord`, `cyclicHammingDist_revWord`,
   `krawtchoukDualSpec_revWord`):**
   For every `S ≥ 1` and every `w`, `revWord S w` preserves `onesTotal`, `wordAutocorr`,
   `cyclicHammingDist`, and the full Krawtchouk dual spectrum `krawtchoukDualSpec S · k`
   at every degree `k : ℕ`.
-/

namespace CollatzAnalytic.KrawtchoukWordSpectrum

open scoped BigOperators
open CollatzAnalytic.TwoSwapCutRotation

/-- Exact integer binary Krawtchouk polynomial `K_k^{(S)}(j)`. -/
def krawtchoukInt (S k j : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ r * (Nat.choose j r : ℤ) * (Nat.choose (S - j) (k - r) : ℤ)

/-- Circular autocorrelation `R_w(τ) = ∑_{i < S} w_i · w_{(i+τ) mod S}`. -/
def wordAutocorr (S : ℕ) (w : ℕ → Bool) (τ : ℕ) : ℕ :=
  ∑ i ∈ Finset.range S, if w i && w ((i + τ) % S) then 1 else 0

/-- Cyclic Hamming distance `d_H(w, shift_τ w)` on `0 .. S - 1`. -/
def cyclicHammingDist (S : ℕ) (w : ℕ → Bool) (τ : ℕ) : ℕ :=
  ∑ i ∈ Finset.range S, if w i != w ((i + τ) % S) then 1 else 0

/-- Delsarte / Krawtchouk dual transform `B_k(w) = ∑_{τ < S} K_k^{(S)}(d_H(w, shift_τ w))`. -/
def krawtchoukDualSpec (S : ℕ) (w : ℕ → Bool) (k : ℕ) : ℤ :=
  ∑ τ ∈ Finset.range S, krawtchoukInt S k (cyclicHammingDist S w τ)

/-- Reversed parity word of period `S`: `(revWord S w) k = w (S - 1 - k % S)`. -/
def revWord (S : ℕ) (w : ℕ → Bool) (k : ℕ) : Bool :=
  w (S - 1 - k % S)

private theorem onesTotal_eq_sum_ite (S : ℕ) (w : ℕ → Bool) :
    onesTotal S w = ∑ i ∈ Finset.range S, if w i then 1 else 0 := by
  unfold onesTotal
  rw [Finset.card_filter]

private theorem sum_shift_mod_eq (S : ℕ) (hS : 1 ≤ S) (f : ℕ → ℕ) (τ : ℕ) :
    (∑ i ∈ Finset.range S, f ((i + τ) % S)) = ∑ i ∈ Finset.range S, f i := by
  refine Finset.sum_bij (fun i _ => (i + τ) % S) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hS)
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂
    have h1 : (i₁ + τ) % S = (i₂ + τ) % S := heq
    have hmod : i₁ % S = i₂ % S := by
      have hm1 : ((i₁ + τ) + (S - τ % S)) % S = ((i₂ + τ) + (S - τ % S)) % S := by
        rw [Nat.add_mod (i₁ + τ), Nat.add_mod (i₂ + τ), h1]
      have ha1 : ((i₁ + τ) + (S - τ % S)) % S = i₁ % S := by
        have hlt : τ % S < S := Nat.mod_lt τ hS
        have hdv := Nat.div_add_mod τ S
        have hre : (i₁ + τ) + (S - τ % S) = i₁ + (τ / S + 1) * S := by
          zify [hlt.le] at *
          linarith
        rw [hre, Nat.add_mul_mod_self_right]
      have ha2 : ((i₂ + τ) + (S - τ % S)) % S = i₂ % S := by
        have hlt : τ % S < S := Nat.mod_lt τ hS
        have hdv := Nat.div_add_mod τ S
        have hre : (i₂ + τ) + (S - τ % S) = i₂ + (τ / S + 1) * S := by
          zify [hlt.le] at *
          linarith
        rw [hre, Nat.add_mul_mod_self_right]
      rw [← ha1, ← ha2]
      exact hm1
    rwa [Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hmod
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨(j + (S - τ % S)) % S, Finset.mem_range.mpr (Nat.mod_lt _ hS), ?_⟩
    have hlt : τ % S < S := Nat.mod_lt τ hS
    have hdv := Nat.div_add_mod τ S
    rw [Nat.mod_add_mod]
    have hre : j + (S - τ % S) + τ = j + (τ / S + 1) * S := by
      zify [hlt.le] at *
      linarith
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  · intro _ _
    rfl

theorem cyclicHammingDist_le (S : ℕ) (w : ℕ → Bool) (τ : ℕ) :
    cyclicHammingDist S w τ ≤ S := by
  unfold cyclicHammingDist
  calc
    (∑ i ∈ Finset.range S, if w i != w ((i + τ) % S) then 1 else 0)
        ≤ ∑ _i ∈ Finset.range S, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = S := by simp

/-- `d_H(w, shift_τ w) + 2 * R_w(τ) = 2 * A`. -/
theorem cyclicHammingDist_add_two_autocorr (S : ℕ) (hS : 1 ≤ S) (w : ℕ → Bool) (τ : ℕ) :
    cyclicHammingDist S w τ + 2 * wordAutocorr S w τ = 2 * onesTotal S w := by
  unfold cyclicHammingDist wordAutocorr
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hpt : (∑ i ∈ Finset.range S,
      ((if w i != w ((i + τ) % S) then 1 else 0) +
        2 * (if w i && w ((i + τ) % S) then 1 else 0))) =
      ∑ i ∈ Finset.range S, ((if w i then 1 else 0) + (if w ((i + τ) % S) then 1 else 0)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases w i <;> cases w ((i + τ) % S) <;> decide
  rw [hpt, Finset.sum_add_distrib, sum_shift_mod_eq S hS (fun j => if w j then 1 else 0) τ,
    ← onesTotal_eq_sum_ite, two_mul]

/-- `∑_{τ < S} R_w(τ) = A^2`. -/
theorem sum_wordAutocorr_eq_sq (S : ℕ) (hS : 1 ≤ S) (w : ℕ → Bool) :
    ∑ τ ∈ Finset.range S, wordAutocorr S w τ = (onesTotal S w) ^ 2 := by
  unfold wordAutocorr
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range S,
      (∑ τ ∈ Finset.range S, if w i && w ((i + τ) % S) then 1 else 0) =
        if w i then onesTotal S w else 0 := by
    intro i _
    cases hwi : w i
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      have hsh := sum_shift_mod_eq S hS (fun j => if w j then 1 else 0) i
      have hcomm : (∑ τ ∈ Finset.range S, if w ((i + τ) % S) then 1 else 0) =
          ∑ τ ∈ Finset.range S, if w ((τ + i) % S) then 1 else 0 := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Nat.add_comm]
      rw [hcomm, hsh, ← onesTotal_eq_sum_ite]
  rw [Finset.sum_congr rfl hinner]
  have hfin : (∑ i ∈ Finset.range S, if w i then onesTotal S w else 0) =
      onesTotal S w * onesTotal S w := by
    have hmul : (∑ i ∈ Finset.range S, (if w i then 1 else 0) * onesTotal S w) =
        (∑ i ∈ Finset.range S, if w i then 1 else 0) * onesTotal S w := by
      rw [← Finset.sum_mul]
    rw [← onesTotal_eq_sum_ite] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hfin]
  ring

theorem krawtchoukInt_one_of_le {S j : ℕ} (hj : j ≤ S) :
    krawtchoukInt S 1 j = (S : ℤ) - 2 * (j : ℤ) := by
  unfold krawtchoukInt
  rw [show (1 + 1 : ℕ) = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
    Nat.choose_one_right, pow_one, neg_mul, Nat.sub_self]
  have hcast : ((S - j : ℕ) : ℤ) = (S : ℤ) - (j : ℤ) := by omega
  omega

/-- **Degree-1 Delsarte–Krawtchouk Identity (`B_1(w) = (S - 2A)^2`):**
for every `S ≥ 1` and every word `w`, `krawtchoukDualSpec S w 1 = ((S : ℤ) - 2 * onesTotal S w) ^ 2`. -/
theorem krawtchoukDualSpec_one_eq_sq (S : ℕ) (hS : 1 ≤ S) (w : ℕ → Bool) :
    krawtchoukDualSpec S w 1 = ((S : ℤ) - 2 * (onesTotal S w : ℤ)) ^ 2 := by
  unfold krawtchoukDualSpec
  have hpt : ∀ τ ∈ Finset.range S,
      krawtchoukInt S 1 (cyclicHammingDist S w τ) =
        (S : ℤ) - 2 * (cyclicHammingDist S w τ : ℤ) :=
    fun τ _ => krawtchoukInt_one_of_le (cyclicHammingDist_le S w τ)
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_d : (∑ τ ∈ Finset.range S, (cyclicHammingDist S w τ : ℤ)) =
      2 * (S : ℤ) * (onesTotal S w : ℤ) - 2 * (onesTotal S w : ℤ) ^ 2 := by
    have hrel : ∀ τ ∈ Finset.range S,
        (cyclicHammingDist S w τ : ℤ) =
          2 * (onesTotal S w : ℤ) - 2 * (wordAutocorr S w τ : ℤ) := by
      intro τ _
      have h := cyclicHammingDist_add_two_autocorr S hS w τ
      omega
    rw [Finset.sum_congr rfl hrel, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hs : (∑ τ ∈ Finset.range S, (wordAutocorr S w τ : ℤ)) = (onesTotal S w : ℤ) ^ 2 := by
      exact_mod_cast sum_wordAutocorr_eq_sq S hS w
    rw [hs]
    ring
  rw [hsum_d]
  ring

private theorem rev_bij_prop {S τ i : ℕ} (hS : 1 ≤ S) (hi : i < S) :
    S - 1 - (i + τ) % S < S ∧
    ((S - 1 - (i + τ) % S) + τ) % S = S - 1 - i := by
  have hmod_lt : (i + τ) % S < S := Nat.mod_lt _ hS
  refine ⟨by omega, ?_⟩
  have hid : (S - 1 - (i + τ) % S + τ) + (i + τ) % S = (S - 1 - i) + (i + τ) := by omega
  have hcongr : (S - 1 - (i + τ) % S + τ) ≡ (S - 1 - i) [MOD S] := by
    have hadd : (S - 1 - (i + τ) % S + τ) + (i + τ) % S ≡ (S - 1 - i) + (i + τ) % S [MOD S] := by
      rw [hid]
      have hdv : (i + τ) ≡ (i + τ) % S [MOD S] := (Nat.mod_modEq (i + τ) S).symm
      exact hdv.add_left (S - 1 - i)
    exact Nat.ModEq.add_right_cancel' ((i + τ) % S) hadd
  change (S - 1 - (i + τ) % S + τ) % S = (S - 1 - i) % S at hcongr
  rw [hcongr, Nat.mod_eq_of_lt (by omega)]

theorem onesTotal_revWord (S : ℕ) (_hS : 1 ≤ S) (w : ℕ → Bool) :
    onesTotal S (revWord S w) = onesTotal S w := by
  rw [onesTotal_eq_sum_ite, onesTotal_eq_sum_ite]
  refine Finset.sum_bij (fun i _ => S - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨S - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    simp [revWord, Nat.mod_eq_of_lt hi]

/-- Circular autocorrelation is invariant under word reversal. -/
theorem wordAutocorr_revWord (S : ℕ) (hS : 1 ≤ S) (w : ℕ → Bool) (τ : ℕ) :
    wordAutocorr S (revWord S w) τ = wordAutocorr S w τ := by
  unfold wordAutocorr
  refine Finset.sum_bij (fun i _ => S - 1 - (i + τ) % S) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    exact (rev_bij_prop (τ := τ) hS hi).1
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂
    have hm1 : (i₁ + τ) % S < S := Nat.mod_lt _ hS
    have hm2 : (i₂ + τ) % S < S := Nat.mod_lt _ hS
    have hmeq : (i₁ + τ) % S = (i₂ + τ) % S := by omega
    have h1 := (rev_bij_prop (τ := τ) hS hi₁).2
    have h2 := (rev_bij_prop (τ := τ) hS hi₂).2
    rw [hmeq] at h1
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨S - 1 - (j + τ) % S, Finset.mem_range.mpr (rev_bij_prop (τ := τ) hS hj).1, ?_⟩
    have hm := (rev_bij_prop (τ := τ) hS hj).2
    have hsum : ((S - 1 - (j + τ) % S) + τ) % S = S - 1 - j := hm
    rw [hsum]
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    have hb := rev_bij_prop (τ := τ) hS hi
    simp only [revWord, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (Nat.mod_lt (i + τ) hS), hb.2]
    rw [Bool.and_comm]

/-- Cyclic Hamming distance is invariant under word reversal. -/
theorem cyclicHammingDist_revWord (S : ℕ) (hS : 1 ≤ S) (w : ℕ → Bool) (τ : ℕ) :
    cyclicHammingDist S (revWord S w) τ = cyclicHammingDist S w τ := by
  have h1 := cyclicHammingDist_add_two_autocorr S hS (revWord S w) τ
  have h2 := cyclicHammingDist_add_two_autocorr S hS w τ
  rw [onesTotal_revWord S hS w, wordAutocorr_revWord S hS w τ] at h1
  omega

/-- **Word-Reversal Krawtchouk Isospectrality:**
for every `S ≥ 1`, every `w : ℕ → Bool`, and every `k : ℕ`, `revWord S w` has the exact same
Krawtchouk dual spectrum as `w`. -/
theorem krawtchoukDualSpec_revWord (S : ℕ) (hS : 1 ≤ S) (w : ℕ → Bool) (k : ℕ) :
    krawtchoukDualSpec S (revWord S w) k = krawtchoukDualSpec S w k := by
  unfold krawtchoukDualSpec
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [cyclicHammingDist_revWord S hS w τ]

/-- Non-vacuity (`> 2^27`): exercises `krawtchoukDualSpec` on the non-palindromic `S = 28, A = 17`
word (`D = 2^28 - 3^17 = 139295293 > 2^27`), verifying `B_1 = (28 - 34)^2 = 36` and
`krawtchoukDualSpec_revWord`. -/
example :
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 3 ^ 17) ∧
    (let w : ℕ → Bool := fun k =>
      decide (k % 28 ∈ ({0,1,2,4,7,8,10,12,13,15,16,18,19,21,23,24,26} : List ℕ))
     onesTotal 28 w = 17 ∧
     krawtchoukDualSpec 28 w 1 = 36 ∧
     krawtchoukDualSpec 28 (revWord 28 w) 1 = krawtchoukDualSpec 28 w 1) := by
  refine ⟨by norm_num, ?_⟩
  dsimp only
  set w : ℕ → Bool := fun k =>
    decide (k % 28 ∈ ({0,1,2,4,7,8,10,12,13,15,16,18,19,21,23,24,26} : List ℕ))
  have ho : onesTotal 28 w = 17 := by decide
  have hb1 := krawtchoukDualSpec_one_eq_sq 28 (by decide) w
  rw [ho] at hb1
  have hb1_val : krawtchoukDualSpec 28 w 1 = 36 := by
    norm_num at hb1
    exact hb1
  have hrev := krawtchoukDualSpec_revWord 28 (by decide) w 1
  exact ⟨ho, hb1_val, hrev⟩

end CollatzAnalytic.KrawtchoukWordSpectrum

#print axioms CollatzAnalytic.KrawtchoukWordSpectrum.cyclicHammingDist_add_two_autocorr
#print axioms CollatzAnalytic.KrawtchoukWordSpectrum.sum_wordAutocorr_eq_sq
#print axioms CollatzAnalytic.KrawtchoukWordSpectrum.krawtchoukDualSpec_one_eq_sq
#print axioms CollatzAnalytic.KrawtchoukWordSpectrum.wordAutocorr_revWord
#print axioms CollatzAnalytic.KrawtchoukWordSpectrum.cyclicHammingDist_revWord
#print axioms CollatzAnalytic.KrawtchoukWordSpectrum.krawtchoukDualSpec_revWord
