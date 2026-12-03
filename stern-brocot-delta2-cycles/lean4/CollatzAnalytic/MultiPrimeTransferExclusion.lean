/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic
import CollatzAnalytic.AsyncPositiveEntropyDensity
import CollatzAnalytic.PadicPrimeGrowth

/-!
# Track `R2.2`: `(2, q)`-Adic Transfer Matrices, CRT Multi-Prime Exclusion & Single-Prime Barrier

Connects `R2.1` (`PadicPrimeGrowth`) with `I3` (`scan_prime_order_conflict.py`) and `C05A`
(`AsyncPositiveEntropyDensity`):

1. **Affine `(2, q)`-Adic Block Transfer Matrix (`blockTransferMat`, `blockTransferMat_append`):**
   Models the shortcut step `x ↦ (3^ones(w) * x + drift(w)) / 2^|w|` modulo any odd prime
   `q ≥ 3` as an upper-triangular matrix in `Matrix (Fin 2) (Fin 2) (ZMod q)` obeying the
   exact cocycle law `M_q(w₁ ++ w₂) = M_q(w₂) * M_q(w₁)`, with `cycle_implies_blockTransferMat_eq_one`.
2. **Smooth-`det` Prime Reduction (`smooth_det_prime_dvd_selPoly_of_dvd_drift`):**
   For any smooth-`det` pair `(U, V)` (`listStammerDet U V = 2^a * 3^b`) and prime `q ≥ 5`
   dividing `cycleDen w`, any prime congruence `q ∣ drift(w)` forces `q ∣ asyncSelPoly U V s`.
3. **CRT Multi-Prime Cycle Exclusion (`crt_multiprime_selPoly_exclusion`):**
   Combining a finite set `P` of distinct prime divisors `q ≥ 5` of `cycleDen w` yields
   `(∏ q ∈ P, q) ∣ asyncSelPoly U V s`, excluding integer cycles whenever the sorted upper
   bound falls below `(3^|V|₁ - 2^|V|) * ∏ q ∈ P, q`.
4. **Side B Universal Single-Prime Barrier (`single_prime_congruence_insufficient_barrier`):**
   Linked to Registry entry `FI-008`, constructs the infinite family
   `wSinglePrimeMod5 k = [false, true, true, false, false, false] ++ replicate (4 * k) false`
   whose `(2, 5)`-adic transfer matrix is **identically `1` for every `k : ℕ`** (`5 ∣ D_k`,
   `5 ∣ drift`), yet zero members admit an integer Collatz cycle (`0 < drift < D_k`).
-/

namespace CollatzAnalytic.MultiPrimeTransferExclusion

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.AsyncPositiveEntropyDensity
open CollatzAnalytic.PadicPrimeGrowth

/-! ## 1. `(2, q)`-Adic Upper-Triangular Affine Transfer Matrix -/

/-- `(2, q)`-adic affine transfer matrix for shortcut word `w` modulo `q`. -/
noncomputable def blockTransferMat (q : ℕ) [Fact q.Prime] (w : List Bool) :
    Matrix (Fin 2) (Fin 2) (ZMod q) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (3 : ZMod q) ^ shortcutOnes w * ((2 : ZMod q) ^ w.length)⁻¹
    | 0, 1 => (shortcutWordDrift w : ZMod q) * ((2 : ZMod q) ^ w.length)⁻¹
    | 1, 0 => 0
    | 1, 1 => 1

private lemma zmod_two_ne_zero (q : ℕ) [Fact q.Prime] (hq3 : 3 ≤ q) : (2 : ZMod q) ≠ 0 := by
  intro hz
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
  have := Nat.le_of_dvd (by decide) hd
  omega

/-- Exact cocycle multiplication law `M_q(w₁ ++ w₂) = M_q(w₂) * M_q(w₁)`. -/
theorem blockTransferMat_append (q : ℕ) [Fact q.Prime] (hq3 : 3 ≤ q) (w₁ w₂ : List Bool) :
    blockTransferMat q (w₁ ++ w₂) = blockTransferMat q w₂ * blockTransferMat q w₁ := by
  have h2ne : (2 : ZMod q) ≠ 0 := zmod_two_ne_zero q hq3
  have hinv_pow : ∀ a b : ℕ, ((2 : ZMod q) ^ (a + b))⁻¹ =
      ((2 : ZMod q) ^ b)⁻¹ * ((2 : ZMod q) ^ a)⁻¹ := by
    intro a b
    rw [pow_add, mul_inv_rev]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [blockTransferMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
      List.length_append, shortcutOnes_append, shortcutWordDrift_append, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  · rw [pow_add, hinv_pow]
    ring
  · have hmul2 : ((2 : ZMod q) ^ w₁.length) * ((2 : ZMod q) ^ w₁.length)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero w₁.length h2ne)
    rw [hinv_pow]
    calc ((3 : ZMod q) ^ shortcutOnes w₂ * (shortcutWordDrift w₁ : ZMod q) +
            (2 : ZMod q) ^ w₁.length * (shortcutWordDrift w₂ : ZMod q)) *
          (((2 : ZMod q) ^ w₂.length)⁻¹ * ((2 : ZMod q) ^ w₁.length)⁻¹)
        = (3 : ZMod q) ^ shortcutOnes w₂ * ((2 : ZMod q) ^ w₂.length)⁻¹ *
            ((shortcutWordDrift w₁ : ZMod q) * ((2 : ZMod q) ^ w₁.length)⁻¹) +
          (shortcutWordDrift w₂ : ZMod q) * ((2 : ZMod q) ^ w₂.length)⁻¹ *
            ((2 : ZMod q) ^ w₁.length * ((2 : ZMod q) ^ w₁.length)⁻¹) := by ring
      _ = (3 : ZMod q) ^ shortcutOnes w₂ * ((2 : ZMod q) ^ w₂.length)⁻¹ *
            ((shortcutWordDrift w₁ : ZMod q) * ((2 : ZMod q) ^ w₁.length)⁻¹) +
          (shortcutWordDrift w₂ : ZMod q) * ((2 : ZMod q) ^ w₂.length)⁻¹ * 1 := by rw [hmul2]
  · ring
  · ring

/-- Whenever `q ∣ cycleDen w` (`q ≥ 3` prime, `3^A < 2^S`) and `q ∣ shortcutWordDrift w`,
the transfer matrix collapses to the identity `blockTransferMat q w = 1`. -/
theorem transferMat_eq_one_of_prime_dvd (q : ℕ) [Fact q.Prime] (hq3 : 3 ≤ q) (w : List Bool)
    (hlt : 3 ^ shortcutOnes w < 2 ^ w.length)
    (hqD : q ∣ cycleDen w) (hq_drift : q ∣ shortcutWordDrift w) :
    blockTransferMat q w = 1 := by
  have h2ne : (2 : ZMod q) ≠ 0 := zmod_two_ne_zero q hq3
  have hz : (2 : ZMod q) ^ w.length = (3 : ZMod q) ^ shortcutOnes w :=
    prime_dvd_two_pow_sub_three_pow_zmod hlt hqD
  have hdr : (shortcutWordDrift w : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_drift
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [blockTransferMat, Matrix.of_apply, Matrix.one_apply]
  · simp [← hz, mul_inv_cancel₀ (pow_ne_zero w.length h2ne)]
  · simp [hdr]
  · simp
  · simp

/-- Any integer Collatz cycle `cycleDen w ∣ shortcutWordDrift w` forces `blockTransferMat q w = 1`
at every prime divisor `q ∣ cycleDen w`. -/
theorem cycle_implies_blockTransferMat_eq_one (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q)
    (w : List Bool) (hlt : 3 ^ shortcutOnes w < 2 ^ w.length)
    (hqD : q ∣ cycleDen w) (hdvd : cycleDen w ∣ shortcutWordDrift w) :
    blockTransferMat q w = 1 :=
  transferMat_eq_one_of_prime_dvd q (by omega) w hlt hqD (dvd_trans hqD hdvd)

/-! ## 2. Smooth-`det` Prime Reduction & CRT Multi-Prime Cycle Exclusion -/

/-- For any smooth-`det` pair (`listStammerDet U V = ± 2^a * 3^b` or `2^a * 3^b`) and prime
`q ≥ 5` dividing `cycleDen w`, `q ∣ shortcutWordDrift w` forces `q ∣ asyncSelPoly U V s`. -/
theorem smooth_det_prime_dvd_selPoly_of_dvd_drift (U V : List Bool) (a b : ℕ)
    (hsmooth : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b)
    (s : List Bool) (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hlt : 3 ^ shortcutOnes (asyncBlocksWord U V s) < 2 ^ (asyncBlocksWord U V s).length)
    (hqD : q ∣ cycleDen (asyncBlocksWord U V s))
    (hq_drift : q ∣ shortcutWordDrift (asyncBlocksWord U V s)) :
    q ∣ asyncSelPoly U V s := by
  set w := asyncBlocksWord U V s
  have hD_def : ((cycleDen w : ℕ) : ℤ) = (2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w := by
    unfold cycleDen; rw [Nat.cast_sub hlt.le]; push_cast; rfl
  have hid := asyncBlocksWord_drift_det_identity U V s
  change ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift w : ℤ) -
      (shortcutWordDrift U : ℤ) * ((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w) =
      listStammerDet U V * (asyncSelPoly U V s : ℤ) at hid
  rw [hsmooth, ← hD_def] at hid
  have hqZ : (q : ℤ) ∣ (shortcutWordDrift w : ℤ) := Int.natCast_dvd_natCast.mpr hq_drift
  have hqDZ : (q : ℤ) ∣ ((cycleDen w : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hqD
  have hdvd_mulZ : (q : ℤ) ∣ ((2 ^ a * 3 ^ b : ℕ) : ℤ) * (asyncSelPoly U V s : ℤ) := by
    push_cast
    rw [← hid]
    exact dvd_sub (dvd_mul_of_dvd_right hqZ _) (dvd_mul_of_dvd_right hqDZ _)
  have hdvd_mul : q ∣ (2 ^ a * 3 ^ b) * asyncSelPoly U V s := Int.natCast_dvd.mp hdvd_mulZ
  have hc2 : Nat.Coprime q 2 := (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => by
    have := Nat.le_of_dvd (by decide) hd; omega
  have hc3 : Nat.Coprime q 3 := (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => by
    have := Nat.le_of_dvd (by decide) hd; omega
  have hcop : Nat.Coprime q (2 ^ a * 3 ^ b) := (hc2.pow_right a).mul_right (hc3.pow_right b)
  exact hcop.dvd_of_dvd_mul_left hdvd_mul

/-- Distinct primes `q ∈ P` dividing `asyncSelPoly U V s` multiply cleanly to
`(∏ q ∈ P, q) ∣ asyncSelPoly U V s`. -/
theorem prod_primes_dvd_of_forall_dvd (P : Finset ℕ) (M : ℕ)
    (hprime : ∀ q ∈ P, q.Prime) (hdvd : ∀ q ∈ P, q ∣ M) :
    (∏ q ∈ P, q) ∣ M := by
  induction P using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime := hprime a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime := hprime q (Finset.mem_insert_of_mem hq)
      have hne : a ≠ q := fun heq => ha (heq ▸ hq)
      exact (ha_prime.coprime_iff_not_dvd).mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq ha_prime hq_prime).mp hd)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (hdvd a (Finset.mem_insert_self a s))
      (ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

/-- **CRT Multi-Prime Cycle Exclusion (`crt_multiprime_selPoly_exclusion`):**
For any smooth-`det` lower/upper pair `(U, V)`, non-empty `true ∈ s`, and finite set `P` of primes
`q ≥ 5` dividing `cycleDen w`:
1. Every integer cycle forces `(∏ q ∈ P, q) ∣ asyncSelPoly U V s`;
2. Whenever `2^(s.count false * |U|) * 3^(s.count true * |V|₁) ≤ (3^|V|₁ - 2^|V|) * ∏ q ∈ P, q`,
   no integer cycle can occur on `w = asyncBlocksWord U V s`. -/
theorem crt_multiprime_selPoly_exclusion (U V : List Bool) (a b : ℕ)
    (hsmooth : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b)
    (hdet_pos : 0 < listStammerDet U V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (s : List Bool) (hs_true : true ∈ s)
    (hlt : 3 ^ shortcutOnes (asyncBlocksWord U V s) < 2 ^ (asyncBlocksWord U V s).length)
    (P : Finset ℕ) (hP_prime : ∀ q ∈ P, q.Prime ∧ 5 ≤ q)
    (hP_dvdD : ∀ q ∈ P, q ∣ cycleDen (asyncBlocksWord U V s))
    (hprod_big : 2 ^ (s.count false * U.length) * 3 ^ (s.count true * shortcutOnes V) ≤
      (3 ^ shortcutOnes V - 2 ^ V.length) * ∏ q ∈ P, q) :
    ¬ (cycleDen (asyncBlocksWord U V s) ∣ shortcutWordDrift (asyncBlocksWord U V s)) := by
  intro hdvd_cycle
  have hpoly_pos : 0 < asyncSelPoly U V s := (asyncSelPoly_pos_iff U V s).mpr hs_true
  have hprod_dvd : (∏ q ∈ P, q) ∣ asyncSelPoly U V s := by
    refine prod_primes_dvd_of_forall_dvd P _ (fun q hq => (hP_prime q hq).1) ?_
    intro q hq
    exact smooth_det_prime_dvd_selPoly_of_dvd_drift U V a b hsmooth s q
      (hP_prime q hq).1 (hP_prime q hq).2 hlt (hP_dvdD q hq)
      (dvd_trans (hP_dvdD q hq) hdvd_cycle)
  have hprod_le : ∏ q ∈ P, q ≤ asyncSelPoly U V s := Nat.le_of_dvd hpoly_pos hprod_dvd
  have hup := asyncSelPoly_le_sorted_bound U V s hdet_pos hU_sub hV_sup
  have hmul_le := Nat.mul_le_mul_left (3 ^ shortcutOnes V - 2 ^ V.length) hprod_le
  omega

/-! ## 3. Side B Universal Single-Prime Congruence Barrier (`FI-008`) -/

/-- Seed word `[false, true, true, false, false, false]` (`S = 6, A = 2, drift = 10, D = 55`). -/
def wSinglePrimeMod5Seed : List Bool := [false, true, true, false, false, false]

/-- Infinite single-prime mod-`5` congruence family `wSinglePrimeMod5Seed ++ replicate (4 * k) false`. -/
def wSinglePrimeMod5 (k : ℕ) : List Bool :=
  wSinglePrimeMod5Seed ++ List.replicate (4 * k) false

private lemma shortcutWordDrift_append_false_replicate (n : ℕ) (w : List Bool) :
    shortcutWordDrift (w ++ List.replicate n false) = shortcutWordDrift w ∧
    shortcutOnes (w ++ List.replicate n false) = shortcutOnes w := by
  have hspec : (List.replicate n false).length = n ∧
      shortcutOnes (List.replicate n false) = 0 ∧
      shortcutWordDrift (List.replicate n false) = 0 := by
    induction n with
    | zero => simp [shortcutOnes, shortcutWordDrift]
    | succ m ih =>
      simp only [List.replicate_succ, List.length_cons, ih.1]
      refine ⟨trivial, ?_, ?_⟩
      · simp [shortcutOnes, ih.2.1]
      · simp [shortcutWordDrift, ih.2.2]
  rw [shortcutWordDrift_append, shortcutOnes_append, hspec.2.1, hspec.2.2]
  simp

private lemma two_pow_four_mul_mod_five (k : ℕ) : 2 ^ (4 * k) % 5 = 1 := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 4 by ring, pow_add, Nat.mul_mod, ih]
    decide

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Side B Universal Single-Prime Barrier (`single_prime_congruence_insufficient_barrier`):**
For EVERY `k : ℕ`, the `(2, 5)`-adic transfer matrix `blockTransferMat 5 (wSinglePrimeMod5 k)`
is **identically `1`** (`5 ∣ cycleDen` and `5 ∣ shortcutWordDrift`), yet
`¬ (cycleDen (wSinglePrimeMod5 k) ∣ shortcutWordDrift (wSinglePrimeMod5 k))` because
`0 < shortcutWordDrift (wSinglePrimeMod5 k) < cycleDen (wSinglePrimeMod5 k)`.
Hence single-prime congruence cannot detect non-cyclicity across this infinite family (`FI-008`). -/
theorem single_prime_congruence_insufficient_barrier (k : ℕ) :
    (wSinglePrimeMod5 k).length = 6 + 4 * k ∧
    shortcutOnes (wSinglePrimeMod5 k) = 2 ∧
    shortcutWordDrift (wSinglePrimeMod5 k) = 10 ∧
    3 ^ shortcutOnes (wSinglePrimeMod5 k) < 2 ^ (wSinglePrimeMod5 k).length ∧
    5 ∣ cycleDen (wSinglePrimeMod5 k) ∧
    5 ∣ shortcutWordDrift (wSinglePrimeMod5 k) ∧
    blockTransferMat 5 (wSinglePrimeMod5 k) = 1 ∧
    ¬ (cycleDen (wSinglePrimeMod5 k) ∣ shortcutWordDrift (wSinglePrimeMod5 k)) := by
  have hseed : wSinglePrimeMod5Seed.length = 6 ∧ shortcutOnes wSinglePrimeMod5Seed = 2 ∧
      shortcutWordDrift wSinglePrimeMod5Seed = 10 := by decide
  have hrep := shortcutWordDrift_append_false_replicate (4 * k) wSinglePrimeMod5Seed
  have hlen : (wSinglePrimeMod5 k).length = 6 + 4 * k := by
    unfold wSinglePrimeMod5
    rw [List.length_append, List.length_replicate, hseed.1]
  have hones : shortcutOnes (wSinglePrimeMod5 k) = 2 := by
    unfold wSinglePrimeMod5; rw [hrep.2, hseed.2.1]
  have hdrift : shortcutWordDrift (wSinglePrimeMod5 k) = 10 := by
    unfold wSinglePrimeMod5; rw [hrep.1, hseed.2.2]
  have h1_le : 1 ≤ 2 ^ (4 * k) := Nat.one_le_pow _ _ (by decide)
  have hlt : 3 ^ shortcutOnes (wSinglePrimeMod5 k) < 2 ^ (wSinglePrimeMod5 k).length := by
    rw [hlen, hones, pow_add]
    have h64 : 2 ^ 6 = 64 := by decide
    nlinarith
  have hD_mod5 : cycleDen (wSinglePrimeMod5 k) % 5 = 0 := by
    unfold cycleDen
    rw [hlen, hones, pow_add]
    have h4m := two_pow_four_mul_mod_five k
    have hsub_le : 3 ^ 2 ≤ 2 ^ 6 * 2 ^ (4 * k) := by nlinarith
    have hmul_mod : (2 ^ 6 * 2 ^ (4 * k)) % 5 = (64 * 1) % 5 := by
      rw [Nat.mul_mod, h4m]; decide
    omega
  have h5D : 5 ∣ cycleDen (wSinglePrimeMod5 k) := Nat.dvd_of_mod_eq_zero hD_mod5
  have h5drift : 5 ∣ shortcutWordDrift (wSinglePrimeMod5 k) := by rw [hdrift]; decide
  have hmat := transferMat_eq_one_of_prime_dvd 5 (by decide)
    (wSinglePrimeMod5 k) hlt h5D h5drift
  have hD_gt_drift : shortcutWordDrift (wSinglePrimeMod5 k) < cycleDen (wSinglePrimeMod5 k) := by
    unfold cycleDen
    rw [hlen, hones, hdrift, pow_add]
    have h64 : 2 ^ 6 = 64 := by decide
    have h9 : 3 ^ 2 = 9 := by decide
    have hm64 : 64 ≤ 64 * 2 ^ (4 * k) := Nat.le_mul_of_pos_right 64 h1_le
    rw [h64, h9]
    omega
  have hndvd : ¬ (cycleDen (wSinglePrimeMod5 k) ∣ shortcutWordDrift (wSinglePrimeMod5 k)) := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  exact ⟨hlen, hones, hdrift, hlt, h5D, h5drift, hmat, hndvd⟩

end CollatzAnalytic.MultiPrimeTransferExclusion
