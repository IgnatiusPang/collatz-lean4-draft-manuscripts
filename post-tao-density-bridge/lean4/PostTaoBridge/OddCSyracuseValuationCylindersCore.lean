/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Units
import PostTaoBridge.TwistedComplexZModFourier
import PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
import PostTaoBridge.OddCModularTwistedTransferCore

/-!
# Odd-`c` Syracuse Valuation Cylinders & `ZMod (3^n)` Offset Congruence (`PT #283`)

Ports the missing pieces of `CollatzAnalytic.SyracuseCharCore` and
`CollatzAnalytic.SyracuseValuationCylinders` into `PostTaoBridge` for arbitrary odd `c : ℕ`
(`c % 2 = 1`, `3 ∤ c`), reusing `halfMod3Pow`, `two_mul_halfMod3Pow`, `syracIterOffset`,
`stdChar`, `geomTupleExpect`, `syrOddStepC`, `syrHalvingTupleC`,
`exists_unique_syracuse_cylinder_odd_c`, `syrHalvingTupleC_iff_of_mod_eq`,
`syracIterOffsetC`, and `mulOddCEquiv` with zero duplicated definitions or private helpers:

1. **`two_pow_mul_odd_eq_cancel` & `stdChar_natCast_eq_pow`:**
   Unique `2`-adic factorisation cancellation and cyclic-character power formula missing from
   `TwistedComplexZModFourier`, plus `geomTupleExpect_norm_le_one`.
2. **`syrHalvingTupleC_cylinder_periodic` & `card_syrHalvingTupleC_cylinder_eq_two_pow`:**
   Exact mod-`2^(sum + 1)` cylinder periodicity and exact cylinder cardinality `2 ^ (K - as.sum)`
   inside `[0, 2^(K + 1))` for every odd `c : ℕ` and positive halving tuple `as`.
3. **`syrOddStepC_zmod_three_pow` & `syrHalvingTupleC_three_dvd_collapse`:**
   Exact congruence `((syrOddStepC c)^[n] x : ZMod (3 ^ n)) = syracIterOffsetC c h (tup.reverse)`
   for every `n, x ≥ 1`, contrasted with `c = 3` divisibility collapse `3 ∣ (syrOddStepC 3)^[n] x`.
4. **`syracuse_cylinders_five_trap_and_c3_witness`:**
   Verifies `c = 1` recovery, `3x + 5` trap-cycle orbits (`1 ↦ 1`, `19 ↦ 31 ↦ 49 ↦ 19`,
   `23 ↦ 37 ↦ 29 ↦ 23`), `c = 3` collapse, and `collatz_conjecture_closed = false`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSyracuseValuationCylindersCore

open scoped BigOperators
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCModularTwistedTransferCore

noncomputable section

/-! ## 1. Character Power Formula & `2`-Adic Odd-Part Cancellation -/

/-- Unique cancellation of `2 ^ a₁ * m₁ = 2 ^ a₂ * m₂` for odd `m₁, m₂`. -/
theorem two_pow_mul_odd_eq_cancel :
    ∀ {a₁ a₂ m₁ m₂ : ℕ}, m₁ % 2 = 1 → m₂ % 2 = 1 →
      2 ^ a₁ * m₁ = 2 ^ a₂ * m₂ → a₁ = a₂ ∧ m₁ = m₂ := by
  intro a₁
  induction a₁ with
  | zero =>
    intro a₂ m₁ m₂ hm1 hm2 heq
    cases a₂ with
    | zero =>
      simp only [pow_zero, one_mul] at heq
      exact ⟨rfl, heq⟩
    | succ a₂' =>
      rw [pow_zero, one_mul, pow_succ'] at heq
      have hev : 2 * (2 ^ a₂' * m₂) = m₁ := by linarith
      omega
  | succ a₁' ih =>
    intro a₂ m₁ m₂ hm1 hm2 heq
    cases a₂ with
    | zero =>
      rw [pow_zero, one_mul, pow_succ'] at heq
      have hev : 2 * (2 ^ a₁' * m₁) = m₂ := by linarith
      omega
    | succ a₂' =>
      rw [pow_succ', pow_succ'] at heq
      have heq' : 2 ^ a₁' * m₁ = 2 ^ a₂' * m₂ := by nlinarith
      obtain ⟨ha, hm⟩ := ih hm1 hm2 heq'
      exact ⟨congrArg Nat.succ ha, hm⟩

/-- Power-of-generator formula for `stdChar M` on natural casts. -/
theorem stdChar_natCast_eq_pow (M : ℕ) [NeZero M] (k : ℕ) :
    stdChar M (k : ZMod M) = (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) ^ k := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hval : ((k : ZMod M).val : ℂ) = (k % M : ℕ) := by simp
  have hdm : (k : ℂ) = (M : ℂ) * ((k / M : ℕ) : ℂ) + ((k % M : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod k M).symm
  have hq : Complex.exp (2 * Real.pi * Complex.I * (k / M : ℕ)) = 1 := by
    rw [mul_comm _ ((k / M : ℕ) : ℂ), Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have heq : (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) ^ k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [heq, stdChar, hval]
  calc
    Complex.exp (2 * Real.pi * Complex.I * ((k % M : ℕ) : ℂ) / (M : ℂ))
        = 1 * Complex.exp (2 * Real.pi * Complex.I * ((k % M : ℕ) : ℂ) / (M : ℂ)) :=
          (one_mul _).symm
    _ = Complex.exp (2 * Real.pi * Complex.I * ((k / M : ℕ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k % M : ℕ) : ℂ) / (M : ℂ)) := by rw [hq]
    _ = Complex.exp (2 * Real.pi * Complex.I * ((k / M : ℕ) : ℂ) +
          2 * Real.pi * Complex.I * ((k % M : ℕ) : ℂ) / (M : ℂ)) := (Complex.exp_add _ _).symm
    _ = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) := by
          congr 1
          rw [hdm]
          field_simp [hM0]

/-- Unit-norm bound on `geomTupleExpect` specialised from `norm_geomTupleExpect_le`. -/
theorem geomTupleExpect_norm_le_one (k : ℕ) (G : List ℕ → ℂ)
    (hG : ∀ l, l.length = k → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ 1) :
    ‖geomTupleExpect k G‖ ≤ 1 :=
  norm_geomTupleExpect_le k 1 (by norm_num) G hG

/-! ## 2. Odd-`c` Valuation-Cylinder Periodicity & Exact Cardinality -/

/-- Exact mod-`2^(sum + 1)` periodicity of `syrHalvingTupleC c k`. -/
theorem syrHalvingTupleC_cylinder_periodic (c k r q : ℕ) (hr : 1 ≤ r) :
    syrHalvingTupleC c k (2 ^ ((syrHalvingTupleC c k r).sum + 1) * q + r) =
      syrHalvingTupleC c k r := by
  set as := syrHalvingTupleC c k r
  have hlen : as.length = k := syrHalvingTupleC_length c k r
  have hmod : (2 ^ (as.sum + 1) * q + r) % 2 ^ (as.sum + 1) = r % 2 ^ (as.sum + 1) := by
    simp [Nat.add_mod, Nat.mul_mod_right]
  have hiff := syrHalvingTupleC_iff_of_mod_eq (c := c) as (by omega) hr hmod
  rw [hlen] at hiff
  exact hiff.mpr rfl

/-- Exact cardinality of an odd-`c` Syracuse valuation cylinder in `[0, 2^(K + 1))`. -/
theorem card_syrHalvingTupleC_cylinder_eq_two_pow {c : ℕ} (hc_odd : c % 2 = 1)
    (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) (K : ℕ) (hK : as.sum ≤ K) :
    ((Finset.range (2 ^ (K + 1))).filter
      (fun n => n % 2 = 1 ∧ syrHalvingTupleC c as.length n = as)).card = 2 ^ (K - as.sum) := by
  obtain ⟨r₀, ⟨hr₀_lt, hr₀_odd, hr₀_tup⟩, hr₀_uniq⟩ :=
    exists_unique_syracuse_cylinder_odd_c hc_odd as has
  set S : Finset ℕ := (Finset.range (2 ^ (K + 1))).filter
    (fun n => n % 2 = 1 ∧ syrHalvingTupleC c as.length n = as)
  let f : ℕ → ℕ := fun q => 2 ^ (as.sum + 1) * q + r₀
  have hpow_split : 2 ^ (K + 1) = 2 ^ (as.sum + 1) * 2 ^ (K - as.sum) := by
    rw [← pow_add, show as.sum + 1 + (K - as.sum) = K + 1 by omega]
  have hsum_r₀ : (syrHalvingTupleC c as.length r₀).sum = as.sum := by
    rw [hr₀_tup]
  have hf_mem : ∀ q ∈ Finset.range (2 ^ (K - as.sum)), f q ∈ S := by
    intro q hq
    have hq_lt : q < 2 ^ (K - as.sum) := Finset.mem_range.mp hq
    have hfq_lt : f q < 2 ^ (K + 1) := by
      dsimp [f]
      rw [hpow_split]
      calc 2 ^ (as.sum + 1) * q + r₀
          < 2 ^ (as.sum + 1) * q + 2 ^ (as.sum + 1) := by omega
        _ = 2 ^ (as.sum + 1) * (q + 1) := by ring
        _ ≤ 2 ^ (as.sum + 1) * 2 ^ (K - as.sum) := Nat.mul_le_mul_left _ hq_lt
    have hfq_odd : f q % 2 = 1 := by
      dsimp [f]
      have h2div : 2 ∣ 2 ^ (as.sum + 1) := dvd_pow_self 2 (by omega)
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h2div, zero_mul,
        Nat.zero_mod, zero_add, Nat.mod_mod, hr₀_odd]
    have hfq_tup : syrHalvingTupleC c as.length (f q) = as := by
      dsimp [f]
      have hper := syrHalvingTupleC_cylinder_periodic c as.length r₀ q (by omega)
      rw [hsum_r₀] at hper
      rw [hper, hr₀_tup]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfq_lt, hfq_odd, hfq_tup⟩
  have hf_inj : ∀ q₁ ∈ Finset.range (2 ^ (K - as.sum)), ∀ q₂ ∈ Finset.range (2 ^ (K - as.sum)),
      f q₁ = f q₂ → q₁ = q₂ := by
    intro q₁ _ q₂ _ h
    dsimp [f] at h
    exact Nat.mul_left_cancel (Nat.pow_pos (by decide)) (Nat.add_right_cancel h)
  have hf_surj : ∀ n ∈ S, ∃ q ∈ Finset.range (2 ^ (K - as.sum)), f q = n := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_rng, hn_odd, hn_tup⟩
    have hn_lt : n < 2 ^ (K + 1) := Finset.mem_range.mp hn_rng
    set q : ℕ := n / 2 ^ (as.sum + 1)
    set r : ℕ := n % 2 ^ (as.sum + 1)
    have hr_lt : r < 2 ^ (as.sum + 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hr_odd : r % 2 = 1 := by
      have h2div : 2 ∣ 2 ^ (as.sum + 1) := dvd_pow_self 2 (by omega)
      rw [show r % 2 = n % 2 from Nat.mod_mod_of_dvd _ h2div, hn_odd]
    have hr_tup : syrHalvingTupleC c as.length r = as := by
      have hmod_nr : n % 2 ^ (as.sum + 1) = r % 2 ^ (as.sum + 1) := by
        simp [r, Nat.mod_eq_of_lt hr_lt]
      exact (syrHalvingTupleC_iff_of_mod_eq (c := c) as (by omega) (by omega) hmod_nr).mp hn_tup
    have hr_eq : r = r₀ := hr₀_uniq r ⟨hr_lt, hr_odd, hr_tup⟩
    have hq_lt : q < 2 ^ (K - as.sum) := by
      rw [hpow_split] at hn_lt
      exact Nat.div_lt_of_lt_mul hn_lt
    refine ⟨q, Finset.mem_range.mpr hq_lt, ?_⟩
    dsimp [f]
    rw [← hr_eq]
    exact Nat.div_add_mod n (2 ^ (as.sum + 1))
  calc S.card
      = (Finset.image f (Finset.range (2 ^ (K - as.sum)))).card := by
          congr 1; ext n; constructor
          · intro hn; obtain ⟨q, hq, hfq⟩ := hf_surj n hn; exact Finset.mem_image.mpr ⟨q, hq, hfq⟩
          · intro hn; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn; exact hf_mem q hq
    _ = (Finset.range (2 ^ (K - as.sum))).card := Finset.card_image_of_injOn hf_inj
    _ = 2 ^ (K - as.sum) := Finset.card_range _

/-! ## 3. Exact `ZMod (3^n)` Odd-`c` Offset Congruence & `c = 3` Collapse -/

/-- Exact ring-homomorphism compatibility for `syracIterOffsetC`. -/
theorem map_syracIterOffsetC {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c h : R) (l : List ℕ) :
    f (syracIterOffsetC c h l) = syracIterOffsetC (f c) (f h) l := by
  rw [syracIterOffsetC_eq_mul, syracIterOffsetC_eq_mul, map_mul, map_syracIterOffset]

/-- Exact congruence `((syrOddStepC c)^[n] x : ZMod (3 ^ n)) = syracIterOffsetC c (halfMod3Pow n) (syrHalvingTupleC c n x).reverse`. -/
theorem syrOddStepC_zmod_three_pow (c n x : ℕ) (hx : 1 ≤ x) :
    (((syrOddStepC c)^[n] x : ℕ) : ZMod (3 ^ n)) =
      syracIterOffsetC (c : ZMod (3 ^ n)) (halfMod3Pow n) (syrHalvingTupleC c n x).reverse := by
  induction n generalizing x with
  | zero =>
    change (((syrOddStepC c)^[0] x : ℕ) : ZMod 1) =
      syracIterOffsetC (c : ZMod 1) (halfMod3Pow 0) (syrHalvingTupleC c 0 x).reverse
    exact Subsingleton.elim _ _
  | succ k ih =>
    have hsucc : (syrOddStepC c)^[k + 1] x = syrOddStepC c ((syrOddStepC c)^[k] x) :=
      Function.iterate_succ_apply' (syrOddStepC c) k x
    have hk_pos : 1 ≤ (syrOddStepC c)^[k] x := syrOddStepC_iter_pos hx
    have hfac : 2 ^ v2 (3 * (syrOddStepC c)^[k] x + c) * (syrOddStepC c)^[k + 1] x =
        3 * (syrOddStepC c)^[k] x + c := by
      rw [hsucc]
      exact two_pow_v2_mul_syrOddStepC hk_pos
    have htup : (syrHalvingTupleC c (k + 1) x).reverse =
        v2 (3 * (syrOddStepC c)^[k] x + c) :: (syrHalvingTupleC c k x).reverse := by
      rw [syrHalvingTupleC_snoc, List.reverse_append]
      rfl
    let φ : ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k) := projMod3Pow (k + 1) k (Nat.le_succ k)
    have hφ_half : φ (halfMod3Pow (k + 1)) = halfMod3Pow k :=
      projMod3Pow_halfMod3Pow (k + 1) k (Nat.le_succ k)
    have h3_cong : ((3 * (syrOddStepC c)^[k] x : ℕ) : ZMod (3 ^ (k + 1))) =
        3 * syracIterOffsetC (c : ZMod (3 ^ (k + 1))) (halfMod3Pow (k + 1))
          (syrHalvingTupleC c k x).reverse := by
      set lhsZ : ZMod (3 ^ (k + 1)) := ((syrOddStepC c)^[k] x : ZMod (3 ^ (k + 1)))
      set rhsZ : ZMod (3 ^ (k + 1)) :=
        syracIterOffsetC (c : ZMod (3 ^ (k + 1))) (halfMod3Pow (k + 1))
          (syrHalvingTupleC c k x).reverse
      have hdiff_mod : φ (lhsZ - rhsZ) = 0 := by
        rw [map_sub, show φ lhsZ = (((syrOddStepC c)^[k] x : ℕ) : ZMod (3 ^ k)) from
            map_natCast φ _,
          map_syracIterOffsetC, map_natCast, hφ_half, ih x hx, sub_self]
      have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
      have hdvd_diff : ((3 ^ k : ℕ) : ℤ) ∣ (lhsZ.val : ℤ) - (rhsZ.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have h1 : φ (lhsZ.val : ZMod (3 ^ (k + 1))) = (lhsZ.val : ZMod (3 ^ k)) :=
          map_natCast φ _
        have h2 : φ (rhsZ.val : ZMod (3 ^ (k + 1))) = (rhsZ.val : ZMod (3 ^ k)) :=
          map_natCast φ _
        rw [ZMod.natCast_zmod_val] at h1 h2
        rw [← h1, ← h2, ← map_sub]
        exact hdiff_mod
      obtain ⟨q, hq⟩ := hdvd_diff
      have hmul3 : ((3 ^ (k + 1) : ℕ) : ℤ) ∣ 3 * (lhsZ.val : ℤ) - 3 * (rhsZ.val : ℤ) := by
        refine ⟨q, ?_⟩
        calc 3 * (lhsZ.val : ℤ) - 3 * (rhsZ.val : ℤ)
            = 3 * ((lhsZ.val : ℤ) - (rhsZ.val : ℤ)) := by ring
          _ = 3 * (((3 ^ k : ℕ) : ℤ) * q) := by rw [hq]
          _ = ((3 ^ (k + 1) : ℕ) : ℤ) * q := by rw [pow_succ']; push_cast; ring
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ (k + 1))).mpr hmul3
      push_cast at hz
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
      simpa [lhsZ, rhsZ, Nat.cast_mul] using sub_eq_zero.mp hz
    have hfac_z : (2 : ZMod (3 ^ (k + 1))) ^ v2 (3 * (syrOddStepC c)^[k] x + c) *
        (((syrOddStepC c)^[k + 1] x : ℕ) : ZMod (3 ^ (k + 1))) =
        3 * syracIterOffsetC (c : ZMod (3 ^ (k + 1))) (halfMod3Pow (k + 1))
          (syrHalvingTupleC c k x).reverse + (c : ZMod (3 ^ (k + 1))) := by
      have hcast_fac : ((2 ^ v2 (3 * (syrOddStepC c)^[k] x + c) *
          (syrOddStepC c)^[k + 1] x : ℕ) : ZMod (3 ^ (k + 1))) =
          ((3 * (syrOddStepC c)^[k] x + c : ℕ) : ZMod (3 ^ (k + 1))) :=
        congrArg Nat.cast hfac
      push_cast at hcast_fac
      rw [hcast_fac, ← show ((3 * (syrOddStepC c)^[k] x : ℕ) : ZMod (3 ^ (k + 1))) =
        3 * (((syrOddStepC c)^[k] x : ℕ) : ZMod (3 ^ (k + 1))) from Nat.cast_mul 3 _, ← h3_cong]
    rw [htup, syracIterOffsetC]
    have hinv : (halfMod3Pow (k + 1)) ^ v2 (3 * (syrOddStepC c)^[k] x + c) *
        (2 : ZMod (3 ^ (k + 1))) ^ v2 (3 * (syrOddStepC c)^[k] x + c) = 1 := by
      rw [← mul_pow, mul_comm (halfMod3Pow (k + 1)) 2, two_mul_halfMod3Pow, one_pow]
    calc (((syrOddStepC c)^[k + 1] x : ℕ) : ZMod (3 ^ (k + 1)))
        = ((halfMod3Pow (k + 1)) ^ v2 (3 * (syrOddStepC c)^[k] x + c) *
            (2 : ZMod (3 ^ (k + 1))) ^ v2 (3 * (syrOddStepC c)^[k] x + c)) *
            (((syrOddStepC c)^[k + 1] x : ℕ) : ZMod (3 ^ (k + 1))) := by rw [hinv, one_mul]
      _ = (halfMod3Pow (k + 1)) ^ v2 (3 * (syrOddStepC c)^[k] x + c) *
            ((2 : ZMod (3 ^ (k + 1))) ^ v2 (3 * (syrOddStepC c)^[k] x + c) *
              (((syrOddStepC c)^[k + 1] x : ℕ) : ZMod (3 ^ (k + 1)))) := mul_assoc _ _ _
      _ = (halfMod3Pow (k + 1)) ^ v2 (3 * (syrOddStepC c)^[k] x + c) *
            ((c : ZMod (3 ^ (k + 1))) + 3 * syracIterOffsetC (c : ZMod (3 ^ (k + 1)))
              (halfMod3Pow (k + 1)) (syrHalvingTupleC c k x).reverse) := by
            rw [hfac_z]; ring

/-- For `c = 3`, every positive Syracuse iterate is divisible by `3`, illustrating why `3 ∤ c`
is required for primitive `ZMod (3 ^ n)` equidistribution. -/
theorem syrOddStepC_three_dvd_collapse {n x : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) :
    3 ∣ (syrOddStepC 3)^[n] x := by
  cases n with
  | zero => omega
  | succ k =>
    have hsucc : (syrOddStepC 3)^[k + 1] x = syrOddStepC 3 ((syrOddStepC 3)^[k] x) :=
      Function.iterate_succ_apply' (syrOddStepC 3) k x
    have hk_pos : 1 ≤ (syrOddStepC 3)^[k] x := syrOddStepC_iter_pos hx
    have hfac := two_pow_v2_mul_syrOddStepC (c := 3) hk_pos
    rw [← hsucc] at hfac
    have h3dvd : 3 ∣ 2 ^ v2 (3 * (syrOddStepC 3)^[k] x + 3) * (syrOddStepC 3)^[k + 1] x := by
      rw [hfac]; exact ⟨(syrOddStepC 3)^[k] x + 1, by ring⟩
    have hcop : Nat.Coprime 3 (2 ^ v2 (3 * (syrOddStepC 3)^[k] x + 3)) :=
      (by decide : Nat.Coprime 3 2).pow_right _
    exact hcop.dvd_of_dvd_mul_left h3dvd

/-! ## 4. Non-Vacuity Witnesses (`c = 1`, `3x + 5` Trap Cycles, & `c = 3` Collapse) -/

/-- Non-vacuity witness confirming `c = 1` agreement, `3x + 5` finite trap cycles (`1 ↦ 1`,
`19 ↦ 31 ↦ 49 ↦ 19`, `23 ↦ 37 ↦ 29 ↦ 23`), exact cylinder cardinality at `c = 5, as = [1, 2], K = 4`,
and `c = 3` divisibility collapse (`3 ∣ (syrOddStepC 3)^[1] 1`). -/
theorem syracuse_cylinders_five_trap_and_c3_witness :
    (syrOddStepC 1 1 = 1 ∧ syrOddStepC 5 1 = 1) ∧
    (syrOddStepC 5 19 = 31 ∧ syrOddStepC 5 31 = 49 ∧ syrOddStepC 5 49 = 19) ∧
    (syrOddStepC 5 23 = 37 ∧ syrOddStepC 5 37 = 29 ∧ syrOddStepC 5 29 = 23) ∧
    ((Finset.range (2 ^ 5)).filter
      (fun n => n % 2 = 1 ∧ syrHalvingTupleC 5 2 n = [1, 2])).card = 2 ∧
    (3 ∣ (syrOddStepC 3)^[1] 1 ∧ ¬ 3 ∣ (syrOddStepC 5)^[1] 19) := by
  have h1 : syrOddStepC 1 1 = 1 := by
    have := two_pow_v2_mul_syrOddStepC (c := 1) (x := 1) le_rfl
    have hv : v2 (3 * 1 + 1) = 2 := by
      have := v2_pow_two_mul_odd 2 1 (by decide)
      simpa using this
    rw [hv] at this; omega
  have h5_1 : syrOddStepC 5 1 = 1 := by
    have := two_pow_v2_mul_syrOddStepC (c := 5) (x := 1) le_rfl
    have hv : v2 (3 * 1 + 5) = 3 := by
      have := v2_pow_two_mul_odd 3 1 (by decide)
      simpa using this
    rw [hv] at this; omega
  have h5_19 : syrOddStepC 5 19 = 31 := by
    have := two_pow_v2_mul_syrOddStepC (c := 5) (x := 19) (by omega)
    have hv : v2 (3 * 19 + 5) = 1 := by
      have := v2_pow_two_mul_odd 1 31 (by decide)
      simpa using this
    rw [hv] at this; omega
  have h5_31 : syrOddStepC 5 31 = 49 := by
    have := two_pow_v2_mul_syrOddStepC (c := 5) (x := 31) (by omega)
    have hv : v2 (3 * 31 + 5) = 1 := by
      have := v2_pow_two_mul_odd 1 49 (by decide)
      simpa using this
    rw [hv] at this; omega
  have h5_49 : syrOddStepC 5 49 = 19 := by
    have := two_pow_v2_mul_syrOddStepC (c := 5) (x := 49) (by omega)
    have hv : v2 (3 * 49 + 5) = 3 := by
      have := v2_pow_two_mul_odd 3 19 (by decide)
      simpa using this
    rw [hv] at this; omega
  have h5_23 : syrOddStepC 5 23 = 37 := by
    have := two_pow_v2_mul_syrOddStepC (c := 5) (x := 23) (by omega)
    have hv : v2 (3 * 23 + 5) = 1 := by
      have := v2_pow_two_mul_odd 1 37 (by decide)
      simpa using this
    rw [hv] at this; omega
  have h5_37 : syrOddStepC 5 37 = 29 := by
    have := two_pow_v2_mul_syrOddStepC (c := 5) (x := 37) (by omega)
    have hv : v2 (3 * 37 + 5) = 2 := by
      have := v2_pow_two_mul_odd 2 29 (by decide)
      simpa using this
    rw [hv] at this; omega
  have h5_29 : syrOddStepC 5 29 = 23 := by
    have := two_pow_v2_mul_syrOddStepC (c := 5) (x := 29) (by omega)
    have hv : v2 (3 * 29 + 5) = 2 := by
      have := v2_pow_two_mul_odd 2 23 (by decide)
      simpa using this
    rw [hv] at this; omega
  have hcard : ((Finset.range (2 ^ 5)).filter
      (fun n => n % 2 = 1 ∧ syrHalvingTupleC 5 2 n = [1, 2])).card = 2 := by
    have := card_syrHalvingTupleC_cylinder_eq_two_pow (c := 5) (by decide) [1, 2]
      (by intro a ha; simp at ha; omega) 4 (by decide)
    simpa using this
  have h3c : 3 ∣ (syrOddStepC 3)^[1] 1 := syrOddStepC_three_dvd_collapse le_rfl le_rfl
  have h5_ndvd : ¬ 3 ∣ (syrOddStepC 5)^[1] 19 := by
    simp only [Function.iterate_one, h5_19]
    decide
  exact ⟨⟨h1, h5_1⟩, ⟨h5_19, h5_31, h5_49⟩, ⟨h5_23, h5_37, h5_29⟩, hcard, ⟨h3c, h5_ndvd⟩⟩

/-- **PT `#283` (`odd_c_syracuse_valuation_cylinders_core`):**
Bundles the odd-`c` valuation-cylinder periodicity and exact `2^(K - sum)` cardinality, exact
`ZMod (3 ^ n)` offset congruence via `syracIterOffsetC`, `c = 3` divisibility collapse, and
`3x + 5` trap-cycle non-vacuity witnesses. -/
theorem odd_c_syracuse_valuation_cylinders_core :
    (∀ {c : ℕ}, c % 2 = 1 → ∀ (as : List ℕ), (∀ a ∈ as, 1 ≤ a) → ∀ K : ℕ, as.sum ≤ K →
      ((Finset.range (2 ^ (K + 1))).filter
        (fun n => n % 2 = 1 ∧ syrHalvingTupleC c as.length n = as)).card = 2 ^ (K - as.sum)) ∧
    (∀ (c n x : ℕ), 1 ≤ x →
      (((syrOddStepC c)^[n] x : ℕ) : ZMod (3 ^ n)) =
        syracIterOffsetC (c : ZMod (3 ^ n)) (halfMod3Pow n) (syrHalvingTupleC c n x).reverse) ∧
    (∀ (n x : ℕ), 1 ≤ n → 1 ≤ x → 3 ∣ (syrOddStepC 3)^[n] x) ∧
    (syrOddStepC 5 19 = 31 ∧ syrOddStepC 5 31 = 49 ∧ syrOddStepC 5 49 = 19) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hc as has K hK => card_syrHalvingTupleC_cylinder_eq_two_pow hc as has K hK,
   syrOddStepC_zmod_three_pow,
   fun _ _ hn hx => syrOddStepC_three_dvd_collapse hn hx,
   syracuse_cylinders_five_trap_and_c3_witness.2.1,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSyracuseValuationCylindersCore

/- APAF Bioinformatics | OddCSyracuseValuationCylindersCore.lean | Approved | 2026-12-26 -/
