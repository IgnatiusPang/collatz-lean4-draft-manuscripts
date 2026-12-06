/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import CollatzAnalytic.NoChristoffelCycles
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.CycleWordFoundations

/-!
# Campaign 12 Track 12A Part 1: Closed-Form Christoffel Congruence Modulo `2^S - 3^A`

Using the Stern-Brocot parent Bezout identity `S * A_r = r * A + 1` for coprime `(A, S)`
(`1 ≤ A < S`) and the cyclic shift recurrence `w^(c+1) = σ^r(w^(c))`, collapses the
`A`-term Christoffel numerator `christoffelC A S c` modulo `D = 2^S - 3^A` to a single
`{2, 3}`-monomial:
- `stern_brocot_parent_bezout_and_power_bound`: `S * A_r = r * A + 1`, prefix `onesTotal = A_r`,
  `2^(S - r) * 3^A_r < 2^(S + 1)`, and `IsCoprime (3^A_r - 2^r) (2^S - 3^A)` in `ℤ`;
- `christoffelC_general_shift_add_monomial`: general shift difference `c -> c + 1` (`c ≤ S - 2`)
  and cyclic shift equivalence `w^(c + 1) = σ^r(w^(c))`;
- `christoffelC_closed_form_monomial_mod_cycleDen`: exact closed-form congruence
  `(3^A_r - 2^r) * christoffelC A S c ≡ 3^(A - 1 - j*) * 2^(r + mechPos A S c j*) [ZMOD D]`.
-/

namespace CollatzAnalytic.ChristoffelClosedFormModD

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleWordFoundations

/-! ## 1. Prefix Ones Count, Bezout Parent Identity, & Smooth Coprimality -/

lemma onesTotal_mod_eq_div (A S : ℕ) (_hA : 1 ≤ A) (hAS : A < S) :
    ∀ (t b : ℕ), b < S →
      onesTotal t (fun k => decide (S ≤ (k * A + b) % S + A)) = (t * A + b) / S := by
  intro t b hb
  induction t with
  | zero =>
    simp [onesTotal, Nat.div_eq_of_lt hb]
  | succ t ih =>
    rw [onesTotal_succ, ih]
    set Q := (t * A + b) / S
    set rem := (t * A + b) % S
    have hdm : t * A + b = S * Q + rem := (Nat.div_add_mod (t * A + b) S).symm
    have hrem_lt : rem < S := Nat.mod_lt _ (by omega)
    have hsucc_eq : (t + 1) * A + b = S * Q + (rem + A) := by
      calc (t + 1) * A + b = (t * A + b) + A := by ring
        _ = S * Q + (rem + A) := by omega
    have hdiv_add : ((t + 1) * A + b) / S = Q + (rem + A) / S := by
      rw [hsucc_eq, Nat.mul_add_div (by omega : 0 < S)]
    rw [hdiv_add]
    by_cases hle : S ≤ rem + A
    · have hdiv1 : (rem + A) / S = 1 := Nat.div_eq_of_lt_le (by simpa using hle) (by omega)
      simp [hle, hdiv1]
    · have hdiv0 : (rem + A) / S = 0 := Nat.div_eq_of_lt (by omega)
      simp [hle, hdiv0]

private lemma onesTotal_mech_prefix (A S c r : ℕ) (hA : 1 ≤ A) (hAS : A < S)
    (hc : c ≤ S - 2) (hr : r ≤ S) (hrm : (r * A) % S = S - 1) :
    let A_r := (r * A + 1) / S
    onesTotal r (fun k => decide (isMechOne A S c (k % S))) = A_r := by
  intro A_r
  have hc_lt : c < S := by omega
  have hcongr : ∀ k < r, decide (isMechOne A S c (k % S)) =
      decide (S ≤ (k * A + (S - 1 - c)) % S + A) := by
    intro k hk
    have hkS : k < S := lt_of_lt_of_le hk hr
    rw [Nat.mod_eq_of_lt hkS, decide_eq_decide]
    exact isMechOne_iff_mod hA hAS.le hc_lt hkS
  rw [onesTotal_congr hcongr, onesTotal_mod_eq_div A S hA hAS r (S - 1 - c) (by omega)]
  have hdm : S * ((r * A) / S) + (r * A) % S = r * A := Nat.div_add_mod (r * A) S
  rw [hrm] at hdm
  have hSAr : S * A_r = r * A + 1 := by
    have hsum : r * A + 1 = S * ((r * A) / S + 1) := by rw [mul_add, mul_one]; omega
    have hdiv : A_r = (r * A) / S + 1 := by
      dsimp only [A_r]
      rw [hsum, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv, hsum]
  have hsplit : r * A + (S - 1 - c) = S * A_r + (S - 2 - c) := by
    rw [hSAr]
    omega
  rw [hsplit, Nat.mul_add_div (by omega : 0 < S), Nat.div_eq_of_lt (by omega), add_zero]

/-- **Principal Declaration 1 (`stern_brocot_parent_bezout_and_power_bound`):**
For coprime `1 ≤ A < S`, produces the shift step `r < S` (`(r * A) % S = S - 1`) and numerator
`A_r = (r * A + 1) / S` satisfying Bezout's identity `S * A_r = r * A + 1`, exact prefix count
`onesTotal r w^(c) = A_r` (`c ≤ S - 2`), sub-Archimedean bound `2^(S - r) * 3^A_r < 2^(S + 1)`,
and `IsCoprime ((3 : ℤ)^A_r - 2^r) ((2 : ℤ)^S - 3^A)` whenever `3^A < 2^S`. -/
theorem stern_brocot_parent_bezout_and_power_bound (A S : ℕ) (hA : 1 ≤ A) (hAS : A < S)
    (hcop : Nat.Coprime A S) :
    ∃ r < S, (r * A) % S = S - 1 ∧
      let A_r := (r * A + 1) / S
      S * A_r = r * A + 1 ∧
      1 ≤ r ∧
      1 ≤ A_r ∧
      A_r ≤ A ∧
      (∀ c ≤ S - 2, onesTotal r (fun k => decide (isMechOne A S c (k % S))) = A_r) ∧
      (3 ^ A < 2 ^ S →
        2 ^ (S - r) * 3 ^ A_r < 2 ^ (S + 1) ∧
        IsCoprime ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) ((2 : ℤ) ^ S - (3 : ℤ) ^ A)) := by
  have hS1 : 1 ≤ S := by omega
  obtain ⟨r, hr_mem, hr_mod, _⟩ := exists_unique_carry_index hS1 hcop.symm
  have hr_lt : r < S := Finset.mem_range.mp hr_mem
  refine ⟨r, hr_lt, hr_mod, ?_⟩
  intro A_r
  have hdm : S * ((r * A) / S) + (r * A) % S = r * A := Nat.div_add_mod (r * A) S
  rw [hr_mod] at hdm
  have hSAr : S * A_r = r * A + 1 := by
    have hsum : r * A + 1 = S * ((r * A) / S + 1) := by rw [mul_add, mul_one]; omega
    have hdiv : A_r = (r * A) / S + 1 := by
      dsimp only [A_r]
      rw [hsum, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv, hsum]
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hz : r = 0 := by omega
    subst hz
    simp only [zero_mul, Nat.zero_mod] at hr_mod
    omega
  have hAr_pos : 1 ≤ A_r := by
    have : 0 < S * A_r := by omega
    exact Nat.pos_of_mul_pos_left this
  have hAr_le : A_r ≤ A := by
    have hlt : S * A_r ≤ S * A := by nlinarith
    exact Nat.le_of_mul_le_mul_left hlt (by omega)
  refine ⟨hSAr, hr_pos, hAr_pos, hAr_le,
    fun c hc => onesTotal_mech_prefix A S c r hA hAS hc hr_lt.le hr_mod, ?_⟩
  intro hlt
  constructor
  · have hpow_lt : (2 ^ (S - r) * 3 ^ A_r) ^ S < (2 ^ (S + 1)) ^ S := by
      have h3S : 3 < 2 ^ S := by
        calc 3 < 2 ^ 2 := by decide
          _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
      have h3r : (3 ^ A) ^ r < (2 ^ S) ^ r := Nat.pow_lt_pow_left hlt (by omega : r ≠ 0)
      have hmul_3r : (3 ^ A) ^ r * 3 < (2 ^ S) ^ r * 2 ^ S :=
        mul_lt_mul' (Nat.le_of_lt h3r) h3S (by positivity) (by positivity)
      have h3SAr : (3 ^ A_r) ^ S = (3 ^ A) ^ r * 3 := by
        rw [← pow_mul, ← pow_mul, mul_comm A_r S, hSAr, mul_comm r A, pow_succ]
      have hlhs : (2 ^ (S - r) * 3 ^ A_r) ^ S = 2 ^ (S * (S - r)) * ((3 ^ A) ^ r * 3) := by
        rw [mul_pow, ← pow_mul, mul_comm (S - r) S, h3SAr]
      have hrhs : (2 ^ (S + 1)) ^ S = 2 ^ (S * (S - r)) * ((2 ^ S) ^ r * 2 ^ S) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        have hS_sub : (S - r) + r = S := Nat.sub_add_cancel hr_lt.le
        calc (S + 1) * S = S * S + S := by ring
          _ = S * ((S - r) + r) + S := by rw [hS_sub]
          _ = S * (S - r) + (S * r + S) := by ring
      rw [hlhs, hrhs]
      exact (Nat.mul_lt_mul_left (by positivity)).mpr hmul_3r
    by_contra hge
    have hle := Nat.not_lt.mp hge
    have hpow_ge : (2 ^ (S + 1)) ^ S ≤ (2 ^ (S - r) * 3 ^ A_r) ^ S := Nat.pow_le_pow_left hle S
    omega
  · rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨p, hp, hdvd_gcd⟩ := Nat.exists_prime_and_dvd hgcd
    have hdvd1 : (p : ℤ) ∣ (3 : ℤ) ^ A_r - (2 : ℤ) ^ r :=
      Int.natCast_dvd.mpr (dvd_trans hdvd_gcd (Nat.gcd_dvd_left _ _))
    have hdvd2 : (p : ℤ) ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ A :=
      Int.natCast_dvd.mpr (dvd_trans hdvd_gcd (Nat.gcd_dvd_right _ _))
    have : Fact p.Prime := ⟨hp⟩
    have hz1 : ((3 : ZMod p) ^ A_r - (2 : ZMod p) ^ r) = 0 := by
      have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) p).mpr hdvd1
      simpa using hcast
    have hz2 : ((2 : ZMod p) ^ S - (3 : ZMod p) ^ A) = 0 := by
      have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ S - (3 : ℤ) ^ A) p).mpr hdvd2
      simpa using hcast
    have heq1 : (3 : ZMod p) ^ A_r = (2 : ZMod p) ^ r := sub_eq_zero.mp hz1
    have heq2 : (2 : ZMod p) ^ S = (3 : ZMod p) ^ A := sub_eq_zero.mp hz2
    have hpow_mod : (2 : ZMod p) ^ (S * A_r) = (2 : ZMod p) ^ (r * A) := by
      calc (2 : ZMod p) ^ (S * A_r) = ((2 : ZMod p) ^ S) ^ A_r := pow_mul _ _ _
        _ = ((3 : ZMod p) ^ A) ^ A_r := by rw [heq2]
        _ = (3 : ZMod p) ^ (A * A_r) := (pow_mul _ _ _).symm
        _ = (3 : ZMod p) ^ (A_r * A) := by rw [mul_comm A A_r]
        _ = ((3 : ZMod p) ^ A_r) ^ A := pow_mul _ _ _
        _ = ((2 : ZMod p) ^ r) ^ A := by rw [heq1]
        _ = (2 : ZMod p) ^ (r * A) := (pow_mul _ _ _).symm
    rw [hSAr, pow_succ] at hpow_mod
    have hzero_pow : (2 : ZMod p) ^ (r * A) = 0 := by
      calc (2 : ZMod p) ^ (r * A)
          = (2 : ZMod p) ^ (r * A) * 2 - (2 : ZMod p) ^ (r * A) := by ring
        _ = 0 := sub_eq_zero.mpr hpow_mod
    have h2zero : (2 : ZMod p) = 0 := by
      have hrA_nz : r * A ≠ 0 := by positivity
      simpa [hrA_nz] using hzero_pow
    have hp2_dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    have hp_eq2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp2_dvd |>.resolve_left hp.ne_one
    subst hp_eq2
    have hodd : (2 ^ S - 3 ^ A) % 2 = 1 := two_pow_sub_three_pow_odd (by omega) hlt
    have hdvd2_nat : (2 : ℤ) ∣ ((2 ^ S - 3 ^ A : ℕ) : ℤ) := by
      have hsub_cast : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
        zify [hlt.le]
      rw [hsub_cast]
      exact hdvd2
    have h2dvd_nat : 2 ∣ 2 ^ S - 3 ^ A := Int.natCast_dvd_natCast.mp hdvd2_nat
    omega

/-! ## 2. General Adjacent Shift (`c -> c + 1`) & `wordC` Bridge -/

private lemma exists_unique_carry_index_shift (A S c : ℕ) (hA : 1 ≤ A) (hcop : Nat.Coprime A S) :
    ∃ jStar < A,
      (jStar * S + c) % A = A - 1 ∧
      ∀ j < A, (j * S + c) % A = A - 1 → j = jStar := by
  let f : ℕ → ℕ := fun j => (j * S + c) % A
  have hf_inj : Set.InjOn f (Finset.range A) := by
    intro j₁ hj₁ j₂ hj₂ h_eq
    simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
    have h1 : (j₁ * S + c) ≡ (j₂ * S + c) [MOD A] := h_eq
    have h2 : j₁ * S ≡ j₂ * S [MOD A] := Nat.ModEq.add_right_cancel' c h1
    have h3 : j₁ ≡ j₂ [MOD A] := Nat.ModEq.cancel_right_of_coprime hcop h2
    rw [Nat.ModEq, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at h3
    exact h3
  have hf_maps : (Finset.range A).image f ⊆ Finset.range A := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hf_surj : (Finset.range A).image f = Finset.range A :=
    Finset.eq_of_subset_of_card_le hf_maps (by rw [Finset.card_image_of_injOn hf_inj])
  have h_mem : A - 1 ∈ (Finset.range A).image f := by
    rw [hf_surj]; exact Finset.mem_range.mpr (by omega)
  rcases Finset.mem_image.mp h_mem with ⟨jStar, hjStar_mem, hjStar_eq⟩
  exact ⟨jStar, Finset.mem_range.mp hjStar_mem, hjStar_eq,
    fun j hj h_eq => hf_inj (Finset.mem_range.mpr hj) hjStar_mem (h_eq.trans hjStar_eq.symm)⟩

/-- **Principal Declaration 2 (`christoffelC_general_shift_add_monomial`):**
Generalises the `c = 0 -> 1` single-monomial difference identity and cyclic shift equivalence
to arbitrary shifts `c ≤ S - 2` under `Nat.Coprime A S`. -/
theorem christoffelC_general_shift_add_monomial (A S c : ℕ) (hA : 1 ≤ A) (hAS : A < S)
    (hc : c ≤ S - 2) (hcop : Nat.Coprime A S) :
    (∃ jStar < A,
      (jStar * S + c) % A = A - 1 ∧
      christoffelC A S c + 3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar =
        christoffelC A S (c + 1)) ∧
    (∀ r < S, (r * A) % S = S - 1 →
      ∀ k < S, isMechOne A S (c + 1) k ↔ isMechOne A S c ((k + r) % S)) := by
  constructor
  · obtain ⟨jStar, hjStar_lt, hjStar_mod, hjStar_uniq⟩ :=
      exists_unique_carry_index_shift A S c hA hcop
    have hjStar_mem : jStar ∈ Finset.range A := Finset.mem_range.mpr hjStar_lt
    refine ⟨jStar, hjStar_lt, hjStar_mod, ?_⟩
    unfold christoffelC
    rw [← Finset.add_sum_erase _ _ hjStar_mem]
    symm
    rw [← Finset.add_sum_erase _ _ hjStar_mem]
    have h_rest_eq :
        (∑ j ∈ (Finset.range A).erase jStar, 3 ^ (A - 1 - j) * 2 ^ mechPos A S (c + 1) j) =
        (∑ j ∈ (Finset.range A).erase jStar, 3 ^ (A - 1 - j) * 2 ^ mechPos A S c j) := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hj_ne, hj_range⟩ := Finset.mem_erase.mp hj
      have h_not_max : (j * S + c) % A ≠ A - 1 :=
        fun h => hj_ne (hjStar_uniq j (Finset.mem_range.mp hj_range) h)
      have h_pos_eq : mechPos A S (c + 1) j = mechPos A S c j := by
        unfold mechPos
        rw [show j * S + (c + 1) = (j * S + c) + 1 by ring, succ_div_eq_ite hA]
        simp only [h_not_max, ↓reduceIte]
      rw [h_pos_eq]
    have h_star_pos : mechPos A S (c + 1) jStar = mechPos A S c jStar + 1 := by
      unfold mechPos
      rw [show jStar * S + (c + 1) = (jStar * S + c) + 1 by ring, succ_div_eq_ite hA]
      simp only [hjStar_mod, ↓reduceIte]
    rw [h_rest_eq, h_star_pos, pow_succ]
    ring
  · intro r hr hrm k hk
    rw [isMechOne_iff_mod hA hAS.le (by omega) hk,
        isMechOne_iff_mod hA hAS.le (by omega) (Nat.mod_lt _ (by omega))]
    have h_cong : ((k + r) % S * A + (S - 1 - c)) % S = (k * A + (S - 1 - (c + 1))) % S := by
      have h1 : ((k + r) % S * A + (S - 1 - c)) ≡ (k + r) * A + (S - 1 - c) [MOD S] :=
        ((Nat.mod_modEq (k + r) S).mul_right A).add_right (S - 1 - c)
      have h2 : (k + r) * A + (S - 1 - c) = k * A + (r * A + (S - 1 - c)) := by ring
      have h3 : k * A + (r * A + (S - 1 - c)) ≡
          k * A + ((r * A) % S + (S - 1 - c)) [MOD S] :=
        Nat.ModEq.add_left (k * A) ((Nat.mod_modEq (r * A) S).symm.add_right (S - 1 - c))
      rw [h1, h2, h3, hrm,
        show k * A + ((S - 1) + (S - 1 - c)) = (k * A + (S - 1 - (c + 1))) + S by omega,
        Nat.add_mod_right]
    rw [h_cong]

private lemma onesAfter_isMechOne_eq (A S c j : ℕ) (hA : 1 ≤ A) (hAS : A ≤ S) (hc : c < S)
    (hj : j < A) :
    onesAfter S (fun k => decide (isMechOne A S c (k % S))) (mechPos A S c j) = A - 1 - j := by
  have hmono := mechPos_strictMono hA hAS c
  have himg : (Finset.Ioo (mechPos A S c j) S).filter
        (fun i => decide (isMechOne A S c (i % S)) = true) =
      (Finset.Ico (j + 1) A).image (mechPos A S c) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hi_gt, hi_lt⟩, j', hj', hj'_eq⟩
      rw [Nat.mod_eq_of_lt hi_lt] at hj'_eq
      have hjj' : j < j' := by
        by_contra hge
        have := hmono.monotone (by omega : j' ≤ j)
        omega
      exact ⟨j', ⟨hjj', hj'⟩, hj'_eq⟩
    · rintro ⟨j', ⟨hj'1, hj'2⟩, rfl⟩
      have hj'_lt_S : mechPos A S c j' < S := mechPos_lt_S hA hc hj'2
      exact ⟨⟨hmono (by omega : j < j'), hj'_lt_S⟩,
        by rw [Nat.mod_eq_of_lt hj'_lt_S]; exact ⟨j', hj'2, rfl⟩⟩
  unfold onesAfter
  rw [himg, Finset.card_image_of_injective _ hmono.injective, Nat.card_Ico]
  omega

/-- Exact identity relating `wordC` of a mechanical parity word to `christoffelC A S c`. -/
theorem wordC_isMechOne_eq_christoffelC (A S c : ℕ) (hA : 1 ≤ A) (hAS : A ≤ S) (hc : c < S) :
    wordC S (fun k => decide (isMechOne A S c (k % S))) = christoffelC A S c := by
  unfold wordC christoffelC
  have hfilter : (∑ k ∈ Finset.range S,
        if decide (isMechOne A S c (k % S)) then
          3 ^ onesAfter S (fun i => decide (isMechOne A S c (i % S))) k * 2 ^ k
        else 0) =
      ∑ k ∈ (Finset.range S).filter (fun k => decide (isMechOne A S c (k % S)) = true),
        3 ^ onesAfter S (fun i => decide (isMechOne A S c (i % S))) k * 2 ^ k := by
    rw [Finset.sum_filter]
  rw [hfilter]
  have hmono := mechPos_strictMono hA hAS c
  have himg : (Finset.range S).filter (fun k => decide (isMechOne A S c (k % S)) = true) =
      (Finset.range A).image (mechPos A S c) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨hkS, j, hj, hjeq⟩
      rw [Nat.mod_eq_of_lt hkS] at hjeq
      exact ⟨j, hj, hjeq⟩
    · rintro ⟨j, hj, rfl⟩
      have hltS := mechPos_lt_S hA hc hj
      exact ⟨hltS, by rw [Nat.mod_eq_of_lt hltS]; exact ⟨j, hj, rfl⟩⟩
  rw [himg, Finset.sum_image (fun j₁ _ j₂ _ heq => hmono.injective heq)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [onesAfter_isMechOne_eq A S c j hA hAS hc (Finset.mem_range.mp hj)]

/-! ## 3. Closed-Form Single-Monomial Christoffel Congruence Modulo `2^S - 3^A` -/

/-- **Principal Declaration 3 (`christoffelC_closed_form_monomial_mod_cycleDen`):**
For every coprime `(A, S)` (`1 ≤ A < S`) and shift `c ≤ S - 2`, choosing `r < S` (`(r * A) % S = S - 1`,
`A_r = (r * A + 1) / S`) and unique carry index `jStar < A` (`(jStar * S + c) % A = A - 1`),
`(3^A_r - 2^r) * christoffelC A S c ≡ 3^(A - 1 - jStar) * 2^(r + mechPos A S c jStar) [ZMOD 2^S - 3^A]`. -/
theorem christoffelC_closed_form_monomial_mod_cycleDen (A S c r jStar : ℕ)
    (hA : 1 ≤ A) (hAS : A < S) (hc : c ≤ S - 2) (hcop : Nat.Coprime A S)
    (hr : r < S) (hrm : (r * A) % S = S - 1)
    (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1) :
    let A_r := (r * A + 1) / S
    ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * (christoffelC A S c : ℤ) ≡
      (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar)
        [ZMOD ((2 : ℤ) ^ S - (3 : ℤ) ^ A)] := by
  intro A_r
  let u : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
  have hAr_eq : onesTotal r (fun k => u (k + S)) = A_r := by
    have hcongr : ∀ k < r, u (k + S) = u k := fun k _ => by
      simp [u, Nat.add_mod_right]
    rw [onesTotal_congr hcongr]
    exact onesTotal_mech_prefix A S c r hA hAS hc hr.le hrm
  have hA_eq : onesTotal S (fun k => u (k + r)) = A := by
    have hshift := (christoffelC_general_shift_add_monomial A S c hA hAS hc hcop).2 r hr hrm
    have hcongr : ∀ k < S, u (k + r) = decide (isMechOne A S (c + 1) (k % S)) := by
      intro k hk
      simp only [u, Nat.mod_eq_of_lt hk, decide_eq_decide]
      exact (hshift k hk).symm
    have hc1 : c + 1 < S := by omega
    have hcongr2 : ∀ k < S, decide (isMechOne A S (c + 1) (k % S)) =
        decide (S ≤ (k * A + (S - 1 - (c + 1))) % S + A) := fun k hk => by
      rw [Nat.mod_eq_of_lt hk, decide_eq_decide]
      exact isMechOne_iff_mod hA hAS.le hc1 hk
    have hrem_lt : S - 1 - (c + 1) < S := by omega
    rw [onesTotal_congr hcongr, onesTotal_congr hcongr2,
      onesTotal_mod_eq_div A S hA hAS S (S - 1 - (c + 1)) hrem_lt,
      Nat.mul_add_div (by omega : 0 < S), Nat.div_eq_of_lt hrem_lt, add_zero]
  have h_app1 := wordC_append r S u
  have h_app2 := wordC_append S r u
  rw [add_comm r S] at h_app1
  have hwSu : wordC S u = christoffelC A S c :=
    wordC_isMechOne_eq_christoffelC A S c hA hAS.le (by omega)
  have hwru_shift : wordC r (fun k => u (k + S)) = wordC r u :=
    wordC_congr (fun k _ => by simp [u, Nat.add_mod_right])
  have hwSr_eq : wordC S (fun k => u (k + r)) = christoffelC A S (c + 1) := by
    have hshift := (christoffelC_general_shift_add_monomial A S c hA hAS hc hcop).2 r hr hrm
    have hcongr : ∀ k < S, u (k + r) = decide (isMechOne A S (c + 1) (k % S)) := fun k hk => by
      simp only [u, Nat.mod_eq_of_lt hk, decide_eq_decide]
      exact (hshift k hk).symm
    rw [wordC_congr hcongr]
    exact wordC_isMechOne_eq_christoffelC A S (c + 1) hA hAS.le (by omega)
  have hdiff_c := christoffelC_general_shift_add_monomial A S c hA hAS hc hcop
  obtain ⟨j', hj'_lt, hj'_mod, hj'_eq⟩ := hdiff_c.1
  obtain ⟨j_u, _, _, hj_uniq⟩ := exists_unique_carry_index_shift A S c hA hcop
  have hj'_is : j' = jStar := by
    have hj_star_spec := hj_uniq jStar hjStar hjStar_mod
    have hj'_spec := hj_uniq j' hj'_lt hj'_mod
    exact hj'_spec.trans hj_star_spec.symm
  subst hj'_is
  rw [hA_eq, hwSr_eq] at h_app1
  rw [hAr_eq, hwSu, hwru_shift] at h_app2
  have h_eq_nat : 3 ^ A * wordC r u + 2 ^ r * christoffelC A S (c + 1) =
      3 ^ A_r * christoffelC A S c + 2 ^ S * wordC r u := h_app1.symm.trans h_app2
  have h_eq_int :
      ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * (christoffelC A S c : ℤ) -
        (3 : ℤ) ^ (A - 1 - j') * (2 : ℤ) ^ (r + mechPos A S c j') =
      -((2 : ℤ) ^ S - (3 : ℤ) ^ A) * (wordC r u : ℤ) := by
    have h_diffZ : (christoffelC A S (c + 1) : ℤ) =
        (christoffelC A S c : ℤ) + (3 : ℤ) ^ (A - 1 - j') * (2 : ℤ) ^ mechPos A S c j' := by
      exact_mod_cast hj'_eq.symm
    have h_eqZ : (3 : ℤ) ^ A * (wordC r u : ℤ) + (2 : ℤ) ^ r * (christoffelC A S (c + 1) : ℤ) =
        (3 : ℤ) ^ A_r * (christoffelC A S c : ℤ) + (2 : ℤ) ^ S * (wordC r u : ℤ) := by
      exact_mod_cast h_eq_nat
    rw [h_diffZ] at h_eqZ
    rw [pow_add]
    linarith
  rw [Int.modEq_iff_dvd]
  refine ⟨wordC r u, ?_⟩
  linarith [h_eq_int]

end CollatzAnalytic.ChristoffelClosedFormModD

/- APAF Bioinformatics | ChristoffelClosedFormModD.lean | Approved | 2026-12-06 -/
