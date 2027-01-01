/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedTotalShellCrossTermAndProjectedMixingCore
import Mathlib.Tactic

/-!
# Exact All-`s` `n = 3` Ramanujan Lift-Hit Sign Dichotomy (`SB #765`, File 2)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) of the exact all-`s` `n = 3` same-coset
cross-term evaluation via lifted `n = 2` Ramanujan congruences modulo `p ^ 3` and `p ^ 2`:

1. **Computable hit counts (`n2LiftResNat`, `n3CrossPosHits`, `n3CrossNegOnlyHits`):** exact
   natural-number counts over `sameCosetCrossPairs p 2 s` and `j₁ ∈ Icc 1 (s - a - 1)`,
   `j₂ ∈ Icc 1 (s - b - 1)`.
2. **Generalised single-pair Ramanujan sum (`shell_n2_lift_pair_ramanujan_sum_gen`):** handles
   every same-coset pair `(a, b)` satisfying `(p - 1 : ℤ) ∣ (b : ℤ) - a`.
3. **Exact all-`s` `n = 3` formula and sign dichotomy
   (`shellPrimL2Sq_n3_cross_eq_lift_hits`, `shellPrimL2Sq_n3_cross_sign_iff`):** proves for every
   Artin-primitive odd prime `p`, every `c : ℤ`, and every `s ≥ 3` that the cross-term equals
   `((p * (p - 1)) / choose(s - 1, 2)^2) * ((p - 1) * posHits - negOnlyHits)`, determining its
   exact sign.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset Complex
open scoped BigOperators

/-! ## Section 1: Computable `n = 2` Lift-Hit Counts -/

/-- Exact `n = 2` lift numerator `p * ((p * inv2^s_prev + inv2^j) % p^2) + 1`. -/
def n2LiftResNat (p s_prev j : ℕ) : ℕ :=
  let inv2 := inv2ModPPow p 2
  p * ((p * inv2 ^ s_prev + inv2 ^ j) % p ^ 2) + 1

/-- Computable count of `mod p^3` lift-hit triples `(a, b, j₁, j₂)` in `sameCosetCrossPairs p 2 s`. -/
def n3CrossPosHits (p s : ℕ) : ℕ :=
  ∑ ab ∈ sameCosetCrossPairs p 2 s,
    ∑ j₁ ∈ Finset.Icc 1 (s - ab.1 - 1),
      ∑ j₂ ∈ Finset.Icc 1 (s - ab.2 - 1),
        if 2 ^ ab.2 * n2LiftResNat p (s - ab.1) j₁ ≡
           2 ^ ab.1 * n2LiftResNat p (s - ab.2) j₂ [MOD p ^ 3] then 1 else 0

/-- Computable count of strict `mod p^2` (non-`mod p^3`) lift-hit triples in
`sameCosetCrossPairs p 2 s`. -/
def n3CrossNegOnlyHits (p s : ℕ) : ℕ :=
  ∑ ab ∈ sameCosetCrossPairs p 2 s,
    ∑ j₁ ∈ Finset.Icc 1 (s - ab.1 - 1),
      ∑ j₂ ∈ Finset.Icc 1 (s - ab.2 - 1),
        if ¬ (2 ^ ab.2 * n2LiftResNat p (s - ab.1) j₁ ≡
              2 ^ ab.1 * n2LiftResNat p (s - ab.2) j₂ [MOD p ^ 3]) ∧
           (2 ^ ab.2 * n2LiftResNat p (s - ab.1) j₁ ≡
            2 ^ ab.1 * n2LiftResNat p (s - ab.2) j₂ [MOD p ^ 2]) then 1 else 0

/-! ## Section 2: Generalised Pair Ramanujan Sum and Lifted `n = 2` Fourier Transform -/

/-- Generalised Ramanujan evaluation of a single lifted pair at level `n = 2 → 3` for arbitrary
exponents `(a, b)` with `(p - 1 : ℤ) ∣ (b : ℤ) - a`. -/
lemma shell_n2_lift_pair_ramanujan_sum_gen {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {a b : ℕ}
    (hdvd : (p - 1 : ℤ) ∣ (b : ℤ) - a) (z₁ z₂ : ℕ) :
    (∑ m ∈ primModesPPow p 3,
        (starRingEnd ℂ (chiPPow p 3 m 2)) ^ a * (chiPPow p 3 m 2) ^ b *
          (chiPPow p 3 m ((p * z₁ + 1) % p ^ 3) *
            starRingEnd ℂ (chiPPow p 3 m ((p * z₂ + 1) % p ^ 3)))).re =
      (((p - 1 : ℕ) : ℝ) *
        (if 2 ^ b * (p * z₁ + 1) ≡ 2 ^ a * (p * z₂ + 1) [MOD p ^ 3] then ((p * (p - 1) : ℕ) : ℝ)
         else if 2 ^ b * (p * z₁ + 1) ≡ 2 ^ a * (p * z₂ + 1) [MOD p ^ 2] then -((p : ℕ) : ℝ)
         else 0)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpm1_pos : 0 < p - 1 := by omega
  rcases hdvd with ⟨q, hq⟩
  set w₁ := (p * z₁ + 1) % p ^ 3
  set w₂ := (p * z₂ + 1) % p ^ 3
  have hz1_nd : ¬ (p ∣ p * z₁ + 1) := by
    simpa [pow_one] using univP_ndvd_pk_add1 (k := 1) (u := z₁) hp le_rfl
  have hz2_nd : ¬ (p ∣ p * z₂ + 1) := by
    simpa [pow_one] using univP_ndvd_pk_add1 (k := 1) (u := z₂) hp le_rfl
  have hw1_nd : ¬ (p ∣ w₁) := univP_ndvd_mod (by decide) hz1_nd
  have hw2_nd : ¬ (p ∣ w₂) := univP_ndvd_mod (by decide) hz2_nd
  have h2_nd : ¬ (p ∣ 2) := univP_ndvd_two hp hp_odd
  obtain ⟨t₁, ht₁⟩ := sub_one_dvd_dlogPPow_p_mul_add_one hp hp_odd hord 2 z₁
  obtain ⟨t₂, ht₂⟩ := sub_one_dvd_dlogPPow_p_mul_add_one hp hp_odd hord 2 z₂
  set Δ : ℤ := q + (t₁ : ℤ) - (t₂ : ℤ)
  have hd2 : dlogPPow p 3 2 = 1 := by
    have hlt1 : 1 < (p - 1) * p ^ 2 := by nlinarith
    have h := univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord (by decide : 1 ≤ 3) h2_nd
      (by simp [Nat.ModEq] : 2 ^ 1 ≡ 2 [MOD p ^ 3])
    have hdlt := univP_dlogPPow_lt hp hp_odd hord (by decide : 1 ≤ 3) h2_nd
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt hlt1] using h
  have heZ_pow : ∀ (Q : ℕ) (x : ℤ) (k : ℕ), (eZ Q x) ^ k = eZ Q ((k : ℤ) * x) := fun Q x k => by
    induction k with
    | zero => simp [eZ_zero]
    | succ k ih => rw [pow_succ, ih, ← eZ_add]; congr 1; push_cast; ring
  have heZ_conj : ∀ (Q : ℕ) (x : ℤ), starRingEnd ℂ (eZ Q x) = eZ Q (-x) := fun Q x => by
    have h1 := eZ_mul_conj Q 0 x; rw [eZ_zero, one_mul, zero_sub] at h1; exact h1
  have hterm : ∀ m ∈ primModesPPow p 3,
      (starRingEnd ℂ (chiPPow p 3 m 2)) ^ a * (chiPPow p 3 m 2) ^ b *
        (chiPPow p 3 m w₁ * starRingEnd ℂ (chiPPow p 3 m w₂)) =
      eZ (p ^ 2) ((m : ℤ) * Δ) := fun m _ => by
    unfold chiPPow
    simp only [show 3 - 1 = 2 by decide, hd2, Nat.cast_one, mul_one]
    rw [heZ_conj, heZ_pow, heZ_pow, eZ_mul_conj, ← eZ_add, ← eZ_add, ht₁, ht₂]
    have hexp : (a : ℤ) * -(m : ℤ) + (b : ℤ) * (m : ℤ) +
        ((m : ℤ) * (((p - 1) * t₁ : ℕ) : ℤ) - (m : ℤ) * (((p - 1) * t₂ : ℕ) : ℤ)) =
        ((p - 1 : ℕ) : ℤ) * ((m : ℤ) * Δ) := by
      dsimp only [Δ]; push_cast [Nat.cast_sub hp.pos]; nlinarith
    rw [hexp, mul_comm (p - 1) (p ^ 2), eZ_div_mul (p ^ 2) (p - 1) hpm1_pos]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ m ∈ primModesPPow p 3, eZ (p ^ 2) ((m : ℤ) * Δ) =
      ((p - 1 : ℕ) : ℂ) * ∑ m₀ ∈ unitModPPow p 2, eZ (p ^ 2) ((m₀ : ℤ) * Δ) := by
    have hbij : ∑ m ∈ primModesPPow p 3, eZ (p ^ 2) ((m : ℤ) * Δ) =
        ∑ mk ∈ (unitModPPow p 2) ×ˢ (Finset.range (p - 1)),
          eZ (p ^ 2) (((mk.1 + mk.2 * p ^ 2 : ℕ) : ℤ) * Δ) := by
      symm
      refine Finset.sum_nbij (fun mk : ℕ × ℕ => mk.1 + mk.2 * p ^ 2) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨m₀, k⟩ hmk
        simp only [Finset.mem_product, univP_mem_unitModPPow_iff hp, Finset.mem_range] at hmk
        rw [univP_mem_primModesPPow_iff, show 3 - 1 = 2 by decide]
        refine ⟨by dsimp only
                   have hm := Nat.mul_le_mul_right (p ^ 2) (Nat.succ_le_of_lt hmk.2)
                   rw [Nat.succ_mul] at hm; omega,
                fun hd => hmk.1.2 ((Nat.dvd_add_left
                  (dvd_mul_of_dvd_right (dvd_pow_self p (by decide : 2 ≠ 0)) k)).mp hd)⟩
      · rintro ⟨m₁, k₁⟩ h1 ⟨m₂, k₂⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_product, univP_mem_unitModPPow_iff hp,
          Finset.mem_range] at h1 h2
        dsimp only at heq
        have hm : m₁ = m₂ := by
          have hmod := congrArg (· % p ^ 2) heq
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt h1.1.1, Nat.mod_eq_of_lt h2.1.1] at hmod
          exact hmod
        subst hm
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (Nat.add_left_cancel heq))
      · intro m hm
        rw [Finset.mem_coe, univP_mem_primModesPPow_iff, show 3 - 1 = 2 by decide] at hm
        refine ⟨(m % p ^ 2, m / p ^ 2), Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨(univP_mem_unitModPPow_iff hp).mpr
             ⟨Nat.mod_lt _ (pow_pos hp.pos 2), univP_ndvd_mod (by decide) hm.2⟩,
           Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm.1))⟩), ?_⟩
        dsimp only; linarith [Nat.div_add_mod m (p ^ 2), mul_comm (m / p ^ 2) (p ^ 2)]
    rw [hbij, Finset.sum_product]
    have hconst : ∀ m₀ ∈ unitModPPow p 2,
        ∑ k ∈ Finset.range (p - 1), eZ (p ^ 2) (((m₀ + k * p ^ 2 : ℕ) : ℤ) * Δ) =
        ((p - 1 : ℕ) : ℂ) * eZ (p ^ 2) ((m₀ : ℤ) * Δ) := fun m₀ _ => by
      have hc : ∀ k ∈ Finset.range (p - 1),
          eZ (p ^ 2) (((m₀ + k * p ^ 2 : ℕ) : ℤ) * Δ) = eZ (p ^ 2) ((m₀ : ℤ) * Δ) := fun k _ =>
        eZ_modEq (pow_pos hp.pos 2) (Int.modEq_iff_dvd.mpr ⟨-(k : ℤ) * Δ, by push_cast; ring⟩)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
  rw [hsplit, ramanujan_sum_unitModPPow_two hp Δ]
  have hdvd_iff : ∀ M : ℕ, 1 ≤ M → M ≤ 3 →
      ((p ^ (M - 1) : ℤ) ∣ Δ ↔ 2 ^ b * (p * z₁ + 1) ≡ 2 ^ a * (p * z₂ + 1) [MOD p ^ M]) := by
    intro M hM1 hM3
    have h2b_nd : ¬ (p ∣ 2 ^ b) := fun h => h2_nd (hp.dvd_of_dvd_pow h)
    have h2a_nd : ¬ (p ∣ 2 ^ a) := fun h => h2_nd (hp.dvd_of_dvd_pow h)
    have hL_nd : ¬ (p ∣ 2 ^ b * (p * z₁ + 1)) := univP_ndvd_mul hp h2b_nd hz1_nd
    have hR_nd : ¬ (p ∣ 2 ^ a * (p * z₂ + 1)) := univP_ndvd_mul hp h2a_nd hz2_nd
    have h1_lift : dlogPPow p M w₁ ≡ dlogPPow p 3 w₁ [MOD (p - 1) * p ^ (M - 1)] :=
      univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM1 hw1_nd
        ((univP_two_pow_dlogPPow hp hp_odd hord (by decide : 1 ≤ 3) hw1_nd).of_dvd
          (Nat.pow_dvd_pow p hM3))
    have h2_lift : dlogPPow p M w₂ ≡ dlogPPow p 3 w₂ [MOD (p - 1) * p ^ (M - 1)] :=
      univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM1 hw2_nd
        ((univP_two_pow_dlogPPow hp hp_odd hord (by decide : 1 ≤ 3) hw2_nd).of_dvd
          (Nat.pow_dvd_pow p hM3))
    have hLHS_mod : dlogPPow p M (2 ^ b * (p * z₁ + 1)) ≡
        b + (p - 1) * t₁ [MOD (p - 1) * p ^ (M - 1)] := by
      have h2b := univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM1 h2b_nd
        (rfl : 2 ^ b ≡ 2 ^ b [MOD p ^ M])
      have hmul := univP_dlogPPow_mul hp hp_odd hord hM1 h2b_nd hz1_nd
      have hw1_m : dlogPPow p M (p * z₁ + 1) = dlogPPow p M w₁ :=
        univP_dlogPPow_mod_eq hp hp_odd hord hM1 hz1_nd
          ((Nat.mod_modEq _ _).symm.of_dvd (Nat.pow_dvd_pow p hM3))
      have hcomb := hmul.trans (h2b.add (hw1_m ▸ h1_lift))
      rwa [ht₁] at hcomb
    have hRHS_mod : dlogPPow p M (2 ^ a * (p * z₂ + 1)) ≡
        a + (p - 1) * t₂ [MOD (p - 1) * p ^ (M - 1)] := by
      have h2a := univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM1 h2a_nd
        (rfl : 2 ^ a ≡ 2 ^ a [MOD p ^ M])
      have hmul := univP_dlogPPow_mul hp hp_odd hord hM1 h2a_nd hz2_nd
      have hw2_m : dlogPPow p M (p * z₂ + 1) = dlogPPow p M w₂ :=
        univP_dlogPPow_mod_eq hp hp_odd hord hM1 hz2_nd
          ((Nat.mod_modEq _ _).symm.of_dvd (Nat.pow_dvd_pow p hM3))
      have hcomb := hmul.trans (h2a.add (hw2_m ▸ h2_lift))
      rwa [ht₂] at hcomb
    set Q : ℕ := (p - 1) * p ^ (M - 1)
    have hL : (dlogPPow p M (2 ^ b * (p * z₁ + 1)) : ℤ) ≡
        ((b + (p - 1) * t₁ : ℕ) : ℤ) [ZMOD (Q : ℤ)] := Int.natCast_modEq_iff.mpr hLHS_mod
    have hR : (dlogPPow p M (2 ^ a * (p * z₂ + 1)) : ℤ) ≡
        ((a + (p - 1) * t₂ : ℕ) : ℤ) [ZMOD (Q : ℤ)] := Int.natCast_modEq_iff.mpr hRHS_mod
    have hltL : dlogPPow p M (2 ^ b * (p * z₁ + 1)) < Q := univP_dlogPPow_lt hp hp_odd hord hM1 hL_nd
    have hltR : dlogPPow p M (2 ^ a * (p * z₂ + 1)) < Q := univP_dlogPPow_lt hp hp_odd hord hM1 hR_nd
    have hmid : (((b + (p - 1) * t₁ : ℕ) : ℤ) ≡ ((a + (p - 1) * t₂ : ℕ) : ℤ) [ZMOD (Q : ℤ)]) ↔
        (p ^ (M - 1) : ℤ) ∣ Δ := by
      rw [Int.modEq_iff_dvd]
      have hdiff : ((a + (p - 1) * t₂ : ℕ) : ℤ) - ((b + (p - 1) * t₁ : ℕ) : ℤ) =
          -((p - 1 : ℤ) * Δ) := by
        dsimp only [Δ]; push_cast [Nat.cast_sub hp.pos]; nlinarith
      have hQ : (Q : ℤ) = (p - 1 : ℤ) * (p : ℤ) ^ (M - 1) := by
        dsimp only [Q]; push_cast [Nat.cast_sub hp.pos]; ring
      rw [hdiff, dvd_neg, hQ]
      have hne : (p - 1 : ℤ) ≠ 0 := by omega
      exact ⟨fun ⟨k, hk⟩ => ⟨k, mul_left_cancel₀ hne (by linarith)⟩,
             fun ⟨k, hk⟩ => ⟨k, by rw [hk]; ring⟩⟩
    have hcong_dlog : ((p ^ (M - 1) : ℤ) ∣ Δ) ↔
        dlogPPow p M (2 ^ b * (p * z₁ + 1)) = dlogPPow p M (2 ^ a * (p * z₂ + 1)) := by
      rw [← hmid]
      constructor
      · intro h
        have hnat : dlogPPow p M (2 ^ b * (p * z₁ + 1)) ≡
            dlogPPow p M (2 ^ a * (p * z₂ + 1)) [MOD Q] :=
          Int.natCast_modEq_iff.mp (hL.trans (h.trans hR.symm))
        change dlogPPow p M (2 ^ b * (p * z₁ + 1)) % Q =
          dlogPPow p M (2 ^ a * (p * z₂ + 1)) % Q at hnat
        rwa [Nat.mod_eq_of_lt hltL, Nat.mod_eq_of_lt hltR] at hnat
      · intro h; exact hL.symm.trans (by rw [h]; exact hR)
    rw [hcong_dlog]
    exact ⟨fun h => (univP_two_pow_dlogPPow hp hp_odd hord hM1 hL_nd).symm.trans
             (h ▸ univP_two_pow_dlogPPow hp hp_odd hord hM1 hR_nd),
           fun h => univP_dlogPPow_mod_eq hp hp_odd hord hM1 hL_nd h⟩
  have hiff2 : (p ^ 2 : ℤ) ∣ Δ ↔ 2 ^ b * (p * z₁ + 1) ≡ 2 ^ a * (p * z₂ + 1) [MOD p ^ 3] := by
    simpa using hdvd_iff 3 (by decide) le_rfl
  have hiff1 : (p : ℤ) ∣ Δ ↔ 2 ^ b * (p * z₁ + 1) ≡ 2 ^ a * (p * z₂ + 1) [MOD p ^ 2] := by
    simpa using hdvd_iff 2 (by decide) (by decide)
  by_cases h2 : 2 ^ b * (p * z₁ + 1) ≡ 2 ^ a * (p * z₂ + 1) [MOD p ^ 3]
  · rw [ite_eq_left (hiff2.mpr h2), ite_eq_left h2]; norm_cast
  · rw [ite_eq_right (mt hiff2.mp h2), ite_eq_right h2]
    by_cases h1 : 2 ^ b * (p * z₁ + 1) ≡ 2 ^ a * (p * z₂ + 1) [MOD p ^ 2]
    · rw [ite_eq_left (hiff1.mpr h1), ite_eq_left h1]; norm_cast
    · rw [ite_eq_right (mt hiff1.mp h1), ite_eq_right h1, mul_zero, Complex.zero_re, mul_zero]

/-- Exact lifted `n = 2` Fourier transform as a uniform sum over `j ∈ Finset.Icc 1 (s_prev - 1)`. -/
lemma shellLiftFourierP_n2_eq_sum {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {s_prev : ℕ} (hs : 2 ≤ s_prev) (m : ℕ) :
    shellLiftFourierP p 2 s_prev m =
      (1 / ((s_prev - 1 : ℕ) : ℂ)) *
        ∑ j ∈ Finset.Icc 1 (s_prev - 1), chiPPow p 3 m (n2LiftResNat p s_prev j % p ^ 3) := by
  have h1_ndvd : ¬ ((p : ℤ) ∣ 1) :=
    fun hd => hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hd))
  have hcard : (posComps 2 s_prev).card = s_prev - 1 := by
    rw [card_posComps_eq_choose 2 s_prev (by decide) hs]; simp
  have hmaps : ∀ w ∈ posComps 2 s_prev, shellWordResNat p 1 w ∈ unitModPPow p 2 := fun w hw => by
    obtain ⟨hlen, _, _⟩ := (mem_posComps_iff 2 s_prev w).mp hw
    have hne : w ≠ [] := fun h => by subst h; simp at hlen
    simpa [hlen] using shellWordResNat_mem_unitModPPow hp hp_odd h1_ndvd hne
  have hprob_sum : ∑ z ∈ unitModPPow p 2,
      (shellProbP p 1 2 s_prev z : ℂ) * chiPPow p 3 m ((p * z + 1) % p ^ 3) =
      (1 / ((s_prev - 1 : ℕ) : ℂ)) * ∑ w ∈ posComps 2 s_prev,
        chiPPow p 3 m ((p * shellWordResNat p 1 w + 1) % p ^ 3) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hconst : ∑ w ∈ (posComps 2 s_prev).filter (fun w => shellWordResNat p 1 w = z),
        chiPPow p 3 m ((p * shellWordResNat p 1 w + 1) % p ^ 3) =
        (shellCountP p 1 2 s_prev z : ℂ) * chiPPow p 3 m ((p * z + 1) % p ^ 3) := by
      calc _ = ∑ _w ∈ (posComps 2 s_prev).filter (fun w => shellWordResNat p 1 w = z),
            chiPPow p 3 m ((p * z + 1) % p ^ 3) :=
            Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        _ = (shellCountP p 1 2 s_prev z : ℂ) * chiPPow p 3 m ((p * z + 1) % p ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hconst]; unfold shellProbP; rw [hcard]; push_cast; ring
  unfold shellLiftFourierP; rw [hprob_sum]; congr 1; symm
  refine Finset.sum_nbij (fun j => [j, s_prev - j]) ?_ ?_ ?_ ?_
  · intro j hj; have hj' := Finset.mem_Icc.mp hj
    exact (mem_posComps_iff 2 s_prev _).mpr
      ⟨rfl, fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                           rcases hx with rfl | rfl <;> omega, by simp; omega⟩
  · intro _ _ _ _ heq; exact (List.cons.inj heq).1
  · intro w hw
    obtain ⟨hlen, hpos, hsum⟩ := (mem_posComps_iff 2 s_prev w).mp (Finset.mem_coe.mp hw)
    cases w with | nil => simp at hlen | cons a r =>
    cases r with | nil => simp at hlen | cons b r' =>
    cases r' with | cons _ _ => simp at hlen | nil =>
    have ha1 : 1 ≤ a := hpos a (by simp)
    have hb1 : 1 ≤ b := hpos b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    exact ⟨a, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨ha1, by omega⟩),
      by simp [show b = s_prev - a by omega]⟩
  · intro j hj; have hj' := Finset.mem_Icc.mp hj
    have hmod := shellWordResNat_n2_modEq hp hp_odd (s := s_prev) (a := j) hj'.2
    have hlt : shellWordResNat p 1 [j, s_prev - j] < p ^ 2 :=
      ((univP_mem_unitModPPow_iff hp).mp (shellWordResNat_mem_unitModPPow hp hp_odd h1_ndvd
        (by simp : ([j, s_prev - j] : List ℕ) ≠ []))).1
    change shellWordResNat p 1 [j, s_prev - j] % p ^ 2 =
      (p * inv2ModPPow p 2 ^ s_prev + inv2ModPPow p 2 ^ j) % p ^ 2 at hmod
    rw [Nat.mod_eq_of_lt hlt] at hmod
    unfold n2LiftResNat; dsimp only; rw [← hmod]

/-! ## Section 3: Exact All-`s` `n = 3` Formula and Sign Dichotomy -/

/-- **Exact All-`s` `n = 3` Ramanujan Lift-Hit Formula:**
for every Artin-primitive odd prime `p`, every `c : ℤ`, and every `s ≥ 3`,
`shellPrimL2SqSameCosetCross p c 2 s = ((p * (p - 1)) / choose(s - 1, 2)^2) * ((p - 1) * posHits - negOnlyHits)`. -/
theorem shellPrimL2Sq_n3_cross_eq_lift_hits {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (c : ℤ) {s : ℕ} (hs : 3 ≤ s) :
    shellPrimL2SqSameCosetCross p c 2 s =
      ((p * (p - 1) : ℕ) : ℝ) / ((Nat.choose (s - 1) 2 : ℝ) ^ 2) *
        (((p - 1 : ℕ) : ℝ) * (n3CrossPosHits p s : ℝ) - (n3CrossNegOnlyHits p s : ℝ)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hch_pos : (0 : ℝ) < (Nat.choose (s - 1) 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ s - 1)
  have hpair : ∀ ab ∈ sameCosetCrossPairs p 2 s,
      shellStepWeight 2 s ab.1 * shellStepWeight 2 s ab.2 *
        (shellCrossModeSum p 2 s ab.1 ab.2).re =
      ((p * (p - 1) : ℕ) : ℝ) / ((Nat.choose (s - 1) 2 : ℝ) ^ 2) *
        (((p - 1 : ℕ) : ℝ) *
          (∑ j₁ ∈ Finset.Icc 1 (s - ab.1 - 1), ∑ j₂ ∈ Finset.Icc 1 (s - ab.2 - 1),
            if 2 ^ ab.2 * n2LiftResNat p (s - ab.1) j₁ ≡
               2 ^ ab.1 * n2LiftResNat p (s - ab.2) j₂ [MOD p ^ 3] then (1 : ℝ) else 0) -
         (∑ j₁ ∈ Finset.Icc 1 (s - ab.1 - 1), ∑ j₂ ∈ Finset.Icc 1 (s - ab.2 - 1),
            if ¬ (2 ^ ab.2 * n2LiftResNat p (s - ab.1) j₁ ≡
                  2 ^ ab.1 * n2LiftResNat p (s - ab.2) j₂ [MOD p ^ 3]) ∧
               (2 ^ ab.2 * n2LiftResNat p (s - ab.1) j₁ ≡
                2 ^ ab.1 * n2LiftResNat p (s - ab.2) j₂ [MOD p ^ 2]) then (1 : ℝ) else 0)) := by
    rintro ⟨a, b⟩ hab
    simp only [sameCosetCrossPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    rcases hab with ⟨⟨⟨ha1, ha_hi⟩, ⟨hb1, hb_hi⟩⟩, _, hdvd⟩
    have hsa_pos : (0 : ℝ) < ((s - a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - a - 1)
    have hsb_pos : (0 : ℝ) < ((s - b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - b - 1)
    have hwa : shellStepWeight 2 s a = ((s - a - 1 : ℕ) : ℝ) / (Nat.choose (s - 1) 2 : ℝ) := by
      unfold shellStepWeight; simp
    have hwb : shellStepWeight 2 s b = ((s - b - 1 : ℕ) : ℝ) / (Nat.choose (s - 1) 2 : ℝ) := by
      unfold shellStepWeight; simp
    have hmode : (shellCrossModeSum p 2 s a b).re =
        (1 / (((s - a - 1 : ℕ) : ℝ) * ((s - b - 1 : ℕ) : ℝ))) *
          ∑ j₁ ∈ Finset.Icc 1 (s - a - 1), ∑ j₂ ∈ Finset.Icc 1 (s - b - 1),
            ((p - 1 : ℕ) : ℝ) *
              (if 2 ^ b * n2LiftResNat p (s - a) j₁ ≡ 2 ^ a * n2LiftResNat p (s - b) j₂ [MOD p ^ 3]
               then ((p * (p - 1) : ℕ) : ℝ)
               else if 2 ^ b * n2LiftResNat p (s - a) j₁ ≡ 2 ^ a * n2LiftResNat p (s - b) j₂ [MOD p ^ 2]
               then -((p : ℕ) : ℝ) else 0) := by
      unfold shellCrossModeSum
      have hrew : ∀ m ∈ primModesPPow p 3,
          (starRingEnd ℂ (chiPPow p 3 m 2)) ^ a * (chiPPow p 3 m 2) ^ b *
            (shellLiftFourierP p 2 (s - a) m * starRingEnd ℂ (shellLiftFourierP p 2 (s - b) m)) =
          ((1 / (((s - a - 1 : ℕ) : ℝ) * ((s - b - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            ∑ j₁ ∈ Finset.Icc 1 (s - a - 1), ∑ j₂ ∈ Finset.Icc 1 (s - b - 1),
              (starRingEnd ℂ (chiPPow p 3 m 2)) ^ a * (chiPPow p 3 m 2) ^ b *
                (chiPPow p 3 m (n2LiftResNat p (s - a) j₁ % p ^ 3) *
                  starRingEnd ℂ (chiPPow p 3 m (n2LiftResNat p (s - b) j₂ % p ^ 3))) := fun m _ => by
        rw [shellLiftFourierP_n2_eq_sum hp hp_odd (by omega : 2 ≤ s - a) m,
            shellLiftFourierP_n2_eq_sum hp hp_odd (by omega : 2 ≤ s - b) m,
            map_mul, map_sum, show starRingEnd ℂ (1 / ((s - b - 1 : ℕ) : ℂ)) =
              1 / ((s - b - 1 : ℕ) : ℂ) by simp]
        have hcoef : ((1 / (((s - a - 1 : ℕ) : ℝ) * ((s - b - 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
            (1 / ((s - a - 1 : ℕ) : ℂ)) * (1 / ((s - b - 1 : ℕ) : ℂ)) := by push_cast; ring
        rw [hcoef]
        have hpull : (starRingEnd ℂ (chiPPow p 3 m 2)) ^ a * (chiPPow p 3 m 2) ^ b *
            (((1 / ((s - a - 1 : ℕ) : ℂ)) * ∑ j₁ ∈ Finset.Icc 1 (s - a - 1),
                chiPPow p 3 m (n2LiftResNat p (s - a) j₁ % p ^ 3)) *
              ((1 / ((s - b - 1 : ℕ) : ℂ)) * ∑ j₂ ∈ Finset.Icc 1 (s - b - 1),
                starRingEnd ℂ (chiPPow p 3 m (n2LiftResNat p (s - b) j₂ % p ^ 3)))) =
            (1 / ((s - a - 1 : ℕ) : ℂ)) * (1 / ((s - b - 1 : ℕ) : ℂ)) *
              ((starRingEnd ℂ (chiPPow p 3 m 2)) ^ a * (chiPPow p 3 m 2) ^ b *
                ((∑ j₁ ∈ Finset.Icc 1 (s - a - 1),
                    chiPPow p 3 m (n2LiftResNat p (s - a) j₁ % p ^ 3)) *
                  (∑ j₂ ∈ Finset.Icc 1 (s - b - 1),
                    starRingEnd ℂ (chiPPow p 3 m (n2LiftResNat p (s - b) j₂ % p ^ 3))))) := by ring
        rw [hpull]; congr 1
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Finset.sum_comm]
      congr 1; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm, Complex.re_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      exact shell_n2_lift_pair_ramanujan_sum_gen hp hp_odd hord hdvd _ _
    rw [hwa, hwb, hmode]
    have hcancel : ((s - a - 1 : ℕ) : ℝ) / (Nat.choose (s - 1) 2 : ℝ) *
        (((s - b - 1 : ℕ) : ℝ) / (Nat.choose (s - 1) 2 : ℝ)) *
        (1 / (((s - a - 1 : ℕ) : ℝ) * ((s - b - 1 : ℕ) : ℝ))) =
        1 / ((Nat.choose (s - 1) 2 : ℝ) ^ 2) := by
      field_simp [hsa_pos.ne', hsb_pos.ne', hch_pos.ne']
    rw [← mul_assoc, hcancel]
    have hterm_split : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        ((p - 1 : ℕ) : ℝ) * (if P then ((p * (p - 1) : ℕ) : ℝ) else if Q then -((p : ℕ) : ℝ) else 0) =
        ((p * (p - 1) : ℕ) : ℝ) *
          (((p - 1 : ℕ) : ℝ) * (if P then (1 : ℝ) else 0) -
           (if ¬ P ∧ Q then (1 : ℝ) else 0)) := fun P Q _ _ => by
      by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ, ↓reduceIte, not_true_eq_false,
        not_false_eq_true, and_self, and_false, false_and, mul_zero, mul_one, sub_zero, zero_sub]
      · push_cast; ring
      · push_cast; ring
      · push_cast; ring
    have hsum_rew : ∑ j₁ ∈ Finset.Icc 1 (s - a - 1), ∑ j₂ ∈ Finset.Icc 1 (s - b - 1),
          ((p - 1 : ℕ) : ℝ) *
            (if 2 ^ b * n2LiftResNat p (s - a) j₁ ≡ 2 ^ a * n2LiftResNat p (s - b) j₂ [MOD p ^ 3]
             then ((p * (p - 1) : ℕ) : ℝ)
             else if 2 ^ b * n2LiftResNat p (s - a) j₁ ≡ 2 ^ a * n2LiftResNat p (s - b) j₂ [MOD p ^ 2]
             then -((p : ℕ) : ℝ) else 0) =
        ((p * (p - 1) : ℕ) : ℝ) *
          (((p - 1 : ℕ) : ℝ) *
            (∑ j₁ ∈ Finset.Icc 1 (s - a - 1), ∑ j₂ ∈ Finset.Icc 1 (s - b - 1),
              if 2 ^ b * n2LiftResNat p (s - a) j₁ ≡ 2 ^ a * n2LiftResNat p (s - b) j₂ [MOD p ^ 3]
              then (1 : ℝ) else 0) -
           (∑ j₁ ∈ Finset.Icc 1 (s - a - 1), ∑ j₂ ∈ Finset.Icc 1 (s - b - 1),
              if ¬ (2 ^ b * n2LiftResNat p (s - a) j₁ ≡ 2 ^ a * n2LiftResNat p (s - b) j₂ [MOD p ^ 3]) ∧
                 (2 ^ b * n2LiftResNat p (s - a) j₁ ≡ 2 ^ a * n2LiftResNat p (s - b) j₂ [MOD p ^ 2])
              then (1 : ℝ) else 0)) := by
      simp_rw [hterm_split, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only at hsum_rew ⊢
    rw [hsum_rew]
    ring
  unfold shellPrimL2SqSameCosetCross
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  unfold n3CrossPosHits n3CrossNegOnlyHits
  push_cast
  rfl

/-- **Exact All-`s` `n = 3` Ramanujan Lift-Hit Sign Dichotomy:**
for every Artin-primitive odd prime `p`, every `c : ℤ`, and every `s ≥ 3`, the sign of
`shellPrimL2SqSameCosetCross p c 2 s` is determined identically by comparing
`(p - 1) * n3CrossPosHits p s` against `n3CrossNegOnlyHits p s`. -/
theorem shellPrimL2Sq_n3_cross_sign_iff {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (c : ℤ) {s : ℕ} (hs : 3 ≤ s) :
    (0 < shellPrimL2SqSameCosetCross p c 2 s ↔
      n3CrossNegOnlyHits p s < (p - 1) * n3CrossPosHits p s) ∧
    (shellPrimL2SqSameCosetCross p c 2 s < 0 ↔
      (p - 1) * n3CrossPosHits p s < n3CrossNegOnlyHits p s) ∧
    (shellPrimL2SqSameCosetCross p c 2 s = 0 ↔
      (p - 1) * n3CrossPosHits p s = n3CrossNegOnlyHits p s) := by
  have hpref : 0 < ((p * (p - 1) : ℕ) : ℝ) / ((Nat.choose (s - 1) 2 : ℝ) ^ 2) := by
    have hpm1 : 0 < p - 1 := by have := hp.two_le; omega
    have hch : 0 < Nat.choose (s - 1) 2 := Nat.choose_pos (by omega : 2 ≤ s - 1)
    exact div_pos (by exact_mod_cast Nat.mul_pos hp.pos hpm1)
      (pow_pos (by exact_mod_cast hch) 2)
  have heq := shellPrimL2Sq_n3_cross_eq_lift_hits hp hp_odd hord c hs
  rw [heq]
  have hcast : (((p - 1 : ℕ) : ℝ) * (n3CrossPosHits p s : ℝ) - (n3CrossNegOnlyHits p s : ℝ)) =
      ((((p - 1) * n3CrossPosHits p s : ℕ) : ℝ) - (n3CrossNegOnlyHits p s : ℝ)) := by push_cast; rfl
  rw [hcast]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left hpref, sub_pos]; exact_mod_cast Iff.rfl
  · constructor
    · intro h
      have hneg : (((p - 1) * n3CrossPosHits p s : ℕ) : ℝ) - (n3CrossNegOnlyHits p s : ℝ) < 0 := by
        nlinarith
      exact_mod_cast sub_neg.mp hneg
    · intro h
      have hneg : (((p - 1) * n3CrossPosHits p s : ℕ) : ℝ) - (n3CrossNegOnlyHits p s : ℝ) < 0 :=
        sub_neg.mpr (by exact_mod_cast h)
      exact mul_neg_of_pos_of_neg hpref hneg
  · rw [mul_eq_zero, or_iff_right hpref.ne', sub_eq_zero]; exact_mod_cast Iff.rfl

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellCoarseFibreLiftHitsBase.lean | Approved | 2027-01-01 -/
