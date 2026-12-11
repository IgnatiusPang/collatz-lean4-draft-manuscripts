/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DeterministicCrossingAndCorridorPinchCore

/-!
# Unrestricted-`q` `2`-Adic LTE Pure-Power Extinction, Equal-Cofactor `κ = 9` Pinch, & Projective `{∞, 2, 3}` Roth-Ridout Equivalence

Formalises three Diophantine theorems supporting Campaign 33's Bridge 1 and Ridout triad tracks:

1. **`two_adic_lte_unrestricted_q_pure_three_pow_extinction`:**
   Elementary `2`-adic Lifting-the-Exponent (`8 ∤ 3^K + 1` and `2^M ∣ 3^K - 1 → 2^M ≤ 4*K` for
   `K ≥ 1`) eliminates all pure-`3`-power stubborn states (`s₀ = ± 3^v`) across all `{2, 3}`-unit
   frequencies `|ξ| = 2^u * 3^d` for **unrestricted** `q₀ ≠ 0`, forcing `u = 0` and
   `2^(L - 3*r) ≤ max (3^d + 1) (4 * (a + 1 + v + 1))`.
2. **`equal_cofactor_ridout_pinch_kappa9_unconditional`:**
   When `|m_s| = |m_q|` (`m_s ≠ 0`) and `1 ≤ A ∨ 1 ≤ B`, `TwoLogWuPadeKappa9` proves the Ridout
   two-cofactor inequality unconditionally with polynomial exponent `κ = 9`.
3. **`RidoutProjectiveTriadHypothesis` & `ridout_projective_triad_iff_two_three_pinch`:**
   Proves full logical equivalence between the coprime projective `{∞, 2, 3}` Roth-Ridout triad
   (`(|P - Q| / (3^v₃(P) * 2^v₂(Q))) ≥ C_ε * max(|P|, |Q|)^(-1 - ε)`) and `RidoutTwoThreePinchHypothesis`
   via the elementary GCD-factorisation `3^v₃(d) * 2^v₂(d) ≤ d` (`d^3 / (3^v₃(d) * 2^v₂(d)) ≥ d^2`).
-/

namespace CollatzAnalytic.RidoutProjectiveTriadAndLTEExtinctionCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.DeterministicCrossingAndCorridorPinchCore
open CollatzAnalytic.TwoLogWuPadeKappa9

/-! ## 1. Elementary `2`-Adic LTE & Unrestricted-`q` Pure-`3`-Power Extinction -/

/-- `8 ∤ 3^K + 1` for every `K : ℕ`. -/
lemma not_eight_dvd_three_pow_add_one : ∀ K : ℕ, ¬ ((8 : ℤ) ∣ (3 : ℤ) ^ K + 1)
  | 0 => by decide
  | 1 => by decide
  | K + 2 => by
      intro hdvd
      apply not_eight_dvd_three_pow_add_one K
      rcases hdvd with ⟨m, hm⟩
      refine ⟨m + 1 - ((3 : ℤ) ^ K + 1), ?_⟩
      rw [pow_add] at hm
      linarith

private lemma three_pow_mod_two : ∀ k : ℕ, (3 : ℤ) ^ k % 2 = 1
  | 0 => by norm_num
  | k + 1 => by have ih := three_pow_mod_two k; rw [pow_succ]; omega

private lemma four_nmid_three_pow_odd_sub_one (j : ℕ) :
    ¬ ((4 : ℤ) ∣ (3 : ℤ) ^ (2 * j + 1) - 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
      intro hdvd
      apply ih
      rcases hdvd with ⟨m, hm⟩
      refine ⟨m - 2 - 2 * ((3 : ℤ) ^ (2 * j + 1) - 1), ?_⟩
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add] at hm
      linarith

private lemma four_nmid_three_pow_even_add_one (j : ℕ) :
    ¬ ((4 : ℤ) ∣ (3 : ℤ) ^ (2 * j) + 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
      intro hdvd
      apply ih
      rcases hdvd with ⟨m, hm⟩
      refine ⟨m + 2 - 2 * ((3 : ℤ) ^ (2 * j) + 1), ?_⟩
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add] at hm
      linarith

private lemma two_pow_dvd_three_pow_sub_one_le_four_mul_aux :
    ∀ K : ℕ, 1 ≤ K → ∀ M : ℕ, (2 : ℤ) ^ M ∣ (3 : ℤ) ^ K - 1 → 2 ^ M ≤ 4 * K
  | 0, hK, _, _ => by omega
  | K + 1, _, M, hdvd => by
      rcases Nat.even_or_odd (K + 1) with ⟨K', hK'_eq⟩ | ⟨j, hj_eq⟩
      · have hK2 : K + 1 = 2 * K' := by omega
        have hK'_pos : 1 ≤ K' := by omega
        have hK'_lt : K' < K + 1 := by omega
        have hfac : (3 : ℤ) ^ (K + 1) - 1 = ((3 : ℤ) ^ K' - 1) * ((3 : ℤ) ^ K' + 1) := by
          rw [hK2, mul_comm, pow_mul]; ring
        rcases Nat.even_or_odd K' with ⟨m, hm⟩ | ⟨j, hj⟩
        · have hnot4 : ¬ ((4 : ℤ) ∣ (3 : ℤ) ^ K' + 1) := by
            rw [show K' = 2 * m by omega]; exact four_nmid_three_pow_even_add_one m
          by_cases hM0 : M = 0
          · subst hM0; simp; omega
          · have hdvd_sub : (2 : ℤ) ^ (M - 1) ∣ (3 : ℤ) ^ K' - 1 := by
              rw [hfac] at hdvd
              have hdiv_odd : ¬ ((2 : ℤ) ^ 2 ∣ (3 : ℤ) ^ K' + 1) := by simpa using hnot4
              have h2M : (2 : ℤ) ^ M = (2 : ℤ) ^ (M - 1) * 2 := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega)]
              -- Factor `(3^K' - 1) * (3^K' + 1)` cleanly via Int parity of `((3^K' + 1) / 2)`
              have h2_dvd_add : (2 : ℤ) ∣ (3 : ℤ) ^ K' + 1 :=
                Int.dvd_of_emod_eq_zero (by have := three_pow_mod_two K'; omega)
              rcases h2_dvd_add with ⟨u, hu⟩
              have hu_odd : Int.gcd u (2 ^ (M - 1)) = 1 := by
                have hnot2 : ¬ ((2 : ℤ) ∣ u) := fun ⟨t, ht⟩ => hnot4 ⟨t, by rw [hu, ht]; ring⟩
                have hcop2 : IsCoprime u (2 : ℤ) := by
                  rw [Int.isCoprime_iff_gcd_eq_one]
                  have hg : Int.gcd u 2 ∣ 2 := Int.natCast_dvd.mp (Int.gcd_dvd_right u 2)
                  have hdvd_nat : Int.gcd u 2 ∣ 2 := hg
                  rcases Nat.dvd_prime (by decide : Nat.Prime 2) |>.mp hdvd_nat with h1 | h2
                  · exact h1
                  · exfalso; apply hnot2
                    have : (2 : ℤ) ∣ (Int.gcd u 2 : ℤ) := by rw [h2]; rfl
                    exact dvd_trans this (Int.gcd_dvd_left u 2)
                have hcopM := hcop2.pow_right (n := M - 1)
                exact Int.isCoprime_iff_gcd_eq_one.mp hcopM
              have hdvd_prod : (2 : ℤ) ^ (M - 1) ∣ ((3 : ℤ) ^ K' - 1) * u := by
                rcases hdvd with ⟨q, hq⟩
                refine ⟨q, ?_⟩
                have h1 : (2 : ℤ) ^ M * q = (2 : ℤ) * ((2 : ℤ) ^ (M - 1) * q) := by
                  rw [h2M]; ring
                have h2 : ((3 : ℤ) ^ K' - 1) * ((3 : ℤ) ^ K' + 1) = (2 : ℤ) * (((3 : ℤ) ^ K' - 1) * u) := by
                  rw [hu]; ring
                linarith
              have hcop' : IsCoprime ((2 : ℤ) ^ (M - 1)) u :=
                (Int.isCoprime_iff_gcd_eq_one.mpr hu_odd).symm
              exact hcop'.dvd_of_dvd_mul_right hdvd_prod
            have ih := two_pow_dvd_three_pow_sub_one_le_four_mul_aux K' hK'_pos (M - 1) hdvd_sub
            calc 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
              _ ≤ 2 * (4 * K') := Nat.mul_le_mul_left 2 ih
              _ = 4 * (K + 1) := by omega
        · have hnot4 : ¬ ((4 : ℤ) ∣ (3 : ℤ) ^ K' - 1) := by
            rw [show K' = 2 * j + 1 by omega]; exact four_nmid_three_pow_odd_sub_one j
          have hnot8 : ¬ ((8 : ℤ) ∣ (3 : ℤ) ^ K' + 1) := not_eight_dvd_three_pow_add_one K'
          have hnot16 : ¬ ((2 : ℤ) ^ 4 ∣ (3 : ℤ) ^ (K + 1) - 1) := by
            intro h16
            rw [hfac] at h16
            have hoddK' : (3 : ℤ) ^ K' % 2 = 1 := three_pow_mod_two K'
            have h2a : ((3 : ℤ) ^ K' - 1) % 4 = 2 := by
              have h4 : (3 : ℤ) ^ K' - 1 % 4 ≠ 0 := by omega
              have h4' : ¬ ((4 : ℤ) ∣ (3 : ℤ) ^ K' - 1) := hnot4
              have hm4 : ((3 : ℤ) ^ K' - 1) % 4 ≠ 0 := fun h => h4' (Int.dvd_of_emod_eq_zero h)
              omega
            have h2b : ((3 : ℤ) ^ K' + 1) % 8 = 4 := by
              have hm8 : ((3 : ℤ) ^ K' + 1) % 8 ≠ 0 := fun h => hnot8 (Int.dvd_of_emod_eq_zero h)
              omega
            obtain ⟨u, hu⟩ : (2 : ℤ) ∣ (3 : ℤ) ^ K' - 1 := Int.dvd_of_emod_eq_zero (by omega)
            obtain ⟨v, hv⟩ : (4 : ℤ) ∣ (3 : ℤ) ^ K' + 1 := Int.dvd_of_emod_eq_zero (by omega)
            have hu_odd : u % 2 = 1 := by omega
            have hv_odd : v % 2 = 1 := by omega
            rcases h16 with ⟨t, ht⟩
            have huv : 8 * (u * v) = 16 * t := by
              calc 8 * (u * v) = (2 * u) * (4 * v) := by ring
                _ = ((3 : ℤ) ^ K' - 1) * ((3 : ℤ) ^ K' + 1) := by rw [← hu, ← hv]
                _ = 16 * t := ht
            have heven : (u * v) % 2 = 0 := by omega
            have hprod_odd : (u * v) % 2 = 1 := by rw [Int.mul_emod, hu_odd, hv_odd]; norm_num
            omega
          have hM_le : M ≤ 3 := by
            by_contra hM4
            have hd4 : (2 : ℤ) ^ 4 ∣ (2 : ℤ) ^ M := pow_dvd_pow 2 (by omega)
            exact hnot16 (dvd_trans hd4 hdvd)
          calc 2 ^ M ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hM_le
            _ = 8 := by decide
            _ ≤ 4 * (K + 1) := by omega
      · have hnot4 : ¬ ((4 : ℤ) ∣ (3 : ℤ) ^ (K + 1) - 1) := by
          rw [show K + 1 = 2 * j + 1 by omega]; exact four_nmid_three_pow_odd_sub_one j
        have hM_le : M ≤ 1 := by
          by_contra hM2
          have hd2 : (2 : ℤ) ^ 2 ∣ (2 : ℤ) ^ M := pow_dvd_pow 2 (by omega)
          exact hnot4 (dvd_trans (by simpa using hd2) hdvd)
        calc 2 ^ M ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hM_le
          _ ≤ 4 * (K + 1) := by omega
termination_by K => K

/-- Elementary `2`-adic LTE bound: `2^M ∣ 3^K - 1` (`K ≥ 1`) implies `2^M ≤ 4 * K`. -/
lemma two_pow_dvd_three_pow_sub_one_le_four_mul {K M : ℕ} (hK : 1 ≤ K)
    (hdvd : (2 : ℤ) ^ M ∣ (3 : ℤ) ^ K - 1) : 2 ^ M ≤ 4 * K :=
  two_pow_dvd_three_pow_sub_one_le_four_mul_aux K hK M hdvd

private lemma four_mul_le_three_pow_add_one : ∀ d : ℕ, 4 * d ≤ 3 ^ d + 1
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | d + 3 => by
      have ih := four_mul_le_three_pow_add_one (d + 2)
      have h9 : 9 ≤ 3 ^ (d + 2) :=
        le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [pow_succ']
      omega

/-- **Unrestricted-`q` `2`-Adic LTE Pure-`3`-Power Extinction:**
across all `{2, 3}`-unit frequencies `|ξ| = 2^u * 3^d` and **unrestricted** cofactors `q₀ ≠ 0`,
any pure-`3`-power stubborn congruence `(3^(a+1)) * (± 3^v) - 2^(L - 3r) * q₀ = 2^u * 3^d`
forces `u = 0` and caps the modulus horizon logarithmically by `2^(L - 3r) ≤ max (3^d + 1) (4 * (a + 1 + v + 1))`. -/
theorem two_adic_lte_unrestricted_q_pure_three_pow_extinction
    {L r a v u d : ℕ} {εs q₀ : ℤ}
    (hrL : 3 * r < L) (hq0 : q₀ ≠ 0) (hεs : εs = 1 ∨ εs = -1)
    (hs_eq : srem (L - 3 * r) (proj3Residue L ((2 ^ u * 3 ^ d : ℕ) : ZMod (2 ^ L)) r a) =
      εs * (3 : ℤ) ^ v)
    (hcong : (3 : ℤ) ^ (a + 1) *
        srem (L - 3 * r) (proj3Residue L ((2 ^ u * 3 ^ d : ℕ) : ZMod (2 ^ L)) r a) -
      (2 : ℤ) ^ (L - 3 * r) * q₀ = ((2 ^ u * 3 ^ d : ℕ) : ℤ)) :
    u = 0 ∧ 2 ^ (L - 3 * r) ≤ max (3 ^ d + 1) (4 * (a + 1 + v + 1)) := by
  let M := L - 3 * r
  let A := a + 1 + v
  have hM_pos : 1 ≤ M := by dsimp [M]; omega
  have hlin : εs * (3 : ℤ) ^ A - (2 : ℤ) ^ M * q₀ = (2 : ℤ) ^ u * (3 : ℤ) ^ d := by
    rw [hs_eq] at hcong
    have hpow : (3 : ℤ) ^ (a + 1) * (εs * (3 : ℤ) ^ v) = εs * (3 : ℤ) ^ A := by
      dsimp [A]; rw [pow_add]; ring
    have hcast : ((2 ^ u * 3 ^ d : ℕ) : ℤ) = (2 : ℤ) ^ u * (3 : ℤ) ^ d := by push_cast; rfl
    linarith
  have hu0 : u = 0 := by
    by_contra hu_ne
    have h2_dvd_rhs : (2 : ℤ) ∣ (2 : ℤ) ^ u * (3 : ℤ) ^ d :=
      dvd_mul_of_dvd_left (dvd_trans (by decide : (2 : ℤ) ∣ 2 ^ 1) (pow_dvd_pow 2 (by omega))) _
    have h2_dvd_2M : (2 : ℤ) ∣ (2 : ℤ) ^ M * q₀ :=
      dvd_mul_of_dvd_left (dvd_trans (by decide : (2 : ℤ) ∣ 2 ^ 1) (pow_dvd_pow 2 hM_pos)) _
    have h2_dvd_3A : (2 : ℤ) ∣ εs * (3 : ℤ) ^ A := by
      have h1 : εs * (3 : ℤ) ^ A = (2 : ℤ) ^ M * q₀ + (2 : ℤ) ^ u * (3 : ℤ) ^ d := by linarith
      rw [h1]; exact dvd_add h2_dvd_2M h2_dvd_rhs
    have hodd : (3 : ℤ) ^ A % 2 = 1 := three_pow_mod_two A
    rcases hεs with rfl | rfl
    · rcases h2_dvd_3A with ⟨t, ht⟩; omega
    · rcases h2_dvd_3A with ⟨t, ht⟩; omega
  subst hu0
  have hlin' : εs * (3 : ℤ) ^ A - (2 : ℤ) ^ M * q₀ = (3 : ℤ) ^ d := by simpa using hlin
  have hcap : 2 ^ M ≤ max (3 ^ d + 1) (4 * (A + 1)) := by
    have hcop_pow : ∀ k : ℕ, IsCoprime ((3 : ℤ) ^ k) ((2 : ℤ) ^ M) := fun k =>
      IsCoprime.pow_right (IsCoprime.pow_left (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩))
    by_cases hAd : A ≤ d
    · have h3_dvd_d : (3 : ℤ) ^ A ∣ (3 : ℤ) ^ d :=
        ⟨(3 : ℤ) ^ (d - A), by rw [← pow_add]; congr 1; omega⟩
      have h3_dvd_2Mq : (3 : ℤ) ^ A ∣ (2 : ℤ) ^ M * q₀ := by
        have h1 : (2 : ℤ) ^ M * q₀ = εs * (3 : ℤ) ^ A - (3 : ℤ) ^ d := by linarith
        rw [h1]; exact dvd_sub (dvd_mul_left _ _) h3_dvd_d
      have h3_dvd_q : (3 : ℤ) ^ A ∣ q₀ := (hcop_pow A).dvd_of_dvd_mul_left h3_dvd_2Mq
      rcases h3_dvd_q with ⟨q', hq'⟩
      have hq'_ne : q' ≠ 0 := fun h => hq0 (by rw [hq', h, mul_zero])
      have hquot : εs - (2 : ℤ) ^ M * q' = (3 : ℤ) ^ (d - A) := by
        have h3ne : (3 : ℤ) ^ A ≠ 0 := pow_ne_zero A (by norm_num)
        apply mul_left_cancel₀ h3ne
        calc (3 : ℤ) ^ A * (εs - (2 : ℤ) ^ M * q') = εs * (3 : ℤ) ^ A - (2 : ℤ) ^ M * ((3 : ℤ) ^ A * q') := by ring
          _ = εs * (3 : ℤ) ^ A - (2 : ℤ) ^ M * q₀ := by rw [← hq']
          _ = (3 : ℤ) ^ d := hlin'
          _ = (3 : ℤ) ^ A * (3 : ℤ) ^ (d - A) := by rw [← pow_add]; congr 1; omega
      have h2Mq_le : (2 : ℤ) ^ M ≤ (3 : ℤ) ^ d + 1 := by
        have h1 : (2 : ℤ) ^ M * q' = εs - (3 : ℤ) ^ (d - A) := by linarith
        have h2 : |(2 : ℤ) ^ M * q'| ≤ |εs| + |(3 : ℤ) ^ (d - A)| := by rw [h1]; exact abs_sub _ _
        have hq1 : (1 : ℤ) ≤ |q'| := Int.one_le_abs hq'_ne
        have h2M_nn : (0 : ℤ) ≤ (2 : ℤ) ^ M := pow_nonneg (by norm_num) M
        have hmul : (2 : ℤ) ^ M ≤ |(2 : ℤ) ^ M * q'| := by
          rw [abs_mul, abs_of_nonneg h2M_nn]; exact le_mul_of_one_le_right h2M_nn hq1
        have hε1 : |εs| = 1 := by rcases hεs with rfl | rfl <;> simp
        have h3_nn : (0 : ℤ) ≤ (3 : ℤ) ^ (d - A) := pow_nonneg (by norm_num) _
        have hpow_le : (3 : ℤ) ^ (d - A) ≤ (3 : ℤ) ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le d A)
        rw [abs_of_nonneg h3_nn] at h2
        linarith
      exact le_trans (by exact_mod_cast h2Mq_le) (le_max_left _ _)
    · have hdA : d < A := by omega
      have h3_dvd_2Mq : (3 : ℤ) ^ d ∣ (2 : ℤ) ^ M * q₀ := by
        have h1 : (2 : ℤ) ^ M * q₀ = εs * (3 : ℤ) ^ A - (3 : ℤ) ^ d := by linarith
        rw [h1]
        have hdvdA : (3 : ℤ) ^ d ∣ εs * (3 : ℤ) ^ A :=
          dvd_mul_of_dvd_right ⟨(3 : ℤ) ^ (A - d), by rw [← pow_add]; congr 1; omega⟩ εs
        exact dvd_sub hdvdA dvd_rfl
      have h3_dvd_q : (3 : ℤ) ^ d ∣ q₀ := (hcop_pow d).dvd_of_dvd_mul_left h3_dvd_2Mq
      rcases h3_dvd_q with ⟨q', hq'⟩
      have hquot : εs * (3 : ℤ) ^ (A - d) - (2 : ℤ) ^ M * q' = 1 := by
        have h3ne : (3 : ℤ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
        apply mul_left_cancel₀ h3ne
        calc (3 : ℤ) ^ d * (εs * (3 : ℤ) ^ (A - d) - (2 : ℤ) ^ M * q')
            = εs * ((3 : ℤ) ^ d * (3 : ℤ) ^ (A - d)) - (2 : ℤ) ^ M * ((3 : ℤ) ^ d * q') := by ring
          _ = εs * (3 : ℤ) ^ A - (2 : ℤ) ^ M * q₀ := by rw [← pow_add, Nat.add_sub_cancel' hdA.le, ← hq']
          _ = (3 : ℤ) ^ d * 1 := by rw [hlin', mul_one]
      rcases hεs with rfl | rfl
      · have hdvd2M : (2 : ℤ) ^ M ∣ (3 : ℤ) ^ (A - d) - 1 := ⟨q', by linarith⟩
        exact le_trans ((two_pow_dvd_three_pow_sub_one_le_four_mul (by omega : 1 ≤ A - d) hdvd2M).trans
          (by omega : 4 * (A - d) ≤ 4 * (A + 1))) (le_max_right _ _)
      · have hdvd2M : (2 : ℤ) ^ M ∣ (3 : ℤ) ^ (A - d) + 1 := ⟨-q', by linarith⟩
        have hM_le2 : M ≤ 2 := by
          by_contra hM3
          have h8 : (8 : ℤ) ∣ (2 : ℤ) ^ M := by
            have := pow_dvd_pow (2 : ℤ) (by omega : 3 ≤ M); simpa [show (2 : ℤ) ^ 3 = 8 by norm_num] using this
          exact not_eight_dvd_three_pow_add_one (A - d) (dvd_trans h8 hdvd2M)
        exact le_trans ((Nat.pow_le_pow_right (by decide) hM_le2).trans (by omega : 2 ^ 2 ≤ 4 * (A + 1)))
          (le_max_right _ _)
  exact ⟨rfl, hcap⟩

/-! ## 2. Unconditional `κ = 9` Equal-Cofactor Two-Logarithm Pinch -/

/-- **Unconditional `κ = 9` Equal-Cofactor Pinch:** whenever `|m_s| = |m_q|` (`m_s ≠ 0`) and
`1 ≤ A ∨ 1 ≤ B`, `TwoLogWuPadeKappa9` gives a polynomial-gap Ridout pinch unconditionally. -/
theorem equal_cofactor_ridout_pinch_kappa9_unconditional :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ (m_s m_q : ℤ), m_s ≠ 0 → m_s.natAbs = m_q.natAbs → ∀ (A B : ℕ), 1 ≤ A ∨ 1 ≤ B →
        (((|(3 : ℤ) ^ A * m_s - (2 : ℤ) ^ B * m_q| : ℤ) : ℝ) * (|m_s| * |m_q| : ℝ)) ≥
          (max ((3 : ℝ) ^ A * |(m_s : ℝ)|) ((2 : ℝ) ^ B * |(m_q : ℝ)|)) /
            (C₉ * ((max A B : ℕ) : ℝ) ^ 9) := by
  obtain ⟨C₀, hmeas⟩ := CollatzAnalytic.TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional
  have hC0_pos : 0 < C₀ := hmeas.2.1
  have hC0_ge1 : (1 : ℝ) ≤ C₀ := by
    have h1 := hmeas.2.2 1 1 le_rfl le_rfl
    have hlog_lt : |Real.log 2 - Real.log 3| < 1 := by
      have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1' : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
      have h32 : Real.log 3 - Real.log 2 = Real.log (3 / 2) := (Real.log_div (by norm_num) (by norm_num)).symm
      have hlog_ub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h1'), h32]; linarith
    have hpos_m : 0 < |Real.log 2 - Real.log 3| :=
      abs_pos.mpr (sub_ne_zero.mpr (Real.log_lt_log (by norm_num) (by norm_num)).ne)
    have h1' : (1 : ℝ) ≤ |Real.log 2 - Real.log 3| * C₀ := by simpa using h1
    nlinarith [hlog_lt, h1', hC0_pos]
  refine ⟨2 * C₀, by positivity, fun m_s m_q hms heq A B hAB => ?_⟩
  let k : ℝ := |(m_s : ℝ)|
  have hk_ge1 : 1 ≤ k := by dsimp [k]; exact_mod_cast Int.one_le_abs hms
  have hmq_abs : |(m_q : ℝ)| = k := by
    dsimp [k]; rw [← Int.cast_abs, ← Int.cast_abs, show |m_q| = |m_s| by
      rw [← Int.natCast_natAbs m_q, ← Int.natCast_natAbs m_s, heq]]
  have hM_pos : 1 ≤ max A B := by omega
  have hden_ge1 : (1 : ℝ) ≤ (2 * C₀) * ((max A B : ℕ) : ℝ) ^ 9 := by
    have h1 : (1 : ℝ) ≤ ((max A B : ℕ) : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hM_pos)
    nlinarith
  have hden_pos : (0 : ℝ) < (2 * C₀) * ((max A B : ℕ) : ℝ) ^ 9 := by linarith
  have hmax_eq : max ((3 : ℝ) ^ A * |(m_s : ℝ)|) ((2 : ℝ) ^ B * |(m_q : ℝ)|) = max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) * k := by
    rw [hmq_abs]; exact (max_mul_of_nonneg ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) (by positivity)).symm
  have hk2_eq : ((|m_s| * |m_q| : ℤ) : ℝ) = k * k := by
    push_cast; rw [hmq_abs]
  have hmax_nn : 0 ≤ max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) := le_max_of_le_left (by positivity)
  have hgap : max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) / ((2 * C₀) * ((max A B : ℕ) : ℝ) ^ 9) ≤ |((3 : ℝ) ^ A - (2 : ℝ) ^ B)| := by
    by_cases hle : max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) ≤ 2 * min ((3 : ℝ) ^ A) ((2 : ℝ) ^ B)
    · have hk9 := abs_pow3_sub_pow2_ge_kappa9 hmeas hC0_ge1 hAB
      have hdiv_le : max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) / ((2 * C₀) * ((max A B : ℕ) : ℝ) ^ 9) ≤
          min ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) / (C₀ * ((max A B : ℕ) : ℝ) ^ 9) := by
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        have hM_posR : (0 : ℝ) < C₀ * ((max A B : ℕ) : ℝ) ^ 9 := by positivity
        calc max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) * (C₀ * ((max A B : ℕ) : ℝ) ^ 9)
            ≤ (2 * min ((3 : ℝ) ^ A) ((2 : ℝ) ^ B)) * (C₀ * ((max A B : ℕ) : ℝ) ^ 9) :=
              mul_le_mul_of_nonneg_right hle hM_posR.le
          _ = min ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) * ((2 * C₀) * ((max A B : ℕ) : ℝ) ^ 9) := by ring
      exact hdiv_le.trans hk9
    · push Not at hle
      have htri : max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) - min ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) ≤ |((3 : ℝ) ^ A - (2 : ℝ) ^ B)| := by
        rcases le_or_gt ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) with h1 | h2
        · rw [max_eq_right h1, min_eq_left h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
        · rw [max_eq_left h2.le, min_eq_right h2.le, abs_of_nonneg (sub_nonneg.mpr h2.le)]
      have hhalf : max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) / ((2 * C₀) * ((max A B : ℕ) : ℝ) ^ 9) ≤
          max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) / 2 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]
        have h2_le : (2 : ℝ) ≤ (2 * C₀) * ((max A B : ℕ) : ℝ) ^ 9 := by
          have : (1 : ℝ) ≤ ((max A B : ℕ) : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hM_pos)
          nlinarith
        exact mul_le_mul_of_nonneg_left h2_le hmax_nn
      exact hhalf.trans (le_trans (by linarith) htri)
  rw [ge_iff_le, hmax_eq]
  have hcast_diff : (((|(3 : ℤ) ^ A * m_s - (2 : ℤ) ^ B * m_q| : ℤ) : ℝ) * (|m_s| * |m_q| : ℝ)) =
      |(3 : ℝ) ^ A * (m_s : ℝ) - (2 : ℝ) ^ B * (m_q : ℝ)| * (k * k) := by
    push_cast; rw [hmq_abs]
  rw [hcast_diff]
  have hk3_ge : k ≤ k * (k * k) := by nlinarith
  rcases Int.natAbs_eq_natAbs_iff.mp heq with rfl | hneg
  · have hmul_eq : |(3 : ℝ) ^ A * (m_s : ℝ) - (2 : ℝ) ^ B * (m_s : ℝ)| = |((3 : ℝ) ^ A - (2 : ℝ) ^ B)| * k := by
      rw [show (3 : ℝ) ^ A * (m_s : ℝ) - (2 : ℝ) ^ B * (m_s : ℝ) = ((3 : ℝ) ^ A - (2 : ℝ) ^ B) * (m_s : ℝ) by ring, abs_mul]
    rw [hmul_eq]
    calc (max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) * k) / ((2 * C₀) * ((max A B : ℕ) : ℝ) ^ 9)
        = (max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) / ((2 * C₀) * ((max A B : ℕ) : ℝ) ^ 9)) * k := by ring
      _ ≤ |((3 : ℝ) ^ A - (2 : ℝ) ^ B)| * k := mul_le_mul_of_nonneg_right hgap (by positivity)
      _ ≤ |((3 : ℝ) ^ A - (2 : ℝ) ^ B)| * (k * (k * k)) := mul_le_mul_of_nonneg_left hk3_ge (abs_nonneg _)
      _ = |((3 : ℝ) ^ A - (2 : ℝ) ^ B)| * k * (k * k) := by ring
  · have hnegR : (m_q : ℝ) = -(m_s : ℝ) := by exact_mod_cast (by linarith : m_q = -m_s)
    have hsum_eq : |(3 : ℝ) ^ A * (m_s : ℝ) - (2 : ℝ) ^ B * (m_q : ℝ)| = ((3 : ℝ) ^ A + (2 : ℝ) ^ B) * k := by
      rw [hnegR, show (3 : ℝ) ^ A * (m_s : ℝ) - (2 : ℝ) ^ B * -(m_s : ℝ) = ((3 : ℝ) ^ A + (2 : ℝ) ^ B) * (m_s : ℝ) by ring,
        abs_mul, abs_of_pos (by positivity)]
    have hmax_le_sum : max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) ≤ (3 : ℝ) ^ A + (2 : ℝ) ^ B :=
      max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    have hdiv_le : max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) / ((2 * C₀) * ((max A B : ℕ) : ℝ) ^ 9) ≤
        max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) := div_le_self hmax_nn hden_ge1
    rw [hsum_eq]
    calc (max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) * k) / ((2 * C₀) * ((max A B : ℕ) : ℝ) ^ 9)
        = (max ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) / ((2 * C₀) * ((max A B : ℕ) : ℝ) ^ 9)) * k := by ring
      _ ≤ ((3 : ℝ) ^ A + (2 : ℝ) ^ B) * k := mul_le_mul_of_nonneg_right (hdiv_le.trans hmax_le_sum) (by positivity)
      _ ≤ ((3 : ℝ) ^ A + (2 : ℝ) ^ B) * (k * (k * k)) := mul_le_mul_of_nonneg_left hk3_ge (by positivity)
      _ = ((3 : ℝ) ^ A + (2 : ℝ) ^ B) * k * (k * k) := by ring

/-! ## 3. Projective `{∞, 2, 3}` Roth-Ridout Triad Equivalence -/

/-- **Coprime Projective `{∞, 2, 3}` Roth-Ridout Triad Hypothesis:**
for all coprime nonzero `P ≠ Q : ℤ`, `|P - Q| / (3^v₃(P) * 2^v₂(Q)) ≥ C_ε * max(|P|, |Q|)^(-1 - ε)`. -/
def RidoutProjectiveTriadHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
    ∀ (P Q : ℤ), P ≠ 0 → Q ≠ 0 → P ≠ Q → Int.gcd P Q = 1 →
      (((|P - Q| : ℤ) : ℝ) /
        ((3 : ℝ) ^ (padicValNat 3 P.natAbs) * (2 : ℝ) ^ (padicValNat 2 Q.natAbs))) ≥
        C_ε * (max |(P : ℝ)| |(Q : ℝ)|) ^ (-(1 : ℝ) - ε)

private lemma pow_padicValNat_dvd_self {p n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0) :
    p ^ padicValNat p n ∣ n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hn).mpr le_rfl

private lemma le_padicValNat_of_pow_dvd {p A n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0)
    (hdvd : p ^ A ∣ n) : A ≤ padicValNat p n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le hn).mp hdvd

private lemma padicValNat_le_add_of_dvd_mul {p A d u : ℕ} (hp : Nat.Prime p)
    (hd : d ≠ 0) (hu : u ≠ 0) (hdvd : p ^ A ∣ d * u) :
    A ≤ padicValNat p d + padicValNat p u := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := le_padicValNat_of_pow_dvd hp (Nat.mul_ne_zero hd hu) hdvd
  simp only [Nat.padicValNat_def] at h1 ⊢
  rwa [Nat.multiplicity_mul hd hu] at h1

private lemma int_gcd_div_eq_one {X Y : ℤ} (hX : X ≠ 0) :
    let d : ℤ := (Int.gcd X Y : ℤ)
    Int.gcd (X / d) (Y / d) = 1 := by
  intro d
  have hd_nat : Int.gcd X Y ≠ 0 := by intro h; exact hX (Int.gcd_eq_zero_iff.mp h).1
  have hd_dvdX : d ∣ X := Int.gcd_dvd_left X Y
  have hd_dvdY : d ∣ Y := Int.gcd_dvd_right X Y
  set P := X / d; set Q := Y / d
  have hXP : d * P = X := Int.mul_ediv_cancel' hd_dvdX
  have hYQ : d * Q = Y := Int.mul_ediv_cancel' hd_dvdY
  set g := Int.gcd P Q
  have hdg_dvdX : Int.gcd X Y * g ∣ X.natAbs := by
    have : X.natAbs = Int.gcd X Y * P.natAbs := by
      have h := congrArg Int.natAbs hXP; rw [Int.natAbs_mul, Int.natAbs_natCast] at h; exact h.symm
    rw [this]; exact Nat.mul_dvd_mul_left _ (Int.natCast_dvd.mp (Int.gcd_dvd_left P Q))
  have hdg_dvdY : Int.gcd X Y * g ∣ Y.natAbs := by
    have : Y.natAbs = Int.gcd X Y * Q.natAbs := by
      have h := congrArg Int.natAbs hYQ; rw [Int.natAbs_mul, Int.natAbs_natCast] at h; exact h.symm
    rw [this]; exact Nat.mul_dvd_mul_left _ (Int.natCast_dvd.mp (Int.gcd_dvd_right P Q))
  have hdg_dvd : Int.gcd X Y * g ∣ Int.gcd X Y := Nat.dvd_gcd hdg_dvdX hdg_dvdY
  have hg1 : g ∣ 1 := (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hd_nat)).mp (by simpa using hdg_dvd)
  exact Nat.dvd_one.mp hg1

/-- **Projective `{∞, 2, 3}` Roth-Ridout Equivalence:**
the coprime projective triad inequality `|P - Q| / (3^v₃(P) * 2^v₂(Q)) ≥ C_ε * max(|P|, |Q|)^(-1 - ε)`
holds if and only if `RidoutTwoThreePinchHypothesis` holds for all nonzero cofactors `(m_s, m_q)`. -/
theorem ridout_projective_triad_iff_two_three_pinch :
    RidoutProjectiveTriadHypothesis ↔ RidoutTwoThreePinchHypothesis := by
  constructor
  · intro htriad ε hε
    obtain ⟨C_ε, hCpos, hP⟩ := htriad ε hε
    refine ⟨min (1 / 2 : ℝ) (C_ε / 4), lt_min (by norm_num) (by positivity), fun m_s m_q hms hmq A B hneq => ?_⟩
    let X : ℤ := (3 : ℤ) ^ A * m_s
    let Y : ℤ := (2 : ℤ) ^ B * m_q
    have hX_ne : X ≠ 0 := mul_ne_zero (pow_ne_zero A (by norm_num)) hms
    have hY_ne : Y ≠ 0 := mul_ne_zero (pow_ne_zero B (by norm_num)) hmq
    have hX_absR : |(X : ℝ)| = (3 : ℝ) ^ A * |(m_s : ℝ)| := by dsimp [X]; push_cast; rw [abs_mul, abs_of_pos (by positivity)]
    have hY_absR : |(Y : ℝ)| = (2 : ℝ) ^ B * |(m_q : ℝ)| := by dsimp [Y]; push_cast; rw [abs_mul, abs_of_pos (by positivity)]
    let M_XY : ℝ := max ((3 : ℝ) ^ A * |(m_s : ℝ)|) ((2 : ℝ) ^ B * |(m_q : ℝ)|)
    have hMXY_eq : M_XY = max |(X : ℝ)| |(Y : ℝ)| := by dsimp [M_XY]; rw [hX_absR, hY_absR]
    have hms1 : (1 : ℝ) ≤ |(m_s : ℝ)| := by exact_mod_cast Int.one_le_abs hms
    have hmq1 : (1 : ℝ) ≤ |(m_q : ℝ)| := by exact_mod_cast Int.one_le_abs hmq
    have hMXY_ge1 : 1 ≤ M_XY := le_trans (by
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ A := one_le_pow₀ (by norm_num)
      nlinarith) (le_max_left _ _)
    have hMXY_pos : 0 < M_XY := by linarith
    have hcast_lhs : (((|(3 : ℤ) ^ A * m_s - (2 : ℤ) ^ B * m_q| : ℤ) : ℝ) * (|m_s| * |m_q| : ℝ)) =
        |(X - Y : ℝ)| * (|(m_s : ℝ)| * |(m_q : ℝ)|) := by
      dsimp [X, Y]; push_cast; rfl
    rw [ge_iff_le, hcast_lhs]
    by_cases hbig : M_XY / 2 ≤ |(X - Y : ℝ)|
    · have hpow_le : M_XY ^ (1 - ε) ≤ M_XY := by
        have h := Real.rpow_le_rpow_of_exponent_le hMXY_ge1 (show (1 - ε : ℝ) ≤ 1 by linarith)
        simpa using h
      calc min (1 / 2 : ℝ) (C_ε / 4) * M_XY ^ (1 - ε)
          ≤ (1 / 2 : ℝ) * M_XY ^ (1 - ε) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ (1 / 2 : ℝ) * M_XY := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        _ = M_XY / 2 := by ring
        _ ≤ |(X - Y : ℝ)| := hbig
        _ ≤ |(X - Y : ℝ)| * (|(m_s : ℝ)| * |(m_q : ℝ)|) :=
            le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
    · push Not at hbig
      have hX_ge : M_XY / 2 ≤ |(X : ℝ)| := by
        rcases le_or_gt |(X : ℝ)| |(Y : ℝ)| with hxy | hyx
        · have hMY : M_XY = |(Y : ℝ)| := by rw [hMXY_eq, max_eq_right hxy]
          have htri : |(Y : ℝ)| - |(X : ℝ)| ≤ |(X - Y : ℝ)| := by
            have := abs_sub_abs_le_abs_sub (Y : ℝ) (X : ℝ)
            rwa [abs_sub_comm (Y : ℝ) (X : ℝ)] at this
          linarith
        · have hMX : M_XY = |(X : ℝ)| := by rw [hMXY_eq, max_eq_left hyx.le]
          linarith
      have hY_ge : M_XY / 2 ≤ |(Y : ℝ)| := by
        rcases le_or_gt |(X : ℝ)| |(Y : ℝ)| with hxy | hyx
        · have hMY : M_XY = |(Y : ℝ)| := by rw [hMXY_eq, max_eq_right hxy]
          linarith
        · have hMX : M_XY = |(X : ℝ)| := by rw [hMXY_eq, max_eq_left hyx.le]
          have htri : |(X : ℝ)| - |(Y : ℝ)| ≤ |(X - Y : ℝ)| := abs_sub_abs_le_abs_sub (X : ℝ) (Y : ℝ)
          linarith
      let d_nat := Int.gcd X Y
      have hd_pos_nat : 1 ≤ d_nat := Nat.pos_of_ne_zero (fun h => hX_ne (Int.gcd_eq_zero_iff.mp h).1)
      let d : ℤ := (d_nat : ℤ)
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by dsimp [d]; exact_mod_cast hd_pos_nat
      have hd_posR : (0 : ℝ) < (d : ℝ) := by linarith
      let P : ℤ := X / d
      let Q : ℤ := Y / d
      have hd_dvdX : d ∣ X := Int.gcd_dvd_left X Y
      have hd_dvdY : d ∣ Y := Int.gcd_dvd_right X Y
      have hXP : d * P = X := Int.mul_ediv_cancel' hd_dvdX
      have hYQ : d * Q = Y := Int.mul_ediv_cancel' hd_dvdY
      have hP_ne : P ≠ 0 := fun h => hX_ne (by rw [← hXP, h, mul_zero])
      have hQ_ne : Q ≠ 0 := fun h => hY_ne (by rw [← hYQ, h, mul_zero])
      have hPQ_ne : P ≠ Q := fun h => hneq (by change X = Y; rw [← hXP, ← hYQ, h])
      have hPQ_cop : Int.gcd P Q = 1 := int_gcd_div_eq_one hX_ne
      have htri_PQ := hP P Q hP_ne hQ_ne hPQ_ne hPQ_cop
      let a_P := padicValNat 3 P.natAbs
      let b_Q := padicValNat 2 Q.natAbs
      let M_PQ : ℝ := max |(P : ℝ)| |(Q : ℝ)|
      have hX_abs_dP : |(X : ℝ)| = (d : ℝ) * |(P : ℝ)| := by
        rw [← hXP]; push_cast; rw [abs_mul, abs_of_pos hd_posR]
      have hY_abs_dQ : |(Y : ℝ)| = (d : ℝ) * |(Q : ℝ)| := by
        rw [← hYQ]; push_cast; rw [abs_mul, abs_of_pos hd_posR]
      have hXY_abs_dPQ : |(X - Y : ℝ)| = (d : ℝ) * |(P - Q : ℝ)| := by
        rw [show (X - Y : ℝ) = ((d * (P - Q) : ℤ) : ℝ) by rw [← hXP, ← hYQ]; push_cast; ring]
        push_cast; rw [abs_mul, abs_of_pos hd_posR]
      have hMXY_dMPQ : M_XY = (d : ℝ) * M_PQ := by
        rw [hMXY_eq, hX_abs_dP, hY_abs_dQ]; exact (mul_max_of_nonneg |(P : ℝ)| |(Q : ℝ)| hd_posR.le).symm
      have hP_ge : M_PQ / 2 ≤ |(P : ℝ)| := by nlinarith
      have hQ_ge : M_PQ / 2 ≤ |(Q : ℝ)| := by nlinarith
      have hMPQ_ge1 : 1 ≤ M_PQ := by
        have : (1 : ℝ) ≤ |(P : ℝ)| := by exact_mod_cast Int.one_le_abs hP_ne
        exact le_trans this (le_max_left _ _)
      have hMPQ_pos : 0 < M_PQ := by linarith
      have hd_23_le : (3 : ℝ) ^ A * (2 : ℝ) ^ B ≤ (d : ℝ) * (3 : ℝ) ^ a_P * (2 : ℝ) ^ b_Q := by
        have hd0 : d_nat ≠ 0 := by omega
        have hPnat0 : P.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hP_ne
        have hQnat0 : Q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hQ_ne
        have hXnat : X.natAbs = d_nat * P.natAbs := by
          have h := congrArg Int.natAbs hXP; rw [Int.natAbs_mul, Int.natAbs_natCast] at h; exact h.symm
        have hYnat : Y.natAbs = d_nat * Q.natAbs := by
          have h := congrArg Int.natAbs hYQ; rw [Int.natAbs_mul, Int.natAbs_natCast] at h; exact h.symm
        have h3A_dvd : 3 ^ A ∣ d_nat * P.natAbs := by
          rw [← hXnat]; refine ⟨m_s.natAbs, ?_⟩
          have h : X.natAbs = 3 ^ A * m_s.natAbs := by
            dsimp [X]; rw [Int.natAbs_mul, show ((3 : ℤ) ^ A).natAbs = 3 ^ A by simp]
          exact h
        have h2B_dvd : 2 ^ B ∣ d_nat * Q.natAbs := by
          rw [← hYnat]; refine ⟨m_q.natAbs, ?_⟩
          have h : Y.natAbs = 2 ^ B * m_q.natAbs := by
            dsimp [Y]; rw [Int.natAbs_mul, show ((2 : ℤ) ^ B).natAbs = 2 ^ B by simp]
          exact h
        have hA_le := padicValNat_le_add_of_dvd_mul (by decide : Nat.Prime 3) hd0 hPnat0 h3A_dvd
        have hB_le := padicValNat_le_add_of_dvd_mul (by decide : Nat.Prime 2) hd0 hQnat0 h2B_dvd
        have hd3_dvd : 3 ^ padicValNat 3 d_nat ∣ d_nat := pow_padicValNat_dvd_self (by decide) hd0
        have hd2_dvd : 2 ^ padicValNat 2 d_nat ∣ d_nat := pow_padicValNat_dvd_self (by decide) hd0
        have hcop23 : Nat.Coprime (3 ^ padicValNat 3 d_nat) (2 ^ padicValNat 2 d_nat) :=
          (by decide : Nat.Coprime 3 2).pow _ _
        have hmul_dvd : 3 ^ padicValNat 3 d_nat * 2 ^ padicValNat 2 d_nat ∣ d_nat :=
          hcop23.mul_dvd_of_dvd_of_dvd hd3_dvd hd2_dvd
        have hmul_le : 3 ^ padicValNat 3 d_nat * 2 ^ padicValNat 2 d_nat ≤ d_nat :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hmul_dvd
        have hnat_le : 3 ^ A * 2 ^ B ≤ d_nat * 3 ^ a_P * 2 ^ b_Q := by
          calc 3 ^ A * 2 ^ B
              ≤ 3 ^ (padicValNat 3 d_nat + a_P) * 2 ^ (padicValNat 2 d_nat + b_Q) :=
                Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hA_le)
                  (Nat.pow_le_pow_right (by decide) hB_le)
            _ = (3 ^ padicValNat 3 d_nat * 2 ^ padicValNat 2 d_nat) * 3 ^ a_P * 2 ^ b_Q := by
                rw [pow_add, pow_add]; ring
            _ ≤ d_nat * 3 ^ a_P * 2 ^ b_Q := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul_le)
        rw [show (d : ℝ) = (d_nat : ℝ) by rfl]; exact_mod_cast hnat_le
      have h32_pos : (0 : ℝ) < (3 : ℝ) ^ A * (2 : ℝ) ^ B := by positivity
      have hab_pos : (0 : ℝ) < (3 : ℝ) ^ a_P * (2 : ℝ) ^ b_Q := by positivity
      have hPQ_lb : C_ε * M_PQ ^ (-(1 : ℝ) - ε) * ((3 : ℝ) ^ a_P * (2 : ℝ) ^ b_Q) ≤ |(P - Q : ℝ)| := by
        rw [ge_iff_le] at htri_PQ
        have h1 : C_ε * M_PQ ^ (-(1 : ℝ) - ε) ≤ |(P - Q : ℝ)| / ((3 : ℝ) ^ a_P * (2 : ℝ) ^ b_Q) := by
          simpa using htri_PQ
        exact (le_div_iff₀ hab_pos).mp h1
      have hPQ_prod : M_PQ ^ (2 : ℝ) / 4 ≤ |(P : ℝ)| * |(Q : ℝ)| := by
        rw [show M_PQ ^ (2 : ℝ) = M_PQ * M_PQ by rw [Real.rpow_two]; ring]
        nlinarith [mul_le_mul hP_ge hQ_ge (by linarith) (by linarith)]
      have hLHS_mul : |(X - Y : ℝ)| * (|(m_s : ℝ)| * |(m_q : ℝ)|) * ((3 : ℝ) ^ A * (2 : ℝ) ^ B) =
          (d : ℝ) ^ 3 * |(P - Q : ℝ)| * (|(P : ℝ)| * |(Q : ℝ)|) := by
        have h1 : |(m_s : ℝ)| * (3 : ℝ) ^ A = (d : ℝ) * |(P : ℝ)| := by rw [mul_comm, ← hX_absR, hX_abs_dP]
        have h2 : |(m_q : ℝ)| * (2 : ℝ) ^ B = (d : ℝ) * |(Q : ℝ)| := by rw [mul_comm, ← hY_absR, hY_abs_dQ]
        calc |(X - Y : ℝ)| * (|(m_s : ℝ)| * |(m_q : ℝ)|) * ((3 : ℝ) ^ A * (2 : ℝ) ^ B)
            = |(X - Y : ℝ)| * ((|(m_s : ℝ)| * (3 : ℝ) ^ A) * (|(m_q : ℝ)| * (2 : ℝ) ^ B)) := by ring
          _ = ((d : ℝ) * |(P - Q : ℝ)|) * (((d : ℝ) * |(P : ℝ)|) * ((d : ℝ) * |(Q : ℝ)|)) := by
              rw [hXY_abs_dPQ, h1, h2]
          _ = (d : ℝ) ^ 3 * |(P - Q : ℝ)| * (|(P : ℝ)| * |(Q : ℝ)|) := by ring
      have hd_pow : (d : ℝ) ^ (1 - ε) ≤ (d : ℝ) ^ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le hd_ge1 (show (1 - ε : ℝ) ≤ 2 by linarith)
        simpa [Real.rpow_two] using h
      have hM_bal : M_PQ ^ (-(1 : ℝ) - ε) * M_PQ ^ (2 : ℝ) = M_PQ ^ (1 - ε) := by
        rw [← Real.rpow_add hMPQ_pos]; congr 1; ring
      have hMXY_split : M_XY ^ (1 - ε) = (d : ℝ) ^ (1 - ε) * M_PQ ^ (1 - ε) := by
        rw [hMXY_dMPQ, Real.mul_rpow hd_posR.le hMPQ_pos.le]
      have hchain : (C_ε / 4) * M_XY ^ (1 - ε) * ((3 : ℝ) ^ A * (2 : ℝ) ^ B) ≤
          |(X - Y : ℝ)| * (|(m_s : ℝ)| * |(m_q : ℝ)|) * ((3 : ℝ) ^ A * (2 : ℝ) ^ B) := by
        rw [hLHS_mul]
        calc (C_ε / 4) * M_XY ^ (1 - ε) * ((3 : ℝ) ^ A * (2 : ℝ) ^ B)
            ≤ (C_ε / 4) * M_XY ^ (1 - ε) * ((d : ℝ) * ((3 : ℝ) ^ a_P * (2 : ℝ) ^ b_Q)) := by
                exact mul_le_mul_of_nonneg_left (by linarith [hd_23_le]) (by positivity)
          _ = (C_ε / 4) * ((d : ℝ) * (d : ℝ) ^ (1 - ε) * M_PQ ^ (1 - ε)) * ((3 : ℝ) ^ a_P * (2 : ℝ) ^ b_Q) := by
                rw [hMXY_split]; ring
          _ ≤ (C_ε / 4) * ((d : ℝ) * (d : ℝ) ^ 2 * M_PQ ^ (1 - ε)) * ((3 : ℝ) ^ a_P * (2 : ℝ) ^ b_Q) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_pow hd_posR.le) (by positivity)
          _ = (d : ℝ) ^ 3 * (C_ε * M_PQ ^ (-(1 : ℝ) - ε) * ((3 : ℝ) ^ a_P * (2 : ℝ) ^ b_Q)) * (M_PQ ^ (2 : ℝ) / 4) := by
                rw [← hM_bal]; ring
          _ ≤ (d : ℝ) ^ 3 * |(P - Q : ℝ)| * (|(P : ℝ)| * |(Q : ℝ)|) := by
                exact mul_le_mul (mul_le_mul_of_nonneg_left hPQ_lb (by positivity)) hPQ_prod (by positivity) (by positivity)
      have hC_step : (C_ε / 4) * M_XY ^ (1 - ε) ≤ |(X - Y : ℝ)| * (|(m_s : ℝ)| * |(m_q : ℝ)|) :=
        le_of_mul_le_mul_right hchain h32_pos
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hC_step
  · intro hpinch ε hε
    obtain ⟨C_ε, hCpos, hP⟩ := hpinch ε hε
    refine ⟨C_ε, hCpos, fun P Q hP_ne hQ_ne hPQ_ne _hcop => ?_⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    let A := padicValNat 3 P.natAbs
    let B := padicValNat 2 Q.natAbs
    let m_s : ℤ := P / (3 : ℤ) ^ A
    let m_q : ℤ := Q / (2 : ℤ) ^ B
    have h3_dvd : (3 : ℤ) ^ A ∣ P := Int.natCast_dvd.mpr (pow_padicValNat_dvd_self (by decide) (Int.natAbs_ne_zero.mpr hP_ne))
    have h2_dvd : (2 : ℤ) ^ B ∣ Q := Int.natCast_dvd.mpr (pow_padicValNat_dvd_self (by decide) (Int.natAbs_ne_zero.mpr hQ_ne))
    have hmP : (3 : ℤ) ^ A * m_s = P := Int.mul_ediv_cancel' h3_dvd
    have hmQ : (2 : ℤ) ^ B * m_q = Q := Int.mul_ediv_cancel' h2_dvd
    have hms_ne : m_s ≠ 0 := fun h => hP_ne (by rw [← hmP, h, mul_zero])
    have hmq_ne : m_q ≠ 0 := fun h => hQ_ne (by rw [← hmQ, h, mul_zero])
    have hneq : (3 : ℤ) ^ A * m_s ≠ (2 : ℤ) ^ B * m_q := by rw [hmP, hmQ]; exact hPQ_ne
    have hp := hP m_s m_q hms_ne hmq_ne A B hneq
    rw [hmP, hmQ] at hp
    have hp' : C_ε * (max ((3 : ℝ) ^ A * |(m_s : ℝ)|) ((2 : ℝ) ^ B * |(m_q : ℝ)|)) ^ (1 - ε) ≤
        |(P - Q : ℝ)| * (|(m_s : ℝ)| * |(m_q : ℝ)|) := by
      simpa using hp
    have hP_eqR : |(P : ℝ)| = (3 : ℝ) ^ A * |(m_s : ℝ)| := by
      rw [← hmP]; push_cast; rw [abs_mul, abs_of_pos (by positivity)]
    have hQ_eqR : |(Q : ℝ)| = (2 : ℝ) ^ B * |(m_q : ℝ)| := by
      rw [← hmQ]; push_cast; rw [abs_mul, abs_of_pos (by positivity)]
    rw [← hP_eqR, ← hQ_eqR] at hp'
    let M : ℝ := max |(P : ℝ)| |(Q : ℝ)|
    have hM_ge1 : 1 ≤ M := le_trans (by exact_mod_cast Int.one_le_abs hP_ne) (le_max_left _ _)
    have hM_pos : 0 < M := by linarith
    have hM2_pos : 0 < M ^ (2 : ℝ) := Real.rpow_pos_of_pos hM_pos 2
    have hPQ_le_M2 : |(P : ℝ)| * |(Q : ℝ)| ≤ M ^ (2 : ℝ) := by
      have hsq : |(P : ℝ)| * |(Q : ℝ)| ≤ M * M :=
        mul_le_mul (le_max_left |(P : ℝ)| |(Q : ℝ)|) (le_max_right |(P : ℝ)| |(Q : ℝ)|) (abs_nonneg _) hM_pos.le
      calc |(P : ℝ)| * |(Q : ℝ)| ≤ M * M := hsq
        _ = M ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    have h32_pos : (0 : ℝ) < (3 : ℝ) ^ A * (2 : ℝ) ^ B := by positivity
    have hbal : M ^ (1 - ε) = M ^ (-(1 : ℝ) - ε) * M ^ (2 : ℝ) := by
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    have hprod_eq : |(P - Q : ℝ)| * (|(m_s : ℝ)| * |(m_q : ℝ)|) * ((3 : ℝ) ^ A * (2 : ℝ) ^ B) =
        |(P - Q : ℝ)| * (|(P : ℝ)| * |(Q : ℝ)|) := by
      calc |(P - Q : ℝ)| * (|(m_s : ℝ)| * |(m_q : ℝ)|) * ((3 : ℝ) ^ A * (2 : ℝ) ^ B)
          = |(P - Q : ℝ)| * (((3 : ℝ) ^ A * |(m_s : ℝ)|) * ((2 : ℝ) ^ B * |(m_q : ℝ)|)) := by ring
        _ = |(P - Q : ℝ)| * (|(P : ℝ)| * |(Q : ℝ)|) := by rw [← hP_eqR, ← hQ_eqR]
    have hle1 : C_ε * M ^ (-(1 : ℝ) - ε) * M ^ (2 : ℝ) ≤
        |(P - Q : ℝ)| / ((3 : ℝ) ^ A * (2 : ℝ) ^ B) * M ^ (2 : ℝ) := by
      calc C_ε * M ^ (-(1 : ℝ) - ε) * M ^ (2 : ℝ) = C_ε * M ^ (1 - ε) := by rw [hbal]; ring
        _ ≤ |(P - Q : ℝ)| * (|(m_s : ℝ)| * |(m_q : ℝ)|) := hp'
        _ = (|(P - Q : ℝ)| * (|(P : ℝ)| * |(Q : ℝ)|)) / ((3 : ℝ) ^ A * (2 : ℝ) ^ B) := by
            rw [← hprod_eq]; field_simp [h32_pos.ne']
        _ = (|(P - Q : ℝ)| / ((3 : ℝ) ^ A * (2 : ℝ) ^ B)) * (|(P : ℝ)| * |(Q : ℝ)|) := by ring
        _ ≤ (|(P - Q : ℝ)| / ((3 : ℝ) ^ A * (2 : ℝ) ^ B)) * M ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left hPQ_le_M2 (by positivity)
    have hle2 := le_of_mul_le_mul_right hle1 hM2_pos
    simpa [ge_iff_le] using hle2

end CollatzAnalytic.RidoutProjectiveTriadAndLTEExtinctionCore

-- APAF Bioinformatics | RidoutProjectiveTriadAndLTEExtinctionCore.lean | Approved | 2026-12-11
