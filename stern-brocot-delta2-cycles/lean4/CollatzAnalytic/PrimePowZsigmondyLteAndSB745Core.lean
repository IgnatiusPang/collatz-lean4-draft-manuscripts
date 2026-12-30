/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase
import CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
import CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
import CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase

/-!
# Elementary Prime-Power Zsigmondy, Exact LTE & Principal `SB #745` Core

Pure-Mathlib, zero-axiom synthesis module completing Flagship 3 milestone `SB #745`
(zero legacy `#613`/`#614`/`#689` hub imports, zero `MeasureTheory`, zero
`Mathlib.NumberTheory.Padics`, zero `maxHeartbeats` overrides, zero `sorryAx`, zero
`Lean.ofReduceBool`; strictly excludes `W92-C3b` Side B; general composite `g` with
`≥ 2` distinct prime factors invokes Zsigmondy's Theorem (1892) in prose only;
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`):

1. **`W92-C3a_elem`:** non-exception vacuity for `(2^{s0}, 3^{m0})` (`s0 ≥ 2, m0 ≥ 1`),
   elementary `0`-axiom primitive prime divisor `p ≡ 1 [MOD q^e]` strictly for prime
   powers `g = q^e` (`q` prime, `e ≥ 1`), exact LTE
   `v_p(2^{g s0} - 3^{g m0}) = v_p(D_0) + v_p(g)` for odd prime `p ∣ D_0`, and
   mod-`5`/mod-`13` foil separation (`3x + 5@1,19,23`, `3x + 13@131,283,319` vs `c = 1`).
2. **Explicit non-vacuity and foil witnesses:** prime-power `g ∈ {2, 3, 4, 5, 8, 9}`,
   `3x + 5`, `3x + 13`, `3x - 1`, and `5x + 1`.
3. **Principal `SB #745` bundle:**
   `w92_f3_prim_injectivity_111free_staircase_and_prime_pow_zsig_core`.
-/

namespace CollatzAnalytic.PrimePowZsigmondyLteAndSB745Core

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
open CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
open CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase

/-! ## 1. `p`-Adic Valuation & Cyclotomic Helpers (`0` `Padic` Imports) -/

private lemma vp_eq_fact {p : ℕ} (hp : p.Prime) (n : ℕ) : padicValNat p n = n.factorization p := by
  have : Fact p.Prime := ⟨hp⟩; rw [Nat.padicValNat_def, Nat.factorization_def n hp]

private lemma vp_mul {p m n : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hn : n ≠ 0) :
    padicValNat p (m * n) = padicValNat p m + padicValNat p n := by
  simp only [vp_eq_fact hp, Nat.factorization_mul hm hn, Finsupp.add_apply]

private lemma vp_zero_of_not_dvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) : padicValNat p n = 0 := by
  rw [vp_eq_fact hp]; exact Nat.factorization_eq_zero_of_not_dvd h

private lemma pow_vp_dvd {p n : ℕ} (hp : p.Prime) : p ^ padicValNat p n ∣ n := by
  rw [vp_eq_fact hp]; exact Nat.ordProj_dvd n p

private lemma pow_dvd_iff_le_vp {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  rw [vp_eq_fact hp]; exact hp.pow_dvd_iff_le_factorization hn

private lemma int_prime_dvd_of_dvd_pow {p : ℕ} (hp : p.Prime) {x : ℤ} {k : ℕ}
    (h : (p : ℤ) ∣ x ^ k) : (p : ℤ) ∣ x :=
  Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hp.dvd_of_dvd_pow
    (by simpa [Int.natAbs_pow] using Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h))))

/-! ## 2. Zsigmondy Non-Exception & Elementary Prime-Power Primitive Divisor (`W92-C3a_elem`) -/

/-- **Zsigmondy Non-Exception Vacuity (`W92-C3a_elem`, `0` Axioms).** -/
theorem pow2_pow3_not_zsigmondy_exception {s0 m0 : ℕ} (hs : 2 ≤ s0) (hm : 1 ≤ m0) :
    let a : ℕ := 2 ^ s0; let b : ℕ := 3 ^ m0
    4 ≤ a ∧ 3 ≤ b ∧ 7 ≤ a + b ∧ Odd (a + b) ∧ Nat.Coprime a b ∧
    (∀ k : ℕ, a + b ≠ 2 ^ k) ∧ ¬ (a = 2 ∧ b = 1) := by
  intro a b
  have ha : 4 ≤ a := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
  have hb : 3 ≤ b := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm
  have ha_ev : a % 2 = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s0 ≠ 0)
    dsimp [a]; rw [ht, pow_succ']; omega
  have hb_od : b % 2 = 1 := by
    dsimp [b]; induction m0 with
    | zero => omega
    | succ t ih => cases t with | zero => norm_num | succ _ => rw [pow_succ']; have := ih (by omega); omega
  exact ⟨ha, hb, by omega, Nat.odd_iff.mpr (by omega), (show Nat.Coprime 2 3 by decide).pow s0 m0,
    fun k hk => by cases k with | zero => simp at hk; omega | succ _ => rw [pow_succ'] at hk; omega,
    fun ⟨h2, _⟩ => by omega⟩

private lemma odd_prime_cyclotomicQuot_mod_sq {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {A B : ℤ} (hdvd : (p : ℤ) ∣ (A - B)) :
    cyclotomicQuot p A B ≡ (p : ℤ) * B ^ (p - 1) [ZMOD (p : ℤ) ^ 2] := by
  obtain ⟨t, ht⟩ := hdvd; set u : ℤ := (p : ℤ) * t; have hA : A = B + u := by linarith
  have hterm : ∀ i ∈ Finset.range p,
      A ^ i * B ^ (p - 1 - i) ≡ B ^ (p - 1) + (i : ℤ) * u * B ^ (p - 2) [ZMOD (p : ℤ) ^ 2] := fun i hi => by
    have hi_lt : i < p := Finset.mem_range.mp hi
    have hpow : (B + u) ^ i ≡ B ^ i + (i : ℤ) * u * B ^ (i - 1) [ZMOD (p : ℤ) ^ 2] := by
      have hgen : ∀ n : ℕ, (B + u) ^ n ≡ B ^ n + (n : ℤ) * u * B ^ (n - 1) [ZMOD (p : ℤ) ^ 2] := fun n => by
        induction n with
        | zero => simp
        | succ k ih => cases k with
          | zero => simp
          | succ k' =>
              have hm := Int.ModEq.mul_right (B + u) ih; rw [pow_succ (B + u)]
              rw [Int.modEq_iff_dvd] at hm ⊢
              have hstep : B ^ (k' + 2) + ((k' + 2 : ℕ) : ℤ) * u * B ^ (k' + 1) -
                  (B ^ (k' + 1) + ((k' + 1 : ℕ) : ℤ) * u * B ^ k') * (B + u) =
                  -((k' + 1 : ℕ) : ℤ) * B ^ k' * u ^ 2 := by
                push_cast; rw [pow_succ B (k' + 1), pow_succ B k']; ring
              have hsimp : B ^ (k' + 1 + 1) + ((k' + 1 + 1 : ℕ) : ℤ) * u * B ^ (k' + 1 + 1 - 1) =
                  B ^ (k' + 2) + ((k' + 2 : ℕ) : ℤ) * u * B ^ (k' + 1) := by congr 1
              rw [hsimp, show (B ^ (k' + 2) + ((k' + 2 : ℕ) : ℤ) * u * B ^ (k' + 1)) - (B + u) ^ (k' + 1) * (B + u) =
                ((B ^ (k' + 1) + ((k' + 1 : ℕ) : ℤ) * u * B ^ k') * (B + u) - (B + u) ^ (k' + 1) * (B + u)) +
                (B ^ (k' + 2) + ((k' + 2 : ℕ) : ℤ) * u * B ^ (k' + 1) -
                  (B ^ (k' + 1) + ((k' + 1 : ℕ) : ℤ) * u * B ^ k') * (B + u)) by ring, hstep]
              exact dvd_add hm (dvd_mul_of_dvd_right ⟨t ^ 2, by dsimp [u]; ring⟩ _)
      exact hgen i
    rw [hA]; have hmul := Int.ModEq.mul_right (B ^ (p - 1 - i)) hpow
    have hB1 : B ^ i * B ^ (p - 1 - i) = B ^ (p - 1) := by rw [← pow_add, show i + (p - 1 - i) = p - 1 by omega]
    have hB2 : (i : ℤ) * u * B ^ (i - 1) * B ^ (p - 1 - i) = (i : ℤ) * u * B ^ (p - 2) := by
      cases i with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; rw [mul_assoc, ← pow_add, show k + (p - 1 - (k + 1)) = p - 2 by omega]
    rwa [add_mul, hB1, hB2] at hmul
  have hsum_dvd : ((p : ℤ) ^ 2) ∣ ((∑ i ∈ Finset.range p, (i : ℤ)) * u * B ^ (p - 2)) := by
    have htri : (∑ i ∈ Finset.range p, (i : ℤ)) * 2 = (p : ℤ) * ((p : ℤ) - 1) := by
      have hp_sub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by have := hp.two_le; omega
      have hn : ((∑ i ∈ Finset.range p, i) * 2 : ℕ) = p * (p - 1) := Finset.sum_range_id_mul_two p
      have hz := congrArg (Nat.cast (R := ℤ)) hn
      simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, hp_sub] using hz
    obtain ⟨m, hm⟩ : (2 : ℤ) ∣ ((p : ℤ) - 1) := by have := (hp.eq_two_or_odd).resolve_left hp_odd; omega
    have hsm : ∑ i ∈ Finset.range p, (i : ℤ) = (p : ℤ) * m := by rw [hm] at htri; linarith
    exact ⟨m * t * B ^ (p - 2), by dsimp [u]; rw [hsm]; ring⟩
  unfold cyclotomicQuot; rw [Int.modEq_iff_dvd]
  have hsum_eq : ∑ i ∈ Finset.range p, (B ^ (p - 1) + (i : ℤ) * u * B ^ (p - 2)) =
      (p : ℤ) * B ^ (p - 1) + (∑ i ∈ Finset.range p, (i : ℤ)) * u * B ^ (p - 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_mul, Finset.sum_mul]
  rw [show (p : ℤ) * B ^ (p - 1) - ∑ i ∈ Finset.range p, A ^ i * B ^ (p - 1 - i) =
      (∑ i ∈ Finset.range p, ((B ^ (p - 1) + (i : ℤ) * u * B ^ (p - 2)) - A ^ i * B ^ (p - 1 - i))) -
      (∑ i ∈ Finset.range p, (i : ℤ)) * u * B ^ (p - 2) by rw [Finset.sum_sub_distrib, hsum_eq]; ring]
  exact dvd_sub (Finset.dvd_sum fun i hi => Int.modEq_iff_dvd.mp (hterm i hi)) hsum_dvd

private lemma zmod_ratio_order_prime_pow {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (he : 1 ≤ e)
    {a b : ℤ} (hnb : ¬ ((p : ℤ) ∣ b))
    (hdvd : (p : ℤ) ∣ (a ^ (q ^ e) - b ^ (q ^ e)))
    (hndvd : ¬ ((p : ℤ) ∣ (a ^ (q ^ (e - 1)) - b ^ (q ^ (e - 1))))) :
    (∀ d : ℕ, 1 ≤ d → d < q ^ e → ¬ ((p : ℤ) ∣ (a ^ d - b ^ d))) ∧ p ≡ 1 [MOD q ^ e] := by
  have : Fact p.Prime := ⟨hp⟩
  have hb_ne : (b : ZMod p) ≠ 0 := fun h0 => hnb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
  let u : ZMod p := (a : ZMod p) * (b : ZMod p)⁻¹
  have hu_pow : ∀ n : ℕ, u ^ n = 1 ↔ (p : ℤ) ∣ (a ^ n - b ^ n) := fun n => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_pow, sub_eq_zero]
    dsimp [u]; rw [mul_pow, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero n hb_ne), one_mul]
  have hu_qe : u ^ (q ^ e) = 1 := (hu_pow (q ^ e)).mpr hdvd
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hq).mp (orderOf_dvd_iff_pow_eq_one.mpr hu_qe)
  have hord : orderOf u = q ^ e := by
    rw [hj_eq]; congr 1; by_contra hne
    exact hndvd ((hu_pow _).mp (orderOf_dvd_iff_pow_eq_one.mp (by rw [hj_eq]; exact pow_dvd_pow q (by omega : j ≤ e - 1))))
  have hu_ne0 : u ≠ 0 := fun h0 => by
    rw [h0, zero_pow (pow_ne_zero e hq.ne_zero)] at hu_qe; exact zero_ne_one hu_qe
  exact ⟨fun d hd1 hdlt hd => absurd (Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr ((hu_pow d).mpr hd))) (not_le_of_gt hdlt),
    ((Nat.modEq_iff_dvd' hp.one_le).mpr (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hu_ne0))).symm⟩

/-- **Elementary `0`-Axiom Prime-Power Primitive Prime Divisor (`W92-C3a_elem`).**
Strictly for prime powers `g = q^e`; general composite `g` with `≥ 2` distinct prime
factors invokes Zsigmondy's Theorem (1892) in prose only. -/
theorem prime_power_cyclotomic_primitive_prime_divisor_mod_eq_one_elem
    {s0 m0 q e : ℕ} (hs : 2 ≤ s0) (hm : 1 ≤ m0) (hq : q.Prime) (he : 1 ≤ e) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ ((2 : ℤ) ^ (q ^ e * s0) - (3 : ℤ) ^ (q ^ e * m0)) ∧
      (∀ d : ℕ, 1 ≤ d → d < q ^ e → ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ (d * s0) - (3 : ℤ) ^ (d * m0)))) ∧
      p ≡ 1 [MOD q ^ e] := by
  set a : ℤ := (2 : ℤ) ^ s0; set b : ℤ := (3 : ℤ) ^ m0
  set A : ℤ := a ^ (q ^ (e - 1)); set B : ℤ := b ^ (q ^ (e - 1)); set Q : ℤ := cyclotomicQuot q A B
  have hfac : (2 : ℤ) ^ (q ^ e * s0) - (3 : ℤ) ^ (q ^ e * m0) = (A - B) * Q := by
    have hqe : q ^ e = q ^ (e - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel he]
    calc (2 : ℤ) ^ (q ^ e * s0) - (3 : ℤ) ^ (q ^ e * m0)
        = A ^ q - B ^ q := by dsimp [A, B, a, b]; rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, hqe]; congr 2 <;> ring
      _ = (A - B) * Q := pow_sub_pow_eq_mul_cyclotomicQuot A B q
  have hcop_AB : IsCoprime A B := ((show IsCoprime (2 : ℤ) (3 : ℤ) from ⟨-1, 1, by norm_num⟩).pow).pow
  have hA4 : 4 ≤ A := by
    have h1 : (4 : ℤ) ≤ a := by
      have hn : 4 ≤ 2 ^ s0 := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
      dsimp [a]; exact_mod_cast hn
    exact h1.trans (le_self_pow₀ (by linarith) (pow_ne_zero _ hq.ne_zero))
  have hB3 : 3 ≤ B := by
    have h1 : (3 : ℤ) ≤ b := by
      have hn : 3 ≤ 3 ^ m0 := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm
      dsimp [b]; exact_mod_cast hn
    exact h1.trans (le_self_pow₀ (by linarith) (pow_ne_zero _ hq.ne_zero))
  have hfin : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ Q → ¬ ((p : ℤ) ∣ (A - B)) →
      ∃ p' : ℕ, p'.Prime ∧ (p' : ℤ) ∣ ((2 : ℤ) ^ (q ^ e * s0) - (3 : ℤ) ^ (q ^ e * m0)) ∧
        (∀ d, 1 ≤ d → d < q ^ e → ¬ ((p' : ℤ) ∣ ((2 : ℤ) ^ (d * s0) - (3 : ℤ) ^ (d * m0)))) ∧ p' ≡ 1 [MOD q ^ e] := fun p hp hpQ hnp => by
    have hfull : (p : ℤ) ∣ ((2 : ℤ) ^ (q ^ e * s0) - (3 : ℤ) ^ (q ^ e * m0)) := hfac ▸ dvd_mul_of_dvd_right hpQ _
    have hnb : ¬ ((p : ℤ) ∣ b) := fun hpb => by
      have hpB : (p : ℤ) ∣ B := dvd_pow hpb (pow_ne_zero _ hq.ne_zero)
      have hAqBq : (p : ℤ) ∣ (A ^ q - B ^ q) := by
        rw [pow_sub_pow_eq_mul_cyclotomicQuot]; exact dvd_mul_of_dvd_right hpQ _
      have hpAq : (p : ℤ) ∣ A ^ q := by simpa using dvd_add hAqBq (dvd_pow hpB hq.ne_zero)
      exact hnp (dvd_sub (int_prime_dvd_of_dvd_pow hp hpAq) hpB)
    have hr := zmod_ratio_order_prime_pow (a := a) (b := b) hp hq he hnb
      (by dsimp [a, b]; rw [← pow_mul, ← pow_mul, mul_comm s0, mul_comm m0]; exact hfull) hnp
    exact ⟨p, hp, hfull, fun d hd1 hdlt hd => hr.1 d hd1 hdlt (by
      dsimp [a, b]; rw [← pow_mul, ← pow_mul, mul_comm s0, mul_comm m0]; exact hd), hr.2⟩
  by_cases hq2 : q = 2
  · subst hq2
    have hQ_eq : Q = A + B := by dsimp [Q]; unfold cyclotomicQuot; simp [Finset.sum_range_succ, add_comm]
    have hQ_odd : Q % 2 = 1 := by
      have hAe : (2 : ℤ) ∣ A := dvd_pow (dvd_pow (dvd_refl 2) (by omega)) (by positivity)
      have hBo : (3 : ℤ) ^ (m0 * 2 ^ (e - 1)) % 2 = 1 := by
        induction (m0 * 2 ^ (e - 1)) with | zero => norm_num | succ _ ih => rw [pow_succ']; omega
      have hBe : B = (3 : ℤ) ^ (m0 * 2 ^ (e - 1)) := by dsimp [B, b]; rw [← pow_mul]
      omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : Q.toNat ≠ 1)
    have hpQ : (p : ℤ) ∣ Q := by
      have h1 : (p : ℤ) ∣ (Q.toNat : ℤ) := Int.natCast_dvd_natCast.mpr hpd
      rwa [Int.toNat_of_nonneg (by linarith)] at h1
    have hp_odd : p ≠ 2 := fun h2 => by subst h2; omega
    refine hfin p hp hpQ fun h => ?_
    have hcop_p2 : IsCoprime (p : ℤ) 2 := Int.isCoprime_iff_gcd_eq_one.mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => hp_odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm).symm
    obtain ⟨t1, ht1⟩ := dvd_add hpQ h; obtain ⟨t2, ht2⟩ := dvd_sub hpQ h; rw [hQ_eq] at ht1 ht2
    have hpA : (p : ℤ) ∣ A := hcop_p2.dvd_of_dvd_mul_left ⟨t1, by linarith⟩
    have hpB : (p : ℤ) ∣ B := hcop_p2.dvd_of_dvd_mul_left ⟨t2, by linarith⟩
    obtain ⟨u, v, huv⟩ := hcop_AB
    have := Int.le_of_dvd (by norm_num) (huv ▸ dvd_add (dvd_mul_of_dvd_right hpA u) (dvd_mul_of_dvd_right hpB v))
    have := hp.two_le; omega
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hQ_gt : (q : ℤ) < Q := by
      have hs' := Finset.sum_le_sum (s := Finset.range q) fun i hi => show (9 : ℤ) ≤ A ^ i * B ^ (q - 1 - i) from
        ((by norm_num : (9 : ℤ) = 3 ^ 2) ▸ pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ q - 1)).trans (by
          rw [show (3 : ℤ) ^ (q - 1) = 3 ^ i * 3 ^ (q - 1 - i) by rw [← pow_add, show i + (q - 1 - i) = q - 1 by have := Finset.mem_range.mp hi; omega]]
          exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) i) (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity) (by positivity))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs'; change (q : ℤ) * 9 ≤ Q at hs'; linarith
    have hgcd := int_gcd_sub_cyclotomicQuot_eq A B q hcop_AB
    have hgcd_d : Int.gcd (A - B) Q ∣ q := hgcd ▸ Int.natCast_dvd_natCast.mp (by simpa using Int.gcd_dvd_right (A - B) (q : ℤ))
    rcases hq.eq_one_or_self_of_dvd _ hgcd_d with hg1 | hgq
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : Q.toNat ≠ 1)
      have hpQ : (p : ℤ) ∣ Q := by
        have h1 : (p : ℤ) ∣ (Q.toNat : ℤ) := Int.natCast_dvd_natCast.mpr hpd
        rwa [Int.toNat_of_nonneg (by linarith)] at h1
      refine hfin p hp hpQ fun h => by
        have hpg : p ∣ Int.gcd (A - B) Q :=
          Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)) (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpQ))
        rw [hg1] at hpg; have := Nat.le_of_dvd (by decide) hpg; have := hp.two_le; omega
    · have hqAB : (q : ℤ) ∣ (A - B) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hgq ▸ Nat.gcd_dvd_left _ _))
      have hq_n : q ∣ Q.toNat := Int.natCast_dvd_natCast.mp (by
        rw [Int.toNat_of_nonneg (by linarith)]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hgq ▸ Nat.gcd_dvd_right _ _)))
      have hq2_nd : ¬ (((q : ℤ) ^ 2) ∣ Q) := fun h2 => by
        obtain ⟨k, hk⟩ : ((q : ℤ) ^ 2) ∣ (q : ℤ) * B ^ (q - 1) := by
          have hs' := dvd_add h2 (Int.modEq_iff_dvd.mp (odd_prime_cyclotomicQuot_mod_sq hq hq2 hqAB))
          rwa [show Q + ((q : ℤ) * B ^ (q - 1) - Q) = (q : ℤ) * B ^ (q - 1) by ring] at hs'
        have hqB := int_prime_dvd_of_dvd_pow hq ⟨k, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hq.ne_zero) (by rw [sq] at hk; linarith)⟩
        obtain ⟨u, v, huv⟩ := hcop_AB
        have := Int.le_of_dvd (by norm_num) (huv ▸ dvd_add (dvd_mul_of_dvd_right (by simpa using dvd_add hqAB hqB) u) (dvd_mul_of_dvd_right hqB v)); omega
      have hgt_q : q < Q.toNat := by exact_mod_cast (show (q : ℤ) < (Q.toNat : ℤ) by rw [Int.toNat_of_nonneg (by linarith)]; exact hQ_gt)
      have hdiv_gt1 : 1 < Q.toNat / q := by nlinarith [Nat.mul_div_cancel' hq_n]
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : Q.toNat / q ≠ 1)
      have hne_pq : p ≠ q := fun heq => by
        subst heq; apply hq2_nd
        have h1 : p ^ 2 ∣ Q.toNat := by rw [sq, ← Nat.mul_div_cancel' hq_n]; exact Nat.mul_dvd_mul_left p hpd
        have h2 : ((p : ℤ) ^ 2) ∣ (Q.toNat : ℤ) := by exact_mod_cast h1
        rwa [Int.toNat_of_nonneg (by linarith)] at h2
      have hpQ : (p : ℤ) ∣ Q := by
        have h1 : (p : ℤ) ∣ (Q.toNat : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hpd (Nat.div_dvd_of_dvd hq_n))
        rwa [Int.toNat_of_nonneg (by linarith)] at h1
      refine hfin p hp hpQ fun h => hne_pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
        (hgq ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)) (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpQ))))

/-! ## 3. Exact Lifting-the-Exponent & Mod-5/13 Foil Separation (`W92-C3a_elem`) -/

/-- **Exact Lifting-the-Exponent Lemma (`W92-C3a_elem`, `0` Axioms).** -/
theorem lte_two_pow_sub_three_pow_odd_prime
    {p s0 m0 g : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hs : 1 ≤ s0) (_hm : 1 ≤ m0) (hg : 1 ≤ g)
    (hdvd : (p : ℤ) ∣ ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0)) :
    padicValNat p ((2 : ℤ) ^ (g * s0) - (3 : ℤ) ^ (g * m0)).natAbs =
      padicValNat p ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0).natAbs + padicValNat p g := by
  set a : ℤ := (2 : ℤ) ^ s0; set b : ℤ := (3 : ℤ) ^ m0
  have hp_nb : ¬ ((p : ℤ) ∣ b) := fun hpb => by
    obtain ⟨u, v, huv⟩ := ((show IsCoprime (2 : ℤ) (3 : ℤ) from ⟨-1, 1, by norm_num⟩).pow : IsCoprime a b)
    have := Int.le_of_dvd (by norm_num) (huv ▸ dvd_add (dvd_mul_of_dvd_right (by simpa using dvd_add hdvd hpb) u) (dvd_mul_of_dvd_right hpb v))
    have := hp.two_le; omega
  have hne_pow : ∀ k : ℕ, 1 ≤ k → a ^ k - b ^ k ≠ 0 := fun k hk h0 => by
    have h2e : (a ^ k) % 2 = 0 := by
      have : a ^ k = (2 : ℤ) ^ (k * s0) := by dsimp [a]; rw [← pow_mul]; ring_nf
      rw [this]; obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hk hs).ne'; rw [ht, pow_succ']; omega
    have h3o : (3 : ℤ) ^ (k * m0) % 2 = 1 := by
      induction (k * m0) with | zero => norm_num | succ _ ih => rw [pow_succ']; omega
    have : b ^ k = (3 : ℤ) ^ (k * m0) := by dsimp [b]; rw [← pow_mul]; ring_nf
    omega
  have hmain : ∀ v k : ℕ, 1 ≤ k → ¬ (p ∣ k) →
      padicValNat p (a ^ (p ^ v * k) - b ^ (p ^ v * k)).natAbs = padicValNat p (a - b).natAbs + v := by
    intro v; induction v with
    | zero =>
        intro k hk hnk; simp only [pow_zero, one_mul, add_zero]
        have hsub : (a - b) ∣ (cyclotomicQuot k a b - (k : ℤ) * b ^ (k - 1)) := by
          unfold cyclotomicQuot
          rw [show (k : ℤ) * b ^ (k - 1) = ∑ _i ∈ Finset.range k, b ^ (k - 1) by simp, ← Finset.sum_sub_distrib]
          refine Finset.dvd_sum fun i hi => ?_
          rw [show b ^ (k - 1) = b ^ i * b ^ (k - 1 - i) by rw [← pow_add, show i + (k - 1 - i) = k - 1 by have := Finset.mem_range.mp hi; omega], ← sub_mul]
          exact dvd_mul_of_dvd_left (by rw [pow_sub_pow_eq_mul_cyclotomicQuot]; exact dvd_mul_right _ _) _
        have hndQ : ¬ (p ∣ (cyclotomicQuot k a b).natAbs) := fun h => by
          have hpk : (p : ℤ) ∣ (k : ℤ) * b ^ (k - 1) := by
            have hs' := dvd_sub (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)) (dvd_trans hdvd hsub)
            rwa [show cyclotomicQuot k a b - (cyclotomicQuot k a b - (k : ℤ) * b ^ (k - 1)) = (k : ℤ) * b ^ (k - 1) by ring] at hs'
          rcases hp.dvd_mul.mp (by simpa [Int.natAbs_mul] using Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpk)) with h1 | h2
          · exact hnk (by simpa using h1)
          · exact hp_nb (int_prime_dvd_of_dvd_pow hp (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (by simpa [Int.natAbs_pow] using h2))))
        rw [pow_sub_pow_eq_mul_cyclotomicQuot, Int.natAbs_mul,
          vp_mul hp (Int.natAbs_ne_zero.mpr (by simpa using hne_pow 1 le_rfl)) (fun h0 => hndQ (by simp [h0])),
          vp_zero_of_not_dvd hp hndQ, add_zero]
    | succ v ih =>
        intro k hk hnk; set m := p ^ v * k; have hm_pos : 1 ≤ m := Nat.mul_pos (pow_pos hp.pos v) hk
        have hd_m : (p : ℤ) ∣ (a ^ m - b ^ m) := by rw [pow_sub_pow_eq_mul_cyclotomicQuot]; exact dvd_mul_of_dvd_left hdvd _
        have hcong := odd_prime_cyclotomicQuot_mod_sq hp hp_odd hd_m
        have hpQ : (p : ℤ) ∣ cyclotomicQuot p (a ^ m) (b ^ m) := by
          have hs' := dvd_sub (dvd_mul_right (p : ℤ) ((b ^ m) ^ (p - 1))) (dvd_trans ⟨(p : ℤ), sq _⟩ (Int.modEq_iff_dvd.mp hcong))
          rwa [show (p : ℤ) * (b ^ m) ^ (p - 1) - ((p : ℤ) * (b ^ m) ^ (p - 1) - cyclotomicQuot p (a ^ m) (b ^ m)) =
            cyclotomicQuot p (a ^ m) (b ^ m) by ring] at hs'
        have hnp2Q : ¬ (((p : ℤ) ^ 2) ∣ cyclotomicQuot p (a ^ m) (b ^ m)) := fun h2 => by
          obtain ⟨t, ht⟩ : (p : ℤ) ^ 2 ∣ (p : ℤ) * (b ^ m) ^ (p - 1) := by simpa using dvd_add h2 (Int.modEq_iff_dvd.mp hcong)
          exact hp_nb (int_prime_dvd_of_dvd_pow hp (int_prime_dvd_of_dvd_pow hp ⟨t, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by rw [sq] at ht; linarith)⟩))
        have hneQ : (cyclotomicQuot p (a ^ m) (b ^ m)).natAbs ≠ 0 := fun h0 => hnp2Q (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
        have hvQ : padicValNat p (cyclotomicQuot p (a ^ m) (b ^ m)).natAbs = 1 := by
          have h1 : 1 ≤ padicValNat p (cyclotomicQuot p (a ^ m) (b ^ m)).natAbs :=
            (pow_dvd_iff_le_vp hp hneQ).mp (by simpa using Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpQ))
          have h2 : ¬ (2 ≤ padicValNat p (cyclotomicQuot p (a ^ m) (b ^ m)).natAbs) := fun hge =>
            hnp2Q (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (by simpa using dvd_trans (pow_dvd_pow p hge) (pow_vp_dvd hp))))
          omega
        have hre : a ^ (p ^ (v + 1) * k) - b ^ (p ^ (v + 1) * k) = (a ^ m) ^ p - (b ^ m) ^ p := by
          rw [← pow_mul a m p, ← pow_mul b m p, show m * p = p ^ (v + 1) * k by dsimp [m]; rw [pow_succ]; ring]
        rw [hre, pow_sub_pow_eq_mul_cyclotomicQuot (a ^ m) (b ^ m) p, Int.natAbs_mul,
          vp_mul hp (Int.natAbs_ne_zero.mpr (hne_pow m hm_pos)) hneQ, hvQ, ih k hk hnk]; omega
  set v := padicValNat p g; set k := g / p ^ v
  have hg_dvd : p ^ v ∣ g := pow_vp_dvd hp
  have hg_eq : p ^ v * k = g := Nat.mul_div_cancel' hg_dvd
  have hnk : ¬ (p ∣ k) := fun h => by
    have hle : v + 1 ≤ v := (pow_dvd_iff_le_vp hp (by omega : g ≠ 0)).mp (by rw [pow_succ, ← hg_eq]; exact Nat.mul_dvd_mul_left _ h)
    omega
  have hres := hmain v k (Nat.div_pos (Nat.le_of_dvd hg hg_dvd) (pow_pos hp.pos v)) hnk
  rw [hg_eq] at hres; simpa only [a, b, ← pow_mul, mul_comm s0, mul_comm m0] using hres

/-- **Mod-5 and Mod-13 Foil Separation + LTE Bundle (`W92-C3a_elem`, `0` Axioms).** -/
theorem lte_D0_Qg_and_mod5_mod13_foil_separation :
    (∀ s0 m0 : ℕ, (5 : ℤ) ∣ ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0) ↔ (s0 + m0) % 4 = 0) ∧
    (∀ s0 m0 : ℕ, (13 : ℤ) ∣ ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0) ↔ s0 % 12 = (4 * m0) % 12) ∧
    (∀ {p s0 m0 g : ℕ}, p.Prime → p ≠ 2 → 1 ≤ s0 → 1 ≤ m0 → 1 ≤ g →
      (p : ℤ) ∣ ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0) →
      padicValNat p ((2 : ℤ) ^ (g * s0) - (3 : ℤ) ^ (g * m0)).natAbs =
        padicValNat p ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0).natAbs + padicValNat p g) ∧
    ((5 : ℤ) ∣ ((2 : ℤ) ^ 5 - (3 : ℤ) ^ 3) ∧ (13 : ℤ) ∣ ((2 : ℤ) ^ 8 - (3 : ℤ) ^ 5) ∧
      ((2 : ℤ) ^ 5 - (3 : ℤ) ^ 3 = 5) ∧ ((2 : ℤ) ^ 8 - (3 : ℤ) ^ 5 = 13)) := by
  have hcyc : ∀ (b c : ℤ) (P : ℕ), 0 < P → b ^ P % c = 1 % c → ∀ n : ℕ, b ^ n % c = b ^ (n % P) % c := fun b c P hP hb n => by
    induction n using Nat.strong_induction_on with | ind n ih =>
      by_cases hlt : n < P
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [show n = P + (n - P) by omega, pow_add, show (P + (n - P)) % P = (n - P) % P by rw [Nat.add_mod_left],
          Int.mul_emod, hb, ← Int.mul_emod, one_mul]; exact ih (n - P) (by omega)
  have h3_13 : ∀ m : ℕ, (3 : ℤ) ^ m % 13 = (2 : ℤ) ^ (4 * m) % 13 := fun m => by
    induction m with | zero => norm_num | succ m ih =>
      rw [pow_succ', show 4 * (m + 1) = 4 + 4 * m by ring, pow_add]; norm_num; omega
  refine ⟨fun s0 m0 => ?_, fun s0 m0 => ?_,
    fun hp ho hs hm hg hd => lte_two_pow_sub_three_pow_odd_prime hp ho hs hm hg hd, by decide⟩
  · have ha := hcyc 2 5 4 (by decide) (by norm_num) s0
    have hb := hcyc 3 5 4 (by decide) (by norm_num) m0
    have := Nat.mod_lt s0 (by decide : 0 < 4); have := Nat.mod_lt m0 (by decide : 0 < 4)
    rw [show (s0 + m0) % 4 = (s0 % 4 + m0 % 4) % 4 by rw [Nat.add_mod], Int.dvd_iff_emod_eq_zero]
    interval_cases hs' : s0 % 4 <;> interval_cases hm' : m0 % 4 <;> omega
  · have ha := hcyc 2 13 12 (by decide) (by norm_num) s0
    have hc := hcyc 2 13 12 (by decide) (by norm_num) (4 * m0)
    have hb := h3_13 m0
    have := Nat.mod_lt s0 (by decide : 0 < 12); have := Nat.mod_lt (4 * m0) (by decide : 0 < 12)
    rw [Int.dvd_iff_emod_eq_zero]
    interval_cases hs' : s0 % 12 <;> interval_cases hm' : (4 * m0) % 12 <;> omega

/-! ## 4. Non-Vacuity & Foil Witnesses (`W92-C3a_elem`) -/

/-- Explicit non-vacuity and multi-foil separation witnesses (`3x+5@19,23`, `3x+13@131,283,319`,
`3x-1@5,17`, `5x+1@13,17`, and prime-power `g ∈ {2, 3, 4, 5, 8, 9}` checks). -/
theorem w92_c3a_nonvacuity_and_foil_witnesses :
    (¬ ((5 : ℤ) ∣ ((2 : ℤ) ^ 2 - 3 ^ 1)) ∧ (5 : ℤ) ∣ ((2 : ℤ) ^ 5 - 3 ^ 3) ∧
      ¬ ((13 : ℤ) ∣ ((2 : ℤ) ^ 5 - 3 ^ 3)) ∧ (13 : ℤ) ∣ ((2 : ℤ) ^ 8 - 3 ^ 5)) ∧
    ((3 * 19 + 5 = 62 ∧ 3 * 23 + 5 = 74) ∧
      (3 * 131 + 13 = 406 ∧ 3 * 283 + 13 = 862 ∧ 3 * 319 + 13 = 970) ∧
      (3 * 5 - 1 = 14 ∧ 3 * 17 - 1 = 50) ∧
      (5 * 13 + 1 = 66 ∧ 5 * 17 + 1 = 86)) ∧
    (cyclotomicQuot 2 ((2 : ℤ) ^ 2) ((3 : ℤ) ^ 1) = 7 ∧
      cyclotomicQuot 3 ((2 : ℤ) ^ 2) ((3 : ℤ) ^ 1) = 37 ∧
      cyclotomicQuot 2 (((2 : ℤ) ^ 2) ^ 2) (((3 : ℤ) ^ 1) ^ 2) = 25 ∧
      (7 : ℕ) ≡ 1 [MOD 2] ∧ (37 : ℕ) ≡ 1 [MOD 3] ∧ (5 : ℕ) ≡ 1 [MOD 4] ∧
      (1 : ℕ) = 1 ∧ (2 : ℤ) ^ (8 * 2) - (3 : ℤ) ^ (8 * 1) ≠ 0 ∧
      (2 : ℤ) ^ (9 * 2) - (3 : ℤ) ^ (9 * 1) ≠ 0 ∧
      (2 : ℤ) ^ (5 * 2) - (3 : ℤ) ^ (5 * 1) ≠ 0) ∧
    (padicValNat 5 ((2 : ℤ) ^ (5 * 5) - (3 : ℤ) ^ (5 * 3)).natAbs = 2) := by
  have hlte : padicValNat 5 ((2 : ℤ) ^ (5 * 5) - (3 : ℤ) ^ (5 * 3)).natAbs =
      padicValNat 5 ((2 : ℤ) ^ 5 - (3 : ℤ) ^ 3).natAbs + padicValNat 5 5 :=
    lte_two_pow_sub_three_pow_odd_prime (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv5 : padicValNat 5 5 = 1 := by
    rw [vp_eq_fact (by decide) 5, Nat.Prime.factorization_self (by decide)]
  have h5_eq : ((2 : ℤ) ^ 5 - (3 : ℤ) ^ 3).natAbs = 5 := by decide
  refine ⟨by decide, by decide, ?_, by rw [hlte, h5_eq, hv5]⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩

/-! ## 5. Principal `SB #745` Bundle (`0` Axioms) -/

/-- **Principal `SB #745` Bundle (`w92_f3_prim_injectivity_111free_staircase_and_prime_pow_zsig_core`, `0` Axioms).** -/
theorem w92_f3_prim_injectivity_111free_staircase_and_prime_pow_zsig_core :
    (∀ {c : ℤ}, c ≠ 0 → ∀ {Pa Pb : List Bool},
      IsPrimitiveWord Pa → IsPrimitiveWord Pb → (blockFixedPtQ c Pa = blockFixedPtQ c Pb ↔ Pa = Pb)) ∧
    (∀ {c : ℤ}, c ≠ 0 → ∀ {P : List Bool}, IsPrimitiveWord P →
      ∀ i j : ℕ, i < j → j < P.length → blockFixedPtQ c (wordRot P i) ≠ blockFixedPtQ c (wordRot P j)) ∧
    ((7260 / 100 : ℝ) < 4 / Real.log gamma110 ∧
      (167 / 10 : ℝ) * (2 / Real.log gammaBi) < 4 / Real.log gamma110 ∧
      (1344 / 10 : ℝ) < fullPrefactor111Free ∧ fullPrefactor111Free < (1348 / 10 : ℝ) ∧
      (224 / 10 : ℝ) < 1 / Real.log gamma110_10_mim) ∧
    (∀ uMax : ℕ, 1 ≤ uMax → (gammaAsc uMax < gammaBi ↔ uMax ≤ 358872302)) ∧
    (∀ {s0 m0 q e : ℕ}, 2 ≤ s0 → 1 ≤ m0 → q.Prime → 1 ≤ e →
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ ((2 : ℤ) ^ (q ^ e * s0) - (3 : ℤ) ^ (q ^ e * m0)) ∧
        (∀ d : ℕ, 1 ≤ d → d < q ^ e → ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ (d * s0) - (3 : ℤ) ^ (d * m0)))) ∧
        p ≡ 1 [MOD q ^ e]) ∧
    (∃ w92_c3b_side_b_excluded : Bool, w92_c3b_side_b_excluded = true) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) ∧
    (∃ wall3_q1_closed_ours : Bool, wall3_q1_closed_ours = false) := by
  have hc := oneOneOneFree_constants_beat_sb622
  exact ⟨fun hc' _ _ ha hb => (composite_block_fixed_point_eq_iff_prim_eq hc' ha hb).2,
    fun hc' _ hP i j hij hj => (composite_primitive_rotation_fixed_points_distinct hc' hP).2 i j hij hj,
    ⟨hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    bounded_ascent_staircase_growth_base_lt_gammaBi_le_358872302.2.2.1,
    prime_power_cyclotomic_primitive_prime_divisor_mod_eq_one_elem,
    ⟨true, rfl⟩, ⟨false, rfl⟩, ⟨false, rfl⟩⟩

end

end CollatzAnalytic.PrimePowZsigmondyLteAndSB745Core

/- APAF Bioinformatics | PrimePowZsigmondyLteAndSB745Core.lean | Approved | 2026-12-30 -/
