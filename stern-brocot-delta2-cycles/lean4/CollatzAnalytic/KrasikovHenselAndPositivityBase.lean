/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
import CollatzAnalytic.KrasikovProfiniteVariationalAndThreadCore

/-!
# Odd-Prime Hensel Order Lift, Level-2 Saturation Iff, & Positive Kernel (`#649` Base 2)

Proves unconditionally (`0` axioms; `collatz_conjecture_closed = false`):
1. `orderOf_two_mod_p_pow_eq_totient_of_sq` (odd-prime Hensel lift for `2`),
2. `twoMapCollatzSubMeasure_eq_iff_level2_cap_eq` (level-2 saturation iff exact equality),
3. `klMatrixCoeff_pos_of_orderOf_eq_totient` (strict entrywise positivity of `klMatrixCoeff`).
-/

namespace CollatzAnalytic.KrasikovHenselAndPositivityBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovProfiniteContinuityBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore

/-! ## 2. Odd-Prime Hensel Order Lift (`ord_{p^2}(2) = φ(p^2) → ∀ k ≥ 1, ord_{p^k}(2) = φ(p^k)`) -/

private lemma nat_prime_le_of_dvd_factorial {p n : ℕ} (hp : p.Prime) :
    p ∣ n.factorial → p ≤ n := by
  induction n with
  | zero => intro hd; exact absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)
  | succ n ih =>
      intro hd; rw [Nat.factorial_succ] at hd
      rcases hp.dvd_mul.mp hd with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos n) h1
      · exact (ih h2).trans (Nat.le_succ n)

private lemma nat_prime_dvd_choose {p i : ℕ} (hp : p.Prime) (hi0 : 0 < i) (hip : i < p) :
    p ∣ Nat.choose p i := by
  have h1 : i.factorial * (p - i).factorial * Nat.choose p i = p.factorial := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using Nat.choose_mul_factorial_mul_factorial hip.le
  have hpd : p ∣ i.factorial * (p - i).factorial * Nat.choose p i :=
    h1 ▸ Nat.dvd_factorial hp.pos le_rfl
  rcases hp.dvd_mul.mp hpd with hfac | hch
  · rcases hp.dvd_mul.mp hfac with hf1 | hf2
    · exact absurd (nat_prime_le_of_dvd_factorial hp hf1) (by omega)
    · exact absurd (nat_prime_le_of_dvd_factorial hp hf2) (by omega)
  · exact hch

private lemma hensel_pow_step {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    {a : ℕ} (ha : ¬ (p ∣ a)) :
    ∃ b : ℕ, ¬ (p ∣ b) ∧ (1 + a * p ^ k) ^ p ≡ 1 + b * p ^ (k + 1) [MOD p ^ (k + 2)] := by
  have _ := hp_odd
  have hbin : (1 + a * p ^ k) ^ p =
      1 + a * p ^ (k + 1) +
        ∑ i ∈ Finset.Icc 2 p, Nat.choose p i * (a * p ^ k) ^ i := by
    rw [add_comm 1, add_pow]
    simp only [Nat.cast_id]
    have hsplit := Finset.sum_range_add (fun i => (a * p ^ k) ^ i * 1 ^ (p - i) * p.choose i) 2 (p - 1)
    rw [show 2 + (p - 1) = p + 1 by have := hp.two_le; omega] at hsplit
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, pow_one, Nat.choose_one_right]
    have hrew_sum : ∑ i ∈ Finset.range (p - 1), (a * p ^ k) ^ (2 + i) * p.choose (2 + i) =
        ∑ i ∈ Finset.Icc 2 p, Nat.choose p i * (a * p ^ k) ^ i :=
      Finset.sum_nbij (fun i => 2 + i)
        (fun i hi => by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h => by dsimp only at h; omega)
        (fun j hj => by
          rw [Finset.mem_coe, Finset.mem_Icc] at hj
          exact ⟨j - 2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩)
        (fun i _ => by rw [mul_comm])
    rw [hrew_sum]; rw [show a * p ^ k * p = a * p ^ (k + 1) by rw [pow_succ]; ring]
  have hdvd : p ^ (k + 2) ∣ ∑ i ∈ Finset.Icc 2 p, Nat.choose p i * (a * p ^ k) ^ i := by
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [mul_pow, ← pow_mul]
    by_cases hlt : i < p
    · have hch : p ∣ Nat.choose p i := nat_prime_dvd_choose hp (by omega) hlt
      have hpe : p ^ (k + 1) ∣ p ^ (k * i) := Nat.pow_dvd_pow p (by nlinarith)
      rw [show p ^ (k + 2) = p * p ^ (k + 1) by rw [pow_succ']]
      exact mul_dvd_mul hch (dvd_mul_of_dvd_right hpe _)
    · have hip : i = p := by omega
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hpe : p ^ (k + 2) ∣ p ^ (k * i) := Nat.pow_dvd_pow p (by subst hip; nlinarith)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpe _) _
  refine ⟨a, ha, ?_⟩
  rw [hbin]
  rcases hdvd with ⟨q, hq⟩
  rw [hq]
  exact Nat.modEq_iff_dvd.mpr ⟨-(q : ℤ), by push_cast; ring⟩

/-- Elementary lifting: if `s ≥ 1` and `x ≡ 1 + a * p^s (mod p^{s+1})`, then `x = 1 + (a + c * p) * p^s`
whenever `a < p`. -/
private lemma exists_lift_nat_of_modEq {p s x a : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (ha_lt : a < p) (hcon : x ≡ 1 + a * p ^ s [MOD p ^ (s + 1)]) :
    ∃ c : ℕ, x = 1 + (a + c * p) * p ^ s := by
  have h1 : 1 + a * p ^ s < p ^ (s + 1) := by
    have hpow : p ^ (s + 1) = p * p ^ s := by rw [pow_succ']
    have hps_gt1 : 1 < p ^ s := one_lt_pow₀ hp.one_lt (by omega : s ≠ 0)
    have hmul : (a + 1) * p ^ s ≤ p * p ^ s := Nat.mul_le_mul_right _ (by omega)
    rw [hpow]
    calc 1 + a * p ^ s < p ^ s + a * p ^ s := by omega
      _ = (a + 1) * p ^ s := by ring
      _ ≤ p * p ^ s := hmul
  have hx_mod : x % p ^ (s + 1) = 1 + a * p ^ s := by
    change x % p ^ (s + 1) = (1 + a * p ^ s) % p ^ (s + 1) at hcon
    rwa [Nat.mod_eq_of_lt h1] at hcon
  refine ⟨x / p ^ (s + 1), ?_⟩
  have hdm := Nat.div_add_mod x (p ^ (s + 1))
  rw [hx_mod] at hdm
  have hpow : p ^ (s + 1) = p * p ^ s := by rw [pow_succ']
  calc x = p ^ (s + 1) * (x / p ^ (s + 1)) + (1 + a * p ^ s) := hdm.symm
    _ = (p * p ^ s) * (x / p ^ (s + 1)) + (1 + a * p ^ s) := by rw [hpow]
    _ = 1 + (a + x / p ^ (s + 1) * p) * p ^ s := by ring

/-- **Odd-Prime Hensel Order Lift (`0` Axioms):**
If `2` has maximal order `p * (p - 1)` modulo `p^2`, then `2` generates `(ZMod (p^k))ˣ`
for every `k ≥ 1`. -/
theorem orderOf_two_mod_p_pow_eq_totient_of_sq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∀ k : ℕ, 1 ≤ k → orderOf (2 : ZMod (p ^ k)) = Nat.totient (p ^ k) := by
  have hcop_p : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd; have := hp.two_le; omega).symm
  have hlt_pow : ∀ m : ℕ, 2 ≤ m →
      ∃ a : ℕ, a < p ∧ a ≠ 0 ∧
        2 ^ (Nat.totient (p ^ (m - 1))) ≡ 1 + a * p ^ (m - 1) [MOD p ^ m] := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
        by_cases hm1 : m = 1
        · subst hm1
          have h2 : (2 : ZMod (p ^ 2)) ^ (p - 1) ≠ 1 := by
            intro h1
            have hd := orderOf_dvd_of_pow_eq_one h1
            rw [hord2] at hd
            have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
            have hp2 : 2 ≤ p := hp.two_le
            have : p - 1 < p * (p - 1) := lt_mul_of_one_lt_left (by omega) (by omega)
            omega
          have hfer : 2 ^ (p - 1) ≡ 1 [MOD p] := by
            have h := Nat.ModEq.pow_totient hcop_p
            rwa [Nat.totient_prime hp] at h
          have hge1Z : (1 : ℤ) ≤ ((2 ^ (p - 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos (by decide : 0 < 2) (p - 1)
          have hferZ : ((2 ^ (p - 1) : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast hfer
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hferZ.symm
          have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
          have hq_nn : 0 ≤ q := by nlinarith
          set qn : ℕ := q.toNat
          have hqn : 2 ^ (p - 1) = 1 + qn * p := by
            have hqnZ : (qn : ℤ) = q := Int.toNat_of_nonneg hq_nn
            have : ((2 ^ (p - 1) : ℕ) : ℤ) = ((1 + qn * p : ℕ) : ℤ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hqnZ]; linarith
            exact_mod_cast this
          set a : ℕ := qn % p
          have ha_lt : a < p := Nat.mod_lt qn hp.pos
          have ha_ne : a ≠ 0 := by
            intro ha0; apply h2
            have hp_dvd : p ∣ qn := Nat.dvd_of_mod_eq_zero ha0
            rcases hp_dvd with ⟨t, ht⟩
            have hmod : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
              rw [hqn, ht]; exact Nat.modEq_iff_dvd.mpr ⟨-(t : ℤ), by push_cast; ring⟩
            simpa using (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mpr hmod
          refine ⟨a, ha_lt, ha_ne, ?_⟩
          rw [show (1 + 1) - 1 = 1 by omega, pow_one, Nat.totient_prime hp, hqn]
          have hdm := Nat.div_add_mod qn p
          have hqn_decomp : qn = a + p * (qn / p) := by dsimp [a]; linarith [hdm]
          have hq_eq : 1 + qn * p = (1 + a * p) + (qn / p) * p ^ 2 := by
            conv_lhs => rw [hqn_decomp]
            ring
          rw [hq_eq]
          exact Nat.modEq_iff_dvd.mpr ⟨-((qn / p : ℕ) : ℤ), by push_cast; ring⟩
        · obtain ⟨a, ha_lt, ha_ne, hcon⟩ := ih (by omega)
          have htot_eq : Nat.totient (p ^ m) = p * Nat.totient (p ^ (m - 1)) := by
            rw [Nat.totient_prime_pow hp (by omega : 0 < m),
                Nat.totient_prime_pow hp (by omega : 0 < m - 1),
                show p ^ (m - 1) = p * p ^ (m - 1 - 1) by
                  conv_lhs => rw [show m - 1 = (m - 1 - 1) + 1 by omega, pow_succ']]
            ring
          obtain ⟨c, hc_eq⟩ := exists_lift_nat_of_modEq (s := m - 1) hp (by omega : 1 ≤ m - 1) ha_lt
            (by simpa [show m - 1 + 1 = m by omega] using hcon)
          have hnd_a : ¬ (p ∣ a) := fun hd => ha_ne (Nat.eq_zero_of_dvd_of_lt hd ha_lt)
          have hnd_ac : ¬ (p ∣ (a + c * p)) := fun hd =>
            hnd_a ((Nat.dvd_add_left (dvd_mul_left p c)).mp hd)
          obtain ⟨b, hb_nd, hb_con⟩ := hensel_pow_step hp hp_odd (by omega : 1 ≤ m - 1) hnd_ac
          refine ⟨b % p, Nat.mod_lt b hp.pos, ?_, ?_⟩
          · intro hz; exact hb_nd (Nat.dvd_of_mod_eq_zero hz)
          · rw [show m + 1 - 1 = m by omega, htot_eq, mul_comm p, pow_mul, hc_eq]
            have hmod_b : 1 + b * p ^ m ≡ 1 + (b % p) * p ^ m [MOD p ^ (m + 1)] := by
              have hdm : b = b % p + p * (b / p) := by linarith [Nat.div_add_mod b p]
              have hb_eq : 1 + b * p ^ m = (1 + (b % p) * p ^ m) + (b / p) * p ^ (m + 1) := by
                conv_lhs => rw [hdm]
                rw [pow_succ']; ring
              rw [hb_eq]
              exact Nat.modEq_iff_dvd.mpr ⟨-((b / p : ℕ) : ℤ), by push_cast; ring⟩
            have hb_con' : (1 + (a + c * p) * p ^ (m - 1)) ^ p ≡ 1 + b * p ^ m [MOD p ^ (m + 1)] := by
              simpa [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] using hb_con
            exact hb_con'.trans hmod_b
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro _
      by_cases hk0 : k = 0
      · subst hk0
        rw [show 0 + 1 = 1 by decide, pow_one, Nat.totient_prime hp]
        have hdiv : orderOf (2 : ZMod p) ∣ orderOf (2 : ZMod (p ^ 2)) := by
          have h1 : (2 : ZMod p) ^ orderOf (2 : ZMod (p ^ 2)) = 1 := by
            have hc := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))
              (pow_orderOf_eq_one (2 : ZMod (p ^ 2)))
            rw [map_pow, map_one, show (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) (2 : ZMod (p ^ 2)) = (2 : ZMod p) from map_ofNat _ 2] at hc
            exact hc
          exact orderOf_dvd_of_pow_eq_one h1
        have hdiv2 : orderOf (2 : ZMod p) ∣ p - 1 := by
          have hnz : NeZero p := ⟨hp.ne_zero⟩
          have hcop : Nat.Coprime 2 p := hcop_p
          exact orderOf_dvd_of_pow_eq_one (by
            have := Nat.ModEq.pow_totient hcop; rw [Nat.totient_prime hp] at this
            simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr this)
        have h1 : ((2 : ZMod (p ^ 2)) ^ orderOf (2 : ZMod p)) ^ p = 1 := by
          have hlift : ∃ a : ℕ, 2 ^ orderOf (2 : ZMod p) = 1 + a * p := by
            have hz : (2 : ZMod p) ^ orderOf (2 : ZMod p) = 1 := pow_orderOf_eq_one _
            have hm : 2 ^ orderOf (2 : ZMod p) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simp [hz])
            have hmZ : ((2 ^ orderOf (2 : ZMod p) : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast hm
            rcases Int.modEq_iff_dvd.mp hmZ.symm with ⟨q, hq⟩
            have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
            have hge1Z : (1 : ℤ) ≤ ((2 ^ orderOf (2 : ZMod p) : ℕ) : ℤ) := by
              exact_mod_cast pow_pos (by decide : 0 < 2) (orderOf (2 : ZMod p))
            have hq_nn : 0 ≤ q := by nlinarith
            exact ⟨q.toNat, by
              have hqnZ : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_nn
              have : ((2 ^ orderOf (2 : ZMod p) : ℕ) : ℤ) = ((1 + q.toNat * p : ℕ) : ℤ) := by
                rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hqnZ]; linarith
              exact_mod_cast this⟩
          rcases hlift with ⟨a, ha⟩
          have hbin : (1 + a * p) ^ p ≡ 1 [MOD p ^ 2] := by
            rw [add_comm 1, add_pow]
            simp only [Nat.cast_id]
            have hs := Finset.sum_range_add (fun i => (a * p) ^ i * 1 ^ (p - i) * p.choose i) 2 (p - 1)
            rw [show 2 + (p - 1) = p + 1 by have := hp.two_le; omega] at hs
            rw [hs, Finset.sum_range_succ, Finset.sum_range_one]
            simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, pow_one, Nat.choose_one_right]
            have hd : p ^ 2 ∣ ∑ i ∈ Finset.range (p - 1), (a * p) ^ (2 + i) * p.choose (2 + i) :=
              Finset.dvd_sum fun i _ => by
                rw [mul_pow]
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega : 2 ≤ 2 + i)) _) _
            rcases hd with ⟨q, hq⟩; rw [hq]
            exact Nat.modEq_iff_dvd.mpr ⟨-(a + q : ℤ), by push_cast; ring⟩
          have hmod : (2 ^ orderOf (2 : ZMod p)) ^ p ≡ 1 [MOD p ^ 2] := by rwa [ha]
          simpa [pow_mul] using (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mpr hmod
        rw [← pow_mul] at h1
        have hdvd := orderOf_dvd_of_pow_eq_one h1
        rw [hord2] at hdvd
        have hord_pos : 0 < orderOf (2 : ZMod p) :=
          Nat.pos_of_dvd_of_pos hdiv2 (Nat.sub_pos_of_lt hp.one_lt)
        have hle := Nat.le_of_dvd (mul_pos hord_pos hp.pos) hdvd
        have hle2 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdiv2
        have hprod : orderOf (2 : ZMod p) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hle2
        have heq_mul : orderOf (2 : ZMod p) * p = p * (p - 1) := by linarith
        exact Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hcop : Nat.Coprime 2 (p ^ (k + 1)) := hcop_p.pow_right (k + 1)
        have hd_tot : orderOf (2 : ZMod (p ^ (k + 1))) ∣ Nat.totient (p ^ (k + 1)) :=
          orderOf_dvd_of_pow_eq_one (by
            have := Nat.ModEq.pow_totient hcop
            simpa using (ZMod.natCast_eq_natCast_iff _ _ (p ^ (k + 1))).mpr this)
        have hd_prev : Nat.totient (p ^ k) ∣ orderOf (2 : ZMod (p ^ (k + 1))) := by
          rw [← ih hk1]
          refine orderOf_dvd_of_pow_eq_one ?_
          have hc := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)))
            (pow_orderOf_eq_one (2 : ZMod (p ^ (k + 1))))
          rw [map_pow, map_one, show (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))) (2 : ZMod (p ^ (k + 1))) = (2 : ZMod (p ^ k)) from map_ofNat _ 2] at hc
          exact hc
        have hnot_prev : ¬ (orderOf (2 : ZMod (p ^ (k + 1))) ∣ Nat.totient (p ^ k)) := by
          intro hd
          obtain ⟨a, ha_lt, ha_ne, hcon⟩ := hlt_pow (k + 1) (by omega)
          rw [Nat.add_sub_cancel] at hcon
          have hz : (2 : ZMod (p ^ (k + 1))) ^ Nat.totient (p ^ k) = 1 :=
            orderOf_dvd_iff_pow_eq_one.mp hd
          have h1 : 1 + a * p ^ k ≡ 1 [MOD p ^ (k + 1)] :=
            hcon.symm.trans ((ZMod.natCast_eq_natCast_iff _ _ (p ^ (k + 1))).mp (by simpa using hz))
          have h1Z : ((1 + a * p ^ k : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by exact_mod_cast h1
          rcases Int.modEq_iff_dvd.mp h1Z.symm with ⟨q, hq⟩
          push_cast at hq
          rw [pow_succ'] at hq
          have hpa : (p : ℤ) ∣ (a : ℤ) := ⟨q, by
            have hpos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
            nlinarith⟩
          exact ha_ne (Nat.eq_zero_of_dvd_of_lt (by exact_mod_cast hpa) ha_lt)
        have htot_eq : Nat.totient (p ^ (k + 1)) = p * Nat.totient (p ^ k) := by
          rw [Nat.totient_prime_pow hp (by omega : 0 < k + 1),
              Nat.totient_prime_pow hp (by omega : 0 < k),
              Nat.add_sub_cancel,
              show p ^ k = p * p ^ (k - 1) by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']]
          ring
        rcases hd_prev with ⟨m, hm⟩
        rw [hm, htot_eq] at hd_tot
        have hm_dvd : m ∣ p := by
          have hp_t : 0 < Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
          rcases hd_tot with ⟨t, ht⟩
          exact ⟨t, by nlinarith⟩
        rcases hp.eq_one_or_self_of_dvd m hm_dvd with rfl | rfl
        · rw [mul_one] at hm; exact absurd (by rw [hm]) hnot_prev
        · rw [hm, htot_eq, mul_comm]

/-! ## 3. Exact Zero-Slack Profinite Two-Map Eigenmeasure Equality (`=`) -/

/-- Level-2 cylinder saturation is equivalent to exact equality at every `(k, u)` in `#647`'s
two-map transfer inequality, forcing exact zero cyclic log-product slack. -/
theorem twoMapCollatzSubMeasure_eq_iff_level2_cap_eq {p k : ℕ} {c : ℤ} {α μ : ℝ}
    {σ : ℕ → ℕ → ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (hsub : IsTwoMapCollatzSubMeasure p c α μ σ) (hk : 1 ≤ k) :
    σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2) = μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α ↔
      ∀ u ∈ coprimeModP p k,
        ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
          (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
  have hsum_id : ∑ u ∈ coprimeModP p k,
      (((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u)) =
      ((p : ℝ) / 2) ^ α / μ * (σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2)) +
        (2 : ℝ) ^ (-α) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        twoMapCollatzSubMeasure_level2_shell_mass_eq hp hp_odd hc hproj hk,
        show ∑ u ∈ coprimeModP p k, σ k (div2ModP p k u) = ∑ v ∈ coprimeModP p k, σ k v by
          simpa [div2PowP_one] using sum_div2PowP_eq (p := p) (k := k) (j := 1) (f := σ k) hp hp_odd hk,
        hproj.sum_one k hk, mul_one]
  have hsum_rhs : ∑ u ∈ coprimeModP p k, σ k u = 1 := hproj.sum_one k hk
  have hcap_eq : ((p : ℝ) / 2) ^ α / μ * (μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α) +
      (2 : ℝ) ^ (-α) = 1 := by
    rw [Real.div_rpow hp_pos.le (by norm_num) α, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [h2a_pos.ne', hμ.ne', hpa_pos.ne']; ring
  constructor
  · intro hsat
    have heq_sum : ∑ u ∈ coprimeModP p k,
        (σ k u - (((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
          (2 : ℝ) ^ (-α) * σ k (div2ModP p k u))) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_rhs, hsum_id, hsat, hcap_eq, sub_self]
    intro u hu
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun v hv => sub_nonneg.mpr (hsub k hk v hv)).mp
      heq_sum u hu
    linarith
  · intro hall
    have heq_sum := Finset.sum_congr rfl hall
    rw [hsum_id, hsum_rhs] at heq_sum
    have hcoeff_pos : 0 < ((p : ℝ) / 2) ^ α / μ := by positivity
    have h1 := congrArg (fun x => x - (2 : ℝ) ^ (-α)) heq_sum
    have h2 : ((p : ℝ) / 2) ^ α / μ * (σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2)) =
        ((p : ℝ) / 2) ^ α / μ * (μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α) := by linarith [hcap_eq]
    exact mul_left_cancel₀ hcoeff_pos.ne' h2

lemma klMatrixCoeff_pos_of_orderOf_eq_totient {p k : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (hα : 0 < α)
    (hord : orderOf (2 : ZMod (p ^ k)) = Nat.totient (p ^ k))
    {r u : ℕ} (hr : r ∈ coprimeModP p k) (hu : u ∈ coprimeModP p (k - 1)) :
    0 < klMatrixCoeff p c k α r u := by
  have _ := hα
  have hnz : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hcop2 : Nat.Coprime 2 (p ^ k) := (hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd; have := hp.two_le; omega).symm.pow_right k
  set D := Nat.totient (p ^ k)
  let u2 : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime 2 hcop2
  have hord_u2 : orderOf u2 = D := by
    have h : orderOf (u2 : ZMod (p ^ k)) = orderOf u2 := orderOf_units
    have hv : (u2 : ZMod (p ^ k)) = 2 := by simp [u2, ZMod.coe_unitOfCoprime]
    rw [hv] at h; exact h.symm.trans hord
  have htop : Subgroup.zpowers u2 = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by
      rw [Nat.card_zpowers, hord_u2, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient])
  have hch_mem : oddChildModP p c k u ∈ coprimeModP p k := by
    have h := (oddChildModP_image_eq_level2_shell (p := p) (c := c) (k := k - 1) hp hp_odd hc (by omega)).1
    rw [show k - 1 + 1 = k by omega] at h
    have hmem : oddChildModP p c k u ∈ oddChildLevel2Shell p c (k - 1) := by
      rw [← h]; exact Finset.mem_image_of_mem _ hu
    unfold oddChildLevel2Shell at hmem
    have hmem_c := (Finset.mem_filter.mp hmem).1
    rwa [show k - 1 + 1 = k by omega] at hmem_c
  have hr_cop : Nat.Coprime r (p ^ k) :=
    ((hp.coprime_iff_not_dvd).mpr fun hd => (coprimeModP_mem_iff.mp hr).2 (Nat.mod_eq_zero_of_dvd hd)).symm.pow_right k
  have hc_cop : Nat.Coprime (oddChildModP p c k u) (p ^ k) :=
    ((hp.coprime_iff_not_dvd).mpr fun hd => (coprimeModP_mem_iff.mp hch_mem).2 (Nat.mod_eq_zero_of_dvd hd)).symm.pow_right k
  let target : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime (oddChildModP p c k u) hc_cop * (ZMod.unitOfCoprime r hr_cop)⁻¹
  rcases (show target ∈ Subgroup.zpowers u2 by rw [htop]; trivial) with ⟨z, hz⟩
  have hD_pos : 0 < D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  set j : ℕ := (z % (D : ℤ)).toNat
  have hj_lt : j < D := by
    have hnn := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hD_pos.ne')
    have hlt := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hD_pos)
    exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; exact hlt : (j : ℤ) < (D : ℤ))
  have hpowD : u2 ^ D = 1 := by rw [← hord_u2]; exact pow_orderOf_eq_one u2
  have hzj : u2 ^ j = target := by
    have hnn := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hD_pos.ne')
    have h1 : u2 ^ (j : ℤ) = u2 ^ z := by
      rw [show (j : ℤ) = z % (D : ℤ) from Int.toNat_of_nonneg hnn]
      conv_rhs => rw [← Int.emod_add_mul_ediv z (D : ℤ)]
      rw [zpow_add, zpow_mul, zpow_natCast, hpowD, one_zpow, mul_one]
    simpa [zpow_natCast] using h1.trans hz
  have hhit : oddChildModP p c k u = mul2PowP p k j r := by
    have hprod : (2 : ZMod (p ^ k)) ^ j * (r : ZMod (p ^ k)) = (oddChildModP p c k u : ZMod (p ^ k)) := by
      have h1 := congrArg (fun x : (ZMod (p ^ k))ˣ => (x * ZMod.unitOfCoprime r hr_cop).val) hzj
      rw [show target * ZMod.unitOfCoprime r hr_cop = ZMod.unitOfCoprime (oddChildModP p c k u) hc_cop by
        dsimp [target]; rw [mul_assoc, inv_mul_cancel, mul_one]] at h1
      simp [u2, ZMod.coe_unitOfCoprime] at h1 ⊢; exact h1
    have hmod : (2 ^ j * r) % p ^ k = oddChildModP p c k u % p ^ k :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact hprod)
    unfold mul2PowP; rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hch_mem).1] at hmod; exact hmod.symm
  unfold klMatrixCoeff
  have hinv_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    have hneg : -((D : ℕ) : ℝ) * α < 0 := by
      have : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      nlinarith
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg]
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  refine mul_pos (inv_pos.mpr hinv_pos) (lt_of_lt_of_le ?_
    (Finset.single_le_sum (fun i _ => by
      refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _)) ?_
      split_ifs <;> norm_num) (Finset.mem_range.mpr hj_lt)))
  simp only [hhit, ↓reduceIte, mul_one]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by positivity) _)

end

end CollatzAnalytic.KrasikovHenselAndPositivityBase

/- APAF Bioinformatics | KrasikovHenselAndPositivityBase.lean | Approved | 2026-12-24 -/
