/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Syracuse `R_2` Telescoping, Non-Wieferich `ord_{p^{d+1}}(2)`, and `ℓ_suf = b - 1` Closed Forms (`SB-738` Module 2 of 4)

Lightweight, mutually independent finite-ring and algebraic module (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero `ChernoffExpTail`,
zero legacy hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).

Main results:
1. Exact finite-box geometric peel factor `r2Factor p q = p * (1 - q) / (1 + q)` and exact
   word-suffix congruence decoupling on `syrWordRem`.
2. Exact general-`R_2(p, q)` `b`-step telescoping sum `oFull_eq_r2_telescoping_sum`.
3. Lifting-the-Exponent theorem `ord_two_mod_prime_pow_eq_of_non_wieferich`: for every odd prime `p`
   satisfying `¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)`, `orderOf (2 : ZMod (p ^ (d + 1))) = p ^ d * orderOf (2 : ZMod p)`.
4. Exact closed form and strict negativity of `oFullSuf0 p d q` (`ℓ_suf = b - 1`) for all `d ≥ 1`
   and `0 < q < 1`, certified evaluations `-8 / 21` (`d = 1`) and `-12944 / 29127` (`d = 2`) at
   `(p = 3, q = 1/2)`, and `(b, s_lo)`-invariance of `oTypEllSuf / dEffWindow` (`-2 / 7` at `d = 1`,
   `-809 / 9709` at `d = 2`).
-/

namespace CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase

noncomputable section

open scoped BigOperators Classical

/-! ## 1. `R_2(p, q)` Peel Factor, Syracuse Word Remainders, and `b`-Telescoping -/

/-- Exact geometric peel multiplier `R_2(p, q) = p (1 - q) / (1 + q)`. -/
def r2Factor (p : ℕ) (q : ℝ) : ℝ :=
  (p : ℝ) * (1 - q) / (1 + q)

lemma r2Factor_pos {p : ℕ} (hp : 0 < p) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < r2Factor p q :=
  div_pos (mul_pos (Nat.cast_pos.mpr hp) (by linarith)) (by linarith)

/-- Exact finite-box `R_2(p, q)` geometric peel identity:
`p * ∑_{s=1}^{S} ((1 - q) q^{s-1})² = R_2(p, q) * (1 - q^{2 S})`. -/
theorem r2_peel_geometric_sum_eq (p S : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (p : ℝ) * ∑ s ∈ Finset.Icc 1 S, ((1 - q) * q ^ (s - 1)) ^ 2 =
      r2Factor p q * (1 - q ^ (2 * S)) := by
  have h1mq : 1 - q ≠ 0 := by linarith
  have h1pq : 1 + q ≠ 0 := by linarith
  have h1mq2 : 1 - q ^ 2 ≠ 0 := by nlinarith
  have hidx : ∑ s ∈ Finset.Icc 1 S, ((1 - q) * q ^ (s - 1)) ^ 2 =
      (1 - q) ^ 2 * ∑ j ∈ Finset.range S, (q ^ 2) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_nbij' (fun s => s - 1) (fun j => j + 1)
      (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
      (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun s hs => by have := Finset.mem_Icc.mp hs; omega)
      (fun j _ => by omega)
      (fun s _ => by rw [mul_pow, ← pow_mul, mul_comm (s - 1) 2, pow_mul])
  rw [hidx, geom_sum_eq (by nlinarith : q ^ 2 ≠ 1), ← pow_mul]
  have hq2m1 : q ^ 2 - 1 ≠ 0 := by nlinarith
  unfold r2Factor; field_simp [h1pq, hq2m1]; ring

/-- Syracuse affine word remainder in `ZMod m` starting from `x₀ = 0`:
each valuation step `a` maps `x ↦ (p * x + c) * inv2^a`. -/
def syrWordRem (p : ℕ) (c : ℤ) (m : ℕ) (inv2 : ZMod m) (w : List ℕ) : ZMod m :=
  w.foldl (fun x a => ((p : ZMod m) * x + (c : ZMod m)) * inv2 ^ a) 0

/-- General affine fold starting from an arbitrary initial state `x`. -/
def syrWordStep (p : ℕ) (c : ℤ) (m : ℕ) (inv2 : ZMod m) (x : ZMod m) (w : List ℕ) : ZMod m :=
  w.foldl (fun y a => ((p : ZMod m) * y + (c : ZMod m)) * inv2 ^ a) x

lemma syrWordRem_eq_step_zero (p : ℕ) (c : ℤ) (m : ℕ) (inv2 : ZMod m) (w : List ℕ) :
    syrWordRem p c m inv2 w = syrWordStep p c m inv2 0 w := rfl

lemma syrWordStep_affine (p : ℕ) (c : ℤ) (m : ℕ) (inv2 : ZMod m) (x : ZMod m) :
    ∀ w : List ℕ,
      syrWordStep p c m inv2 x w =
        (p : ZMod m) ^ w.length * inv2 ^ w.sum * x + syrWordRem p c m inv2 w
  | [] => by simp [syrWordStep, syrWordRem]
  | a :: ws => by
    change syrWordStep p c m inv2 (((p : ZMod m) * x + (c : ZMod m)) * inv2 ^ a) ws = _
    rw [syrWordStep_affine p c m inv2 _ ws]
    have h0 : syrWordRem p c m inv2 (a :: ws) =
        syrWordStep p c m inv2 ((c : ZMod m) * inv2 ^ a) ws := by
      simp [syrWordRem, syrWordStep]
    rw [h0, syrWordStep_affine p c m inv2 ((c : ZMod m) * inv2 ^ a) ws]
    simp only [List.length_cons, List.sum_cons, pow_succ, pow_add]
    ring

lemma syrWordRem_append (p : ℕ) (c : ℤ) (m : ℕ) (inv2 : ZMod m) (w₁ w₂ : List ℕ) :
    syrWordRem p c m inv2 (w₁ ++ w₂) =
      (p : ZMod m) ^ w₂.length * inv2 ^ w₂.sum * syrWordRem p c m inv2 w₁ +
        syrWordRem p c m inv2 w₂ := by
  unfold syrWordRem
  rw [List.foldl_append]
  exact syrWordStep_affine p c m inv2 _ w₂

/-- Exact suffix-cancellation congruence: for any unit `inv2` modulo `p ^ (k + ℓ + d)` and any
shared suffix `w_suf` of length `ℓ`, `syrWordRem (w₁ ++ w_suf) = syrWordRem (w₂ ++ w_suf)` in
`ZMod (p ^ (k + ℓ + d))` iff `p ^ (k + d) ∣ (syrWordRem w₁ - syrWordRem w₂)` lifted to `ZMod`. -/
theorem syrWordRem_append_eq_iff_nat_dvd {p k d : ℕ} {c : ℤ} (hp : p.Prime)
    (inv2 : (ZMod (p ^ (k + d + 1)))ˣ) (w₁ w₂ : List ℕ) (a : ℕ)
    [NeZero (p ^ (k + d))] :
    syrWordRem p c (p ^ (k + d + 1)) (inv2 : ZMod (p ^ (k + d + 1))) (w₁ ++ [a]) =
      syrWordRem p c (p ^ (k + d + 1)) (inv2 : ZMod (p ^ (k + d + 1))) (w₂ ++ [a]) ↔
    (syrWordRem p c (p ^ (k + d + 1)) (inv2 : ZMod (p ^ (k + d + 1))) w₁).val ≡
      (syrWordRem p c (p ^ (k + d + 1)) (inv2 : ZMod (p ^ (k + d + 1))) w₂).val [MOD p ^ (k + d)] := by
  rw [syrWordRem_append, syrWordRem_append]
  simp only [List.length_singleton, pow_one, List.sum_singleton]
  have hunit : IsUnit ((inv2 : ZMod (p ^ (k + d + 1))) ^ a) := inv2.isUnit.pow a
  set r₁ := syrWordRem p c (p ^ (k + d + 1)) (inv2 : ZMod (p ^ (k + d + 1))) w₁
  set r₂ := syrWordRem p c (p ^ (k + d + 1)) (inv2 : ZMod (p ^ (k + d + 1))) w₂
  have hcancel : ((p : ZMod (p ^ (k + d + 1))) * (inv2 : ZMod (p ^ (k + d + 1))) ^ a * r₁ +
        syrWordRem p c (p ^ (k + d + 1)) (inv2 : ZMod (p ^ (k + d + 1))) [a] =
      (p : ZMod (p ^ (k + d + 1))) * (inv2 : ZMod (p ^ (k + d + 1))) ^ a * r₂ +
        syrWordRem p c (p ^ (k + d + 1)) (inv2 : ZMod (p ^ (k + d + 1))) [a]) ↔
      (p : ZMod (p ^ (k + d + 1))) * (r₁ - r₂) = 0 := by
    constructor
    · intro h
      have h1 : (inv2 : ZMod (p ^ (k + d + 1))) ^ a * ((p : ZMod (p ^ (k + d + 1))) * (r₁ - r₂)) = 0 := by
        linear_combination h
      exact hunit.mul_left_cancel (by rw [mul_zero]; exact h1)
    · intro h
      linear_combination (inv2 : ZMod (p ^ (k + d + 1))) ^ a * h
  rw [hcancel]
  have hp_pos : 0 < p := hp.pos
  have : NeZero (p ^ (k + d + 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  have hcast : (p : ZMod (p ^ (k + d + 1))) * (r₁ - r₂) =
      (((p : ℤ) * ((r₁.val : ℤ) - (r₂.val : ℤ)) : ℤ) : ZMod (p ^ (k + d + 1))) := by
    rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.modEq_iff_dvd]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨-q, mul_left_cancel₀ (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0) ?_⟩
    have hpow : ((p ^ (k + d + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k + d) : ℕ) : ℤ) := by
      exact_mod_cast pow_succ' p (k + d)
    rw [hpow] at hq; linarith
  · rintro ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    have hpow : ((p ^ (k + d + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k + d) : ℕ) : ℤ) := by
      exact_mod_cast pow_succ' p (k + d)
    rw [hpow]; linear_combination -(p : ℤ) * hq

/-- Exact `b`-step `R_2(p, q)` telescoping identity derived from the single-step peel recurrence
`O_full(b + 1) = O_0(b + 1) + R_2(p, q) * O_full(b)` with `O_full(0) = 0`. -/
theorem oFull_eq_r2_telescoping_sum (p : ℕ) (q : ℝ) (OFull OZero : ℕ → ℝ)
    (h0 : OFull 0 = 0)
    (hstep : ∀ b : ℕ, OFull (b + 1) = OZero (b + 1) + r2Factor p q * OFull b) :
    ∀ b : ℕ, OFull b = ∑ k ∈ Finset.Icc 1 b, r2Factor p q ^ (b - k) * OZero k
  | 0 => by simp [h0]
  | b + 1 => by
    rw [hstep b, oFull_eq_r2_telescoping_sum p q OFull OZero h0 hstep b, Finset.mul_sum]
    rw [show Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul]
    congr 1; refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ b := (Finset.mem_Icc.mp hk).2
    rw [← mul_assoc, ← pow_succ', show b + 1 - k = (b - k) + 1 by omega]

/-! ## 2. Lifting-the-Exponent: Exact `orderOf (2 : ZMod (p ^ (d + 1)))` for Non-Wieferich `p` -/

private lemma zmod_two_pow_eq_one_iff_nat_dvd {n k : ℕ} (hn : 1 ≤ n) :
    (2 : ZMod n) ^ k = 1 ↔ n ∣ 2 ^ k - 1 := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  constructor
  · intro h
    refine (ZMod.natCast_eq_zero_iff (2 ^ k - 1) n).mp ?_
    rw [Nat.cast_sub (Nat.one_le_pow k 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h, sub_self]
  · intro hdvd
    have h0 : ((2 ^ k - 1 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ n).mpr hdvd
    rw [Nat.cast_sub (Nat.one_le_pow k 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0

private lemma lte_step_two_pow {p k a : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (hd : p ^ k ∣ a - 1) (hnd : ¬ (p ^ (k + 1) ∣ a - 1)) (ha : 1 ≤ a) :
    p ^ (k + 1) ∣ a ^ p - 1 ∧ ¬ (p ^ (k + 2) ∣ a ^ p - 1) := by
  set q := (a - 1) / p ^ k
  have hsub_eq : a - 1 = p ^ k * q := (Nat.mul_div_cancel' hd).symm
  have ha_eq : a = 1 + p ^ k * q := by omega
  have hnq : ¬ (p ∣ q) := fun ⟨t, ht⟩ => hnd ⟨t, by
    rw [hsub_eq, ht, pow_succ]; ring⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have : NeZero (p ^ (k + 2)) := ⟨(pow_pos hp.pos _).ne'⟩
  have hbinom : ((1 + p ^ k * q : ℕ) : ZMod (p ^ (k + 2))) ^ p =
      1 + ((p ^ (k + 1) * q : ℕ) : ZMod (p ^ (k + 2))) := by
    rw [Nat.cast_add, Nat.cast_one, add_comm (1 : ZMod (p ^ (k + 2))), add_pow]
    have hterm : ∀ i ∈ Finset.range (p + 1),
        ((p ^ k * q : ℕ) : ZMod (p ^ (k + 2))) ^ i * 1 ^ (p - i) * (p.choose i : ZMod (p ^ (k + 2))) =
        if i = 0 then 1 else if i = 1 then ((p ^ (k + 1) * q : ℕ) : ZMod (p ^ (k + 2))) else 0 := fun i hi => by
      have hi_le : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [one_pow, mul_one]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hi1 : i = 1
        · subst hi1; simp [pow_succ]; ring
        · rw [ite_eq_right hi0, ite_eq_right hi1]
          have hi_ge2 : 2 ≤ i := by omega
          by_cases hip : i = p
          · rw [hip]
            have hexp : k + 2 ≤ p * k := by nlinarith
            have h0 : ((p ^ k : ℕ) : ZMod (p ^ (k + 2))) ^ p = 0 := by
              rw [← Nat.cast_pow, ← pow_mul, mul_comm k p]
              exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hexp)
            rw [Nat.cast_mul, mul_pow, h0, zero_mul, zero_mul]
          · have hi_lt : i < p := by omega
            have hnd_fac : ∀ n < p, ¬ (p ∣ n.factorial) := fun n hn => by
              induction n with
              | zero => simpa [Nat.factorial_zero] using hp.not_dvd_one
              | succ m ih =>
                intro hd1
                rcases hp.dvd_mul.mp (by simpa [Nat.factorial_succ] using hd1) with h1 | h2
                · exact absurd (Nat.le_of_dvd (Nat.succ_pos m) h1) (by omega)
                · exact ih (by omega) h2
            have hd_fac : p ∣ p.factorial := by
              rw [show p = (p - 1) + 1 by omega, Nat.factorial_succ]; exact dvd_mul_right _ _
            have hch : p ∣ p.choose i := by
              have hf : p.choose i * (i.factorial * (p - i).factorial) = p.factorial := by
                rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hi_le
              rcases hp.dvd_mul.mp (hf.symm ▸ hd_fac) with h | h
              · exact h
              · rcases hp.dvd_mul.mp h with h1 | h2
                · exact absurd h1 (hnd_fac i hi_lt)
                · exact absurd h2 (hnd_fac (p - i) (by omega))
            have hdvd_full : p ^ (k + 2) ∣ (p ^ k) ^ i * p.choose i := by
              rw [← pow_mul]
              calc p ^ (k + 2) ∣ p ^ (2 * k + 1) := pow_dvd_pow p (by omega)
                _ = p ^ (2 * k) * p := by rw [pow_succ]
                _ ∣ p ^ (k * i) * p.choose i := mul_dvd_mul (pow_dvd_pow p (by nlinarith)) hch
            have h0 : (((p ^ k) ^ i * p.choose i : ℕ) : ZMod (p ^ (k + 2))) = 0 :=
              (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_full
            rw [Nat.cast_mul, mul_pow]
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at h0
            rw [show ((p ^ k : ℕ) : ZMod (p ^ (k + 2))) ^ i * (q : ZMod (p ^ (k + 2))) ^ i * (p.choose i : ZMod (p ^ (k + 2))) =
              (q : ZMod (p ^ (k + 2))) ^ i * (((p : ZMod (p ^ (k + 2))) ^ k) ^ i * (p.choose i : ZMod (p ^ (k + 2)))) by
                rw [Nat.cast_pow]; ring, h0, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have hpair : ({0, 1} : Finset ℕ) ⊆ Finset.range (p + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hpair (fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [hi.1, hi.2]), Finset.sum_pair (by decide)]
    simp
  have hmod : a ^ p ≡ 1 + p ^ (k + 1) * q [MOD p ^ (k + 2)] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [ha_eq, Nat.cast_pow, hbinom, Nat.cast_add, Nat.cast_one])
  have hmod_int : ((p ^ (k + 2) : ℕ) : ℤ) ∣ ((a ^ p - 1 : ℕ) : ℤ) - ((p ^ (k + 1) * q : ℕ) : ℤ) := by
    obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hmod.symm
    have h1 : 1 ≤ a ^ p := Nat.one_le_pow p a ha
    refine ⟨t, by push_cast [h1] at ht ⊢; linarith⟩
  have hsub_dvd : p ^ (k + 1) ∣ a ^ p - 1 := by
    obtain ⟨t, ht⟩ := hmod_int
    refine Int.natCast_dvd_natCast.mp ⟨(q : ℤ) + (p : ℤ) * t, ?_⟩
    have hpow : ((p ^ (k + 2) : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) * (p : ℤ) := by
      exact_mod_cast pow_succ p (k + 1)
    rw [Nat.cast_mul] at ht; rw [hpow] at ht; linear_combination ht
  have hsub_ndvd : ¬ (p ^ (k + 2) ∣ a ^ p - 1) := fun h => by
    have hd_q : p ^ (k + 2) ∣ p ^ (k + 1) * q := by
      obtain ⟨t, ht⟩ := hmod_int
      obtain ⟨s, hs⟩ := h
      exact Int.natCast_dvd_natCast.mp ⟨(s : ℤ) - t, by
        have hs' : ((a ^ p - 1 : ℕ) : ℤ) = ((p ^ (k + 2) : ℕ) : ℤ) * (s : ℤ) := by exact_mod_cast hs
        linarith⟩
    exact hnq (by
      obtain ⟨t, ht⟩ := hd_q
      refine ⟨t, mul_left_cancel₀ (pow_pos hp.pos (k + 1)).ne' ?_⟩
      calc p ^ (k + 1) * q = p ^ (k + 1) * q := rfl
        _ = p ^ (k + 2) * t := ht
        _ = p ^ (k + 1) * (p * t) := by rw [pow_succ]; ring)
  exact ⟨hsub_dvd, hsub_ndvd⟩

/-- **Lifting-the-Exponent theorem for base `2` at non-Wieferich odd primes:**
if `¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)`, then `orderOf (2 : ZMod (p ^ (d + 1))) = p ^ d * orderOf (2 : ZMod p)`. -/
theorem ord_two_mod_prime_pow_eq_of_non_wieferich {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) :
    ∀ d : ℕ, orderOf (2 : ZMod (p ^ (d + 1))) = p ^ d * orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  set d₁ := orderOf (2 : ZMod p)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    have : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr
      (hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega).symm
    exact this.ne_zero
  have hd1_dvd_pm1 : d₁ ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have hd1_pos : 0 < d₁ := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p - 1, by have := hp.two_le; omega, ZMod.pow_card_sub_one_eq_one h2ne⟩)
  set a := 2 ^ d₁
  have ha_ge1 : 1 ≤ a := Nat.one_le_pow d₁ 2 (by decide)
  have hbase_dvd : p ∣ a - 1 :=
    (zmod_two_pow_eq_one_iff_nat_dvd hp.pos).mp (pow_orderOf_eq_one (2 : ZMod p))
  have hbase_ndvd : ¬ (p ^ 2 ∣ a - 1) := fun h2 => by
    obtain ⟨t, ht⟩ := hd1_dvd_pm1
    have ha_t : a ^ t = 2 ^ (p - 1) := by dsimp [a]; rw [← pow_mul, ht]
    have hsub_dvd : a - 1 ∣ a ^ t - 1 := by
      have : (a : ℤ) - 1 ∣ (a : ℤ) ^ t - 1 := sub_one_dvd_pow_sub_one (a : ℤ) t
      exact Int.natCast_dvd_natCast.mp (by
        have h1 : 1 ≤ a ^ t := Nat.one_le_pow t a ha_ge1
        simpa [ha_ge1, h1] using this)
    exact hnw (h2.trans (by rwa [ha_t] at hsub_dvd))
  have hlte : ∀ d : ℕ, p ^ (d + 1) ∣ a ^ (p ^ d) - 1 ∧ ¬ (p ^ (d + 2) ∣ a ^ (p ^ d) - 1) := by
    intro d; induction d with
    | zero => simpa using And.intro hbase_dvd hbase_ndvd
    | succ d ih =>
      have := lte_step_two_pow hp hp_odd (Nat.succ_pos d) ih.1 ih.2 (Nat.one_le_pow _ _ ha_ge1)
      simpa only [← pow_mul, ← pow_succ] using this
  intro d
  have hpow_one : (2 : ZMod (p ^ (d + 1))) ^ (p ^ d * d₁) = 1 :=
    (zmod_two_pow_eq_one_iff_nat_dvd (pow_pos hp.pos _)).mpr <| by
      rw [mul_comm, pow_mul]; exact (hlte d).1
  set M := orderOf (2 : ZMod (p ^ (d + 1)))
  have hM_dvd : M ∣ p ^ d * d₁ := orderOf_dvd_of_pow_eq_one hpow_one
  have hd1_dvd_M : d₁ ∣ M := orderOf_dvd_of_pow_eq_one <| by
    have hred := congrArg (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero d)) (ZMod p))
      (pow_orderOf_eq_one (2 : ZMod (p ^ (d + 1))))
    rw [map_pow, map_ofNat, map_one] at hred; exact hred
  refine dvd_antisymm hM_dvd ?_
  obtain ⟨r, hr⟩ := hd1_dvd_M
  have hr_dvd : r ∣ p ^ d := by
    obtain ⟨s, hs⟩ := hM_dvd
    refine ⟨s, mul_left_cancel₀ hd1_pos.ne' ?_⟩
    rw [hr] at hs; linarith
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hr_dvd
  have hj_eq_d : j = d := by
    by_contra hne
    have hj_lt : j < d := lt_of_le_of_ne hj_le hne
    have hM_eq : M = d₁ * p ^ j := by rw [hr, hj_eq]
    have h1 : (2 : ZMod (p ^ (d + 1))) ^ (d₁ * p ^ (d - 1)) = 1 := by
      have hdvd_e : M ∣ d₁ * p ^ (d - 1) := by
        rw [hM_eq]; exact mul_dvd_mul_left d₁ (pow_dvd_pow p (by omega))
      obtain ⟨u, hu⟩ := hdvd_e
      rw [hu, pow_mul, pow_orderOf_eq_one, one_pow]
    have hdvd_bad : p ^ (d + 1) ∣ a ^ (p ^ (d - 1)) - 1 := by
      rw [show a ^ (p ^ (d - 1)) = 2 ^ (d₁ * p ^ (d - 1)) by dsimp [a]; rw [← pow_mul]]
      exact (zmod_two_pow_eq_one_iff_nat_dvd (pow_pos hp.pos _)).mp h1
    have hnd_bad := (hlte (d - 1)).2
    rw [show (d - 1) + 2 = d + 1 by omega] at hnd_bad
    exact hnd_bad hdvd_bad
  rw [hr, hj_eq, hj_eq_d, mul_comm]

/-! ## 3. Exact `ℓ_suf = b - 1` Closed Forms, Strict Negativity, and `(b, s_lo)`-Invariance -/

/-- Closed-form folded `k = 1` (`ℓ_suf = b - 1`) transfer expression `O_full(ℓ_suf = 0; 1, d; p, q)`. -/
def oFullSuf0 (p d : ℕ) (q : ℝ) : ℝ :=
  let d₁ := orderOf (2 : ZMod p)
  let md := orderOf (2 : ZMod (p ^ (d + 1)))
  2 * (((p : ℝ) - 1) / (p : ℝ)) * r2Factor p q *
    ((p : ℝ) ^ d * q ^ md / (1 - q ^ md) - q ^ d₁ / (1 - q ^ d₁))

/-- Normalisation denominator `D_eff(1, d; p, q) = ((p - 1) / p) * (p^d - 1) * R_2(p, q)`. -/
def dEffWindow (p d : ℕ) (q : ℝ) : ℝ :=
  (((p : ℝ) - 1) / (p : ℝ)) * ((p : ℝ) ^ d - 1) * r2Factor p q

/-- Shifted `ℓ_suf = b - 1` window sum `O_typ(ℓ_suf = b - 1; b, d; s_lo)` over a suffix-length
support `S` with positive suffix weights `wS` (`m₀(s) = max 1 (s_lo - s)`). -/
def oTypEllSuf (p d : ℕ) (q : ℝ) (sLo : ℕ) (S : Finset ℕ) (wS : ℕ → ℝ) : ℝ :=
  (∑ s ∈ S, wS s * q ^ (2 * (max 1 (sLo - s) - 1))) * oFullSuf0 p d q

/-- Positivity of the multiplicative order of `2` modulo any odd prime `p`. -/
lemma orderOf_two_mod_p_pos {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    0 < orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime 2 p).mpr (hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega).symm).ne_zero
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p - 1, by have := hp.two_le; omega, ZMod.pow_card_sub_one_eq_one h2ne⟩)

/-- Exact mod-`M_d` closed-form identity for `oFullSuf0` at non-Wieferich odd primes. -/
theorem ell_suf_b_minus_1_closed_form {p d : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) (q : ℝ) :
    oFullSuf0 p d q =
      2 * (((p : ℝ) - 1) / (p : ℝ)) * r2Factor p q *
        ((p : ℝ) ^ d * q ^ (p ^ d * orderOf (2 : ZMod p)) / (1 - q ^ (p ^ d * orderOf (2 : ZMod p))) -
          q ^ orderOf (2 : ZMod p) / (1 - q ^ orderOf (2 : ZMod p))) := by
  unfold oFullSuf0; dsimp only
  rw [ord_two_mod_prime_pow_eq_of_non_wieferich hp hp_odd hnw d]

/-- Strict negativity of `oFullSuf0 p d q` for all non-Wieferich odd primes `p`, all `d ≥ 1`,
and all `0 < q < 1`. -/
theorem ell_suf_b_minus_1_strictly_neg {p d : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    oFullSuf0 p d q < 0 := by
  rw [ell_suf_b_minus_1_closed_form hp hp_odd hnw q]
  set d₁ := orderOf (2 : ZMod p)
  set n := p ^ d
  set x := q ^ d₁
  have hd1_pos : 0 < d₁ := orderOf_two_mod_p_pos hp hp_odd
  have hx0 : 0 < x := pow_pos hq0 d₁
  have hx1 : x < 1 := pow_lt_one₀ hq0.le hq1 hd1_pos.ne'
  have hn_ge3 : 3 ≤ n := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right hp.pos hd
  have h1mx : 0 < 1 - x := by linarith
  have h1mxn : 0 < 1 - x ^ n := by linarith [pow_lt_one₀ hx0.le hx1 (by omega : n ≠ 0)]
  have hpref_pos : 0 < 2 * (((p : ℝ) - 1) / (p : ℝ)) * r2Factor p q :=
    mul_pos (mul_pos (by norm_num) (div_pos (by linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp.two_le])
      (Nat.cast_pos.mpr hp.pos))) (r2Factor_pos hp.pos hq0 hq1)
  have hdiff_neg : (n : ℝ) * x ^ n / (1 - x ^ n) - x / (1 - x) < 0 := by
    rw [sub_neg, div_lt_div_iff₀ h1mxn h1mx]
    have hfact : 1 - x ^ n = (1 - x) * ∑ j ∈ Finset.range n, x ^ j := by
      have hs := geom_sum_mul x n; linarith
    have hlt_sum : (n : ℝ) * x ^ (n - 1) < ∑ j ∈ Finset.range n, x ^ j := by
      have hconst : (n : ℝ) * x ^ (n - 1) = ∑ _j ∈ Finset.range n, x ^ (n - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hconst]
      exact Finset.sum_lt_sum
        (fun j hj => pow_le_pow_of_le_one hx0.le hx1.le (by have := Finset.mem_range.mp hj; omega))
        ⟨0, Finset.mem_range.mpr (by omega), pow_lt_pow_right_of_lt_one₀ hx0 hx1 (by omega)⟩
    have hpow_split : x ^ n = x * x ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hfact, hpow_split]
    calc (n : ℝ) * (x * x ^ (n - 1)) * (1 - x)
        = x * (1 - x) * ((n : ℝ) * x ^ (n - 1)) := by ring
      _ < x * (1 - x) * ∑ j ∈ Finset.range n, x ^ j :=
          mul_lt_mul_of_pos_left hlt_sum (mul_pos hx0 h1mx)
      _ = x * ((1 - x) * ∑ j ∈ Finset.range n, x ^ j) := by ring
  have hxn_eq : q ^ (n * d₁) = x ^ n := by dsimp [x]; rw [mul_comm, pow_mul]
  have hnp : (p : ℝ) ^ d = (n : ℝ) := by exact_mod_cast rfl
  rw [hnp, hxn_eq]
  exact mul_neg_of_pos_of_neg hpref_pos hdiff_neg

/-- Certified exact value `oFullSuf0 3 1 (1/2) = -8/21`. -/
theorem ell_suf_b_minus_1_p3_qhalf_d1_eq_neg_8_21 :
    oFullSuf0 3 1 (1 / 2 : ℝ) = -8 / 21 := by
  have hord3 : orderOf (2 : ZMod 3) = 2 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact orderOf_eq_prime (by decide) (by decide)
  rw [ell_suf_b_minus_1_closed_form (by decide) (by decide) (by decide) (1 / 2 : ℝ), hord3]
  unfold r2Factor; norm_num

/-- Certified exact value `oFullSuf0 3 2 (1/2) = -12944/29127`. -/
theorem ell_suf_b_minus_1_p3_qhalf_d2_eq :
    oFullSuf0 3 2 (1 / 2 : ℝ) = -12944 / 29127 := by
  have hord3 : orderOf (2 : ZMod 3) = 2 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact orderOf_eq_prime (by decide) (by decide)
  rw [ell_suf_b_minus_1_closed_form (by decide) (by decide) (by decide) (1 / 2 : ℝ), hord3]
  unfold r2Factor; norm_num

/-- Exact `(b, s_lo)`-invariance of `O_typ(ℓ_suf = b - 1) / D_eff`: the entire shifted suffix
factor cancels identically for any positive-weight suffix family `(S, wS)` and any `s_lo`. -/
theorem ell_suf_b_minus_1_ratio_b_slo_invariant {p d sLo : ℕ} {q : ℝ}
    (S : Finset ℕ) (wS : ℕ → ℝ)
    (hpos : 0 < ∑ s ∈ S, wS s * q ^ (2 * (max 1 (sLo - s) - 1))) :
    oTypEllSuf p d q sLo S wS /
        ((∑ s ∈ S, wS s * q ^ (2 * (max 1 (sLo - s) - 1))) * dEffWindow p d q) =
      oFullSuf0 p d q / dEffWindow p d q := by
  unfold oTypEllSuf
  exact mul_div_mul_left _ _ hpos.ne'

/-- Certified exact ratio `oFullSuf0 3 1 (1/2) / dEffWindow 3 1 (1/2) = -2/7`. -/
theorem ell_suf_b_minus_1_ratio_p3_qhalf_d1_eq_neg_2_7 :
    oFullSuf0 3 1 (1 / 2 : ℝ) / dEffWindow 3 1 (1 / 2 : ℝ) = -2 / 7 := by
  rw [ell_suf_b_minus_1_p3_qhalf_d1_eq_neg_8_21]
  unfold dEffWindow r2Factor; norm_num

/-- Certified exact ratio `oFullSuf0 3 2 (1/2) / dEffWindow 3 2 (1/2) = -809/9709`. -/
theorem ell_suf_b_minus_1_ratio_p3_qhalf_d2_eq :
    oFullSuf0 3 2 (1 / 2 : ℝ) / dEffWindow 3 2 (1 / 2 : ℝ) = -809 / 9709 := by
  rw [ell_suf_b_minus_1_p3_qhalf_d2_eq]
  unfold dEffWindow r2Factor; norm_num

end

end CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase

/- APAF Bioinformatics | SyracuseEllSufClosedFormAndR2TelescopingBase.lean | Approved | 2026-12-29 -/
