/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovHenselAndPositivityBase
import CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
import CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore

/-!
# Rank-1 Odometer Pullback Coordinates, Conjugacy & Top-Digit Shear (`#670` Base, `W3-C1`)

Proves unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hubs;
`collatz_conjecture_closed = false`) for every odd prime `p ≥ 3` with
`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)` (instantiated explicitly for `p = 3` and `p = 5`):

1. Certified primitive-root primes `orderOf_two_mod_three_sq` and `orderOf_two_mod_five_sq`.
2. Hensel expansion of `b = 2^(p - 1)` (`odoBase_pow_prime_pow_mod`, `odoBase_pow_totient_mod`).
3. Bijective rank-1 coordinates `rank1Coord p M r₀ u = 2^{(p-1)p^M - r₀} b^u mod p^{M+1}`
   (`rank1Coord_mem`, `rank1Coord_injOn`, `rank1Coord_image_eq`).
4. Odometer pullback map `odoGMap p M`, exact mod-`p^{M-1}` top-digit shear
   `odoGMap_top_digit_shear` (`M ≥ 2`), and exact `d₀`-to-`1` fibre cardinality
   `odoGMap_fiber_card` (`p - 1` preimages per `w < p^{M-1}`).
5. Autonomous cyclic resolvent `cyclicResolvent`, transfer operator `odoLStep`, and `odoF`.
-/

namespace CollatzAnalytic.KrasikovRank1OdometerPullbackBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase

/-! ## 1. Definitions -/

/-- Odometer generator `b = 2^(p - 1)`. -/
def odoBase (p : ℕ) : ℕ := 2 ^ (p - 1)

/-- Leading Hensel digit `κ_p = ((2^(p - 1) - 1) / p) % p`. -/
def odoKap (p : ℕ) : ℕ := ((odoBase p - 1) / p) % p

/-- Bijective rank-1 coordinate `r ≡ 2^{-r₀} b^u (mod p^{M+1})`. -/
def rank1Coord (p M r₀ u : ℕ) : ℕ := (2 ^ ((p - 1) * p ^ M - r₀) * (odoBase p) ^ u) % p ^ (M + 1)

/-- Rank-1 prefactor `c_{r₀}(p, α) = p (2^α - 1) 2^{-r₀ α}`. -/
def rank1Weight (p : ℕ) (α : ℝ) (r₀ : ℕ) : ℝ :=
  (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-((r₀ : ℕ) : ℝ) * α)

/-- Normalized `p`-adic quotient `γ_p^{(M)}(v) = ((b^{v % p^M} - 1) / p) % p^M`. -/
def odoGamma (p M v : ℕ) : ℕ := (((odoBase p) ^ (v % p ^ M) - 1) / p) % p ^ M

/-- Unique phase index `r₀ ∈ {1, ..., p - 1}` with `2^{r₀} * γ_p(v) ≡ 1 (mod p)`. -/
def odoR0 (p v : ℕ) : ℕ :=
  if h : ∃ r₀ ∈ Finset.Icc 1 (p - 1), (2 ^ r₀ * odoGamma p 1 v) % p = 1
  then Classical.choose h else 1

/-- Odometer pullback map `g_p^{(M)} : {v < p^M | p ∤ v} → range (p^{M-1})`. -/
def odoGMap (p M v : ℕ) : ℕ :=
  if h : ∃ u < p ^ (M - 1), (2 ^ odoR0 p v * odoGamma p M v) % p ^ M = (odoBase p ^ u) % p ^ M
  then Classical.choose h else 0

/-- Exact cyclic resolvent `((I - q S)⁻¹ src)(u)` on `ℤ / n ℤ`. -/
def cyclicResolvent (n : ℕ) (q : ℝ) (src : ℕ → ℝ) (u : ℕ) : ℝ :=
  (1 - q ^ n)⁻¹ * ∑ m ∈ Finset.range n, q ^ m * src ((u + m) % n)

/-- Autonomous scalar transfer `L_{p, α} : (ℤ / p^M ℤ → ℝ) → (ℤ / p^{M+1} ℤ → ℝ)`. -/
def odoLStep (p : ℕ) (α : ℝ) (M : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  cyclicResolvent (p ^ (M + 1)) ((2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α))
    (fun v => if v % p ≠ 0 then rank1Weight p α (odoR0 p v) * f (odoGMap p (M + 1) v) else 0) u

/-- Autonomous rank-1 density sequence `F_M` (`F₁ = (I - q_odo S)⁻¹ 1_{p ∤ v}`, `F_{M+1} = L_{p, α} F_M`). -/
def odoF (p : ℕ) (α : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | 1 => cyclicResolvent p ((2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α)) (fun v => if v % p ≠ 0 then 1 else 0)
  | M + 2 => odoLStep p α (M + 1) (odoF p α (M + 1))

/-! ## 2. Certified Primes `p = 3, 5` & Hensel Expansion of `b = 2^(p - 1)` -/

/-- Certified `p = 3` primitive-root condition. -/
lemma orderOf_two_mod_three_sq : orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) := by
  have hd : orderOf (2 : ZMod 9) ∣ 6 := orderOf_dvd_of_pow_eq_one (by decide)
  change orderOf (2 : ZMod 9) = 6
  have hle : orderOf (2 : ZMod 9) ≤ 6 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < orderOf (2 : ZMod 9) := Nat.pos_of_dvd_of_pos hd (by decide)
  have hdiv : ∀ k ∈ Finset.range 7, 0 < k → k ∣ 6 → k ≠ 6 → k ∣ 2 ∨ k ∣ 3 := by decide
  by_contra hne
  rcases hdiv _ (Finset.mem_range.mpr (by omega)) hpos hd hne with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
    [exact (by decide : (2 : ZMod 9) ^ 2 ≠ 1) (by rw [hq, pow_mul, pow_orderOf_eq_one, one_pow]);
     exact (by decide : (2 : ZMod 9) ^ 3 ≠ 1) (by rw [hq, pow_mul, pow_orderOf_eq_one, one_pow])]

lemma orderOf_two_mod_five_sq : orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1) := by
  have hd : orderOf (2 : ZMod 25) ∣ 20 := orderOf_dvd_of_pow_eq_one (by decide)
  change orderOf (2 : ZMod 25) = 20
  have hle : orderOf (2 : ZMod 25) ≤ 20 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < orderOf (2 : ZMod 25) := Nat.pos_of_dvd_of_pos hd (by decide)
  have hdiv : ∀ k ∈ Finset.range 21, 0 < k → k ∣ 20 → k ≠ 20 → k ∣ 4 ∨ k ∣ 10 := by decide
  by_contra hne
  rcases hdiv _ (Finset.mem_range.mpr (by omega)) hpos hd hne with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
    [exact (by decide : (2 : ZMod 25) ^ 4 ≠ 1) (by rw [hq, pow_mul, pow_orderOf_eq_one, one_pow]);
     exact (by decide : (2 : ZMod 25) ^ 10 ≠ 1) (by rw [hq, pow_mul, pow_orderOf_eq_one, one_pow])]

lemma odoBase_mod_p_eq_one {p : ℕ} (hp : p.Prime) (_hp_odd : p % 2 = 1) : odoBase p % p = 1 := by
  have hcop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega).symm
  have h := Nat.ModEq.pow_totient hcop; rw [Nat.totient_prime hp] at h
  change (2 ^ (p - 1)) % p = 1 % p at h; rwa [Nat.mod_eq_of_lt hp.one_lt] at h

lemma odoKap_ne_zero {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) : odoKap p ≠ 0 := by
  intro hz
  have h1 := odoBase_mod_p_eq_one hp hp_odd
  have hge1 : 1 ≤ odoBase p := Nat.one_le_two_pow
  have hsub_dvd : p ∣ odoBase p - 1 := by
    have hdm := Nat.mod_add_div (odoBase p) p; rw [h1] at hdm; exact ⟨odoBase p / p, by omega⟩
  have hmul : odoBase p - 1 = p * ((odoBase p - 1) / p) := (Nat.mul_div_cancel' hsub_dvd).symm
  rcases Nat.dvd_of_mod_eq_zero hz with ⟨t, ht⟩
  have heq : odoBase p = 1 + t * p ^ 2 := by
    have h0 : odoBase p - 1 = t * p ^ 2 := by rw [hmul, ht]; ring
    omega
  have hpow : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    have hc : ((odoBase p : ℕ) : ZMod (p ^ 2)) = ((1 + t * p ^ 2 : ℕ) : ZMod (p ^ 2)) :=
      congrArg Nat.cast heq
    simpa [odoBase, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hc
  have hdvd := orderOf_dvd_of_pow_eq_one hpow; rw [hord2] at hdvd
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd
  have : p - 1 < p * (p - 1) := lt_mul_of_one_lt_left (Nat.sub_pos_of_lt hp.one_lt) hp.one_lt
  omega

private lemma dvd_choose_self_nat {p i : ℕ} (hp : p.Prime) (hi0 : 0 < i) (hip : i < p) :
    p ∣ Nat.choose p i := by
  have hfact : ∀ n : ℕ, p ∣ n.factorial → p ≤ n := by
    intro n; induction n with
    | zero => intro hd; exact absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)
    | succ n ih =>
        intro hd; rw [Nat.factorial_succ] at hd
        rcases hp.dvd_mul.mp hd with h1 | h2
        · exact Nat.le_of_dvd (Nat.succ_pos n) h1
        · exact (ih h2).trans (Nat.le_succ n)
  have h1 : i.factorial * (p - i).factorial * Nat.choose p i = p.factorial := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using Nat.choose_mul_factorial_mul_factorial hip.le
  rcases hp.dvd_mul.mp (h1 ▸ Nat.dvd_factorial hp.pos le_rfl) with hfac | hch
  · rcases hp.dvd_mul.mp hfac with hf1 | hf2 <;>
      [exact absurd (hfact i hf1) (by omega); exact absurd (hfact (p - i) hf2) (by omega)]
  · exact hch

private lemma one_add_mul_pow_p_mod {p k a : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) :
    (1 + a * p ^ k) ^ p ≡ 1 + a * p ^ (k + 1) [MOD p ^ (k + 2)] := by
  have hbin : (1 + a * p ^ k) ^ p =
      1 + a * p ^ (k + 1) + ∑ i ∈ Finset.Icc 2 p, Nat.choose p i * (a * p ^ k) ^ i := by
    rw [add_comm 1, add_pow]; simp only [Nat.cast_id]
    have hsplit := Finset.sum_range_add (fun i => (a * p ^ k) ^ i * 1 ^ (p - i) * p.choose i) 2 (p - 1)
    rw [show 2 + (p - 1) = p + 1 by have := hp.two_le; omega] at hsplit
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, pow_one, Nat.choose_one_right]
    have hrew : ∑ i ∈ Finset.range (p - 1), (a * p ^ k) ^ (2 + i) * p.choose (2 + i) =
        ∑ i ∈ Finset.Icc 2 p, Nat.choose p i * (a * p ^ k) ^ i :=
      Finset.sum_nbij (fun i => 2 + i)
        (fun i hi => by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h => by dsimp only at h; omega)
        (fun j hj => by rw [Finset.mem_coe, Finset.mem_Icc] at hj; exact ⟨j - 2, by simp; omega, by dsimp; omega⟩)
        (fun _ _ => mul_comm _ _)
    rw [hrew, show a * p ^ k * p = a * p ^ (k + 1) by rw [pow_succ]; ring]
  have hdvd : p ^ (k + 2) ∣ ∑ i ∈ Finset.Icc 2 p, Nat.choose p i * (a * p ^ k) ^ i :=
    Finset.dvd_sum fun i hi => by
      rw [Finset.mem_Icc] at hi; rw [mul_pow, ← pow_mul]
      by_cases hlt : i < p
      · rw [show p ^ (k + 2) = p * p ^ (k + 1) by rw [pow_succ']]
        exact mul_dvd_mul (dvd_choose_self_nat hp (by omega) hlt)
          (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by nlinarith : k + 1 ≤ k * i)) _)
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by nlinarith : k + 2 ≤ k * i)) _) _
  rw [hbin]; rcases hdvd with ⟨q, hq⟩; rw [hq]
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨-(q : ℤ), by push_cast; ring⟩)

private lemma cancel_mul_p_modEq {p k a b : ℕ} (hp : p.Prime)
    (h : p * a + 1 ≡ p * b + 1 [MOD p ^ (k + 1)]) : a ≡ b [MOD p ^ k] := by
  have hz : ((p * a + 1 : ℕ) : ℤ) ≡ ((p * b + 1 : ℕ) : ℤ) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by exact_mod_cast h
  rcases Int.modEq_iff_dvd.mp hz with ⟨q, hq⟩
  have hsub : (b : ℤ) - (a : ℤ) = ((p ^ k : ℕ) : ℤ) * q :=
    mul_left_cancel₀ (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0) (by
      push_cast at hq ⊢; rw [show (p : ℤ) * ((p : ℤ) ^ k * q) = (p : ℤ) ^ (k + 1) * q by rw [pow_succ']; ring]; linarith)
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨q, hsub⟩)

private lemma cancel_mul_pow_modEq {p k m a b : ℕ} (hp : p.Prime)
    (h : a * p ^ k ≡ b * p ^ k [MOD p ^ (k + m)]) : a ≡ b [MOD p ^ m] := by
  have hz : ((a * p ^ k : ℕ) : ℤ) ≡ ((b * p ^ k : ℕ) : ℤ) [ZMOD ((p ^ (k + m) : ℕ) : ℤ)] := by exact_mod_cast h
  rcases Int.modEq_iff_dvd.mp hz with ⟨q, hq⟩
  have hsub : (b : ℤ) - (a : ℤ) = ((p ^ m : ℕ) : ℤ) * q :=
    mul_right_cancel₀ (by exact_mod_cast (pow_pos hp.pos k).ne' : ((p ^ k : ℕ) : ℤ) ≠ 0) (by
      push_cast at hq ⊢; rw [show (p : ℤ) ^ m * q * (p : ℤ) ^ k = (p : ℤ) ^ (k + m) * q by rw [pow_add]; ring]; linarith)
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨q, hsub⟩)

private lemma odoBase_pow_pos {p n : ℕ} : 0 < (odoBase p) ^ n := pow_pos (pow_pos (by decide) _) _

lemma odoBase_pow_prime_pow_mod {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ∀ j : ℕ, (odoBase p) ^ (p ^ j) ≡ 1 + odoKap p * p ^ (j + 1) [MOD p ^ (j + 2)]
  | 0 => by
      have h1 := odoBase_mod_p_eq_one hp hp_odd
      have hge1 : 1 ≤ odoBase p := Nat.one_le_two_pow
      have hsd : p ∣ odoBase p - 1 := by
        have := Nat.mod_add_div (odoBase p) p; rw [h1] at this; exact ⟨odoBase p / p, by omega⟩
      have hdiv : odoBase p = 1 + ((odoBase p - 1) / p) * p := by
        have := Nat.mul_div_cancel' hsd; rw [mul_comm] at this; omega
      have hmod := Nat.mod_add_div ((odoBase p - 1) / p) p
      have heq : odoBase p = 1 + odoKap p * p + (((odoBase p - 1) / p) / p) * p ^ 2 := by
        unfold odoKap; rw [pow_two]; nlinarith
      simp only [pow_zero, pow_one, Nat.zero_add]; rw [heq]
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
        ⟨-(((odoBase p - 1) / p) / p : ℕ), by push_cast; ring⟩)
  | j + 1 => by
      have ih := odoBase_pow_prime_pow_mod hp hp_odd j
      set q := ((odoBase p) ^ (p ^ j) - 1) / p ^ (j + 1)
      have hge1 : 1 ≤ (odoBase p) ^ (p ^ j) := odoBase_pow_pos
      have hdvd : p ^ (j + 1) ∣ (odoBase p) ^ (p ^ j) - 1 := by
        have h1 : (odoBase p) ^ (p ^ j) ≡ 1 [MOD p ^ (j + 1)] :=
          (ih.of_dvd (Nat.pow_dvd_pow p (by omega))).trans
            (Nat.modEq_iff_dvd.mpr ⟨-(odoKap p : ℤ), by push_cast; ring⟩)
        rcases Int.modEq_iff_dvd.mp (show (1 : ℤ) ≡ ((odoBase p) ^ (p ^ j) : ℤ)
          [ZMOD ((p ^ (j + 1) : ℕ) : ℤ)] by exact_mod_cast h1.symm) with ⟨t, ht⟩
        have hpos : (0 : ℤ) < ((p ^ (j + 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos (j + 1)
        have hgeZ : (1 : ℤ) ≤ (((odoBase p) ^ (p ^ j) : ℕ) : ℤ) := by exact_mod_cast hge1
        have hnn : 0 ≤ t := nonneg_of_mul_nonneg_right (by push_cast at ht ⊢; linarith) hpos
        refine ⟨t.toNat, ?_⟩
        exact_mod_cast (show (((odoBase p) ^ (p ^ j) - 1 : ℕ) : ℤ) = ((p ^ (j + 1) * t.toNat : ℕ) : ℤ) by
          rw [Nat.cast_sub hge1, Nat.cast_mul, Int.toNat_of_nonneg hnn]; push_cast at ht ⊢; linarith)
      have hrepr : (odoBase p) ^ (p ^ j) = 1 + q * p ^ (j + 1) := by
        have := Nat.mul_div_cancel' hdvd; change p ^ (j + 1) * q = _ at this; rw [mul_comm] at this; omega
      have hq_mod : q ≡ odoKap p [MOD p] := by
        rw [hrepr] at ih
        have hsub : q * p ^ (j + 1) ≡ odoKap p * p ^ (j + 1) [MOD p ^ ((j + 1) + 1)] := Nat.ModEq.add_left_cancel' 1 ih
        simpa [pow_one] using cancel_mul_pow_modEq (k := j + 1) (m := 1) hp hsub
      have hq_lift : 1 + q * p ^ (j + 2) ≡ 1 + odoKap p * p ^ (j + 2) [MOD p ^ (j + 3)] := by
        rcases Int.modEq_iff_dvd.mp (show (odoKap p : ℤ) ≡ (q : ℤ) [ZMOD (p : ℤ)] by
          exact_mod_cast hq_mod.symm) with ⟨t, ht⟩
        exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨-t, by
          push_cast; rw [show (p : ℤ) ^ (j + 3) = (p : ℤ) * (p : ℤ) ^ (j + 2) by rw [pow_succ']]
          linear_combination ((p : ℤ) ^ (j + 2)) * (-ht)⟩)
      rw [pow_succ (p : ℕ) j, pow_mul, hrepr]
      exact (one_add_mul_pow_p_mod hp hp_odd (k := j + 1) (by omega)).trans hq_lift

lemma odoBase_pow_mul_prime_pow_mod {p j : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ∀ t : ℕ, (odoBase p) ^ (t * p ^ j) ≡ 1 + t * odoKap p * p ^ (j + 1) [MOD p ^ (j + 2)]
  | 0 => by simp [Nat.ModEq.refl]
  | t + 1 => by
      have hmul := (odoBase_pow_mul_prime_pow_mod hp hp_odd t).mul (odoBase_pow_prime_pow_mod hp hp_odd j)
      have hfin : (1 + t * odoKap p * p ^ (j + 1)) * (1 + odoKap p * p ^ (j + 1)) ≡
          1 + (t + 1) * odoKap p * p ^ (j + 1) [MOD p ^ (j + 2)] := by
        rcases dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega : j + 2 ≤ 2 * j + 2))
            (t * odoKap p * odoKap p) with ⟨q, hq⟩
        have h2p : p ^ (j + 1) * p ^ (j + 1) = p ^ (2 * j + 2) := by rw [← pow_add]; congr 1; omega
        rw [show (1 + t * odoKap p * p ^ (j + 1)) * (1 + odoKap p * p ^ (j + 1)) =
            1 + (t + 1) * odoKap p * p ^ (j + 1) + q * p ^ (j + 2) by
          linear_combination (t * odoKap p * odoKap p) * h2p + hq]
        exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨-(q : ℤ), by push_cast; ring⟩)
      rw [add_mul, one_mul, pow_add (odoBase p)]; exact hmul.trans hfin

lemma odoBase_pow_totient_mod {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (odoBase p) ^ (p ^ M) % p ^ (M + 1) = 1 := by
  have h1 : (odoBase p) ^ (p ^ M) ≡ 1 [MOD p ^ (M + 1)] :=
    ((odoBase_pow_prime_pow_mod hp hp_odd M).of_dvd (Nat.pow_dvd_pow p (by omega))).trans
      (Nat.modEq_iff_dvd.mpr ⟨-(odoKap p : ℤ), by push_cast; ring⟩)
  change _ % _ = 1 % _ at h1; rwa [Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by omega))] at h1

lemma two_pow_totient_mod {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    2 ^ ((p - 1) * p ^ M) % p ^ (M + 1) = 1 := by
  simpa [odoBase, pow_mul] using odoBase_pow_totient_mod (M := M) hp hp_odd

lemma odoBase_pow_mod_of_mod {p M u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (odoBase p) ^ (u % p ^ M) % p ^ (M + 1) = (odoBase p) ^ u % p ^ (M + 1) := by
  calc (odoBase p) ^ (u % p ^ M) % p ^ (M + 1)
      = ((odoBase p) ^ (u % p ^ M) * ((odoBase p) ^ (p ^ M) % p ^ (M + 1)) ^ (u / p ^ M)) % p ^ (M + 1) := by
          rw [odoBase_pow_totient_mod hp hp_odd, one_pow, mul_one]
    _ = ((odoBase p) ^ (u % p ^ M) * (odoBase p) ^ (p ^ M * (u / p ^ M))) % p ^ (M + 1) := by
          rw [pow_mul, Nat.mul_mod ((odoBase p) ^ (u % p ^ M)),
              Nat.pow_mod ((odoBase p) ^ (p ^ M) % p ^ (M + 1)), Nat.mod_mod,
              ← Nat.pow_mod ((odoBase p) ^ (p ^ M)), ← Nat.mul_mod]
    _ = (odoBase p) ^ u % p ^ (M + 1) := by rw [← pow_add, Nat.mod_add_div]

lemma odoBase_pow_mod_sq {p u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (odoBase p) ^ u ≡ 1 + u * odoKap p * p [MOD p ^ 2] := by
  simpa [pow_zero, pow_one, mul_one] using odoBase_pow_mul_prime_pow_mod (j := 0) hp hp_odd u

lemma odoGamma_mul_p_add_one {p M v : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (p * odoGamma p M v + 1) % p ^ (M + 1) = (odoBase p) ^ v % p ^ (M + 1) := by
  have hge1 : 1 ≤ (odoBase p) ^ (v % p ^ M) := odoBase_pow_pos
  have hmod1 : (odoBase p) ^ (v % p ^ M) % p = 1 := by
    rw [Nat.pow_mod, odoBase_mod_p_eq_one hp hp_odd, one_pow, Nat.mod_eq_of_lt hp.one_lt]
  have hd_sub : p ∣ (odoBase p) ^ (v % p ^ M) - 1 := by
    have hdm := Nat.mod_add_div ((odoBase p) ^ (v % p ^ M)) p; rw [hmod1] at hdm
    exact ⟨(odoBase p) ^ (v % p ^ M) / p, by omega⟩
  set q := ((odoBase p) ^ (v % p ^ M) - 1) / p
  have hq_eq : p * q + 1 = (odoBase p) ^ (v % p ^ M) := by
    have := Nat.mul_div_cancel' hd_sub; change p * q = _ at this; omega
  have hmod_q := Nat.mod_add_div q (p ^ M)
  have heq : p * q + 1 = p * (q % p ^ M) + 1 + (q / p ^ M) * p ^ (M + 1) := by rw [pow_succ']; nlinarith
  rw [← odoBase_pow_mod_of_mod hp hp_odd, ← hq_eq, heq, Nat.add_mul_mod_self_right]; rfl

lemma odoGamma_mod_p {p M v : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) :
    odoGamma p M v % p = (v * odoKap p) % p := by
  have hd : p ^ 2 ∣ p ^ (M + 1) := Nat.pow_dvd_pow p (by omega)
  have h1' : (p * odoGamma p M v + 1) % p ^ 2 = (odoBase p) ^ v % p ^ 2 := by
    rw [← Nat.mod_mod_of_dvd _ hd, odoGamma_mul_p_add_one hp hp_odd, Nat.mod_mod_of_dvd _ hd]
  have h2 := odoBase_pow_mod_sq (u := v) hp hp_odd
  change (odoBase p) ^ v % p ^ 2 = (1 + v * odoKap p * p) % p ^ 2 at h2
  rw [h2, show 1 + v * odoKap p * p = p * (v * odoKap p) + 1 by ring] at h1'
  have hm := cancel_mul_p_modEq (k := 1) hp h1'
  rw [pow_one] at hm; exact hm

lemma odoGamma_mem_coprimeModP {p M v : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hv : v % p ≠ 0) :
    odoGamma p M v ∈ coprimeModP p M := by
  rw [coprimeModP_mem_iff]; refine ⟨Nat.mod_lt _ (pow_pos hp.pos M), ?_⟩
  rw [odoGamma_mod_p hp hp_odd hM]; intro h0
  rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with hvp | hkp
  · exact hv (Nat.mod_eq_zero_of_dvd hvp)
  · exact odoKap_ne_zero hp hp_odd hord2 (by
      have h : odoKap p % p = 0 := Nat.mod_eq_zero_of_dvd hkp
      unfold odoKap at h ⊢; rwa [Nat.mod_mod] at h)

/-! ## 3. Bijective Rank-1 Coordinates `rank1Coord` -/

lemma rank1Coord_mem {p M r₀ u : ℕ} (hp : p.Prime) (_hp_odd : p % 2 = 1) :
    rank1Coord p M r₀ u ∈ coprimeModP p (M + 1) := by
  rw [coprimeModP_mem_iff]
  refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
  unfold rank1Coord
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; intro h0
  have hp2 : ¬ (p ∣ 2) := fun hd => by
    have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega
  rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
  · exact hp2 (hp.dvd_of_dvd_pow h1)
  · exact hp2 (hp.dvd_of_dvd_pow (by simpa [odoBase, ← pow_mul] using h2))

lemma rank1Coord_injOn {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∀ {r₁ r₂ u₁ u₂ : ℕ},
      r₁ ∈ Finset.Icc 1 (p - 1) → r₂ ∈ Finset.Icc 1 (p - 1) →
      u₁ < p ^ M → u₂ < p ^ M →
      rank1Coord p M r₁ u₁ = rank1Coord p M r₂ u₂ → r₁ = r₂ ∧ u₁ = u₂ := by
  intro r₁ r₂ u₁ u₂ hr₁ hr₂ hu₁ hu₂ heq
  rw [Finset.mem_Icc] at hr₁ hr₂
  set N := (p - 1) * p ^ M
  have hpM_pos : 1 ≤ p ^ M := pow_pos hp.pos M
  have hord : orderOf (2 : ZMod (p ^ (M + 1))) = N := by
    have h := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 (M + 1) (by omega)
    rw [Nat.totient_prime_pow hp (by omega)] at h; simpa [N, mul_comm] using h
  have hred : ∀ r u, ((rank1Coord p M r u : ℕ) : ZMod (p ^ (M + 1))) =
      (2 : ZMod (p ^ (M + 1))) ^ (N - r + (p - 1) * u) := fun r u => by
    unfold rank1Coord; rw [ZMod.natCast_mod, odoBase, ← pow_mul, ← pow_add]; push_cast; rfl
  rcases (ZMod.isUnit_iff_coprime 2 (p ^ (M + 1))).mpr (coprime_two_pow_p hp_odd) with ⟨u2, hu2_eq⟩
  rw [Nat.cast_ofNat] at hu2_eq
  have hord_u : orderOf u2 = N := by
    have : orderOf (u2 : ZMod (p ^ (M + 1))) = orderOf u2 := orderOf_units
    rw [← this, hu2_eq, hord]
  have heq_u : u2 ^ (N - r₁ + (p - 1) * u₁) = u2 ^ (N - r₂ + (p - 1) * u₂) := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu2_eq, ← hred r₁ u₁, ← hred r₂ u₂, heq])
  have hmod : N - r₁ + (p - 1) * u₁ ≡ N - r₂ + (p - 1) * u₂ [MOD N] := by
    have hdiv : ∀ a b, a ≤ b → u2 ^ a = u2 ^ b → N ∣ b - a := fun a b hab h =>
      hord_u ▸ orderOf_dvd_of_pow_eq_one (mul_left_cancel (a := u2 ^ a)
        (by rw [← pow_add, Nat.add_sub_cancel' hab, mul_one, h]))
    rcases le_total (N - r₁ + (p - 1) * u₁) (N - r₂ + (p - 1) * u₂) with hle | hle
    · rcases hdiv _ _ hle heq_u with ⟨q, hq⟩
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨(q : ℤ), by
        rw [show (N - r₂ + (p - 1) * u₂ : ℕ) = (N - r₁ + (p - 1) * u₁) + N * q by omega]; push_cast; ring⟩)
    · rcases hdiv _ _ hle heq_u.symm with ⟨q, hq⟩
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨-(q : ℤ), by
        rw [show (N - r₁ + (p - 1) * u₁ : ℕ) = (N - r₂ + (p - 1) * u₂) + N * q by omega]; push_cast; ring⟩)
  have hr_eq : r₁ = r₂ := by
    have hadd := (hmod.of_dvd ⟨p ^ M, rfl⟩).add_right (r₁ + r₂)
    have hr₁_le : r₁ ≤ N := hr₁.2.trans (Nat.le_mul_of_pos_right _ hpM_pos)
    have hr₂_le : r₂ ≤ N := hr₂.2.trans (Nat.le_mul_of_pos_right _ hpM_pos)
    rw [show (N - r₁ + (p - 1) * u₁) + (r₁ + r₂) = r₂ + (p ^ M + u₁) * (p - 1) by dsimp [N]; ring_nf; omega,
        show (N - r₂ + (p - 1) * u₂) + (r₁ + r₂) = r₁ + (p ^ M + u₂) * (p - 1) by dsimp [N]; ring_nf; omega] at hadd
    have hm : r₂ ≡ r₁ [MOD (p - 1)] := Nat.ModEq.add_right_cancel' ((p ^ M + u₁) * (p - 1))
      (hadd.trans (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨(u₁ : ℤ) - (u₂ : ℤ), by push_cast; ring⟩)))
    rcases Int.modEq_iff_dvd.mp (show (r₂ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((p - 1 : ℕ) : ℤ)] by exact_mod_cast hm) with ⟨t, ht⟩
    by_contra hne
    have hlt_abs : |(r₁ : ℤ) - (r₂ : ℤ)| < ((p - 1 : ℕ) : ℤ) := by rw [abs_lt]; omega
    rw [ht, abs_mul, abs_of_pos (by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt)] at hlt_abs
    rw [show t = 0 by nlinarith, mul_zero] at ht; omega
  subst hr_eq
  rcases Int.modEq_iff_dvd.mp (show (((p - 1) * u₁ : ℕ) : ℤ) ≡ (((p - 1) * u₂ : ℕ) : ℤ)
    [ZMOD (((p - 1) * p ^ M : ℕ) : ℤ)] by exact_mod_cast Nat.ModEq.add_left_cancel' (N - r₁) hmod) with ⟨t, ht⟩
  have hsub : (u₂ : ℤ) - (u₁ : ℤ) = ((p ^ M : ℕ) : ℤ) * t :=
    mul_left_cancel₀ (by exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne' : ((p - 1 : ℕ) : ℤ) ≠ 0)
      (by push_cast at ht ⊢; linarith)
  exact ⟨rfl, (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨t, hsub⟩)).eq_of_lt_of_lt hu₁ hu₂⟩

lemma rank1Coord_image_eq {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    (Finset.Icc 1 (p - 1) ×ˢ Finset.range (p ^ M)).image
      (fun x => rank1Coord p M x.1 x.2) = coprimeModP p (M + 1) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro r hr; rcases Finset.mem_image.mp hr with ⟨_, _, rfl⟩; exact rank1Coord_mem hp hp_odd
  · rw [Finset.card_image_of_injOn (fun x hx y hy heq => by
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
      obtain ⟨h1, h2⟩ := rank1Coord_injOn hp hp_odd hord2 hx1 hy1
        (Finset.mem_range.mp hx2) (Finset.mem_range.mp hy2) heq
      exact Prod.ext h1 h2),
      Finset.card_product, Nat.card_Icc, Finset.card_range,
      card_coprimeModP_eq_totient hp (by omega), Nat.totient_prime_pow hp (by omega)]
    simp only [Nat.add_sub_cancel]; ring_nf; rfl

/-! ## 4. `odoR0`, `odoGMap`, Top-Digit Shear & `d₀`-to-`1` Conjugacy -/

lemma odoR0_spec {p M v : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hv : v % p ≠ 0) :
    odoR0 p v ∈ Finset.Icc 1 (p - 1) ∧
    (2 ^ odoR0 p v * odoGamma p M v) % p = 1 ∧
    ∀ r₀ ∈ Finset.Icc 1 (p - 1), (2 ^ r₀ * odoGamma p M v) % p = 1 → r₀ = odoR0 p v := by
  have hg_mem := odoGamma_mem_coprimeModP hp hp_odd hord2 le_rfl hv
  have hg_mod : odoGamma p M v % p = odoGamma p 1 v % p := by
    rw [odoGamma_mod_p hp hp_odd hM, odoGamma_mod_p hp hp_odd le_rfl]
  have hex : ∃ r₀ ∈ Finset.Icc 1 (p - 1), (2 ^ r₀ * odoGamma p 1 v) % p = 1 := by
    rw [← rank1Coord_image_eq (M := 0) hp hp_odd hord2] at hg_mem
    rcases Finset.mem_image.mp hg_mem with ⟨⟨r₀, u⟩, hru, heq⟩
    rcases Finset.mem_product.mp hru with ⟨hr₀, hu⟩
    have hu0 : u = 0 := by simpa using Finset.mem_range.mp hu
    subst hu0; refine ⟨r₀, hr₀, ?_⟩
    rw [← heq]; unfold rank1Coord
    simp only [pow_zero, mul_one, zero_add, pow_one]
    rw [Nat.mul_mod_mod, ← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hr₀).2]
    simpa [pow_one] using two_pow_totient_mod (M := 0) hp hp_odd
  have hspec := Classical.choose_spec hex
  have hdef : odoR0 p v = Classical.choose hex := dite_eq_left hex
  refine ⟨hdef ▸ hspec.1, by rw [hdef, Nat.mul_mod, hg_mod, ← Nat.mul_mod]; exact hspec.2, ?_⟩
  intro r₀ hr₀ h1
  rw [Nat.mul_mod, hg_mod, ← Nat.mul_mod] at h1
  have h2 := hspec.2; rw [← hdef] at h2
  have : Fact p.Prime := ⟨hp⟩
  have hg_ne : (odoGamma p 1 v : ZMod p) ≠ 0 := fun hz => by
    have : odoGamma p 1 v % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    rw [Nat.mul_mod, this, mul_zero, Nat.zero_mod] at h2; exact absurd h2 (by decide)
  have hz_eq : (2 : ZMod p) ^ r₀ = (2 : ZMod p) ^ odoR0 p v :=
    mul_right_cancel₀ hg_ne (by
      have c1 : ((2 ^ r₀ * odoGamma p 1 v : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [← ZMod.natCast_mod, h1]
      have c2 : ((2 ^ odoR0 p v * odoGamma p 1 v : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [← ZMod.natCast_mod, h2]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at c1 c2
      exact c1.trans c2.symm)
  have hne : (2 : ZMod p) ^ r₀ ≠ 0 := pow_ne_zero _ fun h2z =>
    absurd ((ZMod.natCast_eq_zero_iff 2 p).mp h2z) fun hd => by
      have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega
  have h1' : (2 : ZMod p) ^ (p - 1 - r₀) = (2 : ZMod p) ^ (p - 1 - odoR0 p v) :=
    mul_right_cancel₀ hne (by
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hr₀).2, hz_eq,
          ← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp (hdef ▸ hspec.1)).2])
  have heq_r : rank1Coord p 0 r₀ 0 = rank1Coord p 0 (odoR0 p v) 0 := by
    unfold rank1Coord; simp only [pow_zero, mul_one, zero_add, pow_one]
    have hv' := congrArg ZMod.val h1'
    have hval : ∀ e : ℕ, ((2 : ZMod p) ^ e).val = 2 ^ e % p := fun e => by
      rw [show (2 : ZMod p) ^ e = ((2 ^ e : ℕ) : ZMod p) by push_cast; rfl, ZMod.val_natCast]
    rwa [hval, hval] at hv'
  exact (rank1Coord_injOn (M := 0) hp hp_odd hord2 hr₀ (hdef ▸ hspec.1) (by simp) (by simp) heq_r).1

lemma odoGMap_spec {p M v : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hv : v % p ≠ 0) :
    odoGMap p M v < p ^ (M - 1) ∧
    (2 ^ odoR0 p v * odoGamma p M v) % p ^ M = (odoBase p ^ odoGMap p M v) % p ^ M ∧
    odoGamma p M v = rank1Coord p (M - 1) (odoR0 p v) (odoGMap p M v) := by
  have hmem := odoGamma_mem_coprimeModP hp hp_odd hord2 hM hv
  have himg := rank1Coord_image_eq (M := M - 1) hp hp_odd hord2
  rw [show M - 1 + 1 = M by omega] at himg; rw [← himg] at hmem
  rcases Finset.mem_image.mp hmem with ⟨⟨r₀, u⟩, hru, hreq⟩
  rcases Finset.mem_product.mp hru with ⟨hr₀, hu⟩
  have h2r : (2 ^ r₀ * odoGamma p M v) % p ^ M = (odoBase p ^ u) % p ^ M := by
    rw [← hreq]; unfold rank1Coord
    rw [show M - 1 + 1 = M by omega, Nat.mul_mod_mod, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le ((Finset.mem_Icc.mp hr₀).2.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))),
        Nat.mul_mod, show 2 ^ ((p - 1) * p ^ (M - 1)) % p ^ M = 1 by
          have := two_pow_totient_mod (M := M - 1) hp hp_odd
          rwa [show M - 1 + 1 = M by omega] at this, one_mul, Nat.mod_mod]
  have hr₀_eq : r₀ = odoR0 p v := (odoR0_spec hp hp_odd hord2 hM hv).2.2 r₀ hr₀ (by
    have hm := congrArg (· % p) h2r
    rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)), Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)),
         Nat.pow_mod, odoBase_mod_p_eq_one hp hp_odd, one_pow, Nat.mod_eq_of_lt hp.one_lt] at hm)
  subst hr₀_eq
  have hex : ∃ w < p ^ (M - 1), (2 ^ odoR0 p v * odoGamma p M v) % p ^ M = (odoBase p ^ w) % p ^ M :=
    ⟨u, Finset.mem_range.mp hu, h2r⟩
  have hsp := Classical.choose_spec hex; have hdef : odoGMap p M v = Classical.choose hex := dite_eq_left hex
  refine ⟨hdef ▸ hsp.1, hdef ▸ hsp.2, ?_⟩
  rw [← hreq]; unfold rank1Coord; dsimp only
  rw [show M - 1 + 1 = M by omega, Nat.mul_mod, hdef, h2r.symm.trans hsp.2, ← Nat.mul_mod]

lemma odoGMap_unique {p M v u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hv : v % p ≠ 0)
    (hu : u < p ^ (M - 1))
    (heq : (2 ^ odoR0 p v * odoGamma p M v) % p ^ M = (odoBase p ^ u) % p ^ M) :
    u = odoGMap p M v := by
  have hsp := odoGMap_spec hp hp_odd hord2 hM hv
  have hr₀ := (odoR0_spec hp hp_odd hord2 hM hv).1
  have hc : rank1Coord p (M - 1) (odoR0 p v) u = rank1Coord p (M - 1) (odoR0 p v) (odoGMap p M v) := by
    unfold rank1Coord; rw [show M - 1 + 1 = M by omega, Nat.mul_mod, ← heq, hsp.2.1, ← Nat.mul_mod]
  exact (rank1Coord_injOn hp hp_odd hord2 hr₀ hr₀ hu hsp.1 hc).2

/-- **Exact Mod-`p^{M-1}` Top-Digit Shear (`W3-C1`):**
For every `M ≥ 2`, `p ∤ v`, and `(odoKap p * v * s) % p = t % p`,
`odoGMap p M (v + t * p^{M-1}) ≡ odoGMap p M v + s * p^{M-2} (mod p^{M-1})`. -/
theorem odoGMap_top_digit_shear {p M v t s : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 2 ≤ M) (hv : v % p ≠ 0)
    (hs : (odoKap p * v * s) % p = t % p) :
    odoGMap p M (v + t * p ^ (M - 1)) ≡ odoGMap p M v + s * p ^ (M - 2) [MOD p ^ (M - 1)] := by
  have hvt : (v + t * p ^ (M - 1)) % p ≠ 0 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t),
        add_zero, Nat.mod_mod]; exact hv
  have hr₀_eq : odoR0 p (v + t * p ^ (M - 1)) = odoR0 p v := by
    have hgm : odoGamma p 1 (v + t * p ^ (M - 1)) % p = odoGamma p 1 v % p := by
      rw [odoGamma_mod_p hp hp_odd le_rfl, odoGamma_mod_p hp hp_odd le_rfl, Nat.add_mul, Nat.add_mod,
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t) _),
          add_zero, Nat.mod_mod]
    have h1 := (odoR0_spec hp hp_odd hord2 le_rfl hv).2.1
    rw [Nat.mul_mod, ← hgm, ← Nat.mul_mod] at h1
    exact ((odoR0_spec hp hp_odd hord2 le_rfl hvt).2.2 _ (odoR0_spec hp hp_odd hord2 le_rfl hv).1 h1).symm
  have hsp1 := odoGMap_spec hp hp_odd hord2 (by omega : 1 ≤ M) hv
  have hlin_shift : ∀ a j c, (odoBase p) ^ (a + c * p ^ j) ≡ (odoBase p) ^ a + c * odoKap p * p ^ (j + 1) [MOD p ^ (j + 2)] := fun a j c => by
    have hmul := (Nat.ModEq.refl ((odoBase p) ^ a)).mul (odoBase_pow_mul_prime_pow_mod (j := j) hp hp_odd c)
    have h1 : (odoBase p) ^ a % p = 1 := by
      rw [Nat.pow_mod, odoBase_mod_p_eq_one hp hp_odd, one_pow, Nat.mod_eq_of_lt hp.one_lt]
    have hge : 1 ≤ (odoBase p) ^ a := odoBase_pow_pos
    rcases (show p ∣ (odoBase p) ^ a - 1 by
      have := Nat.mod_add_div ((odoBase p) ^ a) p; rw [h1] at this; exact ⟨(odoBase p) ^ a / p, by omega⟩) with ⟨q, hq⟩
    have hfin : (odoBase p) ^ a * (1 + c * odoKap p * p ^ (j + 1)) ≡
        (odoBase p) ^ a + c * odoKap p * p ^ (j + 1) [MOD p ^ (j + 2)] := by
      rw [show (odoBase p) ^ a * (1 + c * odoKap p * p ^ (j + 1)) =
          (odoBase p) ^ a + c * odoKap p * p ^ (j + 1) + q * c * odoKap p * p ^ (j + 2) by
        rw [show (odoBase p) ^ a = 1 + q * p by rw [mul_comm] at hq; omega, pow_succ']; ring]
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨-(q * c * odoKap p : ℤ), by push_cast; ring⟩)
    rw [pow_add (odoBase p)]; exact hmul.trans hfin
  have hgam_sh : odoGamma p M (v + t * p ^ (M - 1)) ≡ odoGamma p M v + t * odoKap p * p ^ (M - 1) [MOD p ^ M] := by
    have hbv := hlin_shift v (M - 1) t
    rw [show M - 1 + 1 = M by omega, show M - 1 + 2 = M + 1 by omega] at hbv
    have h3 : p * odoGamma p M v + 1 + t * odoKap p * p ^ M =
        p * (odoGamma p M v + t * odoKap p * p ^ (M - 1)) + 1 := by
      rw [show p ^ M = p * p ^ (M - 1) by rw [← pow_succ']; congr 1; omega]; ring
    exact cancel_mul_p_modEq hp ((odoGamma_mul_p_add_one hp hp_odd).trans
      (hbv.trans (h3 ▸ (Nat.ModEq.symm (odoGamma_mul_p_add_one hp hp_odd)).add_right _)))
  have hcoef : (s * odoKap p) % p = (2 ^ odoR0 p v * t * odoKap p) % p := by
    have hrv : (2 ^ odoR0 p v * (v * odoKap p)) % p = 1 := by
      have h1 := (odoR0_spec hp hp_odd hord2 (by omega : 1 ≤ M) hv).2.1
      rwa [Nat.mul_mod, odoGamma_mod_p hp hp_odd (by omega), ← Nat.mul_mod] at h1
    calc (s * odoKap p) % p
        = ((2 ^ odoR0 p v * (v * odoKap p)) * (s * odoKap p)) % p := by
            rw [Nat.mul_mod (2 ^ odoR0 p v * (v * odoKap p)), hrv, one_mul, Nat.mod_mod]
      _ = (2 ^ odoR0 p v * (odoKap p * v * s) * odoKap p) % p := by congr 1; ring
      _ = (2 ^ odoR0 p v * t * odoKap p) % p := by
            rw [Nat.mul_mod (2 ^ odoR0 p v * (odoKap p * v * s)),
                Nat.mul_mod (2 ^ odoR0 p v) (odoKap p * v * s), hs,
                ← Nat.mul_mod (2 ^ odoR0 p v) t, ← Nat.mul_mod (2 ^ odoR0 p v * t)]
  have hRHS_mod : (odoBase p) ^ (odoGMap p M v + s * p ^ (M - 2)) ≡
      2 ^ odoR0 p v * odoGamma p M (v + t * p ^ (M - 1)) [MOD p ^ M] := by
    have hsh := hlin_shift (odoGMap p M v) (M - 2) s
    rw [show M - 2 + 1 = M - 1 by omega, show M - 2 + 2 = M by omega] at hsh
    refine hsh.trans ((Nat.ModEq.add hsp1.2.1.symm ?_).trans
      (by rw [← mul_add]; exact (Nat.ModEq.refl _).mul hgam_sh.symm))
    have hcZ : ((s * odoKap p : ℕ) : ℤ) ≡ ((2 ^ odoR0 p v * t * odoKap p : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
      exact_mod_cast hcoef
    rcases Int.modEq_iff_dvd.mp hcZ with ⟨q', hq'⟩
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨q', by
      push_cast; rw [show (p : ℤ) ^ M = (p : ℤ) * (p : ℤ) ^ (M - 1) by rw [← pow_succ']; congr 1; omega]
      push_cast at hq'; nlinarith⟩)
  have hmod_eq : (2 ^ odoR0 p (v + t * p ^ (M - 1)) * odoGamma p M (v + t * p ^ (M - 1))) % p ^ M =
      (odoBase p) ^ ((odoGMap p M v + s * p ^ (M - 2)) % p ^ (M - 1)) % p ^ M := by
    rw [hr₀_eq, show (odoBase p) ^ ((odoGMap p M v + s * p ^ (M - 2)) % p ^ (M - 1)) % p ^ M =
        (odoBase p) ^ (odoGMap p M v + s * p ^ (M - 2)) % p ^ M by
      have := odoBase_pow_mod_of_mod (M := M - 1) (u := odoGMap p M v + s * p ^ (M - 2)) hp hp_odd
      rwa [show M - 1 + 1 = M by omega] at this]
    exact hRHS_mod.symm
  rw [← odoGMap_unique hp hp_odd hord2 (by omega) hvt (Nat.mod_lt _ (pow_pos hp.pos _)) hmod_eq]
  exact Nat.mod_modEq _ _

lemma odoGMap_mod_pred {p M v : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hv : v % p ≠ 0) :
    odoGMap p (M + 1) v % p ^ (M - 1) = odoGMap p M (v % p ^ M) := by
  have hv_m : (v % p ^ M) % p ≠ 0 := by rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
  have hr₀_eq : odoR0 p v = odoR0 p (v % p ^ M) := by
    have hgm : odoGamma p 1 v % p = odoGamma p 1 (v % p ^ M) % p := by
      rw [odoGamma_mod_p hp hp_odd le_rfl, odoGamma_mod_p hp hp_odd le_rfl,
          Nat.mul_mod, Nat.mul_mod (v % p ^ M), Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
    have h1 := (odoR0_spec hp hp_odd hord2 le_rfl hv).2.1
    rw [Nat.mul_mod, hgm, ← Nat.mul_mod] at h1
    exact (odoR0_spec hp hp_odd hord2 le_rfl hv_m).2.2 _ (odoR0_spec hp hp_odd hord2 le_rfl hv).1 h1
  have hgam_eq : odoGamma p (M + 1) v % p ^ M = odoGamma p M (v % p ^ M) := by
    have hd : p ^ (M + 1) ∣ p ^ (M + 2) := Nat.pow_dvd_pow p (by omega)
    have h1 : (p * odoGamma p (M + 1) v + 1) % p ^ (M + 1) = (odoBase p) ^ v % p ^ (M + 1) := by
      rw [← Nat.mod_mod_of_dvd _ hd, odoGamma_mul_p_add_one hp hp_odd, Nat.mod_mod_of_dvd _ hd]
    rw [← odoBase_pow_mod_of_mod hp hp_odd, ← odoGamma_mul_p_add_one hp hp_odd] at h1
    have hm := cancel_mul_p_modEq hp h1
    change odoGamma p (M + 1) v % p ^ M = odoGamma p M (v % p ^ M) % p ^ M at hm
    unfold odoGamma at hm ⊢
    rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_pos hp.pos M))] at hm
  have hred : (2 ^ odoR0 p (v % p ^ M) * odoGamma p M (v % p ^ M)) % p ^ M =
      (odoBase p ^ (odoGMap p (M + 1) v % p ^ (M - 1))) % p ^ M := by
    have h1 := congrArg (· % p ^ M) (odoGMap_spec hp hp_odd hord2 (by omega : 1 ≤ M + 1) hv).2.1
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega)),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega)),
        Nat.mul_mod, hgam_eq, hr₀_eq] at h1
    have hgam_lt : odoGamma p M (v % p ^ M) < p ^ M := Nat.mod_lt _ (pow_pos hp.pos M)
    rw [Nat.mul_mod, Nat.mod_eq_of_lt hgam_lt, h1]
    have hpm := (odoBase_pow_mod_of_mod (M := M - 1) (u := odoGMap p (M + 1) v) hp hp_odd).symm
    rwa [show M - 1 + 1 = M by omega] at hpm
  exact odoGMap_unique hp hp_odd hord2 hM hv_m (Nat.mod_lt _ (pow_pos hp.pos _)) hred

/-- **Exact `d₀`-to-`1` Measure-Preserving Conjugacy (`W3-C1`):**
For every `M ≥ 1` and `w < p^(M-1)`, `odoGMap p M` has exactly `p - 1` preimages in `coprimeModP p M`. -/
theorem odoGMap_fiber_card {p M w : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hw : w < p ^ (M - 1)) :
    ((coprimeModP p M).filter (fun v => odoGMap p M v = w)).card = p - 1 := by
  induction M generalizing w with
  | zero => omega
  | succ M ih =>
      by_cases hM0 : M = 0
      · subst hM0; have : w = 0 := by simpa using hw
        subst this
        have hf : (coprimeModP p 1).filter (fun v => odoGMap p 1 v = 0) = coprimeModP p 1 :=
          Finset.filter_true_of_mem fun v hv => by
            simpa using (odoGMap_spec hp hp_odd hord2 le_rfl (coprimeModP_mem_iff.mp hv).2).1
        rw [hf, card_coprimeModP_eq_totient hp le_rfl, pow_one, Nat.totient_prime hp]
      · have hM1 : 1 ≤ M := by omega
        set w₀ := w % p ^ (M - 1)
        have hbij : ((coprimeModP p (M + 1)).filter (fun v => odoGMap p (M + 1) v = w)).card =
            ((coprimeModP p M).filter (fun v₀ => odoGMap p M v₀ = w₀)).card := by
          refine Finset.card_bij (fun v _ => v % p ^ M) ?_ ?_ ?_
          · intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvm, hgv⟩
            refine Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos M),
              by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hvm).2⟩,
              by rw [← odoGMap_mod_pred hp hp_odd hord2 hM1 (coprimeModP_mem_iff.mp hvm).2, hgv]⟩
          · intro v₁ hv₁ v₂ hv₂ hmod
            rcases Finset.mem_filter.mp hv₁ with ⟨hv₁m, hv₁g⟩; rcases Finset.mem_filter.mp hv₂ with ⟨hv₂m, hv₂g⟩
            set v₀ := v₁ % p ^ M
            have hv₀_p : v₀ % p ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hv₁m).2
            have hdm1 : v₁ = v₀ + (v₁ / p ^ M) * p ^ M := by have := Nat.mod_add_div v₁ (p ^ M); rw [mul_comm] at this; exact this.symm
            have hdm2 : v₂ = v₀ + (v₂ / p ^ M) * p ^ M := by have := Nat.mod_add_div v₂ (p ^ M); rw [← hmod, mul_comm] at this; exact this.symm
            have : Fact p.Prime := ⟨hp⟩
            have hkv : ((odoKap p * v₀ : ℕ) : ZMod p) ≠ 0 := fun hz => by
              rcases hp.dvd_mul.mp ((ZMod.natCast_eq_zero_iff _ _).mp hz) with h1 | h2
              · exact odoKap_ne_zero hp hp_odd hord2 (by have := Nat.mod_eq_zero_of_dvd h1; unfold odoKap at this ⊢; rwa [Nat.mod_mod] at this)
              · exact hv₀_p (Nat.mod_eq_zero_of_dvd h2)
            let mkS : ℕ → ℕ := fun t => (((odoKap p * v₀ : ℕ) : ZMod p)⁻¹ * (t : ZMod p)).val
            have hmk : ∀ t : ℕ, (odoKap p * v₀ * mkS t) % p = t % p := fun t => by
              have hc : ((odoKap p * v₀ * mkS t : ℕ) : ZMod p) = (t : ZMod p) := by
                dsimp [mkS]; rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ hkv, one_mul]
              have hv' := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast] at hv'
            have hsh1 := odoGMap_top_digit_shear (M := M + 1) hp hp_odd hord2 (by omega) hv₀_p (hmk (v₁ / p ^ M))
            have hsh2 := odoGMap_top_digit_shear (M := M + 1) hp hp_odd hord2 (by omega) hv₀_p (hmk (v₂ / p ^ M))
            simp only [Nat.add_sub_cancel, show M + 1 - 2 = M - 1 by omega] at hsh1 hsh2
            rw [← hdm1, hv₁g] at hsh1; rw [← hdm2, hv₂g] at hsh2
            have hs_p : mkS (v₁ / p ^ M) ≡ mkS (v₂ / p ^ M) [MOD p] := by
              have hm' : mkS (v₁ / p ^ M) * p ^ (M - 1) ≡ mkS (v₂ / p ^ M) * p ^ (M - 1) [MOD p ^ ((M - 1) + 1)] := by
                rw [show M - 1 + 1 = M by omega]; exact Nat.ModEq.add_left_cancel' (odoGMap p (M + 1) v₀) (hsh1.symm.trans hsh2)
              simpa [pow_one] using cancel_mul_pow_modEq hp hm'
            have ht_eq : v₁ / p ^ M = v₂ / p ^ M := by
              have hm : (v₁ / p ^ M) % p = (v₂ / p ^ M) % p := by rw [← hmk (v₁ / p ^ M), ← hmk (v₂ / p ^ M)]; exact (Nat.ModEq.refl _).mul hs_p
              rwa [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos M)).mpr (by rw [← pow_succ']; exact (coprimeModP_mem_iff.mp hv₁m).1)),
                   Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos M)).mpr (by rw [← pow_succ']; exact (coprimeModP_mem_iff.mp hv₂m).1))] at hm
            rw [hdm1, hdm2, ht_eq]
          · intro v₀ hv₀; rcases Finset.mem_filter.mp hv₀ with ⟨hv₀m, hv₀g⟩
            have hv₀_lt : v₀ < p ^ M := (coprimeModP_mem_iff.mp hv₀m).1
            have hv₀_p : v₀ % p ≠ 0 := (coprimeModP_mem_iff.mp hv₀m).2
            have hg₀_mod : odoGMap p (M + 1) v₀ % p ^ (M - 1) = w₀ := by
              rw [odoGMap_mod_pred hp hp_odd hord2 hM1 hv₀_p, Nat.mod_eq_of_lt hv₀_lt, hv₀g]
            have hpM_eq : p * p ^ (M - 1) = p ^ M := by rw [← pow_succ']; congr 1; omega
            have hdw : w / p ^ (M - 1) < p := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by rw [hpM_eq]; simpa using hw)
            have hdg : odoGMap p (M + 1) v₀ / p ^ (M - 1) < p := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
              (by rw [hpM_eq]; exact by simpa [Nat.add_sub_cancel] using (odoGMap_spec hp hp_odd hord2 (by omega : 1 ≤ M + 1) hv₀_p).1)
            set s := (w / p ^ (M - 1) + p - odoGMap p (M + 1) v₀ / p ^ (M - 1)) % p
            set t := (odoKap p * v₀ * s) % p
            have hsh := odoGMap_top_digit_shear (M := M + 1) (v := v₀) (t := t) (s := s) hp hp_odd hord2 (by omega) hv₀_p (Nat.mod_mod _ _).symm
            simp only [Nat.add_sub_cancel, show M + 1 - 2 = M - 1 by omega] at hsh
            have hvt_lt : v₀ + t * p ^ M < p ^ (M + 1) := by
              have ht_le : t + 1 ≤ p := Nat.mod_lt _ hp.pos
              rw [pow_succ']; nlinarith
            have hvt_p : (v₀ + t * p ^ M) % p ≠ 0 := by
              rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t), add_zero, Nat.mod_mod]; exact hv₀_p
            have hsum_mod : (odoGMap p (M + 1) v₀ + s * p ^ (M - 1)) % p ^ M = w := by
              have h1 := Nat.mod_add_div (odoGMap p (M + 1) v₀) (p ^ (M - 1)); have h2 := Nat.mod_add_div w (p ^ (M - 1))
              have hsd : (odoGMap p (M + 1) v₀ / p ^ (M - 1) + s) % p = w / p ^ (M - 1) := by
                have hle_s : odoGMap p (M + 1) v₀ / p ^ (M - 1) ≤ w / p ^ (M - 1) + p := le_trans hdg.le (Nat.le_add_left _ _)
                dsimp [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_cancel' hle_s, Nat.add_mod_right, Nat.mod_eq_of_lt hdw]
              have hdm_s := Nat.mod_add_div (odoGMap p (M + 1) v₀ / p ^ (M - 1) + s) p
              have heq_w : odoGMap p (M + 1) v₀ + s * p ^ (M - 1) = w + ((odoGMap p (M + 1) v₀ / p ^ (M - 1) + s) / p) * p ^ M := by
                rw [← hpM_eq]; dsimp [w₀] at hg₀_mod; rw [hg₀_mod] at h1; rw [hsd] at hdm_s
                linear_combination -h1 + h2 - p ^ (M - 1) * hdm_s
              rw [heq_w, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by simpa using hw)]
            have hgv : odoGMap p (M + 1) (v₀ + t * p ^ M) = w := by
              have hm : odoGMap p (M + 1) (v₀ + t * p ^ M) % p ^ M = (odoGMap p (M + 1) v₀ + s * p ^ (M - 1)) % p ^ M := hsh
              rw [hsum_mod] at hm
              rwa [Nat.mod_eq_of_lt (by simpa [Nat.add_sub_cancel] using (odoGMap_spec hp hp_odd hord2 (by omega : 1 ≤ M + 1) hvt_p).1)] at hm
            exact ⟨v₀ + t * p ^ M, Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨hvt_lt, hvt_p⟩, hgv⟩,
              by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv₀_lt]⟩
        rw [hbij, ih hM1 (Nat.mod_lt _ (pow_pos hp.pos _))]

/-! ## 5. Cyclic Resolvent Uniqueness & `mul2ModP` Action -/

lemma cyclicResolvent_unique {n : ℕ} {q : ℝ} {src f : ℕ → ℝ}
    (hn : 0 < n) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrec : ∀ u < n, f u = src u + q * f ((u + 1) % n)) :
    ∀ u < n, f u = cyclicResolvent n q src u := by
  intro u hu
  have htele : ∀ k : ℕ, ∑ m ∈ Finset.range k, q ^ m * src ((u + m) % n) = f u - q ^ k * f ((u + k) % n) := by
    intro k; induction k with
    | zero => simp [Nat.mod_eq_of_lt hu]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, hrec ((u + k) % n) (Nat.mod_lt _ hn),
            show ((u + k) % n + 1) % n = (u + (k + 1)) % n by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc],
            pow_succ]; ring
  have h1 := htele n; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu] at h1
  unfold cyclicResolvent; rw [h1]; field_simp [(sub_pos.mpr (pow_lt_one₀ hq0 hq1 hn.ne')).ne']

lemma two_mul_rank1Coord_one {p M u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (2 * rank1Coord p M 1 u) % p ^ (M + 1) = (odoBase p) ^ u % p ^ (M + 1) := by
  unfold rank1Coord
  rw [Nat.mul_mod_mod, ← mul_assoc, ← pow_succ',
      show (p - 1) * p ^ M - 1 + 1 = (p - 1) * p ^ M by
        have := Nat.le_mul_of_pos_right (p - 1) (pow_pos hp.pos M); have := hp.two_le; omega,
      Nat.mul_mod, two_pow_totient_mod hp hp_odd, one_mul, Nat.mod_mod]

lemma mul2ModP_rank1Coord_one {p M u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    mul2ModP p (M + 1) (rank1Coord p M 1 u) = rank1Coord p M (p - 1) ((u + 1) % p ^ M) := by
  have hexp : (p - 1) * p ^ M - (p - 1) + (p - 1) = (p - 1) * p ^ M :=
    Nat.sub_add_cancel (Nat.le_mul_of_pos_right (p - 1) (pow_pos hp.pos M))
  calc mul2ModP p (M + 1) (rank1Coord p M 1 u)
      = (2 * rank1Coord p M 1 u) % p ^ (M + 1) := rfl
    _ = (odoBase p) ^ u % p ^ (M + 1) := two_mul_rank1Coord_one hp hp_odd
    _ = rank1Coord p M (p - 1) ((u + 1) % p ^ M) := by
        unfold rank1Coord
        rw [Nat.mul_mod (2 ^ _), odoBase_pow_mod_of_mod hp hp_odd, ← Nat.mul_mod, pow_succ (odoBase p) u,
            show 2 ^ ((p - 1) * p ^ M - (p - 1)) * ((odoBase p) ^ u * odoBase p) =
              2 ^ ((p - 1) * p ^ M) * (odoBase p) ^ u by
                have h2p : 2 ^ ((p - 1) * p ^ M - (p - 1)) * 2 ^ (p - 1) = 2 ^ ((p - 1) * p ^ M) := by rw [← pow_add, hexp]
                change 2 ^ ((p - 1) * p ^ M - (p - 1)) * ((odoBase p) ^ u * 2 ^ (p - 1)) = _
                rw [← mul_assoc, mul_comm _ ((odoBase p) ^ u), mul_assoc, h2p, mul_comm],
            Nat.mul_mod, two_pow_totient_mod hp hp_odd, one_mul, Nat.mod_mod]

end

end CollatzAnalytic.KrasikovRank1OdometerPullbackBase

-- APAF Bioinformatics | KrasikovRank1OdometerPullbackBase.lean | Approved | 2026-12-26
