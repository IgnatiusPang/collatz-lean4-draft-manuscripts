/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedTotalShellParsevalBase
import Mathlib.Tactic

/-!
# Exact `n = 2` Closed Form and Sharp Sub-Poissonian Anti-Clustering Base (`SB #763`, File 2c)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) for every Artin-primitive odd prime `p`
(`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`), every integer `c` with `p ∤ c`, and every `s ≥ 2`:

1. **Exact `n = 2` residue closed form (`shellWordResNat_n2_modEq`):**
   `shellWordResNat p 1 [a, s - a] ≡ p * (inv2ModPPow p 2)^s + (inv2ModPPow p 2)^a [MOD p^2]`.
2. **Exact closed-form primitive `L²` formula (`shell_n2_primL2Sq_closed_form`):** with
   `t = (s - 1) % (p * (p - 1))`, `q = t / (p - 1)`, `u = t % (p - 1)`,
   `shellPrimL2Sq p c 2 s = ((p - 1) / (s - 1)^2) * (u * (q + 1) * (p - q - 1) + (p - 1 - u) * q * (p - q))`.
3. **Sharp sub-Poissonian anti-clustering, full-period extinction, and `O(s^{-2})` decay
   (`shell_n2_sub_poissonian_anti_clustering`):**
   - `shellPrimL2Sq p c 2 s ≤ shellRandPrimL2Sq p 2 s` for ALL `s ≥ 2`.
   - `shellPrimL2Sq p c 2 s < shellRandPrimL2Sq p 2 s ↔ p + 1 ≤ s` (exact iff).
   - `shellPrimL2Sq p c 2 (k * p * (p - 1) + 1) = 0` for ALL `k ≥ 1`.
   - `shellPrimL2Sq p c 2 s ≤ (p * (p - 1))^2 / (4 * (s - 1)^2)`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset
open scoped BigOperators

/-! ## Section 1: Exact `n = 2` Residue Formula and Shifted Inverse-Doubling Bijection -/

/-- Exact `n = 2` residue formula: for `1 ≤ a ≤ s - 1`,
`shellWordResNat p 1 [a, s - a] ≡ p * (inv2ModPPow p 2)^s + (inv2ModPPow p 2)^a [MOD p^2]`. -/
lemma shellWordResNat_n2_modEq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {s a : ℕ} (has : a ≤ s - 1) :
    shellWordResNat p 1 [a, s - a] ≡
      p * (inv2ModPPow p 2) ^ s + (inv2ModPPow p 2) ^ a [MOD p ^ 2] := by
  have hstep1 := two_pow_mul_shellAffineStepNat_modEq hp hp_odd 1 1 (s - a) 0
  have hstep2 := two_pow_mul_shellAffineStepNat_modEq hp hp_odd 1 2 a (shellWordResNat p 1 [s - a])
  have h2i : (2 : ℤ) * (inv2ModPPow p 2 : ℤ) ≡ 1 [ZMOD (p ^ 2 : ℤ)] := by
    rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩
    have hz : (2 : ℤ) * (inv2ModPPow p 2 : ℤ) = (p : ℤ) ^ 2 + 1 := by
      exact_mod_cast two_mul_inv2ModPPow hp_odd 2
    linarith
  have h2ia : (2 : ℤ) ^ a * (inv2ModPPow p 2 : ℤ) ^ a ≡ 1 [ZMOD (p ^ 2 : ℤ)] := by
    rw [← mul_pow]; simpa using h2i.pow a
  have hres1 : (p : ℤ) * (shellWordResNat p 1 [s - a] : ℤ) ≡
      (p : ℤ) * (inv2ModPPow p 2 : ℤ) ^ (s - a) [ZMOD (p ^ 2 : ℤ)] := by
    have h1 : (2 : ℤ) ^ (s - a) * (shellWordResNat p 1 [s - a] : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
      simpa [shellWordResNat] using hstep1
    have h2 : (2 : ℤ) ^ (s - a) * (inv2ModPPow p 2 : ℤ) ^ (s - a) ≡ 1 [ZMOD (p : ℤ)] := by
      rw [← mul_pow]
      have h2p : (2 : ℤ) * (inv2ModPPow p 2 : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
        h2i.of_dvd (by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0) : (p : ℤ) ∣ (p ^ 2 : ℤ))
      simpa using h2p.pow (s - a)
    have hcop2p : Nat.Coprime 2 p := by
      simpa [pow_one] using univP_cop_pow (n := 1) hp (univP_ndvd_two hp hp_odd)
    have hcop : IsCoprime ((2 : ℤ) ^ (s - a)) (p : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (hcop2p.pow_left _)
    have hcancel := int_modEq_cancel_left_of_coprime hcop (h1.trans h2.symm)
    rcases Int.modEq_iff_dvd.mp hcancel with ⟨k, hk⟩
    rw [Int.modEq_iff_dvd]; exact ⟨k, by rw [sq]; nlinarith⟩
  have hcop2 : IsCoprime ((2 : ℤ) ^ a) (p ^ 2 : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr ((univP_cop_pow hp (univP_ndvd_two hp hp_odd)).pow_left a)
  have hmul_cong : (2 : ℤ) ^ a * (shellWordResNat p 1 [a, s - a] : ℤ) ≡
      (2 : ℤ) ^ a * ((p : ℤ) * (inv2ModPPow p 2 : ℤ) ^ s + (inv2ModPPow p 2 : ℤ) ^ a)
      [ZMOD (p ^ 2 : ℤ)] := by
    have hsplit_s : (inv2ModPPow p 2 : ℤ) ^ s =
        (inv2ModPPow p 2 : ℤ) ^ a * (inv2ModPPow p 2 : ℤ) ^ (s - a) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc (2 : ℤ) ^ a * (shellWordResNat p 1 [a, s - a] : ℤ)
        ≡ (p : ℤ) * (shellWordResNat p 1 [s - a] : ℤ) + 1 [ZMOD (p ^ 2 : ℤ)] := by
            simpa [shellWordResNat] using hstep2
      _ ≡ (p : ℤ) * (inv2ModPPow p 2 : ℤ) ^ (s - a) + 1 [ZMOD (p ^ 2 : ℤ)] := hres1.add_right 1
      _ = (p : ℤ) * (1 * (inv2ModPPow p 2 : ℤ) ^ (s - a)) + 1 := by ring
      _ ≡ (p : ℤ) * (((2 : ℤ) ^ a * (inv2ModPPow p 2 : ℤ) ^ a) * (inv2ModPPow p 2 : ℤ) ^ (s - a)) +
            ((2 : ℤ) ^ a * (inv2ModPPow p 2 : ℤ) ^ a) [ZMOD (p ^ 2 : ℤ)] :=
            (h2ia.symm.mul_right _ |>.mul_left _).add h2ia.symm
      _ = (2 : ℤ) ^ a * ((p : ℤ) * (inv2ModPPow p 2 : ℤ) ^ s + (inv2ModPPow p 2 : ℤ) ^ a) := by
            rw [hsplit_s]; ring
  have hz_eq := int_modEq_cancel_left_of_coprime hcop2 hmul_cong
  exact Int.natCast_modEq_iff.mp (by push_cast; exact hz_eq)

private lemma inv2_pow_modEq_iff {p m : ℕ} (h2i : 2 * inv2ModPPow p 2 ≡ 1 [MOD m]) (a b : ℕ) :
    (inv2ModPPow p 2) ^ a ≡ (inv2ModPPow p 2) ^ b [MOD m] ↔ 2 ^ a ≡ 2 ^ b [MOD m] := by
  have h2a : 2 ^ a * (inv2ModPPow p 2) ^ a ≡ 1 [MOD m] := by rw [← mul_pow]; simpa using h2i.pow a
  have h2b : 2 ^ b * (inv2ModPPow p 2) ^ b ≡ 1 [MOD m] := by rw [← mul_pow]; simpa using h2i.pow b
  constructor
  · intro h
    have h1 : 2 ^ a * (inv2ModPPow p 2) ^ a * 2 ^ b ≡ 2 ^ b * (inv2ModPPow p 2) ^ b * 2 ^ a [MOD m] := by
      have hm := h.mul_left (2 ^ (a + b))
      simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using hm
    have hba : 2 ^ b ≡ 2 ^ a [MOD m] :=
      calc 2 ^ b = 1 * 2 ^ b := (one_mul _).symm
        _ ≡ 2 ^ a * (inv2ModPPow p 2) ^ a * 2 ^ b [MOD m] := h2a.symm.mul_right _
        _ ≡ 2 ^ b * (inv2ModPPow p 2) ^ b * 2 ^ a [MOD m] := h1
        _ ≡ 1 * 2 ^ a [MOD m] := h2b.mul_right _
        _ = 2 ^ a := one_mul _
    exact hba.symm
  · intro h
    have h1 : 2 ^ a * (inv2ModPPow p 2) ^ a * (inv2ModPPow p 2) ^ b ≡
        2 ^ b * (inv2ModPPow p 2) ^ b * (inv2ModPPow p 2) ^ a [MOD m] := by
      have hm := h.mul_right ((inv2ModPPow p 2) ^ (a + b))
      simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using hm
    have hba : (inv2ModPPow p 2) ^ b ≡ (inv2ModPPow p 2) ^ a [MOD m] :=
      calc (inv2ModPPow p 2) ^ b = 1 * (inv2ModPPow p 2) ^ b := (one_mul _).symm
        _ ≡ 2 ^ a * (inv2ModPPow p 2) ^ a * (inv2ModPPow p 2) ^ b [MOD m] := h2a.symm.mul_right _
        _ ≡ 2 ^ b * (inv2ModPPow p 2) ^ b * (inv2ModPPow p 2) ^ a [MOD m] := h1
        _ ≡ 1 * (inv2ModPPow p 2) ^ a [MOD m] := h2b.mul_right _
        _ = (inv2ModPPow p 2) ^ a := one_mul _
    exact hba.symm

/-- Bijection `j ↦ (p * inv2^s + inv2^(j+1)) % p^2` from `range (p * (p - 1))` onto
`unitModPPow p 2`, with exact periodicity mod `p * (p - 1)` and mod-`p` fibre alignment. -/
private lemma inv2_shift_bij_p2 {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (s : ℕ) :
    let f : ℕ → ℕ := fun j => (p * (inv2ModPPow p 2) ^ s + (inv2ModPPow p 2) ^ (j + 1)) % p ^ 2
    Set.BijOn f (Finset.range (p * (p - 1)) : Set ℕ) (unitModPPow p 2 : Set ℕ) ∧
    (∀ j₁ j₂, f j₁ = f j₂ ↔ j₁ % (p * (p - 1)) = j₂ % (p * (p - 1))) ∧
    (∀ j₁ j₂, f j₁ % p = f j₂ % p ↔ j₁ % (p - 1) = j₂ % (p - 1)) := by
  intro f
  have h2i_mod : 2 * inv2ModPPow p 2 ≡ 1 [MOD p ^ 2] := by
    rw [two_mul_inv2ModPPow hp_odd 2, Nat.ModEq, Nat.add_mod_left]
  have hinv_nd : ¬ (p ∣ inv2ModPPow p 2) := univP_inv_ndvd hp (by decide) h2i_mod
  have hf_iff : ∀ j₁ j₂ : ℕ, f j₁ = f j₂ ↔ j₁ % (p * (p - 1)) = j₂ % (p * (p - 1)) := fun j₁ j₂ => by
    have h1 : f j₁ = f j₂ ↔ (inv2ModPPow p 2) ^ (j₁ + 1) ≡ (inv2ModPPow p 2) ^ (j₂ + 1) [MOD p ^ 2] := by
      change (p * (inv2ModPPow p 2) ^ s + (inv2ModPPow p 2) ^ (j₁ + 1)) ≡
          (p * (inv2ModPPow p 2) ^ s + (inv2ModPPow p 2) ^ (j₂ + 1)) [MOD p ^ 2] ↔ _
      exact ⟨Nat.ModEq.add_left_cancel' _, Nat.ModEq.add_left _⟩
    rw [h1, inv2_pow_modEq_iff h2i_mod, univP_two_pow_modEq_iff_order_dvd hp hp_odd hord 2 (by decide)]
    have hphi2 : (p - 1) * p ^ (2 - 1) = p * (p - 1) := by simp [mul_comm]
    rw [hphi2]
    change (j₁ + 1) % (p * (p - 1)) = (j₂ + 1) % (p * (p - 1)) ↔ _
    exact ⟨fun h => Nat.ModEq.add_right_cancel' 1 h, fun h => Nat.ModEq.add_right 1 h⟩
  have hmaps : Set.MapsTo f (Finset.range (p * (p - 1)) : Set ℕ) (unitModPPow p 2 : Set ℕ) := by
    intro j _
    rw [Finset.mem_coe, univP_mem_unitModPPow_iff hp]
    refine ⟨Nat.mod_lt _ (pow_pos hp.pos 2), univP_ndvd_mod (by decide) fun hd => ?_⟩
    have hpow_nd : ¬ (p ∣ (inv2ModPPow p 2) ^ (j + 1)) := fun h => hinv_nd (hp.dvd_of_dvd_pow h)
    exact hpow_nd ((Nat.dvd_add_right (dvd_mul_right p _)).mp hd)
  have hinj : Set.InjOn f (Finset.range (p * (p - 1)) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hmod := (hf_iff j₁ j₂).mp heq
    rwa [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
  have hcard : (unitModPPow p 2).card ≤ (Finset.range (p * (p - 1))).card := by
    rw [card_unitModPPow p 2 hp (by decide), Finset.card_range]; simp [mul_comm]
  have hmodp_iff : ∀ j₁ j₂ : ℕ, f j₁ % p = f j₂ % p ↔ j₁ % (p - 1) = j₂ % (p - 1) := fun j₁ j₂ => by
    have hfp : ∀ j : ℕ, f j % p = (inv2ModPPow p 2) ^ (j + 1) % p := fun j => by
      dsimp only [f]
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 2 ≠ 0)), Nat.mul_add_mod]
    rw [hfp j₁, hfp j₂]
    have h2p : 2 * inv2ModPPow p 2 ≡ 1 [MOD p] := h2i_mod.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
    change (inv2ModPPow p 2) ^ (j₁ + 1) ≡ (inv2ModPPow p 2) ^ (j₂ + 1) [MOD p] ↔ _
    rw [inv2_pow_modEq_iff h2p]
    have hord1 := univP_two_pow_modEq_iff_order_dvd hp hp_odd hord 1 le_rfl (j₁ + 1) (j₂ + 1)
    simp only [pow_one, Nat.sub_self, pow_zero, mul_one] at hord1
    rw [hord1]
    change (j₁ + 1) % (p - 1) = (j₂ + 1) % (p - 1) ↔ _
    exact ⟨fun h => Nat.ModEq.add_right_cancel' 1 h, fun h => Nat.ModEq.add_right 1 h⟩
  exact ⟨⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ hmaps hinj hcard⟩, hf_iff, hmodp_iff⟩

/-! ## Section 2: Elementary Binary Fibre Variance and Residue Count Lemma -/

private lemma binary_fibre_variance (p k j : ℕ) (hp : 0 < p) (hj : j ≤ p) :
    ∑ l ∈ Finset.range p,
      (((if l < j then (k + 1 : ℝ) else (k : ℝ)) -
        ((p : ℝ) * (k : ℝ) + (j : ℝ)) / (p : ℝ)) ^ 2) =
      (j : ℝ) * ((p : ℝ) - (j : ℝ)) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsplit : Finset.range p = Finset.range j ∪ Finset.Ico j p := by
    ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j p) := by
    rw [Finset.disjoint_left]; intro l h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ l ∈ Finset.range j,
      ((if l < j then (k + 1 : ℝ) else (k : ℝ)) - ((p : ℝ) * (k : ℝ) + (j : ℝ)) / (p : ℝ)) ^ 2 =
      (j : ℝ) * (1 - (j : ℝ) / (p : ℝ)) ^ 2 := by
    rw [Finset.sum_congr rfl fun l hl => by
      have hlt : l < j := Finset.mem_range.mp hl
      simp only [hlt, ↓reduceIte]
      have : (k + 1 : ℝ) - ((p : ℝ) * (k : ℝ) + (j : ℝ)) / (p : ℝ) = 1 - (j : ℝ) / (p : ℝ) := by
        field_simp [hp_pos.ne']; ring
      rw [this], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ∑ l ∈ Finset.Ico j p,
      ((if l < j then (k + 1 : ℝ) else (k : ℝ)) - ((p : ℝ) * (k : ℝ) + (j : ℝ)) / (p : ℝ)) ^ 2 =
      ((p - j : ℕ) : ℝ) * ((j : ℝ) / (p : ℝ)) ^ 2 := by
    rw [Finset.sum_congr rfl fun l hl => by
      have hge : ¬ (l < j) := by have := (Finset.mem_Ico.mp hl).1; omega
      simp only [hge, ↓reduceIte]
      have : (k : ℝ) - ((p : ℝ) * (k : ℝ) + (j : ℝ)) / (p : ℝ) = -((j : ℝ) / (p : ℝ)) := by
        field_simp [hp_pos.ne']; ring
      rw [this, neg_sq], Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [h1, h2, Nat.cast_sub hj]; field_simp [hp_pos.ne']; ring

private lemma binary_fibre_sum (p k j : ℕ) (hj : j ≤ p) :
    ∑ l ∈ Finset.range p, (if l < j then (k + 1 : ℝ) else (k : ℝ)) =
      (p : ℝ) * (k : ℝ) + (j : ℝ) := by
  have hsplit : Finset.range p = Finset.range j ∪ Finset.Ico j p := by
    ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j p) := by
    rw [Finset.disjoint_left]; intro l h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have h1 : ∑ l ∈ Finset.range j, (if l < j then (k + 1 : ℝ) else (k : ℝ)) = (j : ℝ) * ((k : ℝ) + 1) := by
    calc ∑ l ∈ Finset.range j, (if l < j then (k + 1 : ℝ) else (k : ℝ))
        = ∑ _l ∈ Finset.range j, ((k : ℝ) + 1) :=
          Finset.sum_congr rfl fun l hl => by simp only [Finset.mem_range.mp hl, ↓reduceIte]
      _ = (j : ℝ) * ((k : ℝ) + 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ∑ l ∈ Finset.Ico j p, (if l < j then (k + 1 : ℝ) else (k : ℝ)) = ((p - j : ℕ) : ℝ) * (k : ℝ) := by
    calc ∑ l ∈ Finset.Ico j p, (if l < j then (k + 1 : ℝ) else (k : ℝ))
        = ∑ _l ∈ Finset.Ico j p, (k : ℝ) :=
          Finset.sum_congr rfl fun l hl => by
            have : ¬ (l < j) := by have := (Finset.mem_Ico.mp hl).1; omega
            simp only [this, ↓reduceIte]
      _ = ((p - j : ℕ) : ℝ) * (k : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hsplit, Finset.sum_union hdisj, h1, h2, Nat.cast_sub hj]; ring

private lemma sq_div_factor (x y s1 p : ℝ) (hs1 : s1 ≠ 0) (hp : p ≠ 0) :
    (x / s1 - y / s1 / p) ^ 2 = (1 / (s1 ^ 2)) * (x - y / p) ^ 2 := by
  field_simp [hs1, hp]

private lemma mul_add_lt_mul_pred {l p r₀ : ℕ} (hl : l < p) (hr : r₀ < p - 1) :
    l * (p - 1) + r₀ < p * (p - 1) := by
  have h := Nat.mul_le_mul_right (p - 1) (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at h; omega

private lemma fibre_index_lt_iff (p q u r₀ l t : ℕ)
    (hu : u < p - 1) (hr₀ : r₀ < p - 1) (htqu : t = q * (p - 1) + u) :
    l * (p - 1) + r₀ < t ↔ l < (if r₀ < u then q + 1 else q) := by
  rw [htqu]
  split_ifs with hru
  · constructor
    · intro hlt; by_contra hge
      have h := Nat.mul_le_mul_right (p - 1) (by omega : q + 1 ≤ l)
      rw [add_mul, one_mul] at h; omega
    · intro hlt
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt_q
      · omega
      · have h := Nat.mul_le_mul_right (p - 1) (Nat.succ_le_of_lt hlt_q)
        rw [Nat.succ_mul] at h; omega
  · constructor
    · intro hlt; by_contra hge
      have h := Nat.mul_le_mul_right (p - 1) (by omega : q ≤ l)
      omega
    · intro hlt
      have h := Nat.mul_le_mul_right (p - 1) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at h; omega

private lemma card_mod_eq_in_range (M k t j : ℕ) (hM : 0 < M) (ht : t < M) (hj : j < M) :
    ((Finset.range (k * M + t)).filter (fun idx => idx % M = j)).card =
      if j < t then k + 1 else k := by
  have hbij : ((Finset.range (k * M + t)).filter (fun idx => idx % M = j)) =
      (Finset.range (if j < t then k + 1 else k)).image (fun m => m * M + j) := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro ⟨hidx_lt, hmod⟩
      have hdiv : (idx / M) * M + j = idx := by
        have := Nat.div_add_mod idx M; rw [hmod] at this; linarith [mul_comm (idx / M) M]
      refine ⟨idx / M, ?_, hdiv⟩
      split_ifs with hjt
      · by_contra hge
        have : (k + 1) * M ≤ (idx / M) * M := Nat.mul_le_mul_right M (by omega)
        nlinarith
      · by_contra hge
        have : k * M ≤ (idx / M) * M := Nat.mul_le_mul_right M (by omega)
        nlinarith
    · rintro ⟨m, hm, rfl⟩
      refine ⟨?_, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]⟩
      split_ifs at hm with hjt
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt_k
        · omega
        · have : (m + 1) * M ≤ k * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hlt_k)
          nlinarith
      · have : (m + 1) * M ≤ k * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hm)
        nlinarith
  rw [hbij, Finset.card_image_of_injective _ (fun m₁ m₂ h =>
    Nat.eq_of_mul_eq_mul_right hM (Nat.add_right_cancel h)), Finset.card_range]

/-! ## Section 3: Exact `n = 2` Closed Form and Opaque-Parameter Anti-Clustering Theorem -/

/-- **Exact `n = 2` Closed-Form Primitive `L²` Theorem:** for EVERY Artin-primitive odd prime `p`,
EVERY `p ∤ c`, and EVERY `s ≥ 2`, with `t = (s - 1) % (p * (p - 1))`, `q = t / (p - 1)`,
and `u = t % (p - 1)`:
`shellPrimL2Sq p c 2 s = ((p - 1) / (s - 1)^2) * (u * (q + 1) * (p - q - 1) + (p - 1 - u) * q * (p - q))`. -/
theorem shell_n2_primL2Sq_closed_form {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {s : ℕ} (hs : 2 ≤ s) :
    let t := (s - 1) % (p * (p - 1))
    let q := t / (p - 1)
    let u := t % (p - 1)
    shellPrimL2Sq p c 2 s =
      ((p - 1 : ℝ) / ((s - 1 : ℝ) ^ 2)) *
        ((u : ℝ) * ((q : ℝ) + 1) * ((p : ℝ) - (q : ℝ) - 1) +
         (((p - 1 : ℝ) - (u : ℝ)) * (q : ℝ) * ((p : ℝ) - (q : ℝ)))) := by
  intro t q u
  rw [(shellPrimL2Sq_and_FullL2Sq_c_invariance hp hp_odd hord hc (by decide)).1,
    shellPrimL2Sq_eq_fibre_variance hp hp_odd hord (by decide)]
  set k := (s - 1) / (p * (p - 1))
  set f : ℕ → ℕ := fun j => (p * (inv2ModPPow p 2) ^ s + (inv2ModPPow p 2) ^ (j + 1)) % p ^ 2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hphi_pos : 0 < p * (p - 1) := Nat.mul_pos hp.pos (by omega)
  have hpm1_pos : 0 < p - 1 := by omega
  have ht_lt : t < p * (p - 1) := Nat.mod_lt _ hphi_pos
  have hq_lt : q < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hu_lt : u < p - 1 := Nat.mod_lt _ hpm1_pos
  have hskt : s - 1 = k * (p * (p - 1)) + t := by
    have h1 : p * (p - 1) * k + t = s - 1 := Nat.div_add_mod (s - 1) (p * (p - 1))
    rw [mul_comm (p * (p - 1)) k] at h1
    exact h1.symm
  have htqu : t = q * (p - 1) + u := by
    have h1 : (p - 1) * q + u = t := Nat.div_add_mod t (p - 1)
    rw [mul_comm (p - 1) q] at h1
    exact h1.symm
  obtain ⟨hbij, hfeq, hfmodp⟩ := inv2_shift_bij_p2 hp hp_odd hord s
  change Set.BijOn f (Finset.range (p * (p - 1)) : Set ℕ) (unitModPPow p 2 : Set ℕ) at hbij
  change ∀ j₁ j₂, f j₁ = f j₂ ↔ j₁ % (p * (p - 1)) = j₂ % (p * (p - 1)) at hfeq
  change ∀ j₁ j₂, f j₁ % p = f j₂ % p ↔ j₁ % (p - 1) = j₂ % (p - 1) at hfmodp
  have hcnt_f : ∀ j < p * (p - 1), shellCountP p 1 2 s (f j) = if j < t then k + 1 else k := by
    intro j hj
    unfold shellCountP
    have hcard_eq : ((posComps 2 s).filter (fun w => shellWordResNat p 1 w = f j)).card =
        ((Finset.range (s - 1)).filter (fun idx => idx % (p * (p - 1)) = j)).card := by
      refine Finset.card_bij (fun w _ => w.head! - 1) ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hw_mem, hres⟩
        obtain ⟨hlen, hpos, hsum⟩ := (mem_posComps_iff 2 s w).mp hw_mem
        cases w with | nil => simp at hlen | cons a rest =>
        cases rest with | nil => simp at hlen | cons b rest2 =>
        cases rest2 with | cons _ _ => simp at hlen | nil =>
        have ha1 : 1 ≤ a := hpos a (List.mem_cons_self ..)
        have hb1 : 1 ≤ b := hpos b (by simp)
        have hab : a + b = s := by simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; exact hsum
        have hb_eq : b = s - a := by omega
        subst hb_eq
        have hmod := shellWordResNat_n2_modEq hp hp_odd (s := s) (a := a) (by omega)
        have hlt_res : shellWordResNat p 1 [a, s - a] < p ^ 2 :=
          ((univP_mem_unitModPPow_iff hp).mp (shellWordResNat_mem_unitModPPow hp hp_odd (c := 1)
            (fun hd => hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hd)))
            (by simp : ([a, s - a] : List ℕ) ≠ []))).1
        have hf_eq : f (a - 1) = shellWordResNat p 1 [a, s - a] := by
          dsimp only [f]; rw [Nat.sub_add_cancel ha1]
          rw [← Nat.mod_eq_of_lt hlt_res]; exact hmod.symm
        rw [← hf_eq] at hres
        have hmodj := (hfeq (a - 1) j).mp hres
        rw [Nat.mod_eq_of_lt hj] at hmodj
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by simp only [List.head!_cons]; omega), by simpa using hmodj⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        obtain ⟨h1_len, h1_pos, h1_sum⟩ := (mem_posComps_iff 2 s w₁).mp (Finset.mem_filter.mp hw₁).1
        obtain ⟨h2_len, h2_pos, h2_sum⟩ := (mem_posComps_iff 2 s w₂).mp (Finset.mem_filter.mp hw₂).1
        cases w₁ with | nil => simp at h1_len | cons a₁ r₁ =>
        cases r₁ with | nil => simp at h1_len | cons b₁ r₁' =>
        cases r₁' with | cons _ _ => simp at h1_len | nil =>
        cases w₂ with | nil => simp at h2_len | cons a₂ r₂ =>
        cases r₂ with | nil => simp at h2_len | cons b₂ r₂' =>
        cases r₂' with | cons _ _ => simp at h2_len | nil =>
        have ha1 : 1 ≤ a₁ := h1_pos a₁ (List.mem_cons_self ..)
        have ha2 : 1 ≤ a₂ := h2_pos a₂ (List.mem_cons_self ..)
        simp only [List.head!_cons] at heq
        have haeq : a₁ = a₂ := by omega
        have hbeq : b₁ = b₂ := by simp only [List.sum_cons, List.sum_nil, add_zero] at h1_sum h2_sum; omega
        rw [haeq, hbeq]
      · intro idx hidx
        rcases Finset.mem_filter.mp hidx with ⟨hidx_lt, hidx_mod⟩
        have hlt := Finset.mem_range.mp hidx_lt
        refine ⟨[idx + 1, s - (idx + 1)], ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨(mem_posComps_iff 2 s _).mpr ⟨rfl, ?_, by simp; omega⟩, ?_⟩
        · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        · have hmod := shellWordResNat_n2_modEq hp hp_odd (s := s) (a := idx + 1) (by omega)
          have hlt_res : shellWordResNat p 1 [idx + 1, s - (idx + 1)] < p ^ 2 :=
            ((univP_mem_unitModPPow_iff hp).mp (shellWordResNat_mem_unitModPPow hp hp_odd (c := 1)
              (fun hd => hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hd)))
              (by simp : ([idx + 1, s - (idx + 1)] : List ℕ) ≠ []))).1
          have hf_eq : f idx = shellWordResNat p 1 [idx + 1, s - (idx + 1)] := by
            dsimp only [f]; rw [← Nat.mod_eq_of_lt hlt_res]; exact hmod.symm
          rw [← hf_eq]
          exact (hfeq idx j).mpr (by rw [hidx_mod, Nat.mod_eq_of_lt hj])
    rw [hcard_eq, hskt]
    exact card_mod_eq_in_range (p * (p - 1)) k t j hphi_pos ht_lt hj
  have hcard_pos : ((posComps 2 s).card : ℝ) = (s - 1 : ℝ) := by
    rw [card_posComps_eq_choose 2 s (by decide) hs]
    simp only [show 2 - 1 = 1 by decide, Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ s),
      Nat.cast_one]
  have hs1_pos : (0 : ℝ) < (s - 1 : ℝ) := by
    have : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have houter : ∑ v ∈ unitModPPow p 1,
      ∑ r ∈ (unitModPPow p 2).filter (fun w => w % p ^ (2 - 1) = v),
        (shellProbP p 1 2 s r - shellProjProbP p 1 2 s v / (p : ℝ)) ^ 2 =
      ∑ r₀ ∈ Finset.range (p - 1),
        (1 / ((s - 1 : ℝ) ^ 2)) *
          ((if r₀ < u then ((q : ℝ) + 1) * ((p : ℝ) - (q : ℝ) - 1)
            else (q : ℝ) * ((p : ℝ) - (q : ℝ))) / (p : ℝ)) := by
    symm
    refine Finset.sum_nbij (fun r₀ => f r₀ % p) ?_ ?_ ?_ ?_
    · intro r₀ hr₀
      have hr₀_lt : r₀ < p - 1 := Finset.mem_range.mp hr₀
      have hr₀_phi : r₀ < p * (p - 1) := lt_of_lt_of_le hr₀_lt (Nat.le_mul_of_pos_left _ hp.pos)
      have hmem2 : f r₀ ∈ unitModPPow p 2 :=
        Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr (Finset.mem_range.mpr hr₀_phi)))
      obtain ⟨_, hnd⟩ := (univP_mem_unitModPPow_iff hp).mp hmem2
      exact (univP_mem_unitModPPow_iff hp).mpr
        ⟨by simpa [pow_one] using Nat.mod_lt (f r₀) hp.pos,
         by simpa [pow_one] using univP_ndvd_mod (n := 1) le_rfl hnd⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      have hm := (hfmodp r₁ r₂).mp heq
      rwa [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hm
    · intro v hv
      have hv_in : v ∈ unitModPPow p 1 := Finset.mem_coe.mp hv
      have hv2 : v ∈ unitModPPow p 2 := by
        obtain ⟨hlt, hnd⟩ := (univP_mem_unitModPPow_iff hp).mp hv_in
        exact (univP_mem_unitModPPow_iff hp).mpr ⟨lt_of_lt_of_le hlt (by nlinarith), hnd⟩
      rcases hbij.surjOn hv2 with ⟨j, hj, hfj⟩
      refine ⟨j % (p - 1), Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hpm1_pos)), ?_⟩
      dsimp only
      have hmod := (hfmodp (j % (p - 1)) j).mpr (Nat.mod_mod j (p - 1))
      rw [hmod, hfj]
      exact Nat.mod_eq_of_lt (by simpa [pow_one] using ((univP_mem_unitModPPow_iff hp).mp hv_in).1)
    · intro r₀ hr₀
      have hr₀_lt : r₀ < p - 1 := Finset.mem_range.mp hr₀
      set j₀ : ℕ := if r₀ < u then q + 1 else q
      have hj₀_le : j₀ ≤ p := by dsimp only [j₀]; split_ifs <;> omega
      have hfibre_eq : (unitModPPow p 2).filter (fun w => w % p ^ (2 - 1) = f r₀ % p) =
          (Finset.range p).image (fun l => f (l * (p - 1) + r₀)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, show 2 - 1 = 1 by decide, pow_one]
        constructor
        · rintro ⟨hw2, hwmod⟩
          rcases hbij.surjOn hw2 with ⟨j, hj, hfj⟩
          have hj_lt : j < p * (p - 1) := Finset.mem_range.mp (Finset.mem_coe.mp hj)
          have hrm : j % (p - 1) = r₀ := by
            have := (hfmodp j r₀).mp (hfj.symm ▸ hwmod)
            rwa [Nat.mod_eq_of_lt hr₀_lt] at this
          refine ⟨j / (p - 1), Nat.div_lt_of_lt_mul (by rwa [mul_comm]), ?_⟩
          have hdiv := Nat.div_add_mod j (p - 1)
          rw [hrm] at hdiv
          have : j / (p - 1) * (p - 1) + r₀ = j := by linarith [mul_comm (j / (p - 1)) (p - 1)]
          rw [this, hfj]
        · rintro ⟨l, hl, rfl⟩
          have hidx_lt : l * (p - 1) + r₀ < p * (p - 1) := mul_add_lt_mul_pred hl hr₀_lt
          refine ⟨Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr (Finset.mem_range.mpr hidx_lt))), ?_⟩
          exact (hfmodp _ _).mpr (by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₀_lt])
      have hfinj : Set.InjOn (fun l => f (l * (p - 1) + r₀)) (Finset.range p : Set ℕ) := by
        intro l₁ hl₁ l₂ hl₂ heq
        have h1 : l₁ * (p - 1) + r₀ < p * (p - 1) := mul_add_lt_mul_pred (Finset.mem_range.mp hl₁) hr₀_lt
        have h2 : l₂ * (p - 1) + r₀ < p * (p - 1) := mul_add_lt_mul_pred (Finset.mem_range.mp hl₂) hr₀_lt
        have hjeq := hbij.injOn (Finset.mem_coe.mpr (Finset.mem_range.mpr h1))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr h2)) heq
        exact Nat.eq_of_mul_eq_mul_right hpm1_pos (Nat.add_right_cancel hjeq)
      have hlt_iff : ∀ l < p, l * (p - 1) + r₀ < t ↔ l < j₀ := fun l _ =>
        fibre_index_lt_iff p q u r₀ l t hu_lt hr₀_lt htqu
      have hprob_l : ∀ l ∈ Finset.range p,
          shellProbP p 1 2 s (f (l * (p - 1) + r₀)) =
            (if l < j₀ then (k + 1 : ℝ) else (k : ℝ)) / (s - 1 : ℝ) := fun l hl => by
        have hl_lt := Finset.mem_range.mp hl
        have hidx_lt : l * (p - 1) + r₀ < p * (p - 1) := mul_add_lt_mul_pred hl_lt hr₀_lt
        have hlt' : (l * (p - 1) + r₀ < t) ↔ l < j₀ := hlt_iff l hl_lt
        unfold shellProbP
        rw [hcard_pos, hcnt_f _ hidx_lt]
        by_cases hlj : l < j₀
        · have hlt1 : l * (p - 1) + r₀ < t := hlt'.mpr hlj
          simp only [hlt1, hlj, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        · have hlt0 : ¬ (l * (p - 1) + r₀ < t) := fun h => hlj (hlt'.mp h)
          simp only [hlt0, hlj, ↓reduceIte]
      have hproj_eq : shellProjProbP p 1 2 s (f r₀ % p) =
          ((p : ℝ) * (k : ℝ) + (j₀ : ℝ)) / (s - 1 : ℝ) := by
        unfold shellProjProbP
        rw [hfibre_eq, Finset.sum_image hfinj, Finset.sum_congr rfl hprob_l, ← Finset.sum_div,
          binary_fibre_sum p k j₀ hj₀_le]
      rw [hfibre_eq, Finset.sum_image hfinj, hproj_eq]
      have hterm2 : ∀ l ∈ Finset.range p,
          (shellProbP p 1 2 s (f (l * (p - 1) + r₀)) -
            ((p : ℝ) * (k : ℝ) + (j₀ : ℝ)) / (s - 1 : ℝ) / (p : ℝ)) ^ 2 =
          (1 / ((s - 1 : ℝ) ^ 2)) *
            ((if l < j₀ then (k + 1 : ℝ) else (k : ℝ)) -
              ((p : ℝ) * (k : ℝ) + (j₀ : ℝ)) / (p : ℝ)) ^ 2 := fun l hl => by
        rw [hprob_l l hl]
        exact sq_div_factor (if l < j₀ then (k + 1 : ℝ) else (k : ℝ))
          ((p : ℝ) * (k : ℝ) + (j₀ : ℝ)) (s - 1 : ℝ) (p : ℝ) hs1_pos.ne' hp_pos.ne'
      rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum, binary_fibre_variance p k j₀ hp.pos hj₀_le]
      dsimp only [j₀]
      by_cases hru : r₀ < u
      · simp only [hru, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
      · simp only [hru, ↓reduceIte]
  rw [houter]
  have hsplit_u : Finset.range (p - 1) = Finset.range u ∪ Finset.Ico u (p - 1) := by
    ext r₀; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj_u : Disjoint (Finset.range u) (Finset.Ico u (p - 1)) := by
    rw [Finset.disjoint_left]; intro r₀ h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hsum_u1 : ∑ r₀ ∈ Finset.range u,
      (1 / ((s - 1 : ℝ) ^ 2)) *
        ((if r₀ < u then ((q : ℝ) + 1) * ((p : ℝ) - (q : ℝ) - 1)
          else (q : ℝ) * ((p : ℝ) - (q : ℝ))) / (p : ℝ)) =
      (u : ℝ) * ((1 / ((s - 1 : ℝ) ^ 2)) * ((((q : ℝ) + 1) * ((p : ℝ) - (q : ℝ) - 1)) / (p : ℝ))) := by
    calc ∑ r₀ ∈ Finset.range u,
          (1 / ((s - 1 : ℝ) ^ 2)) *
            ((if r₀ < u then ((q : ℝ) + 1) * ((p : ℝ) - (q : ℝ) - 1)
              else (q : ℝ) * ((p : ℝ) - (q : ℝ))) / (p : ℝ))
        = ∑ _r₀ ∈ Finset.range u,
            (1 / ((s - 1 : ℝ) ^ 2)) * ((((q : ℝ) + 1) * ((p : ℝ) - (q : ℝ) - 1)) / (p : ℝ)) :=
          Finset.sum_congr rfl fun r₀ hr₀ => by simp only [Finset.mem_range.mp hr₀, ↓reduceIte]
      _ = (u : ℝ) * ((1 / ((s - 1 : ℝ) ^ 2)) * ((((q : ℝ) + 1) * ((p : ℝ) - (q : ℝ) - 1)) / (p : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_u2 : ∑ r₀ ∈ Finset.Ico u (p - 1),
      (1 / ((s - 1 : ℝ) ^ 2)) *
        ((if r₀ < u then ((q : ℝ) + 1) * ((p : ℝ) - (q : ℝ) - 1)
          else (q : ℝ) * ((p : ℝ) - (q : ℝ))) / (p : ℝ)) =
      ((p - 1 - u : ℕ) : ℝ) * ((1 / ((s - 1 : ℝ) ^ 2)) * (((q : ℝ) * ((p : ℝ) - (q : ℝ))) / (p : ℝ))) := by
    calc ∑ r₀ ∈ Finset.Ico u (p - 1),
          (1 / ((s - 1 : ℝ) ^ 2)) *
            ((if r₀ < u then ((q : ℝ) + 1) * ((p : ℝ) - (q : ℝ) - 1)
              else (q : ℝ) * ((p : ℝ) - (q : ℝ))) / (p : ℝ))
        = ∑ _r₀ ∈ Finset.Ico u (p - 1),
            (1 / ((s - 1 : ℝ) ^ 2)) * (((q : ℝ) * ((p : ℝ) - (q : ℝ))) / (p : ℝ)) :=
          Finset.sum_congr rfl fun r₀ hr₀ => by
            have : ¬ (r₀ < u) := by have := (Finset.mem_Ico.mp hr₀).1; omega
            simp only [this, ↓reduceIte]
      _ = ((p - 1 - u : ℕ) : ℝ) * ((1 / ((s - 1 : ℝ) ^ 2)) * (((q : ℝ) * ((p : ℝ) - (q : ℝ))) / (p : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hsplit_u, Finset.sum_union hdisj_u, hsum_u1, hsum_u2]
  have hphi2_real : (phiPPow p 2 : ℝ) = (p : ℝ) * ((p - 1 : ℝ)) := by
    unfold phiPPow; simp only [show 2 - 1 = 1 by decide, pow_one]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
  have hcast_u : ((p - 1 - u : ℕ) : ℝ) = (p - 1 : ℝ) - (u : ℝ) := by
    rw [Nat.cast_sub (by omega : u ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hphi2_real, hcast_u]
  field_simp [hp_pos.ne', hs1_pos.ne']

/-- Opaque-parameter arithmetic kernel for the sharp `n = 2` sub-Poissonian and `O(s^{-2})` bounds
(isolates polynomial algebra from `div`/`mod` reduction so heartbeats stay minimal). -/
private lemma n2_closed_form_algebraic_bounds (p k q u s1 : ℕ)
    (hp : 3 ≤ p) (hs1 : 1 ≤ s1) (hu : u < p - 1)
    (hskt : s1 = k * (p * (p - 1)) + (q * (p - 1) + u)) :
    let val : ℝ := ((p - 1 : ℝ) / ((s1 : ℝ) ^ 2)) *
      ((u : ℝ) * ((q : ℝ) + 1) * ((p : ℝ) - (q : ℝ) - 1) +
       ((p - 1 : ℝ) - (u : ℝ)) * (q : ℝ) * ((p : ℝ) - (q : ℝ)))
    let rand : ℝ := ((p - 1 : ℝ) ^ 2) / (s1 : ℝ)
    val ≤ rand ∧
    (val < rand ↔ p ≤ s1) ∧
    val ≤ ((p : ℝ) * (p - 1)) ^ 2 / (4 * ((s1 : ℝ) ^ 2)) := by
  intro val rand
  have hs1_pos : (0 : ℝ) < (s1 : ℝ) := by exact_mod_cast hs1
  have hpm1_pos : (0 : ℝ) < (p - 1 : ℝ) := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hskt_r : (s1 : ℝ) = (k : ℝ) * ((p : ℝ) * (p - 1 : ℝ)) + ((q : ℝ) * (p - 1 : ℝ) + (u : ℝ)) := by
    have hcast := congrArg (fun x : ℕ => (x : ℝ)) hskt
    simpa [Nat.cast_sub (by omega : 1 ≤ p)] using hcast
  have hgap : rand - val =
      ((p - 1 : ℝ) / ((s1 : ℝ) ^ 2)) *
        ((p - 1 : ℝ) * (k : ℝ) * ((p : ℝ) * (p - 1 : ℝ)) +
         (p - 1 : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) +
         2 * (u : ℝ) * (q : ℝ)) := by
    dsimp only [rand, val]
    have hrew : (p - 1 : ℝ) ^ 2 / (s1 : ℝ) =
        ((p - 1 : ℝ) / ((s1 : ℝ) ^ 2)) * ((p - 1 : ℝ) * (s1 : ℝ)) := by
      field_simp [hs1_pos.ne']
    rw [hrew, ← mul_sub, hskt_r]; ring
  have hq_nn : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) := by
    cases q with
    | zero => simp
    | succ q' => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q']
  have ht1_nn : 0 ≤ (p - 1 : ℝ) * (k : ℝ) * ((p : ℝ) * (p - 1 : ℝ)) :=
    mul_nonneg (mul_nonneg hpm1_pos.le (Nat.cast_nonneg k)) (mul_nonneg hp_pos.le hpm1_pos.le)
  have ht2_nn : 0 ≤ (p - 1 : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) := mul_nonneg hpm1_pos.le hq_nn
  have ht3_nn : 0 ≤ 2 * (u : ℝ) * (q : ℝ) := by positivity
  have hfac_pos : 0 < (p - 1 : ℝ) / ((s1 : ℝ) ^ 2) := div_pos hpm1_pos (sq_pos_of_pos hs1_pos)
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ rand - val := by rw [hgap]; exact mul_nonneg hfac_pos.le (by linarith)
    linarith
  · constructor
    · intro hlt
      by_contra hle
      have h1 : s1 ≤ p - 1 := by omega
      have hk0 : k = 0 := by
        by_contra hknz
        have : 1 * (p * (p - 1)) ≤ k * (p * (p - 1)) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have hq_le1 : q ≤ 1 := by
        by_contra hq2
        have : 2 * (p - 1) ≤ q * (p - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hzero : (p - 1 : ℝ) * (k : ℝ) * ((p : ℝ) * (p - 1 : ℝ)) +
          (p - 1 : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) + 2 * (u : ℝ) * (q : ℝ) = 0 := by
        rw [hk0]; simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le1 with rfl | rfl
        · simp
        · have hu0 : u = 0 := by omega
          rw [hu0]; simp
      rw [hzero, mul_zero] at hgap; linarith
    · intro hge
      have hinner_pos : 0 < (p - 1 : ℝ) * (k : ℝ) * ((p : ℝ) * (p - 1 : ℝ)) +
          (p - 1 : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) + 2 * (u : ℝ) * (q : ℝ) := by
        by_cases hk : 1 ≤ k
        · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have : 0 < (p - 1 : ℝ) * (k : ℝ) * ((p : ℝ) * (p - 1 : ℝ)) :=
            mul_pos (mul_pos hpm1_pos hk_pos) (mul_pos hp_pos hpm1_pos)
          linarith
        · have hk0 : k = 0 := by omega
          have hqu : p ≤ q * (p - 1) + u := by rw [hk0, zero_mul, zero_add] at hskt; omega
          have hq1 : 1 ≤ q := by
            by_contra hq0
            have : q = 0 := by omega
            rw [this, zero_mul, zero_add] at hqu; omega
          by_cases hq2 : 2 ≤ q
          · have hq_gt : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := by
              have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
              nlinarith
            have : 0 < (p - 1 : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) := mul_pos hpm1_pos hq_gt
            linarith
          · have hq_eq1 : q = 1 := by omega
            have hu1 : 1 ≤ u := by rw [hq_eq1, one_mul] at hqu; omega
            have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
            have : 0 < 2 * (u : ℝ) * (q : ℝ) := by positivity
            linarith
      have : 0 < rand - val := by rw [hgap]; exact mul_pos hfac_pos hinner_pos
      linarith
  · dsimp only [val]
    have hq1 : ((q : ℝ) + 1) * ((p : ℝ) - (q : ℝ) - 1) ≤ (p : ℝ) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((q : ℝ) + 1 - (p : ℝ) / 2)]
    have hq2 : (q : ℝ) * ((p : ℝ) - (q : ℝ)) ≤ (p : ℝ) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((q : ℝ) - (p : ℝ) / 2)]
    have hu_nn : (0 : ℝ) ≤ (u : ℝ) := by positivity
    have hpm1u_nn : (0 : ℝ) ≤ (p - 1 : ℝ) - (u : ℝ) := by
      have : (u : ℝ) ≤ (p - 1 : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr (le_of_lt hu)
        simpa [Nat.cast_sub (by omega : 1 ≤ p)] using this
      linarith
    have hcomb : (u : ℝ) * ((q : ℝ) + 1) * ((p : ℝ) - (q : ℝ) - 1) +
        ((p - 1 : ℝ) - (u : ℝ)) * (q : ℝ) * ((p : ℝ) - (q : ℝ)) ≤
        (p - 1 : ℝ) * ((p : ℝ) ^ 2 / 4) := by
      have ha := mul_le_mul_of_nonneg_left hq1 hu_nn
      have hb := mul_le_mul_of_nonneg_left hq2 hpm1u_nn
      nlinarith
    refine le_trans (mul_le_mul_of_nonneg_left hcomb hfac_pos.le) (le_of_eq ?_)
    field_simp [hs1_pos.ne']

/-- **Sharp `n = 2` Sub-Poissonian Anti-Clustering, Full-Period Extinction, and `O(s^{-2})` Decay:**
for EVERY Artin-primitive odd prime `p`, EVERY `p ∤ c`, and EVERY `s ≥ 2`:
1. `shellPrimL2Sq p c 2 s ≤ shellRandPrimL2Sq p 2 s` (sub-Poissonian everywhere).
2. `shellPrimL2Sq p c 2 s < shellRandPrimL2Sq p 2 s ↔ p + 1 ≤ s` (exact sharp threshold).
3. `shellPrimL2Sq p c 2 (k * p * (p - 1) + 1) = 0` for ALL `k ≥ 1` (exact full-period extinction).
4. `shellPrimL2Sq p c 2 s ≤ (p * (p - 1))^2 / (4 * (s - 1)^2)` (exact `O(s^{-2})` decay). -/
theorem shell_n2_sub_poissonian_anti_clustering {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {s : ℕ} (hs : 2 ≤ s) :
    shellPrimL2Sq p c 2 s ≤ shellRandPrimL2Sq p 2 s ∧
    (shellPrimL2Sq p c 2 s < shellRandPrimL2Sq p 2 s ↔ p + 1 ≤ s) ∧
    (∀ m : ℕ, 1 ≤ m → shellPrimL2Sq p c 2 (m * p * (p - 1) + 1) = 0) ∧
    shellPrimL2Sq p c 2 s ≤ ((p : ℝ) * (p - 1)) ^ 2 / (4 * ((s - 1 : ℝ) ^ 2)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpm1_pos : 0 < p - 1 := by omega
  have hclosed := shell_n2_primL2Sq_closed_form hp hp_odd hord hc hs
  have hrand : shellRandPrimL2Sq p 2 s = ((p - 1 : ℝ) ^ 2) / ((s - 1 : ℕ) : ℝ) := by
    unfold shellRandPrimL2Sq
    simp only [show 2 - 2 = 0 by decide, pow_zero, mul_one, show 2 - 1 = 1 by decide,
      Nat.choose_one_right]
  have hs_cast : ((s - 1 : ℕ) : ℝ) = (s - 1 : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  set k := (s - 1) / (p * (p - 1))
  set t := (s - 1) % (p * (p - 1))
  set q := t / (p - 1)
  set u := t % (p - 1)
  have hskt : s - 1 = k * (p * (p - 1)) + (q * (p - 1) + u) := by
    have h1 : p * (p - 1) * k + t = s - 1 := Nat.div_add_mod (s - 1) (p * (p - 1))
    have h2 : (p - 1) * q + u = t := Nat.div_add_mod t (p - 1)
    rw [mul_comm (p * (p - 1)) k] at h1
    rw [mul_comm (p - 1) q] at h2
    rw [← h2] at h1
    exact h1.symm
  have hb := n2_closed_form_algebraic_bounds p k q u (s - 1) hp3 (by omega) (Nat.mod_lt _ hpm1_pos) hskt
  rw [hs_cast] at hb hrand
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hclosed, hrand]; exact hb.1
  · rw [hclosed, hrand, hb.2.1]; omega
  · intro m hm
    have hge2 : 2 ≤ m * p * (p - 1) + 1 := by nlinarith
    have hcl := shell_n2_primL2Sq_closed_form hp hp_odd hord hc hge2
    dsimp only at hcl
    have hmod0 : (m * p * (p - 1) + 1 - 1) % (p * (p - 1)) = 0 := by
      rw [Nat.add_sub_cancel, mul_assoc, Nat.mul_mod_left]
    rw [hcl, hmod0]; simp
  · rw [hclosed]; exact hb.2.2

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellN2AntiClusterBase.lean | Approved | 2027-01-01 -/
