import CollatzAnalytic.SyracusePrimitiveCharactersBase
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Syracuse 5-Adic Primitive Character Theory and Coupling Covariance Base

Elementary multiplicative character theory on `(ℤ / 5^M ℤ)ˣ` via primitive root `2`,
primitive 5-adic Syracuse coupling kernels `syracuseCouplingG5 M c m' m` and
`syracuseKStepKernel5 M k C m' m`, and unconditional proofs of:
1. Uniform lifting-the-exponent identity for `16^(5^r)` with NO `r = 0` exception:
   `uCoeff5 (r + 1) ≡ uCoeff5 r + 3 * 5^(r + 1) [MOD 5^(r + 2)]` for all `r : ℕ`.
2. `ord_{5^M}(2) = 4 * 5^(M - 1)` (`M ≥ 1`), `dlog5Pow`, lift compatibility, and `chi5Pow`.
3. Character, point, and primitive-mode orthogonality for `chi5Pow`.
4. Exact `C`-scaling covariance (`5 ∤ C`) and Postnikov critical-point existence/uniqueness.

Reuses `eZ` and elementary congruence helpers from
`CollatzAnalytic.SyracusePrimitiveCharactersBase`. Pure Mathlib / `Finset.sum`
formalisation with zero `MeasureTheory` and zero `Mathlib.NumberTheory.Padics`.
Makes no claim that the Collatz conjecture, Wall 3 (`Q1`), or `p5_twin` `Q1` is closed.
-/

namespace CollatzAnalytic

open Finset Complex
open scoped BigOperators

/-! ## Section 1: Unit Groups, Primitive Modes, and Uniform LTE -/

/-- Cardinality of `(ℤ / 5^M ℤ)ˣ`: `4 * 5^(M - 1)` (valid for `M ≥ 1`). -/
def phi5Pow (M : ℕ) : ℕ := 4 * 5 ^ (M - 1)
/-- Units modulo `5^M` represented in `[0, 5^M)`. -/
def unitMod5Pow (M : ℕ) : Finset ℕ := (Finset.range (5 ^ M)).filter (fun w => Nat.Coprime w 5)
/-- Primitive character indices modulo `4 * 5^(M - 1)` (not divisible by `5`). -/
def primModes5Pow (M : ℕ) : Finset ℕ := (Finset.range (4 * 5 ^ (M - 1))).filter (fun m => ¬ (5 ∣ m))
/-- LTE cofactor `u_r^{(5)} = (16^(5^r) - 1) / 5^(r + 1)`. -/
def uCoeff5 (r : ℕ) : ℕ := (16 ^ (5 ^ r) - 1) / 5 ^ (r + 1)

private lemma nat_coprime_five_iff (w : ℕ) : Nat.Coprime w 5 ↔ ¬ (5 ∣ w) := by
  rw [Nat.coprime_comm]; exact Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)
lemma mem_unitMod5Pow_iff {M w : ℕ} : w ∈ unitMod5Pow M ↔ w < 5 ^ M ∧ ¬ (5 ∣ w) := by
  simp [unitMod5Pow, nat_coprime_five_iff]
lemma mem_primModes5Pow_iff {M m : ℕ} : m ∈ primModes5Pow M ↔ m < 4 * 5 ^ (M - 1) ∧ ¬ (5 ∣ m) := by
  simp [primModes5Pow]

lemma ndvd5_of_modEq {n a b : ℕ} (hn : 1 ≤ n) (ha : ¬ (5 ∣ a)) (h : a ≡ b [MOD 5 ^ n]) : ¬ (5 ∣ b) :=
  fun hb => by have : a % 5 = b % 5 := h.of_dvd (dvd_pow_self 5 (by omega)); omega
lemma ndvd5_mod {n a : ℕ} (hn : 1 ≤ n) (ha : ¬ (5 ∣ a)) : ¬ (5 ∣ a % 5 ^ n) :=
  ndvd5_of_modEq hn ha (Nat.mod_modEq a (5 ^ n)).symm
lemma ndvd5_mul {a b : ℕ} (ha : ¬ (5 ∣ a)) (hb : ¬ (5 ∣ b)) : ¬ (5 ∣ a * b) :=
  fun h => ((by norm_num : Nat.Prime 5).dvd_mul.mp h).elim ha hb
lemma ndvd5_one_add {s t : ℕ} (hs : 1 ≤ s) : ¬ (5 ∣ 1 + 5 ^ s * t) := by
  have : 5 ∣ 5 ^ s * t := dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _; omega
lemma ndvd5_5k_add1 {k u : ℕ} (hk : 1 ≤ k) : ¬ (5 ∣ 5 ^ k * u + 1) := by
  have : 5 ∣ 5 ^ k * u := dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _; omega
lemma cop5pow {a n : ℕ} (ha : ¬ (5 ∣ a)) : Nat.Coprime a (5 ^ n) :=
  ((nat_coprime_five_iff a).mpr ha).pow_right n
lemma pow5_sub {a b : ℕ} (h : b ≤ a) : 5 ^ b * 5 ^ (a - b) = 5 ^ a := by
  rw [← pow_add]; congr 1; omega
lemma int_pow5_dvd {a b : ℕ} (h : a ≤ b) : (5 : ℤ) ^ a ∣ (5 : ℤ) ^ b := by
  exact_mod_cast Nat.pow_dvd_pow 5 h
private lemma one_lt_pow5 {s : ℕ} (hs : 1 ≤ s) : 1 < 5 ^ s :=
  lt_of_lt_of_le (by norm_num : 1 < 5 ^ 1) (Nat.pow_le_pow_right (by norm_num) hs)
lemma nat_emod5_toNat (n a : ℕ) : ((a : ℤ).emod (5 ^ n : ℤ)).toNat = a % 5 ^ n := by
  change ((a : ℤ) % ((5 ^ n : ℕ) : ℤ)).toNat = _; rw [← Int.natCast_emod, Int.toNat_natCast]
lemma emod5_toNat_modEq (n : ℕ) (z : ℤ) : ((z.emod (5 ^ n : ℤ)).toNat : ℤ) ≡ z [ZMOD (5 ^ n : ℤ)] := by
  have hnn : 0 ≤ z.emod (5 ^ n : ℤ) := Int.emod_nonneg z (by positivity)
  rw [Int.ModEq, Int.toNat_of_nonneg hnn]
  exact Int.emod_emod z (5 ^ n : ℤ)
lemma ndvd5_emod_toNat {n : ℕ} (hn : 1 ≤ n) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) :
    ¬ (5 ∣ (c.emod (5 ^ n : ℤ)).toNat) := fun hd => hc <| by
  have hnn : 0 ≤ c.emod (5 ^ n : ℤ) := Int.emod_nonneg c (by positivity)
  have hz : (5 : ℤ) ∣ c.emod (5 ^ n : ℤ) := by
    rw [← Int.toNat_of_nonneg hnn]; exact Int.natCast_dvd_natCast.mpr hd
  rw [← Int.emod_add_mul_ediv c (5 ^ n : ℤ)]
  exact dvd_add hz (dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _)
lemma exists_inv5 {a n : ℕ} (ha : ¬ (5 ∣ a)) : ∃ v, a * v ≡ 1 [MOD 5 ^ n] := by
  refine ⟨(a : ZMod (5 ^ n))⁻¹.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast; simp [ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime a (5 ^ n)).mpr (cop5pow ha))]
lemma inv_ndvd5 {a v n : ℕ} (hn : 1 ≤ n) (hv : a * v ≡ 1 [MOD 5 ^ n]) : ¬ (5 ∣ v) := fun hd => by
  have h : a * v % 5 = 1 % 5 := hv.of_dvd (dvd_pow_self 5 (by omega))
  have : 5 ∣ a * v := dvd_mul_of_dvd_right hd _; omega
lemma mul_pos_modEq1_5 {a b s : ℕ} (hs : 1 ≤ s) (h : a * b ≡ 1 [MOD 5 ^ s]) : 1 ≤ a * b := by
  by_contra hc
  have h0 : a * b = 0 := by omega
  rw [h0, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (one_lt_pow5 hs)] at h
  exact Nat.zero_ne_one h
lemma isCoprime_inv5 {a v e : ℕ} (hv : a * v ≡ 1 [MOD 5 ^ e]) : IsCoprime (v : ℤ) (5 ^ e : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr <| by
    cases e with | zero => simp | succ r => exact cop5pow (inv_ndvd5 (by omega) hv)
lemma norm_eZ5 (q : ℕ) (x : ℤ) : ‖eZ q x‖ = 1 := by
  unfold eZ
  rw [show 2 * ↑Real.pi * Complex.I * ↑x / ↑q = ↑(2 * Real.pi * (x : ℝ) / (q : ℝ)) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma card_filter_ndvd5 (q : ℕ) : ((Finset.range (5 * q)).filter (fun x => ¬ (5 ∣ x))).card = 4 * q := by
  have hp := Finset.card_filter_add_card_filter_not (s := Finset.range (5 * q)) (p := (5 ∣ ·))
  have hd : ((Finset.range (5 * q)).filter (fun x => 5 ∣ x)).card = q := by
    have : (Finset.range (5 * q)).filter (fun x => 5 ∣ x) = (Finset.range q).image (5 * ·) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨fun ⟨hx, k, h⟩ => ⟨k, by omega, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨by omega, k, h.symm⟩⟩
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  rw [Finset.card_range, hd] at hp; omega

/-- For `M ≥ 1`, `unitMod5Pow M` has cardinality `4 * 5^(M - 1)`. -/
theorem card_unitMod5Pow (M : ℕ) (hM : 1 ≤ M) : (unitMod5Pow M).card = 4 * 5 ^ (M - 1) := by
  have hpow : 5 ^ M = 5 * 5 ^ (M - 1) := by cases M with | zero => omega | succ k => simp [pow_succ, mul_comm]
  unfold unitMod5Pow; simp_rw [nat_coprime_five_iff]; rw [hpow]; exact card_filter_ndvd5 _

/-- For `M ≥ 2`, `primModes5Pow M` has cardinality `16 * 5^(M - 2)`. -/
theorem card_primModes5Pow (M : ℕ) (hM : 2 ≤ M) : (primModes5Pow M).card = 16 * 5 ^ (M - 2) := by
  have hpow : 4 * 5 ^ (M - 1) = 5 * (4 * 5 ^ (M - 2)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, pow_succ]; ring
  unfold primModes5Pow; rw [hpow, card_filter_ndvd5]; ring

private lemma fifth_1add5 (r u : ℕ) :
    (1 + 5 ^ (r + 1) * u) ^ 5 = 1 + 5 ^ (r + 2) *
      (u + 2 * 5 ^ (r + 1) * u ^ 2 + 2 * 5 ^ (2 * r + 2) * u ^ 3 +
       5 ^ (3 * r + 3) * u ^ 4 + 5 ^ (4 * r + 3) * u ^ 5) := by
  have e1 : 5 ^ (r + 2) = 5 * 5 ^ (r + 1) := by rw [pow_succ]; ring
  have e2 : 5 ^ (r + 2) * (2 * 5 ^ (r + 1)) = 10 * (5 ^ (r + 1)) ^ 2 := by rw [e1]; ring
  have e3 : 5 ^ (r + 2) * (2 * 5 ^ (2 * r + 2)) = 10 * (5 ^ (r + 1)) ^ 3 := by
    rw [e1, show 2 * r + 2 = (r + 1) + (r + 1) by omega, pow_add]; ring
  have e4 : 5 ^ (r + 2) * 5 ^ (3 * r + 3) = 5 * (5 ^ (r + 1)) ^ 4 := by
    rw [e1, show 3 * r + 3 = (r + 1) + (r + 1) + (r + 1) by omega, pow_add, pow_add]; ring
  have e5 : 5 ^ (r + 2) * 5 ^ (4 * r + 3) = (5 ^ (r + 1)) ^ 5 := by
    rw [← pow_add, show (5 ^ (r + 1)) ^ 5 = 5 ^ (5 * (r + 1)) by rw [← pow_mul]; congr 1; omega]
    congr 1; omega
  calc (1 + 5 ^ (r + 1) * u) ^ 5
      = 1 + (5 * 5 ^ (r + 1)) * u + (10 * (5 ^ (r + 1)) ^ 2) * u ^ 2 +
        (10 * (5 ^ (r + 1)) ^ 3) * u ^ 3 + (5 * (5 ^ (r + 1)) ^ 4) * u ^ 4 +
        (5 ^ (r + 1)) ^ 5 * u ^ 5 := by ring
    _ = 1 + 5 ^ (r + 2) * u + 5 ^ (r + 2) * (2 * 5 ^ (r + 1)) * u ^ 2 +
        5 ^ (r + 2) * (2 * 5 ^ (2 * r + 2)) * u ^ 3 + 5 ^ (r + 2) * 5 ^ (3 * r + 3) * u ^ 4 +
        5 ^ (r + 2) * 5 ^ (4 * r + 3) * u ^ 5 := by rw [← e1, ← e2, ← e3, ← e4, ← e5]
    _ = _ := by ring

/-- Lifting-the-exponent identity for `16^(5^r)` with constant residue `uCoeff5 r % 5 = 3`. -/
theorem sixteen_pow_five_pow_eq (r : ℕ) :
    16 ^ (5 ^ r) = 1 + 5 ^ (r + 1) * uCoeff5 r ∧ uCoeff5 r % 5 = 3 := by
  induction r with
  | zero => unfold uCoeff5; norm_num
  | succ r ih =>
    have hpow : 16 ^ (5 ^ (r + 1)) = 1 + 5 ^ (r + 2) *
        (uCoeff5 r + 2 * 5 ^ (r + 1) * (uCoeff5 r) ^ 2 + 2 * 5 ^ (2 * r + 2) * (uCoeff5 r) ^ 3 +
         5 ^ (3 * r + 3) * (uCoeff5 r) ^ 4 + 5 ^ (4 * r + 3) * (uCoeff5 r) ^ 5) := by
      have h5 : 16 ^ (5 ^ (r + 1)) = (16 ^ (5 ^ r)) ^ 5 := by rw [pow_succ 5 r, pow_mul]
      rw [h5, ih.1, fifth_1add5]
    have hu' : uCoeff5 (r + 1) =
        uCoeff5 r + 2 * 5 ^ (r + 1) * (uCoeff5 r) ^ 2 + 2 * 5 ^ (2 * r + 2) * (uCoeff5 r) ^ 3 +
        5 ^ (3 * r + 3) * (uCoeff5 r) ^ 4 + 5 ^ (4 * r + 3) * (uCoeff5 r) ^ 5 := by
      unfold uCoeff5; rw [show r + 1 + 1 = r + 2 by omega, hpow, Nat.add_sub_cancel_left]
      exact Nat.mul_div_cancel_left _ (by positivity)
    refine ⟨by rw [hu', show r + 1 + 1 = r + 2 by omega]; exact hpow, ?_⟩
    rw [hu']
    have : 5 ∣ 2 * 5 ^ (r + 1) * (uCoeff5 r) ^ 2 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _
    have : 5 ∣ 2 * 5 ^ (2 * r + 2) * (uCoeff5 r) ^ 3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _
    have : 5 ∣ 5 ^ (3 * r + 3) * (uCoeff5 r) ^ 4 := dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
    have : 5 ∣ 5 ^ (4 * r + 3) * (uCoeff5 r) ^ 5 := dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
    omega

lemma uCoeff5_succ_eq (r : ℕ) :
    uCoeff5 (r + 1) =
      uCoeff5 r + 2 * 5 ^ (r + 1) * (uCoeff5 r) ^ 2 + 2 * 5 ^ (2 * r + 2) * (uCoeff5 r) ^ 3 +
      5 ^ (3 * r + 3) * (uCoeff5 r) ^ 4 + 5 ^ (4 * r + 3) * (uCoeff5 r) ^ 5 := by
  have h1 := (sixteen_pow_five_pow_eq (r + 1)).1
  rw [pow_succ, pow_mul, (sixteen_pow_five_pow_eq r).1, fifth_1add5, show r + 1 + 1 = r + 2 by omega] at h1
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5 ^ (r + 2)) (Nat.add_left_cancel h1).symm

lemma uCoeff5_congr_add (r d : ℕ) : uCoeff5 (r + d) ≡ uCoeff5 r [MOD 5 ^ (r + 1)] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    refine Nat.ModEq.trans ?_ ih
    rw [show r + (d + 1) = (r + d) + 1 by omega, uCoeff5_succ_eq]
    have hd : 5 ^ (r + 1) ∣
        2 * 5 ^ (r + d + 1) * (uCoeff5 (r + d)) ^ 2 +
        2 * 5 ^ (2 * (r + d) + 2) * (uCoeff5 (r + d)) ^ 3 +
        5 ^ (3 * (r + d) + 3) * (uCoeff5 (r + d)) ^ 4 +
        5 ^ (4 * (r + d) + 3) * (uCoeff5 (r + d)) ^ 5 := by
      refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 (by omega)) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 (by omega)) _) _
      · exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 5 (by omega)) _
      · exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 5 (by omega)) _
    have hsum : uCoeff5 (r + d) + 2 * 5 ^ (r + d + 1) * (uCoeff5 (r + d)) ^ 2 +
        2 * 5 ^ (2 * (r + d) + 2) * (uCoeff5 (r + d)) ^ 3 +
        5 ^ (3 * (r + d) + 3) * (uCoeff5 (r + d)) ^ 4 +
        5 ^ (4 * (r + d) + 3) * (uCoeff5 (r + d)) ^ 5 =
        uCoeff5 (r + d) + (2 * 5 ^ (r + d + 1) * (uCoeff5 (r + d)) ^ 2 +
        2 * 5 ^ (2 * (r + d) + 2) * (uCoeff5 (r + d)) ^ 3 +
        5 ^ (3 * (r + d) + 3) * (uCoeff5 (r + d)) ^ 4 +
        5 ^ (4 * (r + d) + 3) * (uCoeff5 (r + d)) ^ 5) := by ring
    rw [hsum]; exact modEq_add_dvd hd

/-- Uniform all-`r` LTE congruence (no `r = 0` exception, unlike `p = 3`). -/
theorem uCoeff5_succ_mod_all (r : ℕ) :
    uCoeff5 (r + 1) ≡ uCoeff5 r + 3 * 5 ^ (r + 1) [MOD 5 ^ (r + 2)] := by
  rw [uCoeff5_succ_eq]
  have hmod := (sixteen_pow_five_pow_eq r).2
  have hge : 3 ≤ 2 * (uCoeff5 r) ^ 2 := by
    have : 3 ≤ uCoeff5 r := by omega
    nlinarith
  have hsq : 2 * (uCoeff5 r) ^ 2 % 5 = 3 := by rw [Nat.mul_mod, Nat.pow_mod, hmod]
  obtain ⟨t, ht⟩ : 5 ∣ 2 * (uCoeff5 r) ^ 2 - 3 := by omega
  have hterm : 2 * 5 ^ (r + 1) * (uCoeff5 r) ^ 2 = 3 * 5 ^ (r + 1) + 5 ^ (r + 2) * t := by
    have h : 2 * (uCoeff5 r) ^ 2 = 3 + 5 * t := by omega
    calc 2 * 5 ^ (r + 1) * (uCoeff5 r) ^ 2 = 5 ^ (r + 1) * (2 * (uCoeff5 r) ^ 2) := by ring
      _ = 5 ^ (r + 1) * (3 + 5 * t) := by rw [h]
      _ = _ := by rw [pow_succ]; ring
  have hd : 5 ^ (r + 2) ∣
      5 ^ (r + 2) * t + 2 * 5 ^ (2 * r + 2) * (uCoeff5 r) ^ 3 +
      5 ^ (3 * r + 3) * (uCoeff5 r) ^ 4 + 5 ^ (4 * r + 3) * (uCoeff5 r) ^ 5 := by
    refine dvd_add (dvd_add (dvd_add (dvd_mul_right _ _) ?_) ?_) ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 (by omega)) _) _
    · exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 5 (by omega)) _
    · exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 5 (by omega)) _
  have hre : uCoeff5 r + 2 * 5 ^ (r + 1) * (uCoeff5 r) ^ 2 + 2 * 5 ^ (2 * r + 2) * (uCoeff5 r) ^ 3 +
      5 ^ (3 * r + 3) * (uCoeff5 r) ^ 4 + 5 ^ (4 * r + 3) * (uCoeff5 r) ^ 5 =
      (uCoeff5 r + 3 * 5 ^ (r + 1)) +
      (5 ^ (r + 2) * t + 2 * 5 ^ (2 * r + 2) * (uCoeff5 r) ^ 3 +
       5 ^ (3 * r + 3) * (uCoeff5 r) ^ 4 + 5 ^ (4 * r + 3) * (uCoeff5 r) ^ 5) := by
    rw [hterm]; ring
  rw [hre]; exact modEq_add_dvd hd

private lemma one_add_pow_lin5 (s n a q : ℕ) (h2s : n ≤ 2 * s) :
    (1 + 5 ^ s * a) ^ q ≡ 1 + 5 ^ s * (a * q) [MOD 5 ^ n] := by
  induction q with
  | zero => simp [Nat.ModEq]
  | succ q ih =>
    have hmul : (1 + 5 ^ s * a) ^ (q + 1) ≡ (1 + 5 ^ s * (a * q)) * (1 + 5 ^ s * a) [MOD 5 ^ n] :=
      pow_succ (1 + 5 ^ s * a) q ▸ ih.mul_right (1 + 5 ^ s * a)
    refine hmul.trans ?_
    rw [show (1 + 5 ^ s * (a * q)) * (1 + 5 ^ s * a) = 1 + 5 ^ s * (a * (q + 1)) + 5 ^ (2 * s) * (a ^ 2 * q) by
      rw [show 5 ^ (2 * s) = 5 ^ s * 5 ^ s by rw [← pow_add]; congr 1; omega]; ring]
    exact modEq_add_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 5 h2s) _)

lemma one_add_pow_quad5 (r a q : ℕ) (hr : 1 ≤ r) :
    (1 + 5 ^ r * a) ^ q ≡
      1 + 5 ^ r * (a * q) + 5 ^ (2 * r) * (a ^ 2 * (q * (q - 1) / 2)) [MOD 5 ^ (2 * r + 1)] := by
  induction q with
  | zero => simp [Nat.ModEq]
  | succ q ih =>
    have hmul : (1 + 5 ^ r * a) ^ (q + 1) ≡
        (1 + 5 ^ r * (a * q) + 5 ^ (2 * r) * (a ^ 2 * (q * (q - 1) / 2))) * (1 + 5 ^ r * a) [MOD 5 ^ (2 * r + 1)] :=
      pow_succ (1 + 5 ^ r * a) q ▸ ih.mul_right (1 + 5 ^ r * a)
    have htri : (q + 1) * q / 2 = q * (q - 1) / 2 + q := by
      have : (q + 1) * q = q * (q - 1) + 2 * q := by cases q with | zero => simp | succ k => simp; ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    refine hmul.trans ?_
    rw [Nat.add_sub_cancel, show (1 + 5 ^ r * (a * q) + 5 ^ (2 * r) * (a ^ 2 * (q * (q - 1) / 2))) * (1 + 5 ^ r * a) =
        (1 + 5 ^ r * (a * (q + 1)) + 5 ^ (2 * r) * (a ^ 2 * ((q + 1) * q / 2))) +
        5 ^ (3 * r) * (a ^ 3 * (q * (q - 1) / 2)) by
      rw [htri, show 5 ^ (3 * r) = 5 ^ (2 * r) * 5 ^ r by rw [← pow_add]; congr 1; omega,
        show 5 ^ (2 * r) = 5 ^ r * 5 ^ r by rw [← pow_add]; congr 1; omega]; ring]
    exact modEq_add_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 5 (by omega)) _)

lemma two_pow_4mul5 (r q : ℕ) : 2 ^ (4 * 5 ^ r * q) = (1 + 5 ^ (r + 1) * uCoeff5 r) ^ q := by
  rw [show 2 ^ (4 * 5 ^ r * q) = (16 ^ (5 ^ r)) ^ q by rw [pow_mul, pow_mul]; norm_num,
    (sixteen_pow_five_pow_eq r).1]

/-- Exact multiplicative order of `2` modulo `5^M`: `4 * 5^(M - 1)` for all `M ≥ 1`. -/
theorem order_two_mod_five_pow (M : ℕ) (hM : 1 ≤ M) (j : ℕ) :
    2 ^ j ≡ 1 [MOD 5 ^ M] ↔ 4 * 5 ^ (M - 1) ∣ j := by
  constructor
  · intro hj; induction M with
    | zero => omega
    | succ k ih => cases k with
      | zero =>
        simp only [Nat.add_sub_cancel, pow_zero, mul_one] at hj ⊢
        have hrem : 2 ^ j % 5 = 2 ^ (j % 4) % 5 := by
          conv_lhs => rw [← Nat.div_add_mod j 4, pow_add, pow_mul]
          rw [Nat.mul_mod, Nat.pow_mod, show (2 ^ 4 : ℕ) % 5 = 1 by norm_num, one_pow,
            Nat.mod_eq_of_lt (by norm_num : 1 < 5), one_mul, Nat.mod_mod]
        have hj5 : 2 ^ (j % 4) % 5 = 1 := by
          change 2 ^ j % 5 = 1 % 5 at hj; rw [← hrem]; exact hj
        have h0 : j % 4 = 0 := by
          have hlt : j % 4 < 4 := Nat.mod_lt j (by norm_num)
          match h : j % 4 with
          | 0 => rfl
          | 1 => rw [h] at hj5; norm_num at hj5
          | 2 => rw [h] at hj5; norm_num at hj5
          | 3 => rw [h] at hj5; norm_num at hj5
          | n + 4 => omega
        exact Nat.dvd_of_mod_eq_zero h0
      | succ k =>
        obtain ⟨q, rfl⟩ := ih (by omega) (hj.of_dvd (Nat.pow_dvd_pow 5 (by omega)))
        rw [two_pow_4mul5] at hj
        have hcong := (one_add_pow_lin5 (k + 1) (k + 2) (uCoeff5 k) q (by omega)).symm.trans hj
        have hd : 5 ^ (k + 2) ∣ 5 ^ (k + 1) * (uCoeff5 k * q) := by
          simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)).mp hcong.symm
        have h5 : 5 ∣ uCoeff5 k * q :=
          (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 5 ^ (k + 1))).mp (by rwa [pow_succ] at hd)
        have hu := (sixteen_pow_five_pow_eq k).2
        obtain ⟨q', rfl⟩ : 5 ∣ q := ((by norm_num : Nat.Prime 5).dvd_mul.mp h5).resolve_left (by omega)
        exact ⟨q', by simp only [Nat.add_sub_cancel, pow_succ]; ring⟩
  · rintro ⟨q, rfl⟩
    rw [two_pow_4mul5, show M - 1 + 1 = M by omega]
    exact ((modEq_add_dvd (dvd_mul_right (5 ^ M) (uCoeff5 (M - 1)))).pow q).trans (by simp [Nat.ModEq])

lemma two_pow_modEq_iff_order5_dvd (M : ℕ) (hM : 1 ≤ M) (a b : ℕ) :
    2 ^ a ≡ 2 ^ b [MOD 5 ^ M] ↔ a ≡ b [MOD 4 * 5 ^ (M - 1)] := by
  have haux : ∀ x y, x ≤ y → (2 ^ x ≡ 2 ^ y [MOD 5 ^ M] ↔ x ≡ y [MOD 4 * 5 ^ (M - 1)]) := fun x y hxy => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have hcop : Nat.Coprime (5 ^ M) (2 ^ x) := (((by norm_num : Nat.Coprime 2 5).pow_right M).pow_left x).symm
    have h1 : 2 ^ x ≡ 2 ^ (x + d) [MOD 5 ^ M] ↔ 2 ^ d ≡ 1 [MOD 5 ^ M] :=
      ⟨fun h => (Nat.ModEq.cancel_left_of_coprime hcop (by simpa [pow_add] using h)).symm,
       fun h => by simpa [pow_add] using h.symm.mul_left (2 ^ x)⟩
    rw [h1, order_two_mod_five_pow M hM d]
    exact ⟨fun ⟨k, hk⟩ => (modEq_of_eq_add_mul (by rw [hk])).symm,
      fun h => by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right x d)).mp h⟩
  rcases le_total a b with h | h
  · exact haux a b h
  · exact ⟨fun h' => (haux b a h |>.mp h'.symm).symm, fun h' => (haux b a h |>.mpr h'.symm).symm⟩

/-! ## Section 2: Discrete Logarithm and Multiplicative Characters mod `5^M` -/

lemma existsUnique_dlog5Pow (M : ℕ) (hM : 1 ≤ M) (w : ℕ) (hw : ¬ (5 ∣ w)) :
    ∃! j, j < 4 * 5 ^ (M - 1) ∧ 2 ^ j ≡ w [MOD 5 ^ M] := by
  let f : ℕ → ℕ := fun j => 2 ^ j % 5 ^ M
  have hmaps : Set.MapsTo f (Finset.range (4 * 5 ^ (M - 1))) (unitMod5Pow M) := fun j _ =>
    Finset.mem_coe.mpr (mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity),
      ndvd5_mod hM fun h => by have := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h; omega⟩)
  have hinj : Set.InjOn f (Finset.range (4 * 5 ^ (M - 1))) := fun a ha b hb hab => by
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using (two_pow_modEq_iff_order5_dvd M hM a b).mp hab
  have hsurj := Finset.surjOn_of_injOn_of_card_le f hmaps hinj (by rw [Finset.card_range, card_unitMod5Pow M hM])
  have hwm : w % 5 ^ M ∈ (unitMod5Pow M : Set ℕ) :=
    Finset.mem_coe.mpr (mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd5_mod hM hw⟩)
  obtain ⟨j, hj, hfj⟩ := hsurj hwm
  exact ⟨j, ⟨Finset.mem_range.mp hj, hfj⟩, fun k ⟨hk, hfk⟩ =>
    hinj (Finset.mem_range.mpr hk) hj (by simpa [f, Nat.ModEq] using hfk.trans hfj.symm)⟩

/-- Discrete logarithm base `2` modulo `5^M` (`0` if `M = 0` or `5 ∣ w`). -/
noncomputable def dlog5Pow (M w : ℕ) : ℕ :=
  if h : 1 ≤ M ∧ ¬ (5 ∣ w) then (existsUnique_dlog5Pow M h.1 w h.2).choose else 0

lemma dlog5Pow_lt {M w : ℕ} (hM : 1 ≤ M) (hw : ¬ (5 ∣ w)) : dlog5Pow M w < 4 * 5 ^ (M - 1) := by
  have h : 1 ≤ M ∧ ¬ (5 ∣ w) := ⟨hM, hw⟩
  change (if h' : 1 ≤ M ∧ ¬ (5 ∣ w) then (existsUnique_dlog5Pow M h'.1 w h'.2).choose else 0) < _
  rw [dite_eq_left h]; exact (existsUnique_dlog5Pow M hM w hw).choose_spec.1.1

lemma two_pow_dlog5Pow {M w : ℕ} (hM : 1 ≤ M) (hw : ¬ (5 ∣ w)) : 2 ^ dlog5Pow M w ≡ w [MOD 5 ^ M] := by
  have h : 1 ≤ M ∧ ¬ (5 ∣ w) := ⟨hM, hw⟩
  show 2 ^ (if h' : 1 ≤ M ∧ ¬ (5 ∣ w) then (existsUnique_dlog5Pow M h'.1 w h'.2).choose else 0) ≡ w [MOD 5 ^ M]
  rw [dite_eq_left h]; exact (existsUnique_dlog5Pow M hM w hw).choose_spec.1.2

lemma dlog5Pow_eq_of_pow_modEq {M w j : ℕ} (hM : 1 ≤ M) (hw : ¬ (5 ∣ w)) (hj : 2 ^ j ≡ w [MOD 5 ^ M]) :
    dlog5Pow M w ≡ j [MOD 4 * 5 ^ (M - 1)] :=
  (two_pow_modEq_iff_order5_dvd M hM _ _).mp ((two_pow_dlog5Pow hM hw).trans hj.symm)

lemma dlog5Pow_mod_eq {M w₁ w₂ : ℕ} (hM : 1 ≤ M) (hw₁ : ¬ (5 ∣ w₁)) (hcong : w₁ ≡ w₂ [MOD 5 ^ M]) :
    dlog5Pow M w₁ = dlog5Pow M w₂ := by
  have hw₂ := ndvd5_of_modEq hM hw₁ hcong
  have h := dlog5Pow_eq_of_pow_modEq hM hw₂ ((two_pow_dlog5Pow hM hw₁).trans hcong)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt (dlog5Pow_lt hM hw₁), Nat.mod_eq_of_lt (dlog5Pow_lt hM hw₂)] using h.symm

lemma dlog5Pow_one {M : ℕ} (hM : 1 ≤ M) : dlog5Pow M 1 = 0 := by
  have h1 : ¬ (5 ∣ 1) := by decide
  have h := dlog5Pow_eq_of_pow_modEq hM h1 (j := 0) (Nat.ModEq.refl 1)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt (dlog5Pow_lt hM h1)] using h

lemma dlog5Pow_mul {M w₁ w₂ : ℕ} (hM : 1 ≤ M) (hw₁ : ¬ (5 ∣ w₁)) (hw₂ : ¬ (5 ∣ w₂)) :
    dlog5Pow M (w₁ * w₂) ≡ dlog5Pow M w₁ + dlog5Pow M w₂ [MOD 4 * 5 ^ (M - 1)] :=
  dlog5Pow_eq_of_pow_modEq hM (ndvd5_mul hw₁ hw₂)
    (pow_add 2 _ _ ▸ (two_pow_dlog5Pow hM hw₁).mul (two_pow_dlog5Pow hM hw₂))

/-- Compatibility of 5-adic discrete logarithms across adjacent levels `M` and `M + 1`. -/
theorem dlog5Pow_lift_compat (M w : ℕ) (hM : 1 ≤ M) (hw : ¬ (5 ∣ w)) :
    dlog5Pow (M + 1) w ≡ dlog5Pow M w [MOD 4 * 5 ^ (M - 1)] :=
  (dlog5Pow_eq_of_pow_modEq hM hw ((two_pow_dlog5Pow (by omega) hw).of_dvd (Nat.pow_dvd_pow 5 (by omega)))).symm

/-- Linearised 5-adic discrete logarithm on `H_s = {1 + 5^s t}` when `2s ≥ n`. -/
lemma dlog5Pow_one_add_five_pow_lin (s n v t : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) (h2s : n ≤ 2 * s)
    (hv : uCoeff5 (s - 1) * v ≡ 1 [MOD 5 ^ (n - s)]) :
    dlog5Pow n (1 + 5 ^ s * t) ≡ 4 * 5 ^ (s - 1) * (v * t) [MOD 4 * 5 ^ (n - 1)] := by
  refine dlog5Pow_eq_of_pow_modEq (by omega) (ndvd5_one_add hs) ?_
  rw [two_pow_4mul5, show s - 1 + 1 = s by omega]
  have hmul : uCoeff5 (s - 1) * (v * t) ≡ t [MOD 5 ^ (n - s)] := by
    rw [← mul_assoc]; simpa using hv.mul_right t
  have hmul5 := hmul.mul_left' (5 ^ s)
  rw [pow5_sub hsn] at hmul5
  exact (one_add_pow_lin5 s n (uCoeff5 (s - 1)) (v * t) h2s).trans (hmul5.add_left 1)

/-- Multiplicative character `χ_{M, m}^{(5)}(w)` on `(ℤ / 5^M ℤ)ˣ`. -/
noncomputable def chi5Pow (M m w : ℕ) : ℂ :=
  eZ (4 * 5 ^ (M - 1)) ((m : ℤ) * dlog5Pow M w)

lemma norm_chi5Pow (M m w : ℕ) : ‖chi5Pow M m w‖ = 1 := norm_eZ5 _ _
lemma chi5Pow_mul_conj (M m w : ℕ) : chi5Pow M m w * starRingEnd ℂ (chi5Pow M m w) = 1 := by
  unfold chi5Pow; rw [eZ_mul_conj, sub_self, eZ_zero]
lemma chi5Pow_one (M m : ℕ) (hM : 1 ≤ M) : chi5Pow M m 1 = 1 := by
  unfold chi5Pow; rw [dlog5Pow_one hM]; simp [eZ_zero]
lemma chi5Pow_mod_eq {M m w₁ w₂ : ℕ} (hM : 1 ≤ M) (hw₁ : ¬ (5 ∣ w₁)) (hcong : w₁ ≡ w₂ [MOD 5 ^ M]) :
    chi5Pow M m w₁ = chi5Pow M m w₂ := by simp only [chi5Pow, dlog5Pow_mod_eq hM hw₁ hcong]
lemma chi5Pow_mul {M m w₁ w₂ : ℕ} (hM : 1 ≤ M) (hw₁ : ¬ (5 ∣ w₁)) (hw₂ : ¬ (5 ∣ w₂)) :
    chi5Pow M m (w₁ * w₂) = chi5Pow M m w₁ * chi5Pow M m w₂ := by
  unfold chi5Pow; rw [← eZ_add, ← mul_add]
  exact eZ_modEq (by positivity) (by exact_mod_cast (dlog5Pow_mul hM hw₁ hw₂).mul_left m)
lemma chi5Pow_lift_mul_five (M m w : ℕ) (hM : 1 ≤ M) (hw : ¬ (5 ∣ w)) :
    chi5Pow (M + 1) (5 * m) w = chi5Pow M m w := by
  unfold chi5Pow
  rw [show 4 * 5 ^ (M + 1 - 1) = (4 * 5 ^ (M - 1)) * 5 by
      cases M with | zero => omega | succ k => simp [pow_succ]; ring,
    show ((5 * m : ℕ) : ℤ) * dlog5Pow (M + 1) w = ((5 : ℕ) : ℤ) * ((m : ℤ) * dlog5Pow (M + 1) w) by push_cast; ring,
    eZ_div_mul _ 5 (by norm_num)]
  exact eZ_modEq (by positivity) (by exact_mod_cast (dlog5Pow_lift_compat M w hM hw).mul_left m)

lemma chi5Pow_one_add_lin (s n m v t : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) (h2s : n ≤ 2 * s)
    (hv : uCoeff5 (s - 1) * v ≡ 1 [MOD 5 ^ (n - s)]) :
    chi5Pow n m (1 + 5 ^ s * t) = eZ (5 ^ (n - s)) ((m : ℤ) * v * t) := by
  unfold chi5Pow
  have hd : ((m * dlog5Pow n (1 + 5 ^ s * t) : ℕ) : ℤ) ≡
      ((m * (4 * 5 ^ (s - 1) * (v * t)) : ℕ) : ℤ) [ZMOD (4 * 5 ^ (n - 1) : ℕ)] :=
    Int.natCast_modEq_iff.mpr ((dlog5Pow_one_add_five_pow_lin s n v t hs hsn h2s hv).mul_left m)
  refine (eZ_modEq (by positivity) (by simpa [Nat.cast_mul] using hd)).trans ?_
  have hc : 4 * 5 ^ (n - 1) = 5 ^ (n - s) * (4 * 5 ^ (s - 1)) := by
    rw [show n - 1 = (n - s) + (s - 1) by omega, pow_add]; ring
  rw [hc, show (m : ℤ) * (4 * 5 ^ (s - 1) * ((v : ℤ) * t)) =
    ((4 * 5 ^ (s - 1) : ℕ) : ℤ) * ((m : ℤ) * v * t) by push_cast; ring]
  exact eZ_div_mul _ _ (by positivity) _

/-- Character orthogonality for `chi5Pow` over `unitMod5Pow M` (`M ≥ 1`). -/
theorem chi5Pow_char_orthog (M m₁ m₂ : ℕ) (hM : 1 ≤ M)
    (hm₁ : m₁ < 4 * 5 ^ (M - 1)) (hm₂ : m₂ < 4 * 5 ^ (M - 1)) :
    ∑ w ∈ unitMod5Pow M, starRingEnd ℂ (chi5Pow M m₁ w) * chi5Pow M m₂ w =
      if m₁ = m₂ then ((4 * 5 ^ (M - 1) : ℕ) : ℂ) else 0 := by
  set q := 4 * 5 ^ (M - 1)
  have hq_pos : 0 < (q : ℤ) := by positivity
  rw [Finset.sum_congr rfl fun w _ => by unfold chi5Pow; rw [mul_comm, eZ_mul_conj, ← sub_mul]]
  have hbij : ∑ w ∈ unitMod5Pow M, eZ q (((m₂ : ℤ) - m₁) * dlog5Pow M w) =
      ∑ j ∈ Finset.range q, eZ q (((m₂ : ℤ) - m₁) * j) :=
    Finset.sum_nbij (dlog5Pow M)
      (fun w hw => Finset.mem_range.mpr (dlog5Pow_lt hM (mem_unitMod5Pow_iff.mp hw).2))
      (fun w₁ hw₁ w₂ hw₂ heq => by
        have h1 := mem_unitMod5Pow_iff.mp hw₁; have h2 := mem_unitMod5Pow_iff.mp hw₂
        have hc : w₁ ≡ w₂ [MOD 5 ^ M] := (two_pow_dlog5Pow hM h1.2).symm.trans (heq ▸ two_pow_dlog5Pow hM h2.2)
        simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using hc)
      (fun j hj => by
        rw [Finset.mem_coe, Finset.mem_range] at hj
        have hnd := ndvd5_mod hM (fun h => by have := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h; omega : ¬ (5 ∣ 2 ^ j))
        have hdl : dlog5Pow M (2 ^ j % 5 ^ M) ≡ j [MOD q] := dlog5Pow_eq_of_pow_modEq hM hnd (Nat.mod_modEq _ _).symm
        refine ⟨2 ^ j % 5 ^ M, Finset.mem_coe.mpr (mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), hnd⟩), ?_⟩
        change dlog5Pow M (2 ^ j % 5 ^ M) % q = j % q at hdl
        rwa [Nat.mod_eq_of_lt (dlog5Pow_lt hM hnd), Nat.mod_eq_of_lt hj] at hdl)
      (fun _ _ => rfl)
  rw [hbij, eZ_geom_sum (by positivity)]
  have hiff : (q : ℤ) ∣ (m₂ : ℤ) - m₁ ↔ m₁ = m₂ :=
    ⟨fun ⟨k, hk⟩ => by
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk; omega, fun h => by subst h; simp⟩
  by_cases he : m₁ = m₂
  · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]
  · rw [ite_eq_right (mt hiff.mp he), ite_eq_right he]

/-- Point orthogonality for `chi5Pow` over all `4 * 5^(M - 1)` modes (`M ≥ 1`). -/
theorem chi5Pow_point_orthog (M w₁ w₂ : ℕ) (hM : 1 ≤ M)
    (hw₁ : w₁ ∈ unitMod5Pow M) (hw₂ : w₂ ∈ unitMod5Pow M) :
    ∑ m ∈ Finset.range (4 * 5 ^ (M - 1)), chi5Pow M m w₁ * starRingEnd ℂ (chi5Pow M m w₂) =
      if w₁ = w₂ then ((4 * 5 ^ (M - 1) : ℕ) : ℂ) else 0 := by
  set q := 4 * 5 ^ (M - 1)
  have hq_pos : 0 < (q : ℤ) := by positivity
  have h1 := mem_unitMod5Pow_iff.mp hw₁; have h2 := mem_unitMod5Pow_iff.mp hw₂
  have hd1 := dlog5Pow_lt hM h1.2; have hd2 := dlog5Pow_lt hM h2.2
  have hsub : ∀ m ∈ Finset.range q,
      chi5Pow M m w₁ * starRingEnd ℂ (chi5Pow M m w₂) =
      eZ q (((dlog5Pow M w₁ : ℤ) - dlog5Pow M w₂) * m) := fun m _ => by
    unfold chi5Pow; rw [eZ_mul_conj]; congr 1; ring
  rw [Finset.sum_congr rfl hsub, eZ_geom_sum (by positivity)]
  have hiff : (q : ℤ) ∣ (dlog5Pow M w₁ : ℤ) - dlog5Pow M w₂ ↔ w₁ = w₂ :=
    ⟨fun ⟨k, hk⟩ => by
      have hk0 : k = 0 := by nlinarith [show (dlog5Pow M w₁ : ℤ) < q by exact_mod_cast hd1,
        show (dlog5Pow M w₂ : ℤ) < q by exact_mod_cast hd2]
      have hdeq : dlog5Pow M w₁ = dlog5Pow M w₂ := by rw [hk0, mul_zero] at hk; omega
      have hc : w₁ ≡ w₂ [MOD 5 ^ M] := (two_pow_dlog5Pow hM h1.2).symm.trans (hdeq ▸ two_pow_dlog5Pow hM h2.2)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using hc,
     fun h => by subst h; simp⟩
  by_cases he : w₁ = w₂
  · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]
  · rw [ite_eq_right (mt hiff.mp he), ite_eq_right he]

/-- Primitive-mode orthogonality for `chi5Pow` over `primModes5Pow M` (`M ≥ 2`). -/
theorem chi5Pow_prim_orthog (M w₁ w₂ : ℕ) (hM : 2 ≤ M)
    (hw₁ : w₁ ∈ unitMod5Pow M) (hw₂ : w₂ ∈ unitMod5Pow M) :
    ∑ m ∈ primModes5Pow M, chi5Pow M m w₁ * starRingEnd ℂ (chi5Pow M m w₂) =
      (if w₁ = w₂ then ((4 * 5 ^ (M - 1) : ℕ) : ℂ) else 0) -
      (if w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1) then ((4 * 5 ^ (M - 2) : ℕ) : ℂ) else 0) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range (4 * 5 ^ (M - 1)))
    (p := fun m => ¬ (5 ∣ m)) (f := fun m => chi5Pow M m w₁ * starRingEnd ℂ (chi5Pow M m w₂))
  have hpow : 4 * 5 ^ (M - 1) = 5 * (4 * 5 ^ (M - 2)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, pow_succ]; ring
  have h1 := mem_unitMod5Pow_iff.mp hw₁; have h2 := mem_unitMod5Pow_iff.mp hw₂
  have himp : ∑ m ∈ (Finset.range (4 * 5 ^ (M - 1))).filter (fun m => ¬¬ (5 ∣ m)),
      chi5Pow M m w₁ * starRingEnd ℂ (chi5Pow M m w₂) =
      if w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1) then ((4 * 5 ^ (M - 2) : ℕ) : ℂ) else 0 := by
    have hc : ∀ k w, ¬ (5 ∣ w) → chi5Pow M (5 * k) w = chi5Pow (M - 1) k (w % 5 ^ (M - 1)) := fun k w hw => by
      have h := chi5Pow_lift_mul_five (M - 1) k w (by omega) hw; rw [show M - 1 + 1 = M by omega] at h
      exact h.trans (chi5Pow_mod_eq (by omega) hw (Nat.mod_modEq _ _).symm)
    have hnb : ∑ k ∈ Finset.range (4 * 5 ^ (M - 2)),
        chi5Pow (M - 1) k (w₁ % 5 ^ (M - 1)) * starRingEnd ℂ (chi5Pow (M - 1) k (w₂ % 5 ^ (M - 1))) =
      ∑ m ∈ (Finset.range (4 * 5 ^ (M - 1))).filter (fun m => ¬¬ (5 ∣ m)),
        chi5Pow M m w₁ * starRingEnd ℂ (chi5Pow M m w₂) := by
      refine Finset.sum_nbij (5 * ·)
        (fun k hk => by
          have hk' : k < 4 * 5 ^ (M - 2) := Finset.mem_range.mp hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith [hpow]), not_not.mpr (dvd_mul_right _ _)⟩)
        (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 5) h)
        (fun m hm => by
          have hm' : m < 4 * 5 ^ (M - 1) ∧ 5 ∣ m := by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, not_not] at hm; exact hm
          obtain ⟨k, rfl⟩ := hm'.2
          refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
          have : 5 * k < 5 * (4 * 5 ^ (M - 2)) := hpow ▸ hm'.1
          omega)
        (fun k _ => by rw [hc k w₁ h1.2, hc k w₂ h2.2])
    have hpt := chi5Pow_point_orthog (M - 1) (w₁ % 5 ^ (M - 1)) (w₂ % 5 ^ (M - 1)) (by omega)
      (mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd5_mod (by omega) h1.2⟩)
      (mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd5_mod (by omega) h2.2⟩)
    rw [show M - 1 - 1 = M - 2 by omega] at hpt
    rw [← hnb, hpt]
  unfold primModes5Pow
  rw [chi5Pow_point_orthog M w₁ w₂ (by omega) hw₁ hw₂, himp] at hsplit
  exact eq_sub_of_add_eq hsplit

/-! ## Section 3: 5-Adic Coupling Kernels, Covariance, and Critical Point -/

/-- Primitive inter-level 5-adic Syracuse coupling kernel `G_{M, c}^{(5)}(m', m)`. -/
noncomputable def syracuseCouplingG5 (M : ℕ) (c : ℤ) (m' m : ℕ) : ℂ :=
  (1 / ((4 * 5 ^ (M - 1) : ℕ) : ℂ)) *
    ∑ w ∈ unitMod5Pow M, chi5Pow M m w *
      starRingEnd ℂ (chi5Pow (M + 1) m' ((5 * (w : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat)

/-- General `k`-step 5-adic Syracuse coupling kernel `K_{M, C}^{(5, k)}(m', m)`. -/
noncomputable def syracuseKStepKernel5 (M k : ℕ) (C : ℤ) (m' m : ℕ) : ℂ :=
  (1 / ((4 * 5 ^ (M - 1) : ℕ) : ℂ)) *
    ∑ w ∈ unitMod5Pow M, chi5Pow M m w *
      starRingEnd ℂ (chi5Pow (M + k) m' ((5 ^ k * (w : ℤ) + C).emod (5 ^ (M + k) : ℤ)).toNat)

lemma syracuseCouplingG5_eq_kStep_one (M : ℕ) (c : ℤ) (m' m : ℕ) :
    syracuseCouplingG5 M c m' m = syracuseKStepKernel5 M 1 c m' m := by
  simp [syracuseCouplingG5, syracuseKStepKernel5]

/-- Exact `C`-scaling covariance for the 5-adic `k`-step kernel (`∀ 5 ∤ C`). -/
theorem syracuseKStepKernel5_c_covariance
    (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (C : ℤ) (hC : ¬ ((5 : ℤ) ∣ C)) (m' m : ℕ) :
    syracuseKStepKernel5 M k C m' m =
      chi5Pow M m (C.emod (5 ^ M : ℤ)).toNat *
        starRingEnd ℂ (chi5Pow (M + k) m' (C.emod (5 ^ (M + k) : ℤ)).toNat) *
        syracuseKStepKernel5 M k 1 m' m := by
  set cM := (C.emod (5 ^ M : ℤ)).toNat; set cMk := (C.emod (5 ^ (M + k) : ℤ)).toNat
  have hcM : ¬ (5 ∣ cM) := ndvd5_emod_toNat (n := M) hM C hC
  have hcMk : ¬ (5 ∣ cMk) := ndvd5_emod_toNat (n := M + k) (by omega) C hC
  obtain ⟨v, hv⟩ := exists_inv5 (a := cM) (n := M) hcM
  unfold syracuseKStepKernel5
  rw [← mul_assoc, mul_comm (chi5Pow M m cM * starRingEnd ℂ (chi5Pow (M + k) m' cMk)), mul_assoc]
  refine congrArg ((1 / ((4 * 5 ^ (M - 1) : ℕ) : ℂ)) * ·) ?_
  rw [Finset.mul_sum]; symm
  refine Finset.sum_nbij (fun u => (cM * u) % 5 ^ M)
    (fun u hu => mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd5_mod hM (ndvd5_mul hcM (mem_unitMod5Pow_iff.mp hu).2)⟩)
    (fun u₁ hu₁ u₂ hu₂ heq => by
      have h1 := mem_unitMod5Pow_iff.mp hu₁; have h2 := mem_unitMod5Pow_iff.mp hu₂
      have hc : u₁ ≡ u₂ [MOD 5 ^ M] := Nat.ModEq.cancel_left_of_coprime (cop5pow hcM).symm heq
      simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using hc)
    (fun w hw => by
      have hwm := mem_unitMod5Pow_iff.mp hw
      have hc : cM * ((v * w) % 5 ^ M) ≡ w [MOD 5 ^ M] :=
        ((Nat.mod_modEq _ _).mul_left cM).trans (by rw [← mul_assoc]; simpa using hv.mul_right w)
      exact ⟨(v * w) % 5 ^ M, Finset.mem_coe.mpr (mem_unitMod5Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity),
        ndvd5_mod hM (ndvd5_mul (inv_ndvd5 hM hv) hwm.2)⟩),
        by simpa [Nat.ModEq, Nat.mod_eq_of_lt hwm.1] using hc⟩)
    (fun u hu => by
      have hu5 := (mem_unitMod5Pow_iff.mp hu).2; have h5ku := ndvd5_5k_add1 (u := u) hk
      have h1 : ((((cM * u) % 5 ^ M : ℕ) : ℤ)) ≡ C * u [ZMOD (5 ^ M : ℤ)] :=
        (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)).trans ((emod5_toNat_modEq M C).mul_right u)
      have h2a : (5 : ℤ) ^ k * (((cM * u) % 5 ^ M : ℕ) : ℤ) ≡ (5 : ℤ) ^ k * (C * u) [ZMOD (5 ^ (M + k) : ℤ)] := by
        have hm := Int.modEq_iff_dvd.mp h1
        have hp : (5 : ℤ) ^ k * (5 : ℤ) ^ M = (5 : ℤ) ^ (M + k) := by rw [← pow_add]; congr 1; omega
        rw [Int.modEq_iff_dvd, ← hp]
        exact by convert mul_dvd_mul_left ((5 : ℤ) ^ k) hm using 1; ring
      have h2 : (5 : ℤ) ^ k * (((cM * u) % 5 ^ M : ℕ) : ℤ) + C ≡ (cMk : ℤ) * ((5 ^ k * u + 1 : ℕ) : ℤ) [ZMOD (5 ^ (M + k) : ℤ)] :=
        (h2a.add_right C).trans (by
          rw [show (5 : ℤ) ^ k * (C * u) + C = C * ((5 ^ k * u + 1 : ℕ) : ℤ) by push_cast; ring]
          exact (emod5_toNat_modEq (M + k) C).symm.mul_right _)
      have harg : ((5 ^ k * (((cM * u) % 5 ^ M : ℕ) : ℤ) + C).emod (5 ^ (M + k) : ℤ)).toNat =
          (cMk * (5 ^ k * u + 1)) % 5 ^ (M + k) := by
        have he : (5 ^ k * (((cM * u) % 5 ^ M : ℕ) : ℤ) + C).emod (5 ^ (M + k) : ℤ) =
            ((cMk * (5 ^ k * u + 1) : ℕ) : ℤ).emod (5 ^ (M + k) : ℤ) := h2
        rw [he]; exact nat_emod5_toNat _ _
      have harg1 : ((5 ^ k * (u : ℤ) + 1).emod (5 ^ (M + k) : ℤ)).toNat = (5 ^ k * u + 1) % 5 ^ (M + k) := by
        have : (5 ^ k * (u : ℤ) + 1) = ((5 ^ k * u + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [this]; exact nat_emod5_toNat _ _
      have hcu : chi5Pow M m ((cM * u) % 5 ^ M) = chi5Pow M m cM * chi5Pow M m u := by
        rw [chi5Pow_mod_eq hM (ndvd5_mod hM (ndvd5_mul hcM hu5)) (Nat.mod_modEq _ _), chi5Pow_mul hM hcM hu5]
      have harg_c := chi5Pow_mod_eq (M := M + k) (m := m') (by omega : 1 ≤ M + k)
        (ndvd5_mod (by omega : 1 ≤ M + k) (ndvd5_mul hcMk h5ku)) (Nat.mod_modEq (cMk * (5 ^ k * u + 1)) (5 ^ (M + k)))
      have harg_m := chi5Pow_mul (M := M + k) (m := m') (by omega : 1 ≤ M + k) hcMk h5ku
      have harg_1 := chi5Pow_mod_eq (M := M + k) (m := m') (by omega : 1 ≤ M + k)
        (ndvd5_mod (by omega : 1 ≤ M + k) h5ku) (Nat.mod_modEq (5 ^ k * u + 1) (5 ^ (M + k)))
      rw [hcu, harg, harg_c, harg_m, harg1, harg_1, map_mul]
      ring)

/-- Existence and uniqueness of the 5-adic Postnikov critical point `w₀ ∈ unitMod5Pow M`. -/
theorem postnikov_critical_point5_exists_unique
    (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (m m' : ℕ) (hm : ¬ (5 ∣ m)) (hm' : ¬ (5 ∣ m')) :
    ∃! w₀, w₀ ∈ unitMod5Pow M ∧
      (w₀ : ℤ) * ((m' : ℤ) - (5 : ℤ) ^ k * (m : ℤ)) ≡ (m : ℤ) [ZMOD (5 ^ M : ℤ)] := by
  set a : ℤ := (m' : ℤ) - (5 : ℤ) ^ k * (m : ℤ)
  have ha : ¬ ((5 : ℤ) ∣ a) := fun hd => hm' <| Int.natCast_dvd_natCast.mp <| by
    rw [show (m' : ℤ) = a + (5 : ℤ) ^ k * m by dsimp [a]; ring]
    exact dvd_add hd (dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _)
  set aN := (a.emod (5 ^ M : ℤ)).toNat; have haN := ndvd5_emod_toNat hM a ha
  obtain ⟨v, hv⟩ := exists_inv5 (a := aN) (n := M) haN
  set w₀ := (m * v) % 5 ^ M
  have hw₀_mem : w₀ ∈ unitMod5Pow M := mem_unitMod5Pow_iff.mpr
    ⟨Nat.mod_lt _ (by positivity), ndvd5_mod hM (ndvd5_mul hm (inv_ndvd5 hM hv))⟩
  have hw₀_eq : (w₀ : ℤ) * a ≡ (m : ℤ) [ZMOD (5 ^ M : ℤ)] := by
    have hmv : (w₀ : ℤ) ≡ (m : ℤ) * v [ZMOD (5 ^ M : ℤ)] := Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
    have hav : (aN : ℤ) * v ≡ 1 [ZMOD (5 ^ M : ℤ)] := Int.natCast_modEq_iff.mpr hv
    calc (w₀ : ℤ) * a ≡ ((m : ℤ) * v) * aN [ZMOD (5 ^ M : ℤ)] := hmv.mul (emod5_toNat_modEq M a).symm
      _ = (m : ℤ) * ((aN : ℤ) * v) := by ring
      _ ≡ (m : ℤ) * 1 [ZMOD (5 ^ M : ℤ)] := hav.mul_left _
      _ = _ := mul_one _
  refine ⟨w₀, ⟨hw₀_mem, hw₀_eq⟩, fun w ⟨hw_mem, hw_eq⟩ => ?_⟩
  have h1 := mem_unitMod5Pow_iff.mp hw_mem; have h2 := mem_unitMod5Pow_iff.mp hw₀_mem
  have hcop : IsCoprime ((5 : ℤ) ^ M) a := IsCoprime.pow_left <| by
    have hnat : Nat.Coprime (Int.natAbs 5) (Int.natAbs (aN : ℤ)) := by
      simpa using Nat.coprime_comm.mp ((nat_coprime_five_iff aN).mpr haN)
    obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_nat_coprime.mpr hnat
    obtain ⟨t, ht⟩ : (5 : ℤ) ∣ a - aN := Int.modEq_iff_dvd.mp ((emod5_toNat_modEq M a).of_dvd (int_pow5_dvd hM))
    refine ⟨x - y * t, y, ?_⟩
    linear_combination hxy + y * ht
  have hdvd : (5 : ℤ) ^ M ∣ (w₀ : ℤ) - w :=
    hcop.dvd_of_dvd_mul_right (by simpa [sub_mul] using Int.modEq_iff_dvd.mp (hw_eq.sub hw₀_eq))
  have hmod : (w : ℤ) % (5 ^ M : ℤ) = (w₀ : ℤ) % (5 ^ M : ℤ) := Int.modEq_iff_dvd.mpr hdvd
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h1.1), Int.emod_eq_of_lt (by omega) (by exact_mod_cast h2.1)] at hmod
  exact_mod_cast hmod

end CollatzAnalytic
