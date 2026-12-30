import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Syracuse Primitive Character Theory and Coupling Covariance Base

Elementary multiplicative character theory on `(ℤ / 3^M ℤ)ˣ` via primitive root `2`,
primitive Syracuse coupling kernels `syracuseCouplingG M c m' m` and
`syracuseKStepKernel M k C m' m`, and unconditional proofs of:
1. `ord_{3^M}(2) = 2 * 3^(M - 1)` (`M ≥ 1`), `dlog3Pow`, lift compatibility, and `chi3Pow`.
2. Exact `c`/`C`-scaling covariance (`3 ∤ c, C`).
3. Exact 3-adic Postnikov stationary-phase formula (`M ≥ 2`, `k ≥ 1`).
4. Complex Hadamard flatness, column isometry `G_M^* G_M = 3 * I`, unit row `ℓ²`-norm,
   and `k`-step flatness and covariance.

Pure Mathlib base module for Wave 123 (`SB #752`, Milestone B1). Makes no claim
that the Collatz conjecture or Wall 3 (`Q1`) is closed.
-/

namespace CollatzAnalytic

open Finset Complex
open scoped BigOperators

/-! ## Section 1: Unit Groups, Primitive Modes, and Lifting-the-Exponent -/

/-- Cardinality of `(ℤ / 3^M ℤ)ˣ`: `2 * 3^(M - 1)`. -/
def phi3Pow (M : ℕ) : ℕ := 2 * 3 ^ (M - 1)
/-- Units modulo `3^M` represented in `[0, 3^M)`. -/
def unitMod3Pow (M : ℕ) : Finset ℕ := (Finset.range (3 ^ M)).filter (fun w => Nat.Coprime w 3)
/-- Primitive character indices modulo `2 * 3^(M - 1)` (not divisible by `3`). -/
def primModes3Pow (M : ℕ) : Finset ℕ := (Finset.range (2 * 3 ^ (M - 1))).filter (fun m => ¬ (3 ∣ m))
/-- LTE cofactor `u_r = (4^(3^r) - 1) / 3^(r + 1)`. -/
def uCoeff (r : ℕ) : ℕ := (4 ^ (3 ^ r) - 1) / 3 ^ (r + 1)

private lemma nat_coprime_three_iff (w : ℕ) : Nat.Coprime w 3 ↔ ¬ (3 ∣ w) := by
  rw [Nat.coprime_comm]; exact Nat.Prime.coprime_iff_not_dvd Nat.prime_three
lemma mem_unitMod3Pow_iff {M w : ℕ} : w ∈ unitMod3Pow M ↔ w < 3 ^ M ∧ ¬ (3 ∣ w) := by
  simp [unitMod3Pow, nat_coprime_three_iff]
lemma mem_primModes3Pow_iff {M m : ℕ} : m ∈ primModes3Pow M ↔ m < 2 * 3 ^ (M - 1) ∧ ¬ (3 ∣ m) := by
  simp [primModes3Pow]

lemma modEq_mul_left_cancel {a b x y : ℕ} (ha : 0 < a) (h : a * x ≡ a * y [MOD a * b]) :
    x ≡ y [MOD b] := by
  change (a * x) % (a * b) = (a * y) % (a * b) at h
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  exact Nat.eq_of_mul_eq_mul_left ha h
lemma modEq_add_dvd {a d m : ℕ} (h : m ∣ d) : a + d ≡ a [MOD m] :=
  ((Nat.modEq_iff_dvd' (Nat.le_add_right a d)).mpr (by rwa [Nat.add_sub_cancel_left])).symm
lemma modEq_of_eq_add_mul {a b k m : ℕ} (h : a = b + m * k) : a ≡ b [MOD m] :=
  h ▸ modEq_add_dvd (dvd_mul_right m k)
private lemma ndvd3_of_modEq {n a b : ℕ} (hn : 1 ≤ n) (ha : ¬ (3 ∣ a)) (h : a ≡ b [MOD 3 ^ n]) : ¬ (3 ∣ b) :=
  fun hb => by have : a % 3 = b % 3 := h.of_dvd (dvd_pow_self 3 (by omega)); omega
lemma ndvd3_mod {n a : ℕ} (hn : 1 ≤ n) (ha : ¬ (3 ∣ a)) : ¬ (3 ∣ a % 3 ^ n) :=
  ndvd3_of_modEq hn ha (Nat.mod_modEq a (3 ^ n)).symm
lemma ndvd3_mul {a b : ℕ} (ha : ¬ (3 ∣ a)) (hb : ¬ (3 ∣ b)) : ¬ (3 ∣ a * b) :=
  fun h => (Nat.prime_three.dvd_mul.mp h).elim ha hb
lemma ndvd3_one_add {s t : ℕ} (hs : 1 ≤ s) : ¬ (3 ∣ 1 + 3 ^ s * t) := by
  have : 3 ∣ 3 ^ s * t := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _; omega
lemma ndvd3_3k_add1 {k u : ℕ} (hk : 1 ≤ k) : ¬ (3 ∣ 3 ^ k * u + 1) := by
  have : 3 ∣ 3 ^ k * u := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _; omega
lemma cop3pow {a n : ℕ} (ha : ¬ (3 ∣ a)) : Nat.Coprime a (3 ^ n) :=
  ((nat_coprime_three_iff a).mpr ha).pow_right n
lemma pow3_sub {a b : ℕ} (h : b ≤ a) : 3 ^ b * 3 ^ (a - b) = 3 ^ a := by
  rw [← pow_add]; congr 1; omega
lemma int_pow3_dvd {a b : ℕ} (h : a ≤ b) : (3 : ℤ) ^ a ∣ (3 : ℤ) ^ b := by
  exact_mod_cast Nat.pow_dvd_pow 3 h
private lemma one_lt_pow3 {s : ℕ} (hs : 1 ≤ s) : 1 < 3 ^ s :=
  lt_of_lt_of_le (by norm_num : 1 < 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) hs)
lemma nat_emod_toNat (n a : ℕ) : ((a : ℤ).emod (3 ^ n : ℤ)).toNat = a % 3 ^ n := by
  change ((a : ℤ) % ((3 ^ n : ℕ) : ℤ)).toNat = _; rw [← Int.natCast_emod, Int.toNat_natCast]
lemma emod_toNat_modEq (n : ℕ) (z : ℤ) : ((z.emod (3 ^ n : ℤ)).toNat : ℤ) ≡ z [ZMOD (3 ^ n : ℤ)] := by
  have hnn : 0 ≤ z.emod (3 ^ n : ℤ) := Int.emod_nonneg z (by positivity)
  rw [Int.ModEq, Int.toNat_of_nonneg hnn]
  exact Int.emod_emod z (3 ^ n : ℤ)
lemma ndvd3_emod_toNat {n : ℕ} (hn : 1 ≤ n) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) :
    ¬ (3 ∣ (c.emod (3 ^ n : ℤ)).toNat) := fun hd => hc <| by
  have hnn : 0 ≤ c.emod (3 ^ n : ℤ) := Int.emod_nonneg c (by positivity)
  have hz : (3 : ℤ) ∣ c.emod (3 ^ n : ℤ) := by
    rw [← Int.toNat_of_nonneg hnn]; exact Int.natCast_dvd_natCast.mpr hd
  rw [← Int.emod_add_mul_ediv c (3 ^ n : ℤ)]
  exact dvd_add hz (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)
lemma exists_inv3 {a n : ℕ} (ha : ¬ (3 ∣ a)) : ∃ v, a * v ≡ 1 [MOD 3 ^ n] := by
  refine ⟨(a : ZMod (3 ^ n))⁻¹.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast; simp [ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime a (3 ^ n)).mpr (cop3pow ha))]
lemma inv_ndvd3 {a v n : ℕ} (hn : 1 ≤ n) (hv : a * v ≡ 1 [MOD 3 ^ n]) : ¬ (3 ∣ v) := fun hd => by
  have h : a * v % 3 = 1 % 3 := hv.of_dvd (dvd_pow_self 3 (by omega))
  have : 3 ∣ a * v := dvd_mul_of_dvd_right hd _; omega
lemma mul_pos_modEq1 {a b s : ℕ} (hs : 1 ≤ s) (h : a * b ≡ 1 [MOD 3 ^ s]) : 1 ≤ a * b := by
  by_contra hc
  have h0 : a * b = 0 := by omega
  rw [h0, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (one_lt_pow3 hs)] at h
  exact Nat.zero_ne_one h
lemma isCoprime_inv3 {a v e : ℕ} (hv : a * v ≡ 1 [MOD 3 ^ e]) : IsCoprime (v : ℤ) (3 ^ e : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr <| by
    cases e with | zero => simp | succ r => exact cop3pow (inv_ndvd3 (by omega) hv)

private lemma card_filter_ndvd3 (q : ℕ) : ((Finset.range (3 * q)).filter (fun x => ¬ (3 ∣ x))).card = 2 * q := by
  have hp := Finset.card_filter_add_card_filter_not (s := Finset.range (3 * q)) (p := (3 ∣ ·))
  have hd : ((Finset.range (3 * q)).filter (fun x => 3 ∣ x)).card = q := by
    have : (Finset.range (3 * q)).filter (fun x => 3 ∣ x) = (Finset.range q).image (3 * ·) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨fun ⟨hx, k, h⟩ => ⟨k, by omega, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨by omega, k, h.symm⟩⟩
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  rw [Finset.card_range, hd] at hp; omega

/-- For `M ≥ 1`, `unitMod3Pow M` has cardinality `2 * 3^(M - 1)`. -/
theorem card_unitMod3Pow (M : ℕ) (hM : 1 ≤ M) : (unitMod3Pow M).card = 2 * 3 ^ (M - 1) := by
  have hpow : 3 ^ M = 3 * 3 ^ (M - 1) := by cases M with | zero => omega | succ k => simp [pow_succ, mul_comm]
  unfold unitMod3Pow; simp_rw [nat_coprime_three_iff]; rw [hpow]; exact card_filter_ndvd3 _

/-- For `M ≥ 2`, `primModes3Pow M` has cardinality `4 * 3^(M - 2)`. -/
theorem card_primModes3Pow (M : ℕ) (hM : 2 ≤ M) : (primModes3Pow M).card = 4 * 3 ^ (M - 2) := by
  have hpow : 2 * 3 ^ (M - 1) = 3 * (2 * 3 ^ (M - 2)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, pow_succ]; ring
  unfold primModes3Pow; rw [hpow, card_filter_ndvd3]; ring

private lemma cube_1add3 (r u : ℕ) :
    (1 + 3 ^ (r + 1) * u) ^ 3 = 1 + 3 ^ (r + 2) * (u + 3 ^ (r + 1) * u ^ 2 + 3 ^ (2 * r + 1) * u ^ 3) := by
  have e1 : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by rw [pow_succ]; ring
  have e3 : 3 ^ (r + 2) * 3 ^ (2 * r + 1) = 3 ^ (r + 1) * 3 ^ (r + 1) * 3 ^ (r + 1) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  calc (1 + 3 ^ (r + 1) * u) ^ 3
      = 1 + (3 * 3 ^ (r + 1)) * u + (3 * 3 ^ (r + 1)) * 3 ^ (r + 1) * u ^ 2
        + (3 ^ (r + 1) * 3 ^ (r + 1) * 3 ^ (r + 1)) * u ^ 3 := by ring
    _ = 1 + 3 ^ (r + 2) * u + 3 ^ (r + 2) * 3 ^ (r + 1) * u ^ 2
        + 3 ^ (r + 2) * 3 ^ (2 * r + 1) * u ^ 3 := by rw [← e1, ← e3]
    _ = _ := by ring

/-- Lifting-the-exponent formula for `4^(3^r)`. -/
theorem four_pow_three_pow_eq (r : ℕ) : 4 ^ (3 ^ r) = 1 + 3 ^ (r + 1) * uCoeff r ∧ uCoeff r % 3 = 1 := by
  induction r with
  | zero => unfold uCoeff; norm_num
  | succ r ih =>
    have hpow : 4 ^ (3 ^ (r + 1)) = 1 + 3 ^ (r + 2) *
        (uCoeff r + 3 ^ (r + 1) * (uCoeff r) ^ 2 + 3 ^ (2 * r + 1) * (uCoeff r) ^ 3) := by
      have h3 : 4 ^ (3 ^ (r + 1)) = (4 ^ (3 ^ r)) ^ 3 := by rw [pow_succ 3 r, pow_mul]
      rw [h3, ih.1, cube_1add3]
    have hu' : uCoeff (r + 1) = uCoeff r + 3 ^ (r + 1) * (uCoeff r) ^ 2 + 3 ^ (2 * r + 1) * (uCoeff r) ^ 3 := by
      unfold uCoeff; rw [show r + 1 + 1 = r + 2 by omega, hpow, Nat.add_sub_cancel_left]
      exact Nat.mul_div_cancel_left _ (by positivity)
    refine ⟨by rw [hu', show r + 1 + 1 = r + 2 by omega]; exact hpow, ?_⟩
    rw [hu']
    have : 3 ∣ 3 ^ (r + 1) * (uCoeff r) ^ 2 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    have : 3 ∣ 3 ^ (2 * r + 1) * (uCoeff r) ^ 3 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    omega

lemma uCoeff_succ_eq (r : ℕ) :
    uCoeff (r + 1) = uCoeff r + 3 ^ (r + 1) * (uCoeff r) ^ 2 + 3 ^ (2 * r + 1) * (uCoeff r) ^ 3 := by
  have h1 := (four_pow_three_pow_eq (r + 1)).1
  rw [pow_succ, pow_mul, (four_pow_three_pow_eq r).1, cube_1add3, show r + 1 + 1 = r + 2 by omega] at h1
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ (r + 2)) (Nat.add_left_cancel h1).symm

lemma uCoeff_congr_add (r d : ℕ) : uCoeff (r + d) ≡ uCoeff r [MOD 3 ^ (r + 1)] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    refine Nat.ModEq.trans ?_ ih
    rw [show r + (d + 1) = (r + d) + 1 by omega, uCoeff_succ_eq, add_assoc]
    exact modEq_add_dvd (dvd_add (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _)
      (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _))

lemma uCoeff_succ_mod_ge1 (r : ℕ) (hr : 1 ≤ r) : uCoeff (r + 1) ≡ uCoeff r + 3 ^ (r + 1) [MOD 3 ^ (r + 2)] := by
  rw [uCoeff_succ_eq]
  have hmod := (four_pow_three_pow_eq r).2
  have hge : 1 ≤ (uCoeff r) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hsq : (uCoeff r) ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hmod]
  obtain ⟨t, ht⟩ : 3 ∣ (uCoeff r) ^ 2 - 1 := by omega
  rw [show 3 ^ (r + 1) * (uCoeff r) ^ 2 = 3 ^ (r + 1) + 3 ^ (r + 2) * t by
        rw [show (uCoeff r) ^ 2 = 1 + 3 * t by omega, pow_succ]; ring,
    show uCoeff r + (3 ^ (r + 1) + 3 ^ (r + 2) * t) + 3 ^ (2 * r + 1) * (uCoeff r) ^ 3 =
        (uCoeff r + 3 ^ (r + 1)) + (3 ^ (r + 2) * t + 3 ^ (2 * r + 1) * (uCoeff r) ^ 3) by ring]
  exact modEq_add_dvd (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _))

private lemma one_add_pow_lin (s n a q : ℕ) (h2s : n ≤ 2 * s) :
    (1 + 3 ^ s * a) ^ q ≡ 1 + 3 ^ s * (a * q) [MOD 3 ^ n] := by
  induction q with
  | zero => simp [Nat.ModEq]
  | succ q ih =>
    have hmul : (1 + 3 ^ s * a) ^ (q + 1) ≡ (1 + 3 ^ s * (a * q)) * (1 + 3 ^ s * a) [MOD 3 ^ n] :=
      pow_succ (1 + 3 ^ s * a) q ▸ ih.mul_right (1 + 3 ^ s * a)
    refine hmul.trans ?_
    rw [show (1 + 3 ^ s * (a * q)) * (1 + 3 ^ s * a) = 1 + 3 ^ s * (a * (q + 1)) + 3 ^ (2 * s) * (a ^ 2 * q) by
      rw [show 3 ^ (2 * s) = 3 ^ s * 3 ^ s by rw [← pow_add]; congr 1; omega]; ring]
    exact modEq_add_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 h2s) _)

lemma one_add_pow_quad (r a q : ℕ) (hr : 1 ≤ r) :
    (1 + 3 ^ r * a) ^ q ≡
      1 + 3 ^ r * (a * q) + 3 ^ (2 * r) * (a ^ 2 * (q * (q - 1) / 2)) [MOD 3 ^ (2 * r + 1)] := by
  induction q with
  | zero => simp [Nat.ModEq]
  | succ q ih =>
    have hmul : (1 + 3 ^ r * a) ^ (q + 1) ≡
        (1 + 3 ^ r * (a * q) + 3 ^ (2 * r) * (a ^ 2 * (q * (q - 1) / 2))) * (1 + 3 ^ r * a) [MOD 3 ^ (2 * r + 1)] :=
      pow_succ (1 + 3 ^ r * a) q ▸ ih.mul_right (1 + 3 ^ r * a)
    have htri : (q + 1) * q / 2 = q * (q - 1) / 2 + q := by
      have : (q + 1) * q = q * (q - 1) + 2 * q := by cases q with | zero => simp | succ k => simp; ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    refine hmul.trans ?_
    rw [Nat.add_sub_cancel, show (1 + 3 ^ r * (a * q) + 3 ^ (2 * r) * (a ^ 2 * (q * (q - 1) / 2))) * (1 + 3 ^ r * a) =
        (1 + 3 ^ r * (a * (q + 1)) + 3 ^ (2 * r) * (a ^ 2 * ((q + 1) * q / 2))) +
        3 ^ (3 * r) * (a ^ 3 * (q * (q - 1) / 2)) by
      rw [htri, show 3 ^ (3 * r) = 3 ^ (2 * r) * 3 ^ r by rw [← pow_add]; congr 1; omega,
        show 3 ^ (2 * r) = 3 ^ r * 3 ^ r by rw [← pow_add]; congr 1; omega]; ring]
    exact modEq_add_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _)

lemma two_pow_2mul3 (r q : ℕ) : 2 ^ (2 * 3 ^ r * q) = (1 + 3 ^ (r + 1) * uCoeff r) ^ q := by
  rw [show 2 ^ (2 * 3 ^ r * q) = (4 ^ (3 ^ r)) ^ q by rw [pow_mul, pow_mul]; norm_num, (four_pow_three_pow_eq r).1]

/-- Exact multiplicative order of `2` modulo `3^M`: `2 * 3^(M - 1)` for all `M ≥ 1`. -/
theorem order_two_mod_three_pow (M : ℕ) (hM : 1 ≤ M) (j : ℕ) :
    2 ^ j ≡ 1 [MOD 3 ^ M] ↔ 2 * 3 ^ (M - 1) ∣ j := by
  constructor
  · intro hj; induction M with
    | zero => omega
    | succ k ih => cases k with
      | zero =>
        simp only [Nat.add_sub_cancel, pow_zero, mul_one] at hj ⊢
        rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t, by omega⟩
        · exfalso; have h2 : 2 ^ (2 * t + 1) % 3 = 2 := by
            rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
          change 2 ^ (2 * t + 1) % 3 = 1 % 3 at hj; omega
      | succ k =>
        obtain ⟨q, rfl⟩ := ih (by omega) (hj.of_dvd (Nat.pow_dvd_pow 3 (by omega)))
        rw [two_pow_2mul3] at hj
        have hcong := (one_add_pow_lin (k + 1) (k + 2) (uCoeff k) q (by omega)).symm.trans hj
        have hd : 3 ^ (k + 2) ∣ 3 ^ (k + 1) * (uCoeff k * q) := by
          simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)).mp hcong.symm
        have h3 : 3 ∣ uCoeff k * q :=
          (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3 ^ (k + 1))).mp (by rwa [pow_succ] at hd)
        have hu := (four_pow_three_pow_eq k).2
        obtain ⟨q', rfl⟩ : 3 ∣ q := (Nat.prime_three.dvd_mul.mp h3).resolve_left (by omega)
        exact ⟨q', by simp only [Nat.add_sub_cancel, pow_succ]; ring⟩
  · rintro ⟨q, rfl⟩
    rw [two_pow_2mul3, show M - 1 + 1 = M by omega]
    exact ((modEq_add_dvd (dvd_mul_right (3 ^ M) (uCoeff (M - 1)))).pow q).trans (by simp [Nat.ModEq])

lemma two_pow_modEq_iff_order_dvd (M : ℕ) (hM : 1 ≤ M) (a b : ℕ) :
    2 ^ a ≡ 2 ^ b [MOD 3 ^ M] ↔ a ≡ b [MOD 2 * 3 ^ (M - 1)] := by
  have haux : ∀ x y, x ≤ y → (2 ^ x ≡ 2 ^ y [MOD 3 ^ M] ↔ x ≡ y [MOD 2 * 3 ^ (M - 1)]) := fun x y hxy => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have hcop : Nat.Coprime (3 ^ M) (2 ^ x) := (((by norm_num : Nat.Coprime 2 3).pow_right M).pow_left x).symm
    have h1 : 2 ^ x ≡ 2 ^ (x + d) [MOD 3 ^ M] ↔ 2 ^ d ≡ 1 [MOD 3 ^ M] :=
      ⟨fun h => (Nat.ModEq.cancel_left_of_coprime hcop (by simpa [pow_add] using h)).symm,
       fun h => by simpa [pow_add] using h.symm.mul_left (2 ^ x)⟩
    rw [h1, order_two_mod_three_pow M hM d]
    exact ⟨fun ⟨k, hk⟩ => (modEq_of_eq_add_mul (by rw [hk])).symm,
      fun h => by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right x d)).mp h⟩
  rcases le_total a b with h | h
  · exact haux a b h
  · exact ⟨fun h' => (haux b a h |>.mp h'.symm).symm, fun h' => (haux b a h |>.mpr h'.symm).symm⟩

/-! ## Section 2: Discrete Logarithm and Multiplicative Characters -/

lemma existsUnique_dlog3Pow (M : ℕ) (hM : 1 ≤ M) (w : ℕ) (hw : ¬ (3 ∣ w)) :
    ∃! j, j < 2 * 3 ^ (M - 1) ∧ 2 ^ j ≡ w [MOD 3 ^ M] := by
  let f : ℕ → ℕ := fun j => 2 ^ j % 3 ^ M
  have hmaps : Set.MapsTo f (Finset.range (2 * 3 ^ (M - 1))) (unitMod3Pow M) := fun j _ =>
    Finset.mem_coe.mpr (mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity),
      ndvd3_mod hM fun h => by have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega⟩)
  have hinj : Set.InjOn f (Finset.range (2 * 3 ^ (M - 1))) := fun a ha b hb hab => by
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using (two_pow_modEq_iff_order_dvd M hM a b).mp hab
  have hsurj := Finset.surjOn_of_injOn_of_card_le f hmaps hinj (by rw [Finset.card_range, card_unitMod3Pow M hM])
  have hwm : w % 3 ^ M ∈ (unitMod3Pow M : Set ℕ) :=
    Finset.mem_coe.mpr (mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd3_mod hM hw⟩)
  obtain ⟨j, hj, hfj⟩ := hsurj hwm
  exact ⟨j, ⟨Finset.mem_range.mp hj, hfj⟩, fun k ⟨hk, hfk⟩ =>
    hinj (Finset.mem_range.mpr hk) hj (by simpa [f, Nat.ModEq] using hfk.trans hfj.symm)⟩

/-- Discrete logarithm base `2` modulo `3^M` (`0` if `M = 0` or `3 ∣ w`). -/
noncomputable def dlog3Pow (M w : ℕ) : ℕ :=
  if h : 1 ≤ M ∧ ¬ (3 ∣ w) then (existsUnique_dlog3Pow M h.1 w h.2).choose else 0

lemma dlog3Pow_lt {M w : ℕ} (hM : 1 ≤ M) (hw : ¬ (3 ∣ w)) : dlog3Pow M w < 2 * 3 ^ (M - 1) := by
  have h : 1 ≤ M ∧ ¬ (3 ∣ w) := ⟨hM, hw⟩
  change (if h' : 1 ≤ M ∧ ¬ (3 ∣ w) then (existsUnique_dlog3Pow M h'.1 w h'.2).choose else 0) < _
  rw [dite_eq_left h]; exact (existsUnique_dlog3Pow M hM w hw).choose_spec.1.1

lemma two_pow_dlog3Pow {M w : ℕ} (hM : 1 ≤ M) (hw : ¬ (3 ∣ w)) : 2 ^ dlog3Pow M w ≡ w [MOD 3 ^ M] := by
  have h : 1 ≤ M ∧ ¬ (3 ∣ w) := ⟨hM, hw⟩
  show 2 ^ (if h' : 1 ≤ M ∧ ¬ (3 ∣ w) then (existsUnique_dlog3Pow M h'.1 w h'.2).choose else 0) ≡ w [MOD 3 ^ M]
  rw [dite_eq_left h]; exact (existsUnique_dlog3Pow M hM w hw).choose_spec.1.2

lemma dlog3Pow_eq_of_pow_modEq {M w j : ℕ} (hM : 1 ≤ M) (hw : ¬ (3 ∣ w)) (hj : 2 ^ j ≡ w [MOD 3 ^ M]) :
    dlog3Pow M w ≡ j [MOD 2 * 3 ^ (M - 1)] :=
  (two_pow_modEq_iff_order_dvd M hM _ _).mp ((two_pow_dlog3Pow hM hw).trans hj.symm)

lemma dlog3Pow_mod_eq {M w₁ w₂ : ℕ} (hM : 1 ≤ M) (hw₁ : ¬ (3 ∣ w₁)) (hcong : w₁ ≡ w₂ [MOD 3 ^ M]) :
    dlog3Pow M w₁ = dlog3Pow M w₂ := by
  have hw₂ := ndvd3_of_modEq hM hw₁ hcong
  have h := dlog3Pow_eq_of_pow_modEq hM hw₂ ((two_pow_dlog3Pow hM hw₁).trans hcong)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt (dlog3Pow_lt hM hw₁), Nat.mod_eq_of_lt (dlog3Pow_lt hM hw₂)] using h.symm

lemma dlog3Pow_one {M : ℕ} (hM : 1 ≤ M) : dlog3Pow M 1 = 0 := by
  have h1 : ¬ (3 ∣ 1) := by decide
  have h := dlog3Pow_eq_of_pow_modEq hM h1 (j := 0) (Nat.ModEq.refl 1)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt (dlog3Pow_lt hM h1)] using h

lemma dlog3Pow_mul {M w₁ w₂ : ℕ} (hM : 1 ≤ M) (hw₁ : ¬ (3 ∣ w₁)) (hw₂ : ¬ (3 ∣ w₂)) :
    dlog3Pow M (w₁ * w₂) ≡ dlog3Pow M w₁ + dlog3Pow M w₂ [MOD 2 * 3 ^ (M - 1)] :=
  dlog3Pow_eq_of_pow_modEq hM (ndvd3_mul hw₁ hw₂)
    (pow_add 2 _ _ ▸ (two_pow_dlog3Pow hM hw₁).mul (two_pow_dlog3Pow hM hw₂))

/-- Compatibility of discrete logarithms across adjacent levels `M` and `M + 1`. -/
theorem dlog3Pow_lift_compat (M w : ℕ) (hM : 1 ≤ M) (hw : ¬ (3 ∣ w)) :
    dlog3Pow (M + 1) w ≡ dlog3Pow M w [MOD 2 * 3 ^ (M - 1)] :=
  (dlog3Pow_eq_of_pow_modEq hM hw ((two_pow_dlog3Pow (by omega) hw).of_dvd (Nat.pow_dvd_pow 3 (by omega)))).symm

/-- Linearised 3-adic discrete logarithm on `H_s = {1 + 3^s t}` when `2s ≥ n`. -/
lemma dlog3Pow_one_add_three_pow_lin (s n v t : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) (h2s : n ≤ 2 * s)
    (hv : uCoeff (s - 1) * v ≡ 1 [MOD 3 ^ (n - s)]) :
    dlog3Pow n (1 + 3 ^ s * t) ≡ 2 * 3 ^ (s - 1) * (v * t) [MOD 2 * 3 ^ (n - 1)] := by
  refine dlog3Pow_eq_of_pow_modEq (by omega) (ndvd3_one_add hs) ?_
  rw [two_pow_2mul3, show s - 1 + 1 = s by omega]
  have hmul : uCoeff (s - 1) * (v * t) ≡ t [MOD 3 ^ (n - s)] := by
    rw [← mul_assoc]; simpa using hv.mul_right t
  have hmul3 := hmul.mul_left' (3 ^ s)
  rw [pow3_sub hsn] at hmul3
  exact (one_add_pow_lin s n (uCoeff (s - 1)) (v * t) h2s).trans (hmul3.add_left 1)

noncomputable def eZ (q : ℕ) (x : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (q : ℂ))
lemma eZ_zero (q : ℕ) : eZ q 0 = 1 := by simp [eZ]
lemma eZ_add (q : ℕ) (x y : ℤ) : eZ q (x + y) = eZ q x * eZ q y := by
  unfold eZ; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma eZ_conj (q : ℕ) (x : ℤ) : starRingEnd ℂ (eZ q x) = eZ q (-x) := by
  unfold eZ; rw [← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_natCast, map_ofNat]
  rw [show (2 : ℂ) * Real.pi * -Complex.I * x / q = -(2 * Real.pi * Complex.I * x / q) by ring]
  simp [Int.cast_neg, mul_neg, neg_div]
lemma eZ_mul_conj (q : ℕ) (x y : ℤ) : eZ q x * starRingEnd ℂ (eZ q y) = eZ q (x - y) := by
  rw [eZ_conj, ← eZ_add, sub_eq_add_neg]
private lemma norm_eZ (q : ℕ) (x : ℤ) : ‖eZ q x‖ = 1 := by
  unfold eZ; rw [show 2 * ↑Real.pi * Complex.I * ↑x / ↑q = ↑(2 * Real.pi * (x : ℝ) / (q : ℝ)) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]
lemma eZ_eq_one_iff {q : ℕ} (hq : 0 < q) (x : ℤ) : eZ q x = 1 ↔ (q : ℤ) ∣ x := by
  unfold eZ; rw [Complex.exp_eq_one_iff]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun ⟨n, hn⟩ => ?_, fun ⟨n, hn⟩ => ⟨n, by rw [hn]; push_cast; field_simp [hq0]⟩⟩
  have hz : x = n * q := by
    have hc : (x : ℂ) = ((n * (q : ℤ) : ℤ) : ℂ) := mul_left_cancel₀ hpi <| by
      calc (2 * ↑Real.pi * Complex.I : ℂ) * x = (2 * ↑Real.pi * Complex.I * x / q) * q := by field_simp [hq0]
        _ = (n * (2 * ↑Real.pi * Complex.I)) * q := by rw [hn]
        _ = _ := by push_cast; ring
    exact_mod_cast hc
  exact ⟨n, by linarith⟩
lemma eZ_modEq {q : ℕ} (hq : 0 < q) {x y : ℤ} (h : x ≡ y [ZMOD q]) : eZ q x = eZ q y := by
  rw [show x = y + (x - y) by ring, eZ_add, (eZ_eq_one_iff hq _).mpr (Int.modEq_iff_dvd.mp h.symm), mul_one]
lemma eZ_div_mul (q c : ℕ) (hc : 0 < c) (x : ℤ) : eZ (q * c) ((c : ℤ) * x) = eZ q x := by
  unfold eZ; congr 1
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast; rw [mul_comm (q : ℂ) (c : ℂ)]; rw [show 2 * ↑Real.pi * Complex.I * ((c : ℂ) * ↑x) = (c : ℂ) * (2 * ↑Real.pi * Complex.I * ↑x) by ring]
  exact mul_div_mul_left _ _ hc0
lemma eZ_geom_sum {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∑ t ∈ Finset.range q, eZ q (a * (t : ℤ)) = if (q : ℤ) ∣ a then (q : ℂ) else 0 := by
  have hp : ∀ t : ℕ, eZ q (a * (t : ℤ)) = (eZ q a) ^ t := fun t => by
    induction t with | zero => simp [eZ_zero] | succ t ih => push_cast; rw [mul_add, mul_one, eZ_add, ih, pow_succ]
  simp_rw [hp]
  by_cases h : (q : ℤ) ∣ a
  · simp [h, (eZ_eq_one_iff hq a).mpr h]
  · rw [ite_eq_right h, geom_sum_eq (mt (eZ_eq_one_iff hq a).mp h), ← hp q,
      (eZ_eq_one_iff hq (a * q)).mpr (dvd_mul_left _ _), sub_self, zero_div]

/-- Multiplicative character `χ_{M, m}(w)` on `(ℤ / 3^M ℤ)ˣ`. -/
noncomputable def chi3Pow (M m w : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((m * dlog3Pow M w : ℕ) : ℂ) / ((2 * 3 ^ (M - 1) : ℕ) : ℂ))

lemma chi3Pow_eq_eZ (M m w : ℕ) : chi3Pow M m w = eZ (2 * 3 ^ (M - 1)) ((m : ℤ) * dlog3Pow M w) := by
  simp [chi3Pow, eZ]
lemma norm_chi3Pow (M m w : ℕ) : ‖chi3Pow M m w‖ = 1 := chi3Pow_eq_eZ .. ▸ norm_eZ _ _
lemma chi3Pow_mul_conj (M m w : ℕ) : chi3Pow M m w * starRingEnd ℂ (chi3Pow M m w) = 1 := by
  rw [chi3Pow_eq_eZ, eZ_mul_conj, sub_self, eZ_zero]
lemma chi3Pow_one (M m : ℕ) (hM : 1 ≤ M) : chi3Pow M m 1 = 1 := by
  rw [chi3Pow_eq_eZ, dlog3Pow_one hM]; simp [eZ_zero]
lemma chi3Pow_mod_eq {M m w₁ w₂ : ℕ} (hM : 1 ≤ M) (hw₁ : ¬ (3 ∣ w₁)) (hcong : w₁ ≡ w₂ [MOD 3 ^ M]) :
    chi3Pow M m w₁ = chi3Pow M m w₂ := by simp only [chi3Pow, dlog3Pow_mod_eq hM hw₁ hcong]
lemma chi3Pow_mul {M m w₁ w₂ : ℕ} (hM : 1 ≤ M) (hw₁ : ¬ (3 ∣ w₁)) (hw₂ : ¬ (3 ∣ w₂)) :
    chi3Pow M m (w₁ * w₂) = chi3Pow M m w₁ * chi3Pow M m w₂ := by
  rw [chi3Pow_eq_eZ, chi3Pow_eq_eZ, chi3Pow_eq_eZ, ← eZ_add, ← mul_add]
  exact eZ_modEq (by positivity) (by exact_mod_cast (dlog3Pow_mul hM hw₁ hw₂).mul_left m)
lemma chi3Pow_lift_mul_three (M m w : ℕ) (hM : 1 ≤ M) (hw : ¬ (3 ∣ w)) :
    chi3Pow (M + 1) (3 * m) w = chi3Pow M m w := by
  rw [chi3Pow_eq_eZ, chi3Pow_eq_eZ, show 2 * 3 ^ (M + 1 - 1) = (2 * 3 ^ (M - 1)) * 3 by
      cases M with | zero => omega | succ k => simp [pow_succ]; ring,
    show ((3 * m : ℕ) : ℤ) * dlog3Pow (M + 1) w = ((3 : ℕ) : ℤ) * ((m : ℤ) * dlog3Pow (M + 1) w) by push_cast; ring,
    eZ_div_mul _ 3 (by norm_num)]
  exact eZ_modEq (by positivity) (by exact_mod_cast (dlog3Pow_lift_compat M w hM hw).mul_left m)

lemma chi3Pow_one_add_lin (s n m v t : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) (h2s : n ≤ 2 * s)
    (hv : uCoeff (s - 1) * v ≡ 1 [MOD 3 ^ (n - s)]) :
    chi3Pow n m (1 + 3 ^ s * t) = eZ (3 ^ (n - s)) ((m : ℤ) * v * t) := by
  rw [chi3Pow_eq_eZ]
  have hd : ((m * dlog3Pow n (1 + 3 ^ s * t) : ℕ) : ℤ) ≡ ((m * (2 * 3 ^ (s - 1) * (v * t)) : ℕ) : ℤ) [ZMOD (2 * 3 ^ (n - 1) : ℕ)] :=
    Int.natCast_modEq_iff.mpr ((dlog3Pow_one_add_three_pow_lin s n v t hs hsn h2s hv).mul_left m)
  refine (eZ_modEq (by positivity) (by simpa [Nat.cast_mul] using hd)).trans ?_
  have hc : 2 * 3 ^ (n - 1) = 3 ^ (n - s) * (2 * 3 ^ (s - 1)) := by
    rw [show n - 1 = (n - s) + (s - 1) by omega, pow_add]; ring
  rw [hc, show (m : ℤ) * (2 * 3 ^ (s - 1) * ((v : ℤ) * t)) =
    ((2 * 3 ^ (s - 1) : ℕ) : ℤ) * ((m : ℤ) * v * t) by push_cast; ring]
  exact eZ_div_mul _ _ (by positivity) _

lemma chi3Pow_char_orthog (M m₁ m₂ : ℕ) (hM : 1 ≤ M)
    (hm₁ : m₁ < 2 * 3 ^ (M - 1)) (hm₂ : m₂ < 2 * 3 ^ (M - 1)) :
    ∑ w ∈ unitMod3Pow M, starRingEnd ℂ (chi3Pow M m₁ w) * chi3Pow M m₂ w =
      if m₁ = m₂ then ((2 * 3 ^ (M - 1) : ℕ) : ℂ) else 0 := by
  set q := 2 * 3 ^ (M - 1)
  have hq_pos : 0 < (q : ℤ) := by positivity
  rw [Finset.sum_congr rfl fun w _ => by rw [chi3Pow_eq_eZ, chi3Pow_eq_eZ, mul_comm, eZ_mul_conj, ← sub_mul]]
  have hbij : ∑ w ∈ unitMod3Pow M, eZ q (((m₂ : ℤ) - m₁) * dlog3Pow M w) =
      ∑ j ∈ Finset.range q, eZ q (((m₂ : ℤ) - m₁) * j) :=
    Finset.sum_nbij (dlog3Pow M)
      (fun w hw => Finset.mem_range.mpr (dlog3Pow_lt hM (mem_unitMod3Pow_iff.mp hw).2))
      (fun w₁ hw₁ w₂ hw₂ heq => by
        have h1 := mem_unitMod3Pow_iff.mp hw₁; have h2 := mem_unitMod3Pow_iff.mp hw₂
        have hc : w₁ ≡ w₂ [MOD 3 ^ M] := (two_pow_dlog3Pow hM h1.2).symm.trans (heq ▸ two_pow_dlog3Pow hM h2.2)
        simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using hc)
      (fun j hj => by
        rw [Finset.mem_coe, Finset.mem_range] at hj
        have hnd := ndvd3_mod hM (fun h => by have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega : ¬ (3 ∣ 2 ^ j))
        have hdl : dlog3Pow M (2 ^ j % 3 ^ M) ≡ j [MOD q] := dlog3Pow_eq_of_pow_modEq hM hnd (Nat.mod_modEq _ _).symm
        refine ⟨2 ^ j % 3 ^ M, Finset.mem_coe.mpr (mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), hnd⟩), ?_⟩
        change dlog3Pow M (2 ^ j % 3 ^ M) % q = j % q at hdl
        rwa [Nat.mod_eq_of_lt (dlog3Pow_lt hM hnd), Nat.mod_eq_of_lt hj] at hdl)
      (fun _ _ => rfl)
  rw [hbij, eZ_geom_sum (by positivity)]
  have hiff : (q : ℤ) ∣ (m₂ : ℤ) - m₁ ↔ m₁ = m₂ :=
    ⟨fun ⟨k, hk⟩ => by
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk; omega, fun h => by subst h; simp⟩
  by_cases he : m₁ = m₂
  · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]
  · rw [ite_eq_right (mt hiff.mp he), ite_eq_right he]

lemma chi3Pow_point_orthog (M w₁ w₂ : ℕ) (hM : 1 ≤ M)
    (hw₁ : w₁ ∈ unitMod3Pow M) (hw₂ : w₂ ∈ unitMod3Pow M) :
    ∑ m ∈ Finset.range (2 * 3 ^ (M - 1)), chi3Pow M m w₁ * starRingEnd ℂ (chi3Pow M m w₂) =
      if w₁ = w₂ then ((2 * 3 ^ (M - 1) : ℕ) : ℂ) else 0 := by
  set q := 2 * 3 ^ (M - 1)
  have hq_pos : 0 < (q : ℤ) := by positivity
  have h1 := mem_unitMod3Pow_iff.mp hw₁; have h2 := mem_unitMod3Pow_iff.mp hw₂
  have hd1 := dlog3Pow_lt hM h1.2; have hd2 := dlog3Pow_lt hM h2.2
  have hsub : ∀ m ∈ Finset.range q,
      chi3Pow M m w₁ * starRingEnd ℂ (chi3Pow M m w₂) =
      eZ q (((dlog3Pow M w₁ : ℤ) - dlog3Pow M w₂) * m) := fun m _ => by
    rw [chi3Pow_eq_eZ, chi3Pow_eq_eZ, eZ_mul_conj]; congr 1; ring
  rw [Finset.sum_congr rfl hsub, eZ_geom_sum (by positivity)]
  have hiff : (q : ℤ) ∣ (dlog3Pow M w₁ : ℤ) - dlog3Pow M w₂ ↔ w₁ = w₂ :=
    ⟨fun ⟨k, hk⟩ => by
      have hk0 : k = 0 := by nlinarith [show (dlog3Pow M w₁ : ℤ) < q by exact_mod_cast hd1,
        show (dlog3Pow M w₂ : ℤ) < q by exact_mod_cast hd2]
      have hdeq : dlog3Pow M w₁ = dlog3Pow M w₂ := by rw [hk0, mul_zero] at hk; omega
      have hc : w₁ ≡ w₂ [MOD 3 ^ M] := (two_pow_dlog3Pow hM h1.2).symm.trans (hdeq ▸ two_pow_dlog3Pow hM h2.2)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using hc,
     fun h => by subst h; simp⟩
  by_cases he : w₁ = w₂
  · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]
  · rw [ite_eq_right (mt hiff.mp he), ite_eq_right he]

lemma chi3Pow_prim_orthog (M w₁ w₂ : ℕ) (hM : 2 ≤ M)
    (hw₁ : w₁ ∈ unitMod3Pow M) (hw₂ : w₂ ∈ unitMod3Pow M) :
    ∑ m ∈ primModes3Pow M, chi3Pow M m w₁ * starRingEnd ℂ (chi3Pow M m w₂) =
      (if w₁ = w₂ then ((2 * 3 ^ (M - 1) : ℕ) : ℂ) else 0) -
      (if w₁ % 3 ^ (M - 1) = w₂ % 3 ^ (M - 1) then ((2 * 3 ^ (M - 2) : ℕ) : ℂ) else 0) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range (2 * 3 ^ (M - 1)))
    (p := fun m => ¬ (3 ∣ m)) (f := fun m => chi3Pow M m w₁ * starRingEnd ℂ (chi3Pow M m w₂))
  have hpow : 2 * 3 ^ (M - 1) = 3 * (2 * 3 ^ (M - 2)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, pow_succ]; ring
  have h1 := mem_unitMod3Pow_iff.mp hw₁; have h2 := mem_unitMod3Pow_iff.mp hw₂
  have himp : ∑ m ∈ (Finset.range (2 * 3 ^ (M - 1))).filter (fun m => ¬¬ (3 ∣ m)),
      chi3Pow M m w₁ * starRingEnd ℂ (chi3Pow M m w₂) =
      if w₁ % 3 ^ (M - 1) = w₂ % 3 ^ (M - 1) then ((2 * 3 ^ (M - 2) : ℕ) : ℂ) else 0 := by
    have hc : ∀ k w, ¬ (3 ∣ w) → chi3Pow M (3 * k) w = chi3Pow (M - 1) k (w % 3 ^ (M - 1)) := fun k w hw => by
      have h := chi3Pow_lift_mul_three (M - 1) k w (by omega) hw; rw [show M - 1 + 1 = M by omega] at h
      exact h.trans (chi3Pow_mod_eq (by omega) hw (Nat.mod_modEq _ _).symm)
    have hnb : ∑ k ∈ Finset.range (2 * 3 ^ (M - 2)),
        chi3Pow (M - 1) k (w₁ % 3 ^ (M - 1)) * starRingEnd ℂ (chi3Pow (M - 1) k (w₂ % 3 ^ (M - 1))) =
      ∑ m ∈ (Finset.range (2 * 3 ^ (M - 1))).filter (fun m => ¬¬ (3 ∣ m)),
        chi3Pow M m w₁ * starRingEnd ℂ (chi3Pow M m w₂) := by
      refine Finset.sum_nbij (3 * ·)
        (fun k hk => by
          have hk' : k < 2 * 3 ^ (M - 2) := Finset.mem_range.mp hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith [hpow]), not_not.mpr (dvd_mul_right _ _)⟩)
        (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) h)
        (fun m hm => by
          have hm' : m < 2 * 3 ^ (M - 1) ∧ 3 ∣ m := by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, not_not] at hm; exact hm
          obtain ⟨k, rfl⟩ := hm'.2
          refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
          have : 3 * k < 3 * (2 * 3 ^ (M - 2)) := hpow ▸ hm'.1
          omega)
        (fun k _ => by rw [hc k w₁ h1.2, hc k w₂ h2.2])
    have hpt := chi3Pow_point_orthog (M - 1) (w₁ % 3 ^ (M - 1)) (w₂ % 3 ^ (M - 1)) (by omega)
      (mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd3_mod (by omega) h1.2⟩)
      (mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd3_mod (by omega) h2.2⟩)
    rw [show M - 1 - 1 = M - 2 by omega] at hpt
    rw [← hnb, hpt]
  unfold primModes3Pow
  rw [chi3Pow_point_orthog M w₁ w₂ (by omega) hw₁ hw₂, himp] at hsplit
  exact eq_sub_of_add_eq hsplit

/-! ## Section 3: Coupling Kernels, Covariance, and Critical Point -/

/-- Primitive inter-level Syracuse coupling kernel `G_{M, c}(m', m)`. -/
noncomputable def syracuseCouplingG (M : ℕ) (c : ℤ) (m' m : ℕ) : ℂ :=
  (1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) *
    ∑ w ∈ unitMod3Pow M, chi3Pow M m w *
      starRingEnd ℂ (chi3Pow (M + 1) m' ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat)

/-- General `k`-step Syracuse coupling kernel `K_{M, C}^{(k)}(m', m)`. -/
noncomputable def syracuseKStepKernel (M k : ℕ) (C : ℤ) (m' m : ℕ) : ℂ :=
  (1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) *
    ∑ w ∈ unitMod3Pow M, chi3Pow M m w *
      starRingEnd ℂ (chi3Pow (M + k) m' ((3 ^ k * (w : ℤ) + C).emod (3 ^ (M + k) : ℤ)).toNat)

lemma syracuseCouplingG_eq_kStep_one (M : ℕ) (c : ℤ) (m' m : ℕ) :
    syracuseCouplingG M c m' m = syracuseKStepKernel M 1 c m' m := by
  simp [syracuseCouplingG, syracuseKStepKernel]

/-- Exact `C`-scaling covariance for the `k`-step kernel (`∀ 3 ∤ C`). -/
theorem syracuseKStepKernel_c_covariance
    (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (C : ℤ) (hC : ¬ ((3 : ℤ) ∣ C)) (m' m : ℕ) :
    syracuseKStepKernel M k C m' m =
      chi3Pow M m (C.emod (3 ^ M : ℤ)).toNat *
        starRingEnd ℂ (chi3Pow (M + k) m' (C.emod (3 ^ (M + k) : ℤ)).toNat) *
        syracuseKStepKernel M k 1 m' m := by
  set cM := (C.emod (3 ^ M : ℤ)).toNat; set cMk := (C.emod (3 ^ (M + k) : ℤ)).toNat
  have hcM : ¬ (3 ∣ cM) := ndvd3_emod_toNat (n := M) hM C hC
  have hcMk : ¬ (3 ∣ cMk) := ndvd3_emod_toNat (n := M + k) (by omega) C hC
  obtain ⟨v, hv⟩ := exists_inv3 (a := cM) (n := M) hcM
  unfold syracuseKStepKernel
  rw [← mul_assoc, mul_comm (chi3Pow M m cM * starRingEnd ℂ (chi3Pow (M + k) m' cMk)), mul_assoc]
  refine congrArg ((1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) * ·) ?_
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij (fun u => (cM * u) % 3 ^ M)
    (fun u hu => mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity), ndvd3_mod hM (ndvd3_mul hcM (mem_unitMod3Pow_iff.mp hu).2)⟩)
    (fun u₁ hu₁ u₂ hu₂ heq => by
      have h1 := mem_unitMod3Pow_iff.mp hu₁; have h2 := mem_unitMod3Pow_iff.mp hu₂
      have hc : u₁ ≡ u₂ [MOD 3 ^ M] := Nat.ModEq.cancel_left_of_coprime (cop3pow hcM).symm heq
      simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using hc)
    (fun w hw => by
      have hwm := mem_unitMod3Pow_iff.mp hw
      have hc : cM * ((v * w) % 3 ^ M) ≡ w [MOD 3 ^ M] :=
        ((Nat.mod_modEq _ _).mul_left cM).trans (by rw [← mul_assoc]; simpa using hv.mul_right w)
      exact ⟨(v * w) % 3 ^ M, Finset.mem_coe.mpr (mem_unitMod3Pow_iff.mpr ⟨Nat.mod_lt _ (by positivity),
        ndvd3_mod hM (ndvd3_mul (inv_ndvd3 hM hv) hwm.2)⟩),
        by simpa [Nat.ModEq, Nat.mod_eq_of_lt hwm.1] using hc⟩)
    (fun u hu => by
      have hu3 := (mem_unitMod3Pow_iff.mp hu).2; have h3ku := ndvd3_3k_add1 (u := u) hk
      have h1 : ((((cM * u) % 3 ^ M : ℕ) : ℤ)) ≡ C * u [ZMOD (3 ^ M : ℤ)] :=
        (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)).trans ((emod_toNat_modEq M C).mul_right u)
      have h2a : (3 : ℤ) ^ k * (((cM * u) % 3 ^ M : ℕ) : ℤ) ≡ (3 : ℤ) ^ k * (C * u) [ZMOD (3 ^ (M + k) : ℤ)] := by
        have hm := Int.modEq_iff_dvd.mp h1
        have hp : (3 : ℤ) ^ k * (3 : ℤ) ^ M = (3 : ℤ) ^ (M + k) := by rw [← pow_add]; congr 1; omega
        rw [Int.modEq_iff_dvd, ← hp]
        exact by convert mul_dvd_mul_left ((3 : ℤ) ^ k) hm using 1; ring
      have h2 : (3 : ℤ) ^ k * (((cM * u) % 3 ^ M : ℕ) : ℤ) + C ≡ (cMk : ℤ) * ((3 ^ k * u + 1 : ℕ) : ℤ) [ZMOD (3 ^ (M + k) : ℤ)] :=
        (h2a.add_right C).trans (by
          rw [show (3 : ℤ) ^ k * (C * u) + C = C * ((3 ^ k * u + 1 : ℕ) : ℤ) by push_cast; ring]
          exact (emod_toNat_modEq (M + k) C).symm.mul_right _)
      have harg : ((3 ^ k * (((cM * u) % 3 ^ M : ℕ) : ℤ) + C).emod (3 ^ (M + k) : ℤ)).toNat =
          (cMk * (3 ^ k * u + 1)) % 3 ^ (M + k) := by
        have he : (3 ^ k * (((cM * u) % 3 ^ M : ℕ) : ℤ) + C).emod (3 ^ (M + k) : ℤ) =
            ((cMk * (3 ^ k * u + 1) : ℕ) : ℤ).emod (3 ^ (M + k) : ℤ) := h2
        rw [he]; exact nat_emod_toNat _ _
      have harg1 : ((3 ^ k * (u : ℤ) + 1).emod (3 ^ (M + k) : ℤ)).toNat = (3 ^ k * u + 1) % 3 ^ (M + k) := by
        have : (3 ^ k * (u : ℤ) + 1) = ((3 ^ k * u + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [this]; exact nat_emod_toNat _ _
      have hcu : chi3Pow M m ((cM * u) % 3 ^ M) = chi3Pow M m cM * chi3Pow M m u := by
        rw [chi3Pow_mod_eq hM (ndvd3_mod hM (ndvd3_mul hcM hu3)) (Nat.mod_modEq _ _), chi3Pow_mul hM hcM hu3]
      have harg_c := chi3Pow_mod_eq (M := M + k) (m := m') (by omega : 1 ≤ M + k)
        (ndvd3_mod (by omega : 1 ≤ M + k) (ndvd3_mul hcMk h3ku)) (Nat.mod_modEq (cMk * (3 ^ k * u + 1)) (3 ^ (M + k)))
      have harg_m := chi3Pow_mul (M := M + k) (m := m') (by omega : 1 ≤ M + k) hcMk h3ku
      have harg_1 := chi3Pow_mod_eq (M := M + k) (m := m') (by omega : 1 ≤ M + k)
        (ndvd3_mod (by omega : 1 ≤ M + k) h3ku) (Nat.mod_modEq (3 ^ k * u + 1) (3 ^ (M + k)))
      rw [hcu, harg, harg_c, harg_m, harg1, harg_1, map_mul]
      ring)

/-- Exact `c`-scaling covariance for the 1-step kernel (`∀ 3 ∤ c`). -/
theorem syracuseCouplingG_c_covariance
    (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c))
    (m : ℕ) (_hm : m ∈ primModes3Pow M) (m' : ℕ) (_hm' : m' ∈ primModes3Pow (M + 1)) :
    syracuseCouplingG M c m' m =
      chi3Pow M m (c.emod (3 ^ M : ℤ)).toNat *
        starRingEnd ℂ (chi3Pow (M + 1) m' (c.emod (3 ^ (M + 1) : ℤ)).toNat) *
        syracuseCouplingG M 1 m' m := by
  simp_rw [syracuseCouplingG_eq_kStep_one]
  exact syracuseKStepKernel_c_covariance M 1 (by omega) (by omega) c hc m' m

/-- Existence and uniqueness of the Postnikov critical point `w₀ ∈ unitMod3Pow M`. -/
theorem postnikov_critical_point_exists_unique
    (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (m m' : ℕ) (hm : ¬ (3 ∣ m)) (hm' : ¬ (3 ∣ m')) :
    ∃! w₀, w₀ ∈ unitMod3Pow M ∧
      (w₀ : ℤ) * ((m' : ℤ) - (3 : ℤ) ^ k * (m : ℤ)) ≡ (m : ℤ) [ZMOD (3 ^ M : ℤ)] := by
  set a : ℤ := (m' : ℤ) - (3 : ℤ) ^ k * (m : ℤ)
  have ha : ¬ ((3 : ℤ) ∣ a) := fun hd => hm' <| Int.natCast_dvd_natCast.mp <| by
    rw [show (m' : ℤ) = a + (3 : ℤ) ^ k * m by dsimp [a]; ring]
    exact dvd_add hd (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)
  set aN := (a.emod (3 ^ M : ℤ)).toNat; have haN := ndvd3_emod_toNat hM a ha
  obtain ⟨v, hv⟩ := exists_inv3 (a := aN) (n := M) haN
  set w₀ := (m * v) % 3 ^ M
  have hw₀_mem : w₀ ∈ unitMod3Pow M := mem_unitMod3Pow_iff.mpr
    ⟨Nat.mod_lt _ (by positivity), ndvd3_mod hM (ndvd3_mul hm (inv_ndvd3 hM hv))⟩
  have hw₀_eq : (w₀ : ℤ) * a ≡ (m : ℤ) [ZMOD (3 ^ M : ℤ)] := by
    have hmv : (w₀ : ℤ) ≡ (m : ℤ) * v [ZMOD (3 ^ M : ℤ)] := Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
    have hav : (aN : ℤ) * v ≡ 1 [ZMOD (3 ^ M : ℤ)] := Int.natCast_modEq_iff.mpr hv
    calc (w₀ : ℤ) * a ≡ ((m : ℤ) * v) * aN [ZMOD (3 ^ M : ℤ)] := hmv.mul (emod_toNat_modEq M a).symm
      _ = (m : ℤ) * ((aN : ℤ) * v) := by ring
      _ ≡ (m : ℤ) * 1 [ZMOD (3 ^ M : ℤ)] := hav.mul_left _
      _ = _ := mul_one _
  refine ⟨w₀, ⟨hw₀_mem, hw₀_eq⟩, fun w ⟨hw_mem, hw_eq⟩ => ?_⟩
  have h1 := mem_unitMod3Pow_iff.mp hw_mem; have h2 := mem_unitMod3Pow_iff.mp hw₀_mem
  have hcop : IsCoprime ((3 : ℤ) ^ M) a := IsCoprime.pow_left <| by
    have hnat : Nat.Coprime (Int.natAbs 3) (Int.natAbs (aN : ℤ)) := by
      simpa using Nat.coprime_comm.mp ((nat_coprime_three_iff aN).mpr haN)
    obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_nat_coprime.mpr hnat
    obtain ⟨t, ht⟩ : (3 : ℤ) ∣ a - aN := Int.modEq_iff_dvd.mp ((emod_toNat_modEq M a).of_dvd (int_pow3_dvd hM))
    refine ⟨x - y * t, y, ?_⟩
    linear_combination hxy + y * ht
  have hdvd : (3 : ℤ) ^ M ∣ (w₀ : ℤ) - w :=
    hcop.dvd_of_dvd_mul_right (by simpa [sub_mul] using Int.modEq_iff_dvd.mp (hw_eq.sub hw₀_eq))
  have hmod : (w : ℤ) % (3 ^ M : ℤ) = (w₀ : ℤ) % (3 ^ M : ℤ) := Int.modEq_iff_dvd.mpr hdvd
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h1.1), Int.emod_eq_of_lt (by omega) (by exact_mod_cast h2.1)] at hmod
  exact_mod_cast hmod

end CollatzAnalytic
