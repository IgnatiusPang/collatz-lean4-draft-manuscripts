import CollatzAnalytic.SyracusePrimitiveCharactersBase
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Syracuse Universal Odd-Prime Primitive Character Theory Base

Generalises the `p = 3` and `p = 5` primitive multiplicative character theories on
`(ℤ / p^M ℤ)ˣ` to every odd prime `p` satisfying the Artin-primitive lifting condition
`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`.

Provides:
1. Unit groups `unitModPPow`, primitive modes `primModesPPow`, and cardinalities.
2. Universal lifting-the-exponent identity `two_pow_totient_p_pow_eq` and stability
   `uCoeffP_congr_add` via binomial expansion of `(1 + p^(r+1) * u)^p`.
3. Exact multiplicative order `order_two_mod_p_pow` (`(p - 1) * p^(M - 1)` for `M ≥ 1`),
   discrete logarithm `dlogPPow`, lift compatibility, and character `chiPPow`.
4. Linearised discrete logarithm `chiPPow_one_add_lin`, character/point/primitive-mode
   orthogonality, coupling kernels `syracuseKStepKernelP` and `syracuseCouplingGP`, and
   exact `C`-scaling covariance `syracuseKStepKernelP_c_covariance`.

Reuses `eZ` and congruence helpers directly from
`CollatzAnalytic.SyracusePrimitiveCharactersBase`. Pure Mathlib / `Finset.sum` base module
for Wave 136 (`SB #758`). Makes no claim that the Collatz conjecture or Wall 3 (`Q1`) is closed.
-/

namespace CollatzAnalytic

open Finset Complex
open scoped BigOperators

/-! ## Section 1: Unit Groups, Primitive Modes, and Elementary Helpers -/

/-- Cardinality of `(ℤ / p^M ℤ)ˣ`: `(p - 1) * p^(M - 1)` (for prime `p` and `M ≥ 1`). -/
def phiPPow (p M : ℕ) : ℕ := (p - 1) * p ^ (M - 1)
/-- Units modulo `p^M` represented in `[0, p^M)`. -/
def unitModPPow (p M : ℕ) : Finset ℕ := (Finset.range (p ^ M)).filter (fun w => Nat.Coprime w p)
/-- Primitive character indices modulo `(p - 1) * p^(M - 1)` (not divisible by `p`). -/
def primModesPPow (p M : ℕ) : Finset ℕ :=
  (Finset.range ((p - 1) * p ^ (M - 1))).filter (fun m => ¬ (p ∣ m))
/-- Universal LTE cofactor `u_r^{(p)} = (2^((p - 1) * p^r) - 1) / p^(r + 1)`. -/
def uCoeffP (p r : ℕ) : ℕ := (2 ^ ((p - 1) * p ^ r) - 1) / p ^ (r + 1)

private lemma univP_coprime_iff {p w : ℕ} (hp : p.Prime) : Nat.Coprime w p ↔ ¬ (p ∣ w) := by
  rw [Nat.coprime_comm]; exact hp.coprime_iff_not_dvd

lemma univP_mem_unitModPPow_iff {p M w : ℕ} (hp : p.Prime) :
    w ∈ unitModPPow p M ↔ w < p ^ M ∧ ¬ (p ∣ w) := by simp [unitModPPow, univP_coprime_iff hp]
lemma univP_mem_primModesPPow_iff {p M m : ℕ} :
    m ∈ primModesPPow p M ↔ m < (p - 1) * p ^ (M - 1) ∧ ¬ (p ∣ m) := by simp [primModesPPow]
lemma univP_ndvd_of_modEq {p n a b : ℕ} (hn : 1 ≤ n) (ha : ¬ (p ∣ a)) (h : a ≡ b [MOD p ^ n]) :
    ¬ (p ∣ b) := fun hb => by
  have hd : a % p = b % p := h.of_dvd (dvd_pow_self p (by omega))
  exact ha (Nat.dvd_of_mod_eq_zero (by rw [hd]; exact Nat.dvd_iff_mod_eq_zero.mp hb))
lemma univP_ndvd_mod {p n a : ℕ} (hn : 1 ≤ n) (ha : ¬ (p ∣ a)) : ¬ (p ∣ a % p ^ n) :=
  univP_ndvd_of_modEq hn ha (Nat.mod_modEq a (p ^ n)).symm
lemma univP_ndvd_mul {p a b : ℕ} (hp : p.Prime) (ha : ¬ (p ∣ a)) (hb : ¬ (p ∣ b)) :
    ¬ (p ∣ a * b) := fun h => (hp.dvd_mul.mp h).elim ha hb
lemma univP_ndvd_one_add {p s t : ℕ} (hp : p.Prime) (hs : 1 ≤ s) : ¬ (p ∣ 1 + p ^ s * t) := fun hd =>
  hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)).mp hd)
lemma univP_ndvd_pk_add1 {p k u : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : ¬ (p ∣ p ^ k * u + 1) := fun hd =>
  hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)).mp hd)
lemma univP_ndvd_two {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) : ¬ (p ∣ 2) := fun hd => by
  have := Nat.le_of_dvd (by norm_num) hd; have := hp.two_le; omega
lemma univP_cop_pow {p a n : ℕ} (hp : p.Prime) (ha : ¬ (p ∣ a)) : Nat.Coprime a (p ^ n) :=
  ((univP_coprime_iff hp).mpr ha).pow_right n
lemma univP_pow_sub {p a b : ℕ} (h : b ≤ a) : p ^ b * p ^ (a - b) = p ^ a := by
  rw [← pow_add]; congr 1; omega
lemma univP_int_pow_dvd {p a b : ℕ} (h : a ≤ b) : (p : ℤ) ^ a ∣ (p : ℤ) ^ b := by
  exact_mod_cast Nat.pow_dvd_pow p h
private lemma univP_one_lt_pow {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) : 1 < p ^ s :=
  lt_of_lt_of_le (by simpa [pow_one] using hp.one_lt) (Nat.pow_le_pow_right hp.pos hs)
lemma univP_nat_emod_toNat (p n a : ℕ) : ((a : ℤ).emod (p ^ n : ℤ)).toNat = a % p ^ n := by
  change ((a : ℤ) % ((p ^ n : ℕ) : ℤ)).toNat = _; rw [← Int.natCast_emod, Int.toNat_natCast]
lemma univP_emod_toNat_modEq {p : ℕ} (hp : p.Prime) (n : ℕ) (z : ℤ) :
    ((z.emod (p ^ n : ℤ)).toNat : ℤ) ≡ z [ZMOD (p ^ n : ℤ)] := by
  have hnn : 0 ≤ z.emod (p ^ n : ℤ) := Int.emod_nonneg z (by have := hp.pos; positivity)
  rw [Int.ModEq, Int.toNat_of_nonneg hnn]; exact Int.emod_emod z (p ^ n : ℤ)
lemma univP_ndvd_emod_toNat {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) :
    ¬ (p ∣ (c.emod (p ^ n : ℤ)).toNat) := fun hd => hc <| by
  have hnn : 0 ≤ c.emod (p ^ n : ℤ) := Int.emod_nonneg c (by have := hp.pos; positivity)
  have hz : (p : ℤ) ∣ c.emod (p ^ n : ℤ) := by
    rw [← Int.toNat_of_nonneg hnn]; exact Int.natCast_dvd_natCast.mpr hd
  rw [← Int.emod_add_mul_ediv c (p ^ n : ℤ)]
  exact dvd_add hz (dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _)
lemma univP_exists_inv {p a n : ℕ} (hp : p.Prime) (ha : ¬ (p ∣ a)) : ∃ v, a * v ≡ 1 [MOD p ^ n] := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.pos.ne'⟩
  refine ⟨(a : ZMod (p ^ n))⁻¹.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast; rw [ZMod.natCast_zmod_val]
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime a (p ^ n)).mpr (univP_cop_pow hp ha))
lemma univP_inv_ndvd {p a v n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hv : a * v ≡ 1 [MOD p ^ n]) :
    ¬ (p ∣ v) := fun hd => by
  have h : a * v % p = 1 % p := hv.of_dvd (dvd_pow_self p (by omega))
  rw [Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right hd _), Nat.mod_eq_of_lt hp.one_lt] at h
  exact Nat.zero_ne_one h
lemma univP_mul_pos_modEq1 {p a b s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (h : a * b ≡ 1 [MOD p ^ s]) :
    1 ≤ a * b := by
  by_contra hc; have h0 : a * b = 0 := by omega
  rw [h0, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (univP_one_lt_pow hp hs)] at h
  exact Nat.zero_ne_one h
lemma univP_isCoprime_inv {p a v e : ℕ} (hp : p.Prime) (hv : a * v ≡ 1 [MOD p ^ e]) :
    IsCoprime (v : ℤ) (p ^ e : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr <| by
    cases e with | zero => simp | succ r => exact univP_cop_pow hp (univP_inv_ndvd hp (by omega) hv)
lemma univP_norm_eZ (q : ℕ) (x : ℤ) : ‖eZ q x‖ = 1 := by
  unfold eZ; rw [show 2 * ↑Real.pi * Complex.I * ↑x / ↑q = ↑(2 * Real.pi * (x : ℝ) / (q : ℝ)) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma univP_card_filter_ndvd {p : ℕ} (hp : p.Prime) (q : ℕ) :
    ((Finset.range (p * q)).filter (fun x => ¬ (p ∣ x))).card = (p - 1) * q := by
  have hp_pos : 0 < p := hp.pos
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (p * q)) (p := (p ∣ ·))
  have hd : ((Finset.range (p * q)).filter (fun x => p ∣ x)).card = q := by
    have heq : (Finset.range (p * q)).filter (fun x => p ∣ x) = (Finset.range q).image (p * ·) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hx, k, rfl⟩
        exact ⟨k, lt_of_mul_lt_mul_left hx (Nat.zero_le p), rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨Nat.mul_lt_mul_of_pos_left hk hp_pos, k, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp_pos h),
      Finset.card_range]
  rw [Finset.card_range, hd] at hpart
  have hmul : (p - 1) * q + q = p * q := by
    have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
      _ = p * q := by rw [h1]
  omega

/-- For prime `p` and `M ≥ 1`, `unitModPPow p M` has cardinality `(p - 1) * p^(M - 1)`. -/
theorem card_unitModPPow (p M : ℕ) (hp : p.Prime) (hM : 1 ≤ M) :
    (unitModPPow p M).card = (p - 1) * p ^ (M - 1) := by
  have hpow : p ^ M = p * p ^ (M - 1) := by
    cases M with | zero => omega | succ k => simp [pow_succ, mul_comm]
  unfold unitModPPow; simp_rw [univP_coprime_iff hp]; rw [hpow]
  exact univP_card_filter_ndvd hp _

/-- For prime `p` and `M ≥ 2`, `primModesPPow p M` has cardinality `(p - 1)^2 * p^(M - 2)`. -/
theorem card_primModesPPow (p M : ℕ) (hp : p.Prime) (hM : 2 ≤ M) :
    (primModesPPow p M).card = (p - 1) ^ 2 * p ^ (M - 2) := by
  have hpow : (p - 1) * p ^ (M - 1) = p * ((p - 1) * p ^ (M - 2)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, pow_succ]; ring
  unfold primModesPPow; rw [hpow, univP_card_filter_ndvd hp]; ring

/-! ## Section 2: Universal Lifting-the-Exponent and Multiplicative Order -/

/-- Binomial tail divisibility: for odd prime `p`, `p^(2r + 3)` divides
`(1 + p^(r+1)*u)^p - (1 + p^(r+2)*u)`. -/
private lemma univP_one_add_pow_p_decomp {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (r u : ℕ) :
    ∃ t : ℕ, (1 + p ^ (r + 1) * u) ^ p = 1 + p ^ (r + 2) * u + p ^ (2 * r + 3) * t := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hbin : (1 + p ^ (r + 1) * u) ^ p =
      ∑ k ∈ Finset.range (p + 1), (p ^ (r + 1) * u) ^ k * Nat.choose p k := by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun k _ => by simp
  have hsplit : ∑ k ∈ Finset.range (p + 1), (p ^ (r + 1) * u) ^ k * Nat.choose p k =
      1 + p ^ (r + 2) * u +
      ∑ k ∈ (Finset.range (p + 1)).filter (fun k => 2 ≤ k), (p ^ (r + 1) * u) ^ k * Nat.choose p k := by
    have hsub : (Finset.range (p + 1)) = insert 0 (insert 1 ((Finset.range (p + 1)).filter (2 ≤ ·))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
    conv_lhs => rw [hsub]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right]
    rw [show p ^ (r + 1) * u * p = p ^ (r + 2) * u by rw [pow_succ]; ring, add_assoc]
  have hdvd_sum : p ^ (2 * r + 3) ∣
      ∑ k ∈ (Finset.range (p + 1)).filter (fun k => 2 ≤ k), (p ^ (r + 1) * u) ^ k * Nat.choose p k := by
    refine Finset.dvd_sum fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hlt_or_eq : k < p ∨ k = p := by omega
    rcases hlt_or_eq with hkp | hk_eq
    · have hch : p ∣ Nat.choose p k := hp.dvd_choose_self (by omega) hkp
      have hpw : p ^ (2 * r + 2) ∣ (p ^ (r + 1) * u) ^ k := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by nlinarith : 2 * r + 2 ≤ (r + 1) * k)) _
      have := mul_dvd_mul hpw hch
      rwa [← pow_succ] at this
    · rw [hk_eq, Nat.choose_self, mul_one, mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by nlinarith : 2 * r + 3 ≤ (r + 1) * p)) _
  obtain ⟨t, ht⟩ := hdvd_sum
  exact ⟨t, by rw [hbin, hsplit, ht]⟩

private lemma univP_two_pow_totient_p_dvd_base {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    p ∣ 2 ^ (p - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0; exact univP_ndvd_two hp hp_odd ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0))
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hcast : ((2 ^ (p - 1) - 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; push_cast; simp [hflt]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

/-- Universal lifting-the-exponent identity for every odd Artin-primitive prime `p`. -/
theorem two_pow_totient_p_pow_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (r : ℕ) :
    2 ^ ((p - 1) * p ^ r) = 1 + p ^ (r + 1) * uCoeffP p r ∧ ¬ (p ∣ uCoeffP p r) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  induction r with
  | zero =>
    have hd : p ∣ 2 ^ (p - 1) - 1 := univP_two_pow_totient_p_dvd_base hp hp_odd
    have hge : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
    have heq : 2 ^ ((p - 1) * p ^ 0) = 1 + p ^ (0 + 1) * uCoeffP p 0 := by
      simp only [pow_zero, mul_one, zero_add, pow_one, uCoeffP]
      have := Nat.mul_div_cancel' hd; omega
    refine ⟨heq, fun hpu => ?_⟩
    obtain ⟨k, hk⟩ := hpu
    have hmod : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
      have hnat : 2 ^ (p - 1) = 1 + p ^ 2 * k := by
        simpa [pow_zero, mul_one, zero_add, pow_one, hk, sq, mul_assoc] using heq
      have h := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hnat
      push_cast at h
      rw [show (p : ZMod (p ^ 2)) ^ 2 = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) by push_cast; rfl,
        ZMod.natCast_self, zero_mul, add_zero] at h
      exact h
    have hdvd : p * (p - 1) ∣ p - 1 := by
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one hmod
    have hle : p * (p - 1) ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    have hlt : p - 1 < p * (p - 1) := by
      have : 1 < p := hp.one_lt
      have : 0 < p - 1 := by omega
      nlinarith
    omega
  | succ r ih =>
    obtain ⟨t, ht⟩ := univP_one_add_pow_p_decomp hp hp_odd r (uCoeffP p r)
    have hpow : 2 ^ ((p - 1) * p ^ (r + 1)) = 1 + p ^ (r + 2) * (uCoeffP p r + p ^ (r + 1) * t) := by
      have hstep : 2 ^ ((p - 1) * p ^ (r + 1)) = (2 ^ ((p - 1) * p ^ r)) ^ p := by
        rw [pow_succ p r, ← mul_assoc, pow_mul]
      rw [hstep, ih.1, ht]
      rw [show p ^ (2 * r + 3) = p ^ (r + 2) * p ^ (r + 1) by rw [← pow_add]; congr 1; omega]
      ring
    have hu' : uCoeffP p (r + 1) = uCoeffP p r + p ^ (r + 1) * t := by
      unfold uCoeffP
      rw [show r + 1 + 1 = r + 2 by omega, hpow, Nat.add_sub_cancel_left]
      exact Nat.mul_div_cancel_left _ (by have := hp.pos; positivity)
    refine ⟨by rw [hu', show r + 1 + 1 = r + 2 by omega]; exact hpow, fun hd => ?_⟩
    rw [hu'] at hd
    have hpt : p ∣ p ^ (r + 1) * t := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    exact ih.2 ((Nat.dvd_add_left hpt).mp hd)

/-- Exact stability of the LTE cofactor: `u_r^{(p)}` agrees with `u_{r+d}^{(p)}` modulo `p^(r+1)`. -/
theorem uCoeffP_congr_add {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (r d : ℕ) :
    uCoeffP p (r + d) ≡ uCoeffP p r [MOD p ^ (r + 1)] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    refine Nat.ModEq.trans ?_ ih
    obtain ⟨t, ht⟩ := univP_one_add_pow_p_decomp hp hp_odd (r + d) (uCoeffP p (r + d))
    have hstep : 2 ^ ((p - 1) * p ^ (r + d + 1)) =
        1 + p ^ (r + d + 2) * (uCoeffP p (r + d) + p ^ (r + d + 1) * t) := by
      have h1 : 2 ^ ((p - 1) * p ^ (r + d + 1)) = (2 ^ ((p - 1) * p ^ (r + d))) ^ p := by
        rw [pow_succ p (r + d), ← mul_assoc, pow_mul]
      rw [h1, (two_pow_totient_p_pow_eq hp hp_odd hord (r + d)).1, ht]
      rw [show p ^ (2 * (r + d) + 3) = p ^ (r + d + 2) * p ^ (r + d + 1) by
        rw [← pow_add]; congr 1; omega]
      ring
    have hu' : uCoeffP p (r + (d + 1)) = uCoeffP p (r + d) + p ^ (r + d + 1) * t := by
      rw [show r + (d + 1) = r + d + 1 by omega]
      unfold uCoeffP
      rw [show r + d + 1 + 1 = r + d + 2 by omega, hstep, Nat.add_sub_cancel_left]
      exact Nat.mul_div_cancel_left _ (by have := hp.pos; positivity)
    rw [hu']
    exact modEq_add_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _)

lemma univP_one_add_pow_lin {p : ℕ} (s n a q : ℕ) (h2s : n ≤ 2 * s) :
    (1 + p ^ s * a) ^ q ≡ 1 + p ^ s * (a * q) [MOD p ^ n] := by
  induction q with
  | zero => simp [Nat.ModEq]
  | succ q ih =>
    have hmul : (1 + p ^ s * a) ^ (q + 1) ≡ (1 + p ^ s * (a * q)) * (1 + p ^ s * a) [MOD p ^ n] :=
      pow_succ (1 + p ^ s * a) q ▸ ih.mul_right (1 + p ^ s * a)
    refine hmul.trans ?_
    rw [show (1 + p ^ s * (a * q)) * (1 + p ^ s * a) =
        1 + p ^ s * (a * (q + 1)) + p ^ (2 * s) * (a ^ 2 * q) by
      rw [show p ^ (2 * s) = p ^ s * p ^ s by rw [← pow_add]; congr 1; omega]; ring]
    exact modEq_add_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p h2s) _)

lemma univP_two_pow_totient_mul {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (r q : ℕ) :
    2 ^ ((p - 1) * p ^ r * q) = (1 + p ^ (r + 1) * uCoeffP p r) ^ q := by
  rw [pow_mul, (two_pow_totient_p_pow_eq hp hp_odd hord r).1]

private lemma univP_order_two_mod_p {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (j : ℕ) :
    2 ^ j ≡ 1 [MOD p] ↔ p - 1 ∣ j := by
  constructor
  · intro hj
    have hd : p ∣ 2 ^ j - 1 := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
      simpa using (Nat.modEq_iff_dvd' h1).mp hj.symm
    obtain ⟨t, ht⟩ := hd
    have heq : 2 ^ j = 1 + p * t := by have := Nat.one_le_pow j 2 (by norm_num); omega
    obtain ⟨s, hs⟩ := univP_one_add_pow_p_decomp hp hp_odd 0 t
    simp only [zero_add, pow_one, mul_zero, pow_two] at hs
    have hpow : (2 : ZMod (p ^ 2)) ^ (j * p) = 1 := by
      rw [pow_mul]
      have hnat : (2 ^ j) ^ p = 1 + p ^ 2 * (t + p * s) := by
        rw [heq, hs, show p ^ 3 = p ^ 2 * p by ring]; ring
      have h := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hnat
      push_cast at h
      rw [show (p : ZMod (p ^ 2)) ^ 2 = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) by push_cast; rfl,
        ZMod.natCast_self, zero_mul, add_zero] at h
      exact h
    have hdvd : p * (p - 1) ∣ p * j := by
      rw [← hord, mul_comm p j]; exact orderOf_dvd_of_pow_eq_one hpow
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
  · rintro ⟨q, rfl⟩
    have h0 := (two_pow_totient_p_pow_eq hp hp_odd hord 0).1
    simp only [pow_zero, mul_one, zero_add, pow_one] at h0
    rw [pow_mul, h0]
    exact ((modEq_add_dvd (dvd_mul_right p (uCoeffP p 0))).pow q).trans (by simp [Nat.ModEq])

/-- Exact multiplicative order of `2` modulo `p^M`: `(p - 1) * p^(M - 1)` for all `M ≥ 1`. -/
theorem order_two_mod_p_pow {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 1 ≤ M) (j : ℕ) :
    2 ^ j ≡ 1 [MOD p ^ M] ↔ (p - 1) * p ^ (M - 1) ∣ j := by
  constructor
  · intro hj; induction M with
    | zero => omega
    | succ k ih => cases k with
      | zero =>
        simp only [Nat.add_sub_cancel, pow_zero, mul_one] at hj ⊢
        exact (univP_order_two_mod_p hp hp_odd hord j).mp (by simpa using hj)
      | succ k =>
        obtain ⟨q, rfl⟩ := ih (by omega) (hj.of_dvd (Nat.pow_dvd_pow p (by omega)))
        rw [univP_two_pow_totient_mul hp hp_odd hord] at hj
        have hcong := (univP_one_add_pow_lin (k + 1) (k + 2) (uCoeffP p k) q (by omega)).symm.trans hj
        have hd : p ^ (k + 2) ∣ p ^ (k + 1) * (uCoeffP p k * q) := by
          simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)).mp hcong.symm
        have hp_dvd : p ∣ uCoeffP p k * q :=
          (Nat.mul_dvd_mul_iff_left (by have := hp.pos; positivity : 0 < p ^ (k + 1))).mp
            (by rwa [pow_succ] at hd)
        have hu := (two_pow_totient_p_pow_eq hp hp_odd hord k).2
        obtain ⟨q', rfl⟩ : p ∣ q := (hp.dvd_mul.mp hp_dvd).resolve_left hu
        exact ⟨q', by simp only [Nat.add_sub_cancel, pow_succ]; ring⟩
  · rintro ⟨q, rfl⟩
    rw [univP_two_pow_totient_mul hp hp_odd hord, show M - 1 + 1 = M by omega]
    exact ((modEq_add_dvd (dvd_mul_right (p ^ M) (uCoeffP p (M - 1)))).pow q).trans (by simp [Nat.ModEq])

lemma univP_two_pow_modEq_iff_order_dvd {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 1 ≤ M) (a b : ℕ) :
    2 ^ a ≡ 2 ^ b [MOD p ^ M] ↔ a ≡ b [MOD (p - 1) * p ^ (M - 1)] := by
  have haux : ∀ x y, x ≤ y → (2 ^ x ≡ 2 ^ y [MOD p ^ M] ↔ x ≡ y [MOD (p - 1) * p ^ (M - 1)]) :=
    fun x y hxy => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
      have hcop : Nat.Coprime (p ^ M) (2 ^ x) :=
        (((univP_coprime_iff hp).mpr (univP_ndvd_two hp hp_odd)).symm.pow_left M).pow_right x
      have h1 : 2 ^ x ≡ 2 ^ (x + d) [MOD p ^ M] ↔ 2 ^ d ≡ 1 [MOD p ^ M] :=
        ⟨fun h => (Nat.ModEq.cancel_left_of_coprime hcop (by simpa [pow_add] using h)).symm,
         fun h => by simpa [pow_add] using h.symm.mul_left (2 ^ x)⟩
      rw [h1, order_two_mod_p_pow hp hp_odd hord M hM d]
      exact ⟨fun ⟨k, hk⟩ => (modEq_of_eq_add_mul (by rw [hk])).symm,
        fun h => by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right x d)).mp h⟩
  rcases le_total a b with h | h
  · exact haux a b h
  · exact ⟨fun h' => (haux b a h |>.mp h'.symm).symm, fun h' => (haux b a h |>.mpr h'.symm).symm⟩

/-! ## Section 3: Discrete Logarithm and Multiplicative Characters mod `p^M` -/

/-- Existence and uniqueness of the discrete logarithm base `2` modulo `p^M`. -/
theorem existsUnique_dlogPPow {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M : ℕ) (hM : 1 ≤ M) (w : ℕ) (hw : ¬ (p ∣ w)) :
    ∃! j, j < (p - 1) * p ^ (M - 1) ∧ 2 ^ j ≡ w [MOD p ^ M] := by
  let f : ℕ → ℕ := fun j => 2 ^ j % p ^ M
  have hmaps : Set.MapsTo f (Finset.range ((p - 1) * p ^ (M - 1))) (unitModPPow p M) := fun j _ =>
    Finset.mem_coe.mpr ((univP_mem_unitModPPow_iff hp).mpr
      ⟨Nat.mod_lt _ (by have := hp.pos; positivity),
        univP_ndvd_mod hM fun h => univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow h)⟩)
  have hinj : Set.InjOn f (Finset.range ((p - 1) * p ^ (M - 1))) := fun a ha b hb hab => by
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
      (univP_two_pow_modEq_iff_order_dvd hp hp_odd hord M hM a b).mp hab
  have hsurj := Finset.surjOn_of_injOn_of_card_le f hmaps hinj
    (by rw [Finset.card_range, card_unitModPPow p M hp hM])
  have hwm : w % p ^ M ∈ (unitModPPow p M : Set ℕ) :=
    Finset.mem_coe.mpr ((univP_mem_unitModPPow_iff hp).mpr
      ⟨Nat.mod_lt _ (by have := hp.pos; positivity), univP_ndvd_mod hM hw⟩)
  obtain ⟨j, hj, hfj⟩ := hsurj hwm
  exact ⟨j, ⟨Finset.mem_range.mp hj, hfj⟩, fun k ⟨hk, hfk⟩ =>
    hinj (Finset.mem_range.mpr hk) hj (by simpa [f, Nat.ModEq] using hfk.trans hfj.symm)⟩

/-- Discrete logarithm base `2` modulo `p^M` (defaults to `0` when hypotheses fail). -/
noncomputable def dlogPPow (p M w : ℕ) : ℕ :=
  if h : p.Prime ∧ p % 2 = 1 ∧ orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) ∧ 1 ≤ M ∧ ¬ (p ∣ w) then
    (existsUnique_dlogPPow h.1 h.2.1 h.2.2.1 M h.2.2.2.1 w h.2.2.2.2).choose
  else 0

lemma univP_dlogPPow_lt {p M w : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hw : ¬ (p ∣ w)) :
    dlogPPow p M w < (p - 1) * p ^ (M - 1) := by
  have h : p.Prime ∧ p % 2 = 1 ∧ orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) ∧ 1 ≤ M ∧ ¬ (p ∣ w) :=
    ⟨hp, hp_odd, hord, hM, hw⟩
  unfold dlogPPow; rw [dite_eq_left h]
  exact (existsUnique_dlogPPow hp hp_odd hord M hM w hw).choose_spec.1.1

lemma univP_two_pow_dlogPPow {p M w : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hw : ¬ (p ∣ w)) :
    2 ^ dlogPPow p M w ≡ w [MOD p ^ M] := by
  have h : p.Prime ∧ p % 2 = 1 ∧ orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) ∧ 1 ≤ M ∧ ¬ (p ∣ w) :=
    ⟨hp, hp_odd, hord, hM, hw⟩
  unfold dlogPPow; rw [dite_eq_left h]
  exact (existsUnique_dlogPPow hp hp_odd hord M hM w hw).choose_spec.1.2

lemma univP_dlogPPow_eq_of_pow_modEq {p M w j : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hw : ¬ (p ∣ w))
    (hj : 2 ^ j ≡ w [MOD p ^ M]) : dlogPPow p M w ≡ j [MOD (p - 1) * p ^ (M - 1)] :=
  (univP_two_pow_modEq_iff_order_dvd hp hp_odd hord M hM _ _).mp
    ((univP_two_pow_dlogPPow hp hp_odd hord hM hw).trans hj.symm)

lemma univP_dlogPPow_mod_eq {p M w₁ w₂ : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hw₁ : ¬ (p ∣ w₁))
    (hcong : w₁ ≡ w₂ [MOD p ^ M]) : dlogPPow p M w₁ = dlogPPow p M w₂ := by
  have hw₂ := univP_ndvd_of_modEq hM hw₁ hcong
  have h := univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM hw₂
    ((univP_two_pow_dlogPPow hp hp_odd hord hM hw₁).trans hcong)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt (univP_dlogPPow_lt hp hp_odd hord hM hw₁),
    Nat.mod_eq_of_lt (univP_dlogPPow_lt hp hp_odd hord hM hw₂)] using h.symm

lemma univP_dlogPPow_mul {p M w₁ w₂ : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M)
    (hw₁ : ¬ (p ∣ w₁)) (hw₂ : ¬ (p ∣ w₂)) :
    dlogPPow p M (w₁ * w₂) ≡ dlogPPow p M w₁ + dlogPPow p M w₂ [MOD (p - 1) * p ^ (M - 1)] :=
  univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM (univP_ndvd_mul hp hw₁ hw₂)
    (pow_add 2 _ _ ▸ (univP_two_pow_dlogPPow hp hp_odd hord hM hw₁).mul
      (univP_two_pow_dlogPPow hp hp_odd hord hM hw₂))

/-- Compatibility of discrete logarithms across adjacent levels `M` and `M + 1`. -/
theorem dlogPPow_lift_compat {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M w : ℕ) (hM : 1 ≤ M) (hw : ¬ (p ∣ w)) :
    dlogPPow p (M + 1) w ≡ dlogPPow p M w [MOD (p - 1) * p ^ (M - 1)] :=
  (univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM hw
    ((univP_two_pow_dlogPPow hp hp_odd hord (by omega) hw).of_dvd
      (Nat.pow_dvd_pow p (by omega)))).symm

lemma univP_dlogPPow_one_add_lin {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (s n v t : ℕ)
    (hs : 1 ≤ s) (hsn : s ≤ n) (h2s : n ≤ 2 * s)
    (hv : uCoeffP p (s - 1) * v ≡ 1 [MOD p ^ (n - s)]) :
    dlogPPow p n (1 + p ^ s * t) ≡ (p - 1) * p ^ (s - 1) * (v * t) [MOD (p - 1) * p ^ (n - 1)] := by
  refine univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord (by omega) (univP_ndvd_one_add hp hs) ?_
  rw [univP_two_pow_totient_mul hp hp_odd hord, show s - 1 + 1 = s by omega]
  have hmul : uCoeffP p (s - 1) * (v * t) ≡ t [MOD p ^ (n - s)] := by
    rw [← mul_assoc]; simpa using hv.mul_right t
  have hmulp := hmul.mul_left' (p ^ s)
  rw [univP_pow_sub hsn] at hmulp
  exact (univP_one_add_pow_lin s n (uCoeffP p (s - 1)) (v * t) h2s).trans (hmulp.add_left 1)

/-- Multiplicative character `χ_{M, m}^{(p)}(w)` on `(ℤ / p^M ℤ)ˣ`. -/
noncomputable def chiPPow (p M m w : ℕ) : ℂ :=
  eZ ((p - 1) * p ^ (M - 1)) ((m : ℤ) * dlogPPow p M w)

lemma univP_norm_chiPPow (p M m w : ℕ) : ‖chiPPow p M m w‖ = 1 := univP_norm_eZ _ _

lemma univP_chiPPow_mul_conj (p M m w : ℕ) :
    chiPPow p M m w * starRingEnd ℂ (chiPPow p M m w) = 1 := by
  unfold chiPPow; rw [eZ_mul_conj, sub_self, eZ_zero]

lemma univP_chiPPow_mod_eq {p M m w₁ w₂ : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M) (hw₁ : ¬ (p ∣ w₁))
    (hcong : w₁ ≡ w₂ [MOD p ^ M]) : chiPPow p M m w₁ = chiPPow p M m w₂ := by
  simp only [chiPPow, univP_dlogPPow_mod_eq hp hp_odd hord hM hw₁ hcong]

lemma univP_chiPPow_mul {p M m w₁ w₂ : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M)
    (hw₁ : ¬ (p ∣ w₁)) (hw₂ : ¬ (p ∣ w₂)) :
    chiPPow p M m (w₁ * w₂) = chiPPow p M m w₁ * chiPPow p M m w₂ := by
  have hp_pos : 0 < (p - 1) * p ^ (M - 1) :=
    Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  unfold chiPPow; rw [← eZ_add, ← mul_add]
  exact eZ_modEq hp_pos (by exact_mod_cast (univP_dlogPPow_mul hp hp_odd hord hM hw₁ hw₂).mul_left m)

lemma univP_chiPPow_lift_mul_p {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M m w : ℕ) (hM : 1 ≤ M) (hw : ¬ (p ∣ w)) :
    chiPPow p (M + 1) (p * m) w = chiPPow p M m w := by
  have hpos : 0 < (p - 1) * p ^ (M - 1) :=
    Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  unfold chiPPow
  rw [show (p - 1) * p ^ (M + 1 - 1) = ((p - 1) * p ^ (M - 1)) * p by
        cases M with | zero => omega | succ k => simp [pow_succ]; ring,
    show ((p * m : ℕ) : ℤ) * dlogPPow p (M + 1) w =
        ((p : ℕ) : ℤ) * ((m : ℤ) * dlogPPow p (M + 1) w) by push_cast; ring,
    eZ_div_mul _ p hp.pos]
  exact eZ_modEq hpos (by exact_mod_cast (dlogPPow_lift_compat hp hp_odd hord M w hM hw).mul_left m)

/-- Linearised character evaluation on `1 + p^s * t` when `n ≤ 2 * s`. -/
theorem chiPPow_one_add_lin {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (s n m v t : ℕ)
    (hs : 1 ≤ s) (hsn : s ≤ n) (h2s : n ≤ 2 * s)
    (hv : uCoeffP p (s - 1) * v ≡ 1 [MOD p ^ (n - s)]) :
    chiPPow p n m (1 + p ^ s * t) = eZ (p ^ (n - s)) ((m : ℤ) * v * t) := by
  have hpos_n : 0 < (p - 1) * p ^ (n - 1) :=
    Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  have hpos_s : 0 < (p - 1) * p ^ (s - 1) :=
    Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  unfold chiPPow
  have hd : ((m * dlogPPow p n (1 + p ^ s * t) : ℕ) : ℤ) ≡
      ((m * ((p - 1) * p ^ (s - 1) * (v * t)) : ℕ) : ℤ) [ZMOD ((p - 1) * p ^ (n - 1) : ℕ)] :=
    Int.natCast_modEq_iff.mpr
      ((univP_dlogPPow_one_add_lin hp hp_odd hord s n v t hs hsn h2s hv).mul_left m)
  refine (eZ_modEq hpos_n (by simpa [Nat.cast_mul] using hd)).trans ?_
  have hc : (p - 1) * p ^ (n - 1) = p ^ (n - s) * ((p - 1) * p ^ (s - 1)) := by
    rw [show n - 1 = (n - s) + (s - 1) by omega, pow_add]; ring
  rw [hc, show (m : ℤ) * (((p - 1 : ℕ) : ℤ) * (p : ℤ) ^ (s - 1) * ((v : ℤ) * t)) =
      (((p - 1) * p ^ (s - 1) : ℕ) : ℤ) * ((m : ℤ) * v * t) by push_cast; ring]
  exact eZ_div_mul _ _ hpos_s _

/-- Character orthogonality for `chiPPow` over `unitModPPow p M` (`M ≥ 1`). -/
theorem chiPPow_char_orthog {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M m₁ m₂ : ℕ) (hM : 1 ≤ M)
    (hm₁ : m₁ < (p - 1) * p ^ (M - 1)) (hm₂ : m₂ < (p - 1) * p ^ (M - 1)) :
    ∑ w ∈ unitModPPow p M, starRingEnd ℂ (chiPPow p M m₁ w) * chiPPow p M m₂ w =
      if m₁ = m₂ then (((p - 1) * p ^ (M - 1) : ℕ) : ℂ) else 0 := by
  set q := (p - 1) * p ^ (M - 1)
  have hq_pos : 0 < q := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  rw [Finset.sum_congr rfl fun w _ => by
    unfold chiPPow; rw [mul_comm, eZ_mul_conj, ← sub_mul]]
  have hbij : ∑ w ∈ unitModPPow p M, eZ q (((m₂ : ℤ) - m₁) * dlogPPow p M w) =
      ∑ j ∈ Finset.range q, eZ q (((m₂ : ℤ) - m₁) * j) :=
    Finset.sum_nbij (dlogPPow p M)
      (fun w hw => Finset.mem_range.mpr
        (univP_dlogPPow_lt hp hp_odd hord hM ((univP_mem_unitModPPow_iff hp).mp hw).2))
      (fun w₁ hw₁ w₂ hw₂ heq => by
        have h1 := (univP_mem_unitModPPow_iff hp).mp hw₁
        have h2 := (univP_mem_unitModPPow_iff hp).mp hw₂
        have hc : w₁ ≡ w₂ [MOD p ^ M] :=
          (univP_two_pow_dlogPPow hp hp_odd hord hM h1.2).symm.trans
            (heq ▸ univP_two_pow_dlogPPow hp hp_odd hord hM h2.2)
        simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using hc)
      (fun j hj => by
        rw [Finset.mem_coe, Finset.mem_range] at hj
        have hnd := univP_ndvd_mod hM
          (fun h => univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow h) : ¬ (p ∣ 2 ^ j))
        have hdl : dlogPPow p M (2 ^ j % p ^ M) ≡ j [MOD q] :=
          univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM hnd (Nat.mod_modEq _ _).symm
        refine ⟨2 ^ j % p ^ M, Finset.mem_coe.mpr ((univP_mem_unitModPPow_iff hp).mpr
          ⟨Nat.mod_lt _ (by have := hp.pos; positivity), hnd⟩), ?_⟩
        change dlogPPow p M (2 ^ j % p ^ M) % q = j % q at hdl
        rwa [Nat.mod_eq_of_lt (univP_dlogPPow_lt hp hp_odd hord hM hnd), Nat.mod_eq_of_lt hj] at hdl)
      (fun _ _ => rfl)
  rw [hbij, eZ_geom_sum hq_pos]
  have hiff : (q : ℤ) ∣ (m₂ : ℤ) - m₁ ↔ m₁ = m₂ :=
    ⟨fun ⟨k, hk⟩ => by
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk; omega, fun h => by subst h; simp⟩
  by_cases he : m₁ = m₂
  · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]
  · rw [ite_eq_right (mt hiff.mp he), ite_eq_right he]

/-- Point orthogonality for `chiPPow` over all `(p - 1) * p^(M - 1)` modes (`M ≥ 1`). -/
theorem chiPPow_point_orthog {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M w₁ w₂ : ℕ) (hM : 1 ≤ M)
    (hw₁ : w₁ ∈ unitModPPow p M) (hw₂ : w₂ ∈ unitModPPow p M) :
    ∑ m ∈ Finset.range ((p - 1) * p ^ (M - 1)),
        chiPPow p M m w₁ * starRingEnd ℂ (chiPPow p M m w₂) =
      if w₁ = w₂ then (((p - 1) * p ^ (M - 1) : ℕ) : ℂ) else 0 := by
  set q := (p - 1) * p ^ (M - 1)
  have hq_pos : 0 < q := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  have h1 := (univP_mem_unitModPPow_iff hp).mp hw₁
  have h2 := (univP_mem_unitModPPow_iff hp).mp hw₂
  have hd1 := univP_dlogPPow_lt hp hp_odd hord hM h1.2
  have hd2 := univP_dlogPPow_lt hp hp_odd hord hM h2.2
  have hsub : ∀ m ∈ Finset.range q,
      chiPPow p M m w₁ * starRingEnd ℂ (chiPPow p M m w₂) =
      eZ q (((dlogPPow p M w₁ : ℤ) - dlogPPow p M w₂) * m) := fun m _ => by
    unfold chiPPow; rw [eZ_mul_conj]; congr 1; ring
  rw [Finset.sum_congr rfl hsub, eZ_geom_sum hq_pos]
  have hiff : (q : ℤ) ∣ (dlogPPow p M w₁ : ℤ) - dlogPPow p M w₂ ↔ w₁ = w₂ :=
    ⟨fun ⟨k, hk⟩ => by
      have hk0 : k = 0 := by
        nlinarith [show (dlogPPow p M w₁ : ℤ) < q by exact_mod_cast hd1,
          show (dlogPPow p M w₂ : ℤ) < q by exact_mod_cast hd2]
      have hdeq : dlogPPow p M w₁ = dlogPPow p M w₂ := by rw [hk0, mul_zero] at hk; omega
      have hc : w₁ ≡ w₂ [MOD p ^ M] :=
        (univP_two_pow_dlogPPow hp hp_odd hord hM h1.2).symm.trans
          (hdeq ▸ univP_two_pow_dlogPPow hp hp_odd hord hM h2.2)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using hc,
     fun h => by subst h; simp⟩
  by_cases he : w₁ = w₂
  · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]
  · rw [ite_eq_right (mt hiff.mp he), ite_eq_right he]

/-- Primitive-mode orthogonality for `chiPPow` over `primModesPPow p M` (`M ≥ 2`). -/
theorem chiPPow_prim_orthog {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (M w₁ w₂ : ℕ) (hM : 2 ≤ M)
    (hw₁ : w₁ ∈ unitModPPow p M) (hw₂ : w₂ ∈ unitModPPow p M) :
    ∑ m ∈ primModesPPow p M, chiPPow p M m w₁ * starRingEnd ℂ (chiPPow p M m w₂) =
      (if w₁ = w₂ then (((p - 1) * p ^ (M - 1) : ℕ) : ℂ) else 0) -
      (if w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1) then (((p - 1) * p ^ (M - 2) : ℕ) : ℂ) else 0) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range ((p - 1) * p ^ (M - 1)))
    (p := fun m => ¬ (p ∣ m)) (f := fun m => chiPPow p M m w₁ * starRingEnd ℂ (chiPPow p M m w₂))
  have hpow : (p - 1) * p ^ (M - 1) = p * ((p - 1) * p ^ (M - 2)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, pow_succ]; ring
  have h1 := (univP_mem_unitModPPow_iff hp).mp hw₁
  have h2 := (univP_mem_unitModPPow_iff hp).mp hw₂
  have himp : ∑ m ∈ (Finset.range ((p - 1) * p ^ (M - 1))).filter (fun m => ¬¬ (p ∣ m)),
      chiPPow p M m w₁ * starRingEnd ℂ (chiPPow p M m w₂) =
      if w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1) then (((p - 1) * p ^ (M - 2) : ℕ) : ℂ) else 0 := by
    have hc : ∀ k w, ¬ (p ∣ w) → chiPPow p M (p * k) w = chiPPow p (M - 1) k (w % p ^ (M - 1)) :=
      fun k w hw => by
        have h := univP_chiPPow_lift_mul_p hp hp_odd hord (M - 1) k w (by omega) hw
        rw [show M - 1 + 1 = M by omega] at h
        exact h.trans (univP_chiPPow_mod_eq hp hp_odd hord (by omega) hw (Nat.mod_modEq _ _).symm)
    have hnb : ∑ k ∈ Finset.range ((p - 1) * p ^ (M - 2)),
        chiPPow p (M - 1) k (w₁ % p ^ (M - 1)) *
          starRingEnd ℂ (chiPPow p (M - 1) k (w₂ % p ^ (M - 1))) =
      ∑ m ∈ (Finset.range ((p - 1) * p ^ (M - 1))).filter (fun m => ¬¬ (p ∣ m)),
        chiPPow p M m w₁ * starRingEnd ℂ (chiPPow p M m w₂) := by
      refine Finset.sum_nbij (p * ·)
        (fun k hk => by
          have hk' : k < (p - 1) * p ^ (M - 2) := Finset.mem_range.mp hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (by rw [hpow]; exact Nat.mul_lt_mul_of_pos_left hk' hp.pos),
            not_not.mpr (dvd_mul_right _ _)⟩)
        (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)
        (fun m hm => by
          have hm' : m < (p - 1) * p ^ (M - 1) ∧ p ∣ m := by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, not_not] at hm; exact hm
          obtain ⟨k, rfl⟩ := hm'.2
          refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
          exact lt_of_mul_lt_mul_left (hpow ▸ hm'.1) (Nat.zero_le p))
        (fun k _ => by rw [hc k w₁ h1.2, hc k w₂ h2.2])
    have hpt := chiPPow_point_orthog hp hp_odd hord (M - 1)
      (w₁ % p ^ (M - 1)) (w₂ % p ^ (M - 1)) (by omega)
      ((univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (by have := hp.pos; positivity),
        univP_ndvd_mod (by omega) h1.2⟩)
      ((univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (by have := hp.pos; positivity),
        univP_ndvd_mod (by omega) h2.2⟩)
    rw [show M - 1 - 1 = M - 2 by omega] at hpt
    rw [← hnb, hpt]
  unfold primModesPPow
  rw [chiPPow_point_orthog hp hp_odd hord M w₁ w₂ (by omega) hw₁ hw₂, himp] at hsplit
  exact eq_sub_of_add_eq hsplit

/-! ## Section 4: Universal Coupling Kernels and `C`-Scaling Covariance -/

/-- General `k`-step `p`-adic Syracuse coupling kernel `K_{M, k}^{(p)}(C, m', m)`. -/
noncomputable def syracuseKStepKernelP (p M k : ℕ) (C : ℤ) (m' m : ℕ) : ℂ :=
  (1 / (((p - 1) * p ^ (M - 1) : ℕ) : ℂ)) *
    ∑ w ∈ unitModPPow p M, chiPPow p M m w *
      starRingEnd ℂ (chiPPow p (M + k) m' ((p ^ k * (w : ℤ) + C).emod (p ^ (M + k) : ℤ)).toNat)

/-- Primitive 1-step inter-level `p`-adic Syracuse coupling kernel `G_M^{(p)}(c, m', m)`. -/
noncomputable def syracuseCouplingGP (p M : ℕ) (c : ℤ) (m' m : ℕ) : ℂ :=
  (1 / (((p - 1) * p ^ (M - 1) : ℕ) : ℂ)) *
    ∑ w ∈ unitModPPow p M, chiPPow p M m w *
      starRingEnd ℂ (chiPPow p (M + 1) m' ((p * (w : ℤ) + c).emod (p ^ (M + 1) : ℤ)).toNat)

lemma univP_syracuseCouplingGP_eq_kStep_one (p M : ℕ) (c : ℤ) (m' m : ℕ) :
    syracuseCouplingGP p M c m' m = syracuseKStepKernelP p M 1 c m' m := by
  simp [syracuseCouplingGP, syracuseKStepKernelP]

/-- Exact `C`-scaling covariance for the universal `k`-step kernel (`∀ p ∤ C`). -/
theorem syracuseKStepKernelP_c_covariance {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (C : ℤ) (hC : ¬ ((p : ℤ) ∣ C)) (m' m : ℕ) :
    syracuseKStepKernelP p M k C m' m =
      chiPPow p M m (C.emod (p ^ M : ℤ)).toNat *
        starRingEnd ℂ (chiPPow p (M + k) m' (C.emod (p ^ (M + k) : ℤ)).toNat) *
        syracuseKStepKernelP p M k 1 m' m := by
  set cM := (C.emod (p ^ M : ℤ)).toNat
  set cMk := (C.emod (p ^ (M + k) : ℤ)).toNat
  have hcM : ¬ (p ∣ cM) := univP_ndvd_emod_toNat hp hM C hC
  have hcMk : ¬ (p ∣ cMk) := univP_ndvd_emod_toNat hp (by omega) C hC
  obtain ⟨v, hv⟩ := univP_exists_inv hp (n := M) hcM
  unfold syracuseKStepKernelP
  rw [← mul_assoc, mul_comm (chiPPow p M m cM * starRingEnd ℂ (chiPPow p (M + k) m' cMk)), mul_assoc]
  refine congrArg ((1 / (((p - 1) * p ^ (M - 1) : ℕ) : ℂ)) * ·) ?_
  rw [Finset.mul_sum]; symm
  refine Finset.sum_nbij (fun u => (cM * u) % p ^ M)
    (fun u hu => (univP_mem_unitModPPow_iff hp).mpr
      ⟨Nat.mod_lt _ (by have := hp.pos; positivity),
        univP_ndvd_mod hM (univP_ndvd_mul hp hcM ((univP_mem_unitModPPow_iff hp).mp hu).2)⟩)
    (fun u₁ hu₁ u₂ hu₂ heq => by
      have h1 := (univP_mem_unitModPPow_iff hp).mp hu₁
      have h2 := (univP_mem_unitModPPow_iff hp).mp hu₂
      have hc : u₁ ≡ u₂ [MOD p ^ M] := Nat.ModEq.cancel_left_of_coprime (univP_cop_pow hp hcM).symm heq
      simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using hc)
    (fun w hw => by
      have hwm := (univP_mem_unitModPPow_iff hp).mp hw
      have hc : cM * ((v * w) % p ^ M) ≡ w [MOD p ^ M] :=
        ((Nat.mod_modEq _ _).mul_left cM).trans (by rw [← mul_assoc]; simpa using hv.mul_right w)
      exact ⟨(v * w) % p ^ M, Finset.mem_coe.mpr ((univP_mem_unitModPPow_iff hp).mpr
        ⟨Nat.mod_lt _ (by have := hp.pos; positivity),
          univP_ndvd_mod hM (univP_ndvd_mul hp (univP_inv_ndvd hp hM hv) hwm.2)⟩),
        by simpa [Nat.ModEq, Nat.mod_eq_of_lt hwm.1] using hc⟩)
    (fun u hu => by
      have hup := ((univP_mem_unitModPPow_iff hp).mp hu).2
      have hpku := univP_ndvd_pk_add1 hp (u := u) hk
      have h1 : ((((cM * u) % p ^ M : ℕ) : ℤ)) ≡ C * u [ZMOD (p ^ M : ℤ)] :=
        (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)).trans ((univP_emod_toNat_modEq hp M C).mul_right u)
      have h2a : (p : ℤ) ^ k * (((cM * u) % p ^ M : ℕ) : ℤ) ≡
          (p : ℤ) ^ k * (C * u) [ZMOD (p ^ (M + k) : ℤ)] := by
        have hm := Int.modEq_iff_dvd.mp h1
        have hpw : (p : ℤ) ^ k * (p : ℤ) ^ M = (p : ℤ) ^ (M + k) := by rw [← pow_add]; congr 1; omega
        rw [Int.modEq_iff_dvd, ← hpw]
        exact by convert mul_dvd_mul_left ((p : ℤ) ^ k) hm using 1; ring
      have h2 : (p : ℤ) ^ k * (((cM * u) % p ^ M : ℕ) : ℤ) + C ≡
          (cMk : ℤ) * ((p ^ k * u + 1 : ℕ) : ℤ) [ZMOD (p ^ (M + k) : ℤ)] :=
        (h2a.add_right C).trans (by
          rw [show (p : ℤ) ^ k * (C * u) + C = C * ((p ^ k * u + 1 : ℕ) : ℤ) by push_cast; ring]
          exact (univP_emod_toNat_modEq hp (M + k) C).symm.mul_right _)
      have harg : ((p ^ k * (((cM * u) % p ^ M : ℕ) : ℤ) + C).emod (p ^ (M + k) : ℤ)).toNat =
          (cMk * (p ^ k * u + 1)) % p ^ (M + k) := by
        have he : (p ^ k * (((cM * u) % p ^ M : ℕ) : ℤ) + C).emod (p ^ (M + k) : ℤ) =
            ((cMk * (p ^ k * u + 1) : ℕ) : ℤ).emod (p ^ (M + k) : ℤ) := h2
        rw [he]; exact univP_nat_emod_toNat _ _ _
      have harg1 : ((p ^ k * (u : ℤ) + 1).emod (p ^ (M + k) : ℤ)).toNat =
          (p ^ k * u + 1) % p ^ (M + k) := by
        have : (p ^ k * (u : ℤ) + 1) = ((p ^ k * u + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [this]; exact univP_nat_emod_toNat _ _ _
      have hcu : chiPPow p M m ((cM * u) % p ^ M) = chiPPow p M m cM * chiPPow p M m u := by
        rw [univP_chiPPow_mod_eq hp hp_odd hord hM
              (univP_ndvd_mod hM (univP_ndvd_mul hp hcM hup)) (Nat.mod_modEq _ _),
          univP_chiPPow_mul hp hp_odd hord hM hcM hup]
      have harg_c := univP_chiPPow_mod_eq hp hp_odd hord (M := M + k) (m := m') (by omega : 1 ≤ M + k)
        (univP_ndvd_mod (by omega : 1 ≤ M + k) (univP_ndvd_mul hp hcMk hpku))
        (Nat.mod_modEq (cMk * (p ^ k * u + 1)) (p ^ (M + k)))
      have harg_m := univP_chiPPow_mul hp hp_odd hord (M := M + k) (m := m') (by omega : 1 ≤ M + k) hcMk hpku
      have harg_1 := univP_chiPPow_mod_eq hp hp_odd hord (M := M + k) (m := m') (by omega : 1 ≤ M + k)
        (univP_ndvd_mod (by omega : 1 ≤ M + k) hpku) (Nat.mod_modEq (p ^ k * u + 1) (p ^ (M + k)))
      rw [hcu, harg, harg_c, harg_m, harg1, harg_1, map_mul]
      ring)

end CollatzAnalytic
