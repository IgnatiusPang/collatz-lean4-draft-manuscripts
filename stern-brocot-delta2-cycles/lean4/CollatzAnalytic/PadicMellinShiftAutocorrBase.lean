/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicMellinFactorisationBase
import CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase

/-!
# Odd-Prime `p`-Adic Mellin Shift Autocorrelation Base (`SB-734` Pillar A)

Unconditional, non-closing finite-ring shift autocorrelation decomposition of `SB-733` for all
odd primes `p ≥ 3`, all `p ∤ c`, and all `M = m + 1 ≥ 2` (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero legacy
`#613`/`#614`/`#689` hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).

Orientation: for complex `f ∈ V_m`,
`∑_{χ ∈ primChars p (m+1)} ‖mellinFT (ecOp ... f) χ‖² * χ(2)^k = haarInner (shiftedTildeOp ... f) f`
(conjugate of `haarInner f (shiftedTildeOp ... f)`; equal for real `f`).
Operator norm note: we prove the exact `widehat{U_1}`-orbit average and universal `bound_{d₁}`
upper bound without equating the orbit-average maximum with `‖K_p‖_{V_m → V_{m+1}}²` for `m ≥ 2`.
-/

namespace CollatzAnalytic.PadicMellinShiftAutocorrBase

noncomputable section
open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase

/-! ## 1. Order Compatibility, Shift Quotient, and Physical Shift Operator -/
private lemma char_two_pow_ord_eq_one {p m : ℕ} [NeZero (p ^ (m + 1))] (hp_odd : p % 2 = 1)
    (χ : DirichletCharacter ℂ (p ^ (m + 1))) :
    χ (2 : ZMod (p ^ (m + 1))) ^ ordTwoModPow p (m + 1) hp_odd = 1 := by
  rw [show (2 : ZMod (p ^ (m + 1))) = (twoUnit p (m + 1) hp_odd : ZMod (p ^ (m + 1))) from rfl, ← map_pow, ← Units.val_pow_eq_pow_val]
  change χ ((twoUnit p (m + 1) hp_odd ^ orderOf (twoUnit p (m + 1) hp_odd) : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) = 1
  rw [pow_orderOf_eq_one, Units.val_one, map_one]
/-- Exact compatibility between `ordTwoModPow p 1` and `orderOfTwoModP p`. -/
theorem ordTwoModPow_one_eq_orderOfTwoModP {p : ℕ} [NeZero (p ^ 1)] [NeZero p] (hp_odd : p % 2 = 1) :
    ordTwoModPow p 1 hp_odd = orderOfTwoModP p := by
  unfold ordTwoModPow orderOfTwoModP; let φ : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have h2 : φ (twoUnit p 1 hp_odd : ZMod (p ^ 1)) = (2 : ZMod p) := map_ofNat φ 2; have hpow : ∀ k : ℕ, twoUnit p 1 hp_odd ^ k = 1 ↔ (2 : ZMod p) ^ k = 1 := fun k =>
    ⟨fun h => by have := congrArg (fun u : (ZMod (p ^ 1))ˣ => φ (u : ZMod (p ^ 1))) h; rwa [Units.val_pow_eq_pow_val, map_pow, h2, Units.val_one, map_one] at this,
     fun h => Units.ext <| by rw [Units.val_pow_eq_pow_val, Units.val_one]; apply φ.injective; rwa [map_pow, h2, map_one]⟩
  exact dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hpow _).mpr (pow_orderOf_eq_one (2 : ZMod p))))
    (orderOf_dvd_of_pow_eq_one ((hpow _).mp (pow_orderOf_eq_one (twoUnit p 1 hp_odd))))
/-- Divisibility `d₁ ∣ d_{m+1}` for all `m : ℕ`. -/
theorem ordTwoModPow_one_dvd_succ {p m : ℕ} [NeZero (p ^ 1)] [NeZero (p ^ (m + 1))] (hp_odd : p % 2 = 1) :
    ordTwoModPow p 1 hp_odd ∣ ordTwoModPow p (m + 1) hp_odd := by
  unfold ordTwoModPow; refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
  let f := ZMod.castHom (by simpa only [pow_one] using dvd_pow_self p (Nat.succ_ne_zero m) : p ^ 1 ∣ p ^ (m + 1)) (ZMod (p ^ 1))
  have h := congrArg (fun u : (ZMod (p ^ (m + 1)))ˣ => f (u : ZMod (p ^ (m + 1)))) (pow_orderOf_eq_one (twoUnit p (m + 1) hp_odd))
  rw [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one,
    show f (twoUnit p (m + 1) hp_odd : ZMod (p ^ (m + 1))) = (twoUnit p 1 hp_odd : ZMod (p ^ 1)) from map_ofNat f 2] at h
  simpa [Units.val_pow_eq_pow_val] using h
/-- Shift quotient `q_k = ((2^k - 1) / p) mod p^m`. -/
def shiftQuot (p m k : ℕ) : ZMod (p ^ m) := (((2 ^ k - 1) / p : ℕ) : ZMod (p ^ m))
/-- Shifted argument `q_k * c + 2^k * y` in `ZMod (p ^ m)`. -/
def shiftArg (p : ℕ) (c : ℤ) (m k : ℕ) [NeZero (p ^ m)] (y : (ZMod (p ^ m))ˣ) : ZMod (p ^ m) :=
  shiftQuot p m k * (c : ZMod (p ^ m)) + (2 : ZMod (p ^ m)) ^ k * (y : ZMod (p ^ m))
/-- Physical affine shift operator `(widetilde{T}_{c,k} f)(y) = 1_{p ∤ (q_k c + 2^k y)} f(q_k c + 2^k y)`. -/
def shiftedTildeOp (p : ℕ) (c : ℤ) (m k : ℕ) [NeZero (p ^ m)]
    (f : (ZMod (p ^ m))ˣ → ℂ) (y : (ZMod (p ^ m))ˣ) : ℂ :=
  if h : IsUnit (shiftArg p c m k y) then f h.unit else 0
/-- Normalised physical shift autocorrelation `ρ_M(k) = ⟨widetilde{T}_{c,k} f, f⟩ / ‖f‖²`. -/
def shiftAutocorrRho (p : ℕ) (c : ℤ) (m k : ℕ) [NeZero (p ^ m)]
    (f : (ZMod (p ^ m))ˣ → ℂ) : ℂ :=
  haarInner (shiftedTildeOp p c m k f) f / (haarNormSq f : ℂ)
private def mulTwoShiftOp (p m k : ℕ) [NeZero (p ^ (m + 1))] (hp_odd : p % 2 = 1)
    (g : (ZMod (p ^ (m + 1)))ˣ → ℂ) (r : (ZMod (p ^ (m + 1)))ˣ) : ℂ :=
  g (twoUnit p (m + 1) hp_odd ^ k * r)
private lemma dvd_two_pow_sub_one_of_ord_dvd {p k : ℕ} [NeZero (p ^ 1)] (hp_odd : p % 2 = 1)
    (hk : ordTwoModPow p 1 hp_odd ∣ k) : p ∣ 2 ^ k - 1 := by
  have h1 : (twoUnit p 1 hp_odd) ^ k = 1 := by
    obtain ⟨q, rfl⟩ := hk; change (twoUnit p 1 hp_odd) ^ (orderOf (twoUnit p 1 hp_odd) * q) = 1
    rw [pow_mul, pow_orderOf_eq_one, one_pow]
  let φ : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p); have hv : ((2 ^ k : ℕ) : ZMod p) = (1 : ZMod p) := by
    have := congrArg (fun u : (ZMod (p ^ 1))ˣ => φ (u : ZMod (p ^ 1))) h1; rw [Units.val_pow_eq_pow_val, map_pow,
      show φ (twoUnit p 1 hp_odd : ZMod (p ^ 1)) = (2 : ZMod p) from map_ofNat φ 2,
      Units.val_one, map_one] at this
    simpa [Nat.cast_pow] using this
  exact (ZMod.natCast_eq_zero_iff (2 ^ k - 1) p).mp
    (by rw [Nat.cast_sub (Nat.one_le_pow k 2 (by decide)), hv, Nat.cast_one, sub_self])
private lemma two_pow_sub_one_int_eq {p k : ℕ} [NeZero (p ^ 1)] (hp_odd : p % 2 = 1)
    (hk : ordTwoModPow p 1 hp_odd ∣ k) :
    ((2 ^ k : ℕ) : ℤ) - 1 = (p : ℤ) * (((2 ^ k - 1) / p : ℕ) : ℤ) := by
  have hge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide); have hnat : 2 ^ k = 1 + p * ((2 ^ k - 1) / p) := by
    have := Nat.mul_div_cancel' (dvd_two_pow_sub_one_of_ord_dvd hp_odd hk); omega
  have hz : ((2 ^ k : ℕ) : ℤ) = 1 + (p : ℤ) * (((2 ^ k - 1) / p : ℕ) : ℤ) := by exact_mod_cast hnat
  linarith
private lemma sum_Ico_dvd_mul_eq {M : Type*} [AddCommMonoid M] {d₁ dCod qCod : ℕ}
    (hd1 : 0 < d₁) (hqd : qCod * d₁ = dCod) (F : ℕ → M) :
    ∑ k ∈ Finset.Ico 1 dCod, (if d₁ ∣ k then F k else 0) = ∑ r ∈ Finset.Ico 1 qCod, F (r * d₁) := by
  rw [← Finset.sum_filter (p := fun k => d₁ ∣ k)]
  refine (Finset.sum_nbij' (fun r => r * d₁) (fun k => k / d₁)
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨by have := (Finset.mem_Ico.mp hr).1; nlinarith, by have := (Finset.mem_Ico.mp hr).2; nlinarith⟩, dvd_mul_left d₁ r⟩)
    (fun k hk => Finset.mem_Ico.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1 (Finset.mem_filter.mp hk).2) hd1,
       Nat.div_lt_of_lt_mul (by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2; nlinarith)⟩)
    (fun r _ => Nat.mul_div_cancel r hd1) (fun k hk => Nat.div_mul_cancel (Finset.mem_filter.mp hk).2) (fun _ _ => rfl)).symm
private lemma sum_Icc_eq_Ico_add_last {M : Type*} [AddCommMonoid M] {q : ℕ} (hq : 1 ≤ q) (F : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 q, F r = (∑ r ∈ Finset.Ico 1 q, F r) + F q := by
  rw [show Finset.Icc 1 q = insert q (Finset.Ico 1 q) by ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), add_comm]
private lemma mellinFT_mulTwoShiftOp {p m k : ℕ} [NeZero (p ^ (m + 1))] (hp_odd : p % 2 = 1)
    (g : (ZMod (p ^ (m + 1)))ˣ → ℂ) (χ : DirichletCharacter ℂ (p ^ (m + 1))) :
    mellinFT (mulTwoShiftOp p m k hp_odd g) χ = χ (2 : ZMod (p ^ (m + 1))) ^ k * mellinFT g χ := by
  set t := twoUnit p (m + 1) hp_odd; set z := χ (2 : ZMod (p ^ (m + 1))); have hinv : z * star z = 1 := by
    rw [show z = χ (t : ZMod (p ^ (m + 1))) from rfl, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_char_unit_sq_eq_one]; norm_num
  unfold mellinFT haarInner mulTwoShiftOp; have hsum : ∑ r : (ZMod (p ^ (m + 1)))ˣ, g (t ^ k * r) * star (χ (r : ZMod (p ^ (m + 1)))) =
      z ^ k * ∑ u : (ZMod (p ^ (m + 1)))ˣ, g u * star (χ (u : ZMod (p ^ (m + 1)))) := by
    rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft (t ^ k)) _ _ fun r => ?_
    change g (t ^ k * r) * star (χ (r : ZMod (p ^ (m + 1)))) =
      z ^ k * (g (t ^ k * r) * star (χ ((t ^ k * r : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1)))))
    rw [Units.val_mul, map_mul, star_mul', Units.val_pow_eq_pow_val, map_pow, star_pow,
      show (t : ZMod (p ^ (m + 1))) = 2 from rfl]
    linear_combination -(g (t ^ k * r) * star (χ (r : ZMod (p ^ (m + 1))))) * (by rw [← mul_pow, hinv, one_pow] : z ^ k * star z ^ k = 1)
  rw [hsum]; ring
private lemma sum_prim_char_shift_eq_haarInner {p m k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) :
    ∑ χ ∈ primChars p (m + 1),
      ((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 : ℝ) : ℂ) * χ (2 : ZMod (p ^ (m + 1))) ^ k =
      haarInner (mulTwoShiftOp p m k hp_odd (ecOp p c m hp hc f)) (ecOp p c m hp hc f) := by
  rw [← mellinFT_parseval_complex, ← Finset.sum_subset (Finset.subset_univ (primChars p (m + 1)))
    (fun χ _ hnp => by rw [nonprim_ec_vanishing_on_v hp hc hm hf (by simpa [primChars] using hnp), star_zero, mul_zero])]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [mellinFT_mulTwoShiftOp, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
private lemma ecEmbed_shift_mem_iff_eq {p m k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (y u : (ZMod (p ^ m))ˣ) :
    twoUnit p (m + 1) hp_odd ^ k * ecEmbed p c m hp hc y = ecEmbed p c m hp hc u ↔
      ordTwoModPow p 1 hp_odd ∣ k ∧ shiftArg p c m k y = (u : ZMod (p ^ m)) := by
  have hlhs : ((twoUnit p (m + 1) hp_odd ^ k * ecEmbed p c m hp hc y : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) =
      ((((2 ^ k : ℕ) : ℤ) * (c + (p : ℤ) * y.val.val) : ℤ) : ZMod (p ^ (m + 1))) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, ecEmbed_val]
    change (2 : ZMod (p ^ (m + 1))) ^ k * ((c + (p : ℤ) * y.val.val : ℤ) : ZMod (p ^ (m + 1))) = _; push_cast; rfl
  have hsp : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) := by rw [pow_split_succ (Nat.succ_pos m)]; push_cast; rfl
  constructor
  · intro heq; have hv := congrArg Units.val heq; rw [hlhs, ecEmbed_val] at hv
    have hdvd : ((p ^ (m + 1) : ℕ) : ℤ) ∣
        (((2 ^ k : ℕ) : ℤ) - 1) * c + (p : ℤ) * (((2 ^ k : ℕ) : ℤ) * y.val.val - u.val.val) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast at hv ⊢; linear_combination hv)
    have hpc : (p : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) - 1 :=
      ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd
        ((dvd_add_left (dvd_mul_right (p : ℤ) _)).mp
          ((show (p : ℤ) ∣ ((p ^ (m + 1) : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (Nat.succ_ne_zero m)).trans hdvd))).resolve_right
        (by simpa using hc)
    have hord : ordTwoModPow p 1 hp_odd ∣ k := orderOf_dvd_of_pow_eq_one <| Units.ext <| by
      rw [Units.val_pow_eq_pow_val, Units.val_one]; have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (((2 ^ k : ℕ) : ℤ) - 1) (p ^ 1)).mpr (by simpa only [pow_one] using hpc)
      rw [Int.cast_sub, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Int.cast_one] at hz; exact sub_eq_zero.mp hz
    refine ⟨hord, ?_⟩; rw [two_pow_sub_one_int_eq hp_odd hord] at hdvd; obtain ⟨t, ht⟩ := hdvd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).mpr
      (⟨t, mul_left_cancel₀ (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0) (by rw [hsp] at ht; linarith)⟩ :
        ((p ^ m : ℕ) : ℤ) ∣ (((2 ^ k - 1) / p : ℕ) : ℤ) * c + ((2 ^ k : ℕ) : ℤ) * y.val.val - u.val.val)
    rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val y.val, ZMod.natCast_zmod_val u.val] at hz
    unfold shiftArg shiftQuot; linear_combination hz
  · rintro ⟨hord, hu⟩
    have hz : (((((2 ^ k - 1) / p : ℕ) : ℤ) * c + ((2 ^ k : ℕ) : ℤ) * y.val.val - u.val.val : ℤ) : ZMod (p ^ m)) = 0 := by
      unfold shiftArg shiftQuot at hu; rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val y.val, ZMod.natCast_zmod_val u.val]
      linear_combination hu
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).mp hz
    apply Units.ext; rw [hlhs, ecEmbed_val]
    have hdiff : ((((2 ^ k : ℕ) : ℤ) * (c + (p : ℤ) * y.val.val) - (c + (p : ℤ) * u.val.val) : ℤ) : ZMod (p ^ (m + 1))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨t, by rw [hsp]; linear_combination c * two_pow_sub_one_int_eq hp_odd hord + (p : ℤ) * ht⟩
    push_cast at hdiff ⊢; exact sub_eq_zero.mp hdiff

/-! ## 2. Exact Shift Autocorrelation Identities (General `c`, Real & Complex `f`) -/
/-- **Pillar A (disjoint `k`):** for `d₁ ∤ k`, the primitive-character shift sum vanishes identically. -/
theorem mellin_shift_autocorr_eq_zero_of_not_dvd {p m k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) (hk : ¬ ordTwoModPow p 1 hp_odd ∣ k) :
    ∑ χ ∈ primChars p (m + 1),
      ((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 : ℝ) : ℂ) * χ (2 : ZMod (p ^ (m + 1))) ^ k = 0 := by
  rw [sum_prim_char_shift_eq_haarInner hp hp_odd hc hm hf]; unfold haarInner; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ecEmbed p c m hp hc)))
      (fun x _ hx => by simp [ecOp_eq_zero_of_not_mem hp hc f hx]),
    Finset.sum_image (fun _ _ _ _ h => ecEmbed_injective hp hc h),
    Finset.sum_eq_zero fun y _ => by
      have hn : twoUnit p (m + 1) hp_odd ^ k * ecEmbed p c m hp hc y ∉ Finset.univ.image (ecEmbed p c m hp hc) := fun hm => by
        rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩; exact hk ((ecEmbed_shift_mem_iff_eq hp hp_odd hc y u).mp hu.symm).1
      simp [mulTwoShiftOp, ecOp_eq_zero_of_not_mem hp hc f hn], mul_zero]
/-- **Pillar A (exact complex orientation):** for `d₁ ∣ k`,
`∑_{χ prim} |widehat{E_c f}(χ)|² χ(2)^k = ⟨widetilde{T}_{c,k} f, f⟩`. -/
theorem mellin_shift_autocorr_inner_of_dvd {p m k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) (hk : ordTwoModPow p 1 hp_odd ∣ k) :
    ∑ χ ∈ primChars p (m + 1),
      ((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 : ℝ) : ℂ) * χ (2 : ZMod (p ^ (m + 1))) ^ k =
      haarInner (shiftedTildeOp p c m k f) f := by
  have hsqrt : (Real.sqrt p : ℂ) * star (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p)]; norm_cast
  have htot : ((p ^ (m + 1)).totient : ℂ) = (p : ℂ) * ((p ^ m).totient : ℂ) := by exact_mod_cast totient_prime_pow_succ_eq hp hm
  rw [sum_prim_char_shift_eq_haarInner hp hp_odd hc hm hf]; unfold haarInner; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ecEmbed p c m hp hc)))
      (fun x _ hx => by simp [ecOp_eq_zero_of_not_mem hp hc f hx]),
    Finset.sum_image (fun _ _ _ _ h => ecEmbed_injective hp hc h)]
  have hpt : ∀ y : (ZMod (p ^ m))ˣ,
      mulTwoShiftOp p m k hp_odd (ecOp p c m hp hc f) (ecEmbed p c m hp hc y) = (Real.sqrt p : ℂ) * shiftedTildeOp p c m k f y := fun y => by
    unfold mulTwoShiftOp shiftedTildeOp
    by_cases hu : IsUnit (shiftArg p c m k y)
    · rw [dite_eq_left hu, (ecEmbed_shift_mem_iff_eq hp hp_odd hc y hu.unit).mpr ⟨hk, hu.unit_spec.symm⟩, ecOp_apply_embed]
    · rw [dite_eq_right hu, mul_zero]; exact ecOp_eq_zero_of_not_mem hp hc f fun hmem => by
        rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩; exact hu (((ecEmbed_shift_mem_iff_eq hp hp_odd hc y v).mp hv.symm).2 ▸ v.isUnit)
  have hrew : ∑ y : (ZMod (p ^ m))ˣ,
      mulTwoShiftOp p m k hp_odd (ecOp p c m hp hc f) (ecEmbed p c m hp hc y) * star (ecOp p c m hp hc f (ecEmbed p c m hp hc y)) =
      (p : ℂ) * ∑ y : (ZMod (p ^ m))ˣ, shiftedTildeOp p c m k f y * star (f y) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by
      rw [hpt y, ecOp_apply_embed, star_mul']; linear_combination (shiftedTildeOp p c m k f y * star (f y)) * hsqrt
  rw [hrew, htot]; field_simp [(by exact_mod_cast hp.pos.ne' : (p : ℂ) ≠ 0)]
/-- **Pillar A (normalised `ρ_M(k)` identity):** for `d₁ ∣ k`, `∑_{χ prim} p_M(χ) χ(2)^k = shiftAutocorrRho p c m k f`. -/
theorem mellin_shift_autocorr_eq_rho_of_dvd {p m k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) (hk : ordTwoModPow p 1 hp_odd ∣ k) :
    ∑ χ ∈ primChars p (m + 1), (((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f : ℝ) : ℂ)) *
        χ (2 : ZMod (p ^ (m + 1))) ^ k = shiftAutocorrRho p c m k f := by
  unfold shiftAutocorrRho; rw [← mellin_shift_autocorr_inner_of_dvd hp hp_odd hc hm hf hk, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
/-- **Real-valued symmetry:** for real `f`, both orientations coincide and `ρ_M(k)` is real. -/
theorem mellin_shift_autocorr_real_symm {p m k : ℕ} {c : ℤ} [NeZero (p ^ m)] (f : (ZMod (p ^ m))ˣ → ℝ) :
    let fC : (ZMod (p ^ m))ˣ → ℂ := fun y => (f y : ℂ)
    haarInner (shiftedTildeOp p c m k fC) fC = haarInner fC (shiftedTildeOp p c m k fC) ∧
      (shiftAutocorrRho p c m k fC).im = 0 := by
  intro fC; have hrop : ∀ y, star (shiftedTildeOp p c m k fC y) = shiftedTildeOp p c m k fC y := fun y => by
    unfold shiftedTildeOp; by_cases h : IsUnit (shiftArg p c m k y)
    · rw [dite_eq_left h]; simp [fC]
    · rw [dite_eq_right h, star_zero]
  have hrf : ∀ y, star (fC y) = fC y := fun y => by simp [fC]
  have hst_φ : star (((p ^ m).totient : ℂ)⁻¹) = (((p ^ m).totient : ℂ)⁻¹) := by rw [Complex.star_def, map_inv₀, Complex.conj_natCast]
  have hreal_in : star (haarInner (shiftedTildeOp p c m k fC) fC) = haarInner (shiftedTildeOp p c m k fC) fC := by
    unfold haarInner; rw [star_mul', hst_φ, star_sum]
    exact congrArg _ (Finset.sum_congr rfl fun y _ => by rw [star_mul', star_star, hrop y, hrf y, mul_comm])
  have hswap : star (haarInner (shiftedTildeOp p c m k fC) fC) = haarInner fC (shiftedTildeOp p c m k fC) := by
    unfold haarInner; rw [star_mul', hst_φ, star_sum]
    exact congrArg _ (Finset.sum_congr rfl fun y _ => by rw [star_mul', star_star, mul_comm])
  refine ⟨hreal_in.symm.trans hswap, ?_⟩; unfold shiftAutocorrRho; have hst : star (haarInner (shiftedTildeOp p c m k fC) fC / (haarNormSq fC : ℂ)) =
      haarInner (shiftedTildeOp p c m k fC) fC / (haarNormSq fC : ℂ) := by
    rw [star_div₀, hreal_in, Complex.star_def, Complex.conj_ofReal]
  have him := congrArg Complex.im hst; rw [Complex.star_def, Complex.conj_im] at him; linarith

/-! ## 3. Periodic Covariance Formula, Slack Criterion, `d₁` Bound, and `c`-Equivariance -/
private lemma sum_prim_norm_sq_of_vanish {p m : ℕ} [NeZero (p ^ (m + 1))]
    (g : (ZMod (p ^ (m + 1)))ˣ → ℂ) (hv : ∀ χ : DirichletCharacter ℂ (p ^ (m + 1)), χ ∉ primChars p (m + 1) → mellinFT g χ = 0) :
    ∑ χ ∈ primChars p (m + 1), ‖mellinFT g χ‖ ^ 2 = haarNormSq g := by
  have hp_c := mellinFT_parseval_complex g g; rw [haarInner_self_eq_haarNormSq] at hp_c
  have h_eq : ∑ χ : DirichletCharacter ℂ (p ^ (m + 1)), ‖mellinFT g χ‖ ^ 2 = haarNormSq g :=
    Complex.ofReal_injective <| by
      rw [← hp_c]; push_cast; exact Finset.sum_congr rfl fun _ _ => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact h_eq ▸ Finset.sum_subset (Finset.subset_univ _) fun χ _ hnp => by rw [hv χ hnp, norm_zero, sq, mul_zero]
private lemma sum_prim_ec_norm_sq_eq {p m : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) :
    ∑ χ ∈ primChars p (m + 1), ‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 = haarNormSq f :=
  (sum_prim_norm_sq_of_vanish _ fun χ hnp => nonprim_ec_vanishing_on_v hp hc hm hf (by simpa [primChars] using hnp)).trans
    (ec_haar_isometry hp hc hm f)
private lemma sum_prim_kp_norm_sq_eq {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) :
    ∑ χ ∈ primChars p (m + 1), ‖mellinFT (kpOp p c m hp hp_odd hc w f) χ‖ ^ 2 = haarNormSq (kpOp p c m hp hp_odd hc w f) :=
  sum_prim_norm_sq_of_vanish _ fun χ hnp => by
    rw [mellin_factorisation_kp_eq_mw_comp_ec hp hp_odd hc hw0 hw1,
      nonprim_ec_vanishing_on_v hp hc hm hf (by simpa [primChars] using hnp), mul_zero]
private lemma shiftAutocorrRho_ord_eq_one {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) (hfn : 0 < haarNormSq f) :
    shiftAutocorrRho p c m (ordTwoModPow p (m + 1) hp_odd) f = 1 := by
  rw [← mellin_shift_autocorr_eq_rho_of_dvd hp hp_odd hc hm hf (ordTwoModPow_one_dvd_succ hp_odd)]; have h_pow_ord : ∀ (χ : DirichletCharacter ℂ (p ^ (m + 1))),
      χ (2 : ZMod (p ^ (m + 1))) ^ ordTwoModPow p (m + 1) hp_odd = 1 := fun χ => by
    rw [show (2 : ZMod (p ^ (m + 1))) = (twoUnit p (m + 1) hp_odd : ZMod (p ^ (m + 1))) from rfl,
      ← map_pow, ← Units.val_pow_eq_pow_val]
    change χ ((twoUnit p (m + 1) hp_odd ^ orderOf (twoUnit p (m + 1) hp_odd) : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) = 1
    rw [pow_orderOf_eq_one, Units.val_one, map_one]
  simp_rw [h_pow_ord, mul_one]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, sum_prim_ec_norm_sq_eq hp hc hm hf, div_self hfn.ne', Complex.ofReal_one]
/-- **Exact periodic shift-autocorrelation covariance formula.** -/
theorem mellin_periodic_covariance_formula {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) (hfn : 0 < haarNormSq f) :
    let d₁ := ordTwoModPow p 1 hp_odd; let dCod := ordTwoModPow p (m + 1) hp_odd; let qCod := dCod / d₁
    haarNormSq (kpOp p c m hp hp_odd hc w f) / (cTwoConst p w * haarNormSq f) =
      1 + (2 / (1 - w ^ dCod)) *
        ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re := by
  intro d₁ dCod qCod; have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd; have hdCod_pos : 0 < dCod := ordTwoModPow_pos p (m + 1) hp_odd
  have hdvd : d₁ ∣ dCod := ordTwoModPow_one_dvd_succ hp_odd; have hqd : qCod * d₁ = dCod := Nat.div_mul_cancel hdvd
  have hq_pos : 1 ≤ qCod := Nat.div_pos (Nat.le_of_dvd hdCod_pos hdvd) hd1_pos
  have hc2_pos : 0 < cTwoConst p w := div_pos (mul_pos (Nat.cast_pos.mpr hp.pos) (by linarith)) (by linarith)
  have h1wd_ne : 1 - w ^ dCod ≠ 0 := by linarith [pow_lt_one₀ hw0.le hw1 hdCod_pos.ne']
  have hsum_step : haarNormSq (kpOp p c m hp hp_odd hc w f) / (cTwoConst p w * haarNormSq f) =
      (1 + w ^ dCod) / (1 - w ^ dCod) + (1 - w ^ dCod)⁻¹ *
        ∑ k ∈ Finset.Ico 1 dCod, w ^ k * (2 * (if d₁ ∣ k then (shiftAutocorrRho p c m k f).re else 0)) := by
    apply Complex.ofReal_injective
    have hns : ∑ χ ∈ primChars p (m + 1), ‖mellinFT (kpOp p c m hp hp_odd hc w f) χ‖ ^ 2 =
        ∑ χ ∈ primChars p (m + 1), ‖mellinLam p w χ‖ ^ 2 * ‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ => by rw [mellin_factorisation_kp_eq_mw_comp_ec hp hp_odd hc hw0 hw1, norm_mul, mul_pow]
    rw [← sum_prim_kp_norm_sq_eq hp hp_odd hc hm hw0 hw1 hf, hns]; push_cast
    rw [show (∑ χ ∈ primChars p (m + 1), (‖mellinLam p w χ‖ : ℂ) ^ 2 * (‖mellinFT (ecOp p c m hp hc f) χ‖ : ℂ) ^ 2) /
        ((cTwoConst p w : ℂ) * (haarNormSq f : ℂ)) =
      ∑ χ ∈ primChars p (m + 1), (((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f : ℝ) : ℂ)) *
          ((‖mellinLam p w χ‖ ^ 2 : ℝ) : ℂ) / (cTwoConst p w : ℂ) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring]
    have hterm : ∀ χ ∈ primChars p (m + 1),
        ((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f : ℝ) : ℂ) * ((‖mellinLam p w χ‖ ^ 2 : ℝ) : ℂ) / (cTwoConst p w : ℂ) =
        ((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f : ℝ) : ℂ) * ((1 + (w : ℂ) ^ dCod) / (1 - (w : ℂ) ^ dCod)) +
          ∑ k ∈ Finset.Ico 1 dCod, (1 - (w : ℂ) ^ dCod)⁻¹ * (w : ℂ) ^ k *
            (((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f : ℝ) : ℂ) *
              (χ (2 : ZMod (p ^ (m + 1))) ^ k + star (χ (2 : ZMod (p ^ (m + 1))) ^ k))) := fun χ _ => by
      have hg := norm_mellinLam_sq_eq_geom hp_odd hw0 hw1 χ
      change ((‖mellinLam p w χ‖ ^ 2 : ℝ) : ℂ) = (cTwoConst p w : ℂ) *
        ((1 + (w : ℂ) ^ dCod) / (1 - (w : ℂ) ^ dCod) + (1 - (w : ℂ) ^ dCod)⁻¹ *
          ∑ k ∈ Finset.Ico 1 dCod, (w : ℂ) ^ k * (χ (2 : ZMod (p ^ (m + 1))) ^ k + star (χ (2 : ZMod (p ^ (m + 1)))) ^ k)) at hg
      rw [hg]; simp_rw [← star_pow]; rw [show ∀ a b : ℂ, a * ((cTwoConst p w : ℂ) * b) / (cTwoConst p w : ℂ) = a * b from
        fun _ _ => by field_simp [(by exact_mod_cast hc2_pos.ne' : (cTwoConst p w : ℂ) ≠ 0)], mul_add]
      congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      show ∑ χ ∈ primChars p (m + 1), ((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f : ℝ) : ℂ) = 1 by
        rw [← Complex.ofReal_sum, ← Finset.sum_div, sum_prim_ec_norm_sq_eq hp hc hm hf, div_self hfn.ne', Complex.ofReal_one],
      one_mul, Finset.sum_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_; rw [← Finset.mul_sum]
    set S := ∑ χ ∈ primChars p (m + 1), ((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f : ℝ) : ℂ) * χ (2 : ZMod (p ^ (m + 1))) ^ k
    have hadd : ∑ χ ∈ primChars p (m + 1), ((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f : ℝ) : ℂ) *
        (χ (2 : ZMod (p ^ (m + 1))) ^ k + star (χ (2 : ZMod (p ^ (m + 1))) ^ k)) = S + star S := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1; rw [star_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [hadd, show S + star S = ((2 * S.re : ℝ) : ℂ) by apply Complex.ext <;> simp [two_mul]]
    by_cases hk : d₁ ∣ k
    · rw [ite_eq_left hk, show S = shiftAutocorrRho p c m k f from mellin_shift_autocorr_eq_rho_of_dvd hp hp_odd hc hm hf hk]; push_cast; ring
    · rw [ite_eq_right hk, show S = 0 by
        calc S = (haarNormSq f : ℂ)⁻¹ * ∑ χ ∈ primChars p (m + 1), ((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 : ℝ) : ℂ) *
                χ (2 : ZMod (p ^ (m + 1))) ^ k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
          _ = 0 := by rw [mellin_shift_autocorr_eq_zero_of_not_dvd hp hp_odd hc hm hf hk, mul_zero]]; simp
  rw [hsum_step,
    show ∑ k ∈ Finset.Ico 1 dCod, w ^ k * (2 * (if d₁ ∣ k then (shiftAutocorrRho p c m k f).re else 0)) =
      2 * ∑ k ∈ Finset.Ico 1 dCod, (if d₁ ∣ k then w ^ k * (shiftAutocorrRho p c m k f).re else 0) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring,
    sum_Ico_dvd_mul_eq hd1_pos hqd, sum_Icc_eq_Ico_add_last hq_pos, hqd,
    shiftAutocorrRho_ord_eq_one hp hp_odd hc hm hf hfn, Complex.one_re, mul_one]
  field_simp [h1wd_ne]; ring
/-- **Unsigned shift-autocorrelation slack criterion:** beats `1 / p` contraction whenever
the unsigned periodic shift sum lies below `1 / (p C₂) - 1`. -/
theorem mellin_shift_autocorr_slack_criterion {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) (hfn : 0 < haarNormSq f)
    (hslack : (2 / (1 - w ^ ordTwoModPow p (m + 1) hp_odd)) *
      ∑ r ∈ Finset.Icc 1 (ordTwoModPow p (m + 1) hp_odd / ordTwoModPow p 1 hp_odd),
        w ^ (r * ordTwoModPow p 1 hp_odd) * ‖shiftAutocorrRho p c m (r * ordTwoModPow p 1 hp_odd) f‖ ≤
      1 / ((p : ℝ) * cTwoConst p w) - 1) :
    haarNormSq (kpOp p c m hp hp_odd hc w f) ≤ haarNormSq f / (p : ℝ) := by
  have hc2_pos : 0 < cTwoConst p w := div_pos (mul_pos (Nat.cast_pos.mpr hp.pos) (by linarith)) (by linarith); have hden_pos : 0 < 1 - w ^ ordTwoModPow p (m + 1) hp_odd := by
    linarith [pow_lt_one₀ hw0.le hw1 (ordTwoModPow_pos p (m + 1) hp_odd).ne']
  have hcov := mellin_periodic_covariance_formula hp hp_odd hc hm hw0 hw1 hf hfn; dsimp only at hcov; have hmul := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (pow_nonneg hw0.le _) :
      ∑ r ∈ Finset.Icc 1 (ordTwoModPow p (m + 1) hp_odd / ordTwoModPow p 1 hp_odd),
        w ^ (r * ordTwoModPow p 1 hp_odd) * (shiftAutocorrRho p c m (r * ordTwoModPow p 1 hp_odd) f).re ≤
      ∑ r ∈ Finset.Icc 1 (ordTwoModPow p (m + 1) hp_odd / ordTwoModPow p 1 hp_odd),
        w ^ (r * ordTwoModPow p 1 hp_odd) * ‖shiftAutocorrRho p c m (r * ordTwoModPow p 1 hp_odd) f‖)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hden_pos.le)
  calc haarNormSq (kpOp p c m hp hp_odd hc w f)
      ≤ 1 / ((p : ℝ) * cTwoConst p w) * (cTwoConst p w * haarNormSq f) :=
        (div_le_iff₀ (mul_pos hc2_pos hfn)).mp (by rw [hcov]; linarith)
    _ = haarNormSq f / (p : ℝ) := by field_simp [(by exact_mod_cast hp.pos.ne' : (p : ℝ) ≠ 0), hc2_pos.ne']
/-- **Universal `d₁` operator-norm upper bound on `V_m`:**
`‖K_p f‖² ≤ C₂(p, w) * ((1 + w^{d₁}) / (1 - w^{d₁})) * ‖f‖²` for all `f ∈ V_m`. -/
theorem mellin_shift_autocorr_d1_upper_bound {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) :
    let d₁ := ordTwoModPow p 1 hp_odd
    haarNormSq (kpOp p c m hp hp_odd hc w f) ≤ cTwoConst p w * ((1 + w ^ d₁) / (1 - w ^ d₁)) * haarNormSq f := by
  intro d₁; have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd; have h1wd1_pos : 0 < 1 - w ^ d₁ := by linarith [pow_lt_one₀ hw0.le hw1 hd1_pos.ne']
  have hc2_pos : 0 < cTwoConst p w := div_pos (mul_pos (Nat.cast_pos.mpr hp.pos) (by linarith)) (by linarith)
  have hnn : 0 ≤ haarNormSq f := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rcases hnn.eq_or_lt with h0 | hpos
  · have hsum0 := (mul_eq_zero.mp h0.symm).resolve_left
      (inv_ne_zero (by exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos m)).ne' : ((p ^ m).totient : ℝ) ≠ 0))
    have hfz : ∀ r : (ZMod (p ^ m))ˣ, f r = 0 := fun r =>
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 r (Finset.mem_univ _)))
    rw [show kpOp p c m hp hp_odd hc w f = 0 by funext x; unfold kpOp mwOp ecOp; simp [hfz],
      show haarNormSq (0 : (ZMod (p ^ (m + 1)))ˣ → ℂ) = 0 by unfold haarNormSq; simp, ← h0, mul_zero]
  · set dCod := ordTwoModPow p (m + 1) hp_odd; set qCod := dCod / d₁
    have hqd : qCod * d₁ = dCod := Nat.div_mul_cancel (ordTwoModPow_one_dvd_succ hp_odd)
    have h1wd_pos : 0 < 1 - w ^ dCod := by linarith [pow_lt_one₀ hw0.le hw1 (ordTwoModPow_pos p (m + 1) hp_odd).ne']
    have hrho_le : ∀ r, (shiftAutocorrRho p c m (r * d₁) f).re ≤ 1 := fun r =>
      (Complex.re_le_norm _).trans <| by
        rw [← mellin_shift_autocorr_eq_rho_of_dvd hp hp_odd hc hm hf (dvd_mul_left d₁ r)]
        calc ‖∑ χ ∈ primChars p (m + 1), (((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f : ℝ) : ℂ)) *
                χ (2 : ZMod (p ^ (m + 1))) ^ (r * d₁)‖
            ≤ ∑ χ ∈ primChars p (m + 1), ‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hpos.le),
                  norm_pow, show ‖χ (2 : ZMod (p ^ (m + 1)))‖ = 1 by
                    rw [show (2 : ZMod (p ^ (m + 1))) = (twoUnit p (m + 1) hp_odd : ZMod (p ^ (m + 1))) from rfl,
                      norm_char_unit_eq_one], one_pow, mul_one])
          _ = 1 := by rw [← Finset.sum_div, sum_prim_ec_norm_sq_eq hp hc hm hf, div_self hpos.ne']
    have hgeom : ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) = w ^ d₁ * (1 - w ^ dCod) / (1 - w ^ d₁) := by
      have hrew : ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) = w ^ d₁ * ∑ j ∈ Finset.range qCod, (w ^ d₁) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_nbij (fun r => r - 1)
          (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
          (fun r₁ h₁ r₂ h₂ h => by dsimp only at h; have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
          (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by dsimp only; omega⟩)
          (fun r hr => by have hr1 := (Finset.mem_Icc.mp hr).1; rw [← pow_mul, ← pow_add,
            show d₁ + d₁ * (r - 1) = r * d₁ by rw [mul_comm d₁ (r - 1)]; nlinarith [Nat.sub_add_cancel hr1]])
      rw [hrew, geom_sum_eq (pow_lt_one₀ hw0.le hw1 hd1_pos.ne').ne,
        show (w ^ d₁) ^ qCod = w ^ dCod by rw [← pow_mul, mul_comm, hqd],
        show (w ^ dCod - 1) / (w ^ d₁ - 1) = (1 - w ^ dCod) / (1 - w ^ d₁) by rw [div_eq_div_iff (by linarith) (by linarith)]; ring]; ring
    have hcov := mellin_periodic_covariance_formula hp hp_odd hc hm hw0 hw1 hf hpos; dsimp only at hcov
    have hs : ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re ≤ ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) :=
      Finset.sum_le_sum fun r _ => mul_le_of_le_one_right (pow_nonneg hw0.le _) (hrho_le r)
    linarith [(div_le_iff₀ (mul_pos hc2_pos hpos)).mp (by
      calc haarNormSq (kpOp p c m hp hp_odd hc w f) / (cTwoConst p w * haarNormSq f)
          = 1 + 2 / (1 - w ^ dCod) * ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re := hcov
        _ ≤ 1 + 2 / (1 - w ^ dCod) * ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) := by
            linarith [mul_le_mul_of_nonneg_left hs (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1wd_pos.le)]
        _ = (1 + w ^ d₁) / (1 - w ^ d₁) := by rw [hgeom]; field_simp [h1wd_pos.ne', h1wd1_pos.ne']; ring)]
/-- **Exact `c`-equivariance of `shiftAutocorrRho`:** rescaling `f_c(y) = f(c⁻¹ y)` leaves `ρ_M(k)` invariant. -/
theorem mellin_shift_autocorr_c_equivariance {p m k : ℕ} {c : ℤ}
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) [NeZero (p ^ m)] (f : (ZMod (p ^ m))ˣ → ℂ) :
    let cUnit : (ZMod (p ^ m))ˣ := (isUnit_intCast_prime_pow hp hc).unit
    shiftAutocorrRho p c m k (fun y => f (cUnit⁻¹ * y)) = shiftAutocorrRho p 1 m k f := by
  intro cUnit; set fc : (ZMod (p ^ m))ˣ → ℂ := fun y => f (cUnit⁻¹ * y); have hcv : (cUnit : ZMod (p ^ m)) = (c : ZMod (p ^ m)) := IsUnit.unit_spec _
  have hshift : ∀ y : (ZMod (p ^ m))ˣ, shiftedTildeOp p c m k fc y = shiftedTildeOp p 1 m k f (cUnit⁻¹ * y) := fun y => by
    have hmul : shiftArg p c m k y = (cUnit : ZMod (p ^ m)) * shiftArg p 1 m k (cUnit⁻¹ * y) := by
      unfold shiftArg; have hci : (c : ZMod (p ^ m)) * ((cUnit⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = 1 := by
        rw [← hcv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [Units.val_mul, hcv, Int.cast_one, mul_one]; linear_combination (2 : ZMod (p ^ m)) ^ k * (y : ZMod (p ^ m)) * (-hci)
    unfold shiftedTildeOp
    by_cases hv : IsUnit (shiftArg p 1 m k (cUnit⁻¹ * y))
    · have hcv_u : IsUnit (shiftArg p c m k y) := hmul ▸ cUnit.isUnit.mul hv
      rw [dite_eq_left hcv_u, dite_eq_left hv]
      exact congrArg f (Units.ext <| by rw [Units.val_mul, hcv_u.unit_spec, hmul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, hv.unit_spec])
    · have hcv_nu : ¬ IsUnit (shiftArg p c m k y) := fun h => hv <| by
        have := (cUnit⁻¹).isUnit.mul (hmul ▸ h); rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at this
      rw [dite_eq_right hcv_nu, dite_eq_right hv]
  have hnorm : haarNormSq fc = haarNormSq f := congrArg (fun s : ℝ => ((p ^ m).totient : ℝ)⁻¹ * s) <|
    Finset.sum_bij (fun y _ => cUnit⁻¹ * y) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => mul_left_cancel h)
      (fun z _ => ⟨cUnit * z, Finset.mem_univ _, inv_mul_cancel_left cUnit z⟩) (fun _ _ => rfl)
  have hinner : haarInner (shiftedTildeOp p c m k fc) fc = haarInner (shiftedTildeOp p 1 m k f) f :=
    congrArg (fun s : ℂ => ((p ^ m).totient : ℂ)⁻¹ * s) <|
      Finset.sum_bij (fun y _ => cUnit⁻¹ * y) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => mul_left_cancel h)
        (fun z _ => ⟨cUnit * z, Finset.mem_univ _, inv_mul_cancel_left cUnit z⟩)
        (fun y _ => congrArg (· * star (f (cUnit⁻¹ * y))) (hshift y))
  unfold shiftAutocorrRho; rw [hinner, hnorm]

/-! ## 4. Exact `widehat{U_1}`-Orbit Average Identity and `bound_{d₁}` Upper Bound -/
private lemma geom_norm_sq_expand {q : ℕ} {r : ℝ} {ζ : ℂ}
    (hq : 0 < q) (hr0 : 0 < r) (hr1 : r < 1) (hζn : ‖ζ‖ = 1) (hζq : ζ ^ q = 1) :
    (((1 - r ^ 2) / ‖1 - (r : ℂ) * ζ‖ ^ 2 : ℝ) : ℂ) =
      (1 + (r : ℂ) ^ q) / (1 - (r : ℂ) ^ q) + (1 - (r : ℂ) ^ q)⁻¹ * ∑ j ∈ Finset.Ico 1 q, (r : ℂ) ^ j * (ζ ^ j + star ζ ^ j) := by
  have hζ_norm : ζ * star ζ = 1 := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]; norm_num
  have h1rq_ne : (1 - (r : ℂ) ^ q) ≠ 0 := by exact_mod_cast (by linarith [pow_lt_one₀ hr0.le hr1 hq.ne'] : 1 - r ^ q ≠ 0)
  have h1rζ_ne : 1 - (r : ℂ) * ζ ≠ 0 := fun h => by
    have hn := congrArg norm (sub_eq_zero.mp h).symm; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hζn, mul_one, norm_one] at hn; linarith
  have h1rsζ_ne : 1 - (r : ℂ) * star ζ ≠ 0 := fun h => h1rζ_ne <| by
    simpa [Complex.star_def, map_sub, map_one, map_mul, Complex.conj_ofReal] using congrArg star h
  have hS1 : (1 - (r : ℂ) * ζ) * ∑ j ∈ Finset.range q, ((r : ℂ) * ζ) ^ j = 1 - (r : ℂ) ^ q := by
    have h := geom_sum_mul ((r : ℂ) * ζ) q; rw [mul_pow, hζq, mul_one] at h; linear_combination -h
  have hS2 : (1 - (r : ℂ) * star ζ) * ∑ j ∈ Finset.range q, ((r : ℂ) * star ζ) ^ j = 1 - (r : ℂ) ^ q := by
    have h := geom_sum_mul ((r : ℂ) * star ζ) q; rw [mul_pow, ← star_pow, hζq, star_one, mul_one] at h; linear_combination -h
  have hsplit : (∑ j ∈ Finset.range q, ((r : ℂ) * ζ) ^ j) + (∑ j ∈ Finset.range q, ((r : ℂ) * star ζ) ^ j) =
      2 + ∑ j ∈ Finset.Ico 1 q, (r : ℂ) ^ j * (ζ ^ j + star ζ ^ j) := by
    rw [Finset.sum_range_eq_add_Ico _ hq, Finset.sum_range_eq_add_Ico _ hq, pow_zero, pow_zero,
      show (1 + ∑ j ∈ Finset.Ico 1 q, ((r : ℂ) * ζ) ^ j) + (1 + ∑ j ∈ Finset.Ico 1 q, ((r : ℂ) * star ζ) ^ j) =
        2 + ((∑ j ∈ Finset.Ico 1 q, ((r : ℂ) * ζ) ^ j) + ∑ j ∈ Finset.Ico 1 q, ((r : ℂ) * star ζ) ^ j) by ring, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by rw [mul_pow, mul_pow]; ring)
  have hdenom : ((‖1 - (r : ℂ) * ζ‖ : ℂ) ^ 2) = (1 - (r : ℂ) * ζ) * (1 - (r : ℂ) * star ζ) := by
    rw [← Complex.ofReal_pow, show ((‖1 - (r : ℂ) * ζ‖ ^ 2 : ℝ) : ℂ) = (1 - (r : ℂ) * ζ) * star (1 - (r : ℂ) * ζ) by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]; simp
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_pow, hdenom,
    show (1 - (r : ℂ) ^ 2) / ((1 - (r : ℂ) * ζ) * (1 - (r : ℂ) * star ζ)) = (1 - (r : ℂ) * ζ)⁻¹ + (1 - (r : ℂ) * star ζ)⁻¹ - 1 by
      field_simp [h1rζ_ne, h1rsζ_ne]; linear_combination (r : ℂ) ^ 2 * hζ_norm,
    (eq_inv_of_mul_eq_one_right (a := 1 - (r : ℂ) * ζ) (b := (1 - (r : ℂ) ^ q)⁻¹ * ∑ j ∈ Finset.range q, ((r : ℂ) * ζ) ^ j) (by field_simp [h1rq_ne]; exact hS1)).symm,
    (eq_inv_of_mul_eq_one_right (a := 1 - (r : ℂ) * star ζ) (b := (1 - (r : ℂ) ^ q)⁻¹ * ∑ j ∈ Finset.range q, ((r : ℂ) * star ζ) ^ j) (by field_simp [h1rq_ne]; exact hS2)).symm,
    ← mul_add, hsplit]; field_simp [h1rq_ne]; ring
/-- **Exact `widehat{U_1}`-orbit average of `‖λ_w(χ * ψ)‖²`:**
equals `C₂(p, w) * (1 - w^{2 d₁}) / ‖1 - w^{d₁} χ(2)^{d₁}‖²`. -/
theorem mellin_u1_orbit_avg_lam_sq {p m : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ (m + 1))]
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (χ : DirichletCharacter ℂ (p ^ (m + 1))) :
    let d₁ := ordTwoModPow p 1 hp_odd
    ((p - 1 : ℕ) : ℝ)⁻¹ * ∑ ψ : DirichletCharacter ℂ p,
        ‖mellinLam p w (χ * DirichletCharacter.changeLevel (dvd_pow_self p (Nat.succ_ne_zero m)) ψ)‖ ^ 2 =
      cTwoConst p w * ((1 - w ^ (2 * d₁)) / ‖1 - (w : ℂ) ^ d₁ * χ (2 : ZMod (p ^ (m + 1))) ^ d₁‖ ^ 2) := by
  intro d₁; set dCod := ordTwoModPow p (m + 1) hp_odd; set qCod := dCod / d₁; have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd
  have hqd : qCod * d₁ = dCod := Nat.div_mul_cancel (ordTwoModPow_one_dvd_succ hp_odd)
  have hq_pos : 0 < qCod := Nat.div_pos (Nat.le_of_dvd (ordTwoModPow_pos p (m + 1) hp_odd) (ordTwoModPow_one_dvd_succ hp_odd)) hd1_pos
  have hd1_eq : d₁ = orderOfTwoModP p := ordTwoModPow_one_eq_orderOfTwoModP hp_odd; have hcard_p : (Fintype.card (DirichletCharacter ℂ p) : ℂ) = ((p - 1 : ℕ) : ℂ) := by
    rw [card_dirichletCharacter_eq_totient, Nat.totient_prime hp]
  have hpm1_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
  have hsum_ψ : ∀ k : ℕ, ∑ ψ : DirichletCharacter ℂ p, ψ (2 : ZMod p) ^ k = if d₁ ∣ k then ((p - 1 : ℕ) : ℂ) else 0 := fun k => by
    by_cases hk : d₁ ∣ k
    · rw [ite_eq_left hk]
      simp_rw [show ∀ ψ : DirichletCharacter ℂ p, ψ (2 : ZMod p) ^ k = 1 from fun ψ => by
        obtain ⟨q, rfl⟩ := hk; rw [pow_mul, ← map_pow, hd1_eq, orderOfTwoModP, pow_orderOf_eq_one, map_one, one_pow]]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_p]
    · rw [ite_eq_right hk]; simp_rw [← map_pow]
      exact DirichletCharacter.sum_characters_eq_zero ℂ fun h => hk (hd1_eq ▸ orderOf_dvd_of_pow_eq_one h)
  have hch : ∀ ψ : DirichletCharacter ℂ p,
      DirichletCharacter.changeLevel (dvd_pow_self p (Nat.succ_ne_zero m)) ψ (2 : ZMod (p ^ (m + 1))) = ψ (2 : ZMod p) := fun ψ => by
    rw [show (2 : ZMod (p ^ (m + 1))) = (twoUnit p (m + 1) hp_odd : ZMod (p ^ (m + 1))) from rfl,
      DirichletCharacter.changeLevel_eq_cast_of_dvd ψ (dvd_pow_self p (Nat.succ_ne_zero m)) (twoUnit p (m + 1) hp_odd)]
    congr 1; exact map_ofNat (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p)) 2
  apply Complex.ofReal_injective; push_cast
  have hcongr : ∑ ψ : DirichletCharacter ℂ p,
      (‖mellinLam p w (χ * DirichletCharacter.changeLevel (dvd_pow_self p (Nat.succ_ne_zero m)) ψ)‖ : ℂ) ^ 2 =
      ∑ ψ : DirichletCharacter ℂ p, (cTwoConst p w : ℂ) * ((1 + (w : ℂ) ^ dCod) / (1 - (w : ℂ) ^ dCod) + (1 - (w : ℂ) ^ dCod)⁻¹ *
        ∑ k ∈ Finset.Ico 1 dCod, (w : ℂ) ^ k * ((χ (2 : ZMod (p ^ (m + 1))) * ψ (2 : ZMod p)) ^ k + star (χ (2 : ZMod (p ^ (m + 1))) * ψ (2 : ZMod p)) ^ k)) :=
    Finset.sum_congr rfl fun ψ _ => by
      have hg := norm_mellinLam_sq_eq_geom hp_odd hw0 hw1 (χ * DirichletCharacter.changeLevel (dvd_pow_self p (Nat.succ_ne_zero m)) ψ); dsimp only at hg
      rw [show (χ * DirichletCharacter.changeLevel (dvd_pow_self p (Nat.succ_ne_zero m)) ψ) (2 : ZMod (p ^ (m + 1))) =
        χ (2 : ZMod (p ^ (m + 1))) * ψ (2 : ZMod p) by change χ _ * _ = _; rw [hch]] at hg
      simpa [Complex.ofReal_pow] using hg
  rw [hcongr, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.Ico 1 dCod, ∑ ψ : DirichletCharacter ℂ p, (w : ℂ) ^ k *
      ((χ (2 : ZMod (p ^ (m + 1))) * ψ (2 : ZMod p)) ^ k + star (χ (2 : ZMod (p ^ (m + 1))) * ψ (2 : ZMod p)) ^ k) =
      ((p - 1 : ℕ) : ℂ) * (if d₁ ∣ k then (w : ℂ) ^ k * (χ (2 : ZMod (p ^ (m + 1))) ^ k + star (χ (2 : ZMod (p ^ (m + 1)))) ^ k) else 0) := fun k _ => by
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      show ∑ ψ : DirichletCharacter ℂ p, (χ (2 : ZMod (p ^ (m + 1))) * ψ (2 : ZMod p)) ^ k =
        χ (2 : ZMod (p ^ (m + 1))) ^ k * (if d₁ ∣ k then ((p - 1 : ℕ) : ℂ) else 0) by simp_rw [mul_pow, ← Finset.mul_sum, hsum_ψ],
      show ∑ ψ : DirichletCharacter ℂ p, star (χ (2 : ZMod (p ^ (m + 1))) * ψ (2 : ZMod p)) ^ k =
        star (χ (2 : ZMod (p ^ (m + 1)))) ^ k * (if d₁ ∣ k then ((p - 1 : ℕ) : ℂ) else 0) by
          simp_rw [star_mul', mul_pow, ← Finset.mul_sum]
          rw [show ∑ ψ : DirichletCharacter ℂ p, star (ψ (2 : ZMod p)) ^ k = star (∑ ψ : DirichletCharacter ℂ p, ψ (2 : ZMod p) ^ k) by simp [star_sum, star_pow], hsum_ψ]
          split_ifs <;> simp]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_Ico_dvd_mul_eq hd1_pos hqd,
    show ∑ j ∈ Finset.Ico 1 qCod, (w : ℂ) ^ (j * d₁) * (χ (2 : ZMod (p ^ (m + 1))) ^ (j * d₁) + star (χ (2 : ZMod (p ^ (m + 1)))) ^ (j * d₁)) =
      ∑ j ∈ Finset.Ico 1 qCod, ((w ^ d₁ : ℝ) : ℂ) ^ j * ((χ (2 : ZMod (p ^ (m + 1))) ^ d₁) ^ j + star (χ (2 : ZMod (p ^ (m + 1))) ^ d₁) ^ j) from
      Finset.sum_congr rfl fun j _ => by
        have hwj : (w : ℂ) ^ (j * d₁) = ((w ^ d₁ : ℝ) : ℂ) ^ j := by rw [Complex.ofReal_pow, ← pow_mul, mul_comm d₁ j]
        have hzj : χ (2 : ZMod (p ^ (m + 1))) ^ (j * d₁) = (χ (2 : ZMod (p ^ (m + 1))) ^ d₁) ^ j := by rw [← pow_mul, mul_comm d₁ j]
        rw [hwj, hzj, show star (χ (2 : ZMod (p ^ (m + 1)))) ^ (j * d₁) = star (χ (2 : ZMod (p ^ (m + 1))) ^ d₁) ^ j by rw [← star_pow, ← star_pow, hzj]],
    show ((p - 1 : ℕ) : ℂ)⁻¹ * ((cTwoConst p w : ℂ) * (((p - 1 : ℕ) : ℂ) * ((1 + (w : ℂ) ^ dCod) / (1 - (w : ℂ) ^ dCod)) +
        (1 - (w : ℂ) ^ dCod)⁻¹ * (((p - 1 : ℕ) : ℂ) * ∑ j ∈ Finset.Ico 1 qCod, ((w ^ d₁ : ℝ) : ℂ) ^ j *
          ((χ (2 : ZMod (p ^ (m + 1))) ^ d₁) ^ j + star (χ (2 : ZMod (p ^ (m + 1))) ^ d₁) ^ j)))) =
      (cTwoConst p w : ℂ) * ((1 + (w : ℂ) ^ dCod) / (1 - (w : ℂ) ^ dCod) + (1 - (w : ℂ) ^ dCod)⁻¹ *
        ∑ j ∈ Finset.Ico 1 qCod, ((w ^ d₁ : ℝ) : ℂ) ^ j * ((χ (2 : ZMod (p ^ (m + 1))) ^ d₁) ^ j + star (χ (2 : ZMod (p ^ (m + 1))) ^ d₁) ^ j)) by
      field_simp [hpm1_ne]]
  have hζn : ‖χ (2 : ZMod (p ^ (m + 1))) ^ d₁‖ = 1 := by
    rw [norm_pow, show (2 : ZMod (p ^ (m + 1))) = (twoUnit p (m + 1) hp_odd : ZMod (p ^ (m + 1))) from rfl, norm_char_unit_eq_one, one_pow]
  have hζq : (χ (2 : ZMod (p ^ (m + 1))) ^ d₁) ^ qCod = 1 := by
    rw [← pow_mul, mul_comm, hqd, show (2 : ZMod (p ^ (m + 1))) = (twoUnit p (m + 1) hp_odd : ZMod (p ^ (m + 1))) from rfl,
      ← map_pow, ← Units.val_pow_eq_pow_val]
    change χ ((twoUnit p (m + 1) hp_odd ^ orderOf (twoUnit p (m + 1) hp_odd) : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) = 1
    rw [pow_orderOf_eq_one, Units.val_one, map_one]
  have hg := geom_norm_sq_expand hq_pos (pow_pos hw0 d₁) (pow_lt_one₀ hw0.le hw1 hd1_pos.ne') hζn hζq; push_cast at hg; congr 1
  rw [show (w : ℂ) ^ (2 * d₁) = ((w : ℂ) ^ d₁) ^ 2 by rw [← pow_mul, mul_comm],
    show (w : ℂ) ^ dCod = ((w : ℂ) ^ d₁) ^ qCod by rw [← pow_mul, mul_comm, hqd]]
  simpa only [Complex.ofReal_pow] using hg.symm
/-- **Universal upper bound on the `widehat{U_1}`-orbit-averaged primitive maximum**
(never equated with `‖K_p‖_{V_m → V_{m+1}}²` for `m ≥ 2`). -/
theorem mellin_u1_orbit_avg_prim_max_le_bound_d1 {p m : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hm : 1 ≤ m) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    let d₁ := ordTwoModPow p 1 hp_odd
    have hP : (primChars p (m + 1)).Nonempty := Finset.card_pos.mp <| by
      rw [card_primChars_pow_succ hp hm]; exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.totient_pos.mpr (pow_pos hp.pos m))
    (primChars p (m + 1)).sup' hP (fun χ =>
      ((p - 1 : ℕ) : ℝ)⁻¹ * ∑ ψ : DirichletCharacter ℂ p,
        ‖mellinLam p w (χ * DirichletCharacter.changeLevel (dvd_pow_self p (Nat.succ_ne_zero m)) ψ)‖ ^ 2) ≤
      cTwoConst p w * ((1 + w ^ d₁) / (1 - w ^ d₁)) := by
  intro d₁ hP; refine Finset.sup'_le hP _ fun χ _ => ?_; rw [mellin_u1_orbit_avg_lam_sq hp hp_odd hw0 hw1 χ]
  have hwd1_lt1 : w ^ d₁ < 1 := pow_lt_one₀ hw0.le hw1 (ordTwoModPow_pos p 1 hp_odd).ne'
  have hc2_pos : 0 < cTwoConst p w := div_pos (mul_pos (Nat.cast_pos.mpr hp.pos) (by linarith)) (by linarith)
  have hlb : 1 - w ^ d₁ ≤ ‖1 - (w : ℂ) ^ d₁ * χ (2 : ZMod (p ^ (m + 1))) ^ d₁‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((w : ℂ) ^ d₁ * χ (2 : ZMod (p ^ (m + 1))) ^ d₁)
    rwa [norm_one, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw0.le,
      show ‖χ (2 : ZMod (p ^ (m + 1)))‖ = 1 by
        rw [show (2 : ZMod (p ^ (m + 1))) = (twoUnit p (m + 1) hp_odd : ZMod (p ^ (m + 1))) from rfl, norm_char_unit_eq_one],
      one_pow, mul_one] at h
  refine mul_le_mul_of_nonneg_left ?_ hc2_pos.le; rw [show 1 - w ^ (2 * d₁) = (1 - w ^ d₁) * (1 + w ^ d₁) by rw [mul_comm, pow_mul]; ring]
  calc (1 - w ^ d₁) * (1 + w ^ d₁) / ‖1 - (w : ℂ) ^ d₁ * χ (2 : ZMod (p ^ (m + 1))) ^ d₁‖ ^ 2
      ≤ (1 - w ^ d₁) * (1 + w ^ d₁) / (1 - w ^ d₁) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by positivity)) (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) hlb 2)
    _ = (1 + w ^ d₁) / (1 - w ^ d₁) := by field_simp [(by linarith : 1 - w ^ d₁ ≠ 0)]

/-! ## 5. Concrete Non-Vacuity Witnesses (`p = 3, c = 1, m = 1` and `p = 5, c = -1, m = 1`) -/
private lemma unit_val_ne_zero {n : ℕ} [NeZero n] [Nontrivial (ZMod n)] (u : (ZMod n)ˣ) : u.val.val ≠ 0 :=
  fun h0 => not_isUnit_zero (ZMod.val_injective n (h0.trans (ZMod.val_zero (n := n)).symm) ▸ u.isUnit)
private lemma ordTwoModPow_eq_of_Ioo {p e d : ℕ} [NeZero (p ^ e)] [Fact (1 < p ^ e)]
    (hp_odd : p % 2 = 1) (hd : 0 < d) (h1 : 2 ^ d % p ^ e = 1) (hlt : ∀ m ∈ Finset.Ioo 0 d, 2 ^ m % p ^ e ≠ 1) :
    ordTwoModPow p e hp_odd = d := by
  have hpow : ∀ k : ℕ, twoUnit p e hp_odd ^ k = 1 ↔ 2 ^ k % p ^ e = 1 := fun k => by
    have hcast : (2 : ZMod (p ^ e)) ^ k = ((2 ^ k : ℕ) : ZMod (p ^ e)) := by push_cast; rfl
    refine ⟨fun h => ?_, fun h => Units.ext <| by
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact ZMod.val_injective (p ^ e) (by show ((2 : ZMod (p ^ e)) ^ k).val = _; rw [hcast, ZMod.val_natCast, h, ZMod.val_one])⟩
    have hv := congrArg (fun u : (ZMod (p ^ e))ˣ => (u : ZMod (p ^ e)).val) h; rw [Units.val_pow_eq_pow_val, Units.val_one] at hv
    have h' : ((2 ^ k : ℕ) : ZMod (p ^ e)).val = (1 : ZMod (p ^ e)).val := by rwa [← hcast]
    rwa [ZMod.val_natCast, ZMod.val_one] at h'
  exact (orderOf_eq_iff hd).mpr ⟨(hpow d).mpr h1, fun m hm0 hmd => mt (hpow m).mp (hlt m (Finset.mem_Ioo.mpr ⟨hmd, hm0⟩))⟩
/-- Non-vacuity witness at `p = 3, c = 1, m = 1` (`d₂ = 6, ρ(2) = -1/2, ρ(6) = 1`). -/
example : let f : (ZMod (3 ^ 1))ˣ → ℂ := fun y => if y.val.val = 1 then 1 else -1
    inVM 3 1 f ∧ 0 < haarNormSq f ∧ shiftAutocorrRho 3 1 1 2 f = (-1 : ℂ) / 2 ∧ shiftAutocorrRho 3 1 1 6 f = 1 := by
  intro f; have : Nontrivial (ZMod (3 ^ 1)) := ⟨⟨0, 1, by decide⟩⟩
  let u1 : (ZMod (3 ^ 1))ˣ := ZMod.unitOfCoprime 1 (by decide); let u2 : (ZMod (3 ^ 1))ˣ := ZMod.unitOfCoprime 2 (by decide)
  have ⟨hv1u, hv2u⟩ : u1.val.val = 1 ∧ u2.val.val = 2 := by decide
  have hne : u1 ≠ u2 := fun h => by have := congrArg (fun u : (ZMod (3 ^ 1))ˣ => u.val.val) h; omega
  have huniv : (Finset.univ : Finset (ZMod (3 ^ 1))ˣ) = {u1, u2} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hlt := ZMod.val_lt u.val; have hne0 := unit_val_ne_zero u; interval_cases h : u.val.val
    · exact absurd rfl hne0
    · exact Or.inl (Units.ext (ZMod.val_injective (3 ^ 1) (h.trans hv1u.symm)))
    · exact Or.inr (Units.ext (ZMod.val_injective (3 ^ 1) (h.trans hv2u.symm)))
  have hvm : inVM 3 1 f := by unfold inVM; simp only [show ¬ 2 ≤ 1 by decide, ↓reduceDIte]; rw [huniv, Finset.sum_pair hne]; simp only [f, hv1u, hv2u]; norm_num
  have htot3 : (3 ^ 1).totient = 2 := by decide
  have hnorm : haarNormSq f = 1 := by unfold haarNormSq; rw [huniv, Finset.sum_pair hne, htot3]; simp only [f, hv1u, hv2u]; norm_num
  have hord6 : ordTwoModPow 3 2 (by decide) = 6 := by have : Fact (1 < 3 ^ 2) := ⟨by decide⟩; exact ordTwoModPow_eq_of_Ioo (by decide) (by decide) (by decide) (by decide)
  refine ⟨hvm, by linarith, ?_, hord6 ▸ shiftAutocorrRho_ord_eq_one (by decide) (by decide) (by decide) le_rfl hvm (by linarith)⟩
  unfold shiftAutocorrRho; rw [hnorm, Complex.ofReal_one, div_one]; unfold haarInner; rw [huniv, Finset.sum_pair hne, htot3]
  have ⟨harg1, harg2⟩ : shiftArg 3 1 1 2 u1 = (2 : ZMod (3 ^ 1)) ∧ shiftArg 3 1 1 2 u2 = (0 : ZMod (3 ^ 1)) := by decide
  have hu1 : IsUnit (shiftArg 3 1 1 2 u1) := harg1 ▸ u2.isUnit; have hnu2 : ¬ IsUnit (shiftArg 3 1 1 2 u2) := by rw [harg2]; exact not_isUnit_zero
  have hunit1 : hu1.unit.val.val = 2 := (congrArg ZMod.val (hu1.unit_spec.trans harg1)).trans (by decide : (2 : ZMod (3 ^ 1)).val = 2)
  unfold shiftedTildeOp; rw [dite_eq_left hu1, dite_eq_right hnu2]; simp only [f, hunit1, hv1u, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_mul, add_zero, star_one, mul_one]; norm_num
/-- Non-vacuity witness at `p = 5, c = -1, m = 1` (`d₁ = 4, d₂ = 20, f = [2, -1, -2, 1]`). -/
example : let f : (ZMod (5 ^ 1))ˣ → ℂ := fun y => match y.val.val with | 1 => 2 | 2 => -1 | 3 => -2 | _ => 1
    inVM 5 1 f ∧ 0 < haarNormSq f ∧ ordTwoModPow 5 1 (by decide) = 4 ∧ ordTwoModPow 5 2 (by decide) = 20 := by
  intro f; have : Nontrivial (ZMod (5 ^ 1)) := ⟨⟨0, 1, by decide⟩⟩
  let u1 : (ZMod (5 ^ 1))ˣ := ZMod.unitOfCoprime 1 (by decide); let u2 : (ZMod (5 ^ 1))ˣ := ZMod.unitOfCoprime 2 (by decide)
  let u3 : (ZMod (5 ^ 1))ˣ := ZMod.unitOfCoprime 3 (by decide); let u4 : (ZMod (5 ^ 1))ˣ := ZMod.unitOfCoprime 4 (by decide)
  have hv : u1.val.val = 1 ∧ u2.val.val = 2 ∧ u3.val.val = 3 ∧ u4.val.val = 4 := by decide
  have hne : u1 ≠ u2 ∧ u1 ≠ u3 ∧ u1 ≠ u4 ∧ u2 ≠ u3 ∧ u2 ≠ u4 ∧ u3 ≠ u4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg (fun u : (ZMod (5 ^ 1))ˣ => u.val.val) h <;> omega
  have huniv : (Finset.univ : Finset (ZMod (5 ^ 1))ˣ) = {u1, u2, u3, u4} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hlt := ZMod.val_lt u.val; have hne0 := unit_val_ne_zero u; interval_cases h : u.val.val
    · exact absurd rfl hne0
    · exact Or.inl (Units.ext (ZMod.val_injective (5 ^ 1) (h.trans hv.1.symm)))
    · exact Or.inr (Or.inl (Units.ext (ZMod.val_injective (5 ^ 1) (h.trans hv.2.1.symm))))
    · exact Or.inr (Or.inr (Or.inl (Units.ext (ZMod.val_injective (5 ^ 1) (h.trans hv.2.2.1.symm)))))
    · exact Or.inr (Or.inr (Or.inr (Units.ext (ZMod.val_injective (5 ^ 1) (h.trans hv.2.2.2.symm)))))
  refine ⟨?_, ?_, by have : Fact (1 < 5 ^ 1) := ⟨by decide⟩; exact ordTwoModPow_eq_of_Ioo (by decide) (by decide) (by decide) (by decide),
    by have : Fact (1 < 5 ^ 2) := ⟨by decide⟩; exact ordTwoModPow_eq_of_Ioo (by decide) (by decide) (by decide) (by decide)⟩
  · unfold inVM; simp only [show ¬ 2 ≤ 1 by decide, ↓reduceDIte]; rw [huniv, Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]), Finset.sum_insert (by simp [hne.2.2.2.2.2]), Finset.sum_singleton]; simp only [f, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]; norm_num
  · unfold haarNormSq; have htot5 : (5 ^ 1).totient = 4 := by decide
    rw [huniv, htot5, Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]), Finset.sum_insert (by simp [hne.2.2.2.2.2]), Finset.sum_singleton]; simp only [f, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]; norm_num

end

end CollatzAnalytic.PadicMellinShiftAutocorrBase

/- APAF Bioinformatics | PadicMellinShiftAutocorrBase.lean | Approved | 2026-12-29 -/
