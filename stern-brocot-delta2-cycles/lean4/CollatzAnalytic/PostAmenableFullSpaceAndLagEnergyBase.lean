/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicMellinShiftAutocorrBase
import CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase

/-!
# Post-Amenable Full-Space Identity, Universal `p = 3` Formula, and Lag-Energy Bounds (`SB-736` Module 1 of 4)

Unconditional finite-ring structural identities (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero legacy
`#613`/`#614`/`#689` hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`):

1. Pointwise normalisation bridge (`kpOp_eq_klCycleSum_div_kirchhoffLamP`) at `w = 2 ^ (-α)`.
2. Full-space (`r = 0`) constant identity (`kpFullSeed`, `kpFullIter`,
   `kpFullIter_eq_statSyracuseDensity`, `kpFullIter_haarNormSq_eq_statSyracuseDensity_l2`).
3. Universal all-`w` `p = 3` level-`1` formula (`kpOp_three_v1_to_v2_norm_sq_exact`,
   `kpOp_three_v1_to_v2_ratio_c2_eq`, `kpOp_three_v1_to_v2_at_half_eq_five_sevenths`).
4. Autocorrelation norm bound and Cauchy-Schwarz lag-energy bounds (`shiftAutocorrRho_norm_le_one`,
   `kpOp_lag_energy_cauchy_schwarz_exact_bound`, `kpOp_lag_energy_cauchy_schwarz_p_minus_one_bound`).
-/

namespace CollatzAnalytic.PostAmenableFullSpaceAndLagEnergyBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase

/-! ## 1. Exact Pointwise Bridge Between `kpOp` and `klCycleSum / kirchhoffLamP` -/

private lemma coprimeModP_unit_equiv_sum {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    [NeZero (p ^ k)] {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ y : (ZMod (p ^ k))ˣ, F y.val.val = ∑ y ∈ coprimeModP p k, F y := by
  refine Finset.sum_nbij (fun y : (ZMod (p ^ k))ˣ => y.val.val)
    (fun y _ => coprimeModP_mem_iff.mpr ⟨ZMod.val_lt y.val, fun h0 => by
      have hcop := (ZMod.isUnit_iff_coprime y.val.val (p ^ k)).mp
        (by rw [ZMod.natCast_zmod_val]; exact y.isUnit)
      have hd := (Nat.coprime_pow_right_iff hk _ _).mp hcop
      exact (hp.coprime_iff_not_dvd.mp hd.symm) (Nat.dvd_of_mod_eq_zero h0)⟩)
    (fun y₁ _ y₂ _ h => Units.ext (ZMod.val_injective (p ^ k) h))
    (fun y hy => by
      rcases coprimeModP_mem_iff.mp hy with ⟨hlt, hmod⟩
      have hcop : y.Coprime (p ^ k) := (Nat.coprime_pow_right_iff hk y p).mpr
        (hp.coprime_iff_not_dvd.mpr (fun hd => hmod (Nat.mod_eq_zero_of_dvd hd))).symm
      refine ⟨ZMod.unitOfCoprime y hcop, Finset.mem_univ _, ?_⟩
      change ((y : ℕ) : ZMod (p ^ k)).val = y
      exact ZMod.val_natCast_of_lt hlt)
    (fun _ _ => rfl)

private lemma ordTwoModPow_dvd_totient {p k : ℕ} (hp_odd : p % 2 = 1) [NeZero (p ^ k)] :
    ordTwoModPow p k hp_odd ∣ (p ^ k).totient := by
  have hc : Fintype.card (ZMod (p ^ k))ˣ = (p ^ k).totient := ZMod.card_units_eq_totient (p ^ k)
  simpa [ordTwoModPow, hc] using orderOf_dvd_card (x := twoUnit p k hp_odd)

private lemma ecEmbed_eq_shift_iff_oddChild {p m n : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (y : (ZMod (p ^ m))ˣ) (r : (ZMod (p ^ (m + 1)))ˣ) :
    ecEmbed p c m hp hc y = twoUnit p (m + 1) hp_odd ^ (n + 1) * r ↔
      oddChildModP p c (m + 1) y.val.val = mul2PowP p (m + 1) n r.val.val := by
  have h2m : (2 : ℤ) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ) = ((p ^ (m + 1) : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := m + 1)
  have hinv_z : (2 : ZMod (p ^ (m + 1))) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ZMod (p ^ (m + 1))) = 1 := by
    have hz := congrArg (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) h2m
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_natCast,
      ZMod.natCast_self, zero_add, Int.cast_one] at hz; exact hz
  have hcast_oc : (oddChildModP p c (m + 1) y.val.val : ZMod (p ^ (m + 1))) =
      ((c + (p : ℤ) * y.val.val : ℤ) : ZMod (p ^ (m + 1))) *
        (((p ^ (m + 1) + 1) / 2 : ℕ) : ZMod (p ^ (m + 1))) := by
    have hcZ := oddChildModP_cast_eq c hp y.val.val (k := m + 1)
    have h := (ZMod.intCast_eq_intCast_iff _ _ (p ^ (m + 1))).mpr
      (Int.mod_modEq (((p : ℤ) * y.val.val + c) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ)) ((p ^ (m + 1) : ℕ) : ℤ))
    rw [← hcZ, Int.cast_natCast] at h; rw [h, Int.cast_mul, Int.cast_natCast]; congr 1; push_cast; ring
  have hcast_rhs : (mul2PowP p (m + 1) n r.val.val : ZMod (p ^ (m + 1))) =
      (2 : ZMod (p ^ (m + 1))) ^ n * (r : ZMod (p ^ (m + 1))) := by
    unfold mul2PowP; rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  have hrhs_v : (((twoUnit p (m + 1) hp_odd ^ (n + 1) * r : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1)))) =
      (2 : ZMod (p ^ (m + 1))) ^ n * (2 : ZMod (p ^ (m + 1))) * (r : ZMod (p ^ (m + 1))) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    have h2p : ((twoUnit p (m + 1) hp_odd : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) ^ (n + 1) =
        (2 : ZMod (p ^ (m + 1))) ^ n * (2 : ZMod (p ^ (m + 1))) := by
      exact pow_succ (2 : ZMod (p ^ (m + 1))) n
    rw [h2p]
  have hlt_oc : oddChildModP p c (m + 1) y.val.val < p ^ (m + 1) :=
    (coprimeModP_mem_iff.mp (oddChildModP_mem hp hp_odd hc (by omega : 2 ≤ m + 1))).1
  have hlt_rh : mul2PowP p (m + 1) n r.val.val < p ^ (m + 1) := Nat.mod_lt _ (pow_pos hp.pos (m + 1))
  constructor
  · intro heq
    have hv' := (ecEmbed_val p c m hp hc y).symm.trans ((congrArg Units.val heq).trans hrhs_v)
    have hz : (oddChildModP p c (m + 1) y.val.val : ZMod (p ^ (m + 1))) =
        (mul2PowP p (m + 1) n r.val.val : ZMod (p ^ (m + 1))) := by
      rw [hcast_oc, hv', hcast_rhs]
      calc (2 : ZMod (p ^ (m + 1))) ^ n * (2 : ZMod (p ^ (m + 1))) * (r : ZMod (p ^ (m + 1))) *
              (((p ^ (m + 1) + 1) / 2 : ℕ) : ZMod (p ^ (m + 1)))
          = (2 : ZMod (p ^ (m + 1))) ^ n * (r : ZMod (p ^ (m + 1))) *
              ((2 : ZMod (p ^ (m + 1))) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ZMod (p ^ (m + 1)))) := by ring
        _ = (2 : ZMod (p ^ (m + 1))) ^ n * (r : ZMod (p ^ (m + 1))) := by rw [hinv_z, mul_one]
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt_oc, Nat.mod_eq_of_lt hlt_rh] at hmod
  · intro heq
    apply Units.ext; rw [ecEmbed_val, hrhs_v]
    have hz : (oddChildModP p c (m + 1) y.val.val : ZMod (p ^ (m + 1))) =
        (mul2PowP p (m + 1) n r.val.val : ZMod (p ^ (m + 1))) := by rw [heq]
    rw [hcast_oc, hcast_rhs] at hz
    calc ((c + (p : ℤ) * y.val.val : ℤ) : ZMod (p ^ (m + 1)))
        = ((c + (p : ℤ) * y.val.val : ℤ) : ZMod (p ^ (m + 1))) *
            ((2 : ZMod (p ^ (m + 1))) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ZMod (p ^ (m + 1)))) := by
            rw [hinv_z, mul_one]
      _ = (2 : ZMod (p ^ (m + 1))) *
            (((c + (p : ℤ) * y.val.val : ℤ) : ZMod (p ^ (m + 1))) *
              (((p ^ (m + 1) + 1) / 2 : ℕ) : ZMod (p ^ (m + 1)))) := by ring
      _ = (2 : ZMod (p ^ (m + 1))) ^ n * (2 : ZMod (p ^ (m + 1))) * (r : ZMod (p ^ (m + 1))) := by
            rw [hz]; ring

/-- **Exact pointwise operator reconciliation:** at `w = 2 ^ (-α)`, `kpOp` equals
`klCycleSum / kirchhoffLamP` pointwise for all odd primes `p ≥ 3`, `p ∤ c`, `m ≥ 1`, `α > 0`. -/
theorem kpOp_eq_klCycleSum_div_kirchhoffLamP {p m : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m) (hα : 0 < α)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (f : ℕ → ℝ) (r : (ZMod (p ^ (m + 1)))ˣ) :
    kpOp p c m hp hp_odd hc ((2 : ℝ) ^ (-α)) (fun y => (f y.val.val : ℂ)) r =
      ((klCycleSum p c (m + 1) α f r.val.val / kirchhoffLamP p α : ℝ) : ℂ) := by
  set w : ℝ := (2 : ℝ) ^ (-α)
  set d : ℕ := ordTwoModPow p (m + 1) hp_odd
  set D : ℕ := (p ^ (m + 1)).totient
  have hd_pos : 0 < d := ordTwoModPow_pos p (m + 1) hp_odd
  set q : ℕ := D / d
  have hD_eq : D = q * d := (Nat.div_mul_cancel (ordTwoModPow_dvd_totient hp_odd)).symm
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
  have hw1 : w < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hcoeff : ((p : ℝ) / 2) ^ α / kirchhoffLamP p α = (p : ℝ) * (1 - w) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have h1w : 1 - w = ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by
      dsimp [w]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [h2a_pos.ne']
    have hpm1 : (p : ℝ) ^ α = (p : ℝ) * (p : ℝ) ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hp_pos, Real.rpow_one]
    unfold kirchhoffLamP
    rw [h1w, Real.div_rpow hp_pos.le (by norm_num) α, hpm1]
    have h2a_ne : (2 : ℝ) ^ α - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)).ne'
    have hpam1_ne : (p : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hp_pos (α - 1)).ne'
    field_simp [h2a_pos.ne', h2a_ne, hpam1_ne]
  have hterm : ∀ n : ℕ,
      ecOp p c m hp hc (fun y => (f y.val.val : ℂ)) (twoUnit p (m + 1) hp_odd ^ (n + 1) * r) =
        (((Real.sqrt p * dualCP p c (m + 1) f (mul2PowP p (m + 1) n r.val.val)) : ℝ) : ℂ) := by
    intro n; unfold ecOp dualCP
    rw [Nat.add_sub_cancel, ← coprimeModP_unit_equiv_sum hp hm
      (fun u => if oddChildModP p c (m + 1) u = mul2PowP p (m + 1) n r.val.val then f u else 0)]
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : ecEmbed p c m hp hc y = twoUnit p (m + 1) hp_odd ^ (n + 1) * r
    · rw [ite_eq_left h, ite_eq_left ((ecEmbed_eq_shift_iff_oddChild hp hp_odd hc hm y r).mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt (ecEmbed_eq_shift_iff_oddChild hp hp_odd hc hm y r).mpr h), Complex.ofReal_zero, mul_zero]
  have hper : ∀ t i : ℕ,
      mul2PowP p (m + 1) (t * d + i) r.val.val = mul2PowP p (m + 1) i r.val.val := by
    intro t i
    have htd : (twoUnit p (m + 1) hp_odd) ^ (t * d) = 1 := by
      rw [mul_comm, pow_mul]
      change (twoUnit p (m + 1) hp_odd ^ orderOf (twoUnit p (m + 1) hp_odd)) ^ t = 1
      rw [pow_orderOf_eq_one, one_pow]
    have hv : ((2 ^ (t * d) : ℕ) : ZMod (p ^ (m + 1))) = ((1 : ℕ) : ZMod (p ^ (m + 1))) := by
      simpa [twoUnit, Units.val_pow_eq_pow_val, Nat.cast_pow] using congrArg Units.val htd
    have hmod : 2 ^ (t * d) % p ^ (m + 1) = 1 := by
      rw [ZMod.natCast_eq_natCast_iff] at hv
      rw [Nat.ModEq, Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by omega))] at hv; exact hv
    unfold mul2PowP
    rw [pow_add, mul_comm (2 ^ (t * d)), mul_assoc,
      show 2 ^ i * (2 ^ (t * d) * r.val.val) = 2 ^ (t * d) * (2 ^ i * r.val.val) by ring,
      Nat.mul_mod, hmod, one_mul, Nat.mod_mod]
  have hpow_w : ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) = w ^ j := fun j => by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hblock : ∀ k : ℕ,
      ∑ j ∈ Finset.range (k * d), w ^ j * dualCP p c (m + 1) f (mul2PowP p (m + 1) j r.val.val) =
        (∑ t ∈ Finset.range k, (w ^ d) ^ t) *
          ∑ i ∈ Finset.range d, w ^ i * dualCP p c (m + 1) f (mul2PowP p (m + 1) i r.val.val) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) * d = k * d + d by ring, Finset.sum_range_add, Finset.sum_range_succ, add_mul, ih]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [hper k i, ← pow_mul, mul_comm d k, pow_add]; ring
  have h1wd_ne : 1 - w ^ d ≠ 0 := by linarith [pow_lt_one₀ hw0.le hw1 hd_pos.ne']
  have h1wD_ne : 1 - w ^ D ≠ 0 := by
    linarith [pow_lt_one₀ hw0.le hw1 (Nat.totient_pos.mpr (pow_pos hp.pos (m + 1))).ne']
  have hgeom : ∑ t ∈ Finset.range q, (w ^ d) ^ t = (1 - w ^ D) / (1 - w ^ d) := by
    have hwd_lt1 : w ^ d < 1 := pow_lt_one₀ hw0.le hw1 hd_pos.ne'
    rw [geom_sum_eq hwd_lt1.ne, ← pow_mul, mul_comm d q, ← hD_eq]
    exact (div_eq_div_iff (by linarith) h1wd_ne).mpr (by ring)
  have hrhs : klCycleSum p c (m + 1) α f r.val.val / kirchhoffLamP p α =
      (p : ℝ) * (1 - w) / (1 - w ^ d) *
        ∑ i ∈ Finset.range d, w ^ i * dualCP p c (m + 1) f (mul2PowP p (m + 1) i r.val.val) := by
    have hsum_rw : (∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c (m + 1) f (mul2PowP p (m + 1) j r.val.val)) / kirchhoffLamP p α =
        (p : ℝ) * (1 - w) *
          ∑ j ∈ Finset.range D, w ^ j * dualCP p c (m + 1) f (mul2PowP p (m + 1) j r.val.val) := by
      rw [Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpow_w j, ← hcoeff]; ring
    have hkl : klCycleSum p c (m + 1) α f r.val.val =
        (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
          ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            dualCP p c (m + 1) f (mul2PowP p (m + 1) j r.val.val) := rfl
    rw [hkl, hpow_w D, mul_div_assoc, hsum_rw, hD_eq, hblock q, hgeom, ← hD_eq]
    field_simp [h1wD_ne, h1wd_ne]
  rw [hrhs]; unfold kpOp mwOp; dsimp only; simp_rw [hterm]; push_cast
  have hsqp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p)]; norm_cast
  rw [show ∑ n ∈ Finset.range d, (w : ℂ) ^ n *
      ((Real.sqrt p : ℂ) * (dualCP p c (m + 1) f (mul2PowP p (m + 1) n r.val.val) : ℂ)) =
      (Real.sqrt p : ℂ) * ∑ n ∈ Finset.range d,
        (w : ℂ) ^ n * (dualCP p c (m + 1) f (mul2PowP p (m + 1) n r.val.val) : ℂ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  calc (Real.sqrt p : ℂ) * (1 - (w : ℂ)) / (1 - (w : ℂ) ^ d) *
          ((Real.sqrt p : ℂ) * ∑ n ∈ Finset.range d, (w : ℂ) ^ n * (dualCP p c (m + 1) f (mul2PowP p (m + 1) n r.val.val) : ℂ))
      = ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * (1 - (w : ℂ)) / (1 - (w : ℂ) ^ d) *
          ∑ n ∈ Finset.range d, (w : ℂ) ^ n * (dualCP p c (m + 1) f (mul2PowP p (m + 1) n r.val.val) : ℂ) := by ring
    _ = (p : ℂ) * (1 - (w : ℂ)) / (1 - (w : ℂ) ^ d) *
          ∑ n ∈ Finset.range d, (w : ℂ) ^ n * (dualCP p c (m + 1) f (mul2PowP p (m + 1) n r.val.val) : ℂ) := by rw [hsqp]

/-! ## 2. Full-Space (`r = 0`) Constant Identity Matching `statSyracuseDensity` -/

/-- Level-`1` full-space (`r = 0`) seed obtained by projecting `kpOp 1` over mod-`p` fibres. -/
def kpFullSeed (p : ℕ) (c : ℤ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    [NeZero (p ^ 1)] [NeZero (p ^ 2)] (u : (ZMod (p ^ 1))ˣ) : ℂ :=
  ((p : ℝ)⁻¹ : ℂ) * ∑ j ∈ Finset.range p,
    let r_nat := u.val.val + j * p
    let hu_unit : IsUnit ((r_nat : ℕ) : ZMod (p ^ 2)) :=
      (ZMod.isUnit_iff_coprime r_nat (p ^ 2)).mpr <|
        (Nat.coprime_pow_right_iff (by decide : 0 < 2) r_nat p).mpr <|
          (hp.coprime_iff_not_dvd.mpr fun hd => by
            have h0 : r_nat % p = 0 := Nat.mod_eq_zero_of_dvd hd
            rw [Nat.add_mul_mod_self_right] at h0
            have hcop := (ZMod.isUnit_iff_coprime u.val.val (p ^ 1)).mp
              (show IsUnit ((u.val.val : ℕ) : ZMod (p ^ 1)) by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
            have hcop' : u.val.val.Coprime p := (Nat.coprime_pow_right_iff (by decide : 0 < 1) _ _).mp hcop
            exact (hp.coprime_iff_not_dvd.mp hcop'.symm) (Nat.dvd_of_mod_eq_zero h0)).symm
    kpOp p c 1 hp hp_odd hc w (fun _ => 1) hu_unit.unit

/-- Iterated `kpOp` starting from the full-space (`r = 0`) seed `kpFullSeed`. -/
def kpFullIter (p : ℕ) (c : ℤ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ) :
    (M : ℕ) → (ZMod (p ^ (1 + M)))ˣ → ℂ
  | 0 =>
      let _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩
      let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.pos.ne'⟩
      kpFullSeed p c hp hp_odd hc w
  | M + 1 =>
      let _ : NeZero (p ^ (1 + M)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      let _ : NeZero (p ^ (1 + M + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      kpOp p c (1 + M) hp hp_odd hc w (kpFullIter p c hp hp_odd hc w M)

/-- **Exact pointwise full-space (`r = 0`) identity:** `kpFullIter` equals `statSyracuseDensity`
identically across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, and `M : ℕ`. -/
theorem kpFullIter_eq_statSyracuseDensity {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∀ (M : ℕ) (r : (ZMod (p ^ (1 + M)))ˣ),
      kpFullIter p c hp hp_odd hc ((2 : ℝ) ^ (-α)) M r =
        (statSyracuseDensity p c α M r.val.val : ℂ)
  | 0, u => by
    have _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩
    have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.pos.ne'⟩
    change kpFullSeed p c hp hp_odd hc ((2 : ℝ) ^ (-α)) u = _
    unfold kpFullSeed; rw [statSyracuseDensity_zero]; unfold statSeedModP
    rw [one_div]; push_cast; congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt_u : u.val.val < p := by simpa [pow_one] using ZMod.val_lt u.val
    have hlt_r : u.val.val + j * p < p ^ 2 := by have := Finset.mem_range.mp hj; rw [sq]; nlinarith
    rw [show (fun _ : (ZMod (p ^ 1))ˣ => (1 : ℂ)) = (fun y => ((fun _ : ℕ => (1 : ℝ)) y.val.val : ℂ)) by funext; simp,
      kpOp_eq_klCycleSum_div_kirchhoffLamP hp hp_odd hc le_rfl hα (fun _ => 1)]
    congr 1; unfold normalizedSyracuseDensity klLiftIter
    simp only [pow_one, Nat.add_zero]
    exact congrArg (· / kirchhoffLamP p α) (congrArg (klCycleSum p c (1 + 1) α (fun _ => 1))
      ((congrArg ZMod.val (IsUnit.unit_spec _)).trans (by
        have hcast : ((u.val.val : ℕ) : ZMod (p ^ 2)) + (j : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
            ((u.val.val + j * p : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
        rw [hcast]; exact ZMod.val_natCast_of_lt hlt_r)))
  | M + 1, r => by
    have _ : NeZero (p ^ (1 + M)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
    have _ : NeZero (p ^ (1 + M + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
    change kpOp p c (1 + M) hp hp_odd hc ((2 : ℝ) ^ (-α)) (kpFullIter p c hp hp_odd hc ((2 : ℝ) ^ (-α)) M) r = _
    have hih : kpFullIter p c hp hp_odd hc ((2 : ℝ) ^ (-α)) M =
        fun y => (statSyracuseDensity p c α M y.val.val : ℂ) :=
      funext fun y => kpFullIter_eq_statSyracuseDensity hp hp_odd hc hα M y
    rw [hih, kpOp_eq_klCycleSum_div_kirchhoffLamP hp hp_odd hc (by omega : 1 ≤ 1 + M) hα,
      statSyracuseDensity_succ]

/-- **Exact `L²` Haar-norm identity for `r = 0`:** `haarNormSq (kpFullIter ... M)` equals the
empirical average squared norm of `statSyracuseDensity p c α M`. -/
theorem kpFullIter_haarNormSq_eq_statSyracuseDensity_l2 {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (M : ℕ) :
    let _ : NeZero (p ^ (1 + M)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
    haarNormSq (kpFullIter p c hp hp_odd hc ((2 : ℝ) ^ (-α)) M) =
      (∑ r ∈ coprimeModP p (1 + M), (statSyracuseDensity p c α M r) ^ 2) /
        ((coprimeModP p (1 + M)).card : ℝ) := by
  have _ : NeZero (p ^ (1 + M)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
  unfold haarNormSq
  simp_rw [kpFullIter_eq_statSyracuseDensity hp hp_odd hc hα M, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [coprimeModP_unit_equiv_sum hp (by omega : 1 ≤ 1 + M) (fun r => (statSyracuseDensity p c α M r) ^ 2),
    card_coprimeModP_eq_totient hp (by omega : 1 ≤ 1 + M), div_eq_inv_mul]

/-! ## 3. Universal All-`w` Exact `p = 3` Level-`1` Formula -/

private lemma p3_unit_pair_and_tot :
    ∃ (u1 u2 : (ZMod (3 ^ 1))ˣ),
      u1.val.val = 1 ∧ u2.val.val = 2 ∧ u1 ≠ u2 ∧
      (Finset.univ : Finset (ZMod (3 ^ 1))ˣ) = {u1, u2} ∧ (3 ^ 1).totient = 2 := by
  let u1 : (ZMod (3 ^ 1))ˣ := ZMod.unitOfCoprime 1 (by decide)
  let u2 : (ZMod (3 ^ 1))ˣ := ZMod.unitOfCoprime 2 (by decide)
  have ⟨h1, h2⟩ : u1.val.val = 1 ∧ u2.val.val = 2 := by decide
  have : Nontrivial (ZMod (3 ^ 1)) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨u1, u2, h1, h2, fun h => by have := congrArg (fun u : (ZMod (3 ^ 1))ˣ => u.val.val) h; omega, ?_, by decide⟩
  ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hne0 : u.val.val ≠ 0 := fun h0 => absurd (ZMod.val_injective (3 ^ 1) (h0.trans (ZMod.val_zero (n := 3 ^ 1)).symm) ▸ u.isUnit) not_isUnit_zero
  by_cases hv1 : u.val.val = 1
  · exact Or.inl (Units.ext (ZMod.val_injective (3 ^ 1) (hv1.trans h1.symm)))
  · have hlt := ZMod.val_lt u.val; exact Or.inr (Units.ext (ZMod.val_injective (3 ^ 1) ((by omega : u.val.val = 2).trans h2.symm)))

private lemma sum_prim_ec_norm_sq_pub {p m : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c))
    (hm : 1 ≤ m) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) :
    ∑ χ ∈ primChars p (m + 1), ‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 = haarNormSq f := by
  have hp_c := mellinFT_parseval_complex (ecOp p c m hp hc f) (ecOp p c m hp hc f)
  rw [haarInner_self_eq_haarNormSq, ec_haar_isometry hp hc hm f] at hp_c
  have hall : ∑ χ : DirichletCharacter ℂ (p ^ (m + 1)), ‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 = haarNormSq f :=
    Complex.ofReal_injective <| by
      rw [← hp_c]; push_cast
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [← hall]
  exact Finset.sum_subset (Finset.subset_univ _) fun χ _ hnp => by
    rw [nonprim_ec_vanishing_on_v hp hc hm hf (by simpa [primChars] using hnp), norm_zero]; norm_num

private lemma p3_rho_k2_k4_neg_half {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {f : (ZMod (3 ^ 1))ˣ → ℂ} (hf : inVM 3 1 f) (hfn : 0 < haarNormSq f) :
    (shiftAutocorrRho 3 c 1 2 f).re = -(1 / 2 : ℝ) ∧
    (shiftAutocorrRho 3 c 1 4 f).re = -(1 / 2 : ℝ) := by
  obtain ⟨u1, u2, h1, h2, hne, huniv, htot⟩ := p3_unit_pair_and_tot
  have hf2 : f u2 = -f u1 := eq_neg_of_add_eq_zero_right <| by
    have hv : ∑ y : (ZMod (3 ^ 1))ˣ, f y = 0 := by simpa [inVM] using hf
    rwa [huniv, Finset.sum_pair hne] at hv
  have hnorm_eq : haarNormSq f = ‖f u1‖ ^ 2 := by
    unfold haarNormSq; rw [huniv, Finset.sum_pair hne, htot, hf2, norm_neg]; norm_num; ring
  have hinner : ∀ (k : ℕ),
      (shiftQuot 3 1 k * (c : ZMod (3 ^ 1)) = 1 ∨ shiftQuot 3 1 k * (c : ZMod (3 ^ 1)) = 2) →
      (2 : ZMod (3 ^ 1)) ^ k = 1 → (shiftAutocorrRho 3 c 1 k f).re = -(1 / 2 : ℝ) := by
    intro k hqc h2k
    have h1n : haarInner (shiftedTildeOp 3 c 1 k f) f = -(((‖f u1‖ ^ 2 / 2 : ℝ) : ℂ)) := by
      have : Nontrivial (ZMod (3 ^ 1)) := ⟨⟨0, 1, by decide⟩⟩
      unfold haarInner; rw [huniv, Finset.sum_pair hne, htot]
      have harg1 : shiftArg 3 c 1 k u1 = shiftQuot 3 1 k * (c : ZMod (3 ^ 1)) + 1 := by
        unfold shiftArg; rw [h2k, one_mul, show (u1 : ZMod (3 ^ 1)) = 1 from ZMod.val_injective 3 h1]
      have harg2 : shiftArg 3 c 1 k u2 = shiftQuot 3 1 k * (c : ZMod (3 ^ 1)) + 2 := by
        unfold shiftArg; rw [h2k, one_mul, show (u2 : ZMod (3 ^ 1)) = 2 from ZMod.val_injective 3 h2]
      have hmul_c : f u1 * star (f u1) = ((‖f u1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rcases hqc with hq1 | hq2
      · rw [hq1] at harg1 harg2
        have h11 : (1 : ZMod (3 ^ 1)) + 1 = (u2 : ZMod (3 ^ 1)) := (ZMod.val_injective 3 h2).symm
        have hu1 : IsUnit (shiftArg 3 c 1 k u1) := by rw [harg1, h11]; exact u2.isUnit
        have hnu2 : ¬ IsUnit (shiftArg 3 c 1 k u2) := by
          rw [harg2, show (1 : ZMod (3 ^ 1)) + 2 = 0 by decide]; exact not_isUnit_zero
        unfold shiftedTildeOp; rw [dite_eq_left hu1, dite_eq_right hnu2,
          Units.ext (hu1.unit_spec.trans (harg1.trans h11)), hf2, zero_mul, add_zero, neg_mul, hmul_c]
        push_cast; ring
      · rw [hq2] at harg1 harg2
        have h22 : (2 : ZMod (3 ^ 1)) + 2 = (u1 : ZMod (3 ^ 1)) := (ZMod.val_injective 3 h1).symm
        have hnu1 : ¬ IsUnit (shiftArg 3 c 1 k u1) := by
          rw [harg1, show (2 : ZMod (3 ^ 1)) + 1 = 0 by decide]; exact not_isUnit_zero
        have hu2 : IsUnit (shiftArg 3 c 1 k u2) := by rw [harg2, h22]; exact u1.isUnit
        unfold shiftedTildeOp; rw [dite_eq_right hnu1, dite_eq_left hu2,
          Units.ext (hu2.unit_spec.trans (harg2.trans h22)), hf2, zero_mul, zero_add, star_neg, mul_neg, hmul_c]
        push_cast; ring
    unfold shiftAutocorrRho; rw [h1n, hnorm_eq]
    have hc_ne : ((‖f u1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hnorm_eq] : (‖f u1‖ ^ 2 : ℝ) ≠ 0)
    rw [show -(((‖f u1‖ ^ 2 / 2 : ℝ) : ℂ)) / ((‖f u1‖ ^ 2 : ℝ) : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by
      field_simp [hc_ne]; push_cast; ring, Complex.ofReal_re]
  have hc_mod : (c : ZMod (3 ^ 1)) = 1 ∨ (c : ZMod (3 ^ 1)) = 2 := by
    have : Nontrivial (ZMod (3 ^ 1)) := ⟨⟨0, 1, by decide⟩⟩
    have hne0 : (c : ZMod (3 ^ 1)) ≠ 0 := fun h0 => hc (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd c (3 ^ 1)).mp h0)
    have hlt := ZMod.val_lt (c : ZMod (3 ^ 1))
    have hvne : (c : ZMod (3 ^ 1)).val ≠ 0 := fun h0 => hne0 (ZMod.val_injective (3 ^ 1) (h0.trans (ZMod.val_zero (n := 3 ^ 1)).symm))
    by_cases hv1 : (c : ZMod (3 ^ 1)).val = 1
    · exact Or.inl (ZMod.val_injective (3 ^ 1) (hv1.trans (by decide : (1 : ZMod (3 ^ 1)).val = 1).symm))
    · exact Or.inr (ZMod.val_injective (3 ^ 1) ((by omega : (c : ZMod (3 ^ 1)).val = 2).trans (by decide : (2 : ZMod (3 ^ 1)).val = 2).symm))
  exact ⟨hinner 2 (by rw [show shiftQuot 3 1 2 = 1 by decide, one_mul]; exact hc_mod) (by decide),
    hinner 4 (by rw [show shiftQuot 3 1 4 = 2 by decide]; rcases hc_mod with h | h <;> rw [h] <;> decide) (by decide)⟩

/-- Public copy (distinct name) of `shiftAutocorrRho` normalisation at `dCod = ordTwoModPow p (m+1)`. -/
theorem shiftAutocorrRho_ord_eq_one_public {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) (hfn : 0 < haarNormSq f) :
    shiftAutocorrRho p c m (ordTwoModPow p (m + 1) hp_odd) f = 1 := by
  rw [← mellin_shift_autocorr_eq_rho_of_dvd hp hp_odd hc hm hf (ordTwoModPow_one_dvd_succ hp_odd)]
  have hpow : ∀ χ : DirichletCharacter ℂ (p ^ (m + 1)),
      χ (2 : ZMod (p ^ (m + 1))) ^ ordTwoModPow p (m + 1) hp_odd = 1 := fun χ => by
    rw [show (2 : ZMod (p ^ (m + 1))) = (twoUnit p (m + 1) hp_odd : ZMod (p ^ (m + 1))) from rfl,
      ← map_pow, ← Units.val_pow_eq_pow_val]
    change χ ((twoUnit p (m + 1) hp_odd ^ orderOf (twoUnit p (m + 1) hp_odd) : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) = 1
    rw [pow_orderOf_eq_one, Units.val_one, map_one]
  simp_rw [hpow, mul_one, ← Complex.ofReal_sum, ← Finset.sum_div]
  rw [sum_prim_ec_norm_sq_pub hp hc hm hf, div_self hfn.ne', Complex.ofReal_one]

/-- Universal bound `‖shiftAutocorrRho p c m k f‖ ≤ 1` for all `k` with `d₁ ∣ k`. -/
theorem shiftAutocorrRho_norm_le_one {p m k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) (hfn : 0 < haarNormSq f)
    (hk : ordTwoModPow p 1 hp_odd ∣ k) :
    ‖shiftAutocorrRho p c m k f‖ ≤ 1 := by
  rw [← mellin_shift_autocorr_eq_rho_of_dvd hp hp_odd hc hm hf hk]
  calc ‖∑ χ ∈ primChars p (m + 1), (((‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f : ℝ) : ℂ)) *
          χ (2 : ZMod (p ^ (m + 1))) ^ k‖
      ≤ ∑ χ ∈ primChars p (m + 1), ‖mellinFT (ecOp p c m hp hc f) χ‖ ^ 2 / haarNormSq f :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hfn.le),
            norm_pow, show ‖χ (2 : ZMod (p ^ (m + 1)))‖ = 1 by
              rw [show (2 : ZMod (p ^ (m + 1))) = (twoUnit p (m + 1) hp_odd : ZMod (p ^ (m + 1))) from rfl,
                norm_char_unit_eq_one], one_pow, mul_one])
    _ = 1 := by rw [← Finset.sum_div, sum_prim_ec_norm_sq_pub hp hc hm hf, div_self hfn.ne']

/-- **Universal all-`w` `p = 3` level-`1` ratio formula:**
`‖K_3 f‖² / (C_2(3, w) ‖f‖²) = (1 - w^4) / (1 + w^2 + w^4) < 1` for all `3 ∤ c`, `w ∈ (0, 1)`,
and nonzero `f ∈ V_1`. -/
theorem kpOp_three_v1_to_v2_ratio_c2_eq {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {f : (ZMod (3 ^ 1))ˣ → ℂ} (hf : inVM 3 1 f) (hfn : 0 < haarNormSq f) :
    haarNormSq (kpOp 3 c 1 (by decide) (by decide) hc w f) / (cTwoConst 3 w * haarNormSq f) =
      (1 - w ^ 4) / (1 + w ^ 2 + w ^ 4) ∧
    (1 - w ^ 4) / (1 + w ^ 2 + w ^ 4) < 1 := by
  have hd1 : ordTwoModPow 3 1 (by decide) = 2 := by
    have : Fact (1 < 3 ^ 1) := ⟨by decide⟩; exact ordTwoModPow_eq_of_Ioo (by decide) (by decide) (by decide) (by decide)
  have hd2 : ordTwoModPow 3 2 (by decide) = 6 := by
    have : Fact (1 < 3 ^ 2) := ⟨by decide⟩; exact ordTwoModPow_eq_of_Ioo (by decide) (by decide) (by decide) (by decide)
  have hcov := mellin_periodic_covariance_formula (p := 3) (m := 1) (c := c) (by decide) (by decide) hc le_rfl hw0 hw1 hf hfn
  dsimp only at hcov
  have hq : ordTwoModPow 3 2 (by decide) / ordTwoModPow 3 1 (by decide) = 3 := by rw [hd1, hd2]
  have ⟨hr2, hr4⟩ := p3_rho_k2_k4_neg_half hc hf hfn
  have hr6 : (shiftAutocorrRho 3 c 1 6 f).re = 1 := by
    rw [← hd2, shiftAutocorrRho_ord_eq_one_public (by decide) (by decide) hc le_rfl hf hfn, Complex.one_re]
  rw [hq, hd1, hd2] at hcov
  have hsum : ∑ r ∈ Finset.Icc 1 3, w ^ (r * 2) * (shiftAutocorrRho 3 c 1 (r * 2) f).re =
      w ^ 2 * (-(1 / 2)) + w ^ 4 * (-(1 / 2)) + w ^ 6 * 1 := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
    rw [show 1 * 2 = 2 by rfl, show 2 * 2 = 4 by rfl, show 3 * 2 = 6 by rfl, hr2, hr4, hr6]; ring
  rw [hsum] at hcov
  have h1w4w2 : 0 < 1 + w ^ 2 + w ^ 4 := by positivity
  refine ⟨?_, ?_⟩
  · rw [hcov]; field_simp [(by linarith [pow_lt_one₀ hw0.le hw1 (by decide : 6 ≠ 0)] : 1 - w ^ 6 ≠ 0), h1w4w2.ne']; ring
  · rw [div_lt_one h1w4w2]; nlinarith [sq_pos_of_pos hw0, pow_pos hw0 4]

/-- **Universal all-`w` `p = 3` level-`1` squared operator norm formula.** -/
theorem kpOp_three_v1_to_v2_norm_sq_exact {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {f : (ZMod (3 ^ 1))ˣ → ℂ} (hf : inVM 3 1 f) (hfn : 0 < haarNormSq f) :
    haarNormSq (kpOp 3 c 1 (by decide) (by decide) hc w f) =
      3 * (1 - w) ^ 2 * (1 + w ^ 2) / (1 + w ^ 2 + w ^ 4) * haarNormSq f := by
  have hc2_pos : 0 < cTwoConst 3 w := div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hrat := (kpOp_three_v1_to_v2_ratio_c2_eq hc hw0 hw1 hf hfn).1
  rw [div_eq_iff (mul_pos hc2_pos hfn).ne'] at hrat
  rw [hrat]; unfold cTwoConst
  field_simp [(by linarith : 1 + w ≠ 0), (by positivity : 1 + w ^ 2 + w ^ 4 ≠ 0)]; ring

/-- Exact evaluation at `w = 1/2`: both ratios equal `5/7`. -/
theorem kpOp_three_v1_to_v2_at_half_eq_five_sevenths {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {f : (ZMod (3 ^ 1))ˣ → ℂ} (hf : inVM 3 1 f) (hfn : 0 < haarNormSq f) :
    haarNormSq (kpOp 3 c 1 (by decide) (by decide) hc (1 / 2) f) / haarNormSq f = 5 / 7 ∧
    haarNormSq (kpOp 3 c 1 (by decide) (by decide) hc (1 / 2) f) / (cTwoConst 3 (1 / 2) * haarNormSq f) = 5 / 7 := by
  have h1 := kpOp_three_v1_to_v2_norm_sq_exact hc (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hf hfn
  have h2 := (kpOp_three_v1_to_v2_ratio_c2_eq hc (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hf hfn).1
  exact ⟨by rw [h1, mul_div_cancel_right₀ _ hfn.ne']; norm_num, by rw [h2]; norm_num⟩

/-! ## 4. Cauchy-Schwarz Lag-Energy Step Bounds -/

private lemma sum_Icc_w_sq_geom {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) {d k : ℕ} (hd : 0 < d) :
    ∑ r ∈ Finset.Icc 1 k, (w ^ (r * d)) ^ 2 =
      w ^ (2 * d) * (1 - w ^ (2 * k * d)) / (1 - w ^ (2 * d)) := by
  have hrw : ∑ r ∈ Finset.Icc 1 k, (w ^ (r * d)) ^ 2 = w ^ (2 * d) * ∑ j ∈ Finset.range k, (w ^ (2 * d)) ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_nbij (fun r => r - 1)
      (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun r₁ h₁ r₂ h₂ h => by dsimp only at h; have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
      (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by dsimp only; omega⟩)
      (fun r hr => by
        have hr1 := (Finset.mem_Icc.mp hr).1
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; nlinarith [Nat.sub_add_cancel hr1])
  have h1 := pow_lt_one₀ hw0.le hw1 (by omega : 2 * d ≠ 0)
  rw [hrw, geom_sum_eq h1.ne, ← pow_mul, show 2 * d * k = 2 * k * d by ring,
    show (w ^ (2 * k * d) - 1) / (w ^ (2 * d) - 1) = (1 - w ^ (2 * k * d)) / (1 - w ^ (2 * d)) from
      (div_eq_div_iff (by linarith) (by linarith)).mpr (by ring)]; ring

private lemma abs_sum_cs_bound {s : Finset ℕ} (a b : ℕ → ℝ) :
    |∑ r ∈ s, a r * b r| ≤ Real.sqrt (∑ r ∈ s, (a r) ^ 2) * Real.sqrt (∑ r ∈ s, (b r) ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact Finset.sum_mul_sq_le_sq_mul_sq s a b)

/-- **Exact finite-level Cauchy-Schwarz lag-energy step bound** (after separating `r = qCod`). -/
theorem kpOp_lag_energy_cauchy_schwarz_exact_bound {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) (hfn : 0 < haarNormSq f) :
    let d₁ := ordTwoModPow p 1 hp_odd
    let dCod := ordTwoModPow p (m + 1) hp_odd
    let qCod := dCod / d₁
    |haarNormSq (kpOp p c m hp hp_odd hc w f) -
        cTwoConst p w * ((1 + w ^ dCod) / (1 - w ^ dCod)) * haarNormSq f| ≤
      2 * cTwoConst p w * haarNormSq f / (1 - w ^ dCod) *
        Real.sqrt (w ^ (2 * d₁) * (1 - w ^ (2 * (qCod - 1) * d₁)) / (1 - w ^ (2 * d₁))) *
        Real.sqrt (∑ r ∈ Finset.Ico 1 qCod, ‖shiftAutocorrRho p c m (r * d₁) f‖ ^ 2) := by
  intro d₁ dCod qCod
  have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd
  have hdCod_pos : 0 < dCod := ordTwoModPow_pos p (m + 1) hp_odd
  have hqd : qCod * d₁ = dCod := Nat.div_mul_cancel (ordTwoModPow_one_dvd_succ hp_odd)
  have hq_pos : 1 ≤ qCod := Nat.div_pos (Nat.le_of_dvd hdCod_pos (ordTwoModPow_one_dvd_succ hp_odd)) hd1_pos
  have hc2_pos : 0 < cTwoConst p w := div_pos (mul_pos (Nat.cast_pos.mpr hp.pos) (by linarith)) (by linarith)
  have hden_pos : 0 < 1 - w ^ dCod := by linarith [pow_lt_one₀ hw0.le hw1 hdCod_pos.ne']
  have hcov : haarNormSq (kpOp p c m hp hp_odd hc w f) / (cTwoConst p w * haarNormSq f) =
      1 + 2 / (1 - w ^ dCod) *
        ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re :=
    mellin_periodic_covariance_formula hp hp_odd hc hm hw0 hw1 hf hfn
  have hsplit : ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re =
      (∑ r ∈ Finset.Ico 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re) + w ^ dCod := by
    rw [show Finset.Icc 1 qCod = insert qCod (Finset.Ico 1 qCod) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), add_comm, hqd,
      shiftAutocorrRho_ord_eq_one_public hp hp_odd hc hm hf hfn, Complex.one_re, mul_one]
  have hdiff : haarNormSq (kpOp p c m hp hp_odd hc w f) -
        cTwoConst p w * ((1 + w ^ dCod) / (1 - w ^ dCod)) * haarNormSq f =
      2 * cTwoConst p w * haarNormSq f / (1 - w ^ dCod) *
        ∑ r ∈ Finset.Ico 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re := by
    have hmul := congrArg (· * (cTwoConst p w * haarNormSq f)) hcov
    rw [div_mul_cancel₀ _ (mul_pos hc2_pos hfn).ne', hsplit] at hmul
    rw [hmul]; field_simp [hden_pos.ne']; ring
  rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (by positivity) hden_pos.le)]
  have hcs := abs_sum_cs_bound (s := Finset.Ico 1 qCod)
    (fun r => w ^ (r * d₁)) (fun r => (shiftAutocorrRho p c m (r * d₁) f).re)
  rw [show Finset.Ico 1 qCod = Finset.Icc 1 (qCod - 1) by
    ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega,
    sum_Icc_w_sq_geom hw0 hw1 hd1_pos] at hcs
  have hre_le : ∑ r ∈ Finset.Ico 1 qCod, ((shiftAutocorrRho p c m (r * d₁) f).re) ^ 2 ≤
      ∑ r ∈ Finset.Ico 1 qCod, ‖shiftAutocorrRho p c m (r * d₁) f‖ ^ 2 :=
    Finset.sum_le_sum fun r _ =>
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  have hcs' : |∑ r ∈ Finset.Ico 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re| ≤
      Real.sqrt (w ^ (2 * d₁) * (1 - w ^ (2 * (qCod - 1) * d₁)) / (1 - w ^ (2 * d₁))) *
        Real.sqrt (∑ r ∈ Finset.Ico 1 qCod, ‖shiftAutocorrRho p c m (r * d₁) f‖ ^ 2) := by
    rw [show Finset.Icc 1 (qCod - 1) = Finset.Ico 1 qCod by
      ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hre_le) (Real.sqrt_nonneg _))
  calc 2 * cTwoConst p w * haarNormSq f / (1 - w ^ dCod) *
          |∑ r ∈ Finset.Ico 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re|
      ≤ 2 * cTwoConst p w * haarNormSq f / (1 - w ^ dCod) *
          (Real.sqrt (w ^ (2 * d₁) * (1 - w ^ (2 * (qCod - 1) * d₁)) / (1 - w ^ (2 * d₁))) *
            Real.sqrt (∑ r ∈ Finset.Ico 1 qCod, ‖shiftAutocorrRho p c m (r * d₁) f‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs' (div_nonneg (by positivity) hden_pos.le)
    _ = _ := by ring

/-- **Split `(p - 1)`-lag plus tail Cauchy-Schwarz lag-energy step bound** using `|ρ| ≤ 1`. -/
theorem kpOp_lag_energy_cauchy_schwarz_p_minus_one_bound {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    {f : (ZMod (p ^ m))ˣ → ℂ} (hf : inVM p m f) (hfn : 0 < haarNormSq f) :
    let d₁ := ordTwoModPow p 1 hp_odd
    let dCod := ordTwoModPow p (m + 1) hp_odd
    let qCod := dCod / d₁
    let k₀ := min (p - 1) qCod
    |haarNormSq (kpOp p c m hp hp_odd hc w f) - cTwoConst p w * haarNormSq f| ≤
      2 * cTwoConst p w * haarNormSq f / (1 - w ^ dCod) *
        (Real.sqrt (w ^ (2 * d₁) * (1 - w ^ (2 * k₀ * d₁)) / (1 - w ^ (2 * d₁))) *
          Real.sqrt (∑ r ∈ Finset.Icc 1 k₀, ‖shiftAutocorrRho p c m (r * d₁) f‖ ^ 2) +
          w ^ (p * d₁) / (1 - w ^ d₁)) := by
  intro d₁ dCod qCod k₀
  have hd1_pos : 0 < d₁ := ordTwoModPow_pos p 1 hp_odd
  have hdCod_pos : 0 < dCod := ordTwoModPow_pos p (m + 1) hp_odd
  have hc2_pos : 0 < cTwoConst p w := div_pos (mul_pos (Nat.cast_pos.mpr hp.pos) (by linarith)) (by linarith)
  have hden_pos : 0 < 1 - w ^ dCod := by linarith [pow_lt_one₀ hw0.le hw1 hdCod_pos.ne']
  have hwd1_lt1 : w ^ d₁ < 1 := pow_lt_one₀ hw0.le hw1 hd1_pos.ne'
  have hcov : haarNormSq (kpOp p c m hp hp_odd hc w f) / (cTwoConst p w * haarNormSq f) =
      1 + 2 / (1 - w ^ dCod) *
        ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re :=
    mellin_periodic_covariance_formula hp hp_odd hc hm hw0 hw1 hf hfn
  have hdiff : haarNormSq (kpOp p c m hp hp_odd hc w f) - cTwoConst p w * haarNormSq f =
      2 * cTwoConst p w * haarNormSq f / (1 - w ^ dCod) *
        ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re := by
    have hmul := congrArg (· * (cTwoConst p w * haarNormSq f)) hcov
    rw [div_mul_cancel₀ _ (mul_pos hc2_pos hfn).ne'] at hmul
    rw [hmul]; field_simp [hden_pos.ne']; ring
  have hk0_le : k₀ ≤ qCod := Nat.min_le_right _ _
  have hpart : Finset.Icc 1 qCod = Finset.Icc 1 k₀ ∪ Finset.Icc (k₀ + 1) qCod := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 k₀) (Finset.Icc (k₀ + 1) qCod) :=
    Finset.disjoint_left.mpr fun r h1 h2 => by
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  have hhead : |∑ r ∈ Finset.Icc 1 k₀, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re| ≤
      Real.sqrt (w ^ (2 * d₁) * (1 - w ^ (2 * k₀ * d₁)) / (1 - w ^ (2 * d₁))) *
        Real.sqrt (∑ r ∈ Finset.Icc 1 k₀, ‖shiftAutocorrRho p c m (r * d₁) f‖ ^ 2) := by
    have hcs := abs_sum_cs_bound (s := Finset.Icc 1 k₀)
      (fun r => w ^ (r * d₁)) (fun r => (shiftAutocorrRho p c m (r * d₁) f).re)
    rw [sum_Icc_w_sq_geom hw0 hw1 hd1_pos] at hcs
    have hre_le : ∑ r ∈ Finset.Icc 1 k₀, ((shiftAutocorrRho p c m (r * d₁) f).re) ^ 2 ≤
        ∑ r ∈ Finset.Icc 1 k₀, ‖shiftAutocorrRho p c m (r * d₁) f‖ ^ 2 :=
      Finset.sum_le_sum fun r _ =>
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hre_le) (Real.sqrt_nonneg _))
  have htail : |∑ r ∈ Finset.Icc (k₀ + 1) qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re| ≤
      w ^ (p * d₁) / (1 - w ^ d₁) := by
    by_cases hle : qCod ≤ p - 1
    · have hk0_eq : k₀ = qCod := Nat.min_eq_right hle
      have hemp : Finset.Icc (k₀ + 1) qCod = ∅ := by
        ext r; simp only [Finset.mem_Icc, Finset.notMem_empty]; constructor <;> intro h <;> [omega; exact h.elim]
      rw [hemp, Finset.sum_empty, abs_zero]; exact div_nonneg (pow_nonneg hw0.le _) (by linarith)
    · have hk0_eq : k₀ + 1 = p := by
        have := Nat.min_eq_left (by omega : p - 1 ≤ qCod); have := hp.one_lt; omega
      calc |∑ r ∈ Finset.Icc (k₀ + 1) qCod, w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re|
          ≤ ∑ r ∈ Finset.Icc (k₀ + 1) qCod, |w ^ (r * d₁) * (shiftAutocorrRho p c m (r * d₁) f).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Icc p qCod, w ^ (r * d₁) := by
            rw [hk0_eq]; refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hw0.le _)]
            exact mul_le_of_le_one_right (pow_nonneg hw0.le _)
              ((Complex.abs_re_le_norm _).trans (shiftAutocorrRho_norm_le_one hp hp_odd hc hm hf hfn (dvd_mul_left d₁ r)))
        _ = w ^ (p * d₁) * ∑ j ∈ Finset.range (qCod - p + 1), (w ^ d₁) ^ j := by
            rw [Finset.mul_sum]; refine Finset.sum_nbij (fun r => r - p)
              (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
              (fun r₁ h₁ r₂ h₂ h => by dsimp only at h; have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
              (fun j hj => ⟨p + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by dsimp only; omega⟩)
              (fun r hr => by rw [← pow_mul, ← pow_add]; congr 1; nlinarith [Nat.sub_add_cancel (Finset.mem_Icc.mp hr).1])
        _ = w ^ (p * d₁) * ((1 - (w ^ d₁) ^ (qCod - p + 1)) / (1 - w ^ d₁)) := by
            rw [geom_sum_eq hwd1_lt1.ne]; congr 1
            exact (div_eq_div_iff (by linarith) (by linarith)).mpr (by ring)
        _ ≤ w ^ (p * d₁) / (1 - w ^ d₁) := by
            rw [show w ^ (p * d₁) / (1 - w ^ d₁) = w ^ (p * d₁) * (1 / (1 - w ^ d₁)) by ring]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by linarith [pow_nonneg (pow_nonneg hw0.le d₁) (qCod - p + 1)]) (by linarith))
              (pow_nonneg hw0.le _)
  rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (by positivity) hden_pos.le), hpart, Finset.sum_union hdisj]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hhead htail))
    (div_nonneg (by positivity) hden_pos.le)

end

end CollatzAnalytic.PostAmenableFullSpaceAndLagEnergyBase

/- APAF Bioinformatics | PostAmenableFullSpaceAndLagEnergyBase.lean | Approved | 2026-12-29 -/
