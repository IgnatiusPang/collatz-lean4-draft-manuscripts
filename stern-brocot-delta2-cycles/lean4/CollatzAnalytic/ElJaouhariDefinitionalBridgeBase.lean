/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
import CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# El Jaouhari `SyracuseReport.density` to `statSyracuseDensity` Definitional Bridge

Standalone, zero-axiom Lean 4 (`v4.36.0`) definitional-equivalence bridge comparing the finite
`3`-adic Syracuse density `SyracuseReport.density` from Naoufal El Jaouhari's external Lean 4
repository (`neljaouh/uniform-syracuse-atoms-lean`, commit
`e4a195f873a991bb69333ea0dfde566ebce0efdf`, `doi:10.5281/zenodo.23377671`,
`doi:10.5281/zenodo.24143728`, independently kernel-audited in
`ELJAOUHARI_KERNEL_AUDIT_20261229.json` with zero `sorryAx` and zero custom axioms) directly
against both our canonical `SB #662` (`KrasikovBellmanMartingaleQuotientBase.statSyracuseDensity`)
and standalone `SB #731` (`OddPrimeLqCollisionTrichotomyBase.statSyracuseDensity`) definitions.

## Scope & Attribution Boundaries
- **`collatz_conjecture_closed = false`; `wall3_q1_closed_ours = false`.**
- This module does **not** re-prove El Jaouhari's `MainTheoremA` locally (`~2,330` `.lean` files
  on Lean `v4.30.0-rc2`). Instead, it machine-checks two things with zero custom axioms:
  1. **Unconditional Definitional Equivalence (`eljaouhari_density_eq_statSyracuseDensity`):**
     For every `k ≥ 1`, every `c : ℤ` with `3 ∤ c`, and every `r ∈ coprimeModP 3 k`,
     `statSyracuseDensity 3 c 1 (k - 1) r = ejDensity k ((c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k)))`
     (matching both `KrasikovBellmanMartingaleQuotientBase` and
     `OddPrimeLqCollisionTrichotomyBase`), together with exact `c = 5, k = 2` twist-orientation
     separation against `c * r`, `-r`, and `r`.
  2. **Conditional Transfer (`eljaouhari_mainTheoremA_implies_feketeKrasikovFloor_eq_one`):**
     Explicitly taking El Jaouhari's externally verified uniform atom floor (`ejUniformAtomFloor`)
     as a hypothesis, derives `feketeKrasikovFloor 3 1 = 1` cleanly inside our library.
- Note on Lean `v4.36.0` Mathlib adaptation: in El Jaouhari's `v4.30.0-rc2` `SyracuseLaw.lean`,
  `letterLaw : PMF ℕ+` is defined by mapping `ProbabilityTheory.geometricPMF (p := 1/2)` along
  `a ↦ a + 1`, giving `(letterLaw a) = (2 : ℝ≥0∞)⁻¹ ^ (a : ℕ)`. Because `geometricPMF` was replaced
  by `geometricMeasure` in Mathlib `v4.36.0`, `ejLetterLaw` directly constructs the identical
  `PMF ℕ+` with weights `(2 : ℝ≥0∞)⁻¹ ^ (a : ℕ)`. `ejAffineStep`, `ejSyracuseLaw`, and
  `ejDensity` mirror `SyracuseLaw.lean` verbatim.
-/

namespace CollatzAnalytic.ElJaouhariDefinitionalBridgeBase

noncomputable section

open scoped BigOperators Classical ENNReal
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovStationaryMartingaleBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase

/-! ## 1. Verbatim Mirror of El Jaouhari's `SyracuseLaw.lean` Definitions -/

private lemma inv_two_ne_top : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (by norm_num)

private lemma inv_two_ne_zero : (2 : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.mpr (by norm_num)

/-- Equivalence `ℕ ≃ ℕ+` sending `n ↦ n + 1` and `a ↦ a - 1`. -/
def natPNatEquiv : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun a := (a : ℕ) - 1
  left_inv n := by simp
  right_inv a := Subtype.ext (Nat.sub_add_cancel a.pos)

/-- Geometric letter law on `ℕ+` assigning probability `2^(-a)` to each `a : ℕ+`, identical to
El Jaouhari's `SyracuseReport.letterLaw` (`SyracuseLaw.lean`, `doi:10.5281/zenodo.23377671`). -/
def ejLetterLaw : PMF ℕ+ :=
  ⟨fun a => (2 : ℝ≥0∞)⁻¹ ^ (a : ℕ), by
    have htsum : ∑' a : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (a : ℕ) = 1 := by
      rw [← natPNatEquiv.tsum_eq]
      change ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = 1
      simp_rw [pow_succ']
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.sub_eq_of_eq_add inv_two_ne_top]
        simpa [two_mul] using (ENNReal.inv_two_add_inv_two).symm
      rw [hsub, ENNReal.mul_inv_cancel inv_two_ne_zero inv_two_ne_top]
    exact htsum ▸ CompleteLattice.summable.hasSum⟩

/-- Exact affine Syracuse step `a, z ↦ (2^a)⁻¹ * (3 * z.val + 1)` on `ZMod (3 ^ (n + 1))`,
verbatim from El Jaouhari's `SyracuseReport.affineStep`. -/
def ejAffineStep (n : ℕ) (a : ℕ+) (z : ZMod (3 ^ n)) : ZMod (3 ^ (n + 1)) :=
  ((2 : ZMod (3 ^ (n + 1))) ^ (a : ℕ))⁻¹ * (3 * (z.val : ZMod (3 ^ (n + 1))) + 1)

/-- Finite Syracuse residue law on `ZMod (3 ^ n)`, verbatim from El Jaouhari's
`SyracuseReport.syracuseLaw`. -/
def ejSyracuseLaw : (n : ℕ) → PMF (ZMod (3 ^ n))
  | 0 => PMF.pure 0
  | n + 1 => ejLetterLaw.bind (fun a => (ejSyracuseLaw n).map (ejAffineStep n a))

/-- Haar-normalised finite Syracuse density `(2/3) * 3^n * P(syracuseLaw n = r)`, verbatim from
El Jaouhari's `SyracuseReport.density`. -/
def ejDensity (n : ℕ) (r : ZMod (3 ^ n)) : ℝ :=
  (2 / 3 : ℝ) * (3 : ℝ) ^ n * (ejSyracuseLaw n r).toReal

/-- External `MainTheoremA` contract (`doi:10.5281/zenodo.23377671`): existence of a uniform
positive floor on `ejDensity n r` over all `n ≥ 1` and all unit residues `r ∈ coprimeModP 3 n`. -/
def ejUniformAtomFloor : Prop :=
  ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ n : ℕ, 1 ≤ n → ∀ r ∈ coprimeModP 3 n,
    ℓ ≤ ejDensity n (r : ZMod (3 ^ n))

lemma ejLetterLaw_toReal (a : ℕ+) : (ejLetterLaw a).toReal = 1 / (2 : ℝ) ^ (a : ℕ) := by
  change ((2 : ℝ≥0∞)⁻¹ ^ (a : ℕ)).toReal = 1 / (2 : ℝ) ^ (a : ℕ)
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow, one_div]

/-! ## 2. Modular Units, Euler Periodicity, & Exact `oddChildModP` Identification -/

private lemma coprime_two_three_pow (k : ℕ) : Nat.Coprime 2 (3 ^ k) :=
  (by decide : Nat.Coprime 2 3).pow_right k

private lemma isUnit_two_zmod_three_pow (k : ℕ) : IsUnit (2 : ZMod (3 ^ k)) := by
  have h := (ZMod.isUnit_iff_coprime 2 (3 ^ k)).mpr (coprime_two_three_pow k)
  simpa only [Nat.cast_ofNat] using h

private lemma two_pow_mul_inv_zmod_three_pow (k m : ℕ) :
    (2 : ZMod (3 ^ k)) ^ m * ((2 : ZMod (3 ^ k)) ^ m)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ ((isUnit_two_zmod_three_pow k).pow m)

private lemma two_pow_totient_zmod_three_pow (k : ℕ) :
    (2 : ZMod (3 ^ k)) ^ Nat.totient (3 ^ k) = 1 := by
  have hu := isUnit_two_zmod_three_pow k
  have h := congrArg Units.val (ZMod.pow_totient hu.unit)
  simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] using h

lemma ejAffineStep_scaled (n : ℕ) (a : ℕ+) (z : ZMod (3 ^ n)) :
    (2 : ZMod (3 ^ (n + 1))) ^ (a : ℕ) * ejAffineStep n a z =
      3 * (z.val : ZMod (3 ^ (n + 1))) + 1 := by
  unfold ejAffineStep
  rw [← mul_assoc, two_pow_mul_inv_zmod_three_pow, one_mul]

lemma ejAffineStep_periodic (n q j : ℕ) (z : ZMod (3 ^ n)) :
    ejAffineStep n ⟨q * Nat.totient (3 ^ (n + 1)) + j + 1, Nat.succ_pos _⟩ z =
      ejAffineStep n ⟨j + 1, Nat.succ_pos j⟩ z := by
  unfold ejAffineStep
  have hexp : q * Nat.totient (3 ^ (n + 1)) + j + 1 =
      Nat.totient (3 ^ (n + 1)) * q + (j + 1) := by
    rw [mul_comm, add_assoc]
  have hpow : (2 : ZMod (3 ^ (n + 1))) ^ (q * Nat.totient (3 ^ (n + 1)) + j + 1) =
      (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) := by
    rw [hexp, pow_add (2 : ZMod (3 ^ (n + 1))), pow_mul, two_pow_totient_zmod_three_pow,
      one_pow, one_mul]
  simp only [PNat.mk_coe, hpow]

lemma ejAffineStep_val_mod_three_ne_zero (n : ℕ) (a : ℕ+) (z : ZMod (3 ^ n)) :
    (ejAffineStep n a z).val % 3 ≠ 0 := by
  intro hmod
  have hdvd3 : 3 ∣ 3 ^ (n + 1) := dvd_pow_self 3 (Nat.succ_ne_zero n)
  let f : ZMod (3 ^ (n + 1)) →+* ZMod 3 := ZMod.castHom hdvd3 (ZMod 3)
  have hval0 : f (ejAffineStep n a z) = 0 := by
    have hcast : ((ejAffineStep n a z).val : ZMod (3 ^ (n + 1))) = ejAffineStep n a z :=
      ZMod.natCast_zmod_val _
    rw [← hcast, map_natCast, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hmod
  have hsc := congrArg f (ejAffineStep_scaled n a z)
  simp only [map_mul, map_pow, map_add, map_ofNat, map_one, hval0, mul_zero] at hsc
  have h30 : (3 : ZMod 3) = 0 := by decide
  rw [h30, zero_mul, zero_add] at hsc
  exact (by decide : (0 : ZMod 3) ≠ 1) hsc

lemma ejSyracuseLaw_eq_zero_of_mod_three_zero (n : ℕ) (r : ZMod (3 ^ (n + 1)))
    (hr : r.val % 3 = 0) : ejSyracuseLaw (n + 1) r = 0 := by
  simp only [ejSyracuseLaw, PMF.bind_apply, PMF.map_apply]
  refine tsum_eq_zero_iff.mpr fun a => mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun z => ?_)
  split_ifs with h
  · exact (ejAffineStep_val_mod_three_ne_zero n a z (h ▸ hr)).elim
  · rfl

lemma ejAffineStep_eq_iff_oddChildModP (n j : ℕ) {r₀ r : ℕ}
    (hr₀ : r₀ < 3 ^ n) (hr : r < 3 ^ (n + 1)) :
    ejAffineStep n ⟨j + 1, Nat.succ_pos j⟩ (r₀ : ZMod (3 ^ n)) = (r : ZMod (3 ^ (n + 1))) ↔
      oddChildModP 3 1 (n + 1) r₀ = mul2PowP 3 (n + 1) j r := by
  have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have : NeZero (3 ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by decide)⟩
  have hval_r₀ : ((r₀ : ZMod (3 ^ n)).val) = r₀ := ZMod.val_natCast_of_lt hr₀
  have hodd_lt : oddChildModP 3 1 (n + 1) r₀ < 3 ^ (n + 1) := by
    have hpos : (0 : ℤ) < ((3 ^ (n + 1) : ℕ) : ℤ) := by positivity
    unfold oddChildModP
    have h1 := Int.emod_lt_of_pos
      (((3 : ℤ) * (r₀ : ℤ) + 1) * (((3 ^ (n + 1) + 1) / 2 : ℕ) : ℤ)) hpos
    have h2 := Int.emod_nonneg
      (((3 : ℤ) * (r₀ : ℤ) + 1) * (((3 ^ (n + 1) + 1) / 2 : ℕ) : ℤ)) hpos.ne'
    omega
  have hmul_lt : mul2PowP 3 (n + 1) j r < 3 ^ (n + 1) :=
    Nat.mod_lt _ (pow_pos (by decide : 0 < 3) (n + 1))
  have h2_odd : (2 : ZMod (3 ^ (n + 1))) * (oddChildModP 3 1 (n + 1) r₀ : ZMod (3 ^ (n + 1))) =
      3 * (r₀ : ZMod (3 ^ (n + 1))) + 1 := by
    have hmod := OddPrimeLqCollisionTrichotomyBase.two_mul_oddChildModP_modEq
      (p := 3) (k := n + 1) (r₀ := r₀) (c := 1) Nat.prime_three (by decide)
    have hz : (((2 : ℤ) * (oddChildModP 3 1 (n + 1) r₀ : ℤ) : ℤ) : ZMod (3 ^ (n + 1))) =
        (((3 : ℤ) * (r₀ : ℤ) + 1 : ℤ) : ZMod (3 ^ (n + 1))) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one, Int.cast_natCast] using hz
  have h2_mul : (2 : ZMod (3 ^ (n + 1))) * (mul2PowP 3 (n + 1) j r : ZMod (3 ^ (n + 1))) =
      (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * (r : ZMod (3 ^ (n + 1))) := by
    unfold mul2PowP
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_succ']
  have hunit2 := isUnit_two_zmod_three_pow (n + 1)
  have hunit2pow : IsUnit ((2 : ZMod (3 ^ (n + 1))) ^ (j + 1)) := hunit2.pow (j + 1)
  have hsc_step : (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) *
      ejAffineStep n ⟨j + 1, Nat.succ_pos j⟩ (r₀ : ZMod (3 ^ n)) =
      3 * (r₀ : ZMod (3 ^ (n + 1))) + 1 := by
    simpa only [PNat.mk_coe, hval_r₀] using
      ejAffineStep_scaled n ⟨j + 1, Nat.succ_pos j⟩ (r₀ : ZMod (3 ^ n))
  constructor
  · intro h
    have hsc := congrArg (fun x => (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * x) h
    rw [hsc_step, ← h2_odd, ← h2_mul] at hsc
    have hz : (oddChildModP 3 1 (n + 1) r₀ : ZMod (3 ^ (n + 1))) =
        (mul2PowP 3 (n + 1) j r : ZMod (3 ^ (n + 1))) := hunit2.mul_left_cancel hsc
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast_of_lt hodd_lt, ZMod.val_natCast_of_lt hmul_lt] at hv
  · intro h
    have hsc : (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) *
        ejAffineStep n ⟨j + 1, Nat.succ_pos j⟩ (r₀ : ZMod (3 ^ n)) =
        (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * (r : ZMod (3 ^ (n + 1))) := by
      rw [hsc_step, ← h2_odd, h, h2_mul]
    exact hunit2pow.mul_left_cancel hsc

/-! ## 3. Exact Finite-Period Unrolling of `ejSyracuseLaw` & `ejDensity` -/

/-- Exact residue-quotient equivalence `Fin D × ℕ ≃ ℕ+` for any `D ≥ 1`. -/
def remDivPNatEquiv (D : ℕ) (hD : 0 < D) : Fin D × ℕ ≃ ℕ+ where
  toFun p := ⟨p.2 * D + p.1.1 + 1, Nat.succ_pos _⟩
  invFun a := (⟨((a : ℕ) - 1) % D, Nat.mod_lt _ hD⟩, ((a : ℕ) - 1) / D)
  left_inv p := by
    ext
    · dsimp
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.2]
    · dsimp
      rw [Nat.mul_comm p.2 D, Nat.mul_add_div hD, Nat.div_eq_of_lt p.1.2, add_zero]
  right_inv a := Subtype.ext (by
    change ((a : ℕ) - 1) / D * D + ((a : ℕ) - 1) % D + 1 = (a : ℕ)
    rw [Nat.mul_comm, Nat.div_add_mod, Nat.sub_add_cancel a.pos])

private lemma ennreal_tsum_geom_stride (D j : ℕ) :
    (∑' q : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (q * D + j + 1)) =
      (1 - (2 : ℝ≥0∞)⁻¹ ^ D)⁻¹ * ((2 : ℝ≥0∞)⁻¹ ^ j * (2 : ℝ≥0∞)⁻¹) := by
  have hrew : ∀ q : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (q * D + j + 1) =
      ((2 : ℝ≥0∞)⁻¹ ^ j * (2 : ℝ≥0∞)⁻¹) * ((2 : ℝ≥0∞)⁻¹ ^ D) ^ q := fun q => by
    rw [show q * D + j + 1 = (j + 1) + D * q by ring, pow_add, pow_mul, pow_succ]
  simp_rw [hrew]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_comm]

private lemma toReal_ennreal_inv_one_sub_two_pow (D : ℕ) (hD : 0 < D) :
    ((1 - (2 : ℝ≥0∞)⁻¹ ^ D)⁻¹).toReal = (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ)))⁻¹ := by
  have hpow_lt : (2 : ℝ≥0∞)⁻¹ ^ D < 1 := by
    have h1 : (2 : ℝ≥0∞)⁻¹ < 1 := by
      rw [ENNReal.inv_lt_one]
      norm_num
    calc (2 : ℝ≥0∞)⁻¹ ^ D ≤ (2 : ℝ≥0∞)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one bot_le h1.le hD
      _ = (2 : ℝ≥0∞)⁻¹ := pow_one _
      _ < 1 := h1
  rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hpow_lt.le ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  congr 2
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]

lemma ejSyracuseLaw_succ_toReal (n : ℕ) (r : ZMod (3 ^ (n + 1))) :
    (ejSyracuseLaw (n + 1) r).toReal =
      (1 - (2 : ℝ) ^ (-((Nat.totient (3 ^ (n + 1)) : ℕ) : ℝ)))⁻¹ *
        ∑ j ∈ Finset.range (Nat.totient (3 ^ (n + 1))),
          (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * (1 / 2 : ℝ) *
            ∑ z : ZMod (3 ^ n),
              if ejAffineStep n ⟨j + 1, Nat.succ_pos j⟩ z = r
                then (ejSyracuseLaw n z).toReal else 0 := by
  set D := Nat.totient (3 ^ (n + 1))
  have hD : 0 < D := Nat.totient_pos.mpr (pow_pos (by decide : 0 < 3) (n + 1))
  have hlaw : ejSyracuseLaw (n + 1) r =
      (1 - (2 : ℝ≥0∞)⁻¹ ^ D)⁻¹ *
        ∑ j : Fin D, ((2 : ℝ≥0∞)⁻¹ ^ j.1 * (2 : ℝ≥0∞)⁻¹) *
          ∑ z : ZMod (3 ^ n),
            if ejAffineStep n ⟨j.1 + 1, Nat.succ_pos j.1⟩ z = r
              then ejSyracuseLaw n z else 0 := by
    simp only [ejSyracuseLaw, PMF.bind_apply, PMF.map_apply]
    rw [← (remDivPNatEquiv D hD).tsum_eq, tsum_prod', tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (tsum_congr (f := fun b : ℕ =>
      ejLetterLaw (remDivPNatEquiv D hD (j, b)) *
        ∑' z : ZMod (3 ^ n),
          @ite ℝ≥0∞ (r = ejAffineStep n (remDivPNatEquiv D hD (j, b)) z)
            (Classical.propDecidable _) (ejSyracuseLaw n z) 0)
      (g := fun q : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (q * D + j.1 + 1)) *
        ∑ z : ZMod (3 ^ n),
          if ejAffineStep n ⟨j.1 + 1, Nat.succ_pos j.1⟩ z = r
            then ejSyracuseLaw n z else 0) fun q => ?_).trans ?_
    · rw [tsum_fintype]
      change ((2 : ℝ≥0∞)⁻¹ ^ (q * D + j.1 + 1)) * _ = _
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      have hp := ejAffineStep_periodic n q j.1 z
      change (@ite ℝ≥0∞ (r = ejAffineStep n ⟨q * D + j.1 + 1, _⟩ z)
        (Classical.propDecidable _) (ejSyracuseLaw n z) 0) = _
      split_ifs with h1 h2 h3
      · rfl
      · exact (h2 (hp.symm.trans h1.symm)).elim
      · exact (h1 (by rw [hp, h3])).elim
      · rfl
    · rw [ENNReal.tsum_mul_right, ennreal_tsum_geom_stride D j.1, mul_assoc]
  rw [hlaw, ENNReal.toReal_mul, toReal_ennreal_inv_one_sub_two_pow D hD]
  congr 1
  have hfin_ne_top : ∀ j : Fin D,
      ((2 : ℝ≥0∞)⁻¹ ^ j.1 * (2 : ℝ≥0∞)⁻¹) *
        (∑ z : ZMod (3 ^ n),
          if ejAffineStep n ⟨j.1 + 1, Nat.succ_pos j.1⟩ z = r
            then ejSyracuseLaw n z else 0) ≠ ⊤ := fun j => by
    refine ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top inv_two_ne_top) inv_two_ne_top) ?_
    exact ENNReal.sum_ne_top.mpr fun z _ => by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top
  rw [ENNReal.toReal_sum (fun j _ => hfin_ne_top j)]
  have hterm : ∀ j : ℕ,
      (((2 : ℝ≥0∞)⁻¹ ^ j * (2 : ℝ≥0∞)⁻¹) *
        (∑ z : ZMod (3 ^ n),
          if ejAffineStep n ⟨j + 1, Nat.succ_pos j⟩ z = r
            then ejSyracuseLaw n z else 0)).toReal =
      (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * (1 / 2 : ℝ) *
        ∑ z : ZMod (3 ^ n),
          if ejAffineStep n ⟨j + 1, Nat.succ_pos j⟩ z = r
            then (ejSyracuseLaw n z).toReal else 0 := fun j => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_sum (fun z _ => by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
    have hpow : ((2 : ℝ)⁻¹) ^ j = (2 : ℝ) ^ (-((j : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
    rw [hpow, one_div]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  simp_rw [hterm]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * (1 / 2 : ℝ) *
      ∑ z : ZMod (3 ^ n),
        if ejAffineStep n ⟨j + 1, Nat.succ_pos j⟩ z = r
          then (ejSyracuseLaw n z).toReal else 0) D

lemma ejDensity_one_eval :
    ejDensity 1 (1 : ZMod 3) = 2 / 3 ∧ ejDensity 1 (2 : ZMod 3) = 4 / 3 := by
  have hD : Nat.totient (3 ^ 1) = 2 := by decide
  have hlaw1 : ∀ r : ZMod 3, (ejSyracuseLaw 1 r).toReal =
      (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ *
        ∑ j ∈ Finset.range 2, (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * (1 / 2 : ℝ) *
          (if ejAffineStep 0 ⟨j + 1, Nat.succ_pos j⟩ (0 : ZMod 1) = r then 1 else 0) := fun r => by
    have h := ejSyracuseLaw_succ_toReal 0 r
    rw [hD] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hz : (Finset.univ : Finset (ZMod 1)) = {0} := by decide
    rw [hz, Finset.sum_singleton]
    have h0 : (ejSyracuseLaw 0 (0 : ZMod 1)).toReal = 1 := by
      simp [ejSyracuseLaw]
    rw [h0]
  have hunit2 := isUnit_two_zmod_three_pow 1
  have hstep0 : ejAffineStep 0 ⟨1, by decide⟩ (0 : ZMod 1) = (2 : ZMod 3) := by
    have hsc := ejAffineStep_scaled 0 ⟨1, by decide⟩ (0 : ZMod 1)
    have hgoal : (2 : ZMod 3) * ejAffineStep 0 ⟨1, by decide⟩ (0 : ZMod 1) =
        (2 : ZMod 3) * (2 : ZMod 3) := by
      simpa only [PNat.mk_coe, pow_one, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add] using
        hsc.trans (by decide : (1 : ZMod 3) = 2 * 2)
    exact hunit2.mul_left_cancel hgoal
  have hstep1 : ejAffineStep 0 ⟨2, by decide⟩ (0 : ZMod 1) = (1 : ZMod 3) := by
    have hsc := ejAffineStep_scaled 0 ⟨2, by decide⟩ (0 : ZMod 1)
    have hgoal : (2 : ZMod 3) ^ 2 * ejAffineStep 0 ⟨2, by decide⟩ (0 : ZMod 1) =
        (2 : ZMod 3) ^ 2 * (1 : ZMod 3) := by
      simpa only [PNat.mk_coe, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add] using
        hsc.trans (by decide : (1 : ZMod 3) = 2 ^ 2 * 1)
    exact (hunit2.pow 2).mul_left_cancel hgoal
  constructor
  · unfold ejDensity
    rw [hlaw1 1, Finset.sum_range_succ, Finset.sum_range_one, hstep0, hstep1]
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp only [h21, ↓reduceIte, CharP.cast_eq_zero, neg_zero, Real.rpow_zero, Nat.cast_one,
      Real.rpow_neg_one]
    norm_num
  · unfold ejDensity
    rw [hlaw1 2, Finset.sum_range_succ, Finset.sum_range_one, hstep0, hstep1]
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    simp only [h12, ↓reduceIte, CharP.cast_eq_zero, neg_zero, Real.rpow_zero, Nat.cast_one,
      Real.rpow_neg_one]
    norm_num

lemma ejDensity_succ_eq_klCycleSum (M r : ℕ) (hr : r < 3 ^ (M + 2)) :
    ejDensity (M + 2) (r : ZMod (3 ^ (M + 2))) =
      klCycleSum 3 1 (M + 2) 1
        (fun r₀ => ejDensity (M + 1) (r₀ : ZMod (3 ^ (M + 1)))) r := by
  have : NeZero (3 ^ (M + 1)) := ⟨pow_ne_zero (M + 1) (by decide)⟩
  unfold ejDensity klCycleSum dualCP
  rw [ejSyracuseLaw_succ_toReal (M + 1) (r : ZMod (3 ^ (M + 2)))]
  simp only [mul_one, Real.rpow_one]
  set D := Nat.totient (3 ^ (M + 2))
  have hpush : (2 / 3 : ℝ) * (3 : ℝ) ^ (M + 2) *
      ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ)))⁻¹ *
        ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * (1 / 2 : ℝ) *
          ∑ z : ZMod (3 ^ (M + 1)),
            if ejAffineStep (M + 1) ⟨j + 1, Nat.succ_pos j⟩ z = (r : ZMod (3 ^ (M + 2)))
              then (ejSyracuseLaw (M + 1) z).toReal else 0) =
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ)))⁻¹ *
        ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * ((3 : ℝ) / 2) *
          ∑ z : ZMod (3 ^ (M + 1)),
            if ejAffineStep (M + 1) ⟨j + 1, Nat.succ_pos j⟩ z = (r : ZMod (3 ^ (M + 2)))
              then (2 / 3 : ℝ) * (3 : ℝ) ^ (M + 1) * (ejSyracuseLaw (M + 1) z).toReal else 0 := by
    rw [mul_left_comm ((2 / 3 : ℝ) * (3 : ℝ) ^ (M + 2)), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (2 / 3 : ℝ) * (3 : ℝ) ^ (M + 2) *
          ((2 : ℝ) ^ (-((j : ℕ) : ℝ)) * (1 / 2 : ℝ) *
            ∑ z : ZMod (3 ^ (M + 1)),
              if ejAffineStep (M + 1) ⟨j + 1, Nat.succ_pos j⟩ z = (r : ZMod (3 ^ (M + 2)))
                then (ejSyracuseLaw (M + 1) z).toReal else 0) =
        (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * ((3 : ℝ) / 2) *
          (((2 / 3 : ℝ) * (3 : ℝ) ^ (M + 1)) *
            ∑ z : ZMod (3 ^ (M + 1)),
              if ejAffineStep (M + 1) ⟨j + 1, Nat.succ_pos j⟩ z = (r : ZMod (3 ^ (M + 2)))
                then (ejSyracuseLaw (M + 1) z).toReal else 0) by
      rw [pow_succ]; ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  rw [hpush]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hsum_z :
      (∑ z : ZMod (3 ^ (M + 1)),
        if ejAffineStep (M + 1) ⟨j + 1, Nat.succ_pos j⟩ z = (r : ZMod (3 ^ (M + 2)))
          then (2 / 3 : ℝ) * (3 : ℝ) ^ (M + 1) * (ejSyracuseLaw (M + 1) z).toReal else 0) =
      ∑ r₀ ∈ Finset.range (3 ^ (M + 1)),
        if ejAffineStep (M + 1) ⟨j + 1, Nat.succ_pos j⟩ (r₀ : ZMod (3 ^ (M + 1))) =
            (r : ZMod (3 ^ (M + 2)))
          then (2 / 3 : ℝ) * (3 : ℝ) ^ (M + 1) *
            (ejSyracuseLaw (M + 1) (r₀ : ZMod (3 ^ (M + 1)))).toReal else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    let e : Fin (3 ^ (M + 1)) ≃ ZMod (3 ^ (M + 1)) :=
      { toFun := fun i => (i.1 : ZMod (3 ^ (M + 1)))
        invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.2)
        right_inv := fun z => ZMod.natCast_zmod_val z }
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  rw [hsum_z]
  unfold coprimeModP
  rw [show M + 2 - 1 = M + 1 by omega, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
  have hr₀_lt : r₀ < 3 ^ (M + 1) := Finset.mem_range.mp hr₀
  simp only [ejAffineStep_eq_iff_oddChildModP (M + 1) j hr₀_lt hr]
  by_cases hmod : r₀ % 3 = 0
  · have hzero : ejSyracuseLaw (M + 1) (r₀ : ZMod (3 ^ (M + 1))) = 0 := by
      refine ejSyracuseLaw_eq_zero_of_mod_three_zero M _ ?_
      rwa [ZMod.val_natCast_of_lt hr₀_lt]
    simp [hmod, hzero]
  · simp [hmod]

/-! ## 4. Base Seed Evaluation & Exact `c = 1` Induction -/

lemma kirchhoffLamP_three_one : kirchhoffLamP 3 1 = 1 := by
  unfold kirchhoffLamP
  norm_num

lemma statSeedModP_three_one_eval :
    statSeedModP 3 1 1 1 = 2 / 3 ∧ statSeedModP 3 1 1 2 = 4 / 3 := by
  have hnorm : ∀ r : ℕ, normalizedSyracuseDensity 3 1 1 1 r =
      (64 / 63 : ℝ) * ∑ j ∈ Finset.range 6, (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * (3 / 2 : ℝ) *
        ∑ r₀ ∈ ({1, 2} : Finset ℕ),
          if oddChildModP 3 1 2 r₀ = mul2PowP 3 2 j r then (1 : ℝ) else 0 := fun r => by
    unfold normalizedSyracuseDensity klLiftIter klCycleSum dualCP
    rw [kirchhoffLamP_three_one, pow_one, div_one]
    have hD : Nat.totient (3 ^ 2) = 6 := by decide
    have hcop : coprimeModP 3 1 = {1, 2} := by decide
    simp only [Nat.reduceAdd, hD, hcop, mul_one, Real.rpow_one, Nat.cast_ofNat, klLiftIter]
    have h64 : (1 - (2 : ℝ) ^ (-(6 : ℝ)))⁻¹ = 64 / 63 := by
      rw [show (-(6 : ℝ)) = -((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      norm_num
    rw [h64]
  have heval_sum : ∀ r : ℕ,
      (∑ j ∈ Finset.range 6, (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * (3 / 2 : ℝ) *
        ∑ r₀ ∈ ({1, 2} : Finset ℕ),
          if oddChildModP 3 1 2 r₀ = mul2PowP 3 2 j r then (1 : ℝ) else 0) =
      (3 / 2 : ℝ) *
        ((if oddChildModP 3 1 2 1 = mul2PowP 3 2 0 r then 1 else 0) +
         (if oddChildModP 3 1 2 2 = mul2PowP 3 2 0 r then 1 else 0)) +
      (3 / 4 : ℝ) *
        ((if oddChildModP 3 1 2 1 = mul2PowP 3 2 1 r then 1 else 0) +
         (if oddChildModP 3 1 2 2 = mul2PowP 3 2 1 r then 1 else 0)) +
      (3 / 8 : ℝ) *
        ((if oddChildModP 3 1 2 1 = mul2PowP 3 2 2 r then 1 else 0) +
         (if oddChildModP 3 1 2 2 = mul2PowP 3 2 2 r then 1 else 0)) +
      (3 / 16 : ℝ) *
        ((if oddChildModP 3 1 2 1 = mul2PowP 3 2 3 r then 1 else 0) +
         (if oddChildModP 3 1 2 2 = mul2PowP 3 2 3 r then 1 else 0)) +
      (3 / 32 : ℝ) *
        ((if oddChildModP 3 1 2 1 = mul2PowP 3 2 4 r then 1 else 0) +
         (if oddChildModP 3 1 2 2 = mul2PowP 3 2 4 r then 1 else 0)) +
      (3 / 64 : ℝ) *
        ((if oddChildModP 3 1 2 1 = mul2PowP 3 2 5 r then 1 else 0) +
         (if oddChildModP 3 1 2 2 = mul2PowP 3 2 5 r then 1 else 0)) := fun r => by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.sum_pair
      (by decide : (1 : ℕ) ≠ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  have h1 : normalizedSyracuseDensity 3 1 1 1 1 = 20 / 21 := by
    rw [hnorm, heval_sum]; norm_num [oddChildModP, mul2PowP]
  have h4 : normalizedSyracuseDensity 3 1 1 1 4 = 17 / 21 := by
    rw [hnorm, heval_sum]; norm_num [oddChildModP, mul2PowP]
  have h7 : normalizedSyracuseDensity 3 1 1 1 7 = 5 / 21 := by
    rw [hnorm, heval_sum]; norm_num [oddChildModP, mul2PowP]
  have h2 : normalizedSyracuseDensity 3 1 1 1 2 = 40 / 21 := by
    rw [hnorm, heval_sum]; norm_num [oddChildModP, mul2PowP]
  have h5 : normalizedSyracuseDensity 3 1 1 1 5 = 10 / 21 := by
    rw [hnorm, heval_sum]; norm_num [oddChildModP, mul2PowP]
  have h8 : normalizedSyracuseDensity 3 1 1 1 8 = 34 / 21 := by
    rw [hnorm, heval_sum]; norm_num [oddChildModP, mul2PowP]
  constructor
  · unfold statSeedModP
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [h1, h4, h7]
  · unfold statSeedModP
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [h2, h5, h8]

/-- Exact `c = 1` definitional equivalence across all levels `M : ℕ` and unit residues
`r ∈ coprimeModP 3 (M + 1)`. -/
theorem statSyracuseDensity_c1_eq_ejDensity (M r : ℕ) (hr : r ∈ coprimeModP 3 (M + 1)) :
    statSyracuseDensity 3 1 1 M r = ejDensity (M + 1) (r : ZMod (3 ^ (M + 1))) := by
  induction M generalizing r with
  | zero =>
    rw [statSyracuseDensity_zero]
    have hcop : coprimeModP 3 1 = {1, 2} := by decide
    have hr' : r = 1 ∨ r = 2 := by simpa [hcop] using hr
    rcases hr' with rfl | rfl
    · simpa only [Nat.zero_add, Nat.cast_one] using
        statSeedModP_three_one_eval.1.trans ejDensity_one_eval.1.symm
    · simpa only [Nat.zero_add, Nat.cast_ofNat] using
        statSeedModP_three_one_eval.2.trans ejDensity_one_eval.2.symm
  | succ M ih =>
    rw [statSyracuseDensity_succ, kirchhoffLamP_three_one, div_one]
    have hidx : 1 + M + 1 = M + 2 := by omega
    have hr_lt : r < 3 ^ (M + 2) := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    rw [hidx, ejDensity_succ_eq_klCycleSum M r hr_lt]
    refine klCycleSum_congr_on (fun u hu => ?_) r
    have hu' : u ∈ coprimeModP 3 (M + 1) := by
      simpa only [show M + 2 - 1 = M + 1 by omega] using hu
    exact ih u hu'

end

end CollatzAnalytic.ElJaouhariDefinitionalBridgeBase

/- APAF Bioinformatics | ElJaouhariDefinitionalBridgeBase.lean | Approved | 2026-12-31 -/
