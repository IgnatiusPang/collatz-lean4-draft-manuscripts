/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase
import CollatzAnalytic.KrasikovDoobOdometerIsometryAndMartingaleOrthogonalityBase

/-!
# Constant-Policy Fixed-Point Rigidity & Small-Prime Periods (`SB #697` Base)

Unconditional, non-closing Side-A operator foundations (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; reusing `SB #682`
`KrasikovEntryBandBellmanConeInvarianceBase` and `SB #668`
`KrasikovDoobOdometerIsometryAndMartingaleOrthogonalityBase` with zero legacy `#613`/`#614`/`#689`
hub imports):

1. Constant-digit lift policy `constLiftDigitPolicy` and linear entry-band operator
   `entryConstPolicyOp` built directly from `klPolicyStep` (`SB #668`) and `entryLift` (`SB #682`).
2. Single-branch & cyclic-scan geometric lower bounds, Collatz-Wielandt diagonal bound, and
   Bellman-minimum comparison `bellman_subeig_le_constPolicy_supereig`.
3. Theorem Family 1 (`k1Denom`, `k1FixedPoint`, `k1LiftDigit`): universal `k = 1` fixed-point
   compatibility, diagonal and cyclic-scan lower bounds for all odd primes `p ≥ 3`, `B ≥ 2`,
   `α > 0`, and universal base-`p` digit periodicity for `p = 3` (period `1`), `p = 5` (period `2`),
   and `p = 7` (period `4`).
-/

namespace CollatzAnalytic.KrasikovConstantPolicyFixedPointRigidityBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase
open CollatzAnalytic.KrasikovDoobPolicyReversedKLBase
open CollatzAnalytic.KrasikovDoobOdometerIsometryAndMartingaleOrthogonalityBase

/-! ## 1. Constant-Digit Lift Policy, Entry Operator & Collatz-Wielandt Bounds -/

/-- Constant-digit lift policy `u ↦ u + j₀ * p^(B - 1)` from `E_{B - 1}` into `E_B`. -/
def constLiftDigitPolicy (p B j₀ : ℕ) (u : ℕ) : ℕ :=
  u + j₀ * p ^ (B - 1)

/-- Constant-policy entry-band linear operator `(L_{σ_{j₀}, B} h)(u)` at level `B ≥ 2`. -/
def entryConstPolicyOp (p B j₀ : ℕ) (α : ℝ) (h : ℕ → ℝ) (u : ℕ) : ℝ :=
  klPolicyStep p 1 (B - 1) α (constLiftDigitPolicy p B j₀) (entryLift p 1 (B - 1) α h) u

/-- Constant-policy entry-band transition weight `M_{σ_{j₀}, B}(u, u')`. -/
def entryConstPolicyEntry (p B j₀ : ℕ) (α : ℝ) (u u' : ℕ) : ℝ :=
  entryConstPolicyOp p B j₀ α (fun x => if x = u' then 1 else 0) u

lemma not_dvd_one_of_prime {p : ℕ} (hp : p.Prime) : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => by
  have hd_nat : p ∣ 1 := by exact_mod_cast hd
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hd_nat
  have h2 := hp.two_le; omega

lemma constLiftDigitPolicy_isLiftPolicy {p B j₀ : ℕ} (hB : 2 ≤ B) (hj₀ : j₀ < p) :
    IsLiftPolicy p (B - 1) (constLiftDigitPolicy p B j₀) := by
  intro u hu
  rcases coprimeModP_mem_iff.mp hu with ⟨hu_lt, hu_mod⟩
  have hp_eq : p ^ B = p * p ^ (B - 1) := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ, mul_comm]
  refine mem_liftFiber_iff.mpr ⟨coprimeModP_mem_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [show B - 1 + 1 = B by omega, hp_eq]; unfold constLiftDigitPolicy
    have hmul : p ^ (B - 1) * (j₀ + 1) ≤ p ^ (B - 1) * p := Nat.mul_le_mul_left _ hj₀
    linarith
  · unfold constLiftDigitPolicy
    rcases dvd_pow_self p (by omega : B - 1 ≠ 0) with ⟨q, hq⟩
    rw [hq, show j₀ * (p * q) = p * (j₀ * q) by ring, Nat.add_mul_mod_self_left]
    exact hu_mod
  · unfold constLiftDigitPolicy
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]

lemma constLiftDigitPolicy_mem_entryBand {p B j₀ u : ℕ}
    (hB : 2 ≤ B) (hj₀ : j₀ < p) (hu : u ∈ entryBand p 1 (B - 1)) :
    constLiftDigitPolicy p B j₀ u ∈ entryBand p 1 B := by
  rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu_mod⟩
  have hl := mem_liftFiber_iff.mp (constLiftDigitPolicy_isLiftPolicy hB hj₀ u hu_mem)
  refine Finset.mem_filter.mpr ⟨by simpa [show B - 1 + 1 = B by omega] using hl.1, ?_⟩
  rcases dvd_pow_self p (by omega : B - 1 ≠ 0) with ⟨q, hq⟩
  have hstep : (constLiftDigitPolicy p B j₀ u : ℤ) ≡ (u : ℤ) [ZMOD (p : ℤ)] := by
    unfold constLiftDigitPolicy
    exact Int.modEq_iff_dvd.mpr ⟨-((j₀ : ℤ) * (q : ℤ)), by
      have hqz : ((p ^ (B - 1) : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
      push_cast; rw [show (p : ℤ) ^ (B - 1) = ((p ^ (B - 1) : ℕ) : ℤ) by push_cast; rfl, hqz]; ring⟩
  exact hstep.trans hu_mod

/-- Exact normalisation identity `(p / 2)^α / λ_p(α) = p (1 - 2^(-α))`. -/
lemma half_div_kirchhoffLamP_eq {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) :
    ((p : ℝ) / 2) ^ α / kirchhoffLamP p α = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2α_gt : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2α_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  have hsub_ne : (2 : ℝ) ^ α - 1 ≠ 0 := by linarith
  have hp_split : (p : ℝ) ^ α = (p : ℝ) * (p : ℝ) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring]
    rw [Real.rpow_add hp_pos, Real.rpow_one]
  have hp_pow_ne : (p : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
  unfold kirchhoffLamP
  rw [Real.div_rpow hp_pos.le (by norm_num : (0 : ℝ) ≤ 2), hp_split, Real.rpow_neg (by norm_num)]
  field_simp [hsub_ne, hp_pow_ne, h2α_pos.ne']

/-- Exact `iff` characterisation of `oddChildModP p 1 B w = s` for `s < p^B`. -/
lemma oddChildModP_one_eq_iff {p B w s : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hs : s < p ^ B) :
    oddChildModP p 1 B w = s ↔
      (2 : ℤ) * (s : ℤ) ≡ (p : ℤ) * (w : ℤ) + 1 [ZMOD ((p ^ B : ℕ) : ℤ)] := by
  constructor
  · intro heq; rw [← heq]; exact two_mul_oddChildModP_modEq_bm hp hp_odd
  · intro hmod
    have h2 : (2 : ℤ) * (oddChildModP p 1 B w : ℤ) ≡ (2 : ℤ) * (s : ℤ) [ZMOD ((p ^ B : ℕ) : ℤ)] :=
      (two_mul_oddChildModP_modEq_bm (p := p) (k := B) (u := w) (c := 1) hp hp_odd).trans hmod.symm
    have hcop : IsCoprime ((p ^ B : ℕ) : ℤ) (2 : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr
        (((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
          have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).symm).pow_left B)
    have hmod_nat : oddChildModP p 1 B w ≡ s [MOD p ^ B] := by
      rcases Int.modEq_iff_dvd.mp h2 with ⟨q, hq⟩
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
        (hcop.dvd_of_dvd_mul_left ⟨q, by linarith⟩))
    have hlt_lhs : oddChildModP p 1 B w < p ^ B := by
      set z : ℤ := ((p : ℤ) * (w : ℤ) + 1) * (((p ^ B + 1) / 2 : ℕ) : ℤ)
      have hpos_pB : (0 : ℤ) < ((p ^ B : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos B
      have hm := Int.emod_lt_of_pos z hpos_pB
      have hnn := Int.emod_nonneg z hpos_pB.ne'
      exact_mod_cast (Int.toNat_of_nonneg hnn ▸ hm : ((z % ((p ^ B : ℕ) : ℤ)).toNat : ℤ) < _)
    change oddChildModP p 1 B w % p ^ B = s % p ^ B at hmod_nat
    rwa [Nat.mod_eq_of_lt hlt_lhs, Nat.mod_eq_of_lt hs] at hmod_nat

/-- Exact expansion of `entryConstPolicyOp` as a normalised `Finset.range (φ(p^B))` sum. -/
lemma entryConstPolicyOp_eq_sum {p B j₀ : ℕ} {α : ℝ} {h : ℕ → ℝ} {u : ℕ}
    (hp : p.Prime) (hB : 2 ≤ B) (hα : 0 < α) :
    entryConstPolicyOp p B j₀ α h u =
      (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ B) : ℕ) : ℝ) * α))⁻¹ *
        ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) *
        ∑ t ∈ Finset.range (Nat.totient (p ^ B)),
          (2 : ℝ) ^ (-((t : ℕ) : ℝ) * α) *
            dualCP p 1 B (entryLift p 1 (B - 1) α h)
              (mul2PowP p B t (constLiftDigitPolicy p B j₀ u)) := by
  unfold entryConstPolicyOp klPolicyStep klCycleSum
  rw [show B - 1 + 1 = B by omega]
  have hfac := half_div_kirchhoffLamP_eq hp hα
  rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul, mul_assoc]
  conv_rhs => rw [Finset.mul_sum]
  refine congrArg ((1 - (2 : ℝ) ^ (-((Nat.totient (p ^ B) : ℕ) : ℝ) * α))⁻¹ * ·)
    (Finset.sum_congr rfl fun t _ => ?_)
  calc (2 : ℝ) ^ (-((t : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        dualCP p 1 B (entryLift p 1 (B - 1) α h)
          (mul2PowP p B t (constLiftDigitPolicy p B j₀ u)) * (kirchhoffLamP p α)⁻¹
      = (((p : ℝ) / 2) ^ α / kirchhoffLamP p α) *
          ((2 : ℝ) ^ (-((t : ℕ) : ℝ) * α) *
            dualCP p 1 B (entryLift p 1 (B - 1) α h)
              (mul2PowP p B t (constLiftDigitPolicy p B j₀ u))) := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hfac]

lemma entryConstPolicyOp_nonneg {p B j₀ : ℕ} {α : ℝ} {h : ℕ → ℝ} {u : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hα : 0 < α)
    (hh : ∀ x ∈ entryBand p 1 (B - 1), 0 ≤ h x) :
    0 ≤ entryConstPolicyOp p B j₀ α h u := by
  unfold entryConstPolicyOp klPolicyStep
  exact div_nonneg
    (klCycleSum_nonneg (k := B - 1 + 1) hp hα
      (fun w hw => entryLift_nonneg hp hp_odd (not_dvd_one_of_prime hp) (by omega) hh
        (by simpa using hw)) _)
    (kirchhoffLamP_pos hp hα).le

lemma entryConstPolicyOp_mono {p B j₀ : ℕ} {α : ℝ} {h₁ h₂ : ℕ → ℝ} {u : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hα : 0 < α)
    (hle : ∀ x ∈ entryBand p 1 (B - 1), h₁ x ≤ h₂ x) :
    entryConstPolicyOp p B j₀ α h₁ u ≤ entryConstPolicyOp p B j₀ α h₂ u := by
  unfold entryConstPolicyOp klPolicyStep
  exact div_le_div_of_nonneg_right
    (klCycleSum_mono (k := B - 1 + 1) hp hα
      (fun w hw => entryLift_mono hp hp_odd (not_dvd_one_of_prime hp) (by omega) hle
        (by simpa using hw)) _)
    (kirchhoffLamP_pos hp hα).le

lemma entryConstPolicyOp_const_mul {p B j₀ : ℕ} {α t : ℝ} {h : ℕ → ℝ} {u : ℕ} :
    entryConstPolicyOp p B j₀ α (fun x => t * h x) u = t * entryConstPolicyOp p B j₀ α h u := by
  unfold entryConstPolicyOp klPolicyStep
  have hfun : entryLift p 1 (B - 1) α (fun x => t * h x) =
      fun w => t * entryLift p 1 (B - 1) α h w := funext fun _ => entryLift_const_mul
  rw [hfun, klCycleSum_const_mul, mul_div_assoc]

lemma entryConstPolicyEntry_nonneg {p B j₀ u u' : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hα : 0 < α) :
    0 ≤ entryConstPolicyEntry p B j₀ α u u' :=
  entryConstPolicyOp_nonneg hp hp_odd hB hα fun _ _ => by split_ifs <;> norm_num

lemma entryConstPolicyEntry_mul_le {p B j₀ u u' : ℕ} {α : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hα : 0 < α)
    (hh : ∀ x ∈ entryBand p 1 (B - 1), 0 ≤ h x) :
    entryConstPolicyEntry p B j₀ α u u' * h u' ≤ entryConstPolicyOp p B j₀ α h u := by
  calc entryConstPolicyEntry p B j₀ α u u' * h u'
      = h u' * entryConstPolicyOp p B j₀ α (fun x => if x = u' then 1 else 0) u := by
          unfold entryConstPolicyEntry; ring
    _ = entryConstPolicyOp p B j₀ α (fun x => h u' * if x = u' then 1 else 0) u :=
          entryConstPolicyOp_const_mul.symm
    _ ≤ entryConstPolicyOp p B j₀ α h u :=
          entryConstPolicyOp_mono hp hp_odd hB hα fun x hx => by
            by_cases hxu : x = u' <;> simp [hxu, hh x hx]

lemma entryLift_indicator_nonneg (p B u' : ℕ) (α : ℝ) (x : ℕ) :
    0 ≤ entryLift p 1 (B - 1) α (fun y => if y = u' then 1 else 0) x := by
  unfold entryLift; split_ifs <;> positivity

lemma dualCP_indicator_ge_of_step {p B j₀ u u' j t : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B)
    (hu' : u' ∈ entryBand p 1 (B - 1)) (hj : j < orderOf (2 : ZMod p))
    (hstep : oddChildModP p 1 B (mul2PowP p (B - 1) j u') =
      mul2PowP p B t (constLiftDigitPolicy p B j₀ u)) :
    (2 : ℝ) ^ ((j : ℝ) * α) ≤
      dualCP p 1 B (entryLift p 1 (B - 1) α (fun y => if y = u' then 1 else 0))
        (mul2PowP p B t (constLiftDigitPolicy p B j₀ u)) := by
  set w := mul2PowP p (B - 1) j u'
  have hw_mem : w ∈ coprimeModP p (B - 1) :=
    CollatzAnalytic.KrasikovTwoMapCollatzTransferBase.mul2PowP_mem hp hp_odd (by omega)
      (Finset.mem_filter.mp hu').1
  have hval : entryLift p 1 (B - 1) α (fun y => if y = u' then 1 else 0) w =
      (2 : ℝ) ^ ((j : ℝ) * α) := by
    simpa [w] using entryLift_mul2PowP_eq (h := fun y => if y = u' then 1 else 0)
      hp hp_odd (not_dvd_one_of_prime hp) (by omega) hu' hj
  unfold dualCP
  calc (2 : ℝ) ^ ((j : ℝ) * α)
      = (if oddChildModP p 1 B w = mul2PowP p B t (constLiftDigitPolicy p B j₀ u) then
          entryLift p 1 (B - 1) α (fun y => if y = u' then 1 else 0) w else 0) := by
            rw [ite_eq_left hstep, hval]
    _ ≤ ∑ r₀ ∈ coprimeModP p (B - 1),
          if oddChildModP p 1 B r₀ = mul2PowP p B t (constLiftDigitPolicy p B j₀ u) then
            entryLift p 1 (B - 1) α (fun y => if y = u' then 1 else 0) r₀ else 0 :=
        Finset.single_le_sum (f := fun r₀ =>
            if oddChildModP p 1 B r₀ = mul2PowP p B t (constLiftDigitPolicy p B j₀ u) then
              entryLift p 1 (B - 1) α (fun y => if y = u' then 1 else 0) r₀ else 0)
          (fun r₀ _ => by split_ifs; exact entryLift_indicator_nonneg p B u' α r₀; exact le_rfl)
          hw_mem

/-- Universal single-branch transition lower bound (with exact `(1 - 2^(-φ(p^B) α))⁻¹` factor). -/
lemma entryConstPolicyEntry_ge_of_transition {p B j₀ u u' j t : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hα : 0 < α)
    (hu' : u' ∈ entryBand p 1 (B - 1)) (hj : j < orderOf (2 : ZMod p))
    (ht : t < Nat.totient (p ^ B))
    (hstep : oddChildModP p 1 B (mul2PowP p (B - 1) j u') =
      mul2PowP p B t (constLiftDigitPolicy p B j₀ u)) :
    (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ B) : ℕ) : ℝ) * α))⁻¹ *
        ((p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(((t : ℝ) - (j : ℝ)) * α))) ≤
      entryConstPolicyEntry p B j₀ α u u' := by
  have hdual_ge := dualCP_indicator_ge_of_step hp hp_odd hB hu' hj hstep (α := α)
  have hD_pos : (0 : ℝ) < (Nat.totient (p ^ B) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos B)
  have hinv_pos : (0 : ℝ) < (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ B) : ℕ) : ℝ) * α))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)))
  have hfac_pos : (0 : ℝ) < (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) :=
    mul_pos (by exact_mod_cast hp.pos)
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  have hsum_ge : (2 : ℝ) ^ (-((t : ℕ) : ℝ) * α) * (2 : ℝ) ^ ((j : ℝ) * α) ≤
      ∑ s ∈ Finset.range (Nat.totient (p ^ B)),
        (2 : ℝ) ^ (-((s : ℕ) : ℝ) * α) *
          dualCP p 1 B (entryLift p 1 (B - 1) α (fun y => if y = u' then 1 else 0))
            (mul2PowP p B s (constLiftDigitPolicy p B j₀ u)) := by
    calc (2 : ℝ) ^ (-((t : ℕ) : ℝ) * α) * (2 : ℝ) ^ ((j : ℝ) * α)
        ≤ (2 : ℝ) ^ (-((t : ℕ) : ℝ) * α) *
            dualCP p 1 B (entryLift p 1 (B - 1) α (fun y => if y = u' then 1 else 0))
              (mul2PowP p B t (constLiftDigitPolicy p B j₀ u)) :=
          mul_le_mul_of_nonneg_left hdual_ge (Real.rpow_nonneg (by norm_num) _)
      _ ≤ _ := Finset.single_le_sum (f := fun s =>
            (2 : ℝ) ^ (-((s : ℕ) : ℝ) * α) *
              dualCP p 1 B (entryLift p 1 (B - 1) α (fun y => if y = u' then 1 else 0))
                (mul2PowP p B s (constLiftDigitPolicy p B j₀ u)))
            (fun s _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (Finset.sum_nonneg fun r₀ _ => by
                split_ifs; exact entryLift_indicator_nonneg p B u' α r₀; exact le_rfl))
            (Finset.mem_range.mpr ht)
  have hpow : (2 : ℝ) ^ (-(((t : ℝ) - (j : ℝ)) * α)) =
      (2 : ℝ) ^ (-((t : ℕ) : ℝ) * α) * (2 : ℝ) ^ ((j : ℝ) * α) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  unfold entryConstPolicyEntry
  rw [entryConstPolicyOp_eq_sum hp hB hα]
  calc (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ B) : ℕ) : ℝ) * α))⁻¹ *
        ((p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(((t : ℝ) - (j : ℝ)) * α)))
      = (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ B) : ℕ) : ℝ) * α))⁻¹ *
          ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) *
          ((2 : ℝ) ^ (-((t : ℕ) : ℝ) * α) * (2 : ℝ) ^ ((j : ℝ) * α)) := by rw [hpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg hinv_pos.le hfac_pos.le)

/-- Lifting the exponent: if `a ≡ 1 (mod p)` then `a^(p^(k - 1)) ≡ 1 (mod p^k)` for all `k ≥ 1`. -/
lemma pow_p_pow_modEq_one {p a : ℕ} (hp : p.Prime) (h1 : a ≡ 1 [MOD p]) :
    ∀ k : ℕ, 1 ≤ k → a ^ p ^ (k - 1) ≡ 1 [MOD p ^ k]
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simpa using h1
  | k + 2, _ => by
      have ih := pow_p_pow_modEq_one hp h1 (k + 1) (by omega)
      set x := a ^ p ^ k
      have hpos_a : 0 < a := Nat.pos_of_ne_zero fun h0 => by
        rw [h0] at h1
        have h10 : 1 % p = 0 := h1.symm
        exact absurd (Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h10))
          (by have := hp.two_le; omega)
      have hge1 : 1 ≤ x := Nat.one_le_pow _ _ hpos_a
      rcases (Nat.modEq_iff_dvd' hge1).mp ih.symm with ⟨m, hm⟩
      have hxeq : x = 1 + m * p ^ (k + 1) := by
        have : m * p ^ (k + 1) = p ^ (k + 1) * m := mul_comm _ _; omega
      rw [show k + 2 - 1 = k + 1 by omega, show a ^ p ^ (k + 1) = x ^ p by
        change a ^ p ^ (k + 1) = (a ^ p ^ k) ^ p; rw [← pow_mul, ← pow_succ]]
      refine (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_
      have hxcast : (x : ZMod (p ^ (k + 2))) =
          1 + (m : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
        rw [hxeq]; push_cast; ring
      have hp0 : (p : ZMod (p ^ (k + 2))) ^ (k + 2) = 0 := by
        rw [← Nat.cast_pow]; exact ZMod.natCast_self _
      push_cast
      rw [hxcast, add_comm 1 ((m : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)),
          add_pow, Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        by_cases hi1 : i = 1
        · subst hi1
          rw [Nat.choose_one_right, pow_one, one_pow, mul_one, mul_assoc, ← pow_succ, hp0, mul_zero]
        · have hexp : k + 2 ≤ i * (k + 1) := by
            have : 2 ≤ i := by omega
            nlinarith
          have hd : (p : ZMod (p ^ (k + 2))) ^ ((k + 1) * i) = 0 := by
            have he : (k + 1) * i = (k + 2) + ((k + 1) * i - (k + 2)) := by
              rw [mul_comm (k + 1) i]; omega
            rw [he, pow_add (p : ZMod (p ^ (k + 2))) (k + 2), hp0, zero_mul]
          rw [mul_pow, ← pow_mul, hd, mul_zero, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Exact cyclic-scan geometric boost: any transition at `t₀ < d * p^(B - 1)` repeats every
`d * p^(B - 1)` steps inside `range (φ(p^B))`. -/
lemma entryConstPolicyEntry_ge_cyclic_scan {p B j₀ u u' j t₀ : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hα : 0 < α)
    (hu' : u' ∈ entryBand p 1 (B - 1)) (hj : j < orderOf (2 : ZMod p))
    (ht₀ : t₀ < orderOf (2 : ZMod p) * p ^ (B - 1))
    (hstep : oddChildModP p 1 B (mul2PowP p (B - 1) j u') =
      mul2PowP p B t₀ (constLiftDigitPolicy p B j₀ u)) :
    (1 - (2 : ℝ) ^ (-((orderOf (2 : ZMod p) * p ^ (B - 1) : ℕ) : ℝ) * α))⁻¹ *
        ((p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(((t₀ : ℝ) - (j : ℝ)) * α))) ≤
      entryConstPolicyEntry p B j₀ α u u' := by
  have : Fact p.Prime := ⟨hp⟩
  set d := orderOf (2 : ZMod p)
  set P := d * p ^ (B - 1)
  have hd_pos : 0 < d := orderOf_two_mod_p_pos hp hp_odd
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one <|
    ZMod.pow_card_sub_one_eq_one fun h0 => by
      have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      have := hp.two_le; omega
  set q := (p - 1) / d
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by have := hp.two_le; omega) hd_dvd) hd_pos
  have hD_eq : Nat.totient (p ^ B) = q * P := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < B)]
    have hqd : q * d = p - 1 := Nat.div_mul_cancel hd_dvd
    calc p ^ (B - 1) * (p - 1) = p ^ (B - 1) * (q * d) := by rw [hqd]
      _ = q * (d * p ^ (B - 1)) := by ring
  have h2P_mod : 2 ^ P ≡ 1 [MOD p ^ B] := by
    have h2d : 2 ^ d ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp <| by
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; exact pow_orderOf_eq_one (2 : ZMod p)
    have hl := pow_p_pow_modEq_one hp h2d B (by omega)
    simpa [P, ← pow_mul] using hl
  have hmul_rep : ∀ m : ℕ,
      mul2PowP p B (t₀ + m * P) (constLiftDigitPolicy p B j₀ u) =
        mul2PowP p B t₀ (constLiftDigitPolicy p B j₀ u) := fun m => by
    unfold mul2PowP
    have hpow_m : (2 ^ P) ^ m ≡ 1 [MOD p ^ B] := by simpa using h2P_mod.pow m
    have heq_p : 2 ^ (t₀ + m * P) = 2 ^ t₀ * (2 ^ P) ^ m := by
      rw [pow_add, mul_comm m P, pow_mul]
    rw [heq_p]
    have hmul : 2 ^ t₀ * (2 ^ P) ^ m ≡ 2 ^ t₀ * 1 [MOD p ^ B] := hpow_m.mul_left (2 ^ t₀)
    rw [mul_one] at hmul
    exact hmul.mul_right _
  have hdual_ge := dualCP_indicator_ge_of_step hp hp_odd hB hu' hj hstep (α := α)
  set r : ℝ := (2 : ℝ) ^ (-((P : ℕ) : ℝ) * α)
  have hP_pos_nat : 0 < P := Nat.mul_pos hd_pos (pow_pos hp.pos _)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos_nat
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have hr_q : r ^ q = (2 : ℝ) ^ (-((Nat.totient (p ^ B) : ℕ) : ℝ) * α) := by
    rw [hD_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  set F : ℕ → ℝ := fun s =>
    (2 : ℝ) ^ (-((s : ℕ) : ℝ) * α) *
      dualCP p 1 B (entryLift p 1 (B - 1) α (fun y => if y = u' then 1 else 0))
        (mul2PowP p B s (constLiftDigitPolicy p B j₀ u))
  have hF_nn : ∀ s, 0 ≤ F s := fun s =>
    mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Finset.sum_nonneg fun r₀ _ => by
        split_ifs; exact entryLift_indicator_nonneg p B u' α r₀; exact le_rfl)
  have hsub : (Finset.range q).image (fun m => t₀ + m * P) ⊆ Finset.range (Nat.totient (p ^ B)) := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨m, hm, rfl⟩
    have hm_lt : m < q := Finset.mem_range.mp hm
    exact Finset.mem_range.mpr (by rw [hD_eq]; nlinarith)
  have hsum_ge :
      (∑ m ∈ Finset.range q, r ^ m) * ((2 : ℝ) ^ (-((t₀ : ℕ) : ℝ) * α) * (2 : ℝ) ^ ((j : ℝ) * α)) ≤
      ∑ s ∈ Finset.range (Nat.totient (p ^ B)), F s := by
    rw [Finset.sum_mul]
    calc ∑ m ∈ Finset.range q, r ^ m * ((2 : ℝ) ^ (-((t₀ : ℕ) : ℝ) * α) * (2 : ℝ) ^ ((j : ℝ) * α))
        = ∑ m ∈ Finset.range q,
            (2 : ℝ) ^ (-((t₀ + m * P : ℕ) : ℝ) * α) * (2 : ℝ) ^ ((j : ℝ) * α) :=
          Finset.sum_congr rfl fun m _ => by
            rw [← mul_assoc]; congr 1
            change ((2 : ℝ) ^ (-((P : ℕ) : ℝ) * α)) ^ m * (2 : ℝ) ^ (-((t₀ : ℕ) : ℝ) * α) = _
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
      _ ≤ ∑ m ∈ Finset.range q, F (t₀ + m * P) :=
          Finset.sum_le_sum fun m _ => by
            simp only [F, hmul_rep m]
            exact mul_le_mul_of_nonneg_left hdual_ge (Real.rpow_nonneg (by norm_num) _)
      _ = ∑ s ∈ (Finset.range q).image (fun m => t₀ + m * P), F s :=
          (Finset.sum_image fun _ _ _ _ heq =>
            Nat.eq_of_mul_eq_mul_right hP_pos_nat (Nat.add_left_cancel heq)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => hF_nn s
  have hfac_pos : (0 : ℝ) < (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) :=
    mul_pos (by exact_mod_cast hp.pos)
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  have hinvD_pos : (0 : ℝ) < (1 - r ^ q)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt hq_pos.ne'))
  unfold entryConstPolicyEntry
  rw [entryConstPolicyOp_eq_sum hp hB hα, ← hr_q]
  have hrew : (1 - r)⁻¹ * ((p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(((t₀ : ℝ) - (j : ℝ)) * α))) =
      (1 - r ^ q)⁻¹ * ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) *
        ((∑ m ∈ Finset.range q, r ^ m) *
          ((2 : ℝ) ^ (-((t₀ : ℕ) : ℝ) * α) * (2 : ℝ) ^ ((j : ℝ) * α))) := by
    have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
    have h1rq : 1 - r ^ q ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt hq_pos.ne')).ne'
    have hr1ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt.ne
    have hgeom : (1 - r ^ q)⁻¹ * ∑ m ∈ Finset.range q, r ^ m = (1 - r)⁻¹ := by
      rw [geom_sum_eq hr_lt.ne]; field_simp [h1r, h1rq, hr1ne]; ring
    have hpow : (2 : ℝ) ^ (-(((t₀ : ℝ) - (j : ℝ)) * α)) =
        (2 : ℝ) ^ (-((t₀ : ℕ) : ℝ) * α) * (2 : ℝ) ^ ((j : ℝ) * α) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    rw [hpow, ← hgeom]; ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg hinvD_pos.le hfac_pos.le)

/-- Diagonal Collatz-Wielandt lower bound for any positive super-eigenvector. -/
theorem colW_diag_lower_bound {p B j₀ u : ℕ} {α μ : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hα : 0 < α)
    (hu : u ∈ entryBand p 1 (B - 1))
    (hh_pos : ∀ x ∈ entryBand p 1 (B - 1), 0 < h x)
    (hsup : ∀ x ∈ entryBand p 1 (B - 1), entryConstPolicyOp p B j₀ α h x ≤ μ * h x) :
    entryConstPolicyEntry p B j₀ α u u ≤ μ :=
  le_of_mul_le_mul_right
    ((entryConstPolicyEntry_mul_le hp hp_odd hB hα (fun x hx => (hh_pos x hx).le)).trans (hsup u hu))
    (hh_pos u hu)

/-- Bellman-minimum comparison against any positive super-eigenvector of `entryConstPolicyOp`. -/
theorem bellman_subeig_le_constPolicy_supereig {p B j₀ : ℕ} {α ρ μ : ℝ} {w h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hα : 0 < α) (hj₀ : j₀ < p)
    (hw_pos : ∀ x ∈ entryBand p 1 (B - 1), 0 < w x)
    (hsub : ∀ x ∈ entryBand p 1 (B - 1),
      ρ * w x ≤ klEntryBellmanOp p 1 (B - 1) α w x / kirchhoffLamP p α)
    (hh_pos : ∀ x ∈ entryBand p 1 (B - 1), 0 < h x)
    (hsup : ∀ x ∈ entryBand p 1 (B - 1), entryConstPolicyOp p B j₀ α h x ≤ μ * h x) :
    ρ ≤ μ := by
  have hne : (entryBand p 1 (B - 1)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr
      ⟨one_lt_pow₀ hp.one_lt (by omega), by rw [Nat.mod_eq_of_lt hp.one_lt]; norm_num⟩, rfl⟩⟩
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (entryBand p 1 (B - 1)) (fun x => h x / w x) hne
  set t := h u / w u
  have ht_pos : 0 < t := div_pos (hh_pos u hu) (hw_pos u hu)
  have htw_le : ∀ x ∈ entryBand p 1 (B - 1), t * w x ≤ h x := fun x hx =>
    (le_div_iff₀ (hw_pos x hx)).mp (hmin x hx)
  have hσ_mem := constLiftDigitPolicy_isLiftPolicy hB hj₀ u (Finset.mem_filter.mp hu).1
  have hchain : ρ * h u ≤ μ * h u := calc
    ρ * h u = t * (ρ * w u) := by simp only [t]; field_simp [(hw_pos u hu).ne']
    _ ≤ t * (klEntryBellmanOp p 1 (B - 1) α w u / kirchhoffLamP p α) :=
          mul_le_mul_of_nonneg_left (hsub u hu) ht_pos.le
    _ = klEntryBellmanOp p 1 (B - 1) α (fun x => t * w x) u / kirchhoffLamP p α := by
          rw [klEntryBellmanOp_const_mul hp (by omega) ht_pos.le hu, mul_div_assoc]
    _ ≤ klEntryBellmanOp p 1 (B - 1) α h u / kirchhoffLamP p α :=
          div_le_div_of_nonneg_right
            (klEntryBellmanOp_mono hp hp_odd (not_dvd_one_of_prime hp) (by omega) hα hu htw_le)
            (kirchhoffLamP_pos hp hα).le
    _ ≤ entryConstPolicyOp p B j₀ α h u := by
          unfold klEntryBellmanOp entryConstPolicyOp klPolicyStep
          exact div_le_div_of_nonneg_right (klBellmanOp_le_klCycleSum hσ_mem)
            (kirchhoffLamP_pos hp hα).le
    _ ≤ μ * h u := hsup u hu
  exact le_of_mul_le_mul_right hchain (hh_pos u hu)

/-! ## 2. Theorem Family 1: Universal `k = 1` Periodic Fixed-Point Lower Bound -/

/-- Exact denominator `D_p := 2^(d - 1) * (p - 2)` where `d = orderOf (2 : ZMod p)`. -/
def k1Denom (p : ℕ) : ℕ :=
  2 ^ (orderOf (2 : ZMod p) - 1) * (p - 2)

/-- `k = 1` fixed point `u_{**, B} := (-D_p^(-1)) mod p^B`. -/
def k1FixedPoint (p B : ℕ) : ℕ :=
  ((-(k1Denom p : ZMod (p ^ B)))⁻¹).val

/-- Lift digit `j_*(p, B) := (u_{**, B} - u_{**, B - 1}) / p^(B - 1)`. -/
def k1LiftDigit (p B : ℕ) : ℕ :=
  (k1FixedPoint p B - k1FixedPoint p (B - 1)) / p ^ (B - 1)

/-- **`k1_denom_mod_p_eq_neg_one`:** `D_p ≡ -1 (mod p)` and `gcd(D_p, p) = 1` for odd prime `p`. -/
theorem k1_denom_mod_p_eq_neg_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (k1Denom p : ZMod p) = -1 ∧ Nat.Coprime (k1Denom p) p := by
  have : Fact p.Prime := ⟨hp⟩
  set d := orderOf (2 : ZMod p)
  have hd_pos : 0 < d := orderOf_two_mod_p_pos hp hp_odd
  have hcast : (k1Denom p : ZMod p) = -1 := by
    unfold k1Denom
    have hp2 : ((p - 2 : ℕ) : ZMod p) = (-2 : ZMod p) := by
      rw [Nat.cast_sub hp.two_le, ZMod.natCast_self]; ring
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hp2]
    calc (2 : ZMod p) ^ (d - 1) * (-2) = -((2 : ZMod p) ^ (d - 1) * 2) := by ring
      _ = -(2 : ZMod p) ^ d := by rw [← pow_succ, show d - 1 + 1 = d by omega]
      _ = -1 := by rw [pow_orderOf_eq_one (2 : ZMod p)]
  refine ⟨hcast, (hp.coprime_iff_not_dvd.mpr fun hd => by
    have h0 : (k1Denom p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hcast] at h0
    exact one_ne_zero (by simpa using congrArg Neg.neg h0 : (1 : ZMod p) = 0)).symm⟩

lemma k1FixedPoint_mul_denom {p B : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (k1Denom p : ZMod (p ^ B)) * (k1FixedPoint p B : ZMod (p ^ B)) = -1 := by
  have : NeZero (p ^ B) := ⟨pow_ne_zero B hp.ne_zero⟩
  have hunit : IsUnit (-(k1Denom p : ZMod (p ^ B))) :=
    IsUnit.neg ((ZMod.isUnit_iff_coprime _ _).mpr ((k1_denom_mod_p_eq_neg_one hp hp_odd).2.pow_right B))
  have hcast : (k1FixedPoint p B : ZMod (p ^ B)) = (-(k1Denom p : ZMod (p ^ B)))⁻¹ := by
    unfold k1FixedPoint; exact ZMod.natCast_zmod_val _
  rw [hcast]
  simpa [neg_mul] using congrArg Neg.neg (ZMod.mul_inv_of_unit (-(k1Denom p : ZMod (p ^ B))) hunit)

/-- **`k1_fixed_point_lift_compat`:** `u_{**, B} ∈ E_B`, lifts `u_{**, B - 1}` with digit
`j_*(p, B) < p`, and satisfies the exact `k = 1` fixed-point congruence. -/
theorem k1_fixed_point_lift_compat {p B : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) :
    k1FixedPoint p B ∈ entryBand p 1 B ∧
    k1FixedPoint p (B - 1) ∈ entryBand p 1 (B - 1) ∧
    k1FixedPoint p B % p ^ (B - 1) = k1FixedPoint p (B - 1) ∧
    k1LiftDigit p B < p ∧
    constLiftDigitPolicy p B (k1LiftDigit p B) (k1FixedPoint p (B - 1)) = k1FixedPoint p B ∧
    oddChildModP p 1 B (mul2PowP p (B - 1) (orderOf (2 : ZMod p) - 1) (k1FixedPoint p (B - 1))) =
      mul2PowP p B (orderOf (2 : ZMod p) - 1) (k1FixedPoint p B) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ B) := ⟨pow_ne_zero B hp.ne_zero⟩
  have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero (B - 1) hp.ne_zero⟩
  have hD := k1_denom_mod_p_eq_neg_one hp hp_odd
  have hmem : ∀ k : ℕ, 1 ≤ k → k1FixedPoint p k ∈ entryBand p 1 k := fun k hk => by
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have hm_p := congrArg (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p))
      (k1FixedPoint_mul_denom (B := k) hp hp_odd)
    simp only [map_mul, map_natCast, map_neg, map_one, hD.1] at hm_p
    have hu1 : (k1FixedPoint p k : ZMod p) = 1 := by linear_combination -hm_p
    have hmod : (k1FixedPoint p k : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast; exact hu1)
    have hne : k1FixedPoint p k % p ≠ 0 := fun h0 => by
      have : (k1FixedPoint p k : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
      rw [hu1] at this; exact one_ne_zero this
    exact Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨ZMod.val_lt _, hne⟩, hmod⟩
  have hmemB := hmem B (by omega)
  have hmemB1 := hmem (B - 1) (by omega)
  have hproj : k1FixedPoint p B % p ^ (B - 1) = k1FixedPoint p (B - 1) := by
    have hm_r := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (by omega : B - 1 ≤ B)) (ZMod (p ^ (B - 1))))
      (k1FixedPoint_mul_denom (B := B) hp hp_odd)
    simp only [map_mul, map_natCast, map_neg, map_one] at hm_r
    have hunit : IsUnit (k1Denom p : ZMod (p ^ (B - 1))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hD.2.pow_right (B - 1))
    have hnat : k1FixedPoint p B ≡ k1FixedPoint p (B - 1) [MOD p ^ (B - 1)] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp
        (hunit.mul_left_cancel (hm_r.trans (k1FixedPoint_mul_denom (B := B - 1) hp hp_odd).symm))
    change k1FixedPoint p B % p ^ (B - 1) = k1FixedPoint p (B - 1) % p ^ (B - 1) at hnat
    rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hmemB1).1).1] at hnat
  have hle : k1FixedPoint p (B - 1) ≤ k1FixedPoint p B := hproj ▸ Nat.mod_le _ _
  have hdiv_eq : constLiftDigitPolicy p B (k1LiftDigit p B) (k1FixedPoint p (B - 1)) = k1FixedPoint p B := by
    unfold constLiftDigitPolicy k1LiftDigit
    have hsub := Nat.div_add_mod (k1FixedPoint p B) (p ^ (B - 1))
    rw [hproj] at hsub
    have hdvd : p ^ (B - 1) ∣ (k1FixedPoint p B - k1FixedPoint p (B - 1)) :=
      ⟨k1FixedPoint p B / p ^ (B - 1), by omega⟩
    rw [Nat.div_mul_cancel hdvd]; omega
  have hj_lt : k1LiftDigit p B < p := by
    have hp_eq : p ^ B = p * p ^ (B - 1) := by
      conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ, mul_comm]
    have hltB := (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hmemB).1).1
    unfold k1LiftDigit
    exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by rw [← hp_eq]; omega)
  have htrans : oddChildModP p 1 B (mul2PowP p (B - 1) (orderOf (2 : ZMod p) - 1) (k1FixedPoint p (B - 1))) =
      mul2PowP p B (orderOf (2 : ZMod p) - 1) (k1FixedPoint p B) := by
    set d := orderOf (2 : ZMod p)
    refine (oddChildModP_one_eq_iff hp hp_odd (Nat.mod_lt _ (pow_pos hp.pos B))).mpr ?_
    have hm1 : (mul2PowP p B (d - 1) (k1FixedPoint p B) : ℤ) ≡
        (2 : ℤ) ^ (d - 1) * (k1FixedPoint p B : ℤ) [ZMOD ((p ^ B : ℕ) : ℤ)] := by
      unfold mul2PowP; exact_mod_cast (Nat.mod_modEq (2 ^ (d - 1) * k1FixedPoint p B) (p ^ B))
    have hm2 : (mul2PowP p (B - 1) (d - 1) (k1FixedPoint p (B - 1)) : ℤ) ≡
        (2 : ℤ) ^ (d - 1) * (k1FixedPoint p B : ℤ) [ZMOD ((p ^ (B - 1) : ℕ) : ℤ)] := by
      have ha : (mul2PowP p (B - 1) (d - 1) (k1FixedPoint p (B - 1)) : ℤ) ≡
          (2 : ℤ) ^ (d - 1) * (k1FixedPoint p (B - 1) : ℤ) [ZMOD ((p ^ (B - 1) : ℕ) : ℤ)] := by
        unfold mul2PowP
        exact_mod_cast (Nat.mod_modEq (2 ^ (d - 1) * k1FixedPoint p (B - 1)) (p ^ (B - 1)))
      have hb : (k1FixedPoint p (B - 1) : ℤ) ≡ (k1FixedPoint p B : ℤ) [ZMOD ((p ^ (B - 1) : ℕ) : ℤ)] := by
        rw [← hproj]; exact_mod_cast (Nat.mod_modEq (k1FixedPoint p B) (p ^ (B - 1)))
      exact ha.trans (hb.mul_left _)
    have hp_mul : (p : ℤ) * (mul2PowP p (B - 1) (d - 1) (k1FixedPoint p (B - 1)) : ℤ) ≡
        (p : ℤ) * ((2 : ℤ) ^ (d - 1) * (k1FixedPoint p B : ℤ)) [ZMOD ((p ^ B : ℕ) : ℤ)] := by
      rcases Int.modEq_iff_dvd.mp hm2 with ⟨q, hq⟩
      have hp_eq : ((p ^ B : ℕ) : ℤ) = (p : ℤ) * ((p ^ (B - 1) : ℕ) : ℤ) := by
        exact_mod_cast (show p ^ B = p * p ^ (B - 1) by
          conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ, mul_comm])
      exact Int.modEq_iff_dvd.mpr ⟨q, by rw [hp_eq]; linear_combination (p : ℤ) * hq⟩
    have hfp_z : (2 : ℤ) * ((2 : ℤ) ^ (d - 1) * (k1FixedPoint p B : ℤ)) ≡
        (p : ℤ) * ((2 : ℤ) ^ (d - 1) * (k1FixedPoint p B : ℤ)) + 1 [ZMOD ((p ^ B : ℕ) : ℤ)] := by
      have hz : ((k1Denom p : ℤ) * (k1FixedPoint p B : ℤ) + 1 : ℤ) ≡ 0 [ZMOD ((p ^ B : ℕ) : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mp <| by
          push_cast; rw [k1FixedPoint_mul_denom (B := B) hp hp_odd]; ring
      have hD_cast : (k1Denom p : ℤ) = (2 : ℤ) ^ (d - 1) * ((p : ℤ) - 2) := by
        unfold k1Denom; push_cast [Nat.cast_sub hp.two_le]; rfl
      rw [hD_cast] at hz
      rcases Int.modEq_iff_dvd.mp hz with ⟨q, hq⟩
      exact Int.modEq_iff_dvd.mpr ⟨-q, by linarith⟩
    exact (hm1.mul_left 2).trans (hfp_z.trans (hp_mul.symm.add_right 1))
  exact ⟨hmemB, hmemB1, hproj, hj_lt, hdiv_eq, htrans⟩

/-- **`k1_constant_policy_diag_lower_bound`:** Diagonal and cyclic-scan lower bounds for all odd
primes `p ≥ 3`, `B ≥ 2`, and `α > 0`. -/
theorem k1_constant_policy_diag_lower_bound {p B : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hα : 0 < α) :
    (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) ≤
      entryConstPolicyEntry p B (k1LiftDigit p B) α (k1FixedPoint p (B - 1)) (k1FixedPoint p (B - 1)) ∧
    (1 - (2 : ℝ) ^ (-((orderOf (2 : ZMod p) * p ^ (B - 1) : ℕ) : ℝ) * α))⁻¹ *
        ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ≤
      entryConstPolicyEntry p B (k1LiftDigit p B) α (k1FixedPoint p (B - 1)) (k1FixedPoint p (B - 1)) := by
  have hc := k1_fixed_point_lift_compat hp hp_odd hB
  set d := orderOf (2 : ZMod p)
  have hd_pos : 0 < d := orderOf_two_mod_p_pos hp hp_odd
  have ht₀ : d - 1 < d * p ^ (B - 1) := by
    have h1 : d ≤ d * p ^ (B - 1) := Nat.le_mul_of_pos_right d (pow_pos hp.pos _)
    omega
  have hstep : oddChildModP p 1 B (mul2PowP p (B - 1) (d - 1) (k1FixedPoint p (B - 1))) =
      mul2PowP p B (d - 1) (constLiftDigitPolicy p B (k1LiftDigit p B) (k1FixedPoint p (B - 1))) := by
    rw [hc.2.2.2.2.1]; exact hc.2.2.2.2.2
  have hcyc := entryConstPolicyEntry_ge_cyclic_scan hp hp_odd hB hα hc.2.1 (by omega) ht₀ hstep
  simp only [sub_self, zero_mul, neg_zero, Real.rpow_zero, mul_one] at hcyc
  have hP_pos : (0 : ℝ) < ((d * p ^ (B - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hd_pos (pow_pos hp.pos _)
  have hinv_ge : (1 : ℝ) ≤ (1 - (2 : ℝ) ^ (-((d * p ^ (B - 1) : ℕ) : ℝ) * α))⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)))).mpr
      (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-((d * p ^ (B - 1) : ℕ) : ℝ) * α)])
  have hfac_nn : 0 ≤ (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) :=
    mul_nonneg (Nat.cast_nonneg p)
      (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
  exact ⟨(le_mul_of_one_le_left hfac_nn hinv_ge).trans hcyc, hcyc⟩

end

end CollatzAnalytic.KrasikovConstantPolicyFixedPointRigidityBase

-- APAF Bioinformatics | KrasikovConstantPolicyFixedPointRigidityBase.lean | Approved | 2026-12-27
