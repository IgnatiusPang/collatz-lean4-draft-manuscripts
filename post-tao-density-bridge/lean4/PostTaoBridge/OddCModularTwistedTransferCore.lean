/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.TwistedPrefixGoodInjectivity
import PostTaoBridge.TwistedComplexZModFourier
import PostTaoBridge.Track31WeightedDFTCore
import PostTaoBridge.PreExhaustionOrliczShellBridge
import PostTaoBridge.StationaryL2PolyBound
import PostTaoBridge.CriticalL2SubpolyEndpoint
import PostTaoBridge.Tier3BTwistedTaoClosure

/-!
# Odd-`c` Modular Twisted-Fourier, KL, DFT, Orlicz, `L^2`, & Stage V Transfer (`S3a` / `E02`)

Lifts the modular `ZMod (3^s)` estimates of `PostTaoBridge` from `3x + 1` to every `c : ℤ` with
`c % 3 ≠ 0`: offset scaling (`mulOddCEquiv`), `AllLevelTwistedFourierDecayC`,
`DoubleExpTwistedFourierDecayC`, KL regularity, Track 3.1 weighted DFT collision, slice `L log L`
Orlicz, stationary `L^2`, double-exp `L^p`, Stage V critical-`L^p` / double-exp `L^2` difference
envelopes (`0` Section 7 rewrite), and the conditional signed-`ℤ` density-`1` bridge (`1A-i`).
`1A-ii` audit: unconditional `TaoTheorem13Harmonic` in `CollatzSynthesis/` spans `15` files /
`8,639` lines hardcoded to `3n + 1` on `ℕ`.
-/

namespace PostTaoBridge.OddCModularTwistedTransferCore

open scoped BigOperators Classical
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.PreExhaustionOrliczShellBridge
open PostTaoBridge.StationaryL2PolyBound
open PostTaoBridge.DoubleExpStationaryLp
open PostTaoBridge.TwistedMultiscaleDiffL1
open PostTaoBridge.TwistedDifferenceLpEnvelope
open PostTaoBridge.CriticalL2SubpolyEndpoint
open PostTaoBridge.UnifiedSyracuseFrontierBridge

noncomputable section

private lemma oddC_neZero_three_pow (N : ℕ) : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩

/-! ## 1. Exact Odd-`c` Offset Scaling & Unit Bijection on `ZMod (3 ^ N)` -/

/-- Forward odd-`c` Syracuse offset polynomial `F_c(a₁..a_n) = ∑ 3^(i-1) * c * h^(a₁+..+a_i)`. -/
def syracIterOffsetC {R : Type*} [CommRing R] (c h : R) : List ℕ → R
  | [] => 0
  | a :: l => h ^ a * (c + 3 * syracIterOffsetC c h l)

theorem syracIterOffsetC_eq_mul {R : Type*} [CommRing R] (c h : R) (l : List ℕ) :
    syracIterOffsetC c h l = c * syracIterOffset h l := by
  induction l with
  | nil => simp [syracIterOffsetC, syracIterOffset]
  | cons a l ih =>
    simp only [syracIterOffsetC, syracIterOffset_cons, ih]
    ring

/-- Single affine odd-`c` Syracuse step modulo `3^N`: `x ↦ (3 * x + c) * 2^(L - k)`. -/
def stepMapC (c : ℤ) (N k : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) :=
  (3 * x + (c : ZMod (3 ^ N))) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)

/-- Folded odd-`c` Syracuse action modulo `3^N` along a halving tuple `ks`. -/
def foldSyrZModC (c : ℤ) (N : ℕ) (ks : List ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) :=
  ks.foldl (fun z a => stepMapC c N ((a - 1) % syracusePeriod N + 1) z) x

theorem stepMapC_mul (c : ℤ) (N k : ℕ) (x : ZMod (3 ^ N)) :
    stepMapC c N k ((c : ZMod (3 ^ N)) * x) = (c : ZMod (3 ^ N)) * stepMap N k x := by
  unfold stepMapC stepMap
  ring

theorem foldSyrZModC_eq_mul_foldSyrZMod (c : ℤ) (N : ℕ) (ks : List ℕ) (x : ZMod (3 ^ N)) :
    foldSyrZModC c N ks ((c : ZMod (3 ^ N)) * x) =
      (c : ZMod (3 ^ N)) * foldSyrZMod N ks x := by
  induction ks generalizing x with
  | nil => rfl
  | cons a ks ih =>
    simp only [foldSyrZModC, foldSyrZMod, List.foldl_cons]
    rw [stepMapC_mul]
    exact ih (stepMap N ((a - 1) % syracusePeriod N + 1) x)

theorem foldSyrZModC_zero_eq_mul (c : ℤ) (N : ℕ) (ks : List ℕ) :
    foldSyrZModC c N ks 0 = (c : ZMod (3 ^ N)) * foldSyrZMod N ks 0 := by
  have h := foldSyrZModC_eq_mul_foldSyrZMod c N ks 0
  rwa [mul_zero] at h

theorem foldSyrZModC_zero_eq_offset_reverse (c : ℤ) (N : ℕ) (ks : List ℕ)
    (hpos : ∀ a ∈ ks, 1 ≤ a) :
    foldSyrZModC c N ks 0 = syracIterOffsetC (c : ZMod (3 ^ N)) (halfMod3Pow N) ks.reverse := by
  rw [foldSyrZModC_zero_eq_mul, foldSyrZMod_zero_eq_syracIterOffset_reverse N ks hpos,
    syracIterOffsetC_eq_mul]

/-- Every `c : ℤ` with `c % 3 ≠ 0` maps to a unit in `ZMod (3 ^ N)`. -/
theorem isUnit_intCast_zmod_three_pow (c : ℤ) (N : ℕ) (hc : c % 3 ≠ 0) :
    IsUnit (c : ZMod (3 ^ N)) := by
  have hcop3 : Nat.Coprime c.natAbs 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
    intro hdvd
    have : (3 : ℤ) ∣ c := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hdvd)
    exact hc (Int.emod_eq_zero_of_dvd this)
  have hcop : Nat.Coprime c.natAbs (3 ^ N) := hcop3.pow_right N
  have hu_abs : IsUnit ((c.natAbs : ℕ) : ZMod (3 ^ N)) :=
    (ZMod.isUnit_iff_coprime c.natAbs (3 ^ N)).mpr hcop
  rcases Int.natAbs_eq c with h | h
  · conv_rhs => rw [h]
    simpa only [Int.cast_natCast] using hu_abs
  · conv_rhs => rw [h]
    simpa only [Int.cast_neg, Int.cast_natCast] using hu_abs.neg

/-- Bijection `w ↦ c * w` on `ZMod (3 ^ N)` for every `c : ℤ` with `c % 3 ≠ 0`. -/
def mulOddCEquiv (c : ℤ) (N : ℕ) (hc : c % 3 ≠ 0) : ZMod (3 ^ N) ≃ ZMod (3 ^ N) :=
  let u := (isUnit_intCast_zmod_three_pow c N hc).unit
  { toFun := fun w => (c : ZMod (3 ^ N)) * w
    invFun := fun w => (↑u⁻¹ : ZMod (3 ^ N)) * w
    left_inv := fun w => by
      dsimp only
      have hu : (↑u : ZMod (3 ^ N)) = (c : ZMod (3 ^ N)) := rfl
      rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
    right_inv := fun w => by
      dsimp only
      have hu : (↑u : ZMod (3 ^ N)) = (c : ZMod (3 ^ N)) := rfl
      rw [← mul_assoc, ← hu, Units.mul_inv, one_mul] }

theorem not_three_dvd_mul_odd_c {N : ℕ} (hN : 1 ≤ N) {c : ℤ} (hc : c % 3 ≠ 0)
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val) :
    ¬ 3 ∣ (ξ * (c : ZMod (3 ^ N))).val := by
  have : NeZero (3 ^ N) := oddC_neZero_three_pow N
  intro hdvd
  let φ : ZMod (3 ^ N) →+* ZMod 3 :=
    ZMod.castHom (dvd_pow_self 3 (by omega : N ≠ 0)) (ZMod 3)
  have hφ_prod : φ (ξ * (c : ZMod (3 ^ N))) = 0 := by
    have hcast : ξ * (c : ZMod (3 ^ N)) =
        (((ξ * (c : ZMod (3 ^ N))).val : ℕ) : ZMod (3 ^ N)) := (ZMod.natCast_zmod_val _).symm
    rw [hcast, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd
  have hφ_c_ne : φ (c : ZMod (3 ^ N)) ≠ 0 := by
    rw [map_intCast]
    intro h0
    exact hc (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp h0))
  rw [map_mul] at hφ_prod
  have hφ_ξ : φ ξ = 0 := (mul_eq_zero.mp hφ_prod).resolve_right hφ_c_ne
  have hφ_val : φ ξ = (ξ.val : ZMod 3) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
    exact map_natCast φ ξ.val
  rw [hφ_val] at hφ_ξ
  exact hξ ((ZMod.natCast_eq_zero_iff ξ.val 3).mp hφ_ξ)

/-! ## 2. Exact Odd-`c` Twisted-Fourier, Renewal, Orlicz, `L^2`, & Double-Exp `L^p` Transfer -/

/-- Odd-`c` top-level `m`-step Syracuse characteristic function at scale `3^N`. -/
def syracTwistedCharAtC (c : ℤ) (θ : ℝ) (N m : ℕ) (ξ : ZMod (3 ^ N)) : ℂ :=
  geomTupleExpect m (fun l =>
    Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
      stdChar (3 ^ N) (ξ * syracIterOffsetC (c : ZMod (3 ^ N)) (halfMod3Pow N) l))

/-- Odd-`c` version of `AllLevelTwistedFourierDecay`. -/
def AllLevelTwistedFourierDecayC (c : ℤ) : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N m : ℕ, 1 ≤ N → N ≤ m →
    ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
      ‖syracTwistedCharAtC c θ N m ξ‖ ≤ C * (N : ℝ) ^ (-(A : ℝ))

/-- Odd-`c` version of `DoubleExpTwistedFourierDecay`. -/
def DoubleExpTwistedFourierDecayC (c : ℤ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℕ, 1 ≤ A → ∀ N m : ℕ, 1 ≤ N → N ≤ m →
    ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
      ‖syracTwistedCharAtC c θ N m ξ‖ ≤
        Real.exp (Real.exp (c₀ * (A : ℝ))) * (N : ℝ) ^ (-(A : ℝ))

theorem syracTwistedCharAtC_eq (c : ℤ) (θ : ℝ) (N m : ℕ) (ξ : ZMod (3 ^ N)) :
    syracTwistedCharAtC c θ N m ξ = syracTwistedCharAt θ N m (ξ * (c : ZMod (3 ^ N))) := by
  unfold syracTwistedCharAtC syracTwistedCharAt
  refine geomTupleExpect_congr_len m _ _ fun l _ _ => ?_
  rw [syracIterOffsetC_eq_mul, ← mul_assoc]

theorem allLevelTwistedFourierDecay_transfer (hdec : AllLevelTwistedFourierDecay)
    (c : ℤ) (hc : c % 3 ≠ 0) :
    AllLevelTwistedFourierDecayC c := by
  intro A
  obtain ⟨C, hC, hbd⟩ := hdec A
  exact ⟨C, hC, fun N m hN hNm ξ hξ θ => by
    rw [syracTwistedCharAtC_eq]
    exact hbd N m hN hNm (ξ * (c : ZMod (3 ^ N))) (not_three_dvd_mul_odd_c hN hc hξ) θ⟩

theorem doubleExpTwistedFourierDecay_transfer (hdec2 : DoubleExpTwistedFourierDecay)
    (c : ℤ) (hc : c % 3 ≠ 0) :
    DoubleExpTwistedFourierDecayC c := by
  obtain ⟨c₀, hc0, hbd⟩ := hdec2
  exact ⟨c₀, hc0, fun A hA N m hN hNm ξ hξ θ => by
    rw [syracTwistedCharAtC_eq]
    exact hbd A hA N m hN hNm (ξ * (c : ZMod (3 ^ N))) (not_three_dvd_mul_odd_c hN hc hξ) θ⟩

/-- Odd-`c` period-folded Syracuse Markov renewal operator on `ZMod (3^N)`. -/
def syracuseRenewalOpC (c : ℤ) (N : ℕ) (p : ZMod (3 ^ N) → ℝ) : ZMod (3 ^ N) → ℝ :=
  fun y => ∑ x : ZMod (3 ^ N), p x * ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
    if stepMapC c N k x = y then syracuseWeight N k else 0

/-- Odd-`c` stationary Syracuse renewal measure on `ZMod (3^N)`. -/
def stationarySyracuseMeasureC (c : ℤ) (N : ℕ) : ZMod (3 ^ N) → ℝ :=
  (syracuseRenewalOpC c N)^[N] (fun x => if x = 0 then 1 else 0)

theorem syracuseRenewalOpC_pushforward (c : ℤ) (N : ℕ) (hc : c % 3 ≠ 0)
    (p : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) :
    syracuseRenewalOpC c N (fun x => p ((mulOddCEquiv c N hc).symm x)) (mulOddCEquiv c N hc y) =
      syracuseRenewalOp N p y := by
  let e := mulOddCEquiv c N hc
  unfold syracuseRenewalOpC syracuseRenewalOp
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  have hsym : (mulOddCEquiv c N hc).symm (e x) = x := e.symm_apply_apply x
  rw [hsym]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hstep : stepMapC c N k (e x) = e (stepMap N k x) := stepMapC_mul c N k x
  change (if stepMapC c N k (e x) = e y then syracuseWeight N k else 0) =
    (if stepMap N k x = y then syracuseWeight N k else 0)
  rw [hstep]
  simp only [e.injective.eq_iff]

theorem stationarySyracuseMeasureC_mul (c : ℤ) (N : ℕ) (hc : c % 3 ≠ 0) (w : ZMod (3 ^ N)) :
    stationarySyracuseMeasureC c N ((c : ZMod (3 ^ N)) * w) = stationarySyracuseMeasure N w := by
  let e := mulOddCEquiv c N hc
  have hiter : ∀ t : ℕ, ∀ p : ZMod (3 ^ N) → ℝ, ∀ y : ZMod (3 ^ N),
      ((syracuseRenewalOpC c N)^[t] (fun x => p (e.symm x))) (e y) =
        ((syracuseRenewalOp N)^[t] p) y := by
    intro t
    induction t with
    | zero => intro p y; simp [e.symm_apply_apply]
    | succ t ih =>
      intro p y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfn : (syracuseRenewalOpC c N)^[t] (fun x => p (e.symm x)) =
          fun x => ((syracuseRenewalOp N)^[t] p) (e.symm x) := by
        funext x
        have h := ih p (e.symm x)
        rwa [e.apply_symm_apply] at h
      rw [hfn]
      exact syracuseRenewalOpC_pushforward c N hc ((syracuseRenewalOp N)^[t] p) y
  have hδ : (fun x : ZMod (3 ^ N) => if x = 0 then (1 : ℝ) else 0) =
      fun x => (if e.symm x = 0 then (1 : ℝ) else 0) := by
    funext x
    have hiff : x = 0 ↔ e.symm x = 0 := by
      have he0 : e 0 = 0 := mul_zero _
      constructor
      · intro hx; subst hx; apply e.injective; simp [e.apply_symm_apply, he0]
      · intro hx; have := congrArg e hx; rwa [e.apply_symm_apply, he0] at this
    simp [hiff]
  unfold stationarySyracuseMeasureC stationarySyracuseMeasure
  have hres := hiter N (fun x => if x = 0 then 1 else 0) w
  rwa [← hδ] at hres

/-- Odd-`c` `(A_s, R_s)` joint distribution over positive `s`-tuples `posTuplesLe s M`. -/
def syrTupleJointLawC (c : ℤ) (s M : ℕ) (a : ℕ) (w : ZMod (3 ^ s)) : ℝ :=
  ∑ ks ∈ (posTuplesLe s M).filter (fun ks => ks.sum = a ∧ foldSyrZModC c s ks 0 = w),
    (1 / 2 : ℝ) ^ ks.sum

theorem syrTupleJointLawC_mul (c : ℤ) (s M a : ℕ) (hc : c % 3 ≠ 0) (w : ZMod (3 ^ s)) :
    syrTupleJointLawC c s M a ((c : ZMod (3 ^ s)) * w) = syrTupleJointLaw s M a w := by
  let e := mulOddCEquiv c s hc
  unfold syrTupleJointLawC syrTupleJointLaw
  congr 1; ext ks
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [foldSyrZModC_zero_eq_mul]
  exact e.injective.eq_iff

theorem syrSliceQ_odd_c_eq (c : ℤ) (s M a : ℕ) (hc : c % 3 ≠ 0) (F : Finset ℕ) :
    syrSliceQ s F (syrTupleJointLawC c s M) a = syrSliceQ s F (syrTupleJointLaw s M) a := by
  let e := mulOddCEquiv c s hc
  unfold syrSliceQ
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun w _ => syrTupleJointLawC_mul c s M a hc w

/-- **Odd-`c` Uniform Modular Slice `L log L` Orlicz Bound (`∀ c % 3 ≠ 0`):**
Transferred identically from `modular_slice_orlicz_uniform_bound` with zero change in `C_Orlicz`. -/
theorem odd_c_modular_slice_orlicz_uniform_bound (hdec_all : AllLevelTwistedFourierDecay) :
    ∃ C_Orlicz : ℝ, 0 < C_Orlicz ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
      let M := 3 * s + 1
      let F := canonicalDriftSlice s
      let p := syrTupleJointLawC c s M
      (∑ a ∈ F, syrSliceQ s F p a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
          f * Real.log (1 + f))) ≤ C_Orlicz := by
  obtain ⟨C_Orlicz, hC, hbd⟩ := modular_slice_orlicz_uniform_bound hdec_all
  refine ⟨C_Orlicz, hC, fun c hc s hs => ?_⟩
  intro M F p
  have hsum_eq :
      (∑ a ∈ F, syrSliceQ s F p a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
          f * Real.log (1 + f))) =
      (∑ a ∈ F, syrSliceQ s F (syrTupleJointLaw s M) a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          let f := if syrSliceQ s F (syrTupleJointLaw s M) a = 0 then 0
            else (3 : ℝ) ^ s * syrTupleJointLaw s M a w / syrSliceQ s F (syrTupleJointLaw s M) a
          f * Real.log (1 + f))) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show syrSliceQ s F p a = syrSliceQ s F (syrTupleJointLaw s M) a from
      syrSliceQ_odd_c_eq c s M a hc F]
    congr 2
    rw [← Equiv.sum_comp (mulOddCEquiv c s hc)]
    refine Finset.sum_congr rfl fun w _ => ?_
    change (let f := if syrSliceQ s F (syrTupleJointLaw s M) a = 0 then 0
              else (3 : ℝ) ^ s * syrTupleJointLawC c s M a ((c : ZMod (3 ^ s)) * w) /
                syrSliceQ s F (syrTupleJointLaw s M) a
            f * Real.log (1 + f)) = _
    rw [syrTupleJointLawC_mul c s M a hc w]
  rw [hsum_eq]
  exact hbd s hs

/-- **Odd-`c` Unconditional Stationary `L^2` Polynomial Bound (`0` Fourier hypotheses):**
Transferred identically from `stationary_l2_poly_bound` for every `c : ℤ` with `c % 3 ≠ 0`. -/
theorem odd_c_stationary_l2_poly_bound :
    ∃ C_2 : ℝ, 0 < C_2 ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ^ 2 ≤
        C_2 * ((s + 1 : ℕ) : ℝ) ^ 5 := by
  obtain ⟨C_2, hC2, hbd⟩ := stationary_l2_poly_bound
  refine ⟨C_2, hC2, fun c hc s hs => ?_⟩
  rw [← Equiv.sum_comp (mulOddCEquiv c s hc)]
  have hrew : (∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s (mulOddCEquiv c s hc w)) ^ 2) =
      ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ 2 :=
    Finset.sum_congr rfl fun w _ => by
      change ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s ((c : ZMod (3 ^ s)) * w)) ^ 2 = _
      rw [stationarySyracuseMeasureC_mul c s hc w]
  rw [hrew]
  exact hbd s hs

/-- **Odd-`c` Double-Exponential Stationary `L^p` Bound (`∀ c % 3 ≠ 0`, `p ∈ [3/2, 2)`):**
Transferred identically from `stationary_lp_uniform_double_exp`. -/
theorem odd_c_stationary_lp_uniform_double_exp (hdec2 : DoubleExpTwistedFourierDecay) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ q₁ : ℝ, 3 / 2 ≤ q₁ → q₁ < 2 →
      ∀ s : ℕ, 1 ≤ s →
        (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ^ q₁ ≤
          Real.exp (Real.exp (c₂ / (2 - q₁))) := by
  obtain ⟨c₂, hc2, hbd⟩ := stationary_lp_uniform_double_exp hdec2
  refine ⟨c₂, hc2, fun c hc q₁ hq_lo hq_hi s hs => ?_⟩
  rw [← Equiv.sum_comp (mulOddCEquiv c s hc)]
  have hrew : (∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s (mulOddCEquiv c s hc w)) ^ q₁) =
      ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ q₁ :=
    Finset.sum_congr rfl fun w _ => by
      change ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s ((c : ZMod (3 ^ s)) * w)) ^ q₁ = _
      rw [stationarySyracuseMeasureC_mul c s hc w]
  rw [hrew]
  exact hbd q₁ hq_lo hq_hi s hs

/-- Exact invariance of `syrUniformKL` under odd-`c` (`c % 3 ≠ 0`) unit scaling. -/
theorem syrUniformKL_odd_c_eq (c : ℤ) (s : ℕ) (hc : c % 3 ≠ 0) :
    syrUniformKL s (stationarySyracuseMeasureC c s) =
      syrUniformKL s (stationarySyracuseMeasure s) := by
  unfold syrUniformKL
  rw [← Equiv.sum_comp (mulOddCEquiv c s hc)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (if stationarySyracuseMeasureC c s ((c : ZMod (3 ^ s)) * w) = 0 then 0
    else stationarySyracuseMeasureC c s ((c : ZMod (3 ^ s)) * w) *
      Real.log ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s ((c : ZMod (3 ^ s)) * w))) = _
  rw [stationarySyracuseMeasureC_mul c s hc w]

/-- **Odd-`c` Uniform `3`-Adic KL Regularity (`∀ c % 3 ≠ 0`):**
Transferred identically from `kl_regularity_of_twisted_fourier_decay`. -/
theorem odd_c_kl_regularity_of_twisted_fourier_decay (hdec_all : AllLevelTwistedFourierDecay) :
    ∃ C_KL : ℝ, 0 < C_KL ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
      syrUniformKL s (stationarySyracuseMeasureC c s) ≤ C_KL := by
  obtain ⟨C_KL, hC, hKL⟩ := kl_regularity_of_twisted_fourier_decay hdec_all
  exact ⟨C_KL, hC, fun c hc s hs => by rw [syrUniformKL_odd_c_eq c s hc]; exact hKL s hs⟩

theorem syrSlicePi_odd_c_mul (c : ℤ) (s M : ℕ) (hc : c % 3 ≠ 0) (F : Finset ℕ)
    (w : ZMod (3 ^ s)) :
    syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w) =
      syrSlicePi s F (syrTupleJointLaw s M) w := by
  unfold syrSlicePi
  exact Finset.sum_congr rfl fun a _ => syrTupleJointLawC_mul c s M a hc w

theorem sliceDFT_odd_c_mul (c : ℤ) (s M r : ℕ) (hc : c % 3 ≠ 0) (F : Finset ℕ)
    (w : ZMod (3 ^ s)) :
    sliceDFT M (fun a => if a ∈ F then syrTupleJointLawC c s M a ((c : ZMod (3 ^ s)) * w) else 0) r =
      sliceDFT M (fun a => if a ∈ F then syrTupleJointLaw s M a w else 0) r := by
  unfold sliceDFT
  exact Finset.sum_congr rfl fun a _ => by dsimp only; rw [syrTupleJointLawC_mul c s M a hc w]

theorem sliceDFT_q_odd_c_eq (c : ℤ) (s M r : ℕ) (hc : c % 3 ≠ 0) (F : Finset ℕ) :
    sliceDFT M (fun a => if a ∈ F then syrSliceQ s F (syrTupleJointLawC c s M) a else 0) r =
      sliceDFT M (fun a => if a ∈ F then syrSliceQ s F (syrTupleJointLaw s M) a else 0) r := by
  unfold sliceDFT
  exact Finset.sum_congr rfl fun a _ => by dsimp only; rw [syrSliceQ_odd_c_eq c s M a hc F]

/-- **Odd-`c` Track 3.1 Weighted DFT Collision Decay (`∀ c % 3 ≠ 0`).** -/
theorem odd_c_track_3_1_weighted_dft_collision_bound (hdec_all : AllLevelTwistedFourierDecay) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
      let M := 3 * s + 1
      let F := canonicalDriftSlice s
      let p := syrTupleJointLawC c s M
      let M_F := ∑ a ∈ F, syrSliceQ s F p a
      (∑ w : ZMod (3 ^ s),
        if syrSlicePi s F p w = 0 then 0
        else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ^ 2) / syrSlicePi s F p w) ≤
        C₃ * M_F / Real.sqrt (s : ℝ) := by
  obtain ⟨C₃, hC3, hbd⟩ := track_3_1_weighted_dft_collision_bound hdec_all
  refine ⟨C₃, hC3, fun c hc s hs => ?_⟩
  intro M F p M_F
  rw [show M_F = ∑ a ∈ F, syrSliceQ s F (syrTupleJointLaw s M) a from
        Finset.sum_congr rfl fun a _ => syrSliceQ_odd_c_eq c s M a hc F,
      ← Equiv.sum_comp (mulOddCEquiv c s hc)]
  have hsum_eq :
      (∑ w : ZMod (3 ^ s),
        if syrSlicePi s F p (mulOddCEquiv c s hc w) = 0 then 0
        else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ‖sliceDFT M (fun a => if a ∈ F then p a (mulOddCEquiv c s hc w) else 0) r‖ ^ 2) /
          syrSlicePi s F p (mulOddCEquiv c s hc w)) =
      ∑ w : ZMod (3 ^ s),
        if syrSlicePi s F (syrTupleJointLaw s M) w = 0 then 0
        else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ‖sliceDFT M (fun a => if a ∈ F then syrTupleJointLaw s M a w else 0) r‖ ^ 2) /
          syrSlicePi s F (syrTupleJointLaw s M) w :=
    Finset.sum_congr rfl fun w _ => by
      change (if syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w) = 0 then 0
        else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ‖sliceDFT M (fun a => if a ∈ F then syrTupleJointLawC c s M a ((c : ZMod (3 ^ s)) * w) else 0) r‖ ^ 2) /
          syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w)) = _
      rw [syrSlicePi_odd_c_mul c s M hc F w]; simp_rw [sliceDFT_odd_c_mul c s M _ hc F w]
  rw [hsum_eq]; exact hbd s hs

/-- Odd-`c` finite-`M` DFT inversion difference envelope matching `syrSliceDiffEnvelope`. -/
def syrSliceDiffEnvelopeC (c : ℤ) (s : ℕ) (w : ZMod (3 ^ s)) : ℝ :=
  (1 / ((3 * s + 1 : ℕ) : ℝ)) *
    ∑ r ∈ Finset.range (3 * s + 1),
      ‖sliceDFT (3 * s + 1)
          (fun a => if a ∈ canonicalDriftSlice s then syrTupleJointLawC c s (3 * s + 1) a w else 0) r -
        sliceDFT (3 * s + 1)
          (fun a => if a ∈ canonicalDriftSlice s
            then syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLawC c s (3 * s + 1)) a else 0) r *
          (stationarySyracuseMeasureC c s w : ℂ)‖

theorem syrSliceDiffEnvelopeC_mul (c : ℤ) (s : ℕ) (hc : c % 3 ≠ 0) (w : ZMod (3 ^ s)) :
    syrSliceDiffEnvelopeC c s ((c : ZMod (3 ^ s)) * w) = syrSliceDiffEnvelope s w := by
  unfold syrSliceDiffEnvelopeC syrSliceDiffEnvelope
  refine congrArg ((1 / ((3 * s + 1 : ℕ) : ℝ)) * ·) (Finset.sum_congr rfl fun r _ => ?_)
  rw [sliceDFT_odd_c_mul c s (3 * s + 1) r hc (canonicalDriftSlice s) w,
    sliceDFT_q_odd_c_eq c s (3 * s + 1) r hc (canonicalDriftSlice s),
    stationarySyracuseMeasureC_mul c s hc w]

/-- **Odd-`c` Stage V Critical-`L^p` Slice-Difference Envelope Decay (`p ∈ (1, 2)`).** -/
theorem odd_c_twisted_slice_diff_lp_envelope_decay
    (hdec_all : AllLevelTwistedFourierDecay) (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    let η : ℝ := (2 - p) / (4 * p ^ 2)
    ∃ C_env : ℝ, 0 < C_env ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 16 ≤ s →
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * syrSliceDiffEnvelopeC c s w) ^ p) ^ (1 / p) ≤
        C_env * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
  intro η
  obtain ⟨C_env, hCe, hbd⟩ := twisted_slice_diff_lp_envelope_decay hdec_all p hp1 hp2
  refine ⟨C_env, hCe, fun c hc s hs => ?_⟩
  have hrew : (∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * syrSliceDiffEnvelopeC c s (mulOddCEquiv c s hc w)) ^ p) =
      ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) ^ p :=
    Finset.sum_congr rfl fun w _ => by
      change ((3 : ℝ) ^ s * syrSliceDiffEnvelopeC c s ((c : ZMod (3 ^ s)) * w)) ^ p = _
      rw [syrSliceDiffEnvelopeC_mul c s hc w]
  rw [← Equiv.sum_comp (mulOddCEquiv c s hc), hrew]; exact hbd s hs

/-- **Odd-`c` Stage V Double-Exp Critical-`L^2` Envelope Decay (`p ∈ [3/2, 2)`).** -/
theorem odd_c_twisted_slice_diff_lp_envelope_double_exp (hdec2 : DoubleExpTwistedFourierDecay) :
    ∃ c_env : ℝ, 0 < c_env ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ p : ℝ, 3 / 2 ≤ p → p < 2 →
      let η : ℝ := (2 - p) / (4 * p ^ 2)
      ∀ s : ℕ, 16 ≤ s →
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          ((3 : ℝ) ^ s * syrSliceDiffEnvelopeC c s w) ^ p) ^ (1 / p) ≤
          Real.exp (Real.exp (c_env / (2 - p))) * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
  obtain ⟨c_env, hce, hbd⟩ := twisted_slice_diff_lp_envelope_double_exp hdec2
  refine ⟨c_env, hce, fun c hc p hp32 hp2 s hs => ?_⟩
  have hrew : (∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * syrSliceDiffEnvelopeC c s (mulOddCEquiv c s hc w)) ^ p) =
      ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) ^ p :=
    Finset.sum_congr rfl fun w _ => by
      change ((3 : ℝ) ^ s * syrSliceDiffEnvelopeC c s ((c : ZMod (3 ^ s)) * w)) ^ p = _
      rw [syrSliceDiffEnvelopeC_mul c s hc w]
  rw [← Equiv.sum_comp (mulOddCEquiv c s hc), hrew]; exact hbd p hp32 hp2 s hs

/-- **Principal `S3a` / `E02` Bundle 1 (`odd_c_twisted_fourier_and_modular_slice_transfer_core`):**
Universal odd-`c` (`c % 3 ≠ 0`) transfer of twisted Fourier decay, `3`-adic KL regularity,
Track 3.1 weighted DFT collision, modular slice `L log L` Orlicz uniform boundedness, stationary
`L^2` polynomial growth, double-exp `L^p`, and Stage V critical-`L^p` / double-exp `L^2`
slice-difference envelopes, with explicit `collatz_conjecture_closed = false`. -/
theorem odd_c_twisted_fourier_and_modular_slice_transfer_core :
    (∀ (c : ℤ) (N : ℕ) (ks : List ℕ), (∀ a ∈ ks, 1 ≤ a) →
      foldSyrZModC c N ks 0 = syracIterOffsetC (c : ZMod (3 ^ N)) (halfMod3Pow N) ks.reverse ∧
      foldSyrZModC c N ks 0 = (c : ZMod (3 ^ N)) * foldSyrZMod N ks 0) ∧
    (AllLevelTwistedFourierDecay → ∀ c : ℤ, c % 3 ≠ 0 → AllLevelTwistedFourierDecayC c) ∧
    (DoubleExpTwistedFourierDecay → ∀ c : ℤ, c % 3 ≠ 0 → DoubleExpTwistedFourierDecayC c) ∧
    (AllLevelTwistedFourierDecay → ∃ C_Orlicz : ℝ, 0 < C_Orlicz ∧
      ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
        let M := 3 * s + 1
        let F := canonicalDriftSlice s
        let p := syrTupleJointLawC c s M
        (∑ a ∈ F, syrSliceQ s F p a *
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
            f * Real.log (1 + f))) ≤ C_Orlicz) ∧
    (∃ C_2 : ℝ, 0 < C_2 ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ^ 2 ≤
        C_2 * ((s + 1 : ℕ) : ℝ) ^ 5) ∧
    (DoubleExpTwistedFourierDecay → ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (c : ℤ), c % 3 ≠ 0 → ∀ q₁ : ℝ, 3 / 2 ≤ q₁ → q₁ < 2 → ∀ s : ℕ, 1 ≤ s →
        (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ^ q₁ ≤
          Real.exp (Real.exp (c₂ / (2 - q₁)))) ∧
    (AllLevelTwistedFourierDecay → ∃ C_KL : ℝ, 0 < C_KL ∧
      ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
        syrUniformKL s (stationarySyracuseMeasureC c s) ≤ C_KL) ∧
    (AllLevelTwistedFourierDecay → ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
        let M := 3 * s + 1
        let F := canonicalDriftSlice s
        let p := syrTupleJointLawC c s M
        let M_F := ∑ a ∈ F, syrSliceQ s F p a
        (∑ w : ZMod (3 ^ s),
          if syrSlicePi s F p w = 0 then 0
          else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
            ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ^ 2) / syrSlicePi s F p w) ≤
          C₃ * M_F / Real.sqrt (s : ℝ)) ∧
    (AllLevelTwistedFourierDecay → ∀ p : ℝ, 1 < p → p < 2 →
      let η : ℝ := (2 - p) / (4 * p ^ 2)
      ∃ C_env : ℝ, 0 < C_env ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 16 ≤ s →
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          ((3 : ℝ) ^ s * syrSliceDiffEnvelopeC c s w) ^ p) ^ (1 / p) ≤
          C_env * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) ∧
    (DoubleExpTwistedFourierDecay → ∃ c_env : ℝ, 0 < c_env ∧
      ∀ (c : ℤ), c % 3 ≠ 0 → ∀ p : ℝ, 3 / 2 ≤ p → p < 2 →
        let η : ℝ := (2 - p) / (4 * p ^ 2)
        ∀ s : ℕ, 16 ≤ s →
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            ((3 : ℝ) ^ s * syrSliceDiffEnvelopeC c s w) ^ p) ^ (1 / p) ≤
            Real.exp (Real.exp (c_env / (2 - p))) * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun c N ks hpos => ⟨foldSyrZModC_zero_eq_offset_reverse c N ks hpos,
      foldSyrZModC_zero_eq_mul c N ks⟩,
   allLevelTwistedFourierDecay_transfer,
   doubleExpTwistedFourierDecay_transfer,
   odd_c_modular_slice_orlicz_uniform_bound,
   odd_c_stationary_l2_poly_bound,
   odd_c_stationary_lp_uniform_double_exp,
   odd_c_kl_regularity_of_twisted_fourier_decay,
   odd_c_track_3_1_weighted_dft_collision_bound,
   odd_c_twisted_slice_diff_lp_envelope_decay,
   odd_c_twisted_slice_diff_lp_envelope_double_exp,
   ⟨false, rfl⟩⟩

/-! ## 3. Signed-`ℤ` Odd-`c` Shortcut Map & Conditional Natural-Density-One Bridge (`1A-i`) -/

/-- Signed-`ℤ` odd-`c` shortcut map (prevents `ℕ` underflow for negative offsets such as `3x - 1`). -/
def collatzShortcutInt (c : ℤ) (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + c) / 2

/-- Infimum absolute value attained along the forward `collatzShortcutInt c` orbit of `n`. -/
def collatzOrbitAbsMinC (c : ℤ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ t : ℕ, ((collatzShortcutInt c)^[t] (n : ℤ)).natAbs = m}

/-- Exceptional set of positive integers whose odd-`c` orbit minimum absolute value exceeds `f n`. -/
def collatzExceptionalSetC (c : ℤ) (f : ℕ → ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ f n < (collatzOrbitAbsMinC c n : ℝ)}

/-- Odd-`c` analogue of `TaoTheorem13Harmonic` on signed-`ℤ` trajectories. -/
def TaoTheorem13HarmonicC (c : ℤ) : Prop :=
  ∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
    HasLogDensityZero (collatzExceptionalSetC c f)

/-- Every finite cycle of `collatzShortcutInt c` eventually lies strictly below every diverging `f`. -/
theorem finite_cycle_absMin_eventually_lt (c : ℤ) (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (B : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → collatzOrbitAbsMinC c n ≤ B → (collatzOrbitAbsMinC c n : ℝ) < f n := by
  rw [Filter.tendsto_atTop_atTop] at hf
  obtain ⟨N₀, hN₀⟩ := hf ((B : ℝ) + 1)
  exact ⟨N₀, fun n hn hB => by
    have hBR : (collatzOrbitAbsMinC c n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith [hN₀ n hn]⟩

/-- Conditional `1A-i` closure bridge: pairs `TaoTheorem13HarmonicC c` with any log-to-shell
transfer hypothesis (discharged unconditionally for `c = +1` in `Tier3BTwistedTaoClosure`) to obtain
`HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne` for every diverging `f`. -/
theorem odd_c_conditional_nat_density_one_closure_core
    (c : ℤ) (_hodd : Odd c) (_hc3 : c % 3 ≠ 0)
    (htao_c : TaoTheorem13HarmonicC c)
    (hshell_transfer : ∀ g : ℕ → ℝ, Filter.Tendsto g Filter.atTop Filter.atTop →
      HasLogDensityZero (collatzExceptionalSetC c g) →
      HasDyadicShellDecay (collatzExceptionalSetC c g))
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasDyadicShellDecay (collatzExceptionalSetC c f) ∧
      HasNaturalDensityZero (collatzExceptionalSetC c f) ∧
      HasNatDensityOne (fun n => (collatzOrbitAbsMinC c n : ℝ) < f n) ∧
      (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hdec_f : HasDyadicShellDecay (collatzExceptionalSetC c f) :=
    hshell_transfer f hf (htao_c f hf)
  have hnat0_f : HasNaturalDensityZero (collatzExceptionalSetC c f) :=
    dyadic_shell_decay_implies_natural_density_zero _ hdec_f
  have hf1 : Filter.Tendsto (fun n : ℕ => f n - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at hf ⊢
    intro B
    obtain ⟨N₀, hN₀⟩ := hf (B + 1)
    exact ⟨N₀, fun n hn => by linarith [hN₀ n hn]⟩
  have hnat0_f1 : HasNaturalDensityZero (collatzExceptionalSetC c (fun n => f n - 1)) :=
    dyadic_shell_decay_implies_natural_density_zero _ (hshell_transfer _ hf1 (htao_c _ hf1))
  have hnat1 : HasNatDensityOne (fun n => (collatzOrbitAbsMinC c n : ℝ) < f n) := by
    unfold HasNatDensityOne
    unfold HasNaturalDensityZero at hnat0_f1
    refine squeeze_zero (fun _ => by unfold natDensity; positivity) (fun N => ?_) hnat0_f1
    unfold natDensity natCount
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.mpr ?_
    rw [Finset.card_filter, Finset.card_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      refine ⟨(Finset.mem_Ico.mp hn).1, ?_⟩
      have hge : f n ≤ (collatzOrbitAbsMinC c n : ℝ) := le_of_not_gt h1
      linarith
    · exact Nat.zero_le _
    · exact le_rfl
  exact ⟨hdec_f, hnat0_f, hnat1, ⟨false, rfl⟩⟩

end
end PostTaoBridge.OddCModularTwistedTransferCore

-- APAF Bioinformatics | OddCModularTwistedTransferCore.lean | Approved | 2026-12-23
