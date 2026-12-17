/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore

/-!
# Ladder-Lock Congruence, `ZMod` `q`-Duality, Path-Space Chernoff, & Greedy Base (`Track 39A` Part 1)

Modular foundation for Track 39A on top of `TopologicalMoatAndThreeAdicEscapeCore`:

1. **`threeFreePart`, `ladderKey`, & `stubborn_next_slice_exact_ladder_lock`:**
   From every `IsStubbornState L ξ r a` (`s₀ ≠ 0`, `3 * (r + 1) ≤ L`), every step `b ≤ 3`
   preserves `(3 : ℤ)^b * s_{r+1}(a + b) = s_r(a)`, locking `threeFreePart` and `a + v₃(s)`.
2. **`stubborn_q_duality_and_q0_burnin_cap`:**
   Exact congruence `(3 : ℤ) ^ (a + 1 + v) * u = (2 : ℤ) ^ (L - 3 * r) * q + srem L ξ`:
   `q = 0` forces `3^(a + 1 + v) ≤ |srem L ξ|`, while `q ≠ 0` forces `160 * |q| ≤ 3^(a + 1) + 160`.
3. **`tailPathSum`, `pathA`, & `cramer_left_tail_chernoff_91_100`:**
   Recursive `(Fin k → Fin 4)` path-sum equivalence with `tiltedSliceMass` and pure rational
   Chernoff left-tail bound `((137 / 200) ^ 3 * √8) ≤ 91 / 100`.
4. **`greedyNSCount`, `nsSlices`, & `nsSlices_le_three_mul_greedy_add_two`:**
   Greedy `3`-spaced non-stubborn slice counter dominating `nsSlices`.
-/

namespace CollatzAnalytic.LadderLockPathAndZ3DualityBase

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore
open CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore

private instance instNeZeroTwoPowLLPB (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Signed `3`-Free Cofactor & Unconditional Stubborn Ladder-Lock -/

/-- Exact signed `3`-free part `s / 3^(v₃(|s|))`. -/
def threeFreePart (s : ℤ) : ℤ :=
  s / (3 : ℤ) ^ padicValNat 3 s.natAbs

/-- Unique `(a_R, u)` ladder key at `(r, a)`. -/
noncomputable def ladderKey (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) : ℕ × ℤ :=
  let s := srem (L - 3 * r) (proj3Residue L ξ r a)
  (a + padicValNat 3 s.natAbs, threeFreePart s)

private lemma llock_three_pow_v3_dvd {s : ℤ} (hs : s ≠ 0) :
    (3 : ℤ) ^ padicValNat 3 s.natAbs ∣ s := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn : s.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs
  have hnat : 3 ^ padicValNat 3 s.natAbs ∣ s.natAbs := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le hn).mpr le_rfl
  exact Int.dvd_natAbs.mp (by exact_mod_cast hnat)

lemma threeFreePart_spec {s : ℤ} (hs : s ≠ 0) :
    (3 : ℤ) ^ padicValNat 3 s.natAbs * threeFreePart s = s ∧
    threeFreePart s ≠ 0 ∧ (threeFreePart s).natAbs % 3 ≠ 0 ∧
    (threeFreePart s).natAbs = cofactor3 s.natAbs := by
  have hdvd := llock_three_pow_v3_dvd hs
  have hmul : (3 : ℤ) ^ padicValNat 3 s.natAbs * threeFreePart s = s := by
    unfold threeFreePart; exact Int.mul_ediv_cancel' hdvd
  have hne : threeFreePart s ≠ 0 := fun h0 => hs (by rw [← hmul, h0, mul_zero])
  have hnat_mul : 3 ^ padicValNat 3 s.natAbs * (threeFreePart s).natAbs = s.natAbs := by
    have := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul, Int.natAbs_pow] at this
    simpa using this
  have hcof : (threeFreePart s).natAbs = cofactor3 s.natAbs := by
    unfold cofactor3
    exact Nat.eq_div_of_mul_eq_right (pow_ne_zero _ (by decide)) hnat_mul
  have hndiv3 : (threeFreePart s).natAbs % 3 ≠ 0 := by
    intro hmod
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hsucc : 3 ^ (padicValNat 3 s.natAbs + 1) ∣ s.natAbs := ⟨q, by
      calc s.natAbs = 3 ^ padicValNat 3 s.natAbs * (threeFreePart s).natAbs := hnat_mul.symm
        _ = 3 ^ padicValNat 3 s.natAbs * (3 * q) := by rw [hq]
        _ = 3 ^ (padicValNat 3 s.natAbs + 1) * q := by rw [pow_succ]; ring⟩
    have hle : padicValNat 3 s.natAbs + 1 ≤ padicValNat 3 s.natAbs := by
      rw [Nat.padicValNat_def] at hsucc ⊢
      exact (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hs)).mp hsucc
    omega
  exact ⟨hmul, hne, hndiv3, hcof⟩

private lemma llock_padicValNat_three_pow_mul {u : ℤ} (hu : u ≠ 0) (hu3 : u.natAbs % 3 ≠ 0) (k : ℕ) :
    padicValNat 3 ((3 : ℤ) ^ k * u).natAbs = k := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hprod : ((3 : ℤ) ^ k * u).natAbs = 3 ^ k * u.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hne : ((3 : ℤ) ^ k * u).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero (by positivity) hu)
  have hge : k ≤ padicValNat 3 ((3 : ℤ) ^ k * u).natAbs := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le hne).mp ⟨u.natAbs, hprod⟩
  have hlt : ¬ (k + 1 ≤ padicValNat 3 ((3 : ℤ) ^ k * u).natAbs) := fun hge1 => by
    rw [Nat.padicValNat_def] at hge1
    rcases (multiplicity_dvd_iff_le hne).mpr hge1 with ⟨q, hq⟩
    rw [hprod, pow_succ, mul_assoc] at hq
    have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) k) hq
    exact hu3 (Nat.mod_eq_zero_of_dvd ⟨q, hmul⟩)
  omega

private lemma llock_eq_of_dvd_mul_pow2 {M k : ℕ} {t s' u : ℤ}
    (hdiv : (2 : ℤ) ^ M ∣ (3 : ℤ) ^ k * (t - s')) (ht_le : |t| ≤ |u|)
    (h160 : 160 * |u| ≤ 8 * (2 : ℤ) ^ M) (hs'_le : 2 * |s'| ≤ (2 : ℤ) ^ M) : s' = t := by
  have hdvd_nat : 2 ^ M ∣ 3 ^ k * (t - s').natAbs := by
    have hZ : ((2 ^ M : ℕ) : ℤ) ∣ (((3 ^ k * (t - s').natAbs : ℕ) : ℤ)) := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.dvd_natAbs.mpr hdiv
    exact_mod_cast hZ
  have hdvd : (2 : ℤ) ^ M ∣ t - s' := by
    have := ((by decide : Nat.Coprime 2 3).pow M k).dvd_of_dvd_mul_left hdvd_nat
    exact Int.dvd_natAbs.mp (by exact_mod_cast this)
  have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
  have hlt : |t - s'| < (2 : ℤ) ^ M := by have := abs_sub t s'; linarith
  rcases hdvd with ⟨m, hm⟩
  by_cases hm0 : m = 0
  · subst hm0; simp only [mul_zero] at hm; exact (eq_of_sub_eq_zero hm).symm
  · exfalso
    have hge : (2 : ℤ) ^ M ≤ |t - s'| := by
      rw [hm, abs_mul, abs_of_pos h2M_pos]; exact le_mul_of_one_le_right h2M_pos.le (Int.one_le_abs hm0)
    linarith

/-- **Unconditional Stubborn Next-Slice Ladder-Lock (`Track 39A`):**
Every `IsStubbornState L ξ r a` (`s₀ ≠ 0`, `3 * (r + 1) ≤ L`) locks `(3 : ℤ)^b * s₁ = s₀` across all
steps `b ≤ 3`, keeping `a + padicValNat 3 s.natAbs` and `threeFreePart s` invariant until an exit. -/
theorem stubborn_next_slice_exact_ladder_lock {L r a b : ℕ} (hrL1 : 3 * (r + 1) ≤ L) (hb : b ≤ 3)
    (ξ : ZMod (2 ^ L)) (hstub : IsStubbornState L ξ r a)
    (hne : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0) :
    let M₀ := L - 3 * r
    let M₁ := L - 3 * (r + 1)
    let s₀ := srem M₀ (proj3Residue L ξ r a)
    let s₁ := srem M₁ (proj3Residue L ξ (r + 1) (a + b))
    (3 : ℤ) ^ b * s₁ = s₀ ∧ s₁ ≠ 0 ∧ b ≤ padicValNat 3 s₀.natAbs ∧
    padicValNat 3 s₁.natAbs = padicValNat 3 s₀.natAbs - b ∧
    threeFreePart s₁ = threeFreePart s₀ ∧
    ladderKey L ξ (r + 1) (a + b) = ladderKey L ξ r a := by
  intro M₀ M₁ s₀ s₁
  have hbox : 160 * |s₀| ≤ (2 : ℤ) ^ M₀ := hstub.2.1
  have h81 : (81 : ℤ) ∣ s₀ := hstub.2.2.1
  have h3b_dvd : (3 : ℤ) ^ b ∣ s₀ := by
    have h81_pow : (3 : ℤ) ^ b ∣ (81 : ℤ) := by
      have : b ≤ 4 := by omega
      have hdiv : 3 ^ b ∣ 3 ^ 4 := Nat.pow_dvd_pow 3 this
      exact_mod_cast hdiv
    exact dvd_trans h81_pow h81
  rcases h3b_dvd with ⟨t, ht⟩
  have ht_eq : (3 : ℤ) ^ b * t = s₀ := ht.symm
  have ht_abs : |t| ≤ |s₀| := by
    have h3 : (1 : ℤ) ≤ (3 : ℤ) ^ b := by exact_mod_cast Nat.one_le_pow b 3 (by decide)
    calc |t| = 1 * |t| := (one_mul _).symm
      _ ≤ (3 : ℤ) ^ b * |t| := mul_le_mul_of_nonneg_right h3 (abs_nonneg t)
      _ = |s₀| := by rw [← ht_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ b)]
  have h2pow : (2 : ℤ) ^ M₀ = 8 * (2 : ℤ) ^ M₁ := by
    rw [show M₀ = M₁ + 3 by dsimp [M₀, M₁]; omega, pow_add]; ring
  have hdiv : (2 : ℤ) ^ M₁ ∣ (3 : ℤ) ^ b * (t - s₁) := by
    rw [show (3 : ℤ) ^ b * (t - s₁) = s₀ - (3 : ℤ) ^ b * s₁ by rw [← ht_eq]; ring]
    exact proj3Residue_step_congruence hrL1 ξ
  have hs1_eq_t : s₁ = t := llock_eq_of_dvd_mul_pow2 hdiv ht_abs (by rw [← h2pow]; exact hbox)
    (abs_two_mul_srem_le M₁ (proj3Residue L ξ (r + 1) (a + b)))
  have hprod : (3 : ℤ) ^ b * s₁ = s₀ := by rw [hs1_eq_t, ht_eq]
  have hs1_ne : s₁ ≠ 0 := fun h0 => hne (by change s₀ = 0; rw [← hprod, h0, mul_zero])
  rcases threeFreePart_spec hs1_ne with ⟨hmul1, hu1_ne, hu1_3, _⟩
  let v₁ := padicValNat 3 s₁.natAbs
  let u₁ := threeFreePart s₁
  have hs0_form : s₀ = (3 : ℤ) ^ (b + v₁) * u₁ := by
    rw [← hprod, pow_add, mul_assoc, hmul1]
  have hv0_eq : padicValNat 3 s₀.natAbs = b + v₁ := by
    rw [hs0_form]
    exact llock_padicValNat_three_pow_mul hu1_ne hu1_3 (b + v₁)
  have htf_eq : threeFreePart s₁ = threeFreePart s₀ := by
    unfold threeFreePart
    change u₁ = s₀ / (3 : ℤ) ^ padicValNat 3 s₀.natAbs
    rw [hv0_eq, hs0_form]
    have hpos : (3 : ℤ) ^ (b + v₁) ≠ 0 := by positivity
    rw [mul_comm, Int.mul_ediv_cancel _ hpos]
  have hkey : ladderKey L ξ (r + 1) (a + b) = ladderKey L ξ r a := by
    unfold ladderKey
    change (a + b + v₁, threeFreePart s₁) = (a + padicValNat 3 s₀.natAbs, threeFreePart s₀)
    rw [hv0_eq, htf_eq, add_assoc]
  exact ⟨hprod, hs1_ne, by omega, by omega, htf_eq, hkey⟩

/-! ## 2. Exact `ZMod` `q`-Duality & `q = 0` Burn-In Elimination -/

private lemma llock_proj3_dvd_srem {L r : ℕ} (hrL : 3 * r ≤ L) (a : ℕ) (ξ : ZMod (2 ^ L)) :
    (2 : ℤ) ^ (L - 3 * r) ∣ (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L ξ r a) - srem L ξ := by
  let M := L - 3 * r
  let f : ZMod (2 ^ L) →+* ZMod (2 ^ M) := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M))
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ M)).mp ?_
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, srem_cast_zmod]
  have hf_xi : ((srem L ξ : ℤ) : ZMod (2 ^ M)) = f ξ := by
    calc ((srem L ξ : ℤ) : ZMod (2 ^ M)) = f ((srem L ξ : ℤ) : ZMod (2 ^ L)) := (map_intCast f _).symm
      _ = f ξ := by rw [srem_cast_zmod]
  have hinv := threeStep_castHom_inv3 (Nat.sub_le L (3 * r))
  have hcast : ((3 : ZMod (2 ^ M)) ^ (a + 1)) * proj3Residue L ξ r a = f ξ := by
    unfold proj3Residue
    change ((3 : ZMod (2 ^ M)) ^ (a + 1)) * f (ξ * (inv3ZMod L) ^ (a + 1)) = f ξ
    rw [map_mul, map_pow, hinv]
    calc (3 : ZMod (2 ^ M)) ^ (a + 1) * (f ξ * (inv3ZMod M) ^ (a + 1))
        = f ξ * ((3 : ZMod (2 ^ M)) ^ (a + 1) * (inv3ZMod M) ^ (a + 1)) := by ring
      _ = f ξ := by rw [inv3_pow_cancel, mul_one]
  rw [hcast, hf_xi, sub_self]

/-- **Exact `q`-Duality & `q = 0` Burn-In Extinction (`Track 39A`):**
Every `s := srem (L - 3*r) (proj3Residue L ξ r a) ≠ 0` inside `160 * |s| ≤ 2^(L - 3*r)` satisfies
`(3 : ℤ)^(a + 1 + v) * threeFreePart s = 2^(L - 3*r) * q + srem L ξ`: `q = 0` unconditionally forces
`3^(a + 1 + v) ≤ |srem L ξ|` (killing `DE-0104(1)` burn-in), while `q ≠ 0` forces `160 * |q| ≤ 3^(a + 1) + 160`. -/
theorem stubborn_q_duality_and_q0_burnin_cap {L r a : ℕ} (hrL : 3 * r ≤ L) (ξ : ZMod (2 ^ L))
    (hs_ne : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0)
    (hbox : 160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r)) :
    let M := L - 3 * r
    let s := srem M (proj3Residue L ξ r a)
    let v := padicValNat 3 s.natAbs
    let u := threeFreePart s
    ∃! q : ℤ,
      (3 : ℤ) ^ (a + 1 + v) * u = (2 : ℤ) ^ M * q + srem L ξ ∧
      (q = 0 → (3 : ℤ) ^ (a + 1 + v) ≤ |srem L ξ|) ∧
      (q ≠ 0 → (3 : ℤ) ^ (a + 1 + v) ∣ (2 : ℤ) ^ M * q + srem L ξ ∧
        (|srem L ξ| < (2 : ℤ) ^ M → 160 * |q| ≤ (3 : ℤ) ^ (a + 1) + 160)) := by
  intro M s v u
  rcases threeFreePart_spec hs_ne with ⟨hmul, hu_ne, _, _⟩
  have hprod_eq : (3 : ℤ) ^ (a + 1 + v) * u = (3 : ℤ) ^ (a + 1) * s := by
    rw [pow_add, mul_assoc, hmul]
  rcases llock_proj3_dvd_srem hrL a ξ with ⟨q, hq⟩
  have hmain : (3 : ℤ) ^ (a + 1 + v) * u = (2 : ℤ) ^ M * q + srem L ξ := by
    rw [hprod_eq]; linarith
  refine ⟨q, ⟨hmain, ?_, ?_⟩, fun q' hq' => ?_⟩
  · intro hq0
    have hq0_eq : (3 : ℤ) ^ (a + 1 + v) * u = srem L ξ := by rw [hmain, hq0, mul_zero, zero_add]
    have hu_abs1 : (1 : ℤ) ≤ |u| := Int.one_le_abs hu_ne
    calc (3 : ℤ) ^ (a + 1 + v) = (3 : ℤ) ^ (a + 1 + v) * 1 := (mul_one _).symm
      _ ≤ (3 : ℤ) ^ (a + 1 + v) * |u| := mul_le_mul_of_nonneg_left hu_abs1 (by positivity)
      _ = |srem L ξ| := by rw [← hq0_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a + 1 + v))]
  · intro _
    refine ⟨⟨u, hmain.symm⟩, fun hxi => ?_⟩
    have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
    have hq_mul : (2 : ℤ) ^ M * q = (3 : ℤ) ^ (a + 1) * s - srem L ξ := by linarith [hprod_eq, hmain]
    have h2M_abs : 160 * ((2 : ℤ) ^ M * |q|) ≤ (2 : ℤ) ^ M * ((3 : ℤ) ^ (a + 1) + 160) := by
      have habs : (2 : ℤ) ^ M * |q| ≤ (3 : ℤ) ^ (a + 1) * |s| + |srem L ξ| := by
        calc (2 : ℤ) ^ M * |q| = |(2 : ℤ) ^ M * q| := by rw [abs_mul, abs_of_pos h2M_pos]
          _ = |(3 : ℤ) ^ (a + 1) * s - srem L ξ| := by rw [hq_mul]
          _ ≤ |(3 : ℤ) ^ (a + 1) * s| + |srem L ξ| := abs_sub _ _
          _ = (3 : ℤ) ^ (a + 1) * |s| + |srem L ξ| := by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a + 1))]
      have h3_hbox := mul_le_mul_of_nonneg_left hbox (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a + 1))
      nlinarith
    exact le_of_mul_le_mul_left (by linarith : (2 : ℤ) ^ M * (160 * |q|) ≤ (2 : ℤ) ^ M * ((3 : ℤ) ^ (a + 1) + 160)) h2M_pos
  · have h2M_ne : (2 : ℤ) ^ M ≠ 0 := by positivity
    exact eq_of_sub_eq_zero (mul_left_cancel₀ h2M_ne (by linarith [hq'.1]))

/-! ## 3. Suffix Path Space `tailPathSum`, Chernoff `91 / 100`, & Greedy Base -/

/-- Exact recursive suffix path sum over `(Fin k → Fin 4)` weighted by `tiltedStepMat`. -/
noncomputable def tailPathSum (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, ((Fin k → Fin 4) → ℝ) → ℝ
  | 0, _, _, f => f Fin.elim0
  | k + 1, r, a, f =>
      ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) *
        tailPathSum L ξ k (r + 1) (a + b.1) (fun ω => f (Fin.cons b ω))

/-- Sequence of `a`-coordinates along a path `ω : Fin k → Fin 4` starting from `a₀`. -/
def pathA (a₀ : ℕ) : ∀ {k : ℕ}, (Fin k → Fin 4) → ℕ → ℕ
  | _, _, 0 => a₀
  | 0, _, _ + 1 => a₀
  | k + 1, ω, j + 1 => pathA (a₀ + (ω 0).1) (Fin.tail ω) j

lemma pathA_succ_apply {k : ℕ} (a₀ : ℕ) (ω : Fin (k + 1) → Fin 4) (j : ℕ) :
    pathA a₀ ω (j + 1) = pathA (a₀ + (ω 0).1) (Fin.tail ω) j := rfl

lemma pathA_final_cons {k : ℕ} (a₀ : ℕ) (b : Fin 4) (ω : Fin k → Fin 4) :
    pathA a₀ (Fin.cons b ω) (k + 1) = pathA (a₀ + b.1) ω k := by
  rw [pathA_succ_apply, Fin.cons_zero, Fin.tail_cons]

lemma pathA_mono_step {k : ℕ} (a₀ : ℕ) (ω : Fin k → Fin 4) :
    ∀ j : ℕ, j < k → pathA a₀ ω j ≤ pathA a₀ ω (j + 1) ∧ pathA a₀ ω (j + 1) ≤ pathA a₀ ω j + 3 := by
  induction k generalizing a₀ with
  | zero => intro j hj; omega
  | succ k ih =>
      intro j hj
      cases j with
      | zero =>
          simp only [pathA]
          have hb : (ω 0).1 ≤ 3 := Nat.lt_succ_iff.mp (ω 0).2
          omega
      | succ j' =>
          rw [pathA_succ_apply, pathA_succ_apply]
          exact ih (a₀ + (ω 0).1) (Fin.tail ω) j' (by omega)

lemma pathA_mono {k : ℕ} (a₀ : ℕ) (ω : Fin k → Fin 4) :
    ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ ≤ k → pathA a₀ ω j₁ ≤ pathA a₀ ω j₂ := by
  intro j₁ j₂ h12
  induction h12 with
  | refl => intro _; exact le_rfl
  | @step m _ ih =>
      intro hm
      exact (ih (by omega)).trans (pathA_mono_step a₀ ω m (by omega)).1

lemma pathA_le_add_three_mul {k : ℕ} (a₀ : ℕ) (ω : Fin k → Fin 4) :
    ∀ j ≤ k, pathA a₀ ω j ≤ a₀ + 3 * j := by
  intro j hj
  induction j with
  | zero => simp [pathA]
  | succ j ih =>
      have h1 := ih (by omega)
      have h2 := (pathA_mono_step a₀ ω j (by omega)).2
      omega

lemma pathA_add_three_apply {k : ℕ} (a₀ : ℕ) (ω : Fin (k + 3) → Fin 4) (j : ℕ) :
    pathA a₀ ω (j + 3) =
      pathA (a₀ + (ω 0).1 + (ω ⟨1, by omega⟩).1 + (ω ⟨2, by omega⟩).1)
        (fun i : Fin k => ω ⟨i.1 + 3, by omega⟩) j := by
  have h1 := pathA_succ_apply a₀ ω (j + 2)
  have h2 := pathA_succ_apply (a₀ + (ω 0).1) (Fin.tail ω) (j + 1)
  have h3 := pathA_succ_apply (a₀ + (ω 0).1 + (Fin.tail ω 0).1) (Fin.tail (Fin.tail ω)) j
  have h01 : Fin.tail ω 0 = ω ⟨1, by omega⟩ := rfl
  have h02 : Fin.tail (Fin.tail ω) 0 = ω ⟨2, by omega⟩ := rfl
  have htail : Fin.tail (Fin.tail (Fin.tail ω)) = fun i : Fin k => ω ⟨i.1 + 3, by omega⟩ := by
    ext i; rfl
  rw [h1, h2, h3, h01, h02, htail]

lemma tailPathSum_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, ∀ f : (Fin k → Fin 4) → ℝ, (∀ ω, 0 ≤ f ω) → 0 ≤ tailPathSum L ξ k r a f
  | 0, _, _, _f, hf => hf Fin.elim0
  | k + 1, r, a, f, hf =>
      Finset.sum_nonneg fun b _ => mul_nonneg (tiltedStepMat_nonneg L ξ r a (a + b.1))
        (tailPathSum_nonneg L ξ k (r + 1) (a + b.1) _ (fun ω => hf (Fin.cons b ω)))

lemma tailPathSum_le_of_le (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, ∀ f g : (Fin k → Fin 4) → ℝ, (∀ ω, f ω ≤ g ω) →
      tailPathSum L ξ k r a f ≤ tailPathSum L ξ k r a g
  | 0, _, _, _f, _g, hfg => hfg Fin.elim0
  | k + 1, r, a, f, g, hfg =>
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
        (tailPathSum_le_of_le L ξ k (r + 1) (a + b.1) _ _ (fun ω => hfg (Fin.cons b ω)))
        (tiltedStepMat_nonneg L ξ r a (a + b.1))

lemma tailPathSum_add (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, ∀ f g : (Fin k → Fin 4) → ℝ,
      tailPathSum L ξ k r a (fun ω => f ω + g ω) =
        tailPathSum L ξ k r a f + tailPathSum L ξ k r a g
  | 0, _, _, _, _ => rfl
  | k + 1, r, a, f, g => by
      simp only [tailPathSum, tailPathSum_add, mul_add, Finset.sum_add_distrib]

lemma tailPathSum_const_mul (L : ℕ) (ξ : ZMod (2 ^ L)) (c : ℝ) :
    ∀ k r a : ℕ, ∀ f : (Fin k → Fin 4) → ℝ,
      tailPathSum L ξ k r a (fun ω => c * f ω) = c * tailPathSum L ξ k r a f
  | 0, _, _, _ => rfl
  | k + 1, r, a, f => by
      simp only [tailPathSum, tailPathSum_const_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring

lemma tiltedStepMat_sum_fin4_eq_range {L r a : ℕ} (ξ : ZMod (2 ^ L)) (ha : a ≤ 3 * r)
    (g : ℕ → ℝ) :
    ∑ a' ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a' * g a' =
      ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * g (a + b.1) := by
  have himg : ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * g (a + b.1) =
      ∑ a' ∈ Finset.univ.image (fun b : Fin 4 => a + b.1), tiltedStepMat L ξ r a a' * g a' :=
    (Finset.sum_image (f := fun a' => tiltedStepMat L ξ r a a' * g a')
      (fun b₁ _ b₂ _ h => Fin.ext (by omega))).symm
  have hsub : Finset.univ.image (fun b : Fin 4 => a + b.1) ⊆ Finset.range (3 * (r + 1) + 1) :=
    Finset.image_subset_iff.mpr fun b _ => Finset.mem_range.mpr (by have := b.2; omega)
  rw [himg, ← Finset.sum_subset hsub]
  intro a' _ hnot
  have hlt_or_gt : a' < a ∨ a + 3 < a' := by
    by_contra hcon
    push Not at hcon
    let bt : Fin 4 := ⟨a' - a, by omega⟩
    exact hnot (Finset.mem_image.mpr ⟨bt, Finset.mem_univ _, by change a + (a' - a) = a'; omega⟩)
  rw [tiltedStepMat_eq_zero_of_out ξ hlt_or_gt, zero_mul]

lemma tiltedKStepRowSum_eq_tailPathSum (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, a ≤ 3 * r → tiltedKStepRowSum L ξ r k a = tailPathSum L ξ k r a (fun _ => 1)
  | 0, _, _, _ => rfl
  | k + 1, r, a, ha => by
      change ∑ a' ∈ Finset.range (3 * (r + 1) + 1),
          tiltedStepMat L ξ r a a' * tiltedKStepRowSum L ξ (r + 1) k a' =
        ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * tailPathSum L ξ k (r + 1) (a + b.1) (fun _ => 1)
      rw [tiltedStepMat_sum_fin4_eq_range ξ ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [tiltedKStepRowSum_eq_tailPathSum L ξ k (r + 1) (a + b.1) (by have := b.2; omega)]

lemma tiltedSliceMass_eq_tailPathSum (L : ℕ) (ξ : ZMod (2 ^ L)) (R : ℕ) :
    tiltedSliceMass L ξ R = tailPathSum L ξ R 0 0 (fun _ => 1) := by
  have h := tiltedSliceMass_add_kstep L ξ R 0
  rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton] at h
  have hdp0 : tiltedDPBlock L ξ 0 0 = 1 := rfl
  rw [h, hdp0, one_mul, tiltedKStepRowSum_eq_tailPathSum L ξ R 0 0 (by omega)]

private lemma tiltedStepMat_weighted_half_sum (L r a : ℕ) (ξ : ZMod (2 ^ L)) :
    ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * (1 / 2 : ℝ) ^ b.1 ≤
      (cramerQ0 + cramerP0 / 2) ^ 3 := by
  have hpt : ∀ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * (1 / 2 : ℝ) ^ b.1 =
      ∑ t : Bool × Bool × Bool,
        (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ bitWeight3 t.1 t.2.1 t.2.2 = b.1
          then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 * (1 / 2 : ℝ) ^ bitWeight3 t.1 t.2.1 t.2.2 else 0) := by
    intro b; unfold tiltedStepMat; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hiff : (blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a + b.1) ↔
        (blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ bitWeight3 t.1 t.2.1 t.2.2 = b.1) :=
      ⟨fun ⟨hv, hb⟩ => ⟨hv, by omega⟩, fun ⟨hv, hb⟩ => ⟨hv, by omega⟩⟩
    by_cases h1 : blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ bitWeight3 t.1 t.2.1 t.2.2 = b.1
    · have h2 := hiff.mpr h1
      split_ifs
      exact congrArg (fun k => tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 * (1 / 2 : ℝ) ^ k) h1.2.symm
    · have h2 : ¬ (blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a + b.1) :=
        fun h => h1 (hiff.mp h)
      split_ifs
      exact zero_mul _
  simp_rw [hpt]
  rw [Finset.sum_comm]
  have hp0 : 0 ≤ cramerP0 := cramerP0_pos.le
  have hq0 : 0 ≤ cramerQ0 := cramerQ0_pos.le
  have hbw_sum : ∀ t : Bool × Bool × Bool,
      (∑ b : Fin 4, if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ bitWeight3 t.1 t.2.1 t.2.2 = b.1
        then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 * (1 / 2 : ℝ) ^ bitWeight3 t.1 t.2.1 t.2.2 else 0) ≤
      cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
        (1 / 2 : ℝ) ^ bitWeight3 t.1 t.2.1 t.2.2 := fun t => by
    have hbw3 : bitWeight3 t.1 t.2.1 t.2.2 < 4 := by
      unfold bitWeight3; cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> decide
    let bt : Fin 4 := ⟨bitWeight3 t.1 t.2.1 t.2.2, hbw3⟩
    have hpq_nn : 0 ≤ cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) :=
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq0 _)
    have hle : tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 ≤
        cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) := by
      unfold tiltedBlockWeight
      exact (mul_le_mul_of_nonneg_left (blockWeight_le_one L ξ r a t.1 t.2.1 t.2.2) hpq_nn).trans_eq (mul_one _)
    by_cases hv : blockValid3 r a t.1 t.2.1 t.2.2 = true
    · rw [Finset.sum_eq_single bt]
      · simp only [bt, hv, and_self, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right hle (pow_nonneg (by norm_num) _)
      · intro b _ hne; have : bitWeight3 t.1 t.2.1 t.2.2 ≠ b.1 := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ bt) h
    · simp only [hv, Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero]
      exact mul_nonneg hpq_nn (pow_nonneg (by norm_num) _)
  have hpoly : ∑ t : Bool × Bool × Bool,
      cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
        (1 / 2 : ℝ) ^ bitWeight3 t.1 t.2.1 t.2.2 = (cramerQ0 + cramerP0 / 2) ^ 3 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight3]
    norm_num; ring
  exact (Finset.sum_le_sum fun t _ => hbw_sum t).trans_eq hpoly

private lemma tailPathSum_half_exp_le (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r a : ℕ, tailPathSum L ξ k r a (fun ω => (1 / 2 : ℝ) ^ pathA a ω k) ≤
      (1 / 2 : ℝ) ^ a * ((cramerQ0 + cramerP0 / 2) ^ 3) ^ k
  | 0, _, a => by simp [tailPathSum, pathA]
  | k + 1, r, a => by
      simp only [tailPathSum]
      have hstep : ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) *
            tailPathSum L ξ k (r + 1) (a + b.1) (fun ω => (1 / 2 : ℝ) ^ pathA a (Fin.cons b ω) (k + 1)) ≤
          ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) *
            ((1 / 2 : ℝ) ^ (a + b.1) * ((cramerQ0 + cramerP0 / 2) ^ 3) ^ k) := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (tiltedStepMat_nonneg _ _ _ _ _)
        simp_rw [pathA_final_cons]
        exact tailPathSum_half_exp_le L ξ k (r + 1) (a + b.1)
      have hfac : ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) *
            ((1 / 2 : ℝ) ^ (a + b.1) * ((cramerQ0 + cramerP0 / 2) ^ 3) ^ k) =
          (1 / 2 : ℝ) ^ a * ((cramerQ0 + cramerP0 / 2) ^ 3) ^ k *
            ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * (1 / 2 : ℝ) ^ b.1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by rw [pow_add]; ring
      refine hstep.trans (hfac ▸ ?_)
      have hcp := cramerP0_pos
      have hcq := cramerQ0_pos
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ a * ((cramerQ0 + cramerP0 / 2) ^ 3) ^ k := by positivity
      calc (1 / 2 : ℝ) ^ a * ((cramerQ0 + cramerP0 / 2) ^ 3) ^ k *
            ∑ b : Fin 4, tiltedStepMat L ξ r a (a + b.1) * (1 / 2 : ℝ) ^ b.1
          ≤ (1 / 2 : ℝ) ^ a * ((cramerQ0 + cramerP0 / 2) ^ 3) ^ k * (cramerQ0 + cramerP0 / 2) ^ 3 :=
            mul_le_mul_of_nonneg_left (tiltedStepMat_weighted_half_sum L r a ξ) hnn
        _ = (1 / 2 : ℝ) ^ a * ((cramerQ0 + cramerP0 / 2) ^ 3) ^ (k + 1) := by rw [pow_succ]; ring

private lemma cramerP0_ge_63_div_100 : (63 / 100 : ℝ) ≤ cramerP0 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl : 63 * Real.log 3 ≤ 100 * Real.log 2 := by
    have h := Real.log_le_log (by positivity) (by norm_num : (3 : ℝ) ^ 63 ≤ 2 ^ 100)
    rw [Real.log_pow, Real.log_pow] at h; simpa using h
  unfold cramerP0
  rw [div_le_div_iff₀ (by norm_num) hlog3_pos]
  linarith

private lemma chernoff_step_le_91_div_100 :
    (cramerQ0 + cramerP0 / 2) ^ 3 * Real.sqrt 8 ≤ (91 / 100 : ℝ) := by
  have hp := cramerP0_ge_63_div_100
  have hq : cramerQ0 + cramerP0 / 2 ≤ 137 / 200 := by unfold cramerQ0; linarith
  have hnn : 0 ≤ cramerQ0 + cramerP0 / 2 := by linarith [cramerP0_pos, cramerQ0_pos]
  have hcube : (cramerQ0 + cramerP0 / 2) ^ 3 ≤ (137 / 200 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hnn hq 3
  have hsqrt8 : Real.sqrt 8 ≤ 283 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc (cramerQ0 + cramerP0 / 2) ^ 3 * Real.sqrt 8
      ≤ (137 / 200 : ℝ) ^ 3 * (283 / 100 : ℝ) :=
        mul_le_mul hcube hsqrt8 (Real.sqrt_nonneg _) (by positivity)
    _ ≤ 91 / 100 := by norm_num

/-- **Pure Rational Chernoff Left-Tail Bound from Arbitrary `(r, a)` (`Track 42A`):**
Starting from any `(r, a)`, paths with `2 * ΔA < 3 * B` have total `tailPathSum` weight
at most `(91 / 100 : ℝ) ^ B`. -/
theorem cramer_left_tail_chernoff_from_ra (L B r a : ℕ) (ξ : ZMod (2 ^ L)) :
    tailPathSum L ξ B r a (fun ω => if 2 * (pathA a ω B - a) < 3 * B then 1 else 0) ≤
      (91 / 100 : ℝ) ^ B := by
  have hpt : ∀ ω : Fin B → Fin 4,
      (if 2 * (pathA a ω B - a) < 3 * B then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ a * (Real.sqrt 8) ^ B * (1 / 2 : ℝ) ^ pathA a ω B := fun ω => by
    split_ifs with hlt
    · have ha_le : a ≤ pathA a ω B := by
        have h := pathA_mono a ω (Nat.zero_le B) le_rfl
        have h0 : pathA a ω 0 = a := by cases B <;> rfl
        linarith only [h, h0]
      have h8_eq : ((Real.sqrt 8) ^ B) ^ 2 = (2 : ℝ) ^ (3 * B) := by
        rw [← pow_mul, mul_comm B 2, pow_mul, Real.sq_sqrt (by norm_num),
          show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
      have h2pow : ((2 : ℝ) ^ (pathA a ω B - a)) ^ 2 ≤ ((Real.sqrt 8) ^ B) ^ 2 := by
        calc ((2 : ℝ) ^ (pathA a ω B - a)) ^ 2 = (2 : ℝ) ^ (2 * (pathA a ω B - a)) := by
              rw [← pow_mul, mul_comm]
          _ ≤ (2 : ℝ) ^ (3 * B) := by
              exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          _ = ((Real.sqrt 8) ^ B) ^ 2 := h8_eq.symm
      have h2_le : (2 : ℝ) ^ (pathA a ω B - a) ≤ (Real.sqrt 8) ^ B :=
        (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp h2pow
      have hpow_split : (2 : ℝ) ^ pathA a ω B = (2 : ℝ) ^ a * (2 : ℝ) ^ (pathA a ω B - a) := by
        rw [← pow_add, Nat.add_sub_cancel' ha_le]
      rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity), hpow_split]
      exact mul_le_mul_of_nonneg_left h2_le (by positivity)
    · positivity
  have h1 := tailPathSum_le_of_le L ξ B r a _ _ hpt
  rw [tailPathSum_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (tailPathSum_half_exp_le L ξ B r a)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ a) (pow_nonneg (Real.sqrt_nonneg 8) B))
  have hpow_cancel : (2 : ℝ) ^ a * (Real.sqrt 8) ^ B *
      ((1 / 2 : ℝ) ^ a * ((cramerQ0 + cramerP0 / 2) ^ 3) ^ B) =
      ((cramerQ0 + cramerP0 / 2) ^ 3 * Real.sqrt 8) ^ B := by
    have ha_c : (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a = 1 := by
      rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ a * (Real.sqrt 8) ^ B *
          ((1 / 2 : ℝ) ^ a * ((cramerQ0 + cramerP0 / 2) ^ 3) ^ B)
        = ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a) *
            (((cramerQ0 + cramerP0 / 2) ^ 3) ^ B * (Real.sqrt 8) ^ B) := by ring
      _ = 1 * ((cramerQ0 + cramerP0 / 2) ^ 3 * Real.sqrt 8) ^ B := by rw [ha_c, ← mul_pow]
      _ = ((cramerQ0 + cramerP0 / 2) ^ 3 * Real.sqrt 8) ^ B := one_mul _
  have hcp := cramerP0_pos
  have hcq := cramerQ0_pos
  have hpow_91 : ((cramerQ0 + cramerP0 / 2) ^ 3 * Real.sqrt 8) ^ B ≤ (91 / 100 : ℝ) ^ B :=
    pow_le_pow_left₀ (by positivity) chernoff_step_le_91_div_100 B
  calc tailPathSum L ξ B r a (fun ω => if 2 * (pathA a ω B - a) < 3 * B then 1 else 0)
      ≤ (2 : ℝ) ^ a * (Real.sqrt 8) ^ B * tailPathSum L ξ B r a (fun ω => (1 / 2 : ℝ) ^ pathA a ω B) := h1
    _ ≤ (2 : ℝ) ^ a * (Real.sqrt 8) ^ B *
          ((1 / 2 : ℝ) ^ a * ((cramerQ0 + cramerP0 / 2) ^ 3) ^ B) := h2
    _ = ((cramerQ0 + cramerP0 / 2) ^ 3 * Real.sqrt 8) ^ B := hpow_cancel
    _ ≤ (91 / 100 : ℝ) ^ B := hpow_91

/-- **Pure Rational Chernoff Left-Tail Bound (`Track 39A`):**
The Cramér left tail `2 * a < 3 * R` decays exponentially as `(91 / 100 : ℝ) ^ R` unconditionally
in path space (`tailPathSum`). -/
theorem cramer_left_tail_chernoff_91_100 (L R : ℕ) (ξ : ZMod (2 ^ L)) :
    tailPathSum L ξ R 0 0 (fun ω => if 2 * pathA 0 ω R < 3 * R then 1 else 0) ≤
      (91 / 100 : ℝ) ^ R := by
  simpa only [Nat.sub_zero] using cramer_left_tail_chernoff_from_ra L R 0 0 ξ

/-- Greedy `3`-spaced non-stubborn count along a suffix path `ω : Fin k → Fin 4`. -/
noncomputable def greedyNSCount (L : ℕ) (ξ : ZMod (2 ^ L)) : ∀ k : ℕ, ℕ → ℕ → (Fin k → Fin 4) → ℕ
  | 0, _, _, _ => 0
  | 1, _, _, _ => 0
  | 2, _, _, _ => 0
  | k + 3, r, a, ω =>
      if ¬ IsStubbornState L ξ r a then
        1 + greedyNSCount L ξ k (r + 3) (a + (ω 0).1 + (ω ⟨1, by omega⟩).1 + (ω ⟨2, by omega⟩).1)
          (fun i => ω ⟨i.1 + 3, by omega⟩)
      else
        greedyNSCount L ξ (k + 2) (r + 1) (a + (ω 0).1) (Fin.tail ω)

lemma greedyNSCount_stubborn_cons {L k r a : ℕ} (ξ : ZMod (2 ^ L))
    (hns : ¬ IsStubbornState L ξ r a) (b₀ b₁ b₂ : Fin 4) (ω : Fin k → Fin 4) :
    greedyNSCount L ξ (k + 3) r a (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω))) =
      1 + greedyNSCount L ξ k (r + 3) (a + b₀.1 + b₁.1 + b₂.1) ω := by
  conv_lhs => unfold greedyNSCount
  simp only [hns, not_false_eq_true, ↓reduceIte]
  have h0 : (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) 0 = b₀ := rfl
  have h1 : (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) ⟨1, by omega⟩ = b₁ := rfl
  have h2 : (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) ⟨2, by omega⟩ = b₂ := rfl
  have h3 : (fun i : Fin k => (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ ω)) : Fin (k + 3) → Fin 4) ⟨i.1 + 3, by omega⟩) = ω := by
    ext i; rfl
  rw [h0, h1, h2, h3]

/-- Number of non-stubborn slices encountered along `ω : Fin k → Fin 4`. -/
noncomputable def nsSlices (L : ℕ) (ξ : ZMod (2 ^ L)) (k r₀ a₀ : ℕ) (ω : Fin k → Fin 4) : ℕ :=
  ((Finset.range k).filter (fun j => ¬ IsStubbornState L ξ (r₀ + j) (pathA a₀ ω j))).card

private lemma nsSlices_split_three (L : ℕ) (ξ : ZMod (2 ^ L)) (k r₀ a₀ : ℕ) (ω : Fin (k + 3) → Fin 4) :
    let a₃ := a₀ + (ω 0).1 + (ω ⟨1, by omega⟩).1 + (ω ⟨2, by omega⟩).1
    let ω₃ : Fin k → Fin 4 := fun i => ω ⟨i.1 + 3, by omega⟩
    nsSlices L ξ (k + 3) r₀ a₀ ω ≤ 3 + nsSlices L ξ k (r₀ + 3) a₃ ω₃ := by
  intro a₃ ω₃
  unfold nsSlices
  let f3 : ℕ ↪ ℕ := ⟨(· + 3), fun _ _ h => Nat.add_right_cancel h⟩
  have hsub : (Finset.range (k + 3)).filter (fun j => ¬ IsStubbornState L ξ (r₀ + j) (pathA a₀ ω j)) ⊆
      Finset.range 3 ∪ ((Finset.range k).filter (fun j => ¬ IsStubbornState L ξ ((r₀ + 3) + j) (pathA a₃ ω₃ j))).map f3 := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    by_cases hj3 : j < 3
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hj3)
    · refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j - 3, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ?_⟩, by change j - 3 + 3 = j; omega⟩)
      have hreq : r₀ + 3 + (j - 3) = r₀ + j := by omega
      have haeq : pathA a₃ ω₃ (j - 3) = pathA a₀ ω j :=
        (pathA_add_three_apply a₀ ω (j - 3)).symm.trans (congrArg (pathA a₀ ω) (by omega))
      rw [hreq, haeq]
      exact hj.2
  calc ((Finset.range (k + 3)).filter (fun j => ¬ IsStubbornState L ξ (r₀ + j) (pathA a₀ ω j))).card
      ≤ (Finset.range 3 ∪ ((Finset.range k).filter _).map f3).card := Finset.card_le_card hsub
    _ ≤ (Finset.range 3).card + (((Finset.range k).filter _).map f3).card := Finset.card_union_le _ _
    _ = 3 + nsSlices L ξ k (r₀ + 3) a₃ ω₃ := by rw [Finset.card_range, Finset.card_map]; rfl

private lemma nsSlices_tail_eq_pred (P : ℕ → ℕ → Prop) (k r₀ a₀ : ℕ) (ω : Fin (k + 3) → Fin 4)
    (hst : P r₀ a₀) :
    ((Finset.range (k + 3)).filter (fun j => ¬ P (r₀ + j) (pathA a₀ ω j))).card =
      ((Finset.range (k + 2)).filter
        (fun j => ¬ P ((r₀ + 1) + j) (pathA (a₀ + (ω 0).1) (Fin.tail ω) j))).card := by
  let f1 : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h => Nat.add_right_cancel h⟩
  have himg : (Finset.range (k + 3)).filter (fun j => ¬ P (r₀ + j) (pathA a₀ ω j)) =
      ((Finset.range (k + 2)).filter
        (fun j => ¬ P ((r₀ + 1) + j) (pathA (a₀ + (ω 0).1) (Fin.tail ω) j))).map f1 := by
    ext j; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
    constructor
    · intro ⟨hj, hnst⟩
      cases j with
      | zero => exact absurd hst (by simpa [pathA] using hnst)
      | succ j' =>
          refine ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, rfl⟩
          rw [show r₀ + (j' + 1) = (r₀ + 1) + j' by omega, pathA_succ_apply] at hnst
          exact hnst
    · rintro ⟨j', hj', rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hj'
      refine ⟨by change j' + 1 < k + 3; omega, ?_⟩
      change ¬ P (r₀ + (j' + 1)) (pathA a₀ ω (j' + 1))
      rw [show r₀ + (j' + 1) = (r₀ + 1) + j' by omega, pathA_succ_apply]
      exact hj'.2
  rw [himg, Finset.card_map]

lemma nsSlices_le_three_mul_greedy_add_two (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k r₀ a₀ : ℕ, ∀ ω : Fin k → Fin 4, nsSlices L ξ k r₀ a₀ ω ≤ 3 * greedyNSCount L ξ k r₀ a₀ ω + 2
  | 0, _, _, _ => by simp [nsSlices, greedyNSCount]
  | 1, r₀, a₀, ω => by
      have hle : nsSlices L ξ 1 r₀ a₀ ω ≤ (Finset.range 1).card := Finset.card_filter_le _ _
      rw [Finset.card_range] at hle; simp [greedyNSCount]; omega
  | 2, r₀, a₀, ω => by
      have hle : nsSlices L ξ 2 r₀ a₀ ω ≤ (Finset.range 2).card := Finset.card_filter_le _ _
      rw [Finset.card_range] at hle; simp [greedyNSCount]; omega
  | k + 3, r₀, a₀, ω => by
      unfold greedyNSCount
      by_cases hns : ¬ IsStubbornState L ξ r₀ a₀
      · have hsplit := nsSlices_split_three L ξ k r₀ a₀ ω
        have ih := nsSlices_le_three_mul_greedy_add_two L ξ k (r₀ + 3)
          (a₀ + (ω 0).1 + (ω ⟨1, by omega⟩).1 + (ω ⟨2, by omega⟩).1) (fun i => ω ⟨i.1 + 3, by omega⟩)
        split_ifs
        omega
      · have hst : IsStubbornState L ξ r₀ a₀ := not_not.mp hns
        have heq : nsSlices L ξ (k + 3) r₀ a₀ ω =
            nsSlices L ξ (k + 2) (r₀ + 1) (a₀ + (ω 0).1) (Fin.tail ω) :=
          nsSlices_tail_eq_pred (IsStubbornState L ξ) k r₀ a₀ ω hst
        have ih := nsSlices_le_three_mul_greedy_add_two L ξ (k + 2) (r₀ + 1) (a₀ + (ω 0).1) (Fin.tail ω)
        split_ifs
        omega

end CollatzAnalytic.LadderLockPathAndZ3DualityBase

-- APAF Bioinformatics | LadderLockPathAndZ3DualityBase.lean | Approved | 2026-12-13
