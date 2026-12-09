/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.CycleWordFoundations
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.BidirectionalEntropyHeight
import CollatzAnalytic.LinearDefectPolyBoxExclusion
import CollatzAnalytic.Tier3CNoSkippingValleyLadder
import CollatzAnalytic.SharpEntropyCarryAndTilt
import CollatzAnalytic.SharpEntropyValleyAndCarryModes

/-!
# Two-Bucket Switchable-Pair Carry Forcing (`TwoBucketPairCarryForcing`)

Formalises the Campaign 18C Two-Bucket decomposition on dyadic shells `[2^K, 2^(K+1))`:

1. **`disjoint_pair_hypercube_wordC_and_post_exhaustion_uniqueness`:**
   For any disjoint adjacent `{10 ↦ 01}` pair list `ps` (`a + 2 ≤ b`), flipping any Boolean
   signature `σ : ℕ → Bool` preserves `onesTotal (K + M)`, downstream `onesAfter (K + M) · (p+1)`,
   and shifts `wordC (K + M)` linearly by `∑_{p ∈ ps} 1_{σ p} · 3^{onesAfter (K+M) w (p+1)} · 2^p`.
   When all pairs lie in the post-exhaustion region `K ≤ p`, triangular `2`-adic carry
   forcing locks at most one signature `(y, σ)` inside `[2^K, 2^(K+1))`.
2. **`two_bucket_low_switch_strict_subentropy_bound`:**
   Separates low-switch `Bucket A` parity skeletons (`evenSwitchPairCount K w ≤ 3*(K/2)/10`)
   strictly below the exact critical exponent: `(1 + H₂(3/10))/2 < 17/18 < 18/19 < H₂(log₃ 2)`,
   giving a unit-prefactor shell bound `≤ 2 ^ ((17 / 18) * K)` for all `K ≥ 20`.
-/

namespace CollatzAnalytic.TwoBucketPairCarryForcing

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LinearDefectPolyBoxExclusion
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.SharpEntropyCarryAndTilt

/-! ## 1. Disjoint `{10 ↦ 01}` Affine Hypercube & Post-Exhaustion Triangular Uniqueness -/

/-- Recursively applies adjacent `{10 ↦ 01}` pair flips selected by `σ` across `ps`. -/
def applyPairFlips : List ℕ → (ℕ → Bool) → (ℕ → Bool) → (ℕ → Bool)
  | [], _, w => w
  | p :: ps, σ, w =>
      let w' := applyPairFlips ps σ w
      if σ p then flipAdjPair p w' else w'

private def pairDeltaSum (N : ℕ) (w : ℕ → Bool) : List ℕ → (ℕ → Bool) → ℕ
  | [], _ => 0
  | p :: ps, σ =>
      (if σ p then 3 ^ onesAfter N w (p + 1) * 2 ^ p else 0) + pairDeltaSum N w ps σ

private lemma pairDeltaSum_eq_map_sum (N : ℕ) (w : ℕ → Bool) (ps : List ℕ) (σ : ℕ → Bool) :
    (ps.map (fun p => if σ p then 3 ^ onesAfter N w (p + 1) * 2 ^ p else 0)).sum =
      pairDeltaSum N w ps σ := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, pairDeltaSum, ih]

private lemma applyPairFlips_eq_outside (ps : List ℕ) (σ : ℕ → Bool) (w : ℕ → Bool) (i : ℕ)
    (hi : ∀ q ∈ ps, i ≠ q ∧ i ≠ q + 1) :
    applyPairFlips ps σ w i = w i := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
      have hq := hi q (by simp)
      have htail := ih (fun r hr => hi r (by simp [hr]))
      dsimp only [applyPairFlips]
      split_ifs
      · simp [flipAdjPair, hq.1, hq.2, htail]
      · exact htail

private lemma exists_two_adic_congr_sol (N A C : ℕ) :
    ∃ u : ℕ, 2 ^ N ∣ 3 ^ A * u + C := by
  let M : ℕ := 2 ^ N
  have hMpos : 0 < M := pow_pos (by decide : 0 < 2) N
  have : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
  have hcop : Nat.Coprime (3 ^ A) M :=
    ((Nat.coprime_two_left.mpr (by decide : Odd 3)).pow N A).symm
  have hunit : IsUnit ((3 ^ A : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime (3 ^ A) M).mpr hcop
  rcases hunit with ⟨u3, hu3⟩
  let uZ : ZMod M := -((u3⁻¹ : (ZMod M)ˣ) : ZMod M) * (C : ZMod M)
  refine ⟨uZ.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff (3 ^ A * uZ.val + C) M]
  calc (((3 ^ A * uZ.val + C : ℕ) : ZMod M))
      = ((3 ^ A : ℕ) : ZMod M) * (uZ.val : ZMod M) + (C : ZMod M) := by push_cast; ring
    _ = (u3 : ZMod M) * uZ + (C : ZMod M) := by rw [← hu3, ZMod.natCast_zmod_val uZ]
    _ = -((u3 : ZMod M) * ((u3⁻¹ : (ZMod M)ˣ) : ZMod M)) * (C : ZMod M) + (C : ZMod M) := by
          dsimp [uZ]; ring
    _ = -1 * (C : ZMod M) + (C : ZMod M) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    _ = 0 := by ring

private lemma flipAdjPair_core_eq (N p : ℕ) (w : ℕ → Bool)
    (hp : p + 1 < N) (hwp : w p = true) (hwp1 : w (p + 1) = false) :
    onesTotal N (flipAdjPair p w) = onesTotal N w ∧
    onesAfter N (flipAdjPair p w) (p + 1) = onesAfter N w (p + 1) ∧
    wordC N (flipAdjPair p w) = wordC N w + 3 ^ onesAfter N w (p + 1) * 2 ^ p := by
  rcases exists_two_adic_congr_sol N (onesTotal N w) (wordC N w) with ⟨u₁, hu₁⟩
  rcases exists_two_adic_congr_sol N (onesTotal N (flipAdjPair p w)) (wordC N (flipAdjPair p w))
    with ⟨u₂, hu₂⟩
  have hstep := adjacent_pair_flip_wordC_and_two_adic_lift_step N 0 p w hp hwp hwp1 u₁ u₂
    (by simpa using hu₁) (by simpa using hu₂)
  exact ⟨hstep.1, hstep.2.1, hstep.2.2.1⟩

private lemma onesTotal_split_onesAfter (N k : ℕ) (w : ℕ → Bool) (hk : k < N) :
    onesTotal N w = onesTotal (k + 1) w + onesAfter N w k := by
  unfold onesTotal onesAfter
  have hdisj : Disjoint ((Finset.range (k + 1)).filter (fun i => w i = true))
      ((Finset.Ioo k N).filter (fun i => w i = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo] at hi1 hi2
    omega
  have hunion : ((Finset.range (k + 1)).filter (fun i => w i = true)) ∪
      ((Finset.Ioo k N).filter (fun i => w i = true)) =
      ((Finset.range N).filter (fun i => w i = true)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    constructor
    · rintro (⟨h1, hw⟩ | ⟨h2, hw⟩)
      · exact ⟨by omega, hw⟩
      · exact ⟨h2.2, hw⟩
    · rintro ⟨hiN, hw⟩
      by_cases hik : i < k + 1
      · exact Or.inl ⟨hik, hw⟩
      · exact Or.inr ⟨⟨by omega, hiN⟩, hw⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma hypercube_wordC_aux (N : ℕ) (w : ℕ → Bool) :
    ∀ (ps : List ℕ), ps.Pairwise (fun a b => a + 2 ≤ b) →
      (∀ p ∈ ps, p + 1 < N) → (∀ p ∈ ps, w p = true ∧ w (p + 1) = false) →
      ∀ (σ : ℕ → Bool),
        onesTotal N (applyPairFlips ps σ w) = onesTotal N w ∧
        (∀ p ∈ ps, onesAfter N (applyPairFlips ps σ w) (p + 1) = onesAfter N w (p + 1)) ∧
        wordC N (applyPairFlips ps σ w) = wordC N w + pairDeltaSum N w ps σ
  | [], _, _, _, _ => by simp [applyPairFlips, pairDeltaSum]
  | p :: ps, hpair, hbound, hval, σ => by
      rw [List.pairwise_cons] at hpair
      rcases hpair with ⟨hps_ge, hps_pair⟩
      have hps_bound : ∀ q ∈ ps, q + 1 < N := fun q hq => hbound q (by simp [hq])
      have hps_val : ∀ q ∈ ps, w q = true ∧ w (q + 1) = false := fun q hq => hval q (by simp [hq])
      have hp_bound : p + 1 < N := hbound p (by simp)
      have hp_val := hval p (by simp)
      have ih := hypercube_wordC_aux N w ps hps_pair hps_bound hps_val σ
      set w' := applyPairFlips ps σ w
      have hw'_p : w' p = true := by
        dsimp only [w']
        rw [applyPairFlips_eq_outside ps σ w p fun q hq => by
          have := hps_ge q hq; omega]
        exact hp_val.1
      have hw'_p1 : w' (p + 1) = false := by
        dsimp only [w']
        rw [applyPairFlips_eq_outside ps σ w (p + 1) fun q hq => by
          have := hps_ge q hq; omega]
        exact hp_val.2
      have hoa_p1 : onesAfter N w' (p + 1) = onesAfter N w (p + 1) := by
        have htot_w' := onesTotal_split_onesAfter N (p + 1) w' hp_bound
        have htot_w := onesTotal_split_onesAfter N (p + 1) w hp_bound
        rw [show p + 1 + 1 = p + 2 by ring] at htot_w' htot_w
        have hpref : onesTotal (p + 2) w' = onesTotal (p + 2) w := by
          unfold onesTotal
          refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
          have hi_lt : i < p + 2 := Finset.mem_range.mp hi
          dsimp only [w']
          rw [applyPairFlips_eq_outside ps σ w i fun q hq => by
            have := hps_ge q hq; omega]
        have htot := ih.1
        omega
      dsimp only [applyPairFlips, pairDeltaSum]
      by_cases hsp : σ p
      · simp only [hsp, ↓reduceIte]
        have hflip := flipAdjPair_core_eq N p w' hp_bound hw'_p hw'_p1
        refine ⟨hflip.1.trans ih.1, ?_, ?_⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq_ps
          · rw [hflip.2.1, hoa_p1]
          · have hqp : p + 2 ≤ q := hps_ge q hq_ps
            have hoa_q : onesAfter N (flipAdjPair p w') (q + 1) = onesAfter N w' (q + 1) := by
              unfold onesAfter
              refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
              have hi_lo := (Finset.mem_Ioo.mp hi).1
              simp [flipAdjPair, show i ≠ p by omega, show i ≠ p + 1 by omega]
            rw [hoa_q, ih.2.1 q hq_ps]
        · rw [hflip.2.2, ih.2.2, hoa_p1]
          ring
      · have hspf : σ p = false := Bool.eq_false_iff.mpr hsp
        simp only [hspf, Bool.false_eq_true, ↓reduceIte, zero_add]
        refine ⟨ih.1, ?_, ih.2.2⟩
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq_ps
        · exact hoa_p1
        · exact ih.2.1 q hq_ps

private lemma two_pow_dvd_pairDeltaSum (N : ℕ) (w : ℕ → Bool) (r : ℕ) :
    ∀ (ps : List ℕ) (σ : ℕ → Bool), (∀ q ∈ ps, r ≤ q) →
      2 ^ r ∣ pairDeltaSum N w ps σ
  | [], _, _ => by simp [pairDeltaSum]
  | p :: ps, σ, hr => by
      have hp : r ≤ p := hr p (by simp)
      have hps : ∀ q ∈ ps, r ≤ q := fun q hq => hr q (by simp [hq])
      have hterm : 2 ^ r ∣ (if σ p then 3 ^ onesAfter N w (p + 1) * 2 ^ p else 0) := by
        split_ifs
        · exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hp) _
        · exact dvd_zero _
      exact dvd_add hterm (two_pow_dvd_pairDeltaSum N w r ps σ hps)

private lemma two_pow_dvd_mul_sub_of_add_dvd {r A C y₁ y₂ : ℕ}
    (h1 : 2 ^ r ∣ 3 ^ A * y₁ + C) (h2 : 2 ^ r ∣ 3 ^ A * y₂ + C) :
    2 ^ r ∣ (if y₁ ≤ y₂ then y₂ - y₁ else y₁ - y₂) := by
  have hcop : Nat.Coprime (2 ^ r) (3 ^ A) :=
    (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow r A
  rcases h1 with ⟨q₁, hq1⟩
  rcases h2 with ⟨q₂, hq2⟩
  have h2pos : 0 < 2 ^ r := pow_pos (by decide) r
  by_cases hle : y₁ ≤ y₂
  · simp only [hle, ↓reduceIte]
    have hmul : 3 ^ A * y₁ + C ≤ 3 ^ A * y₂ + C :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) C
    have hq_le : q₁ ≤ q₂ := by nlinarith
    have hdiff : 3 ^ A * (y₂ - y₁) = 2 ^ r * (q₂ - q₁) := by
      have hm1 : 3 ^ A * y₁ + 3 ^ A * (y₂ - y₁) = 3 ^ A * y₂ := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hle]
      have hm2 : 2 ^ r * q₁ + 2 ^ r * (q₂ - q₁) = 2 ^ r * q₂ := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hq_le]
      omega
    exact hcop.dvd_of_dvd_mul_left ⟨q₂ - q₁, hdiff⟩
  · have hlt : y₂ ≤ y₁ := Nat.le_of_not_ge hle
    simp only [hle, ↓reduceIte]
    have hmul : 3 ^ A * y₂ + C ≤ 3 ^ A * y₁ + C :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hlt) C
    have hq_le : q₂ ≤ q₁ := by nlinarith
    have hdiff : 3 ^ A * (y₁ - y₂) = 2 ^ r * (q₁ - q₂) := by
      have hm1 : 3 ^ A * y₂ + 3 ^ A * (y₁ - y₂) = 3 ^ A * y₁ := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hlt]
      have hm2 : 2 ^ r * q₂ + 2 ^ r * (q₁ - q₂) = 2 ^ r * q₁ := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hq_le]
      omega
    exact hcop.dvd_of_dvd_mul_left ⟨q₁ - q₂, hdiff⟩

private lemma post_exhaustion_pairDeltaSum_unique (K M A : ℕ) (w : ℕ → Bool) :
    ∀ (ps : List ℕ), ps.Pairwise (fun a b => a + 2 ≤ b) →
      (∀ p ∈ ps, p + 1 < K + M) → (∀ p ∈ ps, K ≤ p) →
      ∀ (σ₁ σ₂ : ℕ → Bool) (y₁ y₂ C₀ : ℕ),
        2 ^ K ≤ y₁ → y₁ < 2 ^ (K + 1) →
        2 ^ K ≤ y₂ → y₂ < 2 ^ (K + 1) →
        2 ^ (K + M) ∣ 3 ^ A * y₁ + C₀ + pairDeltaSum (K + M) w ps σ₁ →
        2 ^ (K + M) ∣ 3 ^ A * y₂ + C₀ + pairDeltaSum (K + M) w ps σ₂ →
        y₁ = y₂ ∧ ∀ p ∈ ps, σ₁ p = σ₂ p
  | [], _, _, _, _, _, y₁, y₂, C₀, hlo1, hhi1, hlo2, hhi2, hd1, hd2 => by
      simp only [pairDeltaSum, add_zero] at hd1 hd2
      have h2K_dvd : 2 ^ K ∣ 2 ^ (K + M) := Nat.pow_dvd_pow 2 (Nat.le_add_right K M)
      have hdvdK := two_pow_dvd_mul_sub_of_add_dvd (dvd_trans h2K_dvd hd1) (dvd_trans h2K_dvd hd2)
      have h2pow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ]; ring
      refine ⟨?_, by simp⟩
      by_cases hle : y₁ ≤ y₂
      · simp only [hle, ↓reduceIte] at hdvdK
        have hz := Nat.eq_zero_of_dvd_of_lt hdvdK (by omega)
        omega
      · simp only [hle, ↓reduceIte] at hdvdK
        have hz := Nat.eq_zero_of_dvd_of_lt hdvdK (by omega)
        omega
  | p :: ps, hpair, hbound, hhi_ge, σ₁, σ₂, y₁, y₂, C₀, hlo1, hhi1, hlo2, hhi2, hd1, hd2 => by
      rw [List.pairwise_cons] at hpair
      rcases hpair with ⟨hps_ge, hps_pair⟩
      have hp_bound : p + 1 < K + M := hbound p (by simp)
      have hp_geK : K ≤ p := hhi_ge p (by simp)
      have hps_bound : ∀ q ∈ ps, q + 1 < K + M := fun q hq => hbound q (by simp [hq])
      have hps_hi : ∀ q ∈ ps, K ≤ q := fun q hq => hhi_ge q (by simp [hq])
      have h2p_dvd_KM : 2 ^ p ∣ 2 ^ (K + M) := Nat.pow_dvd_pow 2 (by omega)
      have h2p_ps1 := two_pow_dvd_pairDeltaSum (K + M) w p (p :: ps) σ₁ (fun q hq => by
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq_ps
        · exact le_rfl
        · have := hps_ge q hq_ps; omega)
      have h2p_ps2 := two_pow_dvd_pairDeltaSum (K + M) w p (p :: ps) σ₂ (fun q hq => by
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq_ps
        · exact le_rfl
        · have := hps_ge q hq_ps; omega)
      have hc1 : 2 ^ p ∣ 3 ^ A * y₁ + C₀ := by
        have hsum := dvd_trans h2p_dvd_KM hd1
        exact (Nat.dvd_add_left h2p_ps1).mp hsum
      have hc2 : 2 ^ p ∣ 3 ^ A * y₂ + C₀ := by
        have hsum := dvd_trans h2p_dvd_KM hd2
        exact (Nat.dvd_add_left h2p_ps2).mp hsum
      have h2K_le_2p : 2 ^ K ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hp_geK
      have h2pow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ]; ring
      have hdvd_p := two_pow_dvd_mul_sub_of_add_dvd hc1 hc2
      have hy_eq : y₁ = y₂ := by
        by_cases hle : y₁ ≤ y₂
        · simp only [hle, ↓reduceIte] at hdvd_p
          have hz := Nat.eq_zero_of_dvd_of_lt hdvd_p (by omega)
          omega
        · simp only [hle, ↓reduceIte] at hdvd_p
          have hz := Nat.eq_zero_of_dvd_of_lt hdvd_p (by omega)
          omega
      subst hy_eq
      have h2p1_dvd_KM : 2 ^ (p + 1) ∣ 2 ^ (K + M) := Nat.pow_dvd_pow 2 (by omega)
      have h2p1_tail1 := two_pow_dvd_pairDeltaSum (K + M) w (p + 1) ps σ₁ fun q hq => by
        have := hps_ge q hq; omega
      have h2p1_tail2 := two_pow_dvd_pairDeltaSum (K + M) w (p + 1) ps σ₂ fun q hq => by
        have := hps_ge q hq; omega
      let term : Bool → ℕ := fun b => if b then 3 ^ onesAfter (K + M) w (p + 1) * 2 ^ p else 0
      have hd_base1 : 2 ^ (p + 1) ∣ (3 ^ A * y₁ + C₀) + term (σ₁ p) := by
        have h1' : 2 ^ (p + 1) ∣ ((3 ^ A * y₁ + C₀) + term (σ₁ p)) + pairDeltaSum (K + M) w ps σ₁ := by
          have hrew : (3 ^ A * y₁ + C₀ + term (σ₁ p)) + pairDeltaSum (K + M) w ps σ₁ =
              3 ^ A * y₁ + C₀ + pairDeltaSum (K + M) w (p :: ps) σ₁ := by
            simp only [pairDeltaSum, term]; ring
          rw [hrew]
          exact dvd_trans h2p1_dvd_KM hd1
        exact (Nat.dvd_add_left h2p1_tail1).mp h1'
      have hd_base2 : 2 ^ (p + 1) ∣ (3 ^ A * y₁ + C₀) + term (σ₂ p) := by
        have h2' : 2 ^ (p + 1) ∣ ((3 ^ A * y₁ + C₀) + term (σ₂ p)) + pairDeltaSum (K + M) w ps σ₂ := by
          have hrew : (3 ^ A * y₁ + C₀ + term (σ₂ p)) + pairDeltaSum (K + M) w ps σ₂ =
              3 ^ A * y₁ + C₀ + pairDeltaSum (K + M) w (p :: ps) σ₂ := by
            simp only [pairDeltaSum, term]; ring
          rw [hrew]
          exact dvd_trans h2p1_dvd_KM hd2
        exact (Nat.dvd_add_left h2p1_tail2).mp h2'
      have hσp_eq : σ₁ p = σ₂ p := by
        by_contra hne
        have hdvd_pow : 2 ^ (p + 1) ∣ 3 ^ onesAfter (K + M) w (p + 1) * 2 ^ p := by
          cases h1b : σ₁ p <;> cases h2b : σ₂ p
          · exact False.elim (hne (h1b.trans h2b.symm))
          · simp only [term, h1b, h2b, Bool.false_eq_true, ↓reduceIte, add_zero] at hd_base1 hd_base2
            exact (Nat.dvd_add_right hd_base1).mp hd_base2
          · simp only [term, h1b, h2b, Bool.false_eq_true, ↓reduceIte, add_zero] at hd_base1 hd_base2
            exact (Nat.dvd_add_right hd_base2).mp hd_base1
          · exact False.elim (hne (h1b.trans h2b.symm))
        rw [pow_succ, mul_comm (3 ^ _) (2 ^ p)] at hdvd_pow
        have h2dvd3 := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < 2) p) hdvd_pow
        have hmod : (3 ^ onesAfter (K + M) w (p + 1)) % 2 = 1 := by
          induction onesAfter (K + M) w (p + 1) with
          | zero => simp
          | succ k ihk => rw [pow_succ]; omega
        omega
      have hd1' : 2 ^ (K + M) ∣ 3 ^ A * y₁ + (C₀ + term (σ₁ p)) + pairDeltaSum (K + M) w ps σ₁ := by
        simpa [pairDeltaSum, term, add_assoc] using hd1
      have hd2' : 2 ^ (K + M) ∣ 3 ^ A * y₁ + (C₀ + term (σ₁ p)) + pairDeltaSum (K + M) w ps σ₂ := by
        have heq : 3 ^ A * y₁ + (C₀ + term (σ₁ p)) + pairDeltaSum (K + M) w ps σ₂ =
            3 ^ A * y₁ + C₀ + pairDeltaSum (K + M) w (p :: ps) σ₂ := by
          simp only [pairDeltaSum, term, hσp_eq]; ring
        rw [heq]; exact hd2
      have ih := post_exhaustion_pairDeltaSum_unique K M A w ps hps_pair hps_bound hps_hi σ₁ σ₂
        y₁ y₁ (C₀ + term (σ₁ p)) hlo1 hhi1 hlo2 hhi2 hd1' hd2'
      refine ⟨rfl, fun q hq => ?_⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq_ps
      · exact hσp_eq
      · exact ih.2 q hq_ps

theorem disjoint_pair_hypercube_wordC_and_post_exhaustion_uniqueness
    (K M : ℕ) (w : ℕ → Bool) (ps : List ℕ)
    (hps_pair : ps.Pairwise (fun a b => a + 2 ≤ b))
    (hps_bound : ∀ p ∈ ps, p + 1 < K + M)
    (hps_valid : ∀ p ∈ ps, w p = true ∧ w (p + 1) = false) :
    (∀ σ : ℕ → Bool,
      onesTotal (K + M) (applyPairFlips ps σ w) = onesTotal (K + M) w ∧
      (∀ p ∈ ps, onesAfter (K + M) (applyPairFlips ps σ w) (p + 1) = onesAfter (K + M) w (p + 1)) ∧
      wordC (K + M) (applyPairFlips ps σ w) =
        wordC (K + M) w +
          (ps.map (fun p => if σ p then 3 ^ onesAfter (K + M) w (p + 1) * 2 ^ p else 0)).sum) ∧
    ((∀ p ∈ ps, K ≤ p) →
      ∀ (σ₁ σ₂ : ℕ → Bool) (y₁ y₂ : ℕ),
        2 ^ K ≤ y₁ → y₁ < 2 ^ (K + 1) →
        2 ^ K ≤ y₂ → y₂ < 2 ^ (K + 1) →
        2 ^ (K + M) ∣ 3 ^ onesTotal (K + M) w * y₁ + wordC (K + M) (applyPairFlips ps σ₁ w) →
        2 ^ (K + M) ∣ 3 ^ onesTotal (K + M) w * y₂ + wordC (K + M) (applyPairFlips ps σ₂ w) →
        y₁ = y₂ ∧ ∀ p ∈ ps, σ₁ p = σ₂ p) := by
  refine ⟨fun σ => ?_, ?_⟩
  · have h := hypercube_wordC_aux (K + M) w ps hps_pair hps_bound hps_valid σ
    rw [pairDeltaSum_eq_map_sum]
    exact h
  · intro hhi_ge σ₁ σ₂ y₁ y₂ hlo1 hhi1 hlo2 hhi2 hd1 hd2
    have h1 := hypercube_wordC_aux (K + M) w ps hps_pair hps_bound hps_valid σ₁
    have h2 := hypercube_wordC_aux (K + M) w ps hps_pair hps_bound hps_valid σ₂
    rw [h1.2.2] at hd1
    rw [h2.2.2] at hd2
    have hd1' : 2 ^ (K + M) ∣
        3 ^ onesTotal (K + M) w * y₁ + wordC (K + M) w + pairDeltaSum (K + M) w ps σ₁ := by
      simpa [add_assoc] using hd1
    have hd2' : 2 ^ (K + M) ∣
        3 ^ onesTotal (K + M) w * y₂ + wordC (K + M) w + pairDeltaSum (K + M) w ps σ₂ := by
      simpa [add_assoc] using hd2
    exact post_exhaustion_pairDeltaSum_unique K M (onesTotal (K + M) w) w ps hps_pair
      hps_bound hhi_ge σ₁ σ₂ y₁ y₂ (wordC (K + M) w) hlo1 hhi1 hlo2 hhi2 hd1' hd2'

/-! ## 2. Two-Bucket Low-Switch Sub-Entropy Gap (`17 / 18 < 18 / 19 < H₂(log₃ 2)`) -/

/-- Number of disjoint adjacent pairs `(2j, 2j+1)` inside `K` that switch parity. -/
def evenSwitchPairCount (K : ℕ) (w : ℕ → Bool) : ℕ :=
  ((Finset.range (K / 2)).filter (fun j => w (2 * j) != w (2 * j + 1))).card

private lemma binEntropy_three_tenths_lt_eight_ninths :
    binEntropy (3 / 10 : ℝ) < 8 / 9 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hint : (2 ^ 10 : ℝ) * ((5 ^ 9 : ℝ) ^ 10) < (3 ^ 27 : ℝ) * ((7 ^ 7 : ℝ) ^ 9) := by
    norm_num
  have hlog := Real.log_lt_log (by positivity) hint
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hnum : (90 : ℝ) * Real.log 10 - 27 * Real.log 3 - 63 * Real.log 7 < 80 * Real.log 2 := by
    rw [h10]; linarith
  have hinv1 : -Real.log (3 / 10 : ℝ) = Real.log 10 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]; ring
  have hinv2 : -Real.log (1 - (3 / 10 : ℝ)) = Real.log 10 - Real.log 7 := by
    rw [show (1 - (3 / 10 : ℝ)) = 7 / 10 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    ring
  unfold binEntropy
  rw [div_lt_iff₀ hlog2]
  have heq : -(3 / 10 : ℝ) * Real.log (3 / 10 : ℝ) - (1 - (3 / 10 : ℝ)) * Real.log (1 - (3 / 10 : ℝ)) =
      (3 / 10 : ℝ) * (-Real.log (3 / 10 : ℝ)) + (7 / 10 : ℝ) * (-Real.log (1 - (3 / 10 : ℝ))) := by ring
  rw [heq, hinv1, hinv2]
  linarith

private lemma eighteen_nineteenths_lt_binEntropy_log2_div_log3 :
    (18 / 19 : ℝ) < binEntropy (Real.log 2 / Real.log 3) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set p : ℝ := Real.log 2 / Real.log 3
  have hp_gt_half : 1 / 2 < p := by
    have h23 : Real.log 3 < 2 * Real.log 2 := by
      have h := Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < 2 ^ 2)
      rwa [Real.log_pow] at h
    dsimp [p]; rw [lt_div_iff₀ hlog3]; linarith
  have hp_lt_1219 : p < 12 / 19 := by
    have hpow : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12 := by norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    dsimp [p]; rw [div_lt_iff₀ hlog3]; linarith
  have hH_mono : binEntropy (12 / 19 : ℝ) < binEntropy p :=
    binEntropy_strictAntiOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hp_lt_1219
  have hint : (2 ^ 21 : ℝ) ^ 2 * (3 ^ 12 : ℝ) * (7 ^ 7 : ℝ) < (19 ^ 19 : ℝ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hint
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hinv1 : -Real.log (12 / 19 : ℝ) = Real.log 19 - Real.log 12 := by
    rw [Real.log_div (by norm_num) (by norm_num)]; ring
  have hinv2 : -Real.log (1 - (12 / 19 : ℝ)) = Real.log 19 - Real.log 7 := by
    rw [show (1 - (12 / 19 : ℝ)) = 7 / 19 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    ring
  have h18_lt : (18 / 19 : ℝ) < binEntropy (12 / 19 : ℝ) := by
    unfold binEntropy
    rw [lt_div_iff₀ hlog2]
    have heq : -(12 / 19 : ℝ) * Real.log (12 / 19 : ℝ) -
        (1 - (12 / 19 : ℝ)) * Real.log (1 - (12 / 19 : ℝ)) =
        (12 / 19 : ℝ) * (-Real.log (12 / 19 : ℝ)) +
          (7 / 19 : ℝ) * (-Real.log (1 - (12 / 19 : ℝ))) := by ring
    rw [heq, hinv1, hinv2, h12]
    linarith
  exact lt_trans h18_lt hH_mono

private lemma bucketA_valley_pair_zero_true_true (y : ℕ) (hy : 1 ≤ y)
    (hval : IsStrictForeverValley y) :
    (iterShortcut 0 y % 2 == 1) = true ∧ (iterShortcut 1 y % 2 == 1) = true := by
  have hmod4 := (unbounded_orbit_tends_to_atTop_and_valley_mod4.2 y hy hval).2.1
  have h0 : iterShortcut 0 y % 2 = 1 := by simp [iterShortcut]; omega
  have h1 : iterShortcut 1 y = (3 * y + 1) / 2 := by
    simp [iterShortcut, shortcutStep, show y % 2 ≠ 0 by omega]
  have h1mod : iterShortcut 1 y % 2 = 1 := by omega
  simp [h0, h1mod]

lemma bucketA_word_inj_on_shell (K y₁ y₂ : ℕ)
    (hy₁_lo : 2 ^ K ≤ y₁) (hy₁_hi : y₁ < 2 ^ (K + 1))
    (hy₂_lo : 2 ^ K ≤ y₂) (hy₂_hi : y₂ < 2 ^ (K + 1))
    (hw : ∀ i < K, (iterShortcut i y₁ % 2 == 1) = (iterShortcut i y₂ % 2 == 1)) :
    y₁ = y₂ := by
  wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
  · exact (this y₂ y₁ hy₂_lo hy₂_hi hy₁_lo hy₁_hi
      (fun i hi => (hw i hi).symm) (le_of_not_ge hle)).symm
  let w₁ : ℕ → Bool := fun k => iterShortcut k y₁ % 2 == 1
  let w₂ : ℕ → Bool := fun k => iterShortcut k y₂ % 2 == 1
  have hb₁ := collatz_block_eq_wordC K w₁ (fun k => iterShortcut k y₁)
    (fun k _ => by rw [iterShortcut_succ_right]; exact isCollatzStep_shortcutStep _)
  have hb₂ := collatz_block_eq_wordC K w₂ (fun k => iterShortcut k y₂)
    (fun k _ => by rw [iterShortcut_succ_right]; exact isCollatzStep_shortcutStep _)
  have h0₁ : iterShortcut 0 y₁ = y₁ := rfl
  have h0₂ : iterShortcut 0 y₂ = y₂ := rfl
  rw [h0₁] at hb₁
  rw [h0₂] at hb₂
  have ho_eq : onesTotal K w₁ = onesTotal K w₂ := by
    unfold onesTotal
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hi => by simp only [w₁, w₂, hw i hi]
  have hc_eq : wordC K w₁ = wordC K w₂ := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkK : k < K := Finset.mem_range.mp hk
    have hwk : w₁ k = w₂ k := hw k hkK
    have hoa : onesAfter K w₁ k = onesAfter K w₂ k := by
      unfold onesAfter
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Ioo]
      exact and_congr_right fun hi => by simp only [w₁, w₂, hw i hi.2]
    simp only [hwk, hoa]
  rw [← ho_eq, ← hc_eq] at hb₂
  have h2pow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ]; ring
  have hdiff_lt : y₂ - y₁ < 2 ^ K := by omega
  have hy_le : 2 ^ K * iterShortcut K y₁ ≤ 2 ^ K * iterShortcut K y₂ := by
    rw [hb₁, hb₂]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _
  have hk_le : iterShortcut K y₁ ≤ iterShortcut K y₂ :=
    Nat.le_of_mul_le_mul_left hy_le (pow_pos (by decide : 0 < 2) K)
  have h3a_mul : 3 ^ onesTotal K w₁ * (y₂ - y₁) = 2 ^ K * (iterShortcut K y₂ - iterShortcut K y₁) := by
    have hsub1 : 3 ^ onesTotal K w₁ * y₁ + 3 ^ onesTotal K w₁ * (y₂ - y₁) =
        3 ^ onesTotal K w₁ * y₂ := by rw [← Nat.mul_add, Nat.add_sub_of_le hle]
    have hsub2 : 2 ^ K * iterShortcut K y₁ + 2 ^ K * (iterShortcut K y₂ - iterShortcut K y₁) =
        2 ^ K * iterShortcut K y₂ := by rw [← Nat.mul_add, Nat.add_sub_of_le hk_le]
    omega
  have hdvd : 2 ^ K ∣ 3 ^ onesTotal K w₁ * (y₂ - y₁) := ⟨iterShortcut K y₂ - iterShortcut K y₁, h3a_mul⟩
  have hcop : Nat.Coprime (2 ^ K) (3 ^ onesTotal K w₁) :=
    (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow K _
  have hdvd_diff : 2 ^ K ∣ (y₂ - y₁) := hcop.dvd_of_dvd_mul_left hdvd
  have hz : y₂ - y₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hdiff_lt
  omega

theorem two_bucket_low_switch_strict_subentropy_bound :
    ((1 + binEntropy (3 / 10 : ℝ)) / 2 < 17 / 18 ∧
      (18 / 19 : ℝ) < binEntropy (Real.log 2 / Real.log 3)) ∧
    (∀ K : ℕ, 20 ≤ K →
      ((((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y =>
          IsStrictForeverValley y ∧
          evenSwitchPairCount K (fun k => iterShortcut k y % 2 == 1) ≤
            (3 * (K / 2)) / 10)).card : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((17 / 18 : ℝ) * (K : ℝ))) := by
  have h310 := binEntropy_three_tenths_lt_eight_ninths
  have h1819 := eighteen_nineteenths_lt_binEntropy_log2_div_log3
  have hsub : (1 + binEntropy (3 / 10 : ℝ)) / 2 < 17 / 18 := by linarith
  refine ⟨⟨hsub, h1819⟩, ?_⟩
  intro K hK
  set L : ℕ := K / 2
  have hL10 : 10 ≤ L := by dsimp [L]; omega
  set r : ℕ := (3 * L) / 10
  have hr_pos : 0 < r := by dsimp [r]; omega
  have h2r_le_L : 2 * r ≤ L := by dsimp [r]; omega
  let S_A := (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y =>
    IsStrictForeverValley y ∧
    evenSwitchPairCount K (fun k => iterShortcut k y % 2 == 1) ≤ r)
  let B_sw : Finset (Finset (Fin L)) :=
    (Finset.range (r + 1)).biUnion (fun j => (Finset.univ : Finset (Fin L)).powersetCard j)
  let B_tail : Finset (Finset (Fin (L - 1))) := Finset.univ.powerset
  let B_rem : Finset Bool := Finset.univ
  let code : ℕ → Finset (Fin L) × Finset (Fin (L - 1)) × Bool := fun y =>
    let w : ℕ → Bool := fun k => iterShortcut k y % 2 == 1
    let sw := Finset.univ.filter (fun j : Fin L => w (2 * j.val) != w (2 * j.val + 1))
    let eb := Finset.univ.filter (fun j : Fin (L - 1) => w (2 * (j.val + 1)) = true)
    (sw, eb, w (2 * L))
  have hS_card : S_A.card ≤ (B_sw ×ˢ (B_tail ×ˢ B_rem)).card := by
    refine Finset.card_le_card_of_injOn code ?_ ?_
    · intro y hy
      simp only [S_A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hy
      rcases hy with ⟨_, _, hsw⟩
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · let sw := (code y).1
        have hsw_card : sw.card ≤ r := by
          have heq : sw.card = evenSwitchPairCount K (fun k => iterShortcut k y % 2 == 1) := by
            unfold evenSwitchPairCount
            refine Finset.card_bij (fun j _ => j.val)
              (fun j hj => by
                simp only [sw, code, Finset.mem_filter] at hj
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, hj.2⟩)
              (fun _ _ _ _ h => Fin.ext h)
              (fun j hj => by
                simp only [Finset.mem_filter, Finset.mem_range] at hj
                exact ⟨⟨j, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩)
          omega
        exact Finset.mem_biUnion.mpr ⟨sw.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hsw_card),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
      · exact Finset.mem_powerset.mpr (Finset.subset_univ _)
    · intro y₁ hy₁ y₂ hy₂ hceq
      simp only [S_A, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at hy₁ hy₂
      have hy₁_ge1 : 1 ≤ y₁ := le_trans (Nat.one_le_pow K 2 (by decide)) hy₁.1.1
      have hy₂_ge1 : 1 ≤ y₂ := le_trans (Nat.one_le_pow K 2 (by decide)) hy₂.1.1
      have hz1 := bucketA_valley_pair_zero_true_true y₁ hy₁_ge1 hy₁.2.1
      have hz2 := bucketA_valley_pair_zero_true_true y₂ hy₂_ge1 hy₂.2.1
      have h1eq := congrArg Prod.fst hceq
      have h2eq := congrArg (fun p => p.2.1) hceq
      have h3eq := congrArg (fun p => p.2.2) hceq
      refine bucketA_word_inj_on_shell K y₁ y₂ hy₁.1.1 hy₁.1.2 hy₂.1.1 hy₂.1.2 ?_
      intro i hiK
      by_cases hi2L : i = 2 * L
      · subst hi2L; exact h3eq
      · have hi_lt_2L : i < 2 * L := by omega
        set j : ℕ := i / 2
        have hjL : j < L := by omega
        let jFin : Fin L := ⟨j, hjL⟩
        have hsw_mem : (jFin ∈ (code y₁).1) ↔ (jFin ∈ (code y₂).1) := by rw [h1eq]
        simp only [code, Finset.mem_filter, Finset.mem_univ, true_and] at hsw_mem
        have heb_eq : (iterShortcut (2 * j) y₁ % 2 == 1) = (iterShortcut (2 * j) y₂ % 2 == 1) := by
          cases hj0 : j with
          | zero => simp [hz1.1, hz2.1]
          | succ m =>
              let mFin : Fin (L - 1) := ⟨m, by omega⟩
              have hm_mem : (mFin ∈ (code y₁).2.1) ↔ (mFin ∈ (code y₂).2.1) := by rw [h2eq]
              simp only [code, Finset.mem_filter, Finset.mem_univ, true_and, mFin, ← hj0] at hm_mem
              cases ha : (iterShortcut (2 * j) y₁ % 2 == 1) <;>
                cases hb : (iterShortcut (2 * j) y₂ % 2 == 1)
              · rw [← hj0]; exact ha.trans hb.symm
              · exfalso; have := hm_mem.mpr hb; simp [ha] at this
              · exfalso; have := hm_mem.mp ha; simp [hb] at this
              · rw [← hj0]; exact ha.trans hb.symm
        have hparity_i : i = 2 * j ∨ i = 2 * j + 1 := by omega
        rcases hparity_i with hi0 | hi1
        · rw [hi0]; exact heb_eq
        · rw [hi1]
          change (iterShortcut (2 * j + 1) y₁ % 2 == 1) =
            (iterShortcut (2 * j + 1) y₂ % 2 == 1)
          dsimp only [jFin] at hsw_mem
          rw [heb_eq] at hsw_mem
          cases hc : (iterShortcut (2 * j) y₂ % 2 == 1) <;>
            cases hd1 : (iterShortcut (2 * j + 1) y₁ % 2 == 1) <;>
            cases hd2 : (iterShortcut (2 * j + 1) y₂ % 2 == 1)
          · rfl
          · exfalso; simp [hc, hd1, hd2] at hsw_mem
          · exfalso; simp [hc, hd1, hd2] at hsw_mem
          · rfl
          · rfl
          · exfalso; simp [hc, hd1, hd2] at hsw_mem
          · exfalso; simp [hc, hd1, hd2] at hsw_mem
          · rfl
  have hB_sw : (B_sw.card : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * binEntropy (3 / 10 : ℝ)) := by
    have hcard_eq : B_sw.card = ∑ j ∈ Finset.range (r + 1), Nat.choose L j := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => by simp [Finset.card_powersetCard, Fintype.card_fin]
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun s hs₁ hs₂ =>
          hne (by rw [Finset.mem_powersetCard] at hs₁ hs₂; exact hs₁.2.symm.trans hs₂.2)
    have hham := hamming_ball_card_le_exp_binEntropy L r hr_pos h2r_le_L
    have hrL_le : (r : ℝ) / (L : ℝ) ≤ 3 / 10 := by
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      rw [div_le_iff₀ hLpos]
      have h10r : (10 * r : ℕ) ≤ 3 * L := by dsimp [r]; omega
      have h10r_r : (10 : ℝ) * (r : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast h10r
      linarith
    have hent_symm : ∀ x : ℝ, binEntropy (1 - x) = binEntropy x := fun x => by
      unfold binEntropy; rw [show 1 - (1 - x) = x by ring]; ring
    have hent_le : binEntropy ((r : ℝ) / (L : ℝ)) ≤ binEntropy (3 / 10 : ℝ) := by
      rw [← hent_symm ((r : ℝ) / (L : ℝ)), ← hent_symm (3 / 10 : ℝ)]
      have hrL_pos : 0 < (r : ℝ) / (L : ℝ) :=
        div_pos (by exact_mod_cast hr_pos) (by exact_mod_cast (by omega : 0 < L))
      have hrL_half : (r : ℝ) / (L : ℝ) ≤ 1 / 2 := by linarith
      exact binEntropy_strictAntiOn.antitoneOn
        ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hexp_le : (2 : ℝ) ^ ((L : ℝ) * binEntropy ((r : ℝ) / (L : ℝ))) ≤
        (2 : ℝ) ^ ((L : ℝ) * binEntropy (3 / 10 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_le_mul_of_nonneg_left hent_le (Nat.cast_nonneg _)
    have hcast : (B_sw.card : ℝ) = ∑ j ∈ Finset.range (r + 1), (Nat.choose L j : ℝ) := by
      exact_mod_cast hcard_eq
    linarith [hcast, hham, hexp_le]
  have hprod_card : (B_sw ×ˢ (B_tail ×ˢ B_rem)).card = B_sw.card * 2 ^ L := by
    rw [Finset.card_product, Finset.card_product]
    have htail : B_tail.card = 2 ^ (L - 1) := by
      simp [B_tail, Fintype.card_fin]
    have hrem : B_rem.card = 2 := by simp [B_rem]
    rw [htail, hrem, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ L)]
  have hS_real : (S_A.card : ℝ) ≤ (B_sw.card : ℝ) * (2 : ℝ) ^ (L : ℝ) := by
    have h1 : (S_A.card : ℝ) ≤ ((B_sw ×ˢ (B_tail ×ˢ B_rem)).card : ℝ) := by exact_mod_cast hS_card
    have h2 : ((B_sw ×ˢ (B_tail ×ˢ B_rem)).card : ℝ) = (B_sw.card : ℝ) * (2 : ℝ) ^ L := by
      exact_mod_cast hprod_card
    rw [← Real.rpow_natCast (2 : ℝ) L] at h2
    linarith
  have hcomb : (B_sw.card : ℝ) * (2 : ℝ) ^ (L : ℝ) ≤
      (2 : ℝ) ^ ((L : ℝ) * (1 + binEntropy (3 / 10 : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_right hB_sw (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (L : ℝ))
    have heq_pow : (2 : ℝ) ^ ((L : ℝ) * binEntropy (3 / 10 : ℝ)) * (2 : ℝ) ^ (L : ℝ) =
        (2 : ℝ) ^ ((L : ℝ) * (1 + binEntropy (3 / 10 : ℝ))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    linarith
  have h2L_le_K : (2 : ℝ) * (L : ℝ) ≤ (K : ℝ) := by
    have : 2 * L ≤ K := by dsimp [L]; omega
    exact_mod_cast this
  have hexp_final : (L : ℝ) * (1 + binEntropy (3 / 10 : ℝ)) ≤ (17 / 18 : ℝ) * (K : ℝ) := by
    have hpos_ent : 0 ≤ 1 + binEntropy (3 / 10 : ℝ) := by
      have : 0 ≤ binEntropy (3 / 10 : ℝ) := by
        unfold binEntropy
        have h1 : Real.log (3 / 10 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
        have h2 : Real.log (1 - (3 / 10 : ℝ)) < 0 := Real.log_neg (by norm_num) (by norm_num)
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        exact div_nonneg (by nlinarith) hlog2.le
      linarith
    have h1 : (L : ℝ) * (1 + binEntropy (3 / 10 : ℝ)) ≤
        ((K : ℝ) / 2) * (1 + binEntropy (3 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos_ent
    have h2 : ((K : ℝ) / 2) * (1 + binEntropy (3 / 10 : ℝ)) =
        ((1 + binEntropy (3 / 10 : ℝ)) / 2) * (K : ℝ) := by ring
    have h3 : ((1 + binEntropy (3 / 10 : ℝ)) / 2) * (K : ℝ) ≤ (17 / 18 : ℝ) * (K : ℝ) :=
      mul_le_mul_of_nonneg_right hsub.le (Nat.cast_nonneg _)
    linarith
  have hfinal_rpow : (2 : ℝ) ^ ((L : ℝ) * (1 + binEntropy (3 / 10 : ℝ))) ≤
      (2 : ℝ) ^ ((17 / 18 : ℝ) * (K : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_final
  exact le_trans hS_real (le_trans hcomb hfinal_rpow)

end CollatzAnalytic.TwoBucketPairCarryForcing
