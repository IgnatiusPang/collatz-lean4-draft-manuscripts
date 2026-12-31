/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore
import CollatzAnalytic.SyracuseUniversalHadamardPostnikovBase
import CollatzAnalytic.SyracuseUniversalAliasingAndOscillationBase
import CollatzAnalytic.SyracuseUniversalMinEntropyAndObstructionsBase
import CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore
import CollatzAnalytic.P5TwinHitChainBellmanFeketeCore
import CollatzAnalytic.ElJaouhariDefinitionalBridgeCore

/-!
# Zero-`sorry` Solution Bridge for the Odd-Prime Syracuse Spectral Atlas (`AtlasSolution`)

Proves every statement in the Mathlib-only contract `AtlasChallenge.lean` by thin definitional
bridges to our kernel-verified `SB #677`, `#731`, `#752`/`#758`, `#758`/`#759`, `#760`, and `#762`
modules, with zero `sorry`, zero `native_decide`, zero top-level `open Classical`, and permitted
axioms `[propext, Quot.sound, Classical.choice]`.

Note: `#print axioms` is intentionally omitted here so `AXIOM_AUDIT_LOG.txt` stays pinned to the
`762` principal declarations; `lake comparator --config comparator_atlas.json --paranoid`
independently enforces the permitted axiom set on every exported declaration.
-/

namespace AtlasChallenge

open scoped BigOperators ENNReal

/-! ## Private Definitional Bridge Helpers -/

private lemma sInf_image_eq_minSyracuseDensity {p : ℕ} (hp : p.Prime) (c : ℤ) (α : ℝ) (M : ℕ) :
    sInf ((fun r => CollatzAnalytic.KrasikovTelescopingLiftBase.normalizedSyracuseDensity p c α M r) ''
        (CollatzAnalytic.KrasikovMdpLiftDualityCore.coprimeModP p (1 + M) : Set ℕ)) =
      CollatzAnalytic.KrasikovFeketeSupermultBase.minSyracuseDensity p c α M := by
  have hne : (CollatzAnalytic.KrasikovMdpLiftDualityCore.coprimeModP p (1 + M)).Nonempty :=
    CollatzAnalytic.KrasikovFeketeSupermultBase.coprimeModP_nonempty hp (by omega)
  unfold CollatzAnalytic.KrasikovFeketeSupermultBase.minSyracuseDensity
  rw [dite_eq_left hne]
  have hfin : ((fun r => CollatzAnalytic.KrasikovTelescopingLiftBase.normalizedSyracuseDensity p c α M r) ''
      (CollatzAnalytic.KrasikovMdpLiftDualityCore.coprimeModP p (1 + M) : Set ℕ)).Finite :=
    (Finset.finite_toSet _).image _
  have himg_ne : ((fun r => CollatzAnalytic.KrasikovTelescopingLiftBase.normalizedSyracuseDensity p c α M r) ''
      (CollatzAnalytic.KrasikovMdpLiftDualityCore.coprimeModP p (1 + M) : Set ℕ)).Nonempty :=
    hne.to_set.image _
  apply le_antisymm
  · obtain ⟨r₀, hr₀, hinf⟩ := Finset.exists_mem_eq_inf' hne
      (CollatzAnalytic.KrasikovTelescopingLiftBase.normalizedSyracuseDensity p c α M)
    rw [hinf]
    exact csInf_le hfin.bddBelow ⟨r₀, hr₀, rfl⟩
  · refine le_csInf himg_ne ?_
    rintro _ ⟨r, hr, rfl⟩
    exact Finset.inf'_le _ hr

private lemma cascadeZ2_eq_natRec (p_bad c : ℝ) (M : ℕ) :
    Nat.rec (motive := fun _ => ℝ) 1
      (fun _ z => ((p_bad * c ^ 2 + (1 - p_bad) * ((1 - p_bad * c) / (1 - p_bad)) ^ 2) / 3) * z +
        (2 / 3) * (p_bad * c ^ 2 + (1 - p_bad) * ((1 - p_bad * c) / (1 - p_bad)) ^ 2)) M =
      CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore.cascadeZ2 p_bad c M := by
  induction M with
  | zero => rfl
  | succ m ih =>
      change ((p_bad * c ^ 2 + (1 - p_bad) * ((1 - p_bad * c) / (1 - p_bad)) ^ 2) / 3) * _ + _ = _
      rw [ih]
      rfl

/-! ## Headline Theorem Bridges (Verbatim Headers Matching `AtlasChallenge.lean`) -/

/-- **Theorem 1 (`SB #731`, Unique `p = 5` Odd-Prime `L^2`-Collision Trichotomy):** -/
theorem odd_prime_l2_supercritical_iff_eq_five :
    ∀ (p : ℕ) (α : ℝ), p.Prime → 5 ≤ p → 0 < α → α < 1 →
      (2 : ℝ) ^ α - 1 = (p : ℝ) ^ (α - 1) →
      let c2 : ℝ := (p : ℝ) * ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1)
      c2 = (p : ℝ) ^ α / ((2 : ℝ) ^ α + 1) ∧
        (1 < c2 ↔ p = 5) ∧
        (p = 5 → (11 / 10 : ℝ) < c2) := by
  intro p α hp h5 hα0 hα1 htwin
  have h := CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.l2_unique_p5_supercritical_trichotomy
    hp h5 hα0 hα1 htwin
  have hc2 : CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase.cQDiag (p : ℝ) α 2 =
      (p : ℝ) * ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1) :=
    CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase.cQDiag_two_eq hα0
  have hc2_5 : CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase.cQDiag 5 α 2 =
      (5 : ℝ) * ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1) :=
    CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase.cQDiag_two_eq hα0
  dsimp only
  rw [← hc2]
  exact ⟨h.1, h.2.1, fun hp5 => by subst hp5; simpa [hc2_5] using h.2.2 rfl⟩

/-- **Theorem 2 (`SB #752` & `#758`, Universal Odd-Prime Postnikov Complex-Hadamard Flatness):** -/
theorem odd_prime_syracuse_complex_hadamard_flatness :
    ∀ (p : ℕ), p.Prime → p % 2 = 1 →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (M : ℕ), 2 ≤ M → ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) →
      ∀ (m m' : ℕ), m < (p - 1) * p ^ (M - 1) → ¬ (p ∣ m) →
        m' < (p - 1) * p ^ M → ¬ (p ∣ m') →
      ∀ (χM : ZMod (p ^ M) → ℂ) (χM1 : ZMod (p ^ (M + 1)) → ℂ),
        (∀ j : ℕ, χM ((2 : ZMod (p ^ M)) ^ j) =
          Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) /
            (((p - 1) * p ^ (M - 1) : ℕ) : ℂ))) →
        (∀ j : ℕ, χM1 ((2 : ZMod (p ^ (M + 1))) ^ j) =
          Complex.exp (2 * Real.pi * Complex.I * ((m' * j : ℕ) : ℂ) /
            (((p - 1) * p ^ M : ℕ) : ℂ))) →
        let G : ℂ := (1 / (((p - 1) * p ^ (M - 1) : ℕ) : ℂ)) *
          ∑ j ∈ Finset.range ((p - 1) * p ^ (M - 1)),
            χM ((2 : ZMod (p ^ M)) ^ j) *
              starRingEnd ℂ
                (χM1 ((((p : ℤ) * (((2 ^ j) % p ^ M : ℕ) : ℤ) + c) : ℤ) : ZMod (p ^ (M + 1))))
        ‖G‖ = 1 / ((p - 1 : ℝ) * (p : ℝ) ^ (((M : ℝ) - 2) / 2)) ∧
          ‖G‖ ^ 2 = 1 / ((p - 1 : ℝ) ^ 2 * (p : ℝ) ^ (M - 2)) := by
  intro p hp hp_odd hord M hM c hc m m' hm_lt hm_ndvd hm'_lt hm'_ndvd χM χM1 hχM hχM1
  have hM1 : 1 ≤ M := by omega
  have hM1' : 1 ≤ M + 1 := by omega
  have hm_mem : m ∈ CollatzAnalytic.primModesPPow p M :=
    CollatzAnalytic.univP_mem_primModesPPow_iff.mpr ⟨hm_lt, hm_ndvd⟩
  have hm'_mem : m' ∈ CollatzAnalytic.primModesPPow p (M + 1) :=
    CollatzAnalytic.univP_mem_primModesPPow_iff.mpr ⟨by simpa using hm'_lt, hm'_ndvd⟩
  have hG_eq :
      (1 / (((p - 1) * p ^ (M - 1) : ℕ) : ℂ)) *
        ∑ j ∈ Finset.range ((p - 1) * p ^ (M - 1)),
          χM ((2 : ZMod (p ^ M)) ^ j) *
            starRingEnd ℂ
              (χM1 ((((p : ℤ) * (((2 ^ j) % p ^ M : ℕ) : ℤ) + c) : ℤ) : ZMod (p ^ (M + 1)))) =
      CollatzAnalytic.syracuseCouplingGP p M c m' m := by
    unfold CollatzAnalytic.syracuseCouplingGP
    congr 1
    refine Finset.sum_nbij (fun j => (2 ^ j) % p ^ M)
      (fun j _ => (CollatzAnalytic.univP_mem_unitModPPow_iff hp).mpr
        ⟨Nat.mod_lt _ (pow_pos hp.pos M),
          CollatzAnalytic.univP_ndvd_mod hM1 fun hd =>
            CollatzAnalytic.univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow hd)⟩)
      (fun a ha b hb hab => by
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
          (CollatzAnalytic.univP_two_pow_modEq_iff_order_dvd hp hp_odd hord M hM1 a b).mp hab)
      (fun w hw => by
        have hw' := (CollatzAnalytic.univP_mem_unitModPPow_iff hp).mp hw
        refine ⟨CollatzAnalytic.dlogPPow p M w,
          Finset.mem_coe.mpr (Finset.mem_range.mpr
            (CollatzAnalytic.univP_dlogPPow_lt hp hp_odd hord hM1 hw'.2)), ?_⟩
        have hc2 := CollatzAnalytic.univP_two_pow_dlogPPow hp hp_odd hord hM1 hw'.2
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hw'.1] using hc2)
      (fun j hj => by
        have hj_lt : j < (p - 1) * p ^ (M - 1) := Finset.mem_range.mp hj
        set w := (2 ^ j) % p ^ M
        have hw_ndvd : ¬ (p ∣ w) := CollatzAnalytic.univP_ndvd_mod hM1 fun hd =>
          CollatzAnalytic.univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow hd)
        have hdlog_w : CollatzAnalytic.dlogPPow p M w = j := by
          have hc1 := CollatzAnalytic.univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM1 hw_ndvd
            (Nat.mod_modEq (2 ^ j) (p ^ M)).symm
          have hlt1 := CollatzAnalytic.univP_dlogPPow_lt hp hp_odd hord hM1 hw_ndvd
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hj_lt] using hc1
        have hchiM_eq : χM ((2 : ZMod (p ^ M)) ^ j) = CollatzAnalytic.chiPPow p M m w := by
          rw [hχM j]
          unfold CollatzAnalytic.chiPPow CollatzAnalytic.eZ
          rw [hdlog_w]
          congr 1
        set u := (((p : ℤ) * (w : ℤ) + c).emod (p ^ (M + 1) : ℤ)).toNat
        have hpc_ndvd : ¬ ((p : ℤ) ∣ (p : ℤ) * (w : ℤ) + c) := fun hd =>
          hc ((dvd_add_right (dvd_mul_right (p : ℤ) (w : ℤ))).mp hd)
        have hu_ndvd : ¬ (p ∣ u) :=
          CollatzAnalytic.univP_ndvd_emod_toNat hp hM1' ((p : ℤ) * (w : ℤ) + c) hpc_ndvd
        set k := CollatzAnalytic.dlogPPow p (M + 1) u
        have hu_modEq : (u : ℤ) ≡ (p : ℤ) * (w : ℤ) + c [ZMOD (p ^ (M + 1) : ℤ)] :=
          CollatzAnalytic.univP_emod_toNat_modEq hp (M + 1) ((p : ℤ) * (w : ℤ) + c)
        have h2k_modEq : ((2 ^ k : ℕ) : ℤ) ≡ (u : ℤ) [ZMOD (p ^ (M + 1) : ℤ)] :=
          Int.natCast_modEq_iff.mpr
            (CollatzAnalytic.univP_two_pow_dlogPPow hp hp_odd hord hM1' hu_ndvd)
        have hzmod : ((((p : ℤ) * (w : ℤ) + c) : ℤ) : ZMod (p ^ (M + 1))) =
            (2 : ZMod (p ^ (M + 1))) ^ k := by
          have hcast := (ZMod.intCast_eq_intCast_iff _ _ (p ^ (M + 1))).mpr
            (h2k_modEq.trans hu_modEq).symm
          rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] at hcast
          exact hcast
        have hchiM1_eq : χM1 ((((p : ℤ) * (w : ℤ) + c) : ℤ) : ZMod (p ^ (M + 1))) =
            CollatzAnalytic.chiPPow p (M + 1) m' u := by
          rw [hzmod, hχM1 k]
          unfold CollatzAnalytic.chiPPow CollatzAnalytic.eZ
          have hsub : M + 1 - 1 = M := by omega
          rw [hsub]
          congr 1
        rw [hchiM_eq, hchiM1_eq])
  dsimp only
  rw [hG_eq]
  exact CollatzAnalytic.syracuseCouplingGP_complex_hadamard_flatness
    hp hp_odd hord M hM c hc m hm_mem m' hm'_mem

/-- **Theorem 3 (`SB #758` & `#759`, Universal Aliasing, Fibre Oscillation, & Artin/Wieferich):** -/
theorem odd_prime_aliasing_fibre_oscillation_and_artin_wieferich :
    (∀ p : ℕ, 3 ≤ p → ∀ α : ℝ, 0 < α →
      ((p : ℝ) * (1 - (2 : ℝ) ^ (-α)) / (1 + (2 : ℝ) ^ (-α)) < 1 ↔
        α < Real.log (((p : ℝ) + 1) / ((p : ℝ) - 1)) / Real.log 2)) ∧
    (∀ (p : ℕ) [NeZero p], 3 ≤ p → p % 2 = 1 →
      (∀ a : Fin p → ℝ, ∀ B : ℝ, (∑ i : Fin p, a i) = 0 → (∀ i, |a i| ≤ B) →
        (∑ i : Fin p, max (a i) 0) ≤ ((p / 2 : ℕ) : ℝ) * B) ∧
      (∀ c a : Fin p → ℝ, ∀ B : ℝ, (∑ i : Fin p, a i) = 0 → (∀ i, |a i| ≤ B) →
        |∑ i : Fin p, c i * a i| ≤
          ((p / 2 : ℕ) : ℝ) *
            (Finset.univ.sup' Finset.univ_nonempty c -
              Finset.univ.inf' Finset.univ_nonempty c) * B) ∧
      (let a_sharp : Fin p → ℝ := fun i =>
          if i.val < p / 2 then 1 else if i.val = p / 2 then 0 else -1
       let c_sharp : Fin p → ℝ := fun i => if i.val < p / 2 then 1 else 0
       (∑ i : Fin p, a_sharp i) = 0 ∧
       (∀ i : Fin p, |a_sharp i| ≤ 1) ∧
       (∑ i : Fin p, max (a_sharp i) 0) = ((p / 2 : ℕ) : ℝ) ∧
       |∑ i : Fin p, c_sharp i * a_sharp i| = ((p / 2 : ℕ) : ℝ) ∧
       (Finset.univ.sup' Finset.univ_nonempty c_sharp -
         Finset.univ.inf' Finset.univ_nonempty c_sharp) = 1)) ∧
    (orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) ∧
      orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1) ∧
      orderOf (2 : ZMod (11 ^ 2)) = 11 * (11 - 1) ∧
      orderOf (2 : ZMod (13 ^ 2)) = 13 * (13 - 1) ∧
      orderOf (2 : ZMod (19 ^ 2)) = 19 * (19 - 1) ∧
      orderOf (2 : ZMod (29 ^ 2)) = 29 * (29 - 1) ∧
      orderOf (2 : ZMod (37 ^ 2)) = 37 * (37 - 1)) ∧
    ((orderOf (2 : ZMod 7) = 3 ∧ orderOf (2 : ZMod 7) < 6 ∧
        orderOf (2 : ZMod 49) = 21 ∧ orderOf (2 : ZMod 49) < 42 ∧
        ∀ j : ℕ, (2 ^ j * 3) % 7 ∈ ({3, 5, 6} : Finset ℕ)) ∧
      (orderOf (2 : ZMod 17) = 8 ∧ orderOf (2 : ZMod 17) < 16 ∧
        orderOf (2 : ZMod 289) = 136 ∧ orderOf (2 : ZMod 289) < 272)) ∧
    (Nat.Prime 1093 ∧
      2 ^ 1092 % (1093 ^ 2) = 1 ∧
      2 ^ 364 % (1093 ^ 2) = 1 ∧
      orderOf (2 : ZMod 1093) = 364 ∧
      orderOf (2 : ZMod 1093) < 1092 ∧
      orderOf (2 : ZMod (1093 ^ 2)) = 364 ∧
      orderOf (2 : ZMod (1093 ^ 2)) < 1093 * 1092) :=
  ⟨fun p hp α hα => CollatzAnalytic.cTwoP_lt_one_iff_all_odd_prime.1 p hp α hα,
   fun _ _ hp3 hp_odd => CollatzAnalytic.odd_p_elem_fibre_oscillation_exact hp3 hp_odd,
   CollatzAnalytic.artin_primitive_prime_witness_family,
   CollatzAnalytic.non_primitive_root_obstructions_p7_p17,
   CollatzAnalytic.wieferich_prime_1093_obstruction⟩

/-- **Theorem 4 (`SB #677`, `L^2`-Bounded `3`-Adic Mandelbrot Cascade Negative-Moment Barrier):** -/
theorem mandelbrot_cascade_l2_bounded_negative_moment_blowup :
    (∀ (p_bad c : ℝ), 0 < p_bad → p_bad < 1 → 0 < c → c < 1 →
      let wHi : ℝ := (1 - p_bad * c) / (1 - p_bad)
      let ew2 : ℝ := p_bad * c ^ 2 + (1 - p_bad) * wHi ^ 2
      let Z2 : ℕ → ℝ := Nat.rec 1 (fun _ z => (ew2 / 3) * z + (2 / 3) * ew2)
      let leafMom : ℝ → ℕ → ℝ := fun s M => (p_bad * c ^ s + (1 - p_bad) * wHi ^ s) ^ M
      p_bad * c + (1 - p_bad) * wHi = 1 ∧
      (ew2 < 3 → ∀ M : ℕ, Z2 M ≤ max 1 (2 * ew2 / (3 - ew2))) ∧
      (∀ q : ℝ, 0 < q → ∀ M : ℕ, 1 ≤ M →
        q * Real.log (1 / c) - Real.log (1 / p_bad) ≤ (1 / (M : ℝ)) * Real.log (leafMom (-q) M))) ∧
    (let p_bad : ℝ := 1 / 100
     let c : ℝ := 1 / 100
     let wHi : ℝ := (1 - p_bad * c) / (1 - p_bad)
     let ew2 : ℝ := p_bad * c ^ 2 + (1 - p_bad) * wHi ^ 2
     let Z2 : ℕ → ℝ := Nat.rec 1 (fun _ z => (ew2 / 3) * z + (2 / 3) * ew2)
     let leafMom : ℝ → ℕ → ℝ := fun s M => (p_bad * c ^ s + (1 - p_bad) * wHi ^ s) ^ M
     wHi = 101 / 100 ∧
     ew2 = 10099 / 10000 ∧
     ew2 / 3 < 1 ∧
     (∀ M : ℕ, Z2 M ≤ 20198 / 19901) ∧
     (∀ q : ℝ, 1 < q → ∀ M : ℕ, 1 ≤ M →
       0 < (q - 1) * Real.log 100 ∧
       (q - 1) * Real.log 100 ≤ (1 / (M : ℝ)) * Real.log (leafMom (-q) M))) := by
  rcases CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore.cascade_l2_bounded_and_w3_r23b_instances with
    ⟨hgen, hw_eq, hew_eq, hdiv, hZ2, hlog, _⟩
  refine ⟨fun p_bad c hp0 hp1 hc0 hc1 => ?_, ?_⟩
  · have hg := hgen hp0 hp1 hc0 hc1
    refine ⟨hg.1, fun hlt M => ?_, hg.2.2⟩
    simpa only [cascadeZ2_eq_natRec p_bad c M,
      CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore.cascadeEW2,
      CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore.cascadeWHi] using hg.2.1 hlt M
  · refine ⟨hw_eq, hew_eq, hdiv, fun M => ?_, hlog⟩
    simpa only [cascadeZ2_eq_natRec (1 / 100) (1 / 100) M] using hZ2 M

/-- **Theorem 5 (`SB #762`, Pure-Kernel Level-`B = 6` `p = 5` `p5_twin` Fekete Floor & Local Dimension `< 9 / 7`):** -/
theorem p5_twin_pure_kernel_fekete_floor_and_alpha_max_lt_nine_sevenths :
    ∀ α : ℝ, 0 < α → α < 1 → (2 : ℝ) ^ α - 1 = (5 : ℝ) ^ (α - 1) →
      let cop5 : ℕ → Finset ℕ := fun k => (Finset.range (5 ^ k)).filter (fun r => r % 5 ≠ 0)
      let oddChild5 : ℕ → ℕ → ℕ := fun k r₀ =>
        ((((5 : ℤ) * (r₀ : ℤ) + 1) * (((5 ^ k + 1) / 2 : ℕ) : ℤ)) % ((5 ^ k : ℕ) : ℤ)).toNat
      let klStep5 : ℕ → (ℕ → ℝ) → ℕ → ℝ := fun k lam r =>
        let D := Nat.totient (5 ^ k)
        (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
          ∑ j ∈ Finset.range D,
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
              ∑ r₀ ∈ cop5 (k - 1), if oddChild5 k r₀ = (2 ^ j * r) % 5 ^ k then lam r₀ else 0
      let klIter5 : ℕ → ℕ → ℝ := Nat.rec (fun _ => 1) (fun m g => klStep5 (m + 2) g)
      let lam5 : ℝ := (5 : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)
      let hNorm5 : ℕ → ℕ → ℝ := fun M r => klIter5 M r / lam5 ^ M
      let minH5 : ℕ → ℝ := fun M => sInf ((fun r => hNorm5 M r) '' (cop5 (1 + M) : Set ℕ))
      let rhoStar : ℝ := ⨆ M : {M : ℕ // 1 ≤ M}, (minH5 M.1) ^ ((1 : ℝ) / (M.1 : ℝ))
      (632 / 1000 : ℝ) ≤ rhoStar ∧
        1 - Real.log rhoStar / Real.log 5 < (9 / 7 : ℝ) ∧
        1 - Real.log rhoStar / Real.log 5 < (13 / 10 : ℝ) ∧
        1 - Real.log rhoStar / Real.log 5 < (7 / 4 : ℝ) := by
  intro α hα0 hα1 htwin
  have hα_eq : α = CollatzAnalytic.TwinRootElementaryBoundsBase.twinRootS 5 :=
    CollatzAnalytic.TwinRootElementaryBoundsBase.twinRoot_eq_of_spec (by decide) hα0 hα1 htwin
  subst hα_eq
  intro cop5 oddChild5 klStep5 klIter5 lam5 hNorm5 minH5 rhoStar
  have hiter_eq : ∀ M : ℕ,
      klIter5 M = CollatzAnalytic.KrasikovTelescopingLiftBase.klLiftIter 5 1
        (CollatzAnalytic.TwinRootElementaryBoundsBase.twinRootS 5) 1 (fun _ => 1) M := by
    intro M
    induction M with
    | zero => rfl
    | succ m ih =>
        funext r
        change klStep5 (m + 2) (klIter5 m) r = _
        rw [ih]
        have hk : m + 2 = 1 + m + 1 := by omega
        rw [hk]
        rfl
  have hnorm_eq : ∀ M r, hNorm5 M r =
      CollatzAnalytic.KrasikovTelescopingLiftBase.normalizedSyracuseDensity 5 1
        (CollatzAnalytic.TwinRootElementaryBoundsBase.twinRootS 5) M r := fun M r => by
    change klIter5 M r / lam5 ^ M = _
    rw [hiter_eq M]; rfl
  have hrho : rhoStar = CollatzAnalytic.KrasikovFeketeSupermultBase.feketeKrasikovFloor 5
      (CollatzAnalytic.TwinRootElementaryBoundsBase.twinRootS 5) := by
    change (⨆ M : {M : ℕ // 1 ≤ M}, (minH5 M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) = _
    unfold CollatzAnalytic.KrasikovFeketeSupermultBase.feketeKrasikovFloor
    congr 1; funext M
    change (sInf ((fun r => hNorm5 M.1 r) '' (cop5 (1 + M.1) : Set ℕ))) ^ ((1 : ℝ) / (M.1 : ℝ)) = _
    have hfun : (fun r => hNorm5 M.1 r) =
        CollatzAnalytic.KrasikovTelescopingLiftBase.normalizedSyracuseDensity 5 1
          (CollatzAnalytic.TwinRootElementaryBoundsBase.twinRootS 5) M.1 := funext (hnorm_eq M.1)
    rw [hfun]
    exact congrArg (· ^ ((1 : ℝ) / (M.1 : ℝ)))
      (sInf_image_eq_minSyracuseDensity (by decide : Nat.Prime 5) 1
        (CollatzAnalytic.TwinRootElementaryBoundsBase.twinRootS 5) M.1)
  rw [hrho]
  exact ⟨CollatzAnalytic.p5_twin_fekete_ge_632_div_1000.1,
    CollatzAnalytic.p5_twin_alpha_max_lt_nine_sevenths.1,
    CollatzAnalytic.p5_twin_alpha_max_lt_nine_sevenths.2,
    lt_trans CollatzAnalytic.p5_twin_alpha_max_lt_nine_sevenths.2 (by norm_num)⟩

/-- **Theorem 6 (`SB #760`, El Jaouhari `SyracuseReport.density` <-> `statSyracuseDensity`):** -/
theorem eljaouhari_syracuse_density_c_inv_twist_bridge_and_separation :
    let cop3 : ℕ → Finset ℕ := fun k => (Finset.range (3 ^ k)).filter (fun r => r % 3 ≠ 0)
    let oddChild3 : ℤ → ℕ → ℕ → ℕ := fun c k r₀ =>
      ((((3 : ℤ) * (r₀ : ℤ) + c) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) % ((3 ^ k : ℕ) : ℤ)).toNat
    let klStep3 : ℤ → ℕ → (ℕ → ℝ) → ℕ → ℝ := fun c k lam r =>
      let D := Nat.totient (3 ^ k)
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ)))⁻¹ *
        ∑ j ∈ Finset.range D,
          (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * (3 / 2 : ℝ) *
            ∑ r₀ ∈ cop3 (k - 1), if oddChild3 c k r₀ = (2 ^ j * r) % 3 ^ k then lam r₀ else 0
    let hNorm3 : ℤ → ℕ → ℕ → ℝ := fun c => Nat.rec (fun _ => 1) (fun m g => klStep3 c (m + 2) g)
    let seed3 : ℤ → ℕ → ℝ := fun c u =>
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, hNorm3 c 1 (u + j * 3)
    let stat3 : ℤ → ℕ → ℕ → ℝ := fun c => Nat.rec (seed3 c) (fun m g => klStep3 c (m + 2) g)
    (∃ letterLaw : PMF ℕ+, ∀ a : ℕ+, letterLaw a = (2 : ℝ≥0∞)⁻¹ ^ (a : ℕ)) ∧
    ∀ letterLaw : PMF ℕ+, (∀ a : ℕ+, letterLaw a = (2 : ℝ≥0∞)⁻¹ ^ (a : ℕ)) →
      let affineStep : (n : ℕ) → ℕ+ → ZMod (3 ^ n) → ZMod (3 ^ (n + 1)) := fun n a z =>
        ((2 : ZMod (3 ^ (n + 1))) ^ (a : ℕ))⁻¹ * (3 * (z.val : ZMod (3 ^ (n + 1))) + 1)
      let ejLaw : (n : ℕ) → PMF (ZMod (3 ^ n)) :=
        Nat.rec (PMF.pure 0) (fun n law => letterLaw.bind (fun a => law.map (affineStep n a)))
      let ejDensity : (n : ℕ) → ZMod (3 ^ n) → ℝ := fun n r =>
        (2 / 3 : ℝ) * (3 : ℝ) ^ n * (ejLaw n r).toReal
      (∀ k : ℕ, 1 ≤ k → ∀ c : ℤ, ¬ ((3 : ℤ) ∣ c) → ∀ r ∈ cop3 k,
        stat3 c (k - 1) r = ejDensity k ((c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k)))) ∧
      (stat3 1 1 7 = 4 / 21 ∧
        ejDensity 2 (7 : ZMod 9) = 4 / 21 ∧
        stat3 5 1 1 = 32 / 21 ∧
        ejDensity 2 ((5 : ZMod 9)⁻¹ * (1 : ZMod 9)) = 32 / 21 ∧
        ejDensity 2 ((5 : ZMod 9) * (1 : ZMod 9)) ≠ 32 / 21 ∧
        ejDensity 2 (-(1 : ZMod 9)) ≠ 32 / 21 ∧
        ejDensity 2 (1 : ZMod 9) ≠ 32 / 21) ∧
      ((∃ ℓ : ℝ, 0 < ℓ ∧ ∀ n : ℕ, 1 ≤ n → ∀ r ∈ cop3 n,
          ℓ ≤ ejDensity n (r : ZMod (3 ^ n))) →
        (⨆ M : {M : ℕ // 1 ≤ M},
          (sInf ((fun r => hNorm3 1 M.1 r) '' (cop3 (1 + M.1) : Set ℕ))) ^
            ((1 : ℝ) / (M.1 : ℝ))) = 1) := by
  intro cop3 oddChild3 klStep3 hNorm3 seed3 stat3
  have hlam3 : CollatzAnalytic.KrasikovTelescopingLiftBase.kirchhoffLamP 3 1 = 1 := by
    unfold CollatzAnalytic.KrasikovTelescopingLiftBase.kirchhoffLamP; norm_num
  have hstep3 : ∀ (c : ℤ) (k : ℕ) (lam : ℕ → ℝ) (r : ℕ),
      klStep3 c k lam r = CollatzAnalytic.KrasikovMdpLiftDualityCore.klCycleSum 3 c k 1 lam r := by
    intro c k lam r
    change (1 - (2 : ℝ) ^ (-((Nat.totient (3 ^ k) : ℕ) : ℝ)))⁻¹ *
        ∑ j ∈ Finset.range (Nat.totient (3 ^ k)),
          (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * (3 / 2 : ℝ) *
            ∑ r₀ ∈ cop3 (k - 1), (if oddChild3 c k r₀ = (2 ^ j * r) % 3 ^ k then lam r₀ else 0) = _
    unfold CollatzAnalytic.KrasikovMdpLiftDualityCore.klCycleSum
      CollatzAnalytic.KrasikovMdpLiftDualityCore.dualCP
      CollatzAnalytic.KrasikovMdpLiftDualityCore.coprimeModP
      CollatzAnalytic.KrasikovMdpLiftDualityCore.oddChildModP
      CollatzAnalytic.KrasikovMdpLiftDualityCore.mul2PowP
    simp only [mul_one, Real.rpow_one, Nat.cast_ofNat]
    rfl
  have hhnorm3 : ∀ (c : ℤ) (M : ℕ),
      hNorm3 c M = CollatzAnalytic.KrasikovTelescopingLiftBase.normalizedSyracuseDensity 3 c 1 M := by
    intro c M
    induction M with
    | zero =>
        funext r
        change (1 : ℝ) = _
        unfold CollatzAnalytic.KrasikovTelescopingLiftBase.normalizedSyracuseDensity
        simp [CollatzAnalytic.KrasikovTelescopingLiftBase.klLiftIter]
    | succ m ih =>
        funext r
        change klStep3 c (m + 2) (hNorm3 c m) r = _
        rw [hstep3, ih]
        unfold CollatzAnalytic.KrasikovTelescopingLiftBase.normalizedSyracuseDensity
        simp only [hlam3, one_pow, div_one, CollatzAnalytic.KrasikovTelescopingLiftBase.klLiftIter]
        have hk : m + 2 = 1 + m + 1 := by omega
        rw [hk]
  have hseed3 : ∀ c : ℤ,
      seed3 c = CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase.statSeedModP 3 c 1 := by
    intro c; funext u
    change (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, hNorm3 c 1 (u + j * 3) = _
    rw [hhnorm3 c 1]
    unfold CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase.statSeedModP
    simp only [Nat.cast_ofNat]
  have hstat3 : ∀ (c : ℤ) (M : ℕ),
      stat3 c M = CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase.statSyracuseDensity 3 c 1 M := by
    intro c M
    induction M with
    | zero =>
        change seed3 c = _
        rw [hseed3 c]
        funext r
        unfold CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase.statSyracuseDensity
        simp [CollatzAnalytic.KrasikovTelescopingLiftBase.klLiftIter]
    | succ m ih =>
        funext r
        change klStep3 c (m + 2) (stat3 c m) r = _
        rw [hstep3, ih]
        unfold CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase.statSyracuseDensity
        simp only [hlam3, one_pow, div_one, CollatzAnalytic.KrasikovTelescopingLiftBase.klLiftIter]
        have hk : m + 2 = 1 + m + 1 := by omega
        rw [hk]
  refine ⟨⟨CollatzAnalytic.ElJaouhariDefinitionalBridgeBase.ejLetterLaw, fun _ => rfl⟩,
    fun letterLaw hletter => ?_⟩
  have hL : letterLaw = CollatzAnalytic.ElJaouhariDefinitionalBridgeBase.ejLetterLaw :=
    PMF.ext hletter
  subst hL
  intro affineStep ejLaw ejDensity
  have hlaw : ∀ n : ℕ, ejLaw n = CollatzAnalytic.ElJaouhariDefinitionalBridgeBase.ejSyracuseLaw n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        change CollatzAnalytic.ElJaouhariDefinitionalBridgeBase.ejLetterLaw.bind
          (fun a => (ejLaw n).map (affineStep n a)) = _
        rw [ih]; rfl
  have hdens : ∀ (n : ℕ) (r : ZMod (3 ^ n)),
      ejDensity n r = CollatzAnalytic.ElJaouhariDefinitionalBridgeBase.ejDensity n r := fun n r => by
    change (2 / 3 : ℝ) * (3 : ℝ) ^ n * (ejLaw n r).toReal = _
    rw [hlaw n]; rfl
  refine ⟨fun k hk c hc r hr => ?_, ?_, fun hEJ => ?_⟩
  · rw [hstat3 c (k - 1), hdens]
    exact CollatzAnalytic.ElJaouhariDefinitionalBridgeCore.eljaouhari_density_eq_statSyracuseDensity
      k hk hc r hr
  · have hsep := CollatzAnalytic.ElJaouhariDefinitionalBridgeCore.eljaouhari_bridge_nonvacuity_and_twist_separation
    simp only [hstat3, hdens]
    exact hsep
  · have hEJ' : CollatzAnalytic.ElJaouhariDefinitionalBridgeBase.ejUniformAtomFloor := by
      rcases hEJ with ⟨ℓ, hℓ, hbd⟩
      exact ⟨ℓ, hℓ, fun n hn r hr => by simpa only [hdens] using hbd n hn r hr⟩
    have hrho_eq : (⨆ M : {M : ℕ // 1 ≤ M},
        (sInf ((fun r => hNorm3 1 M.1 r) '' (cop3 (1 + M.1) : Set ℕ))) ^
          ((1 : ℝ) / (M.1 : ℝ))) =
        CollatzAnalytic.KrasikovFeketeSupermultBase.feketeKrasikovFloor 3 1 := by
      unfold CollatzAnalytic.KrasikovFeketeSupermultBase.feketeKrasikovFloor
      congr 1; funext M
      rw [hhnorm3 1 M.1]
      exact congrArg (· ^ ((1 : ℝ) / (M.1 : ℝ)))
        (sInf_image_eq_minSyracuseDensity Nat.prime_three 1 1 M.1)
    rw [hrho_eq]
    exact (CollatzAnalytic.ElJaouhariDefinitionalBridgeCore.eljaouhari_mainTheoremA_implies_feketeKrasikovFloor_eq_one hEJ').2

end AtlasChallenge

/- APAF Bioinformatics | AtlasSolution.lean | Approved | 2026-12-31 -/
