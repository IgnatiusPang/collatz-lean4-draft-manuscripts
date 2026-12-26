/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SyracuseKLRegularity
import PostTaoBridge.SyracuseMutualInfoCriteria
import PostTaoBridge.OddCTao2022InterfaceAndProjectiveCore
import PostTaoBridge.OddCCarryAsymmetryAndModThreeFloorCore

/-!
# Odd-`c` `3`-Adic Syracuse KL-Divergence Regularity & `c = 3` Collapse (`PT #279`)

Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) lift of `SyracuseKLRegularity` (`Campaign 15 Phase 2A`),
independent of `AllLevelTwistedFourierDecay` (building directly on `mulOddCEquiv`,
`stationarySyracuseMeasureC_projective_consistency` from `PT #272`, and
`finEntropy_stationarySyracuseMeasureC_one` from `PT #273` with zero cloned helpers):

1. **`syrUniformKL_eq_and_step_difference_le_l1_odd_c`:**
   Records the `mulOddCEquiv` invariance of `syrUniformKL`, the exact identity
   `syrUniformKL s (stationarySyracuseMeasureC c s) = s * log 3 - finEntropy (...)`,
   exact `s = 1` evaluation `syrUniformKL 1 (stationarySyracuseMeasureC c 1) = (2 / 3) * log 2`,
   and the `3`-simplex 1-step KL-to-`ℓ¹` telescoping inequality directly on
   `stationarySyracuseMeasureC c (k + 1)`.
2. **`syracuse_three_adic_kl_uniform_bound_of_tv_decay_odd_c`:**
   Given fine-scale `A = 2` `ℓ¹` decay `≤ C₂ / k^2` on `stationarySyracuseMeasureC c`, proves
   uniform boundedness `0 ≤ syrUniformKL s (stationarySyracuseMeasureC c s) ≤ log 3 + 6 * C₂`
   for all `s ≥ 1` and the high-density `L log L` mass tail
   `∑_{w : M < 3^s π_{c,s}(w)} π_{c,s}(w) ≤ (log 3 + 6 * C₂ + 1 / exp 1) / log M` for all `M > 1`.
3. **`syrUniformKL_c3_collapse_lower_bound`:**
   Sharp `3 ∤ c` failure: for **every** `s ≥ 1`, `stationarySyracuseMeasureC 3 s` is supported
   on the index-`3` subgroup `{w : ZMod (3^s) | 3 ∣ w.val}`, forcing
   `marginal3 s 1 hs (stationarySyracuseMeasureC 3 s) = δ₀` and
   `log 3 ≤ syrUniformKL s (stationarySyracuseMeasureC 3 s)` (strictly exceeding `(2 / 3) * log 2`),
   with exact equality `syrUniformKL 1 (stationarySyracuseMeasureC 3 1) = log 3` and tail mass `1`
   at `M = 2`.
4. **`kl_regularity_five_trap_and_orlicz_witness`:**
   Certifies `3x + 5` trap-cycle compatibility (`{1, 19, 23}` nonzero mod-`3` residues matching
   `π_{5,1}(0) = 0`, `π_{5,1}(1) = 2 / 3`, `π_{5,1}(2) = 1 / 3`, and
   `syrUniformKL 1 π_{5,1} = (2 / 3) * log 2`), signed `c = -1` coverage, and the `1 + KL + MI`
   Orlicz slice bound instantiated on `syrTupleJointLawC c s M` for all `c % 3 ≠ 0`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSyracuseKLRegularityCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCStationaryMomentsAndCheckpointCore
open PostTaoBridge.OddCTao2022InterfaceAndProjectiveCore
open PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore
open PostTaoBridge.OddCCarryAsymmetryAndModThreeFloorCore

noncomputable section

/-! ## 1. Unit Invariance, `s = 1` Evaluation, & 1-Step KL-to-`ℓ¹` Telescoping -/

private lemma klRegC_stationaryC_prob {c : ℤ} (hc : c % 3 ≠ 0) (s : ℕ) :
    (∀ w : ZMod (3 ^ s), 0 ≤ stationarySyracuseMeasureC c s w) ∧
      ∑ w : ZMod (3 ^ s), stationarySyracuseMeasureC c s w = 1 := by
  let e := mulOddCEquiv c s hc
  have hp := stationarySyracuseMeasure_prob s
  refine ⟨fun w => ?_, ?_⟩
  · have hm := stationarySyracuseMeasureC_mul c s hc (e.symm w)
    have hinv : (c : ZMod (3 ^ s)) * e.symm w = w := e.apply_symm_apply w
    rw [hinv] at hm
    rw [hm]
    exact hp.1 (e.symm w)
  · rw [← Equiv.sum_comp e]
    have hrew : (∑ w : ZMod (3 ^ s), stationarySyracuseMeasureC c s (e w)) =
        ∑ w : ZMod (3 ^ s), stationarySyracuseMeasure s w :=
      Finset.sum_congr rfl fun w _ => stationarySyracuseMeasureC_mul c s hc w
    rw [hrew, hp.2]

private lemma klRegC_renewal_iter_prob (c : ℤ) (s t : ℕ) (p : ZMod (3 ^ s) → ℝ)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    (∀ x, 0 ≤ (syracuseRenewalOpC c s)^[t] p x) ∧
      ∑ x, (syracuseRenewalOpC c s)^[t] p x = 1 := by
  induction t with
  | zero => exact ⟨hp_nn, hp_sum⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨syracuseRenewalOpC_nonneg c s _ ih.1,
      (syracuseRenewalOpC_sum_eq c s _).trans ih.2⟩

private lemma klRegC_two_thirds_log_two_lt_log_three :
    (2 / 3 : ℝ) * Real.log 2 < Real.log 3 := by
  have hlt : Real.log ((2 : ℝ) ^ 2) < Real.log ((3 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlt
  push_cast at hlt
  linarith

/-- Odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) KL entropy identity, unit scaling invariance, exact `s = 1`
evaluation `(2 / 3) * log 2`, and 1-step `3`-simplex KL-to-`ℓ¹` telescoping inequality directly on
`stationarySyracuseMeasureC c`. -/
theorem syrUniformKL_eq_and_step_difference_le_l1_odd_c {c : ℤ} (hc : c % 3 ≠ 0) :
    (∀ s : ℕ, 1 ≤ s →
      syrUniformKL s (stationarySyracuseMeasureC c s) =
        syrUniformKL s (stationarySyracuseMeasure s) ∧
      0 ≤ syrUniformKL s (stationarySyracuseMeasureC c s) ∧
      syrUniformKL s (stationarySyracuseMeasureC c s) =
        (s : ℝ) * Real.log 3 - finEntropy (stationarySyracuseMeasureC c s) ∧
      syrUniformKL s (stationarySyracuseMeasureC c s) ≤ (s : ℝ) * Real.log 3) ∧
    (syrUniformKL 1 (stationarySyracuseMeasureC c 1) = (2 / 3 : ℝ) * Real.log 2 ∧
      syrUniformKL 1 (stationarySyracuseMeasureC c 1) < Real.log 3) ∧
    (∀ k : ℕ, 1 ≤ k →
      let φ := ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))
      syrUniformKL (k + 1) (stationarySyracuseMeasureC c (k + 1)) -
        syrUniformKL k (stationarySyracuseMeasureC c k) ≤
        3 * ∑ w : ZMod (3 ^ (k + 1)),
          |stationarySyracuseMeasureC c (k + 1) w -
            (1 / 3 : ℝ) * stationarySyracuseMeasureC c k (φ w)|) := by
  have h1 : ∀ s : ℕ, 1 ≤ s →
      syrUniformKL s (stationarySyracuseMeasureC c s) =
        syrUniformKL s (stationarySyracuseMeasure s) ∧
      0 ≤ syrUniformKL s (stationarySyracuseMeasureC c s) ∧
      syrUniformKL s (stationarySyracuseMeasureC c s) =
        (s : ℝ) * Real.log 3 - finEntropy (stationarySyracuseMeasureC c s) ∧
      syrUniformKL s (stationarySyracuseMeasureC c s) ≤ (s : ℝ) * Real.log 3 := by
    intro s _
    have hp := klRegC_stationaryC_prob hc s
    have hbase := syrUniformKL_eq_and_step_difference_le_l1.1 s
      (stationarySyracuseMeasureC c s) hp.1 hp.2
    exact ⟨syrUniformKL_odd_c_eq c s hc, hbase.1, hbase.2.1, hbase.2.2⟩
  have hs1 : syrUniformKL 1 (stationarySyracuseMeasureC c 1) = (2 / 3 : ℝ) * Real.log 2 := by
    have heq := (h1 1 le_rfl).2.2.1
    rw [heq, finEntropy_stationarySyracuseMeasureC_one hc]
    norm_num
  refine ⟨h1, ⟨hs1, hs1.symm ▸ klRegC_two_thirds_log_two_lt_log_three⟩, ?_⟩
  intro k hk φ
  have hp := klRegC_stationaryC_prob hc (k + 1)
  have hproj := (stationarySyracuseMeasureC_projective_consistency hc).1 k hk
  have hstep := syrUniformKL_eq_and_step_difference_le_l1.2 k
    (stationarySyracuseMeasureC c (k + 1)) hp.1 hp.2
  dsimp only at hstep
  rw [hproj] at hstep
  exact hstep

/-! ## 2. Uniform Odd-`c` `D_KL(π_{c,s} ‖ U_s) ≤ log 3 + 6 * C₂` & `L log L` Tail -/

/-- Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) uniform KL regularity and high-density `L log L`
tail directly from fine-scale `A = 2` `ℓ¹` oscillation decay on `stationarySyracuseMeasureC c`,
with no `AllLevelTwistedFourierDecay` assumption. -/
theorem syracuse_three_adic_kl_uniform_bound_of_tv_decay_odd_c
    {c : ℤ} (hc : c % 3 ≠ 0) (C₂ : ℝ) (hC₂ : 0 ≤ C₂)
    (htv : ∀ k : ℕ, 1 ≤ k →
      ∑ w : ZMod (3 ^ (k + 1)),
        |stationarySyracuseMeasureC c (k + 1) w -
          (1 / 3 : ℝ) * stationarySyracuseMeasureC c k
            (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w)| ≤
        C₂ / ((k : ℝ) ^ 2)) :
    (∀ s : ℕ, 1 ≤ s →
      0 ≤ syrUniformKL s (stationarySyracuseMeasureC c s) ∧
        syrUniformKL s (stationarySyracuseMeasureC c s) ≤ Real.log 3 + 6 * C₂) ∧
    (∀ (s : ℕ) (M : ℝ), 1 ≤ s → 1 < M →
      ∑ w ∈ Finset.univ.filter (fun w : ZMod (3 ^ s) =>
          M < (3 : ℝ) ^ s * stationarySyracuseMeasureC c s w),
        stationarySyracuseMeasureC c s w ≤
        (Real.log 3 + 6 * C₂ + 1 / Real.exp 1) / Real.log M) := by
  have htv_base : ∀ k : ℕ, 1 ≤ k →
      ∑ w : ZMod (3 ^ (k + 1)),
        |stationarySyracuseMeasure (k + 1) w -
          (1 / 3 : ℝ) * stationarySyracuseMeasure k
            (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w)| ≤
        C₂ / ((k : ℝ) ^ 2) := by
    intro k hk
    let ek1 := mulOddCEquiv c (k + 1) hc
    let ek := mulOddCEquiv c k hc
    have hsum_eq :
        (∑ w : ZMod (3 ^ (k + 1)),
          |stationarySyracuseMeasure (k + 1) w -
            (1 / 3 : ℝ) * stationarySyracuseMeasure k
              (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w)|) =
        ∑ w : ZMod (3 ^ (k + 1)),
          |stationarySyracuseMeasureC c (k + 1) w -
            (1 / 3 : ℝ) * stationarySyracuseMeasureC c k
              (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w)| := by
      symm
      rw [← Equiv.sum_comp ek1]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h1 : stationarySyracuseMeasureC c (k + 1) (ek1 w) =
          stationarySyracuseMeasure (k + 1) w :=
        stationarySyracuseMeasureC_mul c (k + 1) hc w
      have hproj : ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) (ek1 w) =
          ek (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w) :=
        projMod3Pow_mulOddC c k (k + 1) (Nat.le_succ k) w
      have h2 : stationarySyracuseMeasureC c k
          (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) (ek1 w)) =
          stationarySyracuseMeasure k
            (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w) := by
        rw [hproj]
        exact stationarySyracuseMeasureC_mul c k hc _
      rw [h1, h2]
    rw [hsum_eq]
    exact htv k hk
  have hbase := syracuse_three_adic_kl_uniform_bound_of_tv_decay C₂ hC₂ htv_base
  refine ⟨fun s hs => by rw [syrUniformKL_odd_c_eq c s hc]; exact hbase.1 s hs, ?_⟩
  intro s M hs hM
  let e := mulOddCEquiv c s hc
  have htail_eq :
      (∑ w ∈ Finset.univ.filter (fun w : ZMod (3 ^ s) =>
          M < (3 : ℝ) ^ s * stationarySyracuseMeasureC c s w),
        stationarySyracuseMeasureC c s w) =
      ∑ w ∈ Finset.univ.filter (fun w : ZMod (3 ^ s) =>
          M < (3 : ℝ) ^ s * stationarySyracuseMeasure s w),
        stationarySyracuseMeasure s w := by
    simp_rw [Finset.sum_filter]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hv : stationarySyracuseMeasureC c s (e w) = stationarySyracuseMeasure s w :=
      stationarySyracuseMeasureC_mul c s hc w
    simp only [hv]
  rw [htail_eq]
  exact hbase.2 s M hs hM

/-! ## 3. Sharp `c = 3` Projective-Collapse Lower Bound (`∀ s ≥ 1`) -/

private lemma klRegC_stepMapC_three_dvd (s k : ℕ) (hs : 1 ≤ s) (x : ZMod (3 ^ s)) :
    3 ∣ (stepMapC 3 s k x).val := by
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  let φ : ZMod (3 ^ s) →+* ZMod 3 :=
    ZMod.castHom (dvd_pow_self 3 (by omega : s ≠ 0)) (ZMod 3)
  have hφ0 : φ (stepMapC 3 s k x) = 0 := by
    unfold stepMapC
    simp only [map_mul, map_add, map_ofNat, Int.cast_ofNat]
    have h30 : (3 : ZMod 3) = 0 := by decide
    simp [h30]
  have hval : φ (stepMapC 3 s k x) = ((stepMapC 3 s k x).val : ZMod 3) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (stepMapC 3 s k x)]
    exact map_natCast φ _
  rw [hval] at hφ0
  exact (ZMod.natCast_eq_zero_iff _ 3).mp hφ0

private lemma klRegC_stationaryC_three_support (s : ℕ) (hs : 1 ≤ s) (y : ZMod (3 ^ s))
    (hnd : ¬ 3 ∣ y.val) : stationarySyracuseMeasureC 3 s y = 0 := by
  have hone : ∀ p : ZMod (3 ^ s) → ℝ, syracuseRenewalOpC 3 s p y = 0 := fun p => by
    unfold syracuseRenewalOpC
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : ∑ k ∈ Finset.Icc 1 (syracusePeriod s),
        (if stepMapC 3 s k x = y then syracuseWeight s k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        split_ifs with heq
        · exfalso; exact hnd (heq ▸ klRegC_stepMapC_three_dvd s k hs x)
        · rfl
    rw [h0, mul_zero]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  unfold stationarySyracuseMeasureC
  rw [Function.iterate_succ_apply']
  exact hone _

private lemma klRegC_three_dvd_finset_card (s : ℕ) (hs : 1 ≤ s) :
    ((Finset.univ : Finset (ZMod (3 ^ s))).filter (fun w => 3 ∣ w.val)).card = 3 ^ (s - 1) := by
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have : NeZero (3 ^ (s - 1)) := ⟨pow_ne_zero (s - 1) (by decide)⟩
  have h3pow : 3 * 3 ^ (s - 1) = 3 ^ s := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  have hcard : ((Finset.univ : Finset (ZMod (3 ^ s))).filter (fun w => 3 ∣ w.val)).card =
      (Finset.univ : Finset (ZMod (3 ^ (s - 1)))).card := by
    symm
    refine Finset.card_bij (fun z _ => ((3 * z.val : ℕ) : ZMod (3 ^ s))) ?_ ?_ ?_
    · intro z _
      have hlt : 3 * z.val < 3 ^ s := by
        have hz : z.val < 3 ^ (s - 1) := ZMod.val_lt z
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hlt]
      exact dvd_mul_right 3 z.val
    · intro z₁ _ z₂ _ heq
      have hlt₁ : 3 * z₁.val < 3 ^ s := by have := ZMod.val_lt z₁; omega
      have hlt₂ : 3 * z₂.val < 3 ^ s := by have := ZMod.val_lt z₂; omega
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      exact ZMod.val_injective (3 ^ (s - 1)) (by omega)
    · intro w hw
      rw [Finset.mem_filter] at hw
      rcases hw.2 with ⟨q, hq⟩
      have hq_lt : q < 3 ^ (s - 1) := by
        have hw_lt : w.val < 3 ^ s := ZMod.val_lt w
        omega
      refine ⟨(q : ZMod (3 ^ (s - 1))), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val]
  rw [hcard, Finset.card_univ, ZMod.card]

/-- Sharp `c = 3` projective-collapse failure across **all** scales `s ≥ 1`:
`stationarySyracuseMeasureC 3 s` concentrates completely on `{w | 3 ∣ w.val}`, forces
`marginal3 s 1 hs (stationarySyracuseMeasureC 3 s) 0 = 1`, obeys
`log 3 ≤ syrUniformKL s (stationarySyracuseMeasureC 3 s)` (strictly above `(2 / 3) * log 2`),
and attains exact equality `syrUniformKL 1 (stationarySyracuseMeasureC 3 1) = log 3` with
tail mass `1` at `M = 2`. -/
theorem syrUniformKL_c3_collapse_lower_bound :
    (∀ (s : ℕ) (hs : 1 ≤ s),
      (∀ w : ZMod (3 ^ s), ¬ 3 ∣ w.val → stationarySyracuseMeasureC 3 s w = 0) ∧
      marginal3 s 1 hs (stationarySyracuseMeasureC 3 s) 0 = 1 ∧
      Real.log 3 ≤ syrUniformKL s (stationarySyracuseMeasureC 3 s) ∧
      (2 / 3 : ℝ) * Real.log 2 < syrUniformKL s (stationarySyracuseMeasureC 3 s)) ∧
    (syrUniformKL 1 (stationarySyracuseMeasureC 3 1) = Real.log 3 ∧
      ∑ w ∈ Finset.univ.filter (fun w : ZMod (3 ^ 1) =>
          (2 : ℝ) < (3 : ℝ) ^ 1 * stationarySyracuseMeasureC 3 1 w),
        stationarySyracuseMeasureC 3 1 w = 1) := by
  have hall : ∀ (s : ℕ) (hs : 1 ≤ s),
      (∀ w : ZMod (3 ^ s), ¬ 3 ∣ w.val → stationarySyracuseMeasureC 3 s w = 0) ∧
      marginal3 s 1 hs (stationarySyracuseMeasureC 3 s) 0 = 1 ∧
      Real.log 3 ≤ syrUniformKL s (stationarySyracuseMeasureC 3 s) ∧
      (2 / 3 : ℝ) * Real.log 2 < syrUniformKL s (stationarySyracuseMeasureC 3 s) := by
    intro s hs
    have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
    have hprob : (∀ x : ZMod (3 ^ s), 0 ≤ stationarySyracuseMeasureC 3 s x) ∧
        ∑ x : ZMod (3 ^ s), stationarySyracuseMeasureC 3 s x = 1 :=
      klRegC_renewal_iter_prob 3 s s
        (fun x : ZMod (3 ^ s) => if x = 0 then (1 : ℝ) else 0)
        (fun x => by split_ifs <;> norm_num) (by simp)
    have hsupp : ∀ w : ZMod (3 ^ s), ¬ 3 ∣ w.val → stationarySyracuseMeasureC 3 s w = 0 :=
      klRegC_stationaryC_three_support s hs
    set S := (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun w => 3 ∣ w.val)
    have hsum_S : ∑ w ∈ S, stationarySyracuseMeasureC 3 s w = 1 := by
      rw [← hprob.2]
      refine Finset.sum_subset (Finset.subset_univ S) fun w _ hw => ?_
      exact hsupp w (fun h3 => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h3⟩))
    have hmarg0 : marginal3 s 1 hs (stationarySyracuseMeasureC 3 s) 0 = 1 := by
      unfold marginal3
      rw [← hprob.2]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h3 : 3 ∣ w.val
      · have hproj0 : ZMod.castHom (Nat.pow_dvd_pow 3 hs) (ZMod (3 ^ 1)) w = 0 := by
          rw [← ZMod.natCast_zmod_val w, map_natCast]
          exact (ZMod.natCast_eq_zero_iff w.val (3 ^ 1)).mpr (by simpa using h3)
        simp [hproj0]
      · simp [hsupp w h3]
    have hkl_ge : Real.log 3 ≤ syrUniformKL s (stationarySyracuseMeasureC 3 s) := by
      have hcardS : (S.card : ℝ) = (3 : ℝ) ^ (s - 1) := by
        exact_mod_cast klRegC_three_dvd_finset_card s hs
      have h3pow_eq : (3 : ℝ) ^ s = 3 * (3 : ℝ) ^ (s - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ']
      have hterm : ∀ w ∈ S,
          stationarySyracuseMeasureC 3 s w * Real.log 3 +
            (stationarySyracuseMeasureC 3 s w - 1 / (3 : ℝ) ^ (s - 1)) ≤
            if stationarySyracuseMeasureC 3 s w = 0 then 0
            else stationarySyracuseMeasureC 3 s w *
              Real.log ((3 : ℝ) ^ s * stationarySyracuseMeasureC 3 s w) := by
        intro w _
        set pw := stationarySyracuseMeasureC 3 s w
        by_cases h0 : pw = 0
        · simp only [h0, ↓reduceIte, zero_mul, zero_add, zero_sub]
          have : (0 : ℝ) ≤ 1 / (3 : ℝ) ^ (s - 1) := by positivity
          linarith
        · have hp_pos : 0 < pw := lt_of_le_of_ne (hprob.1 w) (Ne.symm h0)
          simp only [h0, ↓reduceIte]
          have hlog : Real.log (1 / ((3 : ℝ) ^ (s - 1) * pw)) ≤
              1 / ((3 : ℝ) ^ (s - 1) * pw) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          rw [one_div, Real.log_inv] at hlog
          have hge : 1 - ((3 : ℝ) ^ (s - 1) * pw)⁻¹ ≤ Real.log ((3 : ℝ) ^ (s - 1) * pw) := by
            linarith
          have hmul := mul_le_mul_of_nonneg_left hge hp_pos.le
          have hlhs : pw * (1 - ((3 : ℝ) ^ (s - 1) * pw)⁻¹) = pw - 1 / (3 : ℝ) ^ (s - 1) := by
            have h3ne : (3 : ℝ) ^ (s - 1) ≠ 0 := by positivity
            field_simp [hp_pos.ne', h3ne]
          have hlog_split : Real.log ((3 : ℝ) ^ s * pw) =
              Real.log 3 + Real.log ((3 : ℝ) ^ (s - 1) * pw) := by
            rw [h3pow_eq, mul_assoc, Real.log_mul (by norm_num) (by positivity)]
          rw [hlog_split, mul_add]
          linarith
      have hsum_lb := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum_S, one_mul,
        Finset.sum_const, nsmul_eq_mul, hcardS] at hsum_lb
      have hcancel : (3 : ℝ) ^ (s - 1) * (1 / (3 : ℝ) ^ (s - 1)) = 1 := by
        field_simp [show (3 : ℝ) ^ (s - 1) ≠ 0 by positivity]
      rw [hcancel, sub_self, add_zero] at hsum_lb
      have hkl_S : syrUniformKL s (stationarySyracuseMeasureC 3 s) =
          ∑ w ∈ S, if stationarySyracuseMeasureC 3 s w = 0 then 0
            else stationarySyracuseMeasureC 3 s w *
              Real.log ((3 : ℝ) ^ s * stationarySyracuseMeasureC 3 s w) := by
        unfold syrUniformKL
        refine (Finset.sum_subset (Finset.subset_univ S) fun w _ hw => ?_).symm
        have hz := hsupp w (fun h3 => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h3⟩))
        simp [hz]
      linarith
    exact ⟨hsupp, hmarg0, hkl_ge, lt_of_lt_of_le klRegC_two_thirds_log_two_lt_log_three hkl_ge⟩
  have h10 : stationarySyracuseMeasureC 3 1 0 = 1 := by
    have hm := (hall 1 le_rfl).2.1
    unfold marginal3 at hm
    have hcast_id : ∀ x : ZMod (3 ^ 1),
        ZMod.castHom (Nat.pow_dvd_pow 3 le_rfl) (ZMod (3 ^ 1)) x = x := fun x => by
      rw [ZMod.castHom_self]; rfl
    simp_rw [hcast_id] at hm
    simpa using hm
  have h11 : stationarySyracuseMeasureC 3 1 1 = 0 :=
    klRegC_stationaryC_three_support 1 le_rfl 1 (by decide)
  have h12 : stationarySyracuseMeasureC 3 1 2 = 0 :=
    klRegC_stationaryC_three_support 1 le_rfl 2 (by decide)
  have huni1 : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  have hkl1 : syrUniformKL 1 (stationarySyracuseMeasureC 3 1) = Real.log 3 := by
    unfold syrUniformKL
    rw [huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, h10, h11, h12]
    norm_num
  have htail1 :
      ∑ w ∈ Finset.univ.filter (fun w : ZMod (3 ^ 1) =>
          (2 : ℝ) < (3 : ℝ) ^ 1 * stationarySyracuseMeasureC 3 1 w),
        stationarySyracuseMeasureC 3 1 w = 1 := by
    rw [Finset.sum_filter, huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, h10, h11, h12]
    norm_num
  exact ⟨hall, ⟨hkl1, htail1⟩⟩

/-! ## 4. `3x + 5` Trap Cycles, Signed `c = -1`, `KL + MI` Orlicz Slice, & Principal `#279` -/

private lemma klRegC_syrTupleJointLawC_mass_le_one {c : ℤ} (hc : c % 3 ≠ 0)
    (s M : ℕ) (F : Finset ℕ) :
    (∑ a ∈ F, syrSliceQ s F (syrTupleJointLawC c s M) a) ≤ 1 := by
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have heq : (∑ a ∈ F, syrSliceQ s F (syrTupleJointLawC c s M) a) =
      ∑ a ∈ F, syrSliceQ s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) a :=
    Finset.sum_congr rfl fun a _ => syrSliceQ_odd_c_eq c s M a hc F
  rw [heq]
  exact (UnifiedSyracuseFrontierBridge.forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom.1
    s M F).1

/-- Certified `3x + 5` trap-cycle compatibility (`{1, 19, 23}` nonzero mod-`3` residues matching
`π_{5,1}`), signed `c = -1` exact KL evaluation (`(2 / 3) * log 2`), `c = 3` sharpness
(`syrUniformKL 1 π_{3,1} = log 3 > (2 / 3) * log 2`), and the `1 + KL + MI` Orlicz slice bound
instantiated on `syrTupleJointLawC c s M` for every `c : ℤ` with `c % 3 ≠ 0`. -/
theorem kl_regularity_five_trap_and_orlicz_witness :
    (stationarySyracuseMeasureC 5 1 0 = 0 ∧
      stationarySyracuseMeasureC 5 1 1 = 2 / 3 ∧
      stationarySyracuseMeasureC 5 1 2 = 1 / 3 ∧
      syrUniformKL 1 (stationarySyracuseMeasureC 5 1) = (2 / 3 : ℝ) * Real.log 2 ∧
      syrUniformKL 1 (stationarySyracuseMeasureC (-1) 1) = (2 / 3 : ℝ) * Real.log 2 ∧
      syrUniformKL 1 (stationarySyracuseMeasureC 5 1) <
        syrUniformKL 1 (stationarySyracuseMeasureC 3 1) ∧
      (∀ x ∈ ({1, 19, 23} : Finset ℕ), 0 < stationarySyracuseMeasureC 5 1 (x : ZMod (3 ^ 1)))) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (s M : ℕ) (F : Finset ℕ),
      let p := syrTupleJointLawC c s M
      (∑ a ∈ F, syrSliceQ s F p a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
          f * Real.log (1 + f))) ≤
        1 + syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p) := by
  have hm5 := marginal3_stationaryC_vals (c := 5) (by decide) (N := 1) le_rfl
  have hid : ∀ z : ZMod (3 ^ 1),
      marginal3 1 1 le_rfl (stationarySyracuseMeasureC 5 1) z =
        stationarySyracuseMeasureC 5 1 z := fun z => by
    unfold marginal3
    have hc_id : ∀ x : ZMod (3 ^ 1),
        ZMod.castHom (Nat.pow_dvd_pow 3 le_rfl) (ZMod (3 ^ 1)) x = x := fun x => by
      rw [ZMod.castHom_self]; rfl
    simp_rw [hc_id]; simp [eq_comm]
  have h50 : stationarySyracuseMeasureC 5 1 0 = 0 := by rw [← hid 0]; exact hm5.1
  have h51 : stationarySyracuseMeasureC 5 1 1 = 2 / 3 := by
    rw [← hid 1]; exact (hm5.2.2 (by decide)).1
  have h52 : stationarySyracuseMeasureC 5 1 2 = 1 / 3 := by
    rw [← hid 2]; exact (hm5.2.2 (by decide)).2
  have hkl5 := (syrUniformKL_eq_and_step_difference_le_l1_odd_c (c := 5) (by decide)).2.1.1
  have hklm1 := (syrUniformKL_eq_and_step_difference_le_l1_odd_c (c := -1) (by decide)).2.1.1
  have hkl3 := syrUniformKL_c3_collapse_lower_bound.2.1
  have htrap_pos : ∀ x ∈ ({1, 19, 23} : Finset ℕ),
      0 < stationarySyracuseMeasureC 5 1 (x : ZMod (3 ^ 1)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · change 0 < stationarySyracuseMeasureC 5 1 1; rw [h51]; norm_num
    · have he : ((19 : ℕ) : ZMod (3 ^ 1)) = 1 := by decide
      rw [he, h51]; norm_num
    · have he : ((23 : ℕ) : ZMod (3 ^ 1)) = 2 := by decide
      rw [he, h52]; norm_num
  refine ⟨⟨h50, h51, h52, hkl5, hklm1,
      by rw [hkl5, hkl3]; exact klRegC_two_thirds_log_two_lt_log_three, htrap_pos⟩, ?_⟩
  intro c hc s M F p
  have hp_nn : ∀ a ∈ F, ∀ w : ZMod (3 ^ s), 0 ≤ p a w := fun a _ w =>
    Finset.sum_nonneg fun _ _ => by positivity
  exact slice_orlicz_le_kl_plus_mutual_info.2.1 s F p hp_nn
    (klRegC_syrTupleJointLawC_mass_le_one hc s M F)

/-- **PT `#279` (`odd_c_syracuse_kl_regularity_core`):**
Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) lift of `SyracuseKLRegularity` (`Campaign 15 Phase 2A`),
bundling the exact `s = 1` KL evaluation `(2 / 3) * log 2`, 1-step `3`-simplex KL-to-`ℓ¹`
telescoping inequality, uniform `0 ≤ D_KL(π_{c,s} ‖ U_s) ≤ log 3 + 6 * C₂` regularity and
`L log L` high-density tail directly from fine-scale `A = 2` `ℓ¹` decay (independent of
`AllLevelTwistedFourierDecay`), the `c = 3` projective-collapse lower bound `≥ log 3` across
all `s ≥ 1` (with equality at `s = 1`), `3x + 5` / `c = -1` / `syrTupleJointLawC` witnesses, and
`collatz_conjecture_closed = false`. -/
theorem odd_c_syracuse_kl_regularity_core :
    (∀ (c : ℤ), c % 3 ≠ 0 →
      (syrUniformKL 1 (stationarySyracuseMeasureC c 1) = (2 / 3 : ℝ) * Real.log 2) ∧
      (∀ k : ℕ, 1 ≤ k →
        let φ := ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))
        syrUniformKL (k + 1) (stationarySyracuseMeasureC c (k + 1)) -
          syrUniformKL k (stationarySyracuseMeasureC c k) ≤
          3 * ∑ w : ZMod (3 ^ (k + 1)),
            |stationarySyracuseMeasureC c (k + 1) w -
              (1 / 3 : ℝ) * stationarySyracuseMeasureC c k (φ w)|) ∧
      (∀ C₂ : ℝ, 0 ≤ C₂ →
        (∀ k : ℕ, 1 ≤ k →
          ∑ w : ZMod (3 ^ (k + 1)),
            |stationarySyracuseMeasureC c (k + 1) w -
              (1 / 3 : ℝ) * stationarySyracuseMeasureC c k
                (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w)| ≤
            C₂ / ((k : ℝ) ^ 2)) →
        (∀ s : ℕ, 1 ≤ s →
          0 ≤ syrUniformKL s (stationarySyracuseMeasureC c s) ∧
            syrUniformKL s (stationarySyracuseMeasureC c s) ≤ Real.log 3 + 6 * C₂) ∧
        (∀ (s : ℕ) (M : ℝ), 1 ≤ s → 1 < M →
          ∑ w ∈ Finset.univ.filter (fun w : ZMod (3 ^ s) =>
              M < (3 : ℝ) ^ s * stationarySyracuseMeasureC c s w),
            stationarySyracuseMeasureC c s w ≤
            (Real.log 3 + 6 * C₂ + 1 / Real.exp 1) / Real.log M))) ∧
    (∀ (s : ℕ) (hs : 1 ≤ s),
      marginal3 s 1 hs (stationarySyracuseMeasureC 3 s) 0 = 1 ∧
      Real.log 3 ≤ syrUniformKL s (stationarySyracuseMeasureC 3 s)) ∧
    (syrUniformKL 1 (stationarySyracuseMeasureC 5 1) = (2 / 3 : ℝ) * Real.log 2 ∧
      syrUniformKL 1 (stationarySyracuseMeasureC (-1) 1) = (2 / 3 : ℝ) * Real.log 2 ∧
      syrUniformKL 1 (stationarySyracuseMeasureC 3 1) = Real.log 3 ∧
      syrUniformKL 1 (stationarySyracuseMeasureC 5 1) <
        syrUniformKL 1 (stationarySyracuseMeasureC 3 1)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hw := kl_regularity_five_trap_and_orlicz_witness
  have h3 := syrUniformKL_c3_collapse_lower_bound
  refine ⟨fun _ hc =>
      let r := syrUniformKL_eq_and_step_difference_le_l1_odd_c hc
      ⟨r.2.1.1, r.2.2, fun C₂ hC₂ htv =>
        syracuse_three_adic_kl_uniform_bound_of_tv_decay_odd_c hc C₂ hC₂ htv⟩,
    fun s hs => ⟨(h3.1 s hs).2.1, (h3.1 s hs).2.2.1⟩,
    ⟨hw.1.2.2.2.1, hw.1.2.2.2.2.1, h3.2.1, hw.1.2.2.2.2.2.1⟩,
    ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSyracuseKLRegularityCore

/- APAF Bioinformatics | OddCSyracuseKLRegularityCore.lean | Approved | 2026-12-26 -/
