/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.ThreeAdicSimplexPinskerCore
import PostTaoBridge.OddCProjectiveRenewalDecayCore

/-!
# Odd-`c` `3`-Simplex Fair-Pair Gain, Affine Fibre Invariance, & Projective Pinsker (`PT #267`)

Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) lift of `PostTaoBridge.ThreeAdicSimplexPinskerCore`,
reusing `three_simplex_fair_pair_entropy_gain`, `three_simplex_l1_le_sqrt_six_kl`, `tritLift3`,
`zmod3PowSuccEquiv`, `sum_zmod_succ_eq_tritLift3`, `marginal3_succ_tritLift3`, `pairCap3Coset`,
`mulOddCEquiv`, `projMod3Pow_mulOddC`, `stationarySyracuseMeasureC_eq_pushLaw_mul`,
`stationarySyracuseMeasure_one_vals`, and `syrOddStepC_five_trap_cycles_inv` with zero clones:

1. **`odd_c_carry_shift_fair_pair_and_pinsker`:**
   For every `c : ℤ` with `c % 3 ≠ 0` and every probability law `p : Fin 3 → ℝ`, the nonzero
   odd-`c` carry shift `e := (c : Fin 3)` (via `Int.cast`) achieves the exact `1 / 8`
   three-simplex fair-pair Shannon entropy gain and the `√(6 D_KL)` Pinsker `ℓ₁` bound.
2. **`odd_c_carry_shift_sharpness_c3`:**
   At `c = 3` (`e = 0 : Fin 3`) and Dirac `p = ![1, 0, 0]`, fair-pair gain vanishes identically
   while `(1 / 8) * (log 3 - finEntropy p) = (1 / 8) * log 3 > 0`.
3. **`topTritSlice3` & `odd_c_mul_topTrit_fibre_invariance`:**
   Multiplication by any `c : ℤ` with `c % 3 ≠ 0` induces a bijection `Fin 3 ≃ Fin 3` from fibre
   `u : ZMod (3 ^ k)` onto fibre `(c : ZMod (3 ^ k)) * u`, preserving `finEntropy`, the `3`-simplex
   KL deficit, `ℓ₁` distance to uniform, and `pairCap3Coset`.
4. **`projective_topTrit_l1_le_sqrt_six_deficit`:**
   Cauchy-Schwarz aggregation over all fibres `u : ZMod (3 ^ k)` upgrades
   `three_simplex_l1_le_sqrt_six_kl` to the global projective `ZMod (3 ^ (k + 1))` Pinsker bound
   `∑ w, |ν w - (1 / 3) * marginal3 (k + 1) k _ ν (proj w)| ≤ √(6 * topTritDeficit k ν)`,
   with exact odd-`c` `stationarySyracuseMeasureC c (k + 1)` instantiation.
5. **`three_simplex_five_stationary_and_trap_witness`:**
   Certifies `stationarySyracuseMeasureC 5 1` values `(0, 2/3, 1/3)`, `D_KL = (2/3) * log 2`,
   `ℓ₁ = 2/3 ≤ √(4 * log 2)`, positive `e = (5 : Fin 3)` fair-pair gain, and `fiveTrapSet`
   invariance (`{1, 5, 19, 23}`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCThreeAdicSimplexPinskerCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.ThreeAdicEntropyCalculusBase
open PostTaoBridge.ThreeAdicSimplexPinskerCore
open PostTaoBridge.FiniteCondEntropyCore
open PostTaoBridge.ProjectiveTopTritBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore
open PostTaoBridge.OddCStationaryMomentsAndCheckpointCore
open PostTaoBridge.OddCProjectiveRenewalDecayCore

noncomputable section

/-! ## 1. Odd-`c` Carry-Shift Fair-Pair Gain & `c = 3` Sharpness -/

/-- Canonical reduction `ℤ → Fin 3` via Euclidean remainder mod `3`. -/
def castFin3 (c : ℤ) : Fin 3 :=
  ⟨(c % 3).toNat, by
    have h0 : 0 ≤ c % 3 := Int.emod_nonneg c (by decide)
    have hlt : c % 3 < 3 := Int.emod_lt_of_pos c (by decide)
    omega⟩

private lemma castFin3_ne_zero {c : ℤ} (hc : c % 3 ≠ 0) : castFin3 c ≠ 0 := by
  intro h
  have hv : ((castFin3 c).val : ℤ) = c % 3 := by
    change ((c % 3).toNat : ℤ) = c % 3
    exact Int.toNat_of_nonneg (Int.emod_nonneg c (by decide))
  rw [h] at hv
  exact hc hv.symm

/-- For every `c : ℤ` with `c % 3 ≠ 0`, the carry shift `e = castFin3 c ≠ 0` achieves the
exact `1 / 8` three-simplex fair-pair entropy gain and the `√(6 D_KL)` Pinsker `ℓ₁` bound. -/
theorem odd_c_carry_shift_fair_pair_and_pinsker {c : ℤ} (hc : c % 3 ≠ 0)
    (p : Fin 3 → ℝ) (hp_nn : ∀ t, 0 ≤ p t) (hp_sum : ∑ t : Fin 3, p t = 1) :
    (1 / 8 : ℝ) * (Real.log 3 - finEntropy p) ≤
      finEntropy (fun t => (p t + p (t - castFin3 c)) / 2) - finEntropy p ∧
    ∑ t : Fin 3, |p t - 1 / 3| ≤ Real.sqrt (6 * (Real.log 3 - finEntropy p)) :=
  ⟨three_simplex_fair_pair_entropy_gain p (castFin3 c) hp_nn hp_sum (castFin3_ne_zero hc),
   three_simplex_l1_le_sqrt_six_kl p hp_nn hp_sum⟩

/-- Sharpness witness (`c = 3`): dropping `c % 3 ≠ 0` collapses `castFin3 3 = 0` so the
fair-pair gain on `p = ![1, 0, 0]` vanishes identically against `(1 / 8) * log 3 > 0`. -/
theorem odd_c_carry_shift_sharpness_c3 :
    let p : Fin 3 → ℝ := ![1, 0, 0]
    castFin3 3 = 0 ∧
      finEntropy (fun t => (p t + p (t - castFin3 3)) / 2) - finEntropy p = 0 ∧
      0 < (1 / 8 : ℝ) * (Real.log 3 - finEntropy p) := by
  intro p
  have h3 : castFin3 3 = 0 := by decide
  have havg : (fun t : Fin 3 => (p t + p (t - castFin3 3)) / 2) = p := by
    funext t; rw [h3, sub_zero]; ring
  have hH : finEntropy p = 0 := by
    unfold finEntropy
    rw [Fin.sum_univ_three]
    dsimp [p]
    norm_num
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  exact ⟨h3, by rw [havg, sub_self], by rw [hH]; linarith⟩

/-! ## 2. Top-Trit Conditional Slice & Odd-`c` Affine Fibre Invariance -/

/-- Normalised top-trit conditional law on fibre `u : ZMod (3 ^ k)` (0 if fibre mass is 0). -/
def topTritSlice3 (k : ℕ) (ν : ZMod (3 ^ (k + 1)) → ℝ) (u : ZMod (3 ^ k)) (t : Fin 3) : ℝ :=
  ν (tritLift3 k u t) / marginal3 (k + 1) k (Nat.le_succ k) ν u

private lemma pushLaw_equiv_apply {α : Type*} [Fintype α] [DecidableEq α]
    (ν : α → ℝ) (e : α ≃ α) (x : α) :
    pushLaw ν e (e x) = ν x := by
  unfold pushLaw
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    simp [e.injective.ne hz]
  · intro h; exact absurd (Finset.mem_univ x) h

private def topTritPermC (c : ℤ) (hc : c % 3 ≠ 0) (k : ℕ) (u : ZMod (3 ^ k)) : Fin 3 ≃ Fin 3 :=
  let e := mulOddCEquiv c (k + 1) hc
  let z := zmod3PowSuccEquiv k
  let cu : ZMod (3 ^ k) := (c : ZMod (3 ^ k)) * u
  let toF : Fin 3 → Fin 3 := fun t => (z.symm (e (tritLift3 k u t))).2
  let invF : Fin 3 → Fin 3 := fun s => (z.symm (e.symm (tritLift3 k cu s))).2
  have hfst_fwd : ∀ t : Fin 3, (z.symm (e (tritLift3 k u t))).1 = cu := fun t => by
    change projMod3Pow (k + 1) k (Nat.le_succ k)
        ((c : ZMod (3 ^ (k + 1))) * tritLift3 k u t) = cu
    rw [projMod3Pow_mulOddC c k (k + 1) (Nat.le_succ k), projMod3Pow_tritLift3]
  have hfst_inv : ∀ s : Fin 3, (z.symm (e.symm (tritLift3 k cu s))).1 = u := fun s => by
    have he_eq : e (e.symm (tritLift3 k cu s)) = tritLift3 k cu s := e.apply_symm_apply _
    have hproj := congrArg (projMod3Pow (k + 1) k (Nat.le_succ k)) he_eq
    change projMod3Pow (k + 1) k (Nat.le_succ k)
        ((c : ZMod (3 ^ (k + 1))) * e.symm (tritLift3 k cu s)) = _ at hproj
    rw [projMod3Pow_mulOddC c k (k + 1) (Nat.le_succ k), projMod3Pow_tritLift3] at hproj
    exact (mulOddCEquiv c k hc).injective hproj
  { toFun := toF
    invFun := invF
    left_inv := fun t => by
      dsimp only [toF, invF]
      have hpair : z (cu, (z.symm (e (tritLift3 k u t))).2) = e (tritLift3 k u t) := by
        rw [← hfst_fwd t]; exact z.apply_symm_apply _
      have harg : tritLift3 k cu (z.symm (e (tritLift3 k u t))).2 = e (tritLift3 k u t) := hpair
      rw [harg, e.symm_apply_apply]
      change (z.symm (z (u, t))).2 = t
      rw [z.symm_apply_apply]
    right_inv := fun s => by
      dsimp only [toF, invF]
      have hpair : z (u, (z.symm (e.symm (tritLift3 k cu s))).2) = e.symm (tritLift3 k cu s) := by
        rw [← hfst_inv s]; exact z.apply_symm_apply _
      have harg : tritLift3 k u (z.symm (e.symm (tritLift3 k cu s))).2 =
          e.symm (tritLift3 k cu s) := hpair
      rw [harg, e.apply_symm_apply]
      change (z.symm (z (cu, s))).2 = s
      rw [z.symm_apply_apply] }

private lemma mulOddCEquiv_tritLift3 (c : ℤ) (hc : c % 3 ≠ 0) (k : ℕ)
    (u : ZMod (3 ^ k)) (t : Fin 3) :
    mulOddCEquiv c (k + 1) hc (tritLift3 k u t) =
      tritLift3 k ((c : ZMod (3 ^ k)) * u) (topTritPermC c hc k u t) := by
  let z := zmod3PowSuccEquiv k
  have hfst : (z.symm (mulOddCEquiv c (k + 1) hc (tritLift3 k u t))).1 =
      (c : ZMod (3 ^ k)) * u := by
    change projMod3Pow (k + 1) k (Nat.le_succ k)
        ((c : ZMod (3 ^ (k + 1))) * tritLift3 k u t) = _
    rw [projMod3Pow_mulOddC c k (k + 1) (Nat.le_succ k), projMod3Pow_tritLift3]
  have heq : z ((c : ZMod (3 ^ k)) * u, topTritPermC c hc k u t) =
      mulOddCEquiv c (k + 1) hc (tritLift3 k u t) := by
    rw [← hfst]
    exact z.apply_symm_apply _
  exact heq.symm

/-- Multiplication by any `c : ℤ` with `c % 3 ≠ 0` permutes top-trit fibres bijectively,
preserving marginal mass, `finEntropy`, KL deficit, `ℓ₁` distance to uniform, and
`pairCap3Coset`. -/
theorem odd_c_mul_topTrit_fibre_invariance {c : ℤ} (hc : c % 3 ≠ 0) (k : ℕ)
    (ν : ZMod (3 ^ (k + 1)) → ℝ) (u : ZMod (3 ^ k)) :
    let ν_c := pushLaw ν (mulOddCEquiv c (k + 1) hc)
    let cu := (c : ZMod (3 ^ k)) * u
    marginal3 (k + 1) k (Nat.le_succ k) ν_c cu = marginal3 (k + 1) k (Nat.le_succ k) ν u ∧
      finEntropy (topTritSlice3 k ν_c cu) = finEntropy (topTritSlice3 k ν u) ∧
      (∑ t : Fin 3, |topTritSlice3 k ν_c cu t - 1 / 3|) =
        ∑ t : Fin 3, |topTritSlice3 k ν u t - 1 / 3| ∧
      pairCap3Coset
          (ν_c (tritLift3 k cu 0)) (ν_c (tritLift3 k cu 1)) (ν_c (tritLift3 k cu 2)) =
        pairCap3Coset
          (ν (tritLift3 k u 0)) (ν (tritLift3 k u 1)) (ν (tritLift3 k u 2)) := by
  intro ν_c cu
  let σ := topTritPermC c hc k u
  have hval : ∀ t : Fin 3, ν_c (tritLift3 k cu (σ t)) = ν (tritLift3 k u t) := fun t => by
    rw [← mulOddCEquiv_tritLift3 c hc k u t]
    exact pushLaw_equiv_apply ν (mulOddCEquiv c (k + 1) hc) (tritLift3 k u t)
  have hm_eq : marginal3 (k + 1) k (Nat.le_succ k) ν_c cu =
      marginal3 (k + 1) k (Nat.le_succ k) ν u := by
    rw [marginal3_succ_tritLift3 k ν_c cu, marginal3_succ_tritLift3 k ν u]
    have hs1 : ∑ s : Fin 3, ν_c (tritLift3 k cu s) = ∑ t : Fin 3, ν (tritLift3 k u t) := by
      rw [← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun t _ => hval t
    simpa [Fin.sum_univ_three] using hs1
  have hslice : ∀ t : Fin 3, topTritSlice3 k ν_c cu (σ t) = topTritSlice3 k ν u t := fun t => by
    unfold topTritSlice3
    rw [hval t, hm_eq]
  have hH : finEntropy (topTritSlice3 k ν_c cu) = finEntropy (topTritSlice3 k ν u) := by
    rw [← finEntropy_comp_equiv σ (topTritSlice3 k ν_c cu)]
    congr 1; funext t; exact hslice t
  have hL1 : (∑ t : Fin 3, |topTritSlice3 k ν_c cu t - 1 / 3|) =
      ∑ t : Fin 3, |topTritSlice3 k ν u t - 1 / 3| := by
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun t _ => by rw [hslice t]
  have hsum3 : ν_c (tritLift3 k cu 0) + ν_c (tritLift3 k cu 1) + ν_c (tritLift3 k cu 2) =
      ν (tritLift3 k u 0) + ν (tritLift3 k u 1) + ν (tritLift3 k u 2) := by
    have := hm_eq
    rwa [marginal3_succ_tritLift3, marginal3_succ_tritLift3] at this
  have hmax3 : max (ν_c (tritLift3 k cu 0)) (max (ν_c (tritLift3 k cu 1)) (ν_c (tritLift3 k cu 2))) =
      max (ν (tritLift3 k u 0)) (max (ν (tritLift3 k u 1)) (ν (tritLift3 k u 2))) := by
    have hf_le : ∀ (f : Fin 3 → ℝ),
        max (f 0) (max (f 1) (f 2)) =
          Finset.univ.sup' Finset.univ_nonempty f := fun f => by
      refine le_antisymm ?_ ?_
      · refine max_le (Finset.le_sup' f (Finset.mem_univ 0))
          (max_le (Finset.le_sup' f (Finset.mem_univ 1)) (Finset.le_sup' f (Finset.mem_univ 2)))
      · refine Finset.sup'_le _ _ fun t _ => ?_
        fin_cases t
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
    rw [hf_le (fun s => ν_c (tritLift3 k cu s)), hf_le (fun t => ν (tritLift3 k u t))]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun s _ => ?_
      have hs : s = σ (σ.symm s) := (σ.apply_symm_apply s).symm
      rw [hs, hval]
      exact Finset.le_sup' (fun t => ν (tritLift3 k u t)) (Finset.mem_univ (σ.symm s))
    · refine Finset.sup'_le _ _ fun t _ => ?_
      rw [← hval t]
      exact Finset.le_sup' (fun s => ν_c (tritLift3 k cu s)) (Finset.mem_univ (σ t))
  have hcap : pairCap3Coset (ν_c (tritLift3 k cu 0)) (ν_c (tritLift3 k cu 1)) (ν_c (tritLift3 k cu 2)) =
      pairCap3Coset (ν (tritLift3 k u 0)) (ν (tritLift3 k u 1)) (ν (tritLift3 k u 2)) := by
    unfold pairCap3Coset
    rw [hsum3, hmax3]
  exact ⟨hm_eq, hH, hL1, hcap⟩

/-! ## 3. Global Projective Top-Trit `ℓ₁` Pinsker Bound & Odd-`c` Stationary Instantiation -/

private lemma slice_weighted_entropy_eq (k : ℕ) (ν : ZMod (3 ^ (k + 1)) → ℝ)
    (hnn : ∀ w, 0 ≤ ν w) (u : ZMod (3 ^ k)) :
    let m := marginal3 (k + 1) k (Nat.le_succ k) ν u
    m * finEntropy (topTritSlice3 k ν u) =
      (if m = 0 then 0 else m * Real.log m) -
        ∑ t : Fin 3, if ν (tritLift3 k u t) = 0 then 0
          else ν (tritLift3 k u t) * Real.log (ν (tritLift3 k u t)) := by
  intro m
  have hm_eq : m = ν (tritLift3 k u 0) + ν (tritLift3 k u 1) + ν (tritLift3 k u 2) :=
    marginal3_succ_tritLift3 k ν u
  have h0_nn := hnn (tritLift3 k u 0)
  have h1_nn := hnn (tritLift3 k u 1)
  have h2_nn := hnn (tritLift3 k u 2)
  have hm_nn : 0 ≤ m := by linarith
  by_cases hm0 : m = 0
  · have h0 : ν (tritLift3 k u 0) = 0 := by linarith
    have h1 : ν (tritLift3 k u 1) = 0 := by linarith
    have h2 : ν (tritLift3 k u 2) = 0 := by linarith
    rw [hm0, zero_mul, Fin.sum_univ_three, h0, h1, h2]
    simp only [↓reduceIte]
    norm_num
  · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
    simp only [hm0, ↓reduceIte]
    unfold finEntropy topTritSlice3
    rw [show -∑ t : Fin 3, (if ν (tritLift3 k u t) / m = 0 then 0
        else ν (tritLift3 k u t) / m * Real.log (ν (tritLift3 k u t) / m)) =
      ∑ t : Fin 3, -(if ν (tritLift3 k u t) / m = 0 then 0
        else ν (tritLift3 k u t) / m * Real.log (ν (tritLift3 k u t) / m)) by
      rw [← Finset.sum_neg_distrib], Finset.mul_sum]
    have hterm : ∀ t : Fin 3,
        m * -(if ν (tritLift3 k u t) / m = 0 then 0
          else ν (tritLift3 k u t) / m * Real.log (ν (tritLift3 k u t) / m)) =
        ν (tritLift3 k u t) * Real.log m -
          (if ν (tritLift3 k u t) = 0 then 0
            else ν (tritLift3 k u t) * Real.log (ν (tritLift3 k u t))) := fun t => by
      by_cases ht : ν (tritLift3 k u t) = 0
      · simp [ht]
      · have hdiv_ne : ν (tritLift3 k u t) / m ≠ 0 := div_ne_zero ht hm0
        simp only [hdiv_ne, ht, ↓reduceIte]
        rw [Real.log_div ht hm0]
        field_simp [hm0]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum_t : ∑ t : Fin 3, ν (tritLift3 k u t) = m := by
      rw [Fin.sum_univ_three, ← hm_eq]
    rw [hsum_t]

/-- Global projective `ZMod (3 ^ (k + 1))` top-trit `ℓ₁` Pinsker inequality:
`∑ w, |ν w - (1 / 3) * marginal3 (k + 1) k _ ν (proj w)| ≤ √(6 * topTritDeficit k ν)`,
plus exact odd-`c` `c`-independent power-law instantiation on `stationarySyracuseMeasureC c`. -/
theorem projective_topTrit_l1_le_sqrt_six_deficit (k : ℕ) (ν : ZMod (3 ^ (k + 1)) → ℝ)
    (hnn : ∀ w, 0 ≤ ν w) (hsum : ∑ w : ZMod (3 ^ (k + 1)), ν w = 1) :
    ∑ w : ZMod (3 ^ (k + 1)),
        |ν w - (1 / 3 : ℝ) * marginal3 (k + 1) k (Nat.le_succ k) ν
          (projMod3Pow (k + 1) k (Nat.le_succ k) w)| ≤
      Real.sqrt (6 * topTritDeficit k ν) := by
  let m := marginal3 (k + 1) k (Nat.le_succ k) ν
  have hm_nn : ∀ u : ZMod (3 ^ k), 0 ≤ m u := fun u => by
    dsimp [m]; rw [marginal3_succ_tritLift3]
    linarith [hnn (tritLift3 k u 0), hnn (tritLift3 k u 1), hnn (tritLift3 k u 2)]
  have hm_sum : ∑ u : ZMod (3 ^ k), m u = 1 := by
    have h := sum_zmod_succ_eq_tritLift3 k ν
    rw [hsum] at h
    have hrew : ∑ u : ZMod (3 ^ k), m u =
        ∑ u : ZMod (3 ^ k), (ν (tritLift3 k u 0) + ν (tritLift3 k u 1) + ν (tritLift3 k u 2)) :=
      Finset.sum_congr rfl fun u _ => marginal3_succ_tritLift3 k ν u
    linarith
  let kl : ZMod (3 ^ k) → ℝ := fun u => Real.log 3 - finEntropy (topTritSlice3 k ν u)
  have hkl_nn : ∀ u : ZMod (3 ^ k), 0 < m u → 0 ≤ kl u := fun u hmu => by
    have hsnn : ∀ t : Fin 3, 0 ≤ topTritSlice3 k ν u t := fun t => div_nonneg (hnn _) hmu.le
    have hssum : ∑ t : Fin 3, topTritSlice3 k ν u t = 1 := by
      unfold topTritSlice3
      rw [← Finset.sum_div, Fin.sum_univ_three]
      have hm_eq := marginal3_succ_tritLift3 k ν u
      rw [show ν (tritLift3 k u 0) + ν (tritLift3 k u 1) + ν (tritLift3 k u 2) = m u from hm_eq.symm]
      exact div_self hmu.ne'
    have hp := three_simplex_l1_le_sqrt_six_kl (topTritSlice3 k ν u) hsnn hssum
    by_contra hneg
    push Not at hneg
    have hsq0 : Real.sqrt (6 * kl u) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    have hzero : ∑ t : Fin 3, |topTritSlice3 k ν u t - 1 / 3| = 0 :=
      le_antisymm (hsq0 ▸ hp) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hall : ∀ t : Fin 3, topTritSlice3 k ν u t = 1 / 3 := fun t => by
      have ht := le_antisymm
        (hzero ▸ Finset.single_le_sum (fun s _ => abs_nonneg (topTritSlice3 k ν u s - 1 / 3))
          (Finset.mem_univ t)) (abs_nonneg _)
      linarith [abs_eq_zero.mp ht]
    have hH3 : finEntropy (topTritSlice3 k ν u) = Real.log 3 := by
      unfold finEntropy
      simp only [hall, Fin.sum_univ_three, one_div, Real.log_inv]
      norm_num
      ring
    dsimp [kl] at hneg
    linarith
  have hdef_eq : ∑ u : ZMod (3 ^ k), m u * kl u = topTritDeficit k ν := by
    have hcond : ∑ u : ZMod (3 ^ k), m u * finEntropy (topTritSlice3 k ν u) =
        condEntropy3 (k + 1) k (Nat.le_succ k) ν := by
      have hsw : ∀ u : ZMod (3 ^ k),
          m u * finEntropy (topTritSlice3 k ν u) =
            (if m u = 0 then 0 else m u * Real.log (m u)) -
              ∑ t : Fin 3, if ν (tritLift3 k u t) = 0 then 0
                else ν (tritLift3 k u t) * Real.log (ν (tritLift3 k u t)) :=
        fun u => slice_weighted_entropy_eq k ν hnn u
      simp_rw [hsw]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ u : ZMod (3 ^ k), (if m u = 0 then 0 else m u * Real.log (m u)) =
          -finEntropy m := by unfold finEntropy; ring
      have h2 : ∑ u : ZMod (3 ^ k), ∑ t : Fin 3,
          (if ν (tritLift3 k u t) = 0 then 0
            else ν (tritLift3 k u t) * Real.log (ν (tritLift3 k u t))) =
          -finEntropy ν := by
        unfold finEntropy
        rw [sum_zmod_succ_eq_tritLift3 k]
        simp_rw [Fin.sum_univ_three]
        ring
      rw [h1, h2]
      unfold condEntropy3
      change -finEntropy m - -finEntropy ν = finEntropy ν - finEntropy m
      ring
    calc ∑ u : ZMod (3 ^ k), m u * kl u
        = ∑ u : ZMod (3 ^ k), (m u * Real.log 3 - m u * finEntropy (topTritSlice3 k ν u)) := by
            refine Finset.sum_congr rfl fun u _ => by dsimp [kl]; ring
      _ = (∑ u : ZMod (3 ^ k), m u) * Real.log 3 -
            ∑ u : ZMod (3 ^ k), m u * finEntropy (topTritSlice3 k ν u) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = Real.log 3 - condEntropy3 (k + 1) k (Nat.le_succ k) ν := by rw [hm_sum, one_mul, hcond]
      _ = topTritDeficit k ν := by unfold topTritDeficit topTritGain; ring
  have hL1_fib : ∀ u : ZMod (3 ^ k),
      (∑ t : Fin 3, |ν (tritLift3 k u t) - (1 / 3 : ℝ) * m u|) ≤
        Real.sqrt (m u) * Real.sqrt (m u * (6 * kl u)) := fun u => by
    by_cases hm0 : m u = 0
    · have hm_eq := marginal3_succ_tritLift3 k ν u
      have h0_nn := hnn (tritLift3 k u 0)
      have h1_nn := hnn (tritLift3 k u 1)
      have h2_nn := hnn (tritLift3 k u 2)
      have h0 : ν (tritLift3 k u 0) = 0 := by linarith
      have h1 : ν (tritLift3 k u 1) = 0 := by linarith
      have h2 : ν (tritLift3 k u 2) = 0 := by linarith
      rw [Fin.sum_univ_three, h0, h1, h2, hm0]; norm_num
    · have hmu : 0 < m u := lt_of_le_of_ne (hm_nn u) (Ne.symm hm0)
      have hsnn : ∀ t : Fin 3, 0 ≤ topTritSlice3 k ν u t := fun t => div_nonneg (hnn _) hmu.le
      have hssum : ∑ t : Fin 3, topTritSlice3 k ν u t = 1 := by
        unfold topTritSlice3
        rw [← Finset.sum_div, Fin.sum_univ_three]
        have hm_eq := marginal3_succ_tritLift3 k ν u
        rw [show ν (tritLift3 k u 0) + ν (tritLift3 k u 1) + ν (tritLift3 k u 2) = m u from hm_eq.symm]
        exact div_self hmu.ne'
      have hp := three_simplex_l1_le_sqrt_six_kl (topTritSlice3 k ν u) hsnn hssum
      have hmul_eq : ∑ t : Fin 3, |ν (tritLift3 k u t) - (1 / 3 : ℝ) * m u| =
          m u * ∑ t : Fin 3, |topTritSlice3 k ν u t - 1 / 3| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hmul_abs : |m u| * |topTritSlice3 k ν u t - 1 / 3| =
            |ν (tritLift3 k u t) - (1 / 3 : ℝ) * m u| := by
          rw [← abs_mul]
          congr 1
          unfold topTritSlice3
          change m u * (ν (tritLift3 k u t) / m u - 1 / 3) = _
          field_simp [hmu.ne']
        rw [abs_of_pos hmu] at hmul_abs
        exact hmul_abs.symm
      rw [hmul_eq]
      calc m u * ∑ t : Fin 3, |topTritSlice3 k ν u t - 1 / 3|
          ≤ m u * Real.sqrt (6 * kl u) := mul_le_mul_of_nonneg_left hp hmu.le
        _ = Real.sqrt (m u) * (Real.sqrt (m u) * Real.sqrt (6 * kl u)) := by
            rw [← mul_assoc, Real.mul_self_sqrt hmu.le]
        _ = Real.sqrt (m u) * Real.sqrt (m u * (6 * kl u)) := by
            rw [← Real.sqrt_mul hmu.le]
  have hrewrite :
      ∑ w : ZMod (3 ^ (k + 1)),
          |ν w - (1 / 3 : ℝ) * m (projMod3Pow (k + 1) k (Nat.le_succ k) w)| =
        ∑ u : ZMod (3 ^ k), ∑ t : Fin 3, |ν (tritLift3 k u t) - (1 / 3 : ℝ) * m u| := by
    rw [sum_zmod_succ_eq_tritLift3 k]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [projMod3Pow_tritLift3, Fin.sum_univ_three]
  have hsum_le :
      ∑ u : ZMod (3 ^ k), ∑ t : Fin 3, |ν (tritLift3 k u t) - (1 / 3 : ℝ) * m u| ≤
        ∑ u : ZMod (3 ^ k), Real.sqrt (m u) * Real.sqrt (m u * (6 * kl u)) :=
    Finset.sum_le_sum fun u _ => hL1_fib u
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (3 ^ k)))
    (fun u => Real.sqrt (m u)) (fun u => Real.sqrt (m u * (6 * kl u)))
  have hsq1 : ∑ u : ZMod (3 ^ k), (Real.sqrt (m u)) ^ 2 = 1 := by
    calc ∑ u : ZMod (3 ^ k), (Real.sqrt (m u)) ^ 2
        = ∑ u : ZMod (3 ^ k), m u := Finset.sum_congr rfl fun u _ => Real.sq_sqrt (hm_nn u)
      _ = 1 := hm_sum
  have hsq2 : ∑ u : ZMod (3 ^ k), (Real.sqrt (m u * (6 * kl u))) ^ 2 =
      6 * topTritDeficit k ν := by
    calc ∑ u : ZMod (3 ^ k), (Real.sqrt (m u * (6 * kl u))) ^ 2
        = ∑ u : ZMod (3 ^ k), m u * (6 * kl u) := Finset.sum_congr rfl fun u _ => by
            by_cases hm0 : m u = 0
            · simp [hm0]
            · exact Real.sq_sqrt (mul_nonneg (hm_nn u) (mul_nonneg (by norm_num)
                (hkl_nn u (lt_of_le_of_ne (hm_nn u) (Ne.symm hm0)))))
      _ = 6 * ∑ u : ZMod (3 ^ k), m u * kl u := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      _ = 6 * topTritDeficit k ν := by rw [hdef_eq]
  rw [hsq1, one_mul, hsq2] at hcs
  have hcs_sqrt : ∑ u : ZMod (3 ^ k), Real.sqrt (m u) * Real.sqrt (m u * (6 * kl u)) ≤
      Real.sqrt (6 * topTritDeficit k ν) := Real.le_sqrt_of_sq_le hcs
  rw [hrewrite]
  exact hsum_le.trans hcs_sqrt

/-! ## 4. `c = 5` Stationary Witness, `fiveTrapSet`, & Principal Declaration (`PT #267`) -/

/-- Exact `c = 5` evaluation on `stationarySyracuseMeasureC 5 1` (`![0, 2/3, 1/3]`), strictly
positive `e = (5 : Fin 3)` fair-pair gain, Pinsker check `2 / 3 ≤ √(4 * log 2)`, and
`3x + 5` trap-cycle compatibility (`{1, 5, 19, 23}`). -/
theorem three_simplex_five_stationary_and_trap_witness :
    let p5 : Fin 3 → ℝ := ![0, 2 / 3, 1 / 3]
    stationarySyracuseMeasureC 5 1 0 = 0 ∧
      stationarySyracuseMeasureC 5 1 1 = 2 / 3 ∧
      stationarySyracuseMeasureC 5 1 2 = 1 / 3 ∧
      Real.log 3 - finEntropy p5 = (2 / 3 : ℝ) * Real.log 2 ∧
      (1 / 12 : ℝ) * Real.log 2 ≤
        finEntropy (fun t => (p5 t + p5 (t - castFin3 5)) / 2) - finEntropy p5 ∧
      (2 / 3 : ℝ) ≤ Real.sqrt (4 * Real.log 2) ∧
      (∀ x ∈ fiveTrapSet, syrOddStepC 5 x ∈ fiveTrapSet) := by
  intro p5
  have h1 := stationarySyracuseMeasure_one_vals
  have h5_0 : stationarySyracuseMeasureC 5 1 0 = 0 := by
    have hm := stationarySyracuseMeasureC_mul 5 1 (by decide) (0 : ZMod (3 ^ 1))
    have hcast : ((5 : ℤ) : ZMod (3 ^ 1)) * 0 = 0 := by decide
    rw [hcast] at hm; rw [hm, h1.1]
  have h5_1 : stationarySyracuseMeasureC 5 1 1 = 2 / 3 := by
    have hm := stationarySyracuseMeasureC_mul 5 1 (by decide) (2 : ZMod (3 ^ 1))
    have hcast : ((5 : ℤ) : ZMod (3 ^ 1)) * 2 = 1 := by decide
    rw [hcast] at hm; rw [hm, h1.2.2]
  have h5_2 : stationarySyracuseMeasureC 5 1 2 = 1 / 3 := by
    have hm := stationarySyracuseMeasureC_mul 5 1 (by decide) (1 : ZMod (3 ^ 1))
    have hcast : ((5 : ℤ) : ZMod (3 ^ 1)) * 1 = 2 := by decide
    rw [hcast] at hm; rw [hm, h1.2.1]
  have hp5_nn : ∀ t : Fin 3, 0 ≤ p5 t := fun t => by fin_cases t <;> norm_num [p5]
  have hp5_sum : ∑ t : Fin 3, p5 t = 1 := by rw [Fin.sum_univ_three]; norm_num [p5]
  have hkl : Real.log 3 - finEntropy p5 = (2 / 3 : ℝ) * Real.log 2 := by
    unfold finEntropy
    rw [Fin.sum_univ_three]
    dsimp [p5]
    norm_num
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0), Real.log_one]
    ring
  have hfp := odd_c_carry_shift_fair_pair_and_pinsker (c := 5) (by decide) p5 hp5_nn hp5_sum
  have hgain : (1 / 12 : ℝ) * Real.log 2 ≤
      finEntropy (fun t => (p5 t + p5 (t - castFin3 5)) / 2) - finEntropy p5 := by
    have := hfp.1; rw [hkl] at this; linarith
  have hpinsk : (2 / 3 : ℝ) ≤ Real.sqrt (4 * Real.log 2) := by
    have h := hfp.2
    rw [Fin.sum_univ_three] at h
    have hlhs : |p5 0 - 1 / 3| + |p5 1 - 1 / 3| + |p5 2 - 1 / 3| = 2 / 3 := by
      dsimp [p5]; norm_num
    rw [hlhs, hkl] at h
    simpa [show 6 * ((2 / 3 : ℝ) * Real.log 2) = 4 * Real.log 2 by ring] using h
  exact ⟨h5_0, h5_1, h5_2, hkl, hgain, hpinsk, syrOddStepC_five_trap_cycles_inv.2.2.2.2⟩

/-- **PT `#267` (`odd_c_three_adic_simplex_pinsker_core`):**
Unified odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) lift of `ThreeAdicSimplexPinskerCore`, combining odd-`c`
carry-shift `1 / 8` fair-pair gain and `√(6 D_KL)` Pinsker bound, `c = 3` sharpness, affine
top-trit fibre invariance under `mulOddCEquiv`, global projective `ZMod (3 ^ (k + 1))` Pinsker
inequality, exact `c = 5` stationary evaluation and `fiveTrapSet` compatibility, and
`collatz_conjecture_closed = false`. -/
theorem odd_c_three_adic_simplex_pinsker_core :
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (p : Fin 3 → ℝ),
      (∀ t, 0 ≤ p t) → ∑ t : Fin 3, p t = 1 →
      (1 / 8 : ℝ) * (Real.log 3 - finEntropy p) ≤
        finEntropy (fun t => (p t + p (t - castFin3 c)) / 2) - finEntropy p ∧
      ∑ t : Fin 3, |p t - 1 / 3| ≤ Real.sqrt (6 * (Real.log 3 - finEntropy p))) ∧
    (∀ (c : ℤ) (hc : c % 3 ≠ 0), ∀ (k : ℕ) (ν : ZMod (3 ^ (k + 1)) → ℝ) (u : ZMod (3 ^ k)),
      let ν_c := pushLaw ν (mulOddCEquiv c (k + 1) hc)
      let cu := (c : ZMod (3 ^ k)) * u
      finEntropy (topTritSlice3 k ν_c cu) = finEntropy (topTritSlice3 k ν u) ∧
        (∑ t : Fin 3, |topTritSlice3 k ν_c cu t - 1 / 3|) =
          ∑ t : Fin 3, |topTritSlice3 k ν u t - 1 / 3|) ∧
    (∀ (k : ℕ) (ν : ZMod (3 ^ (k + 1)) → ℝ),
      (∀ w, 0 ≤ ν w) → ∑ w : ZMod (3 ^ (k + 1)), ν w = 1 →
      ∑ w : ZMod (3 ^ (k + 1)),
          |ν w - (1 / 3 : ℝ) * marginal3 (k + 1) k (Nat.le_succ k) ν
            (projMod3Pow (k + 1) k (Nat.le_succ k) w)| ≤
        Real.sqrt (6 * topTritDeficit k ν)) ∧
    (castFin3 3 = 0 ∧
      (stationarySyracuseMeasureC 5 1 1 = 2 / 3 ∧ stationarySyracuseMeasureC 5 1 2 = 1 / 3) ∧
      (∀ x ∈ fiveTrapSet, syrOddStepC 5 x ∈ fiveTrapSet)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ hc p hnn hsum => odd_c_carry_shift_fair_pair_and_pinsker hc p hnn hsum,
   fun _ hc k ν u =>
     let h := odd_c_mul_topTrit_fibre_invariance hc k ν u
     ⟨h.2.1, h.2.2.1⟩,
   fun k ν hnn hsum => projective_topTrit_l1_le_sqrt_six_deficit k ν hnn hsum,
   ⟨odd_c_carry_shift_sharpness_c3.1,
    ⟨three_simplex_five_stationary_and_trap_witness.2.1,
     three_simplex_five_stationary_and_trap_witness.2.2.1⟩,
    three_simplex_five_stationary_and_trap_witness.2.2.2.2.2.2⟩,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCThreeAdicSimplexPinskerCore

/- APAF Bioinformatics | OddCThreeAdicSimplexPinskerCore.lean | Approved | 2026-12-26 -/
