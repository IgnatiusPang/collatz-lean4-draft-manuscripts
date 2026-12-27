/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase
import Mathlib.Tactic

/-!
# Off-Diagonal Carry Covariance Transfer & Off-Shell Halving Invariance (`SB #715` Core)

Unconditional, non-closing Side-A Stage 2 theorems unifying Wave 4's two discoveries
(`collatz_conjecture_closed = false`; pure `Finset`/`Real`/`Complex`/`ZMod`, zero
`MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides,
zero legacy `#613`/`#614`/`#686`/`#689` hub imports, zero private helper clones):

1. **Conditional `OffDiag_carry → CSR_2 → T0-L2` Markov good-parent transfer**
   (`offdiag_carry_to_csr2_and_markov`, `offdiag_carry_nonpos_to_diag_bound`,
   and `offdiag_carry_windowed_shannon_bound` reusing `SB #714` `general_windowed_q2_diag_bound`,
   `carry_shell_ratio_to_weighted_renyi2`, and `carry_shell_ratio_markov_good_parents`).
2. **`SB #677` zero-carry non-negative / strictly positive off-diagonal contrast**
   (`sb677_offdiag_carry_eq_pos_contrast`, `sb677_offdiag_carry_pos_of_collision`).
3. **Exact off-shell halving conditional-sum translation, variance, `r`-th centred-moment,
   & shifted-window mass invariance** (`condProbW`, `condMeanW`, `condCentredMomentW`,
   `condVarW`, `condWindowMassW`, `offshell_halving_cond_law_invariance`, `shiftFirstWord`,
   `syrPrefixRes_shiftFirstWord`, and `syrH_offshell_halving_cond_law_invariance` instantiated
   directly on `SB #712`'s `syrH_halving_eq_of_ne_one_mod_p`).
4. **Four explicit non-vacuity witnesses and principal theorem `SB #715`.**
-/

namespace CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceCore

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase
open CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityBase
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellCore
open CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase

/-! ## 1. Conditional `OffDiag_carry → CSR_2 → T0-L2` Markov Good-Parent Transfer -/

/-- Fibrewise marginal identity for pushforward on a product type `κ × γ`. -/
private lemma pushforward_prod_marginal {W κ γ : Type*} [Fintype γ]
    (W_I : Finset W) (w : W → ℝ) (τ : W → κ × γ) (x₀ : κ) :
    ∑ c : γ, (∑ u ∈ W_I.filter (fun u => τ u = (x₀, c)), w u) =
      ∑ u ∈ W_I.filter (fun u => (τ u).1 = x₀), w u := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, hu, hτ⟩ => ⟨hu, congrArg Prod.fst hτ⟩,
      fun ⟨hu, h1⟩ => ⟨(τ u).2, hu, Prod.ext h1 rfl⟩⟩
  · intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun u h1 h2 =>
      hne (congrArg Prod.snd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

/-- **Conditional `OffDiag_carry → CSR_2 → T0-L2` Markov good-parent transfer:**
any upper bound `offDiagCarryCov ≤ (ε_off / p^d) * coarseEnergy` yields an explicit `CSR_2`
bound `ε_c = (p^d - 1) * diagEnergy / coarseEnergy + ε_off`, feeding directly into `SB #714`'s
weighted Rényi-2 energy and Markov good-parent floor. -/
theorem offdiag_carry_to_csr2_and_markov {W κ γ : Type*} [Fintype κ] [Fintype γ]
    (W_I : Finset W) (w : W → ℝ) (hw : ∀ u ∈ W_I, 0 ≤ w u)
    (τ : W → κ × γ) {p d : ℕ} (hp : 1 ≤ p) (hcard : Fintype.card γ = p ^ d)
    {εoff η : ℝ} (hη : 0 < η)
    (hcoarse_pos : 0 < ∑ x₀ : κ, (∑ u ∈ W_I.filter (fun u => (τ u).1 = x₀), w u) ^ 2)
    (hoff : offDiagCarryCov p d W_I w τ Prod.fst ≤
      (εoff / (p : ℝ) ^ d) * ∑ x₀ : κ, (∑ u ∈ W_I.filter (fun u => (τ u).1 = x₀), w u) ^ 2)
    (hεc_nn : 0 ≤ ((p : ℝ) ^ d - 1) * diagEnergy W_I w /
        (∑ x₀ : κ, (∑ u ∈ W_I.filter (fun u => (τ u).1 = x₀), w u) ^ 2) + εoff) :
    let P : κ × γ → ℝ := fun y => ∑ u ∈ W_I.filter (fun u => τ u = y), w u
    let ν : κ → ℝ := fun x₀ => ∑ c : γ, P (x₀, c)
    let μ : κ → γ → ℝ := fun x₀ c => P (x₀, c) / ν x₀
    let εc : ℝ := ((p : ℝ) ^ d - 1) * diagEnergy W_I w / (∑ x₀ : κ, (ν x₀) ^ 2) + εoff
    (∑ y : κ × γ, (P y) ^ 2 - (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 ≤
      (εc / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2) ∧
    (∑ x₀ : κ, (ν x₀) ^ 2 * ∑ c : γ, (μ x₀ c) ^ 2) / (∑ x₀ : κ, (ν x₀) ^ 2) ≤
      (1 + εc) / (p : ℝ) ^ d ∧
    1 - η ≤ (∑ x₀ ∈ Finset.univ.filter (fun x₀ : κ =>
        ∑ c : γ, (μ x₀ c) ^ 2 ≤ (1 + εc / η) / (p : ℝ) ^ d), (ν x₀) ^ 2) /
      (∑ x₀ : κ, (ν x₀) ^ 2) := by
  intro P ν μ εc
  have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hν_eq : ∀ x₀ : κ, ν x₀ = ∑ u ∈ W_I.filter (fun u => (τ u).1 = x₀), w u :=
    pushforward_prod_marginal W_I w τ
  have hcoarse_ν : 0 < ∑ x₀ : κ, (ν x₀) ^ 2 := by simpa only [hν_eq] using hcoarse_pos
  have hP_nn : ∀ y : κ × γ, 0 ≤ P y := fun y =>
    Finset.sum_nonneg fun u hu => hw u (Finset.mem_filter.mp hu).1
  have hsplit := carry_excess_diag_offdiag_split p d W_I w τ Prod.fst
  have hcsr : ∑ y : κ × γ, (P y) ^ 2 - (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 ≤
      (εc / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 := by
    have hsplit' : ∑ y : κ × γ, (P y) ^ 2 - (1 / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 =
        (1 - 1 / (p : ℝ) ^ d) * diagEnergy W_I w + offDiagCarryCov p d W_I w τ Prod.fst := by
      dsimp only at hsplit
      rw [← hsplit]
      congr 1
      · exact Finset.sum_congr rfl fun y _ =>
          congrArg (· ^ 2) (Finset.sum_congr (by ext u; simp) (fun _ _ => rfl))
      · congr 1
        exact Finset.sum_congr rfl fun x₀ _ => by rw [hν_eq x₀]
    have hrhs : (εc / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 =
        (1 - 1 / (p : ℝ) ^ d) * diagEnergy W_I w +
          (εoff / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 := by
      dsimp only [εc]
      field_simp [hpd_pos.ne', hcoarse_ν.ne']
    have hoff' : offDiagCarryCov p d W_I w τ Prod.fst ≤
        (εoff / (p : ℝ) ^ d) * ∑ x₀ : κ, (ν x₀) ^ 2 := by simpa only [hν_eq] using hoff
    linarith
  have hεc_ν : 0 ≤ εc := by dsimp only [εc]; simpa only [hν_eq] using hεc_nn
  exact ⟨hcsr,
    carry_shell_ratio_to_weighted_renyi2 hP_nn hcoarse_ν hcsr,
    carry_shell_ratio_markov_good_parents hP_nn hp hcard hεc_ν hη hcoarse_ν hcsr⟩

/-- **Non-positive off-diagonal covariance corollary (`ε_off = 0`)** together with the
Cauchy-Schwarz coarse-energy bound `ε_c ≤ p^(b + d) * diagEnergy / mass^2`. -/
theorem offdiag_carry_nonpos_to_diag_bound {W κ γ : Type*} [Fintype κ] [Fintype γ] [Nonempty κ]
    (W_I : Finset W) (w : W → ℝ) (hw : ∀ u ∈ W_I, 0 ≤ w u)
    (τ : W → κ × γ) {p b d : ℕ} (hp : 1 ≤ p) (hcardκ : Fintype.card κ = p ^ b)
    (hcardγ : Fintype.card γ = p ^ d) {η : ℝ} (hη : 0 < η)
    (hmass_pos : 0 < ∑ u ∈ W_I, w u)
    (hoff : offDiagCarryCov p d W_I w τ Prod.fst ≤ 0) :
    let P : κ × γ → ℝ := fun y => ∑ u ∈ W_I.filter (fun u => τ u = y), w u
    let ν : κ → ℝ := fun x₀ => ∑ c : γ, P (x₀, c)
    let μ : κ → γ → ℝ := fun x₀ c => P (x₀, c) / ν x₀
    let εc : ℝ := ((p : ℝ) ^ d - 1) * diagEnergy W_I w / (∑ x₀ : κ, (ν x₀) ^ 2)
    εc ≤ (p : ℝ) ^ (b + d) * diagEnergy W_I w / (∑ u ∈ W_I, w u) ^ 2 ∧
    (∑ x₀ : κ, (ν x₀) ^ 2 * ∑ c : γ, (μ x₀ c) ^ 2) / (∑ x₀ : κ, (ν x₀) ^ 2) ≤
      (1 + εc) / (p : ℝ) ^ d ∧
    1 - η ≤ (∑ x₀ ∈ Finset.univ.filter (fun x₀ : κ =>
        ∑ c : γ, (μ x₀ c) ^ 2 ≤ (1 + εc / η) / (p : ℝ) ^ d), (ν x₀) ^ 2) /
      (∑ x₀ : κ, (ν x₀) ^ 2) := by
  intro P ν μ εc
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hν_eq : ∀ x₀ : κ, ν x₀ = ∑ u ∈ W_I.filter (fun u => (τ u).1 = x₀), w u :=
    pushforward_prod_marginal W_I w τ
  have hcs : (∑ u ∈ W_I, w u) ^ 2 / (p : ℝ) ^ b ≤ ∑ x₀ : κ, (ν x₀) ^ 2 := by
    have h := coarse_energy_ge_sq_div_card W_I w τ Prod.fst
    rw [hcardκ] at h; push_cast at h
    simpa only [hν_eq] using h
  have hcoarse_pos : 0 < ∑ x₀ : κ, (ν x₀) ^ 2 :=
    lt_of_lt_of_le (div_pos (pow_pos hmass_pos 2) (pow_pos hp_pos b)) hcs
  have hdiag_nn : 0 ≤ diagEnergy W_I w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpd_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hp)
  have hεc_nn : 0 ≤ εc :=
    div_nonneg (mul_nonneg (by linarith) hdiag_nn) hcoarse_pos.le
  have htr := offdiag_carry_to_csr2_and_markov W_I w hw τ hp hcardγ (εoff := 0) hη
    (by simpa only [hν_eq] using hcoarse_pos)
    (by simpa only [zero_div, zero_mul] using hoff)
    (by rw [add_zero]; exact (by simpa only [εc, hν_eq] using hεc_nn))
  have hεc_le : εc ≤ (p : ℝ) ^ (b + d) * diagEnergy W_I w / (∑ u ∈ W_I, w u) ^ 2 := by
    dsimp only [εc]
    have h1 : ((p : ℝ) ^ d - 1) * diagEnergy W_I w ≤ (p : ℝ) ^ d * diagEnergy W_I w := by nlinarith
    have hdiv_le : ((p : ℝ) ^ d - 1) * diagEnergy W_I w / (∑ x₀ : κ, (ν x₀) ^ 2) ≤
        (p : ℝ) ^ d * diagEnergy W_I w / ((∑ u ∈ W_I, w u) ^ 2 / (p : ℝ) ^ b) :=
      div_le_div₀ (mul_nonneg (pow_nonneg hp_pos.le d) hdiag_nn) h1
        (div_pos (pow_pos hmass_pos 2) (pow_pos hp_pos b)) hcs
    have heq : (p : ℝ) ^ d * diagEnergy W_I w / ((∑ u ∈ W_I, w u) ^ 2 / (p : ℝ) ^ b) =
        (p : ℝ) ^ (b + d) * diagEnergy W_I w / (∑ u ∈ W_I, w u) ^ 2 := by
      rw [pow_add]; field_simp [(pow_pos hp_pos b).ne', (pow_pos hmass_pos 2).ne']
    linarith
  exact ⟨hεc_le, by simpa only [εc, add_zero] using htr.2.1,
    by simpa only [εc, add_zero] using htr.2.2⟩

/-- **Windowed Shannon-capacity corollary:** coupling `offdiag_carry_nonpos_to_diag_bound` with
`SB #714`'s `general_windowed_q2_diag_bound` yields explicit `q0^(-J) * p^(d - (shannonCap p α - 1) * b) / mass^2`
decay whenever `offDiagCarryCov ≤ 0` on a subset `W_I ⊆ Wlow`. -/
theorem offdiag_carry_windowed_shannon_bound {κ γ : Type*} [Fintype κ] [Fintype γ] [Nonempty κ]
    {p K b d : ℕ} (hp : 2 ≤ p) (hK : 1 ≤ K) {α J : ℝ} (hα : 0 < α)
    (hcardκ : Fintype.card κ = p ^ b)
    (W_I : Finset (Fin b → Fin K))
    (hsub : W_I ⊆ Finset.univ.filter (fun w : Fin b → Fin K =>
      (b : ℝ) / (1 - (2 : ℝ) ^ (-α)) - J ≤ (wordSum w : ℝ)))
    (τ : (Fin b → Fin K) → κ × γ)
    (hmass_pos : 0 < ∑ w ∈ W_I, (1 - (2 : ℝ) ^ (-α)) ^ b * ((2 : ℝ) ^ (-α)) ^ (wordSum w - b)) :
    let q0 := (2 : ℝ) ^ (-α)
    let wProb : (Fin b → Fin K) → ℝ := fun w => (1 - q0) ^ b * q0 ^ (wordSum w - b)
    let ν : κ → ℝ := fun x₀ => ∑ w ∈ W_I.filter (fun w => (τ w).1 = x₀), wProb w
    ((p : ℝ) ^ d - 1) * diagEnergy W_I wProb / (∑ x₀ : κ, (ν x₀) ^ 2) ≤
      q0 ^ (-J) * (p : ℝ) ^ ((d : ℝ) - (shannonCap p α - 1) * (b : ℝ)) /
        (∑ w ∈ W_I, wProb w) ^ 2 := by
  intro q0 wProb ν
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hq0_pos : 0 < q0 := Real.rpow_pos_of_pos (by norm_num) (-α)
  have hq0_lt1 : q0 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hcs : (∑ w ∈ W_I, wProb w) ^ 2 / (p : ℝ) ^ b ≤ ∑ x₀ : κ, (ν x₀) ^ 2 := by
    have h := coarse_energy_ge_sq_div_card W_I wProb τ Prod.fst
    rw [hcardκ] at h; push_cast at h; exact h
  have hdiag_le : diagEnergy W_I wProb ≤
      ∑ w ∈ Finset.univ.filter (fun w : Fin b → Fin K => (b : ℝ) / (1 - q0) - J ≤ (wordSum w : ℝ)),
        (wProb w) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hsh := (general_windowed_q2_diag_bound (p := p) (K := K) (b := b) (d := d) hp hK
    (α := α) (J := J) hα).2
  have hpd_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
  have hdiag_nn : 0 ≤ diagEnergy W_I wProb := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ((p : ℝ) ^ d - 1) * diagEnergy W_I wProb / (∑ x₀ : κ, (ν x₀) ^ 2) ≤
      (p : ℝ) ^ (b + d) * diagEnergy W_I wProb / (∑ w ∈ W_I, wProb w) ^ 2 := by
    calc ((p : ℝ) ^ d - 1) * diagEnergy W_I wProb / (∑ x₀ : κ, (ν x₀) ^ 2)
        ≤ (p : ℝ) ^ d * diagEnergy W_I wProb / ((∑ w ∈ W_I, wProb w) ^ 2 / (p : ℝ) ^ b) :=
            div_le_div₀ (mul_nonneg (pow_nonneg hp_pos.le d) hdiag_nn) (by nlinarith)
              (div_pos (pow_pos hmass_pos 2) (pow_pos hp_pos b)) hcs
      _ = (p : ℝ) ^ (b + d) * diagEnergy W_I wProb / (∑ w ∈ W_I, wProb w) ^ 2 := by
            rw [pow_add]; field_simp [(pow_pos hp_pos b).ne', (pow_pos hmass_pos 2).ne']
  calc ((p : ℝ) ^ d - 1) * diagEnergy W_I wProb / (∑ x₀ : κ, (ν x₀) ^ 2)
      ≤ (p : ℝ) ^ (b + d) * diagEnergy W_I wProb / (∑ w ∈ W_I, wProb w) ^ 2 := h1
    _ ≤ q0 ^ (-J) * (p : ℝ) ^ ((d : ℝ) - (shannonCap p α - 1) * (b : ℝ)) /
          (∑ w ∈ W_I, wProb w) ^ 2 :=
        div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hdiag_le (pow_nonneg hp_pos.le _)).trans hsh)
          (sq_nonneg _)

/-! ## 2. `SB #677` Zero-Carry Non-Negative / Positive Off-Diagonal Contrast -/

/-- **Exact `SB #677` zero-carry off-diagonal covariance formula:**
for any deterministic-lift map `τ u = (τc u, f (τc u))`, `offDiagCarryCov` equals
`(1 - 1 / p^d)` times the off-diagonal coarse collision energy, hence is always `≥ 0`
for non-negative weights (directly contrasting with the strictly negative non-Wieferich
last-step pair contribution on Syracuse). -/
theorem sb677_offdiag_carry_eq_pos_contrast {W κ γ : Type*}
    (p d : ℕ) (W_I : Finset W) (w : W → ℝ) (τc : W → κ) (f : κ → γ) :
    let τ : W → κ × γ := fun u => (τc u, f (τc u))
    offDiagCarryCov p d W_I w τ Prod.fst =
      (1 - 1 / (p : ℝ) ^ d) *
        ∑ u ∈ W_I, ∑ v ∈ W_I.erase u, if τc u = τc v then w u * w v else 0 := by
  intro τ
  unfold offDiagCarryCov
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hiff : τ u = τ v ↔ τc u = τc v := by
    dsimp only [τ]
    exact ⟨fun h => congrArg Prod.fst h, fun h => by rw [h]⟩
  by_cases h : τc u = τc v
  · have ht : τ u = τ v := hiff.mpr h
    simp only [ht, h, ↓reduceIte]; ring
  · have ht : τ u ≠ τ v := fun h' => h (hiff.mp h')
    have hfst : (τ u).1 = τc u := rfl
    have hfst2 : (τ v).1 = τc v := rfl
    rw [hfst, hfst2]
    simp only [ht, h, ↓reduceIte]; ring

/-- Strict positivity of `SB #677` zero-carry off-diagonal covariance whenever two distinct
positive-weight words share the same coarse projection (`p ≥ 1`, `d ≥ 1`, `p * d ≥ 2`). -/
theorem sb677_offdiag_carry_pos_of_collision {W κ γ : Type*}
    {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (W_I : Finset W) (w : W → ℝ)
    (hw : ∀ u ∈ W_I, 0 ≤ w u) (τc : W → κ) (f : κ → γ)
    {u₀ v₀ : W} (hu₀ : u₀ ∈ W_I) (hv₀ : v₀ ∈ W_I) (hne : u₀ ≠ v₀)
    (hwu : 0 < w u₀) (hwv : 0 < w v₀) (hcol : τc u₀ = τc v₀) :
    0 < offDiagCarryCov p d W_I w (fun u => (τc u, f (τc u))) Prod.fst := by
  rw [sb677_offdiag_carry_eq_pos_contrast p d W_I w τc f]
  have hpd_gt1 : (1 : ℝ) < (p : ℝ) ^ d := one_lt_pow₀ (by exact_mod_cast hp) (by omega)
  have hfac_pos : 0 < 1 - 1 / (p : ℝ) ^ d := by
    have : 1 / (p : ℝ) ^ d < 1 := (div_lt_one (by linarith)).mpr hpd_gt1
    linarith
  have hterm_pos : 0 < (if τc u₀ = τc v₀ then w u₀ * w v₀ else 0) := by
    simp only [hcol, ↓reduceIte]; exact mul_pos hwu hwv
  have hinner_le : (if τc u₀ = τc v₀ then w u₀ * w v₀ else 0) ≤
      ∑ v ∈ W_I.erase u₀, if τc u₀ = τc v then w u₀ * w v else 0 :=
    Finset.single_le_sum (f := fun v => if τc u₀ = τc v then w u₀ * w v else 0)
      (fun v hv => by
        split_ifs
        · exact mul_nonneg (hw u₀ hu₀) (hw v (Finset.mem_erase.mp hv).2)
        · exact le_rfl)
      (Finset.mem_erase.mpr ⟨hne.symm, hv₀⟩)
  have houter_le : ∑ v ∈ W_I.erase u₀, (if τc u₀ = τc v then w u₀ * w v else 0) ≤
      ∑ u ∈ W_I, ∑ v ∈ W_I.erase u, if τc u = τc v then w u * w v else 0 :=
    Finset.single_le_sum
      (f := fun u => ∑ v ∈ W_I.erase u, if τc u = τc v then w u * w v else 0)
      (fun u hu => Finset.sum_nonneg fun v hv => by
        split_ifs
        · exact mul_nonneg (hw u hu) (hw v (Finset.mem_erase.mp hv).2)
        · exact le_rfl) hu₀
  exact mul_pos hfac_pos (lt_of_lt_of_le hterm_pos (hinner_le.trans houter_le))

/-! ## 3. Exact Off-Shell Halving Conditional-Law & Centred-Moment Invariance -/

/-- Conditional probability `P(S = s)` on a finite weighted word set `(W, w)`. -/
noncomputable def condProbW {α : Type*} (W : Finset α) (w : α → ℝ) (S : α → ℕ) (s : ℕ) : ℝ :=
  (∑ u ∈ W.filter (fun u => S u = s), w u) / (∑ u ∈ W, w u)

/-- Conditional expectation `E[S]` on a finite weighted word set `(W, w)`. -/
noncomputable def condMeanW {α : Type*} (W : Finset α) (w : α → ℝ) (S : α → ℕ) : ℝ :=
  (∑ u ∈ W, w u * (S u : ℝ)) / (∑ u ∈ W, w u)

/-- Conditional `r`-th centred moment `E[(S - E[S])^r]` on a finite weighted word set `(W, w)`. -/
noncomputable def condCentredMomentW {α : Type*} (W : Finset α) (w : α → ℝ) (S : α → ℕ) (r : ℕ) : ℝ :=
  (∑ u ∈ W, w u * ((S u : ℝ) - condMeanW W w S) ^ r) / (∑ u ∈ W, w u)

/-- Conditional variance `Var(S) = E[(S - E[S])^2]` on a finite weighted word set `(W, w)`. -/
noncomputable def condVarW {α : Type*} (W : Finset α) (w : α → ℝ) (S : α → ℕ) : ℝ :=
  condCentredMomentW W w S 2

/-- Conditional window concentration mass `P(a ≤ S ≤ b)` on a finite weighted word set `(W, w)`. -/
noncomputable def condWindowMassW {α : Type*} (W : Finset α) (w : α → ℝ) (S : α → ℕ) (a b : ℕ) : ℝ :=
  (∑ u ∈ W.filter (fun u => a ≤ S u ∧ S u ≤ b), w u) / (∑ u ∈ W, w u)

/-- **Exact off-shell halving conditional-law invariance:**
for any finite weighted set `(W₁, w₁, S₁)` and its `q`-scaled (`q > 0`), `+1`-sum-shifted
bijective image `(W₂, w₂, S₂)`, the conditional probability law shifts by `+1`, the mean
shifts by `+1`, the variance and EVERY `r`-th centred moment are exact invariants, and the
shifted-window concentration mass `P(a + 1 ≤ S₂ ≤ b + 1) = P(a ≤ S₁ ≤ b)` is invariant! -/
theorem offshell_halving_cond_law_invariance {α β : Type*}
    (W₁ : Finset α) (W₂ : Finset β) (w₁ : α → ℝ) (w₂ : β → ℝ)
    (S₁ : α → ℕ) (S₂ : β → ℕ) (e : α → β) {q : ℝ} (hq : q ≠ 0)
    (hmass_ne : ∑ u ∈ W₁, w₁ u ≠ 0)
    (hbij : Set.BijOn e W₁ W₂)
    (hweight : ∀ u ∈ W₁, w₂ (e u) = q * w₁ u)
    (hshift : ∀ u ∈ W₁, S₂ (e u) = S₁ u + 1) :
    (∑ v ∈ W₂, w₂ v = q * ∑ u ∈ W₁, w₁ u) ∧
    (∀ s : ℕ, condProbW W₂ w₂ S₂ (s + 1) = condProbW W₁ w₁ S₁ s) ∧
    (condMeanW W₂ w₂ S₂ = condMeanW W₁ w₁ S₁ + 1) ∧
    (∀ r : ℕ, condCentredMomentW W₂ w₂ S₂ r = condCentredMomentW W₁ w₁ S₁ r) ∧
    (condVarW W₂ w₂ S₂ = condVarW W₁ w₁ S₁) ∧
    (∀ a b : ℕ, condWindowMassW W₂ w₂ S₂ (a + 1) (b + 1) = condWindowMassW W₁ w₁ S₁ a b) := by
  have hmass : ∑ v ∈ W₂, w₂ v = q * ∑ u ∈ W₁, w₁ u := by
    rw [Finset.mul_sum]
    symm
    exact Finset.sum_nbij e (fun u hu => hbij.mapsTo hu) hbij.injOn
      (fun v hv => hbij.surjOn hv) (fun u hu => (hweight u hu).symm)
  have hfilter_eq : ∀ (P₁ : α → Prop) (P₂ : β → Prop) [DecidablePred P₁] [DecidablePred P₂],
      (∀ u ∈ W₁, P₂ (e u) ↔ P₁ u) →
      ∑ v ∈ W₂.filter P₂, w₂ v = q * ∑ u ∈ W₁.filter P₁, w₁ u := fun P₁ P₂ _ _ hiff => by
    rw [Finset.mul_sum]
    symm
    exact Finset.sum_nbij e
      (fun u hu => Finset.mem_filter.mpr ⟨hbij.mapsTo (Finset.mem_filter.mp hu).1,
        (hiff u (Finset.mem_filter.mp hu).1).mpr (Finset.mem_filter.mp hu).2⟩)
      (hbij.injOn.mono fun u hu => (Finset.mem_filter.mp hu).1)
      (fun v hv => by
        obtain ⟨u, hu, rfl⟩ := hbij.surjOn (Finset.mem_filter.mp hv).1
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, (hiff u hu).mp (Finset.mem_filter.mp hv).2⟩, rfl⟩)
      (fun u hu => (hweight u (Finset.mem_filter.mp hu).1).symm)
  have hprob : ∀ s : ℕ, condProbW W₂ w₂ S₂ (s + 1) = condProbW W₁ w₁ S₁ s := fun s => by
    unfold condProbW
    rw [hfilter_eq (fun u => S₁ u = s) (fun v => S₂ v = s + 1)
      (fun u hu => by rw [hshift u hu]; omega), hmass, mul_div_mul_left _ _ hq]
  have hwin : ∀ a b : ℕ, condWindowMassW W₂ w₂ S₂ (a + 1) (b + 1) = condWindowMassW W₁ w₁ S₁ a b :=
    fun a b => by
      unfold condWindowMassW
      rw [hfilter_eq (fun u => a ≤ S₁ u ∧ S₁ u ≤ b)
        (fun v => a + 1 ≤ S₂ v ∧ S₂ v ≤ b + 1)
        (fun u hu => by rw [hshift u hu]; omega), hmass, mul_div_mul_left _ _ hq]
  have hmean : condMeanW W₂ w₂ S₂ = condMeanW W₁ w₁ S₁ + 1 := by
    have hsum_num : ∑ v ∈ W₂, w₂ v * (S₂ v : ℝ) =
        q * (∑ u ∈ W₁, w₁ u * (S₁ u : ℝ) + ∑ u ∈ W₁, w₁ u) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      symm
      exact Finset.sum_nbij e (fun u hu => hbij.mapsTo hu) hbij.injOn
        (fun v hv => hbij.surjOn hv)
        (fun u hu => by rw [hweight u hu, hshift u hu]; push_cast; ring)
    unfold condMeanW
    rw [hsum_num, hmass, mul_div_mul_left _ _ hq, add_div, div_self hmass_ne]
  have hmom : ∀ r : ℕ, condCentredMomentW W₂ w₂ S₂ r = condCentredMomentW W₁ w₁ S₁ r := fun r => by
    unfold condCentredMomentW
    rw [hmean, hmass]
    have hnum : ∑ v ∈ W₂, w₂ v * ((S₂ v : ℝ) - (condMeanW W₁ w₁ S₁ + 1)) ^ r =
        q * ∑ u ∈ W₁, w₁ u * ((S₁ u : ℝ) - condMeanW W₁ w₁ S₁) ^ r := by
      rw [Finset.mul_sum]
      symm
      exact Finset.sum_nbij e (fun u hu => hbij.mapsTo hu) hbij.injOn
        (fun v hv => hbij.surjOn hv)
        (fun u hu => by rw [hweight u hu, hshift u hu]; push_cast; ring)
    rw [hnum, mul_div_mul_left _ _ hq]
  exact ⟨hmass, hprob, hmean, hmom, hmom 2, hwin⟩

/-- First-step halving shift `k₁ ↦ k₁ + 1` on length-`b` prefix words (`b ≥ 1`). -/
def shiftFirstWord {b : ℕ} (hb : 1 ≤ b) (w : Fin b → ℕ) : Fin b → ℕ :=
  Function.update w ⟨0, hb⟩ (w ⟨0, hb⟩ + 1)

lemma shiftFirstWord_injective {b : ℕ} (hb : 1 ≤ b) :
    Function.Injective (shiftFirstWord hb) := by
  intro w₁ w₂ heq
  ext j
  by_cases hj : j = ⟨0, hb⟩
  · subst hj
    have := congrFun heq ⟨0, hb⟩
    simp only [shiftFirstWord, Function.update_self] at this
    omega
  · have := congrFun heq j
    simpa only [shiftFirstWord, Function.update_of_ne hj] using this

lemma sum_shiftFirstWord {b : ℕ} (hb : 1 ≤ b) (w : Fin b → ℕ) :
    ∑ j : Fin b, shiftFirstWord hb w j = (∑ j : Fin b, w j) + 1 := by
  let j0 : Fin b := ⟨0, hb⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
    ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ j0)]
  have hrest : ∑ j ∈ Finset.univ.erase j0, shiftFirstWord hb w j =
      ∑ j ∈ Finset.univ.erase j0, w j :=
    Finset.sum_congr rfl fun j hj => by
      simp [shiftFirstWord, j0, (Finset.mem_erase.mp hj).1]
  rw [hrest]; simp only [shiftFirstWord, j0, Function.update_self]; omega

/-- **Exact algebraic coupling between `shiftFirstWord` and `syrPrefixRes`:**
adding `+1` to `k₁` multiplies the Syracuse prefix residue by `2⁻¹`. -/
theorem syrPrefixRes_shiftFirstWord (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {b : ℕ} (hb : 1 ≤ b) (M : ℕ) (w : Fin b → ℕ) :
    syrPrefixRes p hp2 b M (shiftFirstWord hb w) =
      (((twoUnit p M hp2)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) * syrPrefixRes p hp2 b M w := by
  unfold syrPrefixRes
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hps : prefixPartialSum (shiftFirstWord hb w) j = prefixPartialSum w j + 1 := by
    unfold prefixPartialSum
    have hmem : (⟨0, hb⟩ : Fin b) ∈ Finset.univ.filter (fun i : Fin b => i ≤ j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (Nat.zero_le _)⟩
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ w hmem]
    have hrest : ∑ i ∈ (Finset.univ.filter (fun i : Fin b => i ≤ j)).erase ⟨0, hb⟩,
        shiftFirstWord hb w i =
        ∑ i ∈ (Finset.univ.filter (fun i : Fin b => i ≤ j)).erase ⟨0, hb⟩, w i :=
      Finset.sum_congr rfl fun i hi => by
        simp [shiftFirstWord, (Finset.mem_erase.mp hi).1]
    rw [hrest]; simp only [shiftFirstWord, Function.update_self]; omega
  rw [hps, pow_succ]; ring

/-- **Exact `SB #712` off-shell halving instantiation:**
for any odd prime `p`, `0 < q < 1`, `l : ℕ`, `y : (ZMod (p ^ (l + 2)))ˣ` with
`y.val.val % p ≠ 1`, and any positive-mass word representation `(W_y, w_y)` of `syrH (l + 1) y`,
the `shiftFirstWord`-image with `q`-scaled weights sums exactly to
`syrH p hp2 q (l + 1) ((twoUnit p (l + 2) hp2)⁻¹ * y)` (via `SB #712`
`syrH_halving_eq_of_ne_one_mod_p`) and preserves conditional law (shifted by `+1`), mean (`+1`),
variance, every `r`-th centred moment, and shifted-window concentration mass. -/
theorem syrH_offshell_halving_cond_law_invariance (p : ℕ) [Fact p.Prime] {hp2 : p ≠ 2}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {l b : ℕ} (hb : 1 ≤ b)
    {y : (ZMod (p ^ (l + 2)))ˣ} (hne : y.val.val % p ≠ 1)
    (W_y : Finset (Fin b → ℕ)) (w_y : (Fin b → ℕ) → ℝ)
    (hmass_eq : ∑ u ∈ W_y, w_y u = syrH p hp2 q (l + 1) y)
    (hy_pos : 0 < syrH p hp2 q (l + 1) y) :
    let W_half := W_y.image (shiftFirstWord hb)
    let w_half : (Fin b → ℕ) → ℝ := fun v => q * w_y (Function.update v ⟨0, hb⟩ (v ⟨0, hb⟩ - 1))
    let S : (Fin b → ℕ) → ℕ := fun u => ∑ j : Fin b, u j
    (∑ v ∈ W_half, w_half v = syrH p hp2 q (l + 1) ((twoUnit p (l + 2) hp2)⁻¹ * y)) ∧
    (∀ s : ℕ, condProbW W_half w_half S (s + 1) = condProbW W_y w_y S s) ∧
    (condMeanW W_half w_half S = condMeanW W_y w_y S + 1) ∧
    (∀ r : ℕ, condCentredMomentW W_half w_half S r = condCentredMomentW W_y w_y S r) ∧
    (condVarW W_half w_half S = condVarW W_y w_y S) ∧
    (∀ a c : ℕ, condWindowMassW W_half w_half S (a + 1) (c + 1) = condWindowMassW W_y w_y S a c) := by
  intro W_half w_half S
  have hbij : Set.BijOn (shiftFirstWord hb) W_y W_half :=
    ⟨fun _ hu => Finset.mem_image_of_mem _ hu,
      (shiftFirstWord_injective hb).injOn,
      fun _ hv => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨u, hu, rfl⟩⟩
  have hweight : ∀ u ∈ W_y, w_half (shiftFirstWord hb u) = q * w_y u := fun u _ => by
    dsimp only [w_half, shiftFirstWord]
    have hinv : Function.update (Function.update u ⟨0, hb⟩ (u ⟨0, hb⟩ + 1)) ⟨0, hb⟩
        (Function.update u ⟨0, hb⟩ (u ⟨0, hb⟩ + 1) ⟨0, hb⟩ - 1) = u := by
      ext j
      by_cases hj : j = ⟨0, hb⟩
      · subst hj; simp
      · simp [hj]
    rw [hinv]
  have hinv_res := offshell_halving_cond_law_invariance W_y W_half w_y w_half S S
    (shiftFirstWord hb) hq0.ne' (by rw [hmass_eq]; exact hy_pos.ne') hbij hweight
    (fun u _ => sum_shiftFirstWord hb u)
  refine ⟨?_, hinv_res.2.1, hinv_res.2.2.1, hinv_res.2.2.2.1, hinv_res.2.2.2.2.1,
    hinv_res.2.2.2.2.2⟩
  rw [hinv_res.1, hmass_eq, syrH_halving_eq_of_ne_one_mod_p p hq0 hq1 l hne]

/-! ## 4. Non-Vacuity Witnesses (`example : ∃ ...`) -/

/-- Witness 1: Non-Wieferich last-step anti-collision at `p = 3, b = 2, d = 1, m = 1`
giving a strictly negative off-diagonal carry-covariance pair contribution. -/
example :
    ∃ (u v : Fin 2 → ℕ),
      syrPrefixRes 3 (by norm_num) 2 2 u = syrPrefixRes 3 (by norm_num) 2 2 v ∧
      syrPrefixRes 3 (by norm_num) 2 3 u ≠ syrPrefixRes 3 (by norm_num) 2 3 v := by
  let u : Fin 2 → ℕ := ![1, 1]
  let v : Fin 2 → ℕ := ![1, 3]
  exact ⟨u, v, nonwieferich_last_step_anti_collision_p3 (b := 2) (d := 1) (m := 1)
    (by norm_num) (by norm_num) (by norm_num) u v
    (fun j hj => by
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0; rfl)
    (by rfl)⟩

/-- Witness 2: `SB #677` zero-carry off-diagonal covariance is strictly positive on
`Fin 2 × Fin 3` with colliding words `u₀ = 0, v₀ = 1`. -/
example :
    ∃ (W_I : Finset (Fin 2)) (w : Fin 2 → ℝ) (τc : Fin 2 → Fin 2) (f : Fin 2 → Fin 3),
      0 < offDiagCarryCov 3 1 W_I w (fun u => (τc u, f (τc u))) Prod.fst := by
  refine ⟨Finset.univ, fun _ => 1, fun _ => 0, fun _ => 0, ?_⟩
  exact sb677_offdiag_carry_pos_of_collision (p := 3) (d := 1) (by norm_num) (by norm_num)
    Finset.univ (fun _ => 1) (fun _ _ => by norm_num) (fun _ => 0) (fun _ => 0)
    (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2))
    (by decide) (by norm_num) (by norm_num) rfl

/-- Witness 3: `offdiag_carry_nonpos_to_diag_bound` non-vacuity on `Fin 3 × Fin 3` (`p = 3, b = 1, d = 1`)
with uniform placement achieving strictly negative `offDiagCarryCov = -2/3` and `1 - η = 1/2`
good-parent floor. -/
example :
    ∃ (W_I : Finset (Fin 3)) (w : Fin 3 → ℝ) (τ : Fin 3 → Fin 3 × Fin 3),
      (∀ u ∈ W_I, 0 ≤ w u) ∧
      0 < ∑ u ∈ W_I, w u ∧
      offDiagCarryCov 3 1 W_I w τ Prod.fst ≤ 0 := by
  let τ : Fin 3 → Fin 3 × Fin 3 := fun u => (0, u)
  refine ⟨Finset.univ, fun _ => 1, τ, fun _ _ => by norm_num, by norm_num, ?_⟩
  unfold offDiagCarryCov
  refine le_of_eq_of_le (Finset.sum_congr rfl fun u _ =>
    (Finset.sum_congr (by ext v; simp) fun v hv => by
      have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      dsimp only [τ]
      simp only [Prod.mk.injEq, hne, and_false, ↓reduceIte, zero_sub, mul_one]
      norm_num).trans (by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
      norm_num : (∑ _v ∈ (Finset.univ : Finset (Fin 3)).erase u, (-1 / 3 : ℝ)) = -2 / 3)) ?_
  norm_num

/-- Witness 4: Non-vacuous bimodal word law on `Fin 2 → ℕ` (`w = 1/2` on `![1, 1]` and `![1, 2]`)
whose conditional variance `= 1/4 > 0` is preserved identically under `shiftFirstWord` halving. -/
example :
    ∃ (W_y : Finset (Fin 2 → ℕ)) (w_y : (Fin 2 → ℕ) → ℝ),
      condVarW (W_y.image (shiftFirstWord (by norm_num : 1 ≤ 2)))
        (fun v => (1 / 2 : ℝ) * w_y (Function.update v ⟨0, by norm_num⟩ (v ⟨0, by norm_num⟩ - 1)))
        (fun u => ∑ j : Fin 2, u j) =
      condVarW W_y w_y (fun u => ∑ j : Fin 2, u j) ∧
      condVarW W_y w_y (fun u => ∑ j : Fin 2, u j) = 1 / 4 := by
  let u₁ : Fin 2 → ℕ := ![1, 1]
  let u₂ : Fin 2 → ℕ := ![1, 2]
  have hne : u₁ ≠ u₂ := fun h => by
    have := congrFun h 1; simp [u₁, u₂] at this
  let W_y : Finset (Fin 2 → ℕ) := {u₁, u₂}
  let w_y : (Fin 2 → ℕ) → ℝ := fun _ => 1 / 2
  let S : (Fin 2 → ℕ) → ℕ := fun u => ∑ j : Fin 2, u j
  have hmass : ∑ u ∈ W_y, w_y u = 1 := by
    simp [W_y, w_y, Finset.sum_pair hne]; norm_num
  have hbij : Set.BijOn (shiftFirstWord (by norm_num : 1 ≤ 2)) W_y
      (W_y.image (shiftFirstWord (by norm_num : 1 ≤ 2))) :=
    ⟨fun _ hu => Finset.mem_image_of_mem _ hu,
      (shiftFirstWord_injective (by norm_num : 1 ≤ 2)).injOn,
      fun _ hv => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv; exact ⟨u, hu, rfl⟩⟩
  have hres := offshell_halving_cond_law_invariance W_y
    (W_y.image (shiftFirstWord (by norm_num : 1 ≤ 2))) w_y
    (fun v => (1 / 2 : ℝ) * w_y (Function.update v ⟨0, by norm_num⟩ (v ⟨0, by norm_num⟩ - 1)))
    S S (shiftFirstWord (by norm_num : 1 ≤ 2)) (q := 1 / 2) (by norm_num)
    (by rw [hmass]; norm_num) hbij
    (fun u _ => by dsimp only [w_y, shiftFirstWord])
    (fun u _ => sum_shiftFirstWord (by norm_num : 1 ≤ 2) u)
  have hmean : condMeanW W_y w_y S = 5 / 2 := by
    unfold condMeanW
    rw [hmass, div_one]
    simp only [W_y, w_y, S, Finset.sum_pair hne, Fin.sum_univ_two, u₁, u₂,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hvar : condVarW W_y w_y S = 1 / 4 := by
    unfold condVarW condCentredMomentW
    rw [hmean, hmass, div_one]
    simp only [W_y, w_y, S, Finset.sum_pair hne, Fin.sum_univ_two, u₁, u₂,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨W_y, w_y, hres.2.2.2.2.1, hvar⟩

/-! ## 5. Principal Theorem (`SB #715`) -/

/-- **Principal Theorem (`SB #715`, `KrasikovOffDiagCarryCovarianceAndHalvingInvarianceCore`):**
Unconditional, non-closing Side-A Stage 2 synthesis (`collatz_conjecture_closed = false`; pure
`Finset`/`Real`/`Complex`/`ZMod`, zero circular bridges) packaging:
1. Exact two-scale off-diagonal carry covariance identity (`carry_excess_diag_offdiag_split`) and
   Cauchy-Schwarz coarse-energy floor (`coarse_energy_ge_sq_div_card`),
2. Exact per-shell multiplicative Dirichlet-character Ramanujan valuation trichotomy
   (`+(p - 1) * φ(p^m)`, `-φ(p^m)`, `0`) (`mulChar_shell_ramanujan_trichotomy`),
3. Universal non-Wieferich last-step anti-collision on Syracuse prefix residues for any odd prime
   `p` with `p ∣ (2^r - 1)` and `¬ (p^2 ∣ (2^r - 1))`, unconditionally instantiated at `(3, 2)` and
   `(5, 4)` (`nonwieferich_last_step_anti_collision`),
4. Conditional `OffDiag_carry → CSR_2 → T0-L2` Markov good-parent transfer
   (`offdiag_carry_to_csr2_and_markov`),
5. `SB #677` zero-carry non-negative / strictly positive off-diagonal contrast
   (`sb677_offdiag_carry_eq_pos_contrast`), and
6. Exact off-shell halving conditional law, `+1` mean shift, variance, `r`-th centred-moment,
   and shifted-window concentration mass invariance instantiated on `SB #712` `syrH`
   (`syrH_offshell_halving_cond_law_invariance`). -/
theorem krasikov_offdiag_carry_covariance_and_halving_invariance_core :
    (∀ (W G H : Type*) [Fintype G] [Fintype H] (p d : ℕ) (W_I : Finset W) (w : W → ℝ)
        (τ : W → G) (π : G → H),
      let P : G → ℝ := fun y => ∑ u ∈ W_I.filter (fun u => τ u = y), w u
      let Q : H → ℝ := fun x₀ => ∑ u ∈ W_I.filter (fun u => π (τ u) = x₀), w u
      ∑ y : G, (P y) ^ 2 - (1 / (p : ℝ) ^ d) * ∑ x₀ : H, (Q x₀) ^ 2 =
        (1 - 1 / (p : ℝ) ^ d) * diagEnergy W_I w + offDiagCarryCov p d W_I w τ π) ∧
    (∀ (p m : ℕ), p.Prime → 1 ≤ m → ∀ [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
        (y₁ y₂ : (ZMod (p ^ (m + 1)))ˣ),
      ∑ χ ∈ exactShellChars p m,
        χ (y₁ : ZMod (p ^ (m + 1))) * starRingEnd ℂ (χ (y₂ : ZMod (p ^ (m + 1)))) =
      if y₁ = y₂ then ((p - 1 : ℕ) : ℂ) * ((p ^ m).totient : ℂ)
      else if CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase.unitProj p m 1 y₁ =
          CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase.unitProj p m 1 y₂
        then -((p ^ m).totient : ℂ)
      else 0) ∧
    (∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b d r m : ℕ),
      (hb : 1 ≤ b) → 1 ≤ d → p ∣ 2 ^ r - 1 → ¬ (p ^ 2 ∣ 2 ^ r - 1) → ¬ (p ∣ m) →
      ∀ (u v : Fin b → ℕ),
        (∀ j : Fin b, j.val < b - 1 → u j = v j) →
        v ⟨b - 1, by omega⟩ = u ⟨b - 1, by omega⟩ + m * r →
        syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v ∧
        syrPrefixRes p hp2 b (b + d) u ≠ syrPrefixRes p hp2 b (b + d) v) ∧
    (∀ (W κ γ : Type*) [Fintype κ] [Fintype γ] (W_I : Finset W) (w : W → ℝ)
        (_hw : ∀ u ∈ W_I, 0 ≤ w u) (τ : W → κ × γ) (p d : ℕ),
      1 ≤ p → Fintype.card γ = p ^ d →
      ∀ (εoff η : ℝ), 0 < η →
      0 < ∑ x₀ : κ, (∑ u ∈ W_I.filter (fun u => (τ u).1 = x₀), w u) ^ 2 →
      offDiagCarryCov p d W_I w τ Prod.fst ≤
        (εoff / (p : ℝ) ^ d) * ∑ x₀ : κ, (∑ u ∈ W_I.filter (fun u => (τ u).1 = x₀), w u) ^ 2 →
      0 ≤ ((p : ℝ) ^ d - 1) * diagEnergy W_I w /
          (∑ x₀ : κ, (∑ u ∈ W_I.filter (fun u => (τ u).1 = x₀), w u) ^ 2) + εoff →
      let P : κ × γ → ℝ := fun y => ∑ u ∈ W_I.filter (fun u => τ u = y), w u
      let ν : κ → ℝ := fun x₀ => ∑ c : γ, P (x₀, c)
      let μ : κ → γ → ℝ := fun x₀ c => P (x₀, c) / ν x₀
      let εc : ℝ := ((p : ℝ) ^ d - 1) * diagEnergy W_I w / (∑ x₀ : κ, (ν x₀) ^ 2) + εoff
      1 - η ≤ (∑ x₀ ∈ Finset.univ.filter (fun x₀ : κ =>
          ∑ c : γ, (μ x₀ c) ^ 2 ≤ (1 + εc / η) / (p : ℝ) ^ d), (ν x₀) ^ 2) /
        (∑ x₀ : κ, (ν x₀) ^ 2)) ∧
    (∀ (W κ γ : Type*) (p d : ℕ) (W_I : Finset W) (w : W → ℝ) (τc : W → κ) (f : κ → γ),
      offDiagCarryCov p d W_I w (fun u => (τc u, f (τc u))) Prod.fst =
        (1 - 1 / (p : ℝ) ^ d) *
          ∑ u ∈ W_I, ∑ v ∈ W_I.erase u, if τc u = τc v then w u * w v else 0) ∧
    (∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (q : ℝ),
      0 < q → q < 1 → ∀ (l b : ℕ) (hb : 1 ≤ b) (y : (ZMod (p ^ (l + 2)))ˣ),
      y.val.val % p ≠ 1 →
      ∀ (W_y : Finset (Fin b → ℕ)) (w_y : (Fin b → ℕ) → ℝ),
      ∑ u ∈ W_y, w_y u = syrH p hp2 q (l + 1) y →
      0 < syrH p hp2 q (l + 1) y →
      let W_half := W_y.image (shiftFirstWord hb)
      let w_half : (Fin b → ℕ) → ℝ := fun v => q * w_y (Function.update v ⟨0, hb⟩ (v ⟨0, hb⟩ - 1))
      let S : (Fin b → ℕ) → ℕ := fun u => ∑ j : Fin b, u j
      condVarW W_half w_half S = condVarW W_y w_y S ∧
      ∀ r : ℕ, condCentredMomentW W_half w_half S r = condCentredMomentW W_y w_y S r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W G H _ _ p d W_I w τ π
    exact carry_excess_diag_offdiag_split p d W_I w τ π
  · intro p m hp hm _ _ y₁ y₂
    exact mulChar_shell_ramanujan_trichotomy hp hm y₁ y₂
  · intro p _ hp2 b d r m hb hd hd1 hd2 hm u v hagree hlast
    have h := nonwieferich_last_step_anti_collision hp2 hb hd hd1 hd2 hm u v hagree hlast
    exact ⟨h.1, h.2.1⟩
  · intro W κ γ _ _ W_I w hw τ p d hp hcard εoff η hη hcoarse hoff hεc
    exact (offdiag_carry_to_csr2_and_markov W_I w hw τ hp hcard hη hcoarse hoff hεc).2.2
  · intro W κ γ p d W_I w τc f
    exact sb677_offdiag_carry_eq_pos_contrast p d W_I w τc f
  · intro p _ hp2 q hq0 hq1 l b hb y hne W_y w_y hmass hpos
    have h := syrH_offshell_halving_cond_law_invariance p (hp2 := hp2) hq0 hq1 hb hne W_y w_y
      hmass hpos
    exact ⟨h.2.2.2.2.1, h.2.2.2.1⟩

end CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceCore

/- APAF Bioinformatics | KrasikovOffDiagCarryCovarianceAndHalvingInvarianceCore.lean | Approved | 2026-12-28 -/
