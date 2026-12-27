/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Windowed Parseval Carry-Shell Pythagoras Foundations (`SB #714` Base)

Unconditional, non-closing Side-A Stage 2 `T0-L2` foundations (`collatz_conjecture_closed = false`;
pure `Finset`/`Real`/`Complex`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689` hub
imports, zero private helper clones):

1. **Exact additive coarse-vs-carry Parseval Pythagoras on `ZMod (p ^ (b + d))`** (reusing
   `SB #678` `probAddFT`, `parseval_probAddFT`, and `addCharNeg_mul_modulus_eq`):
   coarse marginal projection `coarseMarginal`, frequency lifting `probAddFT_coarse_mul_pow`,
   exact Pythagoras identity `add_carry_shell_parseval_pythagoras`, weighted carry variance
   identity `add_carry_shell_eq_weighted_carry_var`, and `p`-adic valuation conductor shell
   partition `add_carry_shell_conductor_partition`.
2. **Exact multiplicative Dirichlet-character carry-shell Pythagoras on `(ZMod (p ^ (b + d)))ˣ`:**
   unit projection `unitProj`, fibre cardinality `p ^ d`, `mulCharFT`, `mulChar_parseval`,
   `changeLevel` bijection with kernel-trivial characters `isCoarseChar`, and
   `mul_carry_shell_parseval_pythagoras`.
3. **Exact diagonal + off-diagonal word-collision split (`word_pushforward_l2_diag_offdiag`).**
-/

namespace CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovConductorFourierCocycleBase
open CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base

/-! ## 1. Additive Coarse-vs-Carry Parseval Pythagoras on `ZMod (p ^ (b + d))` -/

/-- Natural projection `ZMod (p ^ (b + d)) →+* ZMod (p ^ b)`. -/
def addProj (p b d : ℕ) : ZMod (p ^ (b + d)) →+* ZMod (p ^ b) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_add_right b d)) (ZMod (p ^ b))

lemma addProj_apply_eq_natCast {p b d : ℕ} [NeZero (p ^ (b + d))] (y : ZMod (p ^ (b + d))) :
    addProj p b d y = (y.val : ZMod (p ^ b)) := by
  unfold addProj
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

/-- Coarse additive marginal summing `P` over the `p ^ d` preimages of `x₀ : ZMod (p ^ b)`. -/
def coarseMarginal (p b d : ℕ) [NeZero (p ^ (b + d))]
    (P : ZMod (p ^ (b + d)) → ℝ) (x₀ : ZMod (p ^ b)) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ (b + d)) => addProj p b d y = x₀), P y

/-- Each additive fibre of `addProj p b d` has exact cardinality `p ^ d`. -/
lemma addProj_fiber_card {p b d : ℕ} (hp : 1 ≤ p)
    [NeZero (p ^ b)] [NeZero (p ^ (b + d))] (x₀ : ZMod (p ^ b)) :
    (Finset.univ.filter (fun y : ZMod (p ^ (b + d)) => addProj p b d y = x₀)).card = p ^ d := by
  have hpb_pos : 0 < p ^ b := pow_pos (by omega) b
  have hpow : p ^ b * p ^ d = p ^ (b + d) := (pow_add p b d).symm
  refine (Finset.card_bij (fun (y : ZMod (p ^ (b + d))) _ => (⟨y.val / p ^ b,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt y) hpow.symm)⟩ : Fin (p ^ d)))
    (fun _ _ => Finset.mem_univ _)
    (fun y₁ hy₁ y₂ hy₂ heq => by
      have hdiv : y₁.val / p ^ b = y₂.val / p ^ b := congrArg Fin.val heq
      have hm₁ : y₁.val % p ^ b = x₀.val := by
        have h := congrArg ZMod.val (Finset.mem_filter.mp hy₁).2
        rwa [addProj_apply_eq_natCast, ZMod.val_natCast] at h
      have hm₂ : y₂.val % p ^ b = x₀.val := by
        have h := congrArg ZMod.val (Finset.mem_filter.mp hy₂).2
        rwa [addProj_apply_eq_natCast, ZMod.val_natCast] at h
      have hval : y₁.val = y₂.val := by
        have h1 := Nat.div_add_mod y₁.val (p ^ b)
        have h2 := Nat.div_add_mod y₂.val (p ^ b)
        rw [← h1, ← h2, hdiv, hm₁, hm₂]
      exact ZMod.val_injective (p ^ (b + d)) hval)
    (fun q _ => by
      have hlt : x₀.val + p ^ b * q.val < p ^ (b + d) := by
        have hx : x₀.val < p ^ b := ZMod.val_lt x₀
        have hq : q.val + 1 ≤ p ^ d := q.isLt
        rw [← hpow]
        nlinarith
      let y : ZMod (p ^ (b + d)) := ((x₀.val + p ^ b * q.val : ℕ) : ZMod (p ^ (b + d)))
      have hy_val : y.val = x₀.val + p ^ b * q.val := ZMod.val_natCast_of_lt hlt
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [addProj_apply_eq_natCast, hy_val, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
      · ext; dsimp only; rw [hy_val]
        rw [Nat.add_mul_div_left _ _ hpb_pos, Nat.div_eq_of_lt (ZMod.val_lt x₀), zero_add])).trans
    (Fintype.card_fin (p ^ d))

/-- **Fourier lifting identity for `coarseMarginal`:**
`probAddFT (p ^ (b + d)) P (p ^ d * η.val) = probAddFT (p ^ b) (coarseMarginal p b d P) η`. -/
theorem probAddFT_coarse_mul_pow {p b d : ℕ} (hp : 1 ≤ p)
    [NeZero (p ^ b)] [NeZero (p ^ (b + d))]
    (P : ZMod (p ^ (b + d)) → ℝ) (η : ZMod (p ^ b)) :
    probAddFT (p ^ (b + d)) (fun y => (P y : ℂ)) (((p ^ d * η.val : ℕ) : ZMod (p ^ (b + d)))) =
      probAddFT (p ^ b) (fun x₀ => (coarseMarginal p b d P x₀ : ℂ)) η := by
  have hd_pos : 0 < p ^ d := pow_pos (by omega) d
  have hprod : p ^ d * p ^ b = p ^ (b + d) := by rw [← pow_add, Nat.add_comm]
  unfold probAddFT
  calc ∑ y : ZMod (p ^ (b + d)), (P y : ℂ) *
          addCharNeg (p ^ (b + d)) (((p ^ d * η.val : ℕ) : ZMod (p ^ (b + d))) * y)
      = ∑ y : ZMod (p ^ (b + d)), (P y : ℂ) * addCharNeg (p ^ b) (η * addProj p b d y) :=
          Finset.sum_congr rfl fun y _ => by
            rw [addCharNeg_mul_modulus_eq hd_pos hprod η y, addProj_apply_eq_natCast]
    _ = ∑ x₀ : ZMod (p ^ b),
          ∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ (b + d)) => addProj p b d y = x₀),
            (P y : ℂ) * addCharNeg (p ^ b) (η * addProj p b d y) := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    _ = ∑ x₀ : ZMod (p ^ b), (coarseMarginal p b d P x₀ : ℂ) * addCharNeg (p ^ b) (η * x₀) :=
          Finset.sum_congr rfl fun x₀ _ => by
            have hcongr : ∀ y ∈ Finset.univ.filter
                (fun y : ZMod (p ^ (b + d)) => addProj p b d y = x₀),
                (P y : ℂ) * addCharNeg (p ^ b) (η * addProj p b d y) =
                (P y : ℂ) * addCharNeg (p ^ b) (η * x₀) := fun y hy => by
              rw [(Finset.mem_filter.mp hy).2]
            rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
            congr 1; unfold coarseMarginal; push_cast; rfl

/-- Exact bijection between multiples of `p ^ d` in `ZMod (p ^ (b + d))` and `ZMod (p ^ b)`. -/
private lemma sum_dvd_pow_eq {p b d : ℕ} (hp : 1 ≤ p)
    [NeZero (p ^ b)] [NeZero (p ^ (b + d))]
    (f : ZMod (p ^ (b + d)) → ℝ) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (p ^ (b + d)) => p ^ d ∣ ξ.val), f ξ =
      ∑ η : ZMod (p ^ b), f (((p ^ d * η.val : ℕ) : ZMod (p ^ (b + d)))) := by
  have hpd_pos : 0 < p ^ d := pow_pos (by omega) d
  have hpow : p ^ d * p ^ b = p ^ (b + d) := by rw [← pow_add, Nat.add_comm]
  symm
  refine Finset.sum_nbij (fun η : ZMod (p ^ b) => (((p ^ d * η.val : ℕ) : ZMod (p ^ (b + d)))))
    (fun η _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hlt : p ^ d * η.val < p ^ (b + d) := by
        rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt η) hpd_pos
      rw [ZMod.val_natCast_of_lt hlt]; exact dvd_mul_right _ _⟩)
    (fun η₁ _ η₂ _ heq => by
      have h1 : p ^ d * η₁.val < p ^ (b + d) := by
        rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt η₁) hpd_pos
      have h2 : p ^ d * η₂.val < p ^ (b + d) := by
        rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt η₂) hpd_pos
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      exact ZMod.val_injective (p ^ b) (Nat.eq_of_mul_eq_mul_left hpd_pos hv))
    (fun ξ hξ => by
      obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hξ).2
      have hq_lt : q < p ^ b := by
        have hlt : ξ.val < p ^ (b + d) := ZMod.val_lt ξ
        rw [hq, ← hpow] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨(q : ZMod (p ^ b)), Finset.mem_univ _, ?_⟩
      dsimp only
      rw [ZMod.val_natCast_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val])
    (fun _ _ => rfl)

/-- **Exact additive coarse-vs-carry Parseval Pythagoras on `ZMod (p ^ (b + d))`:**
`∑ y, P(y)^2 - p^{-d} ∑ x₀, coarse(x₀)^2 = p^{-(b+d)} ∑_{¬ (p^d ∣ ξ.val)} ‖P̂(ξ)‖^2`. -/
theorem add_carry_shell_parseval_pythagoras {p b d : ℕ} (hp : 1 ≤ p)
    [NeZero (p ^ b)] [NeZero (p ^ (b + d))]
    (P : ZMod (p ^ (b + d)) → ℝ) :
    ∑ y : ZMod (p ^ (b + d)), (P y) ^ 2 -
        (1 / (p : ℝ) ^ d) * ∑ x₀ : ZMod (p ^ b), (coarseMarginal p b d P x₀) ^ 2 =
      (1 / (p : ℝ) ^ (b + d)) *
        ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (p ^ (b + d)) => ¬ (p ^ d ∣ ξ.val)),
          ‖probAddFT (p ^ (b + d)) (fun y => (P y : ℂ)) ξ‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hpb_ne : (p : ℝ) ^ b ≠ 0 := (pow_pos hp_pos b).ne'
  have hpd_ne : (p : ℝ) ^ d ≠ 0 := (pow_pos hp_pos d).ne'
  have hpbd_ne : (p : ℝ) ^ (b + d) ≠ 0 := (pow_pos hp_pos (b + d)).ne'
  have hP1 := parseval_probAddFT (N := p ^ (b + d)) (fun y => (P y : ℂ))
  have hP2 := parseval_probAddFT (N := p ^ b) (fun x₀ => (coarseMarginal p b d P x₀ : ℂ))
  have hnorm_real : ∀ r : ℝ, ‖(r : ℂ)‖ ^ 2 = r ^ 2 := fun r => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_real] at hP1 hP2
  push_cast at hP1 hP2
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ξ : ZMod (p ^ (b + d)) => p ^ d ∣ ξ.val)
    (fun ξ => ‖probAddFT (p ^ (b + d)) (fun y => (P y : ℂ)) ξ‖ ^ 2)
  have hcoarse : ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (p ^ (b + d)) => p ^ d ∣ ξ.val),
      ‖probAddFT (p ^ (b + d)) (fun y => (P y : ℂ)) ξ‖ ^ 2 =
      (p : ℝ) ^ b * ∑ x₀ : ZMod (p ^ b), (coarseMarginal p b d P x₀) ^ 2 := by
    rw [sum_dvd_pow_eq hp]
    simp_rw [probAddFT_coarse_mul_pow hp P]
    exact hP2
  rw [hcoarse, hP1] at hsplit
  have hpow_mul : (p : ℝ) ^ (b + d) = (p : ℝ) ^ b * (p : ℝ) ^ d := pow_add (p : ℝ) b d
  have hdiff : ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (p ^ (b + d)) => ¬ (p ^ d ∣ ξ.val)),
        ‖probAddFT (p ^ (b + d)) (fun y => (P y : ℂ)) ξ‖ ^ 2 =
      (p : ℝ) ^ (b + d) * ∑ y : ZMod (p ^ (b + d)), (P y) ^ 2 -
        (p : ℝ) ^ b * ∑ x₀ : ZMod (p ^ b), (coarseMarginal p b d P x₀) ^ 2 := by
    linarith
  rw [hdiff, hpow_mul]
  field_simp [hpb_ne, hpd_ne]

/-- Non-negativity of the additive carry-shell excess for all real functions `P`. -/
theorem add_carry_shell_excess_nonneg {p b d : ℕ} (hp : 1 ≤ p)
    [NeZero (p ^ b)] [NeZero (p ^ (b + d))]
    (P : ZMod (p ^ (b + d)) → ℝ) :
    0 ≤ ∑ y : ZMod (p ^ (b + d)), (P y) ^ 2 -
        (1 / (p : ℝ) ^ d) * ∑ x₀ : ZMod (p ^ b), (coarseMarginal p b d P x₀) ^ 2 := by
  rw [add_carry_shell_parseval_pythagoras hp P]
  exact mul_nonneg (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Weighted carry-variance identity** for non-negative `P` on `ZMod (p ^ (b + d))`. -/
theorem add_carry_shell_eq_weighted_carry_var {p b d : ℕ}
    [NeZero (p ^ b)] [NeZero (p ^ (b + d))]
    {P : ZMod (p ^ (b + d)) → ℝ} (hP : ∀ y, 0 ≤ P y) :
    ∑ y : ZMod (p ^ (b + d)), (P y) ^ 2 -
        (1 / (p : ℝ) ^ d) * ∑ x₀ : ZMod (p ^ b), (coarseMarginal p b d P x₀) ^ 2 =
      ∑ x₀ : ZMod (p ^ b), (coarseMarginal p b d P x₀) ^ 2 *
        ((∑ c ∈ Finset.univ.filter (fun y : ZMod (p ^ (b + d)) => addProj p b d y = x₀),
            (P c / coarseMarginal p b d P x₀) ^ 2) - 1 / (p : ℝ) ^ d) := by
  have hfib : ∑ y : ZMod (p ^ (b + d)), (P y) ^ 2 =
      ∑ x₀ : ZMod (p ^ b),
        ∑ c ∈ Finset.univ.filter (fun y : ZMod (p ^ (b + d)) => addProj p b d y = x₀), (P c) ^ 2 :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  rw [hfib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  set ν := coarseMarginal p b d P x₀
  set F := Finset.univ.filter (fun y : ZMod (p ^ (b + d)) => addProj p b d y = x₀)
  by_cases hν : ν = 0
  · have hzero : ∀ c ∈ F, P c = 0 := fun c hc =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hP y)).mp hν c hc
    have hsum0 : ∑ c ∈ F, (P c) ^ 2 = 0 :=
      Finset.sum_eq_zero fun c hc => by simp [hzero c hc]
    simp [hν, hsum0]
  · have hscale : ν ^ 2 * ∑ c ∈ F, (P c / ν) ^ 2 = ∑ c ∈ F, (P c) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hν)]
    rw [mul_sub, hscale]; ring

/-- Additive `p`-adic conductor shell of exact order `p ^ k` in `ZMod (p ^ m)`. -/
def addConductorShell (p m k : ℕ) [NeZero (p ^ m)] : Finset (ZMod (p ^ m)) :=
  Finset.univ.filter fun ξ => ξ ≠ 0 ∧ p ^ (m - k) ∣ ξ.val ∧ ¬ (p ^ (m - k + 1) ∣ ξ.val)

/-- **Exact `p`-adic valuation conductor-shell partition** of `∑_{ξ ≠ 0} ‖P̂(ξ)‖^2` into
coarse shells `1 ≤ k ≤ b` and carry shells `b < k ≤ b + d`. -/
theorem add_carry_shell_conductor_partition {p b d : ℕ}
    [NeZero (p ^ (b + d))] (f : ZMod (p ^ (b + d)) → ℝ) :
    (∑ ξ ∈ Finset.univ.erase (0 : ZMod (p ^ (b + d))), f ξ =
      ∑ k ∈ Finset.Icc 1 b, ∑ ξ ∈ addConductorShell p (b + d) k, f ξ +
      ∑ k ∈ Finset.Icc (b + 1) (b + d), ∑ ξ ∈ addConductorShell p (b + d) k, f ξ) ∧
    (∑ k ∈ Finset.Icc 1 b, ∑ ξ ∈ addConductorShell p (b + d) k, f ξ =
      ∑ ξ ∈ (Finset.univ.erase (0 : ZMod (p ^ (b + d)))).filter (fun ξ => p ^ d ∣ ξ.val), f ξ) ∧
    (∑ k ∈ Finset.Icc (b + 1) (b + d), ∑ ξ ∈ addConductorShell p (b + d) k, f ξ =
      ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (p ^ (b + d)) => ¬ (p ^ d ∣ ξ.val)), f ξ) := by
  have hmem_unique : ∀ (ξ : ZMod (p ^ (b + d))), ξ ≠ 0 →
      ∃! k, k ∈ Finset.Icc 1 (b + d) ∧ ξ ∈ addConductorShell p (b + d) k := by
    intro ξ hξ
    have hv_pos : 0 < ξ.val := Nat.pos_of_ne_zero fun h => hξ ((ZMod.val_eq_zero ξ).mp h)
    have hv_lt : ξ.val < p ^ (b + d) := ZMod.val_lt ξ
    have hnot_top : ¬ (p ^ (b + d) ∣ ξ.val) := fun hd =>
      Nat.not_lt_of_ge (Nat.le_of_dvd hv_pos hd) hv_lt
    have hex : ∃ j, ¬ (p ^ (j + 1) ∣ ξ.val) := ⟨b + d, fun hd =>
      hnot_top ((pow_dvd_pow p (Nat.le_succ (b + d))).trans hd)⟩
    let j₀ := Nat.find hex
    have hj₀_not : ¬ (p ^ (j₀ + 1) ∣ ξ.val) := Nat.find_spec hex
    have hj₀_dvd : p ^ j₀ ∣ ξ.val := by
      cases hcase : j₀ with
      | zero => simp
      | succ j => exact not_not.mp (Nat.find_min hex (by omega : j < j₀))
    have hj₀_lt : j₀ < b + d := by
      by_contra hge
      push Not at hge
      exact hnot_top ((pow_dvd_pow p hge).trans hj₀_dvd)
    refine ⟨b + d - j₀, ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ, by rwa [Nat.sub_sub_self hj₀_lt.le],
        by rwa [Nat.sub_sub_self hj₀_lt.le]⟩⟩, fun k ⟨hk, hmem⟩ => ?_⟩
    rcases Finset.mem_Icc.mp hk with ⟨_, hkm⟩
    rcases (Finset.mem_filter.mp hmem).2 with ⟨_, hdvd, hndvd⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : j₀ + 1 ≤ b + d - k := by omega
      exact hj₀_not ((pow_dvd_pow p hle).trans hdvd)
    · have hle : b + d - k + 1 ≤ j₀ := by omega
      exact hndvd ((pow_dvd_pow p hle).trans hj₀_dvd)
  have hpart_coarse :
      ∑ k ∈ Finset.Icc 1 b, ∑ ξ ∈ addConductorShell p (b + d) k, f ξ =
      ∑ ξ ∈ (Finset.univ.erase (0 : ZMod (p ^ (b + d)))).filter (fun ξ => p ^ d ∣ ξ.val), f ξ := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ξ
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · rintro ⟨k, hk, hξ⟩
        rcases Finset.mem_Icc.mp hk with ⟨_, hkb⟩
        rcases (Finset.mem_filter.mp hξ).2 with ⟨hne, hdvd, _⟩
        exact ⟨hne, (pow_dvd_pow p (by omega : d ≤ b + d - k)).trans hdvd⟩
      · rintro ⟨hne, hdvd⟩
        obtain ⟨k, ⟨hk, hξ⟩, _⟩ := hmem_unique ξ hne
        have hkm := (Finset.mem_Icc.mp hk).2
        refine ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, ?_⟩, hξ⟩
        by_contra hgt
        push Not at hgt
        have hndvd := (Finset.mem_filter.mp hξ).2.2.2
        exact hndvd ((pow_dvd_pow p (by omega : b + d - k + 1 ≤ d)).trans hdvd)
    · intro k₁ hk₁ k₂ hk₂ hne
      refine Finset.disjoint_left.mpr fun ξ h1 h2 => hne ?_
      have hne0 := (Finset.mem_filter.mp h1).2.1
      obtain ⟨_, _, huniq⟩ := hmem_unique ξ hne0
      have e1 := huniq k₁ ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk₁).1,
        (Finset.mem_Icc.mp hk₁).2.trans (Nat.le_add_right b d)⟩, h1⟩
      have e2 := huniq k₂ ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk₂).1,
        (Finset.mem_Icc.mp hk₂).2.trans (Nat.le_add_right b d)⟩, h2⟩
      exact e1.trans e2.symm
  have hpart_carry :
      ∑ k ∈ Finset.Icc (b + 1) (b + d), ∑ ξ ∈ addConductorShell p (b + d) k, f ξ =
      ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (p ^ (b + d)) => ¬ (p ^ d ∣ ξ.val)), f ξ := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ξ
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, hξ⟩
        rcases Finset.mem_Icc.mp hk with ⟨hkb, hkm⟩
        have hndvd := (Finset.mem_filter.mp hξ).2.2.2
        exact fun hd => hndvd ((pow_dvd_pow p (by omega : b + d - k + 1 ≤ d)).trans hd)
      · intro hndvd
        have hne : ξ ≠ 0 := fun h0 => hndvd (by simp [h0])
        obtain ⟨k, ⟨hk, hξ⟩, _⟩ := hmem_unique ξ hne
        refine ⟨k, Finset.mem_Icc.mpr ⟨?_, (Finset.mem_Icc.mp hk).2⟩, hξ⟩
        by_contra hle
        push Not at hle
        have hdvd := (Finset.mem_filter.mp hξ).2.2.1
        exact hndvd ((pow_dvd_pow p (by omega : d ≤ b + d - k)).trans hdvd)
    · intro k₁ hk₁ k₂ hk₂ hne
      refine Finset.disjoint_left.mpr fun ξ h1 h2 => hne ?_
      have hne0 := (Finset.mem_filter.mp h1).2.1
      obtain ⟨_, _, huniq⟩ := hmem_unique ξ hne0
      have e1 := huniq k₁ ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk₁).1; omega,
        (Finset.mem_Icc.mp hk₁).2⟩, h1⟩
      have e2 := huniq k₂ ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk₂).1; omega,
        (Finset.mem_Icc.mp hk₂).2⟩, h2⟩
      exact e1.trans e2.symm
  refine ⟨?_, hpart_coarse, hpart_carry⟩
  rw [hpart_coarse, hpart_carry]
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (0 : ZMod (p ^ (b + d))))
    (fun ξ => p ^ d ∣ ξ.val) f
  rw [← h]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ξ; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  exact ⟨fun ⟨_, hnd⟩ => hnd, fun hnd => ⟨fun h0 => hnd (by simp [h0]), hnd⟩⟩

/-! ## 2. Multiplicative Dirichlet-Character Carry-Shell Pythagoras on `(ZMod (p ^ (b + d)))ˣ` -/

/-- Natural unit-group projection `(ZMod (p ^ (b + d)))ˣ →* (ZMod (p ^ b))ˣ`. -/
def unitProj (p b d : ℕ) : (ZMod (p ^ (b + d)))ˣ →* (ZMod (p ^ b))ˣ :=
  Units.map (addProj p b d).toMonoidHom

lemma unitProj_val_eq {p b d : ℕ} (y : (ZMod (p ^ (b + d)))ˣ) :
    ((unitProj p b d y : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) = addProj p b d (y : ZMod (p ^ (b + d))) :=
  rfl

lemma isUnit_addProj_iff {p b d : ℕ} (hb : 1 ≤ b)
    [NeZero (p ^ b)] [NeZero (p ^ (b + d))]
    (y : ZMod (p ^ (b + d))) : IsUnit (addProj p b d y) ↔ IsUnit y := by
  rw [addProj_apply_eq_natCast, ZMod.isUnit_iff_coprime]
  conv_rhs => rw [show y = (y.val : ZMod (p ^ (b + d))) from (ZMod.natCast_zmod_val y).symm]
  rw [ZMod.isUnit_iff_coprime]
  exact ⟨fun h => (Nat.coprime_pow_right_iff (by omega : 0 < b + d) y.val p).mpr
      ((Nat.coprime_pow_right_iff (by omega : 0 < b) y.val p).mp h),
    fun h => (Nat.coprime_pow_right_iff (by omega : 0 < b) y.val p).mpr
      ((Nat.coprime_pow_right_iff (by omega : 0 < b + d) y.val p).mp h)⟩

/-- Surjectivity of `unitProj p b d` for prime `p` and `b ≥ 1`. -/
theorem unitProj_surjective {p b d : ℕ} (hb : 1 ≤ b)
    [NeZero (p ^ b)] [NeZero (p ^ (b + d))] :
    Function.Surjective (unitProj p b d) := by
  intro x₀
  have hcast : addProj p b d (x₀.val.val : ZMod (p ^ (b + d))) = (x₀ : ZMod (p ^ b)) := by
    unfold addProj
    rw [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow p (Nat.le_add_right b d)),
      ZMod.natCast_zmod_val]
  have hu : IsUnit (x₀.val.val : ZMod (p ^ (b + d))) :=
    (isUnit_addProj_iff hb _).mp (hcast.symm ▸ x₀.isUnit)
  refine ⟨hu.unit, Units.ext ?_⟩
  rw [unitProj_val_eq, IsUnit.unit_spec, hcast]

/-- Each multiplicative fibre of `unitProj p b d` has exact cardinality `p ^ d` (`b ≥ 1`). -/
lemma unitProj_fiber_card {p b d : ℕ} (hp : 1 ≤ p) (hb : 1 ≤ b)
    [NeZero (p ^ b)] [NeZero (p ^ (b + d))] (x₀ : (ZMod (p ^ b))ˣ) :
    (Finset.univ.filter (fun y : (ZMod (p ^ (b + d)))ˣ => unitProj p b d y = x₀)).card = p ^ d := by
  calc (Finset.univ.filter (fun y : (ZMod (p ^ (b + d)))ˣ => unitProj p b d y = x₀)).card
      = (Finset.univ.filter (fun y : ZMod (p ^ (b + d)) => addProj p b d y = (x₀ : ZMod (p ^ b)))).card := by
          refine Finset.card_bij (fun y _ => (y : ZMod (p ^ (b + d))))
            (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := congrArg Units.val (Finset.mem_filter.mp hy).2
              rwa [unitProj_val_eq] at this⟩)
            (fun _ _ _ _ h => Units.ext h)
            (fun z hz => by
              have hz_eq := (Finset.mem_filter.mp hz).2
              have hzu : IsUnit z := (isUnit_addProj_iff hb z).mp (hz_eq.symm ▸ x₀.isUnit)
              exact ⟨hzu.unit, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Units.ext (by rw [unitProj_val_eq, IsUnit.unit_spec, hz_eq])⟩,
                IsUnit.unit_spec hzu⟩)
    _ = p ^ d := addProj_fiber_card hp (x₀ : ZMod (p ^ b))

/-- Coarse multiplicative marginal summing `P` over the `p ^ d` unit preimages of `x₀`. -/
def unitCoarseMarginal (p b d : ℕ) [NeZero (p ^ (b + d))]
    (P : (ZMod (p ^ (b + d)))ˣ → ℝ) (x₀ : (ZMod (p ^ b))ˣ) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : (ZMod (p ^ (b + d)))ˣ => unitProj p b d y = x₀), P y

/-- Multiplicative Dirichlet-character transform `P̂(χ) = ∑_{y ∈ (ZMod N)ˣ} P(y) χ(y)`. -/
noncomputable def mulCharFT {N : ℕ} [NeZero N] (P : (ZMod N)ˣ → ℝ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ y : (ZMod N)ˣ, (P y : ℂ) * χ (y : ZMod N)

/-- Unit-modulus property of Dirichlet characters at units. -/
private lemma dirichlet_inv_eq_star {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = star (χ (u : ZMod N)) := by
  have hpow : χ (u : ZMod N) ^ (Fintype.card (ZMod N)ˣ) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm : ‖χ (u : ZMod N)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp
      (by rw [← norm_pow, hpow, norm_one])
  have hmul : χ (u : ZMod N) * star (χ (u : ZMod N)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hmul2 : χ (u : ZMod N) * χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hne : χ (u : ZMod N) ≠ 0 := by intro hz; simp [hz] at hnorm
  exact mul_left_cancel₀ hne (hmul2.trans hmul.symm)

/-- **Exact multiplicative Parseval identity on `(ZMod N)ˣ`.** -/
theorem mulChar_parseval {N : ℕ} [NeZero N] (P : (ZMod N)ˣ → ℝ) :
    ∑ χ : DirichletCharacter ℂ N, ‖mulCharFT P χ‖ ^ 2 =
      (N.totient : ℝ) * ∑ y : (ZMod N)ˣ, (P y) ^ 2 := by
  have hcomplex : ∑ χ : DirichletCharacter ℂ N, mulCharFT P χ * star (mulCharFT P χ) =
      (N.totient : ℂ) * ∑ y : (ZMod N)ˣ, ((P y : ℂ) ^ 2) := by
    calc ∑ χ : DirichletCharacter ℂ N, mulCharFT P χ * star (mulCharFT P χ)
        = ∑ χ : DirichletCharacter ℂ N,
            (∑ x : (ZMod N)ˣ, (P x : ℂ) * χ (x : ZMod N)) *
            (∑ y : (ZMod N)ˣ, (P y : ℂ) * χ ((y⁻¹ : (ZMod N)ˣ) : ZMod N)) :=
          Finset.sum_congr rfl fun χ _ => by
            unfold mulCharFT
            rw [star_sum]
            refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
            rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
              ← dirichlet_inv_eq_star χ y, mul_comm]
      _ = ∑ χ : DirichletCharacter ℂ N, ∑ x : (ZMod N)ˣ, ∑ y : (ZMod N)ˣ,
            ((P x : ℂ) * (P y : ℂ)) * (χ (y : ZMod N)⁻¹ * χ (x : ZMod N)) :=
          Finset.sum_congr rfl fun χ _ => by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hinv : ((y⁻¹ : (ZMod N)ˣ) : ZMod N) = (y : ZMod N)⁻¹ := by
              rw [← mul_one ((y : ZMod N)⁻¹),
                show (1 : ZMod N) = (y : ZMod N) * ((y⁻¹ : (ZMod N)ˣ) : ZMod N) by
                  rw [← Units.val_mul, mul_inv_cancel, Units.val_one],
                ← mul_assoc, ZMod.inv_mul_of_unit _ y.isUnit, one_mul]
            rw [hinv]; ring
      _ = ∑ x : (ZMod N)ˣ, ∑ y : (ZMod N)ˣ,
            ((P x : ℂ) * (P y : ℂ)) *
              ∑ χ : DirichletCharacter ℂ N, χ (y : ZMod N)⁻¹ * χ (x : ZMod N) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : (ZMod N)ˣ, ∑ y : (ZMod N)ˣ,
            ((P x : ℂ) * (P y : ℂ)) * (if (y : ZMod N) = (x : ZMod N) then (N.totient : ℂ) else 0) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ y.isUnit (x : ZMod N)]
      _ = (N.totient : ℂ) * ∑ x : (ZMod N)ˣ, ((P x : ℂ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · simp; ring
          · intro y _ hy
            have hne : (y : ZMod N) ≠ (x : ZMod N) := fun h => hy (Units.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ x) h
  have hnorm_sq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq] at hcomplex
  have hcast : ((∑ χ : DirichletCharacter ℂ N, ‖mulCharFT P χ‖ ^ 2 : ℝ) : ℂ) =
      (((N.totient : ℝ) * ∑ y : (ZMod N)ˣ, (P y) ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_pow] using hcomplex
  exact Complex.ofReal_injective hcast

/-- A Dirichlet character mod `p ^ (b + d)` is coarse (factors through `p ^ b`) iff it is
trivial on `ker((ZMod (p ^ (b + d)))ˣ →* (ZMod (p ^ b))ˣ)`. -/
def isCoarseChar (p b d : ℕ) (χ : DirichletCharacter ℂ (p ^ (b + d))) : Prop :=
  ∀ k : (ZMod (p ^ (b + d)))ˣ, unitProj p b d k = 1 → χ (k : ZMod (p ^ (b + d))) = 1

/-- Lifting a coarse character via `DirichletCharacter.changeLevel` gives a bijection onto
`isCoarseChar` characters (`b ≥ 1`). -/
private lemma coarse_mulChar_sum_eq {p b d : ℕ} (hb : 1 ≤ b)
    [NeZero (p ^ b)] [NeZero (p ^ (b + d))]
    (P : (ZMod (p ^ (b + d)))ˣ → ℝ) :
    ∑ χ ∈ Finset.univ.filter (isCoarseChar p b d), ‖mulCharFT P χ‖ ^ 2 =
      ∑ χ₀ : DirichletCharacter ℂ (p ^ b), ‖mulCharFT (unitCoarseMarginal p b d P) χ₀‖ ^ 2 := by
  have hdvd : p ^ b ∣ p ^ (b + d) := pow_dvd_pow p (Nat.le_add_right b d)
  have hft_eq : ∀ χ₀ : DirichletCharacter ℂ (p ^ b),
      mulCharFT P (DirichletCharacter.changeLevel hdvd χ₀) =
        mulCharFT (unitCoarseMarginal p b d P) χ₀ := fun χ₀ => by
    unfold mulCharFT unitCoarseMarginal
    have hpt : ∀ y : (ZMod (p ^ (b + d)))ˣ,
        DirichletCharacter.changeLevel hdvd χ₀ (y : ZMod (p ^ (b + d))) =
          χ₀ ((unitProj p b d y : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) := fun y => by
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hdvd y]; rfl
    simp_rw [hpt]
    rw [← Finset.sum_fiberwise_of_maps_to (fun (y : (ZMod (p ^ (b + d)))ˣ) _ =>
      Finset.mem_univ (unitProj p b d y))]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    have hcongr : ∀ y ∈ Finset.univ.filter (fun y => unitProj p b d y = x₀),
        (P y : ℂ) * χ₀ ((unitProj p b d y : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) =
        (P y : ℂ) * χ₀ (x₀ : ZMod (p ^ b)) := fun y hy => by rw [(Finset.mem_filter.mp hy).2]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
    congr 1; push_cast; rfl
  symm
  refine Finset.sum_nbij (DirichletCharacter.changeLevel hdvd)
    (fun χ₀ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => by
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hdvd k]
      have : (ZMod.cast (k : ZMod (p ^ (b + d))) : ZMod (p ^ b)) =
          ((unitProj p b d k : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) := rfl
      rw [this, hk, Units.val_one, map_one]⟩)
    (fun χ₁ _ χ₂ _ heq => by
      ext z
      by_cases hz : IsUnit (z : ZMod (p ^ b))
      · obtain ⟨y, hy⟩ := unitProj_surjective (p := p) (b := b) (d := d) hb hz.unit
        have h := DFunLike.congr_fun heq (y : ZMod (p ^ (b + d)))
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ hdvd y,
          DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ hdvd y] at h
        have hcast : (ZMod.cast (y : ZMod (p ^ (b + d))) : ZMod (p ^ b)) = z := by
          change ((unitProj p b d y : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) = z
          rw [hy, IsUnit.unit_spec]
        rwa [hcast] at h
      · rw [MulChar.map_nonunit χ₁ hz, MulChar.map_nonunit χ₂ hz])
    (fun χ hχ => by
      have hker : ∀ k : (ZMod (p ^ (b + d)))ˣ, unitProj p b d k = 1 →
          χ (k : ZMod (p ^ (b + d))) = 1 := (Finset.mem_filter.mp hχ).2
      let lift : (ZMod (p ^ b))ˣ → (ZMod (p ^ (b + d)))ˣ :=
        Function.surjInv (unitProj_surjective (p := p) (b := b) (d := d) hb)
      have hlift_spec : ∀ x : (ZMod (p ^ b))ˣ, unitProj p b d (lift x) = x :=
        Function.surjInv_eq (unitProj_surjective (p := p) (b := b) (d := d) hb)
      let f : (ZMod (p ^ b))ˣ →* ℂˣ :=
        { toFun := fun x => Units.mkOfMulEqOne (χ (lift x : ZMod (p ^ (b + d))))
            (χ ((lift x)⁻¹ : (ZMod (p ^ (b + d)))ˣ))
            (by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])
          map_one' := by
            ext; dsimp only [Units.val_mkOfMulEqOne]
            exact hker (lift 1) (hlift_spec 1)
          map_mul' := fun x y => by
            ext; dsimp only [Units.val_mkOfMulEqOne, Units.val_mul]
            have hrel : unitProj p b d (lift (x * y) * (lift x * lift y)⁻¹) = 1 := by
              rw [map_mul, map_inv, map_mul, hlift_spec, hlift_spec, hlift_spec, mul_inv_cancel]
            have h1 := hker _ hrel
            have h2 : lift (x * y) = (lift (x * y) * (lift x * lift y)⁻¹) * (lift x * lift y) := by
              group
            conv_lhs => rw [h2, Units.val_mul, map_mul, h1, one_mul, Units.val_mul, map_mul] }
      let χ₀ : DirichletCharacter ℂ (p ^ b) := MulChar.ofUnitHom f
      refine ⟨χ₀, Finset.mem_univ _, ?_⟩
      ext z
      by_cases hz : IsUnit (z : ZMod (p ^ (b + d)))
      · let y := hz.unit
        have hy_val : (y : ZMod (p ^ (b + d))) = z := IsUnit.unit_spec hz
        rw [← hy_val, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hdvd y]
        let x := unitProj p b d y
        have hcast : (ZMod.cast (y : ZMod (p ^ (b + d))) : ZMod (p ^ b)) = (x : ZMod (p ^ b)) := rfl
        rw [hcast]
        have hval_eq : χ₀ (x : ZMod (p ^ b)) = (f x : ℂ) := by simp [χ₀]
        rw [hval_eq]
        dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mkOfMulEqOne]
        have hrel : unitProj p b d (lift x * y⁻¹) = 1 := by
          rw [map_mul, map_inv, hlift_spec, mul_inv_cancel]
        have h2 : lift x = (lift x * y⁻¹) * y := by group
        rw [h2, Units.val_mul, map_mul, hker _ hrel, one_mul]
      · rw [MulChar.map_nonunit χ hz, MulChar.map_nonunit _ hz])
    (fun χ₀ _ => by rw [hft_eq χ₀])

/-- **Exact multiplicative Dirichlet-character carry-shell Pythagoras on `(ZMod (p ^ (b + d)))ˣ`:**
`∑ y, P(y)^2 - p^{-d} ∑ x₀, unitCoarse(x₀)^2 = |U_{b+d}|^{-1} ∑_{χ ∉ coarseChars} ‖P̂(χ)‖^2`. -/
theorem mul_carry_shell_parseval_pythagoras {p b d : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    [NeZero (p ^ b)] [NeZero (p ^ (b + d))]
    (P : (ZMod (p ^ (b + d)))ˣ → ℝ) :
    ∑ y : (ZMod (p ^ (b + d)))ˣ, (P y) ^ 2 -
        (1 / (p : ℝ) ^ d) * ∑ x₀ : (ZMod (p ^ b))ˣ, (unitCoarseMarginal p b d P x₀) ^ 2 =
      (1 / (Fintype.card (ZMod (p ^ (b + d)))ˣ : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (p ^ (b + d)) =>
          ¬ isCoarseChar p b d χ), ‖mulCharFT P χ‖ ^ 2 := by
  have hcard_eq : Fintype.card (ZMod (p ^ (b + d)))ˣ = (p ^ (b + d)).totient :=
    ZMod.card_units_eq_totient _
  have htot_rel : (p ^ (b + d)).totient = p ^ d * (p ^ b).totient := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < b + d),
      Nat.totient_prime_pow hp (by omega : 0 < b)]
    have : p ^ (b + d - 1) = p ^ d * p ^ (b - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have htot_b_pos : (0 : ℝ) < ((p ^ b).totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos hp.pos b))
  have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hp.pos) d
  have htot_bd_pos : (0 : ℝ) < ((p ^ (b + d)).totient : ℝ) := by
    rw [htot_rel, Nat.cast_mul, Nat.cast_pow]; exact mul_pos hpd_pos htot_b_pos
  have hP1 := mulChar_parseval (N := p ^ (b + d)) P
  have hP2 := mulChar_parseval (N := p ^ b) (unitCoarseMarginal p b d P)
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (isCoarseChar p b d)
    (fun χ => ‖mulCharFT P χ‖ ^ 2)
  rw [coarse_mulChar_sum_eq hb P, hP2, hP1] at hsplit
  rw [hcard_eq]
  have htot_cast : ((p ^ (b + d)).totient : ℝ) = (p : ℝ) ^ d * ((p ^ b).totient : ℝ) := by
    rw [htot_rel]; push_cast; rfl
  have hdiff : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (p ^ (b + d)) =>
        ¬ isCoarseChar p b d χ), ‖mulCharFT P χ‖ ^ 2 =
      ((p ^ (b + d)).totient : ℝ) * ∑ y : (ZMod (p ^ (b + d)))ˣ, (P y) ^ 2 -
        ((p ^ b).totient : ℝ) * ∑ x₀ : (ZMod (p ^ b))ˣ, (unitCoarseMarginal p b d P x₀) ^ 2 := by
    linarith
  rw [hdiff, htot_cast]
  field_simp [hpd_pos.ne', htot_b_pos.ne']

/-! ## 3. Exact Diagonal + Off-Diagonal Word-Collision Split -/

/-- **Exact diagonal + off-diagonal word-collision split** for any finite weighted pushforward:
`∑ g, (∑_{u ∈ W_I, τ u = g} w u)^2 = ∑_{u ∈ W_I} w(u)^2 + ∑_{u ∈ W_I} ∑_{v ∈ W_I \ {u}} 1_{τ u = τ v} w(u) w(v)`. -/
theorem word_pushforward_l2_diag_offdiag {W G : Type*} [Fintype G]
    (W_I : Finset W) (w : W → ℝ) (τ : W → G) :
    ∑ g : G, (∑ u ∈ W_I.filter (fun u => τ u = g), w u) ^ 2 =
      (∑ u ∈ W_I, (w u) ^ 2) +
        ∑ u ∈ W_I, ∑ v ∈ W_I.erase u, if τ u = τ v then w u * w v else 0 := by
  have hsq : ∀ g : G, (∑ u ∈ W_I.filter (fun u => τ u = g), w u) ^ 2 =
      ∑ u ∈ W_I.filter (fun u => τ u = g), ∑ v ∈ W_I.filter (fun v => τ v = g), w u * w v :=
    fun g => by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
  simp_rw [hsq]
  have hrew : ∀ g : G,
      ∑ u ∈ W_I.filter (fun u => τ u = g), ∑ v ∈ W_I.filter (fun v => τ v = g), w u * w v =
      ∑ u ∈ W_I.filter (fun u => τ u = g),
        ∑ v ∈ W_I, if τ u = τ v then w u * w v else 0 := fun g =>
    Finset.sum_congr rfl fun u hu => by
      have hug : τ u = g := (Finset.mem_filter.mp hu).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp [hug, eq_comm]
  simp_rw [hrew]
  rw [Finset.sum_fiberwise_of_maps_to (s := W_I) (t := Finset.univ) (g := τ)
    (fun _ _ => Finset.mem_univ _)]
  calc ∑ u ∈ W_I, ∑ v ∈ W_I, (if τ u = τ v then w u * w v else 0)
      = ∑ u ∈ W_I, ((w u) ^ 2 + ∑ v ∈ W_I.erase u, if τ u = τ v then w u * w v else 0) :=
          Finset.sum_congr rfl fun u hu => by
            rw [← Finset.add_sum_erase W_I _ hu]
            simp [sq]
    _ = (∑ u ∈ W_I, (w u) ^ 2) +
          ∑ u ∈ W_I, ∑ v ∈ W_I.erase u, if τ u = τ v then w u * w v else 0 :=
          Finset.sum_add_distrib

end CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase

/- APAF Bioinformatics | KrasikovWindowedParsevalCarryShellBase.lean | Approved | 2026-12-28 -/