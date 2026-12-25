/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovOperatorL2SandwichBase
import CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore

/-!
# `#662 <-> #624` `p = 3` Bridge, Unconditional `fiberMin -> 1` & `L^{9/5}` Prime Dichotomy (`#663` Core)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems:

1. `statSeedModP_three_eq_p3StatSeed`, `statSyracuseDensity_three_one_eq_kirchhoffWeight`, and
   `statSyracuseDensity_three_one_l2_lp_orlicz_bounds`: exact identification of `#662`'s
   stationary martingale at `p = 3, α = 1` with `#649`'s `p3StatSeed` and `#624`'s
   `kirchhoffWeight`, transferring uniform `L^p` (`1 < p < 2`), uniform Orlicz `L log L`,
   uniform KL, and polynomial `L^2` bounds.
2. `p3_alpha1_fiberMin_defect_summable_and_tendsto_zero`, `p3_alpha1_max_fiberMin_tendsto_one`,
   and `p3_alpha1_haar_positive_fraction_near_one`: unconditional `p = 3, α = 1` convergence
   of `E_π[fiberMin] → 1`, `max_u fiberMin → 1`, and uniform Haar-positive fraction near `1`.
3. `p3_vs_pge5_alpha1_subquadratic_l95_and_increment_dichotomy`: complete unconditional
   `p = 3` vs. `∀ p ≥ 5` Foil-2 dichotomy in both `L^{9/5}` and `L^2` martingale increments.
4. Principal declaration `#663`: `krasikov_operator_l2_sandwich_and_doob_kl_convergence_core`.
-/

namespace CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanKakutaniCornerBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore
open CollatzAnalytic.KrasikovOperatorL2SandwichBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore

/-! ## 1. Theorem 5: Exact `#662 <-> #649/#624` `p = 3` Bridge -/

private lemma level1_fiber_sum_klCycleSum_three_eq {u : ℕ} {c : ℤ} {α : ℝ}
    (hu : u ∈ coprimeModP 3 1) {f₁ f₂ : ℕ → ℝ}
    (hsum : ∑ r₀ ∈ coprimeModP 3 1, f₁ r₀ = ∑ r₀ ∈ coprimeModP 3 1, f₂ r₀) :
    ∑ j ∈ Finset.range 3, klCycleSum 3 c 2 α f₁ (u + j * 3) =
      ∑ j ∈ Finset.range 3, klCycleSum 3 c 2 α f₂ (u + j * 3) := by
  have hp : Nat.Prime 3 := by decide
  have hp_odd : (3 : ℕ) % 2 = 1 := by decide
  have hdual_fib : ∀ s ∈ coprimeModP 3 1,
      ∑ j ∈ Finset.range 3, dualCP 3 c 2 f₁ (s + j * 3) =
        ∑ j ∈ Finset.range 3, dualCP 3 c 2 f₂ (s + j * 3) := fun s hs => by
    have hev : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range 3, dualCP 3 c 2 f (s + j * 3) =
        if oddChildModP 3 c 1 0 = s then ∑ r₀ ∈ coprimeModP 3 1, f r₀ else 0 := fun f => by
      unfold dualCP; rw [Finset.sum_comm]; simp only [show (2 : ℕ) - 1 = 1 by rfl]
      have hin : ∀ r₀ ∈ coprimeModP 3 1,
          (∑ j ∈ Finset.range 3, if oddChildModP 3 c 2 r₀ = s + j * 3 then f r₀ else 0) =
            if oddChildModP 3 c 1 0 = s then f r₀ else 0 := fun r₀ _ => by
        have hmod := oddChildModP_level2_mod_p_const (p := 3) (c := c) (r₀ := r₀) hp hp_odd
        by_cases hcs : oddChildModP 3 c 1 0 = s
        · rw [ite_eq_left hcs]
          have hlt9 : oddChildModP 3 c 2 r₀ < 9 := by
            have hpos : (0 : ℤ) < ((3 ^ 2 : ℕ) : ℤ) := by norm_num
            have hcast : (oddChildModP 3 c 2 r₀ : ℤ) =
                (((3 : ℤ) * r₀ + c) * (((3 ^ 2 + 1) / 2 : ℕ) : ℤ)) % ((3 ^ 2 : ℕ) : ℤ) := by
              unfold oddChildModP; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
            exact_mod_cast (hcast.symm ▸ Int.emod_lt_of_pos _ hpos)
          have hdec : s + (oddChildModP 3 c 2 r₀ / 3) * 3 = oddChildModP 3 c 2 r₀ := by
            rw [← hcs, ← hmod]; omega
          rw [Finset.sum_eq_single (oddChildModP 3 c 2 r₀ / 3)]
          · rw [ite_eq_left hdec.symm]
          · intro j _ hne; split_ifs with heq
            · omega
            · rfl
          · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
        · rw [ite_eq_right hcs]
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with heq
          · exfalso; have hm := congrArg (· % 3) heq
            rw [hmod] at hm
            have hs3 : s < 3 := by simpa using (coprimeModP_mem_iff.mp hs).1
            omega
          · rfl
      rw [Finset.sum_congr rfl hin]; split_ifs <;> simp
    rw [hev f₁, hev f₂, hsum]
  have hmul_iter : ∀ i : ℕ, ∀ s ∈ coprimeModP 3 1,
      ∑ r ∈ liftFiber 3 1 s, dualCP 3 c 2 f₁ (mul2PowP 3 2 i r) =
        ∑ r ∈ liftFiber 3 1 s, dualCP 3 c 2 f₂ (mul2PowP 3 2 i r) := fun i => by
    induction i with
    | zero =>
        intro s hs
        have h0 : ∀ f : ℕ → ℝ, ∑ r ∈ liftFiber 3 1 s, dualCP 3 c 2 f (mul2PowP 3 2 0 r) =
            ∑ j ∈ Finset.range 3, dualCP 3 c 2 f (s + j * 3) := fun f => by
          rw [liftFiber_eq_image hp le_rfl hs, Finset.sum_image (fun j₁ _ j₂ _ heq => by
            simp only [pow_one] at heq; omega)]
          refine Finset.sum_congr rfl fun j hj => by
            have hs3 : s < 3 := by simpa using (coprimeModP_mem_iff.mp hs).1
            have hj3 : j < 3 := Finset.mem_range.mp hj
            simp only [pow_one]; rw [mul2PowP_zero (by omega)]
        rw [h0 f₁, h0 f₂]; exact hdual_fib s hs
    | succ i ih =>
        intro s hs
        have hstep : ∀ f : ℕ → ℝ,
            ∑ r ∈ liftFiber 3 1 s, dualCP 3 c 2 f (mul2PowP 3 2 (i + 1) r) =
              ∑ r ∈ liftFiber 3 1 (mul2PowP 3 1 1 s), dualCP 3 c 2 f (mul2PowP 3 2 i r) := fun f => by
          have himg := mul2PowP_bij_liftFiber (p := 3) (B := 1) (u := s) hp hp_odd le_rfl hs
          rw [← himg, Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq => by
            have h1 := (mem_liftFiber_iff.mp hr₁).1; have h2 := (mem_liftFiber_iff.mp hr₂).1
            have h := congrArg (div2PowP 3 2 1) heq
            rwa [div2PowP_mul2PowP hp hp_odd h1, div2PowP_mul2PowP hp hp_odd h2] at h)]
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1; unfold mul2PowP
          rw [pow_succ, pow_one, mul_assoc, ← Nat.mul_mod_mod (2 ^ i) (2 * r) (3 ^ 2)]
        rw [hstep f₁, hstep f₂]; exact ih _ (mul2PowP_mem hp hp_odd le_rfl hs)
  unfold klCycleSum; rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 1
  have himg := liftFiber_eq_image hp (B := 1) le_rfl hu
  have hinj : Set.InjOn (fun j => u + j * 3) (Finset.range 3) := fun _ _ _ _ heq => by
    dsimp only at heq; omega
  simpa [himg, pow_one, Finset.sum_image hinj] using hmul_iter i u hu

/-- **Theorem 5a (`statSeedModP_three_eq_p3StatSeed`):**
Exact identity `statSeedModP 3 c α u = p3StatSeed c α u` for all `3 ∤ c`, `α > 0`, `u ∈ {1, 2}`. -/
theorem statSeedModP_three_eq_p3StatSeed {c : ℤ} {α : ℝ} {u : ℕ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hα : 0 < α) (hu : u ∈ coprimeModP 3 1) :
    statSeedModP 3 c α u = p3StatSeed c α u := by
  have hstat := concrete_p3_stationary_martingale_conservation hc hα 0 u (by simpa using hu)
  simp only [klLiftIter, pow_zero, div_one] at hstat
  have hsum : ∑ r₀ ∈ coprimeModP 3 1, p3StatSeed c α r₀ = ∑ r₀ ∈ coprimeModP 3 1, (1 : ℝ) := by
    have hcop1 : coprimeModP 3 1 = {1, 2} := by decide
    rw [hcop1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    have hc_mod : c % 3 = 1 ∨ c % 3 = 2 := by omega
    have h2a : (0 : ℝ) < (2 : ℝ) ^ α + 1 := by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α]
    unfold p3StatSeed; rcases hc_mod with hc1 | hc1 <;> simp [hc1] <;> field_simp [h2a.ne'] <;> ring
  have hfib := level1_fiber_sum_klCycleSum_three_eq (c := c) (α := α) hu hsum
  unfold statSeedModP normalizedSyracuseDensity klLiftIter
  rw [← hstat]
  simp_rw [← Finset.sum_div, pow_one, show 1 + 0 + 1 = 2 by rfl, show (3 : ℕ) ^ (1 + 0) = 3 by norm_num]
  simpa [klLiftIter] using congrArg (fun x => (1 / (3 : ℝ)) * (x / kirchhoffLamP 3 α)) hfib.symm

/-- **Theorem 5b (`statSyracuseDensity_three_one_eq_kirchhoffWeight`):**
Exact identity `statSyracuseDensity 3 c 1 M r = kirchhoffWeight c (1 + M) r` for all `3 ∤ c`. -/
theorem statSyracuseDensity_three_one_eq_kirchhoffWeight {c : ℤ} {M r : ℕ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hr : r ∈ coprimeModP 3 (1 + M)) :
    statSyracuseDensity 3 c 1 M r = kirchhoffWeight c (1 + M) r := by
  have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  unfold statSyracuseDensity
  rw [hlam1, one_pow, div_one]
  have hcongr : ∀ m : ℕ, ∀ y ∈ coprimeModP 3 (1 + m),
      klLiftIter 3 c 1 1 (statSeedModP 3 c 1) m y =
        klLiftIter 3 c 1 1 (p3StatSeed c 1) m y := by
    intro m; induction m with
    | zero => intro y hy; simpa [klLiftIter] using statSeedModP_three_eq_p3StatSeed hc one_pos hy
    | succ m ih =>
        intro y _
        change klCycleSum 3 c (1 + m + 1) 1 (klLiftIter 3 c 1 1 (statSeedModP 3 c 1) m) y =
          klCycleSum 3 c (1 + m + 1) 1 (klLiftIter 3 c 1 1 (p3StatSeed c 1) m) y
        exact klCycleSum_congr_on (fun u hu => ih u (by simpa [show 1 + m + 1 - 1 = 1 + m by omega] using hu)) y
  rw [hcongr M r hr, klLiftIter_three_one_p3StatSeed_eq_kirchhoffWeight hc M r hr]

/-- **Theorem 5c (`statSyracuseDensity_three_one_l2_lp_orlicz_bounds`):**
Transfers `#624`'s polynomial `L²`, uniform `L^p` (`1 < p < 2`), uniform Orlicz `L log L`,
and uniform `KL` bounds unconditionally onto `statSyracuseDensity 3 c 1 M`. -/
theorem statSyracuseDensity_three_one_l2_lp_orlicz_bounds :
    (∃ C_L2 : ℝ, 0 < C_L2 ∧ ∀ {c : ℤ} {M : ℕ}, ¬ ((3 : ℤ) ∣ c) →
      (∑ r ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M r) ^ 2) /
          ((coprimeModP 3 (1 + M)).card : ℝ) ≤ C_L2 * ((M + 2 : ℕ) : ℝ) ^ 5) ∧
    (∀ {q : ℝ}, 1 < q → q < 2 →
      ∃ C_q : ℝ, 0 < C_q ∧ ∀ {c : ℤ} {M : ℕ}, ¬ ((3 : ℤ) ∣ c) →
        (∑ r ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M r) ^ q) /
            ((coprimeModP 3 (1 + M)).card : ℝ) ≤ C_q) ∧
    (∃ C_KL : ℝ, 0 < C_KL ∧ ∀ {c : ℤ} {M : ℕ}, ¬ ((3 : ℤ) ∣ c) →
      statHaarKL 3 c 1 M ≤ C_KL) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C_L2, hC, hbd⟩ := kirchhoffWeight_all_c_l2_poly_bound
    refine ⟨C_L2, hC, fun {c} {M} hc => ?_⟩
    have h := hbd (c := c) (r := 1 + M) (by omega) (by omega)
    have heq : (∑ r ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M r) ^ 2) /
          ((coprimeModP 3 (1 + M)).card : ℝ) =
        coprimeMean (1 + M) (fun y => (kirchhoffWeight c (1 + M) y) ^ 2) := by
      unfold coprimeMean
      congr 1; exact Finset.sum_congr rfl fun r hr => by
        rw [statSyracuseDensity_three_one_eq_kirchhoffWeight hc hr]
    rw [heq]; simpa [show 1 + M + 1 = M + 2 by omega] using h
  · intro q hq1 hq2
    obtain ⟨C_q, hC, hbd⟩ := kirchhoffWeight_all_c_lp_uniform_bound hq1 hq2
    refine ⟨C_q, hC, fun {c} {M} hc => ?_⟩
    have h := hbd (c := c) (r := 1 + M) (by omega) (by omega)
    have heq : (∑ r ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M r) ^ q) /
          ((coprimeModP 3 (1 + M)).card : ℝ) =
        coprimeMean (1 + M) (fun y => (kirchhoffWeight c (1 + M) y) ^ q) := by
      unfold coprimeMean
      congr 1; exact Finset.sum_congr rfl fun r hr => by
        rw [statSyracuseDensity_three_one_eq_kirchhoffWeight hc hr]
    rwa [heq]
  · obtain ⟨C_orl, hC, hbd⟩ := kirchhoffWeight_all_c_orlicz_llogl_uniform_bound
    refine ⟨C_orl, hC, fun {c} {M} hc => ?_⟩
    have h := hbd (c := c) (r := 1 + M) (by omega) (by omega)
    refine le_trans ?_ h
    unfold statHaarKL coprimeMean
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r hr => ?_) (by positivity)
    rw [statSyracuseDensity_three_one_eq_kirchhoffWeight hc hr]
    have hnn : 0 ≤ kirchhoffWeight c (1 + M) r := by
      rw [← statSyracuseDensity_three_one_eq_kirchhoffWeight hc hr]
      exact statSyracuseDensity_nonneg_on (by decide) one_pos hr
    by_cases hz : kirchhoffWeight c (1 + M) r = 0
    · rw [hz]; simp
    · have hpos : 0 < kirchhoffWeight c (1 + M) r := lt_of_le_of_ne hnn (Ne.symm hz)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (le_max_left _ _)) hnn

/-! ## 2. Theorem 6: Unconditional `p = 3, α = 1` `fiberMin → 1` Convergence -/

lemma statSyracuseDensity_three_one_pos {c : ℤ} {M r : ℕ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hr : r ∈ coprimeModP 3 (1 + M)) :
    0 < statSyracuseDensity 3 c 1 M r := by
  rw [statSyracuseDensity_three_one_eq_kirchhoffWeight hc hr]
  have h3 : r % 3 ≠ 0 := (coprimeModP_mem_iff.mp hr).2
  have hcop : Nat.Coprime c.natAbs (3 ^ (1 + M)) :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3) |>.mpr
      fun hd => hc (Int.natCast_dvd.mpr hd)).symm.pow_right (1 + M)
  have hbez : (1 : ℤ) = (c.natAbs : ℤ) * Nat.gcdA c.natAbs (3 ^ (1 + M)) +
      ((3 ^ (1 + M) : ℕ) : ℤ) * Nat.gcdB c.natAbs (3 ^ (1 + M)) := by
    have h := Nat.gcd_eq_gcd_ab c.natAbs (3 ^ (1 + M))
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  let cinv : ℤ := if 0 ≤ c then Nat.gcdA c.natAbs (3 ^ (1 + M)) else -Nat.gcdA c.natAbs (3 ^ (1 + M))
  have hc_cinv : c * cinv ≡ 1 [ZMOD (3 : ℤ) ^ (1 + M)] := by
    refine Int.modEq_iff_dvd.mpr ?_
    refine ⟨Nat.gcdB c.natAbs (3 ^ (1 + M)), ?_⟩
    by_cases h0 : 0 ≤ c
    · have hab : |c| = c := abs_of_nonneg h0
      simp only [cinv, ite_eq_left h0]; push_cast at hbez; rw [hab] at hbez
      linear_combination hbez
    · have hab : |c| = -c := abs_of_neg (lt_of_not_ge h0)
      simp only [cinv, ite_eq_right h0]; push_cast at hbez; rw [hab] at hbez
      linear_combination hbez
  let y : ℕ := ((cinv * (r : ℤ)) % (3 : ℤ) ^ (1 + M)).toNat
  have hmul : mulModThreePow c (1 + M) y = r := by
    have hpos : (0 : ℤ) < (3 : ℤ) ^ (1 + M) := pow_pos (by norm_num) _
    have hyz : (y : ℤ) = (cinv * (r : ℤ)) % (3 : ℤ) ^ (1 + M) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
    have h1 : (c * (y : ℤ)) % (3 : ℤ) ^ (1 + M) = (r : ℤ) := by
      have hm_y : (y : ℤ) ≡ cinv * (r : ℤ) [ZMOD (3 : ℤ) ^ (1 + M)] := by
        rw [hyz]; exact Int.mod_modEq _ _
      have hm1 : c * (y : ℤ) ≡ c * (cinv * (r : ℤ)) [ZMOD (3 : ℤ) ^ (1 + M)] := hm_y.mul_left c
      have hm2 : c * (cinv * (r : ℤ)) ≡ (r : ℤ) [ZMOD (3 : ℤ) ^ (1 + M)] := by
        simpa [mul_assoc, one_mul] using hc_cinv.mul_right (r : ℤ)
      have heq := hm1.trans hm2
      change (c * (y : ℤ)) % (3 : ℤ) ^ (1 + M) = (r : ℤ) % (3 : ℤ) ^ (1 + M) at heq
      rwa [Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast (coprimeModP_mem_iff.mp hr).1)] at heq
    unfold mulModThreePow intModThreePow
    rw [h1, Int.toNat_natCast]
  have hconj := kirchhoffWeight_odd_c_conjugacy (c := c) (r := 1 + M) (by omega) (by omega) y
  rw [hmul, kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec (1 + M) (by omega) y] at hconj
  have hy3 : y % 3 ≠ 0 := by
    intro h0
    have hpos : (0 : ℤ) < (3 : ℤ) ^ (1 + M) := pow_pos (by norm_num) _
    have h1 : (c * (y : ℤ)) % (3 : ℤ) ^ (1 + M) = (r : ℤ) := by
      have hm : (mulModThreePow c (1 + M) y : ℤ) = (r : ℤ) := congrArg Nat.cast hmul
      unfold mulModThreePow intModThreePow at hm
      rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')] at hm
    have hd3 : (3 : ℤ) ∣ (3 : ℤ) ^ (1 + M) := dvd_pow_self 3 (by omega)
    have hr0 : (r : ℤ) % 3 = 0 := by
      rw [← h1, Int.emod_emod_of_dvd _ hd3]
      have hyz : (3 : ℤ) ∣ (y : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
      rcases hyz with ⟨t, ht⟩; rw [ht, show c * (3 * t) = 3 * (c * t) by ring, Int.mul_emod_right]
    exact h3 (by exact_mod_cast hr0)
  rw [hconj]
  exact mul_pos (by norm_num : (0 : ℝ) < 2 / 21)
    (lt_of_lt_of_le (by positivity : (0 : ℝ) < 7 * (5 / 21 : ℝ) ^ (1 + M - 1))
      (CollatzAnalytic.ModThreePowMartingaleTowerResolventBase.towerEigVec_pos (k := 1 + M) (r := y) (by omega) hy3).1)

/-- **Theorem 6a (`p3_alpha1_fiberMin_defect_summable_and_tendsto_zero`):**
At `p = 3, α = 1`, `E_π[(1 - fiberMin_B)²]` is summable, hence `E_π[fiberMin_B] → 1`. -/
theorem p3_alpha1_fiberMin_defect_summable_and_tendsto_zero {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) :
    let d : ℕ → ℝ := fun B =>
      statPiMean 3 c 1 B (fun u => (1 - fiberMinStatStepRatio 3 c 1 (B + 1) u) ^ 2)
    Summable d ∧
    Tendsto d atTop (nhds 0) ∧
    Tendsto (fun B : ℕ => statPiMean 3 c 1 B (fiberMinStatStepRatio 3 c 1 (B + 1)))
      atTop (nhds 1) := by
  intro d
  obtain ⟨C_KL, _, hKL_bd⟩ := statSyracuseDensity_three_one_l2_lp_orlicz_bounds.2.2
  have hp : Nat.Prime 3 := by decide
  have hp_odd : (3 : ℕ) % 2 = 1 := by decide
  have hd_nn : ∀ B : ℕ, 0 ≤ d B := fun B => by
    have h := (stat_kl_increment_ge_fiberMin_sq (p := 3) (B := B + 1) (c := c) (α := 1)
      hp hp_odd hc (by omega) one_pos).1
    dsimp only [d]; simp only [Nat.add_sub_cancel] at h; linarith
  have hpart : ∀ N : ℕ, ∑ B ∈ Finset.range N, d B ≤ 6 * C_KL := fun N => by
    have htel : ∑ B ∈ Finset.range N, (statHaarKL 3 c 1 (B + 1) - statHaarKL 3 c 1 B) =
        statHaarKL 3 c 1 N - statHaarKL 3 c 1 0 := Finset.sum_range_sub (fun B => statHaarKL 3 c 1 B) N
    have hstep : ∀ B : ℕ, (1 / 6 : ℝ) * d B ≤ statHaarKL 3 c 1 (B + 1) - statHaarKL 3 c 1 B := fun B => by
      have h := (stat_kl_increment_ge_fiberMin_sq (p := 3) (B := B + 1) (c := c) (α := 1)
        hp hp_odd hc (by omega) one_pos).2
      dsimp only [d]; norm_num at h ⊢; exact h
    have hsum := Finset.sum_le_sum (s := Finset.range N) fun B _ => hstep B
    rw [← Finset.mul_sum, htel] at hsum
    have h0 := statHaarKL_nonneg (p := 3) (M := 0) (c := c) (α := 1) hp hp_odd hc one_pos
    linarith [hKL_bd (M := N) hc, h0, hsum]
  have hsumm : Summable d := summable_of_sum_range_le hd_nn hpart
  have ht0 : Tendsto d atTop (nhds 0) := hsumm.tendsto_atTop_zero
  have ht1 : Tendsto (fun B : ℕ => statPiMean 3 c 1 B (fiberMinStatStepRatio 3 c 1 (B + 1)))
      atTop (nhds 1) := by
    have hbounds : ∀ B : ℕ,
        0 ≤ 1 - statPiMean 3 c 1 B (fiberMinStatStepRatio 3 c 1 (B + 1)) ∧
        (1 - statPiMean 3 c 1 B (fiberMinStatStepRatio 3 c 1 (B + 1))) ^ 2 ≤ d B := fun B => by
      have havg := statSyracuseDensity_avg_eq_one hp hp_odd hc one_pos (M := B)
      have hcpos : (0 : ℝ) < ((coprimeModP 3 (1 + B)).card : ℝ) := by
        exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
      have hsum1 : ∑ u ∈ coprimeModP 3 (1 + B), statSyracuseDensity 3 c 1 B u =
          ((coprimeModP 3 (1 + B)).card : ℝ) := havg
      have hdiff_eq : 1 - statPiMean 3 c 1 B (fiberMinStatStepRatio 3 c 1 (B + 1)) =
          statPiMean 3 c 1 B (fun u => 1 - fiberMinStatStepRatio 3 c 1 (B + 1) u) := by
        unfold statPiMean
        rw [show ∑ u ∈ coprimeModP 3 (1 + B), statSyracuseDensity 3 c 1 B u *
              (1 - fiberMinStatStepRatio 3 c 1 (B + 1) u) =
            (∑ u ∈ coprimeModP 3 (1 + B), statSyracuseDensity 3 c 1 B u) -
              ∑ u ∈ coprimeModP 3 (1 + B),
                statSyracuseDensity 3 c 1 B u * fiberMinStatStepRatio 3 c 1 (B + 1) u by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u _ => by ring,
          hsum1, sub_div, div_self hcpos.ne']
      rw [hdiff_eq]
      constructor
      · unfold statPiMean
        refine div_nonneg (Finset.sum_nonneg fun u hu => mul_nonneg (statSyracuseDensity_nonneg_on hp one_pos hu) ?_) hcpos.le
        have hpos_u := statSyracuseDensity_three_one_pos hc hu
        linarith [fiberMinStatStepRatio_le_one (p := 3) (B := B + 1) (u := u) hp hp_odd hc (by omega) one_pos
          (by simpa [add_comm] using hu) (by simpa using hpos_u)]
      · unfold statPiMean d
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (coprimeModP 3 (1 + B))
          (fun u => Real.sqrt (statSyracuseDensity 3 c 1 B u))
          (fun u => Real.sqrt (statSyracuseDensity 3 c 1 B u) * (1 - fiberMinStatStepRatio 3 c 1 (B + 1) u))
        have hl : ∑ u ∈ coprimeModP 3 (1 + B), Real.sqrt (statSyracuseDensity 3 c 1 B u) *
            (Real.sqrt (statSyracuseDensity 3 c 1 B u) * (1 - fiberMinStatStepRatio 3 c 1 (B + 1) u)) =
            ∑ u ∈ coprimeModP 3 (1 + B), statSyracuseDensity 3 c 1 B u * (1 - fiberMinStatStepRatio 3 c 1 (B + 1) u) :=
          Finset.sum_congr rfl fun u hu => by
            rw [← mul_assoc, Real.mul_self_sqrt (statSyracuseDensity_nonneg_on hp one_pos hu)]
        have hr1 : ∑ u ∈ coprimeModP 3 (1 + B), (Real.sqrt (statSyracuseDensity 3 c 1 B u)) ^ 2 =
            ((coprimeModP 3 (1 + B)).card : ℝ) := by
          rw [Finset.sum_congr rfl fun u hu => Real.sq_sqrt (statSyracuseDensity_nonneg_on hp one_pos hu), hsum1]
        have hr2 : ∑ u ∈ coprimeModP 3 (1 + B),
            (Real.sqrt (statSyracuseDensity 3 c 1 B u) * (1 - fiberMinStatStepRatio 3 c 1 (B + 1) u)) ^ 2 =
            ∑ u ∈ coprimeModP 3 (1 + B),
              statSyracuseDensity 3 c 1 B u * (1 - fiberMinStatStepRatio 3 c 1 (B + 1) u) ^ 2 :=
          Finset.sum_congr rfl fun u hu => by
            rw [mul_pow, Real.sq_sqrt (statSyracuseDensity_nonneg_on hp one_pos hu)]
        rw [hl, hr1, hr2] at hcs
        dsimp only [d, statPiMean]
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hcpos) hcpos]
        nlinarith [hcs, hcpos]
    have hsqrt_t0 : Tendsto (fun B => Real.sqrt (d B)) atTop (nhds 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp ht0
      rwa [Real.sqrt_zero] at h
    have hdiff_t0 : Tendsto (fun B => 1 - statPiMean 3 c 1 B (fiberMinStatStepRatio 3 c 1 (B + 1))) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_t0
        (fun B => (hbounds B).1)
        (fun B => by
          have := Real.le_sqrt_of_sq_le (hbounds B).2
          exact this)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff_t0
  exact ⟨hsumm, ht0, ht1⟩

/-- **Theorem 6b (`p3_alpha1_max_fiberMin_tendsto_one`):**
At `p = 3, α = 1`, `max_u fiberMinStatStepRatio 3 c 1 (B + 1) u → 1` unconditionally. -/
theorem p3_alpha1_max_fiberMin_tendsto_one {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) :
    Tendsto (fun B : ℕ =>
      (coprimeModP 3 (B + 1)).sup' (coprimeModP_nonempty (by decide) (by omega))
        (fiberMinStatStepRatio 3 c 1 (B + 1))) atTop (nhds 1) := by
  have hp : Nat.Prime 3 := by decide
  have hp_odd : (3 : ℕ) % 2 = 1 := by decide
  have ht1 := (p3_alpha1_fiberMin_defect_summable_and_tendsto_zero hc).2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht1 tendsto_const_nhds ?_ ?_
  · intro B
    have havg := statSyracuseDensity_avg_eq_one hp hp_odd hc one_pos (M := B)
    have hcpos : (0 : ℝ) < ((coprimeModP 3 (1 + B)).card : ℝ) := by
      exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
    have hsum1 : ∑ u ∈ coprimeModP 3 (1 + B), statSyracuseDensity 3 c 1 B u =
        ((coprimeModP 3 (1 + B)).card : ℝ) := havg
    have hsum_le : ∑ u ∈ coprimeModP 3 (1 + B), statSyracuseDensity 3 c 1 B u *
          fiberMinStatStepRatio 3 c 1 (B + 1) u ≤
        (coprimeModP 3 (B + 1)).sup' (coprimeModP_nonempty hp (by omega))
          (fiberMinStatStepRatio 3 c 1 (B + 1)) *
        ∑ u ∈ coprimeModP 3 (1 + B), statSyracuseDensity 3 c 1 B u := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hu' : u ∈ coprimeModP 3 (B + 1) := by rwa [show 1 + B = B + 1 by omega] at hu
      have hle := Finset.le_sup' (fiberMinStatStepRatio 3 c 1 (B + 1)) hu'
      rw [mul_comm _ (statSyracuseDensity 3 c 1 B u)]
      exact mul_le_mul_of_nonneg_left hle (statSyracuseDensity_nonneg_on hp one_pos hu)
    unfold statPiMean
    rw [div_le_iff₀ hcpos]
    rwa [hsum1] at hsum_le
  · intro B
    have hsup_le1 : (coprimeModP 3 (B + 1)).sup' (coprimeModP_nonempty hp (by omega))
        (fiberMinStatStepRatio 3 c 1 (B + 1)) ≤ 1 :=
      Finset.sup'_le _ _ fun u hu => fiberMinStatStepRatio_le_one hp hp_odd hc (by omega) one_pos hu
        (statSyracuseDensity_three_one_pos hc (by rwa [show 1 + (B + 1 - 1) = B + 1 by omega]))
    exact hsup_le1

/-- **Theorem 6c (`p3_alpha1_haar_positive_fraction_near_one`):**
Using uniform `L^{3/2}` boundedness and Hölder (`p = 3/2, q = 3`), a uniform Haar-positive
fraction of residues satisfies `fiberMinStatStepRatio 3 c 1 (B + 1) u > 1 - ε` eventually. -/
theorem p3_alpha1_haar_positive_fraction_near_one :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ B : ℕ in atTop,
        c₀ ≤ (((coprimeModP 3 (B + 1)).filter
          (fun u => 1 - ε < fiberMinStatStepRatio 3 c 1 (B + 1) u)).card : ℝ) /
          ((coprimeModP 3 (B + 1)).card : ℝ) := by
  obtain ⟨C32, hC32_pos, hlp⟩ :=
    statSyracuseDensity_three_one_l2_lp_orlicz_bounds.2.1 (q := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨1 / (8 * C32 ^ 2), by positivity, fun {c} hc ε hε => ?_⟩
  have hp : Nat.Prime 3 := by decide
  have hp_odd : (3 : ℕ) % 2 = 1 := by decide
  have ht0 := (p3_alpha1_fiberMin_defect_summable_and_tendsto_zero hc).2.1
  filter_upwards [(tendsto_order.mp ht0).2 (ε ^ 2 / 2) (by positivity)] with B hB
  set S := coprimeModP 3 (B + 1)
  set G := S.filter (fun u => 1 - ε < fiberMinStatStepRatio 3 c 1 (B + 1) u)
  set Bad := S.filter (fun u => ¬ (1 - ε < fiberMinStatStepRatio 3 c 1 (B + 1) u))
  have hcpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
  have hsum1 : ∑ u ∈ S, statSyracuseDensity 3 c 1 B u = (S.card : ℝ) := by
    have havg := statSyracuseDensity_avg_eq_one hp hp_odd hc one_pos (M := B)
    rwa [show 1 + B = B + 1 by omega] at havg
  have hbad_le : (∑ u ∈ Bad, statSyracuseDensity 3 c 1 B u) / (S.card : ℝ) ≤ (1 / 2 : ℝ) := by
    have hmk : ε ^ 2 * ∑ u ∈ Bad, statSyracuseDensity 3 c 1 B u ≤
        ∑ u ∈ S, statSyracuseDensity 3 c 1 B u * (1 - fiberMinStatStepRatio 3 c 1 (B + 1) u) ^ 2 := by
      calc ε ^ 2 * ∑ u ∈ Bad, statSyracuseDensity 3 c 1 B u
          = ∑ u ∈ Bad, statSyracuseDensity 3 c 1 B u * ε ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ u ∈ Bad, statSyracuseDensity 3 c 1 B u * (1 - fiberMinStatStepRatio 3 c 1 (B + 1) u) ^ 2 :=
            Finset.sum_le_sum fun u hu => by
              have hlt : ε ≤ 1 - fiberMinStatStepRatio 3 c 1 (B + 1) u := by
                have := (Finset.mem_filter.mp hu).2; linarith
              exact mul_le_mul_of_nonneg_left (by nlinarith)
                (statSyracuseDensity_nonneg_on hp one_pos (by simpa [add_comm] using (Finset.mem_filter.mp hu).1))
        _ ≤ ∑ u ∈ S, statSyracuseDensity 3 c 1 B u * (1 - fiberMinStatStepRatio 3 c 1 (B + 1) u) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun u hu _ =>
              mul_nonneg (statSyracuseDensity_nonneg_on hp one_pos (by simpa [add_comm] using hu)) (sq_nonneg _)
    have hdiv := div_le_div_of_nonneg_right hmk hcpos.le
    rw [mul_div_assoc] at hdiv
    have hdt : (∑ u ∈ S, statSyracuseDensity 3 c 1 B u * (1 - fiberMinStatStepRatio 3 c 1 (B + 1) u) ^ 2) / (S.card : ℝ) < ε ^ 2 / 2 := by
      simpa [statPiMean, S, add_comm] using hB
    nlinarith [hdiv, hdt, sq_pos_of_pos hε]
  have hgood_ge : (1 / 2 : ℝ) ≤ (∑ u ∈ G, statSyracuseDensity 3 c 1 B u) / (S.card : ℝ) := by
    have hpart := Finset.sum_filter_add_sum_filter_not S (fun u => 1 - ε < fiberMinStatStepRatio 3 c 1 (B + 1) u)
      (statSyracuseDensity 3 c 1 B)
    have : (∑ u ∈ G, statSyracuseDensity 3 c 1 B u) / (S.card : ℝ) +
        (∑ u ∈ Bad, statSyracuseDensity 3 c 1 B u) / (S.card : ℝ) = 1 := by
      rw [← add_div, hpart, hsum1, div_self hcpos.ne']
    linarith
  have hhol := Real.inner_le_Lp_mul_Lq S (statSyracuseDensity 3 c 1 B) (fun u => if u ∈ G then (1 : ℝ) else 0)
    (by constructor <;> norm_num : Real.HolderConjugate (3 / 2 : ℝ) 3)
  have hsumG : ∑ u ∈ S, statSyracuseDensity 3 c 1 B u * (if u ∈ G then (1 : ℝ) else 0) =
      ∑ u ∈ G, statSyracuseDensity 3 c 1 B u := by
    have hrew : ∑ u ∈ S, statSyracuseDensity 3 c 1 B u * (if u ∈ G then (1 : ℝ) else 0) =
        ∑ u ∈ S, if u ∈ G then statSyracuseDensity 3 c 1 B u else 0 :=
      Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [hrew, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ S)]
  have hsumG' : ∑ u ∈ S, |(if u ∈ G then (1 : ℝ) else 0)| ^ (3 : ℝ) = (G.card : ℝ) := by
    have h1 : ∀ u ∈ S, |(if u ∈ G then (1 : ℝ) else 0)| ^ (3 : ℝ) = if u ∈ G then (1 : ℝ) else 0 := fun u _ => by
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ S),
        Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsumH : ∑ u ∈ S, |statSyracuseDensity 3 c 1 B u| ^ (3 / 2 : ℝ) ≤ C32 * (S.card : ℝ) := by
    have h1 := hlp (c := c) (M := B) hc
    rw [show 1 + B = B + 1 by omega] at h1
    rw [Finset.sum_congr rfl fun u hu => by rw [abs_of_nonneg (statSyracuseDensity_nonneg_on hp one_pos (by simpa [add_comm] using hu))]]
    exact (div_le_iff₀ hcpos).mp h1
  rw [hsumG, hsumG'] at hhol
  have hpow3 : (∑ u ∈ G, statSyracuseDensity 3 c 1 B u) ^ 3 ≤
      (∑ u ∈ S, |statSyracuseDensity 3 c 1 B u| ^ (3 / 2 : ℝ)) ^ 2 * (G.card : ℝ) := by
    have hlhs_nn : 0 ≤ ∑ u ∈ G, statSyracuseDensity 3 c 1 B u :=
      Finset.sum_nonneg fun u hu => statSyracuseDensity_nonneg_on hp one_pos (by simpa [add_comm] using (Finset.mem_filter.mp hu).1)
    have h3 := pow_le_pow_left₀ hlhs_nn hhol 3
    have h1_nn : 0 ≤ ∑ u ∈ S, |statSyracuseDensity 3 c 1 B u| ^ (3 / 2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    have hA : ((∑ u ∈ S, |statSyracuseDensity 3 c 1 B u| ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ))) ^ 3 =
        (∑ u ∈ S, |statSyracuseDensity 3 c 1 B u| ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul h1_nn,
          show (1 / (3 / 2 : ℝ)) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hB' : ((G.card : ℝ) ^ (1 / (3 : ℝ))) ^ 3 = (G.card : ℝ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg _),
          show (1 / (3 : ℝ)) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
    rw [mul_pow, hA, hB'] at h3
    exact h3
  have hcomb : ((1 / 2 : ℝ) * (S.card : ℝ)) ^ 3 ≤ (C32 * (S.card : ℝ)) ^ 2 * (G.card : ℝ) :=
    (pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hcpos).mp hgood_ge) 3).trans
      (hpow3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hsumH 2) (Nat.cast_nonneg _)))
  rw [div_le_div_iff₀ (by positivity) hcpos] at *
  have hsc3 : 0 < (S.card : ℝ) ^ 2 := sq_pos_of_pos hcpos
  nlinarith [hcomb, hsc3, sq_pos_of_pos hC32_pos]

/-! ## 3. Theorem 7: Complete Sub-Quadratic `L^{9/5}` & `L²`-Increment Prime Dichotomy -/

/-- **Theorem 7 (`p3_vs_pge5_alpha1_subquadratic_l95_and_increment_dichotomy`):**
Complete unconditional `p = 3` vs. `∀ p ≥ 5` Foil-2 dichotomy at `α = 1` in both `L^{9/5}`
(uniformly bounded vs. Kakutani geometric blow-up `p^{4/5} / 2^{9/5} > 1`) and `L²` martingale
increments (polynomial `L²` vs. geometric blow-up `7p / 27 > 1`). -/
theorem p3_vs_pge5_alpha1_subquadratic_l95_and_increment_dichotomy :
    ((∃ C_95 : ℝ, 0 < C_95 ∧ ∀ {c : ℤ} {M : ℕ}, ¬ ((3 : ℤ) ∣ c) →
        (∑ r ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M r) ^ (9 / 5 : ℝ)) /
            ((coprimeModP 3 (1 + M)).card : ℝ) ≤ C_95) ∧
     (∃ C_L2 : ℝ, 0 < C_L2 ∧ ∀ {c : ℤ} {M : ℕ}, ¬ ((3 : ℤ) ∣ c) →
        (∑ r ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M r) ^ 2) /
            ((coprimeModP 3 (1 + M)).card : ℝ) ≤ C_L2 * ((M + 2 : ℕ) : ℝ) ^ 5)) ∧
    (∀ {p : ℕ} {c : ℤ}, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) →
      (1 < (p : ℝ) ^ (4 / 5 : ℝ) / (2 : ℝ) ^ (9 / 5 : ℝ)) ∧
      (∀ M : ℕ, ((1 : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) ^ (4 / 5 : ℝ) / (2 : ℝ) ^ (9 / 5 : ℝ)) ^ M ≤
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c 1 M r) ^ (9 / 5 : ℝ)) /
          ((coprimeModP p (1 + M)).card : ℝ)) ∧
      Tendsto (fun M : ℕ =>
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c 1 M r) ^ (9 / 5 : ℝ)) /
          ((coprimeModP p (1 + M)).card : ℝ)) atTop atTop ∧
      (∀ M : ℕ, (((p : ℝ) - 3) / 3) * ((7 * (p : ℝ)) / 27) ^ M ≤
        (∑ r ∈ coprimeModP p (M + 2), (statMartingaleDiff p c 1 M r) ^ 2) /
          ((coprimeModP p (M + 2)).card : ℝ)) ∧
      Tendsto (fun M : ℕ =>
        (∑ r ∈ coprimeModP p (M + 2), (statMartingaleDiff p c 1 M r) ^ 2) /
          ((coprimeModP p (M + 2)).card : ℝ)) atTop atTop) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨C, hC, hbd⟩ := statSyracuseDensity_three_one_l2_lp_orlicz_bounds.2.1 (q := 9 / 5) (by norm_num) (by norm_num)
    exact ⟨C, hC, hbd⟩
  · exact statSyracuseDensity_three_one_l2_lp_orlicz_bounds.1
  · intro p c hp hp5 hc
    have hp_odd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h2 | ho <;> [omega; exact ho]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hbase_gt1 : 1 < (p : ℝ) ^ (4 / 5 : ℝ) / (2 : ℝ) ^ (9 / 5 : ℝ) := by
      have h5 : ((2 : ℝ) ^ (9 / 5 : ℝ)) ^ 5 < ((p : ℝ) ^ (4 / 5 : ℝ)) ^ 5 := by
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast _ 5, ← Real.rpow_mul hp_pos.le,
            show (9 / 5 : ℝ) * (5 : ℕ) = (9 : ℕ) by norm_num,
            show (4 / 5 : ℝ) * (5 : ℕ) = (4 : ℕ) by norm_num,
            Real.rpow_natCast, Real.rpow_natCast]
        have : (5 : ℝ) ^ 4 ≤ (p : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hp5R 4
        linarith
      have hlt : (2 : ℝ) ^ (9 / 5 : ℝ) < (p : ℝ) ^ (4 / 5 : ℝ) := by
        by_contra hge; push Not at hge
        linarith [pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _) hge 5]
      exact (one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)).mpr hlt
    have hl95_lb : ∀ M : ℕ, ((1 : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) ^ (4 / 5 : ℝ) / (2 : ℝ) ^ (9 / 5 : ℝ)) ^ M ≤
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c 1 M r) ^ (9 / 5 : ℝ)) /
          ((coprimeModP p (1 + M)).card : ℝ) := fun M => by
      have hcor := normalizedSyracuseDensity_kakutaniCorner_ge (p := p) (c := c) (α := 1) hp hp_odd hc one_pos M
      have hbase_cor : (p : ℝ) * (1 - (2 : ℝ) ^ (-(1 : ℝ))) = (p : ℝ) / 2 := by
        rw [Real.rpow_neg_one]; ring
      rw [hbase_cor] at hcor
      have hmem := kakutaniCornerModP_mem (p := p) (c := c) (k := 1 + M) hp hp_odd hc (by omega)
      have hsingle := Finset.single_le_sum (f := fun r => (normalizedSyracuseDensity p c 1 M r) ^ (9 / 5 : ℝ))
        (fun r hr => Real.rpow_nonneg (normalizedSyracuseDensity_nonneg_on (c := c) (α := 1) hp one_pos hr) _) hmem
      have hcard : ((coprimeModP p (1 + M)).card : ℝ) = ((p : ℝ) - 1) * (p : ℝ) ^ M := by
        clear hcor hmem hsingle
        induction M with
        | zero =>
            simp only [add_zero, pow_zero, mul_one]
            have h1 : coprimeModP p 1 = (Finset.range p).erase 0 := by
              ext x; simp only [coprimeModP_mem_iff, pow_one, Finset.mem_erase, Finset.mem_range]
              constructor
              · rintro ⟨hx, hm⟩; exact ⟨fun h0 => hm (by simp [h0]), hx⟩
              · rintro ⟨h0, hx⟩; exact ⟨hx, by rw [Nat.mod_eq_of_lt hx]; exact h0⟩
            rw [h1, Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range,
                Nat.cast_sub hp.one_le, Nat.cast_one]
        | succ M ihm =>
            rw [show 1 + (M + 1) = (1 + M) + 1 by omega, coprimeModP_card_succ_eq hp (by omega), ihm, pow_succ]; ring
      rw [show M + 1 = 1 + M by omega] at hcor
      have hdiv := div_le_div_of_nonneg_right
        ((Real.rpow_le_rpow (by positivity) hcor (by norm_num : (0 : ℝ) ≤ 9 / 5)).trans hsingle)
        (by positivity : (0 : ℝ) ≤ ((coprimeModP p (1 + M)).card : ℝ))
      refine le_trans ?_ hdiv
      rw [hcard, Real.rpow_def_of_pos (pow_pos (by positivity) M), Real.log_pow,
          show ((M : ℝ) * Real.log ((p : ℝ) / 2)) * (9 / 5 : ℝ) =
              (M : ℝ) * (Real.log ((p : ℝ) / 2) * (9 / 5 : ℝ)) by ring,
          Real.exp_nat_mul, ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (p : ℝ) / 2),
          Real.div_rpow hp_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_pow, div_pow]
      have heq_p : ((p : ℝ) ^ (9 / 5 : ℝ)) ^ M / (p : ℝ) ^ M = ((p : ℝ) ^ (4 / 5 : ℝ)) ^ M := by
        rw [← div_pow]; congr 1
        rw [div_eq_iff hp_pos.ne', ← Real.rpow_add_one hp_pos.ne',
            show (4 / 5 : ℝ) + 1 = 9 / 5 by norm_num]
      have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hne2 : (p : ℝ) ^ M ≠ 0 := pow_ne_zero M hp_pos.ne'
      have hne3 : ((2 : ℝ) ^ (9 / 5 : ℝ)) ^ M ≠ 0 := pow_ne_zero M (Real.rpow_pos_of_pos (by norm_num) _).ne'
      rw [← heq_p]; field_simp [hne1, hne2, hne3]; rfl
    have hl95_tend : Tendsto (fun M : ℕ =>
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c 1 M r) ^ (9 / 5 : ℝ)) /
          ((coprimeModP p (1 + M)).card : ℝ)) atTop atTop :=
      tendsto_atTop_mono hl95_lb (Filter.Tendsto.const_mul_atTop
        (div_pos one_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1)) (tendsto_pow_atTop_atTop_of_one_lt hbase_gt1))
    have hinc := statMartingaleDiff_pge5_l2_exp_lower (c := c) hp hp5 hc
    have h7_gt1 : 1 < (7 * (p : ℝ)) / 27 := by linarith
    have hinc_tend : Tendsto (fun M : ℕ =>
        (∑ r ∈ coprimeModP p (M + 2), (statMartingaleDiff p c 1 M r) ^ 2) /
          ((coprimeModP p (M + 2)).card : ℝ)) atTop atTop :=
      tendsto_atTop_mono hinc (Filter.Tendsto.const_mul_atTop
        (by linarith : 0 < ((p : ℝ) - 3) / 3) (tendsto_pow_atTop_atTop_of_one_lt h7_gt1))
    exact ⟨hbase_gt1, hl95_lb, hl95_tend, hinc, hinc_tend⟩

/-! ## 4. Principal Declaration `#663` -/

/-- **Principal Declaration `#663` (`krasikov_operator_l2_sandwich_and_doob_kl_convergence_core`):**
Bundles the square-root-free `L²` operator sandwich (`[3/5, 5/3]` for `p = 3` and signed
expansion `≥ 7p/27` for `p ≥ 5`), exact Doob `π`-measure-preservation and `L²(π)` contraction,
exact KL-to-`fiberMin` quadratic lower bound, unconditional `p = 3, α = 1` `fiberMin → 1` and
Haar-positive fraction convergence, and the complete `L^{9/5}` + `L²`-increment prime dichotomy
(`collatz_conjecture_closed = false`). -/
theorem krasikov_operator_l2_sandwich_and_doob_kl_convergence_core :
    (∀ {p k m : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ k → 1 ≤ m → 0 < α →
      (∀ j, 1 ≤ j → j < m → (2 ^ j) % p ≠ 1) →
      let g := fun r => klCycleSum p c k α f r / kirchhoffLamP p α
      let Ef := (∑ w ∈ coprimeModP p (k - 1), (f w) ^ 2) / ((coprimeModP p (k - 1)).card : ℝ)
      let Eg := (∑ r ∈ coprimeModP p k, (g r) ^ 2) / ((coprimeModP p k).card : ℝ)
      let cP := (p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1))
      let u := (2 : ℝ) ^ ((m : ℝ) * α)
      cP * ((u - 1) / (u + 1)) * Ef ≤ Eg ∧ Eg ≤ cP * ((u + 1) / (u - 1)) * Ef) ∧
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      statPiMean p c α B (doobStatMarkovOp p c B α f) = statPiMean p c α (B - 1) f ∧
      statPiMean p c α B (fun r => (doobStatMarkovOp p c B α f r) ^ 2) ≤
        statPiMean p c α (B - 1) (fun u => (f u) ^ 2)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      (1 / (2 * (p : ℝ))) *
          statPiMean p c α (B - 1) (fun u => (1 - fiberMinStatStepRatio p c α B u) ^ 2) ≤
        statHaarKL p c α B - statHaarKL p c α (B - 1)) ∧
    (∀ {c : ℤ} {M r : ℕ}, ¬ ((3 : ℤ) ∣ c) → r ∈ coprimeModP 3 (1 + M) →
      statSyracuseDensity 3 c 1 M r = kirchhoffWeight c (1 + M) r) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) →
      Tendsto (fun B : ℕ =>
        (coprimeModP 3 (B + 1)).sup' (coprimeModP_nonempty (by decide) (by omega))
          (fiberMinStatStepRatio 3 c 1 (B + 1))) atTop (nhds 1)) ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ B : ℕ in atTop,
        c₀ ≤ (((coprimeModP 3 (B + 1)).filter
          (fun u => 1 - ε < fiberMinStatStepRatio 3 c 1 (B + 1) u)).card : ℝ) /
          ((coprimeModP 3 (B + 1)).card : ℝ)) ∧
    (((∃ C_95 : ℝ, 0 < C_95 ∧ ∀ {c : ℤ} {M : ℕ}, ¬ ((3 : ℤ) ∣ c) →
        (∑ r ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M r) ^ (9 / 5 : ℝ)) /
            ((coprimeModP 3 (1 + M)).card : ℝ) ≤ C_95) ∧
      (∃ C_L2 : ℝ, 0 < C_L2 ∧ ∀ {c : ℤ} {M : ℕ}, ¬ ((3 : ℤ) ∣ c) →
        (∑ r ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M r) ^ 2) /
            ((coprimeModP 3 (1 + M)).card : ℝ) ≤ C_L2 * ((M + 2 : ℕ) : ℝ) ^ 5)) ∧
     (∀ {p : ℕ} {c : ℤ}, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) →
      (1 < (p : ℝ) ^ (4 / 5 : ℝ) / (2 : ℝ) ^ (9 / 5 : ℝ)) ∧
      (∀ M : ℕ, ((1 : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) ^ (4 / 5 : ℝ) / (2 : ℝ) ^ (9 / 5 : ℝ)) ^ M ≤
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c 1 M r) ^ (9 / 5 : ℝ)) /
          ((coprimeModP p (1 + M)).card : ℝ)) ∧
      Tendsto (fun M : ℕ =>
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c 1 M r) ^ (9 / 5 : ℝ)) /
          ((coprimeModP p (1 + M)).card : ℝ)) atTop atTop ∧
      (∀ M : ℕ, (((p : ℝ) - 3) / 3) * ((7 * (p : ℝ)) / 27) ^ M ≤
        (∑ r ∈ coprimeModP p (M + 2), (statMartingaleDiff p c 1 M r) ^ 2) /
          ((coprimeModP p (M + 2)).card : ℝ)) ∧
      Tendsto (fun M : ℕ =>
        (∑ r ∈ coprimeModP p (M + 2), (statMartingaleDiff p c 1 M r) ^ 2) /
          ((coprimeModP p (M + 2)).card : ℝ)) atTop atTop)) :=
  ⟨fun hp ho hc hk hm hα hord => klCycleSum_l2_operator_sandwich hp ho hc hk hm hα hord,
   fun hp ho hc hB hα => ⟨doobStatMarkovOp_pi_measure_preserving hp ho hc hB hα,
     doobStatMarkovOp_l2_contraction hp ho hc hB hα⟩,
   fun hp ho hc hB hα => (stat_kl_increment_ge_fiberMin_sq hp ho hc hB hα).2,
   fun hc hr => statSyracuseDensity_three_one_eq_kirchhoffWeight hc hr,
   fun hc => p3_alpha1_max_fiberMin_tendsto_one hc,
   p3_alpha1_haar_positive_fraction_near_one,
   p3_vs_pge5_alpha1_subquadratic_l95_and_increment_dichotomy⟩

end

end CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore

-- APAF Bioinformatics | KrasikovOperatorL2SandwichAndDoobKLConvergenceCore.lean | Approved | 2026-12-25
