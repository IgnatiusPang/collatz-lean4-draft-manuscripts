/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase

/-!
# Martingale Doob Quotient, Strict Sub-Unit Fiber Pinch & `L²` Prime Dichotomy (`#662` Core)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems across **all** odd primes `p ≥ 3`,
`p ∤ c`, `α > 0`, `B ≥ 2`, and `k ≥ 1` (zero `orderOf` hypothesis):

1. `statSyracuseDensity_l2_pythagoras`, `statSyracuseDensity_diff_lift_eq`,
   `normalizedSyracuseDensity_l2_lower_pow`, and `p3_vs_pge5_alpha1_l2_dichotomy`:
   exact martingale Pythagoras and unconditional `p = 3` vs. `p ≥ 5` Foil-2 `L²` dichotomy at `α = 1`.
2. `statSyracuseDensity_pos_of_bellman_eigenpair`, `stat_doob_h_transform_bellman_eq`,
   `bellmanStatQuotient_off_shell_mul2_eq`, `bellman_rho_between_stat_fiber_extrema_le_one`,
   and `bellman_rho_lt_one_of_nonconstant_stat_fibers`: exact martingale Doob `h`-transform
   Bellman equation and strict sub-unit fiber pinch.
3. `stat_step_ratio_sup_root_tendsto_fekete`: exact supremum-root Fekete convergence.
4. Principal declaration `#662`: `krasikov_bellman_martingale_quotient_and_l2_energy_core`.
-/

namespace CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMultiScaleTowerAndSpreadExponentCore
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase

/-! ## 1. Theorem 4: Martingale Pythagoras & `p = 3` vs. `p ≥ 5` Foil-2 `L²` Dichotomy -/

/-- Exact martingale increment `h_{M + 1}^{stat}(r) - h_M^{stat}(r % p^{1 + M})`. -/
def statMartingaleDiff (p : ℕ) (c : ℤ) (α : ℝ) (M r : ℕ) : ℝ :=
  statSyracuseDensity p c α (M + 1) r - statSyracuseDensity p c α M (r % p ^ (1 + M))

/-- Desingularised martingale Bellman quotient `q_B^{stat}(u) = v_B(u) / h_{B-1}^{stat}(u)`. -/
def bellmanStatQuotient (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) (u : ℕ) : ℝ :=
  v u / statSyracuseDensity p c α (B - 1) u

/-- Doob `h`-transform Markov operator anchored at `statSyracuseDensity`. -/
def doobStatMarkovOp (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  klCycleSum p c (B + 1) α (fun w => f w * statSyracuseDensity p c α (B - 1) w) r /
    (kirchhoffLamP p α * statSyracuseDensity p c α B r)

private lemma klCycleSum_sub {p k : ℕ} {c : ℤ} {α : ℝ} (f g : ℕ → ℝ) (r : ℕ) :
    klCycleSum p c k α (fun u => f u - g u) r =
      klCycleSum p c k α f r - klCycleSum p c k α g r := by
  unfold klCycleSum dualCP
  have hinner : ∀ s : ℕ,
      (∑ r₀ ∈ coprimeModP p (k - 1), if oddChildModP p c k r₀ = s then f r₀ - g r₀ else 0) =
      (∑ r₀ ∈ coprimeModP p (k - 1), if oddChildModP p c k r₀ = s then f r₀ else 0) -
        (∑ r₀ ∈ coprimeModP p (k - 1), if oddChildModP p c k r₀ = s then g r₀ else 0) := fun s => by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r₀ _ => by split_ifs <;> ring
  simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, mul_sub]

/-- **Theorem 4a (`statSyracuseDensity_diff_lift_eq`):**
Martingale increments propagate via the same linear Kirchhoff step `klCycleSum / λ_p(α)`. -/
theorem statSyracuseDensity_diff_lift_eq {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hM : 1 ≤ M) (hα : 0 < α) (hr : r ∈ coprimeModP p (2 + M)) :
    statMartingaleDiff p c α M r =
      klCycleSum p c (2 + M) α (statMartingaleDiff p c α (M - 1)) r / kirchhoffLamP p α := by
  unfold statMartingaleDiff
  rw [statSyracuseDensity_succ, show 1 + M + 1 = 2 + M by omega,
      show M = (M - 1) + 1 by omega, statSyracuseDensity_succ (M := M - 1),
      show 1 + (M - 1) + 1 = 1 + M by omega, ← sub_div]
  congr 1
  have hcompat := klCycleSum_lift_compat (p := p) (c := c) (m := 1 + M - 1) (k := 2 + M)
    hp hp_odd hc (by omega) (by omega) hα (statSyracuseDensity p c α (M - 1)) hr
  rw [show 1 + M - 1 + 1 = 1 + M by omega] at hcompat
  rw [show 1 + (M - 1 + 1) = 1 + M by omega, show M - 1 + 1 = M by omega,
      show 2 + M = 2 + M from rfl, ← hcompat, ← klCycleSum_sub]
  refine klCycleSum_congr_on (fun u _ => ?_) r
  rw [show 1 + (M - 1) = 1 + M - 1 by omega, show M - 1 + 1 = M by omega]

/-- **Theorem 4b (`statSyracuseDensity_l2_pythagoras`):**
Exact `L²` martingale Pythagoras identity across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, `M : ℕ`. -/
theorem statSyracuseDensity_l2_pythagoras {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    (∑ r ∈ coprimeModP p (M + 2), (statSyracuseDensity p c α (M + 1) r) ^ 2) /
        ((coprimeModP p (M + 2)).card : ℝ) =
      (∑ u ∈ coprimeModP p (M + 1), (statSyracuseDensity p c α M u) ^ 2) /
        ((coprimeModP p (M + 1)).card : ℝ) +
      (∑ r ∈ coprimeModP p (M + 2), (statMartingaleDiff p c α M r) ^ 2) /
        ((coprimeModP p (M + 2)).card : ℝ) := by
  have hsplit : ∑ r ∈ coprimeModP p (M + 2), (statSyracuseDensity p c α (M + 1) r) ^ 2 =
      (p : ℝ) * ∑ u ∈ coprimeModP p (M + 1), (statSyracuseDensity p c α M u) ^ 2 +
        ∑ r ∈ coprimeModP p (M + 2), (statMartingaleDiff p c α M r) ^ 2 := by
    have hfib_sum := liftFiber_sum_eq hp (B := M + 1) (by omega)
      (fun r => (statSyracuseDensity p c α (M + 1) r) ^ 2)
    have hfib_diff := liftFiber_sum_eq hp (B := M + 1) (by omega)
      (fun r => (statMartingaleDiff p c α M r) ^ 2)
    rw [show M + 2 = (M + 1) + 1 by omega, hfib_sum, hfib_diff, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hm := statSyracuseDensity_martingale (M := M) hp hp_odd hc hα
      (by simpa [add_comm] using hu)
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hsum_r : ∑ r ∈ liftFiber p (M + 1) u, statSyracuseDensity p c α (M + 1) r =
        (p : ℝ) * statSyracuseDensity p c α M u := by
      rw [show 1 + M = M + 1 by omega] at hm; field_simp [hp_ne] at hm ⊢; linarith
    have hexp : ∀ r ∈ liftFiber p (M + 1) u,
        (statSyracuseDensity p c α (M + 1) r) ^ 2 =
          (statSyracuseDensity p c α M u) ^ 2 +
          2 * statSyracuseDensity p c α M u *
            (statSyracuseDensity p c α (M + 1) r - statSyracuseDensity p c α M u) +
          (statMartingaleDiff p c α M r) ^ 2 := fun r hr => by
      unfold statMartingaleDiff
      rw [show 1 + M = M + 1 by omega, (mem_liftFiber_iff.mp hr).2]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, liftFiber_card_eq hp (by omega) hu, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hsum_r, Finset.sum_const, nsmul_eq_mul,
        liftFiber_card_eq hp (by omega) hu]
    ring
  have hcard : ((coprimeModP p (M + 2)).card : ℝ) = (p : ℝ) * ((coprimeModP p (M + 1)).card : ℝ) :=
    coprimeModP_card_succ_eq hp (by omega)
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (M + 1)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ M + 1)).card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [hsplit, hcard]
  field_simp [hp_pos.ne', hcard_pos.ne']

/-- **Theorem 4c (`normalizedSyracuseDensity_l2_lower_pow`):**
Geometric `L²` lower bound from `#662`'s exact universal two-map energy identity. -/
theorem normalizedSyracuseDensity_l2_lower_pow {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∀ M : ℕ,
      ((p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1))) ^ M ≤
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c α M r) ^ 2) /
          ((coprimeModP p (1 + M)).card : ℝ)
  | 0 => by
      have hcard_pos : (0 : ℝ) < ((coprimeModP p 1).card : ℝ) := by
        exact_mod_cast (coprimeModP_nonempty hp le_rfl).card_pos
      simp [normalizedSyracuseDensity_zero, hcard_pos.ne']
  | M + 1 => by
      have ih := normalizedSyracuseDensity_l2_lower_pow hp hp_odd hc hα M
      have hl2 := klCycleSum_l2_two_map_energy_identity (k := 1 + M + 1) (c := c)
        (f := normalizedSyracuseDensity p c α M) hp hp_odd hc (by omega) hα
      have hfun : (fun r => klCycleSum p c (1 + M + 1) α (normalizedSyracuseDensity p c α M) r /
          kirchhoffLamP p α) = normalizedSyracuseDensity p c α (M + 1) := by
        funext r; exact (normalizedSyracuseDensity_succ).symm
      rw [hfun] at hl2
      have hcross_nn : 0 ≤ (2 * (2 : ℝ) ^ (-α) / (1 + (2 : ℝ) ^ (-α))) *
          ((∑ w ∈ coprimeModP p (1 + M + 1 - 1),
            normalizedSyracuseDensity p c α (M + 1)
              (mul2PowP p (1 + M + 1) 1 (oddChildModP p c (1 + M + 1) w)) *
            normalizedSyracuseDensity p c α M w) /
          ((coprimeModP p (1 + M + 1 - 1)).card : ℝ)) := by
        refine mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun w hw => ?_) (by positivity))
        have hw' : w ∈ coprimeModP p (1 + M) := by simpa using hw
        have hr_mem := mul2PowP_mem (j := 1) hp hp_odd (by omega)
          (oddChildModP_mem (r₀ := w) hp hp_odd hc (by omega : 2 ≤ 1 + M + 1))
        exact mul_nonneg
          (normalizedSyracuseDensity_nonneg_on hp hα (by simpa [add_assoc] using hr_mem))
          (normalizedSyracuseDensity_nonneg_on hp hα hw')
      have hcF_nn : 0 ≤ (p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1)) := by
        have h1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
        exact mul_nonneg (by exact_mod_cast hp.pos.le) (div_nonneg (by linarith) (by linarith))
      calc ((p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1))) ^ (M + 1)
          = (p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1)) *
              ((p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1))) ^ M := by rw [pow_succ]; ring
        _ ≤ (p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1)) *
              ((∑ w ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c α M w) ^ 2) /
                ((coprimeModP p (1 + M)).card : ℝ)) := mul_le_mul_of_nonneg_left ih hcF_nn
        _ ≤ (∑ r ∈ coprimeModP p (1 + (M + 1)), (normalizedSyracuseDensity p c α (M + 1) r) ^ 2) /
              ((coprimeModP p (1 + (M + 1))).card : ℝ) := by
            rw [show 1 + (M + 1) = 1 + M + 1 by omega]
            dsimp only at hl2; rw [show 1 + M + 1 - 1 = 1 + M by omega] at hl2 hcross_nn
            linarith [hl2, hcross_nn]

/-- **Theorem 4d (`p3_vs_pge5_alpha1_l2_dichotomy`):**
Unconditional `p = 3` vs. `p ≥ 5` Foil-2 `L²` dichotomy at `α = 1`. -/
theorem p3_vs_pge5_alpha1_l2_dichotomy :
    (∀ {c : ℤ} {M : ℕ}, ¬ ((3 : ℤ) ∣ c) →
      (∑ u ∈ coprimeModP 3 (M + 1), (statSyracuseDensity 3 c 1 M u) ^ 2) /
          ((coprimeModP 3 (M + 1)).card : ℝ) ≤
        (∑ r ∈ coprimeModP 3 (M + 2), (statSyracuseDensity 3 c 1 (M + 1) r) ^ 2) /
          ((coprimeModP 3 (M + 2)).card : ℝ)) ∧
    (∀ {p : ℕ} {c : ℤ}, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) →
      (∀ M : ℕ, ((p : ℝ) / 3) ^ M ≤
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c 1 M r) ^ 2) /
          ((coprimeModP p (1 + M)).card : ℝ)) ∧
      Tendsto (fun M : ℕ =>
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c 1 M r) ^ 2) /
          ((coprimeModP p (1 + M)).card : ℝ)) atTop atTop) := by
  constructor
  · intro c M hc
    have hpy := statSyracuseDensity_l2_pythagoras (p := 3) (M := M) (c := c) (α := 1)
      (by norm_num) (by norm_num) hc (by norm_num)
    have hnn : 0 ≤ (∑ r ∈ coprimeModP 3 (M + 2), (statMartingaleDiff 3 c 1 M r) ^ 2) /
        ((coprimeModP 3 (M + 2)).card : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    linarith
  · intro p c hp hp5 hc
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | ho
      · omega
      · exact ho
    have hcoeff : (p : ℝ) * (((2 : ℝ) ^ (1 : ℝ) - 1) / ((2 : ℝ) ^ (1 : ℝ) + 1)) = (p : ℝ) / 3 := by
      rw [Real.rpow_one]; ring
    have hlb : ∀ M : ℕ, ((p : ℝ) / 3) ^ M ≤
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c 1 M r) ^ 2) /
          ((coprimeModP p (1 + M)).card : ℝ) := fun M => by
      rw [← hcoeff]
      exact normalizedSyracuseDensity_l2_lower_pow hp hp_odd hc (by norm_num) M
    have hgt1 : 1 < (p : ℝ) / 3 := by
      have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      linarith
    exact ⟨hlb, tendsto_atTop_mono hlb (tendsto_pow_atTop_atTop_of_one_lt hgt1)⟩

/-! ## 2. Theorem 5: Martingale Doob `h`-Transform Quotient & Strict Sub-Unit Pinch -/

theorem statSyracuseDensity_pos_of_bellman_eigenpair {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    ∀ M, M ≤ B → ∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r := by
  have hpos := normalizedSyracuseDensity_pos_of_bellman_eigenpair hp hp_odd hc hB hα heig
  have hseed_pos : ∀ u ∈ coprimeModP p 1, 0 < statSeedModP p c α u := fun u hu => by
    unfold statSeedModP
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    refine mul_pos (div_pos one_pos hp_pos) (Finset.sum_pos (fun j hj => ?_) (Finset.nonempty_range_iff.mpr hp.ne_zero))
    have hmem := lift_mem_coprimeModP hp (k := 2) (by decide) (by simpa using hu) (Finset.mem_range.mp hj)
    exact hpos 1 (by omega) _ (by simpa using hmem)
  have hne1 := coprimeModP_nonempty hp le_rfl
  set c_lo : ℝ := (coprimeModP p 1).inf' hne1 (statSeedModP p c α)
  have hc_pos : 0 < c_lo := (Finset.lt_inf'_iff hne1).mpr hseed_pos
  have heq := statSyracuseDensity_uniform_equiv (c := c) (c_lo := c_lo)
    (c_hi := (coprimeModP p 1).sup' hne1 (statSeedModP p c α)) hp hα
    (fun u hu => ⟨Finset.inf'_le _ hu, Finset.le_sup' _ hu⟩)
  intro M hM r hr
  exact (mul_pos hc_pos (hpos M hM r hr)).trans_le (heq M r hr).1

lemma doobStatMarkovOp_inf_sup_bounds {p B r : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α)
    (hposB : 0 < statSyracuseDensity p c α B r) :
    let hneB := coprimeModP_nonempty hp hB
    (coprimeModP p B).inf' hneB f ≤ doobStatMarkovOp p c B α f r ∧
    doobStatMarkovOp p c B α f r ≤ (coprimeModP p B).sup' hneB f := by
  intro hneB
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hden_pos : 0 < kirchhoffLamP p α * statSyracuseDensity p c α B r := mul_pos hlam_pos hposB
  have hkl_eq : klCycleSum p c (B + 1) α (statSyracuseDensity p c α (B - 1)) r =
      kirchhoffLamP p α * statSyracuseDensity p c α B r := by
    have hsucc := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r)
    rw [show B - 1 + 1 = B by omega, show 1 + (B - 1) + 1 = B + 1 by omega] at hsucc
    field_simp [hlam_pos.ne'] at hsucc ⊢; linarith
  have hnn : ∀ w ∈ coprimeModP p (B + 1 - 1), 0 ≤ statSyracuseDensity p c α (B - 1) w :=
    fun w hw => statSyracuseDensity_nonneg_on hp hα (by simpa [show 1 + (B - 1) = B by omega] using hw)
  constructor
  · unfold doobStatMarkovOp
    rw [le_div_iff₀ hden_pos, ← hkl_eq, ← klCycleSum_const_mul]
    exact klCycleSum_mono hp hα (fun w hw =>
      mul_le_mul_of_nonneg_right (Finset.inf'_le f (by simpa using hw)) (hnn w hw)) r
  · unfold doobStatMarkovOp
    rw [div_le_iff₀ hden_pos, ← hkl_eq, ← klCycleSum_const_mul]
    exact klCycleSum_mono hp hα (fun w hw =>
      mul_le_mul_of_nonneg_right (Finset.le_sup' f (by simpa using hw)) (hnn w hw)) r

/-- **Theorem 5a (`stat_doob_h_transform_bellman_eq`):**
Exact martingale Doob `h`-transform Markov Bellman eigenpair equation for `q_B^{stat} = v_B / h_{B-1}^{stat}`. -/
theorem stat_doob_h_transform_bellman_eq {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    let q := bellmanStatQuotient p c B α v
    let ρ := μ / kirchhoffLamP p α
    (∀ u ∈ coprimeModP p B, ∀ r ∈ liftFiber p B u,
      ρ * q u ≤ statStepRatio p c α B 1 r * doobStatMarkovOp p c B α q r) ∧
    (∀ u ∈ coprimeModP p B, ∃ r ∈ liftFiber p B u,
      ρ * q u = statStepRatio p c α B 1 r * doobStatMarkovOp p c B α q r) := by
  intro q ρ
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hpos := statSyracuseDensity_pos_of_bellman_eigenpair hp hp_odd hc hB hα heig
  have hprod_eq : ∀ u ∈ coprimeModP p B, ∀ r ∈ liftFiber p B u,
      statStepRatio p c α B 1 r * doobStatMarkovOp p c B α q r =
        klCycleSum p c (B + 1) α v r /
          (kirchhoffLamP p α * statSyracuseDensity p c α (B - 1) u) := by
    intro u hu r hr
    rcases mem_liftFiber_iff.mp hr with ⟨hr_mem, hrm⟩
    have hhu_pos := hpos (B - 1) (by omega) u (by simpa [show 1 + (B - 1) = B by omega] using hu)
    have hhr_pos := hpos B le_rfl r (by simpa [add_comm] using hr_mem)
    have hcongr : klCycleSum p c (B + 1) α (fun w => q w * statSyracuseDensity p c α (B - 1) w) r =
        klCycleSum p c (B + 1) α v r :=
      klCycleSum_congr_on (fun w hw => by
        have hw_pos := hpos (B - 1) (by omega) w (by simpa [show 1 + (B - 1) = B by omega] using hw)
        dsimp only [q, bellmanStatQuotient]; exact div_mul_cancel₀ (v w) hw_pos.ne') r
    unfold statStepRatio doobStatMarkovOp
    rw [show B + 1 - 1 = B by omega, hrm, hcongr]
    field_simp [hlam_pos.ne', hhu_pos.ne', hhr_pos.ne']
  have hlhs_eq : ∀ u ∈ coprimeModP p B,
      ρ * q u = (μ * v u) / (kirchhoffLamP p α * statSyracuseDensity p c α (B - 1) u) := by
    intro u _; dsimp only [ρ, q, bellmanStatQuotient]; ring
  constructor
  · intro u hu r hr
    have hhu_pos := hpos (B - 1) (by omega) u (by simpa [show 1 + (B - 1) = B by omega] using hu)
    rw [hlhs_eq u hu, hprod_eq u hu r hr]
    exact div_le_div_of_nonneg_right (heig.2.2.1 u hu r hr) (mul_pos hlam_pos hhu_pos).le
  · intro u hu
    rcases heig.2.2.2 u hu with ⟨r, hr, hreq⟩
    exact ⟨r, hr, by rw [hlhs_eq u hu, hprod_eq u hu r hr, hreq]⟩

theorem bellmanStatQuotient_off_shell_mul2_eq {p B u : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hu : u ∈ coprimeModP p B) (hu_off : u ∉ oddChildLevel2Shell p c (B - 1)) :
    bellmanStatQuotient p c B α v u = bellmanStatQuotient p c B α v (mul2PowP p B 1 u) := by
  have hv_eq := bellman_eigenvector_off_shell_mul2_eq hp hp_odd hc hB hα heig hu hu_off
  have hkl_h : statSyracuseDensity p c α (B - 1) u =
      (2 : ℝ) ^ (-α) * statSyracuseDensity p c α (B - 1) (mul2PowP p B 1 u) := by
    have hrec := klCycleSum_two_map_recurrence (c := c) (f := statSyracuseDensity p c α (B - 2))
      hp hp_odd (by omega : 1 ≤ B) hα hu
    have hdu := dualCP_eq_zero_of_not_mem_shell (c := c) (v := statSyracuseDensity p c α (B - 2))
      hp hp_odd hc (B := B - 1) (by omega) hu_off
    rw [show B - 1 + 1 = B by omega] at hdu
    rw [hdu, mul_zero, add_zero] at hrec
    have h1 := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 2) (r := u)
    have h2 := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 2) (r := mul2PowP p B 1 u)
    rw [show B - 2 + 1 = B - 1 by omega, show 1 + (B - 2) + 1 = B by omega] at h1 h2
    rw [h1, h2, hrec]; ring
  unfold bellmanStatQuotient
  rw [hv_eq, hkl_h, mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']

/-- **Theorem 5b (`bellman_rho_between_stat_fiber_extrema_le_one`):**
Exact strict-sub-unit martingale fiber-min pinch:
`minStatStepRatio ≤ fiberMinStat u_min ≤ μ / λ_p(α) ≤ fiberMinStat u_max ≤ max_u fiberMinStat u ≤ 1`. -/
theorem bellman_rho_between_stat_fiber_extrema_le_one
    {p B u_min u_max : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (humin : u_min ∈ coprimeModP p B) (humax : u_max ∈ coprimeModP p B)
    (hmin_eq : bellmanStatQuotient p c B α v u_min =
      (coprimeModP p B).inf' (coprimeModP_nonempty hp (by omega)) (bellmanStatQuotient p c B α v))
    (hmax_eq : bellmanStatQuotient p c B α v u_max =
      (coprimeModP p B).sup' (coprimeModP_nonempty hp (by omega)) (bellmanStatQuotient p c B α v)) :
    let hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
    minStatStepRatio p c α B 1 ≤ fiberMinStatStepRatio p c α B u_min ∧
    fiberMinStatStepRatio p c α B u_min ≤ μ / kirchhoffLamP p α ∧
    μ / kirchhoffLamP p α ≤ fiberMinStatStepRatio p c α B u_max ∧
    fiberMinStatStepRatio p c α B u_max ≤ (coprimeModP p B).sup' hneB (fiberMinStatStepRatio p c α B) ∧
    (coprimeModP p B).sup' hneB (fiberMinStatStepRatio p c α B) ≤ 1 := by
  intro hneB
  set q := bellmanStatQuotient p c B α v
  set ρ := μ / kirchhoffLamP p α
  have hpos := statSyracuseDensity_pos_of_bellman_eigenpair hp hp_odd hc hB hα heig
  have hqmin_pos : 0 < q u_min := div_pos (heig.2.1 u_min humin)
    (hpos (B - 1) (by omega) u_min (by simpa [show 1 + (B - 1) = B by omega] using humin))
  have hqmax_pos : 0 < q u_max := div_pos (heig.2.1 u_max humax)
    (hpos (B - 1) (by omega) u_max (by simpa [show 1 + (B - 1) = B by omega] using humax))
  have hdoob := stat_doob_h_transform_bellman_eq hp hp_odd hc hB hα heig
  refine ⟨?_, ?_, ?_, Finset.le_sup' (fiberMinStatStepRatio p c α B) humax, ?_⟩
  · rw [minStatStepRatio_eq_inf' hp (by omega), fiberMinStatStepRatio_eq_inf' hp (by omega) humin]
    exact Finset.le_inf' _ _ fun r hr => Finset.inf'_le _ (mem_liftFiber_iff.mp hr).1
  · rcases hdoob.2 u_min humin with ⟨r, hr, hreq⟩
    have hhr_pos := hpos B le_rfl r (by simpa [add_comm] using (mem_liftFiber_iff.mp hr).1)
    have hPq_ge := hmin_eq.le.trans (doobStatMarkovOp_inf_sup_bounds hp (by omega) hα hhr_pos (f := q)).1
    have hγ_nn : 0 ≤ statStepRatio p c α B 1 r :=
      div_nonneg hhr_pos.le (hpos (B - 1) (by omega) (r % p ^ B) (by
        rw [show 1 + (B - 1) = B by omega, (mem_liftFiber_iff.mp hr).2]; exact humin)).le
    have h2 : statStepRatio p c α B 1 r ≤ ρ :=
      le_of_mul_le_mul_right (by rw [hreq]; exact mul_le_mul_of_nonneg_left hPq_ge hγ_nn) hqmin_pos
    rw [fiberMinStatStepRatio_eq_inf' hp (by omega) humin]
    exact (Finset.inf'_le _ hr).trans h2
  · rw [fiberMinStatStepRatio_eq_inf' hp (by omega) humax]
    refine Finset.le_inf' _ _ fun r hr => ?_
    have hhr_pos := hpos B le_rfl r (by simpa [add_comm] using (mem_liftFiber_iff.mp hr).1)
    have hPq_le := (doobStatMarkovOp_inf_sup_bounds hp (by omega) hα hhr_pos (f := q)).2.trans hmax_eq.symm.le
    have hγ_nn : 0 ≤ statStepRatio p c α B 1 r :=
      div_nonneg hhr_pos.le (hpos (B - 1) (by omega) (r % p ^ B) (by
        rw [show 1 + (B - 1) = B by omega, (mem_liftFiber_iff.mp hr).2]; exact humax)).le
    exact le_of_mul_le_mul_right
      ((hdoob.1 u_max humax r hr).trans (mul_le_mul_of_nonneg_left hPq_le hγ_nn)) hqmax_pos
  · exact Finset.sup'_le _ _ fun u hu => fiberMinStatStepRatio_le_one hp hp_odd hc (by omega) hα hu
      (hpos (B - 1) (by omega) u (by simpa [show 1 + (B - 1) = B by omega] using hu))

/-- **Theorem 5c (`bellman_rho_lt_one_of_nonconstant_stat_fibers`):**
Zero-LP strict sub-unit Bellman radius criterion: non-constant martingale fibers imply `ρ_B < 1`. -/
theorem bellman_rho_lt_one_of_nonconstant_stat_fibers
    {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hnc : ∀ u ∈ coprimeModP p B, ∃ r ∈ liftFiber p B u, statStepRatio p c α B 1 r ≠ 1) :
    μ / kirchhoffLamP p α < 1 := by
  have hpos := statSyracuseDensity_pos_of_bellman_eigenpair hp hp_odd hc hB hα heig
  have hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
  rcases Finset.exists_mem_eq_inf' hneB (bellmanStatQuotient p c B α v) with ⟨umin, humin, hmin_eq⟩
  rcases Finset.exists_mem_eq_sup' hneB (bellmanStatQuotient p c B α v) with ⟨umax, humax, hmax_eq⟩
  have hpinch := bellman_rho_between_stat_fiber_extrema_le_one hp hp_odd hc hB hα heig
    humin humax hmin_eq.symm hmax_eq.symm
  exact hpinch.2.2.1.trans_lt (fiberMinStatStepRatio_lt_one_of_ne hp hp_odd hc (by omega) hα humax
    (hpos (B - 1) (by omega) umax (by simpa [show 1 + (B - 1) = B by omega] using humax)) (hnc umax humax))

/-! ## 3. Theorem 6: Supremum-Root Convergence for Stationary Martingale Step Ratios -/

theorem stat_step_ratio_sup_root_tendsto_fekete {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hpos1 : 0 < minSyracuseDensity p c α 1) :
    Tendsto (fun k : ℕ =>
      (⨆ B : {B : ℕ // 1 ≤ B}, minStatStepRatio p c α B.1 k) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (nhds (feketeKrasikovFloor p α)) := by
  have hpos_all : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p c α M := by
    intro M hM; induction M with
    | zero => omega
    | succ M ih =>
        cases M with
        | zero => exact hpos1
        | succ M' =>
            exact (mul_pos (ih (by omega)) hpos1).trans_le
              (minSyracuseDensity_supermult hp hp_odd hc hα (by omega : 1 ≤ M' + 1) le_rfl)
  have hpos_one : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M := fun M hM => by
    rw [← minSyracuseDensity_eq_one hp hp_odd hc hα]; exact hpos_all M hM
  have hpos_h : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p c α M r := by
    intro M r hr; cases M with
    | zero => rw [normalizedSyracuseDensity_zero]; norm_num
    | succ M' => exact (hpos_all (M' + 1) (by omega)).trans_le (minSyracuseDensity_le hp hr)
  have hne1 := coprimeModP_nonempty hp le_rfl
  set c_lo : ℝ := (coprimeModP p 1).inf' hne1 (statSeedModP p c α)
  set c_hi : ℝ := (coprimeModP p 1).sup' hne1 (statSeedModP p c α)
  have hc_lo_pos : 0 < c_lo := (Finset.lt_inf'_iff hne1).mpr fun u hu => by
    unfold statSeedModP
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    exact mul_pos (div_pos one_pos hp_pos) (Finset.sum_pos (fun j hj => hpos_h 1 _ (by
      simpa using lift_mem_coprimeModP hp (k := 2) (by decide) (by simpa using hu) (Finset.mem_range.mp hj)))
      (Finset.nonempty_range_iff.mpr hp.ne_zero))
  have hc_hi_pos : 0 < c_hi := hc_lo_pos.trans_le (by
    rcases hne1 with ⟨u, hu⟩; exact (Finset.inf'_le _ hu).trans (Finset.le_sup' _ hu))
  have heq := statSyracuseDensity_uniform_equiv (c := c) (c_lo := c_lo) (c_hi := c_hi) hp hα
    (fun u hu => ⟨Finset.inf'_le _ hu, Finset.le_sup' _ hu⟩)
  have hstat_pos : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r :=
    fun M r hr => (mul_pos hc_lo_pos (hpos_h M r hr)).trans_le (heq M r hr).1
  have hbdd_sup : ∀ k : ℕ, BddAbove (Set.range fun B : {B : ℕ // 1 ≤ B} => minStatStepRatio p c α B.1 k) :=
    fun k => ⟨1, by
      rintro _ ⟨B, rfl⟩
      exact stat_step_ratio_lower_le_one (k := k) hp hp_odd hc B.2 hα fun w hw => by
        have hwm : w % p ^ B.1 ∈ coprimeModP p (1 + (B.1 - 1)) := by
          rw [show 1 + (B.1 - 1) = B.1 by omega, coprimeModP_mem_iff]
          exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
            rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hw).2⟩
        have hle := Finset.inf'_le (statStepRatio p c α B.1 k) hw
        rw [← minStatStepRatio_eq_inf' hp B.2] at hle
        exact (le_div_iff₀ (hstat_pos (B.1 - 1) _ hwm)).mp hle⟩
  have hfek_tend := (fekete_supermult_tendsto_iSup hp hp_odd hα hpos_one).2.2
  have hlo_tend : Tendsto (fun k : ℕ =>
      (c_lo / c_hi) ^ ((1 : ℝ) / (k : ℝ)) * (minSyracuseDensity p 1 α k) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (nhds (feketeKrasikovFloor p α)) := by
    have hr := (Real.continuousAt_const_rpow (div_pos hc_lo_pos hc_hi_pos).ne').tendsto.comp
      (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (nhds 0))
    rw [Real.rpow_zero] at hr; simpa using hr.mul hfek_tend
  have hlo : ∀ k : ℕ, 1 ≤ k →
      (c_lo / c_hi) ^ ((1 : ℝ) / (k : ℝ)) * (minSyracuseDensity p 1 α k) ^ ((1 : ℝ) / (k : ℝ)) ≤
        (⨆ B : {B : ℕ // 1 ≤ B}, minStatStepRatio p c α B.1 k) ^ ((1 : ℝ) / (k : ℝ)) := by
    intro k hk
    have h1_le : (c_lo / c_hi) * minSyracuseDensity p 1 α k ≤ minStatStepRatio p c α 1 k := by
      rw [← minSyracuseDensity_eq_one hp hp_odd hc hα, minStatStepRatio_eq_inf' hp le_rfl]
      refine Finset.le_inf' _ _ fun r hr => ?_
      have hrm : r % p ∈ coprimeModP p 1 := by
        rw [coprimeModP_mem_iff] at hr ⊢
        exact ⟨by rw [pow_one]; exact Nat.mod_lt _ hp.pos, by rw [Nat.mod_mod]; exact hr.2⟩
      unfold statStepRatio; rw [pow_one, show 1 + k - 1 = k by omega, show (1 : ℕ) - 1 = 0 by rfl, statSyracuseDensity_zero]
      have hden := (heq 0 (r % p) hrm).2; rw [statSyracuseDensity_zero, normalizedSyracuseDensity_zero, mul_one] at hden
      have hd_pos : 0 < statSeedModP p c α (r % p) := by rw [← statSyracuseDensity_zero p c α]; exact hstat_pos 0 _ hrm
      exact (show (c_lo / c_hi) * minSyracuseDensity p c α k = (c_lo * minSyracuseDensity p c α k) / c_hi by ring).le.trans
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (minSyracuseDensity_le (c := c) (α := α) (M := k) hp hr) hc_lo_pos.le) hc_hi_pos.le).trans
          ((div_le_div_of_nonneg_right (heq k r hr).1 hc_hi_pos.le).trans
            (div_le_div_of_nonneg_left (statSyracuseDensity_nonneg_on hp hα (by simpa [add_comm] using hr)) hd_pos hden)))
    rw [← Real.mul_rpow (div_nonneg hc_lo_pos.le hc_hi_pos.le) (minSyracuseDensity_nonneg hp hα)]
    exact Real.rpow_le_rpow (mul_nonneg (div_nonneg hc_lo_pos.le hc_hi_pos.le) (minSyracuseDensity_nonneg hp hα))
      (h1_le.trans (le_ciSup (hbdd_sup k) ⟨1, le_rfl⟩)) (by positivity)
  have hhi : ∀ k : ℕ, 1 ≤ k →
      (⨆ B : {B : ℕ // 1 ≤ B}, minStatStepRatio p c α B.1 k) ^ ((1 : ℝ) / (k : ℝ)) ≤
        feketeKrasikovFloor p α := by
    intro k hk
    have hsup_le : ⨆ B : {B : ℕ // 1 ≤ B}, minStatStepRatio p c α B.1 k ≤ (feketeKrasikovFloor p α) ^ k := by
      refine ciSup_le fun B => ?_
      have hnn : 0 ≤ minStatStepRatio p c α B.1 k := by
        rw [minStatStepRatio_eq_inf' hp B.2]
        refine Finset.le_inf' _ _ fun w hw => div_nonneg
          (statSyracuseDensity_nonneg_on hp hα (by simpa [show 1 + (B.1 + k - 1) = B.1 + k by omega] using hw))
          (hstat_pos (B.1 - 1) (w % p ^ B.1) (by
            rw [show 1 + (B.1 - 1) = B.1 by omega, coprimeModP_mem_iff]
            exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
              rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hw).2⟩)).le
      have hstep_it : ∀ m : ℕ, ∀ r ∈ coprimeModP p (B.1 + m + k),
          minStatStepRatio p c α B.1 k * statSyracuseDensity p c α (B.1 + m - 1) (r % p ^ (B.1 + m)) ≤
            statSyracuseDensity p c α (B.1 + m + k - 1) r := fun m => by
        induction m with
        | zero =>
            intro r hr
            have hrm : r % p ^ B.1 ∈ coprimeModP p (1 + (B.1 - 1)) := by
              rw [show 1 + (B.1 - 1) = B.1 by omega, coprimeModP_mem_iff]
              exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
                rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hr).2⟩
            have hle := Finset.inf'_le (statStepRatio p c α B.1 k) (by simpa using hr)
            rw [← minStatStepRatio_eq_inf' hp B.2] at hle
            exact (le_div_iff₀ (hstat_pos (B.1 - 1) _ hrm)).mp hle
        | succ m ihm =>
            intro r hr
            simpa [show B.1 + (m + 1) - 1 = B.1 + m by omega, show B.1 + (m + 1) + k - 1 = B.1 + m + k by omega,
                   show B.1 + (m + 1) = B.1 + m + 1 by omega] using
              statSyracuseDensity_step_ratio_lower_one_step hp hp_odd hc (B := B.1 + m) (k := k) (by omega) hk hα ihm r
                (by simpa [show B.1 + (m + 1) + k = B.1 + m + 1 + k by omega] using hr)
      have hpow_it : ∀ n : ℕ, ∀ r ∈ coprimeModP p (B.1 + n * k),
          (minStatStepRatio p c α B.1 k) ^ n * statSyracuseDensity p c α (B.1 - 1) (r % p ^ B.1) ≤
            statSyracuseDensity p c α (B.1 - 1 + n * k) r := fun n => by
        induction n with
        | zero => intro r hr; simp only [pow_zero, one_mul, zero_mul, add_zero] at hr ⊢; rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1]
        | succ n ih =>
            intro r hr
            have hst := hstep_it (n * k) r (by
              have hidx : B.1 + n * k + k = B.1 + (n + 1) * k := by rw [add_mul, one_mul]; omega
              rwa [hidx])
            have hrm : r % p ^ (B.1 + n * k) ∈ coprimeModP p (B.1 + n * k) := by
              rw [coprimeModP_mem_iff] at hr ⊢
              exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact hr.2⟩
            have hih := ih _ hrm
            rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : B.1 ≤ B.1 + n * k))] at hih
            calc (minStatStepRatio p c α B.1 k) ^ (n + 1) * statSyracuseDensity p c α (B.1 - 1) (r % p ^ B.1)
                = minStatStepRatio p c α B.1 k * ((minStatStepRatio p c α B.1 k) ^ n * statSyracuseDensity p c α (B.1 - 1) (r % p ^ B.1)) := by
                  rw [pow_succ]; ring
              _ ≤ minStatStepRatio p c α B.1 k * statSyracuseDensity p c α (B.1 + n * k - 1) (r % p ^ (B.1 + n * k)) :=
                  mul_le_mul_of_nonneg_left (by simpa [show B.1 + n * k - 1 = B.1 - 1 + n * k by omega] using hih) hnn
              _ ≤ statSyracuseDensity p c α (B.1 - 1 + (n + 1) * k) r := by
                  have hidx : B.1 + n * k + k - 1 = B.1 - 1 + (n + 1) * k := by rw [add_mul, one_mul]; omega
                  rwa [← hidx]
      have hbdd_f : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
          (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := ⟨1, by
        rintro _ ⟨M, rfl⟩
        exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
          (minSyracuseDensity_le_one hp hp_odd (by
            intro h; have := hp.two_le; have := Int.le_of_dvd (by norm_num) h; omega) hα) (by positivity)⟩
      by_cases h0 : minStatStepRatio p c α B.1 k = 0
      · rw [h0]; exact pow_nonneg ((fekete_supermult_tendsto_iSup hp hp_odd hα hpos_one).1) k
      · have hpos_m : 0 < minStatStepRatio p c α B.1 k := lt_of_le_of_ne hnn (Ne.symm h0)
        set m₀ : ℝ := c_lo / c_hi * (if B.1 - 1 = 0 then 1 else minSyracuseDensity p c α (B.1 - 1))
        have hm₀_pos : 0 < m₀ := mul_pos (div_pos hc_lo_pos hc_hi_pos) (by
          split_ifs with hz
          · norm_num
          · exact hpos_all (B.1 - 1) (by omega))
        have hboost : (minStatStepRatio p c α B.1 k) ^ ((1 : ℝ) / (k : ℝ)) ≤ feketeKrasikovFloor p α := by
          have ht1 : Tendsto (fun n : ℕ => (n : ℝ) / ((B.1 - 1 + n * k : ℕ) : ℝ)) atTop (nhds ((1 : ℝ) / (k : ℝ))) := by
            have hd : Tendsto (fun n : ℕ => ((B.1 - 1 : ℕ) : ℝ) / (n : ℝ) + (k : ℝ)) atTop (nhds (k : ℝ)) := by
              simpa [zero_add] using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := (k : ℝ)))
            have hinv := hd.inv₀ (by positivity : (k : ℝ) ≠ 0)
            rw [show ((k : ℝ))⁻¹ = (1 : ℝ) / (k : ℝ) by rw [one_div]] at hinv
            exact hinv.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; push_cast; field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)])
          have ht2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((B.1 - 1 + n * k : ℕ) : ℝ)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (by
              rw [tendsto_atTop_atTop]; intro b; exact ⟨b, fun n hn => by nlinarith⟩))
          have ht := ((Real.continuousAt_const_rpow hpos_m.ne').tendsto.comp ht1).mul
            ((Real.continuousAt_const_rpow hm₀_pos.ne').tendsto.comp ht2)
          rw [Real.rpow_zero] at ht; simp only [mul_one] at ht
          refine le_of_tendsto ht ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          set Mn := B.1 - 1 + n * k
          have hMn1 : 1 ≤ Mn := by have := Nat.mul_pos (by omega : 0 < n) (by omega : 0 < k); change 1 ≤ B.1 - 1 + n * k; omega
          have hmin_ge : (minStatStepRatio p c α B.1 k) ^ n * m₀ ≤ minSyracuseDensity p 1 α Mn := by
            rw [← minSyracuseDensity_eq_one hp hp_odd hc hα, minSyracuseDensity_eq_inf' hp]
            refine Finset.le_inf' _ _ fun r hr => ?_
            have hr' : r ∈ coprimeModP p (B.1 + n * k) := by simpa [show B.1 + n * k = 1 + Mn by omega] using hr
            have hrm : r % p ^ B.1 ∈ coprimeModP p (1 + (B.1 - 1)) := by
              rw [show 1 + (B.1 - 1) = B.1 by omega, coprimeModP_mem_iff]
              exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
                rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hr').2⟩
            have hlo_seed : c_lo * (if B.1 - 1 = 0 then 1 else minSyracuseDensity p c α (B.1 - 1)) ≤
                statSyracuseDensity p c α (B.1 - 1) (r % p ^ B.1) := by
              refine le_trans (mul_le_mul_of_nonneg_left ?_ hc_lo_pos.le) (heq (B.1 - 1) _ hrm).1
              split_ifs with hz
              · rw [hz, normalizedSyracuseDensity_zero]
              · exact minSyracuseDensity_le (c := c) (α := α) (M := B.1 - 1) hp hrm
            exact (show (minStatStepRatio p c α B.1 k) ^ n * m₀ = ((minStatStepRatio p c α B.1 k) ^ n * (c_lo * (if B.1 - 1 = 0 then 1 else minSyracuseDensity p c α (B.1 - 1)))) / c_hi by dsimp only [m₀]; ring).le.trans
              ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo_seed (pow_nonneg hpos_m.le n)) hc_hi_pos.le).trans
                ((div_le_div_of_nonneg_right (hpow_it n r hr') hc_hi_pos.le).trans
                  ((div_le_iff₀ hc_hi_pos).mpr (by linarith [(heq Mn r hr).2]))))
          have hrp := (Real.rpow_le_rpow (mul_nonneg (pow_nonneg hpos_m.le n) hm₀_pos.le) hmin_ge
            (by positivity : (0 : ℝ) ≤ 1 / (Mn : ℝ))).trans (le_ciSup hbdd_f ⟨Mn, hMn1⟩)
          have hrew : ((minStatStepRatio p c α B.1 k) ^ n * m₀) ^ ((1 : ℝ) / (Mn : ℝ)) =
              (minStatStepRatio p c α B.1 k) ^ ((n : ℝ) / (Mn : ℝ)) * m₀ ^ ((1 : ℝ) / (Mn : ℝ)) := by
            rw [Real.mul_rpow (pow_nonneg hpos_m.le n) hm₀_pos.le, ← Real.rpow_natCast _ n, ← Real.rpow_mul hpos_m.le]; congr 2; ring
          dsimp only [Function.comp_def]; rwa [← hrew]
        have hp_k := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hboost k
        rwa [← Real.rpow_natCast _ k, ← Real.rpow_mul hnn,
             one_div_mul_cancel (by exact_mod_cast (by omega : k ≠ 0)), Real.rpow_one] at hp_k
    have hsup_nn : 0 ≤ ⨆ B : {B : ℕ // 1 ≤ B}, minStatStepRatio p c α B.1 k := by
      have h1_nn : 0 ≤ minStatStepRatio p c α 1 k := by
        rw [minStatStepRatio_eq_inf' hp le_rfl]
        refine Finset.le_inf' _ _ fun r hr => ?_
        unfold statStepRatio; rw [pow_one, show (1 : ℕ) - 1 = 0 by rfl, show 1 + k - 1 = k by omega]
        exact div_nonneg (statSyracuseDensity_nonneg_on hp hα (by simpa using hr))
          (hstat_pos 0 (r % p) (by
            rw [coprimeModP_mem_iff] at hr ⊢
            exact ⟨by rw [pow_one]; exact Nat.mod_lt _ hp.pos, by rw [Nat.mod_mod]; exact hr.2⟩)).le
      exact h1_nn.trans (le_ciSup (hbdd_sup k) ⟨1, le_rfl⟩)
    have hr := Real.rpow_le_rpow hsup_nn hsup_le (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rwa [← Real.rpow_natCast _ k, ← Real.rpow_mul (fekete_supermult_tendsto_iSup hp hp_odd hα hpos_one).1,
         mul_one_div_cancel (by exact_mod_cast (by omega : k ≠ 0)), Real.rpow_one] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk; exact hlo k hk
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk; exact hhi k hk

/-! ## 4. Principal Declaration `#662` -/

/-- **Principal Declaration `#662` (`krasikov_bellman_martingale_quotient_and_l2_energy_core`):**
Bundles the universal rank-1 stationary `p`-adic martingale conservation, exact `L²` two-map
energy identity and `p = 3` vs. `p ≥ 5` Foil-2 dichotomy at `α = 1`, exact martingale Doob
`h`-transform Bellman eigenpair equation with strict sub-unit fiber pinch, zero-LP strict
`ρ_B < 1` criterion, and supremum-root Fekete convergence (`collatz_conjecture_closed = false`). -/
theorem krasikov_bellman_martingale_quotient_and_l2_energy_core :
    (∀ {p M u : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α → u ∈ coprimeModP p (1 + M) →
      (1 / (p : ℝ)) * ∑ r ∈ liftFiber p (1 + M) u, statSyracuseDensity p c α (M + 1) r =
        statSyracuseDensity p c α M u) ∧
    (∀ {p k : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ k → 0 < α →
      let g := fun r => klCycleSum p c k α f r / kirchhoffLamP p α
      (∑ r ∈ coprimeModP p k, (g r) ^ 2) / ((coprimeModP p k).card : ℝ) =
        ((p : ℝ) * (((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1))) *
            ((∑ w ∈ coprimeModP p (k - 1), (f w) ^ 2) / ((coprimeModP p (k - 1)).card : ℝ)) +
          (2 * (2 : ℝ) ^ (-α) / (1 + (2 : ℝ) ^ (-α))) *
            ((∑ w ∈ coprimeModP p (k - 1),
              g (mul2PowP p k 1 (oddChildModP p c k w)) * f w) /
            ((coprimeModP p (k - 1)).card : ℝ))) ∧
    ((∀ {c : ℤ} {M : ℕ}, ¬ ((3 : ℤ) ∣ c) →
      (∑ u ∈ coprimeModP 3 (M + 1), (statSyracuseDensity 3 c 1 M u) ^ 2) /
          ((coprimeModP 3 (M + 1)).card : ℝ) ≤
        (∑ r ∈ coprimeModP 3 (M + 2), (statSyracuseDensity 3 c 1 (M + 1) r) ^ 2) /
          ((coprimeModP 3 (M + 2)).card : ℝ)) ∧
     (∀ {p : ℕ} {c : ℤ}, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) →
      (∀ M : ℕ, ((p : ℝ) / 3) ^ M ≤
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c 1 M r) ^ 2) /
          ((coprimeModP p (1 + M)).card : ℝ)) ∧
      Tendsto (fun M : ℕ =>
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c 1 M r) ^ 2) /
          ((coprimeModP p (1 + M)).card : ℝ)) atTop atTop)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      let q := bellmanStatQuotient p c B α v
      let ρ := μ / kirchhoffLamP p α
      (∀ u ∈ coprimeModP p B, ∀ r ∈ liftFiber p B u,
        ρ * q u ≤ statStepRatio p c α B 1 r * doobStatMarkovOp p c B α q r) ∧
      (∀ u ∈ coprimeModP p B, ∃ r ∈ liftFiber p B u,
        ρ * q u = statStepRatio p c α B 1 r * doobStatMarkovOp p c B α q r)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      (∀ u ∈ coprimeModP p B, ∃ r ∈ liftFiber p B u, statStepRatio p c α B 1 r ≠ 1) →
      μ / kirchhoffLamP p α < 1) ∧
    (∀ {p : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      0 < minSyracuseDensity p c α 1 →
      Tendsto (fun k : ℕ =>
        (⨆ B : {B : ℕ // 1 ≤ B}, minStatStepRatio p c α B.1 k) ^ ((1 : ℝ) / (k : ℝ)))
        atTop (nhds (feketeKrasikovFloor p α))) :=
  ⟨fun hp ho hc hα hu => statSyracuseDensity_martingale hp ho hc hα hu,
   fun hp ho hc hk hα => klCycleSum_l2_two_map_energy_identity hp ho hc hk hα,
   p3_vs_pge5_alpha1_l2_dichotomy,
   fun hp ho hc hB hα he => stat_doob_h_transform_bellman_eq hp ho hc hB hα he,
   fun hp ho hc hB hα he hnc => bellman_rho_lt_one_of_nonconstant_stat_fibers hp ho hc hB hα he hnc,
   fun hp ho hc hα hpos1 => stat_step_ratio_sup_root_tendsto_fekete hp ho hc hα hpos1⟩

end

end CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore

-- APAF Bioinformatics | KrasikovBellmanMartingaleQuotientAndL2EnergyCore.lean | Approved | 2026-12-25
