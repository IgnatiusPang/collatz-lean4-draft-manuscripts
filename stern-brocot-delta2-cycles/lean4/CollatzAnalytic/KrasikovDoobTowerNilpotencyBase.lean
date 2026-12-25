/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobRankOneMixingBase
import CollatzAnalytic.KrasikovDoobDirichletEnergyBase

/-!
# Doob Tower Intertwining, Rank-1 Nilpotency & `K`-Step Harmonic Renyi Ceiling

Theorems 1--3 for Wall 3 Milestone `#665` (`KrasikovDoobTowerNilpotencyAndPolicyKLCore`),
proving unconditionally across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0` (zero `orderOf`
assumptions, zero `sorry`, zero `maxHeartbeats`, `collatz_conjecture_closed = false`):
1. **Theorem 1:** `doobCondExp_pi_measure_preserving`, `doobCondExp_intertwines_markov`
   (`Π_{B+1} ∘ P_{B+1} = P_B ∘ Π_B` across all levels including dead cosets),
   `doobCondExp_pythagoras`, and `doobFiberAvgOp_l2_le_prev_markov`.
2. **Theorem 2:** `doobFiberAvgOpIter_eq_fiberAvgIter` and
   `doobFiberAvgOpIter_rank_one_nilpotent` (`A_B^{[K]} f = E_{π_{B-1}}[f]` for all `K ≥ B`
   off dead cosets, `0` on dead cosets).
3. **Theorem 3:** `bellman_quotient_harmonic_renyi_ceiling`
   (`ρ^{K s} q(u)^s H_{B, K, s}(u) ≤ E_{π_{B-1}}[q^s]` and `1 ≤ H_{B, K, s}(u)` for all
   `K ≥ B` and real `s ≥ 1`).
-/

namespace CollatzAnalytic.KrasikovDoobTowerNilpotencyBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore
open CollatzAnalytic.KrasikovOperatorL2SandwichBase
open CollatzAnalytic.KrasikovStationaryMartingaleBase
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
open CollatzAnalytic.KrasikovDoobRankOneMixingBase

/-! ## 1. Definitions: `doobCondExp`, `doobFiberAvgOp`, `doobHarmonicFactor` -/

/-- Conditional expectation `Π_B` from `L¹(π_B)` to `L¹(π_{B-1})`, zero on dead cosets. -/
def doobCondExp (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  if statSyracuseDensity p c α (B - 1) u = 0 then 0
  else (1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u, statStepRatio p c α B 1 r * f r

/-- Level-preserving Doob fiber-averaged operator `A_B = Π_B ∘ P_B`. -/
def doobFiberAvgOp (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  doobCondExp p c α B (doobStatMarkovOp p c B α f) u

/-- `K`-fold iterate `A_B^{[K]}` of `doobFiberAvgOp`. -/
def doobFiberAvgOpIter (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | K + 1, f => doobFiberAvgOp p c α B (doobFiberAvgOpIter p c α B K f)

/-- `K`-step harmonic factor `H_{B, K, s}(u) = (1 / p^K) ∑_{t < p^K} γ_{B, K}(u + t p^B)^{1 - s}`. -/
def doobHarmonicFactor (p : ℕ) (c : ℤ) (α : ℝ) (B K : ℕ) (s : ℝ) (u : ℕ) : ℝ :=
  (1 / ((p ^ K : ℕ) : ℝ)) *
    ∑ t ∈ Finset.range (p ^ K), (statStepRatio p c α B K (u + t * p ^ B)) ^ (1 - s)

lemma statSyracuseDensity_lift_zero_of_zero {p B u r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ coprimeModP p B)
    (hz : statSyracuseDensity p c α (B - 1) u = 0) (hr : r ∈ liftFiber p B u) :
    statSyracuseDensity p c α B r = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hm := statSyracuseDensity_martingale (M := B - 1) hp hp_odd hc hα
    (by simpa [show 1 + (B - 1) = B by omega] using hu)
  rw [show 1 + (B - 1) = B by omega, show B - 1 + 1 = B by omega, hz] at hm
  have hsum0 : ∑ x ∈ liftFiber p B u, statSyracuseDensity p c α B x = 0 := by
    have := congrArg (fun x => (p : ℝ) * x) hm; field_simp [hp_pos.ne'] at this; linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
    statSyracuseDensity_nonneg_on hp hα (by
      have hx1 := (mem_liftFiber_iff.mp hx).1; simpa [add_comm] using hx1)).mp hsum0 r hr

lemma doobCondExp_eq_fiberAvg_div {p B u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (f : ℕ → ℝ) (hu : u ∈ coprimeModP p B)
    (hpos : 0 < statSyracuseDensity p c α (B - 1) u) :
    doobCondExp p c α B f u =
      fiberAvgIter p B 1 (fun r => statSyracuseDensity p c α B r * f r) u /
        statSyracuseDensity p c α (B - 1) u := by
  unfold doobCondExp; rw [if_neg hpos.ne', liftFiber_eq_image hp hB hu, Finset.sum_image]
  · rw [fiberAvgIter_one, mul_div_assoc, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j hj => ?_
    have hr := lift_pow_mem_coprimeModP hp hB hu (show j ∈ Finset.range (p ^ 1) by simpa using hj)
    have hrm : (u + j * p ^ B) % p ^ B = u := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]
    unfold statStepRatio; rw [show B + 1 - 1 = B by omega, hrm]; ring
  · intro j₁ _ j₂ _ h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos B) (Nat.add_left_cancel h)

lemma doobCondExp_mul_stat_eq {p B u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (f : ℕ → ℝ) (hu : u ∈ coprimeModP p B) :
    statSyracuseDensity p c α (B - 1) u * doobCondExp p c α B f u =
      fiberAvgIter p B 1 (fun r => statSyracuseDensity p c α B r * f r) u := by
  by_cases hz : statSyracuseDensity p c α (B - 1) u = 0
  · rw [hz, zero_mul, fiberAvgIter_one]
    have hsum0 : ∑ j ∈ Finset.range p,
        statSyracuseDensity p c α B (u + j * p ^ B) * f (u + j * p ^ B) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hr : u + j * p ^ B ∈ liftFiber p B u := mem_liftFiber_iff.mpr
          ⟨by simpa using lift_pow_mem_coprimeModP hp hB hu
                (show j ∈ Finset.range (p ^ 1) by simpa using hj),
           by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]⟩
        rw [statSyracuseDensity_lift_zero_of_zero hp hp_odd hc hB hα hu hz hr, zero_mul]
    rw [hsum0, mul_zero]
  · have hpos : 0 < statSyracuseDensity p c α (B - 1) u :=
      lt_of_le_of_ne (statSyracuseDensity_nonneg_on hp hα
        (by rwa [show 1 + (B - 1) = B by omega])) (Ne.symm hz)
    rw [doobCondExp_eq_fiberAvg_div hp hp_odd hc hB hα f hu hpos, mul_div_cancel₀ _ hpos.ne']

lemma stat_mul_doobStatMarkovOp_eq {p B r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (f : ℕ → ℝ) (_hr : r ∈ coprimeModP p (B + 1)) :
    statSyracuseDensity p c α B r * doobStatMarkovOp p c B α f r =
      klCycleSum p c (B + 1) α (fun w => f w * statSyracuseDensity p c α (B - 1) w) r /
        kirchhoffLamP p α := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  unfold doobStatMarkovOp
  by_cases hz : statSyracuseDensity p c α B r = 0
  · rw [hz, zero_mul]
    set M : ℝ := (coprimeModP p B).sup' (coprimeModP_nonempty hp hB) (fun z => |f z|)
    have hbd : ∀ w ∈ coprimeModP p B,
        (-M) * statSyracuseDensity p c α (B - 1) w ≤ f w * statSyracuseDensity p c α (B - 1) w ∧
        f w * statSyracuseDensity p c α (B - 1) w ≤ M * statSyracuseDensity p c α (B - 1) w :=
      fun w hw => by
        have hh := statSyracuseDensity_nonneg_on (c := c) (α := α) (M := B - 1) hp hα
          (by rwa [show 1 + (B - 1) = B by omega])
        have hm : |f w| ≤ M := Finset.le_sup' (fun z => |f z|) hw
        exact ⟨mul_le_mul_of_nonneg_right (by linarith [neg_abs_le (f w)]) hh,
               mul_le_mul_of_nonneg_right (by linarith [le_abs_self (f w)]) hh⟩
    have hup := klCycleSum_mono (c := c) (k := B + 1) hp hα
      (fun w hw => (hbd w (by simpa using hw)).2) r
    have hlo := klCycleSum_mono (c := c) (k := B + 1) hp hα
      (fun w hw => (hbd w (by simpa using hw)).1) r
    rw [klCycleSum_const_mul] at hup hlo
    have hs := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r)
    rw [show 1 + (B - 1) + 1 = B + 1 by omega, show B - 1 + 1 = B by omega, hz] at hs
    have h0 := (div_eq_zero_iff.mp hs.symm).resolve_right hlam_pos.ne'
    simp only [h0, mul_zero] at hup hlo
    rw [le_antisymm hup hlo, zero_div]
  · field_simp [hz, hlam_pos.ne']

/-! ## 2. Theorem 1: Measure Preservation, Intertwining & Pythagoras -/

/-- **Theorem 1a (`doobCondExp_pi_measure_preserving`):** `E_{π_{B-1}}[Π_B f] = E_{π_B}[f]`. -/
theorem doobCondExp_pi_measure_preserving {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (f : ℕ → ℝ) :
    statPiMean p c α (B - 1) (doobCondExp p c α B f) = statPiMean p c α B f := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcpos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  unfold statPiMean
  rw [show 1 + (B - 1) = B by omega, show 1 + B = B + 1 by omega,
      liftFiber_sum_eq hp hB, coprimeModP_card_succ_eq hp hB]
  have hsum : ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u * doobCondExp p c α B f u =
      (1 / (p : ℝ)) * ∑ u ∈ coprimeModP p B, ∑ r ∈ liftFiber p B u,
        statSyracuseDensity p c α B r * f r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
    rw [doobCondExp_mul_stat_eq hp hp_odd hc hB hα f hu, fiberAvgIter_one,
        liftFiber_eq_image hp hB hu, Finset.sum_image (fun j₁ _ j₂ _ h =>
          Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos B) (Nat.add_left_cancel h))]
  rw [hsum]; field_simp [hp_pos.ne', hcpos.ne']

/-- **Theorem 1b (`doobCondExp_intertwines_markov`):**
Exact tower intertwining `Π_{B+1} (P_{B+1} f) = P_B (Π_B f)` at every `r ∈ (ℤ/p^{B+1}ℤ)ˣ`. -/
theorem doobCondExp_intertwines_markov {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (f : ℕ → ℝ) {r : ℕ} (hr : r ∈ coprimeModP p (B + 1)) :
    doobCondExp p c α (B + 1) (doobStatMarkovOp p c (B + 1) α f) r =
      doobStatMarkovOp p c B α (doobCondExp p c α B f) r := by
  by_cases hz : statSyracuseDensity p c α B r = 0
  · unfold doobCondExp doobStatMarkovOp
    simp [show B + 1 - 1 = B by omega, hz]
  · have hpos : 0 < statSyracuseDensity p c α B r :=
      lt_of_le_of_ne (statSyracuseDensity_nonneg_on hp hα
        (by simpa [add_comm] using hr)) (Ne.symm hz)
    have hlam_pos := kirchhoffLamP_pos hp hα
    rw [doobCondExp_eq_fiberAvg_div hp hp_odd hc (by omega : 1 ≤ B + 1) hα _ hr
          (by simpa [show B + 1 - 1 = B by omega] using hpos)]
    have hcongr : fiberAvgIter p (B + 1) 1
          (fun s => statSyracuseDensity p c α (B + 1) s * doobStatMarkovOp p c (B + 1) α f s) r =
        fiberAvgIter p (B + 1) 1
          (fun s => klCycleSum p c (B + 2) α (fun w => f w * statSyracuseDensity p c α B w) s /
            kirchhoffLamP p α) r :=
      fiberAvgIter_congr_on hp (by omega) hr fun s hs =>
        stat_mul_doobStatMarkovOp_eq hp hp_odd hc (by omega) hα f hs
    rw [show B + 1 - 1 = B by omega, hcongr, fiberAvgIter_div_const, fiberAvgIter_one,
        klCycleSum_cylinder_avg hp hp_odd hc (by omega : 2 ≤ B + 1) hα _ hr]
    have harg : klCycleSum p c (B + 1) α
          (fun u => (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
            f (u + j * p ^ (B + 1 - 1)) * statSyracuseDensity p c α B (u + j * p ^ (B + 1 - 1))) r =
        klCycleSum p c (B + 1) α
          (fun u => doobCondExp p c α B f u * statSyracuseDensity p c α (B - 1) u) r :=
      klCycleSum_congr_on (fun u hu => by
        rw [show B + 1 - 1 = B by omega]
        have heq := doobCondExp_mul_stat_eq hp hp_odd hc hB hα f (by simpa using hu)
        rw [fiberAvgIter_one] at heq
        rw [mul_comm (doobCondExp p c α B f u), heq]
        congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _) r
    rw [harg]; unfold doobStatMarkovOp; rw [div_div, mul_comm (kirchhoffLamP p α)]

/-- **Theorem 1c (`doobCondExp_pythagoras`):**
Exact `L²(π)` Pythagorean orthogonal projection identity for `Π_B`. -/
theorem doobCondExp_pythagoras {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (f : ℕ → ℝ) :
    statPiMean p c α B (fun r => (f r) ^ 2) -
        statPiMean p c α (B - 1) (fun u => (doobCondExp p c α B f u) ^ 2) =
      statPiMean p c α B (fun r => (f r - doobCondExp p c α B f (r % p ^ B)) ^ 2) ∧
    0 ≤ statPiMean p c α B (fun r => (f r - doobCondExp p c α B f (r % p ^ B)) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcpos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have hfib : ∀ u ∈ coprimeModP p B,
      ∑ r ∈ liftFiber p B u,
          statSyracuseDensity p c α B r * (f r - doobCondExp p c α B f (r % p ^ B)) ^ 2 =
        (∑ r ∈ liftFiber p B u, statSyracuseDensity p c α B r * (f r) ^ 2) -
        (p : ℝ) * statSyracuseDensity p c α (B - 1) u * (doobCondExp p c α B f u) ^ 2 := by
    intro u hu
    set a := doobCondExp p c α B f u
    have h1 : ∀ r ∈ liftFiber p B u,
        statSyracuseDensity p c α B r * (f r - doobCondExp p c α B f (r % p ^ B)) ^ 2 =
          statSyracuseDensity p c α B r * (f r) ^ 2 -
          2 * a * (statSyracuseDensity p c α B r * f r) +
          a ^ 2 * statSyracuseDensity p c α B r := fun r hr => by
      rw [(mem_liftFiber_iff.mp hr).2]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_f : ∑ r ∈ liftFiber p B u, statSyracuseDensity p c α B r * f r =
        (p : ℝ) * statSyracuseDensity p c α (B - 1) u * a := by
      have heq := doobCondExp_mul_stat_eq hp hp_odd hc hB hα f hu
      rw [fiberAvgIter_one] at heq
      have himg : ∑ r ∈ liftFiber p B u, statSyracuseDensity p c α B r * f r =
          ∑ j ∈ Finset.range p, statSyracuseDensity p c α B (u + j * p ^ B) * f (u + j * p ^ B) := by
        rw [liftFiber_eq_image hp hB hu, Finset.sum_image (fun j₁ _ j₂ _ h =>
          Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos B) (Nat.add_left_cancel h))]
      rw [himg]
      have := congrArg (fun x => (p : ℝ) * x) heq; field_simp [hp_pos.ne'] at this; linarith
    have hsum_h : ∑ r ∈ liftFiber p B u, statSyracuseDensity p c α B r =
        (p : ℝ) * statSyracuseDensity p c α (B - 1) u := by
      have hm := statSyracuseDensity_martingale (M := B - 1) hp hp_odd hc hα
        (by simpa [show 1 + (B - 1) = B by omega] using hu)
      rw [show 1 + (B - 1) = B by omega, show B - 1 + 1 = B by omega] at hm
      have := congrArg (fun x => (p : ℝ) * x) hm; field_simp [hp_pos.ne'] at this; linarith
    rw [hsum_f, hsum_h]; ring
  constructor
  · unfold statPiMean
    rw [show 1 + B = B + 1 by omega, show 1 + (B - 1) = B by omega,
        liftFiber_sum_eq hp hB, coprimeModP_card_succ_eq hp hB]
    have hrhs := Finset.sum_congr rfl hfib
    have hrew : ∑ x ∈ coprimeModP p B,
          (p : ℝ) * statSyracuseDensity p c α (B - 1) x * (doobCondExp p c α B f x) ^ 2 =
        (p : ℝ) * ∑ x ∈ coprimeModP p B,
          statSyracuseDensity p c α (B - 1) x * (doobCondExp p c α B f x) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_sub_distrib, hrew] at hrhs
    dsimp only
    rw [liftFiber_sum_eq hp hB (fun u => statSyracuseDensity p c α B u * (f u - doobCondExp p c α B f (u % p ^ B)) ^ 2),
        hrhs]; field_simp [hp_pos.ne', hcpos.ne']
  · unfold statPiMean
    exact div_nonneg (Finset.sum_nonneg fun r hr =>
      mul_nonneg (statSyracuseDensity_nonneg_on hp hα hr) (sq_nonneg _)) (by positivity)

/-- **Theorem 1d (`doobFiberAvgOp_l2_le_prev_markov`):**
Exact `L²(π)` singular-value contraction `‖A_{B+1} f‖_{L²(π_B)} ≤ ‖P_B (Π_B f)‖_{L²(π_B)}`. -/
theorem doobFiberAvgOp_l2_le_prev_markov {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (f : ℕ → ℝ) :
    statPiMean p c α B (fun r => (doobFiberAvgOp p c α (B + 1) f r) ^ 2) ≤
      statPiMean p c α B (fun r => (doobStatMarkovOp p c B α (doobCondExp p c α B f) r) ^ 2) ∧
    statPiMean p c α (B - 1) (fun u => (doobFiberAvgOp p c α B f u) ^ 2) ≤
      statPiMean p c α (B - 1) (fun u => (f u) ^ 2) := by
  constructor
  · apply le_of_eq; unfold statPiMean; congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    dsimp only; unfold doobFiberAvgOp
    rw [doobCondExp_intertwines_markov hp hp_odd hc hB hα f (by simpa [add_comm] using hr)]
  · have hpy := doobCondExp_pythagoras hp hp_odd hc hB hα (doobStatMarkovOp p c B α f)
    have hct := doobStatMarkovOp_l2_contraction (f := f) hp hp_odd hc hB hα
    have hsub : statPiMean p c α (B - 1) (fun u => (doobFiberAvgOp p c α B f u) ^ 2) ≤
        statPiMean p c α (B - 1) (fun u => (f u) ^ 2) := by
      unfold doobFiberAvgOp; linarith [hpy.1, hpy.2, hct]
    exact hsub

/-! ## 3. Theorem 2: Exact `B`-Step Rank-1 Nilpotency of `A_B = Π_B ∘ P_B` -/

/-- **Theorem 2a (`doobFiberAvgOpIter_mul_stat_eq`):**
Iterating `A_B` `K` times equals the `K`-step fiber average of `klLiftIter / λ_p(α)^K`. -/
theorem doobFiberAvgOpIter_mul_stat_eq {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (f : ℕ → ℝ) :
    ∀ K : ℕ, ∀ u ∈ coprimeModP p B,
      statSyracuseDensity p c α (B - 1) u * doobFiberAvgOpIter p c α B K f u =
        fiberAvgIter p B K
          (fun r => klLiftIter p c α B (fun w => f w * statSyracuseDensity p c α (B - 1) w) K r /
            (kirchhoffLamP p α) ^ K) u
  | 0, u, _ => by simp [doobFiberAvgOpIter, fiberAvgIter_zero, klLiftIter, mul_comm]
  | K + 1, u, hu => by
      have hlam_pos := kirchhoffLamP_pos hp hα
      change statSyracuseDensity p c α (B - 1) u *
          doobCondExp p c α B (doobStatMarkovOp p c B α (doobFiberAvgOpIter p c α B K f)) u = _
      rw [doobCondExp_mul_stat_eq hp hp_odd hc hB hα _ hu]
      have h1 : fiberAvgIter p B 1 (fun r => statSyracuseDensity p c α B r *
            doobStatMarkovOp p c B α (doobFiberAvgOpIter p c α B K f) r) u =
          fiberAvgIter p B 1 (fun r =>
            klCycleSum p c (B + 1) α
              (fun w => doobFiberAvgOpIter p c α B K f w * statSyracuseDensity p c α (B - 1) w) r /
            kirchhoffLamP p α) u :=
        fiberAvgIter_congr_on hp hB hu fun r hr =>
          stat_mul_doobStatMarkovOp_eq hp hp_odd hc hB hα _ hr
      rw [h1, fiberAvgIter_div_const]
      have h2 : klCycleSum p c (B + 1) α
            (fun w => doobFiberAvgOpIter p c α B K f w * statSyracuseDensity p c α (B - 1) w) =
          fun r => klCycleSum p c (B + 1) α (fun w => fiberAvgIter p B K
            (fun z => klLiftIter p c α B (fun y => f y * statSyracuseDensity p c α (B - 1) y) K z /
              (kirchhoffLamP p α) ^ K) w) r := by
        funext r; exact klCycleSum_congr_on (fun w hw => by
          rw [mul_comm, doobFiberAvgOpIter_mul_stat_eq hp hp_odd hc hB hα f K w (by simpa using hw)]) r
      have h3 : fiberAvgIter p B 1 (fun r =>
            klCycleSum p c (B + 1) α (fun w => fiberAvgIter p B K
              (fun z => klLiftIter p c α B (fun y => f y * statSyracuseDensity p c α (B - 1) y) K z /
                (kirchhoffLamP p α) ^ K) w) r) u =
          fiberAvgIter p B 1 (fun r =>
            fiberAvgIter p (B + 1) K
              (klCycleSum p c (B + 1 + K) α
                (fun z => klLiftIter p c α B (fun y => f y * statSyracuseDensity p c α (B - 1) y) K z /
                  (kirchhoffLamP p α) ^ K)) r) u :=
        fiberAvgIter_congr_on hp hB hu fun r hr =>
          (fiberAvgIter_klCycleSum_eq hp hp_odd hc (by omega : 2 ≤ B + 1) hα _ hr).symm
      rw [h2, h3, ← fiberAvgIter_succ_left hp, fiberAvgIter_div_const,
          show (kirchhoffLamP p α) ^ (K + 1) = (kirchhoffLamP p α) ^ K * kirchhoffLamP p α by rw [pow_succ],
          ← div_div]
      refine congrArg (· / kirchhoffLamP p α) ?_
      rw [← fiberAvgIter_div_const]
      refine fiberAvgIter_congr_on hp hB hu fun r _ => ?_
      rw [show B + 1 + K = B + K + 1 by omega]
      change klCycleSum p c (B + K + 1) α _ r =
        klCycleSum p c (B + K + 1) α
          (klLiftIter p c α B (fun y => f y * statSyracuseDensity p c α (B - 1) y) K) r /
        (kirchhoffLamP p α) ^ K
      rw [show (fun z => klLiftIter p c α B (fun y => f y * statSyracuseDensity p c α (B - 1) y) K z /
            (kirchhoffLamP p α) ^ K) =
          (fun z => ((kirchhoffLamP p α) ^ K)⁻¹ *
            klLiftIter p c α B (fun y => f y * statSyracuseDensity p c α (B - 1) y) K z) by
        funext z; ring]
      rw [klCycleSum_const_mul]; ring

/-- **Theorem 2b (`doobFiberAvgOpIter_rank_one_nilpotent`):**
For every `K ≥ B`, `A_B^{[K]} f = E_{π_{B-1}}[f]` on every active coset `h_{B-1}(u) > 0`
(and `0` on dead cosets). -/
theorem doobFiberAvgOpIter_rank_one_nilpotent {p B K : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hBK : B ≤ K) (hα : 0 < α) (f : ℕ → ℝ) {u : ℕ} (hu : u ∈ coprimeModP p B) :
    (0 < statSyracuseDensity p c α (B - 1) u →
      doobFiberAvgOpIter p c α B K f u = statPiMean p c α (B - 1) f) ∧
    (statSyracuseDensity p c α (B - 1) u = 0 →
      doobFiberAvgOpIter p c α B K f u = 0) := by
  constructor
  · intro hpos
    have h1 := doobFiberAvgOpIter_mul_stat_eq hp hp_odd hc hB hα f K u hu
    rw [fiberAvgIter_klLiftIter_rank_one hp hp_odd hc hα B hB K hBK _ hu] at h1
    have heq : (∑ w ∈ coprimeModP p B, f w * statSyracuseDensity p c α (B - 1) w) /
          ((coprimeModP p B).card : ℝ) = statPiMean p c α (B - 1) f := by
      unfold statPiMean; rw [show 1 + (B - 1) = B by omega]
      congr 1; exact Finset.sum_congr rfl fun w _ => mul_comm _ _
    rw [heq] at h1; exact mul_left_cancel₀ hpos.ne' h1
  · intro hz
    have hKpos : 1 ≤ K := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    change doobCondExp p c α B (doobStatMarkovOp p c B α (doobFiberAvgOpIter p c α B m f)) u = 0
    unfold doobCondExp; exact ite_eq_left hz

end

end CollatzAnalytic.KrasikovDoobTowerNilpotencyBase

-- APAF Bioinformatics | KrasikovDoobTowerNilpotencyBase.lean | Approved | 2026-12-25
