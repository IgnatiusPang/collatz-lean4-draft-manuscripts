/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanDoobQuotientBase

/-!
# Doob `h`-Transform Desingularised Bellman Quotient & Step-Ratio Monotonicity (`#661` Core)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems across **all** odd primes `p ≥ 3`,
`p ∤ c`, `B ≥ 2`, `k ≥ 1`, and `α > 0` (zero `orderOf` hypothesis):

1. `doobBellmanMarkovOp_one`, `doobBellmanMarkovOp_inf_sup_bounds`, and
   `doob_h_transform_bellman_eq`: exact row-stochasticity and exact Doob `h`-transform
   Markov Bellman eigenpair equation for `q_B = v_B / h_{B-1}`.
2. `bellmanSyracuseQuotient_off_shell_mul2_eq` and
   `bellmanSyracuseQuotient_shell_convex_sandwich`: exact off-shell `×2`-invariance and
   exact on-shell convex-combination sandwich with weights `w_even + w_odd = 1`.
3. `bellman_rho_between_step_ratio_extrema` and `bellman_rho_ge_minSyracuseStepRatio`:
   exact fiber-step-ratio eigenvalue pinch via `fiberMinStepRatio`.
4. `step_ratio_sup_root_tendsto_fekete`: exact convergence
   `(⨆ B, minSyracuseStepRatio p c α B.1 k)^{1/k} → feketeKrasikovFloor p α`.
5. Principal declaration `#661`:
   `krasikov_bellman_doob_quotient_and_step_ratio_monotonicity_core`.
-/

namespace CollatzAnalytic.KrasikovBellmanDoobQuotientAndStepRatioMonotonicityCore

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

/-! ## 1. Definitions: Quotient, Doob Markov Operator, Shell Weights & Fiber Min Ratio -/

/-- Desingularised Bellman quotient `q_B(u) = v_B(u) / h_{B-1}(u)`. -/
def bellmanSyracuseQuotient (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) (u : ℕ) : ℝ :=
  v u / normalizedSyracuseDensity p c α (B - 1) u

/-- Doob `h`-transform row-stochastic Markov operator `P_{B+1}`. -/
def doobBellmanMarkovOp (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  klCycleSum p c (B + 1) α (fun w => f w * normalizedSyracuseDensity p c α (B - 1) w) r /
    (kirchhoffLamP p α * normalizedSyracuseDensity p c α B r)

/-- On-shell even convex weight `2^{-α} h_{B-1}(2z) / h_{B-1}(z)`. -/
def syracuseShellEvenWeight (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (z : ℕ) : ℝ :=
  (2 : ℝ) ^ (-α) * normalizedSyracuseDensity p c α (B - 1) (mul2PowP p B 1 z) /
    normalizedSyracuseDensity p c α (B - 1) z

/-- On-shell odd convex weight `((p/2)^α / λ_p(α)) h_{B-2}(y) / h_{B-1}(oddChild(y))`. -/
def syracuseShellOddWeight (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (y : ℕ) : ℝ :=
  (((p : ℝ) / 2) ^ α / kirchhoffLamP p α) * normalizedSyracuseDensity p c α (B - 2) y /
    normalizedSyracuseDensity p c α (B - 1) (oddChildModP p c B y)

/-- Minimum of the 1-step Syracuse density ratio `γ_{B,1}` on `liftFiber p B u`. -/
def fiberMinStepRatio (p : ℕ) (c : ℤ) (α : ℝ) (B u : ℕ) : ℝ :=
  if h : (liftFiber p B u).Nonempty then
    (liftFiber p B u).inf' h (syracuseStepRatio p c α B 1)
  else 0

lemma fiberMinStepRatio_eq_inf' {p B u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hu : u ∈ coprimeModP p B) :
    fiberMinStepRatio p c α B u =
      (liftFiber p B u).inf' (liftFiber_nonempty hp hB hu) (syracuseStepRatio p c α B 1) :=
  dite_eq_left (liftFiber_nonempty hp hB hu)

/-! ## 2. Theorem 4: Row-Stochasticity & Exact Doob `h`-Transform Bellman Equation -/

lemma doobBellmanMarkovOp_one {p B r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α)
    (hposB : 0 < normalizedSyracuseDensity p c α B r) :
    doobBellmanMarkovOp p c B α (fun _ => 1) r = 1 := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  unfold doobBellmanMarkovOp
  have hsucc := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r)
  rw [show B - 1 + 1 = B by omega, show 1 + (B - 1) + 1 = B + 1 by omega] at hsucc
  have hkl_eq : klCycleSum p c (B + 1) α (normalizedSyracuseDensity p c α (B - 1)) r =
      kirchhoffLamP p α * normalizedSyracuseDensity p c α B r := by
    field_simp [hlam_pos.ne'] at hsucc ⊢; linarith
  have hfun : (fun w => (1 : ℝ) * normalizedSyracuseDensity p c α (B - 1) w) =
      normalizedSyracuseDensity p c α (B - 1) := by funext w; ring
  rw [hfun, hkl_eq]
  field_simp [hlam_pos.ne', hposB.ne']

lemma doobBellmanMarkovOp_inf_sup_bounds {p B r : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α)
    (hposB : 0 < normalizedSyracuseDensity p c α B r) :
    let hneB := coprimeModP_nonempty hp hB
    (coprimeModP p B).inf' hneB f ≤ doobBellmanMarkovOp p c B α f r ∧
    doobBellmanMarkovOp p c B α f r ≤ (coprimeModP p B).sup' hneB f := by
  intro hneB
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hden_pos : 0 < kirchhoffLamP p α * normalizedSyracuseDensity p c α B r :=
    mul_pos hlam_pos hposB
  have hkl_eq : klCycleSum p c (B + 1) α (normalizedSyracuseDensity p c α (B - 1)) r =
      kirchhoffLamP p α * normalizedSyracuseDensity p c α B r := by
    have hsucc := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r)
    rw [show B - 1 + 1 = B by omega, show 1 + (B - 1) + 1 = B + 1 by omega] at hsucc
    field_simp [hlam_pos.ne'] at hsucc ⊢; linarith
  have hnn : ∀ w ∈ coprimeModP p (B + 1 - 1), 0 ≤ normalizedSyracuseDensity p c α (B - 1) w :=
    fun w hw => normalizedSyracuseDensity_nonneg_on hp hα
      (by simpa [show 1 + (B - 1) = B by omega] using hw)
  constructor
  · unfold doobBellmanMarkovOp
    rw [le_div_iff₀ hden_pos, ← hkl_eq, ← klCycleSum_const_mul]
    exact klCycleSum_mono hp hα (fun w hw =>
      mul_le_mul_of_nonneg_right (Finset.inf'_le f (by simpa using hw)) (hnn w hw)) r
  · unfold doobBellmanMarkovOp
    rw [div_le_iff₀ hden_pos, ← hkl_eq, ← klCycleSum_const_mul]
    exact klCycleSum_mono hp hα (fun w hw =>
      mul_le_mul_of_nonneg_right (Finset.le_sup' f (by simpa using hw)) (hnn w hw)) r

/-- **Theorem 4 (`doob_h_transform_bellman_eq`):**
Exact desingularised Doob `h`-transform Markov Bellman eigenpair equation for `q_B = v_B / h_{B-1}`. -/
theorem doob_h_transform_bellman_eq {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    let q := bellmanSyracuseQuotient p c B α v
    let ρ := μ / kirchhoffLamP p α
    (∀ u ∈ coprimeModP p B, ∀ r ∈ liftFiber p B u,
      ρ * q u ≤ syracuseStepRatio p c α B 1 r * doobBellmanMarkovOp p c B α q r) ∧
    (∀ u ∈ coprimeModP p B, ∃ r ∈ liftFiber p B u,
      ρ * q u = syracuseStepRatio p c α B 1 r * doobBellmanMarkovOp p c B α q r) := by
  intro q ρ
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hpos := normalizedSyracuseDensity_pos_of_bellman_eigenpair hp hp_odd hc hB hα heig
  have hprod_eq : ∀ u ∈ coprimeModP p B, ∀ r ∈ liftFiber p B u,
      syracuseStepRatio p c α B 1 r * doobBellmanMarkovOp p c B α q r =
        klCycleSum p c (B + 1) α v r /
          (kirchhoffLamP p α * normalizedSyracuseDensity p c α (B - 1) u) := by
    intro u hu r hr
    rcases mem_liftFiber_iff.mp hr with ⟨hr_mem, hrm⟩
    have hhu_pos : 0 < normalizedSyracuseDensity p c α (B - 1) u :=
      hpos (B - 1) (by omega) u (by simpa [show 1 + (B - 1) = B by omega] using hu)
    have hhr_pos : 0 < normalizedSyracuseDensity p c α B r :=
      hpos B le_rfl r (by simpa [add_comm] using hr_mem)
    have hcongr : klCycleSum p c (B + 1) α (fun w => q w * normalizedSyracuseDensity p c α (B - 1) w) r =
        klCycleSum p c (B + 1) α v r :=
      klCycleSum_congr_on (fun w hw => by
        have hwm : w ∈ coprimeModP p B := by simpa using hw
        have hw_pos := hpos (B - 1) (by omega) w (by simpa [show 1 + (B - 1) = B by omega] using hwm)
        dsimp only [q, bellmanSyracuseQuotient]
        exact div_mul_cancel₀ (v w) hw_pos.ne') r
    unfold syracuseStepRatio doobBellmanMarkovOp
    rw [show B + 1 - 1 = B by omega, hrm, hcongr]
    field_simp [hlam_pos.ne', hhu_pos.ne', hhr_pos.ne']
  have hlhs_eq : ∀ u ∈ coprimeModP p B,
      ρ * q u = (μ * v u) / (kirchhoffLamP p α * normalizedSyracuseDensity p c α (B - 1) u) := by
    intro u _; dsimp only [ρ, q, bellmanSyracuseQuotient]; ring
  constructor
  · intro u hu r hr
    have hhu_pos : 0 < normalizedSyracuseDensity p c α (B - 1) u :=
      hpos (B - 1) (by omega) u (by simpa [show 1 + (B - 1) = B by omega] using hu)
    rw [hlhs_eq u hu, hprod_eq u hu r hr]
    exact div_le_div_of_nonneg_right (heig.2.2.1 u hu r hr) (mul_pos hlam_pos hhu_pos).le
  · intro u hu
    rcases heig.2.2.2 u hu with ⟨r, hr, hreq⟩
    exact ⟨r, hr, by rw [hlhs_eq u hu, hprod_eq u hu r hr, hreq]⟩

/-! ## 3. Theorem 5: Off-Shell `×2`-Invariance & On-Shell Convex-Combination Sandwich -/

/-- **Theorem 5a (`bellmanSyracuseQuotient_off_shell_mul2_eq`):**
Exact `×2`-invariance of `q_B = v_B / h_{B-1}` on the `(p - 1) / p` off-shell complement. -/
theorem bellmanSyracuseQuotient_off_shell_mul2_eq {p B u : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hu : u ∈ coprimeModP p B) (hu_off : u ∉ oddChildLevel2Shell p c (B - 1)) :
    bellmanSyracuseQuotient p c B α v u =
      bellmanSyracuseQuotient p c B α v (mul2PowP p B 1 u) := by
  have hpos := normalizedSyracuseDensity_pos_of_bellman_eigenpair hp hp_odd hc hB hα heig
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hv_eq := bellman_eigenvector_off_shell_mul2_eq hp hp_odd hc hB hα heig hu hu_off
  have hkl_h : normalizedSyracuseDensity p c α (B - 1) u =
      (2 : ℝ) ^ (-α) * normalizedSyracuseDensity p c α (B - 1) (mul2PowP p B 1 u) := by
    have hrec := klCycleSum_two_map_recurrence (c := c) (f := normalizedSyracuseDensity p c α (B - 2))
      hp hp_odd (by omega : 1 ≤ B) hα hu
    have hdu := dualCP_eq_zero_of_not_mem_shell (c := c) (v := normalizedSyracuseDensity p c α (B - 2))
      hp hp_odd hc (B := B - 1) (by omega) hu_off
    rw [show B - 1 + 1 = B by omega] at hdu
    rw [hdu, mul_zero, add_zero] at hrec
    have h1 := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 2) (r := u)
    have h2 := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 2) (r := mul2PowP p B 1 u)
    rw [show B - 2 + 1 = B - 1 by omega, show 1 + (B - 2) + 1 = B by omega] at h1 h2
    rw [h1, h2, hrec]; ring
  have h2u : mul2PowP p B 1 u ∈ coprimeModP p B := mul2PowP_mem hp hp_odd (by omega) hu
  have hh2_pos : 0 < normalizedSyracuseDensity p c α (B - 1) (mul2PowP p B 1 u) :=
    hpos (B - 1) (by omega) _ (by simpa [show 1 + (B - 1) = B by omega] using h2u)
  have hq_ne : (2 : ℝ) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  unfold bellmanSyracuseQuotient
  rw [hv_eq, hkl_h, mul_div_mul_left _ _ hq_ne]

/-- **Theorem 5b (`bellmanSyracuseQuotient_shell_convex_sandwich`):**
On `z = oddChildModP p c B y` (`y ∈ C_{B-1}`), `w_even + w_odd = 1` with positive weights and
`q_B(z)` lies inside the exact convex combination of `q_B(2z)` and the fiber extrema of
`γ_{B-1, 1} * q_B / ρ`. -/
theorem bellmanSyracuseQuotient_shell_convex_sandwich
    {p B y : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hy : y ∈ coprimeModP p (B - 1)) :
    let q := bellmanSyracuseQuotient p c B α v
    let ρ := μ / kirchhoffLamP p α
    let z := oddChildModP p c B y
    let we := syracuseShellEvenWeight p c B α z
    let wo := syracuseShellOddWeight p c B α y
    let hne := liftFiber_nonempty hp (by omega : 1 ≤ B - 1) hy
    0 < we ∧ 0 < wo ∧ we + wo = 1 ∧
    we * q (mul2PowP p B 1 z) +
        (wo / ρ) * (liftFiber p (B - 1) y).inf' hne
          (fun r => syracuseStepRatio p c α (B - 1) 1 r * q r) ≤ q z ∧
    q z ≤ we * q (mul2PowP p B 1 z) +
        (wo / ρ) * (liftFiber p (B - 1) y).sup' hne
          (fun r => syracuseStepRatio p c α (B - 1) 1 r * q r) := by
  intro q ρ z we wo hne
  have hpos := normalizedSyracuseDensity_pos_of_bellman_eigenpair hp hp_odd hc hB hα heig
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hrho_pos : 0 < ρ := div_pos heig.1 hlam_pos
  have hz : z ∈ coprimeModP p B := oddChildModP_mem hp hp_odd hc (by omega)
  have h2z : mul2PowP p B 1 z ∈ coprimeModP p B := mul2PowP_mem hp hp_odd (by omega) hz
  have hz_pos := hpos (B - 1) (by omega) z (by simpa [show 1 + (B - 1) = B by omega] using hz)
  have h2z_pos := hpos (B - 1) (by omega) _ (by simpa [show 1 + (B - 1) = B by omega] using h2z)
  have hy_pos := hpos (B - 2) (by omega) y (by simpa [show 1 + (B - 2) = B - 1 by omega] using hy)
  have hwe_pos : 0 < we := div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) h2z_pos) hz_pos
  have hwo_pos : 0 < wo := div_pos
    (mul_pos (div_pos (Real.rpow_pos_of_pos (by have := hp.pos; positivity) _) hlam_pos) hy_pos) hz_pos
  have hw_sum : we + wo = 1 := by
    have hrec := klCycleSum_two_map_recurrence (c := c) (f := normalizedSyracuseDensity p c α (B - 2))
      hp hp_odd (by omega : 1 ≤ B) hα hz
    have hdu := dualCP_oddChildModP_eq (c := c) (v := normalizedSyracuseDensity p c α (B - 2))
      hp hp_odd (B := B - 1) (by omega) hy
    rw [show B - 1 + 1 = B by omega] at hdu
    rw [hdu] at hrec
    have h1 := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 2) (r := z)
    have h2 := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 2) (r := mul2PowP p B 1 z)
    rw [show B - 2 + 1 = B - 1 by omega, show 1 + (B - 2) + 1 = B by omega] at h1 h2
    have hz_rec : normalizedSyracuseDensity p c α (B - 1) z =
        (2 : ℝ) ^ (-α) * normalizedSyracuseDensity p c α (B - 1) (mul2PowP p B 1 z) +
          (((p : ℝ) / 2) ^ α / kirchhoffLamP p α) * normalizedSyracuseDensity p c α (B - 2) y := by
      rw [h1, h2, hrec]; ring
    dsimp only [we, wo, z, syracuseShellEvenWeight, syracuseShellOddWeight]
    field_simp [hz_pos.ne', hlam_pos.ne']
    have hmul := congrArg (· * kirchhoffLamP p α) hz_rec
    field_simp [hlam_pos.ne'] at hmul
    have hz_pos' : 0 < normalizedSyracuseDensity p c α (B - 1) (oddChildModP p c B y) := hz_pos
    rw [div_eq_iff hz_pos'.ne']
    dsimp only [z] at hmul
    linarith [hmul]
  have hgq : ∀ r ∈ liftFiber p (B - 1) y,
      syracuseStepRatio p c α (B - 1) 1 r * q r =
        v r / normalizedSyracuseDensity p c α (B - 2) y := by
    intro r hr
    rcases mem_liftFiber_iff.mp hr with ⟨hr_mem, hrm⟩
    have hrB : r ∈ coprimeModP p B := by simpa [show B - 1 + 1 = B by omega] using hr_mem
    have hhr_pos := hpos (B - 1) (by omega) r (by simpa [show 1 + (B - 1) = B by omega] using hrB)
    dsimp only [q]
    unfold syracuseStepRatio bellmanSyracuseQuotient
    rw [show B - 1 + 1 - 1 = B - 1 by omega, show B - 1 - 1 = B - 2 by omega, hrm]
    field_simp [hhr_pos.ne', hy_pos.ne']
  have hs := bellman_eigenvector_shell_two_map_sandwich hp hp_odd hc hB hα heig hy
  have hdiv_pos : 0 < μ * normalizedSyracuseDensity p c α (B - 1) z := mul_pos heig.1 hz_pos
  have hscale_lo : (liftFiber p (B - 1) y).inf' hne (fun r => syracuseStepRatio p c α (B - 1) 1 r * q r) =
      (liftFiber p (B - 1) y).inf' hne v / normalizedSyracuseDensity p c α (B - 2) y := by
    rw [Finset.inf'_congr hne rfl hgq]
    refine le_antisymm ?_ ?_
    · rcases Finset.exists_mem_eq_inf' hne v with ⟨r, hr, hreq⟩
      exact (Finset.inf'_le _ hr).trans_eq (by rw [hreq])
    · refine Finset.le_inf' _ _ fun r hr =>
        div_le_div_of_nonneg_right (Finset.inf'_le v hr) hy_pos.le
  have hscale_hi : (liftFiber p (B - 1) y).sup' hne (fun r => syracuseStepRatio p c α (B - 1) 1 r * q r) =
      (liftFiber p (B - 1) y).sup' hne v / normalizedSyracuseDensity p c α (B - 2) y := by
    rw [Finset.sup'_congr hne rfl hgq]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun r hr =>
        div_le_div_of_nonneg_right (Finset.le_sup' v hr) hy_pos.le
    · rcases Finset.exists_mem_eq_sup' hne v with ⟨r, hr, hreq⟩
      exact (by rw [hreq] : _ = _).le.trans (Finset.le_sup' _ hr)
  refine ⟨hwe_pos, hwo_pos, hw_sum, ?_, ?_⟩
  · rw [hscale_lo]
    have h1 := div_le_div_of_nonneg_right hs.1 hdiv_pos.le
    have hlhs : ((2 : ℝ) ^ (-α) * μ * v (mul2PowP p B 1 z) +
          ((p : ℝ) / 2) ^ α * (liftFiber p (B - 1) y).inf' hne v) /
        (μ * normalizedSyracuseDensity p c α (B - 1) z) =
        we * q (mul2PowP p B 1 z) + (wo / ρ) * ((liftFiber p (B - 1) y).inf' hne v /
          normalizedSyracuseDensity p c α (B - 2) y) := by
      dsimp only [we, wo, ρ, q, z, syracuseShellEvenWeight, syracuseShellOddWeight, bellmanSyracuseQuotient]
      field_simp [heig.1.ne', hlam_pos.ne', hz_pos.ne', h2z_pos.ne', hy_pos.ne']
      rw [mul_div_cancel_right₀ _ h2z_pos.ne']
    have hrhs : (μ * v z) / (μ * normalizedSyracuseDensity p c α (B - 1) z) = q z := by
      dsimp only [q, bellmanSyracuseQuotient]; field_simp [heig.1.ne', hz_pos.ne']
    linarith [h1, hlhs, hrhs]
  · rw [hscale_hi]
    have h2 := div_le_div_of_nonneg_right hs.2 hdiv_pos.le
    have hlhs : (μ * v z) / (μ * normalizedSyracuseDensity p c α (B - 1) z) = q z := by
      dsimp only [q, bellmanSyracuseQuotient]; field_simp [heig.1.ne', hz_pos.ne']
    have hrhs : ((2 : ℝ) ^ (-α) * μ * v (mul2PowP p B 1 z) +
          ((p : ℝ) / 2) ^ α * (liftFiber p (B - 1) y).sup' hne v) /
        (μ * normalizedSyracuseDensity p c α (B - 1) z) =
        we * q (mul2PowP p B 1 z) + (wo / ρ) * ((liftFiber p (B - 1) y).sup' hne v /
          normalizedSyracuseDensity p c α (B - 2) y) := by
      dsimp only [we, wo, ρ, q, z, syracuseShellEvenWeight, syracuseShellOddWeight, bellmanSyracuseQuotient]
      field_simp [heig.1.ne', hlam_pos.ne', hz_pos.ne', h2z_pos.ne', hy_pos.ne']
      rw [mul_div_cancel_right₀ _ h2z_pos.ne']
    linarith [h2, hlhs, hrhs]

/-! ## 4. Theorem 6: Exact Fiber-Step-Ratio Eigenvalue Pinch -/

/-- **Theorem 6a (`bellman_rho_between_step_ratio_extrema`):**
At any minimiser `u_min` and maximiser `u_max` of `q_B = v_B / h_{B-1}` on `C_B`,
`minSyracuseStepRatio ≤ fiberMinStepRatio u_min ≤ ρ ≤ fiberMinStepRatio u_max ≤ max_u fiberMinStepRatio u`. -/
theorem bellman_rho_between_step_ratio_extrema
    {p B u_min u_max : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (humin : u_min ∈ coprimeModP p B) (humax : u_max ∈ coprimeModP p B)
    (hmin_eq : bellmanSyracuseQuotient p c B α v u_min =
      (coprimeModP p B).inf' (coprimeModP_nonempty hp (by omega)) (bellmanSyracuseQuotient p c B α v))
    (hmax_eq : bellmanSyracuseQuotient p c B α v u_max =
      (coprimeModP p B).sup' (coprimeModP_nonempty hp (by omega)) (bellmanSyracuseQuotient p c B α v)) :
    let hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
    minSyracuseStepRatio p c α B 1 ≤ fiberMinStepRatio p c α B u_min ∧
    fiberMinStepRatio p c α B u_min ≤ μ / kirchhoffLamP p α ∧
    μ / kirchhoffLamP p α ≤ fiberMinStepRatio p c α B u_max ∧
    fiberMinStepRatio p c α B u_max ≤ (coprimeModP p B).sup' hneB (fiberMinStepRatio p c α B) := by
  intro hneB
  set q := bellmanSyracuseQuotient p c B α v
  set ρ := μ / kirchhoffLamP p α
  have hpos := normalizedSyracuseDensity_pos_of_bellman_eigenpair hp hp_odd hc hB hα heig
  have hqmin_pos : 0 < q u_min := div_pos (heig.2.1 u_min humin)
    (hpos (B - 1) (by omega) u_min (by simpa [show 1 + (B - 1) = B by omega] using humin))
  have hqmax_pos : 0 < q u_max := div_pos (heig.2.1 u_max humax)
    (hpos (B - 1) (by omega) u_max (by simpa [show 1 + (B - 1) = B by omega] using humax))
  have hdoob := doob_h_transform_bellman_eq hp hp_odd hc hB hα heig
  refine ⟨?_, ?_, ?_, Finset.le_sup' (fiberMinStepRatio p c α B) humax⟩
  · rw [minSyracuseStepRatio_eq_inf' hp (by omega), fiberMinStepRatio_eq_inf' hp (by omega) humin]
    refine Finset.le_inf' _ _ fun r hr => Finset.inf'_le _ (mem_liftFiber_iff.mp hr).1
  · rcases hdoob.2 u_min humin with ⟨r, hr, hreq⟩
    have hhr_pos := hpos B le_rfl r (by simpa [add_comm] using (mem_liftFiber_iff.mp hr).1)
    have hPq_ge : q u_min ≤ doobBellmanMarkovOp p c B α q r :=
      hmin_eq.le.trans (doobBellmanMarkovOp_inf_sup_bounds hp (by omega) hα hhr_pos (f := q)).1
    have hγ_nn : 0 ≤ syracuseStepRatio p c α B 1 r :=
      div_nonneg hhr_pos.le (hpos (B - 1) (by omega) (r % p ^ B) (by
        rw [show 1 + (B - 1) = B by omega, (mem_liftFiber_iff.mp hr).2]; exact humin)).le
    have h1 : syracuseStepRatio p c α B 1 r * q u_min ≤ ρ * q u_min := by
      rw [hreq]; exact mul_le_mul_of_nonneg_left hPq_ge hγ_nn
    have h2 : syracuseStepRatio p c α B 1 r ≤ ρ := le_of_mul_le_mul_right h1 hqmin_pos
    rw [fiberMinStepRatio_eq_inf' hp (by omega) humin]
    exact (Finset.inf'_le _ hr).trans h2
  · rw [fiberMinStepRatio_eq_inf' hp (by omega) humax]
    refine Finset.le_inf' _ _ fun r hr => ?_
    have hhr_pos := hpos B le_rfl r (by simpa [add_comm] using (mem_liftFiber_iff.mp hr).1)
    have hPq_le : doobBellmanMarkovOp p c B α q r ≤ q u_max :=
      (doobBellmanMarkovOp_inf_sup_bounds hp (by omega) hα hhr_pos (f := q)).2.trans hmax_eq.symm.le
    have hγ_nn : 0 ≤ syracuseStepRatio p c α B 1 r :=
      div_nonneg hhr_pos.le (hpos (B - 1) (by omega) (r % p ^ B) (by
        rw [show 1 + (B - 1) = B by omega, (mem_liftFiber_iff.mp hr).2]; exact humax)).le
    have h1 : ρ * q u_max ≤ syracuseStepRatio p c α B 1 r * q u_max :=
      (hdoob.1 u_max humax r hr).trans (mul_le_mul_of_nonneg_left hPq_le hγ_nn)
    exact le_of_mul_le_mul_right h1 hqmax_pos

/-- **Theorem 6b (`bellman_rho_ge_minSyracuseStepRatio`):**
`minSyracuseDensity(1) ≤ minSyracuseStepRatio(B, 1) ≤ μ / λ_p(α) ≤ feketeKrasikovFloor p α`. -/
theorem bellman_rho_ge_minSyracuseStepRatio {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    minSyracuseDensity p c α 1 ≤ minSyracuseStepRatio p c α B 1 ∧
    minSyracuseStepRatio p c α B 1 ≤ μ / kirchhoffLamP p α ∧
    μ / kirchhoffLamP p α ≤ feketeKrasikovFloor p α := by
  have hpos := normalizedSyracuseDensity_pos_of_bellman_eigenpair hp hp_odd hc hB hα heig
  have hmono : ∀ n, 1 ≤ n → n ≤ B → minSyracuseStepRatio p c α 1 1 ≤ minSyracuseStepRatio p c α n 1 := by
    intro n hn1 hnB
    induction n with
    | zero => omega
    | succ n ih =>
        cases n with
        | zero => exact le_rfl
        | succ n' =>
            exact (ih (by omega) (by omega)).trans
              (minSyracuseStepRatio_mono_step hp hp_odd hc (by omega) le_rfl hα
                (fun u hu => hpos n' (by omega) u (by simpa [show 1 + n' = n' + 1 by omega] using hu))
                (fun u hu => hpos (n' + 1) (by omega) u (by simpa [show 1 + (n' + 1) = n' + 1 + 1 by omega] using hu)))
  have hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
  rcases Finset.exists_mem_eq_inf' hneB (bellmanSyracuseQuotient p c B α v) with ⟨umin, humin, hmin_eq⟩
  rcases Finset.exists_mem_eq_sup' hneB (bellmanSyracuseQuotient p c B α v) with ⟨umax, humax, hmax_eq⟩
  have hpinch := bellman_rho_between_step_ratio_extrema hp hp_odd hc hB hα heig humin humax hmin_eq.symm hmax_eq.symm
  exact ⟨by rw [← minSyracuseStepRatio_one_eq]; exact hmono B (by omega) le_rfl,
         hpinch.1.trans hpinch.2.1,
         (min_div_mean_root_le_fekete hp hp_odd hc hB hα heig).2⟩

/-! ## 5. Theorem 7: Supremum-Root Convergence to `feketeKrasikovFloor` -/

/-- **Theorem 7 (`step_ratio_sup_root_tendsto_fekete`):**
Whenever `minSyracuseDensity p c α 1 > 0`,
`(⨆ B ≥ 1, minSyracuseStepRatio p c α B k)^{1/k} → feketeKrasikovFloor p α` as `k → ∞`. -/
theorem step_ratio_sup_root_tendsto_fekete {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hpos1 : 0 < minSyracuseDensity p c α 1) :
    Tendsto (fun k : ℕ =>
      (⨆ B : {B : ℕ // 1 ≤ B}, minSyracuseStepRatio p c α B.1 k) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (nhds (feketeKrasikovFloor p α)) := by
  have hpos_all : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p c α M := by
    intro M hM; induction M with
    | zero => omega
    | succ M ih =>
        cases M with
        | zero => exact hpos1
        | succ M' =>
            have hsm := minSyracuseDensity_supermult hp hp_odd hc hα (by omega : 1 ≤ M' + 1) le_rfl
            exact (mul_pos (ih (by omega)) hpos1).trans_le hsm
  have hpos_one : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M := fun M hM => by
    rw [← minSyracuseDensity_eq_one hp hp_odd hc hα]; exact hpos_all M hM
  have hpos_h : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p c α M r := by
    intro M r hr
    cases M with
    | zero => rw [normalizedSyracuseDensity_zero]; norm_num
    | succ M' => exact (hpos_all (M' + 1) (by omega)).trans_le (minSyracuseDensity_le hp hr)
  have hfek_tend := (fekete_supermult_tendsto_iSup hp hp_odd hα hpos_one).2.2
  have hlo : ∀ k : ℕ, 1 ≤ k →
      (minSyracuseDensity p 1 α k) ^ ((1 : ℝ) / (k : ℝ)) ≤
        (⨆ B : {B : ℕ // 1 ≤ B}, minSyracuseStepRatio p c α B.1 k) ^ ((1 : ℝ) / (k : ℝ)) := by
    intro k hk
    have hbdd : BddAbove (Set.range fun B : {B : ℕ // 1 ≤ B} => minSyracuseStepRatio p c α B.1 k) := by
      refine ⟨1, ?_⟩; rintro _ ⟨B, rfl⟩
      refine step_ratio_lower_le_one (k := k) hp hp_odd hc B.2 hα fun w hw => ?_
      have hwm : w % p ^ B.1 ∈ coprimeModP p B.1 := by
        rw [coprimeModP_mem_iff] at hw ⊢
        exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact hw.2⟩
      have hle := Finset.inf'_le (syracuseStepRatio p c α B.1 k) hw
      rw [← minSyracuseStepRatio_eq_inf' hp B.2] at hle
      exact (le_div_iff₀ (hpos_h (B.1 - 1) _ (by simpa [show 1 + (B.1 - 1) = B.1 by omega] using hwm))).mp hle
    have hmin_le : minSyracuseDensity p 1 α k ≤
        ⨆ B : {B : ℕ // 1 ≤ B}, minSyracuseStepRatio p c α B.1 k := by
      rw [← minSyracuseDensity_eq_one hp hp_odd hc hα, ← minSyracuseStepRatio_one_eq p k c α]
      exact le_ciSup hbdd ⟨1, le_rfl⟩
    exact Real.rpow_le_rpow (minSyracuseDensity_nonneg hp hα) hmin_le (by positivity)
  have hhi : ∀ k : ℕ, 1 ≤ k →
      (⨆ B : {B : ℕ // 1 ≤ B}, minSyracuseStepRatio p c α B.1 k) ^ ((1 : ℝ) / (k : ℝ)) ≤
        feketeKrasikovFloor p α := by
    intro k hk
    have hsup_le : ⨆ B : {B : ℕ // 1 ≤ B}, minSyracuseStepRatio p c α B.1 k ≤
        (feketeKrasikovFloor p α) ^ k := by
      refine ciSup_le fun B => ?_
      have hnn : 0 ≤ minSyracuseStepRatio p c α B.1 k := by
        rw [minSyracuseStepRatio_eq_inf' hp B.2]
        refine Finset.le_inf' _ _ fun w hw => div_nonneg
          (normalizedSyracuseDensity_nonneg_on hp hα (by simpa [show 1 + (B.1 + k - 1) = B.1 + k by omega] using hw))
          (hpos_h (B.1 - 1) (w % p ^ B.1) (by
            rw [show 1 + (B.1 - 1) = B.1 by omega, coprimeModP_mem_iff]
            exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
              rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hw).2⟩)).le
      have hm₀ : 0 < minSyracuseDensity p c α (B.1 - 1) := by
        cases hB1 : B.1 - 1 with
        | zero =>
            rw [minSyracuseDensity_eq_inf' hp]
            refine (Finset.lt_inf'_iff _).mpr fun r _ => by rw [normalizedSyracuseDensity_zero]; norm_num
        | succ m => exact hpos_all (m + 1) (by omega)
      have hboost := step_ratio_lower_rpow_le_fekete hp hp_odd hc B.2 hk hα hnn hm₀ fun w hw => by
        have hwm : w % p ^ B.1 ∈ coprimeModP p (1 + (B.1 - 1)) := by
          rw [show 1 + (B.1 - 1) = B.1 by omega, coprimeModP_mem_iff]
          exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
            rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hw).2⟩
        have hle := Finset.inf'_le (syracuseStepRatio p c α B.1 k) hw
        rw [← minSyracuseStepRatio_eq_inf' hp B.2] at hle
        exact (le_div_iff₀ (hpos_h (B.1 - 1) _ hwm)).mp hle
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hboost k
      rwa [← Real.rpow_natCast _ k, ← Real.rpow_mul hnn,
           one_div_mul_cancel (by exact_mod_cast (by omega : k ≠ 0)), Real.rpow_one] at hpow
    have hsup_nn : 0 ≤ ⨆ B : {B : ℕ // 1 ≤ B}, minSyracuseStepRatio p c α B.1 k := by
      have hbdd : BddAbove (Set.range fun B : {B : ℕ // 1 ≤ B} => minSyracuseStepRatio p c α B.1 k) := by
        refine ⟨1, ?_⟩; rintro _ ⟨B, rfl⟩
        refine step_ratio_lower_le_one (k := k) hp hp_odd hc B.2 hα fun w hw => ?_
        have hwm : w % p ^ B.1 ∈ coprimeModP p (1 + (B.1 - 1)) := by
          rw [show 1 + (B.1 - 1) = B.1 by omega, coprimeModP_mem_iff]
          exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
            rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hw).2⟩
        have hle := Finset.inf'_le (syracuseStepRatio p c α B.1 k) hw
        rw [← minSyracuseStepRatio_eq_inf' hp B.2] at hle
        exact (le_div_iff₀ (hpos_h (B.1 - 1) _ hwm)).mp hle
      exact (minSyracuseDensity_nonneg hp hα).trans (by
        rw [← minSyracuseStepRatio_one_eq p k c α]; exact le_ciSup hbdd ⟨1, le_rfl⟩)
    have hfek_nn : 0 ≤ feketeKrasikovFloor p α := (fekete_supermult_tendsto_iSup hp hp_odd hα hpos_one).1
    have hr := Real.rpow_le_rpow hsup_nn hsup_le (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rwa [← Real.rpow_natCast _ k, ← Real.rpow_mul hfek_nn,
         mul_one_div_cancel (by exact_mod_cast (by omega : k ≠ 0)), Real.rpow_one] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfek_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk; exact hlo k hk
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk; exact hhi k hk

/-! ## 6. Principal Declaration `#661` -/

/-- **Principal Declaration `#661` (`krasikov_bellman_doob_quotient_and_step_ratio_monotonicity_core`):**
Unconditional all-odd-prime (`p ≥ 3, p ∤ c, α > 0, B ≥ 2, k ≥ 1`, zero `orderOf` hypothesis)
division-free multi-scale step-ratio Markov monotonicity, Fekete boost & Kakutani upper floor,
exact Doob `h`-transform Markov Bellman equation for `q_B = v_B / h_{B-1}`, off-shell
`×2`-invariance & on-shell convex-combination sandwich, fiber-step-ratio eigenvalue pinch,
and supremum-root Fekete convergence (`collatz_conjecture_closed = false`). -/
theorem krasikov_bellman_doob_quotient_and_step_ratio_monotonicity_core :
    (∀ {p B k : ℕ} {c : ℤ} {α c_lo c_hi : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 1 ≤ k → 0 < α →
      (∀ w ∈ coprimeModP p (B + k),
        c_lo * normalizedSyracuseDensity p c α (B - 1) (w % p ^ B) ≤
          normalizedSyracuseDensity p c α (B + k - 1) w ∧
        normalizedSyracuseDensity p c α (B + k - 1) w ≤
          c_hi * normalizedSyracuseDensity p c α (B - 1) (w % p ^ B)) →
      ∀ n : ℕ, ∀ r ∈ coprimeModP p (B + n + k),
        c_lo * normalizedSyracuseDensity p c α (B + n - 1) (r % p ^ (B + n)) ≤
          normalizedSyracuseDensity p c α (B + n + k - 1) r ∧
        normalizedSyracuseDensity p c α (B + n + k - 1) r ≤
          c_hi * normalizedSyracuseDensity p c α (B + n - 1) (r % p ^ (B + n))) ∧
    (∀ {p B₀ k : ℕ} {c : ℤ} {α c_lo : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B₀ → 1 ≤ k → 0 < α → 0 ≤ c_lo →
      0 < minSyracuseDensity p c α (B₀ - 1) →
      (∀ w ∈ coprimeModP p (B₀ + k),
        c_lo * normalizedSyracuseDensity p c α (B₀ - 1) (w % p ^ B₀) ≤
          normalizedSyracuseDensity p c α (B₀ + k - 1) w) →
      c_lo ^ ((1 : ℝ) / (k : ℝ)) ≤ feketeKrasikovFloor p α) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      let q := bellmanSyracuseQuotient p c B α v
      let ρ := μ / kirchhoffLamP p α
      (∀ u ∈ coprimeModP p B, ∀ r ∈ liftFiber p B u,
        ρ * q u ≤ syracuseStepRatio p c α B 1 r * doobBellmanMarkovOp p c B α q r) ∧
      (∀ u ∈ coprimeModP p B, ∃ r ∈ liftFiber p B u,
        ρ * q u = syracuseStepRatio p c α B 1 r * doobBellmanMarkovOp p c B α q r)) ∧
    (∀ {p B u : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      u ∈ coprimeModP p B → u ∉ oddChildLevel2Shell p c (B - 1) →
      bellmanSyracuseQuotient p c B α v u =
        bellmanSyracuseQuotient p c B α v (mul2PowP p B 1 u)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      minSyracuseDensity p c α 1 ≤ minSyracuseStepRatio p c α B 1 ∧
      minSyracuseStepRatio p c α B 1 ≤ μ / kirchhoffLamP p α ∧
      μ / kirchhoffLamP p α ≤ feketeKrasikovFloor p α) ∧
    (∀ {p : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      0 < minSyracuseDensity p c α 1 →
      Tendsto (fun k : ℕ =>
        (⨆ B : {B : ℕ // 1 ≤ B}, minSyracuseStepRatio p c α B.1 k) ^ ((1 : ℝ) / (k : ℝ)))
        atTop (nhds (feketeKrasikovFloor p α))) :=
  ⟨fun hp ho hc hB hk hα hbd => syracuseDensity_step_ratio_markov_monotone hp ho hc hB hk hα hbd,
   fun hp ho hc hB₀ hk hα hcl hm₀ hlo => step_ratio_lower_rpow_le_fekete hp ho hc hB₀ hk hα hcl hm₀ hlo,
   fun hp ho hc hB hα he => doob_h_transform_bellman_eq hp ho hc hB hα he,
   fun hp ho hc hB hα he hu hoff => bellmanSyracuseQuotient_off_shell_mul2_eq hp ho hc hB hα he hu hoff,
   fun hp ho hc hB hα he => bellman_rho_ge_minSyracuseStepRatio hp ho hc hB hα he,
   fun hp ho hc hα hpos1 => step_ratio_sup_root_tendsto_fekete hp ho hc hα hpos1⟩

end

end CollatzAnalytic.KrasikovBellmanDoobQuotientAndStepRatioMonotonicityCore

-- APAF Bioinformatics | KrasikovBellmanDoobQuotientAndStepRatioMonotonicityCore.lean | Approved | 2026-12-25
