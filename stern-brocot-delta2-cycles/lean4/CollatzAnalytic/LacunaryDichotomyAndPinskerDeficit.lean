/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import CollatzAnalytic.LacunaryRepulsionCore

namespace CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.UniformSpreadCycleExclusion
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.ParameterizedDiophantineTower
open CollatzAnalytic.MultiBlockTandemRunFiniteness
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.ExcursionSpreadReturnPinch
open CollatzAnalytic.CycleWordFoundations

/-! ## 4. Quadratic Binary-Entropy Pinsker Lower Bound -/

/-- First derivative `H₂'(p) = (log (1 - p) - log p) / log 2` on `(0, 1)`. -/
noncomputable def binEntropyDeriv (p : ℝ) : ℝ :=
  (Real.log (1 - p) - Real.log p) / Real.log 2

private lemma binEntropy_hasDerivAt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt binEntropy (binEntropyDeriv t) t := by
  have ht1_pos : 0 < 1 - t := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => -x * Real.log x) (-Real.log t - 1) t := by
    convert (hasDerivAt_id' t).neg.mul (Real.hasDerivAt_log ht0.ne') using 1
    simp only [Pi.neg_apply]; field_simp [ht0.ne']; ring
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-Real.log (1 - t) - 1) t := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
      norm_num
    have hlog := HasDerivAt.comp t (Real.hasDerivAt_log ht1_pos.ne') hsub
    convert hsub.mul hlog using 1
    · funext x; rfl
    · dsimp only [Function.comp_def]; field_simp [ht1_pos.ne']; ring
  convert (hd1.sub hd2).div_const (Real.log 2) using 1
  · funext x; unfold binEntropy; rfl
  · unfold binEntropyDeriv; ring

private lemma binEntropyDeriv_hasDerivAt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt binEntropyDeriv (-(1 / t + 1 / (1 - t)) / Real.log 2) t := by
  have ht1_pos : 0 < 1 - t := by linarith
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
    norm_num
  have hd_log1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
    convert HasDerivAt.comp t (Real.hasDerivAt_log ht1_pos.ne') hsub using 1
    · funext x; rfl
    · ring
  have hd_log0 : HasDerivAt Real.log (1 / t) t := by
    simpa [one_div] using Real.hasDerivAt_log ht0.ne'
  convert (hd_log1.sub hd_log0).div_const (Real.log 2) using 1
  · funext x; unfold binEntropyDeriv; rfl
  · ring

private lemma binEntropy_continuous : Continuous binEntropy := by
  unfold binEntropy
  refine Continuous.div_const ?_ _
  have h1 : Continuous (fun x : ℝ => -x * Real.log x) := by
    simpa [neg_mul] using Real.continuous_mul_log.neg
  have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact h1.sub h2

/-- **Principal Declaration 4 (`quadratic_kl_divergence_lower_bound_on_skewed_segments`):**
For every `p₀ ∈ (0, 1)` and every `p ∈ [0, 1]`, binary-entropy KL divergence satisfies the exact
quadratic Pinsker lower bound:
`(2 / Real.log 2) * (p - p₀) ^ 2 ≤ binEntropy p₀ - binEntropy p + (p - p₀) * binEntropyDeriv p₀`. -/
theorem quadratic_kl_divergence_lower_bound_on_skewed_segments
    (p₀ p : ℝ) (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (2 / Real.log 2) * (p - p₀) ^ 2 ≤
      binEntropy p₀ - binEntropy p + (p - p₀) * binEntropyDeriv p₀ := by
  let g : ℝ → ℝ := fun t =>
    binEntropy p₀ - binEntropy t + (t - p₀) * binEntropyDeriv p₀ - (2 / Real.log 2) * (t - p₀) ^ 2
  let g' : ℝ → ℝ := fun t =>
    binEntropyDeriv p₀ - binEntropyDeriv t - (4 / Real.log 2) * (t - p₀)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have hd_bin := binEntropy_hasDerivAt ht.1 ht.2
    have hd_lin : HasDerivAt (fun x : ℝ => (x - p₀) * binEntropyDeriv p₀) (binEntropyDeriv p₀) t := by
      simpa using ((hasDerivAt_id' t).sub_const p₀).mul_const (binEntropyDeriv p₀)
    have hd_sq : HasDerivAt (fun x : ℝ => (2 / Real.log 2) * (x - p₀) ^ 2)
        ((4 / Real.log 2) * (t - p₀)) t := by
      have hsq := ((hasDerivAt_id' t).sub_const p₀).pow 2
      convert hsq.const_mul (2 / Real.log 2) using 1
      ring
    convert (((hasDerivAt_const t (binEntropy p₀)).sub hd_bin).add hd_lin).sub hd_sq using 1
    dsimp [g']; ring
  have hg'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g' ((1 - 2 * t) ^ 2 / (t * (1 - t) * Real.log 2)) t := by
    intro t ht
    have hd_d := binEntropyDeriv_hasDerivAt ht.1 ht.2
    have hd_lin : HasDerivAt (fun x : ℝ => (4 / Real.log 2) * (x - p₀)) (4 / Real.log 2) t := by
      simpa using ((hasDerivAt_id' t).sub_const p₀).const_mul (4 / Real.log 2)
    convert ((hasDerivAt_const t (binEntropyDeriv p₀)).sub hd_d).sub hd_lin using 1
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    field_simp [ht0, ht1, hlog2_pos.ne']
    ring
  have hg'_mono : MonotoneOn g' (Set.Ioo 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
      (f' := fun t => (1 - 2 * t) ^ 2 / (t * (1 - t) * Real.log 2)) ?_ ?_ ?_
    · unfold g' binEntropyDeriv
      refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.sub continuousOn_const ?_
        refine ContinuousOn.div_const ?_ _
        refine ContinuousOn.sub ?_ ?_
        · exact ContinuousOn.comp Real.continuousOn_log (continuousOn_const.sub continuousOn_id)
            fun x hx => (sub_pos.mpr hx.2).ne'
        · exact Real.continuousOn_log.mono fun x hx => hx.1.ne'
      · exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hg'_deriv x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      have ht0 : 0 < x := hx.1
      have ht1 : 0 < 1 - x := sub_pos.mpr hx.2
      exact div_nonneg (sq_nonneg _) (by positivity)
  have hg'_p0 : g' p₀ = 0 := by dsimp [g']; ring
  have hg_cont : Continuous g := by
    dsimp [g]
    exact ((continuous_const.sub binEntropy_continuous).add
      ((continuous_id.sub continuous_const).mul continuous_const)).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hg_Ico : ∀ t ∈ Set.Ico p₀ 1, 0 ≤ g t := by
    have hmono : MonotoneOn g (Set.Ico p₀ 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico p₀ 1) (f' := g') ?_ ?_ ?_
      · exact hg_cont.continuousOn
      · intro x hx
        rw [interior_Ico] at hx
        exact (hg_deriv x ⟨lt_trans hp₀.1 hx.1, hx.2⟩).hasDerivWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hp₀.1 hx.1, hx.2⟩
        rw [← hg'_p0]
        exact hg'_mono hp₀ hx_mem hx.1.le
    intro t ht
    have hg0 : g p₀ = 0 := by dsimp [g]; ring
    rw [← hg0]
    exact hmono ⟨le_rfl, hp₀.2⟩ ht ht.1
  have hg_Ioc : ∀ t ∈ Set.Ioc 0 p₀, 0 ≤ g t := by
    have hanti : AntitoneOn g (Set.Ioc 0 p₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 p₀) (f' := g') ?_ ?_ ?_
      · exact hg_cont.continuousOn
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hg_deriv x ⟨hx.1, lt_trans hx.2 hp₀.2⟩).hasDerivWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hp₀.2⟩
        rw [← hg'_p0]
        exact hg'_mono hx_mem hp₀ hx.2.le
    intro t ht
    have hg0 : g p₀ = 0 := by dsimp [g]; ring
    rw [← hg0]
    exact hanti ht ⟨hp₀.1, le_rfl⟩ ht.2
  have hg_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g t := by
    intro t ht
    rcases le_or_gt p₀ t with hpt | htp
    · exact hg_Ico t ⟨hpt, ht.2⟩
    · exact hg_Ioc t ⟨ht.1, htp.le⟩
  have hclosed : IsClosed {t : ℝ | 0 ≤ g t} := isClosed_le continuous_const hg_cont
  have hsub_clos : closure (Set.Ioo (0 : ℝ) 1) ⊆ {t : ℝ | 0 ≤ g t} :=
    hclosed.closure_subset_iff.mpr hg_Ioo
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hsub_clos
  have hgp : 0 ≤ g p := hsub_clos hp
  dsimp [g] at hgp
  linarith

/-! ## 5. Climb-Descent Dual Slope Skew & Unconditional Both-Sided Pinsker Deficit -/

private lemma parityVec_succ_right (t z : ℕ) :
    parityVec (t + 1) z = parityVec t z ++ [iterShortcut t z % 2 == 1] := by
  induction t generalizing z with
  | zero => simp [parityVec, iterShortcut]
  | succ t ih =>
    rw [parityVec, ih (shortcutStep z)]
    rfl

private lemma shortcutOnes_append (w₁ w₂ : List Bool) :
    shortcutOnes (w₁ ++ w₂) = shortcutOnes w₁ + shortcutOnes w₂ := by
  induction w₁ with
  | nil => simp [shortcutOnes]
  | cons b tl ih => cases b <;> simp [shortcutOnes, ih]; omega

private lemma shortcutOnes_parityVec_shortcutStep {S x₀ : ℕ}
    (hcyc : iterShortcut S x₀ = x₀) :
    shortcutOnes (parityVec S (shortcutStep x₀)) = shortcutOnes (parityVec S x₀) := by
  have h1 : parityVec (S + 1) x₀ = (x₀ % 2 == 1) :: parityVec S (shortcutStep x₀) := rfl
  have h2 : parityVec (S + 1) x₀ = parityVec S x₀ ++ [iterShortcut S x₀ % 2 == 1] :=
    parityVec_succ_right S x₀
  have hones1 : shortcutOnes (parityVec (S + 1) x₀) =
      (if (x₀ % 2 == 1) then 1 else 0) + shortcutOnes (parityVec S (shortcutStep x₀)) := by
    rw [h1]
    cases (x₀ % 2 == 1) <;> simp [shortcutOnes]
  have hones2 : shortcutOnes (parityVec (S + 1) x₀) =
      shortcutOnes (parityVec S x₀) + (if (x₀ % 2 == 1) then 1 else 0) := by
    rw [h2, shortcutOnes_append, hcyc]
    cases (x₀ % 2 == 1) <;> simp [shortcutOnes]
  omega

private lemma shortcutOnes_parityVec_iterShortcut {S x₀ : ℕ}
    (hcyc : iterShortcut S x₀ = x₀) :
    ∀ k : ℕ, shortcutOnes (parityVec S (iterShortcut k x₀)) = shortcutOnes (parityVec S x₀) := by
  intro k
  induction k with
  | zero => simp [iterShortcut]
  | succ k ih =>
    rw [iterShortcut_succ_right]
    have hcyc_k : iterShortcut S (iterShortcut k x₀) = iterShortcut k x₀ := by
      rw [← iterShortcut_add, Nat.add_comm k S, iterShortcut_add, hcyc]
    rw [shortcutOnes_parityVec_shortcutStep hcyc_k, ih]

private lemma climb_nonDropping_pow_bound (x_min : ℕ) :
    ∀ t z : ℕ, (∀ s ≤ t, x_min ≤ iterShortcut s z) →
      2 ^ t * x_min ^ shortcutOnes (parityVec t z) * iterShortcut t z ≤
        (3 * x_min + 1) ^ shortcutOnes (parityVec t z) * z
  | 0, z, _ => by simp [parityVec, shortcutOnes, iterShortcut]
  | t + 1, z, hz => by
    have hit_eq : iterShortcut (t + 1) z = iterShortcut t (shortcutStep z) := by
      rw [Nat.add_comm t 1, iterShortcut_add]; rfl
    rw [hit_eq, parityVec]
    have hz0 : x_min ≤ z := hz 0 (Nat.zero_le _)
    have hht : ∀ s ≤ t, x_min ≤ iterShortcut s (shortcutStep z) := fun s hs => by
      have h := hz (s + 1) (by omega)
      rwa [Nat.add_comm s 1, iterShortcut_add] at h
    have ih := climb_nonDropping_pow_bound x_min t (shortcutStep z) hht
    set A' := shortcutOnes (parityVec t (shortcutStep z))
    set y := iterShortcut t (shortcutStep z)
    by_cases hodd : z % 2 = 1
    · have hdec : (z % 2 == 1) = true := by simp [hodd]
      have h1 : shortcutOnes (true :: parityVec t (shortcutStep z)) = 1 + A' := by
        simp [shortcutOnes, A']
      rw [hdec, h1]
      have hstep : 2 * shortcutStep z = 3 * z + 1 := by
        unfold shortcutStep
        simp only [show ¬(z % 2 = 0) by omega, ↓reduceIte]
        omega
      have hxz : x_min * (3 * z + 1) ≤ (3 * x_min + 1) * z := by nlinarith
      calc 2 ^ (t + 1) * x_min ^ (1 + A') * y
          = (x_min * (2 ^ t * x_min ^ A' * y)) * 2 := by
              rw [pow_succ', Nat.add_comm 1 A', pow_succ']; ring
        _ ≤ (x_min * ((3 * x_min + 1) ^ A' * shortcutStep z)) * 2 := by
            exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left x_min ih)
        _ = (3 * x_min + 1) ^ A' * (x_min * (2 * shortcutStep z)) := by ring
        _ = (3 * x_min + 1) ^ A' * (x_min * (3 * z + 1)) := by rw [hstep]
        _ ≤ (3 * x_min + 1) ^ A' * ((3 * x_min + 1) * z) := Nat.mul_le_mul_left _ hxz
        _ = (3 * x_min + 1) ^ (1 + A') * z := by rw [Nat.add_comm 1 A', pow_succ']; ring
    · have hdec : (z % 2 == 1) = false := by simp; omega
      have h1 : shortcutOnes (false :: parityVec t (shortcutStep z)) = A' := by
        simp [shortcutOnes, A']
      rw [hdec, h1]
      have hstep : 2 * shortcutStep z = z := by
        unfold shortcutStep
        have hev : z % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]
        omega
      calc 2 ^ (t + 1) * x_min ^ A' * y
          = 2 * (2 ^ t * x_min ^ A' * y) := by rw [pow_succ']; ring
        _ ≤ 2 * ((3 * x_min + 1) ^ A' * shortcutStep z) := Nat.mul_le_mul_left 2 ih
        _ = (3 * x_min + 1) ^ A' * (2 * shortcutStep z) := by ring
        _ = (3 * x_min + 1) ^ A' * z := by rw [hstep]

/-- **Principal Declaration 5 (`cycle_climb_descent_skew_and_both_sided_pinsker_deficit`):**
For any primitive non-trivial positive shortcut cycle `(S, x₀)` split between global argmin `v₀`
(`x_min = iterShortcut v₀ x₀`) and argmax `u₀` (`x_max = iterShortcut u₀ x₀`) into climb
`(S_up, m_up)` and descent `(S_down, m_down)`:
1. `S_up + S_down = S`, `m_up + m_down = m`, `1 ≤ S_up`, `1 ≤ S_down`, `iterShortcut S_up x_min = x_max`,
   `iterShortcut S_down x_max = x_min`;
2. `3 ^ m_down * x_max ≤ 2 ^ S_down * x_min` and
   `2 ^ S_up * x_min ^ m_up * x_max ≤ (3 * x_min + 1) ^ m_up * x_min`;
3. Simultaneous opposite slope skew bounds on descent and climb:
   `0 < log (x_max / x_min) / (S_down * log 3) ≤ log 2 / log 3 - m_down / S_down` and
   `(log (x_max / x_min) - m_up / (3 * x_min)) / (S_up * log 3) ≤ m_up / S_up - log 2 / log 3`;
4. Unconditional total binary-entropy KL deficit across both halves:
   `(2 / log 2) * (log (x_max / x_min))^2 / (S * (log 3)^2) ≤ S_up * D(p_up || p₀) + S_down * D(p_down || p₀)`
   where `p₀ = log 2 / log 3`. -/
theorem cycle_climb_descent_skew_and_both_sided_pinsker_deficit
    (S x₀ u₀ v₀ : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x₀) (hnontriv : ¬(x₀ = 1 ∨ x₀ = 2))
    (hcyc : iterShortcut S x₀ = x₀) (hu₀ : u₀ < S) (hv₀ : v₀ < S)
    (hu_max : ∀ k : ℕ, iterShortcut k x₀ ≤ iterShortcut u₀ x₀)
    (hv_min : ∀ k : ℕ, iterShortcut v₀ x₀ ≤ iterShortcut k x₀) :
    let x_max := iterShortcut u₀ x₀
    let x_min := iterShortcut v₀ x₀
    let S_down := if u₀ < v₀ then v₀ - u₀ else S + v₀ - u₀
    let S_up := S - S_down
    let m_down := shortcutOnes (parityVec S_down x_max)
    let m_up := shortcutOnes (parityVec S_up x_min)
    let p₀ := Real.log 2 / Real.log 3
    let p_up := (m_up : ℝ) / (S_up : ℝ)
    let p_down := (m_down : ℝ) / (S_down : ℝ)
    (S_up + S_down = S ∧ m_up + m_down = shortcutOnes (parityVec S x₀) ∧
      1 ≤ S_up ∧ 1 ≤ S_down ∧
      iterShortcut S_up x_min = x_max ∧ iterShortcut S_down x_max = x_min) ∧
    (3 ^ m_down * x_max ≤ 2 ^ S_down * x_min ∧
      2 ^ S_up * x_min ^ m_up * x_max ≤ (3 * x_min + 1) ^ m_up * x_min) ∧
    (0 < Real.log ((x_max : ℝ) / (x_min : ℝ)) / ((S_down : ℝ) * Real.log 3) ∧
      Real.log ((x_max : ℝ) / (x_min : ℝ)) / ((S_down : ℝ) * Real.log 3) ≤ p₀ - p_down ∧
      (Real.log ((x_max : ℝ) / (x_min : ℝ)) - (m_up : ℝ) / (3 * (x_min : ℝ))) /
          ((S_up : ℝ) * Real.log 3) ≤ p_up - p₀) ∧
    ((2 / Real.log 2) * (Real.log ((x_max : ℝ) / (x_min : ℝ))) ^ 2 / ((S : ℝ) * (Real.log 3) ^ 2) ≤
      (S_up : ℝ) * (binEntropy p₀ - binEntropy p_up + (p_up - p₀) * binEntropyDeriv p₀) +
      (S_down : ℝ) * (binEntropy p₀ - binEntropy p_down + (p_down - p₀) * binEntropyDeriv p₀)) := by
  dsimp only
  set x_max := iterShortcut u₀ x₀
  set x_min := iterShortcut v₀ x₀
  set S_down := if u₀ < v₀ then v₀ - u₀ else S + v₀ - u₀
  set S_up := S - S_down
  set m_down := shortcutOnes (parityVec S_down x_max)
  set m_up := shortcutOnes (parityVec S_up x_min)
  set p₀ := Real.log 2 / Real.log 3
  set p_up := (m_up : ℝ) / (S_up : ℝ)
  set p_down := (m_down : ℝ) / (S_down : ℝ)
  have hspread_3 : 3 * x_min < x_max := by
    obtain ⟨i, j, hij⟩ := nontrivial_cycle_spread_gt_three S x₀ hS hx hcyc hnontriv
    have hi := hu_max i
    have hj := hv_min j
    omega
  have hxmin_pos : 1 ≤ x_min := iterShortcut_pos hx v₀
  have hxmax_pos : 1 ≤ x_max := by omega
  have huv_ne : u₀ ≠ v₀ := by
    intro heq
    have : x_max = x_min := by dsimp [x_max, x_min]; rw [heq]
    omega
  have hSdown_bds : 1 ≤ S_down ∧ S_down < S := by
    dsimp [S_down]
    split_ifs <;> omega
  have hS_eq : S_up + S_down = S := Nat.sub_add_cancel hSdown_bds.2.le
  have hSup_pos : 1 ≤ S_up := by omega
  have hSup_ret : iterShortcut S_up x_min = x_max := by
    dsimp [S_up, S_down, x_min, x_max]
    rw [← iterShortcut_add]
    split_ifs with hlt
    · rw [show v₀ + (S - (v₀ - u₀)) = u₀ + S by omega, iterShortcut_periodic_add hcyc u₀]
    · rw [show v₀ + (S - (S + v₀ - u₀)) = u₀ by omega]
  have hSdown_ret : iterShortcut S_down x_max = x_min := by
    dsimp [S_down, x_max, x_min]
    rw [← iterShortcut_add]
    split_ifs with hlt
    · rw [show u₀ + (v₀ - u₀) = v₀ by omega]
    · rw [show u₀ + (S + v₀ - u₀) = v₀ + S by omega, iterShortcut_periodic_add hcyc v₀]
  have hm_eq : m_up + m_down = shortcutOnes (parityVec S x₀) := by
    have hrot := shortcutOnes_parityVec_iterShortcut hcyc v₀
    have hsplit_word : parityVec S (iterShortcut v₀ x₀) =
        parityVec S_up x_min ++ parityVec S_down x_max := by
      conv_lhs => rw [← hS_eq]
      rw [parityVec_add, hSup_ret]
    have hones_app : ∀ w₁ w₂ : List Bool, shortcutOnes (w₁ ++ w₂) = shortcutOnes w₁ + shortcutOnes w₂ := by
      intro w₁ w₂
      induction w₁ with
      | nil => simp [shortcutOnes]
      | cons b tl ih => cases b <;> simp [shortcutOnes, ih]; omega
    rw [← hrot, hsplit_word, hones_app]
  have hdesc_pow : 3 ^ m_down * x_max ≤ 2 ^ S_down * x_min := by
    have hseg : ∀ k < (parityVec S_down x_max).length,
        IsCollatzStep (wordAt (parityVec S_down x_max) k)
          (iterShortcut k x_max) (iterShortcut (k + 1) x_max) := by
      intro k hk
      rw [parityVec_length] at hk
      rw [wordAt_parityVec S_down x_max k hk, iterShortcut_succ_right]
      exact isCollatzStep_shortcutStep (iterShortcut k x_max)
    have hlow := seg_pow_min_le_max hseg
    rwa [parityVec_length, hSdown_ret] at hlow
  have hclimb_pow : 2 ^ S_up * x_min ^ m_up * x_max ≤ (3 * x_min + 1) ^ m_up * x_min := by
    have hz : ∀ s ≤ S_up, x_min ≤ iterShortcut s x_min := fun s _ => by
      dsimp [x_min]; rw [← iterShortcut_add]; exact hv_min (v₀ + s)
    simpa [hSup_ret] using climb_nonDropping_pow_bound x_min S_up x_min hz
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSdown_R : (0 : ℝ) < (S_down : ℝ) := by exact_mod_cast hSdown_bds.1
  have hSup_R : (0 : ℝ) < (S_up : ℝ) := by exact_mod_cast hSup_pos
  have hxmin_R : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hxmin_pos
  have hxmax_R : (0 : ℝ) < (x_max : ℝ) := by exact_mod_cast hxmax_pos
  have hratio_gt_one : 1 < (x_max : ℝ) / (x_min : ℝ) := by
    rw [one_lt_div hxmin_R]
    exact_mod_cast (by omega : x_min < x_max)
  have hlog_ratio_pos : 0 < Real.log ((x_max : ℝ) / (x_min : ℝ)) := Real.log_pos hratio_gt_one
  have hskew_down :
      Real.log ((x_max : ℝ) / (x_min : ℝ)) / ((S_down : ℝ) * Real.log 3) ≤ p₀ - p_down := by
    have hdescR : (3 : ℝ) ^ m_down * (x_max : ℝ) ≤ (2 : ℝ) ^ S_down * (x_min : ℝ) := by
      exact_mod_cast hdesc_pow
    have hlog_d := Real.log_le_log (by positivity) hdescR
    rw [Real.log_mul (by positivity) hxmax_R.ne', Real.log_mul (by positivity) hxmin_R.ne',
      Real.log_pow, Real.log_pow] at hlog_d
    have hlog_rat : Real.log ((x_max : ℝ) / (x_min : ℝ)) = Real.log (x_max : ℝ) - Real.log (x_min : ℝ) :=
      Real.log_div hxmax_R.ne' hxmin_R.ne'
    have hlin : Real.log ((x_max : ℝ) / (x_min : ℝ)) ≤
        (S_down : ℝ) * Real.log 2 - (m_down : ℝ) * Real.log 3 := by linarith
    have hdiv := div_le_div_of_nonneg_right hlin (mul_pos hSdown_R hlog3_pos).le
    calc Real.log ((x_max : ℝ) / (x_min : ℝ)) / ((S_down : ℝ) * Real.log 3)
        ≤ ((S_down : ℝ) * Real.log 2 - (m_down : ℝ) * Real.log 3) / ((S_down : ℝ) * Real.log 3) := hdiv
      _ = p₀ - p_down := by
          dsimp [p₀, p_down]
          field_simp [hSdown_R.ne', hlog3_pos.ne']
  have hskew_up :
      (Real.log ((x_max : ℝ) / (x_min : ℝ)) - (m_up : ℝ) / (3 * (x_min : ℝ))) /
          ((S_up : ℝ) * Real.log 3) ≤ p_up - p₀ := by
    have hclimbR : (2 : ℝ) ^ S_up * (x_min : ℝ) ^ m_up * (x_max : ℝ) ≤
        (3 * (x_min : ℝ) + 1) ^ m_up * (x_min : ℝ) := by exact_mod_cast hclimb_pow
    have hmul_eq : (3 * (x_min : ℝ) + 1) ^ m_up =
        ((3 : ℝ) ^ m_up * (1 + 1 / (3 * (x_min : ℝ))) ^ m_up) * (x_min : ℝ) ^ m_up := by
      rw [← mul_pow, ← mul_pow]; congr 1; field_simp
    have hdiv_xm : (2 : ℝ) ^ S_up * (x_max : ℝ) ≤
        (3 : ℝ) ^ m_up * (1 + 1 / (3 * (x_min : ℝ))) ^ m_up * (x_min : ℝ) := by
      have hre : (2 : ℝ) ^ S_up * (x_min : ℝ) ^ m_up * (x_max : ℝ) =
          ((2 : ℝ) ^ S_up * (x_max : ℝ)) * (x_min : ℝ) ^ m_up := by ring
      have hre2 : (3 * (x_min : ℝ) + 1) ^ m_up * (x_min : ℝ) =
          ((3 : ℝ) ^ m_up * (1 + 1 / (3 * (x_min : ℝ))) ^ m_up * (x_min : ℝ)) * (x_min : ℝ) ^ m_up := by
        rw [hmul_eq]; ring
      rw [hre, hre2] at hclimbR
      exact le_of_mul_le_mul_right hclimbR (by positivity)
    have hexp_le : (1 + 1 / (3 * (x_min : ℝ))) ^ m_up ≤ Real.exp ((m_up : ℝ) / (3 * (x_min : ℝ))) := by
      have h1 : 1 + 1 / (3 * (x_min : ℝ)) ≤ Real.exp (1 / (3 * (x_min : ℝ))) := by
        linarith [Real.add_one_le_exp (1 / (3 * (x_min : ℝ)))]
      calc (1 + 1 / (3 * (x_min : ℝ))) ^ m_up
          ≤ (Real.exp (1 / (3 * (x_min : ℝ)))) ^ m_up := pow_le_pow_left₀ (by positivity) h1 m_up
        _ = Real.exp ((m_up : ℝ) * (1 / (3 * (x_min : ℝ)))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp ((m_up : ℝ) / (3 * (x_min : ℝ))) := by ring_nf
    have h2S_exp : (2 : ℝ) ^ S_up * (x_max : ℝ) ≤
        (3 : ℝ) ^ m_up * Real.exp ((m_up : ℝ) / (3 * (x_min : ℝ))) * (x_min : ℝ) := by
      have := mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m_up)
      nlinarith
    have hlog_c := Real.log_le_log (by positivity) h2S_exp
    rw [Real.log_mul (by positivity) hxmax_R.ne',
      Real.log_mul (by positivity) hxmin_R.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_pow, Real.log_exp] at hlog_c
    have hlog_rat : Real.log ((x_max : ℝ) / (x_min : ℝ)) = Real.log (x_max : ℝ) - Real.log (x_min : ℝ) :=
      Real.log_div hxmax_R.ne' hxmin_R.ne'
    have hlin : Real.log ((x_max : ℝ) / (x_min : ℝ)) - (m_up : ℝ) / (3 * (x_min : ℝ)) ≤
        (m_up : ℝ) * Real.log 3 - (S_up : ℝ) * Real.log 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hlin (mul_pos hSup_R hlog3_pos).le
    calc (Real.log ((x_max : ℝ) / (x_min : ℝ)) - (m_up : ℝ) / (3 * (x_min : ℝ))) /
            ((S_up : ℝ) * Real.log 3)
        ≤ ((m_up : ℝ) * Real.log 3 - (S_up : ℝ) * Real.log 2) / ((S_up : ℝ) * Real.log 3) := hdiv
      _ = p_up - p₀ := by
          dsimp [p₀, p_up]
          field_simp [hSup_R.ne', hlog3_pos.ne']
  have hp₀_Ioo : p₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hlt23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    exact ⟨div_pos hlog2_pos hlog3_pos, (div_lt_one hlog3_pos).mpr hlt23⟩
  have hm_up_le : m_up ≤ S_up := by
    simpa [parityVec_length S_up x_min] using shortcutOnes_le_length (parityVec S_up x_min)
  have hm_down_le : m_down ≤ S_down := by
    simpa [parityVec_length S_down x_max] using shortcutOnes_le_length (parityVec S_down x_max)
  have hpup_Icc : p_up ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hSup_R).mpr (by exact_mod_cast hm_up_le)⟩
  have hpdown_Icc : p_down ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hSdown_R).mpr (by exact_mod_cast hm_down_le)⟩
  have hpin_up := quadratic_kl_divergence_lower_bound_on_skewed_segments p₀ p_up hp₀_Ioo hpup_Icc
  have hpin_down := quadratic_kl_divergence_lower_bound_on_skewed_segments p₀ p_down hp₀_Ioo hpdown_Icc
  have hdown_sq_lb :
      (Real.log ((x_max : ℝ) / (x_min : ℝ))) ^ 2 / ((S : ℝ) * (Real.log 3) ^ 2) ≤
        (S_down : ℝ) * (p_down - p₀) ^ 2 := by
    have hdiff_nn : 0 ≤ p₀ - p_down :=
      le_trans (div_nonneg hlog_ratio_pos.le (by positivity)) hskew_down
    have hsq_le : (Real.log ((x_max : ℝ) / (x_min : ℝ)) / ((S_down : ℝ) * Real.log 3)) ^ 2 ≤
        (p_down - p₀) ^ 2 := by
      have hnonneg : 0 ≤ Real.log ((x_max : ℝ) / (x_min : ℝ)) / ((S_down : ℝ) * Real.log 3) :=
        div_nonneg hlog_ratio_pos.le (by positivity)
      have hsq : (Real.log ((x_max : ℝ) / (x_min : ℝ)) / ((S_down : ℝ) * Real.log 3)) ^ 2 ≤
          (p₀ - p_down) ^ 2 := by nlinarith
      rwa [show (p_down - p₀) ^ 2 = (p₀ - p_down) ^ 2 by ring]
    have hmul_sd := mul_le_mul_of_nonneg_left hsq_le hSdown_R.le
    have hrew1 : (S_down : ℝ) *
        (Real.log ((x_max : ℝ) / (x_min : ℝ)) / ((S_down : ℝ) * Real.log 3)) ^ 2 =
        (Real.log ((x_max : ℝ) / (x_min : ℝ))) ^ 2 / ((S_down : ℝ) * (Real.log 3) ^ 2) := by
      field_simp [hSdown_R.ne', hlog3_pos.ne']
    have hSdown_le_S : (S_down : ℝ) ≤ (S : ℝ) := by exact_mod_cast hSdown_bds.2.le
    have hdiv_S : (Real.log ((x_max : ℝ) / (x_min : ℝ))) ^ 2 / ((S : ℝ) * (Real.log 3) ^ 2) ≤
        (Real.log ((x_max : ℝ) / (x_min : ℝ))) ^ 2 / ((S_down : ℝ) * (Real.log 3) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right hSdown_le_S (sq_nonneg _))
    linarith
  have hup_nn : 0 ≤ (S_up : ℝ) *
      (binEntropy p₀ - binEntropy p_up + (p_up - p₀) * binEntropyDeriv p₀) :=
    mul_nonneg hSup_R.le (le_trans (by positivity) hpin_up)
  have hdown_kl_lb :
      (2 / Real.log 2) * (Real.log ((x_max : ℝ) / (x_min : ℝ))) ^ 2 / ((S : ℝ) * (Real.log 3) ^ 2) ≤
        (S_down : ℝ) * (binEntropy p₀ - binEntropy p_down + (p_down - p₀) * binEntropyDeriv p₀) := by
    have h1 := mul_le_mul_of_nonneg_left hpin_down hSdown_R.le
    have h2 : (2 / Real.log 2) * ((S_down : ℝ) * (p_down - p₀) ^ 2) =
        (S_down : ℝ) * ((2 / Real.log 2) * (p_down - p₀) ^ 2) := by ring
    have h3 : (2 / Real.log 2) * (Real.log ((x_max : ℝ) / (x_min : ℝ)) ^ 2 /
        ((S : ℝ) * Real.log 3 ^ 2)) ≤ (2 / Real.log 2) * ((S_down : ℝ) * (p_down - p₀) ^ 2) :=
      mul_le_mul_of_nonneg_left hdown_sq_lb (div_nonneg (by norm_num) hlog2_pos.le)
    rw [show (2 / Real.log 2) * (Real.log ((x_max : ℝ) / (x_min : ℝ)) ^ 2 /
        ((S : ℝ) * Real.log 3 ^ 2)) =
        (2 / Real.log 2) * (Real.log ((x_max : ℝ) / (x_min : ℝ))) ^ 2 /
          ((S : ℝ) * (Real.log 3) ^ 2) by ring] at h3
    linarith
  refine ⟨⟨hS_eq, hm_eq, hSup_pos, hSdown_bds.1, hSup_ret, hSdown_ret⟩,
    ⟨hdesc_pow, hclimb_pow⟩,
    ⟨div_pos hlog_ratio_pos (mul_pos hSdown_R hlog3_pos), hskew_down, hskew_up⟩,
    by linarith⟩

end CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
