/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Single-Speed Hölder Carry-Escape Reduction (`SB #712` Core)

Unconditional, non-closing Side-A reduction theorems for the post-`SB #710` Wall 3 `Q1` v2 plan
(`collatz_conjecture_closed = false`; pure `Finset`/`Real`/`ZMod`, zero `MeasureTheory`,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy
`#613`/`#614`/`#686`/`#689` hub imports, zero private helper clones):

1. **Discrete Hölder bound on `Finset ι` (`discrete_holder_indicator`)** and exact Rényi-`q`
   exponent cancellation (`single_speed_holder_bad_mass_bound`) on conditional carry law `μ`.
2. **Theorem 6.1 (Single-Speed Hölder Carry-Escape Step, non-equivalent to `Q1`):**
   Combines `(W)` (window width & tail `δ_0 < c_0`), `(R)` (conditional carry Rényi-`q` bound
   with `γ ≤ q_star * ε / 4`), top-of-window pullback `E_a = a - 2^{-S_top} B_d(q_h^{-J} τ)`,
   small-ball decay on `B_d(q_h^{-J} τ)`, and Tree-Doubling non-zero-carry mass floor `c_0`
   to deduce explicit geometric carry escape `H_{b+d}(x_0 + p^b a) ≥ ((c_0 - δ_0)/2) p^{-ε d} H_b(x_0)`.
   (Circular `(CE) ⇒ Q1` equivalence bridges are intentionally excluded.)
3. **Geometric-scale iteration (`geom_scale_tendsto_root_one`):**
   Combines geometric escape steps with the mild-parent Tree-Doubling floor `η` to deduce
   sub-exponential minimum decay `(m M)^{1/M} → 1`, matching `SB #676`'s hypothesis without
   circularity.
4. **`SB #677` zero-carry contrast:**
   Dirac carry distributions give `∑ μ^q = 1` (`γ = 1`, zero escape), and `treeShiftR` gives
   `G = I`, `σ₂² = 1`, `δ = 0`.
5. **Non-vacuity witnesses** and principal theorem `krasikov_single_speed_holder_reduction_core`.
-/

namespace CollatzAnalytic.KrasikovSingleSpeedHolderReductionCore

open scoped BigOperators Classical
open Filter Topology
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinBase
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase

/-! ## 1. Discrete Hölder Bound & Single-Speed Bad-Mass Decay -/

/-- Discrete Hölder inequality against a `Finset` indicator with conjugate exponents `(q, q')`. -/
theorem discrete_holder_indicator {ι : Type*} [Fintype ι]
    {q q' : ℝ} (hq : 1 < q) (hq' : q' = q / (q - 1))
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (E : Finset ι) :
    ∑ i ∈ E, μ i ≤ (∑ i : ι, (μ i) ^ q) ^ (1 / q) * (E.card : ℝ) ^ (1 / q') := by
  have hconj : Real.HolderConjugate q q' := by
    rw [hq']
    exact Real.HolderConjugate.conjExponent hq
  let g : ι → ℝ := fun i => if i ∈ E then 1 else 0
  have hinner := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset ι) μ g hconj
  have hlhs : ∑ i ∈ Finset.univ, μ i * g i = ∑ i ∈ E, μ i := by
    simp only [g, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    congr 1
    ext i
    simp
  have habs_μ : ∑ i ∈ Finset.univ, |μ i| ^ q = ∑ i : ι, (μ i) ^ q :=
    Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hμ i)]
  have hq'_pos : 0 < q' := hconj.symm.pos
  have habs_g : ∑ i ∈ Finset.univ, |g i| ^ q' = (E.card : ℝ) := by
    have hterm : ∀ i : ι, |g i| ^ q' = if i ∈ E then 1 else 0 := fun i => by
      dsimp only [g]
      split_ifs
      · simp
      · simp [Real.zero_rpow hq'_pos.ne']
    simp_rw [hterm]
    simp
  rw [hlhs, habs_μ, habs_g] at hinner
  exact hinner

/-- **Exact Rényi-`q` × small-ball exponent cancellation:**
Combining `(R)` `∑ μ^q ≤ p^{-(q - 1)(1 - γ) d}` with `|E| ≤ C_sb * p^{(1 - qStar * ε / 2) d}`
yields `∑_{c ∈ E} μ c ≤ C_sb^{1/q'} * p^{(γ - qStar * ε / 2) d / q'}`. -/
theorem single_speed_holder_bad_mass_bound {ι : Type*} [Fintype ι]
    {p : ℕ} (hp : 0 < p) {q q' ε γ qStar d cSb : ℝ}
    (hq : 1 < q) (hq' : q' = q / (q - 1)) (hcSb : 0 < cSb)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (E : Finset ι)
    (hR : ∑ i : ι, (μ i) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * d))
    (hSB : (E.card : ℝ) ≤ cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * d)) :
    ∑ i ∈ E, μ i ≤ cSb ^ (1 / q') * (p : ℝ) ^ ((γ - qStar * ε / 2) * d / q') := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hq'_pos : 0 < q' := by rw [hq']; exact div_pos hq_pos hq1_pos
  have hsum_nn : 0 ≤ ∑ i : ι, (μ i) ^ q := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hμ i) q
  have h1 := discrete_holder_indicator hq hq' hμ E
  have h2 : (∑ i : ι, (μ i) ^ q) ^ (1 / q) ≤
      (p : ℝ) ^ ((-(q - 1) * (1 - γ) * d) * (1 / q)) := by
    rw [Real.rpow_mul hp_pos.le]
    exact Real.rpow_le_rpow hsum_nn hR (div_nonneg zero_le_one hq_pos.le)
  have h3 : (E.card : ℝ) ^ (1 / q') ≤
      cSb ^ (1 / q') * (p : ℝ) ^ (((1 - qStar * ε / 2) * d) * (1 / q')) := by
    have hmul : (cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * d)) ^ (1 / q') =
        cSb ^ (1 / q') * ((p : ℝ) ^ ((1 - qStar * ε / 2) * d)) ^ (1 / q') :=
      Real.mul_rpow hcSb.le (Real.rpow_nonneg hp_pos.le _)
    calc (E.card : ℝ) ^ (1 / q')
        ≤ (cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * d)) ^ (1 / q') :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hSB (div_nonneg zero_le_one hq'_pos.le)
      _ = cSb ^ (1 / q') * (p : ℝ) ^ (((1 - qStar * ε / 2) * d) * (1 / q')) := by
            rw [hmul, ← Real.rpow_mul hp_pos.le]
  have hexp_eq : (-(q - 1) * (1 - γ) * d) * (1 / q) + ((1 - qStar * ε / 2) * d) * (1 / q') =
      (γ - qStar * ε / 2) * d / q' := by
    rw [hq']; field_simp [hq_pos.ne', hq1_pos.ne']; ring
  calc ∑ i ∈ E, μ i
      ≤ (∑ i : ι, (μ i) ^ q) ^ (1 / q) * (E.card : ℝ) ^ (1 / q') := h1
    _ ≤ (p : ℝ) ^ ((-(q - 1) * (1 - γ) * d) * (1 / q)) *
          (cSb ^ (1 / q') * (p : ℝ) ^ (((1 - qStar * ε / 2) * d) * (1 / q'))) :=
        mul_le_mul h2 h3 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hp_pos.le _)
    _ = cSb ^ (1 / q') * ((p : ℝ) ^ ((-(q - 1) * (1 - γ) * d) * (1 / q)) *
          (p : ℝ) ^ (((1 - qStar * ε / 2) * d) * (1 / q'))) := by ring
    _ = cSb ^ (1 / q') * (p : ℝ) ^ ((γ - qStar * ε / 2) * d / q') := by
        rw [← Real.rpow_add hp_pos, hexp_eq]

/-- Corollary when `γ ≤ qStar * ε / 4`: explicit negative exponent `-(qStar * ε / (4 * q')) * d`. -/
theorem single_speed_holder_bad_mass_decay {ι : Type*} [Fintype ι]
    {p : ℕ} (hp : 1 ≤ p) {q q' ε γ qStar d cSb : ℝ}
    (hq : 1 < q) (hq' : q' = q / (q - 1)) (hcSb : 0 < cSb) (hd : 0 ≤ d)
    (hγ : γ ≤ qStar * ε / 4)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (E : Finset ι)
    (hR : ∑ i : ι, (μ i) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * d))
    (hSB : (E.card : ℝ) ≤ cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * d)) :
    ∑ i ∈ E, μ i ≤ cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * d) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq'_pos : 0 < q' := by rw [hq']; exact div_pos (by linarith) (by linarith)
  refine (single_speed_holder_bad_mass_bound (by omega) hq hq' hcSb hμ E hR hSB).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 ?_)
    (Real.rpow_nonneg hcSb.le _)
  have hnum : (γ - qStar * ε / 2) * d ≤ -(qStar * ε / 4) * d :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  have hdiv := div_le_div_of_nonneg_right hnum hq'_pos.le
  linarith [show -(qStar * ε / 4) * d / q' = -(qStar * ε / (4 * q')) * d by ring]

/-! ## 2. Theorem 6.1: Single-Speed Hölder Carry-Escape Step (Non-Equivalent to `Q1`) -/

/-- **Theorem 6.1 (Single-Speed Hölder Carry-Escape Step, `p = 3` / general odd prime `p`,
non-equivalent to `Q1`):**
Given a parent `x_0` with density `hb > 0`, top digit `a : ZMod (p^(l+2))`, sum window
`[sRef, sRef + J]` satisfying **(W)** (`J log 2 ≤ (ε d / 2) log p`, tail `≤ δ_0 < c_0`),
conditional carry law `μ` on `ZMod (p^(l+2))` satisfying **(R)** with `γ ≤ qStar * ε / 4`,
small-ball bound on `B_d(2^J * p^{-ε d})`, and Tree-Doubling non-zero-carry mass floor `c_0`:
1. Every word `w` inside the window whose shifted carry `2^{S_w}(a - c_w)` hits `B_d(p^{-ε d})`
   has `c_w ∈ E_a := singleSpeedBadSet a (sRef + J) (B_d(2^J * p^{-ε d}))` (single bad set!).
2. Total bad-carry mass is at most `δ_0 + C_sb^{1/q'} * p^{-(qStar * ε / (4 * q')) * d}`.
3. When `d` is large enough that `C_sb^{1/q'} * p^{-(qStar * ε / (4 * q')) * d} ≤ (c_0 - δ_0)/2`,
   the child density satisfies the explicit geometric escape lower bound
   `hchild ≥ ((c_0 - δ_0) / 2) * p^{-ε d} * hb`. -/
theorem single_speed_holder_carry_escape_step
    {p l sRef J : ℕ} [Fact p.Prime] {hp2 : p ≠ 2}
    {W : Type*} (words : Finset W)
    {π : W → ℝ} {cW : W → ZMod (p ^ (l + 2))} {sW : W → ℕ}
    {unitShift : W → (ZMod (p ^ (l + 2)))ˣ}
    {a : ZMod (p ^ (l + 2))}
    {μ : ZMod (p ^ (l + 2)) → ℝ}
    {q q' ε γ qStar cSb c0 δ0 hb hchild : ℝ}
    (hq : 1 < q) (hq' : q' = q / (q - 1)) (hcSb : 0 < cSb) (_hε : 0 < ε)
    (hγ : γ ≤ qStar * ε / 4) (_hδ0 : δ0 < c0) (hhb : 0 < hb)
    (hπ_nn : ∀ w ∈ words, 0 ≤ π w)
    (hμ_nn : ∀ c, 0 ≤ μ c)
    (hW_width : (J : ℝ) * Real.log 2 ≤ (ε * ((l + 2 : ℕ) : ℝ) / 2) * Real.log p)
    (hW_tail : ∑ w ∈ words.filter (fun w => ¬ (sRef ≤ sW w ∧ sW w ≤ sRef + J)), π w ≤ δ0)
    (hcond_dom : ∀ c : ZMod (p ^ (l + 2)),
      ∑ w ∈ words.filter (fun w => (sRef ≤ sW w ∧ sW w ≤ sRef + J) ∧ cW w = c), π w ≤ μ c)
    (hR : ∑ c : ZMod (p ^ (l + 2)), (μ c) ^ q ≤
      (p : ℝ) ^ (-(q - 1) * (1 - γ) * ((l + 2 : ℕ) : ℝ)))
    (hSB : ((syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1)
        ((p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ) / 2)))).card : ℝ) ≤
      cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * ((l + 2 : ℕ) : ℝ)))
    (hshift : ∀ w ∈ words, IsUnit (a - cW w) →
      ((unitShift w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) =
        ((twoUnit p (l + 2) hp2 ^ sW w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) * (a - cW w))
    (hc0 : c0 ≤ ∑ w ∈ words.filter (fun w => IsUnit (a - cW w)), π w)
    (hchild_ge : hb * ∑ w ∈ words.filter (fun w =>
      IsUnit (a - cW w) ∧
        (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) < syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w)),
      π w * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) ≤ hchild)
    (hd_large : cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * ((l + 2 : ℕ) : ℝ)) ≤
      (c0 - δ0) / 2) :
    let d : ℝ := ((l + 2 : ℕ) : ℝ)
    let τ : ℝ := (p : ℝ) ^ (-(ε * d))
    let Ea : Finset (ZMod (p ^ (l + 2))) :=
      singleSpeedBadSet p (l + 2) hp2 a (sRef + J) (syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1) ((2 : ℝ) ^ J * τ))
    (∀ w ∈ words.filter (fun w =>
        (IsUnit (a - cW w) ∧ syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w) ≤ τ) ∧
        (sRef ≤ sW w ∧ sW w ≤ sRef + J)), cW w ∈ Ea) ∧
    (∑ w ∈ words.filter (fun w => IsUnit (a - cW w) ∧ syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w) ≤ τ), π w ≤
      δ0 + cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * d)) ∧
    ((c0 - δ0) / 2) * (p : ℝ) ^ (-(ε * d)) * hb ≤ hchild := by
  intro d τ Ea
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hτ_nn : 0 ≤ τ := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hBsub : syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1) ((2 : ℝ) ^ J * τ) ⊆
      syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1) ((p : ℝ) ^ (-(ε * d / 2))) :=
    syrColdSet_mono p (threshold_mul_two_pow_le hp_pos hW_width)
  have hEa_card : (Ea.card : ℝ) ≤ cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * d) := by
    have hc1 : Ea.card = (syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1) ((2 : ℝ) ^ J * τ)).card :=
      singleSpeedBadSet_card_eq p (l + 2) hp2 a (sRef + J) _
    rw [hc1]
    exact (Nat.cast_le.mpr (Finset.card_le_card hBsub)).trans hSB
  have hbad_holder : ∑ c ∈ Ea, μ c ≤
      cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * d) :=
    single_speed_holder_bad_mass_decay (Fact.out : p.Prime).one_le hq hq' hcSb
      (Nat.cast_nonneg _) hγ hμ_nn Ea hR hEa_card
  let inWin : W → Prop := fun w => sRef ≤ sW w ∧ sW w ≤ sRef + J
  let isBad : W → Prop := fun w => IsUnit (a - cW w) ∧ syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w) ≤ τ
  have hbad_pull : ∀ w ∈ words.filter (fun w => isBad w ∧ inWin w), cW w ∈ Ea := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hmem, ⟨hunit, hcold⟩, hlo, hhi⟩
    have hpb := singleSpeed_window_pullback_mem p (l := l) (hp2 := hp2)
      (q := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) hτ_nn a (cW w) hlo hhi
      (hshift w hmem hunit) ((mem_syrColdSet_iff p).mpr hcold)
    simpa [Ea, inv_inv] using hpb
  have hin_le : ∑ w ∈ words.filter (fun w => isBad w ∧ inWin w), π w ≤ ∑ c ∈ Ea, μ c := by
    calc ∑ w ∈ words.filter (fun w => isBad w ∧ inWin w), π w
        = ∑ c ∈ Ea, ∑ w ∈ (words.filter (fun w => isBad w ∧ inWin w)).filter (fun w => cW w = c), π w := by
            rw [Finset.sum_fiberwise_of_maps_to hbad_pull]
      _ ≤ ∑ c ∈ Ea, μ c := Finset.sum_le_sum fun c _ => by
            have hsub : (words.filter (fun w => isBad w ∧ inWin w)).filter (fun w => cW w = c) ⊆
                words.filter (fun w => inWin w ∧ cW w = c) := fun w hw => by
              simp only [Finset.mem_filter] at hw ⊢
              exact ⟨hw.1.1, hw.1.2.2, hw.2⟩
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ =>
              hπ_nn w (Finset.mem_filter.mp hw).1).trans (hcond_dom c)
  have hout_le : ∑ w ∈ words.filter (fun w => isBad w ∧ ¬ inWin w), π w ≤ δ0 := by
    have hsub : words.filter (fun w => isBad w ∧ ¬ inWin w) ⊆ words.filter (fun w => ¬ inWin w) :=
      fun w hw => by simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ =>
      hπ_nn w (Finset.mem_filter.mp hw).1).trans hW_tail
  have hbad_split : ∑ w ∈ words.filter isBad, π w =
      ∑ w ∈ words.filter (fun w => isBad w ∧ inWin w), π w +
      ∑ w ∈ words.filter (fun w => isBad w ∧ ¬ inWin w), π w := by
    rw [← Finset.sum_filter_add_sum_filter_not (words.filter isBad) inWin]
    congr 1 <;> refine Finset.sum_congr (by ext w; simp [and_assoc]) (fun _ _ => rfl)
  have hbad_bound : ∑ w ∈ words.filter isBad, π w ≤
      δ0 + cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * d) := by
    linarith
  refine ⟨hbad_pull, hbad_bound, ?_⟩
  let isGood : W → Prop := fun w => IsUnit (a - cW w) ∧ τ < syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w)
  have hunit_split : ∑ w ∈ words.filter (fun w => IsUnit (a - cW w)), π w =
      ∑ w ∈ words.filter isGood, π w + ∑ w ∈ words.filter isBad, π w := by
    rw [← Finset.sum_filter_add_sum_filter_not (words.filter fun w => IsUnit (a - cW w))
      (fun w => τ < syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w))]
    congr 1
    · refine Finset.sum_congr (by ext w; simp [isGood, and_assoc]) (fun _ _ => rfl)
    · refine Finset.sum_congr (by ext w; simp [isBad, not_lt, and_assoc]) (fun _ _ => rfl)
  have hgood_ge : (c0 - δ0) / 2 ≤ ∑ w ∈ words.filter isGood, π w := by linarith
  calc ((c0 - δ0) / 2) * τ * hb
      ≤ (∑ w ∈ words.filter isGood, π w) * τ * hb :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgood_ge hτ_nn) hhb.le
    _ = hb * ∑ w ∈ words.filter isGood, π w * τ := by rw [Finset.sum_mul]; ring
    _ ≤ hchild := hchild_ge

/-! ## 3. Geometric-Scale Iteration to Sub-Exponential Minimum Decay (Feeds `SB #676`) -/

/-- Exact log-barrier induction along any increasing scale sequence `b : ℕ → ℕ`:
if `c_esc * p^{-ε (b_{k+1} - b_k)} * min (m (b_k)) δ_0 ≤ m (b_{k+1})`, then
`-log (m (b_k)) ≤ max (-log (m (b_0))) (-log δ_0) + k * (-log c_esc) + ε log p * (b_k - b_0)`. -/
theorem geom_scale_step_log_bound {p : ℕ} (hp : 0 < p) {m : ℕ → ℝ} {b : ℕ → ℕ}
    {ε cEsc δ0 : ℝ} (hm : ∀ M, 0 < m M) (hc0 : 0 < cEsc) (hc1 : cEsc ≤ 1)
    (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1) (hε : 0 ≤ ε)
    (hb_mono : ∀ k, b k ≤ b (k + 1))
    (hstep : ∀ k, cEsc * (p : ℝ) ^ (-(ε * ((b (k + 1) - b k : ℕ) : ℝ))) *
      min (m (b k)) δ0 ≤ m (b (k + 1))) :
    ∀ k : ℕ, -Real.log (m (b k)) ≤
      max (-Real.log (m (b 0))) (-Real.log δ0) + (k : ℝ) * (-Real.log cEsc) +
        ε * Real.log p * ((b k - b 0 : ℕ) : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hlogc_nn : 0 ≤ -Real.log cEsc := neg_nonneg.mpr (Real.log_nonpos hc0.le hc1)
  have hlogδ_nn : 0 ≤ -Real.log δ0 := neg_nonneg.mpr (Real.log_nonpos hδ0.le hδ1)
  have hlogp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  intro k
  induction k with
  | zero =>
      simp only [Nat.cast_zero, zero_mul, Nat.sub_self, mul_zero, add_zero]
      exact le_max_left _ _
  | succ k ih =>
      set d := b (k + 1) - b k
      have hmin_pos : 0 < min (m (b k)) δ0 := lt_min (hm (b k)) hδ0
      have hlhs_pos : 0 < cEsc * (p : ℝ) ^ (-(ε * (d : ℝ))) * min (m (b k)) δ0 :=
        mul_pos (mul_pos hc0 (Real.rpow_pos_of_pos hp_pos _)) hmin_pos
      have hlog := Real.log_le_log hlhs_pos (hstep k)
      rw [Real.log_mul (mul_pos hc0 (Real.rpow_pos_of_pos hp_pos _)).ne' hmin_pos.ne',
        Real.log_mul hc0.ne' (Real.rpow_pos_of_pos hp_pos _).ne',
        Real.log_rpow hp_pos] at hlog
      have hmin_log : -Real.log (min (m (b k)) δ0) = max (-Real.log (m (b k))) (-Real.log δ0) := by
        rcases le_total (m (b k)) δ0 with h | h
        · rw [min_eq_left h, max_eq_left (neg_le_neg (Real.log_le_log (hm (b k)) h))]
        · rw [min_eq_right h, max_eq_right (neg_le_neg (Real.log_le_log hδ0 h))]
      have hmax_le : max (-Real.log (m (b k))) (-Real.log δ0) ≤
          max (-Real.log (m (b 0))) (-Real.log δ0) + (k : ℝ) * (-Real.log cEsc) +
            ε * Real.log p * ((b k - b 0 : ℕ) : ℝ) := by
        refine max_le ih ?_
        have hr0 : -Real.log δ0 ≤ max (-Real.log (m (b 0))) (-Real.log δ0) := le_max_right _ _
        linarith [mul_nonneg (Nat.cast_nonneg k) hlogc_nn,
          mul_nonneg (mul_nonneg hε hlogp_nn) (Nat.cast_nonneg (b k - b 0))]
      have hb0_le : b 0 ≤ b k := by
        clear ih hstep hlog hmax_le hmin_log hlhs_pos hmin_pos d
        induction k with
        | zero => exact le_rfl
        | succ j hj => exact hj.trans (hb_mono j)
      have hsub_cast : ((b (k + 1) - b 0 : ℕ) : ℝ) = ((b k - b 0 : ℕ) : ℝ) + (d : ℝ) := by
        have : b (k + 1) - b 0 = (b k - b 0) + (b (k + 1) - b k) := by
          have := hb_mono k; omega
        exact_mod_cast this
      rw [hsub_cast]
      have hcast_k : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast_k]
      linarith

/-- One-step mild-parent Tree-Doubling propagation across an arbitrary interval `b ≤ M`. -/
lemma log_bound_of_step_floor {m : ℕ → ℝ} {η : ℝ} (hm : ∀ M, 0 < m M)
    (hη0 : 0 < η) (hfloor : ∀ M, η * m M ≤ m (M + 1)) {b M : ℕ} (hbM : b ≤ M) :
    -Real.log (m M) ≤ -Real.log (m b) + ((M - b : ℕ) : ℝ) * (-Real.log η) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hbM
  rw [Nat.add_sub_cancel_left]
  induction t with
  | zero => simp
  | succ t ih =>
      have iht := ih (Nat.le_add_right b t)
      have hlog := Real.log_le_log (mul_pos hη0 (hm (b + t))) (hfloor (b + t))
      rw [Real.log_mul hη0.ne' (hm (b + t)).ne'] at hlog
      rw [show b + (t + 1) = (b + t) + 1 by omega]
      have hcast_t : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      rw [hcast_t]
      linarith

private lemma geom_quad_lower {r : ℝ} (hr : 1 < r) (k : ℕ) :
    (k : ℝ) * ((k : ℝ) - 1) / 2 * (r - 1) ^ 2 ≤ r ^ k := by
  set A := r - 1
  have hA_pos : 0 < A := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
      have hlin : 1 + (k : ℝ) * A ≤ r ^ k := by
        have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ A) k
        simpa [A] using this
      have hstep : (k : ℝ) * ((k : ℝ) - 1) / 2 * A ^ 2 + (k : ℝ) * A ^ 2 ≤
          r ^ k * (1 + A) := by
        have h1 : (k : ℝ) * ((k : ℝ) - 1) / 2 * A ^ 2 ≤ r ^ k := ih
        have h2 : (k : ℝ) * A ^ 2 ≤ r ^ k * A := by
          have : (k : ℝ) * A ≤ r ^ k := by linarith
          nlinarith
        linarith
      have hlhs : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * A ^ 2 =
          (k : ℝ) * ((k : ℝ) - 1) / 2 * A ^ 2 + (k : ℝ) * A ^ 2 := by push_cast; ring
      rw [hlhs]
      calc (k : ℝ) * ((k : ℝ) - 1) / 2 * A ^ 2 + (k : ℝ) * A ^ 2
          ≤ r ^ k * (1 + A) := hstep
        _ = r ^ (k + 1) := by rw [pow_succ]; dsimp only [A]; ring

private lemma geom_tail_cutoff {C1 Cc A σ : ℝ} (_hC1 : 0 ≤ C1) (_hCc : 0 ≤ Cc)
    (hA : 0 < A) (hσ : 0 < σ) :
    ∃ K : ℕ, 2 ≤ K ∧
      ∀ k : ℕ, K ≤ k → ∀ bk : ℝ,
        (k : ℝ) * ((k : ℝ) - 1) / 2 * A ^ 2 ≤ bk →
        (C1 + (k : ℝ) * Cc) / bk < σ / 2 := by
  have hden_unit : 0 < σ * A ^ 2 := mul_pos hσ (pow_pos hA 2)
  obtain ⟨K1, hK1⟩ := exists_nat_gt (max 2 (8 * Cc / (σ * A ^ 2) + 2))
  obtain ⟨K2, hK2⟩ := exists_nat_gt (8 * C1 / (σ * A ^ 2) + 2)
  refine ⟨max K1 K2, ?_, fun k hk bk hbk => ?_⟩
  · have : (2 : ℝ) < (K1 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK1
    exact_mod_cast le_trans this.le (Nat.cast_le.mpr (le_max_left K1 K2))
  · have hK1_k : (K1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left K1 K2) hk
    have hK2_k : (K2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right K1 K2) hk
    have hk_gt2 : (2 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hK1 hK1_k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hq_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) / 2 * A ^ 2 :=
      mul_pos (div_pos (mul_pos (by linarith) hk1_pos) (by norm_num)) (pow_pos hA 2)
    have hbk_pos : 0 < bk := lt_of_lt_of_le hq_pos hbk
    have hK2_big : 8 * C1 / (σ * A ^ 2) < (k : ℝ) := by linarith
    have hK1_big : 8 * Cc / (σ * A ^ 2) < (k : ℝ) - 1 := by
      have := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hK1 hK1_k)
      linarith
    have h1 : 8 * C1 < (k : ℝ) * (σ * A ^ 2) := (div_lt_iff₀ hden_unit).mp hK2_big
    have h2 : 8 * Cc < ((k : ℝ) - 1) * (σ * A ^ 2) := (div_lt_iff₀ hden_unit).mp hK1_big
    have hp1 : C1 < (σ / 4) * bk := by
      have : (k : ℝ) * (σ * A ^ 2) / 8 ≤ (σ / 4) * ((k : ℝ) * ((k : ℝ) - 1) / 2 * A ^ 2) := by
        have hrel : (σ / 4) * ((k : ℝ) * ((k : ℝ) - 1) / 2 * A ^ 2) =
            ((k : ℝ) - 1) * ((k : ℝ) * (σ * A ^ 2) / 8) := by ring
        rw [hrel]
        exact le_mul_of_one_le_left (by positivity) hk1_ge1
      linarith [mul_le_mul_of_nonneg_left hbk (show 0 ≤ σ / 4 by linarith)]
    have hp2 : (k : ℝ) * Cc < (σ / 4) * bk := by
      have hmid : (k : ℝ) * (((k : ℝ) - 1) * (σ * A ^ 2) / 8) =
          (σ / 4) * ((k : ℝ) * ((k : ℝ) - 1) / 2 * A ^ 2) := by ring
      have hlow : (k : ℝ) * Cc < (k : ℝ) * (((k : ℝ) - 1) * (σ * A ^ 2) / 8) :=
        mul_lt_mul_of_pos_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left hbk (show 0 ≤ σ / 4 by linarith)]
    rw [div_lt_iff₀ hbk_pos]
    linarith

private lemma strict_mono_of_step_lt {b : ℕ → ℕ} (h : ∀ k, b k < b (k + 1)) {i j : ℕ}
    (hij : i ≤ j) : b i ≤ b j := by
  induction j with
  | zero => simp [Nat.le_zero.mp hij]
  | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (h j).le

private lemma find_scale_bracket {b : ℕ → ℕ} {r : ℝ} (hr : 1 < r) (hb0 : 1 ≤ b 0)
    (hb_geom : ∀ k, r ^ k * (b 0 : ℝ) ≤ (b k : ℝ)) {M : ℕ} (hM : b 0 ≤ M) :
    ∃ k : ℕ, b k ≤ M ∧ M < b (k + 1) := by
  have hA : 0 < r - 1 := by linarith
  have hex : ∃ n : ℕ, M < b n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((M : ℝ) / (r - 1))
    refine ⟨n, ?_⟩
    have hlin : 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) n
      simpa using this
    have h2 : (M : ℝ) < (b n : ℝ) :=
      calc (M : ℝ) < (n : ℝ) * (r - 1) := (div_lt_iff₀ hA).mp hn
        _ < 1 + (n : ℝ) * (r - 1) := by linarith
        _ ≤ r ^ n := hlin
        _ = r ^ n * 1 := by ring
        _ ≤ r ^ n * (b 0 : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hb0) (pow_nonneg (by linarith) n)
        _ ≤ (b n : ℝ) := hb_geom n
    exact_mod_cast h2
  let n₀ := Nat.find hex
  have hn₀_gt : M < b n₀ := Nat.find_spec hex
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have heq : n₀ = 0 := by omega
    rw [heq] at hn₀_gt; omega
  exact ⟨n₀ - 1, not_lt.mp (Nat.find_min hex (by omega : n₀ - 1 < n₀)),
    by rwa [Nat.sub_add_cancel hn₀_pos]⟩

/-- **Sub-exponential minimum decay from geometric-scale carry escape (feeds `SB #676`):**
If for every `σ > 0` there exist geometric-scale carry-escape parameters `(ε, θ, cEsc, δ0, r, b)`
with `ε log p + θ (-log η) < σ`, `1 < r`, `r^k * b 0 ≤ b k`, `b (k+1) - b k ≤ θ * b k + 1`,
then `Tendsto (fun M : ℕ => (m M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1)`. -/
theorem geom_scale_tendsto_root_one {p : ℕ} (hp : 1 < p) {m : ℕ → ℝ} {η : ℝ}
    (hm : ∀ M, 0 < m M) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hfloor : ∀ M, η * m M ≤ m (M + 1))
    (hup : ∀ M, m M ≤ 1)
    (hesc : ∀ σ : ℝ, 0 < σ →
      ∃ (ε θ cEsc δ0 r : ℝ) (b : ℕ → ℕ),
        0 ≤ ε ∧ 0 ≤ θ ∧ 0 < cEsc ∧ cEsc ≤ 1 ∧ 0 < δ0 ∧ δ0 ≤ 1 ∧ 1 < r ∧
        1 ≤ b 0 ∧ (∀ k, b k < b (k + 1)) ∧
        (∀ k, r ^ k * (b 0 : ℝ) ≤ (b k : ℝ)) ∧
        (∀ k, ((b (k + 1) - b k : ℕ) : ℝ) ≤ θ * (b k : ℝ) + 1) ∧
        ε * Real.log p + θ * (-Real.log η) < σ ∧
        (∀ k, cEsc * (p : ℝ) ^ (-(ε * ((b (k + 1) - b k : ℕ) : ℝ))) *
          min (m (b k)) δ0 ≤ m (b (k + 1)))) :
    Tendsto (fun M : ℕ => (m M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
  have hlogη_nn : 0 ≤ -Real.log η := neg_nonneg.mpr (Real.log_nonpos hη0.le hη1)
  have hlog_lim : Tendsto (fun M : ℕ => -Real.log (m M) / (M : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro σ hσ
    obtain ⟨ε, θ, cEsc, δ0, r, b, hε, hθ, hc0, hc1, hδ0, hδ1, hr, hb0_pos, hb_lt,
      hb_geom, hb_gap, hslope_lt, hstep⟩ := hesc (σ / 2) (by linarith)
    set C0 := max (-Real.log (m (b 0))) (-Real.log δ0)
    set Cc := -Real.log cEsc
    have hCc_nn : 0 ≤ Cc := neg_nonneg.mpr (Real.log_nonpos hc0.le hc1)
    have hC0_nn : 0 ≤ C0 := le_trans (neg_nonneg.mpr (Real.log_nonpos hδ0.le hδ1)) (le_max_right _ _)
    have hlogp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.le)
    obtain ⟨K, _, hK_tail⟩ := geom_tail_cutoff (add_nonneg hC0_nn hlogη_nn) hCc_nn (sub_pos.mpr hr) hσ
    refine ⟨b K, fun M hM => ?_⟩
    have hb0_le_K : b 0 ≤ b K := strict_mono_of_step_lt hb_lt (Nat.zero_le K)
    have hb0_le_M : b 0 ≤ M := hb0_le_K.trans hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast lt_of_lt_of_le hb0_pos hb0_le_M
    obtain ⟨k, hk_lo, hk_hi⟩ := find_scale_bracket hr hb0_pos hb_geom hb0_le_M
    have hK_le_k : K ≤ k := by
      by_contra hlt
      push Not at hlt
      have hle : b (k + 1) ≤ b K := strict_mono_of_step_lt hb_lt (Nat.succ_le_of_lt hlt)
      omega
    have hbk_le_M : (b k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_lo
    have hbk_pos : (0 : ℝ) < (b k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le hb0_pos (strict_mono_of_step_lt hb_lt (Nat.zero_le k))
    have hquad_k : (k : ℝ) * ((k : ℝ) - 1) / 2 * (r - 1) ^ 2 ≤ (b k : ℝ) := by
      calc (k : ℝ) * ((k : ℝ) - 1) / 2 * (r - 1) ^ 2
          ≤ r ^ k := geom_quad_lower hr k
        _ = r ^ k * 1 := by ring
        _ ≤ r ^ k * (b 0 : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hb0_pos) (pow_nonneg (by linarith) k)
        _ ≤ (b k : ℝ) := hb_geom k
    have htail_lt : (C0 + (-Real.log η) + (k : ℝ) * Cc) / (b k : ℝ) < σ / 2 :=
      hK_tail k hK_le_k (b k : ℝ) hquad_k
    have hlog_bk := geom_scale_step_log_bound (lt_trans Nat.zero_lt_one hp) hm hc0 hc1 hδ0 hδ1 hε
      (fun j => (hb_lt j).le) hstep k
    have hlog_M := log_bound_of_step_floor hm hη0 hfloor hk_lo
    have hgap_M : ((M - b k : ℕ) : ℝ) ≤ θ * (b k : ℝ) + 1 :=
      (Nat.cast_le.mpr (by omega : M - b k ≤ b (k + 1) - b k)).trans (hb_gap k)
    have hbk_sub : ((b k - b 0 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Nat.sub_le (b k) (b 0)).trans hk_lo
    have h1 : ((M - b k : ℕ) : ℝ) * (-Real.log η) ≤ (θ * (b k : ℝ) + 1) * (-Real.log η) :=
      mul_le_mul_of_nonneg_right hgap_M hlogη_nn
    have h2 : ε * Real.log p * ((b k - b 0 : ℕ) : ℝ) ≤ ε * Real.log p * (M : ℝ) :=
      mul_le_mul_of_nonneg_left hbk_sub (mul_nonneg hε hlogp_nn)
    have h3 : θ * (-Real.log η) * (b k : ℝ) ≤ θ * (-Real.log η) * (M : ℝ) :=
      mul_le_mul_of_nonneg_left hbk_le_M (mul_nonneg hθ hlogη_nn)
    have hnum_le : -Real.log (m M) ≤
        (C0 + (-Real.log η) + (k : ℝ) * Cc) + (ε * Real.log p + θ * (-Real.log η)) * (M : ℝ) := by
      linarith
    have hnonneg : 0 ≤ -Real.log (m M) := neg_nonneg.mpr (Real.log_nonpos (hm M).le (hup M))
    have hnn_top : 0 ≤ C0 + (-Real.log η) + (k : ℝ) * Cc :=
      add_nonneg (add_nonneg hC0_nn hlogη_nn) (mul_nonneg (Nat.cast_nonneg k) hCc_nn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnonneg hM_pos.le)]
    calc -Real.log (m M) / (M : ℝ)
        ≤ (C0 + (-Real.log η) + (k : ℝ) * Cc) / (M : ℝ) + (ε * Real.log p + θ * (-Real.log η)) := by
            rw [div_add' _ _ _ hM_pos.ne']
            exact div_le_div_of_nonneg_right hnum_le hM_pos.le
      _ ≤ (C0 + (-Real.log η) + (k : ℝ) * Cc) / (b k : ℝ) + (ε * Real.log p + θ * (-Real.log η)) :=
            add_le_add (div_le_div_of_nonneg_left hnn_top hbk_pos hbk_le_M) le_rfl
      _ < σ / 2 + σ / 2 := add_lt_add htail_lt hslope_lt
      _ = σ := by ring
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog_lim.neg
  rw [Real.exp_zero] at hexp
  refine hexp.congr' (Eventually.of_forall fun M => ?_)
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (hm M)]
  congr 1
  ring

/-! ## 4. `SB #677` Zero-Carry Disjoint-Support Contrast -/

/-- For a zero-carry Dirac distribution `μ = δ_{c₀}` on any finite type, `∑ μ^q = 1`
(zero Rényi-`q` decay, `γ = 1`) and `∑_{c ∈ E} μ c = 1` whenever `c₀ ∈ E`. -/
theorem zero_carry_dirac_renyi_eq_one {ι : Type*} [Fintype ι]
    (c0 : ι) {q : ℝ} (hq : 0 < q) (E : Finset ι) (hc0 : c0 ∈ E) :
    let μ : ι → ℝ := fun c => if c = c0 then 1 else 0
    (∑ c : ι, (μ c) ^ q = 1) ∧ (∑ c ∈ E, μ c = 1) := by
  intro μ
  refine ⟨?_, ?_⟩
  · have hterm : ∀ c : ι, (μ c) ^ q = if c = c0 then 1 else 0 := fun c => by
      dsimp only [μ]
      split_ifs
      · simp
      · simp [Real.zero_rpow hq.ne']
    simp_rw [hterm]
    simp
  · simp [μ, hc0]

/-- `SB #677` disjoint-support contrast (directly reusing `SB #711`
`treeShift_multistep_disjoint_contrast`): `G = I`, `σ₂² = 1`, `δ = 0`, and zero dispersion. -/
theorem sb677_zero_carry_escape_fails {p d0 k : ℕ} (hp : 2 ≤ p)
    (w : Fin p → Fin p → ℝ) (π : Fin p → ℝ)
    (hw : ∀ a d, 0 < w a d) (hrow : ∀ a, ∑ d : Fin p, w a d = 1) (hπ : ∀ d, 0 < π d) :
    let _ : Nonempty (Fin (p ^ (d0 + 1))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
    let _ : Nonempty (Fin (p ^ (d0 + k + 2))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
    let νd := treeShiftNu p (by omega) w π d0
    let νM := treeShiftNu p (by omega) w π (d0 + k + 1)
    let r := fun a y => treeShiftR p (by omega) w d0 a (k + 1) y
    (∀ a b, gramMatrix νd νM r a b = if a = b then 1 else 0) ∧
    sigma2Sq νd νM r = 1 ∧ doeblinFloor νM r = 0 ∧
    (∀ a, ∃ y₁ y₂, r a y₁ = 0 ∧ 0 < r a y₂) := by
  intro _ _ νd νM r
  have h := treeShift_multistep_disjoint_contrast (d0 := d0) (k := k) hp (by omega) hw hrow hπ
  exact ⟨h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ## 5. Non-Vacuity Witnesses (`example : ∃ ...`) -/

/-- Non-vacuity witness for `syrH` halving law, top-digit averaging, and pullback cardinality
at `p = 3, α = 1` (`ZMod 9`). -/
example :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (u : (ZMod (3 ^ 2))ˣ),
      (1 / 2 : ℝ) * syrH 3 (by decide) (1 / 2) 1 u ≤
        syrH 3 (by decide) (1 / 2) 1 ((twoUnit 3 2 (by decide))⁻¹ * u) ∧
      (singleSpeedBadSet 3 2 (by decide) (0 : ZMod (3 ^ 2)) 1
        (syrColdSet 3 (by decide) (1 / 2) 1 1)).card =
        (syrColdSet 3 (by decide) (1 / 2) 1 1).card ∧
      GeneratesUnits 3 2 (by decide) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨1, syrH_halving_ge 3 (by norm_num) (by norm_num) 0 1,
    singleSpeedBadSet_card_eq 3 2 (by decide) 0 1 _, generatesUnits_three_two⟩

/-- Non-vacuity witness for `single_speed_holder_bad_mass_decay` parameters in `(1, 2)`. -/
example :
    ∃ (q q' ε γ qStar cSb c0 δ0 : ℝ),
      1 < q ∧ q < 2 ∧ q' = q / (q - 1) ∧ 0 < ε ∧ 0 < qStar ∧
      γ ≤ qStar * ε / 4 ∧ 0 < cSb ∧ δ0 < c0 ∧
      c0 = 1 / 7 ∧ δ0 = 1 / 28 :=
  ⟨3 / 2, 3, 1 / 10, 1 / 80, 1 / 2, 1, 1 / 7, 1 / 28,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, rfl, rfl⟩

/-- Non-vacuity witness for the zero-carry Dirac contrast on `ZMod 9` at `q = 3/2`. -/
example :
    ∃ (μ : ZMod 9 → ℝ) (E : Finset (ZMod 9)),
      (∑ c : ZMod 9, (μ c) ^ (3 / 2 : ℝ) = 1) ∧ (∑ c ∈ E, μ c = 1) := by
  refine ⟨fun c => if c = 0 then 1 else 0, {0}, ?_, ?_⟩
  · have h := (zero_carry_dirac_renyi_eq_one (0 : ZMod 9) (q := 3 / 2) (by norm_num) {0}
      (Finset.mem_singleton_self 0)).1
    convert h using 2
    dsimp only; split_ifs <;> rfl
  · simp

/-! ## 6. Principal Theorem (`SB #712`) -/

/-- **Principal Theorem (`SB #712`, `KrasikovSingleSpeedHolderReductionCore`):**
Unconditional, non-closing Side-A synthesis (`collatz_conjecture_closed = false`; strictly
no circular `(CE) ⇒ Q1` equivalence bridge) packaging:
1. Lemma 4.4 exact halving law & cold-set containment on `syrH` (`q = 2^{-α}`),
2. Top-of-window single-speed pullback containment (`singleSpeed_window_pullback_mem`) &
   exact bijection cardinality `|E_a| = |B|`,
3. Tree-Doubling non-zero-carry mass floor constant `(2/7) / ((3/2) * (4/3)) = 1/7` exact
   (`1/28 < 1/7`) at `p = 3, α = 1`,
4. Lemma 4.2 exact top-digit uniform averaging `= 1` on `syrH` (`syrH_top_digit_avg_eq_one`),
5. Exact Rényi-`q` capacity boundary (`s_2(3, 1) = 1`, `s_{3/2}(3, 1) > 1`, `s_2(3, 2) < 1`,
   `s_2(5, 1) < 1`),
6. Theorem 6.1 discrete Hölder bad-mass decay on conditional carry law `μ`,
7. Geometric-scale iteration to sub-exponential minimum decay `(m M)^{1/M} → 1`
   (`geom_scale_tendsto_root_one`, feeding `SB #676` without circularity), and
8. `SB #677` zero-carry disjoint-support contrast. -/
theorem krasikov_single_speed_holder_reduction_core :
    (∀ (p l m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (α τ : ℝ), 0 < α →
      let q := (2 : ℝ) ^ (-α)
      (∀ y : (ZMod (p ^ (l + 2)))ˣ,
        q * syrH p hp2 q (l + 1) y ≤ syrH p hp2 q (l + 1) ((twoUnit p (l + 2) hp2)⁻¹ * y)) ∧
      ((syrColdSet p hp2 q (l + 1) τ).image (fun u => twoUnit p (l + 2) hp2 ^ m * u) ⊆
        syrColdSet p hp2 q (l + 1) ((2 : ℝ) ^ ((m : ℝ) * α) * τ))) ∧
    (∀ (p M : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod (p ^ M)) (sTop : ℕ)
        (B : Finset (ZMod (p ^ M))ˣ),
      (singleSpeedBadSet p M hp2 a sTop B).card = B.card) ∧
    (∀ (p l : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (q τ : ℝ),
      0 < q → q < 1 → 0 ≤ τ →
      ∀ (a c : ZMod (p ^ (l + 2))) (sRef sW J : ℕ), sRef ≤ sW → sW ≤ sRef + J →
      ∀ (u : (ZMod (p ^ (l + 2)))ˣ),
        (u : ZMod (p ^ (l + 2))) =
          ((twoUnit p (l + 2) hp2 ^ sW : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) * (a - c) →
        u ∈ syrColdSet p hp2 q (l + 1) τ →
        c ∈ singleSpeedBadSet p (l + 2) hp2 a (sRef + J)
          (syrColdSet p hp2 q (l + 1) (q⁻¹ ^ J * τ))) ∧
    ((2 / 7 : ℝ) / ((3 / 2 : ℝ) * (4 / 3 : ℝ)) = 1 / 7 ∧ (1 / 28 : ℝ) < 1 / 7) ∧
    (∀ (p l : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (q : ℝ), 0 < q → q < 1 →
      ∀ (c : ZMod (p ^ (l + 1))) (s : (ZMod (p ^ (l + 1)))ˣ),
        let Hext : ZMod (p ^ (l + 1)) → ℝ := fun z =>
          if hz : IsUnit z then syrH p hp2 q l hz.unit else 0
        ((syrD p (l + 1) : ℝ)⁻¹) *
          ∑ a : ZMod (p ^ (l + 1)), Hext ((s : ZMod (p ^ (l + 1))) * (a - c)) = 1) ∧
    (renyiCap 3 1 2 = 1 ∧ 1 < renyiCap 3 1 (3 / 2) ∧
      renyiCap 3 2 2 < 1 ∧ renyiCap 5 1 2 < 1) ∧
    (∀ (ι : Type*) [Fintype ι] (p : ℕ), 1 ≤ p →
      ∀ (q q' ε γ qStar d cSb : ℝ),
        1 < q → q' = q / (q - 1) → 0 < cSb → 0 ≤ d → γ ≤ qStar * ε / 4 →
        ∀ (μ : ι → ℝ), (∀ i, 0 ≤ μ i) → ∀ (E : Finset ι),
          ∑ i : ι, (μ i) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * d) →
          (E.card : ℝ) ≤ cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * d) →
          ∑ i ∈ E, μ i ≤ cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * d)) ∧
    (∀ (p : ℕ), 1 < p → ∀ (m : ℕ → ℝ) (η : ℝ),
      (∀ M, 0 < m M) → 0 < η → η ≤ 1 → (∀ M, η * m M ≤ m (M + 1)) → (∀ M, m M ≤ 1) →
      (∀ σ : ℝ, 0 < σ →
        ∃ (ε θ cEsc δ0 r : ℝ) (b : ℕ → ℕ),
          0 ≤ ε ∧ 0 ≤ θ ∧ 0 < cEsc ∧ cEsc ≤ 1 ∧ 0 < δ0 ∧ δ0 ≤ 1 ∧ 1 < r ∧
          1 ≤ b 0 ∧ (∀ k, b k < b (k + 1)) ∧
          (∀ k, r ^ k * (b 0 : ℝ) ≤ (b k : ℝ)) ∧
          (∀ k, ((b (k + 1) - b k : ℕ) : ℝ) ≤ θ * (b k : ℝ) + 1) ∧
          ε * Real.log p + θ * (-Real.log η) < σ ∧
          (∀ k, cEsc * (p : ℝ) ^ (-(ε * ((b (k + 1) - b k : ℕ) : ℝ))) *
            min (m (b k)) δ0 ≤ m (b (k + 1)))) →
      Tendsto (fun M : ℕ => (m M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1)) ∧
    (∀ (p : ℕ) (d0 k : ℕ) (hp : 2 ≤ p) (w : Fin p → Fin p → ℝ) (π : Fin p → ℝ),
      (∀ a d, 0 < w a d) → (∀ a, ∑ d : Fin p, w a d = 1) → (∀ d, 0 < π d) →
      let _ : Nonempty (Fin (p ^ (d0 + 1))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
      let _ : Nonempty (Fin (p ^ (d0 + k + 2))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
      let νd := treeShiftNu p (by omega) w π d0
      let νM := treeShiftNu p (by omega) w π (d0 + k + 1)
      let r := fun a y => treeShiftR p (by omega) w d0 a (k + 1) y
      sigma2Sq νd νM r = 1 ∧ doeblinFloor νM r = 0) := by
  refine ⟨?_, ?_, ?_, p3_one_carry_floor_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro p l m _ hp2 α τ hα q
    have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) (-α)
    have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact ⟨syrH_halving_ge p hq0 hq1 l, syrColdSet_mul_twoPow_alpha p hα l m τ⟩
  · intro p M _ hp2 a sTop B
    exact singleSpeedBadSet_card_eq p M hp2 a sTop B
  · intro p l _ hp2 q τ hq0 hq1 hτ a c sRef sW J hlo hhi u hu_eq hu_cold
    exact singleSpeed_window_pullback_mem p hq0 hq1 hτ a c hlo hhi hu_eq hu_cold
  · intro p l _ hp2 q hq0 hq1 c s
    exact syrH_top_digit_avg_eq_one p hq0 hq1 c s
  · exact ⟨renyiCap_three_one_two, renyiCap_three_one_three_halves_gt_one,
      renyiCap_three_two_two_lt_one, renyiCap_five_one_two_lt_one⟩
  · intro ι _ p hp q q' ε γ qStar d cSb hq hq' hcSb hd hγ μ hμ E hR hSB
    exact single_speed_holder_bad_mass_decay hp hq hq' hcSb hd hγ hμ E hR hSB
  · intro p hp m η hm hη0 hη1 hfloor hup hesc
    exact geom_scale_tendsto_root_one hp hm hη0 hη1 hfloor hup hesc
  · intro p d0 k hp w π hw hrow hπ _ _ νd νM r
    have h := sb677_zero_carry_escape_fails (d0 := d0) (k := k) hp w π hw hrow hπ
    exact ⟨h.2.1, h.2.2.1⟩

end CollatzAnalytic.KrasikovSingleSpeedHolderReductionCore

/- APAF Bioinformatics | KrasikovSingleSpeedHolderReductionCore.lean | Approved | 2026-12-28 -/
