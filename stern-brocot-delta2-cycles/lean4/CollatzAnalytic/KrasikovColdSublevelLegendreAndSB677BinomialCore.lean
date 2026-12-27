/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Sum
import CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialBase

/-!
# Exact `SB #677` `det1` Binomial Multifractal Spectrum & Principal `SB #704` Core

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib plus
`SB #704` Base, zero legacy `#613`/`#614`/`#689` hub imports, and zero cross-file private
helper clones):

1. **Exact `SB #677` `det1` product tree** on `Fin M → Fin p` (`p ≥ 2`, `0 < c < 1`,
   `w_hi = (p - c) / (p - 1) > 1`):
   - Exact cylinder count with `j` cold steps: `Nat.choose M j * (p - 1) ^ (M - j)` summing to `p ^ M`.
   - Exact mean `= 1`.
   - Exact negative-moment generating function for all `q : ℝ` and `M : ℕ`:
     `negMomentAvg (sb677ProdWeight p M c) q = ((c ^ (-q) + (p - 1) * w_hi ^ (-q)) / p) ^ M`.
   - Exact binomial cold-sublevel count `∑_{j ∈ Icc j₀ M} Nat.choose M j * (p - 1) ^ (M - j)`.
2. **Persistent positive multifractal spectrum `f_{SB}(γ) > 0`:**
   - Universal asymptotic theorem for all `p ≥ 2`, `0 < c < 1`, `1 < γ < 1 + log(1/c) / log p`.
   - Certified exact witnesses matching Wave L23's stdlib `Fraction` oracle at
     `p = 3, c = 1/100` (`w_hi = 299/200`, `log_3(100) > 4`, `M = 3 → 7`, `M = 4 → 9`, `M = 6 → 73`)
     and `p = 5, c = 1/100` (`w_hi = 499/400`, `M = 3 → 13`, `M = 4 → 17`).
3. **Principal declaration:** `krasikov_cold_sublevel_legendre_and_sb677_binomial_core`.
-/

namespace CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore

noncomputable section

open scoped BigOperators Classical

/-! ## 1. `SB #677` `det1` Monomial Form, Sum & Mean `= 1` -/

/-- Exact monomial form: `sb677ProdWeight p M c v = c ^ j * w_hi ^ (M - j)` for `j = coldSteps v`. -/
theorem sb677ProdWeight_eq_pow {p M : ℕ} (c : ℝ) (v : Fin M → Fin p) :
    sb677ProdWeight p M c v = c ^ coldSteps v * (sb677WHi p c) ^ (M - coldSteps v) := by
  unfold sb677ProdWeight sb677StepWeight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
    (p := fun i => (v i).val = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hcomp : (Finset.univ.filter fun i : Fin M => ¬(v i).val = 0).card = M - coldSteps v := by
    unfold coldSteps; omega
  rw [hcomp]; rfl

/-- Exact single-step sum `∑ d : Fin p, sb677StepWeight p c d = p`. -/
theorem sb677_step_sum {p : ℕ} (hp : 2 ≤ p) (c : ℝ) :
    ∑ d : Fin p, sb677StepWeight p c d = (p : ℝ) := by
  have hp0 : 0 < p := by omega
  let d0 : Fin p := ⟨0, hp0⟩
  have hcard : (Finset.univ.filter fun d : Fin p => ¬d.val = 0).card = p - 1 := by
    have hset : Finset.univ.filter (fun d : Fin p => ¬d.val = 0) = Finset.univ.erase d0 := by
      ext d; simp [d0, Fin.ext_iff]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hset0 : Finset.univ.filter (fun d : Fin p => d.val = 0) = {d0} := by
    ext d; simp [d0, Fin.ext_iff]
  unfold sb677StepWeight
  rw [Finset.sum_ite, hset0, Finset.sum_singleton, Finset.sum_const, hcard, nsmul_eq_mul]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
  rw [hcast]
  unfold sb677WHi
  field_simp [hp1_ne]
  ring

/-- Exact `M`-step product sum `∑ v, sb677ProdWeight p M c v = p ^ M`. -/
theorem sb677_prod_sum {p M : ℕ} (hp : 2 ≤ p) (c : ℝ) :
    ∑ v : Fin M → Fin p, sb677ProdWeight p M c v = (p : ℝ) ^ M := by
  unfold sb677ProdWeight
  rw [← Fintype.prod_sum]
  simp [sb677_step_sum hp c]

/-- Exact mean `= 1` for the `SB #677` `det1` product tree at all `p ≥ 2`, `M : ℕ`, `c : ℝ`. -/
theorem sb677_mean_eq_one {p M : ℕ} (hp : 2 ≤ p) (c : ℝ) :
    (∑ v : Fin M → Fin p, sb677ProdWeight p M c v) /
      (Fintype.card (Fin M → Fin p) : ℝ) = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  rw [sb677_prod_sum hp c, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  exact div_self (pow_ne_zero M hp_pos.ne')

/-! ## 2. Exact Cylinder Counts & Negative-Moment Generating Function -/

/-- Exact count of words `v : Fin M → Fin p` with a fixed cold-position subset `A`. -/
lemma sb677_fixed_set_count (p M : ℕ) (hp : 1 ≤ p) (A : Finset (Fin M)) :
    ((Finset.univ : Finset (Fin M → Fin p)).filter
      fun v => Finset.univ.filter (fun i => (v i).val = 0) = A).card =
      (p - 1) ^ (M - A.card) := by
  let S : Finset (Fin M → Fin p) := Finset.univ.filter
    fun v => Finset.univ.filter (fun i => (v i).val = 0) = A
  let d0 : Fin p := ⟨0, by omega⟩
  let nz : Type := { d : Fin p // d.val ≠ 0 }
  have hnz_card : Fintype.card nz = p - 1 := by
    have hset : (Finset.univ.filter fun d : Fin p => d.val ≠ 0) = Finset.univ.erase d0 := by
      ext d; simp [d0, Fin.ext_iff]
    rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
  have hbij : S.card = Fintype.card (∀ _ : { i : Fin M // i ∉ A }, nz) := by
    refine Finset.card_bij
      (fun v hv i => ⟨v i.val, by
        have hA : Finset.univ.filter (fun k => (v k).val = 0) = A := (Finset.mem_filter.mp hv).2
        intro h0
        have hm : i.val ∈ Finset.univ.filter (fun k => (v k).val = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        exact i.property ((Finset.ext_iff.mp hA i.val).mp hm)⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ heq => funext fun i => by
        have hA₁ : Finset.univ.filter (fun k => (v₁ k).val = 0) = A := (Finset.mem_filter.mp hv₁).2
        have hA₂ : Finset.univ.filter (fun k => (v₂ k).val = 0) = A := (Finset.mem_filter.mp hv₂).2
        by_cases hi : i ∈ A
        · have h1 : (v₁ i).val = 0 := (Finset.mem_filter.mp ((Finset.ext_iff.mp hA₁ i).mpr hi)).2
          have h2 : (v₂ i).val = 0 := (Finset.mem_filter.mp ((Finset.ext_iff.mp hA₂ i).mpr hi)).2
          exact Fin.ext (h1.trans h2.symm)
        · exact congrArg Subtype.val (congrFun heq ⟨i, hi⟩))
      (fun g _ => by
        let v : Fin M → Fin p := fun i => if hi : i ∈ A then d0 else (g ⟨i, hi⟩).val
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
          by_cases hi : i ∈ A
          · simp [hi, d0]
          · simp [hi, (g ⟨i, hi⟩).property]
        · funext j; ext; simp [v, j.property])
  rw [hbij, Fintype.card_fun, hnz_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]

/-- Exact cylinder count: words in `Fin M → Fin p` with exactly `j` cold steps number
`Nat.choose M j * (p - 1) ^ (M - j)`. -/
theorem sb677_cylinder_count {p M : ℕ} (hp : 1 ≤ p) (j : ℕ) :
    ((Finset.univ : Finset (Fin M → Fin p)).filter fun v => coldSteps v = j).card =
      Nat.choose M j * (p - 1) ^ (M - j) := by
  let supp : (Fin M → Fin p) → Finset (Fin M) :=
    fun v => Finset.univ.filter fun i : Fin M => (v i).val = 0
  let target := (Finset.univ : Finset (Fin M)).powersetCard j
  rw [Finset.card_eq_sum_card_fiberwise (f := supp) (t := target) (fun v hv => by
    have hj := (Finset.mem_filter.mp hv).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hj⟩)]
  have hfib : ∀ A ∈ target,
      (((Finset.univ : Finset (Fin M → Fin p)).filter fun v => coldSteps v = j).filter
        fun v => supp v = A).card = (p - 1) ^ (M - j) := fun A hA => by
    have hAc : A.card = j := (Finset.mem_powersetCard.mp hA).2
    have hset : (((Finset.univ : Finset (Fin M → Fin p)).filter fun v => coldSteps v = j).filter
        fun v => supp v = A) = (Finset.univ : Finset (Fin M → Fin p)).filter fun v => supp v = A := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by change (supp v).card = j; rw [h, hAc], h⟩⟩
    rw [hset, sb677_fixed_set_count p M hp A, hAc]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  congr 1
  simp [target, Finset.card_powersetCard]

/-- Exact binomial sum identity: `∑_{j=0}^{M} C(M, j) * (p - 1)^(M - j) = p ^ M`. -/
theorem sb677_cylinder_count_sum {p M : ℕ} (hp : 1 ≤ p) :
    ∑ j ∈ Finset.range (M + 1), Nat.choose M j * (p - 1) ^ (M - j) = p ^ M := by
  have h := add_pow 1 (p - 1) M
  rw [show 1 + (p - 1) = p by omega] at h; rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

/-- Exact negative-moment generating function for `SB #677` `det1` across all `q : ℝ`, `M : ℕ`:
`negMomentAvg (sb677ProdWeight p M c) q = ((c^(-q) + (p - 1) * w_hi^(-q)) / p)^M`. -/
theorem sb677_negMomentAvg_eq {p M : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (q : ℝ) :
    negMomentAvg (sb677ProdWeight p M c) q =
      ((c ^ (-q) + ((p : ℝ) - 1) * (sb677WHi p c) ^ (-q)) / (p : ℝ)) ^ M := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hstep_sum_rpow :
      ∑ d : Fin p, (sb677StepWeight p c d) ^ (-q) =
        c ^ (-q) + ((p : ℝ) - 1) * (sb677WHi p c) ^ (-q) := by
    let d0 : Fin p := ⟨0, by omega⟩
    have hset0 : Finset.univ.filter (fun d : Fin p => d.val = 0) = {d0} := by
      ext d; simp [d0, Fin.ext_iff]
    have hcard : (Finset.univ.filter fun d : Fin p => ¬d.val = 0).card = p - 1 := by
      have hset : Finset.univ.filter (fun d : Fin p => ¬d.val = 0) = Finset.univ.erase d0 := by
        ext d; simp [d0, Fin.ext_iff]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hrew : ∀ d : Fin p, (sb677StepWeight p c d) ^ (-q) =
        if d.val = 0 then c ^ (-q) else (sb677WHi p c) ^ (-q) := fun d => by
      unfold sb677StepWeight; split_ifs <;> rfl
    simp_rw [hrew]
    rw [Finset.sum_ite, hset0, Finset.sum_singleton, Finset.sum_const, hcard, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_one]
  have hprod_sum :
      ∑ v : Fin M → Fin p, (sb677ProdWeight p M c v) ^ (-q) =
        (c ^ (-q) + ((p : ℝ) - 1) * (sb677WHi p c) ^ (-q)) ^ M := by
    have hfac : ∀ v : Fin M → Fin p, (sb677ProdWeight p M c v) ^ (-q) =
        ∏ i : Fin M, (sb677StepWeight p c (v i)) ^ (-q) := fun v => by
      unfold sb677ProdWeight
      have hpr : ∀ s : Finset (Fin M),
          (∏ i ∈ s, sb677StepWeight p c (v i)) ^ (-q) =
            ∏ i ∈ s, (sb677StepWeight p c (v i)) ^ (-q) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
              Real.mul_rpow (sb677StepWeight_pos hp hc0 hc1 (v a)).le
                (Finset.prod_nonneg fun i _ => (sb677StepWeight_pos hp hc0 hc1 (v i)).le), ih]
      exact hpr Finset.univ
    simp_rw [hfac]
    have hps := (Fintype.prod_sum (fun (_ : Fin M) (d : Fin p) =>
      (sb677StepWeight p c d) ^ (-q))).symm
    simp only [hstep_sum_rpow, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hps
    exact hps
  unfold negMomentAvg
  rw [hprod_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [div_pow]

/-! ## 3. Exact Binomial Cold-Sublevel Count & Positive Multifractal Spectrum -/

/-- Monotonicity of `k ↦ c ^ k * w_hi ^ (M - k)` in `k ≤ M` for `0 < c < 1 < w_hi`. -/
lemma sb677_monomial_antitone {p M : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (h2M : j₂ ≤ M) :
    c ^ j₂ * (sb677WHi p c) ^ (M - j₂) ≤ c ^ j₁ * (sb677WHi p c) ^ (M - j₁) := by
  have hw : 1 < sb677WHi p c := sb677WHi_gt_one hp hc1
  have hw0 : 0 < sb677WHi p c := lt_trans zero_lt_one hw
  have hdiff : j₂ - j₁ = (M - j₁) - (M - j₂) := by omega
  have hc_le : c ^ (j₂ - j₁) ≤ (sb677WHi p c) ^ (j₂ - j₁) :=
    pow_le_pow_left₀ hc0.le (le_trans hc1.le hw.le) _
  calc c ^ j₂ * (sb677WHi p c) ^ (M - j₂)
      = c ^ j₁ * c ^ (j₂ - j₁) * (sb677WHi p c) ^ (M - j₂) := by
          rw [← pow_add, show j₁ + (j₂ - j₁) = j₂ by omega]
    _ ≤ c ^ j₁ * (sb677WHi p c) ^ (j₂ - j₁) * (sb677WHi p c) ^ (M - j₂) := by
          gcongr
    _ = c ^ j₁ * (sb677WHi p c) ^ (M - j₁) := by
          rw [mul_assoc, ← pow_add, show (j₂ - j₁) + (M - j₂) = M - j₁ by omega]

/-- Exact binomial cold-sublevel count: if `j₀ ≤ M + 1` is the exact threshold such that
`j ∈ [0, M]` satisfies `c^j * w_hi^(M - j) ≤ p^(-((γ - 1) * M)) ↔ j₀ ≤ j`, then
`coldCount = ∑ j ∈ Icc j₀ M, Nat.choose M j * (p - 1) ^ (M - j)`. -/
theorem sb677_coldCount_eq_binomial_tail {p M j₀ : ℕ} (hp : 2 ≤ p) {c : ℝ}
    (γ : ℝ)
    (hthr : ∀ j ≤ M,
      (c ^ j * (sb677WHi p c) ^ (M - j) ≤ (p : ℝ) ^ (-((γ - 1) * (M : ℝ)))) ↔ j₀ ≤ j) :
    coldCount (sb677ProdWeight p M c) p M γ =
      ∑ j ∈ Finset.Icc j₀ M, Nat.choose M j * (p - 1) ^ (M - j) := by
  unfold coldCount
  have hbound : ∀ v : Fin M → Fin p, coldSteps v ≤ M := fun v => by
    calc coldSteps v ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
      _ = M := Fintype.card_fin M
  rw [Finset.card_eq_sum_card_fiberwise (f := @coldSteps p M) (t := Finset.Icc j₀ M) (fun v hv => by
    have hv' : v ∈ coldSublevel (sb677ProdWeight p M c) p M γ := Finset.mem_coe.mp hv
    rw [mem_coldSublevel_iff, sb677ProdWeight_eq_pow] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨(hthr (coldSteps v) (hbound v)).mp hv', hbound v⟩))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ M := (Finset.mem_Icc.mp hj).2
  have hj_ge : j₀ ≤ j := (Finset.mem_Icc.mp hj).1
  have hset : (coldSublevel (sb677ProdWeight p M c) p M γ).filter (fun v => coldSteps v = j) =
      (Finset.univ : Finset (Fin M → Fin p)).filter (fun v => coldSteps v = j) := by
    ext v; simp only [Finset.mem_filter, mem_coldSublevel_iff, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by
      rw [sb677ProdWeight_eq_pow, h]
      exact (hthr j hj_le).mpr hj_ge, h⟩⟩
  rw [hset, sb677_cylinder_count (by omega) j]

/-- Exact maximum local dimension of `SB #677` `det1` for all `M ≥ 1`:
`d_max(M) = 1 + log (1 / c) / log p`. -/
theorem sb677_dMax_eq {p M : ℕ} (hp : 2 ≤ p) (hM : 0 < M) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    dMax (sb677ProdWeight p M c) p M ⟨fun _ => ⟨0, by omega⟩⟩ =
      1 + Real.log (1 / c) / Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hw0 : 0 < sb677WHi p c := lt_trans zero_lt_one (sb677WHi_gt_one hp hc1)
  let v0 : Fin M → Fin p := fun _ => ⟨0, by omega⟩
  have hv0_steps : coldSteps v0 = M := by
    unfold coldSteps
    have : (Finset.univ.filter fun i : Fin M => (v0 i).val = 0) = Finset.univ := by
      ext i; simp [v0]
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hmin : ∀ v : Fin M → Fin p, sb677ProdWeight p M c v0 ≤ sb677ProdWeight p M c v := fun v => by
    rw [sb677ProdWeight_eq_pow, sb677ProdWeight_eq_pow, hv0_steps]
    exact sb677_monomial_antitone hp hc0 hc1
      (by calc coldSteps v ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
            _ = M := Fintype.card_fin M) le_rfl
  have hv0_dim : localDimAt (sb677ProdWeight p M c) p M v0 =
      1 + Real.log (1 / c) / Real.log (p : ℝ) := by
    unfold localDimAt
    rw [sb677ProdWeight_eq_pow, hv0_steps, Nat.sub_self, pow_zero, mul_one, Real.log_pow,
        one_div, Real.log_inv]
    field_simp [hMr.ne', hlogp.ne']
    ring
  apply le_antisymm
  · obtain ⟨u, hu⟩ := exists_eq_dMax (sb677ProdWeight p M c) p M ⟨v0⟩
    rw [← hu, ← hv0_dim]; unfold localDimAt
    have hlog := (Real.log_le_log_iff (sb677ProdWeight_pos hp hc0 hc1 v0)
      (sb677ProdWeight_pos hp hc0 hc1 u)).mpr (hmin u)
    have hdiv := div_le_div_of_nonneg_right hlog (mul_pos hMr hlogp).le
    linarith
  · rw [← hv0_dim]
    exact localDimAt_le_dMax (sb677ProdWeight p M c) p M ⟨v0⟩ v0

/-- Single-term lower bound proving `SB #677` achieves strictly positive multifractal spectrum
whenever some `j` with `1 ≤ j < M` lies inside the cold sublevel. -/
theorem sb677_coldSpectrum_pos_of_interior {p M j : ℕ} (hp : 2 ≤ p) (hM : 0 < M)
    {c : ℝ} (γ : ℝ) (hj1 : 1 ≤ j) (hjM : j < M)
    (hcold : c ^ j * (sb677WHi p c) ^ (M - j) ≤ (p : ℝ) ^ (-((γ - 1) * (M : ℝ)))) :
    0 < coldSpectrum (sb677ProdWeight p M c) p M γ := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hden : 0 < (M : ℝ) * Real.log (p : ℝ) :=
    mul_pos (by exact_mod_cast hM) (Real.log_pos hp_gt1)
  have hsub_ge : Nat.choose M j * (p - 1) ^ (M - j) ≤
      coldCount (sb677ProdWeight p M c) p M γ := by
    unfold coldCount
    calc Nat.choose M j * (p - 1) ^ (M - j)
        = ((Finset.univ : Finset (Fin M → Fin p)).filter fun v => coldSteps v = j).card :=
          (sb677_cylinder_count (by omega) j).symm
      _ ≤ (coldSublevel (sb677ProdWeight p M c) p M γ).card := by
          apply Finset.card_le_card; intro v hv
          have hcv := (Finset.mem_filter.mp hv).2
          rw [mem_coldSublevel_iff, sb677ProdWeight_eq_pow, hcv]; exact hcold
  have hch_mono : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ M → M ≤ Nat.choose M k := by
    intro k hk h2k
    induction k with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn; simp
      · have hih := ih (by omega) (by omega)
        have hrec := Nat.choose_succ_right_eq M n
        have hnk : n + 1 ≤ M - n := by omega
        have hmul : Nat.choose M n * (n + 1) ≤ Nat.choose M (n + 1) * (n + 1) := by
          rw [hrec]
          exact Nat.mul_le_mul_left _ hnk
        exact le_trans hih (Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos n))
  have hch_ge : 2 ≤ Nat.choose M j := by
    refine le_trans (show 2 ≤ M by omega) ?_
    by_cases hh : 2 * j ≤ M
    · exact hch_mono j hj1 hh
    · rw [← Nat.choose_symm hjM.le]
      exact hch_mono (M - j) (by omega) (by omega)
  have hpow_ge : 1 ≤ (p - 1) ^ (M - j) := Nat.one_le_pow _ _ (by omega)
  have hcnt_ge2 : (2 : ℝ) ≤ (coldCount (sb677ProdWeight p M c) p M γ : ℝ) := by
    exact_mod_cast (show 2 ≤ coldCount (sb677ProdWeight p M c) p M γ by nlinarith)
  unfold coldSpectrum
  exact div_pos (Real.log_pos (lt_of_lt_of_le one_lt_two hcnt_ge2)) hden

/-- Universal asymptotic persistence of `SB #677`'s positive multifractal spectrum:
for every `p ≥ 2`, `0 < c < 1`, and `1 < γ < 1 + log(1/c) / log p`, there exists `M₀` such that
`f_{SB}(M, γ) > 0` for all `M ≥ M₀`. -/
theorem sb677_persistent_positive_spectrum {p : ℕ} (hp : 2 ≤ p) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) {γ : ℝ} (hγ1 : 1 < γ)
    (hγ2 : γ < 1 + Real.log (1 / c) / Real.log (p : ℝ)) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀, 0 < coldSpectrum (sb677ProdWeight p M c) p M γ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hw_gt1 : 1 < sb677WHi p c := sb677WHi_gt_one hp hc1
  have hw_pos : 0 < sb677WHi p c := lt_trans zero_lt_one hw_gt1
  have hlogw : 0 < Real.log (sb677WHi p c) := Real.log_pos hw_gt1
  have hlogc : 0 < Real.log (1 / c) := Real.log_pos (by rw [one_lt_div hc0]; exact hc1)
  have hden : 0 < Real.log (1 / c) + Real.log (sb677WHi p c) := add_pos hlogc hlogw
  let θ : ℝ := ((γ - 1) * Real.log (p : ℝ) + Real.log (sb677WHi p c)) /
    (Real.log (1 / c) + Real.log (sb677WHi p c))
  have hθ_pos : 0 < θ := div_pos (add_pos (mul_pos (by linarith) hlogp) hlogw) hden
  have hγ_log : (γ - 1) * Real.log (p : ℝ) < Real.log (1 / c) := by
    have : γ - 1 < Real.log (1 / c) / Real.log (p : ℝ) := by linarith
    exact (lt_div_iff₀ hlogp).mp this
  have hθ_lt1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 / (1 - θ))
  refine ⟨max M₀ 2, le_trans (by decide : 1 ≤ 2) (le_max_right _ _), fun M hM => ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (by decide) (le_trans (le_max_right _ _) hM)
  have hM_real : 2 / (1 - θ) < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast le_trans (le_max_left _ _) hM)
  have hgap : 2 < (1 - θ) * (M : ℝ) := by
    have h1θ : 0 < 1 - θ := by linarith
    exact (div_lt_iff₀ h1θ).mp hM_real |> fun h => by linarith
  let j : ℕ := Nat.ceil (θ * (M : ℝ))
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun hz => by
    have hle : θ * (M : ℝ) ≤ 0 := by
      have hceil : θ * (M : ℝ) ≤ (j : ℝ) := Nat.le_ceil _
      rwa [hz, Nat.cast_zero] at hceil
    have : 0 < θ * (M : ℝ) := mul_pos hθ_pos (by exact_mod_cast hM_pos)
    linarith
  have hj_lt : (j : ℝ) < θ * (M : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg hθ_pos.le (Nat.cast_nonneg M))
  have hjM : j < M := by
    have : (j : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast this
  have hj_ge : θ * (M : ℝ) ≤ (j : ℝ) := Nat.le_ceil _
  have hcold : c ^ j * (sb677WHi p c) ^ (M - j) ≤ (p : ℝ) ^ (-((γ - 1) * (M : ℝ))) := by
    have hLpos : 0 < c ^ j * (sb677WHi p c) ^ (M - j) := mul_pos (pow_pos hc0 j) (pow_pos hw_pos _)
    have hRpos : 0 < (p : ℝ) ^ (-((γ - 1) * (M : ℝ))) := Real.rpow_pos_of_pos hp_pos _
    rw [← Real.log_le_log_iff hLpos hRpos,
        Real.log_mul (pow_pos hc0 j).ne' (pow_pos hw_pos _).ne',
        Real.log_pow, Real.log_pow, Real.log_rpow hp_pos,
        Nat.cast_sub hjM.le]
    have hlc : Real.log c = -Real.log (1 / c) := by rw [one_div, Real.log_inv, neg_neg]
    have hmul : ((γ - 1) * Real.log (p : ℝ) + Real.log (sb677WHi p c)) * (M : ℝ) ≤
        (j : ℝ) * (Real.log (1 / c) + Real.log (sb677WHi p c)) := by
      have : θ * (M : ℝ) * (Real.log (1 / c) + Real.log (sb677WHi p c)) ≤
          (j : ℝ) * (Real.log (1 / c) + Real.log (sb677WHi p c)) :=
        mul_le_mul_of_nonneg_right hj_ge hden.le
      have hθm : θ * (Real.log (1 / c) + Real.log (sb677WHi p c)) =
          (γ - 1) * Real.log (p : ℝ) + Real.log (sb677WHi p c) := div_mul_cancel₀ _ hden.ne'
      calc ((γ - 1) * Real.log (p : ℝ) + Real.log (sb677WHi p c)) * (M : ℝ)
          = θ * (M : ℝ) * (Real.log (1 / c) + Real.log (sb677WHi p c)) := by
              rw [← hθm]; ring
        _ ≤ (j : ℝ) * (Real.log (1 / c) + Real.log (sb677WHi p c)) := this
    rw [hlc]; linarith
  exact sb677_coldSpectrum_pos_of_interior hp hM_pos γ hj1 hjM hcold

/-! ## 4. Certified Exact Witnesses (`p = 3` and `p = 5`, `c = 1/100`) -/

/-- Exact `w_hi` and `d_max` witnesses at `p = 3, c = 1/100` (`w_hi = 299/200`, `log_3(100) > 4`)
and `p = 5, c = 1/100` (`w_hi = 499/400`, `log_5(100) > 2`). -/
theorem sb677_certified_params_and_dmax :
    sb677WHi 3 (1 / 100 : ℝ) = 299 / 200 ∧
    sb677WHi 5 (1 / 100 : ℝ) = 499 / 400 ∧
    (4 : ℝ) < Real.log (100 : ℝ) / Real.log (3 : ℝ) ∧
    (2 : ℝ) < Real.log (100 : ℝ) / Real.log (5 : ℝ) ∧
    (∀ M : ℕ, 0 < M →
      (5 : ℝ) < dMax (sb677ProdWeight 3 M (1 / 100 : ℝ)) 3 M ⟨fun _ => ⟨0, by decide⟩⟩) ∧
    (∀ M : ℕ, 0 < M →
      (3 : ℝ) < dMax (sb677ProdWeight 5 M (1 / 100 : ℝ)) 5 M ⟨fun _ => ⟨0, by decide⟩⟩) := by
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog5 : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  have h3_4 : (4 : ℝ) < Real.log (100 : ℝ) / Real.log (3 : ℝ) := by
    rw [lt_div_iff₀ hlog3]
    have hpow : (3 : ℝ) ^ (4 : ℕ) < (100 : ℝ) := by norm_num
    have := (Real.log_lt_log_iff (by norm_num) (by norm_num)).mpr hpow
    rwa [Real.log_pow] at this
  have h5_2 : (2 : ℝ) < Real.log (100 : ℝ) / Real.log (5 : ℝ) := by
    rw [lt_div_iff₀ hlog5]
    have hpow : (5 : ℝ) ^ (2 : ℕ) < (100 : ℝ) := by norm_num
    have := (Real.log_lt_log_iff (by norm_num) (by norm_num)).mpr hpow
    rwa [Real.log_pow] at this
  refine ⟨by unfold sb677WHi; norm_num, by unfold sb677WHi; norm_num, h3_4, h5_2, ?_, ?_⟩
  · intro M hM
    rw [sb677_dMax_eq (by decide) hM (by norm_num) (by norm_num)]
    have h100 : (1 : ℝ) / (1 / 100) = 100 := by norm_num
    rw [h100]; linarith
  · intro M hM
    rw [sb677_dMax_eq (by decide) hM (by norm_num) (by norm_num)]
    have h100 : (1 : ℝ) / (1 / 100) = 100 := by norm_num
    rw [h100]; linarith

/-- Certified exact binomial cold counts matching `exact_multifractal_verification.json`:
- `p = 3, c = 1/100, M = 3, γ = 3`: `j₀ = 2`, `coldCount = 7`, `f_3(3) > 0`;
- `p = 3, c = 1/100, M = 4, γ = 3`: `j₀ = 3`, `coldCount = 9`, `f_4(3) = 1/2 > 0`;
- `p = 3, c = 1/100, M = 6, γ = 3`: `j₀ = 4`, `coldCount = 73`, `f_6(3) > 0`;
- `p = 5, c = 1/100, M = 3, γ = 5/2`: `j₀ = 2`, `coldCount = 13`, `f_3(5/2) > 0`;
- `p = 5, c = 1/100, M = 4, γ = 3`: `j₀ = 3`, `coldCount = 17`, `f_4(3) > 0`. -/
theorem sb677_certified_cold_counts :
    coldCount (sb677ProdWeight 3 3 (1 / 100 : ℝ)) 3 3 3 = 7 ∧
    coldCount (sb677ProdWeight 3 4 (1 / 100 : ℝ)) 3 4 3 = 9 ∧
    coldCount (sb677ProdWeight 3 6 (1 / 100 : ℝ)) 3 6 3 = 73 ∧
    coldCount (sb677ProdWeight 5 3 (1 / 100 : ℝ)) 5 3 (5 / 2 : ℝ) = 13 ∧
    coldCount (sb677ProdWeight 5 4 (1 / 100 : ℝ)) 5 4 3 = 17 ∧
    0 < coldSpectrum (sb677ProdWeight 3 4 (1 / 100 : ℝ)) 3 4 3 ∧
    coldSpectrum (sb677ProdWeight 3 4 (1 / 100 : ℝ)) 3 4 3 = (1 / 2 : ℝ) ∧
    0 < coldSpectrum (sb677ProdWeight 5 4 (1 / 100 : ℝ)) 5 4 3 := by
  have hw3 : sb677WHi 3 (1 / 100 : ℝ) = 299 / 200 := by unfold sb677WHi; norm_num
  have hw5 : sb677WHi 5 (1 / 100 : ℝ) = 499 / 400 := by unfold sb677WHi; norm_num
  have h3_3 : coldCount (sb677ProdWeight 3 3 (1 / 100 : ℝ)) 3 3 3 = 7 := by
    rw [sb677_coldCount_eq_binomial_tail (p := 3) (M := 3) (j₀ := 2) (by decide) 3]
    · decide
    · intro j hj; rw [hw3]
      push_cast
      rw [show ((3 : ℝ) ^ (-(((3 : ℝ) - 1) * (3 : ℝ)))) = 1 / 729 by
        rw [show -(((3 : ℝ) - 1) * (3 : ℝ)) = (-6 : ℤ) by norm_num, Real.rpow_intCast]; norm_num]
      interval_cases j <;> norm_num
  have h3_4 : coldCount (sb677ProdWeight 3 4 (1 / 100 : ℝ)) 3 4 3 = 9 := by
    rw [sb677_coldCount_eq_binomial_tail (p := 3) (M := 4) (j₀ := 3) (by decide) 3]
    · decide
    · intro j hj; rw [hw3]
      push_cast
      rw [show ((3 : ℝ) ^ (-(((3 : ℝ) - 1) * (4 : ℝ)))) = 1 / 6561 by
        rw [show -(((3 : ℝ) - 1) * (4 : ℝ)) = (-8 : ℤ) by norm_num, Real.rpow_intCast]; norm_num]
      interval_cases j <;> norm_num
  have h3_6 : coldCount (sb677ProdWeight 3 6 (1 / 100 : ℝ)) 3 6 3 = 73 := by
    rw [sb677_coldCount_eq_binomial_tail (p := 3) (M := 6) (j₀ := 4) (by decide) 3]
    · decide
    · intro j hj; rw [hw3]
      push_cast
      rw [show ((3 : ℝ) ^ (-(((3 : ℝ) - 1) * (6 : ℝ)))) = 1 / 531441 by
        rw [show -(((3 : ℝ) - 1) * (6 : ℝ)) = (-12 : ℤ) by norm_num, Real.rpow_intCast]; norm_num]
      interval_cases j <;> norm_num
  have h5_3 : coldCount (sb677ProdWeight 5 3 (1 / 100 : ℝ)) 5 3 (5 / 2 : ℝ) = 13 := by
    rw [sb677_coldCount_eq_binomial_tail (p := 5) (M := 3) (j₀ := 2) (by decide) (5 / 2 : ℝ)]
    · decide
    · intro j hj; rw [hw5]
      have hlo : (1 / 3125 : ℝ) ≤ (5 : ℝ) ^ (-(((5 / 2 : ℝ) - 1) * (3 : ℝ))) := by
        rw [show (1 / 3125 : ℝ) = (5 : ℝ) ^ (-5 : ℝ) by
          rw [show (-5 : ℝ) = (-5 : ℤ) by norm_num, Real.rpow_intCast]; norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hhi : (5 : ℝ) ^ (-(((5 / 2 : ℝ) - 1) * (3 : ℝ))) ≤ (1 / 625 : ℝ) := by
        rw [show (1 / 625 : ℝ) = (5 : ℝ) ^ (-4 : ℝ) by
          rw [show (-4 : ℝ) = (-4 : ℤ) by norm_num, Real.rpow_intCast]; norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      interval_cases j
      · constructor <;> intro h <;> linarith [show ((1 / 100 : ℝ) ^ 0 * (499 / 400 : ℝ) ^ 3) > 1 / 625 by norm_num]
      · constructor <;> intro h <;> linarith [show ((1 / 100 : ℝ) ^ 1 * (499 / 400 : ℝ) ^ 2) > 1 / 625 by norm_num]
      · exact ⟨fun _ => by omega, fun _ => le_trans (by norm_num) hlo⟩
      · exact ⟨fun _ => by omega, fun _ => le_trans (by norm_num) hlo⟩
  have h5_4 : coldCount (sb677ProdWeight 5 4 (1 / 100 : ℝ)) 5 4 3 = 17 := by
    rw [sb677_coldCount_eq_binomial_tail (p := 5) (M := 4) (j₀ := 3) (by decide) 3]
    · decide
    · intro j hj; rw [hw5]
      push_cast
      rw [show ((5 : ℝ) ^ (-(((3 : ℝ) - 1) * (4 : ℝ)))) = 1 / 390625 by
        rw [show -(((3 : ℝ) - 1) * (4 : ℝ)) = (-8 : ℤ) by norm_num, Real.rpow_intCast]; norm_num]
      interval_cases j <;> norm_num
  have hspec3_4 : coldSpectrum (sb677ProdWeight 3 4 (1 / 100 : ℝ)) 3 4 3 = (1 / 2 : ℝ) := by
    unfold coldSpectrum
    rw [h3_4]
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have h9 : Real.log ((9 : ℕ) : ℝ) = 2 * Real.log (3 : ℝ) := by
      rw [show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    rw [h9]; field_simp [hlog3.ne']; norm_num
  have hspec5_4 : 0 < coldSpectrum (sb677ProdWeight 5 4 (1 / 100 : ℝ)) 5 4 3 := by
    unfold coldSpectrum
    rw [h5_4]
    have hlog5 : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
    exact div_pos (Real.log_pos (by norm_num)) (by positivity)
  exact ⟨h3_3, h3_4, h3_6, h5_3, h5_4, by rw [hspec3_4]; norm_num, hspec3_4, hspec5_4⟩

/-! ## 5. Principal Declaration (`SB #704`) -/

/-- Principal `SB #704` theorem (`collatz_conjecture_closed = false`): Part A (`Pattern #8`
extinction, negative-moment Markov/Legendre bounds, cold-tree branching) and Part B (`SB #677`
`det1` binomial counts, mean `1`, negative-moment generating function, positive spectrum, and
certified `p = 3, 5` witnesses at `c = 1/100`). -/
theorem krasikov_cold_sublevel_legendre_and_sb677_binomial_core :
    (∀ {α : Type} [Fintype α] (H : α → ℝ) {p M : ℕ},
      1 < p → 0 < M → (∀ u, 0 < H u) → ∀ (hne : Nonempty α) (γ : ℝ),
        (coldSublevel H p M γ = ∅ ↔ ∀ u : α, (p : ℝ) ^ (-((γ - 1) * (M : ℝ))) < H u) ∧
        (coldSublevel H p M γ = ∅ ↔ dMax H p M hne < γ)) ∧
    (∀ {α : Type} [Fintype α] (H : α → ℝ) {p M : ℕ},
      1 < p → 0 < M → (∀ u, 0 < H u) → Nonempty α → Fintype.card α ≤ p ^ M →
      ∀ (γ : ℝ) {q : ℝ}, 0 ≤ q →
        (coldCount H p M γ : ℝ) / (Fintype.card α : ℝ) ≤
          (p : ℝ) ^ (-((γ - 1) * q * (M : ℝ))) * negMomentAvg H q ∧
        (1 ≤ coldCount H p M γ →
          coldSpectrum H p M γ ≤ legendreUpper H p M γ q ∧
          coldSpectrum H p M γ ≤ legendreInf H p M γ)) ∧
    (∀ {I J : Type} [DecidableEq I] [DecidableEq J]
      (proj : J → I) (S_prev : Finset I) (S_next : Finset J),
        S_next.card =
          (∑ u₀ ∈ S_prev, coldChildrenCount proj S_next u₀) +
            spontaneousBirths proj S_prev S_next ∧
        (0 < S_prev.card → spontaneousBirths proj S_prev S_next = 0 →
          condBranching proj S_prev S_next < 1 → S_next.card < S_prev.card)) ∧
    (∀ {p M : ℕ}, 2 ≤ p → ∀ {c : ℝ}, 0 < c → c < 1 →
      1 < sb677WHi p c ∧
      (∀ j : ℕ,
        ((Finset.univ : Finset (Fin M → Fin p)).filter fun v => coldSteps v = j).card =
          Nat.choose M j * (p - 1) ^ (M - j)) ∧
      (∑ j ∈ Finset.range (M + 1), Nat.choose M j * (p - 1) ^ (M - j) = p ^ M) ∧
      ((∑ v : Fin M → Fin p, sb677ProdWeight p M c v) /
        (Fintype.card (Fin M → Fin p) : ℝ) = 1) ∧
      (∀ q : ℝ, negMomentAvg (sb677ProdWeight p M c) q =
        ((c ^ (-q) + ((p : ℝ) - 1) * (sb677WHi p c) ^ (-q)) / (p : ℝ)) ^ M)) ∧
    (∀ {p : ℕ}, 2 ≤ p → ∀ {c : ℝ}, 0 < c → c < 1 → ∀ {γ : ℝ}, 1 < γ →
      γ < 1 + Real.log (1 / c) / Real.log (p : ℝ) →
      ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀, 0 < coldSpectrum (sb677ProdWeight p M c) p M γ) ∧
    (coldCount (sb677ProdWeight 3 3 (1 / 100 : ℝ)) 3 3 3 = 7 ∧
     coldCount (sb677ProdWeight 3 4 (1 / 100 : ℝ)) 3 4 3 = 9 ∧
     coldCount (sb677ProdWeight 3 6 (1 / 100 : ℝ)) 3 6 3 = 73 ∧
     coldCount (sb677ProdWeight 5 3 (1 / 100 : ℝ)) 5 3 (5 / 2 : ℝ) = 13 ∧
     coldCount (sb677ProdWeight 5 4 (1 / 100 : ℝ)) 5 4 3 = 17 ∧
     sb677WHi 3 (1 / 100 : ℝ) = 299 / 200 ∧
     sb677WHi 5 (1 / 100 : ℝ) = 499 / 400 ∧
     (4 : ℝ) < Real.log (100 : ℝ) / Real.log (3 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α _ H p M hp hM hH hne γ
    exact ⟨coldSublevel_eq_empty_iff H p M γ,
           coldSublevel_eq_empty_iff_dMax_lt H hp hM hH hne γ⟩
  · intro α _ H p M hp hM hH hne hcard γ q hq
    exact ⟨coldCount_div_card_le_negMomentAvg H hp.le hH hne γ hq, fun hpos =>
      ⟨coldSpectrum_le_legendreUpper H hp hM hH hne hcard γ hpos hq,
       coldSpectrum_le_legendreInf H hp hM hH hne hcard γ hpos⟩⟩
  · intro I J _ _ proj S_prev S_next
    exact ⟨coldBranching_card_eq proj S_prev S_next,
           fun hprev hzero hsub => coldBranching_subcritical_lt proj S_prev S_next hprev hzero hsub⟩
  · intro p M hp c hc0 hc1
    exact ⟨sb677WHi_gt_one hp hc1,
           fun j => sb677_cylinder_count (by omega) j,
           sb677_cylinder_count_sum (by omega),
           sb677_mean_eq_one hp c,
           fun q => sb677_negMomentAvg_eq hp hc0 hc1 q⟩
  · intro p hp c hc0 hc1 γ hγ1 hγ2
    exact sb677_persistent_positive_spectrum hp hc0 hc1 hγ1 hγ2
  · obtain ⟨h33, h34, h36, h53, h54, _, _, _⟩ := sb677_certified_cold_counts
    obtain ⟨hw3, hw5, hlog3, _, _, _⟩ := sb677_certified_params_and_dmax
    exact ⟨h33, h34, h36, h53, h54, hw3, hw5, hlog3⟩

end

end CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore

/- APAF Bioinformatics | KrasikovColdSublevelLegendreAndSB677BinomialCore.lean | Approved | 2026-12-27 -/
