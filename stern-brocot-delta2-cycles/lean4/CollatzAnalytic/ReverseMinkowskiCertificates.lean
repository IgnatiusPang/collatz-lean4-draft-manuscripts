/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ReverseMinkowskiInductionAndBarrier

/-!
# Exact Closed-Form Reverse-Minkowski Eigenpairs & Compact `k = 3` Certificates (`SB #727`)

Unconditional, non-closing Category `L-B` module (`collatz_conjecture_closed = false`,
`wall3_q1_closed = false`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides, zero direct `#613`/`#614`/`#689` legacy hub imports, zero `MeasureTheory`):

1. `p3_k1_rm_inf_exact_eigenpair`: all-`α > 0`, all-`3 ∤ c` exact closed-form `k = 1, β = ∞`
   eigenvalue `λ = 3 q^3 / (1 + q^2 + q^4) < 1` (`q = 2^{-α}`, specialisations `2/7` and `4/91`).
2. `p5_k1_a1_exact_and_four_regime_separation`: exact `p = 5, α = 1` eigenvalue `2206 / 13981`
   and 4-regime ordering across `p3_a2`, `p5_a1`, `p3_a1`, and `p5_twin`.
3. `rm_local_res_sound_p3_a1`: Euler-cycle soundness lemma turning a 2-term local `Int`
   resolvent inequality into a certified lower bound on `rmLiftOp 3 1 k 1`.
4. Pure `decide` integer verification of compact `p = 3, α = 1` certificates:
   - `k = 2, β = ∞`: `23 / 40` (`α_max ≤ 1.503713`)
   - `k = 3, β = ∞`: `89 / 125` (`α_max ≤ 1.309188`, beating `SB #725` `1.821173`)
   - `k = 3, β = 1`: `881 / 1000` (`ψ(-1) ≤ 0.115325`)
   - `k = 3, β = 2`: `851 / 1000` (`ψ(-2) ≤ 0.293722`)
-/

namespace CollatzAnalytic.ReverseMinkowskiCertificates

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase
open CollatzAnalytic.KrasikovAllAlphaTreeDoublingBase
open CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsBase
open CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsCore
open CollatzAnalytic.ReverseMinkowskiOperatorBase
open CollatzAnalytic.ReverseMinkowskiInductionAndBarrier

/-! ## 1. All-`α > 0` Exact `p = 3, k = 1, β = ∞` Closed-Form Eigenpair -/

private lemma p3_k1_c1_rm_inf_eigenpair {α : ℝ} (hα : 0 < α) :
    let q := (2 : ℝ) ^ (-α)
    let lam := 3 * q ^ 3 / (1 + q ^ 2 + q ^ 4)
    let w : ℕ → ℝ := fun u => if u = 1 then q else 1
    lam < 1 ∧ ∀ r ∈ coprimeModP 3 1, rmOpInf 3 1 1 α w r = lam * w r := by
  intro q lam w
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set d : ℝ := 1 + q ^ 2 + q ^ 4
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have h1q : 0 < 1 - q := by linarith
  have h1q6 : 0 < 1 - q ^ 6 := by linarith [pow_lt_one₀ hq_pos.le hq_lt1 (by decide : 6 ≠ 0)]
  have hlam_lt1 : lam < 1 := by
    dsimp [lam]; rw [div_lt_one hd_pos]
    have h1 : 0 < (1 - q) ^ 2 * (1 + 2 * q + 2 * q ^ 2) + q ^ 2 * (1 - q) := by positivity
    nlinarith [sq_nonneg (q - 1), sq_nonneg (q ^ 2 - q)]
  -- Direct exact evaluation of dualCP 3 1 2 w on R_2 = {1,2,4,5,7,8}:
  -- oddChildModP 3 1 2 1 = 2 (w=q), oddChildModP 3 1 2 2 = 8 (w=1), else 0.
  have hd_eval : ∀ v : ℕ, dualCP 3 1 2 w v = if v = 2 then q else if v = 8 then 1 else 0 := fun v => by
    unfold dualCP
    rw [show (2 : ℕ) - 1 = 1 by rfl, show coprimeModP 3 1 = {1, 2} by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
        show oddChildModP 3 1 2 1 = 2 by decide, show oddChildModP 3 1 2 2 = 8 by decide]
    dsimp only [w]
    by_cases h2 : v = 2
    · subst h2; norm_num
    · by_cases h8 : v = 8
      · subst h8; norm_num
      · simp [Ne.symm h2, Ne.symm h8, h2, h8]
  have hfac : ∀ s : ℕ, rmLiftOp 3 1 1 α w s =
      3 / (1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5) *
        ∑ j ∈ Finset.range 6, q ^ j * (if mul2PowP 3 2 j s = 2 then q else if mul2PowP 3 2 j s = 8 then 1 else 0) := by
    intro s; rw [rmLiftOp_eq_cycle_sum (by decide) hα w s, show Nat.totient (3 ^ 2) = 6 by decide,
        show ((3 : ℕ) : ℝ) = 3 by norm_num, Finset.mul_sum, Finset.mul_sum]
    have hD : 1 - q ^ 6 = (1 - q) * (1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5) := by ring
    have hS : 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 ≠ 0 := by positivity
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd_eval]; rw [show (2 : ℝ) ^ (-α) = q from rfl, hD]; field_simp [h1q.ne', hS]
  have hden_eq : (1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5) = (1 + q) * d := by dsimp [d]; ring
  have hsum_q : 0 < 1 + q := by linarith
  have hev : ∀ (s a b c d1 e f : ℕ), mul2PowP 3 2 0 s = a → mul2PowP 3 2 1 s = b → mul2PowP 3 2 2 s = c →
      mul2PowP 3 2 3 s = d1 → mul2PowP 3 2 4 s = e → mul2PowP 3 2 5 s = f →
      rmLiftOp 3 1 1 α w s = 3 / ((1 + q) * d) *
        ((if a = 2 then q else if a = 8 then 1 else 0) + q * (if b = 2 then q else if b = 8 then 1 else 0) +
         q ^ 2 * (if c = 2 then q else if c = 8 then 1 else 0) + q ^ 3 * (if d1 = 2 then q else if d1 = 8 then 1 else 0) +
         q ^ 4 * (if e = 2 then q else if e = 8 then 1 else 0) + q ^ 5 * (if f = 2 then q else if f = 8 then 1 else 0)) := by
    intro s a b c d1 e f ha hb hc hd1 he hf
    rw [hfac s, hden_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        ha, hb, hc, hd1, he, hf]; norm_num
  have hf1 : rmLiftOp 3 1 1 α w 1 = 3 * q ^ 2 * (1 + q) / ((1 + q) * d) := by
    rw [hev 1 1 2 4 8 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num; ring
  have hf2 : rmLiftOp 3 1 1 α w 2 = 3 * q * (1 + q) / ((1 + q) * d) := by
    rw [hev 2 2 4 8 7 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num; ring
  have hf4 : rmLiftOp 3 1 1 α w 4 = 3 * (q + q ^ 6) / ((1 + q) * d) := by
    rw [hev 4 4 8 7 5 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num; ring
  have hf5 : rmLiftOp 3 1 1 α w 5 = 3 * q ^ 3 / d := by
    rw [hev 5 5 1 2 4 8 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num; field_simp [hsum_q.ne', hd_pos.ne']
  have hf7 : rmLiftOp 3 1 1 α w 7 = 3 * q ^ 4 / d := by
    rw [hev 7 7 5 1 2 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num; field_simp [hsum_q.ne', hd_pos.ne']
  have hf8 : rmLiftOp 3 1 1 α w 8 = 3 * (1 + q ^ 5) / ((1 + q) * d) := by
    rw [hev 8 8 7 5 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num; ring
  refine ⟨hlam_lt1, fun r hr => ?_⟩
  rw [rmOpInf_eq_inf' (by decide : 0 < 3)]
  have hrc : r = 1 ∨ r = 2 := by simpa [show coprimeModP 3 1 = {1, 2} by decide] using hr
  have h1q2 : 0 ≤ 1 - q ^ 2 := by linarith [pow_lt_one₀ hq_pos.le hq_lt1 (by decide : 2 ≠ 0)]
  rcases hrc with rfl | rfl
  · have hval : lam * w 1 = 3 * q ^ 4 / d := by dsimp [lam, w, d]; ring
    rw [hval]; refine le_antisymm ((Finset.inf'_le _ (by decide : 2 ∈ Finset.range 3)).trans_eq (by simpa using hf7))
      (Finset.le_inf' _ _ fun t ht => ?_)
    have htc : t = 0 ∨ t = 1 ∨ t = 2 := by have := Finset.mem_range.mp ht; omega
    rcases htc with rfl | rfl | rfl
    · rw [zero_mul, add_zero, hf1, div_le_div_iff₀ hd_pos (mul_pos hsum_q hd_pos)]
      linarith [show 0 ≤ 3 * q ^ 2 * (1 - q ^ 2) * (1 + q) * d by positivity]
    · rw [show 1 + 1 * 3 ^ 1 = 4 by norm_num, hf4, div_le_div_iff₀ hd_pos (mul_pos hsum_q hd_pos)]
      linarith [show 0 ≤ 3 * q * d * (1 - q) * (1 + q + q ^ 2 * (1 - q ^ 2)) by positivity]
    · simpa using hf7.ge
  · have hval : lam * w 2 = 3 * q ^ 3 / d := by dsimp [lam, w, d]; norm_num
    rw [hval]; refine le_antisymm ((Finset.inf'_le _ (by decide : 1 ∈ Finset.range 3)).trans_eq (by simpa using hf5))
      (Finset.le_inf' _ _ fun t ht => ?_)
    have htc : t = 0 ∨ t = 1 ∨ t = 2 := by have := Finset.mem_range.mp ht; omega
    rcases htc with rfl | rfl | rfl
    · rw [zero_mul, add_zero, hf2, div_le_div_iff₀ hd_pos (mul_pos hsum_q hd_pos)]
      linarith [show 0 ≤ 3 * q * (1 - q ^ 2) * (1 + q) * d by positivity]
    · simpa using hf5.ge
    · rw [show 2 + 2 * 3 ^ 1 = 8 by norm_num, hf8, div_le_div_iff₀ hd_pos (mul_pos hsum_q hd_pos)]
      linarith [show 0 ≤ 3 * d * (1 - q) * (1 + q + q ^ 2 * (1 - q ^ 2)) by positivity]

/-- **Exact All-`α > 0`, All-`3 ∤ c` Closed-Form `k = 1, β = ∞` Eigenpair**, plus
specialisations `p3_a1 ↦ 2 / 7` and `p3_a2 ↦ 4 / 91`. -/
theorem p3_k1_rm_inf_exact_eigenpair {c : ℤ} {α : ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hα : 0 < α) :
    let q := (2 : ℝ) ^ (-α)
    let lam := 3 * q ^ 3 / (1 + q ^ 2 + q ^ 4)
    let wc : ℕ → ℝ := fun u => if u = mulModP 3 c 1 1 then q else 1
    lam < 1 ∧
    (∀ r ∈ coprimeModP 3 1, rmOpInf 3 c 1 α wc r = lam * wc r) ∧
    (3 * (1 / 2 : ℝ) ^ 3 / (1 + (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 4) = 2 / 7) ∧
    (3 * (1 / 4 : ℝ) ^ 3 / (1 + (1 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 4) = 4 / 91) := by
  intro q lam wc
  obtain ⟨hlt1, hc1⟩ := p3_k1_c1_rm_inf_eigenpair hα
  refine ⟨hlt1, ?_, by norm_num, by norm_num⟩
  have ⟨_, hinj1, hsurj1⟩ := mulModP_mem_and_bij (p := 3) (k := 1) (c := c) (by decide) hc le_rfl
  have hfg : ∀ u ∈ coprimeModP 3 1, wc (mulModP 3 c 1 u) = (if u = 1 then q else 1) := fun u hu => by
    dsimp only [wc]
    have h1m : 1 ∈ coprimeModP 3 1 := by decide
    by_cases h : u = 1
    · subst h; simp
    · have hne : mulModP 3 c 1 u ≠ mulModP 3 c 1 1 := fun heq => h (hinj1 hu h1m heq)
      simp [h, hne]
  intro r hr
  obtain ⟨y, hy, rfl⟩ := hsurj1 r hr
  rw [hfg y hy, ← hc1 y hy, rmOpInf_eq_inf' (by decide : 0 < 3), rmOpInf_eq_inf' (by decide : 0 < 3)]
  have hfib_bij : ∀ t ∈ Finset.range 3,
      ∃ t' ∈ Finset.range 3, mulModP 3 c 2 (y + t' * 3) = mulModP 3 c 1 y + t * 3 := fun t ht => by
    have hm : mulModP 3 c 1 y + t * 3 ∈ coprimeModP 3 2 :=
      mem_fib_coprimeModP (by decide) le_rfl ((mulModP_mem_and_bij (by decide) hc le_rfl).1 y hy) ht
    obtain ⟨s, hs, hms⟩ := (mulModP_mem_and_bij (p := 3) (k := 2) (c := c) (by decide) hc (by decide)).2.2 _ hm
    have hs1 : s % 3 = y := by
      have hmd := mulModP_mod_dvd (p := 3) (m := 1) (k := 2) (y := s) (c := c) (by decide) (by decide)
      simp only [pow_one] at hmd; rw [hms, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by simpa using (coprimeModP_mem_iff.mp ((mulModP_mem_and_bij (by decide) hc le_rfl).1 y hy)).1)] at hmd
      have hsm1 : s % 3 ∈ coprimeModP 3 1 := coprimeModP_mem_iff.mpr ⟨by simpa using Nat.mod_lt s (by decide : 0 < 3),
        by rw [Nat.mod_mod]; exact (coprimeModP_mem_iff.mp hs).2⟩
      exact hinj1 hsm1 hy hmd.symm
    have ht'_lt : s / 3 < 3 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by simpa using (coprimeModP_mem_iff.mp hs).1)
    exact ⟨s / 3, Finset.mem_range.mpr ht'_lt, by rwa [show y + s / 3 * 3 = s by rw [mul_comm, ← hs1, Nat.mod_add_div]]⟩
  have hfib_to : ∀ t' ∈ Finset.range 3,
      ∃ t ∈ Finset.range 3, mulModP 3 c 2 (y + t' * 3) = mulModP 3 c 1 y + t * 3 := fun t' ht' => by
    have hm : mulModP 3 c 2 (y + t' * 3) ∈ coprimeModP 3 2 :=
      (mulModP_mem_and_bij (by decide) hc (by decide)).1 _ (mem_fib_coprimeModP (by decide) le_rfl hy ht')
    have hmod : mulModP 3 c 2 (y + t' * 3) % 3 = mulModP 3 c 1 y := by
      have hmd := mulModP_mod_dvd (p := 3) (m := 1) (k := 2) (y := y + t' * 3) (c := c) (by decide) (by decide)
      have hy_lt : y < 3 := by simpa using (coprimeModP_mem_iff.mp hy).1
      have hmy_lt : mulModP 3 c 1 y < 3 := by
        simpa using (coprimeModP_mem_iff.mp ((mulModP_mem_and_bij (by decide) hc le_rfl).1 y hy)).1
      have hmt_lt : mulModP 3 c 2 (y + t' * 3) < 3 ^ 2 := (coprimeModP_mem_iff.mp hm).1
      rw [pow_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt] at hmd
      have := hmd; simpa [pow_one, Nat.mod_eq_of_lt hmy_lt] using this
    exact ⟨mulModP 3 c 2 (y + t' * 3) / 3,
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by simpa using (coprimeModP_mem_iff.mp hm).1)),
      by rw [← hmod, mul_comm (mulModP 3 c 2 (y + t' * 3) / 3) 3]; exact (Nat.mod_add_div _ 3).symm⟩
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun t' ht' => ?_
    obtain ⟨t, ht, hmt⟩ := hfib_to t' ht'
    refine (Finset.inf'_le _ ht).trans_eq ?_
    simp only [pow_one, ← hmt]
    exact rmLiftOp_mulModP_eq (by decide) (by decide) hc le_rfl hfg
      (mem_fib_coprimeModP (by decide) le_rfl hy ht')
  · refine Finset.le_inf' _ _ fun t ht => ?_
    obtain ⟨t', ht', hmt⟩ := hfib_bij t ht
    refine (Finset.inf'_le _ ht').trans_eq ?_
    simp only [pow_one, ← hmt]
    exact (rmLiftOp_mulModP_eq (by decide) (by decide) hc le_rfl hfg
      (mem_fib_coprimeModP (by decide) le_rfl hy ht')).symm

/-! ## 2. Exact `p = 5, α = 1, k = 1` Eigenvalue `2206 / 13981` & 4-Regime Separation -/

private def p5A1FInt (s : ℕ) : ℤ :=
  ([35296, 70592, 43968, 141184, 18031, 10992, 282368, 35504, 2206, 36062,
    17648, 21984, 5496, 17752, 71008, 8824, 8876, 4412, 144248, 72124] : List ℤ).getD (s - 1 - s / 5) 0

private def p5A1SrcInt (s : ℕ) : ℤ :=
  if s = 3 then 1 else if s = 18 then 2 else if s = 8 then 8 else if s = 23 then 4 else 0

private lemma p5_a1_res_eq_check :
    ((List.range 25).filter (fun s => s % 5 != 0)).all
      (fun s => decide (2 * p5A1FInt s = 5 * 13981 * p5A1SrcInt s + p5A1FInt ((2 * s) % 25))) = true := by
  decide

private lemma p5_a1_fib_min_check :
    ([1, 2, 3, 4] : List ℕ).all (fun r =>
      let w8 : ℤ := if r = 1 then 1 else if r = 2 then 2 else if r = 3 then 8 else 4
      ((List.range 5).all fun t => decide (2206 * w8 ≤ p5A1FInt (r + t * 5))) &&
      ((List.range 5).any fun t => decide (p5A1FInt (r + t * 5) = 2206 * w8))) = true := by
  decide

/-- Exact `p = 5, c = 1, α = 1, k = 1, β = ∞` eigenpair with eigenvalue `2206 / 13981`,
plus the exact 4-regime ordering `p3_a2 < p5_a1 < p3_a1 < p5_twin`. -/
theorem p5_k1_a1_exact_and_four_regime_separation :
    let w_a1 : ℕ → ℝ := fun u =>
      if u = 1 then 1 / 8 else if u = 2 then 1 / 4 else if u = 3 then 1 else 1 / 2
    (∀ r ∈ coprimeModP 5 1, rmOpInf 5 1 1 1 w_a1 r = (2206 / 13981 : ℝ) * w_a1 r) ∧
    (4 / 91 : ℝ) < 2206 / 13981 ∧ (2206 / 13981 : ℝ) < 2 / 7 ∧ (2 / 7 : ℝ) < 317 / 1000 ∧
    1 - Real.log (317 / 1000 : ℝ) / Real.log 5 < 12 / 7 := by
  intro w_a1
  have hdual : ∀ s : ℕ, dualCP 5 1 2 w_a1 s = (p5A1SrcInt s : ℝ) / 8 := fun s => by
    unfold dualCP p5A1SrcInt
    rw [show (2 : ℕ) - 1 = 1 by rfl, show coprimeModP 5 1 = {1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton,
      show oddChildModP 5 1 2 1 = 3 by decide, show oddChildModP 5 1 2 2 = 18 by decide,
      show oddChildModP 5 1 2 3 = 8 by decide, show oddChildModP 5 1 2 4 = 23 by decide]
    dsimp only [w_a1]
    by_cases h3 : s = 3; · subst h3; norm_num
    by_cases h18 : s = 18; · subst h18; norm_num
    by_cases h8 : s = 8; · subst h8; norm_num
    by_cases h23 : s = 23; · subst h23; norm_num
    simp [Ne.symm h3, Ne.symm h18, Ne.symm h8, Ne.symm h23, h3, h18, h8, h23]
  let f_fn : ℕ → ℝ := fun s => (p5A1FInt s : ℝ) / 111848
  have hrec_f : ∀ s ∈ coprimeModP 5 2,
      f_fn s = (1 / 2 : ℝ) * f_fn (mul2ModP 5 2 s) + (5 / 2 : ℝ) * dualCP 5 1 2 w_a1 s := fun s hs => by
    have ⟨hlt, hmod⟩ := coprimeModP_mem_iff.mp hs
    have hs_l : s ∈ (List.range 25).filter (fun r => r % 5 != 0) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by simpa using hlt), by simp [hmod]⟩
    have hZ := of_decide_eq_true (List.all_eq_true.mp p5_a1_res_eq_check s hs_l)
    have hR : 2 * (p5A1FInt s : ℝ) = 5 * 13981 * (p5A1SrcInt s : ℝ) + (p5A1FInt ((2 * s) % 25) : ℝ) := by
      exact_mod_cast hZ
    rw [hdual s]; dsimp only [f_fn, mul2ModP]; norm_num at hR ⊢; linarith
  have hfeq : ∀ s ∈ coprimeModP 5 2, f_fn s = rmLiftOp 5 1 1 1 w_a1 s := by
    have hdiff : ∀ n : ℕ, ∀ s ∈ coprimeModP 5 2,
        f_fn s - rmLiftOp 5 1 1 1 w_a1 s =
          (1 / 2 : ℝ) ^ n * (f_fn (mul2PowP 5 2 n s) - rmLiftOp 5 1 1 1 w_a1 (mul2PowP 5 2 n s)) := by
      intro n; induction n with
      | zero => intro s hs; simp [mul2PowP_zero (coprimeModP_mem_iff.mp hs).1]
      | succ n ih =>
          intro s hs; rw [ih s hs]
          set u := mul2PowP 5 2 n s
          have hu : u ∈ coprimeModP 5 2 := mul2PowP_mem (by decide) (by decide) hs
          have hr1 := hrec_f u hu
          have hr2 := rmLiftOp_exact_recurrence (p := 5) (k := 1) (c := 1) (α := 1) (by decide) (by decide) one_pos w_a1 hu
          rw [show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num, show ((5 : ℕ) : ℝ) = 5 by norm_num] at hr2
          have h2u : mul2ModP 5 2 u = mul2PowP 5 2 (n + 1) s := by
            dsimp only [u]; unfold mul2ModP mul2PowP; rw [Nat.mul_mod_mod, ← mul_assoc, ← pow_succ']
          rw [h2u] at hr1 hr2; rw [show (1 + 1 : ℕ) = 2 by rfl] at hr2; norm_num at hr2
          rw [show f_fn u - rmLiftOp 5 1 1 1 w_a1 u = 1 / 2 * (f_fn (mul2PowP 5 2 (n + 1) s) - rmLiftOp 5 1 1 1 w_a1 (mul2PowP 5 2 (n + 1) s)) by linarith]; ring
    intro s hs; set D := Nat.totient (5 ^ 2)
    have hD := hdiff D s hs
    rw [mul2PowP_totient (by decide) (by decide) (coprimeModP_mem_iff.mp hs).1] at hD
    have hne : 1 - (1 / 2 : ℝ) ^ D ≠ 0 := by
      have hlt : (1 / 2 : ℝ) ^ D < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.totient_pos.mpr (by decide : 0 < 5 ^ 2)).ne'
      linarith
    have h0 : (1 - (1 / 2 : ℝ) ^ D) * (f_fn s - rmLiftOp 5 1 1 1 w_a1 s) = 0 := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_left hne]
  refine ⟨fun r hr => ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · have hrl : r ∈ ([1, 2, 3, 4] : List ℕ) := by
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by simpa [show coprimeModP 5 1 = {1, 2, 3, 4} by decide] using hr
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hfib := List.all_eq_true.mp p5_a1_fib_min_check r hrl
    simp only [Bool.and_eq_true] at hfib
    rw [rmOpInf_eq_inf' (by decide : 0 < 5)]
    have hw_eq : (2206 / 13981 : ℝ) * w_a1 r = ((2206 * (if r = 1 then 1 else if r = 2 then 2 else if r = 3 then 8 else 4 : ℤ) : ℤ) : ℝ) / 111848 := by
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by simpa [show coprimeModP 5 1 = {1, 2, 3, 4} by decide] using hr
      rcases this with rfl | rfl | rfl | rfl <;> (dsimp only [w_a1]; norm_num)
    refine le_antisymm ?_ ?_
    · rcases List.any_eq_true.mp hfib.2 with ⟨t, ht, hteq⟩
      have htr : t ∈ Finset.range 5 := Finset.mem_range.mpr (List.mem_range.mp ht)
      refine (Finset.inf'_le _ htr).trans_eq ?_
      rw [← hfeq _ (mem_fib_coprimeModP (by decide) le_rfl hr htr), hw_eq]
      dsimp only [f_fn]; rw [pow_one]; exact congrArg (fun x : ℤ => (x : ℝ) / 111848) (of_decide_eq_true hteq)
    · refine Finset.le_inf' _ _ fun t ht => ?_
      rw [← hfeq _ (mem_fib_coprimeModP (by decide) le_rfl hr ht), hw_eq]
      have hI := of_decide_eq_true (List.all_eq_true.mp hfib.1 t (List.mem_range.mpr (Finset.mem_range.mp ht)))
      dsimp only [f_fn]; rw [pow_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hI) (by norm_num)
  · have hlog5 : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
    have hl := Real.log_lt_log (by positivity) (by norm_num : (1000 / 317 : ℝ) ^ 7 < (5 : ℝ) ^ 5)
    rw [Real.log_pow, Real.log_pow,
        show Real.log (1000 / 317 : ℝ) = -Real.log (317 / 1000 : ℝ) by rw [← Real.log_inv]; norm_num] at hl
    push_cast at hl
    have hd : -Real.log (317 / 1000 : ℝ) / Real.log 5 < 5 / 7 := (div_lt_iff₀ hlog5).mpr (by linarith)
    rw [neg_div] at hd; linarith

/-! ## 3. Local-Resolvent Certificate Soundness (`p = 3, α = 1`, Zero Dense Matrix) -/

/-- Integer-scaled `dualCP` at `p = 3, c = 1` over `R_{k+1}`. -/
def dualCPInt (k : ℕ) (wInt : List ℤ) (s : ℕ) : ℤ :=
  let m := 3 ^ k
  let two_s := (2 * s) % (3 * m)
  if two_s % 3 = 1 ∧ two_s % 9 ≠ 1 then
    let y := ((two_s - 1) / 3) % m
    wInt.getD (y - 1 - y / 3) 0
  else 0

/-- Indexing bijection `r ∈ R_k ↦ idx(r) = r - 1 - r / 3 ∈ [0, 2 * 3^{k-1})`. -/
lemma coprime3_idx_val {k r : ℕ} (hr : r ∈ coprimeModP 3 k) :
    let idx := r - 1 - r / 3
    idx < Nat.totient (3 ^ k) := by
  intro idx; have ⟨hlt, hmod⟩ := coprimeModP_mem_iff.mp hr
  have hk_ne : k ≠ 0 := by rintro rfl; simp at hlt; omega
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (Nat.pos_of_ne_zero hk_ne)]
  have hpk : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne)]
  omega

/-- Local 2-term `Int` resolvent soundness (`2 s_w f_int[s] ≤ 3 s_f w_src + s_w f_int[2s % 3^{k+1}]`). -/
theorem rm_local_res_sound_p3_a1 {k : ℕ} (_hk : 1 ≤ k)
    (w_fn f_fn : ℕ → ℝ)
    (hstep : ∀ s ∈ coprimeModP 3 (k + 1),
      f_fn s ≤ (3 / 2 : ℝ) * dualCP 3 1 (k + 1) w_fn s + (1 / 2 : ℝ) * f_fn (mul2ModP 3 (k + 1) s)) :
    ∀ s ∈ coprimeModP 3 (k + 1), f_fn s ≤ rmLiftOp 3 1 k 1 w_fn s := by
  set D := Nat.totient (3 ^ (k + 1))
  have hunroll : ∀ n : ℕ, ∀ s ∈ coprimeModP 3 (k + 1),
      f_fn s ≤ (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j * ((3 / 2 : ℝ) * dualCP 3 1 (k + 1) w_fn (mul2PowP 3 (k + 1) j s))) +
        (1 / 2 : ℝ) ^ n * f_fn (mul2PowP 3 (k + 1) n s) := by
    intro n; induction n with
    | zero => intro s hs; simp [mul2PowP_zero (coprimeModP_mem_iff.mp hs).1]
    | succ n ih =>
        intro s hs
        have h1 := ih s hs
        have hm := hstep (mul2PowP 3 (k + 1) n s) (mul2PowP_mem (by decide) (by decide) hs)
        have h2s : mul2ModP 3 (k + 1) (mul2PowP 3 (k + 1) n s) = mul2PowP 3 (k + 1) (n + 1) s := by
          unfold mul2ModP mul2PowP; rw [Nat.mul_mod_mod, ← mul_assoc, ← pow_succ']
        rw [h2s] at hm
        have hmul := mul_le_mul_of_nonneg_left hm (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)
        rw [Finset.sum_range_succ, pow_succ]
        linarith
  intro s hs
  have hD := hunroll D s hs
  rw [mul2PowP_totient (by decide) (by decide) (coprimeModP_mem_iff.mp hs).1] at hD
  have hD_pos : 0 < D := Nat.totient_pos.mpr (pow_pos (by decide) _)
  have h1qD : 0 < 1 - (1 / 2 : ℝ) ^ D := by linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hD_pos.ne']
  have hsub : (1 - (1 / 2 : ℝ) ^ D) * f_fn s ≤
      ∑ j ∈ Finset.range D, (1 / 2 : ℝ) ^ j * ((3 / 2 : ℝ) * dualCP 3 1 (k + 1) w_fn (mul2PowP 3 (k + 1) j s)) := by
    linarith
  rw [rmLiftOp_eq_cycle_sum (by decide) one_pos w_fn s, show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num,
      show ((3 : ℕ) : ℝ) = 3 by norm_num]
  have hrew : (∑ j ∈ Finset.range D, (1 / 2 : ℝ) ^ j * ((3 / 2 : ℝ) * dualCP 3 1 (k + 1) w_fn (mul2PowP 3 (k + 1) j s))) =
      ∑ j ∈ Finset.range D, (1 / 2 : ℝ) ^ j * (3 * (1 - 1 / 2)) * dualCP 3 1 (k + 1) w_fn (mul2PowP 3 (k + 1) j s) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [← hrew]; exact (le_inv_mul_iff₀ h1qD).mpr hsub

/-! ## 4. Compact Pure-`decide` Integer Certificates (`p = 3, α = 1`, `s_w = 1000, s_f = 100000`) -/

private def scaleW : ℤ := 1000
private def scaleF : ℤ := 100000
private def coprime3List (k : ℕ) : List ℕ := (List.range (3 ^ k)).filter (fun r => r % 3 != 0)
private def checkResInt (k : ℕ) (wInt fInt : List ℤ) : Bool :=
  (coprime3List (k + 1)).all fun s =>
    let s2 := (2 * s) % 3 ^ (k + 1); let fs := fInt.getD (s - 1 - s / 3) 0
    (0 < fs) && (2 * scaleW * fs ≤ 3 * scaleF * dualCPInt k wInt s + scaleW * fInt.getD (s2 - 1 - s2 / 3) 0)
private def checkFibreInf (k : ℕ) (wInt fInt : List ℤ) (ln ld : ℤ) : Bool :=
  let pk := 3 ^ k; (coprime3List k).all fun r =>
    let wi := wInt.getD (r - 1 - r / 3) 0
    (0 < wi) && (ln * scaleF * wi ≤ ld * scaleW * fInt.getD (r - 1 - r / 3) 0) &&
    (ln * scaleF * wi ≤ ld * scaleW * fInt.getD (r + pk - 1 - (r + pk) / 3) 0) &&
    (ln * scaleF * wi ≤ ld * scaleW * fInt.getD (r + 2 * pk - 1 - (r + 2 * pk) / 3) 0)
private def checkFibreB1 (k : ℕ) (wInt fInt : List ℤ) (ln ld : ℤ) : Bool :=
  let pk := 3 ^ k; (coprime3List k).all fun r =>
    let wi := wInt.getD (r - 1 - r / 3) 0; let f0 := fInt.getD (r - 1 - r / 3) 0
    let f1 := fInt.getD (r + pk - 1 - (r + pk) / 3) 0; let f2 := fInt.getD (r + 2 * pk - 1 - (r + 2 * pk) / 3) 0
    (0 < wi) && ((f0 * f1 + f1 * f2 + f2 * f0) * ln * wi * scaleF ≤ 3 * f0 * f1 * f2 * ld * scaleW)
private def checkFibreB2 (k : ℕ) (wInt fInt : List ℤ) (ln ld : ℤ) : Bool :=
  let pk := 3 ^ k; (coprime3List k).all fun r =>
    let wi := wInt.getD (r - 1 - r / 3) 0; let f0 := fInt.getD (r - 1 - r / 3) 0
    let f1 := fInt.getD (r + pk - 1 - (r + pk) / 3) 0; let f2 := fInt.getD (r + 2 * pk - 1 - (r + 2 * pk) / 3) 0
    (0 < wi) && ((f0 * f0 * f1 * f1 + f1 * f1 * f2 * f2 + f2 * f2 * f0 * f0) * (ln * ln) * (wi * wi) * (scaleF * scaleF) ≤
      3 * (f0 * f0 * f1 * f1 * f2 * f2) * (ld * ld) * (scaleW * scaleW))
-- Compact certificate vectors copied verbatim from verified Wave 21 SB #727 receipts.
private def certK2InfW : List ℤ := [1004, 2007, 746, 502, 251, 1491]
private def certK2InfF : List ℤ := [86037, 172075, 42950, 42404, 21509, 85901, 84809, 115601, 115437, 43018, 21202, 311804, 57800, 169618, 155902, 28900, 14450, 230875]
private def certK3InfW : List ℤ := [769, 1538, 435, 594, 192, 870, 1187, 1256, 966, 385, 297, 2738, 628, 2374, 1369, 314, 157, 1931]
private def certK3InfF : List ℤ := [70135, 140270, 49841, 54692, 24488, 99682, 109385, 89536, 208148, 48976, 21165, 195257, 57383, 218771, 121472, 22384, 14345, 416296, 97952, 109721, 35711, 42331, 13715, 62085, 119884, 114766, 147742, 35067, 27346, 242944, 44768, 169324, 97628, 28691, 11192, 137672, 54860, 195905, 31042, 59942, 17533, 71423, 84662, 93364, 68836, 27430, 29971, 364866, 46682, 239768, 182433, 23341, 11670, 295485]
private def certK3B1W : List ℤ := [719, 1437, 396, 594, 180, 792, 1188, 1037, 1299, 359, 297, 2547, 519, 2375, 1274, 259, 130, 2599]
private def certK3B1F : List ℤ := [66283, 132566, 49432, 73409, 24531, 98864, 146819, 83953, 193648, 49062, 19528, 161239, 55316, 293638, 113907, 20988, 13829, 387297, 98125, 91039, 36101, 39056, 11379, 52758, 111264, 110633, 197576, 33141, 36704, 227815, 41976, 156224, 80619, 27658, 10494, 125714, 45519, 196250, 26379, 55632, 16570, 72202, 78112, 84859, 62857, 22759, 27816, 364535, 42429, 222528, 182267, 21214, 10607, 395153]
private def certK3B2W : List ℤ := [739, 1478, 408, 598, 185, 815, 1197, 1094, 1181, 369, 299, 2615, 547, 2394, 1308, 273, 137, 2363]
private def certK3B2F : List ℤ := [67892, 135784, 49869, 66781, 24695, 99738, 133563, 86261, 198820, 49390, 20076, 170091, 56223, 267127, 117023, 21565, 14055, 397641, 98780, 95858, 36022, 40152, 11982, 55232, 114259, 112446, 179955, 33946, 33390, 234047, 43130, 160610, 85045, 28111, 10782, 129277, 47929, 197561, 27616, 57129, 16973, 72045, 80305, 87372, 64638, 23964, 28564, 367586, 43686, 228519, 183793, 21843, 10921, 359910]
private lemma cert_k2_inf_ok : checkResInt 2 certK2InfW certK2InfF = true ∧ checkFibreInf 2 certK2InfW certK2InfF 23 40 = true := by decide
private lemma cert_k3_inf_ok : checkResInt 3 certK3InfW certK3InfF = true ∧ checkFibreInf 3 certK3InfW certK3InfF 89 125 = true := by decide
private lemma cert_k3_b1_ok : checkResInt 3 certK3B1W certK3B1F = true ∧ checkFibreB1 3 certK3B1W certK3B1F 881 1000 = true := by decide
private lemma cert_k3_b2_ok : checkResInt 3 certK3B2W certK3B2F = true ∧ checkFibreB2 3 certK3B2W certK3B2F 851 1000 = true := by decide

private lemma dualCP_p3_c1_eq_int {k : ℕ} (hk : 1 ≤ k) (wInt : List ℤ)
    {s : ℕ} (hs : s ∈ coprimeModP 3 (k + 1)) :
    dualCP 3 1 (k + 1) (fun r => (wInt.getD (r - 1 - r / 3) 0 : ℝ) / (scaleW : ℝ)) s =
      (dualCPInt k wInt s : ℝ) / (scaleW : ℝ) := by
  have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
  have hs_lt : s < 3 ^ (k + 1) := (coprimeModP_mem_iff.mp hs).1
  unfold dualCP dualCPInt; rw [show k + 1 - 1 = k by omega]
  set two_s := (2 * s) % (3 * 3 ^ k)
  have h2_eq : ∀ u ∈ coprimeModP 3 k, oddChildModP 3 1 (k + 1) u = s ↔
      two_s % 3 = 1 ∧ two_s % 9 ≠ 1 ∧ u = ((two_s - 1) / 3) % 3 ^ k := fun u hu => by
    have hu_lt := (coprimeModP_mem_iff.mp hu).1
    have hu_mod := (coprimeModP_mem_iff.mp hu).2
    have hc := two_mul_oddChildModP_modEq_bm (p := 3) (c := 1) (k := k + 1) (u := u) (by decide) (by decide)
    have h2inv : (2 : ℤ) * (((3 ^ (k + 1) + 1) / 2 : ℕ) : ℤ) = ((3 ^ (k + 1) : ℕ) : ℤ) + 1 := by
      exact_mod_cast two_mul_inv2_pow_p (p := 3) (k := k + 1) (by decide)
    constructor
    · intro heq; rw [heq] at hc
      have hts : (two_s : ℤ) ≡ 3 * (u : ℤ) + 1 [ZMOD ((3 ^ (k + 1) : ℕ) : ℤ)] := by
        dsimp only [two_s]; rw [← hpow]; exact (Int.mod_modEq _ _).trans hc
      have hts_lt : two_s < 3 ^ (k + 1) := by dsimp only [two_s]; rw [← hpow]; exact Nat.mod_lt _ (pow_pos (by decide) _)
      have h3u_lt : 3 * u + 1 < 3 ^ (k + 1) := by rw [hpow]; omega
      have hts_eq : two_s = 3 * u + 1 := by
        change (two_s : ℤ) % _ = (3 * (u : ℤ) + 1) % _ at hts
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hts_lt),
            Int.emod_eq_of_lt (by omega) (by exact_mod_cast h3u_lt)] at hts
        exact_mod_cast hts
      refine ⟨by omega, by omega, by rw [hts_eq, show (3 * u + 1 - 1) / 3 = u by omega, Nat.mod_eq_of_lt hu_lt]⟩
    · rintro ⟨hm1, hm9, rfl⟩
      have hts_lt : two_s < 3 ^ (k + 1) := by dsimp only [two_s]; rw [← hpow]; exact Nat.mod_lt _ (pow_pos (by decide) _)
      have hval : 3 * (((two_s - 1) / 3) % 3 ^ k) + 1 = two_s := by
        rw [Nat.mod_eq_of_lt (by rw [hpow] at hts_lt; omega)]; omega
      have hcong : (2 : ℤ) * (oddChildModP 3 1 (k + 1) (((two_s - 1) / 3) % 3 ^ k) : ℤ) ≡
          (2 : ℤ) * (s : ℤ) [ZMOD ((3 ^ (k + 1) : ℕ) : ℤ)] := by
        refine hc.trans ?_
        have hvalZ : ((3 : ℕ) : ℤ) * ((((two_s - 1) / 3) % 3 ^ k : ℕ) : ℤ) + 1 = (two_s : ℤ) := by
          exact_mod_cast hval
        rw [hvalZ]; dsimp only [two_s]; rw [← hpow]
        change ((2 * s % 3 ^ (k + 1) : ℕ) : ℤ) ≡ (2 : ℤ) * (s : ℤ) [ZMOD ((3 ^ (k + 1) : ℕ) : ℤ)]
        rw [Int.natCast_emod, Int.natCast_mul]; norm_num; exact Int.mod_modEq _ _
      have hm := hcong.mul_left (((3 ^ (k + 1) + 1) / 2 : ℕ) : ℤ)
      have hc2 : ∀ x : ℤ, (((3 ^ (k + 1) + 1) / 2 : ℕ) : ℤ) * (2 * x) ≡ x [ZMOD ((3 ^ (k + 1) : ℕ) : ℤ)] :=
        fun x => Int.modEq_iff_dvd.mpr ⟨-x, by rw [← mul_assoc, mul_comm _ (2 : ℤ), h2inv]; ring⟩
      have hfin := (hc2 _).symm.trans (hm.trans (hc2 _))
      have ho_lt : oddChildModP 3 1 (k + 1) (((two_s - 1) / 3) % 3 ^ k) < 3 ^ (k + 1) := by
        have hpos : (0 : ℤ) < ((3 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos (by decide : 0 < 3) (k + 1)
        set a : ℤ := ((3 : ℤ) * ((((two_s - 1) / 3) % 3 ^ k : ℕ) : ℤ) + 1) * (((3 ^ (k + 1) + 1) / 2 : ℕ) : ℤ)
        exact_mod_cast (show ((oddChildModP 3 1 (k + 1) (((two_s - 1) / 3) % 3 ^ k) : ℕ) : ℤ) < ((3 ^ (k + 1) : ℕ) : ℤ) by
          change ((a % ((3 ^ (k + 1) : ℕ) : ℤ)).toNat : ℤ) < _
          rw [Int.toNat_of_nonneg (Int.emod_nonneg a hpos.ne')]; exact Int.emod_lt_of_pos a hpos)
      change (oddChildModP 3 1 (k + 1) _ : ℤ) % _ = (s : ℤ) % _ at hfin
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ho_lt),
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hs_lt)] at hfin
      exact_mod_cast hfin
  by_cases hcond : two_s % 3 = 1 ∧ two_s % 9 ≠ 1
  · rw [ite_eq_left hcond]
    set y := ((two_s - 1) / 3) % 3 ^ k
    have hy_mem : y ∈ coprimeModP 3 k := coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos (by decide) _), by
      have hts_lt : two_s < 3 * 3 ^ k := Nat.mod_lt _ (by positivity)
      rw [show y = (two_s - 1) / 3 from Nat.mod_eq_of_lt (by omega)]; omega⟩
    rw [Finset.sum_eq_single y]
    · rw [ite_eq_left ((h2_eq y hy_mem).mpr ⟨hcond.1, hcond.2, rfl⟩)]
    · intro u hu hne; split_ifs with heq
      · exact absurd ((h2_eq u hu).mp heq).2.2 hne
      · rfl
    · intro hnot; exact absurd hy_mem hnot
  · rw [ite_eq_right hcond, Int.cast_zero, zero_div]
    refine Finset.sum_eq_zero fun u hu => ?_
    split_ifs with heq
    · have h := (h2_eq u hu).mp heq; exact absurd ⟨h.1, h.2.1⟩ hcond
    · rfl

private lemma mem_coprime3List_iff {k r : ℕ} : r ∈ coprime3List k ↔ r ∈ coprimeModP 3 k := by
  simp [coprime3List, coprimeModP_mem_iff]

private lemma cert_res_implies_rmLift_ge {k : ℕ} (hk : 1 ≤ k) (wInt fInt : List ℤ)
    (hres : checkResInt k wInt fInt = true) :
    let w : ℕ → ℝ := fun r => (wInt.getD (r - 1 - r / 3) 0 : ℝ) / (scaleW : ℝ)
    let f : ℕ → ℝ := fun s => (fInt.getD (s - 1 - s / 3) 0 : ℝ) / (scaleF : ℝ)
    (∀ s ∈ coprimeModP 3 (k + 1), 0 < f s) ∧
    (∀ s ∈ coprimeModP 3 (k + 1), f s ≤ rmLiftOp 3 1 k 1 w s) := by
  intro w f
  have hrow : ∀ s ∈ coprimeModP 3 (k + 1),
      0 < fInt.getD (s - 1 - s / 3) 0 ∧
      2 * scaleW * fInt.getD (s - 1 - s / 3) 0 ≤
        3 * scaleF * dualCPInt k wInt s + scaleW * fInt.getD (mul2ModP 3 (k + 1) s - 1 - mul2ModP 3 (k + 1) s / 3) 0 := by
    intro s hs
    have h := List.all_eq_true.mp hres s (mem_coprime3List_iff.mpr hs)
    simpa [Bool.and_eq_true, decide_eq_true_eq, mul2ModP] using h
  refine ⟨fun s hs => div_pos (by exact_mod_cast (hrow s hs).1) (by norm_num [scaleF]), ?_⟩
  refine rm_local_res_sound_p3_a1 hk w f fun s hs => ?_
  rw [dualCP_p3_c1_eq_int hk wInt hs]
  have hr : (2 * (scaleW : ℝ) * (fInt.getD (s - 1 - s / 3) 0 : ℝ)) ≤
      3 * (scaleF : ℝ) * (dualCPInt k wInt s : ℝ) +
        (scaleW : ℝ) * (fInt.getD (mul2ModP 3 (k + 1) s - 1 - mul2ModP 3 (k + 1) s / 3) 0 : ℝ) := by
    exact_mod_cast (hrow s hs).2
  dsimp only [f]; norm_num [scaleW, scaleF] at hr ⊢; linarith

private lemma cert_inf_bound {k : ℕ} (hk : 1 ≤ k) (wInt fInt : List ℤ) {ln ld : ℤ}
    (hln : 0 < ln) (hld : 0 < ld)
    (hres : checkResInt k wInt fInt = true)
    (hfib : checkFibreInf k wInt fInt ln ld = true) :
    ((ln : ℝ) / (ld : ℝ)) ≤ feketeKrasikovFloor 3 1 ∧
    1 - Real.log (feketeKrasikovFloor 3 1) / Real.log 3 ≤
      1 - Real.log ((ln : ℝ) / (ld : ℝ)) / Real.log 3 := by
  have ⟨_, hfg⟩ := cert_res_implies_rmLift_ge hk wInt fInt hres
  let w : ℕ → ℝ := fun r => (wInt.getD (r - 1 - r / 3) 0 : ℝ) / (scaleW : ℝ)
  have hw_pos : ∀ r ∈ coprimeModP 3 k, 0 < w r := fun r hr => by
    have h := List.all_eq_true.mp hfib r (mem_coprime3List_iff.mpr hr)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact div_pos (by exact_mod_cast h.1.1.1) (by norm_num [scaleW])
  refine rm_subeig_induction_inf (p := 3) (k := k) (α := 1) (lam := (ln : ℝ) / (ld : ℝ)) (w := w)
    (by decide) (by decide) hk one_pos (div_pos (by exact_mod_cast hln) (by exact_mod_cast hld))
    hw_pos (fun r hr => statSyracuseDensity_three_one_pos (by decide) (by rwa [show 1 + (k - 1) = k by omega]))
    fun r hr => ?_
  have h := List.all_eq_true.mp hfib r (mem_coprime3List_iff.mpr hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [rmOpInf_eq_inf' (by decide : 0 < 3)]; refine Finset.le_inf' _ _ fun t ht => ?_
  have htc : t = 0 ∨ t = 1 ∨ t = 2 := by have := Finset.mem_range.mp ht; omega
  have hle_f : ((ln : ℝ) / (ld : ℝ)) * w r ≤ (fInt.getD (r + t * 3 ^ k - 1 - (r + t * 3 ^ k) / 3) 0 : ℝ) / (scaleF : ℝ) := by
    have hi : ln * scaleF * wInt.getD (r - 1 - r / 3) 0 ≤
        ld * scaleW * fInt.getD (r + t * 3 ^ k - 1 - (r + t * 3 ^ k) / 3) 0 := by
      rcases htc with rfl | rfl | rfl
      · simpa using h.1.1.2
      · simpa using h.1.2
      · simpa using h.2
    have hR : (ln : ℝ) * (scaleF : ℝ) * (wInt.getD (r - 1 - r / 3) 0 : ℝ) ≤
        (ld : ℝ) * (scaleW : ℝ) * (fInt.getD (r + t * 3 ^ k - 1 - (r + t * 3 ^ k) / 3) 0 : ℝ) := by exact_mod_cast hi
    dsimp only [w]; have hldR : (0 : ℝ) < (ld : ℝ) := by exact_mod_cast hld
    rw [show (ln : ℝ) / (ld : ℝ) * ((wInt.getD (r - 1 - r / 3) 0 : ℝ) / (scaleW : ℝ)) =
        (ln : ℝ) * (wInt.getD (r - 1 - r / 3) 0 : ℝ) / ((ld : ℝ) * (scaleW : ℝ)) by ring,
        div_le_div_iff₀ (mul_pos hldR (by norm_num [scaleW])) (by norm_num [scaleF])]
    linarith
  exact hle_f.trans (hfg _ (mem_fib_coprimeModP (by decide) hk hr ht))

private lemma cert_b1_bound {k : ℕ} (hk : 1 ≤ k) (wInt fInt : List ℤ) {ln ld : ℤ}
    (hln : 0 < ln) (hld : 0 < ld)
    (hres : checkResInt k wInt fInt = true)
    (hfib : checkFibreB1 k wInt fInt ln ld = true) :
    (Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun M : ℕ => Real.log (gibbsZ 3 1 1 M 1) / ((M : ℝ) * Real.log 3)) ∧
      Filter.limsup (fun M : ℕ => Real.log (gibbsZ 3 1 1 M 1) / ((M : ℝ) * Real.log 3)) Filter.atTop ≤
        -Real.log ((ln : ℝ) / (ld : ℝ)) / Real.log 3) := by
  have ⟨hf_pos, hfg⟩ := cert_res_implies_rmLift_ge hk wInt fInt hres
  let w : ℕ → ℝ := fun r => (wInt.getD (r - 1 - r / 3) 0 : ℝ) / (scaleW : ℝ)
  have hw_pos : ∀ r ∈ coprimeModP 3 k, 0 < w r := fun r hr => by
    have h := List.all_eq_true.mp hfib r (mem_coprime3List_iff.mpr hr)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact div_pos (by exact_mod_cast h.1) (by norm_num [scaleW])
  have hlift_pos : ∀ s ∈ coprimeModP 3 (k + 1), 0 < rmLiftOp 3 1 k 1 w s :=
    fun s hs => lt_of_lt_of_le (hf_pos s hs) (hfg s hs)
  have hres_b := (rm_subeig_induction_neg_moment (p := 3) (k := k) (c := 1) (α := 1) (β := 1)
    (lam := (ln : ℝ) / (ld : ℝ)) (w := w) (by decide) (by decide) (by decide) hk one_pos one_pos
    (div_pos (by exact_mod_cast hln) (by exact_mod_cast hld)) hw_pos hlift_pos
    (fun r hr => statSyracuseDensity_three_one_pos (by decide) (by rwa [show 1 + (k - 1) = k by omega]))
    fun r hr => by
      have h := List.all_eq_true.mp hfib r (mem_coprime3List_iff.mpr hr)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      set f0 := (fInt.getD (r - 1 - r / 3) 0 : ℝ) / (scaleF : ℝ)
      set f1 := (fInt.getD (r + 3 ^ k - 1 - (r + 3 ^ k) / 3) 0 : ℝ) / (scaleF : ℝ)
      set f2 := (fInt.getD (r + 2 * 3 ^ k - 1 - (r + 2 * 3 ^ k) / 3) 0 : ℝ) / (scaleF : ℝ)
      have hf0 : 0 < f0 := hf_pos _ (by simpa using mem_fib_coprimeModP (by decide) hk hr (by decide : 0 ∈ Finset.range 3))
      have hf1 : 0 < f1 := hf_pos _ (by simpa using mem_fib_coprimeModP (by decide) hk hr (by decide : 1 ∈ Finset.range 3))
      have hf2 : 0 < f2 := hf_pos _ (by simpa using mem_fib_coprimeModP (by decide) hk hr (by decide : 2 ∈ Finset.range 3))
      have hR : (f0 * f1 + f1 * f2 + f2 * f0) * ((ln : ℝ) / (ld : ℝ)) * w r ≤ 3 * f0 * f1 * f2 := by
        have hI : ((fInt.getD (r - 1 - r / 3) 0 : ℝ) * (fInt.getD (r + 3 ^ k - 1 - (r + 3 ^ k) / 3) 0 : ℝ) +
          (fInt.getD (r + 3 ^ k - 1 - (r + 3 ^ k) / 3) 0 : ℝ) * (fInt.getD (r + 2 * 3 ^ k - 1 - (r + 2 * 3 ^ k) / 3) 0 : ℝ) +
          (fInt.getD (r + 2 * 3 ^ k - 1 - (r + 2 * 3 ^ k) / 3) 0 : ℝ) * (fInt.getD (r - 1 - r / 3) 0 : ℝ)) *
          (ln : ℝ) * (wInt.getD (r - 1 - r / 3) 0 : ℝ) * (scaleF : ℝ) ≤
          3 * (fInt.getD (r - 1 - r / 3) 0 : ℝ) * (fInt.getD (r + 3 ^ k - 1 - (r + 3 ^ k) / 3) 0 : ℝ) *
            (fInt.getD (r + 2 * 3 ^ k - 1 - (r + 2 * 3 ^ k) / 3) 0 : ℝ) * (ld : ℝ) * (scaleW : ℝ) := by exact_mod_cast h.2
        dsimp only [f0, f1, f2, w]
        have hldR : (0 : ℝ) < (ld : ℝ) := by exact_mod_cast hld
        have hsfR : (0 : ℝ) < (scaleF : ℝ) := by norm_num [scaleF]
        have hswR : (0 : ℝ) < (scaleW : ℝ) := by norm_num [scaleW]
        field_simp [hldR.ne', hsfR.ne', hswR.ne'] at hI ⊢; linarith
      have hharm : ((ln : ℝ) / (ld : ℝ)) * w r ≤ ((1 / 3 : ℝ) * (f0⁻¹ + f1⁻¹ + f2⁻¹))⁻¹ := by
        have hlnR : (0 : ℝ) < (ln : ℝ) := by exact_mod_cast hln
        have hldR : (0 : ℝ) < (ld : ℝ) := by exact_mod_cast hld
        have hlw_pos : 0 < ((ln : ℝ) / (ld : ℝ)) * w r := mul_pos (div_pos hlnR hldR) (hw_pos r hr)
        rw [le_inv_comm₀ hlw_pos (by positivity)]
        have : f0⁻¹ + f1⁻¹ + f2⁻¹ = (f0 * f1 + f1 * f2 + f2 * f0) / (f0 * f1 * f2) := by
          field_simp [hf0.ne', hf1.ne', hf2.ne']; ring
        rw [this, show (1 / 3 : ℝ) * ((f0 * f1 + f1 * f2 + f2 * f0) / (f0 * f1 * f2)) =
            (f0 * f1 + f1 * f2 + f2 * f0) / (3 * f0 * f1 * f2) by ring,
            div_le_iff₀ (by positivity : 0 < 3 * f0 * f1 * f2), inv_mul_eq_div, le_div_iff₀ hlw_pos]
        linarith
      refine hharm.trans ?_
      unfold rmOp negPowerMean; simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, neg_div, one_div, Real.rpow_neg_one]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hg0 : f0 ≤ rmLiftOp 3 1 k 1 w r := by
        simpa [f0, w] using hfg _ (mem_fib_coprimeModP (by decide) hk hr (by decide : 0 ∈ Finset.range 3))
      have hg1 : f1 ≤ rmLiftOp 3 1 k 1 w (r + 3 ^ k) := by
        simpa [f1, w] using hfg _ (mem_fib_coprimeModP (by decide) hk hr (by decide : 1 ∈ Finset.range 3))
      have hg2 : f2 ≤ rmLiftOp 3 1 k 1 w (r + 2 * 3 ^ k) := by
        simpa [f2, w] using hfg _ (mem_fib_coprimeModP (by decide) hk hr (by decide : 2 ∈ Finset.range 3))
      have hpos_g : 0 < (3 : ℝ)⁻¹ * ((rmLiftOp 3 1 k 1 w r)⁻¹ + (rmLiftOp 3 1 k 1 w (r + 3 ^ k))⁻¹ + (rmLiftOp 3 1 k 1 w (r + 2 * 3 ^ k))⁻¹) :=
        mul_pos (by norm_num) (add_pos (add_pos (inv_pos.mpr (lt_of_lt_of_le hf0 hg0)) (inv_pos.mpr (lt_of_lt_of_le hf1 hg1))) (inv_pos.mpr (lt_of_lt_of_le hf2 hg2)))
      have hle_g : (3 : ℝ)⁻¹ * ((rmLiftOp 3 1 k 1 w r)⁻¹ + (rmLiftOp 3 1 k 1 w (r + 3 ^ k))⁻¹ + (rmLiftOp 3 1 k 1 w (r + 2 * 3 ^ k))⁻¹) ≤
          (3 : ℝ)⁻¹ * (f0⁻¹ + f1⁻¹ + f2⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (inv_anti₀ hf0 hg0) (inv_anti₀ hf1 hg1)) (inv_anti₀ hf2 hg2)) (by norm_num)
      simpa only [zero_mul, one_mul, add_zero, inv_one, Real.rpow_neg_one] using inv_anti₀ hpos_g hle_g).2
  simpa using hres_b

private lemma cert_b2_bound {k : ℕ} (hk : 1 ≤ k) (wInt fInt : List ℤ) {ln ld : ℤ}
    (hln : 0 < ln) (hld : 0 < ld)
    (hres : checkResInt k wInt fInt = true)
    (hfib : checkFibreB2 k wInt fInt ln ld = true) :
    (Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun M : ℕ => Real.log (gibbsZ 3 1 1 M 2) / ((M : ℝ) * Real.log 3)) ∧
      Filter.limsup (fun M : ℕ => Real.log (gibbsZ 3 1 1 M 2) / ((M : ℝ) * Real.log 3)) Filter.atTop ≤
        -2 * Real.log ((ln : ℝ) / (ld : ℝ)) / Real.log 3) := by
  have ⟨hf_pos, hfg⟩ := cert_res_implies_rmLift_ge hk wInt fInt hres
  let w : ℕ → ℝ := fun r => (wInt.getD (r - 1 - r / 3) 0 : ℝ) / (scaleW : ℝ)
  have hw_pos : ∀ r ∈ coprimeModP 3 k, 0 < w r := fun r hr => by
    have h := List.all_eq_true.mp hfib r (mem_coprime3List_iff.mpr hr)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact div_pos (by exact_mod_cast h.1) (by norm_num [scaleW])
  have hlift_pos : ∀ s ∈ coprimeModP 3 (k + 1), 0 < rmLiftOp 3 1 k 1 w s :=
    fun s hs => lt_of_lt_of_le (hf_pos s hs) (hfg s hs)
  have hres_b := (rm_subeig_induction_neg_moment (p := 3) (k := k) (c := 1) (α := 1) (β := 2)
    (lam := (ln : ℝ) / (ld : ℝ)) (w := w) (by decide) (by decide) (by decide) hk one_pos (by norm_num)
    (div_pos (by exact_mod_cast hln) (by exact_mod_cast hld)) hw_pos hlift_pos
    (fun r hr => statSyracuseDensity_three_one_pos (by decide) (by rwa [show 1 + (k - 1) = k by omega]))
    fun r hr => by
      have h := List.all_eq_true.mp hfib r (mem_coprime3List_iff.mpr hr)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      set f0 := (fInt.getD (r - 1 - r / 3) 0 : ℝ) / (scaleF : ℝ)
      set f1 := (fInt.getD (r + 3 ^ k - 1 - (r + 3 ^ k) / 3) 0 : ℝ) / (scaleF : ℝ)
      set f2 := (fInt.getD (r + 2 * 3 ^ k - 1 - (r + 2 * 3 ^ k) / 3) 0 : ℝ) / (scaleF : ℝ)
      have hf0 : 0 < f0 := hf_pos _ (by simpa using mem_fib_coprimeModP (by decide) hk hr (by decide : 0 ∈ Finset.range 3))
      have hf1 : 0 < f1 := hf_pos _ (by simpa using mem_fib_coprimeModP (by decide) hk hr (by decide : 1 ∈ Finset.range 3))
      have hf2 : 0 < f2 := hf_pos _ (by simpa using mem_fib_coprimeModP (by decide) hk hr (by decide : 2 ∈ Finset.range 3))
      have hR : (f0 ^ 2 * f1 ^ 2 + f1 ^ 2 * f2 ^ 2 + f2 ^ 2 * f0 ^ 2) * (((ln : ℝ) / (ld : ℝ)) * w r) ^ 2 ≤
          3 * (f0 ^ 2 * f1 ^ 2 * f2 ^ 2) := by
        have hI : ((fInt.getD (r - 1 - r / 3) 0 : ℝ) * (fInt.getD (r - 1 - r / 3) 0 : ℝ) *
            (fInt.getD (r + 3 ^ k - 1 - (r + 3 ^ k) / 3) 0 : ℝ) * (fInt.getD (r + 3 ^ k - 1 - (r + 3 ^ k) / 3) 0 : ℝ) +
          (fInt.getD (r + 3 ^ k - 1 - (r + 3 ^ k) / 3) 0 : ℝ) * (fInt.getD (r + 3 ^ k - 1 - (r + 3 ^ k) / 3) 0 : ℝ) *
            (fInt.getD (r + 2 * 3 ^ k - 1 - (r + 2 * 3 ^ k) / 3) 0 : ℝ) * (fInt.getD (r + 2 * 3 ^ k - 1 - (r + 2 * 3 ^ k) / 3) 0 : ℝ) +
          (fInt.getD (r + 2 * 3 ^ k - 1 - (r + 2 * 3 ^ k) / 3) 0 : ℝ) * (fInt.getD (r + 2 * 3 ^ k - 1 - (r + 2 * 3 ^ k) / 3) 0 : ℝ) *
            (fInt.getD (r - 1 - r / 3) 0 : ℝ) * (fInt.getD (r - 1 - r / 3) 0 : ℝ)) *
          ((ln : ℝ) * (ln : ℝ)) * ((wInt.getD (r - 1 - r / 3) 0 : ℝ) * (wInt.getD (r - 1 - r / 3) 0 : ℝ)) *
          ((scaleF : ℝ) * (scaleF : ℝ)) ≤
          3 * ((fInt.getD (r - 1 - r / 3) 0 : ℝ) * (fInt.getD (r - 1 - r / 3) 0 : ℝ) *
            (fInt.getD (r + 3 ^ k - 1 - (r + 3 ^ k) / 3) 0 : ℝ) * (fInt.getD (r + 3 ^ k - 1 - (r + 3 ^ k) / 3) 0 : ℝ) *
            (fInt.getD (r + 2 * 3 ^ k - 1 - (r + 2 * 3 ^ k) / 3) 0 : ℝ) * (fInt.getD (r + 2 * 3 ^ k - 1 - (r + 2 * 3 ^ k) / 3) 0 : ℝ)) *
          ((ld : ℝ) * (ld : ℝ)) * ((scaleW : ℝ) * (scaleW : ℝ)) := by exact_mod_cast h.2
        dsimp only [f0, f1, f2, w]
        have hldR : (0 : ℝ) < (ld : ℝ) := by exact_mod_cast hld
        have hsfR : (0 : ℝ) < (scaleF : ℝ) := by norm_num [scaleF]
        have hswR : (0 : ℝ) < (scaleW : ℝ) := by norm_num [scaleW]
        field_simp [hldR.ne', hsfR.ne', hswR.ne'] at hI ⊢; linarith
      have havg_le : (1 / 3 : ℝ) * ((rmLiftOp 3 1 k 1 w r) ^ (-(2 : ℝ)) +
          (rmLiftOp 3 1 k 1 w (r + 3 ^ k)) ^ (-(2 : ℝ)) +
          (rmLiftOp 3 1 k 1 w (r + 2 * 3 ^ k)) ^ (-(2 : ℝ))) ≤ (((ln : ℝ) / (ld : ℝ)) * w r) ^ (-(2 : ℝ)) := by
        have hmono : ∀ t ∈ Finset.range 3,
            (rmLiftOp 3 1 k 1 w (r + t * 3 ^ k)) ^ (-(2 : ℝ)) ≤
              ((fInt.getD (r + t * 3 ^ k - 1 - (r + t * 3 ^ k) / 3) 0 : ℝ) / (scaleF : ℝ)) ^ (-(2 : ℝ)) := fun t ht =>
          Real.rpow_le_rpow_of_nonpos (hf_pos _ (mem_fib_coprimeModP (by decide) hk hr ht))
            (hfg _ (mem_fib_coprimeModP (by decide) hk hr ht)) (by norm_num)
        have hs1 : (1 / 3 : ℝ) * ((rmLiftOp 3 1 k 1 w r) ^ (-(2 : ℝ)) +
            (rmLiftOp 3 1 k 1 w (r + 3 ^ k)) ^ (-(2 : ℝ)) +
            (rmLiftOp 3 1 k 1 w (r + 2 * 3 ^ k)) ^ (-(2 : ℝ))) ≤
          (1 / 3 : ℝ) * (f0 ^ (-(2 : ℝ)) + f1 ^ (-(2 : ℝ)) + f2 ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add
            (by simpa [f0] using hmono 0 (by decide)) (by simpa [f1] using hmono 1 (by decide)))
            (by simpa [f2] using hmono 2 (by decide))) (by norm_num)
        refine hs1.trans ?_
        have hlnR : (0 : ℝ) < (ln : ℝ) := by exact_mod_cast hln
        have hldR : (0 : ℝ) < (ld : ℝ) := by exact_mod_cast hld
        have hpos_lw : 0 < ((ln : ℝ) / (ld : ℝ)) * w r := mul_pos (div_pos hlnR hldR) (hw_pos r hr)
        rw [show (-(2 : ℝ)) = (-((2 : ℕ) : ℝ)) by norm_num, Real.rpow_neg hf0.le, Real.rpow_neg hf1.le,
            Real.rpow_neg hf2.le, Real.rpow_neg hpos_lw.le]
        simp only [Real.rpow_natCast]
        have hpos_lh : 0 < (((ln : ℝ) / (ld : ℝ)) * w r) ^ 2 := by positivity
        rw [show (1 / 3 : ℝ) * ((f0 ^ 2)⁻¹ + (f1 ^ 2)⁻¹ + (f2 ^ 2)⁻¹) =
            (f0 ^ 2 * f1 ^ 2 + f1 ^ 2 * f2 ^ 2 + f2 ^ 2 * f0 ^ 2) / (3 * (f0 ^ 2 * f1 ^ 2 * f2 ^ 2)) by
              field_simp [hf0.ne', hf1.ne', hf2.ne']; ring,
            div_le_iff₀ (by positivity : 0 < 3 * (f0 ^ 2 * f1 ^ 2 * f2 ^ 2)), inv_mul_eq_div, le_div_iff₀ hpos_lh]
        linarith
      unfold rmOp negPowerMean; simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hpos_lh : 0 < ((ln : ℝ) / (ld : ℝ)) * w r := mul_pos (div_pos (by exact_mod_cast hln) (by exact_mod_cast hld)) (hw_pos r hr)
      have hpos_sum : 0 < (1 / 3 : ℝ) * ((rmLiftOp 3 1 k 1 w r) ^ (-(2 : ℝ)) +
          (rmLiftOp 3 1 k 1 w (r + 3 ^ k)) ^ (-(2 : ℝ)) + (rmLiftOp 3 1 k 1 w (r + 2 * 3 ^ k)) ^ (-(2 : ℝ))) :=
        mul_pos (by norm_num) (add_pos (add_pos
          (Real.rpow_pos_of_pos (hlift_pos _ (by simpa using mem_fib_coprimeModP (by decide) hk hr (by decide : 0 ∈ Finset.range 3))) _)
          (Real.rpow_pos_of_pos (hlift_pos _ (by simpa using mem_fib_coprimeModP (by decide) hk hr (by decide : 1 ∈ Finset.range 3))) _))
          (Real.rpow_pos_of_pos (hlift_pos _ (by simpa using mem_fib_coprimeModP (by decide) hk hr (by decide : 2 ∈ Finset.range 3))) _))
      have hr' := Real.rpow_le_rpow_of_nonpos hpos_sum havg_le (by norm_num : -(1 : ℝ) / 2 ≤ 0)
      rw [← Real.rpow_mul hpos_lh.le, show (-(2 : ℝ)) * (-(1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at hr'
      simpa only [zero_mul, one_mul, add_zero] using hr').2
  simpa using hres_b

private lemma log_one_add_div_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9) ≤ Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / (9 * (1 - x ^ 2))) := by
  let gLog : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t))
  let p : ℝ → ℝ := fun t => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)
  have hgLog_d : ∀ t : ℝ, 0 ≤ t → t < 1 → HasDerivAt gLog (2 / (1 - t ^ 2)) t := fun t ht0 ht1 => by
    have h1p : 0 < 1 + t := by linarith
    have h1m : 0 < 1 - t := by linarith
    exact (((hasDerivAt_id t).const_add 1 |>.div ((hasDerivAt_id t).const_sub 1) h1m.ne').log
      (div_pos h1p h1m).ne').congr_deriv (by
        have h1m2 : 1 - t ^ 2 ≠ 0 := by nlinarith
        dsimp only [Pi.div_apply, id_eq]; field_simp [h1p.ne', h1m.ne', h1m2]; ring)
  have hp_d : ∀ t : ℝ, HasDerivAt p (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6)) t := fun t =>
    ((((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)).add
      ((hasDerivAt_pow 5 t).div_const 5)).add ((hasDerivAt_pow 7 t).div_const 7)).const_mul 2
      |>.congr_deriv (by ring)
  have hmono_zero : ∀ (f f' : ℝ → ℝ), (∀ t, 0 ≤ t → t < 1 → HasDerivAt f (f' t) t) →
      (∀ t, 0 ≤ t → t < 1 → 0 ≤ f' t) → f 0 = 0 → 0 ≤ f x := fun f f' hfd hnn h0 => by
    have hm : MonotoneOn f (Set.Ico 0 1) := monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun t ht => (hfd t ht.1 ht.2).continuousAt.continuousWithinAt)
      (fun t ht => let ht' := Set.mem_Ico.mp (mem_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht))
        (hfd t ht'.1 ht'.2).differentiableAt.differentiableWithinAt)
      (fun t ht => let ht' := Set.mem_Ico.mp (mem_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht))
        by rw [(hfd t ht'.1 ht'.2).deriv]; exact hnn t ht'.1 ht'.2)
    simpa [h0] using hm ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  refine ⟨?_, ?_⟩
  · have h := hmono_zero (fun t => gLog t - (p t + 2 * (t ^ 9 / 9))) (fun t => 2 * t ^ 10 / (1 - t ^ 2))
      (fun t ht0 ht1 => ((hgLog_d t ht0 ht1).sub ((hp_d t).add (((hasDerivAt_pow 9 t).div_const 9).const_mul 2))).congr_deriv (by
        have h1m2 : 1 - t ^ 2 ≠ 0 := by nlinarith
        field_simp [h1m2]; ring))
      (fun t ht0 ht1 => div_nonneg (by positivity) (by nlinarith)) (by simp [gLog, p])
    dsimp only [gLog, p] at h; linarith
  · have h := hmono_zero (fun t => p t + 2 * (t ^ 9 / (9 * (1 - t ^ 2))) - gLog t)
      (fun t => 4 * t ^ 10 / (9 * (1 - t ^ 2) ^ 2))
      (fun t ht0 ht1 => by
        have h1m2 : 0 < 1 - t ^ 2 := by nlinarith
        have hden : HasDerivAt (fun s : ℝ => 9 * (1 - s ^ 2)) (-18 * t) t :=
          ((hasDerivAt_pow 2 t).const_sub 1 |>.const_mul 9).congr_deriv (by ring)
        exact (((hp_d t).add (((hasDerivAt_pow 9 t).div hden (by positivity)).const_mul 2)).sub
          (hgLog_d t ht0 ht1)).congr_deriv (by field_simp [h1m2.ne']; ring))
      (fun t _ _ => by positivity) (by simp [gLog, p])
    dsimp only [gLog, p] at h; linarith

/-- **Compact `k = 2` and `k = 3` Certified Bounds (`p = 3, α = 1`, pure kernel `decide`).** -/
theorem p3_a1_k3_rm_certificates :
    (1 - Real.log (feketeKrasikovFloor 3 1) / Real.log 3 ≤
      1 - Real.log (23 / 40 : ℝ) / Real.log 3) ∧
    (1 - Real.log (feketeKrasikovFloor 3 1) / Real.log 3 ≤
      1 - Real.log (89 / 125 : ℝ) / Real.log 3) ∧
    (1 - Real.log (89 / 125 : ℝ) / Real.log 3 < 1309189 / 1000000) ∧
    (Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun M : ℕ => Real.log (gibbsZ 3 1 1 M 1) / ((M : ℝ) * Real.log 3)) ∧
      Filter.limsup (fun M : ℕ => Real.log (gibbsZ 3 1 1 M 1) / ((M : ℝ) * Real.log 3)) Filter.atTop ≤
        -Real.log (881 / 1000 : ℝ) / Real.log 3) ∧
    (Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun M : ℕ => Real.log (gibbsZ 3 1 1 M 2) / ((M : ℝ) * Real.log 3)) ∧
      Filter.limsup (fun M : ℕ => Real.log (gibbsZ 3 1 1 M 2) / ((M : ℝ) * Real.log 3)) Filter.atTop ≤
        -2 * Real.log (851 / 1000 : ℝ) / Real.log 3) := by
  have hk2 := (cert_inf_bound (k := 2) (by decide) certK2InfW certK2InfF (by decide) (by decide)
    cert_k2_inf_ok.1 cert_k2_inf_ok.2).2
  have hk3 := (cert_inf_bound (k := 3) (by decide) certK3InfW certK3InfF (by decide) (by decide)
    cert_k3_inf_ok.1 cert_k3_inf_ok.2).2
  have hb1 := cert_b1_bound (k := 3) (by decide) certK3B1W certK3B1F (by decide) (by decide)
    cert_k3_b1_ok.1 cert_k3_b1_ok.2
  have hb2 := cert_b2_bound (k := 3) (by decide) certK3B2W certK3B2F (by decide) (by decide)
    cert_k3_b2_ok.1 cert_k3_b2_ok.2
  have hbeat : 1 - Real.log (89 / 125 : ℝ) / Real.log 3 < 1309189 / 1000000 := by
    have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have h32 := (log_one_add_div_one_sub_bounds (x := 1 / 5) (by norm_num) (by norm_num)).1
    rw [show (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 by norm_num] at h32
    have hlog3_lb : (1098612284 : ℝ) / 1000000000 < Real.log 3 := by
      have h2 := Real.log_two_gt_d9
      have hsplit : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith
    have h125 := (log_one_add_div_one_sub_bounds (x := 18 / 107) (by norm_num) (by norm_num)).2
    rw [show (1 + (18 / 107 : ℝ)) / (1 - 18 / 107) = 125 / 89 by norm_num] at h125
    have hlog125_ub : Real.log (125 / 89 : ℝ) < (339677368 : ℝ) / 1000000000 := by
      linarith [show 2 * ((18 / 107 : ℝ) + (18 / 107) ^ 3 / 3 + (18 / 107) ^ 5 / 5 +
        (18 / 107) ^ 7 / 7 + (18 / 107) ^ 9 / (9 * (1 - (18 / 107) ^ 2))) <
        339677368 / 1000000000 by norm_num]
    have hinv : Real.log (89 / 125 : ℝ) = -Real.log (125 / 89 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv, neg_div]
    have hratio : Real.log (125 / 89 : ℝ) / Real.log 3 < 309189 / 1000000 :=
      (div_lt_iff₀ hlog3_pos).mpr (by linarith)
    linarith
  exact ⟨by simpa using hk2, by simpa using hk3, hbeat, by simpa using hb1, by simpa using hb2⟩

end

end CollatzAnalytic.ReverseMinkowskiCertificates

/- APAF Bioinformatics | ReverseMinkowskiCertificates.lean | Approved | 2026-12-28 -/
