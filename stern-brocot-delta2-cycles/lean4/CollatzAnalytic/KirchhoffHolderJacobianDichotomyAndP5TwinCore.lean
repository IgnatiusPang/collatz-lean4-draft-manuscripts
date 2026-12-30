/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Odd-Prime Syracuse Word Injectivity, `L^q` Hölder Jacobian Mismatch, and `p = 5` Twin Structure

Standalone pure-Mathlib formalisation (`SB #730`; zero legacy hub imports, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats`; `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`).

External literature attribution:
- Generalises and classifies the applicability boundary of **Naoufal El Jaouhari's**
  `ConcreteKernel.fixed_total_residue_weight` (`neljaouh/uniform-syracuse-atoms-lean`,
  `doi:10.5281/zenodo.23377671`, strictly `p = 3, α = 1`) to arbitrary odd primes `p ≥ 3`.
- Connects the twin-root condition `2^α - 1 = p^(α - 1)` to the Cramér-Lundberg and
  Archimedean height balance of **Maxwell Siegel & Rory O'Dwyer** (`arXiv:2609.33018`).

Contents:
1. `wordTotal`, `syrWordNum`, `syrWordNum_odd`, `fixed_total_numerator_injective_all_odd_p`,
   and `generalized_fixed_total_residue_weight` (plus concrete `p = 5` non-vacuity witness).
2. `gammaAlpha`, `omegaStep`, and `alpha_one_unfrozen_iff_eq_three`.
3. `exists_unique_twin_root_p_ge_five` (via strict antitonicity of the first derivative).
4. `holderJ1`, `holderJ2`, and `holder_lq_jacobian_mismatch_dichotomy`:
   (a) `1 < holderJ1 p α 1 = ω^(α - 1)` and exact iff criterion for strict monotonicity in `q`
       (holds on `p = 5, 7`, flips already at `p = 11` and for `p ≥ 11`);
   (b) exact Term-2 cutoff `holderJ2 p α q < 1 ↔ q < 1 + α * (-log ω) / log p`;
   (c) **all `p ≥ 5`** global infimum at `q = 1` via `x * e^x / (e^x - 1) < 2 * log 2 < log p`.
5. `p5_twin_explicit_jacobian_and_loss_bounds` (certified rational bounds via `Real.exp_bound`
   and `log(5/4)` artanh bounds, plus `1.122 < 2 - α < 1 / α`).
6. `geomStepProb`, `archimedean_drift_and_cl_twin_identity`, and four-regime non-vacuity witnesses
   (`p3_a1`, `p5_twin`, `p3_a2`, `p5_a1`).
7. Bundled theorem `kirchhoff_holder_jacobian_dichotomy_and_p5_twin_core`.
-/

namespace CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore

noncomputable section

open scoped BigOperators
open Real Set

/-! ## 1. Generalised Syracuse Words and Odd-Prime `ConcreteKernel` -/

/-- Total halving exponent of a Syracuse valuation word `l : List ℕ+`. -/
def wordTotal : List ℕ+ → ℕ
  | [] => 0
  | a :: l => (a : ℕ) + wordTotal l

/-- Forward-order Syracuse numerator `R_p(l)` for base `p` and valuation word `l : List ℕ+`:
for `[a₀, ..., a_{d-1}]`, `2^(wordTotal l) * x_d = p^d * x_0 + syrWordNum p l`. -/
def syrWordNum (p : ℕ) : List ℕ+ → ℕ
  | [] => 0
  | a :: l => p ^ l.length + 2 ^ (a : ℕ) * syrWordNum p l

private lemma odd_pow_mod_two {p : ℕ} (hp_odd : p % 2 = 1) (n : ℕ) : p ^ n % 2 = 1 := by
  induction n with | zero => simp | succ _ ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]

/-- For any odd base `p` and non-empty word `l`, `syrWordNum p l` is odd. -/
theorem syrWordNum_odd {p : ℕ} (hp_odd : p % 2 = 1) (l : List ℕ+) (hl : l ≠ []) :
    syrWordNum p l % 2 = 1 := by
  cases l with
  | nil => contradiction
  | cons a t =>
    simp only [syrWordNum]
    have h1 := odd_pow_mod_two hp_odd t.length
    have h2 : (2 ^ (a : ℕ) * syrWordNum p t) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 a.pos.ne') _)
    omega

private lemma pow_two_mul_odd_lt_false {a b m₁ m₂ : ℕ}
    (hlt : a < b) (hm₁ : m₁ % 2 = 1) (heq : 2 ^ a * m₁ = 2 ^ b * m₂) : False := by
  rw [show 2 ^ b = 2 ^ a * 2 ^ (b - a) by rw [← pow_add, Nat.add_sub_of_le hlt.le], mul_assoc] at heq
  have hd : m₁ % 2 = 0 := by
    rw [Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a) heq]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.sub_ne_zero_of_lt hlt)) _)
  omega

private lemma pow_two_mul_odd_eq_imp {a b m₁ m₂ : ℕ}
    (hm₁ : m₁ % 2 = 1) (hm₂ : m₂ % 2 = 1) (heq : 2 ^ a * m₁ = 2 ^ b * m₂) :
    a = b ∧ m₁ = m₂ := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact (pow_two_mul_odd_lt_false hlt hm₁ heq).elim
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a) heq⟩
  · exact (pow_two_mul_odd_lt_false hgt hm₂ heq.symm).elim

/-- Fixed-length, fixed-total injectivity of `syrWordNum p` for every odd `p`. -/
theorem fixed_total_numerator_injective_all_odd_p {p : ℕ} (hp_odd : p % 2 = 1)
    (l₁ l₂ : List ℕ+) (hlen : l₁.length = l₂.length)
    (htot : wordTotal l₁ = wordTotal l₂) (hnum : syrWordNum p l₁ = syrWordNum p l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons _ _ => simp at hlen
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b t₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [wordTotal] at htot
      cases t₁ with
      | nil => cases t₂ with
        | nil => simp only [wordTotal, add_zero] at htot; exact congrArg (fun x => [x]) (Subtype.ext htot)
        | cons _ _ => simp at hlen
      | cons c₁ u₁ => cases t₂ with
        | nil => simp at hlen
        | cons c₂ u₂ =>
          simp only [syrWordNum] at hnum
          rw [show p ^ (c₁ :: u₁).length = p ^ (c₂ :: u₂).length by rw [hlen]] at hnum
          have ⟨hab, htn⟩ := pow_two_mul_odd_eq_imp
            (syrWordNum_odd hp_odd (c₁ :: u₁) (List.cons_ne_nil _ _))
            (syrWordNum_odd hp_odd (c₂ :: u₂) (List.cons_ne_nil _ _)) (Nat.add_left_cancel hnum)
          rw [Subtype.ext hab, ih (c₂ :: u₂) hlen (by omega) htn]

private lemma card_nat_filter_mod_le {S : Finset ℕ} {m r K : ℕ}
    (hmod : ∀ n ∈ S, n % m = r % m) (hle : ∀ n ∈ S, n ≤ K) : S.card ≤ K / m + 1 := by
  have hinj : Set.InjOn (fun n => n / m) S := fun x hx y hy hdiv => by
    dsimp only at hdiv
    rw [← Nat.div_add_mod x m, ← Nat.div_add_mod y m, hdiv, hmod x hx, hmod y hy]
  calc S.card ≤ (Finset.range (K / m + 1)).card :=
        Finset.card_le_card_of_injOn (fun n => n / m)
          (fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hle n hn)))) hinj
    _ = K / m + 1 := Finset.card_range _

/-- Generalised El Jaouhari fixed-`(d, A)` residue-class weight bound for all odd `p ≥ 3`. -/
theorem generalized_fixed_total_residue_weight {p d A m r : ℕ} {α B : ℝ}
    (hp_ge : 3 ≤ p) (hp_odd : p % 2 = 1) (hm : 0 < m) (hB : 0 ≤ B) (s : Finset (List ℕ+))
    (hlen : ∀ w ∈ s, w.length = d) (htot : ∀ w ∈ s, wordTotal w = A)
    (hbound : ∀ w ∈ s, (syrWordNum p w : ℝ) * ((p : ℝ) ^ d / (2 : ℝ) ^ A) ≤ B) :
    let ω : ℝ := (p : ℝ) ^ d / (2 : ℝ) ^ A
    ∑ _w ∈ s.filter (fun w => syrWordNum p w % m = r % m), ω ^ α ≤
      (B / (m : ℝ)) * ω ^ (α - 1) + ω ^ α := by
  intro ω
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hω_pos : 0 < ω := div_pos (pow_pos hp_pos d) (pow_pos (by norm_num) A)
  let sf := s.filter (fun w => syrWordNum p w % m = r % m)
  let K : ℕ := Nat.floor (B / ω)
  have hinj : Set.InjOn (syrWordNum p) sf := fun w₁ hw₁ w₂ hw₂ hn =>
    fixed_total_numerator_injective_all_odd_p hp_odd w₁ w₂
      ((hlen w₁ (Finset.mem_filter.mp hw₁).1).trans (hlen w₂ (Finset.mem_filter.mp hw₂).1).symm)
      ((htot w₁ (Finset.mem_filter.mp hw₁).1).trans (htot w₂ (Finset.mem_filter.mp hw₂).1).symm) hn
  have hcard_nat : sf.card ≤ K / m + 1 := by
    rw [← Finset.card_image_of_injOn hinj]
    refine card_nat_filter_mod_le (r := r) (K := K) ?_ ?_
    · intro n hn; rcases Finset.mem_image.mp hn with ⟨w, hw, rfl⟩; exact (Finset.mem_filter.mp hw).2
    · intro n hn; rcases Finset.mem_image.mp hn with ⟨w, hw, rfl⟩
      exact Nat.le_floor ((le_div_iff₀ hω_pos).mpr (hbound w (Finset.mem_filter.mp hw).1))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hK_le : ((K / m : ℕ) : ℝ) ≤ (B / ω) / (m : ℝ) := by
    calc ((K / m : ℕ) : ℝ) ≤ (K : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self K m
      _ ≤ (B / ω) / (m : ℝ) :=
          div_le_div_of_nonneg_right (Nat.floor_le (div_nonneg hB hω_pos.le)) hm_pos.le
  have hcard_real : (sf.card : ℝ) ≤ B / ((m : ℝ) * ω) + 1 := by
    calc (sf.card : ℝ) ≤ ((K / m : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
      _ ≤ (B / ω) / (m : ℝ) + 1 := by linarith
      _ = B / ((m : ℝ) * ω) + 1 := by rw [div_div, mul_comm ω (m : ℝ)]
  calc ∑ _w ∈ sf, ω ^ α = (sf.card : ℝ) * ω ^ α := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (B / ((m : ℝ) * ω) + 1) * ω ^ α :=
        mul_le_mul_of_nonneg_right hcard_real (Real.rpow_pos_of_pos hω_pos α).le
    _ = (B / (m : ℝ)) * (ω ^ α / ω) + ω ^ α := by ring
    _ = (B / (m : ℝ)) * ω ^ (α - 1) + ω ^ α := by rw [Real.rpow_sub hω_pos, Real.rpow_one]

/-- Concrete non-vacuity witness for `generalized_fixed_total_residue_weight` at `p = 5`. -/
example :
    let w1 : List ℕ+ := [⟨1, by decide⟩, ⟨3, by decide⟩]
    let w2 : List ℕ+ := [⟨2, by decide⟩, ⟨2, by decide⟩]
    let s : Finset (List ℕ+) := {w1, w2}
    s.card = 2 ∧ syrWordNum 5 w1 = 7 ∧ syrWordNum 5 w2 = 9 ∧
      (∀ w ∈ s, w.length = 2 ∧ wordTotal w = 4 ∧
        (syrWordNum 5 w : ℝ) * ((5 : ℝ) ^ 2 / (2 : ℝ) ^ 4) ≤ 15) := by
  refine ⟨by decide, by decide, by decide, fun w hw => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl <;> exact ⟨by decide, by decide, by norm_num [syrWordNum]⟩

/-! ## 2. Step-Length Exponent `gammaAlpha`, Contraction Factor `omegaStep`, and `α = 1` -/

/-- Mean geometric step length `γ_α = 2^α / (2^α - 1)`. -/
def gammaAlpha (α : ℝ) : ℝ := (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)

/-- Mean-step contraction factor `ω_step(p, α) = p / 2^(γ_α)`. -/
def omegaStep (p α : ℝ) : ℝ := p / (2 : ℝ) ^ (gammaAlpha α)

lemma omegaStep_pos {p α : ℝ} (hp : 0 < p) : 0 < omegaStep p α :=
  div_pos hp (Real.rpow_pos_of_pos (by norm_num) _)

lemma gammaAlpha_one : gammaAlpha 1 = 2 := by unfold gammaAlpha; norm_num

lemma omegaStep_one (p : ℝ) : omegaStep p 1 = p / 4 := by rw [omegaStep, gammaAlpha_one]; norm_num

lemma gammaAlpha_strictAntiOn : StrictAntiOn gammaAlpha (Set.Ioi 0) := by
  intro x hx y _ hxy
  have h2x : (1 : ℝ) < (2 : ℝ) ^ x := Real.one_lt_rpow (by norm_num) hx
  have hlt : (2 : ℝ) ^ x < (2 : ℝ) ^ y := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hxy
  have hrx : gammaAlpha x = 1 + 1 / ((2 : ℝ) ^ x - 1) := by
    unfold gammaAlpha; field_simp [sub_ne_zero.mpr h2x.ne']; ring
  have hry : gammaAlpha y = 1 + 1 / ((2 : ℝ) ^ y - 1) := by
    unfold gammaAlpha; field_simp [sub_ne_zero.mpr (by linarith : (2 : ℝ) ^ y ≠ 1)]; ring
  rw [hrx, hry]
  have h1 := one_div_lt_one_div_of_lt (by linarith : 0 < (2 : ℝ) ^ x - 1)
    (by linarith : (2 : ℝ) ^ x - 1 < (2 : ℝ) ^ y - 1)
  linarith

/-- Among odd primes `p`, `α = 1` is unfrozen (`ω_step(p, 1) < 1`) iff `p = 3`. -/
theorem alpha_one_unfrozen_iff_eq_three {p : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1) :
    omegaStep (p : ℝ) 1 < 1 ↔ p = 3 := by
  rw [omegaStep_one]
  have h2le : 2 ≤ p := hp.two_le
  constructor
  · intro h
    have hp4 : p < 4 := by exact_mod_cast (by linarith : (p : ℝ) < 4)
    omega
  · rintro rfl; norm_num

/-! ## 3. Existence, Uniqueness, and Automatic Unfrozenness of `s_*(p)` for `p ≥ 5` -/

private def twinPhi (p α : ℝ) : ℝ := Real.log ((2 : ℝ) ^ α - 1) + (1 - α) * Real.log p
private def twinDPhi (p α : ℝ) : ℝ := gammaAlpha α * Real.log 2 - Real.log p

private lemma twinPhi_eq_zero_iff {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    twinPhi p α = 0 ↔ (2 : ℝ) ^ α - 1 = p ^ (α - 1) := by
  have h2pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)
  constructor
  · intro h
    unfold twinPhi at h
    have hlog : Real.log ((2 : ℝ) ^ α - 1) = Real.log (p ^ (α - 1)) := by
      rw [Real.log_rpow hp]; linarith
    exact Real.log_injOn_pos h2pos (Real.rpow_pos_of_pos hp _) hlog
  · intro h; unfold twinPhi; have := congrArg Real.log h; rw [Real.log_rpow hp] at this; linarith

private lemma omegaStep_lt_one_iff_twinDPhi_pos {p α : ℝ} (hp : 0 < p) :
    omegaStep p α < 1 ↔ 0 < twinDPhi p α := by
  unfold omegaStep twinDPhi
  have h2pos : 0 < (2 : ℝ) ^ gammaAlpha α := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_lt_one h2pos, ← Real.log_lt_log_iff hp h2pos, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

private lemma hasDerivAt_twinPhi (p α : ℝ) (hα : 0 < α) :
    HasDerivAt (twinPhi p) (twinDPhi p α) α := by
  have h2pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)
  have hpow : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x - 1) ((2 : ℝ) ^ α * Real.log 2) α := by
    have he : HasDerivAt (fun x : ℝ => Real.exp (Real.log 2 * x) - 1)
        (Real.exp (Real.log 2 * α) * Real.log 2) α := by
      simpa using ((Real.hasDerivAt_exp (Real.log 2 * α)).comp α
        (by simpa using (hasDerivAt_id α).const_mul (Real.log 2))).sub_const 1
    rw [show (fun x : ℝ => Real.exp (Real.log 2 * x) - 1) = fun x => (2 : ℝ) ^ x - 1 by
      funext x; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)],
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at he
    exact he
  have hlin : HasDerivAt (fun x : ℝ => (1 - x) * Real.log p) (-Real.log p) α := by
    simpa using ((hasDerivAt_const α (1 : ℝ)).fun_sub (hasDerivAt_id α)).mul_const (Real.log p)
  exact ((hpow.log h2pos.ne').fun_add hlin).congr_deriv (by unfold twinDPhi gammaAlpha; ring)

private lemma twinDPhi_strictAntiOn (p : ℝ) : StrictAntiOn (twinDPhi p) (Set.Ioi 0) := by
  intro x hx y hy hxy
  unfold twinDPhi
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), gammaAlpha_strictAntiOn hx hy hxy]

private lemma twinDPhi_one_neg {p : ℝ} (hp : 5 ≤ p) : twinDPhi p 1 < 0 := by
  unfold twinDPhi; rw [gammaAlpha_one]
  have hlog4 : 2 * Real.log 2 = Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) < p)]

private lemma twin_root_unfrozen {p : ℝ} {α : ℝ} (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1)
    (hzero : twinPhi p α = 0) : omegaStep p α < 1 := by
  rw [omegaStep_lt_one_iff_twinDPhi_pos hp]
  have hcx : ContinuousOn (twinPhi p) (Set.Icc α 1) := fun z hz =>
    (hasDerivAt_twinPhi p z (lt_of_lt_of_le hα0 hz.1)).continuousAt.continuousWithinAt
  obtain ⟨c, ⟨hαc, _⟩, hdc⟩ := exists_hasDerivAt_eq_zero hα1 hcx
    (hzero.trans (by unfold twinPhi; norm_num : (0 : ℝ) = twinPhi p 1))
    (fun z hz => hasDerivAt_twinPhi p z (lt_trans hα0 hz.1))
  linarith [twinDPhi_strictAntiOn p hα0 (lt_trans hα0 hαc) hαc]

/-- For every `p ≥ 5`, there exists a unique twin root `α ∈ (0, 1)` of `2^α - 1 = p^(α - 1)`,
and it automatically satisfies `omegaStep p α < 1`. -/
theorem exists_unique_twin_root_p_ge_five {p : ℕ} (hp : 5 ≤ p) :
    ∃! α : ℝ, 0 < α ∧ α < 1 ∧
      (2 : ℝ) ^ α - 1 = (p : ℝ) ^ (α - 1) ∧ omegaStep (p : ℝ) α < 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hphi1 : twinPhi (p : ℝ) 1 = 0 := by unfold twinPhi; norm_num
  have hb_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
      t⁻¹ * (twinPhi (p : ℝ) (1 + t) - twinPhi (p : ℝ) 1) < 0 ∧ (-1 : ℝ) < t := by
    filter_upwards [(hasDerivAt_twinPhi (p : ℝ) 1 one_pos).tendsto_slope_zero_left.eventually
      (gt_mem_nhds (twinDPhi_one_neg hp_ge5)),
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)] with t ht hI
    exact ⟨ht, hI.1⟩
  rcases (hb_ev.and self_mem_nhdsWithin).exists with ⟨t, ⟨ht_neg, ht_gt⟩, ht_lt0⟩
  let b : ℝ := 1 + t
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hb_lt1 : b < 1 := by dsimp [b]; linarith [show t < 0 from ht_lt0]
  have hphi_b : 0 < twinPhi (p : ℝ) b := by
    rw [hphi1, sub_zero] at ht_neg; nlinarith [inv_lt_zero.mpr (ht_lt0 : t < 0)]
  let a0 : ℝ := Real.log (1 + 1 / (p : ℝ)) / Real.log 2
  have ha0_pos : 0 < a0 := div_pos (Real.log_pos (by linarith [div_pos one_pos hp_pos])) hlog2_pos
  let a : ℝ := min (b / 2) (a0 / 2)
  have ha_pos : 0 < a := lt_min (by linarith) (by linarith)
  have ha_lt_b : a < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h2a_lt : (2 : ℝ) ^ a - 1 < 1 / (p : ℝ) := by
    have hexp := Real.exp_lt_exp.mpr
      ((lt_div_iff₀ hlog2_pos).mp (lt_of_le_of_lt (min_le_right _ _) (by linarith) : a < a0))
    rw [Real.exp_log (by positivity : 0 < 1 + 1 / (p : ℝ))] at hexp
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]; linarith
  have hphi_a : twinPhi (p : ℝ) a < 0 := by
    unfold twinPhi
    have hl := Real.log_lt_log (sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha_pos)) h2a_lt
    rw [one_div, Real.log_inv] at hl; nlinarith
  obtain ⟨α, ⟨hα_lo, hα_hi⟩, hα_zero⟩ := intermediate_value_Icc ha_lt_b.le
    (fun x hx => (hasDerivAt_twinPhi (p : ℝ) x (lt_of_lt_of_le ha_pos hx.1)).continuousAt.continuousWithinAt)
    ⟨hphi_a.le, hphi_b.le⟩
  have hα_pos : 0 < α := lt_of_lt_of_le ha_pos hα_lo
  have hα_lt1 : α < 1 := lt_of_le_of_lt hα_hi hb_lt1
  have hrolle : ∀ x y : ℝ, 0 < x → x < y → twinPhi (p : ℝ) x = 0 → twinPhi (p : ℝ) y = 0 →
      ∃ c ∈ Set.Ioo x y, twinDPhi (p : ℝ) c = 0 := fun x y hx hxy hfx hfy =>
    exists_hasDerivAt_eq_zero hxy
      (fun z hz => (hasDerivAt_twinPhi (p : ℝ) z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt)
      (hfx.trans hfy.symm) (fun z hz => hasDerivAt_twinPhi (p : ℝ) z (lt_trans hx hz.1))
  refine ⟨α, ⟨hα_pos, hα_lt1, (twinPhi_eq_zero_iff hp_pos hα_pos).mp hα_zero,
    twin_root_unfrozen hp_pos hα_pos hα_lt1 hα_zero⟩, ?_⟩
  intro β ⟨hβ_pos, hβ_lt1, hβ_eq, _⟩
  have hβ_zero := (twinPhi_eq_zero_iff hp_pos hβ_pos).mpr hβ_eq
  rcases lt_trichotomy β α with hlt | rfl | hgt
  · obtain ⟨c1, ⟨hβc1, hc1α⟩, hdc1⟩ := hrolle β α hβ_pos hlt hβ_zero hα_zero
    obtain ⟨c2, ⟨hαc2, _⟩, hdc2⟩ := hrolle α 1 hα_pos hα_lt1 hα_zero hphi1
    linarith [twinDPhi_strictAntiOn (p : ℝ) (lt_trans hβ_pos hβc1) (lt_trans hα_pos hαc2) (lt_trans hc1α hαc2)]
  · rfl
  · obtain ⟨c1, ⟨hαc1, hc1β⟩, hdc1⟩ := hrolle α β hα_pos hgt hα_zero hβ_zero
    obtain ⟨c2, ⟨hβc2, _⟩, hdc2⟩ := hrolle β 1 hβ_pos hβ_lt1 hβ_zero hphi1
    linarith [twinDPhi_strictAntiOn (p : ℝ) (lt_trans hα_pos hαc1) (lt_trans hβ_pos hβc2) (lt_trans hc1β hβc2)]

/-! ## 4. Exact Hölder-`L^q` Jacobian-Mismatch Dichotomy (All `p ≥ 5`) -/

/-- First Hölder factor `J_1(p, α; q) = p^(1 - 1/q) * ω_step(p, α)^((α - 1)/q)`. -/
def holderJ1 (p α q : ℝ) : ℝ := p ^ (1 - 1 / q) * (omegaStep p α) ^ ((α - 1) / q)

/-- Second Hölder factor `J_2(p, α; q) = p^(1 - 1/q) * ω_step(p, α)^(α/q)`. -/
def holderJ2 (p α q : ℝ) : ℝ := p ^ (1 - 1 / q) * (omegaStep p α) ^ (α / q)

private lemma x_mul_exp_div_sub_one_lt_two_log_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.log 2) :
    x * Real.exp x / (Real.exp x - 1) < 2 * Real.log 2 := by
  let g : ℝ → ℝ := fun t => 2 * Real.log 2 * (1 - Real.exp (-t)) - t
  let dg : ℝ → ℝ := fun t => 2 * Real.log 2 * Real.exp (-t) - 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (dg t) t := fun t =>
    (((hasDerivAt_const t (1 : ℝ)).fun_sub ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).const_mul
      (2 * Real.log 2)).fun_sub (hasDerivAt_id t) |>.congr_deriv (by dsimp [dg]; ring)
  have hdg_anti : StrictAnti dg := fun u v huv => by
    dsimp [dg]; nlinarith [Real.exp_lt_exp.mpr (by linarith : -v < -u)]
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  have hg1 : g (Real.log 2) = 0 := by
    dsimp [g]; rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
  have hgx_pos : 0 < g x := by
    by_contra hnot; push Not at hnot
    obtain ⟨c1, ⟨_, hc1x⟩, hdg1⟩ := exists_hasDerivAt_eq_slope g dg hx0
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ => hg_deriv t)
    obtain ⟨c2, ⟨hxc2, _⟩, hdg2⟩ := exists_hasDerivAt_eq_slope g dg hx1
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ => hg_deriv t)
    rw [hg0, sub_zero] at hdg1; rw [hg1, zero_sub] at hdg2
    linarith [hdg_anti (lt_trans hc1x hxc2),
      hdg1 ▸ div_nonpos_of_nonpos_of_nonneg hnot (by linarith : 0 ≤ x - 0),
      hdg2 ▸ div_nonneg (by linarith : 0 ≤ -g x) (by linarith : 0 ≤ Real.log 2 - x)]
  rw [div_lt_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx0))]
  have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hex : g x * Real.exp x = 2 * Real.log 2 * (Real.exp x - 1) - x * Real.exp x := by
    dsimp [g]; nlinarith [h1]
  linarith [mul_pos hgx_pos (Real.exp_pos x)]

private lemma alpha_mul_neg_log_omegaStep_lt_log_p {p : ℕ} {α : ℝ}
    (hp : 5 ≤ p) (hα0 : 0 < α) (hα1 : α < 1) :
    α * (-Real.log (omegaStep (p : ℝ) α)) < Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show -Real.log (omegaStep (p : ℝ) α) = gammaAlpha α * Real.log 2 - Real.log (p : ℝ) by
    unfold omegaStep; rw [Real.log_div hp_pos.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)]; ring]
  let x : ℝ := α * Real.log 2
  have hterm : α * (gammaAlpha α * Real.log 2) = x * Real.exp x / (Real.exp x - 1) := by
    unfold gammaAlpha; rw [show (2 : ℝ) ^ α = Real.exp x by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]]; dsimp [x]; ring
  have hlt1 := x_mul_exp_div_sub_one_lt_two_log_two (x := x)
    (mul_pos hα0 hlog2_pos) (by dsimp [x]; nlinarith)
  have hlt2 : 2 * Real.log 2 < Real.log (p : ℝ) := by
    rw [show 2 * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 4 < p))
  nlinarith [Real.log_pos (by exact_mod_cast (by omega : 1 < p) : (1 : ℝ) < p)]

private lemma log_holderJ1_eq {p α q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.log (holderJ1 p α q) = ((1 - α) * (-Real.log (omegaStep p α)) + (q - 1) * Real.log p) / q := by
  have hω := omegaStep_pos (α := α) hp; unfold holderJ1
  rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.rpow_pos_of_pos hω _).ne',
    Real.log_rpow hp, Real.log_rpow hω]; field_simp [hq.ne']; ring

private lemma neg_q_mul_log_holderJ2_eq {p α q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    q * (-Real.log (holderJ2 p α q)) = α * (-Real.log (omegaStep p α)) - (q - 1) * Real.log p := by
  have hω := omegaStep_pos (α := α) hp; unfold holderJ2
  rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.rpow_pos_of_pos hω _).ne',
    Real.log_rpow hp, Real.log_rpow hω]; field_simp [hq.ne']; ring

/-- Exact Hölder-`L^q` Jacobian-mismatch dichotomy for all `p ≥ 5` and `α ∈ (0, 1)` with
`ω_step(p, α) < 1`:
- (a) `1 < ω^(α - 1) = J_1(1)` and exact iff criterion for strict monotonicity of `J_1(q)`;
- (b) exact Term-2 cutoff `J_2(q) < 1 ↔ q < 1 + α * (-log ω) / log p`;
- (c) **universal all `p ≥ 5` global infimum at `q = 1`** across `[1, log_p(N_typ))`. -/
theorem holder_lq_jacobian_mismatch_dichotomy {p : ℕ} {α : ℝ}
    (hp : 5 ≤ p) (hα0 : 0 < α) (hα1 : α < 1) (hω_lt1 : omegaStep (p : ℝ) α < 1) :
    let L := Real.log (p : ℝ)
    let D := -Real.log (omegaStep (p : ℝ) α)
    let qCrit := 1 + α * D / L
    (holderJ1 (p : ℝ) α 1 = (omegaStep (p : ℝ) α) ^ (α - 1) ∧ 1 < holderJ1 (p : ℝ) α 1) ∧
    (∀ q₁ q₂ : ℝ, 1 ≤ q₁ → q₁ < q₂ →
      (holderJ1 (p : ℝ) α q₁ < holderJ1 (p : ℝ) α q₂ ↔ (1 - α) * D < L)) ∧
    (∀ q : ℝ, 1 ≤ q → (holderJ2 (p : ℝ) α q < 1 ↔ q < qCrit)) ∧
    (∀ q : ℝ, 1 ≤ q → q < qCrit →
      (1 / α - 1) * L ≤
        (Real.log (holderJ1 (p : ℝ) α q) / (q * (-Real.log (holderJ2 (p : ℝ) α q)))) * L ∧
      ((1 / α - 1) * L =
        (Real.log (holderJ1 (p : ℝ) α q) / (q * (-Real.log (holderJ2 (p : ℝ) α q)))) * L ↔
        q = 1)) := by
  intro L D qCrit
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hω_pos : 0 < omegaStep (p : ℝ) α := omegaStep_pos hp_pos
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hD_pos : 0 < D := neg_pos.mpr (Real.log_neg hω_pos hω_lt1)
  have hJ1_pos : ∀ q : ℝ, 0 < holderJ1 (p : ℝ) α q := fun q =>
    mul_pos (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hω_pos _)
  have hJ2_pos : ∀ q : ℝ, 0 < holderJ2 (p : ℝ) α q := fun q =>
    mul_pos (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hω_pos _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq1 : holderJ1 (p : ℝ) α 1 = (omegaStep (p : ℝ) α) ^ (α - 1) := by unfold holderJ1; norm_num
    refine ⟨heq1, ?_⟩
    rw [heq1, ← Real.log_pos_iff (Real.rpow_pos_of_pos hω_pos _).le, Real.log_rpow hω_pos]
    dsimp [D] at hD_pos; nlinarith
  · intro q₁ q₂ hq₁ hq₁₂
    have hq1_pos : 0 < q₁ := by linarith
    have hq2_pos : 0 < q₂ := by linarith
    rw [← Real.log_lt_log_iff (hJ1_pos q₁) (hJ1_pos q₂),
      log_holderJ1_eq hp_pos hq1_pos, log_holderJ1_eq hp_pos hq2_pos]
    have hdiff : ((1 - α) * D + (q₂ - 1) * L) / q₂ - ((1 - α) * D + (q₁ - 1) * L) / q₁ =
        ((q₂ - q₁) / (q₁ * q₂)) * (L - (1 - α) * D) := by field_simp [hq1_pos.ne', hq2_pos.ne']; ring
    have hfac : 0 < (q₂ - q₁) / (q₁ * q₂) := div_pos (by linarith) (mul_pos hq1_pos hq2_pos)
    exact ⟨fun h => by nlinarith, fun h => by nlinarith [mul_pos hfac (by linarith : 0 < L - (1 - α) * D)]⟩
  · intro q hq
    have hq_pos : 0 < q := by linarith
    rw [← Real.log_neg_iff (hJ2_pos q)]
    have h1 : Real.log (holderJ2 (p : ℝ) α q) < 0 ↔ 0 < q * (-Real.log (holderJ2 (p : ℝ) α q)) :=
      ⟨fun h => mul_pos hq_pos (neg_pos.mpr h), fun h => by nlinarith⟩
    rw [h1, neg_q_mul_log_holderJ2_eq hp_pos hq_pos]
    dsimp [qCrit]
    exact ⟨fun h => by linarith [(lt_div_iff₀ hL_pos).mpr (by linarith : (q - 1) * L < α * D)],
      fun h => by linarith [(lt_div_iff₀ hL_pos).mp (by linarith : q - 1 < α * D / L)]⟩
  · intro q hq hq_lt
    have hq_pos : 0 < q := by linarith
    have hαD_lt_L := alpha_mul_neg_log_omegaStep_lt_log_p hp hα0 hα1
    have hden_eq := neg_q_mul_log_holderJ2_eq (α := α) hp_pos hq_pos
    have hden_pos : 0 < α * D - (q - 1) * L := by
      linarith [(lt_div_iff₀ hL_pos).mp (by dsimp [qCrit] at hq_lt; linarith : q - 1 < α * D / L)]
    let fac := D * ((α + q * (1 - α)) * L - α * (1 - α) * D) / (α * D * q * (α * D - (q - 1) * L))
    have hdiff_eq :
        Real.log (holderJ1 (p : ℝ) α q) / (q * (-Real.log (holderJ2 (p : ℝ) α q))) - (1 / α - 1) =
          (q - 1) * fac := by
      have hne : α * D - (q - 1) * L ≠ 0 := hden_pos.ne'
      rw [log_holderJ1_eq hp_pos hq_pos, hden_eq]
      change (((1 - α) * D + (q - 1) * L) / q) / (α * D - (q - 1) * L) - (1 / α - 1) = (q - 1) * fac
      dsimp [fac]; field_simp [hα0.ne', hD_pos.ne', hq_pos.ne', hne]; ring
    have hcore_pos : 0 < (α + q * (1 - α)) * L - α * (1 - α) * D := by nlinarith
    have hfac_pos : 0 < fac :=
      div_pos (mul_pos hD_pos hcore_pos) (mul_pos (mul_pos (mul_pos hα0 hD_pos) hq_pos) hden_pos)
    refine ⟨mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (by linarith : 0 ≤ q - 1) hfac_pos.le]) hL_pos.le,
      ⟨fun heq => by
          have hz := hdiff_eq.symm.trans (show Real.log (holderJ1 (p : ℝ) α q) /
              (q * (-Real.log (holderJ2 (p : ℝ) α q))) - (1 / α - 1) = 0 by
            linarith [mul_right_cancel₀ hL_pos.ne' heq])
          rcases mul_eq_zero.mp hz with hq1 | hf0 <;> linarith,
       by rintro rfl; rw [show Real.log (holderJ1 (p : ℝ) α 1) / (1 * (-Real.log (holderJ2 (p : ℝ) α 1))) =
            1 / α - 1 by linarith [show (1 - 1 : ℝ) * fac = 0 by ring]]⟩⟩

/-! ## 5. Certified `p = 5` Twin-Root Jacobian and Loss Bounds -/

private lemma log_five_bounds :
    (1609437911 : ℝ) / 1000000000 < Real.log 5 ∧ Real.log 5 < (1609437913 : ℝ) / 1000000000 := by
  let x : ℝ := 1 / 9
  let P : ℝ → ℝ := fun t => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)
  let F : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t))
  have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt F (2 / (1 - t ^ 2)) t := fun t ht => by
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by dsimp [x] at ht; linarith [ht.2]
    have hq : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u)) (2 / (1 - t) ^ 2) t :=
      (((hasDerivAt_id t).const_add 1).fun_div ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))
        h1m.ne').congr_deriv (by dsimp [id]; ring)
    refine (hq.log (div_pos h1p h1m).ne').congr_deriv ?_
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, show x = 1 / 9 from rfl]
    field_simp [h1p.ne', h1m.ne', h1t2]; ring
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6)) t := fun t =>
    ((((hasDerivAt_id t).fun_add ((hasDerivAt_pow 3 t).div_const 3)).fun_add
      ((hasDerivAt_pow 5 t).div_const 5)).fun_add ((hasDerivAt_pow 7 t).div_const 7)).const_mul 2
      |>.congr_deriv (by ring)
  have hterm_deriv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => 2 * u ^ 9 / (9 * (1 - x ^ 2))) (2 * t ^ 8 / (1 - x ^ 2)) t := fun t =>
    (((hasDerivAt_pow 9 t).const_mul 2).div_const (9 * (1 - x ^ 2))).congr_deriv (by field_simp; ring)
  have hFx : F x = Real.log (5 / 4) := by dsimp [F, x]; norm_num
  have hlo_54 : P x ≤ Real.log (5 / 4) := by
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => ((hF_deriv t ht).fun_sub (hP_deriv t)).continuousAt.continuousWithinAt)
      (fun t ht => ((hF_deriv t (interior_subset ht)).fun_sub (hP_deriv t)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have htI := interior_subset ht; rw [((hF_deriv t htI).fun_sub (hP_deriv t)).deriv]
        have hd : 0 < 1 - t ^ 2 := by dsimp [x] at htI; nlinarith [htI.1, htI.2]
        rw [show 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6) = 2 * t ^ 8 / (1 - t ^ 2) by
          field_simp [hd.ne']; ring]; positivity)
    have h := hm ⟨le_rfl, by dsimp [x]; norm_num⟩ ⟨by dsimp [x]; norm_num, le_rfl⟩ (by dsimp [x]; norm_num)
    dsimp [F, P] at h ⊢; rw [← hFx]; simp at h; linarith
  have hhi_54 : Real.log (5 / 4) ≤ P x + 2 * x ^ 9 / (9 * (1 - x ^ 2)) := by
    have ha := antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (fun t ht => ((hF_deriv t ht).fun_sub ((hP_deriv t).fun_add (hterm_deriv t))).continuousAt.continuousWithinAt)
      (fun t ht => ((hF_deriv t (interior_subset ht)).fun_sub ((hP_deriv t).fun_add (hterm_deriv t))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have htI := interior_subset ht; rw [((hF_deriv t htI).fun_sub ((hP_deriv t).fun_add (hterm_deriv t))).deriv]
        have hd_t : 0 < 1 - t ^ 2 := by dsimp [x] at htI; nlinarith [htI.1, htI.2]
        have hf := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * t ^ 8) (by dsimp [x]; norm_num : 0 < 1 - x ^ 2)
          (by nlinarith [htI.1, htI.2] : 1 - x ^ 2 ≤ 1 - t ^ 2)
        have hs : 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6) = 2 * t ^ 8 / (1 - t ^ 2) := by
          field_simp [hd_t.ne']; ring
        linarith)
    have h := ha ⟨le_rfl, by dsimp [x]; norm_num⟩ ⟨by dsimp [x]; norm_num, le_rfl⟩ (by dsimp [x]; norm_num)
    dsimp [F, P] at h ⊢; rw [← hFx]; simp at h; linarith
  have hlog5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (5 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  rw [hlog5]; dsimp [P, x] at hlo_54 hhi_54; norm_num at hlo_54 hhi_54
  exact ⟨by linarith, by linarith⟩

private lemma exp_lo_9 {y r : ℝ} (hy : |y| ≤ 1)
    (hr : r < (∑ k ∈ Finset.range 9, y ^ k / (k.factorial : ℝ)) - |y| ^ 9 * (10 / (362880 * 9))) :
    r < Real.exp y := by
  have hb := Real.exp_bound hy (n := 9) (by decide)
  rw [show ((9 : ℕ).succ : ℝ) / ((9 : ℕ).factorial * (9 : ℕ)) = (10 : ℝ) / (362880 * 9) by
    norm_num [Nat.factorial]] at hb
  linarith [(abs_le.mp hb).1]

private lemma exp_hi_9 {y r : ℝ} (hy : |y| ≤ 1)
    (hr : (∑ k ∈ Finset.range 9, y ^ k / (k.factorial : ℝ)) + |y| ^ 9 * (10 / (362880 * 9)) < r) :
    Real.exp y < r := by
  have hb := Real.exp_bound hy (n := 9) (by decide)
  rw [show ((9 : ℕ).succ : ℝ) / ((9 : ℕ).factorial * (9 : ℕ)) = (10 : ℝ) / (362880 * 9) by
    norm_num [Nat.factorial]] at hb
  linarith [(abs_le.mp hb).2]

private lemma p5_twin_alpha_bracket {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (heq : (2 : ℝ) ^ α - 1 = (5 : ℝ) ^ (α - 1)) :
    (6509 : ℝ) / 10000 < α ∧ α < (6510 : ℝ) / 10000 := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9; have ⟨h5lo, h5hi⟩ := log_five_bounds
  have hlt_lo : (2 : ℝ) ^ ((6509 : ℝ) / 10000) < 1 + (5 : ℝ) ^ (-(3491 : ℝ) / 10000) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
    have h1 := exp_hi_9 (y := (4511695 : ℝ) / 10000000) (r := (1570148 : ℝ) / 1000000) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
    have h2 := exp_lo_9 (y := -(5618548 : ℝ) / 10000000) (r := (570149 : ℝ) / 1000000) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
    linarith [Real.exp_le_exp.mpr (by linarith : Real.log 2 * (6509 / 10000) ≤ (4511695 : ℝ) / 10000000),
      Real.exp_le_exp.mpr (by linarith : -(5618548 : ℝ) / 10000000 ≤ Real.log 5 * (-(3491 : ℝ) / 10000))]
  have hgt_hi : 1 + (5 : ℝ) ^ (-(3490 : ℝ) / 10000) < (2 : ℝ) ^ ((6510 : ℝ) / 10000) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
    have h1 := exp_lo_9 (y := (4512388 : ℝ) / 10000000) (r := (1570250 : ℝ) / 1000000) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
    have h2 := exp_hi_9 (y := -(5616938 : ℝ) / 10000000) (r := (570249 : ℝ) / 1000000) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
    linarith [Real.exp_le_exp.mpr (by linarith : (4512388 : ℝ) / 10000000 ≤ Real.log 2 * (6510 / 10000)),
      Real.exp_le_exp.mpr (by linarith : Real.log 5 * (-(3490 : ℝ) / 10000) ≤ -(5616938 : ℝ) / 10000000)]
  have hphi_lo : twinPhi 5 ((6509 : ℝ) / 10000) < 0 := by
    unfold twinPhi
    have hl := Real.log_lt_log (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num)))
      (by linarith : (2 : ℝ) ^ ((6509 : ℝ) / 10000) - 1 < (5 : ℝ) ^ (-(3491 : ℝ) / 10000))
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at hl; linarith
  have hphi_hi : 0 < twinPhi 5 ((6510 : ℝ) / 10000) := by
    unfold twinPhi
    have hl := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _)
      (by linarith : (5 : ℝ) ^ (-(3490 : ℝ) / 10000) < (2 : ℝ) ^ ((6510 : ℝ) / 10000) - 1)
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at hl; linarith
  obtain ⟨β, ⟨hβ_lo, hβ_hi⟩, hβ_zero⟩ := intermediate_value_Icc
    (by norm_num : (6509 : ℝ) / 10000 ≤ 6510 / 10000)
    (fun x hx => (hasDerivAt_twinPhi 5 x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    ⟨hphi_lo.le, hphi_hi.le⟩
  have hβ_pos : 0 < β := by linarith
  have hβ_lt1 : β < 1 := by linarith
  have hα_zero := (twinPhi_eq_zero_iff (by norm_num) hα0).mpr heq
  have hβ_eq := (twinPhi_eq_zero_iff (by norm_num) hβ_pos).mp hβ_zero
  obtain ⟨_, _, huniq⟩ := exists_unique_twin_root_p_ge_five (p := 5) (by decide)
  rw [(huniq α ⟨hα0, hα1, heq, twin_root_unfrozen (by norm_num) hα0 hα1 hα_zero⟩).trans
      (huniq β ⟨hβ_pos, hβ_lt1, hβ_eq, twin_root_unfrozen (by norm_num) hβ_pos hβ_lt1 hβ_zero⟩).symm]
  exact ⟨lt_of_le_of_ne hβ_lo (fun h => by rw [← h] at hβ_zero; linarith),
    lt_of_le_of_ne hβ_hi (fun h => by rw [h] at hβ_zero; linarith)⟩

/-- Explicit certified `p = 5` twin-root Jacobian, cutoff, and exponential-loss bounds. -/
theorem p5_twin_explicit_jacobian_and_loss_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (heq : (2 : ℝ) ^ α - 1 = (5 : ℝ) ^ (α - 1)) :
    (6509 : ℝ) / 10000 < α ∧ α < (6510 : ℝ) / 10000 ∧
    (1110 : ℝ) / 1000 < holderJ1 5 α 1 ∧ holderJ1 5 α 1 < (1111 : ℝ) / 1000 ∧
    (1121 : ℝ) / 1000 < 1 + α * (-Real.log (omegaStep 5 α)) / Real.log 5 ∧
    1 + α * (-Real.log (omegaStep 5 α)) / Real.log 5 < (1122 : ℝ) / 1000 ∧
    (1122 : ℝ) / 1000 < 2 - α ∧ 2 - α < 1 / α ∧
    (862 : ℝ) / 1000 < (1 / α - 1) * Real.log 5 ∧
    (236 : ℝ) / 100 < (5 : ℝ) ^ (1 / α - 1) ∧
    (1 - α) * (-Real.log (omegaStep 5 α)) < Real.log 5 := by
  have ⟨hα_lo, hα_hi⟩ := p5_twin_alpha_bracket hα0 hα1 heq
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9; have ⟨h5lo, h5hi⟩ := log_five_bounds
  have h2a_lo : (1570147 : ℝ) / 1000000 < (2 : ℝ) ^ α := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (exp_lo_9 (y := (4511694 : ℝ) / 10000000) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)).trans
      (Real.exp_lt_exp.mpr (by nlinarith))
  have h2a_hi : (2 : ℝ) ^ α < (1570257 : ℝ) / 1000000 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (Real.exp_lt_exp.mpr (by nlinarith : Real.log 2 * α < (4512390 : ℝ) / 10000000)).trans
      (exp_hi_9 (y := (4512390 : ℝ) / 10000000) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num))
  have hga_lo : (275359 : ℝ) / 100000 < gammaAlpha α := by unfold gammaAlpha; rw [lt_div_iff₀ (by linarith)]; linarith
  have hga_hi : gammaAlpha α < (27540 : ℝ) / 10000 := by unfold gammaAlpha; rw [div_lt_iff₀ (by linarith)]; linarith
  have hD_eq : -Real.log (omegaStep 5 α) = gammaAlpha α * Real.log 2 - Real.log 5 := by
    unfold omegaStep; rw [Real.log_div (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)]; ring
  have hD_lo : (2992 : ℝ) / 10000 < -Real.log (omegaStep 5 α) := by rw [hD_eq]; nlinarith
  have hD_hi : -Real.log (omegaStep 5 α) < (2995 : ℝ) / 10000 := by rw [hD_eq]; nlinarith
  have hJ1_eq : holderJ1 5 α 1 = Real.exp ((1 - α) * (-Real.log (omegaStep 5 α))) := by
    unfold holderJ1; simp only [div_one, sub_self, Real.rpow_zero, one_mul]
    rw [Real.rpow_def_of_pos (omegaStep_pos (by norm_num))]; congr 1; ring
  have hJ1_lo : (1110 : ℝ) / 1000 < holderJ1 5 α 1 := by
    rw [hJ1_eq]
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (10442 : ℝ) / 100000) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs; norm_num at hs
    linarith [Real.exp_lt_exp.mpr (by nlinarith : (10442 : ℝ) / 100000 < (1 - α) * (-Real.log (omegaStep 5 α)))]
  have hJ1_hi : holderJ1 5 α 1 < (1111 : ℝ) / 1000 := by
    rw [hJ1_eq]
    exact (Real.exp_lt_exp.mpr (by nlinarith : (1 - α) * (-Real.log (omegaStep 5 α)) < (10456 : ℝ) / 100000)).trans
      (exp_hi_9 (y := (10456 : ℝ) / 100000) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num))
  have hlog5_pos : 0 < Real.log 5 := by linarith
  have hq_lo : (1121 : ℝ) / 1000 < 1 + α * (-Real.log (omegaStep 5 α)) / Real.log 5 := by
    linarith [(lt_div_iff₀ hlog5_pos).mpr (by nlinarith : (121 : ℝ) / 1000 * Real.log 5 < α * (-Real.log (omegaStep 5 α)))]
  have hq_hi : 1 + α * (-Real.log (omegaStep 5 α)) / Real.log 5 < (1122 : ℝ) / 1000 := by
    linarith [(div_lt_iff₀ hlog5_pos).mpr (by nlinarith : α * (-Real.log (omegaStep 5 α)) < (122 : ℝ) / 1000 * Real.log 5)]
  have hloss_lo : (862 : ℝ) / 1000 < (1 / α - 1) * Real.log 5 := by
    have := one_div_lt_one_div_of_lt hα0 hα_hi; nlinarith
  have h5loss_lo : (236 : ℝ) / 100 < (5 : ℝ) ^ (1 / α - 1) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (862 : ℝ) / 1000) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs; norm_num at hs
    linarith [Real.exp_lt_exp.mpr (by linarith : (862 : ℝ) / 1000 < Real.log 5 * (1 / α - 1))]
  exact ⟨hα_lo, hα_hi, hJ1_lo, hJ1_hi, hq_lo, hq_hi, by linarith,
    (lt_div_iff₀ hα0).mpr (by nlinarith), hloss_lo, h5loss_lo, by nlinarith⟩

/-! ## 6. Archimedean Drift, Cramér-Lundberg Twin Identity, and Four-Regime Witnesses -/

/-- Exact geometric step probability `P_α(a = k + 1) = (2^α - 1) * 2^(-α(k+1))`. -/
def geomStepProb (α : ℝ) (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * ((k + 1 : ℕ) : ℝ))

private lemma geomStepProb_eq_mul_pow {α : ℝ} (k : ℕ) :
    geomStepProb α k = (1 - (2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k := by
  have h2α : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hpow : (2 : ℝ) ^ (-α * ((k + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (-α)) ^ (k + 1) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  unfold geomStepProb
  rw [hpow, pow_succ, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [h2α.ne']

/-- Exact Archimedean drift sign separation and Cramér-Lundberg twin-root identity
`α + θ_* = twinRoot(p)` (expressed via exact `HasSum` / `tsum` series). -/
theorem archimedean_drift_and_cl_twin_identity {p : ℕ} {α : ℝ}
    (hp : 3 ≤ p) (hα : 0 < α) (htwin : (2 : ℝ) ^ α - 1 = (p : ℝ) ^ (α - 1)) :
    (∑' k : ℕ, geomStepProb α k = 1) ∧
    (∑' k : ℕ, geomStepProb α k * ((k + 1 : ℕ) : ℝ) = gammaAlpha α) ∧
    (∑' k : ℕ, geomStepProb α k * Real.log ((p : ℝ) / (2 : ℝ) ^ (k + 1)) =
      Real.log (omegaStep (p : ℝ) α)) ∧
    (∀ θ : ℝ, 0 < α + θ →
      (∑' k : ℕ, geomStepProb α k * ((p : ℝ) / (2 : ℝ) ^ (k + 1)) ^ θ = 1 ↔
        (2 : ℝ) ^ (α + θ) - 1 = (p : ℝ) ^ ((α + θ) - 1))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  let q : ℝ := (2 : ℝ) ^ (-α)
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum_prob : HasSum (geomStepProb α) 1 := by
    have hg := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (1 - q)
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hq1.ne')] at hg
    exact hg.congr_fun fun k => geomStepProb_eq_mul_pow k
  have hsum_mean : HasSum (fun k : ℕ => geomStepProb α k * ((k + 1 : ℕ) : ℝ)) (gammaAlpha α) := by
    have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
    have h12 := ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_lt_one hq0.le hq1)).mul_left (1 - q)
    have hval : (1 - q) * (q / (1 - q) ^ 2 + (1 - q)⁻¹) = gammaAlpha α := by
      have h2α : (2 : ℝ) ^ α = q⁻¹ := by dsimp [q]; rw [Real.rpow_neg (by norm_num), inv_inv]
      unfold gammaAlpha; rw [h2α]; field_simp [hq0.ne', (sub_ne_zero.mpr hq1.ne')]; ring
    rw [hval] at h12
    exact h12.congr_fun fun k => by rw [geomStepProb_eq_mul_pow]; push_cast; ring
  have hsum_drift :
      HasSum (fun k : ℕ => geomStepProb α k * Real.log ((p : ℝ) / (2 : ℝ) ^ (k + 1)))
        (Real.log (omegaStep (p : ℝ) α)) := by
    have hcomb := (hsum_prob.mul_right (Real.log (p : ℝ))).sub (hsum_mean.mul_right (Real.log 2))
    rw [show 1 * Real.log (p : ℝ) - gammaAlpha α * Real.log 2 = Real.log (omegaStep (p : ℝ) α) by
      unfold omegaStep
      rw [Real.log_div hp_pos.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]; ring] at hcomb
    exact hcomb.congr_fun fun k => by
      rw [Real.log_div hp_pos.ne' (pow_pos (by norm_num) (k + 1)).ne', Real.log_pow]; ring
  refine ⟨hsum_prob.tsum_eq, hsum_mean.tsum_eq, hsum_drift.tsum_eq, fun θ hαθ => ?_⟩
  let q' : ℝ := (2 : ℝ) ^ (-(α + θ))
  have hq'0 : 0 < q' := Real.rpow_pos_of_pos (by norm_num) _
  have hq'1 : q' < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hmgf : HasSum (fun k : ℕ => geomStepProb α k * ((p : ℝ) / (2 : ℝ) ^ (k + 1)) ^ θ)
      ((p : ℝ) ^ (α + θ - 1) / ((2 : ℝ) ^ (α + θ) - 1)) := by
    have hg := (hasSum_geometric_of_lt_one hq'0.le hq'1).mul_left
      ((p : ℝ) ^ θ * ((2 : ℝ) ^ α - 1) * q')
    have hval : (p : ℝ) ^ θ * ((2 : ℝ) ^ α - 1) * q' * (1 - q')⁻¹ =
        (p : ℝ) ^ (α + θ - 1) / ((2 : ℝ) ^ (α + θ) - 1) := by
      have h2_pos : 0 < (2 : ℝ) ^ (α + θ) := Real.rpow_pos_of_pos (by norm_num) _
      have h2_gt1 : 1 < (2 : ℝ) ^ (α + θ) := Real.one_lt_rpow (by norm_num) hαθ
      rw [htwin, show q' = ((2 : ℝ) ^ (α + θ))⁻¹ by
        dsimp [q']; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)], mul_assoc,
        show (p : ℝ) ^ θ * (p : ℝ) ^ (α - 1) = (p : ℝ) ^ (α + θ - 1) by
          rw [← Real.rpow_add hp_pos]; congr 1; ring]
      field_simp [h2_pos.ne', (sub_pos.mpr h2_gt1).ne']
    rw [hval] at hg
    refine hg.congr_fun fun k => ?_
    unfold geomStepProb
    rw [Real.div_rpow hp_pos.le (pow_pos (by norm_num) (k + 1)).le,
      ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hpow : (2 : ℝ) ^ (-α * ((k + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * θ)) =
        q' * q' ^ k := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; dsimp [q']
      rw [← pow_succ', ← Real.rpow_natCast ((2 : ℝ) ^ (-(α + θ))) (k + 1),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; push_cast; ring
    have h1 := congrArg (fun z => (p : ℝ) ^ θ * ((2 : ℝ) ^ α - 1) * z) hpow
    linarith
  rw [hmgf.tsum_eq, div_eq_one_iff_eq (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hαθ)).ne', eq_comm]

/-! ## 7. Principal Bundled Theorem (`SB #730`) -/

/-- Principal bundled declaration (`SB #730`): odd-prime `ConcreteKernel` injectivity, `α = 1`
uniqueness at `p = 3`, existence/uniqueness of `s_*(p)` for `p ≥ 5`, universal Hölder-`L^q`
mismatch dichotomy with infimum at `q = 1`, certified `p = 5` bounds, four-regime drift separation,
and Cramér-Lundberg twin identity (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`). -/
theorem kirchhoff_holder_jacobian_dichotomy_and_p5_twin_core :
    (∀ {p : ℕ}, p % 2 = 1 → ∀ l₁ l₂ : List ℕ+,
      l₁.length = l₂.length → wordTotal l₁ = wordTotal l₂ →
      syrWordNum p l₁ = syrWordNum p l₂ → l₁ = l₂) ∧
    (∀ {p : ℕ}, Nat.Prime p → p % 2 = 1 → (omegaStep (p : ℝ) 1 < 1 ↔ p = 3)) ∧
    (∀ {p : ℕ}, 5 ≤ p → ∃! α : ℝ, 0 < α ∧ α < 1 ∧
      (2 : ℝ) ^ α - 1 = (p : ℝ) ^ (α - 1) ∧ omegaStep (p : ℝ) α < 1) ∧
    (∀ {p : ℕ} {α : ℝ}, 5 ≤ p → 0 < α → α < 1 → omegaStep (p : ℝ) α < 1 →
      ∀ q : ℝ, 1 ≤ q → q < 1 + α * (-Real.log (omegaStep (p : ℝ) α)) / Real.log (p : ℝ) →
        (1 / α - 1) * Real.log (p : ℝ) ≤
          (Real.log (holderJ1 (p : ℝ) α q) / (q * (-Real.log (holderJ2 (p : ℝ) α q)))) *
            Real.log (p : ℝ)) ∧
    (∃ α : ℝ, (6509 : ℝ) / 10000 < α ∧ α < (6510 : ℝ) / 10000 ∧
      (2 : ℝ) ^ α - 1 = (5 : ℝ) ^ (α - 1) ∧
      (1110 : ℝ) / 1000 < holderJ1 5 α 1 ∧ holderJ1 5 α 1 < (1111 : ℝ) / 1000 ∧
      (862 : ℝ) / 1000 < (1 / α - 1) * Real.log 5 ∧ (236 : ℝ) / 100 < (5 : ℝ) ^ (1 / α - 1) ∧
      Real.log (omegaStep 5 α) < 0 ∧
      (∑' k : ℕ, geomStepProb α k * ((5 : ℝ) / (2 : ℝ) ^ (k + 1)) ^ (1 - α) = 1)) ∧
    (Real.log (omegaStep 3 1) < 0 ∧
      (∑' k : ℕ, geomStepProb 1 k * ((3 : ℝ) / (2 : ℝ) ^ (k + 1)) ^ (1 : ℝ) = 1) ∧
      0 < Real.log (omegaStep 3 2) ∧ 0 < Real.log (omegaStep 5 1)) := by
  refine ⟨fun hp l₁ l₂ hlen htot hnum => fixed_total_numerator_injective_all_odd_p hp l₁ l₂ hlen htot hnum,
    fun hp ho => alpha_one_unfrozen_iff_eq_three hp ho,
    fun hp => exists_unique_twin_root_p_ge_five hp,
    fun hp hα0 hα1 hω q hq hq_lt =>
      ((holder_lq_jacobian_mismatch_dichotomy hp hα0 hα1 hω).2.2.2 q hq hq_lt).1,
    ?_, ?_⟩
  · obtain ⟨α, ⟨hα0, hα1, heq, hω⟩, _⟩ := exists_unique_twin_root_p_ge_five (p := 5) (by decide)
    have hp5 := p5_twin_explicit_jacobian_and_loss_bounds hα0 hα1 heq
    have hcl := ((archimedean_drift_and_cl_twin_identity (p := 5) (by decide) hα0 heq).2.2.2
      (1 - α) (by linarith)).mpr (by norm_num [show α + (1 - α) = 1 by ring])
    exact ⟨α, hp5.1, hp5.2.1, heq, hp5.2.2.1, hp5.2.2.2.1, hp5.2.2.2.2.2.2.2.2.1,
      hp5.2.2.2.2.2.2.2.2.2.1, Real.log_neg (omegaStep_pos (by norm_num)) hω, hcl⟩
  · have h31_neg : Real.log (omegaStep 3 1) < 0 := by
      rw [omegaStep_one]; exact Real.log_neg (by norm_num) (by norm_num)
    have h31_cl := ((archimedean_drift_and_cl_twin_identity (p := 3) (by decide) one_pos (by norm_num)).2.2.2
      1 (by norm_num)).mpr (by norm_num)
    have h32_pos : 0 < Real.log (omegaStep 3 2) := by
      apply Real.log_pos; unfold omegaStep
      rw [show gammaAlpha 2 = (4 : ℝ) / 3 by unfold gammaAlpha; norm_num,
        one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)]
      exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((4 : ℝ) / 3)) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((4 : ℝ) / 3) * (3 : ℕ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
    exact ⟨h31_neg, h31_cl, h32_pos, by rw [omegaStep_one]; exact Real.log_pos (by norm_num)⟩

end
end CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore

/- APAF Bioinformatics | KirchhoffHolderJacobianDichotomyAndP5TwinCore.lean | Approved | 2026-12-29 -/
