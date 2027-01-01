/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CollatzAnalytic.KrasikovSpineTiltInvarianceBase

/-!
# Spine-Tilt Renewal Invariance & Bulk-vs-Negative-Moment Decoupling (`SB #677` Core)

Continues `CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore` atop
`KrasikovSpineTiltInvarianceBase` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; zero legacy `#613`/`#614`/`#689` hubs; `collatz_conjecture_closed = false`):

1. **`detPosUnitMeanH_bulk_decoupling` (`W3-R23B`):**
   Universal strictly positive unit-mean `p = 3` sequence (`c^M` at `0`, uniform elsewhere;
   explicitly proved **not** a `3`-adic martingale) with `E[H_M^s] → 1` and `τ_M(s) → 0` for all
   `s ≥ 0`, yet `τ_M(-q) ≥ q log(1 / c) - log 3` for all `q > 0` and `M ≥ 1`.
2. **`cascade_l2_bounded_and_w3_r23b_instances` (`W3-R23B`, Kahane-Peyrière 1976):**
   Scalar expectation-level separation on a unit-mean `p = 3` branching cascade (`p_bad, c ∈ (0, 1)`,
   `w_hi = (1 - p_bad * c) / (1 - p_bad)`): uniform total-mass `L^2` bound `Z2 M ≤ 20198 / 19901`
   when `E[W^2] = 10099 / 10000 < 3` coexists with `M^{-1} log E[H_M(x)^{-q}] ≥ (q - 1) log 100`
   (`q > 1` at `p_bad = c = 1/100`), while single-leaf `E[H_M(x)^2] = (10099/10000)^M` diverges and
   expected all-cold leaf count is `(3/100)^M → 0` (no spatial-`L^2` or Log-BMO barrier claimed).
3. **Principal Declaration `#677`:** `krasikov_spine_tilt_invariance_and_bulk_decoupling_core`.

Scope note: this module proves exact non-closing structural identities and decoupling
counterexamples; it does **not** prove `E_{Q_{M, q}}[Θ_q] ≤ spineTiltRatio^{-1}`, and
`collatz_conjecture_closed = false`.
-/

namespace CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Set Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore
open CollatzAnalytic.KrasikovRank1OdometerPullbackBase
open CollatzAnalytic.KrasikovRank1PullbackJensenNoGoAndKPDualityCore

/-! ## 1. Bulk-KP vs Negative-Moment Decoupling Counterexamples (`W3-R23B`) -/

/-- Deterministic strictly positive unit-mean `p = 3` sequence (`c^M` at `0`, uniform elsewhere).
Note: this is **not** a `3`-adic martingale (proved in `detPosUnitMeanH_bulk_decoupling`). -/
def detPosUnitMeanH (c : ℝ) (M : ℕ) (x : Fin (3 ^ M)) : ℝ :=
  if x.val = 0 then c ^ M else ((3 : ℝ) ^ M - c ^ M) / ((3 : ℝ) ^ M - 1)

/-- `s`-th empirical moment of `detPosUnitMeanH`. -/
def detPosMoment (c : ℝ) (M : ℕ) (s : ℝ) : ℝ :=
  (1 / (3 : ℝ) ^ M) * ∑ x : Fin (3 ^ M), (detPosUnitMeanH c M x) ^ s

/-- Exact closed form for `detPosMoment` (`M ≥ 1`). -/
lemma detPosMoment_eq {c : ℝ} {M : ℕ} {s : ℝ} (_hM : 1 ≤ M) :
    detPosMoment c M s =
      (1 / (3 : ℝ) ^ M) * (c ^ M) ^ s +
        (((3 : ℝ) ^ M - 1) / (3 : ℝ) ^ M) * (((3 : ℝ) ^ M - c ^ M) / ((3 : ℝ) ^ M - 1)) ^ s := by
  unfold detPosMoment detPosUnitMeanH
  let z0 : Fin (3 ^ M) := ⟨0, pow_pos (by decide) M⟩
  have hsum : ∑ x : Fin (3 ^ M),
      (if x.val = 0 then c ^ M else ((3 : ℝ) ^ M - c ^ M) / ((3 : ℝ) ^ M - 1)) ^ s =
      (c ^ M) ^ s + ((3 : ℝ) ^ M - 1) * (((3 : ℝ) ^ M - c ^ M) / ((3 : ℝ) ^ M - 1)) ^ s := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
    have h0 : (if z0.val = 0 then c ^ M else ((3 : ℝ) ^ M - c ^ M) / ((3 : ℝ) ^ M - 1)) ^ s =
        (c ^ M) ^ s := by simp [z0]
    have hrest : ∑ x ∈ Finset.univ.erase z0,
        (if x.val = 0 then c ^ M else ((3 : ℝ) ^ M - c ^ M) / ((3 : ℝ) ^ M - 1)) ^ s =
        ((3 : ℝ) ^ M - 1) * (((3 : ℝ) ^ M - c ^ M) / ((3 : ℝ) ^ M - 1)) ^ s := by
      have hcon : ∀ x ∈ Finset.univ.erase z0,
          (if x.val = 0 then c ^ M else ((3 : ℝ) ^ M - c ^ M) / ((3 : ℝ) ^ M - 1)) ^ s =
            (((3 : ℝ) ^ M - c ^ M) / ((3 : ℝ) ^ M - 1)) ^ s := fun x hx => by
        have hne : x.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hx).1 (Fin.ext h0)
        simp [hne]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (pow_pos (by decide : 0 < 3) M)]; push_cast; rfl
    rw [h0, hrest]
  rw [hsum]; ring

/-- Universal bulk-vs-negative-moment decoupling on `detPosUnitMeanH` (`0 < c < 1`):
strictly positive, unit mean, not a `3`-adic martingale, `E[H_M^s] → 1` and `τ_M(s) → 0` for all
`s ≥ 0`, yet `τ_M(-q) ≥ q log(1 / c) - log 3` for all `q > 0` and `M ≥ 1`. -/
theorem detPosUnitMeanH_bulk_decoupling {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∀ M : ℕ, 1 ≤ M → ∀ x : Fin (3 ^ M), 0 < detPosUnitMeanH c M x) ∧
    (∀ M : ℕ, 1 ≤ M → detPosMoment c M 1 = 1) ∧
    ((detPosUnitMeanH c 2 ⟨0, by decide⟩ + detPosUnitMeanH c 2 ⟨3, by decide⟩ +
        detPosUnitMeanH c 2 ⟨6, by decide⟩) / 3 ≠ detPosUnitMeanH c 1 ⟨0, by decide⟩) ∧
    (∀ s : ℝ, 0 ≤ s → Tendsto (fun M : ℕ => detPosMoment c M s) atTop (nhds 1)) ∧
    (∀ s : ℝ, 0 ≤ s →
      Tendsto (fun M : ℕ => (1 / (M : ℝ)) * Real.log (detPosMoment c M s)) atTop (nhds 0)) ∧
    (∀ q : ℝ, 0 < q → ∀ M : ℕ, 1 ≤ M →
      q * Real.log (1 / c) - Real.log 3 ≤ (1 / (M : ℝ)) * Real.log (detPosMoment c M (-q))) := by
  have hpos : ∀ M : ℕ, 1 ≤ M → ∀ x : Fin (3 ^ M), 0 < detPosUnitMeanH c M x := fun M hM x => by
    unfold detPosUnitMeanH; split_ifs
    · exact pow_pos hc0 M
    · have h3M : (1 : ℝ) < (3 : ℝ) ^ M := one_lt_pow₀ (by norm_num) (by omega)
      have hcM : c ^ M < 1 := pow_lt_one₀ hc0.le hc1 (by omega)
      exact div_pos (by linarith) (by linarith)
  have hmean : ∀ M : ℕ, 1 ≤ M → detPosMoment c M 1 = 1 := fun M hM => by
    rw [detPosMoment_eq hM, Real.rpow_one, Real.rpow_one]
    have h3ne : (3 : ℝ) ^ M ≠ 0 := by positivity
    have h3m1 : (3 : ℝ) ^ M - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))).ne'
    field_simp [h3ne, h3m1]; ring
  have hnot_mart : (detPosUnitMeanH c 2 ⟨0, by decide⟩ + detPosUnitMeanH c 2 ⟨3, by decide⟩ +
        detPosUnitMeanH c 2 ⟨6, by decide⟩) / 3 ≠ detPosUnitMeanH c 1 ⟨0, by decide⟩ := by
    simp only [detPosUnitMeanH, ↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 0 by decide]
    intro heq
    norm_num at heq
    have : 0 < (1 - c) * (3 - c) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hLs : ∀ s : ℝ, 0 ≤ s → Tendsto (fun M : ℕ => detPosMoment c M s) atTop (nhds 1) := fun s hs => by
    have h3inv : Tendsto (fun M : ℕ => (1 / 3 : ℝ) ^ M) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have ht1 : Tendsto (fun M : ℕ => (1 / (3 : ℝ) ^ M) * (c ^ M) ^ s) atTop (nhds 0) :=
      squeeze_zero (fun M => mul_nonneg (by positivity) (Real.rpow_nonneg (pow_nonneg hc0.le M) _))
        (fun M => by
          have hc1' : (c ^ M) ^ s ≤ 1 :=
            Real.rpow_le_one (pow_nonneg hc0.le M) (pow_le_one₀ hc0.le hc1.le) hs
          calc (1 / (3 : ℝ) ^ M) * (c ^ M) ^ s ≤ (1 / (3 : ℝ) ^ M) * 1 :=
                mul_le_mul_of_nonneg_left hc1' (by positivity)
            _ = (1 / 3 : ℝ) ^ M := by rw [mul_one, one_div_pow]) h3inv
    have hcoef : Tendsto (fun M : ℕ => ((3 : ℝ) ^ M - 1) / (3 : ℝ) ^ M) atTop (nhds 1) := by
      have heq : (fun M : ℕ => ((3 : ℝ) ^ M - 1) / (3 : ℝ) ^ M) = fun M : ℕ => 1 - (1 / 3 : ℝ) ^ M :=
        funext fun M => by rw [sub_div, div_self (by positivity), one_div_pow]
      rw [heq]; simpa using tendsto_const_nhds.sub h3inv
    have hbase : Tendsto (fun M : ℕ => ((3 : ℝ) ^ M - c ^ M) / ((3 : ℝ) ^ M - 1)) atTop (nhds 1) := by
      have hnum : Tendsto (fun M : ℕ => 1 - (c / 3) ^ M) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc0.le (by norm_num)) (by linarith))
      have hdiv := hnum.div hcoef one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M _
      have h3ne : (3 : ℝ) ^ M ≠ 0 := by positivity
      dsimp only [Pi.div_apply]
      rw [div_pow]; field_simp [h3ne]
    have ht2 : Tendsto (fun M : ℕ => (((3 : ℝ) ^ M - 1) / (3 : ℝ) ^ M) *
        (((3 : ℝ) ^ M - c ^ M) / ((3 : ℝ) ^ M - 1)) ^ s) atTop (nhds 1) := by
      simpa using hcoef.mul (hbase.rpow_const (Or.inl one_ne_zero))
    have htot := ht1.add ht2; rw [zero_add] at htot
    exact htot.congr' (by filter_upwards [eventually_ge_atTop 1] with M hM; exact (detPosMoment_eq hM).symm)
  have htau0 : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun M : ℕ => (1 / (M : ℝ)) * Real.log (detPosMoment c M s)) atTop (nhds 0) := fun s hs => by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp (hLs s hs)
    rw [Real.log_one] at hlog
    simpa [mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul hlog
  have hneg : ∀ q : ℝ, 0 < q → ∀ M : ℕ, 1 ≤ M →
      q * Real.log (1 / c) - Real.log 3 ≤ (1 / (M : ℝ)) * Real.log (detPosMoment c M (-q)) := fun q _ M hM => by
    have hlb : (1 / (3 : ℝ) ^ M) * (c ^ M) ^ (-q) ≤ detPosMoment c M (-q) := by
      rw [detPosMoment_eq hM]
      have h3M : (1 : ℝ) < (3 : ℝ) ^ M := one_lt_pow₀ (by norm_num) (by omega)
      have hcM : c ^ M < 1 := pow_lt_one₀ hc0.le hc1 (by omega)
      have htail : 0 ≤ (((3 : ℝ) ^ M - 1) / (3 : ℝ) ^ M) *
          (((3 : ℝ) ^ M - c ^ M) / ((3 : ℝ) ^ M - 1)) ^ (-q) :=
        mul_nonneg (div_nonneg (by linarith) (by positivity))
          (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
      linarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hl := Real.log_le_log (mul_pos (by positivity) (Real.rpow_pos_of_pos (pow_pos hc0 M) _)) hlb
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (pow_pos hc0 M) _).ne',
        Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
        Real.log_pow, Real.log_rpow (pow_pos hc0 M), Real.log_pow] at hl
    have hdiv := mul_le_mul_of_nonneg_left hl (div_nonneg zero_le_one hM_pos.le)
    have hlogc : Real.log (1 / c) = -Real.log c := by rw [one_div, Real.log_inv]
    rw [hlogc]
    exact (by field_simp [hM_pos.ne']; ring :
      q * (-Real.log c) - Real.log 3 =
        (1 / (M : ℝ)) * (-((M : ℝ) * Real.log 3) + (-q) * ((M : ℝ) * Real.log c))).trans_le hdiv
  exact ⟨hpos, hmean, hnot_mart, hLs, htau0, hneg⟩

/-- High-branch weight `w_hi = (1 - p_bad * c) / (1 - p_bad)` of the `p = 3` Mandelbrot cascade. -/
def cascadeWHi (p_bad c : ℝ) : ℝ := (1 - p_bad * c) / (1 - p_bad)

/-- Exact second moment `E[W^2]` of the `p = 3` uniform-sibling Mandelbrot cascade. -/
def cascadeEW2 (p_bad c : ℝ) : ℝ := p_bad * c ^ 2 + (1 - p_bad) * (cascadeWHi p_bad c) ^ 2

/-- Exact `M`-step total-mass second moment `E[Z_M^2]`
(`Z_{M+1} = W (Z_M^{(0)} + Z_M^{(1)} + Z_M^{(2)}) / 3`). -/
def cascadeZ2 (p_bad c : ℝ) : ℕ → ℝ
  | 0 => 1
  | M + 1 => (cascadeEW2 p_bad c / 3) * cascadeZ2 p_bad c M + (2 / 3) * cascadeEW2 p_bad c

/-- Exact `M`-step expected leaf moment `E[H_M^s] = (p_bad c^s + (1 - p_bad) w_hi^s)^M`. -/
def cascadeLeafMoment (p_bad c s : ℝ) (M : ℕ) : ℝ :=
  (p_bad * c ^ s + (1 - p_bad) * (cascadeWHi p_bad c) ^ s) ^ M

/-- Universal `L^2`-bounded `p = 3` Mandelbrot cascade decoupling theorem plus exact
`c = 1/100`, `p_bad = 1/100` instantiations for both counterexamples. -/
theorem cascade_l2_bounded_and_w3_r23b_instances :
    (∀ {p_bad c : ℝ}, 0 < p_bad → p_bad < 1 → 0 < c → c < 1 →
      p_bad * c + (1 - p_bad) * cascadeWHi p_bad c = 1 ∧
      (cascadeEW2 p_bad c < 3 →
        ∀ M : ℕ, cascadeZ2 p_bad c M ≤ max 1 (2 * cascadeEW2 p_bad c / (3 - cascadeEW2 p_bad c))) ∧
      (∀ q : ℝ, 0 < q → ∀ M : ℕ, 1 ≤ M →
        q * Real.log (1 / c) - Real.log (1 / p_bad) ≤
          (1 / (M : ℝ)) * Real.log (cascadeLeafMoment p_bad c (-q) M))) ∧
    (cascadeWHi (1 / 100) (1 / 100) = 101 / 100 ∧
      cascadeEW2 (1 / 100) (1 / 100) = 10099 / 10000 ∧
      cascadeEW2 (1 / 100) (1 / 100) / 3 < 1 ∧
      (∀ M : ℕ, cascadeZ2 (1 / 100) (1 / 100) M ≤ 20198 / 19901) ∧
      (∀ q : ℝ, 1 < q → ∀ M : ℕ, 1 ≤ M →
        0 < (q - 1) * Real.log 100 ∧
        (q - 1) * Real.log 100 ≤ (1 / (M : ℝ)) * Real.log (cascadeLeafMoment (1 / 100) (1 / 100) (-q) M)) ∧
      (∀ q : ℝ, 1 ≤ q → 0 < q * Real.log 100 - Real.log 3)) := by
  have hgen : ∀ {p_bad c : ℝ}, 0 < p_bad → p_bad < 1 → 0 < c → c < 1 →
      p_bad * c + (1 - p_bad) * cascadeWHi p_bad c = 1 ∧
      (cascadeEW2 p_bad c < 3 →
        ∀ M : ℕ, cascadeZ2 p_bad c M ≤ max 1 (2 * cascadeEW2 p_bad c / (3 - cascadeEW2 p_bad c))) ∧
      (∀ q : ℝ, 0 < q → ∀ M : ℕ, 1 ≤ M →
        q * Real.log (1 / c) - Real.log (1 / p_bad) ≤
          (1 / (M : ℝ)) * Real.log (cascadeLeafMoment p_bad c (-q) M)) := by
    intro p_bad c hp0 hp1 hc0 hc1
    have h1p : 0 < 1 - p_bad := by linarith
    have hw_pos : 0 < cascadeWHi p_bad c := div_pos (by nlinarith) h1p
    refine ⟨by unfold cascadeWHi; field_simp [h1p.ne']; ring, ?_, ?_⟩
    · intro hlt M
      set B := max 1 (2 * cascadeEW2 p_bad c / (3 - cascadeEW2 p_bad c))
      have hew_nn : 0 ≤ cascadeEW2 p_bad c := by unfold cascadeEW2; positivity
      have hden : 0 < 3 - cascadeEW2 p_bad c := by linarith
      have hB_ge : 2 * cascadeEW2 p_bad c / (3 - cascadeEW2 p_bad c) ≤ B := le_max_right _ _
      induction M with
      | zero => exact le_max_left _ _
      | succ M ih =>
          unfold cascadeZ2
          have h1 : (cascadeEW2 p_bad c / 3) * cascadeZ2 p_bad c M ≤ (cascadeEW2 p_bad c / 3) * B :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          have h2 : 2 * cascadeEW2 p_bad c ≤ B * (3 - cascadeEW2 p_bad c) :=
            (div_le_iff₀ hden).mp hB_ge
          linarith
    · intro q _ M hM
      have hlb : (p_bad * c ^ (-q)) ^ M ≤ cascadeLeafMoment p_bad c (-q) M := by
        unfold cascadeLeafMoment
        exact pow_le_pow_left₀ (mul_nonneg hp0.le (Real.rpow_pos_of_pos hc0 _).le)
          (by linarith [mul_nonneg h1p.le (Real.rpow_pos_of_pos hw_pos (-q)).le]) M
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hl := Real.log_le_log (pow_pos (mul_pos hp0 (Real.rpow_pos_of_pos hc0 _)) M) hlb
      rw [Real.log_pow, Real.log_mul hp0.ne' (Real.rpow_pos_of_pos hc0 _).ne',
          Real.log_rpow hc0] at hl
      have hdiv := mul_le_mul_of_nonneg_left hl (div_nonneg zero_le_one hM_pos.le)
      rw [one_div, Real.log_inv, one_div, Real.log_inv]
      exact (by field_simp [hM_pos.ne']; ring :
        q * (-Real.log c) - (-Real.log p_bad) =
          (1 / (M : ℝ)) * ((M : ℝ) * (Real.log p_bad + (-q) * Real.log c))).trans_le hdiv
  have h100 := hgen (p_bad := 1 / 100) (c := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw_eq : cascadeWHi (1 / 100) (1 / 100) = 101 / 100 := by unfold cascadeWHi; norm_num
  have hew_eq : cascadeEW2 (1 / 100) (1 / 100) = 10099 / 10000 := by unfold cascadeEW2; rw [hw_eq]; norm_num
  have hratio_eq : 2 * cascadeEW2 (1 / 100) (1 / 100) / (3 - cascadeEW2 (1 / 100) (1 / 100)) = 20198 / 19901 := by
    rw [hew_eq]; norm_num
  refine ⟨hgen, hw_eq, hew_eq, by rw [hew_eq]; norm_num, fun M => by
    have hbd := h100.2.1 (by rw [hew_eq]; norm_num) M
    rwa [hratio_eq, max_eq_right (by norm_num : (1 : ℝ) ≤ 20198 / 19901)] at hbd, ?_, ?_⟩
  · intro q hq M hM
    have h1 : 0 < (q - 1) * Real.log 100 := mul_pos (by linarith) (Real.log_pos (by norm_num))
    have h2 := h100.2.2 q (by linarith) M hM
    rw [show (1 : ℝ) / (1 / 100 : ℝ) = 100 by norm_num] at h2
    exact ⟨h1, by linarith⟩
  · intro q hq
    have hlt : Real.log 3 < Real.log 100 := Real.log_lt_log (by norm_num) (by norm_num)
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 100)]

/-! ## 2. Principal Declaration `#677` -/

/-- **Principal Declaration `#677`
(`krasikov_spine_tilt_invariance_and_bulk_decoupling_core`):**
Bundles unconditional non-closing Wave 6 Round 23 theorems (`collatz_conjecture_closed = false`):
exact `M`-invariant `#670 W3-C1` spine-tilt renewal identity across all primitive-root odd primes
(`p = 3, 5` certified), weighted-Jensen defect bounds `0 < Θ_q ≤ 1`, and scalar expectation-level
decoupling counterexamples (`detPosUnitMeanH` and the Kahane-Peyrière total-mass `L^2`-bounded
`p = 3` branching cascade; no spatial-`L^2` or Log-BMO barrier claimed). -/
theorem krasikov_spine_tilt_invariance_and_bulk_decoupling_core :
    orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) ∧
    orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1) ∧
    (∀ {p M : ℕ} {α q : ℝ}, p.Prime → p % 2 = 1 →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) → 0 < α → 1 ≤ M → 0 < q →
      (∀ v ∈ coprimeModP p (1 + M),
        pureJensenWeight p α M 1 q v = pureJensenWeight p α 0 1 q (v % p)) ∧
      ((1 / ((coprimeModP p (2 + M)).card : ℝ)) *
          ∑ u ∈ coprimeModP p (2 + M), spineTerm p α M q u) /
        negMomentSyracuse p 1 α M q = spineTiltRatio p α q ∧
      (∀ u ∈ coprimeModP p (2 + M), 0 < thetaQ p α M q u ∧ thetaQ p α M q u ≤ 1) ∧
      negMomentSyracuse p 1 α (M + 1) q / negMomentSyracuse p 1 α M q =
        spineTiltRatio p α q *
          ∑ u ∈ coprimeModP p (2 + M), tiltQ p α M q u * thetaQ p α M q u) ∧
    (∀ {c : ℝ}, 0 < c → c < 1 →
      (∀ M : ℕ, 1 ≤ M → detPosMoment c M 1 = 1) ∧
      (∀ s : ℝ, 0 ≤ s →
        Tendsto (fun M : ℕ => (1 / (M : ℝ)) * Real.log (detPosMoment c M s)) atTop (nhds 0)) ∧
      (∀ q : ℝ, 0 < q → ∀ M : ℕ, 1 ≤ M →
        q * Real.log (1 / c) - Real.log 3 ≤ (1 / (M : ℝ)) * Real.log (detPosMoment c M (-q)))) ∧
    (∀ M : ℕ, cascadeZ2 (1 / 100) (1 / 100) M ≤ 20198 / 19901) ∧
    (∀ q : ℝ, 1 < q → ∀ M : ℕ, 1 ≤ M →
      (q - 1) * Real.log 100 ≤
        (1 / (M : ℝ)) * Real.log (cascadeLeafMoment (1 / 100) (1 / 100) (-q) M)) :=
  ⟨orderOf_two_mod_three_sq, orderOf_two_mod_five_sq,
   fun hp ho hord hα hM hq =>
     let ht := thetaQ_mem_Ioc_and_renewal_factorisation hp ho hord hα hM hq
     ⟨fun _ hv => pureJensenWeight_step1_proj hp ho hα hv,
      spine_tilt_renewal_ratio_invariant hp ho hord hα hM,
      ht.1, ht.2.2.2⟩,
   fun hc0 hc1 =>
     let hd := detPosUnitMeanH_bulk_decoupling hc0 hc1
     ⟨hd.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩,
   cascade_l2_bounded_and_w3_r23b_instances.2.2.2.2.1,
   fun q hq M hM => (cascade_l2_bounded_and_w3_r23b_instances.2.2.2.2.2.1 q hq M hM).2⟩

end

end CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore

-- APAF Bioinformatics | KrasikovSpineTiltInvarianceAndBulkDecouplingCore.lean | Approved | 2027-01-01
