/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCTrajectoryTubeAndTerrasBase

/-!
# Dyadic Odd Shells, `L^r` Band Lemma, & Stopping-Time Definitions (`PT #316` Shells)

Reusable combinatorial, analytic, and stopping-time primitives shared across
`OddCStopTimeDropLD`, `OddCStopTimeEscapeLD`, `OddCStopTimeDropConcentration`, and
`OddCStopTimeConcentrationAndEscapeCore`:

1. `dyadicOddShell M` and cardinality / `log_2` bracket lemmas.
2. Pure `Finset` `L^r` band lemma `lr_moment_le_of_exp_band`.
3. Shifted finite-`N` Everett-Terras upper- and lower-tail helpers
   (`terras_everett_valsum_upper_tail_shift`, `terras_everett_valsum_lower_tail_shift2`).
4. Stopping-time definitions `tauDropC` and `tauEscP` with exact threshold lemmas,
   `tau_div_log2_sub_div_M_le`, and `density_one_of_oddShell_exp_tail`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCStopTimeShellAndStoppingDefs

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
open PostTaoBridge.OddCUniversalPAndLogDensityBase
open PostTaoBridge.OddCKorecOptimalScalingBase
open PostTaoBridge.OddCTrajectoryTubeAndTerrasBase

/-! ## 1. Dyadic Odd Shells & Pure `Finset` `L^r` Band Lemma -/

/-- The `M`-th dyadic odd shell `{x ∈ [2^M, 2^{M+1}) : x % 2 = 1}` of cardinality `2^{M-1}`. -/
def dyadicOddShell (M : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter (fun x => x % 2 = 1)

lemma dyadicOddShell_card {M : ℕ} (hM : 1 ≤ M) :
    (dyadicOddShell M).card = 2 ^ (M - 1) := by
  have h1 : 2 ^ M = 2 * 2 ^ (M - 1) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
  have h2 : 2 ^ (M + 1) = 2 * (2 * 2 ^ (M - 1)) := by rw [pow_succ', h1]
  rw [← Finset.card_range (2 ^ (M - 1))]
  refine Finset.card_bij (fun x _ => (x - 2 ^ M) / 2) ?_ ?_ ?_
  · intro x hx
    simp only [dyadicOddShell, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx ⊢
    omega
  · intro x1 h1' x2 h2' heq
    simp only [dyadicOddShell, Finset.mem_filter, Finset.mem_Ico] at h1' h2'
    omega
  · intro j hj
    simp only [dyadicOddShell, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hj ⊢
    exact ⟨2 ^ M + 2 * j + 1, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩

lemma dyadicOddShell_nonempty {M : ℕ} (hM : 1 ≤ M) : (dyadicOddShell M).Nonempty :=
  Finset.card_pos.mp (by rw [dyadicOddShell_card hM]; positivity)

lemma dyadicOddShell_log2_bounds {M x : ℕ} (hx : x ∈ dyadicOddShell M) :
    Nat.log 2 x = M ∧ (M : ℝ) ≤ Real.logb 2 (x : ℝ) ∧ Real.logb 2 (x : ℝ) < (M : ℝ) + 1 := by
  have hmem := Finset.mem_filter.mp hx
  have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hmem.1
  have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow M 2 (by decide)) hlo
  have hlog : Nat.log 2 x = M :=
    Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨hlo, hhi⟩
  have hb := log2_nat_bounds hx1
  rw [hlog] at hb
  exact ⟨hlog, by simpa [Real.logb] using hb.1, by simpa [Real.logb] using hb.2⟩

/-- Pure `Finset` `L^r` moment bound from a uniform range cap `B` and an exponential bad band. -/
theorem lr_moment_le_of_exp_band {α : Type*} (S : Finset α) (f : α → ℝ)
    {c η B r pbad : ℝ} (hS : S.Nonempty) (hη : 0 ≤ η) (hB : 0 ≤ B) (hr : 0 < r)
    (hbd : ∀ x ∈ S, |f x - c| ≤ B)
    (hbad : ((S.filter (fun x => η < |f x - c|)).card : ℝ) ≤ (S.card : ℝ) * pbad) :
    (∑ x ∈ S, |f x - c| ^ r) / (S.card : ℝ) ≤ η ^ r + B ^ r * pbad := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  let Sgood := S.filter (fun x => ¬ (η < |f x - c|))
  let Sbad := S.filter (fun x => η < |f x - c|)
  have hsplit : ∑ x ∈ S, |f x - c| ^ r =
      (∑ x ∈ Sgood, |f x - c| ^ r) + (∑ x ∈ Sbad, |f x - c| ^ r) := by
    have := Finset.sum_filter_add_sum_filter_not (s := S) (p := fun x => η < |f x - c|)
      (f := fun x => |f x - c| ^ r)
    linarith
  have hgood_le : ∑ x ∈ Sgood, |f x - c| ^ r ≤ (S.card : ℝ) * η ^ r := by
    calc ∑ x ∈ Sgood, |f x - c| ^ r
        ≤ ∑ _x ∈ Sgood, η ^ r := Finset.sum_le_sum fun x hx =>
            Real.rpow_le_rpow (abs_nonneg _) (not_lt.mp (Finset.mem_filter.mp hx).2) hr.le
      _ = (Sgood.card : ℝ) * η ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * η ^ r :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le S _) (by positivity)
  have hbad_le : ∑ x ∈ Sbad, |f x - c| ^ r ≤ (S.card : ℝ) * (B ^ r * pbad) := by
    calc ∑ x ∈ Sbad, |f x - c| ^ r
        ≤ ∑ _x ∈ Sbad, B ^ r := Finset.sum_le_sum fun x hx =>
            Real.rpow_le_rpow (abs_nonneg _) (hbd x (Finset.mem_filter.mp hx).1) hr.le
      _ = (Sbad.card : ℝ) * B ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((S.card : ℝ) * pbad) * B ^ r := mul_le_mul_of_nonneg_right hbad (by positivity)
      _ = (S.card : ℝ) * (B ^ r * pbad) := by ring
  rw [div_le_iff₀ hcard_pos]
  linarith

/-! ## 2. Shifted Finite-`N` Everett-Terras Tail Helpers -/

/-- Shifted prefactor-bounded finite-`N` upper-tail Everett-Terras bound for `S_0 ≥ t * a - d`
(`a > 2`, `d ≥ 0`). -/
lemma terras_everett_valsum_upper_tail_shift {p c t S0 N : ℕ} {a d : ℝ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (ht : 1 ≤ t) (ha2 : 2 < a) (hd0 : 0 ≤ d)
    (hS0_ge_t : t ≤ S0) (hS0_lb : (t : ℝ) * a - d ≤ (S0 : ℝ)) (hpow : 2 ^ S0 ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ S0 ≤ syrValSumP p c x t)).card : ℝ) ≤
      (N : ℝ) * (2 : ℝ) ^ (d + 1) * Real.exp (-kappaEverett a * (t : ℝ)) := by
  have htail := finite_N_prefix_stopping_upper_tail p c t S0 N hp hc ht hS0_ge_t hpow
  set s : ℝ := 1 / (a - 1)
  have hs0 : 0 < s := div_pos one_pos (by linarith)
  have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_one (by linarith)]; linarith
  have hb := div_le_div_of_nonneg_right (binomial_lower_chernoff (S0 - 1) t hs0 hs1)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (S0 - 1))
  have hbase_eq : (1 + s) / 2 = a / (2 * (a - 1)) := by
    dsimp [s]; field_simp [show a - 1 ≠ 0 by linarith]; ring
  have hbase_gt_half : (1 : ℝ) / 2 < (1 + s) / 2 := by linarith
  have hbase_pos : 0 < (1 + s) / 2 := by linarith
  have hbase_lt1 : (1 + s) / 2 < 1 := by rw [hbase_eq, div_lt_one (by linarith)]; linarith
  have hS0_m : a * (t : ℝ) - (d + 1) ≤ ((S0 - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ S0), Nat.cast_one]; linarith
  have hpref : s * ((1 + s) / 2) ^ (-(d + 1)) ≤ (2 : ℝ) ^ (d + 1) := by
    have h1 : ((1 + s) / 2) ^ (-(d + 1)) ≤ ((1 : ℝ) / 2) ^ (-(d + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hbase_gt_half.le (by linarith)
    have h2 : ((1 : ℝ) / 2) ^ (-(d + 1)) = (2 : ℝ) ^ (d + 1) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    nlinarith [hs1, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (d + 1)]
  have hkap_eq : ((1 + s) / 2) ^ (a * (t : ℝ)) * s ^ (-(t : ℝ)) =
      Real.exp (-kappaEverett a * (t : ℝ)) := by
    rw [hbase_eq, Real.rpow_def_of_pos (div_pos (by linarith) (by linarith : 0 < 2 * (a - 1))),
      Real.rpow_def_of_pos hs0, ← Real.exp_add]
    congr 1
    rw [show a / (2 * (a - 1)) = (a / 2) / (a - 1) by rw [div_div],
      Real.log_div (by positivity) (by linarith),
      show Real.log s = -Real.log (a - 1) by dsimp [s]; rw [one_div, Real.log_inv]]
    unfold kappaEverett; ring
  have hch : (∑ j ∈ Finset.range t, (Nat.choose (S0 - 1) j : ℝ)) / (2 : ℝ) ^ (S0 - 1) ≤
      (2 : ℝ) ^ (d + 1) * Real.exp (-kappaEverett a * (t : ℝ)) := by
    have h1 : (1 + s) ^ (S0 - 1) * s / s ^ t / (2 : ℝ) ^ (S0 - 1) =
        s * ((1 + s) / 2) ^ (S0 - 1) * s ^ (-(t : ℝ)) := by
      rw [Real.rpow_neg hs0.le, Real.rpow_natCast, div_div, mul_comm (s ^ t), ← div_div,
        mul_div_right_comm, ← div_pow, div_eq_mul_inv]; ring
    rw [h1] at hb
    have hpow_le : ((1 + s) / 2) ^ (S0 - 1) ≤
        ((1 + s) / 2) ^ (-(d + 1)) * ((1 + s) / 2) ^ (a * (t : ℝ)) := by
      rw [← Real.rpow_natCast ((1 + s) / 2), ← Real.rpow_add hbase_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_lt1.le (by linarith)
    calc _ ≤ s * (((1 + s) / 2) ^ (-(d + 1)) * ((1 + s) / 2) ^ (a * (t : ℝ))) * s ^ (-(t : ℝ)) :=
            le_trans hb (by gcongr)
      _ = (s * ((1 + s) / 2) ^ (-(d + 1))) * (((1 + s) / 2) ^ (a * (t : ℝ)) * s ^ (-(t : ℝ))) := by
            ring
      _ ≤ (2 : ℝ) ^ (d + 1) * Real.exp (-kappaEverett a * (t : ℝ)) := by
            rw [hkap_eq]; exact mul_le_mul hpref le_rfl (Real.exp_pos _).le (by positivity)
  rw [mul_div_assoc] at htail
  have := le_trans htail (mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _))
  linarith

/-- Shifted finite-`N` lower-tail Everett-Terras bound for `S_0 = ⌊t * a⌋ + 3` (`3/2 < a < 2`),
with constant prefactor `4`. -/
lemma terras_everett_valsum_lower_tail_shift2 {p c t N : ℕ} {a : ℝ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (ht : 1 ≤ t) (ha_lo : (3 : ℝ) / 2 < a) (ha_hi : a < 2)
    (hpow : 2 ^ (Nat.floor ((t : ℝ) * a) + 3) ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
        syrValSumP p c x t < Nat.floor ((t : ℝ) * a) + 3)).card : ℝ) ≤
      4 * (N : ℝ) * Real.exp (-kappaEverett a * (t : ℝ)) := by
  set S0 := Nat.floor ((t : ℝ) * a) + 3
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hS0_ge : t ≤ S0 := by
    have : t ≤ Nat.floor ((t : ℝ) * a) := Nat.le_floor (by nlinarith)
    omega
  have htail := finite_N_prefix_stopping_lower_tail p c t S0 N hp hc ht hS0_ge hpow
  set u : ℝ := 1 / (a - 1)
  have hu1 : 1 ≤ u := by dsimp [u]; rw [le_div_iff₀ (by linarith)]; linarith
  have hu2 : u < 2 := by dsimp [u]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hb := div_le_div_of_nonneg_right (binomial_upper_chernoff (S0 - 1) t hu1)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (S0 - 1))
  rw [show S0 - 1 + 1 = S0 by omega] at hb
  have hS0_ub : ((S0 - 1 : ℕ) : ℝ) ≤ a * (t : ℝ) + 2 := by
    have : S0 - 1 = Nat.floor ((t : ℝ) * a) + 2 := by omega
    rw [this]; push_cast
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (t : ℝ) * a)]
  have hkap_eq : ((1 + u) / 2) ^ (a * (t : ℝ)) * u ^ (-(t : ℝ)) =
      Real.exp (-kappaEverett a * (t : ℝ)) := by
    have h1u : (1 + u) / 2 = a / (2 * (a - 1)) := by
      dsimp [u]; field_simp [show a - 1 ≠ 0 by linarith]; ring
    rw [h1u, Real.rpow_def_of_pos (div_pos (by linarith) (by linarith : 0 < 2 * (a - 1))),
      Real.rpow_def_of_pos (by linarith : 0 < u), ← Real.exp_add]
    congr 1
    rw [show a / (2 * (a - 1)) = (a / 2) / (a - 1) by rw [div_div],
      Real.log_div (by positivity) (by linarith),
      show Real.log u = -Real.log (a - 1) by dsimp [u]; rw [one_div, Real.log_inv]]
    unfold kappaEverett; ring
  have hch : (∑ j ∈ Finset.Ico t S0, (Nat.choose (S0 - 1) j : ℝ)) / (2 : ℝ) ^ (S0 - 1) ≤
      4 * Real.exp (-kappaEverett a * (t : ℝ)) := by
    have h1 : (1 + u) ^ (S0 - 1) / u ^ t / (2 : ℝ) ^ (S0 - 1) =
        ((1 + u) / 2) ^ (S0 - 1) * u ^ (-(t : ℝ)) := by
      rw [Real.rpow_neg (by linarith : 0 ≤ u), Real.rpow_natCast, div_div,
        mul_comm (u ^ t), ← div_div, ← div_pow, div_eq_mul_inv]
    rw [h1] at hb
    have hpow_le : ((1 + u) / 2) ^ (S0 - 1) ≤
        ((1 + u) / 2) ^ (2 : ℝ) * ((1 + u) / 2) ^ (a * (t : ℝ)) := by
      rw [← Real.rpow_natCast ((1 + u) / 2), ← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hsq : ((1 + u) / 2) ^ (2 : ℝ) ≤ 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
    calc _ ≤ (((1 + u) / 2) ^ (2 : ℝ) * ((1 + u) / 2) ^ (a * (t : ℝ))) * u ^ (-(t : ℝ)) :=
            le_trans hb (mul_le_mul_of_nonneg_right hpow_le
              (Real.rpow_nonneg (by linarith : 0 ≤ u) _))
      _ = ((1 + u) / 2) ^ (2 : ℝ) * (((1 + u) / 2) ^ (a * (t : ℝ)) * u ^ (-(t : ℝ))) := by ring
      _ ≤ 4 * Real.exp (-kappaEverett a * (t : ℝ)) := by
            rw [hkap_eq]; exact mul_le_mul hsq le_rfl (Real.exp_pos _).le (by norm_num)
  rw [mul_div_assoc] at htail
  have := le_trans htail (mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _))
  linarith

/-! ## 3. Stopping-Time Definitions & Exponential-Tail Density Transfer -/

/-- First `δ`-drop stopping time for `3x + c`, capped at `Nat.log 2 x / 2 + 1`. -/
noncomputable def tauDropC (c : ℕ) (δ : ℝ) (x : ℕ) : ℕ :=
  if h : ∃ t : ℕ, 1 ≤ t ∧ t ≤ Nat.log 2 x / 2 + 1 ∧
      ((syrOddStepP 3 c)^[t] x : ℝ) < (x : ℝ) ^ (1 - δ)
  then Nat.find h
  else Nat.log 2 x / 2 + 1

/-- First `δ`-escape stopping time for `px + c` (`p ≥ 5`), capped at `Nat.log 2 x / 2 + 1`. -/
noncomputable def tauEscP (p c : ℕ) (δ : ℝ) (x : ℕ) : ℕ :=
  if h : ∃ t : ℕ, 1 ≤ t ∧ t ≤ Nat.log 2 x / 2 + 1 ∧
      (x : ℝ) ^ (1 + δ) < ((syrOddStepP p c)^[t] x : ℝ)
  then Nat.find h
  else Nat.log 2 x / 2 + 1

lemma tauDropC_le_cap (c : ℕ) (δ : ℝ) (x : ℕ) : tauDropC c δ x ≤ Nat.log 2 x / 2 + 1 := by
  unfold tauDropC; split_ifs with h
  · exact (Nat.find_spec h).2.1
  · exact le_rfl

lemma tauEscP_le_cap (p c : ℕ) (δ : ℝ) (x : ℕ) : tauEscP p c δ x ≤ Nat.log 2 x / 2 + 1 := by
  unfold tauEscP; split_ifs with h
  · exact (Nat.find_spec h).2.1
  · exact le_rfl

lemma tauDropC_le_imp_exists {c x t : ℕ} {δ : ℝ} (ht : t < Nat.log 2 x / 2 + 1)
    (hle : tauDropC c δ x ≤ t) :
    ∃ j ∈ Finset.Icc 1 t, ((syrOddStepP 3 c)^[j] x : ℝ) < (x : ℝ) ^ (1 - δ) := by
  unfold tauDropC at hle; split_ifs at hle with h
  · have hs := Nat.find_spec h
    exact ⟨Nat.find h, Finset.mem_Icc.mpr ⟨hs.1, hle⟩, hs.2.2⟩
  · omega

lemma lt_tauDropC_imp_ge {c x t : ℕ} {δ : ℝ} (ht : 1 ≤ t) (hcap : t ≤ Nat.log 2 x / 2 + 1)
    (hlt : t < tauDropC c δ x) :
    (x : ℝ) ^ (1 - δ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ) := by
  by_contra hlt'; push Not at hlt'
  have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ Nat.log 2 x / 2 + 1 ∧
      ((syrOddStepP 3 c)^[j] x : ℝ) < (x : ℝ) ^ (1 - δ) := ⟨t, ht, hcap, hlt'⟩
  have hdef : tauDropC c δ x = Nat.find hex := by unfold tauDropC; simp [hex]
  have hle : Nat.find hex ≤ t := Nat.find_min' hex ⟨ht, hcap, hlt'⟩
  omega

lemma tauEscP_le_imp_exists {p c x t : ℕ} {δ : ℝ} (ht : t < Nat.log 2 x / 2 + 1)
    (hle : tauEscP p c δ x ≤ t) :
    ∃ j ∈ Finset.Icc 1 t, (x : ℝ) ^ (1 + δ) < ((syrOddStepP p c)^[j] x : ℝ) := by
  unfold tauEscP at hle; split_ifs at hle with h
  · have hs := Nat.find_spec h
    exact ⟨Nat.find h, Finset.mem_Icc.mpr ⟨hs.1, hle⟩, hs.2.2⟩
  · omega

lemma lt_tauEscP_imp_le {p c x t : ℕ} {δ : ℝ} (ht : 1 ≤ t) (hcap : t ≤ Nat.log 2 x / 2 + 1)
    (hlt : t < tauEscP p c δ x) :
    ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ) ^ (1 + δ) := by
  by_contra hgt'; push Not at hgt'
  have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ Nat.log 2 x / 2 + 1 ∧
      (x : ℝ) ^ (1 + δ) < ((syrOddStepP p c)^[j] x : ℝ) := ⟨t, ht, hcap, hgt'⟩
  have hdef : tauEscP p c δ x = Nat.find hex := by unfold tauEscP; simp [hex]
  have hle : Nat.find hex ≤ t := Nat.find_min' hex ⟨ht, hcap, hgt'⟩
  omega

/-- Triangle inequality relating `τ / log_2 x` and `τ / M` on `dyadicOddShell M`. -/
lemma tau_div_log2_sub_div_M_le {M x τ : ℕ} (hM : 1 ≤ M) (hx : x ∈ dyadicOddShell M)
    (hτ : τ ≤ M) :
    |(τ : ℝ) / Real.logb 2 (x : ℝ) - (τ : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
  obtain ⟨_, hlb, hub⟩ := dyadicOddShell_log2_bounds hx
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hl_pos : 0 < Real.logb 2 (x : ℝ) := lt_of_lt_of_le hM_pos hlb
  have hdiff : (τ : ℝ) / Real.logb 2 (x : ℝ) - (τ : ℝ) / (M : ℝ) =
      -((τ : ℝ) * (Real.logb 2 (x : ℝ) - (M : ℝ)) / (Real.logb 2 (x : ℝ) * (M : ℝ))) := by
    field_simp [hl_pos.ne', hM_pos.ne']; ring
  rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg
    (mul_nonneg (Nat.cast_nonneg τ) (by linarith)) (mul_pos hl_pos hM_pos).le)]
  have hτ_le : (τ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hτ
  have hnum : (τ : ℝ) * (Real.logb 2 (x : ℝ) - (M : ℝ)) ≤ (M : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) τ]
  have hden : (M : ℝ) * (M : ℝ) ≤ Real.logb 2 (x : ℝ) * (M : ℝ) :=
    mul_le_mul_of_nonneg_right hlb hM_pos.le
  calc (τ : ℝ) * (Real.logb 2 (x : ℝ) - (M : ℝ)) / (Real.logb 2 (x : ℝ) * (M : ℝ))
      ≤ (M : ℝ) / ((M : ℝ) * (M : ℝ)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 1 / (M : ℝ) := by field_simp [hM_pos.ne']

/-- Uniform exponential dyadic-shell decay transfer from odd-shell counts to `logDensityAt`,
convergent reciprocal sum, and all-`σ ∈ [0, 1)` Dirichlet density-`1`. -/
lemma density_one_of_oddShell_exp_tail {E : Set ℕ} {C c_exp : ℝ} {M0 : ℕ}
    (hC : 0 ≤ C) (hc : 0 < c_exp)
    (hodd_bound : ∀ M : ℕ, M0 ≤ M →
      (((dyadicOddShell M).filter (fun x => x ∈ Eᶜ)).card : ℝ) ≤
        ((dyadicOddShell M).card : ℝ) * (C * (M + 2 : ℝ) * Real.exp (-c_exp * (M : ℝ))))
    (heven_in : ∀ x : ℕ, x % 2 = 0 → x ∈ E) :
    ∃ C_harm > 0,
      Summable (fun x : ℕ => if x ∈ Eᶜ then (x : ℝ)⁻¹ else 0) ∧
      (∀ N : ℕ, 2 ≤ N → logDensityAt Eᶜ N ≤ C_harm / Real.log ((N + 1 : ℕ) : ℝ)) ∧
      (∀ σ : ℝ, 0 ≤ σ → σ < 1 → Tendsto (fun N : ℕ => dirichletDensityAt E σ N) atTop (nhds 1)) := by
  set δ := min (1 / 2) (c_exp / (4 * Real.log 2))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hc (by positivity))
  have hδ1 : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have h2d : c_exp / 2 ≥ δ * Real.log 2 := by
    have h := min_le_right (1 / 2) (c_exp / (4 * Real.log 2))
    have : δ * Real.log 2 ≤ c_exp / 4 := by
      have := mul_le_mul_of_nonneg_right h hl2.le
      have heq : c_exp / (4 * Real.log 2) * Real.log 2 = c_exp / 4 := by field_simp [hl2.ne']
      linarith
    linarith
  set C0 : ℝ := max ((2 : ℝ) ^ (M0 : ℝ)) (C * (2 + 2 / c_exp))
  have hshell : ∀ M : ℕ,
      dyadicShellDensity Eᶜ M ≤ (C0 + 0 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * δ) := fun M => by
    rw [zero_mul, add_zero]
    by_cases hM : M0 ≤ M
    · by_cases hM1 : 1 ≤ M
      · have hsub : dyadicShell Eᶜ M ⊆ (dyadicOddShell M).filter (fun x => x ∈ Eᶜ) := fun x hx => by
          have h := by simpa [dyadicShell] using hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr h.1, ?_⟩, h.2⟩
          by_contra hne
          exact h.2 (heven_in x (by omega))
        have hcard_le : ((dyadicOddShell M).card : ℝ) ≤ (2 : ℝ) ^ M := by
          rw [dyadicOddShell_card hM1]
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : M - 1 ≤ M)
        have hdens : dyadicShellDensity Eᶜ M ≤
            C * ((M : ℝ) + 2) * Real.exp (-c_exp * (M : ℝ)) := by
          unfold dyadicShellDensity
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
          calc ((dyadicShell Eᶜ M).card : ℝ)
              ≤ (((dyadicOddShell M).filter (fun x => x ∈ Eᶜ)).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hsub
            _ ≤ ((dyadicOddShell M).card : ℝ) * (C * (M + 2 : ℝ) * Real.exp (-c_exp * (M : ℝ))) :=
                  hodd_bound M hM
            _ ≤ (2 : ℝ) ^ M * (C * (M + 2 : ℝ) * Real.exp (-c_exp * (M : ℝ))) :=
                  mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = C * ((M : ℝ) + 2) * Real.exp (-c_exp * (M : ℝ)) * (2 : ℝ) ^ M := by ring
        have hlin_exp : ((M : ℝ) + 2) * Real.exp (-(c_exp / 2) * (M : ℝ)) ≤ 2 + 2 / c_exp := by
          have he : (c_exp / 2) * (M : ℝ) ≤ Real.exp ((c_exp / 2) * (M : ℝ)) := by
            linarith [Real.add_one_le_exp ((c_exp / 2) * (M : ℝ))]
          have h1 : (M : ℝ) * Real.exp (-(c_exp / 2) * (M : ℝ)) ≤ 2 / c_exp := by
            rw [show -(c_exp / 2) * (M : ℝ) = -((c_exp / 2) * (M : ℝ)) by ring, Real.exp_neg,
              ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hc]
            linarith
          have h2 : Real.exp (-(c_exp / 2) * (M : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) M])
          linarith
        have htail_exp : Real.exp (-(c_exp / 2) * (M : ℝ)) ≤ (2 : ℝ) ^ (-(M : ℝ) * δ) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) M])
        have hsplit : Real.exp (-c_exp * (M : ℝ)) =
            Real.exp (-(c_exp / 2) * (M : ℝ)) * Real.exp (-(c_exp / 2) * (M : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc dyadicShellDensity Eᶜ M
            ≤ C * (((M : ℝ) + 2) * Real.exp (-(c_exp / 2) * (M : ℝ))) *
                Real.exp (-(c_exp / 2) * (M : ℝ)) := by
                  rw [hsplit] at hdens; linarith
          _ ≤ C * (2 + 2 / c_exp) * (2 : ℝ) ^ (-(M : ℝ) * δ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hlin_exp hC) htail_exp
                  (Real.exp_pos _).le (by positivity)
          _ ≤ C0 * (2 : ℝ) ^ (-(M : ℝ) * δ) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · have : M = 0 := by omega
        subst this; simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one]
        have h1 : dyadicShellDensity Eᶜ 0 ≤ 1 := by
          unfold dyadicShellDensity; rw [div_le_one (by norm_num)]
          have hsub : dyadicShell Eᶜ 0 ⊆ Finset.Ico 1 2 := fun x hx => by
            have h := by simpa [dyadicShell] using hx
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          exact_mod_cast le_trans (Finset.card_le_card hsub) (by decide : (Finset.Ico 1 2).card ≤ 1)
        have hC0_ge1 : 1 ≤ C0 :=
          le_trans (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (Nat.cast_nonneg M0)) (le_max_left _ _)
        linarith
    · have h1 : dyadicShellDensity Eᶜ M ≤ 1 := by
        unfold dyadicShellDensity; rw [div_le_one (by positivity)]
        have hsub : dyadicShell Eᶜ M ⊆ Finset.Ico (2 ^ M) (2 ^ (M + 1)) := fun x hx => by
          have h := by simpa [dyadicShell] using hx
          exact Finset.mem_Ico.mpr h.1
        have hc_eq : (Finset.Ico (2 ^ M) (2 ^ (M + 1))).card = 2 ^ M := by
          rw [Nat.card_Ico, pow_succ']; omega
        exact_mod_cast le_trans (Finset.card_le_card hsub) hc_eq.le
      have hpow : (2 : ℝ) ^ ((M : ℝ) * δ) ≤ (2 : ℝ) ^ (M0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (M : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast (show M ≤ M0 by omega)
          nlinarith)
      calc dyadicShellDensity Eᶜ M ≤ 1 := h1
        _ = (2 : ℝ) ^ ((M : ℝ) * δ) * (2 : ℝ) ^ (-(M : ℝ) * δ) := by
              rw [← Real.rpow_add (by norm_num)]; norm_num
        _ ≤ (2 : ℝ) ^ (M0 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * δ) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
        _ ≤ C0 * (2 : ℝ) ^ (-(M : ℝ) * δ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have htr := dirichlet_and_reciprocal_sum_of_dyadic_shell_decay (C0 := C0) (C1 := 0) (δ := δ)
    (le_trans (by positivity) (le_max_left _ _)) le_rfl hδ0 hδ1 hshell
  have hCh_pos : 0 < C0 * (2 / δ) + 0 * (2 / δ) ^ 2 := by
    have hC0_pos : 0 < C0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    positivity
  exact ⟨C0 * (2 / δ) + 0 * (2 / δ) ^ 2, hCh_pos, by convert htr.1, htr.2.2.1,
    fun σ hσ0 hσ1 => by simpa [compl_compl] using htr.2.2.2 σ hσ0 hσ1⟩

end PostTaoBridge.OddCStopTimeShellAndStoppingDefs

/- APAF Bioinformatics | OddCStopTimeShellAndStoppingDefs.lean | Approved | 2026-12-28 -/
