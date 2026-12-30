/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PostTaoBridge.OddCUnconditionalOneStepRecursionCore

/-!
# Tight Half-Exponent First-Passage Stabilisation & Recursion (`c_s = 4/9`, `1/2 - η`)

Tightens the first-passage stabilisation error rate in `OddCFirstPassageStabilizationMainCore`
and `OddCUnconditionalOneStepRecursionCore` (`PT #328`) from `c_stab = 1 / 8` to the natural
`(tt_log L)^2 * tq_sqrt L / L` ceiling: both concrete `c_stab = 4 / 9` (`2^16 * (log x)^(-4/9)`)
and every exponent `c_stab = 1 / 2 - η` with `η ∈ (0, 1 / 2)`.

Reuses all public Steps 1 to 6 lemmas from `OddCFirstPassage*` with zero edits to existing files,
zero `MeasureTheory`, zero `sorryAx`, zero `native_decide`, and zero `maxHeartbeats`.
Attribution: Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, `r8`), Shaik (`SSRN 7290240`,
`aiXiv:2610.02411`), Mazur (`aiXiv:2609.01706`), Allikvere (`doi:10.5281/zenodo.21499244`),
El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`), Tao (`arXiv:1909.03562`).
Honest scope: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCTightHalfExponentRecursionBase

open scoped BigOperators
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling PostTaoBridge.TwistedPrefixGoodInjectivity
  PostTaoBridge.TwistedSection6StepDecay PostTaoBridge.TwistedSyracuseCharacteristic
  PostTaoBridge.OddCHalvingTupleTransferBase PostTaoBridge.OddCFixedFloorCheckpointCore
  PostTaoBridge.OddCModularTwistedTransferCore PostTaoBridge.OddCLogAveragingPassOptBase
  PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
  PostTaoBridge.OddCFirstPassageShellBadTailCore PostTaoBridge.OddCFirstPassageNoneTailCore
  PostTaoBridge.OddCFirstPassageCoarseCouplingCore PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore
  PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore PostTaoBridge.OddCFirstPassageFineOscillationCore
  PostTaoBridge.OddCFirstPassageFineOscTailCore PostTaoBridge.OddCFirstPassageStabilizationMainCore
  PostTaoBridge.OddCTwistedProposition117Core PostTaoBridge.OddCShaikMazurTwoPieceStitchCore
  PostTaoBridge.OddCUnconditionalOneStepRecursionCore

noncomputable section

/-! ## 1. Tight `(tt_log L)^2 * tq_sqrt L / L` Bounds (`4 / 9` and `1 / 2 - η`) -/

private lemma nat_log_sq_params {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    let r := Nat.log 2 L
    32 ≤ r ∧ 2 ^ r ≤ L ∧ tt_log L ≤ r + 3 ∧ tq_sqrt L < 2 ^ (r / 2 + 1) := by
  intro r
  have hr_ge : 32 ≤ r := by have := Nat.log_mono_right (b := 2) hL; have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32; dsimp [r]; omega
  have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hlog2 : tt_log L ≤ r + 3 := by
    dsimp [tt_log]; have hL2 : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2; omega
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2; omega
  exact ⟨hr_ge, hr_pow, hlog2, Nat.sqrt_lt'.mpr
    (hL_lt.trans_le ((Nat.pow_le_pow_right (by decide) (by omega : r + 1 ≤ 2 * (r / 2 + 1))).trans_eq (Nat.pow_mul' 2 2 _)))⟩

/-- Exact `k + 35 ≤ 2 ^ (k / 36 + 7)` ceiling lemma for the `c_stab = 4 / 9` tightening. -/
theorem lin_add_35_le_two_pow_div_36 (k : ℕ) : k + 35 ≤ 2 ^ (k / 36 + 7) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k 72 with hk | hk
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 7 ≤ k / 36 + 7); norm_num at this; omega
    · have ih36 := ih (k - 36) (by omega); rw [show k / 36 + 7 = ((k - 36) / 36 + 7) + 1 by omega, pow_succ]; omega

private lemma sum_abs_div_eq {s : Finset ℕ} {f g : ℕ → ℝ} {w : ℝ} (hw : 0 < w) :
    ∑ z ∈ s, |f z / w - g z / w| = (∑ z ∈ s, |f z - g z|) / w := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by rw [← sub_div, abs_div, abs_of_pos hw]

private lemma x0_stab_ge_four : (4 : ℝ) ≤ X₀_stab := by
  dsimp [X₀_stab]
  exact (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

private lemma L_rpow_neg_le_two_log_rpow_neg {x c_eff : ℝ} (hx : X₀_stab ≤ x) (hc0 : 0 ≤ c_eff) (hc1 : c_eff ≤ 1) :
    (Nat.log 2 ⌊x⌋₊ : ℝ) ^ (-c_eff) ≤ 2 * (Real.log x) ^ (-c_eff) := by
  set B := ⌊x⌋₊; set L := Nat.log 2 B; have h4 := x0_stab_ge_four
  have hL_ge : 2 ^ 32 ≤ L := (two_pow_32_shell_facts hx (le_rfl : x ^ α_stab ≤ x ^ α_stab) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab]))).1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hx_lt : x < (2 : ℝ) ^ (L + 1) := by
    have hBp : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
    linarith [Nat.lt_floor_add_one x]
  have hlogx_le : Real.log x ≤ 2 * (L : ℝ) := by
    have hl1 := Real.log_le_log (by linarith) hx_lt.le; rw [Real.log_pow] at hl1
    exact hl1.trans ((mul_le_mul (by exact_mod_cast (by omega : L + 1 ≤ 2 * L))
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]) (Real.log_pos (by norm_num)).le (by positivity)).trans_eq (mul_one _))
  have hmono := Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith)) hlogx_le (neg_nonpos.mpr hc0)
  rw [Real.mul_rpow (by norm_num) hL_pos.le] at hmono
  have h2neg : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-c_eff) := (show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num).le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  linarith [mul_le_mul_of_nonneg_right h2neg (Real.rpow_nonneg hL_pos.le (-c_eff))]

private lemma inv_L_le_tt2_div_L {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    (L : ℝ)⁻¹ ≤ ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hnum : (1 : ℝ) ≤ (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) := by
    have := tt_log_ge_34 hL; have : 1 ≤ tq_sqrt L := by dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
    exact_mod_cast (by nlinarith : 1 ≤ tt_log L ^ 2 * tq_sqrt L)
  rw [← one_div]; exact div_le_div_of_nonneg_right hnum hL_pos.le

private lemma half_pow_tt_log_le_inv_L {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    (1 / 2 : ℝ) ^ tt_log L ≤ (L : ℝ)⁻¹ :=
  (half_pow_tt_log_le L).trans (by rw [← one_div]; exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < L)) (by linarith))

/-- General tightened exponent bound at `c_stab = 1 / 2 - η` for every `η ∈ (0, 1 / 2)`, with
explicit constant `4 * (⌈2 / η⌉₊ + 35) ^ 2`. -/
theorem tt_log_sq_mul_tq_sqrt_div_le_gen_explicit {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∀ x : ℝ, X₀_stab ≤ x →
      let L := Nat.log 2 ⌊x⌋₊
      ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) ≤
        (4 * ((Nat.ceil (2 / η) + 35 : ℕ) : ℝ) ^ 2) * (Real.log x) ^ (-(1 / 2 - η)) := by
  set s : ℕ := Nat.ceil (2 / η)
  have hs_ge1 : 1 ≤ s := Nat.ceil_pos.mpr (div_pos (by norm_num) hη0)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_ge1
  have h2_div_s_le : 2 / (s : ℝ) ≤ η := by
    rw [div_le_iff₀ hs_pos]; have hc : 2 / η ≤ (s : ℝ) := Nat.le_ceil _; rw [div_le_iff₀ hη0] at hc; linarith
  intro x hx L; have h4 := x0_stab_ge_four
  have hL_ge := (two_pow_32_shell_facts hx (le_rfl : x ^ α_stab ≤ x ^ α_stab)
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab]))).1
  obtain ⟨hr_ge, hr_pow, hlog2, hsqrt⟩ := nat_log_sq_params hL_ge; set r := Nat.log 2 L
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have htt_nat : tt_log L ≤ (s + 35) * 2 ^ (r / s) := by
    set k := r - 32; have hdiv := Nat.div_add_mod' k s; have hmod := Nat.mod_lt k hs_ge1
    have h1 : k + 35 ≤ (k / s + 1) * (s + 35) := by
      rw [show (k / s + 1) * (s + 35) = k / s * s + s + (k / s * 35 + 35) by ring]; omega
    have h2 : (k / s + 1) * (s + 35) ≤ (s + 35) * 2 ^ (k / s) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left (s + 35) (Nat.lt_two_pow_self)
    have h3 : 2 ^ (k / s) ≤ 2 ^ (r / s) := Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (by omega : k ≤ r))
    have h4' : tt_log L ≤ k + 35 := hlog2.trans_eq (by omega)
    exact h4'.trans (h1.trans (h2.trans (Nat.mul_le_mul_left _ h3)))
  have htt_r : (tt_log L : ℝ) ≤ ((s + 35 : ℕ) : ℝ) * (2 : ℝ) ^ ((r : ℝ) / (s : ℝ)) := by
    have hnat_r : (tt_log L : ℝ) ≤ ((s + 35 : ℕ) : ℝ) * (2 : ℝ) ^ ((r / s : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast htt_nat
    exact hnat_r.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((le_div_iff₀ hs_pos).mpr (by exact_mod_cast Nat.div_mul_le_self r s))) (by positivity))
  have hsq_r : (tq_sqrt L : ℝ) ≤ 2 * (2 : ℝ) ^ ((r : ℝ) / 2) := by
    have hnat_r : (tq_sqrt L : ℝ) ≤ (2 : ℝ) ^ ((r / 2 + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hsqrt.le
    have hdiv_le : ((r / 2 + 1 : ℕ) : ℝ) ≤ (r : ℝ) / 2 + 1 := by
      have : (2 : ℝ) * ((r / 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.mul_div_le r 2
      push_cast; linarith
    exact hnat_r.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_le).trans_eq
      (by rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]))
  have h2r_le_L : (2 : ℝ) ^ (r : ℝ) ≤ (L : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hr_pow
  have hprod_le : (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ≤ 2 * ((s + 35 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ (1 / 2 + 2 / (s : ℝ)) := by
    have htt2 : (tt_log L : ℝ) ^ 2 ≤ ((s + 35 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ ((2 : ℝ) * ((r : ℝ) / (s : ℝ))) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) htt_r 2).trans_eq (by rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf)
    have hexp_eq : (2 : ℝ) ^ ((2 : ℝ) * ((r : ℝ) / (s : ℝ))) * (2 : ℝ) ^ ((r : ℝ) / 2) = ((2 : ℝ) ^ (r : ℝ)) ^ (1 / 2 + 2 / (s : ℝ)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]; congr 1; ring
    exact (mul_le_mul htt2 hsq_r (Nat.cast_nonneg _) (by positivity)).trans
      (by rw [show (((s + 35 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ ((2 : ℝ) * ((r : ℝ) / (s : ℝ)))) * (2 * (2 : ℝ) ^ ((r : ℝ) / 2)) =
              2 * ((s + 35 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ ((2 : ℝ) * ((r : ℝ) / (s : ℝ))) * (2 : ℝ) ^ ((r : ℝ) / 2)) by ring, hexp_eq]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2r_le_L (by positivity)) (by positivity))
  have hdiv_le : ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ 2 * ((s + 35 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ (-(1 / 2 - η)) :=
    (((div_le_div_of_nonneg_right hprod_le hL_pos.le).trans_eq (by rw [div_eq_mul_inv, ← Real.rpow_neg_one])).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add hL_pos])).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)) (by positivity))
  exact hdiv_le.trans ((mul_le_mul_of_nonneg_left (L_rpow_neg_le_two_log_rpow_neg hx (c_eff := 1 / 2 - η) (by linarith) (by linarith)) (by positivity)).trans_eq (by ring))

/-- General tightened exponent bound at `c_stab = 1 / 2 - η` for every `η ∈ (0, 1 / 2)`. -/
theorem tt_log_sq_mul_tq_sqrt_div_le_gen {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ C_η : ℝ, 0 < C_η ∧ ∀ x : ℝ, X₀_stab ≤ x →
      let L := Nat.log 2 ⌊x⌋₊
      ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ C_η * (Real.log x) ^ (-(1 / 2 - η)) :=
  ⟨4 * ((Nat.ceil (2 / η) + 35 : ℕ) : ℝ) ^ 2, by positivity,
    tt_log_sq_mul_tq_sqrt_div_le_gen_explicit hη0 hη1⟩

/-- Concrete tightened exponent bound at `c_stab = 4 / 9` (`4 * 71^2 = 20,164 ≤ 2^16`). -/
theorem tt_log_sq_mul_tq_sqrt_div_le_four_ninths {x : ℝ} (hx : X₀_stab ≤ x) :
    let L := Nat.log 2 ⌊x⌋₊
    ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ (2 ^ 16 : ℝ) * (Real.log x) ^ (-(4 / 9 : ℝ)) := by
  have h := tt_log_sq_mul_tq_sqrt_div_le_gen_explicit (η := 1 / 18) (by norm_num) (by norm_num) x hx
  have hceil : Nat.ceil (2 / (1 / 18 : ℝ)) = 36 := by norm_num
  have h49 : (-(1 / 2 - (1 / 18 : ℝ))) = (-(4 / 9 : ℝ)) := by norm_num
  rw [hceil, h49] at h; dsimp only at h ⊢
  have hpos : (0 : ℝ) ≤ (Real.log x) ^ (-(4 / 9 : ℝ)) :=
    Real.rpow_nonneg (Real.log_pos (by linarith [x0_stab_ge_four])).le _
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) hpos)

/-! ## 2. Master `((tt_log L)^2 * tq_sqrt L) / L` First-Passage Stabilisation -/

private lemma shell_bad_pred_le_inv_L {c : ℕ} (hc_odd : c % 2 = 1) {x Y : ℝ}
    (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    (Pred : ℕ → List ℕ → Prop) [∀ L, DecidablePred (Pred L)]
    (hpred : ∀ L : ℕ, 2 ^ 32 ≤ L → geomRealTupleExpect (tM_max L) (fun l => if Pred L l then (1 : ℝ) else 0) ≤
      2 * (1 / 2 : ℝ) ^ (2 * tt_log L)) :
    (∑ n ∈ (oddShell Y α_stab).filter (fun n => Pred (Nat.log 2 ⌊x⌋₊) (syrHalvingTupleC c (tM_max (Nat.log 2 ⌊x⌋₊)) n)),
      (n : ℝ)⁻¹) / oddShellWeight Y α_stab ≤ 25 * (Nat.log 2 ⌊x⌋₊ : ℝ)⁻¹ := by
  set L := Nat.log 2 ⌊x⌋₊; set M := tM_max L; have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi
  have hL_ge : 2 ^ 32 ≤ L := hf.1; have hY_ge2 : 2 ≤ Y := hf.2.2.1; have hgap := hf.2.2.2.1
  have ha_ge1 : 1 ≤ ⌈Y⌉₊ := by exact_mod_cast (by linarith [Nat.le_ceil Y] : (1 : ℝ) ≤ (⌈Y⌉₊ : ℝ))
  have hab : ⌈Y⌉₊ ≤ ⌈Y ^ α_stab⌉₊ := by omega
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY_ge2 (by omega)
  have hbad := oddShell_bad_tuple_weight_le_odd_c (c := c) (a := ⌈Y⌉₊) (b := ⌈Y ^ α_stab⌉₊) (m := M) (M_max := M) hc_odd ha_ge1 hab le_rfl (Pred L)
  have hexp := hpred L hL_ge; have hM27 := M_mul_2732_le hL_ge; have hsw := oddShellWeight_shell_ge hx0 hY_lo hY_hi
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by linarith [hsw.1, show (2 ^ 32 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL_ge]
  have htail := tail_3M_plus_1_div_a_le hx0 hY_lo; dsimp only at htail
  have hhalf_2 : (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ (1 / 2 : ℝ) ^ tt_log L := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hc1 : (M : ℝ) * (27 / 32 : ℝ) ^ M + geomRealTupleExpect M (fun l => if Pred L l then 1 else 0) ≤ 3 * (1 / 2 : ℝ) ^ tt_log L := by linarith
  have hc2 : (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (⌈Y⌉₊ : ℝ)) ≤ 2 * (1 / 2 : ℝ) ^ tt_log L :=
    mul_le_mul (by linarith [le_trans hM27 (pow_le_one₀ (by norm_num) (by norm_num))]) htail (by positivity) (by norm_num)
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr ha_ge1)).mpr (by exact_mod_cast hab)))
  have hsum_num : ∑ n ∈ (oddShell Y α_stab).filter (fun n => Pred L (syrHalvingTupleC c M n)), (n : ℝ)⁻¹ ≤ 4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by
    rw [show (oddShell Y α_stab).filter (fun n => Pred L (syrHalvingTupleC c M n)) = (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter (fun n => n % 2 = 1 ∧ Pred L (syrHalvingTupleC c M n))
        by ext n; unfold oddShell; simp only [Finset.mem_filter]; tauto]
    have hprod1 := mul_le_mul hc1 (by linarith [hsw.2] : (1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) ≤ 4 * oddShellWeight Y α_stab) hlog_nn (by positivity)
    nlinarith [hbad, hprod1, hc2, hw_pos, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ tt_log L by positivity]
  have hdiv1 : (4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)) / oddShellWeight Y α_stab ≤ 20 * (1 / 2 : ℝ) ^ tt_log L := by
    rw [div_le_iff₀ hw_pos]; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ tt_log L by positivity, hw_ge1]
  have hhp := half_pow_tt_log_le_inv_L hL_ge
  exact (div_le_div_of_nonneg_right hsum_num hw_pos.le).trans (hdiv1.trans (by linarith only [hhp, show (0 : ℝ) ≤ (L : ℝ)⁻¹ by positivity]))

private lemma passDistC_none_le_inv_L {c : ℕ} (hc_odd : c % 2 = 1) {x Y : ℝ}
    (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    passDistC c ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) none ≤ 25 * (Nat.log 2 ⌊x⌋₊ : ℝ)⁻¹ := by
  classical
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set M := tM_max L
  have hsub : (oddShell Y α_stab).filter (fun n => passOptC c B n = none) ⊆
      (oddShell Y α_stab).filter (fun n => (syrHalvingTupleC c M n).sum + tDelta_S L + 1 ≤ 2 * M) := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hn_shell, hnone⟩; refine Finset.mem_filter.mpr ⟨hn_shell, ?_⟩
    have hgt : B < (syrOddStepC c)^[M] n := by by_contra hle; exact (passOptC_eq_none_iff c B n).mp hnone ⟨M, by dsimp [B] at hle ⊢; omega⟩
    by_contra hge
    exact absurd (iterSyracuseC_le_B_of_sum_ge hx hY_lo hY_hi hn_shell (by dsimp only [B, L, M] at hge ⊢; omega)) (not_le_of_gt hgt)
  rw [show passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) none =
      (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = none), (n : ℝ)⁻¹) / oddShellWeight Y α_stab
      by unfold passDistC oddShellPMF; rw [Finset.sum_filter, Finset.sum_div]
         exact Finset.sum_congr rfl fun n hn => by simp only [hn, ↓reduceIte]; split_ifs <;> ring]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)).trans
    (shell_bad_pred_le_inv_L hc_odd hx hY_lo hY_hi (fun L' l => l.sum + tDelta_S L' + 1 ≤ 2 * tM_max L') fun L' hL' => ?_)
  refine (geomRealTupleExpect_mono_of_bd (tM_max L') 1 (by norm_num) _
    (fun l => if 2 * tM_max L' + tDelta_S L' ≤ l.sum ∨ l.sum + tDelta_S L' ≤ 2 * tM_max L' then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
    fun l _ _ => by
      by_cases h1 : l.sum + tDelta_S L' + 1 ≤ 2 * tM_max L'
      · rw [ite_eq_left h1, ite_eq_left (Or.inr (by omega))]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num).trans ?_
  have hd := (geomRealTupleExpect_dev_two_mul_le (tM_max L') (tDelta_S L') (by dsimp [tM_max]; omega)).trans (exp_dev_tDelta_S_le hL')
  linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by omega : 2 * tt_log L' ≤ 96 * tt_log L')]

private lemma step123_le_tt2 {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    open Classical in
    let B := ⌊x⌋₊; let L := Nat.log 2 B; let a := ⌈Y⌉₊; let b := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B, |passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) -
      sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab| ≤
      16027 * (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)) := by
  classical
  intro B L a b; set M := tM_max L; have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi; dsimp only at hf
  obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  have hY2 : 2 ≤ Y := hf.2.2.1; have hgap : a + 4 ≤ b := hf.2.2.2.1
  have ha_ge1 : 1 ≤ a := by exact_mod_cast (by linarith [le_trans hY2 (Nat.le_ceil Y)] : (1 : ℝ) ≤ (a : ℝ))
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY2 (by omega)
  have hw_ge_L400 := (oddShellWeight_shell_ge hx0 hY_lo hY_hi).1
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by linarith [hw_ge_L400, show (2 ^ 32 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL]
  have hhp := half_pow_tt_log_le_inv_L hL; have hinv_le := inv_L_le_tt2_div_L hL
  have hsh := shell_hit_sub_interiorTriplesC_le hc_odd hc3 hx hY_lo hY_hi; dsimp only at hsh
  have hs1 : ∑ z ∈ Finset.Icc 0 B, |passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) -
      sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab| ≤ 16025 * (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)) := by
    have hbad_t := shell_bad_pred_le_inv_L hc_odd hx hY_lo hY_hi (fun L' l => ¬ TrajTupleGood L' l)
      fun L' hL' => by linarith [geomRealTupleExpect_trajTupleBad_le hL', show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * tt_log L') by positivity]
    have hstrip_b := boundary_strips_weight_le (W := 2 * tDelta_S L + 1) ha_ge1 hgap
    have hnum_bd : (2 * ((2 * tDelta_S L + 1 : ℕ) : ℝ) + 5) ≤ 40 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) := by
      have htt : 34 ≤ tt_log L := tt_log_ge_34 hL
      have hsq : 1 ≤ tq_sqrt L := by dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by have hLg : 2 ^ 32 ≤ L := hL; omega)
      have h2 : 34 * tt_log L * tq_sqrt L ≤ tt_log L ^ 2 * tq_sqrt L := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htt)
      have h1 : 2 * (2 * (8 * tt_log L * tq_sqrt L) + 1) + 5 ≤ 40 * (tt_log L ^ 2 * tq_sqrt L) := by nlinarith
      exact_mod_cast (by simpa [tDelta_S] using h1)
    have hdiv_strip : (∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ (n < 2 ^ (2 * tDelta_S L + 1) * a ∨ b ≤ 2 ^ (2 * tDelta_S L + 1) * n)), (n : ℝ)⁻¹) / oddShellWeight Y α_stab ≤
        16000 * (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)) :=
      (div_le_div_of_nonneg_right hstrip_b hw_pos.le).trans
        ((div_le_div₀ (by positivity) hnum_bd (by positivity) hw_ge_L400).trans_eq (by ring))
    have hrew : ∑ z ∈ Finset.Icc 0 B, |passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) -
        sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab| =
        (∑ z ∈ Finset.Icc 0 B, |∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z), (n : ℝ)⁻¹ -
          ∑ n ∈ (InteriorTriplesC c B a b z hc3).image (fun p => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹|) / oddShellWeight Y α_stab := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z _ => ?_
      have hpn : passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) =
          (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z), (n : ℝ)⁻¹) / oddShellWeight Y α_stab := by
        unfold passDistC oddShellPMF; rw [Finset.sum_filter, Finset.sum_div]
        exact Finset.sum_congr rfl fun n hn => by simp only [hn, ↓reduceIte]; split_ifs <;> ring
      unfold sumCoarseTC_int; rw [hpn, ← sum_interiorTriplesC_eq_image hc_odd hc3 hx hY_lo hY_hi z, ← sub_div, abs_div, abs_of_pos hw_pos]
    rw [hrew]; have hdiv_sh := div_le_div_of_nonneg_right hsh.2 hw_pos.le; rw [add_div] at hdiv_sh; linarith [hbad_t, hdiv_strip, hinv_le]
  have hs2 : ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab -
      sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab| ≤ (L : ℝ)⁻¹ := by
    have hterm_le : ∀ z ∈ Finset.Icc 0 B, |sumCoarseTC_int c B a b L z hc3 - sumCoarseTC_geom c B a b L z hc3| ≤
        (1 / 2 : ℝ) ^ (90 * tt_log L) * sumCoarseTC_int c B a b L z hc3 := fun z _ => by
      have hge : 0 ≤ sumCoarseTC_int c B a b L z hc3 - sumCoarseTC_geom c B a b L z hc3 := by
        unfold sumCoarseTC_int sumCoarseTC_geom; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun l₁ hl₁ => by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_nonneg fun m' hm' => by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_nonneg fun l₂ hl₂ => ?_
            have hfl := mem_interiorFineListsC_iff.mp hl₂
            exact (interior_pair_forward_odd_c hc_odd hc3 hx hY_lo hY_hi (mem_goodCoarseFinsetC_iff.mp hl₁).2 hm' hfl.2.1 hfl.2.2).2.2.2.2.2.1
      rw [abs_of_nonneg hge]; unfold sumCoarseTC_int sumCoarseTC_geom; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun l₁ hl₁ => by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun m' hm' => by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun l₂ hl₂ => ?_
          have hfl := mem_interiorFineListsC_iff.mp hl₂
          exact (interior_pair_forward_odd_c hc_odd hc3 hx hY_lo hY_hi (mem_goodCoarseFinsetC_iff.mp hl₁).2 hm' hfl.2.1 hfl.2.2).2.2.2.2.2.2
    have hdisj : (Finset.Icc 0 B : Set ℕ).PairwiseDisjoint (fun z => (oddShell Y α_stab).filter (fun n => passOptC c B n = some z)) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hn₁ hn₂ => by
        have hp1 := (Finset.mem_filter.mp hn₁).2; have hp2 := (Finset.mem_filter.mp hn₂).2
        rw [hp1] at hp2; exact hne (Option.some.inj hp2)
    have hsum_Tint : ∑ z ∈ Finset.Icc 0 B, sumCoarseTC_int c B a b L z hc3 ≤ oddShellWeight Y α_stab := by
      have h1 : ∑ z ∈ Finset.Icc 0 B, sumCoarseTC_int c B a b L z hc3 ≤ ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z), (n : ℝ)⁻¹ :=
        Finset.sum_le_sum fun z hz => (show sumCoarseTC_int c B a b L z hc3 = _ by unfold sumCoarseTC_int; exact sum_interiorTriplesC_eq_image hc_odd hc3 hx hY_lo hY_hi z).le.trans (hsh.1 z hz)
      refine h1.trans ?_; rw [← Finset.sum_biUnion hdisj]; unfold oddShellWeight
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _) fun _ _ _ => by positivity
    rw [sum_abs_div_eq hw_pos]
    have hnum1 : ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_int c B a b L z hc3 - sumCoarseTC_geom c B a b L z hc3| ≤ (1 / 2 : ℝ) ^ (90 * tt_log L) * oddShellWeight Y α_stab :=
      ((Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum ..).symm).trans (mul_le_mul_of_nonneg_left hsum_Tint (by positivity))
    exact ((div_le_div_of_nonneg_right hnum1 hw_pos.le).trans_eq (mul_div_cancel_right₀ _ hw_pos.ne')).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : tt_log L ≤ 90 * tt_log L)).trans hhp)
  have hs3 : ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab -
      sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab| ≤ (L : ℝ)⁻¹ := by
    have htt_ge := tt_log_ge_34 hL; have hM_le_L : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
    have htail_m : ∀ m' ∈ Finset.Icc 1 M, ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3,
        ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * ((have := neZero_three_pow m'; syracIterDist m' m' ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')))) -
          ∑ l₂ ∈ InteriorFineListsC c B m' (zMidOfC c L z l₁) hc3, (1 / 2 : ℝ) ^ l₂.sum) ≤
        4 * ((L : ℝ) + 2) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L) := fun m' hm' => by
      rcases Finset.mem_Icc.mp hm' with ⟨hm_lo, hm_hi⟩; have : NeZero (3 ^ m') := neZero_three_pow m'
      have ft := fineTupleTail_sum_le hL hm_lo hm_hi
      let baseErr : ZMod (3 ^ m') → ℝ := fun w => syracIterDist m' m' w -
        ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum
      simp_rw [fun z l₁ => sum_interiorFineListsC_eq c B m' (zMidOfC c L z l₁) hc3]
      have hsz := sum_z_l1_zmid_error_le_odd_c hc_odd hc3 hL hc_L hm_hi
        (fun u => baseErr ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u)) (fun _ => ft.1 _)
      dsimp only at hsz; rw [Equiv.sum_comp (mulOddCEquiv (c : ℤ) m' (by omega)).symm baseErr] at hsz
      exact hsz.trans ((mul_le_mul_of_nonneg_left ft.2 (by positivity)).trans_eq (by ring))
    have hsub_ge : ∀ z ∈ Finset.Icc 0 B, 0 ≤ sumCoarseTC_dist c B a b L z hc3 - sumCoarseTC_geom c B a b L z hc3 := fun z _ => by
      unfold sumCoarseTC_dist sumCoarseTC_geom; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun l₁ _ => by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_nonneg fun m' hm' => ?_
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1 with ⟨hm1, hm2⟩
        rw [← Finset.mul_sum, sum_interiorFineListsC_eq, ← mul_sub]
        exact mul_nonneg (by positivity) ((fineTupleTail_sum_le hL (by omega) (le_trans hm2 (Nat.sub_le _ _))).1 _)
    have hsum_le_Icc : ∑ z ∈ Finset.Icc 0 B, (sumCoarseTC_dist c B a b L z hc3 - sumCoarseTC_geom c B a b L z hc3) ≤
        ∑ m' ∈ Finset.Icc 1 M, ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3,
          ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * ((have := neZero_three_pow m'; syracIterDist m' m' ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')))) -
            ∑ l₂ ∈ InteriorFineListsC c B m' (zMidOfC c L z l₁) hc3, (1 / 2 : ℝ) ^ l₂.sum) :=
      ((Finset.sum_le_sum fun z _ => by
        unfold sumCoarseTC_dist sumCoarseTC_geom; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun l₁ _ => by
          rw [← Finset.sum_sub_distrib]
          simp_rw [show ∀ m' : ℕ, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (have := neZero_three_pow m'; syracIterDist m' m' ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')))) -
              ∑ l₂ ∈ InteriorFineListsC c B m' (zMidOfC c L z l₁) hc3, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum =
              ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * ((have := neZero_three_pow m'; syracIterDist m' m' ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')))) -
              ∑ l₂ ∈ InteriorFineListsC c B m' (zMidOfC c L z l₁) hc3, (1 / 2 : ℝ) ^ l₂.sum) from fun _ => by rw [← Finset.mul_sum, mul_sub]]
          refine Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc (by omega) (Nat.sub_le _ _))) fun m' hm' _ => ?_
          rcases Finset.mem_Icc.mp hm' with ⟨hm1, hm2⟩
          exact mul_nonneg (by positivity) (by rw [sum_interiorFineListsC_eq]; exact (fineTupleTail_sum_le hL hm1 hm2).1 _)).trans_eq
        (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)).trans_eq Finset.sum_comm
    have hhp1 : (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := (mul_le_mul_of_nonneg_left (half_pow_tt_log_le L) (Nat.cast_nonneg _)).trans
      (by rw [mul_one_div, div_le_one (by positivity)]; linarith)
    have hhp2 : ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := (mul_le_mul_of_nonneg_left (half_pow_tt_log_le L) (by positivity)).trans
      (by rw [mul_one_div, div_le_one (by positivity)]; linarith)
    have hpow_bd : (M : ℝ) * (4 * ((L : ℝ) + 2) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L)) ≤ (1 / 2 : ℝ) ^ tt_log L := by
      have hcan : (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L) = (1 / 2 : ℝ) ^ (12 * tt_log L) := by
        dsimp [tD_jump]; rw [show 32 * tt_log L = 20 * tt_log L + 12 * tt_log L by omega, pow_add, ← mul_assoc,
          show (2 : ℝ) ^ (20 * tt_log L) * (1 / 2 : ℝ) ^ (20 * tt_log L) = 1 by rw [← mul_pow]; norm_num, one_mul]
      have h8 : 4 * (1 / 2 : ℝ) ^ (9 * tt_log L) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have ht : 34 ≤ tt_log L := htt_ge; omega : 2 ≤ 9 * tt_log L)) (by norm_num)).trans_eq (by norm_num)
      calc _ = 4 * ((M : ℝ) * ((L : ℝ) + 2)) * (1 / 2 : ℝ) ^ (12 * tt_log L) := by rw [← hcan]; ring
        _ ≤ 4 * ((L : ℝ) * ((L : ℝ) + 2)) * (1 / 2 : ℝ) ^ (12 * tt_log L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hM_le_L) (by positivity)) (by norm_num)) (by positivity)
        _ = (((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L)) * (4 * (1 / 2 : ℝ) ^ (9 * tt_log L)) * (1 / 2 : ℝ) ^ tt_log L := by
            rw [show 12 * tt_log L = tt_log L + tt_log L + 9 * tt_log L + tt_log L by omega, pow_add, pow_add, pow_add]; ring
        _ ≤ (1 * 1) * 1 * (1 / 2 : ℝ) ^ tt_log L := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hhp1 hhp2 (by positivity) (by positivity)) h8 (by positivity) (by positivity)) (by positivity)
        _ = _ := by ring
    rw [show ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab -
        sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab| =
        (∑ z ∈ Finset.Icc 0 B, (sumCoarseTC_dist c B a b L z hc3 - sumCoarseTC_geom c B a b L z hc3)) / oddShellWeight Y α_stab
        by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun z hz => by rw [← sub_div, abs_div, abs_of_pos hw_pos, abs_sub_comm, abs_of_nonneg (hsub_ge z hz)]]
    exact ((div_le_div_of_nonneg_right (hsum_le_Icc.trans (Finset.sum_le_sum htail_m)) hw_pos.le).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp)).trans ((div_le_div₀ (by positivity) hpow_bd (by norm_num) hw_ge1).trans (by rw [div_one]; exact hhp))
  have htri : ∑ z ∈ Finset.Icc 0 B, |passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab| ≤
      ∑ z ∈ Finset.Icc 0 B, |passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab| +
      ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab - sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab| +
      ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab - sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab| := by
    simp only [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun z _ => by
      have := abs_sub_le (passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z)) (sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab) (sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab)
      have := abs_sub_le (sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab) (sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab) (sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab)
      linarith
  linarith [htri, hs1, hs2, hs3, hinv_le]

private lemma step456_le_tt2 {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y C_osc : ℝ} (hC_osc_pos : 0 < C_osc)
    (hosc : ∀ k₀ k₁ m : ℕ, 1 ≤ k₀ → ∀ (hk01 : k₀ ≤ k₁), k₁ ≤ m →
      (have := neZero_three_pow k₁; have := neZero_three_pow k₀
       ∑ w : ZMod (3 ^ k₁), |syracIterDist m k₁ w - 1 / (3 : ℝ) ^ (k₁ - k₀) * syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤ C_osc * (k₀ : ℝ) ^ (-((40 : ℕ) : ℝ))))
    (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    open Classical in
    let B := ⌊x⌋₊; let L := Nat.log 2 B; let a := ⌈Y⌉₊; let b := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| ≤
      ((8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc + 1800000) * (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)) := by
  classical
  intro B L a b; set k_c := tk_coarse L; set M := tM_max L
  have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi; dsimp only at hf; obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  have hY2 : 2 ≤ Y := hf.2.2.1; have hY_pos : 0 < Y := by linarith
  have hYa_pos : 0 < Y ^ α_stab := Real.rpow_pos_of_pos hY_pos _
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY2 (by have := hf.2.2.2.1; omega)
  have hw_ge := (oddShellWeight_shell_ge hx0 hY_lo hY_hi).1
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by
    have hLr : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith [hw_ge]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by have : 2 ^ 32 ≤ L := hL; omega)
  have hKc := sum_K_coarseC_le hc_odd hc3 hL hc_L; have hinv_le := inv_L_le_tt2_div_L hL
  have hs4 : ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab - sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab| ≤
      ((8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := by
    have hM_le_L : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
    have hk_pos : 1 ≤ k_c := by have : 2 ^ 32 ≤ L := hL; dsimp [k_c, tk_coarse]; omega
    have hk_lt_L : L ≤ 201 * k_c := by
      have := Nat.lt_div_mul_add (by decide : 0 < 200) (a := L); have h2 : 200 ≤ k_c := by have : 2 ^ 32 ≤ L := hL; dsimp [k_c, tk_coarse]; omega
      dsimp [k_c, tk_coarse] at h2 ⊢; omega
    have h2tt_le : (2 : ℝ) ^ tt_log L ≤ 8 * (L : ℝ) := by
      have := Nat.pow_log_le_self 2 (by omega : L + 2 ≠ 0)
      have heq : 2 ^ tt_log L = 4 * 2 ^ Nat.log 2 (L + 2) := by dsimp [tt_log]; rw [pow_add]; ring
      have hL2 : 2 ≤ L := by have : 2 ^ 32 ≤ L := hL; omega
      exact_mod_cast le_trans (by omega : 2 ^ tt_log L ≤ 4 * (L + 2)) (by omega : 4 * (L + 2) ≤ 8 * L)
    have h2D_le : (2 : ℝ) ^ tD_jump L ≤ (8 : ℝ) ^ 20 * (L : ℝ) ^ 20 := by
      dsimp [tD_jump]; rw [mul_comm 20, pow_mul]; exact (pow_le_pow_left₀ (by positivity) h2tt_le 20).trans_eq (mul_pow _ _ 20)
    let sd (k u : ℕ) : ℝ := have := neZero_three_pow k; syracIterDist k k ((mulOddCEquiv (c : ℤ) k (by omega)).symm (u : ZMod (3 ^ k)))
    let term (m' z : ℕ) (l₁ : List ℕ) : ℝ := ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * |sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)|
    have herr_m : ∀ m' ∈ Finset.Icc (k_c + 1) M, ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3, term m' z l₁ ≤ 2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ))) := fun m' hm' => by
      rcases Finset.mem_Icc.mp hm' with ⟨hm_lo, hm_hi⟩; have hmk : k_c ≤ m' := by omega
      have : NeZero (3 ^ m') := neZero_three_pow m'; have : NeZero (3 ^ k_c) := neZero_three_pow k_c
      let baseErr : ZMod (3 ^ m') → ℝ := fun w => |syracIterDist m' m' w - (1 / (3 : ℝ) ^ (m' - k_c)) * syracIterDist m' k_c (projMod3Pow m' k_c hmk w)|
      simp_rw [show ∀ z l₁, term m' z l₁ = ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * baseErr ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))) from
        fun _ _ => by dsimp only [term, sd, baseErr]; rw [projMod3Pow_mulOddCEquiv_symm hc3 hmk, syracIterDist_eq_of_le hmk]]
      have hsz := sum_z_l1_zmid_error_le_odd_c hc_odd hc3 hL hc_L hm_hi (fun u => baseErr ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u)) (fun _ => abs_nonneg _)
      dsimp only at hsz; rw [Equiv.sum_comp (mulOddCEquiv (c : ℤ) m' (by omega)).symm baseErr] at hsz
      have hosc_bd := hosc k_c m' m' hk_pos hmk le_rfl; dsimp only at hosc_bd; push_cast at hosc_bd
      exact hsz.trans (mul_le_mul_of_nonneg_left hosc_bd (by positivity))
    have hsum_z : ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_dist c B a b L z hc3 - sumCoarseTC_osc c B a b L k_c z hc3| ≤ (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) :=
      (((Finset.sum_le_sum fun z _ => by
        unfold sumCoarseTC_dist sumCoarseTC_osc; rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun l₁ hl₁ => ?_).trans_eq Finset.sum_comm
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun m' hm' => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc le_rfl (Nat.sub_le _ _))) fun _ _ _ => by dsimp only [term]; positivity)
        have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1
        have hzp : (0 : ℝ) < (zMidOfC c L z l₁ : ℝ) := Nat.cast_pos.mpr (coarseValidC_zMid_props hc_odd hc3 hL hc_L (mem_goodCoarseFinsetC_iff.mp hl₁).2).1
        have h3s : (3 : ℝ) ^ m' = (3 : ℝ) ^ (m' - k_c) * (3 : ℝ) ^ k_c := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        exact (congrArg abs (show ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * sd m' (zMidOfC c L z l₁) - sd k_c (zMidOfC c L z l₁) * ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ)) =
            ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁))
            by rw [h3s]; field_simp [(by positivity : (3 : ℝ) ^ (m' - k_c) ≠ 0), hzp.ne'])).le.trans_eq
          (by dsimp only [term]; rw [abs_mul, abs_of_nonneg (by positivity)])).trans_eq Finset.sum_comm).trans
        (Finset.sum_le_sum herr_m)).trans
        ((by rw [Finset.sum_const, nsmul_eq_mul] : _ = _).le.trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (k_c + 1) M).card ≤ M)) (by positivity)))
    have hkc_pow40 : (k_c : ℝ) ^ (-(40 : ℝ)) ≤ (201 : ℝ) ^ 40 * (L : ℝ) ^ (-(40 : ℝ)) := by
      have hLk : (L : ℝ) / 201 ≤ (k_c : ℝ) := (div_le_iff₀ (by norm_num)).mpr
        (by have h1 : (L : ℝ) ≤ 201 * (k_c : ℝ) := by exact_mod_cast hk_lt_L
            rw [mul_comm]; exact h1)
      refine (Real.rpow_le_rpow_of_nonpos (div_pos hL_pos (by norm_num)) hLk (by norm_num)).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow hL_pos.le (by norm_num), Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm, ← Real.rpow_natCast (201 : ℝ) 40]; norm_num
    have hL20_40 : (L : ℝ) * ((L : ℝ) ^ 20 * (L : ℝ) ^ (-(40 : ℝ))) ≤ (L : ℝ)⁻¹ := by
      rw [show (L : ℝ) ^ 20 = (L : ℝ) ^ (20 : ℝ) from (Real.rpow_natCast _ 20).symm]
      conv_lhs => lhs; rw [show (L : ℝ) = (L : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_neg_one]
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by have hLg : 2 ^ 32 ≤ L := hL; omega : 1 ≤ L)
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hL_alg : (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) ≤ (8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := by
      have h1 := mul_le_mul (by exact_mod_cast hM_le_L : (M : ℝ) ≤ (L : ℝ))
        (mul_le_mul (mul_le_mul_of_nonneg_left h2D_le (by norm_num : (0 : ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left hkc_pow40 hC_osc_pos.le) (by positivity) (by positivity))
        (by positivity) hL_pos.le
      have h2 := mul_le_mul_of_nonneg_left hL20_40 (by positivity : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ 20 * (201 : ℝ) ^ 40 * C_osc)
      have h3 : (2 : ℝ) * 8 ^ 20 ≤ 8 ^ 21 := by norm_num
      nlinarith [h1, h2, h3, inv_nonneg.mpr hL_pos.le, hC_osc_pos]
    rw [sum_abs_div_eq hw_pos]
    exact (div_le_div₀ (by positivity) (hsum_z.trans hL_alg) (by norm_num) hw_ge1).trans_eq (div_one _)
  have hs5 : ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab - sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab| ≤
      1200000 * (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)) := by
    let sd (u : ℕ) : ℝ := (have := neZero_three_pow k_c; syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm (u : ZMod (3 ^ k_c)))) * ((3 : ℝ) ^ k_c / (u : ℝ))
    have hterm : ∀ z ∈ Finset.Icc 0 B, |sumCoarseTC_osc c B a b L k_c z hc3 - sumCoarseTC_card c B a b z hc3| ≤ (6 * (tDelta_S L : ℝ) + 5) * K_coarseC c B z hc3 := fun z _ => by
      rw [show sumCoarseTC_osc c B a b L k_c z hc3 = ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3, ((InteriorSteps a b (zMidOfC c L z l₁) L).card : ℝ) * sd (zMidOfC c L z l₁)
            by unfold sumCoarseTC_osc; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_const, nsmul_eq_mul],
          show sumCoarseTC_card c B a b z hc3 = ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3, (Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)) * sd (zMidOfC c L z l₁)
            by unfold sumCoarseTC_card K_coarseC; rw [Finset.mul_sum], ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [K_coarseC, Finset.mul_sum]
      refine Finset.sum_le_sum fun l₁ hl₁ => ?_
      have hsd : 0 ≤ sd (zMidOfC c L z l₁) := mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)
      rw [← sub_mul, abs_mul, abs_of_nonneg hsd]
      exact mul_le_mul_of_nonneg_right (interiorSteps_card_approx_odd_c hc_odd hc3 hx hY_lo hY_hi (mem_goodCoarseFinsetC_iff.mp hl₁).2) hsd
    have hnum : (6 * (tDelta_S L : ℝ) + 5) * (50 * (tt_log L : ℝ)) ≤ 3000 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) := by
      have htt := tt_log_ge_34 hL; have hsq : 1 ≤ tq_sqrt L := by have : 2 ^ 32 ≤ L := hL; dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
      exact_mod_cast (by dsimp [tDelta_S]; nlinarith only [htt, hsq] : (6 * tDelta_S L + 5) * (50 * tt_log L) ≤ 3000 * (tt_log L ^ 2 * tq_sqrt L))
    rw [sum_abs_div_eq hw_pos]
    have hnum1 : ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_osc c B a b L k_c z hc3 - sumCoarseTC_card c B a b z hc3| ≤
        3000 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) :=
      (((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum ..).symm).trans
        (mul_le_mul_of_nonneg_left hKc (by positivity))).trans hnum
    have hd1 : (∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_osc c B a b L k_c z hc3 - sumCoarseTC_card c B a b z hc3|) / oddShellWeight Y α_stab ≤
        (3000 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ))) / ((1 / 400 : ℝ) * (L : ℝ)) :=
      div_le_div₀ (by positivity) hnum1 (by positivity) hw_ge
    exact hd1.trans_eq (by ring)
  have hs6 : ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| ≤
      600000 * (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)) := by
    have hc43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hc43_6 : (1 / 6 : ℝ) ≤ Real.log (4 / 3) := by
      have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 by norm_num); rw [Real.log_pow] at h; linarith [Real.log_two_gt_d9]
    have hwb := oddShellWeight_bounds hY2 (by norm_num [α_stab]) hf.2.2.2.1
    have hba_diff : |Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab| ≤ 5 := by
      have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith [Nat.le_ceil Y]
      have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith [Nat.le_ceil (Y ^ α_stab)]
      have hlog_eq : Real.log (Y ^ α_stab / Y) = (α_stab - 1) * Real.log Y := by rw [Real.log_div hYa_pos.ne' hY_pos.ne', Real.log_rpow hY_pos]; ring
      have hhi : Real.log ((b : ℝ) / (a : ℝ)) ≤ (α_stab - 1) * Real.log Y + 1 / Y := by
        have hba_le : (b : ℝ) / (a : ℝ) ≤ (Y ^ α_stab / Y) * (1 + 1 / Y ^ α_stab) :=
          (div_le_div₀ (by positivity) (Nat.ceil_lt_add_one hYa_pos.le).le hY_pos (Nat.le_ceil Y)).trans_eq
            (by rw [div_mul_eq_mul_div, mul_add, mul_one, mul_one_div, div_self hYa_pos.ne'])
        have h1 := Real.log_le_log (div_pos hb_pos ha_pos) hba_le
        rw [Real.log_mul (div_pos hYa_pos hY_pos).ne' (by positivity), hlog_eq] at h1
        have hYa_ge : Y ≤ Y ^ α_stab := (Real.rpow_one Y).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab]))
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y ^ α_stab), one_div_le_one_div_of_le hY_pos hYa_ge]
      have hlo : (α_stab - 1) * Real.log Y - 1 / Y ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
        have h1 := Real.log_le_log (by positivity) ((by field_simp [hY_pos.ne'] : (Y ^ α_stab / Y) / (1 + 1 / Y) = Y ^ α_stab / (Y + 1)).trans_le (div_le_div₀ hb_pos.le (Nat.le_ceil _) ha_pos (Nat.ceil_lt_add_one hY_pos.le).le))
        rw [Real.log_div (div_pos hYa_pos hY_pos).ne' (by positivity), hlog_eq] at h1; linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y)]
      have hinvY : 1 / Y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hY2
      rw [abs_le]; constructor <;> linarith only [hlo, hhi, hinvY, show 4 / Y ≤ 2 by rw [show 4 / Y = 4 * (1 / Y) by ring]; linarith, hwb.1, hwb.2]
    have hcoeff : |Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)| ≤ 12000 / (L : ℝ) := by
      rw [show Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3) =
        (Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab) / (Real.log (4 / 3) * oddShellWeight Y α_stab) by field_simp [hc43.ne', hw_pos.ne'], abs_div, abs_of_pos (mul_pos hc43 hw_pos)]
      have hden : (1 / 2400 : ℝ) * (L : ℝ) ≤ Real.log (4 / 3) * oddShellWeight Y α_stab :=
        (by ring : (1 / 2400 : ℝ) * (L : ℝ) = (1 / 6) * ((1 / 400) * (L : ℝ))).trans_le (mul_le_mul hc43_6 hw_ge (by positivity) hc43.le)
      exact (div_le_div₀ (by norm_num) hba_diff (by positivity) hden).trans_eq (by ring)
    have htt_le : (tt_log L : ℝ) ≤ (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) := by
      have htt := tt_log_ge_34 hL; have hsq : 1 ≤ tq_sqrt L := by have : 2 ^ 32 ≤ L := hL; dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
      exact_mod_cast (by nlinarith : tt_log L ≤ tt_log L ^ 2 * tq_sqrt L)
    have hrew : ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| =
        |Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)| * ∑ z ∈ Finset.Icc 0 B, K_coarseC c B z hc3 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
      rw [show sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarseC c B z hc3 =
        (Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)) * K_coarseC c B z hc3
        by unfold sumCoarseTC_card; ring, abs_mul, abs_of_nonneg (K_coarseC_nonneg c B z hc3)]
    rw [hrew]
    exact ((mul_le_mul hcoeff hKc (Finset.sum_nonneg fun _ _ => K_coarseC_nonneg c B _ hc3) (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htt_le hL_pos.le) (by norm_num))
  have htri : ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| ≤
      ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab - sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab| +
      ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab - sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab| +
      ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| := by
    simp only [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun z _ => by
      have := abs_sub_le (sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab) (sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarseC c B z hc3)
      have := abs_sub_le (sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab) (sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarseC c B z hc3)
      linarith
  linarith [htri, hs4.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity)), hs5, hs6]

/-- Unconditional `optTvDist` first-passage stabilisation at `((tt_log L)^2 * tq_sqrt L) / L`. -/
theorem odd_c_first_passage_stabilization_tt2_uncond {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ C_m : ℝ, 0 < C_m ∧ 4 ≤ X₀_stab_c c ∧ ∀ x : ℝ, X₀_stab_c c ≤ x →
      let L := Nat.log 2 ⌊x⌋₊; let E := ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)
      passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none ≤ C_m * E ∧
      optTvDist ⌊x⌋₊ (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab))
        (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab)) ≤ C_m * E := by
  classical
  obtain ⟨C_osc, hC_osc_pos, hosc⟩ := syracIterDist_fine_scale_osc_decay tao_twisted_proposition_1_17_uncond 40
  let C_some : ℝ := 1816027 + (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc
  let C_m : ℝ := 50 + 2 * C_some
  have h4 : 4 ≤ X₀_stab_c c := le_trans x0_stab_ge_four (X₀_stab_le_X₀_stab_c c)
  have hsome : ∀ x Y : ℝ, X₀_stab_c c ≤ x → x ^ α_stab ≤ Y → Y ≤ x ^ (α_stab ^ 2) →
      ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, |passDistC c ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - (2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3| ≤
        C_some * (((tt_log (Nat.log 2 ⌊x⌋₊) : ℝ) ^ 2 * (tq_sqrt (Nat.log 2 ⌊x⌋₊) : ℝ)) / (Nat.log 2 ⌊x⌋₊ : ℝ)) := fun x Y hx hlo hhi => by
    have h123 := step123_le_tt2 hc_odd hc3 hx hlo hhi; dsimp only at h123
    have h456 := step456_le_tt2 hc_odd hc3 hC_osc_pos hosc hx hlo hhi; dsimp only at h456
    have htri : ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, |passDistC c ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - (2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3| ≤
        ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, |passDistC c ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - sumCoarseTC_dist c ⌊x⌋₊ ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ (Nat.log 2 ⌊x⌋₊) z hc3 / oddShellWeight Y α_stab| +
        ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, |sumCoarseTC_dist c ⌊x⌋₊ ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ (Nat.log 2 ⌊x⌋₊) z hc3 / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3| := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun z _ => abs_sub_le _ _ _
    dsimp only [C_some]; linarith
  refine ⟨C_m, by positivity, h4, fun x hx => ?_⟩
  set L := Nat.log 2 ⌊x⌋₊; set E := ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)
  have hL := (c_shell_log_facts hx).2.1; have hE_nn : 0 ≤ E := by positivity
  have hY1_hi : x ^ α_stab ≤ x ^ (α_stab ^ 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
  have hnone1 := (passDistC_none_le_inv_L hc_odd hx le_rfl hY1_hi).trans (mul_le_mul_of_nonneg_left (inv_L_le_tt2_div_L hL) (by norm_num))
  have hnone2 := (passDistC_none_le_inv_L hc_odd hx hY1_hi le_rfl).trans (mul_le_mul_of_nonneg_left (inv_L_le_tt2_div_L hL) (by norm_num))
  have hsome1 := hsome x (x ^ α_stab) hx le_rfl hY1_hi; have hsome2 := hsome x (x ^ (α_stab ^ 2)) hx hY1_hi le_rfl
  have hnone_diff : |passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none - passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) none| ≤ 50 * E := by
    have hnn : ∀ Y : ℝ, 0 ≤ passDistC c ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) none := fun Y => Finset.sum_nonneg fun n _ => by split_ifs; exact oddShellPMF_nonneg Y α_stab n; exact le_rfl
    rw [abs_le]; constructor <;> linarith [hnn (x ^ α_stab), hnn (x ^ (α_stab ^ 2))]
  have hsome_diff : ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, |passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z) - passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z)| ≤ 2 * C_some * E := by
    let f1 : ℕ → ℝ := fun z => passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z)
    let f2 : ℕ → ℝ := fun z => passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z)
    let gk : ℕ → ℝ := fun z => (2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3
    exact (Finset.sum_le_sum (fun z _ => show |f1 z - f2 z| ≤ |f1 z - gk z| + |f2 z - gk z| from by have htri := abs_sub_le (f1 z) (gk z) (f2 z); rw [abs_sub_comm (gk z) (f2 z)] at htri; exact htri)).trans (by rw [Finset.sum_add_distrib]; linarith only [hsome1, hsome2])
  refine ⟨hnone1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_m, C_some]; linarith [show (0 : ℝ) ≤ (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc by positivity]) hE_nn), by unfold optTvDist; exact (add_le_add hnone_diff hsome_diff).trans_eq (by dsimp only [C_m]; ring)⟩

/-! ## 3. Parameterised One-Step & Iterated Window Recursion (`4 / 9` and `1 / 2 - η`) -/

/-- Unconditional first-passage stabilisation at concrete exponent `c_stab = 4 / 9`. -/
theorem odd_c_first_passage_stabilization_four_ninths_uncond {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ C_tot : ℝ, 0 < C_tot ∧ 4 ≤ X₀_stab_c c ∧ ∀ x : ℝ, X₀_stab_c c ≤ x →
      passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none ≤ C_tot * (Real.log x) ^ (-(4 / 9 : ℝ)) ∧
      optTvDist ⌊x⌋₊ (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab)) (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab)) ≤ C_tot * (Real.log x) ^ (-(4 / 9 : ℝ)) := by
  obtain ⟨C_m, hCm, h4, hstab⟩ := odd_c_first_passage_stabilization_tt2_uncond hc_odd hc3
  refine ⟨C_m * (2 ^ 16 : ℝ), by positivity, h4, fun x hx => ?_⟩
  have htt := tt_log_sq_mul_tq_sqrt_div_le_four_ninths (le_trans (X₀_stab_le_X₀_stab_c c) hx); dsimp only at htt
  have hs := hstab x hx; dsimp only at hs; have hm := mul_le_mul_of_nonneg_left htt hCm.le
  exact ⟨hs.1.trans (hm.trans_eq (by ring)), hs.2.trans (hm.trans_eq (by ring))⟩

/-- Unconditional first-passage stabilisation at every exponent `c_stab = 1 / 2 - η`, `η ∈ (0, 1 / 2)`. -/
theorem odd_c_first_passage_stabilization_half_minus_eta_uncond {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ C_tot : ℝ, 0 < C_tot ∧ 4 ≤ X₀_stab_c c ∧ ∀ x : ℝ, X₀_stab_c c ≤ x →
      passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none ≤ C_tot * (Real.log x) ^ (-(1 / 2 - η)) ∧
      optTvDist ⌊x⌋₊ (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab)) (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab)) ≤ C_tot * (Real.log x) ^ (-(1 / 2 - η)) := by
  obtain ⟨C_m, hCm, h4, hstab⟩ := odd_c_first_passage_stabilization_tt2_uncond hc_odd hc3
  obtain ⟨C_η, hCη, htt_fn⟩ := tt_log_sq_mul_tq_sqrt_div_le_gen hη0 hη1
  refine ⟨C_m * C_η, by positivity, h4, fun x hx => ?_⟩
  have htt := htt_fn x (le_trans (X₀_stab_le_X₀_stab_c c) hx); dsimp only at htt
  have hs := hstab x hx; dsimp only at hs; have hm := mul_le_mul_of_nonneg_left htt hCm.le
  exact ⟨hs.1.trans (hm.trans_eq (by ring)), hs.2.trans (hm.trans_eq (by ring))⟩

/-- One-step recursion upgrade from any `optTvDist` stabilisation bound at exponent `c_s`. -/
theorem odd_c_one_step_recursion_of_optTvDist {c : ℕ} {c_s Cs Xs : ℝ} (hCs : 0 < Cs) (hXs4 : 4 ≤ Xs)
    (hstab : ∀ x : ℝ, Xs ≤ x → optTvDist ⌊x⌋₊ (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab)) (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab)) ≤ Cs * (Real.log x) ^ (-c_s)) :
    0 < Cs ∧ 4 ≤ Xs ∧ ∀ x : ℝ, Xs ≤ x → ∀ N0 : ℕ, 1 ≤ N0 → (N0 : ℝ) ≤ x → pWinC c N0 (x ^ (α_stab ^ 2)) ≤ pWinC c N0 (x ^ α_stab) + Cs * (Real.log x) ^ (-c_s) := by
  classical
  refine ⟨hCs, hXs4, fun x hx N0 _hN0 hN0x => ?_⟩
  set B := ⌊x⌋₊; have hNB : N0 ≤ B := Nat.le_floor hN0x
  have hY2 := pWinC_passOptC_identity c N0 B hNB (x ^ (α_stab ^ 2)); have hY1 := pWinC_passOptC_identity c N0 B hNB (x ^ α_stab)
  let P₁ := passDistC c B (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab); let P₂ := passDistC c B (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab)
  let bad : ℕ → Prop := fun z => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] z
  have hsum_diff : (∑ z ∈ Finset.Icc 0 B, if bad z then P₂ (some z) else 0) - (∑ z ∈ Finset.Icc 0 B, if bad z then P₁ (some z) else 0) ≤ ∑ z ∈ Finset.Icc 0 B, |P₁ (some z) - P₂ (some z)| := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun z _ => ?_
    by_cases hbz : bad z <;> simp only [hbz, ↓reduceIte, sub_self]; · rw [abs_sub_comm]; exact le_abs_self _
    · exact abs_nonneg _
  have htv := hstab x hx; unfold optTvDist at htv; linarith [show P₂ none - P₁ none ≤ |P₁ none - P₂ none| by rw [abs_sub_comm]; exact le_abs_self _]

/-- Iterated log-window bound from any one-step recursion at exponent `c_s > 0`. -/
theorem odd_c_iterated_window_bound_of_one_step {c : ℕ} (hc_odd : c % 2 = 1) {c_s Cs Xs : ℝ} (hc_s : 0 < c_s) (hCs : 0 < Cs)
    (hstep : ∀ x : ℝ, Xs ≤ x → ∀ N0 : ℕ, 1 ≤ N0 → (N0 : ℝ) ≤ x → pWinC c N0 (x ^ (α_stab ^ 2)) ≤ pWinC c N0 (x ^ α_stab) + Cs * (Real.log x) ^ (-c_s)) :
    let K1 : ℝ := 2 * Cs / (1 - α_stab ^ (-c_s))
    0 < K1 ∧ ∀ (N0 : ℕ), 1 ≤ N0 → ∀ (v : ℝ), 0 < v → max Y_dom_stab Xs ≤ Real.exp v → (N0 : ℝ) ≤ Real.exp v → ∀ (y : ℝ), (Real.exp v) ^ α_stab ≤ y →
        ∃ x1 : ℝ, Real.exp v ≤ x1 ∧ x1 < (Real.exp v) ^ α_stab ∧ pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * (Real.log x1) ^ (-c_s) ∧
          pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * v ^ (-c_s) ∧ ∀ B : ℝ, (∀ ℓ ∈ Finset.Icc (Nat.log 2 ⌈x1 ^ α_stab⌉₊) (Nat.log 2 ⌈(x1 ^ α_stab) ^ α_stab⌉₊), eC c N0 (ℓ + 1) ≤ B) → pWinC c N0 y ≤ C_dom_stab * B + K1 * v ^ (-c_s) := by
  have ha : 0 < α_stab := by norm_num [α_stab]
  have ha1 : 1 < α_stab := by norm_num [α_stab]
  set r : ℝ := α_stab ^ (-c_s); have hr0 : 0 < r := Real.rpow_pos_of_pos ha _; have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha1 (neg_neg_of_pos hc_s)
  let K1 : ℝ := 2 * Cs / (1 - r); refine ⟨div_pos (by linarith) (by linarith), fun N0 hN0 v hv hmax hN0v y hy => ?_⟩
  have hX1 : 1 < Real.exp v := Real.one_lt_exp_iff.mpr hv
  obtain ⟨J, x1, hx1lo, hx1hi, hyx⟩ := represent_alpha_stab (Real.exp v) y hX1 hy
  have hx1_gt1 : 1 < x1 := lt_of_lt_of_le hX1 hx1lo; have hx1_pos : 0 < x1 := by linarith
  have hiter : ∀ k : ℕ, pWinC c N0 (x1 ^ (α_stab ^ (k + 1))) ≤ pWinC c N0 (x1 ^ α_stab) + ∑ j ∈ Finset.range k, Cs * (Real.log (x1 ^ (α_stab ^ j))) ^ (-c_s) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      set xk := x1 ^ (α_stab ^ k); have hxk : x1 ≤ xk := by simpa using Real.rpow_le_rpow_of_exponent_le hx1_gt1.le (one_le_pow₀ ha1.le (n := k))
      have hst := hstep xk ((le_trans (le_max_right Y_dom_stab Xs) (hmax.trans hx1lo)).trans hxk) N0 hN0 ((hN0v.trans hx1lo).trans hxk)
      rw [show xk ^ α_stab = x1 ^ (α_stab ^ (k + 1)) by dsimp only [xk]; rw [← Real.rpow_mul hx1_pos.le, pow_succ],
          show xk ^ (α_stab ^ 2) = x1 ^ (α_stab ^ (k + 2)) by dsimp only [xk]; rw [← Real.rpow_mul hx1_pos.le, pow_add]] at hst
      rw [Finset.sum_range_succ]; linarith
  have hlx1 : 0 < Real.log x1 := Real.log_pos hx1_gt1
  have hsum_err : ∑ j ∈ Finset.range J, Cs * (Real.log (x1 ^ (α_stab ^ j))) ^ (-c_s) ≤ K1 * (Real.log x1) ^ (-c_s) := by
    have hterm : ∀ j : ℕ, (Real.log (x1 ^ (α_stab ^ j))) ^ (-c_s) = (Real.log x1) ^ (-c_s) * r ^ j := fun j => by
      rw [Real.log_rpow hx1_pos, Real.mul_rpow (pow_nonneg ha.le j) hlx1.le, mul_comm]; congr 1
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, mul_comm (j : ℝ), Real.rpow_mul ha.le, Real.rpow_natCast]
    have hgeom : ∑ j ∈ Finset.range J, r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr1.ne, show (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) by rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le J]) (by linarith)
    calc _ = Cs * (Real.log x1) ^ (-c_s) * ∑ j ∈ Finset.range J, r ^ j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hterm j]; ring
      _ ≤ Cs * (Real.log x1) ^ (-c_s) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hCs.le (Real.rpow_nonneg hlx1.le _))
      _ ≤ K1 * (Real.log x1) ^ (-c_s) := by
          dsimp only [K1]; have hbase : 0 ≤ Cs * (Real.log x1) ^ (-c_s) / (1 - r) := div_nonneg (mul_nonneg hCs.le (Real.rpow_nonneg hlx1.le _)) (by linarith)
          linarith [show Cs * (Real.log x1) ^ (-c_s) * (1 / (1 - r)) = Cs * (Real.log x1) ^ (-c_s) / (1 - r) by ring, show 2 * Cs / (1 - r) * (Real.log x1) ^ (-c_s) = 2 * (Cs * (Real.log x1) ^ (-c_s) / (1 - r)) by ring]
  have hbound_lx1 : pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * (Real.log x1) ^ (-c_s) := by rw [hyx]; exact (hiter J).trans (add_le_add le_rfl hsum_err)
  have hbound_v : pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * v ^ (-c_s) := hbound_lx1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hv (by rw [← Real.log_exp v]; exact Real.log_le_log (Real.exp_pos v) hx1lo) (neg_nonpos.mpr hc_s.le)) (div_pos (by linarith) (by linarith)).le))
  refine ⟨x1, hx1lo, hx1hi, hbound_lx1, hbound_v, fun B hB => hbound_v.trans (add_le_add (pWinC_le_dyadic_blocks hc_odd N0 hN0 (x1 ^ α_stab)
    (le_trans (le_max_left Y_dom_stab Xs) (hmax.trans (hx1lo.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx1_gt1.le ha1.le)))) B hB) le_rfl)⟩

/-- Unconditional iterated log-window bound at concrete exponent `c_s = 4 / 9`. -/
theorem odd_c_unconditional_iterated_window_bound_four_ninths {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ (Cs Xs : ℝ), 0 < Cs ∧ 4 ≤ Xs ∧ let K1 : ℝ := 2 * Cs / (1 - α_stab ^ (-(4 / 9 : ℝ)))
      0 < K1 ∧ ∀ (N0 : ℕ), 1 ≤ N0 → ∀ (v : ℝ), 0 < v → max Y_dom_stab Xs ≤ Real.exp v → (N0 : ℝ) ≤ Real.exp v → ∀ (y : ℝ), (Real.exp v) ^ α_stab ≤ y →
        ∃ x1 : ℝ, Real.exp v ≤ x1 ∧ x1 < (Real.exp v) ^ α_stab ∧ pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * (Real.log x1) ^ (-(4 / 9 : ℝ)) ∧
          pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * v ^ (-(4 / 9 : ℝ)) ∧ ∀ B : ℝ, (∀ ℓ ∈ Finset.Icc (Nat.log 2 ⌈x1 ^ α_stab⌉₊) (Nat.log 2 ⌈(x1 ^ α_stab) ^ α_stab⌉₊), eC c N0 (ℓ + 1) ≤ B) → pWinC c N0 y ≤ C_dom_stab * B + K1 * v ^ (-(4 / 9 : ℝ)) := by
  obtain ⟨Cs, hCs, h4, hstab⟩ := odd_c_first_passage_stabilization_four_ninths_uncond hc_odd hc3
  exact ⟨Cs, X₀_stab_c c, hCs, h4, odd_c_iterated_window_bound_of_one_step hc_odd (by norm_num) hCs (odd_c_one_step_recursion_of_optTvDist hCs h4 (fun x hx => (hstab x hx).2)).2.2⟩

/-- Unconditional iterated log-window bound at every exponent `c_s = 1 / 2 - η`, `η ∈ (0, 1 / 2)`. -/
theorem odd_c_unconditional_iterated_window_bound_half_minus_eta {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ (Cs Xs : ℝ), 0 < Cs ∧ 4 ≤ Xs ∧ let K1 : ℝ := 2 * Cs / (1 - α_stab ^ (-(1 / 2 - η)))
      0 < K1 ∧ ∀ (N0 : ℕ), 1 ≤ N0 → ∀ (v : ℝ), 0 < v → max Y_dom_stab Xs ≤ Real.exp v → (N0 : ℝ) ≤ Real.exp v → ∀ (y : ℝ), (Real.exp v) ^ α_stab ≤ y →
        ∃ x1 : ℝ, Real.exp v ≤ x1 ∧ x1 < (Real.exp v) ^ α_stab ∧ pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * (Real.log x1) ^ (-(1 / 2 - η)) ∧
          pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * v ^ (-(1 / 2 - η)) ∧ ∀ B : ℝ, (∀ ℓ ∈ Finset.Icc (Nat.log 2 ⌈x1 ^ α_stab⌉₊) (Nat.log 2 ⌈(x1 ^ α_stab) ^ α_stab⌉₊), eC c N0 (ℓ + 1) ≤ B) → pWinC c N0 y ≤ C_dom_stab * B + K1 * v ^ (-(1 / 2 - η)) := by
  obtain ⟨Cs, hCs, h4, hstab⟩ := odd_c_first_passage_stabilization_half_minus_eta_uncond hc_odd hc3 hη0 hη1
  exact ⟨Cs, X₀_stab_c c, hCs, h4, odd_c_iterated_window_bound_of_one_step hc_odd (by linarith) hCs (odd_c_one_step_recursion_of_optTvDist hCs h4 (fun x hx => (hstab x hx).2)).2.2⟩

end
end PostTaoBridge.OddCTightHalfExponentRecursionBase

/- APAF Bioinformatics | OddCTightHalfExponentRecursionBase.lean | Approved | 2026-12-30 -/
