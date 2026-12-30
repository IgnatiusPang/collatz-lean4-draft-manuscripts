/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PostTaoBridge.OddCTwistedFixedSumDFTBase
import PostTaoBridge.OddCFirstPassageStabilizationMainCore
import PostTaoBridge.OddCUnconditionalOneStepRecursionCore
import PostTaoBridge.OddCUnconditionalTopTransferBase
import PostTaoBridge.OddCUnconditionalTopTransferShellBase

/-!
# Odd-`c` Unconditional Top-Transfer Theorem (`PT #330`, Wave 104)

Eliminates Nashida's `NDM2Bounds` unconditionally (`0` custom axioms, zero Rhin, zero Mazur,
zero `MeasureTheory`, zero `sorryAx`, zero `native_decide`, zero `maxHeartbeats`) for all odd
`c ≥ 1` with `3 ∤ c` and all `A : ℕ` with `1 ≤ A`.

Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`),
Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`),
Lech Mazur (`aiXiv:2609.01706`), Jaan Allikvere (`doi:10.5281/zenodo.21499244`),
Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`), Terence Tao (`arXiv:1909.03562`).
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCUnconditionalTopTransferCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageShellBadTailCore PostTaoBridge.OddCFirstPassageNoneTailCore
open PostTaoBridge.OddCFirstPassageCoarseCouplingCore
open PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore
open PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore
open PostTaoBridge.OddCFirstPassageStabilizationMainCore
open PostTaoBridge.OddCTwistedProposition117Core PostTaoBridge.OddCTwistedFixedSumDFTBase
open PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCShaikMazurTwoPieceStitchCore PostTaoBridge.OddCUnconditionalOneStepRecursionCore
open PostTaoBridge.OddCUnconditionalTopTransferBase
open PostTaoBridge.OddCUnconditionalTopTransferShellBase

noncomputable section

private lemma mul_le_mul_add_abs {w a b : ℝ} (hw : 0 ≤ w) : w * a ≤ w * b + w * |a - b| := by
  have h : a ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
  calc w * a ≤ w * (b + |a - b|) := mul_le_mul_of_nonneg_left h hw
    _ = w * b + w * |a - b| := mul_add w b |a - b|

private lemma dyadOdd_err_slice_le {A c B L k_c m' Q S : ℕ} {C_d : ℝ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hL : 2 ^ 32 ≤ L) (hL_def : L = Nat.log 2 B)
    (hc_L : 5000 * (Nat.log 2 c + 1) ≤ L)
    (hgap : Nat.log 2 c + 1 + dJA A L + 2 * dPA A L + 30 ≤ L / 2000)
    (hkm : k_c ≤ m') (hm_hi : m' ≤ tM_max L)
    (hdec_pt :
      have := neZero_three_pow m'; have := neZero_three_pow k_c
      ∑ w : ZMod (3 ^ m'), |geomPairProb m' S w - (1 / 3 : ℝ) ^ (m' - k_c) *
          ∑ u ∈ Finset.range (S + 1), negBinProb (m' - k_c) (S - u) *
            geomPairProb k_c u (projMod3Pow m' k_c hkm w)| ≤
        C_d * ((m' - k_c : ℕ) : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ (pDegA A)) + 2 * (9 / 10 : ℝ) ^ Q) :
    letI := neZero_three_pow m'; letI := neZero_three_pow k_c
    ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3,
        4 * ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) *
          |geomPairProb m' S ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))) -
            (1 / 3 : ℝ) ^ (m' - k_c) * ∑ u ∈ Finset.range (S + 1), negBinProb (m' - k_c) (S - u) *
              geomPairProb k_c u (projMod3Pow m' k_c hkm
                ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))))| ≤
      4 * (2 * (2 : ℝ) ^ dJA A L *
        (C_d * ((m' - k_c : ℕ) : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ (pDegA A)) + 2 * (9 / 10 : ℝ) ^ Q)) := by
  subst hL_def
  let := neZero_three_pow m'; let := neZero_three_pow k_c
  let F : ZMod (3 ^ m') → ℝ := fun w =>
    |geomPairProb m' S w - (1 / 3 : ℝ) ^ (m' - k_c) *
      ∑ u ∈ Finset.range (S + 1), negBinProb (m' - k_c) (S - u) * geomPairProb k_c u (projMod3Pow m' k_c hkm w)|
  have hpull : ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3,
      4 * ((3 : ℝ) ^ m' / (zMidOfC c (Nat.log 2 B) z l₁ : ℝ)) *
        F ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c (Nat.log 2 B) z l₁ : ℕ) : ZMod (3 ^ m'))) =
      4 * ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3,
        ((3 : ℝ) ^ m' / (zMidOfC c (Nat.log 2 B) z l₁ : ℝ)) *
          F ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c (Nat.log 2 B) z l₁ : ℕ) : ZMod (3 ^ m'))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hbd := sum_z_l1_zmid_error_A_le hc_odd hc3 hL hc_L hgap hm_hi
    (fun u => F ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u)) (fun _ => abs_nonneg _)
  have hcomp : ∑ u : ZMod (3 ^ m'), F ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u) = ∑ w : ZMod (3 ^ m'), F w :=
    Equiv.sum_comp (mulOddCEquiv (c : ℤ) m' (by omega)).symm F
  rw [hcomp] at hbd
  change ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3,
    4 * ((3 : ℝ) ^ m' / (zMidOfC c (Nat.log 2 B) z l₁ : ℝ)) *
      F ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c (Nat.log 2 B) z l₁ : ℕ) : ZMod (3 ^ m'))) ≤ _
  rw [hpull]
  exact mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left hdec_pt (by positivity))) (by norm_num)

private lemma dyadOdd_bad_card_div_le {A c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ C_hi : ℝ, 0 < C_hi ∧ ∀ (X N0 r : ℕ), X₀_stab_c c ≤ (X : ℝ) ^ (1 / α_stab ^ 2) →
      let x_top : ℝ := (X : ℝ) ^ (1 / α_stab ^ 2); let B := ⌊x_top⌋₊; let L := Nat.log 2 B
      2 ^ 46 ≤ L → Nat.log 2 c + 1 + dJA A L + 2 * dPA A L + 30 ≤ L / 2000 → 2 * A + 30 ≤ tt_log L → dPA A L ≤ L / 4000 → 4 * tk_coarse L + dJA A L + 2 ≤ L →
      Nat.log 2 ⌈(X : ℝ) ^ (1 / α_stab)⌉₊ ≤ r → r ≤ Nat.log 2 X →
      let badZ (z : ℕ) : Prop := ∀ t : ℕ, N0 < (syrOddStepC c)^[t] z
      (((dyadOdd r).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)).card : ℝ) / (2 : ℝ) ^ r ≤
        192 * (∑ z ∈ Finset.Icc 0 B, if badZ z then K_coarseA A c B z hc3 else 0) + C_hi * (L : ℝ) ^ (-(A : ℝ)) := by
  obtain ⟨C_d, hCd, hdec⟩ := geomPairProb_fixed_sum_offset_decouple_l1 tao_twisted_proposition_1_17_uncond (pDegA A)
  set C_hi : ℝ := 1 + 8 * 5 * (8 : ℝ) ^ (A + 25) * ((201 : ℝ) ^ (pDegA A) * C_d + 2)
  refine ⟨C_hi, by positivity, fun X N0 r hx_top hL46 hgap hKA hdP h4k hr0 hr1 => ?_⟩
  set x_top : ℝ := (X : ℝ) ^ (1 / α_stab ^ 2); set B := ⌊x_top⌋₊; set L := Nat.log 2 B; set k_c := tk_coarse L; set M := tM_max L; set Q := 4 * M + 1
  have hL : 2 ^ 32 ≤ L := le_trans (by decide : 2 ^ 32 ≤ 2 ^ 46) hL46
  have h4 : (4 : ℝ) ≤ X₀_stab := by dsimp [X₀_stab]; exact (by norm_num : (4 : ℝ) = 2 ^ (2 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have hx0 : X₀_stab ≤ x_top := (X₀_stab_le_X₀_stab_c c).trans hx_top; have hx_pos : 0 < x_top := by linarith
  have hX_pos : (0 : ℝ) < X := by
    by_contra h
    have hX0 : X = 0 := by exact_mod_cast (not_lt.mp h).antisymm (Nat.cast_nonneg X)
    have hx0' : x_top = 0 := by simp [x_top, hX0, α_stab]
    linarith
  have hX_eq : (X : ℝ) = x_top ^ (α_stab ^ 2) := by
    dsimp [x_top]; rw [← Real.rpow_mul hX_pos.le]
    have : (1 / α_stab ^ 2) * (α_stab ^ 2) = 1 := by norm_num [α_stab]
    rw [this, Real.rpow_one]
  have hys_eq : (X : ℝ) ^ (1 / α_stab) = x_top ^ α_stab := by
    dsimp [x_top]; rw [← Real.rpow_mul hX_pos.le]
    have : (1 / α_stab ^ 2) * α_stab = 1 / α_stab := by norm_num [α_stab]
    rw [this]
  obtain ⟨hc_L, _, _, _⟩ := c_shell_log_facts hx_top
  have hB_pos : 1 ≤ B := by
    have := (two_pow_32_shell_facts hx0 le_rfl (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab]))).2.1
    omega
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hBlt : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hM_le : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
  have hM_ge4 : L ≤ 4 * M := by have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); dsimp [M, tM_max]; omega
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h2r_hi : 2 ^ r ≤ X := (Nat.pow_le_pow_right (by decide) hr1).trans (Nat.pow_log_le_self 2 (by exact_mod_cast hX_pos.ne'))
  have h2r_lo_r : x_top ^ α_stab / 2 < (2 : ℝ) ^ r := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌈(X : ℝ) ^ (1 / α_stab)⌉₊
    have h2_n : ⌈(X : ℝ) ^ (1 / α_stab)⌉₊ < 2 ^ (r + 1) :=
      h1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hr0))
    have h2 : (X : ℝ) ^ (1 / α_stab) < (2 : ℝ) ^ (r + 1) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast h2_n)
    rw [hys_eq, pow_succ'] at h2; linarith
  have h4r_sq : 2 ^ (L / 50) * B ^ 2 ≤ 4 * (2 ^ r) ^ 2 := by
    have h := two_pow_L50_B_sq_le_sq hL h2L hBlt (Nat.floor_le hx_pos.le) (by linarith : x_top ^ α_stab ≤ 2 * (2 : ℝ) ^ r)
    have h' : (2 : ℝ) ^ (L / 50) * (B : ℝ) ^ 2 ≤ 4 * ((2 : ℝ) ^ r) ^ 2 := h.trans_eq (by ring)
    exact_mod_cast h'
  have hr_ge_L : L + 1 ≤ r := by
    have hL2 : ((L + 2 : ℕ) : ℝ) ≤ (L : ℝ) * (51 / 50) := by
      have : (2 ^ 32 : ℝ) ≤ L := by exact_mod_cast hL
      push_cast; linarith
    have hpow2 : (2 : ℝ) ^ (L + 2) ≤ 2 * (2 : ℝ) ^ r := calc
      (2 : ℝ) ^ (L + 2) = (2 : ℝ) ^ ((L + 2 : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL2
      _ = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := by dsimp [α_stab]; rw [Real.rpow_mul (by norm_num)]
      _ ≤ x_top ^ α_stab := Real.rpow_le_rpow (by positivity) (by rw [Real.rpow_natCast]; exact (by exact_mod_cast h2L : (2 : ℝ) ^ L ≤ B).trans (Nat.floor_le hx_pos.le)) (by norm_num [α_stab])
      _ ≤ 2 * (2 : ℝ) ^ r := by linarith
    have hnat : 2 ^ (L + 1) ≤ 2 ^ r := by exact_mod_cast (by rw [pow_succ'] at hpow2; linarith : (2 : ℝ) ^ (L + 1) ≤ (2 : ℝ) ^ r)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hnat
  let BadT := (dyadOdd r).filter (fun n => ¬ TrajTupleGoodA A L (syrHalvingTupleC c M n))
  let badZ (z : ℕ) : Prop := ∀ t : ℕ, N0 < (syrOddStepC c)^[t] z
  have hbad_div : (BadT.card : ℝ) / (2 : ℝ) ^ r ≤ (L : ℝ) ^ (-(A : ℝ)) :=
    dyadOdd_badT_div_le hc_odd hL46 hKA hdP hr_ge_L
  have hgood_split : ((dyadOdd r).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)).card ≤ BadT.card + ∑ z ∈ Finset.Icc 0 B, if badZ z then ((dyadOdd r).filter (fun n => TrajTupleGoodA A L (syrHalvingTupleC c M n) ∧ passOptC c B n = some z)).card else 0 := by
    have hhit_M : ∀ n ∈ dyadOdd r, TrajTupleGoodA A L (syrHalvingTupleC c M n) → (syrOddStepC c)^[M] n ≤ B := fun n hn htg =>
      hit_M_le_B hL46 rfl hc_L hx_pos hX_eq h2L hBlt ((Nat.lt_floor_add_one x_top).trans_le (by exact_mod_cast hBlt))
        ((Nat.pow_pos (n := r) (by decide : 0 < 2)).trans_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1)
        ((Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2.trans_le (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 h2r_hi)) htg
    let fZ (z : ℕ) := if badZ z then (dyadOdd r).filter (fun n => TrajTupleGoodA A L (syrHalvingTupleC c M n) ∧ passOptC c B n = some z) else ∅
    have hcov : (dyadOdd r).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n) ⊆ BadT ∪ (Finset.Icc 0 B).biUnion fZ := fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hnd, hbn⟩; by_cases htg : TrajTupleGoodA A L (syrHalvingTupleC c M n)
      · refine Finset.mem_union.mpr (Or.inr ?_)
        cases hp : passOptC c B n with
        | none => exact absurd (hhit_M n hnd htg) (not_le_of_gt (by have := (passOptC_eq_none_iff c B n).mp hp; exact not_le.mp fun h => this ⟨M, h⟩))
        | some z =>
          obtain ⟨hex, ht_eq, hzB, _⟩ := passOptC_eq_some_find hp
          exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hzB⟩, by simp [fZ, show badZ z from fun t => by rw [← ht_eq, ← Function.iterate_add_apply]; exact hbn (t + Nat.find hex), hnd, htg, hp]⟩
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hnd, htg⟩))
    exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => by by_cases h : badZ z <;> simp [fZ, h])) _))
  have hgood_z : ∀ z ∈ Finset.Icc 0 B, (((dyadOdd r).filter (fun n => TrajTupleGoodA A L (syrHalvingTupleC c M n) ∧ passOptC c B n = some z)).card : ℝ) / (2 : ℝ) ^ r ≤
      ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), ∑ S ∈ pinSet L r (zMidOfC c L z l₁) m',
        4 * ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (have := neZero_three_pow m'; geomPairProb m' S ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')))) := fun z _ => by
    let Pz := (GoodCoarseA A c B z hc3).sigma fun l₁ => (Finset.Icc (k_c + 1) (M - k_c)).sigma fun m' => (pinSet L r (zMidOfC c L z l₁) m').sigma fun S => (boundedLists m' (tK_sum L)).filter fun l₂ => (have := neZero_three_pow m'; syracIterOffset (halfMod3Pow m') l₂ = (mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) ∧ l₂.sum = S)
    have hmap : (((dyadOdd r).filter (fun n => TrajTupleGoodA A L (syrHalvingTupleC c M n) ∧ passOptC c B n = some z)).card : ℝ) ≤ ∑ p ∈ Pz, (4 * ((3 : ℝ) ^ p.2.1 / (zMidOfC c L z p.1 : ℝ)) * (1 / 2 : ℝ) ^ p.2.2.2.sum) * (2 : ℝ) ^ r := by
      let Hit := (dyadOdd r).filter (fun n => TrajTupleGoodA A L (syrHalvingTupleC c M n) ∧ passOptC c B n = some z)
      have hex_p : ∀ n ∈ Hit, ∃ p ∈ Pz, n = nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2.2 ∧ 1 ≤ 4 * ((3 : ℝ) ^ p.2.1 / (zMidOfC c L z p.1 : ℝ)) * (1 / 2 : ℝ) ^ p.2.2.2.sum * (2 : ℝ) ^ r := fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hnd, htg, hpass⟩; rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hnd).1 with ⟨hn_lo, hn_hi⟩
        have hn_odd : n % 2 = 1 := (Finset.mem_filter.mp hnd).2; have hn_pos : 1 ≤ n := (Nat.pow_pos (n := r) (by decide : 0 < 2)).trans_le hn_lo
        obtain ⟨hex, ht_eq, hz_le, ht_min⟩ := passOptC_eq_some_find hpass; let t := Nat.find hex
        have ht_le_M : t ≤ M := Nat.find_min' hex (hit_M_le_B hL46 rfl hc_L hx_pos hX_eq h2L hBlt ((Nat.lt_floor_add_one x_top).trans_le (by exact_mod_cast hBlt)) hn_pos (hn_hi.trans_le (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 h2r_hi)) htg)
        have ht_ne0 : t ≠ 0 := by
          intro h0; have hnz : n = z := by simpa [t, h0] using ht_eq
          have : 2 ^ (L + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr_ge_L
          omega
        have ht_ge : 2 * k_c + 1 ≤ t := by
          by_contra hle; have hst := htg.2.2.2.1 t (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ht_ne0, by omega⟩)
          have htk : (syrHalvingTupleC c M n).take t = syrHalvingTupleC c t n := by rw [show M = t + (M - t) by omega, syrHalvingTupleC_add]; have hlen := syrHalvingTupleC_length c t n; rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
          rw [htk] at hst; have hfwd := forward_syracuse_scaled_eq_odd_c c t n hn_pos; rw [ht_eq] at hfwd
          have h3n : 3 ^ t * n ≤ 2 ^ (2 * t + 2 * tDelta_1 L) * B :=
            (Nat.le_add_right _ _ |>.trans_eq hfwd.symm).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hst) hz_le)
          have hsq_t : (3 ^ t) ^ 2 * (2 ^ (L / 50) * B ^ 2) ≤ (3 ^ t) ^ 2 * (2 ^ (t + 4 * tDelta_1 L + 2) * B ^ 2) := calc
            (3 ^ t) ^ 2 * (2 ^ (L / 50) * B ^ 2) ≤ (3 ^ t) ^ 2 * (4 * n ^ 2) := Nat.mul_le_mul_left _ (h4r_sq.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hn_lo 2)))
            _ = 4 * (3 ^ t * n) ^ 2 := by ring
            _ ≤ 4 * (2 ^ (2 * t + 2 * tDelta_1 L) * B) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h3n 2)
            _ = 4 * ((2 ^ (2 * t)) ^ 2 * 2 ^ (4 * tDelta_1 L) * B ^ 2) := by
                rw [mul_pow, pow_add, mul_pow, show (2 ^ (2 * tDelta_1 L)) ^ 2 = 2 ^ (4 * tDelta_1 L) by rw [← pow_mul]; congr 1; ring]
            _ ≤ 4 * (((3 ^ t) ^ 2 * 2 ^ t) * 2 ^ (4 * tDelta_1 L) * B ^ 2) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nat_two_sq_pow_le t)))
            _ = (3 ^ t) ^ 2 * (2 ^ (t + 4 * tDelta_1 L + 2) * B ^ 2) := by rw [pow_add, pow_add]; ring
          have hpow := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
            (Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left hsq_t (by positivity)) (by positivity))
          have := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L); have := Nat.mul_div_le L 800
          have := tDelta_1_le_div_800 hL; have := Nat.mul_div_le L 200; dsimp [k_c, tk_coarse] at *; omega
        set m' := t - k_c
        have hcf := htg.2.2.2.2 t (Finset.mem_Icc.mpr ⟨ht_ge, ht_le_M⟩)
        set u_mid := (syrOddStepC c)^[m'] n with hu_mid_def
        set l₂ := (syrHalvingTupleC c m' n).reverse
        set l₁ := (syrHalvingTupleC c k_c u_mid).reverse
        have hcg : CoarseTupleGoodA A L l₁ := by
          have : ((syrHalvingTupleC c M n).drop m').take k_c = syrHalvingTupleC c k_c u_mid := by
            have h1 := syrHalvingTupleC_length c m' n; have h2 := syrHalvingTupleC_length c k_c u_mid
            rw [show M = m' + (M - m') by omega, syrHalvingTupleC_add, List.drop_append_of_le_length h1.ge, List.drop_eq_nil_of_le h1.le, List.nil_append, show M - m' = k_c + (M - t) by omega, syrHalvingTupleC_add, List.take_append_of_le_length h2.ge, List.take_of_length_le h2.le]
          simpa [l₁, this, m', k_c] using hcf.1
        have hfg : FineTupleGoodA A L m' l₂ := by
          have : (syrHalvingTupleC c M n).take m' = syrHalvingTupleC c m' n := by have h1 := syrHalvingTupleC_length c m' n; rw [show M = m' + (M - m') by omega, syrHalvingTupleC_add, List.take_append_of_le_length h1.ge, List.take_of_length_le h1.le]
          simpa [l₂, this, m', k_c] using hcf.2
        have hjump_B : 3 * B < 2 ^ dJA A L * z := by
          have hfwd1 := forward_syracuse_scaled_eq_odd_c c 1 ((syrOddStepC c)^[t - 1] n) (syrOddStepC_iter_pos hn_pos)
          rw [show (syrOddStepC c)^[1] ((syrOddStepC c)^[t - 1] n) = z by rw [← Function.iterate_add_apply, show 1 + (t - 1) = t by omega]; exact ht_eq, show (syrHalvingTupleC c 1 ((syrOddStepC c)^[t - 1] n)).sum = v2 (3 * (syrOddStepC c)^[t - 1] n + c) by simp [syrHalvingTupleC]] at hfwd1
          have hv_mem : v2 (3 * (syrOddStepC c)^[t - 1] n + c) ∈ syrHalvingTupleC c M n := by
            rw [← syrHalvingTupleC_getElem c M (t - 1) n (by omega)]; exact List.getElem_mem _
          exact (Nat.mul_lt_mul_of_pos_left (ht_min (t - 1) (by omega)) (by decide)).trans_le ((by rw [pow_one] at hfwd1; omega : 3 * (syrOddStepC c)^[t - 1] n ≤ _).trans (Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide) (htg.2.1 _ hv_mem))))
        have hz_pos : 1 ≤ z := by by_contra h0; rw [show z = 0 by omega, mul_zero] at hjump_B; omega
        have hkc_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
        have hu_pos : 1 ≤ u_mid := syrOddStepC_iter_pos hn_pos
        have hu_odd : u_mid % 2 = 1 := syrOddStepC_iter_odd hn_pos hn_odd
        have hkc_it : (syrOddStepC c)^[k_c] u_mid = z := by
          rw [hu_mid_def, ← Function.iterate_add_apply, Nat.add_sub_of_le (by omega : k_c ≤ t)]; exact ht_eq
        obtain ⟨hmod_kc, hzm_eq⟩ := syr_backward_step_data hc_odd hc3 hkc_pos hz_pos
          (by rw [← ht_eq]; exact syrOddStepC_iter_odd hn_pos hn_odd) hu_pos hu_odd hcg.1 hcg.2.1 rfl hkc_it
        change u_mid = zMidOfC c L z l₁ at hzm_eq
        have hcv : CoarseValidA A c B z hc3 l₁ := ⟨hz_pos, hz_le, by rw [← ht_eq]; exact syrOddStepC_iter_odd hn_pos hn_odd, hjump_B, hcg, hmod_kc, fun j hj => by
          rw [← hzm_eq, hu_mid_def, ← Function.iterate_add_apply]
          have hj' : j < k_c := hj
          have hjm : j + m' < t := by omega
          exact ht_min (j + m') hjm⟩
        have hzp := coarseValidA_zMid_props hc_odd hc3 hL hgap hcv
        have hm'_lo : 1 ≤ m' := by have h1 : 2 * k_c + 1 ≤ t := ht_ge; have h2 : m' = t - k_c := rfl; omega
        have hm'_hi : m' ≤ tM_max L := by have h1 : t ≤ M := ht_le_M; have h2 : m' = t - k_c := rfl; dsimp only [M] at h1; omega
        obtain ⟨hmod_m, hn_eq⟩ := syr_backward_step_data hc_odd hc3 hm'_lo hzp.1 hzp.2.1
          hn_pos hn_odd hfg.1 hfg.2.1 rfl (by rw [← hzm_eq, hu_mid_def])
        change n = nBackOfC c (zMidOfC c L z l₁) m' l₂ at hn_eq
        have hfr := fineTupleGoodA_forward hc_odd hc3 hL hgap hcv hm'_lo hm'_hi hfg hmod_m
        have hpin : l₂.sum ∈ pinSet L r (zMidOfC c L z l₁) m' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hfg.2.2.1), ?_, ?_⟩
          · rw [mul_comm (2 ^ r)]
            have h3le := hfr.2.2.2.2.2.2.2.1; rw [← hn_eq] at h3le
            exact (Nat.mul_le_mul_left _ hn_lo).trans h3le
          · have h2le := hfr.2.2.2.2.2.2.1; rw [← hn_eq] at h2le
            exact h2le.trans_lt (by rw [show 2 ^ (r + 2) * 3 ^ m' = 2 * 3 ^ m' * 2 ^ (r + 1) by rw [show r + 2 = (r + 1) + 1 by omega, pow_succ']; ring]; exact Nat.mul_lt_mul_of_pos_left hn_hi (by positivity))
        have hm'_mem : m' ∈ Finset.Icc (k_c + 1) (M - k_c) := Finset.mem_Icc.mpr ⟨by have h1 : 2 * k_c + 1 ≤ t := ht_ge; have h2 : m' = t - k_c := rfl; omega, by have h1 : t ≤ M := ht_le_M; have h2 : m' = t - k_c := rfl; omega⟩
        refine ⟨⟨l₁, m', l₂.sum, l₂⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨(boundedLists_mem_iff k_c (tK_sum L) l₁).mpr ⟨hcg.1, fun x hx => ⟨hcg.2.1 x hx, (List.le_sum_of_mem hx).trans hcg.2.2.1⟩⟩, hcv⟩, Finset.mem_sigma.mpr ⟨hm'_mem, Finset.mem_sigma.mpr ⟨hpin, Finset.mem_filter.mpr ⟨(boundedLists_mem_iff m' (tK_sum L) l₂).mpr ⟨hfg.1, fun x hx => ⟨hfg.2.1 x hx, (List.le_sum_of_mem hx).trans hfg.2.2.1⟩⟩, hmod_m.symm, rfl⟩⟩⟩⟩, hn_eq, ?_⟩
        have h2le := hfr.2.2.2.2.2.2.1; rw [← hn_eq] at h2le
        have h1 : (2 : ℝ) ^ l₂.sum * (zMidOfC c L z l₁ : ℝ) ≤ 4 * (3 : ℝ) ^ m' * (2 : ℝ) ^ r := by exact_mod_cast (h2le.trans (by rw [show 4 * 3 ^ m' * 2 ^ r = 2 * 3 ^ m' * 2 ^ (r + 1) by rw [pow_succ']; ring]; exact Nat.mul_le_mul_left _ hn_hi.le))
        rw [one_div, inv_pow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ l₂.sum), (Nat.cast_pos.mpr hzp.1 : (0 : ℝ) < zMidOfC c L z l₁)]; linarith
      let wt (p : Σ (_ : List ℕ) (_ : ℕ) (_ : ℕ), List ℕ) : ℝ :=
        (4 * ((3 : ℝ) ^ p.2.1 / (zMidOfC c L z p.1 : ℝ)) * (1 / 2 : ℝ) ^ p.2.2.2.sum) * (2 : ℝ) ^ r
      let φ (n : ℕ) : Σ (_ : List ℕ) (_ : ℕ) (_ : ℕ), List ℕ :=
        if h : n ∈ Hit then (hex_p n h).choose else ⟨[], 0, 0, []⟩
      have hinj : Set.InjOn φ (Hit : Set ℕ) := fun n1 h1 n2 h2 heq => by
        have hm1 : n1 ∈ Hit := Finset.mem_coe.mp h1; have hm2 : n2 ∈ Hit := Finset.mem_coe.mp h2
        have s1 := (hex_p n1 hm1).choose_spec.2.1; have s2 := (hex_p n2 hm2).choose_spec.2.1
        dsimp [φ] at heq; rw [dite_eq_left hm1, dite_eq_left hm2] at heq; rw [s1, s2, heq]
      have hsub_img : Hit.image φ ⊆ Pz := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
        dsimp [φ]; rw [dite_eq_left hn]; exact (hex_p n hn).choose_spec.1
      calc (Hit.card : ℝ) = ∑ _n ∈ Hit, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ Hit, wt (φ n) := Finset.sum_le_sum fun n hn => by
            dsimp [wt, φ]; rw [dite_eq_left hn]; exact (hex_p n hn).choose_spec.2.2
        _ = ∑ p ∈ Hit.image φ, wt p := (Finset.sum_image hinj).symm
        _ ≤ ∑ p ∈ Pz, wt p := Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by dsimp [wt]; positivity)
    rw [div_le_iff₀ h2r_pos]; refine hmap.trans_eq ?_; dsimp only [Pz]; rw [Finset.sum_sigma, Finset.sum_mul]; refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.sum_sigma, Finset.sum_mul]; refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.sum_sigma, Finset.sum_mul]; refine Finset.sum_congr rfl fun S hS => ?_
    have hSK : S ≤ tK_sum L := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hS).1)
    dsimp only; rw [← Finset.sum_mul, ← Finset.mul_sum]; congr 1; exact congrArg _ (sum_boundedLists_eq_geomPairProb hSK _)
  let decTerm (z : ℕ) (l₁ : List ℕ) (m' S : ℕ) : ℝ :=
    if hkm : k_c ≤ m' then
      (1 / 3 : ℝ) ^ (m' - k_c) * ∑ u ∈ Finset.range (S + 1), negBinProb (m' - k_c) (S - u) *
        (have := neZero_three_pow m'; have := neZero_three_pow k_c
         geomPairProb k_c u (projMod3Pow m' k_c hkm
           ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')))))
    else 0
  have hmain_z : ∀ z ∈ Finset.Icc 0 B, (∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), ∑ S ∈ pinSet L r (zMidOfC c L z l₁) m', 4 * ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * decTerm z l₁ m' S) ≤ 192 * K_coarseA A c B z hc3 := fun z _ => by
    rw [K_coarseA, Finset.mul_sum]; refine Finset.sum_le_sum fun l₁ hl1 => ?_
    set zm := zMidOfC c L z l₁; have hzm_p : (0 : ℝ) < zm := Nat.cast_pos.mpr (coarseValidA_zMid_props hc_odd hc3 hL hgap (Finset.mem_filter.mp hl1).2).1
    have : NeZero (3 ^ k_c) := neZero_three_pow k_c; let wk := (mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zm : ℕ) : ZMod (3 ^ k_c))
    have hrew : ∀ (m' : ℕ) (hm' : m' ∈ Finset.Icc (k_c + 1) (M - k_c)), ∀ S ∈ pinSet L r zm m', 4 * ((3 : ℝ) ^ m' / zm) * decTerm z l₁ m' S =
        (4 * ((3 : ℝ) ^ k_c / zm)) * ∑ u ∈ Finset.range Q, if u ≤ S then negBinProb (m' - k_c) (S - u) * geomPairProb k_c u wk else 0 := fun m' hm' S hS => by
      have hkm : k_c ≤ m' := by have := (Finset.mem_Icc.mp hm').1; omega
      have hSQ : S + 1 ≤ Q := by
        have hSr := Finset.mem_range.mp (Finset.mem_filter.mp hS).1
        dsimp only [Q, tK_sum, M] at *; omega
      dsimp only [decTerm]; rw [dite_eq_left hkm]
      rw [show (3 : ℝ) ^ m' = (3 : ℝ) ^ (m' - k_c) * (3 : ℝ) ^ k_c by rw [← pow_add, Nat.sub_add_cancel hkm], one_div, inv_pow, ← mul_assoc, show 4 * ((3 : ℝ) ^ (m' - k_c) * (3 : ℝ) ^ k_c / zm) * ((3 : ℝ) ^ (m' - k_c))⁻¹ = 4 * ((3 : ℝ) ^ k_c / zm) by field_simp [(by positivity : (3 : ℝ) ^ (m' - k_c) ≠ 0)]]
      congr 1; rw [← Finset.sum_filter, show (Finset.range Q).filter (· ≤ S) = Finset.range (S + 1) by ext u; simp; omega]
      exact Finset.sum_congr rfl fun u _ => by congr 2; exact projMod3Pow_mulOddCEquiv_symm hc3 hkm zm
    calc _ = ∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), ∑ S ∈ pinSet L r zm m', (4 * ((3 : ℝ) ^ k_c / zm)) * ∑ u ∈ Finset.range Q, if u ≤ S then negBinProb (m' - k_c) (S - u) * geomPairProb k_c u wk else 0 :=
            Finset.sum_congr rfl fun m' hm' => Finset.sum_congr rfl fun S hS => hrew m' hm' S hS
      _ = (4 * ((3 : ℝ) ^ k_c / zm)) * ∑ u ∈ Finset.range Q, geomPairProb k_c u wk * (∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), ∑ S ∈ pinSet L r zm m', if u ≤ S then negBinProb (m' - k_c) (S - u) else 0) := by
            simp_rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_congr rfl fun m' _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
            by_cases hu : u ≤ S <;> simp [hu, mul_comm]
      _ ≤ (4 * ((3 : ℝ) ^ k_c / zm)) * ∑ u ∈ Finset.range Q, geomPairProb k_c u wk * 48 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (by
            let Du : ℝ := (r : ℝ) - Real.logb 2 (zm : ℝ) + (k_c : ℝ) * logTwoThree - (u : ℝ) + 1
            let T : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 M).sigma fun m0 => (Finset.range Q).filter fun d => Du - 2 ≤ (d : ℝ) - (m0 : ℝ) * logTwoThree ∧ (d : ℝ) - (m0 : ℝ) * logTwoThree ≤ Du + 1
            let P_u : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc (k_c + 1) (M - k_c)).sigma fun m' => (pinSet L r zm m').filter (u ≤ ·)
            let sh : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 - k_c, p.2 - u⟩
            have hsh_inj : Set.InjOn sh (P_u : Set (Σ _ : ℕ, ℕ)) := fun p1 h1 p2 h2 heq => by
              have a1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp h1)).1).1
              have b1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp h1)).2).2
              have a2 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp h2)).1).1
              have b2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp h2)).2).2
              rcases p1 with ⟨m1, S1⟩; rcases p2 with ⟨m2, S2⟩
              dsimp only [sh] at heq a1 b1 a2 b2
              have e1 : m1 - k_c = m2 - k_c := congrArg Sigma.fst heq
              have e2 : S1 - u = S2 - u := eq_of_heq (Sigma.mk.inj heq).2
              have em : m1 = m2 := by omega
              have eS : S1 = S2 := by omega
              subst em eS; rfl
            have hsub_T : P_u.image sh ⊆ T := fun q hq => by
              rcases Finset.mem_image.mp hq with ⟨⟨m', S⟩, hp, rfl⟩
              rcases Finset.mem_sigma.mp hp with ⟨hm', hSf⟩
              rcases Finset.mem_filter.mp hSf with ⟨hSp, huS⟩
              rcases Finset.mem_Icc.mp hm' with ⟨hm1, hm2⟩
              rcases Finset.mem_filter.mp hSp with ⟨hSr, hlo, hhi⟩
              dsimp only at hm1 hm2 hSr hlo hhi huS
              have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
              have hlog_eq : ∀ a b : ℕ, Real.logb 2 ((2 : ℝ) ^ a * (3 : ℝ) ^ b) = (a : ℝ) + (b : ℝ) * logTwoThree := fun a b => by rw [Real.logb, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; unfold logTwoThree; field_simp [hl2.ne']
              have hlog_lo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < (2 : ℝ) ^ r * 3 ^ m') (by exact_mod_cast hlo : (2 : ℝ) ^ r * 3 ^ m' ≤ (2 : ℝ) ^ S * zm)
              have hlog_hi := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < (2 : ℝ) ^ S * zm) (by exact_mod_cast hhi : (2 : ℝ) ^ S * zm < (2 : ℝ) ^ (r + 2) * 3 ^ m')
              rw [hlog_eq r m', Real.logb_mul (by positivity) hzm_p.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_lo
              rw [Real.logb_mul (by positivity) hzm_p.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, hlog_eq (r + 2) m'] at hlog_hi
              have h1m : 1 ≤ m' - k_c := Nat.le_sub_of_add_le' hm1
              have h2m : m' - k_c ≤ M := (Nat.sub_le m' k_c).trans (hm2.trans (Nat.sub_le M k_c))
              dsimp only [sh]
              exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨h1m, h2m⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hSr; dsimp only [Q, tK_sum, M] at *; omega), by dsimp only [Du]; rw [Nat.cast_sub huS, Nat.cast_sub (by omega : k_c ≤ m')]; push_cast at hlog_lo hlog_hi; constructor <;> linarith⟩⟩
            have hle_T : ∑ p ∈ P_u, negBinProb (p.1 - k_c) (p.2 - u) ≤ ∑ q ∈ T, negBinProb q.1 q.2 := by
              calc ∑ p ∈ P_u, negBinProb (sh p).1 (sh p).2
                  = ∑ q ∈ P_u.image sh, negBinProb q.1 q.2 := (Finset.sum_image (f := fun q : Σ _ : ℕ, ℕ => negBinProb q.1 q.2) hsh_inj).symm
                _ ≤ ∑ q ∈ T, negBinProb q.1 q.2 := Finset.sum_le_sum_of_subset_of_nonneg hsub_T (fun q _ _ => negBinProb_nonneg q.1 q.2)
            exact (by dsimp [P_u]; rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_filter] : _ = ∑ p ∈ P_u, negBinProb (p.1 - k_c) (p.2 - u)).le.trans (hle_T.trans (by rw [Finset.sum_sigma]; exact negBinRenewalSum_closed_le_48 M Q Du))) (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)) (by positivity)
      _ ≤ 192 * (syracIterDist k_c k_c wk * ((3 : ℝ) ^ k_c / zm)) := by
          rw [← Finset.sum_mul]; linarith [mul_le_mul_of_nonneg_left (sum_geomPairProb_le_syracIterDist k_c Q wk) (by positivity : 0 ≤ 4 * ((3 : ℝ) ^ k_c / zm) * 48)]
  let errTerm (z : ℕ) : ℝ := ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), ∑ S ∈ pinSet L r (zMidOfC c L z l₁) m',
      4 * ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (have := neZero_three_pow m'; |geomPairProb m' S ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))) - decTerm z l₁ m' S|)
  have herr_tot : ∑ z ∈ Finset.Icc 0 B, errTerm z ≤
      (8 * 5 * (8 : ℝ) ^ (A + 25) * ((201 : ℝ) ^ (pDegA A) * C_d + 2)) * (L : ℝ) ^ (-(A : ℝ)) := by
    have hsw : ∑ z ∈ Finset.Icc 0 B, errTerm z ≤ ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ S ∈ Finset.range Q, 4 * (2 * (2 : ℝ) ^ dJA A L * (C_d * ((m' - k_c : ℕ) : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ (pDegA A)) + 2 * (9 / 10 : ℝ) ^ Q)) := by
      refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun l₁ _ => (Finset.sum_le_sum fun m' _ => Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hS).1; dsimp only [Q, tK_sum, M] at *; omega) : pinSet L r (zMidOfC c L z l₁) m' ⊆ Finset.range Q) fun _ _ _ => by positivity).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.sub_le _ _)) fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)).trans ?_
      have hswap4 : ∀ f : ℕ → List ℕ → ℕ → ℕ → ℝ,
          ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ S ∈ Finset.range Q, f z l₁ m' S =
          ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ S ∈ Finset.range Q, ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, f z l₁ m' S := fun f => by
        calc _ = ∑ z ∈ Finset.Icc 0 B, ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ S ∈ Finset.range Q, f z l₁ m' S :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ z ∈ Finset.Icc 0 B, ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ S ∈ Finset.range Q, ∑ l₁ ∈ GoodCoarseA A c B z hc3, f z l₁ m' S :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ z ∈ Finset.Icc 0 B, ∑ S ∈ Finset.range Q, ∑ l₁ ∈ GoodCoarseA A c B z hc3, f z l₁ m' S :=
                Finset.sum_comm
          _ = ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ S ∈ Finset.range Q, ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, f z l₁ m' S :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap4]
      exact Finset.sum_le_sum fun m' hm' => Finset.sum_le_sum fun S hS => by
        rcases Finset.mem_Icc.mp hm' with ⟨h1, h2⟩
        have hkm : k_c ≤ m' := by omega
        have hdec_eq : ∀ z l₁, decTerm z l₁ m' S = (1 / 3 : ℝ) ^ (m' - k_c) * ∑ u ∈ Finset.range (S + 1), negBinProb (m' - k_c) (S - u) * (have := neZero_three_pow m'; have := neZero_three_pow k_c; geomPairProb k_c u (projMod3Pow m' k_c hkm ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))))) := fun z l₁ => by dsimp only [decTerm]; rw [dite_eq_left hkm]
        simp_rw [hdec_eq]
        exact dyadOdd_err_slice_le hc_odd hc3 hL rfl hc_L hgap hkm h2 (hdec k_c m' Q S hkm (by omega) (Finset.mem_range.mp hS))
    have h2dJ : (2 : ℝ) ^ dJA A L ≤ (8 : ℝ) ^ (A + 25) * (L : ℝ) ^ (A + 25) := two_pow_dJA_le (by omega)
    have h910 : (9 / 10 : ℝ) ^ Q ≤ (L : ℝ) ^ (-(pDegA A : ℝ)) := by
      have h7 : (9 / 10 : ℝ) ^ Q ≤ (1 / 2 : ℝ) ^ (Q / 7) := ((pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.mul_div_le Q 7)).trans_eq (by rw [pow_mul])).trans (pow_le_pow_left₀ (by positivity) (by norm_num : (9 / 10 : ℝ) ^ 7 ≤ 1 / 2) _)
      have hQ7 : pDegA A * tt_log L ≤ Q / 7 := by
        have h1 := Nat.mul_div_le L 4000
        have h2 := Nat.lt_div_mul_add (by decide : 0 < 7) (a := Q)
        have h3 : (2 * A + 32) * tt_log L ≤ 2 * (3 * (2 * A + 30) * tt_log L) := by
          have : 2 * A + 32 ≤ 2 * (3 * (2 * A + 30)) := by omega
          exact (Nat.mul_le_mul_right _ this).trans_eq (by ring)
        dsimp [Q, dPA, pDegA] at *; omega
      exact (h7.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hQ7)).trans ((half_pow_tt_log_mul_le (by omega)).trans_eq (by rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hL_pos.le]))
    have hkc_pow : (((k_c + 1 : ℕ) : ℝ) ^ (pDegA A))⁻¹ ≤ (201 : ℝ) ^ (pDegA A) * (L : ℝ) ^ (-(pDegA A : ℝ)) := by
      have : (L : ℝ) / 201 ≤ ((k_c + 1 : ℕ) : ℝ) := by have := Nat.lt_div_mul_add (by decide : 0 < 200) (a := L); push_cast; linarith [show (L : ℝ) ≤ 200 * k_c + 200 by exact_mod_cast (by dsimp [k_c, tk_coarse]; omega : L ≤ 200 * k_c + 200)]
      exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) this _)).trans_eq (by rw [div_pow, inv_div, div_eq_mul_inv, Real.rpow_neg hL_pos.le, Real.rpow_natCast])
    have hMQ : (M : ℝ) * (Q : ℝ) ≤ 5 * (L : ℝ) ^ 2 := by
      have hQ5 : (Q : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast (by dsimp [Q]; omega : Q ≤ 5 * L)
      exact (mul_le_mul (by exact_mod_cast hM_le) hQ5 (Nat.cast_nonneg Q) hL_pos.le).trans_eq (by ring)
    have hL3 : (L : ℝ) ^ 2 * ((L : ℝ) ^ (A + 25) * ((L : ℝ) * (L : ℝ) ^ (-(pDegA A : ℝ)))) ≤ (L : ℝ) ^ (-(A : ℝ)) := by
      rw [← Real.rpow_natCast (L : ℝ) 2, ← Real.rpow_natCast (L : ℝ) (A + 25)]; conv_lhs => enter [2, 2, 1]; rw [show (L : ℝ) = (L : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ L)) (by dsimp [pDegA]; push_cast; linarith)
    let termB : ℝ := 8 * (2 : ℝ) ^ dJA A L * ((201 : ℝ) ^ (pDegA A) * C_d + 2) * ((L : ℝ) * (L : ℝ) ^ (-(pDegA A : ℝ)))
    have hptB : ∀ m' ∈ Finset.Icc (k_c + 1) M, ∀ _S ∈ Finset.range Q,
        4 * (2 * (2 : ℝ) ^ dJA A L * (C_d * ((m' - k_c : ℕ) : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ (pDegA A)) + 2 * (9 / 10 : ℝ) ^ Q)) ≤ termB := fun m' hm' _ _ => by
      have hm_le_L : ((m' - k_c : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hm').2; omega : m' - k_c ≤ L)
      have h1 : C_d * ((m' - k_c : ℕ) : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ (pDegA A)) ≤
          ((201 : ℝ) ^ (pDegA A) * C_d) * ((L : ℝ) * (L : ℝ) ^ (-(pDegA A : ℝ))) := by
        rw [div_eq_mul_inv]
        calc C_d * ((m' - k_c : ℕ) : ℝ) * (((k_c + 1 : ℕ) : ℝ) ^ (pDegA A))⁻¹
            ≤ C_d * (L : ℝ) * ((201 : ℝ) ^ (pDegA A) * (L : ℝ) ^ (-(pDegA A : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hm_le_L hCd.le) hkc_pow (by positivity) (by positivity)
          _ = ((201 : ℝ) ^ (pDegA A) * C_d) * ((L : ℝ) * (L : ℝ) ^ (-(pDegA A : ℝ))) := by ring
      have h2 : 2 * (9 / 10 : ℝ) ^ Q ≤ 2 * ((L : ℝ) * (L : ℝ) ^ (-(pDegA A : ℝ))) :=
        mul_le_mul_of_nonneg_left (h910.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ L)))) (by norm_num)
      have hsum : C_d * ((m' - k_c : ℕ) : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ (pDegA A)) + 2 * (9 / 10 : ℝ) ^ Q ≤
          ((201 : ℝ) ^ (pDegA A) * C_d + 2) * ((L : ℝ) * (L : ℝ) ^ (-(pDegA A : ℝ))) := by linarith
      dsimp only [termB]
      calc 4 * (2 * (2 : ℝ) ^ dJA A L * (C_d * ((m' - k_c : ℕ) : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ (pDegA A)) + 2 * (9 / 10 : ℝ) ^ Q))
          = 8 * (2 : ℝ) ^ dJA A L * (C_d * ((m' - k_c : ℕ) : ℝ) / (((k_c + 1 : ℕ) : ℝ) ^ (pDegA A)) + 2 * (9 / 10 : ℝ) ^ Q) := by ring
        _ ≤ 8 * (2 : ℝ) ^ dJA A L * (((201 : ℝ) ^ (pDegA A) * C_d + 2) * ((L : ℝ) * (L : ℝ) ^ (-(pDegA A : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 8 * (2 : ℝ) ^ dJA A L * ((201 : ℝ) ^ (pDegA A) * C_d + 2) * ((L : ℝ) * (L : ℝ) ^ (-(pDegA A : ℝ))) := by ring
    have hcard_m : ((Finset.Icc (k_c + 1) M).card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (k_c + 1) M).card ≤ M)
    have hsw_B : ∑ z ∈ Finset.Icc 0 B, errTerm z ≤ (M : ℝ) * (Q : ℝ) * termB := by
      calc ∑ z ∈ Finset.Icc 0 B, errTerm z
          ≤ ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ _S ∈ Finset.range Q, termB :=
            hsw.trans (Finset.sum_le_sum fun m' hm' => Finset.sum_le_sum fun S hS => hptB m' hm' S hS)
        _ = ((Finset.Icc (k_c + 1) M).card : ℝ) * ((Q : ℝ) * termB) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (M : ℝ) * ((Q : ℝ) * termB) := mul_le_mul_of_nonneg_right hcard_m (by dsimp only [termB]; positivity)
        _ = (M : ℝ) * (Q : ℝ) * termB := by ring
    calc ∑ z ∈ Finset.Icc 0 B, errTerm z ≤ (M : ℝ) * (Q : ℝ) * termB := hsw_B
      _ ≤ (5 * (L : ℝ) ^ 2) * (8 * ((8 : ℝ) ^ (A + 25) * (L : ℝ) ^ (A + 25)) * ((201 : ℝ) ^ (pDegA A) * C_d + 2) * ((L : ℝ) * (L : ℝ) ^ (-(pDegA A : ℝ)))) := by
          dsimp only [termB]; gcongr
      _ = (8 * 5 * (8 : ℝ) ^ (A + 25) * ((201 : ℝ) ^ (pDegA A) * C_d + 2)) * ((L : ℝ) ^ 2 * ((L : ℝ) ^ (A + 25) * ((L : ℝ) * (L : ℝ) ^ (-(pDegA A : ℝ))))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL3 (by positivity)
  have hcomb_z : (∑ z ∈ Finset.Icc 0 B, if badZ z then (((dyadOdd r).filter (fun n => TrajTupleGoodA A L (syrHalvingTupleC c M n) ∧ passOptC c B n = some z)).card : ℝ) / (2 : ℝ) ^ r else 0) ≤
      192 * (∑ z ∈ Finset.Icc 0 B, if badZ z then K_coarseA A c B z hc3 else 0) + (8 * 5 * (8 : ℝ) ^ (A + 25) * ((201 : ℝ) ^ (pDegA A) * C_d + 2)) * (L : ℝ) ^ (-(A : ℝ)) := by
    have h1 : (∑ z ∈ Finset.Icc 0 B, if badZ z then (((dyadOdd r).filter (fun n => TrajTupleGoodA A L (syrHalvingTupleC c M n) ∧ passOptC c B n = some z)).card : ℝ) / (2 : ℝ) ^ r else 0) ≤
        ∑ z ∈ Finset.Icc 0 B, ((if badZ z then 192 * K_coarseA A c B z hc3 else 0) + errTerm z) :=
      Finset.sum_le_sum fun z hz => by
        by_cases hbz : badZ z
        · rw [ite_eq_left hbz, ite_eq_left hbz]
          have htri_z : (∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), ∑ S ∈ pinSet L r (zMidOfC c L z l₁) m',
              4 * ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (have := neZero_three_pow m'; geomPairProb m' S ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))))) ≤
              (∑ l₁ ∈ GoodCoarseA A c B z hc3, ∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), ∑ S ∈ pinSet L r (zMidOfC c L z l₁) m',
                4 * ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * decTerm z l₁ m' S) + errTerm z := by
            dsimp only [errTerm]
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun l₁ _ => Finset.sum_le_sum fun m' _ => Finset.sum_le_sum fun S _ => ?_
            exact mul_le_mul_add_abs (by positivity)
          exact (hgood_z z hz).trans (htri_z.trans (add_le_add (hmain_z z hz) le_rfl))
        · rw [ite_eq_right hbz, ite_eq_right hbz, zero_add]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [Finset.sum_add_distrib, show (∑ z ∈ Finset.Icc 0 B, if badZ z then 192 * K_coarseA A c B z hc3 else 0) = 192 * ∑ z ∈ Finset.Icc 0 B, if badZ z then K_coarseA A c B z hc3 else 0 by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring] at h1
    exact h1.trans (add_le_add le_rfl herr_tot)
  have hdiv_s : (((dyadOdd r).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)).card : ℝ) / (2 : ℝ) ^ r ≤
      (BadT.card : ℝ) / (2 : ℝ) ^ r + ∑ z ∈ Finset.Icc 0 B, if badZ z then (((dyadOdd r).filter (fun n => TrajTupleGoodA A L (syrHalvingTupleC c M n) ∧ passOptC c B n = some z)).card : ℝ) / (2 : ℝ) ^ r else 0 := by
    have hcast : (((dyadOdd r).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)).card : ℝ) ≤
        (BadT.card : ℝ) + ∑ z ∈ Finset.Icc 0 B, if badZ z then (((dyadOdd r).filter (fun n => TrajTupleGoodA A L (syrHalvingTupleC c M n) ∧ passOptC c B n = some z)).card : ℝ) else 0 := by
      exact_mod_cast hgood_split
    have hdiv := div_le_div_of_nonneg_right hcast h2r_pos.le
    rw [add_div, Finset.sum_div] at hdiv
    refine hdiv.trans_eq ?_; congr 1; exact Finset.sum_congr rfl fun z _ => by by_cases hbz : badZ z <;> simp [hbz]
  dsimp [C_hi]; linarith

/-! ## 5. Unconditional Top-Transfer Theorem & Principal Declaration (`PT #330`) -/

/-- **Unconditional `0`-Axiom Odd-`c` Top-Transfer Theorem (`PT #330`):** eliminates Nashida's
`NDM2Bounds` for every odd `c ≥ 1` (`3 ∤ c`) and every `A : ℕ` (`1 ≤ A`). -/
theorem oddSyracuseBadRatioC_top_transfer_uncond {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (A : ℕ) (_hA : 1 ≤ A) :
    ∃ X_t C_t C_m : ℝ, 2 ≤ X_t ∧ 0 < C_t ∧ 0 < C_m ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, X_t ≤ (X : ℝ) →
      oddSyracuseBadRatioC c N0 (X : ℝ) ≤ 2 * (X : ℝ) ^ (-(1 / 51 : ℝ)) + C_t * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + C_m * pWinC c N0 ((X : ℝ) ^ (1 / α_stab)) := by
  obtain ⟨L0, hL0_46, _, hL0_p⟩ := exists_L0_top c A; obtain ⟨C_lo, hClo, hKlo⟩ := oddShell_K_coarseA_le_passDistC (A := A) hc_odd hc3; obtain ⟨C_hi, hChi, hKhi⟩ := dyadOdd_bad_card_div_le (A := A) hc_odd hc3
  let X_t : ℝ := max (max 2 ((X₀_stab_c c) ^ (α_stab ^ 2))) ((2 : ℝ) ^ (((L0 + 1 : ℕ) : ℝ) * α_stab ^ 2))
  let C_m : ℝ := 768 * Real.log (4 / 3); let C_t : ℝ := 2 * (192 * C_lo + C_hi) * (2 : ℝ) ^ A
  refine ⟨X_t, C_t, C_m, le_trans (le_max_left _ _) (le_max_left _ _), by positivity, by positivity, fun N0 _ X hX => ?_⟩
  set x_top : ℝ := (X : ℝ) ^ (1 / α_stab ^ 2); set B := ⌊x_top⌋₊; set L := Nat.log 2 B; set y_s : ℝ := (X : ℝ) ^ (1 / α_stab)
  have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le (by norm_num) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
  have hx0_pos : 0 < X₀_stab_c c := by
    have h4 : (4 : ℝ) ≤ X₀_stab := by dsimp [X₀_stab]; exact (by norm_num : (4 : ℝ) = 2 ^ (2 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    linarith [X₀_stab_le_X₀_stab_c c]
  have hx_top : X₀_stab_c c ≤ x_top := by
    have h1 : X₀_stab_c c = ((X₀_stab_c c) ^ (α_stab ^ 2)) ^ (1 / α_stab ^ 2) := by
      rw [← Real.rpow_mul hx0_pos.le]; norm_num [α_stab]
    exact h1.le.trans (Real.rpow_le_rpow (by positivity) ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hX) (by positivity))
  have hL_ge : L0 ≤ L := by
    have h1 : (2 : ℝ) ^ L0 ≤ ((2 : ℝ) ^ (((L0 + 1 : ℕ) : ℝ) * α_stab ^ 2)) ^ (1 / α_stab ^ 2) := by
      rw [← Real.rpow_mul (by norm_num)]
      have he : (((L0 + 1 : ℕ) : ℝ) * α_stab ^ 2) * (1 / α_stab ^ 2) = ((L0 + 1 : ℕ) : ℝ) := by
        norm_num [α_stab]; ring
      rw [he, Real.rpow_natCast]
      exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.le_succ L0)
    exact Nat.le_log_of_pow_le (by decide) (Nat.le_floor (by push_cast; exact h1.trans (Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hX) (by positivity))))
  obtain ⟨hgap, hKA, hdP, h4k, h4800⟩ := hL0_p L hL_ge; have hL46 : 2 ^ 46 ≤ L := hL0_46.trans hL_ge
  have hys_eq : y_s = x_top ^ α_stab := by dsimp [y_s, x_top]; rw [← Real.rpow_mul hX_pos.le]; norm_num [α_stab]
  set a0 := ⌈y_s⌉₊; set r0 := Nat.log 2 a0; set r1 := Nat.log 2 X
  let badN (n : ℕ) : Prop := n ∈ oddSyracuseBadSetC c N0
  have hsplit : oddSyracuseBadCountC c N0 X ≤ a0 + ∑ r ∈ Finset.Icc r0 r1, ((dyadOdd r).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)).card := by
    have hsub : (Finset.Icc 1 X).filter badN ⊆ Finset.range a0 ∪ (Finset.Icc r0 r1).biUnion (fun r => (dyadOdd r).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)) := fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hI, _, ho, hb⟩
      by_cases hlt : n < a0
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Nat.log 2 n, Finset.mem_Icc.mpr ⟨Nat.log_mono_right (not_lt.mp hlt), Nat.log_mono_right (Finset.mem_Icc.mp hI).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by have := (Finset.mem_Icc.mp hI).1; omega), Nat.lt_pow_succ_log_self (by decide) n⟩, ho⟩, hb⟩⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_biUnion_le _))
  have hX2 : (2 : ℝ) ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have htail : (a0 : ℝ) / X ≤ 2 * (X : ℝ) ^ (-(1 / 51 : ℝ)) := by
    have hys1 : 1 ≤ y_s := Real.one_le_rpow (by linarith) (by norm_num [α_stab])
    have ha0_le : (a0 : ℝ) ≤ 2 * y_s := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ y_s)]
    exact (div_le_div_of_nonneg_right ha0_le hX_pos.le).trans_eq (by dsimp [y_s]; rw [mul_div_assoc, ← Real.rpow_sub_one hX_pos.ne']; congr 2; norm_num [α_stab])
  have hgeo : ∑ r ∈ Finset.Icc r0 r1, ((2 : ℝ) ^ r / X) ≤ 2 := by
    have hs : ∑ r ∈ Finset.Icc r0 r1, (2 : ℝ) ^ r ≤ 2 * (2 : ℝ) ^ r1 := by
      calc _ ≤ ∑ r ∈ Finset.range (r1 + 1), (2 : ℝ) ^ r := Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).2; omega)) (fun _ _ _ => by positivity)
        _ = (2 : ℝ) ^ (r1 + 1) - 1 := by rw [geom_sum_eq (by norm_num)]; norm_num
        _ ≤ _ := by rw [pow_succ']; linarith
    have h2r1 : (2 : ℝ) ^ r1 ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 (by exact_mod_cast hX_pos.ne')
    calc ∑ r ∈ Finset.Icc r0 r1, ((2 : ℝ) ^ r / X) = (∑ r ∈ Finset.Icc r0 r1, (2 : ℝ) ^ r) / X := (Finset.sum_div _ _ _).symm
      _ ≤ (2 * (X : ℝ)) / X := div_le_div_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left h2r1 (by norm_num))) hX_pos.le
      _ = 2 := by field_simp [hX_pos.ne']
  have hL_logX : (L : ℝ) ^ (-(A : ℝ)) ≤ (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
    have hlogX_le : Real.log (X : ℝ) ≤ 2 * (L : ℝ) := by
      have hBlt : x_top < (2 : ℝ) ^ (L + 1) := (Nat.lt_floor_add_one x_top).trans_le (by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) B)))
      have h1 : Real.log (X : ℝ) = α_stab ^ 2 * Real.log x_top := by rw [show (X : ℝ) = x_top ^ (α_stab ^ 2) by dsimp [x_top]; rw [← Real.rpow_mul hX_pos.le]; norm_num [α_stab], Real.log_rpow (by positivity)]
      have h2 := Real.log_le_log (by positivity) hBlt.le; rw [Real.log_pow] at h2
      have hlog2 := Real.log_two_lt_d9
      have hL46_r : (2 ^ 46 : ℝ) ≤ L := by exact_mod_cast hL46
      rw [h1]; push_cast at h2; norm_num [α_stab]; nlinarith
    have h := Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith)) hlogX_le (by simp : (-(A : ℝ)) ≤ 0)
    have hrw : (2 * (L : ℝ)) ^ (-(A : ℝ)) = ((2 : ℝ) ^ A)⁻¹ * (L : ℝ) ^ (-(A : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [hrw] at h
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ) ^ A)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h'; exact h'
  have hKbd := hKlo x_top N0 hx_top hL46 hgap hKA hdP h4800; rw [← hys_eq] at hKbd
  have hsh_bd : ∀ r ∈ Finset.Icc r0 r1, (((dyadOdd r).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)).card : ℝ) / (2 : ℝ) ^ r ≤ (192 * C_lo + C_hi) * (L : ℝ) ^ (-(A : ℝ)) + (384 * Real.log (4 / 3)) * pWinC c N0 y_s := fun r hr => by
    have h1 := hKhi X N0 r hx_top hL46 hgap hKA hdP h4k (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2; linarith
  have hsum_sh : (∑ r ∈ Finset.Icc r0 r1, (((dyadOdd r).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)).card : ℝ)) / X ≤ 2 * ((192 * C_lo + C_hi) * (L : ℝ) ^ (-(A : ℝ)) + (384 * Real.log (4 / 3)) * pWinC c N0 y_s) := by
    rw [Finset.sum_div]
    calc ∑ r ∈ Finset.Icc r0 r1, (((dyadOdd r).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)).card : ℝ) / X
        ≤ ∑ r ∈ Finset.Icc r0 r1, ((2 : ℝ) ^ r / X) * ((192 * C_lo + C_hi) * (L : ℝ) ^ (-(A : ℝ)) + (384 * Real.log (4 / 3)) * pWinC c N0 y_s) :=
          Finset.sum_le_sum fun r hr => by
            have h := hsh_bd r hr
            have heq : (((dyadOdd r).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)).card : ℝ) / X =
                ((2 : ℝ) ^ r / X) * ((((dyadOdd r).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)).card : ℝ) / (2 : ℝ) ^ r) := by
              field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0), hX_pos.ne']
            rw [heq]; exact mul_le_mul_of_nonneg_left h (by positivity)
      _ = (∑ r ∈ Finset.Icc r0 r1, ((2 : ℝ) ^ r / X)) * ((192 * C_lo + C_hi) * (L : ℝ) ^ (-(A : ℝ)) + (384 * Real.log (4 / 3)) * pWinC c N0 y_s) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * ((192 * C_lo + C_hi) * (L : ℝ) ^ (-(A : ℝ)) + (384 * Real.log (4 / 3)) * pWinC c N0 y_s) :=
          mul_le_mul_of_nonneg_right hgeo (add_nonneg (by positivity) (mul_nonneg (by positivity) (pWinC_nonneg _ _ _)))
  unfold oddSyracuseBadRatioC; rw [Nat.floor_natCast]
  calc (oddSyracuseBadCountC c N0 X : ℝ) / X ≤ (a0 : ℝ) / X + (∑ r ∈ Finset.Icc r0 r1, (((dyadOdd r).filter _).card : ℝ)) / X := by rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hsplit) hX_pos.le
    _ ≤ 2 * (X : ℝ) ^ (-(1 / 51 : ℝ)) + 2 * ((192 * C_lo + C_hi) * ((2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ))) + (384 * Real.log (4 / 3)) * pWinC c N0 y_s) := by linarith [mul_le_mul_of_nonneg_left hL_logX (by positivity : 0 ≤ 192 * C_lo + C_hi)]
    _ = _ := by dsimp [C_t, C_m]; ring

/-- **Principal Declaration (`PT #330`, Unconditional Lever 1 Part 2):** `0`-axiom odd-`c`
top-transfer theorem (`∀ c, c % 2 = 1 → c % 3 ≠ 0 → ∀ A ≥ 1`) with non-vacuity and foil witnesses. -/
theorem odd_c_unconditional_top_transfer_core :
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ A : ℕ, 1 ≤ A → ∃ X_t C_t C_m : ℝ, 2 ≤ X_t ∧ 0 < C_t ∧ 0 < C_m ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, X_t ≤ (X : ℝ) →
      oddSyracuseBadRatioC c N0 (X : ℝ) ≤ 2 * (X : ℝ) ^ (-(1 / 51 : ℝ)) + C_t * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + C_m * pWinC c N0 ((X : ℝ) ^ (1 / α_stab))) ∧
    ((1 : ℕ) % 2 = 1 ∧ (1 : ℕ) % 3 ≠ 0 ∧ PostTaoBridge.OddCFixedFloorCheckpointCore.collatzOrbitMinC 5 19 = 19 ∧ PostTaoBridge.OddCFixedFloorCheckpointCore.collatzOrbitMinC 5 23 = 23 ∧ 0 < Real.log (4 / 3)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hc hc3 A hA => oddSyracuseBadRatioC_top_transfer_uncond hc hc3 A hA,
    ⟨by decide, by decide, collatzOrbitMinC_five_nineteen, collatzOrbitMinC_five_twentythree, Real.log_pos (by norm_num)⟩, ⟨false, rfl⟩⟩

end
end PostTaoBridge.OddCUnconditionalTopTransferCore

/- APAF Bioinformatics | OddCUnconditionalTopTransferCore.lean | Approved | 2026-12-30 -/
