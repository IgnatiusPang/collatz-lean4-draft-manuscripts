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

/-!
# Odd-`c` Unconditional Top-Transfer Base (`PT #330a`, Wave 103)

Eliminates Nashida's `NDM2Bounds` unconditionally (`0` custom axioms, zero Rhin, zero Mazur,
zero `MeasureTheory`, zero `sorryAx`, zero `native_decide`, zero `maxHeartbeats`) for all odd
`c ≥ 1` with `3 ∤ c` and all `A : ℕ` with `1 ≤ A`.

Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`),
Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`),
Lech Mazur (`aiXiv:2609.01706`), Jaan Allikvere (`doi:10.5281/zenodo.21499244`),
Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`), Terence Tao (`arXiv:1909.03562`).
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCUnconditionalTopTransferBase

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
open PostTaoBridge.OddCShaikMazurTwoPieceStitchCore PostTaoBridge.OddCUnconditionalOneStepRecursionCore

noncomputable section

/-! ## 1. `A`-Scaled Parameters, `CoarseValidA`, & `K_coarseA` -/

def dJA (A L : ℕ) : ℕ := (A + 25) * tt_log L
def dPA (A L : ℕ) : ℕ := 3 * (2 * A + 30) * tt_log L
def pDegA (A : ℕ) : ℕ := 2 * A + 32

private lemma sq_le_two_pow_n {q : ℕ} (hq : 4 ≤ q) : q * q ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num | succ k hk ih => rw [pow_succ]; nlinarith

lemma two_pow_tt_log_le {L : ℕ} (hL : 2 ≤ L) : (2 : ℝ) ^ tt_log L ≤ 8 * (L : ℝ) := by
  have := Nat.pow_log_le_self 2 (by omega : L + 2 ≠ 0)
  have : 2 ^ tt_log L = 4 * 2 ^ Nat.log 2 (L + 2) := by dsimp [tt_log]; rw [pow_add]; ring
  exact_mod_cast (by omega : 2 ^ tt_log L ≤ 8 * L)

lemma exists_L0_top (c A : ℕ) :
    ∃ L0 : ℕ, 2 ^ 46 ≤ L0 ∧ 5000 * (Nat.log 2 c + 1) ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L →
      Nat.log 2 c + 1 + dJA A L + 2 * dPA A L + 30 ≤ L / 2000 ∧ 2 * A + 30 ≤ tt_log L ∧
      dPA A L ≤ L / 4000 ∧ 4 * tk_coarse L + dJA A L + 2 ≤ L ∧ 4800 * tDelta_S L ≤ L := by
  set K := (A + 25) + 6 * (2 * A + 30); set m := max 4 (8000 * (K + 1))
  refine ⟨max (max (2 ^ 46) (5000 * (Nat.log 2 c + 1))) (max (2 ^ m) (max (2 ^ (2 * A + 30)) (4000 * (Nat.log 2 c + 31)))),
    le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _), fun L hL => ?_⟩
  have hL46 : 2 ^ 46 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLm : 2 ^ m ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLA : 2 ^ (2 * A + 30) ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hLc : 4000 * (Nat.log 2 c + 31) ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  set r := Nat.log 2 L; have hrp : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hLlt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have htt : tt_log L ≤ r + 3 := by
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr (by rw [pow_succ']; have := Nat.le_self_pow (by omega : r + 1 ≠ 0) 2; omega : L + 2 < 2 ^ (r + 2))
    dsimp [tt_log]; omega
  have hmr : m ≤ r := by have := Nat.log_mono_right (b := 2) hLm; rwa [Nat.log_pow (by decide) m] at this
  have hK' : dJA A L + 2 * dPA A L ≤ L / 4000 := (Nat.le_div_iff_mul_le (by decide)).mpr (by
    have hsq := sq_le_two_pow_n (le_trans (le_max_left _ _) hmr); have hrm : 8000 * (K + 1) ≤ r := le_trans (le_max_right _ _) hmr
    rw [show dJA A L + 2 * dPA A L = K * tt_log L by dsimp [dJA, dPA, K]; ring]; nlinarith)
  have hlogA : 2 * A + 30 ≤ tt_log L := by have := Nat.log_mono_right (b := 2) (by omega : 2 ^ (2 * A + 30) ≤ L + 2); rw [Nat.log_pow (by decide)] at this; dsimp [tt_log]; omega
  have h4800 : 4800 * tDelta_S L ≤ L := by
    have hr46 : 46 ≤ r := by have := Nat.log_mono_right (b := 2) hL46; rwa [Nat.log_pow (by decide)] at this
    have hlin : 38400 * tt_log L ≤ 2 ^ (r / 2) := by
      have hs : ∀ k : ℕ, 38400 * (2 * (k + 23) + 4) ≤ 2 ^ (k + 23) := fun k => by induction k with | zero => decide | succ k ih => rw [pow_succ']; omega
      exact (Nat.mul_le_mul_left _ (by omega : tt_log L ≤ 2 * ((r / 2 - 23) + 23) + 4)).trans ((hs (r / 2 - 23)).trans_eq (by congr 1; omega))
    exact Nat.mul_self_le_mul_self_iff.mp (by dsimp [tDelta_S]; calc _ = (38400 * tt_log L * (38400 * tt_log L)) * (tq_sqrt L * tq_sqrt L) := by ring
      _ ≤ (2 ^ (r / 2) * 2 ^ (r / 2)) * L := Nat.mul_le_mul (Nat.mul_le_mul hlin hlin) (Nat.sqrt_le L)
      _ ≤ L * L := Nat.mul_le_mul_right L (by rw [← pow_add]; exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hrp))
  have := Nat.mul_div_le L 4000; have := Nat.lt_div_mul_add (by decide : 0 < 2000) (a := L); have := Nat.mul_div_le L 200
  exact ⟨by omega, hlogA, by omega, by dsimp [tk_coarse]; omega, h4800⟩

abbrev CoarseTupleGoodA (A L : ℕ) (l : List ℕ) : Prop :=
  l.length = tk_coarse L ∧ (∀ a ∈ l, 1 ≤ a) ∧ l.sum ≤ tK_sum L ∧ PrefixGood (dPA A L) l ∧ (2 * tk_coarse L ≤ l.sum + tDelta_1 L ∧ l.sum ≤ 2 * tk_coarse L + tDelta_1 L)
abbrev FineTupleGoodA (A L m' : ℕ) (l : List ℕ) : Prop :=
  l.length = m' ∧ (∀ a ∈ l, 1 ≤ a) ∧ l.sum ≤ tK_sum L ∧ PrefixGood (dPA A L) l ∧ (2 * m' ≤ l.sum + tDelta_S L ∧ l.sum ≤ 2 * m' + tDelta_S L)
def TrajTupleGoodA (A L : ℕ) (l : List ℕ) : Prop :=
  l.sum ≤ tK_sum L ∧ MaxJumpGood (dJA A L) l ∧ (2 * tM_max L ≤ l.sum + tDelta_S L ∧ l.sum ≤ 2 * tM_max L + tDelta_S L) ∧
    (∀ t ∈ Finset.Icc 1 (2 * tk_coarse L), (l.take t).sum ≤ 2 * t + 2 * tDelta_1 L) ∧
    (∀ t ∈ Finset.Icc (2 * tk_coarse L + 1) (tM_max L),
      CoarseTupleGoodA A L ((l.drop (t - tk_coarse L)).take (tk_coarse L)).reverse ∧ FineTupleGoodA A L (t - tk_coarse L) (l.take (t - tk_coarse L)).reverse)
def CoarseValidA (A c B z : ℕ) (hc3 : c % 3 ≠ 0) (l₁ : List ℕ) : Prop :=
  let L := Nat.log 2 B; letI := neZero_three_pow (tk_coarse L)
  1 ≤ z ∧ z ≤ B ∧ z % 2 = 1 ∧ 3 * B < 2 ^ dJA A L * z ∧ CoarseTupleGoodA A L l₁ ∧
    (mulOddCEquiv (c : ℤ) (tk_coarse L) (by omega)).symm (z : ZMod (3 ^ tk_coarse L)) = syracIterOffset (halfMod3Pow (tk_coarse L)) l₁ ∧
    ∀ j < tk_coarse L, B < (syrOddStepC c)^[j] (zMidOfC c L z l₁)
def GoodCoarseA (A c B z : ℕ) (hc3 : c % 3 ≠ 0) : Finset (List ℕ) := (boundedLists (tk_coarse (Nat.log 2 B)) (tK_sum (Nat.log 2 B))).filter (CoarseValidA A c B z hc3)
def K_coarseA (A c B z : ℕ) (hc3 : c % 3 ≠ 0) : ℝ :=
  let L := Nat.log 2 B; let k_c := tk_coarse L; letI := neZero_three_pow k_c
  ∑ l₁ ∈ GoodCoarseA A c B z hc3, syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c))) * ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ))

/-! ## 2. `CoarseValidA`, Bad-Trajectory Bounds, & `z_mid` Error Bound -/

lemma three_pow_le_two_85 (k : ℕ) : 3 ^ k ≤ 2 ^ (8 * (k / 5 + 1)) :=
  (Nat.pow_le_pow_right (by decide) (by have := Nat.lt_div_mul_add (by decide : 0 < 5) (a := k); omega : k ≤ 5 * (k / 5 + 1))).trans
    (by rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) _)

lemma two_pow_dJA_le {A L : ℕ} (hL : 2 ≤ L) : (2 : ℝ) ^ dJA A L ≤ (8 : ℝ) ^ (A + 25) * (L : ℝ) ^ (A + 25) := by
  dsimp [dJA]; rw [mul_comm, pow_mul]; exact (pow_le_pow_left₀ (by positivity) (two_pow_tt_log_le hL) _).trans_eq (mul_pow _ _ _)

lemma half_pow_tt_log_mul_le {L k : ℕ} (hL : 1 ≤ L) : (1 / 2 : ℝ) ^ (k * tt_log L) ≤ (1 / (L : ℝ)) ^ k := by
  have h1 := pow_le_pow_left₀ (by positivity) (half_pow_tt_log_le L) k
  rw [← pow_mul, mul_comm (tt_log L)] at h1
  exact h1.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (Nat.cast_pos.mpr hL) (by linarith)) k)

lemma two_pow_L50_B_sq_le_sq {L B : ℕ} {x u : ℝ} (hL : 2 ^ 32 ≤ L)
    (h2L : 2 ^ L ≤ B) (hBlt : B < 2 ^ (L + 1)) (hBx : (B : ℝ) ≤ x) (hu : x ^ α_stab ≤ u) :
    (2 : ℝ) ^ (L / 50) * (B : ℝ) ^ 2 ≤ u ^ 2 := by
  have har : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) ≤ u :=
    (by dsimp [α_stab]; rw [Real.rpow_mul (by norm_num)] : _ = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab).trans_le
      ((Real.rpow_le_rpow (by positivity) (by rw [Real.rpow_natCast]; exact (by exact_mod_cast h2L : (2 : ℝ) ^ L ≤ B).trans hBx) (by norm_num [α_stab])).trans hu)
  have hL50 : ((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) * (51 / 50)) := by
    have : (50 : ℝ) * (L / 50 : ℕ) ≤ L := by exact_mod_cast Nat.mul_div_le L 50
    have : (2 ^ 32 : ℝ) ≤ L := by exact_mod_cast hL
    push_cast; linarith
  have hmul : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2 ≤ (2 : ℝ) ^ (((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ)) := by
    calc _ ≤ (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * ((2 : ℝ) ^ ((L + 1 : ℕ) : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hBlt.le) 2) (by positivity)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; push_cast; ring
  have hmul' : (2 : ℝ) ^ (L / 50) * (B : ℝ) ^ 2 ≤ (2 : ℝ) ^ (((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ)) := by
    rwa [Real.rpow_natCast] at hmul
  have hsq_eq : (2 : ℝ) ^ (2 * ((L : ℝ) * (51 / 50))) = ((2 : ℝ) ^ ((L : ℝ) * (51 / 50))) ^ 2 := by
    rw [mul_comm 2, Real.rpow_mul (by norm_num), show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]
  exact hmul'.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hL50).trans (hsq_eq.le.trans (pow_le_pow_left₀ (by positivity) har 2)))

lemma hit_M_le_B {A c B L X n : ℕ} {x_top : ℝ} (hL46 : 2 ^ 46 ≤ L) (hL_def : L = Nat.log 2 B)
    (hc_L : 5000 * (Nat.log 2 c + 1) ≤ L) (hx_pos : 0 < x_top) (hX_eq : (X : ℝ) = x_top ^ (α_stab ^ 2))
    (h2L : 2 ^ L ≤ B) (hBlt : B < 2 ^ (L + 1)) (hxlt : x_top < (2 : ℝ) ^ (L + 1))
    (hn1 : 1 ≤ n) (hnX : n < 2 * X) (htg : TrajTupleGoodA A L (syrHalvingTupleC c (tM_max L) n)) :
    (syrOddStepC c)^[tM_max L] n ≤ B := by
  subst hL_def; set L := Nat.log 2 B; set M := tM_max L; have hL : 2 ^ 32 ≤ L := le_trans (by decide) hL46
  have hM_ge4 : L ≤ 4 * M := by have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); dsimp [M, tM_max]; omega
  have haff := iterSyracuseC_le_affine c M n hn1
  have hc3M : c * 3 ^ M ≤ B / 2 := (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by decide) (by omega : M ≤ tk_coarse L + M))).trans
    (c_mul_three_pow_kc_add_Mmax_le_half_B hL hc_L)
  have hsum_lo : 2 * M - tDelta_S L ≤ (syrHalvingTupleC c M n).sum := by have := htg.2.2.1.1; omega
  have hXle : (X : ℝ) ≤ (2 : ℝ) ^ ((L + 1 : ℕ) * (1062 / 1000 : ℝ)) := by
    rw [hX_eq]; calc _ ≤ ((2 : ℝ) ^ (L + 1)) ^ (α_stab ^ 2) := Real.rpow_le_rpow hx_pos.le hxlt.le (by positivity)
      _ = (2 : ℝ) ^ (((L + 1 : ℕ) : ℝ) * (α_stab ^ 2)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have hnn : (0 : ℝ) ≤ (L + 1 : ℕ) := Nat.cast_nonneg _; norm_num [α_stab]; linarith)
  have hB2_r : (2 : ℝ) ^ (L - 2) ≤ (B / 2 : ℕ) := by
    have h4 : 4 * 2 ^ (L - 2) ≤ B := calc
      4 * 2 ^ (L - 2) = 2 ^ (2 + (L - 2)) := by rw [pow_add]; ring
      _ = 2 ^ L := by congr 1; omega
      _ ≤ B := h2L
    exact_mod_cast (by omega : 2 ^ (L - 2) ≤ B / 2)
  have hexp : 8 * ((M / 5 : ℕ) : ℝ) + 8 + 1 + ((L + 1 : ℕ) : ℝ) * (1062 / 1000 : ℝ) ≤ ((2 * M - tDelta_S L : ℕ) : ℝ) + ((L - 2 : ℕ) : ℝ) := by
    have : (5 : ℝ) * (M / 5 : ℕ) ≤ M := by exact_mod_cast Nat.mul_div_le M 5
    have : (L : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hM_ge4
    have : (2 ^ 46 : ℝ) ≤ L := by exact_mod_cast hL46
    have h50 : (50 : ℝ) * (tDelta_S L : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast ((Nat.mul_le_mul_left 50 (tDelta_S_le_div_50 hL)).trans (Nat.mul_div_le L 50))
    rw [Nat.cast_sub (by have := tDelta_S_le_div_50 hL; omega), Nat.cast_sub (by omega)]; push_cast; linarith
  have h3Mn : 3 ^ M * n ≤ 2 ^ (syrHalvingTupleC c M n).sum * (B / 2) := by
    have h3Mn_r : (3 : ℝ) ^ M * n ≤ (2 : ℝ) ^ (syrHalvingTupleC c M n).sum * (B / 2 : ℕ) := calc
      (3 : ℝ) ^ M * n ≤ (2 : ℝ) ^ ((8 * (M / 5 + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (1 + ((L + 1 : ℕ) : ℝ) * (1062 / 1000 : ℝ)) :=
        mul_le_mul (by rw [Real.rpow_natCast]; exact_mod_cast three_pow_le_two_85 M) (by rw [Real.rpow_add (by norm_num), Real.rpow_one]; linarith [show (n : ℝ) < 2 * X by exact_mod_cast hnX]) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (8 * ((M / 5 : ℕ) : ℝ) + 8 + 1 + ((L + 1 : ℕ) : ℝ) * (1062 / 1000 : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; push_cast; ring
      _ ≤ (2 : ℝ) ^ (((2 * M - tDelta_S L : ℕ) : ℝ) + ((L - 2 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ (2 * M - tDelta_S L) * (2 : ℝ) ^ (L - 2) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (syrHalvingTupleC c M n).sum * (B / 2 : ℕ) := mul_le_mul (by exact_mod_cast Nat.pow_le_pow_right (by decide) hsum_lo) hB2_r (by positivity) (by positivity)
    exact_mod_cast h3Mn_r
  have h2b : 2 ^ (syrHalvingTupleC c M n).sum * (syrOddStepC c)^[M] n ≤ 2 ^ (syrHalvingTupleC c M n).sum * B := by
    have hc_mul := Nat.mul_le_mul_right (2 ^ (syrHalvingTupleC c M n).sum) hc3M
    have hsum_bd : 2 ^ (syrHalvingTupleC c M n).sum * (B / 2) + 2 ^ (syrHalvingTupleC c M n).sum * (B / 2) ≤ 2 ^ (syrHalvingTupleC c M n).sum * B := by
      have : B / 2 + B / 2 ≤ B := by omega
      calc _ = 2 ^ (syrHalvingTupleC c M n).sum * (B / 2 + B / 2) := (Nat.mul_add _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ this
    calc 2 ^ (syrHalvingTupleC c M n).sum * (syrOddStepC c)^[M] n ≤ 3 ^ M * n + c * 3 ^ M * 2 ^ (syrHalvingTupleC c M n).sum := haff
      _ = 3 ^ M * n + c * 3 ^ M * 2 ^ (syrHalvingTupleC c M n).sum := rfl
      _ ≤ 2 ^ (syrHalvingTupleC c M n).sum * (B / 2) + 2 ^ (syrHalvingTupleC c M n).sum * (B / 2) :=
          Nat.add_le_add h3Mn (by rw [mul_comm (c * 3 ^ M)]; exact Nat.mul_le_mul_left _ hc3M)
      _ ≤ _ := hsum_bd
  exact Nat.le_of_mul_le_mul_left h2b (Nat.pow_pos (by decide))

lemma coarseValidA_zMid_props {A c B z : ℕ} {l₁ : List ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hL : 2 ^ 32 ≤ Nat.log 2 B)
    (hgap : Nat.log 2 c + 1 + dJA A (Nat.log 2 B) + 2 * dPA A (Nat.log 2 B) + 30 ≤ Nat.log 2 B / 2000) (hcv : CoarseValidA A c B z hc3 l₁) :
    let L := Nat.log 2 B; let k_c := tk_coarse L; let z_mid := zMidOfC c L z l₁
    1 ≤ z_mid ∧ z_mid % 2 = 1 ∧ (syrHalvingTupleC c k_c z_mid).reverse = l₁ ∧ (syrOddStepC c)^[k_c] z_mid = z ∧
      3 ^ k_c * z_mid + c * syracIterScaledNat l₁.sum l₁ = 2 ^ l₁.sum * z ∧ c * 2 ^ (2 * dPA A L + 14) * B ≤ z_mid ∧ 2 ^ l₁.sum * z ≤ 2 * 3 ^ k_c * z_mid := by
  dsimp only; set L := Nat.log 2 B with hL_def; set k_c := tk_coarse L; set z_mid := zMidOfC c L z l₁
  rcases hcv with ⟨hz_pos, _, hz_odd, hjump, hcg, hmod, _⟩
  have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by intro h0; subst h0; exact absurd hL (by decide))
  have hΔ1 : tDelta_1 L ≤ L / 800 := by simpa only [← hL_def] using tDelta_1_le_div_800 hL
  have hk_le : 200 * k_c ≤ L := Nat.mul_div_le L 200
  have hk_ge : L ≤ 200 * k_c + 199 := by have := Nat.lt_div_mul_add (by decide : 0 < 200) (a := L); dsimp [k_c, tk_coarse]; omega
  have hgapL : Nat.log 2 c + 1 + dJA A L + 2 * dPA A L + 30 ≤ L / 2000 := by simpa only [← hL_def] using hgap
  have := Nat.mul_div_le L 2000; have := Nat.mul_div_le L 800; have := Nat.mul_div_le k_c 5
  have hscale : c * 3 ^ k_c * 2 ^ (dJA A L + 2 * dPA A L + 18) ≤ 2 ^ l₁.sum := by
    have hmul : c * 3 ^ k_c ≤ 2 ^ (Nat.log 2 c + 1 + 8 * (k_c / 5 + 1)) := by
      rw [pow_add]; exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) c).le (three_pow_le_two_85 k_c)
    have hsum_ge : 2 * k_c ≤ l₁.sum + tDelta_1 L := by simpa [← hL_def, k_c] using hcg.2.2.2.2.1
    exact ((Nat.mul_le_mul_right _ hmul).trans_eq (pow_add _ _ _).symm).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hlt_sc : syracIterScaledNat l₁.sum l₁ < 3 ^ k_c * 2 ^ l₁.sum := by simpa [hcg.1] using syracIterScaledNat_lt_three_pow_mul_two_pow l₁
  have h2c3kc : 2 * c * 3 ^ k_c ≤ z := Nat.le_of_mul_le_mul_right (by
    have hjumpL : 3 * B < 2 ^ dJA A L * z := by simpa only [← hL_def] using hjump
    calc 2 * c * 3 ^ k_c * 2 ^ dJA A L ≤ 2 * 2 ^ (Nat.log 2 c + 1) * 2 ^ (8 * (k_c / 5 + 1)) * 2 ^ dJA A L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self (by decide) c).le) (three_pow_le_two_85 k_c))
      _ = 2 ^ (1 + (Nat.log 2 c + 1) + 8 * (k_c / 5 + 1) + dJA A L) := by rw [show 2 * 2 ^ (Nat.log 2 c + 1) = 2 ^ (1 + (Nat.log 2 c + 1)) by rw [pow_add, pow_one]; ring, ← pow_add, ← pow_add]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ z * 2 ^ dJA A L := by rw [mul_comm z]; omega) (Nat.pow_pos (by decide))
  have hsc_half : 2 * (c * syracIterScaledNat l₁.sum l₁) ≤ 2 ^ l₁.sum * z := by nlinarith [Nat.mul_le_mul_left (2 * c) hlt_sc.le, Nat.mul_le_mul_right (2 ^ l₁.sum) h2c3kc]
  have hsc_lt : syracuseTupleCC c l₁.reverse < 2 ^ l₁.reverse.sum * z := by
    rw [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, List.reverse_reverse, List.sum_reverse]
    nlinarith [Nat.mul_lt_mul_of_pos_left hlt_sc (by omega : 0 < c), Nat.pow_pos (n := l₁.sum) (by decide : 0 < 2)]
  have hbij := backward_syracuse_bijection_odd_c hc_odd hc3 hk_pos hz_pos hz_odd l₁.reverse (by rw [List.length_reverse, hcg.1]) (fun a ha => hcg.2.1 a (List.mem_reverse.mp ha))
  obtain ⟨m, hm_pos, hm_odd, hm_tup, hm_iter⟩ := hbij.1.mpr ⟨by simpa using hmod, hsc_lt⟩
  have hm_eq : m = z_mid := by simpa [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, z_mid, zMidOfC, k_c] using hbij.2 m hm_pos hm_odd hm_tup hm_iter
  rw [hm_eq] at hm_pos hm_odd hm_tup hm_iter
  have hfwd : 2 ^ l₁.sum * z = 3 ^ k_c * z_mid + c * syracIterScaledNat l₁.sum l₁ := by
    have h := forward_syracuse_scaled_eq_odd_c c k_c z_mid hm_pos; rwa [hm_tup, hm_iter, List.sum_reverse, syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, List.sum_reverse, List.reverse_reverse] at h
  have h2zm : 2 ^ l₁.sum * z ≤ 2 * 3 ^ k_c * z_mid := by linarith [hfwd, hsc_half]
  have hzm_big : c * 2 ^ (2 * dPA A L + 14) * B ≤ z_mid := Nat.le_of_mul_le_mul_left (by
    have h16 : 2 * 2 ^ (2 * dPA A L + 14) ≤ 3 * 2 ^ (2 * dPA A L + 18) := by
      have : 2 * 2 ^ (2 * dPA A L + 14) ≤ 48 * 2 ^ (2 * dPA A L + 14) := Nat.mul_le_mul_right _ (by omega)
      exact this.trans_eq (by rw [pow_add]; ring)
    calc 2 * 3 ^ k_c * (c * 2 ^ (2 * dPA A L + 14) * B) = c * 3 ^ k_c * (2 * 2 ^ (2 * dPA A L + 14) * B) := by ring
      _ ≤ c * 3 ^ k_c * (2 ^ (2 * dPA A L + 18) * (3 * B)) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right B h16).trans_eq (by ring))
      _ ≤ (c * 3 ^ k_c * 2 ^ (dJA A L + 2 * dPA A L + 18)) * z := by
          rw [show (c * 3 ^ k_c * 2 ^ (dJA A L + 2 * dPA A L + 18)) * z = c * 3 ^ k_c * (2 ^ (2 * dPA A L + 18) * (2 ^ dJA A L * z)) by rw [pow_add, pow_add]; ring]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hjump.le)
      _ ≤ 2 ^ l₁.sum * z := Nat.mul_le_mul_right z hscale
      _ ≤ _ := h2zm) (by positivity)
  exact ⟨hm_pos, hm_odd, by simpa using congrArg List.reverse hm_tup, hm_iter, hfwd.symm, hzm_big, h2zm⟩

private lemma eight_mul_tt_log_le_tq_sqrt {L : ℕ} (hL : 2 ^ 32 ≤ L) : 8 * tt_log L ≤ tq_sqrt L := by
  set r := Nat.log 2 L
  have hr32 : 32 ≤ r := by have := Nat.log_mono_right (b := 2) hL; rwa [Nat.log_pow (by decide)] at this
  have hLlt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have htt : tt_log L ≤ r + 3 := by
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr
      (by rw [pow_succ']; have := Nat.le_self_pow (by omega : r + 1 ≠ 0) 2; omega : L + 2 < 2 ^ (r + 2))
    dsimp [tt_log]; omega
  have hlin : ∀ k : ℕ, 8 * (2 * (k + 16) + 4) ≤ 2 ^ (k + 16) := fun k => by
    induction k with | zero => decide | succ k ih => rw [pow_succ']; omega
  have hpow : (8 * tt_log L) ^ 2 ≤ L := by
    calc (8 * tt_log L) ^ 2 ≤ (2 ^ (r / 2)) ^ 2 := Nat.pow_le_pow_left ((Nat.mul_le_mul_left 8 (htt.trans (by omega : r + 3 ≤ 2 * (r / 2 - 16 + 16) + 4))).trans ((hlin (r / 2 - 16)).trans_eq (by congr 1; omega))) 2
      _ = 2 ^ (r / 2 * 2) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ L := Nat.pow_log_le_self 2 (by omega)
  exact Nat.le_sqrt.mpr (by simpa [sq] using hpow)

private lemma exp_dev_sq_le_half_pow {K L : ℕ} (hL : 2 ^ 32 ≤ L) (hK : K ≤ tt_log L) :
    2 * Real.exp (-(min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8))) ≤ 2 * (1 / 2 : ℝ) ^ (K * tt_log L) ∧
    2 * Real.exp (-(min (((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * (2 * tk_coarse L : ℕ))) (((2 * tDelta_1 L : ℕ) : ℝ) / 8))) ≤ 2 * (1 / 2 : ℝ) ^ (K * tt_log L) := by
  have hsq : (L : ℝ) ≤ 2 * (tq_sqrt L : ℝ) ^ 2 := by exact_mod_cast half_L_le_sq_tq_sqrt hL
  have htt_q : 8 * (tt_log L : ℝ) ≤ (tq_sqrt L : ℝ) := by exact_mod_cast eight_mul_tt_log_le_tq_sqrt hL
  have hKr : (K : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast hK
  have hM_le : (tM_max L : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega : tM_max L ≤ L)
  have hk_le : 200 * (tk_coarse L : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.mul_div_le L 200)
  have hpos_M : (0 : ℝ) < (tM_max L : ℝ) := by exact_mod_cast (by dsimp [tM_max]; omega : 0 < tM_max L)
  have hpos_k : (0 : ℝ) < 2 * (tk_coarse L : ℝ) := by exact_mod_cast (by dsimp [tk_coarse]; omega : 0 < 2 * tk_coarse L)
  have hbS : ((K * tt_log L : ℕ) : ℝ) ≤ min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8) := by
    push_cast; refine le_min ((le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) hpos_M)).mpr ?_) ?_
    · dsimp [tDelta_S]; push_cast
      have h1 : (K : ℝ) * tt_log L ≤ (tt_log L : ℝ) ^ 2 := by nlinarith
      have h2 : 32 * (tM_max L : ℝ) ≤ 64 * (tq_sqrt L : ℝ) ^ 2 := by linarith
      nlinarith [sq_nonneg (tt_log L : ℝ), sq_nonneg (tq_sqrt L : ℝ)]
    · dsimp [tDelta_S]; push_cast; nlinarith [show (0 : ℝ) ≤ tt_log L by positivity]
  have hb1 : ((K * tt_log L : ℕ) : ℝ) ≤ min (((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * ((2 * tk_coarse L : ℕ) : ℝ))) (((2 * tDelta_1 L : ℕ) : ℝ) / 8) := by
    push_cast; refine le_min ((le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) hpos_k)).mpr ?_) ?_
    · dsimp [tDelta_1]; push_cast
      have h1 : (K : ℝ) * tt_log L ≤ (tt_log L : ℝ) ^ 2 := by nlinarith
      have h2 : 32 * (2 * (tk_coarse L : ℝ)) ≤ (tq_sqrt L : ℝ) ^ 2 := by linarith
      calc (K : ℝ) * tt_log L * (32 * (2 * (tk_coarse L : ℝ))) ≤ (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2 :=
            mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
        _ ≤ (2 * (tt_log L * tq_sqrt L)) ^ 2 := by nlinarith [sq_nonneg ((tt_log L : ℝ) * (tq_sqrt L : ℝ))]
    · dsimp [tDelta_1]; push_cast
      have h4K : 4 * (K : ℝ) ≤ (tq_sqrt L : ℝ) := by linarith
      have : 4 * ((K : ℝ) * tt_log L) ≤ (tt_log L : ℝ) * (tq_sqrt L : ℝ) := by
        calc 4 * ((K : ℝ) * tt_log L) = (4 * K) * tt_log L := by ring
          _ ≤ (tq_sqrt L : ℝ) * tt_log L := mul_le_mul_of_nonneg_right h4K (Nat.cast_nonneg _)
          _ = (tt_log L : ℝ) * tq_sqrt L := by ring
      linarith
  exact ⟨mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg hbS)).trans (exp_neg_nat_le_half_pow _)) (by norm_num),
    mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg hb1)).trans (exp_neg_nat_le_half_pow _)) (by norm_num)⟩

private lemma tupleGoodA_bad_expect_le {A L m Δ : ℕ} (hm_lo : 1 ≤ m) (hm_le : m ≤ tM_max L) (Pred : List ℕ → Prop)
    (himp : ∀ l : List ℕ, l.length = m → (∀ a ∈ l, 1 ≤ a) → PrefixGood (dPA A L) l → 2 * m ≤ l.sum + Δ → l.sum ≤ 2 * m + Δ → Pred l)
    (hdev : 2 * Real.exp (-(min ((Δ : ℝ) ^ 2 / (32 * (m : ℝ))) ((Δ : ℝ) / 8))) ≤ 2 * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L)) :
    geomRealTupleExpect m (fun l => if ¬ Pred l then (1 : ℝ) else 0) ≤ ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L) := by
  have hM_le : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hmono := geomRealTupleExpect_mono_of_bd m 2 (by norm_num) (fun l => if ¬ Pred l then (1 : ℝ) else 0)
    (fun l => (if ¬ PrefixGood (dPA A L) l then (1 : ℝ) else 0) + (if 2 * m + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * m then (1 : ℝ) else 0))
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩) (fun _ _ _ => ⟨by positivity, by split_ifs <;> norm_num⟩)
    fun l hlen hpos => by
      by_cases hp : Pred l; · simp [hp]; positivity
      · by_cases hpg : PrefixGood (dPA A L) l
        · simp [hp, hpg, (show 2 * m + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * m by by_contra hn; push Not at hn; exact hp (himp l hlen hpos hpg (by omega) (by omega)))]
        · simp [hp, hpg]; split_ifs <;> norm_num
  rw [geomRealTupleExpect_add_of_bd m 1 (by norm_num) _ _ (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩) (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)] at hmono
  have hpg34 : (3 / 4 : ℝ) ^ dPA A L ≤ (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L) := by dsimp [dPA]; rw [mul_assoc, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  linarith [geomRealTupleExpect_prefixBad_union m (dPA A L), (geomRealTupleExpect_dev_two_mul_le m Δ hm_lo).trans hdev, mul_le_mul (by exact_mod_cast (hm_le.trans hM_le) : (m : ℝ) ≤ (L : ℝ)) hpg34 (by positivity) (Nat.cast_nonneg _)]

lemma fineTupleGoodA_tail_sum_le {A L m' : ℕ} (hL : 2 ^ 32 ≤ L) (hK : 2 * A + 30 ≤ tt_log L) (hdP : dPA A L ≤ L / 4000) (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max L) :
    have := neZero_three_pow m'
    (∀ w : ZMod (3 ^ m'), 0 ≤ syracIterDist m' m' w - ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum) ∧
    (∑ w : ZMod (3 ^ m'), (syracIterDist m' m' w - ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum)) ≤ 2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L) := by
  have : NeZero (3 ^ m') := neZero_three_pow m'; set K := tK_sum L; set S_fg := (boundedLists m' K).filter (FineTupleGoodA A L m')
  refine ⟨fun w => by
    have h1 : ∑ l₂ ∈ (boundedLists m' K).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum ≤
        ∑ l₂ ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l₂.sum * (if syracIterOffset (halfMod3Pow m') l₂ = w then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]; exact Finset.sum_le_sum fun l₂ _ => by
        by_cases h1 : FineTupleGoodA A L m' l₂
        · by_cases h2 : syracIterOffset (halfMod3Pow m') l₂ = w
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2, mul_one]
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2, mul_zero]
        · rw [ite_eq_right (fun h => h1 h.1)]
          exact mul_nonneg (pow_nonneg (by norm_num) _) (by split_ifs <;> norm_num)
    have h2 : ∑ l₂ ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l₂.sum * (if syracIterOffset (halfMod3Pow m') l₂ = w then (1 : ℝ) else 0) ≤ syracIterDist m' m' w :=
      sum_boundedLists_le_geomRealTupleExpect m' K _ (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    linarith, ?_⟩
  have hpart : (∑ w : ZMod (3 ^ m'), ∑ l₂ ∈ (boundedLists m' K).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum) = ∑ l₂ ∈ S_fg, (1 / 2 : ℝ) ^ l₂.sum := by
    have hrw : ∀ w : ZMod (3 ^ m'), ∑ l₂ ∈ (boundedLists m' K).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum =
        ∑ l₂ ∈ S_fg, if syracIterOffset (halfMod3Pow m') l₂ = w then (1 / 2 : ℝ) ^ l₂.sum else 0 := fun w => by
      rw [Finset.sum_filter]; dsimp [S_fg]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun l₂ _ => by
        by_cases h1 : FineTupleGoodA A L m' l₂ <;> by_cases h2 : syracIterOffset (halfMod3Pow m') l₂ = w <;> simp [h1, h2]
    simp_rw [hrw]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_ite_eq Finset.univ]; simp
  rw [Finset.sum_sub_distrib, syracIterDist_sum_eq_one m' m', hpart]
  have hmin : min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8) ≤ min ((tDelta_S L : ℝ) ^ 2 / (32 * (m' : ℝ))) ((tDelta_S L : ℝ) / 8) :=
    min_le_min_right _ (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hm_hi) (by norm_num)))
  have hbad := tupleGoodA_bad_expect_le hm_lo hm_hi (FineTupleGoodA A L m')
    (fun l hl hp hpg h1 h2 => ⟨hl, hp, by have := tDelta_S_le_div_50 hL; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); dsimp [tK_sum, tM_max] at *; omega, hpg, h1, h2⟩)
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmin)) (by norm_num)).trans (exp_dev_sq_le_half_pow hL hK).1)
  have hsum1 : geomRealTupleExpect m' (fun l => if FineTupleGoodA A L m' l then (1 : ℝ) else 0) + geomRealTupleExpect m' (fun l => if ¬ FineTupleGoodA A L m' l then (1 : ℝ) else 0) = 1 := by
    rw [← geomRealTupleExpect_add_of_bd m' 1 (by norm_num) _ _ (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩) (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
    have hfun : (fun l => (if FineTupleGoodA A L m' l then (1 : ℝ) else 0) + (if ¬ FineTupleGoodA A L m' l then (1 : ℝ) else 0)) = fun _ => (1 : ℝ) := funext fun l => by
      by_cases h : FineTupleGoodA A L m' l
      · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), add_zero]
      · rw [ite_eq_right h, ite_eq_left h, zero_add]
    rw [hfun, geomRealTupleExpect_const_one]
  have habs := abs_geomRealTupleExpect_sub_boundedLists m' K (fun l => if FineTupleGoodA A L m' l then 1 else 0) (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  rw [show ∑ l ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l.sum * (if FineTupleGoodA A L m' l then 1 else 0) = ∑ l ∈ S_fg, (1 / 2 : ℝ) ^ l.sum by rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring] at habs
  have hM_le : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hK_ge : (2 * A + 30) * tt_log L ≤ K := by
    set q := (2 * A + 30) * tt_log L
    have hq_d : 3 * q = dPA A L := by dsimp [q, dPA]; ring
    have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L)
    have := Nat.mul_div_le L 4000
    dsimp [K, tK_sum, tM_max] at *; omega
  have htail_m : (m' : ℝ) * (1 / 2 : ℝ) ^ K ≤ ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L) :=
    mul_le_mul (by exact_mod_cast (by omega : m' ≤ L + 2)) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_ge) (by positivity) (by positivity)
  have hsub1 : (geomRealTupleExpect m' fun l => if FineTupleGoodA A L m' l then (1 : ℝ) else 0) - ∑ l ∈ S_fg, (1 / 2 : ℝ) ^ l.sum ≤ (m' : ℝ) * (1 / 2 : ℝ) ^ K := (abs_le.mp habs).2
  have hbad' : geomRealTupleExpect m' (fun l => if ¬ FineTupleGoodA A L m' l then (1 : ℝ) else 0) ≤ ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L) := by
    convert hbad using 2; funext l; by_cases h : FineTupleGoodA A L m' l <;> simp [h]
  calc 1 - ∑ l ∈ S_fg, (1 / 2 : ℝ) ^ l.sum
      = ((geomRealTupleExpect m' fun l => if FineTupleGoodA A L m' l then (1 : ℝ) else 0) - ∑ l ∈ S_fg, (1 / 2 : ℝ) ^ l.sum) +
          (geomRealTupleExpect m' fun l => if ¬ FineTupleGoodA A L m' l then (1 : ℝ) else 0) := by linarith [hsum1]
    _ ≤ (m' : ℝ) * (1 / 2 : ℝ) ^ K + ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L) := add_le_add hsub1 hbad'
    _ ≤ ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L) + ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L) := by linarith [htail_m]
    _ = 2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L) := by ring

lemma geomRealTupleExpect_trajBadA_le {A L : ℕ} (hL : 2 ^ 32 ≤ L) (hK : 2 * A + 30 ≤ tt_log L) (hdP : dPA A L ≤ L / 4000) :
    geomRealTupleExpect (tM_max L) (fun l => if ¬ TrajTupleGoodA A L l then (1 : ℝ) else 0) ≤ (4 * (L : ℝ) ^ 2 + 8) * (1 / 2 : ℝ) ^ ((A + 25) * tt_log L) := by
  set M := tM_max L; set k_c := tk_coarse L; have hM_pos : 1 ≤ M := by dsimp [M, tM_max]; omega
  have hM_le : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
  have htd : ∀ (u v : ℕ) (G : List ℕ → ℝ), u + v ≤ M → geomRealTupleExpect M (fun l => G ((l.drop u).take v)) = geomRealTupleExpect v G := fun u v G huv => by
    have ht : ∀ a b (F : List ℕ → ℝ), geomRealTupleExpect (a + b) (fun l => F (l.take a)) = geomRealTupleExpect a F := fun a b F => by
      induction a generalizing F with
      | zero => simp [geomRealTupleExpect]; rw [show (fun _ : List ℕ => F []) = fun _ => F [] * 1 by funext _; ring, geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
      | succ a ih => rw [Nat.succ_add]; simp only [geomRealTupleExpect, geomRealExpect]; congr 1; funext j; congr 1; exact ih (fun t => F ((j + 1) :: t))
    have hd : ∀ a b (F : List ℕ → ℝ), geomRealTupleExpect (a + b) (fun l => F (l.drop a)) = geomRealTupleExpect b F := fun a b F => by
      induction a with | zero => simp | succ a ih => rw [Nat.succ_add]; change geomRealExpect (fun _ => geomRealTupleExpect (a + b) (fun l => F (l.drop a))) = _; rw [geomRealExpect_const, ih]
    rw [show M = u + (v + (M - u - v)) by omega, hd u _ (fun t => G (t.take v)), ht v _ G]
  let Fj : List ℕ → ℝ := fun l => if ¬ MaxJumpGood (dJA A L) l then 1 else 0; let Fs : List ℕ → ℝ := fun l => if 2 * M + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * M then 1 else 0
  let Fe (t : ℕ) : List ℕ → ℝ := fun l => if 2 * t + 2 * tDelta_1 L ≤ (l.take t).sum ∨ (l.take t).sum + 2 * tDelta_1 L ≤ 2 * t then 1 else 0
  let Fc (t : ℕ) : List ℕ → ℝ := fun l => if ¬ CoarseTupleGoodA A L ((l.drop (t - k_c)).take k_c).reverse then 1 else 0; let Ff (t : ℕ) : List ℕ → ℝ := fun l => if ¬ FineTupleGoodA A L (t - k_c) (l.take (t - k_c)).reverse then 1 else 0
  let Se := Finset.Icc 1 (2 * k_c); let Sl := Finset.Icc (2 * k_c + 1) M
  have h1 := geomRealTupleExpect_mono_of_bd M (2 + (Se.card : ℝ) + 2 * (Sl.card : ℝ)) (by positivity) (fun l => if ¬ TrajTupleGoodA A L l then (1 : ℝ) else 0) (fun l => Fj l + Fs l + (∑ t ∈ Se, Fe t l) + (∑ t ∈ Sl, (Fc t l + Ff t l)))
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> linarith [show (0 : ℝ) ≤ Se.card + 2 * Sl.card by positivity]⟩)
    (fun l _ _ => ⟨by
      have hnn1 : 0 ≤ Fj l := by dsimp [Fj]; split_ifs <;> norm_num
      have hnn2 : 0 ≤ Fs l := by dsimp [Fs]; split_ifs <;> norm_num
      have hnn3 : 0 ≤ ∑ t ∈ Se, Fe t l := Finset.sum_nonneg fun _ _ => by dsimp [Fe]; split_ifs <;> norm_num
      have hnn4 : 0 ≤ ∑ t ∈ Sl, (Fc t l + Ff t l) := Finset.sum_nonneg fun _ _ => add_nonneg (by dsimp [Fc]; split_ifs <;> norm_num) (by dsimp [Ff]; split_ifs <;> norm_num)
      linarith, by
      have hle1 : Fj l ≤ 1 := by dsimp [Fj]; split_ifs <;> norm_num
      have hle2 : Fs l ≤ 1 := by dsimp [Fs]; split_ifs <;> norm_num
      have hle3 : ∑ t ∈ Se, Fe t l ≤ Se.card := by
        calc ∑ t ∈ Se, Fe t l ≤ ∑ _ ∈ Se, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by dsimp [Fe]; split_ifs <;> norm_num
          _ = Se.card := by simp
      have hle4 : ∑ t ∈ Sl, (Fc t l + Ff t l) ≤ 2 * Sl.card := by
        calc ∑ t ∈ Sl, (Fc t l + Ff t l) ≤ ∑ _ ∈ Sl, (2 : ℝ) := Finset.sum_le_sum fun _ _ => by dsimp [Fc, Ff]; split_ifs <;> norm_num
          _ = 2 * Sl.card := by simp; ring
      linarith⟩)
    fun l _ _ => by
      by_cases htg : TrajTupleGoodA A L l
      · simp [htg]; positivity
      · have hsK : l.sum ≤ 2 * M + tDelta_S L → l.sum ≤ tK_sum L := fun h => by have := tDelta_S_le_div_50 hL; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); dsimp [tK_sum, M, tM_max] at *; omega
        simp only [htg, not_false_eq_true, ite_true]
        have hnn : 0 ≤ Fj l ∧ 0 ≤ Fs l ∧ 0 ≤ ∑ t ∈ Se, Fe t l ∧ 0 ≤ ∑ t ∈ Sl, (Fc t l + Ff t l) := ⟨by dsimp [Fj]; split_ifs <;> norm_num, by dsimp [Fs]; split_ifs <;> norm_num, Finset.sum_nonneg fun _ _ => by dsimp [Fe]; split_ifs <;> norm_num, Finset.sum_nonneg fun _ _ => add_nonneg (by dsimp [Fc]; split_ifs <;> norm_num) (by dsimp [Ff]; split_ifs <;> norm_num)⟩
        by_cases h1 : MaxJumpGood (dJA A L) l
        · by_cases h2 : 2 * M ≤ l.sum + tDelta_S L ∧ l.sum ≤ 2 * M + tDelta_S L
          · by_cases h3 : ∀ t ∈ Se, (l.take t).sum ≤ 2 * t + 2 * tDelta_1 L
            · obtain ⟨t, ht, hbad⟩ : ∃ t ∈ Sl, ¬ (CoarseTupleGoodA A L ((l.drop (t - k_c)).take k_c).reverse ∧ FineTupleGoodA A L (t - k_c) (l.take (t - k_c)).reverse) := by by_contra hn; push Not at hn; exact htg ⟨hsK h2.2, h1, h2, h3, hn⟩
              have hg : 1 ≤ Fc t l + Ff t l := by
                dsimp only [Fc, Ff]
                by_cases h' : CoarseTupleGoodA A L ((l.drop (t - k_c)).take k_c).reverse
                · have h'' : ¬ FineTupleGoodA A L (t - k_c) (l.take (t - k_c)).reverse := fun hh => hbad ⟨h', hh⟩
                  rw [ite_eq_right (not_not.mpr h'), ite_eq_left h'']; norm_num
                · rw [ite_eq_left h']
                  have : 0 ≤ if ¬ FineTupleGoodA A L (t - k_c) (l.take (t - k_c)).reverse then (1 : ℝ) else 0 := by split_ifs <;> norm_num
                  linarith
              linarith [Finset.single_le_sum (f := fun s => Fc s l + Ff s l) (fun _ _ => add_nonneg (by dsimp [Fc]; split_ifs <;> norm_num) (by dsimp [Ff]; split_ifs <;> norm_num)) ht]
            · push Not at h3; obtain ⟨t, ht, hgt⟩ := h3; linarith [show 1 ≤ Fe t l by simp [Fe, show 2 * t + 2 * tDelta_1 L ≤ (l.take t).sum by omega], Finset.single_le_sum (f := fun s => Fe s l) (fun _ _ => by dsimp [Fe]; split_ifs <;> norm_num) ht]
          · linarith [show 1 ≤ Fs l by simp [Fs, show 2 * M + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * M by omega]]
        · linarith [show 1 ≤ Fj l by simp [Fj, h1]]
  have hbd_Fe : ∀ t l, 0 ≤ Fe t l ∧ Fe t l ≤ 1 := fun _ _ => ⟨by dsimp [Fe]; split_ifs <;> norm_num, by dsimp [Fe]; split_ifs <;> norm_num⟩
  have hbd_Fc : ∀ t l, 0 ≤ Fc t l ∧ Fc t l ≤ 1 := fun _ _ => ⟨by dsimp [Fc]; split_ifs <;> norm_num, by dsimp [Fc]; split_ifs <;> norm_num⟩
  have hbd_Ff : ∀ t l, 0 ≤ Ff t l ∧ Ff t l ≤ 1 := fun _ _ => ⟨by dsimp [Ff]; split_ifs <;> norm_num, by dsimp [Ff]; split_ifs <;> norm_num⟩
  have hbd_Fj : ∀ l, 0 ≤ Fj l ∧ Fj l ≤ 1 := fun _ => ⟨by dsimp [Fj]; split_ifs <;> norm_num, by dsimp [Fj]; split_ifs <;> norm_num⟩
  have hbd_Fs : ∀ l, 0 ≤ Fs l ∧ Fs l ≤ 1 := fun _ => ⟨by dsimp [Fs]; split_ifs <;> norm_num, by dsimp [Fs]; split_ifs <;> norm_num⟩
  set Btot : ℝ := 2 + (Se.card : ℝ) + 2 * (Sl.card : ℝ)
  have hBtot_nn : 0 ≤ Btot := by positivity
  have h1_a : geomRealTupleExpect M (fun l => Fj l + Fs l + (∑ t ∈ Se, Fe t l) + (∑ t ∈ Sl, (Fc t l + Ff t l))) =
      geomRealTupleExpect M (fun l => Fj l + Fs l + ∑ t ∈ Se, Fe t l) + geomRealTupleExpect M (fun l => ∑ t ∈ Sl, (Fc t l + Ff t l)) :=
    geomRealTupleExpect_add_of_bd M Btot hBtot_nn _ _
      (fun l _ _ => ⟨add_nonneg (add_nonneg (hbd_Fj l).1 (hbd_Fs l).1) (Finset.sum_nonneg fun t _ => (hbd_Fe t l).1), by
        have := (Finset.sum_le_sum (s := Se) fun t _ => (hbd_Fe t l).2).trans_eq (by simp : ∑ _ ∈ Se, (1 : ℝ) = Se.card)
        dsimp [Btot]; linarith [(hbd_Fj l).2, (hbd_Fs l).2, show (0 : ℝ) ≤ Sl.card by positivity]⟩)
      (fun l _ _ => ⟨Finset.sum_nonneg fun t _ => add_nonneg (hbd_Fc t l).1 (hbd_Ff t l).1, by
        have := (Finset.sum_le_sum (s := Sl) fun t _ => add_le_add (hbd_Fc t l).2 (hbd_Ff t l).2).trans_eq (by simp; ring : ∑ _ ∈ Sl, ((1 : ℝ) + 1) = 2 * Sl.card)
        dsimp [Btot]; linarith [show (0 : ℝ) ≤ Se.card by positivity]⟩)
  have h1_b : geomRealTupleExpect M (fun l => Fj l + Fs l + ∑ t ∈ Se, Fe t l) =
      geomRealTupleExpect M (fun l => Fj l + Fs l) + geomRealTupleExpect M (fun l => ∑ t ∈ Se, Fe t l) :=
    geomRealTupleExpect_add_of_bd M Btot hBtot_nn _ _
      (fun l _ _ => ⟨add_nonneg (hbd_Fj l).1 (hbd_Fs l).1, by dsimp [Btot]; linarith [(hbd_Fj l).2, (hbd_Fs l).2, show (0 : ℝ) ≤ Se.card by positivity, show (0 : ℝ) ≤ Sl.card by positivity]⟩)
      (fun l _ _ => ⟨Finset.sum_nonneg fun t _ => (hbd_Fe t l).1, by
        have := (Finset.sum_le_sum (s := Se) fun t _ => (hbd_Fe t l).2).trans_eq (by simp : ∑ _ ∈ Se, (1 : ℝ) = Se.card)
        dsimp [Btot]; linarith [show (0 : ℝ) ≤ Sl.card by positivity]⟩)
  have h1_c : geomRealTupleExpect M (fun l => Fj l + Fs l) = geomRealTupleExpect M Fj + geomRealTupleExpect M Fs :=
    geomRealTupleExpect_add_of_bd M 1 (by norm_num) _ _ (fun l _ _ => hbd_Fj l) (fun l _ _ => hbd_Fs l)
  have h1_d : geomRealTupleExpect M (fun l => ∑ t ∈ Se, Fe t l) = ∑ t ∈ Se, geomRealTupleExpect M (Fe t) :=
    geomRealTupleExpect_finset_sum_of_bd Se M 1 (by norm_num) _ (fun t _ l _ _ => hbd_Fe t l)
  have h1_e : geomRealTupleExpect M (fun l => ∑ t ∈ Sl, (Fc t l + Ff t l)) = ∑ t ∈ Sl, geomRealTupleExpect M (fun l => Fc t l + Ff t l) :=
    geomRealTupleExpect_finset_sum_of_bd Sl M 2 (by norm_num) _ (fun t _ l _ _ => ⟨add_nonneg (hbd_Fc t l).1 (hbd_Ff t l).1, by linarith [(hbd_Fc t l).2, (hbd_Ff t l).2]⟩)
  rw [h1_a, h1_b, h1_c, h1_d, h1_e] at h1
  set E := (1 / 2 : ℝ) ^ ((A + 25) * tt_log L)
  have hE_ge : (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L) ≤ E := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have hdev := exp_dev_sq_le_half_pow hL hK
  have hFj : geomRealTupleExpect M Fj ≤ (M : ℝ) * E := by
    have hm := geomRealTupleExpect_mono_of_bd M M (Nat.cast_nonneg _) Fj (fun l => ∑ i ∈ Finset.range M, if dJA A L + 1 ≤ l.getD i 0 then (1 : ℝ) else 0)
      (fun l _ _ => ⟨(hbd_Fj l).1, (hbd_Fj l).2.trans (by exact_mod_cast hM_pos)⟩)
      (fun l _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num, (Finset.sum_le_sum fun _ _ => show (if dJA A L + 1 ≤ _ then (1 : ℝ) else 0) ≤ 1 by split_ifs <;> norm_num).trans_eq (by simp)⟩)
      fun l hl _ => by
        by_cases hg : MaxJumpGood (dJA A L) l
        · dsimp only [Fj]; rw [ite_eq_right (not_not.mpr hg)]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · dsimp only [Fj]; rw [ite_eq_left hg]
          dsimp [MaxJumpGood] at hg; push Not at hg; obtain ⟨a, ha, hgt⟩ := hg; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
          have hgetD : l.getD i.val 0 = l.get i := by simp [List.getD_eq_getElem?_getD, i.isLt]
          have h1i : (1 : ℝ) ≤ if dJA A L + 1 ≤ l.getD i.val 0 then 1 else 0 := by rw [hgetD, ite_eq_left (by omega)]
          exact h1i.trans (Finset.single_le_sum (f := fun j => if dJA A L + 1 ≤ l.getD j 0 then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_range.mpr (by rw [← hl]; exact i.isLt)))
    rw [geomRealTupleExpect_finset_sum_of_bd _ M 1 (by norm_num) _ (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)] at hm
    refine hm.trans ((Finset.sum_le_sum fun i hi => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have hiM := Finset.mem_range.mp hi
    rw [geomRealTupleExpect_congr_len M _ (fun l => if dJA A L + 1 ≤ ((l.drop i).take 1).headD 0 then (1 : ℝ) else 0) fun l hl _ => by
      cases hd : l.drop i with
      | nil => have := congrArg List.length hd; simp [hl] at this; omega
      | cons a _ =>
        have hget : l[i]? = some a := by
          have := List.getElem?_drop (xs := l) (i := i) (j := 0)
          rw [Nat.add_zero, hd] at this; exact this.symm
        change (if dJA A L + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) = if dJA A L + 1 ≤ ((a :: _).take 1).headD 0 then (1 : ℝ) else 0
        have heq_a : l.getD i 0 = a := by rw [List.getD_eq_getElem?_getD, hget]; rfl
        rw [heq_a]; rfl]
    rw [htd i 1 (fun l => if dJA A L + 1 ≤ l.headD 0 then (1 : ℝ) else 0) (by omega)]
    have htail1 : geomRealTupleExpect 1 (fun l => if dJA A L + 1 ≤ l.headD 0 then (1 : ℝ) else 0) = geomRealExpect (fun j => if dJA A L + 1 ≤ j then (1 : ℝ) else 0) := by
      simp [geomRealTupleExpect]
    rw [htail1]
    exact (geomRealExpect_tail_ge (dJA A L + 1) (by omega)).le.trans_eq (by dsimp [E, dJA])
  have hFs : geomRealTupleExpect M Fs ≤ 2 * E := (geomRealTupleExpect_dev_two_mul_le M (tDelta_S L) hM_pos).trans (hdev.1.trans (by linarith))
  have hSe : ∑ t ∈ Se, geomRealTupleExpect M (Fe t) ≤ (Se.card : ℝ) * (2 * E) := by
    refine (Finset.sum_le_sum fun t ht => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    have hFe_eq : geomRealTupleExpect M (Fe t) = geomRealTupleExpect t (fun s => if 2 * t + 2 * tDelta_1 L ≤ s.sum ∨ s.sum + 2 * tDelta_1 L ≤ 2 * t then (1 : ℝ) else 0) :=
      htd 0 t (fun s => if 2 * t + 2 * tDelta_1 L ≤ s.sum ∨ s.sum + 2 * tDelta_1 L ≤ 2 * t then (1 : ℝ) else 0)
        (by have := Nat.mul_div_le L 200; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); dsimp [M, tM_max, k_c, tk_coarse] at *; omega)
    rw [hFe_eq]
    exact (geomRealTupleExpect_dev_two_mul_le t (2 * tDelta_1 L) ht1).trans
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (min_le_min_right _ (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast ht2) (by norm_num)))))) (by norm_num)).trans (hdev.2.trans (by linarith)))
  have hSl : ∑ t ∈ Sl, geomRealTupleExpect M (fun l => Fc t l + Ff t l) ≤ (Sl.card : ℝ) * (2 * ((L : ℝ) + 2) * E) := by
    refine (Finset.sum_le_sum fun t ht => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    rw [geomRealTupleExpect_add_of_bd M 1 (by norm_num) _ _ (fun l _ _ => hbd_Fc t l) (fun l _ _ => hbd_Ff t l)]
    have hcf : geomRealTupleExpect M (Fc t) ≤ ((L : ℝ) + 2) * E := by
      have hFc_eq : geomRealTupleExpect M (Fc t) = geomRealTupleExpect k_c (fun s => if ¬ CoarseTupleGoodA A L s.reverse then (1 : ℝ) else 0) :=
        htd (t - k_c) k_c (fun s => if ¬ CoarseTupleGoodA A L s.reverse then (1 : ℝ) else 0) (by omega)
      rw [hFc_eq, geomRealTupleExpect_reverse k_c (fun s => if ¬ CoarseTupleGoodA A L s then (1 : ℝ) else 0) (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
      have hres_c := tupleGoodA_bad_expect_le (by dsimp [k_c, tk_coarse]; omega) (by have := Nat.mul_div_le L 200; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); dsimp [M, tM_max, k_c, tk_coarse]; omega) (CoarseTupleGoodA A L)
        (fun l hl hp hpg h1 h2 => ⟨hl, hp, by have := tDelta_1_le_div_800 hL; have := Nat.mul_div_le L 200; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); dsimp [tK_sum, tM_max, k_c, tk_coarse] at *; omega, hpg, h1, h2⟩)
        (by have hsq : (L : ℝ) ≤ 2 * (tq_sqrt L : ℝ) ^ 2 := by exact_mod_cast half_L_le_sq_tq_sqrt hL
            have htt_q : 8 * (tt_log L : ℝ) ≤ (tq_sqrt L : ℝ) := by exact_mod_cast eight_mul_tt_log_le_tq_sqrt hL
            have hKr : ((2 * A + 30 : ℕ) : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast hK
            have hk_r : 200 * (k_c : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.mul_div_le L 200
            have hpos_kc : (0 : ℝ) < (k_c : ℝ) := by exact_mod_cast (by dsimp [k_c, tk_coarse]; omega : 0 < k_c)
            have hb : (((2 * A + 30) * tt_log L : ℕ) : ℝ) ≤ min ((tDelta_1 L : ℝ) ^ 2 / (32 * (k_c : ℝ))) ((tDelta_1 L : ℝ) / 8) := by
              have hKr' : (2 * (A : ℝ) + 30) ≤ (tt_log L : ℝ) := by exact_mod_cast hK
              have hsq1 : (2 * (A : ℝ) + 30) * tt_log L ≤ (tt_log L : ℝ) ^ 2 := by
                calc (2 * (A : ℝ) + 30) * tt_log L ≤ (tt_log L : ℝ) * tt_log L := mul_le_mul_of_nonneg_right hKr' (Nat.cast_nonneg _)
                  _ = (tt_log L : ℝ) ^ 2 := (sq _).symm
              have hkc_sq : 32 * (k_c : ℝ) ≤ (tq_sqrt L : ℝ) ^ 2 := by linarith
              have h4K : 8 * (2 * (A : ℝ) + 30) ≤ (tq_sqrt L : ℝ) := by linarith
              push_cast; refine le_min ((le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) hpos_kc)).mpr ?_) ?_
              · dsimp [tDelta_1]; push_cast
                calc (2 * (A : ℝ) + 30) * tt_log L * (32 * (k_c : ℝ)) ≤ (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2 :=
                      mul_le_mul hsq1 hkc_sq (by positivity) (sq_nonneg _)
                  _ = ((tt_log L : ℝ) * tq_sqrt L) ^ 2 := by ring
              · dsimp [tDelta_1]; push_cast
                have := mul_le_mul_of_nonneg_right h4K (Nat.cast_nonneg (α := ℝ) (tt_log L)); linarith
            exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg hb)).trans (exp_neg_nat_le_half_pow _)) (by norm_num))
      exact (by convert hres_c using 2; funext l; by_cases h : CoarseTupleGoodA A L l <;> simp [h] : geomRealTupleExpect k_c _ ≤ _).trans (mul_le_mul_of_nonneg_left hE_ge (by positivity))
    have hff : geomRealTupleExpect M (Ff t) ≤ ((L : ℝ) + 2) * E := by
      have hFf_eq : geomRealTupleExpect M (Ff t) = geomRealTupleExpect (t - k_c) (fun s => if ¬ FineTupleGoodA A L (t - k_c) s.reverse then (1 : ℝ) else 0) :=
        htd 0 (t - k_c) (fun s => if ¬ FineTupleGoodA A L (t - k_c) s.reverse then (1 : ℝ) else 0) (by omega)
      rw [hFf_eq, geomRealTupleExpect_reverse (t - k_c) (fun s => if ¬ FineTupleGoodA A L (t - k_c) s then (1 : ℝ) else 0) (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
      have hmin_t : min ((tDelta_S L : ℝ) ^ 2 / (32 * (M : ℝ))) ((tDelta_S L : ℝ) / 8) ≤ min ((tDelta_S L : ℝ) ^ 2 / (32 * ((t - k_c : ℕ) : ℝ))) ((tDelta_S L : ℝ) / 8) :=
        min_le_min_right _ (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num : (0 : ℝ) < 32) (by exact_mod_cast (by omega : 0 < t - k_c))) (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : t - k_c ≤ M)) (by norm_num)))
      have hdev_t : 2 * Real.exp (-(min ((tDelta_S L : ℝ) ^ 2 / (32 * ((t - k_c : ℕ) : ℝ))) ((tDelta_S L : ℝ) / 8))) ≤ 2 * (1 / 2 : ℝ) ^ ((2 * A + 30) * tt_log L) :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmin_t)) (by norm_num)).trans hdev.1
      have hK_t : ∀ l : List ℕ, l.length = t - k_c → (∀ a ∈ l, 1 ≤ a) → PrefixGood (dPA A L) l → 2 * (t - k_c) ≤ l.sum + tDelta_S L → l.sum ≤ 2 * (t - k_c) + tDelta_S L → FineTupleGoodA A L (t - k_c) l := by
        intro l hl hp hpg h1 h2
        refine ⟨hl, hp, ?_, hpg, h1, h2⟩
        have hΔ := tDelta_S_le_div_50 hL
        have h33 := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L)
        have htm : t - k_c ≤ tM_max L := by dsimp [M] at ht2; omega
        have h50 := Nat.mul_div_le L 50
        dsimp [tK_sum, tM_max] at htm ⊢; omega
      have hres := tupleGoodA_bad_expect_le (by omega) (by omega) (FineTupleGoodA A L (t - k_c)) hK_t hdev_t
      exact (by convert hres using 2; funext l; by_cases h : FineTupleGoodA A L (t - k_c) l <;> simp [h] : geomRealTupleExpect (t - k_c) _ ≤ _).trans (mul_le_mul_of_nonneg_left hE_ge (by positivity))
    linarith
  have hSe_le : (Se.card : ℝ) ≤ L := by exact_mod_cast (by rw [Nat.card_Icc]; have := Nat.mul_div_le L 200; dsimp [k_c, tk_coarse]; omega : Se.card ≤ L)
  have hSl_le : (Sl.card : ℝ) ≤ L := by exact_mod_cast (by rw [Nat.card_Icc]; omega : Sl.card ≤ L)
  have hM_le_r : (M : ℝ) ≤ L := by exact_mod_cast hM_le
  have hE_nn : 0 ≤ E := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast (by omega : 4 ≤ L)
  have hSe_bd : (Se.card : ℝ) * (2 * E) ≤ 2 * (L : ℝ) * E := by
    have := mul_le_mul_of_nonneg_right hSe_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hE_nn); linarith
  have hSl_bd : (Sl.card : ℝ) * (2 * ((L : ℝ) + 2) * E) ≤ (2 * (L : ℝ) ^ 2 + 4 * (L : ℝ)) * E := by
    have := mul_le_mul_of_nonneg_right hSl_le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ (L : ℝ) + 2)) hE_nn); linarith
  have hM_bd : (M : ℝ) * E ≤ (L : ℝ) * E := mul_le_mul_of_nonneg_right hM_le_r hE_nn
  have hpoly : 2 * (L : ℝ) ^ 2 + 7 * (L : ℝ) + 2 ≤ 4 * (L : ℝ) ^ 2 + 8 := by nlinarith [hL4]
  calc geomRealTupleExpect M (fun l => if ¬ TrajTupleGoodA A L l then (1 : ℝ) else 0)
      ≤ (M : ℝ) * E + 2 * E + (Se.card : ℝ) * (2 * E) + (Sl.card : ℝ) * (2 * ((L : ℝ) + 2) * E) := by linarith
    _ ≤ (L : ℝ) * E + 2 * E + 2 * (L : ℝ) * E + (2 * (L : ℝ) ^ 2 + 4 * (L : ℝ)) * E := by linarith
    _ = (2 * (L : ℝ) ^ 2 + 7 * (L : ℝ) + 2) * E := by ring
    _ ≤ (4 * (L : ℝ) ^ 2 + 8) * E := mul_le_mul_of_nonneg_right hpoly hE_nn

/-! ## 3. `z_mid` Error Bound & One-Sided `oddShell` Lower Bound -/

lemma sum_z_l1_zmid_error_A_le {A c B m' : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hL : 2 ^ 32 ≤ Nat.log 2 B) (hc_L : 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B)
    (hgap : Nat.log 2 c + 1 + dJA A (Nat.log 2 B) + 2 * dPA A (Nat.log 2 B) + 30 ≤ Nat.log 2 B / 2000) (hm_hi : m' ≤ tM_max (Nat.log 2 B)) (errFun : ZMod (3 ^ m') → ℝ) (herr_nn : ∀ w, 0 ≤ errFun w) :
    let L := Nat.log 2 B; letI := neZero_three_pow m'
    ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) ≤ 2 * (2 : ℝ) ^ dJA A L * ∑ w : ZMod (3 ^ m'), errFun w := by
  dsimp only; set L := Nat.log 2 B; let k_c := tk_coarse L; let K_s := tK_sum L; let Q := 3 ^ (k_c + m')
  have : NeZero (3 ^ m') := neZero_three_pow m'; have : NeZero Q := neZero_three_pow (k_c + m')
  have hQ_le : Q ≤ B / 2 := (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hm_hi _)).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < c)).trans (c_mul_three_pow_kc_add_Mmax_le_half_B hL hc_L))
  have hB_pos : 1 ≤ B := Nat.pos_of_ne_zero (by intro h0; subst h0; exact absurd hL (by decide)); have hQ_pos : 1 ≤ Q := Nat.pow_pos (by decide)
  let L_c : Finset (List ℕ) := (boundedLists k_c K_s).filter (CoarseTupleGoodA A L)
  have hcount : ∀ l₁ ∈ L_c, ∀ w : ZMod (3 ^ m'), (((Finset.Icc 0 B).filter (fun z => CoarseValidA A c B z hc3 l₁ ∧ ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) ≤ 2 * (B : ℝ) / (Q : ℝ) := fun l₁ _ w => by
    let S := (Finset.Icc 0 B).filter (fun z => CoarseValidA A c B z hc3 l₁ ∧ ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w)
    have huniq : ∃ r₀ : ℕ, ∀ z ∈ S, z % Q = r₀ := by
      by_cases hne : S.Nonempty
      · obtain ⟨z0, hz0⟩ := hne; refine ⟨z0 % Q, fun z hz => ?_⟩
        have hunit : IsUnit ((2 ^ l₁.sum : ℕ) : ZMod Q) := (ZMod.isUnit_iff_coprime _ _).mpr ((by decide : Nat.Coprime 2 3).pow l₁.sum (k_c + m'))
        have heq_u : ∀ u ∈ S, ((2 ^ l₁.sum : ℕ) : ZMod Q) * (u : ZMod Q) = ((3 ^ k_c * w.val + c * syracIterScaledNat l₁.sum l₁ : ℕ) : ZMod Q) := fun u hu => by
          rcases Finset.mem_filter.mp hu with ⟨_, hcv, hw⟩; have hdiv := (coarseValidA_zMid_props hc_odd hc3 hL hgap hcv).2.2.2.2.1; set zm := zMidOfC c L u l₁
          have hmv : zm % 3 ^ m' = w.val := by simpa [ZMod.val_natCast, ZMod.val_lt] using congrArg ZMod.val (show (zm : ZMod (3 ^ m')) = (w.val : ZMod (3 ^ m')) by simpa using hw)
          have hzm_split : zm = w.val + 3 ^ m' * (zm / 3 ^ m') := by
            have := Nat.div_add_mod zm (3 ^ m'); omega
          have hnat : 2 ^ l₁.sum * u = (3 ^ k_c * w.val + c * syracIterScaledNat l₁.sum l₁) + Q * (zm / 3 ^ m') := by
            rw [← hdiv]; conv_lhs => rw [hzm_split]
            dsimp [Q]; rw [pow_add]; ring
          simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using congrArg (Nat.cast : ℕ → ZMod Q) hnat
        simpa [ZMod.val_natCast] using congrArg ZMod.val (hunit.mul_left_cancel ((heq_u z hz).trans (heq_u z0 hz0).symm))
      · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hne⟩
    obtain ⟨r₀, hr₀⟩ := huniq; have hcard_n : S.card ≤ B / Q + 1 := by simpa [Finset.card_range] using Finset.card_le_card_of_injOn (fun z => z / Q) (fun z hz => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1).2)))) (fun x hx y hy hxy => by dsimp only at hxy; rw [← Nat.div_add_mod x Q, ← Nat.div_add_mod y Q, hxy, hr₀ x (Finset.mem_coe.mp hx), hr₀ y (Finset.mem_coe.mp hy)])
    have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
    have hdiv_B : ((B / Q : ℕ) : ℝ) ≤ (B : ℝ) / (Q : ℝ) := (le_div_iff₀ hQr).mpr (by exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le B Q : (B / Q) * Q ≤ B))
    have h1_B : (1 : ℝ) ≤ (B : ℝ) / (Q : ℝ) := (le_div_iff₀ hQr).mpr (by exact_mod_cast (by omega : 1 * Q ≤ B))
    have hS_r : (S.card : ℝ) ≤ ((B / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_n
    rw [mul_div_assoc]; linarith
  have hpoint : ∀ z ∈ Finset.Icc 0 B, ∀ l₁ ∈ GoodCoarseA A c B z hc3, (3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ) ≤ 2 * (Q : ℝ) * (2 : ℝ) ^ dJA A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ)) := fun z _ l₁ hl₁ => by
    have hcv := (Finset.mem_filter.mp hl₁).2; have hp := coarseValidA_zMid_props hc_odd hc3 hL hgap hcv; have hzm : (0 : ℝ) < (zMidOfC c L z l₁ : ℝ) := Nat.cast_pos.mpr hp.1; have hz : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hcv.1
    have h2zm : (2 : ℝ) ^ l₁.sum * (z : ℝ) ≤ 2 * (3 : ℝ) ^ k_c * (zMidOfC c L z l₁ : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2
    have hQr : (Q : ℝ) = (3 : ℝ) ^ k_c * (3 : ℝ) ^ m' := by dsimp [Q]; rw [pow_add]; push_cast; ring
    exact ((div_le_div_iff₀ hzm hz).mpr (by rw [hQr]; calc (3 : ℝ) ^ m' * z = (3 : ℝ) ^ m' * ((1 / 2 : ℝ) ^ l₁.sum * ((2 : ℝ) ^ l₁.sum * z)) := by rw [one_div, inv_pow, inv_mul_cancel_left₀ (by positivity)]
        _ ≤ (3 : ℝ) ^ m' * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (3 : ℝ) ^ k_c * zMidOfC c L z l₁)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2zm (by positivity)) (by positivity)
        _ = _ := by ring) : _ ≤ 2 * (Q : ℝ) * (1 / 2 : ℝ) ^ l₁.sum / (z : ℝ)).trans ((div_le_div_iff₀ hz (by positivity)).mpr ((mul_le_mul_of_nonneg_left (by exact_mod_cast hcv.2.2.2.1.le : (3 * (B : ℝ)) ≤ (2 : ℝ) ^ dJA A L * z) (by positivity)).trans_eq (by ring)))
  let F_w (z : ℕ) (l₁ : List ℕ) : ℝ :=
    if CoarseValidA A c B z hc3 l₁ then ∑ w : ZMod (3 ^ m'), if ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w then (2 * (Q : ℝ) * (2 : ℝ) ^ dJA A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w else 0 else 0
  have hswap : ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseA A c B z hc3, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
      ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ L_c, F_w z l₁ := Finset.sum_le_sum fun z hz => by
    calc ∑ l₁ ∈ GoodCoarseA A c B z hc3, ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))
        ≤ ∑ l₁ ∈ GoodCoarseA A c B z hc3, F_w z l₁ := Finset.sum_le_sum fun l₁ hl₁ => by
          have hcv : CoarseValidA A c B z hc3 l₁ := (Finset.mem_filter.mp hl₁).2
          have heq_w : F_w z l₁ = (2 * (Q : ℝ) * (2 : ℝ) ^ dJA A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) := by
            dsimp only [F_w]; rw [ite_eq_left hcv, Finset.sum_ite_eq Finset.univ]; simp
          rw [heq_w]; exact mul_le_mul_of_nonneg_right (hpoint z hz l₁ hl₁) (herr_nn _)
      _ ≤ ∑ l₁ ∈ L_c, F_w z l₁ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun l₁ hl₁ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl₁).1, (Finset.mem_filter.mp hl₁).2.2.2.2.2.1⟩)
          (fun l₁ _ _ => by
            dsimp only [F_w]; split_ifs
            · exact Finset.sum_nonneg fun _ _ => by split_ifs; exact mul_nonneg (by positivity) (herr_nn _); exact le_rfl
            · exact le_rfl)
  have hB_r : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos; have hQ_r : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
  have hl1 : ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum ≤ 1 := (by simpa using Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ : L_c ⊆ _) (fun _ _ _ => by positivity) : _ ≤ ∑ l₁ ∈ boundedLists k_c K_s, (1 / 2 : ℝ) ^ l₁.sum * 1).trans ((sum_boundedLists_le_geomRealTupleExpect k_c K_s _ (fun _ _ _ => by norm_num)).trans_eq (geomRealTupleExpect_const_one k_c))
  have hrw : (∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ L_c, F_w z l₁) = ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ m'), (2 * (Q : ℝ) * (2 : ℝ) ^ dJA A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w * (((Finset.Icc 0 B).filter (fun z => CoarseValidA A c B z hc3 l₁ ∧ ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l₁ _ => ?_
    trans ∑ z ∈ Finset.Icc 0 B, ∑ w : ZMod (3 ^ m'), if CoarseValidA A c B z hc3 l₁ ∧ ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w then (2 * (Q : ℝ) * (2 : ℝ) ^ dJA A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w else 0
    · exact Finset.sum_congr rfl fun z _ => by dsimp only [F_w]; by_cases hcv : CoarseValidA A c B z hc3 l₁ <;> simp [hcv]
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hrw] at hswap
  have hbound : ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ m'), (2 * (Q : ℝ) * (2 : ℝ) ^ dJA A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w * (((Finset.Icc 0 B).filter (fun z => CoarseValidA A c B z hc3 l₁ ∧ ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) ≤
      ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ m'), (1 / 2 : ℝ) ^ l₁.sum * ((4 / 3 : ℝ) * (2 : ℝ) ^ dJA A L * errFun w) :=
    Finset.sum_le_sum fun l₁ hl₁ => Finset.sum_le_sum fun w _ =>
      (mul_le_mul_of_nonneg_left (hcount l₁ hl₁ w) (mul_nonneg (by positivity) (herr_nn w))).trans_eq (by field_simp [hB_r.ne', hQ_r.ne']; ring)
  calc _ ≤ ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ m'), (1 / 2 : ℝ) ^ l₁.sum * ((4 / 3 : ℝ) * (2 : ℝ) ^ dJA A L * errFun w) := hswap.trans hbound
    _ = (∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum) * ((4 / 3 : ℝ) * (2 : ℝ) ^ dJA A L * ∑ w : ZMod (3 ^ m'), errFun w) := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 1 * ((4 / 3 : ℝ) * (2 : ℝ) ^ dJA A L * ∑ w : ZMod (3 ^ m'), errFun w) := mul_le_mul_of_nonneg_right hl1 (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => herr_nn _))
    _ ≤ _ := by
      have hnn : 0 ≤ (2 : ℝ) ^ dJA A L * ∑ w : ZMod (3 ^ m'), errFun w :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => herr_nn _)
      linarith


end
end PostTaoBridge.OddCUnconditionalTopTransferBase

/- APAF Bioinformatics | OddCUnconditionalTopTransferBase.lean | Approved | 2026-12-30 -/
