/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCBSplineScaledTailCore

/-!
# `A`-Scaled Coarse Valid Set, `z_mid` Bounds, & Backward `nBackOfC` Bijection

Modular foundation for `OddCBSplineSmoothedRecursionBase.lean` (zero `MeasureTheory` tokens,
zero `maxHeartbeats`, zero `sorry`, zero `native_decide`):
1. `CoarseValidC_A`, `GoodCoarseFinsetC_A`, `K_coarseC_A`, `coarseValidC_A_zMid_props`.
2. `sum_z_l1_zmid_error_le_odd_c_A` (`≤ 2 * 2^(tD_jump_A A L) * ∑ errFun`) and
   1-line corollary `sum_K_coarseC_A_le`.
3. `fineTupleGoodA_inv_approx_nBackC` (multiplicative + `log2R` error `≤ 4 * (1/2)^(tD0_A A L + 10)`).
4. `InteriorFineListsA`, `trajGoodA_passOptC_backward`, `bspline_pair_forward_odd_c_A`,
   `bsplineTriplesC_injOn`, and `A_u'` window bounds for Lane 2's renewal theorem.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCBSplineCoarseBackwardBase

open scoped BigOperators
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageShellBadTailCore
open PostTaoBridge.OddCFirstPassageNoneTailCore
open PostTaoBridge.OddCFirstPassageCoarseCouplingCore
open PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore
open PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore
open PostTaoBridge.OddCBSplineScaledChernoffAndCoverBase
open PostTaoBridge.OddCBSplineScaledTailCore

noncomputable section

/-! ## 1. `A`-Scaled Coarse Valid Set & `z_mid` Bounds -/

lemma coarseTupleGoodA_scale_gap {c A L : ℕ} (hL : L0_A A ≤ L)
    (hc_L : 5000 * (Nat.log 2 c + 1) ≤ L) {l₁ : List ℕ} (hc : CoarseTupleGoodA A L l₁) :
    c * 3 ^ tk_coarse L * 2 ^ (tD_jump_A A L + 2 * tD0_A A L + tt_log L + 18) ≤ 2 ^ l₁.sum := by
  have hx := A_scale_extra_facts hL
  have htt_D : tt_log L ≤ tD_jump_A A L := by dsimp [tD_jump_A]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hk_lt : L ≤ 200 * tk_coarse L + 199 := by dsimp [tk_coarse]; have := Nat.lt_div_mul_add (by norm_num : 0 < 200) (a := L); omega
  have hk5 : 5 * (tk_coarse L / 5) ≤ tk_coarse L := Nat.mul_div_le _ 5
  have hsum_lo : 2 * tk_coarse L ≤ l₁.sum + tDelta_1_A A L := hc.2.2.2.2.1
  have hexp : (Nat.log 2 c + 1) + 8 * (tk_coarse L / 5 + 1) + (tD_jump_A A L + 2 * tD0_A A L + tt_log L + 18) ≤ l₁.sum := by
    omega
  calc c * 3 ^ tk_coarse L * 2 ^ (tD_jump_A A L + 2 * tD0_A A L + tt_log L + 18)
      ≤ 2 ^ (Nat.log 2 c + 1) * 2 ^ (8 * (tk_coarse L / 5 + 1)) * 2 ^ (tD_jump_A A L + 2 * tD0_A A L + tt_log L + 18) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.lt_pow_succ_log_self Nat.one_lt_two c).le (three_pow_le_two_pow_85 _))
    _ = 2 ^ ((Nat.log 2 c + 1) + 8 * (tk_coarse L / 5 + 1) + (tD_jump_A A L + 2 * tD0_A A L + tt_log L + 18)) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ l₁.sum := two_pow_le_of_le_L hexp

def CoarseValidC_A (c A B z : ℕ) (hc3 : c % 3 ≠ 0) (l₁ : List ℕ) : Prop :=
  let L := Nat.log 2 B; letI := neZero_three_pow (tk_coarse L)
  1 ≤ z ∧ z ≤ B ∧ z % 2 = 1 ∧ 3 * B < 2 ^ tD_jump_A A L * z ∧
    CoarseTupleGoodA A L l₁ ∧
    (mulOddCEquiv (c : ℤ) (tk_coarse L) (by omega)).symm (z : ZMod (3 ^ tk_coarse L)) =
      syracIterOffset (halfMod3Pow (tk_coarse L)) l₁ ∧
    ∀ j < tk_coarse L, B < (syrOddStepC c)^[j] (zMidOfC c L z l₁)

theorem coarseValidC_A_zMid_props {c A B z : ℕ} {l₁ : List ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hL : L0_A A ≤ Nat.log 2 B) (hc_L : 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B)
    (hcv : CoarseValidC_A c A B z hc3 l₁) :
    let L := Nat.log 2 B; let k_c := tk_coarse L; let z_mid := zMidOfC c L z l₁
    1 ≤ z_mid ∧ z_mid % 2 = 1 ∧
      (syrHalvingTupleC c k_c z_mid).reverse = l₁ ∧
      (syrOddStepC c)^[k_c] z_mid = z ∧
      3 ^ k_c * z_mid + c * syracIterScaledNat l₁.sum l₁ = 2 ^ l₁.sum * z ∧
      c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * B ≤ z_mid ∧
      2 ^ l₁.sum * z ≤ 2 * 3 ^ k_c * z_mid := by
  dsimp only
  set L := Nat.log 2 B; set k_c := tk_coarse L; set z_mid := zMidOfC c L z l₁
  rcases hcv with ⟨hz_pos, hz_le, hz_odd, hjump, hcg, hmod, _⟩
  have hx := A_scale_extra_facts hL; have hL32 : 2 ^ 32 ≤ L := hx.2.2.2.2.2
  have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hgap := coarseTupleGoodA_scale_gap hL hc_L hcg
  have hlt_sc : syracIterScaledNat l₁.sum l₁ < 3 ^ k_c * 2 ^ l₁.sum := by
    simpa [hcg.1] using syracIterScaledNat_lt_three_pow_mul_two_pow l₁
  have hB_ne : B ≠ 0 := by intro h0; subst h0; have : 2 ^ 32 ≤ 0 := hL32; norm_num at this
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 hB_ne
  have hk_le_L : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have hk5 : 5 * (k_c / 5) ≤ k_c := Nat.mul_div_le k_c 5
  have h2c3kc_le_z : 2 * c * 3 ^ k_c ≤ z := by
    have hpow_z : 2 * c * 3 ^ k_c * 2 ^ tD_jump_A A L ≤ z * 2 ^ tD_jump_A A L :=
      calc 2 * c * 3 ^ k_c * 2 ^ tD_jump_A A L
          ≤ 2 * 2 ^ (Nat.log 2 c + 1) * 2 ^ (8 * (k_c / 5 + 1)) * 2 ^ tD_jump_A A L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self Nat.one_lt_two c).le)
              (three_pow_le_two_pow_85 k_c))
        _ = 2 ^ (1 + (Nat.log 2 c + 1) + 8 * (k_c / 5 + 1) + tD_jump_A A L) := by
            rw [show 2 * 2 ^ (Nat.log 2 c + 1) = 2 ^ (1 + (Nat.log 2 c + 1)) by rw [pow_add, pow_one]; ring,
              ← pow_add, ← pow_add]
        _ ≤ 2 ^ L := two_pow_le_of_le_L (by omega)
        _ ≤ 3 * B := by omega
        _ ≤ z * 2 ^ tD_jump_A A L := by rw [mul_comm z]; exact hjump.le
    exact Nat.le_of_mul_le_mul_right hpow_z (Nat.pow_pos Nat.zero_lt_two)
  have hsc_lt_half : 2 * (c * syracIterScaledNat l₁.sum l₁) ≤ 2 ^ l₁.sum * z :=
    calc 2 * (c * syracIterScaledNat l₁.sum l₁) ≤ 2 * (c * (3 ^ k_c * 2 ^ l₁.sum)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c hlt_sc.le)
      _ = (2 * c * 3 ^ k_c) * 2 ^ l₁.sum := by ring
      _ ≤ z * 2 ^ l₁.sum := Nat.mul_le_mul_right _ h2c3kc_le_z
      _ = 2 ^ l₁.sum * z := by ring
  have hsc_lt : syracuseTupleCC c l₁.reverse < 2 ^ l₁.reverse.sum * z := by
    rw [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, List.reverse_reverse, List.sum_reverse]
    have hlt1 := Nat.mul_lt_mul_of_pos_left hlt_sc (show 0 < c by omega)
    have h1 : c * 3 ^ k_c ≤ 2 * c * 3 ^ k_c := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)
    rw [mul_comm (2 ^ l₁.sum) z]
    exact lt_of_lt_of_le hlt1 (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (h1.trans h2c3kc_le_z))
  have hbij := backward_syracuse_bijection_odd_c hc_odd hc3 hk_pos hz_pos hz_odd l₁.reverse
    (by rw [List.length_reverse, hcg.1]) (fun a ha => hcg.2.1 a (List.mem_reverse.mp ha))
  obtain ⟨m, hm_pos, hm_odd, hm_tup, hm_iter⟩ := hbij.1.mpr ⟨by simpa using hmod, hsc_lt⟩
  have hm_eq : m = z_mid := by
    simpa [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, z_mid, zMidOfC, k_c] using
      hbij.2 m hm_pos hm_odd hm_tup hm_iter
  rw [hm_eq] at hm_pos hm_odd hm_tup hm_iter
  have hfwd : 3 ^ k_c * z_mid + c * syracIterScaledNat l₁.sum l₁ = 2 ^ l₁.sum * z := by
    have h := forward_syracuse_scaled_eq_odd_c c k_c z_mid hm_pos
    rw [hm_tup, hm_iter, List.sum_reverse, syracuseTupleCC_eq_mul_syracIterScaledNat_reverse,
      List.sum_reverse, List.reverse_reverse] at h; exact h.symm
  have h2zm : 2 ^ l₁.sum * z ≤ 2 * 3 ^ k_c * z_mid := by
    have hsc_le : c * syracIterScaledNat l₁.sum l₁ ≤ 3 ^ k_c * z_mid := by
      have : 2 * (c * syracIterScaledNat l₁.sum l₁) ≤ 3 ^ k_c * z_mid + c * syracIterScaledNat l₁.sum l₁ := by
        rw [hfwd]; exact hsc_lt_half
      rw [two_mul] at this; exact Nat.le_of_add_le_add_right this
    have : 3 ^ k_c * z_mid + c * syracIterScaledNat l₁.sum l₁ ≤ 3 ^ k_c * z_mid + 3 ^ k_c * z_mid :=
      Nat.add_le_add_left hsc_le _
    rw [hfwd, ← two_mul, ← mul_assoc] at this; exact this
  have hzmid_big : c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * B ≤ z_mid := by
    have hmul : (2 * 3 ^ k_c) * (c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * B) ≤ 2 ^ l₁.sum * z := by
      have hpow : 2 ^ (tD_jump_A A L + 2 * tD0_A A L + tt_log L + 18) =
          2 ^ tD_jump_A A L * (2 ^ (2 * tD0_A A L + tt_log L + 14) * 16) := by
        rw [show tD_jump_A A L + 2 * tD0_A A L + tt_log L + 18 = tD_jump_A A L + ((2 * tD0_A A L + tt_log L + 14) + 4) by omega,
          pow_add, pow_add]; norm_num
      have h1 : (2 * 3 ^ k_c) * (c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * B) ≤
          (c * 3 ^ k_c * 2 ^ (tD_jump_A A L + 2 * tD0_A A L + tt_log L + 18)) * z := by
        rw [hpow]
        calc (2 * 3 ^ k_c) * (c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * B)
            ≤ (c * 3 ^ k_c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * 16) * (3 * B) := by
              rw [show (c * 3 ^ k_c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * 16) * (3 * B) = 48 * (c * 3 ^ k_c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * B) by ring,
                show (2 * 3 ^ k_c) * (c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * B) = 2 * (3 ^ k_c * (c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * B)) by ring]
              have : 3 ^ k_c * (c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * B) = c * 3 ^ k_c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * B := by ring
              rw [this]; exact Nat.mul_le_mul_right _ (by norm_num)
          _ ≤ (c * 3 ^ k_c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * 16) * (2 ^ tD_jump_A A L * z) := Nat.mul_le_mul_left _ hjump.le
          _ = _ := by ring
      exact h1.trans (Nat.mul_le_mul_right z hgap)
    exact Nat.le_of_mul_le_mul_left (hmul.trans h2zm) (by positivity)
  exact ⟨hm_pos, hm_odd, by simpa using congrArg List.reverse hm_tup, hm_iter, hfwd, hzmid_big, h2zm⟩

/-! ## 2. `GoodCoarseFinsetC_A`, `K_coarseC_A`, & `z_mid` Sum Bound -/

def GoodCoarseFinsetC_A (c A B z : ℕ) (hc3 : c % 3 ≠ 0) : Finset (List ℕ) :=
  letI := Classical.decPred (CoarseValidC_A c A B z hc3)
  let L := Nat.log 2 B
  (boundedLists (tk_coarse L) (tK_sum L)).filter (fun l₁ => CoarseValidC_A c A B z hc3 l₁)

theorem mem_goodCoarseFinsetC_A_iff {c A B z : ℕ} {hc3 : c % 3 ≠ 0} {l₁ : List ℕ} :
    l₁ ∈ GoodCoarseFinsetC_A c A B z hc3 ↔
      l₁ ∈ boundedLists (tk_coarse (Nat.log 2 B)) (tK_sum (Nat.log 2 B)) ∧ CoarseValidC_A c A B z hc3 l₁ := by
  classical
  unfold GoodCoarseFinsetC_A
  simp

def K_coarseC_A (c A B z : ℕ) (hc3 : c % 3 ≠ 0) : ℝ :=
  let L := Nat.log 2 B; let k_c := tk_coarse L; letI := neZero_three_pow k_c
  ∑ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3,
    syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
      ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ))

theorem K_coarseC_A_nonneg (c A B z : ℕ) (hc3 : c % 3 ≠ 0) : 0 ≤ K_coarseC_A c A B z hc3 :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)

theorem sum_z_l1_zmid_error_le_odd_c_A {c A B m' : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hL : L0_A A ≤ Nat.log 2 B) (hc_L : 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B)
    (hm_hi : m' ≤ tM_max (Nat.log 2 B))
    (errFun : ZMod (3 ^ m') → ℝ) (herr_nn : ∀ w, 0 ≤ errFun w) :
    let L := Nat.log 2 B; letI := neZero_three_pow m'
    ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3,
      ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
        2 * (2 : ℝ) ^ tD_jump_A A L * ∑ w : ZMod (3 ^ m'), errFun w := by
  classical
  dsimp only
  set L := Nat.log 2 B; let k_c := tk_coarse L; let K_s := tK_sum L; let Q := 3 ^ (k_c + m')
  have : NeZero (3 ^ m') := neZero_three_pow m'
  have hx := A_scale_extra_facts hL; have hL32 : 2 ^ 32 ≤ L := hx.2.2.2.2.2
  have hQ_le_halfB : Q ≤ B / 2 :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left hm_hi _)).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < c)).trans (c_mul_three_pow_kc_add_Mmax_le_half_B hL32 hc_L))
  have hQ_pos : 1 ≤ Q := Nat.pow_pos (by norm_num)
  let L_c : Finset (List ℕ) := (boundedLists k_c K_s).filter (fun l₁ => CoarseTupleGoodA A L l₁)
  have hcount : ∀ l₁ ∈ L_c, ∀ w : ZMod (3 ^ m'),
      (((Finset.Icc 0 B).filter (fun z => CoarseValidC_A c A B z hc3 l₁ ∧
          ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) ≤ 2 * (B : ℝ) / (Q : ℝ) := fun l₁ _ w => by
    obtain ⟨r₀, hr₀⟩ := z_mod_3pow_uniq (k₁ := k_c) (k₂ := m') (S₁ := l₁.sum) (sc := c * syracIterScaledNat l₁.sum l₁) (w := w)
    have hsub : (Finset.Icc 0 B).filter (fun z => CoarseValidC_A c A B z hc3 l₁ ∧ ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w) ⊆
        (Finset.Ico 0 (B + 1)).filter (fun z => z % Q = r₀) := fun z hz => by
      rcases Finset.mem_filter.mp hz with ⟨hz_icc, hcv, hw⟩
      have heq := (coarseValidC_A_zMid_props hc_odd hc3 hL hc_L hcv).2.2.2.2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le z, Nat.lt_succ_of_le (Finset.mem_Icc.mp hz_icc).2⟩,
        hr₀ z ⟨le_trans (Nat.le_add_left _ _) heq.le, ⟨zMidOfC c L z l₁, by rw [← heq, Nat.add_sub_cancel, mul_comm]⟩, hw⟩⟩
    have hcard_sub : (((Finset.Icc 0 B).filter (fun z => CoarseValidC_A c A B z hc3 l₁ ∧ ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) ≤
        (((Finset.Ico 0 (B + 1)).filter (fun z => z % Q = r₀)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h1 := hcard_sub.trans (card_Ico_mod_le (B + 1) Q r₀ hQ_pos)
    have hQr_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
    have hQr : 2 * (Q : ℝ) ≤ (B : ℝ) := by
      have : 2 * Q ≤ B := by have := Nat.mul_div_le B 2; linarith
      exact_mod_cast this
    have hQ1 : (1 : ℝ) / (Q : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hQ_pos) hQr_pos.le
    have h2Q : (2 : ℝ) ≤ (B : ℝ) / (Q : ℝ) := (le_div_iff₀ hQr_pos).mpr hQr
    rw [Nat.cast_add, Nat.cast_one, add_div] at h1
    have h2BQ : 2 * (B : ℝ) / (Q : ℝ) = (B : ℝ) / (Q : ℝ) + (B : ℝ) / (Q : ℝ) := by ring
    linarith
  have hpoint : ∀ z ∈ Finset.Icc 0 B, ∀ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3,
      (3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ) ≤ 2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ)) := by
    intro z _ l₁ hl₁; have hcv := (mem_goodCoarseFinsetC_A_iff.mp hl₁).2
    have hp := coarseValidC_A_zMid_props hc_odd hc3 hL hc_L hcv
    have hzm_pos : (0 : ℝ) < (zMidOfC c L z l₁ : ℝ) := Nat.cast_pos.mpr hp.1
    have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hcv.1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ B)
    have h2zm : (2 : ℝ) ^ l₁.sum * (z : ℝ) ≤ 2 * (3 : ℝ) ^ k_c * (zMidOfC c L z l₁ : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2
    have h3B : 3 * (B : ℝ) ≤ (2 : ℝ) ^ tD_jump_A A L * (z : ℝ) := by
      exact_mod_cast (Nat.le_of_lt hcv.2.2.2.1)
    rw [div_le_div_iff₀ hzm_pos (by positivity)]
    calc (3 : ℝ) ^ m' * (3 * (B : ℝ)) ≤ (3 : ℝ) ^ m' * ((2 : ℝ) ^ tD_jump_A A L * (z : ℝ)) := mul_le_mul_of_nonneg_left h3B (by positivity)
      _ = (3 : ℝ) ^ m' * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ l₁.sum * ((2 : ℝ) ^ l₁.sum * (z : ℝ)) := by
          rw [mul_assoc ((3 : ℝ) ^ m' * (2 : ℝ) ^ tD_jump_A A L), ← mul_assoc ((1 / 2 : ℝ) ^ l₁.sum),
            ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul, mul_assoc]
      _ ≤ (3 : ℝ) ^ m' * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ l₁.sum * (2 * (3 : ℝ) ^ k_c * (zMidOfC c L z l₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left h2zm (by positivity)
      _ = 2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ l₁.sum * (zMidOfC c L z l₁ : ℝ) := by
          dsimp [Q]; push_cast; rw [pow_add]; ring
  have hsum_Lc : ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum ≤ 1 := by
    have := sum_boundedLists_le_geomRealTupleExpect k_c K_s (fun l => if CoarseTupleGoodA A L l then 1 else 0)
      (fun _ _ _ => ind01_bd _)
    have h1 : geomRealTupleExpect k_c (fun l => if CoarseTupleGoodA A L l then (1 : ℝ) else 0) ≤ 1 :=
      (geomRealTupleExpect_mono_of_bd k_c 1 (by norm_num) _ (fun _ => 1) (fun _ _ _ => ind01_bd _)
        (fun _ _ _ => ⟨by norm_num, le_rfl⟩) (fun _ _ _ => (ind01_bd _).2)).trans_eq (geomRealTupleExpect_const_one k_c)
    rw [show ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum = ∑ l₁ ∈ boundedLists k_c K_s, (1 / 2 : ℝ) ^ l₁.sum * (if CoarseTupleGoodA A L l₁ then 1 else 0) by
      dsimp [L_c]; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
    linarith
  have hstep1 : ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3,
      ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
      ∑ l₁ ∈ L_c, (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) *
        ∑ w : ZMod (3 ^ m'), errFun w * (((Finset.Icc 0 B).filter (fun z => CoarseValidC_A c A B z hc3 l₁ ∧
          ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) := by
    refine le_trans (Finset.sum_le_sum (g := fun z => ∑ l₁ ∈ L_c, if CoarseValidC_A c A B z hc3 l₁ then
        (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) else 0)
        fun z hz => ?_) ?_
    · calc _ ≤ ∑ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3,
              (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) :=
            Finset.sum_le_sum fun l₁ hl₁ => mul_le_mul_of_nonneg_right (hpoint z hz l₁ hl₁) (herr_nn _)
        _ = _ := by
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
            ext l₁
            simp only [GoodCoarseFinsetC_A, L_c, Finset.mem_filter]
            exact ⟨fun ⟨hb, hcv⟩ => ⟨⟨hb, hcv.2.2.2.2.1⟩, hcv⟩, fun ⟨⟨hb, _⟩, hcv⟩ => ⟨hb, hcv⟩⟩
    · rw [Finset.sum_comm]; refine Finset.sum_le_sum fun l₁ _ => ?_
      rw [show (∑ z ∈ Finset.Icc 0 B, if CoarseValidC_A c A B z hc3 l₁ then
            (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) else 0) =
          (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) *
            ∑ z ∈ (Finset.Icc 0 B).filter (fun z => CoarseValidC_A c A B z hc3 l₁), errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) by
        rw [Finset.mul_sum, Finset.sum_filter]]
      refine le_of_eq (congrArg _ ?_)
      rw [show ∑ w : ZMod (3 ^ m'), errFun w * (((Finset.Icc 0 B).filter (fun z => CoarseValidC_A c A B z hc3 l₁ ∧
            ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) =
          ∑ w : ZMod (3 ^ m'), ∑ z ∈ (Finset.Icc 0 B).filter (fun z => CoarseValidC_A c A B z hc3 l₁),
            if ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w then errFun w else 0 from Finset.sum_congr rfl fun w _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_ite_eq Finset.univ]; simp
  refine hstep1.trans ?_
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ B)
  have hQ_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  calc _ ≤ ∑ l₁ ∈ L_c, (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) *
            ((2 * (B : ℝ) / (Q : ℝ)) * ∑ w : ZMod (3 ^ m'), errFun w) :=
          Finset.sum_le_sum fun l₁ hl₁ => mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hcount l₁ hl₁ w) (herr_nn w)).trans_eq (by rw [← Finset.sum_mul, mul_comm])) (by positivity)
    _ = ((4 / 3 : ℝ) * (2 : ℝ) ^ tD_jump_A A L * ∑ w : ZMod (3 ^ m'), errFun w) * ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum := by
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_
          field_simp [hB_pos.ne', hQ_r.ne']; ring
    _ ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ tD_jump_A A L * ∑ w : ZMod (3 ^ m'), errFun w :=
          (mul_le_mul_of_nonneg_left hsum_Lc (by
            exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (Finset.sum_nonneg fun w _ => herr_nn w))).trans_eq (mul_one _)
    _ ≤ _ := by
          have hp : 0 ≤ (2 : ℝ) ^ tD_jump_A A L * ∑ w : ZMod (3 ^ m'), errFun w :=
            mul_nonneg (pow_nonneg (by norm_num) _) (Finset.sum_nonneg fun w _ => herr_nn w)
          rw [mul_assoc (4 / 3 : ℝ), mul_assoc (2 : ℝ)]
          exact mul_le_mul_of_nonneg_right (by norm_num : (4 / 3 : ℝ) ≤ 2) hp

/-- 1-line corollary: `∑ z, K_coarseC_A ≤ 2 * 2 ^ tD_jump_A A L`. -/
theorem sum_K_coarseC_A_le {c A B : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hL : L0_A A ≤ Nat.log 2 B) (hc_L : 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B) :
    ∑ z ∈ Finset.Icc 0 B, K_coarseC_A c A B z hc3 ≤ 2 * (2 : ℝ) ^ tD_jump_A A (Nat.log 2 B) := by
  set L := Nat.log 2 B; set k_c := tk_coarse L; have : NeZero (3 ^ k_c) := neZero_three_pow k_c
  have hk_le : k_c ≤ tM_max L := by
    have hL32 := (A_scale_extra_facts hL).2.2.2.2.2; dsimp [k_c, tk_coarse, tM_max]; omega
  let ef : ZMod (3 ^ k_c) → ℝ := fun u => syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm u)
  have h := sum_z_l1_zmid_error_le_odd_c_A hc_odd hc3 hL hc_L hk_le ef (fun _ => syracIterDist_nonneg _ _ _)
  dsimp only at h
  rw [Equiv.sum_comp (mulOddCEquiv (c : ℤ) k_c (by omega)).symm (syracIterDist k_c k_c), syracIterDist_sum_eq_one, mul_one] at h
  exact (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun l₁ _ => mul_comm _ _).le.trans h

/-! ## 3. `A`-Scaled Backward Bijection & Fine-Stage `log2R` Approximation -/

theorem fineTupleGoodA_inv_approx_nBackC {c A B z m' : ℕ} {l₁ l₂ : List ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hL : L0_A A ≤ Nat.log 2 B) (hc_L : 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B)
    (hcv : CoarseValidC_A c A B z hc3 l₁) (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max (Nat.log 2 B))
    (hfg : FineTupleGoodA A (Nat.log 2 B) m' l₂)
    (hmod : letI := neZero_three_pow m';
      (mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c (Nat.log 2 B) z l₁ : ℕ) : ZMod (3 ^ m')) =
        syracIterOffset (halfMod3Pow m') l₂) :
    let z_mid := zMidOfC c (Nat.log 2 B) z l₁; let n := nBackOfC c z_mid m' l₂
    1 ≤ n ∧ n % 2 = 1 ∧ (syrHalvingTupleC c m' n).reverse = l₂ ∧ (syrOddStepC c)^[m'] n = z_mid ∧
      passOptC c B n = some z ∧ (∀ s < m' + tk_coarse (Nat.log 2 B), B < (syrOddStepC c)^[s] n) ∧
      0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ∧
      (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
        (1 / 2 : ℝ) ^ (tD0_A A (Nat.log 2 B) + 10) * (n : ℝ)⁻¹ ∧
      |log2R ((n : ℝ) / 1) - ((l₂.sum : ℝ) - (m' : ℝ) * log2R 3 + log2R (z_mid : ℝ))| ≤
        4 * (1 / 2 : ℝ) ^ (tD0_A A (Nat.log 2 B) + 10) := by
  set L := Nat.log 2 B; set k_c := tk_coarse L; set z_mid := zMidOfC c L z l₁; set n := nBackOfC c z_mid m' l₂
  have hx := A_scale_extra_facts hL; have hL32 : 2 ^ 32 ≤ L := hx.2.2.2.2.2
  have hzp := coarseValidC_A_zMid_props hc_odd hc3 hL hc_L hcv
  have hB_pos : 1 ≤ B := Nat.pos_of_ne_zero (by intro h0; subst h0; have : 2 ^ 32 ≤ 0 := hL32; norm_num at this)
  have hM_le_L : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hL_pow := L_pow_two_tt_log L; have htt := tt_log_ge_34 hL32
  have hm_pow : m' * 2 ^ tD0_A A L ≤ 2 ^ (tD0_A A L + tt_log L) :=
    (Nat.mul_le_mul_right _ (by omega : m' ≤ 2 ^ tt_log L)).trans_eq (by rw [add_comm, pow_add])
  have h2sc_bound : ∀ (u : ℕ) (lu : List ℕ), u ≤ m' → lu.length = u → PrefixGood (tD0_A A L) lu →
      2 ^ (tD0_A A L + 12) * (c * syracIterScaledNat lu.sum lu) ≤ 2 ^ lu.sum * z_mid := fun u lu hu hlen hpg => by
    have hsc : syracIterScaledNat lu.sum lu ≤ u * 2 ^ tD0_A A L * 2 ^ lu.sum := by simpa [hlen] using syracIterScaledNat_le_of_prefixGood hpg
    have h1 : 2 ^ (tD0_A A L + 12) * (c * (u * 2 ^ tD0_A A L)) ≤ z_mid := by
      calc 2 ^ (tD0_A A L + 12) * (c * (u * 2 ^ tD0_A A L))
          = c * (2 ^ (tD0_A A L + 12) * (u * 2 ^ tD0_A A L)) := by ring
        _ ≤ c * (2 ^ (tD0_A A L + 12) * 2 ^ (tD0_A A L + tt_log L)) :=
            Nat.mul_le_mul_left c (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hu).trans hm_pow))
        _ ≤ c * 2 ^ (2 * tD0_A A L + tt_log L + 14) := Nat.mul_le_mul_left c (by
            rw [← pow_add]; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
        _ ≤ c * 2 ^ (2 * tD0_A A L + tt_log L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
        _ ≤ z_mid := hzp.2.2.2.2.2.1
    calc 2 ^ (tD0_A A L + 12) * (c * syracIterScaledNat lu.sum lu)
        ≤ 2 ^ (tD0_A A L + 12) * (c * (u * 2 ^ tD0_A A L * 2 ^ lu.sum)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left c hsc)
      _ = (2 ^ (tD0_A A L + 12) * (c * (u * 2 ^ tD0_A A L))) * 2 ^ lu.sum := by ring
      _ ≤ z_mid * 2 ^ lu.sum := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hsc_lt : syracuseTupleCC c l₂.reverse < 2 ^ l₂.reverse.sum * z_mid := by
    rw [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, List.reverse_reverse, List.sum_reverse]
    have h1 := h2sc_bound m' l₂ le_rfl hfg.1 hfg.2.2.2.1
    have h2 : 1 < 2 ^ (tD0_A A L + 12) := Nat.one_lt_pow (by omega) Nat.one_lt_two
    by_cases h0 : c * syracIterScaledNat l₂.sum l₂ = 0
    · rw [h0]; exact mul_pos (Nat.pow_pos Nat.zero_lt_two) hzp.1
    · exact lt_of_lt_of_le (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero h0) h2) h1
  have hbij := backward_syracuse_bijection_odd_c hc_odd hc3 hm_lo hzp.1 hzp.2.1 l₂.reverse
    (by rw [List.length_reverse, hfg.1]) (fun a ha => hfg.2.1 a (List.mem_reverse.mp ha))
  obtain ⟨u, hu_pos, hu_odd, hu_tup, hu_iter⟩ := hbij.1.mpr ⟨by simpa using hmod, hsc_lt⟩
  have hu_eq : u = n := by simpa [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, n, nBackOfC] using hbij.2 u hu_pos hu_odd hu_tup hu_iter
  rw [hu_eq] at hu_pos hu_odd hu_tup hu_iter
  have hu_tup_rev : (syrHalvingTupleC c m' n).reverse = l₂ := by simpa using congrArg List.reverse hu_tup
  have hclear : ∀ s < m', B < (syrOddStepC c)^[s] n := fun s hs => by
    let v := m' - s; have hpg_v := prefixGood_take (u := v) hfg.2.2.2.1
    have hlv_len : (l₂.take v).length = v := List.length_take_of_le (by rw [hfg.1]; omega)
    have h3v : 3 ^ v ≤ 2 ^ tD0_A A L * 2 ^ (l₂.take v).sum := by
      have hne : l₂.take v ≠ [] := by intro h0; rw [h0] at hlv_len; simp at hlv_len; omega
      simpa [hlv_len] using pow_le_pow_two_of_prefixGood hpg_v hne
    have hfwd := forward_syracuse_scaled_eq_odd_c c v ((syrOddStepC c)^[s] n) (syrOddStepC_iter_pos hu_pos)
    have hiter_eq : (syrOddStepC c)^[v] ((syrOddStepC c)^[s] n) = z_mid := by
      rw [← Function.iterate_add_apply, show v + s = m' by omega, hu_iter]
    have htup_rev : (syrHalvingTupleC c v ((syrOddStepC c)^[s] n)).reverse = l₂.take v := by
      rw [syrHalvingTupleC_reverse_sub_take, show s + v = m' by omega, hu_tup_rev]
    have hsum_rev : (syrHalvingTupleC c v ((syrOddStepC c)^[s] n)).sum = (l₂.take v).sum := by
      rw [← List.sum_reverse, htup_rev]
    rw [hiter_eq, syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, htup_rev, hsum_rev] at hfwd
    have h2sc := h2sc_bound v (l₂.take v) (by omega) hlv_len hpg_v
    have h3uy : 2 ^ (l₂.take v).sum * z_mid ≤ 2 * 3 ^ v * (syrOddStepC c)^[s] n := by
      have h2_le : 2 ≤ 2 ^ (tD0_A A L + 12) := le_trans (by norm_num) (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 1 ≤ tD0_A A L + 12))
      have hsc_half : 2 * (c * syracIterScaledNat (l₂.take v).sum (l₂.take v)) ≤ 2 ^ (l₂.take v).sum * z_mid :=
        (Nat.mul_le_mul_right _ h2_le).trans h2sc
      rw [hfwd] at hsc_half ⊢
      have hle : c * syracIterScaledNat (l₂.take v).sum (l₂.take v) ≤ 3 ^ v * (syrOddStepC c)^[s] n := by
        rw [two_mul] at hsc_half; exact Nat.le_of_add_le_add_right hsc_half
      have := Nat.add_le_add_left hle (3 ^ v * (syrOddStepC c)^[s] n)
      rwa [← two_mul, ← mul_assoc] at this
    have hlt_B : 2 * 3 ^ v * B < 2 ^ (l₂.take v).sum * z_mid := by
      set D0 := tD0_A A L
      have h1 : 2 * 3 ^ v * B ≤ 2 ^ (D0 + 1) * B * 2 ^ (l₂.take v).sum := by
        have hm := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 h3v)
        rw [pow_succ']
        calc 2 * 3 ^ v * B ≤ 2 * (2 ^ D0 * 2 ^ (l₂.take v).sum) * B := hm
          _ = 2 * 2 ^ D0 * B * 2 ^ (l₂.take v).sum := by ring
      have h2 : 2 ^ (D0 + 1) < c * 2 ^ (2 * D0 + tt_log L + 14) :=
        lt_of_lt_of_le (Nat.pow_lt_pow_right Nat.one_lt_two (by omega : D0 + 1 < 2 * D0 + tt_log L + 14))
          (Nat.le_mul_of_pos_left _ (by omega : 0 < c))
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h2 hB_pos) (Nat.pow_pos Nat.zero_lt_two))
        ((Nat.mul_le_mul_right _ hzp.2.2.2.2.2.1).trans_eq (by ring)))
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt_B h3uy)
  have hpass : passOptC c B n = some z := passOptC_eq_some_of_first (t := m' + k_c)
    (by rw [add_comm, Function.iterate_add_apply, hu_iter, hzp.2.2.2.1]) hcv.2.1 fun s hs => by
      by_cases hsm : s < m'
      · exact hclear s hsm
      · rw [show s = (s - m') + m' by omega, Function.iterate_add_apply, hu_iter]
        exact hcv.2.2.2.2.2.2 (s - m') (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hsm) hs)
  have hmin : ∀ s < m' + k_c, B < (syrOddStepC c)^[s] n := fun s hs => by
    by_cases hsm : s < m'
    · exact hclear s hsm
    · rw [show s = (s - m') + m' by omega, Function.iterate_add_apply, hu_iter]
      exact hcv.2.2.2.2.2.2 (s - m') (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hsm) hs)
  have hfwd0 : 3 ^ m' * n + c * syracIterScaledNat l₂.sum l₂ = 2 ^ l₂.sum * z_mid := by
    have h := forward_syracuse_scaled_eq_odd_c c m' n hu_pos
    rw [hu_tup, hu_iter, List.sum_reverse, syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, List.sum_reverse, List.reverse_reverse] at h; exact h.symm
  have h2sc0 := h2sc_bound m' l₂ le_rfl hfg.1 hfg.2.2.2.1
  set ε : ℝ := (1 / 2 : ℝ) ^ (tD0_A A L + 10)
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hu_pos
  have hzm_pos_r : (0 : ℝ) < (z_mid : ℝ) := Nat.cast_pos.mpr hzp.1
  have hratio_le : 3 ^ m' * (n : ℝ) ≤ (2 : ℝ) ^ l₂.sum * (z_mid : ℝ) := by exact_mod_cast (by omega : 3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid)
  have hdiff_r : ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ) - (3 : ℝ) ^ m' * (n : ℝ)) ≤ (ε / 4) * ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ)) := by
    have h1 : (2 : ℝ) ^ (tD0_A A L + 12) * ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ) - (3 : ℝ) ^ m' * (n : ℝ)) ≤ (2 : ℝ) ^ l₂.sum * (z_mid : ℝ) := by
      have : 2 ^ (tD0_A A L + 12) * (c * syracIterScaledNat l₂.sum l₂) ≤ 2 ^ l₂.sum * z_mid := h2sc0
      have hc_eq : (2 : ℝ) ^ l₂.sum * (z_mid : ℝ) - (3 : ℝ) ^ m' * (n : ℝ) = (c * syracIterScaledNat l₂.sum l₂ : ℕ) := by
        have hfr : (3 : ℝ) ^ m' * (n : ℝ) + ((c * syracIterScaledNat l₂.sum l₂ : ℕ) : ℝ) = (2 : ℝ) ^ l₂.sum * (z_mid : ℝ) := by exact_mod_cast hfwd0
        linarith
      rw [hc_eq]; exact_mod_cast this
    have heq4 : ε / 4 = ((2 : ℝ) ^ (tD0_A A L + 12))⁻¹ := by
      dsimp [ε]
      rw [one_div, inv_pow, show tD0_A A L + 12 = (tD0_A A L + 10) + 2 by ring, pow_add]
      ring
    rw [heq4, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hinv_nn : 0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum := by
    rw [sub_nonneg, show ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum = (3 : ℝ) ^ m' / ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ)) by rw [one_div, inv_pow]; ring,
      div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hn_pos_r]; linarith
  have hinv_ub : (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤ ε * (n : ℝ)⁻¹ := by
    have h2p : (0 : ℝ) < (2 : ℝ) ^ l₂.sum := pow_pos (by norm_num) _
    rw [show (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum =
      ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ) - (3 : ℝ) ^ m' * (n : ℝ)) / ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ) * (n : ℝ)) by
        rw [one_div, inv_pow]; field_simp [hn_pos_r.ne', hzm_pos_r.ne', h2p.ne'],
      div_le_iff₀ (mul_pos (mul_pos h2p hzm_pos_r) hn_pos_r)]
    have hε_nn : 0 ≤ ε := pow_nonneg (by norm_num) _
    calc _ ≤ (ε / 4) * ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ)) := hdiff_r
      _ ≤ ε * ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (mul_pos h2p hzm_pos_r).le
      _ = ε * (n : ℝ)⁻¹ * ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ) * (n : ℝ)) := by field_simp [hn_pos_r.ne']
  have hlog_err : |log2R ((n : ℝ) / 1) - ((l₂.sum : ℝ) - (m' : ℝ) * log2R 3 + log2R (z_mid : ℝ))| ≤ 4 * ε := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hLHS : log2R ((n : ℝ) / 1) - ((l₂.sum : ℝ) - (m' : ℝ) * log2R 3 + log2R (z_mid : ℝ)) =
        -Real.log (((2 : ℝ) ^ l₂.sum * (z_mid : ℝ)) / ((3 : ℝ) ^ m' * (n : ℝ))) / Real.log 2 := by
      dsimp [log2R]; rw [div_one, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hzm_pos_r.ne', Real.log_mul (by positivity) hn_pos_r.ne',
        Real.log_pow, Real.log_pow]; field_simp [hl2.ne']; ring
    rw [hLHS, neg_div, abs_neg]
    have hge1 : 1 ≤ ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ)) / ((3 : ℝ) ^ m' * (n : ℝ)) := (one_le_div (by positivity)).mpr hratio_le
    have hle_ratio : ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ)) / ((3 : ℝ) ^ m' * (n : ℝ)) ≤ 1 + ε := by
      have hε_half : ε ≤ 1 / 2 := (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (Nat.succ_pos _)).trans_eq (pow_one _)
      have hε_nn : 0 ≤ ε := pow_nonneg (by norm_num) _
      have hP_pos : (0 : ℝ) < (2 : ℝ) ^ l₂.sum * (z_mid : ℝ) := mul_pos (pow_pos (by norm_num) _) hzm_pos_r
      have h1 : (1 - ε / 4) * ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ)) ≤ (3 : ℝ) ^ m' * (n : ℝ) := by linarith
      have h2 : (1 : ℝ) ≤ (1 + ε) * (1 - ε / 4) := by
        have hsq : 0 ≤ ε * (3 / 4 - ε / 4) := mul_nonneg hε_nn (by linarith)
        linarith
      rw [div_le_iff₀ (mul_pos (pow_pos (by norm_num) _) hn_pos_r)]
      exact ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right h2 hP_pos.le)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by linarith))
    have hε_nn : 0 ≤ ε := pow_nonneg (by norm_num) _
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg hge1) hl2.le)]
    exact (div_le_div₀ hε_nn ((Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hge1)).trans (by linarith))
      (by norm_num) hl2_gt.le).trans (by linarith)
  exact ⟨hu_pos, hu_odd, hu_tup_rev, hu_iter, hpass, hmin, hinv_nn, hinv_ub, hlog_err⟩

/-! ## 4. `A`-Scaled Full-Step Fine Lists, Backward Decomposition, & `A_u'` Window Bounds -/

def InteriorFineListsA (c A B m' z_mid : ℕ) (hc3 : c % 3 ≠ 0) : Finset (List ℕ) :=
  let L := Nat.log 2 B; letI := neZero_three_pow m'
  let P : List ℕ → Prop := fun l₂ =>
    FineTupleGoodA A L m' l₂ ∧
      (mulOddCEquiv (c : ℤ) m' (by omega)).symm ((z_mid : ℕ) : ZMod (3 ^ m')) =
        syracIterOffset (halfMod3Pow m') l₂
  letI := Classical.decPred P
  (boundedLists m' (tK_sum L)).filter P

theorem mem_interiorFineListsA_iff {c A B m' z_mid : ℕ} {hc3 : c % 3 ≠ 0} {l₂ : List ℕ} :
    l₂ ∈ InteriorFineListsA c A B m' z_mid hc3 ↔
      l₂ ∈ boundedLists m' (tK_sum (Nat.log 2 B)) ∧ FineTupleGoodA A (Nat.log 2 B) m' l₂ ∧
        (have := neZero_three_pow m';
          (mulOddCEquiv (c : ℤ) m' (by omega)).symm ((z_mid : ℕ) : ZMod (3 ^ m')) =
            syracIterOffset (halfMod3Pow m') l₂) := by
  classical
  unfold InteriorFineListsA
  simp

def BSplineTriplesA (c A B z : ℕ) (hc3 : c % 3 ≠ 0) : Finset (Σ (_ : List ℕ) (_ : ℕ), List ℕ) :=
  let L := Nat.log 2 B; let k_c := tk_coarse L
  (GoodCoarseFinsetC_A c A B z hc3).sigma fun l₁ =>
    (Finset.Icc (k_c + 1) (tM_max L - k_c)).sigma fun m' =>
      InteriorFineListsA c A B m' (zMidOfC c L z l₁) hc3

theorem bsplineTriplesA_injOn {c A : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x : ℝ} (hx : X0_stab_cA c A ≤ x) (z : ℕ) :
    let L := Nat.log 2 ⌊x⌋₊
    Set.InjOn (fun p : Σ (_ : List ℕ) (_ : ℕ), List ℕ => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2)
      ((BSplineTriplesA c A ⌊x⌋₊ z hc3 : Finset _) : Set _) := by
  intro L p₁ hp₁ p₂ hp₂ heq
  rw [Finset.mem_coe, BSplineTriplesA] at hp₁ hp₂
  rcases Finset.mem_sigma.mp hp₁ with ⟨hl1_1, hp1'⟩; rcases Finset.mem_sigma.mp hp1' with ⟨hm_1, hl2_1⟩
  rcases Finset.mem_sigma.mp hp₂ with ⟨hl1_2, hp2'⟩; rcases Finset.mem_sigma.mp hp2' with ⟨hm_2, hl2_2⟩
  obtain ⟨hL, hc_L⟩ := L_ge_L0_A_of_x hx
  have hcv1 := (mem_goodCoarseFinsetC_A_iff.mp hl1_1).2
  have hcv2 := (mem_goodCoarseFinsetC_A_iff.mp hl1_2).2
  have hfl1 := mem_interiorFineListsA_iff.mp hl2_1
  have hfl2 := mem_interiorFineListsA_iff.mp hl2_2
  have hM_eq : tM_max (Nat.log 2 ⌊x⌋₊) - tk_coarse (Nat.log 2 ⌊x⌋₊) ≤ tM_max (Nat.log 2 ⌊x⌋₊) := Nat.sub_le _ _
  have hf1 := fineTupleGoodA_inv_approx_nBackC hc_odd hc3 hL hc_L hcv1 (by have := (Finset.mem_Icc.mp hm_1).1; omega)
    ((Finset.mem_Icc.mp hm_1).2.trans hM_eq) hfl1.2.1 hfl1.2.2
  have hf2 := fineTupleGoodA_inv_approx_nBackC hc_odd hc3 hL hc_L hcv2 (by have := (Finset.mem_Icc.mp hm_2).1; omega)
    ((Finset.mem_Icc.mp hm_2).2.trans hM_eq) hfl2.2.1 hfl2.2.2
  dsimp only at hf1 hf2 heq; rw [← heq] at hf2
  have hzp1 := coarseValidC_A_zMid_props hc_odd hc3 hL hc_L hcv1
  have hzp2 := coarseValidC_A_zMid_props hc_odd hc3 hL hc_L hcv2
  have hhit1 : (syrOddStepC c)^[p₁.2.1 + tk_coarse L] (nBackOfC c (zMidOfC c L z p₁.1) p₁.2.1 p₁.2.2) ≤ ⌊x⌋₊ := by
    rw [add_comm, Function.iterate_add_apply, hf1.2.2.2.1, hzp1.2.2.2.1]; exact hcv1.2.1
  have hhit2 : (syrOddStepC c)^[p₂.2.1 + tk_coarse L] (nBackOfC c (zMidOfC c L z p₁.1) p₁.2.1 p₁.2.2) ≤ ⌊x⌋₊ := by
    rw [add_comm, Function.iterate_add_apply, hf2.2.2.2.1, hzp2.2.2.2.1]; exact hcv2.2.1
  have hm_eq : p₁.2.1 = p₂.2.1 := by
    have h1 : p₁.2.1 + tk_coarse L ≤ p₂.2.1 + tk_coarse L := by
      by_contra h
      exact absurd hhit2 (not_le_of_gt (hf1.2.2.2.2.2.1 _ (Nat.lt_of_not_ge h)))
    have h2 : p₂.2.1 + tk_coarse L ≤ p₁.2.1 + tk_coarse L := by
      by_contra h
      exact absurd hhit1 (not_le_of_gt (hf2.2.2.2.2.2.1 _ (Nat.lt_of_not_ge h)))
    exact Nat.add_right_cancel (le_antisymm h1 h2)
  have hl2_eq : p₁.2.2 = p₂.2.2 := by rw [← hf1.2.2.1, ← hf2.2.2.1, hm_eq]
  have hzmid_eq : zMidOfC c L z p₁.1 = zMidOfC c L z p₂.1 := by rw [← hf1.2.2.2.1, ← hf2.2.2.2.1, hm_eq]
  have hl1_eq : p₁.1 = p₂.1 := by rw [← hzp1.2.2.1, ← hzp2.2.2.1, hzmid_eq]
  rcases p₁ with ⟨_, ⟨_, _⟩⟩; rcases p₂ with ⟨_, ⟨_, _⟩⟩
  dsimp only at hl1_eq hm_eq hl2_eq; subst hl1_eq; subst hm_eq; subst hl2_eq; rfl

theorem trajGoodA_passOptC_backward {c A : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X0_stab_cA c A ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {n z : ℕ} (hn_shell : n ∈ oddShell Y α_stab) (hpass : passOptC c ⌊x⌋₊ n = some z)
    (htg : TrajTupleGoodA A (Nat.log 2 ⌊x⌋₊) (syrHalvingTupleC c (tM_max (Nat.log 2 ⌊x⌋₊)) n)) :
    n ∈ (BSplineTriplesA c A ⌊x⌋₊ z hc3).image
      (fun p => nBackOfC c (zMidOfC c (Nat.log 2 ⌊x⌋₊) z p.1) p.2.1 p.2.2) := by
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set k_c := tk_coarse L; set M := tM_max L
  set l := syrHalvingTupleC c M n
  obtain ⟨hx4, hxy, _⟩ := x_ge_four_and_Y200 hx hY_lo
  obtain ⟨hL, hc_L⟩ := L_ge_L0_A_of_x hx; have hpar := A_scale_extra_facts hL
  have hL32 : 2 ^ 32 ≤ L := hpar.2.2.2.2.2
  have hB_ne : B ≠ 0 := by
    intro h0; have hL0 : L = 0 := by dsimp [L]; rw [h0, Nat.log_zero_right]
    rw [hL0] at hL32; norm_num at hL32
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 hB_ne
  have hB_pos : 1 ≤ B := le_trans (Nat.pow_pos Nat.zero_lt_two) h2L
  have hB_lt : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two B
  have ha_le_n : ⌈Y⌉₊ ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn_shell).1).1
  have hn_odd : n % 2 = 1 := (Finset.mem_filter.mp hn_shell).2
  have hn_pos : 1 ≤ n := le_trans (Nat.ceil_pos.mpr (by linarith)) ha_le_n
  obtain ⟨hex, ht_eq, hz_le, ht_min⟩ := passOptC_eq_some_find hpass
  let t := Nat.find hex
  have ht_le_M : t ≤ M := Nat.find_min' hex (by
    by_contra hgt; push Not at hgt
    have hs : 2 * M - tDelta_S_A A L ≤ l.sum := by have := htg.2.2.1.1; omega
    have hM_hi : 33 * M ≤ 10 * L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
    have hB2_pow : 2 ^ (L - 1) ≤ B / 2 := by
      have hmul : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ L)]
      exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by rw [mul_comm, hmul]; exact h2L)
    have h3M_B : c * 3 ^ M ≤ B / 2 :=
      ((Nat.mul_le_mul (Nat.lt_pow_succ_log_self Nat.one_lt_two c).le
        ((Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) M).trans_eq (by rw [← pow_mul]))).trans_eq (by rw [← pow_add])).trans
        ((Nat.pow_le_pow_right Nat.zero_lt_two (by
          have : 3 * M ≤ L := by omega
          have : 5000 * (Nat.log 2 c + 1) ≤ L := hc_L
          omega : Nat.log 2 c + 1 + 2 * M ≤ L - 1)).trans hB2_pow)
    have hn_lt : (n : ℝ) < Y ^ α_stab := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn_shell).1).2; by_contra h; push Not at h; exact absurd (Nat.ceil_le.mpr h) (not_le_of_gt this)
    have h1f := Nat.lt_floor_add_one x; have h2f : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hB_lt
    have hx_lt : x < (2 : ℝ) ^ (L + 1) := by linarith
    have h32 : (3 : ℝ) ^ M ≤ (2 : ℝ) ^ ((8 / 5 : ℝ) * M) := by
      have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3 ^ 5) (show (3 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 8 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast (3 : ℝ) 5, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at h1
      push_cast at h1; rw [show (5 : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one, show (8 : ℝ) * (1 / 5) = 8 / 5 by norm_num] at h1
      exact ((Real.rpow_natCast (3 : ℝ) M).symm.le.trans (Real.rpow_le_rpow (by norm_num) h1 (Nat.cast_nonneg _))).trans_eq (by rw [← Real.rpow_mul (by norm_num)])
    have hM_lo_r : (10 : ℝ) * (L : ℝ) ≤ 33 * (M : ℝ) + 330 := by
      have hdiv := Nat.lt_div_mul_add (by norm_num : 0 < 33) (a := L)
      have hnat : 10 * L ≤ 33 * M + 330 := by
        have hM_eq : M = 10 * (L / 33) := rfl
        rw [hM_eq]; linarith
      exact_mod_cast hnat
    have hΔ_r : (50 : ℝ) * (tDelta_S_A A L : ℝ) ≤ (L : ℝ) := by exact_mod_cast hpar.2.2.2.1
    have hLr : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
    have hΔM : tDelta_S_A A L ≤ 2 * M := by exact_mod_cast (by linarith : (tDelta_S_A A L : ℝ) ≤ 2 * M)
    have h3n_B : 3 ^ M * n ≤ 2 ^ (2 * M - tDelta_S_A A L) * (B / 2) := by
      have hY3 : Y ^ α_stab ≤ (2 : ℝ) ^ (((L : ℝ) + 1) * α_stab ^ 3) :=
        ((Real.rpow_le_rpow (by linarith) hY_hi (by norm_num [α_stab])).trans_eq (by rw [← Real.rpow_mul (by linarith)])).trans
          ((Real.rpow_le_rpow (by linarith) hx_lt.le (by norm_num [α_stab])).trans_eq (by rw [← Real.rpow_natCast (2 : ℝ) (L + 1), ← Real.rpow_mul (by norm_num)]; push_cast; rfl))
      have hexp : ((L : ℝ) + 1) * α_stab ^ 3 + (8 / 5 : ℝ) * M ≤ ((2 * M - tDelta_S_A A L : ℕ) : ℝ) + ((L - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hΔM, Nat.cast_sub (by omega : 1 ≤ L)]; push_cast; norm_num [α_stab]; linarith
      have hreal : (3 : ℝ) ^ M * n ≤ (2 : ℝ) ^ (2 * M - tDelta_S_A A L) * ((B / 2 : ℕ) : ℝ) := by
        calc (3 : ℝ) ^ M * n ≤ (2 : ℝ) ^ ((8 / 5 : ℝ) * M) * (2 : ℝ) ^ (((L : ℝ) + 1) * α_stab ^ 3) := mul_le_mul h32 (hn_lt.le.trans hY3) (Nat.cast_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (((L : ℝ) + 1) * α_stab ^ 3 + (8 / 5 : ℝ) * M) := by rw [← Real.rpow_add (by norm_num)]; ring_nf
          _ ≤ (2 : ℝ) ^ (((2 * M - tDelta_S_A A L : ℕ) : ℝ) + ((L - 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = (2 : ℝ) ^ (2 * M - tDelta_S_A A L) * (2 : ℝ) ^ (L - 1) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
          _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hB2_pow) (by positivity)
      exact_mod_cast hreal
    have hfwd := iterSyracuseC_le_affine c M n hn_pos
    have h1 := h3n_B.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two hs))
    have h2 : c * 3 ^ M * 2 ^ l.sum ≤ 2 ^ l.sum * (B / 2) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ h3M_B
    have h3 : 2 ^ l.sum * (B / 2) + 2 ^ l.sum * (B / 2) ≤ 2 ^ l.sum * B := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have h4 : 2 ^ l.sum * (syrOddStepC c)^[M] n ≤ 3 ^ M * n + c * 3 ^ M * 2 ^ l.sum := by simpa [mul_assoc, mul_left_comm, mul_comm] using hfwd
    exact absurd (Nat.le_of_mul_le_mul_left (by omega : 2 ^ l.sum * (syrOddStepC c)^[M] n ≤ 2 ^ l.sum * B) (Nat.pow_pos Nat.zero_lt_two)) (not_le_of_gt hgt))
  have hBa : B + 4 ≤ ⌈Y⌉₊ := by
    have hY_ge : 16 * x ≤ Y := by
      have hx2 : (2 : ℝ) ^ (200 : ℝ) ≤ x := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (200 : ℝ) ≤ 2 ^ 33)).trans
        (((X₀_stab_le_X₀_stab_c c).trans (X0_stab_c_le_X0_stab_cA c A)).trans hx)
      have h16 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 50) :=
        ((by rw [← Real.rpow_mul (by norm_num)]; norm_num : (16 : ℝ) = ((2 : ℝ) ^ (200 : ℝ)) ^ ((1 : ℝ) / 50))).le.trans
          (Real.rpow_le_rpow (by positivity) hx2 (by norm_num))
      exact (by
        rw [show α_stab = 1 + 1 / 50 by norm_num [α_stab], Real.rpow_add (by linarith : 0 < x), Real.rpow_one]
        have hm := mul_le_mul_of_nonneg_left h16 (by linarith : 0 ≤ x)
        linarith : 16 * x ≤ x ^ α_stab).trans hY_lo
    exact_mod_cast (by linarith [Nat.floor_le (by linarith : 0 ≤ x), Nat.le_ceil Y] : (B : ℝ) + 4 ≤ (⌈Y⌉₊ : ℝ))
  have ht_ne0 : t ≠ 0 := fun h0 => by
    have hnz : n = z := by simpa [t, h0] using ht_eq
    omega
  have hΔ1 := hpar.2.2.1; have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have ht_gt_2kc : 2 * k_c + 1 ≤ t := by
    by_contra hle
    have hsum_t : (syrHalvingTupleC c t n).sum ≤ 2 * t + 2 * tDelta_1_A A L := by
      have htup_take : l.take t = syrHalvingTupleC c t n := by
        rw [show l = syrHalvingTupleC c (t + (M - t)) n by dsimp [l]; rw [Nat.add_sub_of_le ht_le_M], syrHalvingTupleC_add]
        have hlen := syrHalvingTupleC_length c t n; rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
      rw [← htup_take]; exact htg.2.2.2.1 t (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ht_ne0, by omega⟩)
    have h3n_le : 3 ^ t * n ≤ 2 ^ (2 * t + 2 * tDelta_1_A A L) * B := by
      have hfwd := forward_syracuse_scaled_eq_odd_c c t n hn_pos; rw [ht_eq] at hfwd
      exact (by omega : 3 ^ t * n ≤ 2 ^ (syrHalvingTupleC c t n).sum * z).trans (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two hsum_t) hz_le)
    have ha_sq : 2 ^ (L / 50) * B ^ 2 ≤ n ^ 2 := by
      have ha_r : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) ≤ (⌈Y⌉₊ : ℝ) :=
        ((by dsimp [α_stab]; rw [Real.rpow_mul (by norm_num)] : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab).le.trans
          (Real.rpow_le_rpow (by positivity) (by rw [Real.rpow_natCast]; exact (by exact_mod_cast h2L : (2 : ℝ) ^ L ≤ B).trans (Nat.floor_le (by linarith))) (by norm_num [α_stab]))).trans (hY_lo.trans (Nat.le_ceil Y))
      have hL50 : ((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) * (51 / 50)) := by
        have h1 : (50 : ℝ) * ((L / 50 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.mul_div_le L 50
        have h2 : (2 ^ 32 : ℝ) ≤ L := by exact_mod_cast hL32
        push_cast; linarith
      have ha_sq_r : (2 : ℝ) ^ (L / 50) * (B : ℝ) ^ 2 ≤ (⌈Y⌉₊ : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast (2 : ℝ) (L / 50)]
        have hstep1 : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * ((2 : ℝ) ^ ((L + 1 : ℕ) : ℝ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2) (by positivity)
          rw [Real.rpow_natCast]; exact_mod_cast hB_lt.le
        have hstep2 : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * ((2 : ℝ) ^ ((L + 1 : ℕ) : ℝ)) ^ 2 = (2 : ℝ) ^ (((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; push_cast; ring
        have hstep3 : (2 : ℝ) ^ (((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ ((L : ℝ) * (51 / 50))) ^ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL50).trans_eq
            (by rw [mul_comm 2, Real.rpow_mul (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
        exact hstep1.trans (hstep2.le.trans (hstep3.trans (pow_le_pow_left₀ (by positivity) ha_r 2)))
      exact (by exact_mod_cast ha_sq_r : 2 ^ (L / 50) * B ^ 2 ≤ ⌈Y⌉₊ ^ 2).trans (Nat.pow_le_pow_left ha_le_n 2)
    have hpow_n : (3 ^ t) ^ 2 * (2 ^ (L / 50) * B ^ 2) ≤ (3 ^ t) ^ 2 * (2 ^ (t + 4 * tDelta_1_A A L) * B ^ 2) :=
      calc _ ≤ (3 ^ t * n) ^ 2 := by rw [mul_pow]; exact Nat.mul_le_mul_left _ ha_sq
        _ ≤ (2 ^ (2 * t)) ^ 2 * 2 ^ (4 * tDelta_1_A A L) * B ^ 2 := by simpa [mul_pow, pow_add, ← pow_mul, show 2 * tDelta_1_A A L * 2 = 4 * tDelta_1_A A L by ring] using Nat.pow_le_pow_left h3n_le 2
        _ ≤ ((3 ^ t) ^ 2 * 2 ^ t) * 2 ^ (4 * tDelta_1_A A L) * B ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nat_two_sq_pow_le t))
        _ = _ := by rw [pow_add]; ring
    have hexp := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left hpow_n (pow_pos (Nat.pow_pos (by norm_num)) 2)) (pow_pos hB_pos 2))
    have h50 := Nat.lt_div_mul_add (by norm_num : 0 < 50) (a := L)
    have ht_ub : t ≤ 2 * k_c := by omega
    have hΔ1' : 800 * tDelta_1_A A L ≤ L := hΔ1
    omega
  set m' := t - k_c
  have hm_lo : k_c + 1 ≤ m' := by dsimp [m']; omega
  have hm_hi : m' ≤ M - k_c := by dsimp [m']; omega
  have hmk : m' + k_c = t := by dsimp [m']; omega
  have hcf := htg.2.2.2.2 t (Finset.mem_Icc.mpr ⟨ht_gt_2kc, ht_le_M⟩)
  have hl2_eq : l.take m' = syrHalvingTupleC c m' n := by
    rw [show l = syrHalvingTupleC c (m' + (M - m')) n by dsimp [l]; rw [Nat.add_sub_of_le (by omega)], syrHalvingTupleC_add]
    have hlen := syrHalvingTupleC_length c m' n; rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
  have hl1_eq : (l.drop m').take k_c = syrHalvingTupleC c k_c ((syrOddStepC c)^[m'] n) := by
    have hlen := syrHalvingTupleC_length c m' n; have hlen_kc := syrHalvingTupleC_length c k_c ((syrOddStepC c)^[m'] n)
    rw [show l = syrHalvingTupleC c (m' + (M - m')) n by dsimp [l]; rw [Nat.add_sub_of_le (by omega)], syrHalvingTupleC_add,
      List.drop_append_of_le_length hlen.ge, List.drop_eq_nil_of_le hlen.le, List.nil_append,
      show M - m' = k_c + (M - t) by omega, syrHalvingTupleC_add, List.take_append_of_le_length hlen_kc.ge, List.take_of_length_le hlen_kc.le]
  set l₂ := (syrHalvingTupleC c m' n).reverse; set l₁ := (syrHalvingTupleC c k_c ((syrOddStepC c)^[m'] n)).reverse
  have hcg : CoarseTupleGoodA A L l₁ := by simpa [l₁, hl1_eq, m', k_c] using hcf.1
  have hfg : FineTupleGoodA A L m' l₂ := by simpa [l₂, hl2_eq, m', k_c] using hcf.2
  have hz_odd : z % 2 = 1 := by rw [← ht_eq]; exact syrOddStepC_iter_odd hn_pos hn_odd
  have hv_mem : v2 (3 * (syrOddStepC c)^[t - 1] n + c) ∈ l := by
    have htake : ∀ u k x, (hk : k < u) → (syrHalvingTupleC c u x)[k]'(by simp [hk]) = v2 (3 * (syrOddStepC c)^[k] x + c) := by
      intro u; induction u with
      | zero => intro _ _ hk; omega
      | succ u ih =>
        intro k x hk
        cases k with
        | zero => rfl
        | succ k => simp only [syrHalvingTupleC, List.getElem_cons_succ, Function.iterate_succ_apply]; exact ih k _ (by omega)
    rw [← htake M (t - 1) n (by omega)]; exact List.getElem_mem _
  have hjump_B : 3 * B < 2 ^ tD_jump_A A L * z := by
    have hfwd1 := forward_syracuse_scaled_eq_odd_c c 1 ((syrOddStepC c)^[t - 1] n) (syrOddStepC_iter_pos hn_pos)
    rw [show (syrOddStepC c)^[1] ((syrOddStepC c)^[t - 1] n) = z by rw [← Function.iterate_add_apply, show 1 + (t - 1) = t by omega]; exact ht_eq,
      show (syrHalvingTupleC c 1 ((syrOddStepC c)^[t - 1] n)).sum = v2 (3 * (syrOddStepC c)^[t - 1] n + c) by simp [syrHalvingTupleC], pow_one] at hfwd1
    calc 3 * B < 3 * (syrOddStepC c)^[t - 1] n := Nat.mul_lt_mul_of_pos_left (ht_min (t - 1) (by omega)) (by norm_num)
      _ ≤ 2 ^ v2 (3 * (syrOddStepC c)^[t - 1] n + c) * z := by
          have heq1 : 2 ^ v2 (3 * (syrOddStepC c)^[t - 1] n + c) * z = 3 * (syrOddStepC c)^[t - 1] n + c * syracuseTupleC (syrHalvingTupleC c 1 ((syrOddStepC c)^[t - 1] n)) := hfwd1
          omega
      _ ≤ _ := Nat.mul_le_mul_right z (two_pow_le_of_le_L (htg.2.1 _ hv_mem))
  have hz_pos : 1 ≤ z := by by_contra h0; rw [show z = 0 by omega, mul_zero] at hjump_B; omega
  have hkc_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hbij_kc := backward_syracuse_bijection_odd_c hc_odd hc3 hkc_pos hz_pos hz_odd l₁.reverse
    (by rw [List.length_reverse, hcg.1]) (fun a ha => hcg.2.1 a (List.mem_reverse.mp ha))
  have hzmid_pos : 1 ≤ (syrOddStepC c)^[m'] n := le_trans (by omega) (ht_min m' (by omega))
  have hzmid_odd : ((syrOddStepC c)^[m'] n) % 2 = 1 := syrOddStepC_iter_odd hn_pos hn_odd
  have hkc_iter : (syrOddStepC c)^[k_c] ((syrOddStepC c)^[m'] n) = z := by rw [← Function.iterate_add_apply, add_comm, hmk]; exact ht_eq
  have hkc_out := hbij_kc.1.mp ⟨(syrOddStepC c)^[m'] n, hzmid_pos, hzmid_odd, by simp [l₁], hkc_iter⟩
  have hzmid_eq : (syrOddStepC c)^[m'] n = zMidOfC c L z l₁ := by simpa [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, zMidOfC, k_c] using hbij_kc.2 _ hzmid_pos hzmid_odd (by simp [l₁]) hkc_iter
  have hcv : CoarseValidC_A c A B z hc3 l₁ := ⟨hz_pos, hz_le, hz_odd, hjump_B, hcg, by simpa using hkc_out.1, fun j hj => by
    rw [← hzmid_eq, ← Function.iterate_add_apply]
    exact ht_min (j + m') (Nat.add_lt_of_lt_sub (by rwa [show t - m' = k_c by omega]))⟩
  have hzp := coarseValidC_A_zMid_props hc_odd hc3 hL hc_L hcv
  have hbij_m' := backward_syracuse_bijection_odd_c hc_odd hc3 (by omega : 1 ≤ m') hzp.1 hzp.2.1 l₂.reverse
    (by rw [List.length_reverse, hfg.1]) (fun a ha => hfg.2.1 a (List.mem_reverse.mp ha))
  have hm'_out := hbij_m'.1.mp ⟨n, hn_pos, hn_odd, by simp [l₂], by rw [hzmid_eq]⟩
  have hn_eq : n = nBackOfC c (zMidOfC c L z l₁) m' l₂ := by simpa [syracuseTupleCC_eq_mul_syracIterScaledNat_reverse, nBackOfC] using hbij_m'.2 n hn_pos hn_odd (by simp [l₂]) (by rw [hzmid_eq])
  exact Finset.mem_image.mpr ⟨⟨l₁, ⟨m', l₂⟩⟩, Finset.mem_sigma.mpr ⟨mem_goodCoarseFinsetC_A_iff.mpr
      ⟨(boundedLists_mem_iff k_c (tK_sum L) l₁).mpr ⟨hcg.1, fun a ha => ⟨hcg.2.1 a ha, (List.le_sum_of_mem ha).trans hcg.2.2.1⟩⟩, hcv⟩,
    Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, mem_interiorFineListsA_iff.mpr
      ⟨(boundedLists_mem_iff m' (tK_sum L) l₂).mpr ⟨hfg.1, fun a ha => ⟨hfg.2.1 a ha, (List.le_sum_of_mem ha).trans hfg.2.2.1⟩⟩, hfg, by simpa using hm'_out.1⟩⟩⟩, hn_eq.symm⟩

end
end PostTaoBridge.OddCBSplineCoarseBackwardBase
/- APAF Bioinformatics | OddCBSplineCoarseBackwardBase.lean | Approved | 2026-12-30 -/
