/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import CollatzAnalytic.BallotShellParsevalBase
import CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
import CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase

/-!
# Sturmian Free-Depth Disjoint-Diamond Supermartingale on `C_L` (`#609` Base 2)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) on the
actual unweighted Collatz strict-ballot tree `C_L`:
1. **Theorem 2A (`sturmian_free_depth_gap_ge_two`, `sturmian_free_depth_exists_in_three`,
   `freeDepthList_length_mul_eight_le`):**
   Sturmian free depths `t` (`ballotMinM (t + 1) = ballotMinM t`) have consecutive gaps in `{2, 3}`,
   and `freeDepthList L` (`2 ≤ t ∧ t + 6 ≤ L`) satisfies `8 * (freeDepthList L).length ≤ 3 * L`
   for all `L ≥ 8`.
2. **Theorem 2B (`norm_ballotNu_le_freeDiamondU2_le_pow_minLoudFree6`):**
   The disjoint free-depth `D = 2` Pascal diamond supermartingale `freeDiamondU2` satisfies
   `‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤ freeDiamondU2 L r 0 0 / ballotCount 0 0 L ≤
    (11999 / 12000) ^ (minLoudFree6 L r 0 0)` unconditionally for all `L ≥ 8` and `r : ℕ`.
-/

namespace CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.BallotShellParsevalBase

/-! ## 1. Theorem 2A: Sturmian Free Depths, `{2, 3}` Gap Law, & `3/8` Density Cap -/

/-- Boolean indicator that depth `t` is a Sturmian free depth (`ballotMinM (t + 1) = ballotMinM t`). -/
def isFreeDepth (t : ℕ) : Bool :=
  decide (ballotMinM (t + 1) = ballotMinM t)

lemma ballotMinM_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : ballotMinM t₁ ≤ ballotMinM t₂ :=
  ballotMinM_le_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h)
    (two_pow_lt_three_pow_ballotMinM t₂))

lemma ballotMinM_succ_le (t : ℕ) : ballotMinM (t + 1) ≤ ballotMinM t + 1 := by
  refine ballotMinM_le_of_lt ?_
  calc 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
    _ < 2 * 3 ^ ballotMinM t := Nat.mul_lt_mul_of_pos_left (two_pow_lt_three_pow_ballotMinM t) (by decide)
    _ < 3 * 3 ^ ballotMinM t := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 3 ^ (ballotMinM t + 1) := by rw [pow_succ']

lemma ballotMinM_succ_eq (t : ℕ) :
    ballotMinM (t + 1) = ballotMinM t + if isFreeDepth t then 0 else 1 := by
  have hle : ballotMinM t ≤ ballotMinM (t + 1) := ballotMinM_mono (Nat.le_add_right t 1)
  have hhi : ballotMinM (t + 1) ≤ ballotMinM t + 1 := ballotMinM_succ_le t
  unfold isFreeDepth
  by_cases h : ballotMinM (t + 1) = ballotMinM t
  · simp [h]
  · simp [h]; omega

lemma isFreeDepth_iff (t : ℕ) :
    isFreeDepth t = true ↔ 2 ^ (t + 1) < 3 ^ ballotMinM t := by
  unfold isFreeDepth
  rw [decide_eq_true_eq]
  constructor
  · intro h; rw [← h]; exact two_pow_lt_three_pow_ballotMinM (t + 1)
  · intro h
    exact le_antisymm (ballotMinM_le_of_lt h) (ballotMinM_mono (Nat.le_succ t))

lemma ballotMinM_zero : ballotMinM 0 = 1 := by
  have h1 := ballotMinM_pos 0
  have h2 : ballotMinM 0 ≤ 1 := ballotMinM_le_of_lt (by decide : 2 ^ 0 < 3 ^ 1)
  omega

lemma isFreeDepth_zero : isFreeDepth 0 = true := by
  rw [isFreeDepth_iff, ballotMinM_zero]; decide

lemma isFreeDepth_one : isFreeDepth 1 = false := by
  rw [Bool.eq_false_iff, ne_eq, isFreeDepth_iff]
  have h1 : ballotMinM 1 = 1 := by
    have hp := ballotMinM_pos 1
    have hl : ballotMinM 1 ≤ 1 := ballotMinM_le_of_lt (by decide : 2 ^ 1 < 3 ^ 1)
    omega
  rw [h1]; decide

lemma isFreeDepth_two : isFreeDepth 2 = true := by
  rw [isFreeDepth_iff]
  have h2 : ballotMinM 2 = 2 := by
    have hlo : 2 ≤ ballotMinM 2 := by
      by_contra h; push Not at h
      have h1 : ballotMinM 2 ≤ 1 := by omega
      have hlt := two_pow_lt_three_pow_ballotMinM 2
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) h1
      omega
    have hhi : ballotMinM 2 ≤ 2 := ballotMinM_le_of_lt (by decide : 2 ^ 2 < 3 ^ 2)
    omega
  rw [h2]; decide

/-- **Sturmian Lower Gap Law:** No two consecutive depths are both free (`Δ_j ≥ 2`). -/
theorem sturmian_free_depth_gap_ge_two (t : ℕ) (ht : isFreeDepth t = true) :
    isFreeDepth (t + 1) = false := by
  rw [Bool.eq_false_iff, ne_eq, isFreeDepth_iff]
  have heq : ballotMinM (t + 1) = ballotMinM t := by
    unfold isFreeDepth at ht; exact decide_eq_true_eq.mp ht
  rw [heq]
  have hp := ballotMinM_pos t
  have hprev := three_pow_pred_ballotMinM_le_two_pow t
  have h3 : 3 ^ ballotMinM t = 3 * 3 ^ (ballotMinM t - 1) := by
    conv_lhs => rw [show ballotMinM t = (ballotMinM t - 1) + 1 by omega, pow_succ']
  have h2 : 2 ^ (t + 2) = 4 * 2 ^ t := by rw [pow_add]; ring
  omega

/-- **Sturmian Upper Gap Law:** Every window `{t, t + 1, t + 2}` contains a free depth (`Δ_j ≤ 3`). -/
theorem sturmian_free_depth_exists_in_three (t : ℕ) :
    isFreeDepth t = true ∨ isFreeDepth (t + 1) = true ∨ isFreeDepth (t + 2) = true := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1, h2⟩
  have hf0 : isFreeDepth t = false := Bool.eq_false_iff.mpr h0
  have hf1 : isFreeDepth (t + 1) = false := Bool.eq_false_iff.mpr h1
  have hm1 : ballotMinM (t + 1) = ballotMinM t + 1 := by
    rw [ballotMinM_succ_eq t, hf0]; simp
  have hm2 : ballotMinM (t + 2) = ballotMinM t + 2 := by
    rw [ballotMinM_succ_eq (t + 1), hf1, hm1]; simp
  have hlt3 : 2 ^ (t + 3) < 3 ^ ballotMinM (t + 2) := by
    rw [hm2, pow_add 2 t 3, pow_add 3 (ballotMinM t) 2]
    have ht := two_pow_lt_three_pow_ballotMinM t
    have hpos : 0 < 2 ^ t := by positivity
    have h2 : 2 ^ 3 = 8 := by decide
    have h3 : 3 ^ 2 = 9 := by decide
    rw [h2, h3]; nlinarith only [ht, hpos]
  exact h2 ((isFreeDepth_iff (t + 2)).mpr hlt3)

/-- Sorted list of all Sturmian free depths `t` with `2 ≤ t` and `t + 6 ≤ L`. -/
def freeDepthList (L : ℕ) : List ℕ :=
  (List.range (L - 5)).filter (fun t => decide (2 ≤ t) && isFreeDepth t)

lemma mem_freeDepthList_iff {L t : ℕ} (hL : 6 ≤ L) :
    t ∈ freeDepthList L ↔ 2 ≤ t ∧ t + 6 ≤ L ∧ isFreeDepth t = true := by
  unfold freeDepthList
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h3⟩

lemma freeDepthList_pairwise_gap_ge_two (L : ℕ) :
    (freeDepthList L).Pairwise (fun a b => a + 2 ≤ b) := by
  have hlt : (freeDepthList L).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have hf : ∀ t ∈ freeDepthList L, isFreeDepth t = true := fun t ht => by
    unfold freeDepthList at ht
    simp only [List.mem_filter, Bool.and_eq_true] at ht
    exact ht.2.2
  refine hlt.imp_of_mem fun {a b} ha hb hab => ?_
  by_contra h
  have hba : b = a + 1 := by omega
  subst hba
  have hfalse := sturmian_free_depth_gap_ge_two a (hf a ha)
  have htrue := hf (a + 1) hb
  rw [hfalse] at htrue; cases htrue

lemma freeDepthList_nonempty {L : ℕ} (hL : 8 ≤ L) : freeDepthList L ≠ [] := by
  have h2 : 2 ∈ freeDepthList L := (mem_freeDepthList_iff (by omega)).mpr ⟨le_rfl, by omega, isFreeDepth_two⟩
  intro he; rw [he] at h2; simp at h2

lemma freeDepthList_consecutive_gap_le_three (L : ℕ) :
    ∀ j : ℕ, (hj : j + 1 < (freeDepthList L).length) →
      (freeDepthList L)[j + 1] ≤ (freeDepthList L)[j] + 3 := by
  intro j hj
  by_contra hgt; push Not at hgt
  set a := (freeDepthList L)[j]
  set b := (freeDepthList L)[j + 1]
  have ha_mem : a ∈ freeDepthList L := List.getElem_mem _
  have hb_mem : b ∈ freeDepthList L := List.getElem_mem _
  have hL6 : 6 ≤ L := by
    unfold freeDepthList at ha_mem
    simp only [List.mem_filter, List.mem_range] at ha_mem
    omega
  have ⟨ha2, _, ha_f⟩ := (mem_freeDepthList_iff hL6).mp ha_mem
  have ⟨_, hbL, _⟩ := (mem_freeDepthList_iff hL6).mp hb_mem
  have hnot1 : isFreeDepth (a + 1) = false := sturmian_free_depth_gap_ge_two a ha_f
  have hex : isFreeDepth (a + 2) = true ∨ isFreeDepth (a + 3) = true := by
    rcases sturmian_free_depth_exists_in_three (a + 1) with h1 | h2 | h3
    · rw [hnot1] at h1; cases h1
    · left; simpa [show a + 1 + 1 = a + 2 by omega] using h2
    · right; simpa [show a + 1 + 2 = a + 3 by omega] using h3
  have hex_c : ∃ c : ℕ, a < c ∧ c < b ∧ c ∈ freeDepthList L := by
    rcases hex with h2 | h3
    · exact ⟨a + 2, by omega, by omega, (mem_freeDepthList_iff hL6).mpr ⟨by omega, by omega, h2⟩⟩
    · exact ⟨a + 3, by omega, by omega, (mem_freeDepthList_iff hL6).mpr ⟨by omega, by omega, h3⟩⟩
  rcases hex_c with ⟨c, hac, hcb, hc_mem⟩
  obtain ⟨k, hk, hck⟩ := List.getElem_of_mem hc_mem
  have hpw : (freeDepthList L).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have hjk : j < k := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have := (List.pairwise_iff_getElem.mp hpw) k j (by omega) (by omega) hlt
      omega
  have hkj : k < j + 1 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have := (List.pairwise_iff_getElem.mp hpw) (j + 1) k hj hk hlt
      omega
  omega

lemma freeDepthList_head_eq_two {L : ℕ} (hL : 8 ≤ L) :
    (freeDepthList L)[0]'(List.length_pos_of_ne_nil (freeDepthList_nonempty hL)) = 2 := by
  set fl := freeDepthList L
  have hpos : 0 < fl.length := List.length_pos_of_ne_nil (freeDepthList_nonempty hL)
  have h0_mem : fl[0]'hpos ∈ fl := List.getElem_mem hpos
  have hge2 : 2 ≤ fl[0]'hpos := ((mem_freeDepthList_iff (by omega)).mp h0_mem).1
  have h2_mem : 2 ∈ fl := (mem_freeDepthList_iff (by omega)).mpr ⟨le_rfl, by omega, isFreeDepth_two⟩
  obtain ⟨k, hk, hfk⟩ := List.getElem_of_mem h2_mem
  by_contra hne
  have h0k : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst hk0; exact hne hfk
  have hpw : fl.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hlt := (List.pairwise_iff_getElem.mp hpw) 0 k hpos hk h0k
  omega

lemma freeDepthList_last_bounds {L : ℕ} (hL : 8 ≤ L) :
    let fl := freeDepthList L
    let hpos : 0 < fl.length := List.length_pos_of_ne_nil (freeDepthList_nonempty hL)
    L - 8 ≤ fl[fl.length - 1]'(by omega) ∧ fl[fl.length - 1]'(by omega) ≤ L - 6 := by
  intro fl hpos
  have hlast_mem : fl[fl.length - 1]'(by omega) ∈ fl := List.getElem_mem _
  have hhi : fl[fl.length - 1]'(by omega) ≤ L - 6 := by
    have := ((mem_freeDepthList_iff (by omega)).mp hlast_mem).2.1; omega
  refine ⟨?_, hhi⟩
  by_contra hlt; push Not at hlt
  by_cases hL10 : L < 10
  · have h2_mem : 2 ∈ fl := (mem_freeDepthList_iff (by omega)).mpr ⟨le_rfl, by omega, isFreeDepth_two⟩
    obtain ⟨k, hk, hfk⟩ := List.getElem_of_mem h2_mem
    have hpw : fl.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    have h2_le : 2 ≤ fl[fl.length - 1]'(by omega) := by
      by_cases heq : k = fl.length - 1
      · subst heq; omega
      · have hlt_idx : k < fl.length - 1 := by omega
        have := (List.pairwise_iff_getElem.mp hpw) k (fl.length - 1) hk (by omega) hlt_idx
        omega
    omega
  · have hex : ∃ c : ℕ, L - 8 ≤ c ∧ c ≤ L - 6 ∧ isFreeDepth c = true := by
      rcases sturmian_free_depth_exists_in_three (L - 8) with h0 | h1 | h2
      · exact ⟨L - 8, le_rfl, by omega, h0⟩
      · exact ⟨L - 7, by omega, by omega, by simpa [show L - 8 + 1 = L - 7 by omega] using h1⟩
      · exact ⟨L - 6, by omega, le_rfl, by simpa [show L - 8 + 2 = L - 6 by omega] using h2⟩
    rcases hex with ⟨c, hclo, hchi, hcf⟩
    have hc_mem : c ∈ fl := (mem_freeDepthList_iff (by omega)).mpr ⟨by omega, by omega, hcf⟩
    obtain ⟨k, hk, hck⟩ := List.getElem_of_mem hc_mem
    have hpw : fl.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    by_cases heq : k = fl.length - 1
    · subst heq; omega
    · have hlt_idx : k < fl.length - 1 := by omega
      have := (List.pairwise_iff_getElem.mp hpw) k (fl.length - 1) hk (by omega) hlt_idx
      omega

private lemma ballotMinM_eq_one_add_nonfree_count (n : ℕ) :
    ballotMinM n = 1 + ((Finset.range n).filter (fun t => isFreeDepth t = false)).card := by
  induction n with
  | zero => simp [ballotMinM_zero]
  | succ n ih =>
      rw [ballotMinM_succ_eq n, ih, Finset.range_add_one, Finset.filter_insert]
      by_cases hf : isFreeDepth n = false
      · simp [hf, Finset.card_insert_of_notMem]; omega
      · have ht : isFreeDepth n = true := by cases h : isFreeDepth n <;> simp_all
        simp [ht]

/-- **Theorem 2A (`0` Axioms, `3/8` Free-Depth Density Cap):**
For every `L ≥ 8`, `8 * (freeDepthList L).length ≤ 3 * L`. -/
theorem freeDepthList_length_mul_eight_le {L : ℕ} (hL : 8 ≤ L) :
    8 * (freeDepthList L).length ≤ 3 * L := by
  set S_true := (Finset.range L).filter (fun t => isFreeDepth t = true)
  set S_false := (Finset.range L).filter (fun t => isFreeDepth t = false)
  have hpart : S_true.card + S_false.card = L := by
    have hnot : (Finset.range L).filter (fun t => ¬ (isFreeDepth t = true)) = S_false := by
      ext t; simp [S_false]
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range L) (p := fun t => isFreeDepth t = true)
    rw [hnot, Finset.card_range] at h
    exact h
  have hm := five_mul_le_eight_mul_ballotMinM L
  rw [ballotMinM_eq_one_add_nonfree_count L] at hm
  have hfree_le : 8 * S_true.card ≤ 3 * L + 8 := by
    change 5 * L ≤ 8 * (1 + S_false.card) at hm
    omega
  have hnd : (freeDepthList L).Nodup :=
    (List.Pairwise.filter _ List.pairwise_lt_range).imp (fun h => ne_of_lt h)
  have hcard_list : (freeDepthList L).length = (freeDepthList L).toFinset.card :=
    (List.toFinset_card_of_nodup hnd).symm
  have hex_hi : ∃ c : ℕ, L - 5 ≤ c ∧ c ≤ L - 3 ∧ isFreeDepth c = true := by
    rcases sturmian_free_depth_exists_in_three (L - 5) with h0 | h1 | h2
    · exact ⟨L - 5, le_rfl, by omega, h0⟩
    · exact ⟨L - 4, by omega, by omega, by simpa [show L - 5 + 1 = L - 4 by omega] using h1⟩
    · exact ⟨L - 3, by omega, le_rfl, by simpa [show L - 5 + 2 = L - 3 by omega] using h2⟩
  rcases hex_hi with ⟨c, hclo, hchi, hcf⟩
  have hsub : insert 0 (insert c (freeDepthList L).toFinset) ⊆ S_true := by
    intro t ht
    simp only [Finset.mem_insert, List.mem_toFinset] at ht
    rw [Finset.mem_filter, Finset.mem_range]
    rcases ht with rfl | rfl | ht
    · exact ⟨by omega, isFreeDepth_zero⟩
    · exact ⟨by omega, hcf⟩
    · have ⟨_, htL, htf⟩ := (mem_freeDepthList_iff (by omega)).mp ht
      exact ⟨by omega, htf⟩
  have hc_not_mem : c ∉ (freeDepthList L).toFinset := by
    rw [List.mem_toFinset, mem_freeDepthList_iff (by omega)]; omega
  have h0_not_mem : 0 ∉ insert c (freeDepthList L).toFinset := by
    simp only [Finset.mem_insert, List.mem_toFinset, not_or]
    exact ⟨by omega, fun h => by have := ((mem_freeDepthList_iff (by omega)).mp h).1; omega⟩
  have hcard_le : (freeDepthList L).length + 2 ≤ S_true.card := by
    calc (freeDepthList L).length + 2
        = (freeDepthList L).toFinset.card + 2 := by rw [hcard_list]
      _ = (insert 0 (insert c (freeDepthList L).toFinset)).card := by
          rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_insert_of_notMem hc_not_mem]
      _ ≤ S_true.card := Finset.card_le_card hsub
  omega

/-! ## 2. Theorem 2B: `isQuiet6`, Cosine Drop, Disjoint Free-Depth `D = 2` Supermartingale -/

/-- `h = 6` quiet-node predicate: `|signedRes n j r| < 2^{n - 6}`. -/
def isQuiet6 (n j r : ℕ) : Bool :=
  decide (|signedRes n j r| < (2 : ℤ) ^ (n - 6))

/-- Explicit rational contraction factor `11999 / 12000 < 1` at each `h = 6` loud free depth. -/
def lambdaFree6 : ℝ := (11999 : ℝ) / 12000

lemma abs_cos_le_of_not_isQuiet6 {n j r : ℕ} (hn : 6 ≤ n) (hloud : isQuiet6 n j r = false) :
    |Real.cos (Real.pi * (nodeU n j r : ℝ) / ((2 ^ n : ℕ) : ℝ))| ≤ 1 - (1 : ℝ) / 2048 := by
  have habs_ge : (2 : ℤ) ^ (n - 6) ≤ |signedRes n j r| := by
    unfold isQuiet6 at hloud
    simpa only [decide_eq_false_iff_not, not_lt] using hloud
  set u : ℕ := nodeU n j r
  have hu_lt : u < 2 ^ n := ZMod.val_lt _
  have h2n_eq : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have habs_le_half : |signedRes n j r| ≤ (2 : ℤ) ^ (n - 1) := by
    have hu_z : (u : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast hu_lt
    unfold signedRes; dsimp only
    split_ifs with hle
    · rw [abs_of_nonneg (by positivity)]; omega
    · rw [abs_of_neg (by omega)]; omega
  have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have h2n6_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 6) := by positivity
  have hratio_lo : (1 : ℝ) / 64 ≤ (|signedRes n j r| : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
    have hnat : 2 ^ n = 64 * 2 ^ (n - 6) := by
      conv_lhs => rw [show n = 6 + (n - 6) by omega, pow_add]; norm_num
    have hr : ((2 ^ n : ℕ) : ℝ) = 64 * (2 : ℝ) ^ (n - 6) := by exact_mod_cast hnat
    have hnum : (2 : ℝ) ^ (n - 6) ≤ (|signedRes n j r| : ℝ) := by exact_mod_cast habs_ge
    rw [hr, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hnum]
  have hratio_hi : (|signedRes n j r| : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (1 : ℝ) / 2 := by
    have hr : ((2 ^ n : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (n - 1) := by exact_mod_cast h2n_eq
    have hnum : (|signedRes n j r| : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast habs_le_half
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hnum]
  set θ : ℝ := Real.pi * (|signedRes n j r| : ℝ) / ((2 ^ n : ℕ) : ℝ)
  have hθ_lo : Real.pi / 64 ≤ θ := by
    have hmul := mul_le_mul_of_nonneg_left hratio_lo Real.pi_pos.le
    dsimp only [θ]; linarith [show Real.pi * (1 / 64 : ℝ) = Real.pi / 64 by ring,
      show Real.pi * ((|signedRes n j r| : ℝ) / ((2 ^ n : ℕ) : ℝ)) =
        Real.pi * (|signedRes n j r| : ℝ) / ((2 ^ n : ℕ) : ℝ) by ring]
  have hθ_hi : θ ≤ Real.pi / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hratio_hi Real.pi_pos.le
    dsimp only [θ]; linarith [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      show Real.pi * ((|signedRes n j r| : ℝ) / ((2 ^ n : ℕ) : ℝ)) =
        Real.pi * (|signedRes n j r| : ℝ) / ((2 ^ n : ℕ) : ℝ) by ring]
  have hcos_eq : |Real.cos (Real.pi * (u : ℝ) / ((2 ^ n : ℕ) : ℝ))| = Real.cos θ := by
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_hi⟩
    by_cases hle : 2 * (u : ℤ) ≤ (2 : ℤ) ^ n
    · have hs : signedRes n j r = (u : ℤ) := by unfold signedRes; simp [u, hle]
      have heq : |(signedRes n j r : ℝ)| = (u : ℝ) := by
        rw [hs, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg u)]
      have harg : Real.pi * (u : ℝ) / ((2 ^ n : ℕ) : ℝ) = θ := by
        dsimp only [θ]; rw [heq]
      rw [harg, abs_of_nonneg hcos_nn]
    · have hs : signedRes n j r = (u : ℤ) - (2 : ℤ) ^ n := by unfold signedRes; simp [u, hle]
      have hu_lt_z : (u : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast hu_lt
      have hneg : |signedRes n j r| = (2 : ℤ) ^ n - (u : ℤ) := by
        rw [hs, abs_of_neg (by linarith)]; ring
      have heq : |(signedRes n j r : ℝ)| = ((2 ^ n : ℕ) : ℝ) - (u : ℝ) := by
        have h1 : |(signedRes n j r : ℝ)| = ((|signedRes n j r| : ℤ) : ℝ) := (Int.cast_abs).symm
        rw [h1, hneg]; push_cast; rfl
      have harg : Real.pi * (u : ℝ) / ((2 ^ n : ℕ) : ℝ) = Real.pi - θ := by
        dsimp only [θ]; rw [heq]; field_simp [h2n_pos.ne']; ring
      rw [harg, Real.cos_pi_sub, abs_neg, abs_of_nonneg hcos_nn]
  rw [hcos_eq]
  have hcos_mono : Real.cos θ ≤ Real.cos (Real.pi / 64) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_lo
  have hsin_lb : (1 : ℝ) / 64 ≤ Real.sin (Real.pi / 128) := by
    have h := Real.mul_le_sin (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 128)
      (by linarith [Real.pi_pos] : Real.pi / 128 ≤ Real.pi / 2)
    have hrw : 2 / Real.pi * (Real.pi / 128) = (1 : ℝ) / 64 := by
      field_simp [Real.pi_pos.ne']; ring
    linarith
  have hcos_id : Real.cos (Real.pi / 64) = 1 - 2 * Real.sin (Real.pi / 128) ^ 2 := by
    have h := Real.cos_two_mul' (Real.pi / 128)
    have hpy := Real.sin_sq_add_cos_sq (Real.pi / 128)
    rw [show 2 * (Real.pi / 128) = Real.pi / 64 by ring] at h
    linarith
  have hsq_lb : (1 : ℝ) / 4096 ≤ Real.sin (Real.pi / 128) ^ 2 := by
    nlinarith only [hsin_lb]
  linarith

/-- Disjoint free-depth `D = 2` Pascal diamond supermartingale `U_free(t, m, rem)`. -/
def freeDiamondU2 (r : ℕ) : ℕ → ℕ → ℕ → ℝ
  | _, _, 0 => 1
  | t, m, 1 =>
      (if 2 ^ (t + 1) < 3 ^ m then 1 else 0) +
      (if 2 ^ (t + 1) < 3 ^ (m + 1) then 1 else 0)
  | t, m, rem + 2 =>
      if 2 ≤ t ∧ 6 ≤ rem + 2 ∧ isFreeDepth t = true ∧ 2 ^ (t + 1) < 3 ^ m then
        (if 2 ^ (t + 2) < 3 ^ m then freeDiamondU2 r (t + 2) m rem else 0) +
        2 * |Real.cos (Real.pi * (nodeU (rem + 2) m r : ℝ) / ((2 ^ (rem + 2) : ℕ) : ℝ))| *
          freeDiamondU2 r (t + 2) (m + 1) rem +
        freeDiamondU2 r (t + 2) (m + 2) rem
      else
        (if 2 ^ (t + 1) < 3 ^ m then freeDiamondU2 r (t + 1) m (rem + 1) else 0) +
        (if 2 ^ (t + 1) < 3 ^ (m + 1) then freeDiamondU2 r (t + 1) (m + 1) (rem + 1) else 0)

/-- Minimum number of `h = 6`-loud free-depth diamonds along any alive path from `(t, m)`. -/
def minLoudFree6 (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | _, _, 1 => 0
  | t, m, rem + 2 =>
      if 2 ≤ t ∧ 6 ≤ rem + 2 ∧ isFreeDepth t = true ∧ 2 ^ (t + 1) < 3 ^ m then
        let loud := if isQuiet6 (rem + 2) m r then 0 else 1
        let d0 := if 2 ^ (t + 2) < 3 ^ m then minLoudFree6 r (t + 2) m rem else
          minLoudFree6 r (t + 2) (m + 1) rem
        let d1 := minLoudFree6 r (t + 2) (m + 1) rem
        let d2 := minLoudFree6 r (t + 2) (m + 2) rem
        loud + min d0 (min d1 d2)
      else
        let c0 := if 2 ^ (t + 1) < 3 ^ m then minLoudFree6 r (t + 1) m (rem + 1) else
          minLoudFree6 r (t + 1) (m + 1) (rem + 1)
        let c1 := if 2 ^ (t + 1) < 3 ^ (m + 1) then minLoudFree6 r (t + 1) (m + 1) (rem + 1) else
          minLoudFree6 r (t + 1) m (rem + 1)
        min c0 c1

private lemma castHom_inv_three_pow_le {n m : ℕ} (h : n ≤ m) (k r : ℕ) :
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n))
      ((3 : ZMod (2 ^ m))⁻¹ ^ k * (r : ZMod (2 ^ m))) =
    (3 : ZMod (2 ^ n))⁻¹ ^ k * (r : ZMod (2 ^ n)) := by
  have hc_inv : ∀ d : ℕ,
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right n d)) (ZMod (2 ^ n))
        ((3 : ZMod (2 ^ (n + d)))⁻¹) = (3 : ZMod (2 ^ n))⁻¹ := by
    intro d
    induction d with
    | zero =>
        exact congrArg (fun f : ZMod (2 ^ n) →+* ZMod (2 ^ n) => f ((3 : ZMod (2 ^ n))⁻¹))
          (Subsingleton.elim (ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right n 0)) (ZMod (2 ^ n))) (RingHom.id _))
    | succ d ih =>
        let c1 : ZMod (2 ^ (n + d + 1)) →+* ZMod (2 ^ (n + d)) :=
          ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + d))) (ZMod (2 ^ (n + d)))
        let c0 : ZMod (2 ^ (n + d)) →+* ZMod (2 ^ n) :=
          ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right n d)) (ZMod (2 ^ n))
        have hcomp : c0.comp c1 = ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + (d + 1))) (ZMod (2 ^ n)) :=
          Subsingleton.elim _ _
        rw [← hcomp, RingHom.comp_apply, castHom_three_inv, ih]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [map_mul, map_pow, hc_inv d, map_natCast]

lemma freeDiamondU2_nonneg (r : ℕ) : ∀ rem t m : ℕ, 0 ≤ freeDiamondU2 r t m rem := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro t m
      cases rem with
      | zero => simp [freeDiamondU2]
      | succ rem1 =>
          cases rem1 with
          | zero => simp only [freeDiamondU2]; split_ifs <;> positivity
          | succ rem2 =>
              simp only [freeDiamondU2]
              split_ifs
              · have h0 := ih rem2 (by omega) (t + 2) m
                have h1 := ih rem2 (by omega) (t + 2) (m + 1)
                have h2 := ih rem2 (by omega) (t + 2) (m + 2)
                positivity
              · have h1 := ih rem2 (by omega) (t + 2) (m + 1)
                have h2 := ih rem2 (by omega) (t + 2) (m + 2)
                positivity
              · have h0 := ih (rem2 + 1) (by omega) (t + 1) m
                have h1 := ih (rem2 + 1) (by omega) (t + 1) (m + 1)
                positivity
              · have h0 := ih (rem2 + 1) (by omega) (t + 1) m
                positivity
              · have h1 := ih (rem2 + 1) (by omega) (t + 1) (m + 1)
                positivity
              · positivity

/-- **Fourier Upper Bound:** `‖ballotFourierSum t m rem (3^{-m} r)‖ ≤ freeDiamondU2 r t m rem`. -/
theorem norm_ballotFourierSum_le_freeDiamondU2 (r : ℕ) :
    ∀ rem t m : ℕ,
      ‖ballotFourierSum t m rem ((3 : ZMod (2 ^ rem))⁻¹ ^ m * (r : ZMod (2 ^ rem)))‖ ≤
        freeDiamondU2 r t m rem := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro t m
      cases rem with
      | zero => simp [ballotFourierSum_zero, freeDiamondU2]
      | succ rem1 =>
          cases rem1 with
          | zero =>
              rw [ballotFourierSum_succ]
              simp only [freeDiamondU2]
              refine (norm_add_le _ _).trans ?_
              refine add_le_add ?_ ?_
              · split_ifs <;> simp [ballotFourierSum_zero]
              · split_ifs <;> simp [ballotFourierSum_zero, norm_addCharB]
          | succ rem2 =>
              simp only [freeDiamondU2]
              by_cases hcond : 2 ≤ t ∧ 6 ≤ rem2 + 2 ∧ isFreeDepth t = true ∧ 2 ^ (t + 1) < 3 ^ m
              · rw [ite_eq_left hcond]
                have hstep := norm_ballotFourierSum_two_step_interior_le hcond.2.2.2
                  ((3 : ZMod (2 ^ (rem2 + 2)))⁻¹ ^ m * (r : ZMod (2 ^ (rem2 + 2))))
                have hu1 : (3 : ZMod (2 ^ (rem2 + 2)))⁻¹ *
                    ((3 : ZMod (2 ^ (rem2 + 2)))⁻¹ ^ m * (r : ZMod (2 ^ (rem2 + 2)))) =
                    (3 : ZMod (2 ^ (rem2 + 2)))⁻¹ ^ (m + 1) * (r : ZMod (2 ^ (rem2 + 2))) := by
                  rw [pow_succ']; ring
                have hu2 : (3 : ZMod (2 ^ (rem2 + 2)))⁻¹ ^ 2 *
                    ((3 : ZMod (2 ^ (rem2 + 2)))⁻¹ ^ m * (r : ZMod (2 ^ (rem2 + 2)))) =
                    (3 : ZMod (2 ^ (rem2 + 2)))⁻¹ ^ (m + 2) * (r : ZMod (2 ^ (rem2 + 2))) := by
                  rw [pow_add]; ring
                have hnode : ((3 : ZMod (2 ^ (rem2 + 2)))⁻¹ ^ (m + 1) *
                    (r : ZMod (2 ^ (rem2 + 2)))).val = nodeU (rem2 + 2) m r := by
                  unfold nodeU; rw [show 1 + m = m + 1 by omega]
                rw [hu1, hu2, hnode] at hstep
                have hstep' := hstep
                simp only [castHom_inv_three_pow_le (by omega : rem2 ≤ rem2 + 2) _ r] at hstep'
                have h0_ih := ih rem2 (by omega) (t + 2) m
                have h1_ih := ih rem2 (by omega) (t + 2) (m + 1)
                have h2_ih := ih rem2 (by omega) (t + 2) (m + 2)
                have hc_nn : 0 ≤ 2 * |Real.cos (Real.pi * (nodeU (rem2 + 2) m r : ℝ) /
                    ((2 ^ (rem2 + 2) : ℕ) : ℝ))| := by positivity
                have h0_bd : (if 2 ^ (t + 2) < 3 ^ m then
                      ‖ballotFourierSum (t + 2) m rem2 ((3 : ZMod (2 ^ rem2))⁻¹ ^ m * (r : ZMod (2 ^ rem2)))‖ else 0) ≤
                    (if 2 ^ (t + 2) < 3 ^ m then freeDiamondU2 r (t + 2) m rem2 else 0) := by
                  split_ifs <;> linarith
                nlinarith only [hstep', h0_bd, h1_ih, h2_ih, hc_nn]
              · rw [ite_eq_right hcond, ballotFourierSum_succ]
                have hcast0 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (rem2 + 1))) (ZMod (2 ^ (rem2 + 1)))
                    ((3 : ZMod (2 ^ (rem2 + 2)))⁻¹ ^ m * (r : ZMod (2 ^ (rem2 + 2)))) =
                    (3 : ZMod (2 ^ (rem2 + 1)))⁻¹ ^ m * (r : ZMod (2 ^ (rem2 + 1))) :=
                  castHom_inv_three_pow_le (Nat.le_succ _) m r
                have hcast1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (rem2 + 1))) (ZMod (2 ^ (rem2 + 1)))
                    ((3 : ZMod (2 ^ (rem2 + 2)))⁻¹ *
                      ((3 : ZMod (2 ^ (rem2 + 2)))⁻¹ ^ m * (r : ZMod (2 ^ (rem2 + 2))))) =
                    (3 : ZMod (2 ^ (rem2 + 1)))⁻¹ ^ (m + 1) * (r : ZMod (2 ^ (rem2 + 1))) := by
                  rw [show (3 : ZMod (2 ^ (rem2 + 2)))⁻¹ *
                      ((3 : ZMod (2 ^ (rem2 + 2)))⁻¹ ^ m * (r : ZMod (2 ^ (rem2 + 2)))) =
                      (3 : ZMod (2 ^ (rem2 + 2)))⁻¹ ^ (m + 1) * (r : ZMod (2 ^ (rem2 + 2))) by
                        rw [pow_succ']; ring]
                  exact castHom_inv_three_pow_le (Nat.le_succ _) (m + 1) r
                have h0_ih := ih (rem2 + 1) (by omega) (t + 1) m
                have h1_ih := ih (rem2 + 1) (by omega) (t + 1) (m + 1)
                refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                · split_ifs
                  · rw [hcast0]; exact h0_ih
                  · simp
                · split_ifs
                  · rw [norm_mul, norm_addCharB, one_mul, hcast1]; exact h1_ih
                  · simp

/-- **Supermartingale Contraction:** `freeDiamondU2 r t m rem ≤ lambdaFree6 ^ (minLoudFree6 r t m rem) * ballotCount t m rem`. -/
theorem freeDiamondU2_le_pow_minLoudFree6 (r : ℕ) :
    ∀ rem t m : ℕ, 2 ^ t ≤ 3 ^ m →
      freeDiamondU2 r t m rem ≤ lambdaFree6 ^ minLoudFree6 r t m rem * (ballotCount t m rem : ℝ) := by
  have hlam_pos : 0 < lambdaFree6 := by unfold lambdaFree6; norm_num
  have hlam_le1 : lambdaFree6 ≤ 1 := by unfold lambdaFree6; norm_num
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro t m hle
      cases rem with
      | zero => simp [freeDiamondU2, minLoudFree6, ballotCount_zero]
      | succ rem1 =>
          cases rem1 with
          | zero =>
              simp only [freeDiamondU2, minLoudFree6, pow_zero, one_mul]
              rw [ballotCount_succ]; simp [ballotCount_zero]
          | succ rem2 =>
              simp only [freeDiamondU2, minLoudFree6]
              by_cases hcond : 2 ≤ t ∧ 6 ≤ rem2 + 2 ∧ isFreeDepth t = true ∧ 2 ^ (t + 1) < 3 ^ m
              · rw [ite_eq_left hcond, ite_eq_left hcond]
                have h1 : 2 ^ (t + 2) < 3 ^ (m + 1) := by
                  calc 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ']
                    _ < 2 * 3 ^ m := Nat.mul_lt_mul_of_pos_left hcond.2.2.2 (by decide)
                    _ < 3 * 3 ^ m := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
                    _ = 3 ^ (m + 1) := by rw [pow_succ']
                have h2 : 2 ^ (t + 2) < 3 ^ (m + 2) :=
                  lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
                have hih1 := ih rem2 (by omega) (t + 2) (m + 1) (le_of_lt h1)
                have hih2 := ih rem2 (by omega) (t + 2) (m + 2) (le_of_lt h2)
                set ml := min
                  (if 2 ^ (t + 2) < 3 ^ m then minLoudFree6 r (t + 2) m rem2 else minLoudFree6 r (t + 2) (m + 1) rem2)
                  (min (minLoudFree6 r (t + 2) (m + 1) rem2) (minLoudFree6 r (t + 2) (m + 2) rem2))
                have hpow_le : ∀ a : ℕ, ml ≤ a → lambdaFree6 ^ a ≤ lambdaFree6 ^ ml := fun a ha =>
                  pow_le_pow_of_le_one hlam_pos.le hlam_le1 ha
                have hb0 : (if 2 ^ (t + 2) < 3 ^ m then freeDiamondU2 r (t + 2) m rem2 else 0) ≤
                    lambdaFree6 ^ ml * (if 2 ^ (t + 2) < 3 ^ m then (ballotCount (t + 2) m rem2 : ℝ) else 0) := by
                  split_ifs with h0
                  · have hih0 := ih rem2 (by omega) (t + 2) m (le_of_lt h0)
                    have hml0 : ml ≤ minLoudFree6 r (t + 2) m rem2 := by
                      dsimp only [ml]; simp [h0]
                    exact hih0.trans (mul_le_mul_of_nonneg_right (hpow_le _ hml0) (Nat.cast_nonneg _))
                  · simp
                have hb1 : freeDiamondU2 r (t + 2) (m + 1) rem2 ≤
                    lambdaFree6 ^ ml * (ballotCount (t + 2) (m + 1) rem2 : ℝ) :=
                  hih1.trans (mul_le_mul_of_nonneg_right
                    (hpow_le _ (le_trans (min_le_right _ _) (min_le_left _ _))) (Nat.cast_nonneg _))
                have hb2 : freeDiamondU2 r (t + 2) (m + 2) rem2 ≤
                    lambdaFree6 ^ ml * (ballotCount (t + 2) (m + 2) rem2 : ℝ) :=
                  hih2.trans (mul_le_mul_of_nonneg_right
                    (hpow_le _ (le_trans (min_le_right _ _) (min_le_right _ _))) (Nat.cast_nonneg _))
                have hcnt_r : (ballotCount t m (rem2 + 2) : ℝ) =
                    (if 2 ^ (t + 2) < 3 ^ m then (ballotCount (t + 2) m rem2 : ℝ) else 0) +
                    2 * (ballotCount (t + 2) (m + 1) rem2 : ℝ) +
                    (ballotCount (t + 2) (m + 2) rem2 : ℝ) := by
                  exact_mod_cast ballotCount_two_step_interior hcond.2.2.2
                have hmid_lb : (ballotCount t m (rem2 + 2) : ℝ) ≤
                    11 * (ballotCount (t + 2) (m + 1) rem2 : ℝ) := by
                  exact_mod_cast ballotCount_le_eleven_mul_mid hcond.2.2.2
                set c_mid : ℝ := (ballotCount (t + 2) (m + 1) rem2 : ℝ)
                set c_tot : ℝ := (ballotCount t m (rem2 + 2) : ℝ)
                set cs : ℝ := |Real.cos (Real.pi * (nodeU (rem2 + 2) m r : ℝ) / ((2 ^ (rem2 + 2) : ℕ) : ℝ))|
                have hcs_nn : 0 ≤ cs := abs_nonneg _
                have hcomb : (if 2 ^ (t + 2) < 3 ^ m then freeDiamondU2 r (t + 2) m rem2 else 0) +
                    2 * cs * freeDiamondU2 r (t + 2) (m + 1) rem2 +
                    freeDiamondU2 r (t + 2) (m + 2) rem2 ≤
                    lambdaFree6 ^ ml * (c_tot - 2 * (1 - cs) * c_mid) := by
                  have hlin : lambdaFree6 ^ ml * (c_tot - 2 * (1 - cs) * c_mid) =
                      lambdaFree6 ^ ml * (if 2 ^ (t + 2) < 3 ^ m then (ballotCount (t + 2) m rem2 : ℝ) else 0) +
                      2 * cs * (lambdaFree6 ^ ml * c_mid) +
                      lambdaFree6 ^ ml * (ballotCount (t + 2) (m + 2) rem2 : ℝ) := by
                    rw [hcnt_r]; ring
                  rw [hlin]
                  nlinarith only [hb0, hb1, hb2, hcs_nn]
                by_cases hq : isQuiet6 (rem2 + 2) m r = true
                · simp only [hq, ↓reduceIte, zero_add]
                  have hcs1 : cs ≤ 1 := Real.abs_cos_le_one _
                  have hnn_cm : 0 ≤ c_mid := Nat.cast_nonneg _
                  have hdrop : c_tot - 2 * (1 - cs) * c_mid ≤ c_tot := by nlinarith only [hcs1, hnn_cm]
                  exact hcomb.trans (mul_le_mul_of_nonneg_left hdrop (pow_nonneg hlam_pos.le _))
                · have hqf : isQuiet6 (rem2 + 2) m r = false := Bool.eq_false_iff.mpr hq
                  simp only [hqf, Bool.false_eq_true, ↓reduceIte]
                  have hcs_bd : cs ≤ 1 - (1 : ℝ) / 2048 :=
                    abs_cos_le_of_not_isQuiet6 hcond.2.1 hqf
                  have hdrop : c_tot - 2 * (1 - cs) * c_mid ≤ lambdaFree6 * c_tot := by
                    unfold lambdaFree6
                    nlinarith only [hcs_bd, hmid_lb, (Nat.cast_nonneg (ballotCount (t + 2) (m + 1) rem2) : 0 ≤ c_mid)]
                  calc _ ≤ lambdaFree6 ^ ml * (c_tot - 2 * (1 - cs) * c_mid) := hcomb
                    _ ≤ lambdaFree6 ^ ml * (lambdaFree6 * c_tot) :=
                        mul_le_mul_of_nonneg_left hdrop (pow_nonneg hlam_pos.le _)
                    _ = lambdaFree6 ^ (1 + ml) * c_tot := by rw [pow_add, pow_one]; ring
              · rw [ite_eq_right hcond, ite_eq_right hcond]
                have h1 : 2 ^ (t + 1) < 3 ^ (m + 1) := by
                  calc 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
                    _ ≤ 2 * 3 ^ m := Nat.mul_le_mul_left 2 hle
                    _ < 3 * 3 ^ m := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
                    _ = 3 ^ (m + 1) := by rw [pow_succ']
                have hih1 := ih (rem2 + 1) (by omega) (t + 1) (m + 1) (le_of_lt h1)
                set ml := min
                  (if 2 ^ (t + 1) < 3 ^ m then minLoudFree6 r (t + 1) m (rem2 + 1) else
                    minLoudFree6 r (t + 1) (m + 1) (rem2 + 1))
                  (if 2 ^ (t + 1) < 3 ^ (m + 1) then minLoudFree6 r (t + 1) (m + 1) (rem2 + 1) else
                    minLoudFree6 r (t + 1) m (rem2 + 1))
                have hpow_le : ∀ a : ℕ, ml ≤ a → lambdaFree6 ^ a ≤ lambdaFree6 ^ ml := fun a ha =>
                  pow_le_pow_of_le_one hlam_pos.le hlam_le1 ha
                rw [ballotCount_succ]; push_cast
                have hb1 : freeDiamondU2 r (t + 1) (m + 1) (rem2 + 1) ≤
                    lambdaFree6 ^ ml * (ballotCount (t + 1) (m + 1) (rem2 + 1) : ℝ) := by
                  have hml1 : ml ≤ minLoudFree6 r (t + 1) (m + 1) (rem2 + 1) := by
                    dsimp only [ml]; simp [h1]
                  exact hih1.trans (mul_le_mul_of_nonneg_right (hpow_le _ hml1) (Nat.cast_nonneg _))
                by_cases h0 : 2 ^ (t + 1) < 3 ^ m
                · have hih0 := ih (rem2 + 1) (by omega) (t + 1) m (le_of_lt h0)
                  have hml0 : ml ≤ minLoudFree6 r (t + 1) m (rem2 + 1) := by
                    dsimp only [ml]; simp [h0]
                  have hb0 := hih0.trans (mul_le_mul_of_nonneg_right (hpow_le _ hml0) (Nat.cast_nonneg _))
                  simp only [h0, h1, ↓reduceIte]; linarith
                · simp only [h0, h1, ↓reduceIte, zero_add]; exact hb1

/-- **Theorem 2B (`0` Axioms, Disjoint Free-Depth Supermartingale on Actual `C_L`):**
For every `L : ℕ` and `r : ℕ`, `‖ballotNu 0 0 L r‖ ≤ freeDiamondU2 r 0 0 L / |C_L| ≤ lambdaFree6 ^ minLoudFree6 r 0 0 L`. -/
theorem norm_ballotNu_le_freeDiamondU2_le_pow_minLoudFree6 (L r : ℕ) :
    ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤ freeDiamondU2 r 0 0 L / (ballotCount 0 0 L : ℝ) ∧
    freeDiamondU2 r 0 0 L / (ballotCount 0 0 L : ℝ) ≤ lambdaFree6 ^ minLoudFree6 r 0 0 L := by
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
  constructor
  · unfold ballotNu
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcnt_pos.le]
    refine div_le_div_of_nonneg_right ?_ hcnt_pos.le
    simpa only [pow_zero, one_mul] using norm_ballotFourierSum_le_freeDiamondU2 r L 0 0
  · rw [div_le_iff₀ hcnt_pos]
    exact freeDiamondU2_le_pow_minLoudFree6 r L 0 0 (by simp)

end

end CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase

/- APAF Bioinformatics | SturmianFreeDepthDiamondSupermartingaleBase.lean | Approved | 2026-12-20 -/
