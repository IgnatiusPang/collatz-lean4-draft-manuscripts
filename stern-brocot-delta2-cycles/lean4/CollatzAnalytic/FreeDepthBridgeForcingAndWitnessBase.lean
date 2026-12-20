/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase

/-!
# `h = 6` `3`-Step Bridge Forcing, Witness Path, & Monotone Tuples (`#609` Base 3A)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`):
1. **Theorem 3A (`h6_three_step_bridge_exact_integer_forcing`):**
   Exact integer forcing `signedRes n₁ j₁ r = 3^(j₂ - j₁) * signedRes n₂ j₂ r` and unique
   `liftQuiet` reconstruction across any consecutive `h = 6`-quiet Sturmian free depths (`Δ ≤ 3`).
2. **Witness Extraction (`exists_freeDepth_witness_from`):**
   Monotone `m`-sequence witness along remaining Sturmian free depths `flFrom L t`.
3. **Stars-and-Bars (`card_monoTuples_le`):**
   `(monoTuples k L).card ≤ Nat.choose (L + k) k`.
-/

namespace CollatzAnalytic.FreeDepthBridgeForcingAndWitnessBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase

/-! ## 1. Theorem 3A: `h = 6` `3`-Step Bridge Exact Integer Forcing -/

lemma signedRes_congr_mod (n j r : ℕ) :
    signedRes n j (r % 2 ^ n) = signedRes n j r := by
  have hu : nodeU n j (r % 2 ^ n) = nodeU n j r := by
    unfold nodeU
    exact congrArg (fun x : ZMod (2 ^ n) => ((3 : ZMod (2 ^ n))⁻¹ ^ (1 + j) * x).val)
      (ZMod.natCast_mod r (2 ^ n))
  unfold signedRes; rw [hu]

/-- Deterministic bottom-up `h = 6` quiet-to-quiet lift from `mod 2^{n₂}` to `mod 2^{n₁}`. -/
def liftQuiet (n₁ n₂ j₂ r_cur : ℕ) : ℕ :=
  (((3 : ℤ) ^ (1 + j₂) * signedRes n₂ j₂ r_cur) % (2 : ℤ) ^ n₁).toNat

private lemma three_pow_le_27 {e : ℕ} (he : e ≤ 3) : (3 : ℤ) ^ e ≤ 27 := by
  have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) he
  norm_num at this ⊢; exact this

private lemma two_pow_le_8 {d : ℕ} (hd : d ≤ 3) : (2 : ℤ) ^ d ≤ 8 := by
  have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hd
  norm_num at this ⊢; exact this

/-- **Theorem 3A (`0` Axioms, `h = 6` `3`-Step Bridge Exact Integer Forcing):**
Whenever two depths satisfy `6 ≤ n₂ ≤ n₁`, `n₁ - n₂ ≤ 3`, `j₁ ≤ j₂`, `j₂ - j₁ ≤ 3`, and both are
`h = 6`-quiet for `r`, we have `signedRes n₁ j₁ r = 3^(j₂ - j₁) * signedRes n₂ j₂ r` in `ℤ`,
and `liftQuiet n₁ n₂ j₂ (r % 2^n₂) = r % 2^n₁`. -/
theorem h6_three_step_bridge_exact_integer_forcing {n₁ n₂ j₁ j₂ r : ℕ}
    (hn₂ : 6 ≤ n₂) (hn : n₂ ≤ n₁) (hnd : n₁ - n₂ ≤ 3)
    (hj : j₁ ≤ j₂) (hjd : j₂ - j₁ ≤ 3)
    (hq1 : isQuiet6 n₁ j₁ r = true) (hq2 : isQuiet6 n₂ j₂ r = true) :
    signedRes n₁ j₁ r = (3 : ℤ) ^ (j₂ - j₁) * signedRes n₂ j₂ r ∧
    (2 : ℤ) ^ n₁ ∣ ((3 : ℤ) ^ (1 + j₂) * signedRes n₂ j₂ r - (r : ℤ)) ∧
    liftQuiet n₁ n₂ j₂ (r % 2 ^ n₂) = r % 2 ^ n₁ := by
  set e : ℕ := j₂ - j₁
  set b₁ : ℤ := signedRes n₁ j₁ r
  set b₂ : ℤ := signedRes n₂ j₂ r
  have hb1_lt : |b₁| < (2 : ℤ) ^ (n₁ - 6) := by
    unfold isQuiet6 at hq1; exact decide_eq_true_eq.mp hq1
  have hb2_lt : |b₂| < (2 : ℤ) ^ (n₂ - 6) := by
    unfold isQuiet6 at hq2; exact decide_eq_true_eq.mp hq2
  have hd1 : (2 : ℤ) ^ n₁ ∣ ((3 : ℤ) ^ (1 + j₁) * b₁ - (r : ℤ)) :=
    two_pow_dvd_three_pow_mul_signedRes_sub n₁ j₁ r
  have hd2 : (2 : ℤ) ^ n₂ ∣ ((3 : ℤ) ^ (1 + j₂) * b₂ - (r : ℤ)) :=
    two_pow_dvd_three_pow_mul_signedRes_sub n₂ j₂ r
  have hd1_lo : (2 : ℤ) ^ n₂ ∣ ((3 : ℤ) ^ (1 + j₁) * b₁ - (r : ℤ)) :=
    dvd_trans (pow_dvd_pow 2 hn) hd1
  have hd_sub : (2 : ℤ) ^ n₂ ∣ ((3 : ℤ) ^ (1 + j₁) * ((3 : ℤ) ^ e * b₂ - b₁)) := by
    have heq : (3 : ℤ) ^ (1 + j₁) * ((3 : ℤ) ^ e * b₂ - b₁) =
        ((3 : ℤ) ^ (1 + j₂) * b₂ - (r : ℤ)) - ((3 : ℤ) ^ (1 + j₁) * b₁ - (r : ℤ)) := by
      have hp : (3 : ℤ) ^ (1 + j₁) * (3 : ℤ) ^ e = (3 : ℤ) ^ (1 + j₂) := by
        rw [← pow_add, show 1 + j₁ + e = 1 + j₂ by omega]
      linear_combination b₂ * hp
    rw [heq]; exact dvd_sub hd2 hd1_lo
  have hcop : IsCoprime ((2 : ℤ) ^ n₂) ((3 : ℤ) ^ (1 + j₁)) :=
    (show IsCoprime (2 : ℤ) (3 : ℤ) from ⟨-1, 1, by norm_num⟩).pow
  have hd_diff : (2 : ℤ) ^ n₂ ∣ ((3 : ℤ) ^ e * b₂ - b₁) :=
    hcop.dvd_of_dvd_mul_left hd_sub
  have h3e_le : (3 : ℤ) ^ e ≤ 27 := three_pow_le_27 hjd
  have h2d_le : (2 : ℤ) ^ (n₁ - n₂) ≤ 8 := two_pow_le_8 hnd
  have h2n_split : (2 : ℤ) ^ n₂ = 64 * (2 : ℤ) ^ (n₂ - 6) := by
    conv_lhs => rw [show n₂ = 6 + (n₂ - 6) by omega, pow_add]; norm_num
  have h2n1_split : (2 : ℤ) ^ (n₁ - 6) = (2 : ℤ) ^ (n₁ - n₂) * (2 : ℤ) ^ (n₂ - 6) := by
    rw [← pow_add, show (n₁ - n₂) + (n₂ - 6) = n₁ - 6 by omega]
  have habs_lt : |(3 : ℤ) ^ e * b₂ - b₁| < (2 : ℤ) ^ n₂ := by
    have htri : |(3 : ℤ) ^ e * b₂ - b₁| ≤ (3 : ℤ) ^ e * |b₂| + |b₁| := by
      calc |(3 : ℤ) ^ e * b₂ - b₁| = |(3 : ℤ) ^ e * b₂ + (-b₁)| := by ring_nf
        _ ≤ |(3 : ℤ) ^ e * b₂| + |-b₁| := abs_add_le _ _
        _ = (3 : ℤ) ^ e * |b₂| + |b₁| := by
            rw [abs_mul, abs_of_nonneg (by positivity), abs_neg]
    have hp_pos : (0 : ℤ) < (2 : ℤ) ^ (n₂ - 6) := by positivity
    rw [h2n1_split] at hb1_lt
    have h1 : (3 : ℤ) ^ e * |b₂| < 27 * (2 : ℤ) ^ (n₂ - 6) := by nlinarith only [h3e_le, hb2_lt, abs_nonneg b₂, hp_pos]
    have h2 : |b₁| < 8 * (2 : ℤ) ^ (n₂ - 6) := by nlinarith only [h2d_le, hb1_lt, hp_pos]
    linarith [htri, h2n_split]
  have hdiff0 : (3 : ℤ) ^ e * b₂ - b₁ = 0 := by
    by_contra hne
    have hd_abs : (2 : ℤ) ^ n₂ ∣ |(3 : ℤ) ^ e * b₂ - b₁| := by
      rcases hd_diff with ⟨q, hq⟩
      rw [hq, abs_mul, abs_of_nonneg (by positivity)]; exact dvd_mul_right _ _
    have hle := Int.le_of_dvd (abs_pos.mpr hne) hd_abs
    linarith
  have hforce : b₁ = (3 : ℤ) ^ e * b₂ := by linarith
  have hd_full : (2 : ℤ) ^ n₁ ∣ ((3 : ℤ) ^ (1 + j₂) * b₂ - (r : ℤ)) := by
    have hrw : (3 : ℤ) ^ (1 + j₂) * b₂ - (r : ℤ) = (3 : ℤ) ^ (1 + j₁) * b₁ - (r : ℤ) := by
      rw [hforce, ← mul_assoc, ← pow_add, show 1 + j₁ + e = 1 + j₂ by omega]
    rw [hrw]; exact hd1
  have hlift : liftQuiet n₁ n₂ j₂ (r % 2 ^ n₂) = r % 2 ^ n₁ := by
    unfold liftQuiet
    rw [signedRes_congr_mod]
    have hmod_eq : ((3 : ℤ) ^ (1 + j₂) * b₂) % (2 : ℤ) ^ n₁ = (r : ℤ) % (2 : ℤ) ^ n₁ := by
      rcases hd_full with ⟨q, hq⟩
      have hre : (3 : ℤ) ^ (1 + j₂) * b₂ = (r : ℤ) + (2 : ℤ) ^ n₁ * q := by linarith
      rw [hre, Int.add_mul_emod_self_left]
    rw [hmod_eq]
    exact_mod_cast (by
      have hm : (r : ℤ) % (2 : ℤ) ^ n₁ = ((r % 2 ^ n₁ : ℕ) : ℤ) := by
        exact_mod_cast (Int.natCast_mod r (2 ^ n₁)).symm
      rw [hm]; exact Int.toNat_natCast (r % 2 ^ n₁) :
        ((r : ℤ) % (2 : ℤ) ^ n₁).toNat = r % 2 ^ n₁)
  exact ⟨hforce, hd_full, hlift⟩

/-! ## 2. Witness Path Extraction Along `freeDepthList L` -/

def flFrom (L t : ℕ) : List ℕ :=
  (freeDepthList L).filter (fun s => decide (t ≤ s))

private lemma flFrom_skip_nonfree {L t : ℕ} (hL : 6 ≤ L)
    (hnot : ¬ (2 ≤ t ∧ t + 6 ≤ L ∧ isFreeDepth t = true)) :
    flFrom L t = flFrom L (t + 1) := by
  unfold flFrom
  refine List.filter_congr fun s hs => ?_
  have hmem := (mem_freeDepthList_iff hL).mp hs
  by_cases heq : s = t
  · subst heq; exact (hnot hmem).elim
  · simp only [decide_eq_decide]; omega

private lemma flFrom_eq_cons_tail {L t : ℕ} (hL : 6 ≤ L)
    (ht : 2 ≤ t ∧ t + 6 ≤ L ∧ isFreeDepth t = true) :
    flFrom L t = t :: flFrom L (t + 2) := by
  have hnot1 : isFreeDepth (t + 1) = false := sturmian_free_depth_gap_ge_two t ht.2.2
  have hsplit : ∀ xs : List ℕ, xs.Pairwise (· < ·) →
      (∀ s ∈ xs, isFreeDepth s = true) → t ∈ xs →
      xs.filter (fun s => decide (t ≤ s)) = t :: xs.filter (fun s => decide (t + 2 ≤ s)) := by
    intro xs
    induction xs with
    | nil => intro _ _ hm; simp at hm
    | cons a rest ih =>
        intro hp hf hm
        rcases List.pairwise_cons.mp hp with ⟨hall, hrest⟩
        have hf_rest : ∀ s ∈ rest, isFreeDepth s = true := fun s hs => hf s (List.mem_cons_of_mem a hs)
        rcases List.mem_cons.mp hm with rfl | ht_rest
        · have hcongr : rest.filter (fun s => decide (t ≤ s)) =
              rest.filter (fun s => decide (t + 2 ≤ s)) := by
            refine List.filter_congr fun s hs => ?_
            have hlt : t < s := hall s hs
            have hne1 : s ≠ t + 1 := by
              intro he; subst he
              have := hf_rest (t + 1) hs
              rw [hnot1] at this; cases this
            simp only [decide_eq_decide]; omega
          rw [List.filter_cons, List.filter_cons,
            ite_eq_left (by simp : decide (t ≤ t) = true),
            ite_eq_right (by simp : ¬ decide (t + 2 ≤ t) = true), hcongr]
        · have halt : a < t := hall t ht_rest
          simp only [List.filter_cons, show ¬ (t ≤ a) by omega, show ¬ (t + 2 ≤ a) by omega,
            decide_false, ↓reduceIte]
          exact ih hrest hf_rest ht_rest
  exact hsplit (freeDepthList L) (List.Pairwise.filter _ List.pairwise_lt_range)
    (fun s hs => ((mem_freeDepthList_iff hL).mp hs).2.2)
    ((mem_freeDepthList_iff hL).mpr ht)

private lemma two_pow_lt_three_pow_of_ge_two {t m : ℕ} (ht : 2 ≤ t) (hle : 2 ^ t ≤ 3 ^ m) :
    2 ^ t < 3 ^ m := by
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h4 : 4 ∣ 2 ^ t := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 ht
  have h2 : 2 ∣ 3 ^ m := dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4) (by rw [heq])
  have hodd : ∀ k : ℕ, ¬ (2 ∣ 3 ^ k) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        rw [pow_succ]; intro h
        rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h with h1 | h3
        · exact ih h1
        · norm_num at h3
  exact hodd m h2

/-- Witness extraction: `minLoudFree6 r t m rem` upper-bounds a concrete monotone `m`-sequence
along the remaining Sturmian free depths `flFrom L t`. -/
lemma exists_freeDepth_witness_from (L r : ℕ) (hL : 8 ≤ L) :
    ∀ rem t m : ℕ, t + rem = L → 2 ^ t ≤ 3 ^ m →
      ∃ ms : List ℕ, ∃ hlen : ms.length = (flFrom L t).length,
        ms.Pairwise (· ≤ ·) ∧
        (∀ i (hi : i < ms.length),
          m ≤ ms[i] ∧
          ms[i] ≤ m + ((flFrom L t)[i]'(hlen ▸ hi)) - t) ∧
        (∀ i (hi : i + 1 < ms.length),
          ms[i + 1] - ms[i] ≤ ((flFrom L t)[i + 1]'(hlen ▸ hi)) -
            ((flFrom L t)[i]'(hlen ▸ Nat.lt_of_succ_lt hi))) ∧
        ((List.range ms.length).filter (fun i =>
          if hi : i < ms.length then
            decide (isQuiet6 (L - (flFrom L t)[i]'(hlen ▸ hi)) ms[i] r = false)
          else false)).length ≤ minLoudFree6 r t m rem := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro t m htrem hle
      cases rem with
      | zero =>
          have hfl : flFrom L t = [] := by
            unfold flFrom; rw [List.filter_eq_nil_iff]
            intro s hs; have := ((mem_freeDepthList_iff (by omega)).mp hs).2.1
            simp only [decide_eq_true_eq]; omega
          exact ⟨[], by simp [hfl], by simp, by simp, by simp, by simp⟩
      | succ rem1 =>
          cases rem1 with
          | zero =>
              have hfl : flFrom L t = [] := by
                unfold flFrom; rw [List.filter_eq_nil_iff]
                intro s hs; have := ((mem_freeDepthList_iff (by omega)).mp hs).2.1
                simp only [decide_eq_true_eq]; omega
              exact ⟨[], by simp [hfl], by simp, by simp, by simp, by simp⟩
          | succ rem2 =>
              by_cases hf : 2 ≤ t ∧ 6 ≤ rem2 + 2 ∧ isFreeDepth t = true
              · have hlt_m : 2 ^ t < 3 ^ m := two_pow_lt_three_pow_of_ge_two hf.1 hle
                have hmin_le : ballotMinM t ≤ m := ballotMinM_le_of_lt hlt_m
                have hint : 2 ^ (t + 1) < 3 ^ m :=
                  lt_of_lt_of_le ((isFreeDepth_iff t).mp hf.2.2)
                    (Nat.pow_le_pow_right (by decide) hmin_le)
                have hcond : 2 ≤ t ∧ 6 ≤ rem2 + 2 ∧ isFreeDepth t = true ∧ 2 ^ (t + 1) < 3 ^ m :=
                  ⟨hf.1, hf.2.1, hf.2.2, hint⟩
                have hfl_eq : flFrom L t = t :: flFrom L (t + 2) :=
                  flFrom_eq_cons_tail (by omega) ⟨hf.1, by omega, hf.2.2⟩
                have h1 : 2 ^ (t + 2) < 3 ^ (m + 1) := by
                  calc 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ']
                    _ < 2 * 3 ^ m := Nat.mul_lt_mul_of_pos_left hint (by decide)
                    _ < 3 * 3 ^ m := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
                    _ = 3 ^ (m + 1) := by rw [pow_succ']
                have h2 : 2 ^ (t + 2) < 3 ^ (m + 2) :=
                  lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
                simp only [minLoudFree6, ite_eq_left hcond]
                set d0 := if 2 ^ (t + 2) < 3 ^ m then minLoudFree6 r (t + 2) m rem2
                  else minLoudFree6 r (t + 2) (m + 1) rem2
                set d1 := minLoudFree6 r (t + 2) (m + 1) rem2
                set d2 := minLoudFree6 r (t + 2) (m + 2) rem2
                have hpick : ∃ dm : ℕ, dm ≤ 2 ∧ 2 ^ (t + 2) ≤ 3 ^ (m + dm) ∧
                    minLoudFree6 r (t + 2) (m + dm) rem2 ≤ min d0 (min d1 d2) := by
                  by_cases h0_le : d0 ≤ min d1 d2
                  · by_cases ha0 : 2 ^ (t + 2) < 3 ^ m
                    · exact ⟨0, by omega, le_of_lt ha0, by
                        rw [min_eq_left h0_le]; dsimp only [d0]; rw [ite_eq_left ha0, add_zero]⟩
                    · exact ⟨1, by omega, le_of_lt h1, by
                        rw [min_eq_left h0_le]; dsimp only [d0]; rw [ite_eq_right ha0]⟩
                  · push Not at h0_le
                    by_cases h12 : d1 ≤ d2
                    · exact ⟨1, by omega, le_of_lt h1, by rw [min_eq_right h0_le.le, min_eq_left h12]⟩
                    · push Not at h12
                      exact ⟨2, by omega, le_of_lt h2, by rw [min_eq_right h0_le.le, min_eq_right h12.le]⟩
                rcases hpick with ⟨dm, hdm_le, hdm_alive, hdm_min⟩
                rcases ih rem2 (by omega) (t + 2) (m + dm) (by omega) hdm_alive with
                  ⟨tail, hlen, hpw, hbds, hdiff, hcnt⟩
                have hlen_cons : (m :: tail).length = (flFrom L t).length := by simp [hfl_eq, hlen]
                refine ⟨m :: tail, hlen_cons, ?_, ?_, ?_, ?_⟩
                · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hpw⟩
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
                  have := (hbds i hi).1; omega
                · intro i hi
                  cases i with
                  | zero => simp [hfl_eq]
                  | succ i' =>
                      have hi' : i' < tail.length := by simp at hi; omega
                      have hbt := hbds i' hi'
                      have hf_i : (flFrom L t)[i' + 1]'(hlen_cons ▸ hi) =
                          (flFrom L (t + 2))[i']'(hlen ▸ hi') := by simp [hfl_eq]
                      have hf_ge : t + 2 ≤ (flFrom L (t + 2))[i']'(hlen ▸ hi') := by
                        have hm_f : (flFrom L (t + 2))[i']'(hlen ▸ hi') ∈ flFrom L (t + 2) :=
                          List.getElem_mem _
                        exact decide_eq_true_eq.mp (List.mem_filter.mp hm_f).2
                      simp only [List.getElem_cons_succ, hf_i]
                      exact ⟨by omega, by omega⟩
                · intro i hi
                  cases i with
                  | zero =>
                      have h0t : 0 < tail.length := by simp at hi; omega
                      have hbt := hbds 0 h0t
                      have hf0 : (flFrom L t)[0]'(hlen_cons ▸ Nat.lt_of_succ_lt hi) = t := by
                        simp [hfl_eq]
                      have hf1 : (flFrom L t)[1]'(hlen_cons ▸ hi) =
                          (flFrom L (t + 2))[0]'(hlen ▸ h0t) := by simp [hfl_eq]
                      simp only [List.getElem_cons_zero, List.getElem_cons_succ, hf0, hf1]
                      omega
                  | succ i' =>
                      have hi' : i' + 1 < tail.length := by simp at hi; omega
                      have := hdiff i' hi'
                      simp only [List.getElem_cons_succ,
                        show (flFrom L t)[i' + 2]'(hlen_cons ▸ hi) =
                          (flFrom L (t + 2))[i' + 1]'(hlen ▸ hi') by simp [hfl_eq],
                        show (flFrom L t)[i' + 1]'(hlen_cons ▸ Nat.lt_of_succ_lt hi) =
                          (flFrom L (t + 2))[i']'(hlen ▸ Nat.lt_of_succ_lt hi') by simp [hfl_eq]]
                      exact this
                · have hlen_eq : (m :: tail).length = tail.length + 1 := rfl
                  have hsplit : ((List.range (tail.length + 1)).filter (fun i =>
                      if hi : i < (m :: tail).length then
                        decide (isQuiet6 (L - (flFrom L t)[i]'(hlen_cons ▸ hi)) (m :: tail)[i] r = false)
                      else false)).length =
                    (if isQuiet6 (rem2 + 2) m r then 0 else 1) +
                    ((List.range tail.length).filter (fun i =>
                      if hi : i < tail.length then
                        decide (isQuiet6 (L - (flFrom L (t + 2))[i]'(hlen ▸ hi)) tail[i] r = false)
                      else false)).length := by
                    have hhead : (L - (flFrom L t)[0]'(by simp [hfl_eq])) = rem2 + 2 := by
                      simp [hfl_eq]; omega
                    have hrng : List.range (tail.length + 1) = 0 :: (List.range tail.length).map Nat.succ :=
                      List.range_succ_eq_map (n := tail.length)
                    rw [hrng, List.filter_cons, List.filter_map]
                    have hmap : ((List.range tail.length).filter ((fun i =>
                        if hi : i < (m :: tail).length then
                          decide (isQuiet6 (L - (flFrom L t)[i]'(hlen_cons ▸ hi)) (m :: tail)[i] r = false)
                        else false) ∘ Nat.succ)) =
                      (List.range tail.length).filter (fun i =>
                        if hi : i < tail.length then
                          decide (isQuiet6 (L - (flFrom L (t + 2))[i]'(hlen ▸ hi)) tail[i] r = false)
                        else false) := by
                      refine List.filter_congr fun i hi => ?_
                      have hilt : i < tail.length := List.mem_range.mp hi
                      simp only [Function.comp_apply, show i.succ < (m :: tail).length by simp; omega,
                        hilt, ↓reduceDIte, List.getElem_cons_succ, hfl_eq]
                    rw [hmap]
                    have hlen_m : (((List.range tail.length).filter (fun i =>
                        if hi : i < tail.length then
                          decide (isQuiet6 (L - (flFrom L (t + 2))[i]'(hlen ▸ hi)) tail[i] r = false)
                        else false)).map Nat.succ).length =
                      ((List.range tail.length).filter (fun i =>
                        if hi : i < tail.length then
                          decide (isQuiet6 (L - (flFrom L (t + 2))[i]'(hlen ▸ hi)) tail[i] r = false)
                        else false)).length := List.length_map _
                    simp only [show 0 < (m :: tail).length by simp, ↓reduceDIte,
                      List.getElem_cons_zero, hhead]
                    by_cases hq : isQuiet6 (rem2 + 2) m r = true
                    · simp [hq]
                    · have hqf : isQuiet6 (rem2 + 2) m r = false := Bool.eq_false_iff.mpr hq
                      simp [hqf]; omega
                  exact hsplit ▸ by omega
              · have hcond : ¬ (2 ≤ t ∧ 6 ≤ rem2 + 2 ∧ isFreeDepth t = true ∧ 2 ^ (t + 1) < 3 ^ m) :=
                  fun h => hf ⟨h.1, h.2.1, h.2.2.1⟩
                have hfl_eq : flFrom L t = flFrom L (t + 1) :=
                  flFrom_skip_nonfree (by omega) (fun h => hf ⟨h.1, by omega, h.2.2⟩)
                simp only [minLoudFree6, ite_eq_right hcond]
                have h1 : 2 ^ (t + 1) < 3 ^ (m + 1) := by
                  calc 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
                    _ ≤ 2 * 3 ^ m := Nat.mul_le_mul_left 2 hle
                    _ < 3 * 3 ^ m := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
                    _ = 3 ^ (m + 1) := by rw [pow_succ']
                have hpick : ∃ dm : ℕ, dm ≤ 1 ∧ 2 ^ (t + 1) ≤ 3 ^ (m + dm) ∧
                    minLoudFree6 r (t + 1) (m + dm) (rem2 + 1) ≤
                      min (if 2 ^ (t + 1) < 3 ^ m then minLoudFree6 r (t + 1) m (rem2 + 1)
                           else minLoudFree6 r (t + 1) (m + 1) (rem2 + 1))
                          (if 2 ^ (t + 1) < 3 ^ (m + 1) then minLoudFree6 r (t + 1) (m + 1) (rem2 + 1)
                           else minLoudFree6 r (t + 1) m (rem2 + 1)) := by
                  by_cases h0 : 2 ^ (t + 1) < 3 ^ m
                  · simp only [h0, h1, ↓reduceIte]
                    by_cases hc : minLoudFree6 r (t + 1) m (rem2 + 1) ≤ minLoudFree6 r (t + 1) (m + 1) (rem2 + 1)
                    · exact ⟨0, by omega, le_of_lt h0, by simp [min_eq_left hc]⟩
                    · exact ⟨1, by omega, le_of_lt h1, by simp [min_eq_right (le_of_not_ge hc)]⟩
                  · simp only [h0, h1, ↓reduceIte, min_self]
                    exact ⟨1, by omega, le_of_lt h1, le_rfl⟩
                rcases hpick with ⟨dm, hdm_le, hdm_alive, hdm_min⟩
                rcases ih (rem2 + 1) (by omega) (t + 1) (m + dm) (by omega) hdm_alive with
                  ⟨ms, hlen, hpw, hbds, hdiff, hcnt⟩
                have hlen_t : ms.length = (flFrom L t).length := by rw [hlen, hfl_eq]
                refine ⟨ms, hlen_t, hpw, ?_, ?_, ?_⟩
                · intro i hi
                  have hbt := hbds i hi
                  have hf_i : (flFrom L t)[i]'(hlen_t ▸ hi) = (flFrom L (t + 1))[i]'(hlen ▸ hi) := by
                    simp [hfl_eq]
                  rw [hf_i]; exact ⟨by omega, by omega⟩
                · intro i hi
                  have := hdiff i hi
                  simp only [hfl_eq] at this ⊢; exact this
                · simp only [hfl_eq] at hcnt ⊢
                  exact hcnt.trans hdm_min


/-! ## 3. Monotone Tuple Stars-and-Bars Count -/

/-- Stars-and-bars count of monotone tuples `Fin k → ℕ` bounded by `L`. -/
def monoTuples (k L : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range (L + 1))).filter
    (fun f => Monotone f)

lemma card_monoTuples_le (k L : ℕ) :
    (monoTuples k L).card ≤ Nat.choose (L + k) k := by
  let enc : (Fin k → ℕ) → Finset ℕ := fun f => Finset.univ.image (fun i : Fin k => f i + i.val)
  have hmem_pow : ∀ f ∈ monoTuples k L, enc f ∈ (Finset.range (L + k)).powersetCard k := by
    intro f hf
    rw [Finset.mem_powersetCard]
    have ⟨hf_rng, hf_mono⟩ := Finset.mem_filter.mp hf
    have hlt : ∀ i : Fin k, f i ≤ L := fun i => by
      have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hf_rng i); omega
    constructor
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr (by have := hlt i; omega)
    · have hinj : Set.InjOn (fun i : Fin k => f i + i.val) (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)) := by
        intro i _ j _ hij
        have h1 : i.val = j.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt_ij | hgt_ij
          · have hle := hf_mono (le_of_lt (show i < j from hlt_ij))
            have : f i + i.val < f j + j.val := by omega
            exact absurd hij (ne_of_lt this)
          · have hle := hf_mono (le_of_lt (show j < i from hgt_ij))
            have : f j + j.val < f i + i.val := by omega
            exact absurd hij (ne_of_gt this)
        exact Fin.ext h1
      rw [Finset.card_image_of_injOn (by simpa only [Finset.coe_univ] using hinj),
        Finset.card_univ, Fintype.card_fin]
  have hinj_enc : Set.InjOn enc (monoTuples k L) := by
    intro f hf g hg heq
    have hf_mono := (Finset.mem_filter.mp hf).2
    have hg_mono := (Finset.mem_filter.mp hg).2
    have hstrict : ∀ h : Fin k → ℕ, Monotone h → StrictMono (fun i : Fin k => h i + i.val) :=
      fun h hm i j hij => by
        have hle : h i ≤ h j := hm (le_of_lt hij)
        have hlt : i.val < j.val := hij
        exact Nat.add_lt_add_of_le_of_lt hle hlt
    have hfs := hstrict f hf_mono
    have hgs := hstrict g hg_mono
    funext i
    have hord : ∀ (a b : Fin k → ℕ), StrictMono (fun x => a x + x.val) →
        StrictMono (fun x => b x + x.val) →
        Finset.univ.image (fun x => a x + x.val) = Finset.univ.image (fun x => b x + x.val) →
        a i + i.val = b i + i.val := by
      intro a b hsa hsb himg
      have hcard_lt : ∀ (s : Fin k → ℕ), StrictMono (fun x => s x + x.val) →
          ((Finset.univ.image (fun x => s x + x.val)).filter (· < s i + i.val)).card = i.val := by
        intro s hs
        have hfeq : (Finset.univ.image (fun x => s x + x.val)).filter (· < s i + i.val) =
            (Finset.univ.filter (fun x : Fin k => x < i)).image (fun x => s x + x.val) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨x, rfl⟩, hylt⟩; exact ⟨x, hs.lt_iff_lt.mp hylt, rfl⟩
          · rintro ⟨x, hxlt, rfl⟩; exact ⟨⟨x, rfl⟩, hs hxlt⟩
        rw [hfeq, Finset.card_image_of_injective _ hs.injective]
        have hbij : (Finset.univ.filter (fun x : Fin k => x < i)).image Fin.val = Finset.range i.val := by
          ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hv; exact ⟨⟨v, by omega⟩, hv, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc1 := hcard_lt a hsa
        have hc2 := hcard_lt b hsb
        have hmem_ai : a i + i.val ∈ Finset.univ.image (fun x => b x + x.val) := by
          rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hsub : (Finset.univ.image (fun x => a x + x.val)).filter (· < a i + i.val) ⊂
            (Finset.univ.image (fun x => b x + x.val)).filter (· < b i + i.val) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy => ?_, fun he => ?_⟩
          · rw [Finset.mem_filter] at hy ⊢
            exact ⟨by rw [← himg]; exact hy.1, lt_trans hy.2 hlt⟩
          · have hmem : a i + i.val ∈ (Finset.univ.image (fun x => b x + x.val)).filter (· < b i + i.val) :=
              Finset.mem_filter.mpr ⟨hmem_ai, hlt⟩
            rw [← he, Finset.mem_filter] at hmem
            exact lt_irrefl _ hmem.2
        have := Finset.card_lt_card hsub; omega
      · have hc1 := hcard_lt a hsa
        have hc2 := hcard_lt b hsb
        have hmem_bi : b i + i.val ∈ Finset.univ.image (fun x => a x + x.val) := by
          rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hsub : (Finset.univ.image (fun x => b x + x.val)).filter (· < b i + i.val) ⊂
            (Finset.univ.image (fun x => a x + x.val)).filter (· < a i + i.val) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy => ?_, fun he => ?_⟩
          · rw [Finset.mem_filter] at hy ⊢
            exact ⟨by rw [himg]; exact hy.1, lt_trans hy.2 hgt⟩
          · have hmem : b i + i.val ∈ (Finset.univ.image (fun x => a x + x.val)).filter (· < a i + i.val) :=
              Finset.mem_filter.mpr ⟨hmem_bi, hgt⟩
            rw [← he, Finset.mem_filter] at hmem
            exact lt_irrefl _ hmem.2
        have := Finset.card_lt_card hsub; omega
    have he := hord f g hfs hgs heq
    omega
  calc (monoTuples k L).card
      ≤ ((Finset.range (L + k)).powersetCard k).card :=
        Finset.card_le_card_of_injOn enc hmem_pow hinj_enc
    _ = Nat.choose (L + k) k := by rw [Finset.card_powersetCard, Finset.card_range]

end

end CollatzAnalytic.FreeDepthBridgeForcingAndWitnessBase

/- APAF Bioinformatics | FreeDepthBridgeForcingAndWitnessBase.lean | Approved | 2026-12-20 -/
