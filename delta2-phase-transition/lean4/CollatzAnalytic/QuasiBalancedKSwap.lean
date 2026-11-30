import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import CollatzAnalytic.UnconditionalCycles
import CollatzAnalytic.NoChristoffelCycles
import CollatzAnalytic.NoTwoSwapCycles
import CollatzAnalytic.TwoSwapCutRotation

/-!
# Böhm–Sontacchi 2-Adic Injectivity & Quasi-Balanced `k`-Swap Cycle Obstructions

Provides:
1. **`wordC_mod_two_pow_ne_of_ne` / `wordC_ne_of_ne`:** Pure `{0, ..., S - 1}` 2-adic Böhm–Sontacchi
   injectivity in the `onesAfter`/`wordC` representation (`wordC S w1 % 2^S ≠ wordC S w2 % 2^S`
   for any distinct equal-weight parity words).
2. **`k_nonwrapping_swaps_cofactor_bound`:** Chaining `k ≥ 1` disjoint non-wrapping adjacent swaps
   anchored at `p 0 = 0` with `p (k - 1) ≤ W < S - 1` under upper discrepancy `D₀` factors out
   `3 ^ a_min` leaving a nonzero integer cofactor `Core` bounded by `k * 3^(D₀ + 1) * 2^W`.
3. **`no_quasi_balanced_k_swap_cycle` & `no_quasi_balanced_k_swap_cycle_unconditional`:** Derives
   contradictions against any integer Collatz cycle both from explicit gap `h_rhin_gap` and
   unconditionally above `24727 ≤ S` via `CollatzAnalytic.scaledRhinForm23_main`.
-/

namespace CollatzAnalytic.QuasiBalancedKSwap

open scoped BigOperators
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.NoTwoSwapCycles
open CollatzAnalytic.TwoSwapCutRotation

/-!
## 1. Böhm–Sontacchi 2-Adic Injectivity via `wordC` & `onesAfter`
-/

/-- Conservation of `1`s: for any `k < S` with `w k = true`,
`onesBefore k + 1 + onesAfter S w k = onesTotal S w`. -/
lemma onesBefore_add_onesAfter {S k : ℕ} (hk : k < S) (w : ℕ → Bool) (hwk : w k = true) :
    ((Finset.range k).filter (fun i => w i = true)).card + 1 + onesAfter S w k =
      onesTotal S w := by
  unfold onesAfter onesTotal
  have h_part : Finset.range S = Finset.range k ∪ insert k (Finset.Ioo k S) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ioo]
    omega
  have h_disj : Disjoint (Finset.range k) (insert k (Finset.Ioo k S)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo] at hi1 hi2
    omega
  rw [h_part, Finset.filter_union,
      Finset.card_union_of_disjoint (h_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.filter_insert]
  simp only [hwk, ↓reduceIte]
  rw [Finset.card_insert_of_notMem (by simp)]
  omega

/-- Prefix agreement plus equal `onesTotal` forces identical `onesAfter` on the agreed prefix. -/
lemma onesAfter_eq_of_prefix_eq {S k₀ : ℕ} {w1 w2 : ℕ → Bool}
    (hk₀ : k₀ < S)
    (h_tot : onesTotal S w1 = onesTotal S w2)
    (h_pref : ∀ i < k₀, w1 i = w2 i)
    {k : ℕ} (hk : k < k₀) (hw1k : w1 k = true) :
    onesAfter S w1 k = onesAfter S w2 k := by
  have hw2k : w2 k = true := (h_pref k hk).symm.trans hw1k
  have hb1 := onesBefore_add_onesAfter (lt_trans hk hk₀) w1 hw1k
  have hb2 := onesBefore_add_onesAfter (lt_trans hk hk₀) w2 hw2k
  have h_bef_eq :
      ((Finset.range k).filter (fun i => w1 i = true)).card =
      ((Finset.range k).filter (fun i => w2 i = true)).card := by
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [h_pref i (lt_trans (Finset.mem_range.mp hi) hk)]
  omega

/-- Tail vanishing modulo `2^(k₀ + 1)`: all terms with `k > k₀` are multiples of `2^(k₀ + 1)`. -/
lemma sum_tail_dvd_two_pow_succ (S k₀ : ℕ) (w : ℕ → Bool) :
    2 ^ (k₀ + 1) ∣ ∑ k ∈ Finset.Ioo k₀ S, if w k then 3 ^ (onesAfter S w k) * 2 ^ k else 0 := by
  apply Finset.dvd_sum
  intro k hk
  split_ifs
  · have hk_ge : k₀ + 1 ≤ k := (Finset.mem_Ioo.mp hk).1
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hk_ge) _
  · exact dvd_zero _

private lemma mod_eq_add_implies_dvd {M P R : ℕ} (h : P % M = (P + R) % M) : M ∣ R := by
  have h1 := Nat.div_add_mod P M
  have h2 := Nat.div_add_mod (P + R) M
  refine ⟨(P + R) / M - P / M, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

/-- **Böhm–Sontacchi 2-Adic Injectivity Theorem:**
If `onesTotal S w1 = onesTotal S w2` and `∃ k < S, w1 k ≠ w2 k`, then
`wordC S w1 % 2 ^ S ≠ wordC S w2 % 2 ^ S`. -/
theorem wordC_mod_two_pow_ne_of_ne {S : ℕ} {w1 w2 : ℕ → Bool}
    (h_tot : onesTotal S w1 = onesTotal S w2)
    (h_diff : ∃ k < S, w1 k ≠ w2 k) :
    wordC S w1 % 2 ^ S ≠ wordC S w2 % 2 ^ S := by
  classical
  let k₀ := Nat.find h_diff
  obtain ⟨hk₀_lt, hk₀_ne⟩ : k₀ < S ∧ w1 k₀ ≠ w2 k₀ := Nat.find_spec h_diff
  have h_pref : ∀ i < k₀, w1 i = w2 i := by
    intro i hi
    by_contra hne
    exact Nat.find_min h_diff hi ⟨lt_trans hi hk₀_lt, hne⟩
  intro h_modS
  have h_dvd_pow : 2 ^ (k₀ + 1) ∣ 2 ^ S := Nat.pow_dvd_pow 2 (by omega)
  have h_mod_k₀ : wordC S w1 % 2 ^ (k₀ + 1) = wordC S w2 % 2 ^ (k₀ + 1) := by
    calc wordC S w1 % 2 ^ (k₀ + 1)
        = (wordC S w1 % 2 ^ S) % 2 ^ (k₀ + 1) := (Nat.mod_mod_of_dvd _ h_dvd_pow).symm
      _ = (wordC S w2 % 2 ^ S) % 2 ^ (k₀ + 1) := by rw [h_modS]
      _ = wordC S w2 % 2 ^ (k₀ + 1) := Nat.mod_mod_of_dvd _ h_dvd_pow
  have h_split : ∀ w : ℕ → Bool,
      wordC S w =
      (∑ k ∈ Finset.range k₀, if w k then 3 ^ (onesAfter S w k) * 2 ^ k else 0) +
      (if w k₀ then 3 ^ (onesAfter S w k₀) * 2 ^ k₀ else 0) +
      (∑ k ∈ Finset.Ioo k₀ S, if w k then 3 ^ (onesAfter S w k) * 2 ^ k else 0) := by
    intro w
    unfold wordC
    have h_part : Finset.range S = Finset.range k₀ ∪ insert k₀ (Finset.Ioo k₀ S) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ioo]
      omega
    have h_disj : Disjoint (Finset.range k₀) (insert k₀ (Finset.Ioo k₀ S)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo] at hi1 hi2
      omega
    rw [h_part, Finset.sum_union h_disj, Finset.sum_insert (by simp)]
    ring
  have h_pref_sum_eq :
      (∑ k ∈ Finset.range k₀, if w1 k then 3 ^ (onesAfter S w1 k) * 2 ^ k else 0) =
      (∑ k ∈ Finset.range k₀, if w2 k then 3 ^ (onesAfter S w2 k) * 2 ^ k else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk_lt : k < k₀ := Finset.mem_range.mp hk
    cases hwk : w1 k
    · have hw2k : w2 k = false := (h_pref k hk_lt).symm.trans hwk
      simp [hwk, hw2k]
    · have hw2k : w2 k = true := (h_pref k hk_lt).symm.trans hwk
      have hoa := onesAfter_eq_of_prefix_eq hk₀_lt h_tot h_pref hk_lt hwk
      simp [hw2k, hoa]
  obtain ⟨q1, hq1⟩ := sum_tail_dvd_two_pow_succ S k₀ w1
  obtain ⟨q2, hq2⟩ := sum_tail_dvd_two_pow_succ S k₀ w2
  set P := ∑ k ∈ Finset.range k₀, if w2 k then 3 ^ (onesAfter S w2 k) * 2 ^ k else 0
  have h_odd_not_dvd : ∀ r : ℕ, ¬ (2 ^ (k₀ + 1) ∣ 3 ^ r * 2 ^ k₀) := by
    intro r ⟨m, hm⟩
    have h_eq : 3 ^ r * 2 ^ k₀ = (2 * m) * 2 ^ k₀ := by
      calc 3 ^ r * 2 ^ k₀ = 2 ^ (k₀ + 1) * m := hm
        _ = (2 * m) * 2 ^ k₀ := by rw [pow_succ]; ring
    have h3_even : 3 ^ r = 2 * m := Nat.eq_of_mul_eq_mul_right (by positivity) h_eq
    have h2_3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨m, h3_even⟩
    omega
  cases hw1 : w1 k₀ <;> cases hw2 : w2 k₀
  · exact hk₀_ne (hw1.trans hw2.symm)
  · rw [h_split w1, h_split w2, h_pref_sum_eq, hq1, hq2, hw1, hw2] at h_mod_k₀
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h_mod_k₀
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h_mod_k₀
    exact h_odd_not_dvd _ (mod_eq_add_implies_dvd h_mod_k₀)
  · rw [h_split w1, h_split w2, h_pref_sum_eq, hq1, hq2, hw1, hw2] at h_mod_k₀
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h_mod_k₀
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h_mod_k₀
    exact h_odd_not_dvd _ (mod_eq_add_implies_dvd h_mod_k₀.symm)
  · exact hk₀_ne (hw1.trans hw2.symm)

/-- Immediate corollary: non-vanishing of `wordC S w2 - wordC S w1` for any distinct equal-weight words. -/
theorem wordC_ne_of_ne {S : ℕ} {w1 w2 : ℕ → Bool}
    (h_tot : onesTotal S w1 = onesTotal S w2)
    (h_diff : ∃ k < S, w1 k ≠ w2 k) :
    wordC S w1 ≠ wordC S w2 := by
  intro h_eq
  exact wordC_mod_two_pow_ne_of_ne h_tot h_diff (congrArg (· % 2 ^ S) h_eq)

/-!
## 2. Chaining `k` Non-Wrapping Adjacent Swaps (`0 = p₀ < p₁ < ... < p_{k-1} ≤ W`)
-/

/-- Upper-bound discrepancy `D₀` on `u`: every interval `Ioo a b` (`a < b ≤ S`) satisfies
`onesIn * S ≤ (b - a) * A + D₀ * S`, yielding `3 ^ onesIn ≤ 3 ^ D₀ * 2 ^ (b - a)` when `3^A ≤ 2^S`. -/
def HasUpperDiscrepancy (S A D₀ : ℕ) (u : ℕ → Bool) : Prop :=
  ∀ a b : ℕ, a < b → b ≤ S →
    ((Finset.Ioo a b).filter (fun i => u i = true)).card * S ≤ (b - a) * A + D₀ * S

/-- Key discrepancy-to-exponential conversion: if `3^A ≤ 2^S` (`1 ≤ S`) and `c * S ≤ L * A + D₀ * S`,
then `3 ^ c ≤ 3 ^ D₀ * 2 ^ L`. -/
lemma three_pow_le_of_discrepancy {S A D₀ c L : ℕ}
    (hS : 1 ≤ S) (h_pow : 3 ^ A ≤ 2 ^ S)
    (h_disc : c * S ≤ L * A + D₀ * S) :
    3 ^ c ≤ 3 ^ D₀ * 2 ^ L := by
  have h_powS : (3 ^ c) ^ S ≤ (3 ^ D₀ * 2 ^ L) ^ S := by
    calc (3 ^ c) ^ S
        = 3 ^ (c * S) := (pow_mul 3 c S).symm
      _ ≤ 3 ^ (L * A + D₀ * S) := Nat.pow_le_pow_right (by norm_num) h_disc
      _ = 3 ^ (D₀ * S) * (3 ^ A) ^ L := by
          rw [pow_add, mul_comm L A, pow_mul, mul_comm]
      _ ≤ 3 ^ (D₀ * S) * (2 ^ S) ^ L :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_pow L)
      _ = (3 ^ D₀) ^ S * (2 ^ L) ^ S := by
          rw [pow_mul 3 D₀ S, ← pow_mul 2 S L, mul_comm S L, pow_mul 2 L S]
      _ = (3 ^ D₀ * 2 ^ L) ^ S := (mul_pow _ _ S).symm
  exact (Nat.pow_le_pow_iff_left (by omega : S ≠ 0)).mp h_powS

/-- **Chained `k`-Swap Factored Cofactor Theorem (`p 0 = 0`, `p (k - 1) ≤ W`):**
Given `k ≥ 1` disjoint non-wrapping swaps `f 0 → f 1 → ... → f k` at `p 0 < p 1 < ... < p (k - 1)`
with `p i + 1 < p (i + 1)`, `p 0 = 0`, and `p (k - 1) ≤ W < S - 1`:
1. `wordC S (f k) ≠ wordC S (f 0)` by Böhm–Sontacchi 2-adic injectivity (`p 0 = 0`);
2. Setting `a_min := onesAfter S (f 0) (p (k - 1) + 1)`, `(wordC S (f k) : ℤ) - wordC S (f 0)`
   factors as `3 ^ a_min * Core` with `1 ≤ Core.natAbs ≤ k * 3 ^ (D₀ + 1) * 2 ^ W`. -/
theorem k_nonwrapping_swaps_cofactor_bound
    {S A D₀ k W : ℕ} (hk : 1 ≤ k) (hW_lt : W + 1 < S)
    (h_pow : 3 ^ A ≤ 2 ^ S)
    (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool))
    (hA_def : A = onesTotal S (f 0))
    (h_disc : HasUpperDiscrepancy S A D₀ (f 0))
    (hp0 : p 0 = 0)
    (hp_sep : ∀ i, i + 1 < k → p i + 1 < p (i + 1))
    (hp_top : p (k - 1) ≤ W)
    (h_swaps : ∀ i < k, IsSingleAdjSwapOn S (p i) (f i) (f (i + 1))) :
    ∃ (a_min : ℕ) (Core : ℤ),
      1 ≤ Core.natAbs ∧
      Core.natAbs ≤ k * 3 ^ (D₀ + 1) * 2 ^ W ∧
      (wordC S (f k) : ℤ) - (wordC S (f 0) : ℤ) = (3 : ℤ) ^ a_min * Core := by
  have hS1 : 1 ≤ S := by omega
  have hp_mono : ∀ {i j : ℕ}, i < j → j < k → p i + 1 < p j := by
    intro i j hij hjk
    induction j with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | him
      · exact hp_sep i hjk
      · have hm_lt : m < k := lt_trans (Nat.lt_succ_self m) hjk
        have h1 := ih him hm_lt
        have h2 := hp_sep m hjk
        omega
  have h_tot_inv : ∀ i ≤ k, onesTotal S (f i) = onesTotal S (f 0) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi_lt : i < k := Nat.lt_of_succ_le hi
      exact (onesTotal_eq_of_swap (h_swaps i hi_lt)).trans (ih (le_of_lt hi_lt))
  have hf_zero_ne : f k 0 ≠ f 0 0 := by
    have hsw0 := h_swaps 0 (by omega)
    have hf1_0 : f 1 0 ≠ f 0 0 := by
      rcases hsw0.2.2 with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩ <;> simp [hp0] at h1 h3 <;> simp [h1, h3]
    have h_later_0 : ∀ j ≤ k, 1 ≤ j → f j 0 = f 1 0 := by
      intro j hj1 hjk
      induction j with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hjk with h1 | hm_gt1
        · have hm0 : m = 0 := by omega
          subst hm0
          rfl
        · have hm_lt : m < k := Nat.lt_of_succ_le hj1
          have hp_gt0 : 1 < p m := by
            have := hp_mono (by omega : 0 < m) hm_lt
            omega
          rw [(h_swaps m hm_lt).2.1 0 (by omega) (by omega) (by omega),
              ih (le_of_lt hm_lt) (by omega)]
    rw [h_later_0 k le_rfl hk]
    exact hf1_0
  have h_wordC_ne : wordC S (f k) ≠ wordC S (f 0) :=
    (wordC_ne_of_ne (h_tot_inv k le_rfl).symm ⟨0, by omega, hf_zero_ne.symm⟩).symm
  have h_oa_inv : ∀ i < k, onesAfter S (f i) (p i + 1) = onesAfter S (f 0) (p i + 1) := by
    intro i hi
    have h_chain : ∀ j ≤ i, onesAfter S (f j) (p i + 1) = onesAfter S (f 0) (p i + 1) := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have hj_lt_i : j < i := Nat.lt_of_succ_le hj
        have h_pj_lt : p j + 1 < p i + 1 := by
          have := hp_mono hj_lt_i hi
          omega
        have hp_i1_lt : p i + 1 < S := (h_swaps i hi).1
        rw [onesAfter_eq_outside_swap (h_swaps j (lt_trans hj_lt_i hi)) hp_i1_lt (by omega)]
        exact ih (le_of_lt hj_lt_i)
    exact h_chain i le_rfl
  set a_min := onesAfter S (f 0) (p (k - 1) + 1)
  have h_oa_ge_and_gap : ∀ i < k,
      a_min ≤ onesAfter S (f 0) (p i + 1) ∧
      3 ^ (onesAfter S (f 0) (p i + 1) - a_min) * 2 ^ (p i) ≤ 3 ^ (D₀ + 1) * 2 ^ W := by
    intro i hi
    rcases eq_or_lt_of_le (by omega : i ≤ k - 1) with rfl | hi_lt_top
    · refine ⟨le_rfl, ?_⟩
      rw [Nat.sub_self, pow_zero, one_mul]
      calc 2 ^ p (k - 1)
          ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hp_top
        _ = 1 * 2 ^ W := (one_mul _).symm
        _ ≤ 3 ^ (D₀ + 1) * 2 ^ W :=
            Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
    · have hp_ord : p i + 1 < p (k - 1) + 1 := by
        have := hp_mono hi_lt_top (by omega : k - 1 < k)
        omega
      have hp_top_S : p (k - 1) + 1 < S := by omega
      have h_sp := onesAfter_split hp_top_S (f 0) (p i + 1) hp_ord
      have ha_le : a_min ≤ onesAfter S (f 0) (p i + 1) := by
        dsimp [a_min]
        omega
      refine ⟨ha_le, ?_⟩
      set c_in := ((Finset.Ioo (p i + 1) (p (k - 1) + 1)).filter (fun x => f 0 x = true)).card
      have h_sub_le : onesAfter S (f 0) (p i + 1) - a_min ≤ c_in + 1 := by
        change onesAfter S (f 0) (p i + 1) =
          c_in + (if f 0 (p (k - 1) + 1) then 1 else 0) + a_min at h_sp
        split_ifs at h_sp <;> omega
      have h_disc_i := h_disc (p i + 1) (p (k - 1) + 1) hp_ord (le_of_lt hp_top_S)
      rw [show (p (k - 1) + 1) - (p i + 1) = p (k - 1) - p i by omega] at h_disc_i
      have h_3c := three_pow_le_of_discrepancy hS1 h_pow h_disc_i
      have hp_le_top : p i ≤ p (k - 1) := by omega
      calc 3 ^ (onesAfter S (f 0) (p i + 1) - a_min) * 2 ^ (p i)
          ≤ 3 ^ (c_in + 1) * 2 ^ (p i) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h_sub_le)
        _ = 3 * (3 ^ c_in * 2 ^ (p i)) := by rw [pow_succ]; ring
        _ ≤ 3 * ((3 ^ D₀ * 2 ^ (p (k - 1) - p i)) * 2 ^ (p i)) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ h_3c)
        _ = 3 ^ (D₀ + 1) * 2 ^ (p (k - 1)) := by
            rw [pow_succ, mul_assoc, ← pow_add, Nat.sub_add_cancel hp_le_top]
            ring
        _ ≤ 3 ^ (D₀ + 1) * 2 ^ W :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hp_top)
  choose eps heps_sign heps_eq using fun (i : Fin k) => single_swap_wordC_diff (h_swaps i.val i.isLt)
  set Core : ℤ :=
    ∑ i : Fin k, eps i * (3 : ℤ) ^ (onesAfter S (f 0) (p i.val + 1) - a_min) * (2 : ℤ) ^ (p i.val)
  have h_tele : (wordC S (f k) : ℤ) - (wordC S (f 0) : ℤ) = (3 : ℤ) ^ a_min * Core := by
    have h_range_tele : ∀ m ≤ k,
        (wordC S (f m) : ℤ) - (wordC S (f 0) : ℤ) =
        ∑ i ∈ Finset.range m, ((wordC S (f (i + 1)) : ℤ) - (wordC S (f i) : ℤ)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih (le_of_lt (Nat.lt_of_succ_le hm))]
        ring
    rw [h_range_tele k le_rfl, ← Fin.sum_univ_eq_sum_range]
    dsimp only [Core]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [heps_eq i, h_oa_inv i.val i.isLt]
    obtain ⟨ha_le, _⟩ := h_oa_ge_and_gap i.val i.isLt
    have h_pow_split : (3 : ℤ) ^ onesAfter S (f 0) (p i.val + 1) =
        (3 : ℤ) ^ a_min * (3 : ℤ) ^ (onesAfter S (f 0) (p i.val + 1) - a_min) := by
      rw [← pow_add, Nat.add_sub_cancel' ha_le]
    rw [h_pow_split]
    ring
  refine ⟨a_min, Core, ?_, ?_, h_tele⟩
  · apply Nat.pos_of_ne_zero
    intro h0
    have hCore0 : Core = 0 := Int.natAbs_eq_zero.mp h0
    rw [hCore0, mul_zero] at h_tele
    have h_eq_z : (wordC S (f k) : ℤ) = (wordC S (f 0) : ℤ) := sub_eq_zero.mp h_tele
    exact h_wordC_ne (by exact_mod_cast h_eq_z)
  · have h_abs_sum : Core.natAbs ≤
        ∑ i : Fin k, (eps i * (3 : ℤ) ^ (onesAfter S (f 0) (p i.val + 1) - a_min) * (2 : ℤ) ^ (p i.val)).natAbs := by
      dsimp [Core]
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
    have h_term_le : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (eps i * (3 : ℤ) ^ (onesAfter S (f 0) (p i.val + 1) - a_min) * (2 : ℤ) ^ (p i.val)).natAbs ≤
        3 ^ (D₀ + 1) * 2 ^ W := by
      intro i _
      have he_abs : (eps i).natAbs = 1 := by
        rcases heps_sign i with h | h <;> simp [h]
      simp only [Int.natAbs_mul, he_abs, one_mul, Int.natAbs_pow,
        show (3 : ℤ).natAbs = 3 by rfl, show (2 : ℤ).natAbs = 2 by rfl]
      exact (h_oa_ge_and_gap i.val i.isLt).2
    calc Core.natAbs
        ≤ ∑ i : Fin k, (eps i * (3 : ℤ) ^ (onesAfter S (f 0) (p i.val + 1) - a_min) * (2 : ℤ) ^ (p i.val)).natAbs := h_abs_sum
      _ ≤ (Finset.univ : Finset (Fin k)).card • (3 ^ (D₀ + 1) * 2 ^ W) :=
          Finset.sum_le_card_nsmul _ _ _ h_term_le
      _ = k * 3 ^ (D₀ + 1) * 2 ^ W := by simp [mul_assoc]

/-!
## 3. Master Quasi-Balanced `k`-Swap Cycle Obstructions
-/

/-- **Master Quasi-Balanced `k`-Swap Cycle Obstruction:**
Given any valid cycle (`h_eq_u`, `h_eq_v`) admitting `k ≥ 1` disjoint non-wrapping swaps inside window
`W < S - 1` under upper discrepancy `D₀`, an exponential gap `k * 3^(D₀ + 1) * 2^W < 2^S - 3^A`
yields `False`. -/
theorem no_quasi_balanced_k_swap_cycle
    {S A D₀ k W : ℕ} (hk : 1 ≤ k) (hW_lt : W + 1 < S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool))
    (hA_def : A = onesTotal S (f 0))
    (h_disc : HasUpperDiscrepancy S A D₀ (f 0))
    (hp0 : p 0 = 0)
    (hp_sep : ∀ i, i + 1 < k → p i + 1 < p (i + 1))
    (hp_top : p (k - 1) ≤ W)
    (h_swaps : ∀ i < k, IsSingleAdjSwapOn S (p i) (f i) (f (i + 1)))
    (xu xv : ℕ)
    (h_eq_u : (2 ^ S - 3 ^ A) * xu = wordC S (f 0))
    (h_eq_v : (2 ^ S - 3 ^ A) * xv = wordC S (f k))
    (h_rhin_gap : k * 3 ^ (D₀ + 1) * 2 ^ W < 2 ^ S - 3 ^ A) :
    False := by
  obtain ⟨a_min, Core, hCore_pos, hCore_le, h_diff_C⟩ :=
    k_nonwrapping_swaps_cofactor_bound hk hW_lt (le_of_lt h_lt) p f hA_def
      h_disc hp0 hp_sep hp_top h_swaps
  set D := 2 ^ S - 3 ^ A
  have h_diff_D : (D : ℤ) * ((xv : ℤ) - (xu : ℤ)) = (3 : ℤ) ^ a_min * Core := by
    have hu_z : (D : ℤ) * (xu : ℤ) = (wordC S (f 0) : ℤ) := by exact_mod_cast h_eq_u
    have hv_z : (D : ℤ) * (xv : ℤ) = (wordC S (f k) : ℤ) := by exact_mod_cast h_eq_v
    calc (D : ℤ) * ((xv : ℤ) - (xu : ℤ))
        = (D : ℤ) * (xv : ℤ) - (D : ℤ) * (xu : ℤ) := by ring
      _ = (wordC S (f k) : ℤ) - (wordC S (f 0) : ℤ) := by rw [hv_z, hu_z]
      _ = (3 : ℤ) ^ a_min * Core := h_diff_C
  have h_abs := congrArg Int.natAbs h_diff_D
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h_abs
  have h_cop : Nat.Coprime D (3 ^ a_min * 2 ^ 0) :=
    coprime_diff_smooth (by omega) hA h_lt a_min 0
  simp only [pow_zero, mul_one] at h_cop
  have h_dvd_core : D ∣ Core.natAbs :=
    h_cop.dvd_of_dvd_mul_left ⟨((xv : ℤ) - (xu : ℤ)).natAbs, h_abs.symm⟩
  have hD_le : D ≤ k * 3 ^ (D₀ + 1) * 2 ^ W :=
    le_trans (Nat.le_of_dvd hCore_pos h_dvd_core) hCore_le
  omega

/-- **Unconditional `ScaledRhinForm23` Closure for Quasi-Balanced `k`-Swap Cycles:**
Discharges `k * 3^(D₀ + 1) * 2^W < 2^S - 3^A` automatically from `24727 ≤ S` and
`W + (86 * bitLen S + 2 * D₀ + 395) ≤ S` via `CollatzAnalytic.scaledRhinForm23_main`. -/
theorem no_quasi_balanced_k_swap_cycle_unconditional
    {S A D₀ k W : ℕ} (hS : 24727 ≤ S)
    (hk : 1 ≤ k) (hW_lt : W + 1 < S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool))
    (hA_def : A = onesTotal S (f 0))
    (h_disc : HasUpperDiscrepancy S A D₀ (f 0))
    (hp0 : p 0 = 0)
    (hp_sep : ∀ i, i + 1 < k → p i + 1 < p (i + 1))
    (hp_top : p (k - 1) ≤ W)
    (h_swaps : ∀ i < k, IsSingleAdjSwapOn S (p i) (f i) (f (i + 1)))
    (xu xv : ℕ)
    (h_eq_u : (2 ^ S - 3 ^ A) * xu = wordC S (f 0))
    (h_eq_v : (2 ^ S - 3 ^ A) * xv = wordC S (f k))
    (hW_gap : W + (86 * CollatzLean.bitLen S + 2 * D₀ + 395) ≤ S) :
    False := by
  have hp_lin : ∀ i < k, 2 * i ≤ p i := by
    intro i hi
    induction i with
    | zero => omega
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_lt hi
      have h1 := ih hm_lt
      have h2 := hp_sep m hi
      omega
  have hk_lt_S : k < S := by
    have := hp_lin (k - 1) (by omega)
    omega
  have hS_lt : S < 2 ^ CollatzLean.bitLen S := CollatzLean.lt_two_pow_bitLen S
  have hk_lt : k < 2 ^ CollatzLean.bitLen S := Nat.lt_trans hk_lt_S hS_lt
  have h3_D0 : 3 ^ (D₀ + 1) ≤ 2 ^ (2 * D₀ + 2) := by
    calc 3 ^ (D₀ + 1) ≤ 4 ^ (D₀ + 1) := Nat.pow_le_pow_left (by norm_num) (D₀ + 1)
      _ = (2 ^ 2) ^ (D₀ + 1) := by norm_num
      _ = 2 ^ (2 * (D₀ + 1)) := (pow_mul 2 2 (D₀ + 1)).symm
      _ = 2 ^ (2 * D₀ + 2) := rfl
  have h_prod_lt : k * 3 ^ (D₀ + 1) * 2 ^ W < 2 ^ (W + CollatzLean.bitLen S + 2 * D₀ + 2) := by
    calc k * 3 ^ (D₀ + 1) * 2 ^ W
        ≤ k * (2 ^ (2 * D₀ + 2) * 2 ^ W) := by
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul_left k (Nat.mul_le_mul_right _ h3_D0)
      _ < 2 ^ CollatzLean.bitLen S * (2 ^ (2 * D₀ + 2) * 2 ^ W) :=
            Nat.mul_lt_mul_of_pos_right hk_lt (by positivity)
      _ = 2 ^ (W + CollatzLean.bitLen S + 2 * D₀ + 2) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
  have h_rhin_gap : k * 3 ^ (D₀ + 1) * 2 ^ W < 2 ^ S - 3 ^ A := by
    rcases lt_or_ge A 11801 with hA_sm | hA_big
    · have h_le_S1 : k * 3 ^ (D₀ + 1) * 2 ^ W < 2 ^ (S - 1) :=
        lt_of_lt_of_le h_prod_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h3A_lt : 3 ^ A < 2 ^ (S - 1) := by
        calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
          _ = (2 ^ 2) ^ A := by norm_num
          _ = 2 ^ (2 * A) := (pow_mul 2 2 A).symm
          _ < 2 ^ (S - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have h2S_eq : 2 ^ S = 2 * 2 ^ (S - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    · have h_rhin := CollatzAnalytic.scaledRhinForm23_main A S hA_big h_lt
      have h_pow2_ub : 2 ^ S ≤ (2 ^ S - 3 ^ A) * (11801 ^ 28 * S ^ 85 + 1) := by
        have h_split : 2 ^ S = (2 ^ S - 3 ^ A) + 3 ^ A := by omega
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hS_pow : S ^ 85 ≤ 2 ^ (85 * CollatzLean.bitLen S) := by
        calc S ^ 85 ≤ (2 ^ CollatzLean.bitLen S) ^ 85 := Nat.pow_le_pow_left (le_of_lt hS_lt) 85
          _ = 2 ^ (CollatzLean.bitLen S * 85) := (pow_mul 2 _ 85).symm
          _ = 2 ^ (85 * CollatzLean.bitLen S) := by rw [mul_comm]
      have hK_le : (11801 : ℕ) ^ 28 ≤ 2 ^ 196 * 2 ^ 196 := by
        have h14 : (11801 : ℕ) ^ 14 ≤ 2 ^ 196 := by
          calc (11801 : ℕ) ^ 14 ≤ (2 ^ 14) ^ 14 := Nat.pow_le_pow_left (by decide) 14
            _ = 2 ^ (14 * 14) := (pow_mul 2 14 14).symm
            _ = 2 ^ 196 := by norm_num
        calc (11801 : ℕ) ^ 28 = 11801 ^ 14 * 11801 ^ 14 := by rw [← pow_add]
          _ ≤ 2 ^ 196 * 2 ^ 196 := Nat.mul_le_mul h14 h14
      have hKS1 : 11801 ^ 28 * S ^ 85 + 1 ≤ 2 ^ (85 * CollatzLean.bitLen S + 393) := by
        have hKS : 11801 ^ 28 * S ^ 85 ≤ 2 ^ (85 * CollatzLean.bitLen S + 392) := by
          calc 11801 ^ 28 * S ^ 85
              ≤ (2 ^ 196 * 2 ^ 196) * 2 ^ (85 * CollatzLean.bitLen S) :=
                Nat.mul_le_mul hK_le hS_pow
            _ = 2 ^ (196 + 196 + 85 * CollatzLean.bitLen S) := by
                rw [← pow_add, ← pow_add, add_assoc]
            _ = 2 ^ (85 * CollatzLean.bitLen S + 392) :=
                congrArg (2 ^ ·) (by ring)
        have h1 : 1 ≤ 2 ^ (85 * CollatzLean.bitLen S + 392) := Nat.one_le_pow _ _ (by norm_num)
        calc 11801 ^ 28 * S ^ 85 + 1
            ≤ 2 ^ (85 * CollatzLean.bitLen S + 392) + 2 ^ (85 * CollatzLean.bitLen S + 392) :=
              Nat.add_le_add hKS h1
          _ = 2 ^ (85 * CollatzLean.bitLen S + 392) * 2 := (Nat.mul_two _).symm
          _ = 2 ^ (85 * CollatzLean.bitLen S + 393) := (pow_succ 2 _).symm
      have h_mul_lt : k * 3 ^ (D₀ + 1) * 2 ^ W * (11801 ^ 28 * S ^ 85 + 1) <
          (2 ^ S - 3 ^ A) * (11801 ^ 28 * S ^ 85 + 1) := by
        calc k * 3 ^ (D₀ + 1) * 2 ^ W * (11801 ^ 28 * S ^ 85 + 1)
            ≤ k * 3 ^ (D₀ + 1) * 2 ^ W * 2 ^ (85 * CollatzLean.bitLen S + 393) :=
              Nat.mul_le_mul_left _ hKS1
          _ < 2 ^ (W + CollatzLean.bitLen S + 2 * D₀ + 2) * 2 ^ (85 * CollatzLean.bitLen S + 393) :=
              Nat.mul_lt_mul_of_pos_right h_prod_lt (by positivity)
          _ = 2 ^ (W + (86 * CollatzLean.bitLen S + 2 * D₀ + 395)) := by
              rw [← pow_add]
              exact congrArg (2 ^ ·) (by ring)
          _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hW_gap
          _ ≤ (2 ^ S - 3 ^ A) * (11801 ^ 28 * S ^ 85 + 1) := h_pow2_ub
      exact Nat.lt_of_mul_lt_mul_right h_mul_lt
  exact no_quasi_balanced_k_swap_cycle hk hW_lt hA h_lt p f hA_def h_disc hp0 hp_sep hp_top
    h_swaps xu xv h_eq_u h_eq_v h_rhin_gap

end CollatzAnalytic.QuasiBalancedKSwap
