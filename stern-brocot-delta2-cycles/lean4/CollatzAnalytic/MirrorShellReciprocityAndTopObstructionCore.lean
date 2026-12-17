/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LinearHorizonSubShellExtinctionCore
import CollatzAnalytic.PuncturedShellLagariasUnificationCore

/-!
# Mirror-Shell `2`-Adic Reciprocity, `3`-Adic Band Localisation, & Top-Shell Obstruction (`#568`)

Pairs the `2`-adic negation duality between `3x + 1` and `3x - 1` with the sub-shell
partition `[0, 2^(21*B))` of `#566`:

1. **Zero-Wrap `3x - 1` & Complementary `2`-Adic Reflection Reciprocity:**
   Every `1 ≤ x₀ < 2^L` satisfies `iterMinusShortcut L x₀ < 3^m`, and any complementary pair
   `x₀ + z₀ = 2^L` (`1 ≤ x₀`, `1 ≤ z₀`) has identical `L`-step parity words and satisfies
   `iterShortcut L z₀ + iterMinusShortcut L x₀ = 3^m`.
2. **Exact Mirror-Shell Cardinality Bijection Across All `2^(20*B)` Shells:**
   For every `B ≥ 1` and mirror pair `kplus + kminus + 1 = 2^(20*B)`,
   `ballotWitnessFinset (kplus * 2^B) ((kplus + 1) * 2^B) (21 * B)` has exact equal cardinality to
   `minusBallotWitnessFinset (kminus * 2^B) ((kminus + 1) * 2^B) (21 * B)`.
3. **Sub-Shell Carry Bound & Order-Preserving `3`-Adic Band Localisation (`B ≥ 6`):**
   Every strict-ballot word of length `21 * B` satisfies `wordC (21 * B) w < 2^B * 3^m`, forcing
   every survivor in translated shell `k` to map into the width-`2` `3`-adic band
   `k * 3^m < 2^(20*B) * iterShortcut (21 * B) x₀ < (k + 2) * 3^m`.
4. **Permanent Top-Shell Obstruction & `3x - 1` Second-From-Top-Shell Reduction:**
   The top translated shell `ktop = 2^(20*B) - 1` is permanently nonempty (`B ≥ 3` via
   `2^(21*B) - 5`; `card ≥ 2` for `B ≥ 5` via `2^(21*B) - 5` and `2^(21*B) - 17`), while
   emptiness of the second-from-top shell `2^(20*B) - 2` (`B ≥ 5`) closes the full `3x - 1`
   conjecture via `#565`.
-/

namespace CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore

open scoped Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CarryActiveDensityBallotBridge
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.PuncturedShellLagariasUnificationCore

/-! ## 1. Zero-Wrap `3x - 1` Bound & Complementary `2`-Adic Reflection Reciprocity -/

/-- Zero-wrap `3x - 1` upper bound: every `1 ≤ x₀ < 2^L` satisfies `iterMinusShortcut L x₀ < 3^m`. -/
theorem iterMinusShortcut_lt_three_pow_onesTotal {L x₀ : ℕ} (hx1 : 1 ≤ x₀) (hx : x₀ < 2 ^ L) :
    iterMinusShortcut L x₀ < 3 ^ onesTotal L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) := by
  have htel := iterMinusShortcut_wordC_eq hx1 L
  have hmul : 2 ^ L * iterMinusShortcut L x₀ < 2 ^ L * 3 ^ onesTotal L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) := by
    have h1 : 3 ^ onesTotal L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) * x₀ <
        3 ^ onesTotal L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) * 2 ^ L :=
      Nat.mul_lt_mul_of_pos_left hx (by positivity)
    calc
      2 ^ L * iterMinusShortcut L x₀ ≤
          2 ^ L * iterMinusShortcut L x₀ + wordC L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) :=
        Nat.le_add_right _ _
      _ = 3 ^ onesTotal L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) * x₀ := htel
      _ < 3 ^ onesTotal L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) * 2 ^ L := h1
      _ = 2 ^ L * 3 ^ onesTotal L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma complementary_two_adic_step_invariant {L x₀ z₀ : ℕ} (hx : 1 ≤ x₀)
    (hsum0 : x₀ + z₀ = 2 ^ L) :
    ∀ k : ℕ, k ≤ L →
      (∀ j < k, (iterShortcut j z₀ % 2 == 1) = (iterMinusShortcut j x₀ % 2 == 1)) ∧
        iterShortcut k z₀ + iterMinusShortcut k x₀ =
          2 ^ (L - k) * 3 ^ onesTotal k (fun j => (iterMinusShortcut j x₀ % 2 == 1)) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
    simpa [iterShortcut, iterMinusShortcut, onesTotal] using (by omega : z₀ + x₀ = 2 ^ L)
  | succ k ih =>
    have hk_lt : k < L := hk
    obtain ⟨hpar, hsum⟩ := ih (Nat.le_of_succ_le hk)
    set u := iterShortcut k z₀
    set v := iterMinusShortcut k x₀
    set w : ℕ → Bool := fun j => (iterMinusShortcut j x₀ % 2 == 1)
    set m := onesTotal k w
    have hv1 : 1 ≤ v := iterMinusShortcut_pos hx k
    have hL_sub : L - k = (L - (k + 1)) + 1 := by omega
    have h2_pow : 2 ^ (L - k) = 2 * 2 ^ (L - (k + 1)) := by rw [hL_sub, pow_succ']
    have hpar_mod : u % 2 = v % 2 := by
      have h2_dvd : 2 ∣ u + v := by
        rw [hsum, h2_pow]
        exact ⟨2 ^ (L - (k + 1)) * 3 ^ m, by ring⟩
      omega
    have hstep_par : (u % 2 == 1) = (v % 2 == 1) := by simp [hpar_mod]
    have hpar_all : ∀ j < k + 1, (iterShortcut j z₀ % 2 == 1) = w j := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hpar j hlt
      · exact hstep_par
    refine ⟨hpar_all, ?_⟩
    rw [iterShortcut_succ_right, iterMinusShortcut_succ_right, onesTotal_succ]
    by_cases hv_odd : v % 2 = 1
    · have hu_odd : u % 2 = 1 := by omega
      have hnot_u : u % 2 ≠ 0 := by omega
      have hwt : w k = true := by simp [w, v, hv_odd]
      have hsu : 2 * shortcutStep u = 3 * u + 1 := by
        unfold shortcutStep
        simp only [hnot_u, ↓reduceIte]
        omega
      have hsv : 2 * shortcutMinusStep v + 1 = 3 * v := by
        unfold shortcutMinusStep
        simp only [hv_odd, ↓reduceIte]
        omega
      simp only [hwt, ↓reduceIte]
      have hmul2 :
          2 * (shortcutStep u + shortcutMinusStep v) = 2 * (2 ^ (L - (k + 1)) * 3 ^ (m + 1)) := by
        calc
          2 * (shortcutStep u + shortcutMinusStep v) = 3 * (u + v) := by omega
          _ = 3 * (2 ^ (L - k) * 3 ^ m) := by rw [hsum]
          _ = 2 * (2 ^ (L - (k + 1)) * 3 ^ (m + 1)) := by
            rw [h2_pow, pow_succ]
            ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul2
    · have hv_ev : v % 2 = 0 := by omega
      have hu_ev : u % 2 = 0 := by omega
      have hwf : w k = false := by simp [w, v, hv_ev]
      have hnot_v : ¬ v % 2 = 1 := by omega
      have hsu : 2 * shortcutStep u = u := by
        unfold shortcutStep
        simp only [hu_ev, ↓reduceIte]
        omega
      have hsv : 2 * shortcutMinusStep v = v := by
        unfold shortcutMinusStep
        simp only [hnot_v, ↓reduceIte]
        omega
      simp only [hwf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hmul2 :
          2 * (shortcutStep u + shortcutMinusStep v) = 2 * (2 ^ (L - (k + 1)) * 3 ^ m) := by
        calc
          2 * (shortcutStep u + shortcutMinusStep v) = u + v := by omega
          _ = 2 ^ (L - k) * 3 ^ m := hsum
          _ = 2 * (2 ^ (L - (k + 1)) * 3 ^ m) := by rw [h2_pow]; ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul2

/-- Complementary `2`-adic reflection reciprocity across any `x₀ + z₀ = 2^L` (`1 ≤ x₀`, `1 ≤ z₀`):
`3x + 1` on `z₀` and `3x - 1` on `x₀` share exact `L`-step parity words and sum to `3^m`. -/
theorem complementary_two_adic_reciprocity :
    ∀ L x₀ z₀ : ℕ, 1 ≤ x₀ → 1 ≤ z₀ → x₀ + z₀ = 2 ^ L →
      (∀ k : ℕ, k < L → (iterShortcut k z₀ % 2 == 1) = (iterMinusShortcut k x₀ % 2 == 1)) ∧
        iterShortcut L z₀ + iterMinusShortcut L x₀ =
          3 ^ onesTotal L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) := by
  intro L x₀ z₀ hx _hz hsum
  obtain ⟨hpar, hend⟩ := complementary_two_adic_step_invariant hx hsum L le_rfl
  refine ⟨hpar, ?_⟩
  simpa using hend

/-! ## 2. Exact `3x - 1` Witness Bijection & Mirror-Shell Cardinality Equality -/

/-- `3x - 1` analogue of `IsBallotCongruenceWitness`: `1 ≤ x₀` admitting a strict ballot word `w`
and positive `y` with `2^L * y + wordC L w = 3^(onesTotal L w) * x₀`. -/
def IsMinusBallotCongruenceWitness (L x₀ : ℕ) : Prop :=
  1 ≤ x₀ ∧ ∃ w : ℕ → Bool, IsStrictBallotWord L w ∧
    ∃ y : ℕ, 1 ≤ y ∧ 2 ^ L * y + wordC L w = 3 ^ onesTotal L w * x₀

/-- Finset of `IsMinusBallotCongruenceWitness L` elements inside `[a, b)`. -/
noncomputable def minusBallotWitnessFinset (a b L : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter (fun x₀ => IsMinusBallotCongruenceWitness L x₀)

private lemma eq_three_pow_mul_of_minus_implies_parity_eq (x₀ : ℕ) :
    ∀ (L : ℕ) (w : ℕ → Bool) (y : ℕ),
      2 ^ L * y + wordC L w = 3 ^ onesTotal L w * x₀ →
        (∀ k < L, w k = (iterMinusShortcut k x₀ % 2 == 1)) ∧ y = iterMinusShortcut L x₀ := by
  intro L
  induction L with
  | zero =>
    intro w y heq
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
    simpa [iterMinusShortcut, wordC, onesTotal] using heq
  | succ L ih =>
    intro w y heq
    rw [onesTotal_succ, wordC_succ] at heq
    cases hwL : w L
    · simp only [hwL, Bool.false_eq_true, ↓reduceIte, add_zero] at heq
      have heq' : 2 ^ L * (2 * y) + wordC L w = 3 ^ onesTotal L w * x₀ := by
        calc
          2 ^ L * (2 * y) + wordC L w = 2 ^ (L + 1) * y + wordC L w := by
            rw [pow_succ]; ring
          _ = 3 ^ onesTotal L w * x₀ := heq
      obtain ⟨hpar, hy_eq⟩ := ih w (2 * y) heq'
      have hL_ev : iterMinusShortcut L x₀ % 2 = 0 := by omega
      refine ⟨fun k hk => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hpar k hlt
        · simp [hwL, hL_ev]
      · rw [iterMinusShortcut_succ_right]
        unfold shortcutMinusStep
        simp [hL_ev]
        omega
    · simp only [hwL, ↓reduceIte] at heq
      have hrew : 3 * wordC L w + 2 ^ L * (2 * y + 1) = 3 * (3 ^ onesTotal L w * x₀) := by
        calc
          3 * wordC L w + 2 ^ L * (2 * y + 1) = 2 ^ (L + 1) * y + (3 * wordC L w + 2 ^ L) := by
            rw [pow_succ]; ring
          _ = 3 ^ (onesTotal L w + 1) * x₀ := heq
          _ = 3 * (3 ^ onesTotal L w * x₀) := by rw [pow_succ]; ring
      have h3_dvd : 3 ∣ 2 ^ L * (2 * y + 1) := by
        refine ⟨3 ^ onesTotal L w * x₀ - wordC L w, ?_⟩
        omega
      have hcop : Nat.Coprime 3 (2 ^ L) := Nat.Coprime.pow_right L (by decide : Nat.Coprime 3 2)
      obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left h3_dvd
      have hmul3 : 3 * (2 ^ L * q + wordC L w) = 3 * (3 ^ onesTotal L w * x₀) := by
        calc
          3 * (2 ^ L * q + wordC L w) = 3 * wordC L w + 2 ^ L * (3 * q) := by ring
          _ = 3 * wordC L w + 2 ^ L * (2 * y + 1) := by rw [hq]
          _ = 3 * (3 ^ onesTotal L w * x₀) := hrew
      have hprev : 2 ^ L * q + wordC L w = 3 ^ onesTotal L w * x₀ :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul3
      obtain ⟨hpar, hq_eq⟩ := ih w q hprev
      have h3q : 3 * iterMinusShortcut L x₀ = 2 * y + 1 := by omega
      have hL_odd : iterMinusShortcut L x₀ % 2 = 1 := by omega
      refine ⟨fun k hk => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hpar k hlt
        · simp [hwL, hL_odd]
      · rw [iterMinusShortcut_succ_right]
        unfold shortcutMinusStep
        simp only [hL_odd, ↓reduceIte]
        omega

/-- Exact equivalence between `IsMinusBallotCongruenceWitness L x₀` and `1 ≤ x₀ ∧ IsStrictBallotWord`. -/
theorem isMinusBallotCongruenceWitness_iff_isStrictBallotWord (L x₀ : ℕ) :
    IsMinusBallotCongruenceWitness L x₀ ↔
      1 ≤ x₀ ∧ IsStrictBallotWord L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) := by
  constructor
  · rintro ⟨hx1, w, hw, y, _hy1, heq⟩
    obtain ⟨hpar, _⟩ := eq_three_pow_mul_of_minus_implies_parity_eq x₀ L w y heq
    exact ⟨hx1, isStrictBallotWord_congr hpar hw⟩
  · rintro ⟨hx1, hstrict⟩
    refine ⟨hx1, fun k => (iterMinusShortcut k x₀ % 2 == 1), hstrict,
      iterMinusShortcut L x₀, iterMinusShortcut_pos hx1 L, iterMinusShortcut_wordC_eq hx1 L⟩

/-- `LinearHorizonMinusBallotDisjoint` holds iff every `[2^B, 2^(B+1))` witness finset is empty. -/
theorem linearHorizonMinusBallotDisjoint_iff_minusBallotWitnessFinset_empty
    (L_fn : ℕ → ℕ) (B₀ : ℕ) :
    LinearHorizonMinusBallotDisjoint L_fn B₀ ↔
      ∀ B : ℕ, B₀ ≤ B → minusBallotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (L_fn B) = ∅ := by
  constructor
  · intro hdisj B hB
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x₀ hx₀
    rw [minusBallotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hx₀
    rcases hx₀ with ⟨⟨hxlo, hxhi⟩, _, w, hstrict, y, hy1, heq⟩
    exact hdisj B hB x₀ hxlo hxhi w hstrict ⟨y, hy1, heq⟩
  · intro hempty B hB x₀ hxlo hxhi w hstrict ⟨y, hy1, heq⟩
    have hx1 : 1 ≤ x₀ := le_trans (Nat.one_le_pow B 2 (by decide)) hxlo
    have hnot : x₀ ∉ minusBallotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (L_fn B) := by
      rw [hempty B hB]
      simp
    apply hnot
    rw [minusBallotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hxlo, hxhi⟩, hx1, w, hstrict, y, hy1, heq⟩

private lemma isStrictBallotWord_odd_of_pos {L : ℕ} (hL : 1 ≤ L) {w : ℕ → Bool}
    (hw : IsStrictBallotWord L w) : w 0 = true := by
  have h1 := hw 1 le_rfl hL
  have hones : onesTotal 1 w = if w 0 then 1 else 0 := by
    simpa [onesTotal] using onesTotal_succ 0 w
  cases hw0 : w 0
  · simp [hw0] at hones
    rw [hones] at h1
    omega
  · rfl

/-- Exact mirror-shell cardinality bijection across all `2 ^ (20 * B)` translated shells:
if `kplus + kminus + 1 = 2 ^ (20 * B)`, then the `3x + 1` witness count in shell `kplus` equals
the `3x - 1` witness count in shell `kminus`. -/
theorem mirror_translated_shell_card_eq :
    ∀ B kplus kminus : ℕ, 1 ≤ B → kplus + kminus + 1 = 2 ^ (20 * B) →
      (ballotWitnessFinset (kplus * 2 ^ B) ((kplus + 1) * 2 ^ B) (21 * B)).card =
        (minusBallotWitnessFinset (kminus * 2 ^ B) ((kminus + 1) * 2 ^ B) (21 * B)).card := by
  intro B kplus kminus hB hmirror
  have h21 : 1 ≤ 21 * B := by omega
  have hpow21 : 2 ^ (20 * B) * 2 ^ B = 2 ^ (21 * B) := by
    rw [← pow_add, show 20 * B + B = 21 * B by ring]
  have hsum_km : (kplus + 1) * 2 ^ B + kminus * 2 ^ B = 2 ^ (21 * B) := by
    calc
      (kplus + 1) * 2 ^ B + kminus * 2 ^ B = (kplus + kminus + 1) * 2 ^ B := by ring
      _ = 2 ^ (21 * B) := by rw [hmirror, hpow21]
  have hsum_kp : kplus * 2 ^ B + (kminus + 1) * 2 ^ B = 2 ^ (21 * B) := by
    calc
      kplus * 2 ^ B + (kminus + 1) * 2 ^ B = (kplus + kminus + 1) * 2 ^ B := by ring
      _ = 2 ^ (21 * B) := by rw [hmirror, hpow21]
  have h2B_even : 2 ∣ 2 ^ B := dvd_pow_self 2 (by omega)
  refine Finset.card_bij (fun z _ => 2 ^ (21 * B) - z) ?_ ?_ ?_
  · intro z hz
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hz
    rcases hz with ⟨⟨hzlo, hzhi⟩, hzwit⟩
    have hstrict_z := (isBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) z).mp hzwit
    have hz_odd : z % 2 = 1 := by
      have hw0 := isStrictBallotWord_odd_of_pos h21 hstrict_z
      simpa [iterShortcut] using hw0
    have hz_strict_lo : kplus * 2 ^ B < z := by
      rcases eq_or_lt_of_le hzlo with rfl | hlt
      · have h2dvd : 2 ∣ kplus * 2 ^ B := dvd_mul_of_dvd_right h2B_even kplus
        omega
      · exact hlt
    have hx_pos : 1 ≤ 2 ^ (21 * B) - z := by omega
    have hrec := complementary_two_adic_reciprocity (21 * B) (2 ^ (21 * B) - z) z
      hx_pos (by omega) (by omega)
    have hstrict_x :
        IsStrictBallotWord (21 * B) (fun k => (iterMinusShortcut k (2 ^ (21 * B) - z) % 2 == 1)) :=
      isStrictBallotWord_congr (fun k hk => hrec.1 k hk) hstrict_z
    rw [minusBallotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact (isMinusBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) (2 ^ (21 * B) - z)).mpr
      ⟨hx_pos, hstrict_x⟩
  · intro z₁ hz1 z₂ hz2 heq
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hz1 hz2
    omega
  · intro x hx
    rw [minusBallotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hx
    rcases hx with ⟨⟨hxlo, hxhi⟩, hxwit⟩
    obtain ⟨hx1, hstrict_x⟩ :=
      (isMinusBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) x).mp hxwit
    have hx_odd : x % 2 = 1 := by
      have hw0 := isStrictBallotWord_odd_of_pos h21 hstrict_x
      simpa [iterMinusShortcut] using hw0
    have hx_strict_lo : kminus * 2 ^ B < x := by
      rcases eq_or_lt_of_le hxlo with rfl | hlt
      · have h2dvd : 2 ∣ kminus * 2 ^ B := dvd_mul_of_dvd_right h2B_even kminus
        omega
      · exact hlt
    have hz_pos : 1 ≤ 2 ^ (21 * B) - x := by omega
    have hrec := complementary_two_adic_reciprocity (21 * B) x (2 ^ (21 * B) - x)
      hx1 hz_pos (by omega)
    have hstrict_z :
        IsStrictBallotWord (21 * B) (fun k => (iterShortcut k (2 ^ (21 * B) - x) % 2 == 1)) :=
      isStrictBallotWord_congr (fun k hk => (hrec.1 k hk).symm) hstrict_x
    refine ⟨2 ^ (21 * B) - x, ?_, by omega⟩
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact (isBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) (2 ^ (21 * B) - x)).mpr hstrict_z

/-! ## 3. Sub-Shell Carry Bound & Order-Preserving `3`-Adic Band Localisation (`B ≥ 6`) -/

/-- Every strict ballot word of length `21 * B` (`B ≥ 6`) obeys `wordC (21 * B) w < 2 ^ B * 3 ^ m`. -/
theorem strictBallotWord_wordC_lt_two_pow_mul_three_pow {B : ℕ} (hB : 6 ≤ B) {w : ℕ → Bool}
    (hstrict : IsStrictBallotWord (21 * B) w) :
    wordC (21 * B) w < 2 ^ B * 3 ^ onesTotal (21 * B) w := by
  have h3C := strictBallotWord_three_mul_wordC_le hstrict
  have hones : onesTotal (21 * B) w ≤ 21 * B :=
    le_trans (Finset.card_filter_le (Finset.range (21 * B)) _) (by simp)
  have h7B : 7 * B < 2 ^ B := seven_mul_lt_two_pow hB
  have h3_lt : 3 * wordC (21 * B) w < 3 * (2 ^ B * 3 ^ onesTotal (21 * B) w) := by
    calc
      3 * wordC (21 * B) w ≤ onesTotal (21 * B) w * 3 ^ onesTotal (21 * B) w := h3C
      _ ≤ (21 * B) * 3 ^ onesTotal (21 * B) w := Nat.mul_le_mul_right _ hones
      _ < (3 * 2 ^ B) * 3 ^ onesTotal (21 * B) w :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 3 * (2 ^ B * 3 ^ onesTotal (21 * B) w) := by ring
  omega

/-- Every survivor `x₀` in translated shell `k` maps without wrap-around into the width-`2`
`3`-adic band `k * 3 ^ m < 2 ^ (20 * B) * iterShortcut (21 * B) x₀ < (k + 2) * 3 ^ m`. -/
theorem translated_shell_three_adic_band_localisation :
    ∀ B k x₀ : ℕ, 6 ≤ B → k < 2 ^ (20 * B) →
      x₀ ∈ ballotWitnessFinset (k * 2 ^ B) ((k + 1) * 2 ^ B) (21 * B) →
      let m := onesTotal (21 * B) (fun j => (iterShortcut j x₀ % 2 == 1))
      k * 3 ^ m < 2 ^ (20 * B) * iterShortcut (21 * B) x₀ ∧
        2 ^ (20 * B) * iterShortcut (21 * B) x₀ < (k + 2) * 3 ^ m := by
  intro B k x₀ hB _hk hx₀
  rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hx₀
  rcases hx₀ with ⟨⟨hxlo, hxhi⟩, hzwit⟩
  set w : ℕ → Bool := fun j => (iterShortcut j x₀ % 2 == 1)
  set m := onesTotal (21 * B) w
  set y := iterShortcut (21 * B) x₀
  have hstrict : IsStrictBallotWord (21 * B) w :=
    (isBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) x₀).mp hzwit
  have h21 : 1 ≤ 21 * B := by omega
  have hx_odd : x₀ % 2 = 1 := by
    have hw0 := isStrictBallotWord_odd_of_pos h21 hstrict
    simpa [w, iterShortcut] using hw0
  have hw0 : w 0 = true := by simp [w, iterShortcut, hx_odd]
  have hC1 : 1 ≤ wordC (21 * B) w := wordC_ge_one_of_w_zero hw0 (21 * B) h21
  have hC_lt : wordC (21 * B) w < 2 ^ B * 3 ^ m :=
    strictBallotWord_wordC_lt_two_pow_mul_three_pow hB hstrict
  have htel : 2 ^ (21 * B) * y = 3 ^ m * x₀ + wordC (21 * B) w :=
    collatz_block_eq_wordC (21 * B) w (fun j => iterShortcut j x₀)
      fun j _ => by simpa [w, iterShortcut_succ_right] using isCollatzStep_shortcutStep (iterShortcut j x₀)
  have hpow21 : 2 ^ (21 * B) = 2 ^ B * 2 ^ (20 * B) := by
    rw [← pow_add, show B + 20 * B = 21 * B by ring]
  have hlo_mul : 2 ^ B * (k * 3 ^ m) < 2 ^ B * (2 ^ (20 * B) * y) := by
    calc
      2 ^ B * (k * 3 ^ m) = (k * 2 ^ B) * 3 ^ m := by ring
      _ ≤ x₀ * 3 ^ m := Nat.mul_le_mul_right _ hxlo
      _ < 3 ^ m * x₀ + wordC (21 * B) w := by rw [Nat.mul_comm]; omega
      _ = 2 ^ (21 * B) * y := htel.symm
      _ = 2 ^ B * (2 ^ (20 * B) * y) := by rw [hpow21, mul_assoc]
  have hhi_mul : 2 ^ B * (2 ^ (20 * B) * y) < 2 ^ B * ((k + 2) * 3 ^ m) := by
    have hx_lt : 3 ^ m * x₀ < 3 ^ m * ((k + 1) * 2 ^ B) :=
      Nat.mul_lt_mul_of_pos_left hxhi (by positivity)
    calc
      2 ^ B * (2 ^ (20 * B) * y) = 2 ^ (21 * B) * y := by rw [← mul_assoc, hpow21]
      _ = 3 ^ m * x₀ + wordC (21 * B) w := htel
      _ < 3 ^ m * ((k + 1) * 2 ^ B) + 2 ^ B * 3 ^ m := by omega
      _ = 2 ^ B * ((k + 2) * 3 ^ m) := by ring
  exact ⟨Nat.lt_of_mul_lt_mul_left hlo_mul, Nat.lt_of_mul_lt_mul_left hhi_mul⟩

/-! ## 4. Permanent Top-Shell Obstruction & `3x - 1` Penultimate-Shell Reduction -/

private lemma complementary_minus_seed_in_top_shell {B ktop c : ℕ}
    (hk : ktop + 1 = 2 ^ (20 * B)) (hc_lo : 1 ≤ c) (hc_hi : c < 2 ^ B)
    (hmin : ∀ t : ℕ, c ≤ iterMinusShortcut t c) (hc2 : 2 ≤ c) :
    2 ^ (21 * B) - c ∈ ballotWitnessFinset (ktop * 2 ^ B) ((ktop + 1) * 2 ^ B) (21 * B) := by
  have hpow21 : (ktop + 1) * 2 ^ B = 2 ^ (21 * B) := by
    rw [hk, ← pow_add, show 20 * B + B = 21 * B by ring]
  have h1_le_pow20 : 1 ≤ 2 ^ (20 * B) := Nat.one_le_pow (20 * B) 2 (by decide)
  have h2B_le : 2 ^ B ≤ 2 ^ (21 * B) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  set z := 2 ^ (21 * B) - c
  have hz_pos : 1 ≤ z := by omega
  have hrec := complementary_two_adic_reciprocity (21 * B) c z hc_lo hz_pos (by omega)
  have hstrict_m := forward_min_minus_isStrictBallotWord hc2 hmin (21 * B)
  have hstrict_z : IsStrictBallotWord (21 * B) (fun k => (iterShortcut k z % 2 == 1)) :=
    isStrictBallotWord_congr (fun k hk_lt => (hrec.1 k hk_lt).symm) hstrict_m
  have hz_lo : ktop * 2 ^ B ≤ z := by
    have hsplit : ktop * 2 ^ B + 2 ^ B = 2 ^ (21 * B) := by
      calc
        ktop * 2 ^ B + 2 ^ B = (ktop + 1) * 2 ^ B := by ring
        _ = 2 ^ (21 * B) := hpow21
    omega
  have hz_hi : z < (ktop + 1) * 2 ^ B := by
    rw [hpow21]
    omega
  rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨hz_lo, hz_hi⟩, ?_⟩
  exact (isBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) z).mpr hstrict_z

/-- Permanent top-shell obstruction: `ktop = 2^(20*B) - 1` always contains `2^(21*B) - 5` for
`B ≥ 3` (blocking `(emptyTranslatedShells B).card = 2^(20*B)`), and contains both `2^(21*B) - 5`
and `2^(21*B) - 17` for `B ≥ 5`. -/
theorem top_translated_shell_permanent_obstruction :
    (∀ B ktop : ℕ, 3 ≤ B → ktop + 1 = 2 ^ (20 * B) →
      ktop ∈ nonEmptyTranslatedShells B ∧ (emptyTranslatedShells B).card + 1 ≤ 2 ^ (20 * B)) ∧
    (∀ B ktop : ℕ, 5 ≤ B → ktop + 1 = 2 ^ (20 * B) →
      2 ≤ (ballotWitnessFinset (ktop * 2 ^ B) ((ktop + 1) * 2 ^ B) (21 * B)).card) := by
  refine ⟨fun B ktop hB hk => ?_, fun B ktop hB hk => ?_⟩
  · have h8_le : 8 ≤ 2 ^ B := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
    have hz5 := complementary_minus_seed_in_top_shell hk (by decide) (by omega)
      five_le_iterMinusShortcut_five (by decide)
    have hne : (ballotWitnessFinset (ktop * 2 ^ B) ((ktop + 1) * 2 ^ B) (21 * B)).Nonempty :=
      ⟨2 ^ (21 * B) - 5, hz5⟩
    have hmem : ktop ∈ nonEmptyTranslatedShells B := by
      rw [nonEmptyTranslatedShells, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hne⟩
    have hpart := emptyTranslatedShells_add_nonEmptyTranslatedShells B
    have h1 : 1 ≤ (nonEmptyTranslatedShells B).card := Finset.card_pos.mpr ⟨ktop, hmem⟩
    exact ⟨hmem, by omega⟩
  · have h32_le : 32 ≤ 2 ^ B := by
      calc 32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
    have hz5 := complementary_minus_seed_in_top_shell hk (by decide) (by omega)
      five_le_iterMinusShortcut_five (by decide)
    have hz17 := complementary_minus_seed_in_top_shell hk (by decide) (by omega)
      seventeen_le_iterMinusShortcut_seventeen (by decide)
    have hne_seeds : 2 ^ (21 * B) - 17 ≠ 2 ^ (21 * B) - 5 := by
      have hpow21 : 32 ≤ 2 ^ (21 * B) := by
        calc 32 = 2 ^ 5 := by decide
          _ ≤ 2 ^ (21 * B) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsub :
        ({2 ^ (21 * B) - 17, 2 ^ (21 * B) - 5} : Finset ℕ) ⊆
          ballotWitnessFinset (ktop * 2 ^ B) ((ktop + 1) * 2 ^ B) (21 * B) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hz17
      · exact hz5
    have hpair : ({2 ^ (21 * B) - 17, 2 ^ (21 * B) - 5} : Finset ℕ).card = 2 :=
      Finset.card_pair hne_seeds
    have hle := Finset.card_le_card hsub
    rw [hpair] at hle
    exact hle

/-- Emptiness of the second-from-top translated shell (`kpen + 2 = 2^(20*B)`, `B ≥ 5`) unconditionally
implies the full `3x - 1` convergence conjecture via `#565`. -/
theorem second_top_translated_shell_empty_implies_foil_minus_convergence
    (hpen : ∀ B kpen : ℕ, 5 ≤ B → kpen + 2 = 2 ^ (20 * B) → kpen ∈ emptyTranslatedShells B) :
    (∀ n : ℕ, 1 ≤ n → ¬ Filter.Tendsto (fun t : ℕ => iterMinusShortcut t n) Filter.atTop Filter.atTop) ∧
    (∀ S x_min : ℕ, 1 ≤ S → 32 ≤ x_min →
      iterMinusShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterMinusShortcut t x_min) → False) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∃ t : ℕ, iterMinusShortcut t n = 1 ∨ iterMinusShortcut t n = 5 ∨ iterMinusShortcut t n = 17) := by
  have hdisj5 : LinearHorizonMinusBallotDisjoint (fun B => 21 * B) 5 := by
    rw [linearHorizonMinusBallotDisjoint_iff_minusBallotWitnessFinset_empty]
    intro B hB
    have h20_ge : 2 ≤ 2 ^ (20 * B) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (20 * B) := Nat.pow_le_pow_right (by decide) (by omega)
    let kpen := 2 ^ (20 * B) - 2
    have hkpen_eq : kpen + 2 = 2 ^ (20 * B) := by omega
    have hemp : kpen ∈ emptyTranslatedShells B := hpen B kpen hB hkpen_eq
    rw [emptyTranslatedShells, Finset.mem_filter] at hemp
    have hmirror_eq : kpen + 1 + 1 = 2 ^ (20 * B) := by omega
    have hcard := mirror_translated_shell_card_eq B kpen 1 (by omega) hmirror_eq
    rw [hemp.2, Finset.card_empty] at hcard
    have hpow_eq : 1 * 2 ^ B = 2 ^ B := one_mul _
    have hpow_succ : (1 + 1) * 2 ^ B = 2 ^ (B + 1) := by rw [pow_succ]; ring
    rw [hpow_eq, hpow_succ] at hcard
    exact Finset.card_eq_zero.mp hcard.symm
  exact foil_minus_infinite_ballot_cone_and_lagarias_punctured_shell_unification.2.2 hdisj5

/-- **Principal Declaration `#568` (Mirror-Shell `2`-Adic Reciprocity & Top-Shell Obstruction):**
Zero-premise unconditional theorem unifying:
1. Complementary `2`-adic reflection reciprocity (`x₀ + z₀ = 2^L`) and `iterMinusShortcut L x₀ < 3^m`.
2. Exact mirror-shell cardinality equality (`kplus + kminus + 1 = 2^(20*B)`).
3. Sub-shell carry bound `wordC (21 * B) w < 2^B * 3^m` and width-`2` `3`-adic band localisation (`B ≥ 6`).
4. Permanent top-shell obstruction (`2^(21*B) - 5`, `2^(21*B) - 17`) and `3x - 1` second-from-top-shell closure. -/
theorem mirror_shell_reciprocity_three_adic_band_and_top_shell_obstruction :
    (∀ L x₀ z₀ : ℕ, 1 ≤ x₀ → 1 ≤ z₀ → x₀ + z₀ = 2 ^ L →
      (∀ k : ℕ, k < L → (iterShortcut k z₀ % 2 == 1) = (iterMinusShortcut k x₀ % 2 == 1)) ∧
        iterShortcut L z₀ + iterMinusShortcut L x₀ =
          3 ^ onesTotal L (fun k => (iterMinusShortcut k x₀ % 2 == 1))) ∧
    (∀ B kplus kminus : ℕ, 1 ≤ B → kplus + kminus + 1 = 2 ^ (20 * B) →
      (ballotWitnessFinset (kplus * 2 ^ B) ((kplus + 1) * 2 ^ B) (21 * B)).card =
        (minusBallotWitnessFinset (kminus * 2 ^ B) ((kminus + 1) * 2 ^ B) (21 * B)).card) ∧
    (∀ B k x₀ : ℕ, 6 ≤ B → k < 2 ^ (20 * B) →
      x₀ ∈ ballotWitnessFinset (k * 2 ^ B) ((k + 1) * 2 ^ B) (21 * B) →
      let m := onesTotal (21 * B) (fun j => (iterShortcut j x₀ % 2 == 1))
      k * 3 ^ m < 2 ^ (20 * B) * iterShortcut (21 * B) x₀ ∧
        2 ^ (20 * B) * iterShortcut (21 * B) x₀ < (k + 2) * 3 ^ m) ∧
    ((∀ B ktop : ℕ, 3 ≤ B → ktop + 1 = 2 ^ (20 * B) →
        ktop ∈ nonEmptyTranslatedShells B ∧ (emptyTranslatedShells B).card + 1 ≤ 2 ^ (20 * B)) ∧
      (∀ B ktop : ℕ, 5 ≤ B → ktop + 1 = 2 ^ (20 * B) →
        2 ≤ (ballotWitnessFinset (ktop * 2 ^ B) ((ktop + 1) * 2 ^ B) (21 * B)).card)) ∧
    ((∀ B kpen : ℕ, 5 ≤ B → kpen + 2 = 2 ^ (20 * B) → kpen ∈ emptyTranslatedShells B) →
      (∀ n : ℕ, 1 ≤ n → ¬ Filter.Tendsto (fun t : ℕ => iterMinusShortcut t n) Filter.atTop Filter.atTop) ∧
      (∀ S x_min : ℕ, 1 ≤ S → 32 ≤ x_min →
        iterMinusShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterMinusShortcut t x_min) → False) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ t : ℕ, iterMinusShortcut t n = 1 ∨ iterMinusShortcut t n = 5 ∨ iterMinusShortcut t n = 17)) :=
  ⟨complementary_two_adic_reciprocity,
   mirror_translated_shell_card_eq,
   translated_shell_three_adic_band_localisation,
   top_translated_shell_permanent_obstruction,
   second_top_translated_shell_empty_implies_foil_minus_convergence⟩

end CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore

-- APAF Bioinformatics | MirrorShellReciprocityAndTopObstructionCore.lean | Approved | 2026-12-18
