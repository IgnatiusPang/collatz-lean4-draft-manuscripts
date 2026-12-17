/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LinearHorizonBallotDisjointnessCore
import CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase

/-!
# Linear-Horizon `21 * B` Sub-Shell Capacity Extinction & Power-Saving Closure (`#566`)

Establishes the unconditional (`0`-premise) quantitative Wall 1 closure at critical linear
horizon `L = 21 * B` together with the universal `5x + 1` foil impossibility:

1. **Exact Witness Characterisation:** `IsBallotCongruenceWitness L x₀` holds iff the actual
   `L`-step shortcut trajectory of `x₀` lies in `IsStrictBallotWord L`, and
   `LinearHorizonBallotDisjoint L_fn B₀` is equivalent to `ballotWitnessFinset (2^B) (2^(B+1)) (L_fn B) = ∅`
   for every `B ≥ B₀`.
2. **Critical `21 * B` Sub-Shell Capacity & Translated-Shell Wall-1 Disjointness (`∀ B ≥ 1`):**
   Because `H₂(log₃ 2) < 19 / 20` and `(19 / 20) * 21 = 20 - 1 / 20 < 20`, total strict-ballot
   congruence witnesses across `[0, 2^(21*B))` are strictly fewer than `2^(20*B) * 2^(-B/20)`.
   Partitioning `[0, 2^(21*B))` into `2^(20*B)` translated length-`2^B` shells
   `[k * 2^B, (k + 1) * 2^B)`, strictly more than `(1 - 2^(-B/20)) * 2^(20*B)` translates satisfy
   exact Wall-1 disjointness (`emptyTranslatedShells B` is nonempty for all `B ≥ 1`).
3. **Power-Saving Actual Shell Extinction & `O(N^(19/20))` Natural-Density-`1` Closure:**
   Inside the actual target shell `[2^B, 2^(B+1))`, `L = 21 * B` survivors satisfy
   `card < 2^((19/20) * B)` for all `B ≥ 1`, yielding global cumulative bound `O(N^(19/20))` for all
   `N ≥ 2` and natural density `0` (`Tendsto (card / N) atTop (nhds 0)`).
4. **Universal `5x + 1` Linear-Horizon Foil Separation (`∀ c, ∀ B ≥ 2`):**
   For `5x + 1` (`2^L < 5^m`), bitwise complementation yields `2 * 2^(c * B) ≤ card` at every
   linear horizon `(c + 1) * B`, proving no linear horizon can reach sub-shell capacity for `5x + 1`.
-/

namespace CollatzAnalytic.LinearHorizonSubShellExtinctionCore

open scoped BigOperators Classical
open Filter Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore

/-! ## 1. Exact Ballot-Congruence Witness & Shell Disjointness Characterisation -/

/-- An integer `x₀` is a strict-ballot congruence witness of length `L` if some `IsStrictBallotWord L w`
satisfies `2 ^ L ∣ 3 ^ (onesTotal L w) * x₀ + wordC L w`. -/
def IsBallotCongruenceWitness (L x₀ : ℕ) : Prop :=
  ∃ w : ℕ → Bool, IsStrictBallotWord L w ∧ 2 ^ L ∣ 3 ^ onesTotal L w * x₀ + wordC L w

/-- Finset of `IsBallotCongruenceWitness L` elements inside `[a, b)`. -/
noncomputable def ballotWitnessFinset (a b L : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter (fun x₀ => IsBallotCongruenceWitness L x₀)

/-- Prefix-equality congruence for `IsStrictBallotWord`. -/
lemma isStrictBallotWord_congr {L : ℕ} {w₁ w₂ : ℕ → Bool}
    (h : ∀ k < L, w₁ k = w₂ k) (hw : IsStrictBallotWord L w₁) :
    IsStrictBallotWord L w₂ := by
  intro t ht1 htL
  have hones : onesTotal t w₁ = onesTotal t w₂ :=
    onesTotal_congr fun k hk => h k (lt_of_lt_of_le hk htL)
  rw [← hones]
  exact hw t ht1 htL

/-- Exact equivalence between modular witness membership and actual `iterShortcut` ballot survival. -/
theorem isBallotCongruenceWitness_iff_isStrictBallotWord (L x₀ : ℕ) :
    IsBallotCongruenceWitness L x₀ ↔ IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1)) := by
  constructor
  · rintro ⟨w, hw, hdvd⟩
    obtain ⟨hpar, _⟩ := dvd_three_pow_mul_add_wordC_implies_parity_eq x₀ L w hdvd
    exact isStrictBallotWord_congr hpar hw
  · intro hstrict
    exact ⟨fun k => (iterShortcut k x₀ % 2 == 1), hstrict, iterShortcut_wordC_two_pow_dvd L x₀⟩

/-- `LinearHorizonBallotDisjoint` holds iff every shell witness finset `[2^B, 2^(B+1))` is empty. -/
theorem linearHorizonBallotDisjoint_iff_ballotWitnessFinset_empty (L_fn : ℕ → ℕ) (B₀ : ℕ) :
    LinearHorizonBallotDisjoint L_fn B₀ ↔
      ∀ B : ℕ, B₀ ≤ B → ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (L_fn B) = ∅ := by
  constructor
  · intro hdisj B hB
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x₀ hx₀
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hx₀
    rcases hx₀ with ⟨⟨hxlo, hxhi⟩, w, hstrict, hdvd⟩
    exact hdisj B hB x₀ hxlo hxhi w hstrict hdvd
  · intro hempty B hB x₀ hxlo hxhi w hstrict hdvd
    have hnot : x₀ ∉ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (L_fn B) := by
      rw [hempty B hB]
      simp
    apply hnot
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hxlo, hxhi⟩, w, hstrict, hdvd⟩

/-! ## 2. Master Length-`2 ^ K` Interval Prefix-Entropy Bound -/

lemma eq_of_mem_Ico_add_of_dvd_mul_add {a₀ M A C x₁ x₂ : ℕ}
    (hx1 : x₁ ∈ Finset.Ico a₀ (a₀ + M)) (hx2 : x₂ ∈ Finset.Ico a₀ (a₀ + M))
    (hcop : Nat.Coprime M A) (h1 : M ∣ A * x₁ + C) (h2 : M ∣ A * x₂ + C) :
    x₁ = x₂ := by
  rcases Finset.mem_Ico.mp hx1 with ⟨h1lo, h1hi⟩
  rcases Finset.mem_Ico.mp hx2 with ⟨h2lo, h2hi⟩
  rcases le_or_gt x₁ x₂ with hle | hlt
  · have hsum : (A * x₁ + C) + A * (x₂ - x₁) = A * x₂ + C := by
      zify [hle]; ring
    have hdvd_diff : M ∣ A * (x₂ - x₁) :=
      (Nat.dvd_add_right h1).mp (by rw [hsum]; exact h2)
    have hdvd_x : M ∣ x₂ - x₁ := hcop.dvd_of_dvd_mul_left hdvd_diff
    have hlt_M : x₂ - x₁ < M := by omega
    have hz : x₂ - x₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_x hlt_M
    omega
  · have hle : x₂ ≤ x₁ := le_of_lt hlt
    have hsum : (A * x₂ + C) + A * (x₁ - x₂) = A * x₁ + C := by
      zify [hle]; ring
    have hdvd_diff : M ∣ A * (x₁ - x₂) :=
      (Nat.dvd_add_right h2).mp (by rw [hsum]; exact h1)
    have hdvd_x : M ∣ x₁ - x₂ := hcop.dvd_of_dvd_mul_left hdvd_diff
    have hlt_M : x₁ - x₂ < M := by omega
    have hz : x₁ - x₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_x hlt_M
    omega

lemma card_fin_filter_orbit_odd_eq_onesTotal (K x₀ : ℕ) :
    (Finset.univ.filter (fun i : Fin K => (iterShortcut i.1 x₀ % 2 == 1) = true)).card =
      onesTotal K (fun k => (iterShortcut k x₀ % 2 == 1)) := by
  unfold onesTotal
  refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hk.2

lemma one_half_lt_log2_div_log3 : (1 / 2 : ℝ) < Real.log 2 / Real.log 3 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 1 < (2 : ℝ) ^ 2)
  rw [Real.log_pow, Real.log_pow] at hl
  norm_cast at hl
  exact (lt_div_iff₀ hl3).mpr (by linarith)

lemma log2_div_log3_lt_one : Real.log 2 / Real.log 3 < 1 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  exact (div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num))

/-- Master length-`2 ^ K` interval prefix-entropy bound: on any `[a₀, a₀ + 2 ^ K)` with `1 ≤ K ≤ L`,
the strict-ballot congruence witnesses have cardinality strictly below `2 ^ ((19 / 20) * K)`. -/
theorem ballotWitnessFinset_add_two_pow_card_lt {K L : ℕ} (a₀ : ℕ) (hK : 1 ≤ K) (hKL : K ≤ L) :
    ((ballotWitnessFinset a₀ (a₀ + 2 ^ K) L).card : ℝ) ≤
        (2 : ℝ) ^ (binaryEntropy (Real.log 2 / Real.log 3) * (K : ℝ)) ∧
      ((ballotWitnessFinset a₀ (a₀ + 2 ^ K) L).card : ℝ) < (2 : ℝ) ^ ((19 / 20 : ℝ) * (K : ℝ)) := by
  let p₀ : ℝ := Real.log 2 / Real.log 3
  let W_hi : Finset (Fin K → Bool) :=
    Finset.univ.filter (fun w => p₀ * (K : ℝ) ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ))
  let phi : ℕ → (Fin K → Bool) := fun x₀ i => (iterShortcut i.1 x₀ % 2 == 1)
  have hmaps : Set.MapsTo phi (ballotWitnessFinset a₀ (a₀ + 2 ^ K) L : Set ℕ)
      (W_hi : Set (Fin K → Bool)) := by
    intro x₀ hx₀
    have hmem := Finset.mem_filter.mp (Finset.mem_coe.mp hx₀)
    have hstrict : IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1)) :=
      (isBallotCongruenceWitness_iff_isStrictBallotWord L x₀).mp hmem.2
    have h2K_lt : 2 ^ K < 3 ^ onesTotal K (fun k => (iterShortcut k x₀ % 2 == 1)) :=
      hstrict K hK hKL
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog_pow : (2 : ℝ) ^ K < (3 : ℝ) ^ onesTotal K (fun k => (iterShortcut k x₀ % 2 == 1)) := by
      exact_mod_cast h2K_lt
    have hlog_lt := Real.log_lt_log (by positivity) hlog_pow
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    have hp_le : p₀ * (K : ℝ) ≤ (onesTotal K (fun k => (iterShortcut k x₀ % 2 == 1)) : ℝ) := by
      dsimp [p₀]
      rw [div_mul_eq_mul_div, div_le_iff₀ hl3]
      linarith
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    change p₀ * (K : ℝ) ≤
      ((Finset.univ.filter (fun i : Fin K => (iterShortcut i.1 x₀ % 2 == 1) = true)).card : ℝ)
    rw [card_fin_filter_orbit_odd_eq_onesTotal]
    exact hp_le
  have hinj : Set.InjOn phi (ballotWitnessFinset a₀ (a₀ + 2 ^ K) L : Set ℕ) := by
    intro x₁ hx1 x₂ hx2 heq
    have hx1_ico : x₁ ∈ Finset.Ico a₀ (a₀ + 2 ^ K) :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hx1)).1
    have hx2_ico : x₂ ∈ Finset.Ico a₀ (a₀ + 2 ^ K) :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hx2)).1
    let w : ℕ → Bool := fun k => (iterShortcut k x₁ % 2 == 1)
    have hpar_eq : ∀ k < K, (iterShortcut k x₂ % 2 == 1) = w k := fun k hk => by
      have hg := congrFun heq ⟨k, hk⟩
      exact hg.symm
    have hdvd1 : 2 ^ K ∣ 3 ^ onesTotal K w * x₁ + wordC K w := iterShortcut_wordC_two_pow_dvd K x₁
    have hdvd2_raw : 2 ^ K ∣
        3 ^ onesTotal K (fun k => (iterShortcut k x₂ % 2 == 1)) * x₂ +
          wordC K (fun k => (iterShortcut k x₂ % 2 == 1)) :=
      iterShortcut_wordC_two_pow_dvd K x₂
    rw [onesTotal_congr hpar_eq, wordC_congr hpar_eq] at hdvd2_raw
    have hcop : Nat.Coprime (2 ^ K) (3 ^ onesTotal K w) :=
      Nat.Coprime.pow K (onesTotal K w) (by decide : Nat.Coprime 2 3)
    exact eq_of_mem_Ico_add_of_dvd_mul_add hx1_ico hx2_ico hcop hdvd1 hdvd2_raw
  have hcard_inj : (ballotWitnessFinset a₀ (a₀ + 2 ^ K) L).card ≤ W_hi.card :=
    Finset.card_le_card_of_injOn phi hmaps hinj
  have hW_hi_bd : (W_hi.card : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy p₀ * (K : ℝ)) :=
    bool_words_high_ones_card_le one_half_lt_log2_div_log3 log2_div_log3_lt_one
  have hent_le : ((ballotWitnessFinset a₀ (a₀ + 2 ^ K) L).card : ℝ) ≤
      (2 : ℝ) ^ (binaryEntropy p₀ * (K : ℝ)) :=
    (by exact_mod_cast hcard_inj : ((ballotWitnessFinset a₀ (a₀ + 2 ^ K) L).card : ℝ) ≤ (W_hi.card : ℝ)).trans
      hW_hi_bd
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hexp_lt : binaryEntropy p₀ * (K : ℝ) < (19 / 20 : ℝ) * (K : ℝ) :=
    mul_lt_mul_of_pos_right binaryEntropy_log3_two_lt_nineteen_twentieths hK_pos
  have hstrict_pow : (2 : ℝ) ^ (binaryEntropy p₀ * (K : ℝ)) < (2 : ℝ) ^ ((19 / 20 : ℝ) * (K : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
  exact ⟨hent_le, lt_of_le_of_lt hent_le hstrict_pow⟩

/-! ## 3. Critical `21 * B` Sub-Shell Capacity & Translated-Shell Wall-1 Disjointness -/

/-- Translated length-`2 ^ B` shells `[k * 2 ^ B, (k + 1) * 2 ^ B)` (`k < 2 ^ (20 * B)`) that are
completely disjoint from strict-ballot witnesses at linear horizon `21 * B`. -/
noncomputable def emptyTranslatedShells (B : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (20 * B))).filter
    (fun k => ballotWitnessFinset (k * 2 ^ B) ((k + 1) * 2 ^ B) (21 * B) = ∅)

/-- Translated length-`2 ^ B` shells `[k * 2 ^ B, (k + 1) * 2 ^ B)` (`k < 2 ^ (20 * B)`) containing
at least one strict-ballot congruence witness at horizon `21 * B`. -/
noncomputable def nonEmptyTranslatedShells (B : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (20 * B))).filter
    (fun k => (ballotWitnessFinset (k * 2 ^ B) ((k + 1) * 2 ^ B) (21 * B)).Nonempty)

/-- Partition identity for the `2 ^ (20 * B)` translated dyadic shells inside `[0, 2 ^ (21 * B))`. -/
theorem emptyTranslatedShells_add_nonEmptyTranslatedShells (B : ℕ) :
    (emptyTranslatedShells B).card + (nonEmptyTranslatedShells B).card = 2 ^ (20 * B) := by
  unfold emptyTranslatedShells nonEmptyTranslatedShells
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ (20 * B)))
    (p := fun k => ballotWitnessFinset (k * 2 ^ B) ((k + 1) * 2 ^ B) (21 * B) = ∅)
  rw [Finset.card_range] at hpart
  have hcongr :
      ((Finset.range (2 ^ (20 * B))).filter
          (fun k => ¬ ballotWitnessFinset (k * 2 ^ B) ((k + 1) * 2 ^ B) (21 * B) = ∅)) =
        (Finset.range (2 ^ (20 * B))).filter
          (fun k => (ballotWitnessFinset (k * 2 ^ B) ((k + 1) * 2 ^ B) (21 * B)).Nonempty) := by
    ext k
    simp [Finset.nonempty_iff_ne_empty]
  rwa [← hcongr]

/-- Injection from nonempty translated shells into full-modulus `[0, 2 ^ (21 * B))` witnesses. -/
theorem nonEmptyTranslatedShells_card_le (B : ℕ) :
    (nonEmptyTranslatedShells B).card ≤ (ballotWitnessFinset 0 (2 ^ (21 * B)) (21 * B)).card := by
  let chooseW : ℕ → ℕ := fun k =>
    if hk : (ballotWitnessFinset (k * 2 ^ B) ((k + 1) * 2 ^ B) (21 * B)).Nonempty then
      Classical.choose hk
    else 0
  have hchoose_mem : ∀ k ∈ nonEmptyTranslatedShells B,
      chooseW k ∈ ballotWitnessFinset (k * 2 ^ B) ((k + 1) * 2 ^ B) (21 * B) := fun k hk => by
    have hk_ne : (ballotWitnessFinset (k * 2 ^ B) ((k + 1) * 2 ^ B) (21 * B)).Nonempty :=
      (Finset.mem_filter.mp hk).2
    simpa [chooseW, hk_ne] using Classical.choose_spec hk_ne
  refine Finset.card_le_card_of_injOn chooseW ?_ ?_
  · intro k hk
    have hk_coe := hchoose_mem k (Finset.mem_coe.mp hk)
    have hk_rng : k < 2 ^ (20 * B) := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hk_coe
    have hhi_lt : (k + 1) * 2 ^ B ≤ 2 ^ (21 * B) := by
      have h20 : k + 1 ≤ 2 ^ (20 * B) := hk_rng
      calc
        (k + 1) * 2 ^ B ≤ 2 ^ (20 * B) * 2 ^ B := Nat.mul_le_mul_right _ h20
        _ = 2 ^ (21 * B) := by rw [← pow_add, show 20 * B + B = 21 * B by ring]
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, ?_⟩, hk_coe.2⟩)
    exact lt_of_lt_of_le hk_coe.1.2 hhi_lt
  · intro k₁ hk1 k₂ hk2 heq
    have hm1 := hchoose_mem k₁ (Finset.mem_coe.mp hk1)
    have hm2 := hchoose_mem k₂ (Finset.mem_coe.mp hk2)
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hm1 hm2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hk1_le : (k₁ + 1) * 2 ^ B ≤ k₂ * 2 ^ B := Nat.mul_le_mul_right _ hlt
      omega
    · rfl
    · have hk2_le : (k₂ + 1) * 2 ^ B ≤ k₁ * 2 ^ B := Nat.mul_le_mul_right _ hgt
      omega

/-- Critical `21 * B` sub-shell capacity theorem: for every `B ≥ 1`, fewer than
`2 ^ (20 * B) * 2 ^ (-B / 20)` translated shells contain a witness, forcing strictly more than
`(1 - 2 ^ (-B / 20)) * 2 ^ (20 * B)` translated shells (at least one) to be Wall-1 disjoint. -/
theorem critical_twentyone_subshell_capacity_and_empty_shells {B : ℕ} (hB : 1 ≤ B) :
    ((nonEmptyTranslatedShells B).card : ℝ) < (2 : ℝ) ^ (20 * B) * (2 : ℝ) ^ (-(B : ℝ) / 20) ∧
      (1 - (2 : ℝ) ^ (-(B : ℝ) / 20)) * (2 : ℝ) ^ (20 * B) < ((emptyTranslatedShells B).card : ℝ) ∧
      (emptyTranslatedShells B).Nonempty := by
  have h19 := (ballotWitnessFinset_add_two_pow_card_lt 0 (K := 21 * B) (L := 21 * B)
    (by omega) le_rfl).2
  have hzero : 0 + 2 ^ (21 * B) = 2 ^ (21 * B) := zero_add _
  rw [hzero] at h19
  have hle : ((nonEmptyTranslatedShells B).card : ℝ) ≤
      ((ballotWitnessFinset 0 (2 ^ (21 * B)) (21 * B)).card : ℝ) := by
    exact_mod_cast nonEmptyTranslatedShells_card_le B
  have hexp_eq : (2 : ℝ) ^ ((19 / 20 : ℝ) * ((21 * B : ℕ) : ℝ)) =
      (2 : ℝ) ^ (20 * B) * (2 : ℝ) ^ (-(B : ℝ) / 20) := by
    rw [← Real.rpow_natCast (2 : ℝ) (20 * B), ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hnon_lt : ((nonEmptyTranslatedShells B).card : ℝ) <
      (2 : ℝ) ^ (20 * B) * (2 : ℝ) ^ (-(B : ℝ) / 20) :=
    lt_of_le_of_lt hle (by rw [← hexp_eq]; exact h19)
  have hsum_real : ((emptyTranslatedShells B).card : ℝ) + ((nonEmptyTranslatedShells B).card : ℝ) =
      (2 : ℝ) ^ (20 * B) := by
    exact_mod_cast emptyTranslatedShells_add_nonEmptyTranslatedShells B
  have hemp_gt : (1 - (2 : ℝ) ^ (-(B : ℝ) / 20)) * (2 : ℝ) ^ (20 * B) <
      ((emptyTranslatedShells B).card : ℝ) := by
    linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hpow_neg_lt1 : (2 : ℝ) ^ (-(B : ℝ) / 20) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpos_diff : 0 < (1 - (2 : ℝ) ^ (-(B : ℝ) / 20)) * (2 : ℝ) ^ (20 * B) := by positivity
  have hemp_pos_real : (0 : ℝ) < ((emptyTranslatedShells B).card : ℝ) :=
    lt_trans hpos_diff hemp_gt
  have hemp_pos : 0 < (emptyTranslatedShells B).card := by
    by_contra h0
    have hcard0 : (emptyTranslatedShells B).card = 0 := by omega
    rw [hcard0] at hemp_pos_real
    simp at hemp_pos_real
  exact ⟨hnon_lt, hemp_gt, Finset.card_pos.mp hemp_pos⟩

/-! ## 4. Power-Saving Shell Extinction on `[2^B, 2^(B+1))` & `O(N^(19/20))` Natural-Density-`1` -/

/-- For every dyadic shell `B ≥ 1`, Wall-1 linear-horizon survivors in `[2^B, 2^(B+1))` satisfy
the power-saving upper bound `< 2 ^ ((19 / 20) * B)`. -/
theorem actual_shell_linear_horizon_power_saving {B : ℕ} (hB : 1 ≤ B) :
    ((ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)).card : ℝ) <
      (2 : ℝ) ^ ((19 / 20 : ℝ) * (B : ℝ)) := by
  have hbd := (ballotWitnessFinset_add_two_pow_card_lt (2 ^ B) (K := B) (L := 21 * B)
    hB (by omega)).2
  have hpow2 : 2 ^ B + 2 ^ B = 2 ^ (B + 1) := by rw [pow_succ]; ring
  rwa [hpow2] at hbd

/-- Cumulative linear-horizon Wall-1 survivors `x₀ ∈ [2, N)` failing exhaustion at `L = 21 * Nat.log 2 x₀`. -/
noncomputable def wall1LinearHorizonSurvivors (N : ℕ) : Finset ℕ :=
  (Finset.Ico 2 N).filter (fun x₀ => IsBallotCongruenceWitness (21 * Nat.log 2 x₀) x₀)

/-- Unconditional `O(N ^ (19 / 20))` survivor bound across `[2, N)` for all `N ≥ 2` and natural
density `0` (`Natural Density 1` Wall-1 extinction). -/
theorem wall1_linear_horizon_power_saving_and_density_zero :
    (∀ N : ℕ, 2 ≤ N →
      ((wall1LinearHorizonSurvivors N).card : ℝ) ≤
        ((2 : ℝ) ^ (19 / 20 : ℝ) / ((2 : ℝ) ^ (19 / 20 : ℝ) - 1)) * (N : ℝ) ^ (19 / 20 : ℝ)) ∧
    Filter.Tendsto (fun N : ℕ => ((wall1LinearHorizonSurvivors N).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  let q : ℝ := (2 : ℝ) ^ (19 / 20 : ℝ)
  have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hq_sub_pos : 0 < q - 1 := by linarith
  have hN_bound : ∀ N : ℕ, 2 ≤ N →
      ((wall1LinearHorizonSurvivors N).card : ℝ) ≤ (q / (q - 1)) * (N : ℝ) ^ (19 / 20 : ℝ) := by
    intro N hN
    let K₀ := Nat.log 2 N
    have hK0_ge1 : 1 ≤ K₀ := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
    have hsub : wall1LinearHorizonSurvivors N ⊆
        (Finset.Icc 1 K₀).biUnion (fun b => ballotWitnessFinset (2 ^ b) (2 ^ (b + 1)) (21 * b)) := by
      intro x₀ hx₀
      rw [wall1LinearHorizonSurvivors, Finset.mem_filter, Finset.mem_Ico] at hx₀
      rcases hx₀ with ⟨⟨hx2, hxN⟩, hw⟩
      let b := Nat.log 2 x₀
      have hb1 : 1 ≤ b := Nat.le_log_of_pow_le (by decide) (by simpa using hx2)
      have hbK0 : b ≤ K₀ := Nat.log_mono_right (le_of_lt hxN)
      have hx_lo : 2 ^ b ≤ x₀ := Nat.pow_log_le_self 2 (by omega)
      have hx_hi : x₀ < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) x₀
      refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_Icc.mpr ⟨hb1, hbK0⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx_lo, hx_hi⟩, hw⟩
    have hcard_le : (wall1LinearHorizonSurvivors N).card ≤
        ∑ b ∈ Finset.Icc 1 K₀, (ballotWitnessFinset (2 ^ b) (2 ^ (b + 1)) (21 * b)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hreal_le : ((wall1LinearHorizonSurvivors N).card : ℝ) ≤
        ∑ b ∈ Finset.Icc 1 K₀, q ^ b := by
      have h1 : ((wall1LinearHorizonSurvivors N).card : ℝ) ≤
          ∑ b ∈ Finset.Icc 1 K₀,
            ((ballotWitnessFinset (2 ^ b) (2 ^ (b + 1)) (21 * b)).card : ℝ) := by
        exact_mod_cast hcard_le
      refine h1.trans (Finset.sum_le_sum fun b hb => ?_)
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have hq_eq : q ^ b = (2 : ℝ) ^ ((19 / 20 : ℝ) * (b : ℝ)) := by
        dsimp [q]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (19 / 20 : ℝ)) b, ← Real.rpow_mul (by norm_num)]
      rw [hq_eq]
      exact (actual_shell_linear_horizon_power_saving hb1).le
    have hsum_range : ∑ b ∈ Finset.Icc 1 K₀, q ^ b ≤ ∑ b ∈ Finset.range (K₀ + 1), q ^ b :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun b hb => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hb).2; omega))
        (fun _ _ _ => by positivity)
    have hgeom : ∑ b ∈ Finset.range (K₀ + 1), q ^ b = (q ^ (K₀ + 1) - 1) / (q - 1) := by
      have := geom_sum_mul q (K₀ + 1)
      exact (eq_div_iff hq_sub_pos.ne').mpr this
    have hgeom_ub : (q ^ (K₀ + 1) - 1) / (q - 1) ≤ (q / (q - 1)) * q ^ K₀ := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hq_sub_pos.le
      rw [pow_succ']
      linarith
    have hqK_le_N : q ^ K₀ ≤ (N : ℝ) ^ (19 / 20 : ℝ) := by
      have h2K_nat : 2 ^ K₀ ≤ N := Nat.pow_log_le_self 2 (by omega)
      have h2K_real : (2 : ℝ) ^ K₀ ≤ (N : ℝ) := by exact_mod_cast h2K_nat
      have hqK_eq : q ^ K₀ = ((2 : ℝ) ^ K₀) ^ (19 / 20 : ℝ) := by
        dsimp [q]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (19 / 20 : ℝ)) K₀, ← Real.rpow_natCast (2 : ℝ) K₀,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hqK_eq]
      exact Real.rpow_le_rpow (by positivity) h2K_real (by norm_num)
    calc
      ((wall1LinearHorizonSurvivors N).card : ℝ)
          ≤ ∑ b ∈ Finset.Icc 1 K₀, q ^ b := hreal_le
      _ ≤ ∑ b ∈ Finset.range (K₀ + 1), q ^ b := hsum_range
      _ = (q ^ (K₀ + 1) - 1) / (q - 1) := hgeom
      _ ≤ (q / (q - 1)) * q ^ K₀ := hgeom_ub
      _ ≤ (q / (q - 1)) * (N : ℝ) ^ (19 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hqK_le_N (by positivity)
  refine ⟨hN_bound, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((q / (q - 1)) / ε)
  refine ⟨max 2 (M ^ 20), fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNM : M ^ 20 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : (M : ℝ) = 0 := by exact_mod_cast (by omega : M = 0)
    rw [hM0] at hM
    have hq_pos : 0 < (q / (q - 1)) / ε := by positivity
    linarith
  have hM_rpow : (M : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
    have hM20_le : ((M : ℝ) ^ (20 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hNM
    have h1 := Real.rpow_le_rpow (by positivity) hM20_le (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast (M : ℝ) 20, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  have hinv_le : (N : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / (M : ℝ) := by
    rw [Real.rpow_neg hN_pos.le]
    exact (inv_anti₀ (by exact_mod_cast hM_pos) hM_rpow).trans_eq (one_div (M : ℝ)).symm
  have hbd := hN_bound N hN2
  have hratio_le : ((wall1LinearHorizonSurvivors N).card : ℝ) / (N : ℝ) ≤ (q / (q - 1)) / (M : ℝ) := by
    calc
      ((wall1LinearHorizonSurvivors N).card : ℝ) / (N : ℝ)
          ≤ ((q / (q - 1)) * (N : ℝ) ^ (19 / 20 : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hbd hN_pos.le
      _ = (q / (q - 1)) * ((N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (-1 : ℝ)) := by
            rw [div_eq_mul_inv, Real.rpow_neg hN_pos.le, Real.rpow_one]; ring
      _ = (q / (q - 1)) * (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ (q / (q - 1)) * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (q / (q - 1)) / (M : ℝ) := by ring
  have hlt_eps : (q / (q - 1)) / (M : ℝ) < ε := by
    rw [div_lt_iff₀ (by exact_mod_cast hM_pos)]
    have h1 := mul_lt_mul_of_pos_right hM hε
    rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt hratio_le hlt_eps

/-! ## 5. Universal `5x + 1` Linear-Horizon Foil Separation & Principal Declaration `#566` -/

/-- `5x + 1` high-ones words of length `L` obeying the `5x + 1` growth condition `2 ^ L < 5 ^ ones(w)`. -/
def foilFiveHighOnesWords (L : ℕ) : Finset (Fin L → Bool) :=
  Finset.univ.filter (fun w => 2 ^ L < 5 ^ (Finset.univ.filter (fun i : Fin L => w i = true)).card)

/-- For every `L ≥ 1`, bitwise complementation proves `2 ^ L ≤ 2 * (foilFiveHighOnesWords L).card`. -/
theorem two_pow_le_two_mul_foilFiveHighOnesWords_card {L : ℕ} (hL : 1 ≤ L) :
    2 ^ L ≤ 2 * (foilFiveHighOnesWords L).card := by
  let comp : (Fin L → Bool) → (Fin L → Bool) := fun w i => !w i
  have hcover : (Finset.univ : Finset (Fin L → Bool)) ⊆
      foilFiveHighOnesWords L ∪ (foilFiveHighOnesWords L).image comp := by
    intro w _
    by_cases hw : w ∈ foilFiveHighOnesWords L
    · exact Finset.mem_union_left _ hw
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨comp w, ?_, ?_⟩)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        have hw_le : 5 ^ (Finset.univ.filter (fun i : Fin L => w i = true)).card ≤ 2 ^ L := by
          simpa [foilFiveHighOnesWords] using hw
        have hcw_le : 5 ^ (Finset.univ.filter (fun i : Fin L => comp w i = true)).card ≤ 2 ^ L := by
          simpa [foilFiveHighOnesWords] using hnot
        have hsum_card :
            (Finset.univ.filter (fun i : Fin L => w i = true)).card +
              (Finset.univ.filter (fun i : Fin L => comp w i = true)).card = L := by
          have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
            (p := fun i => w i = true)
          have hcongr :
              Finset.univ.filter (fun i : Fin L => comp w i = true) =
                Finset.univ.filter (fun i : Fin L => ¬ w i = true) := by
            ext i; simp [comp]
          simpa [hcongr, Finset.card_univ, Fintype.card_fin] using hpart
        have h5L_le_4L : 5 ^ L ≤ 4 ^ L := by
          calc
            5 ^ L = 5 ^ ((Finset.univ.filter (fun i : Fin L => w i = true)).card +
                (Finset.univ.filter (fun i : Fin L => comp w i = true)).card) := by rw [hsum_card]
            _ = 5 ^ (Finset.univ.filter (fun i : Fin L => w i = true)).card *
                5 ^ (Finset.univ.filter (fun i : Fin L => comp w i = true)).card := pow_add _ _ _
            _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hw_le hcw_le
            _ = 4 ^ L := by rw [← Nat.mul_pow]
        have h4L_lt_5L : 4 ^ L < 5 ^ L := Nat.pow_lt_pow_left (by decide) (by omega)
        omega
      · funext i; simp [comp]
  have hcard : 2 ^ L ≤ (foilFiveHighOnesWords L).card + ((foilFiveHighOnesWords L).image comp).card := by
    have h1 := Finset.card_le_card hcover
    have h2 : (Finset.univ : Finset (Fin L → Bool)).card = 2 ^ L := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [h2] at h1
    exact h1.trans (Finset.card_union_le _ _)
  have himg : ((foilFiveHighOnesWords L).image comp).card ≤ (foilFiveHighOnesWords L).card :=
    Finset.card_image_le
  omega

/-- Universal `5x + 1` foil impossibility: for every linear horizon `(c + 1) * B` with `2 ≤ B`,
at least `2 * 2 ^ (c * B)` binary words obey `5x + 1` growth, forbidding sub-shell capacity. -/
theorem foilFive_linear_horizon_super_shell_count (c B : ℕ) (hB : 2 ≤ B) :
    2 * 2 ^ (c * B) ≤ (foilFiveHighOnesWords ((c + 1) * B)).card := by
  have hL : 1 ≤ (c + 1) * B := Nat.mul_pos (Nat.succ_pos c) (by omega)
  have hhalf := two_pow_le_two_mul_foilFiveHighOnesWords_card hL
  have h4_le : 4 ≤ 2 ^ B := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
  have hpow : 4 * 2 ^ (c * B) ≤ 2 ^ ((c + 1) * B) := by
    calc
      4 * 2 ^ (c * B) ≤ 2 ^ B * 2 ^ (c * B) := Nat.mul_le_mul_right _ h4_le
      _ = 2 ^ (B + c * B) := (pow_add 2 B (c * B)).symm
      _ = 2 ^ ((c + 1) * B) := by congr 1; ring
  omega

/-- **Principal Declaration `#566` (`21 * B` Sub-Shell Capacity Extinction & Power-Saving Wall-1 Closure):**
Zero-premise unconditional proof establishing:
1. Exact congruence-witness characterisation of `IsStrictBallotWord L` and `LinearHorizonBallotDisjoint`.
2. At critical horizon `21 * B` (`∀ B ≥ 1`), nonempty translated shells are `< 2^(20*B) * 2^(-B/20)` and
   `emptyTranslatedShells B` has density `> 1 - 2^(-B/20)` (and is nonempty).
3. Inside `[2^B, 2^(B+1))` (`∀ B ≥ 1`), `21 * B` survivors are `< 2^((19/20) * B)`, yielding cumulative
   `O(N^(19/20))` survivor growth for `∀ N ≥ 2` and natural density `0`.
4. Universal `5x + 1` separation: for every `c : ℕ` and `B ≥ 2`, `2 * 2^(c * B) ≤ |foilFiveHighOnesWords ((c+1)*B)|`. -/
theorem linear_horizon_twentyone_subshell_extinction_and_power_saving :
    ((∀ L x₀ : ℕ, IsBallotCongruenceWitness L x₀ ↔
        IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1))) ∧
      (∀ (L_fn : ℕ → ℕ) (B₀ : ℕ),
        LinearHorizonBallotDisjoint L_fn B₀ ↔
          ∀ B : ℕ, B₀ ≤ B → ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (L_fn B) = ∅)) ∧
    (∀ B : ℕ, 1 ≤ B →
      (emptyTranslatedShells B).card + (nonEmptyTranslatedShells B).card = 2 ^ (20 * B) ∧
        ((nonEmptyTranslatedShells B).card : ℝ) < (2 : ℝ) ^ (20 * B) * (2 : ℝ) ^ (-(B : ℝ) / 20) ∧
        (1 - (2 : ℝ) ^ (-(B : ℝ) / 20)) * (2 : ℝ) ^ (20 * B) < ((emptyTranslatedShells B).card : ℝ) ∧
        (emptyTranslatedShells B).Nonempty) ∧
    ((∀ B : ℕ, 1 ≤ B →
        ((ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)).card : ℝ) <
          (2 : ℝ) ^ ((19 / 20 : ℝ) * (B : ℝ))) ∧
      (∀ N : ℕ, 2 ≤ N →
        ((wall1LinearHorizonSurvivors N).card : ℝ) ≤
          ((2 : ℝ) ^ (19 / 20 : ℝ) / ((2 : ℝ) ^ (19 / 20 : ℝ) - 1)) * (N : ℝ) ^ (19 / 20 : ℝ)) ∧
      Filter.Tendsto (fun N : ℕ => ((wall1LinearHorizonSurvivors N).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0)) ∧
    (∀ c B : ℕ, 2 ≤ B → 2 * 2 ^ (c * B) ≤ (foilFiveHighOnesWords ((c + 1) * B)).card) :=
  ⟨⟨isBallotCongruenceWitness_iff_isStrictBallotWord,
    linearHorizonBallotDisjoint_iff_ballotWitnessFinset_empty⟩,
   fun _B hB => ⟨emptyTranslatedShells_add_nonEmptyTranslatedShells _B,
     critical_twentyone_subshell_capacity_and_empty_shells hB⟩,
   ⟨fun _B hB => actual_shell_linear_horizon_power_saving hB,
    wall1_linear_horizon_power_saving_and_density_zero⟩,
   foilFive_linear_horizon_super_shell_count⟩

end CollatzAnalytic.LinearHorizonSubShellExtinctionCore

-- APAF Bioinformatics | LinearHorizonSubShellExtinctionCore.lean | Approved | 2026-12-18
