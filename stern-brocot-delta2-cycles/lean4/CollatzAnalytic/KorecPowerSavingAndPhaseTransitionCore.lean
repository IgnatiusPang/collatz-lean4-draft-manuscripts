/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LinearHorizonSubShellExtinctionCore
import CollatzAnalytic.PuncturedShellLagariasUnificationCore

/-!
# Korec Horizon Power-Saving Exponent Drop & Phase Transition (`#571`)

Establishes an unconditional (`0`-premise) power-saving refinement of Korec's (1994) stopping-time
exponent drop together with the exact horizon-`B` phase transition across the critical threshold
`θ_c = Real.log 3 / (2 * Real.log 2)` (`log_4 3 ≈ 0.792481`):

1. **Gibbs Strict Sub-Unit Entropy & Low-Ones Chernoff Tail:**
   For every `p ∈ (1 / 2, 1)`, `binaryEntropy p < 1`, while bitwise complementation yields the
   mirror low-ones Chernoff bound `card {w | ones(w) ≤ q * K} ≤ 2 ^ (binaryEntropy (1 - q) * K)`
   for every `0 < q < 1 / 2`.
2. **Exact `2`-Adic Shell-to-Hypercube Parity Bijection:**
   For every `a₀, B : ℕ`, the `B`-step parity map `x₀ ↦ (fun i : Fin B => iterShortcut i.1 x₀ % 2 == 1)`
   bijects `[a₀, a₀ + 2 ^ B)` onto `Fin B → Bool`.
3. **Floor-Protected Multiplicative Telescoping & Sign Asymmetry:**
   Every orbit obeying a trajectory floor `∀ t < L, M ≤ iterShortcut t x₀` satisfies
   `2 ^ L * M ^ m * iterShortcut L x₀ ≤ (3 * M + 1) ^ m * x₀` in `ℕ`, while `3x - 1` obeys
   the carry-free upper bound `2 ^ L * iterMinusShortcut L x₀ ≤ 3 ^ m * x₀` (`1 ≤ x₀`) and every
   `3x + 1` shell element `2 ^ B ≤ x₀` obeys `3 ^ onesTotal B w ≤ iterShortcut B x₀`.
4. **Power-Saving Korec Exponent-Drop Theorem (`θ ∈ (log_4 3, 1)`):**
   For every `θ` strictly above `Real.log 3 / (2 * Real.log 2)` (with `θ < 1`), there exist
   `δ > 0` and `C_θ > 0` such that `korecHorizonExceptions θ N` has cardinality at most
   `C_θ * N ^ (1 - δ)` for all `N ≥ 2` and asymptotic natural density `0`.
5. **Sharp Horizon-`B` Phase Transition at `θ_c = log_4 3`:**
   - Midpoint (`∀ B ≥ 1`): at least half (`2 ^ B ≤ 2 * card`) of `[2 ^ B, 2 ^ (B + 1))` obeys
     `3 ^ B ≤ (iterShortcut B x₀) ^ 2`.
   - Sub-critical (`0 < θ < log_4 3`): there exist `η > 0`, `B₀ : ℕ` such that strictly more than
     `(1 - 2 ^ (-η * B)) * 2 ^ B` elements of `[2 ^ B, 2 ^ (B + 1))` satisfy `x₀ ^ θ < iterShortcut B x₀`
     for every `B ≥ B₀`.
-/

namespace CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore

open scoped BigOperators Classical
open Filter Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.CarryActiveDensityBallotBridge
open CollatzAnalytic.PuncturedShellLagariasUnificationCore

/-! ## 1. Gibbs Entropy Sub-Unit Bound & Low-Ones Chernoff Tail -/

/-- For every `p ∈ (1 / 2, 1)`, binary Shannon entropy is strictly below `1`. -/
theorem binaryEntropy_lt_one_of_mem_Ioo {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    binaryEntropy p < 1 := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < 1 - p := by linarith
  have h2p_pos : 0 < 2 * p := by linarith
  have h2q_pos : 0 < 2 * (1 - p) := by linarith
  have hinv_p_ne : (1 : ℝ) / (2 * p) ≠ 1 := by
    intro heq
    have h1 : (1 : ℝ) = 2 * p := (div_eq_one_iff_eq h2p_pos.ne').mp heq
    linarith
  have hlog_p := Real.log_lt_sub_one_of_pos (div_pos zero_lt_one h2p_pos) hinv_p_ne
  have hlog_q := Real.log_le_sub_one_of_pos (div_pos zero_lt_one h2q_pos)
  have hp_mul : p * Real.log (1 / (2 * p)) < 1 / 2 - p := by
    have h1 := mul_lt_mul_of_pos_left hlog_p hp_pos
    have hrhs : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp [hp_pos.ne']
    linarith
  have hq_mul : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ 1 / 2 - (1 - p) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_q hq_pos.le
    have hrhs : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by field_simp [hq_pos.ne']
    linarith
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp_pos.ne'] at hp_mul
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hq_pos.ne'] at hq_mul
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold binaryEntropy
  exact (div_lt_one hl2).mpr (by linarith)

private lemma card_filter_comp_eq_sub {K : ℕ} (w : Fin K → Bool) :
    (Finset.univ.filter (fun i : Fin K => (!w i) = true)).card +
      (Finset.univ.filter (fun i : Fin K => w i = true)).card = K := by
  have hpart : (Finset.univ.filter (fun i : Fin K => (!w i) = true)) ∪
      (Finset.univ.filter (fun i : Fin K => w i = true)) = Finset.univ := by
    ext i; cases h : w i <;> simp [h]
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin K => (!w i) = true))
      (Finset.univ.filter (fun i : Fin K => w i = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [hi2] at hi1; cases hi1
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hpart, Finset.card_univ, Fintype.card_fin] at hc
  exact hc.symm

/-- Low-ones Chernoff binomial entropy bound for `0 < q < 1 / 2`:
`card {w : Fin K → Bool | ones(w) ≤ q * K} ≤ 2 ^ (binaryEntropy (1 - q) * K)`. -/
theorem bool_words_low_ones_card_le {K : ℕ} {q : ℝ} (hq_pos : 0 < q) (hq_half : q < 1 / 2) :
    (((Finset.univ : Finset (Fin K → Bool)).filter (fun w =>
      ((Finset.univ.filter (fun i => w i = true)).card : ℝ) ≤ q * (K : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ (binaryEntropy (1 - q) * (K : ℝ)) := by
  let S_lo := (Finset.univ : Finset (Fin K → Bool)).filter
    (fun w => ((Finset.univ.filter (fun i => w i = true)).card : ℝ) ≤ q * (K : ℝ))
  let S_hi := (Finset.univ : Finset (Fin K → Bool)).filter
    (fun w => (1 - q) * (K : ℝ) ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ))
  let comp : (Fin K → Bool) → (Fin K → Bool) := fun w i => !w i
  have hmaps : Set.MapsTo comp (S_lo : Set (Fin K → Bool)) (S_hi : Set (Fin K → Bool)) := by
    intro w hw
    have hmem := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
    have hsum : ((Finset.univ.filter (fun i : Fin K => (!w i) = true)).card : ℝ) +
        ((Finset.univ.filter (fun i : Fin K => w i = true)).card : ℝ) = (K : ℝ) := by
      exact_mod_cast card_filter_comp_eq_sub w
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    change (1 - q) * (K : ℝ) ≤ ((Finset.univ.filter (fun i : Fin K => (!w i) = true)).card : ℝ)
    linarith
  have hinj : Set.InjOn comp (S_lo : Set (Fin K → Bool)) := by
    intro w₁ _ w₂ _ heq; ext i
    have hi := congrFun heq i; dsimp [comp] at hi
    cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
  have hcard : (S_lo.card : ℝ) ≤ (S_hi.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn comp hmaps hinj
  exact hcard.trans (bool_words_high_ones_card_le (by linarith) (by linarith))

/-! ## 2. Exact `2`-Adic Shell-to-Hypercube Parity Bijection -/

private lemma eq_of_modEq_two_pow_mul_diff {B A j₁ j₂ : ℕ} (hcop : Nat.Coprime (2 ^ B) A)
    (hj1 : j₁ < 2 ^ B) (hj2 : j₂ < 2 ^ B) (hmod : A * j₁ ≡ A * j₂ [MOD 2 ^ B]) :
    j₁ = j₂ := by
  have hdvd_ordered : ∀ {a b : ℕ}, a ≤ b → b < 2 ^ B → A * a % 2 ^ B = A * b % 2 ^ B → a = b := by
    intro a b hab hb hmeq
    have h1 := Nat.div_add_mod (A * a) (2 ^ B)
    have h2 := Nat.div_add_mod (A * b) (2 ^ B)
    have hmle : A * a ≤ A * b := Nat.mul_le_mul_left A hab
    have hq_le : A * a / 2 ^ B ≤ A * b / 2 ^ B := Nat.div_le_div_right hmle
    have hprod : A * (b - a) = 2 ^ B * (A * b / 2 ^ B - A * a / 2 ^ B) := by
      zify [hab, hq_le]; linarith
    have hdvd_j : 2 ^ B ∣ b - a := hcop.dvd_of_dvd_mul_left ⟨A * b / 2 ^ B - A * a / 2 ^ B, hprod⟩
    have hz := Nat.eq_zero_of_dvd_of_lt hdvd_j (by omega)
    omega
  rcases le_or_gt j₁ j₂ with hle | hlt
  · exact hdvd_ordered hle hj2 hmod
  · exact (hdvd_ordered hlt.le hj1 hmod.symm).symm

/-- Exact `2`-adic shell-to-hypercube parity bijection: every `B`-bit parity vector `w : Fin B → Bool`
is realised by a unique seed `x₀ ∈ [a₀, a₀ + 2 ^ B)`. -/
theorem shell_parity_word_exists_unique (a₀ B : ℕ) (w : Fin B → Bool) :
    ∃! x₀ : ℕ, x₀ ∈ Finset.Ico a₀ (a₀ + 2 ^ B) ∧
      ∀ i : Fin B, (iterShortcut i.1 x₀ % 2 == 1) = w i := by
  let w_ext : ℕ → Bool := fun k => if h : k < B then w ⟨k, h⟩ else false
  let m := onesTotal B w_ext
  let C := wordC B w_ext
  let f : Fin (2 ^ B) → Fin (2 ^ B) :=
    fun j => ⟨(3 ^ m * (a₀ + j.1) + C) % 2 ^ B, Nat.mod_lt _ (pow_pos (by decide) B)⟩
  have hcop : Nat.Coprime (2 ^ B) (3 ^ m) := Nat.Coprime.pow B m (by decide : Nat.Coprime 2 3)
  have hinj : Function.Injective f := by
    intro j₁ j₂ heq
    have hval : (3 ^ m * a₀ + C) + 3 ^ m * j₁.1 ≡ (3 ^ m * a₀ + C) + 3 ^ m * j₂.1 [MOD 2 ^ B] := by
      have hraw := congrArg Fin.val heq
      dsimp [f] at hraw
      change (3 ^ m * (a₀ + j₁.1) + C) % 2 ^ B = (3 ^ m * (a₀ + j₂.1) + C) % 2 ^ B at hraw
      rwa [show 3 ^ m * (a₀ + j₁.1) + C = (3 ^ m * a₀ + C) + 3 ^ m * j₁.1 by ring,
           show 3 ^ m * (a₀ + j₂.1) + C = (3 ^ m * a₀ + C) + 3 ^ m * j₂.1 by ring] at hraw
    exact Fin.ext (eq_of_modEq_two_pow_mul_diff hcop j₁.2 j₂.2 (Nat.ModEq.add_left_cancel' _ hval))
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨0, pow_pos (by decide) B⟩
  have hdvd : 2 ^ B ∣ 3 ^ onesTotal B w_ext * (a₀ + j.1) + wordC B w_ext :=
    Nat.dvd_of_mod_eq_zero (congrArg Fin.val hj)
  obtain ⟨hpar, _⟩ := dvd_three_pow_mul_add_wordC_implies_parity_eq (a₀ + j.1) B w_ext hdvd
  refine ⟨a₀ + j.1, ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right a₀ j.1, Nat.add_lt_add_left j.2 a₀⟩, ?_⟩, ?_⟩
  · intro i; have hi := (hpar i.1 i.2).symm; dsimp [w_ext] at hi; simpa [i.2] using hi
  · intro y ⟨hy_ico, hy_par⟩
    let w_y : ℕ → Bool := fun k => (iterShortcut k y % 2 == 1)
    have hy_dvd : 2 ^ B ∣ 3 ^ onesTotal B w_y * y + wordC B w_y :=
      iterShortcut_wordC_two_pow_dvd B y
    have hw_congr : ∀ k < B, w_y k = w_ext k := fun k hk => by
      dsimp [w_y, w_ext]; simp only [hk, ↓reduceDIte]; exact hy_par ⟨k, hk⟩
    rw [onesTotal_congr hw_congr, wordC_congr hw_congr] at hy_dvd
    have hx_ico := Finset.mem_Ico.mpr ⟨Nat.le_add_right a₀ j.1, Nat.add_lt_add_left j.2 a₀⟩
    exact eq_of_mem_Ico_add_of_dvd_mul_add (a₀ := a₀) (M := 2 ^ B)
      (A := 3 ^ onesTotal B w_ext) (C := wordC B w_ext) hy_ico hx_ico hcop hy_dvd hdvd

/-- Exact parity-count transfer between `[a₀, a₀ + 2 ^ B)` and `Fin B → Bool`. -/
theorem shell_parity_card_filter_eq (a₀ B : ℕ) (P : (Fin B → Bool) → Prop) [DecidablePred P] :
    ((Finset.Ico a₀ (a₀ + 2 ^ B)).filter
      (fun x₀ => P (fun i => (iterShortcut i.1 x₀ % 2 == 1)))).card =
      (Finset.univ.filter P).card := by
  refine Finset.card_bij (fun x₀ _ i => (iterShortcut i.1 x₀ % 2 == 1)) ?_ ?_ ?_
  · intro x₀ hx₀; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx₀).2⟩
  · intro x₁ hx1 x₂ hx2 heq
    obtain ⟨_, _, huniq⟩ :=
      shell_parity_word_exists_unique a₀ B (fun i => (iterShortcut i.1 x₁ % 2 == 1))
    exact (huniq x₁ ⟨(Finset.mem_filter.mp hx1).1, fun _ => rfl⟩).trans
      (huniq x₂ ⟨(Finset.mem_filter.mp hx2).1, fun i => (congrFun heq i).symm⟩).symm
  · intro w hw
    obtain ⟨x₀, hx₀, _⟩ := shell_parity_word_exists_unique a₀ B w
    exact ⟨x₀, Finset.mem_filter.mpr ⟨hx₀.1, by simpa [funext hx₀.2] using (Finset.mem_filter.mp hw).2⟩,
      funext hx₀.2⟩

/-! ## 3. Floor-Protected Multiplicative Telescoping & Sign Asymmetry -/

/-- Pure-`ℕ` floor-protected multiplicative telescoping upper bound along any shortcut orbit
staying above `M` before horizon `L`:
`2 ^ L * M ^ onesTotal L w * iterShortcut L x₀ ≤ (3 * M + 1) ^ onesTotal L w * x₀`. -/
theorem floor_protected_iterShortcut_telescoping :
    ∀ (L M x₀ : ℕ), (∀ t : ℕ, t < L → M ≤ iterShortcut t x₀) →
      let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
      2 ^ L * M ^ onesTotal L w * iterShortcut L x₀ ≤ (3 * M + 1) ^ onesTotal L w * x₀
  | 0, _M, _x₀, _hM => by simp [iterShortcut, onesTotal]
  | L + 1, M, x₀, hM => by
      intro w
      have ih := floor_protected_iterShortcut_telescoping L M x₀ (fun t ht => hM t (by omega))
      set y := iterShortcut L x₀
      set m := onesTotal L w
      have hMy : M ≤ y := hM L (Nat.lt_succ_self L)
      rw [onesTotal_succ, iterShortcut_succ_right]
      by_cases hev : y % 2 = 0
      · have hwf : w L = false := by dsimp [w]; simp [y, hev]
        have hstep : shortcutStep y = y / 2 := by unfold shortcutStep; simp [hev]
        simp only [hwf, Bool.false_eq_true, ↓reduceIte, add_zero]
        change 2 ^ (L + 1) * M ^ m * shortcutStep y ≤ (3 * M + 1) ^ m * x₀
        rw [hstep]
        calc
          2 ^ (L + 1) * M ^ m * (y / 2) = 2 ^ L * M ^ m * (2 * (y / 2)) := by rw [pow_succ]; ring
          _ ≤ 2 ^ L * M ^ m * y := Nat.mul_le_mul_left _ (by omega)
          _ ≤ (3 * M + 1) ^ m * x₀ := ih
      · have hodd : y % 2 = 1 := by omega
        have hwt : w L = true := by dsimp [w]; simp [y, hodd]
        have hstep : shortcutStep y = (3 * y + 1) / 2 := by unfold shortcutStep; simp [hodd]
        have h2d : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
        simp only [hwt, ↓reduceIte]
        change 2 ^ (L + 1) * M ^ (m + 1) * shortcutStep y ≤ (3 * M + 1) ^ (m + 1) * x₀
        rw [hstep]
        have hlin : M * (3 * y + 1) ≤ (3 * M + 1) * y := by nlinarith
        calc
          2 ^ (L + 1) * M ^ (m + 1) * ((3 * y + 1) / 2)
              = 2 ^ L * M ^ m * (M * (2 * ((3 * y + 1) / 2))) := by
                rw [pow_succ, pow_succ]; ring
          _ = 2 ^ L * M ^ m * (M * (3 * y + 1)) := by rw [h2d]
          _ ≤ 2 ^ L * M ^ m * ((3 * M + 1) * y) := Nat.mul_le_mul_left _ hlin
          _ = (3 * M + 1) * (2 ^ L * M ^ m * y) := by ring
          _ ≤ (3 * M + 1) * ((3 * M + 1) ^ m * x₀) := Nat.mul_le_mul_left _ ih
          _ = (3 * M + 1) ^ (m + 1) * x₀ := by rw [pow_succ]; ring

/-- Every dyadic shell element `2 ^ B ≤ x₀` satisfies `3 ^ onesTotal B w ≤ iterShortcut B x₀`. -/
theorem shell_iterShortcut_ge_three_pow_ones (B x₀ : ℕ) (hx : 2 ^ B ≤ x₀) :
    3 ^ onesTotal B (fun k => (iterShortcut k x₀ % 2 == 1)) ≤ iterShortcut B x₀ := by
  let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
  obtain ⟨_hpar, hquot⟩ :=
    dvd_three_pow_mul_add_wordC_implies_parity_eq x₀ B w (iterShortcut_wordC_two_pow_dvd B x₀)
  have hmul : 2 ^ B * 3 ^ onesTotal B w ≤ 2 ^ B * iterShortcut B x₀ := by
    calc
      2 ^ B * 3 ^ onesTotal B w = 3 ^ onesTotal B w * 2 ^ B := by ring
      _ ≤ 3 ^ onesTotal B w * x₀ := Nat.mul_le_mul_left _ hx
      _ ≤ 3 ^ onesTotal B w * x₀ + wordC B w := Nat.le_add_right _ _
      _ = 2 ^ B * iterShortcut B x₀ := hquot.symm
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide) B)

/-- Carry-free `3x - 1` upper bound (`∀ L x₀, 1 ≤ x₀`):
`2 ^ L * iterMinusShortcut L x₀ ≤ 3 ^ onesTotal L w * x₀`. -/
theorem foil_minus_carry_free_upper_bound {x₀ : ℕ} (hx : 1 ≤ x₀) (L : ℕ) :
    2 ^ L * iterMinusShortcut L x₀ ≤
      3 ^ onesTotal L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) * x₀ := by
  have heq := iterMinusShortcut_wordC_eq hx L
  omega

/-! ## 4. Power-Saving Korec Exponent-Drop Theorem (`θ ∈ (log_4 3, 1)`) -/

/-- Horizon-`B` (`B = Nat.log 2 x₀`) Korec exception set in `[2, N)`: seeds `x₀` remaining at or above
`x₀ ^ θ` through every shortcut step `t ≤ Nat.log 2 x₀`. -/
noncomputable def korecHorizonExceptions (θ : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Ico 2 N).filter (fun x₀ => ∀ t : ℕ, t ≤ Nat.log 2 x₀ → (x₀ : ℝ) ^ θ ≤ (iterShortcut t x₀ : ℝ))

private lemma exists_base_shell_for_korec {θ gap c₃ : ℝ} (hθ_pos : 0 < θ) (hgap : 0 < gap)
    (hc3 : 0 < c₃) :
    ∃ B_θ : ℕ, 1 ≤ B_θ ∧ ∀ B : ℕ, B_θ ≤ B →
      Real.log 4 ≤ (B : ℝ) * (gap / 2) ∧ 1 + 1 / c₃ < (2 : ℝ) ^ (θ * (B : ℝ)) := by
  obtain ⟨K₁, hK1⟩ := exists_nat_gt (Real.log 4 / (gap / 2))
  obtain ⟨K₂, hK2⟩ := exists_nat_gt (Real.log (1 + 1 / c₃) / (θ * Real.log 2))
  refine ⟨max 1 (max K₁ K₂), le_max_left _ _, fun B hB => ?_⟩
  have hBK1 : K₁ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  have hBK2 : K₂ ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB
  have hgap2_pos : 0 < gap / 2 := by positivity
  have hlog4_lt : Real.log 4 < (B : ℝ) * (gap / 2) := by
    have hK1_le_B : (K₁ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBK1
    have h1 := mul_lt_mul_of_pos_right (lt_of_lt_of_le hK1 hK1_le_B) hgap2_pos
    rwa [div_mul_cancel₀ _ hgap2_pos.ne'] at h1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθl2_pos : 0 < θ * Real.log 2 := mul_pos hθ_pos hl2
  have hlog_pow : Real.log (1 + 1 / c₃) < (B : ℝ) * (θ * Real.log 2) := by
    have hK2_le_B : (K₂ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBK2
    have h1 := mul_lt_mul_of_pos_right (lt_of_lt_of_le hK2 hK2_le_B) hθl2_pos
    rwa [div_mul_cancel₀ _ hθl2_pos.ne'] at h1
  have hpow_eq : (2 : ℝ) ^ (θ * (B : ℝ)) = Real.exp ((B : ℝ) * (θ * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  rw [hpow_eq, ← Real.exp_log (by positivity : 0 < 1 + 1 / c₃)]
  exact ⟨hlog4_lt.le, Real.exp_lt_exp.mpr hlog_pow⟩

private lemma dyadic_shell_power_saving_for_theta {θ p_θ gap c₃ : ℝ}
    (hθ_pos : 0 < θ) (hgap : 0 < gap) (hc3 : 0 < c₃)
    (hθ_eq : θ * Real.log 2 = p_θ * Real.log 3 + gap)
    (hc3_eq : Real.log (3 + c₃) = Real.log 3 + gap / 2)
    {B : ℕ} (hlog4 : Real.log 4 ≤ (B : ℝ) * (gap / 2))
    (hc3_bd : 1 + 1 / c₃ < (2 : ℝ) ^ (θ * (B : ℝ)))
    {x₀ : ℕ} (hx_lo : 2 ^ B ≤ x₀) (hx_hi : x₀ < 2 ^ (B + 1))
    (hsurv : ∀ t : ℕ, t ≤ B → (x₀ : ℝ) ^ θ ≤ (iterShortcut t x₀ : ℝ)) :
    p_θ * (B : ℝ) ≤ (onesTotal B (fun k => (iterShortcut k x₀ % 2 == 1)) : ℝ) := by
  let M : ℕ := Nat.floor ((2 : ℝ) ^ (θ * (B : ℝ)))
  have hM_ge1 : 1 ≤ M := Nat.le_floor (Real.one_le_rpow (by norm_num) (by positivity))
  have hM_ge1_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_le_rpow : (M : ℝ) ≤ (2 : ℝ) ^ (θ * (B : ℝ)) :=
    Nat.floor_le (Real.rpow_pos_of_pos (by norm_num) _).le
  have hrpow_lt_M1 : (2 : ℝ) ^ (θ * (B : ℝ)) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1c_lt_M : 1 / c₃ < (M : ℝ) := by linarith
  have hinvM_le_c3 : 1 / (M : ℝ) ≤ c₃ := by
    have hm := mul_lt_mul_of_pos_left h1c_lt_M hc3
    rw [mul_one_div_cancel hc3.ne'] at hm
    exact (div_le_iff₀ hM_pos).mpr (by linarith)
  have hM_le_iter : ∀ t : ℕ, t ≤ B → M ≤ iterShortcut t x₀ := by
    intro t ht
    have h2B_le_x0 : (2 : ℝ) ^ (B : ℝ) ≤ (x₀ : ℝ) := by
      have hcast : ((2 ^ B : ℕ) : ℝ) = (2 : ℝ) ^ (B : ℝ) := by norm_cast
      rw [← hcast]; exact_mod_cast hx_lo
    have hpow_le : (2 : ℝ) ^ (θ * (B : ℝ)) ≤ (x₀ : ℝ) ^ θ := by
      rw [mul_comm θ (B : ℝ), Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) h2B_le_x0 hθ_pos.le
    exact_mod_cast hM_le_rpow.trans (hpow_le.trans (hsurv t ht))
  set m := onesTotal B (fun k => (iterShortcut k x₀ % 2 == 1))
  have htel_nat := floor_protected_iterShortcut_telescoping B M x₀ (fun t ht => hM_le_iter t ht.le)
  have htel_pow : 2 ^ B * M ^ (m + 1) ≤ (3 * M + 1) ^ m * x₀ := by
    calc
      2 ^ B * M ^ (m + 1) = 2 ^ B * M ^ m * M := by rw [pow_succ]; ring
      _ ≤ 2 ^ B * M ^ m * iterShortcut B x₀ := Nat.mul_le_mul_left _ (hM_le_iter B le_rfl)
      _ ≤ (3 * M + 1) ^ m * x₀ := htel_nat
  have htel_real : (2 : ℝ) ^ B * (M : ℝ) ^ (m + 1) < (3 * (M : ℝ) + 1) ^ m * (2 : ℝ) ^ (B + 1) := by
    have hnat_real : (2 : ℝ) ^ B * (M : ℝ) ^ (m + 1) ≤ (3 * (M : ℝ) + 1) ^ m * (x₀ : ℝ) := by
      exact_mod_cast htel_pow
    exact lt_of_le_of_lt hnat_real (mul_lt_mul_of_pos_left (by exact_mod_cast hx_hi) (by positivity))
  have hcancel : (M : ℝ) ≤ 2 * (3 + 1 / (M : ℝ)) ^ m := by
    have hrew_l : (2 : ℝ) ^ B * (M : ℝ) ^ (m + 1) = ((2 : ℝ) ^ B * (M : ℝ) ^ m) * (M : ℝ) := by
      rw [pow_succ]; ring
    have hrew_r : (3 * (M : ℝ) + 1) ^ m * (2 : ℝ) ^ (B + 1) =
        ((2 : ℝ) ^ B * (M : ℝ) ^ m) * (2 * (3 + 1 / (M : ℝ)) ^ m) := by
      have hdiv_eq : (3 * (M : ℝ) + 1) = (M : ℝ) * (3 + 1 / (M : ℝ)) := by field_simp [hM_pos.ne']
      rw [hdiv_eq, mul_pow, pow_succ]; ring
    rw [hrew_l, hrew_r] at htel_real
    exact (lt_of_mul_lt_mul_left htel_real (by positivity)).le
  have hc3_pow : (3 + 1 / (M : ℝ)) ^ m ≤ (3 + c₃) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  have hrpow_le_c3 : (2 : ℝ) ^ (θ * (B : ℝ)) ≤ 4 * (3 + c₃) ^ m := by
    have hrpow_2M : (2 : ℝ) ^ (θ * (B : ℝ)) ≤ 2 * (M : ℝ) := by linarith
    calc
      (2 : ℝ) ^ (θ * (B : ℝ)) ≤ 2 * (M : ℝ) := hrpow_2M
      _ ≤ 2 * (2 * (3 + 1 / (M : ℝ)) ^ m) := by linarith
      _ ≤ 2 * (2 * (3 + c₃) ^ m) := by gcongr
      _ = 4 * (3 + c₃) ^ m := by ring
  have hlog_bd := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hrpow_le_c3
  rw [Real.log_rpow (by norm_num), Real.log_mul (by norm_num) (by positivity), Real.log_pow, hc3_eq] at hlog_bd
  have hm_le_B : (m : ℝ) ≤ (B : ℝ) := by
    have hm_nat : m ≤ B := (Finset.card_filter_le _ _).trans (by simp [Finset.card_range])
    exact_mod_cast hm_nat
  have hmgap : (m : ℝ) * (gap / 2) ≤ (B : ℝ) * (gap / 2) :=
    mul_le_mul_of_nonneg_right hm_le_B (by positivity)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul_eq : θ * (B : ℝ) * Real.log 2 = p_θ * (B : ℝ) * Real.log 3 + (B : ℝ) * gap := by
    calc θ * (B : ℝ) * Real.log 2 = (B : ℝ) * (θ * Real.log 2) := by ring
      _ = (B : ℝ) * (p_θ * Real.log 3 + gap) := by rw [hθ_eq]
      _ = p_θ * (B : ℝ) * Real.log 3 + (B : ℝ) * gap := by ring
  have hrhs_expand : (m : ℝ) * (Real.log 3 + gap / 2) = (m : ℝ) * Real.log 3 + (m : ℝ) * (gap / 2) := by ring
  exact le_of_mul_le_mul_right (by linarith : p_θ * (B : ℝ) * Real.log 3 ≤ (m : ℝ) * Real.log 3) hl3

/-- **Power-Saving Korec Exponent-Drop Theorem (`θ ∈ (log_4 3, 1)`):**
For every `θ` with `Real.log 3 / (2 * Real.log 2) < θ < 1`, there exist `δ ∈ (0, 1)` and `C_θ > 0`
such that `korecHorizonExceptions θ N` has cardinality at most `C_θ * N ^ (1 - δ)` for all
`N ≥ 2` and natural density `0`. -/
theorem korec_horizon_power_saving_and_density_zero {θ : ℝ}
    (hθ_lo : Real.log 3 / (2 * Real.log 2) < θ) (hθ_hi : θ < 1) :
    ∃ δ C_θ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C_θ ∧
      (∀ N : ℕ, 2 ≤ N → ((korecHorizonExceptions θ N).card : ℝ) ≤ C_θ * (N : ℝ) ^ (1 - δ)) ∧
      Filter.Tendsto (fun N : ℕ => ((korecHorizonExceptions θ N).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hratio_pos : 0 < Real.log 2 / Real.log 3 := div_pos hl2 hl3
  let q_θ : ℝ := θ * (Real.log 2 / Real.log 3)
  have hq_lo : 1 / 2 < q_θ := by
    dsimp [q_θ]
    have hmul := mul_lt_mul_of_pos_right hθ_lo hratio_pos
    have hcancel : (Real.log 3 / (2 * Real.log 2)) * (Real.log 2 / Real.log 3) = 1 / 2 := by
      field_simp [hl2.ne', hl3.ne']
    linarith
  have hq_hi : q_θ < 1 := by
    dsimp [q_θ]
    have hmul := mul_lt_mul_of_pos_right hθ_hi hratio_pos
    have hlt1 : Real.log 2 / Real.log 3 < 1 := log2_div_log3_lt_one
    linarith
  let p_θ : ℝ := (1 / 2 + q_θ) / 2
  have hp1 : 1 / 2 < p_θ := by dsimp [p_θ]; linarith
  have hpq : p_θ < q_θ := by dsimp [p_θ]; linarith
  have hp2 : p_θ < 1 := by linarith
  have hθ_pos : 0 < θ := lt_trans (by positivity) hθ_lo
  let gap : ℝ := θ * Real.log 2 - p_θ * Real.log 3
  have hq_l3 : q_θ * Real.log 3 = θ * Real.log 2 := by dsimp [q_θ]; field_simp [hl3.ne']
  have hgap : 0 < gap := by
    have h1 : p_θ * Real.log 3 < q_θ * Real.log 3 := mul_lt_mul_of_pos_right hpq hl3
    dsimp [gap]; linarith
  let c₃ : ℝ := Real.exp (Real.log 3 + gap / 2) - 3
  have hc3 : 0 < c₃ := by
    dsimp [c₃]
    have hexp : (3 : ℝ) < Real.exp (Real.log 3 + gap / 2) := by
      calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
        _ < Real.exp (Real.log 3 + gap / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hc3_eq : Real.log (3 + c₃) = Real.log 3 + gap / 2 := by
    dsimp [c₃]
    rw [show 3 + (Real.exp (Real.log 3 + gap / 2) - 3) = Real.exp (Real.log 3 + gap / 2) by ring,
      Real.log_exp]
  obtain ⟨B_θ, _hBθ_1, hBθ⟩ := exists_base_shell_for_korec hθ_pos hgap hc3
  let σ : ℝ := binaryEntropy p_θ
  have hσ_lt1 : σ < 1 := binaryEntropy_lt_one_of_mem_Ioo hp1 hp2
  have hσ_pos : 0 < σ := by
    dsimp [σ, binaryEntropy]
    have hlp : Real.log p_θ < 0 := Real.log_neg (by linarith) hp2
    have hlq : Real.log (1 - p_θ) < 0 := Real.log_neg (by linarith) (by linarith)
    exact div_pos (by nlinarith) hl2
  let δ : ℝ := 1 - σ
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith
  have h1d_eq : 1 - δ = σ := by dsimp [δ]; ring
  have hshell_card : ∀ B : ℕ, B_θ ≤ B →
      (((Finset.Ico (2 ^ B) (2 ^ (B + 1))).filter
        (fun x₀ => ∀ t : ℕ, t ≤ Nat.log 2 x₀ → (x₀ : ℝ) ^ θ ≤ (iterShortcut t x₀ : ℝ))).card : ℝ) ≤
        (2 : ℝ) ^ (σ * (B : ℝ)) := by
    intro B hB
    have hBθ_B := hBθ B hB
    let F_sh := (Finset.Ico (2 ^ B) (2 ^ (B + 1))).filter
      (fun x₀ => ∀ t : ℕ, t ≤ Nat.log 2 x₀ → (x₀ : ℝ) ^ θ ≤ (iterShortcut t x₀ : ℝ))
    let P_hi : (Fin B → Bool) → Prop :=
      fun w => p_θ * (B : ℝ) ≤ ((Finset.univ.filter (fun i : Fin B => w i = true)).card : ℝ)
    let F_par := (Finset.Ico (2 ^ B) (2 ^ (B + 1))).filter
      (fun x₀ => P_hi (fun i => (iterShortcut i.1 x₀ % 2 == 1)))
    have hsub_sh : F_sh ⊆ F_par := by
      intro x₀ hx₀
      rcases Finset.mem_filter.mp hx₀ with ⟨hx_ico, hsurv⟩
      rcases Finset.mem_Ico.mp hx_ico with ⟨hx_lo, hx_hi⟩
      have hx_ne : x₀ ≠ 0 := by
        have hpos : 0 < 2 ^ B := pow_pos (by decide) B
        omega
      have hlog_eq : Nat.log 2 x₀ = B :=
        le_antisymm (by have := Nat.log_lt_of_lt_pow hx_ne hx_hi; omega)
          (Nat.le_log_of_pow_le (by decide) hx_lo)
      have hp_le := dyadic_shell_power_saving_for_theta (p_θ := p_θ) hθ_pos hgap hc3
        (by dsimp [gap]; ring) hc3_eq hBθ_B.1 hBθ_B.2 hx_lo hx_hi (by simpa [hlog_eq] using hsurv)
      refine Finset.mem_filter.mpr ⟨hx_ico, ?_⟩
      change p_θ * (B : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin B => (iterShortcut i.1 x₀ % 2 == 1) = true)).card : ℝ)
      rw [card_fin_filter_orbit_odd_eq_onesTotal]; exact hp_le
    have hpar_eq : F_par.card = (Finset.univ.filter P_hi).card := by
      dsimp [F_par]
      rw [← show 2 ^ B + 2 ^ B = 2 ^ (B + 1) by rw [pow_succ]; ring]
      exact shell_parity_card_filter_eq (2 ^ B) B P_hi
    have hpar_real : (F_par.card : ℝ) ≤ (2 : ℝ) ^ (σ * (B : ℝ)) := by
      rw [hpar_eq]; exact bool_words_high_ones_card_le (K := B) hp1 hp2
    exact (by exact_mod_cast Finset.card_le_card hsub_sh : (F_sh.card : ℝ) ≤ (F_par.card : ℝ)).trans hpar_real
  let q : ℝ := (2 : ℝ) ^ σ
  have hq_sub_pos : 0 < q - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hσ_pos)
  let X_box : ℕ := 2 ^ B_θ
  let C_geom : ℝ := q / (q - 1)
  let C_θ : ℝ := (X_box : ℝ) + C_geom
  have hCgeom_pos : 0 < C_geom := div_pos (by positivity) hq_sub_pos
  have hCθ_pos : 0 < C_θ := by positivity
  have hN_bound : ∀ N : ℕ, 2 ≤ N → ((korecHorizonExceptions θ N).card : ℝ) ≤ C_θ * (N : ℝ) ^ (1 - δ) := by
    intro N hN
    let K₀ := Nat.log 2 N
    let shellFilt : ℕ → Finset ℕ := fun b =>
      (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter
        (fun x₀ => ∀ t : ℕ, t ≤ Nat.log 2 x₀ → (x₀ : ℝ) ^ θ ≤ (iterShortcut t x₀ : ℝ))
    have hsub : korecHorizonExceptions θ N ⊆
        Finset.Ico 2 X_box ∪ (Finset.Icc B_θ K₀).biUnion shellFilt := by
      intro x₀ hx₀
      rcases Finset.mem_filter.mp hx₀ with ⟨hx_ico, hsurv⟩
      rcases Finset.mem_Ico.mp hx_ico with ⟨hx2, hxN⟩
      by_cases hsmall : x₀ < X_box
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hx2, hsmall⟩)
      · have hx_ge : 2 ^ B_θ ≤ x₀ := not_lt.mp hsmall
        have hx_ne : x₀ ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by omega) hx2)
        let b := Nat.log 2 x₀
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨b, Finset.mem_Icc.mpr ⟨Nat.le_log_of_pow_le (by decide) hx_ge,
            Nat.log_mono_right hxN.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
              ⟨Nat.pow_log_le_self 2 hx_ne, Nat.lt_pow_succ_log_self (by decide) x₀⟩, hsurv⟩⟩)
    have hcard_union : (korecHorizonExceptions θ N).card ≤
        X_box + ∑ b ∈ Finset.Icc B_θ K₀, (shellFilt b).card := by
      calc
        (korecHorizonExceptions θ N).card
            ≤ (Finset.Ico 2 X_box ∪ (Finset.Icc B_θ K₀).biUnion shellFilt).card :=
              Finset.card_le_card hsub
        _ ≤ (Finset.Ico 2 X_box).card + ((Finset.Icc B_θ K₀).biUnion shellFilt).card :=
              Finset.card_union_le _ _
        _ ≤ X_box + ∑ b ∈ Finset.Icc B_θ K₀, (shellFilt b).card := by
              have h3 : (Finset.Ico 2 X_box).card ≤ X_box := by
                rw [Nat.card_Ico]; exact Nat.sub_le X_box 2
              exact Nat.add_le_add h3 Finset.card_biUnion_le
    have hreal_union : ((korecHorizonExceptions θ N).card : ℝ) ≤ (X_box : ℝ) + ∑ b ∈ Finset.Icc B_θ K₀, q ^ b := by
      have h1 : ((korecHorizonExceptions θ N).card : ℝ) ≤
          (X_box : ℝ) + ∑ b ∈ Finset.Icc B_θ K₀, ((shellFilt b).card : ℝ) := by
        exact_mod_cast hcard_union
      refine h1.trans (add_le_add_right (Finset.sum_le_sum fun b hb => ?_) _)
      have hqb_eq : q ^ b = (2 : ℝ) ^ (σ * (b : ℝ)) := by
        dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ σ) b, ← Real.rpow_mul (by norm_num)]
      rw [hqb_eq]
      exact hshell_card b (Finset.mem_Icc.mp hb).1
    have hsum_range : ∑ b ∈ Finset.Icc B_θ K₀, q ^ b ≤ ∑ b ∈ Finset.range (K₀ + 1), q ^ b :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun b hb => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hb).2; omega))
        (fun _ _ _ => by positivity)
    have hgeom : ∑ b ∈ Finset.range (K₀ + 1), q ^ b = (q ^ (K₀ + 1) - 1) / (q - 1) :=
      (eq_div_iff hq_sub_pos.ne').mpr (geom_sum_mul q (K₀ + 1))
    have hgeom_ub : (q ^ (K₀ + 1) - 1) / (q - 1) ≤ C_geom * q ^ K₀ := by
      dsimp [C_geom]; rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hq_sub_pos.le
      rw [pow_succ']; linarith
    have hqK_le_N : q ^ K₀ ≤ (N : ℝ) ^ (1 - δ) := by
      have h2K_real : (2 : ℝ) ^ K₀ ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      have hqK_eq : q ^ K₀ = ((2 : ℝ) ^ K₀) ^ σ := by
        dsimp [q]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ σ) K₀, ← Real.rpow_natCast (2 : ℝ) K₀,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hqK_eq, h1d_eq]
      exact Real.rpow_le_rpow (by positivity) h2K_real hσ_pos.le
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_pow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - δ) := Real.one_le_rpow hN1 (by linarith)
    have hX_mul : (X_box : ℝ) ≤ (X_box : ℝ) * (N : ℝ) ^ (1 - δ) := by nlinarith
    have hc1 : C_geom * q ^ K₀ ≤ C_geom * (N : ℝ) ^ (1 - δ) :=
      mul_le_mul_of_nonneg_left hqK_le_N hCgeom_pos.le
    calc
      ((korecHorizonExceptions θ N).card : ℝ) ≤ (X_box : ℝ) + ∑ b ∈ Finset.Icc B_θ K₀, q ^ b := hreal_union
      _ ≤ (X_box : ℝ) + ∑ b ∈ Finset.range (K₀ + 1), q ^ b := by linarith
      _ = (X_box : ℝ) + (q ^ (K₀ + 1) - 1) / (q - 1) := by rw [hgeom]
      _ ≤ (X_box : ℝ) + C_geom * q ^ K₀ := by linarith
      _ ≤ (X_box : ℝ) * (N : ℝ) ^ (1 - δ) + C_geom * (N : ℝ) ^ (1 - δ) := by linarith
      _ = C_θ * (N : ℝ) ^ (1 - δ) := by dsimp [C_θ]; ring
  refine ⟨δ, C_θ, hδ_pos, hδ_lt1, hCθ_pos, hN_bound, ?_⟩
  have htend_rpow : Filter.Tendsto (fun N : ℕ => C_θ * (N : ℝ) ^ (-δ)) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
    rw [← mul_zero C_θ]
    exact h2.const_mul C_θ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rpow
    (Filter.eventually_atTop.mpr ⟨2, fun N _ => by positivity⟩)
    (Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  calc
    ((korecHorizonExceptions θ N).card : ℝ) / (N : ℝ)
        ≤ (C_θ * (N : ℝ) ^ (1 - δ)) / (N : ℝ) := div_le_div_of_nonneg_right (hN_bound N hN) hN_pos.le
    _ = C_θ * ((N : ℝ) ^ (1 - δ) * (N : ℝ) ^ (-1 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg hN_pos.le, Real.rpow_one]; ring
    _ = C_θ * (N : ℝ) ^ (-δ) := by rw [← Real.rpow_add hN_pos]; congr 2; ring

/-! ## 5. Sharp Horizon-`B` Phase Transition at `θ_c = log 3 / (2 * log 2)` -/

/-- Exact midpoint & sub-critical horizon-`B` phase transition at `θ_c = log 3 / (2 * log 2)`:
1. At the exact midpoint (`∀ B ≥ 1`), at least half of `[2 ^ B, 2 ^ (B + 1))` obeys
   `3 ^ B ≤ (iterShortcut B x₀) ^ 2`.
2. For every `0 < θ < log 3 / (2 * log 2)`, there exist `η > 0`, `B₀ : ℕ` such that strictly more
   than `(1 - 2 ^ (-η * B)) * 2 ^ B` elements of `[2 ^ B, 2 ^ (B + 1))` obey `x₀ ^ θ < iterShortcut B x₀`
   for all `B ≥ B₀`. -/
theorem korec_horizon_critical_and_subcritical_survival :
    (∀ B : ℕ, 1 ≤ B →
      2 ^ B ≤ 2 * (((Finset.Ico (2 ^ B) (2 ^ (B + 1)) : Finset ℕ).filter
        (fun x₀ => 3 ^ B ≤ iterShortcut B x₀ ^ 2))).card) ∧
    (∀ θ : ℝ, 0 < θ → θ < Real.log 3 / (2 * Real.log 2) →
      ∃ η : ℝ, 0 < η ∧ ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B →
        (1 - (2 : ℝ) ^ (-η * (B : ℝ))) * (2 : ℝ) ^ B <
          ((((Finset.Ico (2 ^ B) (2 ^ (B + 1)) : Finset ℕ).filter
            (fun x₀ : ℕ => (x₀ : ℝ) ^ θ < (iterShortcut B x₀ : ℝ)))).card : ℝ)) := by
  refine ⟨fun B _hB => ?_, fun θ hθ_pos hθ_lt => ?_⟩
  · let P_mid : (Fin B → Bool) → Prop :=
      fun w => B ≤ 2 * (Finset.univ.filter (fun i : Fin B => w i = true)).card
    let F_mid := (Finset.Ico (2 ^ B) (2 ^ (B + 1)) : Finset ℕ).filter
      (fun x₀ => 3 ^ B ≤ iterShortcut B x₀ ^ 2)
    let F_par := (Finset.Ico (2 ^ B) (2 ^ (B + 1)) : Finset ℕ).filter
      (fun x₀ => P_mid (fun i => (iterShortcut i.1 x₀ % 2 == 1)))
    have hsub_mid : F_par ⊆ F_mid := by
      intro x₀ hx₀
      rcases Finset.mem_filter.mp hx₀ with ⟨hx_ico, hP⟩
      refine Finset.mem_filter.mpr ⟨hx_ico, ?_⟩
      change B ≤ 2 * (Finset.univ.filter (fun i : Fin B => (iterShortcut i.1 x₀ % 2 == 1) = true)).card at hP
      rw [card_fin_filter_orbit_odd_eq_onesTotal] at hP
      set m := onesTotal B (fun k => (iterShortcut k x₀ % 2 == 1))
      have h3m_le : 3 ^ B ≤ (3 ^ m) ^ 2 := by
        rw [← pow_mul, mul_comm m 2]; exact Nat.pow_le_pow_right (by decide) hP
      exact h3m_le.trans (Nat.pow_le_pow_left
        (shell_iterShortcut_ge_three_pow_ones B x₀ (Finset.mem_Ico.mp hx_ico).1) 2)
    have hpar_eq : F_par.card = (Finset.univ.filter P_mid).card := by
      dsimp [F_par]
      rw [← show 2 ^ B + 2 ^ B = 2 ^ (B + 1) by rw [pow_succ]; ring]
      exact shell_parity_card_filter_eq (2 ^ B) B P_mid
    let W_mid := (Finset.univ : Finset (Fin B → Bool)).filter P_mid
    let comp : (Fin B → Bool) → (Fin B → Bool) := fun w i => !w i
    have hcover : (Finset.univ : Finset (Fin B → Bool)) ⊆ W_mid ∪ W_mid.image comp := by
      intro w _
      by_cases hw : w ∈ W_mid
      · exact Finset.mem_union_left _ hw
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨comp w, ?_, by ext i; simp [comp]⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hw_not : ¬ B ≤ 2 * (Finset.univ.filter (fun i : Fin B => w i = true)).card :=
          fun hm => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        have hsum := card_filter_comp_eq_sub w
        change B ≤ 2 * (Finset.univ.filter (fun i : Fin B => (!w i) = true)).card
        omega
    have h2B_W : 2 ^ B ≤ 2 * W_mid.card := by
      have hcard1 := Finset.card_le_card hcover
      have hcard2 := Finset.card_union_le W_mid (W_mid.image comp)
      have hcard3 := Finset.card_image_le (s := W_mid) (f := comp)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard1
      omega
    have hle_mid := Finset.card_le_card hsub_mid
    rw [hpar_eq] at hle_mid
    exact h2B_W.trans (Nat.mul_le_mul_left 2 hle_mid)
  · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hratio_pos : 0 < Real.log 2 / Real.log 3 := div_pos hl2 hl3
    have hθ_ratio_lt : θ * (Real.log 2 / Real.log 3) < 1 / 2 := by
      have hmul := mul_lt_mul_of_pos_right hθ_lt hratio_pos
      have hcancel : (Real.log 3 / (2 * Real.log 2)) * (Real.log 2 / Real.log 3) = 1 / 2 := by
        field_simp [hl2.ne', hl3.ne']
      linarith
    let q_θ : ℝ := (θ * (Real.log 2 / Real.log 3) + 1 / 2) / 2
    have hq_lo : θ * (Real.log 2 / Real.log 3) < q_θ := by dsimp [q_θ]; linarith
    have hq_pos : 0 < q_θ := by
      have h1 : 0 < θ * (Real.log 2 / Real.log 3) := mul_pos hθ_pos hratio_pos
      linarith
    have hq_half : q_θ < 1 / 2 := by dsimp [q_θ]; linarith
    let η : ℝ := (1 - binaryEntropy (1 - q_θ)) / 2
    have hη_pos : 0 < η := by
      dsimp [η]
      linarith [binaryEntropy_lt_one_of_mem_Ioo (by linarith : 1 / 2 < 1 - q_θ) (by linarith : 1 - q_θ < 1)]
    have hgap_pos : 0 < q_θ * Real.log 3 - θ * Real.log 2 := by
      have hmul := mul_lt_mul_of_pos_right hq_lo hl3
      have hcancel : θ * (Real.log 2 / Real.log 3) * Real.log 3 = θ * Real.log 2 := by
        field_simp [hl3.ne']
      linarith
    obtain ⟨B₀, hB0⟩ := exists_nat_gt ((θ * Real.log 2) / (q_θ * Real.log 3 - θ * Real.log 2))
    refine ⟨η, hη_pos, max 1 B₀, le_max_left _ _, fun B hB => ?_⟩
    have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
    have hθ_B_lt : θ * ((B : ℝ) + 1) * Real.log 2 < q_θ * (B : ℝ) * Real.log 3 := by
      have hB_gt : (θ * Real.log 2) / (q_θ * Real.log 3 - θ * Real.log 2) < (B : ℝ) :=
        lt_of_lt_of_le hB0 (by exact_mod_cast (le_trans (le_max_right _ _) hB))
      have h1 := mul_lt_mul_of_pos_right hB_gt hgap_pos
      rw [div_mul_cancel₀ _ hgap_pos.ne'] at h1
      linarith
    let F_good := (Finset.Ico (2 ^ B) (2 ^ (B + 1)) : Finset ℕ).filter
      (fun x₀ : ℕ => (x₀ : ℝ) ^ θ < (iterShortcut B x₀ : ℝ))
    let P_lo : (Fin B → Bool) → Prop :=
      fun w => ((Finset.univ.filter (fun i : Fin B => w i = true)).card : ℝ) ≤ q_θ * (B : ℝ)
    let P_hi : (Fin B → Bool) → Prop :=
      fun w => q_θ * (B : ℝ) < ((Finset.univ.filter (fun i : Fin B => w i = true)).card : ℝ)
    let F_hi := (Finset.Ico (2 ^ B) (2 ^ (B + 1)) : Finset ℕ).filter
      (fun x₀ => P_hi (fun i => (iterShortcut i.1 x₀ % 2 == 1)))
    let F_lo := (Finset.Ico (2 ^ B) (2 ^ (B + 1)) : Finset ℕ).filter
      (fun x₀ => P_lo (fun i => (iterShortcut i.1 x₀ % 2 == 1)))
    have hsub_good : F_hi ⊆ F_good := by
      intro x₀ hx₀
      rcases Finset.mem_filter.mp hx₀ with ⟨hx_ico, hP⟩
      rcases Finset.mem_Ico.mp hx_ico with ⟨hx_lo, hx_hi⟩
      refine Finset.mem_filter.mpr ⟨hx_ico, ?_⟩
      change q_θ * (B : ℝ) <
        ((Finset.univ.filter (fun i : Fin B => (iterShortcut i.1 x₀ % 2 == 1) = true)).card : ℝ) at hP
      rw [card_fin_filter_orbit_odd_eq_onesTotal] at hP
      set m := onesTotal B (fun k => (iterShortcut k x₀ % 2 == 1))
      have hx_lt_rpow : (x₀ : ℝ) ^ θ < (2 : ℝ) ^ (θ * ((B : ℝ) + 1)) := by
        have hcast : ((2 ^ (B + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((B : ℝ) + 1) := by norm_cast
        have hx_real : (x₀ : ℝ) < (2 : ℝ) ^ ((B : ℝ) + 1) := hcast ▸ (by exact_mod_cast hx_hi)
        have hr1 := Real.rpow_lt_rpow (Nat.cast_nonneg x₀) hx_real hθ_pos
        rwa [← Real.rpow_mul (by norm_num), mul_comm ((B : ℝ) + 1) θ] at hr1
      have hrpow_lt_3m : (2 : ℝ) ^ (θ * ((B : ℝ) + 1)) < (3 : ℝ) ^ (m : ℝ) := by
        have hm_l3 : θ * ((B : ℝ) + 1) * Real.log 2 < (m : ℝ) * Real.log 3 :=
          lt_trans hθ_B_lt (mul_lt_mul_of_pos_right hP hl3)
        rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num)]
        exact Real.exp_lt_exp.mpr (by linarith)
      have h3m_le_step : (3 : ℝ) ^ (m : ℝ) ≤ (iterShortcut B x₀ : ℝ) := by
        have hcast : ((3 ^ m : ℕ) : ℝ) = (3 : ℝ) ^ (m : ℝ) := by norm_cast
        rw [← hcast]
        exact_mod_cast shell_iterShortcut_ge_three_pow_ones B x₀ hx_lo
      exact lt_of_lt_of_le (hx_lt_rpow.trans hrpow_lt_3m) h3m_le_step
    have hsplit_card : F_lo.card + F_hi.card = 2 ^ B := by
      have hpart : F_lo ∪ F_hi = Finset.Ico (2 ^ B) (2 ^ (B + 1)) := by
        ext x₀
        simp only [F_lo, F_hi, P_lo, P_hi, Finset.mem_union, Finset.mem_filter]
        refine ⟨by rintro (h | h) <;> exact h.1, fun hx => ?_⟩
        rcases le_or_gt
          ((Finset.univ.filter (fun i : Fin B => (iterShortcut i.1 x₀ % 2 == 1) = true)).card : ℝ)
          (q_θ * (B : ℝ)) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      have hdisj : Disjoint F_lo F_hi := by
        rw [Finset.disjoint_left]
        intro x₀ h1 h2
        have hp1 := (Finset.mem_filter.mp h1).2
        have hp2 := (Finset.mem_filter.mp h2).2
        dsimp [P_lo, P_hi] at hp1 hp2
        linarith
      have hcu := Finset.card_union_of_disjoint hdisj
      rw [hpart, Nat.card_Ico, show 2 ^ (B + 1) - 2 ^ B = 2 ^ B by rw [pow_succ]; omega] at hcu
      exact hcu.symm
    have hlo_eq : F_lo.card = (Finset.univ.filter P_lo).card := by
      dsimp [F_lo]
      rw [← show 2 ^ B + 2 ^ B = 2 ^ (B + 1) by rw [pow_succ]; ring]
      exact shell_parity_card_filter_eq (2 ^ B) B P_lo
    have hlo_le : (F_lo.card : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy (1 - q_θ) * (B : ℝ)) := by
      rw [hlo_eq]; exact bool_words_low_ones_card_le (K := B) hq_pos hq_half
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have hstrict_lt : (2 : ℝ) ^ (binaryEntropy (1 - q_θ) * (B : ℝ)) < (2 : ℝ) ^ ((1 - η) * (B : ℝ)) := by
      rw [show binaryEntropy (1 - q_θ) = 1 - 2 * η by dsimp [η]; ring]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
    have h2B_split : (1 - (2 : ℝ) ^ (-η * (B : ℝ))) * (2 : ℝ) ^ B =
        (2 : ℝ) ^ B - (2 : ℝ) ^ ((1 - η) * (B : ℝ)) := by
      have hcast : (2 : ℝ) ^ B = (2 : ℝ) ^ (B : ℝ) := by norm_cast
      rw [hcast, sub_mul, one_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2; ring
    have hhi_le_good : (F_hi.card : ℝ) ≤ (F_good.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_good
    have hsum_real : (F_lo.card : ℝ) + (F_hi.card : ℝ) = (2 : ℝ) ^ B := by
      exact_mod_cast hsplit_card
    linarith [hlo_le.trans_lt hstrict_lt]

/-- **Principal Declaration `#571` (`KorecPowerSavingAndPhaseTransitionCore`):**
Zero-premise unconditional theorem unifying:
1. Exact `2`-adic shell-to-hypercube parity bijection `[a₀, a₀ + 2 ^ B) ≃ (Fin B → Bool)`.
2. Pure-`ℕ` floor-protected multiplicative telescoping `2 ^ L * M ^ m * T^L(x₀) ≤ (3 * M + 1) ^ m * x₀`,
   shell lower bound `3 ^ m ≤ T^B(x₀)`, and `3x - 1` carry-free upper bound `2 ^ L * T_-^L(x₀) ≤ 3 ^ m * x₀`.
3. Power-saving Korec exponent-drop bound (`O(N ^ (1 - δ))`, natural density `0`) for every
   `θ ∈ (Real.log 3 / (2 * Real.log 2), 1)`.
4. Sharp horizon-`B` phase transition across `θ_c = Real.log 3 / (2 * Real.log 2)` (midpoint
   `3 ^ B ≤ (T^B(x₀)) ^ 2` survival `≥ 2 ^ (B - 1)` vs. `> (1 - 2 ^ (-η * B)) * 2 ^ B`
   sub-critical survival). -/
theorem korec_power_saving_exponent_drop_and_phase_transition :
    (∀ a₀ B : ℕ, ∀ w : Fin B → Bool,
      ∃! x₀ : ℕ, x₀ ∈ Finset.Ico a₀ (a₀ + 2 ^ B) ∧
        ∀ i : Fin B, (iterShortcut i.1 x₀ % 2 == 1) = w i) ∧
    ((∀ L M x₀ : ℕ, (∀ t : ℕ, t < L → M ≤ iterShortcut t x₀) →
        2 ^ L * M ^ onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) * iterShortcut L x₀ ≤
          (3 * M + 1) ^ onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) * x₀) ∧
      (∀ B x₀ : ℕ, 2 ^ B ≤ x₀ →
        3 ^ onesTotal B (fun k => (iterShortcut k x₀ % 2 == 1)) ≤ iterShortcut B x₀) ∧
      (∀ L x₀ : ℕ, 1 ≤ x₀ →
        2 ^ L * iterMinusShortcut L x₀ ≤
          3 ^ onesTotal L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) * x₀)) ∧
    (∀ θ : ℝ, Real.log 3 / (2 * Real.log 2) < θ → θ < 1 →
      ∃ δ C_θ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C_θ ∧
        (∀ N : ℕ, 2 ≤ N → ((korecHorizonExceptions θ N).card : ℝ) ≤ C_θ * (N : ℝ) ^ (1 - δ)) ∧
        Filter.Tendsto (fun N : ℕ => ((korecHorizonExceptions θ N).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds 0)) ∧
    ((∀ B : ℕ, 1 ≤ B →
        2 ^ B ≤ 2 * (((Finset.Ico (2 ^ B) (2 ^ (B + 1)) : Finset ℕ).filter
          (fun x₀ => 3 ^ B ≤ iterShortcut B x₀ ^ 2))).card) ∧
      (∀ θ : ℝ, 0 < θ → θ < Real.log 3 / (2 * Real.log 2) →
        ∃ η : ℝ, 0 < η ∧ ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B →
          (1 - (2 : ℝ) ^ (-η * (B : ℝ))) * (2 : ℝ) ^ B <
            ((((Finset.Ico (2 ^ B) (2 ^ (B + 1)) : Finset ℕ).filter
              (fun x₀ : ℕ => (x₀ : ℝ) ^ θ < (iterShortcut B x₀ : ℝ)))).card : ℝ))) :=
  ⟨shell_parity_word_exists_unique,
   ⟨floor_protected_iterShortcut_telescoping,
    shell_iterShortcut_ge_three_pow_ones,
    fun L _x₀ hx => foil_minus_carry_free_upper_bound hx L⟩,
   fun _θ hlo hhi => korec_horizon_power_saving_and_density_zero hlo hhi,
   korec_horizon_critical_and_subcritical_survival⟩

end CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore

-- APAF Bioinformatics | KorecPowerSavingAndPhaseTransitionCore.lean | Approved | 2026-12-18
