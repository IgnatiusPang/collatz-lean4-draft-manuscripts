/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore

/-!
# Positive-Offset Cycle Ballot-Exit & `Foil 1d` Coupling Base (`#594` Base)

Foundational module supporting `PositiveOffsetCycleExitAndResidueDictionaryCore.lean` (`#594`).
Proves Sections 0--2 unconditionally (`0` premises):

0. Additive iteration/popcount laws and the unshifted `3x + c` block equation.
1. Opposite-sign periodic cycle-slope dichotomy (`3^m < 2^S` for `c > 0`, `2^S < 3^m` for `c < 0`)
   and constructive `ℕ` finite strict-ballot exit bound `L_exit = t₀ + 3^(m₀ + m_cyc) * S`.
2. Coupled `(x₀ + c)` shifted-state polynomial tube vs. the `Foil 1d` all-`1` witness (`x₀ = 1`,
   `c_L = 2^L - 1`).
-/

namespace CollatzAnalytic.PositiveOffsetCycleExitAndFoil1dBase

open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.RationalGhostTopologicalDensityCore
open CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore
open CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore

/-! ## 0. Shared Offset Iteration & Unshifted Block Identity -/

/-- Additive composition law for `iterOffsetShortcut`. -/
lemma iterOffsetShortcut_add (c : ℤ) (a b : ℕ) (x : ℤ) :
    iterOffsetShortcut c (a + b) x = iterOffsetShortcut c b (iterOffsetShortcut c a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [← Nat.add_assoc, iterOffsetShortcut, iterOffsetShortcut, ih]

/-- Additive splitting of `onesTotal` across concatenated intervals. -/
lemma onesTotal_add (a b : ℕ) (w : ℕ → Bool) :
    onesTotal (a + b) w = onesTotal a w + onesTotal b (fun k => w (a + k)) := by
  induction b with
  | zero => simp [onesTotal]
  | succ b ih =>
      rw [← Nat.add_assoc, onesTotal_succ, onesTotal_succ, ih]
      split_ifs <;> omega

/-- Unshifted `3x + c` block equation derived from `#580`'s shifted-defect identity and
`wordC + 2^L = 3^m + zeroWordC`. -/
theorem iterOffsetShortcut_unshifted_block_eq {c : ℤ} (hc : c % 2 = 1) (L : ℕ) (x₀ : ℤ) :
    (2 : ℤ) ^ L * iterOffsetShortcut c L x₀ =
      (3 : ℤ) ^ onesTotal L (offsetWord c x₀) * x₀ + c * (wordC L (offsetWord c x₀) : ℤ) := by
  set w := offsetWord c x₀
  set m := onesTotal L w
  have hshift := iterOffsetShortcut_add_offset_block_eq hc L x₀
  have hbal_nat : wordC L w + 2 ^ L = 3 ^ m + zeroWordC L w :=
    wordC_add_two_pow_eq_three_pow_add_zeroWordC L w
  have hbal : (wordC L w : ℤ) + (2 : ℤ) ^ L = (3 : ℤ) ^ m + (zeroWordC L w : ℤ) := by
    exact_mod_cast hbal_nat
  have hcmul : c * ((wordC L w : ℤ) + (2 : ℤ) ^ L) = c * ((3 : ℤ) ^ m + (zeroWordC L w : ℤ)) :=
    congrArg (fun t : ℤ => c * t) hbal
  change (2 : ℤ) ^ L * (iterOffsetShortcut c L x₀ + c) =
    (3 : ℤ) ^ m * (x₀ + c) + c * (zeroWordC L w : ℤ) at hshift
  linarith

/-! ## 1. Positive-Offset Cycle Subcriticality & Constructive Finite Ballot-Exit Bound -/

/-- Every positive integer stays strictly positive under `iterOffsetShortcut c` for odd `c > 0`. -/
theorem iterOffsetShortcut_pos_of_pos {c x₀ : ℤ} (hc_pos : 0 < c) (hc_odd : c % 2 = 1)
    (hx₀ : 1 ≤ x₀) : ∀ t : ℕ, 1 ≤ iterOffsetShortcut c t x₀ := by
  intro t
  induction t with
  | zero => exact hx₀
  | succ t ih =>
      rw [iterOffsetShortcut, offsetShortcutStep]
      split_ifs with hodd
      · omega
      · omega

/-- For odd `c > 0` and `x₀ ≥ 0`, any strict-ballot prefix `2^t < 3^m_t` (`t ≥ 1`) forces strict
growth `x₀ < iterOffsetShortcut c t x₀`. -/
theorem positive_offset_strict_ballot_forces_strict_growth {c x₀ : ℤ} {t : ℕ}
    (hc_pos : 0 < c) (hc_odd : c % 2 = 1) (hx₀ : 0 ≤ x₀) (_ht : 1 ≤ t)
    (hballot : 2 ^ t < 3 ^ onesTotal t (offsetWord c x₀)) :
    x₀ < iterOffsetShortcut c t x₀ := by
  have heq := iterOffsetShortcut_unshifted_block_eq hc_odd t x₀
  have hbal_z : (2 : ℤ) ^ t < (3 : ℤ) ^ onesTotal t (offsetWord c x₀) := by exact_mod_cast hballot
  have hc_nn : 0 ≤ c * (wordC t (offsetWord c x₀) : ℤ) :=
    mul_nonneg (le_of_lt hc_pos) (Int.natCast_nonneg _)
  have h2_pos : (0 : ℤ) < (2 : ℤ) ^ t := by positivity
  by_contra hle
  have hge : iterOffsetShortcut c t x₀ ≤ x₀ := not_lt.mp hle
  have hmul_le : (2 : ℤ) ^ t * iterOffsetShortcut c t x₀ ≤ (2 : ℤ) ^ t * x₀ :=
    mul_le_mul_of_nonneg_left hge (le_of_lt h2_pos)
  rcases eq_or_lt_of_le hx₀ with rfl | hx_pos
  · have hzero_iter : ∀ k : ℕ, iterOffsetShortcut c k 0 = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [iterOffsetShortcut, ih, offsetShortcutStep]; simp
    have hzero_ones : ∀ k : ℕ, onesTotal k (offsetWord c 0) = 0 := by
      intro k
      induction k with
      | zero => simp [onesTotal]
      | succ k ih => rw [onesTotal_succ, offsetWord, hzero_iter k]; simp [ih]
    rw [hzero_ones t, pow_zero] at hballot
    have h2t : 2 ≤ 2 ^ t := calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) _ht
    omega
  · have hstrict_mul : (2 : ℤ) ^ t * x₀ < (3 : ℤ) ^ onesTotal t (offsetWord c x₀) * x₀ :=
      mul_lt_mul_of_pos_right hbal_z hx_pos
    linarith

/-- For odd `c : ℤ`, every positive cycle `iterOffsetShortcut c S x₀ = x₀` (`S ≥ 1`, `x₀ ≥ 1`)
has `1 ≤ wordC S w` and `1 ≤ onesTotal S w`, with subcritical slope `3^m < 2^S` for `c > 0` and
supercritical slope `2^S < 3^m` for `c < 0`. -/
theorem offset_cycle_wordC_pos_and_slope_dichotomy {c x₀ : ℤ} {S : ℕ}
    (hc_odd : c % 2 = 1) (hS : 1 ≤ S) (hx₀ : 1 ≤ x₀)
    (hcyc : iterOffsetShortcut c S x₀ = x₀) :
    1 ≤ wordC S (offsetWord c x₀) ∧
      1 ≤ onesTotal S (offsetWord c x₀) ∧
      (0 < c → 3 ^ onesTotal S (offsetWord c x₀) < 2 ^ S) ∧
      (c < 0 → 2 ^ S < 3 ^ onesTotal S (offsetWord c x₀)) := by
  set w := offsetWord c x₀
  set m := onesTotal S w
  have heq := iterOffsetShortcut_unshifted_block_eq hc_odd S x₀
  rw [hcyc] at heq
  have hdiff : ((2 : ℤ) ^ S - (3 : ℤ) ^ m) * x₀ = c * (wordC S w : ℤ) := by
    change (2 : ℤ) ^ S * x₀ = (3 : ℤ) ^ m * x₀ + c * (wordC S w : ℤ) at heq
    linarith
  have hpar_ne : (2 : ℤ) ^ S ≠ (3 : ℤ) ^ m := by
    intro h23
    have hnat : 2 ^ S = 3 ^ m := by exact_mod_cast h23
    have h2m : (2 ^ S) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have h3m : (3 ^ m) % 2 = 1 := three_pow_mod_two m
    omega
  have hc_ne : c ≠ 0 := by omega
  have hC_pos : 1 ≤ wordC S w := by
    by_contra h0
    have hCz : wordC S w = 0 := by omega
    rw [hCz, Nat.cast_zero, mul_zero] at hdiff
    have hx_ne : x₀ ≠ 0 := by omega
    have hsub0 : (2 : ℤ) ^ S - (3 : ℤ) ^ m = 0 := (mul_eq_zero.mp hdiff).resolve_right hx_ne
    exact hpar_ne (sub_eq_zero.mp hsub0)
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hno_true : ∀ k < S, w k = false := by
      intro k hk
      cases hwk : w k
      · rfl
      · exfalso
        have hpos : 1 ≤ onesTotal S w := by
          have hsub : ∀ n : ℕ, k < n → 1 ≤ onesTotal n w := by
            intro n hn
            induction n with
            | zero => omega
            | succ n ih =>
                rw [onesTotal_succ]
                by_cases hkn : k = n
                · subst hkn; rw [hwk]; simp
                · have ih' := ih (by omega); split_ifs <;> omega
          exact hsub S hk
        omega
    have hC0 : wordC S w = 0 := by
      clear hdiff hpar_ne hC_pos hm0 heq hcyc
      have hgen : ∀ n : ℕ, (∀ k < n, w k = false) → wordC n w = 0 := by
        intro n hn
        induction n with
        | zero => simp [wordC]
        | succ n ih =>
            rw [wordC_succ, hn n (by omega)]
            simp [ih (fun k hk => hn k (by omega))]
      exact hgen S hno_true
    omega
  have hC_zpos : (0 : ℤ) < (wordC S w : ℤ) := by exact_mod_cast hC_pos
  refine ⟨hC_pos, hm_pos, fun hcp => ?_, fun hcn => ?_⟩
  · have hrhs : 0 < c * (wordC S w : ℤ) := mul_pos hcp hC_zpos
    have hlhs : 0 < (2 : ℤ) ^ S - (3 : ℤ) ^ m := by nlinarith
    exact_mod_cast (sub_pos.mp hlhs)
  · have hrhs : c * (wordC S w : ℤ) < 0 := mul_neg_of_neg_of_pos hcn hC_zpos
    have hlhs : (2 : ℤ) ^ S - (3 : ℤ) ^ m < 0 := by nlinarith
    exact_mod_cast (sub_neg.mp hlhs)

private lemma nat_pow_add_mul_le_succ_pow (a n : ℕ) :
    a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        a ^ (n + 2) + (n + 2) * a ^ (n + 1)
            = a * (a ^ (n + 1) + (n + 1) * a ^ n) + a ^ (n + 1) := by ring
        _ ≤ a * (a + 1) ^ (n + 1) + (a + 1) ^ (n + 1) := by
              have h1 : a * (a ^ (n + 1) + (n + 1) * a ^ n) ≤ a * (a + 1) ^ (n + 1) :=
                Nat.mul_le_mul_left a ih
              have h2 : a ^ (n + 1) ≤ (a + 1) ^ (n + 1) := Nat.pow_le_pow_left (by omega) _
              exact Nat.add_le_add h1 h2
        _ = (a + 1) ^ (n + 2) := by ring

private lemma onesTotal_periodic_cycle_steps {c x₀ : ℤ} {t₀ S : ℕ}
    (hcyc : iterOffsetShortcut c S (iterOffsetShortcut c t₀ x₀) = iterOffsetShortcut c t₀ x₀) :
    ∀ q : ℕ, onesTotal (t₀ + q * S) (offsetWord c x₀) =
      onesTotal t₀ (offsetWord c x₀) + q * onesTotal S (offsetWord c (iterOffsetShortcut c t₀ x₀)) := by
  set y₀ := iterOffsetShortcut c t₀ x₀
  have hiter : ∀ q : ℕ, iterOffsetShortcut c (q * S) y₀ = y₀ := by
    intro q
    induction q with
    | zero => simp [iterOffsetShortcut]
    | succ q ih =>
        rw [Nat.succ_mul, iterOffsetShortcut_add, ih, hcyc]
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
      have hsplit : t₀ + (q + 1) * S = (t₀ + q * S) + S := by ring
      rw [hsplit, onesTotal_add, ih]
      have hshift : (fun k => offsetWord c x₀ (t₀ + q * S + k)) = offsetWord c y₀ := by
        funext k
        simp only [offsetWord]
        rw [iterOffsetShortcut_add, iterOffsetShortcut_add, hiter q]
      rw [hshift]
      ring

/-- **Constructive `ℕ` Finite Ballot-Exit Bound for Positive-Offset Cycles (`Foil 1c`):**
Every eventually periodic positive odd-offset orbit (`c > 0`, `x₀ ≥ 1`, entering a period-`S` cycle
at step `t₀`) breaks `IsStrictBallotWord` at the explicit finite horizon
`L_exit = t₀ + 3 ^ (m₀ + m_cyc) * S`. -/
theorem eventually_periodic_positive_offset_exits_strict_ballot {c x₀ : ℤ} {t₀ S : ℕ}
    (hc_pos : 0 < c) (hc_odd : c % 2 = 1) (hx₀ : 1 ≤ x₀) (hS : 1 ≤ S)
    (hcyc : iterOffsetShortcut c S (iterOffsetShortcut c t₀ x₀) = iterOffsetShortcut c t₀ x₀) :
    let m₀ := onesTotal t₀ (offsetWord c x₀)
    let m_cyc := onesTotal S (offsetWord c (iterOffsetShortcut c t₀ x₀))
    let L_exit := t₀ + 3 ^ (m₀ + m_cyc) * S
    1 ≤ L_exit ∧
      3 ^ onesTotal L_exit (offsetWord c x₀) < 2 ^ L_exit ∧
      ∀ L : ℕ, L_exit ≤ L → ¬ IsStrictBallotWord L (offsetWord c x₀) := by
  intro m₀ m_cyc L_exit
  set y₀ := iterOffsetShortcut c t₀ x₀
  have hy₀_pos : 1 ≤ y₀ := iterOffsetShortcut_pos_of_pos hc_pos hc_odd hx₀ t₀
  have hcyc_info := offset_cycle_wordC_pos_and_slope_dichotomy hc_odd hS hy₀_pos hcyc
  have hsub : 3 ^ m_cyc < 2 ^ S := hcyc_info.2.2.1 hc_pos
  have hL_pos : 1 ≤ L_exit := by
    have h3p : 1 ≤ 3 ^ (m₀ + m_cyc) := Nat.one_le_pow _ _ (by decide)
    have hmul : 1 ≤ 3 ^ (m₀ + m_cyc) * S := Nat.mul_le_mul h3p hS
    dsimp only [L_exit]
    omega
  set q := 3 ^ (m₀ + m_cyc)
  have hq_pos : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
  have hones_L : onesTotal L_exit (offsetWord c x₀) = m₀ + q * m_cyc :=
    onesTotal_periodic_cycle_steps hcyc q
  have ha_pos : 1 ≤ 3 ^ m_cyc := Nat.one_le_pow _ _ (by decide)
  have hbern : 3 ^ m₀ * (3 ^ m_cyc) ^ q < (3 ^ m_cyc + 1) ^ q := by
    have hb := nat_pow_add_mul_le_succ_pow (3 ^ m_cyc) (q - 1)
    have hq_eq : (q - 1) + 1 = q := Nat.sub_add_cancel hq_pos
    rw [hq_eq] at hb
    have h3m0 : 3 ^ m₀ * 3 ^ m_cyc = q := by
      dsimp only [q]; rw [← pow_add]
    have hlt_step : 3 ^ m₀ * (3 ^ m_cyc) ^ q < (3 ^ m_cyc) ^ q + q * (3 ^ m_cyc) ^ (q - 1) := by
      have hfactor : q * (3 ^ m_cyc) ^ (q - 1) = 3 ^ m₀ * (3 ^ m_cyc) ^ q := by
        calc q * (3 ^ m_cyc) ^ (q - 1)
            = (3 ^ m₀ * 3 ^ m_cyc) * (3 ^ m_cyc) ^ (q - 1) := by rw [← h3m0]
          _ = 3 ^ m₀ * ((3 ^ m_cyc) ^ (q - 1) * 3 ^ m_cyc) := by ring
          _ = 3 ^ m₀ * (3 ^ m_cyc) ^ q := by
                rw [← pow_succ, hq_eq]
      rw [hfactor]
      exact Nat.lt_add_of_pos_left (by positivity)
    exact lt_of_lt_of_le hlt_step hb
  have hpow_cmp : (3 ^ m_cyc + 1) ^ q ≤ (2 ^ S) ^ q :=
    Nat.pow_le_pow_left (Nat.succ_le_of_lt hsub) q
  have h2t0 : 1 ≤ 2 ^ t₀ := Nat.one_le_pow _ _ (by decide)
  have hfail : 3 ^ onesTotal L_exit (offsetWord c x₀) < 2 ^ L_exit := by
    rw [hones_L, pow_add, mul_comm q m_cyc, pow_mul]
    calc 3 ^ m₀ * (3 ^ m_cyc) ^ q
        < (3 ^ m_cyc + 1) ^ q := hbern
      _ ≤ (2 ^ S) ^ q := hpow_cmp
      _ = 1 * (2 ^ S) ^ q := by ring
      _ ≤ 2 ^ t₀ * (2 ^ S) ^ q := Nat.mul_le_mul_right _ h2t0
      _ = 2 ^ L_exit := by
            rw [← pow_mul, ← pow_add]
            congr 1
            dsimp only [L_exit, q]
            ring
  refine ⟨hL_pos, hfail, fun L hL hstrict => ?_⟩
  have hbad := hstrict L_exit hL_pos hL
  omega

/-! ## 2. Coupled `(x₀ + c)` Shifted-State Tube vs. `Foil 1d` Large-Positive-`c` Witness -/

/-- Along any strict-ballot prefix of length `L` for `3x + c` (`c ≥ 1` odd) with coupled scale
`x₀ + c ≤ B`, the shifted state `y_t + c` stays trapped in a polynomial tube around
`3^m_t / 2^t`. -/
theorem positive_offset_shifted_state_tube_bound {c x₀ B L t : ℕ}
    (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hscale : x₀ + c ≤ B)
    (hstrict : IsStrictBallotWord L (offsetWord (c : ℤ) (x₀ : ℤ)))
    (ht1 : 1 ≤ t) (htL : t ≤ L) :
    let w := offsetWord (c : ℤ) (x₀ : ℤ)
    (3 : ℤ) ^ onesTotal t w * ((x₀ : ℤ) + c) ≤
        (2 : ℤ) ^ t * (iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) + c) ∧
      3 * (2 : ℤ) ^ t * (iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) + c) <
        (3 : ℤ) ^ onesTotal t w * ((B : ℤ) * ((t : ℤ) + 3)) := by
  intro w
  have hc_zodd : (c : ℤ) % 2 = 1 := by exact_mod_cast hc_odd
  have htel := iterOffsetShortcut_add_offset_block_eq hc_zodd t (x₀ : ℤ)
  change (2 : ℤ) ^ t * (iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) + c) =
    (3 : ℤ) ^ onesTotal t w * ((x₀ : ℤ) + c) + (c : ℤ) * (zeroWordC t w : ℤ) at htel
  have hlow : (3 : ℤ) ^ onesTotal t w * ((x₀ : ℤ) + c) ≤
      (2 : ℤ) ^ t * (iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) + c) := by
    have hnn : 0 ≤ (c : ℤ) * (zeroWordC t w : ℤ) := by positivity
    linarith
  have hw_sub : IsStrictBallotWord t w := fun s hs1 hst => hstrict s hs1 (le_trans hst htL)
  have h3z_nat : 3 * zeroWordC t w < onesTotal t w * 3 ^ onesTotal t w :=
    strictBallotWord_three_mul_zeroWordC_lt ht1 hw_sub
  have hm_le_t : onesTotal t w ≤ t := by
    clear htel hlow hw_sub h3z_nat ht1 htL hstrict
    induction t with
    | zero => simp [onesTotal]
    | succ t ih => rw [onesTotal_succ]; split_ifs <;> omega
  have h3z_le : (3 : ℤ) * (zeroWordC t w : ℤ) < (t : ℤ) * (3 : ℤ) ^ onesTotal t w := by
    have h3z_z : (3 : ℤ) * (zeroWordC t w : ℤ) < (onesTotal t w : ℤ) * (3 : ℤ) ^ onesTotal t w := by
      exact_mod_cast h3z_nat
    have hmul : (onesTotal t w : ℤ) * (3 : ℤ) ^ onesTotal t w ≤ (t : ℤ) * (3 : ℤ) ^ onesTotal t w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_t) (by positivity)
    linarith
  have hc_le_B : (c : ℤ) ≤ (B : ℤ) := by exact_mod_cast (by omega : c ≤ B)
  have hx_le_B : (x₀ : ℤ) + c ≤ (B : ℤ) := by exact_mod_cast hscale
  have hc_zpos : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc_pos
  have h3m_pos : (0 : ℤ) < (3 : ℤ) ^ onesTotal t w := by positivity
  have hhigh : 3 * (2 : ℤ) ^ t * (iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) + c) <
      (3 : ℤ) ^ onesTotal t w * ((B : ℤ) * ((t : ℤ) + 3)) := by
    calc 3 * (2 : ℤ) ^ t * (iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) + c)
        = 3 * ((2 : ℤ) ^ t * (iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) + c)) := by ring
      _ = 3 * ((3 : ℤ) ^ onesTotal t w * ((x₀ : ℤ) + c)) +
            (c : ℤ) * (3 * (zeroWordC t w : ℤ)) := by rw [htel]; ring
      _ < 3 * ((3 : ℤ) ^ onesTotal t w * (B : ℤ)) +
            (B : ℤ) * ((t : ℤ) * (3 : ℤ) ^ onesTotal t w) := by
            have h1 : 3 * ((3 : ℤ) ^ onesTotal t w * ((x₀ : ℤ) + c)) ≤
                3 * ((3 : ℤ) ^ onesTotal t w * (B : ℤ)) := by nlinarith
            have h2 : (c : ℤ) * (3 * (zeroWordC t w : ℤ)) <
                (c : ℤ) * ((t : ℤ) * (3 : ℤ) ^ onesTotal t w) := mul_lt_mul_of_pos_left h3z_le hc_zpos
            have h3 : (c : ℤ) * ((t : ℤ) * (3 : ℤ) ^ onesTotal t w) ≤
                (B : ℤ) * ((t : ℤ) * (3 : ℤ) ^ onesTotal t w) :=
              mul_le_mul_of_nonneg_right hc_le_B (by positivity)
            linarith
      _ = (3 : ℤ) ^ onesTotal t w * ((B : ℤ) * ((t : ℤ) + 3)) := by ring
  exact ⟨hlow, hhigh⟩

/-- **`Foil 1d` Large-Positive-`c` All-`L` Witness (`x₀ = 1`, `c_L = 2^L - 1`):**
For every `L ≥ 1`, `x₀ = 1` survives `L` all-`1` strict-ballot steps under `3x + (2^L - 1)`,
proving that any sound Wu-horizon obstruction must couple `x₀ + c` rather than bounding `x₀` alone. -/
theorem foil1d_all_ones_x0_one_strict_ballot {L : ℕ} (hL : 1 ≤ L) :
    let c_L : ℤ := (2 : ℤ) ^ L - 1
    0 < c_L ∧ c_L % 2 = 1 ∧
      (∀ k : ℕ, k ≤ L → iterOffsetShortcut c_L k 1 + c_L = (3 : ℤ) ^ k * (2 : ℤ) ^ (L - k)) ∧
      (∀ k : ℕ, k < L → offsetWord c_L 1 k = true) ∧
      IsStrictBallotWord L (offsetWord c_L 1) := by
  intro c_L
  have h2L_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ L := by
    calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
      _ ≤ (2 : ℤ) ^ L := pow_le_pow_right₀ (by norm_num) hL
  have hc_pos : 0 < c_L := by dsimp only [c_L]; linarith
  have hc_odd : c_L % 2 = 1 := by
    have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ L := dvd_pow_self (2 : ℤ) (by omega)
    rcases h2dvd with ⟨u, hu⟩
    dsimp only [c_L]; omega
  have hstate : ∀ k : ℕ, k ≤ L →
      iterOffsetShortcut c_L k 1 + c_L = (3 : ℤ) ^ k * (2 : ℤ) ^ (L - k) := by
    intro k hk
    induction k with
    | zero =>
        simp only [iterOffsetShortcut, pow_zero, one_mul, Nat.sub_zero]
        dsimp only [c_L]; ring
    | succ k ih =>
        have hk_lt : k < L := by omega
        have hprev := ih (by omega)
        have h2_ge2 : (2 : ℤ) ∣ (2 : ℤ) ^ (L - k) := dvd_pow_self (2 : ℤ) (by omega)
        have hrhs_ev : ((3 : ℤ) ^ k * (2 : ℤ) ^ (L - k)) % 2 = 0 := by
          rcases h2_ge2 with ⟨u, hu⟩
          rw [hu]
          have : (3 : ℤ) ^ k * (2 * u) = 2 * ((3 : ℤ) ^ k * u) := by ring
          rw [this]; omega
        have hy_odd : iterOffsetShortcut c_L k 1 % 2 = 1 := by omega
        rw [iterOffsetShortcut, offsetShortcutStep]
        simp only [hy_odd, ↓reduceIte]
        have hsub : L - k = (L - (k + 1)) + 1 := by omega
        have h2step : (3 : ℤ) * iterOffsetShortcut c_L k 1 + c_L =
            3 * (iterOffsetShortcut c_L k 1 + c_L) - 2 * c_L := by ring
        have h3eq : 3 * (iterOffsetShortcut c_L k 1 + c_L) =
            2 * ((3 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (L - (k + 1))) := by
          rw [hprev, hsub, pow_succ, pow_succ]; ring
        omega
  have hall_true : ∀ k : ℕ, k < L → offsetWord c_L 1 k = true := by
    intro k hk
    have hst := hstate k (by omega)
    have h2_ge2 : (2 : ℤ) ∣ (2 : ℤ) ^ (L - k) := dvd_pow_self (2 : ℤ) (by omega)
    have hrhs_ev : ((3 : ℤ) ^ k * (2 : ℤ) ^ (L - k)) % 2 = 0 := by
      rcases h2_ge2 with ⟨u, hu⟩
      rw [hu]
      have : (3 : ℤ) ^ k * (2 * u) = 2 * ((3 : ℤ) ^ k * u) := by ring
      rw [this]; omega
    have hy_odd : iterOffsetShortcut c_L k 1 % 2 = 1 := by omega
    simp [offsetWord, hy_odd]
  have hones_eq : ∀ t : ℕ, t ≤ L → onesTotal t (offsetWord c_L 1) = t := by
    intro t ht
    induction t with
    | zero => simp [onesTotal]
    | succ t ih =>
        rw [onesTotal_succ, hall_true t (by omega)]
        simp [ih (by omega)]
  refine ⟨hc_pos, hc_odd, hstate, hall_true, fun t ht1 htL => ?_⟩
  rw [hones_eq t htL]
  exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)

end CollatzAnalytic.PositiveOffsetCycleExitAndFoil1dBase

-- APAF Bioinformatics | PositiveOffsetCycleExitAndFoil1dBase.lean | Approved | 2026-12-19
