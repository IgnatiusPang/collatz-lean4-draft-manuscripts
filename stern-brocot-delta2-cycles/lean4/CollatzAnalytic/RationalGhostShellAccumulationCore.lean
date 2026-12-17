/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore

/-!
# `2`-Adic Rational Ghost Interior Shell Accumulation vs. Target Evacuation (`#570`)

Establishes the global spatial geometry of occupied length-`2 ^ B` translated shells
`nonEmptyTranslatedShells B ⊆ [0, 2 ^ (20 * B))` at linear horizon `21 * B` (`#566`, `#568`):

1. **Periodic Supercritical `2`-Adic Rational Cycle Lifting:**
   Every period-`S` strict ballot word `w` with supercritical denominator `2 ^ S + D = 3 ^ m`
   (`1 ≤ D`) lifts periodically to `w_per k = w (k % S)` obeying `IsStrictBallotWord L w_per`
   for all `L ≥ 1`, sending every `z < 2 ^ L` satisfying `2 ^ L ∣ D * z + wordC S w` into
   `ballotWitnessFinset 0 (2 ^ L) L`.
2. **Permanent Lower-Third Interior Shell Obstruction (`16 / 49`, `∀ B ≥ 1`):**
   Using period-`5` word `11110` (`D = 49`, `wordC = 65`) and `2 ^ 21 ≡ 1 [MOD 49]`, every
   `B ≥ 1` admits an occupied interior shell `k_B ∈ nonEmptyTranslatedShells B` trapped strictly
   inside the lower-third dyadic band `1 / 4 < (k_B + 1) / 2 ^ (20 * B)` and `k_B / 2 ^ (20 * B) < 1 / 3`.
3. **Arbitrarily Small Macroscopic Shell Accumulation to `0+`:**
   Along Euler-totient arithmetic progressions `B = r + t * φ(D)` for the family `1^(21 * r) 0`,
   occupied translated shells `k_B ∈ nonEmptyTranslatedShells B` with `1 ≤ k_B` accumulate arbitrarily
   close to `0` (`∀ ε > 0, ∀ B₀, ∃ B ≥ B₀, 1 ≤ k_B ∧ k_B < ε * 2 ^ (20 * B)`).
4. **Target-Shell (`[2 ^ B, 2 ^ (B + 1))`) Evacuation of Every Fixed Non-Integer Ghost:**
   Whenever `D * 2 ^ (B + 1) + C < 2 ^ (21 * B)` (`1 ≤ D, C`), every supercritical rational
   solution (`2 ^ (21 * B) ∣ D * z + C`) and every non-integer subcritical rational solution
   (`¬ (D ∣ C)`, `D * z ≡ C [MOD 2 ^ (21 * B)]`) satisfies `2 ^ (B + 1) ≤ z`, evacuating the
   target dyadic shell `[2 ^ B, 2 ^ (B + 1))`.
-/

namespace CollatzAnalytic.RationalGhostShellAccumulationCore

open scoped Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore

/-! ## 1. Periodic Supercritical `2`-Adic Rational Cycle Lifting Law -/

private lemma onesTotal_periodic_prefix {S : ℕ} (w : ℕ → Bool) :
    onesTotal S (fun k => w (k % S)) = onesTotal S w :=
  onesTotal_congr fun _k hk => congrArg w (Nat.mod_eq_of_lt hk)

private lemma wordC_periodic_prefix {S : ℕ} (w : ℕ → Bool) :
    wordC S (fun k => w (k % S)) = wordC S w :=
  wordC_congr fun _k hk => congrArg w (Nat.mod_eq_of_lt hk)

private lemma onesTotal_periodic_mul (S q : ℕ) (w : ℕ → Bool) :
    onesTotal (q * S) (fun k => w (k % S)) = q * onesTotal S w := by
  let w_per : ℕ → Bool := fun k => w (k % S)
  induction q with
  | zero => simp [onesTotal]
  | succ q ih =>
      rw [Nat.add_mul, Nat.one_mul, onesTotal_append (q * S) S w_per]
      have hshift : onesTotal S (fun k => w_per (k + q * S)) = onesTotal S w := by
        calc
          onesTotal S (fun k => w_per (k + q * S))
              = onesTotal S w_per := onesTotal_congr fun k _ => by simp [w_per, Nat.add_mul_mod_self_right]
          _ = onesTotal S w := onesTotal_periodic_prefix w
      rw [ih, hshift]
      ring

/-- Subtraction-free geometric lifting identity for period-`S` words `w_per k = w (k % S)` when
`2 ^ S + D = 3 ^ onesTotal S w`:
`wordC (q * S) w_per * D + 2 ^ (q * S) * wordC S w = 3 ^ (q * m) * wordC S w`. -/
theorem periodic_supercritical_wordC_geom_identity {S D : ℕ} {w : ℕ → Bool}
    (hD : 2 ^ S + D = 3 ^ onesTotal S w) (q : ℕ) :
    let w_per : ℕ → Bool := fun k => w (k % S)
    onesTotal (q * S) w_per = q * onesTotal S w ∧
      wordC (q * S) w_per * D + 2 ^ (q * S) * wordC S w =
        3 ^ (q * onesTotal S w) * wordC S w := by
  intro w_per
  refine ⟨onesTotal_periodic_mul S q w, ?_⟩
  set m := onesTotal S w
  set C := wordC S w
  induction q with
  | zero => simp [wordC]
  | succ q ih =>
      have hones_shift : onesTotal S (fun k => w_per (k + q * S)) = m := by
        calc
          onesTotal S (fun k => w_per (k + q * S))
              = onesTotal S w_per := onesTotal_congr fun k _ => by simp [w_per, Nat.add_mul_mod_self_right]
          _ = m := onesTotal_periodic_prefix w
      have hC_shift : wordC S (fun k => w_per (k + q * S)) = C := by
        calc
          wordC S (fun k => w_per (k + q * S))
              = wordC S w_per := wordC_congr fun k _ => by simp [w_per, Nat.add_mul_mod_self_right]
          _ = C := wordC_periodic_prefix w
      rw [Nat.add_mul, Nat.one_mul, wordC_append (q * S) S w_per, hones_shift, hC_shift, pow_add]
      calc
        (3 ^ m * wordC (q * S) w_per + 2 ^ (q * S) * C) * D + 2 ^ (q * S) * 2 ^ S * C
            = 3 ^ m * (wordC (q * S) w_per * D) + 2 ^ (q * S) * (2 ^ S + D) * C := by ring
        _ = 3 ^ m * (wordC (q * S) w_per * D) + 2 ^ (q * S) * 3 ^ m * C := by rw [hD]
        _ = 3 ^ m * (wordC (q * S) w_per * D + 2 ^ (q * S) * C) := by ring
        _ = 3 ^ m * (3 ^ (q * m) * C) := by rw [ih]
        _ = 3 ^ ((q + 1) * m) * C := by
            rw [Nat.add_mul, Nat.one_mul, pow_add]
            ring

/-- Infinite periodic ballot-cone validity: every strict ballot word `w` of period `S ≥ 1`
lifts to `IsStrictBallotWord L (fun k => w (k % S))` for every horizon `L : ℕ`. -/
theorem isStrictBallotWord_periodic {S L : ℕ} {w : ℕ → Bool}
    (hS : 1 ≤ S) (hw : IsStrictBallotWord S w) :
    IsStrictBallotWord L (fun k => w (k % S)) := by
  let w_per : ℕ → Bool := fun k => w (k % S)
  have hS_pow : 2 ^ S < 3 ^ onesTotal S w := hw S hS le_rfl
  intro t ht1 _htL
  let q := t / S
  let r := t % S
  have hqr_eq : q * S + r = t := Nat.div_add_mod' t S
  have hr_lt : r < S := Nat.mod_lt t (by omega)
  have hones_t : onesTotal t w_per = q * onesTotal S w + onesTotal r w := by
    rw [← hqr_eq, onesTotal_append (q * S) r w_per, onesTotal_periodic_mul S q w]
    have hrem : onesTotal r (fun k => w_per (k + q * S)) = onesTotal r w := by
      calc
        onesTotal r (fun k => w_per (k + q * S))
            = onesTotal r w_per := onesTotal_congr fun k _ => by simp [w_per, Nat.add_mul_mod_self_right]
        _ = onesTotal r w := onesTotal_congr fun k hk => congrArg w (Nat.mod_eq_of_lt (lt_of_lt_of_le hk hr_lt.le))
    rw [hrem]
  change 2 ^ t < 3 ^ onesTotal t w_per
  rw [hones_t, ← hqr_eq, pow_add, pow_add]
  have hq_pow_le : 2 ^ (q * S) ≤ 3 ^ (q * onesTotal S w) := by
    rw [mul_comm q S, pow_mul, mul_comm q (onesTotal S w), pow_mul]
    exact Nat.pow_le_pow_left hS_pow.le q
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, hr0] at hqr_eq
      omega
    have hq_lt : 2 ^ (q * S) < 3 ^ (q * onesTotal S w) := by
      rw [mul_comm q S, pow_mul, mul_comm q (onesTotal S w), pow_mul]
      exact Nat.pow_lt_pow_left hS_pow hq_ne
    simpa [hr0, onesTotal] using hq_lt
  · have hr_lt_pow : 2 ^ r < 3 ^ onesTotal r w := hw r hr_pos hr_lt.le
    exact Nat.mul_lt_mul_of_le_of_lt' hq_pow_le hr_lt_pow (by positivity)

/-- Periodic supercritical `2`-adic rational cycle lifting: whenever `2 ^ S + D = 3 ^ m` (`1 ≤ D`),
every `z < 2 ^ L` satisfying `2 ^ L ∣ D * z + wordC S w` belongs to `ballotWitnessFinset 0 (2 ^ L) L`. -/
theorem periodic_supercritical_rational_cycle_lifting {S L D z : ℕ} {w : ℕ → Bool}
    (hS : 1 ≤ S) (hw : IsStrictBallotWord S w)
    (hD : 2 ^ S + D = 3 ^ onesTotal S w) (hz : z < 2 ^ L)
    (hdvd : 2 ^ L ∣ D * z + wordC S w) :
    z ∈ ballotWitnessFinset 0 (2 ^ L) L := by
  let w_per : ℕ → Bool := fun k => w (k % S)
  have hstrict_L : IsStrictBallotWord L w_per := isStrictBallotWord_periodic hS hw
  have hD_odd : D % 2 = 1 := by
    have h2S_even : 2 ^ S % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have h3m_odd : 3 ^ onesTotal S w % 2 = 1 := three_pow_mod_two (onesTotal S w)
    omega
  have hcop_2D : Nat.Coprime (2 ^ L) D :=
    Nat.Coprime.pow_left L (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hD_odd))
  let M := L * S
  have hL_le_M : L ≤ M := Nat.le_mul_of_pos_right L hS
  have hid := periodic_supercritical_wordC_geom_identity hD L
  have hones_M : onesTotal M w_per = L * onesTotal S w := by simpa [M] using hid.1
  have hgeom_M : wordC M w_per * D + 2 ^ M * wordC S w = 3 ^ onesTotal M w_per * wordC S w := by
    simpa [M, hones_M] using hid.2
  have h2L_dvd_prod : 2 ^ L ∣ (3 ^ onesTotal M w_per * z + wordC M w_per) * D := by
    have hsum_eq :
        (3 ^ onesTotal M w_per * z + wordC M w_per) * D + 2 ^ M * wordC S w =
          3 ^ onesTotal M w_per * (D * z + wordC S w) := by
      calc
        (3 ^ onesTotal M w_per * z + wordC M w_per) * D + 2 ^ M * wordC S w
            = 3 ^ onesTotal M w_per * (D * z) + (wordC M w_per * D + 2 ^ M * wordC S w) := by ring
        _ = 3 ^ onesTotal M w_per * (D * z) + 3 ^ onesTotal M w_per * wordC S w := by rw [hgeom_M]
        _ = 3 ^ onesTotal M w_per * (D * z + wordC S w) := by ring
    have h2L_dvd_rhs : 2 ^ L ∣ 3 ^ onesTotal M w_per * (D * z + wordC S w) :=
      dvd_mul_of_dvd_right hdvd _
    have h2L_dvd_powM : 2 ^ L ∣ 2 ^ M * wordC S w :=
      dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hL_le_M) _
    exact (Nat.dvd_add_left h2L_dvd_powM).mp (hsum_eq.symm ▸ h2L_dvd_rhs)
  have h2L_dvd_M : 2 ^ L ∣ 3 ^ onesTotal M w_per * z + wordC M w_per :=
    hcop_2D.dvd_of_dvd_mul_right h2L_dvd_prod
  have hsplit_ones : onesTotal M w_per = onesTotal L w_per + onesTotal (M - L) (fun k => w_per (k + L)) := by
    conv_lhs => rw [show M = L + (M - L) by omega, onesTotal_append L (M - L) w_per]
  have hsplit_wordC :
      wordC M w_per =
        3 ^ onesTotal (M - L) (fun k => w_per (k + L)) * wordC L w_per +
          2 ^ L * wordC (M - L) (fun k => w_per (k + L)) := by
    conv_lhs => rw [show M = L + (M - L) by omega, wordC_append L (M - L) w_per]
  set r_ones := onesTotal (M - L) (fun k => w_per (k + L))
  have hdecomp :
      3 ^ onesTotal M w_per * z + wordC M w_per =
        3 ^ r_ones * (3 ^ onesTotal L w_per * z + wordC L w_per) +
          2 ^ L * wordC (M - L) (fun k => w_per (k + L)) := by
    rw [hsplit_ones, hsplit_wordC, pow_add]
    ring
  have h2L_dvd_tail : 2 ^ L ∣ 2 ^ L * wordC (M - L) (fun k => w_per (k + L)) := dvd_mul_right _ _
  have h2L_dvd_pref : 2 ^ L ∣ 3 ^ r_ones * (3 ^ onesTotal L w_per * z + wordC L w_per) :=
    (Nat.dvd_add_left h2L_dvd_tail).mp (hdecomp.symm ▸ h2L_dvd_M)
  have hcop_23 : Nat.Coprime (2 ^ L) (3 ^ r_ones) :=
    Nat.Coprime.pow L r_ones (by decide : Nat.Coprime 2 3)
  have h2L_dvd_L : 2 ^ L ∣ 3 ^ onesTotal L w_per * z + wordC L w_per :=
    hcop_23.dvd_of_dvd_mul_left h2L_dvd_pref
  rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨Nat.zero_le z, hz⟩, w_per, hstrict_L, h2L_dvd_L⟩

/-! ## 2. Permanent `16 / 49` Lower-Third Interior Shell Obstruction (`∀ B ≥ 1`) -/

private def leadingOnesThenZero (k : ℕ) : ℕ → Bool :=
  fun i => decide (i < k)

private lemma two_pow_twentyone_mul_mod_fortynine (B : ℕ) :
    2 ^ (21 * B) % 49 = 1 := by
  induction B with
  | zero => decide
  | succ B ih =>
      rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_mod, ih]
      decide

/-- Permanent lower-third interior shell obstruction: for every `B ≥ 1`, there exists an occupied
translated shell `k_B ∈ nonEmptyTranslatedShells B` trapped strictly inside `(1 / 4, 1 / 3)`:
`2 ^ (20 * B) < 4 * (k_B + 1)` and `3 * k_B < 2 ^ (20 * B)`. -/
theorem period_five_lower_third_interior_shell_obstruction :
    ∀ B : ℕ, 1 ≤ B →
      ∃ k_B : ℕ, k_B ∈ nonEmptyTranslatedShells B ∧
        2 ^ (20 * B) < 4 * (k_B + 1) ∧ 3 * k_B < 2 ^ (20 * B) := by
  intro B hB
  let w₅ := leadingOnesThenZero 4
  have hw5_ones : onesTotal 5 w₅ = 4 := by decide
  have hw5_wordC : wordC 5 w₅ = 65 := by decide
  have hD5 : 2 ^ 5 + 49 = 3 ^ onesTotal 5 w₅ := by
    rw [hw5_ones]; decide
  have hw5_strict : IsStrictBallotWord 5 w₅ := by
    intro t ht1 ht5
    interval_cases t <;> decide
  have hmod49 : (16 * 2 ^ (21 * B)) % 49 = 16 := by
    rw [Nat.mul_mod, two_pow_twentyone_mul_mod_fortynine B]
  have h2pow_ge : 2 ^ 21 ≤ 2 ^ (21 * B) := Nat.pow_le_pow_right (by decide) (by omega)
  have h16_ge : 65 ≤ 16 * 2 ^ (21 * B) := by
    have h21_65 : 65 ≤ 16 * 2 ^ 21 := by decide
    omega
  have hdvd49 : 49 ∣ 16 * 2 ^ (21 * B) - 65 := by omega
  let z := (16 * 2 ^ (21 * B) - 65) / 49
  have hz_eq : 49 * z + 65 = 16 * 2 ^ (21 * B) := by
    have hmul : 49 * z = 16 * 2 ^ (21 * B) - 65 := Nat.mul_div_cancel' hdvd49
    omega
  have hz_lt : z < 2 ^ (21 * B) := by omega
  have hz_dvd_L : 2 ^ (21 * B) ∣ 49 * z + wordC 5 w₅ := by
    rw [hw5_wordC, hz_eq]
    exact dvd_mul_left _ _
  have hz_mem := periodic_supercritical_rational_cycle_lifting (by decide : 1 ≤ 5)
    hw5_strict hD5 hz_lt hz_dvd_L
  let k_B := z / 2 ^ B
  have hk_lt : k_B < 2 ^ (20 * B) := by
    have h21 : 2 ^ (21 * B) = 2 ^ (20 * B) * 2 ^ B := by
      rw [← pow_add, show 20 * B + B = 21 * B by ring]
    rw [h21] at hz_lt
    exact Nat.div_lt_of_lt_mul (by linarith)
  have hk_lo : k_B * 2 ^ B ≤ z :=
    Nat.div_mul_le_self z (2 ^ B)
  have hk_hi : z < (k_B + 1) * 2 ^ B := by
    have h2B_pos : 0 < 2 ^ B := Nat.pos_of_ne_zero (by positivity)
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add h2B_pos
  have hk_mem : k_B ∈ nonEmptyTranslatedShells B := by
    rw [nonEmptyTranslatedShells, Finset.mem_filter, Finset.mem_range]
    refine ⟨hk_lt, ⟨z, ?_⟩⟩
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hz_mem ⊢
    exact ⟨⟨hk_lo, hk_hi⟩, hz_mem.2⟩
  have h21_eq : 2 ^ (21 * B) = 2 ^ (20 * B) * 2 ^ B := by
    rw [← pow_add, show 20 * B + B = 21 * B by ring]
  have h2B_pos : 0 < 2 ^ B := by positivity
  have hk_upper : 3 * k_B < 2 ^ (20 * B) := by
    have h49_k : 49 * (k_B * 2 ^ B) < 16 * (2 ^ (20 * B) * 2 ^ B) := by
      calc
        49 * (k_B * 2 ^ B) ≤ 49 * z := Nat.mul_le_mul_left 49 hk_lo
        _ < 16 * 2 ^ (21 * B) := by omega
        _ = 16 * (2 ^ (20 * B) * 2 ^ B) := by rw [h21_eq]
    have h48_k : 16 * (3 * k_B) * 2 ^ B < 16 * 2 ^ (20 * B) * 2 ^ B := by nlinarith
    have h1 : 16 * (3 * k_B) < 16 * 2 ^ (20 * B) := Nat.lt_of_mul_lt_mul_right h48_k
    omega
  have hk_lower : 2 ^ (20 * B) < 4 * (k_B + 1) := by
    have h21_big : 260 < 15 * 2 ^ (21 * B) := by
      have h1 : 260 < 15 * 2 ^ 21 := by decide
      omega
    have h49_big : 49 * (2 ^ (20 * B) * 2 ^ B) < 4 * 49 * ((k_B + 1) * 2 ^ B) := by
      have hz_mul := Nat.mul_lt_mul_of_pos_left hk_hi (by decide : 0 < 4 * 49)
      calc
        49 * (2 ^ (20 * B) * 2 ^ B) = 49 * 2 ^ (21 * B) := by rw [h21_eq]
        _ < 64 * 2 ^ (21 * B) - 260 := by omega
        _ = 4 * (49 * z) := by omega
        _ < 4 * 49 * ((k_B + 1) * 2 ^ B) := by omega
    have h49_cancel : 49 * 2 ^ (20 * B) * 2 ^ B < 49 * (4 * (k_B + 1)) * 2 ^ B := by nlinarith
    have h1 : 49 * 2 ^ (20 * B) < 49 * (4 * (k_B + 1)) := Nat.lt_of_mul_lt_mul_right h49_cancel
    exact Nat.lt_of_mul_lt_mul_left h1
  exact ⟨k_B, hk_mem, hk_lower, hk_upper⟩

/-! ## 3. Macroscopic Shell Accumulation to `0+` & Fixed-Ghost Target-Shell Evacuation -/

private lemma onesTotal_leadingOnesThenZero (k : ℕ) :
    ∀ t : ℕ, t ≤ k + 1 → onesTotal t (leadingOnesThenZero k) = min t k := by
  intro t ht
  induction t with
  | zero => simp [onesTotal]
  | succ t ih =>
      rw [onesTotal_succ, ih (by omega)]
      by_cases htk : t < k
      · have htrue : leadingOnesThenZero k t = true := by simp [leadingOnesThenZero, htk]
        simp only [htrue, ↓reduceIte]
        omega
      · have hfalse : leadingOnesThenZero k t = false := by simp [leadingOnesThenZero, htk]
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        omega

private lemma wordC_leadingOnes (k : ℕ) :
    2 ^ k + wordC k (leadingOnesThenZero k) = 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hk_true : leadingOnesThenZero (k + 1) k = true := by simp [leadingOnesThenZero]
      have hcongr : wordC k (leadingOnesThenZero (k + 1)) = wordC k (leadingOnesThenZero k) :=
        wordC_congr fun i hi => by simp [leadingOnesThenZero, hi, (by omega : i < k + 1)]
      rw [wordC_succ, hk_true]
      simp only [↓reduceIte]
      rw [hcongr]
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
      omega

private lemma wordC_leadingOnesThenZero_succ (k : ℕ) :
    2 ^ k + wordC (k + 1) (leadingOnesThenZero k) = 3 ^ k := by
  have hk_false : leadingOnesThenZero k k = false := by simp [leadingOnesThenZero]
  rw [wordC_succ, hk_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact wordC_leadingOnes k

private lemma four_mul_two21_lt_three21_pow (r : ℕ) (hr : 1 ≤ r) :
    4 * 2 ^ (21 * r) ≤ 3 ^ (21 * r) := by
  have hbase : 4 * 2 ^ 21 ≤ 3 ^ 21 := by decide
  induction r, hr using Nat.le_induction with
  | base => exact hbase
  | succ r _hr ih =>
      have h21 : 1 ≤ 3 ^ 21 := Nat.one_le_pow 21 3 (by decide)
      have hstep : 2 ^ 21 ≤ 3 ^ 21 := Nat.pow_le_pow_left (by decide : 2 ≤ 3) 21
      rw [Nat.mul_add, Nat.mul_one, pow_add, pow_add]
      calc
        4 * (2 ^ (21 * r) * 2 ^ 21) = (4 * 2 ^ (21 * r)) * 2 ^ 21 := by ring
        _ ≤ 3 ^ (21 * r) * 2 ^ 21 := Nat.mul_le_mul_right _ ih
        _ ≤ 3 ^ (21 * r) * 3 ^ 21 := Nat.mul_le_mul_left _ hstep

private lemma three21_lt_two34_pow (r : ℕ) :
    3 ^ (21 * r) ≤ 2 ^ (34 * r) := by
  have hbase : 3 ^ 21 ≤ 2 ^ 34 := by decide
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left hbase r

lemma two_pow_totient_mul_modeq {D a : ℕ} (hcop : Nat.Coprime 2 D) :
    2 ^ (a * Nat.totient D) ≡ 1 [MOD D] := by
  rw [mul_comm a (Nat.totient D), pow_mul]
  simpa using (Nat.ModEq.pow_totient hcop).pow a

private lemma real_lt_eps_mul_of_mul_lt {D k_B M : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hk_pos : 1 ≤ k_B) (hD_inv : 1 / ε < (D : ℝ)) (hD_kB : D * k_B < M) :
    (k_B : ℝ) < ε * (M : ℝ) := by
  have h1 : 1 < (D : ℝ) * ε := (div_lt_iff₀ hε).mp hD_inv
  have hk_r : (0 : ℝ) < (k_B : ℝ) := by exact_mod_cast hk_pos
  have hmul1 : (k_B : ℝ) * 1 < (k_B : ℝ) * ((D : ℝ) * ε) := mul_lt_mul_of_pos_left h1 hk_r
  have hD_kB_r : (D : ℝ) * (k_B : ℝ) < (M : ℝ) := by exact_mod_cast hD_kB
  have hmul2 : ε * ((D : ℝ) * (k_B : ℝ)) < ε * (M : ℝ) := mul_lt_mul_of_pos_left hD_kB_r hε
  linarith

/-- Arbitrarily small macroscopic translated-shell accumulation near `0+`: for every `ε > 0`
and `B₀ : ℕ`, there exist `B ≥ B₀` and `1 ≤ k_B` with `k_B ∈ nonEmptyTranslatedShells B` and
`(k_B : ℝ) < ε * (2 : ℝ) ^ (20 * B)`. -/
theorem rational_ghost_macroscopic_zero_plus_accumulation :
    ∀ (ε : ℝ) (B₀ : ℕ), 0 < ε →
      ∃ B k_B : ℕ, B₀ ≤ B ∧ 1 ≤ k_B ∧
        k_B ∈ nonEmptyTranslatedShells B ∧ (k_B : ℝ) < ε * (2 : ℝ) ^ (20 * B) := by
  intro ε B₀ hε
  obtain ⟨r0, hr0⟩ := exists_nat_gt (1 / ε)
  let r := max 1 r0
  have hr1 : 1 ≤ r := le_max_left 1 r0
  have hr_gt : 1 / ε < (r : ℝ) := lt_of_lt_of_le hr0 (by exact_mod_cast le_max_right 1 r0)
  let k := 21 * r
  let S := k + 1
  let w_r := leadingOnesThenZero k
  have hk_ge21 : 21 ≤ k := by omega
  have h4_le : 4 * 2 ^ k ≤ 3 ^ k := four_mul_two21_lt_three21_pow r hr1
  have hw_ones : onesTotal S w_r = k := by
    rw [onesTotal_leadingOnesThenZero k S le_rfl]
    omega
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hw_strict : IsStrictBallotWord S w_r := by
    intro t ht1 htS
    rw [onesTotal_leadingOnesThenZero k t htS]
    rcases le_or_gt t k with hle | hgt
    · rw [min_eq_left hle]
      exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
    · have ht_eq : t = k + 1 := by omega
      rw [ht_eq, min_eq_right (by omega), pow_succ']
      omega
  let D := 3 ^ k - 2 ^ S
  have h2S_eq : 2 ^ S = 2 * 2 ^ k := by rw [pow_succ']
  have hD_def : 2 ^ S + D = 3 ^ k := by
    dsimp [D]
    omega
  have hD_eq : 2 ^ S + D = 3 ^ onesTotal S w_r := by
    rw [hw_ones]
    exact hD_def
  have hD_ge : 2 * 2 ^ k ≤ D := by omega
  have hD_pos : 1 ≤ D := by omega
  have hD_odd : D % 2 = 1 := by
    have h2S_ev : 2 ^ S % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have h3k_odd : 3 ^ k % 2 = 1 := three_pow_mod_two k
    omega
  have hcop_2D : Nat.Coprime 2 D := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hD_odd)
  have hphi_pos : 1 ≤ Nat.totient D := Nat.totient_pos.mpr hD_pos
  let t := max B₀ (3 * r)
  let B := r + t * Nat.totient D
  have hB_ge_B0 : B₀ ≤ B := by
    have ht_ge : B₀ ≤ t := le_max_left _ _
    have hmul : t ≤ t * Nat.totient D := Nat.le_mul_of_pos_right t hphi_pos
    omega
  have hB_ge_4r : 4 * r ≤ B := by
    have ht_ge : 3 * r ≤ t := le_max_right _ _
    have hmul : 3 * r ≤ t * Nat.totient D := le_trans ht_ge (Nat.le_mul_of_pos_right t hphi_pos)
    omega
  have h2_mod : 2 ^ (21 * B) ≡ 2 ^ k [MOD D] := by
    have hpow_split : 21 * B = k + (21 * t) * Nat.totient D := by
      dsimp [B, k]; ring
    rw [hpow_split, pow_add]
    have h1 := two_pow_totient_mul_modeq (a := 21 * t) hcop_2D
    simpa using (Nat.ModEq.refl (2 ^ k)).mul h1
  let C := wordC S w_r
  have hC_k : 2 ^ k + C = 3 ^ k := wordC_leadingOnesThenZero_succ k
  have hC_eq : C = D + 2 ^ k := by omega
  have h2_mod_C : 2 ^ (21 * B) ≡ C [MOD D] := by
    rw [hC_eq]
    have hCD : D + 2 ^ k ≡ 2 ^ k [MOD D] := by rw [Nat.ModEq, Nat.add_mod_left]
    exact h2_mod.trans hCD.symm
  have h3_lt_34 : 3 ^ k ≤ 2 ^ (34 * r) := three21_lt_two34_pow r
  have hD_lt_34 : D ≤ 2 ^ (34 * r) := by omega
  have hC_lt_34 : C ≤ 2 ^ (34 * r) := by omega
  have hsize_lt : D * 2 ^ B + C ≤ 2 ^ (21 * B) := by
    have h2B_pos : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
    have h34B : 34 * r + B + 1 ≤ 21 * B := by omega
    calc
      D * 2 ^ B + C ≤ 2 ^ (34 * r) * 2 ^ B + 2 ^ (34 * r) := by
          exact Nat.add_le_add (Nat.mul_le_mul_right (2 ^ B) hD_lt_34) hC_lt_34
      _ ≤ 2 ^ (34 * r) * 2 ^ B + 2 ^ (34 * r) * 2 ^ B := by
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h2B_pos) _
      _ = 2 * (2 ^ (34 * r) * 2 ^ B) := (Nat.two_mul _).symm
      _ = 2 ^ (34 * r + B + 1) := by rw [← pow_add, pow_succ']
      _ ≤ 2 ^ (21 * B) := Nat.pow_le_pow_right (by decide) h34B
  have hC_le_2pow : C ≤ 2 ^ (21 * B) := by
    have hD2B : 0 ≤ D * 2 ^ B := Nat.zero_le _
    omega
  have hdvd_diff : D ∣ 2 ^ (21 * B) - C := (Nat.modEq_iff_dvd' hC_le_2pow).mp h2_mod_C.symm
  let z := (2 ^ (21 * B) - C) / D
  have hz_eq : D * z + C = 2 ^ (21 * B) := by
    have hm : D * z = 2 ^ (21 * B) - C := Nat.mul_div_cancel' hdvd_diff
    omega
  have hz_lt : z < 2 ^ (21 * B) := by
    have h1 : D * z < 2 ^ (21 * B) := by
      have hC_pos : 1 ≤ C := by rw [hC_eq]; omega
      omega
    have h2 : z ≤ D * z := Nat.le_mul_of_pos_left z hD_pos
    exact lt_of_le_of_lt h2 h1
  have hz_ge_2B : 2 ^ B ≤ z := by
    have h1 : D * 2 ^ B ≤ D * z := by omega
    exact Nat.le_of_mul_le_mul_left h1 hD_pos
  have hz_dvd : 2 ^ (21 * B) ∣ D * z + C := by
    rw [hz_eq]
  have hz_mem := periodic_supercritical_rational_cycle_lifting (by omega : 1 ≤ S)
    hw_strict hD_eq hz_lt hz_dvd
  let k_B := z / 2 ^ B
  have hk_pos : 1 ≤ k_B := Nat.div_pos hz_ge_2B (by positivity)
  have hk_lt : k_B < 2 ^ (20 * B) := by
    have h21 : 2 ^ (21 * B) = 2 ^ B * 2 ^ (20 * B) := by
      rw [← pow_add, show B + 20 * B = 21 * B by ring]
    rw [h21] at hz_lt
    exact Nat.div_lt_of_lt_mul hz_lt
  have hk_lo : k_B * 2 ^ B ≤ z :=
    Nat.div_mul_le_self z (2 ^ B)
  have hk_hi : z < (k_B + 1) * 2 ^ B := by
    have h2B_pos : 0 < 2 ^ B := by positivity
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add h2B_pos
  have hk_mem : k_B ∈ nonEmptyTranslatedShells B := by
    rw [nonEmptyTranslatedShells, Finset.mem_filter, Finset.mem_range]
    refine ⟨hk_lt, ⟨z, ?_⟩⟩
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hz_mem ⊢
    exact ⟨⟨hk_lo, hk_hi⟩, hz_mem.2⟩
  have hD_kB_lt : D * k_B < 2 ^ (20 * B) := by
    have h21 : 2 ^ (21 * B) = 2 ^ (20 * B) * 2 ^ B := by
      rw [← pow_add, show 20 * B + B = 21 * B by ring]
    have hC_pos : 1 ≤ C := by rw [hC_eq]; omega
    have hmul : D * k_B * 2 ^ B < 2 ^ (20 * B) * 2 ^ B := by
      calc
        D * k_B * 2 ^ B = D * (k_B * 2 ^ B) := by ring
        _ ≤ D * z := Nat.mul_le_mul_left D hk_lo
        _ < 2 ^ (21 * B) := by omega
        _ = 2 ^ (20 * B) * 2 ^ B := h21
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hk_eps : (k_B : ℝ) < ε * (2 : ℝ) ^ (20 * B) := by
    have hD_gt_r : (r : ℝ) < (D : ℝ) := by
      have hr_pow : r < 2 ^ r := Nat.lt_two_pow_self
      have hr_2k : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hnat : r < D := by omega
      exact_mod_cast hnat
    have hcast : ((2 ^ (20 * B) : ℕ) : ℝ) = (2 : ℝ) ^ (20 * B) := by norm_cast
    rw [← hcast]
    exact @real_lt_eps_mul_of_mul_lt D k_B (2 ^ (20 * B)) ε hε hk_pos (lt_trans hr_gt hD_gt_r) hD_kB_lt
  exact ⟨B, k_B, hB_ge_B0, hk_pos, hk_mem, hk_eps⟩

/-- Target-shell (`[2 ^ B, 2 ^ (B + 1))`) evacuation of every fixed non-integer rational `2`-adic
ghost `(D, C)`: whenever `1 ≤ D`, `1 ≤ C`, and `D * 2 ^ (B + 1) + C < 2 ^ (21 * B)`, no congruence
witness `z < 2 ^ (B + 1)` can exist (so `[2 ^ B, 2 ^ (B + 1))` is completely evacuated). -/
theorem fixed_rational_ghost_evacuates_target_shell (D C B z : ℕ)
    (hD : 1 ≤ D) (hC : 1 ≤ C) (hbound : D * 2 ^ (B + 1) + C < 2 ^ (21 * B)) :
    (2 ^ (21 * B) ∣ D * z + C → 2 ^ (B + 1) ≤ z) ∧
      (¬ (D ∣ C) → D * z ≡ C [MOD 2 ^ (21 * B)] → 2 ^ (B + 1) ≤ z) := by
  refine ⟨fun hdvd => ?_, fun hndvd hmod => ?_⟩
  · by_contra hnot
    have hz_lt : z < 2 ^ (B + 1) := not_le.mp hnot
    have hmul : D * z < D * 2 ^ (B + 1) := Nat.mul_lt_mul_of_pos_left hz_lt hD
    have hlt_pow : D * z + C < 2 ^ (21 * B) := by omega
    have hpos : 0 < D * z + C := by omega
    have hz0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt_pow
    omega
  · by_contra hnot
    have hz_lt : z < 2 ^ (B + 1) := not_le.mp hnot
    have hmul : D * z < D * 2 ^ (B + 1) := Nat.mul_lt_mul_of_pos_left hz_lt hD
    have hDz_lt : D * z < 2 ^ (21 * B) := by omega
    have hC_lt : C < 2 ^ (21 * B) := by omega
    have heq : D * z = C := by
      have hm := hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt hDz_lt, Nat.mod_eq_of_lt hC_lt] at hm
      exact hm
    exact hndvd ⟨z, heq.symm⟩

/-- **Principal Declaration `#570` (`2`-Adic Rational Ghost Interior Shell Accumulation & Target Evacuation):**
Zero-premise unconditional proof establishing:
1. Infinite periodic strict-ballot cycle lifting when `2 ^ S + D = 3 ^ onesTotal S w`.
2. Permanent `16 / 49` lower-third interior shell obstruction (`2 ^ (20 * B) < 4 * (k_B + 1)` and
   `3 * k_B < 2 ^ (20 * B)`) for every `B ≥ 1`.
3. Arbitrarily small macroscopic occupied-shell accumulation near `0+` (`∀ ε > 0, ∀ B₀`).
4. Evacuation of `[0, 2 ^ (B + 1))` (and target shell `k = 1`) for every fixed non-integer rational
   `2`-adic ghost `(D, C)` once `D * 2 ^ (B + 1) + C < 2 ^ (21 * B)`. -/
theorem rational_ghost_interior_shell_accumulation_and_target_evacuation :
    (∀ {S L D z : ℕ} {w : ℕ → Bool}, 1 ≤ S → IsStrictBallotWord S w →
      2 ^ S + D = 3 ^ onesTotal S w → z < 2 ^ L → 2 ^ L ∣ D * z + wordC S w →
      z ∈ ballotWitnessFinset 0 (2 ^ L) L) ∧
    (∀ B : ℕ, 1 ≤ B →
      ∃ k_B : ℕ, k_B ∈ nonEmptyTranslatedShells B ∧
        2 ^ (20 * B) < 4 * (k_B + 1) ∧ 3 * k_B < 2 ^ (20 * B)) ∧
    (∀ (ε : ℝ) (B₀ : ℕ), 0 < ε →
      ∃ B k_B : ℕ, B₀ ≤ B ∧ 1 ≤ k_B ∧
        k_B ∈ nonEmptyTranslatedShells B ∧ (k_B : ℝ) < ε * (2 : ℝ) ^ (20 * B)) ∧
    (∀ D C B z : ℕ, 1 ≤ D → 1 ≤ C → D * 2 ^ (B + 1) + C < 2 ^ (21 * B) →
      (2 ^ (21 * B) ∣ D * z + C → 2 ^ (B + 1) ≤ z) ∧
        (¬ (D ∣ C) → D * z ≡ C [MOD 2 ^ (21 * B)] → 2 ^ (B + 1) ≤ z)) :=
  ⟨fun hS hw hD hz hdvd => periodic_supercritical_rational_cycle_lifting hS hw hD hz hdvd,
   period_five_lower_third_interior_shell_obstruction,
   rational_ghost_macroscopic_zero_plus_accumulation,
   fixed_rational_ghost_evacuates_target_shell⟩

end CollatzAnalytic.RationalGhostShellAccumulationCore

-- APAF Bioinformatics | RationalGhostShellAccumulationCore.lean | Approved | 2026-12-18
