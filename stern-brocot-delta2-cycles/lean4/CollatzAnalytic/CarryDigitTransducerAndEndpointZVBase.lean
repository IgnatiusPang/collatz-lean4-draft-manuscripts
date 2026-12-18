/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.NearHalfParityAndExactFourPowZeroBlockBase

/-!
# 2D Carry-Digit Transducer, 4-State Z_half Collapse, & Terminal Z_V Exclusion (`#590` Base 1)

Submodule 1 for `#590` (`TwinGeometricMeanAndJensenDiagonalBarrierCore`):
1. **Exact 2D Carry-Digit Transducer in `ℕ`:** Proves
   `4 * gridSwapDigitV inv2B s j + gridSwapQuotH inv2B s j = gridSwapDigitV inv2B (s + 1) j + 3 * gridSwapQuotH inv2B s (j + 1)`
   plus exact mod-`2` parity conservation.
2. **4-State `Z_half` Propagation:** Characterises `Z_half` transducer tuples onto the `4` valid states
   `(0,0,0,0)`, `(2,0,2,2)`, `(0,2,2,0)`, `(1,2,0,2)` and forces `2 ∣ q_H(s, j + 1)`, `2 ∣ q_H(s, j + 2)`,
   and `2 ∣ gridSwapInvA inv2B (s + 1) (j + d)` for `d ∈ {0, 1, 2}`.
3. **`bad2_zv` Four-Zero-Digit & Zero-Carry Equivalence:** Proves that both `(s, j)` and all three
   children lie in `Z_V` iff `(4 * (x1 % 3^(j+1))) / 3^(j+1) = 0` and `(x1 / 3^(j+1)) % 81 = 0`.
4. **Endpoint Bézout `Z_V` Exclusion:** Derives `2^(2 * dP) * B_b = 1 + 3^(j_b + 3) * Y` with
   `9 * Y < 2^(2 * dP)` and excludes `dP = 1` unconditionally (and `dP = 0` for `1 ≤ L`).
-/

namespace CollatzAnalytic.CarryDigitTransducerAndEndpointZVBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.VerticalRecurrenceAndBaseThreeZeroBlockBase
open CollatzAnalytic.NearHalfParityAndExactFourPowZeroBlockBase

/-! ## 1. Exact 2D Carry-Digit Transducer & Parity Conservation -/

/-- Vertical base-`3` carry digit `t_V(s, j) = ((2^(2 * s) * inv2B) / 3^(j + 1)) % 3`. -/
def gridSwapDigitV (inv2B s j : ℕ) : ℕ :=
  ((2 ^ (2 * s) * inv2B) / 3 ^ (j + 1)) % 3

/-- Horizontal carry quotient `q_H(s, j) = (4 * gridSwapInvA inv2B s j) / 3^(j + 1)`. -/
def gridSwapQuotH (inv2B s j : ℕ) : ℕ :=
  (4 * gridSwapInvA inv2B s j) / 3 ^ (j + 1)

/-- **Exact 2D Carry-Digit Transducer in `ℕ`:**
`4 * t_V(s, j) + q_H(s, j) = t_V(s + 1, j) + 3 * q_H(s, j + 1)` with `t_V ≤ 2`, `q_H ≤ 3`, and
mod-`2` parity conservation `q_H(s, j) % 2 = (t_V(s + 1, j) + q_H(s, j + 1)) % 2`. -/
theorem carry_digit_transducer_exact (inv2B s j : ℕ) :
    gridSwapDigitV inv2B s j ≤ 2 ∧
      gridSwapDigitV inv2B (s + 1) j ≤ 2 ∧
      gridSwapQuotH inv2B s j ≤ 3 ∧
      gridSwapQuotH inv2B s (j + 1) ≤ 3 ∧
      4 * gridSwapDigitV inv2B s j + gridSwapQuotH inv2B s j =
        gridSwapDigitV inv2B (s + 1) j + 3 * gridSwapQuotH inv2B s (j + 1) ∧
      gridSwapQuotH inv2B s j % 2 =
        (gridSwapDigitV inv2B (s + 1) j + gridSwapQuotH inv2B s (j + 1)) % 2 := by
  have hv0 := gridSwapGen_vertical_recurrence (inv2B := inv2B) (M := j + 2) (s := s) (j := j) (by omega)
  have hv1 := gridSwapGen_vertical_recurrence (inv2B := inv2B) (M := j + 2) (s := s + 1) (j := j) (by omega)
  have hh0 := gridSwapGen_horizontal_recurrence_and_parity (inv2B := inv2B) (M := j + 2) (s := s) (j := j) (by omega)
  have hh1 := gridSwapGen_horizontal_recurrence_and_parity (inv2B := inv2B) (M := j + 2) (s := s) (j := j + 1) (by omega)
  set m : ℕ := 3 ^ (j + 1)
  have hm_pos : 0 < m := by positivity
  have ht0_le : gridSwapDigitV inv2B s j ≤ 2 := hv0.1
  have ht1_le : gridSwapDigitV inv2B (s + 1) j ≤ 2 := hv1.1
  have hq0_le : gridSwapQuotH inv2B s j ≤ 3 := hh0.1
  have hq1_le : gridSwapQuotH inv2B s (j + 1) ≤ 3 := hh1.1
  have ha0 : gridSwapInvA inv2B s (j + 1) =
      gridSwapInvA inv2B s j + gridSwapDigitV inv2B s j * m := hv0.2.1
  have ha1 : gridSwapInvA inv2B (s + 1) (j + 1) =
      gridSwapInvA inv2B (s + 1) j + gridSwapDigitV inv2B (s + 1) j * m := hv1.2.1
  have hh0_eq : 4 * gridSwapInvA inv2B s j =
      gridSwapInvA inv2B (s + 1) j + gridSwapQuotH inv2B s j * m := hh0.2.2.1
  have hh1_eq : 4 * gridSwapInvA inv2B s (j + 1) =
      gridSwapInvA inv2B (s + 1) (j + 1) + gridSwapQuotH inv2B s (j + 1) * (3 * m) := by
    simpa [m, pow_succ', gridSwapQuotH] using hh1.2.2.1
  have hmul : (4 * gridSwapDigitV inv2B s j + gridSwapQuotH inv2B s j) * m =
      (gridSwapDigitV inv2B (s + 1) j + 3 * gridSwapQuotH inv2B s (j + 1)) * m := by
    linarith [ha0, ha1, hh0_eq, hh1_eq]
  have heq : 4 * gridSwapDigitV inv2B s j + gridSwapQuotH inv2B s j =
      gridSwapDigitV inv2B (s + 1) j + 3 * gridSwapQuotH inv2B s (j + 1) :=
    mul_right_cancel₀ hm_pos.ne' hmul
  have hpar : gridSwapQuotH inv2B s j % 2 =
      (gridSwapDigitV inv2B (s + 1) j + gridSwapQuotH inv2B s (j + 1)) % 2 := by
    omega
  exact ⟨ht0_le, ht1_le, hq0_le, hq1_le, heq, hpar⟩

/-! ## 2. 4-State Z_half Propagation & Even-Carry Closure -/

/-- **Single-Step `Z_half` Transducer Collapse:**
From `4 * t0 + q0 = t1 + 3 * q1` (`t0 ≤ 2`, `t1 ≤ 2`, `q0 ≤ 3`) and even `q0, t1`, the quotient `q1`
is forced to be even (`q1 ∈ {0, 2}`), and `(t0, q0, t1, q1)` must lie in `{ (0,0,0,0), (2,0,2,2), (0,2,2,0), (1,2,0,2) }`. -/
theorem zhalf_transducer_four_state_step {t0 q0 t1 q1 : ℕ}
    (ht0 : t0 ≤ 2) (hq0 : q0 ≤ 3) (ht1 : t1 ≤ 2)
    (heq : 4 * t0 + q0 = t1 + 3 * q1) (hq0_even : q0 % 2 = 0) (ht1_even : t1 % 2 = 0) :
    q1 ≤ 3 ∧ q1 % 2 = 0 ∧
      ((t0 = 0 ∧ q0 = 0 ∧ t1 = 0 ∧ q1 = 0) ∨
        (t0 = 2 ∧ q0 = 0 ∧ t1 = 2 ∧ q1 = 2) ∨
        (t0 = 0 ∧ q0 = 2 ∧ t1 = 2 ∧ q1 = 0) ∨
        (t0 = 1 ∧ q0 = 2 ∧ t1 = 0 ∧ q1 = 2)) := by
  omega

/-- **2-Step `Z_half` Carry & Even-`a` Propagation:**
At every `(s, j) ∈ Z_half` (`t_V(s + 1, j), t_V(s + 1, j + 1), q_H(s, j) ∈ {0, 2}`),
`q_H(s, j + 1) ∈ {0, 2}`, `q_H(s, j + 2) ∈ {0, 2}`, and `a(s + 1, j + d)` is even for all `d ∈ {0, 1, 2}`. -/
theorem zhalf_transducer_even_carry_propagation (inv2B s j : ℕ)
    (ht0 : gridSwapDigitV inv2B (s + 1) j % 2 = 0)
    (ht1 : gridSwapDigitV inv2B (s + 1) (j + 1) % 2 = 0)
    (hq0 : gridSwapQuotH inv2B s j % 2 = 0) :
    (gridSwapQuotH inv2B s (j + 1) = 0 ∨ gridSwapQuotH inv2B s (j + 1) = 2) ∧
      (gridSwapQuotH inv2B s (j + 2) = 0 ∨ gridSwapQuotH inv2B s (j + 2) = 2) ∧
      gridSwapInvA inv2B (s + 1) j % 2 = 0 ∧
      gridSwapInvA inv2B (s + 1) (j + 1) % 2 = 0 ∧
      gridSwapInvA inv2B (s + 1) (j + 2) % 2 = 0 := by
  have htr0 := carry_digit_transducer_exact inv2B s j
  have htr1 := carry_digit_transducer_exact inv2B s (j + 1)
  have hs0 := zhalf_transducer_four_state_step htr0.1 htr0.2.2.1 htr0.2.1 htr0.2.2.2.2.1 hq0 ht0
  have hq1_e : gridSwapQuotH inv2B s (j + 1) % 2 = 0 := hs0.2.1
  have hs1 := zhalf_transducer_four_state_step htr1.1 htr1.2.2.1 htr1.2.1 htr1.2.2.2.2.1 hq1_e ht1
  have hq2_e : gridSwapQuotH inv2B s (j + 2) % 2 = 0 := hs1.2.1
  have hh0 := gridSwapGen_horizontal_recurrence_and_parity (inv2B := inv2B) (M := j + 3) (s := s) (j := j) (by omega)
  have hh1 := gridSwapGen_horizontal_recurrence_and_parity (inv2B := inv2B) (M := j + 3) (s := s) (j := j + 1) (by omega)
  have hh2 := gridSwapGen_horizontal_recurrence_and_parity (inv2B := inv2B) (M := j + 3) (s := s) (j := j + 2) (by omega)
  have ha0 : gridSwapInvA inv2B (s + 1) j % 2 = 0 := by
    have hpar := hh0.2.2.2.2
    change gridSwapQuotH inv2B s j % 2 = gridSwapInvA inv2B (s + 1) j % 2 at hpar
    omega
  have ha1 : gridSwapInvA inv2B (s + 1) (j + 1) % 2 = 0 := by
    have hpar := hh1.2.2.2.2
    change gridSwapQuotH inv2B s (j + 1) % 2 = gridSwapInvA inv2B (s + 1) (j + 1) % 2 at hpar
    omega
  have ha2 : gridSwapInvA inv2B (s + 1) (j + 2) % 2 = 0 := by
    have hpar := hh2.2.2.2.2
    change gridSwapQuotH inv2B s (j + 2) % 2 = gridSwapInvA inv2B (s + 1) (j + 2) % 2 at hpar
    omega
  have hle1 := hs0.1
  have hle2 := hs1.1
  rw [show j + 1 + 1 = j + 2 by omega] at hq2_e hle2
  exact ⟨by omega, by omega, ha0, ha1, ha2⟩

/-! ## 3. Four-Zero-Digit & Zero-Carry Collapse of 2-Step Z_V -/

private lemma div_pow_mul_mod_eq_zero_iff (x j p q : ℕ) :
    (x / 3 ^ (j + 1)) % (3 ^ p * 3 ^ q) = 0 ↔
      (x / 3 ^ (j + 1)) % 3 ^ p = 0 ∧ (x / 3 ^ (j + p + 1)) % 3 ^ q = 0 := by
  have hpow : 3 ^ (j + p + 1) = 3 ^ (j + 1) * 3 ^ p := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mod_mul]
  have hm1 : 0 < 3 ^ p := by positivity
  set r := (x / 3 ^ (j + 1)) % 3 ^ p
  set s := (x / 3 ^ (j + 1) / 3 ^ p) % 3 ^ q
  have hr : r < 3 ^ p := Nat.mod_lt _ hm1
  have hs : s < 3 ^ q := Nat.mod_lt _ (by positivity)
  constructor
  · intro h
    have h0 : r = 0 ∧ 3 ^ p * s = 0 := by omega
    exact ⟨h0.1, (mul_eq_zero.mp h0.2).resolve_left hm1.ne'⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; simp

private lemma qh_zero_of_mod81 {q_H e Q : ℕ} (hq : q_H ≤ 3) (he : e < 9)
    (h : q_H + 36 * e = 81 * Q) : q_H = 0 ∧ e = 0 := by
  omega

/-- **Regime I `bad2_zv` Four-Zero-Digit & Zero-Carry Equivalence:**
Along `4 * x1 ≡ x2 [MOD 3^(j + 5)]`, vertex `(s, j)` and all three children `(s + 1, j + d)` (`d ∈ {0, 1, 2}`)
lie in `Z_V` iff horizontal carry `(4 * (x1 % 3^(j + 1))) / 3^(j + 1) = 0` and `(x1 / 3^(j + 1)) % 81 = 0`. -/
theorem bad2_zv_iff_four_zero_digits_and_zero_carry {j x1 x2 : ℕ}
    (hcong : 4 * x1 ≡ x2 [MOD 3 ^ (j + 5)]) :
    ((x1 / 3 ^ (j + 1)) % 9 = 0 ∧
      (x2 / 3 ^ (j + 1)) % 9 = 0 ∧
      (x2 / 3 ^ (j + 2)) % 9 = 0 ∧
      (x2 / 3 ^ (j + 3)) % 9 = 0) ↔
      ((4 * (x1 % 3 ^ (j + 1))) / 3 ^ (j + 1) = 0 ∧ (x1 / 3 ^ (j + 1)) % 81 = 0) := by
  set m : ℕ := 3 ^ (j + 1)
  set M5 : ℕ := 3 ^ (j + 5)
  have hm_pos : 0 < m := by positivity
  have hM5_eq : M5 = 81 * m := by
    dsimp [M5, m]; rw [show j + 5 = (j + 1) + 4 by omega, pow_add]; norm_num; ring
  have hx2_split : ((x2 / m) % 9 = 0 ∧ (x2 / 3 ^ (j + 2)) % 9 = 0 ∧ (x2 / 3 ^ (j + 3)) % 9 = 0) ↔
      (x2 / m) % 81 = 0 := by
    have h11 : (x2 / m) % 81 = 0 ↔ (x2 / m) % 9 = 0 ∧ (x2 / 3 ^ (j + 3)) % 9 = 0 := by
      have h := div_pow_mul_mod_eq_zero_iff x2 j 2 2
      norm_num at h
      simpa [m, show j + 2 + 1 = j + 3 by omega] using h
    constructor
    · rintro ⟨ha, _, hc⟩
      exact h11.mpr ⟨ha, hc⟩
    · intro h81
      have h9a : (x2 / m) % 9 = 0 := (h11.mp h81).1
      have h9c : (x2 / 3 ^ (j + 3)) % 9 = 0 := (h11.mp h81).2
      have hx2_rem : x2 % M5 < m := by
        have hdm : x2 % M5 = x2 % m + m * ((x2 / m) % 81) := by
          rw [hM5_eq, mul_comm 81 m]
          exact Nat.mod_mul
        rw [hdm, h81, mul_zero, add_zero]
        exact Nat.mod_lt _ hm_pos
      have hM_div : 9 * 3 ^ (j + 2) ∣ M5 := by
        refine ⟨3, ?_⟩
        dsimp [M5]
        rw [show j + 5 = (j + 2) + 3 by omega, pow_add]
        norm_num; ring
      obtain ⟨q, hq⟩ := hM_div
      have hlt_pow : x2 % M5 < 3 ^ (j + 2) := by
        refine lt_trans hx2_rem ?_
        dsimp [m]; rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]; omega
      have hq0 : (x2 % M5) / 3 ^ (j + 2) = 0 := Nat.div_eq_of_lt hlt_pow
      have hspl : x2 = x2 % M5 + 3 ^ (j + 2) * (9 * (q * (x2 / M5))) := by
        calc x2 = x2 % M5 + M5 * (x2 / M5) := (Nat.mod_add_div _ _).symm
          _ = x2 % M5 + (9 * 3 ^ (j + 2) * q) * (x2 / M5) := by rw [hq]
          _ = x2 % M5 + 3 ^ (j + 2) * (9 * (q * (x2 / M5))) := by ring
      have hdiv_eq : x2 / 3 ^ (j + 2) = 9 * (q * (x2 / M5)) := by
        conv_lhs => rw [hspl]
        rw [Nat.add_mul_div_left _ _ (by positivity), hq0, zero_add]
      have h9b : (x2 / 3 ^ (j + 2)) % 9 = 0 := by rw [hdiv_eq, Nat.mul_mod_right]
      exact ⟨h9a, h9b, h9c⟩
  rw [hx2_split]
  set a0 : ℕ := x1 % m
  set d : ℕ := (x1 / m) % 81
  set r0 : ℕ := (4 * a0) % m
  set q_H : ℕ := (4 * a0) / m
  have ha0_lt : a0 < m := Nat.mod_lt _ hm_pos
  have hqH_le : q_H ≤ 3 := by
    have h4lt : q_H < 4 := by dsimp [q_H]; rw [Nat.div_lt_iff_lt_mul hm_pos]; omega
    omega
  have hr0_lt : r0 < m := Nat.mod_lt _ hm_pos
  have h4a0_eq : 4 * a0 = r0 + q_H * m := by
    have h := (Nat.div_add_mod (4 * a0) m).symm
    dsimp [r0, q_H]; linarith [mul_comm m ((4 * a0) / m)]
  have hx1_mod : x1 % M5 = a0 + d * m := by
    dsimp [a0, d]
    rw [hM5_eq, mul_comm 81 m]
    have hsplit : x1 % (m * 81) = x1 % m + m * ((x1 / m) % 81) := Nat.mod_mul
    rw [hsplit, mul_comm m ((x1 / m) % 81)]
  have h4x1_eq : 4 * (x1 % M5) = r0 + m * (q_H + 4 * d) := by
    rw [hx1_mod]
    calc 4 * (a0 + d * m) = 4 * a0 + 4 * d * m := by ring
      _ = r0 + q_H * m + 4 * d * m := by rw [h4a0_eq]
      _ = r0 + m * (q_H + 4 * d) := by ring
  have h4x1_cong : r0 + m * (q_H + 4 * d) ≡ x2 [MOD M5] := by
    have h1 : x1 % M5 ≡ x1 [MOD M5] := Nat.mod_modEq x1 M5
    have h2 : 4 * (x1 % M5) ≡ x2 [MOD M5] := (h1.mul_left 4).trans hcong
    rwa [h4x1_eq] at h2
  have hrem_x2 : (r0 + m * (q_H + 4 * d)) % M5 = x2 % M5 := h4x1_cong
  have hdiv_x2 : (x2 / m) % 81 = (q_H + 4 * d) % 81 := by
    have hx2_m81 : (x2 % M5) / m = (x2 / m) % 81 := by
      have hdm : x2 % M5 = x2 % m + m * ((x2 / m) % 81) := by
        rw [hM5_eq, mul_comm 81 m]; exact Nat.mod_mul
      rw [hdm, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hm_pos), zero_add]
    have hL_m81 : ((r0 + m * (q_H + 4 * d)) % M5) / m = (q_H + 4 * d) % 81 := by
      have hmod_m : (r0 + m * (q_H + 4 * d)) % M5 = r0 + m * ((q_H + 4 * d) % 81) := by
        have h1 : r0 + m * (q_H + 4 * d) = r0 + m * ((q_H + 4 * d) % 81) + M5 * ((q_H + 4 * d) / 81) := by
          have hdm := (Nat.div_add_mod (q_H + 4 * d) 81).symm
          calc r0 + m * (q_H + 4 * d)
              = r0 + m * (81 * ((q_H + 4 * d) / 81) + (q_H + 4 * d) % 81) := by rw [← hdm]
            _ = r0 + m * ((q_H + 4 * d) % 81) + (81 * m) * ((q_H + 4 * d) / 81) := by ring
            _ = r0 + m * ((q_H + 4 * d) % 81) + M5 * ((q_H + 4 * d) / 81) := by rw [hM5_eq]
        have hlt_M5 : r0 + m * ((q_H + 4 * d) % 81) < M5 := by
          have hlt81 : (q_H + 4 * d) % 81 ≤ 80 := by omega
          nlinarith [hM5_eq, hr0_lt]
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_M5]
      rw [hmod_m, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hr0_lt, zero_add]
    rw [← hx2_m81, ← hrem_x2, hL_m81]
  have hd_mod9 : (x1 / m) % 9 = d % 9 := by
    dsimp [d]
    have h81 : (81 : ℕ) = 9 * 9 := by norm_num
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 9 ∣ 81)]
  rw [hd_mod9, hdiv_x2]
  have hd_lt81 : d < 81 := Nat.mod_lt _ (by norm_num)
  constructor
  · rintro ⟨hd9, h81⟩
    set e : ℕ := d / 9
    set Q : ℕ := (q_H + 4 * d) / 81
    have hd_eq : d = 9 * e := by
      have hdm : 9 * e + d % 9 = d := Nat.div_add_mod d 9
      rw [hd9, add_zero] at hdm
      exact hdm.symm
    have hsum_eq : q_H + 4 * d = 81 * Q := by
      have hdm : 81 * Q + (q_H + 4 * d) % 81 = q_H + 4 * d := Nat.div_add_mod (q_H + 4 * d) 81
      rw [h81, add_zero] at hdm
      exact hdm.symm
    rw [hd_eq] at hsum_eq
    have he_lt9 : e < 9 := by rw [hd_eq] at hd_lt81; omega
    have hsum36 : q_H + 36 * e = 81 * Q := by linarith [hsum_eq]
    obtain ⟨hq_eq0, he_eq0⟩ := qh_zero_of_mod81 hqH_le he_lt9 hsum36
    exact ⟨hq_eq0, by rw [hd_eq, he_eq0, mul_zero]⟩
  · rintro ⟨hq0, hd0⟩
    rw [hq0, hd0]
    simp

/-! ## 4. Endpoint Bézout Z_V Exclusion -/

/-- **Endpoint Bézout `Z_V` Quotient Bound:**
From `4^L * A = B_b < 3^(j_b + 1)` and `2^(2 * dP) * B_b ≡ 1 [MOD 3^(j_b + 3)]`,
`B_b ≠ 0` and there exists `Y : ℕ` with `2^(2 * dP) * B_b = 1 + 3^(j_b + 3) * Y` and `9 * Y < 2^(2 * dP)`. -/
theorem zv_bezout_endpoint_quotient_bound {dP L A B_b j_b : ℕ}
    (_h4L : 4 ^ L * A = B_b) (hB_lt : B_b < 3 ^ (j_b + 1))
    (hcong : 2 ^ (2 * dP) * B_b ≡ 1 [MOD 3 ^ (j_b + 3)]) :
    0 < B_b ∧ ∃ Y : ℕ, 2 ^ (2 * dP) * B_b = 1 + 3 ^ (j_b + 3) * Y ∧ 9 * Y < 2 ^ (2 * dP) := by
  set M3 : ℕ := 3 ^ (j_b + 3)
  have hM3_gt1 : 1 < M3 := by
    have : 27 ≤ 3 ^ (j_b + 3) := by
      calc (27 : ℕ) = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ (j_b + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hB_pos : 0 < B_b := by
    by_contra h0
    have hB0 : B_b = 0 := by omega
    rw [hB0, mul_zero] at hcong
    have : 0 = 1 % M3 := hcong
    rw [Nat.mod_eq_of_lt hM3_gt1] at this
    omega
  have h2_pos : 0 < 2 ^ (2 * dP) := by positivity
  have hrem : (2 ^ (2 * dP) * B_b) % M3 = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hM3_gt1] using hcong
  have hBeq : 2 ^ (2 * dP) * B_b = 1 + M3 * ((2 ^ (2 * dP) * B_b) / M3) := by
    have hdm := (Nat.div_add_mod (2 ^ (2 * dP) * B_b) M3).symm
    omega
  set Y : ℕ := (2 ^ (2 * dP) * B_b) / M3
  have hM3_eq : M3 = 9 * 3 ^ (j_b + 1) := by
    dsimp [M3]; rw [show j_b + 3 = (j_b + 1) + 2 by omega, pow_add]; norm_num; ring
  have hlt_pow : 1 + 9 * 3 ^ (j_b + 1) * Y < 2 ^ (2 * dP) * 3 ^ (j_b + 1) := by
    calc 1 + 9 * 3 ^ (j_b + 1) * Y = 1 + M3 * Y := by rw [hM3_eq]
      _ = 2 ^ (2 * dP) * B_b := hBeq.symm
      _ < 2 ^ (2 * dP) * 3 ^ (j_b + 1) := mul_lt_mul_of_pos_left hB_lt h2_pos
  have h9Y_lt : 9 * Y < 2 ^ (2 * dP) := by
    have h3_pos : 0 < 3 ^ (j_b + 1) := by positivity
    nlinarith
  exact ⟨hB_pos, Y, hBeq, h9Y_lt⟩

/-- **Unconditional Terminal-Column `Z_V` Exclusion:**
Under `zv_bezout_endpoint_quotient_bound`, `dP = 1` (`s_b = P - 1`) is impossible for all `j_b, L`,
and `dP = 0` (`s_b = P`) is impossible whenever `1 ≤ L`. -/
theorem zv_impossible_at_terminal_column {dP L A B_b j_b : ℕ}
    (h4L : 4 ^ L * A = B_b) (hB_lt : B_b < 3 ^ (j_b + 1))
    (hcong : 2 ^ (2 * dP) * B_b ≡ 1 [MOD 3 ^ (j_b + 3)]) :
    dP ≠ 1 ∧ (1 ≤ L → dP ≠ 0) := by
  obtain ⟨_, Y, hBeq, h9Y⟩ := zv_bezout_endpoint_quotient_bound h4L hB_lt hcong
  constructor
  · intro h1
    subst h1
    norm_num at h9Y hBeq
    have hY0 : Y = 0 := by omega
    rw [hY0, mul_zero, add_zero] at hBeq
    omega
  · intro hL h0
    subst h0
    norm_num at h9Y hBeq
    have hY0 : Y = 0 := by omega
    rw [hY0, mul_zero] at hBeq
    have hB1 : B_b = 1 := by omega
    have h4ge : 4 ≤ 4 ^ L := by
      calc (4 : ℕ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    have hA1 : 1 ≤ A := by
      by_contra hA0
      have : A = 0 := by omega
      rw [this, mul_zero] at h4L
      omega
    nlinarith

end

end CollatzAnalytic.CarryDigitTransducerAndEndpointZVBase

-- APAF Bioinformatics | CarryDigitTransducerAndEndpointZVBase.lean | Approved | 2026-12-18
