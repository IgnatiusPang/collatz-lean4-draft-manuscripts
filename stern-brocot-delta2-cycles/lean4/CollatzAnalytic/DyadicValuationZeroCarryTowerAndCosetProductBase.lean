/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CarryDigitTransducerAndEndpointZVBase
import CollatzAnalytic.PythagoreanTwinPairingAndGapKPersistenceBase

/-!
# Dyadic Valuation Trichotomy, Zero-Carry Tower, & 2^m-Coset Cyclotomic Product (`#591` Base 1)

Submodule 1 for `#591` (`CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore`):
1. **Exact `v_2(a) <-> q_H` Mod-`4` Trichotomy:** From `4 * a(s, j) = a(s + 1, j) + q_H(s, j) * 3^(j + 1)`
   (`q_H ≤ 3`), classifies `a(s + 1, j) % 2 = 1`, `% 4 = 2`, `% 4 = 0`, and exact `4 * a` scaling.
2. **`Z_4 ⊂ Z_V` Collapse of `Z_half`:** Characterises `4 ∣ a(s + 1, j + d)` (`d ∈ {0, 1, 2}`) iff
   `q_H(s, j) = 0 ∧ t_V(s, j) = 0 ∧ t_V(s, j + 1) = 0`, forcing both `(s, j)` and `(s + 1, j)` into `Z_V`.
3. **`4^t` Backward Zero-Carry Tower:** Proves `4^t ∣ a(s, j)` (`t ≤ s`) iff `q_H(s - ℓ, j) = 0` for
   all `1 ≤ ℓ ≤ t`, yielding `a(s, j) = 4^t * a(s - t, j)`.
4. **Exact `2^m`-Coset Cyclotomic Product Identity & Bound:** Proves the `2^d`-root product
   `|sin(2^d * θ)| / 2^(2^d - 1)` and lifts it to arbitrary `2^m`-cosets (`v < m ≤ k`, `a = 2^v * u`,
   odd `u`) bounded above by `(1 / 2) ^ (2^m - 2^v)`.
-/

namespace CollatzAnalytic.DyadicValuationZeroCarryTowerAndCosetProductBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.VerticalRecurrenceAndBaseThreeZeroBlockBase
open CollatzAnalytic.NearHalfParityAndExactFourPowZeroBlockBase
open CollatzAnalytic.CarryDigitTransducerAndEndpointZVBase

/-! ## 1. Mod-4 / v_2(a) Trichotomy & Z_4 Collapse of Z_half -/

private lemma mod4_trichotomy_arith (a1m4 qh c : ℕ) (ha1 : a1m4 < 4) (hq : qh ≤ 3) (hc : c = 1 ∨ c = 3)
    (hm : (a1m4 + (qh * c) % 4) % 4 = 0) :
    ((a1m4 % 2 = 1) ↔ (qh = 1 ∨ qh = 3)) ∧
    ((a1m4 = 2) ↔ (qh = 2)) ∧
    ((a1m4 = 0) ↔ (qh = 0)) := by
  rcases (by omega : qh = 0 ∨ qh = 1 ∨ qh = 2 ∨ qh = 3) with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl <;> omega

/-- **Exact `v_2(a) ↔ q_H` Mod-`4` Trichotomy:**
Across every `(inv2B, s, j)`, `q_H(s, j) ∈ {1, 3}` iff `a(s + 1, j)` is odd, `q_H(s, j) = 2` iff
`a(s + 1, j) ≡ 2 [MOD 4]`, and `q_H(s, j) = 0` iff `4 ∣ a(s + 1, j)` (in which case `a(s + 1, j) = 4 * a(s, j)`). -/
theorem gridSwapInvA_mod4_quotH_trichotomy (inv2B s j : ℕ) :
    (gridSwapInvA inv2B (s + 1) j % 2 = 1 ↔
      (gridSwapQuotH inv2B s j = 1 ∨ gridSwapQuotH inv2B s j = 3)) ∧
    (gridSwapInvA inv2B (s + 1) j % 4 = 2 ↔ gridSwapQuotH inv2B s j = 2) ∧
    (gridSwapInvA inv2B (s + 1) j % 4 = 0 ↔ gridSwapQuotH inv2B s j = 0) ∧
    (gridSwapQuotH inv2B s j = 0 → gridSwapInvA inv2B (s + 1) j = 4 * gridSwapInvA inv2B s j) := by
  have hh := gridSwapGen_horizontal_recurrence_and_parity (inv2B := inv2B) (M := j + 2) (s := s) (j := j) (by omega)
  have hq_le : gridSwapQuotH inv2B s j ≤ 3 := hh.1
  have h4a : 4 * gridSwapInvA inv2B s j =
      gridSwapInvA inv2B (s + 1) j + gridSwapQuotH inv2B s j * 3 ^ (j + 1) := hh.2.2.1
  have h3_odd : 3 ^ (j + 1) % 2 = 1 := by rw [Nat.pow_mod]; simp
  have h3_mod4 : 3 ^ (j + 1) % 4 = 1 ∨ 3 ^ (j + 1) % 4 = 3 := by omega
  have hm : (gridSwapInvA inv2B (s + 1) j % 4 +
      (gridSwapQuotH inv2B s j * (3 ^ (j + 1) % 4)) % 4) % 4 = 0 := by
    have h1 : (4 * gridSwapInvA inv2B s j) % 4 =
        (gridSwapInvA inv2B (s + 1) j + gridSwapQuotH inv2B s j * 3 ^ (j + 1)) % 4 :=
      congrArg (· % 4) h4a
    rw [Nat.mul_mod_right, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt (by omega : gridSwapQuotH inv2B s j < 4)] at h1
    exact h1.symm
  have htri := mod4_trichotomy_arith (gridSwapInvA inv2B (s + 1) j % 4)
    (gridSwapQuotH inv2B s j) (3 ^ (j + 1) % 4) (Nat.mod_lt _ (by decide)) hq_le h3_mod4 hm
  have hmod2 : gridSwapInvA inv2B (s + 1) j % 2 = (gridSwapInvA inv2B (s + 1) j % 4) % 2 := by omega
  refine ⟨?_, htri.2.1, htri.2.2, ?_⟩
  · rw [hmod2]; exact htri.1
  · intro hq0; rw [hq0, zero_mul, add_zero] at h4a; exact h4a.symm

/-- **`Z_4 ⊂ Z_V` Collapse of `Z_half`:**
`4 ∣ a(s + 1, j + d)` simultaneously for `d ∈ {0, 1, 2}` iff `q_H(s, j) = 0 ∧ t_V(s, j) = 0 ∧ t_V(s, j + 1) = 0`,
which also forces `t_V(s + 1, j) = 0 ∧ t_V(s + 1, j + 1) = 0` (putting both `(s, j)` and `(s + 1, j)` in `Z_V`). -/
theorem zhalf_mod4_triple_iff_zero_carry_and_zv_pair (inv2B s j : ℕ) :
    ((gridSwapInvA inv2B (s + 1) j % 4 = 0 ∧
        gridSwapInvA inv2B (s + 1) (j + 1) % 4 = 0 ∧
        gridSwapInvA inv2B (s + 1) (j + 2) % 4 = 0) ↔
      (gridSwapQuotH inv2B s j = 0 ∧
        gridSwapDigitV inv2B s j = 0 ∧
        gridSwapDigitV inv2B s (j + 1) = 0)) ∧
    ((gridSwapInvA inv2B (s + 1) j % 4 = 0 ∧
        gridSwapInvA inv2B (s + 1) (j + 1) % 4 = 0 ∧
        gridSwapInvA inv2B (s + 1) (j + 2) % 4 = 0) →
      gridSwapDigitV inv2B (s + 1) j = 0 ∧ gridSwapDigitV inv2B (s + 1) (j + 1) = 0) := by
  have t0 := gridSwapInvA_mod4_quotH_trichotomy inv2B s j
  have t1 := gridSwapInvA_mod4_quotH_trichotomy inv2B s (j + 1)
  have t2 := gridSwapInvA_mod4_quotH_trichotomy inv2B s (j + 2)
  have hv0 := gridSwapGen_vertical_recurrence (inv2B := inv2B) (M := j + 3) (s := s) (j := j) (by omega)
  have hv1 := gridSwapGen_vertical_recurrence (inv2B := inv2B) (M := j + 3) (s := s) (j := j + 1) (by omega)
  have hw0 := gridSwapGen_vertical_recurrence (inv2B := inv2B) (M := j + 3) (s := s + 1) (j := j) (by omega)
  have hw1 := gridSwapGen_vertical_recurrence (inv2B := inv2B) (M := j + 3) (s := s + 1) (j := j + 1) (by omega)
  have ha0 : gridSwapInvA inv2B s (j + 1) = gridSwapInvA inv2B s j + gridSwapDigitV inv2B s j * 3 ^ (j + 1) := hv0.2.1
  have ha1 : gridSwapInvA inv2B s (j + 2) = gridSwapInvA inv2B s (j + 1) + gridSwapDigitV inv2B s (j + 1) * 3 ^ (j + 2) := hv1.2.1
  have hb0 : gridSwapInvA inv2B (s + 1) (j + 1) = gridSwapInvA inv2B (s + 1) j + gridSwapDigitV inv2B (s + 1) j * 3 ^ (j + 1) := hw0.2.1
  have hb1 : gridSwapInvA inv2B (s + 1) (j + 2) = gridSwapInvA inv2B (s + 1) (j + 1) + gridSwapDigitV inv2B (s + 1) (j + 1) * 3 ^ (j + 2) := hw1.2.1
  have htr0 := carry_digit_transducer_exact inv2B s j
  have htr1 := carry_digit_transducer_exact inv2B s (j + 1)
  have hp0 : 0 < 3 ^ (j + 1) := by positivity
  have hp1 : 0 < 3 ^ (j + 2) := by positivity
  have hiff : (gridSwapInvA inv2B (s + 1) j % 4 = 0 ∧
      gridSwapInvA inv2B (s + 1) (j + 1) % 4 = 0 ∧
      gridSwapInvA inv2B (s + 1) (j + 2) % 4 = 0) ↔
      (gridSwapQuotH inv2B s j = 0 ∧
      gridSwapDigitV inv2B s j = 0 ∧
      gridSwapDigitV inv2B s (j + 1) = 0) := by
    rw [t0.2.2.1, t1.2.2.1, t2.2.2.1]
    constructor
    · rintro ⟨hq0, hq1, hq2⟩
      have he0 := t0.2.2.2 hq0
      have he1 := t1.2.2.2 hq1
      have he2 := t2.2.2.2 hq2
      have htv0_le := htr0.1
      have htv1_le := htr1.1
      have hd0 : gridSwapDigitV inv2B (s + 1) j * 3 ^ (j + 1) = 4 * gridSwapDigitV inv2B s j * 3 ^ (j + 1) := by
        linarith [hb0, ha0, he0, he1]
      have hd1 : gridSwapDigitV inv2B (s + 1) (j + 1) * 3 ^ (j + 2) = 4 * gridSwapDigitV inv2B s (j + 1) * 3 ^ (j + 2) := by
        linarith [hb1, ha1, he1, he2]
      have hc0 := mul_right_cancel₀ hp0.ne' hd0
      have hc1 := mul_right_cancel₀ hp1.ne' hd1
      have ht0_eq : 4 * gridSwapDigitV inv2B s j = gridSwapDigitV inv2B (s + 1) j + 3 * gridSwapQuotH inv2B s (j + 1) := by
        have := htr0.2.2.2.2.1; rw [hq0, add_zero] at this; exact this
      have ht1_eq : 4 * gridSwapDigitV inv2B s (j + 1) = gridSwapDigitV inv2B (s + 1) (j + 1) + 3 * gridSwapQuotH inv2B s (j + 2) := by
        have := htr1.2.2.2.2.1; rw [hq1, add_zero] at this; exact this
      have hdv0 : gridSwapDigitV inv2B (s + 1) j ≤ 2 := hw0.1
      have hdv1 : gridSwapDigitV inv2B (s + 1) (j + 1) ≤ 2 := hw1.1
      have hzero : ∀ x y : ℕ, y = 4 * x → y ≤ 2 → x = 0 := by omega
      exact ⟨hq0, hzero _ _ hc0 hdv0, hzero _ _ hc1 hdv1⟩
    · rintro ⟨hq0, htv0, htv1⟩
      have hadd0 : ∀ a b : ℕ, 0 = a + 3 * b → b = 0 := by omega
      have hq1 : gridSwapQuotH inv2B s (j + 1) = 0 := by
        have htr0_eq := htr0.2.2.2.2.1
        rw [hq0, htv0, mul_zero, add_zero] at htr0_eq
        exact hadd0 _ _ htr0_eq
      have hq2 : gridSwapQuotH inv2B s (j + 2) = 0 := by
        have htr1_eq := htr1.2.2.2.2.1
        rw [hq1, htv1, mul_zero, add_zero] at htr1_eq
        exact hadd0 _ _ htr1_eq
      exact ⟨hq0, hq1, hq2⟩
  refine ⟨hiff, fun h => ?_⟩
  obtain ⟨hq0, htv0, htv1⟩ := hiff.mp h
  have hq1 : gridSwapQuotH inv2B s (j + 1) = 0 := t1.2.2.1.mp h.2.1
  have hq2 : gridSwapQuotH inv2B s (j + 2) = 0 := t2.2.2.1.mp h.2.2
  have htr0_eq := htr0.2.2.2.2.1
  rw [hq0, htv0, hq1, mul_zero, add_zero] at htr0_eq
  have htr1_eq := htr1.2.2.2.2.1
  rw [hq1, htv1, hq2, mul_zero, add_zero] at htr1_eq
  exact ⟨(Nat.eq_zero_of_add_eq_zero_right htr0_eq.symm),
    (Nat.eq_zero_of_add_eq_zero_right htr1_eq.symm)⟩

/-! ## 2. Backward 4^t Zero-Carry Tower -/

/-- **Backward `4^t` Zero-Carry Tower:**
For every `t ≤ s`, `4^t ∣ a(s, j)` iff `q_H(s - ℓ, j) = 0` for all `1 ≤ ℓ ≤ t`, in which case
`a(s, j) = 4^t * a(s - t, j)`. -/
theorem four_pow_dvd_gridSwapInvA_iff_backward_zero_carries (inv2B s j : ℕ) :
    ∀ t : ℕ, t ≤ s →
      (4 ^ t ∣ gridSwapInvA inv2B s j ↔
        ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ t → gridSwapQuotH inv2B (s - ℓ) j = 0) ∧
      ((∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ t → gridSwapQuotH inv2B (s - ℓ) j = 0) →
        gridSwapInvA inv2B s j = 4 ^ t * gridSwapInvA inv2B (s - t) j) := by
  intro t
  induction t generalizing s with
  | zero =>
      intro _hs
      constructor
      · exact ⟨fun _ ℓ h1 h2 => by omega, fun _ => by simp⟩
      · intro _; simp
  | succ t' ih =>
      intro hs
      have htri := gridSwapInvA_mod4_quotH_trichotomy inv2B (s - 1) j
      have hs1 : (s - 1) + 1 = s := by omega
      rw [hs1] at htri
      have hs_sub : t' ≤ s - 1 := by omega
      obtain ⟨ih_iff, ih_eq⟩ := ih (s - 1) hs_sub
      have hiff : 4 ^ (t' + 1) ∣ gridSwapInvA inv2B s j ↔
          ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ t' + 1 → gridSwapQuotH inv2B (s - ℓ) j = 0 := by
        constructor
        · intro hdvd
          have h4dvd : 4 ∣ gridSwapInvA inv2B s j :=
            dvd_trans ⟨4 ^ t', by rw [pow_succ']⟩ hdvd
          have hq1 : gridSwapQuotH inv2B (s - 1) j = 0 := htri.2.2.1.mp (Nat.mod_eq_zero_of_dvd h4dvd)
          have ha_eq : gridSwapInvA inv2B s j = 4 * gridSwapInvA inv2B (s - 1) j := htri.2.2.2 hq1
          have hpowt_dvd : 4 ^ t' ∣ gridSwapInvA inv2B (s - 1) j := by
            obtain ⟨q, hq⟩ := hdvd
            refine ⟨q, ?_⟩
            rw [pow_succ'] at hq
            have hmul : 4 * gridSwapInvA inv2B (s - 1) j = 4 * (4 ^ t' * q) := by linarith
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hmul
          have hrest := ih_iff.mp hpowt_dvd
          intro ℓ h1 h2
          rcases (by omega : ℓ = 1 ∨ (2 ≤ ℓ ∧ ℓ ≤ t' + 1)) with rfl | ⟨h2l, hl⟩
          · exact hq1
          · have heq_sub : s - ℓ = (s - 1) - (ℓ - 1) := by omega
            rw [heq_sub]
            exact hrest (ℓ - 1) (by omega) (by omega)
        · intro hall
          have hq1 : gridSwapQuotH inv2B (s - 1) j = 0 := hall 1 (by omega) (by omega)
          have ha_eq : gridSwapInvA inv2B s j = 4 * gridSwapInvA inv2B (s - 1) j := htri.2.2.2 hq1
          have hrest_q : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ t' → gridSwapQuotH inv2B ((s - 1) - ℓ) j = 0 := by
            intro ℓ h1 h2
            rw [show (s - 1) - ℓ = s - (ℓ + 1) by omega]
            exact hall (ℓ + 1) (by omega) (by omega)
          have hdvd_t : 4 ^ t' ∣ gridSwapInvA inv2B (s - 1) j := ih_iff.mpr hrest_q
          obtain ⟨q, hq⟩ := hdvd_t
          refine ⟨q, ?_⟩
          rw [ha_eq, hq, pow_succ']
          ring
      refine ⟨hiff, fun hall => ?_⟩
      have hq1 : gridSwapQuotH inv2B (s - 1) j = 0 := hall 1 (by omega) (by omega)
      have ha_eq : gridSwapInvA inv2B s j = 4 * gridSwapInvA inv2B (s - 1) j := htri.2.2.2 hq1
      have hrest_q : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ t' → gridSwapQuotH inv2B ((s - 1) - ℓ) j = 0 := by
        intro ℓ h1 h2
        rw [show (s - 1) - ℓ = s - (ℓ + 1) by omega]
        exact hall (ℓ + 1) (by omega) (by omega)
      have heq_t := ih_eq hrest_q
      rw [ha_eq, heq_t, show (s - 1) - t' = s - (t' + 1) by omega, pow_succ']
      ring

/-! ## 3. Exact 2^m-Coset Cyclotomic Product Identity & Upper Bound -/

private lemma abs_sin_sub_int_mul_pi (θ : ℝ) (n : ℕ) :
    |Real.sin (θ - (n : ℝ) * Real.pi)| = |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n' ih =>
      rw [Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub, Real.sin_sub_pi, abs_neg, ih]

private lemma abs_cos_mul_cos_add_pi_div_two (α : ℝ) :
    |Real.cos α| * |Real.cos (α + Real.pi / 2)| = |Real.cos (2 * α - Real.pi / 2)| / 2 := by
  rw [Real.cos_add_pi_div_two, abs_neg, ← abs_mul, Real.cos_sub_pi_div_two, Real.sin_two_mul]
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_div]
  congr 1
  ring

/-- **Exact Cyclotomic `2^d`-Root Cosine Product Identity:**
For every `d ≥ 1` and `θ : ℝ`,
`∏ j ∈ Finset.range (2 ^ d), |Real.cos (θ + Real.pi * j / 2 ^ d)| = |Real.sin (2 ^ d * θ)| / 2 ^ (2 ^ d - 1)`. -/
theorem abs_cos_dyadic_roots_prod (d : ℕ) (hd : 1 ≤ d) : ∀ θ : ℝ,
    ∏ j ∈ Finset.range (2 ^ d), |Real.cos (θ + Real.pi * (j : ℝ) / (2 ^ d : ℝ))| =
      |Real.sin ((2 ^ d : ℝ) * θ)| / (2 ^ (2 ^ d - 1) : ℝ) := by
  induction d with
  | zero => omega
  | succ d' ih =>
      intro θ
      rcases eq_or_lt_of_le hd with h1 | hgt
      · have hd0 : d' = 0 := by omega
        subst hd0
        have h1 : ∏ j ∈ Finset.range (2 ^ 1), |Real.cos (θ + Real.pi * (j : ℝ) / (2 ^ 1 : ℝ))| =
            |Real.cos θ| * |Real.cos (θ + Real.pi / 2)| := by
          rw [show (2 ^ 1 : ℕ) = 2 by decide, Finset.prod_range_succ, Finset.prod_range_one]
          simp [mul_zero, zero_div, add_zero, mul_one]
        rw [h1, abs_cos_mul_cos_add_pi_div_two, Real.cos_sub_pi_div_two]
        simp [pow_one]
      · have hd1 : 1 ≤ d' := by omega
        have h2d_pos : (2 ^ d' : ℝ) ≠ 0 := by positivity
        have hsplit : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by rw [pow_succ']; ring
        have hprod_split :
            ∏ j ∈ Finset.range (2 ^ (d' + 1)), |Real.cos (θ + Real.pi * (j : ℝ) / (2 ^ (d' + 1) : ℝ))| =
              ∏ j ∈ Finset.range (2 ^ d'),
                (|Real.cos (θ + Real.pi * (j : ℝ) / (2 ^ (d' + 1) : ℝ))| *
                  |Real.cos (θ + Real.pi * ((2 ^ d' + j : ℕ) : ℝ) / (2 ^ (d' + 1) : ℝ))|) := by
          rw [hsplit, Finset.prod_range_add, Finset.prod_mul_distrib]
        have hpair : ∀ j ∈ Finset.range (2 ^ d'),
            |Real.cos (θ + Real.pi * (j : ℝ) / (2 ^ (d' + 1) : ℝ))| *
              |Real.cos (θ + Real.pi * ((2 ^ d' + j : ℕ) : ℝ) / (2 ^ (d' + 1) : ℝ))| =
            (1 / 2 : ℝ) * |Real.cos ((2 * θ - Real.pi / 2) + Real.pi * (j : ℝ) / (2 ^ d' : ℝ))| := by
          intro j _
          have harg1 : θ + Real.pi * ((2 ^ d' + j : ℕ) : ℝ) / (2 ^ (d' + 1) : ℝ) =
              (θ + Real.pi * (j : ℝ) / (2 ^ (d' + 1) : ℝ)) + Real.pi / 2 := by
            push_cast
            rw [pow_succ]
            field_simp [h2d_pos]
            ring
          have harg2 : 2 * (θ + Real.pi * (j : ℝ) / (2 ^ (d' + 1) : ℝ)) - Real.pi / 2 =
              (2 * θ - Real.pi / 2) + Real.pi * (j : ℝ) / (2 ^ d' : ℝ) := by
            rw [pow_succ]
            field_simp [h2d_pos]
            ring
          rw [harg1, abs_cos_mul_cos_add_pi_div_two, harg2]
          ring
        rw [hprod_split, Finset.prod_congr rfl hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        rw [ih hd1 (2 * θ - Real.pi / 2)]
        have hsin_eq : |Real.sin ((2 ^ d' : ℝ) * (2 * θ - Real.pi / 2))| =
            |Real.sin ((2 ^ (d' + 1) : ℝ) * θ)| := by
          have harg : (2 ^ d' : ℝ) * (2 * θ - Real.pi / 2) =
              (2 ^ (d' + 1) : ℝ) * θ - ((2 ^ (d' - 1) : ℕ) : ℝ) * Real.pi := by
            have h2a : (2 ^ (d' + 1) : ℝ) = 2 * (2 ^ d' : ℝ) := by
              rw [pow_succ]; ring
            have h2b : (2 ^ d' : ℝ) = 2 * ((2 ^ (d' - 1) : ℕ) : ℝ) := by
              have hnat : 2 ^ d' = 2 * 2 ^ (d' - 1) := by
                have hd_eq : (d' - 1) + 1 = d' := by omega
                calc 2 ^ d' = 2 ^ ((d' - 1) + 1) := by rw [hd_eq]
                  _ = 2 ^ (d' - 1) * 2 := pow_succ 2 (d' - 1)
                  _ = 2 * 2 ^ (d' - 1) := mul_comm _ _
              exact_mod_cast hnat
            rw [h2a]
            linarith [show (2 ^ d' : ℝ) * (Real.pi / 2) = ((2 ^ (d' - 1) : ℕ) : ℝ) * Real.pi by
              rw [h2b]; ring]
          rw [harg, abs_sin_sub_int_mul_pi]
        rw [hsin_eq]
        have h1_le_2d : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
        have hpow_comb : (2 : ℝ) ^ (2 ^ d') * (2 ^ (2 ^ d' - 1) : ℝ) = (2 ^ (2 ^ (d' + 1) - 1) : ℝ) := by
          norm_cast
          rw [← pow_add]
          congr 1
          omega
        calc (1 / 2 : ℝ) ^ 2 ^ d' * (|Real.sin ((2 ^ (d' + 1) : ℝ) * θ)| / (2 ^ (2 ^ d' - 1) : ℝ))
            = |Real.sin ((2 ^ (d' + 1) : ℝ) * θ)| / ((2 : ℝ) ^ (2 ^ d') * (2 ^ (2 ^ d' - 1) : ℝ)) := by
                rw [one_div, inv_pow]; ring
          _ = |Real.sin ((2 ^ (d' + 1) : ℝ) * θ)| / (2 ^ (2 ^ (d' + 1) - 1) : ℝ) := by
                rw [hpow_comb]

/-- **Exact `2^m`-Coset Cyclotomic Product & Exponential Contraction Bound:**
For any `m ≤ k`, `v < m`, and `a = 2^v * u` with `u` odd (`u % 2 = 1`), the `2^m`-coset product
over `t ∈ [0, 2^m)` equals `(|sin(π * 2^(m - v) * r * a / 2^k)| / 2^(2^(m - v) - 1))^(2^v)` and is
bounded by `(1 / 2) ^ (2^m - 2^v)`. -/
theorem dyadic_coset_abs_cos_prod_eq_and_le {k m v u r : ℕ}
    (hm_le : m ≤ k) (hv_lt : v < m) (hu_odd : u % 2 = 1) :
    let a : ℕ := 2 ^ v * u
    (∏ t ∈ Finset.range (2 ^ m),
        |Real.cos (Real.pi * (((r + t * 2 ^ (k - m)) * a : ℕ) : ℝ) / (2 ^ k : ℝ))|) =
      (|Real.sin (Real.pi * ((2 ^ (m - v) * r * a : ℕ) : ℝ) / (2 ^ k : ℝ))| /
        (2 ^ (2 ^ (m - v) - 1) : ℝ)) ^ (2 ^ v) ∧
    (∏ t ∈ Finset.range (2 ^ m),
        |Real.cos (Real.pi * (((r + t * 2 ^ (k - m)) * a : ℕ) : ℝ) / (2 ^ k : ℝ))|) ≤
      (1 / 2 : ℝ) ^ (2 ^ m - 2 ^ v) := by
  dsimp only
  set a : ℕ := 2 ^ v * u
  set d : ℕ := m - v
  have hd1 : 1 ≤ d := by omega
  have hm_eq : m = d + v := by omega
  have h2m_eq : 2 ^ m = 2 ^ v * 2 ^ d := by rw [hm_eq, pow_add]; ring
  set θ : ℝ := Real.pi * ((r * a : ℕ) : ℝ) / (2 ^ k : ℝ)
  have h2k_pos : (2 ^ k : ℝ) ≠ 0 := by positivity
  have h2d_pos : (2 ^ d : ℝ) ≠ 0 := by positivity
  have hterm_eq : ∀ t : ℕ,
      |Real.cos (Real.pi * (((r + t * 2 ^ (k - m)) * a : ℕ) : ℝ) / (2 ^ k : ℝ))| =
        |Real.cos (θ + Real.pi * ((t * u % 2 ^ d : ℕ) : ℝ) / (2 ^ d : ℝ))| := by
    intro t
    have hkd : 2 ^ (k - m) * 2 ^ v = 2 ^ (k - d) := by
      rw [← pow_add]; congr 1; omega
    have hk_eq : 2 ^ k = 2 ^ d * 2 ^ (k - d) := by
      rw [← pow_add]; congr 1; omega
    have htu : t * 2 ^ (k - m) * a = (t * u) * 2 ^ (k - d) := by
      dsimp [a]
      calc t * 2 ^ (k - m) * (2 ^ v * u) = (t * u) * (2 ^ (k - m) * 2 ^ v) := by ring
        _ = (t * u) * 2 ^ (k - d) := by rw [hkd]
    set q : ℕ := (t * u) / 2 ^ d
    set s : ℕ := (t * u) % 2 ^ d
    have htu_div : t * u = s + q * 2 ^ d := by
      dsimp [q, s]
      have h := Nat.div_add_mod (t * u) (2 ^ d)
      linarith [mul_comm (2 ^ d) (t * u / 2 ^ d)]
    have harg : Real.pi * (((r + t * 2 ^ (k - m)) * a : ℕ) : ℝ) / (2 ^ k : ℝ) =
        (θ + Real.pi * (s : ℝ) / (2 ^ d : ℝ)) + (q : ℝ) * Real.pi := by
      have hadd_nat : (r + t * 2 ^ (k - m)) * a = r * a + (s + q * 2 ^ d) * 2 ^ (k - d) := by
        rw [add_mul, htu, htu_div]
      rw [hadd_nat]
      have hk_r : (2 ^ k : ℝ) = (2 ^ d : ℝ) * (2 ^ (k - d) : ℝ) := by exact_mod_cast hk_eq
      have h2kd_pos : (2 ^ (k - d) : ℝ) ≠ 0 := by positivity
      push_cast
      dsimp [θ]
      push_cast
      calc Real.pi * (((r : ℝ) * (a : ℝ)) + ((s : ℝ) + (q : ℝ) * (2 ^ d : ℝ)) * (2 ^ (k - d) : ℝ)) / (2 ^ k : ℝ)
          = Real.pi * ((r : ℝ) * (a : ℝ)) / (2 ^ k : ℝ) +
              Real.pi * (((s : ℝ) + (q : ℝ) * (2 ^ d : ℝ)) * (2 ^ (k - d) : ℝ)) / (2 ^ k : ℝ) := by
              rw [mul_add, add_div]
        _ = (Real.pi * ((r : ℝ) * (a : ℝ)) / (2 ^ k : ℝ) + Real.pi * (s : ℝ) / (2 ^ d : ℝ)) + (q : ℝ) * Real.pi := by
              rw [hk_r]
              field_simp [h2d_pos, h2kd_pos]
              ring
    rw [harg]
    have hc_per : ∀ x : ℝ, |Real.cos (x + (q : ℝ) * Real.pi)| = |Real.cos x| := fun x => by
      induction q with
      | zero => simp
      | succ q' ihq => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, abs_neg, ihq]
    exact hc_per _
  have hprod_mul_range : ∀ (A B : ℕ) (f : ℕ → ℝ),
      ∏ t ∈ Finset.range (A * B), f t = ∏ q ∈ Finset.range A, ∏ s ∈ Finset.range B, f (q * B + s) := by
    intro A B f
    induction A with
    | zero => simp
    | succ A' ihA =>
        rw [Nat.succ_mul, Finset.prod_range_add, Finset.prod_range_succ, ihA]
  have hprod_split :
      ∏ t ∈ Finset.range (2 ^ m),
          |Real.cos (Real.pi * (((r + t * 2 ^ (k - m)) * a : ℕ) : ℝ) / (2 ^ k : ℝ))| =
        ∏ _q ∈ Finset.range (2 ^ v),
          ∏ s ∈ Finset.range (2 ^ d),
            |Real.cos (θ + Real.pi * ((s * u % 2 ^ d : ℕ) : ℝ) / (2 ^ d : ℝ))| := by
    have h1 : ∏ t ∈ Finset.range (2 ^ m),
          |Real.cos (Real.pi * (((r + t * 2 ^ (k - m)) * a : ℕ) : ℝ) / (2 ^ k : ℝ))| =
        ∏ t ∈ Finset.range (2 ^ v * 2 ^ d),
          |Real.cos (θ + Real.pi * ((t * u % 2 ^ d : ℕ) : ℝ) / (2 ^ d : ℝ))| := by
      rw [← h2m_eq]
      exact Finset.prod_congr rfl fun t _ => hterm_eq t
    rw [h1, hprod_mul_range (2 ^ v) (2 ^ d)]
    refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun s _ => ?_
    have hm_eq_mod : (q * 2 ^ d + s) * u % 2 ^ d = s * u % 2 ^ d := by
      rw [add_mul, mul_assoc, mul_comm (2 ^ d) u, ← mul_assoc, add_comm, Nat.add_mul_mod_self_right]
    rw [hm_eq_mod]
  have hcop : Nat.Coprime u (2 ^ d) := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu_odd)).symm.pow_right d
  have hperm : ∏ s ∈ Finset.range (2 ^ d),
        |Real.cos (θ + Real.pi * ((s * u % 2 ^ d : ℕ) : ℝ) / (2 ^ d : ℝ))| =
      ∏ j ∈ Finset.range (2 ^ d), |Real.cos (θ + Real.pi * (j : ℝ) / (2 ^ d : ℝ))| := by
    refine Finset.prod_bij (fun s _ => s * u % 2 ^ d) ?_ ?_ ?_ ?_
    · intro s _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 : s₁ < 2 ^ d := Finset.mem_range.mp hs₁
      have h2 : s₂ < 2 ^ d := Finset.mem_range.mp hs₂
      have hm_eq : s₁ * u ≡ s₂ * u [MOD 2 ^ d] := heq
      have hm_cancel : s₁ ≡ s₂ [MOD 2 ^ d] := Nat.ModEq.cancel_right_of_coprime hcop.symm hm_eq
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm_cancel
      exact hm_cancel
    · intro j hj
      have hj_lt : j < 2 ^ d := Finset.mem_range.mp hj
      let f : Fin (2 ^ d) → Fin (2 ^ d) := fun s => ⟨s.val * u % 2 ^ d, Nat.mod_lt _ (by positivity)⟩
      have hf_inj : Function.Injective f := by
        intro s₁ s₂ heq
        have heq_val : s₁.val * u ≡ s₂.val * u [MOD 2 ^ d] := congrArg Fin.val heq
        have hm_cancel : s₁.val ≡ s₂.val [MOD 2 ^ d] := Nat.ModEq.cancel_right_of_coprime hcop.symm heq_val
        rw [Nat.ModEq, Nat.mod_eq_of_lt s₁.isLt, Nat.mod_eq_of_lt s₂.isLt] at hm_cancel
        exact Fin.ext hm_cancel
      obtain ⟨s, hs_eq⟩ := (Finite.injective_iff_bijective.mp hf_inj).2 ⟨j, hj_lt⟩
      exact ⟨s.val, Finset.mem_range.mpr s.isLt, congrArg Fin.val hs_eq⟩
    · intro s _; rfl
  have hid : (∏ t ∈ Finset.range (2 ^ m),
        |Real.cos (Real.pi * (((r + t * 2 ^ (k - m)) * a : ℕ) : ℝ) / (2 ^ k : ℝ))|) =
      (|Real.sin (Real.pi * ((2 ^ (m - v) * r * a : ℕ) : ℝ) / (2 ^ k : ℝ))| /
        (2 ^ (2 ^ (m - v) - 1) : ℝ)) ^ (2 ^ v) := by
    rw [hprod_split]
    simp_rw [hperm, abs_cos_dyadic_roots_prod d hd1 θ]
    rw [Finset.prod_const, Finset.card_range]
    have hsin_arg : (2 ^ d : ℝ) * θ = Real.pi * ((2 ^ (m - v) * r * a : ℕ) : ℝ) / (2 ^ k : ℝ) := by
      dsimp [θ, d]; push_cast; ring
    rw [hsin_arg]
  refine ⟨hid, ?_⟩
  rw [hid]
  have hle_base : |Real.sin (Real.pi * ((2 ^ (m - v) * r * a : ℕ) : ℝ) / (2 ^ k : ℝ))| /
        (2 ^ (2 ^ (m - v) - 1) : ℝ) ≤
      (1 / 2 : ℝ) ^ (2 ^ (m - v) - 1) := by
    have hdiv := div_le_div_of_nonneg_right
      (Real.abs_sin_le_one (Real.pi * ((2 ^ (m - v) * r * a : ℕ) : ℝ) / (2 ^ k : ℝ)))
      (by positivity : (0 : ℝ) ≤ (2 ^ (2 ^ (m - v) - 1) : ℝ))
    refine hdiv.trans_eq ?_
    simp [one_div]
  have hpow := pow_le_pow_left₀ (by positivity) hle_base (2 ^ v)
  refine hpow.trans_eq ?_
  rw [← pow_mul]
  congr 1
  have h1_le_2d : 1 ≤ 2 ^ (m - v) := Nat.one_le_two_pow
  calc (2 ^ (m - v) - 1) * 2 ^ v
      = 2 ^ (m - v) * 2 ^ v - 1 * 2 ^ v := Nat.mul_sub_right_distrib (2 ^ (m - v)) 1 (2 ^ v)
    _ = 2 ^ m - 2 ^ v := by rw [← pow_add, show m - v + v = m by omega, one_mul]

end

end CollatzAnalytic.DyadicValuationZeroCarryTowerAndCosetProductBase

-- APAF Bioinformatics | DyadicValuationZeroCarryTowerAndCosetProductBase.lean | Approved | 2026-12-19
