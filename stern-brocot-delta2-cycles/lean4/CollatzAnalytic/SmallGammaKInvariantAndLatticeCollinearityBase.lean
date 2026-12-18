/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.NearHalfParityAndExactFourPowZeroBlockBase

/-!
# Small-Gamma K(s, j) Conservation, Trap Escape, & 2x2 Lattice Collinearity (`#589` Base 2)

Submodule 2 for `#589` (`AllFrequencyThreeRegimeSupermartingaleCore`):
1. **Universal `smallGammaK` Integrality & Size Bound:** Defines `smallGammaK` and proves exact
   `2^k` divisibility, `|K| * C < 2 * 3^(j + 1)`, `3^(j + 1) ∣ 2^(u + k) * K - xi`, and `K ≠ 0`.
2. **Zero-Wraparound `K(s + 1, j + d) = 4 * K(s, j)` Conservation:** Proves `4`-scaling across all
   three quiet moves `d ∈ {0, 1, 2}` (`C ≥ 9, 11, 22`) and lifts by induction along quiet paths.
3. **Horizontal `4x` Trap Escape & `xi = 1` Vertical Break:** Proves `4x` exponential escape
   outside `[-xi, 0]` and contradiction for `xi = 1`, `t_V = 1`.
4. **Exact `2 x 2` Lattice Collinearity & Primitive-Line Dichotomy:** Proves `K₁ * xi₂ = K₂ * xi₁`
   when `|K₁ * xi₂ - K₂ * xi₁| < 3^(j_b + 1)` and collapses collinear box points onto `ℤ * (K₀, xi₀)`.
-/

namespace CollatzAnalytic.SmallGammaKInvariantAndLatticeCollinearityBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.VerticalRecurrenceAndBaseThreeZeroBlockBase
open CollatzAnalytic.NearHalfParityAndExactFourPowZeroBlockBase

/-! ## 1. Universal K(s, j) Definition, Integrality, Size, & Congruence -/

/-- Exact Regime III invariant `K(s, j) = (3^(j + 1) * eps + xi * a) / 2^k` in `ℤ`. -/
def smallGammaK (j k : ℕ) (eps xi : ℤ) (a : ℕ) : ℤ :=
  ((3 : ℤ) ^ (j + 1) * eps + xi * (a : ℤ)) / (2 : ℤ) ^ k

/-- **Universal `K(s, j)` Integrality, Size, Congruence, & Nonvanishing:**
From window law `2^k ∣ a + 3^(j + 1) * W` and phase shift `2^k ∣ eps - xi * W`, `smallGammaK`
is an exact quotient (`2^k * K = 3^(j + 1) * eps + xi * a`), satisfies `|K| * C < 2 * 3^(j + 1)` at
quiet vertices, obeys `3^(j + 1) ∣ 2^(u + k) * K - xi`, and is nonzero when `0 < |xi| < 3^(j + 1)`. -/
theorem smallGammaK_exact_dvd_and_bound {j k u a : ℕ} {eps xi W C : ℤ}
    (hC : 0 ≤ C) (ha : a < 3 ^ (j + 1))
    (hwin : (2 : ℤ) ^ k ∣ (a : ℤ) + (3 : ℤ) ^ (j + 1) * W)
    (heps : (2 : ℤ) ^ k ∣ eps - xi * W)
    (hq_eps : |eps| * C < (2 : ℤ) ^ k)
    (hq_xi : |xi| * C < (2 : ℤ) ^ k)
    (hxi_pos : 0 < |xi|) (hxi_lt : |xi| < (3 : ℤ) ^ (j + 1))
    (hinv : (3 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ u * (a : ℤ) - 1) :
    let K := smallGammaK j k eps xi a
    (2 : ℤ) ^ k ∣ (3 : ℤ) ^ (j + 1) * eps + xi * (a : ℤ) ∧
      (2 : ℤ) ^ k * K = (3 : ℤ) ^ (j + 1) * eps + xi * (a : ℤ) ∧
      |K| * C < 2 * (3 : ℤ) ^ (j + 1) ∧
      (3 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ (u + k) * K - xi ∧
      K ≠ 0 := by
  dsimp only
  set K : ℤ := smallGammaK j k eps xi a
  have hdvd_num : (2 : ℤ) ^ k ∣ (3 : ℤ) ^ (j + 1) * eps + xi * (a : ℤ) := by
    have heq : (3 : ℤ) ^ (j + 1) * eps + xi * (a : ℤ) =
        (3 : ℤ) ^ (j + 1) * (eps - xi * W) + xi * ((a : ℤ) + (3 : ℤ) ^ (j + 1) * W) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right heps _) (dvd_mul_of_dvd_right hwin _)
  have hmul : (2 : ℤ) ^ k * K = (3 : ℤ) ^ (j + 1) * eps + xi * (a : ℤ) := by
    dsimp [K, smallGammaK]
    exact Int.mul_ediv_cancel' hdvd_num
  have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ (j + 1) := by positivity
  have ha_nonneg : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
  have ha_lt : (a : ℤ) < (3 : ℤ) ^ (j + 1) := by exact_mod_cast ha
  have hbound : |K| * C < 2 * (3 : ℤ) ^ (j + 1) := by
    have hmul_abs : (2 : ℤ) ^ k * |K| = |(3 : ℤ) ^ (j + 1) * eps + xi * (a : ℤ)| := by
      calc (2 : ℤ) ^ k * |K| = |(2 : ℤ) ^ k| * |K| := by rw [abs_of_pos h2k_pos]
        _ = |(2 : ℤ) ^ k * K| := (abs_mul _ _).symm
        _ = |(3 : ℤ) ^ (j + 1) * eps + xi * (a : ℤ)| := by rw [hmul]
    have htri : (2 : ℤ) ^ k * |K| * C ≤
        (3 : ℤ) ^ (j + 1) * (|eps| * C) + (a : ℤ) * (|xi| * C) := by
      have h1 : |(3 : ℤ) ^ (j + 1) * eps + xi * (a : ℤ)| ≤
          |(3 : ℤ) ^ (j + 1) * eps| + |xi * (a : ℤ)| := abs_add_le _ _
      have h2 : |(3 : ℤ) ^ (j + 1) * eps| = (3 : ℤ) ^ (j + 1) * |eps| := by
        rw [abs_mul, abs_of_pos h3_pos]
      have h3 : |xi * (a : ℤ)| = |xi| * (a : ℤ) := by
        rw [abs_mul, abs_of_nonneg ha_nonneg]
      have h4 := mul_le_mul_of_nonneg_right (hmul_abs ▸ h1) hC
      nlinarith
    have hlt_rhs : (3 : ℤ) ^ (j + 1) * (|eps| * C) + (a : ℤ) * (|xi| * C) <
        2 * (3 : ℤ) ^ (j + 1) * (2 : ℤ) ^ k := by
      have hA : (3 : ℤ) ^ (j + 1) * (|eps| * C) < (3 : ℤ) ^ (j + 1) * (2 : ℤ) ^ k :=
        mul_lt_mul_of_pos_left hq_eps h3_pos
      have hB : (a : ℤ) * (|xi| * C) < (3 : ℤ) ^ (j + 1) * (2 : ℤ) ^ k := by
        have h1 : (a : ℤ) * (|xi| * C) ≤ (a : ℤ) * (2 : ℤ) ^ k :=
          mul_le_mul_of_nonneg_left hq_xi.le ha_nonneg
        have h2 : (a : ℤ) * (2 : ℤ) ^ k < (3 : ℤ) ^ (j + 1) * (2 : ℤ) ^ k :=
          mul_lt_mul_of_pos_right ha_lt h2k_pos
        linarith
      linarith
    have hlt_scaled : (2 : ℤ) ^ k * (|K| * C) < (2 : ℤ) ^ k * (2 * (3 : ℤ) ^ (j + 1)) := by
      linarith
    exact lt_of_mul_lt_mul_left hlt_scaled h2k_pos.le
  have hcong : (3 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ (u + k) * K - xi := by
    have heq : (2 : ℤ) ^ (u + k) * K - xi =
        (2 : ℤ) ^ u * ((2 : ℤ) ^ k * K) - xi := by rw [pow_add]; ring
    rw [heq, hmul]
    have heq2 : (2 : ℤ) ^ u * ((3 : ℤ) ^ (j + 1) * eps + xi * (a : ℤ)) - xi =
        (3 : ℤ) ^ (j + 1) * ((2 : ℤ) ^ u * eps) + xi * ((2 : ℤ) ^ u * (a : ℤ) - 1) := by ring
    rw [heq2]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hinv _)
  have hK_ne : K ≠ 0 := by
    intro hK0
    rw [hK0, mul_zero, zero_sub, dvd_neg] at hcong
    have hdvd_abs : (3 : ℤ) ^ (j + 1) ∣ |xi| := by
      rcases abs_choice xi with h | h <;> rw [h]
      · exact hcong
      · exact dvd_neg.mpr hcong
    have hle : (3 : ℤ) ^ (j + 1) ≤ |xi| := Int.le_of_dvd hxi_pos hdvd_abs
    omega
  exact ⟨hdvd_num, hmul, hbound, hcong, hK_ne⟩

/-! ## 2. Exact Zero-Wraparound Conservation K(s + 1, j + d) = 4 * K(s, j) -/

/-- **Exact `4`-Scaling Step Across `d ∈ {0, 1, 2}`:**
Whenever `2^k * K₀ = 3^(j₀ + 1) * eps₀ + xi * a₀`, `2^k * K₁ = 3^(j₀ + d + 1) * eps₁ + xi * a₁`,
and `a₁ - 4 * a₀ = c_step * 3^(j₀ + 1)` satisfies `3^d * |eps₁| + 4 * |eps₀| + |c_step| * |xi| ≤ C_step * max_err`
with total bound `< 2^k` (e.g. `C ≥ 9` for `d = 0`, `C ≥ 11` for `d = 1`, `C ≥ 22` for `d = 2`),
zero wraparound forces exact equality `K₁ = 4 * K₀`. -/
theorem smallGammaK_step_four_mul {j0 d k : ℕ} {K0 K1 eps0 eps1 xi c_step C : ℤ}
    {a0 a1 : ℕ}
    (hd : d ≤ 2) (hC_step : 3 ^ d + 4 + |c_step| ≤ C)
    (hmul0 : (2 : ℤ) ^ k * K0 = (3 : ℤ) ^ (j0 + 1) * eps0 + xi * (a0 : ℤ))
    (hmul1 : (2 : ℤ) ^ k * K1 = (3 : ℤ) ^ (j0 + d + 1) * eps1 + xi * (a1 : ℤ))
    (ha_step : (a1 : ℤ) - 4 * (a0 : ℤ) = c_step * (3 : ℤ) ^ (j0 + 1))
    (hq0 : |eps0| * C < (2 : ℤ) ^ k) (hq1 : |eps1| * C < (2 : ℤ) ^ k)
    (hq_xi : |xi| * C < (2 : ℤ) ^ k) :
    K1 = 4 * K0 := by
  set R : ℤ := (3 : ℤ) ^ d * eps1 - 4 * eps0 + c_step * xi
  have hdiff : (2 : ℤ) ^ k * (K1 - 4 * K0) = (3 : ℤ) ^ (j0 + 1) * R := by
    have hpow3 : (3 : ℤ) ^ (j0 + d + 1) = (3 : ℤ) ^ (j0 + 1) * (3 : ℤ) ^ d := by
      rw [show j0 + d + 1 = (j0 + 1) + d by omega, pow_add]
    calc (2 : ℤ) ^ k * (K1 - 4 * K0)
        = (2 : ℤ) ^ k * K1 - 4 * ((2 : ℤ) ^ k * K0) := by ring
      _ = ((3 : ℤ) ^ (j0 + d + 1) * eps1 + xi * (a1 : ℤ)) -
            4 * ((3 : ℤ) ^ (j0 + 1) * eps0 + xi * (a0 : ℤ)) := by rw [hmul1, hmul0]
      _ = (3 : ℤ) ^ (j0 + 1) * ((3 : ℤ) ^ d * eps1) - 4 * (3 : ℤ) ^ (j0 + 1) * eps0 +
            xi * ((a1 : ℤ) - 4 * (a0 : ℤ)) := by rw [hpow3]; ring
      _ = (3 : ℤ) ^ (j0 + 1) * R := by rw [ha_step]; dsimp [R]; ring
  have hdvd_2k_mul : (2 : ℤ) ^ k ∣ (3 : ℤ) ^ (j0 + 1) * R := ⟨K1 - 4 * K0, hdiff.symm⟩
  have hcop : IsCoprime ((2 : ℤ) ^ k) ((3 : ℤ) ^ (j0 + 1)) := by
    have h23 : Nat.Coprime (2 ^ k) (3 ^ (j0 + 1)) := ((by decide : Nat.Coprime 2 3)).pow k (j0 + 1)
    exact_mod_cast h23.isCoprime
  have hdvd_R : (2 : ℤ) ^ k ∣ R := hcop.dvd_of_dvd_mul_left hdvd_2k_mul
  have hR_lt : |R| < (2 : ℤ) ^ k := by
    have hC_pos : 0 < C := by
      have : (0 : ℤ) ≤ |c_step| := abs_nonneg _
      have : (1 : ℤ) ≤ (3 : ℤ) ^ d := one_le_pow₀ (by norm_num)
      linarith
    have h3d_pos : (0 : ℤ) ≤ (3 : ℤ) ^ d := by positivity
    have htri : |R| ≤ (3 : ℤ) ^ d * |eps1| + 4 * |eps0| + |c_step| * |xi| := by
      have h1 := abs_add_le ((3 : ℤ) ^ d * eps1 - 4 * eps0) (c_step * xi)
      have h2 := abs_sub ((3 : ℤ) ^ d * eps1) (4 * eps0)
      rw [abs_mul, abs_of_nonneg h3d_pos] at h2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)] at h2
      rw [abs_mul] at h1
      dsimp [R]; linarith
    have hmul_C : |R| * C < C * (2 : ℤ) ^ k := by
      have hle_sum := mul_le_mul_of_nonneg_right htri hC_pos.le
      have h1 : (3 : ℤ) ^ d * (|eps1| * C) ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ k :=
        mul_le_mul_of_nonneg_left hq1.le h3d_pos
      have h2 : 4 * (|eps0| * C) < 4 * (2 : ℤ) ^ k := by linarith
      have h3 : |c_step| * (|xi| * C) ≤ |c_step| * (2 : ℤ) ^ k :=
        mul_le_mul_of_nonneg_left hq_xi.le (abs_nonneg _)
      have h4 : ((3 : ℤ) ^ d + 4 + |c_step|) * (2 : ℤ) ^ k ≤ C * (2 : ℤ) ^ k :=
        mul_le_mul_of_nonneg_right hC_step (by positivity)
      nlinarith
    nlinarith
  have hR0 : R = 0 := by
    by_contra hne
    have hpos : 0 < |R| := abs_pos.mpr hne
    have hdvd_abs : (2 : ℤ) ^ k ∣ |R| := by
      rcases abs_choice R with h | h <;> rw [h]
      · exact hdvd_R
      · exact dvd_neg.mpr hdvd_R
    have hle : (2 : ℤ) ^ k ≤ |R| := Int.le_of_dvd hpos hdvd_abs
    omega
  rw [hR0, mul_zero] at hdiff
  have hdiff0 : K1 - 4 * K0 = 0 := (mul_eq_zero.mp hdiff).resolve_left (by positivity)
  omega

/-- **Quiet-Path `K(b) = 4^(b - a) * K(a)` & Height Shrinkage Law:**
Along any quiet path `s ∈ [a, b]` with `K (s + 1) = 4 * K s` and `|K s| * C < 2 * 3^(j s + 1)`,
`K b = 4^(b - a) * K a` and `|K a| * 4^(s - a) * C < 2 * 3^(j s + 1)` at every intermediate `s`. -/
theorem smallGammaK_quiet_path_congruence {a b u k : ℕ} (hab : a ≤ b)
    (j : ℕ → ℕ) (K : ℕ → ℤ) {xi C : ℤ}
    (hstep : ∀ s : ℕ, a ≤ s → s < b → K (s + 1) = 4 * K s)
    (hbound : ∀ s : ℕ, a ≤ s → s ≤ b → |K s| * C < 2 * (3 : ℤ) ^ (j s + 1))
    (hcong_b : (3 : ℤ) ^ (j b + 1) ∣ (2 : ℤ) ^ (u + k) * K b - xi) :
    K b = (4 : ℤ) ^ (b - a) * K a ∧
      (3 : ℤ) ^ (j b + 1) ∣ (2 : ℤ) ^ (u + 2 * (b - a) + k) * K a - xi ∧
      ∀ s : ℕ, a ≤ s → s ≤ b → |K a| * (4 : ℤ) ^ (s - a) * C < 2 * (3 : ℤ) ^ (j s + 1) := by
  have hpow : ∀ s : ℕ, a ≤ s → s ≤ b → K s = (4 : ℤ) ^ (s - a) * K a := by
    intro s has hsb
    have hd : ∀ d : ℕ, a + d ≤ b → K (a + d) = (4 : ℤ) ^ d * K a := by
      intro d hd
      induction d with
      | zero => simp
      | succ d' ih =>
          rw [show a + (d' + 1) = (a + d') + 1 by omega, hstep (a + d') (by omega) (by omega),
            ih (by omega), pow_succ']
          ring
    have := hd (s - a) (by omega)
    rwa [show a + (s - a) = s by omega] at this
  refine ⟨hpow b hab le_rfl, ?_, fun s has hsb => ?_⟩
  · have hKb := hpow b hab le_rfl
    have h4pow : (2 : ℤ) ^ (u + k) * ((4 : ℤ) ^ (b - a) * K a) =
        (2 : ℤ) ^ (u + 2 * (b - a) + k) * K a := by
      have h4_eq : (4 : ℤ) ^ (b - a) = (2 : ℤ) ^ (2 * (b - a)) := by
        rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul, mul_comm]
      rw [h4_eq, show u + 2 * (b - a) + k = (u + k) + 2 * (b - a) by omega, pow_add]; ring
    rw [hKb, h4pow] at hcong_b
    exact hcong_b
  · have hKs := hpow s has hsb
    have hpos4 : (0 : ℤ) ≤ (4 : ℤ) ^ (s - a) := by positivity
    have habs : |K s| = |K a| * (4 : ℤ) ^ (s - a) := by
      rw [hKs, abs_mul, abs_of_nonneg hpos4, mul_comm]
    rw [← habs]
    exact hbound s has hsb

/-! ## 3. Horizontal 4x Trap Escape & xi = 1 Vertical Trap Break -/

/-- **Horizontal `4x` Exponential Escape Outside the Trap `[-xi, 0]` (or `[0, -xi]`):**
From the exact integer recurrence `eps_next = 4 * eps + q_H * xi` (`0 ≤ q_H ≤ 3`), every vertex
outside the `xi`-trap escapes horizontally by factor `≥ 4` per step. -/
theorem smallGamma_horizontal_trap_escape {eps eps_next xi q_H : ℤ}
    (hq0 : 0 ≤ q_H) (hq3 : q_H ≤ 3)
    (heq : eps_next = 4 * eps + q_H * xi) :
    (0 < xi → 0 < eps → 4 * eps ≤ eps_next) ∧
      (0 < xi → eps < -xi → 4 * (-(eps + xi)) ≤ -(eps_next + xi)) ∧
      (xi < 0 → eps < 0 → 4 * (-eps) ≤ -eps_next) ∧
      (xi < 0 → -xi < eps → 4 * (eps + xi) ≤ eps_next + xi) := by
  refine ⟨fun _hxi _ => by nlinarith, fun _hxi _ => by nlinarith,
    fun _hxi _ => by nlinarith, fun _hxi _ => by nlinarith⟩

/-- **Exact `xi = 1` Vertical Break at `t_V = 1`:** Inside the minimal trap `eps ∈ {-1, 0}` for
`xi = 1`, `t_V = 1` makes it impossible for the vertical child `3 * e1 = eps - 1` to stay inside
`{-1, 0}`. -/
theorem smallGamma_xi_one_vertical_trap_break {e0 e1 : ℤ}
    (he0 : -1 ≤ e0 ∧ e0 ≤ 0) (he1 : -1 ≤ e1 ∧ e1 ≤ 0) :
    3 * e1 ≠ e0 - 1 := by omega

/-! ## 4. Exact 2x2 Lattice Collinearity & Primitive-Line Dichotomy -/

/-- **Exact `2 x 2` Cross-Frequency Lattice Collinearity:**
Any two frequencies whose Regime III invariants `(K₁, xi₁)` and `(K₂, xi₂)` both solve
`3^(j_b + 1) ∣ 2^U * K - xi` along the same quiet path with `|K₁ * xi₂ - K₂ * xi₁| < 3^(j_b + 1)`
must be exact scalar multiples (`K₁ * xi₂ = K₂ * xi₁`). -/
theorem two_by_two_three_adic_lattice_collinearity {U j_b : ℕ} {K1 xi1 K2 xi2 : ℤ}
    (h1 : (3 : ℤ) ^ (j_b + 1) ∣ (2 : ℤ) ^ U * K1 - xi1)
    (h2 : (3 : ℤ) ^ (j_b + 1) ∣ (2 : ℤ) ^ U * K2 - xi2)
    (hsmall : |K1 * xi2 - K2 * xi1| < (3 : ℤ) ^ (j_b + 1)) :
    K1 * xi2 = K2 * xi1 := by
  have hdvd : (3 : ℤ) ^ (j_b + 1) ∣ K1 * xi2 - K2 * xi1 := by
    have heq : K1 * xi2 - K2 * xi1 =
        K2 * ((2 : ℤ) ^ U * K1 - xi1) - K1 * ((2 : ℤ) ^ U * K2 - xi2) := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  by_contra hne
  have hne_sub : K1 * xi2 - K2 * xi1 ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < |K1 * xi2 - K2 * xi1| := abs_pos.mpr hne_sub
  have hdvd_abs : (3 : ℤ) ^ (j_b + 1) ∣ |K1 * xi2 - K2 * xi1| := by
    rcases abs_choice (K1 * xi2 - K2 * xi1) with h | h <;> rw [h]
    · exact hdvd
    · exact dvd_neg.mpr hdvd
  have hle : (3 : ℤ) ^ (j_b + 1) ≤ |K1 * xi2 - K2 * xi1| :=
    Int.le_of_dvd hpos hdvd_abs
  omega

/-- **Primitive-Line Collapse & Cardinality Dichotomy:**
Every finite set `S : Finset (ℤ × ℤ)` of nonzero, pairwise collinear `(K, xi)` points in the box
`|K| ≤ B_K`, `|xi| ≤ B_xi` with distinct second coordinates `xi` collapses onto a single primitive
lattice line `ℤ * (K₀, xi₀)` (`0 < xi₀`, `K₀ ≠ 0`, `Int.gcd K₀ xi₀ = 1`) and satisfies
`S.card ≤ 2 * min (B_K / |K₀|).toNat (B_xi / xi₀).toNat`. -/
theorem collinear_box_primitive_line_card_le (S : Finset (ℤ × ℤ)) (hS : S.Nonempty)
    {B_K B_xi : ℤ}
    (hK_ne : ∀ p ∈ S, p.1 ≠ 0) (hxi_ne : ∀ p ∈ S, p.2 ≠ 0)
    (hBK : ∀ p ∈ S, |p.1| ≤ B_K) (hBxi : ∀ p ∈ S, |p.2| ≤ B_xi)
    (hcol : ∀ p ∈ S, ∀ q ∈ S, p.1 * q.2 = q.1 * p.2)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p = q) :
    ∃ K0 xi0 : ℤ, K0 ≠ 0 ∧ 0 < xi0 ∧ Int.gcd K0 xi0 = 1 ∧
      (∀ p ∈ S, ∃ m : ℤ, m ≠ 0 ∧ p.1 = m * K0 ∧ p.2 = m * xi0 ∧
        |m| * |K0| ≤ B_K ∧ |m| * xi0 ≤ B_xi) ∧
      S.card ≤ 2 * min (B_K / |K0|).toNat (B_xi / xi0).toNat := by
  obtain ⟨ps, hps⟩ := hS
  set g : ℕ := Int.gcd ps.1 ps.2
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (fun hg0 => (hxi_ne ps hps) (by
    have := Int.gcd_eq_zero_iff.mp hg0; exact this.2))
  have hg_dvd1 : (g : ℤ) ∣ ps.1 := Int.gcd_dvd_left ps.1 ps.2
  have hg_dvd2 : (g : ℤ) ∣ ps.2 := Int.gcd_dvd_right ps.1 ps.2
  set k_raw : ℤ := ps.1 / (g : ℤ)
  set x_raw : ℤ := ps.2 / (g : ℤ)
  have hk_raw : (g : ℤ) * k_raw = ps.1 := Int.mul_ediv_cancel' hg_dvd1
  have hx_raw : (g : ℤ) * x_raw = ps.2 := Int.mul_ediv_cancel' hg_dvd2
  have hx_raw_ne : x_raw ≠ 0 := by intro hx0; rw [hx0, mul_zero] at hx_raw; exact hxi_ne ps hps hx_raw.symm
  have hk_raw_ne : k_raw ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk_raw; exact hK_ne ps hps hk_raw.symm
  have hgcd_raw : Int.gcd k_raw x_raw = 1 := by
    have hg_eq : g = Int.gcd ((g : ℤ) * k_raw) ((g : ℤ) * x_raw) := by
      rw [hk_raw, hx_raw]
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at hg_eq
    have hmul1 : g * 1 = g * Int.gcd k_raw x_raw := by simpa using hg_eq
    exact (Nat.mul_left_cancel hg_pos hmul1).symm
  set sgn : ℤ := if 0 < x_raw then 1 else -1
  set K0 : ℤ := sgn * k_raw
  set xi0 : ℤ := sgn * x_raw
  have hK0_ne : K0 ≠ 0 := by
    dsimp [K0, sgn]; split_ifs <;> simp [hk_raw_ne]
  have hxi0_pos : 0 < xi0 := by
    dsimp [xi0, sgn]; split_ifs with hx <;> omega
  have hgcd0 : Int.gcd K0 xi0 = 1 := by
    dsimp [K0, xi0, sgn]; split_ifs <;> simp [hgcd_raw]
  have hps_rel : ∀ p ∈ S, p.1 * xi0 = K0 * p.2 := by
    intro p hp
    have h1 := hcol p hp ps hps
    have hscale : (g : ℤ) * (p.1 * xi0 - K0 * p.2) = sgn * (p.1 * ps.2 - ps.1 * p.2) := by
      calc (g : ℤ) * (p.1 * xi0 - K0 * p.2)
          = sgn * (p.1 * ((g : ℤ) * x_raw) - ((g : ℤ) * k_raw) * p.2) := by
              dsimp [K0, xi0]; ring
        _ = sgn * (p.1 * ps.2 - ps.1 * p.2) := by rw [hx_raw, hk_raw]
    rw [show p.1 * ps.2 - ps.1 * p.2 = 0 by linarith, mul_zero] at hscale
    have : p.1 * xi0 - K0 * p.2 = 0 := (mul_eq_zero.mp hscale).resolve_left (by omega)
    omega
  have hcop : IsCoprime xi0 K0 := (Int.isCoprime_iff_gcd_eq_one.mpr hgcd0).symm
  have hmult : ∀ p ∈ S, ∃ m : ℤ, m ≠ 0 ∧ p.1 = m * K0 ∧ p.2 = m * xi0 ∧
      |m| * |K0| ≤ B_K ∧ |m| * xi0 ≤ B_xi := by
    intro p hp
    have hrel := hps_rel p hp
    have hdvd_prod : xi0 ∣ K0 * p.2 := ⟨p.1, by linarith [hrel]⟩
    have hdvd_p2 : xi0 ∣ p.2 := hcop.dvd_of_dvd_mul_left hdvd_prod
    obtain ⟨m, hm⟩ := hdvd_p2
    have hp2_eq : p.2 = m * xi0 := by linarith
    have hp1_eq : p.1 = m * K0 := by
      have hmul_eq : p.1 * xi0 = (m * K0) * xi0 := by
        calc p.1 * xi0 = K0 * p.2 := hrel
          _ = K0 * (xi0 * m) := by rw [hm]
          _ = (m * K0) * xi0 := by ring
      exact mul_right_cancel₀ hxi0_pos.ne' hmul_eq
    have hm_ne : m ≠ 0 := fun hm0 => (hxi_ne p hp) (by rw [hp2_eq, hm0, zero_mul])
    have hbdK : |m| * |K0| ≤ B_K := by
      have := hBK p hp
      rwa [hp1_eq, abs_mul] at this
    have hbdXi : |m| * xi0 ≤ B_xi := by
      have := hBxi p hp
      rwa [hp2_eq, abs_mul, abs_of_pos hxi0_pos] at this
    exact ⟨m, hm_ne, hp1_eq, hp2_eq, hbdK, hbdXi⟩
  set M_bd : ℤ := min (B_K / |K0|) (B_xi / xi0)
  have hM_nn : 0 ≤ M_bd := by
    have h1 := hmult ps hps
    obtain ⟨m0, hm0_ne, _, _, hbdK0, hbdXi0⟩ := h1
    have hBK0 : 0 ≤ B_K := le_trans (by positivity) hbdK0
    have hBXi0 : 0 ≤ B_xi := le_trans (by positivity) hbdXi0
    exact le_min (Int.ediv_nonneg hBK0 (abs_nonneg _)) (Int.ediv_nonneg hBXi0 hxi0_pos.le)
  set boxM : Finset ℤ := (Finset.Icc (-M_bd) M_bd).erase 0
  have hcard_box : boxM.card ≤ 2 * M_bd.toNat := by
    have hIcc : (Finset.Icc (-M_bd) M_bd).card = (2 * M_bd + 1).toNat := by
      rw [Int.card_Icc]; congr 1; ring
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-M_bd) M_bd := Finset.mem_Icc.mpr ⟨by omega, hM_nn⟩
    have herase : boxM.card = (Finset.Icc (-M_bd) M_bd).card - 1 := Finset.card_erase_of_mem h0_mem
    rw [herase, hIcc]
    omega
  set hm_fun : ℤ × ℤ → ℤ := fun p => p.2 / xi0
  have hmaps : Set.MapsTo hm_fun S boxM := by
    intro p hp
    obtain ⟨m, hm_ne, _, hp2_eq, hbdK, hbdXi⟩ := hmult p hp
    have hdiv_eq : hm_fun p = m := by
      dsimp [hm_fun]; rw [hp2_eq]; exact Int.mul_ediv_cancel m hxi0_pos.ne'
    rw [hdiv_eq]
    have hK0_pos : 0 < |K0| := abs_pos.mpr hK0_ne
    have hm_le_K : |m| ≤ B_K / |K0| := by
      rw [Int.le_ediv_iff_mul_le hK0_pos]; exact hbdK
    have hm_le_xi : |m| ≤ B_xi / xi0 := by
      rw [Int.le_ediv_iff_mul_le hxi0_pos]; exact hbdXi
    have hm_le_M : |m| ≤ M_bd := le_min hm_le_K hm_le_xi
    exact Finset.mem_erase.mpr ⟨hm_ne, Finset.mem_Icc.mpr (abs_le.mp hm_le_M)⟩
  have hinj_on : Set.InjOn hm_fun S := by
    intro p hp q hq heq
    obtain ⟨mp, _, _, hp2, _, _⟩ := hmult p hp
    obtain ⟨mq, _, _, hq2, _, _⟩ := hmult q hq
    have hmp : hm_fun p = mp := by dsimp [hm_fun]; rw [hp2]; exact Int.mul_ediv_cancel mp hxi0_pos.ne'
    have hmq : hm_fun q = mq := by dsimp [hm_fun]; rw [hq2]; exact Int.mul_ediv_cancel mq hxi0_pos.ne'
    have hpq2 : p.2 = q.2 := by rw [hp2, hq2, ← hmp, ← hmq, heq]
    exact hinj p hp q hq hpq2
  have hcard_le : S.card ≤ boxM.card := Finset.card_le_card_of_injOn hm_fun hmaps hinj_on
  have hM_eq : M_bd.toNat = min (B_K / |K0|).toNat (B_xi / xi0).toNat := by
    dsimp [M_bd]; omega
  exact ⟨K0, xi0, hK0_ne, hxi0_pos, hgcd0, hmult, hcard_le.trans (hcard_box.trans_eq (by rw [hM_eq]))⟩

end

end CollatzAnalytic.SmallGammaKInvariantAndLatticeCollinearityBase

-- APAF Bioinformatics | SmallGammaKInvariantAndLatticeCollinearityBase.lean | Approved | 2026-12-18
