/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.EvenStepBallotSwapHypercubeBase

/-!
# Even-Step Ballot Swap-Hypercube & Discrete Two-Window Trapezoid Transfer Base (`#585` Base)

Continues `CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase` atop
`EvenStepBallotSwapHypercubeBase` (keeping all public declarations and namespaces unchanged):
proves Section 2 (`trapPhi`, `trapPhi1`, `trapPhi2`,
`discrete_trapezoid_covering_and_periodic_cap`, and
`discrete_trapezoid_fourier_and_quadratic_tail`).
-/

namespace CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase

open scoped BigOperators Classical
open Real Complex

/-! ## 2. Discrete Two-Window Trapezoid Majorant & Quadratic Fourier Tail Annihilation -/

/-- Discrete boxcar-convolution trapezoid `Φ(W, L_A, Z)`: normalized overlap count between
`b ∈ [-(W - 1), 0]` and `a ∈ [0, L_A)` summing to `Z = a + b`. -/
noncomputable def trapPhi (W L_A : ℕ) (Z : ℤ) : ℝ :=
  (1 / (W : ℝ)) *
    ∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
      ∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0

/-- First covering trapezoid window (`W = M / 8`, `L_A = M / 2 + W`). -/
noncomputable def trapPhi1 (M : ℕ) (Z : ℤ) : ℝ :=
  trapPhi (M / 8) (M / 2 + M / 8) Z

/-- Second covering trapezoid window shifted by `M / 2 + 1`. -/
noncomputable def trapPhi2 (M : ℕ) (Z : ℤ) : ℝ :=
  trapPhi (M / 8) (M / 2 + M / 8) (Z - ((M / 2 + 1 : ℕ) : ℤ))

private lemma trapPhi_nonneg {W L_A : ℕ} (Z : ℤ) : 0 ≤ trapPhi W L_A Z := by
  unfold trapPhi
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
  split_ifs <;> norm_num

private lemma trapPhi_le_one {W L_A : ℕ} (hW : 1 ≤ W) (Z : ℤ) : trapPhi W L_A Z ≤ 1 := by
  unfold trapPhi
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hinner : ∀ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
      (∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0) ≤ 1 := by
    intro b _
    by_cases hmem : Z - b ∈ Finset.Ico 0 (L_A : ℤ)
    · have hsum : (∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single (Z - b)]
        · simp
        · intro a _ hne
          have hne2 : a + b ≠ Z := fun h => hne (by omega)
          simp [hne2]
        · intro hnin; exact (hnin hmem).elim
      linarith
    · have hsum : (∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hne : a + b ≠ Z := fun h => hmem (by rw [← h]; simpa using ha)
        simp [hne]
      linarith
  have hsum_le :
      (∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
        ∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0) ≤ (W : ℝ) := by
    have hcard : (Finset.Ico (-(W : ℤ) + 1) 1).card = W := by
      rw [Int.card_Ico]; omega
    calc (∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
            ∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0)
        ≤ ∑ _b ∈ Finset.Ico (-(W : ℤ) + 1) 1, (1 : ℝ) := Finset.sum_le_sum hinner
      _ = (W : ℝ) := by simp [hcard]
  calc (1 / (W : ℝ)) * _ ≤ (1 / (W : ℝ)) * (W : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 := by field_simp [hW_pos.ne']

private lemma trapPhi_eq_one_of_mem {W L_A : ℕ} (hW : 1 ≤ W) {Z : ℤ}
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ (L_A : ℤ) - (W : ℤ)) : trapPhi W L_A Z = 1 := by
  unfold trapPhi
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hinner : ∀ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
      (∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0) = 1 := by
    intro b hb
    rw [Finset.mem_Ico] at hb
    have hmem : Z - b ∈ Finset.Ico 0 (L_A : ℤ) := by rw [Finset.mem_Ico]; omega
    rw [Finset.sum_eq_single (Z - b)]
    · simp
    · intro a _ hne
      have hne2 : a + b ≠ Z := fun h => hne (by omega)
      simp [hne2]
    · intro hnin; exact (hnin hmem).elim
  have hcard : (Finset.Ico (-(W : ℤ) + 1) 1).card = W := by rw [Int.card_Ico]; omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
  field_simp [hW_pos.ne']

private lemma trapPhi_eq_zero_of_outside {W L_A : ℕ} {Z : ℤ}
    (h_out : Z ≤ -(W : ℤ) ∨ (L_A : ℤ) ≤ Z) : trapPhi W L_A Z = 0 := by
  unfold trapPhi
  have hzero :
      (∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
        ∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_Ico] at hb ha
    have hne : a + b ≠ Z := by rcases h_out with h | h <;> omega
    simp [hne]
  rw [hzero, mul_zero]

/-- **Pillar 2a Covering & Periodic Cap (`M ≥ 16`):**
`trapPhi1 + trapPhi2` is non-negative, covers `[0, M)` with `1 ≤ trapPhi1 Y + trapPhi2 Y`, and
satisfies the wrapped `M`-periodic upper cap `≤ 2` across `ℤ`. -/
theorem discrete_trapezoid_covering_and_periodic_cap {M : ℕ} (hM : 16 ≤ M) (Y : ℤ) :
    0 ≤ trapPhi1 M Y ∧ 0 ≤ trapPhi2 M Y ∧
    ((0 ≤ Y ∧ Y < (M : ℤ)) → 1 ≤ trapPhi1 M Y + trapPhi2 M Y) ∧
    (∑ n ∈ ({-1, 0, 1} : Finset ℤ), (trapPhi1 M (Y + n * (M : ℤ)) + trapPhi2 M (Y + n * (M : ℤ)))) ≤ 2 := by
  have hW : 1 ≤ M / 8 := by omega
  refine ⟨trapPhi_nonneg Y, trapPhi_nonneg _, ?_, ?_⟩
  · rintro ⟨hY0, hYM⟩
    by_cases hhalf : Y ≤ ((M / 2 : ℕ) : ℤ)
    · have h1 := trapPhi_eq_one_of_mem (W := M / 8) (L_A := M / 2 + M / 8) hW hY0 (by omega)
      have h2 := trapPhi_nonneg (W := M / 8) (L_A := M / 2 + M / 8) (Y - ((M / 2 + 1 : ℕ) : ℤ))
      change trapPhi1 M Y = 1 at h1
      change 0 ≤ trapPhi2 M Y at h2
      linarith
    · have h2 := trapPhi_eq_one_of_mem (W := M / 8) (L_A := M / 2 + M / 8) hW
        (Z := Y - ((M / 2 + 1 : ℕ) : ℤ)) (by omega) (by omega)
      have h1 := trapPhi_nonneg (W := M / 8) (L_A := M / 2 + M / 8) Y
      change trapPhi2 M Y = 1 at h2
      change 0 ≤ trapPhi1 M Y at h1
      linarith
  · have hsum_one : ∀ (shift : ℤ),
        (∑ n ∈ ({-1, 0, 1} : Finset ℤ), trapPhi (M / 8) (M / 2 + M / 8) (Y - shift + n * (M : ℤ))) ≤ 1 := by
      intro shift
      let Z₀ := Y - shift
      by_cases hhit : ∃ n ∈ ({-1, 0, 1} : Finset ℤ),
          -((M / 8 : ℕ) : ℤ) < Z₀ + n * (M : ℤ) ∧ Z₀ + n * (M : ℤ) < ((M / 2 + M / 8 : ℕ) : ℤ)
      · rcases hhit with ⟨n₀, hn₀, hlo, hhi⟩
        rw [Finset.sum_eq_single n₀]
        · exact trapPhi_le_one hW _
        · intro n _ hne
          have hM_nn : (0 : ℤ) ≤ (M : ℤ) := by omega
          have hdiff : n * (M : ℤ) - n₀ * (M : ℤ) ≤ -(M : ℤ) ∨ (M : ℤ) ≤ n * (M : ℤ) - n₀ * (M : ℤ) := by
            rcases le_or_gt n n₀ with hle | hgt
            · left
              have hm : n - n₀ ≤ -1 := by omega
              calc n * (M : ℤ) - n₀ * (M : ℤ) = (n - n₀) * (M : ℤ) := by ring
                _ ≤ (-1) * (M : ℤ) := mul_le_mul_of_nonneg_right hm hM_nn
                _ = -(M : ℤ) := by ring
            · right
              have hp : 1 ≤ n - n₀ := by omega
              calc (M : ℤ) = 1 * (M : ℤ) := by ring
                _ ≤ (n - n₀) * (M : ℤ) := mul_le_mul_of_nonneg_right hp hM_nn
                _ = n * (M : ℤ) - n₀ * (M : ℤ) := by ring
          have hout : Z₀ + n * (M : ℤ) ≤ -((M / 8 : ℕ) : ℤ) ∨ ((M / 2 + M / 8 : ℕ) : ℤ) ≤ Z₀ + n * (M : ℤ) := by
            rcases hdiff with hL | hR
            · left; omega
            · right; omega
          exact trapPhi_eq_zero_of_outside hout
        · intro hnin; exact (hnin hn₀).elim
      · have hzero :
            (∑ n ∈ ({-1, 0, 1} : Finset ℤ), trapPhi (M / 8) (M / 2 + M / 8) (Z₀ + n * (M : ℤ))) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hout : Z₀ + n * (M : ℤ) ≤ -((M / 8 : ℕ) : ℤ) ∨ ((M / 2 + M / 8 : ℕ) : ℤ) ≤ Z₀ + n * (M : ℤ) := by
            by_contra hneg
            apply hhit
            refine ⟨n, hn, ?_, ?_⟩ <;> omega
          exact trapPhi_eq_zero_of_outside hout
        linarith
    have hs1 := hsum_one 0
    have hs2 := hsum_one ((M / 2 + 1 : ℕ) : ℤ)
    rw [Finset.sum_add_distrib]
    have hrew1 : (∑ n ∈ ({-1, 0, 1} : Finset ℤ), trapPhi1 M (Y + n * (M : ℤ))) =
        ∑ n ∈ ({-1, 0, 1} : Finset ℤ), trapPhi (M / 8) (M / 2 + M / 8) (Y - 0 + n * (M : ℤ)) := by
      refine Finset.sum_congr rfl fun n _ => by simp [trapPhi1]
    have hrew2 : (∑ n ∈ ({-1, 0, 1} : Finset ℤ), trapPhi2 M (Y + n * (M : ℤ))) =
        ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
          trapPhi (M / 8) (M / 2 + M / 8) (Y - ((M / 2 + 1 : ℕ) : ℤ) + n * (M : ℤ)) := by
      refine Finset.sum_congr rfl fun n _ => by
        simp only [trapPhi2]
        congr 1; ring
    rw [hrew1, hrew2]
    linarith

private lemma norm_cexp_sub_one_eq_two_abs_sin (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have hmid :
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1 =
        Complex.exp (Real.pi * Complex.I * (θ : ℂ)) *
          (Complex.exp (Real.pi * Complex.I * (θ : ℂ)) -
            Complex.exp (-(Real.pi * Complex.I * (θ : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; ring
    · simp
  have hsin :
      Complex.exp (Real.pi * Complex.I * (θ : ℂ)) -
        Complex.exp (-(Real.pi * Complex.I * (θ : ℂ))) =
      2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ) := by
    have hneg_rew : 2 * Complex.I * Complex.sin ((Real.pi * θ : ℝ) : ℂ) =
        Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-(((Real.pi * θ : ℝ) : ℂ) * Complex.I)) := by
      have h1 : Complex.sin ((Real.pi * θ : ℝ) : ℂ) =
          (Complex.exp (-(((Real.pi * θ : ℝ) : ℂ) * Complex.I)) -
            Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 := by
        rw [Complex.sin]; ring_nf
      have h2 : 2 * Complex.I * Complex.sin ((Real.pi * θ : ℝ) : ℂ) =
          (Complex.exp (-(((Real.pi * θ : ℝ) : ℂ) * Complex.I)) -
            Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) * (Complex.I * Complex.I) := by
        rw [h1]; ring
      rw [h2, Complex.I_mul_I]
      ring
    have hcast_sin : Complex.sin ((Real.pi * θ : ℝ) : ℂ) = (Real.sin (Real.pi * θ) : ℂ) :=
      (Complex.ofReal_sin _).symm
    rw [← hcast_sin, hneg_rew]
    congr 2 <;> push_cast <;> ring
  rw [hmid, hsin, norm_mul, norm_mul, norm_mul]
  have hu : ‖Complex.exp (Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
    have heq : Real.pi * Complex.I * (θ : ℂ) = ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hu, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_geom_sum_cexp_le_inv_abs_sin (N : ℕ) {θ : ℝ} (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    ‖∑ k ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))‖ ≤
      1 / |Real.sin (Real.pi * θ)| := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    have heq : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [z]; rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hz_sub : ‖z - 1‖ = 2 * |Real.sin (Real.pi * θ)| := norm_cexp_sub_one_eq_two_abs_sin θ
  have hz_ne : z ≠ 1 := by
    intro h1
    have h0 : ‖z - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
    rw [hz_sub] at h0
    have hsin0 : |Real.sin (Real.pi * θ)| = 0 := by linarith
    exact hsin (abs_eq_zero.mp hsin0)
  have hsum : (∑ k ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) =
      ∑ k ∈ Finset.range N, z ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  rw [hsum, geom_sum_eq hz_ne, norm_div]
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ N + 1 := by simp [norm_pow]
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  rw [hz_sub]
  have hden_pos : 0 < 2 * |Real.sin (Real.pi * θ)| := by
    have := abs_pos.mpr hsin; positivity
  calc ‖z ^ N - 1‖ / (2 * |Real.sin (Real.pi * θ)|)
      ≤ 2 / (2 * |Real.sin (Real.pi * θ)|) := div_le_div_of_nonneg_right hnum hden_pos.le
    _ = 1 / |Real.sin (Real.pi * θ)| := by field_simp [abs_ne_zero.mpr hsin]

/-- **Pillar 2b Exact Quadratic Fourier Decay & Harmonic-Square Tail Bound:**
1. The Fourier transform of `trapPhi W L_A` satisfies `≤ 1 / (W * |sin(π * θ)|^2)`.
2. Jordan's bound `2 * |t| ≤ |sin(π * t)|` on `|t| ≤ 1 / 2`.
3. Harmonic-square tail sum `∑_{h ∈ Ico H₀ N} (1 / (h : ℝ)^2) ≤ 2 / (H₀ : ℝ)` for `2 ≤ H₀`. -/
theorem discrete_trapezoid_fourier_and_quadratic_tail :
    (∀ (W L_A : ℕ) (_hW : 1 ≤ W) (θ : ℝ), Real.sin (Real.pi * θ) ≠ 0 →
      ‖∑ Z ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ),
          (trapPhi W L_A Z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z : ℂ))‖ ≤
        1 / ((W : ℝ) * |Real.sin (Real.pi * θ)| ^ 2)) ∧
    (∀ t : ℝ, |t| ≤ 1 / 2 → 2 * |t| ≤ |Real.sin (Real.pi * t)|) ∧
    (∀ H₀ N : ℕ, 2 ≤ H₀ →
      (∑ h ∈ Finset.Ico H₀ N, (1 : ℝ) / ((h : ℝ) ^ 2)) ≤ 2 / (H₀ : ℝ)) := by
  refine ⟨fun W L_A hW θ hsin => ?_, fun t ht => ?_, fun H₀ N hH0 => ?_⟩
  · have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
    have hsplit_sum :
        (∑ Z ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ),
          (trapPhi W L_A Z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z : ℂ))) =
        (1 / (W : ℂ)) *
          ((∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (b : ℂ))) *
          (∑ a ∈ Finset.Ico 0 (L_A : ℤ), Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ)))) := by
      have htrap_rew : ∀ Z : ℤ,
          (trapPhi W L_A Z : ℂ) =
            (1 / (W : ℂ)) * ∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
              ∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℂ) else 0 := by
        intro Z
        unfold trapPhi
        push_cast
        refine congrArg ((1 / (W : ℂ)) * ·) ?_
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> norm_num
      have hswap :
          (∑ Z ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ),
            (∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
              ∑ a ∈ Finset.Ico 0 (L_A : ℤ),
                (if a + b = Z then (1 : ℂ) else 0) *
                  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z : ℂ)))) =
          ∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, ∑ a ∈ Finset.Ico 0 (L_A : ℤ),
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((a + b : ℤ) : ℂ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_Ico] at hb ha
        have hmemZ : a + b ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ) := by
          rw [Finset.mem_Ico]; omega
        rw [Finset.sum_eq_single (a + b)]
        · simp
        · intro Z _ hne; simp [hne.symm]
        · intro hnin; exact (hnin hmemZ).elim
      calc (∑ Z ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ),
              (trapPhi W L_A Z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z : ℂ)))
          = (1 / (W : ℂ)) * ∑ Z ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ),
              ∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, ∑ a ∈ Finset.Ico 0 (L_A : ℤ),
                (if a + b = Z then (1 : ℂ) else 0) *
                  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z : ℂ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Z _ => ?_
            rw [htrap_rew Z, mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
        _ = (1 / (W : ℂ)) * ∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, ∑ a ∈ Finset.Ico 0 (L_A : ℤ),
              Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((a + b : ℤ) : ℂ)) := by
            rw [hswap]
        _ = (1 / (W : ℂ)) *
              ((∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (b : ℂ))) *
              (∑ a ∈ Finset.Ico 0 (L_A : ℤ),
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ)))) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Complex.exp_add]
            congr 1; push_cast; ring
    have ha_bd :
        ‖∑ a ∈ Finset.Ico 0 (L_A : ℤ), Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ))‖ ≤
          1 / |Real.sin (Real.pi * θ)| := by
      have hbij :
          (∑ a ∈ Finset.Ico 0 (L_A : ℤ), Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ))) =
            ∑ k ∈ Finset.range L_A, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) := by
        refine Finset.sum_bij (fun a _ => a.toNat) ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega
        · intro a₁ ha₁ a₂ ha₂ heq
          rw [Finset.mem_Ico] at ha₁ ha₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨(k : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
        · intro a ha; rw [Finset.mem_Ico] at ha
          have hsub : ((a.toNat : ℕ) : ℂ) = (a : ℂ) := by
            exact_mod_cast (Int.toNat_of_nonneg ha.1)
          rw [hsub]
      rw [hbij]
      exact norm_geom_sum_cexp_le_inv_abs_sin L_A hsin
    have hb_bd :
        ‖∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (b : ℂ))‖ ≤
          1 / |Real.sin (Real.pi * θ)| := by
      let c0 : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((-(W : ℤ) + 1 : ℤ) : ℂ))
      have hbij :
          (∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (b : ℂ))) =
            c0 * ∑ k ∈ Finset.range W, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun b _ => (b - (-(W : ℤ) + 1)).toNat) ?_ ?_ ?_ ?_
        · intro b hb; rw [Finset.mem_Ico] at hb; rw [Finset.mem_range]; omega
        · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_Ico] at hb₁ hb₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨(-(W : ℤ) + 1) + (k : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          have : (-(W : ℤ) + 1 + (k : ℤ) - (-(W : ℤ) + 1)).toNat = k := by omega
          exact this
        · intro b hb; rw [Finset.mem_Ico] at hb
          dsimp [c0]
          rw [← Complex.exp_add]
          congr 1
          have hsub : ((b - (-(W : ℤ) + 1)).toNat : ℤ) = b - (-(W : ℤ) + 1) :=
            Int.toNat_of_nonneg (by omega)
          have hsub_c : (((b - (-(W : ℤ) + 1)).toNat : ℕ) : ℂ) = (b : ℂ) - ((-(W : ℤ) + 1 : ℤ) : ℂ) := by
            exact_mod_cast hsub
          rw [hsub_c]; ring
      have hc0 : ‖c0‖ = 1 := by
        dsimp [c0]
        have heq : 2 * Real.pi * Complex.I * (θ : ℂ) * ((-(W : ℤ) + 1 : ℤ) : ℂ) =
            ((2 * Real.pi * θ * ((-(W : ℤ) + 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [hbij, norm_mul, hc0, one_mul]
      exact norm_geom_sum_cexp_le_inv_abs_sin W hsin
    rw [hsplit_sum, norm_mul, norm_mul]
    have hinvW : ‖(1 / (W : ℂ))‖ = 1 / (W : ℝ) := by
      rw [one_div, norm_inv, Complex.norm_natCast, one_div]
    rw [hinvW]
    have hbd_prod :
        1 / (W : ℝ) *
          (‖∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (b : ℂ))‖ *
          ‖∑ a ∈ Finset.Ico 0 (L_A : ℤ), Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ))‖) ≤
        1 / (W : ℝ) * ((1 / |Real.sin (Real.pi * θ)|) * (1 / |Real.sin (Real.pi * θ)|)) := by
      have hm1 := mul_le_mul hb_bd ha_bd (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left hm1 (by positivity)
    calc _ ≤ 1 / (W : ℝ) * ((1 / |Real.sin (Real.pi * θ)|) * (1 / |Real.sin (Real.pi * θ)|)) := hbd_prod
      _ = 1 / ((W : ℝ) * |Real.sin (Real.pi * θ)| ^ 2) := by ring
  · have hpi_t : |Real.pi * t| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hj := Real.mul_abs_le_abs_sin hpi_t
    rw [abs_mul, abs_of_pos Real.pi_pos] at hj
    have hsimp : (2 / Real.pi) * (Real.pi * |t|) = 2 * |t| := by
      field_simp [Real.pi_pos.ne']
    linarith
  · by_cases hlt : N ≤ H₀
    · have hemp : Finset.Ico H₀ N = ∅ := Finset.Ico_eq_empty_of_le hlt
      rw [hemp, Finset.sum_empty]
      positivity
    · have hH0N : H₀ ≤ N := by omega
      have hterm : ∀ h ∈ Finset.Ico H₀ N,
          (1 : ℝ) / ((h : ℝ) ^ 2) ≤ 1 / ((h - 1 : ℕ) : ℝ) - 1 / (h : ℝ) := by
        intro h hh
        rw [Finset.mem_Ico] at hh
        have hhc : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
          have heq : (h - 1) + 1 = h := by omega
          have hreal : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by exact_mod_cast heq
          linarith
        have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 2 ≤ h)
        have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
        have hm1_pos : (0 : ℝ) < (h : ℝ) - 1 := by linarith
        rw [hhc]
        have hdiff : 1 / ((h : ℝ) - 1) - 1 / (h : ℝ) = 1 / ((h : ℝ) * ((h : ℝ) - 1)) := by
          field_simp [hh_pos.ne', hm1_pos.ne']; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (mul_pos hh_pos hm1_pos) (by nlinarith)
      have htele :
          (∑ h ∈ Finset.Ico H₀ N, (1 / ((h - 1 : ℕ) : ℝ) - 1 / (h : ℝ))) =
            1 / ((H₀ - 1 : ℕ) : ℝ) - 1 / ((H₀ - 1 + (N - H₀) : ℕ) : ℝ) := by
        have hbij :
            (∑ h ∈ Finset.Ico H₀ N, (1 / ((h - 1 : ℕ) : ℝ) - 1 / (h : ℝ))) =
              ∑ k ∈ Finset.range (N - H₀),
                (1 / ((H₀ - 1 + k : ℕ) : ℝ) - 1 / ((H₀ - 1 + (k + 1) : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun h _ => h - H₀) ?_ ?_ ?_ ?_
          · intro h hh; rw [Finset.mem_Ico] at hh; rw [Finset.mem_range]; omega
          · intro h₁ hh₁ h₂ hh₂ heq; rw [Finset.mem_Ico] at hh₁ hh₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            refine ⟨H₀ + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro h hh; rw [Finset.mem_Ico] at hh
            have e1 : H₀ - 1 + (h - H₀) = h - 1 := by omega
            have e2 : H₀ - 1 + (h - H₀ + 1) = h := by omega
            rw [e1, e2]
        rw [hbij]
        exact Finset.sum_range_sub' (fun m => (1 : ℝ) / ((H₀ - 1 + m : ℕ) : ℝ)) (N - H₀)
      have hle1 : 1 / ((H₀ - 1 : ℕ) : ℝ) - 1 / ((H₀ - 1 + (N - H₀) : ℕ) : ℝ) ≤ 2 / (H₀ : ℝ) := by
        have hH_ge2 : (2 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH0
        have hm1_eq : ((H₀ - 1 : ℕ) : ℝ) + 1 = (H₀ : ℝ) := by
          exact_mod_cast (by omega : H₀ - 1 + 1 = H₀)
        have hhm1_pos : (0 : ℝ) < ((H₀ - 1 : ℕ) : ℝ) := by linarith
        have h2Hm : (H₀ : ℝ) ≤ 2 * ((H₀ - 1 : ℕ) : ℝ) := by linarith
        have h1_le : 1 / ((H₀ - 1 : ℕ) : ℝ) ≤ 2 / (H₀ : ℝ) := by
          rw [div_le_div_iff₀ hhm1_pos (by linarith)]
          linarith
        have hN_nn : (0 : ℝ) ≤ 1 / ((H₀ - 1 + (N - H₀) : ℕ) : ℝ) := by positivity
        linarith
      exact (Finset.sum_le_sum hterm).trans (by rw [htele]; exact hle1)

end CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase

-- APAF Bioinformatics | EvenStepBallotSwapAndTrapezoidTransferBase.lean | Approved | 2026-12-18
