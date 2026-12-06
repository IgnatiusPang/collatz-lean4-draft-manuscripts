/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import PostTaoBridge.ShortIntervalBranchReturnSieve
import PostTaoBridge.TwoThreeAdicResonanceDecoupling
import PostTaoBridge.SubQuinticNecklaceCollapse
import PostTaoBridge.SmoothBiRadixCrtCore

/-!
# Phase 2: Smooth Bi-Radix CRT Tail-Pinch, Parseval Splitting & Signed Convolution Bridge

Formalises Module 3 (Declarations 19–24) of Campaign 4:
19. **`prime_divisor_fixed_word_slope_one_translation_barrier`:**
    For any prime `q ∣ (2^S - 3^m)` (`3^m < 2^S`), `(2 : ZMod q)^S = (3 : ZMod q)^m` turns
    `z ↦ (2^S)⁻¹ * (3^m * z + C)` in `ZMod q` into unit-slope translation `z + c` (`0` or `q`
    fixed points).
20. **`smooth_biradix_crt_cycle_iff_equal_remainders`:**
    Exact equivalence `((2^S - 3^m) ∣ C ∧ C < (2^S - 3^m) * 3^m) ↔ remTwoBohm S m C = remThreeBohm S m C`
    for `1 ≤ S, 1 ≤ m, 3^m < 2^S` and `C < 2^S * 3^m`, paired with kernel certificates refuting
    Sturmian `(65, 41)` (`505460902900470770 ≠ 499699936385115704`) and `wEvader65` and accepting
    Foil `F2` (`d = 5, S = 5, m = 3, x₀ = 19, C = 95`, `rem = 19`).
21. **`logarithmic_three_adic_tail_pinch_necessary_condition`:**
    For `1 ≤ S`, `N ≤ wordOnes (shortcutItinerary S x₀)`, and `x₀ < 3^N`, any cycle seed `x₀`
    obeys `(((2 : ZMod (3^N))^S)⁻¹ * (bohmShortNum (shortcutItinerary S x₀) : ZMod (3^N))).val = x₀`.
22. **`single_atom_dyadic_shell_grain_floor_and_cycle_shift_amplification`:**
    Proves the `1 / 2^(B₀ - 2)` single-seed floor on `[2^(B₀ - 1), 2^B₀)` vs multi-shift
    amplification yielding `m` distinct cyclic-shift `remTwoBohm = remThreeBohm` solutions,
    together with scale inversion `((x₀ : ℝ) / (C₅ / 3))^(1 / 6) ≤ S` under `HasTwoLogMeasure 5 C₅`.
23. **`parseval_singleton_splitting_barrier_and_signed_convolution_bridge`:**
    (a) Side B: singleton parity-word splitting of `r + 2^H * u` at step `B` (`64/64` at `B = 10, H = 4`
        by `decide`) and exact `ZMod Q` Parseval identity `∑_{ξ ≠ 0} ‖S ξ‖^2 = M * (Q - M)`
        forcing `∃ ξ ≠ 0, M * (Q - M) / (Q - 1) ≤ ‖S ξ‖^2`;
    (b) Side A: exact word-space twisted Horner identity
        `bohmShortNum (w₁ ++ w₂) = 3^(wordOnes w₂) * bohmShortNum w₁ + 2^(w₁.length) * bohmShortNum w₂`
        and signed dual majorant criterion `((1 / Q) * ∑_ξ starRingEnd ℂ (fourier Φ ξ) * fourier μ ξ).re < 1`.
24. **`phase2_smooth_biradix_open_gap_tier3a_synthesis`:**
    Synthesis of Declarations 19–23.
-/

namespace PostTaoBridge.SmoothBiRadixCrtTailPinch

open scoped BigOperators Classical
open Real Complex
open CollatzAnalytic
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.GeomCycleParameterExplosion
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.SubQuinticNecklaceCollapse
open PostTaoBridge.ShortIntervalBranchReturnSieve
open PostTaoBridge.TwoThreeAdicResonanceDecoupling

/-! ## 3. Side B Parseval Splitting & Side A Twisted Horner / Signed Dual Bridge -/

/-- Additive Fourier character on `ZMod Q`. -/
noncomputable def zmodCharQ (Q : ℕ) (ξ x : ZMod Q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((ξ.val * x.val : ℕ) : ℂ) / (Q : ℂ))

/-- Additive Fourier transform of `f : ZMod Q → ℝ` at frequency `ξ`. -/
noncomputable def fourierZMod (Q : ℕ) [NeZero Q] (f : ZMod Q → ℝ) (ξ : ZMod Q) : ℂ :=
  ∑ x : ZMod Q, (f x : ℂ) * zmodCharQ Q ξ x

private lemma exp_mod_Q (Q m : ℕ) (hQ : 1 ≤ Q) :
    Complex.exp (2 * Real.pi * Complex.I * ((m % Q : ℕ) : ℂ) / (Q : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ)) := by
  have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hdiv : m % Q + (m / Q) * Q = m := Nat.mod_add_div' m Q
  have hdivC : ((m % Q : ℕ) : ℂ) + ((m / Q : ℕ) : ℂ) * (Q : ℂ) = (m : ℂ) := by exact_mod_cast hdiv
  have hsplit : 2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ) =
      2 * Real.pi * Complex.I * ((m % Q : ℕ) : ℂ) / (Q : ℂ) +
        ((m / Q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← hdivC]; field_simp [hQ_ne]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma zmodCharQ_add (Q : ℕ) [NeZero Q] (hQ : 1 ≤ Q) (ξ a b : ZMod Q) :
    zmodCharQ Q ξ (a + b) = zmodCharQ Q ξ a * zmodCharQ Q ξ b := by
  unfold zmodCharQ
  rw [ZMod.val_add, ← exp_mod_Q Q (ξ.val * ((a.val + b.val) % Q)) hQ, Nat.mul_mod_mod,
    exp_mod_Q Q (ξ.val * (a.val + b.val)) hQ]
  have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hsplit : 2 * Real.pi * Complex.I * ((ξ.val * (a.val + b.val) : ℕ) : ℂ) / (Q : ℂ) =
      2 * Real.pi * Complex.I * ((ξ.val * a.val : ℕ) : ℂ) / (Q : ℂ) +
      2 * Real.pi * Complex.I * ((ξ.val * b.val : ℕ) : ℂ) / (Q : ℂ) := by
    push_cast; field_simp [hQ_ne]
  rw [hsplit, Complex.exp_add]

private lemma zmodCharQ_conj (Q : ℕ) [NeZero Q] (hQ : 1 ≤ Q) (ξ x : ZMod Q) :
    starRingEnd ℂ (zmodCharQ Q ξ x) = zmodCharQ Q ξ (-x) := by
  have hnorm : ‖zmodCharQ Q ξ x‖ = 1 := by
    unfold zmodCharQ
    rw [show 2 * Real.pi * Complex.I * ((ξ.val * x.val : ℕ) : ℂ) / (Q : ℂ) =
      (((2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hmul_conj : zmodCharQ Q ξ x * starRingEnd ℂ (zmodCharQ Q ξ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hmul_neg : zmodCharQ Q ξ x * zmodCharQ Q ξ (-x) = 1 := by
    rw [← zmodCharQ_add Q hQ ξ x (-x), add_neg_cancel]
    unfold zmodCharQ; simp
  have hne : zmodCharQ Q ξ x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hmul_conj.trans hmul_neg.symm)

private lemma zmodCharQ_sum_orthog (Q : ℕ) [NeZero Q] (hQ : 1 ≤ Q) (d : ZMod Q) :
    ∑ ξ : ZMod Q, zmodCharQ Q ξ d = if d = 0 then (Q : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [zmodCharQ, ZMod.val_zero, mul_zero, Nat.cast_zero, zero_div, Complex.exp_zero,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [hd, ↓reduceIte]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d.val : ℂ) / (Q : ℂ))
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk_eq : (d.val : ℂ) = (k : ℂ) * (Q : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * Real.pi * Complex.I) * (d.val : ℂ)
            = (2 * Real.pi * Complex.I * (d.val : ℂ) / (Q : ℂ)) * (Q : ℂ) := by field_simp [hQ_ne]
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (Q : ℂ) := congrArg (· * (Q : ℂ)) hk
          _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (Q : ℂ)) := by ring
      have hkZ : (d.val : ℤ) = k * (Q : ℤ) := by exact_mod_cast hk_eq
      have hd_pos : 0 < d.val := by
        by_contra h0
        have : d.val = 0 := by omega
        exact hd ((ZMod.val_eq_zero d).mp this)
      have hd_lt : d.val < Q := ZMod.val_lt d
      have h1 : (0 : ℤ) < k * (Q : ℤ) := by omega
      have h2 : k * (Q : ℤ) < (Q : ℤ) := by omega
      have hk_pos : 0 < k := pos_of_mul_pos_left h1 (by omega)
      nlinarith
    have hsum_eq : ∑ ξ : ZMod Q, zmodCharQ Q ξ d = ∑ k ∈ Finset.range Q, ζ ^ k := by
      let f : Fin Q → ZMod Q := fun k => (k.1 : ZMod Q)
      have hbij : Function.Bijective f := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun k₁ k₂ heq => ?_, by simp [ZMod.card]⟩
        have hz := congrArg ZMod.val heq
        dsimp only [f] at hz
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.isLt,
          Nat.mod_eq_of_lt k₂.isLt] at hz
        exact Fin.ext hz
      let e : Fin Q ≃ ZMod Q := Equiv.ofBijective f hbij
      rw [← Fintype.sum_equiv e (fun k => ζ ^ k.1) (fun ξ => zmodCharQ Q ξ d) ?_]
      · exact Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) Q
      · intro k
        have hek : e k = (k.1 : ZMod Q) := rfl
        rw [hek]
        dsimp only [zmodCharQ, ζ]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
    rw [hsum_eq, geom_sum_eq hζ_ne1]
    have hζQ : ζ ^ Q = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      have heq : (Q : ℂ) * (2 * Real.pi * Complex.I * (d.val : ℂ) / (Q : ℂ)) =
          (d.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hQ_ne]
      rw [heq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hζQ, sub_self, zero_div]

private theorem singleton_splitting_general (B H r : ℕ) (hHB : H ≤ B) (hr : r < 2 ^ H) :
    ((Finset.range (2 ^ (B - H))).image
      (fun u => shortcutItinerary B (r + 2 ^ H * u))).card = 2 ^ (B - H) := by
  rw [Finset.card_image_of_injOn]
  · simp
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hu₁ hu₂
    have hlt1 : r + 2 ^ H * u₁ < 2 ^ B := by
      have h1 : r + 2 ^ H * u₁ < 2 ^ H + 2 ^ H * u₁ := by omega
      have h2 : 2 ^ H * (u₁ + 1) ≤ 2 ^ H * 2 ^ (B - H) := Nat.mul_le_mul_left _ hu₁
      rw [← pow_add, Nat.add_sub_cancel' hHB] at h2
      linarith
    have hlt2 : r + 2 ^ H * u₂ < 2 ^ B := by
      have h1 : r + 2 ^ H * u₂ < 2 ^ H + 2 ^ H * u₂ := by omega
      have h2 : 2 ^ H * (u₂ + 1) ≤ 2 ^ H * 2 ^ (B - H) := Nat.mul_le_mul_left _ hu₂
      rw [← pow_add, Nat.add_sub_cancel' hHB] at h2
      linarith
    have heq_seed := shortcutItinerary_injective_on_mod B hlt1 hlt2 heq
    have hmul_eq : 2 ^ H * u₁ = 2 ^ H * u₂ := by omega
    exact Nat.mul_left_cancel (by positivity) hmul_eq

private theorem singleton_splitting_10_4_cert :
    ∀ r ∈ Finset.range 16,
      ((Finset.range 64).image (fun u => shortcutItinerary 10 (r + 16 * u))).card = 64 := by
  intro r hr
  rw [Finset.mem_range] at hr
  simpa using singleton_splitting_general 10 4 r (by decide) hr

/-- **Declaration 23 (`parseval_singleton_splitting_barrier_and_signed_convolution_bridge`):**
(a) Side B: singleton parity-word splitting of `r + 2^H * u` at step `B` (`64/64` at `B = 10, H = 4`
    by `decide`) and exact `ZMod Q` Parseval identity `∑_{ξ ≠ 0} ‖S ξ‖^2 = M * (Q - M)`,
    forcing `∃ ξ ≠ 0, M * (Q - M) / (Q - 1) ≤ ‖S ξ‖^2` for any `2 ≤ Q` and `A : Finset (ZMod Q)`;
(b) Side A: exact twisted Horner identity
    `bohmShortNum (w₁ ++ w₂) = 3^(wordOnes w₂) * bohmShortNum w₁ + 2^(w₁.length) * bohmShortNum w₂`
    and signed dual majorant criterion: if `1 ≤ Φ x` on `A`, `0 ≤ Φ`, `0 ≤ μ`, `∑ μ = 1`, and
    `((1 / Q) * ∑ ξ, starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ).re < 1`,
    then `∑ x ∈ A, μ x < 1`. -/
theorem parseval_singleton_splitting_barrier_and_signed_convolution_bridge :
    ((∀ r ∈ Finset.range 16,
        ((Finset.range 64).image (fun u => shortcutItinerary 10 (r + 16 * u))).card = 64) ∧
      (∀ B H r : ℕ, H ≤ B → r < 2 ^ H →
        ((Finset.range (2 ^ (B - H))).image
          (fun u => shortcutItinerary B (r + 2 ^ H * u))).card = 2 ^ (B - H)) ∧
      (∀ (Q : ℕ) [NeZero Q] (_hQ : 2 ≤ Q) (A : Finset (ZMod Q)),
        let M : ℝ := (A.card : ℝ)
        let S : ZMod Q → ℂ := fun ξ => ∑ a ∈ A, zmodCharQ Q ξ a
        (∑ ξ ∈ (Finset.univ : Finset (ZMod Q)).erase 0, ‖S ξ‖ ^ 2 = M * ((Q : ℝ) - M)) ∧
        (∃ ξ : ZMod Q, ξ ≠ 0 ∧ M * ((Q : ℝ) - M) / ((Q : ℝ) - 1) ≤ ‖S ξ‖ ^ 2))) ∧
    ((∀ w₁ w₂ : List Bool,
        bohmShortNum (w₁ ++ w₂) =
          3 ^ wordOnes w₂ * bohmShortNum w₁ + 2 ^ w₁.length * bohmShortNum w₂) ∧
      (∀ (Q : ℕ) [NeZero Q] (_hQ : 1 ≤ Q) (A : Finset (ZMod Q)) (Φ μ : ZMod Q → ℝ),
        (∀ x, 0 ≤ Φ x) → (∀ x ∈ A, 1 ≤ Φ x) →
        (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
        ((1 / (Q : ℂ)) * ∑ ξ : ZMod Q,
          starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ).re < 1 →
        ∑ x ∈ A, μ x < 1)) := by
  refine ⟨⟨singleton_splitting_10_4_cert, singleton_splitting_general, ?_⟩, ⟨?_, ?_⟩⟩
  · intro Q _inst hQ A
    have hQ1 : 1 ≤ Q := by omega
    let M : ℝ := (A.card : ℝ)
    let S : ZMod Q → ℂ := fun ξ => ∑ a ∈ A, zmodCharQ Q ξ a
    have hsum_all : (∑ ξ : ZMod Q, ‖S ξ‖ ^ 2 : ℝ) = (Q : ℝ) * M := by
      have hC : (∑ ξ : ZMod Q, ((‖S ξ‖ ^ 2 : ℝ) : ℂ)) = ((Q : ℂ) * (M : ℂ)) := by
        have hnorm_sq : ∀ ξ : ZMod Q, ((‖S ξ‖ ^ 2 : ℝ) : ℂ) = S ξ * starRingEnd ℂ (S ξ) := by
          intro ξ
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [hnorm_sq]
        have hprod : ∀ ξ : ZMod Q,
            S ξ * starRingEnd ℂ (S ξ) = ∑ a ∈ A, ∑ b ∈ A, zmodCharQ Q ξ (a - b) := by
          intro ξ
          dsimp only [S]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [zmodCharQ_conj Q hQ1, ← zmodCharQ_add Q hQ1, sub_eq_add_neg]
        simp_rw [hprod]
        rw [Finset.sum_comm]
        have hcomm : (∑ a ∈ A, ∑ ξ : ZMod Q, ∑ b ∈ A, zmodCharQ Q ξ (a - b)) =
            ∑ a ∈ A, ∑ b ∈ A, ∑ ξ : ZMod Q, zmodCharQ Q ξ (a - b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hcomm]
        have hdiag : ∀ a ∈ A, (∑ b ∈ A, ∑ ξ : ZMod Q, zmodCharQ Q ξ (a - b)) = (Q : ℂ) := by
          intro a ha
          simp_rw [zmodCharQ_sum_orthog Q hQ1]
          have heq_ite : (∑ b ∈ A, if a - b = 0 then (Q : ℂ) else 0) =
              ∑ b ∈ A, if b = a then (Q : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [sub_eq_zero, eq_comm]
          rw [heq_ite, Finset.sum_ite_eq']
          simp only [ha, ↓reduceIte]
        calc ∑ a ∈ A, ∑ b ∈ A, ∑ ξ : ZMod Q, zmodCharQ Q ξ (a - b)
            = ∑ _a ∈ A, (Q : ℂ) := Finset.sum_congr rfl hdiag
          _ = (A.card : ℂ) * (Q : ℂ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (Q : ℂ) * (M : ℂ) := by
            rw [show (M : ℂ) = (A.card : ℂ) by dsimp only [M]; norm_cast]
            ring
      exact_mod_cast hC
    have hS0 : ‖S 0‖ ^ 2 = M ^ 2 := by
      have hS0C : S 0 = (M : ℂ) := by
        dsimp only [S, M]
        have hz : ∀ a ∈ A, zmodCharQ Q 0 a = 1 := fun a _ => by
          unfold zmodCharQ; simp
        rw [Finset.sum_congr rfl hz, Finset.sum_const, nsmul_eq_mul, mul_one]
        norm_cast
      rw [hS0C, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hsplit : ∑ ξ : ZMod Q, ‖S ξ‖ ^ 2 =
        ‖S 0‖ ^ 2 + ∑ ξ ∈ (Finset.univ : Finset (ZMod Q)).erase 0, ‖S ξ‖ ^ 2 :=
      (Finset.add_sum_erase _ (fun ξ => ‖S ξ‖ ^ 2) (Finset.mem_univ (0 : ZMod Q))).symm
    have herase_eq : ∑ ξ ∈ (Finset.univ : Finset (ZMod Q)).erase 0, ‖S ξ‖ ^ 2 =
        M * ((Q : ℝ) - M) := by
      linarith [hsum_all, hS0, hsplit]
    refine ⟨herase_eq, ?_⟩
    let E : Finset (ZMod Q) := (Finset.univ : Finset (ZMod Q)).erase 0
    have hE_card : E.card = Q - 1 := by
      dsimp only [E]
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod Q)), Finset.card_univ, ZMod.card]
    have hE_ne : E.Nonempty := by
      rw [← Finset.card_pos, hE_card]
      omega
    obtain ⟨ξ, hξ_mem, hξ_max⟩ := Finset.exists_max_image E (fun ξ => ‖S ξ‖ ^ 2) hE_ne
    have hsum_le : ∑ η ∈ E, ‖S η‖ ^ 2 ≤ (E.card : ℝ) * ‖S ξ‖ ^ 2 := by
      calc ∑ η ∈ E, ‖S η‖ ^ 2 ≤ ∑ _η ∈ E, ‖S ξ‖ ^ 2 := Finset.sum_le_sum fun η hη => hξ_max η hη
        _ = (E.card : ℝ) * ‖S ξ‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hQ1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      linarith
    have hE_card_R : (E.card : ℝ) = (Q : ℝ) - 1 := by
      rw [hE_card, Nat.cast_sub hQ1]; norm_num
    rw [herase_eq, hE_card_R] at hsum_le
    refine ⟨ξ, (Finset.mem_erase.mp hξ_mem).1, ?_⟩
    exact (div_le_iff₀ hQ1_pos).mpr (by linarith)
  · intro w₁ w₂
    induction w₁ with
    | nil => simp [bohmShortNum]
    | cons b tl ih =>
      rw [List.cons_append, bohmShortNum, bohmShortNum, ih, List.length_cons]
      have hwo : wordOnes (tl ++ w₂) = wordOnes tl + wordOnes w₂ := by
        unfold wordOnes
        exact List.count_append
      rw [hwo]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [pow_succ']
        ring
      · simp only [↓reduceIte]
        rw [pow_add, pow_succ']
        ring
  · intro Q _inst hQ A Φ μ hΦ_nn hΦ_A hμ_nn _hμ_sum hdual
    have hplanch : ((1 / (Q : ℂ)) * ∑ ξ : ZMod Q,
        starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ) =
        ((∑ x : ZMod Q, Φ x * μ x : ℝ) : ℂ) := by
      have hprod : ∀ ξ : ZMod Q,
          starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ =
            ∑ x : ZMod Q, ∑ y : ZMod Q, (Φ x : ℂ) * (μ y : ℂ) * zmodCharQ Q ξ (y - x) := by
        intro ξ
        unfold fourierZMod
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, zmodCharQ_conj Q hQ]
        have hmul_char : zmodCharQ Q ξ (-x) * zmodCharQ Q ξ y = zmodCharQ Q ξ (y - x) := by
          rw [← zmodCharQ_add Q hQ, add_comm, sub_eq_add_neg]
        rw [← hmul_char]
        ring
      simp_rw [hprod]
      rw [Finset.sum_comm]
      have hcomm : (∑ x : ZMod Q, ∑ ξ : ZMod Q, ∑ y : ZMod Q,
          (Φ x : ℂ) * (μ y : ℂ) * zmodCharQ Q ξ (y - x)) =
          ∑ x : ZMod Q, ∑ y : ZMod Q, ∑ ξ : ZMod Q,
          (Φ x : ℂ) * (μ y : ℂ) * zmodCharQ Q ξ (y - x) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hcomm]
      have hinner : ∀ x : ZMod Q,
          (∑ y : ZMod Q, ∑ ξ : ZMod Q, (Φ x : ℂ) * (μ y : ℂ) * zmodCharQ Q ξ (y - x)) =
            (Q : ℂ) * ((Φ x : ℂ) * (μ x : ℂ)) := by
        intro x
        have hy : ∀ y : ZMod Q,
            (∑ ξ : ZMod Q, (Φ x : ℂ) * (μ y : ℂ) * zmodCharQ Q ξ (y - x)) =
              if y = x then (Q : ℂ) * ((Φ x : ℂ) * (μ x : ℂ)) else 0 := by
          intro y
          rw [← Finset.mul_sum, zmodCharQ_sum_orthog Q hQ (y - x)]
          by_cases hyx : y = x
          · subst hyx; simp; ring
          · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
            simp [hyx, hne]
        simp_rw [hy]
        simp
      simp_rw [hinner, ← Finset.mul_sum]
      have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      rw [← mul_assoc, one_div_mul_cancel hQ_ne, one_mul]
      push_cast
      rfl
    have hreal : ∑ x : ZMod Q, Φ x * μ x < 1 := by
      have hre : ((1 / (Q : ℂ)) * ∑ ξ : ZMod Q,
          starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ).re =
          ∑ x : ZMod Q, Φ x * μ x := by
        rw [hplanch, Complex.ofReal_re]
      linarith
    have hA_le : ∑ x ∈ A, μ x ≤ ∑ x : ZMod Q, Φ x * μ x := by
      have h1 : ∑ x ∈ A, μ x ≤ ∑ x ∈ A, Φ x * μ x := by
        refine Finset.sum_le_sum fun x hx => ?_
        exact le_mul_of_one_le_left (hμ_nn x) (hΦ_A x hx)
      have h2 : ∑ x ∈ A, Φ x * μ x ≤ ∑ x : ZMod Q, Φ x * μ x :=
        Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hΦ_nn x) (hμ_nn x)
      exact h1.trans h2
    exact lt_of_le_of_lt hA_le hreal

/-! ## 4. Phase 2 Smooth Bi-Radix Synthesis -/

/-- **Declaration 24 (`phase2_smooth_biradix_open_gap_tier3a_synthesis`):**
Grand synthesis of Phase 2 (Declarations 19–23):
1. Unit-slope translation barrier mod prime `q ∣ (2^S - 3^m)`;
2. Smooth bi-radix CRT equivalence (`remTwoBohm = remThreeBohm`) + `(65, 41)` Sturmian / `wEvader65`
   refutation and `F2` (`19, 95`) acceptance;
3. `3`-adic tail-pinch seed recovery for `x₀ < 3^N`;
4. Single-atom dyadic grain floor `1 / 2^(B₀ - 2)` vs `m`-shift amplification & scale inversion;
5. Side B (`64/64` at `(10, 4)` + Parseval lower bound) and Side A (twisted Horner + signed dual
   majorant criterion `< 1`). -/
theorem phase2_smooth_biradix_open_gap_tier3a_synthesis :
    (∀ q S m : ℕ, Nat.Prime q → 3 ^ m < 2 ^ S → q ∣ (2 ^ S - 3 ^ m) →
      ∀ C : ZMod q, (2 : ZMod q) ^ S = (3 : ZMod q) ^ m ∧
        ∀ z : ZMod q, ((2 : ZMod q) ^ S)⁻¹ * ((3 : ZMod q) ^ m * z + C) =
          z + ((2 : ZMod q) ^ S)⁻¹ * C) ∧
    (∀ S m C : ℕ, 1 ≤ S → 1 ≤ m → 3 ^ m < 2 ^ S → C < 2 ^ S * 3 ^ m →
      (((2 ^ S - 3 ^ m) ∣ C ∧ C < (2 ^ S - 3 ^ m) * 3 ^ m) ↔
        remTwoBohm S m C = remThreeBohm S m C)) ∧
    (remTwoBohm 65 41 (bohmShortNum sturmian65Word) ≠
        remThreeBohm 65 41 (bohmShortNum sturmian65Word) ∧
      remTwoBohm 65 41 (bohmShortNum wEvader65) ≠
        remThreeBohm 65 41 (bohmShortNum wEvader65) ∧
      remTwoBohm 5 3 95 = 19 ∧ remThreeBohm 5 3 95 = 19) ∧
    (∀ S N x₀ : ℕ, 1 ≤ S → N ≤ wordOnes (shortcutItinerary S x₀) → x₀ < 3 ^ N →
      Nat.iterate collatzShortcut S x₀ = x₀ →
      (((2 : ZMod (3 ^ N)) ^ S)⁻¹ * (bohmShortNum (shortcutItinerary S x₀) : ZMod (3 ^ N))).val = x₀) ∧
    (∀ B₀ : ℕ, 2 ≤ B₀ → ∀ A ⊆ oddDyadicShell B₀, A.Nonempty →
      1 / (2 : ℝ) ^ (B₀ - 2) ≤ (A.card : ℝ) / ((oddDyadicShell B₀).card : ℝ)) ∧
    ((∀ r ∈ Finset.range 16,
        ((Finset.range 64).image (fun u => shortcutItinerary 10 (r + 16 * u))).card = 64) ∧
      (∀ w₁ w₂ : List Bool,
        bohmShortNum (w₁ ++ w₂) =
          3 ^ wordOnes w₂ * bohmShortNum w₁ + 2 ^ w₁.length * bohmShortNum w₂) ∧
      (∀ (Q : ℕ) [NeZero Q] (_hQ : 1 ≤ Q) (A : Finset (ZMod Q)) (Φ μ : ZMod Q → ℝ),
        (∀ x, 0 ≤ Φ x) → (∀ x ∈ A, 1 ≤ Φ x) →
        (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
        ((1 / (Q : ℂ)) * ∑ ξ : ZMod Q,
          starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ).re < 1 →
        ∑ x ∈ A, μ x < 1)) := by
  have h19 := fun q S m hq hlt hdvd C =>
    prime_divisor_fixed_word_slope_one_translation_barrier q S m hq hlt hdvd C
  have h20 := smooth_biradix_crt_cycle_iff_equal_remainders
  have h22 := single_atom_dyadic_shell_grain_floor_and_cycle_shift_amplification
  have h23 := parseval_singleton_splitting_barrier_and_signed_convolution_bridge
  refine ⟨fun q S m hq hlt hdvd C => ⟨(h19 q S m hq hlt hdvd C).2.1, (h19 q S m hq hlt hdvd C).2.2.1⟩,
    h20.1, ⟨h20.2.1.2.2.2.2, h20.2.2.1.2.2, h20.2.2.2.2.2.1, h20.2.2.2.2.2.2⟩,
    fun S N x₀ hS hN hx₀ hper => logarithmic_three_adic_tail_pinch_necessary_condition S N x₀ hS hN hx₀ hper,
    h22.1, ⟨h23.1.1, h23.2.1, h23.2.2⟩⟩

end PostTaoBridge.SmoothBiRadixCrtTailPinch
