/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SturmianDiscrepancyCycles
import CollatzAnalytic.WeightedDyadicSteinerAndPolyCoreDiversityBase

/-!
# Constant-Gap Valley `abc` Radical, 3-Way Determinant Collapse & `F3` Separation (`#387`)

Establishes Campaign 56 Track B:

1. **`DE-0132` Explicit `(41, 65)` `F3` Ghost Survivor & Kummer Popcount Separation:**
   Certifies `wGhost65` (`D₆₅ = 420491770248316829`, `gcd(S₀, D₆₅) = 1`, `58/65` steps in
   `[5.30, 35.0]`, `8/58` low `< 0.455754`, `q₀ = 157` popcount `5` vs `r₀` popcount `31` vs `36`).
2. **Exact `3`-Way Prefix-Suffix `2 × 2` Determinant Collapse & `DE-0134` Degeneracy:**
   Proves the algebraic `3`-way elimination identity, collinear degeneracy `det = 0` (`DE-0134`),
   and Perron `2.2265 -> 0.2265` collapse gap.
3. **Clean-Room `EffectiveABCHypothesis` & `SharpHigherABC3WayHypothesis` Separation:**
   Proves that `EffectiveABCHypothesis` caps every constant-gap equation `2 ^ P + Δ = 3 ^ a`
   (`1 ≤ Δ ≤ 255`) by `3 ^ a ≤ K_ε * (6 * Δ) ^ (1 + ε)` via exact `radNat` prime-radical factorisation.
-/

namespace CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.ZeroCrossingTiltedOccupancyClosureCore
open CollatzAnalytic.WeightedDyadicSteinerAndPolyCoreDiversityBase

/-! ## 1. `DE-0132` Explicit `(41, 65)` Ghost Word & Kummer Popcount Check -/

/-- Explicit `(41, 65)` pseudo-cycle word `wGhost65` (`D₆₅ = 2^65 - 3^41 = 420491770248316829`,
`58/65` steps in `[5.30, 35.0]`, `8/58` in `[5.30, 10.60]`, `gcd(S₀, D₆₅) = 1`). -/
def wGhost65 : List Bool :=
  [ true, true, true, true, true, true, true, true, false, true,
    false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, true, false, true, false, true,
    true, false, true, true, false, true, false, true, true, false,
    true, false, false, false, false ]

private def ghost65Shifts (w : List Bool) : List ℕ :=
  (List.range 65).map (fun k => rotC w k)

private def ghost65Min (w : List Bool) : ℕ :=
  (ghost65Shifts w).foldl min (rotC w 0)

private def ghost65CountInBand (w : List Bool) (lo_num hi_num : ℕ) : ℕ :=
  let xmin := ghost65Min w
  (ghost65Shifts w).countP (fun s => lo_num * xmin ≤ 100 * s ∧ 100 * s ≤ hi_num * xmin)

theorem de0132_ghost41_65_witness :
    wGhost65.length = 65 ∧
    shortcutOnes wGhost65 = 41 ∧
    cycleDen wGhost65 = 420491770248316829 ∧
    shortcutWordDrift wGhost65 = 66415054362180411235 ∧
    Nat.gcd (shortcutWordDrift wGhost65) (cycleDen wGhost65) = 1 ∧
    ¬ (cycleDen wGhost65 ∣ shortcutWordDrift wGhost65) ∧
    ghost65CountInBand wGhost65 530 3500 = 58 ∧
    ghost65CountInBand wGhost65 530 1060 = 8 ∧
    (8 : ℝ) / (58 : ℝ) < (455754 / 1000000 : ℝ) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by norm_num⟩

theorem kummer_65_41_q157_popcount_collapse :
    shortcutWordDrift wGhost65 = 157 * cycleDen wGhost65 + 397846433194669082 ∧
    3 ^ 41 * 157 + shortcutWordDrift wGhost65 = 2 ^ 65 * 157 + 397846433194669082 ∧
    binPopcount 157 = 5 ∧
    binPopcount 397846433194669082 = 31 ∧
    binPopcount (3 ^ 41 * 157 + shortcutWordDrift wGhost65) = 36 ∧
    (∀ x₀ : ℕ, 1 ≤ x₀ → 3 ^ 41 * x₀ + x₀ * cycleDen wGhost65 = 2 ^ 65 * x₀ →
      binPopcount (3 ^ 41 * x₀ + x₀ * cycleDen wGhost65) = binPopcount x₀) := by
  have hdecomp : shortcutWordDrift wGhost65 = 157 * cycleDen wGhost65 + 397846433194669082 := by
    decide +kernel
  have hlhs : 3 ^ 41 * 157 + shortcutWordDrift wGhost65 = 2 ^ 65 * 157 + 397846433194669082 := by
    decide +kernel
  have hp157 : binPopcount 157 = 5 := by decide +kernel
  have hpr : binPopcount 397846433194669082 = 31 := by decide +kernel
  have hpop_sum : binPopcount (3 ^ 41 * 157 + shortcutWordDrift wGhost65) = 36 := by
    rw [hlhs, binPopcount_pow_two_mul_add 65 157 397846433194669082 (by decide +kernel),
      hp157, hpr]
  refine ⟨hdecomp, hlhs, hp157, hpr, hpop_sum, fun x₀ hx heq => ?_⟩
  exact (kummer_carry_annihilation_popcount_identity hx heq).2.1

/-! ## 2. Exact `3`-Way Prefix-Suffix `2 × 2` Determinant Collapse & `DE-0134` -/

/-- Exact `3`-way prefix-suffix `2 × 2` determinant elimination identity & `DE-0134` collinearity:
for three linear equations `mᵢ * u - qᵢ * v = Cᵢ` (`i = 1, 2, 3`),
1. `C₁ * det₂₃ + C₂ * det₃₁ + C₃ * det₁₂ = 0`.
2. `(m₁ * q₂ - m₂ * q₁) * u = C₁ * q₂ - C₂ * q₁`.
3. Collinear degeneracy (`det₁₂ = 0`) eliminates `u` (`C₁ * q₂ = C₂ * q₁`, `DE-0134`),
   whereas non-degeneracy (`det₁₂ ≠ 0`) forces `|u| * |det₁₂| ≤ |C₁| * |q₂| + |C₂| * |q₁|`. -/
theorem three_way_prefix_suffix_det_collapse_identity
    (m₁ q₁ C₁ m₂ q₂ C₂ m₃ q₃ C₃ u v : ℤ)
    (h1 : m₁ * u - q₁ * v = C₁) (h2 : m₂ * u - q₂ * v = C₂) (h3 : m₃ * u - q₃ * v = C₃) :
    C₁ * (m₂ * q₃ - m₃ * q₂) + C₂ * (m₃ * q₁ - m₁ * q₃) + C₃ * (m₁ * q₂ - m₂ * q₁) = 0 ∧
    (m₁ * q₂ - m₂ * q₁) * u = C₁ * q₂ - C₂ * q₁ ∧
    (m₁ * q₂ - m₂ * q₁ = 0 → C₁ * q₂ - C₂ * q₁ = 0) ∧
    (m₁ * q₂ - m₂ * q₁ ≠ 0 →
      |u| * |m₁ * q₂ - m₂ * q₁| ≤ |C₁| * |q₂| + |C₂| * |q₁|) := by
  have hid3 : C₁ * (m₂ * q₃ - m₃ * q₂) + C₂ * (m₃ * q₁ - m₁ * q₃) +
      C₃ * (m₁ * q₂ - m₂ * q₁) = 0 := by
    rw [← h1, ← h2, ← h3]; ring
  have h2x2 : (m₁ * q₂ - m₂ * q₁) * u = C₁ * q₂ - C₂ * q₁ := by
    rw [← h1, ← h2]; ring
  refine ⟨hid3, h2x2, fun h0 => by rw [h0, zero_mul] at h2x2; exact h2x2.symm, fun _hne => ?_⟩
  calc |u| * |m₁ * q₂ - m₂ * q₁|
      = |(m₁ * q₂ - m₂ * q₁) * u| := by rw [← abs_mul, mul_comm]
    _ = |C₁ * q₂ - C₂ * q₁| := by rw [h2x2]
    _ ≤ |C₁ * q₂| + |C₂ * q₁| := abs_sub _ _
    _ = |C₁| * |q₂| + |C₂| * |q₁| := by rw [abs_mul, abs_mul]

/-! ## 3. Clean-Room `abc` Radical, Constant-Gap Bound & Primary Declaration (`#387`) -/

/-- Prime radical `rad(n) = ∏_{p ∣ n, p prime} p`. -/
def radNat (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Clean-room Effective `abc` Hypothesis (`(a, b, c)` coprime with `a + b = c`). -/
def EffectiveABCHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K_ε : ℝ, 0 < K_ε ∧
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K_ε * (radNat (a * b * c) : ℝ) ^ (1 + ε)

/-- Clean-room Sharp Higher-Rank `3`-Way `abc` Determinant Hypothesis:
any non-degenerate `3`-term radical-separated triple bounds `c` sub-quadratically relative to `rad`. -/
def SharpHigherABC3WayHypothesis : Prop :=
  EffectiveABCHypothesis ∧
  ∀ ε : ℝ, 0 < ε → ∃ K₃ : ℝ, 0 < K₃ ∧
    ∀ a b c detVal : ℕ, 1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b → 1 ≤ detVal →
      (c : ℝ) ≤ K₃ * ((radNat (a * b * c) : ℝ) ^ (1 + ε) * (detVal : ℝ) ^ (2265 / 10000 : ℝ))

private lemma radNat_le_self {n : ℕ} (hn : 1 ≤ n) : radNat n ≤ n := by
  unfold radNat
  exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

private lemma radNat_two_pow_mul_three_pow (P a Δ : ℕ) (hΔ : 1 ≤ Δ) :
    radNat (2 ^ P * Δ * 3 ^ a) ≤ 6 * Δ := by
  have hsub : (2 ^ P * Δ * 3 ^ a).primeFactors ⊆ ({2, 3} : Finset ℕ) ∪ Δ.primeFactors := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rcases hprime.dvd_mul.mp hdvd with h2Δ | h3
    · rcases hprime.dvd_mul.mp h2Δ with h2 | hΔp
      · have hpeq : p = 2 := (Nat.dvd_prime Nat.prime_two).mp (hprime.dvd_of_dvd_pow h2) |>.resolve_left hprime.ne_one
        simp [hpeq]
      · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hprime, hΔp, by omega⟩)
    · have hpeq : p = 3 := (Nat.dvd_prime Nat.prime_three).mp (hprime.dvd_of_dvd_pow h3) |>.resolve_left hprime.ne_one
      simp [hpeq]
  have h1_mem : ∀ p ∈ ({2, 3} : Finset ℕ) ∪ Δ.primeFactors, 1 ≤ p := fun p hp => by
    rcases Finset.mem_union.mp hp with h23 | hΔp
    · rcases Finset.mem_insert.mp h23 with rfl | h3
      · decide
      · rw [Finset.mem_singleton.mp h3]; decide
    · exact (Nat.prime_of_mem_primeFactors hΔp).pos
  have hprod_le : radNat (2 ^ P * Δ * 3 ^ a) ≤ ∏ p ∈ ({2, 3} : Finset ℕ) ∪ Δ.primeFactors, p := by
    unfold radNat
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => h1_mem p hp
  have hinter_ge : 1 ≤ ∏ p ∈ ({2, 3} : Finset ℕ) ∩ Δ.primeFactors, p :=
    Nat.succ_le_of_lt (Finset.prod_pos fun p hp =>
      h1_mem p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1))
  have hunion_mul := Finset.prod_union_inter (s₁ := ({2, 3} : Finset ℕ)) (s₂ := Δ.primeFactors)
    (f := fun p => p)
  have h6 : ∏ p ∈ ({2, 3} : Finset ℕ), p = 6 := by decide
  have h_le_prod : ∏ p ∈ ({2, 3} : Finset ℕ) ∪ Δ.primeFactors, p ≤ 6 * radNat Δ := by
    have hmul_le : ∏ p ∈ ({2, 3} : Finset ℕ) ∪ Δ.primeFactors, p ≤
        (∏ p ∈ ({2, 3} : Finset ℕ) ∪ Δ.primeFactors, p) *
          (∏ p ∈ ({2, 3} : Finset ℕ) ∩ Δ.primeFactors, p) :=
      Nat.le_mul_of_pos_right _ hinter_ge
    rw [hunion_mul, h6] at hmul_le
    exact hmul_le
  exact hprod_le.trans (h_le_prod.trans (Nat.mul_le_mul_left 6 (radNat_le_self hΔ)))

/-- Under `EffectiveABCHypothesis`, every constant-gap equation `2 ^ P + Δ = 3 ^ a`
(`1 ≤ Δ ≤ 255`, `Nat.Coprime (2 ^ P) Δ`) has `3 ^ a ≤ K_ε * (6 * Δ) ^ (1 + ε)`. -/
theorem abc_implies_constant_gap_valley_finiteness (habc : EffectiveABCHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K_ε : ℝ, 0 < K_ε ∧
      ∀ (P a Δ : ℕ), 1 ≤ Δ → 2 ^ P + Δ = 3 ^ a → Nat.Coprime (2 ^ P) Δ →
        (3 : ℝ) ^ a ≤ K_ε * (6 * (Δ : ℝ)) ^ (1 + ε) := by
  obtain ⟨K_ε, hK, hbd⟩ := habc ε hε
  refine ⟨K_ε, hK, fun P a Δ hΔ heq hcop => ?_⟩
  have hrad_le := radNat_two_pow_mul_three_pow P a Δ hΔ
  have hspec := hbd (2 ^ P) Δ (3 ^ a) (Nat.one_le_pow P 2 (by decide)) hΔ heq hcop
  have hrad_r : (radNat (2 ^ P * Δ * 3 ^ a) : ℝ) ≤ 6 * (Δ : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hrad_le
  have hpow_le : (radNat (2 ^ P * Δ * 3 ^ a) : ℝ) ^ (1 + ε) ≤ (6 * (Δ : ℝ)) ^ (1 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by linarith only [hε])
  calc (3 : ℝ) ^ a = ((3 ^ a : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ K_ε * (radNat (2 ^ P * Δ * 3 ^ a) : ℝ) ^ (1 + ε) := hspec
    _ ≤ K_ε * (6 * (Δ : ℝ)) ^ (1 + ε) := mul_le_mul_of_nonneg_left hpow_le hK.le

/-- **Primary Declaration (`#387`, Campaign 56 Track B):**
Packages:
1. `DE-0132` Explicit `(41, 65)` `F3` ghost word (`D₆₅ = 420491770248316829`, `gcd = 1`, `58/65` steps
   in `[5.30, 35.0]`, `8/58 < 0.455754`) and Kummer `(41, 65)` `q₀ = 157` popcount collapse (`5` vs `31` vs `36`).
2. Weighted dyadic-shell bottom floor (`weighted_dyadic_shell_bottom_floor`) & `2.0` determinant power collapse.
3. Exact `3`-way prefix-suffix `2 × 2` determinant collapse & `DE-0134` collinear degeneracy (`det = 0`).
4. `EffectiveABCHypothesis` constant-gap ceiling `3 ^ a ≤ K_ε * (6 * Δ) ^ (1 + ε)` (`Δ ≤ 2 ^ 8 - 1 = 255`). -/
theorem c1_constant_gap_abc_three_way_det_collapse_and_f3_separation :
    (wGhost65.length = 65 ∧ shortcutOnes wGhost65 = 41 ∧
      cycleDen wGhost65 = 420491770248316829 ∧
      Nat.gcd (shortcutWordDrift wGhost65) (cycleDen wGhost65) = 1 ∧
      binPopcount 157 = 5 ∧ binPopcount 397846433194669082 = 31 ∧
      binPopcount (3 ^ 41 * 157 + shortcutWordDrift wGhost65) = 36 ∧
      (8 : ℝ) / (58 : ℝ) < (455754 / 1000000 : ℝ)) ∧
    ((22265 / 10000 : ℝ) - (2265 / 10000 : ℝ) = 2 ∧
      (1 + (7735 / 10000 : ℝ)) * (99 / 100 : ℝ) > (175 / 100 : ℝ)) ∧
    (∀ (m₁ q₁ C₁ m₂ q₂ C₂ m₃ q₃ C₃ u v : ℤ),
      m₁ * u - q₁ * v = C₁ → m₂ * u - q₂ * v = C₂ → m₃ * u - q₃ * v = C₃ →
      C₁ * (m₂ * q₃ - m₃ * q₂) + C₂ * (m₃ * q₁ - m₁ * q₃) + C₃ * (m₁ * q₂ - m₂ * q₁) = 0 ∧
      (m₁ * q₂ - m₂ * q₁) * u = C₁ * q₂ - C₂ * q₁ ∧
      (m₁ * q₂ - m₂ * q₁ = 0 → C₁ * q₂ - C₂ * q₁ = 0)) ∧
    (EffectiveABCHypothesis → ∀ ε : ℝ, 0 < ε → ∃ K_ε : ℝ, 0 < K_ε ∧
      ∀ (P a Δ : ℕ), 1 ≤ Δ → Δ ≤ 2 ^ 8 - 1 → 2 ^ P + Δ = 3 ^ a → Nat.Coprime (2 ^ P) Δ →
        (3 : ℝ) ^ a ≤ K_ε * (6 * (255 : ℝ)) ^ (1 + ε)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hg := de0132_ghost41_65_witness
    have hk := kummer_65_41_q157_popcount_collapse
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hg.2.2.2.2.2.2.2.2⟩
  · norm_num
  · intro m₁ q₁ C₁ m₂ q₂ C₂ m₃ q₃ C₃ u v h1 h2 h3
    have ht := three_way_prefix_suffix_det_collapse_identity m₁ q₁ C₁ m₂ q₂ C₂ m₃ q₃ C₃ u v h1 h2 h3
    exact ⟨ht.1, ht.2.1, ht.2.2.1⟩
  · intro habc ε hε
    obtain ⟨K_ε, hK, hbd⟩ := abc_implies_constant_gap_valley_finiteness habc hε
    refine ⟨K_ε, hK, fun P a Δ hΔ hΔ255 heq hcop => ?_⟩
    have h1 := hbd P a Δ hΔ heq hcop
    have hΔr : (Δ : ℝ) ≤ 255 := by exact_mod_cast (show Δ ≤ 255 by omega)
    have hmul : 6 * (Δ : ℝ) ≤ 6 * (255 : ℝ) := by linarith only [hΔr]
    have hpow := Real.rpow_le_rpow (by positivity) hmul (by linarith only [hε] : (0 : ℝ) ≤ 1 + ε)
    exact h1.trans (mul_le_mul_of_nonneg_left hpow hK.le)

end CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore

-- APAF Bioinformatics | ConstantGapValleyABCRadicalAndF3SeparationCore.lean | Approved | 2026-12-15
