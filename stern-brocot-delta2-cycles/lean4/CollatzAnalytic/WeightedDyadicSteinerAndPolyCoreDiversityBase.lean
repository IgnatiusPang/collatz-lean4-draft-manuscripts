/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ZeroCrossingTiltedOccupancyClosureCore
import CollatzAnalytic.ElevatedPlateauCoreInjectivityAndSlidingWindowDiversityCore
import CollatzAnalytic.SubExponentialCloudSteinerFactorPShavingBase

/-!
# Weighted Dyadic-Shell Steiner Split & Polynomial Core Diversity Base (`Track 56B` Part 1)

Establishes foundational bounds supporting `ConstantGapValleyABCRadicalAndF3SeparationCore` (`#387`):

1. **Weighted Dyadic-Shell Steiner Split & Bottom-Shell Floor:**
   Exact shell decomposition of low-cloud harmonic weights `∑ v ∈ V_{≤ P}, 1 / x v`, showing
   how any harmonic density `ρ_tot * |V_{≤ P}| / x_min ≤ ∑ v ∈ V_{≤ P}, 1 / x v` forces at
   least `(2 * ρ_tot - 1) * |V_{≤ P}|` valleys inside the bottom dyadic shell `[x_min, 2 * x_min)`.
2. **Exact Non-Carry Binary Popcount Addition (`binPopcount_pow_two_mul_add`):**
   Universal proof of `binPopcount (2 ^ P * q + r) = binPopcount q + binPopcount r` for `r < 2 ^ P`,
   underpinning the Kummer `(41, 65)` `q₀ = 157` binary carry-annihilation separation.
3. **Sliding-Window Polynomial `{2, 3}`-Free Core Diversity Floor:**
   Specialisation of `sliding_window_sixFree_core_diversity_floor` under `HasTwoLogMeasure (1 + ε) C_κ`
   together with the Perron-upgraded exponent identities (`0.7635`, `0.88675`, `1.11325`, `2.2265`,
   `0.2265`, collapse `2.0`).
-/

namespace CollatzAnalytic.WeightedDyadicSteinerAndPolyCoreDiversityBase

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ZeroCrossingTiltedOccupancyClosureCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore
open CollatzAnalytic.ElevatedPlateauCoreInjectivityAndSlidingWindowDiversityCore
open CollatzAnalytic.SubExponentialCloudSteinerFactorPShavingBase

/-! ## 1. Weighted Dyadic-Shell Steiner Split & Bottom-Shell Floor -/

/-- For any low-cloud valley set `V_lo` (`x_min ≤ x v ≤ P * x_min`, `2 ≤ P`), splitting out
the bottom dyadic shell `shell 0 := V_lo.filter (fun v => x v < 2 * x_min)` bounds the harmonic
sum by `(|shell 0| + (|V_lo| - |shell 0|) / 2) / x_min`, forcing `|shell 0| ≥ (2 * ρ_tot - 1) * |V_lo|`
whenever `ρ_tot * |V_lo| / x_min ≤ ∑ v ∈ V_lo, 1 / x v`. -/
private lemma real_div_add_two_div (a b x : ℝ) (hx : x ≠ 0) :
    a / x + b / (2 * x) = (a + b / 2) / x := by
  field_simp

theorem weighted_dyadic_shell_bottom_floor {m x_min P : ℕ} (x : Fin m → ℕ)
    (V_lo : Finset (Fin m)) (hx_min : 1 ≤ x_min) (_hP : 2 ≤ P)
    (hV_bounds : ∀ v ∈ V_lo, x_min ≤ x v ∧ x v ≤ P * x_min) :
    let shell0 := V_lo.filter (fun v => x v < 2 * x_min)
    let rest := V_lo.filter (fun v => 2 * x_min ≤ x v)
    V_lo = shell0 ∪ rest ∧ Disjoint shell0 rest ∧
    ∑ v ∈ V_lo, (1 : ℝ) / (x v : ℝ) ≤
      ((shell0.card : ℝ) + (rest.card : ℝ) / 2) / (x_min : ℝ) ∧
    (∀ ρ_tot : ℝ,
      ρ_tot * (V_lo.card : ℝ) / (x_min : ℝ) ≤ ∑ v ∈ V_lo, (1 : ℝ) / (x v : ℝ) →
      (2 * ρ_tot - 1) * (V_lo.card : ℝ) ≤ (shell0.card : ℝ)) := by
  intro shell0 rest
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx_min
  have hpart : V_lo = shell0 ∪ rest := by
    ext v
    simp only [shell0, rest, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      by_cases hlt : x v < 2 * x_min
      · exact Or.inl ⟨hv, hlt⟩
      · exact Or.inr ⟨hv, le_of_not_gt hlt⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hdisj : Disjoint shell0 rest :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_le_of_gt h1 h2
  have hsum0 : ∑ v ∈ shell0, (1 : ℝ) / (x v : ℝ) ≤ (shell0.card : ℝ) / (x_min : ℝ) := calc
    ∑ v ∈ shell0, (1 : ℝ) / (x v : ℝ)
        ≤ ∑ _v ∈ shell0, (1 : ℝ) / (x_min : ℝ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          exact div_le_div_of_nonneg_left zero_le_one hx_pos
            (Nat.cast_le.mpr (hV_bounds v (Finset.mem_filter.mp hv).1).1)
    _ = (shell0.card : ℝ) / (x_min : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum1 : ∑ v ∈ rest, (1 : ℝ) / (x v : ℝ) ≤ (rest.card : ℝ) / (2 * (x_min : ℝ)) := calc
    ∑ v ∈ rest, (1 : ℝ) / (x v : ℝ)
        ≤ ∑ _v ∈ rest, (1 : ℝ) / (2 * (x_min : ℝ)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have h2 : (2 * (x_min : ℝ)) ≤ (x v : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hv).2
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) h2
    _ = (rest.card : ℝ) / (2 * (x_min : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have htot : ∑ v ∈ V_lo, (1 : ℝ) / (x v : ℝ) ≤
      ((shell0.card : ℝ) + (rest.card : ℝ) / 2) / (x_min : ℝ) := by
    conv_lhs => rw [hpart, Finset.sum_union hdisj]
    exact (add_le_add hsum0 hsum1).trans_eq (real_div_add_two_div _ _ _ hx_pos.ne')
  refine ⟨hpart, hdisj, htot, fun ρ_tot hρ => ?_⟩
  have hcard_eq : (V_lo.card : ℝ) = (shell0.card : ℝ) + (rest.card : ℝ) := by
    have hnat : V_lo.card = shell0.card + rest.card := by
      conv_lhs => rw [hpart]
      exact Finset.card_union_of_disjoint hdisj
    exact_mod_cast hnat
  have hcomb : ρ_tot * (V_lo.card : ℝ) / (x_min : ℝ) ≤
      ((shell0.card : ℝ) + (rest.card : ℝ) / 2) / (x_min : ℝ) := hρ.trans htot
  have hnum : ρ_tot * (V_lo.card : ℝ) ≤ (shell0.card : ℝ) + (rest.card : ℝ) / 2 :=
    (div_le_div_iff_of_pos_right hx_pos).mp hcomb
  linarith only [hnum, hcard_eq]

/-- Weighted dyadic-shell partition across `Nat.log 2 P + 1` shells `[2^j * x_min, 2^(j+1) * x_min)`:
the total harmonic sum decomposes exactly over `j < Nat.log 2 P + 1` and satisfies the two-sided
weighted shell envelope `x_min⁻¹ * ∑ |shell j| / 2^(j+1) ≤ ∑_{V_lo} x v⁻¹ ≤ x_min⁻¹ * ∑ |shell j| / 2^j`. -/
theorem weighted_dyadic_shell_steiner_split {m x_min P : ℕ} (x : Fin m → ℕ)
    (V_lo : Finset (Fin m)) (hx_min : 1 ≤ x_min) (_hP : 2 ≤ P)
    (hV_bounds : ∀ v ∈ V_lo, x_min ≤ x v ∧ x v ≤ P * x_min) :
    let K_sh := Nat.log 2 P + 1
    let shell : ℕ → Finset (Fin m) := fun j =>
      V_lo.filter (fun v => 2 ^ j * x_min ≤ x v ∧ x v < 2 ^ (j + 1) * x_min)
    (∑ v ∈ V_lo, (1 : ℝ) / (x v : ℝ) =
      ∑ j ∈ Finset.range K_sh, ∑ v ∈ shell j, (1 : ℝ) / (x v : ℝ)) ∧
    ((1 : ℝ) / (x_min : ℝ)) *
      ∑ j ∈ Finset.range K_sh, ((shell j).card : ℝ) / (2 : ℝ) ^ (j + 1) ≤
        ∑ v ∈ V_lo, (1 : ℝ) / (x v : ℝ) ∧
    ∑ v ∈ V_lo, (1 : ℝ) / (x v : ℝ) ≤
      ((1 : ℝ) / (x_min : ℝ)) *
        ∑ j ∈ Finset.range K_sh, ((shell j).card : ℝ) / (2 : ℝ) ^ j := by
  intro K_sh shell
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx_min
  have hcov : V_lo = (Finset.range K_sh).biUnion shell := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_range, shell, Finset.mem_filter]
    constructor
    · intro hv
      have hvb := hV_bounds v hv
      set q := x v / x_min
      have hq1 : 1 ≤ q := Nat.div_pos hvb.1 hx_min
      have hq_le_P : q ≤ P := Nat.div_le_of_le_mul (by nlinarith only [hvb.2])
      set j := Nat.log 2 q
      have hj_lt : j < K_sh := Nat.lt_succ_of_le (Nat.log_mono_right hq_le_P)
      have h2j_le_q : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hq_lt_2j1 : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
      have hx_lo : 2 ^ j * x_min ≤ x v := (Nat.le_div_iff_mul_le hx_min).mp h2j_le_q
      have hx_hi : x v < 2 ^ (j + 1) * x_min := by
        have hrem : x v = q * x_min + x v % x_min := by
          rw [mul_comm]; exact (Nat.div_add_mod (x v) x_min).symm
        have hmod_lt : x v % x_min < x_min := Nat.mod_lt (x v) hx_min
        have hmul : q * x_min + x_min ≤ 2 ^ (j + 1) * x_min := by
          calc q * x_min + x_min = (q + 1) * x_min := by ring
            _ ≤ 2 ^ (j + 1) * x_min := Nat.mul_le_mul_right _ hq_lt_2j1
        omega
      exact ⟨j, hj_lt, hv, hx_lo, hx_hi⟩
    · rintro ⟨_, _, hv, _, _⟩; exact hv
  have hdisj : Set.PairwiseDisjoint (Finset.range K_sh : Set ℕ) shell := by
    intro j₁ _ j₂ _ hne
    change Disjoint (shell j₁) (shell j₂)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hb1 := (Finset.mem_filter.mp hv1).2
    have hb2 := (Finset.mem_filter.mp hv2).2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hp : 2 ^ (j₁ + 1) * x_min ≤ 2 ^ j₂ * x_min :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlt)
      omega
    · have hp : 2 ^ (j₂ + 1) * x_min ≤ 2 ^ j₁ * x_min :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlt)
      omega
  have hsum_eq : ∑ v ∈ V_lo, (1 : ℝ) / (x v : ℝ) =
      ∑ j ∈ Finset.range K_sh, ∑ v ∈ shell j, (1 : ℝ) / (x v : ℝ) := by
    conv_lhs => rw [hcov]
    exact Finset.sum_biUnion hdisj
  have hshell_lo : ∀ j : ℕ, ((shell j).card : ℝ) / ((2 : ℝ) ^ (j + 1) * (x_min : ℝ)) ≤
      ∑ v ∈ shell j, (1 : ℝ) / (x v : ℝ) := by
    intro j
    calc ((shell j).card : ℝ) / ((2 : ℝ) ^ (j + 1) * (x_min : ℝ))
        = ∑ _v ∈ shell j, (1 : ℝ) / ((2 : ℝ) ^ (j + 1) * (x_min : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ shell j, (1 : ℝ) / (x v : ℝ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hx_lt : (x v : ℝ) < (2 : ℝ) ^ (j + 1) * (x_min : ℝ) := by
              have hnat := (Finset.mem_filter.mp hv).2.2
              simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr hnat
            have hx_gt0 : (0 : ℝ) < (x v : ℝ) :=
              lt_of_lt_of_le (by positivity)
                (Nat.cast_le.mpr (hV_bounds v (Finset.mem_filter.mp hv).1).1)
            exact div_le_div_of_nonneg_left zero_le_one hx_gt0 hx_lt.le
  have hshell_hi : ∀ j : ℕ, ∑ v ∈ shell j, (1 : ℝ) / (x v : ℝ) ≤
      ((shell j).card : ℝ) / ((2 : ℝ) ^ j * (x_min : ℝ)) := by
    intro j
    calc ∑ v ∈ shell j, (1 : ℝ) / (x v : ℝ)
        ≤ ∑ _v ∈ shell j, (1 : ℝ) / ((2 : ℝ) ^ j * (x_min : ℝ)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hx_ge : (2 : ℝ) ^ j * (x_min : ℝ) ≤ (x v : ℝ) := by
            have hnat := (Finset.mem_filter.mp hv).2.1
            simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hnat
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) hx_ge
      _ = ((shell j).card : ℝ) / ((2 : ℝ) ^ j * (x_min : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  refine ⟨hsum_eq, ?_, ?_⟩
  · rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc (1 : ℝ) / (x_min : ℝ) * (((shell j).card : ℝ) / (2 : ℝ) ^ (j + 1))
        = ((shell j).card : ℝ) / ((2 : ℝ) ^ (j + 1) * (x_min : ℝ)) := by ring
      _ ≤ ∑ v ∈ shell j, (1 : ℝ) / (x v : ℝ) := hshell_lo j
  · rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ v ∈ shell j, (1 : ℝ) / (x v : ℝ)
        ≤ ((shell j).card : ℝ) / ((2 : ℝ) ^ j * (x_min : ℝ)) := hshell_hi j
      _ = (1 : ℝ) / (x_min : ℝ) * (((shell j).card : ℝ) / (2 : ℝ) ^ j) := by ring

/-! ## 2. Exact Non-Carry Binary Popcount Identity -/

private lemma binPopcount_two_mul_add_one (n : ℕ) :
    binPopcount (2 * n + 1) = 1 + binPopcount n := by
  conv_lhs => rw [binPopcount]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]

/-- Whenever `r < 2 ^ P`, the base-`2` digits of `2 ^ P * q + r` decouple cleanly with zero carries,
giving `binPopcount (2 ^ P * q + r) = binPopcount q + binPopcount r`. -/
theorem binPopcount_pow_two_mul_add :
    ∀ (P q r : ℕ), r < 2 ^ P →
      binPopcount (2 ^ P * q + r) = binPopcount q + binPopcount r := by
  intro P
  induction P with
  | zero =>
    intro q r hr
    have hr0 : r = 0 := by simpa using hr
    subst hr0; simp [binPopcount]
  | succ P ih =>
    intro q r hr
    set M := 2 ^ P
    have hpowM : 2 ^ (P + 1) = 2 * M := by dsimp [M]; rw [pow_succ']
    have hpow : 2 ^ (P + 1) * q + r = 2 * (M * q + r / 2) + r % 2 := by
      rw [hpowM, mul_assoc]; omega
    have hrM : r < 2 * M := by rw [← hpowM]; exact hr
    have hr2 : r / 2 < M := by omega
    have hr_decomp : r = 2 * (r / 2) + r % 2 := by omega
    have hpop_r : binPopcount r = r % 2 + binPopcount (r / 2) := by
      rcases Nat.mod_two_eq_zero_or_one r with hm | hm
      · conv_lhs => rw [hr_decomp, hm, add_zero, binPopcount_two_mul]
        omega
      · conv_lhs => rw [hr_decomp, hm, binPopcount_two_mul_add_one]
        omega
    rcases Nat.mod_two_eq_zero_or_one r with hm | hm
    · rw [hpow, hm, add_zero, binPopcount_two_mul, ih q (r / 2) hr2]
      omega
    · rw [hpow, hm, binPopcount_two_mul_add_one, ih q (r / 2) hr2]
      omega

/-! ## 3. Sliding-Window Polynomial Core Diversity & Perron Exponents -/

/-- Exact Perron-`485/306` polynomial core diversity & 3-way determinant exponent table
(`γ = 0.7735`, `S ≈ P^0.88675`, `m_q ≈ P^1.11325`, generic `det ≈ P^2.2265`,
collapsed `det ≈ P^0.2265`, power collapse `2.0`, core diversity `0.7635`). -/
theorem poly_core_diversity_exponents_table :
    (1 + (7735 / 10000 : ℝ)) / 2 = (88675 / 100000 : ℝ) ∧
    (2 : ℝ) - (88675 / 100000 : ℝ) = (111325 / 100000 : ℝ) ∧
    (2 : ℝ) * (111325 / 100000 : ℝ) = (22265 / 10000 : ℝ) ∧
    (22265 / 10000 : ℝ) - 2 = (2265 / 10000 : ℝ) ∧
    (7635 / 10000 : ℝ) < (7735 / 10000 : ℝ) := by
  norm_num

/-- **Sliding-Window Polynomial `{2, 3}`-Free Core Diversity Floor (`Track 56B`):**
Under `HasTwoLogMeasure (1 + ε) C_κ`, any scale-matched cycle whose valleys obey the
polynomial elevated floor `M_lo ≤ x t` with `2 * c * L_V ≤ M_lo` and
`c * C_κ * L_V * P ^ (1 + ε) ≤ M_lo` (`1 ≤ L_V ≤ |V|`) forces every `L_V`-valley window
to sustain `L_V` distinct `{2, 3}`-free cores `threeFreeNat (u v)`. -/
theorem sliding_window_poly_core_diversity_floor {ε C_κ : ℝ} (hε : 0 < ε)
    (hmeas : CollatzAnalytic.HasTwoLogMeasure (1 + ε) C_κ)
    {c m L_V M_lo : ℕ} (hc : 1 ≤ c) (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {h d u : Fin m → ℕ} {nextV : Fin m → Fin m}
    (hbij : Set.BijOn nextV (cycleValleys hp.2.2.2.1 a : Set (Fin m)) (cycleValleys hp.2.2.2.1 a : Set (Fin m)))
    (hneV : (cycleValleys hp.2.2.2.1 a).Nonempty)
    (hsum_hd : ∑ v ∈ cycleValleys hp.2.2.2.1 a, (h v + d v) = ∑ t : Fin m, a t)
    (hcoup : ∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v)
    (hM_all : ∀ t : Fin m, M_lo ≤ x t)
    (hLV1 : 1 ≤ L_V) (hLV_le : L_V ≤ (cycleValleys hp.2.2.2.1 a).card)
    (hMlo : 2 * c * L_V ≤ M_lo)
    (hM_dom : (c : ℝ) * C_κ * (L_V : ℝ) * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ (1 + ε) ≤ (M_lo : ℝ))
    (v₀ : Fin m) (hv₀ : v₀ ∈ cycleValleys hp.2.2.2.1 a) :
    ((Finset.range L_V).image (fun t => threeFreeNat (u (nextV^[t] v₀)))).card = L_V ∧
    L_V ≤ ((cycleValleys hp.2.2.2.1 a).image (fun v => threeFreeNat (u v))).card :=
  sliding_window_sixFree_core_diversity_floor hε hmeas hc x a hp hgt hbij hneV hsum_hd hcoup
    hM_all hLV1 hLV_le hMlo hM_dom v₀ hv₀

end CollatzAnalytic.WeightedDyadicSteinerAndPolyCoreDiversityBase

-- APAF Bioinformatics | WeightedDyadicSteinerAndPolyCoreDiversityBase.lean | Approved | 2026-12-15
