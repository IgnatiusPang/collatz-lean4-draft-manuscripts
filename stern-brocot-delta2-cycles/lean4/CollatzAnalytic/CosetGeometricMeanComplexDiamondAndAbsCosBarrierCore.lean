/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DyadicValuationZeroCarryTowerAndCosetProductBase
import CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase

/-!
# Coset Geometric-Mean Complex Diamond & Unsigned |cos| Cauchy-Schwarz Barrier (`#591`)

Principal Declaration `#591` (`coset_cyclotomic_complex_diamond_and_abs_cos_barrier_core`):
1. **`2^m`-Coset Cyclotomic Contraction & Geometric-Mean Supermartingales:** Raises the exact `2^m`-coset
   cyclotomic bound to `(1/2) ^ (1 - (1/2) ^ (m - v))` and couples it into `k`-independent tilted
   and ballot-corridor supermartingales.
2. **Sharp Positive-Definite Cosine Minorant `c₀ ≤ 1/2` Barrier (`DE-0216`):** Proves every
   nonnegative-coefficient trigonometric minorant `c₀ + ∑_{n=1}^N c_n cos(2*n*x) ≤ |cos x|` satisfies
   `c₀ ≤ 1/2` (attained by `1/2 + 1/2 cos(2x) = cos^2 x`, with `c₀ = 1/2 → c_{2m} = 0` and
   `N ≤ 2 → c₁ = 1/2`).
3. **Unsigned `|cos|` Cauchy-Schwarz Exponential Blow-Up Floor (`DE-0216`):** Proves
   `2^k * (1 - q₁ / 2)^(2*P) ≤ ∑_{r < 2^k} g_r^2` unconditionally across all `k, P, q₀, q₁, q₂, α`.
4. **Bundled `#591` Core:** Combines Module 1 (`v_2(a) <-> q_H` trichotomy, `Z_4 ⊂ Z_V` collapse of
   `Z_half`, `4^t` backward zero-carry tower, `2^m`-coset cyclotomic product), Module 2 (`wordC`
   fixed-popcount injectivity, Cramér-tilted `L`-bit Parseval diagonal identity, Cramér quadratic
   weight law, `4`-bit channel spectra, `2`-step complex diamond consolidation and supermartingales),
   and the `#591` coset/barrier theorems.
-/

namespace CollatzAnalytic.CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.VerticalRecurrenceAndBaseThreeZeroBlockBase
open CollatzAnalytic.NearHalfParityAndExactFourPowZeroBlockBase
open CollatzAnalytic.CarryDigitTransducerAndEndpointZVBase
open CollatzAnalytic.TwinGeometricMeanAndJensenDiagonalBarrierCore
open CollatzAnalytic.DyadicValuationZeroCarryTowerAndCosetProductBase
open CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase

/-! ## 1. 2^m-Coset Geometric-Mean Contraction & Supermartingales -/

/-- **Exact `2^m`-Coset Geometric-Mean Contraction Factor:**
For `m ≤ k`, `v < m`, and odd `u`, the `2^m`-th root of the coset `|cos|` product is bounded by
`(1 / 2) ^ (1 - (1 / 2) ^ (m - v))`. -/
theorem dyadic_coset_geom_mean_contraction_le {k m v u r : ℕ}
    (hm_le : m ≤ k) (hv_lt : v < m) (hu_odd : u % 2 = 1) :
    (∏ t ∈ Finset.range (2 ^ m),
        |Real.cos (Real.pi * (((r + t * 2 ^ (k - m)) * (2 ^ v * u) : ℕ) : ℝ) / (2 ^ k : ℝ))|) ^
        ((1 : ℝ) / (2 ^ m : ℝ)) ≤
      (1 / 2 : ℝ) ^ (1 - (1 / 2 : ℝ) ^ (m - v)) := by
  have hprod := (dyadic_coset_abs_cos_prod_eq_and_le hm_le hv_lt hu_odd (r := r)).2
  have hnn : 0 ≤ ∏ t ∈ Finset.range (2 ^ m),
      |Real.cos (Real.pi * (((r + t * 2 ^ (k - m)) * (2 ^ v * u) : ℕ) : ℝ) / (2 ^ k : ℝ))| :=
    Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hpow := Real.rpow_le_rpow hnn hprod (by positivity : 0 ≤ (1 : ℝ) / (2 ^ m : ℝ))
  refine hpow.trans_eq ?_
  have hbase_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [← Real.rpow_natCast (1 / 2 : ℝ) (2 ^ m - 2 ^ v), ← Real.rpow_mul hbase_nn]
  congr 1
  have h2v_le : 2 ^ v ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hv_lt.le
  have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
  have hsub : ((2 ^ m - 2 ^ v : ℕ) : ℝ) = (2 ^ m : ℝ) - (2 ^ v : ℝ) := by
    rw [Nat.cast_sub h2v_le]; push_cast; rfl
  have hmv : ((2 ^ v : ℝ) / (2 ^ m : ℝ)) = (1 / 2 : ℝ) ^ (m - v) := by
    have hm_eq : m = v + (m - v) := by omega
    conv_lhs => rw [hm_eq, pow_add]
    have h2v_ne : (2 ^ v : ℝ) ≠ 0 := by positivity
    rw [div_mul_eq_div_div, div_self h2v_ne, div_pow, one_pow]
  rw [hsub, mul_one_div, sub_div, div_self h2m_ne, hmv]

/-- **Coupled `2^m`-Coset Geometric-Mean Tilted & Corridor Supermartingales:**
Propagates `C s j ≤ G s j` (tilted) and `C s j ≤ pEsc s j + G s j` (ballot corridor) with the exact
`2^m`-coset contraction rate `cG s j`. -/
theorem coset_geom_mean_tilted_and_corridor_supermartingale_le (P : ℕ)
    (q₀ q₁ q₂ c_coset cG C pEsc G : ℕ → ℤ → ℝ)
    (hq : ∀ s j, s < P → 0 ≤ q₀ s j ∧ 0 ≤ q₁ s j ∧ 0 ≤ q₂ s j)
    (hc : ∀ s j, s < P → 0 ≤ c_coset s j ∧ c_coset s j ≤ cG s j ∧ cG s j ≤ 1)
    (hC_nn : ∀ s j, s ≤ P → 0 ≤ C s j)
    (hC_base_t : ∀ j, C P j ≤ G P j)
    (hC_base_c : ∀ j, C P j ≤ pEsc P j + G P j)
    (hC_step : ∀ s j, s < P →
      C s j ≤ q₀ s j * C (s + 1) j + q₁ s j * c_coset s j * C (s + 1) (j + 1) +
        q₂ s j * C (s + 1) (j + 2))
    (hpEsc_nn : ∀ s j, s ≤ P → 0 ≤ pEsc s j)
    (hpEsc_step : ∀ s j, s < P →
      q₀ s j * pEsc (s + 1) j + q₁ s j * pEsc (s + 1) (j + 1) + q₂ s j * pEsc (s + 1) (j + 2) ≤ pEsc s j)
    (hG_step : ∀ s j, s < P →
      q₀ s j * G (s + 1) j + q₁ s j * cG s j * G (s + 1) (j + 1) +
        q₂ s j * G (s + 1) (j + 2) ≤ G s j) :
    (∀ s ≤ P, ∀ j : ℤ, C s j ≤ G s j) ∧ (∀ s ≤ P, ∀ j : ℤ, C s j ≤ pEsc s j + G s j) :=
  ⟨coupled_twin_cross_tilted_supermartingale_le P q₀ q₁ q₂ c_coset cG C G hq
      (fun s j hs => ⟨(hc s j hs).1, (hc s j hs).2.1⟩) hC_nn hC_base_t hC_step hG_step,
   coupled_twin_cross_corridor_supermartingale_le P q₀ q₁ q₂ c_coset cG C pEsc G hq hc hC_nn
      hC_base_c hC_step hpEsc_nn hpEsc_step hG_step⟩

/-! ## 2. Positive-Definite Cosine Minorant c_0 ≤ 1/2 & Unsigned |cos| Cauchy-Schwarz Barrier (DE-0216) -/

/-- **Positive-Definite Cosine Minorant `c₀ ≤ 1 / 2` Barrier (`DE-0216`):**
Every nonnegative-coefficient cosine polynomial `c₀ + ∑_{n=1}^N c n * cos(2*n*x) ≤ |cos x|`
satisfies `c₀ ≤ 1 / 2`; `1/2 + 1/2 * cos(2x) = cos^2 x ≤ |cos x|` attains `c₀ = 1/2`; and any
attaining minorant forces `c (2 * m) = 0` (`1 ≤ m, 2*m ≤ N`) and `c 1 = 1 / 2` when `N ≤ 2`. -/
theorem nonneg_cosine_minorant_const_le_half (N : ℕ) (c₀ : ℝ) (c : ℕ → ℝ)
    (hc_nn : ∀ n ∈ Finset.Icc 1 N, 0 ≤ c n)
    (hmin : ∀ x : ℝ, c₀ + ∑ n ∈ Finset.Icc 1 N, c n * Real.cos (2 * (n : ℝ) * x) ≤ |Real.cos x|) :
    c₀ ≤ 1 / 2 ∧
    (∀ x : ℝ, (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * x) ≤ |Real.cos x|) ∧
    (c₀ = 1 / 2 →
      (∀ m : ℕ, 1 ≤ m → 2 * m ≤ N → c (2 * m) = 0) ∧ (N ≤ 2 → 1 ≤ N ∧ c 1 = 1 / 2)) := by
  have hx0 : c₀ + ∑ n ∈ Finset.Icc 1 N, c n ≤ 1 := by
    have h0 := hmin 0
    simpa [Real.cos_zero] using h0
  have hxpi2 : c₀ + ∑ n ∈ Finset.Icc 1 N, c n * (-1 : ℝ) ^ n ≤ 0 := by
    have hpi2 := hmin (Real.pi / 2)
    have hcos_n : ∀ n : ℕ, Real.cos (2 * (n : ℝ) * (Real.pi / 2)) = (-1 : ℝ) ^ n := fun n => by
      rw [show 2 * (n : ℝ) * (Real.pi / 2) = (n : ℝ) * Real.pi by ring, Real.cos_nat_mul_pi]
    simp_rw [hcos_n, Real.cos_pi_div_two, abs_zero] at hpi2
    exact hpi2
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, c n * (1 + (-1 : ℝ) ^ n) := by
    refine Finset.sum_nonneg fun n hn => mul_nonneg (hc_nn n hn) ?_
    have hge : -1 ≤ (-1 : ℝ) ^ n := neg_le_of_abs_le (by simp)
    linarith
  have hcomb : 2 * c₀ + ∑ n ∈ Finset.Icc 1 N, c n * (1 + (-1 : ℝ) ^ n) ≤ 1 := by
    have hsum_eq : ∑ n ∈ Finset.Icc 1 N, c n + ∑ n ∈ Finset.Icc 1 N, c n * (-1 : ℝ) ^ n =
        ∑ n ∈ Finset.Icc 1 N, c n * (1 + (-1 : ℝ) ^ n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    linarith
  have hc0_le : c₀ ≤ 1 / 2 := by linarith
  have hatt : ∀ x : ℝ, (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * x) ≤ |Real.cos x| := by
    intro x
    have hcos2 : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
    have hsq_eq : (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * x) = |Real.cos x| ^ 2 := by
      rw [hcos2, sq_abs]
      ring
    rw [hsq_eq, sq]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one x)
  refine ⟨hc0_le, hatt, fun hc0_eq => ?_⟩
  have hsum_zero : ∑ n ∈ Finset.Icc 1 N, c n * (1 + (-1 : ℝ) ^ n) = 0 := by linarith
  have hterm_zero : ∀ n ∈ Finset.Icc 1 N, c n * (1 + (-1 : ℝ) ^ n) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun n hn => by
      have hge : -1 ≤ (-1 : ℝ) ^ n := neg_le_of_abs_le (by simp)
      exact mul_nonneg (hc_nn n hn) (by linarith)).mp hsum_zero
  have heven_zero : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ N → c (2 * m) = 0 := by
    intro m hm1 hm2
    have hmem : 2 * m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hm2⟩
    have hz := hterm_zero (2 * m) hmem
    have hp : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow (even_two_mul m)
    rw [hp] at hz
    linarith
  refine ⟨heven_zero, fun hN2 => ?_⟩
  have hN1 : 1 ≤ N := by
    by_contra hN0
    have hN0' : N = 0 := by omega
    subst hN0'
    simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, add_zero] at hxpi2
    linarith
  refine ⟨hN1, ?_⟩
  rcases (by omega : N = 1 ∨ N = 2) with rfl | rfl
  · simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, mul_neg_one] at hx0 hxpi2
    linarith
  · have hc2 : c 2 = 0 := heven_zero 1 le_rfl le_rfl
    have hset : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hset, Finset.sum_pair (by decide)] at hx0 hxpi2
    simp only [pow_one, pow_two, mul_neg_one] at hx0 hxpi2
    rw [hc2, add_zero] at hx0
    rw [hc2, zero_mul, add_zero] at hxpi2
    linarith

/-- **Unsigned `|cos|` Cauchy-Schwarz Exponential Blow-Up Floor (`DE-0216`):**
Every `1`-step unsigned `|cos|` supermartingale sum `g_r` satisfies
`2^k * (1 - q₁ / 2) ^ (2 * P) ≤ ∑ r ∈ range (2 ^ k), (g_r)^2`. -/
theorem abs_cos_l2_energy_cauchy_schwarz_lower_bound (k P : ℕ) (q₀ q₁ q₂ : ℝ)
    (hq0 : 0 ≤ q₀) (hq1 : 0 ≤ q₁) (hq2 : 0 ≤ q₂) (hsum : q₀ + q₁ + q₂ = 1)
    (α : (Fin P → Fin 3) → Fin P → ℤ) :
    let g : ℕ → ℝ := fun r =>
      ∑ π : Fin P → Fin 3,
        (∏ s : Fin P, (if π s = 0 then q₀ else if π s = 1 then q₁ else q₂)) *
          ∏ s ∈ Finset.univ.filter (fun s : Fin P => π s = 1),
            |Real.cos (Real.pi * ((r : ℝ) * (α π s : ℝ)) / (2 ^ k : ℝ))|
    (2 ^ k : ℝ) * (1 - q₁ / 2) ^ (2 * P) ≤ ∑ r ∈ Finset.range (2 ^ k), (g r) ^ 2 := by
  dsimp only
  set g : ℕ → ℝ := fun r =>
    ∑ π : Fin P → Fin 3,
      (∏ s : Fin P, (if π s = 0 then q₀ else if π s = 1 then q₁ else q₂)) *
        ∏ s ∈ Finset.univ.filter (fun s : Fin P => π s = 1),
          |Real.cos (Real.pi * ((r : ℝ) * (α π s : ℝ)) / (2 ^ k : ℝ))|
  have hcos_sq_le_abs : ∀ θ : ℝ, Real.cos θ ^ 2 ≤ |Real.cos θ| := fun θ => by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)
  have hjensen := jensen_parseval_diagonal_lower_bound k P q₀ q₁ q₂ hq0 hq1 hq2 hsum α
  have hsum_le_g :
      (∑ r ∈ Finset.range (2 ^ k), ∑ π : Fin P → Fin 3,
        (∏ s : Fin P, (if π s = 0 then q₀ else if π s = 1 then q₁ else q₂)) *
          ∏ s ∈ Finset.univ.filter (fun s : Fin P => π s = 1),
            Real.cos (Real.pi * ((r : ℝ) * (α π s : ℝ)) / (2 ^ k : ℝ)) ^ 2) ≤
      ∑ r ∈ Finset.range (2 ^ k), g r := by
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun π _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun s _ => by split_ifs <;> assumption)
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun s _ => hcos_sq_le_abs _
  have hlin_lb : (2 ^ k : ℝ) * (1 - q₁ / 2) ^ P ≤ ∑ r ∈ Finset.range (2 ^ k), g r :=
    hjensen.trans hsum_le_g
  have h1q_nn : 0 ≤ 1 - q₁ / 2 := by linarith
  have hlin_nn : 0 ≤ (2 ^ k : ℝ) * (1 - q₁ / 2) ^ P := by positivity
  have hsq_lb : ((2 ^ k : ℝ) * (1 - q₁ / 2) ^ P) ^ 2 ≤ (∑ r ∈ Finset.range (2 ^ k), g r) ^ 2 :=
    pow_le_pow_left₀ hlin_nn hlin_lb 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ k)) (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  push_cast at hcs
  have hcomb : ((2 ^ k : ℝ) * (1 - q₁ / 2) ^ P) ^ 2 ≤ (2 ^ k : ℝ) * ∑ r ∈ Finset.range (2 ^ k), g r ^ 2 :=
    hsq_lb.trans hcs
  have hlhs_eq : ((2 ^ k : ℝ) * (1 - q₁ / 2) ^ P) ^ 2 =
      (2 ^ k : ℝ) * ((2 ^ k : ℝ) * (1 - q₁ / 2) ^ (2 * P)) := by
    rw [mul_pow, ← pow_mul (1 - q₁ / 2) P 2, mul_comm P 2, ← pow_mul 2 k 2]
    ring
  rw [hlhs_eq] at hcomb
  exact le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < 2 ^ k)

/-! ## 3. Bundled Principal Declaration `#591` -/

/-- **Wall 1 Core `#591` Principal Declaration:**
Bundles (1) the `v_2(a) <-> q_H` mod-`4` trichotomy, `Z_4 ⊂ Z_V` collapse of `Z_half`, backward
`4^t` zero-carry tower, exact `2^m`-coset cyclotomic product + contraction, and `2^m`-coset
geometric-mean supermartingales; (2) fixed-popcount `wordC mod 2^L` injectivity and the exact
`L`-bit Cramér-tilted Parseval diagonal identity; (3) Cramér quadratic weight identity, `4`-bit
channel spectra, and `2`-step complex diamond consolidation + modulus supermartingales; and
(4) the sharp positive-definite cosine minorant `c₀ ≤ 1/2` and unsigned `|cos|` Cauchy-Schwarz
exponential blow-up barrier (`DE-0216`). -/
theorem coset_cyclotomic_complex_diamond_and_abs_cos_barrier_core :
    ((∀ inv2B s j : ℕ,
        (gridSwapInvA inv2B (s + 1) j % 2 = 1 ↔
          (gridSwapQuotH inv2B s j = 1 ∨ gridSwapQuotH inv2B s j = 3)) ∧
        (gridSwapInvA inv2B (s + 1) j % 4 = 2 ↔ gridSwapQuotH inv2B s j = 2) ∧
        (gridSwapInvA inv2B (s + 1) j % 4 = 0 ↔ gridSwapQuotH inv2B s j = 0) ∧
        (gridSwapQuotH inv2B s j = 0 → gridSwapInvA inv2B (s + 1) j = 4 * gridSwapInvA inv2B s j)) ∧
      (∀ inv2B s j : ℕ,
        ((gridSwapInvA inv2B (s + 1) j % 4 = 0 ∧
            gridSwapInvA inv2B (s + 1) (j + 1) % 4 = 0 ∧
            gridSwapInvA inv2B (s + 1) (j + 2) % 4 = 0) ↔
          (gridSwapQuotH inv2B s j = 0 ∧
            gridSwapDigitV inv2B s j = 0 ∧
            gridSwapDigitV inv2B s (j + 1) = 0)) ∧
        ((gridSwapInvA inv2B (s + 1) j % 4 = 0 ∧
            gridSwapInvA inv2B (s + 1) (j + 1) % 4 = 0 ∧
            gridSwapInvA inv2B (s + 1) (j + 2) % 4 = 0) →
          gridSwapDigitV inv2B (s + 1) j = 0 ∧ gridSwapDigitV inv2B (s + 1) (j + 1) = 0)) ∧
      (∀ inv2B s j t : ℕ, t ≤ s →
        (4 ^ t ∣ gridSwapInvA inv2B s j ↔
          ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ t → gridSwapQuotH inv2B (s - ℓ) j = 0) ∧
        ((∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ t → gridSwapQuotH inv2B (s - ℓ) j = 0) →
          gridSwapInvA inv2B s j = 4 ^ t * gridSwapInvA inv2B (s - t) j)) ∧
      (∀ {k m v u r : ℕ}, m ≤ k → v < m → u % 2 = 1 →
        (∏ t ∈ Finset.range (2 ^ m),
            |Real.cos (Real.pi * (((r + t * 2 ^ (k - m)) * (2 ^ v * u) : ℕ) : ℝ) / (2 ^ k : ℝ))|) =
          (|Real.sin (Real.pi * ((2 ^ (m - v) * r * (2 ^ v * u) : ℕ) : ℝ) / (2 ^ k : ℝ))| /
            (2 ^ (2 ^ (m - v) - 1) : ℝ)) ^ (2 ^ v) ∧
        (∏ t ∈ Finset.range (2 ^ m),
            |Real.cos (Real.pi * (((r + t * 2 ^ (k - m)) * (2 ^ v * u) : ℕ) : ℝ) / (2 ^ k : ℝ))|) ^
            ((1 : ℝ) / (2 ^ m : ℝ)) ≤
          (1 / 2 : ℝ) ^ (1 - (1 / 2 : ℝ) ^ (m - v)))) ∧
    ((∀ (L : ℕ) (w₁ w₂ : ℕ → Bool),
        onesTotal L w₁ = onesTotal L w₂ →
        wordC L w₁ % 2 ^ L = wordC L w₂ % 2 ^ L →
        ∀ i < L, w₁ i = w₂ i) ∧
      (∀ {L k β : ℕ}, L ≤ k → β % 2 = 1 → ∀ p : ℝ,
        (2 * p - 1) *
          (∑ d ∈ Finset.range (L + 1),
            (p ^ d * (1 - p) ^ (L - d) /
              (((Finset.univ.filter (fun w : Fin L → Bool =>
                (Finset.univ.filter (fun i => w i = true)).card = d)).card) : ℝ)) *
              ((1 / (2 ^ k : ℝ)) *
                ∑ r ∈ Finset.range (2 ^ k),
                  ‖∑ w ∈ Finset.univ.filter (fun w : Fin L → Bool =>
                      (Finset.univ.filter (fun i => w i = true)).card = d),
                    Complex.exp (2 * Real.pi * Complex.I *
                      ((r * β * wordC L (fun i => if h : i < L then w ⟨i, h⟩ else false) : ℕ) : ℂ) /
                      (2 ^ k : ℂ))‖ ^ 2)) =
          p ^ (L + 1) - (1 - p) ^ (L + 1)) ∧
      (∀ p : ℝ, ((1 - p) ^ 2) * (p ^ 2) = (2 * p * (1 - p)) ^ 2 / 4) ∧
      (∀ b0 b1 b2 b3 : Bool,
        let d : ℕ := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)
        let c : ℕ := wordC 4 (fun i => if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3)
        (d = 0 → c = 0) ∧
        (d = 1 → c ∈ ({1, 2, 4, 8} : Finset ℕ)) ∧
        (d = 2 → c ∈ ({5, 7, 10, 11, 14, 20} : Finset ℕ)) ∧
        (d = 3 → c ∈ ({19, 23, 29, 38} : Finset ℕ)) ∧
        (d = 4 → c = 65)) ∧
      (∀ (T : ℕ) (Φ₂ : ℕ → ℤ → ℕ → ℂ) (p₂ : ℕ → ℤ → ℕ → ℝ) (F : ℕ → ℤ → ℂ) (pEsc G : ℕ → ℤ → ℝ),
        (∀ s j d, s + 2 ≤ 2 * T → d < 5 → ‖Φ₂ s j d‖ ≤ p₂ s j d) →
        (∀ s j, s ≤ 2 * T → 0 ≤ pEsc s j) →
        (∀ s j, s ≤ 2 * T → 0 ≤ G s j) →
        (∀ j : ℤ, ‖F (2 * T) j‖ ≤ pEsc (2 * T) j + G (2 * T) j) →
        (∀ s : ℕ, s + 2 ≤ 2 * T → ∀ j : ℤ,
          F s j = ∑ d ∈ Finset.range 5, Φ₂ s j d * F (s + 2) (j + d)) →
        (∀ s : ℕ, s + 2 ≤ 2 * T → ∀ j : ℤ,
          ∑ d ∈ Finset.range 5, p₂ s j d * pEsc (s + 2) (j + d) ≤ pEsc s j) →
        (∀ s : ℕ, s + 2 ≤ 2 * T → ∀ j : ℤ,
          ∑ d ∈ Finset.range 5, ‖Φ₂ s j d‖ * G (s + 2) (j + d) ≤ G s j) →
        ∀ t ≤ T, ∀ j : ℤ, ‖F (2 * T - 2 * t) j‖ ≤ pEsc (2 * T - 2 * t) j + G (2 * T - 2 * t) j)) ∧
    ((∀ (N : ℕ) (c₀ : ℝ) (c : ℕ → ℝ),
        (∀ n ∈ Finset.Icc 1 N, 0 ≤ c n) →
        (∀ x : ℝ, c₀ + ∑ n ∈ Finset.Icc 1 N, c n * Real.cos (2 * (n : ℝ) * x) ≤ |Real.cos x|) →
        c₀ ≤ 1 / 2 ∧
        (∀ x : ℝ, (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * x) ≤ |Real.cos x|) ∧
        (c₀ = 1 / 2 →
          (∀ m : ℕ, 1 ≤ m → 2 * m ≤ N → c (2 * m) = 0) ∧ (N ≤ 2 → 1 ≤ N ∧ c 1 = 1 / 2))) ∧
      (∀ (k P : ℕ) (q₀ q₁ q₂ : ℝ),
        0 ≤ q₀ → 0 ≤ q₁ → 0 ≤ q₂ → q₀ + q₁ + q₂ = 1 →
        ∀ (α : (Fin P → Fin 3) → Fin P → ℤ),
        (2 ^ k : ℝ) * (1 - q₁ / 2) ^ (2 * P) ≤
          ∑ r ∈ Finset.range (2 ^ k),
            (∑ π : Fin P → Fin 3,
              (∏ s : Fin P, (if π s = 0 then q₀ else if π s = 1 then q₁ else q₂)) *
                ∏ s ∈ Finset.univ.filter (fun s : Fin P => π s = 1),
                  |Real.cos (Real.pi * ((r : ℝ) * (α π s : ℝ)) / (2 ^ k : ℝ))|) ^ 2)) :=
  ⟨⟨gridSwapInvA_mod4_quotH_trichotomy,
    zhalf_mod4_triple_iff_zero_carry_and_zv_pair,
    four_pow_dvd_gridSwapInvA_iff_backward_zero_carries,
    fun hm hv hu => ⟨(dyadic_coset_abs_cos_prod_eq_and_le hm hv hu).1,
      dyadic_coset_geom_mean_contraction_le hm hv hu⟩⟩,
   ⟨wordC_mod_two_pow_injective_of_onesTotal_eq,
    fun hLk hβ p => cramer_tilted_block_parseval_diagonal_eq hLk hβ p,
    cramer_quadratic_weight_identity,
    four_bit_channel_spectra_exact,
    two_step_complex_diamond_corridor_supermartingale_le⟩,
   ⟨nonneg_cosine_minorant_const_le_half,
    abs_cos_l2_energy_cauchy_schwarz_lower_bound⟩⟩

end

end CollatzAnalytic.CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore

-- APAF Bioinformatics | CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore.lean | Approved | 2026-12-19
