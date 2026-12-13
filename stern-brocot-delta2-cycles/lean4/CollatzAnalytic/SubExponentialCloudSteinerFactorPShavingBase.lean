/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ArbitrarySpreadWeightLockAndBandSplitHarmonicBase
import CollatzAnalytic.ElevatedSubcriticalBandSplitAndForcedOscillationCore

/-!
# Sub-Exponential Cloud Factor-of-`P` Steiner Shaving & Dyadic Shell Pigeonhole (`Track 54C` Part 1)

Proves that arbitrary sub-exponential excursion clouds `(x v > P * x_min)` contribute strictly
less than `1 / x_min` to total valley harmonic weight independently of `x_max`, shaving an entire
factor of `P` from the Steiner cap and forcing `Ω(|V_{≤ P}| / log P)` valley concentration in a
single dyadic shell `[2^j x_min, 2^(j+1) x_min)`:

1. **`subexp_high_cloud_valley_harmonic_lt_inv_xmin`:** For any `V_hi ⊆ {v : P * x_min < x v}`
   with `V_hi.card < P` and `1 ≤ x_min`, `∑ v ∈ V_hi, 1 / x v ≤ |V_hi| / (P * x_min) < 1 / x_min`,
   independently of `x_max`.
2. **`factor_of_p_steiner_shaving_dichotomy`:** Specialising `Track 54A`'s `B`-cancelling Steiner
   bound at `B = P` forces `x_min ≤ c * C_κ * (|V_{≤ P}| + 1) * P^(1 + ε)`, while capping total
   valley harmonic weight by `(|V_{≤ P}| + 1) / x_min`.
3. **`low_cloud_dyadic_shell_pigeonhole_concentration`:** Partitions `V_{≤ P}` into `⌊log₂ P⌋ + 1`
   dyadic shells `[2^j x_min, 2^(j+1) x_min)` and extracts a shell carrying `≥ |V_{≤ P}| / (log₂ P + 1)`
   valleys.
-/

namespace CollatzAnalytic.SubExponentialCloudSteinerFactorPShavingBase

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore
open CollatzAnalytic.ElevatedSubcriticalBandSplitAndForcedOscillationCore

/-! ## 1. High-Cloud Harmonic Tail Bound (`x v > P * x_min`, Independent of `x_max`) -/

/-- **High-Cloud Valley Harmonic Tail Bound (`Track 54C` Part 1):**
All valleys strictly above `P * x_min` contribute at most `|V_hi| / (P * x_min) < 1 / x_min`
independently of `x_max`. -/
theorem subexp_high_cloud_valley_harmonic_lt_inv_xmin {m x_min P : ℕ}
    (x : Fin m → ℕ) (V : Finset (Fin m)) (hx_min : 1 ≤ x_min) (hP : 1 ≤ P)
    (hV_lt : (V.filter (fun v => (P : ℝ) * (x_min : ℝ) < (x v : ℝ))).card < P) :
    let V_hi := V.filter (fun v => (P : ℝ) * (x_min : ℝ) < (x v : ℝ))
    ∑ v ∈ V_hi, (1 : ℝ) / (x v : ℝ) ≤ (V_hi.card : ℝ) / ((P : ℝ) * (x_min : ℝ)) ∧
    ∑ v ∈ V_hi, (1 : ℝ) / (x v : ℝ) < (1 : ℝ) / (x_min : ℝ) := by
  intro V_hi
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx_min
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hPx_pos : (0 : ℝ) < (P : ℝ) * (x_min : ℝ) := mul_pos hP_pos hx_pos
  have hsum_le : ∑ v ∈ V_hi, (1 : ℝ) / (x v : ℝ) ≤ (V_hi.card : ℝ) / ((P : ℝ) * (x_min : ℝ)) := calc
    ∑ v ∈ V_hi, (1 : ℝ) / (x v : ℝ)
        ≤ ∑ _v ∈ V_hi, (1 : ℝ) / ((P : ℝ) * (x_min : ℝ)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hv_gt : (P : ℝ) * (x_min : ℝ) < (x v : ℝ) := (Finset.mem_filter.mp hv).2
            exact div_le_div_of_nonneg_left zero_le_one hPx_pos hv_gt.le
    _ = (V_hi.card : ℝ) / ((P : ℝ) * (x_min : ℝ)) := by simp [div_eq_mul_inv]
  have hcard_lt : (V_hi.card : ℝ) < (P : ℝ) := by dsimp [V_hi]; exact_mod_cast hV_lt
  have hstrict : (V_hi.card : ℝ) / ((P : ℝ) * (x_min : ℝ)) < (1 : ℝ) / (x_min : ℝ) := by
    rw [div_lt_div_iff₀ hPx_pos hx_pos]
    calc (V_hi.card : ℝ) * (x_min : ℝ) < (P : ℝ) * (x_min : ℝ) := mul_lt_mul_of_pos_right hcard_lt hx_pos
      _ = 1 * ((P : ℝ) * (x_min : ℝ)) := by ring
  exact ⟨hsum_le, hsum_le.trans_lt hstrict⟩

/-! ## 2. Factor-of-`P` Steiner Shaving Dichotomy -/

/-- **Factor-of-`P` Steiner Shaving Dichotomy (`Track 54C` Part 1):**
Under `HasTwoLogMeasure (1 + ε) C_κ`, any primitive scale-matched `3x + c` cycle satisfies
`x_min ≤ c * C_κ * (|V_{≤ P}| + 1) * P^(1 + ε)` (shaving a full factor of `P`), while total
valley harmonic weight is bounded by `(|V_{≤ P}| + 1) / x_min`. -/
theorem factor_of_p_steiner_shaving_dichotomy {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {ε C_κ : ℝ} (_hε : 0 < ε) (hmeas : CollatzAnalytic.HasTwoLogMeasure (1 + ε) C_κ)
    (v_min : Fin m) (hv_min : v_min ∈ cycleValleys hp.2.2.2.1 a)
    (hv_min_le : ∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    let V_le_P := V.filter (fun v => (x v : ℝ) ≤ (P : ℝ) * (x v_min : ℝ))
    (x v_min : ℝ) ≤ (c : ℝ) * C_κ * ((V_le_P.card : ℝ) + 1) * (P : ℝ) ^ (1 + ε) ∧
    (x v_min : ℝ) ≤ (4 / 3 : ℝ) * (c : ℝ) * C_κ * ((V_le_P.card : ℝ) + 2) * (P : ℝ) ^ (1 + ε) ∧
    ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) ≤ ((V_le_P.card : ℝ) + 1) / (x v_min : ℝ) := by
  intro hm V P V_le_P
  have hm1 : 1 ≤ m := hm
  have hP1 : 1 ≤ P := calc
    1 ≤ m := hm1
    _ = ∑ _t : Fin m, 1 := by simp
    _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hB : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
  have hstein := elevated_b_cancelling_valley_harmonic_steiner_bound x a hp hgt hmeas hB v_min hv_min hv_min_le
  dsimp only at hstein
  have hfac : (c : ℝ) * C_κ * ((P : ℝ) * (V_le_P.card : ℝ) + (P : ℝ)) * (P : ℝ) ^ (1 + ε) =
      (P : ℝ) * ((c : ℝ) * C_κ * ((V_le_P.card : ℝ) + 1) * (P : ℝ) ^ (1 + ε)) := by ring
  rw [hfac] at hstein
  have hshave1 : (x v_min : ℝ) ≤ (c : ℝ) * C_κ * ((V_le_P.card : ℝ) + 1) * (P : ℝ) ^ (1 + ε) :=
    le_of_mul_le_mul_left hstein hP_pos
  have hshave2 : (x v_min : ℝ) ≤ (4 / 3 : ℝ) * (c : ℝ) * C_κ * ((V_le_P.card : ℝ) + 2) * (P : ℝ) ^ (1 + ε) := by
    have hc_nn : 0 ≤ (c : ℝ) := Nat.cast_nonneg _
    have hCk_nn : 0 ≤ C_κ := hmeas.2.1.le
    have hP_nn : 0 ≤ (P : ℝ) ^ (1 + ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hV_nn : 0 ≤ (V_le_P.card : ℝ) := Nat.cast_nonneg _
    have hcoef_le : (c : ℝ) * C_κ * ((V_le_P.card : ℝ) + 1) ≤ (4 / 3 : ℝ) * (c : ℝ) * C_κ * ((V_le_P.card : ℝ) + 2) := by
      have h1 : (V_le_P.card : ℝ) + 1 ≤ (4 / 3 : ℝ) * ((V_le_P.card : ℝ) + 2) := by linarith
      calc (c : ℝ) * C_κ * ((V_le_P.card : ℝ) + 1)
          ≤ (c : ℝ) * C_κ * ((4 / 3 : ℝ) * ((V_le_P.card : ℝ) + 2)) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc_nn hCk_nn)
        _ = (4 / 3 : ℝ) * (c : ℝ) * C_κ * ((V_le_P.card : ℝ) + 2) := by ring
    exact hshave1.trans (mul_le_mul_of_nonneg_right hcoef_le hP_nn)
  have hxmin_pos : (0 : ℝ) < (x v_min : ℝ) := by exact_mod_cast (by have := hgt v_min; omega : 0 < x v_min)
  let V_hi := V.filter (fun v => (P : ℝ) * (x v_min : ℝ) < (x v : ℝ))
  have hV_split : V = V_le_P ∪ V_hi := by
    ext v
    simp only [V_le_P, V_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      by_cases hle : (x v : ℝ) ≤ (P : ℝ) * (x v_min : ℝ)
      · exact Or.inl ⟨hv, hle⟩
      · exact Or.inr ⟨hv, lt_of_not_ge hle⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hdisj : Disjoint V_le_P V_hi := Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt_of_ge h1 h2
  have hsum_lo : ∑ v ∈ V_le_P, (1 : ℝ) / (x v : ℝ) ≤ (V_le_P.card : ℝ) / (x v_min : ℝ) := calc
    ∑ v ∈ V_le_P, (1 : ℝ) / (x v : ℝ) ≤ ∑ _v ∈ V_le_P, (1 : ℝ) / (x v_min : ℝ) := by
          refine Finset.sum_le_sum fun v hv => div_le_div_of_nonneg_left zero_le_one hxmin_pos ?_
          exact_mod_cast hv_min_le v (Finset.mem_filter.mp hv).1
    _ = (V_le_P.card : ℝ) / (x v_min : ℝ) := by simp [div_eq_mul_inv]
  have hVhi_lt : V_hi.card < P := by
    have hm_le_P : m ≤ P := calc
      m = ∑ _t : Fin m, 1 := by simp
      _ ≤ P := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
    have hV_nonempty : V.Nonempty := ⟨v_min, hv_min⟩
    have hv_a2 : ∃ j : Fin m, 2 ≤ a j := by
      have hv_def := hv_min
      unfold V cycleValleys at hv_def
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_def
      exact ⟨⟨(v_min.1 + m - 1) % m, Nat.mod_lt _ hm1⟩, hv_def⟩
    rcases hv_a2 with ⟨j, hj2⟩
    have hm_lt_P : m < P := by
      have hsub : ∑ _t ∈ (Finset.univ.erase j), (1 : ℕ) ≤ ∑ t ∈ (Finset.univ.erase j), a t :=
        Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
      have h1 : (Finset.univ.erase j).card = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      have h2 : P = a j + ∑ t ∈ (Finset.univ.erase j), a t :=
        (Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)).symm
      simp only [Finset.sum_const, smul_eq_mul, mul_one, h1] at hsub
      omega
    have hVhi_le_m : V_hi.card ≤ m :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans ((Finset.card_le_univ V).trans_eq (Finset.card_fin m))
    exact lt_of_le_of_lt hVhi_le_m hm_lt_P
  have hsum_hi := (subexp_high_cloud_valley_harmonic_lt_inv_xmin x V (by have := hgt v_min; omega) hP1 hVhi_lt).2
  have hharm : ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) ≤ ((V_le_P.card : ℝ) + 1) / (x v_min : ℝ) := by
    rw [hV_split, Finset.sum_union hdisj]
    have heq : ((V_le_P.card : ℝ) + 1) / (x v_min : ℝ) = (V_le_P.card : ℝ) / (x v_min : ℝ) + 1 / (x v_min : ℝ) := by ring
    linarith [hsum_lo, hsum_hi]
  exact ⟨hshave1, hshave2, hharm⟩

/-! ## 3. Low-Cloud Dyadic Shell Pigeonhole Concentration -/

/-- **Low-Cloud Dyadic-Shell Pigeonhole Concentration (`Track 54C` Part 1):**
Any non-empty set `V_lo` of valleys in `[x_min, P * x_min]` (`2 ≤ P`) concentrates at least
`|V_lo| / (Nat.log 2 P + 1)` elements inside a single dyadic shell `[2^j x_min, 2^(j+1) x_min)`. -/
theorem low_cloud_dyadic_shell_pigeonhole_concentration {m x_min P : ℕ} (x : Fin m → ℕ)
    (V_lo : Finset (Fin m)) (hx_min : 1 ≤ x_min) (_hP : 2 ≤ P)
    (hV_bounds : ∀ v ∈ V_lo, x_min ≤ x v ∧ x v ≤ P * x_min) :
    ∃ j < Nat.log 2 P + 1,
      (V_lo.card : ℝ) / ((Nat.log 2 P + 1 : ℕ) : ℝ) ≤
        ((V_lo.filter (fun v => 2 ^ j * x_min ≤ x v ∧ x v < 2 ^ (j + 1) * x_min)).card : ℝ) := by
  set K_sh := Nat.log 2 P + 1
  let shell : ℕ → Finset (Fin m) := fun j => V_lo.filter (fun v => 2 ^ j * x_min ≤ x v ∧ x v < 2 ^ (j + 1) * x_min)
  have hcov : V_lo ⊆ (Finset.range K_sh).biUnion shell := fun v hv => by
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
      have hrem : x v = q * x_min + x v % x_min := by rw [mul_comm]; exact (Nat.div_add_mod (x v) x_min).symm
      have hmod_lt : x v % x_min < x_min := Nat.mod_lt (x v) hx_min
      have hmul : q * x_min + x_min ≤ 2 ^ (j + 1) * x_min := by
        calc q * x_min + x_min = (q + 1) * x_min := by ring
          _ ≤ 2 ^ (j + 1) * x_min := Nat.mul_le_mul_right _ hq_lt_2j1
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨hv, hx_lo, hx_hi⟩⟩
  have hsum_ge : V_lo.card ≤ ∑ j ∈ Finset.range K_sh, (shell j).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  by_contra hnone
  push Not at hnone
  have hK_pos : (0 : ℝ) < (K_sh : ℝ) := by positivity
  have hsum_lt : ∑ j ∈ Finset.range K_sh, ((shell j).card : ℝ) < (V_lo.card : ℝ) := calc
    ∑ j ∈ Finset.range K_sh, ((shell j).card : ℝ)
        < ∑ _j ∈ Finset.range K_sh, (V_lo.card : ℝ) / (K_sh : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun j hj => hnone j (Finset.mem_range.mp hj)
    _ = (V_lo.card : ℝ) := by simp [div_eq_mul_inv]; field_simp [hK_pos.ne']
  have hsum_geR : (V_lo.card : ℝ) ≤ ∑ j ∈ Finset.range K_sh, ((shell j).card : ℝ) := by exact_mod_cast hsum_ge
  linarith

end CollatzAnalytic.SubExponentialCloudSteinerFactorPShavingBase

-- APAF Bioinformatics | SubExponentialCloudSteinerFactorPShavingBase.lean | Approved | 2026-12-14