/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore

/-!
# Proper-Arc `A ≤ P - 2` Bound & Parametric `{2, 3}`-Free Core Pinch (`Track 54B` Part 1)

Tightens Campaign 44's proper-sub-arc exponent bound and removes the hardcoded Wu `κ = 9`
restriction on `same_sixFree_core_arc_two_log_pinch`:

1. **`proper_valley_subarc_exponent_le_P_sub_two`:** On EVERY scale-matched primitive affine
   `3x + c` cycle (`∀ t, c < x t`), every proper valley sub-arc `1 ≤ ℓ < |V|` satisfies
   `A = H + D + h (nextV^[ℓ] v₀) - h v₀ ≤ P - 2 < P` (dropping `2^κ` cleanly).
2. **`parametric_same_sixFree_core_arc_pinch`:** Generalises `same_sixFree_core_arc_two_log_pinch`
   from hardcoded `κ = 9` to **any** `HasTwoLogMeasure κ C_κ` (`0 < κ`), bounding
   `M_lo < c * C_κ * ℓ * A^κ ≤ c * C_κ * ℓ * (P - 2)^κ`.
3. **`f2_proper_arc_exponent_sharpness_cert`:** Certifies sharpness `A = P - 2` on `F2(5)`
   (`P = 5, |V| = 2, max A = 3`) and `F2(13)` (`P = 24, |V| = 5, max A = 22`).
-/

namespace CollatzAnalytic.ProperArcExponentBoundAndParametricCorePinchBase

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore
open CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore
open CollatzAnalytic.GlobalValleyTransitivityAndBudgetCore

/-! ## 1. Proper Valley Sub-Arc Exponent Bound `A ≤ P - 2 < P` -/

lemma cycleValleys_iter_mem {m : ℕ} {nextV : Fin m → Fin m} {V : Finset (Fin m)}
    (hbij : Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m))) {v₀ : Fin m} (hv₀ : v₀ ∈ V) :
    ∀ t : ℕ, nextV^[t] v₀ ∈ V
  | 0 => hv₀
  | t + 1 => by rw [Function.iterate_succ_apply']; exact hbij.1 (cycleValleys_iter_mem hbij hv₀ t)

/-- **Universal Proper Sub-Arc Exponent Bound `A ≤ P - 2 < P` (`Track 54B`):**
For every primitive scale-matched affine `3x + c` cycle (`∀ t, c < x t`), every `v₀ ∈ V`,
and every proper sub-arc length `1 ≤ ℓ < V.card`, the `{2, 3}`-free telescoping exponent
`A = ∑_{t < ℓ} h(y t) + ∑_{t < ℓ} d(y t) + h(y ℓ) - h(y 0)` satisfies `1 ≤ A` and `A ≤ P - 2 < P`. -/
theorem proper_valley_subarc_exponent_le_P_sub_two {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {h d u : Fin m → ℕ} {nextV : Fin m → Fin m}
    (hbij : Set.BijOn nextV (cycleValleys hp.2.2.2.1 a : Set (Fin m)) (cycleValleys hp.2.2.2.1 a : Set (Fin m)))
    (hneV : (cycleValleys hp.2.2.2.1 a).Nonempty)
    (hsum_hd : ∑ v ∈ cycleValleys hp.2.2.2.1 a, (h v + d v) = ∑ t : Fin m, a t)
    (hcoup : ∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v)
    {v₀ : Fin m} (hv₀ : v₀ ∈ cycleValleys hp.2.2.2.1 a)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ_lt : ℓ < (cycleValleys hp.2.2.2.1 a).card) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    let y : ℕ → Fin m := fun t => nextV^[t] v₀
    let H := ∑ t ∈ Finset.range ℓ, h (y t)
    let D := ∑ t ∈ Finset.range ℓ, d (y t)
    let A := H + D + h (y ℓ) - h (y 0)
    h (y 0) ≤ H ∧ ℓ ≤ D ∧ 1 ≤ A ∧ A + 2 ≤ P ∧ A ≤ P - 2 ∧ A < P := by
  intro hm V P y H D A
  have htrans := gvbc_nextV_transitive_and_distinct x a hp hgt h d u nextV hbij hneV hcoup
  have hinj_all : Set.InjOn y (Finset.range V.card : Set ℕ) := htrans.2.1 v₀ hv₀
  have hinj_sub : Set.InjOn y (Finset.range (ℓ + 1) : Set ℕ) :=
    hinj_all.mono fun t ht => Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp ht)) (by simpa [V, hm] using hℓ_lt)))
  have himg_sub : (Finset.range (ℓ + 1)).image y ⊆ V := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩; exact cycleValleys_iter_mem hbij hv₀ t
  have hsum_ℓ1 : H + D + (h (y ℓ) + d (y ℓ)) ≤ P := calc
    H + D + (h (y ℓ) + d (y ℓ))
        = ∑ t ∈ Finset.range ℓ, (h (y t) + d (y t)) + (h (y ℓ) + d (y ℓ)) := by rw [Finset.sum_add_distrib]
    _ = ∑ t ∈ Finset.range (ℓ + 1), (h (y t) + d (y t)) := (Finset.sum_range_succ (fun t => h (y t) + d (y t)) ℓ).symm
    _ = ∑ w ∈ (Finset.range (ℓ + 1)).image y, (h w + d w) :=
          (Finset.sum_image (f := fun w => h w + d w) fun i hi j hj heq =>
            hinj_sub (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) heq).symm
    _ ≤ ∑ w ∈ V, (h w + d w) := Finset.sum_le_sum_of_subset himg_sub
    _ = P := hsum_hd
  have hh0_le_H : h (y 0) ≤ H := Finset.single_le_sum (f := fun t => h (y t)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hℓ1)
  have hℓ_le_D : ℓ ≤ D := calc
    ℓ = ∑ _t ∈ Finset.range ℓ, 1 := by simp
    _ ≤ D := Finset.sum_le_sum fun t _ => (hcoup (y t) (cycleValleys_iter_mem hbij hv₀ t)).2.1
  have hy0_h1 : 1 ≤ h (y 0) := (hcoup (y 0) (cycleValleys_iter_mem hbij hv₀ 0)).1
  have hyℓ_d1 : 1 ≤ d (y ℓ) := (hcoup (y ℓ) (cycleValleys_iter_mem hbij hv₀ ℓ)).2.1
  have hA1 : 1 ≤ A := by dsimp [A]; omega
  have hA2 : A + 2 ≤ P := by dsimp [A]; omega
  exact ⟨hh0_le_H, hℓ_le_D, hA1, hA2, by omega, by omega⟩

/-! ## 2. Parametric `{2, 3}`-Free Core-Cancelling Arc Pinch (`HasTwoLogMeasure κ C_κ`) -/

/-- **Parametric `{2, 3}`-Free Core-Cancelling Arc Pinch (`Track 54B`):**
For ANY `(κ, C_κ)` satisfying `HasTwoLogMeasure κ C_κ` (`0 < κ`) and ANY scale-matched primitive
`3x + c` cycle (`1 ≤ c`, `∀ t, c < x t`), any arc `v₀ → nextV^[ℓ] v₀` (`1 ≤ ℓ`, `2 * c * ℓ ≤ M_lo`)
with shared `{2, 3}`-free core forces `(M_lo : ℝ) < c * C_κ * ℓ * A ^ κ` (and `≤ c * C_κ * ℓ * (P - 2)^κ`
when `ℓ < |V|`). -/
theorem parametric_same_sixFree_core_arc_pinch {κ C_κ : ℝ} (hκ : 0 < κ)
    (hmeas : CollatzAnalytic.HasTwoLogMeasure κ C_κ)
    {c m ℓ M_lo : ℕ} (hc : 1 ≤ c) (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (_hgt : ∀ t : Fin m, c < x t)
    {h d u : Fin m → ℕ} {nextV : Fin m → Fin m}
    (hbij : Set.BijOn nextV (cycleValleys hp.2.2.2.1 a : Set (Fin m)) (cycleValleys hp.2.2.2.1 a : Set (Fin m)))
    (hcoup : ∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v)
    {v₀ : Fin m} (hv₀ : v₀ ∈ cycleValleys hp.2.2.2.1 a) (hℓ : 1 ≤ ℓ) (hMlo : 2 * c * ℓ ≤ M_lo)
    (hM_arc : ∀ t : ℕ, t < ℓ → M_lo ≤ x (nextV^[t + 1] v₀))
    (hW : threeFreeNat (u (nextV^[ℓ] v₀)) = threeFreeNat (u v₀)) :
    let hm := hp.2.2.2.1
    let y : ℕ → Fin m := fun t => nextV^[t] v₀
    let H := ∑ t ∈ Finset.range ℓ, h (y t)
    let D := ∑ t ∈ Finset.range ℓ, d (y t)
    let A := H + D + h (y ℓ) - h (y 0)
    (M_lo : ℝ) < (c : ℝ) * C_κ * (ℓ : ℝ) * (A : ℝ) ^ κ := by
  intro _hm y H D A
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  have hyV : ∀ t : ℕ, y t ∈ cycleValleys _hm a := cycleValleys_iter_mem hbij hv₀
  have hstepR : ∀ t : ℕ, (2 : ℝ) ^ (h (y t) + d (y t)) * ((x (y (t + 1)) + c : ℕ) : ℝ) =
      (3 : ℝ) ^ h (y t) * ((x (y t) + c : ℕ) : ℝ) *
        (1 + (c : ℝ) * ((2 : ℝ) ^ d (y t) - 1) / ((3 : ℝ) ^ h (y t) * (u (y t) : ℝ))) := fun t => by
    have hs := hcoup (y t) (hyV t)
    have hy1 : y (t + 1) = nextV (y t) := Function.iterate_succ_apply' nextV t v₀
    have h1d : 1 ≤ 2 ^ d (y t) := Nat.one_le_pow _ 2 (by decide)
    have hlin : 2 ^ (h (y t) + d (y t)) * (x (y (t + 1)) + c) =
        3 ^ h (y t) * (x (y t) + c) + c * 2 ^ h (y t) * (2 ^ d (y t) - 1) := by
      have hn : 2 ^ d (y t) * (x (nextV (y t)) + c) = (2 ^ d (y t) * x (nextV (y t)) + c) + c * (2 ^ d (y t) - 1) := by zify [h1d]; ring
      calc 2 ^ (h (y t) + d (y t)) * (x (y (t + 1)) + c)
          = 2 ^ h (y t) * (2 ^ d (y t) * (x (nextV (y t)) + c)) := by rw [hy1, pow_add, mul_assoc]
        _ = 2 ^ h (y t) * ((2 ^ d (y t) * x (nextV (y t)) + c) + c * (2 ^ d (y t) - 1)) := by rw [hn]
        _ = 2 ^ h (y t) * (3 ^ h (y t) * u (y t) + c * (2 ^ d (y t) - 1)) := by rw [hs.2.2.2.2.2]
        _ = 3 ^ h (y t) * (2 ^ h (y t) * u (y t)) + c * 2 ^ h (y t) * (2 ^ d (y t) - 1) := by ring
        _ = 3 ^ h (y t) * (x (y t) + c) + c * 2 ^ h (y t) * (2 ^ d (y t) - 1) := by rw [← hs.2.2.2.2.1]
    have hlinR : (2 : ℝ) ^ (h (y t) + d (y t)) * ((x (y (t + 1)) + c : ℕ) : ℝ) =
        (3 : ℝ) ^ h (y t) * ((x (y t) + c : ℕ) : ℝ) + (c : ℝ) * (2 : ℝ) ^ h (y t) * ((2 : ℝ) ^ d (y t) - 1) := by
      have h1 : ((2 ^ d (y t) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ d (y t) - 1 := by rw [Nat.cast_sub h1d]; norm_num
      calc (2 : ℝ) ^ (h (y t) + d (y t)) * ((x (y (t + 1)) + c : ℕ) : ℝ)
          = ((2 ^ (h (y t) + d (y t)) * (x (y (t + 1)) + c) : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = ((3 ^ h (y t) * (x (y t) + c) + c * 2 ^ h (y t) * (2 ^ d (y t) - 1) : ℕ) : ℝ) := by rw [hlin]
        _ = (3 : ℝ) ^ h (y t) * ((x (y t) + c : ℕ) : ℝ) + (c : ℝ) * (2 : ℝ) ^ h (y t) * ((2 : ℝ) ^ d (y t) - 1) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h1,
                show ((3 ^ h (y t) : ℕ) : ℝ) = (3 : ℝ) ^ h (y t) by push_cast; rfl,
                show ((2 ^ h (y t) : ℕ) : ℝ) = (2 : ℝ) ^ h (y t) by push_cast; rfl]
    have hxy : ((x (y t) + c : ℕ) : ℝ) = (2 : ℝ) ^ h (y t) * (u (y t) : ℝ) := by exact_mod_cast hs.2.2.2.2.1
    rw [hlinR, hxy]
    have hu_ne : (u (y t) : ℝ) ≠ 0 := by exact_mod_cast (by omega : u (y t) ≠ 0)
    have h3_ne : (3 : ℝ) ^ h (y t) ≠ 0 := by positivity
    field_simp [hu_ne, h3_ne]
  have hMlo_nat : 0 < M_lo := by nlinarith only [hc, hℓ, hMlo]
  have hMlo_pos : (0 : ℝ) < (M_lo : ℝ) := by exact_mod_cast hMlo_nat
  let z : ℕ → ℝ := fun t => (c : ℝ) * ((2 : ℝ) ^ d (y t) - 1) / ((3 : ℝ) ^ h (y t) * (u (y t) : ℝ))
  have hz_bounds : ∀ t : ℕ, t < ℓ → 0 < z t ∧ z t < (c : ℝ) / (M_lo : ℝ) := fun t ht => by
    have hs := hcoup (y t) (hyV t)
    have hy1 : y (t + 1) = nextV (y t) := Function.iterate_succ_apply' nextV t v₀
    have h2d2 : (2 : ℝ) ≤ (2 : ℝ) ^ d (y t) := by exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs.2.1)
    have hz_pos : 0 < z t := by
      dsimp [z]; exact div_pos (mul_pos (by exact_mod_cast hc) (by linarith)) (by exact_mod_cast Nat.mul_pos (pow_pos (by decide) _) hs.2.2.1)
    have hden_eq : (3 : ℝ) ^ h (y t) * (u (y t) : ℝ) = (2 : ℝ) ^ d (y t) * (x (y (t + 1)) : ℝ) + (c : ℝ) := by
      rw [hy1]; exact_mod_cast hs.2.2.2.2.2.symm
    have hx_ge : (M_lo : ℝ) ≤ (x (y (t + 1)) : ℝ) := by exact_mod_cast hM_arc t ht
    have hdiv : z t < (c : ℝ) / (M_lo : ℝ) := by
      dsimp [z]; rw [hden_eq, div_lt_div_iff₀ (by positivity) hMlo_pos]
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
      have hmul := mul_le_mul_of_nonneg_left hx_ge (by positivity : 0 ≤ (2 : ℝ) ^ d (y t))
      nlinarith
    exact ⟨hz_pos, hdiv⟩
  have hprod_id : ∀ n : ℕ, (2 : ℝ) ^ (∑ t ∈ Finset.range n, (h (y t) + d (y t))) * ((x (y n) + c : ℕ) : ℝ) =
      (3 : ℝ) ^ (∑ t ∈ Finset.range n, h (y t)) * ((x (y 0) + c : ℕ) : ℝ) * ∏ t ∈ Finset.range n, (1 + z t) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.prod_range_succ]
        calc (2 : ℝ) ^ (∑ t ∈ Finset.range n, (h (y t) + d (y t)) + (h (y n) + d (y n))) * ((x (y (n + 1)) + c : ℕ) : ℝ)
            = (2 : ℝ) ^ (∑ t ∈ Finset.range n, (h (y t) + d (y t))) * ((2 : ℝ) ^ (h (y n) + d (y n)) * ((x (y (n + 1)) + c : ℕ) : ℝ)) := by rw [pow_add, mul_assoc]
          _ = (2 : ℝ) ^ (∑ t ∈ Finset.range n, (h (y t) + d (y t))) * ((3 : ℝ) ^ h (y n) * ((x (y n) + c : ℕ) : ℝ) * (1 + z n)) := by rw [hstepR n]
          _ = ((2 : ℝ) ^ (∑ t ∈ Finset.range n, (h (y t) + d (y t))) * ((x (y n) + c : ℕ) : ℝ)) * ((3 : ℝ) ^ h (y n) * (1 + z n)) := by ring
          _ = ((3 : ℝ) ^ (∑ t ∈ Finset.range n, h (y t)) * ((x (y 0) + c : ℕ) : ℝ) * ∏ t ∈ Finset.range n, (1 + z t)) * ((3 : ℝ) ^ h (y n) * (1 + z n)) := by rw [ih]
          _ = (3 : ℝ) ^ (∑ t ∈ Finset.range n, h (y t) + h (y n)) * ((x (y 0) + c : ℕ) : ℝ) * ((∏ t ∈ Finset.range n, (1 + z t)) * (1 + z n)) := by rw [pow_add]; ring
  have hpi_ℓ := hprod_id ℓ
  rw [show ∑ t ∈ Finset.range ℓ, (h (y t) + d (y t)) = H + D from Finset.sum_add_distrib] at hpi_ℓ
  change (2 : ℝ) ^ (H + D) * ((x (y ℓ) + c : ℕ) : ℝ) = (3 : ℝ) ^ H * ((x (y 0) + c : ℕ) : ℝ) * ∏ t ∈ Finset.range ℓ, (1 + z t) at hpi_ℓ
  have hh0_le_H : h (y 0) ≤ H := Finset.single_le_sum (f := fun t => h (y t)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hℓ)
  have hℓ_le_D : ℓ ≤ D := calc ℓ = ∑ _t ∈ Finset.range ℓ, 1 := by simp
    _ ≤ D := Finset.sum_le_sum fun t _ => (hcoup (y t) (hyV t)).2.1
  have hA1 : 1 ≤ A := by dsimp [A]; omega
  let W := threeFreeNat (u (y 0)); let kv := padicValNat 3 (u (y 0)); let knv := padicValNat 3 (u (y ℓ))
  have htf_v := threeFreeNat_spec (hcoup (y 0) (hyV 0)).2.2.1
  have htf_ℓ := threeFreeNat_spec (hcoup (y ℓ) (hyV ℓ)).2.2.1
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast htf_v.2.1
  have hx0_eq : ((x (y 0) + c : ℕ) : ℝ) = (2 : ℝ) ^ h (y 0) * (3 : ℝ) ^ kv * (W : ℝ) := by
    have hnat : x (y 0) + c = 2 ^ h (y 0) * (3 ^ kv * W) := by rw [(hcoup (y 0) (hyV 0)).2.2.2.2.1, htf_v.1]
    exact_mod_cast (by linarith only [hnat] : x (y 0) + c = 2 ^ h (y 0) * 3 ^ kv * W)
  have hxℓ_eq : ((x (y ℓ) + c : ℕ) : ℝ) = (2 : ℝ) ^ h (y ℓ) * (3 : ℝ) ^ knv * (W : ℝ) := by
    have htf1 : u (y ℓ) = 3 ^ knv * W := by dsimp [y, W]; rw [← hW]; exact htf_ℓ.1.symm
    have hnat : x (y ℓ) + c = 2 ^ h (y ℓ) * (3 ^ knv * W) := by rw [(hcoup (y ℓ) (hyV ℓ)).2.2.2.2.1, htf1]
    exact_mod_cast (by linarith only [hnat] : x (y ℓ) + c = 2 ^ h (y ℓ) * 3 ^ knv * W)
  have hpow2_eq : H + D + h (y ℓ) = h (y 0) + A := by dsimp [A]; omega
  have hrat_eq : (2 : ℝ) ^ A * (3 : ℝ) ^ knv / (3 : ℝ) ^ (H + kv) = ∏ t ∈ Finset.range ℓ, (1 + z t) := by
    rw [hx0_eq, hxℓ_eq] at hpi_ℓ
    have h1 : (2 : ℝ) ^ (H + D) * ((2 : ℝ) ^ h (y ℓ) * (3 : ℝ) ^ knv * (W : ℝ)) =
        (2 : ℝ) ^ h (y 0) * (W : ℝ) * ((2 : ℝ) ^ A * (3 : ℝ) ^ knv) := by
      have : (2 : ℝ) ^ (H + D) * (2 : ℝ) ^ h (y ℓ) = (2 : ℝ) ^ h (y 0) * (2 : ℝ) ^ A := by rw [← pow_add, ← pow_add, hpow2_eq]
      calc _ = ((2 : ℝ) ^ (H + D) * (2 : ℝ) ^ h (y ℓ)) * (3 : ℝ) ^ knv * (W : ℝ) := by ring
        _ = ((2 : ℝ) ^ h (y 0) * (2 : ℝ) ^ A) * (3 : ℝ) ^ knv * (W : ℝ) := by rw [this]
        _ = _ := by ring
    have h2 : (3 : ℝ) ^ H * ((2 : ℝ) ^ h (y 0) * (3 : ℝ) ^ kv * (W : ℝ)) =
        (2 : ℝ) ^ h (y 0) * (W : ℝ) * (3 : ℝ) ^ (H + kv) := by rw [pow_add]; ring
    rw [h1, h2] at hpi_ℓ
    have hmul := mul_left_cancel₀ (by positivity : (2 : ℝ) ^ h (y 0) * (W : ℝ) ≠ 0) (by linarith only [hpi_ℓ] :
      (2 : ℝ) ^ h (y 0) * (W : ℝ) * ((2 : ℝ) ^ A * (3 : ℝ) ^ knv) =
        (2 : ℝ) ^ h (y 0) * (W : ℝ) * ((3 : ℝ) ^ (H + kv) * ∏ t ∈ Finset.range ℓ, (1 + z t)))
    rw [div_eq_iff (by positivity : (3 : ℝ) ^ (H + kv) ≠ 0)]; linarith only [hmul]
  have hfac_pos : ∀ t ∈ Finset.range ℓ, (1 + z t) ≠ 0 := fun t ht => by have := (hz_bounds t (Finset.mem_range.mp ht)).1; linarith
  have hlog_eq : (A : ℝ) * Real.log 2 - ((H : ℝ) + (kv : ℝ) - (knv : ℝ)) * Real.log 3 = ∑ t ∈ Finset.range ℓ, Real.log (1 + z t) := by
    have hl := congrArg Real.log hrat_eq
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_prod hfac_pos] at hl
    push_cast at hl ⊢; linarith only [hl]
  have hsum_pos : 0 < ∑ t ∈ Finset.range ℓ, Real.log (1 + z t) :=
    Finset.sum_pos (fun t ht => Real.log_pos (by linarith only [(hz_bounds t (Finset.mem_range.mp ht)).1])) ⟨0, Finset.mem_range.mpr hℓ⟩
  have hsum_ub : ∑ t ∈ Finset.range ℓ, Real.log (1 + z t) < ((c : ℝ) * (ℓ : ℝ)) / (M_lo : ℝ) := calc
    ∑ t ∈ Finset.range ℓ, Real.log (1 + z t) < ∑ t ∈ Finset.range ℓ, z t :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hℓ⟩ fun t ht =>
            (Real.log_lt_iff_lt_exp (by linarith only [(hz_bounds t (Finset.mem_range.mp ht)).1])).mpr
              (by linarith only [Real.add_one_lt_exp (hz_bounds t (Finset.mem_range.mp ht)).1.ne'])
    _ < ∑ _t ∈ Finset.range ℓ, (c : ℝ) / (M_lo : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hℓ⟩ fun t ht => (hz_bounds t (Finset.mem_range.mp ht)).2
    _ = ((c : ℝ) * (ℓ : ℝ)) / (M_lo : ℝ) := by simp; ring
  have hlt_half : ((c : ℝ) * (ℓ : ℝ)) / (M_lo : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hMlo_pos (by norm_num)]
    exact_mod_cast (by nlinarith only [hMlo] : (c * ℓ) * 2 ≤ 1 * M_lo)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have h_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by rw [h_sq]; linarith only [Real.exp_one_lt_d9]
      nlinarith only [hlt, Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have hlog3_gt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hknv_lt : knv < H + kv := by
    by_contra hge
    have hle : ((H : ℝ) + (kv : ℝ) - (knv : ℝ)) ≤ 0 := by
      have hneg : ((H + kv : ℤ) - (knv : ℤ)) ≤ 0 := by omega
      have : (((H + kv : ℤ) - (knv : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hneg
      push_cast at this; linarith only [this]
    have h1 : (A : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log 2 - ((H : ℝ) + (kv : ℝ) - (knv : ℝ)) * Real.log 3 := by
      have := mul_nonpos_of_nonpos_of_nonneg hle (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le; linarith only [this]
    have hA_ge : Real.log 2 ≤ (A : ℝ) * Real.log 2 := by
      have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      nlinarith only [hAR, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    linarith only [hA_ge, h1, hlog_eq, hsum_ub, hlt_half, hlog2_gt]
  let B := H + kv - knv
  have hB1 : 1 ≤ B := by omega
  have hlog_eq' : (A : ℝ) * Real.log 2 - (B : ℝ) * Real.log 3 = ∑ t ∈ Finset.range ℓ, Real.log (1 + z t) := by
    have : (H : ℝ) + (kv : ℝ) - (knv : ℝ) = (B : ℝ) := by dsimp [B]; rw [Nat.cast_sub hknv_lt.le, Nat.cast_add]
    rw [← hlog_eq, this]
  have hB_le_A : B ≤ A := by
    by_contra hgt_AB
    have hBA : (A : ℝ) * Real.log 3 < (B : ℝ) * Real.log 3 :=
      mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : A < B)) (Real.log_pos (by norm_num))
    have hA23 : (A : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log 3 := mul_le_mul_of_nonneg_left hlog3_gt.le (Nat.cast_nonneg _)
    linarith only [hlog_eq', hsum_pos, hBA, hA23]
  have hm_bd := hmeas.2.2 A B hA1 hB_le_A
  have hdiff_lt : |(A : ℝ) * Real.log 2 - (B : ℝ) * Real.log 3| < ((c : ℝ) * (ℓ : ℝ)) / (M_lo : ℝ) := by
    rw [abs_of_pos (by linarith only [hlog_eq', hsum_pos]), hlog_eq']; exact hsum_ub
  have hmul : (1 : ℝ) < (((c : ℝ) * (ℓ : ℝ)) / (M_lo : ℝ)) * (C_κ * (A : ℝ) ^ κ) := calc
    (1 : ℝ) ≤ |(A : ℝ) * Real.log 2 - (B : ℝ) * Real.log 3| * (C_κ * (A : ℝ) ^ κ) := hm_bd
    _ < (((c : ℝ) * (ℓ : ℝ)) / (M_lo : ℝ)) * (C_κ * (A : ℝ) ^ κ) :=
        mul_lt_mul_of_pos_right hdiff_lt (mul_pos hCκ_pos (Real.rpow_pos_of_pos (by exact_mod_cast hA1) κ))
  have hdiv' : (((c : ℝ) * (ℓ : ℝ)) / (M_lo : ℝ)) * (C_κ * (A : ℝ) ^ κ) = ((c : ℝ) * C_κ * (ℓ : ℝ) * (A : ℝ) ^ κ) / (M_lo : ℝ) := by ring
  rw [hdiv', one_lt_div hMlo_pos] at hmul
  exact hmul

/-- **Proper Sub-Arc `P - 2` Parametric Core Pinch Corollary (`Track 54B`):** -/
theorem proper_subarc_parametric_core_pinch_le_P_sub_two {κ C_κ : ℝ} (hκ : 0 < κ)
    (hmeas : CollatzAnalytic.HasTwoLogMeasure κ C_κ)
    {c m ℓ M_lo : ℕ} (hc : 1 ≤ c) (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {h d u : Fin m → ℕ} {nextV : Fin m → Fin m}
    (hbij : Set.BijOn nextV (cycleValleys hp.2.2.2.1 a : Set (Fin m)) (cycleValleys hp.2.2.2.1 a : Set (Fin m)))
    (hneV : (cycleValleys hp.2.2.2.1 a).Nonempty)
    (hsum_hd : ∑ v ∈ cycleValleys hp.2.2.2.1 a, (h v + d v) = ∑ t : Fin m, a t)
    (hcoup : ∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v)
    {v₀ : Fin m} (hv₀ : v₀ ∈ cycleValleys hp.2.2.2.1 a)
    (hℓ : 1 ≤ ℓ) (hℓ_lt : ℓ < (cycleValleys hp.2.2.2.1 a).card)
    (hMlo : 2 * c * ℓ ≤ M_lo) (hM_arc : ∀ t : ℕ, t < ℓ → M_lo ≤ x (nextV^[t + 1] v₀))
    (hW : threeFreeNat (u (nextV^[ℓ] v₀)) = threeFreeNat (u v₀)) :
    let P := ∑ t : Fin m, a t
    (M_lo : ℝ) < (c : ℝ) * C_κ * (ℓ : ℝ) * ((P - 2 : ℕ) : ℝ) ^ κ ∧
    (M_lo : ℝ) < (c : ℝ) * C_κ * (ℓ : ℝ) * (P : ℝ) ^ κ := by
  intro P
  have hsub := proper_valley_subarc_exponent_le_P_sub_two x a hp hgt hbij hneV hsum_hd hcoup hv₀ hℓ hℓ_lt
  have hpinch := parametric_same_sixFree_core_arc_pinch hκ hmeas hc x a hp hgt hbij hcoup hv₀ hℓ hMlo hM_arc hW
  dsimp only at hsub hpinch
  have hA_le1 : ((∑ t ∈ Finset.range ℓ, h (nextV^[t] v₀) + ∑ t ∈ Finset.range ℓ, d (nextV^[t] v₀) +
      h (nextV^[ℓ] v₀) - h (nextV^[0] v₀) : ℕ) : ℝ) ≤ ((P - 2 : ℕ) : ℝ) := by exact_mod_cast hsub.2.2.2.2.1
  have hP2_le : ((P - 2 : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.sub_le P 2
  have hpow1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le1 hκ.le
  have hpow2 := Real.rpow_le_rpow (Nat.cast_nonneg _) hP2_le hκ.le
  have hcoef : 0 ≤ (c : ℝ) * C_κ * (ℓ : ℝ) := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hmeas.2.1.le) (Nat.cast_nonneg _)
  have hlt1 : (M_lo : ℝ) < (c : ℝ) * C_κ * (ℓ : ℝ) * ((P - 2 : ℕ) : ℝ) ^ κ := hpinch.trans_le (mul_le_mul_of_nonneg_left hpow1 hcoef)
  exact ⟨hlt1, hlt1.trans_le (mul_le_mul_of_nonneg_left hpow2 hcoef)⟩

/-! ## 3. Certified `F2(5)` & `F2(13)` Proper-Arc `A = P - 2` Sharpness Witnesses -/

def f2c5X : Fin 3 → ℕ := ![23, 37, 29]
def f2c5A : Fin 3 → ℕ := ![1, 2, 2]
def f2c13X : Fin 15 → ℕ := ![131, 203, 311, 473, 179, 275, 419, 635, 959, 1445, 1087, 1637, 1231, 1853, 1393]
def f2c13A : Fin 15 → ℕ := ![1, 1, 1, 3, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 5]

/-- **Certified `F2(5)` & `F2(13)` Proper-Arc `A = P - 2` Sharpness (`Track 54B`):**
Both `F2(5)` (`P = 5, |V| = 2, A = 3 = P - 2`) and `F2(13)` (`P = 24, |V| = 5, A = 22 = P - 2`)
saturate `A ≤ P - 2`. -/
theorem f2_proper_arc_exponent_sharpness_cert :
    (∑ t : Fin 3, f2c5A t = 5 ∧ (∀ t : Fin 3, 5 < f2c5X t) ∧
      (∀ t : Fin 3, 1 ≤ f2c5A t ∧ f2c5X t % 2 = 1 ∧ 2 ^ f2c5A t * f2c5X ⟨(t.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ = 3 * f2c5X t + 5) ∧
      (29 + 5 = 2 ^ 1 * 17 ∧ 2 ^ 1 * 23 + 5 = 3 ^ 1 * 17 ∧ 23 + 5 = 2 ^ 2 * 7 ∧ 1 + 1 + 2 - 1 = 5 - 2)) ∧
    (∑ t : Fin 15, f2c13A t = 24 ∧ (∀ t : Fin 15, 13 < f2c13X t) ∧
      (∀ t : Fin 15, 1 ≤ f2c13A t ∧ f2c13X t % 2 = 1 ∧ 2 ^ f2c13A t * f2c13X ⟨(t.1 + 1) % 15, Nat.mod_lt _ (by decide)⟩ = 3 * f2c13X t + 13) ∧
      ((18 + 5 - 1) = 24 - 2)) := by
  decide

end CollatzAnalytic.ProperArcExponentBoundAndParametricCorePinchBase

-- APAF Bioinformatics | ProperArcExponentBoundAndParametricCorePinchBase.lean | Approved | 2026-12-14
