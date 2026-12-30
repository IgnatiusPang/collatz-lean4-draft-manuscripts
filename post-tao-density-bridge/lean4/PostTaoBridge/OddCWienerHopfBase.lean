/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import PostTaoBridge.OddCTwoBarrierOvershootBase

/-!
# Exact `2`-Adic Wiener-Hopf Roots, Doob `h`-Transforms, & Excess Law (`PT #319` Base)

Foundational module for `OddCWienerHopfRecordRenewalCore` (`PT #319`):

1. **Discounted Wiener-Hopf characteristic function** `hChar p s θ = 2 - 2^(-θ) - s*(p/2)^θ`
   for all odd `p ≥ 3` and `s ∈ (0, 1)`: strict concavity on `Set.univ`, exact rational symbol
   factorisation `1 - s * phiUp p θ = (2^(θ + 1) - 1 - s * p^θ) / (2^(θ + 1) - 1)`, unique real
   roots `-1 < -alphaMinus p s < 0 < alphaPlus p s`, and the exact `s → 1⁻` phase dichotomy
   (`alphaPlus 3 s > 1 → 1⁺`, `alphaMinus 3 s → 0⁺` vs `alphaMinus p s > thetaMinusP p →
   thetaMinusP p⁺`, `alphaPlus p s → 0⁺` for all `p ≥ 5`).
2. **Exact Doob `h`-transform Markov kernels**:
   - `p = 3` upward kernel `w_v^+ = 3 / 4^v` (`Geom_1(3/4)`), mean `4/3`, and strictly negative
     log-`2` drift `4/3 - log_2 3 ∈ (-1/3, -1/5)` (with `negMu3 / 2 > 1/5`).
   - All `p ≥ 5` downward kernel `w_v^-(p) = p^(-θ) * 2^(-(1 - θ) * v)` (`θ = thetaMinusP p`),
     summing to `1`, with exact overshoot cancellation `2 - 2^θ = (p / 2)^(-θ)` and
     `E[2^(θ W)] = (p / 2)^θ` for `W ~ Geom_0(1/2)`.
3. **Power irrationality** `p^t ≠ 2^S` for all odd `p ≥ 3`, `t ≥ 1`, `S : ℕ` (so strict and weak
   barrier-`1` ladder epochs coincide identically).
4. **Memoryless `Geom_0(1/2)` descending ladder-height excess law** with exact finite-depth
   `D ≥ 1` truncation (`E[w | w < D] < 1`), infinite moments (`E[w] = 1`, `E[w^2] = 3`,
   `Var(w) = 2`), and uniform `r_0 ∈ (1/2, 1]` excess bound.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfBase

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCTwoBarrierOvershootBase

/-! ## 1. Discounted Wiener-Hopf Characteristic Function & Exact Roots -/

/-- Discounted `2`-adic Wiener-Hopf characteristic function `2 - 2^(-θ) - s * (p / 2)^θ`. -/
noncomputable def hChar (p : ℕ) (s θ : ℝ) : ℝ :=
  2 - (2 : ℝ) ^ (-θ) - s * ((p : ℝ) / 2) ^ θ

private lemma strictConvexOn_const_rpow {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) :
    StrictConvexOn ℝ Set.univ (fun θ : ℝ => c ^ θ) := by
  have hlog : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc hc1
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv => ?_⟩
  have hne : x * Real.log c ≠ y * Real.log c := fun heq => hxy (mul_right_cancel₀ hlog heq)
  have hstep := strictConvexOn_exp.2 (Set.mem_univ (x * Real.log c))
    (Set.mem_univ (y * Real.log c)) hne hu hv huv
  simp only [Real.rpow_def_of_pos hc, smul_eq_mul, mul_comm (Real.log c)] at hstep ⊢
  rw [show (u * x + v * y) * Real.log c = u * (x * Real.log c) + v * (y * Real.log c) by ring]
  exact hstep

/-- Strict concavity of `hChar p s` on `ℝ` for every `p ≥ 3` and `s > 0`. -/
lemma hChar_strictConcave {p : ℕ} {s : ℝ} (hp3 : 3 ≤ p) (hs : 0 < s) :
    StrictConcaveOn ℝ Set.univ (hChar p s) := by
  have h1 : StrictConvexOn ℝ Set.univ (fun θ : ℝ => ((1 : ℝ) / 2) ^ θ) :=
    strictConvexOn_const_rpow (by norm_num) (by norm_num)
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
  have h2 : StrictConvexOn ℝ Set.univ (fun θ : ℝ => ((p : ℝ) / 2) ^ θ) :=
    strictConvexOn_const_rpow (by positivity) (ne_of_gt (by rw [one_lt_div (by norm_num)]; linarith))
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv => ?_⟩
  have hs1 := h1.2 (Set.mem_univ x) (Set.mem_univ y) hxy hu hv huv
  have hs2 := h2.2 (Set.mem_univ x) (Set.mem_univ y) hxy hu hv huv
  have hhalf : ∀ θ : ℝ, ((1 : ℝ) / 2) ^ θ = (2 : ℝ) ^ (-θ) := fun θ => by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  simp only [hhalf, smul_eq_mul] at hs1 hs2
  simp only [hChar, smul_eq_mul]
  nlinarith

/-- Exact continuity of `hChar p s` on `ℝ`. -/
lemma hChar_continuous {p : ℕ} (hp3 : 3 ≤ p) (s : ℝ) : Continuous (hChar p s) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    positivity
  have hc1 : Continuous (fun θ : ℝ => (2 : ℝ) ^ (-θ)) := by
    have heq : (fun θ : ℝ => (2 : ℝ) ^ (-θ)) = fun θ : ℝ => Real.exp ((-θ) * Real.log 2) :=
      funext fun θ => by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [heq]; fun_prop
  have hc2 : Continuous (fun θ : ℝ => ((p : ℝ) / 2) ^ θ) := by
    have heq : (fun θ : ℝ => ((p : ℝ) / 2) ^ θ) =
        fun θ : ℝ => Real.exp (θ * Real.log ((p : ℝ) / 2)) :=
      funext fun θ => by rw [Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [heq]; fun_prop
  unfold hChar; exact (continuous_const.sub hc1).sub (continuous_const.mul hc2)

/-- Exact Wiener-Hopf symbol factorisation and equivalence with `hChar p s θ = 0`. -/
theorem wiener_hopf_symbol_factorisation_id {p : ℕ} {s θ : ℝ} (hp3 : 3 ≤ p) (hθ : -1 < θ) :
    (2 : ℝ) ^ θ * hChar p s θ = (2 : ℝ) ^ (θ + 1) - 1 - s * (p : ℝ) ^ θ ∧
    1 - s * phiUp p θ =
      ((2 : ℝ) ^ (θ + 1) - 1 - s * (p : ℝ) ^ θ) / ((2 : ℝ) ^ (θ + 1) - 1) ∧
    (1 - s * phiUp p θ = 0 ↔ hChar p s θ = 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hden_pos : 0 < (2 : ℝ) ^ (θ + 1) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (θ + 1) := by
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : (0 : ℝ) < θ + 1)
    linarith
  have hrel : (2 : ℝ) ^ θ * hChar p s θ = (2 : ℝ) ^ (θ + 1) - 1 - s * (p : ℝ) ^ θ := by
    unfold hChar
    have h2 : (2 : ℝ) ^ θ * (2 : ℝ) ^ (-θ) = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
    have h21 : (2 : ℝ) ^ θ * 2 = (2 : ℝ) ^ (θ + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have hp2 : (2 : ℝ) ^ θ * ((p : ℝ) / 2) ^ θ = (p : ℝ) ^ θ := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      congr 1; ring
    have hmul_s : (2 : ℝ) ^ θ * (s * ((p : ℝ) / 2) ^ θ) = s * (p : ℝ) ^ θ := by
      calc _ = s * ((2 : ℝ) ^ θ * ((p : ℝ) / 2) ^ θ) := by ring
        _ = s * (p : ℝ) ^ θ := by rw [hp2]
    calc (2 : ℝ) ^ θ * (2 - (2 : ℝ) ^ (-θ) - s * ((p : ℝ) / 2) ^ θ)
        = (2 : ℝ) ^ θ * 2 - (2 : ℝ) ^ θ * (2 : ℝ) ^ (-θ) - (2 : ℝ) ^ θ * (s * ((p : ℝ) / 2) ^ θ) := by ring
      _ = (2 : ℝ) ^ (θ + 1) - 1 - s * (p : ℝ) ^ θ := by rw [h21, h2, hmul_s]
  have hsym : 1 - s * phiUp p θ =
      ((2 : ℝ) ^ (θ + 1) - 1 - s * (p : ℝ) ^ θ) / ((2 : ℝ) ^ (θ + 1) - 1) := by
    unfold phiUp; field_simp [hden_pos.ne']
  refine ⟨hrel, hsym, ?_⟩
  rw [hsym, div_eq_zero_iff, or_iff_left hden_pos.ne', ← hrel, mul_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) θ).ne']

private lemma hChar_boundary_signs {p : ℕ} {s : ℝ} (hp3 : 3 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    hChar p s (-1) < 0 ∧ 0 < hChar p s 0 ∧ ∃ B : ℝ, 0 < B ∧ hChar p s B < 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hm1 : hChar p s (-1) = -2 * s / (p : ℝ) := by
    unfold hChar; norm_num; rw [Real.rpow_neg_one, inv_div]; ring
  have h0 : hChar p s 0 = 1 - s := by unfold hChar; norm_num
  have hp2_gt1 : (1 : ℝ) < (p : ℝ) / 2 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    linarith
  have hex_B : ∃ B : ℝ, 0 < B ∧ 2 / s < ((p : ℝ) / 2) ^ B := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 / s) / ((p : ℝ) / 2 - 1))
    refine ⟨(n + 1 : ℕ), by positivity, ?_⟩
    rw [Real.rpow_natCast]
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (p : ℝ) / 2 - 1) (n + 1)
    rw [show 1 + ((p : ℝ) / 2 - 1) = (p : ℝ) / 2 by ring] at hbern
    have h1 := (div_lt_iff₀ (by linarith : 0 < (p : ℝ) / 2 - 1)).mp hn
    have h2 : (n : ℝ) * ((p : ℝ) / 2 - 1) < ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / 2 - 1) := by
      push_cast; nlinarith
    linarith
  obtain ⟨B, hB0, hBgt⟩ := hex_B
  have hBneg : hChar p s B < 0 := by
    unfold hChar
    have h2pos : 0 < (2 : ℝ) ^ (-B) := Real.rpow_pos_of_pos (by norm_num) _
    have hsB : 2 < s * ((p : ℝ) / 2) ^ B := by
      have := (div_lt_iff₀ hs0).mp hBgt; linarith
    linarith
  exact ⟨by rw [hm1]; exact div_neg_of_neg_of_pos (by linarith) hp_pos, by linarith, B, hB0, hBneg⟩

private lemma exists_wh_roots {p : ℕ} {s : ℝ} (hp3 : 3 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ hChar p s (-a) = 0 ∧ hChar p s b = 0 := by
  obtain ⟨hm1, h0, B, hB0, hBneg⟩ := hChar_boundary_signs hp3 hs0 hs1
  have hcont := hChar_continuous hp3 s
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
    hcont.continuousOn ⟨hm1.le, h0.le⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hB0.le
    hcont.continuousOn ⟨hBneg.le, h0.le⟩
  have hx_lt0 : x < 0 := lt_of_le_of_ne hx_mem.2 fun heq => by linarith [heq ▸ hx_eq]
  have hx_gt : -1 < x := lt_of_le_of_ne hx_mem.1 fun heq => by linarith [heq ▸ hx_eq]
  have hy_gt0 : 0 < y := lt_of_le_of_ne hy_mem.1 fun heq => by linarith [heq.symm ▸ hy_eq]
  exact ⟨-x, y, by linarith, by linarith, hy_gt0, by simpa using hx_eq, hy_eq⟩

/-- Positive discounted Wiener-Hopf root magnitude `α_-(p, s) ∈ (0, 1)` (root at `-α_-`). -/
noncomputable def alphaMinus (p : ℕ) (s : ℝ) : ℝ :=
  if h : 3 ≤ p ∧ 0 < s ∧ s < 1 then Classical.choose (exists_wh_roots h.1 h.2.1 h.2.2) else 0

/-- Positive discounted Wiener-Hopf root `α_+(p, s) > 0`. -/
noncomputable def alphaPlus (p : ℕ) (s : ℝ) : ℝ :=
  if h : 3 ≤ p ∧ 0 < s ∧ s < 1 then
    Classical.choose (Classical.choose_spec (exists_wh_roots h.1 h.2.1 h.2.2))
  else 0

private lemma hChar_sign_from_two_roots {f : ℝ → ℝ} (hconc : StrictConcaveOn ℝ Set.univ f)
    {r1 r2 : ℝ} (hlt : r1 < r2) (hf1 : f r1 = 0) (hf2 : f r2 = 0) :
    (∀ θ : ℝ, θ < r1 → f θ < 0) ∧
    (∀ θ : ℝ, r1 < θ → θ < r2 → 0 < f θ) ∧
    (∀ θ : ℝ, r2 < θ → f θ < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    have hden : 0 < r2 - θ := by linarith
    have hs := hconc.2 (Set.mem_univ θ) (Set.mem_univ r2) (by linarith)
      (div_pos (by linarith : 0 < r2 - r1) hden) (div_pos (by linarith : 0 < r1 - θ) hden)
      (by field_simp [hden.ne']; ring)
    have hpt : (r2 - r1) / (r2 - θ) * θ + (r1 - θ) / (r2 - θ) * r2 = r1 := by
      field_simp [hden.ne']; ring
    simp only [smul_eq_mul] at hs; rw [hpt, hf1, hf2, mul_zero, add_zero] at hs
    have hc : 0 < (r2 - r1) / (r2 - θ) := div_pos (by linarith) hden
    nlinarith
  · intro θ h1 h2
    have hden : 0 < r2 - r1 := by linarith
    have hs := hconc.2 (Set.mem_univ r1) (Set.mem_univ r2) hlt.ne
      (div_pos (by linarith : 0 < r2 - θ) hden) (div_pos (by linarith : 0 < θ - r1) hden)
      (by field_simp [hden.ne']; ring)
    have hpt : (r2 - θ) / (r2 - r1) * r1 + (θ - r1) / (r2 - r1) * r2 = θ := by
      field_simp [hden.ne']; ring
    simp only [smul_eq_mul] at hs; rw [hpt, hf1, hf2, mul_zero, mul_zero, add_zero] at hs
    exact hs
  · intro θ hθ
    have hden : 0 < θ - r1 := by linarith
    have hs := hconc.2 (Set.mem_univ r1) (Set.mem_univ θ) (by linarith)
      (div_pos (by linarith : 0 < θ - r2) hden) (div_pos (by linarith : 0 < r2 - r1) hden)
      (by field_simp [hden.ne']; ring)
    have hpt : (θ - r2) / (θ - r1) * r1 + (r2 - r1) / (θ - r1) * θ = r2 := by
      field_simp [hden.ne']; ring
    simp only [smul_eq_mul] at hs; rw [hpt, hf1, hf2, mul_zero, zero_add] at hs
    have hc : 0 < (r2 - r1) / (θ - r1) := div_pos (by linarith) hden
    nlinarith

/-- Complete characterisation and uniqueness of the two discounted Wiener-Hopf roots
`-1 < -alphaMinus p s < 0 < alphaPlus p s`, together with the exact `s → 1⁻` phase dichotomy
between `p = 3` and all `p ≥ 5`. -/
theorem wiener_hopf_discounted_roots_unique {p : ℕ} (hp3 : 3 ≤ p) :
    (∀ s : ℝ, 0 < s → s < 1 →
      0 < alphaMinus p s ∧ alphaMinus p s < 1 ∧ 0 < alphaPlus p s ∧
      1 - s * phiUp p (-alphaMinus p s) = 0 ∧ 1 - s * phiUp p (alphaPlus p s) = 0 ∧
      (∀ θ : ℝ, -alphaMinus p s < θ → θ < alphaPlus p s → 0 < hChar p s θ) ∧
      (∀ θ : ℝ, θ < -alphaMinus p s → hChar p s θ < 0) ∧
      (∀ θ : ℝ, alphaPlus p s < θ → hChar p s θ < 0) ∧
      (∀ θ : ℝ, -1 < θ → (1 - s * phiUp p θ = 0 ↔ θ = -alphaMinus p s ∨ θ = alphaPlus p s))) ∧
    (p = 3 →
      (∀ s : ℝ, 0 < s → s < 1 → 1 < alphaPlus 3 s) ∧
      Tendsto (alphaPlus 3) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) ∧
      Tendsto (alphaMinus 3) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) ∧
    (5 ≤ p →
      (∀ s : ℝ, 0 < s → s < 1 → thetaMinusP p < alphaMinus p s) ∧
      Tendsto (alphaMinus p) (nhdsWithin 1 (Set.Iio 1)) (nhds (thetaMinusP p)) ∧
      Tendsto (alphaPlus p) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) := by
  have hmain : ∀ s : ℝ, 0 < s → s < 1 →
      0 < alphaMinus p s ∧ alphaMinus p s < 1 ∧ 0 < alphaPlus p s ∧
      1 - s * phiUp p (-alphaMinus p s) = 0 ∧ 1 - s * phiUp p (alphaPlus p s) = 0 ∧
      (∀ θ : ℝ, -alphaMinus p s < θ → θ < alphaPlus p s → 0 < hChar p s θ) ∧
      (∀ θ : ℝ, θ < -alphaMinus p s → hChar p s θ < 0) ∧
      (∀ θ : ℝ, alphaPlus p s < θ → hChar p s θ < 0) ∧
      (∀ θ : ℝ, -1 < θ → (1 - s * phiUp p θ = 0 ↔ θ = -alphaMinus p s ∨ θ = alphaPlus p s)) := by
    intro s hs0 hs1
    have hcond : 3 ≤ p ∧ 0 < s ∧ s < 1 := ⟨hp3, hs0, hs1⟩
    have hspec := Classical.choose_spec (Classical.choose_spec (exists_wh_roots hp3 hs0 hs1))
    have ha_eq : alphaMinus p s = Classical.choose (exists_wh_roots hp3 hs0 hs1) := by
      unfold alphaMinus; simp [hcond]
    have hb_eq : alphaPlus p s =
        Classical.choose (Classical.choose_spec (exists_wh_roots hp3 hs0 hs1)) := by
      unfold alphaPlus; simp [hcond]
    obtain ⟨ha0, ha1, hb0, hfa, hfb⟩ :
        0 < alphaMinus p s ∧ alphaMinus p s < 1 ∧ 0 < alphaPlus p s ∧
        hChar p s (-alphaMinus p s) = 0 ∧ hChar p s (alphaPlus p s) = 0 := by
      rw [ha_eq, hb_eq]; exact hspec
    have ⟨hn1, hp1, hn2⟩ := hChar_sign_from_two_roots (hChar_strictConcave hp3 hs0)
      (by linarith : -alphaMinus p s < alphaPlus p s) hfa hfb
    have hiff_a := (wiener_hopf_symbol_factorisation_id hp3 (s := s) (θ := -alphaMinus p s)
      (by linarith)).2.2
    have hiff_b := (wiener_hopf_symbol_factorisation_id hp3 (s := s) (θ := alphaPlus p s)
      (by linarith)).2.2
    refine ⟨ha0, ha1, hb0, hiff_a.mpr hfa, hiff_b.mpr hfb, hp1, hn1, hn2, fun θ hθ => ?_⟩
    rw [(wiener_hopf_symbol_factorisation_id hp3 (s := s) hθ).2.2]
    constructor
    · intro hz
      by_contra hne; push Not at hne
      rcases lt_trichotomy θ (-alphaMinus p s) with hlt | heq | hgt
      · linarith [hn1 θ hlt]
      · exact hne.1 heq
      · rcases lt_trichotomy θ (alphaPlus p s) with hlt2 | heq2 | hgt2
        · linarith [hp1 θ hgt hlt2]
        · exact hne.2 heq2
        · linarith [hn2 θ hgt2]
    · rintro (rfl | rfl); exact hfa; exact hfb
  refine ⟨hmain, ?_, ?_⟩
  · intro hp_eq; subst hp_eq
    have hgt1 : ∀ s : ℝ, 0 < s → s < 1 → 1 < alphaPlus 3 s := fun s hs0 hs1 => by
      have hm := hmain s hs0 hs1
      have hh1 : 0 < hChar 3 s 1 := by unfold hChar; norm_num; linarith
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hz := (wiener_hopf_symbol_factorisation_id (p := 3) (by decide) (s := s) (θ := 1)
          (by norm_num)).2.2.mp (heq ▸ hm.2.2.2.2.1)
        linarith
      · linarith [hm.2.2.2.2.2.2.2.1 1 hlt]
    have ht_plus : Tendsto (alphaPlus 3) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hneg_r : rUpThree (1 + ε) < 0 := rUpThree_sign.2.1 (1 + ε) (by linarith)
      set δ := min (1 / 2) (-rUpThree (1 + ε) / (2 * ((3 : ℝ) / 2) ^ (1 + ε)))
      have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      refine ⟨δ, hδ0, fun s hs_lt hs_dist => ?_⟩
      have hs1 : s < 1 := hs_lt
      rw [Real.dist_eq, abs_of_neg (by linarith)] at hs_dist
      have hs0 : 0 < s := by linarith [min_le_left (1 / 2 : ℝ) (-rUpThree (1 + ε) / (2 * ((3 : ℝ) / 2) ^ (1 + ε)))]
      have hgap : 1 - s < -rUpThree (1 + ε) / ((3 : ℝ) / 2) ^ (1 + ε) := by
        have hm := min_le_right (1 / 2 : ℝ) (-rUpThree (1 + ε) / (2 * ((3 : ℝ) / 2) ^ (1 + ε)))
        have hp_pos : (0 : ℝ) < ((3 : ℝ) / 2) ^ (1 + ε) := by positivity
        have : -rUpThree (1 + ε) / (2 * ((3 : ℝ) / 2) ^ (1 + ε)) <
            -rUpThree (1 + ε) / ((3 : ℝ) / 2) ^ (1 + ε) := by
          field_simp [hp_pos.ne']; linarith
        linarith
      have hh_neg : hChar 3 s (1 + ε) < 0 := by
        have hrel : hChar 3 s (1 + ε) = rUpThree (1 + ε) + (1 - s) * ((3 : ℝ) / 2) ^ (1 + ε) := by
          unfold hChar rUpThree; norm_num; ring
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((3 : ℝ) / 2) ^ (1 + ε))).mp hgap
        linarith
      have hm := hmain s hs0 hs1
      have hlt_ep : alphaPlus 3 s < 1 + ε := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have hz := (wiener_hopf_symbol_factorisation_id (p := 3) (by decide) (s := s)
            (θ := 1 + ε) (by linarith)).2.2.mp (heq.symm ▸ hm.2.2.2.2.1)
          linarith
        · linarith [hm.2.2.2.2.2.1 (1 + ε) (by linarith [hm.1]) hgt]
      rw [Real.dist_eq, abs_of_pos (by linarith [hgt1 s hs0 hs1])]; linarith
    have ht_minus : Tendsto (alphaMinus 3) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      set e := min ε (1 / 2)
      have he0 : 0 < e := lt_min hε (by norm_num)
      have he1 : e < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hneg_r : rUpThree (-e) < 0 := by
        have hs := rUpThree_strictConcave.2 (Set.mem_univ (-e)) (Set.mem_univ (1 : ℝ))
          (by linarith) (div_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < 1 + e))
          (div_pos he0 (by linarith : 0 < 1 + e)) (by field_simp [show 1 + e ≠ 0 by linarith])
        have hpt : 1 / (1 + e) * (-e) + e / (1 + e) * 1 = 0 := by
          field_simp [show 1 + e ≠ 0 by linarith]; ring
        simp only [smul_eq_mul] at hs; rw [hpt, rUpThree_zero, rUpThree_one] at hs
        have hc : 0 < 1 / (1 + e) := div_pos one_pos (by linarith)
        nlinarith
      set δ := min (1 / 2) (-rUpThree (-e) / (2 * ((3 : ℝ) / 2) ^ (-e)))
      have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      refine ⟨δ, hδ0, fun s hs_lt hs_dist => ?_⟩
      have hs1 : s < 1 := hs_lt
      rw [Real.dist_eq, abs_of_neg (by linarith)] at hs_dist
      have hs0 : 0 < s := by linarith [min_le_left (1 / 2 : ℝ) (-rUpThree (-e) / (2 * ((3 : ℝ) / 2) ^ (-e)))]
      have hgap : 1 - s < -rUpThree (-e) / ((3 : ℝ) / 2) ^ (-e) := by
        have hm := min_le_right (1 / 2 : ℝ) (-rUpThree (-e) / (2 * ((3 : ℝ) / 2) ^ (-e)))
        have hp_pos : (0 : ℝ) < ((3 : ℝ) / 2) ^ (-e) := by positivity
        have : -rUpThree (-e) / (2 * ((3 : ℝ) / 2) ^ (-e)) <
            -rUpThree (-e) / ((3 : ℝ) / 2) ^ (-e) := by field_simp [hp_pos.ne']; linarith
        linarith
      have hh_neg : hChar 3 s (-e) < 0 := by
        have hrel : hChar 3 s (-e) = rUpThree (-e) + (1 - s) * ((3 : ℝ) / 2) ^ (-e) := by
          unfold hChar rUpThree; norm_num; ring
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((3 : ℝ) / 2) ^ (-e))).mp hgap
        linarith
      have hm := hmain s hs0 hs1
      have hlt_e : alphaMinus 3 s < e := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have hz := (wiener_hopf_symbol_factorisation_id (p := 3) (by decide) (s := s)
            (θ := -e) (by linarith)).2.2.mp (by rw [heq]; exact hm.2.2.2.1)
          linarith
        · linarith [hm.2.2.2.2.2.1 (-e) (by linarith) (by linarith [hm.2.2.1])]
      rw [Real.dist_eq, sub_zero, abs_of_pos hm.1]
      exact lt_of_lt_of_le hlt_e (min_le_left _ _)
    exact ⟨hgt1, ht_plus, ht_minus⟩
  · intro hp5
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hrel_q : ∀ (s θ : ℝ), hChar p s (-θ) = qDown p θ + (1 - s) * ((2 : ℝ) / (p : ℝ)) ^ θ := by
      intro s θ; unfold hChar qDown
      rw [neg_neg, show ((p : ℝ) / 2) ^ (-θ) = ((2 : ℝ) / (p : ℝ)) ^ θ by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]]
      ring
    have ⟨hθ0, hθ1, hθz, hqpos, hqneg⟩ := qDown_sign_of_root hp5
    have hgt_th : ∀ s : ℝ, 0 < s → s < 1 → thetaMinusP p < alphaMinus p s := fun s hs0 hs1 => by
      have hm := hmain s hs0 hs1
      have hh_pos : 0 < hChar p s (-thetaMinusP p) := by
        rw [hrel_q, hθz, zero_add]; exact mul_pos (by linarith) (by positivity)
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hz := (wiener_hopf_symbol_factorisation_id hp3 (s := s) (θ := -thetaMinusP p)
          (by linarith)).2.2.mp (by rw [← heq]; exact hm.2.2.2.1)
        linarith
      · linarith [hm.2.2.2.2.2.2.1 (-thetaMinusP p) (by linarith)]
    have ht_minus : Tendsto (alphaMinus p) (nhdsWithin 1 (Set.Iio 1)) (nhds (thetaMinusP p)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      set e := min ε ((1 - thetaMinusP p) / 2)
      have he0 : 0 < e := lt_min hε (by linarith)
      have hth_e_lt1 : thetaMinusP p + e < 1 := by linarith [min_le_right ε ((1 - thetaMinusP p) / 2)]
      have hq_n : qDown p (thetaMinusP p + e) < 0 := hqneg (thetaMinusP p + e) (by linarith)
      set c_pow : ℝ := ((2 : ℝ) / (p : ℝ)) ^ (thetaMinusP p + e)
      set δ := min (1 / 2) (-qDown p (thetaMinusP p + e) / (2 * c_pow))
      have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      refine ⟨δ, hδ0, fun s hs_lt hs_dist => ?_⟩
      have hs1 : s < 1 := hs_lt
      rw [Real.dist_eq, abs_of_neg (by linarith)] at hs_dist
      have hs0 : 0 < s := by linarith [min_le_left (1 / 2 : ℝ) (-qDown p (thetaMinusP p + e) / (2 * c_pow))]
      have hgap : 1 - s < -qDown p (thetaMinusP p + e) / c_pow := by
        have hm := min_le_right (1 / 2 : ℝ) (-qDown p (thetaMinusP p + e) / (2 * c_pow))
        have hcp : 0 < c_pow := by positivity
        have : -qDown p (thetaMinusP p + e) / (2 * c_pow) < -qDown p (thetaMinusP p + e) / c_pow := by
          field_simp [hcp.ne']; linarith
        linarith
      have hh_neg : hChar p s (-(thetaMinusP p + e)) < 0 := by
        rw [hrel_q]
        have := (lt_div_iff₀ (by positivity : 0 < c_pow)).mp hgap
        dsimp [c_pow] at this; linarith
      have hm := hmain s hs0 hs1
      have hlt_e : alphaMinus p s < thetaMinusP p + e := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have hz := (wiener_hopf_symbol_factorisation_id hp3 (s := s)
            (θ := -(thetaMinusP p + e)) (by linarith)).2.2.mp (by rw [heq]; exact hm.2.2.2.1)
          linarith
        · linarith [hm.2.2.2.2.2.1 (-(thetaMinusP p + e)) (by linarith) (by linarith [hm.2.2.1])]
      rw [Real.dist_eq, abs_of_pos (by linarith [hgt_th s hs0 hs1])]
      linarith [min_le_left ε ((1 - thetaMinusP p) / 2)]
    have ht_plus : Tendsto (alphaPlus p) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hq_n : qDown p (-ε) < 0 := by
        have hs := (qDown_strictConcave hp5).2 (Set.mem_univ (-ε)) (Set.mem_univ (thetaMinusP p))
          (by linarith) (div_pos hθ0 (by linarith : 0 < thetaMinusP p + ε))
          (div_pos hε (by linarith : 0 < thetaMinusP p + ε))
          (by field_simp [show thetaMinusP p + ε ≠ 0 by linarith])
        have hpt : thetaMinusP p / (thetaMinusP p + ε) * (-ε) +
            ε / (thetaMinusP p + ε) * thetaMinusP p = 0 := by
          field_simp [show thetaMinusP p + ε ≠ 0 by linarith]; ring
        simp only [smul_eq_mul] at hs; rw [hpt, qDown_zero, hθz] at hs
        have hc : 0 < thetaMinusP p / (thetaMinusP p + ε) := div_pos hθ0 (by linarith)
        nlinarith
      set c_pow : ℝ := ((2 : ℝ) / (p : ℝ)) ^ (-ε)
      set δ := min (1 / 2) (-qDown p (-ε) / (2 * c_pow))
      have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      refine ⟨δ, hδ0, fun s hs_lt hs_dist => ?_⟩
      have hs1 : s < 1 := hs_lt
      rw [Real.dist_eq, abs_of_neg (by linarith)] at hs_dist
      have hs0 : 0 < s := by linarith [min_le_left (1 / 2 : ℝ) (-qDown p (-ε) / (2 * c_pow))]
      have hgap : 1 - s < -qDown p (-ε) / c_pow := by
        have hm := min_le_right (1 / 2 : ℝ) (-qDown p (-ε) / (2 * c_pow))
        have hcp : 0 < c_pow := by positivity
        have : -qDown p (-ε) / (2 * c_pow) < -qDown p (-ε) / c_pow := by
          field_simp [hcp.ne']; linarith
        linarith
      have hh_neg : hChar p s ε < 0 := by
        have heq := hrel_q s (-ε); rw [neg_neg] at heq; rw [heq]
        have := (lt_div_iff₀ (by positivity : 0 < c_pow)).mp hgap
        dsimp [c_pow] at this; linarith
      have hm := hmain s hs0 hs1
      have hlt_e : alphaPlus p s < ε := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have hz := (wiener_hopf_symbol_factorisation_id hp3 (s := s) (θ := ε)
            (by linarith)).2.2.mp (heq.symm ▸ hm.2.2.2.2.1)
          linarith
        · linarith [hm.2.2.2.2.2.1 ε (by linarith [hm.1]) hgt]
      rw [Real.dist_eq, sub_zero, abs_of_pos hm.2.2.1]; exact hlt_e
    exact ⟨hgt_th, ht_minus, ht_plus⟩

/-! ## 2. Exact Doob `h`-Transform Markov Kernels -/

/-- Exact `p = 3` Doob `h`-transform kernel (`Geom_1(3/4)`, weights `3 / 4^(v + 1)`):
total mass `1`, mean `4 / 3`, and strictly negative log-`2` drift `4 / 3 - log_2 3 ∈ (-1/3, -1/5)`. -/
theorem p3_doob_kernel_sum_and_drift_bracket :
    (∑' v : ℕ, (3 : ℝ) / (4 : ℝ) ^ (v + 1)) = 1 ∧
    (∑' v : ℕ, ((3 : ℝ) / (4 : ℝ) ^ (v + 1)) * ((v + 1 : ℕ) : ℝ)) = 4 / 3 ∧
    (-(1 : ℝ) / 3 < 4 / 3 - Real.logb 2 3 ∧ 4 / 3 - Real.logb 2 3 < -(1 : ℝ) / 5) ∧
    ((1 : ℝ) / 5 < negMu3 / 2) ∧
    (2 ^ 4 < 3 ^ 3 ∧ 3 ^ 3 < 2 ^ 5) := by
  have hmass : (∑' v : ℕ, (3 : ℝ) / (4 : ℝ) ^ (v + 1)) = 1 := by
    have heq : (fun v : ℕ => (3 : ℝ) / (4 : ℝ) ^ (v + 1)) =
        fun v : ℕ => (3 / 4 : ℝ) * ((1 / 4 : ℝ) ^ v) := funext fun v => by
      rw [pow_succ', one_div_pow]; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hmean : (∑' v : ℕ, ((3 : ℝ) / (4 : ℝ) ^ (v + 1)) * ((v + 1 : ℕ) : ℝ)) = 4 / 3 := by
    have hsplit : (fun v : ℕ => ((3 : ℝ) / (4 : ℝ) ^ (v + 1)) * ((v + 1 : ℕ) : ℝ)) =
        fun v : ℕ => (3 / 4 : ℝ) * ((v : ℝ) * ((1 / 4 : ℝ) ^ v)) + (3 : ℝ) / (4 : ℝ) ^ (v + 1) :=
      funext fun v => by rw [Nat.cast_add, Nat.cast_one, pow_succ', one_div_pow]; ring
    have hs1_q : Summable (fun v : ℕ => (v : ℝ) * ((1 / 4 : ℝ) ^ v)) := by
      simpa only [pow_one] using
        summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)
    have hs1 : Summable (fun v : ℕ => (3 / 4 : ℝ) * ((v : ℝ) * ((1 / 4 : ℝ) ^ v))) :=
      hs1_q.mul_left _
    have hs2 : Summable (fun v : ℕ => (3 : ℝ) / (4 : ℝ) ^ (v + 1)) := by
      have heq : (fun v : ℕ => (3 : ℝ) / (4 : ℝ) ^ (v + 1)) =
          fun v : ℕ => (3 / 4 : ℝ) * ((1 / 4 : ℝ) ^ v) := funext fun v => by
        rw [pow_succ', one_div_pow]; ring
      rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [hsplit, hs1.tsum_add hs2, tsum_mul_left,
      tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1), hmass]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlb3 : (4 : ℝ) / 3 < Real.logb 2 3 := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ^ 4 < (3 : ℝ) ^ 3 := by norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith
  have hub3 : Real.logb 2 3 < 5 / 3 := by
    rw [Real.logb, div_lt_iff₀ hlog2_pos]
    have hpow : (3 : ℝ) ^ 3 < (2 : ℝ) ^ 5 := by norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith
  have hneg := p3_neg_mu_rational_bracket
  have hdrift_hi : 4 / 3 - Real.logb 2 3 < -(1 : ℝ) / 5 := by
    unfold negMu3 at hneg; linarith
  exact ⟨hmass, hmean, ⟨by linarith, hdrift_hi⟩, by linarith [hneg.1], by decide, by decide⟩

/-- Exact all-`p ≥ 5` downward Doob `h`-transform kernel (`w_v^-(p) = p^(-θ) * 2^(-(1 - θ) * v)`):
strict positivity, total mass `1`, and exact Lundberg overshoot cancellation identities. -/
theorem p_ge5_doob_kernel_sum_and_overshoot_id {p : ℕ} (hp5 : 5 ≤ p) :
    let θ := thetaMinusP p
    (∀ v : ℕ, 0 < (p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * ((v + 1 : ℕ) : ℝ))) ∧
    (∑' v : ℕ, (p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * ((v + 1 : ℕ) : ℝ))) = 1 ∧
    (2 - (2 : ℝ) ^ θ = ((p : ℝ) / 2) ^ (-θ)) ∧
    (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (θ * (w : ℝ))) = ((p : ℝ) / 2) ^ θ := by
  intro θ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have ⟨hθ0, hθ1, hdef, _, _⟩ := thetaMinusP_char_mono_tendsto_and_duality.1 p hp5
  set q : ℝ := (2 : ℝ) ^ (-(1 - θ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := by
    dsimp [q]
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : -(1 - θ) < 0)
  have hterm : ∀ v : ℕ, (p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * ((v + 1 : ℕ) : ℝ)) =
      (1 - q) * q ^ v := by
    intro v
    have hq_inv : (p : ℝ) ^ (-θ) * q = 1 - q := by
      have h1 : (p : ℝ) ^ (-θ) = (2 : ℝ) ^ (1 - θ) - 1 := by
        rw [Real.rpow_neg hp_pos.le]; exact (eq_inv_of_mul_eq_one_right hdef).symm
      rw [h1, sub_mul, one_mul]; dsimp [q]
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have hsplit : (2 : ℝ) ^ (-(1 - θ) * ((v + 1 : ℕ) : ℝ)) = q * q ^ v := by
      dsimp [q]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - θ))) v, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    rw [hsplit, ← mul_assoc, hq_inv]
  have hsum : (∑' v : ℕ, (p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * ((v + 1 : ℕ) : ℝ))) = 1 := by
    rw [funext hterm, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1,
      mul_inv_cancel₀ (show 1 - q ≠ 0 by linarith)]
  have hov := p_ge5_lundberg_overshoot_exact hp5 0
  have hinv_ov : 2 - (2 : ℝ) ^ θ = ((p : ℝ) / 2) ^ (-θ) := by
    have h2lt : (2 : ℝ) ^ θ < 2 := by
      simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hθ1
    rw [Real.rpow_neg (by positivity), ← hov.1, one_div, inv_inv]
  exact ⟨fun v => by rw [hterm v]; exact mul_pos (by linarith) (pow_pos hq0 v), hsum, hinv_ov, hov.2.1⟩

/-! ## 3. Power Irrationality & `Geom_0(1/2)` Excess Law -/

/-- Exact power irrationality: `p^t ≠ 2^S` for all odd `p ≥ 3`, `t ≥ 1`, and `S : ℕ`.
Consequently, strict and weak barrier-`1` ladder epochs coincide identically. -/
theorem odd_pow_ne_two_pow {p t S : ℕ} (hp : p % 2 = 1) (hp3 : 3 ≤ p) (ht : 1 ≤ t) :
    p ^ t ≠ 2 ^ S ∧ (p : ℝ) ^ t / (2 : ℝ) ^ S ≠ 1 := by
  have hodd : p ^ t % 2 = 1 := by
    induction t with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero => simpa using hp
        | succ k' => rw [pow_succ, Nat.mul_mod, ih (by omega), hp]
  have hne : p ^ t ≠ 2 ^ S := by
    cases S with
    | zero =>
        have hgt : 1 < p ^ t := by
          calc 1 < 3 := by decide
            _ ≤ p ^ 1 := by simpa using hp3
            _ ≤ p ^ t := Nat.pow_le_pow_right (by omega) ht
        simp; omega
    | succ k =>
        intro heq
        have hev : (2 ^ (k + 1)) % 2 = 0 := by rw [pow_succ', Nat.mul_mod_right]
        omega
  have hrne : (p : ℝ) ^ t / (2 : ℝ) ^ S ≠ 1 := by
    intro heq
    have := (div_eq_one_iff_eq (by positivity : (2 : ℝ) ^ S ≠ 0)).mp heq
    exact hne (by exact_mod_cast this)
  exact ⟨hne, hrne⟩

/-- Exact finite-depth truncation identities and infinite moments (`E[w] = 1`, `E[w^2] = 3`,
`Var(w) = 2`) for the memoryless `Geom_0(1/2)` descending ladder-height excess `w`. -/
theorem descending_ladder_geom0_excess_truncation :
    (∀ D : ℕ, 1 ≤ D →
      let mass := ∑ w ∈ Finset.range D, (1 : ℝ) / (2 : ℝ) ^ (w + 1)
      let ew := ∑ w ∈ Finset.range D, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ)
      mass = 1 - 1 / (2 : ℝ) ^ D ∧
      ew = (1 - 1 / (2 : ℝ) ^ D) - (D : ℝ) / (2 : ℝ) ^ D ∧
      ew / mass = 1 - ((D : ℝ) / (2 : ℝ) ^ D) / (1 - 1 / (2 : ℝ) ^ D) ∧
      ew / mass < 1) ∧
    (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ)) = 1 ∧
    (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ) ^ 2) = 3 ∧
    (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((w : ℝ) - 1) ^ 2) = 2 ∧
    (∀ p : ℕ, 3 ≤ p → ∀ r A : ℝ, 0 < A → A < r →
      let ks := kLo p r A
      let r0 := (r * (p : ℝ) / (2 : ℝ) ^ ks) / A
      1 / 2 < r0 ∧ r0 ≤ 1 ∧
      (∀ w : ℕ, (r * (p : ℝ) / (2 : ℝ) ^ (ks + w)) / A = r0 / (2 : ℝ) ^ w) ∧
      1 ≤ Real.logb 2 (1 / r0) + 1 ∧ Real.logb 2 (1 / r0) + 1 < 2) := by
  have htrunc : ∀ D : ℕ, 1 ≤ D →
      let mass := ∑ w ∈ Finset.range D, (1 : ℝ) / (2 : ℝ) ^ (w + 1)
      let ew := ∑ w ∈ Finset.range D, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ)
      mass = 1 - 1 / (2 : ℝ) ^ D ∧
      ew = (1 - 1 / (2 : ℝ) ^ D) - (D : ℝ) / (2 : ℝ) ^ D ∧
      ew / mass = 1 - ((D : ℝ) / (2 : ℝ) ^ D) / (1 - 1 / (2 : ℝ) ^ D) ∧
      ew / mass < 1 := by
    intro D hD mass ew
    have hm : mass = 1 - 1 / (2 : ℝ) ^ D := (p3_finite_depth_overshoot_exact hD).1
    have hew : ∀ n : ℕ, ∑ w ∈ Finset.range n, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ) =
        (1 - 1 / (2 : ℝ) ^ n) - (n : ℝ) / (2 : ℝ) ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          push_cast; field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]; ring
    have hew_eq : ew = (1 - 1 / (2 : ℝ) ^ D) - (D : ℝ) / (2 : ℝ) ^ D := hew D
    have hden_pos : 0 < 1 - 1 / (2 : ℝ) ^ D := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ D :=
        le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hD)
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2) h2]
    have hrat : ew / mass = 1 - ((D : ℝ) / (2 : ℝ) ^ D) / (1 - 1 / (2 : ℝ) ^ D) := by
      rw [hew_eq, hm, sub_div, div_self hden_pos.ne']
    have hlt1 : ew / mass < 1 := by
      rw [hrat]
      have : 0 < ((D : ℝ) / (2 : ℝ) ^ D) / (1 - 1 / (2 : ℝ) ^ D) :=
        div_pos (div_pos (by exact_mod_cast hD) (by positivity)) hden_pos
      linarith
    exact ⟨hm, hew_eq, hrat, hlt1⟩
  have hm1 := geom0_mass_value_and_log_tsum
  have hsq : (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ) ^ 2) = 3 := by
    have hterm : (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ) ^ 2) =
        fun w : ℕ => (1 / 2 : ℝ) * ((w : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ w)) := funext fun w => by
      rw [pow_succ', one_div_pow]; ring
    have hs_sq : Summable (fun w : ℕ => (w : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ w)) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have hshift : (∑' w : ℕ, (w : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ w)) = 6 := by
      have h0 := hs_sq.tsum_eq_zero_add
      have hsplit : (fun w : ℕ => ((w + 1 : ℕ) : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ (w + 1))) =
          fun w : ℕ => (1 / 2 : ℝ) * ((w : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ w)) +
            ((1 / 2 : ℝ) * (2 * ((w : ℝ) * ((1 / 2 : ℝ) ^ w))) + (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ w)) :=
        funext fun w => by rw [Nat.cast_add, Nat.cast_one, pow_succ']; ring
      have ha := hs_sq.mul_left (1 / 2 : ℝ)
      have hs1_half : Summable (fun w : ℕ => (w : ℝ) * ((1 / 2 : ℝ) ^ w)) := by
        simpa only [pow_one] using
          summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
      have hb := (hs1_half.mul_left 2).mul_left (1 / 2 : ℝ)
      have hc := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
      rw [show ((0 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 0 = 0 by norm_num, zero_add, hsplit,
        ha.tsum_add (hb.add hc), hb.tsum_add hc, tsum_mul_left, tsum_mul_left, tsum_mul_left,
        tsum_mul_left,
        tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1),
        tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)] at h0
      linarith
    rw [hterm, tsum_mul_left, hshift]; norm_num
  have hvar : (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((w : ℝ) - 1) ^ 2) = 2 := by
    have hsplit : (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((w : ℝ) - 1) ^ 2) =
        fun w : ℕ => (((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ) ^ 2 -
          2 * (((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ))) +
          (1 : ℝ) / (2 : ℝ) ^ (w + 1) := funext fun w => by ring
    have hs2 : Summable (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ) ^ 2) := by
      have heq : (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ) ^ 2) =
          fun w : ℕ => (1 / 2 : ℝ) * ((w : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ w)) := funext fun w => by
        rw [pow_succ', one_div_pow]; ring
      rw [heq]; exact (summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
    have hs1 : Summable (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ)) := by
      have heq : (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ)) =
          fun w : ℕ => (1 / 2 : ℝ) * ((w : ℝ) * ((1 / 2 : ℝ) ^ w)) := funext fun w => by
        rw [pow_succ', one_div_pow]; ring
      have hs1_half : Summable (fun w : ℕ => (w : ℝ) * ((1 / 2 : ℝ) ^ w)) := by
        simpa only [pow_one] using
          summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
      rw [heq]; exact hs1_half.mul_left _
    have hs0 : Summable (fun w : ℕ => (1 : ℝ) / (2 : ℝ) ^ (w + 1)) := by
      have heq : (fun w : ℕ => (1 : ℝ) / (2 : ℝ) ^ (w + 1)) =
          fun w : ℕ => (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ w) := funext fun w => by
        rw [pow_succ', one_div_pow]; ring
      rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
    rw [hsplit, (hs2.sub (hs1.mul_left 2)).tsum_add hs0, hs2.tsum_sub (hs1.mul_left 2),
      tsum_mul_left, hsq, hm1.2.2, hm1.1]
    norm_num
  refine ⟨htrunc, hm1.2.2, hsq, hvar, ?_⟩
  intro p hp3 r A hA hAr ks r0
  have hks := kLo_spec hp3 hA hAr
  have hr0_gt : 1 / 2 < r0 := (lt_div_iff₀ hA).mpr (by linarith [hks.2.2.1])
  have hr0_le : r0 ≤ 1 := (div_le_one hA).mpr hks.2.1
  have hlog := (downward_overshoot_brackets hA hAr).2.2 p hp3
  exact ⟨hr0_gt, hr0_le, fun w => by dsimp [r0]; rw [pow_add, ← div_div, div_right_comm], hlog.1, hlog.2⟩

end PostTaoBridge.OddCWienerHopfBase

/- APAF Bioinformatics | OddCWienerHopfBase.lean | Approved | 2026-12-28 -/
