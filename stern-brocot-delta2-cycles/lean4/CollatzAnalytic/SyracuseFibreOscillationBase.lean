/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracusePrimitiveCharactersBase
import CollatzAnalytic.KrasikovFeketeSupermultBase
import Mathlib.Tactic

/-!
# Syracuse Three-Element Fibre Oscillation and Universal All-`k` Limit (`SB #753` Pillar 3b)

Unconditional, non-closing (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`)
formalisation of the three-element fibre oscillation bound, exact finite-`M` `k = 1` formula,
mod-`9` martingale average floor for `k ≥ 2`, and the universal all-`k` fibre-oscillation limit
strictly exceeding `2 / (1 + 2^{-α}) > 1`.
Zero `sorry`, zero `native_decide`, zero `maxHeartbeats`, zero `MeasureTheory`, zero `Padic`.
-/

namespace CollatzAnalytic

open Finset Filter Topology
open scoped BigOperators
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase

/-! ## Section 1: Definitions -/

/-- Exact `k = 1` maximum normalised Syracuse density `s_{2b}(α) = h_1(2)`. -/
noncomputable def syracuseMaxRowSumS2b (α : ℝ) : ℝ :=
  let z := (2 : ℝ) ^ (-α); 3 * (1 - z) * (1 + z ^ 2) / (1 - z ^ 6)
/-- Exact mod-`9` martingale average floor on `r ≡ 8 (mod 9)` for all `k ≥ 2`. -/
noncomputable def syracuseMod9LowerBound (α : ℝ) : ℝ :=
  let z := (2 : ℝ) ^ (-α); 6 * (1 - z) * (1 + z ^ 5) / ((1 + z) * (1 - z ^ 6))
/-- Normalised `k`-step Syracuse transfer kernel `K_{k, M}(r, w)`. -/
noncomputable def syracuseStepKernel (k M : ℕ) (α : ℝ) (r w : ℕ) : ℝ :=
  klLiftIter 3 1 α M (fun u => if u = w then 1 else 0) k r / (kirchhoffLamP 3 α) ^ k
/-- Fibre oscillation sum at a single state `r`. -/
private noncomputable def fibreOscAt (k M : ℕ) (α : ℝ) (r : ℕ) : ℝ :=
  ∑ w₀ ∈ coprimeModP 3 (M - 1),
    (max (syracuseStepKernel k M α r w₀) (max (syracuseStepKernel k M α r (w₀ + 3 ^ (M - 1))) (syracuseStepKernel k M α r (w₀ + 2 * 3 ^ (M - 1)))) -
     min (syracuseStepKernel k M α r w₀) (min (syracuseStepKernel k M α r (w₀ + 3 ^ (M - 1))) (syracuseStepKernel k M α r (w₀ + 2 * 3 ^ (M - 1)))))
/-- Three-element fibre oscillation `Θ_k(M, α)` over `coprimeModP 3 (M + k)`. -/
noncomputable def syracuseFibreOscTheta (k M : ℕ) (α : ℝ) : ℝ :=
  if h : (coprimeModP 3 (M + k)).Nonempty then Finset.sup' (coprimeModP 3 (M + k)) h (fibreOscAt k M α) else 0
/-- Safe `sup'` of `normalizedSyracuseDensity 3 1 α k` over `coprimeModP 3 (1 + k)`. -/
noncomputable def maxSyracuseDensity (k : ℕ) (α : ℝ) : ℝ :=
  if h : (coprimeModP 3 (1 + k)).Nonempty then (coprimeModP 3 (1 + k)).sup' h (normalizedSyracuseDensity 3 1 α k) else 0

lemma syracuseFibreOscTheta_eq_sup' {k M : ℕ} (hk : 1 ≤ M + k) (α : ℝ) :
    syracuseFibreOscTheta k M α =
      Finset.sup' (coprimeModP 3 (M + k)) (coprimeModP_nonempty (by decide) hk) (fun r => ∑ w₀ ∈ coprimeModP 3 (M - 1),
        (max (syracuseStepKernel k M α r w₀) (max (syracuseStepKernel k M α r (w₀ + 3 ^ (M - 1))) (syracuseStepKernel k M α r (w₀ + 2 * 3 ^ (M - 1)))) -
         min (syracuseStepKernel k M α r w₀) (min (syracuseStepKernel k M α r (w₀ + 3 ^ (M - 1))) (syracuseStepKernel k M α r (w₀ + 2 * 3 ^ (M - 1)))))) :=
  dite_eq_left (coprimeModP_nonempty (by decide) hk)

lemma maxSyracuseDensity_eq_sup' (k : ℕ) (α : ℝ) :
    maxSyracuseDensity k α = (coprimeModP 3 (1 + k)).sup' (coprimeModP_nonempty (by decide) (by omega)) (normalizedSyracuseDensity 3 1 α k) :=
  dite_eq_left (coprimeModP_nonempty (by decide) (by omega))

/-! ## Section 2: Three-Element Fibre Oscillation Bounds -/

/-- Exact three-element positive-part sum bound and zero-sum oscillation bound with tightness. -/
theorem three_elem_fibre_oscillation_exact :
    (∀ a₀ a₁ a₂ B : ℝ, a₀ + a₁ + a₂ = 0 → |a₀| ≤ B → |a₁| ≤ B → |a₂| ≤ B → max a₀ 0 + max a₁ 0 + max a₂ 0 ≤ B) ∧
    (∀ c₀ c₁ c₂ a₀ a₁ a₂ B : ℝ, 0 ≤ B → a₀ + a₁ + a₂ = 0 → |a₀| ≤ B → |a₁| ≤ B → |a₂| ≤ B →
      |c₀ * a₀ + c₁ * a₁ + c₂ * a₂| ≤ (max c₀ (max c₁ c₂) - min c₀ (min c₁ c₂)) * B) ∧
    (∀ c₀ c₁ c₂ : ℝ, c₀ ≥ c₁ → c₁ ≥ c₂ → |c₀ * 1 + c₁ * 0 + c₂ * (-1)| = (max c₀ (max c₁ c₂) - min c₀ (min c₁ c₂)) * 1) := by
  have hpos : ∀ a₀ a₁ a₂ B : ℝ, a₀ + a₁ + a₂ = 0 → |a₀| ≤ B → |a₁| ≤ B → |a₂| ≤ B → max a₀ 0 + max a₁ 0 + max a₂ 0 ≤ B :=
    fun _ _ _ _ hs h0 h1 h2 => by rw [abs_le] at h0 h1 h2; simp only [max_def]; split_ifs <;> linarith
  have hside : ∀ c₀ c₁ c₂ a₀ a₁ a₂ B : ℝ, a₀ + a₁ + a₂ = 0 → |a₀| ≤ B → |a₁| ≤ B → |a₂| ≤ B →
      c₀ * a₀ + c₁ * a₁ + c₂ * a₂ ≤ (max c₀ (max c₁ c₂) - min c₀ (min c₁ c₂)) * B := fun c₀ c₁ c₂ a₀ a₁ a₂ B hs h0 h1 h2 => by
    set cm := min c₀ (min c₁ c₂); set cM := max c₀ (max c₁ c₂)
    have hpa : ∀ c a : ℝ, cm ≤ c → c ≤ cM → (c - cm) * a ≤ (cM - cm) * max a 0 := fun c a hl hh => by
      by_cases ha : 0 ≤ a
      · rw [max_eq_left ha]; exact mul_le_mul_of_nonneg_right (by linarith) ha
      · rw [max_eq_right (by linarith), mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hcM_ge : 0 ≤ cM - cm := by linarith [show cm ≤ c₀ from min_le_left _ _, show c₀ ≤ cM from le_max_left _ _]
    rw [show c₀ * a₀ + c₁ * a₁ + c₂ * a₂ = (c₀ - cm) * a₀ + (c₁ - cm) * a₁ + (c₂ - cm) * a₂ by linear_combination cm * hs]
    have hp := mul_le_mul_of_nonneg_left (hpos a₀ a₁ a₂ B hs h0 h1 h2) hcM_ge
    linarith [hpa c₀ a₀ (min_le_left _ _) (le_max_left _ _),
      hpa c₁ a₁ (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans (le_max_left _ _) (le_max_right _ _)),
      hpa c₂ a₂ (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))]
  exact ⟨hpos, fun c₀ c₁ c₂ a₀ a₁ a₂ B _ hs h0 h1 h2 => abs_le.mpr
      ⟨by linarith [hside c₀ c₁ c₂ (-a₀) (-a₁) (-a₂) B (by linarith) (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])], hside c₀ c₁ c₂ a₀ a₁ a₂ B hs h0 h1 h2⟩,
    fun c₀ c₁ c₂ h01 h12 => by rw [max_eq_left h12, max_eq_left h01, min_eq_right h12, min_eq_right (le_trans h12 h01), show c₀ * 1 + c₁ * 0 + c₂ * (-1) = c₀ - c₂ by ring, mul_one, abs_of_nonneg (by linarith)]⟩

/-! ## Section 3: Algebraic Solvers and Mod-`3^k` Transfer Helpers -/

private lemma two_rpow_neg_bounds {α : ℝ} (hα : 0 < α) :
    0 < (2 : ℝ) ^ (-α) ∧ (2 : ℝ) ^ (-α) < 1 :=
  ⟨Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩

private lemma solve_two_cycle (z A s1 s2 : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (h1 : s1 = z * s2) (h2 : s2 = 2 * (1 - z) * A + z * s1) :
    s2 = A * (2 / (1 + z)) ∧ s1 = A * (2 * z / (1 + z)) := by
  have h1mz : 1 - z ≠ 0 := by linarith
  have h1pz : 1 + z ≠ 0 := by linarith
  have hfac : (1 - z) * ((1 + z) * s2 - 2 * A) = 0 := by linear_combination h2 + z * h1
  have hsub : (1 + z) * s2 = 2 * A := by linarith [(mul_eq_zero.mp hfac).resolve_left h1mz]
  have hs2 : s2 = A * (2 / (1 + z)) := by field_simp [h1pz]; linarith
  exact ⟨hs2, by rw [h1, hs2]; ring⟩

private lemma solve_six_cycle (z a b f8 f7 f5 f1 f2 f4 : ℝ)
    (e8 : f8 = 3 * (1 - z) * a + z * f7) (e7 : f7 = z * f5) (e5 : f5 = z * f1)
    (e1 : f1 = z * f2) (e2 : f2 = 3 * (1 - z) * b + z * f4) (e4 : f4 = z * f8) :
    (1 - z ^ 6) * f8 = 3 * (1 - z) * (a + z ^ 4 * b) := by
  linear_combination e8 + z * e7 + z ^ 2 * e5 + z ^ 3 * e1 + z ^ 4 * e2 + z ^ 5 * e4

private lemma two_mul_oddChild_modEq (k u : ℕ) : (2 : ℤ) * (oddChildModP 3 1 k u : ℤ) ≡ 3 * u + 1 [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
  have h2k : (2 : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) + 1 := by exact_mod_cast two_mul_inv2_pow_p (p := 3) (k := k) (by decide)
  have h1 : (2 : ℤ) * (oddChildModP 3 1 k u : ℤ) ≡ 2 * (((3 : ℤ) * u + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) [ZMOD ((3 ^ k : ℕ) : ℤ)] :=
    (show (oddChildModP 3 1 k u : ℤ) ≡ _ [ZMOD _] by rw [oddChildModP_cast_eq 1 (by decide : Nat.Prime 3) u (k := k)]; exact Int.mod_modEq _ _).mul_left 2
  rw [show (2 : ℤ) * (((3 : ℤ) * u + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) = ((3 : ℤ) * u + 1) * ((3 ^ k : ℕ) : ℤ) + (3 * u + 1) by rw [mul_left_comm, h2k]; ring] at h1
  exact h1.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-(3 * u + 1), by ring⟩)

private lemma half_3_div_lam3 {α : ℝ} (hα : 0 < α) : ((3 : ℝ) / 2) ^ α / kirchhoffLamP 3 α = 3 * (1 - (2 : ℝ) ^ (-α)) := by
  have h2a : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  unfold kirchhoffLamP; push_cast
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [(by linarith : (0 : ℝ) < (2 : ℝ) ^ α).ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) α).ne', (sub_pos.mpr h2a).ne']

private lemma klCycleSum_div_lam3 {k : ℕ} {α : ℝ} (hα : 0 < α) (f : ℕ → ℝ) (r : ℕ) :
    klCycleSum 3 1 k α f r / kirchhoffLamP 3 α =
      (3 * (1 - (2 : ℝ) ^ (-α)) / (1 - ((2 : ℝ) ^ (-α)) ^ Nat.totient (3 ^ k))) *
        ∑ j ∈ Finset.range (Nat.totient (3 ^ k)), ((2 : ℝ) ^ (-α)) ^ j * dualCP 3 1 k f (mul2PowP 3 k j r) := by
  unfold klCycleSum; dsimp only; set D := Nat.totient (3 ^ k)
  rw [show ((2 : ℝ) ^ (-α)) ^ D = (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring]
  have hsum : ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * (((3 : ℕ) : ℝ) / 2) ^ α * dualCP 3 1 k f (mul2PowP 3 k j r) =
      ((3 : ℝ) / 2) ^ α * ∑ j ∈ Finset.range D, ((2 : ℝ) ^ (-α)) ^ j * dualCP 3 1 k f (mul2PowP 3 k j r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    have hj_pow : ((2 : ℝ) ^ (-α)) ^ j = (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    rw [hj_pow, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num]; ring
  rw [hsum, ← half_3_div_lam3 hα]; ring

private lemma klCycleSum_two_map_3 {k : ℕ} {α : ℝ} (hα : 0 < α) {f : ℕ → ℝ} {r : ℕ} (hr : r ∈ coprimeModP 3 k) :
    klCycleSum 3 1 k α f r / kirchhoffLamP 3 α =
      3 * (1 - (2 : ℝ) ^ (-α)) * dualCP 3 1 k f r + (2 : ℝ) ^ (-α) * (klCycleSum 3 1 k α f (mul2PowP 3 k 1 r) / kirchhoffLamP 3 α) := by
  rw [klCycleSum_div_lam3 hα, klCycleSum_div_lam3 hα]; set z := (2 : ℝ) ^ (-α); set D := Nat.totient (3 ^ k)
  have hD : 1 ≤ D := Nat.totient_pos.mpr (pow_pos (by decide) k); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have hden : 1 - z ^ D ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by omega))).ne'
  have hshift : z * ∑ j ∈ Finset.range D, z ^ j * dualCP 3 1 k f (mul2PowP 3 k j (mul2PowP 3 k 1 r)) =
      ∑ j ∈ Finset.range D, z ^ (j + 1) * dualCP 3 1 k f (mul2PowP 3 k (j + 1) r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    have hm : mul2PowP 3 k j (mul2PowP 3 k 1 r) = mul2PowP 3 k (j + 1) r := by
      unfold mul2PowP; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, pow_one, pow_succ]
    rw [hm, pow_succ', mul_assoc]
  have h1 := Finset.sum_range_succ' (fun j => z ^ j * dualCP 3 1 k f (mul2PowP 3 k j r)) D
  have h2 := Finset.sum_range_succ (fun j => z ^ j * dualCP 3 1 k f (mul2PowP 3 k j r)) D
  rw [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1, pow_zero, one_mul] at h1
  rw [mul2PowP_totient (by decide) (by decide) (coprimeModP_mem_iff.mp hr).1] at h2
  have hrel : (∑ j ∈ Finset.range D, z ^ (j + 1) * dualCP 3 1 k f (mul2PowP 3 k (j + 1) r)) =
      (∑ j ∈ Finset.range D, z ^ j * dualCP 3 1 k f (mul2PowP 3 k j r)) - (1 - z ^ D) * dualCP 3 1 k f r := by linarith
  rw [mul_left_comm z, hshift, hrel]; field_simp [hden]; ring

private lemma normalized_two_map_3 {m r : ℕ} {α : ℝ} (hα : 0 < α) (hr : r ∈ coprimeModP 3 (1 + (m + 1))) :
    normalizedSyracuseDensity 3 1 α (m + 1) r =
      3 * (1 - (2 : ℝ) ^ (-α)) * dualCP 3 1 (1 + (m + 1)) (normalizedSyracuseDensity 3 1 α m) r +
        (2 : ℝ) ^ (-α) * normalizedSyracuseDensity 3 1 α (m + 1) (mul2PowP 3 (1 + (m + 1)) 1 r) := by
  have hstep : ∀ x, normalizedSyracuseDensity 3 1 α (m + 1) x = klCycleSum 3 1 (1 + (m + 1)) α (normalizedSyracuseDensity 3 1 α m) x / kirchhoffLamP 3 α := fun x => by
    unfold normalizedSyracuseDensity
    change klCycleSum 3 1 (1 + (m + 1)) α (klLiftIter 3 1 α 1 (fun _ => 1) m) x / (kirchhoffLamP 3 α) ^ (m + 1) = _
    rw [show (fun u => klLiftIter 3 1 α 1 (fun _ => 1) m u / (kirchhoffLamP 3 α) ^ m) = fun u => ((kirchhoffLamP 3 α) ^ m)⁻¹ * klLiftIter 3 1 α 1 (fun _ => 1) m u by funext u; ring,
      klCycleSum_const_mul, pow_succ]; ring
  rw [hstep r, klCycleSum_two_map_3 hα hr, ← hstep]

private lemma syracuseStepKernel_nonneg {k M : ℕ} {α : ℝ} (hα : 0 < α) (r w : ℕ) (hr : r ∈ coprimeModP 3 (M + k)) :
    0 ≤ syracuseStepKernel k M α r w :=
  div_nonneg (klLiftIter_nonneg_on (by decide) hα (fun _ _ => by split_ifs <;> norm_num) k r hr) (pow_nonneg (kirchhoffLamP_pos (by decide) hα).le k)

private lemma klLiftIter_linear_sum {p : ℕ} {c : ℤ} {α : ℝ} {k₀ : ℕ} (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∀ (k r : ℕ), klLiftIter p c α k₀ (fun u => ∑ w ∈ s, f w u) k r = ∑ w ∈ s, klLiftIter p c α k₀ (f w) k r
  | 0, _ => rfl
  | k + 1, r => by
      change klCycleSum p c (k₀ + k + 1) α (klLiftIter p c α k₀ (fun u => ∑ w ∈ s, f w u) k) r = _
      rw [klCycleSum_congr_on (fun u _ => klLiftIter_linear_sum s f k u)]; unfold klCycleSum dualCP
      have hi : ∀ j, (∑ r₀ ∈ coprimeModP p (k₀ + k + 1 - 1), if oddChildModP p c (k₀ + k + 1) r₀ = mul2PowP p (k₀ + k + 1) j r then ∑ w ∈ s, klLiftIter p c α k₀ (f w) k r₀ else 0) =
          ∑ w ∈ s, ∑ r₀ ∈ coprimeModP p (k₀ + k + 1 - 1), if oddChildModP p c (k₀ + k + 1) r₀ = mul2PowP p (k₀ + k + 1) j r then klLiftIter p c α k₀ (f w) k r₀ else 0 :=
        fun _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      simp_rw [hi, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      change _ = (1 - 2 ^ (-(Nat.totient (p ^ (k₀ + k + 1)) : ℝ) * α))⁻¹ *
        ∑ j ∈ Finset.range (Nat.totient (p ^ (k₀ + k + 1))), (2 : ℝ) ^ (-(j : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          ∑ r₀ ∈ coprimeModP p (k₀ + k + 1 - 1), if oddChildModP p c (k₀ + k + 1) r₀ = mul2PowP p (k₀ + k + 1) j r then klLiftIter p c α k₀ (f w) k r₀ else 0
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]

private lemma klLiftIter_congr_on {p : ℕ} {c : ℤ} {α : ℝ} {k₀ : ℕ} {f g : ℕ → ℝ} (hfg : ∀ u ∈ coprimeModP p k₀, f u = g u) :
    ∀ k r, r ∈ coprimeModP p (k₀ + k) → klLiftIter p c α k₀ f k r = klLiftIter p c α k₀ g k r
  | 0, r, hr => hfg r hr
  | k + 1, r, _ => klCycleSum_congr_on (fun u hu => klLiftIter_congr_on hfg k u (by simpa [show k₀ + k + 1 - 1 = k₀ + k by omega] using hu)) r

private lemma syracuseStepKernel_sum_eq_hk {k M : ℕ} {α : ℝ} (hα : 0 < α) (hM : 2 ≤ M) {r : ℕ} (hr : r ∈ coprimeModP 3 (M + k)) :
    ∑ w ∈ coprimeModP 3 M, syracuseStepKernel k M α r w = normalizedSyracuseDensity 3 1 α k (r % 3 ^ (1 + k)) := by
  unfold syracuseStepKernel; rw [← Finset.sum_div, ← klLiftIter_linear_sum,
    klLiftIter_congr_on (g := fun _ => 1) (fun u hu => by rw [Finset.sum_ite_eq, ite_eq_left hu]) k r hr]
  unfold normalizedSyracuseDensity
  rw [klLiftIter_lift_compat (p := 3) (c := 1) (α := α) (by decide) (by decide) (by decide) hα (k₀ := 1) (k₁ := M) (by decide) (by omega) (fun _ => 1) k hr]

private lemma mod_three_pow_mod_three {n m : ℕ} (hm : 1 ≤ m) : (n % 3 ^ m) % 3 = n % 3 :=
  Nat.mod_mod_of_dvd n (dvd_pow_self 3 (by omega))

private lemma coprimeModP_three_fibre_decomp (M : ℕ) (hM : 2 ≤ M) (f : ℕ → ℝ) :
    ∑ w ∈ coprimeModP 3 M, f w = ∑ w₀ ∈ coprimeModP 3 (M - 1), (f w₀ + f (w₀ + 3 ^ (M - 1)) + f (w₀ + 2 * 3 ^ (M - 1))) := by
  have hp : 3 ^ M = 3 * 3 ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
  have hd : 3 ∣ 3 ^ (M - 1) := dvd_pow_self 3 (by omega)
  have hbij : coprimeModP 3 M = (coprimeModP 3 (M - 1) ×ˢ Finset.range 3).image (fun p => p.1 + p.2 * 3 ^ (M - 1)) := by
    ext w; simp only [coprimeModP_mem_iff, Finset.mem_image, Finset.mem_product, Finset.mem_range]; constructor
    · intro ⟨hlt, hnd⟩
      exact ⟨(w % 3 ^ (M - 1), w / 3 ^ (M - 1)), ⟨⟨Nat.mod_lt _ (by positivity), by rwa [mod_three_pow_mod_three (by omega)]⟩, Nat.div_lt_of_lt_mul (by rwa [hp, mul_comm] at hlt)⟩,
        by linarith [Nat.div_add_mod w (3 ^ (M - 1))]⟩
    · rintro ⟨⟨w₀, j⟩, ⟨⟨hlt, hnd⟩, hj⟩, rfl⟩
      refine ⟨by rw [hp]; nlinarith, ?_⟩; dsimp only; rcases hd with ⟨t, ht⟩
      rw [ht, Nat.mul_comm j (3 * t), Nat.mul_assoc, Nat.add_mul_mod_self_left]; exact hnd
  rw [hbij, Finset.sum_image]
  · rw [Finset.sum_product]; exact Finset.sum_congr rfl fun _ _ => by simp [Finset.sum_range_succ, add_assoc]
  · rintro ⟨w₁, j₁⟩ h1 ⟨w₂, j₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, coprimeModP_mem_iff, Finset.mem_range] at h1 h2; dsimp only at heq
    have hq : (w₁ + j₁ * 3 ^ (M - 1)) / 3 ^ (M - 1) = (w₂ + j₂ * 3 ^ (M - 1)) / 3 ^ (M - 1) := by rw [heq]
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h1.1.1, Nat.div_eq_of_lt h2.1.1] at hq
    have hj_eq : j₁ = j₂ := by omega
    have hw_eq : w₁ = w₂ := by rw [hj_eq] at heq; omega
    exact Prod.ext hw_eq hj_eq

private lemma oddChildModP_three_inj_on {k w₁ w₂ : ℕ} (h1 : w₁ < 3 ^ (k - 1)) (h2 : w₂ < 3 ^ (k - 1)) (hk : 2 ≤ k)
    (heq : oddChildModP 3 1 k w₁ = oddChildModP 3 1 k w₂) : w₁ = w₂ := by
  have hm1 := two_mul_oddChild_modEq k w₁; rw [heq] at hm1
  have hm := hm1.symm.trans (two_mul_oddChild_modEq k w₂)
  rw [Int.modEq_iff_dvd] at hm; rcases hm with ⟨q, hq⟩
  have hpow : ((3 ^ k : ℕ) : ℤ) = 3 * ((3 ^ (k - 1) : ℕ) : ℤ) := by
    have : 3 ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    exact_mod_cast this
  rw [hpow] at hq
  have hd : (w₂ : ℤ) - (w₁ : ℤ) = ((3 ^ (k - 1) : ℕ) : ℤ) * q := by linarith
  have hpos : (0 : ℤ) < ((3 ^ (k - 1) : ℕ) : ℤ) := by positivity
  have hq0 : q = 0 := by
    have : -((3 ^ (k - 1) : ℕ) : ℤ) < (w₂ : ℤ) - (w₁ : ℤ) := by omega
    have : (w₂ : ℤ) - (w₁ : ℤ) < ((3 ^ (k - 1) : ℕ) : ℤ) := by omega
    by_contra hne; rcases lt_or_gt_of_ne hne with hn | hp <;> nlinarith
  rw [hq0, mul_zero] at hd; omega

private lemma exists_unique_mul2PowP_mod_3pow {k r s : ℕ} (hk : 1 ≤ k) (hr : r ∈ coprimeModP 3 k) (hs : s ∈ coprimeModP 3 k) :
    ∃! j : ℕ, j < Nat.totient (3 ^ k) ∧ mul2PowP 3 k j r = s := by
  set D := Nat.totient (3 ^ k)
  have hD_eq : D = 2 * 3 ^ (k - 1) := by dsimp only [D]; rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega)]; ring
  have hinj : Set.InjOn (fun j => mul2PowP 3 k j r) (Finset.range D) := fun j₁ hj₁ j₂ hj₂ heq => by
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hcop_r : Nat.Coprime r (3 ^ k) := ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by rw [Nat.dvd_iff_mod_eq_zero]; exact (coprimeModP_mem_iff.mp hr).2)).symm.pow_right k
    have hmod : 2 ^ j₁ ≡ 2 ^ j₂ [MOD 3 ^ k] := Nat.ModEq.cancel_right_of_coprime hcop_r.symm heq
    have hno_lt : ∀ a b, a < D → b < D → a < b → 2 ^ a ≡ 2 ^ b [MOD 3 ^ k] → False := fun a b ha hb hlt hm => by
      have h1 : 2 ^ (b - a) ≡ 1 [MOD 3 ^ k] := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_left a (coprime_two_pow_p (p := 3) (k := k) (by decide))).symm
        (by rw [mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]; exact hm.symm)
      have := Nat.le_of_dvd (by omega : 0 < b - a) (hD_eq ▸ (order_two_mod_three_pow k hk (b - a)).mp h1); omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno_lt j₁ j₂ hj₁ hj₂ hlt hmod
    · exact hno_lt j₂ j₁ hj₂ hj₁ hgt hmod.symm
  have himg : (Finset.range D).image (fun j => mul2PowP 3 k j r) = coprimeModP 3 k :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun _ _ => mul2PowP_mem (by decide) (by decide) hr)
      (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, card_coprimeModP_eq_totient (by decide) hk])
  rcases Finset.mem_image.mp (himg ▸ hs) with ⟨j, hj, hjeq⟩
  exact ⟨j, ⟨Finset.mem_range.mp hj, hjeq⟩, fun j' ⟨hj', hj'eq⟩ => hinj (Finset.mem_range.mpr hj') hj (by dsimp only; rw [hj'eq, hjeq])⟩

/-! ## Section 4: Exact `k = 1` Formula -/

private lemma h1_exact_values {α : ℝ} (hα : 0 < α) :
    normalizedSyracuseDensity 3 1 α 1 2 = syracuseMaxRowSumS2b α ∧ ∀ u ∈ coprimeModP 3 2, normalizedSyracuseDensity 3 1 α 1 u ≤ syracuseMaxRowSumS2b α := by
  set z : ℝ := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have hval : ∀ u ∈ coprimeModP 3 2, normalizedSyracuseDensity 3 1 α 1 u =
      (3 * (1 - z) / (1 - z ^ 6)) * ∑ j ∈ Finset.range 6, z ^ j * (if (2 ^ (j + 1) * u) % 9 = 4 ∨ (2 ^ (j + 1) * u) % 9 = 7 then 1 else 0) := fun u _ => by
    unfold normalizedSyracuseDensity; rw [pow_one]
    change klCycleSum 3 1 2 α (fun _ => 1) u / kirchhoffLamP 3 α = _
    rw [klCycleSum_div_lam3 hα, show Nat.totient (3 ^ 2) = 6 by decide]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_; congr 1; unfold dualCP mul2PowP
    rw [show coprimeModP 3 (2 - 1) = {1, 2} by decide, Finset.sum_pair (by decide), show oddChildModP 3 1 2 1 = 2 by decide, show oddChildModP 3 1 2 2 = 8 by decide,
      show (2 ^ (j + 1) * u) % 9 = (2 * ((2 ^ j * u) % 9)) % 9 by rw [pow_succ', mul_assoc]; omega]
    have : (2 ^ j * u) % 9 < 9 := Nat.mod_lt _ (by decide); interval_cases ((2 ^ j * u) % 9) <;> norm_num
  refine ⟨by rw [hval 2 (by decide)]; unfold syracuseMaxRowSumS2b; dsimp only; simp [Finset.sum_range_succ]; ring, fun u hu => by
    rw [hval u hu]; unfold syracuseMaxRowSumS2b; dsimp only
    have hmem : u ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by rw [show ({1, 2, 4, 5, 7, 8} : Finset ℕ) = coprimeModP 3 2 by decide]; exact hu
    have hle : ∑ j ∈ Finset.range 6, z ^ j * (if (2 ^ (j + 1) * u) % 9 = 4 ∨ (2 ^ (j + 1) * u) % 9 = 7 then 1 else 0) ≤ 1 + z ^ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Finset.sum_range_succ] <;> nlinarith [pow_pos hz0 2, pow_le_pow_of_le_one hz0.le hz1.le (by decide : 2 ≤ 4)]
    have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg (by linarith) (by linarith [pow_lt_one₀ hz0.le hz1 (by decide : 6 ≠ 0)]) : 0 ≤ 3 * (1 - z) / (1 - z ^ 6))
    linarith [show 3 * (1 - z) / (1 - z ^ 6) * (1 + z ^ 2) = 3 * (1 - z) * (1 + z ^ 2) / (1 - z ^ 6) by ring]⟩

/-- Exact finite-`M` `k = 1` fibre-oscillation identity for all `M ≥ 2` and `α > 0`. -/
theorem k1_exact_finite_M_oscillation (M : ℕ) (hM : 2 ≤ M) {α : ℝ} (hα : 0 < α) :
    let z := (2 : ℝ) ^ (-α); let n := 2 * 3 ^ (M - 1)
    syracuseFibreOscTheta 1 M α = ((1 - z ^ (2 * n)) / (1 + z ^ n + z ^ (2 * n))) * syracuseMaxRowSumS2b α := by
  dsimp only; set z : ℝ := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set n : ℕ := 2 * 3 ^ (M - 1); set D : ℕ := Nat.totient (3 ^ (M + 1))
  have hphiM : Nat.totient (3 ^ M) = n := by dsimp only [n]; rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < M)]; ring
  have hD_eq : D = 3 * n := by dsimp only [D, n]; rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < M + 1), show M + 1 - 1 = (M - 1) + 1 by omega, pow_succ']; ring
  have hpowM : 3 ^ M = 3 * 3 ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
  have h2n_mod : 2 ^ n % 3 ^ M = 1 := by
    have h : 2 ^ Nat.totient (3 ^ M) ≡ 1 [MOD 3 ^ M] := Nat.ModEq.pow_totient (coprime_two_pow_p (p := 3) (k := M) (by decide))
    rw [hphiM] at h; simpa [Nat.ModEq, Nat.mod_eq_of_lt (by have := Nat.one_lt_pow (by omega : M ≠ 0) (by decide : 1 < 3); omega : 1 < 3 ^ M)] using h
  have hfib_osc : ∀ r ∈ coprimeModP 3 (M + 1), fibreOscAt 1 M α r = ((1 - z ^ (2 * n)) / (1 + z ^ n + z ^ (2 * n))) * normalizedSyracuseDensity 3 1 α 1 (r % 9) := fun r hr => by
    have hks : ∀ w ∈ coprimeModP 3 M, ∃ j < D, mul2PowP 3 (M + 1) j r = oddChildModP 3 1 (M + 1) w ∧ syracuseStepKernel 1 M α r w = (3 * (1 - z) / (1 - z ^ D)) * z ^ j := fun w hw => by
      have hw_child := oddChildModP_mem (p := 3) (c := 1) (k := M + 1) (r₀ := w) (by decide) (by decide) (by decide) (by omega)
      rcases exists_unique_mul2PowP_mod_3pow (by omega : 1 ≤ M + 1) hr hw_child with ⟨j, ⟨hj, hje⟩, hju⟩
      refine ⟨j, hj, hje, ?_⟩; unfold syracuseStepKernel; rw [pow_one]
      change klCycleSum 3 1 (M + 1) α (fun u => if u = w then 1 else 0) r / kirchhoffLamP 3 α = _
      rw [klCycleSum_div_lam3 hα]; congr 1
      have hd : ∀ s, dualCP 3 1 (M + 1) (fun u => if u = w then 1 else 0) s = if oddChildModP 3 1 (M + 1) w = s then 1 else 0 := fun s => by
        unfold dualCP; rw [show M + 1 - 1 = M by omega]
        have hstep : ∀ r₀ ∈ coprimeModP 3 M, (if oddChildModP 3 1 (M + 1) r₀ = s then (if r₀ = w then (1 : ℝ) else 0) else 0) =
            if r₀ = w then (if oddChildModP 3 1 (M + 1) w = s then (1 : ℝ) else 0) else 0 := fun r₀ _ => by by_cases h : r₀ = w <;> simp [h]
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq', ite_eq_left hw]
      have ht : ∀ i ∈ Finset.range D, z ^ i * dualCP 3 1 (M + 1) (fun u => if u = w then 1 else 0) (mul2PowP 3 (M + 1) i r) = if i = j then z ^ j else 0 := fun i hi => by
        rw [hd]; by_cases hij : i = j
        · subst hij; simp [hje]
        · have hne : oddChildModP 3 1 (M + 1) w ≠ mul2PowP 3 (M + 1) i r := fun h => hij (hju i ⟨Finset.mem_range.mp hi, h.symm⟩); simp [hij, hne]
      rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hj)]
    have hterm : ∀ w₀ ∈ coprimeModP 3 (M - 1),
        max (syracuseStepKernel 1 M α r w₀) (max (syracuseStepKernel 1 M α r (w₀ + 3 ^ (M - 1))) (syracuseStepKernel 1 M α r (w₀ + 2 * 3 ^ (M - 1)))) -
        min (syracuseStepKernel 1 M α r w₀) (min (syracuseStepKernel 1 M α r (w₀ + 3 ^ (M - 1))) (syracuseStepKernel 1 M α r (w₀ + 2 * 3 ^ (M - 1)))) =
        ((1 - z ^ (2 * n)) / (1 + z ^ n + z ^ (2 * n))) * (syracuseStepKernel 1 M α r w₀ + syracuseStepKernel 1 M α r (w₀ + 3 ^ (M - 1)) + syracuseStepKernel 1 M α r (w₀ + 2 * 3 ^ (M - 1))) := fun w₀ hw₀ => by
      have hw_mem : ∀ c < 3, w₀ + c * 3 ^ (M - 1) ∈ coprimeModP 3 M := fun c hc => by
        rcases coprimeModP_mem_iff.mp hw₀ with ⟨hlt, hnd⟩
        refine coprimeModP_mem_iff.mpr ⟨by rw [hpowM]; nlinarith, ?_⟩
        rcases dvd_pow_self 3 (by omega : M - 1 ≠ 0) with ⟨t, ht⟩
        rw [ht, Nat.mul_comm c (3 * t), Nat.mul_assoc, Nat.add_mul_mod_self_left]; exact hnd
      rcases hks w₀ (by simpa using hw_mem 0 (by decide)) with ⟨j0, hj0, he0, hk0⟩
      rcases hks (w₀ + 3 ^ (M - 1)) (by simpa using hw_mem 1 (by decide)) with ⟨j1, hj1, he1, hk1⟩
      rcases hks (w₀ + 2 * 3 ^ (M - 1)) (by simpa using hw_mem 2 (by decide)) with ⟨j2, hj2, he2, hk2⟩
      have hmod_child : ∀ c, oddChildModP 3 1 (M + 1) (w₀ + c * 3 ^ (M - 1)) % 3 ^ M = oddChildModP 3 1 (M + 1) w₀ % 3 ^ M := fun c => by
        have hdv : ((3 ^ M : ℕ) : ℤ) ∣ ((3 ^ (M + 1) : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow 3 (Nat.le_succ M)
        have hme : (2 : ℤ) * (oddChildModP 3 1 (M + 1) (w₀ + c * 3 ^ (M - 1)) : ℤ) ≡ (2 : ℤ) * (oddChildModP 3 1 (M + 1) w₀ : ℤ) [ZMOD ((3 ^ M : ℕ) : ℤ)] :=
          ((two_mul_oddChild_modEq (M + 1) _).of_dvd hdv).trans <|
            (show (3 : ℤ) * ((w₀ + c * 3 ^ (M - 1) : ℕ) : ℤ) + 1 ≡ 3 * w₀ + 1 [ZMOD ((3 ^ M : ℕ) : ℤ)] by rw [Int.modEq_iff_dvd]; exact ⟨-(c : ℤ), by push_cast [hpowM]; ring⟩).trans ((two_mul_oddChild_modEq (M + 1) w₀).of_dvd hdv).symm
        exact Nat.ModEq.cancel_left_of_coprime (coprime_two_pow_p (p := 3) (k := M) (by decide)).symm (by exact_mod_cast hme)
      have hj_mod : ∀ j c, mul2PowP 3 (M + 1) j r = oddChildModP 3 1 (M + 1) (w₀ + c * 3 ^ (M - 1)) → j % n = j0 % n := fun j c he => by
        have hmr : r % 3 ^ M ∈ coprimeModP 3 M := coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (by positivity), by rw [mod_three_pow_mod_three (by omega)]; exact (coprimeModP_mem_iff.mp hr).2⟩
        have hms : oddChildModP 3 1 (M + 1) w₀ % 3 ^ M ∈ coprimeModP 3 M := coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (by positivity), by
          rw [mod_three_pow_mod_three (by omega)]; exact (coprimeModP_mem_iff.mp (oddChildModP_mem (p := 3) (c := 1) (k := M + 1) (r₀ := w₀) (by decide) (by decide) (by decide) (by omega))).2⟩
        have hmred : ∀ i, mul2PowP 3 M (i % n) (r % 3 ^ M) = mul2PowP 3 (M + 1) i r % 3 ^ M := fun i => by
          unfold mul2PowP; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (Nat.le_succ M)), show (2 ^ (i % n) * (r % 3 ^ M)) % 3 ^ M = (2 ^ (i % n) * r) % 3 ^ M by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]]
          have h2i : (2 ^ i) % 3 ^ M = (2 ^ (i % n)) % 3 ^ M := by
            conv_lhs => rw [← Nat.div_add_mod i n, pow_add, pow_mul]
            have h1lt : 1 < 3 ^ M := Nat.one_lt_pow (by omega : M ≠ 0) (by decide : 1 < 3)
            rw [Nat.mul_mod, Nat.pow_mod, h2n_mod, one_pow, Nat.mod_eq_of_lt h1lt, one_mul, Nat.mod_mod]
          rw [Nat.mul_mod (2 ^ i) r, h2i, ← Nat.mul_mod]
        rcases exists_unique_mul2PowP_mod_3pow (by omega : 1 ≤ M) hmr hms with ⟨_, _, hu⟩
        rw [hu (j % n) ⟨hphiM ▸ Nat.mod_lt _ (by positivity), by rw [hmred, he, hmod_child c]⟩, hu (j0 % n) ⟨hphiM ▸ Nat.mod_lt _ (by positivity), by rw [hmred, he0]⟩]
      have hne : ∀ {a b ja jb}, a < 3 → b < 3 → a ≠ b → mul2PowP 3 (M + 1) ja r = oddChildModP 3 1 (M + 1) (w₀ + a * 3 ^ (M - 1)) → mul2PowP 3 (M + 1) jb r = oddChildModP 3 1 (M + 1) (w₀ + b * 3 ^ (M - 1)) → ja ≠ jb :=
        fun ha hb hab hea heb h => hab (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ (M - 1)) (Nat.add_left_cancel (oddChildModP_three_inj_on (k := M + 1) (coprimeModP_mem_iff.mp (hw_mem _ ha)).1 (coprimeModP_mem_iff.mp (hw_mem _ hb)).1 (by omega) (by rw [← hea, ← heb, h]))))
      have hne01 := hne (by decide : 0 < 3) (by decide : 1 < 3) (by decide) (by simpa using he0) (by simpa using he1)
      have hne02 := hne (by decide : 0 < 3) (by decide : 2 < 3) (by decide) (by simpa using he0) (by simpa using he2)
      have hne12 := hne (by decide : 1 < 3) (by decide : 2 < 3) (by decide) (by simpa using he1) (by simpa using he2)
      set a := j0 % n
      have hq : ∀ j, j < D → j % n = a → j = a ∨ j = a + n ∨ j = a + 2 * n := fun j hj hm => by
        have hd : j / n < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hD_eq]; exact hj); have := Nat.div_add_mod j n; interval_cases (j / n) <;> omega
      have h0q := hq j0 hj0 rfl; have h1q := hq j1 hj1 (hj_mod j1 1 (by simpa using he1)); have h2q := hq j2 hj2 (hj_mod j2 2 (by simpa using he2))
      have hpref : 0 ≤ 3 * (1 - z) / (1 - z ^ D) := div_nonneg (by linarith) (by linarith [pow_lt_one₀ hz0.le hz1 (by positivity : D ≠ 0)])
      rw [hk0, hk1, hk2, show max _ (max _ _) = (3 * (1 - z) / (1 - z ^ D)) * max (z ^ j0) (max (z ^ j1) (z ^ j2)) by simp [mul_max_of_nonneg _ _ hpref],
          show min _ (min _ _) = (3 * (1 - z) / (1 - z ^ D)) * min (z ^ j0) (min (z ^ j1) (z ^ j2)) by simp [mul_min_of_nonneg _ _ hpref], ← mul_sub]
      have hp1 : z ^ (a + n) ≤ z ^ a := by rw [pow_add]; nlinarith [pow_pos hz0 a, pow_lt_one₀ hz0.le hz1 (by positivity : n ≠ 0)]
      have hp2 : z ^ (a + 2 * n) ≤ z ^ (a + n) := by rw [show a + 2 * n = (a + n) + n by omega, pow_add]; nlinarith [pow_pos hz0 (a + n), pow_lt_one₀ hz0.le hz1 (by positivity : n ≠ 0)]
      have hperm : max (z ^ j0) (max (z ^ j1) (z ^ j2)) - min (z ^ j0) (min (z ^ j1) (z ^ j2)) = ((1 - z ^ (2 * n)) / (1 + z ^ n + z ^ (2 * n))) * (z ^ j0 + z ^ j1 + z ^ j2) := by
        rcases h0q with h0' | h0' | h0' <;> rcases h1q with h1' | h1' | h1' <;> rcases h2q with h2' | h2' | h2' <;>
          first | (exfalso; omega) | (rw [h0', h1', h2']; simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, hp1, hp2, le_trans hp2 hp1]; rw [pow_add, pow_add, div_mul_eq_mul_div, eq_div_iff (by positivity : 1 + z ^ n + z ^ (2 * n) ≠ 0)]; ring)
      rw [hperm]; ring
    unfold fibreOscAt; rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← coprimeModP_three_fibre_decomp M hM (syracuseStepKernel 1 M α r), syracuseStepKernel_sum_eq_hk hα hM hr]
    rw [show (3 ^ (1 + 1) : ℕ) = 9 by decide]
  change (if h : (coprimeModP 3 (M + 1)).Nonempty then Finset.sup' (coprimeModP 3 (M + 1)) h (fibreOscAt 1 M α) else 0) = _
  rw [dite_eq_left (coprimeModP_nonempty (by decide) (by omega : 1 ≤ M + 1))]
  have hfac : 0 ≤ (1 - z ^ (2 * n)) / (1 + z ^ n + z ^ (2 * n)) := div_nonneg (by linarith [pow_lt_one₀ hz0.le hz1 (by positivity : 2 * n ≠ 0)]) (by positivity)
  have ⟨h1_2, h1_le⟩ := h1_exact_values hα
  refine le_antisymm (Finset.sup'_le _ _ fun r hr => by rw [hfib_osc r hr]; exact mul_le_mul_of_nonneg_left (h1_le (r % 9) (coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (by decide), by have := (coprimeModP_mem_iff.mp hr).2; omega⟩)) hfac) ?_
  have h2_mem : (2 : ℕ) ∈ coprimeModP 3 (M + 1) := coprimeModP_mem_iff.mpr ⟨by have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ M + 1); norm_num at this; omega, by decide⟩
  calc _ = ((1 - z ^ (2 * n)) / (1 + z ^ n + z ^ (2 * n))) * normalizedSyracuseDensity 3 1 α 1 (2 % 9) := by rw [Nat.mod_eq_of_lt (by decide : 2 < 9), h1_2]
    _ = fibreOscAt 1 M α 2 := (hfib_osc 2 h2_mem).symm
    _ ≤ _ := Finset.le_sup' (f := fibreOscAt 1 M α) h2_mem

/-! ## Section 5: Short-Path Tail Truncation and Mod-`9` Martingale Floor -/

private noncomputable def shortStep (J L : ℕ) (α : ℝ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  3 * (1 - (2 : ℝ) ^ (-α)) * ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-α)) ^ j * dualCP 3 1 L f (mul2PowP 3 L j r)
private noncomputable def shortIter (J M : ℕ) (α : ℝ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g | k + 1 => shortStep J (M + k + 1) α (shortIter J M α g k)

private lemma dualCP_three_le {L : ℕ} (hL : 2 ≤ L) {f : ℕ → ℝ} {B : ℝ} (hf : ∀ u ∈ coprimeModP 3 (L - 1), f u ≤ B) (hB : 0 ≤ B) (s : ℕ) :
    dualCP 3 1 L f s ≤ B := by
  unfold dualCP; by_cases hex : ∃ r₀ ∈ coprimeModP 3 (L - 1), oddChildModP 3 1 L r₀ = s
  · rcases hex with ⟨r₀, hr₀, hre⟩
    have ht : ∀ r ∈ coprimeModP 3 (L - 1), (if oddChildModP 3 1 L r = s then f r else 0) = if r = r₀ then f r₀ else 0 := fun r hr => by
      by_cases h : r = r₀
      · subst h; simp [hre]
      · have hne : oddChildModP 3 1 L r ≠ s := fun he => h (oddChildModP_three_inj_on (coprimeModP_mem_iff.mp hr).1 (coprimeModP_mem_iff.mp hr₀).1 hL (he.trans hre.symm)); simp [h, hne]
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left hr₀]; exact hf r₀ hr₀
  · push Not at hex; rw [Finset.sum_eq_zero fun r hr => ite_eq_right (hex r hr)]; exact hB

private lemma geom_eq_div {z : ℝ} (hz1 : z < 1) (m : ℕ) : ∑ j ∈ Finset.range m, z ^ j = (1 - z ^ m) / (1 - z) := by
  rw [geom_sum_eq hz1.ne m]; field_simp [(by linarith : 1 - z ≠ 0), (by linarith : z - 1 ≠ 0)]; ring

private lemma shortStep_tail_le {J L : ℕ} (hL : 2 ≤ L) {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B) (hJD : J < Nat.totient (3 ^ L)) {f : ℕ → ℝ}
    (hfB : ∀ u ∈ coprimeModP 3 (L - 1), f u ≤ B) (r : ℕ) :
    klCycleSum 3 1 L α f r / kirchhoffLamP 3 α - shortStep J L α f r ≤ 3 * B * ((2 : ℝ) ^ (-α)) ^ (J + 1) := by
  set z := (2 : ℝ) ^ (-α); set D := Nat.totient (3 ^ L); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have h1z : 0 < 1 - z := by linarith
  have h1zD : 0 < 1 - z ^ D := by linarith [pow_lt_one₀ hz0.le hz1 (by omega : D ≠ 0)]
  have hsub : Finset.range (J + 1) ⊆ Finset.range D := Finset.range_mono (by omega)
  let c : ℕ → ℝ := fun j => z ^ j * dualCP 3 1 L f (mul2PowP 3 L j r)
  have hcB : ∀ j, c j ≤ z ^ j * B := fun _ => mul_le_mul_of_nonneg_left (dualCP_three_le hL hfB hB _) (by positivity)
  rw [klCycleSum_div_lam3 hα]; unfold shortStep
  change 3 * (1 - z) / (1 - z ^ D) * ∑ j ∈ Finset.range D, c j - 3 * (1 - z) * ∑ j ∈ Finset.range (J + 1), c j ≤ _
  have hsplit : 3 * (1 - z) / (1 - z ^ D) * ∑ j ∈ Finset.range D, c j - 3 * (1 - z) * ∑ j ∈ Finset.range (J + 1), c j =
      (3 * (1 - z) / (1 - z ^ D)) * (z ^ D * (∑ j ∈ Finset.range (J + 1), c j) + ∑ j ∈ (Finset.range D) \ (Finset.range (J + 1)), c j) := by
    rw [show ∑ j ∈ Finset.range D, c j = (∑ j ∈ Finset.range (J + 1), c j) + ∑ j ∈ (Finset.range D) \ (Finset.range (J + 1)), c j from (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)]
    field_simp [h1zD.ne']; ring
  have hA : ∑ j ∈ Finset.range (J + 1), c j ≤ (1 - z ^ (J + 1)) / (1 - z) * B := by
    calc _ ≤ ∑ j ∈ Finset.range (J + 1), z ^ j * B := Finset.sum_le_sum fun j _ => hcB j
      _ = _ := by rw [← Finset.sum_mul, geom_eq_div hz1 (J + 1)]
  have hT : ∑ j ∈ (Finset.range D) \ (Finset.range (J + 1)), c j ≤ (z ^ (J + 1) - z ^ D) / (1 - z) * B := by
    calc _ ≤ ∑ j ∈ (Finset.range D) \ (Finset.range (J + 1)), z ^ j * B := Finset.sum_le_sum fun j _ => hcB j
      _ = ((∑ j ∈ Finset.range D, z ^ j) - ∑ j ∈ Finset.range (J + 1), z ^ j) * B := by rw [← Finset.sum_mul, Finset.sum_sdiff_eq_sub hsub]
      _ = _ := by rw [geom_eq_div hz1 D, geom_eq_div hz1 (J + 1)]; ring
  rw [hsplit]
  calc _ ≤ (3 * (1 - z) / (1 - z ^ D)) * (z ^ D * ((1 - z ^ (J + 1)) / (1 - z) * B) + (z ^ (J + 1) - z ^ D) / (1 - z) * B) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) hT) (div_nonneg (by linarith) h1zD.le)
    _ = 3 * B * z ^ (J + 1) := by field_simp [h1zD.ne', h1z.ne']; ring

private lemma iter_sub_shortIter_le {J M k : ℕ} {α : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hJD : J < Nat.totient (3 ^ (M + 1))) {g : ℕ → ℝ}
    (hg1 : ∀ u ∈ coprimeModP 3 M, g u ≤ 1) :
    ∀ r ∈ coprimeModP 3 (M + k), klLiftIter 3 1 α M g k r / (kirchhoffLamP 3 α) ^ k - shortIter J M α g k r ≤ (k : ℝ) * (3 : ℝ) ^ k * ((2 : ℝ) ^ (-α)) ^ (J + 1) := by
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have hsup : ∀ m u, u ∈ coprimeModP 3 (M + m) → klLiftIter 3 1 α M g m u / (kirchhoffLamP 3 α) ^ m ≤ (3 : ℝ) ^ m := fun m => by
    induction m with | zero => intro u hu; simpa [klLiftIter] using hg1 u hu | succ m ihm =>
      intro u _
      change klCycleSum 3 1 (M + m + 1) α (klLiftIter 3 1 α M g m) u / (kirchhoffLamP 3 α) ^ (m + 1) ≤ _
      rw [show klCycleSum 3 1 (M + m + 1) α (klLiftIter 3 1 α M g m) u / (kirchhoffLamP 3 α) ^ (m + 1) =
          klCycleSum 3 1 (M + m + 1) α (fun v => ((kirchhoffLamP 3 α) ^ m)⁻¹ * klLiftIter 3 1 α M g m v) u / kirchhoffLamP 3 α by rw [klCycleSum_const_mul, pow_succ]; ring, klCycleSum_div_lam3 hα]
      set D := Nat.totient (3 ^ (M + m + 1))
      have hD_pos : 0 < D := Nat.totient_pos.mpr (pow_pos (by decide : 0 < 3) (M + m + 1))
      have h1zD : 0 < 1 - ((2 : ℝ) ^ (-α)) ^ D := by linarith [pow_lt_one₀ hz0.le hz1 hD_pos.ne']
      calc _ ≤ (3 * (1 - (2 : ℝ) ^ (-α)) / (1 - ((2 : ℝ) ^ (-α)) ^ D)) * ∑ j ∈ Finset.range D, ((2 : ℝ) ^ (-α)) ^ j * (3 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (dualCP_three_le (by omega) (fun v hv => by simpa [div_eq_inv_mul] using ihm v (by simpa [show M + m + 1 - 1 = M + m by omega] using hv)) (by positivity) _) (by positivity)) (div_nonneg (by linarith) h1zD.le)
        _ = (3 : ℝ) ^ (m + 1) := by rw [← Finset.sum_mul, geom_eq_div hz1 D]; field_simp [h1zD.ne', (by linarith : 1 - (2 : ℝ) ^ (-α) ≠ 0)]; ring
  induction k with | zero => intro _ _; simp [klLiftIter, shortIter] | succ k ihk =>
    intro r _; set T_k : ℕ → ℝ := fun v => klLiftIter 3 1 α M g k v / (kirchhoffLamP 3 α) ^ k
    have hJDk : J < Nat.totient (3 ^ (M + k + 1)) := lt_of_lt_of_le hJD (by rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega), Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega)]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)))
    rw [show klLiftIter 3 1 α M g (k + 1) r / (kirchhoffLamP 3 α) ^ (k + 1) = klCycleSum 3 1 (M + k + 1) α T_k r / kirchhoffLamP 3 α by
      change klCycleSum 3 1 (M + k + 1) α (klLiftIter 3 1 α M g k) r / (kirchhoffLamP 3 α) ^ (k + 1) = _
      rw [show T_k = fun v => ((kirchhoffLamP 3 α) ^ k)⁻¹ * klLiftIter 3 1 α M g k v by funext v; dsimp only [T_k]; ring, klCycleSum_const_mul, pow_succ]; ring]
    change _ - shortStep J (M + k + 1) α (shortIter J M α g k) r ≤ _
    have htail := shortStep_tail_le (J := J) (L := M + k + 1) (by omega) hα (by positivity) hJDk (fun v hv => hsup k v (by simpa [show M + k + 1 - 1 = M + k by omega] using hv)) r
    have hlin : shortStep J (M + k + 1) α T_k r - shortStep J (M + k + 1) α (shortIter J M α g k) r ≤ 3 * ((k : ℝ) * (3 : ℝ) ^ k * ((2 : ℝ) ^ (-α)) ^ (J + 1)) := by
      unfold shortStep; set z := (2 : ℝ) ^ (-α); rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hsub_d : ∀ j, dualCP 3 1 (M + k + 1) T_k (mul2PowP 3 (M + k + 1) j r) - dualCP 3 1 (M + k + 1) (shortIter J M α g k) (mul2PowP 3 (M + k + 1) j r) =
          dualCP 3 1 (M + k + 1) (fun v => T_k v - shortIter J M α g k v) (mul2PowP 3 (M + k + 1) j r) := fun _ => by
        unfold dualCP; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      have hsub_sum : ∑ j ∈ Finset.range (J + 1), (z ^ j * dualCP 3 1 (M + k + 1) T_k (mul2PowP 3 (M + k + 1) j r) - z ^ j * dualCP 3 1 (M + k + 1) (shortIter J M α g k) (mul2PowP 3 (M + k + 1) j r)) ≤
          (∑ j ∈ Finset.range (J + 1), z ^ j) * ((k : ℝ) * (3 : ℝ) ^ k * z ^ (J + 1)) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ => ?_; rw [← mul_sub, hsub_d j]
        exact mul_le_mul_of_nonneg_left (dualCP_three_le (by omega) (fun v hv => ihk v (by simpa [show M + k + 1 - 1 = M + k by omega] using hv)) (by positivity) _) (by positivity)
      calc 3 * (1 - z) * _ ≤ 3 * (1 - z) * ((∑ j ∈ Finset.range (J + 1), z ^ j) * ((k : ℝ) * (3 : ℝ) ^ k * z ^ (J + 1))) := mul_le_mul_of_nonneg_left hsub_sum (by linarith)
        _ ≤ 3 * (1 - z) * ((1 / (1 - z)) * ((k : ℝ) * (3 : ℝ) ^ k * z ^ (J + 1))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by rw [geom_eq_div hz1]; exact div_le_div_of_nonneg_right (by linarith [pow_pos hz0 (J + 1)]) (by linarith)) (by positivity)) (by linarith)
        _ = _ := by field_simp [(by linarith : 1 - z ≠ 0)]
    have hcoeff : ((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (-α)) ^ (J + 1) =
        3 * (3 : ℝ) ^ k * ((2 : ℝ) ^ (-α)) ^ (J + 1) + 3 * ((k : ℝ) * (3 : ℝ) ^ k * ((2 : ℝ) ^ (-α)) ^ (J + 1)) := by push_cast; ring
    linarith [htail, hlin, hcoeff]

private lemma shortIter_support_zero {J M k r : ℕ} {α : ℝ} (hM : 1 ≤ M) (hr : 2 ^ (k * J) * r < 3 ^ (M - 1)) :
    shortIter J M α (fun u => if 3 ^ (M - 1) ≤ u then 1 else 0) k r = 0 := by
  induction k generalizing r with | zero => simp only [shortIter]; rw [ite_eq_right (by simp at hr; omega)] | succ k ihk =>
    change shortStep J (M + k + 1) α (shortIter J M α (fun u => if 3 ^ (M - 1) ≤ u then 1 else 0) k) r = 0; unfold shortStep
    have hsum_zero : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-α)) ^ j * dualCP 3 1 (M + k + 1) (shortIter J M α (fun u => if 3 ^ (M - 1) ≤ u then 1 else 0) k) (mul2PowP 3 (M + k + 1) j r) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_; have hj_le : j ≤ J := by have := Finset.mem_range.mp hj; omega
      have h2j_lt : 2 ^ j * r < 3 ^ (M - 1) := lt_of_le_of_lt (Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide) (by nlinarith))) hr
      have h3le : 3 ^ (M - 1) ≤ 3 ^ (M + k) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 3 ^ (M + k + 1) = 3 * 3 ^ (M + k) := pow_succ' 3 (M + k)
      rw [show mul2PowP 3 (M + k + 1) j r = 2 ^ j * r from Nat.mod_eq_of_lt (by omega)]
      suffices hz : dualCP 3 1 (M + k + 1) _ (2 ^ j * r) = 0 by rw [hz, mul_zero]
      refine Finset.sum_eq_zero fun r₀ hr₀ => ?_; split_ifs with heq
      · have hr₀_lt : r₀ < 3 ^ (M + k) := by simpa [show M + k + 1 - 1 = M + k by omega] using (coprimeModP_mem_iff.mp hr₀).1
        have hm := two_mul_oddChild_modEq (M + k + 1) r₀; rw [heq] at hm
        have hnat_m : (2 * (2 ^ j * r)) % 3 ^ (M + k + 1) = (3 * r₀ + 1) % 3 ^ (M + k + 1) := by exact_mod_cast hm
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat_m
        have h2 : 2 ^ (k * J + j) ≤ 2 ^ ((k + 1) * J) := Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)
        exact ihk (calc 2 ^ (k * J) * r₀ ≤ 2 ^ (k * J) * (2 ^ j * r) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 ^ (k * J + j) * r := by rw [pow_add]; ring
          _ ≤ 2 ^ ((k + 1) * J) * r := Nat.mul_le_mul_right r h2
          _ < 3 ^ (M - 1) := hr)
      · rfl
    rw [hsum_zero, mul_zero]

private lemma mul2PowP_sum_mod_pow (L m : ℕ) (hm : 1 ≤ m) (hLm : m ≤ L) (a b : ℕ) (α : ℝ) (hb : (2 * a) % 3 ^ m = b % 3 ^ m) (hcop_a : a % 3 ≠ 0) :
    ∑ r ∈ (coprimeModP 3 L).filter (fun r => r % 3 ^ m = a % 3 ^ m), normalizedSyracuseDensity 3 1 α (L - 1) (mul2PowP 3 L 1 r) =
    ∑ r ∈ (coprimeModP 3 L).filter (fun r => r % 3 ^ m = b % 3 ^ m), normalizedSyracuseDensity 3 1 α (L - 1) r := by
  have hd : 3 ^ m ∣ 3 ^ L := Nat.pow_dvd_pow 3 hLm; have h2k : 2 * ((3 ^ L + 1) / 2) = 3 ^ L + 1 := two_mul_inv2_pow_p (p := 3) (k := L) (by decide)
  refine Finset.sum_nbij (mul2PowP 3 L 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr; simp only [Finset.mem_filter] at hr ⊢
    refine ⟨mul2PowP_mem (by decide) (by decide) hr.1, ?_⟩
    unfold mul2PowP; rw [pow_one, Nat.mod_mod_of_dvd _ hd]
    have hme : 2 * r ≡ 2 * a [MOD 3 ^ m] := Nat.ModEq.mul_left 2 hr.2
    exact hme.trans hb
  · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_coe, Finset.mem_filter, coprimeModP_mem_iff] at hr₁ hr₂; unfold mul2PowP at heq; rw [pow_one] at heq
    exact (Nat.ModEq.cancel_left_of_coprime (coprime_two_pow_p (p := 3) (k := L) (by decide)).symm heq).eq_of_lt_of_lt hr₁.1.1 hr₂.1.1
  · intro s hs; simp only [Finset.mem_coe, Finset.mem_filter] at hs; let rpre := ((3 ^ L + 1) / 2 * s) % 3 ^ L
    have hrm : rpre % 3 ^ m = a % 3 ^ m := by
      dsimp only [rpre]; rw [Nat.mod_mod_of_dvd _ hd]
      have hm1 : 2 * ((3 ^ L + 1) / 2 * s % 3 ^ m) ≡ 2 * (a % 3 ^ m) [MOD 3 ^ m] := by
        have hstep : 2 * ((3 ^ L + 1) / 2 * s % 3 ^ m) ≡ 2 * ((3 ^ L + 1) / 2 * s) [MOD 3 ^ m] := Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _)
        refine hstep.trans (Nat.ModEq.trans ?_ (Nat.ModEq.mul_left 2 (Nat.mod_modEq a _)).symm)
        rw [Nat.ModEq, ← mul_assoc, h2k, Nat.add_mul, one_mul, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd s), zero_add, Nat.mod_mod, hs.2, hb]
      exact (hm1.cancel_left_of_coprime (coprime_two_pow_p (p := 3) (k := m) (by decide)).symm).eq_of_lt_of_lt (Nat.mod_lt _ (by positivity : 0 < 3 ^ m)) (Nat.mod_lt _ (by positivity : 0 < 3 ^ m))
    have h3m : rpre % 3 = a % 3 := by have h3d : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega); rw [← Nat.mod_mod_of_dvd rpre h3d, hrm, Nat.mod_mod_of_dvd a h3d]
    exact ⟨rpre, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (by positivity), by omega⟩, hrm⟩), by
      unfold mul2PowP; dsimp only [rpre]; rw [pow_one, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, h2k, Nat.add_mul, one_mul, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hs.1).1]⟩

private lemma mod9_lower_bound_le_max_hk {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 0 < α) : syracuseMod9LowerBound α ≤ maxSyracuseDensity k α := by
  set z := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have hswap : ∀ (m : ℕ) (P : ℕ → Prop) [DecidablePred P],
      ∑ r ∈ (coprimeModP 3 (1 + (m + 1))).filter P, dualCP 3 1 (1 + (m + 1)) (normalizedSyracuseDensity 3 1 α m) r =
      ∑ u ∈ (coprimeModP 3 (1 + m)).filter (fun u => P (oddChildModP 3 1 (1 + (m + 1)) u)), normalizedSyracuseDensity 3 1 α m u := fun m _ _ => by
    unfold dualCP; rw [show 1 + (m + 1) - 1 = 1 + m by omega, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmem_c : oddChildModP 3 1 (1 + (m + 1)) u ∈ coprimeModP 3 (1 + (m + 1)) := oddChildModP_mem (p := 3) (c := 1) (k := 1 + (m + 1)) (r₀ := u) (by decide) (by decide) (by decide) (by omega)
    rw [Finset.sum_ite_eq]; simp [Finset.mem_filter, hmem_c]
  have havg_mod3 : ∀ m : ℕ, 1 ≤ m →
      (∑ r ∈ (coprimeModP 3 (1 + m)).filter (fun r => r % 3 = 2), normalizedSyracuseDensity 3 1 α m r) = ((3 ^ m : ℕ) : ℝ) * (2 / (1 + z)) ∧
      (∑ r ∈ (coprimeModP 3 (1 + m)).filter (fun r => r % 3 = 1), normalizedSyracuseDensity 3 1 α m r) = ((3 ^ m : ℕ) : ℝ) * (2 * z / (1 + z)) := fun m hm => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hc3 : ∀ u, oddChildModP 3 1 (1 + (m' + 1)) u % 3 = 2 := fun u => by
      have hz3 : (2 : ℤ) * (oddChildModP 3 1 (1 + (m' + 1)) u : ℤ) ≡ 1 [ZMOD 3] :=
        ((two_mul_oddChild_modEq (1 + (m' + 1)) u).of_dvd (by exact_mod_cast dvd_pow_self 3 (by omega) : (3 : ℤ) ∣ _)).trans (by rw [Int.modEq_iff_dvd]; exact ⟨-u, by ring⟩)
      have hn3 : (2 * oddChildModP 3 1 (1 + (m' + 1)) u) % 3 = 1 := by exact_mod_cast hz3
      omega
    have hm12 := mul2PowP_sum_mod_pow (1 + (m' + 1)) 1 (by decide) (by omega) 1 2 α (by decide) (by decide)
    have hm21 := mul2PowP_sum_mod_pow (1 + (m' + 1)) 1 (by decide) (by omega) 2 1 α (by decide) (by decide)
    simp only [Nat.add_sub_cancel_left, pow_one, Nat.mod_eq_of_lt (by decide : 1 < 3), Nat.mod_eq_of_lt (by decide : 2 < 3)] at hm12 hm21
    set S1 : ℝ := ∑ r ∈ (coprimeModP 3 (1 + (m' + 1))).filter (fun r => r % 3 = 1), normalizedSyracuseDensity 3 1 α (m' + 1) r
    set S2 : ℝ := ∑ r ∈ (coprimeModP 3 (1 + (m' + 1))).filter (fun r => r % 3 = 2), normalizedSyracuseDensity 3 1 α (m' + 1) r
    have heq1 : S1 = z * S2 := by
      dsimp only [S1, S2]; rw [Finset.sum_congr rfl fun r hr => normalized_two_map_3 hα (Finset.mem_filter.mp hr).1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hswap m' (fun r => r % 3 = 1), show (coprimeModP 3 (1 + m')).filter (fun u => oddChildModP 3 1 (1 + (m' + 1)) u % 3 = 1) = ∅ by ext u; simp [hc3 u], Finset.sum_empty, mul_zero, zero_add, hm12]
    have hcard : ((coprimeModP 3 (1 + m')).card : ℝ) = (2 / 3 : ℝ) * ((3 ^ (m' + 1) : ℕ) : ℝ) := by
      rw [card_coprimeModP_eq_totient (by decide) (by omega), Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega)]; simp only [Nat.add_sub_cancel_left]; push_cast; ring
    have heq2 : S2 = 2 * (1 - z) * ((3 ^ (m' + 1) : ℕ) : ℝ) + z * S1 := by
      dsimp only [S2, S1]; rw [Finset.sum_congr rfl fun r hr => normalized_two_map_3 hα (Finset.mem_filter.mp hr).1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hswap m' (fun r => r % 3 = 2), show (coprimeModP 3 (1 + m')).filter (fun u => oddChildModP 3 1 (1 + (m' + 1)) u % 3 = 2) = coprimeModP 3 (1 + m') by ext u; simp [hc3 u],
        normalizedSyracuseDensity_avg_eq_one (by decide) (by decide) (by decide) hα, hm21, hcard]; ring
    exact solve_two_cycle z ((3 ^ (m' + 1) : ℕ) : ℝ) S1 S2 hz0 hz1 heq1 heq2
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hc9 : ∀ u, (2 * (oddChildModP 3 1 (1 + (k' + 2)) u % 9)) % 9 = (3 * (u % 3) + 1) % 9 := fun u => by
    have hnat : (2 * oddChildModP 3 1 (1 + (k' + 2)) u) % 9 = (3 * u + 1) % 9 := by
      exact_mod_cast (two_mul_oddChild_modEq (1 + (k' + 2)) u).of_dvd (by exact_mod_cast (by simpa using Nat.pow_dvd_pow 3 (by omega : 2 ≤ 1 + (k' + 2)) : 9 ∣ 3 ^ (1 + (k' + 2))) : (9 : ℤ) ∣ _)
    omega
  set F9 : ℕ → ℝ := fun r₀ => ∑ r ∈ (coprimeModP 3 (1 + (k' + 2))).filter (fun r => r % 9 = r₀), normalizedSyracuseDensity 3 1 α (k' + 2) r
  have ⟨hA2, hA1⟩ := havg_mod3 (k' + 1) (by omega)
  have hF_step : ∀ r₀ ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ),
      F9 r₀ = 3 * (1 - z) * (if r₀ = 8 then ((3 ^ (k' + 1) : ℕ) : ℝ) * (2 / (1 + z)) else if r₀ = 2 then ((3 ^ (k' + 1) : ℕ) : ℝ) * (2 * z / (1 + z)) else 0) + z * F9 ((2 * r₀) % 9) := fun r₀ hr₀ => by
    have hm := mul2PowP_sum_mod_pow (1 + (k' + 2)) 2 (by decide) (by omega) r₀ ((2 * r₀) % 9) α
      (by simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀; rcases hr₀ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀; rcases hr₀ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hflt_eq : (coprimeModP 3 (1 + (k' + 2))).filter (fun r => r % 9 = r₀) = (coprimeModP 3 (1 + (k' + 2))).filter (fun r => r % 3 ^ 2 = r₀ % 3 ^ 2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀; rcases hr₀ with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hflt_b : (coprimeModP 3 (1 + (k' + 2))).filter (fun r => r % 3 ^ 2 = (2 * r₀) % 9 % 3 ^ 2) = (coprimeModP 3 (1 + (k' + 2))).filter (fun r => r % 9 = (2 * r₀) % 9) := by
      ext r; simp only [Finset.mem_filter]; rw [show (3 ^ 2 : ℕ) = 9 by decide, Nat.mod_mod]
    have hsum_eq : ∑ r ∈ (coprimeModP 3 (1 + (k' + 2))).filter (fun r => r % 9 = r₀), normalizedSyracuseDensity 3 1 α (k' + 2) (mul2PowP 3 (1 + (k' + 2)) 1 r) = F9 ((2 * r₀) % 9) := by
      simp only [Nat.add_sub_cancel_left] at hm; dsimp only [F9]; rw [hflt_eq, hm, hflt_b]
    have hdual_eq : ∑ u ∈ (coprimeModP 3 (1 + (k' + 1))).filter (fun u => oddChildModP 3 1 (1 + (k' + 2)) u % 9 = r₀), normalizedSyracuseDensity 3 1 α (k' + 1) u =
        if r₀ = 8 then ((3 ^ (k' + 1) : ℕ) : ℝ) * (2 / (1 + z)) else if r₀ = 2 then ((3 ^ (k' + 1) : ℕ) : ℝ) * (2 * z / (1 + z)) else 0 := by
      have h2inj : ∀ x y : ℕ, x < 9 → y < 9 → ((2 * x) % 9 = (2 * y) % 9 ↔ x = y) := fun x y hx hy =>
        ⟨fun h => by omega, fun h => by rw [h]⟩
      have hflt : (coprimeModP 3 (1 + (k' + 1))).filter (fun u => oddChildModP 3 1 (1 + (k' + 2)) u % 9 = r₀) =
          (coprimeModP 3 (1 + (k' + 1))).filter (fun u => (3 * (u % 3) + 1) % 9 = (2 * r₀) % 9) := by
        ext u; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
        have hr0_lt : r₀ < 9 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀; rcases hr₀ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [← hc9 u]; exact (h2inj _ r₀ (Nat.mod_lt _ (by decide)) hr0_lt).symm
      rw [hflt]; simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀
      have h3m_ne : ∀ target, target ≠ 1 → target ≠ 4 → target ≠ 7 → (coprimeModP 3 (1 + (k' + 1))).filter (fun u => (3 * (u % 3) + 1) % 9 = target) = ∅ := by
        intro target h1 h4 h7; ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; intro _
        have := Nat.mod_lt u (by decide : 0 < 3); interval_cases (u % 3) <;> omega
      rcases hr₀ with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h3m_ne ((2 * 1) % 9) (by decide) (by decide) (by decide)]; simp
      · rw [show (coprimeModP 3 (1 + (k' + 1))).filter (fun u => (3 * (u % 3) + 1) % 9 = (2 * 2) % 9) = (coprimeModP 3 (1 + (k' + 1))).filter (fun u => u % 3 = 1) by
          ext u; simp only [Finset.mem_filter, and_congr_right_iff]; intro _; have := Nat.mod_lt u (by decide : 0 < 3); interval_cases (u % 3) <;> decide]; simpa using hA1
      · rw [h3m_ne ((2 * 4) % 9) (by decide) (by decide) (by decide)]; simp
      · rw [show (coprimeModP 3 (1 + (k' + 1))).filter (fun u => (3 * (u % 3) + 1) % 9 = (2 * 5) % 9) = ∅ by
          ext u; simp only [Finset.mem_filter, coprimeModP_mem_iff, Finset.notMem_empty, iff_false, not_and]; intro ⟨_, hnd⟩
          have := Nat.mod_lt u (by decide : 0 < 3); interval_cases (u % 3) <;> omega]; simp
      · rw [h3m_ne ((2 * 7) % 9) (by decide) (by decide) (by decide)]; simp
      · rw [show (coprimeModP 3 (1 + (k' + 1))).filter (fun u => (3 * (u % 3) + 1) % 9 = (2 * 8) % 9) = (coprimeModP 3 (1 + (k' + 1))).filter (fun u => u % 3 = 2) by
          ext u; simp only [Finset.mem_filter, and_congr_right_iff]; intro _; have := Nat.mod_lt u (by decide : 0 < 3); interval_cases (u % 3) <;> decide]; simpa using hA2
    calc F9 r₀ = 3 * (1 - z) * ∑ r ∈ (coprimeModP 3 (1 + (k' + 2))).filter (fun r => r % 9 = r₀), dualCP 3 1 (1 + (k' + 2)) (normalizedSyracuseDensity 3 1 α (k' + 1)) r +
            z * ∑ r ∈ (coprimeModP 3 (1 + (k' + 2))).filter (fun r => r % 9 = r₀), normalizedSyracuseDensity 3 1 α (k' + 2) (mul2PowP 3 (1 + (k' + 2)) 1 r) := by
          dsimp only [F9]; rw [Finset.sum_congr rfl fun r hr => normalized_two_map_3 hα (Finset.mem_filter.mp hr).1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hsum_eq, hswap (k' + 1) (fun r => r % 9 = r₀), hdual_eq]
  have h8 : F9 8 = 3 * (1 - z) * (((3 ^ (k' + 1) : ℕ) : ℝ) * (2 / (1 + z))) + z * F9 7 := by simpa using hF_step 8 (by decide)
  have h7 : F9 7 = z * F9 5 := by simpa using hF_step 7 (by decide)
  have h5 : F9 5 = z * F9 1 := by simpa using hF_step 5 (by decide)
  have h1 : F9 1 = z * F9 2 := by simpa using hF_step 1 (by decide)
  have h2 : F9 2 = 3 * (1 - z) * (((3 ^ (k' + 1) : ℕ) : ℝ) * (2 * z / (1 + z))) + z * F9 4 := by simpa using hF_step 2 (by decide)
  have h4 : F9 4 = z * F9 8 := by simpa using hF_step 4 (by decide)
  have hF8 : F9 8 = ((3 ^ (k' + 1) : ℕ) : ℝ) * syracuseMod9LowerBound α := by
    have h1z : 1 + z ≠ 0 := by linarith
    have h1z6 : 1 - z ^ 6 ≠ 0 := by linarith [pow_lt_one₀ hz0.le hz1 (by decide : 6 ≠ 0)]
    have heq := solve_six_cycle z (((3 ^ (k' + 1) : ℕ) : ℝ) * (2 / (1 + z))) (((3 ^ (k' + 1) : ℕ) : ℝ) * (2 * z / (1 + z))) (F9 8) (F9 7) (F9 5) (F9 1) (F9 2) (F9 4) h8 h7 h5 h1 h2 h4
    unfold syracuseMod9LowerBound; dsimp only
    field_simp [h1z, h1z6] at heq
    rw [show ((3 ^ (k' + 1) : ℕ) : ℝ) * (6 * (1 - z) * (1 + z ^ 5) / ((1 + z) * (1 - z ^ 6))) =
      (((3 ^ (k' + 1) : ℕ) : ℝ) * (6 * (1 - z) * (1 + z ^ 5))) / ((1 + z) * (1 - z ^ 6)) by ring]
    exact eq_div_of_mul_eq (mul_ne_zero h1z h1z6) (by linear_combination heq)
  have hcard8 : ((coprimeModP 3 (1 + (k' + 2))).filter (fun r => r % 9 = 8)).card = 3 ^ (k' + 1) := by
    have hpow : 3 ^ (1 + (k' + 2)) = 9 * 3 ^ (k' + 1) := by rw [show 1 + (k' + 2) = 2 + (k' + 1) by omega, pow_add]; norm_num
    rw [show (coprimeModP 3 (1 + (k' + 2))).filter (fun r => r % 9 = 8) = (Finset.range (3 ^ (k' + 1))).image (fun t => 8 + 9 * t) by
      ext r; simp only [Finset.mem_filter, coprimeModP_mem_iff, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨⟨hl, _⟩, h9⟩ => ⟨r / 9, by rw [hpow] at hl; omega, by omega⟩, fun ⟨t, ht, hr⟩ => by subst hr; exact ⟨⟨by rw [hpow]; omega, by omega⟩, by omega⟩⟩,
      Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  rw [maxSyracuseDensity_eq_sup']; refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < ((3 ^ (k' + 1) : ℕ) : ℝ)); rw [← hF8]
  calc F9 8 ≤ ∑ _r ∈ (coprimeModP 3 (1 + (k' + 2))).filter (fun r => r % 9 = 8), _ := Finset.sum_le_sum fun _ hr => Finset.le_sup' _ (Finset.mem_filter.mp hr).1
    _ = _ := by rw [Finset.sum_const, hcard8, nsmul_eq_mul]

/-! ## Section 6: Universal All-`k` Fibre-Oscillation Limit Theorem -/

private lemma two_over_one_add_lt_s2b_alg (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    2 / (1 + z) < 3 * (1 - z) * (1 + z ^ 2) / (1 - z ^ 6) := by
  have h1z6 : 0 < 1 - z ^ 6 := by linarith [pow_lt_one₀ hz0.le hz1 (by decide : 6 ≠ 0)]
  rw [div_lt_div_iff₀ (by linarith : 0 < 1 + z) h1z6]
  have hfac : 3 * (1 - z) * (1 + z ^ 2) * (1 + z) - 2 * (1 - z ^ 6) =
      (1 - z ^ 2) ^ 2 * (1 + 2 * z ^ 2) := by ring
  linarith [hfac, mul_pos (sq_pos_of_pos (by nlinarith : 0 < 1 - z ^ 2)) (by positivity : 0 < 1 + 2 * z ^ 2)]

private lemma two_over_one_add_lt_mod9_alg (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    2 / (1 + z) < 6 * (1 - z) * (1 + z ^ 5) / ((1 + z) * (1 - z ^ 6)) := by
  have h1z6 : 0 < 1 - z ^ 6 := by linarith [pow_lt_one₀ hz0.le hz1 (by decide : 6 ≠ 0)]
  rw [div_lt_div_iff₀ (by linarith : 0 < 1 + z) (mul_pos (by linarith : 0 < 1 + z) h1z6)]
  have hfac : 6 * (1 - z) * (1 + z ^ 5) * (1 + z) - 2 * ((1 + z) * (1 - z ^ 6)) =
      2 * (1 + z) * (1 - z) ^ 3 * (2 + 3 * z + 3 * z ^ 2 + 2 * z ^ 3) := by ring
  linarith [hfac, mul_pos (mul_pos (by positivity : 0 < 2 * (1 + z)) (pow_pos (by linarith : 0 < 1 - z) 3))
    (by positivity : 0 < 2 + 3 * z + 3 * z ^ 2 + 2 * z ^ 3)]

/-- Universal all-`k` fibre-oscillation limit theorem strictly exceeding `2/(1+z) > 1`. -/
theorem universal_all_k_oscillation_limit_gt_one (k : ℕ) (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    (∀ M : ℕ, 2 ≤ M → syracuseFibreOscTheta k M α ≤ maxSyracuseDensity k α) ∧
    Tendsto (fun M : ℕ => syracuseFibreOscTheta k M α) atTop (nhds (maxSyracuseDensity k α)) ∧
    (k = 1 → maxSyracuseDensity 1 α = syracuseMaxRowSumS2b α ∧ 2 / (1 + (2 : ℝ) ^ (-α)) < syracuseMaxRowSumS2b α) ∧
    (2 ≤ k → syracuseMod9LowerBound α ≤ maxSyracuseDensity k α ∧ 2 / (1 + (2 : ℝ) ^ (-α)) < syracuseMod9LowerBound α) ∧
    1 < 2 / (1 + (2 : ℝ) ^ (-α)) := by
  set z := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have hle_max : ∀ M : ℕ, 2 ≤ M → syracuseFibreOscTheta k M α ≤ maxSyracuseDensity k α := fun M hM => by
    rw [syracuseFibreOscTheta_eq_sup' (by omega : 1 ≤ M + k), maxSyracuseDensity_eq_sup']
    refine Finset.sup'_le _ _ fun r hr => ?_
    have hmod_r : r % 3 ^ (1 + k) ∈ coprimeModP 3 (1 + k) := coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (by positivity), by rw [mod_three_pow_mod_three (by omega)]; exact (coprimeModP_mem_iff.mp hr).2⟩
    refine le_trans ?_ (Finset.le_sup' _ hmod_r)
    rw [← syracuseStepKernel_sum_eq_hk hα hM hr, coprimeModP_three_fibre_decomp M hM]
    refine Finset.sum_le_sum fun w₀ _ => ?_
    have h0 := syracuseStepKernel_nonneg hα r w₀ hr; have h1 := syracuseStepKernel_nonneg hα r (w₀ + 3 ^ (M - 1)) hr; have h2 := syracuseStepKernel_nonneg hα r (w₀ + 2 * 3 ^ (M - 1)) hr
    have hmx : max (syracuseStepKernel k M α r w₀) (max (syracuseStepKernel k M α r (w₀ + 3 ^ (M - 1))) (syracuseStepKernel k M α r (w₀ + 2 * 3 ^ (M - 1)))) ≤
        syracuseStepKernel k M α r w₀ + syracuseStepKernel k M α r (w₀ + 3 ^ (M - 1)) + syracuseStepKernel k M α r (w₀ + 2 * 3 ^ (M - 1)) := by
      simp only [max_le_iff]; exact ⟨by linarith only [h1, h2], by linarith only [h0, h2], by linarith only [h0, h1]⟩
    have hmn : 0 ≤ min (syracuseStepKernel k M α r w₀) (min (syracuseStepKernel k M α r (w₀ + 3 ^ (M - 1))) (syracuseStepKernel k M α r (w₀ + 2 * 3 ^ (M - 1)))) := by
      simp only [le_min_iff]; exact ⟨h0, h1, h2⟩
    exact le_trans (sub_le_self _ hmn) hmx
  have htend : Tendsto (fun M : ℕ => syracuseFibreOscTheta k M α) atTop (nhds (maxSyracuseDensity k α)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rcases Finset.exists_mem_eq_sup' (coprimeModP_nonempty (p := 3) (by decide) (by omega : 1 ≤ 1 + k)) (normalizedSyracuseDensity 3 1 α k) with ⟨u, hu_mem, hu_eq⟩
    have hmax_eq : maxSyracuseDensity k α = normalizedSyracuseDensity 3 1 α k u := by rw [maxSyracuseDensity_eq_sup', hu_eq]
    have hlim_z : Tendsto (fun J : ℕ => 2 * (k : ℝ) * (3 : ℝ) ^ k * z ^ (J + 1)) atTop (nhds 0) := by
      simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1).comp (tendsto_add_atTop_nat 1)).const_mul (2 * (k : ℝ) * (3 : ℝ) ^ k)
    rcases Metric.tendsto_atTop.mp hlim_z ε hε with ⟨J, hJ⟩
    have hJ_lt : 2 * (k : ℝ) * (3 : ℝ) ^ k * z ^ (J + 1) < ε := by
      have := hJ J le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    refine ⟨max 2 (J + 2 + k * J + u), fun M hM => ?_⟩
    have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM; have hMbig : J + 2 + k * J + u ≤ M := le_trans (le_max_right _ _) hM
    have hJD : J < Nat.totient (3 ^ (M + 1)) := by
      rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < M + 1), Nat.add_sub_cancel]
      have h3M : M < 3 ^ M := Nat.lt_pow_self (a := 3) (by decide : 1 < 3); omega
    have hu_lt : 2 ^ (k * J) * u < 3 ^ (M - 1) :=
      calc 2 ^ (k * J) * u < 2 ^ (k * J) * 3 ^ u := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self (a := 3) (by decide : 1 < 3)) (by positivity)
        _ ≤ 3 ^ (k * J) * 3 ^ u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
        _ = 3 ^ (k * J + u) := (pow_add 3 (k * J) u).symm
        _ ≤ 3 ^ (M - 1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    have hu_in : u ∈ coprimeModP 3 (M + k) := coprimeModP_mem_iff.mpr ⟨lt_of_lt_of_le (coprimeModP_mem_iff.mp hu_mem).1 (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)), (coprimeModP_mem_iff.mp hu_mem).2⟩
    let gTail : ℕ → ℝ := fun w => if 3 ^ (M - 1) ≤ w then 1 else 0
    have htail_val : klLiftIter 3 1 α M gTail k u / (kirchhoffLamP 3 α) ^ k ≤ (k : ℝ) * (3 : ℝ) ^ k * z ^ (J + 1) := by
      have hs0 := shortIter_support_zero (J := J) (M := M) (k := k) (r := u) (α := α) (by omega) hu_lt
      have hsub := iter_sub_shortIter_le (J := J) (M := M) (k := k) (α := α) (by omega) hα hJD (g := gTail) (fun _ _ => by dsimp only [gTail]; split_ifs <;> norm_num) u hu_in
      rw [show (fun u => if 3 ^ (M - 1) ≤ u then (1 : ℝ) else 0) = gTail from rfl] at hs0
      rw [hs0, sub_zero] at hsub; exact hsub
    have hsum_hi : ∑ w₀ ∈ coprimeModP 3 (M - 1), (syracuseStepKernel k M α u (w₀ + 3 ^ (M - 1)) + syracuseStepKernel k M α u (w₀ + 2 * 3 ^ (M - 1))) ≤ klLiftIter 3 1 α M gTail k u / (kirchhoffLamP 3 α) ^ k := by
      have hstep_eq : ∀ w ∈ coprimeModP 3 M, (if 3 ^ (M - 1) ≤ w then klLiftIter 3 1 α M (fun v => if v = w then (1 : ℝ) else 0) k u else 0) =
          klLiftIter 3 1 α M (fun v => if 3 ^ (M - 1) ≤ w ∧ v = w then (1 : ℝ) else 0) k u := fun w _ => by
        by_cases hw : 3 ^ (M - 1) ≤ w
        · simp [hw]
        · rw [ite_eq_right hw, klLiftIter_congr_on (g := fun _ => (0 : ℝ) * 1) (fun _ _ => by simp [hw]) k u hu_in, klLiftIter_const_mul, zero_mul]
      have hdiv_eq : ∀ w ∈ coprimeModP 3 M, (if 3 ^ (M - 1) ≤ w then klLiftIter 3 1 α M (fun v => if v = w then (1 : ℝ) else 0) k u / (kirchhoffLamP 3 α) ^ k else 0) =
          (if 3 ^ (M - 1) ≤ w then klLiftIter 3 1 α M (fun v => if v = w then (1 : ℝ) else 0) k u else 0) / (kirchhoffLamP 3 α) ^ k := fun w _ => by split_ifs <;> simp
      have hlin : ∑ w ∈ coprimeModP 3 M, (if 3 ^ (M - 1) ≤ w then syracuseStepKernel k M α u w else 0) = klLiftIter 3 1 α M gTail k u / (kirchhoffLamP 3 α) ^ k := by
        unfold syracuseStepKernel; rw [Finset.sum_congr rfl hdiv_eq, ← Finset.sum_div, Finset.sum_congr rfl hstep_eq, ← klLiftIter_linear_sum,
          klLiftIter_congr_on (g := gTail) (fun v hv => by
            have hite : ∀ w ∈ coprimeModP 3 M, (if 3 ^ (M - 1) ≤ w ∧ v = w then (1 : ℝ) else 0) = if w = v then gTail v else 0 := fun w _ => by
              dsimp only [gTail]; by_cases hw : w = v
              · subst hw; by_cases hge : 3 ^ (M - 1) ≤ w <;> simp [hge]
              · simp [hw, Ne.symm hw]
            rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq', ite_eq_left hv]) k u hu_in]
      rw [← hlin, coprimeModP_three_fibre_decomp M hM2]; refine Finset.sum_le_sum fun w₀ _ => ?_
      rw [ite_eq_left (by omega : 3 ^ (M - 1) ≤ w₀ + 3 ^ (M - 1)), ite_eq_left (by omega : 3 ^ (M - 1) ≤ w₀ + 2 * 3 ^ (M - 1))]
      have h0nn : 0 ≤ (if 3 ^ (M - 1) ≤ w₀ then syracuseStepKernel k M α u w₀ else 0) := by
        split_ifs
        · exact syracuseStepKernel_nonneg hα u w₀ hu_in
        · exact le_rfl
      linarith only [h0nn]
    have hlow : normalizedSyracuseDensity 3 1 α k u - 2 * ((k : ℝ) * (3 : ℝ) ^ k * z ^ (J + 1)) ≤ syracuseFibreOscTheta k M α := by
      have htheta_eq : syracuseFibreOscTheta k M α = Finset.sup' (coprimeModP 3 (M + k)) (coprimeModP_nonempty (by decide) (by omega : 1 ≤ M + k)) (fibreOscAt k M α) :=
        dite_eq_left (coprimeModP_nonempty (by decide) (by omega : 1 ≤ M + k))
      rw [htheta_eq]
      have htot := syracuseStepKernel_sum_eq_hk hα hM2 hu_in; rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu_mem).1, coprimeModP_three_fibre_decomp M hM2] at htot
      have hsup_ge : fibreOscAt k M α u ≤ Finset.sup' (coprimeModP 3 (M + k)) (coprimeModP_nonempty (by decide) (by omega : 1 ≤ M + k)) (fibreOscAt k M α) :=
        Finset.le_sup' (f := fibreOscAt k M α) hu_in
      have h1 : ∑ w₀ ∈ coprimeModP 3 (M - 1), (syracuseStepKernel k M α u w₀ - syracuseStepKernel k M α u (w₀ + 3 ^ (M - 1))) ≤ fibreOscAt k M α u :=
        Finset.sum_le_sum fun _ _ => sub_le_sub (le_max_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : ∑ w₀ ∈ coprimeModP 3 (M - 1), (syracuseStepKernel k M α u w₀ - syracuseStepKernel k M α u (w₀ + 3 ^ (M - 1))) =
          normalizedSyracuseDensity 3 1 α k u - ∑ w₀ ∈ coprimeModP 3 (M - 1), (2 * syracuseStepKernel k M α u (w₀ + 3 ^ (M - 1)) + syracuseStepKernel k M α u (w₀ + 2 * 3 ^ (M - 1))) := by
        rw [← htot, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h3 : ∑ w₀ ∈ coprimeModP 3 (M - 1), (2 * syracuseStepKernel k M α u (w₀ + 3 ^ (M - 1)) + syracuseStepKernel k M α u (w₀ + 2 * 3 ^ (M - 1))) ≤
          2 * ∑ w₀ ∈ coprimeModP 3 (M - 1), (syracuseStepKernel k M α u (w₀ + 3 ^ (M - 1)) + syracuseStepKernel k M α u (w₀ + 2 * 3 ^ (M - 1))) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w₀ _ => by linarith only [syracuseStepKernel_nonneg hα u (w₀ + 2 * 3 ^ (M - 1)) hu_in]
      linarith only [hsup_ge, h1, h2, h3, hsum_hi, htail_val]
    rw [Real.dist_eq, hmax_eq, abs_lt]; exact ⟨by linarith only [hlow, hJ_lt, hmax_eq], by linarith only [hle_max M hM2, hε, hmax_eq]⟩
  have hk1 : k = 1 → maxSyracuseDensity 1 α = syracuseMaxRowSumS2b α ∧ 2 / (1 + z) < syracuseMaxRowSumS2b α := fun _ =>
    ⟨by have ⟨h1_2, h1_le⟩ := h1_exact_values hα; rw [maxSyracuseDensity_eq_sup']
        exact le_antisymm (Finset.sup'_le _ _ fun u hu => h1_le u hu)
          (by rw [← h1_2]; exact Finset.le_sup' (f := normalizedSyracuseDensity 3 1 α 1) (coprimeModP_mem_iff.mpr ⟨by norm_num, by decide⟩)),
     two_over_one_add_lt_s2b_alg z hz0 hz1⟩
  have hk2_part : 2 ≤ k → syracuseMod9LowerBound α ≤ maxSyracuseDensity k α ∧ 2 / (1 + z) < syracuseMod9LowerBound α := fun hk2 =>
    ⟨mod9_lower_bound_le_max_hk hk2 hα, two_over_one_add_lt_mod9_alg z hz0 hz1⟩
  exact ⟨hle_max, htend, hk1, hk2_part, (one_lt_div (by linarith only [hz0])).mpr (by linarith only [hz1])⟩

end CollatzAnalytic

/-!
APAF Bioinformatics | SyracuseFibreOscillationBase.lean | Approved | 2026-12-31
-/
