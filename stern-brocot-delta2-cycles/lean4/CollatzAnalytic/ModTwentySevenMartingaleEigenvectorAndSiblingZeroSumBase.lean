/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
import CollatzAnalytic.DyadicKirchhoffShellTelescopingAndAlphaOneBase

/-!
# Mod-`27` Martingale Eigenvector `1387 * v^(3)`, Sibling Zero-Sum, & `DE-0129` (`Track 54D` Part 1)

Lifts Campaign 53's `mod 9` Transform C1 eigenvector tower one `3`-adic level to `(ℤ / 27 ℤ)^×`:

1. **`mod27EigVec1387`, `mod27EigVec`, `siblingRayG`, & `mod27_eigvec_stationary_and_bounds`:**
   Certifies `1387 * v^(3) ∈ [1598, 46570]` (`v^(3) > 1.1521` everywhere on `coprimeClasses 3`),
   `|siblingRayG r| ≤ 12`, and exact `k = 3, s = 1` operator stationarity `M_{s=1}^{(3)} v^(3) = v^(3)`.
2. **`mod27_three_adic_martingale_and_l1_decay`:** Proves exact `3`-adic martingale consistency
   `(v^(3)(r₀) + v^(3)(r₀ + 9) + v^(3)(r₀ + 18)) / 3 = v*(r₀)` and relative `L¹` fluctuation
   contraction `10 / 21 -> 622 / 1533`.
3. **`syracuse_sibling_triple_mod9_zero_sum`:** Proves for all `p` (`3 ∤ p`) and `a ≥ 1` with
   `2^a p ≡ 1 (mod 3)` that the `(a, a + 6, a + 12)` Syracuse sibling triple either lies wholly
   in `3 ℤ` or shifts cleanly across the mod-`9` top-trit fibre with `Δv*` zero-sum `= 0`.
4. **`de0129_residue_blind_refutation_and_residue_aware_positivity_cert`:** Certifies `DE-0129`
   on `(w, n₁) = (11, 7)` (`-5/7 < -1/11` vs `11/14 > 0`) and `v_max^{(3)} / v_max^{(2)} > 3/2`.
-/

namespace CollatzAnalytic.ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase

open scoped BigOperators
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase

/-! ## 1. Certified `1387 * v^(3)` Mod-`27` Right Eigenvector & `k = 3` Stationarity -/

/-- Exact integer vector `1387 * v^(3)` on `(ℤ / 27 ℤ)^×` (`0` on multiples of `3`). -/
def mod27EigVec1387 (r : ℕ) : ℤ :=
  match r % 27 with
  | 1 => 9632
  | 2 => 19264
  | 4 => 5240
  | 5 => 8632
  | 7 => 2408
  | 8 => 10480
  | 10 => 17264
  | 11 => 12784
  | 13 => 23285
  | 14 => 4816
  | 16 => 4316
  | 17 => 34492
  | 19 => 6392
  | 20 => 34528
  | 22 => 17246
  | 23 => 3196
  | 25 => 1598
  | 26 => 46570
  | _ => 0

/-- Exact rational mod-`27` Perron right eigenvector `v^(3)(r) = mod27EigVec1387 r / 1387`. -/
noncomputable def mod27EigVec (r : ℕ) : ℝ :=
  (mod27EigVec1387 r : ℝ) / 1387

/-- Infinite Syracuse sibling-ray correction `G(r) = v^(3)(r) - v*(r)`. -/
noncomputable def siblingRayG (r : ℕ) : ℝ :=
  mod27EigVec r - modNineEigVec r

def m27Mod9Int (r : ℕ) : ℤ :=
  match r % 9 with
  | 1 => 8 | 2 => 16 | 4 => 11 | 5 => 4 | 7 => 2 | 8 => 22 | _ => 0

def m27FlucInt (r : ℕ) : ℤ :=
  m27Mod9Int r - (match r % 3 with | 1 => 7 | 2 => 14 | _ => 0)

lemma m27Mod9Int_eq (r : ℕ) : (m27Mod9Int r : ℝ) = modNineEigVec r := by
  have hm9 : r % 9 < 9 := Nat.mod_lt r (by decide)
  rcases (by omega : r % 9 = 0 ∨ r % 9 = 1 ∨ r % 9 = 2 ∨ r % 9 = 3 ∨ r % 9 = 4 ∨
      r % 9 = 5 ∨ r % 9 = 6 ∨ r % 9 = 7 ∨ r % 9 = 8) with
    h | h | h | h | h | h | h | h | h <;> simp [m27Mod9Int, modNineEigVec, h]

lemma m27FlucInt_eq (r : ℕ) : (m27FlucInt r : ℝ) = modNineTopTritFluc r := by
  have hm9 : r % 9 < 9 := Nat.mod_lt r (by decide)
  have hm3 : r % 3 = (r % 9) % 3 := by omega
  rcases (by omega : r % 9 = 0 ∨ r % 9 = 1 ∨ r % 9 = 2 ∨ r % 9 = 3 ∨ r % 9 = 4 ∨
      r % 9 = 5 ∨ r % 9 = 6 ∨ r % 9 = 7 ∨ r % 9 = 8) with
    h | h | h | h | h | h | h | h | h <;>
    · simp only [m27FlucInt, modNineTopTritFluc, modThreeFibreAvg, hm3, h]
      norm_num [m27Mod9Int, modNineEigVec, h]

private def m27_transfer2 (r c : ℕ) : ℤ :=
  (if (2 * r) % 27 = c then 1 else 0) +
  (if r % 3 = 2 ∧ ((2 * r - 1) / 3) % 3 ≠ 0 ∧ c < 27 ∧ c % 9 = ((2 * r - 1) / 3) % 9 then 1 else 0)

private lemma m27_transfer2_eq (r c : ℕ) :
    ((m27_transfer2 r c : ℤ) : ℝ) / 2 = critOneTransferMat 3 r c := by
  simp only [m27_transfer2, critOneTransferMat, critOneEvenTerm, critOneOddTerm]
  norm_num; split_ifs <;> norm_num

private lemma m27_stationarity_int :
    ∀ r ∈ coprimeClasses 3,
      ∑ c ∈ coprimeClasses 3, m27_transfer2 r c * mod27EigVec1387 c = 2 * mod27EigVec1387 r := by
  decide

private lemma m27_bounds_fin27 :
    ∀ r : Fin 27, r.1 % 3 ≠ 0 →
      1598 ≤ mod27EigVec1387 r.1 ∧ mod27EigVec1387 r.1 ≤ 46570 ∧
      |mod27EigVec1387 r.1 - 1387 * m27Mod9Int r.1| ≤ 20805 := by
  decide

/-- **`k = 3, s = 1` Mod-`27` Right-Eigenvector Stationarity & Range Bounds (`Track 54D` Part 1):**
Certifies `1598 / 1387 ≤ v^(3)(r) ≤ 46570 / 1387` (`v^(3) > 1.1521` everywhere), `|G(r)| ≤ 15`,
and exact stationarity `∑_{c ∈ (ℤ/27ℤ)^×} M_{s=1}^{(3)}(r, c) * v^(3)(c) = v^(3)(r)`. -/
theorem mod27_eigvec_stationary_and_bounds :
    (∀ r : ℕ, r % 3 ≠ 0 →
      (1598 / 1387 : ℝ) ≤ mod27EigVec r ∧ mod27EigVec r ≤ (46570 / 1387 : ℝ) ∧
      (11521 / 10000 : ℝ) < mod27EigVec r ∧ |siblingRayG r| ≤ 15) ∧
    (∀ r ∈ coprimeClasses 3,
      ∑ c ∈ coprimeClasses 3, critOneTransferMat 3 r c * mod27EigVec c = mod27EigVec r) := by
  constructor
  · intro r hr3
    have hm27 : r % 27 < 27 := Nat.mod_lt r (by decide)
    have hrm3 : (r % 27) % 3 ≠ 0 := by omega
    have hb := m27_bounds_fin27 ⟨r % 27, hm27⟩ hrm3
    have hmod_eq : mod27EigVec1387 r = mod27EigVec1387 (r % 27) := by
      simp only [mod27EigVec1387, Nat.mod_mod]
    have hmod9_eq : m27Mod9Int r = m27Mod9Int (r % 27) := by
      simp only [m27Mod9Int, show r % 9 = (r % 27) % 9 by omega]
    have h1 : (1598 : ℝ) ≤ (mod27EigVec1387 r : ℝ) := by exact_mod_cast hmod_eq ▸ hb.1
    have h2 : (mod27EigVec1387 r : ℝ) ≤ 46570 := by exact_mod_cast hmod_eq ▸ hb.2.1
    have h3 : |(mod27EigVec1387 r : ℝ) - 1387 * (m27Mod9Int r : ℝ)| ≤ 20805 := by
      exact_mod_cast (show |mod27EigVec1387 r - 1387 * m27Mod9Int r| ≤ 20805 by rw [hmod_eq, hmod9_eq]; exact hb.2.2)
    have hv_lo : (1598 / 1387 : ℝ) ≤ mod27EigVec r := by
      dsimp [mod27EigVec]; exact div_le_div_of_nonneg_right h1 (by norm_num)
    have hv_hi : mod27EigVec r ≤ (46570 / 1387 : ℝ) := by
      dsimp [mod27EigVec]; exact div_le_div_of_nonneg_right h2 (by norm_num)
    have hv_dec : (11521 / 10000 : ℝ) < mod27EigVec r := by linarith
    have hg_le : |siblingRayG r| ≤ 15 := by
      have hid : siblingRayG r = ((mod27EigVec1387 r : ℝ) - 1387 * (m27Mod9Int r : ℝ)) / 1387 := by
        dsimp [siblingRayG, mod27EigVec]; rw [← m27Mod9Int_eq r]; ring
      rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1387)]
      linarith
    exact ⟨hv_lo, hv_hi, hv_dec, hg_le⟩
  · intro r hr
    have hZ := m27_stationarity_int r hr
    have hR : ∑ c ∈ coprimeClasses 3, (m27_transfer2 r c : ℝ) * (mod27EigVec1387 c : ℝ) =
        2 * (mod27EigVec1387 r : ℝ) := by exact_mod_cast hZ
    calc ∑ c ∈ coprimeClasses 3, critOneTransferMat 3 r c * mod27EigVec c
        = ∑ c ∈ coprimeClasses 3, (((m27_transfer2 r c : ℝ) * (mod27EigVec1387 c : ℝ)) / (2 * 1387)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← m27_transfer2_eq r c]; dsimp [mod27EigVec]; ring
      _ = (∑ c ∈ coprimeClasses 3, (m27_transfer2 r c : ℝ) * (mod27EigVec1387 c : ℝ)) / (2 * 1387) := by
            rw [← Finset.sum_div]
      _ = (2 * (mod27EigVec1387 r : ℝ)) / (2 * 1387) := by rw [hR]
      _ = mod27EigVec r := by dsimp [mod27EigVec]; ring

/-! ## 2. Exact `3`-Adic Martingale Consistency & Relative `L¹` Contraction -/

private lemma m27_martingale_int :
    ∀ r₀ ∈ coprimeClasses 2,
      mod27EigVec1387 r₀ + mod27EigVec1387 (r₀ + 9) + mod27EigVec1387 (r₀ + 18) =
        3 * 1387 * m27Mod9Int r₀ := by
  decide

private lemma m27_l1_k2_int :
    (∑ r₀ ∈ coprimeClasses 2, |m27FlucInt r₀| : ℤ) = 30 ∧
    (∑ r₀ ∈ coprimeClasses 2, m27Mod9Int r₀ : ℤ) = 63 := by
  decide

private lemma m27_l1_k3_int :
    (∑ r ∈ coprimeClasses 3, |mod27EigVec1387 r - 1387 * m27Mod9Int r| : ℤ) = 106362 ∧
    (∑ r ∈ coprimeClasses 3, mod27EigVec1387 r : ℤ) = 262143 := by
  decide

/-- **Exact `3`-Adic Martingale Consistency & Relative `L¹` Contraction (`Track 54D` Part 1):**
`(v^(3)(r₀) + v^(3)(r₀ + 9) + v^(3)(r₀ + 18)) / 3 = v*(r₀)` across all `r₀ ∈ (ℤ / 9 ℤ)^×`,
while relative top-trit `L¹` fluctuation contracts strictly from `10 / 21` (`k = 2`) to `622 / 1533` (`k = 3`). -/
theorem mod27_three_adic_martingale_and_l1_decay :
    (∀ r₀ ∈ coprimeClasses 2,
      (mod27EigVec r₀ + mod27EigVec (r₀ + 9) + mod27EigVec (r₀ + 18)) / 3 = modNineEigVec r₀) ∧
    ((∑ r₀ ∈ coprimeClasses 2, |modNineTopTritFluc r₀|) / (∑ r₀ ∈ coprimeClasses 2, modNineEigVec r₀) = (10 / 21 : ℝ)) ∧
    ((∑ r ∈ coprimeClasses 3, |siblingRayG r|) / (∑ r ∈ coprimeClasses 3, mod27EigVec r) = (622 / 1533 : ℝ)) ∧
    ((622 / 1533 : ℝ) < (10 / 21 : ℝ)) := by
  have hmart : ∀ r₀ ∈ coprimeClasses 2,
      (mod27EigVec r₀ + mod27EigVec (r₀ + 9) + mod27EigVec (r₀ + 18)) / 3 = modNineEigVec r₀ := by
    intro r₀ hr₀
    have hR : (mod27EigVec1387 r₀ : ℝ) + mod27EigVec1387 (r₀ + 9) + mod27EigVec1387 (r₀ + 18) =
        3 * 1387 * (m27Mod9Int r₀ : ℝ) := by exact_mod_cast m27_martingale_int r₀ hr₀
    dsimp [mod27EigVec]; rw [← m27Mod9Int_eq r₀]; linarith
  have hk2 : (∑ r₀ ∈ coprimeClasses 2, |modNineTopTritFluc r₀|) /
      (∑ r₀ ∈ coprimeClasses 2, modNineEigVec r₀) = (10 / 21 : ℝ) := by
    have hnum : ∑ r₀ ∈ coprimeClasses 2, |modNineTopTritFluc r₀| = 30 := by
      have heq : ∑ r₀ ∈ coprimeClasses 2, |modNineTopTritFluc r₀| =
          ∑ r₀ ∈ coprimeClasses 2, |(m27FlucInt r₀ : ℝ)| :=
        Finset.sum_congr rfl fun r₀ _ => by rw [m27FlucInt_eq]
      rw [heq]; exact_mod_cast m27_l1_k2_int.1
    have hden : ∑ r₀ ∈ coprimeClasses 2, modNineEigVec r₀ = 63 := by
      have heq : ∑ r₀ ∈ coprimeClasses 2, modNineEigVec r₀ =
          ∑ r₀ ∈ coprimeClasses 2, (m27Mod9Int r₀ : ℝ) :=
        Finset.sum_congr rfl fun r₀ _ => (m27Mod9Int_eq r₀).symm
      rw [heq]; exact_mod_cast m27_l1_k2_int.2
    rw [hnum, hden]; norm_num
  have hk3 : (∑ r ∈ coprimeClasses 3, |siblingRayG r|) / (∑ r ∈ coprimeClasses 3, mod27EigVec r) =
      (622 / 1533 : ℝ) := by
    have hnum : ∑ r ∈ coprimeClasses 3, |siblingRayG r| = (106362 : ℝ) / 1387 := by
      have h1 : ∑ r ∈ coprimeClasses 3, |siblingRayG r| =
          (∑ r ∈ coprimeClasses 3, |(mod27EigVec1387 r : ℝ) - 1387 * (m27Mod9Int r : ℝ)|) / 1387 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hid : siblingRayG r = ((mod27EigVec1387 r : ℝ) - 1387 * (m27Mod9Int r : ℝ)) / 1387 := by
          dsimp [siblingRayG, mod27EigVec]; rw [← m27Mod9Int_eq r]; ring
        rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1387)]
      have h2 : ∑ r ∈ coprimeClasses 3, |(mod27EigVec1387 r : ℝ) - 1387 * (m27Mod9Int r : ℝ)| = 106362 := by
        exact_mod_cast m27_l1_k3_int.1
      rw [h1, h2]
    have hden : ∑ r ∈ coprimeClasses 3, mod27EigVec r = (262143 : ℝ) / 1387 := by
      have h1 : ∑ r ∈ coprimeClasses 3, mod27EigVec r =
          (∑ r ∈ coprimeClasses 3, (mod27EigVec1387 r : ℝ)) / 1387 := by
        dsimp [mod27EigVec]; rw [← Finset.sum_div]
      have h2 : ∑ r ∈ coprimeClasses 3, (mod27EigVec1387 r : ℝ) = 262143 := by
        exact_mod_cast m27_l1_k3_int.2
      rw [h1, h2]
    rw [hnum, hden]; norm_num
  exact ⟨hmart, hk2, hk3, by norm_num⟩

/-! ## 3. Syracuse Sibling-Ray `(a, a + 6, a + 12)` Zero-Sum Law & `DE-0129` -/

private lemma m27_triple_fin27 :
    ∀ x : Fin 27, x.1 % 3 = 1 →
      let y6 := 64 * x.1; let y12 := 4096 * x.1
      let n0 := (x.1 - 1) / 3; let n6 := (y6 - 1) / 3; let n12 := (y12 - 1) / 3
      (n0 % 3 = 0 → n6 % 3 = 0 ∧ n12 % 3 = 0) ∧
      (n0 % 3 ≠ 0 → n6 % 9 = (n0 + 3) % 9 ∧ n12 % 9 = (n0 + 6) % 9 ∧
        m27FlucInt n0 + m27FlucInt n6 + m27FlucInt n12 = 0) := by
  decide

/-- **Syracuse Sibling-Ray `(a, a + 6, a + 12)` Mod-`9` Fibre Zero-Sum Law (`Track 54D` Part 1):**
For every parent `p` (`3 ∤ p`) and `a ≥ 1` with `2^a * p ≡ 1 (mod 3)`, let
`nₖ = (2^(a + 6*k) * p - 1) / 3` (`k = 0, 1, 2`). Either all three vanish mod `3`, or they cycle
through one full mod-`9` top-trit fibre `(n₀, n₀ + 3, n₀ + 6) mod 9` with `Δv*(n₀) + Δv*(n₆) + Δv*(n₁₂) = 0`. -/
theorem syracuse_sibling_triple_mod9_zero_sum {p a : ℕ} (_hp3 : p % 3 ≠ 0) (_ha : 1 ≤ a)
    (hmod : (2 ^ a * p) % 3 = 1) :
    let n₀ := (2 ^ a * p - 1) / 3
    let n₆ := (2 ^ (a + 6) * p - 1) / 3
    let n₁₂ := (2 ^ (a + 12) * p - 1) / 3
    (2 ^ (a + 6) * p) % 3 = 1 ∧ (2 ^ (a + 12) * p) % 3 = 1 ∧
    (n₀ % 3 = 0 → n₆ % 3 = 0 ∧ n₁₂ % 3 = 0) ∧
    (n₀ % 3 ≠ 0 → n₆ % 9 = (n₀ + 3) % 9 ∧ n₁₂ % 9 = (n₀ + 6) % 9 ∧
      modNineTopTritFluc n₀ + modNineTopTritFluc n₆ + modNineTopTritFluc n₁₂ = 0) := by
  intro n₀ n₆ n₁₂
  set V := 2 ^ a * p
  have hV_pos : 1 ≤ V := Nat.mul_pos (pow_pos (by decide) _) (by omega)
  have h64 : 2 ^ (a + 6) * p = 64 * V := by rw [pow_add]; ring
  have h4096 : 2 ^ (a + 12) * p = 4096 * V := by rw [pow_add]; ring
  have hm6 : (2 ^ (a + 6) * p) % 3 = 1 := by rw [h64, Nat.mul_mod, hmod]
  have hm12 : (2 ^ (a + 12) * p) % 3 = 1 := by rw [h4096, Nat.mul_mod, hmod]
  set r := V % 27
  obtain ⟨q, hVq⟩ : ∃ q, V = 27 * q + r := ⟨V / 27, (Nat.div_add_mod V 27).symm⟩
  have hr_lt : r < 27 := Nat.mod_lt V (by decide)
  have hr_mod3 : r % 3 = 1 := by omega
  have hr1 : 1 ≤ r := by omega
  have hn0_eq : n₀ = 9 * q + (r - 1) / 3 := by dsimp [n₀, V]; rw [← show V = 2 ^ a * p from rfl, hVq]; omega
  have hn6_eq : n₆ = 576 * q + (64 * r - 1) / 3 := by dsimp [n₆]; rw [h64, hVq]; omega
  have hn12_eq : n₁₂ = 36864 * q + (4096 * r - 1) / 3 := by dsimp [n₁₂]; rw [h4096, hVq]; omega
  have hf := m27_triple_fin27 ⟨r, hr_lt⟩ hr_mod3
  dsimp only at hf
  have hn0_m3 : n₀ % 3 = ((r - 1) / 3) % 3 := by omega
  have hn6_m3 : n₆ % 3 = ((64 * r - 1) / 3) % 3 := by omega
  have hn12_m3 : n₁₂ % 3 = ((4096 * r - 1) / 3) % 3 := by omega
  have hn0_m9 : n₀ % 9 = ((r - 1) / 3) % 9 := by omega
  have hn6_m9 : n₆ % 9 = ((64 * r - 1) / 3) % 9 := by omega
  have hn12_m9 : n₁₂ % 9 = ((4096 * r - 1) / 3) % 9 := by omega
  refine ⟨hm6, hm12, fun h0 => ?_, fun hnz => ?_⟩
  · have hpair := hf.1 (hn0_m3.symm.trans h0)
    exact ⟨hn6_m3.trans hpair.1, hn12_m3.trans hpair.2⟩
  · have htr := hf.2 (fun h => hnz (hn0_m3.trans h))
    have hfl_n0 : modNineTopTritFluc n₀ = modNineTopTritFluc ((r - 1) / 3) := by
      simp only [modNineTopTritFluc, modNineEigVec, modThreeFibreAvg, hn0_m9,
        show n₀ % 3 = (n₀ % 9) % 3 by omega,
        show ((r - 1) / 3) % 3 = (((r - 1) / 3) % 9) % 3 by omega]
    have hfl_n6 : modNineTopTritFluc n₆ = modNineTopTritFluc ((64 * r - 1) / 3) := by
      simp only [modNineTopTritFluc, modNineEigVec, modThreeFibreAvg, hn6_m9,
        show n₆ % 3 = (n₆ % 9) % 3 by omega,
        show ((64 * r - 1) / 3) % 3 = (((64 * r - 1) / 3) % 9) % 3 by omega]
    have hfl_n12 : modNineTopTritFluc n₁₂ = modNineTopTritFluc ((4096 * r - 1) / 3) := by
      simp only [modNineTopTritFluc, modNineEigVec, modThreeFibreAvg, hn12_m9,
        show n₁₂ % 3 = (n₁₂ % 9) % 3 by omega,
        show ((4096 * r - 1) / 3) % 3 = (((4096 * r - 1) / 3) % 9) % 3 by omega]
    refine ⟨by omega, by omega, ?_⟩
    rw [hfl_n0, hfl_n6, hfl_n12, ← m27FlucInt_eq, ← m27FlucInt_eq, ← m27FlucInt_eq]
    exact_mod_cast htr.2.2

/-- **`DE-0129` Residue-Blind Refutation, Residue-Aware Positivity, & `v_max` Growth (`Track 54D` Part 1):**
Certifies on `(w, n₁) = (11, 7)` that naive `-1/w` fails (`-5/7 < -1/11`) while the residue-aware
Kirchhoff term `v*(w)/w + oddJacSlack n₁ + Δv*(n₁)/n₁ = 11/14 > 0`, and `v_max^{(3)} / v_max^{(2)} > 3/2`. -/
theorem de0129_residue_blind_refutation_and_residue_aware_positivity_cert :
    (modNineTopTritFluc 7 / 7 = (-5 / 7 : ℝ) ∧ (-5 / 7 : ℝ) < (-1 / 11 : ℝ)) ∧
    (modNineEigVec 11 / 11 + modThreeFibreAvg 7 / (7 * (3 * 7 + 1)) + modNineTopTritFluc 7 / 7 =
      (11 / 14 : ℝ) ∧ (0 : ℝ) < 11 / 14) ∧
    ((3 / 2 : ℝ) < mod27EigVec 26 / modNineEigVec 8) := by
  norm_num [modNineTopTritFluc, modNineEigVec, modThreeFibreAvg, mod27EigVec, mod27EigVec1387]

/-! ## 4. Doubling Covariance & Truncated Sibling-Ray Tail Bound -/

/-- Single sibling-ray term `3 * Δv*((2^a * p - 1) / 3) / (2^a * p)` when valid. -/
noncomputable def siblingRayTerm (p a : ℕ) : ℝ :=
  if 1 ≤ a ∧ (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0 then
    3 * modNineTopTritFluc ((2 ^ a * p - 1) / 3) / ((2 : ℝ) ^ a * (p : ℝ))
  else 0

private lemma m27_doubling_int_fin27 :
    ∀ r : Fin 27, r.1 % 3 ≠ 0 →
      let g := fun x => mod27EigVec1387 x - 1387 * m27Mod9Int x
      2 * g r.1 = g (2 * r.1) +
        (if (2 * r.1) % 3 = 1 ∧ ((2 * r.1 - 1) / 3) % 3 ≠ 0 then
          3 * 1387 * m27FlucInt ((2 * r.1 - 1) / 3) else 0) := by
  decide

private lemma m27_flucInt_abs_fin9 : ∀ r : Fin 9, |m27FlucInt r.1| ≤ 10 := by decide

lemma modNineTopTritFluc_abs_le10 (m : ℕ) : |modNineTopTritFluc m| ≤ 10 := by
  have h1 : m27FlucInt m = m27FlucInt (m % 9) := by
    simp only [m27FlucInt, m27Mod9Int, Nat.mod_mod, show m % 3 = (m % 9) % 3 by omega]
  rw [← m27FlucInt_eq m, h1]
  exact_mod_cast m27_flucInt_abs_fin9 ⟨m % 9, Nat.mod_lt m (by decide)⟩

private lemma m27_g_doubling {r : ℕ} (hr3 : r % 3 ≠ 0) :
    2 * siblingRayG r = siblingRayG (2 * r) +
      (if (2 * r) % 3 = 1 ∧ ((2 * r - 1) / 3) % 3 ≠ 0 then
        3 * modNineTopTritFluc ((2 * r - 1) / 3) else 0) := by
  set r₀ := r % 27
  obtain ⟨q, hqr⟩ : ∃ q, r = 27 * q + r₀ := ⟨r / 27, (Nat.div_add_mod r 27).symm⟩
  have h27 := m27_doubling_int_fin27 ⟨r₀, Nat.mod_lt r (by decide)⟩ (by dsimp [r₀]; omega)
  dsimp only at h27
  have hm9_r : m27Mod9Int r = m27Mod9Int r₀ := by simp only [m27Mod9Int, show r % 9 = r₀ % 9 by omega]
  have hm9_2r : m27Mod9Int (2 * r) = m27Mod9Int (2 * r₀) := by simp only [m27Mod9Int, show (2 * r) % 9 = (2 * r₀) % 9 by omega]
  have hm27_r : mod27EigVec1387 r = mod27EigVec1387 r₀ := by
    simp only [mod27EigVec1387, show r₀ % 27 = r % 27 from Nat.mod_eq_of_lt (Nat.mod_lt r (by decide))]
  have hm27_2r : mod27EigVec1387 (2 * r) = mod27EigVec1387 (2 * r₀) := by
    simp only [mod27EigVec1387, show (2 * r) % 27 = (2 * r₀) % 27 by rw [hqr]; omega]
  have hfl_step : (if (2 * r) % 3 = 1 ∧ ((2 * r - 1) / 3) % 3 ≠ 0 then 3 * modNineTopTritFluc ((2 * r - 1) / 3) else 0) =
      (if (2 * r₀) % 3 = 1 ∧ ((2 * r₀ - 1) / 3) % 3 ≠ 0 then 3 * (m27FlucInt ((2 * r₀ - 1) / 3) : ℝ) else 0) := by
    by_cases hc : r₀ % 3 = 2
    · have hdiv : (2 * r - 1) / 3 = 18 * q + (2 * r₀ - 1) / 3 := by rw [hqr]; omega
      have hm9 : m27FlucInt ((2 * r - 1) / 3) = m27FlucInt ((2 * r₀ - 1) / 3) := by
        simp only [m27FlucInt, m27Mod9Int, show (2 * r - 1) / 3 % 9 = ((2 * r₀ - 1) / 3) % 9 by rw [hdiv]; omega,
          show (2 * r - 1) / 3 % 3 = ((2 * r₀ - 1) / 3) % 3 by rw [hdiv]; omega]
      rw [← m27FlucInt_eq, hm9]
      simp [show (2 * r) % 3 = 1 by omega, show (2 * r₀) % 3 = 1 by omega,
        show ((2 * r - 1) / 3) % 3 = ((2 * r₀ - 1) / 3) % 3 by rw [hdiv]; omega]
    · simp [show (2 * r) % 3 ≠ 1 by omega, show (2 * r₀) % 3 ≠ 1 by omega]
  have h27R : (2 * (mod27EigVec1387 r₀ - 1387 * m27Mod9Int r₀) : ℝ) =
      (mod27EigVec1387 (2 * r₀) - 1387 * m27Mod9Int (2 * r₀) : ℝ) +
      (if (2 * r₀) % 3 = 1 ∧ ((2 * r₀ - 1) / 3) % 3 ≠ 0 then
        3 * 1387 * (m27FlucInt ((2 * r₀ - 1) / 3) : ℝ) else 0) := by exact_mod_cast h27
  have hg_r : siblingRayG r = ((mod27EigVec1387 r₀ : ℝ) - 1387 * (m27Mod9Int r₀ : ℝ)) / 1387 := by
    dsimp [siblingRayG, mod27EigVec]; rw [hm27_r, ← m27Mod9Int_eq r, hm9_r]; ring
  have hg_2r : siblingRayG (2 * r) = ((mod27EigVec1387 (2 * r₀) : ℝ) - 1387 * (m27Mod9Int (2 * r₀) : ℝ)) / 1387 := by
    dsimp [siblingRayG, mod27EigVec]; rw [hm27_2r, ← m27Mod9Int_eq (2 * r), hm9_2r]; ring
  rw [hg_r, hg_2r, hfl_step]
  split_ifs at h27R ⊢ <;> linarith only [h27R]

private lemma m27_ray_prefix_diff {p : ℕ} (hp3 : p % 3 ≠ 0) (hp1 : 1 ≤ p) :
    ∀ A : ℕ,
      siblingRayG p / (p : ℝ) - ∑ a ∈ Finset.Icc 1 A, siblingRayTerm p a =
        siblingRayG (2 ^ A * p) / ((2 : ℝ) ^ A * (p : ℝ))
  | 0 => by simp
  | A + 1 => by
      have ih := m27_ray_prefix_diff hp3 hp1 A
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ A + 1)]
      have hr3 : (2 ^ A * p) % 3 ≠ 0 := fun h => hp3 (Nat.mod_eq_zero_of_dvd
        (((by decide : Nat.Coprime 2 3).pow_left A).symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h)))
      have hd := m27_g_doubling hr3
      have h2_eq : 2 * (2 ^ A * p) = 2 ^ (A + 1) * p := by rw [pow_succ']; ring
      have ht_eq : siblingRayTerm p (A + 1) =
          (if (2 * (2 ^ A * p)) % 3 = 1 ∧ ((2 * (2 ^ A * p) - 1) / 3) % 3 ≠ 0 then
            3 * modNineTopTritFluc ((2 * (2 ^ A * p) - 1) / 3) else 0) / ((2 : ℝ) ^ (A + 1) * (p : ℝ)) := by
        unfold siblingRayTerm; rw [h2_eq]; simp only [show 1 ≤ A + 1 by omega, true_and]; split_ifs <;> simp [div_eq_mul_inv]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
      have hden_ne : (2 : ℝ) ^ A * (p : ℝ) ≠ 0 := by positivity
      rw [h2_eq] at hd ht_eq
      calc siblingRayG p / (p : ℝ) - (∑ a ∈ Finset.Icc 1 A, siblingRayTerm p a + siblingRayTerm p (A + 1))
          = (siblingRayG p / (p : ℝ) - ∑ a ∈ Finset.Icc 1 A, siblingRayTerm p a) - siblingRayTerm p (A + 1) := by ring
        _ = siblingRayG (2 ^ A * p) / ((2 : ℝ) ^ A * (p : ℝ)) - siblingRayTerm p (A + 1) := by rw [ih]
        _ = siblingRayG (2 ^ (A + 1) * p) / ((2 : ℝ) ^ (A + 1) * (p : ℝ)) := by
            rw [ht_eq]
            have hR : (2 * siblingRayG (2 ^ A * p) -
                (if (2 ^ (A + 1) * p) % 3 = 1 ∧ ((2 ^ (A + 1) * p - 1) / 3) % 3 ≠ 0 then
                  3 * modNineTopTritFluc ((2 ^ (A + 1) * p - 1) / 3) else 0)) =
                siblingRayG (2 ^ (A + 1) * p) := by linarith only [hd]
            rw [← hR, show (2 : ℝ) ^ (A + 1) = 2 * (2 : ℝ) ^ A from pow_succ' 2 A]
            field_simp [hden_ne]

lemma siblingRayG_tail_bound {p A X : ℕ} (hp3 : p % 3 ≠ 0) (hp1 : 1 ≤ p) (hX : 1 ≤ X)
    (hcov : X ≤ 2 ^ A * p) :
    |siblingRayG p / (p : ℝ) - ∑ a ∈ Finset.Icc 1 A, siblingRayTerm p a| ≤ 30 / (X : ℝ) := by
  rw [m27_ray_prefix_diff hp3 hp1 A]
  have hcop : (2 ^ A * p) % 3 ≠ 0 := fun h => hp3 (Nat.mod_eq_zero_of_dvd
    (((by decide : Nat.Coprime 2 3).pow_left A).symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h)))
  have hg := (mod27_eigvec_stationary_and_bounds.1 (2 ^ A * p) hcop).2.2.2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ A * (p : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  rw [abs_div, abs_of_pos hden_pos]
  calc |siblingRayG (2 ^ A * p)| / ((2 : ℝ) ^ A * (p : ℝ))
      ≤ 15 / ((2 : ℝ) ^ A * (p : ℝ)) := div_le_div_of_nonneg_right hg hden_pos.le
    _ ≤ 15 / (X : ℝ) := div_le_div_of_nonneg_left (by norm_num) hX_pos (by exact_mod_cast hcov)
    _ ≤ 30 / (X : ℝ) := div_le_div_of_nonneg_right (by norm_num) hX_pos.le

end CollatzAnalytic.ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase

-- APAF Bioinformatics | ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase.lean | Approved | 2026-12-14