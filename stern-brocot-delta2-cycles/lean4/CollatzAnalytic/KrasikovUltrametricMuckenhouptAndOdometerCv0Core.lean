/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovUltrametricConvexDominationAndCoifmanFeffermanBase
import CollatzAnalytic.TwoPowOrderModThreePowLTEBase

/-!
# Ultrametric Muckenhoupt, `(CV₀) ⇒ Q1`, Sub-Quadratic `(WD_ε)` & Odometer Annihilation (`#669` Core)

Principal Wall 3 Milestone `#669` module (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` imports; zero `MeasureTheory`;
`collatz_conjecture_closed = false`):

1. **Theorem 4 (`K-R4`: qualitative `(CV₀) ⇒ Q1` & `hbase`-free `#668` Theorem 4c):**
   Concrete `2`-branch cover (`c_min = 3/64`) on `p = 3, α = 1`, general odd-prime `(CV₀) ⇒ Q1`
   without requiring `(H1)`, and `p3_helev_only_implies_fekete_floor_one`.
2. **Theorem 5 (`J-R2`: sub-quadratic `(WD_ε) + (H1) ⇒ Q1` & `(WD_ε) ⇒ Q1` on `p = 3, α = 1`):**
   Verified `C = 1` anchor-band `[T₁, T₁ / c_min]` construction (closing via `#668` Theorem 5a),
   discharging `(H1)` unconditionally on `p = 3, α = 1` via Corollary 3c.
3. **Theorem 6 (`K-R5`: exact odometer-average coarse-annihilation identity):**
   General odd-prime `v_p(2^Δ - 1) = k` orbit-to-fibre identity specialised to `p = 3` (all
   `k ≥ 1` via public `padicValNat_three_two_pow_period`) and general odd primes with
   `padicValNat p (2^Δ - 1) = 1`.
4. **Principal Declaration `#669`:**
   `krasikov_ultrametric_muckenhoupt_coifman_fefferman_and_cv0_core`
   (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovUltrametricMuckenhouptAndOdometerCv0Core

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovDoobOdometerIsometryAndMartingaleOrthogonalityBase
open CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore
open CollatzAnalytic.KrasikovUltrametricConvexDominationAndCoifmanFeffermanBase
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase

/-! ## 1. Theorem 4 (`K-R4`): Qualitative `(CV₀) ⇒ Q1` & `hbase`-Free `#668` Theorem 4c -/

/-- Exact `2`-branch cover (`c_min = 3/64`) on `p = 3, α = 1`: every `r ∈ coprimeModP 3 (2 + M)`
has two distinct preimages `w₁ ≡ 1 (mod 3)` and `w₂ ≡ 2 (mod 3)` in `coprimeModP 3 (1 + M)` with
`(3/64) * (h_M(w₁) + h_M(w₂)) ≤ h_{M+1}(r)`. -/
theorem p3_concrete_two_branch_cover {M r : ℕ} (hr : r ∈ coprimeModP 3 (2 + M)) :
    ∃ w₁ w₂ : ℕ,
      w₁ ∈ coprimeModP 3 (1 + M) ∧ w₂ ∈ coprimeModP 3 (1 + M) ∧
      w₁ % 3 = 1 ∧ w₂ % 3 = 2 ∧
      (3 / 64 : ℝ) * (normalizedSyracuseDensity 3 1 1 M w₁ +
          normalizedSyracuseDensity 3 1 1 M w₂) ≤
        normalizedSyracuseDensity 3 1 1 (M + 1) r := by
  have hp : Nat.Prime 3 := by decide
  have hp_odd : (3 : ℕ) % 2 = 1 := by decide
  have hc1 : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  set D := Nat.totient (3 ^ (2 + M))
  have hD_ge6 : 6 ≤ D := by
    dsimp [D]; rw [Nat.totient_prime_pow hp (by omega : 0 < 2 + M)]
    have h1 : 3 ^ 1 ≤ 3 ^ (2 + M - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hmod9_mem : r % 9 ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by
    have h3 : r % 3 ≠ 0 := (coprimeModP_mem_iff.mp hr).2
    have hlt : r % 9 < 9 := Nat.mod_lt r (by decide)
    have h3' : (r % 9) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd r (by decide : 3 ∣ 9)]; exact h3
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  -- Explicit `(j₁, j₂)` hitting `2 mod 9` and `8 mod 9` respectively inside `range 6`
  have hj_ex : ∃ j₁ j₂ : ℕ, j₁ < 6 ∧ j₂ < 6 ∧ j₁ ≠ j₂ ∧
      (2 ^ j₁ * r) % 9 = 2 ∧ (2 ^ j₂ * r) % 9 = 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmod9_mem
    rcases hmod9_mem with h | h | h | h | h | h
    · exact ⟨1, 3, by decide, by decide, by decide, by rw [Nat.mul_mod, h]; norm_num, by rw [Nat.mul_mod, h]; norm_num⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by rw [Nat.mul_mod, h]; norm_num, by rw [Nat.mul_mod, h]; norm_num⟩
    · exact ⟨5, 1, by decide, by decide, by decide, by rw [Nat.mul_mod, h]; norm_num, by rw [Nat.mul_mod, h]; norm_num⟩
    · exact ⟨2, 4, by decide, by decide, by decide, by rw [Nat.mul_mod, h]; norm_num, by rw [Nat.mul_mod, h]; norm_num⟩
    · exact ⟨3, 5, by decide, by decide, by decide, by rw [Nat.mul_mod, h]; norm_num, by rw [Nat.mul_mod, h]; norm_num⟩
    · exact ⟨4, 0, by decide, by decide, by decide, by rw [Nat.mul_mod, h]; norm_num, by rw [Nat.mul_mod, h]; norm_num⟩
  obtain ⟨j₁, j₂, hj₁, hj₂, hjne, hhit₁, hhit₂⟩ := hj_ex
  have hpre : ∀ j, j < 6 → ((2 ^ j * r) % 9 = 2 ∨ (2 ^ j * r) % 9 = 8) →
      ∃ w ∈ coprimeModP 3 (1 + M),
        oddChildModP 3 1 (2 + M) w = mul2PowP 3 (2 + M) j r ∧
        w % 3 = (if (2 ^ j * r) % 9 = 2 then 1 else 2) := by
    intro j _ h9
    have hs_mem : mul2PowP 3 (2 + M) j r ∈ coprimeModP 3 (2 + M) := mul2PowP_mem hp hp_odd (by omega) hr
    have hs_mod9 : mul2PowP 3 (2 + M) j r % 9 = (2 ^ j * r) % 9 := by
      unfold mul2PowP
      exact Nat.mod_mod_of_dvd _ (by simpa using Nat.pow_dvd_pow 3 (by omega : 2 ≤ 2 + M))
    have hhalf1 : halfCMod 3 1 1 = 2 := by decide
    have hhalf2 : (halfCMod 3 1 2 = 5) := by decide
    have hs_shell : mul2PowP 3 (2 + M) j r ∈ oddChildLevel2Shell 3 1 (1 + M) := by
      refine Finset.mem_filter.mpr ⟨by simpa [show 1 + M + 1 = 2 + M by omega] using hs_mem, ?_, ?_⟩
      · rw [hhalf1, ← Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), hs_mod9]
        rcases h9 with h2 | h8 <;> omega
      · rw [show (3 : ℕ) ^ 2 = 9 by norm_num, hs_mod9, hhalf2]
        rcases h9 with h2 | h8 <;> omega
    have himg := (oddChildModP_image_eq_level2_shell (p := 3) (k := 1 + M) (c := 1) hp hp_odd hc1 (by omega)).1
    rw [show 1 + M + 1 = 2 + M by omega] at himg
    rw [← himg] at hs_shell
    rcases Finset.mem_image.mp hs_shell with ⟨w, hw, hcw⟩
    have h2w := (two_mul_oddChildModP_modEq_bm (p := 3) (k := 2 + M) (u := w) (c := 1) hp hp_odd).of_dvd
      (Int.natCast_dvd_natCast.mpr (by simpa using Nat.pow_dvd_pow 3 (by omega : 2 ≤ 2 + M) : (9 : ℕ) ∣ 3 ^ (2 + M)))
    rw [hcw] at h2w
    have hm9 : ((2 * mul2PowP 3 (2 + M) j r : ℕ) : ℤ) % 9 = (3 * (w : ℤ) + 1) % 9 := by
      simpa [Int.ModEq] using h2w
    have hw3 : w % 3 = if (2 ^ j * r) % 9 = 2 then 1 else 2 := by
      have hm9n : (2 * (mul2PowP 3 (2 + M) j r % 9)) % 9 = (3 * (w % 3) + 1) % 9 := by
        have hL : (2 * mul2PowP 3 (2 + M) j r) % 9 = (2 * (mul2PowP 3 (2 + M) j r % 9)) % 9 := by
          rw [Nat.mul_mod 2 (mul2PowP 3 (2 + M) j r) 9, Nat.mul_mod 2 (mul2PowP 3 (2 + M) j r % 9) 9, Nat.mod_mod]
        have hR : (3 * w + 1) % 9 = (3 * (w % 3) + 1) % 9 := by
          have := Nat.mod_add_div w 3; omega
        rw [← hL, ← hR]; exact_mod_cast hm9
      rw [hs_mod9] at hm9n
      rcases h9 with h2 | h8
      · simp [h2] at hm9n ⊢; omega
      · simp [h8] at hm9n ⊢; omega
    exact ⟨w, hw, hcw, hw3⟩
  obtain ⟨w₁, hw₁, hcw₁, hw₁3⟩ := hpre j₁ hj₁ (Or.inl hhit₁)
  obtain ⟨w₂, hw₂, hcw₂, hw₂3⟩ := hpre j₂ hj₂ (Or.inr hhit₂)
  simp only [hhit₁, ↓reduceIte] at hw₁3
  simp only [hhit₂, (by decide : (8 : ℕ) ≠ 2), ↓reduceIte] at hw₂3
  refine ⟨w₁, w₂, hw₁, hw₂, hw₁3, hw₂3, ?_⟩
  set hM := normalizedSyracuseDensity 3 1 1 M
  have hnorm_succ : normalizedSyracuseDensity 3 1 1 (M + 1) r = klCycleSum 3 1 (2 + M) 1 hM r := by
    have hMeq : klLiftIter 3 1 1 1 (fun _ => 1) M = hM := by
      funext x; unfold hM normalizedSyracuseDensity; rw [hlam1, one_pow, div_one]
    unfold normalizedSyracuseDensity; rw [hlam1, one_pow, div_one]
    change klCycleSum 3 1 (1 + M + 1) 1 (klLiftIter 3 1 1 1 (fun _ => 1) M) r = _
    rw [show 1 + M + 1 = 2 + M by omega, hMeq]
  rw [hnorm_succ]; unfold klCycleSum
  have hfac_ge1 : 1 ≤ (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * 1))⁻¹ := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hpos_p : 0 < (2 : ℝ) ^ (-((D : ℕ) : ℝ) * 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hlt1 : (2 : ℝ) ^ (-((D : ℕ) : ℝ) * 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hterm_nn : ∀ j, 0 ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * 1) * ((3 : ℝ) / 2) ^ (1 : ℝ) *
      dualCP 3 1 (2 + M) hM (mul2PowP 3 (2 + M) j r) := fun j => by
    refine mul_nonneg (by positivity) ?_
    unfold dualCP; refine Finset.sum_nonneg fun u hu => by
      split_ifs
      · exact normalizedSyracuseDensity_nonneg_on hp one_pos (by simpa [show 2 + M - 1 = 1 + M by omega] using hu)
      · rfl
  have hpair_sub : ({j₁, j₂} : Finset ℕ) ⊆ Finset.range D := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]; rcases hj with rfl | rfl <;> omega
  have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun j _ _ => hterm_nn j)
  rw [Finset.sum_pair hjne] at hsum_ge
  have hw_ge : ∀ j, j < 6 → (3 / 64 : ℝ) ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * 1) * ((3 : ℝ) / 2) ^ (1 : ℝ) := by
    intro j hj
    rw [mul_one, Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hinv : ((2 : ℝ) ^ 5)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := inv_anti₀ (by positivity) h2le
    norm_num at hinv ⊢; linarith
  have hd1 : dualCP 3 1 (2 + M) hM (mul2PowP 3 (2 + M) j₁ r) = hM w₁ := by
    rw [show 2 + M = (1 + M) + 1 by omega] at hcw₁ ⊢; rw [← hcw₁]; exact dualCP_oddChildModP_eq hp hp_odd (by omega) hw₁
  have hd2 : dualCP 3 1 (2 + M) hM (mul2PowP 3 (2 + M) j₂ r) = hM w₂ := by
    rw [show 2 + M = (1 + M) + 1 by omega] at hcw₂ ⊢; rw [← hcw₂]; exact dualCP_oddChildModP_eq hp hp_odd (by omega) hw₂
  rw [hd1, hd2] at hsum_ge
  have hnn1 : 0 ≤ hM w₁ := normalizedSyracuseDensity_nonneg_on hp one_pos hw₁
  have hnn2 : 0 ≤ hM w₂ := normalizedSyracuseDensity_nonneg_on hp one_pos hw₂
  have hsum_lb : (3 / 64 : ℝ) * (hM w₁ + hM w₂) ≤
      ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * 1) * ((3 : ℝ) / 2) ^ (1 : ℝ) *
        dualCP 3 1 (2 + M) hM (mul2PowP 3 (2 + M) j r) := by
    have h1 := mul_le_mul_of_nonneg_right (hw_ge j₁ hj₁) hnn1
    have h2 := mul_le_mul_of_nonneg_right (hw_ge j₂ hj₂) hnn2
    linarith
  have hnn_sum : 0 ≤ ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * 1) * ((3 : ℝ) / 2) ^ (1 : ℝ) *
      dualCP 3 1 (2 + M) hM (mul2PowP 3 (2 + M) j r) := Finset.sum_nonneg fun j _ => hterm_nn j
  nlinarith

/-- Uniform Haar sublevel probability `P_{Haar}(h_M ≤ s)` on `coprimeModP p (1 + M)`. -/
def sublevelProbSyracuse (p : ℕ) (α : ℝ) (M : ℕ) (s : ℝ) : ℝ :=
  (((coprimeModP p (1 + M)).filter
    (fun r => normalizedSyracuseDensity p 1 α M r ≤ s)).card : ℝ) /
    ((coprimeModP p (1 + M)).card : ℝ)

/-- **Theorem 4 (`K-R4`: `cv0_implies_fekete_floor_one`):**
General odd-prime qualitative conditional vanishing `(CV₀) ⇒ feketeKrasikovFloor p α = 1`
without requiring `(H1)`. -/
theorem cv0_implies_fekete_floor_one {p : ℕ} {α c_min K_mult : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hc_pos : 0 < c_min) (hc_lt1 : c_min < 1) (hK : 0 < K_mult)
    (hpos : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p 1 α M r)
    (ψ₁ ψ₂ : ℕ → ℕ → ℕ)
    (hcov : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + (M + 1)),
      c_min * normalizedSyracuseDensity p 1 α M (ψ₁ M r) ≤ normalizedSyracuseDensity p 1 α (M + 1) r ∧
      c_min * normalizedSyracuseDensity p 1 α M (ψ₂ M r) ≤ normalizedSyracuseDensity p 1 α (M + 1) r)
    (hmarg : ∀ M : ℕ, 1 ≤ M → ∀ s : ℝ, 0 < s →
      (((coprimeModP p (1 + (M + 1))).filter
        (fun r => normalizedSyracuseDensity p 1 α M (ψ₁ M r) ≤ s)).card : ℝ) /
          ((coprimeModP p (1 + (M + 1))).card : ℝ) ≤ K_mult * sublevelProbSyracuse p α M s)
    (hcv0 : ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ M : ℕ, 1 ≤ M → ∀ s : ℝ, 0 < s → s ≤ s₀ →
      (((coprimeModP p (1 + (M + 1))).filter
        (fun r => normalizedSyracuseDensity p 1 α M (ψ₁ M r) ≤ s ∧
          normalizedSyracuseDensity p 1 α M (ψ₂ M r) ≤ s)).card : ℝ) ≤
      ε * (((coprimeModP p (1 + (M + 1))).filter
        (fun r => normalizedSyracuseDensity p 1 α M (ψ₁ M r) ≤ s)).card : ℝ)) :
    feketeKrasikovFloor p α = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hge1 : 1 ≤ feketeKrasikovFloor p α := by
    have hall_q : ∀ q : ℝ, 0 < q → (p : ℝ) ^ (-(2 / q)) ≤ feketeKrasikovFloor p α := by
      intro q hq
      have hε_pos : 0 < c_min ^ q / (2 * K_mult) := by positivity
      obtain ⟨s₀, hs₀_pos, hcv⟩ := hcv0 _ hε_pos
      have hm1_pos : 0 < minSyracuseDensity p 1 α 1 := by
        rw [minSyracuseDensity_eq_inf' hp, Finset.lt_inf'_iff]; exact hpos 1 le_rfl
      set C_q : ℝ := max ((c_min * s₀) ^ (-q)) ((minSyracuseDensity p 1 α 1) ^ (-q))
      have hCq_pos : 0 < C_q := lt_of_lt_of_le (Real.rpow_pos_of_pos (mul_pos hc_pos hs₀_pos) _) (le_max_left _ _)
      have hprob_bd : ∀ M : ℕ, 1 ≤ M → ∀ s : ℝ, 0 < s →
          sublevelProbSyracuse p α M s ≤ C_q * s ^ q := by
        intro M hM; obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
        clear hM
        induction k with
        | zero =>
            intro s hs
            by_cases hlt : s < minSyracuseDensity p 1 α 1
            · have hemp : (coprimeModP p (1 + 1)).filter
                  (fun r => normalizedSyracuseDensity p 1 α 1 r ≤ s) = ∅ := by
                ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨hr, hle⟩
                have := (minSyracuseDensity_eq_inf' hp ▸ Finset.inf'_le
                  (f := normalizedSyracuseDensity p 1 α 1) hr : minSyracuseDensity p 1 α 1 ≤ _)
                linarith
              unfold sublevelProbSyracuse; rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
              positivity
            · push Not at hlt
              have hpr1 : sublevelProbSyracuse p α 1 s ≤ 1 :=
                div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
                  (Nat.cast_nonneg _)
              have hge : (minSyracuseDensity p 1 α 1) ^ (-q) * s ^ q ≥ 1 := by
                rw [Real.rpow_neg hm1_pos.le, ge_iff_le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hm1_pos _), mul_one]
                exact Real.rpow_le_rpow hm1_pos.le hlt hq.le
              exact hpr1.trans (hge.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
        | succ k ih =>
            intro s hs
            by_cases hs_le : s ≤ c_min * s₀
            · have hsub : (coprimeModP p (1 + (k + 2))).filter
                    (fun r => normalizedSyracuseDensity p 1 α (k + 2) r ≤ s) ⊆
                  (coprimeModP p (1 + (k + 2))).filter
                    (fun r => normalizedSyracuseDensity p 1 α (k + 1) (ψ₁ (k + 1) r) ≤ s / c_min ∧
                      normalizedSyracuseDensity p 1 α (k + 1) (ψ₂ (k + 1) r) ≤ s / c_min) := by
                intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrm, hle⟩
                obtain ⟨h1, h2⟩ := hcov (k + 1) (by omega) r hrm
                exact Finset.mem_filter.mpr ⟨hrm,
                  (le_div_iff₀' hc_pos).mpr (h1.trans hle), (le_div_iff₀' hc_pos).mpr (h2.trans hle)⟩
              have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + (k + 2))).card : ℝ) := by
                exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
              have hstep1 : sublevelProbSyracuse p α (k + 2) s ≤
                  (c_min ^ q / (2 * K_mult)) *
                    ((((coprimeModP p (1 + (k + 2))).filter
                      (fun r => normalizedSyracuseDensity p 1 α (k + 1) (ψ₁ (k + 1) r) ≤ s / c_min)).card : ℝ) /
                      ((coprimeModP p (1 + (k + 2))).card : ℝ)) := by
                unfold sublevelProbSyracuse
                have hcard_le : (((coprimeModP p (1 + (k + 2))).filter
                      (fun r => normalizedSyracuseDensity p 1 α (k + 2) r ≤ s)).card : ℝ) ≤
                    (((coprimeModP p (1 + (k + 2))).filter
                      (fun r => normalizedSyracuseDensity p 1 α (k + 1) (ψ₁ (k + 1) r) ≤ s / c_min ∧
                        normalizedSyracuseDensity p 1 α (k + 1) (ψ₂ (k + 1) r) ≤ s / c_min)).card : ℝ) :=
                  Nat.cast_le.mpr (Finset.card_le_card hsub)
                have hc_le : (((coprimeModP p (1 + (k + 2))).filter
                      (fun r => normalizedSyracuseDensity p 1 α (k + 2) r ≤ s)).card : ℝ) ≤
                    (c_min ^ q / (2 * K_mult)) *
                      (((coprimeModP p (1 + (k + 2))).filter
                        (fun r => normalizedSyracuseDensity p 1 α (k + 1) (ψ₁ (k + 1) r) ≤ s / c_min)).card : ℝ) :=
                  hcard_le.trans (hcv (k + 1) (by omega) (s / c_min) (by positivity)
                    ((div_le_iff₀' hc_pos).mpr hs_le))
                rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hc_le hcard_pos.le
              have hstep2 := hmarg (k + 1) (by omega) (s / c_min) (by positivity)
              have hstep3 := ih (s / c_min) (by positivity)
              calc sublevelProbSyracuse p α (k + 2) s
                  ≤ (c_min ^ q / (2 * K_mult)) * (K_mult * (C_q * (s / c_min) ^ q)) :=
                      hstep1.trans (mul_le_mul_of_nonneg_left
                        (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 hK.le)) (by positivity))
                _ = (1 / 2 : ℝ) * (C_q * s ^ q) := by
                      rw [Real.div_rpow hs.le hc_pos.le]; field_simp [hK.ne', (Real.rpow_pos_of_pos hc_pos q).ne']
                _ ≤ C_q * s ^ q := by nlinarith [Real.rpow_pos_of_pos hs q]
            · push Not at hs_le
              have hpr1 : sublevelProbSyracuse p α (k + 2) s ≤ 1 :=
                div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
                  (Nat.cast_nonneg _)
              have hge : (c_min * s₀) ^ (-q) * s ^ q ≥ 1 := by
                rw [Real.rpow_neg (mul_pos hc_pos hs₀_pos).le, ge_iff_le,
                    le_inv_mul_iff₀ (Real.rpow_pos_of_pos (mul_pos hc_pos hs₀_pos) _), mul_one]
                exact Real.rpow_le_rpow (mul_pos hc_pos hs₀_pos).le hs_le.le hq.le
              exact hpr1.trans (hge.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      -- Convert `P(h_M ≤ s) ≤ C_q * s^q` into `E[h_M^{-q/2}] ≤ 1 + 2^{q/2} C_q / (1 - 2^{-q/2})`
      -- and apply `#668` Theorem 4a (`negative_moment_markov_fekete_floor_ge`).
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      set ρ : ℝ := (2 : ℝ) ^ (-(q / 2))
      have hρ_lt1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      set C_neg : ℝ := 1 + (2 : ℝ) ^ (q / 2) * C_q / (1 - ρ)
      have hCn_pos : 0 < C_neg := by dsimp [C_neg]; positivity
      have hneg_bd : ∀ M : ℕ, 1 ≤ M → negMomentSyracuse p 1 α M (q / 2) ≤ C_neg := fun M hM => by
        set S := coprimeModP p (1 + M)
        have hS_ne : S.Nonempty := coprimeModP_nonempty hp (by omega)
        have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
        let xmin := S.inf' hS_ne (normalizedSyracuseDensity p 1 α M)
        have hxmin_pos : 0 < xmin := (Finset.lt_inf'_iff hS_ne).mpr (hpos M hM)
        set N := Nat.ceil (max 0 (-Real.log xmin / Real.log 2)) + 1
        have hxmin_gt : (1 / 2 : ℝ) ^ N < xmin := (Real.log_lt_log_iff (pow_pos (by norm_num) N) hxmin_pos).mp (by
          rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
          have h1 : Nat.ceil (max 0 (-Real.log xmin / Real.log 2)) < N := Nat.lt_succ_self _
          have h2 : -Real.log xmin / Real.log 2 < (N : ℝ) :=
            (le_max_right 0 _).trans_lt ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr h1))
          linarith [(div_lt_iff₀ hlog2).mp h2])
        have hpt : ∀ r ∈ S, (normalizedSyracuseDensity p 1 α M r) ^ (-(q / 2)) ≤ 1 + ∑ n ∈ Finset.range N,
            if normalizedSyracuseDensity p 1 α M r ≤ (1 / 2 : ℝ) ^ n
              then (2 : ℝ) ^ ((n + 1 : ℕ) * (q / 2)) else 0 := fun r hr => by
          set x := normalizedSyracuseDensity p 1 α M r; have hx : 0 < x := hpos M hM r hr
          have hsnn : 0 ≤ ∑ n ∈ Finset.range N,
              if x ≤ (1 / 2 : ℝ) ^ n then (2 : ℝ) ^ ((n + 1 : ℕ) * (q / 2)) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          by_cases hx1 : 1 ≤ x
          · linarith [show x ^ (-(q / 2)) ≤ 1 by rw [Real.rpow_neg hx.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hx1 (by linarith))]
          · push Not at hx1; set n := Nat.floor (-Real.log x / Real.log 2)
            have hfn : 0 ≤ -Real.log x / Real.log 2 := div_nonneg (neg_nonneg.mpr (Real.log_neg hx hx1).le) hlog2.le
            have hn_lt : n < N := by
              have h := Real.log_lt_log (pow_pos (by norm_num) N) (hxmin_gt.trans_le (Finset.inf'_le _ hr))
              rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h
              exact Nat.cast_lt.mp ((Nat.floor_le hfn).trans_lt ((div_lt_iff₀ hlog2).mpr (by linarith)))
            have hle_n : x ≤ (1 / 2 : ℝ) ^ n := (Real.log_le_log_iff hx (pow_pos (by norm_num) n)).mp (by
              rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
              linarith [(le_div_iff₀ hlog2).mp (Nat.floor_le hfn)])
            have hgt_n : (1 / 2 : ℝ) ^ (n + 1) < x := (Real.log_lt_log_iff (pow_pos (by norm_num) (n + 1)) hx).mp (by
              rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
              push_cast; linarith [(div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one (-Real.log x / Real.log 2))])
            have hsg := Finset.single_le_sum (s := Finset.range N) (f := fun m =>
              if x ≤ (1 / 2 : ℝ) ^ m then (2 : ℝ) ^ ((m + 1 : ℕ) * (q / 2)) else 0)
              (fun _ _ => by split_ifs <;> positivity) (Finset.mem_range.mpr hn_lt)
            rw [ite_eq_left hle_n] at hsg
            have htm : x ^ (-(q / 2)) ≤ (2 : ℝ) ^ ((n + 1 : ℕ) * (q / 2)) :=
              (Real.rpow_le_rpow_of_nonpos (pow_pos (by norm_num) (n + 1)) hgt_n.le (by linarith)).trans_eq (by
                rw [← Real.rpow_natCast (1 / 2 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num), one_div,
                    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring)
            linarith
        have hsum_le := Finset.sum_le_sum hpt
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm] at hsum_le
        have htc : ∀ n ∈ Finset.range N, (∑ r ∈ S, if normalizedSyracuseDensity p 1 α M r ≤ (1 / 2 : ℝ) ^ n
            then (2 : ℝ) ^ ((n + 1 : ℕ) * (q / 2)) else 0) ≤
            (2 : ℝ) ^ (q / 2) * C_q * ρ ^ n * (S.card : ℝ) := fun n _ => by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hpb := (div_le_iff₀ hS_pos).mp (hprob_bd M hM ((1 / 2 : ℝ) ^ n) (pow_pos (by norm_num) n))
          refine (mul_le_mul_of_nonneg_right hpb (by positivity)).trans_eq ?_
          have h2q : ((1 / 2 : ℝ) ^ n) ^ q * (2 : ℝ) ^ ((n + 1 : ℕ) * (q / 2)) =
              (2 : ℝ) ^ (q / 2) * ρ ^ n := by
            dsimp [ρ]; rw [← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul (by norm_num),
              one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
              ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(q / 2))) n,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; push_cast; ring
          rw [show C_q * ((1 / 2 : ℝ) ^ n) ^ q * (S.card : ℝ) * (2 : ℝ) ^ ((n + 1 : ℕ) * (q / 2)) =
            C_q * (((1 / 2 : ℝ) ^ n) ^ q * (2 : ℝ) ^ ((n + 1 : ℕ) * (q / 2))) * (S.card : ℝ) by ring, h2q]; ring
        have hgs : ∑ n ∈ Finset.range N, ρ ^ n ≤ (1 - ρ)⁻¹ := by
          rw [geom_sum_eq hρ_lt1.ne, show ρ ^ N - 1 = -(1 - ρ ^ N) by ring, show ρ - 1 = -(1 - ρ) by ring, neg_div_neg_eq, ← one_div]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : 0 ≤ ρ) N]) (by linarith)
        unfold negMomentSyracuse; rw [one_div, inv_mul_le_iff₀ hS_pos]
        calc _ ≤ (S.card : ℝ) + (2 : ℝ) ^ (q / 2) * C_q * (∑ n ∈ Finset.range N, ρ ^ n) * (S.card : ℝ) :=
              hsum_le.trans (add_le_add le_rfl ((Finset.sum_le_sum htc).trans_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum])))
          _ ≤ (S.card : ℝ) + (2 : ℝ) ^ (q / 2) * C_q * (1 - ρ)⁻¹ * (S.card : ℝ) := by gcongr
          _ = (S.card : ℝ) * C_neg := by dsimp [C_neg]; ring
      have hfl := negative_moment_markov_fekete_floor_ge hp hp_odd hα hCn_pos (by linarith : 0 < q / 2) le_rfl hpos
        (fun M hM => by simpa using hneg_bd M hM)
      convert hfl using 2; field_simp [hq.ne']; ring
    refine le_of_forall_pos_lt_add fun δ₀ hδ₀ => ?_
    set δ := min δ₀ (1 / 2)
    have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
    have hneg_pos : 0 < -Real.log (1 - δ) :=
      neg_pos.mpr (Real.log_neg (by linarith [min_le_right δ₀ (1 / 2)]) (by linarith))
    set q : ℝ := 2 * Real.log (p : ℝ) / (-Real.log (1 - δ)) + 1
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hq_pos : 0 < q := by positivity
    have hgt : 1 - δ < (p : ℝ) ^ (-(2 / q)) := by
      refine (Real.log_lt_log_iff (by linarith [min_le_right δ₀ (1 / 2)]) (Real.rpow_pos_of_pos hp_pos _)).mp ?_
      rw [Real.log_rpow hp_pos]
      have hlt_q : 2 * Real.log (p : ℝ) / (-Real.log (1 - δ)) < q := by dsimp [q]; linarith
      have : 2 * Real.log (p : ℝ) / q < -Real.log (1 - δ) :=
        (div_lt_iff₀ hq_pos).mpr (by have := (div_lt_iff₀ hneg_pos).mp hlt_q; linarith)
      linarith [show -(2 / q) * Real.log (p : ℝ) = -(2 * Real.log (p : ℝ) / q) by ring]
    linarith [hall_q q hq_pos, min_le_left δ₀ (1 / 2)]
  have hle1 : feketeKrasikovFloor p α ≤ 1 := ciSup_le fun M =>
    Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd (fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)) hα)
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
  exact le_antisymm hle1 hge1

/-- **`hbase`-Free `#668` Theorem 4c (`p3_helev_only_implies_fekete_floor_one`):**
Combines `#668` Theorem 4c with Corollary 3b so `helev` alone implies `feketeKrasikovFloor 3 1 = 1`. -/
theorem p3_helev_only_implies_fekete_floor_one
    (helev : ∀ q : ℝ, 0 < q → ∃ A θ : ℝ, 0 ≤ A ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ M : ℕ, 1 ≤ M →
        negMomentSyracuse 3 1 1 (M + 1) q ≤
          A * (negMomentSyracuse 3 1 1 M (q / 2)) ^ 2 + θ * negMomentSyracuse 3 1 1 M q) :
    feketeKrasikovFloor 3 1 = 1 := by
  obtain ⟨_, _, q₀, _, C₀, _, _, _, _, _, hq₀_pos, _, _, hC₀_pos, _, _, _, _, hbase, _, _⟩ :=
    p3_ultrametric_coifman_fefferman_suite
  have hpos : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP 3 (1 + M), 0 < normalizedSyracuseDensity 3 1 1 M r := by
    intro M _ r hr
    have hc1 : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
    have hsd := (p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight hc1 M r hr).1
    rw [← statSyracuseDensity_three_one_eq_kirchhoffWeight hc1 hr] at hsd
    linarith [statSyracuseDensity_three_one_pos hc1 hr]
  exact negative_moment_elevation_implies_fekete_floor_one
    (by decide) (by decide) one_pos hq₀_pos hpos ⟨C₀, hC₀_pos, hbase⟩ helev

/-! ## 2. Theorem 5 (`J-R2`): Sub-Quadratic `(WD_ε) + (H1) ⇒ Q1` (`C = 1` Anchor-Band) -/

/-- **Theorem 5a (`J-R2`: `wd_eps_and_h1_implies_fekete_floor_one`):**
Sub-quadratic weak decoupling `(WD_ε)` plus power-law Laplace tail `(H1)` forces
`feketeKrasikovFloor p α = 1` via the verified `C = 1` anchor-band `[T₁, T₁ / c_min]`
construction and `#668` Theorem 5a (`laplace_markov_stretched_exp_implies_fekete_floor_one`). -/
theorem wd_eps_and_h1_implies_fekete_floor_one {p : ℕ} {α c_min ε C_corr q₀ C_Lap : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hc_pos : 0 < c_min) (hc_lt1 : c_min < 1)
    (hε_pos : 0 < ε) (hC_corr : 1 ≤ C_corr)
    (hq₀_pos : 0 < q₀) (hC_Lap : 0 < C_Lap)
    (hpos1 : ∀ r ∈ coprimeModP p 2, 0 < normalizedSyracuseDensity p 1 α 1 r)
    (hH1 : ∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, 0 < t → laplaceSyracuse p 1 α M t ≤ C_Lap * t ^ (-q₀))
    (hWD : ∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, 0 < t →
      laplaceSyracuse p 1 α (M + 1) t ≤ C_corr * (laplaceSyracuse p 1 α M (c_min * t)) ^ (1 + ε)) :
    feketeKrasikovFloor p α = 1 := by
  -- Choose `δ ∈ (0, 1]` with `(1 + ε) * c_min^δ - 1 ≥ (3/4) * ε`
  have hlogc_neg : Real.log c_min < 0 := Real.log_neg hc_pos hc_lt1
  have hrat_pos : 0 < (1 + (3 / 4 : ℝ) * ε) / (1 + ε) := by positivity
  have hrat_lt1 : (1 + (3 / 4 : ℝ) * ε) / (1 + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set δ : ℝ := min 1 (Real.log ((1 + (3 / 4 : ℝ) * ε) / (1 + ε)) / Real.log c_min)
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos_of_neg_of_neg (Real.log_neg hrat_pos hrat_lt1) hlogc_neg)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hcd_ge : (1 + (3 / 4 : ℝ) * ε) / (1 + ε) ≤ c_min ^ δ := by
    refine (Real.log_le_log_iff hrat_pos (Real.rpow_pos_of_pos hc_pos _)).mp ?_
    rw [Real.log_rpow hc_pos]
    have h1 : δ ≤ Real.log ((1 + (3 / 4 : ℝ) * ε) / (1 + ε)) / Real.log c_min := min_le_right _ _
    have := mul_le_mul_of_nonpos_right h1 hlogc_neg.le
    rwa [div_mul_cancel₀ _ hlogc_neg.ne] at this
  have hmargin : (3 / 4 : ℝ) * ε ≤ (1 + ε) * c_min ^ δ - 1 := by
    have := (div_le_iff₀ (by linarith : 0 < 1 + ε)).mp hcd_ge; linarith
  -- Constant `κ = (2 / ε) * log(2 * C_corr) > 0`
  set κ : ℝ := (2 / ε) * Real.log (2 * C_corr)
  have hκ_pos : 0 < κ := mul_pos (by positivity) (Real.log_pos (by linarith))
  have hκ_step : Real.log C_corr ≤ κ * ((1 + ε) * c_min ^ δ - 1) := by
    have h1 : Real.log C_corr ≤ Real.log (2 * C_corr) := Real.log_le_log (by linarith) (by linarith)
    have h2 : κ * ((3 / 4 : ℝ) * ε) = (3 / 2 : ℝ) * Real.log (2 * C_corr) := by
      dsimp [κ]; field_simp [hε_pos.ne']; ring
    have h3 : 0 ≤ Real.log (2 * C_corr) := (Real.log_pos (by linarith)).le
    have h4 : κ * ((3 / 4 : ℝ) * ε) ≤ κ * ((1 + ε) * c_min ^ δ - 1) := mul_le_mul_of_nonneg_left hmargin hκ_pos.le
    linarith
  -- Choose `T₁ ≥ 1` large enough for both anchor band and `M = 1` base case
  have hm1_pos : 0 < minSyracuseDensity p 1 α 1 := by
    rw [minSyracuseDensity_eq_inf' hp, Finset.lt_inf'_iff]; exact hpos1
  set T₁ : ℝ := max 1 (max (Real.exp ((Real.log C_Lap + κ * c_min ^ (-δ)) / q₀)) (κ / minSyracuseDensity p 1 α 1))
  have hT₁_ge1 : 1 ≤ T₁ := le_max_left _ _
  have hT₁_pos : 0 < T₁ := by linarith
  have hT₁_anch : Real.log C_Lap + κ * c_min ^ (-δ) ≤ q₀ * Real.log T₁ := by
    have h1 : Real.exp ((Real.log C_Lap + κ * c_min ^ (-δ)) / q₀) ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, div_le_iff₀ hq₀_pos] at h2; linarith
  have hT₁_m1 : κ ≤ minSyracuseDensity p 1 α 1 * T₁ := by
    have h1 : κ / minSyracuseDensity p 1 α 1 ≤ T₁ := (le_max_right _ _).trans (le_max_right _ _)
    exact ((div_le_iff₀ hm1_pos).mp h1).trans_eq (mul_comm _ _)
  set η₀ : ℝ := κ * T₁ ^ (-δ)
  have hη₀_pos : 0 < η₀ := by positivity
  -- Verified `C = 1` induction: `∀ M ≥ 1, ∀ t ≥ T₁, laplaceSyracuse p 1 α M t ≤ exp(-η₀ * t^δ)`
  have hind : ∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, T₁ ≤ t →
      laplaceSyracuse p 1 α M t ≤ Real.exp (-η₀ * t ^ δ) := by
    intro M hM; obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    clear hM
    induction k with
    | zero =>
        intro t ht
        have hpt : ∀ r ∈ coprimeModP p 2,
            Real.exp (-t * normalizedSyracuseDensity p 1 α 1 r) ≤ Real.exp (-η₀ * t ^ δ) := by
          intro r hr
          have hr_ge : minSyracuseDensity p 1 α 1 ≤ normalizedSyracuseDensity p 1 α 1 r := by
            rw [minSyracuseDensity_eq_inf' hp]; exact Finset.inf'_le _ hr
          have hpow : (t / T₁) ^ δ ≤ t / T₁ := Real.rpow_le_self_of_one_le (one_le_div hT₁_pos |>.mpr ht) hδ_le1
          have heq : η₀ * t ^ δ = κ * (t / T₁) ^ δ := by
            dsimp [η₀]; rw [Real.div_rpow (by linarith) hT₁_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg hT₁_pos.le]; ring
          have hbound : η₀ * t ^ δ ≤ t * minSyracuseDensity p 1 α 1 := by
            rw [heq]
            calc κ * (t / T₁) ^ δ ≤ κ * (t / T₁) := mul_le_mul_of_nonneg_left hpow hκ_pos.le
              _ ≤ (minSyracuseDensity p 1 α 1 * T₁) * (t / T₁) :=
                    mul_le_mul_of_nonneg_right hT₁_m1 (div_nonneg (by linarith : 0 ≤ t) hT₁_pos.le)
              _ = t * minSyracuseDensity p 1 α 1 := by field_simp [hT₁_pos.ne']
          exact Real.exp_le_exp.mpr (by nlinarith)
        unfold laplaceSyracuse
        have hcard_pos : (0 : ℝ) < ((coprimeModP p 2).card : ℝ) := by
          exact_mod_cast (coprimeModP_nonempty hp (by decide)).card_pos
        calc (1 / ((coprimeModP p 2).card : ℝ)) *
              ∑ r ∈ coprimeModP p 2, Real.exp (-t * normalizedSyracuseDensity p 1 α 1 r)
            ≤ (1 / ((coprimeModP p 2).card : ℝ)) *
              ∑ _r ∈ coprimeModP p 2, Real.exp (-η₀ * t ^ δ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
          _ = Real.exp (-η₀ * t ^ δ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']
    | succ k ih =>
        intro t ht
        by_cases hband : t ≤ T₁ / c_min
        · -- Anchor band `[T₁, T₁ / c_min]` discharged directly by `(H1)`
          have h1 := hH1 (k + 2) (by omega) t (by linarith)
          have ht_le : η₀ * t ^ δ ≤ κ * c_min ^ (-δ) := by
            have hpow := Real.rpow_le_rpow (by linarith) hband hδ_pos.le
            calc η₀ * t ^ δ ≤ η₀ * (T₁ / c_min) ^ δ := mul_le_mul_of_nonneg_left hpow hη₀_pos.le
              _ = κ * c_min ^ (-δ) := by
                    dsimp [η₀]; rw [Real.div_rpow hT₁_pos.le hc_pos.le, div_eq_mul_inv, ← Real.rpow_neg hc_pos.le]
                    rw [show κ * T₁ ^ (-δ) * (T₁ ^ δ * c_min ^ (-δ)) =
                        κ * (T₁ ^ (-δ) * T₁ ^ δ) * c_min ^ (-δ) by ring,
                      ← Real.rpow_add hT₁_pos, neg_add_cancel, Real.rpow_zero, mul_one]
          have hlog_ge : Real.log C_Lap - q₀ * Real.log t ≤ -η₀ * t ^ δ := by
            have hlt_log := Real.log_le_log hT₁_pos ht; nlinarith
          calc laplaceSyracuse p 1 α (k + 2) t
              ≤ C_Lap * t ^ (-q₀) := h1
            _ = Real.exp (Real.log C_Lap - q₀ * Real.log t) := by
                  rw [Real.rpow_def_of_pos (by linarith : 0 < t),
                      show Real.log t * -q₀ = -(q₀ * Real.log t) by ring,
                      sub_eq_add_neg, Real.exp_add, Real.exp_log hC_Lap]
            _ ≤ Real.exp (-η₀ * t ^ δ) := Real.exp_le_exp.mpr hlog_ge
        · -- Inductive step `t > T₁ / c_min` via `(WD_ε)` (`C = 1`!)
          push Not at hband
          have hct_ge : T₁ ≤ c_min * t := by
            have := (div_lt_iff₀ hc_pos).mp hband; linarith
          have hwd := hWD (k + 1) (by omega) t (by linarith)
          have hih := ih (c_min * t) hct_ge
          have hnn : 0 ≤ laplaceSyracuse p 1 α (k + 1) (c_min * t) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          have hpow_le := Real.rpow_le_rpow hnn hih (by linarith : 0 ≤ 1 + ε)
          rw [← Real.exp_mul, Real.mul_rpow hc_pos.le (by linarith : 0 ≤ t)] at hpow_le
          have hηt_ge : κ ≤ η₀ * t ^ δ := by
            have hpow := Real.rpow_le_rpow hT₁_pos.le ht hδ_pos.le
            calc κ = η₀ * T₁ ^ δ := by
                    dsimp [η₀]; rw [mul_assoc, ← Real.rpow_add hT₁_pos, neg_add_cancel, Real.rpow_zero, mul_one]
              _ ≤ η₀ * t ^ δ := mul_le_mul_of_nonneg_left hpow hη₀_pos.le
          calc laplaceSyracuse p 1 α (k + 2) t
              ≤ C_corr * Real.exp (-η₀ * (c_min ^ δ * t ^ δ) * (1 + ε)) :=
                  hwd.trans (mul_le_mul_of_nonneg_left hpow_le (by linarith))
            _ = Real.exp (Real.log C_corr - η₀ * t ^ δ * ((1 + ε) * c_min ^ δ)) := by
                  rw [← Real.exp_log (by linarith : 0 < C_corr), ← Real.exp_add]; congr 1; rw [Real.log_exp]; ring
            _ ≤ Real.exp (-η₀ * t ^ δ) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hmg : 0 ≤ (1 + ε) * c_min ^ δ - 1 := by linarith
                  nlinarith
  -- Extend to all `t ≥ 0` with constant `exp κ` and apply `#668` Theorem 5a
  have hlap_all : ∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, 0 ≤ t →
      laplaceSyracuse p 1 α M t ≤ Real.exp κ * Real.exp (-η₀ * t ^ δ) := by
    intro M hM t ht
    by_cases hT : T₁ ≤ t
    · calc laplaceSyracuse p 1 α M t ≤ Real.exp (-η₀ * t ^ δ) := hind M hM t hT
        _ ≤ Real.exp κ * Real.exp (-η₀ * t ^ δ) :=
              le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hκ_pos.le)
    · push Not at hT
      have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := by
        exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
      have hle1_lap : laplaceSyracuse p 1 α M t ≤ 1 := by
        unfold laplaceSyracuse
        calc (1 / ((coprimeModP p (1 + M)).card : ℝ)) *
              ∑ r ∈ coprimeModP p (1 + M), Real.exp (-t * normalizedSyracuseDensity p 1 α M r)
            ≤ (1 / ((coprimeModP p (1 + M)).card : ℝ)) * ∑ _r ∈ coprimeModP p (1 + M), (1 : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr =>
                  Real.exp_le_one_iff.mpr (by
                    have := normalizedSyracuseDensity_nonneg_on (c := 1) hp hα hr; nlinarith))
                  (by positivity)
          _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp [hcard_pos.ne']
      have hpow_le : η₀ * t ^ δ ≤ κ := by
        have h1 := Real.rpow_le_rpow ht hT.le hδ_pos.le
        calc η₀ * t ^ δ ≤ η₀ * T₁ ^ δ := mul_le_mul_of_nonneg_left h1 hη₀_pos.le
          _ = κ := by
                dsimp [η₀]; rw [mul_assoc, ← Real.rpow_add hT₁_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hprod_ge : 1 ≤ Real.exp κ * Real.exp (-η₀ * t ^ δ) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      exact hle1_lap.trans hprod_ge
  exact laplace_markov_stretched_exp_implies_fekete_floor_one
    hp hp_odd hα (Real.exp_pos κ) hη₀_pos hδ_pos hlap_all

/-- **Theorem 5b (`p3_wd_eps_implies_fekete_floor_one`):**
On `p = 3, α = 1`, `(WD_ε)` alone implies `feketeKrasikovFloor 3 1 = 1` (discharging `(H1)`
unconditionally via Corollary 3c). -/
theorem p3_wd_eps_implies_fekete_floor_one {c_min ε C_corr : ℝ}
    (hc_pos : 0 < c_min) (hc_lt1 : c_min < 1) (hε_pos : 0 < ε) (hC_corr : 1 ≤ C_corr)
    (hWD : ∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, 0 < t →
      laplaceSyracuse 3 1 1 (M + 1) t ≤ C_corr * (laplaceSyracuse 3 1 1 M (c_min * t)) ^ (1 + ε)) :
    feketeKrasikovFloor 3 1 = 1 := by
  obtain ⟨_, _, q₀, _, _, C_Lap, _, _, _, _, hq₀_pos, _, _, _, hCLap_pos, _, _, _, _, hH1, _⟩ :=
    p3_ultrametric_coifman_fefferman_suite
  have hpos1 : ∀ r ∈ coprimeModP 3 2, 0 < normalizedSyracuseDensity 3 1 1 1 r := fun r hr => by
    have hc1 : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
    have hsd := (p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight hc1 1 r hr).1
    have hst := statSyracuseDensity_three_one_eq_kirchhoffWeight (M := 1) hc1 hr
    have hpos := statSyracuseDensity_three_one_pos (M := 1) hc1 hr
    rw [← hst] at hsd; linarith
  exact wd_eps_and_h1_implies_fekete_floor_one
    (by decide) (by decide) one_pos hc_pos hc_lt1 hε_pos hC_corr hq₀_pos hCLap_pos hpos1 hH1 hWD

/-! ## 3. Theorem 6 (`K-R5`): Exact Odometer-Average Coarse-Annihilation Identity -/

/-- General odd-prime odometer-orbit shift formula: if `2^Δ = 1 + q * p^k` (`k ≥ 1`), then
`ψ_Δ^{[j]}(u) % p^k = (u + j * q * p^{k-1}) % p^k` for every `j : ℕ`. -/
lemma odometerShiftModP_iterate_mod {p k Δ q u : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hpow : 2 ^ Δ = 1 + q * p ^ k) :
    ∀ j : ℕ, ((odometerShiftModP p k Δ)^[j] u) % p ^ k = (u + j * q * p ^ (k - 1)) % p ^ k := by
  have hpk : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hdiv : (2 ^ Δ - 1) / p = q * p ^ (k - 1) := by
    have hsub : 2 ^ Δ - 1 = p * (q * p ^ (k - 1)) := by
      rw [hpow, Nat.add_sub_cancel_left, hpk]; ring
    rw [hsub, Nat.mul_div_cancel_left _ hp.pos]
  intro j; induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', odometerShiftModP, Nat.mod_mod, hdiv]
      have hstep : (2 ^ Δ * ((odometerShiftModP p k Δ)^[j] u) + q * p ^ (k - 1)) % p ^ k =
          (2 ^ Δ * (u + j * q * p ^ (k - 1)) + q * p ^ (k - 1)) % p ^ k := by
        rw [Nat.add_mod, Nat.mul_mod (2 ^ Δ), ih, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hstep, hpow]
      have hexp : (1 + q * p ^ k) * (u + j * q * p ^ (k - 1)) + q * p ^ (k - 1) =
          (u + (j + 1) * q * p ^ (k - 1)) + (q * u + j * q ^ 2 * p ^ (k - 1)) * p ^ k := by ring
      rw [hexp, Nat.add_mul_mod_self_right]

/-- **Theorem 6a (`K-R5`: `odometer_orbit_sum_eq_fibre_sum`):**
If `2^Δ = 1 + q * p^k` (`p` prime, `k ≥ 1`, `p ∤ q`), then averaging any mod-`p^k`-periodic
function along the `p`-point odometer orbit equals its top-digit fibre average. -/
theorem odometer_orbit_sum_eq_fibre_sum {p k Δ q u : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hpow : 2 ^ Δ = 1 + q * p ^ k) (hq : q % p ≠ 0)
    (f : ℕ → ℝ) (hf : ∀ x, f (x % p ^ k) = f x) :
    ∑ j ∈ Finset.range p, f ((odometerShiftModP p k Δ)^[j] u) =
      ∑ t ∈ Finset.range p, f (u % p ^ (k - 1) + t * p ^ (k - 1)) := by
  have hpk : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hdiv_u : u % p ^ k = u % p ^ (k - 1) + ((u % p ^ k) / p ^ (k - 1)) * p ^ (k - 1) := by
    have hm : (u % p ^ k) % p ^ (k - 1) = u % p ^ (k - 1) := Nat.mod_mod_of_dvd u (Nat.pow_dvd_pow p (by omega))
    have hd := Nat.mod_add_div (u % p ^ k) (p ^ (k - 1))
    rw [hm] at hd; linarith
  set c₀ := (u % p ^ k) / p ^ (k - 1)
  have hmod_j : ∀ j : ℕ, (u + j * q * p ^ (k - 1)) % p ^ k =
      u % p ^ (k - 1) + ((c₀ + j * q) % p) * p ^ (k - 1) := fun j => by
    have h1 : (u + j * q * p ^ (k - 1)) % p ^ k = (u % p ^ k + j * q * p ^ (k - 1)) % p ^ k := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [h1, hdiv_u]
    have hdm := Nat.mod_add_div (c₀ + j * q) p
    have heq : u % p ^ (k - 1) + c₀ * p ^ (k - 1) + j * q * p ^ (k - 1) =
        u % p ^ (k - 1) + ((c₀ + j * q) % p) * p ^ (k - 1) + ((c₀ + j * q) / p) * p ^ k := by
      rw [hpk]; linear_combination -((p ^ (k - 1)) * hdm)
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    rw [hpk]
    have h1l : u % p ^ (k - 1) < p ^ (k - 1) := Nat.mod_lt _ (pow_pos hp.pos _)
    have h2l : (c₀ + j * q) % p + 1 ≤ p := Nat.mod_lt _ hp.pos
    calc u % p ^ (k - 1) + ((c₀ + j * q) % p) * p ^ (k - 1)
        < p ^ (k - 1) + ((c₀ + j * q) % p) * p ^ (k - 1) := Nat.add_lt_add_right h1l _
      _ = ((c₀ + j * q) % p + 1) * p ^ (k - 1) := by ring
      _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_right _ h2l
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr (Nat.dvd_iff_mod_eq_zero.not.mpr hq)).symm
  refine Finset.sum_nbij (fun j => (c₀ + j * q) % p)
    (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
    (fun j₁ hj₁ j₂ hj₂ heq => by
      have hm1 : c₀ + j₁ * q ≡ c₀ + j₂ * q [MOD p] := heq
      have hm2 : j₁ * q ≡ j₂ * q [MOD p] := Nat.ModEq.add_left_cancel' c₀ hm1
      have hm3 : j₁ ≡ j₂ [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop.symm hm2
      exact hm3.eq_of_lt_of_lt (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂))
    (fun t ht => by
      have ht_lt : t < p := Finset.mem_range.mp ht
      have hbez := Nat.gcd_eq_gcd_ab q p
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      let j := ((((t : ℤ) - (c₀ : ℤ)) * Nat.gcdA q p) % (p : ℤ)).toNat
      have hjp : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hjz : (j : ℤ) = (((t : ℤ) - (c₀ : ℤ)) * Nat.gcdA q p) % (p : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hjp.ne')
      have hj_lt : j < p := by exact_mod_cast (hjz.symm ▸ Int.emod_lt_of_pos _ hjp)
      refine ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr hj_lt), ?_⟩
      have hm : ((c₀ + j * q : ℕ) : ℤ) ≡ (t : ℤ) [ZMOD (p : ℤ)] := by
        have hq_inv : Nat.gcdA q p * (q : ℤ) ≡ 1 [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr ⟨Nat.gcdB q p, by linarith⟩
        have hj_mod : (j : ℤ) ≡ (((t : ℤ) - (c₀ : ℤ)) * Nat.gcdA q p) [ZMOD (p : ℤ)] := by
          rw [hjz]; exact Int.mod_modEq _ _
        have h1 : (j : ℤ) * (q : ℤ) ≡ ((t : ℤ) - (c₀ : ℤ)) * (Nat.gcdA q p * (q : ℤ)) [ZMOD (p : ℤ)] := by
          simpa [mul_assoc] using hj_mod.mul_right (q : ℤ)
        have h2 : ((t : ℤ) - (c₀ : ℤ)) * (Nat.gcdA q p * (q : ℤ)) ≡ (t : ℤ) - (c₀ : ℤ) [ZMOD (p : ℤ)] := by
          simpa [mul_one] using hq_inv.mul_left ((t : ℤ) - (c₀ : ℤ))
        have h3 := (h1.trans h2).add_left (c₀ : ℤ)
        push_cast; simpa [add_comm] using h3
      have hmod := Int.natCast_modEq_iff.mp hm
      change (c₀ + j * q) % p = t % p at hmod
      rwa [Nat.mod_eq_of_lt ht_lt] at hmod)
    (fun j _ => by
      rw [← hf ((odometerShiftModP p k Δ)^[j] u), odometerShiftModP_iterate_mod hp hk hpow j, hmod_j j])

/-- **Theorem 6b (`K-R5`: `p3_odometer_coarse_annihilation`):**
Using public `padicValNat_three_two_pow_period`, for every `k ≥ 1`, `Δ = 2 * 3^(k - 1)` satisfies
`padicValNat 3 (2^Δ - 1) = k`, and the `3`-point odometer average annihilates every mod-`3^k`
function with zero top-trit fibre sum (including level-`k` martingale differences). -/
theorem p3_odometer_coarse_annihilation {k u : ℕ} (hk : 1 ≤ k)
    (f : ℕ → ℝ) (hf : ∀ x, f (x % 3 ^ k) = f x)
    (hmean0 : f (u % 3 ^ (k - 1)) + f (u % 3 ^ (k - 1) + 3 ^ (k - 1)) + f (u % 3 ^ (k - 1) + 2 * 3 ^ (k - 1)) = 0) :
    padicValNat 3 (2 ^ (2 * 3 ^ (k - 1)) - 1) = k ∧
    (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f ((odometerShiftModP 3 k (2 * 3 ^ (k - 1)))^[j] u) = 0 := by
  refine ⟨padicValNat_three_two_pow_period hk, ?_⟩
  obtain ⟨q, hpow, hq3⟩ := two_pow_two_mul_three_pow_sub_one_eq_mul_three_pow hk
  rw [odometer_orbit_sum_eq_fibre_sum (by decide) hk hpow hq3 f hf]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, add_zero, one_mul]
  rw [hmean0, mul_zero]

/-- **Theorem 6c (`K-R5`: `odd_prime_odometer_val1_coarse_annihilation`):**
For any odd prime `p ≥ 3` and `Δ ≥ 1` with `padicValNat p (2^Δ - 1) = 1`, the `p`-point odometer
average annihilates every mod-`p` mean-zero function. -/
theorem odd_prime_odometer_val1_coarse_annihilation {p Δ u : ℕ}
    (hp : p.Prime) (hval : padicValNat p (2 ^ Δ - 1) = 1)
    (f : ℕ → ℝ) (hf : ∀ x, f (x % p) = f x)
    (hmean0 : ∑ t ∈ Finset.range p, f t = 0) :
    (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, f ((odometerShiftModP p 1 Δ)^[j] u) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hne0 : 2 ^ Δ - 1 ≠ 0 := fun hz => by simp [padicValNat, hz] at hval
  have hmult : multiplicity p (2 ^ Δ - 1) = 1 := by simpa [padicValNat] using hval
  have hdvd : p ∣ (2 ^ Δ - 1) := by
    have hp1 : p ^ 1 ∣ 2 ^ Δ - 1 := by
      have h := pow_multiplicity_dvd p (2 ^ Δ - 1); rwa [hmult] at h
    simpa using hp1
  obtain ⟨q, hq⟩ := hdvd
  have hq_ndvd : q % p ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0
    have hd2 : p ^ 2 ∣ 2 ^ Δ - 1 := ⟨m, by rw [hq, hm]; ring⟩
    have hge2 : 2 ≤ multiplicity p (2 ^ Δ - 1) := (multiplicity_dvd_iff_le hne0).mp hd2
    omega
  have hpow : 2 ^ Δ = 1 + q * p ^ 1 := by
    have hge1 : 1 ≤ 2 ^ Δ := Nat.one_le_two_pow; rw [pow_one, mul_comm q p]; omega
  rw [odometer_orbit_sum_eq_fibre_sum hp le_rfl hpow hq_ndvd f (by simpa using hf)]
  simp only [Nat.sub_self, pow_zero, Nat.mod_one, zero_add, mul_one, hmean0, mul_zero]

/-! ## 4. Principal Declaration `#669` -/

/-- **Principal Declaration `#669`
(`krasikov_ultrametric_muckenhoupt_coifman_fefferman_and_cv0_core`):**
Bundles exact `[2/7, 11/7]` Tree-Doubling monotonicity (`K-R1`), universal all-odd-prime
ultrametric ball convex domination (`K-R2`), pure-`Finset` Ultrametric Coifman-Fefferman with
polynomial small-ball decay, uniform `A_{1+1/q₀}`, unconditional `hbase`, power-law Laplace decay,
and uniform Log-BMO (`K-R3`), concrete `2`-branch cover and `(CV₀) ⇒ Q1` (`K-R4`), sub-quadratic
`C = 1` anchor-band `(WD_ε) ⇒ Q1` (`J-R2`), and exact odometer coarse-annihilation (`K-R5`)
(`collatz_conjecture_closed = false`). -/
theorem krasikov_ultrametric_muckenhoupt_coifman_fefferman_and_cv0_core :
    -- (K-R1) Exact `[2/7, 11/7]` Tree-Doubling monotonicity on `p = 3, α = 1`
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ M : ℕ, ∀ r ∈ coprimeModP 3 (1 + M + 1),
      (2 / 7 : ℝ) * statSyracuseDensity 3 c 1 M (r % 3 ^ (1 + M)) ≤ statSyracuseDensity 3 c 1 (M + 1) r ∧
      statSyracuseDensity 3 c 1 (M + 1) r ≤ (11 / 7 : ℝ) * statSyracuseDensity 3 c 1 M (r % 3 ^ (1 + M))) ∧
    -- (K-R2) Uniform `RH_{3/2}` on `p = 3, α = 1`
    (∃ C_RH : ℝ, 1 ≤ C_RH ∧ ∀ {c : ℤ} {M k r₀ : ℕ},
      ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
      ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ)) ≤
        C_RH * (statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))) ^ (3 / 2 : ℝ)) ∧
    -- (K-R3) Pure-`Finset` Coifman-Fefferman: small-ball, `A_{1+1/q₀}`, `hbase`, Laplace, Log-BMO
    (∃ α₀ qStar q₀ C_A C₀ C_Lap C_BMO : ℝ,
      0 < α₀ ∧ α₀ < 1 ∧ 0 < qStar ∧ 0 < q₀ ∧ q₀ < qStar ∧
      0 < C_A ∧ 0 < C₀ ∧ 0 < C_Lap ∧ 0 < C_BMO ∧
      (∀ M : ℕ, 1 ≤ M → negMomentSyracuse 3 1 1 M q₀ ≤ C₀) ∧
      (∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, 0 < t → laplaceSyracuse 3 1 1 M t ≤ C_Lap * t ^ (-q₀)) ∧
      (∀ {c : ℤ} {M k r₀ : ℕ}, ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
        ballMeanModP 3 M k r₀ (statSyracuseDensity 3 c 1 M) *
          (ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (-q₀))) ^ (1 / q₀) ≤ C_A) ∧
      (∀ {c : ℤ} {M k r₀ : ℕ}, ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
        ballMeanModP 3 M k r₀
          (fun r => |Real.log (statSyracuseDensity 3 c 1 M r) -
            Real.log (statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k)))|) ≤ C_BMO)) ∧
    -- (K-R4) Concrete `2`-branch cover (`c_min = 3/64`) and `hbase`-free `#668` Thm 4c
    (∀ {M r : ℕ}, r ∈ coprimeModP 3 (2 + M) → ∃ w₁ w₂ : ℕ,
      w₁ ∈ coprimeModP 3 (1 + M) ∧ w₂ ∈ coprimeModP 3 (1 + M) ∧ w₁ % 3 = 1 ∧ w₂ % 3 = 2 ∧
      (3 / 64 : ℝ) * (normalizedSyracuseDensity 3 1 1 M w₁ +
        normalizedSyracuseDensity 3 1 1 M w₂) ≤ normalizedSyracuseDensity 3 1 1 (M + 1) r) ∧
    ((∀ q : ℝ, 0 < q → ∃ A θ : ℝ, 0 ≤ A ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ M : ℕ, 1 ≤ M → negMomentSyracuse 3 1 1 (M + 1) q ≤
        A * (negMomentSyracuse 3 1 1 M (q / 2)) ^ 2 + θ * negMomentSyracuse 3 1 1 M q) →
      feketeKrasikovFloor 3 1 = 1) ∧
    -- (J-R2) `(WD_ε) ⇒ Q1` unconditionally on `p = 3, α = 1`
    (∀ {c_min ε C_corr : ℝ}, 0 < c_min → c_min < 1 → 0 < ε → 1 ≤ C_corr →
      (∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, 0 < t →
        laplaceSyracuse 3 1 1 (M + 1) t ≤ C_corr * (laplaceSyracuse 3 1 1 M (c_min * t)) ^ (1 + ε)) →
      feketeKrasikovFloor 3 1 = 1) ∧
    -- (K-R5) Exact odometer coarse-annihilation (`p = 3` all-`k` via LTE)
    (∀ {k u : ℕ}, 1 ≤ k → ∀ f : ℕ → ℝ, (∀ x, f (x % 3 ^ k) = f x) →
      f (u % 3 ^ (k - 1)) + f (u % 3 ^ (k - 1) + 3 ^ (k - 1)) + f (u % 3 ^ (k - 1) + 2 * 3 ^ (k - 1)) = 0 →
      padicValNat 3 (2 ^ (2 * 3 ^ (k - 1)) - 1) = k ∧
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f ((odometerShiftModP 3 k (2 * 3 ^ (k - 1)))^[j] u) = 0) := by
  obtain ⟨α₀, qStar, q₀, C_A, C₀, C_Lap, C_BMO, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, hA, hbase, hLap, hBMO⟩ :=
    p3_ultrametric_coifman_fefferman_suite
  exact ⟨fun hc => statSyracuseDensity_three_one_tree_doubling_sandwich hc,
    p3_uniform_reverse_holder_three_halves,
    ⟨α₀, qStar, q₀, C_A, C₀, C_Lap, C_BMO, h1, h2, h3, h4, h5, h6, h7, h8, h9, hbase, hLap, hA, hBMO⟩,
    fun hr => p3_concrete_two_branch_cover hr,
    p3_helev_only_implies_fekete_floor_one,
    fun hc1 hc2 hε hC hWD => p3_wd_eps_implies_fekete_floor_one hc1 hc2 hε hC hWD,
    fun hk f hf hm => p3_odometer_coarse_annihilation hk f hf hm⟩

end

end CollatzAnalytic.KrasikovUltrametricMuckenhouptAndOdometerCv0Core

-- APAF Bioinformatics | KrasikovUltrametricMuckenhouptAndOdometerCv0Core.lean | Approved | 2026-12-25
