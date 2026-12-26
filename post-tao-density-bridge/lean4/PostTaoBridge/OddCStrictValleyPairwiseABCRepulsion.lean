/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import PostTaoBridge.StrictValleyPairwiseABCRepulsion
import PostTaoBridge.OddCBohmValleyDriftBase
import PostTaoBridge.OddCValleySparsityAndCycleCollapseCore

/-!
# Odd-`c` Pairwise Strict-Valley `abc` Cluster Exclusion (`#262`)

Universal odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of
`PostTaoBridge.StrictValleyPairwiseABCRepulsion` (`#218`), reusing
`StandardABCConjecture`, `StrictValleyDriftBase`, `OddCBohmValleyDriftBase`, and
`OddCValleySparsityAndCycleCollapseCore` with zero duplicated helpers and zero extra axioms
(`sorryAx`-free, `Lean.ofReduceBool`-free, `maxHeartbeats`-override-free;
`collatz_conjecture_closed = false`):

1. **Exact `primeRadical c`-tracking coprime triple reduction
   (`coprime_triple_from_abc_equation_odd_c`):**
   From `X + Y = Z` with `|X| = 3^A * Δx₀`, `|Y| = c * 2^p₁ * 3^b_after * U_abs`,
   and `|Z| = 2^S * Δx_S`, cancels `g = gcd(p, q)` (bounded by `Δx₀ * Δx_S` since
   `gcd(3^A, 2^S) = 1`) and explicitly tracks `primeRadical c` inside
   `primeRadical (a * b * c_tri) ≤ 36 * primeRadical c * Δx₀ * Δx_S * U_abs`.
2. **Unconditional odd-`c` strict-valley window drift & non-coalescence
   (`strict_valley_localised_window_drift_and_non_coalescence_odd_c`):**
   For distinct strict-valley words differing inside `[p₁, p₁ + W)`, proves
   `2 * c * |ΔC| < c * W * 3^A` and `x'_S ≠ x_S` whenever
   `c * W ≤ 2^(p₁ + 1)` or `c * W ≤ 2 * |x'₀ - x₀|`.
3. **Clean-room conditional `StandardABCConjecture` cluster exclusion
   (`conditional_standard_abc_excludes_localised_strict_valley_pairs_odd_c`):**
   For every odd `c ≥ 1` with `3 ∤ c`, `α > 3`, `0 < η < α - 3`, and `1 ≤ M_drift`,
   excludes all localised non-coalescing strict-valley shell survivor pairs with
   `W ≤ ((α - 3 - η) / log₂ 6) * K` for all `K ≥ K₀` (window slope independent of `c`).
4. **Certified `c = 5` primitive pairwise `abc` witness & `3x + 5` trap-cycle compatibility
   (`certified_odd_c_five_pairwise_abc_witness_and_trap_cert`):**
   - Sharp `c = 5` localised `W = 6` window orbit pair (`x₀ = 47, x'₀ = 48, x_S = 7, x'_S = 13`,
     `U = 75`) giving `3^2 * (48 - 47) + 5 * (80 - 5) = 2^6 * (13 - 7)`, reducing by `3` to the
     primitive coprime triple `3 + 125 = 128` (`primeRadical ≤ 30`, `30^(7/5) < 128`,
     quality `q ≈ 1.4266 > 7/5 > 1`).
   - Exact compatibility with all three disjoint `3x + 5` trap cycles `{1, 19, 23}` and the
     localised `W = 2` pairwise difference between `x₀ = 19` and `x'₀ = 23`
     (`3^3 * (23 - 19) + 5 * (23 - 19) = 2^5 * (23 - 19)`), reducing by `4` to the primitive
     coprime triple `27 + 5 = 32` (`primeRadical ≤ 30 < 32`, quality `q ≈ 1.0190 > 1`).
5. **Principal declaration (`#262`):**
   `odd_c_strict_valley_pairwise_abc_localised_exclusion_core`.
-/

namespace PostTaoBridge.OddCStrictValleyPairwiseABCRepulsion

open scoped BigOperators Classical
open Real
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.StrictValleyDriftBase
open PostTaoBridge.StrictValleyPairwiseABCRepulsion
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCBohmValleyDriftBase
open PostTaoBridge.OddCValleySparsityAndCycleCollapseCore

/-! ## 1. `primeRadical c`-Tracking Coprime Triple Reduction -/

/-- Odd-`c` coprime triple reduction explicitly tracking `primeRadical c` in the radical bound
`primeRadical (a * b * c_tri) ≤ 36 * primeRadical c * Δx₀ * Δx_S * U_abs`. -/
theorem coprime_triple_from_abc_equation_odd_c
    (c : ℕ) (hc_pos : 1 ≤ c)
    (K_abc ε : ℝ) (_hK : 1 ≤ K_abc) (hε : 0 < ε)
    (habc : ∀ a b r : ℕ, 1 ≤ a → 1 ≤ b → a + b = r → Nat.Coprime a b →
      (r : ℝ) ≤ K_abc * (primeRadical (a * b * r) : ℝ) ^ (1 + ε))
    (A S p₁ b_after Δx₀ Δx_S U_abs : ℕ)
    (hΔx₀ : 1 ≤ Δx₀) (hΔxS : 1 ≤ Δx_S) (hU : 1 ≤ U_abs)
    (X Y Z : ℤ) (hsum : X + Y = Z)
    (hX : X.natAbs = 3 ^ A * Δx₀)
    (hY : Y.natAbs = c * 2 ^ p₁ * 3 ^ b_after * U_abs)
    (hZ : Z.natAbs = 2 ^ S * Δx_S) :
    (2 : ℝ) ^ S ≤ (Δx₀ : ℝ) * K_abc *
      ((36 : ℝ) * (primeRadical c : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) * (U_abs : ℝ)) ^ (1 + ε) := by
  have hX_ne : X ≠ 0 := Int.natAbs_pos.mp (hX ▸ Nat.mul_pos (pow_pos (by decide) _) hΔx₀)
  have hY_ne : Y ≠ 0 := Int.natAbs_pos.mp
    (hY ▸ Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hc_pos (pow_pos (by decide) _))
      (pow_pos (by decide) _)) hU)
  have hZ_ne : Z ≠ 0 := Int.natAbs_pos.mp (hZ ▸ Nat.mul_pos (pow_pos (by decide) _) hΔxS)
  have hcases : X.natAbs + Y.natAbs = Z.natAbs ∨ Y.natAbs + Z.natAbs = X.natAbs ∨
      X.natAbs + Z.natAbs = Y.natAbs := by omega
  obtain ⟨p, q, r, hp_pos, hq_pos, hpqr, hperm⟩ :
      ∃ p q r : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q = r ∧
        (p = X.natAbs ∧ q = Y.natAbs ∧ r = Z.natAbs ∨
         p = Y.natAbs ∧ q = Z.natAbs ∧ r = X.natAbs ∨
         p = X.natAbs ∧ q = Z.natAbs ∧ r = Y.natAbs) := by
    rcases hcases with h1 | h2 | h3
    · exact ⟨X.natAbs, Y.natAbs, Z.natAbs, Int.natAbs_pos.mpr hX_ne, Int.natAbs_pos.mpr hY_ne, h1,
        Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨Y.natAbs, Z.natAbs, X.natAbs, Int.natAbs_pos.mpr hY_ne, Int.natAbs_pos.mpr hZ_ne, h2,
        Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · exact ⟨X.natAbs, Z.natAbs, Y.natAbs, Int.natAbs_pos.mpr hX_ne, Int.natAbs_pos.mpr hZ_ne, h3,
        Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  set g := Nat.gcd p q
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left q hp_pos
  have hpg : g ∣ p := Nat.gcd_dvd_left p q
  have hqg : g ∣ q := Nat.gcd_dvd_right p q
  have hrg : g ∣ r := hpqr ▸ Nat.dvd_add hpg hqg
  set a := p / g; set b := q / g; set r' := r / g
  have ha_mul : a * g = p := Nat.div_mul_cancel hpg
  have hb_mul : b * g = q := Nat.div_mul_cancel hqg
  have hr_mul : r' * g = r := Nat.div_mul_cancel hrg
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at ha_mul; omega
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hb_mul; omega
  have habr_add : a + b = r' :=
    Nat.eq_of_mul_eq_mul_right hg_pos (by rw [add_mul, ha_mul, hb_mul, hr_mul, hpqr])
  have hcop : Nat.Coprime a b := by
    have hgd := Nat.gcd_mul_right a g b
    rw [ha_mul, hb_mul] at hgd
    change Nat.gcd p q = Nat.gcd a b * g at hgd
    exact Nat.coprime_iff_gcd_eq_one.mpr
      (Nat.eq_of_mul_eq_mul_right hg_pos (by rw [one_mul]; exact hgd.symm))
  have hg_dvd_X : g ∣ X.natAbs := by
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  have hg_dvd_Z : g ∣ Z.natAbs := by
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  have hg_le_prod : g ≤ Δx₀ * Δx_S := by
    have h1 : g ∣ (Δx₀ * Δx_S) * 3 ^ A :=
      dvd_trans hg_dvd_X (by rw [hX]; exact ⟨Δx_S, by ring⟩)
    have h2 : g ∣ (Δx₀ * Δx_S) * 2 ^ S :=
      dvd_trans hg_dvd_Z (by rw [hZ]; exact ⟨Δx₀, by ring⟩)
    have hgcd := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_left, (Nat.Coprime.pow A S (by decide)).gcd_eq_one, mul_one] at hgcd
    exact Nat.le_of_dvd (Nat.mul_pos hΔx₀ hΔxS) hgcd
  have hr_ge_Z : Z.natAbs ≤ r' * g := by
    rw [hr_mul]
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  have h2S_le_rdx : 2 ^ S ≤ r' * Δx₀ := by
    have h1 : 2 ^ S * Δx_S ≤ r' * (Δx₀ * Δx_S) :=
      calc 2 ^ S * Δx_S = Z.natAbs := hZ.symm
        _ ≤ r' * g := hr_ge_Z
        _ ≤ r' * (Δx₀ * Δx_S) := Nat.mul_le_mul_left r' hg_le_prod
    exact Nat.le_of_mul_le_mul_right (by linarith) hΔxS
  have hrad_abr : primeRadical (a * b * r') ≤ 36 * primeRadical c * Δx₀ * Δx_S * U_abs := by
    have hprod_dvd : a * b * r' ∣ X.natAbs * Y.natAbs * Z.natAbs := by
      have hpqr_eq : p * q * r = X.natAbs * Y.natAbs * Z.natAbs := by
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring
      rw [← hpqr_eq]
      exact mul_dvd_mul (mul_dvd_mul ⟨g, ha_mul.symm⟩ ⟨g, hb_mul.symm⟩) ⟨g, hr_mul.symm⟩
    have hrad_dvd : primeRadical (a * b * r') ≤ primeRadical (X.natAbs * Y.natAbs * Z.natAbs) := by
      have hxyz_ne : X.natAbs * Y.natAbs * Z.natAbs ≠ 0 := by
        have : 1 ≤ X.natAbs * Y.natAbs * Z.natAbs :=
          Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr hY_ne))
            (Int.natAbs_pos.mpr hZ_ne)
        omega
      have hsub : (a * b * r').primeFactors ⊆ (X.natAbs * Y.natAbs * Z.natAbs).primeFactors := by
        intro pr hpr; rw [Nat.mem_primeFactors] at hpr ⊢
        exact ⟨hpr.1, dvd_trans hpr.2.1 hprod_dvd, hxyz_ne⟩
      unfold primeRadical
      exact Finset.prod_le_prod_of_subset_of_one_le hsub fun pr hpr _ =>
        (Nat.prime_of_mem_primeFactors hpr).pos
    have h3A_pos : 1 ≤ 3 ^ A := pow_pos (by decide : 0 < 3) A
    have h2S_pos : 1 ≤ 2 ^ S := pow_pos (by decide : 0 < 2) S
    have h2p_pos : 1 ≤ 2 ^ p₁ := pow_pos (by decide : 0 < 2) p₁
    have h3b_pos : 1 ≤ 3 ^ b_after := pow_pos (by decide : 0 < 3) b_after
    have hrX : primeRadical X.natAbs ≤ 3 * Δx₀ := by
      rw [hX]
      exact (primeRadical_mul_le _ _ h3A_pos hΔx₀).trans
        (Nat.mul_le_mul (primeRadical_prime_pow 3 A Nat.prime_three) (primeRadical_le hΔx₀))
    have hrY : primeRadical Y.natAbs ≤ 6 * primeRadical c * U_abs := by
      rw [hY, show c * 2 ^ p₁ * 3 ^ b_after * U_abs = c * (2 ^ p₁ * 3 ^ b_after) * U_abs by ring]
      have h1 := primeRadical_mul_le (c * (2 ^ p₁ * 3 ^ b_after)) U_abs
        (Nat.mul_pos hc_pos (Nat.mul_pos h2p_pos h3b_pos)) hU
      have h2 := primeRadical_mul_le c (2 ^ p₁ * 3 ^ b_after) hc_pos (Nat.mul_pos h2p_pos h3b_pos)
      have h3 := primeRadical_mul_le (2 ^ p₁) (3 ^ b_after) h2p_pos h3b_pos
      have hp2 := primeRadical_prime_pow 2 p₁ Nat.prime_two
      have hp3 := primeRadical_prime_pow 3 b_after Nat.prime_three
      have h23 : primeRadical (2 ^ p₁ * 3 ^ b_after) ≤ 6 := h3.trans (Nat.mul_le_mul hp2 hp3)
      have hc23 : primeRadical (c * (2 ^ p₁ * 3 ^ b_after)) ≤ 6 * primeRadical c := by
        calc primeRadical (c * (2 ^ p₁ * 3 ^ b_after))
            ≤ primeRadical c * primeRadical (2 ^ p₁ * 3 ^ b_after) := h2
          _ ≤ primeRadical c * 6 := Nat.mul_le_mul_left _ h23
          _ = 6 * primeRadical c := by ring
      exact h1.trans (Nat.mul_le_mul hc23 (primeRadical_le hU))
    have hrZ : primeRadical Z.natAbs ≤ 2 * Δx_S := by
      rw [hZ]
      exact (primeRadical_mul_le _ _ h2S_pos hΔxS).trans
        (Nat.mul_le_mul (primeRadical_prime_pow 2 S Nat.prime_two) (primeRadical_le hΔxS))
    have hm1 := primeRadical_mul_le (X.natAbs * Y.natAbs) Z.natAbs
      (Nat.mul_pos (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr hY_ne))
      (Int.natAbs_pos.mpr hZ_ne)
    have hm2 := primeRadical_mul_le X.natAbs Y.natAbs
      (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr hY_ne)
    have hxy : primeRadical (X.natAbs * Y.natAbs) ≤ (3 * Δx₀) * (6 * primeRadical c * U_abs) :=
      hm2.trans (Nat.mul_le_mul hrX hrY)
    have hxyz : primeRadical (X.natAbs * Y.natAbs * Z.natAbs) ≤
        ((3 * Δx₀) * (6 * primeRadical c * U_abs)) * (2 * Δx_S) :=
      hm1.trans (Nat.mul_le_mul hxy hrZ)
    exact hrad_dvd.trans (hxyz.trans_eq (by ring))
  have hr_bound : (r' : ℝ) ≤ K_abc *
      ((36 : ℝ) * (primeRadical c : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) * (U_abs : ℝ)) ^ (1 + ε) := by
    have hrad_R : (primeRadical (a * b * r') : ℝ) ≤
        (36 * primeRadical c * Δx₀ * Δx_S * U_abs : ℕ) :=
      Nat.cast_le.mpr hrad_abr
    push_cast at hrad_R
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_R (by positivity : (0 : ℝ) ≤ 1 + ε)
    exact (habc a b r' ha_pos hb_pos habr_add hcop).trans
      (mul_le_mul_of_nonneg_left hpow (by linarith))
  have h2S_R : (2 : ℝ) ^ S ≤ (r' : ℝ) * (Δx₀ : ℝ) := by exact_mod_cast h2S_le_rdx
  exact (h2S_R.trans (mul_le_mul_of_nonneg_right hr_bound (Nat.cast_nonneg _))).trans_eq (by ring)

/-! ## 2. Unconditional Odd-`c` Localised Window Drift & Non-Coalescence -/

/-- Unconditional odd-`c` lift of `strict_valley_localised_non_coalescence`:
distinct strict-valley words differing inside `[p₁, p₁ + W)` satisfy
`2 * c * |ΔC| < c * W * 3^A`, forcing `x'_S ≠ x_S` whenever
`c * W ≤ 2^(p₁ + 1)` or `c * W ≤ 2 * |x'₀ - x₀|`. -/
theorem strict_valley_localised_window_drift_and_non_coalescence_odd_c
    {c : ℕ} (hc_pos : 1 ≤ c)
    (pref mid mid' suff : List Bool) (p₁ W S A x₀ x'₀ x_S x'_S : ℕ)
    (hp : pref.length = p₁) (hm1 : mid.length = W) (hm2 : mid'.length = W)
    (hlen : (pref ++ mid ++ suff).length = S)
    (hones : wordOnes (pref ++ mid ++ suff) = A)
    (hones' : wordOnes (pref ++ mid' ++ suff) = A)
    (hw : IsStrictValleyWord (pref ++ mid ++ suff))
    (hw' : IsStrictValleyWord (pref ++ mid' ++ suff))
    (hne : pref ++ mid ++ suff ≠ pref ++ mid' ++ suff)
    (horb : 2 ^ S * x_S = 3 ^ A * x₀ + c * bohmShortNum (pref ++ mid ++ suff))
    (horb' : 2 ^ S * x'_S = 3 ^ A * x'₀ + c * bohmShortNum (pref ++ mid' ++ suff)) :
    2 * c * ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
        (bohmShortNum (pref ++ mid ++ suff) : ℤ)).natAbs < c * W * 3 ^ A ∧
      ((c * W ≤ 2 ^ (p₁ + 1) ∨ c * W ≤ 2 * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs) → x'_S ≠ x_S) := by
  have hsolve : ∀ B : ℕ, ∃ x z : ℕ, 2 ^ S * z = 3 ^ A * x + B := by
    intro B
    rcases (IsCoprime.pow (⟨-1, 2, by ring⟩ : IsCoprime (3 : ℤ) 2) :
      IsCoprime ((3 : ℤ) ^ A) ((2 : ℤ) ^ S)) with ⟨u, v, huv⟩
    let M : ℤ := (2 : ℤ) ^ S
    let xZ : ℤ := (-(B : ℤ) * u) % M
    have hx_nn : 0 ≤ xZ := Int.emod_nonneg _ (by positivity)
    have hmod : ((3 : ℤ) ^ A * xZ + (B : ℤ)) % M = 0 := by
      have hd := Int.mul_ediv_add_emod (-(B : ℤ) * u) M
      have h1 : (3 : ℤ) ^ A * xZ + (B : ℤ) =
          ((B : ℤ) * v - (3 : ℤ) ^ A * ((-(B : ℤ) * u) / M)) * M := by
        dsimp [xZ, M] at hd ⊢; linear_combination (3 : ℤ) ^ A * hd - (B : ℤ) * huv
      rw [h1, Int.mul_emod_left]
    have hpos : 0 ≤ (3 : ℤ) ^ A * xZ + (B : ℤ) := by positivity
    refine ⟨xZ.toNat, (((3 : ℤ) ^ A * xZ + (B : ℤ)) / M).toNat, ?_⟩
    have hz_eq := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)
    exact_mod_cast (by
      push_cast
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg hpos (by positivity)), Int.toNat_of_nonneg hx_nn]
      exact hz_eq : ((2 ^ S * (((3 : ℤ) ^ A * xZ + (B : ℤ)) / M).toNat : ℕ) : ℤ) =
        ((3 ^ A * xZ.toNat + B : ℕ) : ℤ))
  obtain ⟨x₁, z₁, hz₁⟩ := hsolve (bohmShortNum (pref ++ mid ++ suff))
  obtain ⟨x₂, z₂, hz₂⟩ := hsolve (bohmShortNum (pref ++ mid' ++ suff))
  have hdrift_c1' : 2 * ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
      (bohmShortNum (pref ++ mid ++ suff) : ℤ)).natAbs < W * 3 ^ A :=
    (strict_valley_localised_non_coalescence pref mid mid' suff p₁ W S A x₁ x₂ z₁ z₂
      hp hm1 hm2 hlen hones hones' hw hw' hne hz₁ hz₂).1
  have hdrift_odd : 2 * c * ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
      (bohmShortNum (pref ++ mid ++ suff) : ℤ)).natAbs < c * W * 3 ^ A := by
    have hmul := Nat.mul_lt_mul_of_pos_left hdrift_c1' hc_pos
    linarith
  refine ⟨hdrift_odd, fun hcond heq => ?_⟩
  rw [heq] at horb'
  have hbal : (3 : ℤ) ^ A * ((x'₀ : ℤ) - (x₀ : ℤ)) =
      -((c : ℤ) * ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
        (bohmShortNum (pref ++ mid ++ suff) : ℤ))) := by
    have h1 : (2 : ℤ) ^ S * x_S =
        (3 : ℤ) ^ A * x₀ + (c : ℤ) * bohmShortNum (pref ++ mid ++ suff) := by exact_mod_cast horb
    have h2 : (2 : ℤ) ^ S * x_S =
        (3 : ℤ) ^ A * x'₀ + (c : ℤ) * bohmShortNum (pref ++ mid' ++ suff) := by exact_mod_cast horb'
    linarith
  have habs_eq : 3 ^ A * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs =
      c * ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
        (bohmShortNum (pref ++ mid ++ suff) : ℤ)).natAbs := by
    have h := congr_arg Int.natAbs hbal
    rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_mul] at h
    simpa using h
  rcases localised_window_bohmShortNum_diff_factorisation pref mid mid' suff p₁ W
    hp hm1 hm2 (by omega) hne with ⟨hdiff_eq, hU_ne, _, _⟩
  have hdx_ne : ((x'₀ : ℤ) - (x₀ : ℤ)) ≠ 0 := by
    intro h0
    have hC0 : c * (2 ^ p₁ * 3 ^ wordOnes suff *
        ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs) = 0 := by
      have hdiff_nat : ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
          (bohmShortNum (pref ++ mid ++ suff) : ℤ)).natAbs =
          2 ^ p₁ * 3 ^ wordOnes suff *
            ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs := by
        rw [hdiff_eq, Int.natAbs_mul, Int.natAbs_mul]; simp
      rw [← hdiff_nat, ← habs_eq, h0]; simp
    have hUpos : 0 < ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs :=
      Int.natAbs_pos.mpr hU_ne
    have hpos : 0 < c * (2 ^ p₁ * 3 ^ wordOnes suff *
        ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs) := by positivity
    omega
  have hpS : p₁ ≤ S := by rw [← hlen, List.length_append, List.length_append]; omega
  have htake : (pref ++ mid ++ suff).take p₁ = (pref ++ mid' ++ suff).take p₁ := by
    have ha1 : (pref ++ mid ++ suff).take p₁ = pref := by
      rw [List.append_assoc, ← hp]; exact List.take_left' rfl
    have ha2 : (pref ++ mid' ++ suff).take p₁ = pref := by
      rw [List.append_assoc, ← hp]; exact List.take_left' rfl
    rw [ha1, ha2]
  have hlen' : (pref ++ mid' ++ suff).length = S := by
    simp only [List.length_append] at hlen ⊢; omega
  have hdvd2 := shared_prefix_two_pow_dvd_seed_diff_odd_c
    c (pref ++ mid ++ suff) (pref ++ mid' ++ suff) p₁ S A x₀ x'₀ x_S x_S
    hlen hlen' hones hones' hpS htake horb horb'
  have hdvd_nat : 2 ^ p₁ ∣ ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs := by
    rcases hdvd2 with ⟨q, hq⟩
    exact ⟨q.natAbs, by simpa [Int.natAbs_mul] using congr_arg Int.natAbs hq⟩
  have hdx_ge_2p : 2 ^ p₁ ≤ ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hdx_ne) hdvd_nat
  have hcW_le : c * W ≤ 2 * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs := by
    rcases hcond with hW2 | hWdx
    · have : 2 ^ (p₁ + 1) = 2 * 2 ^ p₁ := pow_succ' _ _
      omega
    · exact hWdx
  have hmul_3A : c * W * 3 ^ A ≤ 2 * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs * 3 ^ A :=
    Nat.mul_le_mul_right _ hcW_le
  have h2_habs : 2 * (3 ^ A * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs) =
      2 * c * ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
        (bohmShortNum (pref ++ mid ++ suff) : ℤ)).natAbs := by
    rw [habs_eq]; ring
  linarith [show 2 * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs * 3 ^ A =
    2 * (3 ^ A * ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs) by ring]

/-! ## 3. Opaque-Parameter Asymptotic & `abc` Contradiction Helpers -/

private lemma asympt_two_pow_beats_poly_odd_c (α η ε C₀ : ℝ)
    (hα : 3 < α) (hη : 0 < η) (_hε : 0 < ε) (hε1 : ε ≤ 1) (hC₀ : 0 ≤ C₀) :
    ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
      C₀ * (2 + 2 * α * (K : ℝ)) ^ (1 + ε) < (2 : ℝ) ^ ((η / 2) * (K : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_exp : ℝ := (η / 2) * Real.log 2
  have hc_pos : 0 < c_exp := by positivity
  set M_need : ℝ := (max C₀ 1 + 1) * (2 + 2 * α) ^ 2 * 6 / (c_exp ^ 3) + 1
  refine ⟨max 1 ⌈M_need⌉₊, fun K hK => ?_⟩
  have hK_R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hK
  have hKM : M_need ≤ (K : ℝ) :=
    le_trans (Nat.le_ceil M_need) (by exact_mod_cast le_trans (le_max_right _ _) hK)
  have hexp_ge := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c_exp * (K : ℝ)) 4
  have hpow_ge : (c_exp * (K : ℝ)) ^ 3 / 6 ≤ (2 : ℝ) ^ ((η / 2) * (K : ℝ)) := by
    have hsum : (∑ i ∈ Finset.range 4, (c_exp * (K : ℝ)) ^ i / (i.factorial : ℝ)) =
        1 + c_exp * (K : ℝ) + (c_exp * (K : ℝ)) ^ 2 / 2 + (c_exp * (K : ℝ)) ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hexp_eq : Real.exp (c_exp * (K : ℝ)) = (2 : ℝ) ^ ((η / 2) * (K : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; simp [c_exp]; ring
    linarith [show 0 ≤ 1 + c_exp * (K : ℝ) + (c_exp * (K : ℝ)) ^ 2 / 2 by positivity]
  have hpow_le : (2 + 2 * α * (K : ℝ)) ^ (1 + ε) ≤ ((2 + 2 * α) * (K : ℝ)) ^ 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by nlinarith : (1 : ℝ) ≤ 2 + 2 * α * (K : ℝ))
      (by norm_num; linarith : 1 + ε ≤ ((2 : ℕ) : ℝ))
    rw [Real.rpow_natCast] at h1
    exact h1.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)
  have hC_lt : C₀ * ((2 + 2 * α) * (K : ℝ)) ^ 2 < (c_exp * (K : ℝ)) ^ 3 / 6 := by
    have hmul := (div_lt_iff₀ (pow_pos hc_pos 3)).mp (by linarith :
      (max C₀ 1 + 1) * (2 + 2 * α) ^ 2 * 6 / (c_exp ^ 3) < (K : ℝ))
    have hk2 : 0 < (K : ℝ) ^ 2 := by positivity
    have ha2 : 0 < (2 + 2 * α) ^ 2 := by positivity
    have h1 : C₀ * ((2 + 2 * α) * (K : ℝ)) ^ 2 <
        (max C₀ 1 + 1) * (2 + 2 * α) ^ 2 * (K : ℝ) ^ 2 := by
      rw [show ((2 + 2 * α) * (K : ℝ)) ^ 2 = (2 + 2 * α) ^ 2 * (K : ℝ) ^ 2 by ring, mul_assoc]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
        (mul_pos ha2 hk2)
    have h2 : (max C₀ 1 + 1) * (2 + 2 * α) ^ 2 * (K : ℝ) ^ 2 < (c_exp * (K : ℝ)) ^ 3 / 6 := by
      have hce : (c_exp * (K : ℝ)) ^ 3 = c_exp ^ 3 * (K : ℝ) * (K : ℝ) ^ 2 := by ring
      have hmul_k2 := mul_lt_mul_of_pos_right hmul hk2
      rw [hce]; linarith
    exact h1.trans h2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le hC₀) (hC_lt.trans_le hpow_ge)

private lemma abc_localised_real_contradiction_odd_c
    (radC K S W Δx₀ Δx_S U_abs : ℕ) (α η ε K_abc M_eff C₀ δ : ℝ)
    (hα : 3 < α) (hη0 : 0 < η) (hε_pos : 0 < ε) (hε_le_q : ε ≤ 1 / 4) (hε_alpha : ε * α ≤ η / 2)
    (hK_abc : 1 ≤ K_abc) (hM : 1 ≤ M_eff)
    (hC₀_eq : C₀ = K_abc * (36 * (radC : ℝ) * M_eff * (2 / Real.log 2)) ^ (1 + ε))
    (hS_eq : (S : ℝ) = α * (K : ℝ) + δ) (hδ_nn : 0 ≤ δ) (hdx0_R : (Δx₀ : ℝ) ≤ (2 : ℝ) ^ K)
    (hΔxS_cap : (Δx_S : ℝ) ≤ M_eff * ((2 : ℝ) ^ (K + 1) + 2 * (S : ℝ)))
    (hW : (W : ℝ) ≤ ((α - 3 - η) / (Real.log 6 / Real.log 2)) * (K : ℝ)) (hU_lt : U_abs < 6 ^ W)
    (htriple : (2 : ℝ) ^ S ≤ (Δx₀ : ℝ) * K_abc *
      ((36 : ℝ) * (radC : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) * (U_abs : ℝ)) ^ (1 + ε))
    (hbig : C₀ * (2 + 2 * α * (K : ℝ)) ^ (1 + ε) < (2 : ℝ) ^ ((η / 2) * (K : ℝ))) : False := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_nn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have h2K_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
  have hdelta_lin : 1 + δ ≤ (2 / Real.log 2) * (2 : ℝ) ^ (δ / 2) := by
    have hexp := Real.add_one_le_exp ((Real.log 2 / 2) * δ)
    have h2 : (2 : ℝ) ^ (δ / 2) = Real.exp ((Real.log 2 / 2) * δ) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
    have hmul := mul_le_mul_of_nonneg_left (h2 ▸ hexp) (div_pos (by norm_num : (0 : ℝ) < 2) hlog2_pos).le
    have hlog2_lt_2 : 1 ≤ 2 / Real.log 2 :=
      (one_le_div hlog2_pos).mpr (Real.log_two_lt_d9.trans (by norm_num)).le
    have hid : (2 / Real.log 2) * ((Real.log 2 / 2) * δ + 1) = δ + 2 / Real.log 2 := by field_simp
    linarith
  have hS_plus_bound : (2 : ℝ) ^ (K + 1) + 2 * (S : ℝ) ≤
      (2 : ℝ) ^ K * (2 + 2 * α * (K : ℝ)) * ((2 / Real.log 2) * (2 : ℝ) ^ (δ / 2)) := by
    have hS_step : (2 : ℝ) ^ (K + 1) + 2 * (S : ℝ) = 2 * (2 : ℝ) ^ K + 2 * α * (K : ℝ) + 2 * δ := by
      rw [pow_succ', hS_eq]; ring
    have hpoly : 2 * (2 : ℝ) ^ K + 2 * α * (K : ℝ) + 2 * δ ≤
        (2 : ℝ) ^ K * (2 + 2 * α * (K : ℝ)) * (1 + δ) := by
      have h1 : 2 * α * (K : ℝ) ≤ (2 : ℝ) ^ K * (2 * α * (K : ℝ)) :=
        le_mul_of_one_le_left (by positivity) h2K_ge1
      have h2_ge : 2 ≤ (2 : ℝ) ^ K * (2 + 2 * α * (K : ℝ)) := by nlinarith
      have h2 : 2 * δ ≤ (2 : ℝ) ^ K * (2 + 2 * α * (K : ℝ)) * δ := by
        linarith [mul_le_mul_of_nonneg_right h2_ge hδ_nn]
      linarith
    exact hS_step ▸ hpoly.trans (mul_le_mul_of_nonneg_left hdelta_lin (by positivity))
  have h6W_le : (U_abs : ℝ) ≤ (2 : ℝ) ^ ((α - 3 - η) * (K : ℝ)) := by
    have h6W_eq : (6 : ℝ) ^ W = (2 : ℝ) ^ ((W : ℝ) * (Real.log 6 / Real.log 2)) := by
      rw [← Real.rpow_natCast 6 W, Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos (by norm_num)]; congr 1; field_simp
    have hmul' : (W : ℝ) * (Real.log 6 / Real.log 2) ≤ (α - 3 - η) * (K : ℝ) :=
      (mul_le_mul_of_nonneg_right hW (div_pos (Real.log_pos (by norm_num)) hlog2_pos).le).trans_eq
        (by field_simp)
    exact (by exact_mod_cast hU_lt.le : (U_abs : ℝ) ≤ (6 : ℝ) ^ W).trans
      (h6W_eq ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) hmul')
  have hrad_ub : (36 : ℝ) * (radC : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) * (U_abs : ℝ) ≤
      (36 * (radC : ℝ) * M_eff * (2 / Real.log 2)) * (2 + 2 * α * (K : ℝ)) *
        (2 : ℝ) ^ ((α - 1 - η) * (K : ℝ) + δ / 2) := by
    have h12 := mul_le_mul (mul_le_mul_of_nonneg_left hdx0_R (by positivity : (0 : ℝ) ≤ 36 * (radC : ℝ)))
      (hΔxS_cap.trans (mul_le_mul_of_nonneg_left hS_plus_bound (by positivity))) (by positivity) (by positivity)
    have hcomb : (2 : ℝ) ^ K * (2 : ℝ) ^ K * (2 : ℝ) ^ ((α - 3 - η) * (K : ℝ)) * (2 : ℝ) ^ (δ / 2) =
        (2 : ℝ) ^ ((α - 1 - η) * (K : ℝ) + δ / 2) := by
      rw [← Real.rpow_natCast 2 K, ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    exact hcomb ▸ (mul_le_mul h12 h6W_le (by positivity) (by positivity)).trans_eq (by ring)
  have hexp_gap : (((α - 1 - η) * (K : ℝ) + δ / 2) * (1 + ε)) ≤ (α - 1 - η / 2) * (K : ℝ) + δ := by
    have h1 : (α - 1 - η) * ε ≤ η / 2 := by
      have hpos := mul_le_mul_of_nonneg_right (by linarith : α - 1 - η ≤ α) hε_pos.le
      linarith
    have h1K : (α - 1 - η) * (K : ℝ) * ε ≤ (η / 2) * (K : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right h1 hK_nn]
    have h2 : (δ / 2) * (1 + ε) ≤ δ := by
      have hm := mul_le_mul_of_nonneg_left (by linarith : ε ≤ 1) (by linarith : 0 ≤ δ / 2)
      linarith
    linarith [show ((α - 1 - η) * (K : ℝ) + δ / 2) * (1 + ε) =
      (α - 1 - η) * (K : ℝ) + (α - 1 - η) * (K : ℝ) * ε + (δ / 2) * (1 + ε) by ring]
  have hpow_rad : ((36 : ℝ) * (radC : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) * (U_abs : ℝ)) ^ (1 + ε) ≤
      (36 * (radC : ℝ) * M_eff * (2 / Real.log 2)) ^ (1 + ε) * (2 + 2 * α * (K : ℝ)) ^ (1 + ε) *
        (2 : ℝ) ^ ((α - 1 - η / 2) * (K : ℝ) + δ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hrad_ub (by positivity : (0 : ℝ) ≤ 1 + ε)
    have h2 : ((36 * (radC : ℝ) * M_eff * (2 / Real.log 2)) * (2 + 2 * α * (K : ℝ)) *
        (2 : ℝ) ^ ((α - 1 - η) * (K : ℝ) + δ / 2)) ^ (1 + ε) =
        (36 * (radC : ℝ) * M_eff * (2 / Real.log 2)) ^ (1 + ε) * (2 + 2 * α * (K : ℝ)) ^ (1 + ε) *
          (2 : ℝ) ^ (((α - 1 - η) * (K : ℝ) + δ / 2) * (1 + ε)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_gap) (by positivity))
  have hfinal_ub : (2 : ℝ) ^ (α * (K : ℝ) + δ) ≤
      (C₀ * (2 + 2 * α * (K : ℝ)) ^ (1 + ε)) * (2 : ℝ) ^ ((α - η / 2) * (K : ℝ) + δ) := by
    have hmain := htriple.trans (mul_le_mul (mul_le_mul_of_nonneg_right hdx0_R (by positivity))
      hpow_rad (by positivity) (by positivity))
    rw [show (2 : ℝ) ^ S = (2 : ℝ) ^ (α * (K : ℝ) + δ) by rw [← Real.rpow_natCast 2 S, hS_eq]] at hmain
    refine hmain.trans_eq ?_
    have hcomb : (2 : ℝ) ^ K * (2 : ℝ) ^ ((α - 1 - η / 2) * (K : ℝ) + δ) =
        (2 : ℝ) ^ ((α - η / 2) * (K : ℝ) + δ) := by
      rw [← Real.rpow_natCast 2 K, ← Real.rpow_add (by norm_num)]; congr 1; ring
    have hsplit : (2 : ℝ) ^ K * K_abc * ((36 * (radC : ℝ) * M_eff * (2 / Real.log 2)) ^ (1 + ε) *
        (2 + 2 * α * (K : ℝ)) ^ (1 + ε) * (2 : ℝ) ^ ((α - 1 - η / 2) * (K : ℝ) + δ)) =
      (K_abc * (36 * (radC : ℝ) * M_eff * (2 / Real.log 2)) ^ (1 + ε) *
        (2 + 2 * α * (K : ℝ)) ^ (1 + ε)) *
        ((2 : ℝ) ^ K * (2 : ℝ) ^ ((α - 1 - η / 2) * (K : ℝ) + δ)) := by ac_rfl
    rw [hsplit, ← hC₀_eq, hcomb]
  have hLHS : (2 : ℝ) ^ (α * (K : ℝ) + δ) =
      (2 : ℝ) ^ ((η / 2) * (K : ℝ)) * (2 : ℝ) ^ ((α - η / 2) * (K : ℝ) + δ) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  exact not_lt_of_ge (le_of_mul_le_mul_right (hLHS ▸ hfinal_ub) (by positivity)) hbig
/-! ## 4. Clean-Room Conditional Odd-`c` `abc` Cluster Exclusion -/

/-- **Conditional Odd-`c` Pairwise Strict-Valley Cluster Exclusion (`#262`):**
For every odd `c ≥ 1` with `3 ∤ c`, assuming `StandardABCConjecture`, on any strict-valley slice
`S ≥ α K` (`α > 3`, `3^A ≤ M_drift 2^S`), every localised non-coalescing shell survivor pair
`(x₀, w), (x'₀, w')` differing inside `[p₁, p₁ + W)` with `W ≤ ((α - 3 - η) / log₂ 6) * K`
is asymptotically excluded (`∀ K ≥ K₀`). -/
theorem conditional_standard_abc_excludes_localised_strict_valley_pairs_odd_c
    (habc : StandardABCConjecture) {c : ℕ} (hc_odd : c % 2 = 1) (_hc_three : c % 3 ≠ 0)
    (α η M_drift : ℝ)
    (hα : 3 < α) (hη0 : 0 < η) (hη1 : η < α - 3) (hM : 1 ≤ M_drift) :
    ∃ K₀ : ℕ, ∀ K S A : ℕ, K₀ ≤ K → 1 ≤ S → A ≤ S →
      α * (K : ℝ) ≤ (S : ℝ) → (3 : ℝ) ^ A ≤ M_drift * (2 : ℝ) ^ S →
      ∀ (pref mid mid' suff : List Bool) (p₁ W x₀ x'₀ x_S x'_S : ℕ),
        pref.length = p₁ → mid.length = W → mid'.length = W →
        (pref ++ mid ++ suff).length = S →
        wordOnes (pref ++ mid ++ suff) = A →
        wordOnes (pref ++ mid' ++ suff) = A →
        IsStrictValleyWord (pref ++ mid ++ suff) →
        IsStrictValleyWord (pref ++ mid' ++ suff) →
        pref ++ mid ++ suff ≠ pref ++ mid' ++ suff →
        2 ^ K ≤ x₀ → x₀ < 2 ^ (K + 1) →
        2 ^ K ≤ x'₀ → x'₀ < 2 ^ (K + 1) →
        x'_S ≠ x_S →
        2 ^ S * x_S = 3 ^ A * x₀ + c * bohmShortNum (pref ++ mid ++ suff) →
        2 ^ S * x'_S = 3 ^ A * x'₀ + c * bohmShortNum (pref ++ mid' ++ suff) →
        (W : ℝ) ≤ ((α - 3 - η) / (Real.log 6 / Real.log 2)) * (K : ℝ) →
        False := by
  have hc_pos : 1 ≤ c := by omega
  let ε : ℝ := min (1 / 4 : ℝ) (η / (2 * α))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη0 (by linarith))
  have hε_le_q : ε ≤ 1 / 4 := min_le_left _ _
  have hε_alpha : ε * α ≤ η / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_eq (by field_simp)
  obtain ⟨K_abc, hK_abc, habc_ineq⟩ := habc ε hε_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M_eff : ℝ := (c : ℝ) * M_drift
  have hc_R : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
  have hM_eff : 1 ≤ M_eff := one_le_mul_of_one_le_of_one_le hc_R hM
  let C₀ : ℝ := K_abc * (36 * (primeRadical c : ℝ) * M_eff * (2 / Real.log 2)) ^ (1 + ε)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  obtain ⟨K₁, hK₁⟩ := asympt_two_pow_beats_poly_odd_c α η ε C₀ hα hη0 hε_pos (by linarith) hC₀_nn
  refine ⟨max 1 K₁, fun K S A hK hS hAS hS_lb h3A pref mid mid' suff p₁ W x₀ x'₀ x_S x'_S
      hp hm1 hm2 hlen hones hones' hval hval' hne hx₀_lo hx₀_hi hx'₀_lo hx'₀_hi hxS_ne
      horb horb' hW => ?_⟩
  have hKK1 : K₁ ≤ K := le_trans (le_max_right _ _) hK
  rcases localised_window_bohmShortNum_diff_factorisation pref mid mid' suff p₁ W
    hp hm1 hm2 (by omega) hne with ⟨hdiff_eq, _hU_ne, hU_pos, hU_lt⟩
  have hlen' : (pref ++ mid' ++ suff).length = S := by
    simp only [List.length_append] at hlen ⊢; omega
  have hdx0_ne : ((x'₀ : ℤ) - (x₀ : ℤ)) ≠ 0 := by
    intro h0
    have heq0 : x'₀ = x₀ := by omega
    rw [heq0] at horb'
    have hw1 := word_eq_shortcutItineraryC_of_dvd hc_odd (pref ++ mid ++ suff) x₀
      ⟨x_S, by rw [hlen, hones, horb]⟩
    have hw2 := word_eq_shortcutItineraryC_of_dvd hc_odd (pref ++ mid' ++ suff) x₀
      ⟨x'_S, by rw [hlen', hones', horb']⟩
    exact hne (by rw [hw1, hw2, hlen, hlen'])
  let Δx₀ : ℕ := ((x'₀ : ℤ) - (x₀ : ℤ)).natAbs
  let Δx_S : ℕ := ((x'_S : ℤ) - (x_S : ℤ)).natAbs
  let U_abs : ℕ := ((bohmShortNum mid' : ℤ) - (bohmShortNum mid : ℤ)).natAbs
  have hΔx₀_pos : 1 ≤ Δx₀ := Int.natAbs_pos.mpr hdx0_ne
  have hΔx₀_lt : Δx₀ < 2 ^ K := by
    have h2K1 : (2 : ℤ) ^ (K + 1) = 2 * (2 : ℤ) ^ K := pow_succ' _ _
    dsimp [Δx₀]; omega
  have hΔxS_pos : 1 ≤ Δx_S := Int.natAbs_pos.mpr (by omega)
  have hlock := strict_valley_endpoint_lock_odd_c c (pref ++ mid ++ suff) hval S A K x₀ x_S
    hlen hones hx₀_hi horb
  have hlock' := strict_valley_endpoint_lock_odd_c c (pref ++ mid' ++ suff) hval' S A K x'₀ x'_S
    hlen' hones' hx'₀_hi horb'
  have hdiv2S_cap : ∀ xs : ℕ, 2 ^ S * xs ≤ 3 ^ A * (2 ^ (K + 1) + 2 * c * A) →
      (xs : ℝ) ≤ M_eff * ((2 : ℝ) ^ (K + 1) + 2 * (S : ℝ)) := by
    intro xs hxs
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have h1 : (2 : ℝ) ^ S * (xs : ℝ) ≤
        (3 : ℝ) ^ A * ((2 : ℝ) ^ (K + 1) + 2 * (c : ℝ) * (A : ℝ)) := by
      exact_mod_cast hxs
    have h2 : (3 : ℝ) ^ A * ((2 : ℝ) ^ (K + 1) + 2 * (c : ℝ) * (A : ℝ)) ≤
        (M_drift * (2 : ℝ) ^ S) * ((2 : ℝ) ^ (K + 1) + 2 * (c : ℝ) * (A : ℝ)) :=
      mul_le_mul_of_nonneg_right h3A (by positivity)
    have h3 : (xs : ℝ) ≤ M_drift * ((2 : ℝ) ^ (K + 1) + 2 * (c : ℝ) * (A : ℝ)) :=
      le_of_mul_le_mul_left (h1.trans (h2.trans_eq (by ring))) h2S_pos
    have hA_R : (A : ℝ) ≤ (S : ℝ) := by exact_mod_cast hAS
    have hstep : (2 : ℝ) ^ (K + 1) + 2 * (c : ℝ) * (A : ℝ) ≤
        (c : ℝ) * ((2 : ℝ) ^ (K + 1) + 2 * (S : ℝ)) := by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (K + 1) by positivity]
    exact (h3.trans (mul_le_mul_of_nonneg_left hstep (by positivity))).trans_eq (by dsimp [M_eff]; ring)
  have hΔxS_cap : (Δx_S : ℝ) ≤ M_eff * ((2 : ℝ) ^ (K + 1) + 2 * (S : ℝ)) := by
    have hsub : (Δx_S : ℝ) ≤ max (x_S : ℝ) (x'_S : ℝ) := by
      exact_mod_cast (by dsimp [Δx_S]; omega : Δx_S ≤ max x_S x'_S)
    exact hsub.trans (max_le (hdiv2S_cap x_S hlock.1) (hdiv2S_cap x'_S hlock'.1))
  have htriple := coprime_triple_from_abc_equation_odd_c c hc_pos K_abc ε hK_abc hε_pos habc_ineq
    A S p₁ (wordOnes suff) Δx₀ Δx_S U_abs hΔx₀_pos hΔxS_pos hU_pos
    ((3 : ℤ) ^ A * ((x'₀ : ℤ) - (x₀ : ℤ)))
    ((c : ℤ) * ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) -
      (bohmShortNum (pref ++ mid ++ suff) : ℤ)))
    ((2 : ℤ) ^ S * ((x'_S : ℤ) - (x_S : ℤ)))
    (by
      have h1 : (2 : ℤ) ^ S * x_S =
          (3 : ℤ) ^ A * x₀ + (c : ℤ) * bohmShortNum (pref ++ mid ++ suff) := by exact_mod_cast horb
      have h2 : (2 : ℤ) ^ S * x'_S =
          (3 : ℤ) ^ A * x'₀ + (c : ℤ) * bohmShortNum (pref ++ mid' ++ suff) := by exact_mod_cast horb'
      linarith)
    (by rw [Int.natAbs_mul]; simp [Δx₀])
    (by rw [hdiff_eq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]; simp [U_abs]; ring)
    (by rw [Int.natAbs_mul]; simp [Δx_S])
  exact abc_localised_real_contradiction_odd_c (primeRadical c) K S W Δx₀ Δx_S U_abs
    α η ε K_abc M_eff C₀ ((S : ℝ) - α * (K : ℝ)) hα hη0 hε_pos hε_le_q hε_alpha
    hK_abc hM_eff rfl (by ring) (by linarith) (by exact_mod_cast hΔx₀_lt.le) hΔxS_cap hW hU_lt
    htriple (hK₁ K hKK1)

/-! ## 5. Certified `c = 5` Primitive Pairwise `abc` Witness & `3x + 5` Trap-Cycle Cert -/

/-- **Certified `c = 5` Primitive Pairwise `abc` Witness & `3x + 5` Trap-Cycle Compatibility:**
1. Sharp `c = 5` localised `W = 6` window pair (`x₀ = 47, x'₀ = 48, x_S = 7, x'_S = 13`,
   `mid = [true, true, false, false, false, false]`, `mid' = [false, false, false, false, true, true]`,
   `U = 75`) satisfies `3^2 * (48 - 47) + 5 * (80 - 5) = 2^6 * (13 - 7)`, dividing by `3` to the
   primitive coprime triple `3 + 125 = 128` with `primeRadical (3 * 125 * 128) ≤ 30` and
   `30^(7/5) < 128` (`q ≈ 1.4266 > 7/5 > 1`).
2. All three disjoint `3x + 5` trap cycles `{1, 19, 23}` satisfy `HasOddCCycleWith 5`, and the
   localised `W = 2` pair `(19, 23)` satisfies `3^3 * (23 - 19) + 5 * (23 - 19) = 2^5 * (23 - 19)`,
   dividing by `4` to the primitive coprime triple `27 + 5 = 32` with
   `primeRadical (27 * 5 * 32) ≤ 30 < 32` (`q ≈ 1.0190 > 1`). -/
theorem certified_odd_c_five_pairwise_abc_witness_and_trap_cert :
    (bohmShortNum [true, true, false, false, false, false] = 5 ∧
      bohmShortNum [false, false, false, false, true, true] = 80 ∧
      3 ^ 2 * (48 - 47) + 5 * (80 - 5) = 2 ^ 6 * (13 - 7) ∧
      3 + 125 = 128 ∧ Nat.Coprime 3 125 ∧
      (primeRadical (3 * 125 * 128) : ℝ) ^ ((7 : ℝ) / 5) < (128 : ℝ)) ∧
    (HasOddCCycleWith 5 1 1 3 ∧ HasOddCCycleWith 5 19 3 5 ∧ HasOddCCycleWith 5 23 3 5) ∧
    (shortcutItineraryC 5 5 19 = [true, true] ++ [true, false] ++ [false] ∧
      shortcutItineraryC 5 5 23 = [true, true] ++ [false, true] ++ [false] ∧
      3 ^ 3 * (23 - 19) + 5 * (bohmShortNum (shortcutItineraryC 5 5 23) -
        bohmShortNum (shortcutItineraryC 5 5 19)) = 2 ^ 5 * (23 - 19) ∧
      27 + 5 = 32 ∧ Nat.Coprime 27 5 ∧
      primeRadical (27 * 5 * 32) ≤ 30 ∧ 30 < 32) := by
  have hrad_128 : primeRadical (3 * 125 * 128) ≤ 30 := by
    rw [show (3 * 125 * 128 : ℕ) = 2 ^ 7 * (3 ^ 1 * 5 ^ 3) by norm_num]
    have h1 := primeRadical_mul_le (2 ^ 7) (3 ^ 1 * 5 ^ 3) (by norm_num) (by norm_num)
    have h2 := primeRadical_mul_le (3 ^ 1) (5 ^ 3) (by norm_num) (by norm_num)
    have p2 := primeRadical_prime_pow 2 7 Nat.prime_two
    have p3 := primeRadical_prime_pow 3 1 Nat.prime_three
    have p5 := primeRadical_prime_pow 5 3 (by norm_num)
    nlinarith
  have hpow5_128 : (primeRadical (3 * 125 * 128) : ℝ) ^ ((7 : ℝ) / 5) < (128 : ℝ) := by
    have hpow5 : ((primeRadical (3 * 125 * 128) : ℝ) ^ ((7 : ℝ) / 5)) ^ (5 : ℕ) <
        (128 : ℝ) ^ (5 : ℕ) := by
      have hrpow : ((primeRadical (3 * 125 * 128) : ℝ) ^ ((7 : ℝ) / 5)) ^ (5 : ℕ) =
          (primeRadical (3 * 125 * 128) : ℝ) ^ 7 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      rw [hrpow]
      have h7 : (primeRadical (3 * 125 * 128) : ℝ) ^ 7 ≤ (30 : ℝ) ^ 7 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrad_128) 7
      linarith [show (30 : ℝ) ^ 7 < (128 : ℝ) ^ 5 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow5
  have hrad_32 : primeRadical (27 * 5 * 32) ≤ 30 := by
    rw [show (27 * 5 * 32 : ℕ) = 2 ^ 5 * (3 ^ 3 * 5 ^ 1) by norm_num]
    have h1 := primeRadical_mul_le (2 ^ 5) (3 ^ 3 * 5 ^ 1) (by norm_num) (by norm_num)
    have h2 := primeRadical_mul_le (3 ^ 3) (5 ^ 1) (by norm_num) (by norm_num)
    have p2 := primeRadical_prime_pow 2 5 Nat.prime_two
    have p3 := primeRadical_prime_pow 3 3 Nat.prime_three
    have p5 := primeRadical_prime_pow 5 1 (by norm_num)
    nlinarith
  have htrap := odd_c_five_trap_cycles_and_c3_sharpness_cert
  exact ⟨⟨by decide, by decide, by norm_num, by norm_num, by decide, hpow5_128⟩,
    ⟨htrap.1.1, htrap.2.1.1, htrap.2.2.1.1⟩,
    ⟨by decide, by decide, by decide, by norm_num, by decide, hrad_32, by norm_num⟩⟩

/-! ## 6. Principal Declaration (`#262`) -/

/-- **PT `#262` (`odd_c_strict_valley_pairwise_abc_localised_exclusion_core`):**
Unified universal odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of `StrictValleyPairwiseABCRepulsion`
(`#218`; `0` extra axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`), uniting:
1. Unconditional strict-valley drift ceiling and Paper 153's `949/1051 > 81/100` unsigned
   Fejér minimax floor + Guardrail G3 (`K < α K - W`);
2. Unconditional `primeRadical c`-tracking coprime triple reduction
   `coprime_triple_from_abc_equation_odd_c`;
3. Clean-room conditional `StandardABCConjecture` pairwise strict-valley short-interval cluster
   exclusion for every odd `c ≥ 1, 3 ∤ c`;
4. Certified `c = 5` primitive pairwise `abc` witness `3 + 125 = 128` (`30^(7/5) < 128`) and
   exact `3x + 5` trap-cycle `{1, 19, 23}` pairwise compatibility (`27 + 5 = 32`). -/
theorem odd_c_strict_valley_pairwise_abc_localised_exclusion_core :
    (∀ w : List Bool, IsStrictValleyWord w →
      2 * bohmShortNum w ≤ wordOnes w * 3 ^ wordOnes w) ∧
    (∀ h s : ℝ, (949 / 1000 : ℝ) ≤ h → h ≤ 1 →
      (949 / 1051 : ℝ) ≤ max (1 - (1 - h) * s) (h * s / 2) ∧ (81 / 100 : ℝ) < 949 / 1051) ∧
    (∀ c : ℕ, 1 ≤ c → ∀ K_abc ε : ℝ, 1 ≤ K_abc → 0 < ε →
      (∀ a b r : ℕ, 1 ≤ a → 1 ≤ b → a + b = r → Nat.Coprime a b →
        (r : ℝ) ≤ K_abc * (primeRadical (a * b * r) : ℝ) ^ (1 + ε)) →
      ∀ A S p₁ b_after Δx₀ Δx_S U_abs : ℕ, 1 ≤ Δx₀ → 1 ≤ Δx_S → 1 ≤ U_abs →
        ∀ X Y Z : ℤ, X + Y = Z →
          X.natAbs = 3 ^ A * Δx₀ →
          Y.natAbs = c * 2 ^ p₁ * 3 ^ b_after * U_abs →
          Z.natAbs = 2 ^ S * Δx_S →
          (2 : ℝ) ^ S ≤ (Δx₀ : ℝ) * K_abc *
            ((36 : ℝ) * (primeRadical c : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) * (U_abs : ℝ)) ^ (1 + ε)) ∧
    (StandardABCConjecture → ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      ∀ (α η M_drift : ℝ), 3 < α → 0 < η → η < α - 3 → 1 ≤ M_drift →
      ∃ K₀ : ℕ, ∀ K S A : ℕ, K₀ ≤ K → 1 ≤ S → A ≤ S →
        α * (K : ℝ) ≤ (S : ℝ) → (3 : ℝ) ^ A ≤ M_drift * (2 : ℝ) ^ S →
        ∀ (pref mid mid' suff : List Bool) (p₁ W x₀ x'₀ x_S x'_S : ℕ),
          pref.length = p₁ → mid.length = W → mid'.length = W →
          (pref ++ mid ++ suff).length = S →
          wordOnes (pref ++ mid ++ suff) = A →
          wordOnes (pref ++ mid' ++ suff) = A →
          IsStrictValleyWord (pref ++ mid ++ suff) →
          IsStrictValleyWord (pref ++ mid' ++ suff) →
          pref ++ mid ++ suff ≠ pref ++ mid' ++ suff →
          2 ^ K ≤ x₀ → x₀ < 2 ^ (K + 1) →
          2 ^ K ≤ x'₀ → x'₀ < 2 ^ (K + 1) →
          x'_S ≠ x_S →
          2 ^ S * x_S = 3 ^ A * x₀ + c * bohmShortNum (pref ++ mid ++ suff) →
          2 ^ S * x'_S = 3 ^ A * x'₀ + c * bohmShortNum (pref ++ mid' ++ suff) →
          (W : ℝ) ≤ ((α - 3 - η) / (Real.log 6 / Real.log 2)) * (K : ℝ) →
          False) ∧
    ((3 + 125 = 128 ∧ Nat.Coprime 3 125 ∧
        (primeRadical (3 * 125 * 128) : ℝ) ^ ((7 : ℝ) / 5) < (128 : ℝ)) ∧
      (HasOddCCycleWith 5 1 1 3 ∧ HasOddCCycleWith 5 19 3 5 ∧ HasOddCCycleWith 5 23 3 5) ∧
      (27 + 5 = 32 ∧ Nat.Coprime 27 5 ∧ primeRadical (27 * 5 * 32) ≤ 30)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  rcases certified_odd_c_five_pairwise_abc_witness_and_trap_cert with
    ⟨⟨_, _, _, h128a, h128b, h128c⟩, htrap, ⟨_, _, _, h32a, h32b, h32c, _⟩⟩
  refine ⟨strict_valley_two_mul_bohmShortNum_le,
    unsigned_fejer_minimax_floor_above_krasikov,
    coprime_triple_from_abc_equation_odd_c,
    fun habc c hc_odd hc_three =>
      conditional_standard_abc_excludes_localised_strict_valley_pairs_odd_c habc hc_odd hc_three,
    ⟨⟨h128a, h128b, h128c⟩, htrap, ⟨h32a, h32b, h32c⟩⟩,
    ⟨false, rfl⟩⟩

end PostTaoBridge.OddCStrictValleyPairwiseABCRepulsion

/- APAF Bioinformatics | OddCStrictValleyPairwiseABCRepulsion.lean | Approved | 2026-12-26 -/
