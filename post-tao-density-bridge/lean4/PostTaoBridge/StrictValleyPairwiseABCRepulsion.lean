/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import PostTaoBridge.ConditionalCycleFiniteness
import PostTaoBridge.StrictValleyDriftBase

/-!
# Track A7 (Module 2B, `#218`): Pairwise Strict-Valley `abc` Cluster Exclusion (`DE-0091` Counter-Attack)

Formalises the clean-room conditional `StandardABCConjecture` repulsion theorem for localised
strict-valley short-interval survivor clusters (`S ≥ α K`, `α > 3`, `W ≤ ((α - 3 - η) / log₂ 6) K`),
together with the certified `(18, 12, 9)` primitive coprime triple witness `37 + 32768 = 32805`
(`1110^(7/5) < 32805`), and unifies them with `StrictValleyDriftBase` in Principal Declaration `#218`.
-/

namespace PostTaoBridge.StrictValleyPairwiseABCRepulsion

open scoped BigOperators Classical
open Real
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.StrictValleyDriftBase

/-! ## 1. Clean-Room `StandardABCConjecture` & Coprime Triple Reduction -/

/-- Clean-room standard `(1 + ε)` `abc` hypothesis proposition (never imported as an axiom). -/
def StandardABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K_abc : ℝ, 1 ≤ K_abc ∧
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K_abc * (primeRadical (a * b * c) : ℝ) ^ (1 + ε)

private lemma ordered_triple_of_signed_sum (x y z : ℤ)
    (hsum : x + y = z) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ (p q r : ℕ), 1 ≤ p ∧ 1 ≤ q ∧ p + q = r ∧
      (p = x.natAbs ∧ q = y.natAbs ∧ r = z.natAbs ∨
       p = y.natAbs ∧ q = z.natAbs ∧ r = x.natAbs ∨
       p = x.natAbs ∧ q = z.natAbs ∧ r = y.natAbs) := by
  have hcases : x.natAbs + y.natAbs = z.natAbs ∨
      y.natAbs + z.natAbs = x.natAbs ∨
      x.natAbs + z.natAbs = y.natAbs := by omega
  rcases hcases with h1 | h2 | h3
  · exact ⟨x.natAbs, y.natAbs, z.natAbs, Int.natAbs_pos.mpr hx, Int.natAbs_pos.mpr hy, h1,
      Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨y.natAbs, z.natAbs, x.natAbs, Int.natAbs_pos.mpr hy, Int.natAbs_pos.mpr hz, h2,
      Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · exact ⟨x.natAbs, z.natAbs, y.natAbs, Int.natAbs_pos.mpr hx, Int.natAbs_pos.mpr hz, h3,
      Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

private lemma coprime_triple_from_abc_equation
    (K_abc ε : ℝ) (_hK : 1 ≤ K_abc) (hε : 0 < ε)
    (habc : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K_abc * (primeRadical (a * b * c) : ℝ) ^ (1 + ε))
    (A S p₁ b_after Δx₀ Δx_S U_abs : ℕ)
    (hΔx₀ : 1 ≤ Δx₀) (hΔxS : 1 ≤ Δx_S) (hU : 1 ≤ U_abs)
    (X Y Z : ℤ) (hsum : X + Y = Z)
    (hX : X.natAbs = 3 ^ A * Δx₀)
    (hY : Y.natAbs = 2 ^ p₁ * 3 ^ b_after * U_abs)
    (hZ : Z.natAbs = 2 ^ S * Δx_S) :
    (2 : ℝ) ^ S ≤ (Δx₀ : ℝ) * K_abc *
      ((36 : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) * (U_abs : ℝ)) ^ (1 + ε) := by
  have hX_ne : X ≠ 0 := Int.natAbs_pos.mp (hX ▸ Nat.mul_pos (pow_pos (by decide) _) hΔx₀)
  have hY_ne : Y ≠ 0 := Int.natAbs_pos.mp
    (hY ▸ Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) hU)
  have hZ_ne : Z ≠ 0 := Int.natAbs_pos.mp (hZ ▸ Nat.mul_pos (pow_pos (by decide) _) hΔxS)
  obtain ⟨p, q, r, hp_pos, hq_pos, hpqr, hperm⟩ := ordered_triple_of_signed_sum X Y Z hsum hX_ne hY_ne hZ_ne
  set g := Nat.gcd p q
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left q hp_pos
  have hpg : g ∣ p := Nat.gcd_dvd_left p q
  have hqg : g ∣ q := Nat.gcd_dvd_right p q
  have hrg : g ∣ r := hpqr ▸ Nat.dvd_add hpg hqg
  set a := p / g; set b := q / g; set c := r / g
  have ha_mul : a * g = p := Nat.div_mul_cancel hpg
  have hb_mul : b * g = q := Nat.div_mul_cancel hqg
  have hc_mul : c * g = r := Nat.div_mul_cancel hrg
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at ha_mul; omega
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hb_mul; omega
  have habc_add : a + b = c :=
    Nat.eq_of_mul_eq_mul_right hg_pos (by rw [add_mul, ha_mul, hb_mul, hc_mul, hpqr])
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
  have hc_ge_Z : Z.natAbs ≤ c * g := by
    rw [hc_mul]
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  have h2S_le_cdx : 2 ^ S ≤ c * Δx₀ := by
    have h1 : 2 ^ S * Δx_S ≤ c * (Δx₀ * Δx_S) :=
      calc 2 ^ S * Δx_S = Z.natAbs := hZ.symm
        _ ≤ c * g := hc_ge_Z
        _ ≤ c * (Δx₀ * Δx_S) := Nat.mul_le_mul_left c hg_le_prod
    exact Nat.le_of_mul_le_mul_right (by linarith) hΔxS
  have hrad_abc : primeRadical (a * b * c) ≤ 36 * Δx₀ * Δx_S * U_abs := by
    have hprod_dvd : a * b * c ∣ X.natAbs * Y.natAbs * Z.natAbs := by
      have hpqr_eq : p * q * r = X.natAbs * Y.natAbs * Z.natAbs := by
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring
      rw [← hpqr_eq]
      exact mul_dvd_mul (mul_dvd_mul ⟨g, ha_mul.symm⟩ ⟨g, hb_mul.symm⟩) ⟨g, hc_mul.symm⟩
    have hrad_dvd : primeRadical (a * b * c) ≤ primeRadical (X.natAbs * Y.natAbs * Z.natAbs) := by
      have hxyz_ne : X.natAbs * Y.natAbs * Z.natAbs ≠ 0 := by
        have : 1 ≤ X.natAbs * Y.natAbs * Z.natAbs :=
          Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr hY_ne))
            (Int.natAbs_pos.mpr hZ_ne)
        omega
      have hsub : (a * b * c).primeFactors ⊆ (X.natAbs * Y.natAbs * Z.natAbs).primeFactors := by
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
    have hrY : primeRadical Y.natAbs ≤ 6 * U_abs := by
      rw [hY]
      have h1 := primeRadical_mul_le (2 ^ p₁ * 3 ^ b_after) U_abs (Nat.mul_pos h2p_pos h3b_pos) hU
      have h2 := primeRadical_mul_le (2 ^ p₁) (3 ^ b_after) h2p_pos h3b_pos
      have hp2 := primeRadical_prime_pow 2 p₁ Nat.prime_two
      have hp3 := primeRadical_prime_pow 3 b_after Nat.prime_three
      have h23 : primeRadical (2 ^ p₁ * 3 ^ b_after) ≤ 6 := h2.trans (Nat.mul_le_mul hp2 hp3)
      exact h1.trans (Nat.mul_le_mul h23 (primeRadical_le hU))
    have hrZ : primeRadical Z.natAbs ≤ 2 * Δx_S := by
      rw [hZ]
      exact (primeRadical_mul_le _ _ h2S_pos hΔxS).trans
        (Nat.mul_le_mul (primeRadical_prime_pow 2 S Nat.prime_two) (primeRadical_le hΔxS))
    have hm1 := primeRadical_mul_le (X.natAbs * Y.natAbs) Z.natAbs
      (Nat.mul_pos (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr hY_ne))
      (Int.natAbs_pos.mpr hZ_ne)
    have hm2 := primeRadical_mul_le X.natAbs Y.natAbs
      (Int.natAbs_pos.mpr hX_ne) (Int.natAbs_pos.mpr hY_ne)
    have hxy : primeRadical (X.natAbs * Y.natAbs) ≤ (3 * Δx₀) * (6 * U_abs) :=
      hm2.trans (Nat.mul_le_mul hrX hrY)
    have hxyz : primeRadical (X.natAbs * Y.natAbs * Z.natAbs) ≤
        ((3 * Δx₀) * (6 * U_abs)) * (2 * Δx_S) :=
      hm1.trans (Nat.mul_le_mul hxy hrZ)
    exact hrad_dvd.trans (hxyz.trans_eq (by ring))
  have hc_bound : (c : ℝ) ≤ K_abc * ((36 : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) * (U_abs : ℝ)) ^ (1 + ε) := by
    have hrad_R : (primeRadical (a * b * c) : ℝ) ≤ (36 * Δx₀ * Δx_S * U_abs : ℕ) :=
      Nat.cast_le.mpr hrad_abc
    push_cast at hrad_R
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_R (by positivity : (0 : ℝ) ≤ 1 + ε)
    exact (habc a b c ha_pos hb_pos habc_add hcop).trans
      (mul_le_mul_of_nonneg_left hpow (by linarith))
  have h2S_R : (2 : ℝ) ^ S ≤ (c : ℝ) * (Δx₀ : ℝ) := by exact_mod_cast h2S_le_cdx
  exact (h2S_R.trans (mul_le_mul_of_nonneg_right hc_bound (Nat.cast_nonneg _))).trans_eq (by ring)

/-! ## 2. Opaque-Parameter Asymptotic & `abc` Contradiction Helpers -/

private lemma asympt_two_pow_beats_poly (α η ε C₀ : ℝ)
    (hα : 3 < α) (hη : 0 < η) (_hε : 0 < ε) (hε1 : ε ≤ 1) (hC₀ : 0 ≤ C₀) :
    ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
      C₀ * (2 + 2 * α * (K : ℝ)) ^ (1 + ε) < (2 : ℝ) ^ ((η / 2) * (K : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < (η / 2) * Real.log 2 := by positivity
  set c_exp : ℝ := (η / 2) * Real.log 2
  set M_need : ℝ := (max C₀ 1 + 1) * (2 + 2 * α) ^ 2 * 6 / (c_exp ^ 3) + 1
  refine ⟨max 1 ⌈M_need⌉₊, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hK_R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hKM : M_need ≤ (K : ℝ) :=
    le_trans (Nat.le_ceil M_need) (by exact_mod_cast le_trans (le_max_right _ _) hK)
  have hexp_ge := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c_exp * (K : ℝ)) 4
  have hpow_ge : (c_exp * (K : ℝ)) ^ 3 / 6 ≤ (2 : ℝ) ^ ((η / 2) * (K : ℝ)) := by
    have hsum : (∑ i ∈ Finset.range 4, (c_exp * (K : ℝ)) ^ i / (i.factorial : ℝ)) =
        1 + c_exp * (K : ℝ) + (c_exp * (K : ℝ)) ^ 2 / 2 + (c_exp * (K : ℝ)) ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hexp_eq : Real.exp (c_exp * (K : ℝ)) = (2 : ℝ) ^ ((η / 2) * (K : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; simp [c_exp]; ring
    have hnn : 0 ≤ 1 + c_exp * (K : ℝ) + (c_exp * (K : ℝ)) ^ 2 / 2 := by positivity
    linarith
  have h2_ge1 : (1 : ℝ) ≤ 2 + 2 * α * (K : ℝ) := by nlinarith
  have hpow_le : (2 + 2 * α * (K : ℝ)) ^ (1 + ε) ≤ ((2 + 2 * α) * (K : ℝ)) ^ 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le h2_ge1 (by norm_num; linarith : 1 + ε ≤ ((2 : ℕ) : ℝ))
    have h2 : 2 + 2 * α * (K : ℝ) ≤ (2 + 2 * α) * (K : ℝ) := by nlinarith
    have h3 : (2 + 2 * α * (K : ℝ)) ^ (2 : ℕ) ≤ ((2 + 2 * α) * (K : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h2 2
    rw [Real.rpow_natCast] at h1
    exact h1.trans h3
  have hC_lt : C₀ * ((2 + 2 * α) * (K : ℝ)) ^ 2 < (c_exp * (K : ℝ)) ^ 3 / 6 := by
    have hM0 : (max C₀ 1 + 1) * (2 + 2 * α) ^ 2 * 6 / (c_exp ^ 3) < (K : ℝ) := by linarith
    have hmul := (div_lt_iff₀ (pow_pos hc_pos 3)).mp hM0
    have hlt_max : C₀ < max C₀ 1 + 1 := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hk2 : 0 < (K : ℝ) ^ 2 := by positivity
    have ha2 : 0 < (2 + 2 * α) ^ 2 := by positivity
    have h1 : C₀ * ((2 + 2 * α) * (K : ℝ)) ^ 2 <
        (max C₀ 1 + 1) * (2 + 2 * α) ^ 2 * (K : ℝ) ^ 2 := by
      have : ((2 + 2 * α) * (K : ℝ)) ^ 2 = (2 + 2 * α) ^ 2 * (K : ℝ) ^ 2 := by ring
      rw [this, mul_assoc]
      exact mul_lt_mul_of_pos_right hlt_max (mul_pos ha2 hk2)
    have h2 : (max C₀ 1 + 1) * (2 + 2 * α) ^ 2 * (K : ℝ) ^ 2 < (c_exp * (K : ℝ)) ^ 3 / 6 := by
      have : (c_exp * (K : ℝ)) ^ 3 = c_exp ^ 3 * (K : ℝ) * (K : ℝ) ^ 2 := by ring
      nlinarith
    exact h1.trans h2
  have hC_mul := mul_le_mul_of_nonneg_left hpow_le hC₀
  exact lt_of_le_of_lt hC_mul (hC_lt.trans_le hpow_ge)

private lemma abc_localised_real_contradiction
    (K S W Δx₀ Δx_S U_abs : ℕ)
    (α η ε K_abc M_drift C₀ δ : ℝ)
    (hα : 3 < α) (hη0 : 0 < η) (hε_pos : 0 < ε) (hε_le_q : ε ≤ 1 / 4) (hε_alpha : ε * α ≤ η / 2)
    (hK_abc : 1 ≤ K_abc) (hM : 1 ≤ M_drift)
    (hC₀_eq : C₀ = K_abc * (36 * M_drift * (2 / Real.log 2)) ^ (1 + ε))
    (hS_eq : (S : ℝ) = α * (K : ℝ) + δ) (hδ_nn : 0 ≤ δ)
    (hdx0_R : (Δx₀ : ℝ) ≤ (2 : ℝ) ^ K)
    (hΔxS_cap : (Δx_S : ℝ) ≤ M_drift * ((2 : ℝ) ^ (K + 1) + 2 * (S : ℝ)))
    (hW : (W : ℝ) ≤ ((α - 3 - η) / (Real.log 6 / Real.log 2)) * (K : ℝ))
    (hU_lt : U_abs < 6 ^ W)
    (htriple : (2 : ℝ) ^ S ≤ (Δx₀ : ℝ) * K_abc *
      ((36 : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) * (U_abs : ℝ)) ^ (1 + ε))
    (hbig : C₀ * (2 + 2 * α * (K : ℝ)) ^ (1 + ε) < (2 : ℝ) ^ ((η / 2) * (K : ℝ))) :
    False := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_nn : 0 ≤ α := by linarith
  have hK_nn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have h2K_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
  have hdelta_lin : 1 + δ ≤ (2 / Real.log 2) * (2 : ℝ) ^ (δ / 2) := by
    have hexp := Real.add_one_le_exp ((Real.log 2 / 2) * δ)
    have h2 : (2 : ℝ) ^ (δ / 2) = Real.exp ((Real.log 2 / 2) * δ) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
    rw [← h2] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (div_pos (by norm_num : (0 : ℝ) < 2) hlog2_pos).le
    have hlog2_lt_2 : 1 ≤ 2 / Real.log 2 :=
      (one_le_div hlog2_pos).mpr (Real.log_two_lt_d9.trans (by norm_num)).le
    have hid : (2 / Real.log 2) * ((Real.log 2 / 2) * δ + 1) = δ + 2 / Real.log 2 := by field_simp
    linarith
  have hS_plus_bound : (2 : ℝ) ^ (K + 1) + 2 * (S : ℝ) ≤
      (2 : ℝ) ^ K * (2 + 2 * α * (K : ℝ)) * ((2 / Real.log 2) * (2 : ℝ) ^ (δ / 2)) := by
    have hS_step : (2 : ℝ) ^ (K + 1) + 2 * (S : ℝ) =
        2 * (2 : ℝ) ^ K + 2 * α * (K : ℝ) + 2 * δ := by
      rw [pow_succ', hS_eq]; ring
    have h1 : 2 * α * (K : ℝ) ≤ (2 : ℝ) ^ K * (2 * α * (K : ℝ)) :=
      le_mul_of_one_le_left (by positivity) h2K_ge1
    have h2_ge : 2 ≤ (2 : ℝ) ^ K * (2 + 2 * α * (K : ℝ)) := by nlinarith
    have h2 : 2 * δ ≤ (2 : ℝ) ^ K * (2 + 2 * α * (K : ℝ)) * δ := by nlinarith
    have hpoly : 2 * (2 : ℝ) ^ K + 2 * α * (K : ℝ) + 2 * δ ≤
        (2 : ℝ) ^ K * (2 + 2 * α * (K : ℝ)) * (1 + δ) := by nlinarith
    exact hS_step ▸ hpoly.trans (mul_le_mul_of_nonneg_left hdelta_lin (by positivity))
  have h6W_le : (U_abs : ℝ) ≤ (2 : ℝ) ^ ((α - 3 - η) * (K : ℝ)) := by
    have hU_R : (U_abs : ℝ) ≤ (6 : ℝ) ^ W := by exact_mod_cast hU_lt.le
    have hr_pos : 0 < Real.log 6 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
    have h6W_eq : (6 : ℝ) ^ W = (2 : ℝ) ^ ((W : ℝ) * (Real.log 6 / Real.log 2)) := by
      rw [← Real.rpow_natCast 6 W, Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos (by norm_num)]
      congr 1; field_simp
    have hmul := mul_le_mul_of_nonneg_right hW hr_pos.le
    have hmul' : (W : ℝ) * (Real.log 6 / Real.log 2) ≤ (α - 3 - η) * (K : ℝ) :=
      hmul.trans_eq (by field_simp)
    exact hU_R.trans (h6W_eq ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) hmul')
  have hrad_ub1 : (36 : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) * (U_abs : ℝ) ≤
      (36 * M_drift * (2 / Real.log 2)) * (2 + 2 * α * (K : ℝ)) *
        ((2 : ℝ) ^ K * (2 : ℝ) ^ K * (2 : ℝ) ^ ((α - 3 - η) * (K : ℝ)) *
          (2 : ℝ) ^ (δ / 2)) := by
    have h1 : (36 : ℝ) * (Δx₀ : ℝ) ≤ 36 * (2 : ℝ) ^ K :=
      mul_le_mul_of_nonneg_left hdx0_R (by norm_num)
    have h2 : (Δx_S : ℝ) ≤
        M_drift * ((2 : ℝ) ^ K * (2 + 2 * α * (K : ℝ)) * ((2 / Real.log 2) * (2 : ℝ) ^ (δ / 2))) :=
      hΔxS_cap.trans (mul_le_mul_of_nonneg_left hS_plus_bound (by positivity))
    have h12 : (36 : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) ≤
        36 * (2 : ℝ) ^ K *
          (M_drift * ((2 : ℝ) ^ K * (2 + 2 * α * (K : ℝ)) *
            ((2 / Real.log 2) * (2 : ℝ) ^ (δ / 2)))) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    exact (mul_le_mul h12 h6W_le (by positivity) (by positivity)).trans_eq (by ring)
  have hpow2_comb :
      (2 : ℝ) ^ K * (2 : ℝ) ^ K * (2 : ℝ) ^ ((α - 3 - η) * (K : ℝ)) * (2 : ℝ) ^ (δ / 2) =
        (2 : ℝ) ^ ((α - 1 - η) * (K : ℝ) + δ / 2) := by
    rw [← Real.rpow_natCast 2 K, ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have hrad_ub : (36 : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) * (U_abs : ℝ) ≤
      (36 * M_drift * (2 / Real.log 2)) * (2 + 2 * α * (K : ℝ)) *
        (2 : ℝ) ^ ((α - 1 - η) * (K : ℝ) + δ / 2) := hpow2_comb ▸ hrad_ub1
  have hexp_gap : (((α - 1 - η) * (K : ℝ) + δ / 2) * (1 + ε)) ≤
      ((α - 1 - η / 2) * (K : ℝ) + δ) := by
    have h1 : (α - 1 - η) * ε ≤ η / 2 := by
      have hpos : (α - 1 - η) * ε ≤ α * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
      linarith
    have h1K : (α - 1 - η) * (K : ℝ) * ε ≤ (η / 2) * (K : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 hK_nn
      linarith
    have h2 : (δ / 2) * (1 + ε) ≤ δ := by
      have : (δ / 2) * ε ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hsplit : ((α - 1 - η) * (K : ℝ) + δ / 2) * (1 + ε) =
        (α - 1 - η) * (K : ℝ) + (α - 1 - η) * (K : ℝ) * ε + (δ / 2) * (1 + ε) := by ring
    linarith
  have hpow_rad : ((36 : ℝ) * (Δx₀ : ℝ) * (Δx_S : ℝ) * (U_abs : ℝ)) ^ (1 + ε) ≤
      (36 * M_drift * (2 / Real.log 2)) ^ (1 + ε) * (2 + 2 * α * (K : ℝ)) ^ (1 + ε) *
        (2 : ℝ) ^ ((α - 1 - η / 2) * (K : ℝ) + δ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hrad_ub (by positivity : (0 : ℝ) ≤ 1 + ε)
    have h2 : ((36 * M_drift * (2 / Real.log 2)) * (2 + 2 * α * (K : ℝ)) *
        (2 : ℝ) ^ ((α - 1 - η) * (K : ℝ) + δ / 2)) ^ (1 + ε) =
        (36 * M_drift * (2 / Real.log 2)) ^ (1 + ε) * (2 + 2 * α * (K : ℝ)) ^ (1 + ε) *
          (2 : ℝ) ^ (((α - 1 - η) * (K : ℝ) + δ / 2) * (1 + ε)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_gap) (by positivity))
  have hfinal_ub : (2 : ℝ) ^ (α * (K : ℝ) + δ) ≤
      (C₀ * (2 + 2 * α * (K : ℝ)) ^ (1 + ε)) * (2 : ℝ) ^ ((α - η / 2) * (K : ℝ) + δ) := by
    have h2S_eq : (2 : ℝ) ^ S = (2 : ℝ) ^ (α * (K : ℝ) + δ) := by
      rw [← Real.rpow_natCast 2 S, hS_eq]
    have hmain := htriple.trans (mul_le_mul (mul_le_mul_of_nonneg_right hdx0_R (by positivity))
      hpow_rad (by positivity) (by positivity))
    rw [h2S_eq] at hmain
    refine hmain.trans_eq ?_
    have hcomb : (2 : ℝ) ^ K * (2 : ℝ) ^ ((α - 1 - η / 2) * (K : ℝ) + δ) =
        (2 : ℝ) ^ ((α - η / 2) * (K : ℝ) + δ) := by
      rw [← Real.rpow_natCast 2 K, ← Real.rpow_add (by norm_num)]; congr 1; ring
    have hsplit_lhs :
        (2 : ℝ) ^ K * K_abc * ((36 * M_drift * (2 / Real.log 2)) ^ (1 + ε) *
            (2 + 2 * α * (K : ℝ)) ^ (1 + ε) * (2 : ℝ) ^ ((α - 1 - η / 2) * (K : ℝ) + δ)) =
          (K_abc * (36 * M_drift * (2 / Real.log 2)) ^ (1 + ε) * (2 + 2 * α * (K : ℝ)) ^ (1 + ε)) *
            ((2 : ℝ) ^ K * (2 : ℝ) ^ ((α - 1 - η / 2) * (K : ℝ) + δ)) := by
      ac_rfl
    rw [hsplit_lhs, ← hC₀_eq, hcomb]
  have hLHS_split : (2 : ℝ) ^ (α * (K : ℝ) + δ) =
      (2 : ℝ) ^ ((η / 2) * (K : ℝ)) * (2 : ℝ) ^ ((α - η / 2) * (K : ℝ) + δ) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hcancel : (2 : ℝ) ^ ((η / 2) * (K : ℝ)) ≤ C₀ * (2 + 2 * α * (K : ℝ)) ^ (1 + ε) :=
    le_of_mul_le_mul_right (hLHS_split ▸ hfinal_ub) (by positivity)
  exact not_lt_of_ge hcancel hbig

/-! ## 3. Clean-Room Conditional `abc` Cluster Exclusion & `(18, 12, 9)` Witness -/

/-- **Clean-Room Conditional Pairwise Strict-Valley Cluster Exclusion (`DE-0091` Counter-Attack):**
Assuming `StandardABCConjecture`, on any strict-valley slice `S ≥ α K` (`α > 3`, `3^A ≤ M_drift 2^S`),
every localised non-coalescing shell survivor pair `(x₀, w), (x'₀, w')` differing inside `[p₁, p₁ + W)`
with `W ≤ ((α - 3 - η) / log₂ 6) * K` is asymptotically excluded (`∀ K ≥ K₀`). -/
theorem conditional_standard_abc_excludes_localised_strict_valley_pairs
    (habc : StandardABCConjecture) (α η M_drift : ℝ)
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
        2 ^ S * x_S = 3 ^ A * x₀ + bohmShortNum (pref ++ mid ++ suff) →
        2 ^ S * x'_S = 3 ^ A * x'₀ + bohmShortNum (pref ++ mid' ++ suff) →
        (W : ℝ) ≤ ((α - 3 - η) / (Real.log 6 / Real.log 2)) * (K : ℝ) →
        False := by
  let ε : ℝ := min (1 / 4 : ℝ) (η / (2 * α))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη0 (by linarith))
  have hε_le_q : ε ≤ 1 / 4 := min_le_left _ _
  have hε_alpha : ε * α ≤ η / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_eq (by field_simp)
  obtain ⟨K_abc, hK_abc, habc_ineq⟩ := habc ε hε_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₀ : ℝ := K_abc * (36 * M_drift * (2 / Real.log 2)) ^ (1 + ε)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  obtain ⟨K₁, hK₁⟩ := asympt_two_pow_beats_poly α η ε C₀ hα hη0 hε_pos (by linarith) hC₀_nn
  refine ⟨max 1 K₁, fun K S A hK hS hAS hS_lb h3A pref mid mid' suff p₁ W x₀ x'₀ x_S x'_S
      hp hm1 hm2 hlen hones hones' hval hval' hne hx₀_lo hx₀_hi hx'₀_lo hx'₀_hi hxS_ne horb horb' hW => ?_⟩
  have hKK1 : K₁ ≤ K := le_trans (le_max_right _ _) hK
  rcases localised_window_bohmShortNum_diff_factorisation pref mid mid' suff p₁ W
    hp hm1 hm2 (by omega) hne with ⟨hdiff_eq, _hU_ne, hU_pos, hU_lt⟩
  have hlen' : (pref ++ mid' ++ suff).length = S := by
    simp only [List.length_append] at hlen ⊢
    omega
  have hdx0_ne : ((x'₀ : ℤ) - (x₀ : ℤ)) ≠ 0 := by
    intro h0
    have heq0 : x'₀ = x₀ := by omega
    rw [heq0] at horb'
    have hw1 := word_eq_shortcutItinerary_of_dvd (pref ++ mid ++ suff) x₀
      ⟨x_S, by rw [hlen, hones, horb]⟩
    have hw2 := word_eq_shortcutItinerary_of_dvd (pref ++ mid' ++ suff) x₀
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
  have hlock := strict_valley_endpoint_lock (pref ++ mid ++ suff) hval S A K x₀ x_S hlen hones hx₀_hi horb
  have hlock' := strict_valley_endpoint_lock (pref ++ mid' ++ suff) hval' S A K x'₀ x'_S hlen' hones' hx'₀_hi horb'
  have hdiv2S_cap : ∀ xs : ℕ, 2 ^ S * xs ≤ 3 ^ A * (2 ^ (K + 1) + 2 * A) →
      (xs : ℝ) ≤ M_drift * ((2 : ℝ) ^ (K + 1) + 2 * (S : ℝ)) := by
    intro xs hxs
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have h1 : (2 : ℝ) ^ S * (xs : ℝ) ≤ (3 : ℝ) ^ A * ((2 : ℝ) ^ (K + 1) + 2 * (A : ℝ)) := by
      exact_mod_cast hxs
    have h2 : (3 : ℝ) ^ A * ((2 : ℝ) ^ (K + 1) + 2 * (A : ℝ)) ≤
        (M_drift * (2 : ℝ) ^ S) * ((2 : ℝ) ^ (K + 1) + 2 * (A : ℝ)) :=
      mul_le_mul_of_nonneg_right h3A (by positivity)
    have h3 : (xs : ℝ) ≤ M_drift * ((2 : ℝ) ^ (K + 1) + 2 * (A : ℝ)) :=
      le_of_mul_le_mul_left (h1.trans (h2.trans_eq (by ring))) h2S_pos
    have hA_R : (A : ℝ) ≤ (S : ℝ) := by exact_mod_cast hAS
    have hA_S : (2 : ℝ) ^ (K + 1) + 2 * (A : ℝ) ≤ (2 : ℝ) ^ (K + 1) + 2 * (S : ℝ) := by linarith
    exact h3.trans (mul_le_mul_of_nonneg_left hA_S (by positivity))
  have hΔxS_cap : (Δx_S : ℝ) ≤ M_drift * ((2 : ℝ) ^ (K + 1) + 2 * (S : ℝ)) := by
    have hsub : (Δx_S : ℝ) ≤ max (x_S : ℝ) (x'_S : ℝ) := by
      exact_mod_cast (by dsimp [Δx_S]; omega : Δx_S ≤ max x_S x'_S)
    exact hsub.trans (max_le (hdiv2S_cap x_S hlock.1) (hdiv2S_cap x'_S hlock'.1))
  have htriple := coprime_triple_from_abc_equation K_abc ε hK_abc hε_pos habc_ineq
    A S p₁ (wordOnes suff) Δx₀ Δx_S U_abs hΔx₀_pos hΔxS_pos hU_pos
    ((3 : ℤ) ^ A * ((x'₀ : ℤ) - (x₀ : ℤ)))
    ((bohmShortNum (pref ++ mid' ++ suff) : ℤ) - (bohmShortNum (pref ++ mid ++ suff) : ℤ))
    ((2 : ℤ) ^ S * ((x'_S : ℤ) - (x_S : ℤ)))
    (by
      have h1 : (2 : ℤ) ^ S * x_S = (3 : ℤ) ^ A * x₀ + bohmShortNum (pref ++ mid ++ suff) := by
        exact_mod_cast horb
      have h2 : (2 : ℤ) ^ S * x'_S = (3 : ℤ) ^ A * x'₀ + bohmShortNum (pref ++ mid' ++ suff) := by
        exact_mod_cast horb'
      linarith)
    (by rw [Int.natAbs_mul]; simp [Δx₀])
    (by rw [hdiff_eq, Int.natAbs_mul, Int.natAbs_mul]; simp [U_abs])
    (by rw [Int.natAbs_mul]; simp [Δx_S])
  exact abc_localised_real_contradiction K S W Δx₀ Δx_S U_abs α η ε K_abc M_drift C₀
    ((S : ℝ) - α * (K : ℝ)) hα hη0 hε_pos hε_le_q hε_alpha hK_abc hM rfl (by ring)
    (by linarith) (by exact_mod_cast hΔx₀_lt.le) hΔxS_cap hW hU_lt htriple (hK₁ K hKK1)

/-- **Certified `(18, 12, 9)` Primitive Pairwise `abc` Witness (`q ≈ 1.4829 > 7/5 > 1`):**
Outer difference `3^12 * (1007 - 927) = 2^18 * (2045 - 1883) + (971345 - 923393)` divides by `1296`
to the primitive coprime triple `37 + 32768 = 32805` with `primeRadical ≤ 1110` (`1110^(7/5) < 32805`). -/
theorem certified_pairwise_abc_witness_18_12_9 :
    (3 ^ 12 * (1007 - 927) = 2 ^ 18 * (2045 - 1883) + (971345 - 923393)) ∧
    (37 + 32768 = 32805) ∧ Nat.Coprime 37 32768 ∧
    ((primeRadical (37 * 32768 * 32805) : ℝ) ^ ((7 : ℝ) / 5) < (32805 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, by decide, ?_⟩
  have hrad_tight : primeRadical (37 * 32768 * 32805) ≤ 1110 := by
    rw [show (37 * 32768 * 32805 : ℕ) = 2 ^ 15 * (3 ^ 8 * (5 ^ 1 * 37 ^ 1)) by norm_num]
    have h1 := primeRadical_mul_le (2 ^ 15) (3 ^ 8 * (5 ^ 1 * 37 ^ 1)) (by norm_num) (by norm_num)
    have h2 := primeRadical_mul_le (3 ^ 8) (5 ^ 1 * 37 ^ 1) (by norm_num) (by norm_num)
    have h3 := primeRadical_mul_le (5 ^ 1) (37 ^ 1) (by norm_num) (by norm_num)
    have p2 := primeRadical_prime_pow 2 15 (by norm_num)
    have p3 := primeRadical_prime_pow 3 8 (by norm_num)
    have p5 := primeRadical_prime_pow 5 1 (by norm_num)
    have p37 := primeRadical_prime_pow 37 1 (by norm_num)
    nlinarith
  have hpow5 : ((primeRadical (37 * 32768 * 32805) : ℝ) ^ ((7 : ℝ) / 5)) ^ (5 : ℕ) <
      (32805 : ℝ) ^ (5 : ℕ) := by
    have hrpow : ((primeRadical (37 * 32768 * 32805) : ℝ) ^ ((7 : ℝ) / 5)) ^ (5 : ℕ) =
        (primeRadical (37 * 32768 * 32805) : ℝ) ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    rw [hrpow]
    have h7 : (primeRadical (37 * 32768 * 32805) : ℝ) ^ 7 ≤ (1110 : ℝ) ^ 7 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrad_tight) 7
    linarith [show (1110 : ℝ) ^ 7 < (32805 : ℝ) ^ 5 by norm_num]
  exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow5

/-! ## 4. Principal Declaration `#218` -/

/-- **Principal Declaration `#218` (`strict_valley_pairwise_abc_localised_exclusion`):**
Unifies unconditional strict-valley drift/endpoint lock, Paper 153's `949/1051 > 0.81` unsigned
Fejer minimax ceiling, clean-room `StandardABCConjecture` localised cluster exclusion, and the
certified `(18, 12, 9)` primitive pairwise `q > 7/5` witness. -/
theorem strict_valley_pairwise_abc_localised_exclusion :
    (∀ w : List Bool, IsStrictValleyWord w →
      2 * bohmShortNum w ≤ wordOnes w * 3 ^ wordOnes w) ∧
    (∀ h c : ℝ, (949 / 1000 : ℝ) ≤ h → h ≤ 1 →
      (949 / 1051 : ℝ) ≤ max (1 - (1 - h) * c) (h * c / 2) ∧ (81 / 100 : ℝ) < 949 / 1051) ∧
    (StandardABCConjecture → ∀ (α η M_drift : ℝ),
      3 < α → 0 < η → η < α - 3 → 1 ≤ M_drift →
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
          2 ^ S * x_S = 3 ^ A * x₀ + bohmShortNum (pref ++ mid ++ suff) →
          2 ^ S * x'_S = 3 ^ A * x'₀ + bohmShortNum (pref ++ mid' ++ suff) →
          (W : ℝ) ≤ ((α - 3 - η) / (Real.log 6 / Real.log 2)) * (K : ℝ) →
          False) ∧
    ((37 + 32768 = 32805) ∧ Nat.Coprime 37 32768 ∧
      ((primeRadical (37 * 32768 * 32805) : ℝ) ^ ((7 : ℝ) / 5) < (32805 : ℝ))) :=
  ⟨strict_valley_two_mul_bohmShortNum_le,
    unsigned_fejer_minimax_floor_above_krasikov,
    conditional_standard_abc_excludes_localised_strict_valley_pairs,
    ⟨certified_pairwise_abc_witness_18_12_9.2.1,
      certified_pairwise_abc_witness_18_12_9.2.2.1,
      certified_pairwise_abc_witness_18_12_9.2.2.2⟩⟩

end PostTaoBridge.StrictValleyPairwiseABCRepulsion

-- APAF Bioinformatics | StrictValleyPairwiseABCRepulsion.lean | Approved | 2026-12-13
