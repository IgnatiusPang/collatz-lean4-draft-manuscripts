/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicTwoLogParamBound

namespace CollatzAnalytic.PadicTwoLogUnconditional

open scoped BigOperators Classical
open Polynomial Matrix
open CollatzLean
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.PadicPrimeGrowth
open CollatzAnalytic.MultiPrimeTransferExclusion
open CollatzAnalytic.SturmianDiscrepancyCycles

private lemma padicValNat_coprime_two_log_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ C_p : ℝ, 0 ≤ C_p ∧
      ∀ S₀ A₀ : ℕ, Nat.Coprime S₀ A₀ → 1 ≤ S₀ → 1 ≤ A₀ → 3 ^ A₀ < 2 ^ S₀ →
        (padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) : ℝ) ≤
          C_p * (Real.log (S₀ : ℝ)) ^ 2 := by
  let S_cut : ℕ := 10 ^ 18 * p ^ 4
  let C_small : ℝ := (p * S_cut : ℝ) / (Real.log 2) ^ 2
  let facR : ℝ := (20000000 * (p : ℝ)) / Real.log 2 + 20 + 1 / Real.log 2
  let C_large : ℝ := 144 * (p : ℝ) ^ 2 * facR ^ 2
  refine ⟨max C_small C_large, le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro S₀ A₀ hcop hS0 hA0 hlt0
  have hS0_ge2 : 2 ≤ S₀ := by
    by_contra hlt2
    have hS1 : S₀ = 1 := by omega
    have h3 : 3 ≤ 3 ^ A₀ := Nat.le_self_pow (by omega) 3
    rw [hS1] at hlt0
    omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogS_ge : Real.log 2 ≤ Real.log (S₀ : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hS0_ge2)
  have hlogS_pos : 0 < Real.log (S₀ : ℝ) := lt_of_lt_of_le hlog2_pos hlogS_ge
  have hAS0 : A₀ ≤ S₀ := by
    by_contra hnot
    have h2le3 : 2 ^ A₀ ≤ 3 ^ A₀ := Nat.pow_le_pow_left (by decide) A₀
    have h2lt : 2 ^ S₀ < 2 ^ A₀ := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  set E₀ := padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀))
  by_cases hsmall : S₀ ≤ S_cut
  · have hsub_pos : 0 < 2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀) := by
      rw [mul_comm (p - 1) S₀, mul_comm (p - 1) A₀, pow_mul, pow_mul]
      have hpow := Nat.pow_lt_pow_left hlt0 (by omega : p - 1 ≠ 0)
      omega
    have hp_fact : Fact p.Prime := ⟨hp⟩
    have hpow_dvd : p ^ E₀ ∣ (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) := by
      dsimp only [E₀]
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hsub_pos.ne').mpr le_rfl
    have hpow_le : p ^ E₀ ≤ 2 ^ ((p - 1) * S₀) :=
      le_trans (Nat.le_of_dvd hsub_pos hpow_dvd) (Nat.sub_le _ _)
    have hE0_le_2 : 2 ^ E₀ ≤ 2 ^ (p * S_cut) := by
      have h2le : 2 ^ E₀ ≤ p ^ E₀ := Nat.pow_le_pow_left (by omega) E₀
      have h2mono : 2 ^ ((p - 1) * S₀) ≤ 2 ^ (p * S_cut) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.sub_le p 1) hsmall)
      exact le_trans h2le (le_trans hpow_le h2mono)
    have hE0_nat : E₀ ≤ p * S_cut := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hE0_le_2
    have hE0_real : (E₀ : ℝ) ≤ (p * S_cut : ℝ) := by exact_mod_cast hE0_nat
    have hlog_sq : 1 ≤ (Real.log (S₀ : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
      rw [one_le_div (pow_pos hlog2_pos 2)]
      exact pow_le_pow_left₀ hlog2_pos.le hlogS_ge 2
    calc (E₀ : ℝ) ≤ (p * S_cut : ℝ) * 1 := by linarith
      _ ≤ (p * S_cut : ℝ) * ((Real.log (S₀ : ℝ)) ^ 2 / (Real.log 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = C_small * (Real.log (S₀ : ℝ)) ^ 2 := by dsimp [C_small]; ring
      _ ≤ max C_small C_large * (Real.log (S₀ : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · push Not at hsmall
    let R_min : ℕ := 20000000 * p
    let R : ℕ := max R_min (Nat.ceil (20 * Real.log (S₀ : ℝ)))
    let L : ℕ := 36 * p * R
    let K : ℕ := 144 * p ^ 2 * R
    have hR_ge_min : R_min ≤ R := le_max_left _ _
    have hR_ge_4 : 4 ≤ R := by
      have : 4 ≤ R_min := by dsimp [R_min]; omega
      omega
    have hR_ge_8 : 8 ≤ R := by
      have : 8 ≤ R_min := by dsimp [R_min]; omega
      omega
    have hR_ge_log : 20 * Real.log (S₀ : ℝ) ≤ (R : ℝ) := by
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right R_min _)
    have hR_upper : (R : ℝ) ≤ facR * Real.log (S₀ : ℝ) := by
      have hceil_lt : (Nat.ceil (20 * Real.log (S₀ : ℝ)) : ℝ) < 20 * Real.log (S₀ : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1 : (R : ℝ) ≤ (R_min : ℝ) + (20 * Real.log (S₀ : ℝ) + 1) := by
        dsimp only [R]
        rcases max_cases R_min (Nat.ceil (20 * Real.log (S₀ : ℝ))) with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · rw [hmax]; linarith
        · rw [hmax]; linarith
      have hRmin_le : (R_min : ℝ) ≤ ((20000000 * (p : ℝ)) / Real.log 2) * Real.log (S₀ : ℝ) := by
        have : (R_min : ℝ) = 20000000 * (p : ℝ) := by dsimp [R_min]; push_cast; ring
        rw [this, div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        exact mul_le_mul_of_nonneg_left hlogS_ge (by positivity)
      have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (S₀ : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos]; linarith
      dsimp [facR]
      linarith
    have hK_pos : 1 ≤ K := by dsimp [K]; nlinarith
    have hL_pos : 1 ≤ L := by dsimp [L]; nlinarith
    have hLS : L < S₀ := by
      have hsqrt_ge : 10 ^ 9 * (p : ℝ) ^ 2 ≤ Real.sqrt (S₀ : ℝ) := by
        have hsq : (10 ^ 9 * (p : ℝ) ^ 2) ^ 2 ≤ (S₀ : ℝ) := by
          have : (S_cut : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hsmall.le
          have heq : (10 ^ 9 * (p : ℝ) ^ 2) ^ 2 = (S_cut : ℝ) := by
            dsimp [S_cut]; push_cast; ring
          linarith
        exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
      have hlog_sqrt := real_log_le_two_sqrt (by positivity : (0 : ℝ) < S₀)
      have hL_real : (L : ℝ) ≤ 36 * (p : ℝ) * ((R_min : ℝ) + 20 * Real.log (S₀ : ℝ) + 1) := by
        have hceil_lt : (Nat.ceil (20 * Real.log (S₀ : ℝ)) : ℝ) < 20 * Real.log (S₀ : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hR_le : (R : ℝ) ≤ (R_min : ℝ) + 20 * Real.log (S₀ : ℝ) + 1 := by
          dsimp only [R]
          rcases max_cases R_min (Nat.ceil (20 * Real.log (S₀ : ℝ))) with ⟨hmax, _⟩ | ⟨hmax, _⟩
          · rw [hmax]; linarith
          · rw [hmax]; linarith
        have hL_eq : (L : ℝ) = 36 * (p : ℝ) * (R : ℝ) := by dsimp [L]; push_cast; ring
        rw [hL_eq]
        exact mul_le_mul_of_nonneg_left hR_le (by positivity)
      have h1 : 36 * (p : ℝ) * (R_min : ℝ) + 36 * (p : ℝ) < (S₀ : ℝ) / 2 := by
        have hScut_lt : (S_cut : ℝ) < (S₀ : ℝ) := by exact_mod_cast hsmall
        have h1' : 36 * (p : ℝ) * (R_min : ℝ) + 36 * (p : ℝ) ≤ 720000036 * (p : ℝ) ^ 2 := by
          dsimp [R_min]; push_cast
          have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
          nlinarith
        have h2' : 720000036 * (p : ℝ) ^ 2 < (S_cut : ℝ) / 2 := by
          have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          have hp2_pos : 0 < (p : ℝ) ^ 2 := by positivity
          have hScut_eq : (S_cut : ℝ) / 2 = (10 ^ 18 * (p : ℝ) ^ 2 / 2) * (p : ℝ) ^ 2 := by
            dsimp [S_cut]; push_cast; ring
          rw [hScut_eq]
          refine mul_lt_mul_of_pos_right ?_ hp2_pos
          nlinarith
        linarith
      have h2 : 36 * (p : ℝ) * (20 * Real.log (S₀ : ℝ)) < (S₀ : ℝ) / 2 := by
        have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        have hS_sq : Real.sqrt (S₀ : ℝ) ^ 2 = (S₀ : ℝ) := Real.sq_sqrt (by positivity)
        have hsqrt_pos : 0 < Real.sqrt (S₀ : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hmul : 1440 * (p : ℝ) * Real.sqrt (S₀ : ℝ) < (S₀ : ℝ) / 2 := by
          nlinarith [hsqrt_ge, hS_sq]
        nlinarith [hlog_sqrt]
      have hL_lt_real : (L : ℝ) < (S₀ : ℝ) := by linarith
      exact_mod_cast hL_lt_real
    have hgrid_big : zeroBound L (K - 1) (R - 1) < (L + 1) ^ 2 := by
      dsimp only [zeroBound]
      have hsqrt_ub : Nat.sqrt (8 * (L + 1) ^ 2 * (K - 1) * (R - 1)) ≤ (L + 1) * (34 * p * R) := by
        have h1 : (K - 1) * (R - 1) ≤ 144 * p ^ 2 * R ^ 2 := by
          calc (K - 1) * (R - 1) ≤ K * R := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
            _ = 144 * p ^ 2 * R ^ 2 := by dsimp [K]; ring
        have hsq : 8 * (L + 1) ^ 2 * (K - 1) * (R - 1) ≤
            ((L + 1) * (34 * p * R)) * ((L + 1) * (34 * p * R)) := by
          calc 8 * (L + 1) ^ 2 * (K - 1) * (R - 1)
              = 8 * (L + 1) ^ 2 * ((K - 1) * (R - 1)) := by ring
            _ ≤ 8 * (L + 1) ^ 2 * (144 * p ^ 2 * R ^ 2) := Nat.mul_le_mul_left _ h1
            _ = (L + 1) ^ 2 * (1152 * p ^ 2 * R ^ 2) := by ring
            _ ≤ (L + 1) ^ 2 * (34 * p * R) ^ 2 := by
                refine Nat.mul_le_mul_left _ ?_
                have : 1152 * p ^ 2 * R ^ 2 ≤ 1156 * p ^ 2 * R ^ 2 := by
                  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
                simpa [mul_pow] using this
            _ = ((L + 1) * (34 * p * R)) * ((L + 1) * (34 * p * R)) := by ring
        exact le_trans (Nat.sqrt_le_sqrt hsq) (by rw [Nat.sqrt_eq])
      have hL_sq : (L + 1) ^ 2 = 1296 * p ^ 2 * R ^ 2 + 72 * p * R + 1 := by
        dsimp only [L]; ring
      have hprod : (L + 1) * (34 * p * R) = 1224 * p ^ 2 * R ^ 2 + 34 * p * R := by
        dsimp only [L]; ring
      have hlin_ub : (K - 1) + (R - 1) + (R - 1) * (L + 1) ≤ 144 * p ^ 2 * R + 36 * p * R ^ 2 + 2 * R := by
        have hRL : (R - 1) * (L + 1) ≤ R * (L + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have hRmul : R * (L + 1) = 36 * p * R ^ 2 + R := by dsimp only [L]; ring
        have hK_le : K - 1 ≤ 144 * p ^ 2 * R := by dsimp only [K]; exact Nat.sub_le _ _
        have hR_le : R - 1 ≤ R := Nat.sub_le _ _
        omega
      have hgap : 144 * p ^ 2 * R + 36 * p * R ^ 2 + 2 * R < 72 * p ^ 2 * R ^ 2 + 38 * p * R + 1 := by
        have h1 : 144 * p ^ 2 * R ≤ 18 * p ^ 2 * R ^ 2 := by
          calc 144 * p ^ 2 * R = (18 * p ^ 2 * R) * 8 := by ring
            _ ≤ (18 * p ^ 2 * R) * R := Nat.mul_le_mul_left _ hR_ge_8
            _ = 18 * p ^ 2 * R ^ 2 := by ring
        have h2 : 36 * p * R ^ 2 ≤ 8 * p ^ 2 * R ^ 2 := by
          calc 36 * p * R ^ 2 ≤ (8 * 5) * p * R ^ 2 := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
            _ ≤ (8 * p) * p * R ^ 2 := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hp5))
            _ = 8 * p ^ 2 * R ^ 2 := by ring
        have h3 : 2 * R ≤ 38 * p * R := by
          calc 2 * R ≤ (38 * 5) * R := Nat.mul_le_mul_right _ (by decide)
            _ ≤ (38 * p) * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 38 hp5)
        have h4 : 18 * p ^ 2 * R ^ 2 + 8 * p ^ 2 * R ^ 2 < 72 * p ^ 2 * R ^ 2 := by
          have hpR_pos : 0 < p ^ 2 * R ^ 2 := by positivity
          calc 18 * p ^ 2 * R ^ 2 + 8 * p ^ 2 * R ^ 2 = 26 * (p ^ 2 * R ^ 2) := by ring
            _ < 72 * (p ^ 2 * R ^ 2) := Nat.mul_lt_mul_of_pos_right (by decide) hpR_pos
            _ = 72 * p ^ 2 * R ^ 2 := by ring
        calc 144 * p ^ 2 * R + 36 * p * R ^ 2 + 2 * R
            ≤ 18 * p ^ 2 * R ^ 2 + 8 * p ^ 2 * R ^ 2 + 38 * p * R := by omega
          _ < 72 * p ^ 2 * R ^ 2 + 38 * p * R + 1 := by omega
      calc (K - 1) + (R - 1) + (R - 1) * (L + 1) + Nat.sqrt (8 * (L + 1) ^ 2 * (K - 1) * (R - 1))
          ≤ (144 * p ^ 2 * R + 36 * p * R ^ 2 + 2 * R) + (L + 1) * (34 * p * R) :=
            Nat.add_le_add hlin_ub hsqrt_ub
        _ < (72 * p ^ 2 * R ^ 2 + 38 * p * R + 1) + (1224 * p ^ 2 * R ^ 2 + 34 * p * R) := by
            rw [hprod]; exact Nat.add_lt_add_right hgap _
        _ = (L + 1) ^ 2 := by rw [hL_sq]; ring
    -- Either E₀ < K * (R - 1) (done!) or K * (R - 1) <= E₀ (contradiction!)
    by_cases hE_lt : E₀ ≤ K * (R - 1)
    · have hE_real : (E₀ : ℝ) ≤ (K : ℝ) * (R : ℝ) := by
        have : E₀ ≤ K * R := le_trans hE_lt (Nat.mul_le_mul_left K (Nat.sub_le _ _))
        exact_mod_cast this
      have hKR_real : (K : ℝ) * (R : ℝ) = 144 * (p : ℝ) ^ 2 * (R : ℝ) ^ 2 := by
        dsimp [K]; push_cast; ring
      have hR_sq : (R : ℝ) ^ 2 ≤ (facR * Real.log (S₀ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg R) hR_upper 2
      have hKR_bound : 144 * (p : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ C_large * (Real.log (S₀ : ℝ)) ^ 2 := by
        dsimp [C_large]
        calc 144 * (p : ℝ) ^ 2 * (R : ℝ) ^ 2
            ≤ 144 * (p : ℝ) ^ 2 * (facR * Real.log (S₀ : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hR_sq (by positivity)
          _ = 144 * (p : ℝ) ^ 2 * facR ^ 2 * (Real.log (S₀ : ℝ)) ^ 2 := by ring
      exact le_trans hE_real (by
        rw [hKR_real]
        exact le_trans hKR_bound (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    · exfalso
      push Not at hE_lt
      obtain ⟨rows, hrows_le, hdet_ne⟩ :=
        exists_nonvanishing_minor_of_params p S₀ A₀ K R L hp hp5 hcop hLS hA0 hK_pos hR_ge_4 hgrid_big
      have hlow_val := laurent_padic_interp_matrix_valuation_lower_bound p S₀ A₀ K R (K * (R - 1))
        hp hp5 hcop hS0 hA0 hlt0 hK_pos (by omega) hE_lt.le le_rfl rows hdet_ne
      have hup_det := laurent_padic_interp_matrix_archimedean_bound S₀ A₀ (p - 1) K R L
        hL_pos (by omega) rows hrows_le
      exact padicValNat_coprime_contradiction p S₀ A₀ K L R rows hp hp5 hAS0 hS0_ge2
        rfl rfl hR_ge_8 hR_ge_min hR_ge_log hlow_val hup_det hdet_ne

/-- **Principal Declaration 4 (`unconditional_hasPadicTwoLogBound`):**
Unconditional effective Bugeaud-Laurent `p`-adic linear-forms bound: for every cutoff `B >= 5`,
there exists `C >= 0` satisfying `HasPadicTwoLogBound B C` (`v_p(2^S - 3^A) <= C * (log S)^2`
for all primes `5 <= p <= B`, `S >= 2`, `A >= 1`, `3^A < 2^S`). -/
theorem unconditional_hasPadicTwoLogBound :
    ∀ B : ℕ, 5 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ CollatzAnalytic.PadicPrimeGrowth.HasPadicTwoLogBound B C := by
  intro B _hB5
  let primesB := (Finset.Icc 5 B).filter Nat.Prime
  have hCp : ∀ p ∈ primesB, ∃ C_p : ℝ, 0 ≤ C_p ∧
      ∀ S₀ A₀ : ℕ, Nat.Coprime S₀ A₀ → 1 ≤ S₀ → 1 ≤ A₀ → 3 ^ A₀ < 2 ^ S₀ →
        (padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) : ℝ) ≤
          C_p * (Real.log (S₀ : ℝ)) ^ 2 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact padicValNat_coprime_two_log_bound p hp.2 hp.1.1
  let Cp : ℕ → ℝ := fun p => if hp : p ∈ primesB then Classical.choose (hCp p hp) else 0
  let C_sum : ℝ := ∑ p ∈ primesB, Cp p
  have hC_nonneg : 0 ≤ C_sum := by
    refine Finset.sum_nonneg fun p hp => ?_
    dsimp [Cp]
    simp only [hp, ↓reduceDIte]
    exact (Classical.choose_spec (hCp p hp)).1
  refine ⟨C_sum + 1 / Real.log 2, add_nonneg hC_nonneg (by positivity), ?_⟩
  intro p hp hp5 hpB S A hS2 hA1 hlt
  have hp_mem : p ∈ primesB := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpB⟩, hp⟩
  have hstrip := lte_two_pow_sub_three_pow_gcd_strip p S A hp hp5 (by omega) hA1 hlt
  set g := Nat.gcd S A
  set S₀ := S / g
  set A₀ := A / g
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left A (by omega)
  have hcop0 : Nat.Coprime S₀ A₀ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hg_dvd_S : g ∣ S := Nat.gcd_dvd_left S A
  have hg_dvd_A : g ∣ A := Nat.gcd_dvd_right S A
  have hS0_pos : 1 ≤ S₀ := Nat.div_pos (Nat.gcd_le_left A (by omega)) hg_pos
  have hA0_pos : 1 ≤ A₀ := Nat.div_pos (Nat.gcd_le_right S hA1) hg_pos
  have hS_eq : S₀ * g = S := Nat.div_mul_cancel hg_dvd_S
  have hA_eq : A₀ * g = A := Nat.div_mul_cancel hg_dvd_A
  have hlt0 : 3 ^ A₀ < 2 ^ S₀ := by
    by_contra hnot
    push Not at hnot
    have hpow : (2 ^ S₀) ^ g ≤ (3 ^ A₀) ^ g := Nat.pow_le_pow_left hnot g
    rw [← pow_mul, ← pow_mul, hS_eq, hA_eq] at hpow
    omega
  have hS0_le_S : S₀ ≤ S := Nat.div_le_self S g
  have hCp_spec := (Classical.choose_spec (hCp p hp_mem)).2 S₀ A₀ hcop0 hS0_pos hA0_pos hlt0
  have hCp_nonneg : 0 ≤ Cp p := by
    dsimp [Cp]; simp only [hp_mem, ↓reduceDIte]
    exact (Classical.choose_spec (hCp p hp_mem)).1
  have hCp_le_sum : Cp p ≤ C_sum := by
    refine Finset.single_le_sum (fun q hq => ?_) hp_mem
    dsimp [Cp]; simp only [hq, ↓reduceDIte]
    exact (Classical.choose_spec (hCp q hq)).1
  have hlogS0_nonneg : 0 ≤ Real.log (S₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hS0_pos)
  have hlogS0_le : Real.log (S₀ : ℝ) ≤ Real.log (S : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hS0_le_S)
  have hlog_sq_le : (Real.log (S₀ : ℝ)) ^ 2 ≤ (Real.log (S : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlogS0_nonneg hlogS0_le 2
  have hterm_cop : (padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) : ℝ) ≤
      C_sum * (Real.log (S : ℝ)) ^ 2 := by
    have h1 : (padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) : ℝ) ≤
        Cp p * (Real.log (S₀ : ℝ)) ^ 2 := by
      dsimp [Cp]; simp only [hp_mem, ↓reduceDIte]; exact hCp_spec
    calc (padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) : ℝ)
        ≤ Cp p * (Real.log (S₀ : ℝ)) ^ 2 := h1
      _ ≤ C_sum * (Real.log (S₀ : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hCp_le_sum (sq_nonneg _)
      _ ≤ C_sum * (Real.log (S : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq_le hC_nonneg
  have hlog_g : (padicValNat p g : ℝ) ≤ (1 / Real.log 2) * (Real.log (S : ℝ)) ^ 2 := by
    have hp_pow : p ^ Nat.log p S ≤ S := Nat.pow_log_le_self p (by omega)
    have hp_powR : (p : ℝ) ^ Nat.log p S ≤ (S : ℝ) := by exact_mod_cast hp_pow
    have hlog_nat : (Nat.log p S : ℝ) * Real.log (p : ℝ) ≤ Real.log (S : ℝ) := by
      have := Real.log_le_log (by positivity) hp_powR
      rwa [Real.log_pow] at this
    have hlogp_gt : (1 : ℝ) < Real.log (p : ℝ) :=
      lt_of_lt_of_le real_log_five_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hp5))
    have hlog_le_S : (Nat.log p S : ℝ) ≤ Real.log (S : ℝ) := by
      have : (Nat.log p S : ℝ) ≤ (Nat.log p S : ℝ) * Real.log (p : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hlogp_gt.le
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogS_ge : Real.log 2 ≤ Real.log (S : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hS2)
    have h1_le : 1 ≤ (1 / Real.log 2) * Real.log (S : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos]; linarith [hlogS_ge]
    have hg_le_nat : (padicValNat p g : ℝ) ≤ (Nat.log p S : ℝ) := by exact_mod_cast hstrip.2
    calc (padicValNat p g : ℝ) ≤ Real.log (S : ℝ) := le_trans hg_le_nat hlog_le_S
      _ = Real.log (S : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.log (S : ℝ) * ((1 / Real.log 2) * Real.log (S : ℝ)) :=
          mul_le_mul_of_nonneg_left h1_le (le_trans hlog2_pos.le hlogS_ge)
      _ = (1 / Real.log 2) * (Real.log (S : ℝ)) ^ 2 := by ring
  have hcast_sum : (padicValNat p (2 ^ S - 3 ^ A) : ℝ) ≤
      (padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) : ℝ) + (padicValNat p g : ℝ) := by
    exact_mod_cast hstrip.1
  linarith

/-! ## 5. Unconditional GPF Growth & CRT Multi-Prime Cycle-Seed Pinch -/

/-- **Principal Declaration 5 (`unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop`):**
Unconditional `P^+(2^S - 3^A) -> infty` as `S -> infty`: for every cutoff `B`, there exists `S₀`
such that for all `S >= S₀`, `A >= 1` with `3^A < 2^S`, `2^S - 3^A` has a prime divisor `q > B`. -/
theorem unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop :
    ∀ B : ℕ, ∃ S₀ : ℕ, ∀ S A : ℕ, S₀ ≤ S → 1 ≤ A → 3 ^ A < 2 ^ S →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ A) := by
  intro B
  obtain ⟨C, hC, hbl⟩ := unconditional_hasPadicTwoLogBound (max 5 B) (le_max_left _ _)
  obtain ⟨S₀, hS₀⟩ := bugeaud_laurent_pade14_gpf_tendsto_atTop (max 5 B) C hC hbl
  refine ⟨S₀, fun S A hS hA hlt => ?_⟩
  obtain ⟨q, hq, hq_gt, hq_dvd⟩ := hS₀ S A hS hA hlt
  exact ⟨q, hq, lt_of_le_of_lt (le_max_right 5 B) hq_gt, hq_dvd⟩

/-- **Principal Declaration 6 (`unconditional_gpf_crt_cycle_seed_pinch`):**
Connects `unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop` with
`MultiPrimeTransferExclusion` (`prod_primes_dvd_of_forall_dvd`,
`crt_multiprime_selPoly_exclusion`) and `linear_form_kappa14_tight_small` (`rhin1987`) for
short-interval cycle seeds `[2^71 + 1, X_cap]` (`barina2025`). -/
theorem unconditional_gpf_crt_cycle_seed_pinch
    (U V : List Bool) (a b : ℕ)
    (hsmooth : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b)
    (hdet_pos : 0 < listStammerDet U V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hV_ones : 1 ≤ shortcutOnes V)
    (B : ℕ) :
    ∃ S₀ : ℕ, ∀ s : List Bool, true ∈ s →
      let w := asyncBlocksWord U V s
      S₀ ≤ w.length → 2 ≤ w.length → 3 ^ shortcutOnes w < 2 ^ w.length →
      ∀ P : Finset ℕ, (∀ r ∈ P, r.Prime ∧ 5 ≤ r) → (∀ r ∈ P, r ∣ cycleDen w) →
      ∃ q : ℕ, q.Prime ∧ max 5 B ≤ q ∧ B < q ∧ q ∣ cycleDen w ∧
        (2 : ℝ) ^ w.length / ((30 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14) ≤ (cycleDen w : ℝ) ∧
        (∀ x₀ X_cap : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ X_cap →
          x₀ * cycleDen w = shortcutWordDrift w →
          (∀ [Fact q.Prime], blockTransferMat q w = 1) ∧
          (∏ r ∈ insert q P, r) ∣ asyncSelPoly U V s ∧
          ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (2 ^ 71 + 1 : ℤ) -
              (shortcutWordDrift U : ℤ) ≤
            (2 : ℤ) ^ a * (3 : ℤ) ^ b * ((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ) ∧
          (2 : ℤ) ^ a * (3 : ℤ) ^ b * ((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ) ≤
            ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (X_cap : ℤ) -
              (shortcutWordDrift U : ℤ)) ∧
        (2 ^ (s.count false * U.length) * 3 ^ (s.count true * shortcutOnes V) ≤
            (3 ^ shortcutOnes V - 2 ^ V.length) * ∏ r ∈ insert q P, r →
          ∀ x₀ : ℕ, ¬ (x₀ * cycleDen w = shortcutWordDrift w)) := by
  obtain ⟨S₀, hS₀⟩ := unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop (max 5 B)
  refine ⟨S₀, fun s hs_true => ?_⟩
  intro w hSw hS2 hlt P hP_prime hP_dvd
  have hw_ones : 1 ≤ shortcutOnes w := by
    change 1 ≤ shortcutOnes (asyncBlocksWord U V s)
    rw [asyncBlocksWord_shortcutOnes]
    have hs1 : 1 ≤ s.count true := List.count_pos_iff.mpr hs_true
    nlinarith
  obtain ⟨q, hq_prime, hq_gt, hq_dvd⟩ := hS₀ w.length (shortcutOnes w) hSw hw_ones hlt
  have hq5 : 5 ≤ q := le_trans (le_max_left 5 B) hq_gt.le
  have hqB : B < q := lt_of_le_of_lt (le_max_right 5 B) hq_gt
  have hq_max : max 5 B ≤ q := hq_gt.le
  have hq_D : q ∣ cycleDen w := hq_dvd
  have hP'_prime : ∀ r ∈ insert q P, r.Prime ∧ 5 ≤ r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrP
    · exact ⟨hq_prime, hq5⟩
    · exact hP_prime r hrP
  have hP'_dvd : ∀ r ∈ insert q P, r ∣ cycleDen w := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrP
    · exact hq_D
    · exact hP_dvd r hrP
  -- Rhin 1987 / Padé κ = 14 lower bound on cycleDen w
  have hD_pade : (2 : ℝ) ^ w.length / ((30 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14) ≤ (cycleDen w : ℝ) := by
    have hAS : shortcutOnes w ≤ w.length := shortcutOnes_le_length w
    have hlin := CollatzAnalytic.linear_form_kappa14_tight_small w.length (shortcutOnes w) (by omega) hAS
    have hlin_pos : 0 < (w.length : ℝ) * Real.log 2 - (shortcutOnes w : ℝ) * Real.log 3 := by
      have : Real.log ((3 : ℝ) ^ shortcutOnes w) < Real.log ((2 : ℝ) ^ w.length) :=
        Real.log_lt_log (by positivity) (by exact_mod_cast hlt)
      rw [Real.log_pow, Real.log_pow] at this
      linarith
    rw [abs_of_pos hlin_pos] at hlin
    have hD_cast : (cycleDen w : ℝ) = (2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w := by
      unfold cycleDen; rw [Nat.cast_sub hlt.le]; push_cast; rfl
    rw [hD_cast]
    have hmvt : (w.length : ℝ) * Real.log 2 - (shortcutOnes w : ℝ) * Real.log 3 ≤
        ((2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w) / (3 : ℝ) ^ shortcutOnes w := by
      have heq : (w.length : ℝ) * Real.log 2 - (shortcutOnes w : ℝ) * Real.log 3 =
          Real.log ((2 : ℝ) ^ w.length / (3 : ℝ) ^ shortcutOnes w) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      rw [heq]
      calc Real.log ((2 : ℝ) ^ w.length / (3 : ℝ) ^ shortcutOnes w)
          ≤ (2 : ℝ) ^ w.length / (3 : ℝ) ^ shortcutOnes w - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = ((2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w) / (3 : ℝ) ^ shortcutOnes w := by field_simp
    have hden_pos : 0 < (2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w := by
      have : (3 : ℝ) ^ shortcutOnes w < (2 : ℝ) ^ w.length := by exact_mod_cast hlt
      linarith
    by_cases hhalf : (2 : ℝ) ^ w.length / 2 ≤ (3 : ℝ) ^ shortcutOnes w
    · have hmvt2 : (w.length : ℝ) * Real.log 2 - (shortcutOnes w : ℝ) * Real.log 3 ≤
          ((2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w) / ((2 : ℝ) ^ w.length / 2) :=
        le_trans hmvt (div_le_div_of_nonneg_left hden_pos.le (by positivity) hhalf)
      have hdiv_ge : (1 : ℝ) / ((15 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14) ≤
          (w.length : ℝ) * Real.log 2 - (shortcutOnes w : ℝ) * Real.log 3 :=
        (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hlin)
      have hcomb := le_trans hdiv_ge hmvt2
      calc (2 : ℝ) ^ w.length / ((30 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14)
          = (1 / ((15 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14)) * ((2 : ℝ) ^ w.length / 2) := by ring
        _ ≤ (((2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w) / ((2 : ℝ) ^ w.length / 2)) *
              ((2 : ℝ) ^ w.length / 2) := mul_le_mul_of_nonneg_right hcomb (by positivity)
        _ = (2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w := by
            have hne : (2 : ℝ) ^ w.length / 2 ≠ 0 := by positivity
            field_simp [hne]
    · push Not at hhalf
      have hS14 : (1 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14 := by
        have h1 : (1 : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast (by omega : 1 ≤ w.length)
        have h14 : (1 : ℝ) ≤ (w.length : ℝ) ^ 14 := one_le_pow₀ h1
        nlinarith
      calc (2 : ℝ) ^ w.length / ((30 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14)
          = ((2 : ℝ) ^ w.length / 2) * (1 / ((15 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14)) := by ring
        _ ≤ ((2 : ℝ) ^ w.length / 2) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hS14) (by positivity)
        _ ≤ (2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w := by linarith
  refine ⟨q, hq_prime, hq_max, hqB, hq_D, hD_pade, ?_, ?_⟩
  · intro x₀ X_cap hx_lo hx_hi hcyc
    have hdvd_cyc : cycleDen w ∣ shortcutWordDrift w := ⟨x₀, by linarith⟩
    have hprod_dvd : (∏ r ∈ insert q P, r) ∣ asyncSelPoly U V s := by
      refine prod_primes_dvd_of_forall_dvd (insert q P) _ (fun r hr => (hP'_prime r hr).1) ?_
      intro r hr
      exact smooth_det_prime_dvd_selPoly_of_dvd_drift U V a b hsmooth s r
        (hP'_prime r hr).1 (hP'_prime r hr).2 hlt (hP'_dvd r hr) (dvd_trans (hP'_dvd r hr) hdvd_cyc)
    have hD_pos : 0 < cycleDen w := by unfold cycleDen; omega
    have hsel_dvd : cycleDen w ∣ asyncSelPoly U V s := by
      have hid := asyncBlocksWord_drift_det_identity U V s
      have hD_def : ((cycleDen w : ℕ) : ℤ) = (2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w := by
        unfold cycleDen; rw [Nat.cast_sub hlt.le]; push_cast; rfl
      change ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift w : ℤ) -
          (shortcutWordDrift U : ℤ) * ((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w) =
          listStammerDet U V * (asyncSelPoly U V s : ℤ) at hid
      rw [hsmooth, ← hD_def] at hid
      have hdvdZ : ((cycleDen w : ℕ) : ℤ) ∣ (shortcutWordDrift w : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_cyc
      have hmulZ : ((cycleDen w : ℕ) : ℤ) ∣ ((2 ^ a * 3 ^ b : ℕ) : ℤ) * (asyncSelPoly U V s : ℤ) := by
        push_cast; rw [← hid]; exact dvd_sub (dvd_mul_of_dvd_right hdvdZ _) (dvd_mul_left _ _)
      have hmulN : cycleDen w ∣ (2 ^ a * 3 ^ b) * asyncSelPoly U V s := Int.natCast_dvd.mp hmulZ
      have hc2 : Nat.Coprime (cycleDen w) 2 := by
        have h2even : 2 ^ w.length % 2 = 0 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ w.length)
          rw [hk, pow_succ, Nat.mul_mod_left]
        have h3odd : 3 ^ shortcutOnes w % 2 = 1 := by
          generalize shortcutOnes w = m
          induction m with
          | zero => decide
          | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm]
        have hodd : cycleDen w % 2 = 1 := by unfold cycleDen; omega
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
          have := Nat.mod_eq_zero_of_dvd hd; omega).symm
      have hc3 : Nat.Coprime (cycleDen w) 3 := by
        have h3div : 3 ^ shortcutOnes w % 3 = 0 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hw_ones
          rw [hk, pow_succ, Nat.mul_mod_left]
        have h2nd : 2 ^ w.length % 3 ≠ 0 := by
          intro hd
          have := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hd)
          omega
        have hnd : ¬ 3 ∣ cycleDen w := by unfold cycleDen; intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd).symm
      have hcop : Nat.Coprime (cycleDen w) (2 ^ a * 3 ^ b) :=
        (hc2.pow_right a).mul_right (hc3.pow_right b)
      exact hcop.dvd_of_dvd_mul_left hmulN
    have hid_div : ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x₀ : ℤ) - (shortcutWordDrift U : ℤ) =
        (2 : ℤ) ^ a * (3 : ℤ) ^ b * ((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ) := by
      have hid := asyncBlocksWord_drift_det_identity U V s
      have hD_def : ((cycleDen w : ℕ) : ℤ) = (2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w := by
        unfold cycleDen; rw [Nat.cast_sub hlt.le]; push_cast; rfl
      change ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift w : ℤ) -
          (shortcutWordDrift U : ℤ) * ((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w) =
          listStammerDet U V * (asyncSelPoly U V s : ℤ) at hid
      rw [hsmooth, ← hD_def] at hid
      have hdrift_eq : (shortcutWordDrift w : ℤ) = (x₀ : ℤ) * (cycleDen w : ℤ) := by
        exact_mod_cast hcyc.symm
      have hsel_eq : (asyncSelPoly U V s : ℤ) =
          ((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ) * (cycleDen w : ℤ) := by
        exact_mod_cast (Nat.div_mul_cancel hsel_dvd).symm
      rw [hdrift_eq, hsel_eq] at hid
      have hmul_eq : (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x₀ : ℤ) -
            (shortcutWordDrift U : ℤ)) * (cycleDen w : ℤ) =
          ((2 : ℤ) ^ a * (3 : ℤ) ^ b * ((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ)) * (cycleDen w : ℤ) := by
        calc (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x₀ : ℤ) -
              (shortcutWordDrift U : ℤ)) * (cycleDen w : ℤ)
            = ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * ((x₀ : ℤ) * (cycleDen w : ℤ)) -
                (shortcutWordDrift U : ℤ) * (cycleDen w : ℤ) := by ring
          _ = (2 : ℤ) ^ a * (3 : ℤ) ^ b *
                (((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ) * (cycleDen w : ℤ)) := hid
          _ = ((2 : ℤ) ^ a * (3 : ℤ) ^ b * ((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ)) *
                (cycleDen w : ℤ) := by ring
      exact mul_right_cancel₀ (by exact_mod_cast hD_pos.ne') hmul_eq
    have hDU_pos : (0 : ℤ) < (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U := by
      have : (3 : ℤ) ^ shortcutOnes U < (2 : ℤ) ^ U.length := by exact_mod_cast hU_sub
      linarith
    have hx_loZ : (2 ^ 71 + 1 : ℤ) ≤ (x₀ : ℤ) := by exact_mod_cast hx_lo
    have hx_hiZ : (x₀ : ℤ) ≤ (X_cap : ℤ) := by exact_mod_cast hx_hi
    refine ⟨fun [Fact q.Prime] => cycle_implies_blockTransferMat_eq_one q hq5 w hlt hq_D hdvd_cyc,
      hprod_dvd, ?_, ?_⟩
    · rw [← hid_div]
      nlinarith
    · rw [← hid_div]
      nlinarith
  · intro hprod_big x₀ hcyc
    have hdvd_cyc : cycleDen w ∣ shortcutWordDrift w := ⟨x₀, by linarith⟩
    exact crt_multiprime_selPoly_exclusion U V a b hsmooth hdet_pos hU_sub hV_sup s hs_true hlt
      (insert q P) hP'_prime hP'_dvd hprod_big hdvd_cyc

end CollatzAnalytic.PadicTwoLogUnconditional




