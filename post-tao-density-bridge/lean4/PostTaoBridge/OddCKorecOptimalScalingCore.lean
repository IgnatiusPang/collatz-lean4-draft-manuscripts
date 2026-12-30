/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCKorecOptimalScalingUniversal

/-!
# Optimal Single-Shot `2`-Adic Korec Scaling Core (`PT #314` Core)

Completes `PT #314` on top of `OddCKorecOptimalScalingBase` and
`OddCKorecOptimalScalingUniversal`, with zero `PT #298` imports, zero legacy hub imports,
zero `MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `maxHeartbeats`:

1. **`three_x_c_four_fifths_optimal_scaling`**: concrete zero-transcendental rational bound
   `T_{3,c}^{k_{4/5}(x)}(x) ≤ 2 x^{4/5} + 6 c x^{1/20}` (`3^250 ≤ 2^397`,
   `C_harm = 117129936000`).
2. **`three_x_c_strictly_above_korec_barrier`**: strict single-shot Korec lower barrier
   `T_{3,c}^{k_η(x)}(x) > x^{log_4 3 + η/13} > x^{log_4 3}` (`3^13 < 2^21`, `3^52 < 2^83`).
3. **`all_odd_p_ge5_full_horizon_nodip`** and **`korec_phase_transition_and_ratio_separation`**.
4. **`pt314_multi_prime_nonvacuity_and_foil_witnesses`** and principal bundle
   **`odd_c_korec_optimal_scaling_core`**.

**Scope limit:** Bounds forward trajectories over the finite single-shot `2`-adic horizon
`k_η(x) = ⌊((1 - η) / 2) * Nat.log 2 x⌋` only. Does not rule out zero-density divergent orbits
or nontrivial cycles of `3x + 1`, and does not close the Collatz conjecture or Wall 3 Q1.
-/

namespace PostTaoBridge.OddCKorecOptimalScalingCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
open PostTaoBridge.OddCUniversalPAndLogDensityBase
open PostTaoBridge.OddCKorecOptimalScalingBase

/-! ## 1. Concrete Zero-Transcendental Rational `3x + c → x^{4/5}` Instantiation -/

private lemma three_pow_250_le_two_pow_397 : (3 : ℕ) ^ 250 ≤ 2 ^ 397 := by
  have h1 : (3 : ℕ) ^ 125 * 10 ≤ 2 ^ 198 * 11 := by norm_num
  have hsq : ((3 : ℕ) ^ 125 * 10) ^ 2 ≤ (2 ^ 198 * 11) ^ 2 := Nat.pow_le_pow_left h1 2
  have hl : ((3 : ℕ) ^ 125 * 10) ^ 2 = 3 ^ 250 * 100 := by
    rw [mul_pow, ← pow_mul, show (125 : ℕ) * 2 = 250 by decide, show (10 : ℕ) ^ 2 = 100 by decide]
  have hr : (2 ^ 198 * 11) ^ 2 ≤ 2 ^ 397 * 100 := by
    rw [mul_pow, ← pow_mul, show (198 : ℕ) * 2 = 396 by decide,
      show (397 : ℕ) = 396 + 1 by decide, pow_succ]
    calc 2 ^ 396 * 11 ^ 2 ≤ 2 ^ 396 * 200 := Nat.mul_le_mul_left _ (by decide)
      _ = 2 ^ 396 * 2 * 100 := by rw [show (200 : ℕ) = 2 * 100 by decide, mul_assoc]
  exact Nat.le_of_mul_le_mul_right (hl ▸ hsq.trans hr) (by decide)

/-- Concrete rational horizon `k_{4/5}(x) = ⌊100 * Nat.log 2 x / 201⌋`. -/
def kFourFifths (x : ℕ) : ℕ := (100 * Nat.log 2 x) / 201

/-- `N`-independent good set for `T_{3,c}^{k_{4/5}(x)}(x) ≤ 2 x^{4/5} + 6 c x^{1/20}`. -/
def S3DropFourFifthsSet (c : ℕ) : Set ℕ :=
  {x : ℕ | 16 ≤ x → x % 2 = 1 →
    ((syrOddStepP 3 c)^[kFourFifths x] x : ℝ) ≤
      2 * (x : ℝ) ^ ((4 : ℝ) / 5) + 6 * (c : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 20)}

/-- Concrete zero-transcendental rational `x^{4/5}` instantiation for `3x + c`
(`3^250 ≤ 2^397`, `C_harm = 117129936000`). -/
theorem three_x_c_four_fifths_optimal_scaling {c : ℕ} (hc_odd : c % 2 = 1) (_hc_pos : 1 ≤ c) :
    (∀ M : ℕ, dyadicShellDensity (S3DropFourFifthsSet c)ᶜ M ≤
      (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (1 / 121000))) ∧
    (∑' x : ℕ, if x ∈ (S3DropFourFifthsSet c)ᶜ then (x : ℝ)⁻¹ else 0) ≤ 117129936000 ∧
    (∀ N : ℕ, 2 ≤ N → logDensityAt (S3DropFourFifthsSet c)ᶜ N ≤
      117129936000 / Real.log ((N + 1 : ℕ) : ℝ)) ∧
    (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
      Tendsto (fun N : ℕ => dirichletDensityAt (S3DropFourFifthsSet c) σ N) atTop (nhds 1)) := by
  have h3_250 : (3 : ℝ) ^ 250 ≤ (2 : ℝ) ^ 397 := by exact_mod_cast three_pow_250_le_two_pow_397
  have h3_div : (3 : ℝ) / (2 : ℝ) ^ ((199 : ℝ) / 100) ≤ (2 : ℝ) ^ (-(201 : ℝ) / 500) := by
    have h1 := Real.rpow_le_rpow (by positivity) h3_250 (by norm_num : (0 : ℝ) ≤ 1 / 250)
    rw [← Real.rpow_natCast (3 : ℝ) 250, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) 397, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    calc (3 : ℝ) / (2 : ℝ) ^ ((199 : ℝ) / 100)
        ≤ (2 : ℝ) ^ ((397 : ℝ) / 250) / (2 : ℝ) ^ ((199 : ℝ) / 100) := by gcongr
      _ = (2 : ℝ) ^ (-(201 : ℝ) / 500) := by rw [← Real.rpow_sub (by norm_num)]; norm_num
  have hshell : ∀ M : ℕ, dyadicShellDensity (S3DropFourFifthsSet c)ᶜ M ≤
      (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (1 / 121000)) := by
    intro M
    by_cases hM4 : M < 4
    · have hemp : dyadicShell (S3DropFourFifthsSet c)ᶜ M = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        obtain ⟨⟨_, hxhi⟩, hxS⟩ := by simpa [dyadicShell] using hx
        have hlt : x < 16 := lt_of_lt_of_le hxhi
          (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : M + 1 ≤ 4))
        simp only [S3DropFourFifthsSet, Set.mem_ofPred_eq, not_forall] at hxS
        obtain ⟨h16, _⟩ := hxS; omega
      simp only [dyadicShellDensity, hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
    · by_cases hM101 : M < 101
      · have hle1 : dyadicShellDensity (S3DropFourFifthsSet c)ᶜ M ≤ 1 := by
          unfold dyadicShellDensity dyadicShell
          rw [div_le_one (by positivity)]
          exact_mod_cast le_trans
            (Finset.card_le_card (fun x hx => ((by simpa using hx : (2 ^ M ≤ x ∧ x < 2 ^ (M + 1)) ∧ _).1 |> Finset.mem_Ico.mpr)))
            (by rw [Nat.card_Ico, pow_succ']; omega)
        have h2lb : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-(M : ℝ) * (1 / 121000)) := by
          rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
          have : (M : ℝ) ≤ 101 := by exact_mod_cast hM101.le
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have hmul : (8 + 2 * (M : ℝ)) * ((1 : ℝ) / 2) ≤
            (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (1 / 121000)) :=
          mul_le_mul_of_nonneg_left h2lb (by linarith)
        linarith
      · set k := (100 * M) / 201
        set NM := 2 ^ (M + 1) - 1
        set δ : ℝ := 1 / 100
        set β : ℝ := 1 / 20
        set Slo := Nat.ceil ((2 - δ) * (k : ℝ))
        set Shi := Nat.floor ((2 + δ) * (k : ℝ))
        have hk50 : 50 ≤ k := by dsimp [k]; omega
        have hk_lb : (100 : ℝ) / 201 * (M : ℝ) - 1 < (k : ℝ) := by
          have : (100 * M : ℝ) < 201 * ((k : ℝ) + 1) := by exact_mod_cast (show 100 * M < 201 * (k + 1) by dsimp [k]; omega)
          linarith
        have hlo_hi : Slo ≤ Shi := by
          have hk_r : (50 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk50
          have hc := Nat.ceil_lt_add_one (show 0 ≤ (2 - δ) * (k : ℝ) by dsimp [δ]; linarith)
          have hf := Nat.lt_floor_add_one ((2 + δ) * (k : ℝ))
          have hlt_r : (Slo : ℝ) < (Shi : ℝ) + 1 := by
            have hgap : (2 - δ) * (k : ℝ) + 1 ≤ (2 + δ) * (k : ℝ) := by dsimp [δ]; linarith
            linarith
          have : Slo < Shi + 1 := by exact_mod_cast hlt_r
          omega
        have hhi_M : Shi ≤ M := Nat.floor_le_of_le (by
          have : (201 * k : ℝ) ≤ (100 * M : ℝ) := by exact_mod_cast (show 201 * k ≤ 100 * M by dsimp [k]; omega)
          dsimp [δ]; linarith)
        let bad := ((Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ Shi ≤ syrValSumP 3 c x k)) ∪
          ((Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP 3 c x k < Slo)) ∪
          ((Finset.Icc 1 k).biUnion fun r =>
            (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP 3 c x k < Shi ∧
              ((syrValSumP 3 c x k - syrValSumP 3 c x (k - r) : ℕ) : ℝ) <
                (2 - δ) * (r : ℝ) - β * (Real.log (NM : ℝ) / Real.log 2)))
        have hsub : dyadicShell (S3DropFourFifthsSet c)ᶜ M ⊆ bad := fun x hx => by
          obtain ⟨⟨hxlo, hxhi⟩, hxS⟩ := by simpa [dyadicShell] using hx
          have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow M 2 (by decide)) hxlo
          have hxNM : x ∈ Finset.Icc 1 NM := Finset.mem_Icc.mpr ⟨hx1, by dsimp [NM]; omega⟩
          have hkx : kFourFifths x = k := by
            have hlog : Nat.log 2 x = M := Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨hxlo, hxhi⟩
            simp [kFourFifths, hlog, k]
          simp only [S3DropFourFifthsSet, Set.mem_ofPred_eq, not_forall] at hxS
          obtain ⟨_, hxodd, hfail⟩ := hxS
          by_contra hnb
          simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
            not_or, not_and, not_exists, not_lt] at hnb
          have hlt_Shi : syrValSumP 3 c x k < Shi := by by_contra h; have := hnb.1.1 hxNM hxodd; omega
          have hge_Slo : Slo ≤ syrValSumP 3 c x k := hnb.1.2 hxNM hxodd
          have hS_lo : (199 : ℝ) / 100 * (k : ℝ) ≤ (syrValSumP 3 c x k : ℝ) := by
            have h1 : (Slo : ℝ) ≤ (syrValSumP 3 c x k : ℝ) := by exact_mod_cast hge_Slo
            have h2 := le_trans (Nat.le_ceil _) h1; dsimp [δ] at h2; linarith
          have hsuf : ∀ r ∈ Finset.Icc 1 k,
              (2 - δ) * (r : ℝ) - β * (Real.log (NM : ℝ) / Real.log 2) ≤
                ((syrValSumP 3 c x k - syrValSumP 3 c x (k - r) : ℕ) : ℝ) := fun r hr =>
            hnb.2 r hr hxNM hxodd hlt_Shi
          have haff : (2 : ℝ) ^ syrValSumP 3 c x k * ((syrOddStepP 3 c)^[k] x : ℝ) =
              (3 : ℝ) ^ k * (x : ℝ) + (syrTupleCP 3 c x k : ℝ) := by
            exact_mod_cast syr_affine_identity_general_p 3 c k x (by decide) hc_odd hxodd
          have hTk_eq : ((syrOddStepP 3 c)^[k] x : ℝ) =
              (x : ℝ) * ((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k) +
              (syrTupleCP 3 c x k : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x k := by
            field_simp [(by positivity : (2 : ℝ) ^ syrValSumP 3 c x k ≠ 0)]; linarith
          have hmt : (x : ℝ) * ((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k) ≤
              2 * (x : ℝ) ^ ((4 : ℝ) / 5) := by
            have h2lb : ((2 : ℝ) ^ ((199 : ℝ) / 100)) ^ k ≤ (2 : ℝ) ^ syrValSumP 3 c x k := by
              rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hS_lo
            have hfrac : (3 : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k ≤
                (2 : ℝ) ^ (-(201 : ℝ) / 500 * (k : ℝ)) := by
              calc _ ≤ (3 : ℝ) ^ k / ((2 : ℝ) ^ ((199 : ℝ) / 100)) ^ k := by gcongr
                _ = ((3 : ℝ) / (2 : ℝ) ^ ((199 : ℝ) / 100)) ^ k := (div_pow _ _ _).symm
                _ ≤ ((2 : ℝ) ^ (-(201 : ℝ) / 500)) ^ k := pow_le_pow_left₀ (by positivity) h3_div k
                _ = (2 : ℝ) ^ (-(201 : ℝ) / 500 * (k : ℝ)) := by
                    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
            have hlog_x : Real.log (x : ℝ) / Real.log 2 < (M : ℝ) + 1 := by
              have hlog : Nat.log 2 x = M := Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨hxlo, hxhi⟩
              simpa [hlog] using (log2_nat_bounds hx1).2
            have hexp : -(201 : ℝ) / 500 * (k : ℝ) ≤
                1 - (1 : ℝ) / 5 * (Real.log (x : ℝ) / Real.log 2) := by linarith
            have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one,
              show (2 : ℝ) ^ (-((1 : ℝ) / 5 * (Real.log (x : ℝ) / Real.log 2))) =
                (x : ℝ) ^ (-(1 : ℝ) / 5) by
                rw [show -((1 : ℝ) / 5 * (Real.log (x : ℝ) / Real.log 2)) =
                  (Real.log (x : ℝ) / Real.log 2) * (-(1 : ℝ) / 5) by ring,
                  Real.rpow_mul (by norm_num), two_rpow_log2_eq hx1]] at hr
            calc (x : ℝ) * ((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k)
                ≤ (x : ℝ) * (2 * (x : ℝ) ^ (-(1 : ℝ) / 5)) := by gcongr; exact le_trans hfrac hr
              _ = 2 * ((x : ℝ) ^ (1 : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 5)) := by rw [Real.rpow_one]; ring
              _ = 2 * (x : ℝ) ^ ((4 : ℝ) / 5) := by rw [← Real.rpow_add (by exact_mod_cast hx1)]; norm_num
          have hNM_pos : (0 : ℝ) < (NM : ℝ) := by
            have := Nat.one_le_pow M 2 (by decide)
            exact_mod_cast (show 1 ≤ 2 ^ (M + 1) - 1 by rw [pow_succ']; omega)
          have hNM_le : (NM : ℝ) ≤ 2 * (x : ℝ) := by
            exact_mod_cast le_trans (show 2 ^ (M + 1) - 1 ≤ 2 * 2 ^ M by rw [pow_succ']; omega)
              (Nat.mul_le_mul_left 2 hxlo)
          have hcarry := geom_carry_sum_le_of_suffix (p := 3) (c := c) (k := k) (x := x)
            (δ := δ) (β := β) (NM := (NM : ℝ)) (by decide) (by dsimp [β]; norm_num)
            hNM_pos hNM_le (by dsimp [β]; norm_num) hsuf
          have hq_le : (3 : ℝ) * (2 : ℝ) ^ δ / 4 ≤ 9 / 10 := p3_q_le_nine_tenths (by dsimp [δ]; norm_num)
          have hgs : ∑ r ∈ Finset.Icc 1 k, ((3 : ℝ) * (2 : ℝ) ^ δ / 4) ^ r ≤ 9 := by
            calc _ ≤ ((3 : ℝ) * (2 : ℝ) ^ δ / 4) / (1 - (3 : ℝ) * (2 : ℝ) ^ δ / 4) :=
                    geom_Icc_sum_le (by positivity) (by linarith)
              _ ≤ (9 / 10) / (1 - 9 / 10) := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              _ = 9 := by norm_num
          have hct : (syrTupleCP 3 c x k : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x k ≤
              6 * (c : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 20) := by
            calc _ ≤ (2 * (c : ℝ) / 3) * (x : ℝ) ^ ((1 : ℝ) / 20) * 9 :=
                    le_trans hcarry (by dsimp [β]; gcongr)
              _ = 6 * (c : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 20) := by ring
          exact hfail (by rw [hkx, hTk_eq]; linarith)
        have hbad := shell_bad_union_bound (p := 3) (c := c) (M := M) (δ := δ) (β := β)
          (by decide) hc_odd (by dsimp [δ]; norm_num) (by dsimp [δ]; norm_num)
          (by dsimp [β]; norm_num) (by omega) k (by omega) (le_trans hlo_hi hhi_M) hhi_M
        have hdens := dyadicShell_card_le_of_bad_count hsub hbad
        have h2_hi : (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 6)) ≤
            2 * (2 : ℝ) ^ (-(M : ℝ) * (1 / 121000)) := by
          rw [show (2 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (1 / 121000)) =
            (2 : ℝ) ^ (1 - (M : ℝ) * (1 / 121000)) by
              rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]; congr 1; ring]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [δ]; linarith)
        have h2_lo : (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 4)) ≤
            2 * (2 : ℝ) ^ (-(M : ℝ) * (1 / 121000)) :=
          le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [δ]; linarith)) h2_hi
        have hNM_ge : (2 : ℝ) ^ M ≤ (NM : ℝ) := by
          have := Nat.one_le_pow M 2 (by decide)
          exact_mod_cast (show 2 ^ M ≤ 2 ^ (M + 1) - 1 by rw [pow_succ']; omega)
        have hNM_pow : (NM : ℝ) ^ (-(δ * β / 2)) ≤ (2 : ℝ) ^ (-(M : ℝ) * (1 / 121000)) := by
          calc _ ≤ ((2 : ℝ) ^ M) ^ (-(δ * β / 2)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hNM_ge (by dsimp [δ, β]; norm_num)
            _ = (2 : ℝ) ^ (-(M : ℝ) * (1 / 4000)) := by
                  rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num)]
                  dsimp [δ, β]; congr 1; ring
            _ ≤ (2 : ℝ) ^ (-(M : ℝ) * (1 / 121000)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    (by linarith [Nat.cast_nonneg (α := ℝ) M])
        have hkM : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show k ≤ M by dsimp [k]; omega)
        have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(M : ℝ) * (1 / 121000))
        have hsum_le : 2 * ((2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 6)) +
            (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 4)) + (k : ℝ) * (NM : ℝ) ^ (-(δ * β / 2))) ≤
            (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (1 / 121000)) := by
          have hk_mul := mul_le_mul hkM hNM_pow (by positivity) (Nat.cast_nonneg M)
          linarith
        exact le_trans hdens hsum_le
  have htr := dirichlet_and_reciprocal_sum_of_dyadic_shell_decay
    (C0 := 8) (C1 := 2) (δ := 1 / 121000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hshell
  have hCh : (8 : ℝ) * (2 / (1 / 121000)) + 2 * (2 / (1 / 121000)) ^ 2 = 117129936000 := by
    norm_num
  rw [hCh] at htr
  exact ⟨hshell, by convert htr.2.1, htr.2.2.1, fun σ hσ0 hσ1 => by
    simpa [compl_compl] using htr.2.2.2 σ hσ0 hσ1⟩

/-! ## 2. Strict Single-Shot Korec Barrier, All-Odd `p ≥ 5` No-Dip & Phase Transition -/

/-- `N`-independent good set for the strict single-shot Korec barrier at `p = 3`. -/
def S3StrictAboveKorecSet (c : ℕ) (η : ℝ) : Set ℕ :=
  {x : ℕ | 2 ^ M0OfEta (η / 4) ≤ x → x % 2 = 1 →
    (x : ℝ) ^ (Real.log 3 / Real.log 4 + η / 13) <
      ((syrOddStepP 3 c)^[kEta η x] x : ℝ)}

/-- Strict single-shot Korec optimality barrier for `3x + c`:
`T_{3,c}^{k_η(x)}(x) > x^{log_4 3 + η / 13} > x^{log_4 3}` outside an `N`-independent
set with dyadic-shell decay `(8 + 2M) * 2^{-M * η² / 384}`. -/
theorem three_x_c_strictly_above_korec_barrier {c : ℕ} {η : ℝ}
    (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    (3 : ℕ) ^ 13 < 2 ^ 21 ∧
    (∀ M : ℕ, dyadicShellDensity (S3StrictAboveKorecSet c η)ᶜ M ≤
      (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 384))) ∧
    Summable (fun x : ℕ => if x ∈ (S3StrictAboveKorecSet c η)ᶜ then (x : ℝ)⁻¹ else 0) ∧
    (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
      Tendsto (fun N : ℕ => dirichletDensityAt (S3StrictAboveKorecSet c η) σ N) atTop (nhds 1)) := by
  have hshell : ∀ M : ℕ, dyadicShellDensity (S3StrictAboveKorecSet c η)ᶜ M ≤
      (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 384)) := by
    intro M
    by_cases hM : M0OfEta (η / 4) ≤ M
    · have hM0_η : M0OfEta η ≤ M :=
        le_trans (max_le_max_left 4 (Nat.ceil_mono (by rw [div_le_div_iff₀ hη0 (by linarith)]; linarith))) hM
      obtain ⟨hk1, h2k, _, _, _, hconst⟩ := kEta_shell_bounds hη0 hη1 hM0_η
      set k := Nat.floor (((1 - η) / 2) * (M : ℝ))
      set NM := 2 ^ (M + 1) - 1
      set δ : ℝ := η / 4
      set Slo := Nat.ceil ((2 - δ) * (k : ℝ))
      set Shi := Nat.floor ((2 + δ) * (k : ℝ))
      have hM4 : 4 ≤ M := le_trans (le_max_left _ _) hM
      have hlogNM : Nat.log 2 NM = M := by
        have h1 : 2 ^ M ≤ NM := by
          have := Nat.one_le_pow M 2 (by decide); dsimp [NM]; rw [pow_succ']; omega
        have h2 : NM < 2 ^ (M + 1) := by
          have := Nat.one_le_pow (M + 1) 2 (by decide); dsimp [NM]; omega
        exact Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨h1, h2⟩
      have hNM16 : 16 ≤ NM := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 5 ≤ M + 1)
        dsimp [NM]; omega
      have hhi_M : Shi ≤ M := Nat.floor_le_of_le (by
        have hk_ub : (k : ℝ) ≤ ((1 - η) / 2) * (M : ℝ) :=
          Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg M))
        dsimp [δ]; nlinarith)
      have hlo_M : Slo ≤ M := by
        have hk_ub : (k : ℝ) ≤ ((1 - η) / 2) * (M : ℝ) :=
          Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg M))
        have hc := Nat.ceil_lt_add_one (show 0 ≤ (2 - δ) * (k : ℝ) by dsimp [δ]; nlinarith)
        have hMc : 4 / (η / 4) ≤ (M : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hM)
        have hηM : 16 ≤ η * (M : ℝ) := by linarith [(div_le_iff₀ (by linarith : 0 < η / 4)).mp hMc]
        have : (Slo : ℝ) < (M : ℝ) + 1 := by dsimp [δ] at hc; nlinarith
        have : Slo < M + 1 := by exact_mod_cast this
        omega
      let bad := (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ Shi ≤ syrValSumP 3 c x k)
      have hsub : dyadicShell (S3StrictAboveKorecSet c η)ᶜ M ⊆ bad := fun x hx => by
        obtain ⟨⟨hxlo, hxhi⟩, hxS⟩ := by simpa [dyadicShell] using hx
        have hxI : x ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)) := Finset.mem_Ico.mpr ⟨hxlo, hxhi⟩
        have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow M 2 (by decide)) hxlo
        have hxNM : x ∈ Finset.Icc 1 NM := Finset.mem_Icc.mpr ⟨hx1, by dsimp [NM]; omega⟩
        simp only [S3StrictAboveKorecSet, Set.mem_ofPred_eq, not_forall, not_lt] at hxS
        obtain ⟨_, hxodd, hfail⟩ := hxS
        refine Finset.mem_filter.mpr ⟨hxNM, hxodd, ?_⟩
        by_contra hlt
        have hS_hi : (syrValSumP 3 c x k : ℝ) ≤ (2 + δ) * (k : ℝ) :=
          le_trans (by exact_mod_cast (by omega : syrValSumP 3 c x k ≤ Shi))
            (Nat.floor_le (by dsimp [δ]; positivity))
        have haff : (2 : ℝ) ^ syrValSumP 3 c x k * ((syrOddStepP 3 c)^[k] x : ℝ) =
            (3 : ℝ) ^ k * (x : ℝ) + (syrTupleCP 3 c x k : ℝ) := by
          exact_mod_cast syr_affine_identity_general_p 3 c k x (by decide) hc_odd hxodd
        have hCpos : (0 : ℝ) < (syrTupleCP 3 c x k : ℝ) := by exact_mod_cast syrTupleCP_pos hc_pos hk1
        have hlog_x : (M : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
          have hlog : Nat.log 2 x = M := Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨hxlo, hxhi⟩
          simpa [hlog] using (log2_nat_bounds hx1).1
        set lx : ℝ := Real.log (x : ℝ) / Real.log 2
        set l3 : ℝ := Real.log 3 / Real.log 2
        have hl3_4 : l3 / 2 = Real.log 3 / Real.log 4 := by simpa [l3] using log2_p_div_two_eq_log4 3
        have hk_ub : (k : ℝ) ≤ ((1 - η) / 2) * lx := by
          have hkM_le : (k : ℝ) ≤ ((1 - η) / 2) * (M : ℝ) :=
            Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg M))
          have hmul : ((1 - η) / 2) * (M : ℝ) ≤ ((1 - η) / 2) * lx :=
            mul_le_mul_of_nonneg_left hlog_x (by linarith)
          exact hkM_le.trans hmul
        have h2S : (2 : ℝ) ^ syrValSumP 3 c x k ≤ (2 : ℝ) ^ ((2 + δ) * (k : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hS_hi
        have hlb : (2 : ℝ) ^ (lx + (l3 - 2 - δ) * (k : ℝ)) < ((syrOddStepP 3 c)^[k] x : ℝ) := by
          have h3k : (3 : ℝ) ^ k = (2 : ℝ) ^ (l3 * (k : ℝ)) := by
            rw [← Real.rpow_natCast (3 : ℝ) k, Real.rpow_def_of_pos (by norm_num),
              Real.rpow_def_of_pos (by norm_num)]
            congr 1; dsimp [l3]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
          have hm : (2 : ℝ) ^ (lx + (l3 - 2 - δ) * (k : ℝ)) ≤
              (x : ℝ) * ((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k) := by
            rw [show (x : ℝ) = (2 : ℝ) ^ lx from (two_rpow_log2_eq hx1).symm, h3k]
            calc _ = (2 : ℝ) ^ lx * ((2 : ℝ) ^ (l3 * (k : ℝ)) / (2 : ℝ) ^ ((2 + δ) * (k : ℝ))) := by
                    rw [Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num)]; congr 2; ring
              _ ≤ _ := by gcongr
          have hTk_eq : ((syrOddStepP 3 c)^[k] x : ℝ) =
              (x : ℝ) * ((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSumP 3 c x k) +
              (syrTupleCP 3 c x k : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x k := by
            field_simp [(by positivity : (2 : ℝ) ^ syrValSumP 3 c x k ≠ 0)]; linarith
          linarith [show 0 < (syrTupleCP 3 c x k : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x k by positivity]
        have hexp : (Real.log 3 / Real.log 4 + η / 13) * lx ≤ lx + (l3 - 2 - δ) * (k : ℝ) := by
          have hl3_ub : Real.log 3 / Real.log 4 < 83 / 104 := p3_log2_bounds.2.2.2.2
          have hl3_lt2 : l3 < 2 := by linarith [p3_log2_bounds.2.1]
          have hlx_nn : 0 ≤ lx := div_nonneg (Real.log_nonneg (by exact_mod_cast hx1))
            (Real.log_pos (by norm_num)).le
          have h1 : (l3 - 2 - δ) * (((1 - η) / 2) * lx) ≤ (l3 - 2 - δ) * (k : ℝ) :=
            mul_le_mul_of_nonpos_left hk_ub (by dsimp [δ]; linarith)
          have h2 : lx + (l3 - 2 - δ) * (((1 - η) / 2) * lx) =
              (l3 / 2 + η * (7 / 8 - l3 / 2) + η ^ 2 / 8) * lx := by dsimp [δ]; ring
          have h3 : η / 13 ≤ η * (7 / 8 - l3 / 2) + η ^ 2 / 8 := by
            nlinarith only [hη0, hl3_4, hl3_ub, sq_nonneg η]
          have h4 := mul_le_mul_of_nonneg_right h3 hlx_nn
          rw [← hl3_4]; linarith only [h1, h2, h4]
        have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
        rw [show (2 : ℝ) ^ ((Real.log 3 / Real.log 4 + η / 13) * lx) =
            (x : ℝ) ^ (Real.log 3 / Real.log 4 + η / 13) by
            rw [mul_comm, Real.rpow_mul (by norm_num), two_rpow_log2_eq hx1]] at hr
        rw [hconst x hxI] at hfail; linarith
      have hch := (all_odd_p_two_sided_valsum_chernoff (p := 3) (c := c) (k := k) (N := NM) (δ := δ)
        (by decide) hc_odd hk1 (by dsimp [δ]; linarith) (by dsimp [δ]; linarith) hNM16
        (hlogNM.symm ▸ hlo_M) (hlogNM.symm ▸ hhi_M)).1
      have hdens := dyadicShell_card_le_of_bad_count hsub hch
      have hk_lb : (3 : ℝ) / 8 * (M : ℝ) - 1 < (k : ℝ) := by
        have := Nat.lt_floor_add_one (((1 - η) / 2) * (M : ℝ))
        dsimp [k]; nlinarith
      have h2_ub : (2 : ℝ) ^ (-(δ ^ 2 * (k : ℝ) / 6)) ≤
          2 * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 384)) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 384)) =
          (2 : ℝ) ^ (1 - (M : ℝ) * (η ^ 2 / 384)) by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]; congr 1; ring]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [δ]; nlinarith [sq_nonneg η])
      have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(M : ℝ) * (η ^ 2 / 384))
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    · have hemp : dyadicShell (S3StrictAboveKorecSet c η)ᶜ M = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        obtain ⟨⟨_, hxhi⟩, hxS⟩ := by simpa [dyadicShell] using hx
        have hlt : x < 2 ^ M0OfEta (η / 4) :=
          lt_of_lt_of_le hxhi (Nat.pow_le_pow_right (by omega) (by omega))
        simp only [S3StrictAboveKorecSet, Set.mem_ofPred_eq, not_forall] at hxS
        obtain ⟨hge, _⟩ := hxS; omega
      simp only [dyadicShellDensity, hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  have htr := dirichlet_and_reciprocal_sum_of_dyadic_shell_decay
    (C0 := 8) (C1 := 2) (δ := η ^ 2 / 384) (by norm_num) (by norm_num)
    (by positivity) (by nlinarith) hshell
  exact ⟨by decide, hshell, by convert htr.1, fun σ hσ0 hσ1 => by
    simpa [compl_compl] using htr.2.2.2 σ hσ0 hσ1⟩

/-- `N`-independent good set for all-odd `p ≥ 5` full-horizon no-dip `T_{p,c}^t(x) > (1/2) x^{1-β}`. -/
def SNoDipSet (p c : ℕ) (η β : ℝ) : Set ℕ :=
  {x : ℕ | 2 ^ M0OfEta η ≤ x → x % 2 = 1 →
    ∀ t ≤ kEta η x, (1 / 2 : ℝ) * (x : ℝ) ^ (1 - β) < ((syrOddStepP p c)^[t] x : ℝ)}

/-- All-odd `p ≥ 5` full-horizon no-dip corollary on `k_η(x)` with convergent reciprocal sum
and all-`σ ∈ [0, 1)` Dirichlet density-`1`. -/
theorem all_odd_p_ge5_full_horizon_nodip {p c : ℕ} {η β : ℝ}
    (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let δsh := min (η ^ 2 / 24) (2 * η * β / 5)
    (∀ M : ℕ, dyadicShellDensity (SNoDipSet p c η β)ᶜ M ≤
      (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * δsh)) ∧
    Summable (fun x : ℕ => if x ∈ (SNoDipSet p c η β)ᶜ then (x : ℝ)⁻¹ else 0) ∧
    (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
      Tendsto (fun N : ℕ => dirichletDensityAt (SNoDipSet p c η β) σ N) atTop (nhds 1)) := by
  intro δsh
  have hshell : ∀ M : ℕ, dyadicShellDensity (SNoDipSet p c η β)ᶜ M ≤
      (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * δsh) := by
    intro M
    by_cases hM : M0OfEta η ≤ M
    · obtain ⟨hk1, h2k, hlo_hi, hhi_M, hrate, hconst⟩ := kEta_shell_bounds hη0 hη1 hM
      set k := Nat.floor (((1 - η) / 2) * (M : ℝ))
      set NM := 2 ^ (M + 1) - 1
      set Shi := Nat.floor ((2 + η) * (k : ℝ))
      have hM4 : 4 ≤ M := le_trans (le_max_left _ _) hM
      have hNM16 : 16 ≤ NM := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 5 ≤ M + 1)
        dsimp [NM]; omega
      have hlogNM : Nat.log 2 NM = M := by
        have h1 : 2 ^ M ≤ NM := by
          have := Nat.one_le_pow M 2 (by decide); dsimp [NM]; rw [pow_succ']; omega
        have h2 : NM < 2 ^ (M + 1) := by
          have := Nat.one_le_pow (M + 1) 2 (by decide); dsimp [NM]; omega
        exact Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨h1, h2⟩
      let bad := ((Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ Shi ≤ syrValSumP p c x k)) ∪
        ((Finset.Icc 1 k).biUnion fun t =>
          (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Shi ∧
            (2 + η) * (t : ℝ) + β * (Real.log (NM : ℝ) / Real.log 2) ≤ (syrValSumP p c x t : ℝ)))
      have hsub : dyadicShell (SNoDipSet p c η β)ᶜ M ⊆ bad := fun x hx => by
        obtain ⟨⟨hxlo, hxhi⟩, hxS⟩ := by simpa [dyadicShell] using hx
        have hxI : x ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)) := Finset.mem_Ico.mpr ⟨hxlo, hxhi⟩
        have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow M 2 (by decide)) hxlo
        have hxNM : x ∈ Finset.Icc 1 NM := Finset.mem_Icc.mpr ⟨hx1, by dsimp [NM]; omega⟩
        simp only [SNoDipSet, Set.mem_ofPred_eq, not_forall, not_lt] at hxS
        obtain ⟨_, hxodd, t, htk, hfail⟩ := hxS
        rw [hconst x hxI] at htk
        by_contra hnb
        simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
          not_or, not_and, not_exists, not_le] at hnb
        have hlt_Shi : syrValSumP p c x k < Shi := by by_contra h; have := hnb.1 hxNM hxodd; omega
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | htpos
        · have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
          have hle : (x : ℝ) ^ (1 - β) ≤ (x : ℝ) := calc
            (x : ℝ) ^ (1 - β) ≤ (x : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by linarith)
            _ = (x : ℝ) := Real.rpow_one _
          simp only [Function.iterate_zero, id_eq] at hfail; linarith
        · have hSt_lt : (syrValSumP p c x t : ℝ) <
              (2 + η) * (t : ℝ) + β * (Real.log (NM : ℝ) / Real.log 2) :=
            hnb.2 t (Finset.mem_Icc.mpr ⟨htpos, htk⟩) hxNM hxodd hlt_Shi
          have haff : (2 : ℝ) ^ syrValSumP p c x t * ((syrOddStepP p c)^[t] x : ℝ) =
              (p : ℝ) ^ t * (x : ℝ) + (syrTupleCP p c x t : ℝ) := by
            exact_mod_cast syr_affine_identity_general_p p c t x hp_odd hc_odd hxodd
          have hp_2_gt : (2 : ℝ) ^ (2 + η) ≤ (p : ℝ) := by
            have h1 : (2 : ℝ) ^ (2 + η) ≤ (2 : ℝ) ^ ((9 : ℝ) / 4) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            have hpow : (2 : ℝ) ^ 9 ≤ (p : ℝ) ^ 4 := by
              calc (2 : ℝ) ^ 9 ≤ (5 : ℝ) ^ 4 := by norm_num
                _ ≤ (p : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp5) 4
            have h2 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_natCast (2 : ℝ) 9, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_mul (by positivity)] at h2
            norm_num at h2; linarith
          have hpt_lb : (2 : ℝ) ^ ((2 + η) * (t : ℝ)) ≤ (p : ℝ) ^ t := by
            have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 + η)) hp_2_gt t
            rwa [← Real.rpow_natCast ((2 : ℝ) ^ (2 + η)) t, ← Real.rpow_mul (by norm_num)] at h
          have hNM_ge1 : 1 ≤ NM := by
            have := Nat.one_le_pow M 2 (by decide); dsimp [NM]; rw [pow_succ']; omega
          have hNM_pos : (0 : ℝ) < (NM : ℝ) := by exact_mod_cast hNM_ge1
          have hNM_rpow : (2 : ℝ) ^ (β * (Real.log (NM : ℝ) / Real.log 2)) ≤ 2 * (x : ℝ) ^ β := by
            rw [mul_comm β, Real.rpow_mul (by norm_num), two_rpow_log2_eq hNM_ge1]
            have hle : (NM : ℝ) ≤ 2 * (x : ℝ) := by
              exact_mod_cast le_trans (show 2 ^ (M + 1) - 1 ≤ 2 * 2 ^ M by rw [pow_succ']; omega)
                (Nat.mul_le_mul_left 2 hxlo)
            calc (NM : ℝ) ^ β ≤ (2 * (x : ℝ)) ^ β := Real.rpow_le_rpow hNM_pos.le hle hβ0.le
              _ = (2 : ℝ) ^ β * (x : ℝ) ^ β := Real.mul_rpow (by norm_num) (Nat.cast_nonneg x)
              _ ≤ 2 * (x : ℝ) ^ β := mul_le_mul_of_nonneg_right
                  (by simpa [Real.rpow_one] using
                    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1) (by positivity)
          have h2St : (2 : ℝ) ^ syrValSumP p c x t ≤
              (2 : ℝ) ^ ((2 + η) * (t : ℝ)) * (2 * (x : ℝ) ^ β) := by
            rw [← Real.rpow_natCast (2 : ℝ)]
            exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hSt_lt.le)
              (by rw [Real.rpow_add (by norm_num)]; gcongr)
          have hxb : (x : ℝ) ^ (1 - β) * (x : ℝ) ^ β = (x : ℝ) := by
            rw [← Real.rpow_add (by exact_mod_cast hx1), sub_add_cancel, Real.rpow_one]
          have hmul : (2 : ℝ) ^ syrValSumP p c x t * ((1 / 2 : ℝ) * (x : ℝ) ^ (1 - β)) ≤
              (p : ℝ) ^ t * (x : ℝ) := by
            calc _ ≤ ((2 : ℝ) ^ ((2 + η) * (t : ℝ)) * (2 * (x : ℝ) ^ β)) *
                    ((1 / 2 : ℝ) * (x : ℝ) ^ (1 - β)) := by gcongr
              _ = (2 : ℝ) ^ ((2 + η) * (t : ℝ)) * ((x : ℝ) ^ (1 - β) * (x : ℝ) ^ β) := by ring
              _ = (2 : ℝ) ^ ((2 + η) * (t : ℝ)) * (x : ℝ) := by rw [hxb]
              _ ≤ (p : ℝ) ^ t * (x : ℝ) := by gcongr
          have hstrict := mul_le_mul_of_nonneg_left hfail (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ syrValSumP p c x t)
          have hCpos : (0 : ℝ) < (syrTupleCP p c x t : ℝ) := by exact_mod_cast syrTupleCP_pos hc_pos htpos
          linarith
      have hch := (all_odd_p_two_sided_valsum_chernoff (p := p) (c := c) (k := k) (N := NM) (δ := η)
        hp_odd hc_odd hk1 hη0 hη1 hNM16 (hlogNM.symm ▸ le_trans hlo_hi hhi_M) (hlogNM.symm ▸ hhi_M)).1
      let s1 := (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ Shi ≤ syrValSumP p c x k)
      let f2 : ℕ → Finset ℕ := fun t =>
        (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Shi ∧
          (2 + η) * (t : ℝ) + β * (Real.log (NM : ℝ) / Real.log 2) ≤ (syrValSumP p c x t : ℝ))
      have hbi : ∑ t ∈ Finset.Icc 1 k, ((f2 t).card : ℝ) ≤
          (k : ℝ) * ((NM : ℝ) * (NM : ℝ) ^ (-(2 * η * β / 5))) := by
        calc _ ≤ ∑ _t ∈ Finset.Icc 1 k, (NM : ℝ) * (NM : ℝ) ^ (-(2 * η * β / 5)) :=
                Finset.sum_le_sum fun t ht => all_odd_p_prefix_upper_tail_all_t hp_odd hc_odd
                  (Finset.mem_Icc.mp ht).2 hη0 hη1 hβ0 hNM16 (hlogNM.symm ▸ hhi_M)
          _ = (k : ℝ) * ((NM : ℝ) * (NM : ℝ) ^ (-(2 * η * β / 5))) := by
                rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
      have hbad : (bad.card : ℝ) ≤
          (NM : ℝ) * ((2 : ℝ) ^ (-(η ^ 2 * (k : ℝ) / 6)) + (k : ℝ) * (NM : ℝ) ^ (-(2 * η * β / 5))) := by
        have h1 : (bad.card : ℝ) ≤ (s1.card : ℝ) + ∑ t ∈ Finset.Icc 1 k, ((f2 t).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_union_le s1 ((Finset.Icc 1 k).biUnion f2))
            (Nat.add_le_add_left Finset.card_biUnion_le s1.card)
        linarith
      have hdens := dyadicShell_card_le_of_bad_count hsub hbad
      have h2_hi : (2 : ℝ) ^ (-(η ^ 2 * (k : ℝ) / 6)) ≤ 2 * (2 : ℝ) ^ (-(M : ℝ) * δsh) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * δsh) = (2 : ℝ) ^ (1 - (M : ℝ) * δsh) by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]; congr 1; ring]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : δsh ≤ η ^ 2 / 24 := min_le_left _ _; nlinarith [Nat.cast_nonneg (α := ℝ) M])
      have hNM_ge : (2 : ℝ) ^ M ≤ (NM : ℝ) := by
        have := Nat.one_le_pow M 2 (by decide)
        exact_mod_cast (show 2 ^ M ≤ 2 ^ (M + 1) - 1 by rw [pow_succ']; omega)
      have hNM_pow : (NM : ℝ) ^ (-(2 * η * β / 5)) ≤ (2 : ℝ) ^ (-(M : ℝ) * δsh) := by
        calc _ ≤ ((2 : ℝ) ^ M) ^ (-(2 * η * β / 5)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hNM_ge (by nlinarith)
          _ = (2 : ℝ) ^ (-(M : ℝ) * (2 * η * β / 5)) := by
                rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (-(M : ℝ) * δsh) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                  have : δsh ≤ 2 * η * β / 5 := min_le_right _ _; nlinarith [Nat.cast_nonneg (α := ℝ) M])
      have hkM : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show k ≤ M by omega)
      have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(M : ℝ) * δsh)
      exact le_trans hdens (by nlinarith)
    · have hemp : dyadicShell (SNoDipSet p c η β)ᶜ M = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        obtain ⟨⟨_, hxhi⟩, hxS⟩ := by simpa [dyadicShell] using hx
        have hlt : x < 2 ^ M0OfEta η :=
          lt_of_lt_of_le hxhi (Nat.pow_le_pow_right (by omega) (by omega))
        simp only [SNoDipSet, Set.mem_ofPred_eq, not_forall] at hxS
        obtain ⟨hge, _⟩ := hxS; omega
      simp only [dyadicShellDensity, hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  have htr := dirichlet_and_reciprocal_sum_of_dyadic_shell_decay
    (C0 := 8) (C1 := 2) (δ := δsh) (by norm_num) (by norm_num)
    (lt_min (by positivity) (by positivity))
    (le_trans (min_le_left _ _) (by nlinarith)) hshell
  exact ⟨hshell, by convert htr.1, fun σ hσ0 hσ1 => by simpa [compl_compl] using htr.2.2.2 σ hσ0 hσ1⟩

/-- Exact `p = 3` vs all-odd `p ≥ 5` phase transition, integer checks, and pointwise
ratio separation `T_{p,c}^{k_η(x)}(x) / T_{3,c}^{k_η(x)}(x) ≥ x^{log_4(p / 3) - 2ε}`
outside a convergent-reciprocal-sum exception set on the common horizon `k_η(x)`. -/
theorem korec_phase_transition_and_ratio_separation {p c : ℕ} {ε : ℝ}
    (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c) (hε : 0 < ε) :
    let η := etaOfPEps p ε
    let E_sep := {x : ℕ | X0Korec p c ε ≤ x → x % 2 = 1 →
      (x : ℝ) ^ (Real.log ((p : ℝ) / 3) / Real.log 4 - 2 * ε) ≤
        ((syrOddStepP p c)^[kEta η x] x : ℝ) / ((syrOddStepP 3 c)^[kEta η x] x : ℝ)}ᶜ
    Real.log 3 / Real.log 4 < 1 ∧ 1 < Real.log (p : ℝ) / Real.log 4 ∧
    (3 ^ 4 < 2 ^ 7 ∧ 2 ^ 4 < 3 ^ 3 ∧ 3 ^ 4 * 2 * 10 ^ 4 < 9 ^ 4 * 4 ^ 4 ∧
      5 ^ 4 > 2 ^ 9 ∧ 3 ^ 13 < 2 ^ 21 ∧ 3 ^ 250 ≤ 2 ^ 397) ∧
    Summable (fun x : ℕ => if x ∈ E_sep then (x : ℝ)⁻¹ else 0) := by
  intro η E_sep
  obtain ⟨hη0, hη1, hη_p⟩ := etaOfPEps_spec (by omega : 3 ≤ p) hε
  have hη_3 : η * (Real.log 3 / Real.log 4 + 1) ≤ ε / 2 := by
    have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hle : Real.log 3 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ p))
    have : Real.log 3 / Real.log 4 + 1 ≤ Real.log (p : ℝ) / Real.log 4 + 1 := by gcongr
    exact le_trans (mul_le_mul_of_nonneg_left this hη0.le) hη_p
  have hp_sc := all_odd_p_korec_optimal_two_sided_scaling_at_eta
    hp_odd (by omega) hc_odd hc_pos hε hη0 hη1 hη_p
  have h3_sc := all_odd_p_korec_optimal_two_sided_scaling_at_eta
    (p := 3) (by decide) (by decide) hc_odd hc_pos hε hη0 hη1 hη_3
  set X3 := max (2 ^ M0OfEta η)
    (max (Nat.ceil ((8 * (c : ℝ)) ^ (2 / ε))) (Nat.ceil ((3 : ℝ) ^ (3 / ε))))
  have hX3_le : X3 ≤ X0Korec p c ε := by
    refine max_le (le_max_left _ _) (max_le (le_trans (le_max_left _ _) (le_max_right _ _)) ?_)
    exact le_trans (Nat.ceil_mono (Real.rpow_le_rpow (by norm_num)
      (by exact_mod_cast (by omega : 3 ≤ p)) (by positivity)))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  set S3 := {x : ℕ | X3 ≤ x → x % 2 = 1 →
    (x : ℝ) ^ (Real.log 3 / Real.log 4 - ε) ≤ ((syrOddStepP 3 c)^[kEta η x] x : ℝ) ∧
    ((syrOddStepP 3 c)^[kEta η x] x : ℝ) ≤ (x : ℝ) ^ (Real.log 3 / Real.log 4 + ε)}
  have hsub : E_sep ⊆ (SKorecSet p c ε)ᶜ ∪ S3ᶜ := fun x hx => by
    by_contra h
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at h
    apply hx; intro hxX0 hxodd
    have hx_pos : (0 : ℝ) < (x : ℝ) := by
      have : 1 ≤ x := le_trans (Nat.one_le_pow _ 2 (by decide)) (le_trans (le_max_left _ _) hxX0)
      exact_mod_cast this
    have hp_lb := (h.1 hxX0 hxodd).1
    have h3_ub := (h.2 (le_trans hX3_le hxX0) hxodd).2
    have h3_pos : (0 : ℝ) < ((syrOddStepP 3 c)^[kEta η x] x : ℝ) := by
      have hodd := syrOddStepP_iter_odd (p := 3) (c := c) (x := x) (k := kEta η x)
        (by decide) hc_odd hxodd
      exact_mod_cast (show 0 < (syrOddStepP 3 c)^[kEta η x] x by omega)
    have hlog_sub : Real.log ((p : ℝ) / 3) / Real.log 4 - 2 * ε =
        (Real.log (p : ℝ) / Real.log 4 - ε) - (Real.log 3 / Real.log 4 + ε) := by
      rw [Real.log_div (by positivity) (by norm_num)]; ring
    rw [hlog_sub, Real.rpow_sub hx_pos]
    exact div_le_div₀ (by positivity) hp_lb h3_pos h3_ub
  have hp_sum : Summable (fun x : ℕ => if x ∈ (SKorecSet p c ε)ᶜ then (x : ℝ)⁻¹ else 0) := by
    convert hp_sc.2.1; rfl
  have h3_sum : Summable (fun x : ℕ => if x ∈ S3ᶜ then (x : ℝ)⁻¹ else 0) := by
    convert h3_sc.2.1
  have hsum : Summable (fun x : ℕ => if x ∈ E_sep then (x : ℝ)⁻¹ else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun x => by
      by_cases hx : x ∈ E_sep
      · rw [ite_eq_left hx]
        rcases hsub hx with h1 | h2
        · rw [ite_eq_left h1]; split_ifs <;> linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) x)]
        · rw [ite_eq_left h2]; split_ifs <;> linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) x)]
      · rw [ite_eq_right hx]; positivity) (hp_sum.add h3_sum)
  have hchecks : 3 ^ 4 < 2 ^ 7 ∧ 2 ^ 4 < 3 ^ 3 ∧ 3 ^ 4 * 2 * 10 ^ 4 < 9 ^ 4 * 4 ^ 4 ∧
      5 ^ 4 > 2 ^ 9 ∧ 3 ^ 13 < 2 ^ 21 ∧ 3 ^ 250 ≤ 2 ^ 397 :=
    ⟨by decide, by decide, by decide, by decide, by decide, three_pow_250_le_two_pow_397⟩
  exact ⟨by linarith [p3_log2_bounds.2.2.2.2], (p5_log2_gt_nine_fourths hp5).2, hchecks, hsum⟩

/-! ## 3. Multi-Prime Non-Vacuity / Foil Witnesses & Principal Bundle -/

/-- Exact multi-prime non-vacuity and foil witnesses (`p ∈ {3, 5, 7, 11, 13}`, `c ∈ {1, 3, 5, 7}`). -/
theorem pt314_multi_prime_nonvacuity_and_foil_witnesses :
    syrOddStepP 3 1 1 = 1 ∧ syrOddStepP 3 5 5 = 5 ∧
    syrOddStepP 5 3 1 = 1 ∧ (syrOddStepP 5 1)^[3] 13 = 13 ∧
    syrOddStepP 7 1 1 = 1 ∧ syrOddStepP 11 5 1 = 1 ∧ syrOddStepP 13 3 1 = 1 ∧
    syrOddStepP 3 (3 * 1) (3 * 1) = 3 * syrOddStepP 3 1 1 ∧
    syrOddStepP 5 (5 * 1) (5 * 3) = 5 * syrOddStepP 5 1 3 ∧
    (∃ x : ℕ, 16 ≤ x ∧ x % 2 = 1 ∧ x ∈ S3DropFourFifthsSet 1) := by
  have h31 : syrOddStepP 3 1 1 = 1 := syrOddStepP_eq_of_factor (v := 2) (by decide) (by decide)
  have h35 : syrOddStepP 3 5 5 = 5 := syrOddStepP_eq_of_factor (v := 2) (by decide) (by decide)
  have h53 : syrOddStepP 5 3 1 = 1 := syrOddStepP_eq_of_factor (v := 3) (by decide) (by decide)
  have h51a : syrOddStepP 5 1 13 = 33 := syrOddStepP_eq_of_factor (v := 1) (by decide) (by decide)
  have h51b : syrOddStepP 5 1 33 = 83 := syrOddStepP_eq_of_factor (v := 1) (by decide) (by decide)
  have h51c : syrOddStepP 5 1 83 = 13 := syrOddStepP_eq_of_factor (v := 5) (by decide) (by decide)
  have h51 : (syrOddStepP 5 1)^[3] 13 = 13 := by simp [Function.iterate_succ_apply, h51a, h51b, h51c]
  have h71 : syrOddStepP 7 1 1 = 1 := syrOddStepP_eq_of_factor (v := 3) (by decide) (by decide)
  have h11 : syrOddStepP 11 5 1 = 1 := syrOddStepP_eq_of_factor (v := 4) (by decide) (by decide)
  have h13 : syrOddStepP 13 3 1 = 1 := syrOddStepP_eq_of_factor (v := 4) (by decide) (by decide)
  have hw : (17 : ℕ) ∈ S3DropFourFifthsSet 1 := by
    intro _ _
    have hk : kFourFifths 17 = 1 := by decide
    rw [hk, Function.iterate_one]
    have hstep : syrOddStepP 3 1 17 = 13 := syrOddStepP_eq_of_factor (v := 2) (by decide) (by decide)
    rw [hstep]; push_cast
    have h45 : (16 : ℝ) ^ ((4 : ℝ) / 5) ≤ (17 : ℝ) ^ ((4 : ℝ) / 5) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h16 : (8 : ℝ) ≤ (16 : ℝ) ^ ((4 : ℝ) / 5) := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 : ℝ) ≤ 16 / 5)
      rw [show (2 : ℝ) ^ ((16 : ℝ) / 5) = (16 : ℝ) ^ ((4 : ℝ) / 5) by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num] at this
      norm_num at this; exact this
    linarith [show (0 : ℝ) ≤ (17 : ℝ) ^ ((1 : ℝ) / 20) by positivity]
  exact ⟨h31, h35, h53, h51, h71, h11, h13,
    syrOddStepP_scale_odd (by decide), syrOddStepP_scale_odd (by decide),
    ⟨17, by decide, by decide, hw⟩⟩

/-- **Principal `PT #314` bundle**: unconditional universal all-odd `p ≥ 3`, all-odd `c ≥ 1`
optimal single-shot `2`-adic Korec two-sided scaling (`log_4 p`), concrete rational `3x + c → x^{4/5}`
instantiation (`3^250 ≤ 2^397`, `C_harm = 117129936000`), strict single-shot Korec barrier
(`> x^{log_4 3 + η/13}`), phase transition & ratio separation, all-odd `p ≥ 5` full-horizon
no-dip corollary, and multi-prime non-vacuity/foil witnesses. Zero `PT #298`, zero `MeasureTheory`. -/
theorem odd_c_korec_optimal_scaling_core :
    (∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 4 →
      (2 + δ) * Real.log ((2 + δ) / 2) - (1 + δ) * Real.log (1 + δ) ≤ -(δ ^ 2) / 6) ∧
    (∀ {δ : ℝ}, 0 ≤ δ → δ < 1 →
      (2 - δ) * Real.log ((2 - δ) / 2) - (1 - δ) * Real.log (1 - δ) ≤ -(δ ^ 2) / 4) ∧
    (∀ {p c : ℕ} {ε : ℝ}, p % 2 = 1 → 3 ≤ p → c % 2 = 1 → 1 ≤ c → 0 < ε →
      let η := etaOfPEps p ε
      (∀ M : ℕ, dyadicShellDensity (SKorecSet p c ε)ᶜ M ≤
        (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24))) ∧
      Summable (fun x : ℕ => if x ∈ (SKorecSet p c ε)ᶜ then (x : ℝ)⁻¹ else 0) ∧
      (∑' x : ℕ, if x ∈ (SKorecSet p c ε)ᶜ then (x : ℝ)⁻¹ else 0) ≤ 384 / η ^ 2 + 4608 / η ^ 4 ∧
      (∀ N : ℕ, 2 ≤ N → logDensityAt (SKorecSet p c ε)ᶜ N ≤
        (384 / η ^ 2 + 4608 / η ^ 4) / Real.log ((N + 1 : ℕ) : ℝ)) ∧
      (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
        Tendsto (fun N : ℕ => dirichletDensityAt (SKorecSet p c ε) σ N) atTop (nhds 1))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → 1 ≤ c →
      (∀ M : ℕ, dyadicShellDensity (S3DropFourFifthsSet c)ᶜ M ≤
        (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (1 / 121000))) ∧
      (∑' x : ℕ, if x ∈ (S3DropFourFifthsSet c)ᶜ then (x : ℝ)⁻¹ else 0) ≤ 117129936000 ∧
      (∀ N : ℕ, 2 ≤ N → logDensityAt (S3DropFourFifthsSet c)ᶜ N ≤
        117129936000 / Real.log ((N + 1 : ℕ) : ℝ)) ∧
      (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
        Tendsto (fun N : ℕ => dirichletDensityAt (S3DropFourFifthsSet c) σ N) atTop (nhds 1))) ∧
    (∀ {c : ℕ} {η : ℝ}, c % 2 = 1 → 1 ≤ c → 0 < η → η ≤ 1 / 4 →
      (3 : ℕ) ^ 13 < 2 ^ 21 ∧
      (∀ M : ℕ, dyadicShellDensity (S3StrictAboveKorecSet c η)ᶜ M ≤
        (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 384))) ∧
      Summable (fun x : ℕ => if x ∈ (S3StrictAboveKorecSet c η)ᶜ then (x : ℝ)⁻¹ else 0) ∧
      (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
        Tendsto (fun N : ℕ => dirichletDensityAt (S3StrictAboveKorecSet c η) σ N) atTop (nhds 1))) ∧
    (∀ {p c : ℕ} {η β : ℝ}, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ c →
      0 < η → η ≤ 1 / 4 → 0 < β → β ≤ 1 →
      let δsh := min (η ^ 2 / 24) (2 * η * β / 5)
      (∀ M : ℕ, dyadicShellDensity (SNoDipSet p c η β)ᶜ M ≤
        (8 + 2 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * δsh)) ∧
      Summable (fun x : ℕ => if x ∈ (SNoDipSet p c η β)ᶜ then (x : ℝ)⁻¹ else 0) ∧
      (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
        Tendsto (fun N : ℕ => dirichletDensityAt (SNoDipSet p c η β) σ N) atTop (nhds 1))) ∧
    (∀ {p c : ℕ} {ε : ℝ}, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ c → 0 < ε →
      Real.log 3 / Real.log 4 < 1 ∧ 1 < Real.log (p : ℝ) / Real.log 4 ∧
      (3 ^ 4 < 2 ^ 7 ∧ 2 ^ 4 < 3 ^ 3 ∧ 3 ^ 4 * 2 * 10 ^ 4 < 9 ^ 4 * 4 ^ 4 ∧
        5 ^ 4 > 2 ^ 9 ∧ 3 ^ 13 < 2 ^ 21 ∧ 3 ^ 250 ≤ 2 ^ 397)) ∧
    (syrOddStepP 3 1 1 = 1 ∧ syrOddStepP 3 5 5 = 5 ∧
      syrOddStepP 5 3 1 = 1 ∧ (syrOddStepP 5 1)^[3] 13 = 13 ∧
      syrOddStepP 7 1 1 = 1 ∧ syrOddStepP 11 5 1 = 1 ∧ syrOddStepP 13 3 1 = 1 ∧
      syrOddStepP 3 (3 * 1) (3 * 1) = 3 * syrOddStepP 3 1 1 ∧
      syrOddStepP 5 (5 * 1) (5 * 3) = 5 * syrOddStepP 5 1 3 ∧
      (∃ x : ℕ, 16 ≤ x ∧ x % 2 = 1 ∧ x ∈ S3DropFourFifthsSet 1)) :=
  ⟨fun h0 h1 => kl_upper_le_neg_sq_div_six h0 h1,
   fun h0 h1 => kl_lower_le_neg_sq_div_four h0 h1,
   fun hp_odd hp3 hc_odd hc_pos hε =>
     all_odd_p_korec_optimal_two_sided_scaling hp_odd hp3 hc_odd hc_pos hε,
   fun hc_odd hc_pos => three_x_c_four_fifths_optimal_scaling hc_odd hc_pos,
   fun hc_odd hc_pos hη0 hη1 => three_x_c_strictly_above_korec_barrier hc_odd hc_pos hη0 hη1,
   fun hp_odd hp5 hc_odd hc_pos hη0 hη1 hβ0 hβ1 =>
     all_odd_p_ge5_full_horizon_nodip hp_odd hp5 hc_odd hc_pos hη0 hη1 hβ0 hβ1,
   fun hp_odd hp5 hc_odd hc_pos hε =>
     let h := korec_phase_transition_and_ratio_separation hp_odd hp5 hc_odd hc_pos hε
     ⟨h.1, h.2.1, h.2.2.1⟩,
   pt314_multi_prime_nonvacuity_and_foil_witnesses⟩

end PostTaoBridge.OddCKorecOptimalScalingCore

/- APAF Bioinformatics | OddCKorecOptimalScalingCore.lean | Approved | 2026-12-28 -/
