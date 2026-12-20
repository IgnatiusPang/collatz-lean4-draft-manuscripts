/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.VariableRSchlickeweiAndTruncatedBallotU2Base
import CollatzAnalytic.ActualBallotTreeWeylEquidistributionCore

/-!
# Actual Ballot-Tree Subexponential Uniform Vanishing & Linear-`δ` Spectral Gap (`#603` Core)

Upgrades `#602`'s fixed-`r` (`δ = 0`) Weyl equidistribution directly on the **actual unweighted
Collatz strict-ballot tree** `C_L` to uniform-in-`r` bounds under textbook 2-variable (`N = 2`,
`S = {∞, 2, 3}`) Schlickewei (`VariableRSchlickeweiProp`):
1. `variableR_uniform_subexponential_ballot_fourier_vanishing`:
   for every `K : ℕ → ℕ` with `K L / L → 0`,
   `sup_{1 ≤ |r| < 2^{K L}} ‖ballotNu 0 0 L (r : ZMod (2^L))‖ → 0` (odd and even).
2. `variableR_wu_polynomial_bandwidth_uniform_vanishing`:
   for every `D : ℕ` and `C > 0` (including Wu's `#594` bandwidth `C₉ * (L + 1)^10`),
   `sup_{1 ≤ |r| ≤ C * (L + 1)^D} ‖ballotNu 0 0 L (r : ZMod (2^L))‖ → 0`.
3. `variableR_uniform_linear_delta_ballot_spectral_gap_odd` (`0 < δ < 1/5`) and
   `variableR_uniform_linear_delta_ballot_spectral_gap_all` (`0 < δ < 1/6`, including `δ = 0.06`):
   first uniform `L^∞` spectral gap strictly below `1` at linear `δ > 0` directly on `C_L`.
4. Principal declaration `#603`:
   `actual_ballot_tree_subexponential_uniform_vanishing_and_linear_delta_spectral_gap_core`.

Scientific scope: `Side A` conditional (`N = 2` variable-`r` Schlickewei) uniform `L^∞` advance
beyond `#602`'s `δ = 0` pointwise result. Explicitly **NOT** a crossing of `#595`'s linear
`δ = 0.06` `L^2` window-sum ceiling (`96.693%`, since `c(δ) < 1` is `O(1)` rather than
`o(2^{-δ L})`) and **NOT** a closure of the open aperiodic Collatz core (`#596` / `#599`).
-/

namespace CollatzAnalytic.SubexponentialAndLinearDeltaBallotTreeGapCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase
open CollatzAnalytic.VariableRSchlickeweiAndTruncatedBallotU2Base

/-! ## 1. Master Uniform Band Bound -/

/-- **Master Uniform Odd-Frequency Bound on `[2K, t_stop]`:**
Single-exponent bound valid simultaneously for every odd `r < 2^K`. -/
theorem variableR_uniform_ballot_odd_bound_on_band
    (hVar : VariableRSchlickeweiProp) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) :
    ∃ C_line : ℕ,
      ∀ (K L L_eff t_stop r : ℕ),
        Odd r → r < 2 ^ K →
        L_eff ≤ L → t_stop + K + C_line ≤ L_eff → 2 * K + 20 ≤ t_stop →
        let d_max := Nat.floor ((K : ℝ) / 2 + (3 / 2 : ℝ) * ε * (L_eff : ℝ))
        ballotAdaptU2Stop L L_eff t_stop 0 0 r ≤
          lamBal ^ ((((t_stop - (2 * K + 4) : ℕ) : ℝ) / 4 - 4 - (d_max : ℝ)) /
            ((d_max + 1 : ℕ) : ℝ)) := by
  obtain ⟨C_line, hcap⟩ := variableR_schlickewei_caps_qAh7Stop hVar hε hε_lt
  refine ⟨C_line, ?_⟩
  intro K L L_eff t_stop r hr_odd hr_lt hLe hband h2K
  dsimp only
  set T_lo : ℕ := 2 * K
  set d_max : ℕ := Nat.floor ((K : ℝ) / 2 + (3 / 2 : ℝ) * ε * (L_eff : ℝ))
  set γ : ℝ := lamBal ^ ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ))
  set M : ℝ := lamBal ^ ((((t_stop - (T_lo + 4) : ℕ) : ℝ) / 4 - 4 - (d_max : ℝ)) /
    ((d_max + 1 : ℕ) : ℝ))
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos lamBal_pos _
  have hγ_le1 : γ ≤ 1 := Real.rpow_le_one lamBal_pos.le lamBal_lt_one.le (by positivity)
  have hM_eq : M = γ ^ (((t_stop - (T_lo + 4) : ℕ) : ℝ) / 4 - 4 - (d_max : ℝ)) := by
    dsimp only [M, γ]; rw [← Real.rpow_mul lamBal_pos.le]; congr 1; ring
  have hdep : ∀ t m : ℕ, T_lo ≤ t → t ≤ T_lo + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      ballotAdaptU2Stop L L_eff t_stop t m r ≤ M := by
    intro t m ht ht_hi hle hmt
    have hdec := ballotAdaptU2Stop_bounded_streak_decay L L_eff t_stop r d_max (by omega) hLe
      t m hle hmt (fun t' m' ht' hm' hmt' =>
        Nat.le_floor (hcap K L_eff t_stop t' m' r hr_odd hr_lt hband (by omega) hm' hmt'))
    rw [hM_eq]
    refine hdec.trans (Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_le1 ?_)
    have hq_le : (qAh7Stop L_eff t_stop r t m : ℝ) ≤ (d_max : ℝ) := by
      exact_mod_cast Nat.le_floor (hcap K L_eff t_stop t m r hr_odd hr_lt hband (by omega) hle hmt)
    have hsub_le : ((t_stop - (T_lo + 4) : ℕ) : ℝ) ≤ ((t_stop - t : ℕ) : ℝ) := by
      exact_mod_cast (by omega : t_stop - (T_lo + 4) ≤ t_stop - t)
    linarith
  exact ballotAdaptU2Stop_le_of_depth_bound L L_eff t_stop r T_lo M (by omega) hLe (by omega) hdep
    T_lo 0 0 le_rfl (by omega) (by norm_num) le_rfl

/-! ## 2. Subexponential `2^{o(L)}` & Wu-Polynomial Bandwidth Uniform Vanishing -/

/-- **Theorem 1 (`variableR_uniform_subexponential_ballot_fourier_vanishing`):**
For every sublinear bandwidth `K(L) / L → 0`,
`sup_{1 ≤ |r| < 2^{K(L)}} ‖ballotNu 0 0 L r‖ → 0` uniformly over all odd and even integers `r`. -/
theorem variableR_uniform_subexponential_ballot_fourier_vanishing
    (hVar : VariableRSchlickeweiProp)
    (K : ℕ → ℕ)
    (hK : Filter.Tendsto (fun L : ℕ => (K L : ℝ) / (L : ℝ)) Filter.atTop (nhds 0)) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ r : ℤ, 1 ≤ r.natAbs → r.natAbs < 2 ^ (K L) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ < η := by
  intro η hη
  set c_lam : ℝ := -Real.log lamBal
  have hclam_pos : 0 < c_lam := by linarith [Real.log_neg lamBal_pos lamBal_lt_one]
  set T_need : ℝ := max 1 (Real.log (2 / η) / c_lam)
  have hTneed_pos : 0 < T_need := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set ε : ℝ := min (1 / 4 : ℝ) (1 / (32 * T_need))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 2 := by linarith [min_le_left (1 / 4 : ℝ) (1 / (32 * T_need))]
  obtain ⟨C_line, hband_bd⟩ := variableR_uniform_ballot_odd_bound_on_band hVar hε_pos hε_lt
  have hK_ev : ∃ L₁ : ℕ, ∀ L ≥ L₁, (K L : ℝ) / (L : ℝ) ≤ ε := by
    rw [Metric.tendsto_atTop] at hK
    obtain ⟨L₁, hL₁⟩ := hK ε hε_pos
    refine ⟨L₁, fun L hL => ?_⟩
    have := hL₁ L hL
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this.le
  obtain ⟨L₁, hL₁⟩ := hK_ev
  set L₀ : ℕ := max L₁ (max 64 (Nat.ceil ((C_line + 32 : ℝ) / ε)))
  refine ⟨L₀, fun L hL r hr1 hr_lt => ?_⟩
  have hL_ge_big : 64 ≤ L := le_trans (le_trans (le_max_left 64 _) (le_max_right L₁ _)) hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hKL_le : (K L : ℝ) ≤ ε * (L : ℝ) :=
    (div_le_iff₀ hL_pos).mp (hL₁ L (le_trans (le_max_left _ _) hL))
  have hC_le : (C_line + 32 : ℝ) ≤ ε * (L : ℝ) := by
    have h1 : Nat.ceil ((C_line + 32 : ℝ) / ε) ≤ L :=
      le_trans (le_trans (le_max_right 64 _) (le_max_right L₁ _)) hL
    have h2 : (C_line + 32 : ℝ) / ε ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    exact ((div_le_iff₀ hε_pos).mp h2).trans_eq (mul_comm _ _)
  have hε_small : ε ≤ 1 / 32 := by
    have hT1 : (1 : ℝ) ≤ T_need := le_max_left _ _
    have hε_t : ε ≤ 1 / (32 * T_need) := min_le_right _ _
    exact hε_t.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hKL_nat : 4 * K L + C_line + 32 ≤ L := by
    have : (4 * K L + C_line + 32 : ℝ) ≤ (L : ℝ) := by nlinarith
    exact_mod_cast this
  obtain ⟨v, r_odd, hr_odd, hfac⟩ := nat_factor_two_pow_odd (by omega : r.natAbs ≠ 0)
  have hv_lt : v < K L := by
    have hr_o1 : 1 ≤ r_odd := by rcases hr_odd with ⟨k, rfl⟩; omega
    have h2v_lt : 2 ^ v < 2 ^ K L := by
      have : 2 ^ v ≤ r.natAbs := by rw [hfac]; exact Nat.le_mul_of_pos_right _ hr_o1
      omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2v_lt
  have hro_lt : r_odd < 2 ^ K L := by
    have h2v1 : 1 ≤ 2 ^ v := Nat.one_le_pow _ _ (by decide)
    have : r_odd ≤ r.natAbs := by rw [hfac]; exact Nat.le_mul_of_pos_left _ h2v1
    omega
  set L_eff : ℕ := L - v
  set t_stop : ℕ := L_eff - K L - C_line
  have hLe_eq : L = L_eff + v := by omega
  have hnu_le := norm_ballotNu_le_adapt_stop_of_int L L_eff t_stop r hr1 v r_odd hfac hLe_eq
  have hbd := hband_bd (K L) L L_eff t_stop r_odd hr_odd hro_lt (by omega) (by omega) (by omega)
  dsimp only at hbd
  set d_max : ℕ := Nat.floor ((K L : ℝ) / 2 + (3 / 2 : ℝ) * ε * (L_eff : ℝ))
  have hLeff_le_L : (L_eff : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L_eff ≤ L)
  have hd_ub : ((d_max + 1 : ℕ) : ℝ) ≤ 3 * ε * (L : ℝ) := by
    have hfl : (d_max : ℝ) ≤ (K L : ℝ) / 2 + (3 / 2 : ℝ) * ε * (L_eff : ℝ) :=
      Nat.floor_le (by positivity)
    push_cast; nlinarith
  have hnum_lb : (L : ℝ) / 8 ≤ ((t_stop - (2 * K L + 4) : ℕ) : ℝ) / 4 - 4 - (d_max : ℝ) := by
    have hts : (t_stop - (2 * K L + 4) : ℕ) = L - v - 3 * K L - C_line - 4 := by omega
    have hsub_r : ((L - v - 3 * K L - C_line - 4 : ℕ) : ℝ) =
        (L : ℝ) - (v : ℝ) - 3 * (K L : ℝ) - (C_line : ℝ) - 4 := by
      have : v + 3 * K L + C_line + 4 ≤ L := by omega
      push_cast [Nat.cast_sub (by omega : v ≤ L), Nat.cast_sub (by omega : 3 * K L ≤ L - v),
        Nat.cast_sub (by omega : C_line ≤ L - v - 3 * K L),
        Nat.cast_sub (by omega : 4 ≤ L - v - 3 * K L - C_line)]; ring
    have hv_le : (v : ℝ) ≤ (K L : ℝ) := by exact_mod_cast hv_lt.le
    have hfl : (d_max : ℝ) ≤ (K L : ℝ) / 2 + (3 / 2 : ℝ) * ε * (L : ℝ) :=
      (Nat.floor_le (by positivity)).trans (by nlinarith)
    rw [hts, hsub_r]; nlinarith
  have hexp_ge : T_need ≤
      (((t_stop - (2 * K L + 4) : ℕ) : ℝ) / 4 - 4 - (d_max : ℝ)) / ((d_max + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((d_max + 1 : ℕ) : ℝ))]
    have hε_t : ε ≤ 1 / (32 * T_need) := min_le_right _ _
    have hTε : T_need * ε ≤ 1 / 32 := by
      have := mul_le_mul_of_nonneg_left hε_t hTneed_pos.le
      have hsimp : T_need * (1 / (32 * T_need)) = 1 / 32 := by field_simp [ne_of_gt hTneed_pos]
      linarith
    have h1 : T_need * ((d_max + 1 : ℕ) : ℝ) ≤ T_need * (3 * ε * (L : ℝ)) :=
      mul_le_mul_of_nonneg_left hd_ub hTneed_pos.le
    nlinarith
  refine (hnu_le.trans hbd).trans_lt ?_
  set M_val : ℝ := lamBal ^ ((((t_stop - (2 * K L + 4) : ℕ) : ℝ) / 4 - 4 - (d_max : ℝ)) /
    ((d_max + 1 : ℕ) : ℝ))
  have hM_pos : 0 < M_val := Real.rpow_pos_of_pos lamBal_pos _
  have hlog_M : Real.log M_val ≤ -Real.log (2 / η) := by
    dsimp only [M_val]; rw [Real.log_rpow lamBal_pos]
    have hT_ge : Real.log (2 / η) / c_lam ≤ T_need := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right (hT_ge.trans hexp_ge) hclam_pos.le
    rw [div_mul_cancel₀ _ (ne_of_gt hclam_pos)] at hmul
    dsimp only [c_lam] at hmul; linarith
  have hinv : Real.log η = -Real.log (1 / η) := by rw [one_div, Real.log_inv, neg_neg]
  have hlt12 : Real.log (1 / η) < Real.log (2 / η) :=
    Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by norm_num) hη)
  exact (Real.log_lt_log_iff hM_pos hη).mp (by linarith)

/-- **Theorem 2 (`variableR_wu_polynomial_bandwidth_uniform_vanishing`):**
Direct `#594` Wu-horizon specialisation: for every degree `D : ℕ` and `C > 0` (including
`C₉ * (L + 1)^10`), `sup_{1 ≤ |r| ≤ C * (L + 1)^D} ‖ballotNu 0 0 L r‖ → 0`. -/
theorem variableR_wu_polynomial_bandwidth_uniform_vanishing
    (hVar : VariableRSchlickeweiProp) (D : ℕ) {C : ℝ} (hC : 0 < C) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ r : ℤ, 1 ≤ r.natAbs → (r.natAbs : ℝ) ≤ C * ((L + 1 : ℕ) : ℝ) ^ D →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ < η := by
  let K : ℕ → ℕ := fun L =>
    Nat.ceil (Real.log (C * ((L + 1 : ℕ) : ℝ) ^ D + 2) / Real.log 2) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_lim : Filter.Tendsto (fun L : ℕ => (K L : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) := by
    set α : ℝ := 1 / (2 * ((D + 1 : ℕ) : ℝ))
    have hα_pos : 0 < α := by positivity
    set A_c : ℝ := (2 * ((D + 1 : ℕ) : ℝ) / Real.log 2) * (C + 2) ^ α
    have hAc_nn : 0 ≤ A_c := by positivity
    have hmaj : ∀ L : ℕ, 1 ≤ L →
        (K L : ℝ) / (L : ℝ) ≤ (2 * A_c) / Real.sqrt (L : ℝ) + 2 / (L : ℝ) := by
      intro L hL
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      set X : ℝ := C * ((L + 1 : ℕ) : ℝ) ^ D + 2
      have hX_pos : 0 < X := by positivity
      have hlog_bd : Real.log X ≤ (2 * ((D + 1 : ℕ) : ℝ)) * X ^ α := by
        have h1 : Real.log (X ^ α) ≤ X ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos α)
        rw [Real.log_rpow hX_pos] at h1
        have hinv_a : (1 / α) = 2 * ((D + 1 : ℕ) : ℝ) := by dsimp only [α]; field_simp
        have h2 := mul_le_mul_of_nonneg_left (show α * Real.log X ≤ X ^ α by linarith) (by positivity : 0 ≤ 1 / α)
        have hsimp : (1 / α) * (α * Real.log X) = Real.log X := by field_simp [ne_of_gt hα_pos]
        rw [hsimp, hinv_a] at h2; exact h2
      have hX_le : X ≤ (C + 2) * ((L + 1 : ℕ) : ℝ) ^ D := by
        have h1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L + 1))
        dsimp only [X]; nlinarith
      have hXα_le : X ^ α ≤ (C + 2) ^ α * Real.sqrt (L + 1 : ℝ) := by
        calc X ^ α ≤ ((C + 2) * ((L + 1 : ℕ) : ℝ) ^ D) ^ α :=
              Real.rpow_le_rpow hX_pos.le hX_le hα_pos.le
          _ = (C + 2) ^ α * (((L + 1 : ℕ) : ℝ) ^ D) ^ α :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (C + 2) ^ α * ((L + 1 : ℕ) : ℝ) ^ ((D : ℝ) * α) := by
              rw [← Real.rpow_natCast ((L + 1 : ℕ) : ℝ) D, ← Real.rpow_mul (by positivity)]
          _ ≤ (C + 2) ^ α * ((L + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ L + 1)) ?_
              dsimp only [α]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              push_cast; linarith
          _ = (C + 2) ^ α * Real.sqrt (L + 1 : ℝ) := by
              rw [Real.sqrt_eq_rpow]; push_cast; rfl
      have hsqrt_le : Real.sqrt (L + 1 : ℝ) ≤ 2 * Real.sqrt (L : ℝ) := by
        calc Real.sqrt (L + 1 : ℝ) ≤ Real.sqrt (4 * (L : ℝ)) :=
              Real.sqrt_le_sqrt (by exact_mod_cast (by omega : L + 1 ≤ 4 * L))
          _ = 2 * Real.sqrt (L : ℝ) := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hceil_le : (K L : ℝ) ≤ Real.log X / Real.log 2 + 2 := by
        dsimp only [K]
        have hXeq : C * ((L : ℝ) + 1) ^ D + 2 = X := by dsimp only [X]; push_cast; rfl
        have hnn : 0 ≤ Real.log X / Real.log 2 :=
          div_nonneg (Real.log_nonneg (by dsimp only [X]; linarith [show 0 ≤ C * ((L + 1 : ℕ) : ℝ) ^ D by positivity]))
            hlog2_pos.le
        push_cast; rw [hXeq]; linarith [Nat.ceil_lt_add_one hnn]
      have hlog_div : Real.log X / Real.log 2 ≤ 2 * A_c * Real.sqrt (L : ℝ) := by
        have h1 : Real.log X / Real.log 2 ≤ A_c * Real.sqrt (L + 1 : ℝ) := by
          dsimp only [A_c]
          calc Real.log X / Real.log 2
              ≤ (2 * ((D + 1 : ℕ) : ℝ) * X ^ α) / Real.log 2 :=
                div_le_div_of_nonneg_right hlog_bd hlog2_pos.le
            _ ≤ (2 * ((D + 1 : ℕ) : ℝ) * ((C + 2) ^ α * Real.sqrt (L + 1 : ℝ))) / Real.log 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hXα_le (by positivity)) hlog2_pos.le
            _ = (2 * ((D + 1 : ℕ) : ℝ) / Real.log 2) * (C + 2) ^ α * Real.sqrt (L + 1 : ℝ) := by ring
        nlinarith [hAc_nn, Real.sqrt_nonneg (L : ℝ)]
      have hsq_eq : Real.sqrt (L : ℝ) / (L : ℝ) = 1 / Real.sqrt (L : ℝ) := by
        have hs : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
        rw [div_eq_div_iff hL_pos.ne' hs.ne', one_mul, Real.mul_self_sqrt hL_pos.le]
      have hK_div := div_le_div_of_nonneg_right
        (show (K L : ℝ) ≤ 2 * A_c * Real.sqrt (L : ℝ) + 2 by linarith) hL_pos.le
      rw [add_div] at hK_div
      calc (K L : ℝ) / (L : ℝ)
          ≤ 2 * A_c * Real.sqrt (L : ℝ) / (L : ℝ) + 2 / (L : ℝ) := hK_div
        _ = 2 * A_c * (Real.sqrt (L : ℝ) / (L : ℝ)) + 2 / (L : ℝ) := by ring
        _ = (2 * A_c) / Real.sqrt (L : ℝ) + 2 / (L : ℝ) := by rw [hsq_eq]; ring
    have hsqrt_lim : Filter.Tendsto (fun L : ℕ => (2 * A_c) / Real.sqrt (L : ℝ) + 2 / (L : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun L : ℕ => (2 * A_c) / Real.sqrt (L : ℝ)) Filter.atTop (nhds 0) := by
        have hst : Filter.Tendsto (fun L : ℕ => Real.sqrt (L : ℝ)) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (b ^ 2) + 1, fun L hL => by
            have hb_le : b ^ 2 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (b ^ 2) ≤ L))
            have : |b| ≤ Real.sqrt (L : ℝ) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb_le
            exact (le_abs_self b).trans this⟩
        exact tendsto_const_nhds.div_atTop hst
      have h2 : Filter.Tendsto (fun L : ℕ => (2 : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h1.add h2
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity)
      (Filter.eventually_atTop.mpr ⟨1, hmaj⟩) hsqrt_lim
  intro η hη
  obtain ⟨L₀, hL₀⟩ := variableR_uniform_subexponential_ballot_fourier_vanishing hVar K hK_lim η hη
  refine ⟨L₀, fun L hL r hr1 hr_bd => hL₀ L hL r hr1 ?_⟩
  have hlt : (r.natAbs : ℝ) < (2 : ℝ) ^ (K L) := by
    have hlog_le : Real.log (C * ((L + 1 : ℕ) : ℝ) ^ D + 2) / Real.log 2 ≤ (K L : ℝ) := by
      dsimp only [K]
      have hceil := Nat.le_ceil (Real.log (C * ((L + 1 : ℕ) : ℝ) ^ D + 2) / Real.log 2)
      push_cast at hceil ⊢; linarith
    have h2 : C * ((L + 1 : ℕ) : ℝ) ^ D + 2 ≤ (2 : ℝ) ^ (K L) := by
      have hmul := (div_le_iff₀ hlog2_pos).mp hlog_le
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log (by positivity),
        show (K L : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (K L)) by rw [Real.log_pow],
        Real.exp_log (by positivity)] at hexp
      exact hexp
    linarith
  exact_mod_cast hlt

/-! ## 3. First Linear-`δ` Uniform `L^∞` Spectral Gap `< 1` Directly on Actual `C_L` -/

private lemma linear_delta_spectral_gap_core
    (hVar : VariableRSchlickeweiProp) {δ c_mult : ℝ}
    (hδ_pos : 0 < δ) (hcm : c_mult = 1 ∨ c_mult = 2) (hgap : (c_mult + 4) * δ < 1) :
    ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ c < 1 ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ, 1 ≤ r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
        (c_mult = 1 → Odd r.natAbs) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤ c := by
  have hmargin : 0 < 1 - (c_mult + 4) * δ := by linarith
  set ε : ℝ := min (1 / 4 : ℝ) ((1 - (c_mult + 4) * δ) / 24)
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 2 := by linarith [min_le_left (1 / 4 : ℝ) ((1 - (c_mult + 4) * δ) / 24)]
  have hε_ub : 6 * ε ≤ (1 - (c_mult + 4) * δ) / 4 := by
    have : ε ≤ (1 - (c_mult + 4) * δ) / 24 := min_le_right _ _
    linarith
  obtain ⟨C_line, hband_bd⟩ := variableR_uniform_ballot_odd_bound_on_band hVar hε_pos hε_lt
  set num_rate : ℝ := (1 - (c_mult + 4) * δ) / 8
  set den_rate : ℝ := δ / 2 + 2 * ε
  have hnum_pos : 0 < num_rate := by positivity
  have hden_pos : 0 < den_rate := by positivity
  set α_exp : ℝ := num_rate / den_rate
  have hα_pos : 0 < α_exp := div_pos hnum_pos hden_pos
  set c_val : ℝ := lamBal ^ α_exp
  have hc_pos : 0 < c_val := Real.rpow_pos_of_pos lamBal_pos _
  have hc_lt1 : c_val < 1 := Real.rpow_lt_one lamBal_pos.le lamBal_lt_one hα_pos
  set L₀ : ℕ := max 64 (Nat.ceil (max ((C_line + 32 : ℝ) / num_rate) (2 / ε)))
  refine ⟨c_val, L₀, hc_pos, hc_lt1, ?_⟩
  intro L hL r hr1 hr_lt hodd_req
  set K : ℕ := Nat.floor (δ * (L : ℝ))
  have hK_le : (K : ℝ) ≤ δ * (L : ℝ) := Nat.floor_le (by positivity)
  have hceil_ge : max ((C_line + 32 : ℝ) / num_rate) (2 / ε) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hL)
  have hC_num : (C_line + 32 : ℝ) ≤ num_rate * (L : ℝ) :=
    ((div_le_iff₀ hnum_pos).mp ((le_max_left _ _).trans hceil_ge)).trans_eq (mul_comm _ _)
  have h2_eps : (2 : ℝ) ≤ ε * (L : ℝ) :=
    ((div_le_iff₀ hε_pos).mp ((le_max_right _ _).trans hceil_ge)).trans_eq (mul_comm _ _)
  obtain ⟨v, r_odd, hr_odd, hfac⟩ := nat_factor_two_pow_odd (by omega : r.natAbs ≠ 0)
  have hv_le : (v : ℝ) ≤ (c_mult - 1) * δ * (L : ℝ) := by
    rcases hcm with rfl | rfl
    · have hro_eq : Odd r.natAbs := hodd_req rfl
      have hv0 : v = 0 := by
        by_contra hnz
        have h2d : 2 ∣ r.natAbs := by
          rw [hfac]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 hnz) _
        obtain ⟨k, hk⟩ := hro_eq; omega
      rw [hv0]; simp
    · have hr_o1 : 1 ≤ r_odd := by rcases hr_odd with ⟨k, rfl⟩; omega
      have h2v_lt : 2 ^ v < 2 ^ K := by
        have : 2 ^ v ≤ r.natAbs := by rw [hfac]; exact Nat.le_mul_of_pos_right _ hr_o1
        omega
      have hv_lt_K : v < K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2v_lt
      have hv_r : (v : ℝ) ≤ (K : ℝ) := by exact_mod_cast hv_lt_K.le
      nlinarith
  have hv_nat : v + 3 * K + C_line + 24 ≤ L := by
    have : (v + 3 * K + C_line + 24 : ℝ) ≤ (L : ℝ) := by
      have hnr : num_rate ≤ (1 - (c_mult + 4) * δ) / 4 := by dsimp only [num_rate]; linarith
      nlinarith
    exact_mod_cast this
  have hro_lt : r_odd < 2 ^ K := by
    have h2v1 : 1 ≤ 2 ^ v := Nat.one_le_pow _ _ (by decide)
    have : r_odd ≤ r.natAbs := by rw [hfac]; exact Nat.le_mul_of_pos_left _ h2v1
    omega
  set L_eff : ℕ := L - v
  set t_stop : ℕ := L_eff - K - C_line
  have hnu_le := norm_ballotNu_le_adapt_stop_of_int L L_eff t_stop r hr1 v r_odd hfac (by omega)
  have hbd := hband_bd K L L_eff t_stop r_odd hr_odd hro_lt (by omega) (by omega) (by omega)
  dsimp only at hbd
  set d_max : ℕ := Nat.floor ((K : ℝ) / 2 + (3 / 2 : ℝ) * ε * (L_eff : ℝ))
  have hLeff_le_L : (L_eff : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L_eff ≤ L)
  have hd_le : (d_max : ℝ) ≤ (δ / 2 + (3 / 2) * ε) * (L : ℝ) :=
    (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hd1_le : ((d_max + 1 : ℕ) : ℝ) ≤ den_rate * (L : ℝ) := by
    dsimp only [den_rate]; push_cast; nlinarith
  have hnum_lb : num_rate * (L : ℝ) ≤
      ((t_stop - (2 * K + 4) : ℕ) : ℝ) / 4 - 4 - (d_max : ℝ) := by
    have hts : (t_stop - (2 * K + 4) : ℕ) = L - v - 3 * K - C_line - 4 := by omega
    have hsub_r : ((L - v - 3 * K - C_line - 4 : ℕ) : ℝ) =
        (L : ℝ) - (v : ℝ) - 3 * (K : ℝ) - (C_line : ℝ) - 4 := by
      push_cast [Nat.cast_sub (by omega : v ≤ L), Nat.cast_sub (by omega : 3 * K ≤ L - v),
        Nat.cast_sub (by omega : C_line ≤ L - v - 3 * K),
        Nat.cast_sub (by omega : 4 ≤ L - v - 3 * K - C_line)]; ring
    rw [hts, hsub_r]
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hεL : (3 / 2 : ℝ) * ε * (L : ℝ) ≤ (1 - (c_mult + 4) * δ) / 16 * (L : ℝ) := by nlinarith
    dsimp only [num_rate] at hC_num ⊢
    linarith [hC_num, hK_le, hv_le, hd_le, hεL]
  have hexp_ge : α_exp ≤
      (((t_stop - (2 * K + 4) : ℕ) : ℝ) / 4 - 4 - (d_max : ℝ)) / ((d_max + 1 : ℕ) : ℝ) := by
    dsimp only [α_exp]
    rw [div_le_div_iff₀ hden_pos (by positivity : (0 : ℝ) < ((d_max + 1 : ℕ) : ℝ))]
    have h1 := mul_le_mul_of_nonneg_left hd1_le hnum_pos.le
    have h2 := mul_le_mul_of_nonneg_right hnum_lb hden_pos.le
    nlinarith
  exact (hnu_le.trans hbd).trans
    (Real.rpow_le_rpow_of_exponent_ge lamBal_pos lamBal_lt_one.le hexp_ge)

/-- **Theorem 3a (Uniform Linear-`δ` Odd Spectral Gap `< 1`, `0 < δ < 1/5`).** -/
theorem variableR_uniform_linear_delta_ballot_spectral_gap_odd
    (hVar : VariableRSchlickeweiProp) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 5) :
    ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ c < 1 ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ, Odd r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤ c := by
  obtain ⟨c, L₀, hc0, hc1, hbd⟩ :=
    linear_delta_spectral_gap_core hVar hδ_pos (Or.inl rfl) (by linarith)
  exact ⟨c, L₀, hc0, hc1, fun L hL r hodd hlt =>
    hbd L hL r (by rcases hodd with ⟨k, hk⟩; omega) hlt (fun _ => hodd)⟩

/-- **Theorem 3b (Uniform Linear-`δ` All-Frequency Spectral Gap `< 1`, `0 < δ < 1/6`).**
Covers `δ = 0.06` directly on the actual unweighted Collatz strict-ballot tree `C_L`. -/
theorem variableR_uniform_linear_delta_ballot_spectral_gap_all
    (hVar : VariableRSchlickeweiProp) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 6) :
    ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ c < 1 ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ, 1 ≤ r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤ c := by
  obtain ⟨c, L₀, hc0, hc1, hbd⟩ :=
    linear_delta_spectral_gap_core hVar hδ_pos (Or.inr rfl) (by linarith)
  exact ⟨c, L₀, hc0, hc1, fun L hL r hr1 hlt =>
    hbd L hL r hr1 hlt (by norm_num)⟩

/-! ## 4. Principal Declaration (`#603`) -/

/-- **Principal Declaration (`#603`):**
Bundles the `0`-axiom truncated adaptive ballot-tree supermartingale theorems
(`norm_ballotNu_le_ballotAdaptU2Stop`, `ballotAdaptU2Stop_bounded_streak_decay`) together with
(under 2-variable `N = 2`, `S = {∞, 2, 3}` Schlickewei `VariableRSchlickeweiProp`):
- uniform subexponential `2^{o(L)}` `L^∞` vanishing of `ballotNu 0 0 L r` on actual `C_L`,
- uniform Wu-horizon polynomial-bandwidth `C * (L + 1)^D` vanishing,
- uniform linear-`δ` odd spectral gap `< 1` for every `0 < δ < 1/5`, and
- uniform linear-`δ` all-frequency spectral gap `< 1` for every `0 < δ < 1/6` (including `δ = 0.06`). -/
theorem actual_ballot_tree_subexponential_uniform_vanishing_and_linear_delta_spectral_gap_core :
    (∀ (L L_eff t_stop v r : ℕ), L = L_eff + v → ∀ t m : ℕ, 2 ^ t ≤ 3 ^ m →
      ‖ballotNu t m (L - t) (((2 ^ v : ℕ) : ZMod (2 ^ (L - t))) *
        ((3 : ZMod (2 ^ (L - t)))⁻¹ ^ m * (r : ZMod (2 ^ (L - t)))))‖ ≤
      ballotAdaptU2Stop L L_eff t_stop t m r) ∧
    (∀ (L L_eff t_stop r d_max : ℕ), t_stop ≤ L_eff → L_eff ≤ L →
      ∀ t m : ℕ, 2 ^ t ≤ 3 ^ m → m ≤ t →
      (∀ t' m' : ℕ, t ≤ t' → 2 ^ t' ≤ 3 ^ m' → m' ≤ t' →
        qAh7Stop L_eff t_stop r t' m' ≤ d_max) →
      ballotAdaptU2Stop L L_eff t_stop t m r ≤
        (lamBal ^ ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ))) ^
          (((t_stop - t : ℕ) : ℝ) / 4 - 4 - (qAh7Stop L_eff t_stop r t m : ℝ))) ∧
    (VariableRSchlickeweiProp →
      (∀ (K : ℕ → ℕ),
        Filter.Tendsto (fun L : ℕ => (K L : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) →
        ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          ∀ r : ℤ, 1 ≤ r.natAbs → r.natAbs < 2 ^ (K L) →
            ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ < η) ∧
      (∀ (D : ℕ) (C : ℝ), 0 < C →
        ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          ∀ r : ℤ, 1 ≤ r.natAbs → (r.natAbs : ℝ) ≤ C * ((L + 1 : ℕ) : ℝ) ^ D →
            ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ < η) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 5 →
        ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ c < 1 ∧
          ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ, Odd r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
            ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤ c) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 6 →
        ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ c < 1 ∧
          ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ, 1 ≤ r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
            ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤ c)) :=
  ⟨norm_ballotNu_le_ballotAdaptU2Stop,
   ballotAdaptU2Stop_bounded_streak_decay,
   fun hVar =>
     ⟨variableR_uniform_subexponential_ballot_fourier_vanishing hVar,
      fun D _ hC => variableR_wu_polynomial_bandwidth_uniform_vanishing hVar D hC,
      fun _ hδ0 hδ5 => variableR_uniform_linear_delta_ballot_spectral_gap_odd hVar hδ0 hδ5,
      fun _ hδ0 hδ6 => variableR_uniform_linear_delta_ballot_spectral_gap_all hVar hδ0 hδ6⟩⟩

end

end CollatzAnalytic.SubexponentialAndLinearDeltaBallotTreeGapCore

/- APAF Bioinformatics | SubexponentialAndLinearDeltaBallotTreeGapCore.lean | Approved | 2026-12-20 -/
