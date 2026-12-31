/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCTier3SharpCramerHeadlineCore
import PostTaoBridge.OddCShaikLossTransportBase

/-!
# Odd-`c` Two-Window Parametric Fixed-Barrier Stitch & Clearance Engine (`PT #338`, Pillar 2)

Standalone, `MeasureTheory`-free, `Mathlib.NumberTheory.Padics`-free, `sorryAx`-free,
`native_decide`-free module providing:
1. General parametric polynomial-loss fixed-barrier interface `FixedBarrierPolyC c C deg rate L0`
   for arbitrary polynomial degree `deg : ℕ`, adapter `fixedBarrierPolyC_of_linear`, and exact
   cumulative dyadic density transfer `e_fixed_poly_c` with factor `2 * C`.
2. Opaque-parameter small-`Y` and large-`Y` helper lemmas and parametric stitch theorems
   (`odd_c_shortcut_beyond_cramer_of_fixed_barrier_poly`,
   `collatzStep_beyond_cramer_of_fixed_barrier_poly`, and
   `nonvacuity_cramer_instantiates_beyond_cramer_stitch`), directly reusing `PT #335`
   (`odd_c_widened_top_transfer_hyp_uncond`) and `PT #337`
   (`odd_c_arbitrary_A_recursion_uncond`) with zero reproof of Tao, B-spline, or Wu machinery.
3. Wave 115 P1 super-linear Shaik decoupled rank-budget and linear total-horizon bridge:
   `superlinear_rank_budget_step` (calling `OddCShaikLossTransportBase.scaledReverseLossC_rank_step`
   with `r_budget = r_target / (1 + delta)`), `superlinear_cumulative_horizon_linear`,
   `poly_exp_tail_absorb`, and `beyond_cramer_rate_strict_transfer`.
4. Live `PT #336` `cPartialCramer` clearance engine (`pt336_beta_ladder_brackets` for
   `β ∈ {1/10, 1/20, 1/50, 1/100}` and `Wave121Target` at `β = 1/10, ε = 1/25`, plus
   `pt336_arbitrary_small_beta_clearance` for all `K ≥ 10` and `0 ≤ ε < cramerPowerSavingCeiling`).
5. Literal `collatzShortcutC` 2-step `(0, 1)` and `(1, 0)` formulas, commutator carry-step shift,
   and axiom-free witnesses for `3x + 1` and `3x + 5` (using the W121-KC-1 corrected witness
   `n10 = 1` for `3x + 5`).

## External Attribution
- rStation `collatz_55`, `collatz_67` (Fourier Wren), `collatz_93`, `collatz_102` (Lyapunov Weaver),
  `collatz_448`, `collatz_484` (Joseph Avitia), `collatz_498`, and `post/235`: prose fixed-barrier
  Subspace Theorem / effective `abc` exponents past `0.05004447` and `B = 4` obstructions.
- Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`).
- Idris Ali Shaik (`doi:10.5281/zenodo.23132901`, `SSRN 7290240`, `aiXiv:2610.02411`,
  `LossTransport.lean`).
- Lech Mazur (`aiXiv:2609.01706`), Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`,
  `24143728`, `24665380`), Jaan Allikvere (`doi:10.5281/zenodo.21499244`),
  Akram Younso (`hexagon:2612.01860v1`), and Terence Tao (`arXiv:1909.03562`).

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`unconditional_c_prime_gt_cramer_achieved = false`.
-/

namespace PostTaoBridge.OddCTwoWindowParametricStitchBase

open Filter Real
open scoped BigOperators Classical
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikLossTransportBase
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCShaikMazurTwoPieceStitchCore
open PostTaoBridge.OddCSharpCramerFixedBarrierCore
open PostTaoBridge.OddCUnconditionalOneStepRecursionCore
open PostTaoBridge.OddCTier1FixedBarrierHeadlineCore
open PostTaoBridge.OddCTier3CramerRationalBoundsBase
open PostTaoBridge.OddCTier3SharpCramerHeadlineCore
open PostTaoBridge.OddCBSplineSmoothedRecursionBase

noncomputable section

/-! ## 1. Parametric `FixedBarrierPolyC` Interface & Dyadic Density Transfer -/

/-- General parametric polynomial-loss fixed-barrier dyadic-shell bound for odd-`c` shortcut. -/
abbrev FixedBarrierPolyC (c : ℕ) (C : ℝ) (deg : ℕ) (rate : ℝ) (L0 : ℕ) : Prop :=
  ∀ L M : ℕ, L0 ≤ L → L ≤ M →
    (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
        (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
      ≤ C * 2 ^ M * ((M : ℝ) + 1) ^ deg * Real.exp (-(rate * L))

/-- Adapter converting `PT #327`/`PT #331`'s linear fixed-barrier hypothesis to `deg = 1`. -/
theorem fixedBarrierPolyC_of_linear {c : ℕ} {C rate : ℝ} {L0 : ℕ}
    (hB : FixedBarrierLinearC c C rate L0) :
    FixedBarrierPolyC c C 1 rate L0 := fun L M hL hLM => by
  simpa only [pow_one] using hB L M hL hLM

private lemma shell_exc_poly_le_c {c : ℕ} {C rate : ℝ} (hC : 0 < C) {deg L0 : ℕ}
    (hB : FixedBarrierPolyC c C deg rate L0) (N0 : ℕ) (hN0 : 1 ≤ N0)
    (hL : L0 ≤ Nat.log 2 N0) (M : ℕ) :
    (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter (ExcShortcutC c N0)).card : ℝ) ≤
      C * 2 ^ M * ((M : ℝ) + 1) ^ deg * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := by
  set L := Nat.log 2 N0
  have hpowL : 2 ^ L ≤ N0 := Nat.pow_log_le_self 2 (by omega)
  by_cases hML : L ≤ M
  · exact (Nat.cast_le.mpr <| Finset.card_le_card
      (s := (Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter (ExcShortcutC c N0))
      (t := (Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
        (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n))
      fun n hn => by
        rw [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, fun k => hpowL.trans (hn.2 k).le⟩).trans (hB L M hL hML)
  · push Not at hML
    rw [Finset.filter_eq_empty_iff.mpr fun n hn hx => by
      have h1 : 2 ^ (M + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hML
      have h0 := hx 0; simp at h0
      have h2 := (Finset.mem_Ico.mp hn).2; omega]
    simp; positivity

/-- Exact cumulative dyadic density transfer from `FixedBarrierPolyC` to `eC` with factor `2 * C`. -/
theorem e_fixed_poly_c {c : ℕ} {C rate : ℝ} (hC : 0 < C) {deg L0 : ℕ}
    (hB : FixedBarrierPolyC c C deg rate L0) (N0 : ℕ) (hN0 : 1 ≤ N0)
    (hL : L0 ≤ Nat.log 2 N0) (M : ℕ) :
    eC c N0 M ≤ 2 * C * ((M : ℝ) + 1) ^ deg * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := by
  set L := Nat.log 2 N0
  set D : ℝ := C * Real.exp (-(rate * (L : ℝ)))
  have hD0 : 0 ≤ D := by positivity
  have key : ∀ m : ℕ, (EC c N0 (2 ^ m) : ℝ) ≤ D * ((m : ℝ) + 1) ^ deg * (2 : ℝ) ^ m := fun m => by
    induction m with
    | zero =>
      rw [show EC c N0 (2 ^ 0) = 0 from Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun n hn hx => by
          have := Finset.mem_range.mp hn; have h0 := hx 0; simp at h0; omega)]
      simp; exact hD0
    | succ m ih =>
      have hsplit : EC c N0 (2 ^ (m + 1)) ≤ EC c N0 (2 ^ m) +
          ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (ExcShortcutC c N0)).card := by
        unfold EC
        rw [show Finset.range (2 ^ (m + 1)) = Finset.range (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
            Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.pow_le_pow_right (by norm_num) (by omega))],
          Finset.filter_union]
        exact Finset.card_union_le _ _
      have hs' : (EC c N0 (2 ^ (m + 1)) : ℝ) ≤ (EC c N0 (2 ^ m) : ℝ) +
          (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (ExcShortcutC c N0)).card : ℝ) := by
        exact_mod_cast hsplit
      have hsh := (shell_exc_poly_le_c hC hB N0 hN0 hL m).trans_eq
        (by dsimp only [D]; ring : _ = D * ((m : ℝ) + 1) ^ deg * (2 : ℝ) ^ m)
      have hpow_mono : ((m : ℝ) + 1) ^ deg ≤ ((m : ℝ) + 2) ^ deg :=
        pow_le_pow_left₀ (by positivity) (by linarith) deg
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast, show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by ring]
      calc (EC c N0 (2 ^ (m + 1)) : ℝ)
          ≤ D * ((m : ℝ) + 1) ^ deg * (2 : ℝ) ^ m + D * ((m : ℝ) + 1) ^ deg * (2 : ℝ) ^ m := by
            linarith [hs', ih, hsh]
        _ = D * ((m : ℝ) + 1) ^ deg * (2 * (2 : ℝ) ^ m) := by ring
        _ ≤ D * ((m : ℝ) + 2) ^ deg * (2 * (2 : ℝ) ^ m) := by gcongr
  unfold eC; rw [div_le_iff₀ (by positivity)]
  have h1 := (key M).trans_eq (by dsimp only [D]; ring : _ = C * ((M : ℝ) + 1) ^ deg *
    Real.exp (-(rate * (L : ℝ))) * (2 : ℝ) ^ M)
  have hnn : 0 ≤ C * ((M : ℝ) + 1) ^ deg * Real.exp (-(rate * (L : ℝ))) * (2 : ℝ) ^ M := by positivity
  linarith

/-! ## 2. Opaque-Parameter Helpers & Parametric Beyond-Cramér Stitch Theorems -/

private lemma log_ceil_exp_sq_le_aux {v : ℝ} (hv0 : 0 < v) :
    (Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊ : ℝ) ≤ 2 / Real.log 2 * v + 1 := by
  have hev : 0 < (Real.exp v) ^ (2 : ℝ) := Real.rpow_pos_of_pos (Real.exp_pos v) 2
  have hge1 : 1 ≤ (Real.exp v) ^ (2 : ℝ) := Real.one_le_rpow (Real.one_le_exp hv0.le) (by norm_num)
  have h1a : (2 : ℝ) ^ Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊ ≤ (⌈(Real.exp v) ^ (2 : ℝ)⌉₊ : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ceil_pos.mpr hev).ne'
  have h1 : (2 : ℝ) ^ Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊ ≤ 2 * (Real.exp v) ^ (2 : ℝ) :=
    h1a.trans (by linarith [Nat.ceil_lt_add_one hev.le])
  have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊) h1
  rw [Real.log_pow, Real.log_mul (by norm_num) hev.ne', Real.log_rpow (Real.exp_pos v), Real.log_exp] at h2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div,
    show 2 * v / Real.log 2 + 1 = (2 * v + Real.log 2) / Real.log 2 by field_simp [hl2.ne'],
    le_div_iff₀ hl2]
  linarith

private lemma pow_deg_le_const_mul_pow_d {x v K : ℝ} {deg d : ℕ}
    (hx0 : 0 ≤ x) (hv1 : 1 ≤ v) (hK0 : 0 ≤ K) (hdeg : deg ≤ d) (hx : x ≤ K * v) :
    x ^ deg ≤ K ^ deg * v ^ d := by
  have h1 : x ^ deg ≤ (K * v) ^ deg := pow_le_pow_left₀ hx0 hx deg
  have h2 : (K * v) ^ deg = K ^ deg * v ^ deg := mul_pow K v deg
  have h3 : v ^ deg ≤ v ^ d := pow_le_pow_right₀ hv1 hdeg
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (pow_nonneg hK0 deg))

/-- Opaque-parameter small-`Y` bound (`Y < (exp v)^2`) for arbitrary polynomial degree `deg`. -/
private lemma small_uniform_poly_c {c deg d L0 N0 Y : ℕ} {C rate v E1 : ℝ}
    (hc : c % 2 = 1) (hC : 0 < C) (hB : FixedBarrierPolyC c C deg rate L0)
    (hN0 : 1 ≤ N0) (hL0 : L0 ≤ Nat.log 2 N0) (hdeg : deg ≤ d)
    (hv1 : 1 ≤ v) (hY2 : 2 ≤ Y) (hYlt : (Y : ℝ) < (Real.exp v) ^ (2 : ℝ))
    (hbal1 : v ^ d * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) = E1) :
    oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ (4 * C * (2 / Real.log 2 + 2) ^ deg) * E1 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set t := Nat.log 2 Y + 1
  have hYt : Y < 2 ^ t := Nat.lt_pow_succ_log_self (by norm_num) Y
  have htY : (2 : ℝ) ^ t ≤ 2 * (Y : ℝ) := by
    exact_mod_cast (show 2 ^ t ≤ 2 * Y by
      rw [show t = Nat.log 2 Y + 1 from rfl, pow_succ]
      have := Nat.pow_log_le_self 2 (by omega : Y ≠ 0); omega)
  have htv : (t : ℝ) + 1 ≤ (2 / Real.log 2 + 2) * v := by
    have h1 : (2 : ℝ) ^ Nat.log 2 Y ≤ (Y : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : Y ≠ 0)
    have h2 : (Nat.log 2 Y : ℝ) * Real.log 2 ≤ Real.log (Y : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
    have h3 : Real.log (Y : ℝ) < 2 * v := by
      have := Real.log_lt_log hYpos hYlt
      rwa [Real.log_rpow (Real.exp_pos v), Real.log_exp] at this
    have h4 : (Nat.log 2 Y : ℝ) ≤ 2 / Real.log 2 * v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; linarith
    have htcast : (t : ℝ) = (Nat.log 2 Y : ℝ) + 1 := by dsimp only [t]; push_cast; rfl
    nlinarith [hv1]
  have hpow := pow_deg_le_const_mul_pow_d (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1) hv1
    (by positivity : (0 : ℝ) ≤ 2 / Real.log 2 + 2) hdeg htv
  have he := e_fixed_poly_c hC hB N0 hN0 hL0 t
  unfold eC at he; rw [div_le_iff₀ (by positivity)] at he
  have hcount : (oddSyracuseBadCountC c N0 Y : ℝ) ≤ (EC c N0 (2 ^ t) : ℝ) := by
    exact_mod_cast (oddSyracuseBadCountC_le_EC hc).trans (EC_mono c N0 (by omega))
  unfold oddSyracuseBadRatioC; rw [Nat.floor_natCast, div_le_iff₀ hYpos]
  calc (oddSyracuseBadCountC c N0 Y : ℝ)
      ≤ (2 * C * ((t : ℝ) + 1) ^ deg * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))) * (2 : ℝ) ^ t :=
        hcount.trans he
    _ ≤ (2 * C * ((t : ℝ) + 1) ^ deg * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))) * (2 * (Y : ℝ)) := by
        gcongr
    _ ≤ (2 * C * ((2 / Real.log 2 + 2) ^ deg * v ^ d) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))) *
          (2 * (Y : ℝ)) := by gcongr
    _ = (4 * C * (2 / Real.log 2 + 2) ^ deg) * (v ^ d * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))) *
          (Y : ℝ) := by ring
    _ = (4 * C * (2 / Real.log 2 + 2) ^ deg) * E1 * (Y : ℝ) := by rw [hbal1]

/-- Opaque-parameter large-`Y` bound (`(exp v)^2 ≤ Y`) for arbitrary polynomial degree `deg`. -/
private lemma large_uniform_poly_c {c deg d A L0 N0 Y : ℕ}
    {C rate c' X_w C_w C_mw K1 X_s C_dom v E1 : ℝ}
    (hC : 0 < C) (hCw : 0 < C_w) (hCmw : 0 < C_mw) (hK1 : 0 < K1) (hCd : 0 < C_dom)
    (hv1 : 1 ≤ v) (hdeg : deg ≤ d) (hB : FixedBarrierPolyC c C deg rate L0)
    (hN0 : 1 ≤ N0) (hL0 : L0 ≤ Nat.log 2 N0) (hc'_lt : c' < (1 / 10 : ℝ))
    (hN0v : (N0 : ℝ) ≤ Real.exp v) (hXw : X_w ≤ Real.exp v) (_hXs : X_s ≤ Real.exp v)
    (hYge : (Real.exp v) ^ (2 : ℝ) ≤ (Y : ℝ))
    (hbal1 : v ^ d * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) = E1)
    (hbal3 : v ^ (-(A : ℝ)) = E1)
    (htop : ∀ X : ℕ, X_w ≤ (X : ℝ) → ∃ ys : Finset ℝ, ys.card ≤ 6 ∧
      (∀ y ∈ ys, (X : ℝ) ^ (4 / 5 : ℝ) ≤ y ∧ y ≤ (X : ℝ)) ∧
      oddSyracuseBadRatioC c N0 (X : ℝ) ≤ 2 * (X : ℝ) ^ (-(1 / 10 : ℝ)) +
        C_w * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + C_mw * ∑ y ∈ ys, pWinC c N0 y)
    (hrec : ∀ y : ℝ, (Real.exp v) ^ α_stab ≤ y →
      ∀ B : ℝ, (∀ ℓ : ℕ, Nat.log 2 ⌊Real.exp v⌋₊ ≤ ℓ →
        ℓ ≤ Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊ + 8 → eC c N0 (ℓ + 1) ≤ B) →
      pWinC c N0 y ≤ C_dom * B + K1 * v ^ (-(A : ℝ))) :
    oddSyracuseBadRatioC c N0 (Y : ℝ) ≤
      (C_w + 6 * C_mw * (2 * C_dom * C * (2 / Real.log 2 + 11) ^ deg + K1)) * E1 +
        2 * (N0 : ℝ) ^ (-c') := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv0 : 0 < v := by linarith
  have hN0pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (by omega : 0 < N0)
  have hev1 : 1 ≤ Real.exp v := Real.one_le_exp hv0.le
  have hY_ge_ev : Real.exp v ≤ (Y : ℝ) := by
    have h1 : Real.exp v ≤ (Real.exp v) ^ (2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hev1 (by norm_num : (1 : ℝ) ≤ 2)
    exact h1.trans hYge
  obtain ⟨ys, hys_card, hys_mem, htop_Y⟩ := htop Y (hXw.trans hY_ge_ev)
  have htail_1 : (Y : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (N0 : ℝ) ^ (-c') :=
    (Real.rpow_le_rpow_of_nonpos hN0pos (hN0v.trans hY_ge_ev) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) (by linarith))
  have htail_2 : (Real.log (Y : ℝ)) ^ (-(A : ℝ)) ≤ E1 :=
    (Real.rpow_le_rpow_of_nonpos hv0
      (by rw [← Real.log_exp v]; exact Real.log_le_log (Real.exp_pos v) hY_ge_ev)
      (by linarith)).trans hbal3.le
  set Kdeg : ℝ := 2 / Real.log 2 + 11
  set Bval : ℝ := 2 * C * (Kdeg ^ deg * v ^ d) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))
  have hBval_eq : Bval = 2 * C * Kdeg ^ deg * E1 := by
    dsimp only [Bval]; rw [← hbal1]; ring
  have hpwin_each : ∀ y ∈ ys, pWinC c N0 y ≤ (2 * C_dom * C * Kdeg ^ deg + K1) * E1 := fun y hy => by
    have hy_ge : (Real.exp v) ^ α_stab ≤ y := by
      have h1 : (Real.exp v) ^ α_stab ≤ ((Real.exp v) ^ (2 : ℝ)) ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_mul (Real.exp_pos v).le]
        exact Real.rpow_le_rpow_of_exponent_le hev1 (by norm_num [α_stab])
      exact h1.trans ((Real.rpow_le_rpow (by positivity) hYge (by norm_num)).trans (hys_mem y hy).1)
    have hrb := hrec y hy_ge Bval fun ℓ _ hℓ_hi => by
      have hℓr : (ℓ : ℝ) ≤ (Nat.log 2 ⌈(Real.exp v) ^ (2 : ℝ)⌉₊ : ℝ) + 8 := by exact_mod_cast hℓ_hi
      have hℓ2 : ((ℓ + 1 : ℕ) : ℝ) + 1 ≤ Kdeg * v := by
        push_cast; dsimp only [Kdeg]; linarith [log_ceil_exp_sq_le_aux hv0, hv1]
      have hpow := pow_deg_le_const_mul_pow_d (by positivity : (0 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) + 1) hv1
        (by positivity : (0 : ℝ) ≤ Kdeg) hdeg hℓ2
      have he := e_fixed_poly_c hC hB N0 hN0 hL0 (ℓ + 1)
      have hD : 0 ≤ 2 * C * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := by positivity
      calc eC c N0 (ℓ + 1)
          ≤ 2 * C * (((ℓ + 1 : ℕ) : ℝ) + 1) ^ deg * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := he
        _ ≤ 2 * C * (Kdeg ^ deg * v ^ d) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := by gcongr
    calc pWinC c N0 y ≤ C_dom * Bval + K1 * v ^ (-(A : ℝ)) := hrb
      _ = C_dom * (2 * C * Kdeg ^ deg * E1) + K1 * E1 := by rw [hBval_eq, hbal3]
      _ = (2 * C_dom * C * Kdeg ^ deg + K1) * E1 := by ring
  have hsum_bd : ∑ y ∈ ys, pWinC c N0 y ≤ 6 * ((2 * C_dom * C * Kdeg ^ deg + K1) * E1) :=
    (Finset.sum_le_card_nsmul ys _ _ hpwin_each).trans (by
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (by exact_mod_cast hys_card) ?_
      have hE : 0 ≤ E1 := by rw [← hbal3]; exact Real.rpow_nonneg hv0.le _
      exact mul_nonneg (by positivity) hE)
  linarith [htop_Y, htail_1, mul_le_mul_of_nonneg_left htail_2 hCw.le,
    mul_le_mul_of_nonneg_left hsum_bd hCmw.le]

/-- **Parametric Beyond-Cramér Stitch Theorem (`PT #338`, odd-`c` shortcut form):**
for every odd `c ≥ 1` with `3 ∤ c`, any `C > 0`, `deg : ℕ`, `rate > 0` with
`rate / Real.log 2 < 1 / 10`, and `L0 : ℕ`, `FixedBarrierPolyC c C deg rate L0` implies the uniform
power-saving bound at exponent `rate / Real.log 2 - eps` for every `eps > 0`, directly reusing
`PT #335` (`odd_c_widened_top_transfer_hyp_uncond`) and `PT #337`
(`odd_c_arbitrary_A_recursion_uncond`). -/
theorem odd_c_shortcut_beyond_cramer_of_fixed_barrier_poly
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {C rate : ℝ} (hC : 0 < C) (deg : ℕ) (hrate_pos : 0 < rate)
    (hrate_lt : rate / Real.log 2 < (1 / 10 : ℝ)) {L0 : ℕ}
    (hB : FixedBarrierPolyC c C deg rate L0) :
    ∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-(rate / Real.log 2 - eps)) * (X : ℝ) := fun eps heps0 => by
  set r0 : ℝ := rate / Real.log 2
  by_cases hbig : r0 ≤ eps
  · refine ⟨1, one_pos, fun N0 hN0 X _ => ?_⟩
    have hcard : (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp : (Finset.Icc 1 X).card ≤ X)
    nlinarith [Real.one_le_rpow (by exact_mod_cast hN0 : (1 : ℝ) ≤ N0) (by linarith : 0 ≤ -(r0 - eps)),
      Nat.cast_nonneg (α := ℝ) X]
  · push Not at hbig
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2_lt1 : Real.log 2 < 1 := by linarith [log_two_artanh_bounds.2]
    have hr0_pos : 0 < r0 := div_pos hrate_pos hl2
    set cTarget : ℝ := r0 - eps
    set d : ℕ := max 1 deg
    have hdeg_le_d : deg ≤ d := le_max_right 1 deg
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_pos (le_max_left 1 deg))
    set A : ℕ := max 1 ⌈(d : ℝ) * r0 / eps⌉₊
    have hA1 : 1 ≤ A := le_max_left _ _
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    set w : ℝ := (A : ℝ) / ((A : ℝ) + (d : ℝ))
    have hw_pos : 0 < w := div_pos hA_pos (by linarith)
    have hw_lt1 : w < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1mw : 1 - w = (d : ℝ) / ((A : ℝ) + (d : ℝ)) := by
      dsimp only [w]; field_simp [show (A : ℝ) + (d : ℝ) ≠ 0 by linarith]; ring
    have h1mw_pos : 0 < 1 - w := by rw [h1mw]; positivity
    set c' : ℝ := w * r0
    have hc'_pos : 0 < c' := mul_pos hw_pos hr0_pos
    have hc'_lt_tenth : c' < (1 / 10 : ℝ) := (by dsimp only [c']; nlinarith : c' < r0).trans hrate_lt
    have hc'_ge : cTarget ≤ c' := by
      have hA_ge : (d : ℝ) * r0 / eps ≤ (A : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hloss : (1 - w) * r0 ≤ eps := by
        calc (1 - w) * r0 = ((d : ℝ) / ((A : ℝ) + (d : ℝ))) * r0 := by rw [h1mw]
          _ ≤ ((d : ℝ) / (A : ℝ)) * r0 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd_pos.le hA_pos (by linarith)) hr0_pos.le
          _ = (d : ℝ) * r0 / (A : ℝ) := by ring
          _ ≤ eps := by
              rw [div_le_iff₀ hA_pos]; rw [div_le_iff₀ heps0] at hA_ge; linarith
      dsimp only [cTarget, c']; linarith
    set epsV : ℝ := (1 - w) * rate / (d : ℝ)
    have hepsV_pos : 0 < epsV := div_pos (mul_pos h1mw_pos hrate_pos) hd_pos
    obtain ⟨X_w, C_w, C_mw, _hXw2, hCw_pos, hCmw_pos, htop_bd⟩ :=
      odd_c_widened_top_transfer_hyp_uncond hc_odd hc3 A hA1
    obtain ⟨K1, X_s, C_dom, hK1_pos, _hXs4, hCdom_pos, hrec_bd⟩ :=
      odd_c_arbitrary_A_recursion_uncond hc_odd hc3 A hA1
    set Mth : ℝ := max (max X_s X_w) 4
    set Lstar : ℕ := max L0 (max ⌈4 / epsV ^ 2⌉₊ (logStartupGuard Mth (2 * epsV))) + 1
    set Ksmall_lin : ℝ := 4 * C * (2 / Real.log 2 + 2) ^ deg
    set Klarge_lin : ℝ := C_w + 6 * C_mw * (2 * C_dom * C * (2 / Real.log 2 + 11) ^ deg + K1)
    set Ks : ℝ := max (max Ksmall_lin Klarge_lin + 2) (((2 : ℝ) ^ Lstar) ^ c') * Real.exp (w * rate)
    have hKs_pos : 0 < Ks := mul_pos
      (lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) c') (le_max_right _ _)) (Real.exp_pos _)
    refine ⟨2 * Ks, by linarith, fun N0 hN0 X hX => ?_⟩
    have hN0pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (by omega : 0 < N0)
    have hO : ∀ Y : ℕ, (oddSyracuseBadCountC c N0 Y : ℝ) ≤ (Ks * (N0 : ℝ) ^ (-c')) * (Y : ℝ) := fun Y => by
      rcases Nat.lt_or_ge Y 2 with hYlt | hY2
      · rw [oddSyracuseBadCountC_small c N0 Y hN0 (by omega)]; simp; positivity
      · have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
        rw [show (oddSyracuseBadCountC c N0 Y : ℝ) ≤ (Ks * (N0 : ℝ) ^ (-c')) * (Y : ℝ) ↔
          oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ Ks * (N0 : ℝ) ^ (-c') by
            unfold oddSyracuseBadRatioC; rw [Nat.floor_natCast, div_le_iff₀ hYpos]]
        by_cases hsmall : Nat.log 2 N0 < Lstar
        · have hN0le : (N0 : ℝ) ≤ (2 : ℝ) ^ Lstar := by
            exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) N0).le.trans
              (Nat.pow_le_pow_right (by norm_num) hsmall)
          have hpow := Real.rpow_le_rpow hN0pos.le hN0le hc'_pos.le
          have hcancel : (N0 : ℝ) ^ c' * (N0 : ℝ) ^ (-c') = 1 := by
            rw [← Real.rpow_add hN0pos]; simp
          have he1 : 1 ≤ Real.exp (w * rate) := Real.one_le_exp (by positivity)
          have hp := Real.rpow_pos_of_pos hN0pos (-c')
          exact (oddSyracuseBadRatioC_le_one c N0 (by exact_mod_cast (by omega : 1 ≤ Y))).trans
            ((by nlinarith : (1 : ℝ) ≤ ((2 : ℝ) ^ Lstar) ^ c' * (N0 : ℝ) ^ (-c')).trans
              (mul_le_mul_of_nonneg_right (by
                dsimp only [Ks]
                nlinarith [le_max_right (max Ksmall_lin Klarge_lin + 2) (((2 : ℝ) ^ Lstar) ^ c'),
                  Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Lstar) c']) hp.le))
        · push Not at hsmall
          have hL0 : L0 ≤ Nat.log 2 N0 := le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) hsmall
          have hL1 : (1 : ℝ) ≤ (Nat.log 2 N0 : ℝ) := by
            exact_mod_cast (Nat.succ_pos _).trans_le hsmall
          have hLc : 4 / epsV ^ 2 ≤ (Nat.log 2 N0 : ℝ) := (Nat.le_ceil _).trans (by
            exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_succ _)).trans hsmall)
          have hLlog : logStartupGuard Mth (2 * epsV) ≤ Nat.log 2 N0 :=
            (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_succ _)).trans hsmall
          let v : ℝ := Real.exp (epsV * (Nat.log 2 N0 : ℝ))
          let E1 : ℝ := Real.exp (-(w * rate * (Nat.log 2 N0 : ℝ)))
          have hv1 : 1 ≤ v := Real.one_le_exp (by positivity)
          have hE1_pos : 0 < E1 := Real.exp_pos _
          have hevM : Mth ≤ Real.exp v :=
            (show Mth ≤ v by
              simpa [v, show 2 * epsV * (Nat.log 2 N0 : ℝ) / 2 = epsV * (Nat.log 2 N0 : ℝ) by ring]
                using exp_half_rate_ge_of_logStartupGuard (by positivity : 0 < 2 * epsV) hLlog).trans
              (by linarith [Real.add_one_le_exp v])
          have hN0v : (N0 : ℝ) ≤ Real.exp v := by
            have hN0lt : (N0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 N0 + 1) := by
              exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N0
            have hq : (epsV * (Nat.log 2 N0 : ℝ)) ^ 2 / 2 ≤ v := by
              simpa [v] using Real.pow_div_factorial_le_exp (x := epsV * (Nat.log 2 N0 : ℝ))
                (by positivity) 2
            have h1 : 4 ≤ epsV ^ 2 * (Nat.log 2 N0 : ℝ) := by
              rw [div_le_iff₀ (by positivity)] at hLc; linarith
            rw [show (2 : ℝ) ^ (Nat.log 2 N0 + 1) = Real.exp (((Nat.log 2 N0 : ℝ) + 1) * Real.log 2) by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf] at hN0lt
            exact hN0lt.le.trans (Real.exp_le_exp.mpr
              ((by nlinarith : ((Nat.log 2 N0 : ℝ) + 1) * Real.log 2 ≤
                (epsV * (Nat.log 2 N0 : ℝ)) ^ 2 / 2).trans hq))
          have hbal1 : v ^ d * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) = E1 := by
            dsimp only [v, E1]
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; dsimp only [epsV]; field_simp [hd_pos.ne']; ring
          have hbal3 : v ^ (-(A : ℝ)) = E1 := by
            dsimp only [v, E1]
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
            congr 1; dsimp only [epsV]; rw [h1mw]; dsimp only [w]
            field_simp [hd_pos.ne', show (A : ℝ) + (d : ℝ) ≠ 0 by linarith]
          have hE1_to_N0 : E1 ≤ Real.exp (w * rate) * (N0 : ℝ) ^ (-c') := by
            have hlogN0 : Real.log (N0 : ℝ) < ((Nat.log 2 N0 : ℝ) + 1) * Real.log 2 := by
              have hlt := Real.log_lt_log hN0pos
                (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N0 :
                  (N0 : ℝ) < 2 ^ (Nat.log 2 N0 + 1))
              rw [Real.log_pow] at hlt; push_cast at hlt; linarith
            rw [Real.rpow_def_of_pos hN0pos, ← Real.exp_add]; apply Real.exp_le_exp.mpr
            have hm := mul_le_mul_of_nonneg_right hlogN0.le hc'_pos.le
            have heq : ((Nat.log 2 N0 : ℝ) + 1) * Real.log 2 * c' =
                w * rate * ((Nat.log 2 N0 : ℝ) + 1) := by
              dsimp only [c', r0]; field_simp [hl2.ne']
            linarith
          have hratio_bd : oddSyracuseBadRatioC c N0 (Y : ℝ) ≤
              max Ksmall_lin Klarge_lin * E1 + 2 * (N0 : ℝ) ^ (-c') := by
            by_cases hYlt' : (Y : ℝ) < (Real.exp v) ^ (2 : ℝ)
            · have hs := small_uniform_poly_c hc_odd hC hB hN0 hL0 hdeg_le_d hv1 hY2 hYlt' hbal1
              calc oddSyracuseBadRatioC c N0 (Y : ℝ)
                  ≤ Ksmall_lin * E1 := hs
                _ = Ksmall_lin * E1 + 0 := (add_zero _).symm
                _ ≤ max Ksmall_lin Klarge_lin * E1 + 2 * (N0 : ℝ) ^ (-c') :=
                    add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hE1_pos.le) (by positivity)
            · push Not at hYlt'
              have hl := large_uniform_poly_c hC hCw_pos hCmw_pos hK1_pos hCdom_pos hv1 hdeg_le_d
                hB hN0 hL0 hc'_lt_tenth hN0v
                ((le_trans (le_max_right X_s X_w) (le_max_left _ _)).trans hevM)
                ((le_trans (le_max_left X_s X_w) (le_max_left _ _)).trans hevM)
                hYlt' hbal1 hbal3 (htop_bd N0 hN0)
                (hrec_bd N0 hN0 v (by linarith)
                  ((le_trans (le_max_left X_s X_w) (le_max_left _ _)).trans hevM) hN0v)
              exact hl.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hE1_pos.le) le_rfl)
          have hKs_ge : max Ksmall_lin Klarge_lin * Real.exp (w * rate) + 2 ≤ Ks := by
            have h1 := Real.one_le_exp (mul_nonneg hw_pos.le hrate_pos.le)
            have h5 : max Ksmall_lin Klarge_lin * Real.exp (w * rate) + 2 ≤
                (max Ksmall_lin Klarge_lin + 2) * Real.exp (w * rate) := by
              rw [add_mul]; exact add_le_add le_rfl (by linarith)
            exact h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
          have hmax_nn : 0 ≤ max Ksmall_lin Klarge_lin :=
            le_trans (by positivity : (0 : ℝ) ≤ Ksmall_lin) (le_max_left _ _)
          calc oddSyracuseBadRatioC c N0 (Y : ℝ)
              ≤ max Ksmall_lin Klarge_lin * E1 + 2 * (N0 : ℝ) ^ (-c') := hratio_bd
            _ ≤ max Ksmall_lin Klarge_lin * (Real.exp (w * rate) * (N0 : ℝ) ^ (-c')) +
                  2 * (N0 : ℝ) ^ (-c') :=
                add_le_add (mul_le_mul_of_nonneg_left hE1_to_N0 hmax_nn) le_rfl
            _ = (max Ksmall_lin Klarge_lin * Real.exp (w * rate) + 2) * (N0 : ℝ) ^ (-c') := by ring
            _ ≤ Ks * (N0 : ℝ) ^ (-c') := mul_le_mul_of_nonneg_right hKs_ge (Real.rpow_nonneg hN0pos.le _)
    have hAC := even_to_odd_Icc_shortcut_bound hc_odd N0 (by positivity) hO X
    have hmono : (N0 : ℝ) ^ (-c') ≤ (N0 : ℝ) ^ (-cTarget) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) (by linarith)
    change (AC c N0 X : ℝ) ≤ 2 * Ks * (N0 : ℝ) ^ (-cTarget) * (X : ℝ)
    calc (AC c N0 X : ℝ) ≤ 2 * (Ks * (N0 : ℝ) ^ (-c')) * (X : ℝ) := hAC
      _ ≤ 2 * (Ks * (N0 : ℝ) ^ (-cTarget)) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hKs_pos.le) (by norm_num))
            (Nat.cast_nonneg X)
      _ = 2 * Ks * (N0 : ℝ) ^ (-cTarget) * (X : ℝ) := by ring

/-- **Parametric Beyond-Cramér Stitch Theorem (`PT #338`, literal `collatzStep` form).** -/
theorem collatzStep_beyond_cramer_of_fixed_barrier_poly
    {C rate : ℝ} (hC : 0 < C) (deg : ℕ) (hrate_pos : 0 < rate)
    (hrate_lt : rate / Real.log 2 < (1 / 10 : ℝ)) {L0 : ℕ}
    (hB : FixedBarrierPolyC 1 C deg rate L0) :
    ∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
        (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-(rate / Real.log 2 - eps)) * (X : ℝ) := fun eps heps => by
  obtain ⟨K, hK, hbd⟩ := odd_c_shortcut_beyond_cramer_of_fixed_barrier_poly (c := 1)
    (by decide) (by decide) hC deg hrate_pos hrate_lt hB eps heps
  refine ⟨K, hK, fun N0 hN0 X hX => ?_⟩
  have hsub : (Finset.Icc 1 X).filter
      (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N) ⊆
      (Finset.Icc 1 X).filter (ExcShortcutC 1 N0) := fun N hN => by
    rw [Finset.mem_filter] at hN ⊢; refine ⟨hN.1, fun k => ?_⟩
    obtain ⟨m, hm⟩ := col_orbit_subset_shortcut N k; rw [← hm]; exact hN.2 m
  exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hbd N0 hN0 X hX)

/-- Non-vacuity witness: `PT #327` (`fixedBarrier_failure_count_cramer_eps_odd_c`) unconditionally
instantiates `FixedBarrierPolyC` at `deg = 1`, `rate = cramerFixedBarrierCeiling - epsB`, feeding
directly into `collatzStep_beyond_cramer_of_fixed_barrier_poly`. -/
theorem nonvacuity_cramer_instantiates_beyond_cramer_stitch
    {epsB : ℝ} (hepsB0 : 0 < epsB) (hepsBlt : epsB < cramerFixedBarrierCeiling) :
    (∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, FixedBarrierPolyC 1 C 1 (cramerFixedBarrierCeiling - epsB) L0) ∧
    (∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
        (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-((cramerFixedBarrierCeiling - epsB) / Real.log 2 - eps)) * (X : ℝ)) := by
  obtain ⟨C, hC, L0, hB⟩ := fixedBarrier_failure_count_cramer_eps_odd_c (c := 1)
    (by decide) (by decide) hepsB0 hepsBlt
  have hpoly : FixedBarrierPolyC 1 C 1 (cramerFixedBarrierCeiling - epsB) L0 :=
    fixedBarrierPolyC_of_linear hB
  have hrate_pos : 0 < cramerFixedBarrierCeiling - epsB := sub_pos.mpr hepsBlt
  have hrate_lt : (cramerFixedBarrierCeiling - epsB) / Real.log 2 < (1 / 10 : ℝ) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt1 : (cramerFixedBarrierCeiling - epsB) / Real.log 2 < cramerPowerSavingCeiling := by
      unfold cramerPowerSavingCeiling
      exact div_lt_div_of_pos_right (by linarith) hl2
    exact hlt1.trans tier3_cramer_nashida_comparisons.2.2.1
  exact ⟨⟨C, hC, L0, hpoly⟩,
    collatzStep_beyond_cramer_of_fixed_barrier_poly hC 1 hrate_pos hrate_lt hpoly⟩

/-! ## 3. Wave 115 P1 Super-Linear Shaik Rank-Budget & Linear Horizon Bridge -/

/-- Decoupled super-linear rank-budget step calling `scaledReverseLossC_rank_step` with
`r_budget = r_target / (1 + delta)` and recording the linear prefactor `1 + 6 * c * (1 + delta) / r_target`. -/
theorem superlinear_rank_budget_step {c q d m n k h : ℕ} {r_target delta : ℚ}
    (hc : c % 2 = 1) (hr : 0 < r_target) (hdelta : 0 ≤ delta)
    (hprevious : scaledReverseLossC c (2 ^ (q + d + 1)) n k ≤
      (c : ℚ) * (1 + delta) * ((q + d + 3 : ℕ) : ℚ) / r_target)
    (hlocalFP : IsFirstPassageC c (2 ^ q) (orbitC c k n) h)
    (hhm : h ≤ m) (hm : (m : ℚ) ≤ (1 + delta) * ((q + 1 : ℕ) : ℚ) / r_target) :
    scaledReverseLossC c (2 ^ q) n (k + h) ≤
      (c : ℚ) * (1 + delta) * ((q + 2 : ℕ) : ℚ) / r_target ∧
    1 + 3 * (2 * (c : ℚ) * (1 + delta) / r_target) =
      1 + 6 * (c : ℚ) * (1 + delta) / r_target := by
  have h1d : 0 < 1 + delta := by linarith
  set r_budget : ℚ := r_target / (1 + delta)
  have hrb_pos : 0 < r_budget := div_pos hr h1d
  have hprev' : scaledReverseLossC c (2 ^ (q + d + 1)) n k ≤
      (c : ℚ) * ((q + d + 3 : ℕ) : ℚ) / r_budget := by
    have heq : (c : ℚ) * ((q + d + 3 : ℕ) : ℚ) / r_budget =
        (c : ℚ) * (1 + delta) * ((q + d + 3 : ℕ) : ℚ) / r_target := by
      dsimp only [r_budget]; field_simp [hr.ne', h1d.ne']
    rw [heq]; exact hprevious
  have hm' : (m : ℚ) ≤ ((q + 1 : ℕ) : ℚ) / r_budget := by
    have heq : ((q + 1 : ℕ) : ℚ) / r_budget = (1 + delta) * ((q + 1 : ℕ) : ℚ) / r_target := by
      dsimp only [r_budget]; field_simp [hr.ne', h1d.ne']
    rw [heq]; exact hm
  have hstep := scaledReverseLossC_rank_step hc hrb_pos hprev' hlocalFP hhm hm'
  have hres : (c : ℚ) * ((q + 2 : ℕ) : ℚ) / r_budget =
      (c : ℚ) * (1 + delta) * ((q + 2 : ℕ) : ℚ) / r_target := by
    dsimp only [r_budget]; field_simp [hr.ne', h1d.ne']
  exact ⟨hres ▸ hstep, by ring⟩

/-- Strictly linear total-horizon bound `elapsed ≤ ceil((1 + delta) / (1 - r_target)) * M`
from the decoupled cumulative-time invariant `((1 - r_target) / (1 + delta)) * elapsed + q ≤ M`. -/
theorem superlinear_cumulative_horizon_linear {elapsed q M : ℕ} {r_target delta : ℚ}
    (hr_lt : r_target < 1) (hdelta : 0 ≤ delta)
    (hinv : ((1 - r_target) / (1 + delta)) * (elapsed : ℚ) + (q : ℚ) ≤ (M : ℚ)) :
    elapsed ≤ Nat.ceil ((1 + delta) / (1 - r_target)) * M := by
  have h1mr : 0 < 1 - r_target := by linarith
  have h1d : 0 < 1 + delta := by linarith
  have hq0 : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have h1 : ((1 - r_target) / (1 + delta)) * (elapsed : ℚ) ≤ (M : ℚ) := by linarith
  have h2 : (elapsed : ℚ) ≤ ((1 + delta) / (1 - r_target)) * (M : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg h1d.le h1mr.le)
    have hcancel : ((1 + delta) / (1 - r_target)) * ((1 - r_target) / (1 + delta)) = 1 := by
      field_simp [h1mr.ne', h1d.ne']
    linarith [show ((1 + delta) / (1 - r_target)) * (((1 - r_target) / (1 + delta)) * (elapsed : ℚ)) =
      (elapsed : ℚ) by rw [← mul_assoc, hcancel, one_mul]]
  have hceil : (1 + delta) / (1 - r_target) ≤ (Nat.ceil ((1 + delta) / (1 - r_target)) : ℚ) :=
    Nat.le_ceil _
  exact_mod_cast h2.trans (mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg M))

/-- Elementary absorption of any polynomial prefactor `((q + 1) ^ deg)` into an exponential slack
`b' < b`. -/
theorem poly_exp_tail_absorb (deg : ℕ) {b b' : ℝ} (hbb : b' < b) :
    ∃ C_abs : ℝ, 0 < C_abs ∧ ∀ q : ℕ,
      ((q : ℝ) + 1) ^ deg * Real.exp (-(b * (q : ℝ))) ≤ C_abs * Real.exp (-(b' * (q : ℝ))) := by
  set γ : ℝ := b - b'
  have hγ : 0 < γ := sub_pos.mpr hbb
  refine ⟨(deg.factorial : ℝ) * Real.exp γ / γ ^ deg, by positivity, fun q => ?_⟩
  have hpow := Real.pow_div_factorial_le_exp (x := γ * ((q : ℝ) + 1)) (by positivity) deg
  have hfac_pos : (0 : ℝ) < (deg.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos deg
  have hγd_pos : (0 : ℝ) < γ ^ deg := pow_pos hγ deg
  have hq_le : ((q : ℝ) + 1) ^ deg ≤
      ((deg.factorial : ℝ) * Real.exp γ / γ ^ deg) * Real.exp (γ * (q : ℝ)) := by
    rw [mul_pow, div_le_iff₀ hfac_pos] at hpow
    have hexp_eq : Real.exp (γ * ((q : ℝ) + 1)) = Real.exp γ * Real.exp (γ * (q : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq] at hpow
    rw [div_mul_eq_mul_div, le_div_iff₀ hγd_pos]
    linarith
  calc ((q : ℝ) + 1) ^ deg * Real.exp (-(b * (q : ℝ)))
      ≤ (((deg.factorial : ℝ) * Real.exp γ / γ ^ deg) * Real.exp (γ * (q : ℝ))) *
          Real.exp (-(b * (q : ℝ))) :=
        mul_le_mul_of_nonneg_right hq_le (Real.exp_pos _).le
    _ = ((deg.factorial : ℝ) * Real.exp γ / γ ^ deg) *
          (Real.exp (γ * (q : ℝ)) * Real.exp (-(b * (q : ℝ)))) := by ring
    _ = ((deg.factorial : ℝ) * Real.exp γ / γ ^ deg) * Real.exp (-(b' * (q : ℝ))) := by
        rw [← Real.exp_add]; congr 2; dsimp only [γ]; ring

/-- Strict transfer of any fixed-barrier exponent `rate > cramerFixedBarrierCeiling` to a global
power-saving rate strictly exceeding `cramerPowerSavingCeiling`. -/
theorem beyond_cramer_rate_strict_transfer {rate : ℝ}
    (hlo : cramerFixedBarrierCeiling < rate)
    (hhi : rate / Real.log 2 < (1 / 10 : ℝ)) :
    cramerPowerSavingCeiling < rate / Real.log 2 ∧ rate / Real.log 2 < (1 / 10 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨by unfold cramerPowerSavingCeiling; exact div_lt_div_of_pos_right hlo hl2, hhi⟩

/-! ## 4. Live `PT #336` `cPartialCramer` Clearance Engine -/

/-- Two-window partial Cramér exponent centred at `PT #336`'s `cramerPowerSavingCeiling`. -/
def cPartialCramer (α β ε : ℝ) : ℝ :=
  cramerPowerSavingCeiling * (1 + β / 2 - α) - β * ε / 2

/-- Pure-kernel rational enclosures strictly between `cramerPowerSavingCeiling` and `1 / 10`
for `β ∈ {1/100, 1/50, 1/20, 1/10}` (`ε = 0`) and `Wave121Target` (`β = 1/10, ε = 1/25`). -/
theorem pt336_beta_ladder_brackets :
    (cramerPowerSavingCeiling < (50294 / 1000000 : ℝ) ∧
      (50294 / 1000000 : ℝ) < cPartialCramer 0 (1 / 100) 0 ∧
      cPartialCramer 0 (1 / 100) 0 < (50295 / 1000000 : ℝ)) ∧
    ((50544 / 1000000 : ℝ) < cPartialCramer 0 (1 / 50) 0 ∧
      cPartialCramer 0 (1 / 50) 0 < (50545 / 1000000 : ℝ)) ∧
    ((51295 / 1000000 : ℝ) < cPartialCramer 0 (1 / 20) 0 ∧
      cPartialCramer 0 (1 / 20) 0 < (51296 / 1000000 : ℝ)) ∧
    ((52546 / 1000000 : ℝ) < cPartialCramer 0 (1 / 10) 0 ∧
      cPartialCramer 0 (1 / 10) 0 < (52547 / 1000000 : ℝ)) ∧
    ((505 / 10000 : ℝ) < (50546 / 1000000 : ℝ) ∧
      (50546 / 1000000 : ℝ) < cPartialCramer 0 (1 / 10) (1 / 25) ∧
      cPartialCramer 0 (1 / 10) (1 / 25) < (50547 / 1000000 : ℝ) ∧
      (50547 / 1000000 : ℝ) < (1 / 10 : ℝ)) := by
  have ⟨hlo, hhi⟩ := cramerPowerSavingCeiling_rational_bounds
  unfold cPartialCramer
  exact ⟨⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by norm_num, by linarith, by linarith, by norm_num⟩⟩

/-- Arbitrary-small `β = 1 / K` (`K ≥ 10`) strict clearance between `cramerPowerSavingCeiling`
and `1 / 10` for every `0 ≤ ε < cramerPowerSavingCeiling`. -/
theorem pt336_arbitrary_small_beta_clearance {K : ℕ} (hK : 10 ≤ K)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεlt : ε < cramerPowerSavingCeiling) :
    cramerPowerSavingCeiling < cPartialCramer 0 (1 / (K : ℝ)) ε ∧
    cPartialCramer 0 (1 / (K : ℝ)) ε < (1 / 10 : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hβpos : 0 < (1 / (K : ℝ)) := div_pos one_pos hKpos
  have hβle : (1 / (K : ℝ)) ≤ (1 / 10 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK)
  have ⟨_, hhi⟩ := cramerPowerSavingCeiling_rational_bounds
  have hc0_pos : 0 < cramerPowerSavingCeiling := cramerPowerSavingCeiling_pos
  unfold cPartialCramer
  refine ⟨?_, ?_⟩
  · have hgain : 0 < (1 / (K : ℝ)) * (cramerPowerSavingCeiling - ε) / 2 :=
      div_pos (mul_pos hβpos (sub_pos.mpr hεlt)) (by norm_num)
    linarith
  · nlinarith [hβpos, hβle, hε0, hhi, hc0_pos]

/-! ## 5. Literal `collatzShortcutC` Two-Step Commutator & Axiom-Free Witnesses -/

/-- Exact literal 2-step `(0, 1)` formula: `4 * T_c^[2](n) = 3 * n + 2 * c`. -/
theorem collatzShortcutC_two_step_01 {c n : ℕ} (hc : c % 2 = 1)
    (h0 : n % 2 = 0) (h1 : (n / 2) % 2 = 1) :
    4 * (collatzShortcutC c)^[2] n = 3 * n + 2 * c := by
  have hs1 : collatzShortcutC c n = n / 2 := by
    have := two_mul_collatzShortcutC_of_even (c := c) h0; omega
  have hs2 : 2 * collatzShortcutC c (n / 2) = 3 * (n / 2) + c :=
    two_mul_collatzShortcutC_of_odd hc h1
  rw [Function.iterate_succ_apply', Function.iterate_one, hs1]
  omega

/-- Exact literal 2-step `(1, 0)` formula: `4 * T_c^[2](n) = 3 * n + c`. -/
theorem collatzShortcutC_two_step_10 {c n : ℕ} (hc : c % 2 = 1)
    (h0 : n % 2 = 1) (h1 : collatzShortcutC c n % 2 = 0) :
    4 * (collatzShortcutC c)^[2] n = 3 * n + c := by
  have hs1 : 2 * collatzShortcutC c n = 3 * n + c :=
    two_mul_collatzShortcutC_of_odd hc h0
  have hs2 : 2 * collatzShortcutC c (collatzShortcutC c n) = collatzShortcutC c n :=
    two_mul_collatzShortcutC_of_even h1
  rw [Function.iterate_succ_apply', Function.iterate_one]
  omega

/-- Exact carry-step shift `c` separating any `(0, 1)` step pair from any `(1, 0)` step pair. -/
theorem collatzShortcutC_commutator_01_vs_10 {c n01 n10 : ℕ} (hc : c % 2 = 1)
    (h01_0 : n01 % 2 = 0) (h01_1 : (n01 / 2) % 2 = 1)
    (h10_0 : n10 % 2 = 1) (h10_1 : collatzShortcutC c n10 % 2 = 0) :
    (4 * (collatzShortcutC c)^[2] n01 : ℤ) - 3 * n01 -
      ((4 * (collatzShortcutC c)^[2] n10 : ℤ) - 3 * n10) = (c : ℤ) := by
  have e01 : (4 * (collatzShortcutC c)^[2] n01 : ℤ) = 3 * n01 + 2 * c := by
    exact_mod_cast collatzShortcutC_two_step_01 hc h01_0 h01_1
  have e10 : (4 * (collatzShortcutC c)^[2] n10 : ℤ) = 3 * n10 + c := by
    exact_mod_cast collatzShortcutC_two_step_10 hc h10_0 h10_1
  omega

end

/-- Axiom-free concrete commutator witnesses for `3x + 1` (`n01 = 2, n10 = 1`) and `3x + 5`
(`n01 = 2, n10 = 1`, corrected W121-KC-1 witness where `(3 * 1 + 5) / 2 = 4` is even). -/
theorem collatzShortcutC_commutator_witnesses :
    (2 % 2 = 0 ∧ (2 / 2) % 2 = 1 ∧ 1 % 2 = 1 ∧ collatzShortcutC 1 1 % 2 = 0 ∧
      (collatzShortcutC 1)^[2] 2 = 2 ∧ (collatzShortcutC 1)^[2] 1 = 1 ∧
      4 * (collatzShortcutC 1)^[2] 2 + 3 * 1 =
        3 * 2 + 4 * (collatzShortcutC 1)^[2] 1 + 1) ∧
    (2 % 2 = 0 ∧ (2 / 2) % 2 = 1 ∧ 1 % 2 = 1 ∧ collatzShortcutC 5 1 % 2 = 0 ∧
      (collatzShortcutC 5)^[2] 2 = 4 ∧ (collatzShortcutC 5)^[2] 1 = 2 ∧
      4 * (collatzShortcutC 5)^[2] 2 + 3 * 1 =
        3 * 2 + 4 * (collatzShortcutC 5)^[2] 1 + 5) := by
  decide

end PostTaoBridge.OddCTwoWindowParametricStitchBase

/- APAF Bioinformatics | OddCTwoWindowParametricStitchBase.lean | Approved | 2026-12-31 -/
