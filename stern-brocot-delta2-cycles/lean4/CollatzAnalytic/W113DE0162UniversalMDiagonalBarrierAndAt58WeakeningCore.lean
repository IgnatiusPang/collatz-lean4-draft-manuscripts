/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113AsymmetricCutAdditiveEnergyL4DischargeAndShellSharpeningCore

/-!
# `DE-0162` Strip-Diagonal Barrier, `At58` Weakening, & `L^∞ × L²` Discharge (`Track 73A`, `#501`)

Establishes the sharp two-block `L⁴ × L⁴ → L²` strip-diagonal obstruction (`DE-0162`) and replaces
`#498`'s impossible universal-`M` `L⁴` target by `#431`'s exact `At58` parameter window
(`128 ≤ K`, `M = (58 * K) / 100`) paired with Parseval `L^∞ × L² → L²`:

1. **Diagonal Additive-Energy Floor & `DE-0162` Strip-Diagonal Barrier (`0` Premises):**
   Every probability measure `μ` supported on `S : Finset (ZMod (2^M))` satisfies
   `1 / |S|^2 ≤ zmodAdditiveEnergy μ`. For `W = 113` strips (`h_strip ≈ 0.568` bits/step),
   at `K₁ = ⌊3 K / 5⌋, K₂ = K - K₁` (`|U₂| ≈ 2^{0.227 K}`), `1 / |U₂|^2 ≈ 2^{-0.454 K}` exceeds
   `C_add * (1 / |U| + 1 / 2^M) ≈ 2^{-0.568 K}` both at large `M ≥ 0.80 K` and at `M = ⌊0.58 K⌋`.
2. **Parseval `L^∞ × L² → L²` Convolution Bound (`0` Premises):**
   On `ZMod (2^M)`, `‖μ₁ * μ₂‖₂² ≤ 1 / 2^M + (max_{ξ ≠ 0} |μ̂₁(ξ)|²) * ∑_x μ₂(x)²`.
3. **Asymmetric `At58` `L^∞ × L²` Discharge & `[1, 35]` Expulsion (`0` Premises):**
   Using the strip `A₁`-interval bound (`#(active A₁) ≤ ⌊W_strip⌋ + 1`), uniform `L^∞` Fourier
   decay `max_{ξ ≠ 0} |μ̂₁(ξ)|² ≤ C₁ / |U₁|` and `L²` suffix bound `∑ μ₂² ≤ C₂ / |U₂|` discharge
   `TubeOutputModTwoPowL2BoundAt58` and `EffectiveABC`-free `[1, 35]` cycle expulsion.
-/

namespace CollatzAnalytic.W113DE0162UniversalMDiagonalBarrierAndAt58WeakeningCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.ValleyTwoAdicSubgroupLockAndLowTubeExcursionCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
open CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore
open CollatzAnalytic.W113ShellStratifiedParsevalL2DischargeAndDE0159BarrierCore
open CollatzAnalytic.W113ExactIntegerLiftAndDE0161PrefixAdditiveEnergyBarrierCore
open CollatzAnalytic.W113AsymmetricCutAdditiveEnergyL4DischargeAndShellSharpeningCore
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.BilinearCarryConvolutionEnergy

private instance instNeZeroTwoPowDE0162 (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Diagonal Additive-Energy Floor & `DE-0162` Strip-Diagonal Barrier (`0` Premises) -/

/-- **Diagonal Support Floor (`0` Premises, `#501`):**
Every measure `μ : ZMod (2^M) → ℝ` supported on `S` with `∑_{x ∈ S} μ x = 1` satisfies
`1 / |S|^2 ≤ zmodAdditiveEnergy μ`. -/
theorem zmodAdditiveEnergy_ge_inv_card_sq {M : ℕ} (μ : ZMod (2 ^ M) → ℝ)
    (S : Finset (ZMod (2 ^ M))) (hSne : S.Nonempty)
    (hsupp : ∀ x : ZMod (2 ^ M), x ∉ S → μ x = 0) (h1 : ∑ x ∈ S, μ x = 1) :
    1 / (S.card : ℝ) ^ 2 ≤ zmodAdditiveEnergy μ := by
  let T : Finset (ZMod (2 ^ M)) := (S ×ˢ S).image (fun p => p.1 + p.2)
  have hT_card : (T.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have hNat : T.card ≤ S.card * S.card :=
      Finset.card_image_le.trans_eq (Finset.card_product S S)
    have hR : (T.card : ℝ) ≤ ((S.card * S.card : ℕ) : ℝ) := by exact_mod_cast hNat
    simpa [sq] using hR
  have hconv_supp : ∀ x : ZMod (2 ^ M), x ∉ T → addGroupConv μ μ x = 0 := fun x hx => by
    unfold addGroupConv
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y ∈ S
    · have hxy : x - y ∉ S := fun hmem => hx (Finset.mem_image.mpr ⟨(y, x - y),
        Finset.mem_product.mpr ⟨hy, hmem⟩, by ring⟩)
      rw [hsupp (x - y) hxy, mul_zero]
    · rw [hsupp y hy, zero_mul]
  have hsum_conv_univ : ∑ x : ZMod (2 ^ M), addGroupConv μ μ x = 1 := by
    have hsum_mu : ∑ x : ZMod (2 ^ M), μ x = 1 :=
      (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hsupp x hx).symm.trans h1
    unfold addGroupConv
    rw [Finset.sum_comm]
    calc ∑ y : ZMod (2 ^ M), ∑ x : ZMod (2 ^ M), μ y * μ (x - y)
        = ∑ y : ZMod (2 ^ M), μ y * ∑ x : ZMod (2 ^ M), μ (x - y) := by
            refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ y : ZMod (2 ^ M), μ y * 1 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hsh : ∑ x : ZMod (2 ^ M), μ (x - y) = ∑ z : ZMod (2 ^ M), μ z :=
              Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
            rw [hsh, hsum_mu]
      _ = 1 := by simpa only [mul_one] using hsum_mu
  have hsum_conv_T : ∑ x ∈ T, addGroupConv μ μ x = 1 :=
    (Finset.sum_subset (Finset.subset_univ T) fun x _ hx => hconv_supp x hx).trans hsum_conv_univ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun x => addGroupConv μ μ x)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum_conv_T, one_pow] at hcs
  have hT_le_E : ∑ x ∈ T, addGroupConv μ μ x ^ 2 ≤ zmodAdditiveEnergy μ :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hT_nn : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have hE_nn : 0 ≤ zmodAdditiveEnergy μ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1_le : (1 : ℝ) ≤ (S.card : ℝ) ^ 2 * zmodAdditiveEnergy μ :=
    hcs.trans (mul_le_mul hT_card hT_le_E (by positivity) (by positivity))
  have hS_pos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    positivity
  exact (div_le_iff₀ hS_pos).mpr (by linarith)

/-- **Sharp `DE-0162` Strip-Diagonal Barrier (`0` Premises, `#501`):**
Whenever `2 * C_add * N_2^2 < min N_U (2^M)`, any probability measure `μ₂` supported on `≤ N_2`
residues strictly violates `zmodAdditiveEnergy μ₂ ≤ C_add * (1 / N_U + 1 / 2^M)`. This rules out
both universal-`M` two-block `L⁴` bounds (`M ≥ 0.80 K`) and `M = ⌊0.58 K⌋` two-block `L⁴ × L⁴`
targets on `W = 113` strips (`h_strip ≈ 0.568 < 0.725`). -/
theorem de0162_two_block_l4_strip_diagonal_barrier
    {C_add : ℝ} (_hC : 1 ≤ C_add) {N_U N_2 M : ℕ} (hNU : 1 ≤ N_U) (hN2 : 1 ≤ N_2) (_hM : 1 ≤ M)
    (h_small : 2 * C_add * (N_2 : ℝ) ^ 2 < (N_U : ℝ))
    (h_prec : 2 * C_add * (N_2 : ℝ) ^ 2 < (2 : ℝ) ^ M)
    (μ₂ : ZMod (2 ^ M) → ℝ) (S₂ : Finset (ZMod (2 ^ M))) (hS2ne : S₂.Nonempty)
    (hS2_card : S₂.card ≤ N_2) (hsupp : ∀ x, x ∉ S₂ → μ₂ x = 0) (h1 : ∑ x ∈ S₂, μ₂ x = 1) :
    C_add * (1 / (N_U : ℝ) + 1 / (2 : ℝ) ^ M) < 1 / (N_2 : ℝ) ^ 2 ∧
      1 / (N_2 : ℝ) ^ 2 ≤ zmodAdditiveEnergy μ₂ := by
  have hN2_pos : (0 : ℝ) < (N_2 : ℝ) := Nat.cast_pos.mpr hN2
  have hS2_pos : (0 : ℝ) < (S₂.card : ℝ) := Nat.cast_pos.mpr hS2ne.card_pos
  have hNU_pos : (0 : ℝ) < (N_U : ℝ) := Nat.cast_pos.mpr hNU
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hterm1 : C_add / (N_U : ℝ) < 1 / (2 * (N_2 : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ hNU_pos (by positivity)]
    linarith
  have hterm2 : C_add / (2 : ℝ) ^ M < 1 / (2 * (N_2 : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ h2M_pos (by positivity)]
    linarith
  have hlt_rhs : C_add * (1 / (N_U : ℝ) + 1 / (2 : ℝ) ^ M) < 1 / (N_2 : ℝ) ^ 2 := by
    calc C_add * (1 / (N_U : ℝ) + 1 / (2 : ℝ) ^ M)
        = C_add / (N_U : ℝ) + C_add / (2 : ℝ) ^ M := by ring
      _ < 1 / (2 * (N_2 : ℝ) ^ 2) + 1 / (2 * (N_2 : ℝ) ^ 2) := add_lt_add hterm1 hterm2
      _ = 1 / (N_2 : ℝ) ^ 2 := by ring
  have hS2_sq_le : (S₂.card : ℝ) ^ 2 ≤ (N_2 : ℝ) ^ 2 := by
    have hR : (S₂.card : ℝ) ≤ (N_2 : ℝ) := by exact_mod_cast hS2_card
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2
  have hfloor : 1 / (N_2 : ℝ) ^ 2 ≤ zmodAdditiveEnergy μ₂ := by
    have hinv : 1 / (N_2 : ℝ) ^ 2 ≤ 1 / (S₂.card : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hS2_sq_le
    exact hinv.trans (zmodAdditiveEnergy_ge_inv_card_sq μ₂ S₂ hS2ne hsupp h1)
  exact ⟨hlt_rhs, hfloor⟩

/-! ## 2. Parseval `L^∞ × L² → L²` Bound & `At58` Dispersion Discharge (`0` Premises) -/

/-- **Parseval `L^∞ × L² → L²` Convolution Inequality (`0` Premises, `#501`):**
For probability measures `μ₁, μ₂ : ZMod (2^M) → ℝ`, uniform AC Fourier decay
`max_{ξ ≠ 0} ‖zmodFT (2^M) μ₁ ξ‖² ≤ η₁` gives
`∑ x, addGroupConv μ₁ μ₂ x ^ 2 ≤ 1 / 2^M + η₁ * ∑ x, μ₂ x ^ 2`, bypassing `DE-0162`. -/
theorem plancherel_linf_l2_conv_l2_bound {M : ℕ} (_hM : 1 ≤ M)
    (μ₁ μ₂ : ZMod (2 ^ M) → ℝ)
    (h1 : ∑ x : ZMod (2 ^ M), μ₁ x = 1) (h2 : ∑ x : ZMod (2 ^ M), μ₂ x = 1)
    {η₁ : ℝ} (hη_nn : 0 ≤ η₁)
    (hLinf : ∀ ξ : ZMod (2 ^ M), ξ ≠ 0 → ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 ≤ η₁) :
    ∑ x : ZMod (2 ^ M), addGroupConv μ₁ μ₂ x ^ 2 ≤
      1 / (2 : ℝ) ^ M + η₁ * ∑ x : ZMod (2 ^ M), μ₂ x ^ 2 := by
  have h2M_ge1 : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by decide)
  have hp12 := zmod_addGroupConv_plancherel_dc_ac_identity (N := 2 ^ M) h2M_ge1 μ₁ μ₂
  rw [h1, h2] at hp12
  simp only [one_pow, mul_one] at hp12
  have hpowC : ((2 ^ M : ℕ) : ℝ) = (2 : ℝ) ^ M := by push_cast; rfl
  rw [hpowC] at hp12
  have hpars2 := parseval_zmodFT (2 ^ M) h2M_ge1 μ₂
  rw [hpowC] at hpars2
  set T₀ : Finset (ZMod (2 ^ M)) := Finset.univ.erase (0 : ZMod (2 ^ M))
  have hsum_ac_le : ∑ ξ ∈ T₀, ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 * ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 ≤
      η₁ * ∑ ξ ∈ T₀, ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    have hne : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
    exact mul_le_mul_of_nonneg_right (hLinf ξ hne) (sq_nonneg _)
  have hsum_ac_univ : ∑ ξ ∈ T₀, ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 ≤
      (2 : ℝ) ^ M * ∑ x : ZMod (2 ^ M), μ₂ x ^ 2 := by
    rw [← hpars2]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hdiv : (1 / (2 : ℝ) ^ M) * (η₁ * ((2 : ℝ) ^ M * ∑ x : ZMod (2 ^ M), μ₂ x ^ 2)) =
      η₁ * ∑ x : ZMod (2 ^ M), μ₂ x ^ 2 := by
    field_simp [h2M_pos.ne']
  calc ∑ x : ZMod (2 ^ M), addGroupConv μ₁ μ₂ x ^ 2
      = 1 / (2 : ℝ) ^ M + (1 / (2 : ℝ) ^ M) *
          ∑ ξ ∈ T₀, ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 * ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 := hp12
    _ ≤ 1 / (2 : ℝ) ^ M + (1 / (2 : ℝ) ^ M) *
          (η₁ * ((2 : ℝ) ^ M * ∑ x : ZMod (2 ^ M), μ₂ x ^ 2)) := by
        refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
        exact hsum_ac_le.trans (mul_le_mul_of_nonneg_left hsum_ac_univ hη_nn)
    _ = 1 / (2 : ℝ) ^ M + η₁ * ∑ x : ZMod (2 ^ M), μ₂ x ^ 2 := by rw [hdiv]

/-- Weakens `#498`'s `[1, 35]` cycle-expulsion hypothesis cleanly from `TubeOutputModTwoPowL2Bound`
to `TubeOutputModTwoPowL2BoundAt58` (`128 ≤ K`, `M = (58 * K) / 100`). -/
theorem tube_output_l2_at58_implies_1_35_combined_expulsion
    (hl2 : TubeOutputModTwoPowL2BoundAt58) (hmu : TwoThreeLogIrrationalityExponentTwo) :
    ∃ (C_135 : ℝ) (S₀ : ℕ), 0 < C_135 ∧ 2 ≤ S₀ ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
          (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ)) →
        let E_low := (Finset.range S).filter (fun t =>
          10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
        let E_hov := hoverExitSet S x_min (53 / 10) 35
        (S : ℝ) ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
            ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
            C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) ∧
        (E_low = ∅ → E_hov = ∅ → S < S₀) := by
  obtain ⟨C_κ, _, hmeas⟩ := irrationality_exponent_two_implies_hasTwoLogMeasure_one_add_eps hmu
    (1 / 100) (by norm_num)
  obtain ⟨C_low, hCl_pos, hlow_bd⟩ := shortcut_low_tube_residence_excursion_expulsion
    (1 / 100) C_κ (by norm_num) (by norm_num) hmeas
  obtain ⟨C_hov, hCh_pos, hhov_bd⟩ := one_block_dispersion_expels_53_35_hover_at58_without_abc hl2 hmu
  let C_135 : ℝ := C_low + C_hov
  have hC135_pos : 0 < C_135 := add_pos hCl_pos hCh_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C_135 ^ ((10000 : ℝ) / 206))
  let S₀ : ℕ := max 2 N₀
  refine ⟨C_135, S₀, hC135_pos, le_max_left 2 N₀, fun S x_min hS hx3 hcyc hprim hband => ?_⟩
  intro E_low E_hov
  let I_low := (Finset.range S).filter (fun t => 10 * iterShortcut t x_min ≤ 53 * x_min)
  let I_hov := hoverBandSet S x_min (53 / 10) 35
  have hcov : Finset.range S ⊆ I_low ∪ I_hov := fun t ht => by
    rw [Finset.mem_union]
    by_cases h53 : 10 * iterShortcut t x_min ≤ 53 * x_min
    · left; exact Finset.mem_filter.mpr ⟨ht, h53⟩
    · right
      have h53_R : (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) := by
        have hltR : (53 : ℝ) * (x_min : ℝ) < 10 * (iterShortcut t x_min : ℝ) := by
          exact_mod_cast Nat.lt_of_not_ge h53
        linarith
      exact Finset.mem_filter.mpr ⟨ht, h53_R, (hband t).2⟩
  have hS_le_sum : S ≤ I_low.card + I_hov.card :=
    (Finset.card_range S).symm.trans_le ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _))
  have hlb1 := hlow_bd S x_min hS hx3 hcyc hprim (fun t => by exact_mod_cast (hband t).1)
  have hlb2 := hhov_bd S x_min hS hx3 hcyc hprim (fun t => by exact_mod_cast (hband t).1)
  dsimp only at hlb1 hlb2
  have hk_le : Nat.log 2 (11 * x_min) + 2 + 128 ≤ hoverBoxScale x_min 35 + 128 := by
    unfold hoverBoxScale
    have h35N : 35 ≤ Nat.ceil (35 : ℝ) := by exact_mod_cast Nat.le_ceil (35 : ℝ)
    have hlog := Nat.log_mono_right (b := 2) (Nat.mul_le_mul_right x_min (by omega : 11 ≤ Nat.ceil (35 : ℝ) + 1))
    omega
  have hk_le_R : ((Nat.log 2 (11 * x_min) + 2 + 128 : ℕ) : ℝ) ≤ ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hk_le
  have hE1_mul : (E_low.card : ℝ) * ((Nat.log 2 (11 * x_min) + 2 + 128 : ℕ) : ℝ) ≤
      (E_low.card : ℝ) * ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hk_le_R (Nat.cast_nonneg _)
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hpow95 : (S : ℝ) ^ (95 / 100 : ℝ) ≤ (S : ℝ) ^ (9794 / 10000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hpow_rew : (9694 / 10000 : ℝ) + 1 / 100 = 9794 / 10000 := by norm_num
  rw [hpow_rew] at hlb1
  have hmain : (S : ℝ) ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
      ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) + C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) := by
    have hSR : (S : ℝ) ≤ (I_low.card : ℝ) + (I_hov.card : ℝ) := by exact_mod_cast hS_le_sum
    have hC2 : C_hov * (S : ℝ) ^ (95 / 100 : ℝ) ≤ C_hov * (S : ℝ) ^ (9794 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow95 hCh_pos.le
    dsimp [C_135]
    linarith [hSR, hlb1, hlb2, hE1_mul, hC2]
  refine ⟨hmain, fun hEl hEh => ?_⟩
  by_contra hS_ge
  have hS_ge' : S₀ ≤ S := Nat.le_of_not_lt hS_ge
  have hN0_le : N₀ ≤ S := (le_max_right 2 N₀).trans hS_ge'
  have hS_gt_pow : C_135 ^ ((10000 : ℝ) / 206) < (S : ℝ) := hN₀.trans_le (by exact_mod_cast hN0_le)
  have hS_bd_0 : (S : ℝ) ≤ C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) := by
    have h1 := hmain; rw [hEl, hEh] at h1; simpa using h1
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hrp : C_135 < (S : ℝ) ^ (206 / 10000 : ℝ) := by
    have hp := Real.rpow_lt_rpow (by positivity) hS_gt_pow (by norm_num : (0 : ℝ) < 206 / 10000)
    rw [← Real.rpow_mul hC135_pos.le,
      show ((10000 : ℝ) / 206) * (206 / 10000) = 1 by norm_num, Real.rpow_one] at hp
    exact hp
  have hmul_lt : C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) < (S : ℝ) := calc
    C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ)
        < (S : ℝ) ^ (206 / 10000 : ℝ) * (S : ℝ) ^ (9794 / 10000 : ℝ) :=
          mul_lt_mul_of_pos_right hrp (Real.rpow_pos_of_pos hS_pos _)
    _ = (S : ℝ) ^ ((206 / 10000 : ℝ) + 9794 / 10000) := (Real.rpow_add hS_pos _ _).symm
    _ = (S : ℝ) := by norm_num
  linarith

lemma active_cutPrefixStrip_card_le (a_base W_strip : ℝ) (_hW_nn : 0 ≤ W_strip)
    (K₁ : ℕ) (S_A1 : Finset ℕ) :
    let act := S_A1.filter (fun A₁ => (cutPrefixStrip a_base W_strip K₁ A₁).Nonempty)
    act.card ≤ Nat.floor W_strip + 1 := by
  intro act
  by_cases hne : act.Nonempty
  · let A_min := act.min' hne
    have h_diff : ∀ A₁ ∈ act, (A₁ : ℝ) - (A_min : ℝ) ≤ W_strip := fun A₁ hA1 => by
      obtain ⟨u₁, hu₁⟩ := (Finset.mem_filter.mp hA1).2
      obtain ⟨u_min, hu_min⟩ := (Finset.mem_filter.mp (Finset.min'_mem act hne)).2
      have h1f := Finset.mem_filter.mp hu₁
      have h1s := (Finset.mem_filter.mp h1f.1).2 K₁ le_rfl
      have h1tot : finOnesPrefix K₁ u₁ = A₁ := by
        rw [← onesTotal_extendWord_eq_finOnesPrefix]; exact h1f.2
      have hmf := Finset.mem_filter.mp hu_min
      have hms := (Finset.mem_filter.mp hmf.1).2 K₁ le_rfl
      have hmtot : finOnesPrefix K₁ u_min = A_min := by
        rw [← onesTotal_extendWord_eq_finOnesPrefix]; exact hmf.2
      rw [h1tot] at h1s; rw [hmtot] at hms
      linarith [h1s.2, hms.1]
    have hsub : act ⊆ Finset.Icc A_min (A_min + Nat.floor W_strip) := fun A₁ hA1 => by
      have hle : A_min ≤ A₁ := Finset.min'_le act A₁ hA1
      have hd : ((A₁ - A_min : ℕ) : ℝ) ≤ W_strip := by
        rw [Nat.cast_sub hle]
        linarith [h_diff A₁ hA1]
      have hfl : A₁ - A_min ≤ Nat.floor W_strip := Nat.le_floor hd
      exact Finset.mem_Icc.mpr ⟨hle, by omega⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- **Asymmetric `At58` Parseval `L^∞ × L²` Discharge & `[1, 35]` Expulsion (`0` Premises, `#501`):**
Splits `w113TubeStrip` at `K₁ = 3 * K / 5`, `K₂ = K - 3 * K / 5` (`128 ≤ K`, `M = (58 * K) / 100`).
Using the bounded strip `A₁`-interval (`≤ ⌊W_strip⌋ + 1` active slices), uniform `L^∞` Fourier
decay `‖zmodFT (2^M) μ₁ ξ‖² ≤ C₁ / |U₁|` (`ξ ≠ 0`) and `L²` suffix bound `∑ μ₂² ≤ C₂ / |U₂|`
discharge `TubeOutputModTwoPowL2BoundAt58` and `EffectiveABC`-free `[1, 35]` cycle expulsion. -/
theorem w113_asymmetric_linf_l2_at58_discharges_1_35_expulsion
    (h_linf_l2 : ∀ W_strip : ℝ, 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
        ∀ (a_base : ℝ) (K A : ℕ), 128 ≤ K → A ≤ K →
          let K₁ := 3 * K / 5
          let K₂ := K - 3 * K / 5
          let M := (58 * K) / 100
          let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
          U.Nonempty →
          ∀ A₁ ∈ Finset.range (min K₁ A + 1),
            let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
            let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
            U₁.Nonempty → U₂.Nonempty →
            let μ₁ := cutPrefixMeasure K₁ K₂ M A₁ U₁
            let μ₂ := cutSuffixMeasure K₂ M A₁ (A - A₁) U₂
            (∀ ξ : ZMod (2 ^ M), ξ ≠ 0 → ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 ≤ C₁ / (U₁.card : ℝ)) ∧
            (∑ x : ZMod (2 ^ M), μ₂ x ^ 2 ≤ C₂ / (U₂.card : ℝ))) :
    TubeOutputModTwoPowL2BoundAt58 ∧
    (TwoThreeLogIrrationalityExponentTwo →
      ∃ (C_135 : ℝ) (S₀ : ℕ), 0 < C_135 ∧ 2 ≤ S₀ ∧
        ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
          (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
            (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ)) →
          let E_low := (Finset.range S).filter (fun t =>
            10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
          let E_hov := hoverExitSet S x_min (53 / 10) 35
          (S : ℝ) ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
              ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
              C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) ∧
          (E_low = ∅ → E_hov = ∅ → S < S₀)) := by
  have hl2 : TubeOutputModTwoPowL2BoundAt58 := by
    intro W_strip hW_nn hW_lt
    obtain ⟨C₁, C₂, hC1, hC2, hinst⟩ := h_linf_l2 W_strip hW_nn hW_lt
    let C_act : ℝ := ((Nat.floor W_strip + 1 : ℕ) : ℝ) * (C₁ * C₂) + 1
    have hCact_ge1 : 1 ≤ 4 * C_act := by
      have h0 : 0 ≤ ((Nat.floor W_strip + 1 : ℕ) : ℝ) * (C₁ * C₂) := by positivity
      dsimp [C_act]; linarith
    refine ⟨4 * C_act, hCact_ge1, fun a_base K A hK128 hAK => ?_⟩
    intro M_goal U_goal
    let M := (58 * K) / 100
    change ∑ x : ZMod (2 ^ M),
        (((w113TubeStrip a_base W_strip K A).filter (fun u =>
          (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ) ^ 2 ≤
        4 * C_act * (((w113TubeStrip a_base W_strip K A).card : ℝ) +
          ((w113TubeStrip a_base W_strip K A).card : ℝ) ^ 2 / (2 : ℝ) ^ M)
    set U0 := w113TubeStrip a_base W_strip K A
    by_cases hU0ne : U0.Nonempty
    · let K₁ := 3 * K / 5
      let K₂ := K - 3 * K / 5
      have hK_eq : K₁ + K₂ = K := by omega
      have hM_ge1 : 1 ≤ M := by dsimp [M]; omega
      have hcongr : ∀ (K' : ℕ) (h : K' = K),
          (w113TubeStrip a_base W_strip K' A).card = U0.card ∧
          ∑ x : ZMod (2 ^ M),
              (((U0.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 =
            ∑ x : ZMod (2 ^ M),
              ((((w113TubeStrip a_base W_strip K' A).filter (fun u =>
                (wordShortcutOut K' (extendWord K' u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 := by
        intro K' h; subst h; exact ⟨rfl, rfl⟩
      let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
      have hU_eq : U.card = U0.card := (hcongr (K₁ + K₂) hK_eq).1
      have hL2_eq_split := (hcongr (K₁ + K₂) hK_eq).2
      have hUne : U.Nonempty := by rwa [← Finset.card_pos, hU_eq, Finset.card_pos]
      have hdom := tubeOutputMeasure_l2_le_four_cut_state_conv_l2 a_base W_strip K₁ K₂ M A hUne
      dsimp only at hdom
      have hpart := tubeOutputMeasure_le_two_carry_cut_state_conv a_base W_strip K₁ K₂ M A hUne
      dsimp only at hpart
      let S_A1 := Finset.range (min K₁ A + 1)
      let wt : ℕ → ℝ := fun A₁ =>
        (((cutPrefixStrip a_base W_strip K₁ A₁).card *
          (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ)
      let act := S_A1.filter (fun A₁ =>
        (cutPrefixStrip a_base W_strip K₁ A₁).Nonempty ∧
        (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).Nonempty)
      have h_slice : ∀ A₁ ∈ S_A1,
          wt A₁ * ∑ x : ZMod (2 ^ M),
            addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁))
              (cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)) x ^ 2 ≤
          wt A₁ / (2 : ℝ) ^ M + (if A₁ ∈ act then C₁ * C₂ / (U.card : ℝ) else 0) := by
        intro A₁ hA1
        let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
        let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
        by_cases h12 : A₁ ∈ act
        · have h12ne := (Finset.mem_filter.mp h12).2
          obtain ⟨hb1, hb2⟩ := hinst a_base K A hK128 hAK hUne A₁ hA1 h12ne.1 h12ne.2
          have hpl := plancherel_linf_l2_conv_l2_bound hM_ge1
            (cutPrefixMeasure K₁ K₂ M A₁ U₁) (cutSuffixMeasure K₂ M A₁ (A - A₁) U₂)
            (cutPrefixMeasure_sum_eq_one K₁ K₂ M A₁ _ h12ne.1)
            (cutSuffixMeasure_sum_eq_one K₂ M A₁ (A - A₁) _ h12ne.2)
            (by positivity) hb1
          have hconv_le : ∑ x : ZMod (2 ^ M),
              addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ U₁)
                (cutSuffixMeasure K₂ M A₁ (A - A₁) U₂) x ^ 2 ≤
              1 / (2 : ℝ) ^ M + (C₁ / (U₁.card : ℝ)) * (C₂ / (U₂.card : ℝ)) :=
            hpl.trans (add_le_add_right (mul_le_mul_of_nonneg_left hb2 (by positivity)) _)
          have hwt_nn : 0 ≤ wt A₁ := by exact_mod_cast hpart.1 A₁ hA1
          have hmul := mul_le_mul_of_nonneg_left hconv_le hwt_nn
          have hU1_ne : (U₁.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr h12ne.1.card_pos).ne'
          have hU2_ne : (U₂.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr h12ne.2.card_pos).ne'
          have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
          have hwt_eq : wt A₁ * (1 / (2 : ℝ) ^ M + (C₁ / (U₁.card : ℝ)) * (C₂ / (U₂.card : ℝ))) =
              wt A₁ / (2 : ℝ) ^ M + C₁ * C₂ / (U.card : ℝ) := by
            dsimp [wt, U₁, U₂]
            push_cast
            field_simp [hU1_ne, hU2_ne, hU_ne]
          simp only [h12, ↓reduceIte]
          linarith [hmul, hwt_eq]
        · have hemp : U₁.card * U₂.card = 0 := by
            have hnot : ¬ (U₁.Nonempty ∧ U₂.Nonempty) := fun h => h12 (Finset.mem_filter.mpr ⟨hA1, h⟩)
            rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hnot
            rcases hnot with h | h <;> simp [h]
          have hwt0 : wt A₁ = 0 := by
            dsimp [wt, U₁, U₂]; rw [hemp]; simp
          simp only [hwt0, h12, ↓reduceIte, zero_mul, zero_div, add_zero, le_rfl]
      have hsum := Finset.sum_le_sum h_slice
      rw [Finset.sum_add_distrib, ← Finset.sum_div, hpart.2.1] at hsum
      have hact_sub : act ⊆ S_A1.filter (fun A₁ => (cutPrefixStrip a_base W_strip K₁ A₁).Nonempty) :=
        fun A₁ hA1 => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA1).1, (Finset.mem_filter.mp hA1).2.1⟩
      have hact_card : (act.card : ℝ) ≤ (Nat.floor W_strip + 1 : ℕ) := by
        exact_mod_cast (Finset.card_le_card hact_sub).trans
          (active_cutPrefixStrip_card_le a_base W_strip hW_nn K₁ S_A1)
      have hsum_act : ∑ A₁ ∈ S_A1, (if A₁ ∈ act then C₁ * C₂ / (U.card : ℝ) else 0) =
          (act.card : ℝ) * (C₁ * C₂ / (U.card : ℝ)) := by
        rw [← Finset.sum_filter]
        have hact_eq : S_A1.filter (fun A₁ => A₁ ∈ act) = act := by
          ext A₁; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
        rw [hact_eq, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_act] at hsum
      have hdyad_le : dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M ≤
          4 * C_act * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by
        have hsum_bd : 1 / (2 : ℝ) ^ M + (act.card : ℝ) * (C₁ * C₂ / (U.card : ℝ)) ≤
            C_act * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by
          have hm1 : (act.card : ℝ) * (C₁ * C₂ / (U.card : ℝ)) ≤
              ((Nat.floor W_strip + 1 : ℕ) : ℝ) * (C₁ * C₂) / (U.card : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right hact_card (by positivity : 0 ≤ C₁ * C₂ / (U.card : ℝ))
            linarith [show ((Nat.floor W_strip + 1 : ℕ) : ℝ) * (C₁ * C₂ / (U.card : ℝ)) =
              ((Nat.floor W_strip + 1 : ℕ) : ℝ) * (C₁ * C₂) / (U.card : ℝ) by ring]
          have hC_ge : 1 ≤ C_act := by
            have h0 : 0 ≤ ((Nat.floor W_strip + 1 : ℕ) : ℝ) * (C₁ * C₂) := by positivity
            dsimp [C_act]; linarith
          have hm2 : 1 / (2 : ℝ) ^ M ≤ C_act * (1 / (2 : ℝ) ^ M) :=
            le_mul_of_one_le_left (by positivity) hC_ge
          have hm3 : ((Nat.floor W_strip + 1 : ℕ) : ℝ) * (C₁ * C₂) / (U.card : ℝ) ≤
              C_act * (1 / (U.card : ℝ)) := by
            have hc_le : ((Nat.floor W_strip + 1 : ℕ) : ℝ) * (C₁ * C₂) ≤ C_act := by dsimp [C_act]; linarith
            calc ((Nat.floor W_strip + 1 : ℕ) : ℝ) * (C₁ * C₂) / (U.card : ℝ)
                = (((Nat.floor W_strip + 1 : ℕ) : ℝ) * (C₁ * C₂)) * (1 / (U.card : ℝ)) := by ring
              _ ≤ C_act * (1 / (U.card : ℝ)) := mul_le_mul_of_nonneg_right hc_le (by positivity)
          linarith [show C_act * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) =
            C_act * (1 / (U.card : ℝ)) + C_act * (1 / (2 : ℝ) ^ M) by ring]
        calc dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M
            ≤ 4 * ∑ A₁ ∈ S_A1, wt A₁ * ∑ x : ZMod (2 ^ M),
                addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁))
                  (cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)) x ^ 2 := hdom
          _ ≤ 4 * (C_act * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) :=
                mul_le_mul_of_nonneg_left (hsum.trans hsum_bd) (by norm_num)
          _ = 4 * C_act * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by ring
      have hU_mem : ∀ u ∈ U, onesTotal (K₁ + K₂) (extendWord (K₁ + K₂) u) = A :=
        fun u hu => (Finset.mem_filter.mp hu).2
      have hl2_id := w113_tubeOutputMeasure_l2_eq_wordShortcutOut_energy (K₁ + K₂) M A U hUne hU_mem
      have hmul_U2 := mul_le_mul_of_nonneg_left hdyad_le (sq_nonneg (U.card : ℝ))
      rw [hl2_id] at hmul_U2
      have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
      have hrew : (U.card : ℝ) ^ 2 * (4 * C_act * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) =
          (4 * C_act) * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M) := by field_simp [hU_ne]
      rw [hrew] at hmul_U2
      rw [hL2_eq_split, ← hU_eq]
      exact hmul_U2
    · rw [Finset.not_nonempty_iff_eq_empty] at hU0ne
      simp [hU0ne]
  exact ⟨hl2, fun hmu => tube_output_l2_at58_implies_1_35_combined_expulsion hl2 hmu⟩

/-- **Principal Declaration `#501` (`Track 73A`: `DE-0162` Strip-Diagonal Barrier & `At58` `L^∞ × L²` Discharge):** -/
theorem w113_de0162_strip_diagonal_barrier_and_at58_linf_l2_discharge :
    (∀ {C_add : ℝ}, 1 ≤ C_add → ∀ {N_U N_2 M : ℕ}, 1 ≤ N_U → 1 ≤ N_2 → 1 ≤ M →
      2 * C_add * (N_2 : ℝ) ^ 2 < (N_U : ℝ) → 2 * C_add * (N_2 : ℝ) ^ 2 < (2 : ℝ) ^ M →
      ∀ (μ₂ : ZMod (2 ^ M) → ℝ) (S₂ : Finset (ZMod (2 ^ M))), S₂.Nonempty →
      S₂.card ≤ N_2 → (∀ x, x ∉ S₂ → μ₂ x = 0) → ∑ x ∈ S₂, μ₂ x = 1 →
      C_add * (1 / (N_U : ℝ) + 1 / (2 : ℝ) ^ M) < 1 / (N_2 : ℝ) ^ 2 ∧
        1 / (N_2 : ℝ) ^ 2 ≤ zmodAdditiveEnergy μ₂) ∧
    (∀ {M : ℕ}, 1 ≤ M → ∀ (μ₁ μ₂ : ZMod (2 ^ M) → ℝ),
      ∑ x, μ₁ x = 1 → ∑ x, μ₂ x = 1 → ∀ {η₁ : ℝ}, 0 ≤ η₁ →
      (∀ ξ : ZMod (2 ^ M), ξ ≠ 0 → ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 ≤ η₁) →
      ∑ x : ZMod (2 ^ M), addGroupConv μ₁ μ₂ x ^ 2 ≤
        1 / (2 : ℝ) ^ M + η₁ * ∑ x : ZMod (2 ^ M), μ₂ x ^ 2) ∧
    ((∀ W_strip : ℝ, 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
        ∀ (a_base : ℝ) (K A : ℕ), 128 ≤ K → A ≤ K →
          let K₁ := 3 * K / 5
          let K₂ := K - 3 * K / 5
          let M := (58 * K) / 100
          let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
          U.Nonempty →
          ∀ A₁ ∈ Finset.range (min K₁ A + 1),
            let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
            let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
            U₁.Nonempty → U₂.Nonempty →
            let μ₁ := cutPrefixMeasure K₁ K₂ M A₁ U₁
            let μ₂ := cutSuffixMeasure K₂ M A₁ (A - A₁) U₂
            (∀ ξ : ZMod (2 ^ M), ξ ≠ 0 → ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 ≤ C₁ / (U₁.card : ℝ)) ∧
            (∑ x : ZMod (2 ^ M), μ₂ x ^ 2 ≤ C₂ / (U₂.card : ℝ))) →
      TubeOutputModTwoPowL2BoundAt58) := by
  refine ⟨fun {C_add} hC {N_U N_2 M} hNU hN2 hM hs hp μ₂ S₂ hSne hSc hsupp h1 =>
      de0162_two_block_l4_strip_diagonal_barrier hC hNU hN2 hM hs hp μ₂ S₂ hSne hSc hsupp h1,
    fun {M} hM μ₁ μ₂ h1 h2 {η₁} hη hl => plancherel_linf_l2_conv_l2_bound hM μ₁ μ₂ h1 h2 hη hl,
    fun hll => (w113_asymmetric_linf_l2_at58_discharges_1_35_expulsion hll).1⟩

end CollatzAnalytic.W113DE0162UniversalMDiagonalBarrierAndAt58WeakeningCore

-- APAF Bioinformatics | W113DE0162UniversalMDiagonalBarrierAndAt58WeakeningCore.lean | Approved | 2026-12-17
