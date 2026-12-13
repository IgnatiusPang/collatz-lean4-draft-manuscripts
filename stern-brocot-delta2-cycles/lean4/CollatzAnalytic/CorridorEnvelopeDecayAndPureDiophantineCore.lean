/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore

/-!
# Corridor Envelope `64^{-Δr}` Decay, Legendre Lock, & Pure `{2, 3}` Bridge 1 Reduction (`Track 37A`)

Formalises Track 37A on top of `AsymmetricCorridorDisjointnessAndBurnInCore`, addressing `DE-0105`:

1. **`corridorQ_le_box_squared_and_cofactor_cap`:**
   Writes `s.natAbs = 3^v * m_s` (`m_s = cofactor3 s.natAbs`, `3 ∤ m_s`) inside the `1 / 160` box to
   prove `160 * m_s^2 * corridorQ ≤ 2^(2 * M)`, so `20 * 8^K < corridorQ` forces
   `56 * 2^((3 * K) / 2) * m_s < 2^M`, and proves the sign-locked Legendre convergent inequality
   `|3^A / 2^M - |q₀| / m_s| < 1 / (2 * m_s^2)` once `(4 / 5) * (circDist L ξ)^2 < corridorQ`.
2. **`same_line_envelope_decay_sixty_four`:**
   Bounds `corridorQ L r s ≤ lineCorridorEnvelope L r A m_Z` on every cushioned `1 / 160` state
   and proves exact `64^(r₂ - r₁)` (`2` units of `corridorTau` per slice) cross-slice decay.
3. **`short_window_two_high_corridor_exponent_gap`:**
   Eliminates distinct high-corridor lines `Z₁ ≠ Z₂` across short windows via pure `{2, 3}`
   exponent gaps (`56 * 2^((3 * K) / 2) < 8^(r₂ - r₁) + 3^(A₂ - A₁)` or `< 3^(A₁ - A₂) * 8^(r₂ - r₁)`).
4. **`pure_two_three_convergent_bounds_close_bridge1`:**
   Reduces `PostBurnInSubLogCorridorPinch` (`cellTV = O(L⁻¹)`, `w1Dist = O(L⁻¹)`, Post-Meander
   `K^(-3/2 - η)`) and `FractionalBoundedCorridorBudget` (Sub-Main Threshold A) to zero-Fourier
   positive-integer `{2, 3}` approximation bounds `TwoThreeSubLogConvergentBound` and
   `TwoThreeWindowedConvergentDensity`.
-/

namespace CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore
open CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore

/-! ## 1. `3`-Free Cofactor Decomposition, Box-Squared Cap, & Legendre Lock -/

/-- `3`-free cofactor `m_s = n / 3^(v₃(n))`. -/
def cofactor3 (n : ℕ) : ℕ :=
  n / 3 ^ padicValNat 3 n

private lemma cenv_three_pow_padicValNat_dvd_nat {n : ℕ} (hn : n ≠ 0) :
    3 ^ padicValNat 3 n ∣ n := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le hn).mpr le_rfl

private lemma cenv_cofactor3_spec {n : ℕ} (hn : n ≠ 0) :
    1 ≤ cofactor3 n ∧ cofactor3 n % 3 ≠ 0 ∧ 3 ^ padicValNat 3 n * cofactor3 n = n := by
  have hdvd := cenv_three_pow_padicValNat_dvd_nat hn
  have hmul : 3 ^ padicValNat 3 n * cofactor3 n = n := by
    unfold cofactor3
    exact Nat.mul_div_cancel' hdvd
  have hm_pos : 1 ≤ cofactor3 n := by
    by_contra h0
    have hm0 : cofactor3 n = 0 := by omega
    rw [hm0, mul_zero] at hmul
    exact hn hmul.symm
  have hm3 : cofactor3 n % 3 ≠ 0 := by
    intro hdiv3
    rcases Nat.dvd_of_mod_eq_zero hdiv3 with ⟨q, hq⟩
    have hsucc : 3 ^ (padicValNat 3 n + 1) ∣ n := by
      refine ⟨q, ?_⟩
      calc n = 3 ^ padicValNat 3 n * cofactor3 n := hmul.symm
        _ = 3 ^ padicValNat 3 n * (3 * q) := by rw [hq]
        _ = 3 ^ (padicValNat 3 n + 1) * q := by rw [pow_succ]; ring
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hle : padicValNat 3 n + 1 ≤ padicValNat 3 n := by
      rw [Nat.padicValNat_def] at hsucc ⊢
      exact (multiplicity_dvd_iff_le hn).mp hsucc
    omega
  exact ⟨hm_pos, hm3, hmul⟩

private lemma cenv_signed_cofactor (x : ℤ) :
    ∃ u : ℤ, |u| = (cofactor3 x.natAbs : ℤ) ∧ (3 : ℤ) ^ padicValNat 3 x.natAbs * u = x := by
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨0, by simp [cofactor3], by simp⟩
  · have hcf := cenv_cofactor3_spec (Int.natAbs_ne_zero.mpr hx0)
    by_cases hx_nn : 0 ≤ x
    · refine ⟨(cofactor3 x.natAbs : ℤ), by simp, ?_⟩
      have hx : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx_nn
      rw [← hx]
      exact_mod_cast hcf.2.2
    · refine ⟨-(cofactor3 x.natAbs : ℤ), by simp, ?_⟩
      have hnx : x = -(x.natAbs : ℤ) := by omega
      have hz : (3 : ℤ) ^ padicValNat 3 x.natAbs * (cofactor3 x.natAbs : ℤ) = (x.natAbs : ℤ) := by
        exact_mod_cast hcf.2.2
      calc (3 : ℤ) ^ padicValNat 3 x.natAbs * -(cofactor3 x.natAbs : ℤ)
          = -((3 : ℤ) ^ padicValNat 3 x.natAbs * (cofactor3 x.natAbs : ℤ)) := by ring
        _ = -(x.natAbs : ℤ) := by rw [hz]
        _ = x := hnx.symm

private lemma cenv_same_sign_and_abs_diff {a c M s q : ℤ}
    (hM_pos : 0 < M) (hs_ne : s ≠ 0) (hc_lt : |c| < a * |s|) (heq : a * s - M * q = c) :
    q ≠ 0 ∧ |(a * |s| - M * |q|)| = |c| := by
  by_cases hs_pos : 0 < s
  · have hq_pos : 0 < q := by
      by_contra hq_le
      have hMq : M * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM_pos.le (by omega)
      have hsub : a * |s| ≤ c := by rw [abs_of_pos hs_pos]; linarith
      linarith [le_abs_self c]
    exact ⟨hq_pos.ne', by rw [abs_of_pos hs_pos, abs_of_pos hq_pos, heq]⟩
  · have hs_neg : s < 0 := lt_of_le_of_ne (le_of_not_gt hs_pos) hs_ne
    have hq_neg : q < 0 := by
      by_contra hq_ge
      have hMq : 0 ≤ M * q := mul_nonneg hM_pos.le (by omega)
      have hsub : c ≤ -(a * |s|) := by rw [abs_of_neg hs_neg]; linarith
      linarith [neg_abs_le c]
    have hneg_eq : a * |s| - M * |q| = -c := by rw [abs_of_neg hs_neg, abs_of_neg hq_neg]; linarith
    exact ⟨hq_neg.ne, by rw [hneg_eq, abs_neg]⟩

private lemma cenv_corridor_abs_diff_eq_circDist {L r a : ℕ} (_hrL : 3 * r ≤ L)
    (ξ : ZMod (2 ^ L)) (hburn : circDist L ξ ≤ 2 ^ (3 * r + 8))
    (hcush : IsThreeStepCushioned r a)
    {s q₀ : ℤ} (_hs_eq : s = srem (L - 3 * r) (proj3Residue L ξ r a)) (hs_ne : s ≠ 0)
    (hcong : (3 : ℤ) ^ (a + 1) * s - (2 : ℤ) ^ (L - 3 * r) * q₀ = srem L ξ) :
    1 ≤ q₀.natAbs ∧
      |(3 : ℤ) ^ (a + 1 + padicValNat 3 s.natAbs) * (cofactor3 s.natAbs : ℤ) -
        (2 : ℤ) ^ (L - 3 * r) * (q₀.natAbs : ℤ)| = (circDist L ξ : ℤ) := by
  have hcf := cenv_cofactor3_spec (Int.natAbs_ne_zero.mpr hs_ne)
  have hcush' : 2 ^ (3 * r + 8) < 3 ^ a := by
    unfold IsThreeStepCushioned at hcush
    have hpow_eq : 3 * (r + 2) + 2 = 3 * r + 8 := by ring
    rwa [hpow_eq] at hcush
  have hcd_lt_3a1 : (circDist L ξ : ℤ) < (3 : ℤ) ^ (a + 1) * |s| := by
    have h3a : (3 : ℤ) ^ a < (3 : ℤ) ^ (a + 1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega : a < a + 1)
    have h1 : (circDist L ξ : ℤ) ≤ (2 : ℤ) ^ (3 * r + 8) := by exact_mod_cast hburn
    have h2 : (2 : ℤ) ^ (3 * r + 8) < (3 : ℤ) ^ a := by exact_mod_cast hcush'
    have hs1 : (1 : ℤ) ≤ |s| := Int.one_le_abs hs_ne
    have h3pos : (0 : ℤ) ≤ (3 : ℤ) ^ (a + 1) := by positivity
    nlinarith
  have hcd_abs : |srem L ξ| = (circDist L ξ : ℤ) := by
    rw [← Int.natCast_natAbs (srem L ξ), acorr_srem_natAbs_eq_circDist]
  have hsame := cenv_same_sign_and_abs_diff (by positivity : (0 : ℤ) < (2 : ℤ) ^ (L - 3 * r))
    hs_ne (by linarith only [hcd_lt_3a1, hcd_abs]) hcong
  have hmulZ : (3 : ℤ) ^ padicValNat 3 s.natAbs * (cofactor3 s.natAbs : ℤ) = |s| := by
    rw [← Int.natCast_natAbs s]; exact_mod_cast hcf.2.2
  have hleft : (3 : ℤ) ^ (a + 1 + padicValNat 3 s.natAbs) * (cofactor3 s.natAbs : ℤ) =
      (3 : ℤ) ^ (a + 1) * |s| := by
    calc (3 : ℤ) ^ (a + 1 + padicValNat 3 s.natAbs) * (cofactor3 s.natAbs : ℤ)
        = (3 : ℤ) ^ (a + 1) * ((3 : ℤ) ^ padicValNat 3 s.natAbs * (cofactor3 s.natAbs : ℤ)) := by
          rw [pow_add]; ring
      _ = (3 : ℤ) ^ (a + 1) * |s| := by rw [hmulZ]
  refine ⟨Int.natAbs_pos.mpr hsame.1, ?_⟩
  rw [hleft, Int.natCast_natAbs q₀, hsame.2, hcd_abs]

/-- **Box-Squared `corridorQ` Cap, Cofactor Cap, & Legendre Convergent Lock:**
Every nonzero `1 / 160` box state satisfies `160 * m_s^2 * corridorQ ≤ 2^(2 * M)`,
`20 * 8^K < corridorQ → 56 * 2^((3 * K) / 2) * m_s < 2^M`, and post-burn-in large `corridorQ`
forces the exact Legendre continued-fraction approximation inequality `< 1 / (2 * m_s^2)`. -/
theorem corridorQ_le_box_squared_and_cofactor_cap {L r : ℕ} {s : ℤ} (hs : s ≠ 0)
    (hbox : 160 * |s| ≤ (2 : ℤ) ^ (L - 3 * r)) :
    let v := padicValNat 3 s.natAbs
    let m_s := cofactor3 s.natAbs
    1 ≤ m_s ∧ m_s % 3 ≠ 0 ∧ 3 ^ v * m_s = s.natAbs ∧
    corridorQ L r s = (2 : ℝ) ^ (L - 3 * r) * (s.natAbs : ℝ) / ((m_s : ℝ) ^ 2) ∧
    160 * (m_s : ℝ) ^ 2 * corridorQ L r s ≤ (2 : ℝ) ^ (2 * (L - 3 * r)) ∧
    (∀ K : ℕ, 20 * (8 : ℝ) ^ K < corridorQ L r s → 56 * 2 ^ ((3 * K) / 2) * m_s < 2 ^ (L - 3 * r)) ∧
    (∀ {a : ℕ} (_hrL : 3 * r ≤ L) (ξ : ZMod (2 ^ L)),
      ξ ≠ 0 → circDist L ξ ≤ 2 ^ (3 * r + 8) → 2 * circDist L ξ < 2 ^ (L - 3 * r) →
      IsThreeStepCushioned r a → s = srem (L - 3 * r) (proj3Residue L ξ r a) →
      ((4 : ℝ) / 5) * (circDist L ξ : ℝ) ^ 2 < corridorQ L r s →
      ∀ q₀ : ℤ, (3 : ℤ) ^ (a + 1) * s - (2 : ℤ) ^ (L - 3 * r) * q₀ = srem L ξ →
        1 ≤ q₀.natAbs ∧
        |(3 : ℤ) ^ (a + 1 + v) * (m_s : ℤ) - (2 : ℤ) ^ (L - 3 * r) * (q₀.natAbs : ℤ)| =
          (circDist L ξ : ℤ) ∧
        |((3 : ℝ) ^ (a + 1 + v)) / ((2 : ℝ) ^ (L - 3 * r)) - (q₀.natAbs : ℝ) / (m_s : ℝ)| <
          1 / (2 * (m_s : ℝ) ^ 2)) := by
  intro v m_s
  have hcf := cenv_cofactor3_spec (Int.natAbs_ne_zero.mpr hs)
  have hm1 : 1 ≤ m_s := hcf.1
  have hmR : (0 : ℝ) < (m_s : ℝ) := by exact_mod_cast hm1
  have hsR : (0 : ℝ) < (s.natAbs : ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hs)
  have hmulR : (3 : ℝ) ^ v * (m_s : ℝ) = (s.natAbs : ℝ) := by exact_mod_cast hcf.2.2
  have hcq_eq : corridorQ L r s = (2 : ℝ) ^ (L - 3 * r) * (s.natAbs : ℝ) / ((m_s : ℝ) ^ 2) := by
    unfold corridorQ
    have h9 : (9 : ℝ) ^ v = ((3 : ℝ) ^ v) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsq : ((3 : ℝ) ^ v) ^ 2 * (m_s : ℝ) ^ 2 = (s.natAbs : ℝ) ^ 2 := by rw [← mul_pow, hmulR]
    rw [h9]
    field_simp [hmR.ne', hsR.ne']
    rw [hsq]
  have hboxR : 160 * (s.natAbs : ℝ) ≤ (2 : ℝ) ^ (L - 3 * r) := by
    have : 160 * (s.natAbs : ℤ) ≤ (2 : ℤ) ^ (L - 3 * r) := by rw [Int.natCast_natAbs s]; exact hbox
    exact_mod_cast this
  have hsq_cap : 160 * (m_s : ℝ) ^ 2 * corridorQ L r s ≤ (2 : ℝ) ^ (2 * (L - 3 * r)) := by
    rw [hcq_eq]
    have hmul_eq : 160 * (m_s : ℝ) ^ 2 * ((2 : ℝ) ^ (L - 3 * r) * (s.natAbs : ℝ) / (m_s : ℝ) ^ 2) =
        (2 : ℝ) ^ (L - 3 * r) * (160 * (s.natAbs : ℝ)) := by field_simp [hmR.ne']
    rw [hmul_eq, two_mul, pow_add]
    exact mul_le_mul_of_nonneg_left hboxR (by positivity)
  have hcof_cap : ∀ K : ℕ, 20 * (8 : ℝ) ^ K < corridorQ L r s →
      56 * 2 ^ ((3 * K) / 2) * m_s < 2 ^ (L - 3 * r) := by
    intro K hK
    have hpow_le : (2 ^ ((3 * K) / 2)) ^ 2 ≤ 8 ^ K := by
      have hmul2 : 2 * ((3 * K) / 2) ≤ 3 * K := by omega
      calc (2 ^ ((3 * K) / 2)) ^ 2 = 2 ^ (2 * ((3 * K) / 2)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (3 * K) := Nat.pow_le_pow_right (by decide) hmul2
        _ = 8 ^ K := by rw [pow_mul]; norm_num
    have hpow_leR : ((2 : ℝ) ^ ((3 * K) / 2)) ^ 2 ≤ (8 : ℝ) ^ K := by exact_mod_cast hpow_le
    have hmul_lhs : ((56 * 2 ^ ((3 * K) / 2) * m_s : ℕ) : ℝ) ^ 2 ≤
        160 * (m_s : ℝ) ^ 2 * (20 * (8 : ℝ) ^ K) := by
      push_cast
      have h56 : (56 : ℝ) ^ 2 ≤ 160 * 20 := by norm_num
      have hnn : 0 ≤ (m_s : ℝ) ^ 2 * ((2 : ℝ) ^ ((3 * K) / 2)) ^ 2 := by positivity
      calc (56 * (2 : ℝ) ^ ((3 * K) / 2) * (m_s : ℝ)) ^ 2
          = (56 : ℝ) ^ 2 * ((m_s : ℝ) ^ 2 * ((2 : ℝ) ^ ((3 * K) / 2)) ^ 2) := by ring
        _ ≤ (160 * 20) * ((m_s : ℝ) ^ 2 * ((2 : ℝ) ^ ((3 * K) / 2)) ^ 2) :=
            mul_le_mul_of_nonneg_right h56 hnn
        _ ≤ (160 * 20) * ((m_s : ℝ) ^ 2 * (8 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_leR (sq_nonneg _)) (by norm_num)
        _ = 160 * (m_s : ℝ) ^ 2 * (20 * (8 : ℝ) ^ K) := by ring
    have hstrict : ((56 * 2 ^ ((3 * K) / 2) * m_s : ℕ) : ℝ) ^ 2 < ((2 ^ (L - 3 * r) : ℕ) : ℝ) ^ 2 := by
      have hlt_cq := mul_lt_mul_of_pos_left hK (by positivity : 0 < 160 * (m_s : ℝ) ^ 2)
      have h2eq : ((2 ^ (L - 3 * r) : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (2 * (L - 3 * r)) := by
        push_cast; rw [← pow_mul, mul_comm]
      linarith only [hmul_lhs, hlt_cq, hsq_cap, h2eq]
    by_contra hnot
    have hge_sq : ((2 ^ (L - 3 * r) : ℕ) : ℝ) ^ 2 ≤ ((56 * 2 ^ ((3 * K) / 2) * m_s : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 ^ (L - 3 * r) ≤ 56 * 2 ^ ((3 * K) / 2) * m_s)) 2
    linarith
  have hleg : ∀ {a : ℕ} (_hrL : 3 * r ≤ L) (ξ : ZMod (2 ^ L)),
      ξ ≠ 0 → circDist L ξ ≤ 2 ^ (3 * r + 8) → 2 * circDist L ξ < 2 ^ (L - 3 * r) →
      IsThreeStepCushioned r a → s = srem (L - 3 * r) (proj3Residue L ξ r a) →
      ((4 : ℝ) / 5) * (circDist L ξ : ℝ) ^ 2 < corridorQ L r s →
      ∀ q₀ : ℤ, (3 : ℤ) ^ (a + 1) * s - (2 : ℤ) ^ (L - 3 * r) * q₀ = srem L ξ →
        1 ≤ q₀.natAbs ∧
        |(3 : ℤ) ^ (a + 1 + v) * (m_s : ℤ) - (2 : ℤ) ^ (L - 3 * r) * (q₀.natAbs : ℤ)| =
          (circDist L ξ : ℤ) ∧
        |((3 : ℝ) ^ (a + 1 + v)) / ((2 : ℝ) ^ (L - 3 * r)) - (q₀.natAbs : ℝ) / (m_s : ℝ)| <
          1 / (2 * (m_s : ℝ) ^ 2) := by
    intro a hrL ξ _ hburn _ hcush hs_eq hcq_cd q₀ hcong
    rcases cenv_corridor_abs_diff_eq_circDist hrL ξ hburn hcush hs_eq hs hcong with ⟨hq1, hdiff_cd⟩
    refine ⟨hq1, hdiff_cd, ?_⟩
    have hMpos : (0 : ℝ) < (2 : ℝ) ^ (L - 3 * r) := by positivity
    have hmul_cd : 128 * (m_s : ℝ) ^ 2 * (circDist L ξ : ℝ) ^ 2 < (2 : ℝ) ^ (2 * (L - 3 * r)) := by
      have h1 := mul_lt_mul_of_pos_left hcq_cd (by positivity : 0 < 160 * (m_s : ℝ) ^ 2)
      linarith only [h1, hsq_cap]
    have hlin_cd : 11 * (m_s : ℝ) * (circDist L ξ : ℝ) < (2 : ℝ) ^ (L - 3 * r) := by
      have hsq11 : (11 * (m_s : ℝ) * (circDist L ξ : ℝ)) ^ 2 ≤ 128 * (m_s : ℝ) ^ 2 * (circDist L ξ : ℝ) ^ 2 := by
        have h121 : (11 : ℝ) ^ 2 ≤ 128 := by norm_num
        have hnn : 0 ≤ (m_s : ℝ) ^ 2 * (circDist L ξ : ℝ) ^ 2 := by positivity
        calc (11 * (m_s : ℝ) * (circDist L ξ : ℝ)) ^ 2 = 11 ^ 2 * ((m_s : ℝ) ^ 2 * (circDist L ξ : ℝ) ^ 2) := by ring
          _ ≤ 128 * ((m_s : ℝ) ^ 2 * (circDist L ξ : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h121 hnn
          _ = 128 * (m_s : ℝ) ^ 2 * (circDist L ξ : ℝ) ^ 2 := by ring
      have hsq2 : ((2 : ℝ) ^ (L - 3 * r)) ^ 2 = (2 : ℝ) ^ (2 * (L - 3 * r)) := by rw [← pow_mul, mul_comm]
      by_contra hnot
      have hsq_ge := pow_le_pow_left₀ hMpos.le (by linarith : (2 : ℝ) ^ (L - 3 * r) ≤ 11 * (m_s : ℝ) * (circDist L ξ : ℝ)) 2
      linarith
    have hdiff_R : |(3 : ℝ) ^ (a + 1 + v) * (m_s : ℝ) - (2 : ℝ) ^ (L - 3 * r) * (q₀.natAbs : ℝ)| =
        (circDist L ξ : ℝ) := by exact_mod_cast hdiff_cd
    have hquot : |((3 : ℝ) ^ (a + 1 + v)) / ((2 : ℝ) ^ (L - 3 * r)) - (q₀.natAbs : ℝ) / (m_s : ℝ)| =
        (circDist L ξ : ℝ) / ((2 : ℝ) ^ (L - 3 * r) * (m_s : ℝ)) := by
      have hid : ((3 : ℝ) ^ (a + 1 + v)) / ((2 : ℝ) ^ (L - 3 * r)) - (q₀.natAbs : ℝ) / (m_s : ℝ) =
          ((3 : ℝ) ^ (a + 1 + v) * (m_s : ℝ) - (2 : ℝ) ^ (L - 3 * r) * (q₀.natAbs : ℝ)) /
            ((2 : ℝ) ^ (L - 3 * r) * (m_s : ℝ)) := by field_simp [hMpos.ne', hmR.ne']
      rw [hid, abs_div, abs_of_pos (mul_pos hMpos hmR), hdiff_R]
    rw [hquot, div_lt_div_iff₀ (mul_pos hMpos hmR) (by positivity)]
    have h2_11 : 2 * (m_s : ℝ) * (circDist L ξ : ℝ) ≤ 11 * (m_s : ℝ) * (circDist L ξ : ℝ) := by
      have hm_cd : 0 ≤ (m_s : ℝ) * (circDist L ξ : ℝ) := mul_nonneg hmR.le (Nat.cast_nonneg _)
      nlinarith
    calc (circDist L ξ : ℝ) * (2 * (m_s : ℝ) ^ 2)
        = (2 * (m_s : ℝ) * (circDist L ξ : ℝ)) * (m_s : ℝ) := by ring
      _ ≤ (11 * (m_s : ℝ) * (circDist L ξ : ℝ)) * (m_s : ℝ) := mul_le_mul_of_nonneg_right h2_11 hmR.le
      _ < (2 : ℝ) ^ (L - 3 * r) * (m_s : ℝ) := mul_lt_mul_of_pos_right hlin_cd hmR
      _ = 1 * ((2 : ℝ) ^ (L - 3 * r) * (m_s : ℝ)) := (one_mul _).symm
  exact ⟨hm1, hcf.2.1, hcf.2.2, hcq_eq, hsq_cap, hcof_cap, hleg⟩

/-! ## 2. Exact `64^(-Δr)` Line-Envelope Decay & Short-Window Two-Line Gap -/

/-- Exact global-line corridor upper envelope at slice `r` for `|Z| = 3^A * m_Z`. -/
noncomputable def lineCorridorEnvelope (L r A m_Z : ℕ) : ℝ :=
  min ((2 : ℝ) ^ (2 * (L - 3 * r)) / (160 * (m_Z : ℝ) ^ 2))
      ((2 : ℝ) ^ (L - 3 * r) * (3 : ℝ) ^ (A - 1) / ((2 : ℝ) ^ (3 * r + 8) * (m_Z : ℝ)))

/-- **Pointwise Envelope Domination & Exact `64^(r₂ - r₁)` Cross-Slice Decay:**
On any fixed global line `Z = 3^(a+1) * s`, every cushioned `1 / 160` state satisfies
`corridorQ L r s ≤ lineCorridorEnvelope L r A m_Z`, and advancing from `r₁` to `r₂` shrinks
`lineCorridorEnvelope` by an exact factor `64^(r₂ - r₁)` (`2` units of `corridorTau` per slice). -/
theorem same_line_envelope_decay_sixty_four :
    (∀ {L r a : ℕ} {s : ℤ}, s ≠ 0 → IsThreeStepCushioned r a →
      160 * |s| ≤ (2 : ℤ) ^ (L - 3 * r) →
      corridorQ L r s ≤ lineCorridorEnvelope L r (a + 1 + padicValNat 3 s.natAbs) (cofactor3 s.natAbs)) ∧
    (∀ {L r₁ r₂ A m_Z : ℕ}, r₁ ≤ r₂ → 3 * r₂ ≤ L →
      (64 : ℝ) ^ (r₂ - r₁) * lineCorridorEnvelope L r₂ A m_Z = lineCorridorEnvelope L r₁ A m_Z) := by
  refine ⟨?_, ?_⟩
  · intro L r a s hs hcush hbox
    have hcap := corridorQ_le_box_squared_and_cofactor_cap hs hbox
    let v := padicValNat 3 s.natAbs
    let m_Z := cofactor3 s.natAbs
    have hm1 : 1 ≤ m_Z := hcap.1
    have hmR : (0 : ℝ) < (m_Z : ℝ) := by exact_mod_cast hm1
    have hmulR : (3 : ℝ) ^ v * (m_Z : ℝ) = (s.natAbs : ℝ) := by exact_mod_cast hcap.2.2.1
    have hcq_eq : corridorQ L r s = (2 : ℝ) ^ (L - 3 * r) * (s.natAbs : ℝ) / ((m_Z : ℝ) ^ 2) := hcap.2.2.2.1
    have h1 : corridorQ L r s ≤ (2 : ℝ) ^ (2 * (L - 3 * r)) / (160 * (m_Z : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 160 * (m_Z : ℝ) ^ 2)]
      linarith only [hcap.2.2.2.2.1]
    have hcush' : 2 ^ (3 * r + 8) < 3 ^ a := by
      unfold IsThreeStepCushioned at hcush
      have hpow_eq : 3 * (r + 2) + 2 = 3 * r + 8 := by ring
      rwa [hpow_eq] at hcush
    have hA_sub : a + 1 + v - 1 = a + v := by omega
    have hcq_alt : corridorQ L r s =
        (2 : ℝ) ^ (L - 3 * r) * (3 : ℝ) ^ (a + 1 + v - 1) / ((3 : ℝ) ^ a * (m_Z : ℝ)) := by
      rw [hcq_eq, hA_sub, pow_add]
      field_simp [hmR.ne']
      rw [← hmulR, mul_comm]
    have h2 : corridorQ L r s ≤
        (2 : ℝ) ^ (L - 3 * r) * (3 : ℝ) ^ (a + 1 + v - 1) / ((2 : ℝ) ^ (3 * r + 8) * (m_Z : ℝ)) := by
      rw [hcq_alt]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcush'.le) hmR.le
    exact le_min h1 h2
  · intro L r₁ r₂ A m_Z hr12 hr2L
    let d := r₂ - r₁
    have hL1 : L - 3 * r₁ = (L - 3 * r₂) + 3 * d := by dsimp [d]; omega
    have hR2 : 3 * r₂ + 8 = (3 * r₁ + 8) + 3 * d := by dsimp [d]; omega
    have h2L : 2 * (L - 3 * r₁) = 2 * (L - 3 * r₂) + 6 * d := by omega
    have h64_1 : (64 : ℝ) ^ d = (2 : ℝ) ^ (6 * d) := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_mul]
    have h64_2 : (64 : ℝ) ^ d = (2 : ℝ) ^ (3 * d) * (2 : ℝ) ^ (3 * d) := by
      rw [h64_1, ← pow_add, show 3 * d + 3 * d = 6 * d by ring]
    unfold lineCorridorEnvelope
    rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (64 : ℝ) ^ (r₂ - r₁))]
    congr 1
    · rw [h2L, pow_add, ← h64_1]; ring
    · by_cases hm0 : m_Z = 0
      · subst hm0; simp
      · have hmR : (0 : ℝ) < (m_Z : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        rw [hL1, hR2, pow_add, pow_add, h64_2]
        field_simp [hmR.ne']
        ring

/-- **Short-Window Distinct High-Corridor Line Exponent Gap:**
Across slices `r₁ ≤ r₂`, any two distinct lines `Z₁ ≠ Z₂` with `20 * 8^K < corridorQ` satisfy
`(A₁ ≤ A₂ → 56 * 2^((3 * K) / 2) < 8^(r₂ - r₁) + 3^(A₂ - A₁))` and
`(A₂ < A₁ → 55 * 2^((3 * K) / 2) < 3^(A₁ - A₂) * 8^(r₂ - r₁))`. -/
theorem short_window_two_high_corridor_exponent_gap {L r₁ r₂ a₁ a₂ K : ℕ}
    (hr12 : r₁ ≤ r₂) (hr2L : 3 * r₂ ≤ L) (ξ : ZMod (2 ^ L))
    (hs1_ne : srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁) ≠ 0)
    (hs2_ne : srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂) ≠ 0)
    (hbox1 : 160 * |srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁)| ≤ (2 : ℤ) ^ (L - 3 * r₁))
    (hbox2 : 160 * |srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂)| ≤ (2 : ℤ) ^ (L - 3 * r₂))
    (hdiff : (3 : ℤ) ^ (a₁ + 1) * srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁) ≠
      (3 : ℤ) ^ (a₂ + 1) * srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂))
    (hcq1 : 20 * (8 : ℝ) ^ K < corridorQ L r₁ (srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁)))
    (hcq2 : 20 * (8 : ℝ) ^ K < corridorQ L r₂ (srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂))) :
    let s₁ := srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁)
    let s₂ := srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂)
    let A₁ := a₁ + 1 + padicValNat 3 s₁.natAbs
    let A₂ := a₂ + 1 + padicValNat 3 s₂.natAbs
    (A₁ ≤ A₂ → 56 * 2 ^ ((3 * K) / 2) < 8 ^ (r₂ - r₁) + 3 ^ (A₂ - A₁) ∧
      (8 ^ (r₂ - r₁) ≤ 28 * 2 ^ ((3 * K) / 2) → 28 * 2 ^ ((3 * K) / 2) < 3 ^ (A₂ - A₁))) ∧
    (A₂ < A₁ → 55 * 2 ^ ((3 * K) / 2) < 3 ^ (A₁ - A₂) * 8 ^ (r₂ - r₁)) := by
  intro s₁ s₂ A₁ A₂
  let M₁ := L - 3 * r₁
  let M₂ := L - 3 * r₂
  have hM1_eq : M₁ = M₂ + 3 * (r₂ - r₁) := by dsimp [M₁, M₂]; omega
  rcases acorr_proj3Residue_exists_q (by omega : 3 * r₁ ≤ L) a₁ ξ with ⟨q₁, hq1⟩
  rcases acorr_proj3Residue_exists_q hr2L a₂ ξ with ⟨q₂, hq2⟩
  have hdvd_2M2 : (2 : ℤ) ^ M₂ ∣ (3 : ℤ) ^ (a₁ + 1) * s₁ - (3 : ℤ) ^ (a₂ + 1) * s₂ := by
    refine ⟨(2 : ℤ) ^ (3 * (r₂ - r₁)) * q₁ - q₂, ?_⟩
    have hpow : (2 : ℤ) ^ M₁ = (2 : ℤ) ^ M₂ * (2 : ℤ) ^ (3 * (r₂ - r₁)) := by rw [hM1_eq, pow_add]
    change (3 : ℤ) ^ (a₁ + 1) * s₁ - (2 : ℤ) ^ M₁ * q₁ = srem L ξ at hq1
    change (3 : ℤ) ^ (a₂ + 1) * s₂ - (2 : ℤ) ^ M₂ * q₂ = srem L ξ at hq2
    calc (3 : ℤ) ^ (a₁ + 1) * s₁ - (3 : ℤ) ^ (a₂ + 1) * s₂
        = (2 : ℤ) ^ M₁ * q₁ - (2 : ℤ) ^ M₂ * q₂ := by linarith
      _ = (2 : ℤ) ^ M₂ * ((2 : ℤ) ^ (3 * (r₂ - r₁)) * q₁ - q₂) := by rw [hpow]; ring
  have hcap1 := corridorQ_le_box_squared_and_cofactor_cap hs1_ne hbox1
  have hcap2 := corridorQ_le_box_squared_and_cofactor_cap hs2_ne hbox2
  let m₁ := cofactor3 s₁.natAbs
  let m₂ := cofactor3 s₂.natAbs
  have hm1_cap : 56 * 2 ^ ((3 * K) / 2) * m₁ < 2 ^ M₁ := hcap1.2.2.2.2.2.1 K hcq1
  have hm2_cap : 56 * 2 ^ ((3 * K) / 2) * m₂ < 2 ^ M₂ := hcap2.2.2.2.2.2.1 K hcq2
  have hcancel_2M2 : ∀ (k : ℕ) (z : ℤ), (3 : ℤ) ^ k * z = (3 : ℤ) ^ (a₁ + 1) * s₁ - (3 : ℤ) ^ (a₂ + 1) * s₂ →
      (2 : ℤ) ^ M₂ ≤ |z| := by
    intro k z hz
    rcases hdvd_2M2 with ⟨q_diff, hq_diff⟩
    have hz_ne : z ≠ 0 := fun h0 => by
      apply hdiff; rw [h0, mul_zero] at hz; exact eq_of_sub_eq_zero hz.symm
    have hcop : IsCoprime ((2 : ℤ) ^ M₂) ((3 : ℤ) ^ k) :=
      (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow_left.pow_right
    have hdvd_z : (2 : ℤ) ^ M₂ ∣ z := hcop.dvd_of_dvd_mul_left ⟨q_diff, hz.trans hq_diff⟩
    have hnat : 2 ^ M₂ ≤ z.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hz_ne) (by exact_mod_cast Int.dvd_natAbs.mpr hdvd_z)
    rw [← Int.natCast_natAbs z]; exact_mod_cast hnat
  rcases cenv_signed_cofactor s₁ with ⟨u₁, hu1_abs, hu1_eq⟩
  rcases cenv_signed_cofactor s₂ with ⟨u₂, hu2_abs, hu2_eq⟩
  have h8_eq : 2 ^ (3 * (r₂ - r₁)) = 8 ^ (r₂ - r₁) := by rw [pow_mul]; norm_num
  have hM1_prod : 2 ^ M₁ = 2 ^ M₂ * 8 ^ (r₂ - r₁) := by rw [hM1_eq, pow_add, h8_eq]
  have hm1_nat : 56 * 2 ^ ((3 * K) / 2) * m₁ < 2 ^ M₂ * 8 ^ (r₂ - r₁) := by rwa [← hM1_prod]
  let W := 56 * 2 ^ ((3 * K) / 2)
  refine ⟨fun hA12 => ?_, fun hA21 => ?_⟩
  · let z := u₁ - (3 : ℤ) ^ (A₂ - A₁) * u₂
    have hz_eq : (3 : ℤ) ^ A₁ * z = (3 : ℤ) ^ (a₁ + 1) * s₁ - (3 : ℤ) ^ (a₂ + 1) * s₂ := by
      have h1 : (3 : ℤ) ^ A₁ * u₁ = (3 : ℤ) ^ (a₁ + 1) * s₁ := by
        dsimp [A₁]; rw [pow_add, mul_assoc, hu1_eq]
      have h2 : (3 : ℤ) ^ A₁ * ((3 : ℤ) ^ (A₂ - A₁) * u₂) = (3 : ℤ) ^ (a₂ + 1) * s₂ := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hA12]
        dsimp [A₂]; rw [pow_add, mul_assoc, hu2_eq]
      dsimp [z]; rw [mul_sub, h1, h2]
    have h2M2_le := hcancel_2M2 A₁ z hz_eq
    have hz_tri : |z| ≤ (m₁ : ℤ) + (3 : ℤ) ^ (A₂ - A₁) * (m₂ : ℤ) := by
      dsimp [z]
      calc |u₁ - (3 : ℤ) ^ (A₂ - A₁) * u₂| ≤ |u₁| + |(3 : ℤ) ^ (A₂ - A₁) * u₂| := abs_sub _ _
        _ = |u₁| + (3 : ℤ) ^ (A₂ - A₁) * |u₂| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (A₂ - A₁))]
        _ = (m₁ : ℤ) + (3 : ℤ) ^ (A₂ - A₁) * (m₂ : ℤ) := by rw [hu1_abs, hu2_abs]
    have hnat_sum : 2 ^ M₂ ≤ m₁ + 3 ^ (A₂ - A₁) * m₂ := by exact_mod_cast h2M2_le.trans hz_tri
    have hmul_W : W * 2 ^ M₂ ≤ W * m₁ + 3 ^ (A₂ - A₁) * (W * m₂) := by
      calc W * 2 ^ M₂ ≤ W * (m₁ + 3 ^ (A₂ - A₁) * m₂) := Nat.mul_le_mul_left W hnat_sum
        _ = W * m₁ + 3 ^ (A₂ - A₁) * (W * m₂) := by ring
    have hlt_factor : W * 2 ^ M₂ < (8 ^ (r₂ - r₁) + 3 ^ (A₂ - A₁)) * 2 ^ M₂ := by
      have hm2' : 3 ^ (A₂ - A₁) * (W * m₂) < 3 ^ (A₂ - A₁) * 2 ^ M₂ :=
        Nat.mul_lt_mul_of_pos_left hm2_cap (pow_pos (by decide) _)
      calc W * 2 ^ M₂ ≤ W * m₁ + 3 ^ (A₂ - A₁) * (W * m₂) := hmul_W
        _ < 2 ^ M₂ * 8 ^ (r₂ - r₁) + 3 ^ (A₂ - A₁) * 2 ^ M₂ := Nat.add_lt_add hm1_nat hm2'
        _ = (8 ^ (r₂ - r₁) + 3 ^ (A₂ - A₁)) * 2 ^ M₂ := by ring
    have hW_lt := Nat.lt_of_mul_lt_mul_right hlt_factor
    exact ⟨hW_lt, fun h8 => by dsimp [W] at hW_lt; omega⟩
  · let z := (3 : ℤ) ^ (A₁ - A₂) * u₁ - u₂
    have hz_eq : (3 : ℤ) ^ A₂ * z = (3 : ℤ) ^ (a₁ + 1) * s₁ - (3 : ℤ) ^ (a₂ + 1) * s₂ := by
      have h1 : (3 : ℤ) ^ A₂ * ((3 : ℤ) ^ (A₁ - A₂) * u₁) = (3 : ℤ) ^ (a₁ + 1) * s₁ := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hA21.le]
        dsimp [A₁]; rw [pow_add, mul_assoc, hu1_eq]
      have h2 : (3 : ℤ) ^ A₂ * u₂ = (3 : ℤ) ^ (a₂ + 1) * s₂ := by
        dsimp [A₂]; rw [pow_add, mul_assoc, hu2_eq]
      dsimp [z]; rw [mul_sub, h1, h2]
    have h2M2_le := hcancel_2M2 A₂ z hz_eq
    have hz_tri : |z| ≤ (3 : ℤ) ^ (A₁ - A₂) * (m₁ : ℤ) + (m₂ : ℤ) := by
      dsimp [z]
      calc |(3 : ℤ) ^ (A₁ - A₂) * u₁ - u₂| ≤ |(3 : ℤ) ^ (A₁ - A₂) * u₁| + |u₂| := abs_sub _ _
        _ = (3 : ℤ) ^ (A₁ - A₂) * |u₁| + |u₂| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (A₁ - A₂))]
        _ = (3 : ℤ) ^ (A₁ - A₂) * (m₁ : ℤ) + (m₂ : ℤ) := by rw [hu1_abs, hu2_abs]
    have h2M2_nat : 2 ^ M₂ ≤ 3 ^ (A₁ - A₂) * m₁ + m₂ := by exact_mod_cast h2M2_le.trans hz_tri
    have hmul_56 : W * 2 ^ M₂ ≤ 3 ^ (A₁ - A₂) * (W * m₁) + W * m₂ := by
      calc W * 2 ^ M₂ ≤ W * (3 ^ (A₁ - A₂) * m₁ + m₂) := Nat.mul_le_mul_left W h2M2_nat
        _ = 3 ^ (A₁ - A₂) * (W * m₁) + W * m₂ := by ring
    have hm1' : 3 ^ (A₁ - A₂) * (W * m₁) < 3 ^ (A₁ - A₂) * (2 ^ M₂ * 8 ^ (r₂ - r₁)) :=
      Nat.mul_lt_mul_of_pos_left hm1_nat (pow_pos (by decide) _)
    have h56_lt : W * 2 ^ M₂ < (3 ^ (A₁ - A₂) * 8 ^ (r₂ - r₁) + 1) * 2 ^ M₂ := by
      calc W * 2 ^ M₂ ≤ 3 ^ (A₁ - A₂) * (W * m₁) + W * m₂ := hmul_56
        _ < 3 ^ (A₁ - A₂) * (2 ^ M₂ * 8 ^ (r₂ - r₁)) + 2 ^ M₂ := Nat.add_lt_add hm1' hm2_cap
        _ = (3 ^ (A₁ - A₂) * 8 ^ (r₂ - r₁) + 1) * 2 ^ M₂ := by ring
    have h56_fac := Nat.lt_of_mul_lt_mul_right h56_lt
    have hpow2_ge1 : 1 ≤ 2 ^ ((3 * K) / 2) := Nat.one_le_pow _ 2 (by decide)
    dsimp [W] at h56_fac; omega

/-! ## 3. Zero-Fourier Pure Positive-Integer `{2, 3}` Bridge 1 Reductions -/

/-- **Pure Positive-Integer `{2, 3}` Sub-Logarithmic Approximation Bound (`Track 37A`):**
Zero-Fourier, zero-`ZMod`, zero-transfer-matrix positive-integer inequality sufficient for
`PostBurnInSubLogCorridorPinch` (`cellTV = O(L⁻¹)`, `w1Dist = O(L⁻¹)`, `K^(-3/2 - η)`). -/
def TwoThreeSubLogConvergentBound : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ M A m_s q : ℕ, L / 2 ≤ M → M ≤ L → A ≤ 2 * L →
      1 ≤ m_s → m_s % 3 ≠ 0 → 1 ≤ q →
      56 * 2 ^ ((3 * K_eff_burn L) / 2) * m_s < 2 ^ M →
      (L : ℤ) ^ 8 ≤ |(3 : ℤ) ^ A * (m_s : ℤ) - (2 : ℤ) ^ M * (q : ℤ)|

/-- **Pure Positive-Integer `{2, 3}` Windowed Convergent Density (`Track 37A`):**
Zero-Fourier windowed density bound on `|(3 : ℤ)^A * m_s - (2 : ℤ)^(L - 3*r) * q| = d`
sufficient for `FractionalBoundedCorridorBudget` and **Sub-Main Threshold A**. -/
noncomputable def TwoThreeWindowedConvergentDensity (ρ : ℝ) (K₀ : ℕ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ d : ℕ, 1 ≤ d → d < R_corridor ρ K₀ L →
      let B := 2 * K₀ + 5
      let J := (L / 6) / B
      ρ * (J : ℝ) ≤ (((Finset.range J).filter (fun j =>
        ∀ i ≤ 2 * K₀ + 3,
          let r := B * j + i
          L / (12 * K_corridor ρ K₀) + 1 ≤ r ∧
          ∀ A m_s q : ℕ, A ≤ 2 * L → 1 ≤ m_s → m_s % 3 ≠ 0 → 1 ≤ q →
            56 * 2 ^ ((3 * K₀) / 2) * m_s < 2 ^ (L - 3 * r) →
            |(3 : ℤ) ^ A * (m_s : ℤ) - (2 : ℤ) ^ (L - 3 * r) * (q : ℤ)| ≠ (d : ℤ))).card : ℝ)

private lemma cenv_stubborn_A_le_two_L {L r a : ℕ} (_hrL : 3 * r ≤ L) (hr6 : r ≤ L / 6)
    (ha : a ≤ 3 * r) (hL2 : 2 ≤ L) {s : ℤ} (hs : s ≠ 0)
    (hbox : 160 * |s| ≤ (2 : ℤ) ^ (L - 3 * r)) :
    a + 1 + padicValNat 3 s.natAbs ≤ 2 * L := by
  have hv_le_L : padicValNat 3 s.natAbs ≤ L := by
    have h2pow : 2 ^ padicValNat 3 s.natAbs ≤ 2 ^ L := by
      have h23 : 2 ^ padicValNat 3 s.natAbs ≤ 3 ^ padicValNat 3 s.natAbs :=
        Nat.pow_le_pow_left (by decide) _
      have h3le_s : 3 ^ padicValNat 3 s.natAbs ≤ s.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hs) (cenv_three_pow_padicValNat_dvd_nat (Int.natAbs_ne_zero.mpr hs))
      have hs_le_2M : s.natAbs ≤ 2 ^ (L - 3 * r) := by
        have hboxN : 160 * s.natAbs ≤ 2 ^ (L - 3 * r) := by
          have : 160 * (s.natAbs : ℤ) ≤ (2 : ℤ) ^ (L - 3 * r) := by rw [Int.natCast_natAbs s]; exact hbox
          exact_mod_cast this
        omega
      exact le_trans h23 (le_trans h3le_s (le_trans hs_le_2M (Nat.pow_le_pow_right (by decide) (Nat.sub_le L _))))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow
  omega

/-- **Zero-Fourier Pure `{2, 3}` Closure of Bridge 1:**
`TwoThreeSubLogConvergentBound` implies `PostBurnInSubLogCorridorPinch` (`cellTV = O(L⁻¹)`,
`w1Dist = O(L⁻¹)`, Post-Meander `K^(-3/2 - η)`), and `TwoThreeWindowedConvergentDensity`
implies `FractionalBoundedCorridorBudget` (**Sub-Main Threshold A**). -/
theorem pure_two_three_convergent_bounds_close_bridge1 :
    (TwoThreeSubLogConvergentBound →
      PostBurnInSubLogCorridorPinch ∧
      ∃ C_poly : ℝ, 0 < C_poly ∧
        (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
              (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) ∧
    (∀ {ρ : ℝ} {K₀ : ℕ}, TwoThreeWindowedConvergentDensity ρ K₀ →
      FractionalBoundedCorridorBudget ρ K₀ (R_corridor ρ K₀) ∧
      ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
        (∀ L : ℕ, 1 ≤ L → cellTV (a_corridor ρ K₀ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
          let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ)))) := by
  refine ⟨?_, ?_⟩
  · intro ⟨L₀, hL0⟩
    have hpinch : PostBurnInSubLogCorridorPinch := by
      refine ⟨max L₀ 164, fun L hL ξ hξ hdist r hr_burn hr6 a ha hstub => ?_⟩
      have hL0' : L₀ ≤ L := le_trans (le_max_left _ _) hL
      have hL164 : 164 ≤ L := le_trans (le_max_right _ _) hL
      have hrL : 3 * r ≤ L := by omega
      have hburn_clr := r_burn_clears_lowpass_q_zero hL164 hr_burn hr6 hdist
      have hlock := post_burnin_cushioned_q_nonzero_and_s_lower_bound hrL ξ hξ hburn_clr.1 hburn_clr.2 hstub.1
      let s := srem (L - 3 * r) (proj3Residue L ξ r a)
      rcases hlock.2.1 with ⟨q₀, hcong⟩
      by_contra hnot
      have hcap := corridorQ_le_box_squared_and_cofactor_cap hlock.1 hstub.2.1
      have hcof := hcap.2.2.2.2.2.1 (K_eff_burn L) (lt_of_not_ge hnot)
      have hsign := cenv_corridor_abs_diff_eq_circDist hrL ξ hburn_clr.1 hstub.1 rfl hlock.1 hcong
      have hA_hi := cenv_stubborn_A_le_two_L hrL hr6 ha (by omega) hlock.1 hstub.2.1
      have h23 := hL0 L hL0' (L - 3 * r) (a + 1 + padicValNat 3 s.natAbs) (cofactor3 s.natAbs) q₀.natAbs
        (by omega) (Nat.sub_le L _) hA_hi hcap.1 hcap.2.1 hsign.1 hcof
      have hcd_geN : L ^ 8 ≤ circDist L ξ := by exact_mod_cast (h23.trans_eq hsign.2)
      omega
    exact ⟨hpinch, post_burnin_sublog_corridor_closes_poly_bridge1 hpinch⟩
  · intro ρ K₀ ⟨hρ_pos, hρ_le, L₀, hL0⟩
    have hKc4 : 4 ≤ K_corridor ρ K₀ := by
      unfold K_corridor
      have hk0 : (5 : ℝ) ≤ ((2 * K₀ + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 2 * K₀ + 5)
      have hnum : (36 : ℝ) * 5 * 303753 ≤ 36 * ((2 * K₀ + 5 : ℕ) : ℝ) * 303753 := by nlinarith
      have hle_div := le_div_self (by positivity : 0 ≤ 36 * ((2 * K₀ + 5 : ℕ) : ℝ) * 303753) hρ_pos hρ_le
      have hceilR : (4 : ℝ) ≤ ((Nat.ceil ((36 * ((2 * K₀ + 5 : ℕ) : ℝ) * 303753) / ρ) : ℕ) : ℝ) :=
        le_trans (by linarith) (Nat.le_ceil _)
      have hceilN : 4 ≤ Nat.ceil ((36 * ((2 * K₀ + 5 : ℕ) : ℝ) * 303753) / ρ) := by exact_mod_cast hceilR
      omega
    have hbud : FractionalBoundedCorridorBudget ρ K₀ (R_corridor ρ K₀) := by
      refine ⟨hρ_pos, hρ_le, max L₀ 2, fun L hL ξ hξ hdist => ?_⟩
      have hL0' : L₀ ≤ L := le_trans (le_max_left _ _) hL
      have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hL
      let d := circDist L ξ
      have hd1 : 1 ≤ d := by
        dsimp [d]; unfold circDist
        have hval_pos : 0 < ξ.val := by
          by_contra h0
          apply hξ
          rw [← ZMod.natCast_zmod_val ξ, show ξ.val = 0 by omega, Nat.cast_zero]
        have hlt := ξ.val_lt
        exact Nat.le_min.mpr ⟨hval_pos, by omega⟩
      have hgood_d := hL0 L hL0' d hd1 hdist
      let B := 2 * K₀ + 5
      let J := (L / 6) / B
      have hsub : ((Finset.range J).filter (fun j =>
            ∀ i ≤ 2 * K₀ + 3,
              let r := B * j + i
              L / (12 * K_corridor ρ K₀) + 1 ≤ r ∧
              ∀ A m_s q : ℕ, A ≤ 2 * L → 1 ≤ m_s → m_s % 3 ≠ 0 → 1 ≤ q →
                56 * 2 ^ ((3 * K₀) / 2) * m_s < 2 ^ (L - 3 * r) →
                |(3 : ℤ) ^ A * (m_s : ℤ) - (2 : ℤ) ^ (L - 3 * r) * (q : ℤ)| ≠ (d : ℤ))).card ≤
          ((Finset.range J).filter (fun j =>
            ∀ i ≤ 2 * K₀ + 3, IsCorridorBoundedSlice L ξ K₀ (B * j + i))).card := by
        refine Finset.card_le_card (fun j hj => ?_)
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨hj.1, fun i hi a ha hstub => ?_⟩
        let r := B * j + i
        have hr_info := hj.2 i hi
        have hBJ : B * J ≤ L / 6 := by dsimp [J]; rw [Nat.mul_comm B]; exact Nat.div_mul_le_self _ _
        have hj_lt : j < J := Finset.mem_range.mp hj.1
        have hr6 : r ≤ L / 6 := by
          have hiB : i + 1 ≤ B := by dsimp [B]; omega
          have hBj : B * j + B = B * (j + 1) := by ring
          have h3 : B * (j + 1) ≤ B * J := Nat.mul_le_mul_left B (by omega)
          dsimp [r]
          omega
        have hrL : 3 * r ≤ L := by omega
        have hdiv_le : L / (4 * K_corridor ρ K₀) ≤ 3 * r + 8 := by
          have h12 : L / (12 * K_corridor ρ K₀) * (12 * K_corridor ρ K₀) + L % (12 * K_corridor ρ K₀) = L := by
            rw [mul_comm]; exact Nat.div_add_mod L (12 * K_corridor ρ K₀)
          have hmod : L % (12 * K_corridor ρ K₀) < 12 * K_corridor ρ K₀ :=
            Nat.mod_lt L (by positivity)
          have hmul4 : L < (3 * (L / (12 * K_corridor ρ K₀) + 1) + 8 + 1) * (4 * K_corridor ρ K₀) := by nlinarith
          have hlt_q : L / (4 * K_corridor ρ K₀) < 3 * (L / (12 * K_corridor ρ K₀) + 1) + 8 + 1 :=
            (Nat.div_lt_iff_lt_mul (by positivity)).mpr hmul4
          have hr_lo := hr_info.1
          omega
        have hburn : circDist L ξ ≤ 2 ^ (3 * r + 8) :=
          le_trans (le_of_lt hdist) (Nat.pow_le_pow_right (by decide) hdiv_le)
        have hdist_r : 2 * circDist L ξ ≤ 2 ^ (L - 3 * r) := by
          have hLdiv : L / (4 * K_corridor ρ K₀) ≤ L / 16 :=
            Nat.div_le_div_left (by omega : 16 ≤ 4 * K_corridor ρ K₀) (by decide)
          have hexp : L / (4 * K_corridor ρ K₀) + 1 ≤ L - 3 * r := by omega
          calc 2 * circDist L ξ ≤ 2 * 2 ^ (L / (4 * K_corridor ρ K₀)) := Nat.mul_le_mul_left 2 hdist.le
            _ = 2 ^ (L / (4 * K_corridor ρ K₀) + 1) := by rw [pow_succ']
            _ ≤ 2 ^ (L - 3 * r) := Nat.pow_le_pow_right (by decide) hexp
        have hlock := post_burnin_cushioned_q_nonzero_and_s_lower_bound hrL ξ hξ hburn hdist_r hstub.1
        let s := srem (L - 3 * r) (proj3Residue L ξ r a)
        rcases hlock.2.1 with ⟨q₀, hcong⟩
        by_contra hnot
        have hcap := corridorQ_le_box_squared_and_cofactor_cap hlock.1 hstub.2.1
        have hcof := hcap.2.2.2.2.2.1 K₀ (lt_of_not_ge hnot)
        have hsign := cenv_corridor_abs_diff_eq_circDist hrL ξ hburn hstub.1 rfl hlock.1 hcong
        have hA_hi := cenv_stubborn_A_le_two_L hrL hr6 ha hL2 hlock.1 hstub.2.1
        exact hr_info.2 (a + 1 + padicValNat 3 s.natAbs) (cofactor3 s.natAbs) q₀.natAbs
          hA_hi hcap.1 hcap.2.1 hsign.1 hcof hsign.2
      exact le_trans hgood_d (Nat.cast_le.mpr hsub)
    exact ⟨hbud, fractional_bounded_corridor_closes_threshold_a hbud⟩

end CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore

-- APAF Bioinformatics | CorridorEnvelopeDecayAndPureDiophantineCore.lean | Approved | 2026-12-12
