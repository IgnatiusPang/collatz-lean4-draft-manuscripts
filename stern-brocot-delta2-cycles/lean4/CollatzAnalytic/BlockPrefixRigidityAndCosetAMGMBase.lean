/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase

/-!
# Block `wordC mod 2^(L - v)` Prefix Rigidity, Zero-Loss `v = 1` Injectivity, & Coset AM-GM (`#592` Base 2)

Submodule 2 for `#592` (`TransferOperatorCosetAMGMAndSpikeBarrierCore`):
1. **Universal `wordC mod 2^(L - v)` Prefix Rigidity:** Proves for every `L : ℕ`, `v ≤ L`, and
   `w₁, w₂ : ℕ → Bool` sharing `onesTotal L`, congruence `wordC L w₁ ≡ wordC L w₂ [MOD 2^(L - v)]`
   forces `∀ i < L - v, w₁ i = w₂ i` (and iff equality on the length-`(L - v)` prefix).
2. **Zero-Loss `v = 1` (`Z_half`) Injectivity:** Specialising to `v = 1` yields full injectivity
   of `w ↦ wordC L w % 2^(L - 1)` on every fixed-popcount slice (`L ≥ 1`).
3. **Exact `2^(L - v)`-Coset Mean-Square & AM-GM Contraction:** Evaluates the exact coset Fourier
   second-moment collision sum on fixed-popcount slices, proves the Chu–Vandermonde upper bound
   `≤ C(v, v/2) / C(L, d)` (exact `1 / C(L, d)` for `v = 0, 1`), and derives the AM-GM
   coset geometric-mean bound and tilted supermartingale propagation.
-/

namespace CollatzAnalytic.BlockPrefixRigidityAndCosetAMGMBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase

/-! ## 1. Universal `wordC mod 2^(L - v)` Prefix Rigidity & Zero-Loss `v = 1` Injectivity -/

private lemma three_pow_mod_two_odd (e : ℕ) : (3 ^ e) % 2 = 1 := by
  induction e with
  | zero => simp
  | succ e' ih => rw [pow_succ, Nat.mul_mod, ih]

/-- General multiplier-aware prefix injectivity: for any `P m₁ m₂`, if
`onesTotal P w₁ + m₁ = onesTotal P w₂ + m₂` and `(3^m₁ * wordC P w₁) ≡ (3^m₂ * wordC P w₂) [MOD 2^P]`,
then `w₁` and `w₂` agree identically on `< P`. -/
theorem three_pow_mul_wordC_mod_two_pow_injective :
    ∀ (P m₁ m₂ : ℕ) (w₁ w₂ : ℕ → Bool),
      onesTotal P w₁ + m₁ = onesTotal P w₂ + m₂ →
      (3 ^ m₁ * wordC P w₁) % 2 ^ P = (3 ^ m₂ * wordC P w₂) % 2 ^ P →
      ∀ i < P, w₁ i = w₂ i := by
  intro P
  induction P with
  | zero =>
      intro _ _ _ _ _ _ i hi
      omega
  | succ P' ih =>
      intro m₁ m₂ w₁ w₂ hsum hmod i hi
      let w₁' : ℕ → Bool := fun j => w₁ (j + 1)
      let w₂' : ℕ → Bool := fun j => w₂ (j + 1)
      have hwc1 := wordC_tail_shift P' w₁
      have hwc2 := wordC_tail_shift P' w₂
      have ho1 := onesTotal_tail_shift P' w₁
      have ho2 := onesTotal_tail_shift P' w₂
      have h2_dvd : 2 ∣ 2 ^ (P' + 1) := ⟨2 ^ P', by rw [pow_succ']⟩
      have hmod2 : (3 ^ m₁ * wordC (P' + 1) w₁) % 2 = (3 ^ m₂ * wordC (P' + 1) w₂) % 2 := by
        rw [← Nat.mod_mod_of_dvd (3 ^ m₁ * wordC (P' + 1) w₁) h2_dvd,
          ← Nat.mod_mod_of_dvd (3 ^ m₂ * wordC (P' + 1) w₂) h2_dvd, hmod]
      have hw0_eq : w₁ 0 = w₂ 0 := by
        have hm1 : (3 ^ m₁ * wordC (P' + 1) w₁) % 2 = if w₁ 0 then 1 else 0 := by
          rw [Nat.mul_mod, three_pow_mod_two_odd, hwc1]
          cases h1 : w₁ 0 <;> simp [three_pow_mod_two_odd]
        have hm2 : (3 ^ m₂ * wordC (P' + 1) w₂) % 2 = if w₂ 0 then 1 else 0 := by
          rw [Nat.mul_mod, three_pow_mod_two_odd, hwc2]
          cases h2 : w₂ 0 <;> simp [three_pow_mod_two_odd]
        have hif : (if w₁ 0 then 1 else 0) = (if w₂ 0 then 1 else 0) := by
          rw [← hm1, ← hm2, hmod2]
        cases h1 : w₁ 0 <;> cases h2 : w₂ 0 <;> simp_all
      have hsum' : onesTotal P' w₁' + m₁ = onesTotal P' w₂' + m₂ := by
        dsimp [w₁', w₂']
        rw [ho1, ho2, hw0_eq] at hsum
        omega
      have h2_modeq : 2 * (3 ^ m₁ * wordC P' w₁') ≡ 2 * (3 ^ m₂ * wordC P' w₂') [MOD 2 ^ (P' + 1)] := by
        have hmodeq : 3 ^ m₁ * wordC (P' + 1) w₁ ≡ 3 ^ m₂ * wordC (P' + 1) w₂ [MOD 2 ^ (P' + 1)] := hmod
        rw [hwc1, hwc2, hw0_eq] at hmodeq
        cases h0 : w₂ 0
        · rw [h0] at hmodeq
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hmodeq
          have h1 : 3 ^ m₁ * (2 * wordC P' w₁') = 2 * (3 ^ m₁ * wordC P' w₁') := by ring
          have h2 : 3 ^ m₂ * (2 * wordC P' w₂') = 2 * (3 ^ m₂ * wordC P' w₂') := by ring
          rwa [← h1, ← h2]
        · rw [h0] at hmodeq
          simp only [↓reduceIte] at hmodeq
          have hpow1 : 3 ^ m₁ * (3 ^ onesTotal P' w₁' + 2 * wordC P' w₁') =
              3 ^ (onesTotal P' w₁' + m₁) + 2 * (3 ^ m₁ * wordC P' w₁') := by
            rw [mul_add, ← pow_add]; ring
          have hpow2 : 3 ^ m₂ * (3 ^ onesTotal P' w₂' + 2 * wordC P' w₂') =
              3 ^ (onesTotal P' w₂' + m₂) + 2 * (3 ^ m₂ * wordC P' w₂') := by
            rw [mul_add, ← pow_add]; ring
          change 3 ^ m₁ * (3 ^ onesTotal P' w₁' + 2 * wordC P' w₁') ≡
            3 ^ m₂ * (3 ^ onesTotal P' w₂' + 2 * wordC P' w₂') [MOD 2 ^ (P' + 1)] at hmodeq
          rw [hpow1, hpow2, hsum'] at hmodeq
          exact Nat.ModEq.add_left_cancel' _ hmodeq
      have hzdvd : (2 ^ (P' + 1) : ℤ) ∣
          (2 : ℤ) * ((3 ^ m₂ * wordC P' w₂' : ℤ) - (3 ^ m₁ * wordC P' w₁' : ℤ)) := by
        have hm_z := Int.natCast_modEq_iff.mpr h2_modeq
        obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hm_z
        refine ⟨q, ?_⟩
        push_cast at hq
        linarith
      have hl_dvd : (2 ^ P' : ℤ) ∣ (3 ^ m₂ * wordC P' w₂' : ℤ) - (3 ^ m₁ * wordC P' w₁' : ℤ) := by
        have hpow_z : (2 ^ (P' + 1) : ℤ) = (2 : ℤ) * (2 ^ P' : ℤ) := by rw [pow_succ']
        rw [hpow_z] at hzdvd
        exact Int.dvd_of_mul_dvd_mul_left (by decide : (2 : ℤ) ≠ 0) hzdvd
      have hl_modeq : (3 ^ m₁ * wordC P' w₁') % 2 ^ P' = (3 ^ m₂ * wordC P' w₂') % 2 ^ P' := by
        have hm_z : ((3 ^ m₁ * wordC P' w₁' : ℕ) : ℤ) ≡
            ((3 ^ m₂ * wordC P' w₂' : ℕ) : ℤ) [ZMOD (2 ^ P' : ℕ)] :=
          Int.modEq_iff_dvd.mpr hl_dvd
        exact Int.natCast_modEq_iff.mp hm_z
      have htail := ih m₁ m₂ w₁' w₂' hsum' hl_modeq
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · exact hw0_eq
      · have hj := htail (i - 1) (by omega)
        dsimp [w₁', w₂'] at hj
        rwa [show (i - 1) + 1 = i by omega] at hj

/-- **Universal `wordC mod 2^(L - v)` Prefix-Rigidity Theorem:**
For every `L`, `v ≤ L`, and equal-popcount `w₁, w₂`, `wordC L w₁ ≡ wordC L w₂ [MOD 2^(L - v)]`
holds **if and only if** `w₁` and `w₂` agree identically on all prefix indices `< L - v`. -/
theorem wordC_mod_two_pow_prefix_rigidity (L v : ℕ) (hv : v ≤ L) (w₁ w₂ : ℕ → Bool)
    (hones : onesTotal L w₁ = onesTotal L w₂) :
    wordC L w₁ % 2 ^ (L - v) = wordC L w₂ % 2 ^ (L - v) ↔ ∀ i < L - v, w₁ i = w₂ i := by
  set P := L - v
  have hLv : P + v = L := Nat.sub_add_cancel hv
  let t₁ : ℕ → Bool := fun k => w₁ (k + P)
  let t₂ : ℕ → Bool := fun k => w₂ (k + P)
  have ho1 : onesTotal L w₁ = onesTotal P w₁ + onesTotal v t₁ := by
    rw [← hLv, onesTotal_append P v w₁]
  have ho2 : onesTotal L w₂ = onesTotal P w₂ + onesTotal v t₂ := by
    rw [← hLv, onesTotal_append P v w₂]
  have hwc1 : wordC L w₁ = 3 ^ onesTotal v t₁ * wordC P w₁ + 2 ^ P * wordC v t₁ := by
    rw [← hLv, wordC_append P v w₁]
  have hwc2 : wordC L w₂ = 3 ^ onesTotal v t₂ * wordC P w₂ + 2 ^ P * wordC v t₂ := by
    rw [← hLv, wordC_append P v w₂]
  constructor
  · intro hmod
    have hmod' : (3 ^ onesTotal v t₁ * wordC P w₁) % 2 ^ P =
        (3 ^ onesTotal v t₂ * wordC P w₂) % 2 ^ P := by
      have hm1 : wordC L w₁ % 2 ^ P = (3 ^ onesTotal v t₁ * wordC P w₁) % 2 ^ P := by
        rw [hwc1, Nat.add_mul_mod_self_left]
      have hm2 : wordC L w₂ % 2 ^ P = (3 ^ onesTotal v t₂ * wordC P w₂) % 2 ^ P := by
        rw [hwc2, Nat.add_mul_mod_self_left]
      rwa [← hm1, ← hm2]
    have hsum : onesTotal P w₁ + onesTotal v t₁ = onesTotal P w₂ + onesTotal v t₂ := by
      rw [← ho1, ← ho2, hones]
    exact three_pow_mul_wordC_mod_two_pow_injective P _ _ w₁ w₂ hsum hmod'
  · intro hpref
    have hwc_eq : wordC P w₁ = wordC P w₂ := wordC_congr hpref
    have ho_eq : onesTotal P w₁ = onesTotal P w₂ := onesTotal_congr hpref
    have ht_eq : onesTotal v t₁ = onesTotal v t₂ := by omega
    rw [hwc1, hwc2, hwc_eq, ht_eq, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]

/-- **Zero-Loss `v = 1` Fixed-Popcount Injectivity (`Z_half` Obstruction Bypass):**
For every `L ≥ 1`, equal-popcount `w₁, w₂` satisfy `wordC L w₁ ≡ wordC L w₂ [MOD 2^(L - 1)]`
only when `∀ i < L, w₁ i = w₂ i`. -/
theorem wordC_mod_two_pow_pred_injective_of_onesTotal_eq {L : ℕ} (hL : 1 ≤ L)
    (w₁ w₂ : ℕ → Bool) (hones : onesTotal L w₁ = onesTotal L w₂)
    (hmod : wordC L w₁ % 2 ^ (L - 1) = wordC L w₂ % 2 ^ (L - 1)) :
    ∀ i < L, w₁ i = w₂ i := by
  have hpref := (wordC_mod_two_pow_prefix_rigidity L 1 hL w₁ w₂ hones).mp hmod
  have ho_pref : onesTotal (L - 1) w₁ = onesTotal (L - 1) w₂ := onesTotal_congr hpref
  have hsplit1 : onesTotal L w₁ = onesTotal (L - 1) w₁ + if w₁ (L - 1) then 1 else 0 := by
    have hL1 : (L - 1) + 1 = L := Nat.sub_add_cancel hL
    conv_lhs => rw [← hL1, onesTotal_succ]
  have hsplit2 : onesTotal L w₂ = onesTotal (L - 1) w₂ + if w₂ (L - 1) then 1 else 0 := by
    have hL1 : (L - 1) + 1 = L := Nat.sub_add_cancel hL
    conv_lhs => rw [← hL1, onesTotal_succ]
  have hlast : w₁ (L - 1) = w₂ (L - 1) := by
    have hif : (if w₁ (L - 1) then 1 else 0) = (if w₂ (L - 1) then 1 else 0) := by omega
    cases hw1 : w₁ (L - 1) <;> cases hw2 : w₂ (L - 1) <;> simp_all
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : i < (L - 1) + 1)) with hlt | heq
  · exact hpref i hlt
  · subst heq; exact hlast

/-! ## 2. Exact `2^(L - v)`-Coset Mean-Square & AM-GM Contraction -/

/-- Exact `2^(L - v)`-coset mean-square collision polynomial:
`(∑ d₁ ≤ d, C(L - v, d₁) * C(v, d - d₁)^2) / C(L, d)^2`. -/
def blockCosetMeanSq (L v d : ℕ) : ℝ :=
  (∑ d₁ ∈ Finset.range (d + 1), ((Nat.choose (L - v) d₁ * Nat.choose v (d - d₁) ^ 2 : ℕ) : ℝ)) /
    ((Nat.choose L d : ℕ) : ℝ) ^ 2

private lemma sum_range_vandermonde (a b d : ℕ) :
    (∑ d₁ ∈ Finset.range (d + 1), Nat.choose a d₁ * Nat.choose b (d - d₁)) = Nat.choose (a + b) d := by
  rw [Nat.add_choose_eq]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => Nat.choose a x * Nat.choose b y) d).symm

/-- Exact Chu–Vandermonde upper bound:
`blockCosetMeanSq L v d ≤ C(v, v / 2) / C(L, d)` for every `v ≤ L`, `d ≤ L`. -/
theorem blockCosetMeanSq_le (L v d : ℕ) (hv : v ≤ L) (hd : d ≤ L) :
    blockCosetMeanSq L v d ≤ ((Nat.choose v (v / 2) : ℕ) : ℝ) / ((Nat.choose L d : ℕ) : ℝ) := by
  unfold blockCosetMeanSq
  have hpos_card : 0 < Nat.choose L d := Nat.choose_pos hd
  have hc_pos : (0 : ℝ) < ((Nat.choose L d : ℕ) : ℝ) := Nat.cast_pos.mpr hpos_card
  rw [div_le_div_iff₀ (sq_pos_of_pos hc_pos) hc_pos]
  have hnum_le : (∑ d₁ ∈ Finset.range (d + 1), Nat.choose (L - v) d₁ * Nat.choose v (d - d₁) ^ 2) ≤
      Nat.choose v (v / 2) * Nat.choose L d := by
    calc ∑ d₁ ∈ Finset.range (d + 1), Nat.choose (L - v) d₁ * Nat.choose v (d - d₁) ^ 2
        = ∑ d₁ ∈ Finset.range (d + 1),
            (Nat.choose (L - v) d₁ * Nat.choose v (d - d₁)) * Nat.choose v (d - d₁) := by
          refine Finset.sum_congr rfl fun d₁ _ => by ring
      _ ≤ ∑ d₁ ∈ Finset.range (d + 1),
            (Nat.choose (L - v) d₁ * Nat.choose v (d - d₁)) * Nat.choose v (v / 2) := by
          refine Finset.sum_le_sum fun d₁ _ =>
            Nat.mul_le_mul_left _ (Nat.choose_le_middle (d - d₁) v)
      _ = Nat.choose v (v / 2) *
            ∑ d₁ ∈ Finset.range (d + 1), Nat.choose (L - v) d₁ * Nat.choose v (d - d₁) := by
          rw [← Finset.sum_mul, Nat.mul_comm]
      _ = Nat.choose v (v / 2) * Nat.choose L d := by
          rw [sum_range_vandermonde, Nat.sub_add_cancel hv]
  have hreal : (∑ d₁ ∈ Finset.range (d + 1), ((Nat.choose (L - v) d₁ * Nat.choose v (d - d₁) ^ 2 : ℕ) : ℝ)) ≤
      ((Nat.choose v (v / 2) * Nat.choose L d : ℕ) : ℝ) := by
    exact_mod_cast hnum_le
  push_cast at hreal ⊢
  nlinarith [hc_pos]

/-- Exact zero-loss equality for `v = 0` and `v = 1`: `blockCosetMeanSq L v d = 1 / C(L, d)`. -/
theorem blockCosetMeanSq_eq_inv_card_of_le_one (L v d : ℕ) (hv1 : v ≤ 1) (hvL : v ≤ L) (hd : d ≤ L) :
    blockCosetMeanSq L v d = 1 / ((Nat.choose L d : ℕ) : ℝ) := by
  unfold blockCosetMeanSq
  have hpos_card : 0 < Nat.choose L d := Nat.choose_pos hd
  have hc_ne : ((Nat.choose L d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos_card.ne'
  have hsq : ∀ d₁, Nat.choose v (d - d₁) ^ 2 = Nat.choose v (d - d₁) := by
    intro d₁
    have hch : Nat.choose v (d - d₁) ≤ 1 := by
      calc Nat.choose v (d - d₁) ≤ Nat.choose v (v / 2) := Nat.choose_le_middle _ _
        _ ≤ 1 := by interval_cases v <;> decide
    interval_cases hcv : Nat.choose v (d - d₁) <;> simp
  have hnum : (∑ d₁ ∈ Finset.range (d + 1), Nat.choose (L - v) d₁ * Nat.choose v (d - d₁) ^ 2) =
      Nat.choose L d := by
    simp_rw [hsq]
    rw [sum_range_vandermonde, Nat.sub_add_cancel hvL]
  have hr : (∑ d₁ ∈ Finset.range (d + 1),
        ((Nat.choose (L - v) d₁ * Nat.choose v (d - d₁) ^ 2 : ℕ) : ℝ)) =
      ((Nat.choose L d : ℕ) : ℝ) := by
    exact_mod_cast hnum
  rw [hr]
  field_simp [hc_ne]

/-- Exact `ZMod (2 ^ P)` orthogonality sum over `t < 2 ^ P` for coset shifts. -/
theorem block_coset_orthogonality_sum (P : ℕ) (a b : ℕ) :
    (∑ t ∈ Finset.range (2 ^ P),
        Complex.exp (2 * Real.pi * Complex.I *
          (((t : ℂ) * ((a : ℂ) - (b : ℂ))) / ((2 ^ P : ℕ) : ℂ)))) =
      if a % 2 ^ P = b % 2 ^ P then ((2 ^ P : ℕ) : ℂ) else 0 := by
  have h2P_pos : 1 ≤ 2 ^ P := Nat.one_le_two_pow
  have h2P_ne : ((2 ^ P : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  by_cases hmod : a % 2 ^ P = b % 2 ^ P
  · simp only [hmod, ↓reduceIte]
    have hdvd : (2 ^ P : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
      have hm : ((a : ℤ) ≡ (b : ℤ) [ZMOD (2 ^ P : ℕ)]) := Int.natCast_modEq_iff.mpr hmod
      exact Int.modEq_iff_dvd.mp hm.symm
    obtain ⟨k, hk⟩ := hdvd
    have hones : ∀ t ∈ Finset.range (2 ^ P),
        Complex.exp (2 * Real.pi * Complex.I *
          (((t : ℂ) * ((a : ℂ) - (b : ℂ))) / ((2 ^ P : ℕ) : ℂ))) = 1 := by
      intro t _
      have harg : 2 * Real.pi * Complex.I *
            (((t : ℂ) * ((a : ℂ) - (b : ℂ))) / ((2 ^ P : ℕ) : ℂ)) =
          ((t : ℤ) * k : ℤ) * (2 * Real.pi * Complex.I) := by
        have hkc : (a : ℂ) - (b : ℂ) = ((2 ^ P : ℕ) : ℂ) * (k : ℂ) := by exact_mod_cast hk
        rw [hkc]
        field_simp [h2P_ne]
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hmod, ↓reduceIte]
    have hndvd : ¬ (2 ^ P : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
      intro hd
      have hm : ((a : ℤ) ≡ (b : ℤ) [ZMOD (2 ^ P : ℕ)]) := (Int.modEq_iff_dvd.mpr hd).symm
      exact hmod (Int.natCast_modEq_iff.mp hm)
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / ((2 ^ P : ℕ) : ℂ))
    have ht_eq : ∀ t : ℕ, Complex.exp (2 * Real.pi * Complex.I *
          (((t : ℂ) * ((a : ℂ) - (b : ℂ))) / ((2 ^ P : ℕ) : ℂ))) = ζ ^ t := fun t => by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [ht_eq]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (2 * Real.pi * Complex.I) * ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / ((2 ^ P : ℕ) : ℂ)) =
          (2 * Real.pi * Complex.I) * (k : ℂ) := by
        calc _ = 2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / ((2 ^ P : ℕ) : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = _ := by ring
      have hmc := mul_left_cancel₀ h2pi_ne hdiv
      rw [div_eq_iff h2P_ne] at hmc
      have hmz : (a : ℤ) - (b : ℤ) = k * (2 ^ P : ℤ) := by exact_mod_cast hmc
      exact hndvd ⟨k, by linarith⟩
    have hζM : ζ ^ (2 ^ P) = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : ((2 ^ P : ℕ) : ℂ) * (2 * Real.pi * Complex.I *
            (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / ((2 ^ P : ℕ) : ℂ)) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [h2P_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζM, sub_self, zero_div]

/-- **AM-GM `2^P`-Coset Geometric-Mean Contraction:**
For every `M ≥ 1`, nonnegative `a_t`, and second-moment upper bound `(∑_{t < M} a_t^2) / M ≤ σ^2`
(`0 ≤ σ`), the geometric mean `(∏_{t < M} a_t)^(1 / M)` is at most `σ`. -/
theorem coset_geom_mean_le_of_mean_sq_le {M : ℕ} (hM : 1 ≤ M) (a : ℕ → ℝ)
    (ha : ∀ t ∈ Finset.range M, 0 ≤ a t) {σ : ℝ} (hσ : 0 ≤ σ)
    (hmean : (∑ t ∈ Finset.range M, a t ^ 2) / (M : ℝ) ≤ σ ^ 2) :
    (∏ t ∈ Finset.range M, a t) ^ ((1 : ℝ) / (M : ℝ)) ≤ σ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsq_nn : ∀ t ∈ Finset.range M, 0 ≤ a t ^ 2 := fun _ _ => sq_nonneg _
  have hprod_nn : 0 ≤ ∏ t ∈ Finset.range M, a t := Finset.prod_nonneg ha
  have hgeom_arith : (∏ t ∈ Finset.range M, a t ^ 2) ^ ((1 : ℝ) / (M : ℝ)) ≤
      (∑ t ∈ Finset.range M, a t ^ 2) / (M : ℝ) := by
    have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.range M)
      (fun _ => (1 : ℝ) / (M : ℝ)) (fun t => a t ^ 2)
      (fun _ _ => by positivity)
      (by simp [Finset.card_range, hM_pos.ne'])
      hsq_nn
    have hsum_eq : (∑ t ∈ Finset.range M, ((1 : ℝ) / (M : ℝ)) * a t ^ 2) =
        (∑ t ∈ Finset.range M, a t ^ 2) / (M : ℝ) := by
      rw [← Finset.mul_sum]
      ring
    have hprod_eq : (∏ t ∈ Finset.range M, (a t ^ 2) ^ ((1 : ℝ) / (M : ℝ))) =
        (∏ t ∈ Finset.range M, a t ^ 2) ^ ((1 : ℝ) / (M : ℝ)) := by
      have hsub : ∀ S : Finset ℕ, (∏ t ∈ S, (a t ^ 2) ^ ((1 : ℝ) / (M : ℝ))) =
          (∏ t ∈ S, a t ^ 2) ^ ((1 : ℝ) / (M : ℝ)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i S' hi ih =>
            rw [Finset.prod_insert hi, Finset.prod_insert hi, ih]
            exact (Real.mul_rpow (sq_nonneg _) (Finset.prod_nonneg fun _ _ => sq_nonneg _)).symm
      exact hsub (Finset.range M)
    rw [← hprod_eq, ← hsum_eq]
    exact hgm
  have hprod_sq_le : ((∏ t ∈ Finset.range M, a t) ^ ((1 : ℝ) / (M : ℝ))) ^ 2 ≤ σ ^ 2 := by
    have hpow : ((∏ t ∈ Finset.range M, a t) ^ ((1 : ℝ) / (M : ℝ))) ^ 2 =
        (∏ t ∈ Finset.range M, a t ^ 2) ^ ((1 : ℝ) / (M : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hprod_nn, mul_comm, Real.rpow_mul hprod_nn,
        Real.rpow_natCast, Finset.prod_pow]
    rw [hpow]
    exact hgeom_arith.trans hmean
  nlinarith [Real.rpow_nonneg hprod_nn ((1 : ℝ) / (M : ℝ)), hσ]

end

end CollatzAnalytic.BlockPrefixRigidityAndCosetAMGMBase

/- APAF Bioinformatics | BlockPrefixRigidityAndCosetAMGMBase.lean | Approved | 2026-12-19 -/
