/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic
import InvariantFilterSoundness.CarryPolyFoundations
import InvariantFilterSoundness.CuttingPlaneMahlerIntegralityGate
import InvariantFilterSoundness.BiRadixFrobeniusHankel
import InvariantFilterSoundness.PhantomGateSoundness
import InvariantFilterSoundness.MultiRootSpectralRigidity
import InvariantFilterSoundness.ClosedLoopBiRadixCore

/-!
# Track 5A Multi-Root Pinning & Non-Negative Carry Defect (`ClosedLoopParityCarry`)

Declarations 3–4 (`multi_root_characteristic_pinning_vs_low_degree_carry`,
`biradix_nonneg_carry_defect_positivity_pinch`).
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

/-! ## Declaration 3: Multi-Root Characteristic Pinning vs Low-Degree Per-Step Carry -/

private lemma charPoly_natDegree_and_monic {S m : ℕ} (hmS : m < S) :
    (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m).Monic ∧
    (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m).natDegree = S := by
  have hxp_deg : ((Polynomial.X + 1 : Polynomial ℤ) ^ m).natDegree = m := by
    rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
  have hxs_deg : (Polynomial.X ^ S : Polynomial ℤ).natDegree = S := Polynomial.natDegree_X_pow S
  have hnat_lt : ((Polynomial.X + 1 : Polynomial ℤ) ^ m).natDegree < (Polynomial.X ^ S : Polynomial ℤ).natDegree := by
    rw [hxp_deg, hxs_deg]; exact hmS
  have hdeg_lt : ((Polynomial.X + 1 : Polynomial ℤ) ^ m).degree < (Polynomial.X ^ S : Polynomial ℤ).degree := by
    have hxp_ne : ((Polynomial.X + 1 : Polynomial ℤ) ^ m) ≠ 0 :=
      pow_ne_zero m (by rw [← Polynomial.C_1]; exact Polynomial.X_add_C_ne_zero 1)
    have hxs_ne : (Polynomial.X ^ S : Polynomial ℤ) ≠ 0 := pow_ne_zero S Polynomial.X_ne_zero
    rw [Polynomial.degree_eq_natDegree hxp_ne, Polynomial.degree_eq_natDegree hxs_ne]
    exact WithBot.coe_lt_coe.mpr hnat_lt
  exact ⟨(Polynomial.monic_X_pow S).sub_of_left hdeg_lt,
    (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnat_lt).trans hxs_deg⟩

private lemma cycleBohmPoly_degree_lt_S (m : ℕ) (hm : 1 ≤ m) (k : ℕ → ℕ)
    (hk : ∀ t < m, 1 ≤ k t) (hmS : m < ∑ j ∈ Finset.range m, k j) :
    let P := fun t => ∑ j ∈ Finset.range t, k j
    let S := P m
    let B2 : Polynomial ℤ :=
      ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t
    B2.natDegree < S ∧ B2 ≠ 0 ∧
      B2.degree < (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m).degree := by
  intro P S B2
  have hS_pos : 1 ≤ S := by dsimp [S, P]; omega
  have hterm_deg : ∀ t ∈ Finset.range m,
      ((Polynomial.X + 1 : Polynomial ℤ) ^ (m - 1 - t) * Polynomial.X ^ P t).natDegree ≤ S - 1 := by
    intro t ht
    have htm : t < m := Finset.mem_range.mp ht
    have h1 : ((Polynomial.X + 1 : Polynomial ℤ) ^ (m - 1 - t)).natDegree = m - 1 - t := by
      rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
    have h2 : (Polynomial.X ^ P t : Polynomial ℤ).natDegree = P t := Polynomial.natDegree_X_pow (P t)
    have hle : ((Polynomial.X + 1 : Polynomial ℤ) ^ (m - 1 - t) * Polynomial.X ^ P t).natDegree ≤
        (m - 1 - t) + P t := by
      exact (Polynomial.natDegree_mul_le).trans (by rw [h1, h2])
    have hrem_ge : m - t ≤ S - P t := by
      have hsplit : S = P t + ∑ j ∈ Finset.Ico t m, k j := by
        dsimp [S, P]
        rw [← Finset.sum_range_add_sum_Ico _ htm.le]
      have hsum_ico : m - t ≤ ∑ j ∈ Finset.Ico t m, k j := by
        have h1s : ∑ _j ∈ Finset.Ico t m, 1 ≤ ∑ j ∈ Finset.Ico t m, k j :=
          Finset.sum_le_sum (fun j hj => hk j (Finset.mem_Ico.mp hj).2)
        simpa [Nat.card_Ico] using h1s
      omega
    have hPt_le : P t ≤ S := by
      dsimp [S, P]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono htm.le)
    omega
  have hB2_le : B2.natDegree ≤ S - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ hterm_deg
  have hB2_lt_S : B2.natDegree < S := by omega
  have hB2_ne0 : B2 ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 2) h0
    rw [Polynomial.eval_zero] at hev
    have hsum_pos : 0 < B2.eval 2 := by
      dsimp [B2]
      rw [sum_poly_eval]
      apply Finset.sum_pos
      · intro t _
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one]
        positivity
      · exact Finset.nonempty_range_iff.mpr (by omega)
    omega
  have hdm := (charPoly_natDegree_and_monic hmS).2
  have hmon := (charPoly_natDegree_and_monic hmS).1
  have hne : (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m) ≠ 0 := hmon.ne_zero
  have hdeg_lt : B2.degree < (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m).degree := by
    rw [Polynomial.degree_eq_natDegree hB2_ne0, Polynomial.degree_eq_natDegree hne, hdm]
    exact WithBot.coe_lt_coe.mpr hB2_lt_S
  exact ⟨hB2_lt_S, hB2_ne0, hdeg_lt⟩

private lemma monic_div_mod_unique {p q F R : Polynomial ℤ} (hq : q.Monic)
    (heq : p = q * F + R) (hR : R.degree < q.degree) :
    F = p /ₘ q ∧ R = p %ₘ q := by
  have hdm : q * (p /ₘ q) + p %ₘ q = p := by
    rw [add_comm]
    exact Polynomial.modByMonic_add_div p q
  have hrem_lt : (p %ₘ q).degree < q.degree := Polynomial.degree_modByMonic_lt p hq
  have hdiff : q * (F - p /ₘ q) = p %ₘ q - R := by
    linear_combination heq.symm.trans hdm.symm
  have hF_eq : F = p /ₘ q := by
    by_contra hne
    have hne0 : F - p /ₘ q ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_l : q.degree ≤ (q * (F - p /ₘ q)).degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hq.ne_zero,
        Polynomial.degree_eq_natDegree hne0]
      norm_cast
      exact Nat.le_add_right _ _
    have hdeg_r : (p %ₘ q - R).degree < q.degree := by
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hrem_lt hR)
    rw [hdiff] at hdeg_l
    exact absurd (lt_of_le_of_lt hdeg_l hdeg_r) (lt_irrefl _)
  have hR_eq : R = p %ₘ q := by
    rw [hF_eq] at heq
    linear_combination heq.symm.trans hdm.symm
  exact ⟨hF_eq, hR_eq⟩

/-- **Declaration 3 (`multi_root_characteristic_pinning_vs_low_degree_carry`):**
Per-step Boolean carry decomposition, multi-root characteristic pinning, and Euclidean quotient
uniqueness:
1. Along any `m`-step odd Syracuse cycle (`x m = x 0`, `∀ t, x t < 2^(D + 1)`), each per-step
   Boolean carry polynomial `C_t^{(2)}(X) = syracuseCarryPoly (x t)` satisfies `isNewmanPoly` and
   logarithmic degree bound `natDegree ≤ D + v₂(3 x_t + 1)`, while `Q_2(X)` decomposes cleanly
   as `∑_{t<m} (X+1)^{m-1-t} X^{p_t} C_t^{(2)}(X)`.
2. At every complex root `ζ : ℂ` of `ζ^S - (ζ+1)^m = 0`, `2 - ζ ≠ 0` and
   `(2 - ζ) * ∑_{t<m} (ζ+1)^{m-1-t} ζ^{p_t} C_t^{(2)}(ζ) = B_2(ζ)`.
3. Exact monic Euclidean division by `P_{S,m}(X) = X^S - (X+1)^m` over `ℤ[X]` uniquely recovers
   `((2 - X) * Q_2) /ₘ P_{S,m} = -f_{x_0}` and `((2 - X) * Q_2) %ₘ P_{S,m} = B_2`.
4. Whenever `1 ≤ m < S`, `X^S - (X+1)^m` has `S` distinct complex roots, so any `P : Polynomial ℂ`
   with `P.natDegree < S` vanishing at all roots of `X^S - (X+1)^m = 0` is identically `0`. -/
theorem multi_root_characteristic_pinning_vs_low_degree_carry :
    (∀ (m D : ℕ), 1 ≤ m → ∀ (x : ℕ → ℕ),
      (∀ t, 1 ≤ x t ∧ x t % 2 = 1) →
      (∀ t, x (t + 1) = syracuseOdd (x t)) →
      x m = x 0 →
      (∀ t, x t < 2 ^ (D + 1)) →
      let P := fun t => ∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)
      let S := P m
      let B2 : Polynomial ℤ :=
        ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t
      let Q2 : Polynomial ℤ :=
        ∑ t ∈ Finset.range m,
          (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t * syracuseCarryPoly (x t)
      let Pchar : Polynomial ℤ := Polynomial.X ^ S - (Polynomial.X + 1) ^ m
      (∀ t : ℕ, isNewmanPoly (syracuseCarryPoly (x t)) ∧
        (syracuseCarryPoly (x t)).natDegree ≤ D + padicValNat 2 (3 * x t + 1)) ∧
      (∀ ζ : ℂ, ζ ^ S = (ζ + 1) ^ m →
        (2 - ζ ≠ 0) ∧
        (2 - ζ) * (∑ t ∈ Finset.range m,
          (ζ + 1) ^ (m - 1 - t) * ζ ^ P t * Polynomial.aeval ζ (syracuseCarryPoly (x t))) =
            Polynomial.aeval ζ B2) ∧
      (Pchar.Monic ∧ Pchar.natDegree = S ∧ B2.degree < Pchar.degree ∧
        ((2 - Polynomial.X) * Q2) /ₘ Pchar = -binPoly (x 0) ∧
        ((2 - Polynomial.X) * Q2) %ₘ Pchar = B2 ∧
        (∀ F R : Polynomial ℤ, (2 - Polynomial.X) * Q2 = Pchar * F + R →
          R.degree < Pchar.degree → F = -binPoly (x 0) ∧ R = B2))) ∧
    (∀ (S m : ℕ), 1 ≤ m → m < S →
      ∀ P : Polynomial ℂ, P.natDegree < S →
        (∀ ζ : ℂ, ζ ^ S = (ζ + 1) ^ m → P.eval ζ = 0) →
        P = 0) := by
  constructor
  · intro m D hm x hodd hstep hper hbound P S B2 Q2 Pchar
    have hgt := syracuse_cycle_S_pos_and_gt hm x hodd hstep hper
    have hS_pos : 1 ≤ S := hgt.1
    have hmS : m < S := hgt.2.2
    have hk_pos : ∀ t < m, 1 ≤ padicValNat 2 (3 * x t + 1) :=
      fun t _ => padicValNat_three_mul_add_one_pos (hodd t).2
    have hdeg_carry : ∀ t : ℕ, isNewmanPoly (syracuseCarryPoly (x t)) ∧
        (syracuseCarryPoly (x t)).natDegree ≤ D + padicValNat 2 (3 * x t + 1) := by
      intro t
      refine ⟨(binPoly_coeff_zero_or_one_and_evals (syracuseCarryInt (x t))).1, ?_⟩
      let kt := padicValNat 2 (3 * x t + 1)
      have h3x_eq : 3 * x t + 1 = 2 ^ kt * x (t + 1) := by
        rw [hstep t]
        exact (two_pow_padicVal_mul_syracuseOdd (hodd t).1).symm
      have hxt1 : x (t + 1) < 2 ^ (D + 1) := hbound (t + 1)
      have hcarry_lt : syracuseCarryInt (x t) < 2 ^ (D + 1 + kt) := by
        have h1 := syracuseCarryInt_lt_three_mul_add_one (x t)
        have h2 : 2 ^ kt * x (t + 1) < 2 ^ kt * 2 ^ (D + 1) :=
          Nat.mul_lt_mul_of_pos_left hxt1 (pow_pos (by decide) kt)
        rw [← pow_add, add_comm kt (D + 1)] at h2
        omega
      have hle := binPoly_natDegree_le_of_lt (by omega : 1 ≤ D + 1 + kt) hcarry_lt
      unfold syracuseCarryPoly
      omega
    have hcyc := (syracuse_cycle_curve_and_zariski_jet_divisibility m hm x
      (fun t => (hodd t).2) hstep hper).1
    have hroots : ∀ ζ : ℂ, ζ ^ S = (ζ + 1) ^ m →
        (2 - ζ ≠ 0) ∧
        (2 - ζ) * (∑ t ∈ Finset.range m,
          (ζ + 1) ^ (m - 1 - t) * ζ ^ P t * Polynomial.aeval ζ (syracuseCarryPoly (x t))) =
            Polynomial.aeval ζ B2 := by
      intro ζ hζ
      have hne2 : 2 - ζ ≠ 0 := by
        intro h20
        have hζ2 : ζ = 2 := by linear_combination -h20
        rw [hζ2] at hζ
        have hnat : ((2 ^ S : ℕ) : ℂ) = ((3 ^ m : ℕ) : ℂ) := by
          push_cast; simpa [show (2 : ℂ) + 1 = 3 by norm_num] using hζ
        have heq_nat : 2 ^ S = 3 ^ m := by exact_mod_cast hnat
        have h3_dvd : 3 ∣ 2 ^ S := by rw [heq_nat]; exact dvd_pow_self 3 (by omega)
        have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3_dvd
        omega
      refine ⟨hne2, ?_⟩
      have hev := congrArg (Polynomial.aeval ζ) hcyc
      simp only [map_add, map_sub, map_mul, map_pow, map_sum, Polynomial.aeval_X, map_one,
        map_ofNat] at hev
      have hchar0 : (ζ + 1) ^ m - ζ ^ S = 0 := by rw [hζ, sub_self]
      dsimp [S, P] at hchar0
      rw [hchar0, zero_mul, zero_add] at hev
      simpa [B2, P] using hev.symm
    have ⟨hmon, hdegS⟩ := charPoly_natDegree_and_monic hmS
    have ⟨_, _, hB2_deg⟩ := cycleBohmPoly_degree_lt_S m hm
      (fun j => padicValNat 2 (3 * x j + 1)) hk_pos hmS
    have hdiv_eq : (2 - Polynomial.X) * Q2 = Pchar * (-binPoly (x 0)) + B2 := by
      dsimp [Pchar, Q2, B2, S, P]
      linear_combination -hcyc
    have ⟨hq0, hr0⟩ := monic_div_mod_unique hmon hdiv_eq hB2_deg
    have huniq : ∀ F R : Polynomial ℤ, (2 - Polynomial.X) * Q2 = Pchar * F + R →
        R.degree < Pchar.degree → F = -binPoly (x 0) ∧ R = B2 := by
      intro F R hFR hRdeg
      have ⟨hF, hR⟩ := monic_div_mod_unique hmon hFR hRdeg
      exact ⟨hF.trans hq0.symm, hR.trans hr0.symm⟩
    exact ⟨hdeg_carry, hroots, hmon, hdegS, hB2_deg, hq0.symm, hr0.symm, huniq⟩
  · intro S m hm hmS P hPdeg hroots
    let PcharC : Polynomial ℂ := Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℂ) ^ m
    have hxp_deg : ((Polynomial.X + 1 : Polynomial ℂ) ^ m).natDegree = m := by
      rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
    have hxs_deg : (Polynomial.X ^ S : Polynomial ℂ).natDegree = S := Polynomial.natDegree_X_pow S
    have hnat_lt : ((Polynomial.X + 1 : Polynomial ℂ) ^ m).natDegree < (Polynomial.X ^ S : Polynomial ℂ).natDegree := by
      rw [hxp_deg, hxs_deg]; exact hmS
    have hdeg_lt : ((Polynomial.X + 1 : Polynomial ℂ) ^ m).degree < (Polynomial.X ^ S : Polynomial ℂ).degree := by
      have hxp_ne : ((Polynomial.X + 1 : Polynomial ℂ) ^ m) ≠ 0 :=
        pow_ne_zero m (by rw [← Polynomial.C_1]; exact Polynomial.X_add_C_ne_zero 1)
      have hxs_ne : (Polynomial.X ^ S : Polynomial ℂ) ≠ 0 := pow_ne_zero S Polynomial.X_ne_zero
      rw [Polynomial.degree_eq_natDegree hxp_ne, Polynomial.degree_eq_natDegree hxs_ne]
      exact WithBot.coe_lt_coe.mpr hnat_lt
    have hmonC : PcharC.Monic := (Polynomial.monic_X_pow S).sub_of_left hdeg_lt
    have hnatC : PcharC.natDegree = S :=
      (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnat_lt).trans hxs_deg
    have hsep : PcharC.Separable := by
      rw [Polynomial.separable_def]
      let g := EuclideanDomain.gcd PcharC (Polynomial.derivative PcharC)
      have hg_unit : IsUnit g := by
        by_contra hnu
        have hg_ne0 : g ≠ 0 := by
          intro h0
          have hdvd : (0 : Polynomial ℂ) ∣ PcharC := h0 ▸ EuclideanDomain.gcd_dvd_left _ _
          exact hmonC.ne_zero (zero_dvd_iff.mp hdvd)
        have hg_deg0 : g.degree ≠ 0 := by
          intro hd0
          exact hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
        obtain ⟨z, hz_root⟩ := IsAlgClosed.exists_root g hg_deg0
        have hz_P : PcharC.IsRoot z := by
          rcases EuclideanDomain.gcd_dvd_left PcharC (Polynomial.derivative PcharC) with ⟨q1, hq1⟩
          rw [Polynomial.IsRoot, hq1, Polynomial.eval_mul, hz_root, zero_mul]
        have hz_dP : (Polynomial.derivative PcharC).IsRoot z := by
          rcases EuclideanDomain.gcd_dvd_right PcharC (Polynomial.derivative PcharC) with ⟨q2, hq2⟩
          rw [Polynomial.IsRoot, hq2, Polynomial.eval_mul, hz_root, zero_mul]
        have hz_eq : z ^ S = (z + 1) ^ m := by
          simp only [PcharC, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one] at hz_P
          exact sub_eq_zero.mp hz_P
        have hder_eq : (S : ℂ) * z ^ (S - 1) = (m : ℂ) * (z + 1) ^ (m - 1) := by
          have hS1 : Polynomial.derivative (Polynomial.X ^ S : Polynomial ℂ) =
              Polynomial.C (S : ℂ) * Polynomial.X ^ (S - 1) := by
            rw [Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
          have hm1 : Polynomial.derivative ((Polynomial.X + 1 : Polynomial ℂ) ^ m) =
              Polynomial.C (m : ℂ) * (Polynomial.X + 1) ^ (m - 1) := by
            have hm_pos : m = (m - 1) + 1 := by omega
            conv_lhs => rw [hm_pos, Polynomial.derivative_pow]
            simp only [Polynomial.derivative_add, Polynomial.derivative_X,
              Polynomial.derivative_one, add_zero, mul_one, ← hm_pos, Polynomial.C_eq_natCast]
          simp only [PcharC, Polynomial.IsRoot, map_sub, hS1, hm1, Polynomial.eval_sub,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_add, Polynomial.eval_one] at hz_dP
          exact sub_eq_zero.mp hz_dP
        exact (power_split_strict_lt_and_characteristic_poly_separable hm hmS).2 z hz_eq hder_eq
      exact EuclideanDomain.gcd_isUnit_iff.mp hg_unit
    have hsplit : PcharC.Splits := IsAlgClosed.splits PcharC
    have hcard_roots : PcharC.roots.card = S := by
      rw [hsplit.natDegree_eq_card_roots.symm, hnatC]
    have hnodup : PcharC.roots.Nodup := Polynomial.nodup_roots hsep
    have hcard_fin : PcharC.roots.toFinset.card = S := by
      rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
    by_contra hPne
    have hsub_roots : PcharC.roots.toFinset ⊆ P.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hmonC.ne_zero] at hz
      have hz_eq : z ^ S = (z + 1) ^ m := by
        simp only [PcharC, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one] at hz
        exact sub_eq_zero.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hroots z hz_eq
    have hcard_le : S ≤ P.natDegree := by
      calc S = PcharC.roots.toFinset.card := hcard_fin.symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega

/-! ## Declaration 4: Boolean Step-Carry Identity, `G3-a = ∅` Parity-Locking & `G2` Carry Defect -/

private lemma collatz_short_word_parity_lock :
    ∀ (w : List Bool) (x₀ x_end : ℕ),
      2 ^ w.length * x_end = 3 ^ (w.count true) * x₀ + C_short w →
      (∀ t : ℕ, ∀ ht : t < w.length, decide (collatzShortStep^[t] x₀ % 2 = 1) = w[t]) ∧
      collatzShortStep^[w.length] x₀ = x_end := by
  intro w
  induction w with
  | nil =>
    intro x₀ x_end heq
    simp only [List.length_nil, pow_zero, one_mul, List.count_nil, C_short, add_zero] at heq
    refine ⟨fun t ht => by simp at ht, ?_⟩
    simp [heq]
  | cons b ws ih =>
    intro x₀ x_end heq
    cases b with
    | false =>
      have hcnt : (false :: ws).count true = ws.count true := by simp
      have hcs : C_short (false :: ws) = 2 * C_short ws := rfl
      have hlen : (false :: ws).length = ws.length + 1 := rfl
      rw [hlen, hcnt, hcs, pow_succ] at heq
      have h_mul2 : 2 * (2 ^ ws.length * x_end) = 3 ^ ws.count true * x₀ + 2 * C_short ws := by
        linarith [heq]
      have h2_dvd : 2 ∣ 3 ^ ws.count true * x₀ := by
        refine ⟨2 ^ ws.length * x_end - C_short ws, ?_⟩
        omega
      have h3odd : 3 ^ ws.count true % 2 = 1 := by
        clear * -
        induction (ws.count true) with
        | zero => simp
        | succ k ihk => rw [pow_succ']; omega
      have hmod2 : (3 ^ ws.count true * x₀) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd
      have hx0_even : x₀ % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one x₀ with h0 | h1
        · exact h0
        · rw [Nat.mul_mod, h3odd, h1] at hmod2
          omega
      have hstep0 : collatzShortStep x₀ = x₀ / 2 := by
        unfold collatzShortStep
        simp [hx0_even]
      have hx0_eq : x₀ = 2 * collatzShortStep x₀ := by omega
      have heq' : 2 ^ ws.length * x_end = 3 ^ ws.count true * collatzShortStep x₀ + C_short ws := by
        rw [hx0_eq] at h_mul2
        have hmul2 : 2 * (2 ^ ws.length * x_end) =
            2 * (3 ^ ws.count true * collatzShortStep x₀ + C_short ws) := by
          linarith [h_mul2]
        exact mul_left_cancel₀ (by decide : 2 ≠ 0) hmul2
      obtain ⟨ih_par, ih_end⟩ := ih (collatzShortStep x₀) x_end heq'
      refine ⟨?_, ?_⟩
      · intro t ht
        cases t with
        | zero => simp [hx0_even]
        | succ t =>
          rw [Function.iterate_succ_apply]
          exact ih_par t (Nat.lt_of_succ_lt_succ ht)
      · rw [hlen, Function.iterate_succ_apply]
        exact ih_end
    | true =>
      have hcnt : (true :: ws).count true = ws.count true + 1 := by simp
      have hcs : C_short (true :: ws) = 3 ^ ws.count true + 2 * C_short ws := rfl
      have hlen : (true :: ws).length = ws.length + 1 := rfl
      rw [hlen, hcnt, hcs, pow_succ, pow_succ'] at heq
      have h_mul2 : 2 * (2 ^ ws.length * x_end) =
          3 ^ ws.count true * (3 * x₀ + 1) + 2 * C_short ws := by
        linarith [heq]
      have h2_dvd : 2 ∣ 3 ^ ws.count true * (3 * x₀ + 1) := by
        refine ⟨2 ^ ws.length * x_end - C_short ws, ?_⟩
        omega
      have h3odd : 3 ^ ws.count true % 2 = 1 := by
        clear * -
        induction (ws.count true) with
        | zero => simp
        | succ k ihk => rw [pow_succ']; omega
      have hmod2 : (3 ^ ws.count true * (3 * x₀ + 1)) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd
      have h3x1_even : (3 * x₀ + 1) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (3 * x₀ + 1) with h0 | h1
        · exact h0
        · rw [Nat.mul_mod, h3odd, h1] at hmod2
          omega
      have hx0_odd : x₀ % 2 = 1 := by omega
      have hstep0 : collatzShortStep x₀ = (3 * x₀ + 1) / 2 := by
        unfold collatzShortStep
        have hne0 : x₀ % 2 ≠ 0 := by omega
        simp [hne0]
      have h3x1_eq : 3 * x₀ + 1 = 2 * collatzShortStep x₀ := by omega
      have heq' : 2 ^ ws.length * x_end = 3 ^ ws.count true * collatzShortStep x₀ + C_short ws := by
        rw [h3x1_eq] at h_mul2
        have hmul2 : 2 * (2 ^ ws.length * x_end) =
            2 * (3 ^ ws.count true * collatzShortStep x₀ + C_short ws) := by
          linarith [h_mul2]
        exact mul_left_cancel₀ (by decide : 2 ≠ 0) hmul2
      obtain ⟨ih_par, ih_end⟩ := ih (collatzShortStep x₀) x_end heq'
      refine ⟨?_, ?_⟩
      · intro t ht
        cases t with
        | zero => simp [hx0_odd]
        | succ t =>
          rw [Function.iterate_succ_apply]
          exact ih_par t (Nat.lt_of_succ_lt_succ ht)
      · rw [hlen, Function.iterate_succ_apply]
        exact ih_end

/-- **Declaration 4 (`biradix_nonneg_carry_defect_positivity_pinch`):**
1. **Universal Boolean Step-Carry Identity:** For every odd `n : ℕ`, the coefficients
   `q_j = (syracuseCarryPoly n).coeff j` lie in `{0, 1}` and satisfy the exact polynomial and
   bit-level ripple-carry identity for `n ↦ syracuseOdd n`.
2. **Unconditional `2`-Adic Parity-Locking (`G3-a = ∅`):** Every positive integer solution
   `x₀ * (2^S - 3^m) = C_short w` (`1 ≤ w.length`, `3^m < 2^S`) automatically follows `w`
   bit-by-bit under `collatzShortStep` and closes `IsShortCollatzCycle w x₀`, eliminating
   `G3-a` parity-mismatch ghosts unconditionally.
3. **Glued Non-Negative Base-2/Base-3 Carry Defect (`G2`):** Combines Parseval Boolean defect
   (`0 ≤ E₂(P) - P(1)`, `0` iff `isNewmanPoly P`), Base-3 thermometer-bit defect
   (`0 ≤ (b₀ - b₀²) + (b₁ - b₁²)` on `0 ≤ b₁ ≤ b₀ ≤ 1`), downward Base-3 carry positivity
   (`C_n^(3)(0) ≥ 1`), and Chvátal-Gomory `ZMod`/integrality cut separation. -/
theorem biradix_nonneg_carry_defect_positivity_pinch :
    (∀ n : ℕ, n % 2 = 1 →
      let k := padicValNat 2 (3 * n + 1)
      let q := fun j : ℕ => (syracuseCarryPoly n).coeff j
      (∀ j : ℕ, q j = 0 ∨ q j = 1) ∧
      ((Polynomial.X + 1) * binPoly n + 1 - Polynomial.X ^ k * binPoly (syracuseOdd n) =
        (2 - Polynomial.X) * syracuseCarryPoly n) ∧
      (∀ j : ℕ,
        (binPoly n).coeff j + (if j = 0 then 1 else (binPoly n).coeff (j - 1)) -
          (if j < k then 0 else (binPoly (syracuseOdd n)).coeff (j - k)) =
          2 * q j - (if j = 0 then 0 else q (j - 1)))) ∧
    (∀ (w : List Bool) (x₀ : ℕ), 1 ≤ w.length → 1 ≤ x₀ →
      3 ^ (w.count true) < 2 ^ w.length →
      x₀ * (2 ^ w.length - 3 ^ (w.count true)) = C_short w →
      IsShortCollatzCycle w x₀ ∧
      (∀ t : ℕ, ∀ ht : t < w.length, decide (collatzShortStep^[t] x₀ % 2 = 1) = w[t]) ∧
      collatzShortStep^[w.length] x₀ = x₀) ∧
    ((∀ P : Polynomial ℤ, 0 ≤ polyEnergy2 P - P.eval 1 ∧
        (polyEnergy2 P - P.eval 1 = 0 ↔ isNewmanPoly P)) ∧
     (∀ b₀ b₁ : ℚ, 0 ≤ b₁ → b₁ ≤ b₀ → b₀ ≤ 1 →
        0 ≤ (b₀ - b₀ ^ 2) + (b₁ - b₁ ^ 2) ∧
        ((b₀ - b₀ ^ 2) + (b₁ - b₁ ^ 2) = 0 ↔ (b₀ = 0 ∨ b₀ = 1) ∧ (b₁ = 0 ∨ b₁ = 1))) ∧
     (∀ n : ℕ, n % 2 = 1 →
        (∀ i : ℕ, 0 ≤ (ternSyracuseCarryPoly n).coeff i) ∧
        1 ≤ (ternSyracuseCarryPoly n).eval 0) ∧
     (∀ (w : List Bool), 3 ^ (w.count true) < 2 ^ w.length →
        ¬ ((2 ^ w.length - 3 ^ (w.count true)) ∣ C_short w) →
        ∀ x₀ : ℕ, x₀ * (2 ^ w.length - 3 ^ (w.count true)) ≠ C_short w)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn k q
    obtain ⟨hid, _, _⟩ := syracuse_frey_carry_curve_identity_and_unique hn
    have hq_bool : ∀ j : ℕ, q j = 0 ∨ q j = 1 :=
      (binPoly_coeff_zero_or_one_and_evals (syracuseCarryInt n)).1
    refine ⟨hq_bool, hid, ?_⟩
    intro j
    have heq := congrArg (fun p : Polynomial ℤ => p.coeff j) hid
    have hk_pos : 1 ≤ k := padicValNat_three_mul_add_one_pos hn
    cases j with
    | zero =>
      have hXp1_0 : ((Polynomial.X + 1) * binPoly n).coeff 0 = (binPoly n).coeff 0 := by
        rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add]
      have h2X0 : ((2 - Polynomial.X) * syracuseCarryPoly n).coeff 0 = 2 * q 0 := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul_zero,
          sub_zero]
      have hXk0 : (Polynomial.X ^ k * binPoly (syracuseOdd n)).coeff 0 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        have hnot : ¬ (k ≤ 0) := by omega
        simp [hnot]
      have h1_0 : (1 : Polynomial ℤ).coeff 0 = 1 := by simp
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, hXp1_0, h1_0, hXk0, h2X0, sub_zero] at heq
      have hk_lt0 : 0 < k := hk_pos
      simp only [↓reduceIte, hk_lt0, sub_zero]
      exact heq
    | succ j =>
      have hXp1_s : ((Polynomial.X + 1) * binPoly n).coeff (j + 1) =
          (binPoly n).coeff (j + 1) + (binPoly n).coeff j := by
        rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, add_comm]
      have h2X_s : ((2 - Polynomial.X) * syracuseCarryPoly n).coeff (j + 1) =
          2 * q (j + 1) - q j := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul]
      have h1_s : (1 : Polynomial ℤ).coeff (j + 1) = 0 := by simp [Polynomial.coeff_one]
      have hXk_s : (Polynomial.X ^ k * binPoly (syracuseOdd n)).coeff (j + 1) =
          if j + 1 < k then 0 else (binPoly (syracuseOdd n)).coeff (j + 1 - k) := by
        rw [Polynomial.coeff_X_pow_mul']
        by_cases hle : k ≤ j + 1
        · simp [hle, show ¬ (j + 1 < k) by omega]
        · simp [hle, show j + 1 < k by omega]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, hXp1_s, h1_s, add_zero, hXk_s, h2X_s] at heq
      exact heq
  · intro w x₀ hlen hx0 hlt heq
    have h2S : 2 ^ w.length * x₀ = 3 ^ w.count true * x₀ + C_short w := by
      zify [hlt.le] at heq ⊢
      linarith
    obtain ⟨hpar, hend⟩ := collatz_short_word_parity_lock w x₀ x₀ h2S
    refine ⟨⟨hlen, hx0, (fun t => collatzShortStep^[t] x₀), rfl, ?_, hpar, hend⟩, hpar, hend⟩
    intro t
    dsimp only
    rw [Function.iterate_succ_apply']
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro P
      obtain ⟨hnn, hiff⟩ := parseval_boolean_defect_iff_zero_one_coeffs P
      exact ⟨hnn, ⟨fun h0 => hiff.mp (sub_eq_zero.mp h0), fun hnew => sub_eq_zero.mpr (hiff.mpr hnew)⟩⟩
    · intro b₀ b₁ hb1 hb10 hb0
      have h0 : 0 ≤ b₀ - b₀ ^ 2 := by nlinarith
      have h1 : 0 ≤ b₁ - b₁ ^ 2 := by nlinarith
      refine ⟨add_nonneg h0 h1, ?_⟩
      constructor
      · intro hsum0
        have h0_eq : b₀ - b₀ ^ 2 = 0 := by linarith
        have h1_eq : b₁ - b₁ ^ 2 = 0 := by linarith
        have hm0 : b₀ * (1 - b₀) = 0 := by linarith
        have hm1 : b₁ * (1 - b₁) = 0 := by linarith
        constructor
        · rcases mul_eq_zero.mp hm0 with ha | hb
          · exact Or.inl ha
          · exact Or.inr (by linarith)
        · rcases mul_eq_zero.mp hm1 with ha | hb
          · exact Or.inl ha
          · exact Or.inr (by linarith)
      · rintro ⟨h0b, h1b⟩
        rcases h0b with rfl | rfl <;> rcases h1b with rfl | rfl <;> norm_num
    · intro n hn
      have h3 := (ternary_frey_carry_curve_step_identity n).2.2.1 hn
      have hfl := (biradix_downward_ternary_carry_floor_and_asymmetry.1 n hn).2.1
      exact ⟨h3.2.1, hfl⟩
    · intro w _ hndvd x₀ heq
      exact hndvd ⟨x₀, by rw [← heq, mul_comm]⟩

end InvariantFilterSoundness
