/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import InvariantFilterSoundness.CarryPolyFoundations
import InvariantFilterSoundness.InjectiveHammingCarryPinch
import InvariantFilterSoundness.MultiRootSpectralRigidity
import InvariantFilterSoundness.NewmanQuotientPolyCore

/-!
# Parseval Cauchy–Schwarz, Top-Carry Dichotomy & Telescoping (`NewmanUnitCircleElimination`)

Theorems 5–7 (`parseval_characteristic_poly_and_newman_cauchy_schwarz`,
`top_carry_twin_bit_and_degree_dichotomy`, `cycle_carry_top_telescoping_and_coeff_S_pred_recovery`).
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

private lemma coeff_X_add_one_pow (m i : ℕ) :
    ((Polynomial.X + 1 : Polynomial ℤ) ^ m).coeff i = (m.choose i : ℤ) := by
  induction m generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [Polynomial.coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one]
    cases i with
    | zero => simp [ih 0]
    | succ i =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X, ih i, ih (i + 1),
        Nat.choose_succ_succ]
      push_cast
      ring

private lemma discrete_cauchy_schwarz_int (f : ℕ → ℤ) (D : ℕ) :
    (∑ i ∈ Finset.range D, f i) ^ 2 ≤ (D : ℤ) * ∑ i ∈ Finset.range D, (f i) ^ 2 := by
  let S1 := ∑ i ∈ Finset.range D, f i
  let S2 := ∑ i ∈ Finset.range D, (f i) ^ 2
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range D, ∑ j ∈ Finset.range D, (f i - f j) ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro i _
    refine Finset.sum_nonneg ?_
    intro j _
    exact sq_nonneg _
  have hexp : ∑ i ∈ Finset.range D, ∑ j ∈ Finset.range D, (f i - f j) ^ 2 =
      2 * ((D : ℤ) * S2 - S1 ^ 2) := by
    have hpt : ∀ i ∈ Finset.range D,
        (∑ j ∈ Finset.range D, (f i - f j) ^ 2) =
          (D : ℤ) * (f i) ^ 2 - 2 * f i * S1 + S2 := by
      intro i _
      have hid : ∀ j ∈ Finset.range D, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    have hmid : (∑ i ∈ Finset.range D, 2 * f i * S1) = 2 * S1 * S1 := by
      have hcon : ∀ i ∈ Finset.range D, 2 * f i * S1 = (2 * S1) * f i := fun i _ => by ring
      rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum]
    rw [hmid]
    ring
  linarith

private lemma binPoly_coeff_eq_zero_of_bitLength2_le {n i : ℕ} (hi : bitLength2 n ≤ i) :
    (binPoly n).coeff i = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · obtain ⟨_, hhi⟩ := bitLength2_bounds (Nat.pos_of_ne_zero hn0)
    have hpow : 2 ^ bitLength2 n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    exact coeff_binPoly_lt_two_pow (lt_of_lt_of_le hhi hpow)

/-- **Theorem 5 (Chu–Vandermonde Parseval Energy & Discrete Newman Cauchy–Schwarz):**
1. For all `m < S`, `polyEnergy2 (X^S - (X + 1)^m) = 1 + C(2m, m)`.
2. For any `H ∈ ℤ[X]` supported strictly below `D`, `H(1)^2 ≤ D * polyEnergy2 H`.
3. Along any `m`-step odd Syracuse cycle (`1 ≤ m`),
   `((2^m - 1) * s_2(x_0))^2 ≤ (S + L_2(x_0)) * polyEnergy2 ((2 - X) * Q_Ω - B_Ω)`. -/
theorem parseval_characteristic_poly_and_newman_cauchy_schwarz :
    (∀ S m : ℕ, m < S →
      polyEnergy2 (Polynomial.X ^ S - (Polynomial.X + 1) ^ m) = 1 + ((2 * m).choose m : ℤ)) ∧
    (∀ (H : Polynomial ℤ) (D : ℕ), (∀ i ∈ H.support, i < D) →
      (H.eval 1) ^ 2 ≤ (D : ℤ) * polyEnergy2 H) ∧
    (∀ (m : ℕ) (_hm : 1 ≤ m) (x : ℕ → ℕ) (_hodd : ∀ t, x t % 2 = 1)
      (_hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) (_hper : x m = x 0),
      let partHalving := fun t => ∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)
      let S := partHalving m
      let cycleBohmPoly :=
        ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ partHalving t
      let cycleCarryPoly :=
        ∑ t ∈ Finset.range m,
          (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ partHalving t * syracuseCarryPoly (x t)
      (((2 : ℤ) ^ m - 1) * (popcount2 (x 0) : ℤ)) ^ 2 ≤
        ((S + bitLength2 (x 0) : ℕ) : ℤ) *
          polyEnergy2 ((2 - Polynomial.X) * cycleCarryPoly - cycleBohmPoly)) := by
  have hE2 : ∀ S m : ℕ, m < S →
      polyEnergy2 (Polynomial.X ^ S - (Polynomial.X + 1) ^ m) = 1 + ((2 * m).choose m : ℤ) := by
    intro S m hmS
    let P : Polynomial ℤ := Polynomial.X ^ S - (Polynomial.X + 1) ^ m
    have hcoeff : ∀ i : ℕ, P.coeff i =
        (if i = S then 1 else 0) - if i ≤ m then (m.choose i : ℤ) else 0 := by
      intro i
      change (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m).coeff i =
        (if i = S then 1 else 0) - if i ≤ m then (m.choose i : ℤ) else 0
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_X_add_one_pow m i]
      by_cases hi : i ≤ m
      · simp [hi]
      · have hm_lt : m < i := by omega
        have hch : m.choose i = 0 := Nat.choose_eq_zero_of_lt hm_lt
        simp [hi, hch]
    have hsupp : ∀ i ∈ P.support, i < S + 1 := by
      intro i hi
      by_contra hge
      have hiS : S < i := by omega
      have hci : P.coeff i = 0 := by
        rw [hcoeff i]
        have hne : i ≠ S := by omega
        have hnle : ¬ (i ≤ m) := by omega
        simp [hne, hnle]
      exact (Polynomial.mem_support_iff.mp hi) hci
    have heq_range : polyEnergy2 P = ∑ i ∈ Finset.range (S + 1), (P.coeff i) ^ 2 := by
      unfold polyEnergy2
      refine Finset.sum_subset ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (hsupp i hi)
      · intro i _ hinot
        have hc : P.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hinot
        simp [hc]
    rw [heq_range, Finset.sum_range_succ]
    have hPS : (P.coeff S) ^ 2 = 1 := by
      rw [hcoeff S]
      have hnle : ¬ (S ≤ m) := by omega
      simp [hnle]
    have hsplit : ∑ i ∈ Finset.range S, (P.coeff i) ^ 2 =
        ∑ i ∈ Finset.range (m + 1), (P.coeff i) ^ 2 := by
      have hm1_le : m + 1 ≤ S := by omega
      symm
      refine Finset.sum_subset (Finset.range_mono hm1_le) ?_
      intro i hiS him
      have hi_ge : m + 1 ≤ i := by
        by_contra hlt
        exact him (Finset.mem_range.mpr (by omega))
      have hi_ltS : i < S := Finset.mem_range.mp hiS
      rw [hcoeff i]
      have hne : i ≠ S := by omega
      have hnle : ¬ (i ≤ m) := by omega
      simp [hne, hnle]
    have hm_sq : ∑ i ∈ Finset.range (m + 1), (P.coeff i) ^ 2 =
        ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℤ)) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne : i ≠ S := by omega
      rw [hcoeff i]
      simp [hne, him]
    have hchu : ∑ i ∈ Finset.range (m + 1), (m.choose i) ^ 2 = (2 * m).choose m := by
      rw [show 2 * m = m + m by ring, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.choose_symm him, sq]
    have hchuZ : ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℤ)) ^ 2 = ((2 * m).choose m : ℤ) := by
      exact_mod_cast hchu
    rw [hPS, hsplit, hm_sq, hchuZ]
    ring
  have hCS : ∀ (H : Polynomial ℤ) (D : ℕ), (∀ i ∈ H.support, i < D) →
      (H.eval 1) ^ 2 ≤ (D : ℤ) * polyEnergy2 H := by
    intro H D hsupp
    rcases eq_or_ne D 0 with rfl | hD0
    · have hH0 : H = 0 := by
        ext i
        by_contra hne
        exact absurd (hsupp i (Polynomial.mem_support_iff.mpr hne)) (by omega)
      subst hH0
      simp [polyEnergy2]
    · have hdeg : H.natDegree < D := by
        have hle : H.natDegree ≤ D - 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro N hN
          by_contra hne
          exact absurd (hsupp N (Polynomial.mem_support_iff.mpr hne)) (by omega)
        omega
      have hev1 : H.eval 1 = ∑ i ∈ Finset.range D, H.coeff i := by
        rw [Polynomial.eval_eq_sum_range' hdeg]
        refine Finset.sum_congr rfl ?_
        intro i _; simp
      have hE2_eq : polyEnergy2 H = ∑ i ∈ Finset.range D, (H.coeff i) ^ 2 := by
        unfold polyEnergy2
        refine Finset.sum_subset ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (hsupp i hi)
        · intro i _ hinot
          have hc : H.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hinot
          simp [hc]
      rw [hev1, hE2_eq]
      exact discrete_cauchy_schwarz_int H.coeff D
  refine ⟨hE2, hCS, ?_⟩
  intro m hm x hodd hstep hper partHalving S cycleBohmPoly cycleCarryPoly
  obtain ⟨hcyc, _⟩ := syracuse_cycle_curve_and_zariski_jet_divisibility m hm x hodd hstep hper
  let H : Polynomial ℤ := ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * binPoly (x 0)
  have hH_eq : H = (2 - Polynomial.X) * cycleCarryPoly - cycleBohmPoly := by
    dsimp [H, S, partHalving, cycleBohmPoly, cycleCarryPoly]
    linear_combination hcyc
  have hsupp_H : ∀ i ∈ H.support, i < S + bitLength2 (x 0) := by
    intro i hi
    by_contra hge
    have hi_ge : S + bitLength2 (x 0) ≤ i := by omega
    have hSm_le : m ≤ S := by
      have hpt : ∀ j ∈ Finset.range m, 1 ≤ padicValNat 2 (3 * x j + 1) := by
        intro j _
        have hjodd := hodd j
        have hdvd : 2 ^ 1 ∣ 3 * x j + 1 := by omega
        rw [Nat.padicValNat_def]
        exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd
      have hsum := Finset.sum_le_sum hpt
      simpa [S, partHalving] using hsum
    have hc_prod : H.coeff i = 0 := by
      dsimp [H]
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero ?_
      intro pq hpq
      rcases Finset.mem_antidiagonal.mp hpq with hpq_sum
      by_cases hp : S < pq.1
      · have hzero1 : (((Polynomial.X + 1 : Polynomial ℤ) ^ m - Polynomial.X ^ S)).coeff pq.1 = 0 := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_X_add_one_pow]
          have hchoose : m.choose pq.1 = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hne : pq.1 ≠ S := by omega
          simp [hne, hchoose]
        rw [hzero1, zero_mul]
      · have hq : bitLength2 (x 0) ≤ pq.2 := by omega
        rw [binPoly_coeff_eq_zero_of_bitLength2_le hq, mul_zero]
    exact (Polynomial.mem_support_iff.mp hi) hc_prod
  have hcs := hCS H (S + bitLength2 (x 0)) hsupp_H
  have hHeval1 : H.eval 1 = ((2 : ℤ) ^ m - 1) * (popcount2 (x 0) : ℤ) := by
    dsimp [H]
    simp only [eval_mul, eval_sub, eval_pow, eval_add, eval_X, eval_one, one_pow]
    rw [(binPoly_coeff_zero_or_one_and_evals (x 0)).2.2.1]
    ring
  rw [hHeval1, hH_eq] at hcs
  exact hcs

private lemma coeff_Q_zero_above_L {n : ℕ} (hodd : n % 2 = 1) :
    ∀ k : ℕ, bitLength2 n + 1 ≤ k → (syracuseCarryPoly n).coeff k = 0 := by
  let L := bitLength2 n
  have hn_pos : 0 < n := by omega
  obtain ⟨_, hn_lt⟩ := bitLength2_bounds hn_pos
  obtain ⟨hid, _, _⟩ := syracuse_frey_carry_curve_identity_and_unique hodd
  have h3n_eq : 2 ^ padicValNat 2 (3 * n + 1) * syracuseOdd n = 3 * n + 1 := by
    unfold syracuseOdd
    refine Nat.mul_div_cancel' ?_
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
  have hid2 : (Polynomial.X + 1) * binPoly n + 1 - binPoly (3 * n + 1) =
      (2 - Polynomial.X) * syracuseCarryPoly n := by
    rw [← h3n_eq, binPoly_two_pow_mul]
    exact hid
  have hrecur : ∀ i : ℕ, L + 2 ≤ i →
      2 * (syracuseCarryPoly n).coeff i = (syracuseCarryPoly n).coeff (i - 1) := by
    intro i hi
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff i) hid2
    have hL1 : 1 ≤ L := bitLength2_pos_of_ne_zero (by omega)
    have hfn_i : (binPoly n).coeff i = 0 :=
      coeff_binPoly_lt_two_pow (lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hfn_im1 : (binPoly n).coeff (i - 1) = 0 :=
      coeff_binPoly_lt_two_pow (lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    have h3n_lt : 3 * n + 1 < 2 ^ i := by
      have h4 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
      have hn_ltL : n < 2 ^ L := hn_lt
      have h3n_lt4 : 3 * n + 1 < 2 ^ (L + 2) := by rw [h4]; omega
      have hpow : 2 ^ (L + 2) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
      omega
    have hf3n_i : (binPoly (3 * n + 1)).coeff i = 0 := coeff_binPoly_lt_two_pow h3n_lt
    have hlhs : ((Polynomial.X + 1) * binPoly n + 1 - binPoly (3 * n + 1)).coeff i = 0 := by
      have hi1 : (i - 1) + 1 = i := by omega
      have hne0 : i ≠ 0 := by omega
      have h1_z : (1 : Polynomial ℤ).coeff i = 0 := by simp [Polynomial.coeff_one, hne0]
      have hid_mul : (Polynomial.X + 1) * binPoly n = Polynomial.X * binPoly n + binPoly n := by ring
      rw [hid_mul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
        h1_z, add_zero, ← hi1, Polynomial.coeff_X_mul]
      have hfn_i' : (binPoly n).coeff ((i - 1) + 1) = 0 := by rw [hi1]; exact hfn_i
      have hf3n_i' : (binPoly (3 * n + 1)).coeff ((i - 1) + 1) = 0 := by rw [hi1]; exact hf3n_i
      rw [hfn_im1, hfn_i', hf3n_i']
      norm_num
    have hrhs : ((2 - Polynomial.X) * syracuseCarryPoly n).coeff i =
        2 * (syracuseCarryPoly n).coeff i - (syracuseCarryPoly n).coeff (i - 1) := by
      have hi1 : (i - 1) + 1 = i := by omega
      have hr_mul : (2 - Polynomial.X) * syracuseCarryPoly n =
          2 * syracuseCarryPoly n - Polynomial.X * syracuseCarryPoly n := by ring
      rw [hr_mul, Polynomial.coeff_sub, ← hi1, Polynomial.coeff_X_mul, Polynomial.coeff_ofNat_mul]
      rw [hi1]
    rw [hlhs, hrhs] at hc
    linarith
  let N := (syracuseCarryPoly n).natDegree + L + 3
  have hdown : ∀ d : ℕ, ∀ k : ℕ, L + 1 ≤ k → k + d = N → (syracuseCarryPoly n).coeff k = 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk hsum
      have hk_gt : (syracuseCarryPoly n).natDegree < k := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt
    | succ d ih =>
      intro k hk hsum
      have hk1_zero : (syracuseCarryPoly n).coeff (k + 1) = 0 :=
        ih (k + 1) (by omega) (by omega)
      have hrec := hrecur (k + 1) (by omega)
      rw [hk1_zero, mul_zero] at hrec
      simpa using hrec.symm
  intro k hk
  by_cases hkn : k ≤ N
  · exact hdown (N - k) k hk (by omega)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Theorem 6 (Twin Top-Carry Coefficient Law & Forbidden `L - 1` Degree Dichotomy):**
For every odd integer `n` (`L := bitLength2 n`):
1. `coeff_{L-1}(Q_n) = coeff_L(Q_n) = (topCarry n : ℤ) - 1`;
2. `coeff_i(Q_n) = 0` for all `i > L`;
forcing `Q_n` to never have degree `L - 1`: either `topCarry n = 2` (twin `1`s at `L - 1, L`) or
`topCarry n = 1` (all coefficients `≥ L - 1` vanish). -/
theorem top_carry_twin_bit_and_degree_dichotomy {n : ℕ} (hodd : n % 2 = 1) :
    let L := bitLength2 n
    (syracuseCarryPoly n).coeff (L - 1) = (topCarry n : ℤ) - 1 ∧
    (syracuseCarryPoly n).coeff L = (topCarry n : ℤ) - 1 ∧
    (∀ i > L, (syracuseCarryPoly n).coeff i = 0) ∧
    (syracuseCarryPoly n).coeff (L - 1) = (syracuseCarryPoly n).coeff L := by
  intro L
  have hn_pos : 0 < n := by omega
  have hL1 : 1 ≤ L := bitLength2_pos_of_ne_zero (by omega)
  obtain ⟨hn_lo, hn_hi⟩ := bitLength2_bounds hn_pos
  have h3n_pos : 0 < 3 * n + 1 := by omega
  obtain ⟨h3n_lo, h3n_hi⟩ := bitLength2_bounds h3n_pos
  have hn_loL : 2 ^ (L - 1) ≤ n := hn_lo
  have hn_hiL : n < 2 ^ L := hn_hi
  have htc : topCarry n = 1 ∨ topCarry n = 2 := by
    have hL_eq : (L - 1) + 1 = L := by omega
    have hpL : 2 ^ L ≤ 3 * n + 1 := by
      have hp_pow : 2 ^ L = 2 * 2 ^ (L - 1) := by
        calc 2 ^ L = 2 ^ ((L - 1) + 1) := congrArg (2 ^ ·) hL_eq.symm
          _ = 2 * 2 ^ (L - 1) := by rw [pow_succ']
      omega
    have hpL2 : 3 * n + 1 < 2 ^ (L + 2) := by
      have h4 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
      omega
    have hL3_ge : L + 1 ≤ bitLength2 (3 * n + 1) := by
      by_contra hlt
      have hle : bitLength2 (3 * n + 1) ≤ L := by omega
      have hp : 2 ^ bitLength2 (3 * n + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hle
      omega
    have hL3_le : bitLength2 (3 * n + 1) ≤ L + 2 := by
      by_contra hlt
      have hge : L + 2 ≤ bitLength2 (3 * n + 1) - 1 := by omega
      have hp : 2 ^ (L + 2) ≤ 2 ^ (bitLength2 (3 * n + 1) - 1) := Nat.pow_le_pow_right (by decide) hge
      omega
    unfold topCarry
    omega
  obtain ⟨hid, _, _⟩ := syracuse_frey_carry_curve_identity_and_unique hodd
  have h3n_eq : 2 ^ padicValNat 2 (3 * n + 1) * syracuseOdd n = 3 * n + 1 := by
    unfold syracuseOdd
    refine Nat.mul_div_cancel' ?_
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
  have hid2 : (Polynomial.X + 1) * binPoly n + 1 - binPoly (3 * n + 1) =
      (2 - Polynomial.X) * syracuseCarryPoly n := by
    rw [← h3n_eq, binPoly_two_pow_mul]
    exact hid
  have hQ_zero_above : ∀ i > L, (syracuseCarryPoly n).coeff i = 0 :=
    fun i hi => coeff_Q_zero_above_L hodd i hi
  have hQ_Lp1 : (syracuseCarryPoly n).coeff (L + 1) = 0 := hQ_zero_above (L + 1) (by omega)
  have hc_Lp1 := congrArg (fun p : Polynomial ℤ => p.coeff (L + 1)) hid2
  have hfn_L : (binPoly n).coeff L = 0 := coeff_binPoly_lt_two_pow hn_hi
  have hfn_Lp1 : (binPoly n).coeff (L + 1) = 0 :=
    coeff_binPoly_lt_two_pow (lt_of_lt_of_le hn_hi (Nat.pow_le_pow_right (by decide) (by omega)))
  have hlhs_Lp1 : ((Polynomial.X + 1) * binPoly n + 1 - binPoly (3 * n + 1)).coeff (L + 1) =
      -(binPoly (3 * n + 1)).coeff (L + 1) := by
    have hid_mul : (Polynomial.X + 1) * binPoly n = Polynomial.X * binPoly n + binPoly n := by ring
    have hLp1_ne0 : L + 1 ≠ 0 := by omega
    rw [hid_mul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_mul, Polynomial.coeff_one]
    simp only [hLp1_ne0, ↓reduceIte, add_zero, hfn_L, hfn_Lp1]
    ring
  have hrhs_Lp1 : ((2 - Polynomial.X) * syracuseCarryPoly n).coeff (L + 1) =
      -(syracuseCarryPoly n).coeff L := by
    have hr_mul : (2 - Polynomial.X) * syracuseCarryPoly n =
        2 * syracuseCarryPoly n - Polynomial.X * syracuseCarryPoly n := by ring
    rw [hr_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_ofNat_mul, hQ_Lp1]
    ring
  rw [hlhs_Lp1, hrhs_Lp1] at hc_Lp1
  have hQ_L_eq : (syracuseCarryPoly n).coeff L = (binPoly (3 * n + 1)).coeff (L + 1) := by linarith
  have hc_L := congrArg (fun p : Polynomial ℤ => p.coeff L) hid2
  have hfn_Lm1 : (binPoly n).coeff (L - 1) = 1 := by
    apply coeff_binPoly_dyadic_shell hn_lo
    rw [show L - 1 + 1 = L by omega]
    exact hn_hi
  have hlhs_L : ((Polynomial.X + 1) * binPoly n + 1 - binPoly (3 * n + 1)).coeff L =
      1 - (binPoly (3 * n + 1)).coeff L := by
    have hL_succ : (L - 1) + 1 = L := by omega
    have hL_ne0 : L ≠ 0 := by omega
    have h1_z : (1 : Polynomial ℤ).coeff L = 0 := by simp [Polynomial.coeff_one, hL_ne0]
    have hid_mul : (Polynomial.X + 1) * binPoly n = Polynomial.X * binPoly n + binPoly n := by ring
    rw [hid_mul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
      h1_z, add_zero, ← hL_succ, Polynomial.coeff_X_mul]
    rw [hfn_Lm1, hL_succ, hfn_L]
    ring
  have hrhs_L : ((2 - Polynomial.X) * syracuseCarryPoly n).coeff L =
      2 * (syracuseCarryPoly n).coeff L - (syracuseCarryPoly n).coeff (L - 1) := by
    have hL_succ : (L - 1) + 1 = L := by omega
    have hr_mul : (2 - Polynomial.X) * syracuseCarryPoly n =
        2 * syracuseCarryPoly n - Polynomial.X * syracuseCarryPoly n := by ring
    rw [hr_mul, Polynomial.coeff_sub, ← hL_succ, Polynomial.coeff_X_mul, Polynomial.coeff_ofNat_mul, hL_succ]
  rw [hlhs_L, hrhs_L] at hc_L
  rcases htc with htc1 | htc2
  · have hL3 : bitLength2 (3 * n + 1) = L + 1 := by
      unfold topCarry at htc1; omega
    have h3n_lt : 3 * n + 1 < 2 ^ (L + 1) := by rw [← hL3]; exact h3n_hi
    have h3n_ge : 2 ^ L ≤ 3 * n + 1 := by
      have hexp : bitLength2 (3 * n + 1) - 1 = L := by rw [hL3]; omega
      rw [hexp] at h3n_lo
      exact h3n_lo
    have hbit_Lp1 : (binPoly (3 * n + 1)).coeff (L + 1) = 0 := coeff_binPoly_lt_two_pow h3n_lt
    have hbit_L : (binPoly (3 * n + 1)).coeff L = 1 := coeff_binPoly_dyadic_shell h3n_ge h3n_lt
    have hQL : (syracuseCarryPoly n).coeff L = 0 := by linarith
    have hQLm1 : (syracuseCarryPoly n).coeff (L - 1) = 0 := by linarith
    refine ⟨?_, ?_, hQ_zero_above, ?_⟩
    · rw [hQLm1, htc1]; norm_num
    · rw [hQL, htc1]; norm_num
    · rw [hQLm1, hQL]
  · have hL3 : bitLength2 (3 * n + 1) = L + 2 := by
      unfold topCarry at htc2; omega
    have h3n_ge : 2 ^ (L + 1) ≤ 3 * n + 1 := by
      have hexp : bitLength2 (3 * n + 1) - 1 = L + 1 := by rw [hL3]; omega
      rw [hexp] at h3n_lo
      exact h3n_lo
    have h3n_lt : 3 * n + 1 < 2 ^ (L + 2) := by rw [← hL3]; exact h3n_hi
    have hbit_Lp1 : (binPoly (3 * n + 1)).coeff (L + 1) = 1 :=
      coeff_binPoly_dyadic_shell h3n_ge h3n_lt
    have hbit_L : (binPoly (3 * n + 1)).coeff L = 0 := by
      let q := (3 * n + 1) - 2 ^ (L + 1)
      have hq_lt : q < 2 ^ L := by
        have hp1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
        have h4 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
        dsimp [q]; omega
      have hdec : 3 * n + 1 = 2 ^ (L + 1) * 1 + q := by dsimp [q]; omega
      have hrec_split : ∀ (m a b : ℕ), b < 2 ^ m → binPoly (2 ^ m * a + b) =
          Polynomial.X ^ m * binPoly a + binPoly b := by
        intro m
        induction m with
        | zero =>
          intro a b hb
          have hb0 : b = 0 := by simp at hb; exact hb
          subst hb0; simp
        | succ m ihm =>
          intro a b hb
          rw [binPoly_step_decomp (2 ^ (m + 1) * a + b)]
          have hm_ev : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          have hmod : (2 ^ (m + 1) * a + b) % 2 = b % 2 := by
            rw [hm_ev, mul_assoc]
            generalize 2 ^ m * a = x
            omega
          have hdiv : (2 ^ (m + 1) * a + b) / 2 = 2 ^ m * a + b / 2 := by
            rw [hm_ev, mul_assoc]
            generalize 2 ^ m * a = x
            omega
          have hblt : b / 2 < 2 ^ m := by rw [pow_succ'] at hb; omega
          rw [hmod, hdiv, ihm a (b / 2) hblt, binPoly_step_decomp b]
          rw [pow_succ']
          ring
      have hpoly_eq : binPoly (3 * n + 1) = Polynomial.X ^ (L + 1) * binPoly 1 + binPoly q := by
        rw [hdec]
        exact hrec_split (L + 1) 1 q (by rw [pow_succ']; omega)
      rw [hpoly_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
      have hnle : ¬ (L + 1 ≤ L) := by omega
      simp [hnle, coeff_binPoly_lt_two_pow hq_lt]
    have hQL : (syracuseCarryPoly n).coeff L = 1 := by linarith
    have hQLm1 : (syracuseCarryPoly n).coeff (L - 1) = 1 := by linarith
    refine ⟨?_, ?_, hQ_zero_above, ?_⟩
    · rw [hQLm1, htc2]; norm_num
    · rw [hQL, htc2]; norm_num
    · rw [hQLm1, hQL]

private lemma prod_X_add_one_binPoly_coeff_zero_of_ge {n m M i : ℕ}
    (hn : n < 2 ^ M) (hi : m + M ≤ i) :
    ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly n).coeff i = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero ?_
  intro pq hpq
  rcases Finset.mem_antidiagonal.mp hpq with hpq_sum
  by_cases hp : m < pq.1
  · rw [coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt hp, Int.natCast_zero, zero_mul]
  · have hq : M ≤ pq.2 := by omega
    have hpow : 2 ^ M ≤ 2 ^ pq.2 := Nat.pow_le_pow_right (by decide) hq
    rw [coeff_binPoly_lt_two_pow (lt_of_lt_of_le hn hpow), mul_zero]

/-- **Theorem 7 (Cycle Top-Degree Carry Telescoping & Exact `x_0` Coefficient Recovery):**
Around any `m`-step odd Syracuse cycle (`1 ≤ m`, `x m = x 0`, `S := ∑_{j<m} v_2(3 x_j + 1)`):
1. `coeff_{S-1}(Q_Ω) + ∑_{d < m + L_2(x_0)} 2^d * coeff_{S + d}((X + 1)^m * f_{x_0}) = x_0`,
   hence `coeff_{S-1}(Q_Ω) ≤ x_0` unconditionally.
2. Whenever `x_0 < 2^{S - m}` (`m ≤ S`), exact equality `coeff_{S-1}(Q_Ω) = x_0` holds! -/
theorem cycle_carry_top_telescoping_and_coeff_S_pred_recovery (m : ℕ) (hm : 1 ≤ m)
    (x : ℕ → ℕ) (hodd : ∀ t, x t % 2 = 1)
    (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) (hper : x m = x 0) :
    let partHalving := fun t => ∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)
    let S := partHalving m
    let cycleCarryPoly :=
      ∑ t ∈ Finset.range m,
        (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ partHalving t * syracuseCarryPoly (x t)
    (cycleCarryPoly.coeff (S - 1) +
        ∑ d ∈ Finset.range (m + bitLength2 (x 0)),
          (2 : ℤ) ^ d * (((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d)) =
      (x 0 : ℤ)) ∧
    (cycleCarryPoly.coeff (S - 1) ≤ (x 0 : ℤ)) ∧
    (m ≤ S → x 0 < 2 ^ (S - m) → cycleCarryPoly.coeff (S - 1) = (x 0 : ℤ)) := by
  intro partHalving S cycleCarryPoly
  have hk_pos : ∀ j, 1 ≤ padicValNat 2 (3 * x j + 1) := by
    intro j
    have hj := hodd j
    have hdvd : 2 ^ 1 ∣ 3 * x j + 1 := by omega
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd
  have hS_ge_m : m ≤ S := by
    have hpt : ∀ j ∈ Finset.range m, 1 ≤ padicValNat 2 (3 * x j + 1) := fun j _ => hk_pos j
    have hsum := Finset.sum_le_sum hpt
    simpa [S, partHalving] using hsum
  have hS_pos : 1 ≤ S := le_trans hm hS_ge_m
  let cycleBohmPoly : Polynomial ℤ :=
    ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ partHalving t
  have hB_deg : ∀ i : ℕ, S ≤ i → cycleBohmPoly.coeff i = 0 := by
    intro i hi
    dsimp [cycleBohmPoly]
    rw [sum_poly_coeff]
    refine Finset.sum_eq_zero ?_
    intro t ht
    have ht_lt : t < m := Finset.mem_range.mp ht
    have htail_ge : m - t ≤ ∑ j ∈ Finset.Ico t m, padicValNat 2 (3 * x j + 1) := by
      have hpt : ∀ j ∈ Finset.Ico t m, 1 ≤ padicValNat 2 (3 * x j + 1) := fun j _ => hk_pos j
      have hsum := Finset.sum_le_sum hpt
      simpa using hsum
    have hsplit : partHalving t + ∑ j ∈ Finset.Ico t m, padicValNat 2 (3 * x j + 1) = S := by
      dsimp [S, partHalving]
      rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt ht_lt)]
    have hpt_bound : m - 1 - t + partHalving t < S := by omega
    rw [mul_comm, Polynomial.coeff_X_pow_mul']
    split_ifs with hp
    · rw [coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · rfl
  obtain ⟨hcyc, _⟩ := syracuse_cycle_curve_and_zariski_jet_divisibility m hm x hodd hstep hper
  dsimp only at hcyc
  let K := max (m + bitLength2 (x 0)) (cycleCarryPoly.natDegree + 2)
  have hx0_lt : x 0 < 2 ^ bitLength2 (x 0) :=
    (bitLength2_bounds (by have := hodd 0; omega)).2
  have hsum_id : ∀ d ∈ Finset.range K,
      ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) -
        (binPoly (x 0)).coeff d =
      2 * cycleCarryPoly.coeff (S + d) - cycleCarryPoly.coeff (S + d - 1) := by
    intro d _
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff (S + d)) hcyc
    have hB0 : cycleBohmPoly.coeff (S + d) = 0 := hB_deg (S + d) (by omega)
    have hlhs :
        (((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * binPoly (x 0) + cycleBohmPoly).coeff (S + d) =
          ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) -
            (binPoly (x 0)).coeff d := by
      have hrew : ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * binPoly (x 0) =
          (Polynomial.X + 1) ^ m * binPoly (x 0) - Polynomial.X ^ S * binPoly (x 0) := by ring
      rw [Polynomial.coeff_add, hB0, add_zero, hrew, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
      have hSle : S ≤ S + d := Nat.le_add_right S d
      simp [hSle]
    have hrhs : ((2 - Polynomial.X) * cycleCarryPoly).coeff (S + d) =
        2 * cycleCarryPoly.coeff (S + d) - cycleCarryPoly.coeff (S + d - 1) := by
      have hSd1 : (S + d - 1) + 1 = S + d := by omega
      have hrew : (2 - Polynomial.X) * cycleCarryPoly =
          2 * cycleCarryPoly - Polynomial.X * cycleCarryPoly := by ring
      rw [hrew, Polynomial.coeff_sub, ← hSd1, Polynomial.coeff_X_mul, Polynomial.coeff_ofNat_mul, hSd1]
    rw [hlhs, hrhs] at hc
    exact hc
  have hsum_wt :
      (∑ d ∈ Finset.range K, (2 : ℤ) ^ d *
          ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d)) -
        (∑ d ∈ Finset.range K, (2 : ℤ) ^ d * (binPoly (x 0)).coeff d) =
      ∑ d ∈ Finset.range K,
        ((2 : ℤ) ^ (d + 1) * cycleCarryPoly.coeff (S + d) -
          (2 : ℤ) ^ d * cycleCarryPoly.coeff (S + d - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hpt := hsum_id d hd
    have hp1 : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ']
    calc (2 : ℤ) ^ d * ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) -
            (2 : ℤ) ^ d * (binPoly (x 0)).coeff d
        = (2 : ℤ) ^ d * (((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) -
            (binPoly (x 0)).coeff d) := by ring
      _ = (2 : ℤ) ^ d * (2 * cycleCarryPoly.coeff (S + d) - cycleCarryPoly.coeff (S + d - 1)) := by rw [hpt]
      _ = (2 : ℤ) ^ (d + 1) * cycleCarryPoly.coeff (S + d) -
            (2 : ℤ) ^ d * cycleCarryPoly.coeff (S + d - 1) := by rw [hp1]; ring
  have htel :
      (∑ d ∈ Finset.range K,
        ((2 : ℤ) ^ (d + 1) * cycleCarryPoly.coeff (S + d) -
          (2 : ℤ) ^ d * cycleCarryPoly.coeff (S + d - 1))) =
        (2 : ℤ) ^ K * cycleCarryPoly.coeff (S + K - 1) - cycleCarryPoly.coeff (S - 1) := by
    have hg : ∀ d : ℕ,
        (2 : ℤ) ^ (d + 1) * cycleCarryPoly.coeff (S + d) -
          (2 : ℤ) ^ d * cycleCarryPoly.coeff (S + d - 1) =
        ((2 : ℤ) ^ (d + 1) * cycleCarryPoly.coeff (S + (d + 1) - 1)) -
          ((2 : ℤ) ^ d * cycleCarryPoly.coeff (S + d - 1)) := by
      intro d
      rw [show S + (d + 1) - 1 = S + d by omega]
    rw [Finset.sum_congr rfl (fun d _ => hg d), Finset.sum_range_sub (fun d => (2 : ℤ) ^ d * cycleCarryPoly.coeff (S + d - 1)) K]
    simp
  have hC_top_zero : cycleCarryPoly.coeff (S + K - 1) = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega
  have hx0_eval2 : ∑ d ∈ Finset.range K, (2 : ℤ) ^ d * (binPoly (x 0)).coeff d = (x 0 : ℤ) := by
    have hK_pos : 1 ≤ K := by omega
    have hdeg_x0 : (binPoly (x 0)).natDegree < K := by
      have hle : (binPoly (x 0)).natDegree ≤ K - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        exact binPoly_coeff_eq_zero_of_bitLength2_le (by omega)
      omega
    rw [← (binPoly_coeff_zero_or_one_and_evals (x 0)).2.1, Polynomial.eval_eq_sum_range' hdeg_x0]
    refine Finset.sum_congr rfl ?_
    intro d _
    ring
  have hLHS_trunc :
      (∑ d ∈ Finset.range K, (2 : ℤ) ^ d *
          ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d)) =
        ∑ d ∈ Finset.range (m + bitLength2 (x 0)), (2 : ℤ) ^ d *
          ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro d hdK hdM
    have hd_ge : m + bitLength2 (x 0) ≤ d := by
      by_contra hlt
      exact hdM (Finset.mem_range.mpr (by omega))
    rw [prod_X_add_one_binPoly_coeff_zero_of_ge hx0_lt (by omega), mul_zero]
  rw [htel, hC_top_zero, mul_zero, zero_sub, hx0_eval2, hLHS_trunc] at hsum_wt
  have hid_final :
      cycleCarryPoly.coeff (S - 1) +
          (∑ d ∈ Finset.range (m + bitLength2 (x 0)),
            (2 : ℤ) ^ d * ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d)) =
        (x 0 : ℤ) := by
    linarith
  have hnonneg_sum : 0 ≤ ∑ d ∈ Finset.range (m + bitLength2 (x 0)),
      (2 : ℤ) ^ d * ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) := by
    refine Finset.sum_nonneg ?_
    intro d _
    apply mul_nonneg (by positivity)
    rw [Polynomial.coeff_mul]
    refine Finset.sum_nonneg ?_
    intro pq _
    apply mul_nonneg
    · rw [coeff_X_add_one_pow]; exact Int.natCast_nonneg _
    · rcases (binPoly_coeff_zero_or_one_and_evals (x 0)).1 pq.2 with h0 | h1 <;> omega
  have hle : cycleCarryPoly.coeff (S - 1) ≤ (x 0 : ℤ) := by linarith
  have heq_of_lt : m ≤ S → x 0 < 2 ^ (S - m) → cycleCarryPoly.coeff (S - 1) = (x 0 : ℤ) := by
    intro hmS hx0_sm
    have hsum0 : ∑ d ∈ Finset.range (m + bitLength2 (x 0)),
        (2 : ℤ) ^ d * ((Polynomial.X + 1 : Polynomial ℤ) ^ m * binPoly (x 0)).coeff (S + d) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro d _
      rw [prod_X_add_one_binPoly_coeff_zero_of_ge hx0_sm (by omega), mul_zero]
    linarith
  exact ⟨hid_final, hle, heq_of_lt⟩

end InvariantFilterSoundness
