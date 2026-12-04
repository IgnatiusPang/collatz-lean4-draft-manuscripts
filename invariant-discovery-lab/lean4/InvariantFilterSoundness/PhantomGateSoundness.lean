/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import InvariantFilterSoundness.SzegoMahlerSparsity
import InvariantFilterSoundness.BiRadixFrobeniusHankel

/-!
# Golden-Ratio Gibbs Phase Transition, Farkas/SOS Dual Soundness & Open-Glide Carry Pinch

Formalises Module C (`Track C` + `rust_sieve v0.4.0` kernel verifier + Problem-II bridge):
1. `golden_ratio_gibbs_and_twin_msb_boltzmann_pinch`:
   - Exact `ℤ[X]` Golden-Ratio prefix identity `(X - 1)(B - (2 - X)G) = (X^2 - X - 1)B + (2 - X)((X + 1)^m - X^S)`.
   - Exact Perron-Frobenius Gibbs expectation law at `ρ^S = (ρ + 1)^m`.
   - Spectral elimination of `S > 2 * m` (`ρ^2 - ρ - 1 < 0`) and polynomial `{1}`-uniqueness at `S = 2 * m`.
   - Universal Twin-MSB Residual-Carry Law (`R_n[L - 1 - k] = 1 ∧ R_n[L - k] = 1` when `τ(n) = 2` and `3 ≤ T_odd(n)`).
2. `f8_convex_newman_lp_phantom_barrier` (Side B Barrier):
   - Universal convexity of the `[0, 1]`-bounded Frey-carry polytope and negative Boolean defect iff `c ∈ (0, 1)`.
   - Explicit closed-form `F8` phantom on `[1, 2, 2]` (`S = 5, m = 3, F₀(2) = 23/5`) satisfying all
     3 Frey-carry step equations over `ℚ[X]` with `0 ≤ coeff ≤ 1` and strictly negative Boolean defect,
     while no integer cycle exists on `[1, 2, 2]`.
3. `farkas_positivstellensatz_dual_exclusion_soundness` (Side A Dual Soundness):
   - Reusable kernel verifier for exact rational Farkas box certificates, `{0, 1}`-Boolean quadratic
     Positivstellensatz multipliers, and exact rational `LDL^T` PSD blocks exported by `rust_sieve`.
4. `open_glide_super_two_root_and_carry_pinch` (Problem-II Divergent-Orbit / Glide Bridge):
   - Pure `k = 1` glide bound `2^t ∣ (x₀ + 1)`.
   - Super-`2` root existence (`2 < ρ_t`) for `2^P < 3^t`, carry sign-flip `(ρ_t - 2) > 0` along open
     Syracuse trajectories, and concrete `x₀ = 27` (`t = 4, P = 5`) verification.
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

private lemma mul_geomPoly_eq_X_pow_sub_one (d : ℕ) :
    (Polynomial.X - 1 : Polynomial ℤ) * geomPoly d = Polynomial.X ^ d - 1 := by
  induction d with
  | zero => simp [geomPoly]
  | succ d ih =>
    rw [geomPoly]
    calc (Polynomial.X - 1) * (1 + Polynomial.X * geomPoly d)
        = (Polynomial.X - 1) + Polynomial.X * ((Polynomial.X - 1) * geomPoly d) := by ring
      _ = (Polynomial.X - 1) + Polynomial.X * (Polynomial.X ^ d - 1) := by rw [ih]
      _ = Polynomial.X ^ (d + 1) - 1 := by rw [pow_succ']; ring

private lemma prefix_diff_telescoping (m : ℕ) (k : ℕ → ℕ) :
    (∑ t ∈ Finset.range m,
      (Polynomial.X + 1 : Polynomial ℤ) ^ (m - 1 - t) *
        (Polynomial.X ^ (∑ j ∈ Finset.range (t + 1), k j) -
          Polynomial.X ^ (∑ j ∈ Finset.range t, k j))) =
      (Polynomial.X ^ (∑ j ∈ Finset.range m, k j) - (Polynomial.X + 1) ^ m) +
        Polynomial.X * (∑ t ∈ Finset.range m,
          (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ (∑ j ∈ Finset.range t, k j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let P := fun t => ∑ j ∈ Finset.range t, k j
    set Pm_lhs : Polynomial ℤ := ∑ t ∈ Finset.range m,
      (Polynomial.X + 1) ^ (m - 1 - t) * (Polynomial.X ^ P (t + 1) - Polynomial.X ^ P t)
    set Bm : Polynomial ℤ := ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t
    have hL_succ :
        (∑ t ∈ Finset.range (m + 1),
          (Polynomial.X + 1 : Polynomial ℤ) ^ (m + 1 - 1 - t) * (Polynomial.X ^ P (t + 1) - Polynomial.X ^ P t)) =
          (Polynomial.X + 1) * Pm_lhs + (Polynomial.X ^ P (m + 1) - Polynomial.X ^ P m) := by
      rw [Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero, one_mul]
      congr 1
      dsimp [Pm_lhs]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t ht
      have htm : t < m := Finset.mem_range.mp ht
      have hexp : m - t = (m - 1 - t) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    have hB_succ :
        (∑ t ∈ Finset.range (m + 1),
          (Polynomial.X + 1) ^ (m + 1 - 1 - t) * Polynomial.X ^ P t) =
          (Polynomial.X + 1) * Bm + Polynomial.X ^ P m := by
      rw [Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero, one_mul]
      congr 1
      dsimp [Bm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t ht
      have htm : t < m := Finset.mem_range.mp ht
      have hexp : m - t = (m - 1 - t) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    change (∑ t ∈ Finset.range (m + 1),
        (Polynomial.X + 1) ^ (m + 1 - 1 - t) * (Polynomial.X ^ P (t + 1) - Polynomial.X ^ P t)) =
      (Polynomial.X ^ P (m + 1) - (Polynomial.X + 1) ^ (m + 1)) +
        Polynomial.X * (∑ t ∈ Finset.range (m + 1),
          (Polynomial.X + 1) ^ (m + 1 - 1 - t) * Polynomial.X ^ P t)
    rw [hL_succ, ih, hB_succ, pow_succ]
    ring

private lemma geomPoly_coeff_eq_zero_of_le_clean {k i : ℕ} (hki : k ≤ i) :
    (geomPoly k).coeff i = 0 := by
  induction k generalizing i with
  | zero => simp [geomPoly]
  | succ k ih =>
    rw [geomPoly]
    cases i with
    | zero => omega
    | succ i =>
      rw [Polynomial.coeff_add, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero i)), zero_add,
        Polynomial.coeff_X_mul]
      exact ih (by omega)

/-- **Theorem 13 (Golden-Ratio Gibbs Expectation, `S ≥ 2m` Spectral/Newman Pin & Twin-MSB Law):**
1. Exact `ℤ[X]` Golden-Ratio prefix identity for all `(m, k)`:
   `(X - 1)(B - (2 - X)G) = (X^2 - X - 1)B + (2 - X)((X + 1)^m - X^S)`.
2. Along any `ρ ∈ (1, 2)` solving `ρ^S = (ρ + 1)^m`, any residual-carry lift satisfies
   `(2 - ρ)(ρ - 1) E(ρ) = (ρ^2 - ρ - 1) B(ρ)` and `E(ρ) / B(ρ) = (ρ^2 - ρ - 1)/((2 - ρ)(ρ - 1))`.
3. Whenever `S > 2 * m`, `ρ^2 - ρ - 1 < 0`, spectrally excluding non-negative residual lifts; whenever
   `S = 2 * m`, every positive odd Syracuse cycle satisfies `x t = 1` everywhere.
4. Universal Twin-MSB Residual-Carry Law: for all odd `n ≥ 3` with `3 ≤ syracuseOdd n` and
   top-carry overflow `2 ^ (bitLength2 n + 1) ≤ 3 * n + 1`, letting `L = bitLength2 n` and
   `k = padicValNat 2 (3 * n + 1)`, we have `k + 1 ≤ L` and
   `R_n.coeff (L - 1 - k) = 1 ∧ R_n.coeff (L - k) = 1`. -/
theorem golden_ratio_gibbs_and_twin_msb_boltzmann_pinch :
    (∀ (m : ℕ) (k : ℕ → ℕ),
      let P := fun t => ∑ j ∈ Finset.range t, k j
      let S := P m
      let B := ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t
      let G := ∑ t ∈ Finset.range m,
        (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t * geomPoly (k t)
      (Polynomial.X - 1) * (B - (2 - Polynomial.X) * G) =
        (Polynomial.X ^ 2 - Polynomial.X - 1) * B +
          (2 - Polynomial.X) * ((Polynomial.X + 1) ^ m - Polynomial.X ^ S)) ∧
    (∀ (m : ℕ) (k : ℕ → ℕ) (R : ℕ → Polynomial ℤ) (F₀ : Polynomial ℤ) (ρ : ℝ),
      1 ≤ m → 1 < ρ → ρ < 2 → ρ ^ (∑ j ∈ Finset.range m, k j) = (ρ + 1) ^ m →
      let P := fun t => ∑ j ∈ Finset.range t, k j
      let S := P m
      let B := ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t
      let G := ∑ t ∈ Finset.range m,
        (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t * geomPoly (k t)
      let E := ∑ t ∈ Finset.range m,
        (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ (P t + k t) * R t
      B - (2 - Polynomial.X) * (G + E) = (Polynomial.X ^ S - (Polynomial.X + 1) ^ m) * F₀ →
      0 < Polynomial.aeval ρ B ∧
      (2 - ρ) * (ρ - 1) * Polynomial.aeval ρ E = (ρ ^ 2 - ρ - 1) * Polynomial.aeval ρ B ∧
      Polynomial.aeval ρ E / Polynomial.aeval ρ B = (ρ ^ 2 - ρ - 1) / ((2 - ρ) * (ρ - 1))) ∧
    (∀ (S m : ℕ) (ρ : ℝ), 1 ≤ m → 2 * m < S → 1 < ρ → ρ ^ S = (ρ + 1) ^ m →
      ρ ^ 2 - ρ - 1 < 0) ∧
    (∀ (m : ℕ) (x : ℕ → ℕ), 1 ≤ m →
      (∀ t, 1 ≤ x t ∧ x t % 2 = 1) →
      (∀ t, x (t + 1) = syracuseOdd (x t)) →
      x m = x 0 →
      (∑ j ∈ Finset.range m, padicValNat 2 (3 * x j + 1)) = 2 * m →
      ∀ t, x t = 1) ∧
    (∀ n : ℕ, 3 ≤ n → n % 2 = 1 → 3 ≤ syracuseOdd n →
      2 ^ (bitLength2 n + 1) ≤ 3 * n + 1 →
      let L := bitLength2 n
      let k := padicValNat 2 (3 * n + 1)
      k + 1 ≤ L ∧
      (syracuseResidualCarryPoly n).coeff (L - 1 - k) = 1 ∧
      (syracuseResidualCarryPoly n).coeff (L - k) = 1) := by
  have hprefix : ∀ (m : ℕ) (k : ℕ → ℕ),
      let P := fun t => ∑ j ∈ Finset.range t, k j
      let S := P m
      let B := ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t
      let G := ∑ t ∈ Finset.range m,
        (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t * geomPoly (k t)
      (Polynomial.X - 1) * (B - (2 - Polynomial.X) * G) =
        (Polynomial.X ^ 2 - Polynomial.X - 1) * B +
          (2 - Polynomial.X) * ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) := by
    intro m k P S B G
    have hXG : (Polynomial.X - 1) * G =
        ∑ t ∈ Finset.range m,
          (Polynomial.X + 1) ^ (m - 1 - t) * (Polynomial.X ^ P (t + 1) - Polynomial.X ^ P t) := by
      dsimp [G]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t _
      have hP1 : P (t + 1) = P t + k t := by simp [P, Finset.sum_range_succ]
      rw [mul_left_comm, mul_assoc ((Polynomial.X + 1) ^ (m - 1 - t)), mul_geomPoly_eq_X_pow_sub_one]
      rw [hP1, pow_add]
      ring
    have htel := prefix_diff_telescoping m k
    rw [mul_sub, mul_left_comm (Polynomial.X - 1) (2 - Polynomial.X) G, hXG, htel]
    change (Polynomial.X - 1) * B -
        (2 - Polynomial.X) * (Polynomial.X ^ S - (Polynomial.X + 1) ^ m + Polynomial.X * B) =
      (Polynomial.X ^ 2 - Polynomial.X - 1) * B +
        (2 - Polynomial.X) * ((Polynomial.X + 1) ^ m - Polynomial.X ^ S)
    ring
  refine ⟨hprefix, ?_, ?_, ?_, ?_⟩
  · intro m k R F₀ ρ hm hρ1 hρ2 hρ P S B G E hid
    have hB_ge1 : 1 ≤ Polynomial.aeval ρ B := by
      have hsum : Polynomial.aeval ρ B =
          ∑ t ∈ Finset.range m, (ρ + 1) ^ (m - 1 - t) * ρ ^ P t := by
        dsimp [B]
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro t _
        simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, map_one]
      rw [hsum]
      have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hρ_nn : 0 ≤ ρ := by linarith
      have hρ1_nn : 0 ≤ ρ + 1 := by linarith
      have hterm := Finset.single_le_sum
        (f := fun t => (ρ + 1) ^ (m - 1 - t) * ρ ^ P t)
        (fun t _ => mul_nonneg (pow_nonneg hρ1_nn _) (pow_nonneg hρ_nn _)) h0
      have hval0 : (ρ + 1) ^ (m - 1 - 0) * ρ ^ P 0 = (ρ + 1) ^ (m - 1) := by
        simp [P]
      have hp1 : 1 ≤ (ρ + 1) ^ (m - 1) := one_le_pow₀ (by linarith)
      rw [hval0] at hterm
      exact le_trans hp1 hterm
    have hB_pos : 0 < Polynomial.aeval ρ B := by linarith
    have hev_id := congrArg (Polynomial.aeval ρ) hid
    have hev_pref := congrArg (Polynomial.aeval ρ) (hprefix m k)
    simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, Polynomial.aeval_X] at hev_id hev_pref
    change Polynomial.aeval ρ B - (2 - ρ) * (Polynomial.aeval ρ G + Polynomial.aeval ρ E) =
      (ρ ^ S - (ρ + 1) ^ m) * Polynomial.aeval ρ F₀ at hev_id
    change (ρ - 1) * (Polynomial.aeval ρ B - (2 - ρ) * Polynomial.aeval ρ G) =
      (ρ ^ 2 - ρ - 1) * Polynomial.aeval ρ B + (2 - ρ) * ((ρ + 1) ^ m - ρ ^ S) at hev_pref
    have hρS' : ρ ^ S = (ρ + 1) ^ m := hρ
    rw [hρS', sub_self, zero_mul] at hev_id
    rw [hρS', sub_self, mul_zero, add_zero] at hev_pref
    have hgibbs : (2 - ρ) * (ρ - 1) * Polynomial.aeval ρ E = (ρ ^ 2 - ρ - 1) * Polynomial.aeval ρ B := by
      linear_combination (ρ - 1) * (-hev_id) + hev_pref
    refine ⟨hB_pos, hgibbs, ?_⟩
    have h2r_ne : (2 - ρ) * (ρ - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    have hB_ne : Polynomial.aeval ρ B ≠ 0 := hB_pos.ne'
    rw [div_eq_div_iff hB_ne h2r_ne]
    linarith [hgibbs]
  · intro S m ρ _hm hSm hρ1 hρ_eq
    by_contra hle
    have hge : ρ + 1 ≤ ρ ^ 2 := by linarith
    have hm_pow : (ρ + 1) ^ m ≤ (ρ ^ 2) ^ m := pow_le_pow_left₀ (by linarith) hge m
    have h2m_lt : ρ ^ (2 * m) < ρ ^ S :=
      pow_lt_pow_right₀ hρ1 hSm
    rw [← pow_mul] at hm_pow
    linarith [hρ_eq, hm_pow, h2m_lt]
  · intro m x hm hx hstep hper hS2m
    have hadj_ge2 : ∀ t : ℕ, adjOnes2 (x t) = 0 → 2 ≤ padicValNat 2 (3 * x t + 1) := by
      intro t hadj
      have hodd : x t % 2 = 1 := (hx t).2
      have hmod4 : x t % 4 ≠ 3 := by
        intro hm4
        have hstep_adj := adjOnes2_step (by have := (hx t).1; omega : x t ≠ 0)
        rw [hm4] at hstep_adj
        simp at hstep_adj
        omega
      have hdiv4 : 4 ∣ 3 * x t + 1 := by omega
      have h2_2 : 2 ^ 2 ∣ 3 * x t + 1 := by simpa using hdiv4
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by have := (hx t).1; omega)).mp h2_2
    have hR0_all : ∀ t < m, syracuseResidualCarryPoly (x t) = 0 := by
      obtain ⟨_, ρ, hρ1, hρ2, hρ_eq⟩ :=
        perron_frobenius_characteristic_root_unique (S := ∑ j ∈ Finset.range m, padicValNat 2 (3 * x j + 1))
          (m := m) hm
          (by
            rw [hS2m]
            have h34 : 3 ^ m < 4 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
            simpa [pow_mul] using h34)
      have hρ_pos : 0 < ρ := by linarith
      have hρ2_eq : ρ ^ 2 = ρ + 1 := by
        have h1 : (ρ ^ 2) ^ m = (ρ + 1) ^ m := by
          rw [← pow_mul, ← hS2m, hρ_eq]
        exact (pow_left_inj₀ (by positivity) (by positivity) (by omega)).mp h1
      have hcyc := syracuse_cycle_curve_and_zariski_jet_divisibility m hm x
        (fun t => (hx t).2) hstep hper
      set P := fun t => ∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)
      have hQ_decomp :
          (∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) *
            Polynomial.X ^ P t * syracuseCarryPoly (x t)) =
          (∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) *
            Polynomial.X ^ P t * geomPoly (padicValNat 2 (3 * x t + 1))) +
          (∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) *
            Polynomial.X ^ (P t + padicValNat 2 (3 * x t + 1)) * syracuseResidualCarryPoly (x t)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro t _
        have hdec := (syracuse_carry_cyclotomic_prefix_decomp (hx t).2).1
        change _ = (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t *
            geomPoly (padicValNat 2 (3 * x t + 1)) +
          (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ (P t + padicValNat 2 (3 * x t + 1)) *
            binPoly (syracuseResidualCarryInt (x t))
        rw [hdec, pow_add]
        unfold syracuseResidualCarryInt
        ring
      have heq_cyc :
          (∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t) -
          (2 - Polynomial.X) *
            ((∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t *
                geomPoly (padicValNat 2 (3 * x t + 1))) +
              (∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) *
                Polynomial.X ^ (P t + padicValNat 2 (3 * x t + 1)) *
                syracuseResidualCarryPoly (x t))) =
          (Polynomial.X ^ P m - (Polynomial.X + 1) ^ m) * binPoly (x 0) := by
        rw [← hQ_decomp]
        linear_combination hcyc.1
      have hgibbs_eq := (hprefix m (fun j => padicValNat 2 (3 * x j + 1)))
      have hev_cyc := congrArg (Polynomial.aeval ρ) heq_cyc
      have hev_pref := congrArg (Polynomial.aeval ρ) hgibbs_eq
      simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, Polynomial.aeval_X] at hev_cyc hev_pref
      rw [hρ_eq] at hev_cyc hev_pref
      simp only [sub_self, zero_mul, mul_zero, add_zero] at hev_cyc hev_pref
      have hφ0 : ρ ^ 2 - ρ - 1 = 0 := by linarith [hρ2_eq]
      rw [hφ0, zero_mul] at hev_pref
      have hE0 :
          (2 - ρ) * (ρ - 1) *
            Polynomial.aeval ρ (∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) *
              Polynomial.X ^ (P t + padicValNat 2 (3 * x t + 1)) *
              syracuseResidualCarryPoly (x t)) = 0 := by
        linear_combination (ρ - 1) * (-hev_cyc) + hev_pref
      have h2r_ne : (2 - ρ) * (ρ - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
      have hsum_0 :
          ∑ t ∈ Finset.range m, (ρ + 1) ^ (m - 1 - t) *
              ρ ^ (P t + padicValNat 2 (3 * x t + 1)) *
              Polynomial.aeval ρ (syracuseResidualCarryPoly (x t)) = 0 := by
        have h0 := (mul_eq_zero.mp hE0).resolve_left h2r_ne
        rw [map_sum] at h0
        simpa [map_mul, map_pow, map_add, map_one, Polynomial.aeval_X] using h0
      have hbin_nn : ∀ n : ℕ, 0 ≤ Polynomial.aeval ρ (binPoly n) := by
        intro n
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
        refine Finset.sum_nonneg ?_
        intro i _
        have hc := (binPoly_coeff_zero_or_one_and_evals n).1 i
        have hcn : 0 ≤ ((binPoly n).coeff i : ℝ) := by rcases hc with h | h <;> simp [h]
        exact mul_nonneg hcn (pow_nonneg hρ_pos.le i)
      have hterm_nn : ∀ t ∈ Finset.range m,
          0 ≤ (ρ + 1) ^ (m - 1 - t) * ρ ^ (P t + padicValNat 2 (3 * x t + 1)) *
            Polynomial.aeval ρ (syracuseResidualCarryPoly (x t)) := by
        intro t _
        exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ_pos.le _))
          (hbin_nn _)
      intro t ht
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_0 t (Finset.mem_range.mpr ht)
      have hwt_pos : 0 < (ρ + 1) ^ (m - 1 - t) * ρ ^ (P t + padicValNat 2 (3 * x t + 1)) :=
        mul_pos (pow_pos (by linarith) _) (pow_pos hρ_pos _)
      have hR_val0 : Polynomial.aeval ρ (syracuseResidualCarryPoly (x t)) = 0 :=
        (mul_eq_zero.mp ht0).resolve_left hwt_pos.ne'
      by_contra hne0
      have hne_int : syracuseResidualCarryInt (x t) ≠ 0 := by
        intro hz
        apply hne0
        simp [syracuseResidualCarryPoly, hz]
      have h1_le := (szego_lsb_msb_dual_arc_coupling (syracuseResidualCarryInt (x t)) 0).2 ρ
        (Nat.pos_of_ne_zero hne_int) hρ1 |>.1
      have hpow_ge1 : 1 ≤ ρ ^ (bitLength2 (syracuseResidualCarryInt (x t)) - 1) :=
        one_le_pow₀ hρ1.le
      unfold syracuseResidualCarryPoly at hR_val0
      linarith
    have hk_ge2 : ∀ t ∈ Finset.range m, 2 ≤ padicValNat 2 (3 * x t + 1) := by
      intro t ht
      have hadj := ((residual_carry_fibbinary_and_paired_run_rigidity (hx t).2).1).mp
        (hR0_all t (Finset.mem_range.mp ht))
      exact hadj_ge2 t hadj
    have hk_eq2 : ∀ t ∈ Finset.range m, padicValNat 2 (3 * x t + 1) = 2 := by
      intro t ht
      by_contra hne2
      have hgt2 : 3 ≤ padicValNat 2 (3 * x t + 1) := by
        have := hk_ge2 t ht
        omega
      have hge_sum :
          ∑ j ∈ Finset.range m, 2 <
            ∑ j ∈ Finset.range m, padicValNat 2 (3 * x j + 1) := by
        refine Finset.sum_lt_sum hk_ge2 ⟨t, ht, by omega⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm m 2] at hge_sum
      omega
    have hx_rec : ∀ t < m, 4 * x (t + 1) = 3 * x t + 1 := by
      intro t ht
      have hpow_eq : 2 ^ padicValNat 2 (3 * x t + 1) * x (t + 1) = 3 * x t + 1 := by
        rw [hstep t]
        unfold syracuseOdd
        refine Nat.mul_div_cancel' ?_
        rw [Nat.padicValNat_def]
        exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by have := (hx t).1; omega)).mpr le_rfl
      rw [hk_eq2 t (Finset.mem_range.mpr ht)] at hpow_eq
      simpa using hpow_eq
    have hx_sub : ∀ t ≤ m, 4 ^ t * (x t - 1) = 3 ^ t * (x 0 - 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro htm
        have ih' := ih (by omega)
        have hxrec := hx_rec t (by omega)
        have hx_t1 : 1 ≤ x t := (hx t).1
        have hx_s1 : 1 ≤ x (t + 1) := (hx (t + 1)).1
        have hx_01 : 1 ≤ x 0 := (hx 0).1
        have hstep_sub : 4 * (x (t + 1) - 1) = 3 * (x t - 1) := by omega
        calc 4 ^ (t + 1) * (x (t + 1) - 1)
            = 4 ^ t * (4 * (x (t + 1) - 1)) := by rw [pow_succ]; ring
          _ = 4 ^ t * (3 * (x t - 1)) := by rw [hstep_sub]
          _ = 3 * (4 ^ t * (x t - 1)) := by ring
          _ = 3 * (3 ^ t * (x 0 - 1)) := by rw [ih']
          _ = 3 ^ (t + 1) * (x 0 - 1) := by rw [pow_succ]; ring
    have hx0_1 : x 0 = 1 := by
      have hm_eq := hx_sub m le_rfl
      rw [hper] at hm_eq
      have h34 : 3 ^ m < 4 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
      have hx0_ge : 1 ≤ x 0 := (hx 0).1
      have hdiff0 : x 0 - 1 = 0 := by
        by_contra hne
        have hpos : 0 < x 0 - 1 := Nat.pos_of_ne_zero hne
        have hlt : 3 ^ m * (x 0 - 1) < 4 ^ m * (x 0 - 1) := Nat.mul_lt_mul_of_pos_right h34 hpos
        omega
      omega
    have hx_all1 : ∀ t, x t = 1 := by
      have hsyr1 : syracuseOdd 1 = 1 := by
        unfold syracuseOdd
        have hp2 : padicValNat 2 4 = 2 := by
          rw [Nat.padicValNat_def]
          refine le_antisymm ?_ ?_
          · by_contra hgt
            have h3 : 3 ≤ multiplicity 2 4 := by omega
            have hd := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) (by decide)).mpr h3
            norm_num at hd
          · exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mp (by decide : 2 ^ 2 ∣ 4)
        rw [show 3 * 1 + 1 = 4 by decide, hp2]
        decide
      intro t
      induction t with
      | zero => exact hx0_1
      | succ t ih => rw [hstep t, ih, hsyr1]
    exact hx_all1
  · intro n hn3 hodd hT3 hov L k
    have hn_pos : 0 < n := by omega
    have hL1 : 1 ≤ L := bitLength2_pos_of_ne_zero (by omega)
    obtain ⟨_, hn_hi⟩ := bitLength2_bounds hn_pos
    have h3n_pos : 0 < 3 * n + 1 := by omega
    obtain ⟨_, h3n_hi⟩ := bitLength2_bounds h3n_pos
    have hpow_eq : 2 ^ k * syracuseOdd n = 3 * n + 1 := by
      unfold syracuseOdd
      refine Nat.mul_div_cancel' ?_
      dsimp [k]
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
    have hk_lt_L : k + 1 ≤ L := by
      have h3_2k : 3 * 2 ^ k ≤ 3 * n + 1 := by
        calc 3 * 2 ^ k = 2 ^ k * 3 := by ring
          _ ≤ 2 ^ k * syracuseOdd n := Nat.mul_le_mul_left _ hT3
          _ = 3 * n + 1 := hpow_eq
      have h3n_lt : 3 * n + 1 < 3 * 2 ^ L := by linarith [hn_hi]
      have h3_lt : 3 * 2 ^ k < 3 * 2 ^ L := lt_of_le_of_lt h3_2k h3n_lt
      have h2k_lt : 2 ^ k < 2 ^ L := Nat.lt_of_mul_lt_mul_left h3_lt
      by_contra hge
      have hLk : L ≤ k := by omega
      have hpow_le : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hLk
      omega
    have hL_3n : bitLength2 (3 * n + 1) ≤ L + 2 := by
      have hlt : 3 * n + 1 < 2 ^ (L + 2) := by
        rw [pow_add]
        have hn_hi' : n < 2 ^ L := hn_hi
        omega
      by_contra hgt
      have hle : L + 2 ≤ bitLength2 (3 * n + 1) - 1 := by omega
      obtain ⟨h3lo, _⟩ := bitLength2_bounds h3n_pos
      have hpow : 2 ^ (L + 2) ≤ 2 ^ (bitLength2 (3 * n + 1) - 1) :=
        Nat.pow_le_pow_right (by decide) hle
      omega
    have hL_3n_lo : L + 2 ≤ bitLength2 (3 * n + 1) := by
      by_contra hlt
      have hle : bitLength2 (3 * n + 1) ≤ L + 1 := by omega
      have hpow : 2 ^ bitLength2 (3 * n + 1) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) hle
      exact Nat.not_lt.mpr hpow (lt_of_le_of_lt hov h3n_hi)
    have htc2 : topCarry n = 2 := by
      unfold topCarry
      omega
    have htwin := top_carry_twin_bit_and_degree_dichotomy hodd
    rw [htc2] at htwin
    have hQ_dec := (syracuse_carry_cyclotomic_prefix_decomp hodd).1
    have hc_lm1 : (syracuseCarryPoly n).coeff (L - 1) =
        (syracuseResidualCarryPoly n).coeff (L - 1 - k) := by
      have heq := congrArg (fun p : Polynomial ℤ => p.coeff (L - 1)) hQ_dec
      rw [Polynomial.coeff_add, geomPoly_coeff_eq_zero_of_le_clean (by omega), zero_add,
        Polynomial.coeff_X_pow_mul'] at heq
      have hkle : padicValNat 2 (3 * n + 1) ≤ L - 1 := by omega
      simp only [hkle, ↓reduceIte] at heq
      simpa [syracuseResidualCarryPoly, syracuseResidualCarryInt] using heq
    have hc_l : (syracuseCarryPoly n).coeff L =
        (syracuseResidualCarryPoly n).coeff (L - k) := by
      have heq := congrArg (fun p : Polynomial ℤ => p.coeff L) hQ_dec
      rw [Polynomial.coeff_add, geomPoly_coeff_eq_zero_of_le_clean (by omega), zero_add,
        Polynomial.coeff_X_pow_mul'] at heq
      have hkle : padicValNat 2 (3 * n + 1) ≤ L := by omega
      simp only [hkle, ↓reduceIte] at heq
      simpa [syracuseResidualCarryPoly, syracuseResidualCarryInt] using heq
    refine ⟨hk_lt_L, ?_, ?_⟩
    · rw [← hc_lm1]
      exact by simpa [L] using htwin.1
    · rw [← hc_l]
      exact by simpa [L] using htwin.2.1

/-- Convexity helper for `[0, 1]`-bounded rational polynomials. -/
def isBoxNewmanPolyQ (P : Polynomial ℚ) : Prop :=
  ∀ i : ℕ, 0 ≤ P.coeff i ∧ P.coeff i ≤ 1

private lemma boolean_defect_rat_neg_iff (c : ℚ) :
    c ^ 2 - c < 0 ↔ 0 < c ∧ c < 1 := by
  have hid : c ^ 2 - c = c * (c - 1) := by ring
  rw [hid]
  constructor
  · intro h
    by_cases hc : 0 < c
    · refine ⟨hc, ?_⟩
      by_contra hge
      have h1 : 0 ≤ c - 1 := by linarith
      linarith [mul_nonneg hc.le h1]
    · have hle : c ≤ 0 := by linarith
      have h1le : c - 1 < 0 := by linarith
      linarith [mul_nonneg_of_nonpos_of_nonpos hle h1le.le]
  · rintro ⟨hc0, hc1⟩
    nlinarith

/-- **Theorem 14 (`F8` Convex `[0, 1]`-LP Phantom Barrier, Side B Impossibility Result):**
1. Universal convexity: for every `m` and halving word `k : ℕ → ℕ`, any convex combination of
   two solutions `(F₁, R₁)` and `(F₂, R₂)` to the rational Frey-carry cycle equations in
   `[0, 1][X]` (`0 ≤ coeff ≤ 1`, `coeff 0 = 1`) again solves all cycle equations in `[0, 1][X]`,
   and strictly fractional entries suffer strictly negative Boolean defect `c^2 - c < 0 ↔ 0 < c < 1`.
2. Closed-form `F8` phantom on `[1, 2, 2]` (`S = 5, m = 3, F₀(2) = 23/5`): constructs explicit
   rational polynomials `F₀, F₁, F₂, R₀, R₁, R₂ ∈ ℚ[X]` satisfying `F_t(0) = 1`, `0 ≤ coeff ≤ 1`,
   all 3 exact Frey-carry cycle identities in `ℚ[X]`, and strict negative Boolean defect
   `c^2 - c = -1359/25600 < 0`, while no natural number cycle solves `5 * x₀ = 23`. -/
theorem f8_convex_newman_lp_phantom_barrier :
    (∀ (m : ℕ) (k : ℕ → ℕ) (F1 F2 R1 R2 : ℕ → Polynomial ℚ) (lam : ℚ),
      0 ≤ lam → lam ≤ 1 →
      (∀ t < m, (F1 t).coeff 0 = 1 ∧ (F2 t).coeff 0 = 1) →
      (∀ t < m, isBoxNewmanPolyQ (F1 t) ∧ isBoxNewmanPolyQ (F2 t) ∧
        isBoxNewmanPolyQ (R1 t) ∧ isBoxNewmanPolyQ (R2 t)) →
      (∀ t < m,
        (Polynomial.X + 1) * F1 t + 1 - Polynomial.X ^ k t * F1 ((t + 1) % m) =
          (2 - Polynomial.X) * (∑ j ∈ Finset.range (k t), Polynomial.X ^ j +
            Polynomial.X ^ k t * R1 t)) →
      (∀ t < m,
        (Polynomial.X + 1) * F2 t + 1 - Polynomial.X ^ k t * F2 ((t + 1) % m) =
          (2 - Polynomial.X) * (∑ j ∈ Finset.range (k t), Polynomial.X ^ j +
            Polynomial.X ^ k t * R2 t)) →
      let F := fun t => Polynomial.C lam * F1 t + Polynomial.C (1 - lam) * F2 t
      let R := fun t => Polynomial.C lam * R1 t + Polynomial.C (1 - lam) * R2 t
      (∀ t < m, (F t).coeff 0 = 1 ∧ isBoxNewmanPolyQ (F t) ∧ isBoxNewmanPolyQ (R t)) ∧
      (∀ t < m,
        (Polynomial.X + 1) * F t + 1 - Polynomial.X ^ k t * F ((t + 1) % m) =
          (2 - Polynomial.X) * (∑ j ∈ Finset.range (k t), Polynomial.X ^ j +
            Polynomial.X ^ k t * R t))) ∧
    (∀ c : ℚ, c ^ 2 - c < 0 ↔ 0 < c ∧ c < 1) ∧
    (∃ F₀ F₁ F₂ R₀ R₁ R₂ : Polynomial ℚ,
      F₀.coeff 0 = 1 ∧ F₁.coeff 0 = 1 ∧ F₂.coeff 0 = 1 ∧
      isBoxNewmanPolyQ F₀ ∧ isBoxNewmanPolyQ F₁ ∧ isBoxNewmanPolyQ F₂ ∧
      isBoxNewmanPolyQ R₀ ∧ isBoxNewmanPolyQ R₁ ∧ isBoxNewmanPolyQ R₂ ∧
      F₀.eval 2 = 23 / 5 ∧ F₁.eval 2 = 37 / 5 ∧ F₂.eval 2 = 29 / 5 ∧
      (Polynomial.X + 1) * F₀ + 1 - Polynomial.X ^ 1 * F₁ =
        (2 - Polynomial.X) * (1 + Polynomial.X ^ 1 * R₀) ∧
      (Polynomial.X + 1) * F₁ + 1 - Polynomial.X ^ 2 * F₂ =
        (2 - Polynomial.X) * ((1 + Polynomial.X) + Polynomial.X ^ 2 * R₁) ∧
      (Polynomial.X + 1) * F₂ + 1 - Polynomial.X ^ 2 * F₀ =
        (2 - Polynomial.X) * ((1 + Polynomial.X) + Polynomial.X ^ 2 * R₂) ∧
      (F₀.coeff 6) ^ 2 - F₀.coeff 6 < 0 ∧
      ¬ ∃ x₀ : ℕ, 2 ^ 5 * x₀ = 3 ^ 3 * x₀ + 23) := by
  refine ⟨?_, boolean_defect_rat_neg_iff, ?_⟩
  · intro m k F1 F2 R1 R2 lam hlam0 hlam1 hc0 hbox hstep1 hstep2 F R
    have hconv_box : ∀ P1 P2 : Polynomial ℚ, isBoxNewmanPolyQ P1 → isBoxNewmanPolyQ P2 →
        isBoxNewmanPolyQ (Polynomial.C lam * P1 + Polynomial.C (1 - lam) * P2) := by
      intro P1 P2 h1 h2 i
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      rcases h1 i with ⟨ha0, ha1⟩
      rcases h2 i with ⟨hb0, hb1⟩
      constructor <;> nlinarith
    refine ⟨?_, ?_⟩
    · intro t ht
      refine ⟨?_, hconv_box _ _ (hbox t ht).1 (hbox t ht).2.1,
        hconv_box _ _ (hbox t ht).2.2.1 (hbox t ht).2.2.2⟩
      dsimp [F]
      simp only [Polynomial.coeff_C_mul, (hc0 t ht).1, (hc0 t ht).2]
      ring
    · intro t ht
      dsimp [F, R]
      have hs1 := hstep1 t ht
      have hs2 := hstep2 t ht
      calc (Polynomial.X + 1) * (Polynomial.C lam * F1 t + Polynomial.C (1 - lam) * F2 t) + 1 -
              Polynomial.X ^ k t *
                (Polynomial.C lam * F1 ((t + 1) % m) + Polynomial.C (1 - lam) * F2 ((t + 1) % m))
          = Polynomial.C lam *
              ((Polynomial.X + 1) * F1 t + 1 - Polynomial.X ^ k t * F1 ((t + 1) % m)) +
            Polynomial.C (1 - lam) *
              ((Polynomial.X + 1) * F2 t + 1 - Polynomial.X ^ k t * F2 ((t + 1) % m)) := by
            simp only [Polynomial.C_sub, Polynomial.C_1]
            ring
        _ = Polynomial.C lam * ((2 - Polynomial.X) *
              (∑ j ∈ Finset.range (k t), Polynomial.X ^ j + Polynomial.X ^ k t * R1 t)) +
            Polynomial.C (1 - lam) * ((2 - Polynomial.X) *
              (∑ j ∈ Finset.range (k t), Polynomial.X ^ j + Polynomial.X ^ k t * R2 t)) := by
            rw [hs1, hs2]
        _ = (2 - Polynomial.X) * (∑ j ∈ Finset.range (k t), Polynomial.X ^ j +
              Polynomial.X ^ k t * (Polynomial.C lam * R1 t + Polynomial.C (1 - lam) * R2 t)) := by
            simp only [Polynomial.C_sub, Polynomial.C_1]
            ring
  · let F₀ : Polynomial ℚ := 1 + Polynomial.C (9 / 160) * Polynomial.X ^ 6
    let F₁ : Polynomial ℚ := 1 + Polynomial.C (1 / 10) * Polynomial.X ^ 6
    let F₂ : Polynomial ℚ := 1 + Polynomial.C (3 / 40) * Polynomial.X ^ 6
    let R₀ : Polynomial ℚ :=
      Polynomial.C (1 / 2) + Polynomial.C (1 / 4) * Polynomial.X +
      Polynomial.C (1 / 8) * Polynomial.X ^ 2 + Polynomial.C (1 / 16) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 32) * Polynomial.X ^ 4 + Polynomial.C (7 / 160) * Polynomial.X ^ 5
    let R₁ : Polynomial ℚ :=
      Polynomial.C (1 / 20) * Polynomial.X ^ 4 + Polynomial.C (3 / 40) * Polynomial.X ^ 5
    let R₂ : Polynomial ℚ :=
      Polynomial.C (3 / 80) * Polynomial.X ^ 4 + Polynomial.C (9 / 160) * Polynomial.X ^ 5
    refine ⟨F₀, F₁, F₂, R₀, R₁, R₂, ?_⟩
    have hc_monom : ∀ (a : ℚ) (d i : ℕ),
        (Polynomial.C a * Polynomial.X ^ d).coeff i = if i = d then a else 0 := by
      intro a d i
      rw [Polynomial.coeff_C_mul_X_pow]
    have hc_F : ∀ (a : ℚ), 0 ≤ a → a ≤ 1 →
        (1 + Polynomial.C a * Polynomial.X ^ 6).coeff 0 = 1 ∧
        isBoxNewmanPolyQ (1 + Polynomial.C a * Polynomial.X ^ 6) := by
      intro a ha0 ha1
      constructor
      · simp [hc_monom]
      · intro i
        rw [Polynomial.coeff_add, hc_monom, Polynomial.coeff_one]
        rcases eq_or_ne i 0 with rfl | h0
        · simp
        · by_cases h6 : i = 6 <;> simp [h0, h6]
          constructor <;> linarith
    have hc_R0 : isBoxNewmanPolyQ R₀ := by
      intro i
      dsimp [R₀]
      have hc_x : (Polynomial.C (1 / 4 : ℚ) * Polynomial.X).coeff i = if i = 1 then 1 / 4 else 0 := by
        simpa using hc_monom (1 / 4) 1 i
      simp only [Polynomial.coeff_C, hc_monom, hc_x]
      rcases eq_or_ne i 0 with rfl | h0
      · norm_num
      rcases eq_or_ne i 1 with rfl | h1
      · norm_num
      rcases eq_or_ne i 2 with rfl | h2
      · norm_num
      rcases eq_or_ne i 3 with rfl | h3
      · norm_num
      rcases eq_or_ne i 4 with rfl | h4
      · norm_num
      rcases eq_or_ne i 5 with rfl | h5
      · norm_num
      simp [h0, h1, h2, h3, h4, h5]
    have hc_R2terms : ∀ (a b : ℚ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        isBoxNewmanPolyQ (Polynomial.C a * Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 5) := by
      intro a b ha0 ha1 hb0 hb1 i
      rw [Polynomial.coeff_add, hc_monom, hc_monom]
      rcases eq_or_ne i 4 with rfl | h4
      · simp; constructor <;> linarith
      rcases eq_or_ne i 5 with rfl | h5
      · simp; constructor <;> linarith
      simp [h4, h5]
    have hF0_160 : (160 : Polynomial ℚ) * F₀ = 160 + 9 * Polynomial.X ^ 6 := by
      dsimp [F₀]
      have h9 : (160 : Polynomial ℚ) * Polynomial.C (9 / 160) = 9 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, show (160 : ℚ) * (9 / 160) = 9 by norm_num,
          Polynomial.C_ofNat]
      rw [mul_add, mul_one, ← mul_assoc, h9]
    have hF1_160 : (160 : Polynomial ℚ) * F₁ = 160 + 16 * Polynomial.X ^ 6 := by
      dsimp [F₁]
      have h16 : (160 : Polynomial ℚ) * Polynomial.C (1 / 10) = 16 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, show (160 : ℚ) * (1 / 10) = 16 by norm_num,
          Polynomial.C_ofNat]
      rw [mul_add, mul_one, ← mul_assoc, h16]
    have hF2_160 : (160 : Polynomial ℚ) * F₂ = 160 + 12 * Polynomial.X ^ 6 := by
      dsimp [F₂]
      have h12 : (160 : Polynomial ℚ) * Polynomial.C (3 / 40) = 12 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, show (160 : ℚ) * (3 / 40) = 12 by norm_num,
          Polynomial.C_ofNat]
      rw [mul_add, mul_one, ← mul_assoc, h12]
    have hR0_160 : (160 : Polynomial ℚ) * R₀ =
        80 + 40 * Polynomial.X + 20 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
          5 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 5 := by
      dsimp [R₀]
      rw [← Polynomial.C_ofNat]
      simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]
      norm_num
      simp only [Polynomial.C_ofNat]
    have hR1_160 : (160 : Polynomial ℚ) * R₁ = 8 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 5 := by
      dsimp [R₁]
      rw [← Polynomial.C_ofNat]
      simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]
      norm_num
      simp only [Polynomial.C_ofNat]
    have hR2_160 : (160 : Polynomial ℚ) * R₂ = 6 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 5 := by
      dsimp [R₂]
      rw [← Polynomial.C_ofNat]
      simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]
      norm_num
      simp only [Polynomial.C_ofNat]
    have h160_ne : (160 : Polynomial ℚ) ≠ 0 := by norm_num
    refine ⟨(hc_F (9 / 160) (by norm_num) (by norm_num)).1,
      (hc_F (1 / 10) (by norm_num) (by norm_num)).1,
      (hc_F (3 / 40) (by norm_num) (by norm_num)).1,
      (hc_F (9 / 160) (by norm_num) (by norm_num)).2,
      (hc_F (1 / 10) (by norm_num) (by norm_num)).2,
      (hc_F (3 / 40) (by norm_num) (by norm_num)).2,
      hc_R0,
      hc_R2terms (1 / 20) (3 / 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hc_R2terms (3 / 80) (9 / 160) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [F₀]; norm_num
    · dsimp [F₁]; norm_num
    · dsimp [F₂]; norm_num
    · refine mul_left_cancel₀ h160_ne ?_
      calc (160 : Polynomial ℚ) * ((Polynomial.X + 1) * F₀ + 1 - Polynomial.X ^ 1 * F₁)
          = (Polynomial.X + 1) * ((160 : Polynomial ℚ) * F₀) + 160 -
              Polynomial.X ^ 1 * ((160 : Polynomial ℚ) * F₁) := by ring
        _ = (Polynomial.X + 1) * (160 + 9 * Polynomial.X ^ 6) + 160 -
              Polynomial.X ^ 1 * (160 + 16 * Polynomial.X ^ 6) := by
            rw [hF0_160, hF1_160]
        _ = (2 - Polynomial.X) * (160 + Polynomial.X ^ 1 *
              (80 + 40 * Polynomial.X + 20 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
                5 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 5)) := by ring
        _ = (160 : Polynomial ℚ) * ((2 - Polynomial.X) * (1 + Polynomial.X ^ 1 * R₀)) := by
            rw [← hR0_160]; ring
    · refine mul_left_cancel₀ h160_ne ?_
      calc (160 : Polynomial ℚ) * ((Polynomial.X + 1) * F₁ + 1 - Polynomial.X ^ 2 * F₂)
          = (Polynomial.X + 1) * ((160 : Polynomial ℚ) * F₁) + 160 -
              Polynomial.X ^ 2 * ((160 : Polynomial ℚ) * F₂) := by ring
        _ = (Polynomial.X + 1) * (160 + 16 * Polynomial.X ^ 6) + 160 -
              Polynomial.X ^ 2 * (160 + 12 * Polynomial.X ^ 6) := by
            rw [hF1_160, hF2_160]
        _ = (2 - Polynomial.X) * (160 + 160 * Polynomial.X + Polynomial.X ^ 2 *
              (8 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 5)) := by ring
        _ = (160 : Polynomial ℚ) *
              ((2 - Polynomial.X) * ((1 + Polynomial.X) + Polynomial.X ^ 2 * R₁)) := by
            rw [← hR1_160]; ring
    · refine mul_left_cancel₀ h160_ne ?_
      calc (160 : Polynomial ℚ) * ((Polynomial.X + 1) * F₂ + 1 - Polynomial.X ^ 2 * F₀)
          = (Polynomial.X + 1) * ((160 : Polynomial ℚ) * F₂) + 160 -
              Polynomial.X ^ 2 * ((160 : Polynomial ℚ) * F₀) := by ring
        _ = (Polynomial.X + 1) * (160 + 12 * Polynomial.X ^ 6) + 160 -
              Polynomial.X ^ 2 * (160 + 9 * Polynomial.X ^ 6) := by
            rw [hF2_160, hF0_160]
        _ = (2 - Polynomial.X) * (160 + 160 * Polynomial.X + Polynomial.X ^ 2 *
              (6 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 5)) := by ring
        _ = (160 : Polynomial ℚ) *
              ((2 - Polynomial.X) * ((1 + Polynomial.X) + Polynomial.X ^ 2 * R₂)) := by
            rw [← hR2_160]; ring
    · have hc6 : F₀.coeff 6 = 9 / 160 := by
        dsimp [F₀]
        simp only [hc_monom, Polynomial.coeff_one]
        norm_num
      rw [hc6]
      norm_num
    · rintro ⟨x₀, hx0⟩
      omega

/-- **Theorem 15 (Farkas & Positivstellensatz Dual Exclusion Soundness, Side A Verifier):**
Turns any exact `rust_sieve v0.4.0` certificate into a formal infeasibility theorem over `ℚ`:
1. Exact rational Farkas box soundness (`FarkasDualCertificate`): if `0 ≤ u_upper, u_lower`,
   `∑_i y_i A_{i,j} + u_upper_j - u_lower_j = 0`, and `∑_i y_i b_i + ∑_j u_upper_j < 0`, then
   no box vector `0 ≤ z_j ≤ 1` solves `A z = b`.
2. Exact Boolean `{0, 1}`-Positivstellensatz soundness: even when enriched with arbitrary
   Boolean quadratic multipliers `γ_j` on `z_j^2 - z_j = 0`, any `{0, 1}`-valued vector `z`
   satisfies `z_j^2 - z_j = 0` identically, preserving dual exclusion.
3. Exact rational `LDL^T` PSD block soundness: `0 ≤ ∑_k d_k * (∑_i L_{i,k} * v_i)^2` whenever
   `∀ k, 0 ≤ d_k`. -/
theorem farkas_positivstellensatz_dual_exclusion_soundness :
    (∀ (r N : ℕ) (A : Fin r → Fin N → ℚ) (b y : Fin r → ℚ) (u_upper u_lower : Fin N → ℚ),
      (∀ j, 0 ≤ u_upper j ∧ 0 ≤ u_lower j) →
      (∀ j, (∑ i, y i * A i j) + u_upper j - u_lower j = 0) →
      (∑ i, y i * b i) + (∑ j, u_upper j) < 0 →
      ¬ ∃ z : Fin N → ℚ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ (∀ i, ∑ j, A i j * z j = b i)) ∧
    (∀ (r N : ℕ) (A : Fin r → Fin N → ℚ) (b y : Fin r → ℚ) (u_upper u_lower γ : Fin N → ℚ),
      (∀ j, 0 ≤ u_upper j ∧ 0 ≤ u_lower j) →
      (∀ j, (∑ i, y i * A i j) + u_upper j - u_lower j = 0) →
      (∑ i, y i * b i) + (∑ j, u_upper j) < 0 →
      ¬ ∃ z : Fin N → ℚ,
        (∀ j, (z j = 0 ∨ z j = 1) ∧ γ j * (z j ^ 2 - z j) = 0) ∧
        (∀ i, ∑ j, A i j * z j = b i)) ∧
    (∀ (K : ℕ) (d : Fin K → ℚ) (L : Fin K → Fin K → ℚ) (v : Fin K → ℚ),
      (∀ k, 0 ≤ d k) →
      0 ≤ ∑ k, d k * (∑ i, L i k * v i) ^ 2) := by
  have hfarkas :
      ∀ (r N : ℕ) (A : Fin r → Fin N → ℚ) (b y : Fin r → ℚ) (u_upper u_lower : Fin N → ℚ),
        (∀ j, 0 ≤ u_upper j ∧ 0 ≤ u_lower j) →
        (∀ j, (∑ i, y i * A i j) + u_upper j - u_lower j = 0) →
        (∑ i, y i * b i) + (∑ j, u_upper j) < 0 →
        ¬ ∃ z : Fin N → ℚ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ (∀ i, ∑ j, A i j * z j = b i) := by
    intro r N A b y u_upper u_lower hu hdual hneg ⟨z, hz, hAx⟩
    have hyb : (∑ i, y i * b i) = ∑ j, (∑ i, y i * A i j) * z j := by
      calc ∑ i, y i * b i
          = ∑ i, y i * (∑ j, A i j * z j) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [hAx i]
        _ = ∑ i, ∑ j, y i * A i j * z j := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro j _
              ring
        _ = ∑ j, ∑ i, y i * A i j * z j := Finset.sum_comm
        _ = ∑ j, (∑ i, y i * A i j) * z j := by
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [← Finset.sum_mul]
    have hident : (∑ i, y i * b i) + (∑ j, u_upper j) =
        ∑ j, (u_lower j * z j + u_upper j * (1 - z j)) := by
      rw [hyb, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hj := hdual j
      have hAz : (∑ i, y i * A i j) = u_lower j - u_upper j := by linarith
      rw [hAz]
      ring
    have hnn : 0 ≤ ∑ j, (u_lower j * z j + u_upper j * (1 - z j)) := by
      refine Finset.sum_nonneg ?_
      intro j _
      exact add_nonneg (mul_nonneg (hu j).2 (hz j).1) (mul_nonneg (hu j).1 (by linarith [(hz j).2]))
    linarith [hident, hnn, hneg]
  refine ⟨hfarkas, ?_, ?_⟩
  · intro r N A b y u_upper u_lower γ hu hdual hneg ⟨z, hz, hAx⟩
    apply hfarkas r N A b y u_upper u_lower hu hdual hneg
    refine ⟨z, fun j => ?_, hAx⟩
    rcases (hz j).1 with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro K d L v hd
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hd k) (sq_nonneg _))

/-- **Theorem 16 (Open-Trajectory Super-`2` Characteristic Root & Glide Carry Pinch, Problem-II Bridge):**
1. Pure `k = 1` upward glide divisibility: any `t`-step odd trajectory with `v₂(3 x_u + 1) = 1`
   for all `u < t` forces `2^t ∣ (x₀ + 1)` (e.g. `t ≤ v₂(x₀ + 1)`).
2. Super-`2` characteristic root: whenever `1 ≤ t < P` and `2^P < 3^t`, there is a unique positive
   root `ρ_t` of `ρ^P = (ρ + 1)^t` and it satisfies `2 < ρ_t` (e.g. `x₀ = 27`, `t = 4`, `P = 5`).
3. Carry sign-flip: along any `t`-step odd Syracuse trajectory with `2^P < 3^t` (`1 ≤ t < P`),
   evaluating `syracuse_open_trajectory_curve` at `ρ_t > 2` flips `(2 - ρ_t)` positive (`ρ_t - 2 > 0`)
   and forces `ρ_t^P (f_{x_t}(ρ_t) - f_{x_0}(ρ_t)) = B_t(ρ_t) + (ρ_t - 2) Q_t(ρ_t) > B_t(ρ_t)`. -/
theorem open_glide_super_two_root_and_carry_pinch :
    (∀ (t : ℕ) (x : ℕ → ℕ), (∀ u, x u % 2 = 1) →
      (∀ u, x (u + 1) = syracuseOdd (x u)) →
      (∀ u < t, padicValNat 2 (3 * x u + 1) = 1) →
      2 ^ t ∣ x 0 + 1) ∧
    (∀ (t P : ℕ), 1 ≤ t → t < P → 2 ^ P < 3 ^ t →
      (∃! ρ : ℝ, 0 < ρ ∧ ρ ^ P = (ρ + 1) ^ t) ∧
      (∃ ρ : ℝ, 2 < ρ ∧ ρ ^ P = (ρ + 1) ^ t)) ∧
    (∀ (t : ℕ) (x : ℕ → ℕ), 1 ≤ t →
      (∀ u, x u % 2 = 1) → (∀ u, x (u + 1) = syracuseOdd (x u)) →
      let P := ∑ u ∈ Finset.range t, padicValNat 2 (3 * x u + 1)
      let B : Polynomial ℤ := ∑ j ∈ Finset.range t, (Polynomial.X + 1) ^ (t - 1 - j) *
        Polynomial.X ^ (∑ i ∈ Finset.range j, padicValNat 2 (3 * x i + 1))
      let Q : Polynomial ℤ := ∑ j ∈ Finset.range t, (Polynomial.X + 1) ^ (t - 1 - j) *
        Polynomial.X ^ (∑ i ∈ Finset.range j, padicValNat 2 (3 * x i + 1)) * syracuseCarryPoly (x j)
      t < P → 2 ^ P < 3 ^ t →
      ∃ ρ : ℝ, 2 < ρ ∧ ρ ^ P = (ρ + 1) ^ t ∧
        ρ ^ P * (Polynomial.aeval ρ (binPoly (x t)) - Polynomial.aeval ρ (binPoly (x 0))) =
          Polynomial.aeval ρ B + (ρ - 2) * Polynomial.aeval ρ Q ∧
        Polynomial.aeval ρ B <
          ρ ^ P * (Polynomial.aeval ρ (binPoly (x t)) - Polynomial.aeval ρ (binPoly (x 0)))) ∧
    (2 ^ 5 < 3 ^ 4) := by
  have hsuper_root : ∀ (t P : ℕ), 1 ≤ t → t < P → 2 ^ P < 3 ^ t →
      (∃! ρ : ℝ, 0 < ρ ∧ ρ ^ P = (ρ + 1) ^ t) ∧
      (∃ ρ : ℝ, 2 < ρ ∧ ρ ^ P = (ρ + 1) ^ t) := by
    intro t P ht htP h2P3t
    let g : ℝ → ℝ := fun x => x ^ P - (x + 1) ^ t
    have hcont : Continuous g := by fun_prop
    have hg2 : g 2 < 0 := by
      dsimp [g]
      have hcast : ((2 ^ P : ℕ) : ℝ) < ((3 ^ t : ℕ) : ℝ) := by exact_mod_cast h2P3t
      push_cast at hcast
      rw [show (2 : ℝ) + 1 = 3 by norm_num]
      linarith
    have hdiff_ge1 : 1 ≤ P - t := by omega
    let R : ℝ := 2 ^ t + 3
    have hgR : 0 < g R := by
      dsimp [g]
      have hR1 : R + 1 ≤ 2 * R := by
        dsimp [R]
        have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
        linarith
      have hpow_t : (R + 1) ^ t ≤ (2 : ℝ) ^ t * R ^ t := by
        calc (R + 1) ^ t ≤ (2 * R) ^ t := pow_le_pow_left₀ (by dsimp [R]; positivity) hR1 t
          _ = 2 ^ t * R ^ t := mul_pow 2 R t
      have h2t_lt_R : (2 : ℝ) ^ t < R ^ 1 := by
        dsimp [R]; rw [pow_one]
        have : (0 : ℝ) < 3 := by norm_num
        linarith
      have hpow_P : R ^ (t + 1) ≤ R ^ P :=
        pow_le_pow_right₀ (by dsimp [R]; have := Nat.one_le_pow t 2 (by decide); exact_mod_cast (by linarith : (1 : ℝ) ≤ 2 ^ t + 3))
          (by omega)
      have hR_nn : 0 ≤ R := by dsimp [R]; positivity
      have hstrict : (2 : ℝ) ^ t * R ^ t < R ^ P := by
        calc (2 : ℝ) ^ t * R ^ t < R ^ 1 * R ^ t :=
              mul_lt_mul_of_pos_right h2t_lt_R (pow_pos (by dsimp [R]; positivity) t)
          _ = R ^ (t + 1) := by rw [pow_one, mul_comm, pow_succ]
          _ ≤ R ^ P := hpow_P
      linarith
    have h2R : (2 : ℝ) ≤ R := by
      dsimp [R]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      linarith
    obtain ⟨ρ, hρ_mem, hρ_zero⟩ :=
      intermediate_value_Icc h2R hcont.continuousOn (Set.mem_Icc.mpr ⟨le_of_lt hg2, le_of_lt hgR⟩)
    have hρ_gt2 : 2 < ρ := by
      rcases eq_or_lt_of_le hρ_mem.1 with rfl | hlt
      · linarith
      · exact hlt
    have hρ_eq : ρ ^ P = (ρ + 1) ^ t := sub_eq_zero.mp hρ_zero
    have hcontra_lt : ∀ x y : ℝ, 0 < x → 0 < y → x < y →
        x ^ P = (x + 1) ^ t → y ^ P = (y + 1) ^ t → False := by
      intro x y hx hy hxy hx_eq hy_eq
      have hxP : x ^ (P - t) = ((x + 1) / x) ^ t := by
        rw [div_pow]
        have hx_t_ne : x ^ t ≠ 0 := (pow_pos hx t).ne'
        rw [eq_div_iff hx_t_ne, ← pow_add, show P - t + t = P by omega]
        exact hx_eq
      have hyP : y ^ (P - t) = ((y + 1) / y) ^ t := by
        rw [div_pow]
        have hy_t_ne : y ^ t ≠ 0 := (pow_pos hy t).ne'
        rw [eq_div_iff hy_t_ne, ← pow_add, show P - t + t = P by omega]
        exact hy_eq
      have hrat_lt : (y + 1) / y < (x + 1) / x := by
        rw [div_lt_div_iff₀ hy hx]
        nlinarith
      have hrat_pow : ((y + 1) / y) ^ t < ((x + 1) / x) ^ t :=
        pow_lt_pow_left₀ hrat_lt (by positivity) (by omega)
      have hpow_lt : x ^ (P - t) < y ^ (P - t) :=
        pow_lt_pow_left₀ hxy hx.le (by omega)
      linarith
    have hmono_eq : ∀ u v : ℝ, 0 < u → 0 < v →
        u ^ P = (u + 1) ^ t → v ^ P = (v + 1) ^ t → u = v := by
      intro u v hu hv hu_eq hv_eq
      rcases lt_trichotomy u v with huv | rfl | hvu
      · exact False.elim (hcontra_lt u v hu hv huv hu_eq hv_eq)
      · rfl
      · exact False.elim (hcontra_lt v u hv hu hvu hv_eq hu_eq)
    refine ⟨⟨ρ, ⟨by linarith, hρ_eq⟩, fun u hu => hmono_eq u ρ hu.1 (by linarith) hu.2 hρ_eq⟩,
      ⟨ρ, hρ_gt2, hρ_eq⟩⟩
  refine ⟨?_, hsuper_root, ?_, by decide⟩
  · intro t x _hodd hstep hk1
    have hpow32 : ∀ u ≤ t, 2 ^ u * (x u + 1) = 3 ^ u * (x 0 + 1) := by
      intro u
      induction u with
      | zero => intro _; simp
      | succ u ih =>
        intro hut
        have hk_u : padicValNat 2 (3 * x u + 1) = 1 := hk1 u (by omega)
        have hstep_u : 2 * x (u + 1) = 3 * x u + 1 := by
          have hpow : 2 ^ padicValNat 2 (3 * x u + 1) * x (u + 1) = 3 * x u + 1 := by
            rw [hstep u]
            unfold syracuseOdd
            refine Nat.mul_div_cancel' ?_
            rw [Nat.padicValNat_def]
            exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
          rw [hk_u, pow_one] at hpow
          exact hpow
        have ih' := ih (by omega)
        calc 2 ^ (u + 1) * (x (u + 1) + 1)
            = 2 ^ u * (2 * x (u + 1) + 2) := by rw [pow_succ]; ring
          _ = 2 ^ u * (3 * (x u + 1)) := by rw [hstep_u]; ring
          _ = 3 * (2 ^ u * (x u + 1)) := by ring
          _ = 3 * (3 ^ u * (x 0 + 1)) := by rw [ih']
          _ = 3 ^ (u + 1) * (x 0 + 1) := by rw [pow_succ]; ring
    have heq := hpow32 t le_rfl
    have hdvd_mul : 2 ^ t ∣ 3 ^ t * (x 0 + 1) := ⟨x t + 1, heq.symm⟩
    have hcop : Nat.Coprime (2 ^ t) (3 ^ t) := Nat.Coprime.pow t t (by decide)
    exact hcop.dvd_of_dvd_mul_left hdvd_mul
  · intro t x ht hodd hstep P B Q htP h2P3t
    obtain ⟨_, ρ, hρ2, hρ_eq⟩ := hsuper_root t P ht htP h2P3t
    have hcurve := syracuse_open_trajectory_curve x hodd hstep t
    have hev := congrArg (Polynomial.aeval ρ) hcurve
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, Polynomial.aeval_X] at hev
    change (ρ + 1) ^ t * Polynomial.aeval ρ (binPoly (x 0)) + Polynomial.aeval ρ B -
        ρ ^ P * Polynomial.aeval ρ (binPoly (x t)) =
      (2 - ρ) * Polynomial.aeval ρ Q at hev
    have heq_id : ρ ^ P * (Polynomial.aeval ρ (binPoly (x t)) - Polynomial.aeval ρ (binPoly (x 0))) =
        Polynomial.aeval ρ B + (ρ - 2) * Polynomial.aeval ρ Q := by
      rw [hρ_eq] at hev ⊢
      linarith
    have hQ_pos : 0 < Polynomial.aeval ρ Q := by
      have hQ_sum : Polynomial.aeval ρ Q =
          ∑ j ∈ Finset.range t, (ρ + 1) ^ (t - 1 - j) *
            ρ ^ (∑ i ∈ Finset.range j, padicValNat 2 (3 * x i + 1)) *
            Polynomial.aeval ρ (syracuseCarryPoly (x j)) := by
        dsimp [Q]
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, map_one]
      rw [hQ_sum]
      have hterm_nn : ∀ j ∈ Finset.range t,
          0 ≤ (ρ + 1) ^ (t - 1 - j) *
            ρ ^ (∑ i ∈ Finset.range j, padicValNat 2 (3 * x i + 1)) *
            Polynomial.aeval ρ (syracuseCarryPoly (x j)) := by
        intro j _
        refine mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) ?_
        rw [syracuseCarryPoly, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
        refine Finset.sum_nonneg ?_
        intro i _
        rcases (binPoly_coeff_zero_or_one_and_evals (syracuseCarryInt (x j))).1 i with h | h <;>
          simp [h, pow_nonneg (by linarith : (0 : ℝ) ≤ ρ)]
      have h0_mem : 0 ∈ Finset.range t := Finset.mem_range.mpr (by omega)
      have hle0 := Finset.single_le_sum
        (f := fun j => (ρ + 1) ^ (t - 1 - j) *
          ρ ^ (∑ i ∈ Finset.range j, padicValNat 2 (3 * x i + 1)) *
          Polynomial.aeval ρ (syracuseCarryPoly (x j)))
        hterm_nn h0_mem
      have h0_c : 1 ≤ Polynomial.aeval ρ (syracuseCarryPoly (x 0)) := by
        have hk0 : 1 ≤ padicValNat 2 (3 * x 0 + 1) := by
          have hd : 2 ^ 1 ∣ 3 * x 0 + 1 := by have := hodd 0; omega
          rw [Nat.padicValNat_def]
          exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hd
        have hpos_int : syracuseCarryInt (x 0) ≠ 0 := by
          have hge := (syracuse_carry_cyclotomic_prefix_decomp (hodd 0)).2.2
          have hpow1 : 2 ≤ 2 ^ padicValNat 2 (3 * x 0 + 1) :=
            le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk0)
          omega
        have hmsb := ((szego_lsb_msb_dual_arc_coupling (syracuseCarryInt (x 0)) 0).2 ρ
          (Nat.pos_of_ne_zero hpos_int) (by linarith)).1
        have hpow_ge1 : (1 : ℝ) ≤ ρ ^ (bitLength2 (syracuseCarryInt (x 0)) - 1) :=
          one_le_pow₀ (by linarith)
        change 1 ≤ Polynomial.aeval ρ (binPoly (syracuseCarryInt (x 0)))
        linarith
      have h0_val :
          (ρ + 1) ^ (t - 1 - 0) * ρ ^ (∑ i ∈ Finset.range 0, padicValNat 2 (3 * x i + 1)) *
            Polynomial.aeval ρ (syracuseCarryPoly (x 0)) =
          (ρ + 1) ^ (t - 1) * Polynomial.aeval ρ (syracuseCarryPoly (x 0)) := by
        simp
      have hpow1 : (1 : ℝ) ≤ (ρ + 1) ^ (t - 1) := one_le_pow₀ (by linarith)
      have hprod0 : 1 ≤ (ρ + 1) ^ (t - 1) * Polynomial.aeval ρ (syracuseCarryPoly (x 0)) := by
        nlinarith
      linarith
    have hlt_flip : Polynomial.aeval ρ B < Polynomial.aeval ρ B + (ρ - 2) * Polynomial.aeval ρ Q := by
      have hprod : 0 < (ρ - 2) * Polynomial.aeval ρ Q := mul_pos (by linarith) hQ_pos
      linarith
    refine ⟨ρ, hρ2, hρ_eq, heq_id, ?_⟩
    linarith [heq_id, hlt_flip]

end InvariantFilterSoundness
