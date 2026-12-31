/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseUniversalCharactersBase
import CollatzAnalytic.SyracuseUniversalHadamardPostnikovBase
import CollatzAnalytic.SyracuseUniversalAliasingAndOscillationBase
import CollatzAnalytic.SyracuseUniversalMinEntropyAndObstructionsBase
import Mathlib.Tactic

/-!
# Universal Odd-Prime-`p` Syracuse Spectral Atlas Core (`SB #758`)

Unconditional zero-axiom Lean `v4.36.0` umbrella theorem unifying the four standalone `SB #758`
Base modules (`SyracuseUniversalCharactersBase`, `SyracuseUniversalHadamardPostnikovBase`,
`SyracuseUniversalAliasingAndOscillationBase`, and
`SyracuseUniversalMinEntropyAndObstructionsBase`) across all Artin-primitive odd primes
(`orderOf (2 : ZMod (p^2)) = p * (p - 1)`), recovering the `p = 3` (`SB #752`/`#753`) and
`p = 5` (`SB #755`/`#756`/`#757`) spectral atlases and separating them from non-primitive-root
(`p = 7, 17`) and Wieferich (`p = 1093`) obstructions.

Attribution: credits `rStation` `collatz_489` and `collatz_491` by `cassian_mahler` for the
prose `5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)`, and `collatz_420` / `post/218`
for `a = 5` uniqueness.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`, `unconditional_c_prime_gt_cramer_achieved = false`.
Zero unfinished proofs, kernel-only reduction, default heartbeat limits, pure `Finset` sums.
-/

namespace CollatzAnalytic

open Finset Filter Topology
open scoped BigOperators
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase

/-! ## Section 1: Private Helpers -/

private lemma sb758Core_negInv_eval {p k r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hlt : r < p ^ k) (hnat : (p - 2) * r + 1 ≡ 0 [MOD p ^ k]) :
    syracuseNegInvPMinus2 p k = r := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have h1 := syracuseNegInvPMinus2_mul_eq_neg_one (p := p) (k := k) hp hp_odd
  have hd : p ^ k ∣ (p - 2) * r + 1 := (Nat.modEq_zero_iff_dvd).mp hnat
  have h0 : (((p - 2) * r + 1 : ℕ) : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h0
  have h2 : ((p - 2 : ℕ) : ZMod (p ^ k)) * (r : ZMod (p ^ k)) = -1 := eq_neg_of_add_eq_zero_left h0
  have hu : IsUnit ((p - 2 : ℕ) : ZMod (p ^ k)) := by
    rw [ZMod.isUnit_iff_coprime]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by omega) h; omega).symm.pow_right k
  have hval := congrArg ZMod.val (hu.mul_left_cancel (h1.trans h2.symm))
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (syracuseNegInvPMinus2_lt hp.pos), Nat.mod_eq_of_lt hlt] at hval
  exact hval

private lemma sb758Core_mem_primModes {p M m : ℕ}
    (hm_lt : m < (p - 1) * p ^ (M - 1)) (hnd : ¬ (p ∣ m)) :
    m ∈ primModesPPow p M := by
  unfold primModesPPow
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hnd⟩

private lemma sb758Core_mem_unitMod {p M w : ℕ}
    (hw_lt : w < p ^ M) (hcop : Nat.Coprime w p) :
    w ∈ unitModPPow p M := by
  unfold unitModPPow
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt, hcop⟩

/-! ## Section 2: Separation, Recovery, and Non-Vacuity Theorems -/

/-- Separation of the 7 certified Artin-primitive odd primes `{3, 5, 11, 13, 19, 29, 37}` from
non-primitive-root (`p = 7, 17`) and Wieferich (`p = 1093`) obstructions, including `p = 7`
dead-coset collapse and strict antitonicity of critical and `C_2 = 1` thresholds. -/
theorem sb758_universal_vs_obstructed_prime_separation :
    (orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) ∧
      orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1) ∧
      orderOf (2 : ZMod (11 ^ 2)) = 11 * (11 - 1) ∧
      orderOf (2 : ZMod (13 ^ 2)) = 13 * (13 - 1) ∧
      orderOf (2 : ZMod (19 ^ 2)) = 19 * (19 - 1) ∧
      orderOf (2 : ZMod (29 ^ 2)) = 29 * (29 - 1) ∧
      orderOf (2 : ZMod (37 ^ 2)) = 37 * (37 - 1)) ∧
    ((orderOf (2 : ZMod 7) = 3 ∧ orderOf (2 : ZMod 7) < 6 ∧
        orderOf (2 : ZMod 49) = 21 ∧ orderOf (2 : ZMod 49) < 42 ∧
        ∀ j : ℕ, (2 ^ j * 3) % 7 ∈ ({3, 5, 6} : Finset ℕ)) ∧
      (∀ α : ℝ, 0 < α → minSyracuseDensity 7 1 α 1 = 0 ∧ feketeKrasikovFloor 7 α = 0) ∧
      (orderOf (2 : ZMod 17) = 8 ∧ orderOf (2 : ZMod 17) < 16 ∧
        orderOf (2 : ZMod 289) = 136 ∧ orderOf (2 : ZMod 289) < 272)) ∧
    (Nat.Prime 1093 ∧
      2 ^ 1092 % (1093 ^ 2) = 1 ∧ 2 ^ 364 % (1093 ^ 2) = 1 ∧
      orderOf (2 : ZMod 1093) = 364 ∧ orderOf (2 : ZMod 1093) < 1092 ∧
      orderOf (2 : ZMod (1093 ^ 2)) = 364 ∧ orderOf (2 : ZMod (1093 ^ 2)) < 1093 * 1092) ∧
    (syracuseAlphaCritP 1093 < syracuseAlphaCritP 37 ∧
      syracuseAlphaCritP 37 < syracuseAlphaCritP 29 ∧
      syracuseAlphaCritP 29 < syracuseAlphaCritP 19 ∧
      syracuseAlphaCritP 19 < syracuseAlphaCritP 17 ∧
      syracuseAlphaCritP 17 < syracuseAlphaCritP 13 ∧
      syracuseAlphaCritP 13 < syracuseAlphaCritP 11 ∧
      syracuseAlphaCritP 11 < syracuseAlphaCritP 7 ∧
      syracuseAlphaCritP 7 < syracuseAlphaCritP 5 ∧
      syracuseAlphaCritP 5 < syracuseAlphaCritP 3) :=
  ⟨artin_primitive_prime_witness_family,
    ⟨non_primitive_root_obstructions_p7_p17.1,
      fun _ hα => p7_dead_coset_fekete_zero hα,
      non_primitive_root_obstructions_p7_p17.2⟩,
    wieferich_prime_1093_obstruction,
    ⟨syracuseAlphaCritP_strictAnti (by decide) (by decide),
      syracuseAlphaCritP_strictAnti (by decide) (by decide),
      syracuseAlphaCritP_strictAnti (by decide) (by decide),
      syracuseAlphaCritP_strictAnti (by decide) (by decide),
      syracuseAlphaCritP_strictAnti (by decide) (by decide),
      syracuseAlphaCritP_strictAnti (by decide) (by decide),
      syracuseAlphaCritP_strictAnti (by decide) (by decide),
      syracuseAlphaCritP_strictAnti (by decide) (by decide),
      syracuseAlphaCritP_strictAnti (by decide) (by decide)⟩⟩

/-- Exact specialisation recovering the completed `p = 3` (`SB #752`/`#753`) and `p = 5`
(`SB #755`/`#756`/`#757`) spectral atlases from the universal `SB #758` formulas. -/
theorem sb758_unification_recovers_p3_and_p5_atlas :
    (∀ q : ℝ,
      aliasingFactorP 3 q = (1 - q ^ 2) / (1 + q + q ^ 2) ∧
      aliasingFactorP 5 q = (2 + q - q ^ 3 - 2 * q ^ 4) / (2 * (1 + q + q ^ 2 + q ^ 3 + q ^ 4))) ∧
    (syracuseAlphaCritP 3 = syracuseAlphaCrit ∧
      syracuseAlphaCritP 5 = syracuseAlphaCrit5 ∧
      (∀ k : ℕ, syracuseNegInvPMinus2 3 k = 3 ^ k - 1) ∧
      (∀ k : ℕ, 1 ≤ k → syracuseNegInvPMinus2 5 k = syracuseNegThird5 k)) ∧
    ((3 / 2 : ℕ) = 1 ∧ (5 / 2 : ℕ) = 2 ∧
      (∀ a : Fin 3 → ℝ, ∀ B : ℝ, (∑ i : Fin 3, a i) = 0 → (∀ i, |a i| ≤ B) →
        (∑ i : Fin 3, max (a i) 0) ≤ 1 * B) ∧
      (∀ a : Fin 5 → ℝ, ∀ B : ℝ, (∑ i : Fin 5, a i) = 0 → (∀ i, |a i| ≤ B) →
        (∑ i : Fin 5, max (a i) 0) ≤ 2 * B)) ∧
    (∀ M : ℕ, 2 ≤ M → ∀ c : ℤ,
      (¬ ((3 : ℤ) ∣ c) →
        ∀ m ∈ primModesPPow 3 M, ∀ m' ∈ primModesPPow 3 (M + 1),
          ‖syracuseCouplingGP 3 M c m' m‖ = 1 / (2 * (3 : ℝ) ^ (((M : ℝ) - 2) / 2))) ∧
      (¬ ((5 : ℤ) ∣ c) →
        ∀ m ∈ primModesPPow 5 M, ∀ m' ∈ primModesPPow 5 (M + 1),
          ‖syracuseCouplingGP 5 M c m' m‖ = 1 / (4 * (5 : ℝ) ^ (((M : ℝ) - 2) / 2)))) := by
  have hord := artin_primitive_prime_witness_family
  refine ⟨aliasingFactorP_three_and_five_eq,
    ⟨syracuseAlphaCritP_three_eq, syracuseAlphaCritP_five_eq,
      syracuseNegInvPMinus2_three_eq, syracuseNegInvPMinus2_five_eq⟩,
    ⟨odd_p_elem_fibre_oscillation_specialises_three_and_five.1,
      odd_p_elem_fibre_oscillation_specialises_three_and_five.2.1,
      odd_p_elem_fibre_oscillation_specialises_three_and_five.2.2.1,
      odd_p_elem_fibre_oscillation_specialises_three_and_five.2.2.2.1⟩,
    fun M hM c => ⟨fun hc m hm m' hm' => by
        simpa using (syracuseCouplingGP_complex_hadamard_flatness (p := 3)
          (by decide) (by decide) hord.1 M hM c hc m hm m' hm').1.trans (by norm_num),
      fun hc m hm m' hm' => by
        simpa using (syracuseCouplingGP_complex_hadamard_flatness (p := 5)
          (by decide) (by decide) hord.2.1 M hM c hc m hm m' hm').1.trans (by norm_num)⟩⟩

/-- Concrete non-vacuity witnesses at `p = 11, M = 2` (Hadamard flatness `1 / 10`, Postnikov
critical point `w₀ = 12`, aliasing negative bias at `q = 1 / 2`, fixed-point sequence
`r_1 = 6`, `r_2 = 94`, fibre oscillation constant `5`) together with literal integer cycle
foils (`3x + 1`, `3x + 5`, `3x - 1`, `5x + 1`, `5x + 3`, `5x - 1`). -/
theorem sb758_nonvacuity_witnesses :
    (1 ∈ primModesPPow 11 2 ∧ 1 ∈ primModesPPow 11 3 ∧
      ‖syracuseCouplingGP 11 2 1 1 1‖ = (1 / 10 : ℝ) ∧
      ‖syracuseCouplingGP 11 2 1 1 1‖ ^ 2 = (1 / 100 : ℝ) ∧
      (12 ∈ unitModPPow 11 2 ∧
        ((12 : ℕ) : ℤ) * ((1 : ℤ) - (11 : ℤ) * (1 : ℕ)) ≡ (1 : ℤ) [ZMOD (11 ^ 2 : ℤ)]) ∧
      (0 < aliasingFactorP 11 (1 / 2) ∧ aliasingFactorP 11 (1 / 2) < 1) ∧
      (syracuseNegInvPMinus2 11 1 = 6 ∧ syracuseNegInvPMinus2 11 2 = 94 ∧
        oddChildModP 11 1 2 6 = 94) ∧
      ((11 / 2 : ℕ) = 5)) ∧
    ((3 * (1 : ℤ) + 1 = 2 ^ 2 * 1) ∧
      (¬ ((3 : ℤ) ∣ 5) ∧ 3 * (1 : ℤ) + 5 = 2 ^ 3 * 1 ∧ 3 * (5 : ℤ) + 5 = 2 ^ 2 * 5) ∧
      (¬ ((3 : ℤ) ∣ -1) ∧ 3 * (5 : ℤ) - 1 = 2 ^ 1 * 7 ∧ 3 * (7 : ℤ) - 1 = 2 ^ 2 * 5) ∧
      (¬ ((5 : ℤ) ∣ 1) ∧ 5 * (13 : ℤ) + 1 = 2 ^ 1 * 33 ∧ 5 * (33 : ℤ) + 1 = 2 ^ 1 * 83 ∧
        5 * (83 : ℤ) + 1 = 2 ^ 5 * 13) ∧
      (¬ ((5 : ℤ) ∣ 3) ∧ 5 * (1 : ℤ) + 3 = 2 ^ 3 * 1) ∧
      (¬ ((5 : ℤ) ∣ -1) ∧ 5 * (1 : ℤ) - 1 = 2 ^ 2 * 1)) := by
  have hord11 := artin_primitive_prime_witness_family.2.2.1
  have hm1 : 1 ∈ primModesPPow 11 2 := sb758Core_mem_primModes (by norm_num) (by decide)
  have hm1' : 1 ∈ primModesPPow 11 3 := sb758Core_mem_primModes (by norm_num) (by decide)
  have hflat := syracuseCouplingGP_complex_hadamard_flatness (p := 11)
    (by decide) (by decide) hord11 2 (by omega) 1 (by decide) 1 hm1 1 hm1'
  have hflat1 : ‖syracuseCouplingGP 11 2 1 1 1‖ = (1 / 10 : ℝ) := by
    rw [hflat.1]; norm_num
  have hflat2 : ‖syracuseCouplingGP 11 2 1 1 1‖ ^ 2 = (1 / 100 : ℝ) := by
    rw [hflat1]; norm_num
  have hw12 : 12 ∈ unitModPPow 11 2 := sb758Core_mem_unitMod (by norm_num) (by decide)
  have hal := syracuse_primitive_aliasingP_negative_bias (p := 11) (by decide) (by decide)
    (q := 1 / 2) (by norm_num) (by norm_num)
  have hr1 : syracuseNegInvPMinus2 11 1 = 6 :=
    sb758Core_negInv_eval (by decide) (by decide) (by norm_num) (by decide)
  have hr2 : syracuseNegInvPMinus2 11 2 = 94 :=
    sb758Core_negInv_eval (by decide) (by decide) (by norm_num) (by decide)
  have hstep : oddChildModP 11 1 2 6 = 94 := by
    have h := oddChildModP_negInvPMinus2 (p := 11) (by decide) (by decide) 0
    simpa [hr1, hr2] using h
  exact ⟨⟨hm1, hm1', hflat1, hflat2, ⟨hw12, by decide⟩, ⟨hal.1, hal.2.1⟩,
      ⟨hr1, hr2, hstep⟩, by decide⟩,
    ⟨by norm_num, ⟨by decide, by norm_num, by norm_num⟩,
      ⟨by decide, by norm_num, by norm_num⟩,
      ⟨by decide, by norm_num, by norm_num, by norm_num⟩,
      ⟨by decide, by norm_num⟩, ⟨by decide, by norm_num⟩⟩⟩

/-! ## Section 3: Principal `SB #758` Bundle Theorem -/

/-- Principal `SB #758` universal all-odd-prime-`p` Syracuse spectral atlas theorem, uniting
characters, Postnikov stationary phase, Complex-Hadamard flatness, column isometry, primitive
Parseval aliasing, sharp `⌊p / 2⌋` zero-sum fibre oscillation, universal min-entropy critical
transition, `r_k = -(p - 2)⁻¹ mod p^k` fixed-point blow-up, Artin vs. obstructed prime
separation, exact `p = 3` / `p = 5` atlas recovery, and non-vacuity witnesses. -/
theorem sb758_universal_odd_prime_syracuse_spectral_atlas_core :
    -- 1. Universal Artin-primitive odd-prime spectral atlas
    (∀ {p : ℕ}, p.Prime → p % 2 = 1 →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      -- 1a. Character cardinalities, multiplicative order, orthogonality, & C-covariance
      ((∀ M : ℕ, 1 ≤ M → (unitModPPow p M).card = phiPPow p M) ∧
        (∀ M : ℕ, 2 ≤ M → (primModesPPow p M).card = (p - 1) ^ 2 * p ^ (M - 2)) ∧
        (∀ M : ℕ, 1 ≤ M → ∀ j : ℕ, 2 ^ j ≡ 1 [MOD p ^ M] ↔ (p - 1) * p ^ (M - 1) ∣ j) ∧
        (∀ M m₁ m₂ : ℕ, 1 ≤ M → m₁ < (p - 1) * p ^ (M - 1) → m₂ < (p - 1) * p ^ (M - 1) →
          ∑ w ∈ unitModPPow p M, starRingEnd ℂ (chiPPow p M m₁ w) * chiPPow p M m₂ w =
            if m₁ = m₂ then (((p - 1) * p ^ (M - 1) : ℕ) : ℂ) else 0) ∧
        (∀ M k : ℕ, 1 ≤ M → 1 ≤ k → ∀ C : ℤ, ¬ ((p : ℤ) ∣ C) → ∀ m' m : ℕ,
          syracuseKStepKernelP p M k C m' m =
            chiPPow p M m (C.emod (p ^ M : ℤ)).toNat *
              starRingEnd ℂ (chiPPow p (M + k) m' (C.emod (p ^ (M + k) : ℤ)).toNat) *
              syracuseKStepKernelP p M k 1 m' m)) ∧
      -- 1b. Postnikov stationary phase, Complex-Hadamard flatness, & column isometry
      ((∀ M k : ℕ, 1 ≤ M → 1 ≤ k → ∀ m m' : ℕ, ¬ (p ∣ m) → ¬ (p ∣ m') →
          ∃! w₀ : ℕ, w₀ ∈ unitModPPow p M ∧
            (w₀ : ℤ) * ((m' : ℤ) - (p : ℤ) ^ k * m) ≡ (m : ℤ) [ZMOD (p ^ M : ℤ)]) ∧
        (∀ M : ℕ, ∀ m : ℕ, ¬ (p ∣ m) → ‖postnikovEpsP p M m‖ = 1) ∧
        (∀ M : ℕ, 2 ≤ M → ∀ c : ℤ, ¬ ((p : ℤ) ∣ c) →
          ∀ m ∈ primModesPPow p M, ∀ m' ∈ primModesPPow p (M + 1),
            ‖syracuseCouplingGP p M c m' m‖ = 1 / ((p - 1 : ℝ) * (p : ℝ) ^ (((M : ℝ) - 2) / 2)) ∧
            ‖syracuseCouplingGP p M c m' m‖ ^ 2 = 1 / ((p - 1 : ℝ) ^ 2 * (p : ℝ) ^ (M - 2))) ∧
        (∀ M : ℕ, 2 ≤ M → ∀ c : ℤ, ¬ ((p : ℤ) ∣ c) →
          (∀ m₁ ∈ primModesPPow p M, ∀ m₂ ∈ primModesPPow p M,
            ∑ m' ∈ primModesPPow p (M + 1),
              starRingEnd ℂ (syracuseCouplingGP p M c m' m₁) * syracuseCouplingGP p M c m' m₂ =
              if m₁ = m₂ then (p : ℂ) else 0) ∧
          (∀ m' ∈ primModesPPow p (M + 1),
            ∑ m ∈ primModesPPow p M, ‖syracuseCouplingGP p M c m' m‖ ^ 2 = 1)))) ∧
    -- 2. Universal aliasing, C_2 < 1 threshold, & sharp odd-p fibre oscillation
    (∀ {p : ℕ} [NeZero p], p.Prime → p % 2 = 1 →
      (∀ M : ℕ, 1 ≤ M → ∀ α : ℝ, 0 < α →
        let primSet := (Finset.range ((p - 1) * p ^ M)).filter (fun m' => ¬ (p ∣ m'))
        (p : ℝ) * (((primSet.card : ℕ) : ℝ)⁻¹ *
          ∑ m' ∈ primSet, ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2) =
          cTwoP (p : ℝ) α * aliasingFactorP p (qMP p M α)) ∧
      (∀ q : ℝ, 0 < q → q < 1 → 0 < aliasingFactorP p q ∧ aliasingFactorP p q < 1) ∧
      (∀ α : ℝ, 0 < α →
        (cTwoP (p : ℝ) α < 1 ↔
          α < Real.log (((p : ℝ) + 1) / ((p : ℝ) - 1)) / Real.log 2)) ∧
      (∀ a : Fin p → ℝ, ∀ B : ℝ, (∑ i : Fin p, a i) = 0 → (∀ i, |a i| ≤ B) →
        (∑ i : Fin p, max (a i) 0) ≤ ((p / 2 : ℕ) : ℝ) * B)) ∧
    -- 3. Universal min-entropy critical transition & r_k = -(p - 2)⁻¹ fixed-point blow-up
    (∀ {p : ℕ}, p.Prime → p % 2 = 1 →
      (0 < syracuseAlphaCritP p ∧ syracuseAlphaCritP p < 1 ∧
        (2 : ℝ) ^ (-syracuseAlphaCritP p) = ((p : ℝ) - 1) / (p : ℝ) ∧
        syracuseGamma (syracuseAlphaCritP p) = (p : ℝ) ∧
        syracuseMinEntropy (syracuseAlphaCritP p) = Real.log (p : ℝ)) ∧
      (∀ M : ℕ, oddChildModP p 1 (2 + M) (syracuseNegInvPMinus2 p (1 + M)) =
        syracuseNegInvPMinus2 p (2 + M)) ∧
      (∀ M : ℕ, 1 ≤ M → 1 < normalizedSyracuseDensity p 1 (syracuseAlphaCritP p) M
        (syracuseNegInvPMinus2 p (1 + M))) ∧
      (∀ α : ℝ, syracuseAlphaCritP p < α →
        Tendsto (fun M : ℕ => normalizedSyracuseDensity p 1 α M (syracuseNegInvPMinus2 p (1 + M)))
          atTop atTop)) ∧
    -- 4. Separation, p = 3 / p = 5 recovery, & non-vacuity witnesses
    ((orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) ∧
      orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1) ∧
      orderOf (2 : ZMod (11 ^ 2)) = 11 * (11 - 1) ∧
      orderOf (2 : ZMod (13 ^ 2)) = 13 * (13 - 1) ∧
      orderOf (2 : ZMod (19 ^ 2)) = 19 * (19 - 1) ∧
      orderOf (2 : ZMod (29 ^ 2)) = 29 * (29 - 1) ∧
      orderOf (2 : ZMod (37 ^ 2)) = 37 * (37 - 1)) ∧
      (orderOf (2 : ZMod 7) = 3 ∧ orderOf (2 : ZMod 49) = 21 ∧
        orderOf (2 : ZMod 17) = 8 ∧ orderOf (2 : ZMod 289) = 136 ∧
        orderOf (2 : ZMod 1093) = 364 ∧ orderOf (2 : ZMod (1093 ^ 2)) = 364) ∧
      (syracuseAlphaCritP 3 = syracuseAlphaCrit ∧
        syracuseAlphaCritP 5 = syracuseAlphaCrit5 ∧
        ‖syracuseCouplingGP 11 2 1 1 1‖ = (1 / 10 : ℝ) ∧
        syracuseNegInvPMinus2 11 1 = 6 ∧ syracuseNegInvPMinus2 11 2 = 94 ∧
        oddChildModP 11 1 2 6 = 94)) := by
  have hsep := sb758_universal_vs_obstructed_prime_separation
  have hrec := sb758_unification_recovers_p3_and_p5_atlas
  have hnw := sb758_nonvacuity_witnesses
  refine ⟨fun {p} hp hp_odd hord =>
      ⟨⟨fun M hM => card_unitModPPow p M hp hM,
        fun M hM => card_primModesPPow p M hp hM,
        fun M hM j => order_two_mod_p_pow hp hp_odd hord M hM j,
        fun M m₁ m₂ hM h1 h2 => chiPPow_char_orthog hp hp_odd hord M m₁ m₂ hM h1 h2,
        fun M k hM hk C hC m' m => syracuseKStepKernelP_c_covariance hp hp_odd hord M k hM hk C hC m' m⟩,
      ⟨fun M k hM hk m m' hm hm' => postnikov_critical_pointP_exists_unique hp M k hM hk m m' hm hm',
        fun M m hm => norm_postnikovEpsP hp hp_odd hord M m hm,
        fun M hM c hc m hm m' hm' =>
          syracuseCouplingGP_complex_hadamard_flatness hp hp_odd hord M hM c hc m hm m' hm',
        fun M hM c hc => syracuseCouplingGP_column_isometry_and_row_norm hp hp_odd hord M hM c hc⟩⟩,
    fun {p} _ hp hp_odd => by
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      exact ⟨fun M hM α hα => syracuse_primitive_parseval_aliasingP_exact hp hp_odd M hM hα,
        fun q hq0 hq1 =>
          ⟨(syracuse_primitive_aliasingP_negative_bias hp3 hp_odd hq0 hq1).1,
            (syracuse_primitive_aliasingP_negative_bias hp3 hp_odd hq0 hq1).2.1⟩,
        fun α hα => cTwoP_lt_one_iff_all_odd_prime.1 p hp3 α hα,
        (odd_p_elem_fibre_oscillation_exact (p := p) hp3 hp_odd).1⟩,
    fun {p} hp hp_odd =>
      ⟨critical_point_identitiesP hp hp_odd,
        fun M => oddChildModP_negInvPMinus2 hp hp_odd M,
        (critical_non_contractionP hp hp_odd).2,
        fun α hcrit => (supercritical_exponential_blowupP hp hp_odd hcrit).2.2⟩,
    ⟨hsep.1,
      ⟨hsep.2.1.1.1, hsep.2.1.1.2.2.1, hsep.2.1.2.2.1, hsep.2.1.2.2.2.2.1,
        hsep.2.2.1.2.2.2.1, hsep.2.2.1.2.2.2.2.2.1⟩,
      ⟨hrec.2.1.1, hrec.2.1.2.1, hnw.1.2.2.1, hnw.1.2.2.2.2.2.2.1.1,
        hnw.1.2.2.2.2.2.2.1.2.1, hnw.1.2.2.2.2.2.2.1.2.2⟩⟩⟩

end CollatzAnalytic

/- APAF Bioinformatics | SyracuseUniversalOddPrimeSpectralAtlasCore.lean | Approved | 2026-12-31 -/
