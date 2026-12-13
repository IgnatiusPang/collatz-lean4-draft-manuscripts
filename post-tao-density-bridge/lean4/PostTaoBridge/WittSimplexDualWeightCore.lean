/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.ConditionalCycleFiniteness
import PostTaoBridge.CycleWordEntropyAnnihilation

/-!
# Track A7 (Module 1, `#217`): Dual-Weighted Witt-Jet Simplex & Multi-Block Conservation Barrier

Formalises the dual `(p^j, j p^j)` Witt-jet calculus and multi-block scale-conservation barrier:

1. **Dual Witt Weights & Verschiebung Slot Additivity:**
   `wittDegWeight p j = p^j`, `wittEnergyWeight p j = j * p^j`, monomial totals
   `wittMonomialDeg`, `wittMonomialEnergy`, and the exact Verschiebung slot identity
   `wittDegWeight p j * wittEnergyWeight p i + wittDegWeight p i * wittEnergyWeight p j =
    wittEnergyWeight p (i + j)`.
2. **Harmonic Fourth-Moment Simplex Concentration (`Lemma 3.2`):**
   `wittHarmonicSum m = ∑ j ∈ Icc 1 m, 1 / j`, unconditional lower bound
   `Real.log (m + 1) ≤ wittHarmonicSum m`, and `wittSimplexFourthMomentBound m ≤ 4 / log (m + 1)`.
3. **`G^e` Base-Slot Divisibility & `(r + 2)`-Term Norm-Balance Barrier (`Guardrails G2 & G5`):**
   Proves `d`-variable mean-share slack, the Section 3 `G_0`-divisibility floor
   `((e - 1) / 2 - ε * e) * D₀ ≤ i₀`, the equivalence `multiTermWittQuality > 1 ↔ sumTop - R > r H`,
   the scale-conservation ceiling `Q_r < 1`, and a certified strict-valley single-orbit witness
   on `(S, A, K) = (16, 11, 8)` (`x₀ = 511, c = 179707, x_S = 1384`) proving `primeRadical > 2^S x_S`.
4. **Principal Declaration `#217` (`witt_simplex_dual_weight_and_multiblock_barrier`).**
-/

namespace PostTaoBridge.WittSimplexDualWeightCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.CycleWordEntropyAnnihilation

/-! ## 1. Dual Witt Weights (`p^j`, `j * p^j`) & Verschiebung Additivity -/

/-- Weighted Witt degree assigned to slot index `j` over base prime `p`: `p^j`. -/
def wittDegWeight (p j : ℕ) : ℕ := p ^ j

/-- Weighted Witt carry-energy assigned to slot index `j` over base prime `p`: `j * p^j`. -/
def wittEnergyWeight (p j : ℕ) : ℕ := j * p ^ j

/-- Total weighted Witt degree of a finite slot-exponent vector `e : Fin s → ℕ`. -/
def wittMonomialDeg (p s : ℕ) (e : Fin s → ℕ) : ℕ :=
  ∑ j : Fin s, e j * wittDegWeight p j.1

/-- Total weighted Witt carry-energy of a finite slot-exponent vector `e : Fin s → ℕ`. -/
def wittMonomialEnergy (p s : ℕ) (e : Fin s → ℕ) : ℕ :=
  ∑ j : Fin s, e j * wittEnergyWeight p j.1

@[simp] lemma wittDegWeight_zero (p : ℕ) : wittDegWeight p 0 = 1 := by
  simp [wittDegWeight]

@[simp] lemma wittEnergyWeight_zero (p : ℕ) : wittEnergyWeight p 0 = 0 := by
  simp [wittEnergyWeight]

lemma wittMonomialDeg_add (p s : ℕ) (e₁ e₂ : Fin s → ℕ) :
    wittMonomialDeg p s (fun j => e₁ j + e₂ j) =
      wittMonomialDeg p s e₁ + wittMonomialDeg p s e₂ := by
  simp only [wittMonomialDeg, add_mul, Finset.sum_add_distrib]

lemma wittMonomialEnergy_add (p s : ℕ) (e₁ e₂ : Fin s → ℕ) :
    wittMonomialEnergy p s (fun j => e₁ j + e₂ j) =
      wittMonomialEnergy p s e₁ + wittMonomialEnergy p s e₂ := by
  simp only [wittMonomialEnergy, add_mul, Finset.sum_add_distrib]

/-- Verschiebung pure-slot energy identity (`Lemma 2.2` / `(2.3)`):
`(p^j) * (i * p^i) + (p^i) * (j * p^j) = (i + j) * p^(i + j)`. -/
theorem witt_verschiebung_pure_slot_energy_add (p i j : ℕ) :
    wittDegWeight p j * wittEnergyWeight p i +
        wittDegWeight p i * wittEnergyWeight p j =
      wittEnergyWeight p (i + j) := by
  simp only [wittDegWeight, wittEnergyWeight, pow_add]
  ring

/-! ## 2. Harmonic Fourth-Moment Simplex Concentration (`Lemma 3.2`) -/

/-- `m`-th harmonic number `∑_{j=1}^m 1 / j` appearing in Witt-simplex fourth-moment decay. -/
noncomputable def wittHarmonicSum (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ)

/-- Fourth-moment concentration bound `Δ_m = 4 / h_m` from `383a` Lemma 3.2. -/
noncomputable def wittSimplexFourthMomentBound (m : ℕ) : ℝ :=
  4 / wittHarmonicSum m

lemma wittHarmonicSum_succ (m : ℕ) :
    wittHarmonicSum (m + 1) = wittHarmonicSum m + (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  unfold wittHarmonicSum
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
  have heq : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [heq, Finset.sum_insert hnot, add_comm]

lemma wittHarmonicSum_pos {m : ℕ} (hm : 1 ≤ m) : 0 < wittHarmonicSum m := by
  unfold wittHarmonicSum
  refine Finset.sum_pos (fun j hj => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  rw [Finset.mem_Icc] at hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  exact one_div_pos.mpr hj_pos

/-- Elementary logarithmic lower bound `log (m + 1) ≤ h_m` via termwise `log (1 + 1/j) ≤ 1/j`. -/
theorem log_succ_le_wittHarmonicSum (m : ℕ) :
    Real.log ((m + 1 : ℕ) : ℝ) ≤ wittHarmonicSum m := by
  induction m with
  | zero => simp [wittHarmonicSum]
  | succ k ih =>
    rw [wittHarmonicSum_succ]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hstep : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have hdiv_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        div_pos hk2_pos hk1_pos
      have hlog := Real.log_le_sub_one_of_pos hdiv_pos
      have hdiff : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 =
          (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      exact hlog.trans_eq hdiff
    have htelescope : Real.log ((k + 2 : ℕ) : ℝ) =
        Real.log ((k + 1 : ℕ) : ℝ) +
          Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      rw [Real.log_div hk2_pos.ne' hk1_pos.ne']
      ring
    rw [show (k + 1 + 1 : ℕ) = k + 2 by omega, htelescope]
    linarith

/-- Explicit upper ceiling `Δ_m ≤ 4 / log (m + 1)` for all `m ≥ 1`. -/
theorem wittSimplexFourthMomentBound_le_four_div_log {m : ℕ} (hm : 1 ≤ m) :
    wittSimplexFourthMomentBound m ≤ 4 / Real.log ((m + 1 : ℕ) : ℝ) := by
  unfold wittSimplexFourthMomentBound
  have hm2 : (2 : ℕ) ≤ m + 1 := by omega
  have hlog_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
  exact div_le_div_of_nonneg_left (by norm_num) hlog_pos (log_succ_le_wittHarmonicSum m)

/-! ## 3. Simplex Mean Dilution & `G^e` Base-Slot Divisibility Order -/

/-- Barycentric positive-slot mean share `ν_d = 1 / d - ε` on the `d`-variable simplex. -/
noncomputable def wittSimplexMeanShare (d : ℕ) (ε : ℝ) : ℝ :=
  1 / (d : ℝ) - ε

lemma mul_wittSimplexMeanShare {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    (d : ℝ) * wittSimplexMeanShare d ε = 1 - (d : ℝ) * ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  unfold wittSimplexMeanShare
  field_simp

/-- Generalises `383a` Lemma 3.2(b): substituting `X = G^e` concentrates positive-slot `G`-degree
near `1 / 2`, forcing at least `((e - 1) / 2 - ε * e) * D₀` powers of the base slot `G₀`. -/
theorem witt_ge_power_base_slot_divisibility_order
    (e : ℕ) (D₀ ε z_G i₀ : ℝ)
    (hD₀ : 0 ≤ D₀)
    (hdeg : (1 / 2 - ε / 4) * (e : ℝ) * D₀ ≤ z_G * D₀ + i₀)
    (hzG : z_G ≤ 1 / 2 + 3 * ε * (e : ℝ) / 4) :
    (((e : ℝ) - 1) / 2 - ε * (e : ℝ)) * D₀ ≤ i₀ := by
  have hz_bound : z_G * D₀ ≤ (1 / 2 + 3 * ε * (e : ℝ) / 4) * D₀ :=
    mul_le_mul_of_nonneg_right hzG hD₀
  nlinarith

/-! ## 4. `(r + 2)`-Term Norm-Balance Criterion & Scale-Conservation Barrier (`Guardrails G2 & G5`) -/

/-- Normalised `(r + 2)`-term Witt-jet quality `Q_r = sumTopLogs / (r * H + R)`. -/
noncomputable def multiTermWittQuality (r : ℕ) (H R sumTopLogs : ℝ) : ℝ :=
  sumTopLogs / ((r : ℝ) * H + R)

lemma multiTermWittQuality_gt_one_iff (r : ℕ) (H R sumTopLogs : ℝ)
    (hden : 0 < (r : ℝ) * H + R) :
    1 < multiTermWittQuality r H R sumTopLogs ↔
      (r : ℝ) * H < sumTopLogs - R := by
  unfold multiTermWittQuality
  rw [one_lt_div hden]
  constructor <;> intro h <;> linarith

/-- **Scale-Conservation Barrier (`Guardrail G5`):**
When partitioning one strict-valley survivor into `r ≥ 1` contiguous blocks gives block logarithms
`bLog m` whose excess over cofactor logs `uLog m` satisfies `∑ (bLog m - uLog m) ≤ (r - 1) H`
while `∑ uLog m < R`, the multi-block Witt-jet quality stays strictly below `1`. -/
theorem multiblock_scale_conservation_quality_lt_one
    (r : ℕ) (hr : 1 ≤ r) (H R : ℝ) (hH : 0 < H) (hR : 0 ≤ R)
    (bLog uLog : Fin r → ℝ)
    (halign : ∑ m : Fin r, (bLog m - uLog m) ≤ ((r - 1 : ℕ) : ℝ) * H)
    (hdiv : ∑ m : Fin r, uLog m < R) :
    multiTermWittQuality r H R (H + ∑ m : Fin r, bLog m) < 1 := by
  have hrR : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  have hsum_split : ∑ m : Fin r, bLog m =
      (∑ m : Fin r, (bLog m - uLog m)) + ∑ m : Fin r, uLog m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hsum_lt : ∑ m : Fin r, bLog m < ((r : ℝ) - 1) * H + R := by
    rw [hrR] at halign
    linarith [hsum_split]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hden : 0 < (r : ℝ) * H + R := by
    have : 0 < (r : ℝ) * H := mul_pos hr_pos hH
    linarith
  unfold multiTermWittQuality
  rw [div_lt_one hden]
  linarith

private lemma dvd_primeRadical_of_prime_subset (n : ℕ) (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ∣ n) :
    (∏ p ∈ S, p) ∣ primeRadical n := by
  unfold primeRadical
  refine Finset.prod_dvd_prod_of_subset _ _ id ?_
  intro p hp
  obtain ⟨hp_prime, hp_dvd⟩ := hS p hp
  exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩

/-- **Certified Single-Orbit Squarefree Witness (`Guardrail G2`):**
On strict-valley slice `(S, A, K) = (16, 11, 8)`, seed `x₀ = 511` (`2^8 ≤ 511 < 2^9`) yields
`c = 179707`, `3^11 * 511 + 179707 = 2^16 * 1384`, and `primeRadical > 2^16 * 1384`,
forcing single-orbit `abc` quality `q < 1`. -/
theorem single_orbit_witness_16_11_8_radical_gt :
    (2 ^ 8 ≤ (511 : ℕ) ∧ (511 : ℕ) < 2 ^ 9) ∧
    (3 ^ 11 * 511 + 179707 = 2 ^ 16 * 1384) ∧
    (2 ^ 16 * 1384 < primeRadical (3 * 511 * 179707 * 2 * 1384)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  set N : ℕ := 3 * 511 * 179707 * 2 * 1384
  have hN_pos : 1 ≤ N := by dsimp [N]; norm_num
  let primes : Finset ℕ := {2, 3, 7, 11, 17, 31, 73, 173}
  have hsub : ∀ p ∈ primes, Nat.Prime p ∧ p ∣ N := by
    intro p hp
    simp only [primes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by dsimp [N]; norm_num⟩
    · exact ⟨by norm_num, by dsimp [N]; norm_num⟩
    · exact ⟨by norm_num, by dsimp [N]; norm_num⟩
    · exact ⟨by norm_num, by dsimp [N]; norm_num⟩
    · exact ⟨by norm_num, by dsimp [N]; norm_num⟩
    · exact ⟨by norm_num, by dsimp [N]; norm_num⟩
    · exact ⟨by norm_num, by dsimp [N]; norm_num⟩
    · exact ⟨by norm_num, by dsimp [N]; norm_num⟩
  have hdvd := dvd_primeRadical_of_prime_subset N hN_pos primes hsub
  have hprod_val : (∏ p ∈ primes, p) = 3074833146 := by decide
  have hrad_pos : 0 < primeRadical N := primeRadical_pos hN_pos
  have hle : 3074833146 ≤ primeRadical N := by
    rw [← hprod_val]
    exact Nat.le_of_dvd hrad_pos hdvd
  have hcmp : 2 ^ 16 * 1384 < 3074833146 := by norm_num
  exact lt_of_lt_of_le hcmp hle

/-! ## 5. Principal Declaration `#217` -/

/-- **Principal Declaration `#217` (`witt_simplex_dual_weight_and_multiblock_barrier`):**
Unifies dual Witt-weight Verschiebung additivity, `Lemma 3.2` harmonic fourth-moment decay,
`d`-variable simplex dilution and `G^e` base-slot divisibility, `(r + 2)`-term scale-conservation
decay `Q_r < 1`, and the certified `(16, 11, 8)` single-orbit `q < 1` witness. -/
theorem witt_simplex_dual_weight_and_multiblock_barrier :
    (∀ p i j : ℕ,
      wittDegWeight p j * wittEnergyWeight p i +
          wittDegWeight p i * wittEnergyWeight p j =
        wittEnergyWeight p (i + j)) ∧
    (∀ m : ℕ, 1 ≤ m →
      wittSimplexFourthMomentBound m ≤ 4 / Real.log ((m + 1 : ℕ) : ℝ)) ∧
    (∀ (e : ℕ) (D₀ ε z_G i₀ : ℝ),
      0 ≤ D₀ →
      (1 / 2 - ε / 4) * (e : ℝ) * D₀ ≤ z_G * D₀ + i₀ →
      z_G ≤ 1 / 2 + 3 * ε * (e : ℝ) / 4 →
      (((e : ℝ) - 1) / 2 - ε * (e : ℝ)) * D₀ ≤ i₀) ∧
    (∀ (r : ℕ) (H R : ℝ) (bLog uLog : Fin r → ℝ),
      1 ≤ r → 0 < H → 0 ≤ R →
      ∑ m : Fin r, (bLog m - uLog m) ≤ ((r - 1 : ℕ) : ℝ) * H →
      ∑ m : Fin r, uLog m < R →
      multiTermWittQuality r H R (H + ∑ m : Fin r, bLog m) < 1) ∧
    ((3 ^ 11 * 511 + 179707 = 2 ^ 16 * 1384) ∧
      (2 ^ 16 * 1384 < primeRadical (3 * 511 * 179707 * 2 * 1384))) := by
  refine ⟨witt_verschiebung_pure_slot_energy_add, ?_, ?_, ?_, ?_⟩
  · intro m hm
    exact wittSimplexFourthMomentBound_le_four_div_log hm
  · intro e D₀ ε z_G i₀ hD₀ hdeg hzG
    exact witt_ge_power_base_slot_divisibility_order e D₀ ε z_G i₀ hD₀ hdeg hzG
  · intro r H R bLog uLog hr hH hR halign hdiv
    exact multiblock_scale_conservation_quality_lt_one r hr H R hH hR bLog uLog halign hdiv
  · exact ⟨single_orbit_witness_16_11_8_radical_gt.2.1,
      single_orbit_witness_16_11_8_radical_gt.2.2⟩

end PostTaoBridge.WittSimplexDualWeightCore

-- APAF Bioinformatics | WittSimplexDualWeightCore.lean | Approved | 2026-12-13
