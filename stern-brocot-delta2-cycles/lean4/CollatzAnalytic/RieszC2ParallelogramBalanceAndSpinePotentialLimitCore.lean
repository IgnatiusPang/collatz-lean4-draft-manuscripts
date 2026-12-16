import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import CollatzAnalytic.UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore

/-!
# `(C, 2)` Riesz-Cesaro Parallelogram Balance, Abelian Top-Edge Vanishing, and Positive-Potential Supercritical Trigger (`#440`)

Campaign 62 (`Track 62A`, `#440`): defines `spineCesaroPot`, `spineFullCesaroPot`, `spineRieszC2Pot`,
`spineFullRieszC2Pot`; proves Abelian Top-Edge `(C, 2)` vanishing (`0` premises), unconditional
upper Cauchy (`0` premises), positive-potential supercritical convergence (`0` extra premises),
and two-sided supercritical Cauchy stabilisation.
-/

namespace CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore

open scoped BigOperators Classical
open Real Filter
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
open CollatzAnalytic.FullFanCesaroFluxVanishingAndSpinePotentialCauchyCore
open CollatzAnalytic.UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore

/-! ## 1. Spine `(C, 1)` & `(C, 2)` Riesz-Cesàro Potentials -/

/-- `(C, 1)` Cesàro spine potential `Φ_D(r) = (1 / D) ∑_{k=2}^D v^(k)(r) / r`. -/
noncomputable def spineCesaroPot (r D : ℕ) : ℝ :=
  (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc 2 D, towerEigVec k r / (r : ℝ)

/-- Full `(C, 1)` Cesàro spine potential `Φ̃_D(r) = (1 / D) ∑_{k=1}^D v^(k)(r) / r`. -/
noncomputable def spineFullCesaroPot (r D : ℕ) : ℝ :=
  (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc 1 D, towerEigVec k r / (r : ℝ)

/-- `(C, 2)` Riesz-Cesàro spine potential `Ψ_H(r) = (1 / H) ∑_{D=1}^H Φ_D(r)`. -/
noncomputable def spineRieszC2Pot (r H : ℕ) : ℝ :=
  (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, spineCesaroPot r D

/-- Full `(C, 2)` Riesz-Cesàro spine potential `Ψ̃_H(r) = (1 / H) ∑_{D=1}^H Φ̃_D(r)`. -/
noncomputable def spineFullRieszC2Pot (r H : ℕ) : ℝ :=
  (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, spineFullCesaroPot r D

lemma orbit_ge_five_of_one_le {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t : ℕ} (ht : 1 ≤ t) : 5 ≤ u t := by
  have h3 := nonperiodic_syracuse_ge_three hu t
  have hodd := (hu.1 t).2
  have hcop := ssb_orbit_coprime_three hu ht
  omega

lemma towerEigVec_nonneg_all : ∀ k r : ℕ, 0 ≤ towerEigVec k r
  | 0, _ => by simp [towerEigVec]
  | 1, r => by
      simp only [towerEigVec, towerBaseV1, modThreeFibreAvg]
      rcases Nat.mod_lt r (by decide : 0 < 3) with hlt
      interval_cases r % 3 <;> norm_num
  | k + 2, r => by
      have ih := towerEigVec_nonneg_all (k + 1)
      simp only [towerEigVec]
      refine mul_nonneg ?_ (Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) ?_)
      · have h2P : (1 : ℝ) < (2 : ℝ) ^ (2 * 3 ^ (k + 1)) :=
          one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by positivity)
        exact div_nonneg (by positivity) (by linarith only [h2P])
      · simp only [towerRHS]
        split_ifs
        · exact mul_nonneg (by norm_num) (ih _)
        · exact le_rfl

lemma spineCesaroPot_nonneg (r D : ℕ) : 0 ≤ spineCesaroPot r D := by
  unfold spineCesaroPot
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
    div_nonneg (towerEigVec_nonneg_all k r) (Nat.cast_nonneg r))

lemma spineFullCesaroPot_nonneg (r D : ℕ) : 0 ≤ spineFullCesaroPot r D := by
  unfold spineFullCesaroPot
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
    div_nonneg (towerEigVec_nonneg_all k r) (Nat.cast_nonneg r))

lemma spineRieszC2Pot_nonneg (r H : ℕ) : 0 ≤ spineRieszC2Pot r H :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ => spineCesaroPot_nonneg r D)

lemma spineFullRieszC2Pot_nonneg (r H : ℕ) : 0 ≤ spineFullRieszC2Pot r H :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ => spineFullCesaroPot_nonneg r D)

/-! ## 2. Abelian Summation by Parts & Top-Edge `(C, 2)` Vanishing (`0` Premises) -/

private lemma abel_sum_div_nat (a : ℕ → ℝ) (H : ℕ) :
    let S := fun D : ℕ => ∑ d ∈ Finset.Icc 1 D, a d
    (∑ D ∈ Finset.Icc 1 H, a D / (D : ℝ)) =
      S H / (H : ℝ) + ∑ D ∈ Finset.Icc 1 (H - 1), S D / ((D : ℝ) * ((D : ℝ) + 1)) := by
  intro S
  induction H with
  | zero => simp [S]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [S]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), ih]
      have hSn : S (m + 2) = S (m + 1) + a (m + 2) := by
        dsimp [S]; rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have hdiff : S (m + 1) / ((m + 1 : ℕ) : ℝ) - S (m + 1) / (((m + 1 : ℕ) : ℝ) + 1) =
          S (m + 1) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) := by
        field_simp [hm1.ne', hm2.ne']; ring
      have hrhs : ∑ D ∈ Finset.Icc 1 (m + 1), S D / ((D : ℝ) * ((D : ℝ) + 1)) =
          (∑ D ∈ Finset.Icc 1 m, S D / ((D : ℝ) * ((D : ℝ) + 1))) +
            S (m + 1) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      rw [show (m + 1 + 1 - 1 : ℕ) = m + 1 by omega, show (m + 1 - 1 : ℕ) = m by omega, hrhs, hSn]
      have heq1 : (↑(m + 2) : ℝ) = (↑(m + 1) : ℝ) + 1 := by push_cast; ring
      rw [heq1, add_div]
      linarith only [hdiff]

private lemma inv_succ_le_log_diff (D : ℕ) (hD : 1 ≤ D) :
    (1 : ℝ) / ((D : ℝ) + 1) ≤ Real.log ((D : ℝ) + 1) - Real.log (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (D : ℝ) / ((D : ℝ) + 1))
  rw [Real.log_div hD_pos.ne' (by positivity)] at hlog
  have hdiff : (D : ℝ) / ((D : ℝ) + 1) - 1 = -(1 / ((D : ℝ) + 1)) := by
    field_simp [(by positivity : (D : ℝ) + 1 ≠ 0)]; ring
  linarith only [hlog, hdiff]

private lemma sum_inv_succ_le_log (H : ℕ) (hH : 1 ≤ H) :
    ∑ D ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / ((D : ℝ) + 1) ≤ Real.log (H : ℝ) := by
  calc ∑ D ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / ((D : ℝ) + 1)
      ≤ ∑ D ∈ Finset.Icc 1 (H - 1), (Real.log ((D : ℝ) + 1) - Real.log (D : ℝ)) :=
        Finset.sum_le_sum fun D hD => inv_succ_le_log_diff D (Finset.mem_Icc.mp hD).1
    _ = Real.log (H : ℝ) := by
        rcases eq_or_lt_of_le hH with rfl | hH1
        · simp
        · have htel : ∀ m : ℕ, 1 ≤ m →
              ∑ D ∈ Finset.Icc 1 m, (Real.log ((D : ℝ) + 1) - Real.log (D : ℝ)) =
                Real.log ((m : ℝ) + 1) := by
            intro m hm
            induction m with
            | zero => omega
            | succ k ih =>
              rcases Nat.eq_zero_or_pos k with rfl | hk
              · simp
              · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih hk]; push_cast; ring
          have ht := htel (H - 1) (by omega)
          rw [ht, show ((H - 1 : ℕ) : ℝ) + 1 = (H : ℝ) by exact_mod_cast (by omega : (H - 1) + 1 = H)]

private lemma sum_inv_mul_succ_le_one (M : ℕ) :
    ∑ D ∈ Finset.Icc 1 M, (1 : ℝ) / ((D : ℝ) * ((D : ℝ) + 1)) ≤ 1 := by
  have heq : ∑ D ∈ Finset.Icc 1 M, (1 : ℝ) / ((D : ℝ) * ((D : ℝ) + 1)) = 1 - 1 / ((M : ℝ) + 1) := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
      push_cast
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 1 + 1 ≠ 0)]
      ring
  rw [heq]
  have hp : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
  linarith only [hp]

private lemma real_log_le_two_mul_sqrt (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith only [hx])
  have hlog := Real.log_le_sub_one_of_pos hs_pos
  have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc Real.log x = Real.log (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt (by linarith only [hx])]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_mul hs_pos.ne' hs_pos.ne']; ring
  linarith only [hlog, hsq]

/-- **Abelian Top-Edge `(C, 2)` Vanishing (`0` Premises, `Track 62A`, `#440`):** -/
theorem abelian_top_edge_riesz_c2_vanishing {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H,
        towerEigVec (D + 1) (u t) / ((D : ℝ) * (u t : ℝ)) ≤ ε := by
  obtain ⟨C_univ, hCu_pos, hCu⟩ := unconditional_spine_cesaro_potential_uniform_ceiling
  have hu5 : 5 ≤ u t := orbit_ge_five_of_one_le hu ht
  let D_min : ℕ := max (Nat.log 3 (u t) + 1) 2
  let a : ℕ → ℝ := fun d => towerEigVec (d + 1) (u t) / (u t : ℝ)
  let S : ℕ → ℝ := fun D => ∑ d ∈ Finset.Icc 1 D, a d
  let B₀ : ℝ := S D_min
  have ha_nn : ∀ d : ℕ, 0 ≤ a d := fun d => div_nonneg (towerEigVec_nonneg_all (d + 1) (u t)) (Nat.cast_nonneg _)
  have hB0_nn : 0 ≤ B₀ := Finset.sum_nonneg fun d _ => ha_nn d
  have hS_bound : ∀ D : ℕ, 1 ≤ D → S D ≤ B₀ + C_univ * (D : ℝ) := fun D hD1 => by
    by_cases hD_le : D ≤ D_min
    · have hle : S D ≤ B₀ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hD_le)
        fun _ _ _ => ha_nn _
      linarith only [hle, mul_nonneg hCu_pos.le (Nat.cast_nonneg D)]
    · have hD_ge : D_min ≤ D := by omega
      have h3pow : u t ≤ 3 ^ D := (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (u t)).le.trans
        (Nat.pow_le_pow_right (by decide : 1 ≤ 3) ((le_max_left _ _).trans hD_ge))
      have hceil := hCu hu t D ht hu5 ((le_max_right _ _).trans hD_ge) h3pow
      have hut_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (by omega : 0 < u t)
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
      have hCD : S D ≤ C_univ * (D : ℝ) := by
        dsimp [S, a]
        rw [← Finset.sum_div]
        have heq : (∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (u t)) / (u t : ℝ) =
            (D : ℝ) * ((1 / ((u t : ℝ) * (D : ℝ))) *
              ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (u t)) := by
          field_simp [hut_pos.ne', hD_pos.ne']
        rw [heq]
        calc (D : ℝ) * ((1 / ((u t : ℝ) * (D : ℝ))) *
                ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (u t))
            ≤ (D : ℝ) * C_univ := mul_le_mul_of_nonneg_left hceil hD_pos.le
          _ = C_univ * (D : ℝ) := by ring
      linarith only [hCD, hB0_nn]
  let K₁ : ℕ := Nat.ceil ((4 * B₀ + 2 * C_univ) / ε) + 2
  let K₂ : ℕ := Nat.ceil ((4 * C_univ / ε) ^ 2) + 2
  refine ⟨max K₁ K₂, by omega, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hterm_eq : ∑ D ∈ Finset.Icc 1 H, towerEigVec (D + 1) (u t) / ((D : ℝ) * (u t : ℝ)) =
      ∑ D ∈ Finset.Icc 1 H, a D / (D : ℝ) :=
    Finset.sum_congr rfl fun D _ => by dsimp [a]; rw [div_div, mul_comm]
  rw [hterm_eq, abel_sum_div_nat a H]
  dsimp only
  have hhead : S H / (H : ℝ) ≤ B₀ / (H : ℝ) + C_univ := by
    calc S H / (H : ℝ) ≤ (B₀ + C_univ * (H : ℝ)) / (H : ℝ) :=
          div_le_div_of_nonneg_right (hS_bound H hH1) hH_pos.le
      _ = B₀ / (H : ℝ) + C_univ := by field_simp [hH_pos.ne']
  have htail : ∑ D ∈ Finset.Icc 1 (H - 1), S D / ((D : ℝ) * ((D : ℝ) + 1)) ≤
      B₀ + C_univ * Real.log (H : ℝ) := by
    have hsplit : ∑ D ∈ Finset.Icc 1 (H - 1), S D / ((D : ℝ) * ((D : ℝ) + 1)) ≤
        ∑ D ∈ Finset.Icc 1 (H - 1), (B₀ / ((D : ℝ) * ((D : ℝ) + 1)) + C_univ / ((D : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun D hD => ?_
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hD).1
      calc S D / ((D : ℝ) * ((D : ℝ) + 1))
          ≤ (B₀ + C_univ * (D : ℝ)) / ((D : ℝ) * ((D : ℝ) + 1)) :=
            div_le_div_of_nonneg_right (hS_bound D (Finset.mem_Icc.mp hD).1) (by positivity)
        _ = B₀ / ((D : ℝ) * ((D : ℝ) + 1)) + C_univ / ((D : ℝ) + 1) := by
            field_simp [hD_pos.ne', (by positivity : (D : ℝ) + 1 ≠ 0)]
    rw [Finset.sum_add_distrib] at hsplit
    have h1 : ∑ D ∈ Finset.Icc 1 (H - 1), B₀ / ((D : ℝ) * ((D : ℝ) + 1)) ≤ B₀ := by
      have hf : ∑ D ∈ Finset.Icc 1 (H - 1), B₀ / ((D : ℝ) * ((D : ℝ) + 1)) =
          B₀ * ∑ D ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / ((D : ℝ) * ((D : ℝ) + 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D _ => by ring
      rw [hf]; exact (mul_le_mul_of_nonneg_left (sum_inv_mul_succ_le_one (H - 1)) hB0_nn).trans_eq (mul_one B₀)
    have h2 : ∑ D ∈ Finset.Icc 1 (H - 1), C_univ / ((D : ℝ) + 1) ≤ C_univ * Real.log (H : ℝ) := by
      have hf : ∑ D ∈ Finset.Icc 1 (H - 1), C_univ / ((D : ℝ) + 1) =
          C_univ * ∑ D ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / ((D : ℝ) + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D _ => by ring
      rw [hf]; exact mul_le_mul_of_nonneg_left (sum_inv_succ_le_log H hH1) hCu_pos.le
    linarith only [hsplit, h1, h2]
  have hB0_le : B₀ / (H : ℝ) ≤ B₀ := div_le_self hB0_nn (by exact_mod_cast hH1)
  have htotal : (1 / (H : ℝ)) * (S H / (H : ℝ) +
        ∑ D ∈ Finset.Icc 1 (H - 1), S D / ((D : ℝ) * ((D : ℝ) + 1))) ≤
      (2 * B₀ + C_univ) / (H : ℝ) + C_univ * (Real.log (H : ℝ) / (H : ℝ)) := by
    have hc : S H / (H : ℝ) + ∑ D ∈ Finset.Icc 1 (H - 1), S D / ((D : ℝ) * ((D : ℝ) + 1)) ≤
        (2 * B₀ + C_univ) + C_univ * Real.log (H : ℝ) := by linarith only [hhead, htail, hB0_le]
    calc (1 / (H : ℝ)) * (S H / (H : ℝ) +
            ∑ D ∈ Finset.Icc 1 (H - 1), S D / ((D : ℝ) * ((D : ℝ) + 1)))
        ≤ (1 / (H : ℝ)) * ((2 * B₀ + C_univ) + C_univ * Real.log (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (2 * B₀ + C_univ) / (H : ℝ) + C_univ * (Real.log (H : ℝ) / (H : ℝ)) := by ring
  have hpart1 : (2 * B₀ + C_univ) / (H : ℝ) ≤ ε / 2 := by
    have hK1_le : (K₁ : ℝ) ≤ (H : ℝ) := by exact_mod_cast (le_max_left K₁ K₂).trans hH
    have hceil_lt : (4 * B₀ + 2 * C_univ) / ε < (H : ℝ) := by
      have hc := Nat.le_ceil ((4 * B₀ + 2 * C_univ) / ε)
      have hK1_def : (K₁ : ℝ) = (Nat.ceil ((4 * B₀ + 2 * C_univ) / ε) : ℝ) + 2 := by
        dsimp [K₁]; push_cast; ring
      linarith only [hc, hK1_def, hK1_le]
    have hmul := (div_lt_iff₀ hε).mp hceil_lt
    rw [div_le_iff₀ hH_pos]; linarith only [hmul]
  have hpart2 : C_univ * (Real.log (H : ℝ) / (H : ℝ)) ≤ ε / 2 := by
    have h1H : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    have hs_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hH_pos
    have hlog := real_log_le_two_mul_sqrt (H : ℝ) h1H
    have hdiv_sq : Real.log (H : ℝ) / (H : ℝ) ≤ 2 / Real.sqrt (H : ℝ) := by
      have hsq : (H : ℝ) = Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) := (Real.mul_self_sqrt hH_pos.le).symm
      rw [div_le_div_iff₀ hH_pos hs_pos]
      calc Real.log (H : ℝ) * Real.sqrt (H : ℝ)
          ≤ (2 * Real.sqrt (H : ℝ)) * Real.sqrt (H : ℝ) := mul_le_mul_of_nonneg_right hlog hs_pos.le
        _ = 2 * (H : ℝ) := by rw [mul_assoc, ← hsq]
    have hK2_le : (K₂ : ℝ) ≤ (H : ℝ) := by exact_mod_cast (le_max_right K₁ K₂).trans hH
    have hsq_gt : (4 * C_univ / ε) ^ 2 < (H : ℝ) := by
      have hc := Nat.le_ceil ((4 * C_univ / ε) ^ 2)
      have hK2_def : (K₂ : ℝ) = (Nat.ceil ((4 * C_univ / ε) ^ 2) : ℝ) + 2 := by
        dsimp [K₂]; push_cast; ring
      linarith only [hc, hK2_def, hK2_le]
    have hrt_gt : 4 * C_univ / ε < Real.sqrt (H : ℝ) := by
      have h1 := Real.sqrt_lt_sqrt (by positivity) hsq_gt
      rwa [Real.sqrt_sq (by positivity)] at h1
    have h2_le : 2 / Real.sqrt (H : ℝ) ≤ ε / (2 * C_univ) := by
      have hmul := (div_lt_iff₀ hε).mp hrt_gt
      rw [div_le_div_iff₀ hs_pos (by positivity)]; linarith only [hmul]
    have hsimp : C_univ * (ε / (2 * C_univ)) = ε / 2 := by field_simp [hCu_pos.ne']
    calc C_univ * (Real.log (H : ℝ) / (H : ℝ))
        ≤ C_univ * (2 / Real.sqrt (H : ℝ)) := mul_le_mul_of_nonneg_left hdiv_sq hCu_pos.le
      _ ≤ C_univ * (ε / (2 * C_univ)) := mul_le_mul_of_nonneg_left h2_le hCu_pos.le
      _ = ε / 2 := hsimp
  linarith only [htotal, hpart1, hpart2]

/-! ## 3. `(C, 2)` Balance Identity, Upper Cauchy, Supercritical Trigger, & Two-Sided Cauchy -/

lemma finset_forall_nat_threshold {α : Type*} (S : Finset α) (P : α → ℕ → Prop)
    (hS : ∀ x ∈ S, ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H → P x H) :
    ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H → ∀ x ∈ S, P x H := by
  induction S using Finset.induction_on with
  | empty => exact ⟨2, le_rfl, fun _ _ _ hx => by simp at hx⟩
  | @insert a s ha ih =>
    obtain ⟨Ha, hHa2, hPa⟩ := hS a (Finset.mem_insert_self a s)
    obtain ⟨Hs, hHs2, hPs⟩ := ih fun x hx => hS x (Finset.mem_insert_of_mem hx)
    refine ⟨max Ha Hs, le_trans hHa2 (le_max_left _ _), fun H hH x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hPa H (le_trans (le_max_left Ha Hs) hH)
    · exact hPs H (le_trans (le_max_right Ha Hs) hH) x hxs

noncomputable def rieszSpineCu : ℝ :=
  Classical.choose unconditional_spine_cesaro_potential_uniform_ceiling

lemma rieszSpineCu_pos : 0 < rieszSpineCu :=
  (Classical.choose_spec unconditional_spine_cesaro_potential_uniform_ceiling).1

lemma spineFullRieszC2Pot_uniform_bound {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) (ht : 1 ≤ t) :
    ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      spineFullRieszC2Pot (u t) H ≤ rieszSpineCu + 8 / 5 + 1 ∧
      spineRieszC2Pot (u t) H ≤ rieszSpineCu + 8 / 5 + 1 := by
  set C_univ : ℝ := rieszSpineCu
  have hCu_pos : 0 < C_univ := rieszSpineCu_pos
  have hCu : ∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u → ∀ t D : ℕ, 1 ≤ t → 5 ≤ u t → 2 ≤ D →
      u t ≤ 3 ^ D → (1 / ((u t : ℝ) * (D : ℝ))) * ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (u t) ≤ C_univ :=
    (Classical.choose_spec unconditional_spine_cesaro_potential_uniform_ceiling).2
  have hu5 : 5 ≤ u t := orbit_ge_five_of_one_le hu ht
  let D_min : ℕ := max (Nat.log 3 (u t) + 1) 2
  let C_bd : ℝ := C_univ + 8 / 5 + 1
  let B₀ : ℝ := ∑ D ∈ Finset.Icc 1 (D_min - 1), spineFullCesaroPot (u t) D
  let H₀ : ℕ := max (Nat.ceil B₀ + 2) 2
  refine ⟨H₀, by omega, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hfull_le : ∀ D : ℕ, D_min ≤ D → spineFullCesaroPot (u t) D ≤ C_univ + 8 / 5 := fun D hD => by
    have h2D : 2 ≤ D := (le_max_right _ _).trans hD
    have h3pow : u t ≤ 3 ^ D := (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (u t)).le.trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 3) ((le_max_left _ _).trans hD))
    have hceil := hCu hu t D ht hu5 h2D h3pow
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hut_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (by omega : 0 < u t)
    have hsplit : ∑ k ∈ Finset.Icc 1 D, towerEigVec k (u t) / (u t : ℝ) =
        towerEigVec 1 (u t) / (u t : ℝ) +
          ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (u t) / (u t : ℝ) := by
      have hIcc1 : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp)]
      congr 1
      refine Finset.sum_bij (fun k _ => k - 1)
        (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ hk1 _ hk2 h => by rw [Finset.mem_Icc] at hk1 hk2; omega)
        (fun d hd => by rw [Finset.mem_Icc] at hd; exact ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k hk => by rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel (by omega : 1 ≤ k)])
    have htail : (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (u t) / (u t : ℝ) ≤
        C_univ := by
      have hsub : Finset.Icc 1 (D - 1) ⊆ Finset.Icc 1 D := Finset.Icc_subset_Icc_right (by omega)
      have hle : ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (u t) / (u t : ℝ) ≤
          ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (u t) / (u t : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
          div_nonneg (towerEigVec_nonneg_all (d + 1) (u t)) (Nat.cast_nonneg _)
      have heq : (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (u t) / (u t : ℝ) =
          (1 / ((u t : ℝ) * (D : ℝ))) * ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (u t) := by
        rw [← Finset.sum_div]; field_simp [hut_pos.ne', hD_pos.ne']
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (heq ▸ hceil)
    have hhead : (1 / (D : ℝ)) * (towerEigVec 1 (u t) / (u t : ℝ)) ≤ 8 / 5 := by
      have hv1 : towerEigVec 1 (u t) ≤ 14 := by
        simp only [towerEigVec, towerBaseV1, modThreeFibreAvg]
        rcases Nat.mod_lt (u t) (by decide : 0 < 3) with hlt
        interval_cases u t % 3 <;> norm_num
      have hprod : (10 : ℝ) ≤ (D : ℝ) * (u t : ℝ) := by
        have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h2D
        have hu_ge5 : (5 : ℝ) ≤ (u t : ℝ) := by exact_mod_cast hu5
        nlinarith
      calc (1 / (D : ℝ)) * (towerEigVec 1 (u t) / (u t : ℝ))
          ≤ (1 / (D : ℝ)) * (14 / (u t : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv1 hut_pos.le) (by positivity)
        _ = 14 / ((D : ℝ) * (u t : ℝ)) := by ring
        _ ≤ 14 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hprod
        _ ≤ 8 / 5 := by norm_num
    unfold spineFullCesaroPot
    rw [hsplit, mul_add]
    linarith only [hhead, htail]
  have hsum_full : ∑ D ∈ Finset.Icc 1 H, spineFullCesaroPot (u t) D ≤
      B₀ + (C_univ + 8 / 5) * (H : ℝ) := by
    by_cases hHD : D_min ≤ H
    · have hU : Finset.Icc 1 H = Finset.Icc 1 (D_min - 1) ∪ Finset.Icc D_min H := by
        ext D; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (D_min - 1)) (Finset.Icc D_min H) :=
        Finset.disjoint_left.mpr fun D h1 h2 => by rw [Finset.mem_Icc] at h1 h2; omega
      have hhi : ∑ D ∈ Finset.Icc D_min H, spineFullCesaroPot (u t) D ≤ (C_univ + 8 / 5) * (H : ℝ) := by
        calc ∑ D ∈ Finset.Icc D_min H, spineFullCesaroPot (u t) D
            ≤ ∑ _D ∈ Finset.Icc D_min H, (C_univ + 8 / 5) :=
              Finset.sum_le_sum fun D hD => hfull_le D (Finset.mem_Icc.mp hD).1
          _ = (C_univ + 8 / 5) * (((Finset.Icc D_min H).card : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (C_univ + 8 / 5) * (H : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hCu_pos])
              rw [Nat.card_Icc]; exact_mod_cast (by omega : H + 1 - D_min ≤ H)
      rw [hU, Finset.sum_union hdisj]; exact add_le_add le_rfl hhi
    · have h1 : ∑ D ∈ Finset.Icc 1 H, spineFullCesaroPot (u t) D ≤ B₀ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega : H ≤ D_min - 1))
          fun _ _ _ => spineFullCesaroPot_nonneg (u t) _
      linarith only [h1, mul_nonneg (by linarith only [hCu_pos] : 0 ≤ C_univ + 8 / 5) (Nat.cast_nonneg H)]
  have hB0_div : B₀ / (H : ℝ) ≤ 1 := by
    have hH_gt : B₀ < (H : ℝ) := by
      have hc := Nat.le_ceil B₀
      have h0 : (Nat.ceil B₀ : ℝ) + 2 ≤ (H₀ : ℝ) := by exact_mod_cast le_max_left (Nat.ceil B₀ + 2) 2
      have hh : (H₀ : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      linarith only [hc, h0, hh]
    exact (div_le_one hH_pos).mpr hH_gt.le
  have hfull_fin : spineFullRieszC2Pot (u t) H ≤ C_bd := by
    unfold spineFullRieszC2Pot
    calc (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, spineFullCesaroPot (u t) D
        ≤ (1 / (H : ℝ)) * (B₀ + (C_univ + 8 / 5) * (H : ℝ)) := mul_le_mul_of_nonneg_left hsum_full (by positivity)
      _ = B₀ / (H : ℝ) + (C_univ + 8 / 5) := by field_simp [hH_pos.ne']
      _ ≤ 1 + (C_univ + 8 / 5) := by linarith only [hB0_div]
      _ = C_bd := by dsimp [C_bd]; ring
  have hpot_le : spineRieszC2Pot (u t) H ≤ spineFullRieszC2Pot (u t) H := by
    unfold spineRieszC2Pot spineFullRieszC2Pot spineCesaroPot spineFullCesaroPot
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by decide))
        fun k _ _ => div_nonneg (towerEigVec_nonneg_all k (u t)) (Nat.cast_nonneg _)) (by positivity)) (by positivity)
  exact ⟨hfull_fin, hpot_le.trans hfull_fin⟩

lemma riesz_c2_parallelogram_balance_identity {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) {N₁ N₂ H : ℕ} (hN1 : 1 ≤ N₁) (hN : N₁ < N₂) (_hH : 1 ≤ H) :
    spineRieszC2Pot (u N₂) H - spineRieszC2Pot (u N₁) H +
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂, spineFullRieszC2Pot (u (t - 1)) H / (3 * (u (t - 1) : ℝ) + 1) =
      (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ)) *
          ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D, (∑' a : ℕ, sideRayFluxTerm u hu k t a) -
        (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ)) *
          ∑ t ∈ Finset.Icc (N₁ + 1) N₂, towerEigVec (D + 1) (u t) / (u t : ℝ) +
        ((1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ))) *
          ∑ t ∈ Finset.Ico N₁ N₂, towerEigVec 1 (u t) / (u t : ℝ) := by
  have htel_div : ∀ D ∈ Finset.Icc 1 H,
      spineCesaroPot (u N₂) D - spineCesaroPot (u N₁) D +
          ∑ t ∈ Finset.Icc (N₁ + 1) N₂, spineFullCesaroPot (u (t - 1)) D / (3 * (u (t - 1) : ℝ) + 1) =
        (1 / (D : ℝ)) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
            (∑' a : ℕ, sideRayFluxTerm u hu k t a) -
          (1 / (D : ℝ)) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, towerEigVec (D + 1) (u t) / (u t : ℝ) +
          (1 / (D : ℝ)) * ∑ t ∈ Finset.Ico N₁ N₂, towerEigVec 1 (u t) / (u t : ℝ) := fun D hD => by
    have htel := spine_side_branch_parallelogram_telescoping hu hN1 hN (Finset.mem_Icc.mp hD).1
    have hcurv : ∑ t ∈ Finset.Icc (N₁ + 1) N₂, spineFullCesaroPot (u (t - 1)) D / (3 * (u (t - 1) : ℝ) + 1) =
        (1 / (D : ℝ)) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          towerEigVec k (u (t - 1)) / ((u (t - 1) : ℝ) * (3 * (u (t - 1) : ℝ) + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      unfold spineFullCesaroPot; rw [mul_div_assoc, Finset.sum_div]
      exact congrArg ((1 / (D : ℝ)) * ·) (Finset.sum_congr rfl fun k _ => by rw [div_div])
    unfold spineCesaroPot; rw [hcurv]
    have hm := congrArg (fun z => (1 / (D : ℝ)) * z) htel
    linarith only [hm]
  have hsum := Finset.sum_congr rfl htel_div
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  unfold spineRieszC2Pot spineFullRieszC2Pot
  have hcurv_eq :
      (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          spineFullCesaroPot (u (t - 1)) D / (3 * (u (t - 1) : ℝ) + 1) =
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          ((1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, spineFullCesaroPot (u (t - 1)) D) /
            (3 * (u (t - 1) : ℝ) + 1) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_div]; ring
  have hbot_eq :
      (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ)) *
          ∑ t ∈ Finset.Ico N₁ N₂, towerEigVec 1 (u t) / (u t : ℝ) =
        ((1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ))) *
          ∑ t ∈ Finset.Ico N₁ N₂, towerEigVec 1 (u t) / (u t : ℝ) := by
    rw [← Finset.sum_mul]; ring
  have hm := congrArg (fun z => (1 / (H : ℝ)) * z) hsum
  linarith only [hm, hcurv_eq, hbot_eq]

lemma bot_edge_riesz_c2_vanishing (u : ℕ → ℕ) (N₁ N₂ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      ((1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ))) *
        ∑ t ∈ Finset.Ico N₁ N₂, towerEigVec 1 (u t) / (u t : ℝ) ≤ ε := by
  let B : ℝ := ∑ t ∈ Finset.Ico N₁ N₂, towerEigVec 1 (u t) / (u t : ℝ)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun t _ => div_nonneg (towerEigVec_nonneg_all 1 (u t)) (Nat.cast_nonneg _)
  let K : ℕ := Nat.ceil ((3 * (B + 1) / ε) ^ 2) + 2
  refine ⟨max K 2, by omega, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hsum_inv : ∑ D ∈ Finset.Icc 1 H, (1 : ℝ) / (D : ℝ) ≤ 1 + Real.log (H : ℝ) := by
    have hrew : ∑ D ∈ Finset.Icc 1 H, (1 : ℝ) / (D : ℝ) = 1 + ∑ D ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / ((D : ℝ) + 1) := by
      have hIcc1 : Finset.Icc 1 H = insert 1 (Finset.Icc 2 H) := by
        ext D; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp)]
      norm_num
      refine Finset.sum_bij (fun D _ => D - 1)
        (fun D hD => by rw [Finset.mem_Icc] at hD ⊢; omega)
        (fun _ h1 _ h2 h => by rw [Finset.mem_Icc] at h1 h2; omega)
        (fun d hd => by rw [Finset.mem_Icc] at hd; exact ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun D hD => by
          rw [Finset.mem_Icc] at hD
          have hcast : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ D)
          rw [hcast])
    linarith only [hrew, sum_inv_succ_le_log H hH1]
  have h1H : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hs_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hH_pos
  have hsq : (H : ℝ) = Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) := (Real.mul_self_sqrt hH_pos.le).symm
  have hbound : (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 : ℝ) / (D : ℝ) ≤ 3 / Real.sqrt (H : ℝ) := by
    have h1s : (1 : ℝ) ≤ Real.sqrt (H : ℝ) := Real.one_le_sqrt.mpr h1H
    have hnum : (1 : ℝ) + Real.log (H : ℝ) ≤ 3 * Real.sqrt (H : ℝ) := by
      linarith only [h1s, real_log_le_two_mul_sqrt (H : ℝ) h1H]
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hH_pos hs_pos]
    calc (∑ D ∈ Finset.Icc 1 H, (1 : ℝ) / (D : ℝ)) * Real.sqrt (H : ℝ)
        ≤ (1 + Real.log (H : ℝ)) * Real.sqrt (H : ℝ) := mul_le_mul_of_nonneg_right hsum_inv hs_pos.le
      _ ≤ (3 * Real.sqrt (H : ℝ)) * Real.sqrt (H : ℝ) := mul_le_mul_of_nonneg_right hnum hs_pos.le
      _ = 3 * (H : ℝ) := by rw [mul_assoc, ← hsq]
  have hK_le : (K : ℝ) ≤ (H : ℝ) := by exact_mod_cast (le_max_left K 2).trans hH
  have hsq_gt : (3 * (B + 1) / ε) ^ 2 < (H : ℝ) := by
    have hc := Nat.le_ceil ((3 * (B + 1) / ε) ^ 2)
    have hK_def : (K : ℝ) = (Nat.ceil ((3 * (B + 1) / ε) ^ 2) : ℝ) + 2 := by dsimp [K]; push_cast; ring
    linarith only [hc, hK_def, hK_le]
  have hrt_gt : 3 * (B + 1) / ε < Real.sqrt (H : ℝ) := by
    have h1 := Real.sqrt_lt_sqrt (by positivity) hsq_gt
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hmul : 3 * (B + 1) < ε * Real.sqrt (H : ℝ) := by have hm := (div_lt_iff₀ hε).mp hrt_gt; linarith only [hm]
  have h3B : (3 / Real.sqrt (H : ℝ)) * B ≤ ε := by
    have h3 : (3 / Real.sqrt (H : ℝ)) * (B + 1) ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos]; linarith only [hmul]
    have hnn : (0 : ℝ) ≤ 3 / Real.sqrt (H : ℝ) := by positivity
    nlinarith
  exact (mul_le_mul_of_nonneg_right hbound hB_nn).trans h3B

lemma sideRay_riesz_c2_vanishing_of_cesaro {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (N₁ N₂ D₀ : ℕ) {ε : ℝ} (hε : 0 < ε) (hD0 : 2 ≤ D₀)
    (hces : ∀ D : ℕ, D₀ ≤ D →
      (1 / (D : ℝ)) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
        (∑' a : ℕ, sideRayFluxTerm u hu k t a) ≤ ε / 2) :
    ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ)) *
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          (∑' a : ℕ, sideRayFluxTerm u hu k t a) ≤ ε := by
  let f : ℕ → ℝ := fun D => (1 / (D : ℝ)) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
    (∑' a : ℕ, sideRayFluxTerm u hu k t a)
  have hf_nn : ∀ D : ℕ, 0 ≤ f D := fun D => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun k hk =>
      tsum_nonneg fun _ => sideRayFluxTerm_nonneg hu (Finset.mem_Icc.mp hk).1)
  let B : ℝ := ∑ D ∈ Finset.Icc 1 (D₀ - 1), f D
  let K : ℕ := Nat.ceil (2 * B / ε) + 2
  refine ⟨max K D₀, by omega, fun H hH => ?_⟩
  have hD0_le : D₀ ≤ H := (le_max_right K D₀).trans hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hU : Finset.Icc 1 H = Finset.Icc 1 (D₀ - 1) ∪ Finset.Icc D₀ H := by
    ext D; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (D₀ - 1)) (Finset.Icc D₀ H) := by
    rw [Finset.disjoint_left]; intro D h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hsum_le : ∑ D ∈ Finset.Icc 1 H, f D = B + ∑ D ∈ Finset.Icc D₀ H, f D := by
    rw [hU, Finset.sum_union hdisj]
  have hhi : ∑ D ∈ Finset.Icc D₀ H, f D ≤ (ε / 2) * (H : ℝ) := by
    calc ∑ D ∈ Finset.Icc D₀ H, f D ≤ ∑ _D ∈ Finset.Icc D₀ H, (ε / 2) :=
          Finset.sum_le_sum fun D hD => hces D (Finset.mem_Icc.mp hD).1
      _ = (ε / 2) * (((Finset.Icc D₀ H).card : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (ε / 2) * (H : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Nat.card_Icc]; exact_mod_cast (by omega : H + 1 - D₀ ≤ H)
  have hK_le : (K : ℝ) ≤ (H : ℝ) := by exact_mod_cast (le_max_left K D₀).trans hH
  have hB_gt : 2 * B / ε < (H : ℝ) := by
    have hc := Nat.le_ceil (2 * B / ε)
    have hK_def : (K : ℝ) = (Nat.ceil (2 * B / ε) : ℝ) + 2 := by dsimp [K]; push_cast; ring
    linarith only [hc, hK_def, hK_le]
  have hB_div : B / (H : ℝ) ≤ ε / 2 := by
    have hmul := (div_lt_iff₀ hε).mp hB_gt; rw [div_le_iff₀ hH_pos]; linarith only [hmul]
  calc (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, f D
      ≤ (1 / (H : ℝ)) * (B + (ε / 2) * (H : ℝ)) := by
        rw [hsum_le]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hhi) (by positivity)
    _ = B / (H : ℝ) + ε / 2 := by field_simp [hH_pos.ne']
    _ ≤ ε / 2 + ε / 2 := by linarith only [hB_div]
    _ = ε := by ring

/-- **Unconditional `(C, 2)` Riesz-Cesàro Spine Upper Cauchy (`0` Premises, `Track 62A`, `#440`):** -/
theorem unconditional_riesz_c2_spine_upper_cauchy {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) {ε : ℝ} (hε : 0 < ε) :
    ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
      ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
        spineRieszC2Pot (u N₂) H - spineRieszC2Pot (u N₁) H ≤ ε := by
  obtain ⟨N_ε, hNε1, hside⟩ := unconditional_untruncated_tsum_side_ray_cesaro_vanishing hu (ε := ε / 4) (by positivity)
  refine ⟨N_ε, hNε1, fun N₁ N₂ hN1 hN12 => ?_⟩
  obtain ⟨D₀, hD0, hces⟩ := hside N₁ N₂ hN1 hN12
  obtain ⟨H_side, hHs2, hside_c2⟩ := sideRay_riesz_c2_vanishing_of_cesaro hu N₁ N₂ D₀ (by positivity : 0 < ε / 2) hD0
    (fun D hD => by linarith only [hces D hD])
  obtain ⟨H_bot, hHb2, hbot_c2⟩ := bot_edge_riesz_c2_vanishing u N₁ N₂ (by positivity : 0 < ε / 2)
  refine ⟨max H_side H_bot, le_trans hHs2 (le_max_left _ _), fun H hH => ?_⟩
  have hbal := riesz_c2_parallelogram_balance_identity hu (le_trans hNε1 hN1) hN12 (by omega : 1 ≤ H)
  have htop_nn : 0 ≤ (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ)) *
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, towerEigVec (D + 1) (u t) / (u t : ℝ) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ => div_nonneg (towerEigVec_nonneg_all (D + 1) (u t)) (Nat.cast_nonneg _)))
  have hcurv_nn : 0 ≤ ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
      spineFullRieszC2Pot (u (t - 1)) H / (3 * (u (t - 1) : ℝ) + 1) :=
    Finset.sum_nonneg fun t _ => div_nonneg (spineFullRieszC2Pot_nonneg (u (t - 1)) H) (by positivity)
  linarith only [hbal, htop_nn, hcurv_nn, hside_c2 H (le_trans (le_max_left _ _) hH),
    hbot_c2 H (le_trans (le_max_right _ _) hH)]

/-- **Positive `(C, 2)` Spine-Potential Supercritical Trigger (`0` Extra Premises, `Track 62A`, `#440`):** -/
theorem positive_riesz_c2_spine_potential_forces_harmonic_convergence {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) {c₀ : ℝ} (hc0 : 0 < c₀) {N₀ : ℕ} (hN0 : 1 ≤ N₀)
    (hfloor : ∀ N₁ N₂ H₀ : ℕ, N₀ ≤ N₁ → N₁ < N₂ →
      ∃ H : ℕ, H₀ ≤ H ∧ ∀ s ∈ Finset.Icc N₁ N₂, c₀ ≤ spineFullRieszC2Pot (u s) H) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C := by
  obtain ⟨N_side, _, hside⟩ := unconditional_untruncated_tsum_side_ray_cesaro_vanishing hu (ε := 1 / 2) (by norm_num)
  let N₁ : ℕ := max N₀ N_side
  have hN1_ge1 : 1 ≤ N₁ := le_trans hN0 (le_max_left N₀ N_side)
  let C_N1 : ℝ := rieszSpineCu + 8 / 5 + 1
  have hCN1_pos : 0 < C_N1 := by dsimp [C_N1]; linarith only [rieszSpineCu_pos]
  obtain ⟨H_pot, _, hpot⟩ := spineFullRieszC2Pot_uniform_bound hu N₁ hN1_ge1
  let B_pre : ℝ := ∑ t ∈ Finset.Icc 1 (N₁ - 1), (1 : ℝ) / (u t : ℝ)
  have hBpre_nn : 0 ≤ B_pre := Finset.sum_nonneg fun t _ => by positivity
  refine ⟨B_pre + (4 / c₀) * (C_N1 + 2) + 1, by positivity, fun N => ?_⟩
  let N₂ : ℕ := max (N + 1) (N₁ + 1)
  have hN12 : N₁ < N₂ := by omega
  obtain ⟨D₀, hD0, hces⟩ := hside N₁ N₂ (le_max_right N₀ N_side) hN12
  obtain ⟨H_side, _, hside_c2⟩ := sideRay_riesz_c2_vanishing_of_cesaro hu N₁ N₂ D₀ (by norm_num : (0 : ℝ) < 1) hD0
    (fun D hD => by linarith only [hces D hD])
  obtain ⟨H_bot, _, hbot_c2⟩ := bot_edge_riesz_c2_vanishing u N₁ N₂ (by norm_num : (0 : ℝ) < 1)
  obtain ⟨H, hH_ge, hH_fl⟩ := hfloor N₁ N₂ (max H_pot (max H_side H_bot)) (le_max_left N₀ N_side) hN12
  have hbal := riesz_c2_parallelogram_balance_identity hu hN1_ge1 hN12 (by omega : 1 ≤ H)
  have htop_nn : 0 ≤ (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ)) *
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, towerEigVec (D + 1) (u t) / (u t : ℝ) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ => div_nonneg (towerEigVec_nonneg_all (D + 1) (u t)) (Nat.cast_nonneg _)))
  have hpot_N1 : spineRieszC2Pot (u N₁) H ≤ C_N1 :=
    (hpot H (le_trans (le_max_left _ _) hH_ge)).2
  have hcurv_ub : ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
      spineFullRieszC2Pot (u (t - 1)) H / (3 * (u (t - 1) : ℝ) + 1) ≤ C_N1 + 2 := by
    linarith only [hbal, spineRieszC2Pot_nonneg (u N₂) H, hpot_N1, htop_nn,
      hside_c2 H (le_trans (le_trans (le_max_left H_side H_bot) (le_max_right _ _)) hH_ge),
      hbot_c2 H (le_trans (le_trans (le_max_right H_side H_bot) (le_max_right _ _)) hH_ge)]
  have hcurv_lb : ∑ t ∈ Finset.Icc (N₁ + 1) N₂, c₀ / (3 * (u (t - 1) : ℝ) + 1) ≤
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, spineFullRieszC2Pot (u (t - 1)) H / (3 * (u (t - 1) : ℝ) + 1) :=
    Finset.sum_le_sum fun t ht => div_le_div_of_nonneg_right
      (hH_fl (t - 1) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
        by have := (Finset.mem_Icc.mp ht).2; omega⟩)) (by positivity)
  have hinv_tail : ∑ s ∈ Finset.Icc N₁ N, (1 : ℝ) / (u s : ℝ) ≤ (4 / c₀) * (C_N1 + 2) := by
    by_cases hle : N₁ ≤ N
    · have hreidx : ∑ s ∈ Finset.Icc N₁ (N₂ - 1), c₀ / (4 * (u s : ℝ)) =
          ∑ t ∈ Finset.Icc (N₁ + 1) N₂, c₀ / (4 * (u (t - 1) : ℝ)) :=
        Finset.sum_bij (fun s _ => s + 1) (fun s hs => by rw [Finset.mem_Icc] at hs ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun t ht => by rw [Finset.mem_Icc] at ht; exact ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ => by simp)
      have hsum_c0 : ∑ s ∈ Finset.Icc N₁ N, (c₀ / 4) * ((1 : ℝ) / (u s : ℝ)) ≤ C_N1 + 2 := by
        calc ∑ s ∈ Finset.Icc N₁ N, (c₀ / 4) * ((1 : ℝ) / (u s : ℝ))
            = ∑ s ∈ Finset.Icc N₁ N, c₀ / (4 * (u s : ℝ)) := Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ s ∈ Finset.Icc N₁ (N₂ - 1), c₀ / (4 * (u s : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega : N ≤ N₂ - 1))
                fun _ _ _ => by positivity
          _ = ∑ t ∈ Finset.Icc (N₁ + 1) N₂, c₀ / (4 * (u (t - 1) : ℝ)) := hreidx
          _ ≤ ∑ t ∈ Finset.Icc (N₁ + 1) N₂, c₀ / (3 * (u (t - 1) : ℝ) + 1) :=
              Finset.sum_le_sum fun t _ => by
                have hu1 : 1 ≤ u (t - 1) := (hu.1 (t - 1)).1
                exact div_le_div_of_nonneg_left hc0.le (by positivity)
                  (by exact_mod_cast (by omega : 3 * u (t - 1) + 1 ≤ 4 * u (t - 1)))
          _ ≤ C_N1 + 2 := hcurv_lb.trans hcurv_ub
      rw [← Finset.mul_sum] at hsum_c0
      have hfac := mul_le_mul_of_nonneg_left hsum_c0 (by positivity : 0 ≤ 4 / c₀)
      have hsimp : (4 / c₀) * ((c₀ / 4) * ∑ s ∈ Finset.Icc N₁ N, (1 : ℝ) / (u s : ℝ)) =
          ∑ s ∈ Finset.Icc N₁ N, (1 : ℝ) / (u s : ℝ) := by field_simp [hc0.ne']
      linarith only [hfac, hsimp]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  have hU : Finset.Icc 1 N ⊆ Finset.Icc 1 (N₁ - 1) ∪ Finset.Icc N₁ N := fun t ht => by
    rw [Finset.mem_Icc] at ht
    by_cases hlt : t < N₁
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, ht.2⟩)
  have hdisj : Disjoint (Finset.Icc 1 (N₁ - 1)) (Finset.Icc N₁ N) := by
    rw [Finset.disjoint_left]; intro t h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hsplit : ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ B_pre + ∑ s ∈ Finset.Icc N₁ N, (1 : ℝ) / (u s : ℝ) := by
    calc ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 (N₁ - 1) ∪ Finset.Icc N₁ N, (1 : ℝ) / (u t : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => by positivity
      _ = B_pre + ∑ s ∈ Finset.Icc N₁ N, (1 : ℝ) / (u s : ℝ) := Finset.sum_union hdisj
  linarith only [hsplit, hinv_tail]

/-- **Supercritical `(C, 2)` Two-Sided Cauchy Stabilisation (`Track 62A`, `#440`):** -/
theorem supercritical_riesz_c2_two_sided_cauchy {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
      ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
        |spineRieszC2Pot (u N₂) H - spineRieszC2Pot (u N₁) H| ≤ ε := by
  obtain ⟨N_up, hNup1, hup⟩ := unconditional_riesz_c2_spine_upper_cauchy hu hε
  let C_bd : ℝ := rieszSpineCu + 8 / 5 + 1
  have hCbd_pos : 0 < C_bd := by dsimp [C_bd]; linarith only [rieszSpineCu_pos]
  let ε_tail : ℝ := (3 * ε) / (2 * C_bd)
  have ht_lim : Tendsto (fun N : ℕ => ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ)) atTop
      (nhds (∑' t : ℕ, (1 : ℝ) / (u t : ℝ))) := (syr_inv_summable hu hC hser).1.hasSum.tendsto_sum_nat
  obtain ⟨N_tail, hNt_lim⟩ := (Metric.tendsto_atTop.mp ht_lim) (ε_tail / 2) (by positivity)
  refine ⟨max N_up (max N_tail 1), le_trans hNup1 (le_max_left _ _), fun N₁ N₂ hN1 hN12 => ?_⟩
  obtain ⟨H_up, hHu2, hup_bd⟩ := hup N₁ N₂ (le_trans (le_max_left _ _) hN1) hN12
  have hdiff_pos : (0 : ℝ) < ((N₂ - N₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N₂ - N₁)
  let δ_top : ℝ := (ε / 2) / ((N₂ - N₁ : ℕ) : ℝ)
  obtain ⟨H_top, _, htop_each⟩ := finset_forall_nat_threshold (Finset.Icc (N₁ + 1) N₂)
    (fun t H => (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, towerEigVec (D + 1) (u t) / ((D : ℝ) * (u t : ℝ)) ≤ δ_top)
    (fun t ht => abelian_top_edge_riesz_c2_vanishing hu (by have := (Finset.mem_Icc.mp ht).1; omega) (by positivity))
  obtain ⟨H_pot, _, hpot_each⟩ := finset_forall_nat_threshold (Finset.Ico N₁ N₂)
    (fun s H => spineFullRieszC2Pot (u s) H ≤ C_bd)
    (fun s hs => by
      have hs1 : 1 ≤ s := by have := (Finset.mem_Ico.mp hs).1; omega
      obtain ⟨H_s, hHs2, hs_bd⟩ := spineFullRieszC2Pot_uniform_bound hu s hs1
      exact ⟨H_s, hHs2, fun H hH => (hs_bd H hH).1⟩)
  refine ⟨max H_up (max H_top H_pot), le_trans hHu2 (le_max_left _ _), fun H hH => ?_⟩
  rw [abs_sub_le_iff]
  refine ⟨hup_bd H (le_trans (le_max_left _ _) hH), ?_⟩
  have hbal := riesz_c2_parallelogram_balance_identity hu (by omega : 1 ≤ N₁) hN12 (by omega : 1 ≤ H)
  have hside_nn : 0 ≤ (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ)) *
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D, (∑' a : ℕ, sideRayFluxTerm u hu k t a) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun k hk =>
        tsum_nonneg fun _ => sideRayFluxTerm_nonneg hu (Finset.mem_Icc.mp hk).1))
  have hbot_nn : 0 ≤ ((1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ))) *
      ∑ t ∈ Finset.Ico N₁ N₂, towerEigVec 1 (u t) / (u t : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ => by positivity))
      (Finset.sum_nonneg fun t _ => div_nonneg (towerEigVec_nonneg_all 1 (u t)) (Nat.cast_nonneg _))
  have htop_swap : (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ)) *
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂, towerEigVec (D + 1) (u t) / (u t : ℝ) =
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H,
        towerEigVec (D + 1) (u t) / ((D : ℝ) * (u t : ℝ)) := by
    have hin : ∀ D ∈ Finset.Icc 1 H, (1 / (D : ℝ)) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, towerEigVec (D + 1) (u t) / (u t : ℝ) =
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂, towerEigVec (D + 1) (u t) / ((D : ℝ) * (u t : ℝ)) := fun D _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [Finset.sum_congr rfl hin, Finset.sum_comm, Finset.mul_sum]
  have htop_le : (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, (1 / (D : ℝ)) *
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂, towerEigVec (D + 1) (u t) / (u t : ℝ) ≤ ε / 2 := by
    rw [htop_swap]
    calc ∑ t ∈ Finset.Icc (N₁ + 1) N₂, (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H,
            towerEigVec (D + 1) (u t) / ((D : ℝ) * (u t : ℝ))
        ≤ ∑ _t ∈ Finset.Icc (N₁ + 1) N₂, δ_top :=
          Finset.sum_le_sum fun t ht => htop_each H (le_trans (le_trans (le_max_left H_top H_pot) (le_max_right _ _)) hH) t ht
      _ = δ_top * ((N₂ - N₁ : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, show N₂ + 1 - (N₁ + 1) = N₂ - N₁ by omega, nsmul_eq_mul]; ring
      _ = ε / 2 := by dsimp [δ_top]; field_simp [hdiff_pos.ne']
  have htail_bd : ∑ s ∈ Finset.Ico N₁ N₂, (1 : ℝ) / (u s : ℝ) ≤ ε_tail := by
    have hNt_le : N_tail ≤ N₁ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN1)
    have d1 := hNt_lim N₁ hNt_le; have d2 := hNt_lim N₂ (by omega)
    rw [Real.dist_eq] at d1 d2
    have hsplit_r := (Finset.sum_range_add_sum_Ico (fun s => (1 : ℝ) / (u s : ℝ)) hN12.le).symm
    linarith only [hsplit_r, (abs_lt.mp d1).1, (abs_lt.mp d2).2]
  have hcurv_le : ∑ t ∈ Finset.Icc (N₁ + 1) N₂, spineFullRieszC2Pot (u (t - 1)) H / (3 * (u (t - 1) : ℝ) + 1) ≤ ε / 2 := by
    have hreidx : ∑ t ∈ Finset.Icc (N₁ + 1) N₂, (1 : ℝ) / (3 * (u (t - 1) : ℝ) + 1) =
        ∑ s ∈ Finset.Ico N₁ N₂, (1 : ℝ) / (3 * (u s : ℝ) + 1) :=
      Finset.sum_bij (fun t _ => t - 1) (fun t ht => by rw [Finset.mem_Icc] at ht; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun t₁ h1 t₂ h2 h => by rw [Finset.mem_Icc] at h1 h2; omega)
        (fun s hs => by rw [Finset.mem_Ico] at hs; exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ => rfl)
    have h1 : ∑ t ∈ Finset.Icc (N₁ + 1) N₂, spineFullRieszC2Pot (u (t - 1)) H / (3 * (u (t - 1) : ℝ) + 1) ≤
        C_bd * ∑ s ∈ Finset.Ico N₁ N₂, (1 : ℝ) / (3 * (u s : ℝ) + 1) := by
      calc ∑ t ∈ Finset.Icc (N₁ + 1) N₂, spineFullRieszC2Pot (u (t - 1)) H / (3 * (u (t - 1) : ℝ) + 1)
          ≤ ∑ t ∈ Finset.Icc (N₁ + 1) N₂, C_bd * ((1 : ℝ) / (3 * (u (t - 1) : ℝ) + 1)) := Finset.sum_le_sum fun t ht => by
            have ht_m := Finset.mem_Icc.mp ht; rw [mul_one_div]
            exact div_le_div_of_nonneg_right (hpot_each H (le_trans (le_trans (le_max_right H_top H_pot) (le_max_right _ _)) hH)
              (t - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)) (by positivity)
        _ = C_bd * ∑ s ∈ Finset.Ico N₁ N₂, (1 : ℝ) / (3 * (u s : ℝ) + 1) := by rw [← Finset.mul_sum, hreidx]
    have h2 : ∑ s ∈ Finset.Ico N₁ N₂, (1 : ℝ) / (3 * (u s : ℝ) + 1) ≤ (1 / 3 : ℝ) * ∑ s ∈ Finset.Ico N₁ N₂, (1 : ℝ) / (u s : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
      have hus : (0 : ℝ) < (u s : ℝ) := by exact_mod_cast (hu.1 s).1
      calc (1 : ℝ) / (3 * (u s : ℝ) + 1) ≤ (1 : ℝ) / (3 * (u s : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        _ = (1 / 3 : ℝ) * ((1 : ℝ) / (u s : ℝ)) := by ring
    calc ∑ t ∈ Finset.Icc (N₁ + 1) N₂, spineFullRieszC2Pot (u (t - 1)) H / (3 * (u (t - 1) : ℝ) + 1)
        ≤ C_bd * ((1 / 3 : ℝ) * ε_tail) := h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left htail_bd (by positivity))) hCbd_pos.le)
      _ = ε / 2 := by dsimp [ε_tail]; field_simp [hCbd_pos.ne']
  linarith only [hbal, hside_nn, hbot_nn, htop_le, hcurv_le]

/-- **Principal Declaration `#440` (`Track 62A`: `(C, 2)` Riesz-Cesàro Top-Edge Vanishing,
Unconditional Upper Cauchy, Positive-Potential Supercritical Trigger, & Two-Sided Cauchy):** -/
theorem riesz_c2_parallelogram_balance_and_positive_potential_supercritical_trigger :
    (∀ {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u) {t : ℕ}, 1 ≤ t → ∀ {ε : ℝ}, 0 < ε →
      ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
        (1 / (H : ℝ)) * ∑ D ∈ Finset.Icc 1 H, towerEigVec (D + 1) (u t) / ((D : ℝ) * (u t : ℝ)) ≤ ε) ∧
    (∀ {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u) {ε : ℝ}, 0 < ε →
      ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
        ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
          spineRieszC2Pot (u N₂) H - spineRieszC2Pot (u N₁) H ≤ ε) ∧
    (∀ {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u) {c₀ : ℝ}, 0 < c₀ →
      ∀ {N₀ : ℕ}, 1 ≤ N₀ →
      (∀ N₁ N₂ H₀ : ℕ, N₀ ≤ N₁ → N₁ < N₂ →
        ∃ H : ℕ, H₀ ≤ H ∧ ∀ s ∈ Finset.Icc N₁ N₂, c₀ ≤ spineFullRieszC2Pot (u s) H) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
    (∀ {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
        ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
          |spineRieszC2Pot (u N₂) H - spineRieszC2Pot (u N₁) H| ≤ ε) :=
  ⟨fun {_} hu {_} ht {_} hε => abelian_top_edge_riesz_c2_vanishing hu ht hε,
   fun {_} hu {_} hε => unconditional_riesz_c2_spine_upper_cauchy hu hε,
   fun {_} hu {_} hc0 {_} hN0 hfloor => positive_riesz_c2_spine_potential_forces_harmonic_convergence hu hc0 hN0 hfloor,
   fun {_} hu {_} hC hser {_} hε => supercritical_riesz_c2_two_sided_cauchy hu hC hser hε⟩

end CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore

-- APAF Bioinformatics | RieszC2ParallelogramBalanceAndSpinePotentialLimitCore.lean | Approved | 2026-12-16
