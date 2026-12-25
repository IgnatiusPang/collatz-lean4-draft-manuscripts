/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KrasikovPlancherelEnergyBase

/-!
# Two-Map `σ → ν` Recovery, `TV → 1`, & Unconditional `p = 3, α = 1` Divergences (`#652` Base 3b)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems:

1. `profiniteSigmaToNu_exact_eigenmeasure`: recovers the `klMatrixCoeff` eigenmeasure `ν`
   from an exact two-map projective eigenmeasure `σ`.
2. `p3_twoMap_eigenmeasure_tv_tendsto_one_of_lt_one`: transfers `#650`'s `TV → 1` directly
   onto `σ` at `p = 3, α = 1, 0 < μ < 1`.
3. `p3_twoMap_haarKL_tendsto_atTop_of_lt_one`, `p3_twoMap_haarLq_tendsto_atTop_of_lt_one`,
   `p3_twoMap_sum_primShellEnergy_tendsto_atTop_of_lt_one`, and
   `p3_twoMap_bounded_criteria_eq_one`.
-/

namespace CollatzAnalytic.KrasikovTwoMapDivergenceBase

noncomputable section

open scoped BigOperators Classical
open Complex Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase
open CollatzAnalytic.KrasikovHaarMutualSingularityCore
open CollatzAnalytic.KrasikovMultiplicativeConvolutionBase
open CollatzAnalytic.KrasikovDirichletConductorShiftBase
open CollatzAnalytic.KrasikovPlancherelEnergyBase

/-! ## 1. Two-Map `σ → ν` Recovery, `TV → 1`, & Unconditional `p = 3, α = 1` Divergences -/

/-- Exact recovery of the `klMatrixCoeff` eigenmeasure `ν` from an exact two-map `σ`. -/
theorem profiniteSigmaToNu_exact_eigenmeasure {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u) :
    let ν := profiniteSigmaToNu p α σ
    IsProjectiveProbSystem p ν ∧
    (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k, profiniteNuToSigma p α ν k u = σ k u) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ∑ r ∈ coprimeModP p (k + 1), ν (k + 1) r * klMatrixCoeff p c (k + 1) α r u = μ * ν k u) := by
  intro ν
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)]
  have hrec : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k, profiniteNuToSigma p α ν k u = σ k u := by
    intro k hk u hu
    set D := Nat.totient (p ^ k)
    set q : ℝ := (2 : ℝ) ^ (-α)
    have hD : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hqD_lt1 : q ^ D < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by omega)
    have hq_r : ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) = q ^ j := fun j => by
      dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have htel : ∑ j ∈ Finset.range D, q ^ j *
          (σ k (div2PowP p k j u) - q * σ k (div2PowP p k (j + 1) u)) = (1 - q ^ D) * σ k u := by
      have hst : ∀ M : ℕ, ∑ j ∈ Finset.range M,
          (q ^ j * σ k (div2PowP p k j u) - q ^ (j + 1) * σ k (div2PowP p k (j + 1) u)) =
          q ^ 0 * σ k (div2PowP p k 0 u) - q ^ M * σ k (div2PowP p k M u) := fun M => by
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih]; ring
      have he := hst D
      rw [pow_zero, one_mul, div2PowP_zero hp hu, div2PowP_totient hp hp_odd hu] at he
      calc _ = ∑ j ∈ Finset.range D,
                (q ^ j * σ k (div2PowP p k j u) - q ^ (j + 1) * σ k (div2PowP p k (j + 1) u)) :=
              Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
        _ = (1 - q ^ D) * σ k u := by linarith
    unfold profiniteNuToSigma; dsimp only; simp_rw [hq_r]
    have hsum_rew : ∑ j ∈ Finset.range D, q ^ j * ν k (div2PowP p k j u) =
        (1 - q)⁻¹ * ∑ j ∈ Finset.range D,
          q ^ j * (σ k (div2PowP p k j u) - q * σ k (div2PowP p k (j + 1) u)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [ν, profiniteSigmaToNu]
      rw [← div2PowP_one, div2PowP_add, show 1 + j = j + 1 by omega]
      change q ^ j * ((σ k (div2PowP p k j u) - q * σ k (div2PowP p k (j + 1) u)) / (1 - q)) = _
      field_simp [h1q_pos.ne']
    rw [hsum_rew, htel]
    change (1 - q) * (1 - q ^ D)⁻¹ * ((1 - q)⁻¹ * ((1 - q ^ D) * σ k u)) = σ k u
    field_simp [h1q_pos.ne', (by linarith : 1 - q ^ D ≠ 0)]
  refine ⟨?_, hrec, ?_⟩
  · refine ⟨fun k hk u hu => ?_, fun k hk => ?_, fun k hk u hu => ?_⟩
    · have hs := heq k hk u hu
      have hc_nn : 0 ≤ ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) hμ.le)
          (hproj.nonneg (k + 1) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega)))
      exact div_nonneg (by linarith) h1q_pos.le
    · dsimp only [ν, profiniteSigmaToNu]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
          show ∑ u ∈ coprimeModP p k, σ k (div2ModP p k u) = ∑ u ∈ coprimeModP p k, σ k u by
            simpa [div2PowP_one] using sum_div2PowP_eq (j := 1) (f := σ k) hp hp_odd hk,
          hproj.sum_one k hk]
      field_simp [h1q_pos.ne']
    · dsimp only [ν, profiniteSigmaToNu]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hproj.proj k hk u hu]
      have hbij : ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u),
            σ (k + 1) (div2ModP p (k + 1) r) =
          ∑ s ∈ (coprimeModP p (k + 1)).filter (fun s => s % p ^ k = div2ModP p k u),
            σ (k + 1) s :=
        Finset.sum_nbij (div2ModP p (k + 1))
          (fun r hr => by
            rw [Finset.mem_filter] at hr ⊢
            refine ⟨by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd (by omega) hr.1, ?_⟩
            rw [← div2PowP_one, div2PowP_mod_pow hp hp_odd (by omega : k ≤ k + 1), hr.2, div2PowP_one])
          (fun _ hr₁ _ hr₂ h => by
            have h1 := congrArg (mul2PowP p (k + 1) 1) h
            rw [← div2PowP_one, ← div2PowP_one,
                mul2PowP_div2PowP hp hp_odd (Finset.mem_filter.mp hr₁).1,
                mul2PowP_div2PowP hp hp_odd (Finset.mem_filter.mp hr₂).1] at h1
            exact h1)
          (fun s hs => by
            have hs' := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
            refine ⟨mul2PowP p (k + 1) 1 s,
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mul2PowP_mem hp hp_odd (by omega) hs'.1, ?_⟩),
              by rw [← div2PowP_one]; exact div2PowP_mul2PowP (j := 1) hp hp_odd hs'.1⟩
            have hmod : mul2PowP p (k + 1) 1 s % p ^ k = mul2PowP p k 1 (s % p ^ k) := by
              unfold mul2PowP; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : k ≤ k + 1))]
              exact (Nat.ModEq.refl (2 ^ 1)).mul (Nat.mod_modEq s (p ^ k)).symm
            rw [hmod, hs'.2, ← div2PowP_one]; exact mul2PowP_div2PowP (j := 1) hp hp_odd hu)
          (fun _ _ => rfl)
      rw [hbij, hproj.proj k hk _ (by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu)]
  · intro k hk u hu
    have h1 := profiniteNuToSigma_sub_div2 (ν := ν) hp hp_odd hα hk hu
    have h2 := profiniteNuToSigma_oddChild_eq (c := c) (α := α) (ν := ν) hp hp_odd hc hk hu
    rw [hrec k hk u hu, hrec k hk _ (by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu)] at h1
    rw [hrec (k + 1) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega))] at h2
    have he := heq k hk u hu
    have hring : ((p : ℝ) / 2) ^ α * σ (k + 1) (oddChildModP p c (k + 1) u) =
        μ * (σ k u - (2 : ℝ) ^ (-α) * σ k (div2ModP p k u)) := by
      have : ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) =
          ((p : ℝ) / 2) ^ α * σ (k + 1) (oddChildModP p c (k + 1) u) / μ := by ring
      field_simp [hμ.ne'] at he ⊢; linarith
    nlinarith

/-- **Mutual Singularity Directly on `σ` at `p = 3, α = 1, 0 < μ < 1` (`0` Axioms).** -/
theorem p3_twoMap_eigenmeasure_tv_tendsto_one_of_lt_one {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hproj : IsProjectiveProbSystem 3 σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
      ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ (k + 1) (oddChildModP 3 c (k + 1) u) +
        (2 : ℝ) ^ (-(1 : ℝ)) * σ k (div2ModP 3 k u) = σ k u) :
    Tendsto (fun M : ℕ => finsetTV 3 (1 + M) (σ (1 + M))) atTop (𝓝 1) := by
  set ν := profiniteSigmaToNu 3 1 σ
  obtain ⟨hproj_ν, hrec_σ, hstep_ν⟩ :=
    profiniteSigmaToNu_exact_eigenmeasure (by decide) (by decide) hc one_pos hμ0 hproj heq
  have hν_tv : Tendsto (fun M : ℕ => finsetTV 3 (1 + M) (ν (1 + M))) atTop (𝓝 1) :=
    p3_exact_eigenmeasure_tv_tendsto_one_of_lt_one hc hμ0 hμ1 hproj_ν hstep_ν
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hpow0 : Tendsto (fun J : ℕ => (2 : ℝ) * ((1 : ℝ) / 2) ^ J) atTop (𝓝 0) := by
    have ht : Tendsto (fun J : ℕ => ((1 : ℝ) / 2) ^ J) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [mul_zero] using ht.const_mul (2 : ℝ)
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
  have hJ_lt : (2 : ℝ) * (1 / 2 : ℝ) ^ J < ε / 4 := hJ J le_rfl
  set δ : ℝ := ε / (4 * ((J : ℝ) + 2))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hν_tv.eventually (lt_mem_nhds (by linarith : 1 - δ < 1)))
  refine ⟨M₀, fun M hM => ?_⟩
  set k := 1 + M
  have hk : 1 ≤ k := by omega
  set S := coprimeModP 3 k
  set D_nat := Nat.totient (3 ^ k)
  set D : ℝ := (S.card : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (coprimeModP_nonempty (by decide : Nat.Prime 3) hk).card_pos
  have hD_eq : D_nat = S.card := (card_coprimeModP_eq_totient (by decide : Nat.Prime 3) hk).symm
  set A := S.filter (fun u => ν k u < 1 / D)
  set Ac := S.filter (fun u => 1 / D ≤ ν k u)
  set F := S.filter (fun r => ∀ j ∈ Finset.range J, div2PowP 3 k j r ∈ A)
  have htv_ν_gt : 1 - δ < finsetTV 3 k (ν k) := hM₀ M hM
  obtain ⟨_, _, _, _, htv_ν_eq, _, _, _⟩ :=
    tv_partition_identities (by decide : Nat.Prime 3) hk (hproj_ν.nonneg k hk) (hproj_ν.sum_one k hk)
  have hAc_haar_le : (Ac.card : ℝ) / D ≤ δ := by
    have hpAc_le : ∑ u ∈ Ac, ν k u ≤ 1 := by
      rw [← hproj_ν.sum_one k hk]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun u hu _ => hproj_ν.nonneg k hk u hu
    linarith [htv_ν_eq, htv_ν_gt, hpAc_le]
  have hA_ν_le : ∑ u ∈ A, ν k u ≤ δ := by
    have hsum_split := (Finset.sum_filter_add_sum_filter_not S (fun u => 1 / D ≤ ν k u) (ν k)).trans
      (hproj_ν.sum_one k hk)
    simp only [not_le] at hsum_split
    have huA_nn : 0 ≤ (Ac.card : ℝ) / D := by positivity
    linarith [htv_ν_eq, htv_ν_gt, hsum_split, huA_nn]
  have hFc_haar_le : ((S \ F).card : ℝ) / D ≤ (J : ℝ) * δ := by
    have hsub : S \ F ⊆ (Finset.range J).biUnion (fun j => S.filter (fun r => div2PowP 3 k j r ∈ Ac)) := by
      intro r hr
      simp only [Finset.mem_sdiff, F, Finset.mem_filter, not_and, not_forall, not_not] at hr
      rcases hr.2 hr.1 with ⟨j, hj, hnotA⟩
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hr.1,
        Finset.mem_filter.mpr ⟨div2PowP_mem (by decide) (by decide) hk hr.1, by
          simp only [A, Finset.mem_filter, not_and, not_lt] at hnotA
          exact hnotA (div2PowP_mem (by decide) (by decide) hk hr.1)⟩⟩⟩
    have hcard_j : ∀ j ∈ Finset.range J, (S.filter (fun r => div2PowP 3 k j r ∈ Ac)).card = Ac.card := fun j _ =>
      Finset.card_bij (fun r _ => div2PowP 3 k j r)
        (fun _ hr => (Finset.mem_filter.mp hr).2)
        (fun r₁ hr₁ r₂ hr₂ h => by
          have := congrArg (mul2PowP 3 k j) h
          rwa [mul2PowP_div2PowP (by decide) (by decide) (Finset.mem_filter.mp hr₁).1,
               mul2PowP_div2PowP (by decide) (by decide) (Finset.mem_filter.mp hr₂).1] at this)
        (fun u hu => ⟨mul2PowP 3 k j u,
          Finset.mem_filter.mpr ⟨mul2PowP_mem (by decide) (by decide) hk (Finset.mem_filter.mp hu).1, by
            rwa [div2PowP_mul2PowP (by decide) (by decide) (Finset.mem_filter.mp hu).1]⟩,
          div2PowP_mul2PowP (by decide) (by decide) (Finset.mem_filter.mp hu).1⟩)
    have hcu : (S \ F).card ≤ J * Ac.card :=
      (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
        (by rw [Finset.sum_congr rfl hcard_j, Finset.sum_const, Finset.card_range, smul_eq_mul]))
    calc ((S \ F).card : ℝ) / D ≤ ((J * Ac.card : ℕ) : ℝ) / D :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcu) hD_pos.le
      _ = (J : ℝ) * ((Ac.card : ℝ) / D) := by push_cast; ring
      _ ≤ (J : ℝ) * δ := mul_le_mul_of_nonneg_left hAc_haar_le (Nat.cast_nonneg J)
  have hF_σ_le : ∑ r ∈ F, σ k r ≤ 2 * δ + (2 : ℝ) * (1 / 2 : ℝ) ^ J := by
    have hD_ge2 : 2 ≤ D_nat := by
      have := Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < k)
      have h1 : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
      dsimp [D_nat]; omega
    have hq_r : ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * (1 : ℝ)) = (1 / 2 : ℝ) ^ j := fun j => by
      rw [mul_one, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    have hden_ge_half : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ D_nat := by
      have : (1 / 2 : ℝ) ^ D_nat ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hpref_le : (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) ^ D_nat)⁻¹ ≤ 1 := by
      have hpos : 0 < 1 - (1 / 2 : ℝ) ^ D_nat := by linarith
      calc (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) ^ D_nat)⁻¹
          ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ)⁻¹ := by
              rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
              exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hden_ge_half) (by norm_num)
        _ = 1 := by norm_num
    have hF_eq : ∑ r ∈ F, σ k r =
        (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) ^ D_nat)⁻¹ *
          ∑ j ∈ Finset.range D_nat, (1 / 2 : ℝ) ^ j * ∑ r ∈ F, ν k (div2PowP 3 k j r) := by
      rw [Finset.sum_congr rfl fun r hr => (hrec_σ k hk r (Finset.mem_filter.mp hr).1).symm]
      unfold profiniteNuToSigma; dsimp only; simp_rw [hq_r]
      rw [← Finset.mul_sum, Real.rpow_neg_one, show (1 : ℝ) - 2⁻¹ = 1 - 1 / 2 by norm_num, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hF_eq]
    have hsum_le : ∑ j ∈ Finset.range D_nat, (1 / 2 : ℝ) ^ j * ∑ r ∈ F, ν k (div2PowP 3 k j r) ≤
        2 * δ + 2 * (1 / 2 : ℝ) ^ J := by
      have hterm : ∀ j ∈ Finset.range D_nat,
          (1 / 2 : ℝ) ^ j * ∑ r ∈ F, ν k (div2PowP 3 k j r) ≤
            (1 / 2 : ℝ) ^ j * (if j < J then δ else 1) := fun j _ =>
        mul_le_mul_of_nonneg_left (by
          by_cases hj : j < J
          · rw [if_pos hj]
            have hinj : Set.InjOn (div2PowP 3 k j) F := fun r₁ hr₁ r₂ hr₂ h => by
              have := congrArg (mul2PowP 3 k j) h
              rwa [mul2PowP_div2PowP (by decide) (by decide) (Finset.mem_filter.mp hr₁).1,
                   mul2PowP_div2PowP (by decide) (by decide) (Finset.mem_filter.mp hr₂).1] at this
            rw [← Finset.sum_image hinj]
            refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u hu _ =>
              hproj_ν.nonneg k hk u (Finset.mem_filter.mp hu).1)).trans hA_ν_le
            intro u hu; rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
            exact (Finset.mem_filter.mp hr).2 j (Finset.mem_range.mpr hj)
          · rw [if_neg hj, ← hproj_ν.sum_one k hk]
            have hinj : Set.InjOn (div2PowP 3 k j) F := fun r₁ hr₁ r₂ hr₂ h => by
              have := congrArg (mul2PowP 3 k j) h
              rwa [mul2PowP_div2PowP (by decide) (by decide) (Finset.mem_filter.mp hr₁).1,
                   mul2PowP_div2PowP (by decide) (by decide) (Finset.mem_filter.mp hr₂).1] at this
            rw [← Finset.sum_image hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u hu _ => hproj_ν.nonneg k hk u hu)
            intro u hu; rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
            exact div2PowP_mem (by decide) (by decide) hk (Finset.mem_filter.mp hr).1) (by positivity)
      have hsplit_j := Finset.sum_filter_add_sum_filter_not (Finset.range D_nat) (fun j => j < J)
        (fun j => (1 / 2 : ℝ) ^ j * (if j < J then δ else 1))
      have hlo : ∑ j ∈ (Finset.range D_nat).filter (fun j => j < J), (1 / 2 : ℝ) ^ j * (if j < J then δ else 1) ≤
          2 * δ := by
        calc _ = δ * ∑ j ∈ (Finset.range D_nat).filter (fun j => j < J), (1 / 2 : ℝ) ^ j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj => by
                  rw [if_pos (Finset.mem_filter.mp hj).2]; ring
          _ ≤ δ * ∑ j ∈ Finset.range D_nat, (1 / 2 : ℝ) ^ j :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => by positivity) hδ_pos.le
          _ ≤ δ * 2 := mul_le_mul_of_nonneg_left (by
                rw [geom_range_sum_inv (by norm_num) D_nat]; norm_num
                have : 0 ≤ (1 / 2 : ℝ) ^ D_nat := by positivity
                linarith) hδ_pos.le
          _ = 2 * δ := by ring
      have hhi : ∑ j ∈ (Finset.range D_nat).filter (fun j => ¬ j < J), (1 / 2 : ℝ) ^ j * (if j < J then δ else 1) ≤
          2 * (1 / 2 : ℝ) ^ J := by
        have hsub_hi : (Finset.range D_nat).filter (fun j => ¬ j < J) ⊆
            (Finset.range D_nat).image (fun i => J + i) := by
          intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjr, hge⟩
          exact Finset.mem_image.mpr ⟨j - J, Finset.mem_range.mpr (by have := Finset.mem_range.mp hjr; omega), by omega⟩
        calc _ = ∑ j ∈ (Finset.range D_nat).filter (fun j => ¬ j < J), (1 / 2 : ℝ) ^ j :=
                Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.mem_filter.mp hj).2, mul_one]
          _ ≤ ∑ j ∈ (Finset.range D_nat).image (fun i => J + i), (1 / 2 : ℝ) ^ j :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun _ _ _ => by positivity
          _ = (1 / 2 : ℝ) ^ J * ∑ i ∈ Finset.range D_nat, (1 / 2 : ℝ) ^ i := by
                rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => pow_add _ _ _
          _ ≤ (1 / 2 : ℝ) ^ J * 2 := mul_le_mul_of_nonneg_left (by
                rw [geom_range_sum_inv (by norm_num) D_nat]; norm_num
                have : 0 ≤ (1 / 2 : ℝ) ^ D_nat := by positivity
                linarith) (by positivity)
          _ = 2 * (1 / 2 : ℝ) ^ J := by ring
      linarith [Finset.sum_le_sum hterm, hsplit_j, hlo, hhi]
    calc (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) ^ D_nat)⁻¹ *
            ∑ j ∈ Finset.range D_nat, (1 / 2 : ℝ) ^ j * ∑ r ∈ F, ν k (div2PowP 3 k j r)
        ≤ (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) ^ D_nat)⁻¹ * (2 * δ + 2 * (1 / 2 : ℝ) ^ J) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ 1 * (2 * δ + 2 * (1 / 2 : ℝ) ^ J) := mul_le_mul_of_nonneg_right hpref_le (by positivity)
      _ = 2 * δ + 2 * (1 / 2 : ℝ) ^ J := one_mul _
  have htv_lo : 1 - (J + 2 : ℝ) * δ - 2 * (1 / 2 : ℝ) ^ J ≤ finsetTV 3 k (σ k) := by
    have htv2 := haar_sub_measure_le_finsetTV (by decide : Nat.Prime 3) hk
      (E := F) (Finset.filter_subset _ S) (hproj.sum_one k hk)
    have hF_haar : (F.card : ℝ) / D ≥ 1 - (J : ℝ) * δ := by
      have hcs : F.card + (S \ F).card = S.card := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S : F ⊆ S); linarith
      have hcr : (F.card : ℝ) / D + ((S \ F).card : ℝ) / D = 1 := by
        rw [← add_div, show (F.card : ℝ) + ((S \ F).card : ℝ) = D by dsimp [D]; exact_mod_cast hcs,
            div_self hD_pos.ne']
      linarith [hFc_haar_le]
    linarith [htv2, hF_haar, hF_σ_le]
  have htv_hi : finsetTV 3 k (σ k) ≤ 1 :=
    (tv_partition_identities (by decide : Nat.Prime 3) hk (hproj.nonneg k hk) (hproj.sum_one k hk)).2.2.2.2.2.1.le
  have hJδ : ((J : ℝ) + 2) * δ = ε / 4 := by dsimp [δ]; field_simp [show (J : ℝ) + 2 ≠ 0 by positivity]
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith

/-- **Unconditional `haarKL → +∞` at `p = 3, α = 1, 0 < μ < 1` (`0` Axioms).** -/
theorem p3_twoMap_haarKL_tendsto_atTop_of_lt_one {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hproj : IsProjectiveProbSystem 3 σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
      ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ (k + 1) (oddChildModP 3 c (k + 1) u) +
        (2 : ℝ) ^ (-(1 : ℝ)) * σ k (div2ModP 3 k u) = σ k u) :
    Tendsto (fun M : ℕ => haarKL 3 (1 + M) (σ (1 + M))) atTop atTop := by
  have htv := p3_twoMap_eigenmeasure_tv_tendsto_one_of_lt_one hc hμ0 hμ1 hproj heq
  refine Filter.tendsto_atTop_atTop.mpr fun C => ?_
  set t : ℝ := max (1 / 2) (1 - Real.exp (-(2 * (max C 0 + 2))))
  have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith [Real.exp_pos (-(2 * (max C 0 + 2)))])
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (htv.eventually (lt_mem_nhds ht_lt1))
  refine ⟨M₀, fun M hM => ?_⟩
  have htv_gt := hM₀ M hM
  have htv_half : 1 / 2 ≤ finsetTV 3 (1 + M) (σ (1 + M)) := (le_max_left _ _).trans htv_gt.le
  have htv_lt1 := (tv_partition_identities (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + M)
    (hproj.nonneg (1 + M) (by omega)) (hproj.sum_one (1 + M) (by omega))).2.2.2.2.2.1
  have h1m_lt : 1 - finsetTV 3 (1 + M) (σ (1 + M)) < Real.exp (-(2 * (max C 0 + 2))) := by
    have := (le_max_right _ _).trans_lt htv_gt; linarith
  have hkl_lb := haarKL_ge_tv_log_bound (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + M)
    (hproj.nonneg (1 + M) (by omega)) (hproj.sum_one (1 + M) (by omega)) htv_half
  have hrat_ge : Real.exp (2 * (max C 0 + 2)) / 2 ≤
      finsetTV 3 (1 + M) (σ (1 + M)) / (1 - finsetTV 3 (1 + M) (σ (1 + M))) := by
    have h1m_le : 1 - finsetTV 3 (1 + M) (σ (1 + M)) ≤ (Real.exp (2 * (max C 0 + 2)))⁻¹ := by
      rw [← Real.exp_neg]; exact h1m_lt.le
    have hinv_ge : Real.exp (2 * (max C 0 + 2)) ≤ (1 - finsetTV 3 (1 + M) (σ (1 + M)))⁻¹ :=
      (le_inv_comm₀ (sub_pos.mpr htv_lt1) (Real.exp_pos _)).mp h1m_le
    calc Real.exp (2 * (max C 0 + 2)) / 2 = (1 / 2 : ℝ) * Real.exp (2 * (max C 0 + 2)) := by ring
      _ ≤ finsetTV 3 (1 + M) (σ (1 + M)) * (1 - finsetTV 3 (1 + M) (σ (1 + M)))⁻¹ :=
          mul_le_mul htv_half hinv_ge (Real.exp_pos _).le (by linarith)
      _ = _ := by rw [div_eq_mul_inv]
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hlog_ge : 2 * (max C 0 + 2) - 1 ≤
      Real.log (finsetTV 3 (1 + M) (σ (1 + M)) / (1 - finsetTV 3 (1 + M) (σ (1 + M)))) := by
    have hl := Real.log_le_log (by positivity) hrat_ge
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hl
    linarith
  have hC_le : C ≤ max C 0 := le_max_left _ _
  have hM_nn : 0 ≤ max C 0 := le_max_right _ _
  nlinarith

/-- **Unconditional `L^q(Haar) → +∞` (`∀ q > 1`) at `p = 3, α = 1, 0 < μ < 1` (`0` Axioms).** -/
theorem p3_twoMap_haarLq_tendsto_atTop_of_lt_one {c : ℤ} {μ q : ℝ} {σ : ℕ → ℕ → ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hq : 1 < q)
    (hproj : IsProjectiveProbSystem 3 σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
      ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ (k + 1) (oddChildModP 3 c (k + 1) u) +
        (2 : ℝ) ^ (-(1 : ℝ)) * σ k (div2ModP 3 k u) = σ k u) :
    Tendsto (fun M : ℕ =>
      ((coprimeModP 3 (1 + M)).card : ℝ) ^ (q - 1) *
        ∑ u ∈ coprimeModP 3 (1 + M), (σ (1 + M) u) ^ q) atTop atTop := by
  have htv := p3_twoMap_eigenmeasure_tv_tendsto_one_of_lt_one hc hμ0 hμ1 hproj heq
  refine Filter.tendsto_atTop_atTop.mpr fun C => ?_
  set B : ℝ := max C 1 * (2 : ℝ) ^ q
  have hB_pos : 0 < B := by positivity
  set t : ℝ := max (1 / 2) (1 - B ^ (-(1 / (q - 1))))
  have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith [Real.rpow_pos_of_pos hB_pos (-(1 / (q - 1)))])
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (htv.eventually (lt_mem_nhds ht_lt1))
  refine ⟨M₀, fun M hM => ?_⟩
  have htv_gt := hM₀ M hM
  have htv_half : 1 / 2 ≤ finsetTV 3 (1 + M) (σ (1 + M)) := (le_max_left _ _).trans htv_gt.le
  have htv_lt1 := (tv_partition_identities (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + M)
    (hproj.nonneg (1 + M) (by omega)) (hproj.sum_one (1 + M) (by omega))).2.2.2.2.2.1
  have h1m_le : 1 - finsetTV 3 (1 + M) (σ (1 + M)) ≤ B ^ (-(1 / (q - 1))) := by
    have := (le_max_right _ _).trans htv_gt.le; linarith
  have hden_le : (1 - finsetTV 3 (1 + M) (σ (1 + M))) ^ (q - 1) ≤ B⁻¹ := by
    calc (1 - finsetTV 3 (1 + M) (σ (1 + M))) ^ (q - 1)
        ≤ (B ^ (-(1 / (q - 1)))) ^ (q - 1) :=
            Real.rpow_le_rpow (sub_pos.mpr htv_lt1).le h1m_le (by linarith)
      _ = B ^ (-(1 : ℝ)) := by rw [← Real.rpow_mul hB_pos.le]; congr 1; field_simp [show q - 1 ≠ 0 by linarith]
      _ = B⁻¹ := Real.rpow_neg_one B
  have hnum_ge : (1 / 2 : ℝ) ^ q ≤ (finsetTV 3 (1 + M) (σ (1 + M))) ^ q :=
    Real.rpow_le_rpow (by norm_num) htv_half (by linarith)
  have hlb := haarLq_ge_tv_power_bound (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + M) hq
    (hproj.nonneg (1 + M) (by omega)) (hproj.sum_one (1 + M) (by omega))
  have hC_le : C ≤ (finsetTV 3 (1 + M) (σ (1 + M))) ^ q / (1 - finsetTV 3 (1 + M) (σ (1 + M))) ^ (q - 1) := by
    calc C ≤ max C 1 := le_max_left _ _
      _ = (1 / 2 : ℝ) ^ q / B⁻¹ := by
            dsimp [B]; rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
            field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) q).ne']
      _ ≤ (finsetTV 3 (1 + M) (σ (1 + M))) ^ q / (1 - finsetTV 3 (1 + M) (σ (1 + M))) ^ (q - 1) :=
          div_le_div₀ (by positivity) hnum_ge (Real.rpow_pos_of_pos (sub_pos.mpr htv_lt1) _) hden_le
  exact hC_le.trans hlb

/-- **Unconditional `∑ E_prim → +∞` at `p = 3, α = 1, 0 < μ < 1` (`0` Axioms).** -/
theorem p3_twoMap_sum_primShellEnergy_tendsto_atTop_of_lt_one {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hproj : IsProjectiveProbSystem 3 σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
      ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ (k + 1) (oddChildModP 3 c (k + 1) u) +
        (2 : ℝ) ^ (-(1 : ℝ)) * σ k (div2ModP 3 k u) = σ k u) :
    Tendsto (fun M : ℕ => ∑ m ∈ Finset.Icc 1 (1 + M), primShellEnergy 3 m σ) atTop atTop := by
  have hord2 : orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) := by
    have h6 : orderOf (2 : ZMod (3 ^ 2)) = 6 := by
      rw [orderOf_eq_iff (by decide : 0 < 6)]
      exact ⟨by decide, fun m hm6 hm0 => by interval_cases m <;> decide⟩
    omega
  have hl2 := p3_twoMap_haarLq_tendsto_atTop_of_lt_one hc hμ0 hμ1 (by norm_num : (1 : ℝ) < 2) hproj heq
  refine Filter.tendsto_atTop_atTop.mpr fun C => ?_
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hl2 (C + 1))
  refine ⟨M₀, fun M hM => ?_⟩
  have hp1 := (plancherel_primShell_decomposition (by decide : Nat.Prime 3) (by decide) hord2 hproj (by omega : 1 ≤ 1 + M)).1
  have hcard : ((coprimeModP 3 (1 + M)).card : ℝ) = (Nat.totient (3 ^ (1 + M)) : ℝ) := by
    exact_mod_cast card_coprimeModP_eq_totient (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + M)
  have hge := hM₀ M hM
  rw [hcard, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hge
  simp_rw [Real.rpow_two] at hge
  linarith [hp1, hge]

/-- **Exact `μ = 1` Boundedness Criteria at `p = 3, α = 1` (`0` Axioms).** -/
theorem p3_twoMap_bounded_criteria_eq_one {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hμ0 : 0 < μ) (hμ_le : μ ≤ 1)
    (hproj : IsProjectiveProbSystem 3 σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
      ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ (k + 1) (oddChildModP 3 c (k + 1) u) +
        (2 : ℝ) ^ (-(1 : ℝ)) * σ k (div2ModP 3 k u) = σ k u) :
    ((∃ C : ℝ, ∀ M : ℕ, haarKL 3 (1 + M) (σ (1 + M)) ≤ C) → μ = 1) ∧
    ((∃ C : ℝ, ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 (1 + M), primShellEnergy 3 m σ ≤ C) → μ = 1) ∧
    ((∃ q : ℝ, 1 < q ∧ ∃ C : ℝ, ∀ M : ℕ,
      ((coprimeModP 3 (1 + M)).card : ℝ) ^ (q - 1) *
        ∑ u ∈ coprimeModP 3 (1 + M), (σ (1 + M) u) ^ q ≤ C) → μ = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨C, hC⟩; by_contra hne
    have ht := p3_twoMap_haarKL_tendsto_atTop_of_lt_one hc hμ0 (lt_of_le_of_ne hμ_le hne) hproj heq
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht (C + 1))
    linarith [hM M le_rfl, hC M]
  · rintro ⟨C, hC⟩; by_contra hne
    have ht := p3_twoMap_sum_primShellEnergy_tendsto_atTop_of_lt_one hc hμ0 (lt_of_le_of_ne hμ_le hne) hproj heq
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht (C + 1))
    linarith [hM M le_rfl, hC M]
  · rintro ⟨q, hq, C, hC⟩; by_contra hne
    have ht := p3_twoMap_haarLq_tendsto_atTop_of_lt_one hc hμ0 (lt_of_le_of_ne hμ_le hne) hq hproj heq
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht (C + 1))
    linarith [hM M le_rfl, hC M]

end

end CollatzAnalytic.KrasikovTwoMapDivergenceBase

/- APAF Bioinformatics | KrasikovTwoMapDivergenceBase.lean | Approved | 2026-12-24 -/
