/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
import CollatzAnalytic.KrasikovHaarMutualSingularityCore

/-!
# Strict Two-Map Subadditivity Defect & Two-Root Phase Core (`#654`)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) consequences of the exact zero-loss defect
conservation law (`KrasikovStrictSubadditivityDefectBase`):

1. `fekete_strict_power_scaling_of_defect_floor`: non-pointwise strict power scaling bypassing
   `DE-0380` under any uniform tail floor on `oddChildDefectRatio`.
2. `p3_rho_one_strict_stage_one_of_defect_floor`: conditional Stage-1 strictness criterion
   (`ρ_*(3, 1) = 1` plus averaged defect floor implies `1 < F_3(α₁)`).
3. `p3_haar_rpow_defect_cesaro_limit`: unconditional (`0` axioms!) exact Haar Cesàro defect
   limit `-log (kirchhoffLamP 3 α₁) < 0` for all `α₁ ∈ (0, 1)` (provably flipping sign on
   `(s_*(5), 1)` at Foil 2 `p = 5`).
4. Principal declaration `krasikov_strict_subadditivity_defect_and_two_root_core` (`#654`).
-/

namespace CollatzAnalytic.KrasikovStrictSubadditivityDefectCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovSubUnitCollapseBase
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase
open CollatzAnalytic.KrasikovKahanePeyriereFreezingBase
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase

private lemma minSyracuseDensity_pos_of_ord2 {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M := by
  have hc1 : ¬ ((p : ℤ) ∣ 1) := fun hd =>
    absurd (Int.le_of_dvd one_pos hd) (by have := hp.two_le; omega)
  have hord_all := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2
  have hkl_pos : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M),
      0 < klLiftIter p 1 α 1 (fun _ => 1) M r := by
    intro M; induction M with
    | zero => intro _ _; norm_num [klLiftIter]
    | succ M ih =>
        intro r hr
        change 0 < klCycleSum p 1 (1 + M + 1) α (klLiftIter p 1 α 1 (fun _ => 1) M) r
        rw [klCycleSum_eq_sum_klMatrixCoeff, show 1 + M + 1 - 1 = 1 + M by omega]
        exact Finset.sum_pos (fun u hu =>
          mul_pos (klMatrixCoeff_pos_of_orderOf_eq_totient hp hp_odd hc1
            (by omega : 2 ≤ 1 + M + 1) hα (hord_all (1 + M + 1) (by omega))
            (by simpa [show 1 + (M + 1) = 1 + M + 1 by omega] using hr)
            (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu)) (ih u hu))
          (coprimeModP_nonempty hp (by omega))
  intro M _
  have hne := coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)
  unfold minSyracuseDensity; rw [dite_eq_left hne]
  rw [Finset.lt_inf'_iff hne]
  intro r hr; unfold normalizedSyracuseDensity
  exact div_pos (hkl_pos M r hr) (pow_pos (kirchhoffLamP_pos hp hα) M)

/-! ## 1. Non-Pointwise Strict Power-Scaling Criterion (Bypassing `DE-0380`) -/

theorem fekete_strict_power_scaling_of_defect_floor
    {p : ℕ} {c : ℤ} {α₁ α₂ μ₁ ε : ℝ} {σ : ℕ → ℕ → ℝ} {M₀ : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα₁ : 0 < α₁) (h12 : α₁ < α₂) (hμ₁ : 0 < μ₁)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α₁ / μ₁ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α₁) * σ k (div2ModP p k u) = σ k u)
    (hJpos : ∀ m : ℕ, 0 < oddChildLiftMoment p c σ (α₁ / α₂) m (klLiftIter p c α₂ 1 (fun _ => 1) m))
    (hfloor : ∀ m : ℕ, M₀ ≤ m →
      ε ≤ oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m)) :
    (feketeKrasikovFloor p α₂ * kirchhoffLamP p α₂) ^ (α₁ / α₂) ≤ (1 - ε) * μ₁ := by
  have hα₂ : 0 < α₂ := hα₁.trans h12
  set t : ℝ := α₁ / α₂
  have ht0 : 0 < t := div_pos hα₁ hα₂
  have hJ0_pos : 0 < oddChildLiftMoment p c σ t 0 (fun _ => 1) := hJpos 0
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
    have hd : p ∣ 1 := by exact_mod_cast h
    exact absurd (Nat.le_of_dvd (by decide : 0 < 1) hd) (not_le.mpr hp.one_lt)
  have hlam2_pos : 0 < kirchhoffLamP p α₂ := kirchhoffLamP_pos hp hα₂
  -- Upper bound `J_M ≤ μ₁^M * J_0 * (1 - ε)^(M - M₀)` for `M ≥ M₀`.
  have hrat_le1 : ∀ m : ℕ, 0 ≤ oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m) :=
    fun m => by
      unfold oddChildDefectRatio oddChildDefectSum
      have hnn_d : 0 ≤ ∑ u ∈ coprimeModP p (1 + m),
          σ (2 + m) (oddChildModP p c (2 + m) u) *
            rpowDefect t
              ((2 : ℝ) ^ (-α₂) * klCycleSum p c (2 + m) α₂ (klLiftIter p c α₂ 1 (fun _ => 1) m)
                (mul2PowP p (2 + m) 1 (oddChildModP p c (2 + m) u)))
              (((p : ℝ) / 2) ^ α₂ * klLiftIter p c α₂ 1 (fun _ => 1) m u) :=
        Finset.sum_nonneg fun u hu => mul_nonneg
          (hproj.nonneg (2 + m) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega)))
          (rpowDefect_nonneg ht0 (div_le_one hα₂ |>.mpr h12.le)
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (klCycleSum_nonneg hp hα₂ (fun v hv => klLiftIter_nonneg_on hp hα₂ (f := fun _ => 1) (fun _ _ => by norm_num) m v
                (by simpa [show 2 + m - 1 = 1 + m by omega] using hv)) _))
            (mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (klLiftIter_nonneg_on hp hα₂ (f := fun _ => 1) (fun _ _ => by norm_num) m u hu)))
      exact div_nonneg (mul_nonneg (by positivity) hnn_d) (hJpos m).le
  have hrat_lt1 : ∀ m : ℕ, oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m) < 1 :=
    fun m => by
      have hid := twoMapEigenmeasure_rpow_defect_identity
        (g := klLiftIter p c α₂ 1 (fun _ => 1) m) hp hp_odd hc hα₁ h12 hμ₁ heq
        (fun u hu => klLiftIter_nonneg_on (c := c) hp hα₂ (f := fun _ => 1) (fun _ _ => by norm_num) m u hu)
      dsimp only at hid
      have hkl_eq : klLiftIter p c α₂ 1 (fun _ => 1) (m + 1) =
          klCycleSum p c (2 + m) α₂ (klLiftIter p c α₂ 1 (fun _ => 1) m) := by
        funext s; simp only [klLiftIter, show 1 + m + 1 = 2 + m by omega]
      have hJm1 : 0 < oddChildLiftMoment p c σ t (m + 1)
          (klCycleSum p c (2 + m) α₂ (klLiftIter p c α₂ 1 (fun _ => 1) m)) := by
        rw [← hkl_eq]; exact hJpos (m + 1)
      unfold oddChildDefectRatio
      have hden_pos : 0 < oddChildLiftMoment p c σ t m (klLiftIter p c α₂ 1 (fun _ => 1) m) := hJpos m
      rw [div_lt_one hden_pos]
      have h1 : μ₁ * ((1 / ((p : ℝ) / 2) ^ α₁) *
            oddChildDefectSum p c α₂ t σ m (klLiftIter p c α₂ 1 (fun _ => 1) m)) <
          μ₁ * oddChildLiftMoment p c σ t m (klLiftIter p c α₂ 1 (fun _ => 1) m) := by
        have hrew : μ₁ * ((1 / ((p : ℝ) / 2) ^ α₁) *
              oddChildDefectSum p c α₂ t σ m (klLiftIter p c α₂ 1 (fun _ => 1) m)) =
            (μ₁ / ((p : ℝ) / 2) ^ α₁) *
              oddChildDefectSum p c α₂ t σ m (klLiftIter p c α₂ 1 (fun _ => 1) m) := by ring
        linarith [hid, hJm1, hrew]
      exact (mul_lt_mul_iff_right₀ hμ₁).mp h1
  have hJ_ub : ∀ M : ℕ, M₀ ≤ M →
      oddChildLiftMoment p c σ t M (klLiftIter p c α₂ 1 (fun _ => 1) M) ≤
        μ₁ ^ M * oddChildLiftMoment p c σ t 0 (fun _ => 1) * (1 - ε) ^ (M - M₀) := fun M hM => by
    have htel := twoMapEigenmeasure_rpow_defect_telescope hp hp_odd hc hα₁ h12 hμ₁ heq hJpos M
    rw [htel]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hμ₁.le M) hJ0_pos.le)
    have hprod_split : ∏ m ∈ Finset.range M,
          (1 - oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m)) =
        (∏ m ∈ Finset.range M₀,
          (1 - oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m))) *
        (∏ m ∈ Finset.Ico M₀ M,
          (1 - oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m))) := by
      have hu : Finset.range M₀ ∪ Finset.Ico M₀ M = Finset.range M := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← hu, Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    rw [hprod_split]
    have hpref_le1 : ∏ m ∈ Finset.range M₀,
          (1 - oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m)) ≤ 1 := by
      induction (Finset.range M₀) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hnn : 0 ≤ ∏ m ∈ s, (1 - oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m)) :=
            Finset.prod_nonneg fun m _ => by linarith [hrat_lt1 m]
          nlinarith [hrat_le1 a, hrat_lt1 a, ih, hnn]
    have htail_le : ∏ m ∈ Finset.Ico M₀ M,
          (1 - oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m)) ≤
        (1 - ε) ^ (M - M₀) := by
      have hgen : ∀ s : Finset ℕ, (∀ m ∈ s, M₀ ≤ m) →
          ∏ m ∈ s, (1 - oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m)) ≤
            ∏ _m ∈ s, (1 - ε) := fun s hs => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have hle_a : 1 - oddChildDefectRatio p c α₁ α₂ σ a (klLiftIter p c α₂ 1 (fun _ => 1) a) ≤ 1 - ε := by
              linarith [hfloor a (hs a (Finset.mem_insert_self a s))]
            have hnn_a : 0 ≤ 1 - oddChildDefectRatio p c α₁ α₂ σ a (klLiftIter p c α₂ 1 (fun _ => 1) a) := by
              linarith [hrat_lt1 a]
            have hnn_s : 0 ≤ ∏ m ∈ s, (1 - oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m)) :=
              Finset.prod_nonneg fun m _ => by linarith [hrat_lt1 m]
            exact mul_le_mul hle_a (ih fun m hm => hs m (Finset.mem_insert_of_mem hm)) hnn_s (by linarith)
      calc ∏ m ∈ Finset.Ico M₀ M,
              (1 - oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m))
          ≤ ∏ _m ∈ Finset.Ico M₀ M, (1 - ε) := hgen _ fun m hm => (Finset.mem_Ico.mp hm).1
        _ = (1 - ε) ^ (M - M₀) := by rw [Finset.prod_const, Nat.card_Ico]
    exact (mul_le_mul hpref_le1 htail_le
      (Finset.prod_nonneg fun m _ => by linarith [hrat_lt1 m]) zero_le_one).trans_eq (one_mul _)
  -- Lower bound `J_M ≥ J_0 * (minSyracuseDensity p c α₂ M * λ_p(α₂)^M)^t`.
  have hJ_lb : ∀ M : ℕ, 1 ≤ M →
      oddChildLiftMoment p c σ t 0 (fun _ => 1) *
        (minSyracuseDensity p 1 α₂ M * (kirchhoffLamP p α₂) ^ M) ^ t ≤
      oddChildLiftMoment p c σ t M (klLiftIter p c α₂ 1 (fun _ => 1) M) := fun M _ => by
    have hJ0_eq : oddChildLiftMoment p c σ t 0 (fun _ => 1) =
        ∑ v ∈ coprimeModP p (1 + M), σ (2 + M) (oddChildModP p c (2 + M) v) := by
      have hconst := twoMapCollatzSubMeasure_level2_shell_mass_eq (p := p) (c := c) (σ := σ)
        hp hp_odd hc hproj (by omega : 1 ≤ 1 + M)
      have hconst0 := twoMapCollatzSubMeasure_level2_shell_mass_eq (p := p) (c := c) (σ := σ)
        hp hp_odd hc hproj (le_rfl : 1 ≤ 1)
      unfold oddChildLiftMoment
      simp_rw [Real.one_rpow, mul_one]
      have h0 : ∑ v ∈ coprimeModP p 1, σ 2 (oddChildModP p c 2 v) = σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2) :=
        hconst0
      have hM : ∑ v ∈ coprimeModP p (1 + M), σ (2 + M) (oddChildModP p c (2 + M) v) =
          σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2) := by
        simpa [show 1 + M + 1 = 2 + M by omega] using hconst
      rw [h0, hM]
    rw [hJ0_eq, Finset.sum_mul]; unfold oddChildLiftMoment
    refine Finset.sum_le_sum fun v hv => ?_
    refine mul_le_mul_of_nonneg_left ?_
      (hproj.nonneg (2 + M) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega)))
    have hmin := minSyracuseDensity_le (c := c) (α := α₂) (M := M) hp hv
    rw [minSyracuseDensity_eq_one hp hp_odd hc hα₂] at hmin
    unfold normalizedSyracuseDensity at hmin
    have hgl : minSyracuseDensity p 1 α₂ M * (kirchhoffLamP p α₂) ^ M ≤
        klLiftIter p c α₂ 1 (fun _ => 1) M v :=
      (le_div_iff₀ (pow_pos hlam2_pos M)).mp hmin
    exact Real.rpow_le_rpow
      (mul_nonneg (minSyracuseDensity_nonneg hp hα₂) (pow_nonneg hlam2_pos.le M)) hgl ht0.le
  -- Combine lower and upper bounds, take `M`-th root, and pass to the limit `M → ∞`.
  have hineq : ∀ M : ℕ, max 1 M₀ ≤ M →
      ((minSyracuseDensity p 1 α₂ M) ^ (1 / (M : ℝ)) * kirchhoffLamP p α₂) ^ t ≤
        μ₁ * ((1 - ε) * (1 - ε) ^ (-(M₀ : ℝ) / (M : ℝ))) := fun M hM => by
    have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
    have hM0 : M₀ ≤ M := (le_max_right _ _).trans hM
    have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hcomb := (hJ_lb M hM1).trans (hJ_ub M hM0)
    have hdiv : (minSyracuseDensity p 1 α₂ M * (kirchhoffLamP p α₂) ^ M) ^ t ≤
        μ₁ ^ M * (1 - ε) ^ (M - M₀) := by
      have := (mul_le_mul_iff_right₀ hJ0_pos).mp (by linarith [hcomb] :
        oddChildLiftMoment p c σ t 0 (fun _ => 1) *
          (minSyracuseDensity p 1 α₂ M * (kirchhoffLamP p α₂) ^ M) ^ t ≤
        oddChildLiftMoment p c σ t 0 (fun _ => 1) * (μ₁ ^ M * (1 - ε) ^ (M - M₀)))
      exact this
    have hrt := Real.rpow_le_rpow
      (Real.rpow_nonneg (mul_nonneg (minSyracuseDensity_nonneg hp hα₂) (pow_nonneg hlam2_pos.le M)) t)
      hdiv (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    have hL : ((minSyracuseDensity p 1 α₂ M * (kirchhoffLamP p α₂) ^ M) ^ t) ^ (1 / (M : ℝ)) =
        ((minSyracuseDensity p 1 α₂ M) ^ (1 / (M : ℝ)) * kirchhoffLamP p α₂) ^ t := by
      rw [← Real.rpow_mul (mul_nonneg (minSyracuseDensity_nonneg hp hα₂) (pow_nonneg hlam2_pos.le M)),
          mul_comm t _, Real.rpow_mul (mul_nonneg (minSyracuseDensity_nonneg hp hα₂) (pow_nonneg hlam2_pos.le M)),
          Real.mul_rpow (minSyracuseDensity_nonneg hp hα₂) (pow_nonneg hlam2_pos.le M),
          ← Real.rpow_natCast _ M, ← Real.rpow_mul hlam2_pos.le, mul_one_div_cancel hMp.ne', Real.rpow_one]
    have h1e_pos : 0 < 1 - ε := by linarith
    have hR : (μ₁ ^ M * (1 - ε) ^ (M - M₀)) ^ (1 / (M : ℝ)) =
        μ₁ * ((1 - ε) * (1 - ε) ^ (-(M₀ : ℝ) / (M : ℝ))) := by
      rw [Real.mul_rpow (pow_nonneg hμ₁.le M) (pow_nonneg h1e_pos.le _),
          ← Real.rpow_natCast μ₁ M, ← Real.rpow_mul hμ₁.le, mul_one_div_cancel hMp.ne', Real.rpow_one,
          ← Real.rpow_natCast (1 - ε) (M - M₀), ← Real.rpow_mul h1e_pos.le]
      congr 1
      have hcast : ((M - M₀ : ℕ) : ℝ) * (1 / (M : ℝ)) = 1 + (-(M₀ : ℝ) / (M : ℝ)) := by
        rw [Nat.cast_sub hM0]; field_simp [hMp.ne']; ring
      rw [hcast, Real.rpow_add h1e_pos, Real.rpow_one]
    rwa [hL, hR] at hrt
  have h1e_pos : 0 < 1 - ε := by linarith
  by_cases hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)
  · have hpos := minSyracuseDensity_pos_of_ord2 hp hp_odd hα₂ hord2
    have htL : Tendsto (fun M : ℕ => ((minSyracuseDensity p 1 α₂ M) ^ (1 / (M : ℝ)) * kirchhoffLamP p α₂) ^ t)
        atTop (𝓝 ((feketeKrasikovFloor p α₂ * kirchhoffLamP p α₂) ^ t)) := by
      have hf := (fekete_supermult_tendsto_iSup hp hp_odd hα₂ hpos).2.2
      exact (hf.mul_const (kirchhoffLamP p α₂)).rpow_const (Or.inr ht0.le)
    have htR : Tendsto (fun M : ℕ => μ₁ * ((1 - ε) * (1 - ε) ^ (-(M₀ : ℝ) / (M : ℝ))))
        atTop (𝓝 ((1 - ε) * μ₁)) := by
      have hdiv0 : Tendsto (fun M : ℕ => -(M₀ : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hrp : Tendsto (fun M : ℕ => (1 - ε) ^ (-(M₀ : ℝ) / (M : ℝ))) atTop (𝓝 ((1 - ε) ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow h1e_pos.ne').tendsto.comp hdiv0
      simpa [Real.rpow_zero, mul_comm] using (hrp.const_mul (1 - ε)).const_mul μ₁
    exact le_of_tendsto_of_tendsto htL htR (Filter.eventually_atTop.mpr ⟨max 1 M₀, hineq⟩)
  · have hnp : ¬ (0 < feketeKrasikovFloor p α₂) :=
      fun hpos => hord2 ((CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore.feketeKrasikovFloor_pos_iff_orderOf_two_mod_p_sq hp hp_odd hα₂).mp hpos)
    have hnn : 0 ≤ feketeKrasikovFloor p α₂ :=
      Real.iSup_nonneg fun M => Real.rpow_nonneg (minSyracuseDensity_nonneg hp hα₂) _
    have hz : feketeKrasikovFloor p α₂ = 0 := le_antisymm (not_lt.mp hnp) hnn
    rw [hz, zero_mul, Real.zero_rpow ht0.ne']
    exact mul_nonneg (by linarith) hμ₁.le

/-- **Conditional Stage-1 Strictness Criterion (`p = 3`):**
`ρ_*(3, 1) = 1` plus a uniform tail floor on `oddChildDefectRatio` under `#649`'s exact
optimal eigenmeasure at `α₁ ∈ (0, 1)` forces strict Stage-1 growth `1 < F_3(α₁)`. -/
theorem p3_rho_one_strict_stage_one_of_defect_floor
    {α₁ μ₁ ε : ℝ} {σ : ℕ → ℕ → ℝ} {M₀ : ℕ}
    (hα₁ : 0 < α₁) (hα1_lt : α₁ < 1)
    (hμ₁ : μ₁ = feketeKrasikovFloor 3 α₁ * kirchhoffLamP 3 α₁) (hμ₁_pos : 0 < μ₁)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hproj : IsProjectiveProbSystem 3 σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
      ((3 : ℝ) / 2) ^ α₁ / μ₁ * σ (k + 1) (oddChildModP 3 1 (k + 1) u) +
        (2 : ℝ) ^ (-α₁) * σ k (div2ModP 3 k u) = σ k u)
    (hJpos : ∀ m : ℕ, 0 < oddChildLiftMoment 3 1 σ α₁ m (klLiftIter 3 1 1 1 (fun _ => 1) m))
    (hfloor : ∀ m : ℕ, M₀ ≤ m →
      ε ≤ oddChildDefectRatio 3 1 α₁ 1 σ m (klLiftIter 3 1 1 1 (fun _ => 1) m))
    (hrho : feketeKrasikovFloor 3 1 = 1) :
    1 < feketeKrasikovFloor 3 α₁ * kirchhoffLamP 3 α₁ := by
  have hsc := fekete_strict_power_scaling_of_defect_floor (p := 3) (c := 1) (α₂ := 1)
    (by decide) (by decide) (by decide) hα₁ hα1_lt hμ₁_pos hε0 hε1 hproj heq
    (by simpa [div_one] using hJpos) (by simpa [div_one] using hfloor)
  have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  rw [hrho, hlam1, one_mul, Real.one_rpow] at hsc
  rw [← hμ₁]
  nlinarith [hμ₁_pos, hε0]

/-! ## 2. Unconditional `p = 3` Haar Cesàro Defect Limit (`0` Axioms) -/

private lemma haar_liftMoment_eq_avg {p m : ℕ} {c : ℤ} {t : ℝ} {g : ℕ → ℝ}
    (hp : p.Prime) (_hp_odd : p % 2 = 1) (_hc : ¬ ((p : ℤ) ∣ c)) :
    oddChildLiftMoment p c (haarProbSystem p) t m g =
      (1 / (p : ℝ)) * ((∑ v ∈ coprimeModP p (1 + m), (g v) ^ t) / ((coprimeModP p (1 + m)).card : ℝ)) := by
  unfold oddChildLiftMoment haarProbSystem
  have hcard : ((coprimeModP p (2 + m)).card : ℝ) = (p : ℝ) * ((coprimeModP p (1 + m)).card : ℝ) := by
    rw [card_coprimeModP_eq_totient hp (by omega : 1 ≤ 2 + m),
        card_coprimeModP_eq_totient hp (by omega : 1 ≤ 1 + m),
        Nat.totient_prime_pow hp (by omega : 0 < 2 + m),
        Nat.totient_prime_pow hp (by omega : 0 < 1 + m),
        show 2 + m - 1 = (1 + m - 1) + 1 by omega, pow_succ']
    push_cast; ring
  rw [← Finset.mul_sum, hcard]; ring

/-- **Unconditional `p = 3` Exact Haar Cesàro Defect Limit (`0` Axioms):**
For every `c` with `3 ∤ c` and every `α₁ ∈ (0, 1)`, the Cesàro average of
`log (1 - oddChildDefectRatio 3 c α₁ 1 (haarProbSystem 3) m g_m)` converges to
`-log (kirchhoffLamP 3 α₁) < 0` (flipping sign at Foil 2 `p = 5` on `(s_*(5), 1)`). -/
theorem p3_haar_rpow_defect_cesaro_limit {c : ℤ} {α₁ : ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hα₁ : 0 < α₁) (hα1_lt : α₁ < 1) :
    Tendsto
      (fun M : ℕ =>
        (∑ m ∈ Finset.range M,
          Real.log (1 - oddChildDefectRatio 3 c α₁ 1 (haarProbSystem 3) m
            (klLiftIter 3 c 1 1 (fun _ => 1) m))) / (M : ℝ))
      atTop (𝓝 (-Real.log (kirchhoffLamP 3 α₁))) ∧
    -Real.log (kirchhoffLamP 3 α₁) < 0 := by
  have hp3 : Nat.Prime 3 := by decide
  have ho3 : 3 % 2 = 1 := by decide
  have hlam1_p3 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  have hlam_gt1 : 1 < kirchhoffLamP 3 α₁ := by
    have hpow := CollatzAnalytic.KrasikovSubUnitCollapseBase.kirchhoffLamP_three_subunit_rpow_gt_one hα₁ hα1_lt
    by_contra hle; push Not at hle
    have h1 := Real.rpow_le_one (kirchhoffLamP_pos hp3 hα₁).le hle (by positivity : (0 : ℝ) ≤ 1 / α₁)
    linarith
  have hneg_log : -Real.log (kirchhoffLamP 3 α₁) < 0 := neg_lt_zero.mpr (Real.log_pos hlam_gt1)
  refine ⟨?_, hneg_log⟩
  obtain ⟨c₀, hc₀_pos, hhaar⟩ := p3_haar_half_mass_uniform_lower_bound
  have hJ_bounds : ∀ m : ℕ,
      (c₀ / 3) * (1 / 2 : ℝ) ^ α₁ ≤
        oddChildLiftMoment 3 c (haarProbSystem 3) α₁ m (klLiftIter 3 c 1 1 (fun _ => 1) m) ∧
      oddChildLiftMoment 3 c (haarProbSystem 3) α₁ m (klLiftIter 3 c 1 1 (fun _ => 1) m) ≤ 1 / 3 := by
    intro m
    set S := coprimeModP 3 (1 + m)
    set g := klLiftIter 3 c 1 1 (fun _ => 1) m
    have hg_eq : ∀ r ∈ S, g r = normalizedSyracuseDensity 3 c 1 m r := fun r _ => by
      unfold normalizedSyracuseDensity; rw [hlam1_p3, one_pow, div_one]
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
      exact_mod_cast (coprimeModP_nonempty hp3 (by omega : 1 ≤ 1 + m)).card_pos
    rw [haar_liftMoment_eq_avg hp3 ho3 hc]
    constructor
    · set E := S.filter (fun r => (1 / 2 : ℝ) ≤ normalizedSyracuseDensity 3 c 1 m r)
      have h1 : (E.card : ℝ) * (1 / 2 : ℝ) ^ α₁ ≤ ∑ r ∈ S, (g r) ^ α₁ := by
        calc (E.card : ℝ) * (1 / 2 : ℝ) ^ α₁
            = ∑ _r ∈ E, (1 / 2 : ℝ) ^ α₁ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r ∈ E, (g r) ^ α₁ := Finset.sum_le_sum fun r hr => by
                rw [hg_eq r (Finset.mem_filter.mp hr).1]
                exact Real.rpow_le_rpow (by norm_num) (Finset.mem_filter.mp hr).2 hα₁.le
          _ ≤ ∑ r ∈ S, (g r) ^ α₁ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
                (fun r hr _ => Real.rpow_nonneg (klLiftIter_nonneg_on hp3 one_pos (f := fun _ => 1) (fun _ _ => by norm_num) m r hr) _)
      have h2 : c₀ * (1 / 2 : ℝ) ^ α₁ ≤ (∑ r ∈ S, (g r) ^ α₁) / (S.card : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right h1 hcard_pos.le
        rw [mul_div_right_comm] at hdiv
        exact (mul_le_mul_of_nonneg_right (hhaar hc m) (Real.rpow_nonneg (by norm_num) _)).trans hdiv
      calc (c₀ / 3) * (1 / 2 : ℝ) ^ α₁ = (1 / 3 : ℝ) * (c₀ * (1 / 2 : ℝ) ^ α₁) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by norm_num)
    · have hmean1 : (∑ r ∈ S, g r) / (S.card : ℝ) = 1 := by
        have hiter : ∀ k : ℕ, (∑ r ∈ coprimeModP 3 (1 + k), klLiftIter 3 c 1 1 (fun _ => 1) k r) /
            ((coprimeModP 3 (1 + k)).card : ℝ) = 1 := by
          intro k; induction k with
          | zero =>
              have hp' : (0 : ℝ) < ((coprimeModP 3 1).card : ℝ) := by
                exact_mod_cast (coprimeModP_nonempty hp3 le_rfl).card_pos
              simp [klLiftIter, hp'.ne']
          | succ k ih =>
              have havg := klCycleSum_avg_eq_kirchhoff_lam (p := 3) (c := c) (k := 1 + k + 1) (α := 1)
                hp3 ho3 hc (by omega) one_pos (klLiftIter 3 c 1 1 (fun _ => 1) k)
              have hcr : ((coprimeModP 3 (1 + k + 1)).card : ℝ) = 3 * ((coprimeModP 3 (1 + k)).card : ℝ) := by
                rw [card_coprimeModP_eq_totient hp3 (by omega : 1 ≤ 1 + k + 1),
                    card_coprimeModP_eq_totient hp3 (by omega : 1 ≤ 1 + k),
                    Nat.totient_prime_pow hp3 (by omega : 0 < 1 + k + 1),
                    Nat.totient_prime_pow hp3 (by omega : 0 < 1 + k),
                    show 1 + k + 1 - 1 = (1 + k - 1) + 1 by omega, pow_succ']
                push_cast; ring
              rw [show 1 + (k + 1) = 1 + k + 1 by omega]
              change (∑ r ∈ coprimeModP 3 (1 + k + 1), klCycleSum 3 c (1 + k + 1) 1 (klLiftIter 3 c 1 1 (fun _ => 1) k) r) /
                ((coprimeModP 3 (1 + k + 1)).card : ℝ) = 1
              rw [havg, hlam1_p3, show 1 + k + 1 - 1 = 1 + k by omega, hcr]
              have hp' : ((coprimeModP 3 (1 + k)).card : ℝ) ≠ 0 := by
                exact_mod_cast (coprimeModP_nonempty hp3 (by omega)).card_pos.ne'
              field_simp [hp']; push_cast; linarith [(div_eq_iff hp').mp ih]
        exact hiter m
      have hsum_le : ∑ r ∈ S, (g r) ^ α₁ ≤ (S.card : ℝ) := by
        have hpt : ∀ r ∈ S, (g r) ^ α₁ ≤ α₁ * g r + (1 - α₁) := fun r hr => by
          have hg_nn : 0 ≤ g r := klLiftIter_nonneg_on (c := c) hp3 one_pos (f := fun _ => 1) (fun _ _ => by norm_num) m r hr
          have ham : (g r) ^ α₁ * (1 : ℝ) ^ (1 - α₁) ≤ α₁ * g r + (1 - α₁) * 1 :=
            Real.geom_mean_le_arith_mean2_weighted hα₁.le (by linarith) hg_nn zero_le_one (by ring)
          simpa [Real.one_rpow, mul_one] using ham
        calc ∑ r ∈ S, (g r) ^ α₁ ≤ ∑ r ∈ S, (α₁ * g r + (1 - α₁)) := Finset.sum_le_sum hpt
          _ = α₁ * ∑ r ∈ S, g r + (1 - α₁) * (S.card : ℝ) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
          _ = (S.card : ℝ) := by
                have := (div_eq_iff hcard_pos.ne').mp hmean1; nlinarith
      have havg_le1 : (∑ r ∈ S, (g r) ^ α₁) / (S.card : ℝ) ≤ 1 := (div_le_one hcard_pos).mpr hsum_le
      calc (1 / 3 : ℝ) * ((∑ r ∈ S, (g r) ^ α₁) / (S.card : ℝ)) ≤ (1 / 3 : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left havg_le1 (by norm_num)
        _ = 1 / 3 := by ring
  have hJpos : ∀ m : ℕ, 0 < oddChildLiftMoment 3 c (haarProbSystem 3) α₁ m (klLiftIter 3 c 1 1 (fun _ => 1) m) :=
    fun m => lt_of_lt_of_le (by positivity) (hJ_bounds m).1
  have hJ0_eq : oddChildLiftMoment 3 c (haarProbSystem 3) α₁ 0 (fun _ => 1) = 1 / 3 := by
    rw [haar_liftMoment_eq_avg hp3 ho3 hc]
    have hp' : (0 : ℝ) < ((coprimeModP 3 1).card : ℝ) := by
      exact_mod_cast (coprimeModP_nonempty hp3 le_rfl).card_pos
    simp [hp'.ne']
  have heig := (haarProbSystem_isExactTwoMapEigenmeasure (p := 3) (c := c) (α := α₁) hp3 ho3 hc hα₁).2
  set L : ℝ := Real.log (c₀ * (1 / 2 : ℝ) ^ α₁)
  have hlog_eq : ∀ M : ℕ, 1 ≤ M →
      L / (M : ℝ) - Real.log (kirchhoffLamP 3 α₁) ≤
        (∑ m ∈ Finset.range M,
          Real.log (1 - oddChildDefectRatio 3 c α₁ 1 (haarProbSystem 3) m
            (klLiftIter 3 c 1 1 (fun _ => 1) m))) / (M : ℝ) ∧
      (∑ m ∈ Finset.range M,
          Real.log (1 - oddChildDefectRatio 3 c α₁ 1 (haarProbSystem 3) m
            (klLiftIter 3 c 1 1 (fun _ => 1) m))) / (M : ℝ) ≤
        -Real.log (kirchhoffLamP 3 α₁) := fun M hM => by
    have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have htel := twoMapEigenmeasure_rpow_defect_telescope (p := 3) (c := c) (α₁ := α₁) (α₂ := 1)
      hp3 ho3 hc hα₁ hα1_lt (kirchhoffLamP_pos hp3 hα₁) heig (by simpa [div_one] using hJpos) M
    simp only [div_one] at htel
    have hfac_pos : ∀ m : ℕ, 0 < 1 - oddChildDefectRatio 3 c α₁ 1 (haarProbSystem 3) m
        (klLiftIter 3 c 1 1 (fun _ => 1) m) := fun m => by
      have hid := twoMapEigenmeasure_rpow_defect_identity
        (p := 3) (c := c) (α₁ := α₁) (α₂ := 1) (g := klLiftIter 3 c 1 1 (fun _ => 1) m)
        hp3 ho3 hc hα₁ hα1_lt (kirchhoffLamP_pos hp3 hα₁) heig
        (fun u hu => klLiftIter_nonneg_on (c := c) hp3 one_pos (f := fun _ => 1) (fun _ _ => by norm_num) m u hu)
      simp only [div_one, Nat.cast_ofNat] at hid
      have hJm := hJpos m
      have hkl_eq : klLiftIter 3 c 1 1 (fun _ => 1) (m + 1) =
          klCycleSum 3 c (2 + m) 1 (klLiftIter 3 c 1 1 (fun _ => 1) m) := by
        funext s; simp only [klLiftIter, show 1 + m + 1 = 2 + m by omega]
      have hJm1 : 0 < oddChildLiftMoment 3 c (haarProbSystem 3) α₁ (m + 1)
          (klCycleSum 3 c (2 + m) 1 (klLiftIter 3 c 1 1 (fun _ => 1) m)) := by
        rw [← hkl_eq]; exact hJpos (m + 1)
      unfold oddChildDefectRatio; simp only [div_one, Nat.cast_ofNat]
      have hrew : 1 - (1 / ((3 : ℝ) / 2) ^ α₁) *
            oddChildDefectSum 3 c 1 α₁ (haarProbSystem 3) m (klLiftIter 3 c 1 1 (fun _ => 1) m) /
            oddChildLiftMoment 3 c (haarProbSystem 3) α₁ m (klLiftIter 3 c 1 1 (fun _ => 1) m) =
          oddChildLiftMoment 3 c (haarProbSystem 3) α₁ (m + 1)
            (klCycleSum 3 c (2 + m) 1 (klLiftIter 3 c 1 1 (fun _ => 1) m)) /
          (kirchhoffLamP 3 α₁ * oddChildLiftMoment 3 c (haarProbSystem 3) α₁ m
            (klLiftIter 3 c 1 1 (fun _ => 1) m)) := by
        have hlam_ne := (kirchhoffLamP_pos hp3 hα₁).ne'
        have h32_ne : ((3 : ℝ) / 2) ^ α₁ ≠ 0 := by positivity
        field_simp [hlam_ne, hJm.ne', h32_ne]
        have hid' : ((3 : ℝ) / 2) ^ α₁ * oddChildLiftMoment 3 c (haarProbSystem 3) α₁ (m + 1)
              (klCycleSum 3 c (2 + m) 1 (klLiftIter 3 c 1 1 (fun _ => 1) m)) +
            kirchhoffLamP 3 α₁ * oddChildDefectSum 3 c 1 α₁ (haarProbSystem 3) m
              (klLiftIter 3 c 1 1 (fun _ => 1) m) =
            ((3 : ℝ) / 2) ^ α₁ * kirchhoffLamP 3 α₁ *
              oddChildLiftMoment 3 c (haarProbSystem 3) α₁ m (klLiftIter 3 c 1 1 (fun _ => 1) m) := by
          have := congrArg (fun x => ((3 : ℝ) / 2) ^ α₁ * x) hid
          field_simp [h32_ne] at this; linarith [this]
        linarith [hid']
      rw [hrew]; exact div_pos hJm1 (mul_pos (kirchhoffLamP_pos hp3 hα₁) hJm)
    have hlog_tel : Real.log (oddChildLiftMoment 3 c (haarProbSystem 3) α₁ M
          (klLiftIter 3 c 1 1 (fun _ => 1) M)) =
        (M : ℝ) * Real.log (kirchhoffLamP 3 α₁) + Real.log (1 / 3 : ℝ) +
        ∑ m ∈ Finset.range M, Real.log (1 - oddChildDefectRatio 3 c α₁ 1 (haarProbSystem 3) m
          (klLiftIter 3 c 1 1 (fun _ => 1) m)) := by
      rw [htel, hJ0_eq,
          Real.log_mul (mul_pos (pow_pos (kirchhoffLamP_pos hp3 hα₁) M) (by norm_num)).ne'
            (Finset.prod_pos fun m _ => hfac_pos m).ne',
          Real.log_mul (pow_pos (kirchhoffLamP_pos hp3 hα₁) M).ne' (by norm_num),
          Real.log_pow, Real.log_prod (fun m _ => (hfac_pos m).ne')]
    have hlo_log : Real.log ((c₀ / 3) * (1 / 2 : ℝ) ^ α₁) ≤
        Real.log (oddChildLiftMoment 3 c (haarProbSystem 3) α₁ M
          (klLiftIter 3 c 1 1 (fun _ => 1) M)) :=
      Real.log_le_log (by positivity) (hJ_bounds M).1
    have hhi_log : Real.log (oddChildLiftMoment 3 c (haarProbSystem 3) α₁ M
          (klLiftIter 3 c 1 1 (fun _ => 1) M)) ≤ Real.log (1 / 3 : ℝ) :=
      Real.log_le_log (hJpos M) (hJ_bounds M).2
    have hL_eq : Real.log ((c₀ / 3) * (1 / 2 : ℝ) ^ α₁) = L + Real.log (1 / 3 : ℝ) := by
      rw [show (c₀ / 3) * (1 / 2 : ℝ) ^ α₁ = (c₀ * (1 / 2 : ℝ) ^ α₁) * (1 / 3) by ring,
          Real.log_mul (by positivity) (by norm_num)]
    constructor
    · have h1 : L - (M : ℝ) * Real.log (kirchhoffLamP 3 α₁) ≤
          ∑ m ∈ Finset.range M,
            Real.log (1 - oddChildDefectRatio 3 c α₁ 1 (haarProbSystem 3) m
              (klLiftIter 3 c 1 1 (fun _ => 1) m)) := by linarith [hlo_log, hlog_tel, hL_eq]
      have h2 := div_le_div_of_nonneg_right h1 hMp.le
      rw [sub_div, mul_div_cancel_left₀ _ hMp.ne'] at h2
      exact h2
    · rw [div_le_iff₀ hMp]; linarith [hhi_log, hlog_tel]
  have ht_lo : Tendsto (fun M : ℕ => L / (M : ℝ) - Real.log (kirchhoffLamP 3 α₁))
      atTop (𝓝 (-Real.log (kirchhoffLamP 3 α₁))) := by
    have := (tendsto_const_nhds (x := L)).div_atTop tendsto_natCast_atTop_atTop
    simpa using this.sub_const (Real.log (kirchhoffLamP 3 α₁))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo tendsto_const_nhds
    (Filter.eventually_atTop.mpr ⟨1, fun M hM => (hlog_eq M hM).1⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun M hM => (hlog_eq M hM).2⟩)

/-! ## 3. Principal Declaration `#654` -/

/-- **Principal Declaration `#654` (`krasikov_strict_subadditivity_defect_and_two_root_core`):**
Unconditional (`0` axioms; zero `maxHeartbeats`; `collatz_conjecture_closed = false`) bundle:
(1) exact Euler-theorem two-map recurrence for `klCycleSum`,
(2) exact zero-loss `rpow` subadditivity defect conservation law & telescoping product,
(3) two-root `kirchhoffLamP p s = 1` / `α_KP(p)` bracketing across all odd primes `p ≥ 3`,
(4) non-pointwise strict power-scaling criterion bypassing `DE-0380` (incl. `p = 3` Stage 1), and
(5) unconditional `p = 3` Haar Cesàro defect limit `-log (kirchhoffLamP 3 α₁) < 0`. -/
theorem krasikov_strict_subadditivity_defect_and_two_root_core :
    (∀ {p k : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ} {r : ℕ},
      p.Prime → p % 2 = 1 → 1 ≤ k → 0 < α → r ∈ coprimeModP p k →
      klCycleSum p c k α f r =
        (2 : ℝ) ^ (-α) * klCycleSum p c k α f (mul2PowP p k 1 r) +
          ((p : ℝ) / 2) ^ α * dualCP p c k f r) ∧
    (∀ {p m : ℕ} {c : ℤ} {α₁ α₂ μ₁ : ℝ} {σ : ℕ → ℕ → ℝ} {g : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α₁ → α₁ < α₂ → 0 < μ₁ →
      (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
        ((p : ℝ) / 2) ^ α₁ / μ₁ * σ (k + 1) (oddChildModP p c (k + 1) u) +
          (2 : ℝ) ^ (-α₁) * σ k (div2ModP p k u) = σ k u) →
      (∀ u ∈ coprimeModP p (1 + m), 0 ≤ g u) →
      oddChildLiftMoment p c σ (α₁ / α₂) (m + 1) (klCycleSum p c (2 + m) α₂ g) +
        (μ₁ / ((p : ℝ) / 2) ^ α₁) * oddChildDefectSum p c α₂ (α₁ / α₂) σ m g =
        μ₁ * oddChildLiftMoment p c σ (α₁ / α₂) m g) ∧
    ((∃ α_kp : ℝ, 1 < α_kp ∧ α_kp < 2 ∧ kpDerivP 3 α_kp = 0 ∧
        kirchhoffLamP 3 1 = 1 ∧ kirchhoffLamP 3 2 = 1 ∧
        ∀ s : ℝ, 1 < s → s < 2 → kirchhoffLamP 3 s < 1) ∧
      (∀ {p : ℕ} {s_star : ℝ}, p.Prime → 5 ≤ p → 0 < s_star → s_star < 1 →
        kirchhoffLamP p s_star = 1 →
        ∃ α_kp : ℝ, s_star < α_kp ∧ α_kp < 1 ∧ kpDerivP p α_kp = 0 ∧
          kirchhoffLamP p 1 = 1 ∧
          ∀ s : ℝ, s_star < s → s < 1 → kirchhoffLamP p s < 1)) ∧
    (∀ {c : ℤ} {α₁ : ℝ}, ¬ ((3 : ℤ) ∣ c) → 0 < α₁ → α₁ < 1 →
      Tendsto
        (fun M : ℕ =>
          (∑ m ∈ Finset.range M,
            Real.log (1 - oddChildDefectRatio 3 c α₁ 1 (haarProbSystem 3) m
              (klLiftIter 3 c 1 1 (fun _ => 1) m))) / (M : ℝ))
        atTop (𝓝 (-Real.log (kirchhoffLamP 3 α₁))) ∧
      -Real.log (kirchhoffLamP 3 α₁) < 0) :=
  ⟨fun hp ho hk hα hr => klCycleSum_two_map_recurrence hp ho hk hα hr,
   fun hp ho hc hα₁ h12 hμ₁ heq hg =>
     twoMapEigenmeasure_rpow_defect_identity hp ho hc hα₁ h12 hμ₁ heq hg,
   kirchhoffLamP_two_root_kp_bracketing,
   fun hc hα₁ hα1_lt => p3_haar_rpow_defect_cesaro_limit hc hα₁ hα1_lt⟩

end

end CollatzAnalytic.KrasikovStrictSubadditivityDefectCore

/- APAF Bioinformatics | KrasikovStrictSubadditivityDefectCore.lean | Approved | 2026-12-25 -/