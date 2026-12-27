/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import CollatzAnalytic.KrasikovHaarMutualSingularityCore
import CollatzAnalytic.KrasikovRank1PullbackJensenNoGoAndKPDualityCore
import CollatzAnalytic.KrasikovOpenStripMomentsAndSubUnitNoGoBase

/-!
# Open-Strip Moments, `r_crit` Bifurcation, & Multi-Step Sub-Unit `L^q` No-Go (`SB #689`)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
formalisation of the `SB #689` Side-A blueprint (`DE-0519`):
1. `lam_ratio_eq_exp_kpFreeEnergy_eq_odo_sum`: exact identity linking `SB #650` and `SB #670`.
2. `open_strip_rcrit_bifurcation`: sign and unique `r_crit > 1` bifurcation of `kpFreeEnergy p α`
   (`r_crit < 2 ↔ sF2P p < α`), plus `p = 3, 5` witnesses on all of `(s_*(p), α_KP(p))`.
   (Note: for primes `p ≥ 7`, `s_*(p) < s_f2(p) < α_KP(p)`, so `r_crit < 2` holds on `(s_f2(p), α_KP(p))`.)
3. `holder_lq_lower_bound_and_p3_a1_nogo`: weighted Hölder inequality and unconditional
   `p = 3, α = 1` `L^q` no-go via `SB #624` and `SB #649`.
4. `fixed_k_odometer_col_qsum_liminf_ge_exp_kf`: exact asymptotic disjointness of fixed-`k`
   rank-1 odometer column `q`-sums (`liminf_{m_in → ∞} max_w p^{-k} ∑_u K_k(u, w)^q ≥ exp(k f_{p, α}(q))`).
5. `krasikov_open_strip_moments_and_sub_unit_nogo_core`: principal `SB #689` bundle.
-/

namespace CollatzAnalytic.KrasikovOpenStripMomentsAndSubUnitNoGoCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovKahanePeyriereFreezingBase
open CollatzAnalytic.KrasikovRank1OdometerPullbackBase
open CollatzAnalytic.KrasikovRank1PullbackJensenNoGoAndKPDualityCore
open CollatzAnalytic.KrasikovOpenStripMomentsAndSubUnitNoGoBase

/-! ## 1. Definitions & Exact `SB #650`–`SB #670` Identity -/

/-- Exact odometer contraction parameter `q_odo = 2^{-(p - 1) α}`. -/
def qOdo (p : ℕ) (α : ℝ) : ℝ := (2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α)

/-- Singularity exponent `s_sing(p) = log(p / (p - 1)) / log 2`. -/
def sSingP (p : ℕ) : ℝ := Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2

/-- Second-moment root threshold `s_f2(p) = log((p + 1) / (p - 1)) / log 2`. -/
def sF2P (p : ℕ) : ℝ := Real.log (((p : ℝ) + 1) / ((p : ℝ) - 1)) / Real.log 2

/-- Exact `1`-step rank-1 odometer transfer kernel `K_1(m_in; u, w)`. -/
def odoStepKernel (p : ℕ) (α : ℝ) (m_in u w : ℕ) : ℝ :=
  (1 - (qOdo p α) ^ (p ^ (m_in + 1)))⁻¹ *
    ∑ m ∈ Finset.range (p ^ (m_in + 1)),
      if (u + m) % p ^ (m_in + 1) % p ≠ 0 ∧ odoGMap p (m_in + 1) ((u + m) % p ^ (m_in + 1)) = w
      then (qOdo p α) ^ m * rank1Weight p α (odoR0 p ((u + m) % p ^ (m_in + 1))) else 0

/-- Exact `k`-step rank-1 odometer transfer kernel `K_k(m_in; u, w)`. -/
def odoIterKernel (p : ℕ) (α : ℝ) (m_in : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, u, w => if u = w then 1 else 0
  | k + 1, u, w => ∑ s ∈ Finset.range (p ^ (m_in + k)),
      odoStepKernel p α (m_in + k) u s * odoIterKernel p α m_in k s w

/-- Normalized `k`-step column `q`-sum `p^{-k} ∑_{u < p^{m_in + k}} K_k(m_in; u, w)^q`. -/
def odoColQSum (p : ℕ) (α q : ℝ) (m_in k w : ℕ) : ℝ :=
  ((p : ℝ) ^ k)⁻¹ * ∑ u ∈ Finset.range (p ^ (m_in + k)), (odoIterKernel p α m_in k u w) ^ q

lemma qOdo_pos_lt_one {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) : 0 < qOdo p α ∧ qOdo p α < 1 := by
  unfold qOdo
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_⟩
  nlinarith

lemma odoLStep_eq_sum_kernel {p : ℕ} (hp : p.Prime) (α : ℝ) (m_in : ℕ) (f : ℕ → ℝ) (u : ℕ) :
    odoLStep p α m_in f u = ∑ w ∈ Finset.range (p ^ m_in), odoStepKernel p α m_in u w * f w := by
  unfold odoLStep cyclicResolvent odoStepKernel qOdo
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  set v := (u + m) % p ^ (m_in + 1)
  by_cases hvp : v % p ≠ 0
  · have hlt : odoGMap p (m_in + 1) v < p ^ m_in := by
      unfold odoGMap; split_ifs with hex
      · simpa using (Classical.choose_spec hex).1
      · exact pow_pos hp.pos _
    rw [Finset.sum_eq_single (odoGMap p (m_in + 1) v)
        (fun _ _ hne => by simp only [show ¬(v % p ≠ 0 ∧ odoGMap p (m_in + 1) v = _) from fun h => hne h.2.symm, ↓reduceIte, mul_zero, zero_mul])
        (fun hn => absurd (Finset.mem_range.mpr hlt) hn)]
    simp only [hvp, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; ring
  · simp only [hvp, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]

private lemma rank1Weight_nonneg {p : ℕ} {α : ℝ} (hα : 0 < α) (r₀ : ℕ) : 0 ≤ rank1Weight p α r₀ := by
  unfold rank1Weight
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hα.le))) (Real.rpow_nonneg (by norm_num) _)

/-- **Theorem 1 (`lam_ratio_eq_exp_kpFreeEnergy_eq_odo_sum`, `SB #689`):** -/
theorem lam_ratio_eq_exp_kpFreeEnergy_eq_odo_sum {p : ℕ} {α s : ℝ}
    (hp : p.Prime) (_hp_odd : p % 2 = 1) (hα : 0 < α) (hs : 0 < s) :
    kirchhoffLamP p (α * s) / (kirchhoffLamP p α) ^ s = Real.exp (kpFreeEnergy p α s) ∧
    Real.exp (kpFreeEnergy p α s) =
      (1 / ((p : ℝ) * (1 - (qOdo p α) ^ s))) *
        ∑ r₀ ∈ Finset.Icc 1 (p - 1), (rank1Weight p α r₀) ^ s := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)
  have h2as : 0 < (2 : ℝ) ^ (α * s) - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hα hs))
  have hlam_ratio : kirchhoffLamP p (α * s) / (kirchhoffLamP p α) ^ s =
      ((p : ℝ) ^ (s - 1) * ((2 : ℝ) ^ α - 1) ^ s) / ((2 : ℝ) ^ (α * s) - 1) := by
    unfold kirchhoffLamP
    rw [Real.div_rpow (Real.rpow_pos_of_pos hp_pos _).le h2a.le, ← Real.rpow_mul hp_pos.le,
        div_div_div_comm, ← Real.rpow_sub hp_pos, show α * s - 1 - (α - 1) * s = s - 1 by ring]
    field_simp [h2as.ne', (Real.rpow_pos_of_pos h2a s).ne']
  have hexp_eq : Real.exp (kpFreeEnergy p α s) =
      ((p : ℝ) ^ (s - 1) * ((2 : ℝ) ^ α - 1) ^ s) / ((2 : ℝ) ^ (α * s) - 1) := by
    unfold kpFreeEnergy
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log h2as,
        show s * Real.log ((2 : ℝ) ^ α - 1) = Real.log ((2 : ℝ) ^ α - 1) * s by ring, ← Real.rpow_def_of_pos h2a,
        show (1 - s) * Real.log (p : ℝ) = Real.log (p : ℝ) * (1 - s) by ring, ← Real.rpow_def_of_pos hp_pos,
        div_div, mul_comm ((2 : ℝ) ^ (α * s) - 1),
        show (p : ℝ) ^ (1 - s) = ((p : ℝ) ^ (s - 1))⁻¹ by rw [← Real.rpow_neg hp_pos.le]; congr 1; ring,
        div_eq_mul_inv, mul_inv, inv_inv]; ring
  set z : ℝ := (2 : ℝ) ^ (-α * s)
  have hz0 : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have hz1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have hqp : (qOdo p α) ^ s = z ^ (p - 1) := by
    unfold qOdo; rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast z,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hsum_z : ∑ r₀ ∈ Finset.Icc 1 (p - 1), z ^ r₀ = (1 - z ^ (p - 1)) / ((2 : ℝ) ^ (α * s) - 1) := by
    have hbij : ∑ r₀ ∈ Finset.Icc 1 (p - 1), z ^ r₀ = z * ∑ j ∈ Finset.range (p - 1), z ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_nbij (fun r => r - 1)
        (fun r hr => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
        (fun r₁ hr₁ r₂ hr₂ h => by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂; dsimp only at h; omega)
        (fun j hj => by
          rw [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.add_sub_cancel j 1⟩)
        (fun r hr => by rw [Finset.mem_Icc] at hr; rw [← pow_succ', Nat.sub_add_cancel hr.1])
    rw [hbij, geom_sum_eq hz1.ne,
        show z * ((z ^ (p - 1) - 1) / (z - 1)) = (1 - z ^ (p - 1)) / (z⁻¹ - 1) by
          field_simp [hz0.ne', sub_ne_zero.mpr hz1.ne]; ring,
        show z⁻¹ = (2 : ℝ) ^ (α * s) by dsimp [z]; rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring]
  have hsum_w : ∑ r₀ ∈ Finset.Icc 1 (p - 1), (rank1Weight p α r₀) ^ s =
      ((p : ℝ) ^ s * ((2 : ℝ) ^ α - 1) ^ s) * ∑ r₀ ∈ Finset.Icc 1 (p - 1), z ^ r₀ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    unfold rank1Weight
    rw [Real.mul_rpow (mul_pos hp_pos h2a).le (Real.rpow_nonneg (by norm_num) _),
        Real.mul_rpow hp_pos.le h2a.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast z, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 2; ring
  have hodo_eq : (1 / ((p : ℝ) * (1 - (qOdo p α) ^ s))) * ∑ r₀ ∈ Finset.Icc 1 (p - 1), (rank1Weight p α r₀) ^ s =
      ((p : ℝ) ^ (s - 1) * ((2 : ℝ) ^ α - 1) ^ s) / ((2 : ℝ) ^ (α * s) - 1) := by
    rw [hsum_w, hsum_z, hqp, show (p : ℝ) ^ s = (p : ℝ) * (p : ℝ) ^ (s - 1) by
      conv_lhs => rw [show s = 1 + (s - 1) by ring]; rw [Real.rpow_add hp_pos, Real.rpow_one]]
    field_simp [hp_pos.ne', (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (Nat.sub_pos_of_lt hp.one_lt).ne')).ne', h2as.ne']
  exact ⟨hlam_ratio.trans hexp_eq.symm, hexp_eq.trans hodo_eq.symm⟩

/-! ## 2. Theorem 2: Exact Open-Strip `r_crit` Bifurcation -/

lemma two_rpow_sSingP {p : ℕ} (hp : p.Prime) : (2 : ℝ) ^ (sSingP p) = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  unfold sSingP
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
      Real.exp_log (div_pos (by linarith) (by linarith))]

lemma two_rpow_sF2P {p : ℕ} (hp : p.Prime) : (2 : ℝ) ^ (sF2P p) = ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  unfold sF2P
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
      Real.exp_log (div_pos (by linarith) (by linarith))]

lemma kpFreeEnergy_at_two_pos_iff {p : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) :
    0 < kpFreeEnergy p α 2 ↔ sF2P p < α := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h2a_gt : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hden_pos : 0 < (2 : ℝ) ^ α + 1 := by linarith
  have hexp : Real.exp (kpFreeEnergy p α 2) = (p : ℝ) * ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1) := by
    rw [← (lam_ratio_eq_exp_kpFreeEnergy_eq_odo_sum hp hp_odd hα (by norm_num : (0 : ℝ) < 2)).1]
    unfold kirchhoffLamP
    have h2p : (2 : ℝ) ^ (α * 2) - 1 = ((2 : ℝ) ^ α - 1) * ((2 : ℝ) ^ α + 1) := by
      rw [show α * 2 = α + α by ring, Real.rpow_add (by norm_num)]; ring
    have hpp : (p : ℝ) ^ (α * 2 - 1) = (p : ℝ) * ((p : ℝ) ^ (α - 1)) ^ (2 : ℕ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [← Real.rpow_natCast ((p : ℝ) ^ (α - 1)), ← Real.rpow_mul hp_pos.le,
          show (p : ℝ) * (p : ℝ) ^ ((α - 1) * (2 : ℕ)) = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ ((α - 1) * 2) by
            rw [Real.rpow_one]; norm_num,
          ← Real.rpow_add hp_pos]; congr 1; ring
    rw [h2p, hpp, show ((p : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)) ^ (2 : ℝ) = ((p : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)) ^ (2 : ℕ) by
          exact Real.rpow_natCast _ 2, div_pow]
    field_simp [(sub_pos.mpr h2a_gt).ne', hden_pos.ne', (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p) (α - 1)).ne']
  rw [← Real.one_lt_exp_iff, hexp, one_lt_div hden_pos]
  have h2iff : sF2P p < α ↔ (2 : ℝ) ^ (sF2P p) < (2 : ℝ) ^ α :=
    (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).symm
  rw [h2iff, two_rpow_sF2P hp, div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

private lemma log_p_mul_one_sub_pos_iff {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) :
    0 < Real.log ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ↔ sSingP p < α := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have h1m : 0 < 1 - (2 : ℝ) ^ (-α) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα))
  have hiff : 1 < (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) ↔ sSingP p < α := by
    have h2iff : sSingP p < α ↔ (2 : ℝ) ^ (sSingP p) < (2 : ℝ) ^ α :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).symm
    rw [h2iff, two_rpow_sSingP hp, div_lt_iff₀ (by linarith), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    constructor <;> intro h
    · have := mul_lt_mul_of_pos_right h h2a_pos; field_simp [h2a_pos.ne'] at this; linarith
    · have := mul_lt_mul_of_pos_right (show (1 : ℝ) * (2 : ℝ) ^ α < (p : ℝ) * ((2 : ℝ) ^ α - 1) by linarith) (inv_pos.mpr h2a_pos)
      field_simp [h2a_pos.ne'] at this ⊢; linarith
  exact ⟨fun h => hiff.mp (by by_contra hn; push Not at hn; linarith [Real.log_nonpos (mul_pos (by linarith) h1m).le hn]),
         fun h => Real.log_pos (hiff.mpr h)⟩

private lemma sSingP_lt_sStar {p : ℕ} {s_star : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hs0 : 0 < s_star) (_hs1 : s_star ≤ 1) (hroot : kirchhoffLamP p s_star = 1) : sSingP p < s_star := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hss_pos : 0 < sSingP p := div_pos (Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)) (Real.log_pos (by norm_num))
  have hss_lt1 : sSingP p < 1 := by
    rw [sSingP, div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (div_pos (by linarith) (by linarith)) (by rw [div_lt_iff₀ (by linarith)]; linarith)
  by_cases hp3 : s_star = 1
  · linarith
  · have hlam_ss : 1 < kirchhoffLamP p (sSingP p) := by
      unfold kirchhoffLamP
      have hden : (2 : ℝ) ^ (sSingP p) - 1 = 1 / ((p : ℝ) - 1) := by
        rw [two_rpow_sSingP hp]; field_simp [(by linarith : (p : ℝ) - 1 ≠ 0)]; ring
      have hnum : (p : ℝ) ^ (sSingP p - 1) / (1 / ((p : ℝ) - 1)) = ((p : ℝ) / 2) ^ (sSingP p) := by
        rw [Real.rpow_sub (by linarith), Real.rpow_one, Real.div_rpow (by linarith) (by norm_num),
            two_rpow_sSingP hp]
        field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
      rw [hden, hnum]; exact Real.one_lt_rpow (by linarith) hss_pos
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq, hroot] at hlam_ss; linarith
    · linarith [kirchhoffLamP_lt_one_between hp hs0 hlt hss_lt1 hroot.le (by unfold kirchhoffLamP; norm_num)]

private lemma kpFreeEnergy_exists_pos_large {p : ℕ} {α : ℝ} (hp : p.Prime) (hα0 : 0 < α) (hαs : sSingP p < α) :
    ∃ b : ℝ, 1 < b ∧ 0 < kpFreeEnergy p α b := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpos_slope := (log_p_mul_one_sub_pos_iff hp hα0).mpr hαs
  set b : ℝ := max 3 ((Real.log (p : ℝ) + 1) / Real.log ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))))
  have hb1 : 1 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h1a : 0 < 1 - (2 : ℝ) ^ (-α) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα0))
  have hlg := Real.log_lt_log (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hα0 (by linarith)))) (by linarith : (2 : ℝ) ^ (α * b) - 1 < (2 : ℝ) ^ (α * b))
  rw [Real.log_rpow (by norm_num)] at hlg
  have hlb : Real.log ((2 : ℝ) ^ α - 1) + Real.log (p : ℝ) - α * Real.log 2 = Real.log ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) := by
    rw [show (2 : ℝ) ^ α - 1 = (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-α)) by rw [mul_sub, mul_one, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero],
        Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' h1a.ne', Real.log_rpow (by norm_num), Real.log_mul hp_pos.ne' h1a.ne']; ring
  have hmul : Real.log (p : ℝ) + 1 ≤ b * Real.log ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) :=
    (div_le_iff₀ hpos_slope).mp (le_max_right (3 : ℝ) ((Real.log (p : ℝ) + 1) / Real.log ((p : ℝ) * (1 - (2 : ℝ) ^ (-α)))))
  refine ⟨b, hb1, ?_⟩
  unfold kpFreeEnergy; nlinarith

private lemma kpFreeEnergy_exists_rcrit {p : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hα0 : 0 < α) (hαs : sSingP p < α) (hdk : kpDerivP p α < 0) :
    ∃ r_crit : ℝ, 1 < r_crit ∧ kpFreeEnergy p α r_crit = 0 ∧
      (∀ r : ℝ, 1 < r → r < r_crit → kpFreeEnergy p α r < 0) ∧
      (∀ r : ℝ, r_crit < r → 0 < kpFreeEnergy p α r) ∧
      (∀ r : ℝ, 1 < r → kpFreeEnergy p α r = 0 → r = r_crit) ∧ (r_crit < 2 ↔ sF2P p < α) := by
  have hsc := strictConvexOn_kpFreeEnergy (p := p) hα0
  obtain ⟨b, hb1, hfb⟩ := kpFreeEnergy_exists_pos_large hp hα0 hαs
  have hd1 : HasDerivAt (kpFreeEnergy p α) (kpDerivP p α) 1 := by
    have h := hasDerivAt_kpFreeEnergy (p := p) hα0 one_pos
    exact h.congr_deriv (by unfold kpDerivP; rw [mul_one]; ring)
  have hsl : Tendsto (fun t : ℝ => (kpFreeEnergy p α t - kpFreeEnergy p α 1) / (t - 1)) (nhdsWithin 1 (Ioi 1)) (nhds (kpDerivP p α)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hd1).mono_left (nhdsWithin_mono 1 fun _ hx => ne_of_gt hx)).congr
      fun t => by rw [slope_def_field]
  obtain ⟨a, ha_lt, ha_mem⟩ := ((hsl.eventually (gt_mem_nhds hdk)).and (Ioo_mem_nhdsGT hb1)).exists
  rw [kpFreeEnergy_at_one, sub_zero, div_lt_iff₀ (sub_pos.mpr ha_mem.1)] at ha_lt
  obtain ⟨r_crit, hmem, hroot⟩ := intermediate_value_Icc ha_mem.2.le
    (fun s hs => (hasDerivAt_kpFreeEnergy hα0 (by linarith [hs.1])).continuousAt.continuousWithinAt) ⟨(by nlinarith : kpFreeEnergy p α a < 0).le, hfb.le⟩
  have hr1 : 1 < r_crit := ha_mem.1.trans_le hmem.1
  have hneg_b : ∀ r : ℝ, 1 < r → r < r_crit → kpFreeEnergy p α r < 0 := fun r hr1' hrr => by
    set t := (r - 1) / (r_crit - 1); have ht0 : 0 < t := div_pos (by linarith) (by linarith); have ht1 : 0 < 1 - t := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hlt := hsc.2 (by simp : (1 : ℝ) ∈ Ioi 0) (by show 0 < r_crit; linarith : r_crit ∈ Ioi 0) (ne_of_lt hr1) ht1 ht0 (by ring)
    have hcomb : (1 - t) • (1 : ℝ) + t • r_crit = r := by dsimp only [smul_eq_mul, t]; field_simp [(by linarith : r_crit - 1 ≠ 0)]; ring
    rw [hcomb, kpFreeEnergy_at_one, hroot] at hlt; simp at hlt; exact hlt
  have hpos_g : ∀ r : ℝ, r_crit < r → 0 < kpFreeEnergy p α r := fun r hrr => by
    set t := (r_crit - 1) / (r - 1); have ht0 : 0 < t := div_pos (by linarith) (by linarith); have ht1 : 0 < 1 - t := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hlt := hsc.2 (by simp : (1 : ℝ) ∈ Ioi 0) (by show 0 < r; linarith : r ∈ Ioi 0) (by linarith) ht1 ht0 (by ring)
    have hcomb : (1 - t) • (1 : ℝ) + t • r = r_crit := by dsimp only [smul_eq_mul, t]; field_simp [(by linarith : r - 1 ≠ 0)]; ring
    rw [hcomb, kpFreeEnergy_at_one, hroot] at hlt; simp only [smul_eq_mul, mul_zero, zero_add] at hlt; exact pos_of_mul_pos_right hlt ht0.le
  refine ⟨r_crit, hr1, hroot, hneg_b, hpos_g, fun r hr1' hr0 => by
    rcases lt_trichotomy r r_crit with h | h | h; linarith [hneg_b r hr1' h]; exact h; linarith [hpos_g r h],
    by rw [← kpFreeEnergy_at_two_pos_iff hp hp_odd hα0]; exact ⟨fun h => hpos_g 2 h, fun hpos => by
      by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with he | hl; rw [he, hroot] at hpos; linarith; linarith [hneg_b 2 (by norm_num) hl]⟩⟩

/-- **Theorem 2 (`open_strip_rcrit_bifurcation`, `SB #689`):** -/
theorem open_strip_rcrit_bifurcation {p : ℕ} {α_kp : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hkp0 : 0 < α_kp) (hkp_root : kpDerivP p α_kp = 0) :
    (∀ α : ℝ, 0 < α → α < α_kp → ∀ q : ℝ, 0 < q → q < 1 → 0 < kpFreeEnergy p α q) ∧
    (∀ α : ℝ, 0 < α → α ≤ sSingP p → ∀ s : ℝ, 1 < s → kpFreeEnergy p α s < 0) ∧
    (∀ α : ℝ, sSingP p < α → α < α_kp →
      ∃ r_crit : ℝ, 1 < r_crit ∧ kpFreeEnergy p α r_crit = 0 ∧
        (∀ r : ℝ, 1 < r → r < r_crit → kpFreeEnergy p α r < 0) ∧
        (∀ r : ℝ, r_crit < r → 0 < kpFreeEnergy p α r) ∧
        (∀ r : ℝ, 1 < r → kpFreeEnergy p α r = 0 → r = r_crit) ∧
        (r_crit < 2 ↔ sF2P p < α)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hneg_dk : ∀ α : ℝ, 0 < α → α < α_kp → kpDerivP p α < 0 := fun α h0 hk => by
    rw [← hkp_root]; exact kpDerivP_strictMonoOn p h0 hkp0 hk
  have hq_pos : ∀ α : ℝ, 0 < α → α < α_kp → ∀ q : ℝ, 0 < q → q < 1 → 0 < kpFreeEnergy p α q := fun α h0 hk q hq0 hq1 => by
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (kpFreeEnergy p α) hq1
      (fun s hs => (hasDerivAt_kpFreeEnergy h0 (hq0.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => (hasDerivAt_kpFreeEnergy h0 (hq0.trans hs.1)).differentiableAt.differentiableWithinAt)
    have hlt_f : (2 : ℝ) ^ (α * 1) / ((2 : ℝ) ^ (α * 1) - 1) < (2 : ℝ) ^ (α * c) / ((2 : ℝ) ^ (α * c) - 1) := by
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (α * c) := Real.one_lt_rpow (by norm_num) (mul_pos h0 (hq0.trans hc.1))
      have h2 : (2 : ℝ) ^ (α * c) < (2 : ℝ) ^ (α * 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (mul_lt_mul_of_pos_left hc.2 h0)
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hmul := mul_lt_mul_of_pos_right hlt_f (mul_pos h0 (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    have hdc : deriv (kpFreeEnergy p α) c < kpDerivP p α := by
      rw [(hasDerivAt_kpFreeEnergy (p := p) h0 (hq0.trans hc.1)).deriv]; unfold kpDerivP
      simp only [mul_one, div_mul_eq_mul_div] at hmul ⊢
      have heq1 : (2 : ℝ) ^ (α * c) * α * Real.log 2 / ((2 : ℝ) ^ (α * c) - 1) = (2 : ℝ) ^ (α * c) * (α * Real.log 2) / ((2 : ℝ) ^ (α * c) - 1) := by ring
      have heq2 : α * (2 : ℝ) ^ α * Real.log 2 / ((2 : ℝ) ^ α - 1) = (2 : ℝ) ^ α * (α * Real.log 2) / ((2 : ℝ) ^ α - 1) := by ring
      linarith
    have hneg := hdc.trans (hneg_dk α h0 hk)
    rw [hce, kpFreeEnergy_at_one, zero_sub, div_lt_iff₀ (sub_pos.mpr hq1)] at hneg; linarith
  have hle_sing : ∀ α : ℝ, 0 < α → α ≤ sSingP p → ∀ s : ℝ, 1 < s → kpFreeEnergy p α s < 0 := fun α h0 hαs s hs1 => by
    have hc_le : Real.log ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ≤ 0 := by
      by_contra hp'; push Not at hp'; linarith [(log_p_mul_one_sub_pos_iff hp h0).mp hp']
    have h1a : 0 < 1 - (2 : ℝ) ^ (-α) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) h0))
    have h1as : 0 < 1 - (2 : ℝ) ^ (-(α * s)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (mul_pos h0 (by linarith))))
    have hrewrite : kpFreeEnergy p α s =
        s * Real.log ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) - Real.log (1 - (2 : ℝ) ^ (-(α * s))) - Real.log (p : ℝ) := by
      unfold kpFreeEnergy
      rw [show (2 : ℝ) ^ α - 1 = (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-α)) by rw [mul_sub, mul_one, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero],
          show (2 : ℝ) ^ (α * s) - 1 = (2 : ℝ) ^ (α * s) * (1 - (2 : ℝ) ^ (-(α * s))) by rw [mul_sub, mul_one, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero],
          Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' h1a.ne',
          Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' h1as.ne',
          Real.log_rpow (by norm_num), Real.log_rpow (by norm_num), Real.log_mul hp_pos.ne' h1a.ne']; ring
    have hlt_l := Real.log_lt_log h1a (by linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by nlinarith : -(α * s) < -α)] : 1 - (2 : ℝ) ^ (-α) < 1 - (2 : ℝ) ^ (-(α * s)))
    have hf1 : Real.log ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) = Real.log (p : ℝ) + Real.log (1 - (2 : ℝ) ^ (-α)) :=
      Real.log_mul hp_pos.ne' h1a.ne'
    rw [hrewrite]; nlinarith
  refine ⟨hq_pos, hle_sing, fun α hαs hαk => ?_⟩
  have hα0 : 0 < α := (div_pos (Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)) (Real.log_pos (by norm_num))).trans hαs
  exact kpFreeEnergy_exists_rcrit hp hp_odd hα0 hαs (hneg_dk α hα0 hαk)

/-- Certified `p = 3` (`s_*(3) = s_f2(3) = 1`) and `p = 5` (`s_f2(5) < s_*(5)`) open-strip corollaries. -/
theorem p3_p5_open_strip_rcrit_in_one_two {s5 α_kp3 α_kp5 : ℝ}
    (hkp3 : 0 < α_kp3) (hr3 : kpDerivP 3 α_kp3 = 0)
    (hs5_0 : 0 < s5) (hs5_1 : s5 < 1) (hs5_root : kirchhoffLamP 5 s5 = 1)
    (hkp5 : 0 < α_kp5) (hr5 : kpDerivP 5 α_kp5 = 0) :
    (∀ α : ℝ, 1 < α → α < α_kp3 → ∃ r_crit : ℝ, 1 < r_crit ∧ r_crit < 2 ∧ kpFreeEnergy 3 α r_crit = 0) ∧
    (sF2P 5 < s5 ∧ ∀ α : ℝ, s5 < α → α < α_kp5 → ∃ r_crit : ℝ, 1 < r_crit ∧ r_crit < 2 ∧ kpFreeEnergy 5 α r_crit = 0) := by
  have hsf2_3 : sF2P 3 = 1 := by unfold sF2P; norm_num [show ((3 : ℝ) + 1) / ((3 : ℝ) - 1) = 2 by norm_num, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hss3 := sSingP_lt_sStar (by decide : Nat.Prime 3) (by decide) one_pos le_rfl (by unfold kirchhoffLamP; norm_num)
  have hsf2_5_lt_s5 : sF2P 5 < s5 := by
    have hsf2_eq : (2 : ℝ) ^ (sF2P 5) = 3 / 2 := by rw [two_rpow_sF2P (by decide : Nat.Prime 5)]; norm_num
    have hsf2_lt1 : sF2P 5 < 1 := by rw [sF2P, div_lt_one (Real.log_pos (by norm_num))]; exact Real.log_lt_log (by norm_num) (by norm_num)
    have h47 : (4 / 7 : ℝ) < sF2P 5 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (by
      rw [hsf2_eq]; by_contra hge; push Not at hge
      have h7 := pow_le_pow_left₀ (by norm_num) hge 7
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (4 / 7 : ℝ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h7; norm_num at h7)
    have hlam_gt1 : 1 < kirchhoffLamP 5 (sF2P 5) := by
      unfold kirchhoffLamP; rw [hsf2_eq]; norm_num
      have h5 : (5 : ℝ) / 2 < (5 : ℝ) ^ (4 / 7 : ℝ) := by
        by_contra hge; push Not at hge
        have h7 := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hge 7
        rw [← Real.rpow_natCast ((5 : ℝ) ^ (4 / 7 : ℝ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)] at h7; norm_num at h7
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 5), Real.rpow_one]
      linarith [h5.trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 5) h47)]
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq, hs5_root] at hlam_gt1; linarith
    · linarith [kirchhoffLamP_lt_one_between (by decide : Nat.Prime 5) hs5_0 hlt hsf2_lt1 hs5_root.le (by unfold kirchhoffLamP; norm_num)]
  have hss5 := sSingP_lt_sStar (by decide : Nat.Prime 5) (by decide) hs5_0 hs5_1.le hs5_root
  refine ⟨fun α h1 h2 => ?_, ⟨hsf2_5_lt_s5, fun α h1 h2 => ?_⟩⟩
  · obtain ⟨r, hr1, hr0, _, _, _, hr2⟩ := (open_strip_rcrit_bifurcation (by decide) (by decide) hkp3 hr3).2.2 α (hss3.trans h1) h2
    exact ⟨r, hr1, hr2.mpr (by linarith [hsf2_3]), hr0⟩
  · obtain ⟨r, hr1, hr0, _, _, _, hr2⟩ := (open_strip_rcrit_bifurcation (by decide) (by decide) hkp5 hr5).2.2 α (hss5.trans h1) h2
    exact ⟨r, hr1, hr2.mpr (hsf2_5_lt_s5.trans h1), hr0⟩

/-! ## 3. Theorem 3: Weighted Hölder `L^q` Lower Bound & `p = 3, α = 1` No-Go -/

private lemma moment_pos_of_mean_one {ι : Type*} {S : Finset ι} {w H : ι → ℝ} {t : ℝ}
    (hw_nn : ∀ x ∈ S, 0 ≤ w x) (hH_nn : ∀ x ∈ S, 0 ≤ H x) (hH_sum : ∑ x ∈ S, w x * H x = 1) (_ht : 0 < t) :
    0 < ∑ x ∈ S, w x * (H x) ^ t := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun x hx => mul_nonneg (hw_nn x hx) (Real.rpow_nonneg (hH_nn x hx) t)) fun hz => ?_
  have h0 : ∑ x ∈ S, w x * H x = 0 := Finset.sum_eq_zero fun x hx => by
    rcases mul_eq_zero.mp (le_antisymm (hz ▸ Finset.single_le_sum (fun y hy => mul_nonneg (hw_nn y hy) (Real.rpow_nonneg (hH_nn y hy) t)) hx)
      (mul_nonneg (hw_nn x hx) (Real.rpow_nonneg (hH_nn x hx) t))) with h1 | h2
    · simp [h1]
    · rw [show H x = 0 by by_contra hne; exact h2.not_gt (Real.rpow_pos_of_pos (lt_of_le_of_ne (hH_nn x hx) (Ne.symm hne)) t), mul_zero]
  linarith

/-- **Weighted Hölder Lower Bound:** For `E[H] = 1`, `H ≥ 0`, `0 < q < 1 < r`,
`E[H^r]^{-(1 - q) / (r - 1)} ≤ E[H^q]`. -/
theorem holder_lq_ge_lr_neg_pow {ι : Type*} (S : Finset ι) (w H : ι → ℝ) {q r : ℝ}
    (hw_nn : ∀ x ∈ S, 0 ≤ w x) (_hw_sum : ∑ x ∈ S, w x = 1)
    (hH_nn : ∀ x ∈ S, 0 ≤ H x) (hH_sum : ∑ x ∈ S, w x * H x = 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hr1 : 1 < r) :
    (∑ x ∈ S, w x * (H x) ^ r) ^ (-((1 - q) / (r - 1))) ≤ ∑ x ∈ S, w x * (H x) ^ q := by
  set θ : ℝ := (r - 1) / (r - q); have hrq : 0 < r - q := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) hrq; have h1θ0 : 0 < 1 - θ := by dsimp [θ]; rw [sub_pos, div_lt_one hrq]; linarith
  set A := ∑ x ∈ S, w x * (H x) ^ q; set B := ∑ x ∈ S, w x * (H x) ^ r
  have hA_pos := moment_pos_of_mean_one hw_nn hH_nn hH_sum hq0
  have hB_pos := moment_pos_of_mean_one hw_nn hH_nn hH_sum (by linarith : 0 < r)
  have hholder : 1 ≤ A ^ θ * B ^ (1 - θ) := by
    have hs := Finset.sum_le_sum fun x hx => show w x * H x / (A ^ θ * B ^ (1 - θ)) ≤
        θ * (w x * (H x) ^ q / A) + (1 - θ) * (w x * (H x) ^ r / B) by
      have ham := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ0.le
        (div_nonneg (Real.rpow_nonneg (hH_nn x hx) q) hA_pos.le) (div_nonneg (Real.rpow_nonneg (hH_nn x hx) r) hB_pos.le) (by ring)
      rw [Real.div_rpow (Real.rpow_nonneg (hH_nn x hx) q) hA_pos.le, Real.div_rpow (Real.rpow_nonneg (hH_nn x hx) r) hB_pos.le,
          ← Real.rpow_mul (hH_nn x hx), ← Real.rpow_mul (hH_nn x hx), div_mul_div_comm] at ham
      have hcomb : (H x) ^ (q * θ) * (H x) ^ (r * (1 - θ)) = H x := by
        by_cases h0 : H x = 0; · rw [h0, Real.zero_rpow (by positivity), zero_mul]
        · rw [← Real.rpow_add (lt_of_le_of_ne (hH_nn x hx) (Ne.symm h0)), show q * θ + r * (1 - θ) = 1 by dsimp [θ]; field_simp [hrq.ne']; ring, Real.rpow_one]
      rw [hcomb] at ham
      have hm := mul_le_mul_of_nonneg_left ham (hw_nn x hx)
      calc w x * H x / (A ^ θ * B ^ (1 - θ)) = w x * (H x / (A ^ θ * B ^ (1 - θ))) := by ring
        _ ≤ w x * (θ * ((H x) ^ q / A) + (1 - θ) * ((H x) ^ r / B)) := hm
        _ = θ * (w x * (H x) ^ q / A) + (1 - θ) * (w x * (H x) ^ r / B) := by ring
    rw [← Finset.sum_div, hH_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_div, ← Finset.sum_div, div_self hA_pos.ne', div_self hB_pos.ne', mul_one, mul_one, add_sub_cancel] at hs
    exact (div_le_one (mul_pos (Real.rpow_pos_of_pos hA_pos θ) (Real.rpow_pos_of_pos hB_pos (1 - θ)))).mp hs
  have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hholder (inv_nonneg.mpr hθ0.le)
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hB_pos.le _),
      ← Real.rpow_mul hA_pos.le, mul_inv_cancel₀ hθ0.ne', Real.rpow_one,
      ← Real.rpow_mul hB_pos.le, show (1 - θ) * θ⁻¹ = (1 - q) / (r - 1) by
        dsimp only [θ]; field_simp [hrq.ne', (by linarith : r - 1 ≠ 0)]; ring] at hpow
  rw [Real.rpow_neg hB_pos.le, inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hB_pos _)]; exact hpow

/-- **Theorem 3 (`holder_lq_lower_bound_and_p3_a1_nogo`, `SB #689`):** -/
theorem holder_lq_lower_bound_and_p3_a1_nogo :
    (∀ {ι : Type*} (S : Finset ι) (w H : ι → ℝ) {q r : ℝ},
      (∀ x ∈ S, 0 ≤ w x) → ∑ x ∈ S, w x = 1 → (∀ x ∈ S, 0 ≤ H x) → ∑ x ∈ S, w x * H x = 1 →
      0 < q → q < 1 → 1 < r →
      (∑ x ∈ S, w x * (H x) ^ r) ^ (-((1 - q) / (r - 1))) ≤ ∑ x ∈ S, w x * (H x) ^ q) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ {q : ℝ}, 0 < q → q < 1 → ∀ M : ℕ,
      C ^ (-2 * (1 - q)) ≤ (1 / ((coprimeModP 3 (1 + M)).card : ℝ)) *
        ∑ u ∈ coprimeModP 3 (1 + M), (normalizedSyracuseDensity 3 c 1 M u) ^ q) := by
  refine ⟨fun S w H _ _ hw1 hws hH1 hHs hq0 hq1 hr1 => holder_lq_ge_lr_neg_pow S w H hw1 hws hH1 hHs hq0 hq1 hr1, ?_⟩
  obtain ⟨C32, hC32_pos, hlp⟩ := kirchhoffWeight_all_c_lp_uniform_bound (p := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨(3 / 2 : ℝ) ^ (3 / 2 : ℝ) * C32, by positivity, fun {c} hc {q} hq0 hq1 M => ?_⟩
  set S := coprimeModP 3 (1 + M)
  have hS_ne : S.Nonempty := ⟨1, coprimeModP_mem_iff.mpr ⟨one_lt_pow₀ (by decide) (by omega), by norm_num⟩⟩
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
  have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  have hH_nn : ∀ u ∈ S, 0 ≤ normalizedSyracuseDensity 3 c 1 M u := fun u _ => by
    unfold normalizedSyracuseDensity; rw [hlam1, one_pow, div_one]
    have hnn_i : ∀ m s : ℕ, 0 ≤ klLiftIter 3 c 1 1 (fun _ => 1) m s := fun m => by
      induction m with
      | zero => intro _; norm_num [klLiftIter]
      | succ m ih =>
          intro s; change 0 ≤ klCycleSum 3 c (1 + m + 1) 1 (klLiftIter 3 c 1 1 (fun _ => 1) m) s
          rw [klCycleSum_eq_sum_klMatrixCoeff, show 1 + m + 1 - 1 = 1 + m by omega]
          exact Finset.sum_nonneg fun t _ => mul_nonneg (klMatrixCoeff_nonneg (by decide : Nat.Prime 3) one_pos s t) (ih t)
    exact hnn_i M u
  have hH_sum : ∑ u ∈ S, (1 / (S.card : ℝ)) * normalizedSyracuseDensity 3 c 1 M u = 1 := by
    rw [← Finset.mul_sum, normalizedSyracuseDensity_avg_eq_one (by decide : Nat.Prime 3) (by decide) hc one_pos (M := M)]
    change (1 / (S.card : ℝ)) * (S.card : ℝ) = 1; field_simp [hcard_pos.ne']
  have h32_le : ∑ u ∈ S, (1 / (S.card : ℝ)) * (normalizedSyracuseDensity 3 c 1 M u) ^ (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * C32 := by
    rw [← Finset.mul_sum]
    have h1 : ∑ u ∈ S, (normalizedSyracuseDensity 3 c 1 M u) ^ (3 / 2 : ℝ) ≤
        (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * ∑ u ∈ S, (kirchhoffWeight c (1 + M) u) ^ (3 / 2 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu => ?_
      have hhi := (p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight hc M u hu).2
      have hkw_nn : 0 ≤ kirchhoffWeight c (1 + M) u := by linarith [hhi, hH_nn u hu]
      exact (Real.rpow_le_rpow (hH_nn u hu) hhi (by norm_num)).trans_eq (Real.mul_rpow (by norm_num) hkw_nn)
    have hcm : (1 / (S.card : ℝ)) * ∑ u ∈ S, (kirchhoffWeight c (1 + M) u) ^ (3 / 2 : ℝ) ≤ C32 := by
      have hset : S = SeedInvariantBackwardTree.coprimeClasses (1 + M) := by
        ext x; simp [S, coprimeModP, SeedInvariantBackwardTree.coprimeClasses]
      simpa [hset, ModThreePowMartingaleOrthogonalityAndSingularityCore.coprimeMean,
        div_eq_mul_inv, mul_comm] using hlp (c := c) (r := 1 + M) (by omega) (by omega)
    calc (1 / (S.card : ℝ)) * ∑ u ∈ S, (normalizedSyracuseDensity 3 c 1 M u) ^ (3 / 2 : ℝ)
        ≤ (1 / (S.card : ℝ)) * ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) * ∑ u ∈ S, (kirchhoffWeight c (1 + M) u) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * ((1 / (S.card : ℝ)) * ∑ u ∈ S, (kirchhoffWeight c (1 + M) u) ^ (3 / 2 : ℝ)) := by ring
      _ ≤ (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * C32 := mul_le_mul_of_nonneg_left hcm (by positivity)
  have hhold := holder_lq_ge_lr_neg_pow S (fun _ => 1 / (S.card : ℝ)) (normalizedSyracuseDensity 3 c 1 M)
    (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne'])
    hH_nn hH_sum hq0 hq1 (by norm_num : (1 : ℝ) < 3 / 2)
  have hB_pos := moment_pos_of_mean_one (fun _ _ => by positivity) hH_nn hH_sum (by norm_num : (0 : ℝ) < 3 / 2)
  have hmono : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) * C32) ^ (-2 * (1 - q)) ≤
      (∑ u ∈ S, (1 / (S.card : ℝ)) * (normalizedSyracuseDensity 3 c 1 M u) ^ (3 / 2 : ℝ)) ^ (-((1 - q) / ((3 / 2 : ℝ) - 1))) := by
    rw [show -((1 - q) / ((3 / 2 : ℝ) - 1)) = -2 * (1 - q) by ring]
    exact Real.rpow_le_rpow_of_nonpos hB_pos h32_le (by linarith)
  rw [Finset.mul_sum]; exact hmono.trans hhold

/-! ## 4. Theorem 4: Fixed-`k` Rank-1 Odometer Column `q`-Sum Disjointness -/

/-- **Theorem 4 (`fixed_k_odometer_col_qsum_liminf_ge_exp_kf`, `SB #689`):** -/
theorem fixed_k_odometer_col_qsum_liminf_ge_exp_kf {p k : ℕ} {α q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hq0 : 0 < q) (_hq1 : q ≤ 1) (_hk : 1 ≤ k) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m_in : ℕ, M₀ ≤ m_in →
      ∃ w ∈ Finset.range (p ^ m_in), Real.exp ((k : ℝ) * kpFreeEnergy p α q) - ε ≤ odoColQSum p α q m_in k w := by
  intro ε hε; obtain ⟨hQ0, hQ1⟩ := qOdo_pos_lt_one hp hα
  have hQq0 := Real.rpow_pos_of_pos hQ0 q; have hQq1 := Real.rpow_lt_one hQ0.le hQ1 hq0
  have hlim : Tendsto (fun Δ : ℕ => (1 - ((qOdo p α) ^ q) ^ Δ) ^ k * Real.exp ((k : ℝ) * kpFreeEnergy p α q))
      atTop (𝓝 (Real.exp ((k : ℝ) * kpFreeEnergy p α q))) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hQq0.le hQq1)).pow k).mul_const _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds (by linarith : Real.exp _ - ε < Real.exp _)))
  set Δ := max N 1; have hΔ_bd := (hN Δ (le_max_left _ _)).le
  let stepSet := Finset.Icc 1 (p - 1) ×ˢ Finset.range Δ
  obtain ⟨M₀, hM₀⟩ := exists_disjoint_odoFollow_w (p := p) (k := k) (Δ := Δ) hp hp_odd hord2
  refine ⟨max M₀ Δ, fun m_in hm => ?_⟩
  have hm_ge_Δ : Δ ≤ m_in := le_trans (le_max_right _ _) hm
  obtain ⟨w, hw_rng, hinj⟩ := hM₀ m_in (le_trans (le_max_left _ _) hm)
  have hw_lt := Finset.mem_range.mp hw_rng
  let pathWt : List (ℕ × ℕ) → ℝ := fun pth => (pth.map fun s => (qOdo p α) ^ s.2 * rank1Weight p α s.1).prod
  have hstep_nn : ∀ m u s, 0 ≤ odoStepKernel p α m u s := fun _ _ _ => mul_nonneg
    (inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ hQ0.le hQ1.le)))
    (Finset.sum_nonneg fun _ _ => by split_ifs; exact mul_nonneg (pow_nonneg hQ0.le _) (rank1Weight_nonneg hα _); exact le_rfl)
  have hker_nn : ∀ j u, 0 ≤ odoIterKernel p α m_in j u w := fun j => by
    induction j with | zero => intro _; unfold odoIterKernel; split_ifs <;> norm_num | succ _ ih =>
      intro _; unfold odoIterKernel; exact Finset.sum_nonneg fun s _ => mul_nonneg (hstep_nn _ _ _) (ih s)
  have hwt_nn : ∀ pth, 0 ≤ pathWt pth := fun pth => by
    induction pth with | nil => norm_num [pathWt] | cons s _ ih =>
      exact mul_nonneg (mul_nonneg (pow_nonneg hQ0.le _) (rank1Weight_nonneg hα s.1)) ih
  have hker_ge : ∀ j ≤ k, ∀ pth ∈ odoPathsOf stepSet j, pathWt pth ≤ odoIterKernel p α m_in j (odoFollow p m_in w pth) w := by
    intro j hj; induction j with
    | zero => intro pth hpth; rw [mem_odoPathsOf] at hpth; cases pth with | nil => simp [pathWt, odoIterKernel, odoFollow] | cons _ _ => simp at hpth
    | succ j ih =>
        intro pth hpth; rw [mem_odoPathsOf] at hpth; cases pth with | nil => simp at hpth | cons s rest =>
        have hr_mem := (mem_odoPathsOf stepSet j rest).mpr ⟨by simp at hpth; omega, fun x hx => hpth.2 x (by simp [hx])⟩
        have hlt_r := odoFollow_lt_pow hp hw_lt rest
        rw [((mem_odoPathsOf stepSet j rest).mp hr_mem).1] at hlt_r
        have hex := odoGMap_exists_preimage (M := m_in + j + 1) hp hp_odd hord2 (by omega)
          (Finset.mem_product.mp (hpth.2 s (by simp))).1 (by simpa using hlt_r)
        have hsp := Classical.choose_spec hex
        have hlt_m : s.2 < p ^ (m_in + j + 1) := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_product.mp (hpth.2 s (by simp))).2)
          (le_trans hm_ge_Δ (le_trans (Nat.le_add_right m_in (j + 1)) (by rw [show m_in + (j + 1) = m_in + j + 1 by omega]; exact (Nat.lt_pow_self hp.one_lt).le)))
        have hinv_ge : (1 : ℝ) ≤ (1 - (qOdo p α) ^ (p ^ (m_in + j + 1)))⁻¹ :=
          (one_le_inv₀ (sub_pos.mpr (pow_lt_one₀ hQ0.le hQ1 (pow_pos hp.pos _).ne'))).mpr (by linarith [pow_pos hQ0 (p ^ (m_in + j + 1))])
        have hstep_ge : (qOdo p α) ^ s.2 * rank1Weight p α s.1 ≤
            odoStepKernel p α (m_in + j) (odoFollow p m_in w (s :: rest)) (odoFollow p m_in w rest) := by
          unfold odoStepKernel
          have hsng := Finset.single_le_sum (f := fun m =>
            if (odoFollow p m_in w (s :: rest) + m) % p ^ (m_in + j + 1) % p ≠ 0 ∧
              odoGMap p (m_in + j + 1) ((odoFollow p m_in w (s :: rest) + m) % p ^ (m_in + j + 1)) = odoFollow p m_in w rest
            then (qOdo p α) ^ m * rank1Weight p α (odoR0 p ((odoFollow p m_in w (s :: rest) + m) % p ^ (m_in + j + 1))) else 0)
            (fun _ _ => by split_ifs; exact mul_nonneg (pow_nonneg hQ0.le _) (rank1Weight_nonneg hα _); exact le_rfl) (Finset.mem_range.mpr hlt_m)
          have hu_add : (odoFollow p m_in w (s :: rest) + s.2) % p ^ (m_in + j + 1) = Classical.choose hex := by
            have hl : rest.length + 1 = j + 1 := by simp [((mem_odoPathsOf _ _ _).mp hr_mem).1]
            rw [odoFollow]; simp only [hl, ← Nat.add_assoc]
            rw [dite_eq_left hex]; exact odoStep_shift_back_add (m := s.2) hsp.1
          rw [hu_add, ite_eq_left ⟨hsp.2.1, hsp.2.2.2⟩, hsp.2.2.1] at hsng
          have hwt_s_nn : 0 ≤ (qOdo p α) ^ s.2 * rank1Weight p α s.1 := mul_nonneg (pow_nonneg hQ0.le s.2) (rank1Weight_nonneg hα s.1)
          have h1le : (qOdo p α) ^ s.2 * rank1Weight p α s.1 ≤
              (1 - (qOdo p α) ^ (p ^ (m_in + j + 1)))⁻¹ * ((qOdo p α) ^ s.2 * rank1Weight p α s.1) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv_ge hwt_s_nn
          exact h1le.trans (mul_le_mul_of_nonneg_left hsng (by linarith))
        have hcol_ge : odoStepKernel p α (m_in + j) (odoFollow p m_in w (s :: rest)) (odoFollow p m_in w rest) *
            odoIterKernel p α m_in j (odoFollow p m_in w rest) w ≤
            odoIterKernel p α m_in (j + 1) (odoFollow p m_in w (s :: rest)) w :=
          Finset.single_le_sum (f := fun u => odoStepKernel p α (m_in + j) (odoFollow p m_in w (s :: rest)) u *
            odoIterKernel p α m_in j u w) (fun u _ => mul_nonneg (hstep_nn _ _ u) (hker_nn j u)) (Finset.mem_range.mpr hlt_r)
        exact (mul_le_mul hstep_ge (ih (by omega) rest hr_mem) (hwt_nn rest)
          (le_trans (mul_nonneg (pow_nonneg hQ0.le _) (rank1Weight_nonneg hα _)) hstep_ge)).trans hcol_ge
  have hsum_path : ∀ m : ℕ, ∑ pth ∈ odoPathsOf stepSet m, (pathWt pth) ^ q =
      (∑ s ∈ stepSet, ((qOdo p α) ^ s.2 * rank1Weight p α s.1) ^ q) ^ m := fun m => by
    induction m with
    | zero => simp [odoPathsOf, pathWt]
    | succ k' ih =>
        simp only [odoPathsOf]; rw [Finset.sum_image (fun x _ y _ h => by
          cases x; cases y; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2), Finset.sum_product]
        have hfac : ∀ s ∈ stepSet, ∑ r ∈ odoPathsOf stepSet k', (pathWt (s :: r)) ^ q =
            ((qOdo p α) ^ s.2 * rank1Weight p α s.1) ^ q * ∑ r ∈ odoPathsOf stepSet k', (pathWt r) ^ q := fun s _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ =>
            Real.mul_rpow (mul_nonneg (pow_nonneg hQ0.le _) (rank1Weight_nonneg hα s.1)) (hwt_nn r)
        rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, ih, pow_succ']
  have h1step_eq : ∑ s ∈ stepSet, ((qOdo p α) ^ s.2 * rank1Weight p α s.1) ^ q =
      (1 - ((qOdo p α) ^ q) ^ Δ) * ((p : ℝ) * Real.exp (kpFreeEnergy p α q)) := by
    have hsum_w : ∑ r₀ ∈ Finset.Icc 1 (p - 1), (rank1Weight p α r₀) ^ q = (p : ℝ) * (1 - (qOdo p α) ^ q) * Real.exp (kpFreeEnergy p α q) := by
      rw [(lam_ratio_eq_exp_kpFreeEnergy_eq_odo_sum hp hp_odd hα hq0).2]
      field_simp [(by exact_mod_cast hp.pos.ne' : (p : ℝ) ≠ 0), (sub_pos.mpr hQq1).ne']
    simp only [stepSet]; rw [Finset.sum_product]
    have hrew : ∀ r₀ ∈ Finset.Icc 1 (p - 1), ∑ m ∈ Finset.range Δ, ((qOdo p α) ^ m * rank1Weight p α r₀) ^ q =
        (rank1Weight p α r₀) ^ q * ∑ m ∈ Finset.range Δ, ((qOdo p α) ^ q) ^ m := fun r₀ _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Real.mul_rpow (pow_nonneg hQ0.le _) (rank1Weight_nonneg hα r₀), ← Real.rpow_natCast (qOdo p α),
          ← Real.rpow_mul hQ0.le, mul_comm (m : ℝ) q, Real.rpow_mul hQ0.le, Real.rpow_natCast, mul_comm]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, geom_sum_eq hQq1.ne, hsum_w]; field_simp [sub_ne_zero.mpr hQq1.ne]; ring
  have hsub_u : (odoPathsOf stepSet k).image (odoFollow p m_in w) ⊆ Finset.range (p ^ (m_in + k)) := fun u hu => by
    rcases Finset.mem_image.mp hu with ⟨pth, hpth, rfl⟩
    have hl := ((mem_odoPathsOf stepSet k pth).mp hpth).1
    exact Finset.mem_range.mpr (by rw [← hl]; exact odoFollow_lt_pow hp hw_lt pth)
  have hcol_ge : (1 - ((qOdo p α) ^ q) ^ Δ) ^ k * Real.exp ((k : ℝ) * kpFreeEnergy p α q) ≤ odoColQSum p α q m_in k w := by
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
    calc (1 - ((qOdo p α) ^ q) ^ Δ) ^ k * Real.exp ((k : ℝ) * kpFreeEnergy p α q)
        = ((p : ℝ) ^ k)⁻¹ * ((1 - ((qOdo p α) ^ q) ^ Δ) * ((p : ℝ) * Real.exp (kpFreeEnergy p α q))) ^ k := by
            rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; field_simp [hp_pos.ne']
      _ = ((p : ℝ) ^ k)⁻¹ * ∑ pth ∈ odoPathsOf stepSet k, (pathWt pth) ^ q := by rw [← h1step_eq, ← hsum_path k]
      _ ≤ odoColQSum p α q m_in k w := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun pth hpth => Real.rpow_le_rpow (hwt_nn pth) (hker_ge k le_rfl pth hpth) hq0.le).trans
              ((Finset.sum_image hinj).symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun u _ _ => Real.rpow_nonneg (hker_nn k u) q)))
            (inv_nonneg.mpr hp_pos.le)
  exact ⟨w, hw_rng, hΔ_bd.trans hcol_ge⟩

/-! ## 5. Principal Declaration (`SB #689`) -/

/-- **Principal Declaration (`SB #689`: `krasikov_open_strip_moments_and_sub_unit_nogo_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`) bundle integrating all four `DE-0519` Side-A theorems. -/
theorem krasikov_open_strip_moments_and_sub_unit_nogo_core :
    (∀ {p : ℕ} {α s : ℝ}, p.Prime → p % 2 = 1 → 0 < α → 0 < s →
      kirchhoffLamP p (α * s) / (kirchhoffLamP p α) ^ s = Real.exp (kpFreeEnergy p α s) ∧
      Real.exp (kpFreeEnergy p α s) =
        (1 / ((p : ℝ) * (1 - (qOdo p α) ^ s))) * ∑ r₀ ∈ Finset.Icc 1 (p - 1), (rank1Weight p α r₀) ^ s) ∧
    (∀ {p : ℕ} {α_kp : ℝ}, p.Prime → p % 2 = 1 → 0 < α_kp → kpDerivP p α_kp = 0 →
      (∀ α : ℝ, 0 < α → α < α_kp → ∀ q : ℝ, 0 < q → q < 1 → 0 < kpFreeEnergy p α q) ∧
      (∀ α : ℝ, 0 < α → α ≤ sSingP p → ∀ s : ℝ, 1 < s → kpFreeEnergy p α s < 0) ∧
      (∀ α : ℝ, sSingP p < α → α < α_kp →
        ∃ r_crit : ℝ, 1 < r_crit ∧ kpFreeEnergy p α r_crit = 0 ∧
          (∀ r : ℝ, 1 < r → r < r_crit → kpFreeEnergy p α r < 0) ∧
          (∀ r : ℝ, r_crit < r → 0 < kpFreeEnergy p α r) ∧
          (∀ r : ℝ, 1 < r → kpFreeEnergy p α r = 0 → r = r_crit) ∧ (r_crit < 2 ↔ sF2P p < α))) ∧
    ((∀ {ι : Type*} (S : Finset ι) (w H : ι → ℝ) {q r : ℝ},
      (∀ x ∈ S, 0 ≤ w x) → ∑ x ∈ S, w x = 1 → (∀ x ∈ S, 0 ≤ H x) → ∑ x ∈ S, w x * H x = 1 →
      0 < q → q < 1 → 1 < r →
      (∑ x ∈ S, w x * (H x) ^ r) ^ (-((1 - q) / (r - 1))) ≤ ∑ x ∈ S, w x * (H x) ^ q) ∧
     (∃ C : ℝ, 0 < C ∧ ∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ {q : ℝ}, 0 < q → q < 1 → ∀ M : ℕ,
      C ^ (-2 * (1 - q)) ≤ (1 / ((coprimeModP 3 (1 + M)).card : ℝ)) *
        ∑ u ∈ coprimeModP 3 (1 + M), (normalizedSyracuseDensity 3 c 1 M u) ^ q)) ∧
    (∀ {p k : ℕ} {α q : ℝ}, p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      0 < α → 0 < q → q ≤ 1 → 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m_in : ℕ, M₀ ≤ m_in →
        ∃ w ∈ Finset.range (p ^ m_in), Real.exp ((k : ℝ) * kpFreeEnergy p α q) - ε ≤ odoColQSum p α q m_in k w) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hp ho hα hs => lam_ratio_eq_exp_kpFreeEnergy_eq_odo_sum hp ho hα hs,
   fun hp ho hkp hrt => open_strip_rcrit_bifurcation hp ho hkp hrt,
   holder_lq_lower_bound_and_p3_a1_nogo,
   fun hp ho hord hα hq0 hq1 hk ε hε => fixed_k_odometer_col_qsum_liminf_ge_exp_kf hp ho hord hα hq0 hq1 hk ε hε,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.KrasikovOpenStripMomentsAndSubUnitNoGoCore

-- APAF Bioinformatics | KrasikovOpenStripMomentsAndSubUnitNoGoCore.lean | Approved | 2026-12-27
