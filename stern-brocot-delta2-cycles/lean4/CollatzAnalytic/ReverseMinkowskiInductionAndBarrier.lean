/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ReverseMinkowskiOperatorBase

/-!
# Universal Reverse-Minkowski Sub-Eigenvector Induction & `DE-0578` Strict Barrier (`SB #727` Base 2)

Unconditional, non-closing Category `L-B` module (`collatz_conjecture_closed = false`,
`wall3_q1_closed = false`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides, zero direct `#613`/`#614`/`#689` legacy hub imports, zero `MeasureTheory`):

1. `rm_subeig_induction_neg_moment`: universal finite-`β > 0` induction yielding
   `Z_{k-1+n}(β) ≤ C λ^{-β n}` and `limsup log Z_M(β) / (M log p) ≤ -β log_p λ`.
2. `rm_subeig_induction_inf`: universal `β = ∞` induction yielding
   `λ ≤ feketeKrasikovFloor p α` and `α_max ≤ 1 - log_p λ`.
3. `rm_operator_strict_barrier` (and `rm_operator_strict_barrier_inf`): universal
   machine-checked `DE-0578` strict barrier proving no positive vector can satisfy
   `w ≤ T_{k,β} w` everywhere on `R_k` for any odd prime `p ≥ 3`, `p ∤ c`, `k ≥ 1`, `α > 0`,
   and `β ∈ (0, +∞]`.
-/

namespace CollatzAnalytic.ReverseMinkowskiInductionAndBarrier

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase
open CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsCore
open CollatzAnalytic.KrasikovSubexpMinToQ1Bridge
open CollatzAnalytic.ReverseMinkowskiOperatorBase

/-! ## 1. Universal Sub-Eigenvector Induction (`β > 0` and `β = ∞`) -/

private lemma rmLiftIter_subeig_step_neg {p k : ℕ} {c : ℤ} {α β lam : ℝ} {w : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hα : 0 < α) (hβ : 0 < β) (_hlam : 0 < lam)
    (hw_pos : ∀ r ∈ coprimeModP p k, 0 < w r)
    (hlift_pos : ∀ s ∈ coprimeModP p (k + 1), 0 < rmLiftOp p c k α w s)
    (hsub : ∀ r ∈ coprimeModP p k, lam * w r ≤ rmOp p c k α β w r) :
    ∀ n : ℕ,
      (∀ r ∈ coprimeModP p (k + n), 0 < rmLiftIter p c k α w n r) ∧
      (∀ s ∈ coprimeModP p (k + n + 1), 0 < rmLiftIter p c k α w (n + 1) s) ∧
      (∀ r ∈ coprimeModP p (k + n), lam * rmLiftIter p c k α w n r ≤
        rmOp p c (k + n) α β (rmLiftIter p c k α w n) r) := by
  intro n; induction n with
  | zero => exact ⟨by simpa [rmLiftIter] using hw_pos, by simpa [rmLiftIter] using hlift_pos, by simpa [rmLiftIter] using hsub⟩
  | succ n ih =>
      obtain ⟨_, hpos1, hsub_n⟩ := ih
      have hpos2 : ∀ s ∈ coprimeModP p (k + (n + 1) + 1), 0 < rmLiftIter p c k α w (n + 2) s := fun s hs =>
        rmLiftOp_pos_of_lower_pos hp hp_odd (by omega) hα hpos1 hs
      refine ⟨hpos1, hpos2, fun s hs => ?_⟩
      calc lam * rmLiftIter p c k α w (n + 1) s
          = rmLiftOp p c (k + n) α (fun r => lam * rmLiftIter p c k α w n r) s := by rw [rmLiftOp_const_mul]; rfl
        _ ≤ rmLiftOp p c (k + n) α (rmOp p c (k + n) α β (rmLiftIter p c k α w n)) s :=
              rmLiftOp_mono hp hα hsub_n s
        _ ≤ rmOp p c (k + n + 1) α β (rmLiftOp p c (k + n) α (rmLiftIter p c k α w n)) s :=
              rmLiftOp_rmOp_le_rmOp_rmLiftOp hp hp_odd (by omega) hα hβ hpos1 hs

private lemma rmLiftIter_subeig_step_inf {p k : ℕ} {c : ℤ} {α lam : ℝ} {w : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hα : 0 < α)
    (hsub : ∀ r ∈ coprimeModP p k, lam * w r ≤ rmOpInf p c k α w r) :
    ∀ n : ℕ, ∀ r ∈ coprimeModP p (k + n),
      lam * rmLiftIter p c k α w n r ≤ rmOpInf p c (k + n) α (rmLiftIter p c k α w n) r := by
  intro n; induction n with
  | zero => simpa [rmLiftIter] using hsub
  | succ n ih =>
      intro s hs
      calc lam * rmLiftIter p c k α w (n + 1) s
          = rmLiftOp p c (k + n) α (fun r => lam * rmLiftIter p c k α w n r) s := by rw [rmLiftOp_const_mul]; rfl
        _ ≤ rmLiftOp p c (k + n) α (rmOpInf p c (k + n) α (rmLiftIter p c k α w n)) s :=
              rmLiftOp_mono hp hα ih s
        _ ≤ rmOpInf p c (k + n + 1) α (rmLiftOp p c (k + n) α (rmLiftIter p c k α w n)) s :=
              rmLiftOp_rmOpInf_le_rmOpInf_rmLiftOp hp hp_odd (by omega) hα hs

/-- **Universal Finite-`β` Reverse-Minkowski Sub-Eigenvector Induction.** -/
theorem rm_subeig_induction_neg_moment {p k : ℕ} {c : ℤ} {α β lam : ℝ} {w : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 1 ≤ k) (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam)
    (hw_pos : ∀ r ∈ coprimeModP p k, 0 < w r)
    (hlift_pos : ∀ s ∈ coprimeModP p (k + 1), 0 < rmLiftOp p c k α w s)
    (hstat_pos : ∀ r ∈ coprimeModP p k, 0 < statSyracuseDensity p c α (k - 1) r)
    (hsub : ∀ r ∈ coprimeModP p k, lam * w r ≤ rmOp p c k α β w r) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, gibbsZ p c α (k - 1 + n) β ≤ C * lam ^ (-β * (n : ℝ))) ∧
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun M : ℕ => Real.log (gibbsZ p c α M β) / ((M : ℝ) * Real.log (p : Real))) ∧
    Filter.limsup (fun M : ℕ => Real.log (gibbsZ p c α M β) / ((M : ℝ) * Real.log (p : Real)))
      Filter.atTop ≤ -β * Real.log lam / Real.log (p : Real) := by
  have hne := coprimeModP_nonempty hp hk
  have hstep := rmLiftIter_subeig_step_neg hp hp_odd hk hα hβ hlam hw_pos hlift_pos hsub
  set m₀ : ℝ := (coprimeModP p k).inf' hne (fun r => statSyracuseDensity p c α (k - 1) r / w r)
  have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hne).mpr fun r hr => div_pos (hstat_pos r hr) (hw_pos r hr)
  have hcomp : ∀ n : ℕ, ∀ r ∈ coprimeModP p (k + n),
      m₀ * rmLiftIter p c k α w n r ≤ statSyracuseDensity p c α (k - 1 + n) r := by
    intro n; induction n with
    | zero => intro r hr; simp only [rmLiftIter, add_zero]; exact (le_div_iff₀ (hw_pos r hr)).mp (Finset.inf'_le _ hr)
    | succ n ih =>
        intro s hs
        rw [show k - 1 + (n + 1) = (k - 1 + n) + 1 by omega, ← rmLiftOp_stationary,
            show 1 + (k - 1 + n) = k + n by omega]
        change m₀ * rmLiftOp p c (k + n) α (rmLiftIter p c k α w n) s ≤ _
        rw [← rmLiftOp_const_mul]; exact rmLiftOp_mono hp hα ih s
  let Zw : ℕ → ℝ := fun n =>
    (∑ r ∈ coprimeModP p (k + n), (rmLiftIter p c k α w n r) ^ (-β)) /
      ((coprimeModP p (k + n)).card : ℝ)
  have hZw_pos : ∀ n : ℕ, 0 < Zw n := fun n =>
    div_pos (Finset.sum_pos (fun r hr => Real.rpow_pos_of_pos ((hstep n).1 r hr) _)
      (coprimeModP_nonempty hp (by omega)))
      (by exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ k + n)).card_pos)
  have hZw_step : ∀ n : ℕ, Zw (n + 1) ≤ lam ^ (-β) * Zw n := fun n => by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hcard_pos : (0 : ℝ) < ((coprimeModP p (k + n)).card : ℝ) := by
      exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ k + n)).card_pos
    have hfib : ∀ r ∈ coprimeModP p (k + n),
        (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, (rmLiftIter p c k α w (n + 1) (r + t * p ^ (k + n))) ^ (-β) ≤
          lam ^ (-β) * (rmLiftIter p c k α w n r) ^ (-β) := fun r hr => by
      have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hlam ((hstep n).1 r hr)) ((hstep n).2.2 r hr) (by linarith : -β ≤ 0)
      rw [Real.mul_rpow hlam.le ((hstep n).1 r hr).le] at hpow
      have hpos_avg : 0 < (1 / (p : ℝ)) * ∑ t ∈ Finset.range p,
          (rmLiftIter p c k α w (n + 1) (r + t * p ^ (k + n))) ^ (-β) :=
        mul_pos (one_div_pos.mpr hp_pos) (Finset.sum_pos (fun t ht => Real.rpow_pos_of_pos
          ((hstep n).2.1 _ (mem_fib_coprimeModP hp (by omega) hr ht)) _) (Finset.nonempty_range_iff.mpr hp.ne_zero))
      have hrw : (rmOp p c (k + n) α β (rmLiftIter p c k α w n) r) ^ (-β) =
          (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, (rmLiftIter p c k α w (n + 1) (r + t * p ^ (k + n))) ^ (-β) := by
        have heq_s : (1 / (p : ℝ)) * ∑ t ∈ Finset.range p,
            (rmLiftOp p c (k + n) α (rmLiftIter p c k α w n) (r + t * p ^ (k + n))) ^ (-β) =
          (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, (rmLiftIter p c k α w (n + 1) (r + t * p ^ (k + n))) ^ (-β) := rfl
        dsimp only [rmOp, negPowerMean]
        rw [heq_s, ← Real.rpow_mul hpos_avg.le, show (-1 / β) * (-β) = 1 by field_simp [hβ.ne'], Real.rpow_one]
      rwa [hrw] at hpow
    dsimp only [Zw]
    rw [show k + (n + 1) = (k + n) + 1 by omega, sum_coprimeModP_lift hp (by omega),
        coprimeModP_card_succ_eq hp (by omega : 1 ≤ k + n), div_le_iff₀ (mul_pos hp_pos hcard_pos)]
    have hsum := Finset.sum_le_sum hfib
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum hp_pos.le
    rw [← mul_assoc, mul_one_div_cancel hp_pos.ne', one_mul] at hmul
    exact hmul.trans_eq (by field_simp [hcard_pos.ne'])
  have hZw_pow : ∀ n : ℕ, Zw n ≤ Zw 0 * lam ^ (-β * (n : ℝ)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        calc Zw (n + 1) ≤ lam ^ (-β) * Zw n := hZw_step n
          _ ≤ lam ^ (-β) * (Zw 0 * lam ^ (-β * (n : ℝ))) := mul_le_mul_of_nonneg_left ih (Real.rpow_pos_of_pos hlam _).le
          _ = Zw 0 * lam ^ (-β * ((n + 1 : ℕ) : ℝ)) := by
                rw [show lam ^ (-β) * (Zw 0 * lam ^ (-β * (n : ℝ))) = Zw 0 * (lam ^ (-β) * lam ^ (-β * (n : ℝ))) by ring,
                    ← Real.rpow_add hlam]; congr 2; push_cast; ring
  set C : ℝ := m₀ ^ (-β) * Zw 0
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos hm₀_pos _) (hZw_pos 0)
  have hbound : ∀ n : ℕ, gibbsZ p c α (k - 1 + n) β ≤ C * lam ^ (-β * (n : ℝ)) := fun n => by
    have hle : gibbsZ p c α (k - 1 + n) β ≤ m₀ ^ (-β) * Zw n := by
      unfold gibbsZ; dsimp only [Zw]
      rw [show 1 + (k - 1 + n) = k + n by omega, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
      have h := Real.rpow_le_rpow_of_nonpos (mul_pos hm₀_pos ((hstep n).1 r hr)) (hcomp n r hr) (by linarith : -β ≤ 0)
      rwa [Real.mul_rpow hm₀_pos.le ((hstep n).1 r hr).le] at h
    exact hle.trans ((mul_le_mul_of_nonneg_left (hZw_pow n) (Real.rpow_pos_of_pos hm₀_pos _).le).trans_eq (by dsimp [C]; ring))
  refine ⟨⟨C, hC_pos, hbound⟩, ?_⟩
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlim_rhs : Tendsto (fun M : ℕ => (Real.log C + β * ((k - 1 : ℕ) : ℝ) * Real.log lam) /
      ((M : ℝ) * Real.log (p : Real)) + (-β * Real.log lam / Real.log (p : Real)))
      Filter.atTop (𝓝 (-β * Real.log lam / Real.log (p : Real))) := by
    simpa using (tendsto_const_nhds.div_atTop
      (Tendsto.atTop_mul_const hlogp tendsto_natCast_atTop_atTop)).add tendsto_const_nhds
  have hev : ∀ᶠ M : ℕ in Filter.atTop,
      Real.log (gibbsZ p c α M β) / ((M : ℝ) * Real.log (p : Real)) ≤
        (Real.log C + β * ((k - 1 : ℕ) : ℝ) * Real.log lam) /
          ((M : ℝ) * Real.log (p : Real)) + (-β * Real.log lam / Real.log (p : Real)) := by
    filter_upwards [eventually_ge_atTop (max k 1)] with M hM
    set n := M - (k - 1); have hMn : k - 1 + n = M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hb := hbound n; rw [hMn] at hb
    have hZ_pos : 0 < gibbsZ p c α M β :=
      div_pos (Finset.sum_pos (fun r hr => Real.rpow_pos_of_pos
        (lt_of_lt_of_le (mul_pos hm₀_pos ((hstep n).1 r (by rwa [show k + n = 1 + M by omega])))
          (by have := hcomp n r (by rwa [show k + n = 1 + M by omega]); rwa [hMn] at this)) _)
        (coprimeModP_nonempty hp (by omega)))
        (by exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)).card_pos)
    have hl := Real.log_le_log hZ_pos hb
    rw [Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hlam _).ne', Real.log_rpow hlam] at hl
    have hn_eq : (n : ℝ) = (M : ℝ) - ((k - 1 : ℕ) : ℝ) := by
      have hz : ((k - 1 : ℕ) : ℝ) + (n : ℝ) = (M : ℝ) := by exact_mod_cast hMn
      linarith
    rw [hn_eq] at hl
    refine (div_le_div_of_nonneg_right hl (mul_pos hM_pos hlogp).le).trans_eq ?_
    field_simp [hM_pos.ne', hlogp.ne']; ring
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun M : ℕ => Real.log (gibbsZ p c α M β) / ((M : ℝ) * Real.log (p : Real))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := 0) (by
      filter_upwards [eventually_ge_atTop (max k 1)] with M hM
      refine div_nonneg (Real.log_nonneg ?_) (mul_nonneg (Nat.cast_nonneg _) hlogp.le)
      set n := M - (k - 1); have hMn : k - 1 + n = M := by omega
      have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := by
        exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)).card_pos
      have hj := (statSyracuseDensity_convex_domination_family.2.1 β hβ).map_sum_le
        (t := coprimeModP p (1 + M)) (w := fun _ => ((coprimeModP p (1 + M)).card : ℝ)⁻¹)
        (p := statSyracuseDensity p c α M) (fun _ _ => inv_nonneg.mpr hcard_pos.le)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
        (fun r hr => lt_of_lt_of_le (mul_pos hm₀_pos ((hstep n).1 r (by rwa [show k + n = 1 + M by omega])))
          (by have := hcomp n r (by rwa [show k + n = 1 + M by omega]); rwa [hMn] at this))
      simp only [smul_eq_mul, inv_mul_eq_div] at hj
      rw [← Finset.sum_div, statSyracuseDensity_avg_eq_one hp hp_odd hc hα M,
          div_self hcard_pos.ne', Real.one_rpow] at hj
      unfold gibbsZ; rwa [Finset.sum_div])
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun M : ℕ => Real.log (gibbsZ p c α M β) / ((M : ℝ) * Real.log (p : Real))) := by
    rcases hlim_rhs.isBoundedUnder_le with ⟨b, hb⟩
    refine ⟨b, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hev, Filter.eventually_map.mp hb] with M h1 h2
    exact h1.trans h2
  exact ⟨hbdd_le, (Filter.limsup_le_limsup hev hcob hlim_rhs.isBoundedUnder_le).trans_eq hlim_rhs.limsup_eq⟩

/-- **Universal `β = ∞` Reverse-Minkowski Sub-Eigenvector Induction.** -/
theorem rm_subeig_induction_inf {p k : ℕ} {α lam : ℝ} {w : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hα : 0 < α) (hlam : 0 < lam)
    (hw_pos : ∀ r ∈ coprimeModP p k, 0 < w r)
    (hstat_pos : ∀ r ∈ coprimeModP p k, 0 < statSyracuseDensity p 1 α (k - 1) r)
    (hsub : ∀ r ∈ coprimeModP p k, lam * w r ≤ rmOpInf p 1 k α w r) :
    lam ≤ feketeKrasikovFloor p α ∧
    1 - Real.log (feketeKrasikovFloor p α) / Real.log (p : Real) ≤
      1 - Real.log lam / Real.log (p : Real) := by
  have hne := coprimeModP_nonempty hp hk
  have hstep := rmLiftIter_subeig_step_inf hp hp_odd hk hα hsub
  set m₀ : ℝ := (coprimeModP p k).inf' hne (fun r => statSyracuseDensity p 1 α (k - 1) r / w r)
  have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hne).mpr fun r hr => div_pos (hstat_pos r hr) (hw_pos r hr)
  set w_min : ℝ := (coprimeModP p k).inf' hne w
  have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff hne).mpr hw_pos
  have hW_lb : ∀ n : ℕ, ∀ r ∈ coprimeModP p (k + n), lam ^ n * w_min ≤ rmLiftIter p 1 k α w n r := by
    intro n; induction n with
    | zero => intro r hr; simp only [pow_zero, one_mul, rmLiftIter]; exact Finset.inf'_le w hr
    | succ n ih =>
        intro s hs
        have hsr := mod_pow_mem_coprimeModP hp (by omega : 1 ≤ k + n) hs
        have hsd : s = s % p ^ (k + n) + (s / p ^ (k + n)) * p ^ (k + n) := by
          rw [mul_comm]; exact (Nat.mod_add_div s (p ^ (k + n))).symm
        have ht_lt : s / p ^ (k + n) < p :=
          (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by rw [← pow_succ' p (k + n)]; exact (coprimeModP_mem_iff.mp hs).1)
        have hinf := hstep n (s % p ^ (k + n)) hsr; rw [rmOpInf_eq_inf' hp.pos] at hinf
        have h1 := hinf.trans (Finset.inf'_le _ (Finset.mem_range.mpr ht_lt)); rw [← hsd] at h1
        calc lam ^ (n + 1) * w_min = lam * (lam ^ n * w_min) := by rw [pow_succ']; ring
          _ ≤ lam * rmLiftIter p 1 k α w n (s % p ^ (k + n)) := mul_le_mul_of_nonneg_left (ih _ hsr) hlam.le
          _ ≤ rmLiftIter p 1 k α w (n + 1) s := h1
  have hcomp : ∀ n : ℕ, ∀ r ∈ coprimeModP p (k + n),
      m₀ * rmLiftIter p 1 k α w n r ≤ statSyracuseDensity p 1 α (k - 1 + n) r := by
    intro n; induction n with
    | zero => intro r hr; simp only [rmLiftIter, add_zero]; exact (le_div_iff₀ (hw_pos r hr)).mp (Finset.inf'_le _ hr)
    | succ n ih =>
        intro s hs
        rw [show k - 1 + (n + 1) = (k - 1 + n) + 1 by omega, ← rmLiftOp_stationary,
            show 1 + (k - 1 + n) = k + n by omega]
        change m₀ * rmLiftOp p 1 (k + n) α (rmLiftIter p 1 k α w n) s ≤ _
        rw [← rmLiftOp_const_mul]; exact rmLiftOp_mono hp hα ih s
  have hc1 : ¬ ((p : ℤ) ∣ 1) := fun hd => hp.not_dvd_one (by exact_mod_cast hd)
  have hcard1_pos : (0 : ℝ) < ((coprimeModP p 1).card : ℝ) := by exact_mod_cast (coprimeModP_nonempty hp le_rfl).card_pos
  have hconst_pos : 0 < m₀ * w_min / ((coprimeModP p 1).card : ℝ) := div_pos (mul_pos hm₀_pos hw_min_pos) hcard1_pos
  have hmin_ge : ∀ n : ℕ, (m₀ * w_min / ((coprimeModP p 1).card : ℝ)) * lam ^ n ≤
      minSyracuseDensity p 1 α (k - 1 + n) := fun n => by
    have hne_n := coprimeModP_nonempty hp (by omega : 1 ≤ 1 + (k - 1 + n))
    unfold minSyracuseDensity; rw [dite_eq_left hne_n]
    refine Finset.le_inf' hne_n _ fun r hr => ?_
    have hr' : r ∈ coprimeModP p (k + n) := by rwa [show k + n = 1 + (k - 1 + n) by omega]
    have h1 := (mul_le_mul_of_nonneg_left (hW_lb n r hr') hm₀_pos.le).trans (hcomp n r hr')
    have h2 := statSyracuseDensity_le_card_mul_norm hp hp_odd hc1 hα hr
    rw [show (m₀ * w_min / ((coprimeModP p 1).card : ℝ)) * lam ^ n = (m₀ * (lam ^ n * w_min)) / ((coprimeModP p 1).card : ℝ) by ring,
        div_le_iff₀ hcard1_pos]; linarith
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := ⟨1, by
    rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα) (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)⟩
  have hlim_exp : Tendsto (fun n : ℕ => (n : ℝ) / ((k - 1 + n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have heq_ev : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((k - 1 + n : ℕ) : ℝ) =
        1 / (1 + ((k - 1 : ℕ) : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      push_cast; field_simp [hn_ne]; ring
    have hd : Tendsto (fun n : ℕ => (1 : ℝ) + ((k - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [add_zero] at hd
    have hdiv := tendsto_const_nhds (x := (1 : ℝ)).div hd one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr' (heq_ev.mono fun _ h => h.symm)
  have hlim_c : Tendsto (fun n : ℕ =>
      (m₀ * w_min / ((coprimeModP p 1).card : ℝ)) ^ ((1 : ℝ) / ((k - 1 + n : ℕ) : ℝ)) *
      lam ^ ((n : ℝ) / ((k - 1 + n : ℕ) : ℝ))) atTop (𝓝 lam) := by
    have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((k - 1 + n : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun m => ⟨m, fun n hn => by omega⟩))
    have h1 := ((Real.continuousAt_const_rpow hconst_pos.ne').tendsto.comp hinv0).mul
      ((Real.continuousAt_const_rpow hlam.ne').tendsto.comp hlim_exp)
    rw [Real.rpow_zero, Real.rpow_one, one_mul] at h1
    exact h1
  have hlam_le : lam ≤ feketeKrasikovFloor p α := le_of_tendsto hlim_c (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    calc (m₀ * w_min / ((coprimeModP p 1).card : ℝ)) ^ ((1 : ℝ) / ((k - 1 + n : ℕ) : ℝ)) *
          lam ^ ((n : ℝ) / ((k - 1 + n : ℕ) : ℝ))
        = ((m₀ * w_min / ((coprimeModP p 1).card : ℝ)) * lam ^ n) ^ ((1 : ℝ) / ((k - 1 + n : ℕ) : ℝ)) := by
            rw [Real.mul_rpow hconst_pos.le (pow_nonneg hlam.le n), ← Real.rpow_natCast lam n,
                ← Real.rpow_mul hlam.le, mul_one_div]
      _ ≤ (minSyracuseDensity p 1 α (k - 1 + n)) ^ ((1 : ℝ) / ((k - 1 + n : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (hmin_ge n) (by positivity)
      _ ≤ feketeKrasikovFloor p α := le_ciSup hbdd ⟨k - 1 + n, by omega⟩)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  exact ⟨hlam_le, by linarith [div_le_div_of_nonneg_right (Real.log_le_log hlam hlam_le) hlogp.le]⟩

/-! ## 2. Universal Machine-Checked `DE-0578` Strict Barrier -/

private lemma rmLiftOp_not_fibre_constant {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∀ k : ℕ, 1 ≤ k → ∀ w : ℕ → ℝ,
      (∀ r ∈ coprimeModP p k, 0 < w r) →
      (∀ s ∈ coprimeModP p (k + 1), rmLiftOp p c k α w s = w (s % p ^ k)) → False := by
  intro k; induction k with
  | zero => intro hk; omega
  | succ m ih =>
      intro _ w hw hconst
      have hq_lt1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hfac_pos : 0 < (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := mul_pos (by exact_mod_cast hp.pos) (by linarith)
      have hdual_fib : ∀ s₁ s₂ : ℕ, s₁ ∈ coprimeModP p (m + 2) → s₂ ∈ coprimeModP p (m + 2) →
          s₁ % p ^ (m + 1) = s₂ % p ^ (m + 1) →
          dualCP p c (m + 2) w s₁ = dualCP p c (m + 2) w s₂ := fun s₁ s₂ hs₁ hs₂ hmod => by
        have hr1 := rmLiftOp_exact_recurrence (c := c) (k := m + 1) hp hp_odd hα w hs₁
        have hr2 := rmLiftOp_exact_recurrence (c := c) (k := m + 1) hp hp_odd hα w hs₂
        have hm1 : mul2ModP p (m + 2) s₁ ∈ coprimeModP p (m + 2) := mul2ModP_mem hp hp_odd hs₁
        have hm2 : mul2ModP p (m + 2) s₂ ∈ coprimeModP p (m + 2) := mul2ModP_mem hp hp_odd hs₂
        have hm_eq : mul2ModP p (m + 2) s₁ % p ^ (m + 1) = mul2ModP p (m + 2) s₂ % p ^ (m + 1) := by
          unfold mul2ModP
          rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ _)),
              Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ _)),
              Nat.mul_mod, hmod, ← Nat.mul_mod]
        rw [hconst s₁ hs₁, hconst _ hm1, hmod, hm_eq] at hr1
        rw [hconst s₂ hs₂, hconst _ hm2] at hr2
        exact mul_left_cancel₀ hfac_pos.ne' (by linarith)
      cases m with
      | zero =>
          set s₀ := oddChildModP p c 2 0; set s₁ := oddChildModP p c 2 1
          have hmod_eq : s₀ % p = s₁ % p := by
            rw [oddChildModP_level2_mod_p_const hp hp_odd, oddChildModP_level2_mod_p_const hp hp_odd]
          have hd0 : dualCP p c 2 w s₀ = 0 := by
            unfold dualCP; rw [show (2 : ℕ) - 1 = 1 by rfl]
            refine Finset.sum_eq_zero fun u hu => ?_
            split_ifs with heq
            · have hinj := oddChildModP_injective_on hp hp_odd le_rfl
                (coprimeModP_mem_iff.mp hu).1 (pow_pos hp.pos 1) heq
              exact absurd (by simp [hinj] : u % p = 0) (coprimeModP_mem_iff.mp hu).2
            · rfl
          have h1_mem : 1 ∈ coprimeModP p 1 := coprimeModP_mem_iff.mpr ⟨by simpa using hp.one_lt,
            by rw [Nat.mod_eq_of_lt hp.one_lt]; decide⟩
          have heq := hdual_fib s₀ s₁ (oddChildModP_mem hp hp_odd hc (by decide))
            (oddChildModP_mem hp hp_odd hc (by decide)) (by simpa [pow_one] using hmod_eq)
          rw [hd0, dualCP_oddChildModP_eq hp hp_odd le_rfl h1_mem] at heq; linarith [hw 1 h1_mem]
      | succ m' =>
          have hw_fib : ∀ r ∈ coprimeModP p (m' + 2), w r = w (r % p ^ (m' + 1)) := fun r hr => by
            set r0 := r % p ^ (m' + 1)
            have hr0_mem : r0 ∈ coprimeModP p (m' + 2) := coprimeModP_mem_iff.mpr
              ⟨(Nat.mod_lt _ (pow_pos hp.pos _)).trans (Nat.pow_lt_pow_right hp.one_lt (by omega)),
               by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hr).2⟩
            have hmod : oddChildModP p c (m' + 3) r % p ^ (m' + 2) = oddChildModP p c (m' + 3) r0 % p ^ (m' + 2) := by
              rw [oddChildModP_mod_step hp hp_odd r, oddChildModP_mod_step hp hp_odd r0, Nat.mod_mod_of_dvd _ dvd_rfl]
            have heq := hdual_fib (oddChildModP p c (m' + 3) r) (oddChildModP p c (m' + 3) r0)
              (oddChildModP_mem hp hp_odd hc (by omega)) (oddChildModP_mem hp hp_odd hc (by omega)) hmod
            rwa [dualCP_oddChildModP_eq hp hp_odd (by omega) hr,
                 dualCP_oddChildModP_eq hp hp_odd (by omega) hr0_mem] at heq
          refine ih (by omega) w (fun r hr => hw r (coprimeModP_mem_iff.mpr
            ⟨(coprimeModP_mem_iff.mp hr).1.trans (Nat.pow_lt_pow_right hp.one_lt (by omega)),
             (coprimeModP_mem_iff.mp hr).2⟩)) fun r hr => ?_
          have hr_lt := (coprimeModP_mem_iff.mp hr).1
          have hr_ext : r ∈ coprimeModP p (m' + 3) := coprimeModP_mem_iff.mpr
            ⟨hr_lt.trans (Nat.pow_lt_pow_right hp.one_lt (by omega)), (coprimeModP_mem_iff.mp hr).2⟩
          have hlc := rmLiftOp_lift_compat (p := p) (k := m' + 1) (c := c) (α := α) hp hp_odd hc (by omega) hα w hr_ext
          have heq_fn : rmLiftOp p c (m' + 2) α w r = rmLiftOp p c (m' + 2) α (fun u => w (u % p ^ (m' + 1))) r := by
            unfold rmLiftOp klCycleSum; dsimp only; congr 1; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            congr 1; unfold dualCP; rw [show m' + 2 + 1 - 1 = m' + 2 by omega]
            exact Finset.sum_congr rfl fun u hu => by rw [hw_fib u hu]
          rw [← Nat.mod_eq_of_lt hr_lt, ← hlc, ← heq_fn, hconst r hr_ext, Nat.mod_eq_of_lt hr_lt, hw_fib r hr]

/-- Universal `DE-0578` strict barrier at `β = ∞` (requires zero positivity of `rmLiftOp w`). -/
theorem rm_operator_strict_barrier_inf {p k : ℕ} {c : ℤ} {α : ℝ} {w : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 1 ≤ k) (hα : 0 < α) (hw_pos : ∀ r ∈ coprimeModP p k, 0 < w r) :
    ∃ r ∈ coprimeModP p k, rmOpInf p c k α w r < w r := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcons := rmLiftOp_global_mean_conservation hp hp_odd hc hk hα w
  rw [sum_coprimeModP_lift hp hk] at hcons
  have havg_cons : ∑ r ∈ coprimeModP p k, (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, rmLiftOp p c k α w (r + t * p ^ k) =
      ∑ r ∈ coprimeModP p k, w r := by
    rw [← Finset.mul_sum, hcons, ← mul_assoc, one_div_mul_cancel hp_pos.ne', one_mul]
  by_contra hall; push Not at hall
  have hle_avg : ∀ r ∈ coprimeModP p k,
      w r ≤ (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, rmLiftOp p c k α w (r + t * p ^ k) := fun r hr => by
    have h1 := hall r hr; rw [rmOpInf_eq_inf' hp.pos] at h1
    have hs := Finset.sum_le_sum fun t ht => h1.trans (Finset.inf'_le _ ht)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have hm := mul_le_mul_of_nonneg_left hs (one_div_pos.mpr hp_pos).le
    rwa [← mul_assoc, one_div_mul_cancel hp_pos.ne', one_mul] at hm
  have heq_r : ∀ r ∈ coprimeModP p k,
      (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, rmLiftOp p c k α w (r + t * p ^ k) = w r :=
    fun r hr => le_antisymm (by
      by_contra hlt; push Not at hlt; linarith [Finset.sum_lt_sum hle_avg ⟨r, hr, hlt⟩]) (hle_avg r hr)
  refine rmLiftOp_not_fibre_constant hp hp_odd hc hα k hk w hw_pos fun s hs => ?_
  set r := s % p ^ k; have hr := mod_pow_mem_coprimeModP hp hk hs
  have h1 := hall r hr; rw [rmOpInf_eq_inf' hp.pos] at h1
  have hs_eq : s = r + (s / p ^ k) * p ^ k := by rw [mul_comm]; exact (Nat.mod_add_div s (p ^ k)).symm
  have ht_lt : s / p ^ k < p :=
    (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by rw [← pow_succ' p k]; exact (coprimeModP_mem_iff.mp hs).1)
  have hge_s : w r ≤ rmLiftOp p c k α w s := by rw [hs_eq]; exact h1.trans (Finset.inf'_le _ (Finset.mem_range.mpr ht_lt))
  refine le_antisymm ?_ hge_s; by_contra hlt; push Not at hlt
  have hsum_gt : ∑ _t ∈ Finset.range p, w r < ∑ t ∈ Finset.range p, rmLiftOp p c k α w (r + t * p ^ k) :=
    Finset.sum_lt_sum (fun t ht => h1.trans (Finset.inf'_le _ ht)) ⟨s / p ^ k, Finset.mem_range.mpr ht_lt, by rwa [← hs_eq]⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_gt
  have hm := mul_lt_mul_of_pos_left hsum_gt (one_div_pos.mpr hp_pos)
  rw [← mul_assoc, one_div_mul_cancel hp_pos.ne', one_mul] at hm; linarith [heq_r r hr]

/-- **Universal Machine-Checked `DE-0578` Strict Barrier (`β ∈ (0, +∞]`).** -/
theorem rm_operator_strict_barrier {p k : ℕ} {c : ℤ} {α β : ℝ} {w : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 1 ≤ k) (hα : 0 < α) (hβ : 0 < β)
    (hw_pos : ∀ r ∈ coprimeModP p k, 0 < w r)
    (hlift_pos : ∀ s ∈ coprimeModP p (k + 1), 0 < rmLiftOp p c k α w s) :
    (∃ r ∈ coprimeModP p k, rmOp p c k α β w r < w r) ∧
    (∃ r ∈ coprimeModP p k, rmOpInf p c k α w r < w r) := by
  refine ⟨?_, rm_operator_strict_barrier_inf hp hp_odd hc hk hα hw_pos⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcons := rmLiftOp_global_mean_conservation hp hp_odd hc hk hα w
  rw [sum_coprimeModP_lift hp hk] at hcons
  have havg_cons : ∑ r ∈ coprimeModP p k, (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, rmLiftOp p c k α w (r + t * p ^ k) =
      ∑ r ∈ coprimeModP p k, w r := by
    rw [← Finset.mul_sum, hcons, ← mul_assoc, one_div_mul_cancel hp_pos.ne', one_mul]
  by_contra hall; push Not at hall
  have hle_avg : ∀ r ∈ coprimeModP p k,
      w r ≤ (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, rmLiftOp p c k α w (r + t * p ^ k) :=
    fun r hr => (hall r hr).trans (negPowerMean_le_avg hp.pos hβ fun t ht => hlift_pos _ (mem_fib_coprimeModP hp hk hr ht))
  have heq_r : ∀ r ∈ coprimeModP p k,
      (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, rmLiftOp p c k α w (r + t * p ^ k) = w r :=
    fun r hr => le_antisymm (by
      by_contra hlt; push Not at hlt; linarith [Finset.sum_lt_sum hle_avg ⟨r, hr, hlt⟩]) (hle_avg r hr)
  -- Elementary strict Jensen: for strictly convex z ↦ z^{-β}, avg(f^{-β}) = (avg f)^{-β} forces f constant.
  have hstrict : StrictConvexOn ℝ (Set.Ioi 0) (fun z : ℝ => z ^ (-β)) :=
    strictConvexOn_of_deriv2_pos (convex_Ioi 0)
      (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (Set.mem_Ioi.mp hx).ne')
      (fun x hx => by
        have hxp : 0 < x := by simpa [interior_Ioi] using hx
        have hd1 : ∀ y : ℝ, y ∈ Set.Ioi 0 → deriv (fun z : ℝ => z ^ (-β)) y = -β * y ^ (-β - 1) :=
          fun y hy => (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp hy).ne')).deriv
        have hloc : deriv (fun z : ℝ => z ^ (-β)) =ᶠ[𝓝 x] (fun y => -β * y ^ (-β - 1)) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hxp)) hd1
        have hd2 : HasDerivAt (deriv (fun z : ℝ => z ^ (-β))) (β * (β + 1) * x ^ (-β - 2)) x :=
          (((Real.hasDerivAt_rpow_const (Or.inl hxp.ne') (p := -β - 1)).const_mul (-β)).congr_deriv
            (by rw [show -β - 1 - 1 = -β - 2 by ring]; ring)).congr_of_eventuallyEq hloc
        change 0 < deriv (deriv (fun z : ℝ => z ^ (-β))) x
        rw [hd2.deriv]; positivity)
  refine rmLiftOp_not_fibre_constant hp hp_odd hc hα k hk w hw_pos fun s hs => ?_
  set r := s % p ^ k; have hr := mod_pow_mem_coprimeModP hp hk hs
  have hnm_eq : rmOp p c k α β w r = w r := le_antisymm
    ((negPowerMean_le_avg hp.pos hβ fun t ht => hlift_pos _ (mem_fib_coprimeModP hp hk hr ht)).trans (heq_r r hr).le)
    (hall r hr)
  have hmean_eq : (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, (rmLiftOp p c k α w (r + t * p ^ k)) ^ (-β) = (w r) ^ (-β) := by
    have hp_avg : 0 < (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, (rmLiftOp p c k α w (r + t * p ^ k)) ^ (-β) :=
      mul_pos (one_div_pos.mpr hp_pos) (Finset.sum_pos (fun t ht => Real.rpow_pos_of_pos
        (hlift_pos _ (mem_fib_coprimeModP hp hk hr ht)) _) (Finset.nonempty_range_iff.mpr hp.ne_zero))
    have hp_rw := congrArg (fun x => x ^ (-β)) hnm_eq
    dsimp only [rmOp, negPowerMean] at hp_rw
    rwa [← Real.rpow_mul hp_avg.le, show (-1 / β) * (-β) = 1 by field_simp [hβ.ne'], Real.rpow_one] at hp_rw
  have hs_eq : s = r + (s / p ^ k) * p ^ k := by rw [mul_comm]; exact (Nat.mod_add_div s (p ^ k)).symm
  have ht_lt : s / p ^ k < p :=
    (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by rw [← pow_succ' p k]; exact (coprimeModP_mem_iff.mp hs).1)
  have hsum_w : ∑ _t ∈ Finset.range p, (1 / (p : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hp_pos.ne']
  have hconst_fib : ∀ t ∈ Finset.range p, rmLiftOp p c k α w (r + t * p ^ k) = w r := by
    by_contra hne; push Not at hne; rcases hne with ⟨t₀, ht₀, hne₀⟩
    have hlt_j : (∑ t ∈ Finset.range p, (1 / (p : ℝ)) • (rmLiftOp p c k α w (r + t * p ^ k))) ^ (-β) <
        ∑ t ∈ Finset.range p, (1 / (p : ℝ)) • (rmLiftOp p c k α w (r + t * p ^ k)) ^ (-β) := by
      simp only [smul_eq_mul, ← Finset.mul_sum]; rw [heq_r r hr]
      have havg_ne : ∃ t₁ ∈ Finset.range p, ∃ t₂ ∈ Finset.range p,
          rmLiftOp p c k α w (r + t₁ * p ^ k) ≠ rmLiftOp p c k α w (r + t₂ * p ^ k) := by
        by_contra hsame; push Not at hsame
        have hsum_eq : ∑ t ∈ Finset.range p, rmLiftOp p c k α w (r + t * p ^ k) =
            (p : ℝ) * rmLiftOp p c k α w (r + t₀ * p ^ k) := by
          rw [Finset.sum_congr rfl fun t ht => hsame t ht t₀ ht₀, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have := heq_r r hr; rw [hsum_eq, ← mul_assoc, one_div_mul_cancel hp_pos.ne', one_mul] at this
        exact hne₀ this
      rcases havg_ne with ⟨t₁, ht₁, t₂, ht₂, hne12⟩
      have hlt := hstrict.map_sum_lt (t := Finset.range p) (w := fun _ => 1 / (p : ℝ))
        (p := fun t => rmLiftOp p c k α w (r + t * p ^ k))
        (fun _ _ => by positivity) hsum_w
        (fun t ht => hlift_pos _ (mem_fib_coprimeModP hp hk hr ht)) ⟨t₁, ht₁, t₂, ht₂, hne12⟩
      simp only [smul_eq_mul, ← Finset.mul_sum] at hlt
      rwa [heq_r r hr] at hlt
    simp only [smul_eq_mul, ← Finset.mul_sum] at hlt_j; rw [heq_r r hr, hmean_eq] at hlt_j
    exact lt_irrefl _ hlt_j
  rw [hs_eq]; exact hconst_fib (s / p ^ k) (Finset.mem_range.mpr ht_lt)

end

end CollatzAnalytic.ReverseMinkowskiInductionAndBarrier

/- APAF Bioinformatics | ReverseMinkowskiInductionAndBarrier.lean | Approved | 2026-12-28 -/
