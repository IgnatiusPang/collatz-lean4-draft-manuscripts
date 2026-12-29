/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
import CollatzAnalytic.TwinRootElementaryBoundsBase

/-!
# Finite-Level Chi-Squared Surrogate Weight Barrier (`SB-736` Module 2 of 4)

Unconditional formalisation of `DE-0637` Part 1 (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero legacy
`#613`/`#614`/`#689` hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`):

1. Exact finite-probability martingale chi-squared identity (`chi_sq_martingale_energy_identity`,
   `chi_sq_martingale_energy_ge_one`, `chi_sq_martingale_energy_gt_one_of_ne`).
2. Explicit weighted Rayleigh witness `u = H_r` in `L^2(H_r^{-1})` (`weighted_rayleigh_chi_sq_lower_bound`).
3. Instantiation on `statSyracuseDensity` (`statSyracuseDensity_chi_sq_identity_and_gt_one`).
4. Exact rational witnesses at `p = 3, c = 1, α = 1` (`w = 1/2`): `9/7` (`H_1 → H_2`) and
   `128897/106799` (`H_2 → H_3`) (`statSyracuseDensity_chi_sq_witness_p3_exact`).
5. Strict `> 1` witnesses for `p ∈ {5, 11, 13}` at `twinRootS p` (`w = twinWeightW p`)
   (`statSyracuseDensity_chi_sq_witnesses_p5_p11_p13`), proved via non-constancy of `H_2`.
-/

namespace CollatzAnalytic.FiniteLevelChiSqSurrogateBarrierBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovStationaryMartingaleBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.TwinRootElementaryBoundsBase

/-! ## 1. Abstract Finite-Probability Martingale Chi-Squared Identity -/

/-- **Exact finite-probability chi-squared martingale energy identity:**
for a positive martingale step `H₀ → H₁` over a finite space `Ω` with projection `π : Ω → Ω₀`,
`E[H₁^2 / H₀] = 1 + E[(H₁ - H₀)^2 / H₀]`. -/
theorem chi_sq_martingale_energy_identity {Ω₀ Ω : Type*} [Fintype Ω₀] [Fintype Ω]
    (π : Ω → Ω₀) (p : Ω → ℝ) (H₀ : Ω₀ → ℝ) (H₁ : Ω → ℝ)
    (hH0_pos : ∀ x, 0 < H₀ x)
    (hmean : ∑ x : Ω₀, H₀ x * (∑ y ∈ Finset.univ.filter (fun y => π y = x), p y) = 1)
    (hmart : ∀ x : Ω₀,
      ∑ y ∈ Finset.univ.filter (fun y => π y = x), p y * H₁ y =
        H₀ x * (∑ y ∈ Finset.univ.filter (fun y => π y = x), p y)) :
    ∑ y : Ω, p y * ((H₁ y) ^ 2 / H₀ (π y)) =
      1 + ∑ y : Ω, p y * ((H₁ y - H₀ (π y)) ^ 2 / H₀ (π y)) := by
  have hfib : ∀ F : Ω → ℝ, ∑ y : Ω, F y =
      ∑ x : Ω₀, ∑ y ∈ Finset.univ.filter (fun y => π y = x), F y := fun F =>
    (Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_univ (π y)) F).symm
  rw [hfib, hfib, ← hmean, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx_ne : H₀ x ≠ 0 := (hH0_pos x).ne'
  have hrew : ∀ y ∈ Finset.univ.filter (fun y => π y = x),
      p y * ((H₁ y - H₀ (π y)) ^ 2 / H₀ (π y)) =
        p y * ((H₁ y) ^ 2 / H₀ (π y)) - 2 * (p y * H₁ y) + H₀ x * p y := fun y hy => by
    rw [(Finset.mem_filter.mp hy).2]; field_simp [hx_ne]; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hmart x]
  ring

/-- Non-strict chi-squared lower bound `E[H₁^2 / H₀] ≥ 1`. -/
theorem chi_sq_martingale_energy_ge_one {Ω₀ Ω : Type*} [Fintype Ω₀] [Fintype Ω]
    (π : Ω → Ω₀) (p : Ω → ℝ) (H₀ : Ω₀ → ℝ) (H₁ : Ω → ℝ)
    (hp_nn : ∀ y, 0 ≤ p y) (hH0_pos : ∀ x, 0 < H₀ x)
    (hmean : ∑ x : Ω₀, H₀ x * (∑ y ∈ Finset.univ.filter (fun y => π y = x), p y) = 1)
    (hmart : ∀ x : Ω₀,
      ∑ y ∈ Finset.univ.filter (fun y => π y = x), p y * H₁ y =
        H₀ x * (∑ y ∈ Finset.univ.filter (fun y => π y = x), p y)) :
    1 ≤ ∑ y : Ω, p y * ((H₁ y) ^ 2 / H₀ (π y)) := by
  rw [chi_sq_martingale_energy_identity π p H₀ H₁ hH0_pos hmean hmart]
  have hnn : 0 ≤ ∑ y : Ω, p y * ((H₁ y - H₀ (π y)) ^ 2 / H₀ (π y)) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hp_nn y) (div_nonneg (sq_nonneg _) (hH0_pos (π y)).le)
  linarith

/-- Strict chi-squared lower bound `E[H₁^2 / H₀] > 1` whenever `H₁ y ≠ H₀ (π y)` at some `p y > 0`. -/
theorem chi_sq_martingale_energy_gt_one_of_ne {Ω₀ Ω : Type*} [Fintype Ω₀] [Fintype Ω]
    (π : Ω → Ω₀) (p : Ω → ℝ) (H₀ : Ω₀ → ℝ) (H₁ : Ω → ℝ)
    (hp_nn : ∀ y, 0 ≤ p y) (hH0_pos : ∀ x, 0 < H₀ x)
    (hmean : ∑ x : Ω₀, H₀ x * (∑ y ∈ Finset.univ.filter (fun y => π y = x), p y) = 1)
    (hmart : ∀ x : Ω₀,
      ∑ y ∈ Finset.univ.filter (fun y => π y = x), p y * H₁ y =
        H₀ x * (∑ y ∈ Finset.univ.filter (fun y => π y = x), p y))
    (hne : ∃ y : Ω, 0 < p y ∧ H₁ y ≠ H₀ (π y)) :
    1 < ∑ y : Ω, p y * ((H₁ y) ^ 2 / H₀ (π y)) := by
  rw [chi_sq_martingale_energy_identity π p H₀ H₁ hH0_pos hmean hmart]
  obtain ⟨y₀, hp0, hne0⟩ := hne
  have hpos : 0 < ∑ y : Ω, p y * ((H₁ y - H₀ (π y)) ^ 2 / H₀ (π y)) :=
    Finset.sum_pos' (fun y _ => mul_nonneg (hp_nn y) (div_nonneg (sq_nonneg _) (hH0_pos (π y)).le))
      ⟨y₀, Finset.mem_univ y₀, mul_pos hp0 (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne0)) (hH0_pos (π y₀)))⟩
  linarith

/-- **Explicit weighted Rayleigh witness (`u = H₀` in `L^2(H₀^{-1})`).** -/
theorem weighted_rayleigh_chi_sq_lower_bound {Ω₀ Ω : Type*} [Fintype Ω₀] [Fintype Ω]
    (π : Ω → Ω₀) (p : Ω → ℝ) (H₀ : Ω₀ → ℝ) (H₁ : Ω → ℝ)
    (hH0_pos : ∀ x, 0 < H₀ x)
    (hmean : ∑ x : Ω₀, H₀ x * (∑ y ∈ Finset.univ.filter (fun y => π y = x), p y) = 1)
    (hmart : ∀ x : Ω₀,
      ∑ y ∈ Finset.univ.filter (fun y => π y = x), p y * H₁ y =
        H₀ x * (∑ y ∈ Finset.univ.filter (fun y => π y = x), p y)) :
    let u := H₀
    let normSqDom := ∑ x : Ω₀, (∑ y ∈ Finset.univ.filter (fun y => π y = x), p y) * ((u x) ^ 2 / H₀ x)
    let normSqCod := ∑ y : Ω, p y * ((H₁ y) ^ 2 / H₀ (π y))
    normSqDom = 1 ∧
      normSqCod / normSqDom = 1 + ∑ y : Ω, p y * ((H₁ y - H₀ (π y)) ^ 2 / H₀ (π y)) := by
  intro u normSqDom normSqCod
  have hnorm : normSqDom = 1 := by
    dsimp [normSqDom, u]; rw [← hmean]
    exact Finset.sum_congr rfl fun x _ => by field_simp [(hH0_pos x).ne']
  exact ⟨hnorm, by rw [hnorm, div_one]; exact chi_sq_martingale_energy_identity π p H₀ H₁ hH0_pos hmean hmart⟩

/-! ## 2. Instantiation on `statSyracuseDensity` -/

/-- Exact chi-squared martingale identity on `statSyracuseDensity` across all odd primes `p ≥ 3`,
`p ∤ c`, `α > 0`, and levels `M : ℕ`, with strict `> 1` whenever `H_{M+1} ≠ H_M ∘ (· % p^{1+M})`. -/
theorem statSyracuseDensity_chi_sq_identity_and_gt_one {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hpos : ∀ u ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M u) :
    let N := ((coprimeModP p (1 + M + 1)).card : ℝ)
    (∑ r ∈ coprimeModP p (1 + M + 1),
        (statSyracuseDensity p c α (M + 1) r) ^ 2 / statSyracuseDensity p c α M (r % p ^ (1 + M))) / N =
      1 + (∑ r ∈ coprimeModP p (1 + M + 1),
        (statSyracuseDensity p c α (M + 1) r - statSyracuseDensity p c α M (r % p ^ (1 + M))) ^ 2 /
          statSyracuseDensity p c α M (r % p ^ (1 + M))) / N ∧
    ((∃ r ∈ coprimeModP p (1 + M + 1),
        statSyracuseDensity p c α (M + 1) r ≠ statSyracuseDensity p c α M (r % p ^ (1 + M))) →
      1 < (∑ r ∈ coprimeModP p (1 + M + 1),
        (statSyracuseDensity p c α (M + 1) r) ^ 2 / statSyracuseDensity p c α M (r % p ^ (1 + M))) / N) := by
  intro N
  have hN_pos : 0 < N := by
    dsimp [N]; exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M + 1)).card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcard : N = (p : ℝ) * ((coprimeModP p (1 + M)).card : ℝ) :=
    coprimeModP_card_succ_eq hp (by omega : 1 ≤ 1 + M)
  have hterm_id : ∀ u ∈ coprimeModP p (1 + M),
      ∑ r ∈ liftFiber p (1 + M) u,
        (statSyracuseDensity p c α (M + 1) r - statSyracuseDensity p c α M (r % p ^ (1 + M))) ^ 2 /
          statSyracuseDensity p c α M (r % p ^ (1 + M)) =
      (∑ r ∈ liftFiber p (1 + M) u,
        (statSyracuseDensity p c α (M + 1) r) ^ 2 / statSyracuseDensity p c α M (r % p ^ (1 + M))) -
        (p : ℝ) * statSyracuseDensity p c α M u := fun u hu => by
    have hhu_ne : statSyracuseDensity p c α M u ≠ 0 := (hpos u hu).ne'
    have hrew : ∀ r ∈ liftFiber p (1 + M) u,
        (statSyracuseDensity p c α (M + 1) r - statSyracuseDensity p c α M (r % p ^ (1 + M))) ^ 2 /
          statSyracuseDensity p c α M (r % p ^ (1 + M)) =
        (statSyracuseDensity p c α (M + 1) r) ^ 2 / statSyracuseDensity p c α M (r % p ^ (1 + M)) -
          2 * statSyracuseDensity p c α (M + 1) r + statSyracuseDensity p c α M u := fun r hr => by
      rw [(mem_liftFiber_iff.mp hr).2]; field_simp [hhu_ne]; ring
    have hmart : ∑ r ∈ liftFiber p (1 + M) u, statSyracuseDensity p c α (M + 1) r =
        (p : ℝ) * statSyracuseDensity p c α M u := by
      have hm := statSyracuseDensity_martingale hp hp_odd hc hα hu
      field_simp [hp_pos.ne'] at hm ⊢; linarith
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hmart, Finset.sum_const, nsmul_eq_mul, liftFiber_card_eq hp (by omega) hu]; ring
  have hdiff_sum : ∑ r ∈ coprimeModP p (1 + M + 1),
        (statSyracuseDensity p c α (M + 1) r - statSyracuseDensity p c α M (r % p ^ (1 + M))) ^ 2 /
          statSyracuseDensity p c α M (r % p ^ (1 + M)) =
      (∑ r ∈ coprimeModP p (1 + M + 1),
        (statSyracuseDensity p c α (M + 1) r) ^ 2 / statSyracuseDensity p c α M (r % p ^ (1 + M))) - N := by
    rw [liftFiber_sum_eq hp (by omega : 1 ≤ 1 + M) (fun r =>
        (statSyracuseDensity p c α (M + 1) r - statSyracuseDensity p c α M (r % p ^ (1 + M))) ^ 2 /
          statSyracuseDensity p c α M (r % p ^ (1 + M))),
      liftFiber_sum_eq hp (by omega : 1 ≤ 1 + M) (fun r =>
        (statSyracuseDensity p c α (M + 1) r) ^ 2 / statSyracuseDensity p c α M (r % p ^ (1 + M))),
      Finset.sum_congr rfl hterm_id, Finset.sum_sub_distrib, ← Finset.mul_sum,
      statSyracuseDensity_avg_eq_one hp hp_odd hc hα M, ← hcard]
  have hid : (∑ r ∈ coprimeModP p (1 + M + 1),
        (statSyracuseDensity p c α (M + 1) r) ^ 2 / statSyracuseDensity p c α M (r % p ^ (1 + M))) / N =
      1 + (∑ r ∈ coprimeModP p (1 + M + 1),
        (statSyracuseDensity p c α (M + 1) r - statSyracuseDensity p c α M (r % p ^ (1 + M))) ^ 2 /
          statSyracuseDensity p c α M (r % p ^ (1 + M))) / N := by
    rw [hdiff_sum]; field_simp [hN_pos.ne']; ring
  refine ⟨hid, fun ⟨r₀, hr₀, hne₀⟩ => ?_⟩
  rw [hid]
  have hvar_pos : 0 < ∑ r ∈ coprimeModP p (1 + M + 1),
        (statSyracuseDensity p c α (M + 1) r - statSyracuseDensity p c α M (r % p ^ (1 + M))) ^ 2 /
          statSyracuseDensity p c α M (r % p ^ (1 + M)) :=
    Finset.sum_pos' (fun r hr => div_nonneg (sq_nonneg _)
        (hpos (r % p ^ (1 + M)) (mod_pred_mem_coprimeModP hp (by omega : 2 ≤ 1 + M + 1) hr)).le)
      ⟨r₀, hr₀, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne₀))
        (hpos (r₀ % p ^ (1 + M)) (mod_pred_mem_coprimeModP hp (by omega : 2 ≤ 1 + M + 1) hr₀))⟩
  linarith [div_pos hvar_pos hN_pos]

/-! ## 3. Exact Rational Witnesses at `p = 3, c = 1, α = 1` (`w = 1/2`) -/

private lemma stat_alpha1_eq_of_rec {p k : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (f v : ℕ → ℝ)
    (hv : ∀ r ∈ coprimeModP p k, v r = (1 / 2 : ℝ) * v (mul2ModP p k r) + ((p : ℝ) / 2) * dualCP p c k f r)
    (r : ℕ) (hr : r ∈ coprimeModP p k) :
    klCycleSum p c k 1 f r / kirchhoffLamP p 1 = v r := by
  have hlam : kirchhoffLamP p 1 = 1 := by unfold kirchhoffLamP; norm_num
  have hrec : ∀ s ∈ coprimeModP p k,
      klCycleSum p c k 1 f s / kirchhoffLamP p 1 =
        (1 / 2 : ℝ) * (klCycleSum p c k 1 f (mul2ModP p k s) / kirchhoffLamP p 1) +
          ((p : ℝ) / 2) * dualCP p c k f s := fun s hs => by
    rw [hlam, div_one, div_one, klCycleSum_exact_recurrence hp hp_odd one_pos f hs]
    norm_num
  let diff : ℕ → ℝ := fun s => |klCycleSum p c k 1 f s / kirchhoffLamP p 1 - v s|
  have hstep : ∀ s ∈ coprimeModP p k, diff s = (1 / 2 : ℝ) * diff (mul2ModP p k s) := fun s hs => by
    dsimp [diff]
    rw [show klCycleSum p c k 1 f s / kirchhoffLamP p 1 - v s =
      (1 / 2 : ℝ) * (klCycleSum p c k 1 f (mul2ModP p k s) / kirchhoffLamP p 1 - v (mul2ModP p k s))
      by linarith [hrec s hs, hv s hs], abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hne : (coprimeModP p k).Nonempty := coprimeModP_nonempty hp (by
    by_contra h0; have : k = 0 := by omega
    subst this; exact (coprimeModP_mem_iff.mp hr).2 (by have := (coprimeModP_mem_iff.mp hr).1; simp at this; simp [this]))
  obtain ⟨r_max, hrm, hmax⟩ := Finset.exists_max_image (coprimeModP p k) diff hne
  have h0 : diff r_max = 0 := by
    have hle := hmax (mul2ModP p k r_max) (mul2ModP_mem hp hp_odd hrm)
    have hnn : 0 ≤ diff r_max := abs_nonneg _
    linarith [hstep r_max hrm]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((hmax r hr).trans h0.le) (abs_nonneg _)))

private lemma p3_alpha1_values :
    (statSyracuseDensity 3 1 1 0 1 = 2 / 3 ∧ statSyracuseDensity 3 1 1 0 2 = 4 / 3) ∧
    (statSyracuseDensity 3 1 1 1 1 = 16 / 21 ∧ statSyracuseDensity 3 1 1 1 2 = 32 / 21 ∧
      statSyracuseDensity 3 1 1 1 4 = 22 / 21 ∧ statSyracuseDensity 3 1 1 1 5 = 8 / 21 ∧
      statSyracuseDensity 3 1 1 1 7 = 4 / 21 ∧ statSyracuseDensity 3 1 1 1 8 = 44 / 21) := by
  have hcop1 : coprimeModP 3 1 = {1, 2} := by decide
  have hcop2 : coprimeModP 3 2 = {1, 2, 4, 5, 7, 8} := by decide
  let vn : ℕ → ℝ := fun r => match r with
    | 1 => 20 / 21 | 2 => 40 / 21 | 4 => 17 / 21 | 5 => 10 / 21 | 7 => 5 / 21 | 8 => 34 / 21 | _ => 0
  have hnorm_eq : ∀ r ∈ coprimeModP 3 2, normalizedSyracuseDensity 3 1 1 1 r = vn r := fun r hr => by
    unfold normalizedSyracuseDensity klLiftIter; rw [pow_one, show (1 : ℕ) + 0 + 1 = 2 by rfl]
    refine stat_alpha1_eq_of_rec (by decide) (by decide) (fun _ => 1) vn (fun s hs => ?_) r hr
    unfold dualCP; rw [show 2 - 1 = 1 by rfl, hcop1, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      show oddChildModP 3 1 2 1 = 2 by decide, show oddChildModP 3 1 2 2 = 8 by decide]
    rw [hcop2] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [vn, mul2ModP]
  have hs1 : statSyracuseDensity 3 1 1 0 1 = 2 / 3 := by
    rw [statSyracuseDensity_zero]; unfold statSeedModP
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [hnorm_eq 1 (by decide), hnorm_eq 4 (by decide), hnorm_eq 7 (by decide)]; norm_num [vn]
  have hs2 : statSyracuseDensity 3 1 1 0 2 = 4 / 3 := by
    rw [statSyracuseDensity_zero]; unfold statSeedModP
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [hnorm_eq 2 (by decide), hnorm_eq 5 (by decide), hnorm_eq 8 (by decide)]; norm_num [vn]
  let v2 : ℕ → ℝ := fun r => match r with
    | 1 => 16 / 21 | 2 => 32 / 21 | 4 => 22 / 21 | 5 => 8 / 21 | 7 => 4 / 21 | 8 => 44 / 21 | _ => 0
  have h2_eq : ∀ r ∈ coprimeModP 3 2, statSyracuseDensity 3 1 1 1 r = v2 r := fun r hr => by
    rw [statSyracuseDensity_succ, show 1 + 0 + 1 = 2 by rfl]
    refine stat_alpha1_eq_of_rec (by decide) (by decide) (statSyracuseDensity 3 1 1 0) v2 (fun s hs => ?_) r hr
    unfold dualCP; rw [show 2 - 1 = 1 by rfl, hcop1, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      show oddChildModP 3 1 2 1 = 2 by decide, show oddChildModP 3 1 2 2 = 8 by decide, hs1, hs2]
    rw [hcop2] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [v2, mul2ModP]
  exact ⟨⟨hs1, hs2⟩, h2_eq 1 (by decide), h2_eq 2 (by decide), h2_eq 4 (by decide),
    h2_eq 5 (by decide), h2_eq 7 (by decide), h2_eq 8 (by decide)⟩

/-- **Exact `p = 3, c = 1, α = 1` (`w = 1/2`) chi-squared witnesses:**
`E[H_2^2 / H_1] = 9/7` (`r = 1 → 2`) and `E[H_3^2 / H_2] = 128897/106799` (`r = 2 → 3`). -/
theorem statSyracuseDensity_chi_sq_witness_p3_exact :
    (∑ r ∈ coprimeModP 3 2,
        (statSyracuseDensity 3 1 1 1 r) ^ 2 / statSyracuseDensity 3 1 1 0 (r % 3 ^ 1)) /
      ((coprimeModP 3 2).card : ℝ) = 9 / 7 ∧
    (∑ r ∈ coprimeModP 3 3,
        (statSyracuseDensity 3 1 1 2 r) ^ 2 / statSyracuseDensity 3 1 1 1 (r % 3 ^ 2)) /
      ((coprimeModP 3 3).card : ℝ) = 128897 / 106799 := by
  have ⟨⟨hs1, hs2⟩, hh1, hh2, hh4, hh5, hh7, hh8⟩ := p3_alpha1_values
  have hcop2 : coprimeModP 3 2 = {1, 2, 4, 5, 7, 8} := by decide
  have hcop3 : coprimeModP 3 3 = {1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26} := by decide
  have hr12 : (∑ r ∈ coprimeModP 3 2,
        (statSyracuseDensity 3 1 1 1 r) ^ 2 / statSyracuseDensity 3 1 1 0 (r % 3 ^ 1)) /
      ((coprimeModP 3 2).card : ℝ) = 9 / 7 := by
    rw [hcop2]; norm_num [hs1, hs2, hh1, hh2, hh4, hh5, hh7, hh8]
  let v3 : ℕ → ℝ := fun r => match r with
    | 1 => 2752 / 4161 | 2 => 5504 / 4161 | 4 => 10480 / 29127 | 5 => 17264 / 29127
    | 7 => 688 / 4161 | 8 => 20960 / 29127 | 10 => 34528 / 29127 | 11 => 25568 / 29127
    | 13 => 46570 / 29127 | 14 => 1376 / 4161 | 16 => 8632 / 29127 | 17 => 68984 / 29127
    | 19 => 12784 / 29127 | 20 => 69056 / 29127 | 22 => 34492 / 29127 | 23 => 6392 / 29127
    | 25 => 3196 / 29127 | 26 => 93140 / 29127 | _ => 0
  have h3_eq : ∀ r ∈ coprimeModP 3 3, statSyracuseDensity 3 1 1 2 r = v3 r := fun r hr => by
    rw [statSyracuseDensity_succ, show 1 + 1 + 1 = 3 by rfl]
    refine stat_alpha1_eq_of_rec (by decide) (by decide) (statSyracuseDensity 3 1 1 1) v3 (fun s hs => ?_) r hr
    unfold dualCP; rw [show 3 - 1 = 2 by rfl, hcop2]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8} : Finset ℕ)), Finset.sum_singleton,
      show oddChildModP 3 1 3 1 = 2 by decide, show oddChildModP 3 1 3 2 = 17 by decide,
      show oddChildModP 3 1 3 4 = 20 by decide, show oddChildModP 3 1 3 5 = 8 by decide,
      show oddChildModP 3 1 3 7 = 11 by decide, show oddChildModP 3 1 3 8 = 26 by decide,
      hh1, hh2, hh4, hh5, hh7, hh8]
    rw [hcop3] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [v3, mul2ModP]
  have hr23 : (∑ r ∈ coprimeModP 3 3,
        (statSyracuseDensity 3 1 1 2 r) ^ 2 / statSyracuseDensity 3 1 1 1 (r % 3 ^ 2)) /
      ((coprimeModP 3 3).card : ℝ) = 128897 / 106799 := by
    have hcongr : ∑ r ∈ coprimeModP 3 3,
        (statSyracuseDensity 3 1 1 2 r) ^ 2 / statSyracuseDensity 3 1 1 1 (r % 3 ^ 2) =
        ∑ r ∈ coprimeModP 3 3, (v3 r) ^ 2 / statSyracuseDensity 3 1 1 1 (r % 3 ^ 2) :=
      Finset.sum_congr rfl fun r hr => by rw [h3_eq r hr]
    rw [hcongr, hcop3]; norm_num [v3, hh1, hh2, hh4, hh5, hh7, hh8]
  exact ⟨hr12, hr23⟩

/-! ## 4. Universal Strict `> 1` Witnesses for `p ∈ {5, 11, 13}` (Including `twinRootS p`) -/

private lemma exists_shift_hit_mod_p_sq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1))
    {r s : ℕ} (hr : r ∈ coprimeModP p 2) (hs : s ∈ coprimeModP p 2) :
    ∃ j < (p ^ 2).totient, mul2PowP p 2 j r = s := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.pos.ne'⟩
  set tU : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 2 (coprime_two_pow_p (k := 2) hp_odd)
  have hdvd_tot : orderOf tU ∣ p * (p - 1) := by
    have hc : Fintype.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by decide : 0 < 2)]; simp [pow_one]
    exact hc ▸ orderOf_dvd_card
  have hd1_dvd : p - 1 ∣ orderOf tU := by
    have _ : Fact p.Prime := ⟨hp⟩
    rw [← hprim]
    let φ : (ZMod (p ^ 2))ˣ →* (ZMod p)ˣ :=
      Units.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toMonoidHom
    have h2ne : (2 : ZMod p) ≠ 0 := fun h0 => by
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have := Nat.le_of_dvd (by decide) this; have := hp.two_le; omega
    have hφ2 : φ tU = Units.mk0 (2 : ZMod p) h2ne := Units.ext <| by
      change ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) ((2 : ℕ) : ZMod (p ^ 2)) = (2 : ZMod p)
      rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self p (by decide))]; rfl
    rw [show orderOf (2 : ZMod p) = orderOf (Units.mk0 (2 : ZMod p) h2ne) from
      orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective (Units.mk0 (2 : ZMod p) h2ne), ← hφ2]
    exact orderOf_map_dvd φ tU
  have hp_dvd : p ∣ orderOf tU := by
    by_contra hnp
    have hpow := orderOf_dvd_iff_pow_eq_one.mp ((hp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_left hdvd_tot)
    have hmod : ((2 ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = ((1 : ℕ) : ZMod (p ^ 2)) := by
      simpa [tU, Units.val_pow_eq_pow_val, Nat.cast_pow] using congrArg Units.val hpow
    exact hnw ((ZMod.natCast_eq_zero_iff _ _).mp
      (by rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), hmod, Nat.cast_one, sub_self]))
  have hcop : Nat.Coprime p (p - 1) :=
    hp.coprime_iff_not_dvd.mpr fun hd =>
      Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by have := hp.two_le; omega) hd
  have hord : orderOf tU = (p ^ 2).totient := by
    rw [Nat.totient_prime_pow hp (by decide : 0 < 2), pow_one]
    exact dvd_antisymm hdvd_tot (hcop.mul_dvd_of_dvd_of_dvd hp_dvd hd1_dvd)
  have hunit : ∀ x ∈ coprimeModP p 2, IsUnit ((x : ℕ) : ZMod (p ^ 2)) := fun x hx =>
    (ZMod.isUnit_iff_coprime x (p ^ 2)).mpr <|
      (Nat.coprime_pow_right_iff (by decide : 0 < 2) x p).mpr
        (hp.coprime_iff_not_dvd.mpr fun hd => (coprimeModP_mem_iff.mp hx).2 (Nat.mod_eq_zero_of_dvd hd)).symm
  let rU : (ZMod (p ^ 2))ˣ := (hunit r hr).unit
  let sU : (ZMod (p ^ 2))ˣ := (hunit s hs).unit
  have hgen : Subgroup.zpowers tU = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hord, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card])
  rcases Subgroup.mem_zpowers_iff.mp (by rw [hgen]; trivial : sU * rU⁻¹ ∈ Subgroup.zpowers tU) with ⟨z, hz⟩
  let j : ℕ := (z % ((p ^ 2).totient : ℤ)).toNat
  have htot_pos : (0 : ℤ) < ((p ^ 2).totient : ℤ) := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 2)
  have hj_lt : j < (p ^ 2).totient := by
    have h1 := Int.emod_lt_of_pos z htot_pos
    rw [← Int.toNat_of_nonneg (Int.emod_nonneg z htot_pos.ne')] at h1
    exact_mod_cast h1
  have htj : tU ^ j = sU * rU⁻¹ := by
    calc tU ^ j = tU ^ (j : ℤ) := (zpow_natCast tU j).symm
      _ = tU ^ z := by rw [Int.toNat_of_nonneg (Int.emod_nonneg z htot_pos.ne'), ← hord, zpow_mod_orderOf]
      _ = sU * rU⁻¹ := hz
  have hval := congrArg Units.val (by rw [htj, inv_mul_cancel_right] : tU ^ j * rU = sU)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, tU, rU, sU, IsUnit.unit_spec] at hval
  have hmod : (2 ^ j * r) % p ^ 2 = s % p ^ 2 := by
    have hcast : ((2 ^ j * r : ℕ) : ZMod (p ^ 2)) = ((s : ℕ) : ZMod (p ^ 2)) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact hval
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  exact ⟨j, hj_lt, by unfold mul2PowP; rw [hmod, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hs).1]⟩

private lemma chi_sq_ord_two_eq {p d : ℕ} (hp : 1 < p) (hd : 0 < d)
    (h1 : 2 ^ d % p = 1) (hlt : ∀ m ∈ Finset.Ioo 0 d, 2 ^ m % p ≠ 1) :
    orderOf (2 : ZMod p) = d := by
  have hiff : ∀ m : ℕ, (2 : ZMod p) ^ m = 1 ↔ 2 ^ m % p = 1 := fun m => by
    rw [show (2 : ZMod p) ^ m = ((2 ^ m : ℕ) : ZMod p) by push_cast; rfl,
      show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by simp, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq, Nat.mod_eq_of_lt hp]
  exact (orderOf_eq_iff hd).mpr ⟨(hiff d).mpr h1, fun m hm0 hmd => mt (hiff m).mp (hlt m (Finset.mem_Ioo.mpr ⟨hmd, hm0⟩))⟩

/-- Universal strict `> 1` chi-squared witness for any non-Wieferich prime `p ≥ 3` where `2` is a
primitive root mod `p`, at `c = 1` and every `α > 0`. -/
theorem statSyracuseDensity_chi_sq_gt_one_of_prim_root_nw {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hprim_nat : 2 ^ (p - 1) % p = 1 ∧ ∀ m ∈ Finset.Ioo 0 (p - 1), 2 ^ m % p ≠ 1)
    (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) :
    1 < (∑ r ∈ coprimeModP p 2,
          (statSyracuseDensity p 1 α 1 r) ^ 2 / statSyracuseDensity p 1 α 0 (r % p ^ 1)) /
        ((coprimeModP p 2).card : ℝ) := by
  have hprim : orderOf (2 : ZMod p) = p - 1 :=
    chi_sq_ord_two_eq hp.one_lt (by have := hp.two_le; omega) hprim_nat.1 hprim_nat.2
  have hc : ¬ ((p : ℤ) ∣ 1) := fun hd => hp.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) hd)
  have h2p_pos : (0 : ℝ) < (p : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hp.pos) (by norm_num)
  have hlam_pos : 0 < kirchhoffLamP p α := div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα))
  have h1_mem : (1 : ℕ) ∈ coprimeModP p 1 := coprimeModP_mem_iff.mpr ⟨by rw [pow_one]; exact hp.one_lt,
    by rw [Nat.mod_eq_of_lt hp.one_lt]; decide⟩
  have hhit_mem : oddChildModP p 1 2 1 ∈ coprimeModP p 2 := oddChildModP_mem hp hp_odd hc (by decide)
  have hmiss_mem : oddChildModP p 1 2 0 ∈ coprimeModP p 2 := oddChildModP_mem hp hp_odd hc (by decide)
  have hseed_pos : ∀ u ∈ coprimeModP p 1, 0 < statSyracuseDensity p 1 α 0 u := by
    intro u hu
    rw [statSyracuseDensity_zero]; unfold statSeedModP
    have hsum_pos : 0 < ∑ j ∈ Finset.range p, normalizedSyracuseDensity p 1 α 1 (u + j * p) := by
      refine Finset.sum_pos' (fun j hj => normalizedSyracuseDensity_nonneg_on hp hα
        (by simpa [pow_one] using lift_mem_coprimeModP hp (k := 2) (by decide) hu (Finset.mem_range.mp hj))) ?_
      have hu2 : u ∈ coprimeModP p 2 := coprimeModP_mem_iff.mpr
        ⟨lt_of_lt_of_le (coprimeModP_mem_iff.mp hu).1 (Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 2)),
          (coprimeModP_mem_iff.mp hu).2⟩
      obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := exists_shift_hit_mod_p_sq hp hp_odd hprim hnw hu2 hhit_mem
      refine ⟨0, Finset.mem_range.mpr hp.pos, ?_⟩
      simp only [zero_mul, add_zero]; unfold normalizedSyracuseDensity klLiftIter
      rw [pow_one, show (1 : ℕ) + 0 + 1 = 2 by rfl]; refine div_pos ?_ hlam_pos
      unfold klCycleSum; dsimp only
      have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(((p ^ 2).totient : ℕ) : ℝ) * α) := by
        have hD : (0 : ℝ) < ((p ^ 2).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 2)
        linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by nlinarith : -(((p ^ 2).totient : ℕ) : ℝ) * α < 0)]
      refine mul_pos (inv_pos.mpr hden_pos) (Finset.sum_pos' (fun j _ =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg h2p_pos.le _))
          (dualCP_nonneg (fun _ _ => zero_le_one) _)) ⟨j₀, Finset.mem_range.mpr hj₀_lt, ?_⟩)
      rw [hj₀_eq]
      have hd_pos : 0 < dualCP p 1 2 (fun _ => 1) (oddChildModP p 1 2 1) := by
        unfold dualCP; exact Finset.sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨1, h1_mem, by simp⟩
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos h2p_pos _)) hd_pos
    exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hp.pos)) hsum_pos
  refine (statSyracuseDensity_chi_sq_identity_and_gt_one (M := 0) (c := 1) hp hp_odd hc hα hseed_pos).2 ?_
  by_contra hconst; push Not at hconst
  have hrec : ∀ r ∈ coprimeModP p 2,
      statSyracuseDensity p 1 α 1 r =
        (2 : ℝ) ^ (-α) * statSyracuseDensity p 1 α 1 (mul2ModP p 2 r) +
          ((p : ℝ) / 2) ^ α / kirchhoffLamP p α * dualCP p 1 2 (statSyracuseDensity p 1 α 0) r := by
    intro r hr
    have h1 := statSyracuseDensity_succ (p := p) (c := 1) (α := α) (M := 0) (r := r)
    have h2 := statSyracuseDensity_succ (p := p) (c := 1) (α := α) (M := 0) (r := mul2ModP p 2 r)
    rw [show 1 + 0 + 1 = 2 by rfl] at h1 h2
    rw [h1, h2, klCycleSum_exact_recurrence hp hp_odd hα _ hr, add_div, mul_div_assoc, mul_div_right_comm]
  have hmod_hit : oddChildModP p 1 2 1 % p = oddChildModP p 1 1 0 := oddChildModP_level2_mod_p_const hp hp_odd
  have hmod_miss : oddChildModP p 1 2 0 % p = oddChildModP p 1 1 0 := oddChildModP_level2_mod_p_const hp hp_odd
  have hmod2 : mul2ModP p 2 (oddChildModP p 1 2 1) % p = mul2ModP p 2 (oddChildModP p 1 2 0) % p := by
    unfold mul2ModP
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 2 ≠ 0)),
      Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 2 ≠ 0)),
      Nat.mul_mod, hmod_hit, Nat.mul_mod (2) (oddChildModP p 1 2 0), hmod_miss]
  have h1 := hrec _ hhit_mem; have h2 := hrec _ hmiss_mem
  rw [hconst _ hhit_mem, hconst _ (mul2ModP_mem hp hp_odd hhit_mem), pow_one, hmod_hit] at h1
  rw [hconst _ hmiss_mem, hconst _ (mul2ModP_mem hp hp_odd hmiss_mem), pow_one, hmod_miss, ← hmod2] at h2
  have hd_eq : dualCP p 1 2 (statSyracuseDensity p 1 α 0) (oddChildModP p 1 2 1) =
      dualCP p 1 2 (statSyracuseDensity p 1 α 0) (oddChildModP p 1 2 0) :=
    mul_left_cancel₀ (div_pos (Real.rpow_pos_of_pos h2p_pos _) hlam_pos).ne' (by linarith)
  have hd_hit : 0 < dualCP p 1 2 (statSyracuseDensity p 1 α 0) (oddChildModP p 1 2 1) := by
    unfold dualCP
    exact Finset.sum_pos' (fun u hu => by split_ifs; exact (hseed_pos u hu).le; exact le_rfl)
      ⟨1, h1_mem, by simp [hseed_pos 1 h1_mem]⟩
  have hd_miss : dualCP p 1 2 (statSyracuseDensity p 1 α 0) (oddChildModP p 1 2 0) = 0 := by
    unfold dualCP; refine Finset.sum_eq_zero fun u hu => ?_
    split_ifs with heq
    · exfalso
      have h2m : (2 : ℤ) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) + 1 := by
        exact_mod_cast two_mul_inv2_pow_p hp_odd (k := 2)
      have h1z : (oddChildModP p 1 2 u : ℤ) = (oddChildModP p 1 2 0 : ℤ) := by exact_mod_cast heq
      rw [oddChildModP_cast_eq 1 hp u (k := 2), oddChildModP_cast_eq 1 hp 0 (k := 2)] at h1z
      have hme : ((p : ℤ) * u + 1) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ) ≡
          ((p : ℤ) * 0 + 1) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := h1z
      have hm2 := hme.mul_left 2
      have hrew : ∀ x : ℤ, (2 : ℤ) * (x * (((p ^ 2 + 1) / 2 : ℕ) : ℤ)) =
          x * ((p ^ 2 : ℕ) : ℤ) + x := fun x => by rw [mul_left_comm, h2m]; ring
      rw [hrew, hrew] at hm2
      rcases Int.modEq_iff_dvd.mp hm2 with ⟨q, hq⟩
      have hq' : (p : ℤ) * (u : ℤ) = (p : ℤ) * ((p : ℤ) * (-q - (p : ℤ) * u)) := by
        have hsq : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) := by push_cast; ring
        rw [hsq] at hq; linarith
      have hu_dvd : (p : ℤ) ∣ (u : ℤ) :=
        ⟨-q - (p : ℤ) * u, mul_left_cancel₀ (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0) hq'⟩
      have hu_dvd_nat : p ∣ u := by exact_mod_cast hu_dvd
      exact (coprimeModP_mem_iff.mp hu).2 (Nat.mod_eq_zero_of_dvd hu_dvd_nat)
    · rfl
  linarith

private lemma chi_sq_witness_for_mem (p : ℕ) (hp : p = 5 ∨ p = 11 ∨ p = 13) :
    1 < (∑ r ∈ coprimeModP p 2,
          (statSyracuseDensity p 1 (twinRootS p) 1 r) ^ 2 / statSyracuseDensity p 1 (twinRootS p) 0 (r % p ^ 1)) /
        ((coprimeModP p 2).card : ℝ) :=
  statSyracuseDensity_chi_sq_gt_one_of_prim_root_nw
    (by rcases hp with rfl | rfl | rfl <;> norm_num)
    (by rcases hp with rfl | rfl | rfl <;> norm_num)
    (twinRoot_spec (by rcases hp with rfl | rfl | rfl <;> norm_num)).1
    (by rcases hp with rfl | rfl | rfl <;>
      exact ⟨by norm_num, fun m hm => by rcases Finset.mem_Ioo.mp hm with ⟨_, _⟩; interval_cases m <;> norm_num⟩)
    (by rcases hp with rfl | rfl | rfl <;> norm_num)

/-- **Strict `> 1` chi-squared witnesses for all `p ∈ {5, 11, 13}` at `twinRootS p` (`w = twinWeightW p`).** -/
theorem statSyracuseDensity_chi_sq_witnesses_p5_p11_p13 :
    ∀ p ∈ ({5, 11, 13} : Finset ℕ),
      1 < (∑ r ∈ coprimeModP p 2,
            (statSyracuseDensity p 1 (twinRootS p) 1 r) ^ 2 /
              statSyracuseDensity p 1 (twinRootS p) 0 (r % p ^ 1)) /
          ((coprimeModP p 2).card : ℝ) := fun p hp =>
  chi_sq_witness_for_mem p (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hp)

end

end CollatzAnalytic.FiniteLevelChiSqSurrogateBarrierBase

/- APAF Bioinformatics | FiniteLevelChiSqSurrogateBarrierBase.lean | Approved | 2026-12-29 -/
