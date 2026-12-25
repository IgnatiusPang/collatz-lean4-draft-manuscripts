/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoublingCycleGapAndElevationBase

/-!
# Negative-Moment Elevation, Laplace Markov Bridge & Two-Regime Bootstrap Core (`#668`)

Principal Wall 3 Milestone `#668` module proving unconditionally across all odd primes `p ≥ 3`,
`p ∤ c`, `α > 0`, `B ≥ 2` (zero `sorry`, zero `native_decide`, zero `maxHeartbeats`,
`collatz_conjecture_closed = false`):
1. **Theorem 4 (`negative_moment_markov_fekete_floor_ge`, `linear_recurrence_uniform_bound`,
   `negative_moment_elevation_implies_fekete_floor_one`):**
   Finite-`q` negative-moment Markov & multifractal bridge `ρ_* ≥ p^{-(1 + β)/q}`, exact
   non-compounding linear recurrence bound, and `O(log(q / q₀))` elevation-to-`Q1` reduction.
2. **Theorem 5 (`laplace_markov_stretched_exp_implies_fekete_floor_one`,
   `two_regime_weak_decoupling_step`):**
   Universal polynomial-`t_*(M)` Laplace Markov bridge and exact two-regime weak-decoupling
   inequality tolerating any finite `C_corr ≥ 1`.
3. **Principal Declaration `#668`:**
   `krasikov_odometer_martingale_orthogonality_and_negative_moment_elevation_core` bundling
   Theorems 1--5 (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore

noncomputable section

open scoped BigOperators Classical
open Filter Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovDoobPolicyReversedKLBase
open CollatzAnalytic.KrasikovDoobOdometerIsometryAndMartingaleOrthogonalityBase
open CollatzAnalytic.KrasikovDoublingCycleGapAndElevationBase

/-! ## 1. Definitions & Shared Fast Helpers -/

/-- Uniform Haar negative `q`-moment `M_M(q) = E_{Haar}[h_M^{-q}]` on `coprimeModP p (1 + M)`. -/
def negMomentSyracuse (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) (q : ℝ) : ℝ :=
  (1 / ((coprimeModP p (1 + M)).card : ℝ)) *
    ∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c α M r) ^ (-q)

/-- Uniform Haar Laplace transform `φ_M(t) = E_{Haar}[exp(-t * h_M)]` on `coprimeModP p (1 + M)`. -/
def laplaceSyracuse (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  (1 / ((coprimeModP p (1 + M)).card : ℝ)) *
    ∑ r ∈ coprimeModP p (1 + M), Real.exp (-t * normalizedSyracuseDensity p c α M r)

private lemma card_coprimeModP_le_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((coprimeModP p k).card : ℝ) ≤ (p : ℝ) ^ k := by
  rw [card_coprimeModP_eq_totient hp hk, Nat.totient_prime_pow hp (by omega : 0 < k)]
  have hle : p ^ (k - 1) * (p - 1) ≤ p ^ k := by
    calc p ^ (k - 1) * (p - 1) ≤ p ^ (k - 1) * p := Nat.mul_le_mul_left _ (Nat.sub_le p 1)
      _ = p ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  exact_mod_cast hle

private lemma bddAbove_minSyracuse_rpow {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) :
    BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨M, rfl⟩
  exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
    (minSyracuseDensity_le_one hp hp_odd (not_prime_dvd_one hp) hα)
    (div_nonneg zero_le_one (Nat.cast_nonneg _))

private lemma feketeKrasikovFloor_le_one {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) :
    feketeKrasikovFloor p α ≤ 1 := by
  unfold feketeKrasikovFloor
  exact ciSup_le fun M =>
    Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd (not_prime_dvd_one hp) hα)
      (div_nonneg zero_le_one (Nat.cast_nonneg _))

private lemma negMomentSyracuse_nonneg {p M : ℕ} {α q : ℝ}
    (hpos : ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p 1 α M r) :
    0 ≤ negMomentSyracuse p 1 α M q := by
  unfold negMomentSyracuse
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hpos x hx).le _)

private lemma laplaceSyracuse_nonneg {p M : ℕ} {α t : ℝ} :
    0 ≤ laplaceSyracuse p 1 α M t := by
  unfold laplaceSyracuse
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

private lemma minSyracuse_lb_of_negMoment {p M : ℕ} {α C q β : ℝ}
    (hp : p.Prime) (hC : 0 < C) (hq : 0 < q) (hM : 1 ≤ M)
    (hpos : ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p 1 α M r)
    (hbdd : negMomentSyracuse p 1 α M q ≤ C * (p : ℝ) ^ (β * (M : ℝ))) :
    (C * (p : ℝ)) ^ (-(1 / q)) * (p : ℝ) ^ (-((1 + β) / q) * (M : ℝ)) ≤
      minSyracuseDensity p 1 α M := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [minSyracuseDensity_eq_inf' hp]
  refine Finset.le_inf' _ _ fun r hr => ?_
  have hr_pos : 0 < normalizedSyracuseDensity p 1 α M r := hpos r hr
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) :=
    Nat.cast_pos.mpr (coprimeModP_nonempty hp (by omega : 0 < 1 + M)).card_pos
  have hsingle : (normalizedSyracuseDensity p 1 α M r) ^ (-q) ≤
      ((coprimeModP p (1 + M)).card : ℝ) * negMomentSyracuse p 1 α M q := by
    unfold negMomentSyracuse
    rw [← mul_assoc, mul_one_div_cancel hcard_pos.ne', one_mul]
    exact Finset.single_le_sum (fun x hx => Real.rpow_nonneg (hpos x hx).le _) hr
  have hcard_le : ((coprimeModP p (1 + M)).card : ℝ) ≤ (p : ℝ) * (p : ℝ) ^ (M : ℝ) := by
    have h1 := card_coprimeModP_le_pow hp (by omega : 1 ≤ 1 + M)
    rw [pow_add, pow_one, ← Real.rpow_natCast (p : ℝ) M] at h1; exact h1
  have hneg_le : (normalizedSyracuseDensity p 1 α M r) ^ (-q) ≤
      (C * (p : ℝ)) * (p : ℝ) ^ ((1 + β) * (M : ℝ)) := by
    have h1 := hsingle.trans (mul_le_mul hcard_le hbdd (negMomentSyracuse_nonneg hpos)
      (mul_nonneg hp_pos.le (Real.rpow_nonneg hp_pos.le _)))
    have hpm : (p : ℝ) ^ (M : ℝ) * (p : ℝ) ^ (β * (M : ℝ)) = (p : ℝ) ^ ((1 + β) * (M : ℝ)) := by
      rw [← Real.rpow_add hp_pos]; congr 1; ring
    refine h1.trans_eq ?_
    calc (p : ℝ) * (p : ℝ) ^ (M : ℝ) * (C * (p : ℝ) ^ (β * (M : ℝ)))
        = (C * (p : ℝ)) * ((p : ℝ) ^ (M : ℝ) * (p : ℝ) ^ (β * (M : ℝ))) := by ring
      _ = (C * (p : ℝ)) * (p : ℝ) ^ ((1 + β) * (M : ℝ)) := by rw [hpm]
  have hexp_np : -(1 / q) ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_one hq.le)
  have hraise := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr_pos (-q)) hneg_le hexp_np
  have hlhs : ((normalizedSyracuseDensity p 1 α M r) ^ (-q)) ^ (-(1 / q)) =
      normalizedSyracuseDensity p 1 α M r := by
    rw [← Real.rpow_mul hr_pos.le, show -q * -(1 / q) = 1 by field_simp [hq.ne'], Real.rpow_one]
  have hrhs : ((C * (p : ℝ)) * (p : ℝ) ^ ((1 + β) * (M : ℝ))) ^ (-(1 / q)) =
      (C * (p : ℝ)) ^ (-(1 / q)) * (p : ℝ) ^ (-((1 + β) / q) * (M : ℝ)) := by
    rw [Real.mul_rpow (mul_nonneg hC.le hp_pos.le) (Real.rpow_pos_of_pos hp_pos _).le,
        ← Real.rpow_mul hp_pos.le]
    congr 2; field_simp [hq.ne']
  rw [hlhs, hrhs] at hraise; exact hraise

/-! ## 2. Theorem 4: Negative-Moment Markov Bridge & Non-Compounding Elevation -/

/-- **Theorem 4a (`negative_moment_markov_fekete_floor_ge`):**
Finite-`q` Markov & negative-`q` multifractal bridge:
`E[h_M^{-q}] ≤ C * p^{β M}` for all `M ≥ 1` implies `p^{-(1 + β) / q} ≤ feketeKrasikovFloor p α`. -/
theorem negative_moment_markov_fekete_floor_ge {p : ℕ} {α C q β : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hC : 0 < C) (hq : 0 < q) (_hβ : 0 ≤ β)
    (hpos : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p 1 α M r)
    (hbdd : ∀ M : ℕ, 1 ≤ M → negMomentSyracuse p 1 α M q ≤ C * (p : ℝ) ^ (β * (M : ℝ))) :
    (p : ℝ) ^ (-((1 + β) / q)) ≤ feketeKrasikovFloor p α := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsup_bdd := bddAbove_minSyracuse_rpow hp hp_odd hα
  refine le_of_forall_pos_lt_add fun δ₀ hδ₀ => ?_
  set base := (p : ℝ) ^ (-((1 + β) / q))
  have hbase_pos : 0 < base := Real.rpow_pos_of_pos hp_pos _
  set δ := min δ₀ (base / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  have hδ_half : δ ≤ base / 2 := min_le_right _ _
  have htgt_pos : 0 < base - δ := by linarith
  have htgt_lt : base - δ < base := by linarith
  have hlog_gap : 0 < Real.log base - Real.log (base - δ) :=
    sub_pos.mpr (Real.log_lt_log htgt_pos htgt_lt)
  set K := |Real.log ((C * (p : ℝ)) ^ (-(1 / q)))|
  set M := max 1 (Nat.ceil ((K + 1) / (Real.log base - Real.log (base - δ))) + 1)
  have hM_pos : 1 ≤ M := le_max_left _ _
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hmin_ge := minSyracuse_lb_of_negMoment hp hC hq hM_pos (hpos M hM_pos) (hbdd M hM_pos)
  have hcp_pos : 0 < (C * (p : ℝ)) ^ (-(1 / q)) := Real.rpow_pos_of_pos (mul_pos hC hp_pos) _
  have hpm_pos : 0 < (p : ℝ) ^ (-((1 + β) / q) * (M : ℝ)) := Real.rpow_pos_of_pos hp_pos _
  have hroot_le :
      ((C * (p : ℝ)) ^ (-(1 / q)) * (p : ℝ) ^ (-((1 + β) / q) * (M : ℝ))) ^ ((1 : ℝ) / (M : ℝ)) ≤
        feketeKrasikovFloor p α :=
    (Real.rpow_le_rpow (mul_nonneg hcp_pos.le hpm_pos.le) hmin_ge
      (div_nonneg zero_le_one hM_rpos.le)).trans (le_ciSup hsup_bdd ⟨M, hM_pos⟩)
  have hroot_gt : base - δ <
      ((C * (p : ℝ)) ^ (-(1 / q)) * (p : ℝ) ^ (-((1 + β) / q) * (M : ℝ))) ^ ((1 : ℝ) / (M : ℝ)) := by
    refine (Real.log_lt_log_iff htgt_pos (Real.rpow_pos_of_pos (mul_pos hcp_pos hpm_pos) _)).mp ?_
    rw [Real.log_rpow (mul_pos hcp_pos hpm_pos), Real.log_mul hcp_pos.ne' hpm_pos.ne',
        Real.log_rpow hp_pos]
    have hlog_base : Real.log base = -((1 + β) / q) * Real.log (p : ℝ) := Real.log_rpow hp_pos _
    have hM_gt : (K + 1) / (Real.log base - Real.log (base - δ)) < (M : ℝ) := by
      have h1 : Nat.ceil ((K + 1) / (Real.log base - Real.log (base - δ))) < M := by
        have := le_max_right 1 (Nat.ceil ((K + 1) / (Real.log base - Real.log (base - δ))) + 1); omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
    have hK_lt : K / (M : ℝ) < Real.log base - Real.log (base - δ) := by
      have hmul : K + 1 < (M : ℝ) * (Real.log base - Real.log (base - δ)) :=
        (div_lt_iff₀ hlog_gap).mp hM_gt
      rw [div_lt_iff₀ hM_rpos]; linarith
    have hneg_le : -K ≤ Real.log ((C * (p : ℝ)) ^ (-(1 / q))) := neg_abs_le _
    have hrew : (1 : ℝ) / (M : ℝ) * (Real.log ((C * (p : ℝ)) ^ (-(1 / q))) +
          -((1 + β) / q) * (M : ℝ) * Real.log (p : ℝ)) =
        Real.log ((C * (p : ℝ)) ^ (-(1 / q))) / (M : ℝ) + Real.log base := by
      rw [hlog_base]; field_simp [hM_rpos.ne']
    rw [hrew]
    have hd_le : -K / (M : ℝ) ≤ Real.log ((C * (p : ℝ)) ^ (-(1 / q))) / (M : ℝ) :=
      div_le_div_of_nonneg_right hneg_le hM_rpos.le
    rw [neg_div] at hd_le
    linarith
  linarith

/-- **Theorem 4b (`linear_recurrence_uniform_bound`):**
Every contractive linear recurrence `u(n + 1) ≤ A + θ * u(n)` (`0 ≤ θ < 1`, `0 ≤ A`) stays
uniformly bounded by `A / (1 - θ) + u(0)`. -/
theorem linear_recurrence_uniform_bound {A θ : ℝ} {u : ℕ → ℝ}
    (hA : 0 ≤ A) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hu0 : 0 ≤ u 0) (hrec : ∀ n : ℕ, u (n + 1) ≤ A + θ * u n) :
    ∀ n : ℕ, u n ≤ A / (1 - θ) + u 0 := by
  intro n
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt
  induction n with
  | zero => linarith [div_nonneg hA h1θ.le]
  | succ n ih =>
      have h1 : A + θ * u n ≤ A + θ * (A / (1 - θ) + u 0) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hθ_nn)
      have h2 : A + θ * (A / (1 - θ) + u 0) ≤ A / (1 - θ) + u 0 := by
        have heq : A + θ * (A / (1 - θ)) = A / (1 - θ) := by field_simp [h1θ.ne']; ring
        nlinarith
      exact (hrec n).trans (h1.trans h2)

/-- Helper: one doubling induction step from `q / 2` to `q` via `linear_recurrence_uniform_bound`. -/
private lemma negMoment_doubling_step {p : ℕ} {α q C_half A θ : ℝ}
    (hCn_pos : 0 < C_half) (hA : 0 ≤ A) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hpos : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p 1 α M r)
    (hprev : ∀ M : ℕ, 1 ≤ M → negMomentSyracuse p 1 α M (q / 2) ≤ C_half)
    (hstep : ∀ M : ℕ, 1 ≤ M →
      negMomentSyracuse p 1 α (M + 1) q ≤
        A * (negMomentSyracuse p 1 α M (q / 2)) ^ 2 + θ * negMomentSyracuse p 1 α M q) :
    ∃ C_next : ℝ, 0 < C_next ∧ ∀ M : ℕ, 1 ≤ M → negMomentSyracuse p 1 α M q ≤ C_next := by
  let u : ℕ → ℝ := fun k => negMomentSyracuse p 1 α (k + 1) q
  have hu0_nn : 0 ≤ u 0 := negMomentSyracuse_nonneg (hpos 1 le_rfl)
  have hrec : ∀ k : ℕ, u (k + 1) ≤ A * C_half ^ 2 + θ * u k := fun k => by
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hs : u (k + 1) ≤ A * (negMomentSyracuse p 1 α (k + 1) (q / 2)) ^ 2 + θ * u k := hstep (k + 1) hk1
    have hp_nn : 0 ≤ negMomentSyracuse p 1 α (k + 1) (q / 2) :=
      negMomentSyracuse_nonneg (hpos (k + 1) hk1)
    have hp_le : negMomentSyracuse p 1 α (k + 1) (q / 2) ≤ C_half := hprev (k + 1) hk1
    have hsq : (negMomentSyracuse p 1 α (k + 1) (q / 2)) ^ 2 ≤ C_half ^ 2 := by
      nlinarith [hCn_pos]
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left hsq hA) le_rfl)
  have hbd := linear_recurrence_uniform_bound (mul_nonneg hA (sq_nonneg C_half)) hθ_nn hθ_lt hu0_nn hrec
  refine ⟨A * C_half ^ 2 / (1 - θ) + u 0 + 1, ?_, fun M hM => ?_⟩
  · have hdiv_nn : 0 ≤ A * C_half ^ 2 / (1 - θ) :=
      div_nonneg (mul_nonneg hA (sq_nonneg C_half)) (sub_pos.mpr hθ_lt).le
    linarith
  · have h1 := hbd (M - 1)
    have hM_eq : M - 1 + 1 = M := Nat.sub_add_cancel hM
    change negMomentSyracuse p 1 α (M - 1 + 1) q ≤ _ at h1
    rw [hM_eq] at h1
    linarith

/-- **Theorem 4c (`negative_moment_elevation_implies_fekete_floor_one`):**
Base tiny-`q₀` negative-moment boundedness plus non-compounding doubling elevation forces
`feketeKrasikovFloor p α = 1` in `O(log(q / q₀))` finite doublings (zero `M`-compounding). -/
theorem negative_moment_elevation_implies_fekete_floor_one {p : ℕ} {α q₀ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hq₀ : 0 < q₀)
    (hpos : ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p 1 α M r)
    (hbase : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ M : ℕ, 1 ≤ M → negMomentSyracuse p 1 α M q₀ ≤ C₀)
    (helev : ∀ q : ℝ, 0 < q → ∃ A θ : ℝ, 0 ≤ A ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ M : ℕ, 1 ≤ M →
        negMomentSyracuse p 1 α (M + 1) q ≤
          A * (negMomentSyracuse p 1 α M (q / 2)) ^ 2 + θ * negMomentSyracuse p 1 α M q) :
    feketeKrasikovFloor p α = 1 := by
  have hall_doub : ∀ n : ℕ, ∃ C_n : ℝ, 0 < C_n ∧
      ∀ M : ℕ, 1 ≤ M → negMomentSyracuse p 1 α M ((2 : ℝ) ^ n * q₀) ≤ C_n := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
        obtain ⟨C_n, hCn_pos, hCn⟩ := ih
        have hq_pos : 0 < (2 : ℝ) ^ (n + 1) * q₀ := mul_pos (pow_pos (by norm_num) _) hq₀
        obtain ⟨A, θ, hA, hθ_nn, hθ_lt, hstep⟩ := helev ((2 : ℝ) ^ (n + 1) * q₀) hq_pos
        have hq_half : (2 : ℝ) ^ (n + 1) * q₀ / 2 = (2 : ℝ) ^ n * q₀ := by rw [pow_succ]; ring
        have hprev : ∀ M : ℕ, 1 ≤ M → negMomentSyracuse p 1 α M (((2 : ℝ) ^ (n + 1) * q₀) / 2) ≤ C_n := by
          intro M hM; rw [hq_half]; exact hCn M hM
        exact negMoment_doubling_step hCn_pos hA hθ_nn hθ_lt hpos hprev hstep
  have hle1 : feketeKrasikovFloor p α ≤ 1 := feketeKrasikovFloor_le_one hp hp_odd hα
  have hge1 : 1 ≤ feketeKrasikovFloor p α := by
    refine le_of_forall_pos_lt_add fun δ₀ hδ₀ => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    set δ := min δ₀ (1 / 2)
    have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
    have hδ_le : δ ≤ δ₀ := min_le_left _ _
    have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
    have hneg_pos : 0 < -Real.log (1 - δ) := by
      linarith [Real.log_neg (by linarith : 0 < 1 - δ) (by linarith : 1 - δ < 1)]
    set n := Nat.ceil (Real.log (p : ℝ) / (q₀ * (-Real.log (1 - δ)))) + 1
    have hq_pos : 0 < (2 : ℝ) ^ n * q₀ := mul_pos (pow_pos (by norm_num) _) hq₀
    have h2n_ge : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
    have hq_big : Real.log (p : ℝ) / (-Real.log (1 - δ)) < (2 : ℝ) ^ n * q₀ := by
      have h1 : Real.log (p : ℝ) / (q₀ * (-Real.log (1 - δ))) < (n : ℝ) := by
        have : Nat.ceil (Real.log (p : ℝ) / (q₀ * (-Real.log (1 - δ)))) < n := by omega
        exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast this)
      have h2 := lt_of_lt_of_le h1 h2n_ge
      rw [div_lt_iff₀ hneg_pos]
      have := (div_lt_iff₀ (mul_pos hq₀ hneg_pos)).mp h2
      linarith
    obtain ⟨C_n, hCn_pos, hCn⟩ := hall_doub n
    have hfloor_ge := negative_moment_markov_fekete_floor_ge hp hp_odd hα hCn_pos
      hq_pos le_rfl hpos (fun M hM => by simpa using hCn M hM)
    have hbase_gt : 1 - δ < (p : ℝ) ^ (-((1 + 0) / ((2 : ℝ) ^ n * q₀))) := by
      refine (Real.log_lt_log_iff (by linarith) (Real.rpow_pos_of_pos hp_pos _)).mp ?_
      rw [Real.log_rpow hp_pos, add_zero]
      have hmul : Real.log (p : ℝ) < (2 : ℝ) ^ n * q₀ * (-Real.log (1 - δ)) :=
        (div_lt_iff₀ hneg_pos).mp hq_big
      rw [show -(1 / ((2 : ℝ) ^ n * q₀)) * Real.log (p : ℝ) =
          -(Real.log (p : ℝ) / ((2 : ℝ) ^ n * q₀)) by ring]
      have hdiv : Real.log (p : ℝ) / ((2 : ℝ) ^ n * q₀) < -Real.log (1 - δ) :=
        (div_lt_iff₀ hq_pos).mpr (by linarith)
      linarith
    linarith
  exact le_antisymm hle1 hge1

/-! ## 3. Theorem 5: Polynomial-`t_*(M)` Laplace Markov Bridge & Weak Decoupling -/

/-- Helper: pointwise Markov lower bound `1 / t_*(M) ≤ minSyracuseDensity p 1 α M`. -/
private lemma laplace_min_lb {p M : ℕ} {α C κ δ : ℝ}
    (hp : p.Prime) (hC : 0 < C) (hκ : 0 < κ) (hδ : 0 < δ) (hM : 2 ≤ M)
    (hlap : ∀ t : ℝ, 0 ≤ t → laplaceSyracuse p 1 α M t ≤ C * Real.exp (-κ * t ^ δ)) :
    1 / (((2 * (M : ℝ) * Real.log (p : ℝ) + max 0 (Real.log C) + 1) / κ) ^ (1 / δ)) ≤
      minSyracuseDensity p 1 α M := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hLC_nn : 0 ≤ max 0 (Real.log C) := le_max_left _ _
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set L_C := max 0 (Real.log C)
  have harg_pos : 0 < (2 * (M : ℝ) * Real.log (p : ℝ) + L_C + 1) / κ :=
    div_pos (by nlinarith) hκ
  set tM : ℝ := ((2 * (M : ℝ) * Real.log (p : ℝ) + L_C + 1) / κ) ^ (1 / δ)
  have htM_pos : 0 < tM := Real.rpow_pos_of_pos harg_pos _
  have htM_pow : tM ^ δ = (2 * (M : ℝ) * Real.log (p : ℝ) + L_C + 1) / κ := by
    dsimp [tM]; rw [← Real.rpow_mul harg_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
  rw [minSyracuseDensity_eq_inf' hp]
  refine Finset.le_inf' _ _ fun r hr => ?_
  by_contra hlt; push Not at hlt
  have hprod_lt : tM * normalizedSyracuseDensity p 1 α M r < 1 := by
    have := mul_lt_mul_of_pos_left hlt htM_pos
    rwa [mul_one_div_cancel htM_pos.ne'] at this
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-tM * normalizedSyracuseDensity p 1 α M r) :=
    Real.exp_le_exp.mpr (by linarith)
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) :=
    Nat.cast_pos.mpr (coprimeModP_nonempty hp (by omega : 0 < 1 + M)).card_pos
  have hsingle : Real.exp (-1) ≤ ((coprimeModP p (1 + M)).card : ℝ) * laplaceSyracuse p 1 α M tM := by
    unfold laplaceSyracuse
    rw [← mul_assoc, mul_one_div_cancel hcard_pos.ne', one_mul]
    have hsum_ge : Real.exp (-tM * normalizedSyracuseDensity p 1 α M r) ≤
        ∑ x ∈ coprimeModP p (1 + M), Real.exp (-tM * normalizedSyracuseDensity p 1 α M x) :=
      Finset.single_le_sum
        (f := fun x => Real.exp (-tM * normalizedSyracuseDensity p 1 α M x))
        (fun x _ => (Real.exp_pos (-tM * normalizedSyracuseDensity p 1 α M x)).le) hr
    exact hexp_ge.trans hsum_ge
  have hcard_le : ((coprimeModP p (1 + M)).card : ℝ) ≤
      Real.exp (((1 + M : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    have h1 := card_coprimeModP_le_pow hp (by omega : 1 ≤ 1 + M)
    have h2 : (p : ℝ) ^ (1 + M) = Real.exp (((1 + M : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (p : ℝ)), mul_comm]
    linarith
  have hC_le : C ≤ Real.exp L_C := by
    calc C = Real.exp (Real.log C) := (Real.exp_log hC).symm
      _ ≤ Real.exp L_C := Real.exp_le_exp.mpr (le_max_right _ _)
  have hupper : ((coprimeModP p (1 + M)).card : ℝ) * laplaceSyracuse p 1 α M tM ≤
      Real.exp (((1 + M : ℕ) : ℝ) * Real.log (p : ℝ) + L_C - κ * tM ^ δ) := by
    calc ((coprimeModP p (1 + M)).card : ℝ) * laplaceSyracuse p 1 α M tM
        ≤ Real.exp (((1 + M : ℕ) : ℝ) * Real.log (p : ℝ)) * (C * Real.exp (-κ * tM ^ δ)) :=
          mul_le_mul hcard_le (hlap tM htM_pos.le) laplaceSyracuse_nonneg (Real.exp_pos _).le
      _ ≤ Real.exp (((1 + M : ℕ) : ℝ) * Real.log (p : ℝ)) * (Real.exp L_C * Real.exp (-κ * tM ^ δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (((1 + M : ℕ) : ℝ) * Real.log (p : ℝ) + L_C - κ * tM ^ δ) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hcomb := hsingle.trans hupper
  have hexp_lt : ((1 + M : ℕ) : ℝ) * Real.log (p : ℝ) + L_C - κ * tM ^ δ < -1 := by
    rw [htM_pow, mul_div_cancel₀ _ hκ.ne']; push_cast
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  exact absurd (Real.exp_le_exp.mp hcomb) (by linarith)

/-- Helper: `(1 / δ) * log (c1 * M + c0) / M → 0` as `M → ∞`. -/
private lemma log_linear_div_tendsto_zero {c1 c0 δ : ℝ}
    (hc1 : 0 < c1) (hc0 : 0 < c0) (hδ : 0 < δ) :
    Tendsto (fun M : ℕ => (1 / δ) * Real.log (c1 * (M : ℝ) + c0) / (M : ℝ)) atTop (nhds 0) := by
  refine squeeze_zero_norm'
    (a := fun M : ℕ => (1 / δ) * (Real.log (c1 + c0) / (M : ℝ) + Real.log (M : ℝ) / (M : ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (1 / c1) + 1))] with M hM
    have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have harg_pos : 0 < c1 * (M : ℝ) + c0 := by nlinarith
    have harg_le : c1 * (M : ℝ) + c0 ≤ (c1 + c0) * (M : ℝ) := by nlinarith
    have hlog_le : Real.log (c1 * (M : ℝ) + c0) ≤ Real.log (c1 + c0) + Real.log (M : ℝ) := by
      calc Real.log (c1 * (M : ℝ) + c0)
          ≤ Real.log ((c1 + c0) * (M : ℝ)) := Real.log_le_log harg_pos harg_le
        _ = Real.log (c1 + c0) + Real.log (M : ℝ) :=
            Real.log_mul (by linarith) hM_rpos.ne'
    have hM_ge_inv : 1 / c1 ≤ (M : ℝ) := by
      have hceil : Nat.ceil (1 / c1) ≤ M :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hM)
      exact (Nat.le_ceil (1 / c1)).trans (by exact_mod_cast hceil)
    have hge1_arg : 1 ≤ c1 * (M : ℝ) + c0 := by
      have h1 : 1 ≤ c1 * (M : ℝ) := by have := (div_le_iff₀ hc1).mp hM_ge_inv; linarith
      linarith
    have hnn_log : 0 ≤ Real.log (c1 * (M : ℝ) + c0) := Real.log_nonneg hge1_arg
    have hnn : 0 ≤ (1 / δ) * Real.log (c1 * (M : ℝ) + c0) / (M : ℝ) :=
      div_nonneg (mul_nonneg (div_nonneg zero_le_one hδ.le) hnn_log) hM_rpos.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [show (1 / δ) * (Real.log (c1 + c0) / (M : ℝ) + Real.log (M : ℝ) / (M : ℝ)) =
        (1 / δ) * (Real.log (c1 + c0) + Real.log (M : ℝ)) / (M : ℝ) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le (div_nonneg zero_le_one hδ.le)) hM_rpos.le
  · have h1 : Tendsto (fun M : ℕ => Real.log (c1 + c0) / (M : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun M : ℕ => Real.log (M : ℝ) / (M : ℝ)) atTop (nhds 0) := by
      have hr := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
      exact hr.congr fun M => by simp
    simpa using (tendsto_const_nhds (x := (1 / δ))).mul (h1.add h2)

/-- **Theorem 5a (`laplace_markov_stretched_exp_implies_fekete_floor_one`):**
Any uniform stretched-exponential Laplace tail `φ_M(t) ≤ C * exp(-κ * t^δ)` implies
`feketeKrasikovFloor p α = 1` via polynomial `t_*(M)`. -/
theorem laplace_markov_stretched_exp_implies_fekete_floor_one {p : ℕ} {α C κ δ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hC : 0 < C) (hκ : 0 < κ) (hδ : 0 < δ)
    (hlap : ∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, 0 ≤ t →
      laplaceSyracuse p 1 α M t ≤ C * Real.exp (-κ * t ^ δ)) :
    feketeKrasikovFloor p α = 1 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hsup_bdd := bddAbove_minSyracuse_rpow hp hp_odd hα
  have hle1 : feketeKrasikovFloor p α ≤ 1 := feketeKrasikovFloor_le_one hp hp_odd hα
  have hge1 : 1 ≤ feketeKrasikovFloor p α := by
    refine le_of_forall_pos_lt_add fun η₀ hη₀ => ?_
    set η := min η₀ (1 / 2)
    have hη : 0 < η := lt_min hη₀ (by norm_num)
    have hη_le : η ≤ η₀ := min_le_left _ _
    have hη_half : η ≤ 1 / 2 := min_le_right _ _
    have hneg_pos : 0 < -Real.log (1 - η) := by
      linarith [Real.log_neg (by linarith : 0 < 1 - η) (by linarith : 1 - η < 1)]
    set L_C := max 0 (Real.log C)
    have hLC_nn : 0 ≤ L_C := le_max_left _ _
    set c1 := 2 * Real.log (p : ℝ) / κ
    set c0 := (L_C + 1) / κ
    have hc1 : 0 < c1 := div_pos (by linarith) hκ
    have hc0 : 0 < c0 := div_pos (by linarith) hκ
    have hlin := log_linear_div_tendsto_zero hc1 hc0 hδ
    obtain ⟨M, hM_lt, hM2⟩ := ((hlin.eventually (gt_mem_nhds hneg_pos)).and (eventually_ge_atTop 2)).exists
    have hM1 : 1 ≤ M := by omega
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have harg_eq : (2 * (M : ℝ) * Real.log (p : ℝ) + L_C + 1) / κ = c1 * (M : ℝ) + c0 := by
      dsimp [c1, c0]; ring
    have harg_pos : 0 < c1 * (M : ℝ) + c0 := by nlinarith
    have hroot_pos : 0 < (1 / ((c1 * (M : ℝ) + c0) ^ (1 / δ))) :=
      div_pos one_pos (Real.rpow_pos_of_pos harg_pos _)
    have hroot_gt : 1 - η < (1 / ((c1 * (M : ℝ) + c0) ^ (1 / δ))) ^ ((1 : ℝ) / (M : ℝ)) := by
      refine (Real.log_lt_log_iff (by linarith) (Real.rpow_pos_of_pos hroot_pos _)).mp ?_
      rw [Real.log_rpow hroot_pos,
          Real.log_div one_ne_zero (Real.rpow_pos_of_pos harg_pos _).ne',
          Real.log_one, zero_sub, Real.log_rpow harg_pos]
      have hrew : (1 : ℝ) / (M : ℝ) * -(1 / δ * Real.log (c1 * (M : ℝ) + c0)) =
          -((1 / δ) * Real.log (c1 * (M : ℝ) + c0) / (M : ℝ)) := by ring
      rw [hrew]; linarith
    have hlb : 1 / ((c1 * (M : ℝ) + c0) ^ (1 / δ)) ≤ minSyracuseDensity p 1 α M := by
      rw [← harg_eq]; exact laplace_min_lb hp hC hκ hδ hM2 (hlap M hM1)
    have hroot_le : (1 / ((c1 * (M : ℝ) + c0) ^ (1 / δ))) ^ ((1 : ℝ) / (M : ℝ)) ≤
        feketeKrasikovFloor p α :=
      (Real.rpow_le_rpow hroot_pos.le hlb (div_nonneg zero_le_one hM_rpos.le)).trans
        (le_ciSup hsup_bdd ⟨M, hM1⟩)
    linarith
  exact le_antisymm hle1 hge1

/-- **Theorem 5b (`two_regime_weak_decoupling_step`):**
Any finite correlation factor `C_corr ≥ 1` is absorbed once `θ * S_δ > 1` for all `t ≥ T₀`. -/
theorem two_regime_weak_decoupling_step {C_corr κ δ θ S_δ : ℝ}
    (hC : 1 ≤ C_corr) (hκ : 0 < κ) (hδ : 0 < δ) (_hθ : 0 < θ) (_hS : 0 < S_δ)
    (hgt : 1 < θ * S_δ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      C_corr * Real.exp (-κ * θ * S_δ * t ^ δ) ≤ Real.exp (-κ * t ^ δ) := by
  have hmargin : 0 < κ * (θ * S_δ - 1) := mul_pos hκ (sub_pos.mpr hgt)
  have hlogC : 0 ≤ Real.log C_corr := Real.log_nonneg hC
  set A : ℝ := (Real.log C_corr + 1) / (κ * (θ * S_δ - 1))
  have hA_pos : 0 < A := by positivity
  refine ⟨A ^ (1 / δ), Real.rpow_pos_of_pos hA_pos _, fun t ht => ?_⟩
  have htd_ge : A ≤ t ^ δ := by
    calc A = (A ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ t ^ δ := Real.rpow_le_rpow (Real.rpow_pos_of_pos hA_pos _).le ht hδ.le
  have hineq : Real.log C_corr ≤ κ * (θ * S_δ - 1) * t ^ δ := by
    have h1 := mul_le_mul_of_nonneg_left htd_ge hmargin.le
    rw [mul_div_cancel₀ _ hmargin.ne'] at h1
    linarith
  calc C_corr * Real.exp (-κ * θ * S_δ * t ^ δ)
      = Real.exp (Real.log C_corr + (-κ * θ * S_δ * t ^ δ)) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ Real.exp (-κ * t ^ δ) := Real.exp_le_exp.mpr (by linarith)

/-! ## 4. Principal Declaration `#668` -/

/-- **Principal Declaration `#668`
(`krasikov_odometer_martingale_orthogonality_and_negative_moment_elevation_core`):**
Bundles unconditional all-odd-prime exact full-wrap `k ≤ B - 1` policy independence, rigid
`p`-adic odometer shift valuation isometry, exact ultrametric martingale-difference cross-level
orthogonality and finite-cutoff bilinear elevation bound, doubling-cycle shift identity and
sublinear-gap-to-`Q1` equivalence, negative-moment Markov/multifractal bridge and
non-compounding elevation-to-`Q1` reduction, polynomial-`t_*(M)` Laplace Markov bridge, and
two-regime weak-decoupling inequality (`collatz_conjecture_closed = false`). -/
theorem krasikov_odometer_martingale_orthogonality_and_negative_moment_elevation_core :
    (∀ {p B k : ℕ} {c : ℤ} {α : ℝ} {σ₁ σ₂ : ℕ → ℕ} {u : ℕ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsLiftPolicy p B σ₁ → IsLiftPolicy p B σ₂ → k ≤ B - 1 → u ∈ coprimeModP p B →
      klPolicyIter p c B α σ₁ k (fun _ => 1) u =
        klPolicyIter p c B α σ₂ k (fun _ => 1) u) ∧
    (∀ {p Δ : ℕ} {u : ℤ}, p.Prime → 1 ≤ Δ → p ∣ (2 ^ Δ - 1) →
      odometerShiftInt p Δ u ≠ u ∧
      padicValInt p (odometerShiftInt p Δ u - u) + 1 = padicValNat p (2 ^ Δ - 1)) ∧
    (∀ {p B c₁ c₂ k₀ : ℕ} {ψ : ℕ → ℕ} {ρ_tail : ℝ} (F G : ℕ → ℝ),
      p.Prime → 1 ≤ k₀ → k₀ ≤ B → IsFiltrationPreservingBij p B c₁ c₂ ψ →
      (∀ u ∈ classModP p B c₁, 0 ≤ F u) → (∀ v ∈ classModP p B c₂, 0 ≤ G v) →
      0 ≤ ρ_tail →
      (∀ k ∈ Finset.Icc (k₀ + 1) B,
        meanClassModP p B c₁ (fun u =>
          martDiffClassModP p B c₁ k F u * martDiffClassModP p B c₁ k (fun x => G (ψ x)) u) ≤
        ρ_tail * Real.sqrt (
          meanClassModP p B c₁ (fun u => martDiffClassModP p B c₁ k F u ^ 2) *
          meanClassModP p B c₁ (fun u => martDiffClassModP p B c₁ k (fun x => G (ψ x)) u ^ 2))) →
      meanClassModP p B c₁ (fun u => F u * G (ψ u)) ≤
        (p : ℝ) ^ (k₀ - 1) * meanClassModP p B c₁ F * meanClassModP p B c₂ G +
        ρ_tail * Real.sqrt (meanClassModP p B c₁ (fun u => F u ^ 2) *
          meanClassModP p B c₂ (fun v => G v ^ 2))) ∧
    (∀ {p : ℕ} {α : ℝ}, p.Prime → p % 2 = 1 → 0 < α →
      (∀ τ : ℝ, 0 < τ → τ < 1 → ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀, ∃ G : ℕ,
        (G : ℝ) ≤ ε * (M : ℝ) ∧
        ∀ r ∈ coprimeModP p (1 + M), ∃ j ≤ G,
          τ ≤ normalizedSyracuseDensity p 1 α M (mul2PowP p (1 + M) j r)) →
      feketeKrasikovFloor p α = 1) ∧
    (∀ {p : ℕ} {α q₀ : ℝ}, p.Prime → p % 2 = 1 → 0 < α → 0 < q₀ →
      (∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p 1 α M r) →
      (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ M : ℕ, 1 ≤ M → negMomentSyracuse p 1 α M q₀ ≤ C₀) →
      (∀ q : ℝ, 0 < q → ∃ A θ : ℝ, 0 ≤ A ∧ 0 ≤ θ ∧ θ < 1 ∧
        ∀ M : ℕ, 1 ≤ M →
          negMomentSyracuse p 1 α (M + 1) q ≤
            A * (negMomentSyracuse p 1 α M (q / 2)) ^ 2 + θ * negMomentSyracuse p 1 α M q) →
      feketeKrasikovFloor p α = 1) ∧
    (∀ {p : ℕ} {α C κ δ : ℝ}, p.Prime → p % 2 = 1 → 0 < α → 0 < C → 0 < κ → 0 < δ →
      (∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, 0 ≤ t →
        laplaceSyracuse p 1 α M t ≤ C * Real.exp (-κ * t ^ δ)) →
      feketeKrasikovFloor p α = 1) ∧
    (∀ {C_corr κ δ θ S_δ : ℝ}, 1 ≤ C_corr → 0 < κ → 0 < δ → 0 < θ → 0 < S_δ → 1 < θ * S_δ →
      ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        C_corr * Real.exp (-κ * θ * S_δ * t ^ δ) ≤ Real.exp (-κ * t ^ δ)) :=
  ⟨fun hp ho hc hB hα h1 h2 hk hu =>
     klPolicyIter_policy_indep_of_lt hp ho hc hB hα h1 h2 hk hu,
   fun hp hΔ hdvd => padic_odometer_shift_valuation_isometry hp hΔ hdvd,
   fun F G hp hk₀1 hk₀B hψ hF hG hρ htail =>
     ultrametric_bilinear_cutoff_bound hp hk₀1 hk₀B hψ F G hF hG hρ htail,
   fun hp ho hα hgap => doubling_cycle_sublinear_gap_implies_fekete_floor_one hp ho hα hgap,
   fun hp ho hα hq₀ hpos hbase helev =>
     negative_moment_elevation_implies_fekete_floor_one hp ho hα hq₀ hpos hbase helev,
   fun hp ho hα hC hκ hδ hlap =>
     laplace_markov_stretched_exp_implies_fekete_floor_one hp ho hα hC hκ hδ hlap,
   fun hC hκ hδ hθ hS hgt => two_regime_weak_decoupling_step hC hκ hδ hθ hS hgt⟩

end

end CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore

-- APAF Bioinformatics | KrasikovNegativeMomentElevationAndBootstrapCore.lean | Approved | 2026-12-25
