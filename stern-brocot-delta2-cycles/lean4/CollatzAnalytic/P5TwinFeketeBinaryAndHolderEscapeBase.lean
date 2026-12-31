/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseMinEntropyTransitionBase
import CollatzAnalytic.TwinRootElementaryBoundsBase
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# `p = 5` Twin-Root Binary Fekete Dichotomy and Pure-`Finset` Hölder Escape (`SB #754` Pillar 3)

Unconditional formalisation (reusing `CollatzAnalytic.odd_prime_uniform_floor_implies_fekete_eq_one`
from `SyracuseMinEntropyTransitionBase.lean` without cloning) of:
1. Non-vacuity and explicit `BddAbove` witness (upper bound `1`) for `p5_twin`
   (`p = 5`, `c = 1`, `α = twinRootS 5`).
2. Binary Fekete spectral dichotomy:
   - `p5_twin_uniform_floor_implies_fekete_eq_one`: uniform positive lower floor implies
     `feketeKrasikovFloor 5 (twinRootS 5) = 1`;
   - `p5_twin_subunit_decay_implies_fekete_lt_one`: for all `C > 0` and `0 < c < 1`,
     `minSyracuseDensity ≤ C * c^M` implies `feketeKrasikovFloor 5 (twinRootS 5) ≤ c < 1`
     with zero positivity hypothesis (`hpos`).
3. Pure-`Finset` Markov/transfer positive-escape floor lemma (`transfer_bulk_escape_floor`).
4. Pure-`Finset` Hölder `L^q` bulk-escape lower bound (`lq_bulk_escape_lower_bound`), exact
   `q = 3/2, q' = 3` critical threshold (`holder_three_halves_threshold_iff`), and sharp
   Paley-Zygmund finite two-point zero-set ceiling witness
   (`paley_zygmund_two_point_zero_set_sharpness`).
5. Explicit non-vacuity witnesses for every conditional hypothesis.

Attribution: credits `rStation collatz_489` and `collatz_491` by `cassian_mahler` for the prose
`5x + 1` Kontorovich-Lagarias lower exponent `>= s_*(5)`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero `sorry`, zero `native_decide`, zero `maxHeartbeats`, zero `MeasureTheory`, zero `Padic`,
zero legacy `#613/#614/#689` hubs.
-/

namespace CollatzAnalytic

open scoped BigOperators
open Filter Real
open CollatzAnalytic.TwinRootElementaryBoundsBase
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase

/-! ## Section 1: `p = 5` Twin-Root Non-Vacuity, `BddAbove`, and Binary Fekete Dichotomy -/

/-- Non-vacuity and explicit `BddAbove` witness (by `1`) for `p = 5` at `α = twinRootS 5`. -/
theorem p5_twin_nonvacuity_and_bddAbove :
    0 < twinRootS 5 ∧ twinRootS 5 < 1 ∧
    (∀ M : ℕ, 1 ≤ M →
      1 ∈ coprimeModP 5 (1 + M) ∧
      0 ≤ minSyracuseDensity 5 1 (twinRootS 5) M ∧
      minSyracuseDensity 5 1 (twinRootS 5) M ≤ 1) ∧
    BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity 5 1 (twinRootS 5) M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
  have hs := twinRoot_spec (p := 5) (by decide)
  have hmem : ∀ M : ℕ, 1 ≤ M → 1 ∈ coprimeModP 5 (1 + M) := fun M _ =>
    coprimeModP_mem_iff.mpr ⟨by
      have hpow : 5 ^ 1 ≤ 5 ^ (1 + M) := Nat.pow_le_pow_right (by decide) (by omega)
      omega, by decide⟩
  have hnn : ∀ M : ℕ, 0 ≤ minSyracuseDensity 5 1 (twinRootS 5) M := fun _ =>
    minSyracuseDensity_nonneg (by decide : Nat.Prime 5) hs.1
  have hle1 : ∀ M : ℕ, minSyracuseDensity 5 1 (twinRootS 5) M ≤ 1 := fun _ =>
    minSyracuseDensity_le_one (by decide : Nat.Prime 5) (by decide) (by decide) hs.1
  refine ⟨hs.1, hs.2.1, fun M hM => ⟨hmem M hM, hnn M, hle1 M⟩, ⟨1, ?_⟩⟩
  rintro _ ⟨M, rfl⟩
  exact Real.rpow_le_one (hnn M.1) (hle1 M.1) (by positivity)

/-- Positive Fekete bridge for `p5_twin`: reuses
`CollatzAnalytic.odd_prime_uniform_floor_implies_fekete_eq_one` directly (zero cloning). -/
theorem p5_twin_uniform_floor_implies_fekete_eq_one
    (hfloor : ∃ l : ℝ, 0 < l ∧
      ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP 5 (1 + M),
        l ≤ normalizedSyracuseDensity 5 1 (twinRootS 5) M r) :
    feketeKrasikovFloor 5 (twinRootS 5) = 1 :=
  odd_prime_uniform_floor_implies_fekete_eq_one
    (by decide : Nat.Prime 5) (by decide : 5 % 2 = 1) (twinRoot_spec (p := 5) (by decide)).1 hfloor

private lemma minSyracuseDensity_pow_le_mul {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ (1 : ℤ))) (hα : 0 < α)
    {M : ℕ} (hM : 1 ≤ M) :
    ∀ q : ℕ, 1 ≤ q →
      (minSyracuseDensity p 1 α M) ^ q ≤ minSyracuseDensity p 1 α (q * M)
  | 0, hq => by omega
  | 1, _ => by simp
  | q + 2, _ => by
      have ih := minSyracuseDensity_pow_le_mul hp hp_odd hc hα hM (q + 1) (by omega)
      have hsm := minSyracuseDensity_supermult hp hp_odd hc hα
        (M₁ := (q + 1) * M) (M₂ := M) (by nlinarith) hM
      rw [show (q + 2) * M = (q + 1) * M + M by ring, pow_succ]
      exact (mul_le_mul_of_nonneg_right ih (minSyracuseDensity_nonneg hp hα)).trans hsm

/-- Negative Fekete bridge for `p5_twin` (zero `hpos` assumption): any sub-unit exponential
upper bound `minSyracuseDensity 5 1 (twinRootS 5) M ≤ C * c ^ M` (`C > 0`, `0 < c < 1`)
forces `feketeKrasikovFloor 5 (twinRootS 5) ≤ c < 1`. -/
theorem p5_twin_subunit_decay_implies_fekete_lt_one
    (C c : ℝ) (hC : 0 < C) (hc0 : 0 < c) (hc1 : c < 1)
    (hdec : ∀ M : ℕ, 1 ≤ M → minSyracuseDensity 5 1 (twinRootS 5) M ≤ C * c ^ M) :
    feketeKrasikovFloor 5 (twinRootS 5) ≤ c ∧ feketeKrasikovFloor 5 (twinRootS 5) < 1 := by
  have hs := twinRoot_spec (p := 5) (by decide)
  have hle_c : feketeKrasikovFloor 5 (twinRootS 5) ≤ c := by
    unfold feketeKrasikovFloor
    refine ciSup_le fun M => ?_
    have hM : 1 ≤ M.1 := M.2
    have hM_pos : (0 : ℝ) < (M.1 : ℝ) := by exact_mod_cast hM
    have hbound_q : ∀ q : ℕ, 1 ≤ q →
        (minSyracuseDensity 5 1 (twinRootS 5) M.1) ^ ((1 : ℝ) / (M.1 : ℝ)) ≤
          C ^ ((1 : ℝ) / ((q * M.1 : ℕ) : ℝ)) * c := fun q hq => by
      have hpow_le : (minSyracuseDensity 5 1 (twinRootS 5) M.1) ^ q ≤ C * c ^ (q * M.1) :=
        (minSyracuseDensity_pow_le_mul (by decide : Nat.Prime 5) (by decide) (by decide)
          hs.1 hM q hq).trans (hdec (q * M.1) (by nlinarith))
      have hqM_pos : (0 : ℝ) < ((q * M.1 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < q * M.1)
      have hrp := Real.rpow_le_rpow
        (pow_nonneg (minSyracuseDensity_nonneg (by decide : Nat.Prime 5) hs.1) q)
        hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((q * M.1 : ℕ) : ℝ))
      have hL : ((minSyracuseDensity 5 1 (twinRootS 5) M.1) ^ q) ^
          ((1 : ℝ) / ((q * M.1 : ℕ) : ℝ)) =
          (minSyracuseDensity 5 1 (twinRootS 5) M.1) ^ ((1 : ℝ) / (M.1 : ℝ)) := by
        rw [← Real.rpow_natCast _ q,
          ← Real.rpow_mul (minSyracuseDensity_nonneg (by decide : Nat.Prime 5) hs.1)]
        congr 1; push_cast; field_simp [(by positivity : (q : ℝ) ≠ 0), hM_pos.ne']
      have hR : (C * c ^ (q * M.1)) ^ ((1 : ℝ) / ((q * M.1 : ℕ) : ℝ)) =
          C ^ ((1 : ℝ) / ((q * M.1 : ℕ) : ℝ)) * c := by
        rw [Real.mul_rpow hC.le (pow_nonneg hc0.le _), ← Real.rpow_natCast c (q * M.1),
          ← Real.rpow_mul hc0.le, mul_one_div_cancel hqM_pos.ne', Real.rpow_one]
      rwa [hL, hR] at hrp
    have hinv_t : Tendsto (fun q : ℕ => (1 : ℝ) / ((q * M.1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hbase : Tendsto (fun q : ℕ => (1 : ℝ) / (q : ℝ)) atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      simpa [Nat.cast_mul, mul_comm, div_mul_eq_div_div] using hbase.div_const (M.1 : ℝ)
    have ht_rhs : Tendsto (fun q : ℕ => C ^ ((1 : ℝ) / ((q * M.1 : ℕ) : ℝ)) * c)
        atTop (nhds c) := by
      have hc := (Real.continuousAt_const_rpow hC.ne').tendsto.comp hinv_t
      rw [Real.rpow_zero] at hc
      simpa using hc.mul_const c
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht_rhs
      ((eventually_ge_atTop (1 : ℕ)).mono hbound_q)
  exact ⟨hle_c, lt_of_le_of_lt hle_c hc1⟩

/-! ## Section 2: Pure-`Finset` Transfer Bulk-Escape Floor -/

/-- Pure-`Finset` Markov/transfer positive-escape floor lemma (zero `MeasureTheory`). -/
theorem transfer_bulk_escape_floor {ι : Type*}
    (U B : ℕ → Finset ι) (H : ℕ → ι → ℝ)
    (k : ℕ) (_hk : 1 ≤ k)
    (l_init w_esc l_bulk : ℝ) (hl_init : 0 < l_init) (hw_esc : 0 < w_esc) (hl_bulk : 0 < l_bulk)
    (hBU : ∀ m : ℕ, B m ⊆ U m)
    (hinit : ∀ M : ℕ, 1 ≤ M → M ≤ k → ∀ r ∈ U M, l_init ≤ H M r)
    (hbulk : ∀ m : ℕ, 1 ≤ m → ∀ b ∈ B m, l_bulk ≤ H m b)
    (hesc : ∀ M : ℕ, k < M → ∀ r ∈ U M,
      ∃ μ : ι → ℝ,
        (∀ b ∈ B (M - k), 0 ≤ μ b) ∧
        1 ≤ ∑ b ∈ B (M - k), μ b ∧
        w_esc * ∑ b ∈ B (M - k), μ b * H (M - k) b ≤ H M r) :
    0 < min l_init (w_esc * l_bulk) ∧
      ∀ M : ℕ, 1 ≤ M → ∀ r ∈ U M, min l_init (w_esc * l_bulk) ≤ H M r := by
  refine ⟨lt_min hl_init (mul_pos hw_esc hl_bulk), fun M hM r hr => ?_⟩
  by_cases hle : M ≤ k
  · exact (min_le_left _ _).trans (hinit M hM hle r hr)
  · have hgt : k < M := by omega
    obtain ⟨μ, hμ_nn, hμ_sum, hμ_le⟩ := hesc M hgt r hr
    have hstep : l_bulk ≤ ∑ b ∈ B (M - k), μ b * H (M - k) b := calc
      l_bulk = 1 * l_bulk := (one_mul _).symm
      _ ≤ (∑ b ∈ B (M - k), μ b) * l_bulk := mul_le_mul_of_nonneg_right hμ_sum hl_bulk.le
      _ = ∑ b ∈ B (M - k), μ b * l_bulk := Finset.sum_mul _ _ _
      _ ≤ ∑ b ∈ B (M - k), μ b * H (M - k) b :=
        Finset.sum_le_sum fun b hb =>
          mul_le_mul_of_nonneg_left (hbulk (M - k) (by omega) b hb) (hμ_nn b hb)
    have _ := hBU
    exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hstep hw_esc.le).trans hμ_le)

/-! ## Section 3: Pure-`Finset` Hölder Bulk-Escape Bound and Sharp Paley-Zygmund Witness -/

/-- Pure-`Finset` Hölder `L^q` bulk-escape lower bound (`[DecidableEq ι]`, zero `MeasureTheory`):
for conjugate exponents `q, q' > 1`, mean-`1` non-negative `H` on nonempty `S`,
`∑_{w ∈ S} H(w)^q ≤ C_q |S|`, and `|S \ A| ≤ (1 - η)|S|`,
`(1 - (1 - η)^(1/q') * C_q^(1/q)) * |S| ≤ ∑_{w ∈ A} H(w)`. -/
theorem lq_bulk_escape_lower_bound {ι : Type*} [DecidableEq ι]
    (S A : Finset ι) (H : ι → ℝ) (q q' C_q η : ℝ)
    (hS : S.Nonempty) (hAS : A ⊆ S) (hconj : q.HolderConjugate q')
    (hH_nn : ∀ w ∈ S, 0 ≤ H w)
    (hmean : ∑ w ∈ S, H w = (S.card : ℝ))
    (hLq : ∑ w ∈ S, (H w) ^ q ≤ C_q * (S.card : ℝ))
    (hC_nn : 0 ≤ C_q) (hη_le : η ≤ 1)
    (hcomp : ((S \ A).card : ℝ) ≤ (1 - η) * (S.card : ℝ)) :
    (1 - (1 - η) ^ ((1 : ℝ) / q') * C_q ^ ((1 : ℝ) / q)) * (S.card : ℝ) ≤
      ∑ w ∈ A, H w := by
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hq_pos : 0 < q := hconj.pos
  have hq'_pos : 0 < q' := hconj.symm.pos
  have hholder := Real.inner_le_Lp_mul_Lq (S \ A) (fun _ => (1 : ℝ)) H hconj.symm
  have hsum_comp_nn : 0 ≤ ∑ w ∈ S \ A, H w :=
    Finset.sum_nonneg fun w hw => hH_nn w (Finset.sdiff_subset hw)
  simp only [one_mul, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at hholder
  have h1 : (∑ w ∈ S \ A, |H w| ^ q) ^ ((1 : ℝ) / q) ≤
      (C_q * (S.card : ℝ)) ^ ((1 : ℝ) / q) := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (abs_nonneg _) _)
      ?_ (by positivity)
    calc ∑ w ∈ S \ A, |H w| ^ q
        = ∑ w ∈ S \ A, (H w) ^ q :=
          Finset.sum_congr rfl fun w hw => by rw [abs_of_nonneg (hH_nn w (Finset.sdiff_subset hw))]
      _ ≤ ∑ w ∈ S, (H w) ^ q :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun w hw _ => Real.rpow_nonneg (hH_nn w hw) _
      _ ≤ C_q * (S.card : ℝ) := hLq
  have h2 : ((S \ A).card : ℝ) ^ ((1 : ℝ) / q') ≤
      ((1 - η) * (S.card : ℝ)) ^ ((1 : ℝ) / q') :=
    Real.rpow_le_rpow (by positivity) hcomp (by positivity)
  have hcomp_le : ∑ w ∈ S \ A, H w ≤
      (1 - η) ^ ((1 : ℝ) / q') * C_q ^ ((1 : ℝ) / q) * (S.card : ℝ) := by
    calc ∑ w ∈ S \ A, H w
        ≤ ((S \ A).card : ℝ) ^ ((1 : ℝ) / q') *
            (∑ w ∈ S \ A, |H w| ^ q) ^ ((1 : ℝ) / q) := hholder
      _ ≤ ((1 - η) * (S.card : ℝ)) ^ ((1 : ℝ) / q') *
            (C_q * (S.card : ℝ)) ^ ((1 : ℝ) / q) :=
          mul_le_mul h2 h1 (Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
            (Real.rpow_nonneg (mul_nonneg (by linarith) hScard_pos.le) _)
      _ = ((1 - η) ^ ((1 : ℝ) / q') * (S.card : ℝ) ^ ((1 : ℝ) / q')) *
            (C_q ^ ((1 : ℝ) / q) * (S.card : ℝ) ^ ((1 : ℝ) / q)) := by
          rw [Real.mul_rpow (by linarith) hScard_pos.le, Real.mul_rpow hC_nn hScard_pos.le]
      _ = (1 - η) ^ ((1 : ℝ) / q') * C_q ^ ((1 : ℝ) / q) *
            ((S.card : ℝ) ^ ((1 : ℝ) / q') * (S.card : ℝ) ^ ((1 : ℝ) / q)) := by ring
      _ = (1 - η) ^ ((1 : ℝ) / q') * C_q ^ ((1 : ℝ) / q) * (S.card : ℝ) := by
          rw [← Real.rpow_add hScard_pos, show (1 : ℝ) / q' + (1 : ℝ) / q = 1 by
            simpa [one_div, add_comm] using hconj.inv_add_inv_eq_one, Real.rpow_one]
  have hsplit : ∑ w ∈ S \ A, H w + ∑ w ∈ A, H w = ∑ w ∈ S, H w := Finset.sum_sdiff hAS
  linarith

/-- Exact `q = 3/2, q' = 3` Hölder critical support threshold:
for `B > 0` and `η ≤ 1`, `(1 - η)^(1/3) * B < 1 ↔ 1 - B^(-3) < η`. -/
theorem holder_three_halves_threshold_iff {B η : ℝ} (hB : 0 < B) (hη : η ≤ 1) :
    (1 - η) ^ ((1 : ℝ) / 3) * B < 1 ↔ 1 - B ^ (-(3 : ℝ)) < η := by
  have h1m_nn : 0 ≤ 1 - η := by linarith
  have hcube_iff : (1 - η) ^ ((1 : ℝ) / 3) * B < 1 ↔ (1 - η) * B ^ 3 < 1 := by
    constructor <;> intro h
    · have hp := pow_lt_pow_left₀ h (mul_nonneg (Real.rpow_nonneg h1m_nn _) hB.le) (by decide : 3 ≠ 0)
      rw [mul_pow, ← Real.rpow_natCast ((1 - η) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul h1m_nn] at hp
      norm_num at hp; exact hp
    · by_contra hge; push Not at hge
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hge 3
      rw [mul_pow, ← Real.rpow_natCast ((1 - η) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul h1m_nn] at hp
      norm_num at hp; linarith
  rw [hcube_iff, Real.rpow_neg hB.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hB3 : 0 < B ^ 3 := pow_pos hB 3
  constructor <;> intro h
  · have : 1 - η < (B ^ 3)⁻¹ := by
      have hdiv := (lt_div_iff₀ hB3).mpr (by linarith : (1 - η) * B ^ 3 < 1)
      simpa [one_div] using hdiv
    linarith
  · have : 1 - η < (B ^ 3)⁻¹ := by linarith
    have := (mul_lt_mul_of_pos_right this hB3)
    rw [inv_mul_cancel₀ hB3.ne'] at this; exact this

/-- Sharp Paley-Zygmund finite two-point zero-set ceiling witness:
for any conjugate pair `q, q' > 1` and integers `1 ≤ a < N`, the two-point density
`H(w) = (N / a) * 1_{w < a}` on `Finset.range N` has:
1. Non-negativity and exact Haar mean `1` (`∑ H = N`);
2. Exact `L^q` norm `B_q = (N / a)^(1 / q')` (`∑ H^q = B_q^q * N`);
3. Exact zero-set fraction `1 - B_q^(-q')` (`|{w : H w = 0}| = (1 - B_q^(-q')) * N`);
4. Exact equality `0` in `lq_bulk_escape_lower_bound` on `A = {w : H w = 0}`
   (`η = 1 - B_q^(-q')`), proving that `L^q` control cannot rule out vanishing on a
   `1 - B_q^(-q')` fraction of points. -/
theorem paley_zygmund_two_point_zero_set_sharpness
    (a N : ℕ) (ha : 1 ≤ a) (haN : a < N) (q q' : ℝ) (hconj : q.HolderConjugate q') :
    let S : Finset ℕ := Finset.range N
    let H : ℕ → ℝ := fun w => if w < a then (N : ℝ) / (a : ℝ) else 0
    let B_q : ℝ := ((N : ℝ) / (a : ℝ)) ^ ((1 : ℝ) / q')
    let A0 : Finset ℕ := S.filter (fun w => H w = 0)
    (∀ w ∈ S, 0 ≤ H w) ∧
    ∑ w ∈ S, H w = (S.card : ℝ) ∧
    ∑ w ∈ S, (H w) ^ q = B_q ^ q * (S.card : ℝ) ∧
    ((A0.card : ℝ) = (1 - B_q ^ (-q')) * (S.card : ℝ)) ∧
    ((1 - (1 - (1 - B_q ^ (-q'))) ^ ((1 : ℝ) / q') * (B_q ^ q) ^ ((1 : ℝ) / q)) * (S.card : ℝ) =
      ∑ w ∈ A0, H w) := by
  intro S H B_q A0
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hratio_pos : 0 < (N : ℝ) / (a : ℝ) := div_pos hN_pos ha_pos
  have hq_pos : 0 < q := hconj.pos
  have hq'_pos : 0 < q' := hconj.symm.pos
  have hS_card : S.card = N := Finset.card_range N
  have hH_nn : ∀ w ∈ S, 0 ≤ H w := fun w _ => by
    dsimp [H]; split_ifs; exact hratio_pos.le; rfl
  have hfilt_lt : S.filter (fun w => w < a) = Finset.range a := by
    ext w; simp only [S, Finset.mem_filter, Finset.mem_range]; omega
  have hmean : ∑ w ∈ S, H w = (S.card : ℝ) := by
    calc ∑ w ∈ S, H w
        = ∑ w ∈ S.filter (fun w => w < a), (N : ℝ) / (a : ℝ) := by
          dsimp [H]; rw [Finset.sum_filter]
      _ = ((Finset.range a).card : ℝ) * ((N : ℝ) / (a : ℝ)) := by
          rw [hfilt_lt, Finset.sum_const, nsmul_eq_mul]
      _ = (S.card : ℝ) := by
          rw [Finset.card_range, hS_card]; field_simp [ha_pos.ne']
  have hLq_eq : ∑ w ∈ S, (H w) ^ q = B_q ^ q * (S.card : ℝ) := by
    have hterm : ∀ w ∈ S, (H w) ^ q = if w < a then ((N : ℝ) / (a : ℝ)) ^ q else 0 := fun w _ => by
      dsimp [H]; split_ifs
      · rfl
      · exact Real.zero_rpow hq_pos.ne'
    have hBq_pow : B_q ^ q * (N : ℝ) = ((N : ℝ) / (a : ℝ)) ^ q * (a : ℝ) := by
      dsimp [B_q]
      rw [← Real.rpow_mul hratio_pos.le,
        show (1 : ℝ) / q' * q = q - 1 by
          have hinv := hconj.inv_add_inv_eq_one
          have : q / q' = q - 1 := by
            have h1 : 1 / q' = 1 - 1 / q := by simp only [one_div]; linarith
            calc q / q' = q * (1 / q') := by ring
              _ = q * (1 - 1 / q) := by rw [h1]
              _ = q - 1 := by field_simp [hq_pos.ne']
          linarith [show (1 : ℝ) / q' * q = q / q' by ring],
        Real.rpow_sub hratio_pos, Real.rpow_one]
      field_simp [ha_pos.ne']
    calc ∑ w ∈ S, (H w) ^ q
        = ∑ w ∈ S, (if w < a then ((N : ℝ) / (a : ℝ)) ^ q else 0) := Finset.sum_congr rfl hterm
      _ = ∑ w ∈ S.filter (fun w => w < a), ((N : ℝ) / (a : ℝ)) ^ q := (Finset.sum_filter _ _).symm
      _ = (a : ℝ) * ((N : ℝ) / (a : ℝ)) ^ q := by
          rw [hfilt_lt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = B_q ^ q * (S.card : ℝ) := by rw [hS_card]; linarith [hBq_pow]
  have hBq_neg : B_q ^ (-q') = (a : ℝ) / (N : ℝ) := by
    dsimp [B_q]
    rw [← Real.rpow_mul hratio_pos.le,
      show (1 : ℝ) / q' * (-q') = -1 by field_simp [hq'_pos.ne'],
      Real.rpow_neg_one, inv_div]
  have hA0_eq : A0 = S \ Finset.range a := by
    ext w; simp only [A0, S, H, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    constructor
    · rintro ⟨hwN, h0⟩
      refine ⟨hwN, ?_⟩
      intro hwa; simp [hwa] at h0; omega
    · rintro ⟨hwN, hwa⟩
      exact ⟨hwN, by simp [hwa]⟩
  have hA0_card : (A0.card : ℝ) = (1 - B_q ^ (-q')) * (S.card : ℝ) := by
    have hsub : Finset.range a ⊆ S := Finset.range_mono haN.le
    rw [hA0_eq, Finset.card_sdiff_of_subset hsub, hS_card, Finset.card_range, hBq_neg,
      Nat.cast_sub haN.le]
    field_simp [hN_pos.ne']
  have hsum_A0 : ∑ w ∈ A0, H w = 0 :=
    Finset.sum_eq_zero fun w hw => (Finset.mem_filter.mp hw).2
  have htight :
      (1 - (1 - (1 - B_q ^ (-q'))) ^ ((1 : ℝ) / q') * (B_q ^ q) ^ ((1 : ℝ) / q)) * (S.card : ℝ) =
        ∑ w ∈ A0, H w := by
    have hBq_pos : 0 < B_q := Real.rpow_pos_of_pos hratio_pos _
    rw [hsum_A0, show 1 - (1 - B_q ^ (-q')) = B_q ^ (-q') by ring,
      ← Real.rpow_mul hBq_pos.le, show (-q') * ((1 : ℝ) / q') = -1 by field_simp [hq'_pos.ne'],
      Real.rpow_neg_one,
      ← Real.rpow_mul hBq_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      inv_mul_cancel₀ hBq_pos.ne', sub_self, zero_mul]
  exact ⟨hH_nn, hmean, hLq_eq, hA0_card, htight⟩

/-! ## Section 4: Explicit Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `transfer_bulk_escape_floor` on `p = 5` (`coprimeModP 5`). -/
example :
    0 < min (1 / 2 : ℝ) ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ∧
      ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP 5 (1 + M),
        min (1 / 2 : ℝ) ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ≤ (1 : ℝ) :=
  transfer_bulk_escape_floor
    (fun M => coprimeModP 5 (1 + M)) (fun M => coprimeModP 5 (1 + M))
    (fun _ _ => (1 : ℝ)) 1 le_rfl (1 / 2) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ => Finset.Subset.rfl)
    (fun _ _ _ _ _ => by norm_num)
    (fun _ _ _ _ => by norm_num)
    (fun M _ _ _ => ⟨fun b => if b = 1 then (1 : ℝ) else 0,
      fun b _ => by dsimp only; split_ifs <;> norm_num,
      by
        have h1 : 1 ∈ coprimeModP 5 (1 + (M - 1)) :=
          (p5_twin_nonvacuity_and_bddAbove.2.2.1 (M - 1) (by omega)).1
        simp [h1],
      by
        have h1 : 1 ∈ coprimeModP 5 (1 + (M - 1)) :=
          (p5_twin_nonvacuity_and_bddAbove.2.2.1 (M - 1) (by omega)).1
        simp [h1]; norm_num⟩)

/-- Concrete `q = 3 / 2, q' = 3` non-vacuity and sharpness witness for `lq_bulk_escape_lower_bound`
and `paley_zygmund_two_point_zero_set_sharpness`: `N = 8, a = 1`, `B_{3/2} = 2`,
vanishing on fraction `1 - 2^(-3) = 7/8` (`7` of `8` elements). -/
example :
    let S : Finset ℕ := Finset.range 8
    let H : ℕ → ℝ := fun w => if w < 1 then (8 : ℝ) else 0
    let A0 : Finset ℕ := S.filter (fun w => H w = 0)
    (∑ w ∈ S, H w = 8) ∧
    (∑ w ∈ S, (H w) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * 8) ∧
    (A0.card = 7) ∧
    ((1 - (1 - (7 / 8 : ℝ)) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ ((1 : ℝ) / (3 / 2 : ℝ))) * 8 ≤
      ∑ w ∈ A0, H w) := by
  have hconj : ((3 / 2 : ℝ)).HolderConjugate (3 : ℝ) := by
    rw [Real.holderConjugate_iff]; norm_num
  have hpz := paley_zygmund_two_point_zero_set_sharpness 1 8 (by decide) (by decide) (3 / 2) 3 hconj
  have hB2 : ((8 : ℝ) / (1 : ℝ)) ^ ((1 : ℝ) / 3) = 2 := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [div_one, this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hB3 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hS : (Finset.range 8).card = 8 := Finset.card_range 8
  have hmean : ∑ w ∈ Finset.range 8, (if w < 1 then (8 : ℝ) else 0) = 8 := by
    have h := hpz.2.1; dsimp only at h; simp [hS] at h ⊢
  have hLq : ∑ w ∈ Finset.range 8, (if w < 1 then (8 : ℝ) else 0) ^ (3 / 2 : ℝ) =
      (2 : ℝ) ^ (3 / 2 : ℝ) * 8 := by
    have h := hpz.2.2.1; dsimp only at h
    rw [show ((8 : ℕ) : ℝ) = (8 : ℝ) by norm_num,
      show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num, hB2, hS] at h
    simpa using h
  have hcard : ((Finset.range 8).filter (fun w => (if w < 1 then (8 : ℝ) else 0) = 0)).card = 7 := by
    have h := hpz.2.2.2.1; dsimp only at h
    rw [show ((8 : ℕ) : ℝ) = (8 : ℝ) by norm_num,
      show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num, hS, hB2, hB3] at h
    norm_num at h; exact_mod_cast h
  have hlb := lq_bulk_escape_lower_bound (Finset.range 8)
    ((Finset.range 8).filter (fun w => (if w < 1 then (8 : ℝ) else 0) = 0))
    (fun w => if w < 1 then (8 : ℝ) else 0) (3 / 2) 3 ((2 : ℝ) ^ (3 / 2 : ℝ)) (7 / 8)
    ⟨0, by decide⟩ (Finset.filter_subset _ _) hconj
    (fun _ _ => by split_ifs <;> norm_num) (by rw [hS]; simp)
    (by rw [hS]; exact hLq.le) (by positivity) (by norm_num)
    (by
      have hc : (Finset.range 8 \ (Finset.range 8).filter
          (fun w => (if w < 1 then (8 : ℝ) else 0) = 0)).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hS, hcard]
      rw [hc, hS]; norm_num)
  exact ⟨hmean, hLq, hcard, by simpa [hS] using hlb⟩

end CollatzAnalytic

/- APAF Bioinformatics | P5TwinFeketeBinaryAndHolderEscapeBase.lean | Approved | 2026-12-31 -/
