/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase
import CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore
import CollatzAnalytic.KrasikovUltrametricConvexDominationAndCoifmanFeffermanBase
import CollatzAnalytic.KrasikovAllAlphaTreeDoublingBase
import CollatzAnalytic.KrasikovSubexpMinToQ1Bridge
import CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore
import CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityCore

/-!
# Unconditional Raw-Carry Martingale Flattening (`T0-raw`) & Finite `alpha_max` (`SB #722` Core)

Unconditional, non-closing Side-A Stage 2 theorem (`collatz_conjecture_closed = false`,
`wall3_q1_closed = false`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides, zero legacy `#613`/`#614`/`#689` hub imports):

1. **Unconditional `p = 3`, all `3 ∤ c`, `α = 1` `T0-raw` flattening**
   (`p3_a1_unconditional_raw_carry_t0_flattening`): instantiating `SB #624`, `SB #669`, and
   `SB #713` (`renyi_q_disintegration`) for uniform-in-`d` vanishing of `E_{ν_b}[KL]`,
   `E_{ν_b}[TV]`, and `E_{ν_b}[d * γ_μ(q)]` (`1 < q < 2`) as `b → ∞`, plus uniform-in-`b`
   `O_q(1 / d)` and `q = 2` `O(log(b + d + 2) / d)` bounds.
2. **Unconditional `SB #671` all-`α > 0` finite `α_max` upper bound**
   (`p3_all_alpha_finite_alpha_max_upper_bound`) and explicit `α = 1` specialisation
   `α_max ≤ log(21 / 2) / log 3` (`p3_a1_alpha_max_le_log_21_over_2`).
3. **Negative-control separations** (`sb677_det1_and_zero_carry_raw_carry_separation` and
   `frozen_regime_size_biased_renyi_obstruction`) separating `T0-raw` from `SB #677` `det1`,
   `SB #677` zero-carry, and frozen-regime exponential `L^q` growth.
4. **Principal umbrella theorem `#722`** (`krasikov_raw_carry_martingale_flattening_core`).

Scope limit: this module closes **`T0-raw`** (raw density carry `μ_{x₀}`) only. It does **not**
close `T0-prefix` (unshifted `κ̃_{x₀}` or shifted `κ_{x₀, a}` prefix carries) or `Q1`.
-/

namespace CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningCore

noncomputable section

open scoped BigOperators Classical
open Real Filter Topology
open CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovOperatorL2SandwichBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovUltrametricConvexDominationAndCoifmanFeffermanBase
open CollatzAnalytic.KrasikovAllAlphaTreeDoublingBase
open CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore
open CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityCore

/-! ## 1. Exact `p = 3` Tower Fibre Equivalence & `SB #713` Disintegration Bridge -/

/-- Residue class type `R_{1+M} = coprimeModP 3 (1 + M)` (cardinality `2 * 3^M`). -/
abbrev P3Level (M : ℕ) := { r : ℕ // r ∈ coprimeModP 3 (1 + M) }

instance (M : ℕ) : Nonempty (P3Level M) :=
  let ⟨r, hr⟩ := coprimeModP_nonempty (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + M)
  ⟨⟨r, hr⟩⟩

/-- Stationary `p = 3, α = 1` density on `P3Level M`. -/
def p3Hb (c : ℤ) (M : ℕ) (x : P3Level M) : ℝ :=
  statSyracuseDensity 3 c 1 M x.val

/-- Lifted density on `P3Level M × Fin (3 ^ d)`. -/
def p3Hbd (c : ℤ) (M d : ℕ) (y : P3Level M × Fin (3 ^ d)) : ℝ :=
  statSyracuseDensity 3 c 1 (M + d) (y.1.val + y.2.val * 3 ^ (1 + M))

/-- Exact `3`-adic lifting bijection `P3Level M × Fin (3 ^ d) ≃ P3Level (M + d)`. -/
def p3LiftEquiv (M d : ℕ) : P3Level M × Fin (3 ^ d) ≃ P3Level (M + d) where
  toFun y := ⟨y.1.val + y.2.val * 3 ^ (1 + M), by
    have hx := coprimeModP_mem_iff.mp y.1.property
    have hpow : 3 ^ (1 + M) * 3 ^ d = 3 ^ (1 + (M + d)) := by
      rw [← pow_add, show 1 + M + d = 1 + (M + d) by omega]
    have hlt : y.1.val + y.2.val * 3 ^ (1 + M) < 3 ^ (1 + (M + d)) := by
      calc y.1.val + y.2.val * 3 ^ (1 + M)
          < 3 ^ (1 + M) + y.2.val * 3 ^ (1 + M) := Nat.add_lt_add_right hx.1 _
        _ = (y.2.val + 1) * 3 ^ (1 + M) := by ring
        _ ≤ 3 ^ d * 3 ^ (1 + M) := Nat.mul_le_mul_right _ y.2.isLt
        _ = 3 ^ (1 + (M + d)) := by rw [mul_comm, hpow]
    have h3 : (y.1.val + y.2.val * 3 ^ (1 + M)) % 3 ≠ 0 := by
      have hd3 : 3 ∣ 3 ^ (1 + M) := dvd_pow_self 3 (by omega)
      have hdm : (y.2.val * 3 ^ (1 + M)) % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd3 _)
      rw [Nat.add_mod, hdm, add_zero, Nat.mod_mod]; exact hx.2
    exact coprimeModP_mem_iff.mpr ⟨hlt, h3⟩⟩
  invFun z :=
    let base := 3 ^ (1 + M)
    have hbp : 0 < base := pow_pos (by decide) _
    have hz := coprimeModP_mem_iff.mp z.property
    (⟨z.val % base, coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ hbp, by
        rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact hz.2⟩⟩,
     ⟨z.val / base, by
        have hpow : 3 ^ (1 + (M + d)) = base * 3 ^ d := by
          dsimp [base]; rw [← pow_add, show 1 + M + d = 1 + (M + d) by omega]
        exact Nat.div_lt_of_lt_mul (hpow ▸ hz.1)⟩)
  left_inv y := by
    rcases y with ⟨⟨x, hx⟩, ⟨j, hj⟩⟩
    have hxp : x < 3 ^ (1 + M) := (coprimeModP_mem_iff.mp hx).1
    have hbp : 0 < 3 ^ (1 + M) := pow_pos (by decide) _
    ext <;> dsimp
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxp]
    · rw [Nat.add_mul_div_right _ _ hbp, Nat.div_eq_of_lt hxp, zero_add]
  right_inv z := by
    ext; dsimp
    rw [mul_comm, Nat.mod_add_div]

private lemma card_p3Level (M : ℕ) : Fintype.card (P3Level M) = (coprimeModP 3 (1 + M)).card := by
  simp [P3Level]

private lemma sum_p3Level_eq (M : ℕ) (f : ℕ → ℝ) :
    ∑ x : P3Level M, f x.val = ∑ r ∈ coprimeModP 3 (1 + M), f r :=
  Finset.sum_coe_sort (coprimeModP 3 (1 + M)) f

private lemma sum_p3Hbd_eq (M d : ℕ) (f : ℕ → ℝ) :
    ∑ y : P3Level M × Fin (3 ^ d), f (y.1.val + y.2.val * 3 ^ (1 + M)) =
      ∑ r ∈ coprimeModP 3 (1 + (M + d)), f r := by
  rw [← sum_p3Level_eq (M + d) f]
  exact Fintype.sum_equiv (p3LiftEquiv M d) _ (fun z => f z.val) (fun _ => rfl)

private lemma p3Hb_pos {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (M : ℕ) (x : P3Level M) :
    0 < p3Hb c M x := statSyracuseDensity_three_one_pos hc x.property

private lemma p3Hbd_pos {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (M d : ℕ) (y : P3Level M × Fin (3 ^ d)) :
    0 < p3Hbd c M d y := statSyracuseDensity_three_one_pos hc (p3LiftEquiv M d y).property

private lemma p3Hb_mean_eq_one {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (M : ℕ) :
    (∑ x : P3Level M, p3Hb c M x) / (Fintype.card (P3Level M) : ℝ) = 1 := by
  unfold p3Hb
  rw [sum_p3Level_eq, card_p3Level,
    statSyracuseDensity_avg_eq_one (by decide) (by decide) hc one_pos M,
    div_self (by exact_mod_cast (coprimeModP_nonempty (by decide) (by omega : 1 ≤ 1 + M)).card_pos.ne')]

private lemma p3Hbd_martingale {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (M d : ℕ) (x : P3Level M) :
    (∑ j : Fin (3 ^ d), p3Hbd c M d (x, j)) / (Fintype.card (Fin (3 ^ d)) : ℝ) = p3Hb c M x := by
  have hp : Nat.Prime 3 := by decide
  have hx_mem_Md : x.val ∈ coprimeModP 3 (1 + (M + d)) := by
    have hx := coprimeModP_mem_iff.mp x.property
    exact coprimeModP_mem_iff.mpr
      ⟨lt_of_lt_of_le hx.1 (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)), hx.2⟩
  have hball_eq : padicBallModP 3 (M + d) M x.val =
      Finset.univ.image (fun j : Fin (3 ^ d) => x.val + j.val * 3 ^ (1 + M)) := by
    ext r; simp only [mem_padicBallModP_iff, Finset.mem_image, Finset.mem_univ, true_and]
    have hx := coprimeModP_mem_iff.mp x.property
    constructor
    · intro ⟨hr, hrm⟩
      have hpow : 3 ^ (1 + (M + d)) = 3 ^ (1 + M) * 3 ^ d := by
        rw [← pow_add, show 1 + M + d = 1 + (M + d) by omega]
      refine ⟨⟨r / 3 ^ (1 + M), Nat.div_lt_of_lt_mul (hpow ▸ (coprimeModP_mem_iff.mp hr).1)⟩, ?_⟩
      rw [Nat.mod_eq_of_lt hx.1] at hrm
      have hd := Nat.mod_add_div r (3 ^ (1 + M))
      rw [hrm, mul_comm] at hd; exact hd
    · rintro ⟨j, rfl⟩
      refine ⟨(p3LiftEquiv M d (x, j)).property, ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.1]
  have hbm := statSyracuseDensity_ballMean_eq hp (by decide) hc one_pos (M + d) M x.val
    (Nat.le_add_right M d) hx_mem_Md
  unfold ballMeanModP at hbm
  rw [padicBallModP_card_eq hp (Nat.le_add_right M d) hx_mem_Md,
    show M + d - M = d by omega, hball_eq,
    Finset.sum_image (fun j₁ _ j₂ _ heq =>
      Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos (by decide) _) (Nat.add_left_cancel heq))),
    Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp x.property).1] at hbm
  simpa [p3Hbd, p3Hb, Fintype.card_fin] using hbm

private lemma p3HaarKL_eq_statHaarKL (c : ℤ) (M : ℕ) :
    haarKL (p3Hb c M) = statHaarKL 3 c 1 M := by
  unfold haarKL statHaarKL p3Hb
  rw [sum_p3Level_eq M (fun r => statSyracuseDensity 3 c 1 M r * Real.log (statSyracuseDensity 3 c 1 M r)),
    card_p3Level]

private lemma p3HaarKL_child_eq (c : ℤ) (M d : ℕ) :
    haarKL (p3Hbd c M d) = statHaarKL 3 c 1 (M + d) := by
  unfold haarKL statHaarKL p3Hbd
  rw [sum_p3Hbd_eq M d (fun r => statSyracuseDensity 3 c 1 (M + d) r * Real.log (statSyracuseDensity 3 c 1 (M + d) r)),
    Fintype.card_prod, card_p3Level, Fintype.card_fin]
  have hcard : (coprimeModP 3 (1 + M)).card * 3 ^ d = (coprimeModP 3 (1 + (M + d))).card := by
    rw [← card_p3Level (M + d), ← Fintype.card_congr (p3LiftEquiv M d), Fintype.card_prod,
      card_p3Level, Fintype.card_fin]
  rw [show ((coprimeModP 3 (1 + M)).card * 3 ^ d : ℕ) = (coprimeModP 3 (1 + (M + d))).card from hcard]

private lemma p3LpMean_child_eq (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) (q : ℝ) (M d : ℕ) :
    lpMean q (p3Hbd c M d) = lpMean q (p3Hb c (M + d)) := by
  rw [lpMean_eq_sum_rpow q (fun y => (p3Hbd_pos hc M d y).le),
    lpMean_eq_sum_rpow q (fun x => (p3Hb_pos hc (M + d) x).le)]
  unfold p3Hbd p3Hb
  rw [sum_p3Hbd_eq M d (fun r => (statSyracuseDensity 3 c 1 (M + d) r) ^ q),
    sum_p3Level_eq (M + d) (fun r => (statSyracuseDensity 3 c 1 (M + d) r) ^ q),
    Fintype.card_prod, card_p3Level, Fintype.card_fin, card_p3Level]
  have hcard : (coprimeModP 3 (1 + M)).card * 3 ^ d = (coprimeModP 3 (1 + (M + d))).card := by
    rw [← card_p3Level (M + d), ← Fintype.card_congr (p3LiftEquiv M d), Fintype.card_prod,
      card_p3Level, Fintype.card_fin]
  rw [show ((coprimeModP 3 (1 + M)).card * 3 ^ d : ℕ) = (coprimeModP 3 (1 + (M + d))).card from hcard]

/-- Exact connection between `condRenyiZ` and `SB #713` `renyi_q_disintegration`. -/
theorem raw_carry_renyi_q_disintegration_eq {κ γ : Type*} [Fintype κ] [Fintype γ]
    [Nonempty κ] [Nonempty γ]
    {Hb : κ → ℝ} {Hbd : κ × γ → ℝ} {q : ℝ} (hq : 0 < q)
    (hHb : ∀ x, 0 < Hb x) (hHbd : ∀ y, 0 < Hbd y)
    (hmart : ∀ x, (∑ c : γ, Hbd (x, c)) / (Fintype.card γ : ℝ) = Hb x) :
    (∑ x : κ, (Hb x) ^ q * condRenyiZ q (rawCarry Hb Hbd x)) / (Fintype.card κ : ℝ) =
      lpMean q Hbd := by
  have hk : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hg : (0 : ℝ) < (Fintype.card γ : ℝ) := by exact_mod_cast Fintype.card_pos (α := γ)
  have hdis := renyi_q_disintegration (κ := κ) (γ := γ) (p := Hbd) (fun y => (hHbd y).le) hq
  have hν : ∀ x : κ, ∑ c : γ, Hbd (x, c) = (Fintype.card γ : ℝ) * Hb x := fun x => by
    have hm := hmart x; field_simp [hg.ne'] at hm ⊢; linarith
  have hrewrite : ∀ x : κ, (∑ c : γ, Hbd (x, c)) ^ q *
        ∑ c : γ, (Hbd (x, c) / ∑ c' : γ, Hbd (x, c')) ^ q =
      (Fintype.card γ : ℝ) * ((Hb x) ^ q * condRenyiZ q (rawCarry Hb Hbd x)) := fun x => by
    rw [hν x]; unfold condRenyiZ rawCarry
    rw [Real.mul_rpow hg.le (hHb x).le,
      show (Fintype.card γ : ℝ) * ((Hb x) ^ q * ((Fintype.card γ : ℝ) ^ (q - 1) *
        ∑ c : γ, (Hbd (x, c) / ((Fintype.card γ : ℝ) * Hb x)) ^ q)) =
      ((Fintype.card γ : ℝ) * (Fintype.card γ : ℝ) ^ (q - 1)) * (Hb x) ^ q *
        ∑ c : γ, (Hbd (x, c) / ((Fintype.card γ : ℝ) * Hb x)) ^ q by ring,
      show (Fintype.card γ : ℝ) * (Fintype.card γ : ℝ) ^ (q - 1) = (Fintype.card γ : ℝ) ^ q by
        rw [Real.rpow_sub hg, Real.rpow_one]; field_simp [hg.ne']]
  dsimp only at hdis
  simp_rw [hrewrite] at hdis
  rw [← Finset.mul_sum] at hdis
  rw [lpMean_eq_sum_rpow q (fun y => (hHbd y).le), Fintype.card_prod, Nat.cast_mul, ← hdis]
  field_simp [hk.ne', hg.ne']

/-- Uniform-in-`(c, M)` negative moment bound on `p = 3, α = 1` extracted directly from
`SB #669`'s `A_{1 + 1/q₀}` theorem at `k = 0`. -/
theorem p3_a1_neg_moment_all_c_bound :
    ∃ q₀ C₀ : ℝ, 0 < q₀ ∧ 0 < C₀ ∧
      ∀ {c : ℤ} {M : ℕ}, ¬ ((3 : ℤ) ∣ c) →
        (∑ x : P3Level M, (p3Hb c M x) ^ (-q₀)) / (Fintype.card (P3Level M) : ℝ) ≤ C₀ := by
  obtain ⟨_, _, q₀, C_A, _, _, _, _, _, _, hq₀, _, hCA, _, _, _, _, hA, _, _, _⟩ :=
    p3_ultrametric_coifman_fefferman_suite
  refine ⟨q₀, ((3 / 2 : ℝ) * C_A) ^ q₀, hq₀, by positivity, fun {c} {M} hc => ?_⟩
  have hp : Nat.Prime 3 := by decide
  have hball_bd : ∀ r₀ : ℕ, r₀ ∈ ({1, 2} : Finset ℕ) →
      ballMeanModP 3 M 0 r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (-q₀)) ≤
        ((3 / 2 : ℝ) * C_A) ^ q₀ := fun r₀ hr₀ => by
    have hrm : r₀ ∈ coprimeModP 3 (1 + M) := by
      have h3_ge : 3 ≤ 3 ^ (1 + M) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ 1 + M)
      rcases Finset.mem_insert.mp hr₀ with rfl | h2
      · exact coprimeModP_mem_iff.mpr ⟨by omega, by decide⟩
      · have h2' : r₀ = 2 := Finset.mem_singleton.mp h2; subst h2'
        exact coprimeModP_mem_iff.mpr ⟨by omega, by decide⟩
    have hseed : (2 / 3 : ℝ) ≤ ballMeanModP 3 M 0 r₀ (statSyracuseDensity 3 c 1 M) := by
      rw [statSyracuseDensity_ballMean_eq hp (by decide) hc one_pos M 0 r₀ (Nat.zero_le M) hrm]
      have hr0_1 : r₀ % 3 ∈ coprimeModP 3 1 :=
        mod_pow_mem_coprimeModP (p := 3) (n := 1 + M) (m := 1) hp le_rfl hrm
      exact (statSyracuseDensity_three_one_seed_bounds hc hr0_1).1
    have hAi := hA hc (Nat.zero_le M) hrm
    have hb_nn : 0 ≤ ballMeanModP 3 M 0 r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (-q₀)) := by
      unfold ballMeanModP
      exact div_nonneg (Finset.sum_nonneg fun r hr =>
        Real.rpow_nonneg (statSyracuseDensity_three_one_pos hc (mem_padicBallModP_iff.mp hr).1).le _)
        (Nat.cast_nonneg _)
    have hpow_le : (ballMeanModP 3 M 0 r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (-q₀))) ^ (1 / q₀) ≤
        (3 / 2 : ℝ) * C_A := by
      have := mul_le_mul_of_nonneg_right hseed (Real.rpow_nonneg hb_nn (1 / q₀))
      linarith
    have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hb_nn (1 / q₀)) hpow_le hq₀.le
    rwa [← Real.rpow_mul hb_nn, one_div_mul_cancel hq₀.ne', Real.rpow_one] at hfin
  have hdisj : Disjoint (padicBallModP 3 M 0 1) (padicBallModP 3 M 0 2) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    have e1 := (mem_padicBallModP_iff.mp h1).2
    have e2 := (mem_padicBallModP_iff.mp h2).2
    simp only [add_zero, pow_one] at e1 e2; omega
  have hunion : coprimeModP 3 (1 + M) = padicBallModP 3 M 0 1 ∪ padicBallModP 3 M 0 2 := by
    ext r; simp only [Finset.mem_union, mem_padicBallModP_iff, add_zero, pow_one]
    constructor
    · intro hr; have h3 := (coprimeModP_mem_iff.mp hr).2
      have : r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases this with h | h <;> [exact Or.inl ⟨hr, h⟩; exact Or.inr ⟨hr, h⟩]
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hc1 := padicBallModP_card_eq hp (Nat.zero_le M) (by
    have h3_ge : 3 ≤ 3 ^ (1 + M) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ 1 + M)
    exact coprimeModP_mem_iff.mpr ⟨by omega, by decide⟩ : 1 ∈ coprimeModP 3 (1 + M))
  have hc2 := padicBallModP_card_eq hp (Nat.zero_le M) (by
    have h3_ge : 3 ≤ 3 ^ (1 + M) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ 1 + M)
    exact coprimeModP_mem_iff.mpr ⟨by omega, by decide⟩ : 2 ∈ coprimeModP 3 (1 + M))
  have hcard_tot : ((coprimeModP 3 (1 + M)).card : ℝ) = 2 * ((3 ^ M : ℕ) : ℝ) := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2, show M - 0 = M by omega]; push_cast; ring
  have hs1 := hball_bd 1 (by decide)
  have hs2 := hball_bd 2 (by decide)
  unfold ballMeanModP at hs1 hs2
  rw [hc1, show M - 0 = M by omega] at hs1
  rw [hc2, show M - 0 = M by omega] at hs2
  have h3M_pos : (0 : ℝ) < ((3 ^ M : ℕ) : ℝ) := by exact_mod_cast pow_pos (by decide : 0 < 3) M
  unfold p3Hb
  rw [sum_p3Level_eq M (fun r => (statSyracuseDensity 3 c 1 M r) ^ (-q₀)), card_p3Level, hcard_tot,
    hunion, Finset.sum_union hdisj]
  have hb1 : ∑ r ∈ padicBallModP 3 M 0 1, (statSyracuseDensity 3 c 1 M r) ^ (-q₀) ≤
      ((3 / 2 : ℝ) * C_A) ^ q₀ * ((3 ^ M : ℕ) : ℝ) := (div_le_iff₀ h3M_pos).mp hs1
  have hb2 : ∑ r ∈ padicBallModP 3 M 0 2, (statSyracuseDensity 3 c 1 M r) ^ (-q₀) ≤
      ((3 / 2 : ℝ) * C_A) ^ q₀ * ((3 ^ M : ℕ) : ℝ) := (div_le_iff₀ h3M_pos).mp hs2
  rw [div_le_iff₀ (by linarith)]; linarith

/-! ## 2. Unconditional `p = 3, α = 1` `T0-raw` Martingale Flattening Theorem -/

private lemma cauchy_of_mono_bdd {a : ℕ → ℝ} {C : ℝ}
    (hmono : ∀ M d : ℕ, a M ≤ a (M + d)) (hbdd : ∀ M : ℕ, a M ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ d : ℕ, a (M + d) - a M < δ := by
  have hbddA : BddAbove (Set.range a) := ⟨C, by rintro _ ⟨M, rfl⟩; exact hbdd M⟩
  have hlt : (⨆ M, a M) - δ < ⨆ M, a M := by linarith
  obtain ⟨M₀, hM₀⟩ := exists_lt_of_lt_ciSup hlt
  refine ⟨M₀, fun M hM d => ?_⟩
  have h1 : a M₀ ≤ a M := by
    simpa [Nat.add_sub_cancel' hM] using hmono M₀ (M - M₀)
  have h2 : a (M + d) ≤ ⨆ k, a k := le_ciSup hbddA (M + d)
  linarith

/-- **Unconditional `p = 3`, all `3 ∤ c`, `α = 1` `T0-raw` flattening theorem.**
Proves (i) uniform-in-`d` vanishing of `E_{ν_b}[KL]`, `E_{ν_b}[TV]`, and `E_{ν_b}[d * γ_μ(q)]`
for all `q ∈ (1, 2)` as `b → ∞`, and (ii) uniform-in-`b` `O_q(1 / d)` and `q = 2`
`O(log(b + d + 2) / d)` flattening bounds. -/
theorem p3_a1_unconditional_raw_carry_t0_flattening {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    (∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ b ≥ B₀, ∀ d ≥ 1,
      nuExpect (p3Hb c (b - 1)) (fun x => condKL (rawCarry (p3Hb c (b - 1)) (p3Hbd c (b - 1) d) x)) < ε ∧
      nuExpect (p3Hb c (b - 1)) (fun x => condTV (rawCarry (p3Hb c (b - 1)) (p3Hbd c (b - 1) d) x)) < ε ∧
      nuExpect (p3Hb c (b - 1)) (fun x => (d : ℝ) * condGamma 3 d q (rawCarry (p3Hb c (b - 1)) (p3Hbd c (b - 1) d) x)) < ε) ∧
    (∃ Kq K2 : ℝ, 0 < Kq ∧ 0 < K2 ∧ ∀ b ≥ 1, ∀ d ≥ 1,
      nuExpect (p3Hb c (b - 1)) (fun x => condGamma 3 d q (rawCarry (p3Hb c (b - 1)) (p3Hbd c (b - 1) d) x)) ≤ Kq / (d : ℝ) ∧
      nuExpect (p3Hb c (b - 1)) (fun x => condGamma 3 d 2 (rawCarry (p3Hb c (b - 1)) (p3Hbd c (b - 1) d) x)) ≤
        K2 * Real.log ((b + d + 2 : ℕ) : ℝ) / (d : ℝ)) := by
  obtain ⟨⟨CL2, hCL2, hL2⟩, hLp_all, ⟨CKL, hCKL, hKL⟩⟩ := statSyracuseDensity_three_one_l2_lp_orlicz_bounds
  obtain ⟨Cq, hCq, hLp⟩ := hLp_all hq1 hq2
  obtain ⟨q₀, C₀, hq₀, hC₀, hneg⟩ := p3_a1_neg_moment_all_c_bound
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  refine ⟨?_, ?_⟩
  · intro ε hε
    have hkl_mono : ∀ M d : ℕ, statHaarKL 3 c 1 M ≤ statHaarKL 3 c 1 (M + d) := fun M d => by
      have ⟨hc_eq, hnn⟩ := raw_carry_kl_chain_rule_and_nonneg
        (p3Hb_pos hc M) (p3Hbd_pos hc M d) (p3Hbd_martingale hc M d)
      rw [p3HaarKL_child_eq, p3HaarKL_eq_statHaarKL] at hc_eq; linarith
    have hlp_mono : ∀ M d : ℕ, lpMean q (p3Hb c M) ≤ lpMean q (p3Hb c (M + d)) := fun M d => by
      rw [← p3LpMean_child_eq c hc q M d]
      have hmart := p3Hbd_martingale hc M d
      rw [lpMean_eq_sum_rpow q (fun x => (p3Hb_pos hc M x).le),
        lpMean_eq_sum_rpow q (fun y => (p3Hbd_pos hc M d y).le),
        Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
      have hg : (0 : ℝ) < (Fintype.card (Fin (3 ^ d)) : ℝ) := by exact_mod_cast Fintype.card_pos (α := Fin (3 ^ d))
      have hfib : ∀ x : P3Level M, (p3Hb c M x) ^ q ≤
          (∑ j : Fin (3 ^ d), (p3Hbd c M d (x, j)) ^ q) / (Fintype.card (Fin (3 ^ d)) : ℝ) := fun x => by
        have hj := (convexOn_rpow hq1.le).map_sum_le
          (t := Finset.univ) (w := fun _ : Fin (3 ^ d) => (Fintype.card (Fin (3 ^ d)) : ℝ)⁻¹)
          (p := fun j : Fin (3 ^ d) => p3Hbd c M d (x, j))
          (fun _ _ => inv_nonneg.mpr hg.le)
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hg.ne'])
          (fun j _ => (p3Hbd_pos hc M d (x, j)).le)
        simp only [smul_eq_mul] at hj
        rwa [show ∑ j : Fin (3 ^ d), (Fintype.card (Fin (3 ^ d)) : ℝ)⁻¹ * p3Hbd c M d (x, j) = p3Hb c M x by
            rw [← Finset.mul_sum, ← hmart x]; ring,
          show ∑ j : Fin (3 ^ d), (Fintype.card (Fin (3 ^ d)) : ℝ)⁻¹ * (p3Hbd c M d (x, j)) ^ q =
            (∑ j : Fin (3 ^ d), (p3Hbd c M d (x, j)) ^ q) / (Fintype.card (Fin (3 ^ d)) : ℝ) by
            rw [← Finset.mul_sum]; ring] at hj
      have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hfib x
      rw [← Finset.sum_div] at hsum
      have hk : (0 : ℝ) < (Fintype.card (P3Level M) : ℝ) := by exact_mod_cast Fintype.card_pos (α := P3Level M)
      have hdiv := div_le_div_of_nonneg_right hsum hk.le
      rwa [div_div, mul_comm (Fintype.card (Fin (3 ^ d)) : ℝ)] at hdiv
    have hlp_bdd : ∀ M : ℕ, lpMean q (p3Hb c M) ≤ Cq := fun M => by
      rw [lpMean_eq_sum_rpow q (fun x => (p3Hb_pos hc M x).le)]
      unfold p3Hb
      rw [sum_p3Level_eq M (fun r => (statSyracuseDensity 3 c 1 M r) ^ q), card_p3Level]
      exact hLp hc
    have hkl_bdd : ∀ M : ℕ, statHaarKL 3 c 1 M ≤ CKL := fun M => hKL hc
    set C1 : ℝ := q / ((q - 1) * Real.log 3)
    set C2 : ℝ := (4 / (q * (q - 1))) * Cq ^ ((2 - q) / q)
    have hC1_pos : 0 < C1 := by positivity
    have hC2_pos : 0 < C2 := by positivity
    set δkl : ℝ := min ε (ε ^ 2)
    set δlp : ℝ := (ε / C1) ^ 2 / C2
    obtain ⟨M1, hM1⟩ := cauchy_of_mono_bdd hkl_mono hkl_bdd (by positivity : 0 < δkl)
    obtain ⟨M2, hM2⟩ := cauchy_of_mono_bdd hlp_mono hlp_bdd (by positivity : 0 < δlp)
    refine ⟨max M1 M2 + 1, by omega, fun b hb d hd => ?_⟩
    set M := b - 1
    have hM_ge1 : M1 ≤ M := by omega
    have hM_ge2 : M2 ≤ M := by omega
    have hkl_diff : statHaarKL 3 c 1 (M + d) - statHaarKL 3 c 1 M < δkl := hM1 M hM_ge1 d
    have hlp_diff : lpMean q (p3Hb c (M + d)) - lpMean q (p3Hb c M) < δlp := hM2 M hM_ge2 d
    have ⟨hchain, _⟩ := raw_carry_kl_chain_rule_and_nonneg
      (p3Hb_pos hc M) (p3Hbd_pos hc M d) (p3Hbd_martingale hc M d)
    rw [p3HaarKL_child_eq, p3HaarKL_eq_statHaarKL] at hchain
    have htv_pinsker := (raw_carry_tv_pinsker_and_lq_diff_identity (q := q)
      (p3Hb_pos hc M) (p3Hbd_pos hc M d) (p3Hb_mean_eq_one hc M) (p3Hbd_martingale hc M d)).2.1
    rw [p3HaarKL_child_eq, p3HaarKL_eq_statHaarKL] at htv_pinsker
    have hkl_lt : nuExpect (p3Hb c M) (fun x => condKL (rawCarry (p3Hb c M) (p3Hbd c M d) x)) < ε := by
      linarith [hchain, hkl_diff, min_le_left ε (ε ^ 2)]
    have htv_lt : nuExpect (p3Hb c M) (fun x => condTV (rawCarry (p3Hb c M) (p3Hbd c M d) x)) < ε := by
      have htv_sq : (nuExpect (p3Hb c M) (fun x => condTV (rawCarry (p3Hb c M) (p3Hbd c M d) x))) ^ 2 < ε ^ 2 := by
        linarith [htv_pinsker, hkl_diff, min_le_right ε (ε ^ 2)]
      nlinarith [sq_nonneg (nuExpect (p3Hb c M) (fun x => condTV (rawCarry (p3Hb c M) (p3Hbd c M d) x)) - ε)]
    have hgam_lt : nuExpect (p3Hb c M) (fun x => (d : ℝ) * condGamma 3 d q (rawCarry (p3Hb c M) (p3Hbd c M d) x)) < ε := by
      have hmj := raw_carry_minkowski_jensen_c0_free (p := 3) (d := d) (by decide) hd hq1
        (p3Hb_pos hc M) (p3Hbd_pos hc M d) (p3Hb_mean_eq_one hc M) (p3Hbd_martingale hc M d)
      have huc := martingale_lq_two_uniform_convexity_inc hq1 hq2.le
        (p3Hb_pos hc M) (p3Hbd_pos hc M d) (p3Hbd_martingale hc M d)
      rw [p3LpMean_child_eq c hc q M d] at huc
      have hnorm_pow : (lpNorm q (p3Hbd c M d)) ^ (2 - q) ≤ Cq ^ ((2 - q) / q) := by
        unfold lpNorm
        rw [← Real.rpow_mul (lpMean_nonneg q _), p3LpMean_child_eq c hc q M d,
          show 1 / q * (2 - q) = (2 - q) / q by ring]
        exact Real.rpow_le_rpow (lpMean_nonneg q _) (hlp_bdd (M + d)) (by positivity)
      have hinc_sq : (lpNorm q (fun y => p3Hbd c M d y - p3Hb c M y.1)) ^ 2 < (ε / C1) ^ 2 := by
        have hstep : (lpNorm q (fun y => p3Hbd c M d y - p3Hb c M y.1)) ^ 2 ≤
            C2 * (lpMean q (p3Hb c (M + d)) - lpMean q (p3Hb c M)) :=
          huc.trans (by
            dsimp [C2]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnorm_pow (by positivity))
              (sub_nonneg.mpr (hlp_mono M d)))
        have hlt_rhs : C2 * (lpMean q (p3Hb c (M + d)) - lpMean q (p3Hb c M)) < C2 * δlp :=
          mul_lt_mul_of_pos_left hlp_diff hC2_pos
        have heq_rhs : C2 * δlp = (ε / C1) ^ 2 := by dsimp [δlp]; field_simp [hC2_pos.ne']
        linarith
      have hnorm_lt : lpNorm q (fun y => p3Hbd c M d y - p3Hb c M y.1) < ε / C1 := by
        nlinarith [lpNorm_nonneg q (fun y => p3Hbd c M d y - p3Hb c M y.1), div_pos hε hC1_pos]
      have : C1 * lpNorm q (fun y => p3Hbd c M d y - p3Hb c M y.1) < ε := by
        have := mul_lt_mul_of_pos_left hnorm_lt hC1_pos; field_simp [hC1_pos.ne'] at this; linarith
      exact hmj.trans_lt this
    exact ⟨hkl_lt, htv_lt, hgam_lt⟩
  · set θq : ℝ := (1 + q₀) / (q + q₀)
    set θ2 : ℝ := (1 + q₀) / (2 + q₀)
    have hθq_pos : 0 < θq := div_pos (by linarith) (by linarith)
    have hθ2_pos : 0 < θ2 := div_pos (by linarith) (by linarith)
    set Kq : ℝ := max 1 ((θq * Real.log Cq + (1 - θq) * Real.log C₀) / (θq * (q - 1) * Real.log 3))
    set C_cst : ℝ := max 0 (Real.log (max CL2 1)) + max 0 (Real.log (max C₀ 1))
    set K2 : ℝ := max 1 ((C_cst + 5) / (θ2 * Real.log 3))
    refine ⟨Kq, K2, by positivity, by positivity, fun b hb d hd => ?_⟩
    set M := b - 1
    have hdis_q : (∑ x : P3Level M, (p3Hb c M x) ^ q *
        condRenyiZ q (rawCarry (p3Hb c M) (p3Hbd c M d) x)) / (Fintype.card (P3Level M) : ℝ) ≤ Cq := by
      rw [raw_carry_renyi_q_disintegration_eq hq_pos (p3Hb_pos hc M) (p3Hbd_pos hc M d)
        (p3Hbd_martingale hc M d), p3LpMean_child_eq c hc q M d,
        lpMean_eq_sum_rpow q (fun x => (p3Hb_pos hc (M + d) x).le)]
      unfold p3Hb
      rw [sum_p3Level_eq (M + d) (fun r => (statSyracuseDensity 3 c 1 (M + d) r) ^ q), card_p3Level]
      exact hLp hc
    have hhb_q := (raw_carry_holder_bridge_unif_b (p := 3) (d := d) (by decide) hd hq1 hq₀ hCq hC₀
      (p3Hb_pos hc M) (p3Hbd_pos hc M d) (p3Hb_mean_eq_one hc M) hdis_q (hneg hc)).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hq_res : nuExpect (p3Hb c M) (fun x => condGamma 3 d q (rawCarry (p3Hb c M) (p3Hbd c M d) x)) ≤ Kq / (d : ℝ) := by
      refine hhb_q.trans ?_
      have hdiv_eq : (θq * Real.log Cq + (1 - θq) * Real.log C₀) / (θq * (q - 1) * Real.log 3 * (d : ℝ)) =
          ((θq * Real.log Cq + (1 - θq) * Real.log C₀) / (θq * (q - 1) * Real.log 3)) / (d : ℝ) := by
        rw [div_div]
      rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num]
      change (θq * Real.log Cq + (1 - θq) * Real.log C₀) / (θq * (q - 1) * Real.log 3 * (d : ℝ)) ≤ Kq / (d : ℝ)
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hd_pos.le
    set Cq2 : ℝ := max CL2 1 * ((b + d + 2 : ℕ) : ℝ) ^ 5
    have hCq2_pos : 0 < Cq2 := by positivity
    have hdis_2 : (∑ x : P3Level M, (p3Hb c M x) ^ (2 : ℝ) *
        condRenyiZ 2 (rawCarry (p3Hb c M) (p3Hbd c M d) x)) / (Fintype.card (P3Level M) : ℝ) ≤ Cq2 := by
      rw [raw_carry_renyi_q_disintegration_eq (by norm_num : (0 : ℝ) < 2) (p3Hb_pos hc M) (p3Hbd_pos hc M d)
        (p3Hbd_martingale hc M d), p3LpMean_child_eq c hc 2 M d,
        lpMean_eq_sum_rpow 2 (fun x => (p3Hb_pos hc (M + d) x).le)]
      unfold p3Hb
      rw [sum_p3Level_eq (M + d) (fun r => (statSyracuseDensity 3 c 1 (M + d) r) ^ (2 : ℝ)), card_p3Level]
      have h2 := hL2 (c := c) (M := M + d) hc
      have hle_sum : ∑ r ∈ coprimeModP 3 (1 + (M + d)), (statSyracuseDensity 3 c 1 (M + d) r) ^ (2 : ℝ) =
          ∑ r ∈ coprimeModP 3 (1 + (M + d)), (statSyracuseDensity 3 c 1 (M + d) r) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => Real.rpow_two _
      rw [hle_sum]
      calc (∑ r ∈ coprimeModP 3 (1 + (M + d)), (statSyracuseDensity 3 c 1 (M + d) r) ^ 2) /
            ((coprimeModP 3 (1 + (M + d))).card : ℝ)
          ≤ CL2 * ((M + d + 2 : ℕ) : ℝ) ^ 5 := h2
        _ ≤ max CL2 1 * ((b + d + 2 : ℕ) : ℝ) ^ 5 := by
            refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (by positivity)
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : M + d + 2 ≤ b + d + 2)) 5
    have hhb_2 := (raw_carry_holder_bridge_unif_b (p := 3) (d := d) (by decide) hd
      (by norm_num : (1 : ℝ) < 2) hq₀ hCq2_pos hC₀
      (p3Hb_pos hc M) (p3Hbd_pos hc M d) (p3Hb_mean_eq_one hc M) hdis_2 (hneg hc)).2
    have h2_res : nuExpect (p3Hb c M) (fun x => condGamma 3 d 2 (rawCarry (p3Hb c M) (p3Hbd c M d) x)) ≤
        K2 * Real.log ((b + d + 2 : ℕ) : ℝ) / (d : ℝ) := by
      have hlog4_gt1 : (1 : ℝ) ≤ Real.log ((b + d + 2 : ℕ) : ℝ) := by
        have h4 : (4 : ℝ) ≤ ((b + d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ b + d + 2)
        have h3_le : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((b + d + 2 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) (h3_le.trans h4)
      have hθ2_lt1 : θ2 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hnum_le : θ2 * Real.log Cq2 + (1 - θ2) * Real.log C₀ ≤
          (C_cst + 5) * Real.log ((b + d + 2 : ℕ) : ℝ) := by
        have hlog_Cq2 : Real.log Cq2 = Real.log (max CL2 1) + 5 * Real.log ((b + d + 2 : ℕ) : ℝ) := by
          dsimp [Cq2]
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
        have hlog_C0_le : Real.log C₀ ≤ max 0 (Real.log (max C₀ 1)) :=
          (Real.log_le_log hC₀ (le_max_left C₀ 1)).trans (le_max_right _ _)
        have hlog_CL2_le : Real.log (max CL2 1) ≤ max 0 (Real.log (max CL2 1)) := le_max_right _ _
        have hlog_nn : 0 ≤ Real.log ((b + d + 2 : ℕ) : ℝ) := by linarith
        have h1 : θ2 * Real.log Cq2 ≤
            max 0 (Real.log (max CL2 1)) + 5 * Real.log ((b + d + 2 : ℕ) : ℝ) := by
          rw [hlog_Cq2]; nlinarith [hθ2_pos, hθ2_lt1, le_max_left 0 (Real.log (max CL2 1)), hlog_CL2_le, hlog_nn]
        have h2 : (1 - θ2) * Real.log C₀ ≤ max 0 (Real.log (max C₀ 1)) := by
          nlinarith [hθ2_pos, hθ2_lt1, le_max_left 0 (Real.log (max C₀ 1)), hlog_C0_le]
        have hC_nn : 0 ≤ C_cst := add_nonneg (le_max_left _ _) (le_max_left _ _)
        dsimp [C_cst] at hC_nn ⊢; nlinarith [h1, h2, hlog4_gt1, hC_nn]
      refine hhb_2.trans ?_
      rw [show (2 : ℝ) - 1 = 1 by norm_num, mul_one]
      have hden_pos : 0 < θ2 * Real.log 3 * (d : ℝ) := by positivity
      calc (θ2 * Real.log Cq2 + (1 - θ2) * Real.log C₀) / (θ2 * Real.log 3 * (d : ℝ))
          ≤ ((C_cst + 5) * Real.log ((b + d + 2 : ℕ) : ℝ)) / (θ2 * Real.log 3 * (d : ℝ)) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = ((C_cst + 5) / (θ2 * Real.log 3)) * Real.log ((b + d + 2 : ℕ) : ℝ) / (d : ℝ) := by
            field_simp [hθ2_pos.ne', hlog3.ne', hd_pos.ne']
        _ ≤ K2 * Real.log ((b + d + 2 : ℕ) : ℝ) / (d : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hd_pos.le
    exact ⟨hq_res, h2_res⟩

/-! ## 3. Unconditional `SB #671` Finite `α_max` Upper Bound (All `α > 0` & `α = 1`) -/

/-- **Unconditional `SB #671` all-`α > 0` finite `α_max` upper bound.** -/
theorem p3_all_alpha_finite_alpha_max_upper_bound {c : ℤ} {α : ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hα : 0 < α) :
    rLo3 ((2 : ℝ) ^ α) ≤ feketeKrasikovFloor 3 α ∧
    1 - Real.log (feketeKrasikovFloor 3 α) / Real.log 3 ≤
      1 - Real.log (rLo3 ((2 : ℝ) ^ α)) / Real.log 3 := by
  have hp : Nat.Prime 3 := by decide
  have ht_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hrlo_pos : 0 < rLo3 ((2 : ℝ) ^ α) := by
    unfold rLo3 denomD3; positivity
  have hgeom : ∀ M : ℕ, ∀ r ∈ coprimeModP 3 (1 + M),
      (2 / (1 + (2 : ℝ) ^ α)) * (rLo3 ((2 : ℝ) ^ α)) ^ M ≤ statSyracuseDensity 3 c α M r := by
    intro M; induction M with
    | zero =>
        intro r hr; simp only [pow_zero, mul_one, add_zero] at hr ⊢
        exact (statSyracuseDensity_three_alpha_seed_bounds hc hα hr).1
    | succ M ih =>
        intro r hr
        have hs := (statSyracuseDensity_three_alpha_tree_doubling_sandwich hc hα M r hr).1
        have hrm := mod_pow_mem_coprimeModP hp (by omega : 1 ≤ 1 + M) hr
        calc (2 / (1 + (2 : ℝ) ^ α)) * (rLo3 ((2 : ℝ) ^ α)) ^ (M + 1)
            = rLo3 ((2 : ℝ) ^ α) * ((2 / (1 + (2 : ℝ) ^ α)) * (rLo3 ((2 : ℝ) ^ α)) ^ M) := by
              rw [pow_succ]; ring
          _ ≤ rLo3 ((2 : ℝ) ^ α) * statSyracuseDensity 3 c α M (r % 3 ^ (1 + M)) :=
              mul_le_mul_of_nonneg_left (ih _ hrm) hrlo_pos.le
          _ ≤ statSyracuseDensity 3 c α (M + 1) r := hs
  have hmin_ge : ∀ M : ℕ, (1 / (1 + (2 : ℝ) ^ α)) * (rLo3 ((2 : ℝ) ^ α)) ^ M ≤
      minSyracuseDensity 3 1 α M := fun M => by
    have hne := coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)
    rw [← minSyracuseDensity_eq_one (M := M) hp (by decide) hc hα]
    unfold minSyracuseDensity; rw [dite_eq_left hne]
    refine Finset.le_inf' hne _ fun r hr => ?_
    have h1 := hgeom M r hr
    have h2 := KrasikovSubexpMinToQ1Bridge.statSyracuseDensity_le_card_mul_norm hp (by decide) hc hα hr
    have hcard : ((coprimeModP 3 1).card : ℝ) = 2 := by
      have : (coprimeModP 3 1).card = 2 := by decide
      exact_mod_cast this
    rw [hcard] at h2
    have hdiv : (1 / (1 + (2 : ℝ) ^ α)) * (rLo3 ((2 : ℝ) ^ α)) ^ M =
        (2 / (1 + (2 : ℝ) ^ α)) * (rLo3 ((2 : ℝ) ^ α)) ^ M / 2 := by ring
    linarith [h1, h2, hdiv]
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity 3 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩; rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp (by decide) (by decide) hα) (by positivity)
  have hρ_ge : rLo3 ((2 : ℝ) ^ α) ≤ feketeKrasikovFloor 3 α := by
    have hconst_pos : 0 < 1 / (1 + (2 : ℝ) ^ α) := by positivity
    have hlim : Tendsto (fun M : ℕ => ((1 / (1 + (2 : ℝ) ^ α)) ^ ((1 : ℝ) / (M : ℝ))) * rLo3 ((2 : ℝ) ^ α))
        atTop (𝓝 (1 * rLo3 ((2 : ℝ) ^ α))) := by
      refine Tendsto.mul_const _ ?_
      have h0 : Tendsto (fun M : ℕ => (1 : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 1
      have h1 : Tendsto (fun M : ℕ => (1 / (1 + (2 : ℝ) ^ α)) ^ ((1 : ℝ) / (M : ℝ)))
          atTop (𝓝 ((1 / (1 + (2 : ℝ) ^ α)) ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hconst_pos.ne').tendsto.comp h0
      rwa [Real.rpow_zero] at h1
    rw [one_mul] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    calc (1 / (1 + (2 : ℝ) ^ α)) ^ ((1 : ℝ) / (M : ℝ)) * rLo3 ((2 : ℝ) ^ α)
        = ((1 / (1 + (2 : ℝ) ^ α)) * (rLo3 ((2 : ℝ) ^ α)) ^ M) ^ ((1 : ℝ) / (M : ℝ)) := by
            rw [Real.mul_rpow hconst_pos.le (pow_nonneg hrlo_pos.le M),
              ← Real.rpow_natCast (rLo3 ((2 : ℝ) ^ α)) M, ← Real.rpow_mul hrlo_pos.le,
              mul_one_div_cancel hM_pos.ne', Real.rpow_one]
      _ ≤ (minSyracuseDensity 3 1 α M) ^ ((1 : ℝ) / (M : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (hmin_ge M) (by positivity)
      _ ≤ feketeKrasikovFloor 3 α := le_ciSup hbdd ⟨M, hM⟩
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨hρ_ge, ?_⟩
  have hlog_le := Real.log_le_log hrlo_pos hρ_ge
  linarith [div_le_div_of_nonneg_right hlog_le hlog3.le]

/-- Explicit `α = 1` specialisation: `α_max(ν_{3,1}) ≤ log(21 / 2) / log 3 ≈ 2.140314`. -/
theorem p3_a1_alpha_max_le_log_21_over_2 :
    (2 / 7 : ℝ) ≤ feketeKrasikovFloor 3 1 ∧
    1 - Real.log (feketeKrasikovFloor 3 1) / Real.log 3 ≤ Real.log (21 / 2 : ℝ) / Real.log 3 := by
  have ⟨h1, h2⟩ := p3_all_alpha_finite_alpha_max_upper_bound (c := 1) (α := 1) (by decide) one_pos
  have hrlo : rLo3 ((2 : ℝ) ^ (1 : ℝ)) = 2 / 7 := by unfold rLo3 denomD3; norm_num
  have hlog_eq : 1 - Real.log (2 / 7 : ℝ) / Real.log 3 = Real.log (21 / 2 : ℝ) / Real.log 3 := by
    have hlog3 : Real.log (3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h21 : Real.log (21 / 2 : ℝ) = Real.log 3 - Real.log (2 / 7 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [h21, sub_div, div_self hlog3]
  rw [hrlo] at h1 h2; exact ⟨h1, h2.trans_eq hlog_eq⟩

/-! ## 4. Negative-Control Separations (`SB #677` `det1`, Zero-Carry, & Frozen Regimes) -/

/-- Exact `SB #677` `det1` single-step KL divergence `∑_d (w_d / p) * log w_d`. -/
def det1StepKL (p : ℕ) (c : ℝ) : ℝ :=
  (∑ d : Fin p, sb677StepWeight p c d * Real.log (sb677StepWeight p c d)) / (p : ℝ)

/-- Exact `SB #677` `det1` single-step Rényi-`q` deficit `log(p⁻¹ ∑_d w_d^q) / ((q - 1) log p)`. -/
def det1StepGamma (p : ℕ) (c q : ℝ) : ℝ :=
  Real.log ((∑ d : Fin p, (sb677StepWeight p c d) ^ q) / (p : ℝ)) / ((q - 1) * Real.log (p : ℝ))

/-- Exact `SB #677` `det1` and zero-carry negative-control separations against `T0-raw`. -/
theorem sb677_det1_and_zero_carry_raw_carry_separation {p : ℕ} (hp : 2 ≤ p)
    {c q : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hq : 1 < q) :
    (0 < det1StepKL p c ∧ 0 < det1StepGamma p c q) ∧
    (∀ b d : ℕ, ∀ (Hb : Fin b → ℝ), (∀ x, 0 < Hb x) →
      (∑ x, Hb x) / (Fintype.card (Fin b) : ℝ) = 1 →
      1 ≤ b → 1 ≤ d →
      let Hbd : Fin b × (Fin d → Fin p) → ℝ := fun y => Hb y.1 * sb677ProdWeight p d c y.2
      nuExpect Hb (fun x => condKL (rawCarry Hb Hbd x)) = (d : ℝ) * det1StepKL p c ∧
      nuExpect Hb (fun x => condGamma p d q (rawCarry Hb Hbd x)) = det1StepGamma p c q) ∧
    (∀ d : ℕ, 1 ≤ d →
      let z : Fin (p ^ d) → ℝ := fun i => if i.val = 0 then 1 else 0
      (∑ i : Fin (p ^ d), z i * Real.log ((Fintype.card (Fin (p ^ d)) : ℝ) * z i)) = (d : ℝ) * Real.log (p : ℝ) ∧
      Real.log (condRenyiZ q z) / ((q - 1) * (d : ℝ) * Real.log (p : ℝ)) = 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hp)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hstep_sum : (∑ d : Fin p, sb677StepWeight p c d) / (p : ℝ) = 1 := by
    rw [sb677_step_sum hp c, div_self hp_pos.ne']
  have hkl_pos : 0 < det1StepKL p c := by
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp]
    have hstrict := strictConvexOn_mul_log.2
      (show (0 : ℝ) < c by exact hc0).le (show (0 : ℝ) < sb677WHi p c by linarith [sb677WHi_gt_one hp hc1]).le
      (show c ≠ sb677WHi p c by linarith [sb677WHi_gt_one hp hc1])
      (by positivity : 0 < (1 / (p : ℝ))) (div_pos hpm1_pos hp_pos)
      (by field_simp [hp_pos.ne']; ring)
    simp only [smul_eq_mul] at hstrict
    have hcomb : (1 / (p : ℝ)) * c + ((p : ℝ) - 1) / (p : ℝ) * sb677WHi p c = 1 := by
      unfold sb677WHi; field_simp [hp_pos.ne', hpm1_pos.ne']; ring
    rw [hcomb, Real.log_one, mul_zero] at hstrict
    have hsum_eq : det1StepKL p c =
        (1 / (p : ℝ)) * (c * Real.log c) + ((p : ℝ) - 1) / (p : ℝ) * (sb677WHi p c * Real.log (sb677WHi p c)) := by
      unfold det1StepKL sb677StepWeight
      have h0 : Fin.mk 0 (by omega : 0 < p) ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [ite_true]
      have her : ∑ x ∈ Finset.univ.erase (Fin.mk 0 (by omega : 0 < p)),
          (if x.val = 0 then c else sb677WHi p c) * Real.log (if x.val = 0 then c else sb677WHi p c) =
          ((p : ℝ) - 1) * (sb677WHi p c * Real.log (sb677WHi p c)) := by
        calc ∑ x ∈ Finset.univ.erase (Fin.mk 0 (by omega : 0 < p)),
              (if x.val = 0 then c else sb677WHi p c) * Real.log (if x.val = 0 then c else sb677WHi p c)
            = ∑ _x ∈ Finset.univ.erase (Fin.mk 0 (by omega : 0 < p)),
              (sb677WHi p c * Real.log (sb677WHi p c)) :=
              Finset.sum_congr rfl fun x hx => by
                have hne : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                simp [hne]
          _ = ((p : ℝ) - 1) * (sb677WHi p c * Real.log (sb677WHi p c)) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_fin, nsmul_eq_mul,
                Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [her]; ring
    linarith [hstrict, hsum_eq]
  have hgam_pos : 0 < det1StepGamma p c q := by
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp]
    have hsum_gt : 1 < (∑ d : Fin p, (sb677StepWeight p c d) ^ q) / (p : ℝ) := by
      have hstrict := (strictConvexOn_rpow hq).2
        (show 0 ≤ c from hc0.le) (show 0 ≤ sb677WHi p c by linarith [sb677WHi_gt_one hp hc1])
        (show c ≠ sb677WHi p c by linarith [sb677WHi_gt_one hp hc1])
        (by positivity : 0 < (1 / (p : ℝ))) (div_pos hpm1_pos hp_pos)
        (by field_simp [hp_pos.ne']; ring)
      simp only [smul_eq_mul] at hstrict
      have hcomb : (1 / (p : ℝ)) * c + ((p : ℝ) - 1) / (p : ℝ) * sb677WHi p c = 1 := by
        unfold sb677WHi; field_simp [hp_pos.ne', hpm1_pos.ne']; ring
      rw [hcomb, Real.one_rpow] at hstrict
      have hsum_eq : (∑ d : Fin p, (sb677StepWeight p c d) ^ q) / (p : ℝ) =
          (1 / (p : ℝ)) * c ^ q + ((p : ℝ) - 1) / (p : ℝ) * (sb677WHi p c) ^ q := by
        unfold sb677StepWeight
        have h0 : Fin.mk 0 (by omega : 0 < p) ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ h0]; simp only [ite_true]
        have her : ∑ x ∈ Finset.univ.erase (Fin.mk 0 (by omega : 0 < p)),
            (if x.val = 0 then c else sb677WHi p c) ^ q = ((p : ℝ) - 1) * (sb677WHi p c) ^ q := by
          calc ∑ x ∈ Finset.univ.erase (Fin.mk 0 (by omega : 0 < p)),
                (if x.val = 0 then c else sb677WHi p c) ^ q
              = ∑ _x ∈ Finset.univ.erase (Fin.mk 0 (by omega : 0 < p)), (sb677WHi p c) ^ q :=
                Finset.sum_congr rfl fun x hx => by
                  have hne : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                  simp [hne]
            _ = ((p : ℝ) - 1) * (sb677WHi p c) ^ q := by
                rw [Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_fin, nsmul_eq_mul,
                  Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        rw [her]; ring
      linarith [hstrict, hsum_eq]
    unfold det1StepGamma
    exact div_pos (Real.log_pos hsum_gt) (mul_pos (sub_pos.mpr hq) hlogp)
  refine ⟨⟨hkl_pos, hgam_pos⟩, ?_, ?_⟩
  · intro b d Hb hHb hmean hb hd Hbd
    have hcard_g : (Fintype.card (Fin d → Fin p) : ℝ) = (p : ℝ) ^ d := by simp
    have hrc : ∀ x v, rawCarry Hb Hbd x v = sb677ProdWeight p d c v / (p : ℝ) ^ d := fun x v => by
      unfold rawCarry; dsimp [Hbd]; rw [hcard_g]; field_simp [(hHb x).ne', (pow_pos hp_pos d).ne']
    have hsum_Hb : (∑ x : Fin b, Hb x) / (Fintype.card (Fin b) : ℝ) = 1 := hmean
    have hckl : ∀ x : Fin b, condKL (rawCarry Hb Hbd x) = (d : ℝ) * det1StepKL p c := fun x => by
      unfold condKL; simp_rw [hrc x, hcard_g, mul_div_cancel₀ _ (pow_pos hp_pos d).ne']
      have hlog_prod : ∀ v : Fin d → Fin p, Real.log (sb677ProdWeight p d c v) =
          ∑ i : Fin d, Real.log (sb677StepWeight p c (v i)) := fun v => by
        unfold sb677ProdWeight
        exact Real.log_prod fun i _ => (sb677StepWeight_pos hp hc0 hc1 (v i)).ne'
      have hrew : ∀ v : Fin d → Fin p,
          sb677ProdWeight p d c v / (p : ℝ) ^ d * ∑ i : Fin d, Real.log (sb677StepWeight p c (v i)) =
          (∑ i : Fin d, sb677ProdWeight p d c v * Real.log (sb677StepWeight p c (v i))) / (p : ℝ) ^ d :=
        fun v => by rw [div_mul_eq_mul_div, Finset.mul_sum]
      simp_rw [hlog_prod, hrew, ← Finset.sum_div]
      rw [Finset.sum_comm]
      have hcoord : ∀ i : Fin d, ∑ v : Fin d → Fin p, sb677ProdWeight p d c v *
            Real.log (sb677StepWeight p c (v i)) = (p : ℝ) ^ d * det1StepKL p c := fun i => by
        have hf : ∀ v : Fin d → Fin p, sb677ProdWeight p d c v * Real.log (sb677StepWeight p c (v i)) =
            ∏ j : Fin d, (if j = i then sb677StepWeight p c (v j) * Real.log (sb677StepWeight p c (v j))
                          else sb677StepWeight p c (v j)) := fun v => by
          unfold sb677ProdWeight
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [ite_true]
          have hpeq : ∏ j ∈ Finset.univ.erase i,
                (if j = i then sb677StepWeight p c (v j) * Real.log (sb677StepWeight p c (v j))
                 else sb677StepWeight p c (v j)) =
              ∏ j ∈ Finset.univ.erase i, sb677StepWeight p c (v j) :=
            Finset.prod_congr rfl fun j hj => by
              simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
          rw [hpeq]; ring
        simp_rw [hf]
        rw [← Fintype.prod_sum (fun (j : Fin d) (a : Fin p) =>
          if j = i then sb677StepWeight p c a * Real.log (sb677StepWeight p c a)
          else sb677StepWeight p c a)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [ite_true]
        have hpeq2 : ∏ j ∈ Finset.univ.erase i,
              ∑ a : Fin p, (if j = i then sb677StepWeight p c a * Real.log (sb677StepWeight p c a)
                            else sb677StepWeight p c a) =
            ∏ _j ∈ Finset.univ.erase i, (p : ℝ) :=
          Finset.prod_congr rfl fun j hj => by
            simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte, sb677_step_sum hp c]
        rw [hpeq2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        unfold det1StepKL
        have hpd : (p : ℝ) ^ d = (p : ℝ) * (p : ℝ) ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        rw [hpd]; field_simp [hp_pos.ne']
      simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [(pow_pos hp_pos d).ne']
    have hcZ : ∀ x : Fin b, condRenyiZ q (rawCarry Hb Hbd x) =
        ((∑ a : Fin p, (sb677StepWeight p c a) ^ q) / (p : ℝ)) ^ d := fun x => by
      unfold condRenyiZ; simp_rw [hrc x, hcard_g]
      have hdiv : ∀ v : Fin d → Fin p, (sb677ProdWeight p d c v / (p : ℝ) ^ d) ^ q =
          (sb677ProdWeight p d c v) ^ q / ((p : ℝ) ^ d) ^ q :=
        fun v => Real.div_rpow (sb677ProdWeight_pos hp hc0 hc1 v).le (pow_pos hp_pos d).le q
      simp_rw [hdiv, ← Finset.sum_div]
      have hsum_pow : ∑ v : Fin d → Fin p, (sb677ProdWeight p d c v) ^ q =
          (∑ a : Fin p, (sb677StepWeight p c a) ^ q) ^ d := by
        have hp_eq : ∀ v : Fin d → Fin p, (sb677ProdWeight p d c v) ^ q =
            ∏ i : Fin d, (sb677StepWeight p c (v i)) ^ q := fun v => by
          unfold sb677ProdWeight
          have hgen : ∀ s : Finset (Fin d),
              (∏ i ∈ s, sb677StepWeight p c (v i)) ^ q = ∏ i ∈ s, (sb677StepWeight p c (v i)) ^ q := by
            intro s; induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
                rw [Finset.prod_cons, Finset.prod_cons,
                  Real.mul_rpow (sb677StepWeight_pos hp hc0 hc1 (v a)).le
                    (Finset.prod_nonneg fun i _ => (sb677StepWeight_pos hp hc0 hc1 (v i)).le), ih]
          exact hgen Finset.univ
        simp_rw [hp_eq]
        rw [← Fintype.prod_sum (fun (_ : Fin d) (a : Fin p) => (sb677StepWeight p c a) ^ q),
          Finset.prod_const, Finset.card_fin]
      rw [hsum_pow, div_pow, Real.rpow_sub (pow_pos hp_pos d), Real.rpow_one]
      field_simp [(pow_pos hp_pos d).ne', (Real.rpow_pos_of_pos (pow_pos hp_pos d) q).ne']
    have hcgam : ∀ x : Fin b, condGamma p d q (rawCarry Hb Hbd x) = det1StepGamma p c q := fun x => by
      unfold condGamma det1StepGamma; rw [hcZ x, Real.log_pow]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      field_simp [hd_pos.ne', (sub_pos.mpr hq).ne', hlogp.ne']
    constructor
    · unfold nuExpect; simp_rw [hckl, ← Finset.sum_mul]
      rw [show (∑ x : Fin b, Hb x) * ((d : ℝ) * det1StepKL p c) / (Fintype.card (Fin b) : ℝ) =
        ((∑ x : Fin b, Hb x) / (Fintype.card (Fin b) : ℝ)) * ((d : ℝ) * det1StepKL p c) by ring,
        hsum_Hb, one_mul]
    · unfold nuExpect; simp_rw [hcgam, ← Finset.sum_mul]
      rw [show (∑ x : Fin b, Hb x) * det1StepGamma p c q / (Fintype.card (Fin b) : ℝ) =
        ((∑ x : Fin b, Hb x) / (Fintype.card (Fin b) : ℝ)) * det1StepGamma p c q by ring,
        hsum_Hb, one_mul]
  · intro d hd z
    have h0 : Fin.mk 0 (pow_pos (by omega : 0 < p) d) ∈ (Finset.univ : Finset (Fin (p ^ d))) := Finset.mem_univ _
    have hcard_f : (Fintype.card (Fin (p ^ d)) : ℝ) = (p : ℝ) ^ d := by simp
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    constructor
    · rw [← Finset.add_sum_erase _ _ h0]
      simp only [z, ite_true, one_mul, mul_one, hcard_f, Real.log_pow]
      rw [Finset.sum_eq_zero fun i hi => by
        have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [hne], add_zero]
    · unfold condRenyiZ
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [z, ite_true, Real.one_rpow, hcard_f]
      rw [Finset.sum_eq_zero fun i hi => by
        have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [hne, Real.zero_rpow (by linarith : q ≠ 0)], add_zero, mul_one,
        Real.log_rpow (pow_pos hp_pos d), Real.log_pow]
      field_simp [(sub_pos.mpr hq).ne', hd_pos.ne', hlogp.ne']

/-- **Frozen-regime exponential-growth obstruction:** whenever `E[H_{b+d}^q] / E[H_b^q] ≥ p^((q-1)δd)`,
the `q`-size-biased expectation of `Z_q` grows at least exponentially as `p^((q-1)δd)`. -/
theorem frozen_regime_size_biased_renyi_obstruction {κ γ : Type*} [Fintype κ] [Fintype γ]
    [Nonempty κ] [Nonempty γ]
    {p d : ℕ} (hp : 2 ≤ p) {Hb : κ → ℝ} {Hbd : κ × γ → ℝ} {q δ : ℝ}
    (hq : 1 < q) (hHb : ∀ x, 0 < Hb x) (hHbd : ∀ y, 0 < Hbd y)
    (hmart : ∀ x, (∑ c : γ, Hbd (x, c)) / (Fintype.card γ : ℝ) = Hb x)
    (hgrow : (p : ℝ) ^ ((q - 1) * δ * (d : ℝ)) ≤ lpMean q Hbd / lpMean q Hb) :
    (p : ℝ) ^ ((q - 1) * δ * (d : ℝ)) ≤
      (∑ x : κ, (Hb x) ^ q * condRenyiZ q (rawCarry Hb Hbd x)) / ∑ x : κ, (Hb x) ^ q := by
  have _ := hp
  have hk : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hdis := raw_carry_renyi_q_disintegration_eq (by linarith : 0 < q) hHb hHbd hmart
  have hEq : (∑ x : κ, (Hb x) ^ q * condRenyiZ q (rawCarry Hb Hbd x)) / ∑ x : κ, (Hb x) ^ q =
      lpMean q Hbd / lpMean q Hb := by
    rw [← hdis, lpMean_eq_sum_rpow q (fun x => (hHb x).le)]
    field_simp [hk.ne']
  rwa [hEq]

/-! ## 5. Principal Umbrella Theorem (`SB #722`) -/

/-- **Principal `SB #722` theorem (`collatz_conjecture_closed = false`, `wall3_q1_closed = false`):**
Packages unconditional `T0-raw` flattening on `p = 3, α = 1`, `SB #671` finite `α_max` upper bounds
(`≤ log(21 / 2) / log 3` at `α = 1`), `SB #677` negative-control separations, and frozen-regime
size-biased obstruction. Does **not** close `T0-prefix` or `Q1`. -/
theorem krasikov_raw_carry_martingale_flattening_core :
    (∀ {c : ℤ} {q : ℝ}, ¬ ((3 : ℤ) ∣ c) → 1 < q → q < 2 →
      (∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ b ≥ B₀, ∀ d ≥ 1,
        nuExpect (p3Hb c (b - 1)) (fun x => condKL (rawCarry (p3Hb c (b - 1)) (p3Hbd c (b - 1) d) x)) < ε ∧
        nuExpect (p3Hb c (b - 1)) (fun x => condTV (rawCarry (p3Hb c (b - 1)) (p3Hbd c (b - 1) d) x)) < ε ∧
        nuExpect (p3Hb c (b - 1)) (fun x => (d : ℝ) * condGamma 3 d q (rawCarry (p3Hb c (b - 1)) (p3Hbd c (b - 1) d) x)) < ε) ∧
      (∃ Kq K2 : ℝ, 0 < Kq ∧ 0 < K2 ∧ ∀ b ≥ 1, ∀ d ≥ 1,
        nuExpect (p3Hb c (b - 1)) (fun x => condGamma 3 d q (rawCarry (p3Hb c (b - 1)) (p3Hbd c (b - 1) d) x)) ≤ Kq / (d : ℝ) ∧
        nuExpect (p3Hb c (b - 1)) (fun x => condGamma 3 d 2 (rawCarry (p3Hb c (b - 1)) (p3Hbd c (b - 1) d) x)) ≤
          K2 * Real.log ((b + d + 2 : ℕ) : ℝ) / (d : ℝ))) ∧
    ((2 / 7 : ℝ) ≤ feketeKrasikovFloor 3 1 ∧
      1 - Real.log (feketeKrasikovFloor 3 1) / Real.log 3 ≤ Real.log (21 / 2 : ℝ) / Real.log 3) ∧
    (0 < det1StepKL 3 (1 / 3 : ℝ) ∧ 0 < det1StepGamma 3 (1 / 3 : ℝ) (3 / 2 : ℝ)) := by
  refine ⟨fun hc hq1 hq2 => p3_a1_unconditional_raw_carry_t0_flattening hc hq1 hq2,
    p3_a1_alpha_max_le_log_21_over_2,
    (sb677_det1_and_zero_carry_raw_carry_separation (p := 3) (c := 1 / 3) (q := 3 / 2)
      (by decide) (by norm_num) (by norm_num) (by norm_num)).1⟩

end

end CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningCore

/- APAF Bioinformatics | KrasikovRawCarryMartingaleFlatteningCore.lean | Approved | 2026-12-28 -/
