/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovAffineCarryRotationAndPoleNoGoCore
import CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapCore

/-!
# Capped Step-Ratio Reduction & Hot-Pole Uncapped Exclusion (`SB #687`)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
formalisation of the `SB #687` Side-A blueprint (`DE-0516`):

1. `capped_ratio_antitone_and_step_bound`: for every odd prime `p ≥ 3`, `q ∈ [0, 1)`, `L, d ≥ 1`,
   `syrCappedRatio p q L d τ₀` is antitone in `τ₀ > 0`, dominates `syrUncappedRatio p q L d`,
   and satisfies `syrCappedRatio p q L d τ₀ * min (syrMinDensity p q L) τ₀ ≤ syrMinDensity p q (L + d)`.
2. `hot_pole_uncapped_step_upper_bound`: via `SB #686` at the `1^L` Kakutani pole
   `u_L^* = poleRes p L`, `y^* = poleCarry p L 1 % p`, proves
   `syrUncappedRatio p q L 1 ≤ syrDensity p q (L + 1) (u_L^* + p^L y^*) / syrDensity p q L u_L^*
   ≤ (p / (p - 1)) * (1 - poleAtomWeight p q L) * syrMaxDensity p q 1`,
   with certified `p = 3, q = 1/2, L = 2` witness (`≤ 3 / 2`).
3. `capped_ratio_subexp_implies_q1`: any sub-exponential lower bound `Γ_{L, ⌊θ L⌋}(τ₀) ≥ p^{-o(L)}`
   telescopes along `L_{k+1} = L_k + ⌊θ L_k⌋` in `O(log M)` steps to `⨆ M ≥ 1, m_M^{1/M} = 1`
   on `syrMinDensity p q` (`SB #686`), and to `feketeKrasikovFloor p α = 1` (`SB #676`) and
   `dMaxDensity p hp α = 1` (`SB #685`) on `statSyracuseDensity p 1 α`.

Scope note: does **not** prove any sub-exponential lower bound on `Γ_{L, ⌊θ L⌋}(τ₀)`.
-/

namespace CollatzAnalytic.KrasikovCappedRatioAndHotPoleStepExclusionCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovSubexpMinToQ1Bridge
open CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapBase
open CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapCore
open CollatzAnalytic.KrasikovAffineCarryRotationAndPoleNoGoCore

/-! ## 1. Capped Step Ratios, Monotonicity & Full-Domain Step Bound -/

/-- Strictly positive support of `syrProb p q L` inside `coprimeModP p L`. -/
def syrPosSupport (p : ℕ) (q : ℝ) (L : ℕ) : Finset ℕ :=
  (coprimeModP p L).filter fun u => 0 < syrProb p q L u

lemma poleRes_mem_syrPosSupport {p L : ℕ} {q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    poleRes p L ∈ syrPosSupport p q L :=
  Finset.mem_filter.mpr
    ⟨syrPrefixVal_mem_coprimeModP hp hp_odd hL hL (poleWord L),
     lt_of_lt_of_le (pow_pos (sub_pos.mpr hq1) L) (syrProb_pole_ge hq0 hq1)⟩

lemma syrPosSupport_nonempty {p L : ℕ} {q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (syrPosSupport p q L).Nonempty :=
  ⟨poleRes p L, poleRes_mem_syrPosSupport hp hp_odd hL hq0 hq1⟩

lemma syrDensity_nonneg {p M x : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 ≤ syrDensity p q M x :=
  mul_nonneg (Nat.cast_nonneg _)
    (tsum_nonneg fun v => by split_ifs; exact wordProb_nonneg hq0 hq1.le v; exact le_rfl)

lemma syrDensity_pos_of_mem_support {p L u : ℕ} {q : ℝ}
    (hp : p.Prime) (hu : u ∈ syrPosSupport p q L) : 0 < syrDensity p q L u :=
  mul_pos (Nat.cast_pos.mpr (totientPPow_pos hp)) (Finset.mem_filter.mp hu).2

lemma syrProb_le_one {p M x : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    syrProb p q M x ≤ 1 := by
  unfold syrProb
  calc ∑' v : Fin M → ℕ, (if syrPrefixVal p M M v = x then wordProb q v else 0)
      ≤ ∑' v : Fin M → ℕ, wordProb q v :=
        Summable.tsum_le_tsum
          (fun v => by split_ifs; exact le_rfl; exact wordProb_nonneg hq0 hq1.le v)
          (summable_wordProb_ite hq0 hq1 _) (hasSum_wordProb hq0 hq1 M).summable
    _ = 1 := (hasSum_wordProb hq0 hq1 M).tsum_eq

/-- Minimum and maximum of `syrDensity p q M` over `coprimeModP p M`. -/
def syrMinDensity (p : ℕ) (q : ℝ) (M : ℕ) : ℝ :=
  if h : (coprimeModP p M).Nonempty then (coprimeModP p M).inf' h (syrDensity p q M) else 0

def syrMaxDensity (p : ℕ) (q : ℝ) (M : ℕ) : ℝ :=
  if h : (coprimeModP p M).Nonempty then (coprimeModP p M).sup' h (syrDensity p q M) else 0

lemma syrMinDensity_eq_inf' {p M : ℕ} {q : ℝ} (hp : p.Prime) (hM : 1 ≤ M) :
    syrMinDensity p q M = (coprimeModP p M).inf' (coprimeModP_nonempty hp hM) (syrDensity p q M) :=
  dite_eq_left (coprimeModP_nonempty hp hM)

lemma syrMaxDensity_eq_sup' {p M : ℕ} {q : ℝ} (hp : p.Prime) (hM : 1 ≤ M) :
    syrMaxDensity p q M = (coprimeModP p M).sup' (coprimeModP_nonempty hp hM) (syrDensity p q M) :=
  dite_eq_left (coprimeModP_nonempty hp hM)

lemma syrMinDensity_nonneg {p M : ℕ} {q : ℝ} (hp : p.Prime) (hM : 1 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 ≤ syrMinDensity p q M := by
  rw [syrMinDensity_eq_inf' hp hM]; exact Finset.le_inf' _ _ fun _ _ => syrDensity_nonneg hq0 hq1

lemma syrMinDensity_le_one {p M : ℕ} {q : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hM : 1 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1) : syrMinDensity p q M ≤ 1 := by
  by_contra hgt; push Not at hgt
  have hne := coprimeModP_nonempty hp hM
  have hsum_gt : ((coprimeModP p M).card : ℝ) < ∑ x ∈ coprimeModP p M, syrDensity p q M x := by
    calc ((coprimeModP p M).card : ℝ) = ∑ _x ∈ coprimeModP p M, (1 : ℝ) := by simp
      _ < ∑ x ∈ coprimeModP p M, syrDensity p q M x :=
          Finset.sum_lt_sum_of_nonempty hne fun x hx =>
            lt_of_lt_of_le hgt (by rw [syrMinDensity_eq_inf' hp hM]; exact Finset.inf'_le _ hx)
  have hmean := syrDensity_mean_eq_one hp hp_odd hM hq0 hq1
  rw [div_eq_one_iff_eq (Nat.cast_pos.mpr hne.card_pos).ne'] at hmean; linarith

/-- Index set of positive-parent lift pairs `(u₀, y)`. -/
def syrPairSet (p : ℕ) (q : ℝ) (L d : ℕ) : Finset (ℕ × ℕ) :=
  (syrPosSupport p q L).product (Finset.range (p ^ d))

lemma syrPairSet_nonempty {p L d : ℕ} {q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (syrPairSet p q L d).Nonempty :=
  (syrPosSupport_nonempty hp hp_odd hL hq0 hq1).product
    (Finset.nonempty_range_iff.mpr (pow_ne_zero d hp.ne_zero))

/-- Capped step ratio `Γ_{L,d}(τ₀)` and uncapped step ratio `Γ_{L,d}(∞)`. -/
def syrCappedRatio (p : ℕ) (q : ℝ) (L d : ℕ) (τ₀ : ℝ) : ℝ :=
  if h : (syrPairSet p q L d).Nonempty then
    (syrPairSet p q L d).inf' h fun pr =>
      syrDensity p q (L + d) (pr.1 + p ^ L * pr.2) / min (syrDensity p q L pr.1) τ₀
  else 0

def syrUncappedRatio (p : ℕ) (q : ℝ) (L d : ℕ) : ℝ :=
  if h : (syrPairSet p q L d).Nonempty then
    (syrPairSet p q L d).inf' h fun pr =>
      syrDensity p q (L + d) (pr.1 + p ^ L * pr.2) / syrDensity p q L pr.1
  else 0

lemma syrCappedRatio_nonneg {p L d : ℕ} {q τ₀ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hq0 : 0 ≤ q) (hq1 : q < 1) (hτ₀ : 0 < τ₀) :
    0 ≤ syrCappedRatio p q L d τ₀ := by
  unfold syrCappedRatio; rw [dite_eq_left (syrPairSet_nonempty hp hp_odd hL hq0 hq1)]
  exact Finset.le_inf' _ _ fun pr hpr => div_nonneg (syrDensity_nonneg hq0 hq1)
    (lt_min (syrDensity_pos_of_mem_support hp (Finset.mem_product.mp hpr).1) hτ₀).le

lemma syrUncappedRatio_le_cappedRatio {p L d : ℕ} {q τ₀ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hq0 : 0 ≤ q) (hq1 : q < 1) (hτ₀ : 0 < τ₀) :
    syrUncappedRatio p q L d ≤ syrCappedRatio p q L d τ₀ := by
  have hne := syrPairSet_nonempty hp hp_odd hL hq0 hq1 (d := d)
  unfold syrUncappedRatio syrCappedRatio; rw [dite_eq_left hne, dite_eq_left hne]
  exact Finset.le_inf' _ _ fun pr hpr =>
    (Finset.inf'_le _ hpr).trans (div_le_div_of_nonneg_left (syrDensity_nonneg hq0 hq1)
      (lt_min (syrDensity_pos_of_mem_support hp (Finset.mem_product.mp hpr).1) hτ₀) (min_le_left _ _))

/-- **Theorem 1 (`capped_ratio_antitone_and_step_bound`, `SB #687`):** -/
theorem capped_ratio_antitone_and_step_bound {p L d : ℕ} {q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hd : 1 ≤ d) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∀ {τ₁ τ₂ : ℝ}, 0 < τ₁ → τ₁ ≤ τ₂ → syrCappedRatio p q L d τ₂ ≤ syrCappedRatio p q L d τ₁) ∧
    (∀ {τ₀ : ℝ}, 0 < τ₀ →
      syrCappedRatio p q L d τ₀ * min (syrMinDensity p q L) τ₀ ≤ syrMinDensity p q (L + d)) := by
  have hne := syrPairSet_nonempty hp hp_odd hL hq0 hq1 (d := d)
  constructor
  · intro τ₁ τ₂ hτ₁ hle; unfold syrCappedRatio; rw [dite_eq_left hne, dite_eq_left hne]
    exact Finset.le_inf' _ _ fun pr hpr =>
      (Finset.inf'_le _ hpr).trans (div_le_div_of_nonneg_left (syrDensity_nonneg hq0 hq1)
        (lt_min (syrDensity_pos_of_mem_support hp (Finset.mem_product.mp hpr).1) hτ₁)
        (min_le_min_left _ hle))
  · intro τ₀ hτ₀
    have hΓ_nn := syrCappedRatio_nonneg hp hp_odd hL hq0 hq1 hτ₀ (d := d)
    rw [syrMinDensity_eq_inf' hp (by omega : 1 ≤ L + d)]
    refine Finset.le_inf' _ _ fun x hx => ?_
    set u₀ := x % p ^ L; set y := x / p ^ L
    have hsplit : u₀ + p ^ L * y = x := Nat.mod_add_div x (p ^ L)
    have hu₀_mem : u₀ ∈ coprimeModP p L := coprimeModP_mem_iff.mpr
      ⟨Nat.mod_lt x (pow_pos hp.pos L), fun hm0 => (coprimeModP_mem_iff.mp hx).2
        (by rw [← Nat.mod_mod_of_dvd x (dvd_pow_self p (by omega : L ≠ 0))]; exact hm0)⟩
    have hy_lt : y < p ^ d := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos L)).mpr
      (by rw [← pow_add, Nat.add_comm d L]; exact (coprimeModP_mem_iff.mp hx).1)
    by_cases hpos : 0 < syrProb p q L u₀
    · have hpr_mem : (u₀, y) ∈ syrPairSet p q L d :=
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu₀_mem, hpos⟩, Finset.mem_range.mpr hy_lt⟩
      have hden_pos : 0 < min (syrDensity p q L u₀) τ₀ :=
        lt_min (syrDensity_pos_of_mem_support hp (Finset.mem_filter.mpr ⟨hu₀_mem, hpos⟩)) hτ₀
      have hle_rat : syrCappedRatio p q L d τ₀ ≤
          syrDensity p q (L + d) x / min (syrDensity p q L u₀) τ₀ := by
        unfold syrCappedRatio; rw [dite_eq_left hne]
        simpa only [hsplit] using Finset.inf'_le (fun pr : ℕ × ℕ =>
          syrDensity p q (L + d) (pr.1 + p ^ L * pr.2) / min (syrDensity p q L pr.1) τ₀) hpr_mem
      have hmin_le : min (syrMinDensity p q L) τ₀ ≤ min (syrDensity p q L u₀) τ₀ :=
        min_le_min_right τ₀ (by rw [syrMinDensity_eq_inf' hp hL]; exact Finset.inf'_le _ hu₀_mem)
      exact (mul_le_mul_of_nonneg_left hmin_le hΓ_nn).trans ((le_div_iff₀ hden_pos).mp hle_rat)
    · have h0 : syrProb p q L u₀ = 0 := le_antisymm (le_of_not_gt hpos)
        (tsum_nonneg fun v => by split_ifs; exact wordProb_nonneg hq0 hq1.le v; exact le_rfl)
      have hmin0 : syrMinDensity p q L = 0 := le_antisymm
        (by rw [syrMinDensity_eq_inf' hp hL]
            exact (Finset.inf'_le _ hu₀_mem).trans_eq (by simp [syrDensity, h0]))
        (syrMinDensity_nonneg hp hL hq0 hq1)
      rw [hmin0, min_eq_left hτ₀.le, mul_zero]; exact syrDensity_nonneg hq0 hq1

/-! ## 2. Hot-Pole Uncapped Step Upper Bound (`SB #686` Integration) -/

private lemma rotZ_one_mem_coprimeModP {p y c r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hnd : ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ)))) : rotZ p 1 y c r ∈ coprimeModP p 1 := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hc : (rotZ p 1 y c r : ℤ) = ((2 : ℤ) ^ r * ((y : ℤ) - (c : ℤ))).emod (p : ℤ) := by
    unfold rotZ; rw [pow_one]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hp_pos.ne')
  refine coprimeModP_mem_iff.mpr ⟨by
    rw [pow_one]; exact_mod_cast (by rw [hc]; exact Int.emod_lt_of_pos _ hp_pos :
      (rotZ p 1 y c r : ℤ) < (p : ℤ)), fun hmod0 => ?_⟩
  rcases (show (p : ℤ) ∣ (rotZ p 1 y c r : ℤ) by exact_mod_cast Nat.dvd_of_mod_eq_zero hmod0) with ⟨s, hs⟩
  rcases Int.modEq_iff_dvd.mp (by rw [hc]; exact Int.mod_modEq _ _ :
    (rotZ p 1 y c r : ℤ) ≡ (2 : ℤ) ^ r * ((y : ℤ) - (c : ℤ)) [ZMOD (p : ℤ)]) with ⟨t, ht⟩
  have hcop : IsCoprime (p : ℤ) ((2 : ℤ) ^ r) := by
    simpa only [pow_one, Nat.cast_pow] using coprime_p_pow_two_pow (p := p) (a := 1) (b := r) hp_odd
  exact hnd (hcop.dvd_of_dvd_mul_left ⟨s + t, by linarith⟩)

private lemma syrUncappedRatio_le_at {p L d u y : ℕ} {q : ℝ}
    (hu : u ∈ syrPosSupport p q L) (hy : y < p ^ d) :
    syrUncappedRatio p q L d ≤ syrDensity p q (L + d) (u + p ^ L * y) / syrDensity p q L u := by
  have hpr : (u, y) ∈ syrPairSet p q L d := Finset.mem_product.mpr ⟨hu, Finset.mem_range.mpr hy⟩
  unfold syrUncappedRatio; rw [dite_eq_left ⟨(u, y), hpr⟩]
  exact Finset.inf'_le (fun pr : ℕ × ℕ =>
    syrDensity p q (L + d) (pr.1 + p ^ L * pr.2) / syrDensity p q L pr.1) hpr

/-- **Theorem 2 (`hot_pole_uncapped_step_upper_bound`, `SB #687`):** -/
theorem hot_pole_uncapped_step_upper_bound {p L : ℕ} {q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    let uStar := poleRes p L
    let yStar := poleCarry p L 1 % p
    syrUncappedRatio p q L 1 ≤
      syrDensity p q (L + 1) (uStar + p ^ L * yStar) / syrDensity p q L uStar ∧
    syrDensity p q (L + 1) (uStar + p ^ L * yStar) / syrDensity p q L uStar ≤
      ((p : ℝ) / ((p : ℝ) - 1)) * (1 - poleAtomWeight p q L) * syrMaxDensity p q 1 := by
  intro uStar yStar
  have hy_lt : poleCarry p L 1 < p := by
    unfold poleCarry; simpa only [pow_one] using carryQuot_lt hp (poleWord L) (L := L) (d := 1)
  have hy_eq : yStar = poleCarry p L 1 := Nat.mod_eq_of_lt hy_lt
  have hu_pos_mem := poleRes_mem_syrPosSupport hp hp_odd hL hq0 hq1
  have hu_mem : uStar ∈ coprimeModP p L := (Finset.mem_filter.mp hu_pos_mem).1
  have hprob_pos : 0 < syrProb p q L uStar := (Finset.mem_filter.mp hu_pos_mem).2
  have hdens_pos : 0 < syrDensity p q L uStar := syrDensity_pos_of_mem_support hp hu_pos_mem
  have hy_lt_pow : yStar < p ^ 1 := by rw [pow_one, hy_eq]; exact hy_lt
  refine ⟨syrUncappedRatio_le_at hu_pos_mem hy_lt_pow, ?_⟩
  set μ : ℕ → ℕ → ℝ := fun c r => syrJointProbAt p q L 1 uStar c r / syrProb p q L uStar
  have hdis := affine_carry_rotation_disintegration hp hp_odd hL le_rfl hq0 hq1
    hu_mem hy_lt_pow hprob_pos
  have hμ_nn : ∀ c r, 0 ≤ μ c r := fun _ _ =>
    div_nonneg (tsum_nonneg fun v => by split_ifs; exact wordProb_nonneg hq0 hq1.le v; exact le_rfl)
      hprob_pos.le
  have hM1_nn : 0 ≤ syrMaxDensity p q 1 := by
    rw [syrMaxDensity_eq_sup' hp le_rfl]
    exact (syrDensity_nonneg hq0 hq1).trans
      (Finset.le_sup' (syrDensity p q 1) (coprimeModP_nonempty hp le_rfl).choose_spec)
  have hsum_le : ∑ c ∈ Finset.range (p ^ 1), ∑ r ∈ Finset.range (totientPPow p 1),
      μ c r * (if ¬ ((p : ℤ) ∣ ((yStar : ℤ) - (c : ℤ)))
               then syrDensity p q 1 (rotZ p 1 yStar c r) else 0) ≤
      unitProb μ p 1 yStar * syrMaxDensity p q 1 := by
    unfold unitProb; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun r _ => ?_
    by_cases hnd : ¬ ((p : ℤ) ∣ ((yStar : ℤ) - (c : ℤ)))
    · rw [ite_eq_left hnd, ite_eq_left hnd]
      exact mul_le_mul_of_nonneg_left
        (by rw [syrMaxDensity_eq_sup' hp le_rfl]
            exact Finset.le_sup' _ (rotZ_one_mem_coprimeModP hp hp_odd hnd)) (hμ_nn c r)
    · rw [ite_eq_right hnd, ite_eq_right hnd, mul_zero, zero_mul]
  have hup_le : unitProb μ p 1 yStar ≤ 1 - poleAtomWeight p q L := by
    rw [hy_eq]
    exact (kakutani_pole_cond_law_nogo hp hp_odd hL hq0 hq1
      (poleAtomWeight_mem_Ioc hp hp_odd hL hq0 hq1 (d := 1)).1 le_rfl (d := 1)).1
  have hfac_nn : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) :=
    div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)).le
  rw [div_le_iff₀ hdens_pos, hdis]
  calc syrDensity p q L uStar * ((p : ℝ) / ((p : ℝ) - 1)) * _
      ≤ syrDensity p q L uStar * ((p : ℝ) / ((p : ℝ) - 1)) *
          (unitProb μ p 1 yStar * syrMaxDensity p q 1) :=
        mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hdens_pos.le hfac_nn)
    _ ≤ syrDensity p q L uStar * ((p : ℝ) / ((p : ℝ) - 1)) *
          ((1 - poleAtomWeight p q L) * syrMaxDensity p q 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hup_le hM1_nn)
          (mul_nonneg hdens_pos.le hfac_nn)
    _ = ((p : ℝ) / ((p : ℝ) - 1)) * (1 - poleAtomWeight p q L) *
          syrMaxDensity p q 1 * syrDensity p q L uStar := by ring

/-- Certified `p = 3, q = 1/2, L = 2` hot-pole uncapped ratio upper bound (`≤ 3 / 2`). -/
theorem hot_pole_p3_L2_witness :
    syrMaxDensity 3 (1 / 2) 1 = 4 / 3 ∧ syrUncappedRatio 3 (1 / 2) 2 1 ≤ 3 / 2 := by
  have hp : Nat.Prime 3 := by decide
  have hdiv2 : ∀ k : ℕ, div2PowP 3 1 (k + 1) 1 = if k % 2 = 0 then 2 else 1 := fun k => by
    have h1 : (1 : ℕ) ∈ coprimeModP 3 1 := by rw [coprimeModP_mem_iff]; decide
    have hmod := div2PowP_modEq_mul_two_pow hp (by decide) (j := k + 1) h1
    have hlt : div2PowP 3 1 (k + 1) 1 < 3 := by
      simpa only [pow_one] using (coprimeModP_mem_iff.mp (div2PowP_mem hp (by decide) le_rfl (j := k + 1) h1)).1
    have hne0 : div2PowP 3 1 (k + 1) 1 ≠ 0 := by
      simpa only [Nat.mod_eq_of_lt hlt] using
        (coprimeModP_mem_iff.mp (div2PowP_mem hp (by decide) le_rfl (j := k + 1) h1)).2
    have hsq : ∀ m : ℕ, (2 : ℤ) ^ (2 * m) ≡ 1 [ZMOD (3 : ℤ)] := fun m => by
      rw [pow_mul]; simpa only [one_pow] using
        (Int.modEq_iff_dvd.mpr ⟨-1, by norm_num⟩ : (2 : ℤ) ^ 2 ≡ 1 [ZMOD (3 : ℤ)]).pow m
    by_cases he : k % 2 = 0
    · have h2p : (2 : ℤ) ^ (k + 1) ≡ 2 [ZMOD (3 : ℤ)] := by
        rw [show k + 1 = 2 * (k / 2) + 1 by omega, pow_succ]
        simpa only [one_mul] using (hsq (k / 2)).mul_right 2
      rcases Int.modEq_iff_dvd.mp ((h2p.mul_right _).symm.trans (by simpa using hmod)) with ⟨t, ht⟩
      rw [ite_eq_left he]; omega
    · have h2p : (2 : ℤ) ^ (k + 1) ≡ 1 [ZMOD (3 : ℤ)] := by
        rw [show k + 1 = 2 * (k / 2 + 1) by omega]; exact hsq (k / 2 + 1)
      rcases Int.modEq_iff_dvd.mp ((h2p.mul_right _).symm.trans (by simpa using hmod)) with ⟨t, ht⟩
      rw [ite_eq_right he]; omega
  have hp2 : syrProb 3 (1 / 2) 1 2 = 2 / 3 := by
    let e : (Fin 1 → ℕ) ≃ ℕ := {
      toFun := fun v => v 0
      invFun := fun n _ => n
      left_inv := fun v => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl }
    unfold syrProb; rw [← e.symm.tsum_eq]
    have hrew : (fun k : ℕ => if syrPrefixVal 3 1 1 (e.symm k) = 2 then wordProb (1 / 2) (e.symm k) else 0) =
        fun k : ℕ => if k % 2 = 0 then (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k else 0 := funext fun k => by
      have hval : syrPrefixVal 3 1 1 (e.symm k) = if k % 2 = 0 then 2 else 1 := by
        unfold syrPrefixVal prefSum
        simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, le_refl, ite_true,
          e, Equiv.coe_fn_symm_mk]
        rw [hdiv2 k]; split_ifs <;> decide
      have hw : wordProb (1 / 2) (e.symm k) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        simp [wordProb, geomStepWeight, e]; ring
      rw [hval, hw]; by_cases h : k % 2 = 0 <;> simp [h]
    rw [hrew]
    have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun _ _ h => by dsimp at h; omega
    rw [← hinj.tsum_eq fun k hk => by
      simp only [Function.mem_support, ne_eq] at hk
      by_cases he : k % 2 = 0
      · exact ⟨k / 2, by dsimp; omega⟩
      · exact absurd (ite_eq_right he) hk]
    have hgeom : (fun m : ℕ => if (2 * m) % 2 = 0 then (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * m) else 0) =
        fun m : ℕ => (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m := funext fun m => by
      rw [ite_eq_left (Nat.mul_mod_right 2 m), pow_mul]; norm_num
    rw [hgeom, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hp1 : syrProb 3 (1 / 2) 1 1 = 1 / 3 := by
    have hm := syrDensity_mean_eq_one hp (by decide) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    unfold syrDensity at hm; rw [← Finset.mul_sum, ← totientPPow_eq_card_coprimeModP hp le_rfl] at hm
    have hne : (totientPPow 3 1 : ℝ) ≠ 0 := by exact_mod_cast (totientPPow_pos (p := 3) (M := 1) hp).ne'
    field_simp [hne] at hm
    rw [show coprimeModP 3 1 = ({1, 2} : Finset ℕ) by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hp2] at hm; linarith
  have hM1 : syrMaxDensity 3 (1 / 2) 1 = 4 / 3 := by
    have hd1 : syrDensity 3 (1 / 2) 1 1 = 2 / 3 := by unfold syrDensity totientPPow; rw [hp1]; norm_num
    have hd2 : syrDensity 3 (1 / 2) 1 2 = 4 / 3 := by unfold syrDensity totientPPow; rw [hp2]; norm_num
    rw [syrMaxDensity_eq_sup' hp le_rfl]; apply le_antisymm
    · refine Finset.sup'_le _ _ fun x hx => ?_
      have hx12 : x = 1 ∨ x = 2 := by
        rcases coprimeModP_mem_iff.mp hx with ⟨hl, hn⟩; rw [pow_one] at hl; omega
      rcases hx12 with rfl | rfl <;> linarith
    · rw [← hd2]; exact Finset.le_sup' (syrDensity 3 (1 / 2) 1) (by rw [coprimeModP_mem_iff]; decide)
  refine ⟨hM1, ?_⟩
  have hup := hot_pole_uncapped_step_upper_bound (p := 3) (L := 2) (q := 1 / 2)
    hp (by decide) (by decide) (by norm_num) (by norm_num)
  have hw_ge : (1 / 4 : ℝ) ≤ poleAtomWeight 3 (1 / 2) 2 := by
    unfold poleAtomWeight
    have hpos : 0 < syrProb 3 (1 / 2) 2 (poleRes 3 2) :=
      lt_of_lt_of_le (by norm_num) (syrProb_pole_ge (by norm_num) (by norm_num))
    rw [le_div_iff₀ hpos]
    nlinarith [syrProb_le_one (p := 3) (M := 2) (x := poleRes 3 2) (q := 1 / 2) (by norm_num) (by norm_num)]
  have hcomb := hup.1.trans hup.2; rw [hM1] at hcomb; norm_num at hcomb; linarith

/-! ## 3. `O(log M)` Telescoping & Reduction into `SB #676` and `SB #685` -/

/-- Geometric-step jump chain `L_{k+1} = L_k + ⌊θ * L_k⌋₊`. -/
def jumpLevel (θ : ℝ) (L₀ : ℕ) : ℕ → ℕ
  | 0 => L₀
  | k + 1 => jumpLevel θ L₀ k + ⌊θ * (jumpLevel θ L₀ k : ℝ)⌋₊

lemma jumpLevel_growth {θ : ℝ} {L₀ : ℕ} (hθ : 0 < θ) (hL₀ : 2 ≤ θ * (L₀ : ℝ)) :
    ∀ k : ℕ, L₀ ≤ jumpLevel θ L₀ k ∧
      (1 + θ / 2) ^ k * (L₀ : ℝ) ≤ (jumpLevel θ L₀ k : ℝ) ∧
      (k : ℝ) ≤ Real.log ((jumpLevel θ L₀ k : ℝ) / (L₀ : ℝ)) / Real.log (1 + θ / 2) := by
  have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := by nlinarith
  have hlog_pos : 0 < Real.log (1 + θ / 2) := Real.log_pos (by linarith)
  intro k
  have hcore : L₀ ≤ jumpLevel θ L₀ k ∧ (1 + θ / 2) ^ k * (L₀ : ℝ) ≤ (jumpLevel θ L₀ k : ℝ) := by
    induction k with
    | zero => exact ⟨le_rfl, by simp [jumpLevel]⟩
    | succ k ih =>
        have harg : 2 ≤ θ * (jumpLevel θ L₀ k : ℝ) :=
          hL₀.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ih.1) hθ.le)
        have hfl := Nat.lt_floor_add_one (θ * (jumpLevel θ L₀ k : ℝ))
        refine ⟨ih.1.trans (Nat.le_add_right _ _), ?_⟩
        change (1 + θ / 2) ^ (k + 1) * (L₀ : ℝ) ≤
          ((jumpLevel θ L₀ k + ⌊θ * (jumpLevel θ L₀ k : ℝ)⌋₊ : ℕ) : ℝ)
        rw [Nat.cast_add, pow_succ']
        have := mul_le_mul_of_nonneg_left ih.2 (by linarith : 0 ≤ 1 + θ / 2); linarith
  refine ⟨hcore.1, hcore.2, (le_div_iff₀ hlog_pos).mpr ?_⟩
  have hlog := Real.log_le_log (pow_pos (by linarith : (0 : ℝ) < 1 + θ / 2) k)
    ((le_div_iff₀ hL₀_pos).mpr hcore.2)
  rwa [Real.log_pow] at hlog

lemma jumpLevel_sum_le {θ : ℝ} {L₀ : ℕ} (hθ : 0 < θ) (hL₀ : 2 ≤ θ * (L₀ : ℝ)) :
    ∀ K : ℕ, ∑ k ∈ Finset.range K, (jumpLevel θ L₀ k : ℝ) ≤ (2 / θ) * (jumpLevel θ L₀ K : ℝ) := by
  intro K
  have hsum : (θ / 2) * ∑ k ∈ Finset.range K, (jumpLevel θ L₀ k : ℝ) ≤ (jumpLevel θ L₀ K : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range K, (θ / 2) * (jumpLevel θ L₀ k : ℝ)
        ≤ ∑ k ∈ Finset.range K, ((jumpLevel θ L₀ (k + 1) : ℝ) - (jumpLevel θ L₀ k : ℝ)) :=
          Finset.sum_le_sum fun k _ => by
            have harg : 2 ≤ θ * (jumpLevel θ L₀ k : ℝ) :=
              hL₀.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (jumpLevel_growth hθ hL₀ k).1) hθ.le)
            have hfl := Nat.lt_floor_add_one (θ * (jumpLevel θ L₀ k : ℝ))
            change (θ / 2) * (jumpLevel θ L₀ k : ℝ) ≤
              ((jumpLevel θ L₀ k + ⌊θ * (jumpLevel θ L₀ k : ℝ)⌋₊ : ℕ) : ℝ) - (jumpLevel θ L₀ k : ℝ)
            rw [Nat.cast_add]; linarith
      _ = (jumpLevel θ L₀ K : ℝ) - (L₀ : ℝ) := by
          simpa [jumpLevel] using Finset.sum_range_sub (fun k => (jumpLevel θ L₀ k : ℝ)) K
      _ ≤ (jumpLevel θ L₀ K : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) L₀]
  have hm := mul_le_mul_of_nonneg_left hsum (div_pos (by norm_num : (0 : ℝ) < 2) hθ).le
  rw [← mul_assoc, show (2 / θ) * (θ / 2) = 1 by field_simp [hθ.ne'], one_mul] at hm; exact hm

private lemma rpow_neg_gt_one_sub {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ 1 - δ < (p : ℝ) ^ (-ε) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  by_cases h1 : 1 - δ ≤ 0
  · exact ⟨1, one_pos, lt_of_le_of_lt h1 (Real.rpow_pos_of_pos hp_pos _)⟩
  · push Not at h1
    have hln : Real.log (1 - δ) < 0 := Real.log_neg h1 (by linarith)
    refine ⟨-Real.log (1 - δ) / (2 * Real.log (p : ℝ)), div_pos (by linarith) (by positivity), ?_⟩
    rw [Real.rpow_def_of_pos hp_pos,
      show Real.log (p : ℝ) * -(-Real.log (1 - δ) / (2 * Real.log (p : ℝ))) =
        Real.log (1 - δ) / 2 by field_simp [hlogp_pos.ne']]
    calc 1 - δ = Real.exp (Real.log (1 - δ)) := (Real.exp_log h1).symm
      _ < Real.exp (Real.log (1 - δ) / 2) := Real.exp_lt_exp.mpr (by linarith [hln])

/-- Abstract `O(log M)` telescoping bound producing cofinally large `M` with `p^{-ε} ≤ (m M)^{1/M}`. -/
theorem capped_ratio_subexp_cofinal {p : ℕ} {m g : ℕ → ℝ} {τ₀ θ : ℝ}
    (hp : 2 ≤ p) (hτ₀ : 0 < τ₀) (hθ : 0 < θ)
    (hm_pos : ∀ M : ℕ, 1 ≤ M → 0 < m M) (hm_le1 : ∀ M : ℕ, 1 ≤ M → m M ≤ 1)
    (hg_step : ∀ L : ℕ, 1 ≤ L → 1 ≤ ⌊θ * (L : ℝ)⌋₊ → g L * min (m L) τ₀ ≤ m (L + ⌊θ * (L : ℝ)⌋₊))
    (hg_subexp : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, (p : ℝ) ^ (-ε * (L : ℝ)) ≤ g L) :
    ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ M : ℕ, max N₀ 1 ≤ M ∧ (p : ℝ) ^ (-ε) ≤ (m M) ^ ((1 : ℝ) / (M : ℝ)) := by
  intro ε hε N₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  set ε' : ℝ := ε * θ / 4
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg_subexp ε' (by positivity))
  set L₀ : ℕ := max (max N N₀) (max 1 ⌈2 / θ⌉₊)
  have hL₀_geN₀ : N₀ ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL₀_ge1 : 1 ≤ L₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL₀_geN : N ≤ L₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL₀_θ : 2 ≤ θ * (L₀ : ℝ) := by
    have h := mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _) : (⌈2 / θ⌉₊ : ℝ) ≤ L₀)) hθ.le
    field_simp [hθ.ne'] at h; linarith
  set c₀ : ℝ := min τ₀ 1
  have hc₀_pos : 0 < c₀ := lt_min hτ₀ one_pos
  have hc₀_le1 : c₀ ≤ 1 := min_le_right _ _
  have htel : ∀ K : ℕ,
      m L₀ * (c₀ ^ K * ∏ k ∈ Finset.range K, (p : ℝ) ^ (-ε' * (jumpLevel θ L₀ k : ℝ))) ≤
        m (jumpLevel θ L₀ K) := fun K => by
    induction K with
    | zero => simp [jumpLevel]
    | succ K ih =>
        have hLK := (jumpLevel_growth hθ hL₀_θ K).1
        have hLK_ge1 : 1 ≤ jumpLevel θ L₀ K := hL₀_ge1.trans hLK
        have hfl_ge1 : 1 ≤ ⌊θ * (jumpLevel θ L₀ K : ℝ)⌋₊ := Nat.le_floor (by
          rw [Nat.cast_one]
          have hcast : (L₀ : ℝ) ≤ (jumpLevel θ L₀ K : ℝ) := by exact_mod_cast hLK
          linarith [hL₀_θ.trans (mul_le_mul_of_nonneg_left hcast hθ.le)])
        have hmin_ge : c₀ * m (jumpLevel θ L₀ K) ≤ min (m (jumpLevel θ L₀ K)) τ₀ :=
          le_min (mul_le_of_le_one_left (hm_pos _ hLK_ge1).le hc₀_le1)
            ((mul_le_of_le_one_right hc₀_pos.le (hm_le1 _ hLK_ge1)).trans (min_le_left _ _))
        have hg_ge := hN (jumpLevel θ L₀ K) (hL₀_geN.trans hLK)
        have hpp : 0 < (p : ℝ) ^ (-ε' * (jumpLevel θ L₀ K : ℝ)) := Real.rpow_pos_of_pos hp_pos _
        calc m L₀ * (c₀ ^ (K + 1) * ∏ k ∈ Finset.range (K + 1), (p : ℝ) ^ (-ε' * (jumpLevel θ L₀ k : ℝ)))
            = (p : ℝ) ^ (-ε' * (jumpLevel θ L₀ K : ℝ)) *
                (c₀ * (m L₀ * (c₀ ^ K * ∏ k ∈ Finset.range K, (p : ℝ) ^ (-ε' * (jumpLevel θ L₀ k : ℝ))))) := by
              rw [Finset.prod_range_succ, pow_succ]; ring
          _ ≤ (p : ℝ) ^ (-ε' * (jumpLevel θ L₀ K : ℝ)) * (c₀ * m (jumpLevel θ L₀ K)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih hc₀_pos.le) hpp.le
          _ ≤ g (jumpLevel θ L₀ K) * min (m (jumpLevel θ L₀ K)) τ₀ :=
              mul_le_mul hg_ge hmin_ge (mul_nonneg hc₀_pos.le (hm_pos _ hLK_ge1).le) (hpp.le.trans hg_ge)
          _ ≤ m (jumpLevel θ L₀ (K + 1)) := hg_step _ hLK_ge1 hfl_ge1
  have hprod_eq : ∀ n : ℕ, ∏ k ∈ Finset.range n, (p : ℝ) ^ (-ε' * (jumpLevel θ L₀ k : ℝ)) =
      (p : ℝ) ^ (-ε' * ∑ k ∈ Finset.range n, (jumpLevel θ L₀ k : ℝ)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, mul_add, Real.rpow_add hp_pos]
  have hlogLK : Tendsto (fun K : ℕ => (jumpLevel θ L₀ K : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun K => (jumpLevel_growth hθ hL₀_θ K).2.1)
      ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : (1 : ℝ) < 1 + θ / 2)).atTop_mul_const
        (by exact_mod_cast hL₀_ge1 : (0 : ℝ) < (L₀ : ℝ)))
  have ht1 : Tendsto (fun K : ℕ => Real.log (m L₀) / (jumpLevel θ L₀ K : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogLK
  have ht2 : Tendsto (fun K : ℕ => (Real.log c₀ / Real.log (1 + θ / 2)) *
      (Real.log ((jumpLevel θ L₀ K : ℝ) / (L₀ : ℝ)) / (jumpLevel θ L₀ K : ℝ))) atTop (nhds 0) := by
    have hlogM : Tendsto (fun K : ℕ => Real.log (jumpLevel θ L₀ K : ℝ) / (jumpLevel θ L₀ K : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlogLK).congr fun K => by simp
    have hsub : Tendsto (fun K : ℕ => Real.log ((jumpLevel θ L₀ K : ℝ) / (L₀ : ℝ)) / (jumpLevel θ L₀ K : ℝ))
        atTop (nhds 0) := by
      simpa using (hlogM.sub (tendsto_const_nhds.div_atTop hlogLK)).congr fun K => by
        rw [Real.log_div (Nat.cast_pos.mpr (hL₀_ge1.trans (jumpLevel_growth hθ hL₀_θ K).1)).ne'
          (by exact_mod_cast hL₀_ge1 : (0 : ℝ) < (L₀ : ℝ)).ne']; ring
    simpa using hsub.const_mul (Real.log c₀ / Real.log (1 + θ / 2))
  have ht12 := ht1.add ht2; rw [add_zero] at ht12
  obtain ⟨K, hK⟩ := (ht12.eventually
    (le_mem_nhds (by nlinarith : -(ε / 2) * Real.log (p : ℝ) < 0))).exists
  set M := jumpLevel θ L₀ K
  have hM_geL₀ : L₀ ≤ M := (jumpLevel_growth hθ hL₀_θ K).1
  have hM_ge1 : 1 ≤ M := hL₀_ge1.trans hM_geL₀
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hlog_m : -ε * Real.log (p : ℝ) * (M : ℝ) ≤ Real.log (m M) := by
    have hlow := htel K; rw [hprod_eq K] at hlow
    have hlog_low := Real.log_le_log
      (mul_pos (hm_pos L₀ hL₀_ge1) (mul_pos (pow_pos hc₀_pos K) (Real.rpow_pos_of_pos hp_pos _))) hlow
    rw [Real.log_mul (hm_pos L₀ hL₀_ge1).ne' (mul_pos (pow_pos hc₀_pos K) (Real.rpow_pos_of_pos hp_pos _)).ne',
        Real.log_mul (pow_pos hc₀_pos K).ne' (Real.rpow_pos_of_pos hp_pos _).ne',
        Real.log_pow, Real.log_rpow hp_pos] at hlog_low
    have hK_term : (Real.log c₀ / Real.log (1 + θ / 2)) * Real.log ((M : ℝ) / (L₀ : ℝ)) ≤
        (K : ℝ) * Real.log c₀ := by
      have := mul_le_mul_of_nonpos_right (jumpLevel_growth hθ hL₀_θ K).2.2
        (Real.log_nonpos hc₀_pos.le hc₀_le1)
      have hrew : (Real.log ((M : ℝ) / (L₀ : ℝ)) / Real.log (1 + θ / 2)) * Real.log c₀ =
          (Real.log c₀ / Real.log (1 + θ / 2)) * Real.log ((M : ℝ) / (L₀ : ℝ)) := by ring
      linarith
    have hε'_bd : -(ε / 2) * Real.log (p : ℝ) * (M : ℝ) ≤
        -ε' * (∑ k ∈ Finset.range K, (jumpLevel θ L₀ k : ℝ)) * Real.log (p : ℝ) := by
      have h1 : ε' * (2 / θ) = ε / 2 := by dsimp [ε']; field_simp [hθ.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left (jumpLevel_sum_le hθ hL₀_θ K)
        (by positivity : 0 ≤ ε' * Real.log (p : ℝ))
      have h2' : ε' * Real.log (p : ℝ) * (2 / θ * (M : ℝ)) = (ε / 2) * Real.log (p : ℝ) * (M : ℝ) := by
        rw [← h1]; ring
      linarith [h2, h2']
    have hK_mul := mul_le_mul_of_nonneg_right hK hM_pos.le
    rw [add_mul, div_mul_cancel₀ _ hM_pos.ne',
        mul_assoc (Real.log c₀ / Real.log (1 + θ / 2)), div_mul_cancel₀ _ hM_pos.ne'] at hK_mul
    linarith [hlog_low, hK_term, hε'_bd, hK_mul]
  refine ⟨M, max_le (hL₀_geN₀.trans hM_geL₀) hM_ge1,
    (Real.log_le_log_iff (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos (hm_pos M hM_ge1) _)).mp ?_⟩
  rw [Real.log_rpow hp_pos, Real.log_rpow (hm_pos M hM_ge1)]
  have := mul_le_mul_of_nonneg_left hlog_m (div_nonneg zero_le_one hM_pos.le)
  field_simp [hM_pos.ne'] at this ⊢; linarith

/-- **Theorem 3a (`capped_ratio_subexp_implies_syr_iSup_one`, `SB #687`):** -/
theorem capped_ratio_subexp_implies_syr_iSup_one {p : ℕ} {q τ₀ θ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hq0 : 0 ≤ q) (hq1 : q < 1) (hτ₀ : 0 < τ₀) (hθ : 0 < θ)
    (hpos : ∀ M : ℕ, 1 ≤ M → 0 < syrMinDensity p q M)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
      (p : ℝ) ^ (-ε * (L : ℝ)) ≤ syrCappedRatio p q L ⌊θ * (L : ℝ)⌋₊ τ₀) :
    (⨆ M : {M : ℕ // 1 ≤ M}, (syrMinDensity p q M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) = 1 := by
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (syrMinDensity p q M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) :=
    ⟨1, by
      rintro _ ⟨M, rfl⟩
      exact Real.rpow_le_one (hpos M.1 M.2).le (syrMinDensity_le_one hp hp_odd M.2 hq0 hq1) (by positivity)⟩
  refine le_antisymm
    (ciSup_le fun M => Real.rpow_le_one (hpos M.1 M.2).le
      (syrMinDensity_le_one hp hp_odd M.2 hq0 hq1) (by positivity))
    (le_of_forall_pos_lt_add fun δ hδ => ?_)
  obtain ⟨ε, hε, hlt_δ⟩ := rpow_neg_gt_one_sub hp.two_le hδ
  have hpow := (capped_ratio_subexp_cofinal hp.two_le hτ₀ hθ hpos
    (fun _ hM' => syrMinDensity_le_one hp hp_odd hM' hq0 hq1)
    (fun _ hL hd => (capped_ratio_antitone_and_step_bound hp hp_odd hL hd hq0 hq1).2 hτ₀)
    hsub ε hε 1)
  obtain ⟨M, hM, hpowM⟩ := hpow
  linarith [hlt_δ, hpowM, le_ciSup hbdd ⟨M, (le_max_right 1 1).trans hM⟩]

/-- Minimum of `statSyracuseDensity p 1 α M` over `coprimeModP p (1 + M)`. -/
def statMinDensity (p : ℕ) (α : ℝ) (M : ℕ) : ℝ :=
  if h : (coprimeModP p (1 + M)).Nonempty then
    (coprimeModP p (1 + M)).inf' h (statSyracuseDensity p 1 α M) else 0

lemma statMinDensity_le_one {p M : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) : statMinDensity p α M ≤ 1 := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => hp.not_dvd_one (Int.natCast_dvd.mp h)
  have hne := coprimeModP_nonempty hp (show 1 ≤ 1 + M by omega)
  unfold statMinDensity; rw [dite_eq_left hne]
  by_contra hgt; push Not at hgt
  have hsum_gt : ((coprimeModP p (1 + M)).card : ℝ) <
      ∑ r ∈ coprimeModP p (1 + M), statSyracuseDensity p 1 α M r := by
    calc ((coprimeModP p (1 + M)).card : ℝ) = ∑ _r ∈ coprimeModP p (1 + M), (1 : ℝ) := by simp
      _ < ∑ r ∈ coprimeModP p (1 + M), statSyracuseDensity p 1 α M r :=
          Finset.sum_lt_sum_of_nonempty hne fun r hr => lt_of_lt_of_le hgt (Finset.inf'_le _ hr)
  linarith [statSyracuseDensity_avg_eq_one hp hp_odd hc1 hα M]

/-- **Theorem 3b (`capped_ratio_subexp_implies_q1`, `SB #687`):**
Telescopes `Γ_{L, ⌊θ L⌋}(τ₀) ≥ p^{-o(L)}` to `feketeKrasikovFloor p α = 1` (`SB #676`) and
`dMaxDensity p hp α = 1` (`SB #685`). -/
theorem capped_ratio_subexp_implies_q1 {p : ℕ} {α τ₀ θ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hτ₀ : 0 < τ₀) (hθ : 0 < θ)
    (hpos : ∀ M : ℕ, 1 ≤ M → 0 < statMinDensity p α M)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
      (p : ℝ) ^ (-ε * (L : ℝ)) ≤
        statMinDensity p α (L + ⌊θ * (L : ℝ)⌋₊) / min (statMinDensity p α L) τ₀) :
    feketeKrasikovFloor p α = 1 ∧ dMaxDensity p hp α = 1 := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => hp.not_dvd_one (Int.natCast_dvd.mp h)
  have hcof := capped_ratio_subexp_cofinal (g := fun L =>
      statMinDensity p α (L + ⌊θ * (L : ℝ)⌋₊) / min (statMinDensity p α L) τ₀)
    hp.two_le hτ₀ hθ hpos (fun _ _ => statMinDensity_le_one hp hp_odd hα)
    (fun L hL _ => by rw [div_mul_cancel₀ _ (lt_min (hpos L hL) hτ₀).ne']) hsub
  have hchi_pos : (0 : ℝ) < ((coprimeModP p 1).card : ℝ) :=
    Nat.cast_pos.mpr (coprimeModP_nonempty hp le_rfl).card_pos
  have hstat_le : ∀ M : ℕ, 1 ≤ M →
      statMinDensity p α M / ((coprimeModP p 1).card : ℝ) ≤ minSyracuseDensity p 1 α M := by
    intro M _; rw [minSyracuseDensity_eq_inf' hp]
    refine Finset.le_inf' _ _ fun r hr => (div_le_iff₀' hchi_pos).mpr ?_
    calc statMinDensity p α M ≤ statSyracuseDensity p 1 α M r := by
          unfold statMinDensity; rw [dite_eq_left (coprimeModP_nonempty hp (by omega))]
          exact Finset.inf'_le _ hr
      _ ≤ ((coprimeModP p 1).card : ℝ) * normalizedSyracuseDensity p 1 α M r :=
          statSyracuseDensity_le_card_mul_norm hp hp_odd hc1 hα hr
  have hbdd_n : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) :=
    ⟨1, by
      rintro _ ⟨M, rfl⟩
      exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
        (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)⟩
  have hQ1 : feketeKrasikovFloor p α = 1 := le_antisymm
    (ciSup_le fun M => Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity))
    (le_of_forall_pos_lt_add fun δ hδ => by
      obtain ⟨ε, hε, hlt_δ⟩ := rpow_neg_gt_one_sub hp.two_le (by linarith : 0 < δ / 2)
      have hdiv_lim : Tendsto (fun M : ℕ =>
          (p : ℝ) ^ (-ε) / ((coprimeModP p 1).card : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
          atTop (nhds ((p : ℝ) ^ (-ε))) := by
        have h := (const_rpow_one_div_tendsto_one hchi_pos).inv₀ one_ne_zero
        rw [inv_one] at h
        simpa only [div_eq_mul_inv, mul_one] using h.const_mul ((p : ℝ) ^ (-ε))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiv_lim.eventually (lt_mem_nhds (by linarith : 1 - δ < (p : ℝ) ^ (-ε))))
      obtain ⟨M, hM, hpow⟩ := hcof ε hε N
      have hM1 : 1 ≤ M := (le_max_right N 1).trans hM
      have hnorm_ge : (p : ℝ) ^ (-ε) / ((coprimeModP p 1).card : ℝ) ^ ((1 : ℝ) / (M : ℝ)) ≤
          (minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ)) := by
        calc (p : ℝ) ^ (-ε) / ((coprimeModP p 1).card : ℝ) ^ ((1 : ℝ) / (M : ℝ))
            ≤ (statMinDensity p α M) ^ ((1 : ℝ) / (M : ℝ)) /
                ((coprimeModP p 1).card : ℝ) ^ ((1 : ℝ) / (M : ℝ)) :=
              div_le_div_of_nonneg_right hpow (Real.rpow_pos_of_pos hchi_pos _).le
          _ = (statMinDensity p α M / ((coprimeModP p 1).card : ℝ)) ^ ((1 : ℝ) / (M : ℝ)) :=
              (Real.div_rpow (hpos M hM1).le hchi_pos.le _).symm
          _ ≤ (minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ)) :=
              Real.rpow_le_rpow (div_pos (hpos M hM1) hchi_pos).le (hstat_le M hM1) (by positivity)
      have hle_fl : (minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ)) ≤ feketeKrasikovFloor p α :=
        le_ciSup hbdd_n ⟨M, hM1⟩
      linarith [hN M ((le_max_left N 1).trans hM), hnorm_ge, hle_fl])
  exact ⟨hQ1, (dMaxDensity_eq_and_one_iff hp hp_odd hα hord).2.2.mpr hQ1⟩

/-! ## 4. Principal Declaration (`SB #687`) -/

/-- **Principal Declaration (`SB #687`: `krasikov_capped_ratio_and_hot_pole_step_exclusion_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`) bundle integrating all 3 `DE-0516` theorems and the `p = 3, L = 2` witness. -/
theorem krasikov_capped_ratio_and_hot_pole_step_exclusion_core :
    (∀ {p L d : ℕ} {q : ℝ}, p.Prime → p % 2 = 1 → 1 ≤ L → 1 ≤ d → 0 ≤ q → q < 1 →
      (∀ {τ₁ τ₂ : ℝ}, 0 < τ₁ → τ₁ ≤ τ₂ → syrCappedRatio p q L d τ₂ ≤ syrCappedRatio p q L d τ₁) ∧
      (∀ {τ₀ : ℝ}, 0 < τ₀ →
        syrCappedRatio p q L d τ₀ * min (syrMinDensity p q L) τ₀ ≤ syrMinDensity p q (L + d))) ∧
    (∀ {p L : ℕ} {q : ℝ}, p.Prime → p % 2 = 1 → 1 ≤ L → 0 ≤ q → q < 1 →
      syrUncappedRatio p q L 1 ≤
        syrDensity p q (L + 1) (poleRes p L + p ^ L * (poleCarry p L 1 % p)) /
          syrDensity p q L (poleRes p L) ∧
      syrDensity p q (L + 1) (poleRes p L + p ^ L * (poleCarry p L 1 % p)) /
          syrDensity p q L (poleRes p L) ≤
        ((p : ℝ) / ((p : ℝ) - 1)) * (1 - poleAtomWeight p q L) * syrMaxDensity p q 1) ∧
    (syrMaxDensity 3 (1 / 2) 1 = 4 / 3 ∧ syrUncappedRatio 3 (1 / 2) 2 1 ≤ 3 / 2) ∧
    (∀ {p : ℕ} {α τ₀ θ : ℝ} (hp : p.Prime), p % 2 = 1 → 0 < α →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) → 0 < τ₀ → 0 < θ →
      (∀ M : ℕ, 1 ≤ M → 0 < statMinDensity p α M) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
        (p : ℝ) ^ (-ε * (L : ℝ)) ≤
          statMinDensity p α (L + ⌊θ * (L : ℝ)⌋₊) / min (statMinDensity p α L) τ₀) →
      feketeKrasikovFloor p α = 1 ∧ dMaxDensity p hp α = 1) :=
  ⟨fun hp ho hL hd hq0 hq1 => capped_ratio_antitone_and_step_bound hp ho hL hd hq0 hq1,
   fun hp ho hL hq0 hq1 => hot_pole_uncapped_step_upper_bound hp ho hL hq0 hq1,
   hot_pole_p3_L2_witness,
   fun hp ho hα hord hτ₀ hθ hpos hsub => capped_ratio_subexp_implies_q1 hp ho hα hord hτ₀ hθ hpos hsub⟩

end

end CollatzAnalytic.KrasikovCappedRatioAndHotPoleStepExclusionCore

-- APAF Bioinformatics | KrasikovCappedRatioAndHotPoleStepExclusionCore.lean | Approved | 2026-12-27
