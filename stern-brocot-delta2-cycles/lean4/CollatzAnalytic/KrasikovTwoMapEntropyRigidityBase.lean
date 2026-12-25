/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore

/-!
# Exact Two-Map KL / Jensen-Shannon Conservation Law & Haar Rigidity (`#650` Base 2)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) entropy-rigidity theorems on top of `#649`:

1. `haarProbSystem_isExactTwoMapEigenmeasure`: uniform Haar probability `1 / |R_k|` is an exact
   two-map eigenmeasure at `μ = kirchhoffLamP p α`.
2. `twoMapEigenmeasure_haarKL_recurrence_eq`: exact KL / Jensen-Shannon conservation identity
   connecting `haarKL p (k+1) (σ (k+1))`, `bernoulliKL m₁ (1/p)`, `haarKL p k (σ k)`,
   `weightedJS (R_k) w₀ w₁ P₀ P₁`, and `condHaarKL` on `R_{k+1} \ S₁`.
3. `weightedJS_nonneg` and `weightedJS_eq_zero_iff_eq`, yielding Hensel-transitivity rigidity
   `twoMapEigenmeasure_js_zero_iff_haar` and `twoMapEigenmeasure_strict_pos_kl_js_of_lt_lam`.
4. `finsetTV_mono_of_projective`: projective total-variation monotonicity.
-/

namespace CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore

/-! ## 1. Elementary Entropy, KL, & Weighted Jensen-Shannon Definitions -/

/-- Shannon entropy `-∑ u ∈ s, P u * log (P u)` (using `Real.negMulLog`, so `0 * log 0 = 0`). -/
def shannonEntropy (s : Finset ℕ) (P : ℕ → ℝ) : ℝ :=
  ∑ u ∈ s, Real.negMulLog (P u)

/-- KL divergence against uniform Haar measure on `(ℤ / p^k ℤ)^×`. -/
def haarKL (p k : ℕ) (σ : ℕ → ℝ) : ℝ :=
  Real.log ((coprimeModP p k).card : ℝ) - shannonEntropy (coprimeModP p k) σ

/-- Conditional KL divergence against uniform measure on any finite subset `s`. -/
def condHaarKL (s : Finset ℕ) (P : ℕ → ℝ) : ℝ :=
  Real.log (s.card : ℝ) - shannonEntropy s P

/-- Binary Bernoulli KL divergence `m₁ * log (m₁ / q) + (1 - m₁) * log ((1 - m₁) / (1 - q))`. -/
def bernoulliKL (m₁ q : ℝ) : ℝ :=
  m₁ * Real.log (m₁ / q) + (1 - m₁) * Real.log ((1 - m₁) / (1 - q))

/-- Weighted Jensen-Shannon divergence `H(w₀ P₀ + w₁ P₁) - w₀ H(P₀) - w₁ H(P₁)`. -/
def weightedJS (s : Finset ℕ) (w₀ w₁ : ℝ) (P₀ P₁ : ℕ → ℝ) : ℝ :=
  shannonEntropy s (fun u => w₀ * P₀ u + w₁ * P₁ u) -
    w₀ * shannonEntropy s P₀ - w₁ * shannonEntropy s P₁

/-- Uniform Haar projective probability system on `(ℤ / p^k ℤ)^×`. -/
def haarProbSystem (p : ℕ) (k : ℕ) (_u : ℕ) : ℝ :=
  1 / ((coprimeModP p k).card : ℝ)

private lemma card_coprimeModP_succ {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (coprimeModP p (k + 1)).card = p * (coprimeModP p k).card := by
  rw [card_coprimeModP_eq_totient hp (by omega : 1 ≤ k + 1),
      card_coprimeModP_eq_totient hp hk,
      Nat.totient_prime_pow hp (by omega : 0 < k + 1),
      Nat.totient_prime_pow hp (by omega : 0 < k),
      show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
  ring

lemma card_oddChildLevel2Shell_eq {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    (oddChildLevel2Shell p c k).card = (coprimeModP p k).card :=
  (oddChildModP_image_eq_level2_shell hp hp_odd hc hk).2.trans (card_coprimeModP_eq_totient hp hk).symm

lemma card_sdiff_oddChildLevel2Shell_eq {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    (coprimeModP p (k + 1) \ oddChildLevel2Shell p c k).card = (p - 1) * (coprimeModP p k).card := by
  have hsub : oddChildLevel2Shell p c k ⊆ coprimeModP p (k + 1) := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hsub, card_coprimeModP_succ hp hk,
      card_oddChildLevel2Shell_eq hp hp_odd hc hk]
  have hsplit : p * (coprimeModP p k).card = (p - 1) * (coprimeModP p k).card + (coprimeModP p k).card := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    calc p * (coprimeModP p k).card = ((p - 1) + 1) * (coprimeModP p k).card := by congr 1; omega
      _ = _ := by ring
  omega

private lemma negMulLog_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a * b) = a * Real.negMulLog b + b * Real.negMulLog a := by
  unfold Real.negMulLog
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp
    · rw [Real.log_mul ha'.ne' hb'.ne']; ring

private lemma negMulLog_scale_sum {s : Finset ℕ} {a : ℝ} {f : ℕ → ℝ}
    (ha : 0 ≤ a) (hf : ∀ u ∈ s, 0 ≤ f u) (hsum : ∑ u ∈ s, f u = 1) :
    ∑ u ∈ s, Real.negMulLog (a * f u) = a * shannonEntropy s f + Real.negMulLog a := by
  calc _ = ∑ u ∈ s, (a * Real.negMulLog (f u) + f u * Real.negMulLog a) :=
            Finset.sum_congr rfl fun u hu => negMulLog_mul ha (hf u hu)
    _ = a * ∑ u ∈ s, Real.negMulLog (f u) + (∑ u ∈ s, f u) * Real.negMulLog a := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = a * shannonEntropy s f + Real.negMulLog a := by rw [hsum, one_mul]; rfl

/-! ## 2. Haar Measure as Exact Eigenmeasure at `μ = kirchhoffLamP p α` -/

theorem haarProbSystem_isExactTwoMapEigenmeasure {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    IsProjectiveProbSystem p (haarProbSystem p) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / kirchhoffLamP p α * haarProbSystem p (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * haarProbSystem p k (div2ModP p k u) = haarProbSystem p k u) := by
  have hproj : IsProjectiveProbSystem p (haarProbSystem p) := by
    refine ⟨fun k _ _ _ => by unfold haarProbSystem; positivity,
            fun k hk => ?_, fun k hk u hu => ?_⟩
    · have hpos : (0 : ℝ) < ((coprimeModP p k).card : ℝ) := by
        exact_mod_cast (coprimeModP_nonempty hp hk).card_pos
      unfold haarProbSystem
      rw [Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ hpos.ne']
    · have hcard_fib : ((coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u)).card = p := by
        have hlt : u < p ^ k := (coprimeModP_mem_iff.mp hu).1
        have hnz : u % p ≠ 0 := (coprimeModP_mem_iff.mp hu).2
        refine (Finset.card_bij (t := Finset.range p) (fun r _ => r / p ^ k) ?_ ?_ ?_).trans
          (Finset.card_range p)
        · intro r hr
          simp only [Finset.mem_range]
          have hrl := (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hr).1).1
          rw [pow_succ'] at hrl
          exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos k)).mpr (by linarith)
        · intro r₁ hr₁ r₂ hr₂ heq
          have h1 := (Finset.mem_filter.mp hr₁).2
          have h2 := (Finset.mem_filter.mp hr₂).2
          have hd1 := Nat.div_add_mod r₁ (p ^ k)
          have hd2 := Nat.div_add_mod r₂ (p ^ k)
          rw [heq, h1] at hd1; rw [h2] at hd2; linarith
        · intro j hj
          have hjp : j < p := Finset.mem_range.mp hj
          refine ⟨u + j * p ^ k, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨?_, ?_⟩, ?_⟩
            · rw [pow_succ']; nlinarith
            · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega)),
                  mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]; exact hnz
            · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
          · rw [Nat.add_mul_div_right _ _ (pow_pos hp.pos k), Nat.div_eq_of_lt hlt, zero_add]
      have hcard_eq : ((coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u)).card = p := hcard_fib
      have hpos : (0 : ℝ) < ((coprimeModP p k).card : ℝ) := by
        exact_mod_cast (coprimeModP_nonempty hp hk).card_pos
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      unfold haarProbSystem
      rw [Finset.sum_const, nsmul_eq_mul, hcard_eq, card_coprimeModP_succ hp hk]
      push_cast; field_simp [hp_pos.ne', hpos.ne']
  refine ⟨hproj, fun k hk u _ => ?_⟩
  have hpos : (0 : ℝ) < ((coprimeModP p k).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hk).card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)
  unfold haarProbSystem kirchhoffLamP
  rw [card_coprimeModP_succ hp hk]
  push_cast
  have hcoef : ((p : ℝ) / 2) ^ α / ((p : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)) =
      (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by
    rw [Real.div_rpow hp_pos.le (by norm_num),
        Real.rpow_sub hp_pos, Real.rpow_one,
        Real.rpow_neg (by norm_num)]
    field_simp [hp_pos.ne', h2a_pos.ne', hpa_pos.ne', hden_pos.ne']
  rw [hcoef]
  field_simp [hp_pos.ne', hpos.ne']
  ring

/-! ## 3. Exact KL / Jensen-Shannon Conservation Law -/

theorem twoMapEigenmeasure_haarKL_recurrence_eq {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hμ_le : μ ≤ kirchhoffLamP p α)
    (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) :
    let m₁ : ℝ := μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α
    let w₀ : ℝ := (2 : ℝ) ^ (-α)
    let w₁ : ℝ := 1 - w₀
    let P₀ : ℕ → ℝ := fun u => σ k (div2ModP p k u)
    let P₁ : ℕ → ℝ := fun u => σ (k + 1) (oddChildModP p c (k + 1) u) / m₁
    let S₁c := coprimeModP p (k + 1) \ oddChildLevel2Shell p c k
    let P₁c : ℕ → ℝ := fun r => σ (k + 1) r / (1 - m₁)
    0 < m₁ ∧ m₁ < 1 ∧
    haarKL p (k + 1) (σ (k + 1)) =
      bernoulliKL m₁ (1 / (p : ℝ)) +
        m₁ * (haarKL p k (σ k) + weightedJS (coprimeModP p k) w₀ w₁ P₀ P₁ / w₁) +
        (1 - m₁) * condHaarKL S₁c P₁c := by
  intro m₁ w₀ w₁ P₀ P₁ S₁c P₁c
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by
    have := hp.two_le; exact_mod_cast (by omega : 3 ≤ p)
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
  have hw0_pos : 0 < w₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hw0_lt1 : w₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hw1_pos : 0 < w₁ := sub_pos.mpr hw0_lt1
  have hm1_pos : 0 < m₁ := by dsimp [m₁]; positivity
  -- Shell mass equals m₁ exactly
  have hm1_sum : ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u) = m₁ := by
    have hs := Finset.sum_congr rfl heq
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        show ∑ u ∈ coprimeModP p k, σ k (div2ModP p k u) = ∑ v ∈ coprimeModP p k, σ k v by
          simpa [div2PowP_one] using sum_div2PowP_eq (p := p) (k := k) (j := 1) (f := σ k) hp hp_odd hk,
        hproj.sum_one k hk] at hs
    have hq : w₀ = 1 / (2 : ℝ) ^ α := by dsimp [w₀]; rw [Real.rpow_neg (by norm_num), one_div]
    have hp2 : ((p : ℝ) / 2) ^ α = (p : ℝ) ^ α / (2 : ℝ) ^ α :=
      Real.div_rpow hp_pos.le (by norm_num) α
    dsimp [m₁]
    rw [hp2, show (2 : ℝ) ^ (-α) = 1 / (2 : ℝ) ^ α by rw [Real.rpow_neg (by norm_num), one_div]] at hs
    have hm1_eq : (p : ℝ) ^ α / ((2 : ℝ) ^ α * μ) *
        ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u) =
        ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by
      have : (p : ℝ) ^ α / 2 ^ α / μ = (p : ℝ) ^ α / (2 ^ α * μ) := div_div _ _ _
      rw [this] at hs
      have : 1 - 1 / (2 : ℝ) ^ α = ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by field_simp [h2a_pos.ne']
      linarith
    have hfac : 0 < (2 : ℝ) ^ α * μ / (p : ℝ) ^ α := by positivity
    calc ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u)
        = ((2 : ℝ) ^ α * μ / (p : ℝ) ^ α) *
            ((p : ℝ) ^ α / ((2 : ℝ) ^ α * μ) *
              ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u)) := by
              field_simp [h2a_pos.ne', hμ.ne', hpa_pos.ne']
      _ = ((2 : ℝ) ^ α * μ / (p : ℝ) ^ α) * (((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α) := by rw [hm1_eq]
      _ = μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α := by field_simp [h2a_pos.ne', hpa_pos.ne']
  have hm1_le1 : m₁ ≤ 1 := by
    have hbij : ∑ r ∈ oddChildLevel2Shell p c k, σ (k + 1) r = m₁ := by
      rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hk).1,
          Finset.sum_image (oddChildModP_injOn hp hp_odd hk), hm1_sum]
    have htot := Finset.sum_sdiff (s₁ := oddChildLevel2Shell p c k) (s₂ := coprimeModP p (k + 1))
      (Finset.filter_subset _ (coprimeModP p (k + 1))) (f := σ (k + 1))
    rw [hproj.sum_one (k + 1) (by omega)] at htot
    have hs1c_nn : 0 ≤ ∑ r ∈ S₁c, σ (k + 1) r :=
      Finset.sum_nonneg fun r hr => hproj.nonneg (k + 1) (by omega) r (Finset.mem_sdiff.mp hr).1
    linarith [hbij, htot, hs1c_nn]
  have hS1c_sum : ∑ r ∈ S₁c, σ (k + 1) r = 1 - m₁ := by
    have hbij : ∑ r ∈ oddChildLevel2Shell p c k, σ (k + 1) r = m₁ := by
      rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hk).1,
          Finset.sum_image (oddChildModP_injOn hp hp_odd hk), hm1_sum]
    have htot := Finset.sum_sdiff (s₁ := oddChildLevel2Shell p c k) (s₂ := coprimeModP p (k + 1))
      (Finset.filter_subset _ (coprimeModP p (k + 1))) (f := σ (k + 1))
    rw [hproj.sum_one (k + 1) (by omega)] at htot
    dsimp [S₁c]; linarith
  have hm1_lt1 : m₁ < 1 := by
    have hm1_le_invp : m₁ ≤ 1 / (p : ℝ) := by
      dsimp [m₁]
      have hlam_def : kirchhoffLamP p α = (p : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1) := rfl
      rw [hlam_def] at hμ_le
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ α - 1 := sub_pos.mpr h2a_gt1
      calc μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α
          ≤ ((p : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)) * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α := by
              gcongr
        _ = (p : ℝ) ^ (α - 1) / (p : ℝ) ^ α := by field_simp [hden_pos.ne']
        _ = 1 / (p : ℝ) := by
              rw [Real.rpow_sub hp_pos, Real.rpow_one]; field_simp [hp_pos.ne', hpa_pos.ne']
    have hinvp_lt1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
    exact hm1_le_invp.trans_lt hinvp_lt1
  have h1m1_pos : 0 < 1 - m₁ := sub_pos.mpr hm1_lt1
  have hmix : ∀ u ∈ coprimeModP p k, w₀ * P₀ u + w₁ * P₁ u = σ k u := fun u hu => by
    have h1 := heq u hu
    have hc_eq : ((p : ℝ) / 2) ^ α / μ = w₁ / m₁ := by
      dsimp [w₁, w₀, m₁]
      rw [Real.div_rpow hp_pos.le (by norm_num), Real.rpow_neg (by norm_num)]
      field_simp [h2a_pos.ne', hμ.ne', hpa_pos.ne', (sub_pos.mpr h2a_gt1).ne']
    dsimp [P₀, P₁]
    rw [hc_eq] at h1
    change w₁ / m₁ * σ (k + 1) (oddChildModP p c (k + 1) u) + w₀ * σ k (div2ModP p k u) = σ k u at h1
    rw [div_mul_eq_mul_div, mul_div_assoc] at h1
    linarith
  have hP0_nn : ∀ u ∈ coprimeModP p k, 0 ≤ P₀ u := fun u hu =>
    hproj.nonneg k hk _ (by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu)
  have hP0_sum : ∑ u ∈ coprimeModP p k, P₀ u = 1 := by
    dsimp [P₀]
    rw [show ∑ u ∈ coprimeModP p k, σ k (div2ModP p k u) = ∑ v ∈ coprimeModP p k, σ k v by
          simpa [div2PowP_one] using sum_div2PowP_eq (p := p) (k := k) (j := 1) (f := σ k) hp hp_odd hk,
        hproj.sum_one k hk]
  have hP1_nn : ∀ u ∈ coprimeModP p k, 0 ≤ P₁ u := fun u _ =>
    div_nonneg (hproj.nonneg (k + 1) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega))) hm1_pos.le
  have hP1_sum : ∑ u ∈ coprimeModP p k, P₁ u = 1 := by
    dsimp [P₁]; rw [← Finset.sum_div, hm1_sum, div_self hm1_pos.ne']
  have hP1c_nn : ∀ r ∈ S₁c, 0 ≤ P₁c r := fun r hr =>
    div_nonneg (hproj.nonneg (k + 1) (by omega) r (Finset.mem_sdiff.mp hr).1) h1m1_pos.le
  have hP1c_sum : ∑ r ∈ S₁c, P₁c r = 1 := by
    dsimp [P₁c]; rw [← Finset.sum_div, hS1c_sum, div_self h1m1_pos.ne']
  have hH_P0 : shannonEntropy (coprimeModP p k) P₀ = shannonEntropy (coprimeModP p k) (σ k) := by
    unfold shannonEntropy
    simpa [div2PowP_one] using sum_div2PowP_eq (p := p) (k := k) (j := 1)
      (f := fun v => Real.negMulLog (σ k v)) hp hp_odd hk
  have hH_mix : shannonEntropy (coprimeModP p k) (fun u => w₀ * P₀ u + w₁ * P₁ u) =
      shannonEntropy (coprimeModP p k) (σ k) :=
    Finset.sum_congr rfl fun u hu => congrArg Real.negMulLog (hmix u hu)
  have hJS_eq : weightedJS (coprimeModP p k) w₀ w₁ P₀ P₁ =
      w₁ * (shannonEntropy (coprimeModP p k) (σ k) - shannonEntropy (coprimeModP p k) P₁) := by
    unfold weightedJS; rw [hH_mix, hH_P0]; dsimp [w₁]; ring
  have hH_split : shannonEntropy (coprimeModP p (k + 1)) (σ (k + 1)) =
      ∑ r ∈ oddChildLevel2Shell p c k, Real.negMulLog (σ (k + 1) r) +
        ∑ r ∈ S₁c, Real.negMulLog (σ (k + 1) r) := by
    unfold shannonEntropy
    have hs := Finset.sum_sdiff (s₁ := oddChildLevel2Shell p c k) (s₂ := coprimeModP p (k + 1))
      (Finset.filter_subset _ (coprimeModP p (k + 1))) (f := fun r => Real.negMulLog (σ (k + 1) r))
    dsimp [S₁c]; linarith
  have hH_S1 : ∑ r ∈ oddChildLevel2Shell p c k, Real.negMulLog (σ (k + 1) r) =
      m₁ * shannonEntropy (coprimeModP p k) P₁ + Real.negMulLog m₁ := by
    rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hk).1,
        Finset.sum_image (oddChildModP_injOn hp hp_odd hk)]
    have hcon : ∑ u ∈ coprimeModP p k, Real.negMulLog (σ (k + 1) (oddChildModP p c (k + 1) u)) =
        ∑ u ∈ coprimeModP p k, Real.negMulLog (m₁ * P₁ u) :=
      Finset.sum_congr rfl fun u _ => by dsimp [P₁]; rw [mul_div_cancel₀ _ hm1_pos.ne']
    rw [hcon]; exact negMulLog_scale_sum hm1_pos.le hP1_nn hP1_sum
  have hH_S1c : ∑ r ∈ S₁c, Real.negMulLog (σ (k + 1) r) =
      (1 - m₁) * shannonEntropy S₁c P₁c + Real.negMulLog (1 - m₁) := by
    have hcon : ∑ r ∈ S₁c, Real.negMulLog (σ (k + 1) r) = ∑ r ∈ S₁c, Real.negMulLog ((1 - m₁) * P₁c r) :=
      Finset.sum_congr rfl fun r _ => by dsimp [P₁c]; rw [mul_div_cancel₀ _ h1m1_pos.ne']
    rw [hcon]; exact negMulLog_scale_sum h1m1_pos.le hP1c_nn hP1c_sum
  have hRk_pos : (0 : ℝ) < ((coprimeModP p k).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hk).card_pos
  have hS1c_card : (S₁c.card : ℝ) = ((p : ℝ) - 1) * ((coprimeModP p k).card : ℝ) := by
    have h := card_sdiff_oddChildLevel2Shell_eq hp hp_odd hc hk
    have hp1 : 1 ≤ p := hp.one_lt.le
    dsimp [S₁c]; rw [h]; push_cast [hp1]; ring
  have hlog_succ : Real.log ((coprimeModP p (k + 1)).card : ℝ) =
      Real.log (p : ℝ) + Real.log ((coprimeModP p k).card : ℝ) := by
    rw [card_coprimeModP_succ hp hk]; push_cast; exact Real.log_mul hp_pos.ne' hRk_pos.ne'
  have hlog_S1c : Real.log (S₁c.card : ℝ) =
      Real.log ((p : ℝ) - 1) + Real.log ((coprimeModP p k).card : ℝ) := by
    rw [hS1c_card]; exact Real.log_mul (by linarith) hRk_pos.ne'
  have hber_eq : bernoulliKL m₁ (1 / (p : ℝ)) =
      Real.log (p : ℝ) - (1 - m₁) * Real.log ((p : ℝ) - 1) -
        Real.negMulLog m₁ - Real.negMulLog (1 - m₁) := by
    unfold bernoulliKL Real.negMulLog
    have hq_eq : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp_pos.ne']
    rw [hq_eq, show m₁ / (1 / (p : ℝ)) = m₁ * (p : ℝ) by field_simp [hp_pos.ne'],
        Real.log_mul hm1_pos.ne' hp_pos.ne',
        Real.log_div h1m1_pos.ne' (div_pos (by linarith) hp_pos).ne',
        Real.log_div (by linarith) hp_pos.ne']
    ring
  refine ⟨hm1_pos, hm1_lt1, ?_⟩
  unfold haarKL condHaarKL
  rw [hH_split, hH_S1, hH_S1c, hlog_succ, hlog_S1c, hJS_eq, hber_eq]
  rw [mul_div_cancel_left₀ _ hw1_pos.ne']
  ring

/-! ## 4. Non-Negativity, Strict Rigidity, & Projective TV Monotonicity -/

private lemma negMulLog_strictConcave_two {x y w₀ w₁ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw0 : 0 < w₀) (hw1 : 0 < w₁) (hw : w₀ + w₁ = 1) :
    w₀ * Real.negMulLog x + w₁ * Real.negMulLog y ≤ Real.negMulLog (w₀ * x + w₁ * y) ∧
    (w₀ * Real.negMulLog x + w₁ * Real.negMulLog y = Real.negMulLog (w₀ * x + w₁ * y) → x = y) := by
  have hc := Real.strictConcaveOn_negMulLog
  refine ⟨by
      have h := hc.concaveOn.2 hx hy hw0.le hw1.le hw
      simpa only [smul_eq_mul] using h,
    fun heq => ?_⟩
  by_contra hne
  have hlt := hc.2 hx hy hne hw0 hw1 hw
  simp only [smul_eq_mul] at hlt
  linarith

theorem weightedJS_nonneg_and_eq_zero_iff {s : Finset ℕ} {w₀ w₁ : ℝ} {P₀ P₁ : ℕ → ℝ}
    (hw0 : 0 < w₀) (hw1 : 0 < w₁) (hw : w₀ + w₁ = 1)
    (h0 : ∀ u ∈ s, 0 ≤ P₀ u) (h1 : ∀ u ∈ s, 0 ≤ P₁ u) :
    0 ≤ weightedJS s w₀ w₁ P₀ P₁ ∧
    (weightedJS s w₀ w₁ P₀ P₁ = 0 ↔ ∀ u ∈ s, P₀ u = P₁ u) := by
  have hpt : ∀ u ∈ s, 0 ≤ Real.negMulLog (w₀ * P₀ u + w₁ * P₁ u) -
      (w₀ * Real.negMulLog (P₀ u) + w₁ * Real.negMulLog (P₁ u)) := fun u hu => by
    linarith [(negMulLog_strictConcave_two (h0 u hu) (h1 u hu) hw0 hw1 hw).1]
  have hrew : weightedJS s w₀ w₁ P₀ P₁ =
      ∑ u ∈ s, (Real.negMulLog (w₀ * P₀ u + w₁ * P₁ u) -
        (w₀ * Real.negMulLog (P₀ u) + w₁ * Real.negMulLog (P₁ u))) := by
    unfold weightedJS shannonEntropy
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hrew]
  refine ⟨Finset.sum_nonneg hpt, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hpt]
  constructor
  · intro hall u hu
    exact (negMulLog_strictConcave_two (h0 u hu) (h1 u hu) hw0 hw1 hw).2 (by linarith [hall u hu])
  · intro hall u hu
    rw [hall u hu, show w₀ * P₁ u + w₁ * P₁ u = P₁ u by linear_combination P₁ u * hw]
    linear_combination -Real.negMulLog (P₁ u) * hw

/-- **Hensel-Transitivity Haar Rigidity:** under `ord_{p^k}(2) = φ(p^k)`, `σ k` is `div2`-invariant
if and only if it is uniform Haar measure on `(ℤ / p^k ℤ)^×`. -/
theorem div2_invariant_iff_haar_of_orderOf_eq_totient {p k : ℕ} {σ : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (hord : orderOf (2 : ZMod (p ^ k)) = Nat.totient (p ^ k))
    (hsum : ∑ u ∈ coprimeModP p k, σ u = 1) :
    (∀ u ∈ coprimeModP p k, σ (div2ModP p k u) = σ u) ↔
      ∀ u ∈ coprimeModP p k, σ u = 1 / ((coprimeModP p k).card : ℝ) := by
  have hne := coprimeModP_nonempty hp hk
  have hcard_pos : (0 : ℝ) < ((coprimeModP p k).card : ℝ) := by exact_mod_cast hne.card_pos
  constructor
  · intro hinv
    have hmul : ∀ j : ℕ, ∀ u ∈ coprimeModP p k, σ (mul2PowP p k j u) = σ u := by
      intro j; induction j with
      | zero => intro u hu; simpa [mul2PowP] using congrArg σ (Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1)
      | succ j ih =>
          intro u hu
          have hm : mul2PowP p k (j + 1) u ∈ coprimeModP p k := mul2PowP_mem hp hp_odd hk hu
          have hd : div2ModP p k (mul2PowP p k (j + 1) u) = mul2PowP p k j u := by
            rw [← div2PowP_one, show j + 1 = j + 1 from rfl,
                show mul2PowP p k (j + 1) u = mul2PowP p k 1 (mul2PowP p k j u) by
                  unfold mul2PowP; simp only [pow_succ', pow_zero, one_mul, mul_assoc, Nat.mul_mod_mod]]
            exact div2PowP_mul2PowP hp hp_odd (mul2PowP_mem hp hp_odd hk hu)
          rw [← hinv _ hm, hd, ih u hu]
    have hconst : ∀ u ∈ coprimeModP p k, σ u = σ (1 % p ^ k) := by
      intro u hu
      have h1_mem : 1 % p ^ k ∈ coprimeModP p k :=
        coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos k), by
          rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
          exact (Nat.mod_eq_of_lt hp.one_lt).symm ▸ one_ne_zero⟩
      have hcyc : ∃ j : ℕ, mul2PowP p k j (1 % p ^ k) = u := by
        have h : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
        have hcop_u : Nat.Coprime u (p ^ k) :=
          ((hp.coprime_iff_not_dvd).mpr (fun hd => (coprimeModP_mem_iff.mp hu).2 (Nat.mod_eq_zero_of_dvd hd))).symm.pow_right k
        have hunit_u : IsUnit (u : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime u (p ^ k)).mpr hcop_u
        have hpow_card : Fintype.card (ZMod (p ^ k))ˣ = Nat.totient (p ^ k) := ZMod.card_units_eq_totient (p ^ k)
        have hcop2 : Nat.Coprime 2 (p ^ k) :=
          ((hp.coprime_iff_not_dvd).mpr (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; have := hp.two_le; omega)).symm.pow_right k
        let g : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime 2 hcop2
        have hord_g : orderOf g = Fintype.card (ZMod (p ^ k))ˣ := by
          rw [hpow_card, ← hord]
          exact (orderOf_injective (Units.coeHom (ZMod (p ^ k))) (fun _ _ h => Units.ext h) g).symm
        have hsurj : Function.Surjective (fun j : Fin (Fintype.card (ZMod (p ^ k))ˣ) => g ^ j.val) := by
          have hinj : Function.Injective (fun j : Fin (Fintype.card (ZMod (p ^ k))ˣ) => g ^ j.val) := by
            intro i j heq; apply Fin.ext
            dsimp only at heq
            have hsub : orderOf g ∣ (max i.val j.val - min i.val j.val) := by
              by_cases hij : i.val ≤ j.val
              · rw [max_eq_right hij, min_eq_left hij]
                refine orderOf_dvd_of_pow_eq_one ?_
                have hm : g ^ i.val * g ^ (j.val - i.val) = g ^ i.val * 1 := by
                  rw [← pow_add, show i.val + (j.val - i.val) = j.val by omega, mul_one, heq.symm]
                exact mul_left_cancel hm
              · push Not at hij
                rw [max_eq_left hij.le, min_eq_right hij.le]
                refine orderOf_dvd_of_pow_eq_one ?_
                have hm : g ^ j.val * g ^ (i.val - j.val) = g ^ j.val * 1 := by
                  rw [← pow_add, show j.val + (i.val - j.val) = i.val by omega, mul_one, heq]
                exact mul_left_cancel hm
            rw [hord_g] at hsub
            have hlt : max i.val j.val - min i.val j.val < Fintype.card (ZMod (p ^ k))ˣ := by omega
            have hz := Nat.eq_zero_of_dvd_of_lt hsub hlt
            omega
          exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, Fintype.card_fin _⟩).2
        obtain ⟨j, hj⟩ := hsurj hunit_u.unit
        refine ⟨j.val, ?_⟩
        have hcast : ((2 ^ j.val : ℕ) : ZMod (p ^ k)) = (u : ZMod (p ^ k)) := by
          have := congrArg Units.val hj; simpa [g] using this
        have hmod : 2 ^ j.val % p ^ k = u % p ^ k := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
        unfold mul2PowP
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_one, hmod,
            Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]
      rcases hcyc with ⟨j, rfl⟩
      exact hmul j _ h1_mem
    have hsum_c : ((coprimeModP p k).card : ℝ) * σ (1 % p ^ k) = 1 := by
      have := Finset.sum_congr rfl hconst
      rw [Finset.sum_const, nsmul_eq_mul] at this; linarith
    intro u hu; rw [hconst u hu]; field_simp [hcard_pos.ne']; linarith
  · intro hhaar u hu
    rw [hhaar _ (by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu), hhaar u hu]

/-- Projective total-variation monotonicity: `TV(σ_k, Haar_k) ≤ TV(σ_{k+1}, Haar_{k+1})`. -/
theorem finsetTV_mono_of_projective {p k : ℕ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hk : 1 ≤ k) (hproj : IsProjectiveProbSystem p σ) :
    finsetTV p k (σ k) ≤ finsetTV p (k + 1) (σ (k + 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hRk_pos : (0 : ℝ) < ((coprimeModP p k).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hk).card_pos
  have hfib_card : ∀ u ∈ coprimeModP p k,
      ((coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u)).card = p := fun u hu => by
    have hlt := (coprimeModP_mem_iff.mp hu).1
    have hnz := (coprimeModP_mem_iff.mp hu).2
    refine (Finset.card_bij (fun r _ => r / p ^ k)
      (fun r hr => by
        rw [Finset.mem_range]; have hrl := (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hr).1).1
        rw [pow_succ'] at hrl; exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos k)).mpr (by linarith))
      (fun r₁ hr₁ r₂ hr₂ heq => by
        have h1 := (Finset.mem_filter.mp hr₁).2
        have h2 := (Finset.mem_filter.mp hr₂).2
        have hd1 := Nat.div_add_mod r₁ (p ^ k)
        have hd2 := Nat.div_add_mod r₂ (p ^ k)
        rw [heq, h1] at hd1; rw [h2] at hd2; linarith)
      (fun j hj => by
        have hjp := Finset.mem_range.mp hj
        refine ⟨u + j * p ^ k, Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [pow_succ']; nlinarith
        · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega)),
              mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]; exact hnz
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        · rw [Nat.add_mul_div_right _ _ (pow_pos hp.pos k), Nat.div_eq_of_lt hlt, zero_add])).trans
      (Finset.card_range p)
  have hle_sum : ∑ u ∈ coprimeModP p k, |σ k u - 1 / ((coprimeModP p k).card : ℝ)| ≤
      ∑ u ∈ coprimeModP p k, ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u),
        |σ (k + 1) r - 1 / ((coprimeModP p (k + 1)).card : ℝ)| :=
    Finset.sum_le_sum fun u hu => by
      have hdiff : σ k u - 1 / ((coprimeModP p k).card : ℝ) =
          ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u),
            (σ (k + 1) r - 1 / ((coprimeModP p (k + 1)).card : ℝ)) := by
        rw [Finset.sum_sub_distrib, hproj.proj k hk u hu, Finset.sum_const, nsmul_eq_mul,
            hfib_card u hu, card_coprimeModP_succ hp hk]
        push_cast; field_simp [hp_pos.ne', hRk_pos.ne']
      rw [hdiff]; exact Finset.abs_sum_le_sum_abs _ _
  have hpart : ∑ u ∈ coprimeModP p k, ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u),
        |σ (k + 1) r - 1 / ((coprimeModP p (k + 1)).card : ℝ)| =
      ∑ r ∈ coprimeModP p (k + 1), |σ (k + 1) r - 1 / ((coprimeModP p (k + 1)).card : ℝ)| := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext r; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hr, _⟩ => hr, fun hr =>
        ⟨r % p ^ k, by simpa using mod_pred_mem_coprimeModP hp (by omega : 2 ≤ k + 1) hr, hr, rfl⟩⟩
    · intro u₁ _ u₂ _ hne s hs₁ hs₂ r hr
      exact absurd ((Finset.mem_filter.mp (hs₁ hr)).2.symm.trans (Finset.mem_filter.mp (hs₂ hr)).2) hne
  unfold finsetTV; linarith [hle_sum, hpart]

/-! ## 5. Strict Positivity of `bernoulliKL`, `condHaarKL`, & Two-Map Entropy Rigidity -/

lemma bernoulliKL_nonneg_and_pos_of_ne {m₁ q : ℝ}
    (hm0 : 0 < m₁) (hm1 : m₁ < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ bernoulliKL m₁ q ∧ (m₁ ≠ q → 0 < bernoulliKL m₁ q) := by
  have h1 : m₁ * Real.log (q / m₁) ≤ m₁ * (q / m₁ - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq0 hm0)) hm0.le
  have h2 : (1 - m₁) * Real.log ((1 - q) / (1 - m₁)) ≤ (1 - m₁) * ((1 - q) / (1 - m₁) - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq1) (sub_pos.mpr hm1)))
      (sub_pos.mpr hm1).le
  have hsum_eq : m₁ * (q / m₁ - 1) + (1 - m₁) * ((1 - q) / (1 - m₁) - 1) = 0 := by
    field_simp [hm0.ne', (sub_pos.mpr hm1).ne']; ring
  have hneg_eq : -bernoulliKL m₁ q = m₁ * Real.log (q / m₁) + (1 - m₁) * Real.log ((1 - q) / (1 - m₁)) := by
    unfold bernoulliKL
    rw [Real.log_div hq0.ne' hm0.ne', Real.log_div hm0.ne' hq0.ne',
        Real.log_div (sub_pos.mpr hq1).ne' (sub_pos.mpr hm1).ne',
        Real.log_div (sub_pos.mpr hm1).ne' (sub_pos.mpr hq1).ne']
    ring
  refine ⟨by linarith, fun hne => ?_⟩
  have hqne : q / m₁ ≠ 1 := fun heq => hne ((div_eq_one_iff_eq hm0.ne').mp heq).symm
  have hlt1 : m₁ * Real.log (q / m₁) < m₁ * (q / m₁ - 1) :=
    mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hq0 hm0) hqne) hm0
  linarith

lemma condHaarKL_nonneg {s : Finset ℕ} {P : ℕ → ℝ}
    (hs : s.Nonempty) (hnn : ∀ u ∈ s, 0 ≤ P u) (hsum : ∑ u ∈ s, P u = 1) :
    0 ≤ condHaarKL s P := by
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hpt : ∀ u ∈ s, Real.negMulLog (P u) ≤ P u * Real.log (s.card : ℝ) + (1 / (s.card : ℝ) - P u) := by
    intro u hu
    rcases eq_or_lt_of_le (hnn u hu) with hz | hpos
    · rw [← hz, Real.negMulLog_zero]; simp only [zero_mul, zero_add, sub_zero]; positivity
    · have hl := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < 1 / (s.card : ℝ)) hpos)
      have hm := mul_le_mul_of_nonneg_left hl hpos.le
      rw [Real.log_div (by positivity) hpos.ne', one_div, Real.log_inv] at hm
      unfold Real.negMulLog; rw [one_div]
      have : P u * ((s.card : ℝ)⁻¹ / P u - 1) = (s.card : ℝ)⁻¹ - P u := by field_simp [hpos.ne']
      linarith
  have hs_le := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum, one_mul,
      Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hc_pos.ne', sub_self, add_zero] at hs_le
  unfold condHaarKL shannonEntropy; linarith

lemma haarKL_nonneg {p k : ℕ} {σ : ℕ → ℝ}
    (hp : p.Prime) (hk : 1 ≤ k) (hnn : ∀ u ∈ coprimeModP p k, 0 ≤ σ u)
    (hsum : ∑ u ∈ coprimeModP p k, σ u = 1) : 0 ≤ haarKL p k σ :=
  condHaarKL_nonneg (coprimeModP_nonempty hp hk) hnn hsum

/-- **Two-Map Jensen-Shannon Haar Rigidity:** under `ord_{p^k}(2) = φ(p^k)`,
`weightedJS = 0` holds if and only if `σ k` is uniform Haar on `(ℤ / p^k ℤ)^×`. -/
theorem twoMapEigenmeasure_js_zero_iff_haar {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hμ_le : μ ≤ kirchhoffLamP p α)
    (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) (hord : orderOf (2 : ZMod (p ^ k)) = Nat.totient (p ^ k)) :
    let m₁ : ℝ := μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α
    let w₀ : ℝ := (2 : ℝ) ^ (-α)
    let w₁ : ℝ := 1 - w₀
    let P₀ : ℕ → ℝ := fun u => σ k (div2ModP p k u)
    let P₁ : ℕ → ℝ := fun u => σ (k + 1) (oddChildModP p c (k + 1) u) / m₁
    weightedJS (coprimeModP p k) w₀ w₁ P₀ P₁ = 0 ↔
      ∀ u ∈ coprimeModP p k, σ k u = 1 / ((coprimeModP p k).card : ℝ) := by
  intro m₁ w₀ w₁ P₀ P₁
  have hm1_pos : 0 < m₁ := by
    dsimp [m₁]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    positivity
  have hw0_pos : 0 < w₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hw0_lt1 : w₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hw1_pos : 0 < w₁ := sub_pos.mpr hw0_lt1
  have hP0_nn : ∀ u ∈ coprimeModP p k, 0 ≤ P₀ u := fun u hu =>
    hproj.nonneg k hk _ (by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu)
  have hP1_nn : ∀ u ∈ coprimeModP p k, 0 ≤ P₁ u := fun u _ =>
    div_nonneg (hproj.nonneg (k + 1) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega))) hm1_pos.le
  have hmix : ∀ u ∈ coprimeModP p k, w₀ * P₀ u + w₁ * P₁ u = σ k u := fun u hu => by
    have h1 := heq u hu
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
    have hc_eq : ((p : ℝ) / 2) ^ α / μ = w₁ / m₁ := by
      dsimp [w₁, w₀, m₁]
      rw [Real.div_rpow hp_pos.le (by norm_num), Real.rpow_neg (by norm_num)]
      field_simp [h2a_pos.ne', hμ.ne', hpa_pos.ne', (sub_pos.mpr h2a_gt1).ne']
    dsimp [P₀, P₁]
    rw [hc_eq] at h1
    change w₁ / m₁ * σ (k + 1) (oddChildModP p c (k + 1) u) + w₀ * σ k (div2ModP p k u) = σ k u at h1
    rw [div_mul_eq_mul_div, mul_div_assoc] at h1
    linarith
  rw [(weightedJS_nonneg_and_eq_zero_iff hw0_pos hw1_pos (by dsimp [w₁]; ring) hP0_nn hP1_nn).2,
      ← div2_invariant_iff_haar_of_orderOf_eq_totient hp hp_odd hk hord (hproj.sum_one k hk)]
  constructor
  · intro hall u hu
    have h := hmix u hu; rw [← hall u hu] at h
    have : (w₀ + w₁) * P₀ u = σ k u := by linarith
    rw [show w₀ + w₁ = 1 by dsimp [w₁]; ring, one_mul] at this
    exact this
  · intro hinv u hu
    have h := hmix u hu
    have h0 : P₀ u = σ k u := hinv u hu
    rw [h0] at h
    have : w₁ * P₁ u = w₁ * σ k u := by dsimp [w₁] at h ⊢; linarith
    have h1 : P₁ u = σ k u := mul_left_cancel₀ hw1_pos.ne' this
    linarith

/-- **Strict Positivity of KL & JS Below `kirchhoffLamP p α`:** whenever `μ < λ_p(α)`,
`bernoulliKL m₁ (1/p) > 0` and `haarKL p (k+1) (σ (k+1)) ≥ bernoulliKL m₁ (1/p) > 0`,
and if `σ k` is not Haar (under full order), `weightedJS > 0` strictly as well. -/
theorem twoMapEigenmeasure_strict_pos_kl_js_of_lt_lam {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hμ_lt : μ < kirchhoffLamP p α)
    (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) :
    let m₁ : ℝ := μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α
    0 < bernoulliKL m₁ (1 / (p : ℝ)) ∧
    bernoulliKL m₁ (1 / (p : ℝ)) ≤ haarKL p (k + 1) (σ (k + 1)) ∧
    0 < haarKL p (k + 1) (σ (k + 1)) := by
  intro m₁
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ α - 1 := sub_pos.mpr h2a_gt1
  obtain ⟨hm1_pos, hm1_lt1, hrec⟩ :=
    twoMapEigenmeasure_haarKL_recurrence_eq hp hp_odd hc hα hμ hμ_lt.le hproj heq hk
  have hm1_lt_invp : m₁ < 1 / (p : ℝ) := by
    dsimp [m₁]
    have hlam_def : kirchhoffLamP p α = (p : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1) := rfl
    rw [hlam_def] at hμ_lt
    calc μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α
        < ((p : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)) * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α := by gcongr
      _ = (p : ℝ) ^ (α - 1) / (p : ℝ) ^ α := by field_simp [hden_pos.ne']
      _ = 1 / (p : ℝ) := by rw [Real.rpow_sub hp_pos, Real.rpow_one]; field_simp [hp_pos.ne', hpa_pos.ne']
  have hber_pos : 0 < bernoulliKL m₁ (1 / (p : ℝ)) :=
    (bernoulliKL_nonneg_and_pos_of_ne hm1_pos hm1_lt1 (div_pos one_pos hp_pos)
      ((div_lt_one hp_pos).mpr hp_gt1)).2 hm1_lt_invp.ne
  have hw0_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hw1_pos : 0 < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hP0_nn : ∀ u ∈ coprimeModP p k, 0 ≤ σ k (div2ModP p k u) := fun u hu =>
    hproj.nonneg k hk _ (by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu)
  have hP1_nn : ∀ u ∈ coprimeModP p k, 0 ≤ σ (k + 1) (oddChildModP p c (k + 1) u) / m₁ := fun u _ =>
    div_nonneg (hproj.nonneg (k + 1) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega))) hm1_pos.le
  have hJS_nn : 0 ≤ weightedJS (coprimeModP p k) ((2 : ℝ) ^ (-α)) (1 - (2 : ℝ) ^ (-α))
      (fun u => σ k (div2ModP p k u)) (fun u => σ (k + 1) (oddChildModP p c (k + 1) u) / m₁) :=
    (weightedJS_nonneg_and_eq_zero_iff hw0_pos hw1_pos (by ring) hP0_nn hP1_nn).1
  have hKL_nn : 0 ≤ haarKL p k (σ k) :=
    haarKL_nonneg hp hk (hproj.nonneg k hk) (hproj.sum_one k hk)
  set S₁c := coprimeModP p (k + 1) \ oddChildLevel2Shell p c k
  have hS1c_ne : S₁c.Nonempty := Finset.card_pos.mp (by
    rw [card_sdiff_oddChildLevel2Shell_eq hp hp_odd hc hk]
    exact Nat.mul_pos (by have := hp.two_le; omega) (coprimeModP_nonempty hp hk).card_pos)
  have hS1c_sum : ∑ r ∈ S₁c, σ (k + 1) r / (1 - m₁) = 1 := by
    have hm1_sum : ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u) = m₁ := by
      have hs := Finset.sum_congr rfl heq
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          show ∑ u ∈ coprimeModP p k, σ k (div2ModP p k u) = ∑ v ∈ coprimeModP p k, σ k v by
            simpa [div2PowP_one] using sum_div2PowP_eq (p := p) (k := k) (j := 1) (f := σ k) hp hp_odd hk,
          hproj.sum_one k hk] at hs
      have hp2 : ((p : ℝ) / 2) ^ α = (p : ℝ) ^ α / (2 : ℝ) ^ α := Real.div_rpow hp_pos.le (by norm_num) α
      have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
      rw [hp2, show (2 : ℝ) ^ (-α) = 1 / (2 : ℝ) ^ α by rw [Real.rpow_neg (by norm_num), one_div]] at hs
      have : (p : ℝ) ^ α / ((2 : ℝ) ^ α * μ) * ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u) =
          ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by
        rw [show (p : ℝ) ^ α / (2 : ℝ) ^ α / μ = (p : ℝ) ^ α / ((2 : ℝ) ^ α * μ) from div_div _ _ _] at hs
        have : 1 - 1 / (2 : ℝ) ^ α = ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by field_simp [h2a_pos.ne']
        linarith
      dsimp [m₁]
      calc ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u)
          = ((2 : ℝ) ^ α * μ / (p : ℝ) ^ α) *
              ((p : ℝ) ^ α / ((2 : ℝ) ^ α * μ) * ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u)) := by
                field_simp [h2a_pos.ne', hμ.ne', hpa_pos.ne']
        _ = ((2 : ℝ) ^ α * μ / (p : ℝ) ^ α) * (((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α) := by rw [this]
        _ = μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α := by field_simp [h2a_pos.ne', hpa_pos.ne']
    have hbij : ∑ r ∈ oddChildLevel2Shell p c k, σ (k + 1) r = m₁ := by
      rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hk).1,
          Finset.sum_image (oddChildModP_injOn hp hp_odd hk), hm1_sum]
    have htot := Finset.sum_sdiff (s₁ := oddChildLevel2Shell p c k) (s₂ := coprimeModP p (k + 1))
      (Finset.filter_subset _ (coprimeModP p (k + 1))) (f := σ (k + 1))
    rw [hproj.sum_one (k + 1) (by omega)] at htot
    rw [← Finset.sum_div, show ∑ r ∈ S₁c, σ (k + 1) r = 1 - m₁ by dsimp [S₁c]; linarith,
        div_self (sub_pos.mpr hm1_lt1).ne']
  have hcKL_nn : 0 ≤ condHaarKL S₁c (fun r => σ (k + 1) r / (1 - m₁)) :=
    condHaarKL_nonneg hS1c_ne
      (fun r hr => div_nonneg (hproj.nonneg (k + 1) (by omega) r (Finset.mem_sdiff.mp hr).1) (sub_pos.mpr hm1_lt1).le)
      hS1c_sum
  refine ⟨hber_pos, ?_, ?_⟩
  · have hterm1 : 0 ≤ m₁ * (haarKL p k (σ k) +
        weightedJS (coprimeModP p k) ((2 : ℝ) ^ (-α)) (1 - (2 : ℝ) ^ (-α))
          (fun u => σ k (div2ModP p k u)) (fun u => σ (k + 1) (oddChildModP p c (k + 1) u) / m₁) /
          (1 - (2 : ℝ) ^ (-α))) :=
      mul_nonneg hm1_pos.le (add_nonneg hKL_nn (div_nonneg hJS_nn hw1_pos.le))
    have hterm2 : 0 ≤ (1 - m₁) * condHaarKL S₁c (fun r => σ (k + 1) r / (1 - m₁)) :=
      mul_nonneg (sub_pos.mpr hm1_lt1).le hcKL_nn
    dsimp [m₁] at hterm1 hterm2; linarith [hrec, hterm1, hterm2]
  · have hterm1 : 0 ≤ m₁ * (haarKL p k (σ k) +
        weightedJS (coprimeModP p k) ((2 : ℝ) ^ (-α)) (1 - (2 : ℝ) ^ (-α))
          (fun u => σ k (div2ModP p k u)) (fun u => σ (k + 1) (oddChildModP p c (k + 1) u) / m₁) /
          (1 - (2 : ℝ) ^ (-α))) :=
      mul_nonneg hm1_pos.le (add_nonneg hKL_nn (div_nonneg hJS_nn hw1_pos.le))
    have hterm2 : 0 ≤ (1 - m₁) * condHaarKL S₁c (fun r => σ (k + 1) r / (1 - m₁)) :=
      mul_nonneg (sub_pos.mpr hm1_lt1).le hcKL_nn
    dsimp [m₁] at hterm1 hterm2; linarith [hrec, hber_pos, hterm1, hterm2]

end

end CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase

/- APAF Bioinformatics | KrasikovTwoMapEntropyRigidityBase.lean | Approved | 2026-12-24 -/
