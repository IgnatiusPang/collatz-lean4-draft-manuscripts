/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase

/-!
# Exact Multiplicative Convolution, Young Non-Concentration, & Entropy Floor (`#651` Base 1)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems valid for **every odd prime `p ≥ 3`**
(no primitive-root hypothesis required), every `c : ℤ` with `¬ (p ∣ c)`, every `α > 0`,
every `μ > 0`, every `k ≥ 1`, and every exact projective two-map eigenmeasure `σ`:

1. `sigma_eq_geomKernel_mul_conv_tau`: exact cyclic multiplicative convolution
   `σ k u = ∑ j ∈ range (twoOrderP p k), geomKernelP p k α j * τ_k (div2PowP p k j u)`.
2. `sigma_le_geomKernel_zero`: Young `ℓ^∞` cylinder / atom cap
   `σ k u ≤ (1 - 2^{-α}) / (1 - 2^{-L α})`.
3. `sigma_lq_sum_le_geomKernel_lq`: general Young `ℓ^q` ceiling for all `q : ℝ` with `1 ≤ q`.
4. `sigma_l2_sum_le_closed_form`: closed-form Rényi-2 collision ceiling
   `∑ u ∈ R_k, (σ k u)^2 ≤ ((1 - 2^{-α}) / (1 + 2^{-α})) * ((1 + 2^{-L α}) / (1 - 2^{-L α}))`.
5. `shannonEntropy_ge_geomKernel_entropy`: Shannon entropy lower floor `H(σ_k) ≥ H(γ_{α, L})`.
6. `shannonEntropy_sub_tau_eq_weightedJS_div` and `shannonEntropy_step_identity`: exact
   convolution entropy gain and exact level-to-level entropy increment identity.
7. `p3_alpha1_level1_sandwich`: unconditional `1/3 ≤ σ 1 u ≤ 2/3` on `{1, 2}` for all `μ > 0`.
-/

namespace CollatzAnalytic.KrasikovMultiplicativeConvolutionBase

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
open CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase

/-! ## 1. Order of `2` mod `p^k`, Geometric Kernel, & `S₁`-Pullback Measure -/

/-- Multiplicative order `L = ord_{p^k}(2)` of `2` in `(ℤ / p^k ℤ)^×`. -/
def twoOrderP (p k : ℕ) : ℕ :=
  orderOf (2 : ZMod (p ^ k))

/-- Exact normalised geometric probability kernel on the cyclic `⟨2⟩`-orbit of order `L`. -/
def geomKernelP (p k : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  ((1 - (2 : ℝ) ^ (-α)) / (1 - (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α))) *
    (2 : ℝ) ^ (-(j : ℝ) * α)

/-- Normalised `S₁`-pullback probability measure `τ_k(u) = σ_{k+1}(oddChild(u)) / m₁`. -/
def s1PullbackTau (p k : ℕ) (c : ℤ) (α μ : ℝ) (σ : ℕ → ℕ → ℝ) (u : ℕ) : ℝ :=
  σ (k + 1) (oddChildModP p c (k + 1) u) / (μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α)

/-- Cyclic convolution lift `γ_v(u) = ∑_{j < L, div2^j u = v} geomKernelP(j)`. -/
def geomTranslateP (p k : ℕ) (α : ℝ) (v u : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (twoOrderP p k),
    if div2PowP p k j u = v then geomKernelP p k α j else 0

private lemma coprime_two_pk {p k : ℕ} (hp_odd : p % 2 = 1) :
    Nat.Coprime 2 (p ^ k) :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).pow_right k

lemma twoOrderP_pos {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (_hk : 1 ≤ k) :
    1 ≤ twoOrderP p k := by
  unfold twoOrderP
  have h1 : (2 : ZMod (p ^ k)) ^ Nat.totient (p ^ k) = 1 := by
    have := Nat.ModEq.pow_totient (coprime_two_pk (k := k) hp_odd)
    rw [show (2 : ZMod (p ^ k)) ^ Nat.totient (p ^ k) =
      ((2 ^ Nat.totient (p ^ k) : ℕ) : ZMod (p ^ k)) by push_cast; rfl]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr this
  have htot_pos : 0 < Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hord_pos : 0 < orderOf (2 : ZMod (p ^ k)) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, htot_pos, h1⟩)
  omega

lemma twoOrderP_dvd_totient {p k : ℕ} (hp_odd : p % 2 = 1) :
    twoOrderP p k ∣ Nat.totient (p ^ k) := by
  unfold twoOrderP
  refine orderOf_dvd_of_pow_eq_one ?_
  have := Nat.ModEq.pow_totient (coprime_two_pk (k := k) hp_odd)
  rw [show (2 : ZMod (p ^ k)) ^ Nat.totient (p ^ k) =
    ((2 ^ Nat.totient (p ^ k) : ℕ) : ZMod (p ^ k)) by push_cast; rfl]
  exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr this

lemma mul2PowP_eq_self_of_pow_one {p k j u : ℕ} (_hp : p.Prime) (hu : u ∈ coprimeModP p k)
    (hpow : (2 : ZMod (p ^ k)) ^ j = 1) :
    mul2PowP p k j u = u := by
  have hlt : u < p ^ k := (coprimeModP_mem_iff.mp hu).1
  have hz : ((2 ^ j * u : ℕ) : ZMod (p ^ k)) = ((u : ℕ) : ZMod (p ^ k)) := by
    push_cast; rw [hpow, one_mul]
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
  unfold mul2PowP; simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hm

lemma div2PowP_twoOrderP {p k u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (_hk : 1 ≤ k)
    (hu : u ∈ coprimeModP p k) :
    div2PowP p k (twoOrderP p k) u = u := by
  have hm : mul2PowP p k (twoOrderP p k) u = u :=
    mul2PowP_eq_self_of_pow_one hp hu (pow_orderOf_eq_one (2 : ZMod (p ^ k)))
  have h1 := div2PowP_mul2PowP (j := twoOrderP p k) hp hp_odd hu
  rwa [hm] at h1

lemma mul2PowP_injOn_range_twoOrderP {p k v : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (hv : v ∈ coprimeModP p k) :
    Set.InjOn (fun j => mul2PowP p k j v) (Finset.range (twoOrderP p k)) := by
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  wlog hle : i ≤ j generalizing i j
  · exact (this hij.symm hj hi (by omega)).symm
  have hsplit : j = i + (j - i) := by omega
  have hz_eq : (2 : ZMod (p ^ k)) ^ i * (v : ZMod (p ^ k)) * (2 : ZMod (p ^ k)) ^ (j - i) =
      (2 : ZMod (p ^ k)) ^ i * (v : ZMod (p ^ k)) * 1 := by
    have hm : (2 ^ j * v) % p ^ k = (2 ^ i * v) % p ^ k := hij.symm
    have hz := (ZMod.natCast_eq_natCast_iff (2 ^ j * v) (2 ^ i * v) (p ^ k)).mpr hm
    push_cast at hz
    rw [hsplit, pow_add] at hz
    linear_combination hz
  have hv_unit : IsUnit (v : ZMod (p ^ k)) := by
    refine (ZMod.isUnit_iff_coprime v (p ^ k)).mpr ?_
    rw [Nat.coprime_pow_right_iff (by omega : 0 < k), Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun hdv => (coprimeModP_mem_iff.mp hv).2 (Nat.mod_eq_zero_of_dvd hdv)
  have h2_unit : IsUnit ((2 : ZMod (p ^ k)) ^ i) :=
    ((ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr (coprime_two_pk hp_odd)).pow i
  have hpow1 : (2 : ZMod (p ^ k)) ^ (j - i) = 1 :=
    (h2_unit.mul hv_unit).mul_left_cancel hz_eq
  have hdvd : twoOrderP p k ∣ j - i := orderOf_dvd_of_pow_eq_one hpow1
  have hzero : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-! ## 2. Exact Properties of `geomKernelP` and `s1PullbackTau` -/

private lemma rpow_neg_mul_eq_pow (α : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (-(j : ℝ) * α) = ((2 : ℝ) ^ (-α)) ^ j := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

lemma geomKernelP_pos {p k : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (hα : 0 < α) (j : ℕ) :
    0 < geomKernelP p k α j := by
  unfold geomKernelP
  have hL : 1 ≤ twoOrderP p k := twoOrderP_pos hp hp_odd hk
  have hq_lt1 : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqL_lt1 : (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α) < 1 := by
    rw [rpow_neg_mul_eq_pow]
    exact pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _).le hq_lt1 (by omega)
  have hnum : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr hq_lt1
  have hden : 0 < 1 - (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α) := sub_pos.mpr hqL_lt1
  have hpow : 0 < (2 : ℝ) ^ (-(j : ℝ) * α) := Real.rpow_pos_of_pos (by norm_num) _
  positivity

lemma geomKernelP_sum_one {p k : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (hα : 0 < α) :
    ∑ j ∈ Finset.range (twoOrderP p k), geomKernelP p k α j = 1 := by
  set L := twoOrderP p k
  set q : ℝ := (2 : ℝ) ^ (-α)
  have hL : 1 ≤ L := twoOrderP_pos hp hp_odd hk
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq_lt1).ne'
  have h1qL : 1 - q ^ L ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _).le hq_lt1 (by omega))).ne'
  unfold geomKernelP
  simp_rw [rpow_neg_mul_eq_pow]
  rw [← Finset.mul_sum, geom_sum_eq hq_lt1.ne L]
  have hqm1 : q - 1 ≠ 0 := by linarith
  change (1 - q) / (1 - q ^ L) * ((q ^ L - 1) / (q - 1)) = 1
  field_simp [h1q, h1qL, hqm1]; ring

lemma geomKernelP_le_zero {p k : ℕ} {α : ℝ} (_hp : p.Prime) (_hp_odd : p % 2 = 1) (_hk : 1 ≤ k)
    (hα : 0 < α) (j : ℕ) :
    geomKernelP p k α j ≤ (1 - (2 : ℝ) ^ (-α)) / (1 - (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α)) := by
  unfold geomKernelP
  have hq_lt1 : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-α) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hpref_nn : 0 ≤ (1 - (2 : ℝ) ^ (-α)) / (1 - (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α)) := by
    refine div_nonneg (sub_nonneg.mpr hq_lt1.le) (sub_nonneg.mpr ?_)
    rw [rpow_neg_mul_eq_pow]; exact pow_le_one₀ hq_nn hq_lt1.le
  have hmul := mul_le_mul_of_nonneg_left (pow_le_one₀ hq_nn hq_lt1.le : ((2 : ℝ) ^ (-α)) ^ j ≤ 1) hpref_nn
  rw [mul_one] at hmul
  rw [rpow_neg_mul_eq_pow (α := α) (j := j)]
  exact hmul

lemma geomKernelP_l2_eq_closed_form {p k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hα : 0 < α) :
    ∑ j ∈ Finset.range (twoOrderP p k), (geomKernelP p k α j) ^ 2 =
      ((1 - (2 : ℝ) ^ (-α)) / (1 + (2 : ℝ) ^ (-α))) *
        ((1 + (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α)) / (1 - (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α))) := by
  set L := twoOrderP p k
  set q : ℝ := (2 : ℝ) ^ (-α)
  have hL : 1 ≤ L := twoOrderP_pos hp hp_odd hk
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq2_lt1 : q ^ 2 < 1 := by nlinarith
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq_lt1).ne'
  have h1pq : 1 + q ≠ 0 := by linarith
  have h1qL : 1 - q ^ L ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq_pos.le hq_lt1 (by omega))).ne'
  have h1pqL : 1 + q ^ L ≠ 0 := by linarith [pow_pos hq_pos L]
  have hrew_sq : ∀ j : ℕ, (((2 : ℝ) ^ (-α)) ^ j) ^ 2 = (((2 : ℝ) ^ (-α)) ^ 2) ^ j := fun j => by
    rw [← pow_mul, ← pow_mul, mul_comm]
  unfold geomKernelP
  simp_rw [rpow_neg_mul_eq_pow, mul_pow, hrew_sq]
  rw [← Finset.mul_sum, geom_sum_eq hq2_lt1.ne L]
  change ((1 - q) / (1 - q ^ L)) ^ 2 * (((q ^ 2) ^ L - 1) / (q ^ 2 - 1)) =
    ((1 - q) / (1 + q)) * ((1 + q ^ L) / (1 - q ^ L))
  have hq2L : (q ^ 2) ^ L = (q ^ L) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hq2m1 : q ^ 2 - 1 ≠ 0 := by nlinarith
  rw [hq2L]
  field_simp [h1q, h1pq, h1qL, h1pqL, hq2m1]
  ring

lemma s1PullbackTau_nonneg_and_sum_one {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) :
    (∀ u ∈ coprimeModP p k, 0 ≤ s1PullbackTau p k c α μ σ u) ∧
    ∑ u ∈ coprimeModP p k, s1PullbackTau p k c α μ σ u = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
  have hm1_pos : 0 < μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α := by positivity
  have hnn : ∀ u ∈ coprimeModP p k, 0 ≤ s1PullbackTau p k c α μ σ u := fun u _ =>
    div_nonneg (hproj.nonneg (k + 1) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega)))
      hm1_pos.le
  have hs := Finset.sum_congr rfl heq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show ∑ u ∈ coprimeModP p k, σ k (div2ModP p k u) = ∑ v ∈ coprimeModP p k, σ k v by
        simpa [div2PowP_one] using sum_div2PowP_eq (p := p) (k := k) (j := 1) (f := σ k) hp hp_odd hk,
      hproj.sum_one k hk,
      Real.div_rpow hp_pos.le (by norm_num),
      show (2 : ℝ) ^ (-α) = 1 / (2 : ℝ) ^ α by rw [Real.rpow_neg (by norm_num), one_div]] at hs
  have hsum_shell : ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u) =
      μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α := by
    have hmul : (p : ℝ) ^ α / (2 : ℝ) ^ α / μ *
        ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u) =
        ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by
      have : 1 - 1 / (2 : ℝ) ^ α = ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by field_simp [h2a_pos.ne']
      linarith
    calc _ = (μ * (2 : ℝ) ^ α / (p : ℝ) ^ α) *
          ((p : ℝ) ^ α / (2 : ℝ) ^ α / μ *
            ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u)) := by
            field_simp [h2a_pos.ne', hμ.ne', hpa_pos.ne']
      _ = (μ * (2 : ℝ) ^ α / (p : ℝ) ^ α) * (((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α) := by rw [hmul]
      _ = μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α := by field_simp [h2a_pos.ne', hpa_pos.ne']
  refine ⟨hnn, ?_⟩
  unfold s1PullbackTau
  rw [← Finset.sum_div, hsum_shell, div_self hm1_pos.ne']

/-! ## 3. Exact Multiplicative Convolution Factorisation & Young Ceilings -/

/-- **Exact Multiplicative Convolution Factorisation (`0` Axioms, Every Odd Prime `p ≥ 3`).** -/
theorem sigma_eq_geomKernel_mul_conv_tau {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hμ : 0 < μ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) :
    ∀ u ∈ coprimeModP p k,
      σ k u = ∑ j ∈ Finset.range (twoOrderP p k),
        geomKernelP p k α j * s1PullbackTau p k c α μ σ (div2PowP p k j u) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
  set q : ℝ := (2 : ℝ) ^ (-α)
  set τ : ℕ → ℝ := s1PullbackTau p k c α μ σ
  have hrec : ∀ u ∈ coprimeModP p k, σ k u = q * σ k (div2ModP p k u) + (1 - q) * τ u := fun u hu => by
    have h1 := heq u hu
    have hc_eq : ((p : ℝ) / 2) ^ α / μ = (1 - q) / (μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α) := by
      dsimp [q]
      rw [Real.div_rpow hp_pos.le (by norm_num), Real.rpow_neg (by norm_num)]
      field_simp [h2a_pos.ne', hμ.ne', hpa_pos.ne', (sub_pos.mpr h2a_gt1).ne']
    rw [hc_eq] at h1
    dsimp [τ, s1PullbackTau, q] at h1 ⊢
    rw [div_mul_eq_mul_div, mul_div_assoc] at h1
    linarith
  have hiter : ∀ n : ℕ, ∀ u ∈ coprimeModP p k,
      σ k u = q ^ n * σ k (div2PowP p k n u) +
        (1 - q) * ∑ j ∈ Finset.range n, q ^ j * τ (div2PowP p k j u) := fun n => by
    induction n with
    | zero => intro u hu; simp [div2PowP_zero hp hu]
    | succ n ih =>
        intro u hu
        rw [ih u hu]
        have hmem_n : div2PowP p k n u ∈ coprimeModP p k := div2PowP_mem hp hp_odd hk hu
        rw [hrec (div2PowP p k n u) hmem_n,
            show div2ModP p k (div2PowP p k n u) = div2PowP p k (n + 1) u by
              rw [← div2PowP_one, div2PowP_add, add_comm],
            Finset.sum_range_succ, pow_succ]
        ring
  intro u hu
  set L := twoOrderP p k
  have hL : 1 ≤ L := twoOrderP_pos hp hp_odd hk
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have h1qL : 1 - q ^ L ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq_pos.le hq_lt1 (by omega))).ne'
  have hL_eq := hiter L u hu
  rw [div2PowP_twoOrderP hp hp_odd hk hu] at hL_eq
  have hsolve : σ k u = ((1 - q) / (1 - q ^ L)) *
      ∑ j ∈ Finset.range L, q ^ j * τ (div2PowP p k j u) := by
    have : (1 - q ^ L) * σ k u = (1 - q) * ∑ j ∈ Finset.range L, q ^ j * τ (div2PowP p k j u) := by
      linarith
    rw [div_mul_eq_mul_div, eq_div_iff h1qL]; linarith
  rw [hsolve, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold geomKernelP
  rw [rpow_neg_mul_eq_pow, rpow_neg_mul_eq_pow]
  change (1 - q) / (1 - q ^ L) * (q ^ j * τ (div2PowP p k j u)) =
    (1 - q) / (1 - q ^ L) * q ^ j * τ (div2PowP p k j u)
  ring

private lemma geomTranslateP_sum_f {p k : ℕ} {α : ℝ} {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    {v : ℕ} (hv : v ∈ coprimeModP p k) :
    ∑ u ∈ coprimeModP p k, f (geomTranslateP p k α v u) =
      ∑ j ∈ Finset.range (twoOrderP p k), f (geomKernelP p k α j) := by
  set L := twoOrderP p k
  set orb := (Finset.range L).image (fun j => mul2PowP p k j v)
  have hsub : orb ⊆ coprimeModP p k := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    exact mul2PowP_mem hp hp_odd hk hv
  have huniq : ∀ j u, u ∈ coprimeModP p k → (div2PowP p k j u = v ↔ u = mul2PowP p k j v) :=
    fun j u hu => ⟨fun h => by
      have := congrArg (mul2PowP p k j) h
      rwa [mul2PowP_div2PowP hp hp_odd hu] at this,
      fun h => by rw [h]; exact div2PowP_mul2PowP hp hp_odd hv⟩
  have hval_orb : ∀ j ∈ Finset.range L,
      geomTranslateP p k α v (mul2PowP p k j v) = geomKernelP p k α j := fun j hj => by
    unfold geomTranslateP
    have hmem : mul2PowP p k j v ∈ coprimeModP p k := mul2PowP_mem hp hp_odd hk hv
    have hinj := mul2PowP_injOn_range_twoOrderP hp hp_odd hk hv
    calc ∑ i ∈ Finset.range L, (if div2PowP p k i (mul2PowP p k j v) = v then geomKernelP p k α i else 0)
        = ∑ i ∈ Finset.range L, (if i = j then geomKernelP p k α i else 0) :=
            Finset.sum_congr rfl fun i hi => by
              refine if_congr ⟨fun he => ?_, fun he => by subst he; exact div2PowP_mul2PowP hp hp_odd hv⟩ rfl rfl
              exact hinj hi hj ((huniq i _ hmem).mp he).symm
      _ = geomKernelP p k α j := by simp [hj]
  have hval_out : ∀ u ∈ coprimeModP p k \ orb, geomTranslateP p k α v u = 0 := fun u hu => by
    have ⟨hum, hnot⟩ := Finset.mem_sdiff.mp hu
    unfold geomTranslateP
    refine Finset.sum_eq_zero fun j hj => ?_
    refine ite_eq_right_iff.mpr fun heq => absurd ?_ hnot
    exact Finset.mem_image.mpr ⟨j, hj, ((huniq j u hum).mp heq).symm⟩
  have hsplit := Finset.sum_sdiff hsub (f := fun u => f (geomTranslateP p k α v u))
  have hzero : ∑ u ∈ coprimeModP p k \ orb, f (geomTranslateP p k α v u) = 0 :=
    Finset.sum_eq_zero fun u hu => by rw [hval_out u hu, hf0]
  rw [hzero, zero_add] at hsplit
  rw [← hsplit, Finset.sum_image (mul2PowP_injOn_range_twoOrderP hp hp_odd hk hv)]
  exact Finset.sum_congr rfl fun j hj => congrArg f (hval_orb j hj)

/-- **Young `ℓ^∞` Cylinder / Atom Cap (`0` Axioms, Every Odd Prime `p ≥ 3`).** -/
theorem sigma_le_geomKernel_zero {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) :
    ∀ u ∈ coprimeModP p k,
      σ k u ≤ (1 - (2 : ℝ) ^ (-α)) / (1 - (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α)) := by
  obtain ⟨hτ_nn, hτ_sum⟩ := s1PullbackTau_nonneg_and_sum_one hp hp_odd hc hα hμ hproj heq hk
  have hmax : ∀ v ∈ coprimeModP p k,
      s1PullbackTau p k c α μ σ v ≤ 1 := fun v hv => by
    calc s1PullbackTau p k c α μ σ v
        ≤ ∑ w ∈ coprimeModP p k, s1PullbackTau p k c α μ σ w :=
            Finset.single_le_sum (fun w hw => hτ_nn w hw) hv
      _ = 1 := hτ_sum
  intro u hu
  rw [sigma_eq_geomKernel_mul_conv_tau hp hp_odd hα hμ heq hk u hu]
  set M := (1 - (2 : ℝ) ^ (-α)) / (1 - (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α))
  calc ∑ j ∈ Finset.range (twoOrderP p k),
        geomKernelP p k α j * s1PullbackTau p k c α μ σ (div2PowP p k j u)
      ≤ ∑ j ∈ Finset.range (twoOrderP p k),
          M * s1PullbackTau p k c α μ σ (div2PowP p k j u) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (geomKernelP_le_zero hp hp_odd hk hα j)
              (hτ_nn _ (div2PowP_mem hp hp_odd hk hu))
    _ = M * ∑ j ∈ Finset.range (twoOrderP p k),
          s1PullbackTau p k c α μ σ (div2PowP p k j u) := by rw [← Finset.mul_sum]
    _ ≤ M * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (le_trans (geomKernelP_pos hp hp_odd hk hα 0).le
            (geomKernelP_le_zero hp hp_odd hk hα 0))
          have hinj : Set.InjOn (fun j => div2PowP p k j u) (Finset.range (twoOrderP p k)) := by
            intro i hi j hj hij
            have hstep := congrArg (mul2PowP p k (i + j)) hij
            have h1 : mul2PowP p k (i + j) (div2PowP p k i u) = mul2PowP p k j u := by
              unfold mul2PowP
              calc (2 ^ (i + j) * div2PowP p k i u) % p ^ k
                  = (2 ^ j * (2 ^ i * div2PowP p k i u)) % p ^ k := by rw [pow_add]; ring_nf
                _ = (2 ^ j * ((2 ^ i * div2PowP p k i u) % p ^ k)) % p ^ k := by rw [Nat.mul_mod_mod]
                _ = (2 ^ j * u) % p ^ k := by
                      rw [show (2 ^ i * div2PowP p k i u) % p ^ k = mul2PowP p k i (div2PowP p k i u) from rfl,
                          mul2PowP_div2PowP hp hp_odd hu]
            have h2 : mul2PowP p k (i + j) (div2PowP p k j u) = mul2PowP p k i u := by
              unfold mul2PowP
              calc (2 ^ (i + j) * div2PowP p k j u) % p ^ k
                  = (2 ^ i * (2 ^ j * div2PowP p k j u)) % p ^ k := by rw [pow_add]; ring_nf
                _ = (2 ^ i * ((2 ^ j * div2PowP p k j u) % p ^ k)) % p ^ k := by rw [Nat.mul_mod_mod]
                _ = (2 ^ i * u) % p ^ k := by
                      rw [show (2 ^ j * div2PowP p k j u) % p ^ k = mul2PowP p k j (div2PowP p k j u) from rfl,
                          mul2PowP_div2PowP hp hp_odd hu]
            rw [h1, h2] at hstep
            exact mul2PowP_injOn_range_twoOrderP hp hp_odd hk hu hi hj hstep.symm
          calc ∑ j ∈ Finset.range (twoOrderP p k), s1PullbackTau p k c α μ σ (div2PowP p k j u)
              = ∑ v ∈ (Finset.range (twoOrderP p k)).image (fun j => div2PowP p k j u),
                  s1PullbackTau p k c α μ σ v := (Finset.sum_image hinj).symm
            _ ≤ ∑ v ∈ coprimeModP p k, s1PullbackTau p k c α μ σ v := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v hv _ => hτ_nn v hv)
                  intro v hv
                  rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
                  exact div2PowP_mem hp hp_odd hk hu
            _ = 1 := hτ_sum
    _ = M := mul_one M

/-- **General Young `ℓ^q` Non-Concentration Ceiling (`q ≥ 1`, `0` Axioms).** -/
theorem sigma_lq_sum_le_geomKernel_lq {p k : ℕ} {c : ℤ} {α μ q : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hq : 1 ≤ q) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) :
    ∑ u ∈ coprimeModP p k, (σ k u) ^ q ≤
      ∑ j ∈ Finset.range (twoOrderP p k), (geomKernelP p k α j) ^ q := by
  obtain ⟨hτ_nn, hτ_sum⟩ := s1PullbackTau_nonneg_and_sum_one hp hp_odd hc hα hμ hproj heq hk
  have hconv_u : ∀ u ∈ coprimeModP p k,
      σ k u = ∑ v ∈ coprimeModP p k, s1PullbackTau p k c α μ σ v * geomTranslateP p k α v u := by
    intro u hu
    rw [sigma_eq_geomKernel_mul_conv_tau hp hp_odd hα hμ heq hk u hu]
    unfold geomTranslateP
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmem : div2PowP p k j u ∈ coprimeModP p k := div2PowP_mem hp hp_odd hk hu
    simp_rw [mul_ite, mul_zero]; simp [hmem, mul_comm]
  have hjensen : ∀ u ∈ coprimeModP p k,
      (σ k u) ^ q ≤ ∑ v ∈ coprimeModP p k,
        s1PullbackTau p k c α μ σ v * (geomTranslateP p k α v u) ^ q := fun u hu => by
    rw [hconv_u u hu]
    have hγ_nn : ∀ v ∈ coprimeModP p k, geomTranslateP p k α v u ∈ Set.Ici (0 : ℝ) :=
      fun v _ => by
        show 0 ≤ geomTranslateP p k α v u
        unfold geomTranslateP
        refine Finset.sum_nonneg fun j _ => ?_
        split_ifs
        · exact (geomKernelP_pos hp hp_odd hk hα j).le
        · exact le_rfl
    simpa [smul_eq_mul] using
      (convexOn_rpow hq).map_sum_le hτ_nn hτ_sum hγ_nn
  calc ∑ u ∈ coprimeModP p k, (σ k u) ^ q
      ≤ ∑ u ∈ coprimeModP p k, ∑ v ∈ coprimeModP p k,
          s1PullbackTau p k c α μ σ v * (geomTranslateP p k α v u) ^ q :=
          Finset.sum_le_sum hjensen
    _ = ∑ v ∈ coprimeModP p k, s1PullbackTau p k c α μ σ v *
          ∑ u ∈ coprimeModP p k, (geomTranslateP p k α v u) ^ q := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum ..).symm
    _ = ∑ v ∈ coprimeModP p k, s1PullbackTau p k c α μ σ v *
          ∑ j ∈ Finset.range (twoOrderP p k), (geomKernelP p k α j) ^ q := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [geomTranslateP_sum_f (f := fun x : ℝ => x ^ q)
            (Real.zero_rpow (by linarith)) hp hp_odd hk hv]
    _ = ∑ j ∈ Finset.range (twoOrderP p k), (geomKernelP p k α j) ^ q := by
          rw [← Finset.sum_mul, hτ_sum, one_mul]

/-- **Closed-Form Rényi-2 Collision Ceiling (`0` Axioms, Every Odd Prime `p ≥ 3`).** -/
theorem sigma_l2_sum_le_closed_form {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) :
    ∑ u ∈ coprimeModP p k, (σ k u) ^ 2 ≤
      ((1 - (2 : ℝ) ^ (-α)) / (1 + (2 : ℝ) ^ (-α))) *
        ((1 + (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α)) / (1 - (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α))) := by
  have h := sigma_lq_sum_le_geomKernel_lq (q := 2) hp hp_odd hc hα hμ (by norm_num) hproj heq hk
  simp_rw [Real.rpow_two] at h
  exact h.trans_eq (geomKernelP_l2_eq_closed_form hp hp_odd hk hα)

/-- **Shannon Entropy Lower Floor (`0` Axioms, valid even when `σ ⊥ Haar`).** -/
theorem shannonEntropy_ge_geomKernel_entropy {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (twoOrderP p k), Real.negMulLog (geomKernelP p k α j) ≤
      shannonEntropy (coprimeModP p k) (σ k) := by
  obtain ⟨hτ_nn, hτ_sum⟩ := s1PullbackTau_nonneg_and_sum_one hp hp_odd hc hα hμ hproj heq hk
  have hconv_u : ∀ u ∈ coprimeModP p k,
      σ k u = ∑ v ∈ coprimeModP p k, s1PullbackTau p k c α μ σ v * geomTranslateP p k α v u := by
    intro u hu
    rw [sigma_eq_geomKernel_mul_conv_tau hp hp_odd hα hμ heq hk u hu]
    unfold geomTranslateP
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmem : div2PowP p k j u ∈ coprimeModP p k := div2PowP_mem hp hp_odd hk hu
    simp_rw [mul_ite, mul_zero]; simp [hmem, mul_comm]
  have hjensen : ∀ u ∈ coprimeModP p k,
      ∑ v ∈ coprimeModP p k, s1PullbackTau p k c α μ σ v *
        Real.negMulLog (geomTranslateP p k α v u) ≤ Real.negMulLog (σ k u) := fun u hu => by
    rw [hconv_u u hu]
    have hγ_nn : ∀ v ∈ coprimeModP p k, geomTranslateP p k α v u ∈ Set.Ici (0 : ℝ) :=
      fun v _ => by
        show 0 ≤ geomTranslateP p k α v u
        unfold geomTranslateP
        refine Finset.sum_nonneg fun j _ => ?_
        split_ifs
        · exact (geomKernelP_pos hp hp_odd hk hα j).le
        · exact le_rfl
    simpa [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum hτ_nn hτ_sum hγ_nn
  unfold shannonEntropy
  calc ∑ j ∈ Finset.range (twoOrderP p k), Real.negMulLog (geomKernelP p k α j)
      = ∑ v ∈ coprimeModP p k, s1PullbackTau p k c α μ σ v *
          ∑ j ∈ Finset.range (twoOrderP p k), Real.negMulLog (geomKernelP p k α j) := by
          rw [← Finset.sum_mul, hτ_sum, one_mul]
    _ = ∑ v ∈ coprimeModP p k, s1PullbackTau p k c α μ σ v *
          ∑ u ∈ coprimeModP p k, Real.negMulLog (geomTranslateP p k α v u) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [geomTranslateP_sum_f (f := Real.negMulLog) Real.negMulLog_zero hp hp_odd hk hv]
    _ = ∑ u ∈ coprimeModP p k, ∑ v ∈ coprimeModP p k,
          s1PullbackTau p k c α μ σ v * Real.negMulLog (geomTranslateP p k α v u) := by
          calc _ = ∑ v ∈ coprimeModP p k, ∑ u ∈ coprimeModP p k,
                    s1PullbackTau p k c α μ σ v * Real.negMulLog (geomTranslateP p k α v u) :=
                  Finset.sum_congr rfl fun v _ => Finset.mul_sum ..
            _ = _ := Finset.sum_comm
    _ ≤ ∑ u ∈ coprimeModP p k, Real.negMulLog (σ k u) := Finset.sum_le_sum hjensen

/-- **Exact Convolution Entropy Gain (`H(σ_k) - H(τ_k) = JS_k / (1 - 2^{-α}) ≥ 0`).** -/
theorem shannonEntropy_sub_tau_eq_weightedJS_div {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hμ : 0 < μ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) :
    let w₀ : ℝ := (2 : ℝ) ^ (-α)
    let w₁ : ℝ := 1 - w₀
    let P₀ : ℕ → ℝ := fun u => σ k (div2ModP p k u)
    let P₁ : ℕ → ℝ := s1PullbackTau p k c α μ σ
    shannonEntropy (coprimeModP p k) (σ k) - shannonEntropy (coprimeModP p k) P₁ =
      weightedJS (coprimeModP p k) w₀ w₁ P₀ P₁ / w₁ := by
  intro w₀ w₁ P₀ P₁
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
  have hw1_pos : 0 < w₁ := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hmix : ∀ u ∈ coprimeModP p k, w₀ * P₀ u + w₁ * P₁ u = σ k u := fun u hu => by
    have h1 := heq u hu
    have hc_eq : ((p : ℝ) / 2) ^ α / μ = w₁ / (μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α) := by
      dsimp [w₁, w₀]
      rw [Real.div_rpow hp_pos.le (by norm_num), Real.rpow_neg (by norm_num)]
      field_simp [h2a_pos.ne', hμ.ne', hpa_pos.ne', (sub_pos.mpr h2a_gt1).ne']
    rw [hc_eq] at h1
    dsimp [P₀, P₁, s1PullbackTau, w₀] at h1 ⊢
    rw [div_mul_eq_mul_div, mul_div_assoc] at h1; linarith
  have hH_P0 : shannonEntropy (coprimeModP p k) P₀ = shannonEntropy (coprimeModP p k) (σ k) := by
    unfold shannonEntropy
    simpa [div2PowP_one] using sum_div2PowP_eq (p := p) (k := k) (j := 1)
      (f := fun v => Real.negMulLog (σ k v)) hp hp_odd hk
  have hH_mix : shannonEntropy (coprimeModP p k) (fun u => w₀ * P₀ u + w₁ * P₁ u) =
      shannonEntropy (coprimeModP p k) (σ k) :=
    Finset.sum_congr rfl fun u hu => congrArg Real.negMulLog (hmix u hu)
  unfold weightedJS
  rw [hH_mix, hH_P0]
  field_simp [hw1_pos.ne']; dsimp [w₁]; ring

/-- **Exact Level-to-Level Shannon Entropy Increment Identity (`0` Axioms).** -/
theorem shannonEntropy_step_identity {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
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
    let P₁ : ℕ → ℝ := s1PullbackTau p k c α μ σ
    let S₁c := coprimeModP p (k + 1) \ oddChildLevel2Shell p c k
    let P₁c : ℕ → ℝ := fun r => σ (k + 1) r / (1 - m₁)
    shannonEntropy (coprimeModP p (k + 1)) (σ (k + 1)) -
        shannonEntropy (coprimeModP p k) (σ k) =
      (Real.negMulLog m₁ + Real.negMulLog (1 - m₁)) -
        m₁ * (weightedJS (coprimeModP p k) w₀ w₁ P₀ P₁ / w₁) +
        (1 - m₁) * (shannonEntropy S₁c P₁c - shannonEntropy (coprimeModP p k) (σ k)) := by
  intro m₁ w₀ w₁ P₀ P₁ S₁c P₁c
  obtain ⟨hm1_pos, hm1_lt1, hkl⟩ :=
    twoMapEigenmeasure_haarKL_recurrence_eq hp hp_odd hc hα hμ hμ_le hproj heq hk
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1m1_pos : (0 : ℝ) < 1 - m₁ := sub_pos.mpr hm1_lt1
  have hcard_k : (0 : ℝ) < ((coprimeModP p k).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hk).card_pos
  have hcard_k1 : ((coprimeModP p (k + 1)).card : ℝ) = (p : ℝ) * ((coprimeModP p k).card : ℝ) := by
    have h1 := card_coprimeModP_eq_totient hp (by omega : 1 ≤ k + 1)
    have h2 := card_coprimeModP_eq_totient hp hk
    have h3 : Nat.totient (p ^ (k + 1)) = p * Nat.totient (p ^ k) := by
      rw [Nat.totient_prime_pow hp (by omega : 0 < k + 1),
          Nat.totient_prime_pow hp (by omega : 0 < k),
          show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']; ring
    exact_mod_cast (h1.trans (h3.trans (congrArg (p * ·) h2.symm)))
  have hcard_S1c : (S₁c.card : ℝ) = ((p : ℝ) - 1) * ((coprimeModP p k).card : ℝ) := by
    have h1 : S₁c.card = (p - 1) * (coprimeModP p k).card :=
      card_sdiff_oddChildLevel2Shell_eq hp hp_odd hc hk
    rw [h1, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  unfold haarKL condHaarKL bernoulliKL at hkl
  unfold Real.negMulLog
  rw [hcard_k1, hcard_S1c,
      Real.log_mul hp_pos.ne' hcard_k.ne',
      Real.log_mul hp1_pos.ne' hcard_k.ne',
      Real.log_div hm1_pos.ne' (by positivity),
      Real.log_div h1m1_pos.ne' (by
        have : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp_pos.ne']
        rw [this]; positivity),
      show 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) by field_simp [hp_pos.ne'],
      Real.log_div (by norm_num) hp_pos.ne', Real.log_one,
      Real.log_div hp1_pos.ne' hp_pos.ne'] at hkl
  change shannonEntropy (coprimeModP p (k + 1)) (σ (k + 1)) -
      shannonEntropy (coprimeModP p k) (σ k) = _
  dsimp only [m₁, w₀, w₁, P₀, P₁, S₁c, P₁c] at hkl ⊢
  rw [show s1PullbackTau p k c α μ σ =
    fun u => σ (k + 1) (oddChildModP p c (k + 1) u) / (μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α) from rfl]
  linarith [hkl]

/-- **Unconditional `p = 3, α = 1` Level-1 `[1/3, 2/3]` Sandwich (`0` Axioms, All `μ > 0`).** -/
theorem p3_alpha1_level1_sandwich {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem 3 σ)
    (heq : ∀ u ∈ coprimeModP 3 1,
      ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ 2 (oddChildModP 3 c 2 u) +
        (2 : ℝ) ^ (-(1 : ℝ)) * σ 1 (div2ModP 3 1 u) = σ 1 u) :
    ∀ u ∈ coprimeModP 3 1, (1 / 3 : ℝ) ≤ σ 1 u ∧ σ 1 u ≤ 2 / 3 := by
  have hord : twoOrderP 3 1 = 2 := by
    unfold twoOrderP
    have hdvd : orderOf (2 : ZMod (3 ^ 1)) ∣ 2 :=
      orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod (3 ^ 1)) ^ 2 = 1)
    have hpos : 0 < orderOf (2 : ZMod (3 ^ 1)) :=
      Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hne1 : orderOf (2 : ZMod (3 ^ 1)) ≠ 1 := by
      intro h1; have := pow_orderOf_eq_one (2 : ZMod (3 ^ 1)); rw [h1, pow_one] at this; revert this; decide
    have hle2 : orderOf (2 : ZMod (3 ^ 1)) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hub : ∀ u ∈ coprimeModP 3 1, σ 1 u ≤ 2 / 3 := fun u hu => by
    have h := sigma_le_geomKernel_zero (p := 3) (k := 1) (c := c) (α := 1) (μ := μ)
      (by decide) (by decide) hc (by norm_num) hμ hproj heq le_rfl u hu
    rw [hord] at h; norm_num at h; exact h
  have hR1 : coprimeModP 3 1 = {1, 2} := by decide
  have hsum : σ 1 1 + σ 1 2 = 1 := by
    have hs := hproj.sum_one 1 le_rfl
    rw [hR1, Finset.sum_pair (by decide)] at hs; exact hs
  intro u hu
  refine ⟨?_, hub u hu⟩
  rw [hR1] at hu
  rcases Finset.mem_insert.mp hu with rfl | hu2
  · linarith [hub 2 (by rw [hR1]; simp), hsum]
  · rw [Finset.mem_singleton.mp hu2]
    linarith [hub 1 (by rw [hR1]; simp), hsum]

end

end CollatzAnalytic.KrasikovMultiplicativeConvolutionBase

/- APAF Bioinformatics | KrasikovMultiplicativeConvolutionBase.lean | Approved | 2026-12-24 -/
