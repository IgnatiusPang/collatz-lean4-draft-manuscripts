/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Cold-Sublevel Markov/Legendre Bounds & Cold-Tree Branching (`SB #704` Base)

Unconditional, non-closing Side-A foundations (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib with zero
legacy `#613`/`#614`/`#689` hub imports and zero cross-file private helper clones):

1. **Cold sublevel, spectrum, local dimension, and negative-moment average:**
   - `coldSublevel H p M γ := { u | H u ≤ p ^ (-((γ - 1) * M)) }`, `coldCount`, `coldSpectrum`,
     `localDimAt`, `dMax`, `negMomentAvg`, and `legendreUpper`.
2. **Exact `Pattern #8` extinction equivalence:**
   - `coldSublevel_eq_empty_iff` and `coldSublevel_eq_empty_iff_dMax_lt`.
3. **Exact negative-moment Markov & log-Legendre inequalities:**
   - `coldCount_mul_rpow_le_sum_neg_rpow`, `coldCount_div_card_le_negMomentAvg`
     (with exact exponent `-((γ - 1) * q * M)`), `coldSpectrum_le_legendreUpper`, and
     `coldSpectrum_le_legendreInf`.
4. **Exact cold-tree branching decomposition & subcritical extinction bounds:**
   - `coldBranching_card_eq`, `coldBranching_card_eq_cond_mul`,
     `coldBranching_subcritical_lt`, and `coldBranching_multistep_le`.
-/

namespace CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore

noncomputable section

open scoped BigOperators Classical

/-! ## 1. Cold Sublevel, Spectrum, Local Dimension, and Negative Moments -/

/-- Cold sublevel set `{ u ∈ univ | H u ≤ p ^ (-((γ - 1) * M)) }`. -/
def coldSublevel {α : Type*} [Fintype α] (H : α → ℝ) (p M : ℕ) (γ : ℝ) : Finset α :=
  Finset.univ.filter fun u => H u ≤ (p : ℝ) ^ (-((γ - 1) * (M : ℝ)))

/-- Cardinality of `coldSublevel H p M γ`. -/
def coldCount {α : Type*} [Fintype α] (H : α → ℝ) (p M : ℕ) (γ : ℝ) : ℕ :=
  (coldSublevel H p M γ).card

/-- Finite-level multifractal cold-sublevel spectrum `log |S_M(γ)| / (M * log p)`. -/
def coldSpectrum {α : Type*} [Fintype α] (H : α → ℝ) (p M : ℕ) (γ : ℝ) : ℝ :=
  Real.log (coldCount H p M γ : ℝ) / ((M : ℝ) * Real.log (p : ℝ))

/-- Pointwise effective local dimension `1 - log (H u) / (M * log p)`. -/
def localDimAt {α : Type*} (H : α → ℝ) (p M : ℕ) (u : α) : ℝ :=
  1 - Real.log (H u) / ((M : ℝ) * Real.log (p : ℝ))

/-- Maximum effective local dimension `d_max(M) = max_{u} (1 - log (H u) / (M * log p))`. -/
def dMax {α : Type*} [Fintype α] (H : α → ℝ) (p M : ℕ) (hne : Nonempty α) : ℝ :=
  (Finset.univ.image (localDimAt H p M)).max' (by
    exact (Finset.univ_nonempty_iff.mpr hne).image _)

/-- Uniform average negative moment `|α|⁻¹ ∑_{u} H(u)^(-q)`. -/
def negMomentAvg {α : Type*} [Fintype α] (H : α → ℝ) (q : ℝ) : ℝ :=
  (∑ u : α, (H u) ^ (-q)) / (Fintype.card α : ℝ)

/-- Legendre upper-bound curve `1 - (γ - 1) * q + log (negMomentAvg H q) / (M * log p)`. -/
def legendreUpper {α : Type*} [Fintype α] (H : α → ℝ) (p M : ℕ) (γ q : ℝ) : ℝ :=
  1 - (γ - 1) * q + Real.log (negMomentAvg H q) / ((M : ℝ) * Real.log (p : ℝ))

/-- Optimised negative-moment Legendre envelope `inf_{q ≥ 0} legendreUpper H p M γ q`. -/
def legendreInf {α : Type*} [Fintype α] (H : α → ℝ) (p M : ℕ) (γ : ℝ) : ℝ :=
  sInf (legendreUpper H p M γ '' Set.Ici (0 : ℝ))

/-- Membership characterisation for `coldSublevel`. -/
@[simp]
lemma mem_coldSublevel_iff {α : Type*} [Fintype α] (H : α → ℝ) (p M : ℕ) (γ : ℝ) (u : α) :
    u ∈ coldSublevel H p M γ ↔ H u ≤ (p : ℝ) ^ (-((γ - 1) * (M : ℝ))) := by
  simp [coldSublevel]

/-- Antitonicity of `coldSublevel` in the threshold exponent `γ`. -/
lemma coldSublevel_subset_of_le {α : Type*} [Fintype α] (H : α → ℝ) {p M : ℕ}
    (hp : 1 ≤ p) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    coldSublevel H p M γ₂ ⊆ coldSublevel H p M γ₁ := by
  intro u hu
  rw [mem_coldSublevel_iff] at hu ⊢
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hexp : -((γ₂ - 1) * (M : ℝ)) ≤ -((γ₁ - 1) * (M : ℝ)) := by
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  exact le_trans hu (Real.rpow_le_rpow_of_exponent_le hp1 hexp)

/-- Equivalence between cold-sublevel membership and `γ ≤ localDimAt H p M u`. -/
lemma mem_coldSublevel_iff_le_localDimAt {α : Type*} [Fintype α] (H : α → ℝ)
    {p M : ℕ} (hp : 1 < p) (hM : 0 < M) (hH : ∀ u, 0 < H u) (γ : ℝ) (u : α) :
    u ∈ coldSublevel H p M γ ↔ γ ≤ localDimAt H p M u := by
  rw [mem_coldSublevel_iff]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hp)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hden : 0 < (M : ℝ) * Real.log (p : ℝ) := mul_pos hMr hlogp
  have hrpow_pos : 0 < (p : ℝ) ^ (-((γ - 1) * (M : ℝ))) := Real.rpow_pos_of_pos hp_pos _
  rw [← Real.log_le_log_iff (hH u) hrpow_pos, Real.log_rpow hp_pos]
  unfold localDimAt
  rw [le_sub_iff_add_le]
  constructor
  · intro h
    have h' : (γ - 1) * ((M : ℝ) * Real.log (p : ℝ)) ≤ -Real.log (H u) := by linarith
    have hd : γ - 1 ≤ -Real.log (H u) / ((M : ℝ) * Real.log (p : ℝ)) :=
      (le_div_iff₀ hden).mpr h'
    rw [neg_div] at hd
    linarith
  · intro h
    have hd : γ - 1 ≤ -Real.log (H u) / ((M : ℝ) * Real.log (p : ℝ)) := by
      rw [neg_div]; linarith
    have h' : (γ - 1) * ((M : ℝ) * Real.log (p : ℝ)) ≤ -Real.log (H u) :=
      (le_div_iff₀ hden).mp hd
    linarith

/-! ## 2. Exact `Pattern #8` Extinction Equivalence -/

/-- Unconditional extinction equivalence: `S_M(γ) = ∅ ↔ ∀ u, p^(-((γ - 1) * M)) < H u`. -/
theorem coldSublevel_eq_empty_iff {α : Type*} [Fintype α] (H : α → ℝ) (p M : ℕ) (γ : ℝ) :
    coldSublevel H p M γ = ∅ ↔ ∀ u : α, (p : ℝ) ^ (-((γ - 1) * (M : ℝ))) < H u := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun u => by simp [mem_coldSublevel_iff, not_le]

/-- Cardinality-zero form of `coldSublevel_eq_empty_iff`. -/
theorem coldCount_eq_zero_iff {α : Type*} [Fintype α] (H : α → ℝ) (p M : ℕ) (γ : ℝ) :
    coldCount H p M γ = 0 ↔ ∀ u : α, (p : ℝ) ^ (-((γ - 1) * (M : ℝ))) < H u := by
  unfold coldCount
  rw [Finset.card_eq_zero, coldSublevel_eq_empty_iff]

/-- Exact `Pattern #8` equivalence between cold-sublevel extinction and `d_max(M) < γ`. -/
theorem coldSublevel_eq_empty_iff_dMax_lt {α : Type*} [Fintype α] (H : α → ℝ)
    {p M : ℕ} (hp : 1 < p) (hM : 0 < M) (hH : ∀ u, 0 < H u) (hne : Nonempty α) (γ : ℝ) :
    coldSublevel H p M γ = ∅ ↔ dMax H p M hne < γ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    unfold dMax
    rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
    have hnu := h u
    rw [mem_coldSublevel_iff_le_localDimAt H hp hM hH] at hnu
    exact lt_of_not_ge hnu
  · intro hlt u hu
    rw [mem_coldSublevel_iff_le_localDimAt H hp hM hH] at hu
    have hle : localDimAt H p M u ≤ dMax H p M hne := by
      unfold dMax
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    linarith

/-- Positivity of `dMax` witness: `u` attains `dMax` whenever `α` is non-empty. -/
theorem exists_eq_dMax {α : Type*} [Fintype α] (H : α → ℝ) (p M : ℕ) (hne : Nonempty α) :
    ∃ u : α, localDimAt H p M u = dMax H p M hne := by
  have hmem : dMax H p M hne ∈ Finset.univ.image (localDimAt H p M) :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
  exact ⟨u, hu⟩

/-- Lower bound helper: `localDimAt H p M u ≤ dMax H p M hne` for every `u`. -/
theorem localDimAt_le_dMax {α : Type*} [Fintype α] (H : α → ℝ) (p M : ℕ)
    (hne : Nonempty α) (u : α) :
    localDimAt H p M u ≤ dMax H p M hne := by
  unfold dMax
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))

/-! ## 3. Exact Negative-Moment Markov & Log-Legendre Inequalities -/

/-- Exact positivity of `negMomentAvg H q` whenever `α` is non-empty and `H > 0`. -/
theorem negMomentAvg_pos {α : Type*} [Fintype α] (H : α → ℝ)
    (hH : ∀ u, 0 < H u) (hne : Nonempty α) (q : ℝ) :
    0 < negMomentAvg H q := by
  unfold negMomentAvg
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hsum : 0 < ∑ u : α, (H u) ^ (-q) :=
    Finset.sum_pos (fun u _ => Real.rpow_pos_of_pos (hH u) (-q)) (Finset.univ_nonempty_iff.mpr hne)
  exact div_pos hsum hcard

/-- Exact finite-count negative-moment Markov inequality:
`|S_M(γ)| * p^((γ - 1) * q * M) ≤ ∑ u, H(u)^(-q)` for all `q ≥ 0`. -/
theorem coldCount_mul_rpow_le_sum_neg_rpow {α : Type*} [Fintype α] (H : α → ℝ)
    {p M : ℕ} (hp : 1 ≤ p) (hH : ∀ u, 0 < H u) (γ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (coldCount H p M γ : ℝ) * (p : ℝ) ^ ((γ - 1) * q * (M : ℝ)) ≤
      ∑ u : α, (H u) ^ (-q) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
  let t : ℝ := (p : ℝ) ^ (-((γ - 1) * (M : ℝ)))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hp_pos _
  have ht_pow : t ^ (-q) = (p : ℝ) ^ ((γ - 1) * q * (M : ℝ)) := by
    change ((p : ℝ) ^ (-((γ - 1) * (M : ℝ)))) ^ (-q) = _
    rw [← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have hterm : ∀ u ∈ coldSublevel H p M γ, t ^ (-q) ≤ (H u) ^ (-q) := by
    intro u hu
    rw [mem_coldSublevel_iff] at hu
    have hinv : t⁻¹ ≤ (H u)⁻¹ := inv_anti₀ (hH u) hu
    have h1 : (t⁻¹) ^ q ≤ ((H u)⁻¹) ^ q := Real.rpow_le_rpow (inv_pos.mpr ht_pos).le hinv hq
    rwa [Real.inv_rpow ht_pos.le, Real.inv_rpow (hH u).le,
         ← Real.rpow_neg ht_pos.le, ← Real.rpow_neg (hH u).le] at h1
  calc (coldCount H p M γ : ℝ) * (p : ℝ) ^ ((γ - 1) * q * (M : ℝ))
      = ∑ _u ∈ coldSublevel H p M γ, t ^ (-q) := by
          rw [Finset.sum_const, nsmul_eq_mul, ht_pow]; rfl
    _ ≤ ∑ u ∈ coldSublevel H p M γ, (H u) ^ (-q) := Finset.sum_le_sum hterm
    _ ≤ ∑ u : α, (H u) ^ (-q) :=
          Finset.sum_le_univ_sum_of_nonneg fun u => (Real.rpow_pos_of_pos (hH u) (-q)).le

/-- Exact negative-moment Markov density inequality:
`|S_M(γ)| / |α| ≤ p^(-((γ - 1) * q * M)) * negMomentAvg H q` for all `q ≥ 0`.
Note the negative sign in the exponent: since `H u ≤ p^(-((γ - 1) * M))` implies
`H(u)^(-q) ≥ p^(+((γ - 1) * q * M))`, dividing both sides by `p^((γ - 1) * q * M)` yields
`p^(-((γ - 1) * q * M))`. -/
theorem coldCount_div_card_le_negMomentAvg {α : Type*} [Fintype α] (H : α → ℝ)
    {p M : ℕ} (hp : 1 ≤ p) (hH : ∀ u, 0 < H u) (hne : Nonempty α) (γ : ℝ)
    {q : ℝ} (hq : 0 ≤ q) :
    (coldCount H p M γ : ℝ) / (Fintype.card α : ℝ) ≤
      (p : ℝ) ^ (-((γ - 1) * q * (M : ℝ))) * negMomentAvg H q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hrpos : 0 < (p : ℝ) ^ ((γ - 1) * q * (M : ℝ)) := Real.rpow_pos_of_pos hp_pos _
  have hmul := coldCount_mul_rpow_le_sum_neg_rpow (M := M) H hp hH γ hq
  have hdiv : (coldCount H p M γ : ℝ) / (Fintype.card α : ℝ) ≤
      negMomentAvg H q / (p : ℝ) ^ ((γ - 1) * q * (M : ℝ)) := by
    unfold negMomentAvg
    rw [div_div, div_le_div_iff₀ hcard (mul_pos hcard hrpos)]
    linarith [mul_le_mul_of_nonneg_right hmul hcard.le]
  calc (coldCount H p M γ : ℝ) / (Fintype.card α : ℝ)
      ≤ negMomentAvg H q / (p : ℝ) ^ ((γ - 1) * q * (M : ℝ)) := hdiv
    _ = (p : ℝ) ^ (-((γ - 1) * q * (M : ℝ))) * negMomentAvg H q := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, mul_comm]

/-- Exact log-Legendre upper bound with exact cardinality term `log |α| / (M * log p)`. -/
theorem coldSpectrum_le_exact_legendre {α : Type*} [Fintype α] (H : α → ℝ)
    {p M : ℕ} (hp : 1 < p) (hM : 0 < M) (hH : ∀ u, 0 < H u) (hne : Nonempty α)
    (γ : ℝ) (hpos : 1 ≤ coldCount H p M γ) {q : ℝ} (hq : 0 ≤ q) :
    coldSpectrum H p M γ ≤
      Real.log (Fintype.card α : ℝ) / ((M : ℝ) * Real.log (p : ℝ)) -
        (γ - 1) * q + Real.log (negMomentAvg H q) / ((M : ℝ) * Real.log (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hp)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hden : 0 < (M : ℝ) * Real.log (p : ℝ) := mul_pos hMr hlogp
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hc_pos : (0 : ℝ) < (coldCount H p M γ : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hpos)
  have havg_pos : 0 < negMomentAvg H q := negMomentAvg_pos H hH hne q
  have hmk := coldCount_div_card_le_negMomentAvg (M := M) H hp.le hH hne γ hq
  have hrpos : 0 < (p : ℝ) ^ (-((γ - 1) * q * (M : ℝ))) * negMomentAvg H q :=
    mul_pos (Real.rpow_pos_of_pos hp_pos _) havg_pos
  have hlog := (Real.log_le_log_iff (div_pos hc_pos hcard_pos) hrpos).mpr hmk
  rw [Real.log_div hc_pos.ne' hcard_pos.ne',
      Real.log_mul (Real.rpow_pos_of_pos hp_pos _).ne' havg_pos.ne',
      Real.log_rpow hp_pos] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hden.le
  unfold coldSpectrum
  have hrew1 : (Real.log (coldCount H p M γ : ℝ) - Real.log (Fintype.card α : ℝ)) /
      ((M : ℝ) * Real.log (p : ℝ)) =
      Real.log (coldCount H p M γ : ℝ) / ((M : ℝ) * Real.log (p : ℝ)) -
      Real.log (Fintype.card α : ℝ) / ((M : ℝ) * Real.log (p : ℝ)) := sub_div _ _ _
  have hrew2 : (-((γ - 1) * q * (M : ℝ)) * Real.log (p : ℝ) + Real.log (negMomentAvg H q)) /
      ((M : ℝ) * Real.log (p : ℝ)) =
      -((γ - 1) * q) + Real.log (negMomentAvg H q) / ((M : ℝ) * Real.log (p : ℝ)) := by
    field_simp [hden.ne', hMr.ne', hlogp.ne']
  linarith

/-- Universal log-Legendre upper bound when `|α| ≤ p ^ M` (covering `φ(p^M)` and `p^M` trees):
`f_M(γ) ≤ 1 - (γ - 1) * q + log (negMomentAvg H q) / (M * log p)` for ALL `q ≥ 0`. -/
theorem coldSpectrum_le_legendreUpper {α : Type*} [Fintype α] (H : α → ℝ)
    {p M : ℕ} (hp : 1 < p) (hM : 0 < M) (hH : ∀ u, 0 < H u) (hne : Nonempty α)
    (hcard_le : Fintype.card α ≤ p ^ M) (γ : ℝ) (hpos : 1 ≤ coldCount H p M γ)
    {q : ℝ} (hq : 0 ≤ q) :
    coldSpectrum H p M γ ≤ legendreUpper H p M γ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hp)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hden : 0 < (M : ℝ) * Real.log (p : ℝ) := mul_pos hMr hlogp
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hle_real : (Fintype.card α : ℝ) ≤ (p : ℝ) ^ M := by exact_mod_cast hcard_le
  have hlog_card : Real.log (Fintype.card α : ℝ) ≤ (M : ℝ) * Real.log (p : ℝ) := by
    have := (Real.log_le_log_iff hcard_pos (pow_pos hp_pos M)).mpr hle_real
    rwa [Real.log_pow] at this
  have hlog_ratio : Real.log (Fintype.card α : ℝ) / ((M : ℝ) * Real.log (p : ℝ)) ≤ 1 :=
    (div_le_one hden).mpr hlog_card
  have hex := coldSpectrum_le_exact_legendre H hp hM hH hne γ hpos hq
  unfold legendreUpper
  linarith

/-- Infimum form: `f_M(γ) ≤ f_Leg(M, γ) = inf_{q ≥ 0} legendreUpper H p M γ q`. -/
theorem coldSpectrum_le_legendreInf {α : Type*} [Fintype α] (H : α → ℝ)
    {p M : ℕ} (hp : 1 < p) (hM : 0 < M) (hH : ∀ u, 0 < H u) (hne : Nonempty α)
    (hcard_le : Fintype.card α ≤ p ^ M) (γ : ℝ) (hpos : 1 ≤ coldCount H p M γ) :
    coldSpectrum H p M γ ≤ legendreInf H p M γ := by
  unfold legendreInf
  apply le_csInf
  · exact ⟨legendreUpper H p M γ 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact coldSpectrum_le_legendreUpper H hp hM hH hne hcard_le γ hpos hq

/-! ## 4. Exact Cold-Tree Branching Decomposition & Subcritical Extinction -/

/-- Cold children of a parent state `u₀` inside `S_next` under projection `proj : J → I`. -/
def coldChildren {I J : Type*} [DecidableEq I]
    (proj : J → I) (S_next : Finset J) (u₀ : I) : Finset J :=
  S_next.filter fun u => proj u = u₀

/-- Number of cold children of `u₀` inside `S_next`. -/
def coldChildrenCount {I J : Type*} [DecidableEq I]
    (proj : J → I) (S_next : Finset J) (u₀ : I) : ℕ :=
  (coldChildren proj S_next u₀).card

/-- Spontaneous births: elements of `S_next` whose parent is outside `S_prev`. -/
def spontaneousBirthsSet {I J : Type*} [DecidableEq I]
    (proj : J → I) (S_prev : Finset I) (S_next : Finset J) : Finset J :=
  S_next.filter fun u => proj u ∉ S_prev

/-- Number of spontaneous births from outside `S_prev` into `S_next`. -/
def spontaneousBirths {I J : Type*} [DecidableEq I]
    (proj : J → I) (S_prev : Finset I) (S_next : Finset J) : ℕ :=
  (spontaneousBirthsSet proj S_prev S_next).card

/-- Conditional branching factor `b_cond = (∑_{u₀ ∈ S_prev} c(u₀)) / |S_prev|`. -/
def condBranching {I J : Type*} [DecidableEq I]
    (proj : J → I) (S_prev : Finset I) (S_next : Finset J) : ℝ :=
  (∑ u₀ ∈ S_prev, (coldChildrenCount proj S_next u₀ : ℝ)) / (S_prev.card : ℝ)

/-- Exact cold-tree branching identity:
`|S_next| = (∑_{u₀ ∈ S_prev} coldChildrenCount u₀) + spontaneousBirths`. -/
theorem coldBranching_card_eq {I J : Type*} [DecidableEq I] [DecidableEq J]
    (proj : J → I) (S_prev : Finset I) (S_next : Finset J) :
    S_next.card =
      (∑ u₀ ∈ S_prev, coldChildrenCount proj S_next u₀) +
        spontaneousBirths proj S_prev S_next := by
  have hpart := Finset.card_filter_add_card_filter_not (s := S_next)
    (p := fun u => proj u ∈ S_prev)
  have hfib : (S_next.filter fun u => proj u ∈ S_prev).card =
      ∑ u₀ ∈ S_prev, coldChildrenCount proj S_next u₀ := by
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (s := S_next.filter fun u => proj u ∈ S_prev)
      (t := S_prev) (fun u hu => (Finset.mem_filter.mp hu).2)]
    refine Finset.sum_congr rfl fun u₀ hu₀ => ?_
    unfold coldChildrenCount coldChildren
    congr 1; ext u
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hu₀⟩, h2⟩⟩
  rw [hfib] at hpart
  exact hpart.symm

/-- When `spontaneousBirths = 0` and `S_prev` is non-empty, `|S_next| = b_cond * |S_prev|`. -/
theorem coldBranching_card_eq_cond_mul {I J : Type*} [DecidableEq I] [DecidableEq J]
    (proj : J → I) (S_prev : Finset I) (S_next : Finset J)
    (hprev : 0 < S_prev.card) (hzero : spontaneousBirths proj S_prev S_next = 0) :
    (S_next.card : ℝ) = condBranching proj S_prev S_next * (S_prev.card : ℝ) := by
  have hcard : S_next.card = ∑ u₀ ∈ S_prev, coldChildrenCount proj S_next u₀ := by
    have h := coldBranching_card_eq proj S_prev S_next; omega
  have hp_pos : (S_prev.card : ℝ) ≠ 0 := by exact_mod_cast hprev.ne'
  unfold condBranching
  rw [div_mul_cancel₀ _ hp_pos]
  exact_mod_cast hcard

/-- Subcritical 1-step contraction: `spontaneousBirths = 0` and `b_cond < 1` force strict
cardinality drop `|S_next| < |S_prev|`. -/
theorem coldBranching_subcritical_lt {I J : Type*} [DecidableEq I] [DecidableEq J]
    (proj : J → I) (S_prev : Finset I) (S_next : Finset J)
    (hprev : 0 < S_prev.card) (hzero : spontaneousBirths proj S_prev S_next = 0)
    (hsub : condBranching proj S_prev S_next < 1) :
    S_next.card < S_prev.card := by
  have heq := coldBranching_card_eq_cond_mul proj S_prev S_next hprev hzero
  have hp_pos : (0 : ℝ) < (S_prev.card : ℝ) := by exact_mod_cast hprev
  have hlt : (S_next.card : ℝ) < (S_prev.card : ℝ) := by nlinarith
  exact_mod_cast hlt

/-- Maximum-children cap: if every fibre `proj⁻¹(u₀)` has cardinality `≤ p`, then
`coldChildrenCount proj S_next u₀ ≤ p` and `condBranching ≤ p`. -/
theorem coldBranching_cond_le_of_fiber_le {I J : Type*} [Fintype J] [DecidableEq I]
    (proj : J → I) (S_prev : Finset I) (S_next : Finset J) (p : ℕ)
    (hfiber : ∀ u₀ ∈ S_prev, (Finset.univ.filter fun u : J => proj u = u₀).card ≤ p) :
    (∀ u₀ ∈ S_prev, coldChildrenCount proj S_next u₀ ≤ p) ∧
      condBranching proj S_prev S_next ≤ (p : ℝ) := by
  have hchild : ∀ u₀ ∈ S_prev, coldChildrenCount proj S_next u₀ ≤ p := fun u₀ hu₀ => by
    calc coldChildrenCount proj S_next u₀
        ≤ (Finset.univ.filter fun u : J => proj u = u₀).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ ≤ p := hfiber u₀ hu₀
  refine ⟨hchild, ?_⟩
  by_cases h0 : S_prev.card = 0
  · unfold condBranching; simp [h0]
  · have hpos : (0 : ℝ) < (S_prev.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    unfold condBranching
    rw [div_le_iff₀ hpos]
    calc ∑ u₀ ∈ S_prev, (coldChildrenCount proj S_next u₀ : ℝ)
        ≤ ∑ _u₀ ∈ S_prev, (p : ℝ) :=
          Finset.sum_le_sum fun u₀ hu₀ => by exact_mod_cast hchild u₀ hu₀
      _ = (p : ℝ) * (S_prev.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Multi-step subcritical extinction bound: if `n (k + 1) ≤ b * n k` with `0 ≤ b`, then
`n k ≤ b ^ k * n 0`, and `b ^ k * n 0 < 1` forces `n k = 0`. -/
theorem coldBranching_multistep_extinction (n : ℕ → ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hstep : ∀ k, (n (k + 1) : ℝ) ≤ b * (n k : ℝ)) (k : ℕ) :
    (n k : ℝ) ≤ b ^ k * (n 0 : ℝ) ∧ (b ^ k * (n 0 : ℝ) < 1 → n k = 0) := by
  have hbound : ∀ m, (n m : ℝ) ≤ b ^ m * (n 0 : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      calc (n (m + 1) : ℝ) ≤ b * (n m : ℝ) := hstep m
        _ ≤ b * (b ^ m * (n 0 : ℝ)) := mul_le_mul_of_nonneg_left ih hb
        _ = b ^ (m + 1) * (n 0 : ℝ) := by rw [pow_succ]; ring
  refine ⟨hbound k, fun hlt => ?_⟩
  have hlt_real : (n k : ℝ) < 1 := lt_of_le_of_lt (hbound k) hlt
  have : n k < 1 := by exact_mod_cast hlt_real
  omega

/-! ## 5. `SB #677` `det1` Product Tree Definitions & Positivity -/

/-- Upper branch weight `w_hi = (p - c) / (p - 1)` for `SB #677` `det1`. -/
def sb677WHi (p : ℕ) (c : ℝ) : ℝ :=
  ((p : ℝ) - c) / ((p : ℝ) - 1)

/-- Single-step `SB #677` `det1` branch weight: `c` on digit `0`, `w_hi` on digits `1..p-1`. -/
def sb677StepWeight (p : ℕ) (c : ℝ) (d : Fin p) : ℝ :=
  if d.val = 0 then c else sb677WHi p c

/-- `M`-step product-tree weight `∏ i, sb677StepWeight p c (v i)`. -/
def sb677ProdWeight (p M : ℕ) (c : ℝ) (v : Fin M → Fin p) : ℝ :=
  ∏ i : Fin M, sb677StepWeight p c (v i)

/-- Number of cold (`0`) steps in a length-`M` branch word `v : Fin M → Fin p`. -/
def coldSteps {p M : ℕ} (v : Fin M → Fin p) : ℕ :=
  (Finset.univ.filter fun i : Fin M => (v i).val = 0).card

/-- Strict positivity and `1 < w_hi` for `p ≥ 2` and `0 < c < 1`. -/
theorem sb677WHi_gt_one {p : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc1 : c < 1) :
    1 < sb677WHi p c := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hden : 0 < (p : ℝ) - 1 := by linarith
  unfold sb677WHi
  rw [one_lt_div hden]; linarith

/-- Strict positivity of every single-step weight. -/
theorem sb677StepWeight_pos {p : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (d : Fin p) :
    0 < sb677StepWeight p c d := by
  unfold sb677StepWeight
  split_ifs
  · exact hc0
  · exact lt_trans zero_lt_one (sb677WHi_gt_one hp hc1)

/-- Strict positivity of every `M`-step product weight. -/
theorem sb677ProdWeight_pos {p M : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (v : Fin M → Fin p) : 0 < sb677ProdWeight p M c v :=
  Finset.prod_pos fun i _ => sb677StepWeight_pos hp hc0 hc1 (v i)

end

end CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore

/- APAF Bioinformatics | KrasikovColdSublevelLegendreAndSB677BinomialBase.lean | Approved | 2026-12-27 -/
