/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase

/-!
# Coarse-Grained KL Data-Processing & 2-Substep Chain Rule (`SB #699` Base, Part A)

Unconditional, non-closing Side-A information-theoretic foundations
(`collatz_conjecture_closed = false`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports; reuses `SB #698`
`KrasikovDoobDVKSAndModP2RowSumBase`):

1. **Exact log-sum inequality** (`log_sum_ineq_finset`) and proportional equality case
   (`log_sum_eq_of_prop`).
2. **Universal finite-state KL data-processing inequality** (`klDiv_coarse_le`,
   `klDiv_coarse_comp_le`, `klDiv_nonneg`) for arbitrary finite surjections `proj : Fin n → Fin m`
   and strictly positive measures `μ, ν`.
3. **2D edge-measure KL data-processing inequality** (`edgeKLGen_coarse_le_of_factor`,
   `edgeKLGen_coarse_id_eq`) and the **exact 2-substep coarse-to-fine chain rule**
   `Delta_coarse^{sym}(k) ≤ Delta_coarse^{asym}(k) ≤ Delta_coarse^{sym}(k + 1) ≤ -log ρ`
   (`coarse_kl_two_substep_chain_rule`, `coarseDelta_telescoping_eq`,
   `coarseDelta_exp_logS_factor_eq`).
4. **Exact `SB #677` zero-increment witness** (`sb677_raw_zero_increment_witness`,
   `sb677_const_rowsum_witness`): under `P_raw`, `d_k = 0` identically for every coarse projection
   and `Delta_coarse = -log c` is constant across all levels `k`.

Scope note: Side-A unconditional information-theoretic identities; does not prove `Q1` or close
Collatz (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase

/-! ## 1. Core Coarse-Graining & KL Definitions -/

/-- Pushforward vector `(proj_* μ)(a) = ∑_{proj i = a} μ i`. -/
def coarseVec {n m : ℕ} (proj : Fin n → Fin m) (μ : Fin n → ℝ) (a : Fin m) : ℝ :=
  ∑ i : Fin n, if proj i = a then μ i else 0

/-- Pushforward 2D edge measure `((p₁, p₂)_* μ)(a, b) = ∑_{p₁ i = a, p₂ j = b} μ i j`. -/
def coarseEdge {n m₁ m₂ : ℕ} (p₁ : Fin n → Fin m₁) (p₂ : Fin n → Fin m₂)
    (μ : Fin n → Fin n → ℝ) (a : Fin m₁) (b : Fin m₂) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if p₁ i = a ∧ p₂ j = b then μ i j else 0

/-- General finite-state KL divergence `D_KL(μ ‖ ν) = ∑_i μ_i log(μ_i / ν_i)`. -/
def klDiv {n : ℕ} (μ ν : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, μ i * Real.log (μ i / ν i)

/-- General 2D edge-measure KL divergence `D_KL(μ ‖ ν) = ∑_{i, j} μ_{ij} log(μ_{ij} / ν_{ij})`. -/
def edgeKLGen {n m : ℕ} (μ ν : Fin n → Fin m → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, μ i j * Real.log (μ i j / ν i j)

/-- Coarse-grained Donsker-Varadhan gap
`Delta_coarse(p₁, p₂) = D_KL((p₁, p₂)_* μ ‖ (p₁, p₂)_* ν) - E_μ[log S]`. -/
def coarseDelta {n m₁ m₂ : ℕ} (p₁ : Fin n → Fin m₁) (p₂ : Fin n → Fin m₂)
    (μ ν : Fin n → Fin n → ℝ) (logS : Fin n → ℝ) : ℝ :=
  edgeKLGen (coarseEdge p₁ p₂ μ) (coarseEdge p₁ p₂ ν) -
    ∑ i : Fin n, (∑ j : Fin n, μ i j) * logS i

/-- One-step source-refinement KL increment `d_k^{src} = Δ^{asym}(k) - Δ^{sym}(k)`. -/
def klIncSrc {n m₁ m₂ : ℕ} (p₁ : Fin n → Fin m₁) (p₂ : Fin n → Fin m₂)
    (μ ν : Fin n → Fin n → ℝ) : ℝ :=
  edgeKLGen (coarseEdge p₂ p₁ μ) (coarseEdge p₂ p₁ ν) -
    edgeKLGen (coarseEdge p₁ p₁ μ) (coarseEdge p₁ p₁ ν)

/-- One-step destination-refinement KL increment `d_k^{dst} = Δ^{sym}(k + 1) - Δ^{asym}(k)`. -/
def klIncDst {n m₁ m₂ : ℕ} (p₁ : Fin n → Fin m₁) (p₂ : Fin n → Fin m₂)
    (μ ν : Fin n → Fin n → ℝ) : ℝ :=
  edgeKLGen (coarseEdge p₂ p₂ μ) (coarseEdge p₂ p₂ ν) -
    edgeKLGen (coarseEdge p₂ p₁ μ) (coarseEdge p₂ p₁ ν)

/-! ## 2. Exact Log-Sum Inequality & Non-Negativity -/

/-- Exact finite log-sum inequality over any nonempty `Finset`:
`(∑ a_i) * log((∑ a_i) / (∑ b_i)) ≤ ∑ a_i * log(a_i / b_i)`. -/
theorem log_sum_ineq_finset {α : Type*} (s : Finset α) (a b : α → ℝ)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  set A : ℝ := ∑ i ∈ s, a i
  set B : ℝ := ∑ i ∈ s, b i
  have hA : 0 < A := Finset.sum_pos ha hs
  have hB : 0 < B := Finset.sum_pos hb hs
  have hstep : ∑ i ∈ s, a i * Real.log ((b i * A) / (a i * B)) ≤ 0 := by
    calc ∑ i ∈ s, a i * Real.log ((b i * A) / (a i * B))
        ≤ ∑ i ∈ s, a i * ((b i * A) / (a i * B) - 1) :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos (mul_pos (hb i hi) hA)
                  (mul_pos (ha i hi) hB)))
                (ha i hi).le
      _ = ∑ i ∈ s, ((A / B) * b i - a i) :=
            Finset.sum_congr rfl fun i hi => by
              field_simp [(ha i hi).ne', hB.ne']
      _ = (A / B) * B - A := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 0 := by field_simp [hB.ne']; ring
  have hsplit : ∑ i ∈ s, a i * Real.log ((b i * A) / (a i * B)) =
      A * Real.log (A / B) - ∑ i ∈ s, a i * Real.log (a i / b i) := by
    have hpt : ∀ i ∈ s, a i * Real.log ((b i * A) / (a i * B)) =
        a i * Real.log (A / B) - a i * Real.log (a i / b i) := fun i hi => by
      have hfac : (b i * A) / (a i * B) = (A / B) / (a i / b i) := by
        field_simp [(ha i hi).ne', (hb i hi).ne', hB.ne']
      rw [hfac, Real.log_div (div_pos hA hB).ne' (div_pos (ha i hi) (hb i hi)).ne']
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

/-- Log-sum equality holds whenever `a i = c * b i` on `s` (`c > 0`). -/
lemma log_sum_eq_of_prop {α : Type*} (s : Finset α) (b : α → ℝ) (c : ℝ)
    (_hc : 0 < c) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, c * b i) * Real.log ((∑ i ∈ s, c * b i) / (∑ i ∈ s, b i)) =
      ∑ i ∈ s, (c * b i) * Real.log ((c * b i) / b i) := by
  by_cases hs : s.Nonempty
  · have hB : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hs
    rw [← Finset.mul_sum, mul_div_cancel_right₀ c hB.ne', mul_assoc, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [mul_div_cancel_right₀ c (hb i hi).ne', mul_assoc]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

/-- Non-negativity of `klDiv μ ν` for positive vectors with equal total mass. -/
theorem klDiv_nonneg {n : ℕ} {μ ν : Fin n → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (heq : ∑ i : Fin n, μ i = ∑ i : Fin n, ν i) :
    0 ≤ klDiv μ ν := by
  cases n with
  | zero => simp [klDiv]
  | succ k =>
      have hls := log_sum_ineq_finset (Finset.univ : Finset (Fin (k + 1))) μ ν
        ⟨0, Finset.mem_univ 0⟩ (fun i _ => hμ i) (fun i _ => hν i)
      have hB : ∑ i : Fin (k + 1), ν i ≠ 0 :=
        (Finset.sum_pos (fun i _ => hν i) ⟨0, Finset.mem_univ 0⟩).ne'
      rw [heq, div_self hB, Real.log_one, mul_zero] at hls
      exact hls

/-- Non-negativity of `edgeKLGen μ ν` for positive 2D measures with equal total mass. -/
theorem edgeKLGen_nonneg {n m : ℕ} {μ ν : Fin n → Fin m → ℝ}
    (hμ : ∀ i j, 0 < μ i j) (hν : ∀ i j, 0 < ν i j)
    (heq : ∑ i : Fin n, ∑ j : Fin m, μ i j = ∑ i : Fin n, ∑ j : Fin m, ν i j) :
    0 ≤ edgeKLGen μ ν := by
  by_cases hn : 0 < n
  · by_cases hm : 0 < m
    · let f : Fin n × Fin m → ℝ := fun p => μ p.1 p.2
      let g : Fin n × Fin m → ℝ := fun p => ν p.1 p.2
      have hs : (Finset.univ : Finset (Fin n × Fin m)).Nonempty :=
        ⟨(⟨0, hn⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
      have hls := log_sum_ineq_finset Finset.univ f g hs (fun p _ => hμ p.1 p.2)
        (fun p _ => hν p.1 p.2)
      have hsum_f : ∑ p : Fin n × Fin m, f p = ∑ i : Fin n, ∑ j : Fin m, μ i j :=
        Fintype.sum_prod_type f
      have hsum_g : ∑ p : Fin n × Fin m, g p = ∑ i : Fin n, ∑ j : Fin m, ν i j :=
        Fintype.sum_prod_type g
      have hsum_kl : ∑ p : Fin n × Fin m, f p * Real.log (f p / g p) = edgeKLGen μ ν :=
        Fintype.sum_prod_type (fun p : Fin n × Fin m => f p * Real.log (f p / g p))
      rw [hsum_f, hsum_g, hsum_kl, heq] at hls
      have hB : ∑ i : Fin n, ∑ j : Fin m, ν i j ≠ 0 := by
        rw [← hsum_g]; exact (Finset.sum_pos (fun p _ => hν p.1 p.2) hs).ne'
      rwa [div_self hB, Real.log_one, mul_zero] at hls
    · have : m = 0 := by omega
      subst this; simp [edgeKLGen]
  · have : n = 0 := by omega
    subst this; simp [edgeKLGen]

/-! ## 3. Universal KL Data-Processing & 2-Substep Chain Rule -/

lemma coarseVec_pos {n m : ℕ} {proj : Fin n → Fin m} {μ : Fin n → ℝ}
    (hsurj : Function.Surjective proj) (hμ : ∀ i, 0 < μ i) (a : Fin m) :
    0 < coarseVec proj μ a := by
  obtain ⟨i₀, hi₀⟩ := hsurj a
  unfold coarseVec
  have hfib : (Finset.univ.filter fun i : Fin n => proj i = a).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  rw [← Finset.sum_filter]
  exact Finset.sum_pos (fun i _ => hμ i) hfib

lemma coarseVec_sum_eq {n m : ℕ} (proj : Fin n → Fin m) (μ : Fin n → ℝ) :
    ∑ a : Fin m, coarseVec proj μ a = ∑ i : Fin n, μ i := by
  unfold coarseVec
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp

lemma coarseVec_comp {n m₁ m₂ : ℕ} (f : Fin m₂ → Fin m₁) (q : Fin n → Fin m₂)
    (μ : Fin n → ℝ) (a : Fin m₁) :
    coarseVec (f ∘ q) μ a = coarseVec f (coarseVec q μ) a := by
  unfold coarseVec
  calc ∑ i : Fin n, (if f (q i) = a then μ i else 0)
      = ∑ i : Fin n, ∑ b : Fin m₂, (if f b = a then if q i = b then μ i else 0 else 0) :=
          Finset.sum_congr rfl fun i _ => by
            trans ∑ b : Fin m₂, (if q i = b then (if f b = a then μ i else 0) else 0)
            · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            · refine Finset.sum_congr rfl fun b _ => ?_
              by_cases h1 : f b = a <;> by_cases h2 : q i = b <;> simp [h1, h2]
    _ = ∑ b : Fin m₂, (if f b = a then ∑ i : Fin n, (if q i = b then μ i else 0) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases h : f b = a
          · simp only [h, ↓reduceIte]
          · simp only [h, ↓reduceIte, Finset.sum_const_zero]

/-- **Universal 1D KL Data-Processing Inequality:** for any finite surjection `proj : Fin n → Fin m`
and strictly positive measures `μ, ν`, `D_KL(proj_* μ ‖ proj_* ν) ≤ D_KL(μ ‖ ν)`. -/
theorem klDiv_coarse_le {n m : ℕ} (proj : Fin n → Fin m)
    (hsurj : Function.Surjective proj) (μ ν : Fin n → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) :
    klDiv (coarseVec proj μ) (coarseVec proj ν) ≤ klDiv μ ν := by
  unfold klDiv
  have hterm : ∀ a : Fin m,
      coarseVec proj μ a * Real.log (coarseVec proj μ a / coarseVec proj ν a) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => proj i = a),
          μ i * Real.log (μ i / ν i) := fun a => by
    obtain ⟨i₀, hi₀⟩ := hsurj a
    have hfib : (Finset.univ.filter fun i : Fin n => proj i = a).Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    have hcm : coarseVec proj μ a = ∑ i ∈ Finset.univ.filter (fun i => proj i = a), μ i := by
      unfold coarseVec; rw [Finset.sum_filter]
    have hcn : coarseVec proj ν a = ∑ i ∈ Finset.univ.filter (fun i => proj i = a), ν i := by
      unfold coarseVec; rw [Finset.sum_filter]
    rw [hcm, hcn]
    exact log_sum_ineq_finset _ μ ν hfib (fun i _ => hμ i) (fun i _ => hν i)
  calc ∑ a : Fin m, coarseVec proj μ a * Real.log (coarseVec proj μ a / coarseVec proj ν a)
      ≤ ∑ a : Fin m, ∑ i ∈ Finset.univ.filter (fun i : Fin n => proj i = a),
          μ i * Real.log (μ i / ν i) := Finset.sum_le_sum fun a _ => hterm a
    _ = ∑ a : Fin m, ∑ i : Fin n,
          (if proj i = a then μ i * Real.log (μ i / ν i) else 0) :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
    _ = ∑ i : Fin n, μ i * Real.log (μ i / ν i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by simp

/-- Refinement monotonicity for 1D KL divergence: if `p₁ = f ∘ p₂` with `f` surjective, then
`D_KL((p₁)_* μ ‖ (p₁)_* ν) ≤ D_KL((p₂)_* μ ‖ (p₂)_* ν)`. -/
theorem klDiv_coarse_comp_le {n m₁ m₂ : ℕ} (f : Fin m₂ → Fin m₁) (q : Fin n → Fin m₂)
    (hf : Function.Surjective f) (hq : Function.Surjective q) (μ ν : Fin n → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) :
    klDiv (coarseVec (f ∘ q) μ) (coarseVec (f ∘ q) ν) ≤
      klDiv (coarseVec q μ) (coarseVec q ν) := by
  have hm : coarseVec (f ∘ q) μ = coarseVec f (coarseVec q μ) := funext (coarseVec_comp f q μ)
  have hn : coarseVec (f ∘ q) ν = coarseVec f (coarseVec q ν) := funext (coarseVec_comp f q ν)
  rw [hm, hn]
  exact klDiv_coarse_le f hf _ _ (coarseVec_pos hq hμ) (coarseVec_pos hq hν)

lemma coarseEdge_pos {n m₁ m₂ : ℕ} {p₁ : Fin n → Fin m₁} {p₂ : Fin n → Fin m₂}
    {μ : Fin n → Fin n → ℝ} (h₁ : Function.Surjective p₁) (h₂ : Function.Surjective p₂)
    (hμ : ∀ i j, 0 < μ i j) (a : Fin m₁) (b : Fin m₂) :
    0 < coarseEdge p₁ p₂ μ a b := by
  obtain ⟨i₀, hi₀⟩ := h₁ a
  obtain ⟨j₀, hj₀⟩ := h₂ b
  unfold coarseEdge
  have hfib : (Finset.univ.filter fun p : Fin n × Fin n => p₁ p.1 = a ∧ p₂ p.2 = b).Nonempty :=
    ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀, hj₀⟩⟩
  rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p₁ p.1 = a ∧ p₂ p.2 = b then μ p.1 p.2 else 0),
      ← Finset.sum_filter]
  exact Finset.sum_pos (fun p _ => hμ p.1 p.2) hfib

lemma coarseEdge_id_eq {n : ℕ} (μ : Fin n → Fin n → ℝ) :
    coarseEdge (id : Fin n → Fin n) (id : Fin n → Fin n) μ = μ := by
  funext a b
  unfold coarseEdge
  have h1 : ∀ i : Fin n, (∑ j : Fin n, if (id i) = a ∧ (id j) = b then μ i j else 0) =
      if i = a then μ i b else 0 := fun i => by
    by_cases hi : i = a
    · subst hi
      simp only [id_eq, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [id_eq, hi, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [h1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma coarseEdge_sum_eq {n m₁ m₂ : ℕ} (p₁ : Fin n → Fin m₁) (p₂ : Fin n → Fin m₂)
    (μ : Fin n → Fin n → ℝ) :
    ∑ a : Fin m₁, ∑ b : Fin m₂, coarseEdge p₁ p₂ μ a b = ∑ i : Fin n, ∑ j : Fin n, μ i j := by
  unfold coarseEdge
  rw [← Fintype.sum_prod_type (fun q : Fin m₁ × Fin m₂ =>
        ∑ i : Fin n, ∑ j : Fin n, if p₁ i = q.1 ∧ p₂ j = q.2 then μ i j else 0)]
  trans ∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin m₁ × Fin m₂,
      if p₁ i = q.1 ∧ p₂ j = q.2 then μ i j else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type (fun q : Fin m₁ × Fin m₂ =>
          if p₁ i = q.1 ∧ p₂ j = q.2 then μ i j else 0)]
    have h1 : ∀ a : Fin m₁, (∑ b : Fin m₂, if p₁ i = a ∧ p₂ j = b then μ i j else 0) =
        if p₁ i = a then μ i j else 0 := fun a => by
      by_cases ha : p₁ i = a <;> simp [ha]
    simp_rw [h1]; simp

lemma coarseEdge_comp {n m₁ m₂ r₁ r₂ : ℕ}
    (f₁ : Fin m₁ → Fin r₁) (f₂ : Fin m₂ → Fin r₂)
    (q₁ : Fin n → Fin m₁) (q₂ : Fin n → Fin m₂)
    (μ : Fin n → Fin n → ℝ) (a : Fin r₁) (b : Fin r₂) :
    coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) μ a b =
      ∑ c : Fin m₁, ∑ d : Fin m₂,
        if f₁ c = a ∧ f₂ d = b then coarseEdge q₁ q₂ μ c d else 0 := by
  unfold coarseEdge
  rw [← Fintype.sum_prod_type (fun r : Fin m₁ × Fin m₂ =>
        if f₁ r.1 = a ∧ f₂ r.2 = b then
          ∑ i : Fin n, ∑ j : Fin n, if q₁ i = r.1 ∧ q₂ j = r.2 then μ i j else 0
        else 0)]
  have hpush : ∀ r : Fin m₁ × Fin m₂,
      (if f₁ r.1 = a ∧ f₂ r.2 = b then
        ∑ i : Fin n, ∑ j : Fin n, if q₁ i = r.1 ∧ q₂ j = r.2 then μ i j else 0
      else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if f₁ r.1 = a ∧ f₂ r.2 = b ∧ q₁ i = r.1 ∧ q₂ j = r.2 then μ i j else 0 := fun r => by
    by_cases h : f₁ r.1 = a ∧ f₂ r.2 = b
    · simp only [h.1, h.2, true_and, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      have hz : ∑ i : Fin n, ∑ j : Fin n,
          (if f₁ r.1 = a ∧ f₂ r.2 = b ∧ q₁ i = r.1 ∧ q₂ j = r.2 then μ i j else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          ite_eq_right fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩
      exact hz.symm
  simp_rw [hpush]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type (fun r : Fin m₁ × Fin m₂ =>
        if f₁ r.1 = a ∧ f₂ r.2 = b ∧ q₁ i = r.1 ∧ q₂ j = r.2 then μ i j else 0)]
  have h1 : ∀ c : Fin m₁,
      (∑ d : Fin m₂, if f₁ c = a ∧ f₂ d = b ∧ q₁ i = c ∧ q₂ j = d then μ i j else 0) =
        if f₁ c = a ∧ f₂ (q₂ j) = b ∧ q₁ i = c then μ i j else 0 := fun c => by
    have h2 : ∀ d : Fin m₂,
        (if f₁ c = a ∧ f₂ d = b ∧ q₁ i = c ∧ q₂ j = d then μ i j else 0) =
          if q₂ j = d then (if f₁ c = a ∧ f₂ (q₂ j) = b ∧ q₁ i = c then μ i j else 0) else 0 := fun d => by
      by_cases hd : q₂ j = d
      · subst hd; simp only [and_true, ↓reduceIte]
      · simp only [hd, and_false, ↓reduceIte]
    simp_rw [h2]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [h1]
  have h3 : ∀ c : Fin m₁,
      (if f₁ c = a ∧ f₂ (q₂ j) = b ∧ q₁ i = c then μ i j else 0) =
        if q₁ i = c then (if f₁ (q₁ i) = a ∧ f₂ (q₂ j) = b then μ i j else 0) else 0 := fun c => by
    by_cases hc : q₁ i = c
    · subst hc; simp only [and_true, ↓reduceIte]
    · simp only [hc, and_false, ↓reduceIte]
  simp_rw [h3]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl

/-- **2D Edge-Measure KL Data-Processing Inequality:**
If `p₁ = f₁ ∘ q₁` and `p₂ = f₂ ∘ q₂` with `f₁, f₂, q₁, q₂` surjective and `μ, ν > 0`, then
`D_KL((p₁, p₂)_* μ ‖ (p₁, p₂)_* ν) ≤ D_KL((q₁, q₂)_* μ ‖ (q₁, q₂)_* ν)`. -/
theorem edgeKLGen_coarse_le_of_factor {n m₁ m₂ r₁ r₂ : ℕ}
    (f₁ : Fin m₁ → Fin r₁) (f₂ : Fin m₂ → Fin r₂)
    (q₁ : Fin n → Fin m₁) (q₂ : Fin n → Fin m₂)
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Surjective f₂)
    (hq₁ : Function.Surjective q₁) (hq₂ : Function.Surjective q₂)
    (μ ν : Fin n → Fin n → ℝ) (hμ : ∀ i j, 0 < μ i j) (hν : ∀ i j, 0 < ν i j) :
    edgeKLGen (coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) μ) (coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) ν) ≤
      edgeKLGen (coarseEdge q₁ q₂ μ) (coarseEdge q₁ q₂ ν) := by
  set M := coarseEdge q₁ q₂ μ
  set N := coarseEdge q₁ q₂ ν
  have hM_pos : ∀ c d, 0 < M c d := coarseEdge_pos hq₁ hq₂ hμ
  have hN_pos : ∀ c d, 0 < N c d := coarseEdge_pos hq₁ hq₂ hν
  let G : Fin m₁ × Fin m₂ → ℝ := fun p => M p.1 p.2 * Real.log (M p.1 p.2 / N p.1 p.2)
  let F : Fin r₁ × Fin r₂ → ℝ := fun q =>
    coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) μ q.1 q.2 *
      Real.log (coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) μ q.1 q.2 /
        coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) ν q.1 q.2)
  have hstep : ∀ q : Fin r₁ × Fin r₂,
      F q ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin m₁ × Fin m₂ => (f₁ p.1, f₂ p.2) = q), G p := by
    intro q
    obtain ⟨c₀, hc₀⟩ := hf₁ q.1
    obtain ⟨d₀, hd₀⟩ := hf₂ q.2
    let fib := Finset.univ.filter (fun p : Fin m₁ × Fin m₂ => (f₁ p.1, f₂ p.2) = q)
    have hfib : fib.Nonempty := ⟨(c₀, d₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc₀, hd₀]⟩⟩
    have hm_eq : coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) μ q.1 q.2 = ∑ p ∈ fib, M p.1 p.2 := by
      rw [coarseEdge_comp, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      have : (f₁ c, f₂ d) = q ↔ f₁ c = q.1 ∧ f₂ d = q.2 := Prod.ext_iff
      simp only [this, M]
    have hn_eq : coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) ν q.1 q.2 = ∑ p ∈ fib, N p.1 p.2 := by
      rw [coarseEdge_comp, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      have : (f₁ c, f₂ d) = q ↔ f₁ c = q.1 ∧ f₂ d = q.2 := Prod.ext_iff
      simp only [this, N]
    change coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) μ q.1 q.2 *
      Real.log (coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) μ q.1 q.2 /
        coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) ν q.1 q.2) ≤ ∑ p ∈ fib, M p.1 p.2 * Real.log (M p.1 p.2 / N p.1 p.2)
    rw [hm_eq, hn_eq]
    exact log_sum_ineq_finset fib (fun p => M p.1 p.2) (fun p => N p.1 p.2) hfib
      (fun p _ => hM_pos p.1 p.2) (fun p _ => hN_pos p.1 p.2)
  have hpart : ∑ q : Fin r₁ × Fin r₂,
      ∑ p ∈ Finset.univ.filter (fun p : Fin m₁ × Fin m₂ => (f₁ p.1, f₂ p.2) = q), G p =
      ∑ p : Fin m₁ × Fin m₂, G p :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) G
  have hle : ∑ q : Fin r₁ × Fin r₂, F q ≤ ∑ p : Fin m₁ × Fin m₂, G p :=
    (Finset.sum_le_sum fun q _ => hstep q).trans_eq hpart
  have hL : edgeKLGen (coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) μ) (coarseEdge (f₁ ∘ q₁) (f₂ ∘ q₂) ν) =
      ∑ q : Fin r₁ × Fin r₂, F q := (Fintype.sum_prod_type F).symm
  have hR : edgeKLGen M N = ∑ p : Fin m₁ × Fin m₂, G p := (Fintype.sum_prod_type G).symm
  rw [hL, hR]; exact hle

/-- Top-level equality: coarse edge KL at `(id, id)` equals the unprojected `edgeKLGen`. -/
lemma edgeKLGen_coarse_id_eq {n : ℕ} (μ ν : Fin n → Fin n → ℝ) :
    edgeKLGen (coarseEdge id id μ) (coarseEdge id id ν) = edgeKLGen μ ν := by
  rw [coarseEdge_id_eq, coarseEdge_id_eq]

/-- For a Doob pair and its raw row-normalised kernel, `edgeKLGen μ ν = edgeKL pi_D P_D P_raw`. -/
lemma edgeKLGen_eq_edgeKL_doob {n : ℕ} {pi : Fin n → ℝ} {P Q : Fin n → Fin n → ℝ}
    (hpi : ∀ i, 0 < pi i) :
    edgeKLGen (edgeMeas pi P) (edgeMeas pi Q) = edgeKL pi P Q := by
  unfold edgeKLGen edgeKL edgeMeas
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_mul_left _ _ (hpi i).ne']

/-- Factoring `E_μ[log S]` through any coarse projection `proj` through which `logS` factors
(in particular `mod p^2` for all `k ≥ 2`). -/
lemma coarseDelta_exp_logS_factor_eq {n m : ℕ} (proj : Fin n → Fin m)
    (μ : Fin n → Fin n → ℝ) (logS_bar : Fin m → ℝ) :
    ∑ a : Fin m, (∑ b : Fin m, coarseEdge proj proj μ a b) * logS_bar a =
      ∑ i : Fin n, (∑ j : Fin n, μ i j) * logS_bar (proj i) := by
  have hm : ∀ a : Fin m, ∑ b : Fin m, coarseEdge proj proj μ a b =
      coarseVec proj (fun i => ∑ j : Fin n, μ i j) a := fun a => by
    unfold coarseEdge coarseVec
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    by_cases h : proj i = a
    · simp only [h, true_and, ↓reduceIte]
      exact Finset.sum_congr rfl fun j _ => by simp
    · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hm]; unfold coarseVec; simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  simp

/-- **Exact 2-Substep Coarse-to-Fine KL Chain Rule (Universal Side-A):**
For any nested surjection `refine ∘ p_fine = p_coarse` and strictly positive Doob edge pair
`(μ, ν) = (π_D ⊗ P_D, π_D ⊗ P_raw)` of a positive kernel `L` with spectral radius `ρ > 0`:
1. `Δ^{sym}(coarse) ≤ Δ^{asym}(fine → coarse) ≤ Δ^{sym}(fine) ≤ -log ρ`,
2. `0 ≤ d^{src}`, `0 ≤ d^{dst}`, and `Δ^{sym}(fine) - Δ^{sym}(coarse) = d^{src} + d^{dst}`,
3. Exact equality `Δ^{sym}(id) = -log ρ`. -/
theorem coarse_kl_two_substep_chain_rule {n m₁ m₂ : ℕ}
    {L : Fin n → Fin n → ℝ} {ρ : ℝ} {v ν_L : Fin n → ℝ}
    (p_coarse : Fin n → Fin m₁) (p_fine : Fin n → Fin m₂) (refine : Fin m₂ → Fin m₁)
    (h_fac : refine ∘ p_fine = p_coarse)
    (h_ref : Function.Surjective refine) (h_fine : Function.Surjective p_fine)
    (hL : ∀ i j, 0 < L i j) (hρ : 0 < ρ) (hv : ∀ i, 0 < v i) (hν : ∀ i, 0 < ν_L i)
    (hRv : ∀ i, ∑ j : Fin n, L i j * v j = ρ * v i)
    (hLν : ∀ j, ∑ i : Fin n, ν_L i * L i j = ρ * ν_L j)
    (hNorm : ∑ i : Fin n, ν_L i * v i = 1) :
    let pi := biorthProb v ν_L
    let P_D := doobKernel L ρ v
    let P_raw := fun i j : Fin n => L i j / ∑ k : Fin n, L i k
    let μ := edgeMeas pi P_D
    let ν := edgeMeas pi P_raw
    let logS := fun i : Fin n => Real.log (∑ k : Fin n, L i k)
    coarseDelta p_coarse p_coarse μ ν logS ≤ coarseDelta p_fine p_coarse μ ν logS ∧
    coarseDelta p_fine p_coarse μ ν logS ≤ coarseDelta p_fine p_fine μ ν logS ∧
    coarseDelta p_fine p_fine μ ν logS ≤ -Real.log ρ ∧
    0 ≤ klIncSrc p_coarse p_fine μ ν ∧
    0 ≤ klIncDst p_coarse p_fine μ ν ∧
    coarseDelta p_fine p_fine μ ν logS - coarseDelta p_coarse p_coarse μ ν logS =
      klIncSrc p_coarse p_fine μ ν + klIncDst p_coarse p_fine μ ν ∧
    coarseDelta id id μ ν logS = -Real.log ρ := by
  intro pi P_D P_raw μ ν logS
  have hS_pos : ∀ i : Fin n, 0 < ∑ k : Fin n, L i k := fun i =>
    Finset.sum_pos (fun k _ => hL i k) ⟨i, Finset.mem_univ i⟩
  have hpi_pos : ∀ i, 0 < pi i := biorthProb_pos hv hν
  have hμ_pos : ∀ i j, 0 < μ i j := fun i j => mul_pos (hpi_pos i) (doobKernel_pos hL hρ hv i j)
  have hν_pos : ∀ i j, 0 < ν i j := fun i j => mul_pos (hpi_pos i) (div_pos (hL i j) (hS_pos i))
  have h1 : edgeKLGen (coarseEdge p_coarse p_coarse μ) (coarseEdge p_coarse p_coarse ν) ≤
      edgeKLGen (coarseEdge p_fine p_coarse μ) (coarseEdge p_fine p_coarse ν) := by
    have hpc : Function.Surjective p_coarse := h_fac ▸ h_ref.comp h_fine
    have hle := edgeKLGen_coarse_le_of_factor refine id p_fine p_coarse
      h_ref Function.surjective_id h_fine hpc μ ν hμ_pos hν_pos
    simpa [h_fac] using hle
  have h2 : edgeKLGen (coarseEdge p_fine p_coarse μ) (coarseEdge p_fine p_coarse ν) ≤
      edgeKLGen (coarseEdge p_fine p_fine μ) (coarseEdge p_fine p_fine ν) := by
    have hle := edgeKLGen_coarse_le_of_factor id refine p_fine p_fine
      Function.surjective_id h_ref h_fine h_fine μ ν hμ_pos hν_pos
    simpa [h_fac] using hle
  have h3 : edgeKLGen (coarseEdge p_fine p_fine μ) (coarseEdge p_fine p_fine ν) ≤
      edgeKLGen μ ν := by
    have hle := edgeKLGen_coarse_le_of_factor p_fine p_fine id id
      h_fine h_fine Function.surjective_id Function.surjective_id μ ν hμ_pos hν_pos
    simpa [coarseEdge_id_eq] using hle
  have hrow_μ : ∀ i : Fin n, ∑ j : Fin n, μ i j = pi i := fun i => by
    unfold μ edgeMeas; rw [← Finset.mul_sum, doobKernel_row_stochastic hρ hv hRv i, mul_one]
  have hdv := doob_dv_rowsum_identity hL hρ hv hRv hLν hNorm
  have htop : coarseDelta id id μ ν logS = -Real.log ρ := by
    unfold coarseDelta
    rw [edgeKLGen_coarse_id_eq, edgeKLGen_eq_edgeKL_doob hpi_pos]
    simp_rw [hrow_μ]
    linarith [hdv]
  unfold coarseDelta klIncSrc klIncDst
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, by ring, htop⟩
  have htop' : edgeKLGen μ ν - ∑ i : Fin n, (∑ j : Fin n, μ i j) * logS i = -Real.log ρ := by
    simpa [coarseDelta, edgeKLGen_coarse_id_eq] using htop
  linarith

/-- Telescoping sum of 2-substep increments along any finite tower `k₀ ≤ K`. -/
theorem coarseDelta_telescoping_eq {n : ℕ} {m : ℕ → ℕ}
    (proj : ∀ k : ℕ, Fin n → Fin (m k))
    (μ ν : Fin n → Fin n → ℝ) (logS : Fin n → ℝ) (k₀ t : ℕ) :
    coarseDelta (proj (k₀ + t)) (proj (k₀ + t)) μ ν logS -
        coarseDelta (proj k₀) (proj k₀) μ ν logS =
      ∑ r ∈ Finset.range t,
        (klIncSrc (proj (k₀ + r)) (proj (k₀ + r + 1)) μ ν +
          klIncDst (proj (k₀ + r)) (proj (k₀ + r + 1)) μ ν) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_range_succ, ← ih, show k₀ + (t + 1) = k₀ + t + 1 by omega]
      unfold coarseDelta klIncSrc klIncDst
      ring

/-! ## 4. Exact `SB #677` Zero-Increment Witness (`P_raw`) -/

/-- **Exact `SB #677` Zero-Increment Witness:**
Under `μ = ν = π ⊗ P_raw`, every coarse edge KL divergence and every 2-substep increment
`d_k^{src}, d_k^{dst}` vanishes identically across all finite projections. -/
theorem sb677_raw_zero_increment_witness {n m₁ m₂ : ℕ}
    (p₁ : Fin n → Fin m₁) (p₂ : Fin n → Fin m₂)
    (h₁ : Function.Surjective p₁) (h₂ : Function.Surjective p₂)
    (pi : Fin n → ℝ) (P_raw : Fin n → Fin n → ℝ)
    (hpi : ∀ i, 0 < pi i) (hP : ∀ i j, 0 < P_raw i j) :
    let μ := edgeMeas pi P_raw
    edgeKLGen (coarseEdge p₁ p₂ μ) (coarseEdge p₁ p₂ μ) = 0 ∧
    klIncSrc p₁ p₂ μ μ = 0 ∧
    klIncDst p₁ p₂ μ μ = 0 := by
  intro μ
  have hzero : ∀ {r₁ r₂ : ℕ} (q₁ : Fin n → Fin r₁) (q₂ : Fin n → Fin r₂),
      Function.Surjective q₁ → Function.Surjective q₂ →
      edgeKLGen (coarseEdge q₁ q₂ μ) (coarseEdge q₁ q₂ μ) = 0 := fun q₁ q₂ hq₁ hq₂ => by
    unfold edgeKLGen
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    have hpos : 0 < coarseEdge q₁ q₂ μ a b :=
      coarseEdge_pos hq₁ hq₂ (fun i j => mul_pos (hpi i) (hP i j)) a b
    rw [div_self hpos.ne', Real.log_one, mul_zero]
  refine ⟨hzero p₁ p₂ h₁ h₂, ?_, ?_⟩
  · unfold klIncSrc; rw [hzero p₂ p₁ h₂ h₁, hzero p₁ p₁ h₁ h₁, sub_self]
  · unfold klIncDst; rw [hzero p₂ p₂ h₂ h₂, hzero p₂ p₁ h₂ h₁, sub_self]

/-- **Concrete constant-row-sum `SB #677` witness (`S = c > 0`, `ρ = c`):**
`Delta_coarse(k) = -log c` is constant across all coarse levels `k`, with `d_k = 0`. -/
theorem sb677_const_rowsum_witness {n m₁ m₂ : ℕ}
    (p₁ : Fin n → Fin m₁) (p₂ : Fin n → Fin m₂)
    (h₁ : Function.Surjective p₁) (h₂ : Function.Surjective p₂)
    (pi : Fin n → ℝ) (P_raw : Fin n → Fin n → ℝ) (c : ℝ)
    (hpi : ∀ i, 0 < pi i) (hpi_sum : ∑ i : Fin n, pi i = 1)
    (hP : ∀ i j, 0 < P_raw i j) (hrow : ∀ i, ∑ j : Fin n, P_raw i j = 1) :
    let μ := edgeMeas pi P_raw
    coarseDelta p₁ p₂ μ μ (fun _ => Real.log c) = -Real.log c ∧
    klIncSrc p₁ p₂ μ μ = 0 ∧
    klIncDst p₁ p₂ μ μ = 0 := by
  intro μ
  have hz := sb677_raw_zero_increment_witness p₁ p₂ h₁ h₂ pi P_raw hpi hP
  refine ⟨?_, hz.2.1, hz.2.2⟩
  unfold coarseDelta
  rw [hz.1, zero_sub]
  have hsum : ∑ i : Fin n, (∑ j : Fin n, μ i j) * Real.log c = Real.log c := by
    have : ∀ i : Fin n, ∑ j : Fin n, μ i j = pi i := fun i => by
      unfold μ edgeMeas; rw [← Finset.mul_sum, hrow i, mul_one]
    simp_rw [this, ← Finset.sum_mul, hpi_sum, one_mul]
  rw [hsum]

end

end CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleBase

-- APAF Bioinformatics | KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleBase.lean | Approved | 2026-12-27