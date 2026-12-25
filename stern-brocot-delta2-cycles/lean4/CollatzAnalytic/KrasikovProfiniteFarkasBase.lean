/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Compactness.Compact
import CollatzAnalytic.KrasikovBellmanSpectralEquivBase
import CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore

/-!
# Profinite Farkas Sub-Eigenmeasures & Variational Collapse Base (`#645` Base)

Builds unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`) on top of
`KrasikovBellmanSpectralEquivBase` and `KrasikovBellmanStageOneReachesSeedCore`:

1. **Linear matrix representation:** `klMatrixCoeff p c k α r u` with
   `klCycleSum p c k α f r = ∑ u ∈ coprimeModP p (k - 1), klMatrixCoeff p c k α r u * f u`.
2. **Finite-level simplex-minimum Farkas separation (`finite_bellman_primal_subeigen_measure`):**
   For every odd prime `p ≥ 3`, `p ∤ c`, `B ≥ 1`, `α > 0`, and `μ > klBellmanRadius p c B α`,
   there exists a projectively consistent probability measure `ν` on `1 ≤ k ≤ B + 1` satisfying
   the primal sub-eigeninequality `∑ r ∈ R_{k+1}, ν (k+1) r * K_{r, u} ≤ μ * ν k u` for all
   `1 ≤ k ≤ B`. Works uniformly including `ρ_NL = 0` (e.g. `p = 7`).
3. **Diagonal sequential compactness (`exists_optimal_projective_subeigen_system`):**
   Extracts a single `IsProjectiveProbSystem p ν_*` attaining `μ = F_p(α) = ρ_*(p, α) * λ_p(α)`.
4. **Variational lower bound & moment inequality:**
   `F_p(α) ≤ μ` for every `IsSubEigenSystem p c α μ ν`, and
   `∑ r ∈ R_{1+m}, ν (1+m) r * normalizedSyracuseDensity p c α m r ≤ (μ / λ_p(α)) ^ m`.
-/

namespace CollatzAnalytic.KrasikovProfiniteFarkasBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase

/-! ## 1. Matrix Representation & Projective Sub-Eigenmeasure Definitions -/

/-- Matrix entry `K_{k → k-1}^{(\alpha)}(r, u)` representing `klCycleSum p c k α`. -/
def klMatrixCoeff (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ) (r u : ℕ) : ℝ :=
  let D := Nat.totient (p ^ k)
  (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
    ∑ j ∈ Finset.range D,
      (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        (if oddChildModP p c k u = mul2PowP p k j r then 1 else 0)

/-- Projectively consistent family of probability measures `ν k` supported on `coprimeModP p k` (`k ≥ 1`). -/
structure IsProjectiveProbSystem (p : ℕ) (ν : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ k : ℕ, 1 ≤ k → ∀ r ∈ coprimeModP p k, 0 ≤ ν k r
  sum_one : ∀ k : ℕ, 1 ≤ k → ∑ r ∈ coprimeModP p k, ν k r = 1
  proj : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
    ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u), ν (k + 1) r = ν k u

/-- Primal sub-eigeninequality for a projective family `ν` with constant `μ`. -/
def IsSubEigenSystem (p : ℕ) (c : ℤ) (α μ : ℝ) (ν : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
    ∑ r ∈ coprimeModP p (k + 1), ν (k + 1) r * klMatrixCoeff p c (k + 1) α r u ≤ μ * ν k u

lemma klMatrixCoeff_nonneg {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hα : 0 < α) (r u : ℕ) :
    0 ≤ klMatrixCoeff p c k α r u := by
  unfold klMatrixCoeff
  have hD : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hinv_pos : 0 < 1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by nlinarith : -((Nat.totient (p ^ k) : ℕ) : ℝ) * α < 0)]
  refine mul_nonneg (inv_nonneg.mpr hinv_pos.le) (Finset.sum_nonneg fun j _ => ?_)
  refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg (by positivity) _)) ?_
  split_ifs <;> norm_num

lemma klCycleSum_eq_sum_klMatrixCoeff (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ) (f : ℕ → ℝ) (r : ℕ) :
    klCycleSum p c k α f r =
      ∑ u ∈ coprimeModP p (k - 1), klMatrixCoeff p c k α r u * f u := by
  unfold klCycleSum klMatrixCoeff dualCP
  have hstep1 :
      (∑ j ∈ Finset.range (Nat.totient (p ^ k)),
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          ∑ u ∈ coprimeModP p (k - 1),
            if oddChildModP p c k u = mul2PowP p k j r then f u else 0) =
      ∑ u ∈ coprimeModP p (k - 1),
        (∑ j ∈ Finset.range (Nat.totient (p ^ k)),
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            (if oddChildModP p c k u = mul2PowP p k j r then 1 else 0)) * f u := by
    calc _ = ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
              ∑ u ∈ coprimeModP p (k - 1),
                (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
                  (if oddChildModP p c k u = mul2PowP p k j r then 1 else 0) * f u := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
              split_ifs <;> ring
      _ = ∑ u ∈ coprimeModP p (k - 1),
            ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
              (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
                (if oddChildModP p c k u = mul2PowP p k j r then 1 else 0) * f u := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
  have hD : (1 - 2 ^ (-((p ^ k).totient : ℝ) * α))⁻¹ *
      (∑ j ∈ Finset.range (p ^ k).totient,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          ∑ u ∈ coprimeModP p (k - 1),
            if oddChildModP p c k u = mul2PowP p k j r then f u else 0) =
      ∑ u ∈ coprimeModP p (k - 1),
        ((1 - 2 ^ (-((p ^ k).totient : ℝ) * α))⁻¹ *
          ∑ j ∈ Finset.range (p ^ k).totient,
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
              (if oddChildModP p c k u = mul2PowP p k j r then 1 else 0)) * f u := by
    rw [hstep1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  exact hD

lemma klCycleSum_indicator_eq_klMatrixCoeff (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ) (r : ℕ)
    {u : ℕ} (hu : u ∈ coprimeModP p (k - 1)) :
    klCycleSum p c k α (fun v => if v = u then 1 else 0) r = klMatrixCoeff p c k α r u := by
  rw [klCycleSum_eq_sum_klMatrixCoeff]
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hne; simp [hne]
  · intro hnot; exact absurd hu hnot

lemma klMatrixCoeff_fiber_sum {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 1 ≤ k) (hα : 0 < α) {r : ℕ} (hr : r ∈ coprimeModP p (k + 2))
    {u : ℕ} (hu : u ∈ coprimeModP p k) :
    ∑ v ∈ (coprimeModP p (k + 1)).filter (fun v => v % p ^ k = u),
      klMatrixCoeff p c (k + 2) α r v = klMatrixCoeff p c (k + 1) α (r % p ^ (k + 1)) u := by
  have h1 : ∑ v ∈ (coprimeModP p (k + 1)).filter (fun v => v % p ^ k = u),
        klMatrixCoeff p c (k + 2) α r v =
      ∑ v ∈ coprimeModP p (k + 1),
        klMatrixCoeff p c (k + 2) α r v * (if v % p ^ k = u then 1 else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [h1]
  have h2 := klCycleSum_eq_sum_klMatrixCoeff p c (k + 2) α (fun v => if v % p ^ k = u then 1 else 0) r
  simp only [show k + 2 - 1 = k + 1 by omega] at h2
  rw [← h2]
  rw [klCycleSum_lift_compat hp hp_odd hc hk (by omega : k + 1 < k + 2) hα
    (fun w => if w = u then 1 else 0) hr]
  exact klCycleSum_indicator_eq_klMatrixCoeff p c (k + 1) α (r % p ^ (k + 1))
    (by simpa [show k + 1 - 1 = k by omega] using hu)

lemma sum_filter_mod_eq {p k m : ℕ} {f : ℕ → ℝ} (hp : p.Prime) (hk : 1 ≤ k) (_hkm : k ≤ m) :
    ∑ r ∈ coprimeModP p m, f r =
      ∑ u ∈ coprimeModP p k, ∑ r ∈ (coprimeModP p m).filter (fun r => r % p ^ k = u), f r := by
  have hmap : ∀ r ∈ coprimeModP p m, r % p ^ k ∈ coprimeModP p k := fun r hr => by
    rw [coprimeModP_mem_iff] at hr ⊢
    refine ⟨Nat.mod_lt _ (pow_pos hp.pos k), ?_⟩
    rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
  rw [← Finset.sum_fiberwise_of_maps_to hmap f]

private lemma tendsto_finset_sum_loc {ι : Type*} (s : Finset ι) (fn : ι → ℕ → ℝ) (lim : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (fn i) atTop (nhds (lim i))) :
    Tendsto (fun m => ∑ i ∈ s, fn i m) atTop (nhds (∑ i ∈ s, lim i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## 2. Elementary Simplex-Minimum Farkas Separation -/

private lemma cont_finset_sum_loc {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Finite-Level Farkas Primal Sub-Eigenmeasure (`0` Axioms):**
For every `μ > klBellmanRadius p c B α` (`B ≥ 1`, `p` odd prime, `p ∤ c`, `α > 0`), there exists
a projectively consistent probability family `ν` on `1 ≤ k ≤ B + 1` satisfying the primal
sub-eigeninequality `∑ r ∈ R_{k+1}, ν (k+1) r * K_{r, u} ≤ μ * ν k u` for all `1 ≤ k ≤ B`. -/
theorem finite_bellman_primal_subeigen_measure {p : ℕ} {c : ℤ} {B : ℕ} {α μ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hμ : klBellmanRadius p c B α < μ) :
    ∃ ν : ℕ → ℕ → ℝ,
      (∀ k : ℕ, 1 ≤ k → k ≤ B + 1 → ∀ r ∈ coprimeModP p k, 0 ≤ ν k r) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ B + 1 → ∑ r ∈ coprimeModP p k, ν k r = 1) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ B → ∀ u ∈ coprimeModP p k,
        ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u), ν (k + 1) r = ν k u) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ B → ∀ u ∈ coprimeModP p k,
        ∑ r ∈ coprimeModP p (k + 1), ν (k + 1) r * klMatrixCoeff p c (k + 1) α r u ≤ μ * ν k u) := by
  let I : Type := ↥(coprimeModP p B)
  let J : Type := ↥(coprimeModP p (B + 1))
  have hIne : Nonempty I := by
    obtain ⟨u, hu⟩ := coprimeModP_nonempty hp hB; exact ⟨⟨u, hu⟩⟩
  let A : J → I → ℝ := fun r u =>
    klMatrixCoeff p c (B + 1) α r.1 u.1 - μ * (if r.1 % p ^ B = u.1 then 1 else 0)
  let Δ : Set ((I → ℝ) × (J → ℝ)) :=
    {q | (∀ u : I, 0 ≤ q.1 u) ∧ (∀ r : J, 0 ≤ q.2 r) ∧ (∑ u : I, q.1 u) + (∑ r : J, q.2 r) = 1}
  let Φ : (I → ℝ) × (J → ℝ) → (I → ℝ) :=
    fun q u => q.1 u + ∑ r : J, q.2 r * A r u
  have hΔ_sub : Δ ⊆ (Set.univ.pi fun _ : I => Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : J => Set.Icc (0 : ℝ) 1) := by
    rintro ⟨y, w⟩ ⟨hy, hw, hsum⟩
    have hys : 0 ≤ ∑ u : I, y u := Finset.sum_nonneg fun u _ => hy u
    have hws : 0 ≤ ∑ r : J, w r := Finset.sum_nonneg fun r _ => hw r
    refine ⟨fun u _ => ⟨hy u, ?_⟩, fun r _ => ⟨hw r, ?_⟩⟩
    · have : y u ≤ ∑ v : I, y v := Finset.single_le_sum (fun v _ => hy v) (Finset.mem_univ u)
      linarith
    · have : w r ≤ ∑ s : J, w s := Finset.single_le_sum (fun s _ => hw s) (Finset.mem_univ r)
      linarith
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {q : (I → ℝ) × (J → ℝ) | ∀ u : I, 0 ≤ q.1 u} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun u => isClosed_le continuous_const ((continuous_apply u).comp continuous_fst)
    have h2 : IsClosed {q : (I → ℝ) × (J → ℝ) | ∀ r : J, 0 ≤ q.2 r} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun r => isClosed_le continuous_const ((continuous_apply r).comp continuous_snd)
    have h3 : IsClosed {q : (I → ℝ) × (J → ℝ) | (∑ u : I, q.1 u) + (∑ r : J, q.2 r) = 1} :=
      isClosed_eq
        ((cont_finset_sum_loc Finset.univ (fun u (q : (I → ℝ) × (J → ℝ)) => q.1 u)
            fun u _ => (continuous_apply u).comp continuous_fst).add
          (cont_finset_sum_loc Finset.univ (fun r (q : (I → ℝ) × (J → ℝ)) => q.2 r)
            fun r _ => (continuous_apply r).comp continuous_snd))
        continuous_const
    exact h1.inter (h2.inter h3)
  have hΔ_comp : IsCompact Δ :=
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)).of_isClosed_subset hΔ_closed hΔ_sub
  have hΦ_cont : Continuous Φ := continuous_pi fun u =>
    ((continuous_apply u).comp continuous_fst).add
      (cont_finset_sum_loc Finset.univ (fun r (q : (I → ℝ) × (J → ℝ)) => q.2 r * A r u) fun r _ =>
        ((continuous_apply r).comp continuous_snd).mul continuous_const)
  have hΔ_ne : Δ.Nonempty := by
    let u₀ : I := Classical.arbitrary I
    refine ⟨(fun u => if u = u₀ then 1 else 0, fun _ => 0), ?_, fun _ => le_rfl, ?_⟩
    · intro u; dsimp; split_ifs <;> norm_num
    · simp
  have hK_comp : IsCompact (Φ '' Δ) := hΔ_comp.image hΦ_cont
  have hK_ne : (Φ '' Δ).Nonempty := hΔ_ne.image Φ
  have h0_mem : (0 : I → ℝ) ∈ Φ '' Δ := by
    by_contra hnot
    let sqnorm : (I → ℝ) → ℝ := fun x => ∑ u : I, (x u) ^ 2
    have hsq_cont : Continuous sqnorm :=
      cont_finset_sum_loc Finset.univ (fun u (x : I → ℝ) => (x u) ^ 2) fun u _ => (continuous_apply u).pow 2
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hK_comp.exists_isMinOn hK_ne hsq_cont.continuousOn
    rcases hx₀_mem with ⟨⟨y₀, w₀⟩, hq₀, rfl⟩
    set x : I → ℝ := Φ (y₀, w₀)
    have hx_ne : x ≠ 0 := fun heq => hnot ⟨(y₀, w₀), hq₀, heq ▸ rfl⟩
    have hsq_pos : 0 < sqnorm x := by
      have ⟨u₀, hu₀⟩ : ∃ u : I, x u ≠ 0 := Function.ne_iff.mp hx_ne
      exact Finset.sum_pos' (fun u _ => sq_nonneg _) ⟨u₀, Finset.mem_univ _, sq_pos_of_ne_zero hu₀⟩
    have hsep : ∀ z ∈ Φ '' Δ, sqnorm x ≤ ∑ u : I, x u * z u := by
      rintro z ⟨⟨y₁, w₁⟩, hq₁, rfl⟩
      set d : I → ℝ := fun u => Φ (y₁, w₁) u - x u
      have hconv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          sqnorm x ≤ ∑ u : I, (x u + t * d u) ^ 2 := fun t ht0 ht1 => by
        let qt : (I → ℝ) × (J → ℝ) :=
          (fun u => (1 - t) * y₀ u + t * y₁ u, fun r => (1 - t) * w₀ r + t * w₁ r)
        have hqt : qt ∈ Δ := by
          refine ⟨fun u => add_nonneg (mul_nonneg (by linarith) (hq₀.1 u)) (mul_nonneg ht0 (hq₁.1 u)),
            fun r => add_nonneg (mul_nonneg (by linarith) (hq₀.2.1 r)) (mul_nonneg ht0 (hq₁.2.1 r)), ?_⟩
          have h1 : ∑ u : I, qt.1 u = (1 - t) * ∑ u : I, y₀ u + t * ∑ u : I, y₁ u := by
            simp only [qt, Finset.sum_add_distrib, ← Finset.mul_sum]
          have h2 : ∑ r : J, qt.2 r = (1 - t) * ∑ r : J, w₀ r + t * ∑ r : J, w₁ r := by
            simp only [qt, Finset.sum_add_distrib, ← Finset.mul_sum]
          calc (∑ u : I, qt.1 u) + (∑ r : J, qt.2 r)
              = (1 - t) * ((∑ u : I, y₀ u) + (∑ r : J, w₀ r)) +
                  t * ((∑ u : I, y₁ u) + (∑ r : J, w₁ r)) := by rw [h1, h2]; ring
            _ = 1 := by rw [hq₀.2.2, hq₁.2.2]; ring
        have hlin : Φ qt = fun u => x u + t * d u := by
          ext u; simp only [Φ, qt, d, x]
          have hs : ∑ r : J, ((1 - t) * w₀ r + t * w₁ r) * A r u =
              (1 - t) * ∑ r : J, w₀ r * A r u + t * ∑ r : J, w₁ r * A r u := by
            calc _ = ∑ r : J, ((1 - t) * (w₀ r * A r u) + t * (w₁ r * A r u)) :=
                    Finset.sum_congr rfl fun r _ => by ring
              _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hs]; ring
        have hm : sqnorm x ≤ sqnorm (Φ qt) := hx₀_min ⟨qt, hqt, rfl⟩
        simpa [hlin, sqnorm] using hm
      set b : ℝ := ∑ u : I, x u * d u
      set a : ℝ := ∑ u : I, (d u) ^ 2
      have hquad : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ 2 * t * b + t ^ 2 * a := fun t ht0 ht1 => by
        have h := hconv t ht0 ht1
        have hexp : ∑ u : I, (x u + t * d u) ^ 2 = sqnorm x + 2 * t * b + t ^ 2 * a := by
          dsimp [sqnorm, b, a]
          have : ∑ u : I, (x u + t * d u) ^ 2 =
              ∑ u : I, ((x u) ^ 2 + (2 * t) * (x u * d u) + t ^ 2 * (d u) ^ 2) :=
            Finset.sum_congr rfl fun u _ => by ring
          rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith
      have hb_nn : 0 ≤ b := by
        by_contra hb_neg; push Not at hb_neg
        have ha_nn : 0 ≤ a := Finset.sum_nonneg fun u _ => sq_nonneg _
        set t : ℝ := min 1 (-b / (a + 1))
        have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
        have ht1 : t ≤ 1 := min_le_left _ _
        have hq := hquad t ht0.le ht1
        have hta : t * a ≤ -b := by
          have ht_le : t ≤ -b / (a + 1) := min_le_right _ _
          have hm : t * (a + 1) ≤ -b := (le_div_iff₀ (by linarith)).mp ht_le
          linarith
        nlinarith
      have heq_sum : ∑ u : I, x u * Φ (y₁, w₁) u = sqnorm x + b := by
        dsimp [sqnorm, b, d]
        calc _ = ∑ u : I, ((x u) ^ 2 + x u * (Φ (y₁, w₁) u - x u)) :=
                Finset.sum_congr rfl fun u _ => by ring
          _ = _ := Finset.sum_add_distrib
      linarith
    -- Extend `x` to `v : ℕ → ℝ` and show `v > 0` on `R_B` and `klCycleSum v r > μ * v (r % p^B)`.
    let v : ℕ → ℝ := fun u => if h : u ∈ coprimeModP p B then x ⟨u, h⟩ else 0
    have hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u := fun u hu => by
      have hmem_e : (fun w : I => if w = ⟨u, hu⟩ then (1 : ℝ) else 0) ∈ Φ '' Δ := by
        refine ⟨(fun w => if w = ⟨u, hu⟩ then 1 else 0, fun _ => 0),
          ⟨fun w => by dsimp; split_ifs <;> norm_num, fun _ => le_rfl, by simp⟩, ?_⟩
        ext w; simp [Φ]
      have hs := hsep _ hmem_e
      have hval : ∑ w : I, x w * (if w = ⟨u, hu⟩ then (1 : ℝ) else 0) = x ⟨u, hu⟩ := by
        rw [Finset.sum_eq_single ⟨u, hu⟩]
        · simp
        · intro w _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      simp only [v, dite_eq_left hu]; linarith
    have hsub : ∀ r ∈ coprimeModP p (B + 1),
        μ * v (r % p ^ B) ≤ klCycleSum p c (B + 1) α v r := fun r hr => by
      have hmem_a : (fun u : I => A ⟨r, hr⟩ u) ∈ Φ '' Δ := by
        refine ⟨(fun _ => 0, fun s => if s = ⟨r, hr⟩ then 1 else 0),
          ⟨fun _ => le_rfl, fun s => by dsimp; split_ifs <;> norm_num, by simp⟩, ?_⟩
        ext u; simp only [Φ, zero_add]
        rw [Finset.sum_eq_single ⟨r, hr⟩]
        · simp
        · intro s _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ (⟨r, hr⟩ : J)) hnot
      have hs := hsep _ hmem_a
      have hrmod : r % p ^ B ∈ coprimeModP p B := by
        simpa [show B + 1 - 1 = B by omega] using mod_pred_mem_coprimeModP hp (by omega : 2 ≤ B + 1) hr
      have hsum_eq : ∑ u : I, x u * A ⟨r, hr⟩ u =
          klCycleSum p c (B + 1) α v r - μ * v (r % p ^ B) := by
        have hkl := klCycleSum_eq_sum_klMatrixCoeff p c (B + 1) α v r
        simp only [show B + 1 - 1 = B by omega] at hkl
        rw [hkl, ← Finset.sum_coe_sort (coprimeModP p B)]
        have h1 : ∑ u : I, x u * A ⟨r, hr⟩ u =
            (∑ u : I, klMatrixCoeff p c (B + 1) α r u.1 * v u.1) -
              μ * ∑ u : I, (if r % p ^ B = u.1 then v u.1 else 0) := by
          calc _ = ∑ u : I, (klMatrixCoeff p c (B + 1) α r u.1 * v u.1 -
                    μ * (if r % p ^ B = u.1 then v u.1 else 0)) :=
                  Finset.sum_congr rfl fun u _ => by
                    simp only [A, v, dite_eq_left u.2]; split_ifs <;> ring
            _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [h1]
        have h2 : ∑ u : I, (if r % p ^ B = u.1 then v u.1 else 0) = v (r % p ^ B) := by
          rw [Finset.sum_eq_single ⟨r % p ^ B, hrmod⟩]
          · simp
          · intro u _ hne; split_ifs with he
            · exfalso; exact hne (Subtype.ext he.symm)
            · rfl
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [h2]
      linarith
    have hadm : μ ∈ klBellmanAdmissible p c B α := ⟨v, hv_pos, hsub⟩
    have hle : μ ≤ klBellmanRadius p c B α := le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc hB hα) hadm
    linarith
  -- Extract primal measure from `0 ∈ Φ '' Δ`.
  rcases h0_mem with ⟨⟨y, w⟩, ⟨hy_nn, hw_nn, hsum1⟩, hΦ0⟩
  have hW_pos : 0 < ∑ r : J, w r := by
    have hW_nn : 0 ≤ ∑ r : J, w r := Finset.sum_nonneg fun r _ => hw_nn r
    rcases lt_or_eq_of_le hW_nn with hpos | heq
    · exact hpos
    · exfalso
      have hw0 : ∀ r : J, w r = 0 := fun r =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hw_nn s)).mp heq.symm r (Finset.mem_univ r)
      have hy0 : ∀ u : I, y u = 0 := fun u => by
        have h0 := congrFun hΦ0 u; simp [Φ, hw0] at h0; exact h0
      have : (∑ u : I, y u) + (∑ r : J, w r) = 0 := by simp [hy0, hw0]
      linarith
  set W : ℝ := ∑ r : J, w r
  let ν : ℕ → ℕ → ℝ := fun k r =>
    if k = B + 1 then
      (if h : r ∈ coprimeModP p (B + 1) then w ⟨r, h⟩ / W else 0)
    else
      ∑ s ∈ (coprimeModP p (B + 1)).filter (fun s => s % p ^ k = r),
        (if h : s ∈ coprimeModP p (B + 1) then w ⟨s, h⟩ / W else 0)
  have hν_nn : ∀ k : ℕ, 1 ≤ k → k ≤ B + 1 → ∀ r ∈ coprimeModP p k, 0 ≤ ν k r := fun k _ _ r _ => by
    dsimp [ν]; split_ifs with hkB hr
    · exact div_nonneg (hw_nn ⟨r, hr⟩) hW_pos.le
    · exact le_rfl
    · refine Finset.sum_nonneg fun s hs => ?_
      have hs' := (Finset.mem_filter.mp hs).1
      rw [dite_eq_left hs']; exact div_nonneg (hw_nn ⟨s, hs'⟩) hW_pos.le
  have hν_sum : ∀ k : ℕ, 1 ≤ k → k ≤ B + 1 → ∑ r ∈ coprimeModP p k, ν k r = 1 := fun k hk hle => by
    have hsum_eq1 : ∑ r ∈ coprimeModP p (B + 1),
        (if h : r ∈ coprimeModP p (B + 1) then w ⟨r, h⟩ / W else 0) = 1 := by
      have : ∑ r ∈ coprimeModP p (B + 1),
          (if h : r ∈ coprimeModP p (B + 1) then w ⟨r, h⟩ / W else 0) =
          (∑ r : J, w r) / W := by
        rw [← Finset.sum_coe_sort (coprimeModP p (B + 1)), Finset.sum_div]
        refine Finset.sum_nbij id (fun x _ => Finset.mem_univ x) (fun _ _ _ _ h => h)
          (fun x _ => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x), rfl⟩) (fun r _ => by simp [r.2])
      rw [this, div_self hW_pos.ne']
    by_cases hkB : k = B + 1
    · subst hkB; simpa [ν] using hsum_eq1
    · simp only [ν, hkB, ↓reduceIte]
      rw [← sum_filter_mod_eq hp hk hle]
      exact hsum_eq1
  have hν_proj : ∀ k : ℕ, 1 ≤ k → k ≤ B → ∀ u ∈ coprimeModP p k,
      ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u), ν (k + 1) r = ν k u := by
    intro k hk hkB u _
    have hkne : k ≠ B + 1 := by omega
    by_cases htop : k = B
    · subst htop; simp [ν]
    · have hk1ne : k + 1 ≠ B + 1 := by omega
      simp only [ν, hkne, hk1ne, ↓reduceIte]
      have hdisj : ((coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u) : Set ℕ).PairwiseDisjoint
          (fun r => (coprimeModP p (B + 1)).filter (fun s => s % p ^ (k + 1) = r)) := by
        intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun s hs₁ hs₂ => ?_
        exact hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)
      rw [← Finset.sum_biUnion hdisj]
      congr 1; ext s; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨r, ⟨_, hrm⟩, hsB, hsm⟩
        refine ⟨hsB, ?_⟩
        rw [← hrm, ← hsm, Nat.mod_mod_of_dvd s (Nat.pow_dvd_pow p (by omega : k ≤ k + 1))]
      · rintro ⟨hsB, hsm⟩
        have hrm_mem : s % p ^ (k + 1) ∈ coprimeModP p (k + 1) := by
          rw [coprimeModP_mem_iff] at hsB ⊢
          refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
          rw [Nat.mod_mod_of_dvd s (dvd_pow_self p (by omega))]; exact hsB.2
        refine ⟨s % p ^ (k + 1), ⟨hrm_mem, ?_⟩, hsB, rfl⟩
        rw [Nat.mod_mod_of_dvd s (Nat.pow_dvd_pow p (by omega : k ≤ k + 1))]; exact hsm
  have hsub_top : ∀ u ∈ coprimeModP p B,
      ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α r u ≤ μ * ν B u := by
    intro u hu
    have h0 := congrFun hΦ0 ⟨u, hu⟩
    simp only [Φ, Pi.zero_apply] at h0
    have hle0 : ∑ r : J, w r * A r ⟨u, hu⟩ ≤ 0 := by linarith [hy_nn ⟨u, hu⟩]
    have hsplit : ∑ r : J, w r * A r ⟨u, hu⟩ =
        (∑ r : J, w r * klMatrixCoeff p c (B + 1) α r.1 u) -
          μ * ∑ r : J, (if r.1 % p ^ B = u then w r else 0) := by
      calc _ = ∑ r : J, (w r * klMatrixCoeff p c (B + 1) α r.1 u -
                μ * (if r.1 % p ^ B = u then w r else 0)) :=
              Finset.sum_congr rfl fun r _ => by simp only [A]; split_ifs <;> ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit] at hle0
    have hdiv := div_le_div_of_nonneg_right (show ∑ r : J, w r * klMatrixCoeff p c (B + 1) α r.1 u ≤
      μ * ∑ r : J, (if r.1 % p ^ B = u then w r else 0) by linarith) hW_pos.le
    have hlhs : ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α r u =
        (∑ r : J, w r * klMatrixCoeff p c (B + 1) α r.1 u) / W := by
      rw [← Finset.sum_coe_sort (coprimeModP p (B + 1)), Finset.sum_div]
      refine Finset.sum_nbij id (fun x _ => Finset.mem_univ x) (fun _ _ _ _ h => h)
        (fun x _ => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x), rfl⟩) (fun r _ => by simp [ν, r.2]; ring)
    have hrhs : μ * ν B u = μ * (∑ r : J, (if r.1 % p ^ B = u then w r else 0)) / W := by
      have hneB : B ≠ B + 1 := by omega
      simp only [ν, hneB, ↓reduceIte, Finset.sum_filter]
      have hsum_d : ∑ r ∈ coprimeModP p (B + 1),
            (if r % p ^ B = u then (if h : r ∈ coprimeModP p (B + 1) then w ⟨r, h⟩ / W else 0) else 0) =
          (∑ r : J, (if r.1 % p ^ B = u then w r else 0)) / W := by
        rw [← Finset.sum_coe_sort (coprimeModP p (B + 1)), Finset.sum_div]
        refine Finset.sum_nbij id (fun x _ => Finset.mem_univ x) (fun _ _ _ _ h => h)
          (fun x _ => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x), rfl⟩) (fun r _ => by by_cases h : r.1 % p ^ B = u <;> simp [h, r.2])
      rw [hsum_d, mul_div_assoc]
    rw [hlhs, hrhs]; exact hdiv
  have hsub_all : ∀ k : ℕ, 1 ≤ k → k ≤ B → ∀ u ∈ coprimeModP p k,
      ∑ r ∈ coprimeModP p (k + 1), ν (k + 1) r * klMatrixCoeff p c (k + 1) α r u ≤ μ * ν k u := by
    intro k hk hkB
    obtain ⟨d, hd⟩ : ∃ d : ℕ, B = k + d := ⟨B - k, by omega⟩
    induction d generalizing k with
    | zero => rw [show k = B by omega]; exact hsub_top
    | succ d ih =>
        have ih_next := ih (k + 1) (by omega) (by omega) (by omega)
        intro u hu
        have hsum_v : ∑ v ∈ (coprimeModP p (k + 1)).filter (fun v => v % p ^ k = u),
              ∑ r ∈ coprimeModP p (k + 2), ν (k + 2) r * klMatrixCoeff p c (k + 2) α r v ≤
            ∑ v ∈ (coprimeModP p (k + 1)).filter (fun v => v % p ^ k = u), μ * ν (k + 1) v :=
          Finset.sum_le_sum fun v hv => ih_next v (Finset.mem_filter.mp hv).1
        rw [← Finset.mul_sum, hν_proj k hk hkB u hu] at hsum_v
        rw [Finset.sum_comm] at hsum_v
        have hlhs_eq : ∑ r ∈ coprimeModP p (k + 2),
              ∑ v ∈ (coprimeModP p (k + 1)).filter (fun v => v % p ^ k = u),
                ν (k + 2) r * klMatrixCoeff p c (k + 2) α r v =
            ∑ s ∈ coprimeModP p (k + 1), ν (k + 1) s * klMatrixCoeff p c (k + 1) α s u := by
          calc _ = ∑ r ∈ coprimeModP p (k + 2),
                    ν (k + 2) r * klMatrixCoeff p c (k + 1) α (r % p ^ (k + 1)) u :=
                  Finset.sum_congr rfl fun r hr => by
                    rw [← Finset.mul_sum, klMatrixCoeff_fiber_sum hp hp_odd hc hk hα hr hu]
            _ = ∑ s ∈ coprimeModP p (k + 1),
                  ∑ r ∈ (coprimeModP p (k + 2)).filter (fun r => r % p ^ (k + 1) = s),
                    ν (k + 2) r * klMatrixCoeff p c (k + 1) α (r % p ^ (k + 1)) u :=
                sum_filter_mod_eq hp (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ k + 2)
            _ = ∑ s ∈ coprimeModP p (k + 1),
                  (∑ r ∈ (coprimeModP p (k + 2)).filter (fun r => r % p ^ (k + 1) = s), ν (k + 2) r) *
                    klMatrixCoeff p c (k + 1) α s u :=
                Finset.sum_congr rfl fun s _ => by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr => ?_
                  rw [(Finset.mem_filter.mp hr).2]
            _ = _ := Finset.sum_congr rfl fun s hs => by
                  rw [hν_proj (k + 1) (by omega) (by omega) s hs]
        linarith
  exact ⟨ν, hν_nn, hν_sum, hν_proj, hsub_all⟩

/-! ## 3. Diagonal Compactness, Variational Lower Bound, & Moment Inequality -/

/-- **Optimal Projective Sub-Eigenmeasure Existence (`0` Axioms):**
Extracts a single consistent projective probability system `ν_*` attaining
`μ = feketeKrasikovFloor p α * kirchhoffLamP p α`. -/
theorem exists_optimal_projective_subeigen_system {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∃ ν : ℕ → ℕ → ℝ,
      IsProjectiveProbSystem p ν ∧
      IsSubEigenSystem p c α (feketeKrasikovFloor p α * kirchhoffLamP p α) ν := by
  let μseq : ℕ → ℝ := fun n => klBellmanRadius p c (n + 1) α + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hfin : ∀ n : ℕ, ∃ ν : ℕ → ℕ → ℝ,
      (∀ k : ℕ, 1 ≤ k → k ≤ n + 2 → ∀ r ∈ coprimeModP p k, 0 ≤ ν k r) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n + 2 → ∑ r ∈ coprimeModP p k, ν k r = 1) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n + 1 → ∀ u ∈ coprimeModP p k,
        ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u), ν (k + 1) r = ν k u) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n + 1 → ∀ u ∈ coprimeModP p k,
        ∑ r ∈ coprimeModP p (k + 1), ν (k + 1) r * klMatrixCoeff p c (k + 1) α r u ≤
          μseq n * ν k u) := fun n =>
    finite_bellman_primal_subeigen_measure hp hp_odd hc (by omega : 1 ≤ n + 1) hα
      (by dsimp [μseq]; linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity])
  choose νseq hνnn hνsum hνproj hνsub using hfin
  let fseq : ℕ → (ℕ × ℕ → ℝ) := fun n idx =>
    if 1 ≤ idx.1 ∧ idx.1 ≤ n + 2 ∧ idx.2 ∈ coprimeModP p idx.1 then νseq n idx.1 idx.2 else 0
  have hf_mem : ∀ n : ℕ, fseq n ∈ Set.univ.pi (fun _ : ℕ × ℕ => Set.Icc (0 : ℝ) 1) := by
    intro n idx _
    dsimp [fseq]; split_ifs with h
    · refine ⟨hνnn n idx.1 h.1 h.2.1 idx.2 h.2.2, ?_⟩
      have hle := Finset.single_le_sum (fun s hs => hνnn n idx.1 h.1 h.2.1 s hs) h.2.2
      linarith [hνsum n idx.1 h.1 h.2.1]
    · exact ⟨le_rfl, zero_le_one⟩
  have hcomp : IsCompact (Set.univ.pi (fun _ : ℕ × ℕ => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g, hg_mem, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hf_mem
  have hpt_tend : ∀ k r : ℕ, Tendsto (fun m : ℕ => fseq (φ m) (k, r)) atTop (nhds (g (k, r))) :=
    fun k r => (continuous_apply (k, r)).continuousAt.tendsto.comp hφ_tend
  have hfev : ∀ (k r : ℕ), 1 ≤ k → r ∈ coprimeModP p k →
      Tendsto (fun m : ℕ => νseq (φ m) k r) atTop (nhds (g (k, r))) := fun k r hk hr => by
    refine (hpt_tend k r).congr' ?_
    refine Filter.eventually_atTop.mpr ⟨k, fun m hm => ?_⟩
    have hφge : k ≤ φ m := hm.trans (hφ_mono.id_le m)
    simp [fseq, hk, show k ≤ φ m + 2 by omega, hr]
  have hμ_tend : Tendsto (fun m : ℕ => μseq (φ m)) atTop
      (nhds (feketeKrasikovFloor p α * kirchhoffLamP p α)) := by
    have h1 := ((klBellmanRadius_iSup_and_tendsto_fekete hp hp_odd hc hα).2).comp
      (tendsto_add_atTop_nat 1 |>.comp hφ_mono.tendsto_atTop)
    have h2 : Tendsto (fun m : ℕ => (1 : ℝ) / ((φ m + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
    simpa [μseq, add_zero] using h1.add h2
  let νstar : ℕ → ℕ → ℝ := fun k r => g (k, r)
  refine ⟨νstar, ?_, ?_⟩
  · refine ⟨fun k hk r _ => (hg_mem (k, r) (Set.mem_univ _)).1, ?_, ?_⟩
    · intro k hk
      have hs := tendsto_finset_sum_loc (coprimeModP p k) (fun r m => νseq (φ m) k r) (fun r => g (k, r))
        (fun r hr => hfev k r hk hr)
      have hc1 : ∀ᶠ m in atTop, ∑ r ∈ coprimeModP p k, νseq (φ m) k r = 1 :=
        Filter.eventually_atTop.mpr ⟨k, fun m hm =>
          hνsum (φ m) k hk (by have hφge : k ≤ φ m := hm.trans (hφ_mono.id_le m); omega)⟩
      exact tendsto_nhds_unique hs (tendsto_const_nhds.congr' (hc1.mono fun _ h => h.symm))
    · intro k hk u hu
      have hs := tendsto_finset_sum_loc ((coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u))
        (fun r m => νseq (φ m) (k + 1) r) (fun r => g (k + 1, r))
        (fun r hr => hfev (k + 1) r (by omega) (Finset.mem_filter.mp hr).1)
      have hsr := hfev k u hk hu
      have heq_ev : ∀ᶠ m in atTop,
          ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u), νseq (φ m) (k + 1) r =
            νseq (φ m) k u :=
        Filter.eventually_atTop.mpr ⟨k, fun m hm =>
          hνproj (φ m) k hk (by have hφge : k ≤ φ m := hm.trans (hφ_mono.id_le m); omega) u hu⟩
      exact tendsto_nhds_unique hs (hsr.congr' (heq_ev.mono fun _ h => h.symm))
  · intro k hk u hu
    have hlhs := tendsto_finset_sum_loc (coprimeModP p (k + 1))
      (fun r m => νseq (φ m) (k + 1) r * klMatrixCoeff p c (k + 1) α r u)
      (fun r => g (k + 1, r) * klMatrixCoeff p c (k + 1) α r u)
      (fun r hr => (hfev (k + 1) r (by omega) hr).mul tendsto_const_nhds)
    have hrhs := hμ_tend.mul (hfev k u hk hu)
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    exact Filter.eventually_atTop.mpr ⟨k, fun m hm =>
      hνsub (φ m) k hk (by have hφge : k ≤ φ m := hm.trans (hφ_mono.id_le m); omega) u hu⟩

/-- **Sub-Eigenmeasure Moment Bound (`0` Axioms):**
Every `IsProjectiveProbSystem` with `IsSubEigenSystem p c α μ ν` satisfies
`∑ r ∈ R_{1+m}, ν (1+m) r * klLiftIter p c α 1 (fun _ => 1) m r ≤ μ ^ m` for all `m : ℕ`. -/
theorem subeigen_system_klLiftIter_moment_le {p : ℕ} {c : ℤ} {α μ : ℝ}
    (hp : p.Prime) (hα : 0 < α) {ν : ℕ → ℕ → ℝ}
    (hproj : IsProjectiveProbSystem p ν) (hsub : IsSubEigenSystem p c α μ ν) :
    ∀ m : ℕ, ∑ r ∈ coprimeModP p (1 + m),
      ν (1 + m) r * klLiftIter p c α 1 (fun _ => 1) m r ≤ μ ^ m
  | 0 => by simp [klLiftIter, hproj.sum_one 1 le_rfl]
  | m + 1 => by
      have ih := subeigen_system_klLiftIter_moment_le hp hα hproj hsub m
      have hμ_nn : 0 ≤ μ := by
        have h1 := hsub 1 le_rfl
        have hsum_le : ∑ u ∈ coprimeModP p 1,
            ∑ r ∈ coprimeModP p 2, ν 2 r * klMatrixCoeff p c 2 α r u ≤
            μ * ∑ u ∈ coprimeModP p 1, ν 1 u := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum h1
        rw [hproj.sum_one 1 le_rfl, mul_one] at hsum_le
        refine (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun r hr => ?_).trans hsum_le
        exact mul_nonneg (hproj.nonneg 2 (by omega) r hr) (klMatrixCoeff_nonneg hp hα r u)
      calc ∑ r ∈ coprimeModP p (1 + (m + 1)),
              ν (1 + (m + 1)) r * klLiftIter p c α 1 (fun _ => 1) (m + 1) r
          = ∑ r ∈ coprimeModP p (1 + m + 1),
              ν (1 + m + 1) r * ∑ u ∈ coprimeModP p (1 + m),
                klMatrixCoeff p c (1 + m + 1) α r u *
                  klLiftIter p c α 1 (fun _ => 1) m u := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have hk := klCycleSum_eq_sum_klMatrixCoeff p c (1 + m + 1) α
                (klLiftIter p c α 1 (fun _ => 1) m) r
              simp only [show 1 + m + 1 - 1 = 1 + m by omega] at hk
              congr 1
        _ = ∑ u ∈ coprimeModP p (1 + m),
              (∑ r ∈ coprimeModP p (1 + m + 1),
                ν (1 + m + 1) r * klMatrixCoeff p c (1 + m + 1) α r u) *
                klLiftIter p c α 1 (fun _ => 1) m u := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ ∑ u ∈ coprimeModP p (1 + m),
              (μ * ν (1 + m) u) * klLiftIter p c α 1 (fun _ => 1) m u :=
              Finset.sum_le_sum fun u hu =>
                mul_le_mul_of_nonneg_right (hsub (1 + m) (by omega) u hu)
                  (klLiftIter_nonneg_on hp hα (fun _ _ => zero_le_one) m u hu)
        _ = μ * ∑ u ∈ coprimeModP p (1 + m),
              ν (1 + m) u * klLiftIter p c α 1 (fun _ => 1) m u := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        _ ≤ μ * μ ^ m := mul_le_mul_of_nonneg_left ih hμ_nn
        _ = μ ^ (m + 1) := by rw [pow_succ']

/-- **Variational Lower Bound (`0` Axioms):**
Every projective sub-eigenmeasure `(ν, μ)` satisfies `feketeKrasikovFloor p α * kirchhoffLamP p α ≤ μ`. -/
theorem fekete_mul_lam_le_of_subeigen_system {p : ℕ} {c : ℤ} {α μ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    {ν : ℕ → ℕ → ℝ} (hproj : IsProjectiveProbSystem p ν) (hsub : IsSubEigenSystem p c α μ ν) :
    feketeKrasikovFloor p α * kirchhoffLamP p α ≤ μ := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hμ_nn : 0 ≤ μ := by
    have h1 := subeigen_system_klLiftIter_moment_le hp hα hproj hsub 1
    rw [pow_one] at h1
    exact (Finset.sum_nonneg fun r hr =>
      mul_nonneg (hproj.nonneg 2 (by omega) r hr)
        (klLiftIter_nonneg_on hp hα (fun _ _ => zero_le_one) 1 r hr)).trans h1
  have hmin_le : ∀ M : ℕ, 1 ≤ M →
      (minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ)) * kirchhoffLamP p α ≤ μ := fun M hM => by
    rw [← minSyracuseDensity_eq_one hp hp_odd hc hα]
    have hmom := subeigen_system_klLiftIter_moment_le hp hα hproj hsub M
    have hlb : minSyracuseDensity p c α M * (kirchhoffLamP p α) ^ M ≤
        ∑ r ∈ coprimeModP p (1 + M), ν (1 + M) r * klLiftIter p c α 1 (fun _ => 1) M r := by
      calc _ = (∑ r ∈ coprimeModP p (1 + M), ν (1 + M) r) *
                (minSyracuseDensity p c α M * (kirchhoffLamP p α) ^ M) := by
                rw [hproj.sum_one (1 + M) (by omega), one_mul]
        _ = ∑ r ∈ coprimeModP p (1 + M),
              ν (1 + M) r * (minSyracuseDensity p c α M * (kirchhoffLamP p α) ^ M) := Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum fun r hr => by
              refine mul_le_mul_of_nonneg_left ?_ (hproj.nonneg (1 + M) (by omega) r hr)
              have hm := minSyracuseDensity_le hp (c := c) (α := α) (M := M) hr
              unfold normalizedSyracuseDensity at hm
              exact (le_div_iff₀ (pow_pos hlam_pos M)).mp hm
    have hcomb := hlb.trans hmom
    have hdiv : minSyracuseDensity p c α M ≤ (μ / kirchhoffLamP p α) ^ M := by
      rw [div_pow, le_div_iff₀ (pow_pos hlam_pos M)]; exact hcomb
    have hrp := Real.rpow_le_rpow (minSyracuseDensity_nonneg hp hα) hdiv
      (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    rw [← Real.rpow_natCast (μ / kirchhoffLamP p α) M,
      ← Real.rpow_mul (div_nonneg hμ_nn hlam_pos.le),
      mul_one_div_cancel (by exact_mod_cast (by omega : M ≠ 0)), Real.rpow_one] at hrp
    exact (le_div_iff₀ hlam_pos).mp hrp
  have hsup : feketeKrasikovFloor p α ≤ μ / kirchhoffLamP p α := by
    unfold feketeKrasikovFloor
    exact ciSup_le fun M => (le_div_iff₀ hlam_pos).mpr (hmin_le M.1 M.2)
  exact (le_div_iff₀ hlam_pos).mp hsup

end

end CollatzAnalytic.KrasikovProfiniteFarkasBase

/- APAF Bioinformatics | KrasikovProfiniteFarkasBase.lean | Approved | 2026-12-24 -/
