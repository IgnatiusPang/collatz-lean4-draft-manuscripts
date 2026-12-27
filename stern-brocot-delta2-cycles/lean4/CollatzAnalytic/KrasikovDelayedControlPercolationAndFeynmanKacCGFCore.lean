/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFBase

/-!
# Exact Uniform-Lift Feynman-Kac CGF & Universal Root Lower Bound `β_*(B) ≥ 1` (`SB #700` Core)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub
imports; zero private helper clones), combining `SB #700` Base (Part A: `(B - 2)`-step delayed
control, `C_B` policy-independence, Bellman tower degeneracy, `Z_{B-2}` `t_0`-invariance) with:

1. **Exact left eigenvector** `1^T (diag(S_{p, w_e}^β) P_{unif, row, B}) = E_Haar[S_{p, w_e}^β] · 1^T`
   for ALL `β : ℝ` and `B ≥ 3`, yielding `Λ_{unif, B}(β) = log E_Haar[S_{p, w_e}^β]`.
2. **Certified exact rational values:** `ρ_unif(0) = 1`, `ρ_unif(1) = 1`,
   `ρ_unif(2) = 9/7` for `(3, 1)` and `13/7` for `(3, 2)`.
3. **Universal Collatz-Wielandt bounds:** any positive right sub-eigenvector of
   `diag(S^β) P_{unif, row}`, of the Bellman minimum, or of the policy `σ_*` induced by a
   positive eigenvector `v_unif` satisfies `ρ ≤ E_Haar[S^β]` (`log ρ ≤ log E_Haar[S^β]`).
4. **Strict convexity of `β ↦ log E_Haar[S^β]`** (when `S` is non-constant), implying
   unconditionally: `Λ_B(β) < 0` on `(0, 1)`, `ρ_B ≤ 1` at `β = 1`, and **`β_*(B) ≥ 1`**!
5. **Principal declaration:** `krasikov_delayed_control_percolation_and_feynman_kac_cgf_core`.
-/

namespace CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore
open CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleDlog
open CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore
open CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFBase

/-! ## 1. Tilted Feynman-Kac Operators & Exact Haar CGF -/

/-- Exact Haar `β`-moment `E_Haar[S_{p, w_e}^β] = (1 / p) ∑_{r : Fin p} S_{p, w_e}(r)^β`. -/
def haarMomentS (p : ℕ) (w_e β : ℝ) : ℝ :=
  (p : ℝ)⁻¹ * ∑ r : Fin p, (modP2RowSum p w_e r) ^ β

/-- Exact uniform-lift Feynman-Kac cumulant generating function `log E_Haar[S_{p, w_e}^β]`. -/
def haarCGF (p : ℕ) (w_e β : ℝ) : ℝ :=
  Real.log (haarMomentS p w_e β)

/-- Tilted uniform-lift operator `diag(S_{p, w_e}^β) * P_{unif, row, B}`. -/
def tiltedUnifOp (p B : ℕ) (hp : 0 < p) (w_e β : ℝ) (u u' : Fin (p ^ (B - 2))) : ℝ :=
  (modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp⟩) ^ β * pUnifRow p B hp w_e u u'

/-- Tilted fixed-lift operator `S_{p, w_e}(u mod p)^β * L_∞(u + t p^(B-2), u') / S(u mod p)`. -/
def tiltedLiftOp (p B : ℕ) (hp : 0 < p) (w_e β : ℝ) (t : Fin p)
    (u u' : Fin (p ^ (B - 2))) : ℝ :=
  (modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp⟩) ^ β *
    (entryKernelInf p B w_e (u.val + t.val * p ^ (B - 2)) (gPowMod p (B - 1) u'.val) /
      modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp⟩)

/-- Tilted policy operator `diag(S_{p, w_e}^β) * P_{σ, row, B}`. -/
def tiltedPolicyOp (p B : ℕ) (hp : 0 < p) (w_e β : ℝ) (σ : Fin (p ^ (B - 2)) → Fin p)
    (u u' : Fin (p ^ (B - 2))) : ℝ :=
  (modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp⟩) ^ β * pPolicyRow p B hp w_e σ u u'

lemma entryKernelInf_nonneg {p B : ℕ} {w_e : ℝ} (hp : p.Prime)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) (ku u' : ℕ) :
    0 ≤ entryKernelInf p B w_e ku u' := by
  have hd : 0 < p - 1 := by have := hp.two_le; omega
  refine Finset.sum_nonneg fun _ _ => ?_
  unfold entryGeoWeight
  have hinv : 0 ≤ (1 - w_e ^ ((p - 1) * p ^ (B - 1)))⁻¹ :=
    inv_nonneg.mpr (sub_pos.mpr (pow_lt_one₀ hw0.le hw1 (Nat.mul_pos hd (pow_pos hp.pos _)).ne')).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (by exact_mod_cast hp.pos.le) (sub_pos.mpr hw1).le) hinv)
    (pow_nonneg hw0.le _)

lemma tiltedUnifOp_nonneg {p B : ℕ} {w_e β : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) (u u' : Fin (p ^ (B - 2))) :
    0 ≤ tiltedUnifOp p B hp.pos w_e β u u' := by
  have hS : 0 < modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp.pos⟩ :=
    modP2RowSum_pos _ hp hp_odd hprim hnw hw0 hw1
  refine mul_nonneg (Real.rpow_nonneg hS.le β) (div_nonneg ?_ hS.le)
  exact mul_nonneg (inv_nonneg.mpr (by exact_mod_cast hp.pos.le))
    (Finset.sum_nonneg fun _ _ => entryKernelInf_nonneg hp hw0 hw1 _ _)

lemma tiltedPolicyOp_nonneg {p B : ℕ} {w_e β : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) (σ : Fin (p ^ (B - 2)) → Fin p)
    (u u' : Fin (p ^ (B - 2))) :
    0 ≤ tiltedPolicyOp p B hp.pos w_e β σ u u' := by
  have hS : 0 < modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp.pos⟩ :=
    modP2RowSum_pos _ hp hp_odd hprim hnw hw0 hw1
  exact mul_nonneg (Real.rpow_nonneg hS.le β) (div_nonneg (entryKernelInf_nonneg hp hw0 hw1 _ _) hS.le)

lemma haarMomentS_pos {p : ℕ} {w_e : ℝ} (β : ℝ)
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    0 < haarMomentS p w_e β :=
  mul_pos (inv_pos.mpr (by exact_mod_cast hp.pos))
    (Finset.sum_pos (fun r _ => Real.rpow_pos_of_pos (modP2RowSum_pos r hp hp_odd hprim hnw hw0 hw1) β)
      ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩)

lemma haarMomentS_zero {p : ℕ} {w_e : ℝ} (hp : p.Prime) :
    haarMomentS p w_e 0 = 1 := by
  unfold haarMomentS
  simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero)

lemma haarMomentS_one {p : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    haarMomentS p w_e 1 = 1 := by
  unfold haarMomentS; simp only [Real.rpow_one]
  exact entryBand_rowSum_mean_eq_one hp hp_odd hprim hnw hw0 hw1

lemma haarCGF_zero {p : ℕ} {w_e : ℝ} (hp : p.Prime) : haarCGF p w_e 0 = 0 := by
  unfold haarCGF; rw [haarMomentS_zero hp, Real.log_one]

lemma haarCGF_one {p : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    haarCGF p w_e 1 = 0 := by
  unfold haarCGF; rw [haarMomentS_one hp hp_odd hprim hnw hw0 hw1, Real.log_one]

/-- Certified exact `(3, 1)` rational value `ρ_unif(2) = 9 / 7`. -/
theorem haarMomentS_p3_alpha1_two : haarMomentS 3 (1 / 2) 2 = 9 / 7 := by
  have h := entryBand_rowSum_p3_alpha1_exact
  unfold haarMomentS; rw [Fin.sum_univ_three]
  norm_num [h.1, h.2.1, h.2.2]

/-- Certified exact `(3, 2)` rational value `ρ_unif(2) = 13 / 7`. -/
theorem haarMomentS_p3_alpha2_two : haarMomentS 3 (1 / 4) 2 = 13 / 7 := by
  have h := entryBand_rowSum_p3_alpha2_exact
  unfold haarMomentS; rw [Fin.sum_univ_three]
  norm_num [h.1, h.2.1, h.2.2]

/-! ## 2. Exact Left Eigenvector & `Λ_{unif, B}(β) = log E_Haar[S_{p, w_e}^β]` -/

/-- **Exact Left Eigenvector Theorem (Part B.1):**
`1` is an exact left eigenvector of `diag(S_{p, w_e}^β) * P_{unif, row, B}` for ALL `β : ℝ`
and `B ≥ 3`, with exact eigenvalue `haarMomentS p w_e β`. -/
theorem tiltedUnifOp_left_eigenvector {p B : ℕ} {w_e : ℝ} (β : ℝ)
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (u' : Fin (p ^ (B - 2))) :
    ∑ u : Fin (p ^ (B - 2)), tiltedUnifOp p B hp.pos w_e β u u' = haarMomentS p w_e β := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun u : Fin (p ^ (B - 2)) => (⟨u.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p))
      (f := fun u => tiltedUnifOp p B hp.pos w_e β u u') (fun _ _ => Finset.mem_univ _)]
  unfold haarMomentS; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hf : Finset.univ.filter (fun u : Fin (p ^ (B - 2)) =>
        (⟨u.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = r) =
      Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val) := by
    ext u; simp [Fin.ext_iff]
  rw [hf]
  have hcon : ∀ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val),
      tiltedUnifOp p B hp.pos w_e β u u' =
        (modP2RowSum p w_e r) ^ β / modP2RowSum p w_e r * entryKernelUnif p B w_e u u' := by
    intro u hu; unfold tiltedUnifOp pUnifRow
    rw [show (⟨u.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = r from Fin.ext (Finset.mem_filter.mp hu).2]
    ring
  rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum,
      entryBand_unif_left_mod_p2_marginal hp hp_odd hprim hnw hB hw0 hw1 r u']
  have hS : modP2RowSum p w_e r ≠ 0 := (modP2RowSum_pos r hp hp_odd hprim hnw hw0 hw1).ne'
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp [hS, hp_ne]

/-- Exact uniform-lift eigenvalue identification: any positive right eigenvector `(ρ, v)` of
`tiltedUnifOp` satisfies `ρ = haarMomentS p w_e β` and `Real.log ρ = haarCGF p w_e β`. -/
theorem tiltedUnifOp_pos_eigenvector_eq_haar {p B : ℕ} {w_e β ρ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (v : Fin (p ^ (B - 2)) → ℝ) (hv : ∀ u, 0 < v u)
    (hRv : ∀ u, ∑ u' : Fin (p ^ (B - 2)), tiltedUnifOp p B hp.pos w_e β u u' * v u' = ρ * v u) :
    ρ = haarMomentS p w_e β ∧ Real.log ρ = haarCGF p w_e β := by
  have hsum_v : 0 < ∑ u : Fin (p ^ (B - 2)), v u :=
    Finset.sum_pos (fun u _ => hv u) ⟨⟨0, pow_pos hp.pos _⟩, Finset.mem_univ _⟩
  have h1 : ∑ u : Fin (p ^ (B - 2)), ∑ u' : Fin (p ^ (B - 2)),
      tiltedUnifOp p B hp.pos w_e β u u' * v u' = ρ * ∑ u : Fin (p ^ (B - 2)), v u := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => hRv u
  have h2 : ∑ u : Fin (p ^ (B - 2)), ∑ u' : Fin (p ^ (B - 2)),
      tiltedUnifOp p B hp.pos w_e β u u' * v u' =
      haarMomentS p w_e β * ∑ u' : Fin (p ^ (B - 2)), v u' := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [← Finset.sum_mul, tiltedUnifOp_left_eigenvector β hp hp_odd hprim hnw hB hw0 hw1 u']
  have hρ : ρ = haarMomentS p w_e β := mul_right_cancel₀ hsum_v.ne' (h1.symm.trans h2)
  exact ⟨hρ, by rw [hρ]; rfl⟩

/-! ## 3. Universal Collatz-Wielandt & Bellman Upper Bounds (Part B.3) -/

/-- General finite-state Collatz-Wielandt inequality: if `M ≥ 0`, `w > 0`, `v > 0`,
`ρ w ≤ M w`, and `M v ≤ μ v`, then `ρ ≤ μ`. -/
theorem cw_subeig_le_supereig {n : ℕ} (hn : 0 < n) (M : Fin n → Fin n → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (w v : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    {ρ μ : ℝ}
    (hsub : ∀ i, ρ * w i ≤ ∑ j : Fin n, M i j * w j)
    (hsup : ∀ i, ∑ j : Fin n, M i j * v j ≤ μ * v i) :
    ρ ≤ μ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => w i / v i) hne
  set c := w i₀ / v i₀
  have hc_pos : 0 < c := div_pos (hw i₀) (hv i₀)
  have hle_all : ∀ j : Fin n, w j ≤ c * v j := fun j =>
    (div_le_iff₀ (hv j)).mp (hi₀ j (Finset.mem_univ j))
  have hchain : ρ * w i₀ ≤ μ * w i₀ := calc
    ρ * w i₀ ≤ ∑ j : Fin n, M i₀ j * w j := hsub i₀
    _ ≤ ∑ j : Fin n, M i₀ j * (c * v j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle_all j) (hM i₀ j)
    _ = c * ∑ j : Fin n, M i₀ j * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ c * (μ * v i₀) := mul_le_mul_of_nonneg_left (hsup i₀) hc_pos.le
    _ = μ * w i₀ := by simp only [c]; field_simp [(hv i₀).ne']
  exact le_of_mul_le_mul_right hchain (hw i₀)

/-- Average of the `p` fixed-lift tilted operators equals `tiltedUnifOp`. -/
lemma avg_tiltedLiftOp_eq_tiltedUnifOp {p B : ℕ} (hp : 0 < p) (w_e β : ℝ)
    (u u' : Fin (p ^ (B - 2))) :
    (p : ℝ)⁻¹ * ∑ t : Fin p, tiltedLiftOp p B hp w_e β t u u' =
      tiltedUnifOp p B hp w_e β u u' := by
  unfold tiltedLiftOp tiltedUnifOp pUnifRow entryKernelUnif
  rw [← Finset.mul_sum, ← Finset.sum_div]; ring

/-- Any positive right sub-eigenvector `ρ * v ≤ tiltedUnifOp * v` satisfies
`ρ ≤ haarMomentS p w_e β` (and `log ρ ≤ haarCGF p w_e β` for `ρ > 0`). -/
theorem tiltedUnifOp_subeig_le_haar {p B : ℕ} {w_e β ρ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (v : Fin (p ^ (B - 2)) → ℝ) (hv : ∀ u, 0 < v u)
    (hsub : ∀ u, ρ * v u ≤ ∑ u' : Fin (p ^ (B - 2)), tiltedUnifOp p B hp.pos w_e β u u' * v u') :
    ρ ≤ haarMomentS p w_e β ∧ (0 < ρ → Real.log ρ ≤ haarCGF p w_e β) := by
  have hsum_v : 0 < ∑ u : Fin (p ^ (B - 2)), v u :=
    Finset.sum_pos (fun u _ => hv u) ⟨⟨0, pow_pos hp.pos _⟩, Finset.mem_univ _⟩
  have hle : ρ * ∑ u : Fin (p ^ (B - 2)), v u ≤ haarMomentS p w_e β * ∑ u : Fin (p ^ (B - 2)), v u := by
    calc ρ * ∑ u : Fin (p ^ (B - 2)), v u
        = ∑ u : Fin (p ^ (B - 2)), ρ * v u := Finset.mul_sum ..
      _ ≤ ∑ u : Fin (p ^ (B - 2)), ∑ u' : Fin (p ^ (B - 2)),
            tiltedUnifOp p B hp.pos w_e β u u' * v u' := Finset.sum_le_sum fun u _ => hsub u
      _ = ∑ u' : Fin (p ^ (B - 2)),
            (∑ u : Fin (p ^ (B - 2)), tiltedUnifOp p B hp.pos w_e β u u') * v u' := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
      _ = haarMomentS p w_e β * ∑ u' : Fin (p ^ (B - 2)), v u' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ => ?_
          rw [tiltedUnifOp_left_eigenvector β hp hp_odd hprim hnw hB hw0 hw1 u']
  have hρ : ρ ≤ haarMomentS p w_e β := le_of_mul_le_mul_right hle hsum_v
  exact ⟨hρ, fun hρ0 => Real.log_le_log hρ0 hρ⟩

/-- **Universal Bellman Sub-Eigenvector Bound (Part B.3a):**
Any positive `v > 0` satisfying `ρ * v u ≤ (tiltedLiftOp t v) u` for all `u, t` satisfies
`ρ ≤ haarMomentS p w_e β` (and `log ρ ≤ haarCGF p w_e β` for `ρ > 0`). -/
theorem bellman_subeig_le_haar {p B : ℕ} {w_e β ρ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (v : Fin (p ^ (B - 2)) → ℝ) (hv : ∀ u, 0 < v u)
    (hbell : ∀ (u : Fin (p ^ (B - 2))) (t : Fin p),
      ρ * v u ≤ ∑ u' : Fin (p ^ (B - 2)), tiltedLiftOp p B hp.pos w_e β t u u' * v u') :
    ρ ≤ haarMomentS p w_e β ∧ (0 < ρ → Real.log ρ ≤ haarCGF p w_e β) := by
  refine tiltedUnifOp_subeig_le_haar hp hp_odd hprim hnw hB hw0 hw1 v hv fun u => ?_
  have havg : (p : ℝ)⁻¹ * ∑ t : Fin p, (ρ * v u) ≤
      (p : ℝ)⁻¹ * ∑ t : Fin p, ∑ u' : Fin (p ^ (B - 2)),
        tiltedLiftOp p B hp.pos w_e β t u u' * v u' :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hbell u t)
      (inv_nonneg.mpr (by exact_mod_cast hp.pos.le))
  have hL : (p : ℝ)⁻¹ * ∑ _t : Fin p, (ρ * v u) = ρ * v u := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by exact_mod_cast hp.ne_zero)]
  have hR : (p : ℝ)⁻¹ * ∑ t : Fin p, ∑ u' : Fin (p ^ (B - 2)),
        tiltedLiftOp p B hp.pos w_e β t u u' * v u' =
      ∑ u' : Fin (p ^ (B - 2)), tiltedUnifOp p B hp.pos w_e β u u' * v u' := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [← Finset.sum_mul, ← mul_assoc, avg_tiltedLiftOp_eq_tiltedUnifOp hp.pos w_e β u u']
  linarith [havg, hL, hR]

/-- **Universal Collatz-Wielandt Policy Upper Bound (Part B.3b):**
Given any positive right eigenvector `v_unif > 0` of `tiltedUnifOp`, there EXISTS a policy `σ_*`
(argmin over `t : Fin p`) such that `(tiltedPolicyOp σ_* v_unif) u ≤ haarMomentS * v_unif u`
everywhere, hence ANY positive right sub-eigenvector `w > 0` of `tiltedPolicyOp σ_*` satisfies
`ρ ≤ haarMomentS p w_e β` (and `log ρ ≤ haarCGF p w_e β` for `ρ > 0`). -/
theorem exists_policy_cw_le_haar_of_unif_eig {p B : ℕ} {w_e β : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (v_unif : Fin (p ^ (B - 2)) → ℝ) (hv : ∀ u, 0 < v_unif u) (ρ_unif : ℝ)
    (hRv : ∀ u, ∑ u' : Fin (p ^ (B - 2)), tiltedUnifOp p B hp.pos w_e β u u' * v_unif u' =
      ρ_unif * v_unif u) :
    ∃ σ_star : Fin (p ^ (B - 2)) → Fin p,
      (∀ u, ∑ u' : Fin (p ^ (B - 2)), tiltedPolicyOp p B hp.pos w_e β σ_star u u' * v_unif u' ≤
        haarMomentS p w_e β * v_unif u) ∧
      (∀ (w : Fin (p ^ (B - 2)) → ℝ) (ρ : ℝ), (∀ u, 0 < w u) →
        (∀ u, ρ * w u ≤ ∑ u' : Fin (p ^ (B - 2)),
          tiltedPolicyOp p B hp.pos w_e β σ_star u u' * w u') →
        ρ ≤ haarMomentS p w_e β ∧ (0 < ρ → Real.log ρ ≤ haarCGF p w_e β)) := by
  have hρ_eq : ρ_unif = haarMomentS p w_e β :=
    (tiltedUnifOp_pos_eigenvector_eq_haar hp hp_odd hprim hnw hB hw0 hw1 v_unif hv hRv).1
  have hne_p : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩
  let g : Fin (p ^ (B - 2)) → Fin p → ℝ := fun u t =>
    ∑ u' : Fin (p ^ (B - 2)), tiltedLiftOp p B hp.pos w_e β t u u' * v_unif u'
  have hex : ∀ u : Fin (p ^ (B - 2)), ∃ t : Fin p, g u t ≤ haarMomentS p w_e β * v_unif u := fun u => by
    obtain ⟨t₀, _, ht₀⟩ := Finset.exists_min_image Finset.univ (g u) hne_p
    refine ⟨t₀, ?_⟩
    have hsum_ge : (p : ℝ) * g u t₀ ≤ ∑ t : Fin p, g u t := by
      calc (p : ℝ) * g u t₀ = ∑ _t : Fin p, g u t₀ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ t : Fin p, g u t := Finset.sum_le_sum fun t _ => ht₀ t (Finset.mem_univ t)
    have havg : (p : ℝ)⁻¹ * ∑ t : Fin p, g u t = haarMomentS p w_e β * v_unif u := by
      rw [← hρ_eq, ← hRv u]
      simp only [g]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [← Finset.sum_mul, ← mul_assoc, avg_tiltedLiftOp_eq_tiltedUnifOp hp.pos w_e β u u']
    have hle : g u t₀ ≤ (p : ℝ)⁻¹ * ∑ t : Fin p, g u t := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      calc g u t₀ = (p : ℝ)⁻¹ * ((p : ℝ) * g u t₀) :=
            (inv_mul_cancel_left₀ hp_pos.ne' _).symm
        _ ≤ (p : ℝ)⁻¹ * ∑ t : Fin p, g u t :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hp_pos.le)
    linarith [hle, havg]
  let σ_star : Fin (p ^ (B - 2)) → Fin p := fun u => (hex u).choose
  have hsup : ∀ u, ∑ u' : Fin (p ^ (B - 2)), tiltedPolicyOp p B hp.pos w_e β σ_star u u' * v_unif u' ≤
      haarMomentS p w_e β * v_unif u := fun u => (hex u).choose_spec
  refine ⟨σ_star, hsup, fun w ρ hw hsub => ?_⟩
  have hρ : ρ ≤ haarMomentS p w_e β :=
    cw_subeig_le_supereig (pow_pos hp.pos _) (tiltedPolicyOp p B hp.pos w_e β σ_star)
      (tiltedPolicyOp_nonneg hp hp_odd hprim hnw hw0 hw1 σ_star) w v_unif hw hv hsub hsup
  exact ⟨hρ, fun hρ0 => Real.log_le_log hρ0 hρ⟩

/-! ## 4. Strict Convexity of `haarCGF` & Universal Root Lower Bound `β_*(B) ≥ 1` (Part B.4) -/

/-- **Strict Convexity of `β ↦ haarCGF p w_e β` (via strict weighted AM-GM / Hölder):**
whenever `modP2RowSum p w_e` is non-constant, `haarCGF p w_e` is strictly convex on `ℝ`. -/
theorem haarCGF_strictConvexOn {p : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (hnc : ∃ r₁ r₂ : Fin p, modP2RowSum p w_e r₁ ≠ modP2RowSum p w_e r₂) :
    StrictConvexOn ℝ Set.univ (haarCGF p w_e) := by
  refine ⟨convex_univ, ?_⟩
  intro β₁ _ β₂ _ hne a b ha hb hab
  have hM1 : 0 < haarMomentS p w_e β₁ := haarMomentS_pos β₁ hp hp_odd hprim hnw hw0 hw1
  have hM2 : 0 < haarMomentS p w_e β₂ := haarMomentS_pos β₂ hp hp_odd hprim hnw hw0 hw1
  have hMab : 0 < haarMomentS p w_e (a * β₁ + b * β₂) :=
    haarMomentS_pos _ hp hp_odd hprim hnw hw0 hw1
  let x : Fin p → ℝ := fun r => (modP2RowSum p w_e r) ^ β₁ / haarMomentS p w_e β₁
  let y : Fin p → ℝ := fun r => (modP2RowSum p w_e r) ^ β₂ / haarMomentS p w_e β₂
  have hx_pos : ∀ r, 0 < x r := fun r =>
    div_pos (Real.rpow_pos_of_pos (modP2RowSum_pos r hp hp_odd hprim hnw hw0 hw1) β₁) hM1
  have hy_pos : ∀ r, 0 < y r := fun r =>
    div_pos (Real.rpow_pos_of_pos (modP2RowSum_pos r hp hp_odd hprim hnw hw0 hw1) β₂) hM2
  have hex_ne : ∃ r₀ : Fin p, x r₀ ≠ y r₀ := by
    obtain ⟨r₁, r₂, hr⟩ := hnc
    by_contra hall; push Not at hall
    have heq1 := hall r₁; have heq2 := hall r₂
    have hS1 := modP2RowSum_pos r₁ hp hp_odd hprim hnw hw0 hw1
    have hS2 := modP2RowSum_pos r₂ hp hp_odd hprim hnw hw0 hw1
    have hpow : ∀ r, (modP2RowSum p w_e r) ^ (β₁ - β₂) = haarMomentS p w_e β₁ / haarMomentS p w_e β₂ :=
      fun r => by
        have hSr := modP2RowSum_pos r hp hp_odd hprim hnw hw0 hw1
        have hr_eq : (modP2RowSum p w_e r) ^ β₁ / haarMomentS p w_e β₁ =
            (modP2RowSum p w_e r) ^ β₂ / haarMomentS p w_e β₂ := hall r
        rw [Real.rpow_sub hSr]
        field_simp [hM1.ne', hM2.ne', (Real.rpow_pos_of_pos hSr β₂).ne'] at hr_eq ⊢
        linarith
    have h12 : (modP2RowSum p w_e r₁) ^ (β₁ - β₂) = (modP2RowSum p w_e r₂) ^ (β₁ - β₂) :=
      (hpow r₁).trans (hpow r₂).symm
    have hlog := congrArg Real.log h12
    rw [Real.log_rpow hS1, Real.log_rpow hS2] at hlog
    have hlog_eq : Real.log (modP2RowSum p w_e r₁) = Real.log (modP2RowSum p w_e r₂) :=
      mul_left_cancel₀ (sub_ne_zero.mpr hne) hlog
    exact hr (Real.log_injOn_pos hS1 hS2 hlog_eq)
  obtain ⟨r₀, hr₀⟩ := hex_ne
  have hstrict_r0 : x r₀ ^ a * y r₀ ^ b < a * x r₀ + b * y r₀ := by
    have hlog_ne : Real.log (x r₀) ≠ Real.log (y r₀) := fun heq =>
      hr₀ (Real.log_injOn_pos (hx_pos r₀) (hy_pos r₀) heq)
    have hexp := strictConvexOn_exp.2 (Set.mem_univ (Real.log (x r₀)))
      (Set.mem_univ (Real.log (y r₀))) hlog_ne ha hb hab
    simp only [smul_eq_mul, Real.exp_log (hx_pos r₀), Real.exp_log (hy_pos r₀)] at hexp
    have hLlog : Real.exp (a * Real.log (x r₀) + b * Real.log (y r₀)) = x r₀ ^ a * y r₀ ^ b := by
      rw [Real.exp_add, mul_comm a, mul_comm b, ← Real.rpow_def_of_pos (hx_pos r₀),
          ← Real.rpow_def_of_pos (hy_pos r₀)]
    rwa [hLlog] at hexp
  have hsum_le : ∑ r : Fin p, x r ^ a * y r ^ b < ∑ r : Fin p, (a * x r + b * y r) :=
    Finset.sum_lt_sum
      (fun r _ => Real.geom_mean_le_arith_mean2_weighted ha.le hb.le (hx_pos r).le (hy_pos r).le hab)
      ⟨r₀, Finset.mem_univ r₀, hstrict_r0⟩
  have hL : (p : ℝ)⁻¹ * ∑ r : Fin p, x r ^ a * y r ^ b =
      haarMomentS p w_e (a * β₁ + b * β₂) /
        (haarMomentS p w_e β₁ ^ a * haarMomentS p w_e β₂ ^ b) := by
    have hterm : ∀ r : Fin p, x r ^ a * y r ^ b =
        (modP2RowSum p w_e r) ^ (a * β₁ + b * β₂) /
          (haarMomentS p w_e β₁ ^ a * haarMomentS p w_e β₂ ^ b) := fun r => by
      have hSr := modP2RowSum_pos r hp hp_odd hprim hnw hw0 hw1
      simp only [x, y]
      rw [Real.div_rpow (Real.rpow_pos_of_pos hSr β₁).le hM1.le,
          Real.div_rpow (Real.rpow_pos_of_pos hSr β₂).le hM2.le,
          ← Real.rpow_mul hSr.le, ← Real.rpow_mul hSr.le,
          div_mul_div_comm, ← Real.rpow_add hSr, mul_comm β₁ a, mul_comm β₂ b]
    rw [Finset.sum_congr rfl (fun r _ => hterm r), ← Finset.sum_div]
    show (p : ℝ)⁻¹ * ((∑ r : Fin p, (modP2RowSum p w_e r) ^ (a * β₁ + b * β₂)) /
        (haarMomentS p w_e β₁ ^ a * haarMomentS p w_e β₂ ^ b)) =
      ((p : ℝ)⁻¹ * ∑ r : Fin p, (modP2RowSum p w_e r) ^ (a * β₁ + b * β₂)) /
        (haarMomentS p w_e β₁ ^ a * haarMomentS p w_e β₂ ^ b)
    ring
  have hR : (p : ℝ)⁻¹ * ∑ r : Fin p, (a * x r + b * y r) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hx1 : (p : ℝ)⁻¹ * ∑ r : Fin p, x r = 1 := by
      simp only [x, ← Finset.sum_div, ← mul_div_assoc]
      exact div_self hM1.ne'
    have hy1 : (p : ℝ)⁻¹ * ∑ r : Fin p, y r = 1 := by
      simp only [y, ← Finset.sum_div, ← mul_div_assoc]
      exact div_self hM2.ne'
    calc (p : ℝ)⁻¹ * (a * ∑ r : Fin p, x r + b * ∑ r : Fin p, y r)
        = a * ((p : ℝ)⁻¹ * ∑ r : Fin p, x r) + b * ((p : ℝ)⁻¹ * ∑ r : Fin p, y r) := by ring
      _ = a * 1 + b * 1 := by rw [hx1, hy1]
      _ = 1 := by linarith
  have hrat_lt : haarMomentS p w_e (a * β₁ + b * β₂) /
      (haarMomentS p w_e β₁ ^ a * haarMomentS p w_e β₂ ^ b) < 1 := by
    have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.pos)
    have hmul_lt := mul_lt_mul_of_pos_left hsum_le hp_inv_pos
    linarith [hmul_lt, hL, hR]
  have hdenom_pos : 0 < haarMomentS p w_e β₁ ^ a * haarMomentS p w_e β₂ ^ b :=
    mul_pos (Real.rpow_pos_of_pos hM1 a) (Real.rpow_pos_of_pos hM2 b)
  have hprod_lt : haarMomentS p w_e (a * β₁ + b * β₂) <
      haarMomentS p w_e β₁ ^ a * haarMomentS p w_e β₂ ^ b := (div_lt_one hdenom_pos).mp hrat_lt
  have hlog_lt := Real.log_lt_log hMab hprod_lt
  rw [Real.log_mul (Real.rpow_pos_of_pos hM1 a).ne' (Real.rpow_pos_of_pos hM2 b).ne',
      Real.log_rpow hM1, Real.log_rpow hM2] at hlog_lt
  exact hlog_lt

/-- **Unconditional Negative CGF on `(0, 1)` & Root Lower Bound `β_* ≥ 1` (Part B.4):**
For any non-constant `modP2RowSum p w_e` and any function `Λ : ℝ → ℝ` bounded above by
`haarCGF p w_e`:
1. `haarCGF p w_e β < 0` and `Λ β < 0` for all `β ∈ (0, 1)`,
2. `Λ 1 ≤ 0` (so `ρ_B ≤ 1` at `β = 1`),
3. Every positive root `β_* > 0` with `Λ β_* = 0` satisfies **`1 ≤ β_*`**. -/
theorem cgf_neg_and_root_ge_one {p : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (hnc : ∃ r₁ r₂ : Fin p, modP2RowSum p w_e r₁ ≠ modP2RowSum p w_e r₂)
    (Λ : ℝ → ℝ) (hΛ : ∀ β : ℝ, Λ β ≤ haarCGF p w_e β) :
    (∀ β : ℝ, 0 < β → β < 1 → haarCGF p w_e β < 0 ∧ Λ β < 0) ∧
    Λ 1 ≤ 0 ∧
    (∀ β_star : ℝ, 0 < β_star → Λ β_star = 0 → 1 ≤ β_star) := by
  have hsc := haarCGF_strictConvexOn hp hp_odd hprim hnw hw0 hw1 hnc
  have h0 : haarCGF p w_e 0 = 0 := haarCGF_zero hp
  have h1 : haarCGF p w_e 1 = 0 := haarCGF_one hp hp_odd hprim hnw hw0 hw1
  have hneg : ∀ β : ℝ, 0 < β → β < 1 → haarCGF p w_e β < 0 ∧ Λ β < 0 := fun β hβ0 hβ1 => by
    have hlt := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by norm_num)
      (by linarith : 0 < 1 - β) hβ0 (by linarith : (1 - β) + β = 1)
    have hcomb : (1 - β) * 0 + β * 1 = β := by ring
    simp only [smul_eq_mul] at hlt
    rw [hcomb, h0, h1] at hlt
    have hcgf_lt : haarCGF p w_e β < 0 := by linarith
    exact ⟨hcgf_lt, lt_of_le_of_lt (hΛ β) hcgf_lt⟩
  have hΛ1 : Λ 1 ≤ 0 := by linarith [hΛ 1, h1]
  have hroot : ∀ β_star : ℝ, 0 < β_star → Λ β_star = 0 → 1 ≤ β_star := fun β_star hpos hzero => by
    by_contra hlt; push Not at hlt
    linarith [(hneg β_star hpos hlt).2, hzero]
  exact ⟨hneg, hΛ1, hroot⟩

theorem modP2RowSum_p3_alpha1_nonconst :
    ∃ r₁ r₂ : Fin 3, modP2RowSum 3 (1 / 2) r₁ ≠ modP2RowSum 3 (1 / 2) r₂ := by
  have h := entryBand_rowSum_p3_alpha1_exact
  exact ⟨0, 1, by linarith [h.1, h.2.1]⟩

theorem modP2RowSum_p3_alpha2_nonconst :
    ∃ r₁ r₂ : Fin 3, modP2RowSum 3 (1 / 4) r₁ ≠ modP2RowSum 3 (1 / 4) r₂ := by
  have h := entryBand_rowSum_p3_alpha2_exact
  exact ⟨0, 1, by linarith [h.1, h.2.1]⟩

/-! ## 5. Principal Bundled Theorem (`SB #700`) -/

/-- **Principal Declaration (`SB #700`, `collatz_conjecture_closed = false`).**
Unconditional Wave L17 Side-A theorem bundling:
1. Exact `(B - 2)`-step delayed-control `mod p^2` invariance (`m ≤ B - 3`) and shift
   `u_{B-2}^{(t_0)} ≡ u_{B-2}^{(0)} + t_0 · p · 2^{-∑ j_ℓ} ≡ u_{B-2}^{(0)} + t_0 · p · 2^{S_net} (mod p^2)`,
2. Exact intermediate-policy independence of `C_B`, Bellman tower child degeneracy for
   `1 ≤ k ≤ B - 2`, and `Z_{B-2}(u_0, t_0)` `t_0`-invariance,
3. Exact left eigenvector `1^T (diag(S^β) P_{unif, row}) = E_Haar[S^β] · 1^T`, exact rational
   moments `ρ_unif(0) = ρ_unif(1) = 1`, `ρ_unif(2) = 9/7` (`(3, 1)`), `13/7` (`(3, 2)`),
4. Universal Collatz-Wielandt / Bellman upper bound `ρ ≤ E_Haar[S^β]`, strict convexity of
   `β ↦ log E_Haar[S^β]`, `Λ_B(β) < 0` on `(0, 1)`, `Λ_B(1) ≤ 0`, and **`β_*(B) ≥ 1`**. -/
theorem krasikov_delayed_control_percolation_and_feynman_kac_cgf_core :
    (∀ {p B : ℕ} (_hp : p.Prime), p % 2 = 1 → 3 ≤ B →
      ∀ (t0 : ℤ) (u_a u_b t_a t_b : ℕ → ℤ) (j_seq s_seq : ℕ → ℕ),
        u_a 0 = u_b 0 → t_a 0 = t0 → t_b 0 = 0 →
        (∀ ℓ < B - 2, ValidCoupledStep p B (u_a ℓ) (t_a ℓ) (u_b ℓ) (t_b ℓ)
          (u_a (ℓ + 1)) (u_b (ℓ + 1)) (j_seq ℓ) (s_seq ℓ)) →
        (∀ ℓ < B - 2, j_seq ℓ ≤ (p - 1) * (s_seq ℓ + 1)) →
        (∀ m ≤ B - 3, u_a m ≡ u_b m [ZMOD (p : ℤ) ^ 2]) ∧
        (2 : ℤ) ^ (∑ ℓ ∈ Finset.range (B - 2), j_seq ℓ) * (u_a (B - 2) - u_b (B - 2)) ≡
          t0 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] ∧
        u_a (B - 2) ≡ u_b (B - 2) +
          t0 * (p : ℤ) * (2 : ℤ) ^ (∑ ℓ ∈ Finset.range (B - 2), ((p - 1) * (s_seq ℓ + 1) - j_seq ℓ))
            [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ {p B : ℕ} {w_e : ℝ} (hp : p.Prime), p % 2 = 1 →
      orderOf (2 : ZMod p) = p - 1 → 2 ^ (p - 1) % p ^ 2 ≠ 1 → 3 ≤ B → 0 < w_e → w_e < 1 →
      (∀ (σ₁ σ₂ : Fin (p ^ (B - 2)) → Fin p) (u0 : Fin (p ^ (B - 2))) (t0 r : Fin p),
        delayedChannelCB p B hp.pos w_e σ₁ u0 t0 r =
          delayedChannelCB p B hp.pos w_e σ₂ u0 t0 r) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ B - 2 →
        ∀ (u : Fin (p ^ (B - 2))) (t₁ t₂ : Fin p),
          applyLInfLift p B w_e u t₁ (bellmanTower p B hp.pos w_e (k - 1)) =
            applyLInfLift p B w_e u t₂ (bellmanTower p B hp.pos w_e (k - 1))) ∧
      (∀ (σ : Fin (p ^ (B - 2)) → Fin p) (u0 : Fin (p ^ (B - 2))) (t₁ t₂ : Fin p),
        applyLInfLift p B w_e u0 t₁ (iterApplyL p B w_e σ (B - 3) (fun _ => 1)) =
          applyLInfLift p B w_e u0 t₂ (iterApplyL p B w_e σ (B - 3) (fun _ => 1)))) ∧
    (∀ {p B : ℕ} {w_e : ℝ} (β : ℝ) (hp : p.Prime), p % 2 = 1 →
      orderOf (2 : ZMod p) = p - 1 → 2 ^ (p - 1) % p ^ 2 ≠ 1 → 3 ≤ B → 0 < w_e → w_e < 1 →
      (∀ u' : Fin (p ^ (B - 2)),
        ∑ u : Fin (p ^ (B - 2)), tiltedUnifOp p B hp.pos w_e β u u' = haarMomentS p w_e β) ∧
      (∀ (v : Fin (p ^ (B - 2)) → ℝ) (ρ : ℝ), (∀ u, 0 < v u) →
        (∀ u t, ρ * v u ≤ ∑ u' : Fin (p ^ (B - 2)), tiltedLiftOp p B hp.pos w_e β t u u' * v u') →
        ρ ≤ haarMomentS p w_e β ∧ (0 < ρ → Real.log ρ ≤ haarCGF p w_e β)) ∧
      ((∃ r₁ r₂ : Fin p, modP2RowSum p w_e r₁ ≠ modP2RowSum p w_e r₂) →
        StrictConvexOn ℝ Set.univ (haarCGF p w_e) ∧
        ∀ Λ : ℝ → ℝ, (∀ b : ℝ, Λ b ≤ haarCGF p w_e b) →
          (∀ b : ℝ, 0 < b → b < 1 → haarCGF p w_e b < 0 ∧ Λ b < 0) ∧
          Λ 1 ≤ 0 ∧
          (∀ b_star : ℝ, 0 < b_star → Λ b_star = 0 → 1 ≤ b_star))) ∧
    (haarMomentS 3 (1 / 2) 0 = 1 ∧ haarMomentS 3 (1 / 2) 1 = 1 ∧
      haarMomentS 3 (1 / 2) 2 = 9 / 7 ∧
      haarMomentS 3 (1 / 4) 0 = 1 ∧ haarMomentS 3 (1 / 4) 1 = 1 ∧
      haarMomentS 3 (1 / 4) 2 = 13 / 7) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p B hp hp_odd hB t0 u_a u_b t_a t_b j_seq s_seq hu0 hta0 htb0 hsteps hbound
    exact delay_path_mod_p2_invariance_and_shift hp hp_odd hB t0 u_a u_b t_a t_b j_seq s_seq
      hu0 hta0 htb0 hsteps hbound
  · intro p B w_e hp hp_odd hprim hnw hB hw0 hw1
    exact ⟨fun σ₁ σ₂ u0 t0 r => delayedChannelCB_policy_indep hp hp_odd hprim hnw hB hw0 hw1 σ₁ σ₂ u0 t0 r,
      fun k hk1 hkB u t₁ t₂ => (bellmanTower_child_degeneracy hp hp_odd hprim hnw hB hw0 hw1 k hk1 hkB).1 u t₁ t₂,
      fun σ u0 t₁ t₂ => partitionFn_Bm2_t0_invariant hp hp_odd hprim hnw hB hw0 hw1 σ u0 t₁ t₂⟩
  · intro p B w_e β hp hp_odd hprim hnw hB hw0 hw1
    refine ⟨fun u' => tiltedUnifOp_left_eigenvector β hp hp_odd hprim hnw hB hw0 hw1 u',
      fun v ρ hv hbell => bellman_subeig_le_haar hp hp_odd hprim hnw hB hw0 hw1 v hv hbell,
      fun hnc => ⟨haarCGF_strictConvexOn hp hp_odd hprim hnw hw0 hw1 hnc,
        fun Λ hΛ => cgf_neg_and_root_ge_one hp hp_odd hprim hnw hw0 hw1 hnc Λ hΛ⟩⟩
  · have h3p : Nat.Prime 3 := by decide
    have h3o : 3 % 2 = 1 := by decide
    have h3pr : orderOf (2 : ZMod 3) = 3 - 1 := by
      have hpow2 : (2 : ZMod 3) ^ 2 = 1 := (ZMod.natCast_eq_natCast_iff 4 1 3).mpr (by decide)
      have hdvd : orderOf (2 : ZMod 3) ∣ 2 := orderOf_dvd_of_pow_eq_one hpow2
      have hne1 : orderOf (2 : ZMod 3) ≠ 1 := fun h1 => by
        have heq : ((2 : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3) := by simpa using orderOf_eq_one_iff.mp h1
        have := (ZMod.natCast_eq_natCast_iff 2 1 3).mp heq; revert this; decide
      have hpos : 0 < orderOf (2 : ZMod 3) :=
        orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hpow2⟩)
      have hle : orderOf (2 : ZMod 3) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have h3nw : 2 ^ (3 - 1) % 3 ^ 2 ≠ 1 := by decide
    exact ⟨haarMomentS_zero h3p,
      haarMomentS_one h3p h3o h3pr h3nw (by norm_num) (by norm_num),
      haarMomentS_p3_alpha1_two,
      haarMomentS_zero h3p,
      haarMomentS_one h3p h3o h3pr h3nw (by norm_num) (by norm_num),
      haarMomentS_p3_alpha2_two⟩

end

end CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFCore

-- APAF Bioinformatics | KrasikovDelayedControlPercolationAndFeynmanKacCGFCore.lean | Approved | 2026-12-27
