/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovHaarLogRatioConservationBase

/-!
# General-Weight Log-Ratio Master Identity & Slack Decomposition (`#657` Base)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) exact laws removing `#656`'s Haar and TV
restrictions via the log-shift defect `nuLogShiftDefect`:

1. `sum_profiniteNuToSigma_eq`, `profiniteNuToSigma_const_eq`, `klMatrixCoeff_col_sum`, and
   `klCycleSum_sum_eq_mul_lam`.
2. `klCycleSum_nu_log_one_add_inv_ratio_master_identity`: exact identity holding for every odd
   prime `p`, `p ∤ c`, `B ≥ 1`, `α₁ > 0`, `α₂ > 0`, `v > 0`, `h > 0`, and **arbitrary** weight `ν`.
3. `nuLogShiftDefect_bellman_slack_decomp` and `bellmanSigSlack_nonneg`: exact cancellation of
   `log μ₂` under any Bellman pair `(μ₂, v)`.
4. `finsetKLHaar_nonneg`: Gibbs inequality `0 ≤ finsetKLHaar s π`.
-/

namespace CollatzAnalytic.KrasikovGeneralWeightLogRatioBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovHaarLogRatioConservationBase

/-! ## 1. Definitions -/

/-- Exact log-shift defect `∑ ν(r) log h(r) - ∑ σ(r) log h(2r)` on `coprimeModP p (B + 1)`. -/
def nuLogShiftDefect (p B : ℕ) (c : ℤ) (α₁ α₂ : ℝ) (ν : ℕ → ℕ → ℝ) (v : ℕ → ℝ) : ℝ :=
  let h := klCycleSum p c (B + 1) α₂ v
  (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * Real.log (h r)) -
    (∑ r ∈ coprimeModP p (B + 1),
      profiniteNuToSigma p α₁ ν (B + 1) r * Real.log (h (mul2PowP p (B + 1) 1 r)))

/-- `ν`-weighted Bellman slack `∑ ν(r) log(h(r) / (μ₂ * v(r mod p^B)))`. -/
def bellmanNuSlack (p B : ℕ) (c : ℤ) (α₂ μ₂ : ℝ) (ν : ℕ → ℕ → ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ r ∈ coprimeModP p (B + 1),
    ν (B + 1) r * Real.log (klCycleSum p c (B + 1) α₂ v r / (μ₂ * v (r % p ^ B)))

/-- `σ`-weighted Bellman slack `∑ σ(r) log(h(2r) / (μ₂ * v((2r) mod p^B)))`. -/
def bellmanSigSlack (p B : ℕ) (c : ℤ) (α₁ α₂ μ₂ : ℝ) (ν : ℕ → ℕ → ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ r ∈ coprimeModP p (B + 1),
    profiniteNuToSigma p α₁ ν (B + 1) r *
      Real.log (klCycleSum p c (B + 1) α₂ v (mul2PowP p (B + 1) 1 r) /
        (μ₂ * v (mul2PowP p (B + 1) 1 r % p ^ B)))

/-- Potential shift `∑ ν(r) log v(r mod p^B) - ∑ σ(r) log v((2r) mod p^B)`. -/
def bellmanPotentialLogShift (p B : ℕ) (α₁ : ℝ) (ν : ℕ → ℕ → ℝ) (v : ℕ → ℝ) : ℝ :=
  (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * Real.log (v (r % p ^ B))) -
    (∑ r ∈ coprimeModP p (B + 1),
      profiniteNuToSigma p α₁ ν (B + 1) r * Real.log (v (mul2PowP p (B + 1) 1 r % p ^ B)))

/-- Relative entropy `KL(piW || μ_Haar) = ∑ r ∈ s, piW r * log(|s| * piW r)`. -/
def finsetKLHaar (s : Finset ℕ) (piW : ℕ → ℝ) : ℝ :=
  ∑ r ∈ s, piW r * Real.log ((s.card : ℝ) * piW r)

/-! ## 2. Resolvent Sum, Column Sum, and `p * kirchhoffLamP` Identities -/

lemma half_p_rpow_div_one_sub {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) :
    ((p : ℝ) / 2) ^ α / (1 - (2 : ℝ) ^ (-α)) = (p : ℝ) * kirchhoffLamP p α := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  have hden_ne : (2 : ℝ) ^ α - 1 ≠ 0 := by linarith
  have h1q_ne : 1 - (2 : ℝ) ^ (-α) ≠ 0 := by
    rw [Real.rpow_neg (by norm_num)]
    have heq : 1 - ((2 : ℝ) ^ α)⁻¹ = ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by
      field_simp [h2a_pos.ne']
    rw [heq]; exact div_ne_zero hden_ne h2a_pos.ne'
  unfold kirchhoffLamP
  rw [Real.div_rpow hp_pos.le (by norm_num) α, Real.rpow_neg (by norm_num),
      show (p : ℝ) ^ (α - 1) = (p : ℝ) ^ α / (p : ℝ) by
        rw [Real.rpow_sub hp_pos, Real.rpow_one]]
  field_simp [h2a_pos.ne', hden_ne, h1q_ne, hp_pos.ne']

private lemma sum_mul2_reindex_gw {p k : ℕ} {F : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (_hk : 1 ≤ k) :
    ∑ r ∈ coprimeModP p k, F (mul2PowP p k 1 r) = ∑ r ∈ coprimeModP p k, F r := by
  refine Finset.sum_nbij (mul2PowP p k 1)
    (fun _ hr => mul2PowP_mem hp hp_odd _hk hr)
    (fun _ hr₁ _ hr₂ heq => by
      have h := congrArg (div2PowP p k 1) heq
      rwa [div2PowP_mul2PowP hp hp_odd hr₁, div2PowP_mul2PowP hp hp_odd hr₂] at h)
    (fun r hr => ⟨div2PowP p k 1 r, div2PowP_mem hp hp_odd _hk hr, mul2PowP_div2PowP hp hp_odd hr⟩)
    (fun _ _ => rfl)

lemma sum_profiniteNuToSigma_eq {p k : ℕ} {α : ℝ} {ν : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hk : 1 ≤ k) :
    ∑ r ∈ coprimeModP p k, profiniteNuToSigma p α ν k r =
      ∑ r ∈ coprimeModP p k, ν k r := by
  set q : ℝ := (2 : ℝ) ^ (-α)
  have h1q_pos : 0 < 1 - q := by
    dsimp [q]; linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)]
  have hsum : (1 - q) * ∑ r ∈ coprimeModP p k, ν k r =
      (1 - q) * ∑ r ∈ coprimeModP p k, profiniteNuToSigma p α ν k r := by
    calc (1 - q) * ∑ r ∈ coprimeModP p k, ν k r
        = ∑ r ∈ coprimeModP p k, (1 - q) * ν k r := Finset.mul_sum _ _ _
      _ = ∑ r ∈ coprimeModP p k,
            (profiniteNuToSigma p α ν k r - q * profiniteNuToSigma p α ν k (div2ModP p k r)) :=
            Finset.sum_congr rfl fun r hr => (profiniteNuToSigma_sub_div2 hp hp_odd hα hk hr).symm
      _ = (∑ r ∈ coprimeModP p k, profiniteNuToSigma p α ν k r) -
            q * ∑ r ∈ coprimeModP p k, profiniteNuToSigma p α ν k (div2ModP p k r) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ r ∈ coprimeModP p k, profiniteNuToSigma p α ν k r) -
            q * ∑ r ∈ coprimeModP p k, profiniteNuToSigma p α ν k r := by
            have hre : ∑ r ∈ coprimeModP p k, profiniteNuToSigma p α ν k (div2ModP p k r) =
                ∑ r ∈ coprimeModP p k, profiniteNuToSigma p α ν k r := by
              have h1 := sum_div2PowP_eq (j := 1) (f := profiniteNuToSigma p α ν k) hp hp_odd hk
              simpa [div2PowP_one] using h1
            rw [hre]
      _ = (1 - q) * ∑ r ∈ coprimeModP p k, profiniteNuToSigma p α ν k r := by ring
  exact (mul_left_cancel₀ h1q_pos.ne' hsum).symm

lemma profiniteNuToSigma_const_eq {p k : ℕ} {α a : ℝ}
    (hp : p.Prime) (hα : 0 < α) (r : ℕ) :
    profiniteNuToSigma p α (fun _ _ => a) k r = a := by
  set D := Nat.totient (p ^ k)
  have hD_pos : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  set q : ℝ := (2 : ℝ) ^ (-α)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqD_lt1 : q ^ D < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by omega)
  have hq_r : ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) = q ^ j := fun j => by
    dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  unfold profiniteNuToSigma; dsimp only
  simp_rw [hq_r]
  rw [← Finset.sum_mul, geom_range_sum_inv hq_lt1.ne D]
  have h1q : 1 - q ≠ 0 := by linarith
  have h1qD : 1 - q ^ D ≠ 0 := by linarith
  change (1 - q) * (1 - q ^ D)⁻¹ * ((1 - q ^ D) / (1 - q) * a) = a
  field_simp [h1q, h1qD]

/-- Exact column sum of `klMatrixCoeff` across all odd primes `p` and levels `B ≥ 1`. -/
theorem klMatrixCoeff_col_sum {p B u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ coprimeModP p B) :
    ∑ r ∈ coprimeModP p (B + 1), klMatrixCoeff p c (B + 1) α r u =
      (p : ℝ) * kirchhoffLamP p α := by
  have hodd := profiniteNuToSigma_oddChild_eq (c := c) (k := B) (α := α) (ν := fun _ _ => 1)
    hp hp_odd hc hB hu
  rw [profiniteNuToSigma_const_eq hp hα, mul_one] at hodd
  simp_rw [one_mul] at hodd
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)]
  rw [← half_p_rpow_div_one_sub hp hα, eq_div_iff h1q_pos.ne', mul_comm]
  exact hodd.symm

/-- Exact mass scaling of `klCycleSum` under uniform summation over `coprimeModP p (B + 1)`. -/
theorem klCycleSum_sum_eq_mul_lam {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    ∑ r ∈ coprimeModP p (B + 1), klCycleSum p c (B + 1) α v r =
      (p : ℝ) * kirchhoffLamP p α * ∑ u ∈ coprimeModP p B, v u := by
  calc ∑ r ∈ coprimeModP p (B + 1), klCycleSum p c (B + 1) α v r
      = ∑ r ∈ coprimeModP p (B + 1), ∑ u ∈ coprimeModP p B,
          klMatrixCoeff p c (B + 1) α r u * v u :=
          Finset.sum_congr rfl fun r _ => by
            rw [klCycleSum_eq_sum_klMatrixCoeff, show B + 1 - 1 = B by omega]
    _ = ∑ u ∈ coprimeModP p B,
          (∑ r ∈ coprimeModP p (B + 1), klMatrixCoeff p c (B + 1) α r u) * v u := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ u ∈ coprimeModP p B, ((p : ℝ) * kirchhoffLamP p α) * v u :=
          Finset.sum_congr rfl fun u hu => by rw [klMatrixCoeff_col_sum hp hp_odd hc hB hα hu]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-! ## 3. Exact General-Weight Log-Ratio Master Identity -/

private lemma dualCP_eq_of_mem_oddChild_gw {p k u : ℕ} {c : ℤ} {g : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hu : u ∈ coprimeModP p k) :
    dualCP p c (k + 1) g (oddChildModP p c (k + 1) u) = g u := by
  unfold dualCP; rw [show k + 1 - 1 = k by omega, Finset.sum_eq_single u]
  · simp
  · intro u' hu' hne
    have hnc : oddChildModP p c (k + 1) u' ≠ oddChildModP p c (k + 1) u :=
      fun heq => hne (oddChildModP_injOn hp hp_odd hk hu' hu heq)
    simp [hnc]
  · intro hn; exact absurd hu hn

private lemma dualCP_eq_zero_of_not_shell_gw {p k r : ℕ} {c : ℤ} {g : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k)
    (hr : r ∉ oddChildLevel2Shell p c k) :
    dualCP p c (k + 1) g r = 0 := by
  unfold dualCP; rw [show k + 1 - 1 = k by omega]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hnc : oddChildModP p c (k + 1) u ≠ r := fun heq => by
    apply hr; rw [← heq, ← (oddChildModP_image_eq_level2_shell hp hp_odd hc hk).1]
    exact Finset.mem_image_of_mem _ hu
  simp [hnc]

/-- **Exact General-Weight Log-Ratio Master Identity (`0` Axioms):**
Holds for every odd prime `p`, `p ∤ c`, `B ≥ 1`, `α₁ > 0`, `α₂ > 0`, `v > 0`, `h > 0`, and
**arbitrary** `ν : ℕ → ℕ → ℝ`. Recovers `#656` identically when `ν` is constant. -/
theorem klCycleSum_nu_log_one_add_inv_ratio_master_identity
    {p B : ℕ} {c : ℤ} {α₁ α₂ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u)
    (hh_pos : ∀ r ∈ coprimeModP p (B + 1), 0 < klCycleSum p c (B + 1) α₂ v r) :
    ∑ u ∈ coprimeModP p B,
      (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u) *
        Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) =
      (p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) *
          (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r) +
        ((p : ℝ) / 2) ^ α₁ * nuLogShiftDefect p B c α₁ α₂ ν v := by
  set k := B + 1
  have hk1 : 1 ≤ k := by omega
  set h := klCycleSum p c k α₂ v
  set σ := profiniteNuToSigma p α₁ ν
  set q1 : ℝ := (2 : ℝ) ^ (-α₁)
  have h1q_pos : 0 < 1 - q1 := by
    dsimp [q1]; linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α₁ < 0)]
  have hpos_p : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hL : (1 - q1) * nuLogShiftDefect p B c α₁ α₂ ν v =
      ∑ r ∈ coprimeModP p k, σ k r * (Real.log (h r) - Real.log (h (mul2PowP p k 1 r))) := by
    unfold nuLogShiftDefect; dsimp only
    calc (1 - q1) * ((∑ r ∈ coprimeModP p k, ν k r * Real.log (h r)) -
            (∑ r ∈ coprimeModP p k, σ k r * Real.log (h (mul2PowP p k 1 r))))
        = (∑ r ∈ coprimeModP p k, ((1 - q1) * ν k r) * Real.log (h r)) -
            (1 - q1) * ∑ r ∈ coprimeModP p k, σ k r * Real.log (h (mul2PowP p k 1 r)) := by
            rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ r ∈ coprimeModP p k, (σ k r - q1 * σ k (div2ModP p k r)) * Real.log (h r)) -
            (1 - q1) * ∑ r ∈ coprimeModP p k, σ k r * Real.log (h (mul2PowP p k 1 r)) := by
            congr 1; exact Finset.sum_congr rfl fun r hr => by
              rw [profiniteNuToSigma_sub_div2 hp hp_odd hα₁ hk1 hr]
      _ = (∑ r ∈ coprimeModP p k, σ k r * Real.log (h r)) -
            q1 * (∑ r ∈ coprimeModP p k, σ k (div2ModP p k r) * Real.log (h r)) -
            (1 - q1) * ∑ r ∈ coprimeModP p k, σ k r * Real.log (h (mul2PowP p k 1 r)) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 2; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ r ∈ coprimeModP p k, σ k r * Real.log (h r)) -
            q1 * (∑ r ∈ coprimeModP p k, σ k r * Real.log (h (mul2PowP p k 1 r))) -
            (1 - q1) * ∑ r ∈ coprimeModP p k, σ k r * Real.log (h (mul2PowP p k 1 r)) := by
            congr 3
            rw [← sum_mul2_reindex_gw (F := fun r => σ k (div2ModP p k r) * Real.log (h r)) hp hp_odd hk1]
            exact Finset.sum_congr rfl fun r hr => by
              rw [← div2PowP_one, div2PowP_mul2PowP hp hp_odd hr]
      _ = _ := by
            have heq : ∑ r ∈ coprimeModP p k, σ k r * (Real.log (h r) - Real.log (h (mul2PowP p k 1 r))) =
                (∑ r ∈ coprimeModP p k, σ k r * Real.log (h r)) -
                  ∑ r ∈ coprimeModP p k, σ k r * Real.log (h (mul2PowP p k 1 r)) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
            rw [heq]; ring
  have hshell_sub : oddChildLevel2Shell p c B ⊆ coprimeModP p k := by
    rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hB).1]
    intro r hr; rcases Finset.mem_image.mp hr with ⟨u, _, rfl⟩
    exact oddChildModP_mem_loc hp hp_odd hc hk1
  have hsplit := (Finset.sum_union Finset.disjoint_sdiff (s₁ := oddChildLevel2Shell p c B)
    (s₂ := coprimeModP p k \ oddChildLevel2Shell p c B)
    (f := fun r => σ k r * (Real.log (h r) - Real.log (h (mul2PowP p k 1 r)))))
  rw [Finset.union_sdiff_of_subset hshell_sub] at hsplit
  have hshell_pt : ∑ r ∈ oddChildLevel2Shell p c B,
        σ k r * (Real.log (h r) - Real.log (h (mul2PowP p k 1 r))) =
      (∑ u ∈ coprimeModP p B,
        σ k (oddChildModP p c k u) * Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹)) -
      (∑ r ∈ oddChildLevel2Shell p c B, σ k r * (α₂ * Real.log 2)) := by
    rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hB).1,
        Finset.sum_image (oddChildModP_injOn hp hp_odd hB),
        Finset.sum_image (oddChildModP_injOn hp hp_odd hB),
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    set r0 := oddChildModP p c k u
    have hr0 : r0 ∈ coprimeModP p k := oddChildModP_mem_loc hp hp_odd hc hk1
    have hr0_pos : 0 < h r0 := hh_pos r0 hr0
    have h2_pos : 0 < h (mul2PowP p k 1 r0) := hh_pos _ (mul2PowP_mem hp hp_odd hk1 hr0)
    have hrec := klCycleSum_two_map_recurrence (c := c) (f := v) hp hp_odd hk1 hα₂ hr0
    rw [dualCP_eq_of_mem_oddChild_gw hp hp_odd hB hu] at hrec
    have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α₂ := Real.rpow_pos_of_pos (by norm_num) α₂
    have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α₂ := Real.rpow_pos_of_pos hpos_p α₂
    have hR_eq : 1 + (klChildRatio p c B α₂ v u)⁻¹ =
        (2 : ℝ) ^ α₂ * h r0 / h (mul2PowP p k 1 r0) := by
      have hdef_R : klChildRatio p c B α₂ v u = h (mul2PowP p k 1 r0) / ((p : ℝ) ^ α₂ * v u) := rfl
      have h2n : (2 : ℝ) ^ (-α₂) = ((2 : ℝ) ^ α₂)⁻¹ := Real.rpow_neg (by norm_num) α₂
      have hdiv : ((p : ℝ) / 2) ^ α₂ = (p : ℝ) ^ α₂ / (2 : ℝ) ^ α₂ :=
        Real.div_rpow hpos_p.le (by norm_num) α₂
      have hrec' : h r0 = ((2 : ℝ) ^ α₂)⁻¹ * h (mul2PowP p k 1 r0) +
          ((p : ℝ) ^ α₂ / (2 : ℝ) ^ α₂) * v u := by
        change klCycleSum p c k α₂ v r0 = _ at hrec
        rw [h2n, hdiv] at hrec; exact hrec
      rw [hdef_R, hrec']
      field_simp [h2a_pos.ne', hpa_pos.ne', (hv_pos u hu).ne', h2_pos.ne']
    have hlogR : Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) =
        α₂ * Real.log 2 + Real.log (h r0) - Real.log (h (mul2PowP p k 1 r0)) := by
      rw [hR_eq, Real.log_div (mul_pos h2a_pos hr0_pos).ne' h2_pos.ne',
          Real.log_mul h2a_pos.ne' hr0_pos.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    rw [hlogR]; ring
  have hoff_pt : ∑ r ∈ coprimeModP p k \ oddChildLevel2Shell p c B,
        σ k r * (Real.log (h r) - Real.log (h (mul2PowP p k 1 r))) =
      -(∑ r ∈ coprimeModP p k \ oddChildLevel2Shell p c B, σ k r * (α₂ * Real.log 2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rcases Finset.mem_sdiff.mp hr with ⟨hrc, hrNS⟩
    have h2_pos : 0 < h (mul2PowP p k 1 r) := hh_pos _ (mul2PowP_mem (j := 1) hp hp_odd hk1 hrc)
    have hrec := klCycleSum_two_map_recurrence (c := c) (f := v) hp hp_odd hk1 hα₂ hrc
    rw [dualCP_eq_zero_of_not_shell_gw hp hp_odd hc hB hrNS, mul_zero, add_zero] at hrec
    have hlog : Real.log (h r) = Real.log ((2 : ℝ) ^ (-α₂)) + Real.log (h (mul2PowP p k 1 r)) := by
      change Real.log (klCycleSum p c k α₂ v r) =
        Real.log ((2 : ℝ) ^ (-α₂)) + Real.log (klCycleSum p c k α₂ v (mul2PowP p k 1 r))
      rw [hrec, Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' h2_pos.ne']
    have hlog2 : Real.log ((2 : ℝ) ^ (-α₂)) = -α₂ * Real.log 2 := by
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    rw [hlog2] at hlog
    rw [hlog]; ring
  have hsig_comb : (∑ r ∈ oddChildLevel2Shell p c B, σ k r * (α₂ * Real.log 2)) +
      (∑ r ∈ coprimeModP p k \ oddChildLevel2Shell p c B, σ k r * (α₂ * Real.log 2)) =
      (α₂ * Real.log 2) * ∑ r ∈ coprimeModP p k, ν k r := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hshell_sub,
        ← Finset.sum_mul, sum_profiniteNuToSigma_eq hp hp_odd hα₁ hk1, mul_comm]
  have hcore : ∑ u ∈ coprimeModP p B,
        σ k (oddChildModP p c k u) * Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) =
      (α₂ * Real.log 2) * (∑ r ∈ coprimeModP p k, ν k r) +
        (1 - q1) * nuLogShiftDefect p B c α₁ α₂ ν v := by
    linarith [hL, hsplit, hshell_pt, hoff_pt, hsig_comb]
  have hlhs_eq : (1 - q1) * ∑ u ∈ coprimeModP p B,
        (∑ r ∈ coprimeModP p k, ν k r * klMatrixCoeff p c k α₁ r u) *
          Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) =
      ((p : ℝ) / 2) ^ α₁ * ∑ u ∈ coprimeModP p B,
        σ k (oddChildModP p c k u) * Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hodd := profiniteNuToSigma_oddChild_eq (c := c) (k := B) (α := α₁) (ν := ν) hp hp_odd hc hB hu
    rw [← mul_assoc, ← hodd, mul_assoc]
  rw [hcore] at hlhs_eq
  have hdiv := congrArg (fun x => x / (1 - q1)) hlhs_eq
  have hL_fin : ((1 - q1) * ∑ u ∈ coprimeModP p B,
        (∑ r ∈ coprimeModP p k, ν k r * klMatrixCoeff p c k α₁ r u) *
          Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹)) / (1 - q1) =
      ∑ u ∈ coprimeModP p B,
        (∑ r ∈ coprimeModP p k, ν k r * klMatrixCoeff p c k α₁ r u) *
          Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) :=
    mul_div_cancel_left₀ _ h1q_pos.ne'
  rw [hL_fin] at hdiv
  rw [hdiv, mul_add, add_div]
  rw [show ((p : ℝ) / 2) ^ α₁ * ((α₂ * Real.log 2) * ∑ r ∈ coprimeModP p k, ν k r) / (1 - q1) =
        (((p : ℝ) / 2) ^ α₁ / (1 - q1)) * (α₂ * Real.log 2) * ∑ r ∈ coprimeModP p k, ν k r by ring,
      show ((p : ℝ) / 2) ^ α₁ * ((1 - q1) * nuLogShiftDefect p B c α₁ α₂ ν v) / (1 - q1) =
        ((p : ℝ) / 2) ^ α₁ * nuLogShiftDefect p B c α₁ α₂ ν v by field_simp [h1q_pos.ne'],
      half_p_rpow_div_one_sub hp hα₁]

/-! ## 4. Exact Bellman Slack Cancellation & Gibbs Inequality -/

/-- Exact cancellation of `log μ₂` in `nuLogShiftDefect` for any Bellman pair `(μ₂, v)`. -/
theorem nuLogShiftDefect_bellman_slack_decomp
    {p B : ℕ} {c : ℤ} {α₁ α₂ μ₂ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B) (hα₁ : 0 < α₁) (hμ₂ : 0 < μ₂)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u)
    (hh_pos : ∀ r ∈ coprimeModP p (B + 1), 0 < klCycleSum p c (B + 1) α₂ v r) :
    nuLogShiftDefect p B c α₁ α₂ ν v =
      bellmanNuSlack p B c α₂ μ₂ ν v -
        bellmanSigSlack p B c α₁ α₂ μ₂ ν v +
        bellmanPotentialLogShift p B α₁ ν v := by
  have hmod : ∀ r ∈ coprimeModP p (B + 1), r % p ^ B ∈ coprimeModP p B := fun r hr => by
    have hrm := coprimeModP_mem_iff.mp hr
    refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt r (pow_pos hp.pos B), ?_⟩
    rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega : B ≠ 0))]; exact hrm.2
  have h1 : bellmanNuSlack p B c α₂ μ₂ ν v =
      (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * Real.log (klCycleSum p c (B + 1) α₂ v r)) -
      Real.log μ₂ * (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r) -
      (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * Real.log (v (r % p ^ B))) := by
    unfold bellmanNuSlack
    have hpt : ∀ r ∈ coprimeModP p (B + 1),
        ν (B + 1) r * Real.log (klCycleSum p c (B + 1) α₂ v r / (μ₂ * v (r % p ^ B))) =
        ν (B + 1) r * Real.log (klCycleSum p c (B + 1) α₂ v r) -
        Real.log μ₂ * ν (B + 1) r - ν (B + 1) r * Real.log (v (r % p ^ B)) := fun r hr => by
      have hv := hv_pos _ (hmod r hr)
      rw [Real.log_div (hh_pos r hr).ne' (mul_pos hμ₂ hv).ne', Real.log_mul hμ₂.ne' hv.ne']; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : bellmanSigSlack p B c α₁ α₂ μ₂ ν v =
      (∑ r ∈ coprimeModP p (B + 1),
        profiniteNuToSigma p α₁ ν (B + 1) r *
          Real.log (klCycleSum p c (B + 1) α₂ v (mul2PowP p (B + 1) 1 r))) -
      Real.log μ₂ * (∑ r ∈ coprimeModP p (B + 1), profiniteNuToSigma p α₁ ν (B + 1) r) -
      (∑ r ∈ coprimeModP p (B + 1),
        profiniteNuToSigma p α₁ ν (B + 1) r * Real.log (v (mul2PowP p (B + 1) 1 r % p ^ B))) := by
    unfold bellmanSigSlack
    have hpt : ∀ r ∈ coprimeModP p (B + 1),
        profiniteNuToSigma p α₁ ν (B + 1) r *
          Real.log (klCycleSum p c (B + 1) α₂ v (mul2PowP p (B + 1) 1 r) /
            (μ₂ * v (mul2PowP p (B + 1) 1 r % p ^ B))) =
        profiniteNuToSigma p α₁ ν (B + 1) r *
          Real.log (klCycleSum p c (B + 1) α₂ v (mul2PowP p (B + 1) 1 r)) -
        Real.log μ₂ * profiniteNuToSigma p α₁ ν (B + 1) r -
        profiniteNuToSigma p α₁ ν (B + 1) r *
          Real.log (v (mul2PowP p (B + 1) 1 r % p ^ B)) := fun r hr => by
      have hm := mul2PowP_mem (j := 1) hp hp_odd (by omega) hr
      have hv := hv_pos _ (hmod _ hm)
      rw [Real.log_div (hh_pos _ hm).ne' (mul_pos hμ₂ hv).ne', Real.log_mul hμ₂.ne' hv.ne']; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum := sum_profiniteNuToSigma_eq (ν := ν) hp hp_odd hα₁ (by omega : 1 ≤ B + 1)
  unfold nuLogShiftDefect bellmanPotentialLogShift; dsimp only
  rw [h1, h2, hsum]; ring

lemma bellmanSigSlack_nonneg {p B : ℕ} {c : ℤ} {α₁ α₂ μ₂ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B) (hμ₂ : 0 < μ₂)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u)
    (hν_nn : ∀ r ∈ coprimeModP p (B + 1), 0 ≤ ν (B + 1) r)
    (hsub : ∀ r ∈ coprimeModP p (B + 1), μ₂ * v (r % p ^ B) ≤ klCycleSum p c (B + 1) α₂ v r) :
    0 ≤ bellmanSigSlack p B c α₁ α₂ μ₂ ν v := by
  unfold bellmanSigSlack
  refine Finset.sum_nonneg fun r hr => ?_
  have hm := mul2PowP_mem (j := 1) hp hp_odd (by omega) hr
  have hmod : mul2PowP p (B + 1) 1 r % p ^ B ∈ coprimeModP p B := by
    have hrm := coprimeModP_mem_iff.mp hm
    refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos B), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : B ≠ 0))]; exact hrm.2
  have hsig_nn : 0 ≤ profiniteNuToSigma p α₁ ν (B + 1) r := by
    unfold profiniteNuToSigma; dsimp only
    have hD_pos : 1 ≤ Nat.totient (p ^ (B + 1)) := Nat.totient_pos.mpr (pow_pos hp.pos (B + 1))
    have hcoeff_nn : 0 ≤ (1 - (2 : ℝ) ^ (-α₁)) * (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (B + 1)) : ℕ) : ℝ) * α₁))⁻¹ := by
      have hDp : (0 : ℝ) < (Nat.totient (p ^ (B + 1)) : ℝ) := by exact_mod_cast hD_pos
      by_cases hα : 0 ≤ α₁
      · have h1 : (2 : ℝ) ^ (-α₁) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
        have h2 : (2 : ℝ) ^ (-((Nat.totient (p ^ (B + 1)) : ℕ) : ℝ) * α₁) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
        exact mul_nonneg (by linarith) (inv_nonneg.mpr (by linarith))
      · have h1 : 1 ≤ (2 : ℝ) ^ (-α₁) :=
          Real.one_le_rpow (by norm_num) (by linarith)
        have h2 : 1 ≤ (2 : ℝ) ^ (-((Nat.totient (p ^ (B + 1)) : ℕ) : ℝ) * α₁) :=
          Real.one_le_rpow (by norm_num) (by nlinarith)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (inv_nonpos.mpr (by linarith))
    exact mul_nonneg hcoeff_nn (Finset.sum_nonneg fun j _ =>
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hν_nn _ (div2PowP_mem hp hp_odd (by omega) hr)))
  have hlog_nn : 0 ≤ Real.log (klCycleSum p c (B + 1) α₂ v (mul2PowP p (B + 1) 1 r) /
      (μ₂ * v (mul2PowP p (B + 1) 1 r % p ^ B))) :=
    Real.log_nonneg ((one_le_div (mul_pos hμ₂ (hv_pos _ hmod))).mpr (hsub _ hm))
  exact mul_nonneg hsig_nn hlog_nn

/-- **Gibbs Inequality (`0` Axioms):** `0 ≤ KL(piW || μ_Haar)` on any finite nonempty set. -/
theorem finsetKLHaar_nonneg {s : Finset ℕ} {piW : ℕ → ℝ}
    (hs : s.Nonempty) (hπ_pos : ∀ r ∈ s, 0 < piW r) (hπ_sum : ∑ r ∈ s, piW r = 1) :
    0 ≤ finsetKLHaar s piW := by
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hpt : ∀ r ∈ s, piW r - (s.card : ℝ)⁻¹ ≤ piW r * Real.log ((s.card : ℝ) * piW r) := fun r hr => by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hc_pos (hπ_pos r hr)))
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - ((s.card : ℝ) * piW r)⁻¹ ≤ Real.log ((s.card : ℝ) * piW r))
      (hπ_pos r hr).le
    have hL : piW r * (1 - ((s.card : ℝ) * piW r)⁻¹) = piW r - (s.card : ℝ)⁻¹ := by
      field_simp [hc_pos.ne', (hπ_pos r hr).ne']
    linarith [hmul, hL]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, hπ_sum, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc_pos.ne',
      sub_self] at hsum
  exact hsum

end

end CollatzAnalytic.KrasikovGeneralWeightLogRatioBase

/- APAF Bioinformatics | KrasikovGeneralWeightLogRatioBase.lean | Approved | 2026-12-25 -/
